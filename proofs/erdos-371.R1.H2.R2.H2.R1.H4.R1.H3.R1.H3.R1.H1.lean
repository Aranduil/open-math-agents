import OMAReductions.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H3_R1
/-!
改编自 OpenAI/math 0364b3e06d1c3b91010358658966a9ae79491f15 的 JointDickman，
素数倒数估计取自 erdos-371.R1.H1 已移植的 PrimeNumberTheoremAnd
c39a751132c88b6e8080b74c74023fd95b3d8be0。按依赖裁剪并缩短局部引理名。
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

lemma sum_Ioc_one_eq_sum_Ioc_zero {f:ℕ → ℝ} {x:ℕ} (hx:1 ≤ x) (hf:f 1 = 0) :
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

lemma integral_log_le {a b:ℝ} (ha:1 ≤ a) (hab:a ≤ b) :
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
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x*log x - x - log x:=by simp only [integral_log,log_one,mul_zero,sub_zero,ge_iff_le,
    tsub_le_iff_right,sub_add_cancel,le_add_iff_nonneg_right,zero_le_one]
  _ ≥ _:=by linarith [log_le_self (by linarith:0 ≤ x)]

theorem sum_log_eq_sum_mangoldt {x:ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊,log n = ∑ d ∈ Ioc 0 ⌊x⌋₊,Λ d * ⌊x/d⌋₊:=by
  have : ∀ n:ℕ,log n = (Λ*zeta) n:=by simp [vonMangoldt_mul_zeta]
  simp_rw [this,sum_Ioc_mul_zeta_eq_sum,← Nat.floor_div_natCast]

noncomputable abbrev E₁Λ (x:ℝ):ℝ:=∑ d ∈ Ioc 0 ⌊ x ⌋₊,(Λ d)/d - log x

theorem sum_mangoldt_div_eq (x:ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊,(Λ d)/d = log x+E₁Λ x:=by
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
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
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
    rw [Finset.sum_add_distrib,sum_log_eq_sum_mangoldt]
  _ ≤ x*log x+(log 4+4)*x:=by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _:=by ring

theorem sum_mangoldt_div_eq_log {x:ℝ} (hx:1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊,(Λ d)/d - log x| ≤ log 4+4:=by
  grind [E₁Λ.le hx,E₁Λ.ge hx,log_nonneg]

theorem E₁Λ.bounded' : ∃ c > 0,∀ x ≥ 1,|E₁Λ x| ≤ c:=by
  exact ⟨log 4+4,(by positivity),fun x hx ↦ sum_mangoldt_div_eq_log hx⟩

theorem E₁Λ.bounded:E₁Λ =O[atTop] (fun _ ↦ (1:ℝ)):=by
  simp only [isBigO_iff,norm_eq_abs,norm_one,mul_one,
    eventually_atTop]
  exact ⟨log 4+4,1,fun _ hx ↦ sum_mangoldt_div_eq_log hx⟩

noncomputable abbrev E₁p (x:ℝ):ℝ:=∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(log p)/p - log x

theorem sum_log_prime_div_eq (x:ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(log p)/p = log x+E₁p x:=by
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
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num:1 < (3:ℝ)/2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num:0 < (1:ℝ)/2)]
    · have denom:(n:ℝ)*((n:ℝ) - 1) ≥ n^2/2:=by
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

private lemma antitoneOn_log_div_sq :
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

private lemma log_div_sq_nonneg :
    ∀ t ∈ Set.Ioi 0,0 ≤ log (t+2)/(t+2)^2:=by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)

private lemma log_div_sq_is_deriv :
    ∀ x ∈ Set.Ici 0,HasDerivAt (fun t ↦ (-log (t+2) - 1)/(t+2)) (log (x+2)/(x+2)^2) x:=by
  intro t ht
  simp at ht
  apply HasDerivAt.comp_add_const (f:=(fun t ↦ (-log t - 1)/t)) t 2
  convert! HasDerivAt.fun_div (c':=-1/(t+2)) (d':=(1:ℝ)) _ _  _ using 1
  · field
  · apply HasDerivAt.sub_const
    convert! (hasDerivAt_log (by linarith:t+2 ≠ 0)).neg using 1
    ring_nf
  · exact hasDerivAt_id _
  · linarith

private lemma tendsto_antideriv_log_div_sq :
    Tendsto (fun t ↦ (-log (t+2) - 1)/(t+2)) atTop (nhds 0):=by
  have:Tendsto (fun (t:ℝ) ↦ t+2) atTop atTop:=by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g:=(fun t ↦ (-log t - 1)/t)) _ this
  convert! Tendsto.sub (f:=(fun t ↦ -log t/t)) (a:=0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring
    · simp

private lemma integrableOn_log_div_sq :
    MeasureTheory.IntegrableOn (fun t ↦ log (t+2)/(t+2)^2) (Set.Ioi 0):=by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq

private lemma integral_log_div_sq :
    ∫ t in Set.Ioi 0,log (t+2)/(t+2)^2 = (log 2+1)/2:=by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq]
  ring_nf

private lemma summable_log_div_sq :
    Summable (fun (n:ℕ)↦ log (n+3)/(n+3)^2):=by
  let g:ℝ → ℝ:=(fun n ↦ log (n+2)/(n+2)^2)
  suffices Summable (fun (n:ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact antitoneOn_log_div_sq.summable_of_integrableOn_Ioi_zero integrableOn_log_div_sq log_div_sq_nonneg

private lemma sum_log_div_sq_le :
    ∑' (n:ℕ),log (n+3)/(n+3)^2 ≤ (log 2+1)/2:=by
  let g:ℝ → ℝ:=(fun n ↦ log (n+2)/(n+2)^2)
  calc
  _ = ∑' (n:ℕ),g (n+1:ℕ):=by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0,g x:=by
    exact antitoneOn_log_div_sq.tsum_add_one_le_integral integrableOn_log_div_sq log_div_sq_nonneg
  _ = _:=by
    exact integral_log_div_sq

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
    · exact summable_log_div_sq.mul_left _
    · split_ifs with h
      · grw [(by linarith:(n+2:ℝ) ≥ 2*(n+3)/3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2/2+(3/2) * ∑' (n:ℕ),log (n+3)/(n+3)^2:=by
    rw [tsum_mul_left]
  _ ≤ _:=by
    grw [sum_log_div_sq_le]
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

theorem xpE {x:ℝ} (hx:1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(log p)/p - log x| ≤ log 4+4:=by
    rw [abs_le']
    refine ⟨ E₁p.le hx,?_ ⟩
    have:log 2 > 0:=by apply log_pos; norm_num
    have:log 4 = 2*log 2:=by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx,E₁.le]

theorem E₁p.bounded : ∃ c > 0,∀ x ≥ 1,|E₁p x| ≤ c:=by
  exact ⟨log 4+4,(by positivity),fun _ hx ↦ xpE  hx⟩

noncomputable abbrev γ:ℝ:=(∫ t in Set.Ioi 2,E₁Λ t/(t*log t^2))+1 - log (log 2)

noncomputable abbrev E₂Λ (x:ℝ):ℝ:=∑ d ∈ Ioc 0 ⌊ x ⌋₊,(Λ d)/(d*log d) - log (log x) - γ

lemma sum_Ioc_one_eq_sum_Icc_zero {f:ℕ → ℝ} {x:ℕ} (hx:1 ≤ x) (hf1:f 1 = 0) (hf0:f 0 = 0) :
    ∑ n ∈ Ioc 1 x,f n = ∑ n ∈ Icc 0 x,f n:=by
  rw [sum_Ioc_one_eq_sum_Ioc_zero hx hf1,← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa

private theorem sum_div_log_eq {x:ℝ} (hx:2 ≤ x) (f:ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊,f n/log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊,f n)/log x + ∫ t in 2..x,(∑ n ∈ Ioc 1 ⌊ t ⌋₊,f n)/(t*log t^2):=by
  let g:ℕ → ℝ:=(fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊,(log n)⁻¹*g n
  · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1):=by simp_all
    simp [g,this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f:=(fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx,mul_comm,← div_eq_mul_inv,← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1):=by linarith
      simp [g,this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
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
    have:log t^2 ≠ 0:=by simp; grind
    fun_prop (disch:=grind)

private theorem xda {x:ℝ} (c:ℝ) (hx:2 ≤ x) :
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

private theorem integrable_E₁Λ_div_mul_log_sq {x:ℝ} (hx:2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁Λ x/(x*log x^2)) (Set.Ioi x) MeasureTheory.volume:=by
  obtain ⟨c,hc1,hc2⟩:=E₁Λ.bounded'
  apply MeasureTheory.Integrable.mono (xda c hx)
  · have h:Measurable (fun x:ℝ => ∑ d ∈ Ioc 0 ⌊ x ⌋₊,(Λ d)/d):=(show Measurable (fun n:ℕ => ∑ d ∈ Ioc 0 n,(Λ d)/d) from measurable_from_top).comp (by fun_prop:Measurable (fun x:ℝ => ⌊x⌋₊))
    exact Measurable.aestronglyMeasurable (by unfold E₁Λ; fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div,norm_eq_abs,norm_mul,norm_pow,sq_abs,abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)

private theorem xdD {x:ℝ} (hx:2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x/(x*log x^2)) (Set.Ioi x) MeasureTheory.volume:=by
  obtain ⟨c,hc1,hc2⟩:=E₁p.bounded
  apply MeasureTheory.Integrable.mono (xda c hx)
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

lemma integral_one_div_mul_log {x:ℝ} (hx:2 ≤ x) :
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

lemma intervalIntegrable_one_div_mul_log {x:ℝ} (hx:2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1/(t*log t)) MeasureTheory.volume 2 x:=by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
  have:log t ≠ 0:=by simp; grind
  fun_prop (disch:=grind)

theorem E₂Λ.eq {x:ℝ} (hx:2 ≤ x) :
    E₂Λ x = E₁Λ x/log x - ∫ t in Set.Ioi x,E₁Λ t/(t*log t^2):=by
  unfold E₂Λ
  rw [← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp)]
  conv => lhs; arg 1; arg 1; arg 2; ext n; rw [(by field:Λ n/(n*log n) = (Λ n/n)/log n)]
  rw [sum_div_log_eq hx]
  rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp),sum_mangoldt_div_eq]
  have : ∫ t in 2..x,(∑ n ∈ Ioc 1 ⌊t⌋₊,Λ n/n)/(t*log t^2) = ∫ t in 2..x,(1/(t*log t)+E₁Λ t/(t*log t^2)):=by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp),sum_mangoldt_div_eq]
    field
  rw [this,intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx,add_div,div_self (by simp; grind)]
    unfold γ
    calc
    _ = E₁Λ x/log x+(∫ (x:ℝ) in 2..x,E₁Λ x/(x*log x^2)) -
      ((∫ (t:ℝ) in Set.Ioi 2,E₁Λ t/(t*log t^2))):=by ring
    _ = _:=by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁Λ_div_mul_log_sq (by rfl)) (integrable_E₁Λ_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff,Set.uIoc_of_le hx]
    exact integrable_E₁Λ_div_mul_log_sq (x:=2) (by rfl)|>.mono (by grind) (by rfl)

private theorem xdT {x:ℝ} (c:ℝ) (hx:2 ≤ x) :
    ∫ t in Set.Ioi x,c/(t*log t^2) = c/log x:=by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m:=0) (f:=fun x ↦ - c/log x) ?_
      (xda c hx) ?_ using 1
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
          apply MeasureTheory.setIntegral_mono_on (xda (-2) hx)
            (integrable_E₁Λ_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁Λ.ge (by linarith)
        _ = _:=xdT (-2) hx
      grw [this]
      grind
    grw [E₁Λ.ge (by linarith)]
    have : ∫ t in Set.Ioi x,E₁Λ t/(t*log t^2) ≤ (log 4+4)/log x:=calc
        _ ≤ ∫ t in Set.Ioi x,(log 4+4)/(t*log t^2):=by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁Λ_div_mul_log_sq hx)
            (xda (log 4+4) hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁Λ.le (by linarith)
        _ = _:=xdT (log 4+4) hx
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
      · exact xdD (by norm_num)
      · exact xda _ (by norm_num)
      · measurability
      · simp at hx; positivity
      simp at hx; exact E₁p.le (by linarith)
    _ = _:=by rw [xdT _ (by norm_num)]

theorem M.ge:M ≥ (-2 - E₁)/log 2+1 - log (log 2):=calc
    _ ≥ (∫ t in Set.Ioi 2,(-2 - E₁)/(t*log t^2))+1 - log (log 2):=by
      unfold M; gcongr with x hx
      · exact xda _ (by norm_num)
      · exact xdD (by norm_num)
      · measurability
      · simp at hx; positivity
      simp at hx; exact E₁p.ge (by linarith)
    _ = _:=by rw [xdT _ (by norm_num)]

noncomputable abbrev E₂p (x:ℝ):ℝ:=∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(1:ℝ)/p - log (log x) - M

theorem E₂p.eq {x:ℝ} (hx:2 ≤ x) :
    E₂p x = E₁p x/log x - ∫ t in Set.Ioi x,E₁p t/(t*log t^2):=by
  unfold E₂p
  rw [sum_filter,← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n:ℕ):(if Nat.Prime n then (1:ℝ)/n else 0) = (if Nat.Prime n then log n/n else 0)/log n:=by
    split_ifs with h
    · have:log n ≠ 0:=by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [sum_div_log_eq hx,sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp),← sum_filter]
  rw [sum_log_prime_div_eq]
  have : ∫ t in 2..x,(∑ n ∈ Ioc 1 ⌊t⌋₊,if Nat.Prime n then log ↑n / ↑n else 0)/(t*log t^2) = ∫ t in 2..x,(1/(t*log t)+E₁p t/(t*log t^2)):=by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp),← sum_filter,sum_log_prime_div_eq]
    field
  rw [this,intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx,add_div,div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x/log x+(∫ (x:ℝ) in 2..x,E₁p x/(x*log x^2)) -
      ((∫ (t:ℝ) in Set.Ioi 2,E₁p t/(t*log t^2))):=by ring
    _ = _:=by
      rw [← intervalIntegral.integral_interval_add_Ioi (xdD (by rfl)) (xdD hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff,Set.uIoc_of_le hx]
    exact xdD (x:=2) (by rfl)|>.mono (by grind) (by rfl)

theorem E₂p.abs_le {x:ℝ} (hx:2 ≤ x) :
    |E₂p x| ≤ (log 4+6+E₁)/log x:=by
    have:0 < log x:=by apply log_pos; linarith
    rw [E₂p.eq hx,abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have : ∫ t in Set.Ioi x,E₁p t/(t*log t^2) ≥ (- 2 - E₁)/log x:=calc
        _ ≥ ∫ t in Set.Ioi x,(-2 - E₁)/(t*log t^2):=by
          apply MeasureTheory.setIntegral_mono_on (xda (-2 - E₁) hx)
            (xdD hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _ = _:=xdT (-2 - E₁) hx
      grw [this]
      grind
    grw [E₁p.ge (by linarith)]
    have : ∫ t in Set.Ioi x,E₁p t/(t*log t^2) ≤ (log 4+4)/log x:=calc
        _ ≤ ∫ t in Set.Ioi x,(log 4+4)/(t*log t^2):=by
          apply MeasureTheory.setIntegral_mono_on (xdD hx)
            (xda (log 4+4) hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _:=xdT (log 4+4) hx
    grw [this]
    grind

end Mertens
end Erdos970
namespace OAI
namespace JointDickman
open ArithmeticFunction Finset
noncomputable def xcH (z:ℝ):ArithmeticFunction ℝ:=
  ⟨fun n => if Squarefree n then z^cardFactors n else 0,by simp⟩
noncomputable def xbk (E:Finset ℕ) (z:ℝ):ArithmeticFunction ℝ:=
  ⟨fun n => if Disjoint n.primeFactors E then xcH z n else 0,by simp⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
namespace PublishedInputs
def xaG:Prop:=
  ∃ M C:ℝ,0 ≤ C ∧ ∀ x:ℝ,2 ≤ x →
    |(∑ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ)) -
      Real.log (Real.log x) - M| ≤ C/Real.log x
end PublishedInputs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Asymptotics
open scoped Topology
noncomputable def xed:ℝ:=(1 - Real.log 2)/2
noncomputable def xaO (τ:ℝ):ℝ:=xed+τ*Real.log 2
noncomputable def xaz:ℝ:=1/1000
theorem xpY:0 < xed:=by
  have h:=Real.log_two_lt_d9
  unfold xed
  linarith
theorem xio:Monotone xaO:=by
  intro a b hab
  unfold xaO
  have hmul:=mul_le_mul_of_nonneg_right hab
    (Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
  linarith
theorem xpj :
    2*xaO xaz < (32/100:ℝ) ∧
      (7/100:ℝ) < 1 - 6*xaO xaz ∧
      (229/1000:ℝ) < 1 - 5*xaO xaz:=by
  have hlo:=Real.log_two_gt_d9
  have hhi:=Real.log_two_lt_d9
  unfold xaO xed xaz
  constructor
  · linarith
  constructor <;> linarith
theorem xpZ {τ:ℝ} (hτ:τ ≤ xaz) :
    2*xaO τ < (32/100:ℝ) ∧
      (7/100:ℝ) < 1 - 6*xaO τ ∧
      (229/1000:ℝ) < 1 - 5*xaO τ:=by
  have hm:=xio hτ
  obtain ⟨h₂,h₆,h₅⟩:=xpj
  constructor
  · linarith
  constructor <;> linarith
theorem xnQ {a b:ℝ} (hab:a < b) :
    Tendsto (fun B:ℝ => B^a/B^b) atTop (𝓝 0):=by
  have h:=tendsto_rpow_neg_atTop (sub_pos.mpr hab)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
  rw [← Real.rpow_sub hB]
  congr 1
  ring
theorem xey {k:ℕ} (hk:k < 1000) :
    Tendsto (fun B:ℝ => B^k/B^(1000:ℕ)) atTop (𝓝 0):=by
  have h:(k:ℝ) < (1000:ℝ):=by exact_mod_cast hk
  have hlim:=xnQ h
  change Tendsto (fun B:ℝ => B^(k:ℝ)/B^((1000:ℕ):ℝ))
    atTop (𝓝 0) at hlim
  simpa only [Real.rpow_natCast] using hlim
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology BigOperators
noncomputable def xaX (N y:ℝ):Finset ℕ:=
  (Nat.primesLE ⌊N⌋₊).filter (fun p => y < (p:ℝ))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xcQ (x:ℝ):ℝ:=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊,1/(p:ℝ)
theorem xfL (N:ℕ) :
    Nat.primesLE N = (Icc 2 N).filter Nat.Prime:=by
  apply Finset.ext
  intro p
  simp only [Nat.mem_primesLE,mem_filter,mem_Icc]
  constructor
  · rintro ⟨hle,hp⟩
    exact ⟨⟨hp.two_le,hle⟩,hp⟩
  · rintro ⟨⟨_,hle⟩,hp⟩
    exact ⟨hle,hp⟩
theorem xnj {N y:ℝ} (hy:0 ≤ y) :
    xaX N y = Nat.primesLE ⌊N⌋₊ \ Nat.primesLE ⌊y⌋₊:=by
  apply Finset.ext
  intro p
  rw [Finset.mem_sdiff]
  simp only [xaX,Finset.mem_filter,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpN,hp⟩,hpy⟩
    refine ⟨⟨hpN,hp⟩,?_⟩
    rintro ⟨hpy',_⟩
    exact (not_le_of_gt hpy) ((Nat.le_floor_iff hy).mp hpy')
  · rintro ⟨⟨hpN,hp⟩,hnot⟩
    refine ⟨⟨hpN,hp⟩,?_⟩
    by_contra h
    exact hnot ⟨Nat.le_floor (le_of_not_gt h),hp⟩
theorem xnk {N y:ℝ} (hy:0 ≤ y) (hyN:y ≤ N) :
    (∑ p ∈ xaX N y,1/(p:ℝ)) = xcQ N - xcQ y:=by
  have hsub:Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊N⌋₊:=by
    intro p hp
    obtain ⟨hpy,hp⟩:=Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpy.trans (Nat.floor_mono hyN),hp⟩
  rw [xnj hy]
  exact eq_sub_of_add_eq (sum_sdiff hsub)
namespace PublishedInputs
end PublishedInputs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def xaf {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) (S:Finset α):ℝ:=
  (∏ p ∈ S,q p) * ∏ p ∈ P \ S,(1 - q p)
theorem xbZ {α:Type*} [DecidableEq α]
    {P S:Finset α} {q:α → ℝ} (hS:S ⊆ P)
    (hq : ∀ p ∈ P,0 ≤ q p ∧ q p ≤ 1) :
    0 ≤ xaf P q S:=by
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun p hp => (hq p (hS hp)).1)
  · exact Finset.prod_nonneg (fun p hp => sub_nonneg.mpr (hq p
      (Finset.mem_sdiff.mp hp).1).2)
theorem xcM {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) :
    ∑ S ∈ P.powerset,xaf P q S = 1:=by
  simp only [xaf]
  rw [← Finset.prod_add]
  simp
theorem xeH {α:Type*} [DecidableEq α]
    (P:Finset α) (q v:α → ℝ) :
    ∑ S ∈ P.powerset,xaf P q S*(∏ p ∈ S,v p) =
      ∏ p ∈ P,(1 - q p+q p*v p):=by
  calc
    _ = ∑ S ∈ P.powerset,
        (∏ p ∈ S,q p*v p) * ∏ p ∈ P \ S,(1 - q p):=by
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.prod_mul_distrib]
      unfold xaf
      ring
    _ = _:=by rw [← Finset.prod_add]; congr 1; ext p; ring
theorem xdW {P:Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    {S T:Finset ℕ} (hS:S ⊆ P) (hT:T ⊆ P)
    (heq:(∏ p ∈ S,p) = ∏ p ∈ T,p):S = T:=by
  have hSF:=Nat.primeFactors_prod (fun p hp => hP p (hS hp))
  have hTF:=Nat.primeFactors_prod (fun p hp => hP p (hT hp))
  rw [← hSF,← hTF,heq]
noncomputable def xdo (P:Finset ℕ) (z:ℝ) (n:ℕ):ℝ:=
  ∑ S ∈ P.powerset,if (∏ p ∈ S,p) = n then
    xaf P (fun p => z/p) S else 0
theorem xnY {P S:Finset ℕ} (z:ℝ)
    (hP : ∀ p ∈ P,p.Prime) (hS:S ⊆ P) :
    xdo P z (∏ p ∈ S,p) =
      xaf P (fun p => z/p) S:=by
  classical
  unfold xdo
  rw [Finset.sum_eq_single S]
  · simp
  · intro T hT hTS
    have hne:(∏ p ∈ T,p) ≠ ∏ p ∈ S,p:=
      fun heq => hTS (xdW hP (Finset.mem_powerset.mp hT) hS heq)
    simp [hne]
  · intro hn
    exact False.elim (hn (Finset.mem_powerset.mpr hS))
theorem xoa {P:Finset ℕ} (z:ℝ) (n:ℕ)
    (hn:n ∉ P.powerset.image (fun S => ∏ p ∈ S,p)) :
    xdo P z n = 0:=by
  classical
  apply Finset.sum_eq_zero
  intro S hS
  have hne:(∏ p ∈ S,p) ≠ n:=fun heq =>
    hn (Finset.mem_image.mpr ⟨S,hS,heq⟩)
  simp [hne]
theorem xlS {α:Type*} [DecidableEq α]
    {S T:Finset α} (hT:T ⊆ S) (L R:ℝ) (hR:0 ≤ R) :
    (L*Real.sqrt R*(1/2:ℝ)^T.card) *
        (Real.sqrt R*(1/2:ℝ)^(S \ T).card) =
      L*R*(1/2:ℝ)^S.card:=by
  calc
    _ = L*(Real.sqrt R*Real.sqrt R) *
        ((1/2:ℝ)^T.card*(1/2:ℝ)^(S \ T).card):=by ring
    _ = _:=by
      rw [Real.mul_self_sqrt hR,← pow_add,add_comm T.card,
        Finset.card_sdiff_add_card_eq_card hT]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def xaE {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) (S:Finset α):ℝ:=
  (if S = ∅ then 1 - ∑ i ∈ P,q i else 0) +
    ∑ i ∈ P,if S = {i} then q i else 0
private theorem xii {α:Type*} [DecidableEq α]
    (P:Finset α) (w:α → ℝ) :
    (∑ S ∈ P.powerset,∑ i ∈ P,if S = {i} then w i else 0) = ∑ i ∈ P,w i:=by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_powerset,Finset.singleton_subset_iff,hi]
@[simp] theorem xkM {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) :
    xaE P q ∅ = 1 - ∑ i ∈ P,q i:=by
  simp [xaE]
theorem xkO {α:Type*} [DecidableEq α]
    {P:Finset α} (q:α → ℝ) {i:α} (hi:i ∈ P) :
    xaE P q {i} = q i:=by
  classical
  simp [xaE,Finset.singleton_inj,hi]
theorem xgJ {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) :
    ∑ S ∈ P.powerset,xaE P q S = 1:=by
  classical
  unfold xaE
  rw [Finset.sum_add_distrib,xii]
  simp
theorem xkN {α:Type*} [DecidableEq α]
    {P S:Finset α} {q:α → ℝ} (hq : ∀ i ∈ P,0 ≤ q i)
    (hsum : ∑ i ∈ P,q i ≤ 1):0 ≤ xaE P q S:=by
  unfold xaE
  apply add_nonneg
  · split_ifs <;> linarith
  · exact Finset.sum_nonneg (fun i hi => by split_ifs <;> simp_all)
private theorem xgP {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) (hq : ∀ i ∈ P,0 ≤ q i ∧ q i ≤ 1) :
    1 - ∑ i ∈ P,q i ≤ ∏ i ∈ P,(1 - q i):=by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert i P hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    have hqi:=hq i (Finset.mem_insert_self _ _)
    have hqP : ∀ j ∈ P,0 ≤ q j ∧ q j ≤ 1:=fun j hj => hq j (Finset.mem_insert_of_mem hj)
    have hmul:=mul_le_mul_of_nonneg_left (ih hqP) (sub_nonneg.mpr hqi.2)
    have hsum0:0 ≤ ∑ j ∈ P,q j:=Finset.sum_nonneg (fun j hj => (hqP j hj).1)
    nlinarith
private theorem xjn {α:Type*} [DecidableEq α]
    {P:Finset α} {q:α → ℝ} (hq : ∀ i ∈ P,0 ≤ q i ∧ q i ≤ 1)
    {i:α} (hi:i ∈ P):xaf P q {i} ≤ q i:=by
  have hp:(∏ j ∈ P \ {i},(1 - q j)) ≤ 1:=by
    apply Finset.prod_le_one
    · intro j hj
      exact sub_nonneg.mpr (hq j (Finset.mem_sdiff.mp hj).1).2
    · intro j hj
      linarith [(hq j (Finset.mem_sdiff.mp hj).1).1]
  simpa [xaf] using mul_le_mul_of_nonneg_left hp (hq i hi).1
private theorem xpo {α:Type*} [DecidableEq α]
    {P:Finset α} {q:α → ℝ} (hq : ∀ i ∈ P,0 ≤ q i ∧ q i ≤ 1)
    {i:α} (hi:i ∈ P) :
    q i - xaf P q {i} ≤ q i*(∑ j ∈ P,q j):=by
  have hqsub : ∀ j ∈ P \ {i},0 ≤ q j ∧ q j ≤ 1:=
    fun j hj => hq j (Finset.mem_sdiff.mp hj).1
  have hprod:=xgP (P \ {i}) q hqsub
  have hsum:(∑ j ∈ P \ {i},q j) ≤ ∑ j ∈ P,q j:=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun j hj _ => (hq j hj).1)
  have hmul:=mul_le_mul_of_nonneg_left hprod (hq i hi).1
  have hmul':=mul_le_mul_of_nonneg_left hsum (hq i hi).1
  simp only [xaf,Finset.prod_singleton] at *
  nlinarith
theorem xkP {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) (hq : ∀ i ∈ P,0 ≤ q i ∧ q i ≤ 1) :
    (∑ S ∈ P.powerset,|xaE P q S - xaf P q S|) =
      2 * ∑ i ∈ P,(q i - xaf P q {i}):=by
  classical
  have hpoint (S:Finset α) (hS:S ∈ P.powerset) :
      |xaE P q S - xaf P q S| =
      2*(∑ i ∈ P,if S = {i} then q i - xaf P q {i} else 0) -
        (xaE P q S - xaf P q S):=by
    by_cases hS0:S = ∅
    · subst S
      have he:=xgP P q hq
      simp only [xkM,xaf,Finset.prod_empty,
        Finset.sdiff_empty,one_mul] at *
      rw [abs_of_nonpos (by linarith)]
      simp
    · by_cases hs : ∃ i ∈ P,S = {i}
      · obtain ⟨i,hi,rfl⟩:=hs
        rw [xkO q hi,
          abs_of_nonneg (sub_nonneg.mpr (xjn hq hi))]
        simp only [Finset.singleton_inj]
        simp [hi]
        ring
      · have hne (i:α) (hi:i ∈ P):S ≠ {i}:=fun heq => hs ⟨i,hi,heq⟩
        have hcat:xaE P q S = 0:=by
          simp only [xaE,if_neg hS0,zero_add]
          exact Finset.sum_eq_zero (fun i hi => by simp [hne i hi])
        have hd:(∑ i ∈ P,if S = {i} then q i - xaf P q {i} else 0) = 0:=
          Finset.sum_eq_zero (fun i hi => by simp [hne i hi])
        rw [hcat,hd,zero_sub,abs_neg,
          abs_of_nonneg (xbZ (Finset.mem_powerset.mp hS) hq)]
        ring
  calc
    _ = ∑ S ∈ P.powerset,
        (2*(∑ i ∈ P,if S = {i} then q i - xaf P q {i} else 0) -
          (xaE P q S - xaf P q S)):=
      Finset.sum_congr rfl hpoint
    _ = _:=by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,xii]
      simp only [Finset.sum_sub_distrib,xgJ,xcM]
      ring
theorem xgK {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) (hq : ∀ i ∈ P,0 ≤ q i ∧ q i ≤ 1) :
    (∑ S ∈ P.powerset,|xaE P q S - xaf P q S|) ≤
      2*(∑ i ∈ P,q i)^2:=by
  rw [xkP P q hq]
  have h:=Finset.sum_le_sum (s:=P) (fun i hi => xpo hq hi)
  rw [← Finset.sum_mul] at h
  nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def xak {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι → Type*}
    (a : ∀ i,Ω i → ℝ) (x : ∀ i,Ω i):ℝ:=∏ i,a i (x i)
theorem xdC {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι → Type*}
    (a : ∀ i,Ω i → ℝ) (ha : ∀ i x,0 ≤ a i x) (x : ∀ i,Ω i) :
    0 ≤ xak a x:=
  Finset.prod_nonneg (fun i _ => ha i (x i))
theorem xdP {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι → Type*}
    [∀ i,Fintype (Ω i)] (a : ∀ i,Ω i → ℝ)
    (ha : ∀ i,∑ x,a i x = 1) : ∑ x,xak a x = 1:=by
  classical
  unfold xak
  rw [← Fintype.prod_sum]
  simp only [ha,Finset.prod_const_one]
private theorem xmg {ι:Type*} [Fintype ι] [DecidableEq ι]
    {Ω:ι → Type*} [∀ i,Fintype (Ω i)]
    (a b : ∀ i,Ω i → ℝ) (i:ι)
    (ha : ∀ j x,0 ≤ a j x) (ha1 : ∀ j,∑ x,a j x = 1)
    (hab : ∀ j,j ≠ i → ∀ x,a j x = b j x) :
    (∑ x,|xak a x - xak b x|) =
      ∑ y,|a i y - b i y|:=by
  classical
  let c : ∀ j,Ω j → ℝ:=fun j y => if j = i then |a j y - b j y| else a j y
  have hp (x : ∀ j,Ω j) :
      |xak a x - xak b x| = xak c x:=by
    have hr:(∏ j ∈ Finset.univ.erase i,a j (x j)) =
        ∏ j ∈ Finset.univ.erase i,b j (x j):=by
      apply Finset.prod_congr rfl
      intro j hj
      exact hab j (Finset.ne_of_mem_erase hj) (x j)
    have hcr:(∏ j ∈ Finset.univ.erase i,c j (x j)) =
        ∏ j ∈ Finset.univ.erase i,a j (x j):=by
      apply Finset.prod_congr rfl
      intro j hj
      simp [c,Finset.ne_of_mem_erase hj]
    unfold xak
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => b j (x j)) (Finset.mem_univ i),← hr,
      ← sub_mul,abs_mul,abs_of_nonneg (Finset.prod_nonneg (fun j _ => ha j (x j))),
      ← Finset.mul_prod_erase _ (fun j => c j (x j)) (Finset.mem_univ i),hcr]
    simp [c]
  simp_rw [hp]
  unfold xak
  rw [← Fintype.prod_sum]
  have hc (j:ι):(∑ y,c j y) = if j = i then (∑ y,|a j y - b j y|) else 1:=by
    by_cases hj:j = i
    · simp [c,hj]
    · simp [c,hj,ha1]
  simp_rw [hc]
  exact Fintype.prod_ite_eq' i (fun j => ∑ y,|a j y - b j y|)
theorem xfx {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι → Type*}
    [∀ i,Fintype (Ω i)] (a b : ∀ i,Ω i → ℝ)
    (ha : ∀ i x,0 ≤ a i x) (hb : ∀ i x,0 ≤ b i x)
    (ha1 : ∀ i,∑ x,a i x = 1) (hb1 : ∀ i,∑ x,b i x = 1) :
    (∑ x,|xak a x - xak b x|) ≤
      ∑ i,∑ y,|a i y - b i y|:=by
  classical
  let mix (s:Finset ι) : ∀ i,Ω i → ℝ:=fun i y => if i ∈ s then a i y else b i y
  have hm (s:Finset ι) (i:ι) (y:Ω i):0 ≤ mix s i y:=by
    dsimp [mix]
    split_ifs <;> [exact ha i y; exact hb i y]
  have hm1 (s:Finset ι) (i:ι) : ∑ y,mix s i y = 1:=by
    by_cases hi:i ∈ s <;> simp [mix,hi,ha1,hb1]
  have h (s:Finset ι) :
      (∑ x,|xak (mix s) x - xak b x|) ≤
        ∑ i ∈ s,∑ y,|a i y - b i y|:=by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert i s hi ih =>
      have heq:=xmg (mix (insert i s)) (mix s) i
        (hm _) (hm1 _) (by
          intro j hji y
          simp [mix,hji])
      have ht:(∑ x,|xak (mix (insert i s)) x - xak b x|) ≤
          (∑ x,|xak (mix (insert i s)) x - xak (mix s) x|) +
            ∑ x,|xak (mix s) x - xak b x|:=by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro x _
        exact abs_sub_le _ _ _
      rw [heq] at ht
      simp only [mix,Finset.mem_insert_self,↓reduceIte,hi] at ht
      rw [Finset.sum_insert hi]
      linarith
  simpa [mix] using h Finset.univ
theorem xmi {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι → Type*}
    [∀ i,Fintype (Ω i)] (a b : ∀ i,Ω i → ℝ)
    (ha : ∀ i x,0 ≤ a i x) (hb : ∀ i x,0 ≤ b i x)
    (ha1 : ∀ i,∑ x,a i x = 1) (hb1 : ∀ i,∑ x,b i x = 1)
    (F:(∀ i,Ω i) → ℂ) {L:ℝ} (hL:0 ≤ L) (hF : ∀ x,‖F x‖ ≤ L) :
    ‖(∑ x,(xak a x:ℂ)*F x) -
      (∑ x,(xak b x:ℂ)*F x)‖ ≤
      L * ∑ i,∑ y,|a i y - b i y|:=by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x,‖(xak a x:ℂ)*F x -
        (xak b x:ℂ)*F x‖:=norm_sum_le _ _
    _ ≤ ∑ x,|xak a x - xak b x| * L:=by
      apply Finset.sum_le_sum
      intro x _
      rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hF x) (abs_nonneg _)
    _ = L * ∑ x,|xak a x - xak b x|:=by
      rw [← Finset.sum_mul,mul_comm]
    _ ≤ _:=mul_le_mul_of_nonneg_left (xfx a b ha hb ha1 hb1) hL
noncomputable def xcX {ι α:Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (P:Finset α) (q:ι → α → ℝ) (x:ι → P.powerset):ℝ:=
  xak (fun i S => xaE P (q i) S.val) x
noncomputable def xcl {ι α:Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (P:Finset α) (q:ι → α → ℝ) (x:ι → P.powerset):ℝ:=
  xak (fun i S => xaf P (q i) S.val) x
theorem xkL {ι α:Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (P:Finset α) (q:ι → α → ℝ)
    (hq : ∀ i j,j ∈ P → 0 ≤ q i j ∧ q i j ≤ 1)
    (hsum : ∀ i,∑ j ∈ P,q i j ≤ 1)
    (F:(ι → P.powerset) → ℂ) {L:ℝ} (hL:0 ≤ L) (hF : ∀ x,‖F x‖ ≤ L) :
    ‖(∑ x,(xcX P q x:ℂ)*F x) -
      (∑ x,(xcl P q x:ℂ)*F x)‖ ≤
      2*L * ∑ i,(∑ j ∈ P,q i j)^2:=by
  classical
  have h:=xmi
    (fun i (S:P.powerset) => xaE P (q i) S.val)
    (fun i (S:P.powerset) => xaf P (q i) S.val)
    (fun i _ => xkN (fun j hj => (hq i j hj).1) (hsum i))
    (fun i S => xbZ (Finset.mem_powerset.mp S.property) (hq i))
    (fun i => by simpa only [Finset.sum_coe_sort] using xgJ P (q i))
    (fun i => by simpa only [Finset.sum_coe_sort] using xcM P (q i))
    F hL hF
  refine h.trans ?_
  calc
    _ ≤ L * ∑ i,2*(∑ j ∈ P,q i j)^2:=by
      apply mul_le_mul_of_nonneg_left _ hL
      apply Finset.sum_le_sum
      intro i _
      calc
        _ = ∑ S ∈ P.powerset,|xaE P (q i) S -
            xaf P (q i) S|:=Finset.sum_coe_sort _ _
        _ ≤ _:=xgK P (q i) (hq i)
    _ = _:=by rw [← Finset.mul_sum]; ring
private theorem xoj {α:Type*}
    (P:Finset α) (Q:Finset ℕ) :
    (∑ p:Q,(∑ _j ∈ P,1/(p.val:ℝ))^2) =
      (P.card:ℝ)^2 * ∑ p ∈ Q,1/(p:ℝ)^2:=by
  classical
  rw [show (∑ p:Q,(∑ _j ∈ P,1/(p.val:ℝ))^2) =
    ∑ p ∈ Q,(∑ _j ∈ P,1/(p:ℝ))^2 from
      Finset.sum_coe_sort Q (fun p => (∑ _j ∈ P,1/(p:ℝ))^2),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one_div,div_pow]
theorem xkK {α:Type*} [DecidableEq α]
    (P:Finset α) (Q:Finset ℕ)
    (hQ : ∀ p ∈ Q,p.Prime) (hcard : ∀ p ∈ Q,P.card ≤ p)
    (F:(Q → P.powerset) → ℂ) {L:ℝ} (hL:0 ≤ L) (hF : ∀ x,‖F x‖ ≤ L) :
    ‖(∑ x,(xcX P (fun (p:Q) _ => 1/(p.val:ℝ)) x:ℂ)*F x) -
      (∑ x,(xcl P (fun (p:Q) _ => 1/(p.val:ℝ)) x:ℂ)*F x)‖ ≤
      2*L*(P.card:ℝ)^2 * ∑ p ∈ Q,1/(p:ℝ)^2:=by
  classical
  have hq (p:Q) (j:α) (_hj:j ∈ P) :
      0 ≤ 1/(p.val:ℝ) ∧ 1/(p.val:ℝ) ≤ 1:=by
    have hp:=hQ p.val p.property
    have hp0:(0:ℝ) < p.val:=by exact_mod_cast hp.pos
    have hp1:(1:ℝ) ≤ p.val:=by exact_mod_cast hp.one_le
    exact ⟨by positivity,(div_le_one hp0).mpr hp1⟩
  have hs (p:Q):(∑ _j ∈ P,1/(p.val:ℝ)) ≤ 1:=by
    have hp0:(0:ℝ) < p.val:=by exact_mod_cast (hQ p.val p.property).pos
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one_div]
    exact (div_le_one hp0).mpr (by exact_mod_cast hcard p.val p.property)
  have h:=xkL P (fun (p:Q) _ => 1/(p.val:ℝ)) hq hs F hL hF
  rw [xoj] at h
  simpa only [mul_assoc] using h
noncomputable def xba (q:ℝ) (b:Bool):ℝ:=if b then q else 1 - q
theorem xgl (q:ℝ) : ∑ b,xba q b = 1:=by
  simp [xba]
theorem xgk {q:ℝ} (hq:0 ≤ q ∧ q ≤ 1) (b:Bool) :
    0 ≤ xba q b:=by
  cases b <;> simp only [xba,Bool.false_eq_true,↓reduceIte]
  · exact sub_nonneg.mpr hq.2
  · exact hq.1
theorem xji (q r:ℝ) :
    (∑ b,|xba q b - xba r b|) = 2 * |q - r|:=by
  simp only [Fintype.sum_bool,xba,Bool.false_eq_true,↓reduceIte]
  rw [show 1 - q - (1 - r) = -(q - r) by ring,abs_neg]
  ring
noncomputable def xbl {α:Type*} [DecidableEq α] (P:Finset α) :
    P.powerset ≃ (P → Bool) where
  toFun S i:=decide (i.val ∈ S.val)
  invFun f:=⟨P.filter (fun i => ∃ hi:i ∈ P,f ⟨i,hi⟩ = true),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  left_inv S:=by
    apply Subtype.ext
    ext i
    simp only [Finset.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨_,_,hi⟩
      exact hi
    · intro hi
      have hiP:=Finset.mem_powerset.mp S.property hi
      exact ⟨hiP,hiP,hi⟩
  right_inv f:=by
    funext i
    change decide (i.val ∈ P.filter (fun j => ∃ hj:j ∈ P,f ⟨j,hj⟩ = true)) = f i
    cases hf:f i <;> simp [Finset.mem_filter,i.property,hf]
theorem xei {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) (S:P.powerset) :
    xak (fun (i:P) => xba (q i.val)) (xbl P S) =
      xaf P q S.val:=by
  classical
  have hp:xak (fun (i:P) => xba (q i.val))
      (xbl P S) = ∏ i:P,if i.val ∈ S.val then q i.val else 1 - q i.val:=by
    unfold xak
    apply Finset.prod_congr rfl
    intro i _
    simp [xba,xbl]
  rw [hp,show (∏ i:P,if i.val ∈ S.val then q i.val else 1 - q i.val) =
    ∏ i ∈ P,if i ∈ S.val then q i else 1 - q i from
      Finset.prod_coe_sort P (fun i => if i ∈ S.val then q i else 1 - q i),Finset.prod_ite]
  have hs:P.filter (fun i => i ∈ S.val) = S.val:=by
    ext i
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun hi => Finset.mem_powerset.mp S.property hi)
  have hc:P.filter (fun i => i ∉ S.val) = P \ S.val:=by
    ext i
    simp
  rw [hs,hc]
  rfl
theorem xjk {α:Type*} [DecidableEq α]
    (P:Finset α) (q r:α → ℝ)
    (hq : ∀ i ∈ P,0 ≤ q i ∧ q i ≤ 1) (hr : ∀ i ∈ P,0 ≤ r i ∧ r i ≤ 1) :
    (∑ S ∈ P.powerset,|xaf P q S - xaf P r S|) ≤
      2 * ∑ i ∈ P,|q i - r i|:=by
  classical
  have h:=xfx
    (fun (i:P) => xba (q i.val))
    (fun (i:P) => xba (r i.val))
    (fun i b => xgk (hq i.val i.property) b)
    (fun i b => xgk (hr i.val i.property) b)
    (fun i => xgl (q i.val)) (fun i => xgl (r i.val))
  rw [← (xbl P).sum_comp
    (fun x => |xak (fun (i:P) => xba (q i.val)) x -
      xak (fun (i:P) => xba (r i.val)) x|)] at h
  simp_rw [xei,xji] at h
  have hl:(∑ S:P.powerset,|xaf P q S.val - xaf P r S.val|) =
      ∑ S ∈ P.powerset,|xaf P q S - xaf P r S|:=
    Finset.sum_coe_sort P.powerset (fun S => |xaf P q S - xaf P r S|)
  rw [hl,show (∑ i:P,2 * |q i.val - r i.val|) = ∑ i ∈ P,2 * |q i - r i| from
    Finset.sum_coe_sort P (fun i => 2 * |q i - r i|),← Finset.mul_sum] at h
  exact h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def xaU {A B:Type*} [Fintype A]
    (a:A → ℝ) (f:A → B) (y:B):ℝ:=by
  classical
  exact ∑ x,if f x = y then a x else 0
theorem xmm {A B:Type*} [Fintype A] [Fintype B]
    (a:A → ℝ) (f:A → B) (F:B → ℂ) :
    (∑ y,(xaU a f y:ℂ)*F y) = ∑ x,(a x:ℂ)*F (f x):=by
  classical
  calc
    _ = ∑ y,∑ x,if f x = y then (a x:ℂ)*F y else 0:=by
      apply Finset.sum_congr rfl
      intro y _
      rw [xaU,Complex.ofReal_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> simp
    _ = ∑ x,∑ y,if f x = y then (a x:ℂ)*F y else 0:=Finset.sum_comm
    _ = _:=by
      apply Finset.sum_congr rfl
      intro x _
      simp
theorem xmh {ι:Type*} [Fintype ι] [DecidableEq ι]
    {A B:ι → Type*} [∀ i,Fintype (A i)] [∀ i,Fintype (B i)]
    (a : ∀ i,A i → ℝ) (f : ∀ i,A i → B i) (y : ∀ i,B i) :
    xak (fun i => xaU (a i) (f i)) y =
      xaU (xak a) (fun x i => f i (x i)) y:=by
  classical
  unfold xak xaU
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h:(fun i => f i (x i)) = y
  · rw [if_pos h]
    apply Finset.prod_congr rfl
    intro i _
    rw [if_pos (congrFun h i)]
  · rw [if_neg h]
    have hne : ∃ i,f i (x i) ≠ y i:=by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    obtain ⟨i,hi⟩:=hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
theorem xfy {ι:Type*} [Fintype ι] [DecidableEq ι]
    {A B:ι → Type*} [∀ i,Fintype (A i)] [∀ i,Fintype (B i)]
    (a : ∀ i,A i → ℝ) (f : ∀ i,A i → B i) (F:(∀ i,B i) → ℂ) :
    (∑ y,(xak (fun i => xaU (a i) (f i)) y:ℂ)*F y) =
      ∑ x,(xak a x:ℂ)*F (fun i => f i (x i)):=by
  simp_rw [xmh]
  exact xmm _ _ _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xec (Q:Finset ℕ) {N:ℕ} (hN:N ≠ 0)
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
theorem xhz {x:ℝ} (hx:0 ≤ x) (hxhalf:x ≤ 1/2) :
    |Real.log (1 - x)+x| ≤ 2*x^2:=by
  have habs : |x| < 1:=by rw [abs_of_nonneg hx]; linarith
  have h:=Real.abs_log_sub_add_sum_range_le habs 1
  have hbase : |Real.log (1 - x)+x| ≤ x^2/(1 - x):=by
    simpa [abs_of_nonneg hx,add_comm] using h
  have hden:0 < 1 - x:=by linarith
  apply hbase.trans
  apply (div_le_iff₀ hden).mpr
  nlinarith [sq_nonneg x,mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2*x by linarith)]
theorem xms {ι:Type*} (P:Finset ι) (x:ι → ℝ)
    (hx : ∀ i ∈ P,0 ≤ x i ∧ x i ≤ 1/2) :
    |Real.log (∏ i ∈ P,(1 - x i)) + ∑ i ∈ P,x i| ≤ 2 * ∑ i ∈ P,(x i)^2:=by
  rw [Real.log_prod (fun i hi => by linarith [(hx i hi).2]),← sum_add_distrib]
  calc
    _ ≤ ∑ i ∈ P,|Real.log (1 - x i)+x i|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ P,2*(x i)^2:=sum_le_sum fun i hi =>
      xhz (hx i hi).1 (hx i hi).2
    _ = _:=(mul_sum _ _ _).symm
theorem xoh (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) {N:ℕ} (hN:N ≠ 0)
    (hcut : ∀ p ∈ P,N < p) :
    |Real.log (∏ p ∈ P,(1 - z/(p:ℝ)))+z * ∑ p ∈ P,1/(p:ℝ)| ≤
      2*z^2/(N:ℝ):=by
  have hx (p:ℕ) (hp:p ∈ P):0 ≤ z/(p:ℝ) ∧ z/(p:ℝ) ≤ 1/2:=by
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hP p hp).pos
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hP p hp).two_le
    exact ⟨div_nonneg hz hp0.le,(div_le_iff₀ hp0).mpr (by linarith)⟩
  have h:=xms P (fun p => z/(p:ℝ)) hx
  have heq:(∑ p ∈ P,(z/(p:ℝ))^2) = z^2 * ∑ p ∈ P,1/(p:ℝ)^2:=by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    simp only [div_pow,mul_one_div]
  rw [heq] at h
  have hlin:(∑ p ∈ P,z/(p:ℝ)) = z * ∑ p ∈ P,1/(p:ℝ):=by
    simp only [mul_sum,mul_one_div]
  rw [hlin] at h
  calc
    _ ≤ 2*(z^2 * ∑ p ∈ P,1/(p:ℝ)^2):=h
    _ ≤ 2*(z^2*(1/(N:ℝ))):=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (xec P hN hcut) (sq_nonneg z))
        (by norm_num)
    _ = _:=by ring
theorem xhq {ι:Type*} (P:Finset ι) (x:ι → ℝ)
    (hx : ∀ i ∈ P,0 ≤ x i ∧ x i ≤ 1/2) :
    (∏ i ∈ P,(1 - x i)⁻¹) ≤ Real.exp (2 * ∑ i ∈ P,x i):=by
  have hpoint (i:ι) (hi:i ∈ P):(1 - x i)⁻¹ ≤ Real.exp (2*x i):=by
    have hpos:0 < 1 - x i:=by linarith [(hx i hi).2]
    have herr:=xhz (hx i hi).1 (hx i hi).2
    have hlog:Real.log ((1 - x i)⁻¹) ≤ 2*x i:=by
      rw [Real.log_inv]
      have hmul:=mul_nonneg (hx i hi).1 (show 0 ≤ 1 - 2*x i by linarith [(hx i hi).2])
      nlinarith [(abs_le.mp herr).1]
    calc
      _ = Real.exp (Real.log ((1 - x i)⁻¹)):=(Real.exp_log (inv_pos.mpr hpos)).symm
      _ ≤ _:=Real.exp_le_exp.mpr hlog
  calc
    _ ≤ ∏ i ∈ P,Real.exp (2*x i):=Finset.prod_le_prod
      (fun i hi => inv_nonneg.mpr (by linarith [(hx i hi).2])) hpoint
    _ = Real.exp (∑ i ∈ P,2*x i):=(Real.exp_sum P (fun i => 2*x i)).symm
    _ = _:=by rw [← mul_sum]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xbm (P:Finset ℕ) (z:ℝ):ℝ:=
  ∏ p ∈ P,(1 - z/(p:ℝ))
theorem xhN
    (hM:PublishedInputs.xaG) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ X Y:ℝ,2 ≤ X → X ≤ Y →
      |(∑ p ∈ xaX Y X,1/(p:ℝ)) -
        (Real.log (Real.log Y) - Real.log (Real.log X))| ≤
        C/Real.log Y+C/Real.log X:=by
  obtain ⟨M,C,hC,hbound⟩:=hM
  refine ⟨C,hC,fun X Y hX hXY => ?_⟩
  have hY:2 ≤ Y:=hX.trans hXY
  have h₁ : |xcQ X - Real.log (Real.log X) - M| ≤ C/Real.log X:=by
    simpa [xcQ,xfL] using hbound X hX
  have h₂ : |xcQ Y - Real.log (Real.log Y) - M| ≤ C/Real.log Y:=by
    simpa [xcQ,xfL] using hbound Y hY
  rw [xnk (by linarith) hXY]
  calc
    _ = |(xcQ Y - Real.log (Real.log Y) - M) -
        (xcQ X - Real.log (Real.log X) - M)|:=by congr 1; ring
    _ ≤ |xcQ Y - Real.log (Real.log Y) - M| +
        |xcQ X - Real.log (Real.log X) - M|:=abs_sub _ _
    _ ≤ _:=add_le_add h₂ h₁
theorem xnV
    (hM:PublishedInputs.xaG) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ (N:ℕ) (Y z:ℝ),2 ≤ N → (N:ℝ) ≤ Y →
      0 ≤ z → z ≤ 1 →
      |Real.log (xbm (xaX Y N) z) +
        z*Real.log (Real.log Y/Real.log N)| ≤
        2*z^2/(N:ℝ)+z*(C/Real.log Y+C/Real.log N):=by
  obtain ⟨C,hC,hinterval⟩:=xhN hM
  refine ⟨C,hC,fun N Y z hN hNY hz hz1 => ?_⟩
  have hNreal:(2:ℝ) ≤ N:=by exact_mod_cast hN
  have hlogN:0 < Real.log N:=Real.log_pos (by linarith)
  have hlogY:0 < Real.log Y:=Real.log_pos (by linarith)
  have hP : ∀ p ∈ xaX Y (N:ℝ),p.Prime:=by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hcut : ∀ p ∈ xaX Y (N:ℝ),N < p:=by
    intro p hp
    exact_mod_cast (mem_filter.mp hp).2
  have h₁:=xoh (xaX Y N) hP hz hz1
    (show N ≠ 0 by omega) hcut
  have h₂:=hinterval (N:ℝ) Y hNreal hNY
  have hlog:Real.log (Real.log Y/Real.log N) =
      Real.log (Real.log Y) - Real.log (Real.log N):=
    Real.log_div hlogY.ne' hlogN.ne'
  let S:=∑ p ∈ xaX Y (N:ℝ),1/(p:ℝ)
  change |Real.log (xbm (xaX Y N) z)+z*Real.log (Real.log Y/Real.log N)| ≤ _
  calc
    _ = |(Real.log (xbm (xaX Y N) z)+z*S) +
        z*(Real.log (Real.log Y/Real.log N) - S)|:=by congr 1; ring
    _ ≤ |Real.log (xbm (xaX Y N) z)+z*S| +
        |z*(Real.log (Real.log Y/Real.log N) - S)|:=abs_add_le _ _
    _ ≤ 2*z^2/(N:ℝ)+z*(C/Real.log Y+C/Real.log N):=by
      apply add_le_add h₁
      rw [abs_mul,abs_of_nonneg hz,abs_sub_comm,hlog]
      exact mul_le_mul_of_nonneg_left h₂ hz
theorem xnW
    (hM:PublishedInputs.xaG)
    (N:ℕ → ℕ) (Y:ℕ → ℝ) (hN:Tendsto N atTop atTop)
    (hY:Tendsto Y atTop atTop) (hNY : ∀ᶠ B in atTop,(N B:ℝ) ≤ Y B)
    {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) :
    Tendsto (fun B => xbm (xaX (Y B) (N B)) z *
      (Real.log (Y B)/Real.log (N B))^z) atTop (𝓝 1):=by
  obtain ⟨C,_,hbound⟩:=xnV hM
  have hNreal:Tendsto (fun B => (N B:ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp hN
  have hlim:Tendsto (fun B => 2*z^2/(N B:ℝ) +
      z*(C/Real.log (Y B)+C/Real.log (N B))) atTop (𝓝 0):=by
    have h₁:=(tendsto_const_nhds:Tendsto (fun _:ℕ => 2*z^2) atTop (𝓝 (2*z^2))).div_atTop hNreal
    have h₂:=(tendsto_const_nhds:Tendsto (fun _:ℕ => C) atTop (𝓝 C)).div_atTop
      (Real.tendsto_log_atTop.comp hY)
    have h₃:=(tendsto_const_nhds:Tendsto (fun _:ℕ => C) atTop (𝓝 C)).div_atTop
      (Real.tendsto_log_atTop.comp hNreal)
    simpa using h₁.add ((h₂.add h₃).const_mul z)
  let E:=fun B => Real.log (xbm (xaX (Y B) (N B)) z) +
    z*Real.log (Real.log (Y B)/Real.log (N B))
  have hE:Tendsto E atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
    filter_upwards [hN.eventually (eventually_ge_atTop 2),hNY] with B hNB hNYB
    simpa [E,Real.norm_eq_abs] using hbound (N B) (Y B) z hNB hNYB hz hz1
  have hexp:=Real.continuous_exp.continuousAt.tendsto.comp hE
  have heq:(fun B => Real.exp (E B)) =ᶠ[atTop]
      (fun B => xbm (xaX (Y B) (N B)) z *
        (Real.log (Y B)/Real.log (N B))^z):=by
    filter_upwards [hN.eventually (eventually_ge_atTop 2),hNY] with B hNB hNYB
    have hN2:(2:ℝ) ≤ N B:=by exact_mod_cast hNB
    have hlogN:0 < Real.log (N B):=Real.log_pos (by linarith)
    have hlogY:0 < Real.log (Y B):=Real.log_pos (by linarith)
    have hprod:0 < xbm (xaX (Y B) (N B)) z:=by
      apply prod_pos
      intro p hp
      have hprime:=(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
      have hp0:(0:ℝ) < p:=by exact_mod_cast hprime.pos
      have hp2:(2:ℝ) ≤ p:=by exact_mod_cast hprime.two_le
      have hfrac:z/(p:ℝ) < 1:=(div_lt_one hp0).mpr (by linarith)
      linarith
    dsimp [E]
    rw [Real.exp_add,Real.exp_log hprod,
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
noncomputable def xct (P:Finset ℕ) (q:ℕ → ℝ) (S:Finset ℕ):ℝ:=
  (∏ p ∈ P,(1 - q p)) * ∏ p ∈ S,q p
theorem xpT {P S:Finset ℕ} (q:ℕ → ℝ) (hS:S ⊆ P) :
    xct P q S = xaf P q S * ∏ p ∈ S,(1 - q p):=by
  unfold xct xaf
  rw [← prod_sdiff hS (f:=fun p => 1 - q p)]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset ArithmeticFunction
theorem xeW (S:Finset ℕ) (hS : ∀ p ∈ S,p.Prime) :
    Squarefree (∏ p ∈ S,p):=by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq)
  · exact fun p hp => (hS p hp).squarefree
theorem xeV (S:Finset ℕ) (hS : ∀ p ∈ S,p.Prime) :
    cardFactors (∏ p ∈ S,p) = S.card:=by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
      have hpprime:=hS p (mem_insert_self p S)
      have hrest : ∀ q ∈ S,q.Prime:=fun q hq => hS q (mem_insert_of_mem hq)
      rw [prod_insert hp,cardFactors_mul hpprime.ne_zero
        (prod_ne_zero_iff.mpr (fun q hq => (hrest q hq).ne_zero)),
        cardFactors_apply_prime hpprime,ih hrest,card_insert_of_notMem hp]
      omega
theorem xpS {P S E:Finset ℕ} (z:ℝ)
    (hP : ∀ p ∈ P,p.Prime) (hS:S ⊆ P) (hE:Disjoint S E) :
    xct P (fun p => z/p) S =
      xbm P z*xbk E z (∏ p ∈ S,p)/(∏ p ∈ S,p:ℕ):=by
  have hSP : ∀ p ∈ S,p.Prime:=fun p hp => hP p (hS hp)
  have hrough:xbk E z (∏ p ∈ S,p) = z^S.card:=by
    simp only [xbk,ArithmeticFunction.coe_mk,Nat.primeFactors_prod hSP,
      hE,if_pos,xcH,xeW S hSP,
      xeV S hSP]
  rw [hrough]
  simp only [xct,xbm,prod_div_distrib,prod_const,Nat.cast_prod]
  ring
noncomputable def xfe (P:Finset ℕ) (z:ℝ) (n:ℕ):ℝ:=
  ∑ S ∈ P.powerset,if (∏ p ∈ S,p) = n then
    xct P (fun p => z/p) S else 0
theorem xil {P S:Finset ℕ} (z:ℝ)
    (hP : ∀ p ∈ P,p.Prime) (hS:S ⊆ P) :
    xfe P z (∏ p ∈ S,p) = xct P (fun p => z/p) S:=by
  classical
  unfold xfe
  rw [sum_eq_single S]
  · simp
  · intro T hT hTS
    have hne:(∏ p ∈ T,p) ≠ ∏ p ∈ S,p:=
      fun heq => hTS (xdW hP (mem_powerset.mp hT) hS heq)
    simp [hne]
  · intro hn
    exact False.elim (hn (mem_powerset.mpr hS))
theorem xpQ {P:Finset ℕ} (z:ℝ) (n:ℕ)
    (hn:n ∉ P.powerset.image (fun S => ∏ p ∈ S,p)) :
    xfe P z n = 0:=by
  classical
  apply sum_eq_zero
  intro S hS
  have hne:(∏ p ∈ S,p) ≠ n:=fun heq => hn (mem_image.mpr ⟨S,hS,heq⟩)
  simp [hne]
theorem xpR {U:ℝ} {N n:ℕ}
    (hnU:(n:ℝ) ≤ U) (z:ℝ) :
    xfe (xaX U N) z n =
      xbm (xaX U N) z*xbk (Nat.primesLE N) z n/n:=by
  classical
  let P:=xaX U N
  have hP : ∀ p ∈ P,p.Prime:=fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  by_cases hn:n ∈ P.powerset.image (fun S => ∏ p ∈ S,p)
  · obtain ⟨S,hSP,hSn⟩:=mem_image.mp hn
    have hS:S ⊆ P:=mem_powerset.mp hSP
    have hd:Disjoint S (Nat.primesLE N):=by
      apply disjoint_left.mpr
      intro p hp hsmall
      have hgt:(N:ℝ) < p:=(mem_filter.mp (hS hp)).2
      have hle:p ≤ N:=(Nat.mem_primesLE.mp hsmall).1
      exact (not_lt_of_ge (by exact_mod_cast hle)) hgt
    rw [← hSn,xil z hP hS]
    exact xpS z hP hS hd
  · rw [xpQ z n hn]
    by_cases hd:Disjoint n.primeFactors (Nat.primesLE N)
    · by_cases hsq:Squarefree n
      · have hsub:n.primeFactors ⊆ P:=by
          intro p hp
          have hpprime:=Nat.prime_of_mem_primeFactors hp
          have hpn:p ≤ n:=Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.dvd_of_mem_primeFactors hp)
          have hpU:(p:ℝ) ≤ U:=(by exact_mod_cast hpn:(p:ℝ) ≤ n).trans hnU
          have hpN:N < p:=by
            by_contra hnot
            exact disjoint_left.mp hd hp (Nat.mem_primesLE.mpr ⟨by omega,hpprime⟩)
          exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hpU,hpprime⟩,by exact_mod_cast hpN⟩
        exact False.elim (hn (mem_image.mpr ⟨n.primeFactors,mem_powerset.mpr hsub,
          Nat.prod_primeFactors_of_squarefree hsq⟩))
      · simp [xbk,hd,xcH,hsq]
    · simp [xbk,hd]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Asymptotics
open scoped Topology
def xab (B:ℕ):ℕ:=B^1000
noncomputable def xcL (B:ℕ):ℝ:=Real.exp (4*(B:ℝ))
noncomputable def xay (B:ℕ):ℝ:=
  (B:ℝ)/(1000*Real.log B)
noncomputable def xaa (B:ℕ):Finset ℕ:=
  xaX (xcL B) (xab B)
theorem xge:Tendsto xab atTop atTop:=
  tendsto_pow_atTop (by norm_num:(1000:ℕ) ≠ 0)
theorem xiZ:Tendsto xcL atTop atTop:=
  Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num:(0:ℝ) < 4))
theorem xiY :
    ∀ᶠ B in atTop,(xab B:ℝ) ≤ xcL B:=by
  have h:=(isLittleO_pow_exp_pos_mul_atTop 1000 (by norm_num:(0:ℝ) < 4)).def
    (by norm_num:(0:ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with B hB
  have hpow:(0:ℝ) ≤ (B:ℝ)^1000:=pow_nonneg (Nat.cast_nonneg B) _
  simpa only [Real.norm_eq_abs,abs_of_nonneg hpow,
    abs_of_pos (Real.exp_pos _),one_mul,xab,xcL,
    Nat.cast_pow] using hB
theorem xdM {B:ℕ} (hB:1 < B):0 < xay B:=by
  have hBreal:(1:ℝ) < B:=by exact_mod_cast hB
  exact div_pos (by linarith) (mul_pos (by norm_num) (Real.log_pos hBreal))
theorem xgh:Tendsto xay atTop atTop:=by
  have hlim:Tendsto (fun B:ℕ => 1000*(Real.log B/(B:ℝ)))
      atTop (𝓝 0):=by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul 1000
  have hpos : ∀ᶠ B:ℕ in atTop,0 < 1000*(Real.log B/(B:ℝ)):=by
    filter_upwards [eventually_gt_atTop 1] with B hB
    have hBreal:(1:ℝ) < B:=by exact_mod_cast hB
    exact mul_pos (by norm_num) (div_pos (Real.log_pos hBreal) (by linarith))
  have hgt:Tendsto (fun B:ℕ => 1000*(Real.log B/(B:ℝ)))
      atTop (𝓝[>] 0):=tendsto_nhdsWithin_iff.mpr ⟨hlim,hpos⟩
  convert! hgt.inv_tendsto_nhdsGT_zero using 1
  ext B
  simp only [xay,Pi.inv_apply,mul_inv_rev,inv_div]
  ring
theorem xja (B:ℕ) :
    Real.log (xcL B)/Real.log (xab B) =
      4*xay B:=by
  simp only [xcL,Real.log_exp,xab,Nat.cast_pow,
    Real.log_pow,xay]
  ring
theorem xgj
    (hM:PublishedInputs.xaG)
    {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) :
    Tendsto (fun B => xbm (xaa B) z *
      xay B^z) atTop (𝓝 ((4:ℝ)^(-z))):=by
  have h:=xnW hM xab xcL
    xge xiZ xiY hz hz1
  simp_rw [xja] at h
  have hdiv:=h.div_const ((4:ℝ)^z)
  have heq:(fun B => xbm (xaX (xcL B)
      (xab B)) z*(4*xay B)^z/(4:ℝ)^z)
      =ᶠ[atTop] (fun B => xbm (xaa B) z*xay B^z):=by
    filter_upwards [eventually_gt_atTop 1] with B hB
    rw [Real.mul_rpow (by norm_num:(0:ℝ) ≤ 4) (xdM hB).le]
    change _ = xbm (xaX (xcL B) (xab B)) z*_
    have hfour:(4:ℝ)^z ≠ 0:=(Real.rpow_pos_of_pos (by norm_num) z).ne'
    field_simp
  simpa [Real.rpow_neg (by norm_num:(0:ℝ) ≤ 4)] using hdiv.congr' heq
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xao (B:ℕ) : ∀ p ∈ xaa B,p.Prime:=by
  intro p hp
  exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
theorem xeF {B:ℕ} (hB:1 < B) :
    xay B*Real.log (xab B) = B:=by
  have hBreal:(1:ℝ) < B:=by exact_mod_cast hB
  have hlog:Real.log B ≠ 0:=(Real.log_pos hBreal).ne'
  simp only [xay,xab,Nat.cast_pow,Real.log_pow]
  norm_num
  field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def xer (hit retained:Bool):ℝ:=
  if hit then xba (1/2) retained else if retained then 0 else 1
theorem xlP (q:ℝ) (b:Bool) :
    (∑ hit,xba q hit*xer hit b) = xba (q/2) b:=by
  cases b <;> simp [xer,xba] <;> ring
noncomputable def xfj {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι → ℝ) (x:ι → Bool):ℝ:=xak (fun i => xba (q i)) x
noncomputable def xdN {ι:Type*} [Fintype ι] [DecidableEq ι]
    (x y:ι → Bool):ℝ:=xak (fun i => xer (x i)) y
theorem xlQ {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι → ℝ) (y:ι → Bool) :
    (∑ x,xfj q x*xdN x y) =
      xfj (fun i => q i/2) y:=by
  classical
  simp only [xfj,xdN,xak,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i hit => xba (q i) hit *
    xer hit (y i))]
  simp_rw [xlP]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xaM (B:ℕ):ℝ:=
  Real.log (xab B)*xay B^(1/2:ℝ)
noncomputable def xaC (B n:ℕ):ℝ:=
  xaM B*xbk (Nat.primesLE (xab B)) (1/2) n
theorem xdj (B:ℕ):0 ≤ xaM B:=by
  unfold xaM
  exact mul_nonneg (Real.log_natCast_nonneg _) (Real.rpow_nonneg
    (div_nonneg (Nat.cast_nonneg B) (mul_nonneg (by norm_num) (Real.log_natCast_nonneg B))) _)
theorem xcz (B n:ℕ):0 ≤ xaC B n:=by
  have hs:=xdj B
  unfold xaC xbk xcH
  simp only [ArithmeticFunction.coe_mk]
  split_ifs <;> positivity
theorem xkY : ∀ᶠ B:ℕ in atTop,xaM B ≤ B:=by
  filter_upwards [xgh.eventually_ge_atTop 1,eventually_gt_atTop 1] with B hR hB
  have hp:xay B^(1/2:ℝ) ≤ xay B:=by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hR (by norm_num:(1/2:ℝ) ≤ 1))
  calc
    xaM B ≤ Real.log (xab B)*xay B:=
      mul_le_mul_of_nonneg_left hp (Real.log_natCast_nonneg _)
    _ = B:=by rw [mul_comm,xeF hB]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
def xch (Z:ℕ):Finset ℕ:=(Nat.primesLE Z).filter (fun p => 6 ≤ p)
noncomputable def xbV (P p:ℕ):ℝ:=if p ≤ P then 0 else 1/2
noncomputable def xbx (P p:ℕ):ℝ:=(1 - xbV P p)/p
theorem xdd (P p:ℕ) :
    0 ≤ xbV P p ∧ xbV P p ≤ 1:=by
  unfold xbV
  split_ifs <;> norm_num
theorem xdZ (P p:ℕ) (hp:p.Prime) :
    0 ≤ xbx P p ∧ xbx P p ≤ 1/(p:ℝ) ∧
      xbx P p ≤ 1:=by
  have hp1:(1:ℝ) ≤ p:=by exact_mod_cast hp.one_le
  have hp0:(0:ℝ) < p:=by linarith
  have hθ:=xdd P p
  have hle:xbx P p ≤ 1/(p:ℝ):=by
    unfold xbx
    exact div_le_div_of_nonneg_right (by linarith) hp0.le
  exact ⟨div_nonneg (by linarith) hp0.le,hle,
    hle.trans ((div_le_one hp0).mpr hp1)⟩
theorem xph {P Z:ℕ} (hPZ:P ≤ Z) :
    (∑ p ∈ Nat.primesLE Z,xbx P p) = (1/2:ℝ) *
      ((∑ p ∈ Nat.primesLE Z,1/(p:ℝ))+(∑ p ∈ Nat.primesLE P,1/(p:ℝ))):=by
  classical
  have hfilter:(Nat.primesLE Z).filter (fun p => p ≤ P) = Nat.primesLE P:=by
    ext p
    simp only [mem_filter,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_,hp⟩,hle⟩
      exact ⟨hle,hp⟩
    · rintro ⟨hle,hp⟩
      exact ⟨⟨hle.trans hPZ,hp⟩,hle⟩
  have heq (p:ℕ):xbx P p = (1/2:ℝ)*(1/(p:ℝ)) +
      (1/2:ℝ)*(if p ≤ P then 1/(p:ℝ) else 0):=by
    unfold xbx xbV
    split_ifs <;> ring
  simp_rw [heq]
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,hfilter]
  ring
theorem xpg (P Z:ℕ) :
    (∑ p ∈ Nat.primesLE Z,xbx P p) ≤
      (∑ p ∈ xch Z,xbx P p)+6:=by
  classical
  let S:=(Nat.primesLE Z).filter (fun p => ¬6 ≤ p)
  have hcard:S.card ≤ 6:=by
    apply le_trans (card_le_card (show S ⊆ range 6 from fun p hp =>
      mem_range.mpr (Nat.lt_of_not_ge (mem_filter.mp hp).2)))
    simp
  have hsum:(∑ p ∈ S,xbx P p) ≤ 6:=by
    calc
      _ ≤ ∑ _p ∈ S,(1:ℝ):=sum_le_sum (fun p hp =>
        (xdZ P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
      _ = S.card:=by simp
      _ ≤ 6:=by exact_mod_cast hcard
  have heq:=sum_filter_add_sum_filter_not (Nat.primesLE Z) (fun p => 6 ≤ p)
    (xbx P)
  change (∑ p ∈ xch Z,xbx P p)+(∑ p ∈ S,xbx P p) = _ at heq
  linarith
noncomputable def xcG (P Z:ℕ):ℝ:=
  ∏ p ∈ xch Z,(1 - xbx P p)
theorem xpf
    (hM:PublishedInputs.xaG) :
    ∃ C:ℝ,0 < C ∧ ∀ P Z:ℕ,2 ≤ P → P ≤ Z →
      xcG P Z^2*Real.log P*Real.log Z ≤ C:=by
  obtain ⟨M,A,hA,hMertens⟩:=hM
  let K:=M - A/Real.log 2
  have hlow (N:ℕ) (hN:2 ≤ N) :
      Real.log (Real.log N)+K ≤ ∑ p ∈ Nat.primesLE N,1/(p:ℝ):=by
    have hN2:(2:ℝ) ≤ N:=by exact_mod_cast hN
    have h:=(abs_le.mp (hMertens N hN2)).1
    rw [Nat.floor_natCast,← xfL] at h
    have hdiv:=div_le_div_of_nonneg_left hA (Real.log_pos (by norm_num:(1:ℝ) < 2))
      (Real.log_le_log (by norm_num) hN2)
    dsimp [K]
    linarith
  refine ⟨Real.exp (12 - 2*K),Real.exp_pos _,?_⟩
  intro P Z hP hPZ
  have hZ:2 ≤ Z:=hP.trans hPZ
  have hlP:0 < Real.log P:=Real.log_pos (by exact_mod_cast (by omega:1 < P))
  have hlZ:0 < Real.log Z:=Real.log_pos (by exact_mod_cast (by omega:1 < Z))
  let S:=∑ p ∈ xch Z,xbx P p
  have hS:(1/2:ℝ)*(Real.log (Real.log P)+Real.log (Real.log Z))+K - 6 ≤ S:=by
    have hrem:=xpg P Z
    rw [xph hPZ] at hrem
    dsimp [S]
    linarith [hlow P hP,hlow Z hZ]
  have hd0:0 ≤ xcG P Z:=prod_nonneg (fun p hp =>
    sub_nonneg.mpr (xdZ P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
  have hd:xcG P Z ≤ Real.exp (-S):=by
    calc
      _ ≤ ∏ p ∈ xch Z,Real.exp (-xbx P p):=Finset.prod_le_prod
        (fun p hp => sub_nonneg.mpr
          (xdZ P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
        (fun p _ => Real.one_sub_le_exp_neg _)
      _ = Real.exp (-S):=by rw [← Real.exp_sum,sum_neg_distrib]
  calc
    _ ≤ Real.exp (-S)^2*Real.log P*Real.log Z:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hd0 hd 2) hlP.le) hlZ.le
    _ = Real.exp (-2*S+Real.log (Real.log P)+Real.log (Real.log Z)):=by
      rw [Real.exp_add,Real.exp_add,Real.exp_log hlP,Real.exp_log hlZ]
      have he:Real.exp (-S)^2 = Real.exp (-2*S):=by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [he]
    _ ≤ _:=Real.exp_le_exp.mpr (by linarith)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xla {B:ℕ} (hB:1 < B) :
    xaM B^2 = (B:ℝ)*Real.log (xab B):=by
  have hR:=xdM hB
  have hpow:(xay B^(1/2:ℝ))^2 = xay B:=by
    rw [← Real.rpow_natCast,← Real.rpow_mul hR.le]
    norm_num
  rw [xaM,mul_pow,hpow]
  have hmul:=xeF hB
  nlinarith
theorem xia (P Z:ℕ):0 ≤ xcG P Z:=
  prod_nonneg (fun p hp => sub_nonneg.mpr
    (xdZ P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
theorem xli
    (hM:PublishedInputs.xaG) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C ∧ ∀ B Z:ℕ,1 < B → xab B ≤ Z →
      δ*B ≤ Real.log Z →
      xaM B*xcG (xab B) Z ≤ C:=by
  obtain ⟨K,hK,hbound⟩:=xpf hM
  refine ⟨Real.sqrt (K/δ),Real.sqrt_pos.mpr (div_pos hK hδ),?_⟩
  intro B Z hB hPZ hlog
  have hP:2 ≤ xab B:=by
    exact one_lt_pow₀ hB (by decide:(1000:ℕ) ≠ 0)
  have hb:=hbound (xab B) Z hP hPZ
  have hδmul:=mul_le_mul_of_nonneg_left hlog
    (mul_nonneg (sq_nonneg (xcG (xab B) Z))
      (Real.log_natCast_nonneg (xab B)))
  have hsq:(xaM B*xcG (xab B) Z)^2 ≤ K/δ:=by
    apply (le_div_iff₀ hδ).mpr
    rw [mul_pow,xla hB]
    nlinarith
  apply (sq_le_sq₀ (mul_nonneg (xdj B) (xia _ _))
    (Real.sqrt_nonneg _)).mp
  rwa [Real.sq_sqrt (div_pos hK hδ).le]
noncomputable def xcg (c:ℝ) (B:ℕ):ℕ:=⌊Real.exp (c*B)⌋₊
theorem xid {c:ℝ} (hc:0 < c) :
    ∀ᶠ B:ℕ in atTop,2 ≤ xcg c B ∧ xab B ≤ xcg c B ∧
      (c/2)*B ≤ Real.log (xcg c B) ∧
      (xcg c B:ℝ) ≤ Real.exp (c*B):=by
  have hlarge : ∀ᶠ B:ℕ in atTop,2 ≤ Real.exp ((c/2)*B):=
    (Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith:0 < c/2))).eventually_ge_atTop 2
  have hpoly : ∀ᶠ B:ℕ in atTop,(B:ℝ)^1000 ≤ Real.exp ((c/2)*B):=by
    have h:=(isLittleO_pow_exp_pos_mul_atTop 1000 (by linarith:0 < c/2)).def
      (by norm_num:(0:ℝ) < 1)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with B hB
    simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg B:(0:ℝ) ≤ B) 1000),
      abs_of_pos (Real.exp_pos _),one_mul] using hB
  filter_upwards [hlarge,hpoly] with B hlargeB hpolyB
  have hfloor:Real.exp ((c/2)*B) ≤ (xcg c B:ℝ):=by
    have heq:Real.exp (c*B) = Real.exp ((c/2)*B)^2:=by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h:=Nat.lt_floor_add_one (Real.exp (c*B))
    change Real.exp (c*B) < (xcg c B:ℝ)+1 at h
    rw [heq] at h
    nlinarith
  refine ⟨?_,?_,?_,Nat.floor_le (Real.exp_pos _).le⟩
  · exact_mod_cast hlargeB.trans hfloor
  · have h:=hpolyB.trans hfloor
    exact_mod_cast h
  · have h:=Real.log_le_log (Real.exp_pos ((c/2)*B)) hfloor
    simpa only [Real.log_exp] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology BigOperators
noncomputable def xdF {q:ℕ} (f:ZMod q → ℂ) (N:ℕ):ℂ:=
  (∑ n ∈ Finset.range N,f (n:ZMod q))/N
noncomputable def xdG {q:ℕ} [NeZero q] (f:ZMod q → ℂ):ℂ:=
  (∑ a:ZMod q,f a)/q
private def xoQ (q:ℕ) [NeZero q] : Fin q ≃ ZMod q where
  toFun i:=(i.val:ZMod q)
  invFun a:=⟨a.val,ZMod.val_lt a⟩
  left_inv i:=by ext; exact ZMod.val_natCast_of_lt i.isLt
  right_inv a:=ZMod.natCast_zmod_val a
theorem xdq {q:ℕ} [NeZero q] (f:ZMod q → ℂ) :
    (∑ a:ZMod q,f a) = ∑ n ∈ Finset.range q,f (n:ZMod q):=by
  rw [← Fin.sum_univ_eq_sum_range]
  symm
  exact Fintype.sum_equiv (xoQ q) _ _ (fun _ => rfl)
theorem xhF {q:ℕ} (f:ZMod q → ℂ) (k r:ℕ) :
    (∑ n ∈ Finset.range (k*q+r),f (n:ZMod q)) =
      (k:ℂ)*(∑ n ∈ Finset.range q,f (n:ZMod q)) +
        ∑ n ∈ Finset.range r,f (n:ZMod q):=by
  have hshift (k n:ℕ):f ((k*q+n:ℕ):ZMod q) = f (n:ZMod q):=by
    simp
  have hblocks : ∀ k:ℕ,(∑ n ∈ Finset.range (k*q),f (n:ZMod q)) =
      (k:ℂ)*(∑ n ∈ Finset.range q,f (n:ZMod q)):=by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,Finset.sum_range_add,ih]
      simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add,
        Nat.cast_one]
      ring
  rw [Finset.sum_range_add,hblocks]
  simp only [hshift]
theorem xhG {q:ℕ} (f:ZMod q → ℂ) (N:ℕ) :
    (∑ n ∈ Finset.range N,f (n:ZMod q)) =
      (N/q:ℕ)*(∑ n ∈ Finset.range q,f (n:ZMod q)) +
        ∑ n ∈ Finset.range (N % q),f (n:ZMod q):=by
  have hsplit:N/q*q+N % q = N:=by
    simpa only [Nat.mul_comm] using Nat.div_add_mod N q
  simpa only [hsplit] using xhF f (N/q) (N % q)
private theorem xnR {q r:ℕ} (hq:0 < q) (hr:r ≤ q)
    (F:ℕ → ℂ) {M:ℝ} (hF : ∀ i < q,‖F i‖ ≤ M) :
    ‖(∑ i ∈ Finset.range r,F i) -
      ((r:ℂ)/q) * ∑ i ∈ Finset.range q,F i‖ ≤ q*M:=by
  classical
  have hprefix:(∑ i ∈ Finset.range r,F i) =
      ∑ i ∈ Finset.range q,if i < r then F i else 0:=by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_range,Finset.mem_filter]
    omega
  have hid:(∑ i ∈ Finset.range r,F i) -
      ((r:ℂ)/q) * ∑ i ∈ Finset.range q,F i =
      ∑ i ∈ Finset.range q,((if i < r then (1:ℂ) else 0) - (r:ℂ)/q)*F i:=by
    rw [hprefix,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs <;> ring
  rw [hid]
  refine (norm_sum_le _ _).trans ?_
  have hqR:(0:ℝ) < q:=by exact_mod_cast hq
  have hquot0:0 ≤ (r:ℝ)/q:=div_nonneg (Nat.cast_nonneg _) hqR.le
  have hquot1:(r:ℝ)/q ≤ 1:=(div_le_one hqR).mpr (by exact_mod_cast hr)
  calc
    _ ≤ ∑ i ∈ Finset.range q,M:=by
      apply Finset.sum_le_sum
      intro i hi
      have hcoef : ‖(if i < r then (1:ℂ) else 0) - (r:ℂ)/q‖ ≤ 1:=by
        have hcast:(r:ℂ)/q = (((r:ℝ)/q:ℝ):ℂ):=by push_cast; rfl
        rw [hcast]
        split_ifs
        · rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
            Real.norm_eq_abs,abs_of_nonneg (by linarith)]
          linarith
        · simp only [zero_sub,norm_neg,Complex.norm_real,Real.norm_eq_abs,
            abs_of_nonneg hquot0]
          exact hquot1
      rw [norm_mul]
      exact (mul_le_mul hcoef (hF i (Finset.mem_range.mp hi)) (norm_nonneg _) (by norm_num)).trans
        (by simp)
    _ = q*M:=by simp
theorem xhE {q:ℕ} [NeZero q] (f:ZMod q → ℂ)
    {N:ℕ} (hN:0 < N) :
    ‖xdF f N - xdG f‖ ≤ (q:ℝ) * ‖f‖ / N:=by
  have hq:0 < q:=NeZero.pos q
  have hqC:(q:ℂ) ≠ 0:=by exact_mod_cast (NeZero.ne q)
  have hNC:(N:ℂ) ≠ 0:=by exact_mod_cast hN.ne'
  have hid:xdF f N - xdG f =
      ((∑ i ∈ Finset.range (N % q),f (i:ZMod q)) -
        ((N % q:ℕ):ℂ)/q * ∑ i ∈ Finset.range q,f (i:ZMod q))/N:=by
    unfold xdF xdG
    rw [xdq,xhG]
    have hdecomp:(N:ℂ) = ((N/q:ℕ):ℂ)*q+(N % q:ℕ):=by
      exact_mod_cast (by simpa only [Nat.mul_comm] using (Nat.div_add_mod N q).symm :
        N = N/q*q+N % q)
    field_simp
    linear_combination -(∑ i ∈ Finset.range q,f (i:ZMod q))*hdecomp
  rw [hid,norm_div]
  have hprefix:=xnR hq (Nat.mod_lt N hq).le
    (fun i => f (i:ZMod q)) (fun i _ => norm_le_pi_norm f _)
  have hnormN : ‖(N:ℂ)‖ = (N:ℝ):=by simp
  rw [hnormN]
  exact div_le_div_of_nonneg_right hprefix (Nat.cast_nonneg _)
theorem xnN {q:ℕ} [NeZero q] (f:ZMod q → ℂ) :
    Tendsto (xdF f) atTop (𝓝 (xdG f)):=by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim:Tendsto (fun N:ℕ => (q:ℝ) * ‖f‖ / N) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    ((eventually_gt_atTop 0).mono (fun N hN => xhE f hN)) hlim
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
private theorem xoC {q:ℕ} (f:ZMod q → ℝ) (N:ℕ) :
    (∑ n ∈ range N,f n) =
      (N/q:ℕ)*(∑ n ∈ range q,f n) + ∑ n ∈ range (N % q),f n:=by
  have h:=xhG (fun a => (f a:ℂ)) N
  exact_mod_cast h
theorem xhD {q:ℕ} (hq:0 < q)
    (f:ZMod q → ℝ) (hf : ∀ a,0 ≤ f a) (N:ℕ) :
    |(∑ n ∈ range N,f n) - (N:ℝ)/q * ∑ n ∈ range q,f n| ≤
      ∑ n ∈ range q,f n:=by
  have hqR:(0:ℝ) < q:=by exact_mod_cast hq
  have hr:N % q < q:=Nat.mod_lt N hq
  have hrR:((N % q:ℕ):ℝ) ≤ q:=by exact_mod_cast hr.le
  have hfull:0 ≤ ∑ n ∈ range q,f n:=sum_nonneg (fun n _ => hf n)
  have hpart:0 ≤ ∑ n ∈ range (N % q),f n:=sum_nonneg (fun n _ => hf n)
  have hle:(∑ n ∈ range (N % q),f n) ≤ ∑ n ∈ range q,f n:=
    sum_le_sum_of_subset_of_nonneg (range_mono hr.le) (fun n _ _ => hf n)
  have hcoef:0 ≤ ((N % q:ℕ):ℝ)/q:=by positivity
  have hcoef1:((N % q:ℕ):ℝ)/q ≤ 1:=(div_le_one hqR).mpr hrR
  have hdecomp:(N:ℝ) = (N/q:ℕ)*(q:ℝ)+(N % q:ℕ):=by
    exact_mod_cast (by simpa only [Nat.mul_comm] using (Nat.div_add_mod N q).symm:N = N/q*q+N % q)
  rw [xoC]
  have hid:(N/q:ℕ)*(∑ n ∈ range q,f n) + ∑ n ∈ range (N % q),f n -
      (N:ℝ)/q * ∑ n ∈ range q,f n =
      (∑ n ∈ range (N % q),f n) -
        ((N % q:ℕ):ℝ)/q * ∑ n ∈ range q,f n:=by
    rw [hdecomp]
    field_simp
    ring
  rw [hid,abs_le]
  constructor <;> nlinarith
theorem xnC {q:ℕ} (hq:0 < q)
    (f:ZMod q → ℝ) (hf : ∀ a,0 ≤ f a) {a b:ℕ} (hab:a ≤ b) :
    |(∑ n ∈ Ico a b,f n) - ((b:ℝ) - a)/q * ∑ n ∈ range q,f n| ≤
      2 * ∑ n ∈ range q,f n:=by
  have ha:=xhD hq f hf a
  have hb:=xhD hq f hf b
  rw [sum_Ico_eq_sub (fun n:ℕ => f (n:ZMod q)) hab]
  calc
    _ = |((∑ n ∈ range b,f n) - (b:ℝ)/q * ∑ n ∈ range q,f n) -
        ((∑ n ∈ range a,f n) - (a:ℝ)/q * ∑ n ∈ range q,f n)|:=by
      congr 1
      ring
    _ ≤ _:=abs_sub _ _
    _ ≤ _:=by linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xlo {ι:Type*} [Fintype ι] [DecidableEq ι]
    (m:ι → ℕ) [∀ i,NeZero (m i)] (hm : ∀ i,0 < m i)
    (hcop:Pairwise (fun i j => (m i).Coprime (m j)))
    (f : ∀ i,ZMod (m i) → ℝ) :
    (∑ n ∈ range (∏ i,m i),∏ i,f i (n:ZMod (m i))) =
      ∏ i,∑ a:ZMod (m i),f i a:=by
  classical
  let:NeZero (∏ i,m i):=⟨prod_ne_zero_iff.mpr (fun i _ => (hm i).ne')⟩
  let e:=ZMod.prodEquivPi m hcop
  have hsum:(∑ a:ZMod (∏ i,m i),∏ i,f i (e a i)) =
      ∏ i,∑ b:ZMod (m i),f i b:=by
    rw [Fintype.sum_equiv e.toEquiv (fun a => ∏ i,f i (e a i))
      (fun b => ∏ i,f i (b i)) (fun _ => rfl)]
    exact (Fintype.prod_sum f).symm
  have hperiod:(∑ a:ZMod (∏ i,m i),∏ i,f i (e a i)) =
      ∑ n ∈ range (∏ i,m i),∏ i,f i (n:ZMod (m i)):=by
    have h:=xdq (fun a:ZMod (∏ i,m i) =>
      ((∏ i,f i (e a i):ℝ):ℂ))
    have heval (n:ℕ):e (n:ZMod (∏ i,m i)) = (n : ∀ i,ZMod (m i)):=
      map_natCast e n
    simp only [heval,Pi.natCast_apply] at h
    exact_mod_cast h
  exact hperiod.symm.trans hsum
theorem xlq {ι:Type*} [Fintype ι] [DecidableEq ι]
    (m:ι → ℕ) (hm : ∀ i,0 < m i)
    (hcop:Pairwise (fun i j => (m i).Coprime (m j)))
    (A : ∀ i,Finset (ZMod (m i))) :
    (∑ n ∈ range (∏ i,m i),
      if ∀ i,(n:ZMod (m i)) ∈ A i then (1:ℝ) else 0) =
      ∏ i,((A i).card:ℝ):=by
  classical
  have hind (n:ℕ):(∏ i,if (n:ZMod (m i)) ∈ A i then (1:ℝ) else 0) =
      if ∀ i,(n:ZMod (m i)) ∈ A i then 1 else 0:=by
    split_ifs with h
    · exact prod_eq_one (fun i _ => if_pos (h i))
    · push Not at h
      obtain ⟨i,hi⟩:=h
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  simp_rw [← hind]
  let : ∀ i,NeZero (m i):=fun i => ⟨(hm i).ne'⟩
  rw [xlo m hm hcop (fun i a => if a ∈ A i then (1:ℝ) else 0)]
  apply prod_congr rfl
  intro i _
  let:NeZero (m i):=⟨(hm i).ne'⟩
  simp
theorem xlp {ι:Type*} [Fintype ι] [DecidableEq ι]
    (m:ι → ℕ) (hm : ∀ i,0 < m i)
    (hcop:Pairwise (fun i j => (m i).Coprime (m j)))
    (A : ∀ i,Finset (ZMod (m i))) {a b:ℕ} (hab:a ≤ b) :
    |(∑ n ∈ Ico a b,if ∀ i,(n:ZMod (m i)) ∈ A i then (1:ℝ) else 0) -
      ((b:ℝ) - a) * ∏ i,((A i).card:ℝ)/(m i)| ≤
        2 * ∏ i,((A i).card:ℝ):=by
  classical
  let : ∀ i,NeZero (m i):=fun i => ⟨(hm i).ne'⟩
  have hM:0 < ∏ i,m i:=prod_pos (fun i _ => hm i)
  let:NeZero (∏ i,m i):=⟨hM.ne'⟩
  let e:=ZMod.prodEquivPi m hcop
  let F:=fun n:ZMod (∏ i,m i) => if ∀ i,e n i ∈ A i then (1:ℝ) else 0
  have hF (n:ℕ):F n = if ∀ i,(n:ZMod (m i)) ∈ A i then 1 else 0:=by
    have heval:e (n:ZMod (∏ i,m i)) = (n : ∀ i,ZMod (m i)):=map_natCast e n
    simp [F,heval]
  have hmass:(∑ n ∈ range (∏ i,m i),F n) = ∏ i,((A i).card:ℝ):=by
    simp_rw [hF]
    exact xlq m hm hcop A
  have h:=xnC hM F
    (fun n => by dsimp [F]; split_ifs <;> norm_num) hab
  rw [hmass] at h
  simp_rw [hF] at h
  convert! h using 1
  congr 2
  rw [prod_div_distrib,Nat.cast_prod]
  ring
theorem xoi (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (A : ∀ p:ℕ,Finset (ZMod p)) {a b:ℕ} (hab:a ≤ b) :
    |(∑ n ∈ Ico a b,if ∀ p ∈ P,(n:ZMod p) ∈ A p then (1:ℝ) else 0) -
      ((b:ℝ) - a) * ∏ p ∈ P,((A p).card:ℝ)/p| ≤
        2 * ∏ p ∈ P,((A p).card:ℝ):=by
  have hcop:Pairwise (fun p q:P => (p:ℕ).Coprime (q:ℕ)):=by
    intro p q hpq
    exact (Nat.coprime_primes (hP p p.property) (hP q q.property)).mpr
      (fun h => hpq (Subtype.ext h))
  have h:=xlp (fun p:P => (p:ℕ))
    (fun p => (hP p p.property).pos) hcop (fun p => A p) hab
  simpa only [P.prod_coe_sort (fun p:ℕ => ((A p).card:ℝ)/p),
    P.prod_coe_sort (fun p:ℕ => ((A p).card:ℝ)),Subtype.forall] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbp {ι:Type*} [DecidableEq ι]
    (S E:Finset ι):ℝ:=if Disjoint S E then 1 else 0
private theorem xjh {ι:Type*} [DecidableEq ι]
    (S E:Finset ι):xbp S E = ∏ i ∈ S,if i ∈ E then (0:ℝ) else 1:=by
  classical
  by_cases h:Disjoint S E
  · rw [xbp,if_pos h]
    symm
    apply prod_eq_one
    intro i hi
    have hn:i ∉ E:=fun he => Finset.disjoint_left.mp h hi he
    simp [hn]
  · rw [xbp,if_neg h]
    symm
    obtain ⟨i,hi,he⟩:=Finset.not_disjoint_iff.mp h
    exact prod_eq_zero hi (by simp [he])
theorem xgm {ι:Type*} [DecidableEq ι]
    (P E:Finset ι) (hE:E ⊆ P) (θ:ι → ℝ) :
    (∑ S ∈ P.powerset,xaf P (fun i => 1 - θ i) S*xbp S E) =
      ∏ i ∈ E,θ i:=by
  simp_rw [xjh]
  rw [xeH]
  calc
    (∏ i ∈ P,(1 - (1 - θ i)+(1 - θ i)*if i ∈ E then (0:ℝ) else 1)) =
        ∏ i ∈ P,if i ∈ E then θ i else 1:=by
      apply prod_congr rfl
      intro i _
      split_ifs <;> ring
    _ = ∏ i ∈ E,θ i:=by
      rw [← prod_subset hE]
      · apply prod_congr rfl
        intro i hi
        simp [hi]
      · intro i _ hi
        simp [hi]
theorem xos {ι X:Type*} [DecidableEq ι] [Fintype X]
    (P:Finset ι) (E:X → Finset ι) (hE : ∀ x,E x ⊆ P)
    (w:X → ℝ) (θ:ι → ℝ) :
    (∑ S ∈ P.powerset,xaf P (fun i => 1 - θ i) S *
      ∑ x,w x*xbp S (E x)) = ∑ x,w x * ∏ i ∈ E x,θ i:=by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  calc
    (∑ S ∈ P.powerset,xaf P (fun i => 1 - θ i) S *
        (w x*xbp S (E x))) =
      w x * ∑ S ∈ P.powerset,xaf P (fun i => 1 - θ i) S *
        xbp S (E x):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro S _
      ring
    _ = _:=by rw [xgm P (E x) (hE x)]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xfa {X:Type*} [Fintype X]
    (E:X → Finset ℕ) (w:X → ℝ) (D:Finset ℕ):ℝ:=
  ∑ x,if D ⊆ E x then w x else 0
noncomputable def xci {X:Type*} [Fintype X]
    (E:X → Finset ℕ) (w:X → ℝ) (M:ℝ) (g:ℕ → ℝ)
    (D:Finset ℕ):ℝ:=xfa E w D - M * ∏ p ∈ D,g p
def xcv (P:Finset ℕ) (g:ℕ → ℝ) (κ A z:ℝ):Prop:=
  ∀ y v:ℝ,2 ≤ y → y ≤ v → v ≤ z →
    (∏ p ∈ P.filter (fun p:ℕ => y ≤ (p:ℝ) ∧ (p:ℝ) ≤ v),(1 - g p)⁻¹) ≤
      (Real.log v/Real.log y)^κ*Real.exp (A/Real.log y)
namespace PublishedInputs
def xbe:Prop:=
  ∀ κ A:ℝ,0 < κ → 0 ≤ A → ∃ C:ℝ,0 < C ∧
    ∀ (X:Type) [Fintype X] (P:Finset ℕ) (E:X → Finset ℕ)
      (w:X → ℝ) (M z:ℝ) (g:ℕ → ℝ),
      2 ≤ z → 0 ≤ M → (∀ x,0 ≤ w x) →
      (∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z) →
      (∀ p ∈ P,0 ≤ g p ∧ g p < 1) →
      xcv P g κ A z →
      (∑ x,w x*xbp P (E x)) ≤
        C*M*(∏ p ∈ P,(1 - g p)) +
          ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ) ≤ z),
            |xci E w M g D|
end PublishedInputs
theorem xcv.subset {P S:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hd:xcv P g κ A z) (hS:S ⊆ P)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) :
    xcv S g κ A z:=by
  intro y v hy hyv hvz
  apply le_trans _ (hd y v hy hyv hvz)
  apply prod_le_prod_of_subset_of_one_le
  · intro p hp
    exact mem_filter.mpr ⟨hS (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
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
theorem xkR
    (hM:PublishedInputs.xaG) :
    ∃ K:ℝ,0 ≤ K ∧ ∀ (P:Finset ℕ) (y v:ℝ),
      (∀ p ∈ P,p.Prime) → 2 ≤ y → y ≤ v →
      (∑ p ∈ P.filter (fun p:ℕ => y ≤ (p:ℝ) ∧ (p:ℝ) ≤ v),
        1/(p:ℝ)) ≤ Real.log (Real.log v/Real.log y)+K/Real.log y:=by
  obtain ⟨C,hC,hbound⟩:=xhN hM
  refine ⟨2*C+1,by positivity,?_⟩
  intro P y v hP hy hyv
  have hy0:0 ≤ y:=by linarith
  have hly:0 < Real.log y:=Real.log_pos (by linarith)
  have hlv:0 < Real.log v:=Real.log_pos (by linarith)
  have hlogle:Real.log y ≤ Real.log v:=Real.log_le_log (by linarith) hyv
  have hnle:(⌊y⌋₊ : ℝ) ≤ y:=Nat.floor_le hy0
  have hln:Real.log y ≤ (⌊y⌋₊ : ℝ):=by
    linarith [Real.log_le_sub_one_of_pos (show 0 < y by linarith),Nat.lt_floor_add_one y]
  have hnpos:(0:ℝ) < ⌊y⌋₊:=hly.trans_le hln
  have hnot : ⌊y⌋₊ ∉ xaX v y:=by
    intro hn
    exact (not_lt_of_ge hnle) (mem_filter.mp hn).2
  have hsub:P.filter (fun p:ℕ => y ≤ (p:ℝ) ∧ (p:ℝ) ≤ v) ⊆
      insert ⌊y⌋₊ (xaX v y):=by
    intro p hp
    obtain ⟨hpP,hpy,hpv⟩:=mem_filter.mp hp
    by_cases hlt:y < (p:ℝ)
    · apply mem_insert_of_mem
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hpv,hP p hpP⟩,hlt⟩
    · have heq:(p:ℝ) = y:=le_antisymm (le_of_not_gt hlt) hpy
      apply mem_insert.mpr
      left
      rw [← heq,Nat.floor_natCast]
  calc
    _ ≤ ∑ p ∈ insert ⌊y⌋₊ (xaX v y),1/(p:ℝ):=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = 1/(⌊y⌋₊ : ℝ) + ∑ p ∈ xaX v y,1/(p:ℝ):=sum_insert hnot
    _ ≤ 1/Real.log y +
        ((Real.log (Real.log v) - Real.log (Real.log y)) +
          (C/Real.log v+C/Real.log y)):=by
      apply add_le_add
      · exact one_div_le_one_div_of_le hly hln
      · linarith [(abs_le.mp (hbound y v hy hyv)).2]
    _ ≤ Real.log (Real.log v/Real.log y)+(2*C+1)/Real.log y:=by
      rw [Real.log_div hlv.ne' hly.ne']
      have hd:=div_le_div_of_nonneg_left hC hly hlogle
      simp only [add_div,mul_div_assoc]
      linarith
theorem xpk
    (hM:PublishedInputs.xaG) {k:ℝ} (hk:0 < k) :
    ∃ A:ℝ,0 ≤ A ∧ ∀ (P:Finset ℕ) (g:ℕ → ℝ) (z:ℝ),
      (∀ p ∈ P,p.Prime) →
      (∀ p ∈ P,0 ≤ g p ∧ g p ≤ 1/2 ∧ g p ≤ k/(p:ℝ)) →
      xcv P g (2*k) A z:=by
  obtain ⟨K,hK,hbound⟩:=xkR hM
  refine ⟨2*k*K,by positivity,?_⟩
  intro P g z hP hg y v hy hyv _
  let S:=P.filter (fun p:ℕ => y ≤ (p:ℝ) ∧ (p:ℝ) ≤ v)
  have hsub:S ⊆ P:=filter_subset _ _
  have hsum:(∑ p ∈ S,g p) ≤ k * ∑ p ∈ S,1/(p:ℝ):=by
    rw [mul_sum]
    exact sum_le_sum (fun p hp => by simpa only [mul_one_div] using (hg p (hsub hp)).2.2)
  calc
    _ ≤ Real.exp (2 * ∑ p ∈ S,g p):=
      xhq S g (fun p hp => ⟨(hg p (hsub hp)).1,(hg p (hsub hp)).2.1⟩)
    _ ≤ Real.exp (2*k *
        (Real.log (Real.log v/Real.log y)+K/Real.log y)):=by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left (hbound P y v hP hy hyv) hk.le]
    _ = (Real.log v/Real.log y)^(2*k) *
        Real.exp ((2*k*K)/Real.log y):=by
      have hp:0 < Real.log v/Real.log y:=
        div_pos (Real.log_pos (by linarith)) (Real.log_pos (by linarith))
      rw [Real.rpow_def_of_pos hp,← Real.exp_add]
      congr 1
      ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xmB (hFord:PublishedInputs.xbe)
    {κ A:ℝ} (hκ:0 < κ) (hA:0 ≤ A) :
    ∃ C:ℝ,0 < C ∧ ∀ (X:Type) [Fintype X]
      (P:Finset ℕ) (E:X → Finset ℕ) (w:X → ℝ) (M z:ℝ)
      (g θ:ℕ → ℝ),2 ≤ z → 0 ≤ M → (∀ x,0 ≤ w x) →
      (∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z) → (∀ x,E x ⊆ P) →
      (∀ p ∈ P,0 ≤ g p ∧ g p < 1) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p ≤ 1) → xcv P g κ A z →
      (∑ x,w x * ∏ p ∈ E x,θ p) ≤
        C*M*(∏ p ∈ P,(1 - g p+g p*θ p)) +
          ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ) ≤ z),
            |xci E w M g D|:=by
  classical
  obtain ⟨C,hC,hbound⟩:=hFord κ A hκ hA
  refine ⟨C,hC,?_⟩
  intro X _ P E w M z g θ hz hM hw hP hE hg hθ hd
  let R:=∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ) ≤ z),
    |xci E w M g D|
  have hq : ∀ p ∈ P,0 ≤ 1 - θ p ∧ 1 - θ p ≤ 1:=by
    intro p hp
    constructor <;> linarith [(hθ p hp).1,(hθ p hp).2]
  have hupper (S:Finset ℕ) (hS:S ⊆ P) :
      (∑ x,w x*xbp S (E x)) ≤
        C*M*(∏ p ∈ S,(1 - g p))+R:=by
    apply (hbound X S E w M z g hz hM hw (fun p hp => hP p (hS hp))
      (fun p hp => hg p (hS hp)) (hd.subset hS hg)).trans
    apply add_le_add le_rfl
    apply sum_le_sum_of_subset_of_nonneg
    · intro D hD
      obtain ⟨hDS,hDz⟩:=mem_filter.mp hD
      exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hDS).trans hS),hDz⟩
    · intro D _ _
      exact abs_nonneg _
  calc
    _ = ∑ S ∈ P.powerset,xaf P (fun p => 1 - θ p) S *
        ∑ x,w x*xbp S (E x):=
      (xos P E hE w θ).symm
    _ ≤ ∑ S ∈ P.powerset,xaf P (fun p => 1 - θ p) S *
        (C*M*(∏ p ∈ S,(1 - g p))+R):=by
      apply sum_le_sum
      intro S hS
      exact mul_le_mul_of_nonneg_left (hupper S (mem_powerset.mp hS))
        (xbZ (mem_powerset.mp hS) hq)
    _ = C*M*(∑ S ∈ P.powerset,
          xaf P (fun p => 1 - θ p) S * ∏ p ∈ S,(1 - g p)) +
        R*(∑ S ∈ P.powerset,xaf P (fun p => 1 - θ p) S):=by
      simp_rw [mul_add,sum_add_distrib,mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intro S _ <;> ring
    _ = C*M*(∏ p ∈ P,(1 - g p+g p*θ p))+R:=by
      rw [xeH,xcM,mul_one]
      congr 2
      apply prod_congr rfl
      intro p _
      ring
theorem xqc
    (hFord:PublishedInputs.xbe)
    (hM:PublishedInputs.xaG)
    {k:ℝ} (hk:0 < k) :
    ∃ C:ℝ,0 < C ∧ ∀ (X:Type) [Fintype X]
      (P:Finset ℕ) (E:X → Finset ℕ) (w:X → ℝ) (M z:ℝ)
      (g θ:ℕ → ℝ),2 ≤ z → 0 ≤ M → (∀ x,0 ≤ w x) →
      (∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z) → (∀ x,E x ⊆ P) →
      (∀ p ∈ P,0 ≤ g p ∧ g p ≤ 1/2 ∧ g p ≤ k/(p:ℝ)) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p ≤ 1) →
      (∑ x,w x * ∏ p ∈ E x,θ p) ≤
        C*M*(∏ p ∈ P,(1 - g p+g p*θ p)) +
          ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ) ≤ z),
            |xci E w M g D|:=by
  obtain ⟨A,hA,hdim⟩:=xpk hM hk
  obtain ⟨C,hC,hbound⟩:=xmB hFord
    (show 0 < 2*k by positivity) hA
  refine ⟨C,hC,?_⟩
  intro X _ P E w M z g θ hz hM hw hP hE hg hθ
  exact hbound X P E w M z g θ hz hM hw hP hE
    (fun p hp => ⟨(hg p hp).1,by linarith [(hg p hp).2.1]⟩) hθ
    (hdim P g z (fun p hp => (hP p hp).1) hg)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xod (D:Finset ℕ)
    (hD : ∀ p ∈ D,p.Prime) (k:ℕ) :
    k^D.card ≤ (∏ p ∈ D,p)^k:=by
  calc
    _ = ∏ _p ∈ D,k:=by simp
    _ ≤ ∏ p ∈ D,p^k:=Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp =>
      k.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (hD p hp).two_le k))
    _ = _:=prod_pow D k id
theorem xpl (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (k N:ℕ) :
    (∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p) ≤ N),k^D.card) ≤
      (N+1)*N^k:=by
  classical
  let S:=P.powerset.filter (fun D => (∏ p ∈ D,p) ≤ N)
  have hinj:Set.InjOn (fun D:Finset ℕ => ∏ p ∈ D,p) (↑S:Set (Finset ℕ)):=by
    intro D hD E hE heq
    exact xdW hP
      (mem_powerset.mp (mem_filter.mp hD).1)
      (mem_powerset.mp (mem_filter.mp hE).1) heq
  have hsub:S.image (fun D => ∏ p ∈ D,p) ⊆ range (N+1):=by
    intro d hd
    obtain ⟨D,hD,rfl⟩:=mem_image.mp hd
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hD).2)
  calc
    _ ≤ ∑ D ∈ S,(∏ p ∈ D,p)^k:=by
      apply sum_le_sum
      intro D hD
      exact xod D
        (fun p hp => hP p (mem_powerset.mp (mem_filter.mp hD).1 hp)) k
    _ = ∑ d ∈ S.image (fun D => ∏ p ∈ D,p),d^k:=(sum_image (f:=fun d:ℕ => d^k) hinj).symm
    _ ≤ ∑ d ∈ range (N+1),d^k:=sum_le_sum_of_subset hsub
    _ ≤ ∑ _d ∈ range (N+1),N^k:=by
      apply sum_le_sum
      intro d hd
      exact Nat.pow_le_pow_left (Nat.le_of_lt_succ (mem_range.mp hd)) k
    _ = _:=by simp
theorem xpm (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (r:ℕ → ℕ) (k N:ℕ) (hr : ∀ p ∈ P,r p ≤ k) :
    (∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p) ≤ N),∏ p ∈ D,r p) ≤
      (N+1)*N^k:=by
  apply le_trans _ (xpl P hP k N)
  apply sum_le_sum
  intro D hD
  calc
    _ ≤ ∏ _p ∈ D,k:=Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp =>
      hr p (mem_powerset.mp (mem_filter.mp hD).1 hp))
    _ = _:=by simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def rootEvents (P:Finset ℕ) (A : ∀ p:ℕ,Finset (ZMod p))
    (n:ℕ):Finset ℕ:=P.filter (fun p => (n:ZMod p) ∈ A p)
theorem xpa (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (A : ∀ p:ℕ,Finset (ZMod p)) {a b:ℕ} (hab:a ≤ b)
    {D:Finset ℕ} (hD:D ⊆ P) :
    |xci (fun n:Ico a b => rootEvents P A n) (fun _ => 1)
      ((b:ℝ) - a) (fun p => ((A p).card:ℝ)/p) D| ≤
        2 * ∏ p ∈ D,((A p).card:ℝ):=by
  classical
  have hcond (n:Ico a b):D ⊆ rootEvents P A n ↔
      ∀ p ∈ D,(n.val:ZMod p) ∈ A p:=by
    constructor
    · intro h p hp
      exact (mem_filter.mp (h hp)).2
    · intro h p hp
      exact mem_filter.mpr ⟨hD hp,h p hp⟩
  have hid:xci (fun n:Ico a b => rootEvents P A n) (fun _ => 1)
      ((b:ℝ) - a) (fun p => ((A p).card:ℝ)/p) D =
      (∑ n ∈ Ico a b,if ∀ p ∈ D,(n:ZMod p) ∈ A p then (1:ℝ) else 0) -
        ((b:ℝ) - a) * ∏ p ∈ D,((A p).card:ℝ)/p:=by
    unfold xci xfa
    simp_rw [hcond]
    rw [(Ico a b).sum_coe_sort (fun n:ℕ =>
      if ∀ p ∈ D,(n:ZMod p) ∈ A p then (1:ℝ) else 0)]
  rw [hid]
  exact xoi D (fun p hp => hP p (hD hp)) A hab
theorem xqa (hFord:PublishedInputs.xbe)
    (hM:PublishedInputs.xaG) {k:ℝ} (hk:0 < k) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ) (A : ∀ p:ℕ,Finset (ZMod p))
      (θ:ℕ → ℝ) (a b:ℕ) (z:ℝ),a ≤ b → 2 ≤ z →
      (∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z ∧ 2*k ≤ p) →
      (∀ p ∈ P,((A p).card:ℝ) ≤ k) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p ≤ 1) →
      (∑ n ∈ Ico a b,∏ p ∈ rootEvents P A n,θ p) ≤
        C*((b:ℝ) - a) *
          (∏ p ∈ P,(1 - ((A p).card:ℝ)/p+((A p).card:ℝ)/p*θ p)) +
        2 * ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ) ≤ z),
          ∏ p ∈ D,((A p).card:ℝ):=by
  classical
  obtain ⟨C,hC,hbound⟩:=xqc hFord hM hk
  refine ⟨C,hC,?_⟩
  intro P A θ a b z hab hz hP hA hθ
  let E:=fun n:Ico a b => rootEvents P A n
  let g:=fun p => ((A p).card:ℝ)/p
  have hg : ∀ p ∈ P,0 ≤ g p ∧ g p ≤ 1/2 ∧ g p ≤ k/(p:ℝ):=by
    intro p hp
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hP p hp).1.pos
    dsimp [g]
    refine ⟨by positivity,?_,div_le_div_of_nonneg_right (hA p hp) hp0.le⟩
    apply (div_le_iff₀ hp0).mpr
    linarith [(hP p hp).2.2,hA p hp]
  have h:=hbound (Ico a b) P E (fun _ => 1) ((b:ℝ) - a) z g θ hz
    (sub_nonneg.mpr (by exact_mod_cast hab)) (by intros; norm_num)
    (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩)
    (fun n => filter_subset _ _) hg hθ
  simp only [one_mul] at h
  dsimp only [E,g] at h
  rw [(Ico a b).sum_coe_sort (fun n:ℕ => ∏ p ∈ rootEvents P A n,θ p)] at h
  apply h.trans
  apply add_le_add le_rfl
  rw [mul_sum]
  apply sum_le_sum
  intro D hD
  exact xpa P (fun p hp => (hP p hp).1) A hab
    (mem_powerset.mp (mem_filter.mp hD).1)
theorem xqb
    (hFord:PublishedInputs.xbe)
    (hM:PublishedInputs.xaG) {k:ℕ} (hk:0 < k) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ) (A : ∀ p:ℕ,Finset (ZMod p))
      (θ:ℕ → ℝ) (a b Z:ℕ),a ≤ b → 2 ≤ Z →
      (∀ p ∈ P,p.Prime ∧ p ≤ Z ∧ 2*k ≤ p) →
      (∀ p ∈ P,(A p).card ≤ k) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p ≤ 1) →
      (∑ n ∈ Ico a b,∏ p ∈ rootEvents P A n,θ p) ≤
        C*((b:ℝ) - a) *
          (∏ p ∈ P,(1 - ((A p).card:ℝ)/p+((A p).card:ℝ)/p*θ p)) +
        2*(Z+1:ℝ)*(Z:ℝ)^k:=by
  obtain ⟨C,hC,hbound⟩:=xqa hFord hM
    (show (0:ℝ) < k by exact_mod_cast hk)
  refine ⟨C,hC,?_⟩
  intro P A θ a b Z hab hZ hP hA hθ
  have h:=hbound P A θ a b Z hab (by exact_mod_cast hZ)
    (fun p hp => ⟨(hP p hp).1,by exact_mod_cast (hP p hp).2.1,
      by exact_mod_cast (hP p hp).2.2⟩)
    (fun p hp => by exact_mod_cast hA p hp) hθ
  apply h.trans
  apply add_le_add le_rfl
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have heq:P.powerset.filter (fun D => ((∏ p ∈ D,p:ℕ):ℝ) ≤ (Z:ℝ)) =
      P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ) ≤ Z):=by
    ext D
    simp only [mem_filter,Nat.cast_le]
  rw [heq]
  exact_mod_cast xpm P (fun p hp => (hP p hp).1)
    (fun p => (A p).card) k Z hA
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xhc {ι:Type*} [Fintype ι] [DecidableEq ι]
    {Ω:ι → Type*} [∀ i,Fintype (Ω i)] (μ F : ∀ i,Ω i → ℝ) :
    (∑ ω,xak μ ω * ∏ i,F i (ω i)) =
      ∏ i,∑ x,μ i x*F i x:=by
  simp_rw [xak,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => μ i x*F i x)).symm
theorem xor
    (hFord:PublishedInputs.xbe)
    (hM:PublishedInputs.xaG) {k:ℕ} (hk:0 < k) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ) (Ω:P → Type) [∀ p,Fintype (Ω p)]
      (μ : ∀ p,Ω p → ℝ) (A : ∀ p:P,Ω p → Finset (ZMod p.val))
      (a b Z:ℕ),a ≤ b → 2 ≤ Z →
      (∀ p ∈ P,p.Prime ∧ p ≤ Z ∧ 2*k ≤ p) →
      (∀ p x,0 ≤ μ p x) → (∀ p,∑ x,μ p x = 1) →
      (∀ p x,(A p x).card ≤ k) →
      (∑ n ∈ Ico a b,∏ p:P,∑ x,μ p x *
        (if (n:ZMod p.val) ∈ A p x then 0 else 1)) ≤
      C*((b:ℝ) - a)*(∏ p:P,∑ x,μ p x *
        (1 - ((A p x).card:ℝ)/p.val)) +
      2*(Z+1:ℝ)*(Z:ℝ)^k:=by
  classical
  obtain ⟨C,hC,hbound⟩:=xqb hFord hM hk
  refine ⟨C,hC,?_⟩
  intro P Ω _ μ A a b Z hab hZ hP hμ hμ1 hA
  let roots (ω : ∀ p,Ω p) (q:ℕ):Finset (ZMod q):=
    if hq:q ∈ P then A ⟨q,hq⟩ (ω ⟨q,hq⟩) else ∅
  have hroot (ω : ∀ p,Ω p) (p:P):roots ω p.val = A p (ω p):=by
    simp [roots,p.property]
  have hprod (ω : ∀ p,Ω p) (n:ℕ) :
      (∏ p ∈ rootEvents P (roots ω) n,(0:ℝ)) =
        ∏ p:P,if (n:ZMod p.val) ∈ A p (ω p) then 0 else 1:=by
    calc
      _ = ∏ p ∈ P,if (n:ZMod p) ∈ roots ω p then (0:ℝ) else 1:=by
        simp only [rootEvents,prod_filter]
      _ = ∏ p:P,if (n:ZMod p.val) ∈ roots ω p.val then (0:ℝ) else 1:=
        (P.prod_coe_sort (fun p:ℕ => if (n:ZMod p) ∈ roots ω p then (0:ℝ) else 1)).symm
      _ = _:=by simp_rw [hroot]
  have hpoint (ω : ∀ p,Ω p) :
      (∑ n ∈ Ico a b,∏ p:P,
        if (n:ZMod p.val) ∈ A p (ω p) then (0:ℝ) else 1) ≤
        C*((b:ℝ) - a) *
          (∏ p:P,(1 - ((A p (ω p)).card:ℝ)/p.val)) +
        2*(Z+1:ℝ)*(Z:ℝ)^k:=by
    have h:=hbound P (roots ω) (fun _ => 0) a b Z hab hZ hP
      (fun p hp => by simpa [roots,hp] using hA ⟨p,hp⟩ (ω ⟨p,hp⟩))
      (by intros; norm_num)
    simp_rw [hprod] at h
    simpa only [mul_zero,add_zero,
      ← P.prod_coe_sort (fun p:ℕ => 1 - ((roots ω p).card:ℝ)/p),hroot] using h
  calc
    _ = ∑ ω,xak μ ω*(∑ n ∈ Ico a b,∏ p:P,
        if (n:ZMod p.val) ∈ A p (ω p) then (0:ℝ) else 1):=by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro n _
      exact (xhc μ
        (fun p x => if (n:ZMod p.val) ∈ A p x then 0 else 1)).symm
    _ ≤ ∑ ω,xak μ ω *
        (C*((b:ℝ) - a)*(∏ p:P,(1 - ((A p (ω p)).card:ℝ)/p.val)) +
          2*(Z+1:ℝ)*(Z:ℝ)^k):=by
      apply sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left (hpoint ω) (xdC μ hμ ω)
    _ = _:=by
      simp_rw [mul_add,sum_add_distrib]
      have hfirst:(∑ ω,xak μ ω *
          (C*((b:ℝ) - a) * ∏ p:P,(1 - ((A p (ω p)).card:ℝ)/p.val))) =
          C*((b:ℝ) - a) * ∏ p:P,∑ x,μ p x *
            (1 - ((A p x).card:ℝ)/p.val):=by
        rw [← xhc,mul_sum]
        apply sum_congr rfl
        intro ω _
        ring
      rw [hfirst,← sum_mul,xdP μ hμ1,one_mul]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xgn {ι α:Type*} [DecidableEq ι] [DecidableEq α]
    (I:Finset ι) (root:ι → α) (θ:ι → ℝ) (x:α) :
    (∑ S ∈ I.powerset,xaf I (fun i => 1 - θ i) S *
      (if x ∈ S.image root then 0 else 1)) =
      ∏ i ∈ I.filter (fun i => root i = x),θ i:=by
  classical
  let E:=I.filter (fun i => root i = x)
  have hid (S:Finset ι) (hS:S ⊆ I) :
      xbp S E = if x ∈ S.image root then 0 else 1:=by
    have hiff:Disjoint S E ↔ x ∉ S.image root:=by
      constructor
      · intro h hx
        obtain ⟨i,hiS,hi⟩:=mem_image.mp hx
        exact disjoint_left.mp h hiS (mem_filter.mpr ⟨hS hiS,hi⟩)
      · intro h
        apply disjoint_left.mpr
        intro i hiS hiE
        exact h (mem_image.mpr ⟨i,hiS,(mem_filter.mp hiE).2⟩)
    unfold xbp
    by_cases hx:x ∈ S.image root
    · have hn : ¬ Disjoint S E:=fun h => (hiff.mp h) hx
      simp [hn,hx]
    · simp [hiff.mpr hx,hx]
  have h:=xgm I E (filter_subset _ _) θ
  apply Eq.trans _ h
  apply sum_congr rfl
  intro S hS
  rw [hid S (mem_powerset.mp hS)]
theorem xpe {α:Type*} [Fintype α] [DecidableEq α]
    (hα:0 < Fintype.card α) (T:Finset α) :
    (∑ x:α,(if x ∈ T then (0:ℝ) else 1))/Fintype.card α =
      1 - (T.card:ℝ)/Fintype.card α:=by
  have hx (x:α):(if x ∈ T then (0:ℝ) else 1) =
      1 - (if x ∈ T then (1:ℝ) else 0):=by split_ifs <;> norm_num
  simp_rw [hx]
  rw [sum_sub_distrib]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,
    sum_ite_mem,sum_const]
  have hcard:(Fintype.card α:ℝ) ≠ 0:=by exact_mod_cast hα.ne'
  simp [sub_div,hcard]
theorem xjm {ι α:Type*} [DecidableEq ι]
    [Fintype α] [DecidableEq α] (hα:0 < Fintype.card α)
    (I:Finset ι) (root:ι → α) (θ:ι → ℝ) :
    (∑ S ∈ I.powerset,xaf I (fun i => 1 - θ i) S *
      (1 - ((S.image root).card:ℝ)/Fintype.card α)) =
      (∑ x:α,∏ i ∈ I.filter (fun i => root i = x),θ i)/Fintype.card α:=by
  simp_rw [← xpe hα,← mul_div_assoc]
  rw [← sum_div]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  exact xgn I root θ x
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
noncomputable def xav {α:Type*} (t:ℝ) (a x:α):ℝ:=
  if x = a then t else 1
open Classical in
theorem xpF {α:Type*} [Fintype α] (t u:ℝ) (a b:α)
    (hab:a ≠ b) :
    ∑ x:α,xav t a x*xav u b x =
      (Fintype.card α:ℝ) - 2+t+u:=by
  have heq (x:α):xav t a x*xav u b x =
      1+(if x = a then t - 1 else 0)+(if x = b then u - 1 else 0):=by
    by_cases ha:x = a <;> by_cases hb:x = b
    · exact False.elim (hab (ha.symm.trans hb))
    all_goals simp [xav,ha,hb,hab,Ne.symm hab]
  simp_rw [heq]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xdY {α:Type*} (a x:α) {t:ℝ} (ht:0 ≤ t) :
    0 ≤ xav t a x:=by
  classical
  unfold xav
  split_ifs <;> positivity
theorem xhV {α:Type*} (a x:α) {t:ℝ} (ht:t ≤ 1) :
    xav t a x ≤ 1:=by
  classical
  unfold xav
  split_ifs <;> linarith
theorem xnD {x d:ℝ} (hx:0 ≤ x) (hxhalf:x ≤ 1/2)
    (hd:0 ≤ d) (hd1:d ≤ 1) :
    1 ≤ (1 - d*x)^3*(1+24*x):=by
  have hdx:0 ≤ d*x:=mul_nonneg hd hx
  have hdxle:d*x ≤ x:=mul_le_of_le_one_left hx hd1
  have hcube:(1/8:ℝ) ≤ (1 - d*x)^3:=by
    have h:=pow_le_pow_left₀ (by norm_num:(0:ℝ) ≤ 1/2)
      (show (1/2:ℝ) ≤ 1 - d*x by linarith) 3
    norm_num at h
    exact h
  have hbernoulli:1 - 3*x ≤ (1 - d*x)^3:=by
    have hprod:=mul_nonneg (sq_nonneg (d*x)) (show 0 ≤ 3 - d*x by linarith)
    nlinarith
  have hextra:=mul_le_mul_of_nonneg_left hcube (show 0 ≤ 24*x by positivity)
  nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem primeProduct_dvd_iff (D:Finset ℕ) (hD : ∀ p ∈ D,p.Prime) (n:ℕ) :
    (∏ p ∈ D,p) ∣ n ↔ ∀ p ∈ D,p ∣ n:=by
  refine ⟨fun h p hp => (dvd_prod_of_mem id hp).trans h,?_⟩
  intro h
  by_cases hn:n = 0
  · simp [hn]
  have hsub:D ⊆ n.primeFactors:=fun p hp => (hD p hp).mem_primeFactors (h p hp) hn
  exact (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd n)
open Classical in
theorem xlB (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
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
  simp only [primeProduct_dvd_iff D (fun p hp => hP p (mem_powerset.mp hD hp))]
open Classical in
theorem xlC (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (b:ℕ → ℝ) (hb : ∀ p ∈ P,0 ≤ b p) (U:ℕ) :
    (∑ n ∈ Ioc 0 U,∏ p ∈ P,if p ∣ n then 1+b p else 1) ≤
      (U:ℝ) * ∏ p ∈ P,(1+b p/p):=by
  simp_rw [xlB P hP b]
  rw [sum_comm]
  calc
    _ = ∑ D ∈ P.powerset,
        ((U/(∏ p ∈ D,p):ℕ):ℝ) * ∏ p ∈ D,b p:=by
      apply sum_congr rfl
      intro D _
      rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ D ∈ P.powerset,((U:ℝ)/(∏ p ∈ D,p)) * ∏ p ∈ D,b p:=by
      apply sum_le_sum
      intro D hD
      apply mul_le_mul_of_nonneg_right Nat.cast_div_le
      exact prod_nonneg (fun p hp => hb p (mem_powerset.mp hD hp))
    _ = (U:ℝ) * ∑ D ∈ P.powerset,∏ p ∈ D,(b p/p):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro D _
      rw [prod_div_distrib,Nat.cast_prod]
      ring
    _ = _:=by rw [← prod_one_add]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xaw (C:ℝ) (j:ℕ):ℝ:=
  ∏ p ∈ j.primeFactors,(1+C/p)
theorem xea {C:ℝ} (hC:0 ≤ C) (j:ℕ) :
    1 ≤ xaw C j:=by
  exact Finset.one_le_prod (fun p _ => le_add_of_nonneg_right (div_nonneg hC (Nat.cast_nonneg p)))
theorem xhy {C:ℝ} (hC:0 ≤ C) (r:ℕ)
    {p:ℕ} (hp:1 ≤ p) :
    0 ≤ (1+C/p)^r - 1 ∧
      (1+C/p)^r - 1 ≤ ((r:ℝ)*C*(1+C)^(r - 1))/p:=by
  have hp1:(1:ℝ) ≤ p:=by exact_mod_cast hp
  have hx:1 ≤ 1+C/p:=le_add_of_nonneg_right (div_nonneg hC (Nat.cast_nonneg p))
  have hupper:1+C/p ≤ 1+C:=by
    linarith [div_le_self hC hp1]
  have hn:0 ≤ (1+C/p)^r - 1:=by
    exact sub_nonneg.mpr (one_le_pow₀ hx)
  refine ⟨hn,?_⟩
  have h:=abs_pow_sub_pow_le (1+C/(p:ℝ)) 1 r
  simp only [one_pow,abs_of_nonneg hn,abs_of_nonneg (by positivity:0 ≤ 1+C/(p:ℝ)),
    abs_one,max_eq_left hx,add_sub_cancel_left,abs_of_nonneg (by positivity:0 ≤ C/(p:ℝ))] at h
  calc
    _ ≤ C/(p:ℝ)*r*(1+C/p)^(r - 1):=h
    _ ≤ C/(p:ℝ)*r*(1+C)^(r - 1):=by gcongr
    _ = _:=by ring
open Classical in
theorem xpp {C:ℝ} (hC:0 ≤ C) (r U:ℕ) :
    (∑ j ∈ Ioc 0 U,xaw C j^r) ≤
      Real.exp ((r:ℝ)*C*(1+C)^(r - 1))*U:=by
  let P:=Nat.primesLE U
  let b:=fun p:ℕ => (1+C/(p:ℝ))^r - 1
  let K:=(r:ℝ)*C*(1+C)^(r - 1)
  have hK:0 ≤ K:=by dsimp [K]; positivity
  have hP (p:ℕ) (hp:p ∈ P):p.Prime:=(Nat.mem_primesLE.mp hp).2
  have hb (p:ℕ) (hp:p ∈ P):0 ≤ b p:=
    (xhy hC r (hP p hp).one_le).1
  have hbBound (p:ℕ) (hp:p ∈ P):b p/p ≤ K/(p:ℝ)^2:=by
    have h:=div_le_div_of_nonneg_right
      (xhy hC r (hP p hp).one_le).2 (Nat.cast_nonneg p)
    simpa [b,K,div_div,pow_two] using h
  have hsum:(∑ p ∈ P,b p/p) ≤ K:=by
    calc
      _ ≤ ∑ p ∈ P,K/(p:ℝ)^2:=sum_le_sum hbBound
      _ = K * ∑ p ∈ P,1/(p:ℝ)^2:=by simp_rw [div_eq_mul_inv]; rw [mul_sum]; simp
      _ ≤ K*1:=mul_le_mul_of_nonneg_left
        (by
          simpa using xec P (by norm_num:(1:ℕ) ≠ 0)
            (fun p hp => (hP p hp).one_lt)) hK
      _ = K:=mul_one _
  have hprod:(∏ p ∈ P,(1+b p/p)) ≤ Real.exp K:=by
    calc
      _ ≤ ∏ p ∈ P,Real.exp (b p/p):=Finset.prod_le_prod
        (fun p hp => by have:=hb p hp; positivity)
        (fun p _ => by simpa [add_comm] using Real.add_one_le_exp (b p/p))
      _ = Real.exp (∑ p ∈ P,b p/p):=(Real.exp_sum _ _).symm
      _ ≤ _:=Real.exp_le_exp.mpr hsum
  have heq (j:ℕ) (hj:j ∈ Ioc 0 U):xaw C j^r =
      ∏ p ∈ P,if p ∣ j then 1+b p else 1:=by
    have hj0:j ≠ 0:=Nat.ne_of_gt (mem_Ioc.mp hj).1
    have hfac:j.primeFactors = P.filter (fun p => p ∣ j):=by
      ext p
      simp only [P,mem_filter,Nat.mem_primesLE,Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp,hd,_⟩
        exact ⟨⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hd).trans (mem_Ioc.mp hj).2,hp⟩,hd⟩
      · rintro ⟨⟨_,hp⟩,hd⟩
        exact ⟨hp,hd,hj0⟩
    rw [xaw,hfac,← prod_pow,prod_filter]
    apply prod_congr rfl
    intro p _
    simp [b]
  calc
    _ = ∑ j ∈ Ioc 0 U,∏ p ∈ P,if p ∣ j then 1+b p else 1:=sum_congr rfl heq
    _ ≤ (U:ℝ) * ∏ p ∈ P,(1+b p/p):=xlC P hP b hb U
    _ ≤ (U:ℝ)*Real.exp K:=mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg U)
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xoD {p:ℕ} [NeZero p] (f:ZMod p → ℝ) :
    (∑ r:ZMod p,f r) = ∑ n ∈ range p,f n:=by
  have h:=xdq (fun r => (f r:ℂ))
  exact_mod_cast h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xdr (P Z n:ℕ):ℝ:=
  ∏ p ∈ xch Z,xav (xbV P p) 0 (n:ZMod p)
theorem xfQ (P Z n:ℕ):0 ≤ xdr P Z n:=
  prod_nonneg (fun p _ => xdY _ _ (xdd P p).1)
theorem xpi (P Z n:ℕ) :
    xbk (Nat.primesLE P) (1/2) n ≤ xdr P Z n:=by
  classical
  by_cases hd:Disjoint n.primeFactors (Nat.primesLE P)
  · by_cases hsq:Squarefree n
    · have hcard:ArithmeticFunction.cardFactors n = n.primeFactors.card:=by
        calc
          _ = ArithmeticFunction.cardFactors (∏ p ∈ n.primeFactors,p):=
            congrArg ArithmeticFunction.cardFactors (Nat.prod_primeFactors_of_squarefree hsq).symm
          _ = _:=xeV _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
      have heq (p:ℕ) (hp:p ∈ xch Z) :
          xav (xbV P p) 0 (n:ZMod p) =
            if p ∣ n then (1/2:ℝ) else 1:=by
        have hpprime:=(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
        by_cases hpn:p ∣ n
        · have hpP : ¬ p ≤ P:=by
            intro h
            exact disjoint_left.mp hd (hpprime.mem_primeFactors hpn hsq.ne_zero)
              (Nat.mem_primesLE.mpr ⟨h,hpprime⟩)
          simp [xav,ZMod.natCast_eq_zero_iff,hpn,xbV,hpP]
        · simp [xav,ZMod.natCast_eq_zero_iff,hpn]
      have hsub:(xch Z).filter (fun p => p ∣ n) ⊆ n.primeFactors:=by
        intro p hp
        have hmem:=mem_filter.mp hp
        exact (Nat.mem_primesLE.mp (mem_filter.mp hmem.1).1).2.mem_primeFactors hmem.2 hsq.ne_zero
      have hsieve:xdr P Z n =
          (1/2:ℝ)^((xch Z).filter (fun p => p ∣ n)).card:=by
        unfold xdr
        simp_rw [prod_congr rfl heq,← prod_filter]
        simp
      rw [xbk,ArithmeticFunction.coe_mk,if_pos hd,
        xcH,ArithmeticFunction.coe_mk,if_pos hsq,hcard,hsieve]
      exact pow_le_pow_of_le_one (by norm_num:(0:ℝ) ≤ 1/2)
        (by norm_num:(1/2:ℝ) ≤ 1) (card_le_card hsub)
    · simpa [xbk,xcH,hd,hsq] using xfQ P Z n
  · simpa [xbk,hd] using xfQ P Z n
theorem xgO (B Z n:ℕ) :
    xaC B n ≤ xaM B*xdr (xab B) Z n:=
  mul_le_mul_of_nonneg_left (xpi _ _ _) (xdj B)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xcV (B:ℕ):ℝ:=Real.log (xay B)
noncomputable def primePrefix (B:ℕ) (g:ℝ) (S:Finset ℕ):Finset ℕ:=
  if g < 1 then S.filter (fun p:ℕ => Real.log p ≤ (B:ℝ)^g) else S
noncomputable def xhM (B i:ℕ):ℝ:=
  (2:ℝ)^i*Real.log (xab B)
def xaH (B L:ℕ) (τ C:ℝ) (S:Finset ℕ):Prop:=
  (∀ i ∈ Icc 1 L,(((i:ℝ)/L)/2 - τ)*xcV B ≤
      (primePrefix B ((i:ℝ)/L) S).card ∧
    ((primePrefix B ((i:ℝ)/L) S).card:ℝ) ≤
      (((i:ℝ)/L)/2+τ)*xcV B) ∧
  (∀ i:ℕ,(2/5:ℝ)*Real.log ((B:ℝ)/xhM B i) - C ≤
    ((S.filter (fun p:ℕ => xhM B i < Real.log p)).card:ℝ))
noncomputable def xag (B n:ℕ):Finset ℕ:=
  (xaa B).filter (fun p => p ∣ n)
noncomputable def xbr (B:ℕ) (S:Finset ℕ):ℝ:=
  xay B^(1/2:ℝ)*(1/2:ℝ)^S.card
open Classical in
noncomputable def xaL (B L:ℕ) (τ C:ℝ) (S:Finset ℕ):ℝ:=
  if xaH B L τ C S then xbr B S else 0
open Classical in
noncomputable def xat (B L:ℕ) (τ C:ℝ) (n:ℕ):ℝ:=
  if xaH B L τ C (xag B n) then xaC B n else 0
theorem xaH.total_lower {B L:ℕ} {τ C:ℝ} {S:Finset ℕ}
    (h:xaH B L τ C S) (hL:1 ≤ L) :
    (1/2 - τ)*xcV B ≤ (S.card:ℝ):=by
  have hL0:(L:ℝ) ≠ 0:=by exact_mod_cast (by omega:L ≠ 0)
  simpa only [div_self hL0,primePrefix,lt_self_iff_false,ite_false] using
    (h.1 L (mem_Icc.mpr ⟨hL,le_rfl⟩)).1
theorem xhT {B:ℕ} {τ:ℝ} {S:Finset ℕ}
    (hB:1 < B) (hS:(1/2 - τ)*xcV B ≤ (S.card:ℝ)) :
    xbr B S ≤ xay B^xaO τ:=by
  have hR:=xdM hB
  have hlog:Real.log (1/2:ℝ) = -Real.log 2:=by
    rw [one_div,Real.log_inv]
  have he:(1/2:ℝ)^S.card = Real.exp (-Real.log 2*(S.card:ℝ)):=by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num),hlog]
  rw [xbr,he,Real.rpow_def_of_pos hR,← Real.exp_add,
    Real.rpow_def_of_pos hR]
  apply Real.exp_le_exp.mpr
  have hmul:=mul_le_mul_of_nonneg_left hS (Real.log_nonneg (by norm_num:(1:ℝ) ≤ 2))
  dsimp [xcV,xaO,xed] at *
  nlinarith
theorem xcF (B L:ℕ) (τ C:ℝ) (S:Finset ℕ) :
    0 ≤ xaL B L τ C S:=by
  unfold xaL xbr
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg (by unfold xay; positivity) _) (by positivity)
  · rfl
theorem xcR (B L:ℕ) (τ C:ℝ) (n:ℕ) :
    0 ≤ xat B L τ C n:=by
  unfold xat
  split_ifs
  · exact xcz _ _
  · rfl
theorem xlb {B n:ℕ} (hn:n ≠ 0) :
    xaC B n ≤ Real.log (xab B)*xbr B (xag B n):=by
  classical
  have hs0:0 ≤ xaM B:=xdj B
  have hright:0 ≤ Real.log (xab B)*xbr B (xag B n):=by
    exact mul_nonneg (Real.log_natCast_nonneg _) (mul_nonneg (Real.rpow_nonneg (by unfold xay; positivity) _) (by positivity))
  by_cases hd:Disjoint n.primeFactors (Nat.primesLE (xab B))
  · by_cases hsq:Squarefree n
    · have hcard:ArithmeticFunction.cardFactors n = n.primeFactors.card:=by
        calc
          _ = ArithmeticFunction.cardFactors (∏ p ∈ n.primeFactors,p):=
            congrArg ArithmeticFunction.cardFactors (Nat.prod_primeFactors_of_squarefree hsq).symm
          _ = _:=xeV _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
      have hsub:xag B n ⊆ n.primeFactors:=by
        intro p hp
        obtain ⟨hpP,hpn⟩:=mem_filter.mp hp
        exact (Nat.mem_primesLE.mp (mem_filter.mp hpP).1).2.mem_primeFactors hpn hn
      have hpow:=pow_le_pow_of_le_one (by norm_num:(0:ℝ) ≤ 1/2)
        (by norm_num:(1/2:ℝ) ≤ 1) (card_le_card hsub)
      simpa only [xaC,xbk,ArithmeticFunction.coe_mk,
        if_pos hd,xcH,if_pos hsq,hcard,xbr,
        xaM,mul_assoc] using mul_le_mul_of_nonneg_left hpow hs0
    · simpa [xaC,xbk,xcH,hd,hsq] using hright
  · simpa [xaC,xbk,hd] using hright
theorem xkU {B n:ℕ} (hn:n ≠ 0) :
    xag B n = n.primeFactors ∩ xaa B:=by
  classical
  ext p
  simp only [xag,mem_filter,mem_inter]
  constructor
  · rintro ⟨hp,hpn⟩
    exact ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.mem_primeFactors hpn hn,hp⟩
  · rintro ⟨hp,hP⟩
    exact ⟨hP,(Nat.mem_primeFactors.mp hp).2.1⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xfO (S:Finset ℕ) (hS : ∀ p ∈ S,p.Prime) :
    (S.card:ℝ)*Real.log 2 ≤ Real.log (∏ p ∈ S,p:ℕ):=by
  rw [Nat.cast_prod,Real.log_prod (fun p hp => by exact_mod_cast (hS p hp).ne_zero)]
  calc
    _ = ∑ _p ∈ S,Real.log 2:=by simp
    _ ≤ _:=sum_le_sum (fun p hp => Real.log_le_log (by norm_num)
      (by exact_mod_cast (hS p hp).two_le))
theorem xhp {P z:ℝ} (hP:0 < P)
    (hz:0 ≤ z) (hz1:z ≤ 1) (S:Finset ℕ)
    (hS : ∀ p ∈ S,p.Prime) (hcut : ∀ p ∈ S,P ≤ p) :
    (∏ p ∈ S,(1 - z/(p:ℝ))⁻¹) ≤ Real.exp (2*(S.card:ℝ)/P):=by
  have hx (p:ℕ) (hp:p ∈ S):0 ≤ z/(p:ℝ) ∧ z/(p:ℝ) ≤ 1/2:=by
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hS p hp).pos
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hS p hp).two_le
    exact ⟨div_nonneg hz hp0.le,(div_le_iff₀ hp0).mpr (by linarith)⟩
  have hsum:(∑ p ∈ S,z/(p:ℝ)) ≤ (S.card:ℝ)/P:=by
    calc
      _ ≤ ∑ _p ∈ S,1/P:=sum_le_sum (fun p hp => by
        have hp0:(0:ℝ) < p:=hP.trans_le (hcut p hp)
        exact (div_le_div_of_nonneg_right hz1 hp0.le).trans
          (one_div_le_one_div_of_le hP (hcut p hp)))
      _ = _:=by simp [div_eq_mul_inv]
  exact (xhq S (fun p => z/(p:ℝ)) hx).trans
    (Real.exp_le_exp.mpr (by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hsum (by norm_num:(0:ℝ) ≤ 2)))
theorem xjj {P S:Finset ℕ} (q:ℕ → ℝ)
    (hS:S ⊆ P) (hq : ∀ p ∈ S,1 - q p ≠ 0) :
    xaf P q S =
      xct P q S * ∏ p ∈ S,(1 - q p)⁻¹:=by
  rw [xpT q hS,prod_inv_distrib,mul_assoc,
    mul_inv_cancel₀ (prod_ne_zero_iff.mpr hq),mul_one]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xkZ {B:ℕ} (hB:1 < B) :
    xaM B*xay B^(1/2:ℝ) = B:=by
  unfold xaM
  rw [mul_assoc,← Real.rpow_add (xdM hB)]
  norm_num only [show (1/2:ℝ)+1/2 = 1 by norm_num,Real.rpow_one]
  rw [mul_comm,xeF hB]
theorem xnU
    (hM:PublishedInputs.xaG) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,
      xbm (xaa B) (1/2) ≤ C*xaM B/B:=by
  let C:ℝ:=(4:ℝ)^(-(1/2:ℝ))+1
  have hC:0 < C:=by unfold C; positivity
  refine ⟨C,hC,?_⟩
  have ht:=xgj hM (z:=1/2) (by norm_num) (by norm_num)
  filter_upwards [ht.eventually (Iio_mem_nhds (show (4:ℝ)^(-(1/2:ℝ)) < C by
      dsimp [C]; linarith)),eventually_gt_atTop 1] with B hQ hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast (Nat.zero_lt_of_lt hB)
  apply (le_div_iff₀ hB0).mpr
  calc
    _ = (xbm (xaa B) (1/2)*xay B^(1/2:ℝ)) *
        xaM B:=by rw [mul_right_comm,mul_assoc,xkZ hB]
    _ ≤ C*xaM B:=
      mul_le_mul_of_nonneg_right hQ.le (xdj B)
theorem xjb :
    ∀ᶠ B:ℕ in atTop,∀ S:Finset ℕ,S ⊆ xaa B →
      (∏ p ∈ S,p:ℕ) ≤ Real.exp ((16/5:ℝ)*B) →
      (∏ p ∈ S,(1 - (1/2:ℝ)/p)⁻¹) ≤ Real.exp 1:=by
  have ht:Tendsto (fun B:ℕ => (32/(5*Real.log 2)) *
      ((B:ℝ)/(xab B:ℝ))) atTop (𝓝 0):=by
    have hp:=((xey (k:=1) (by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul (32/(5*Real.log 2))
    simpa only [Function.comp_def,xab,Nat.cast_pow,pow_one,mul_zero] using hp
  filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_gt_atTop 1] with B hsmall hB
  intro S hS hn
  have hP:(0:ℝ) < xab B:=by
    exact_mod_cast (pow_pos (Nat.zero_lt_of_lt hB) 1000)
  have hprime : ∀ p ∈ S,p.Prime:=by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp (hS hp)).1).2
  have hcut : ∀ p ∈ S,(xab B:ℝ) ≤ p:=by
    intro p hp
    exact (mem_filter.mp (hS hp)).2.le
  have hlog2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hcard:(S.card:ℝ) ≤ (16/5:ℝ)*B/Real.log 2:=by
    apply (le_div_iff₀ hlog2).mpr
    refine (xfO S hprime).trans ?_
    have hn0:(0:ℝ) < (∏ p ∈ S,p:ℕ):=by
      exact_mod_cast prod_pos (fun p hp => (hprime p hp).pos)
    simpa only [Real.log_exp] using Real.log_le_log hn0 hn
  apply (xhp hP (by norm_num) (by norm_num) S hprime hcut).trans
  apply Real.exp_le_exp.mpr
  calc
    2*(S.card:ℝ)/xab B ≤
        2*((16/5:ℝ)*B/Real.log 2)/xab B:=by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num)) hP.le
    _ = (32/(5*Real.log 2))*((B:ℝ)/(xab B:ℝ)):=by ring
    _ ≤ 1:=hsmall.le
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
noncomputable def xbP {α:Type*} [DecidableEq α]
    (S T:Finset α):ℝ:=if T ⊆ S then (1/2:ℝ)^S.card else 0
theorem xlR {α:Type*} [DecidableEq α]
    (P:Finset α) (S T:P.powerset) :
    xdN (xbl P S) (xbl P T) =
      xbP S.val T.val:=by
  classical
  have heq:xdN (xbl P S) (xbl P T) =
      ∏ p ∈ P,if p ∈ S.val then (1/2:ℝ) else if p ∈ T.val then 0 else 1:=by
    unfold xdN xak
    calc
      _ = ∏ p:P,if p.val ∈ S.val then (1/2:ℝ) else if p.val ∈ T.val then 0 else 1:=by
        apply prod_congr rfl
        intro p _
        by_cases hs:p.val ∈ S.val <;> by_cases ht:p.val ∈ T.val <;>
          norm_num [xbl,xer,xba,hs,ht]
      _ = _:=prod_coe_sort P (fun p => if p ∈ S.val then (1/2:ℝ) else if p ∈ T.val then 0 else 1)
  rw [heq]
  by_cases ht:T.val ⊆ S.val
  · rw [xbP,if_pos ht]
    have hp (p:α):(if p ∈ S.val then (1/2:ℝ) else if p ∈ T.val then 0 else 1) =
        if p ∈ S.val then (1/2:ℝ) else 1:=by
      by_cases hs:p ∈ S.val
      · simp [hs]
      · have hn:p ∉ T.val:=fun h => hs (ht h)
        simp [hs,hn]
    simp_rw [hp]
    rw [← prod_filter]
    have hf:P.filter (fun p => p ∈ S.val) = S.val:=by
      ext p
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun hp => (mem_powerset.mp S.property) hp)
    rw [hf,prod_const]
  · rw [xbP,if_neg ht]
    obtain ⟨p,hpT,hpS⟩:=not_subset.mp ht
    apply prod_eq_zero (mem_powerset.mp T.property hpT)
    simp only [hpT,hpS,ite_false,ite_true]
theorem xpC {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) {T:Finset α} (hT:T ⊆ P) :
    (∑ S ∈ P.powerset,xaf P q S*xbP S T) =
      xaf P (fun p => q p/2) T:=by
  classical
  let t:P.powerset:=⟨T,mem_powerset.mpr hT⟩
  have h:=xlQ (fun p:P => q p.val) (xbl P t)
  rw [← (xbl P).sum_comp] at h
  change (∑ s:P.powerset,
    xak (fun p:P => xba (q p.val)) (xbl P s) *
      xdN (xbl P s) (xbl P t)) =
    xak (fun p:P => xba (q p.val/2)) (xbl P t) at h
  simp_rw [xei,xlR] at h
  rw [xei P (fun p => q p/2) t] at h
  exact (sum_coe_sort P.powerset (fun S => xaf P q S*xbP S T)).symm.trans h
theorem xpB {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) (F:Finset α → ℝ) :
    (∑ S ∈ P.powerset,xaf P q S *
      ∑ T ∈ P.powerset,xbP S T*F T) =
      ∑ T ∈ P.powerset,xaf P (fun p => q p/2) T*F T:=by
  classical
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro T hT
  rw [← sum_mul,xpC P q (mem_powerset.mp hT)]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xoE (B L:ℕ) (τ C:ℝ) (n:ℕ) :
    xat B L τ C n ≤ xaC B n:=by
  unfold xat
  split_ifs
  · exact le_rfl
  · exact xcz B n
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
open Classical in
theorem xnZ
    (hM:PublishedInputs.xaG) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,∀ n:ℕ,0 < n →
      (n:ℝ) ≤ Real.exp ((16/5:ℝ)*B) →
      xdo (xaa B) (1/2) n ≤
        C*xaC B n/((B:ℝ)*n):=by
  obtain ⟨C,hC,hQ⟩:=xnU hM
  refine ⟨Real.exp 1*C,mul_pos (Real.exp_pos _) hC,?_⟩
  filter_upwards [hQ,xjb,eventually_gt_atTop 1] with B hQB hodds hB
  intro n hn hsize
  have hB0:(0:ℝ) < B:=by exact_mod_cast (Nat.zero_lt_of_lt hB)
  have hn0:(0:ℝ) < n:=by exact_mod_cast hn
  have hr:0 ≤ xbk (Nat.primesLE (xab B)) (1/2) n:=by
    unfold xbk xcH
    simp only [ArithmeticFunction.coe_mk]
    split_ifs <;> positivity
  by_cases hs:n ∈ (xaa B).powerset.image (fun S => ∏ p ∈ S,p)
  · obtain ⟨S,hSP,hSn⟩:=mem_image.mp hs
    have hS:S ⊆ xaa B:=mem_powerset.mp hSP
    have hprime : ∀ p ∈ xaa B,p.Prime:=by
      intro p hp
      exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    have hnonzero : ∀ p ∈ S,1 - (1/2:ℝ)/p ≠ 0:=by
      intro p hp
      have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hprime p (hS hp)).two_le
      have hp0:(0:ℝ) < p:=by linarith
      have hf:(1/2:ℝ)/p < 1:=(div_lt_one hp0).mpr (by linarith)
      linarith
    have hmass:xdo (xaa B) (1/2) n =
        xct (xaa B) (fun p => (1/2:ℝ)/p) S *
          ∏ p ∈ S,(1 - (1/2:ℝ)/p)⁻¹:=by
      rw [← hSn,xnY (1/2) hprime hS,
        xjj _ hS hnonzero]
    have hnU:(n:ℝ) ≤ xcL B:=by
      refine hsize.trans (Real.exp_le_exp.mpr ?_)
      nlinarith
    have hunc:xct (xaa B) (fun p => (1/2:ℝ)/p) S =
        xbm (xaa B) (1/2) *
          xbk (Nat.primesLE (xab B)) (1/2) n/n:=by
      rw [← xil (1/2) hprime hS,hSn]
      exact xpR hnU (1/2)
    have hunc0:0 ≤ xct (xaa B) (fun p => (1/2:ℝ)/p) S:=by
      unfold xct
      apply mul_nonneg
      · apply prod_nonneg
        intro p hp
        have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hprime p hp).two_le
        have hf:(1/2:ℝ)/p ≤ 1:=(div_le_one (by linarith:(0:ℝ) < p)).mpr (by linarith)
        linarith
      · exact prod_nonneg (fun p _ => div_nonneg (by norm_num) (Nat.cast_nonneg p))
    rw [hmass]
    calc
      _ ≤ xct (xaa B) (fun p => (1/2:ℝ)/p) S*Real.exp 1:=
        mul_le_mul_of_nonneg_left (hodds S hS (by simpa only [hSn] using hsize)) hunc0
      _ = Real.exp 1*xbm (xaa B) (1/2) *
          xbk (Nat.primesLE (xab B)) (1/2) n/n:=by rw [hunc]; ring
      _ ≤ Real.exp 1*(C*xaM B/B) *
          xbk (Nat.primesLE (xab B)) (1/2) n/n:=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQB (Real.exp_pos _).le) hr) hn0.le
      _ = _:=by unfold xaC; ring
  · rw [xoa (1/2) n hs]
    exact div_nonneg (mul_nonneg (mul_pos (Real.exp_pos _) hC).le (xcz B n))
      (mul_nonneg hB0.le hn0.le)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
def xkS (T k:ℕ):Finset (ℕ × ℕ):=
  (Ico (T*2^k) (4*T*2^k)) ×ˢ (Ico (2^k) (2*2^k))
def xgM (B T:ℕ):Finset (ℕ × ℕ):=
  (Ico B (4*B)).biUnion (xkS T)
open Classical in
noncomputable def xdJ (B T:ℕ):Finset (ℕ × ℕ):=
  (xgM B T).filter fun ac =>
    Real.exp (B:ℝ) ≤ ac.2 ∧ (ac.2:ℝ) ≤ Real.exp (2*B) ∧
      T*ac.2 ≤ ac.1 ∧ ac.1 < 2*T*ac.2
theorem xhB (k:ℕ) :
    ((2^k:ℕ):ℝ) = Real.exp ((k:ℝ)*Real.log 2):=by
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num:(0:ℝ) < 2)]
  norm_cast
theorem xkT {B T a c:ℕ} (hB:0 < B)
    (hcl:Real.exp (B:ℝ) ≤ c) (hcu:(c:ℝ) ≤ Real.exp (2*B))
    (ha:T*c ≤ a) (ha' : a < 2*T*c) :
    (a,c) ∈ xgM B T:=by
  have hc0:0 < c:=by exact_mod_cast (Real.exp_pos (B:ℝ)).trans_le hcl
  have hcne:c ≠ 0:=Nat.ne_of_gt hc0
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hlo:B ≤ Nat.log 2 c:=by
    apply (Nat.le_log_iff_pow_le (by norm_num) hcne).mpr
    have hpow:((2^B:ℕ):ℝ) ≤ c:=by
      rw [xhB]
      apply le_trans (Real.exp_le_exp.mpr _) hcl
      nlinarith only [Real.log_two_lt_d9]
    exact_mod_cast hpow
  have hhi:Nat.log 2 c < 4*B:=by
    apply (Nat.log_lt_iff_lt_pow (by norm_num) hcne).mpr
    have hpow:(c:ℝ) < ((2^(4*B):ℕ):ℝ):=by
      rw [xhB]
      apply lt_of_le_of_lt hcu
      apply Real.exp_lt_exp.mpr
      push_cast
      nlinarith only [Real.log_two_gt_d9,hB0]
    exact_mod_cast hpow
  have hcp:=Nat.pow_log_le_self 2 hcne
  have hcp':=Nat.lt_pow_succ_log_self (by norm_num:1 < 2) c
  rw [pow_succ,mul_comm _ 2] at hcp'
  apply mem_biUnion.mpr
  refine ⟨Nat.log 2 c,mem_Ico.mpr ⟨hlo,hhi⟩,?_⟩
  apply mem_product.mpr
  constructor
  · apply mem_Ico.mpr
    constructor
    · exact (Nat.mul_le_mul_left T hcp).trans ha
    · have hh:=Nat.mul_le_mul_left (2*T) hcp'.le
      nlinarith only [ha',hh]
  · exact mem_Ico.mpr ⟨hcp,hcp'⟩
theorem xfF {B T a c:ℕ} (hB:0 < B) :
    (a,c) ∈ xdJ B T ↔
      Real.exp (B:ℝ) ≤ c ∧ (c:ℝ) ≤ Real.exp (2*B) ∧
        T*c ≤ a ∧ a < 2*T*c:=by
  classical
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro h
    exact mem_filter.mpr ⟨xkT hB h.1 h.2.1 h.2.2.1 h.2.2.2,h⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xgi {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ xaa B):Disjoint A (Nat.primesLE (xab B)):=by
  apply disjoint_left.mpr
  intro p hp hsmall
  have hp0:xab B < p:=by exact_mod_cast (mem_filter.mp (hA hp)).2
  exact (not_lt_of_ge (Nat.mem_primesLE.mp hsmall).1) hp0
theorem xdi {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ xaa B):xag B (∏ p ∈ A,p) = A:=by
  have hp : ∀ p ∈ A,p.Prime:=fun p hp => xao B p (hA hp)
  have hn:(∏ p ∈ A,p) ≠ 0:=prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero)
  rw [xkU hn,Nat.primeFactors_prod hp,inter_eq_left.mpr hA]
theorem xlc {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ xaa B) :
    xaC B (∏ p ∈ A,p) = Real.log (xab B)*xbr B A:=by
  have hp : ∀ p ∈ A,p.Prime:=fun p hp => xao B p (hA hp)
  simp only [xaC,xaM,xbr,
    xbk,ArithmeticFunction.coe_mk,Nat.primeFactors_prod hp,
    xgi hA,ite_true,xcH,
    xeW A hp,xeV A hp]
  ring
open Classical in
theorem xoF {B L:ℕ} {τ C:ℝ} {A:Finset ℕ}
    (hA:A ⊆ xaa B) :
    xat B L τ C (∏ p ∈ A,p) =
      Real.log (xab B)*xaL B L τ C A:=by
  rw [xat,xdi hA]
  by_cases hr:xaH B L τ C A <;>
    simp only [xaL,hr,ite_true,ite_false,mul_zero]
  exact xlc hA
open Classical in
theorem xhR {B L:ℕ} {τ C:ℝ} {S A:Finset ℕ}
    (hB:1 < B) (hS:S ⊆ xaa B) (hA:A ⊆ S) :
    xat B L τ C (∏ p ∈ A,p)*xaL B L τ C (S \ A) =
      (B:ℝ)*xbP S A *
        (if xaH B L τ C A ∧ xaH B L τ C (S \ A) then 1 else 0):=by
  rw [xoF (hA.trans hS)]
  have he:=xlS hA (Real.log (xab B)) (xay B)
    (xdM hB).le
  have he' : (Real.log (xab B)*xbr B A) *
      xbr B (S \ A) = (B:ℝ)*xbP S A:=by
    unfold xbr xbP
    rw [if_pos hA,← Real.sqrt_eq_rpow]
    calc
      _ = Real.log (xab B)*xay B*(1/2:ℝ)^S.card:=by
        convert! he using 1; ring
      _ = _:=by rw [mul_comm (Real.log _) _,xeF hB]
  by_cases ha:xaH B L τ C A <;>
    by_cases hr:xaH B L τ C (S \ A)
  all_goals simp only [xaL,ha,hr,and_self,and_false,false_and,
    ite_true,ite_false,mul_zero,zero_mul,mul_one]
  exact he'
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xcq {B n:ℕ} {A:Finset ℕ}
    (hA:A ⊆ xaa B) :
    (∏ p ∈ A,p) ∣ n ↔ A ⊆ xag B n:=by
  rw [primeProduct_dvd_iff A (fun p hp => xao B p (hA hp))]
  constructor
  · intro h p hp
    exact mem_filter.mpr ⟨hA hp,h p hp⟩
  · intro h p hp
    exact (mem_filter.mp (h hp)).2
theorem xeQ {B n:ℕ} {A:Finset ℕ}
    (hA:A ⊆ xaa B) (ha:(∏ p ∈ A,p) ∣ n)
    (hno : ∀ p ∈ xaa B,¬ p^2 ∣ n) :
    xag B (n/(∏ p ∈ A,p)) = xag B n \ A:=by
  have he:(∏ p ∈ A,p)*(n/(∏ p ∈ A,p)) = n:=Nat.mul_div_cancel' ha
  have hpos:(∏ p ∈ A,p) ≠ 0:=prod_ne_zero_iff.mpr
    (fun p hp => (xao B p (hA hp)).ne_zero)
  have hf:(∏ p ∈ A,p).primeFactors = A:=
    Nat.primeFactors_prod (fun p hp => xao B p (hA hp))
  ext p
  constructor
  · intro hp
    obtain ⟨hpP,hpq⟩:=mem_filter.mp hp
    have hpn:p ∣ n:=by rw [← he]; exact dvd_mul_of_dvd_right hpq _
    refine Finset.mem_sdiff.mpr ⟨mem_filter.mpr ⟨hpP,hpn⟩,?_⟩
    intro hpA
    have hpa:p ∣ ∏ p ∈ A,p:=dvd_prod_of_mem id hpA
    have hsq:p^2 ∣ n:=by
      rw [pow_two,← he]
      exact Nat.mul_dvd_mul hpa hpq
    exact hno p hpP hsq
  · intro hp
    obtain ⟨hpn,hpA⟩:=Finset.mem_sdiff.mp hp
    obtain ⟨hpP,hpn⟩:=mem_filter.mp hpn
    have hprime:=xao B p hpP
    have hpa : ¬ p ∣ ∏ p ∈ A,p:=by
      intro h
      have hm:=hprime.mem_primeFactors h hpos
      rw [hf] at hm
      exact hpA hm
    refine mem_filter.mpr ⟨hpP,?_⟩
    rw [← he] at hpn
    exact (hprime.dvd_mul.mp hpn).resolve_left hpa
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbY (B L:ℕ) (τ C:ℝ) (n:ℕ):ℝ:=
  xaL B L τ C (xag B n)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xgN {B n:ℕ} {A:Finset ℕ}
    (hA:A ⊆ xaa B) (ha:(∏ p ∈ A,p) ∣ n) :
    A ∪ xag B (n/(∏ p ∈ A,p)) = xag B n:=by
  have he:(∏ p ∈ A,p)*(n/(∏ p ∈ A,p)) = n:=Nat.mul_div_cancel' ha
  ext p
  constructor
  · intro hp
    rcases mem_union.mp hp with hp | hp
    · exact (xcq hA).mp ha hp
    · obtain ⟨hpP,hpq⟩:=mem_filter.mp hp
      exact mem_filter.mpr ⟨hpP,by rw [← he]; exact dvd_mul_of_dvd_right hpq _⟩
  · intro hp
    obtain ⟨hpP,hpn⟩:=mem_filter.mp hp
    have hprime:=xao B p hpP
    rw [← he] at hpn
    rcases hprime.dvd_mul.mp hpn with hpa | hpq
    · have hm:p ∈ xag B (∏ p ∈ A,p):=mem_filter.mpr ⟨hpP,hpa⟩
      rw [xdi hA] at hm
      exact mem_union_left _ hm
    · exact mem_union_right _ (mem_filter.mpr ⟨hpP,hpq⟩)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xar (B:ℕ):ℕ:=
  (∏ p ∈ xaa B,p)^2
theorem auxiliarySquarePeriod_pos (B:ℕ):0 < xar B:=by
  unfold xar
  exact pow_pos (prod_pos (fun p hp => (xao B p hp).pos)) _
instance (B:ℕ):NeZero (xar B):=
  ⟨(auxiliarySquarePeriod_pos B).ne'⟩
theorem xgg {B p:ℕ} {A:Finset ℕ}
    (hp:p ∈ xaa B) (hA:A ⊆ xaa B) :
    (∏ p ∈ A,p)*p ∣ xar B:=by
  unfold xar
  rw [pow_two]
  exact Nat.mul_dvd_mul (prod_dvd_prod_of_subset A (xaa B) id hA)
    (dvd_prod_of_mem id hp)
theorem xkW {B n m:ℕ} {A:Finset ℕ}
    (h:n ≡ m [MOD xar B]) (hA:A ⊆ xaa B)
    (ha:(∏ p ∈ A,p) ∣ n) (hb:(∏ p ∈ A,p) ∣ m) :
    xag B (n/(∏ p ∈ A,p)) =
      xag B (m/(∏ p ∈ A,p)):=by
  ext p
  simp only [xag,mem_filter]
  constructor
  · rintro ⟨hp,hn⟩
    refine ⟨hp,(Nat.dvd_div_iff_mul_dvd hb).mpr ?_⟩
    exact (h.dvd_iff (xgg hp hA)).mp
      ((Nat.dvd_div_iff_mul_dvd ha).mp hn)
  · rintro ⟨hp,hm⟩
    refine ⟨hp,(Nat.dvd_div_iff_mul_dvd ha).mpr ?_⟩
    exact (h.dvd_iff (xgg hp hA)).mpr
      ((Nat.dvd_div_iff_mul_dvd hb).mp hm)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xnP {d q:ℕ} [NeZero d] (hq:0 < q)
    (hd:d ∣ q) (F:ZMod d → ℝ) :
    (∑ n ∈ range q,F n)/(q:ℝ) = (∑ a:ZMod d,F a)/(d:ℝ):=by
  obtain ⟨k,hk⟩:=hd
  have he:q = k*d:=hk.trans (Nat.mul_comm _ _)
  have hd0:(d:ℝ) ≠ 0:=by exact_mod_cast (NeZero.ne d)
  have hk0:(k:ℝ) ≠ 0:=by
    have:k ≠ 0:=by intro h; simp [h] at he; omega
    exact_mod_cast this
  have hs:=xhF (fun a => (F a:ℂ)) k 0
  simp only [add_zero,sum_range_zero,add_zero] at hs
  have hs' : (∑ n ∈ range (k*d),F n) = (k:ℝ) * ∑ n ∈ range d,F n:=by
    exact_mod_cast hs
  have hf:=xdq (fun a => (F a:ℂ))
  have hf' : (∑ a:ZMod d,F a) = ∑ n ∈ range d,F n:=by exact_mod_cast hf
  rw [he,hs',hf',Nat.cast_mul]
  field_simp
theorem xoT {d q:ℕ} [NeZero d] [NeZero q]
    (hd:d ∣ q) (F:ZMod d → ℝ) :
    (∑ a:ZMod q,F (a.val:ZMod d))/(q:ℝ) =
      (∑ a:ZMod d,F a)/(d:ℝ):=by
  have hs:=xdq (fun a:ZMod q => (F (a.val:ZMod d):ℂ))
  have hs' : (∑ a:ZMod q,F (a.val:ZMod d)) = ∑ n ∈ range q,F n:=by
    have hn (n:ℕ) (hn:n ∈ range q):(n:ZMod q).val = n:=
      ZMod.val_natCast_of_lt (mem_range.mp hn)
    have hr:(∑ n ∈ range q,F ((n:ZMod q).val:ZMod d)) =
        ∑ n ∈ range q,F n:=sum_congr rfl (fun n hn' => by rw [hn n hn'])
    exact (by exact_mod_cast hs:(∑ a:ZMod q,F (a.val:ZMod d)) =
      ∑ n ∈ range q,F ((n:ZMod q).val:ZMod d)).trans hr
  rw [hs']
  exact xnP (NeZero.pos q) hd F
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xfh {B p:ℕ} (hp:p ∈ xaa B) :
    p^2 ∣ xar B:=by
  unfold xar
  exact pow_dvd_pow_of_dvd (dvd_prod_of_mem id hp) 2
open Classical in
theorem xoU {B p:ℕ} (hp:p ∈ xaa B) (k:ℕ) :
    (∑ a:ZMod (xar B),
      if p^2 ∣ a.val+k then (1:ℝ) else 0)/(xar B:ℝ) =
        1/(p:ℝ)^2:=by
  let:NeZero (p^2):=⟨pow_ne_zero _ (xao B p hp).ne_zero⟩
  have h:=xoT (xfh hp)
    (fun r:ZMod (p^2) => if r = -(k:ZMod (p^2)) then (1:ℝ) else 0)
  have he (n:ℕ) :
      (if (n:ZMod (p^2)) = -(k:ZMod (p^2)) then (1:ℝ) else 0) =
        if p^2 ∣ n+k then 1 else 0:=by
    congr 1
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add,add_eq_zero_iff_eq_neg]
  simp only [he,sum_ite_eq',mem_univ,ite_true,Nat.cast_pow] at h
  exact h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xgR {ι:Type*} [Fintype ι] [DecidableEq ι]
    (m:ι → ℕ) [∀ i,NeZero (m i)]
    (hcop:Pairwise (fun i j => (m i).Coprime (m j)))
    (F:(∀ i,ZMod (m i)) → ℝ) :
    (∑ n ∈ range (∏ i,m i),F (fun i => (n:ZMod (m i))))/(∏ i,(m i:ℝ)) =
      ∑ x,xak (fun i (_:ZMod (m i)) => 1/(m i:ℝ)) x*F x:=by
  classical
  let:NeZero (∏ i,m i):=⟨prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (m i))⟩
  let e:=ZMod.prodEquivPi m hcop
  have heval (n:ℕ):e (n:ZMod (∏ i,m i)) = (n : ∀ i,ZMod (m i)):=map_natCast e n
  have hr:=xdq (fun a:ZMod (∏ i,m i) => (F (e a):ℂ))
  simp only [heval] at hr
  have hr' : (∑ a:ZMod (∏ i,m i),F (e a)) =
      ∑ n ∈ range (∏ i,m i),F (fun i => (n:ZMod (m i))):=by exact_mod_cast hr
  have hs:(∑ a:ZMod (∏ i,m i),F (e a)) = ∑ x,F x:=
    e.toEquiv.sum_comp F
  rw [← hr',hs,sum_div]
  apply sum_congr rfl
  intro x _
  simp only [xak,prod_div_distrib,prod_const_one]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xfM {q:ℕ} [NeZero q] (f:ZMod q → ℝ) (k:ℕ) :
    Tendsto (fun N:ℕ => (∑ n ∈ range N,(f n)^k)/(N:ℝ))
      atTop (nhds ((∑ a:ZMod q,(f a)^k)/(q:ℝ))):=by
  have h:=xnN (fun a => (((f a)^k:ℝ):ℂ))
  have hr:=Complex.continuous_re.continuousAt.tendsto.comp h
  simpa only [Function.comp_def,xdF,xdG,
    Complex.div_natCast_re,Complex.re_sum,Complex.ofReal_re] using hr
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xcw:ContDiffBump (11/8:ℝ) where
  rIn:=1/8
  rOut:=1/4
  rIn_pos:=by norm_num
  rIn_lt_rOut:=by norm_num
theorem xbX (x:ℝ):0 ≤ xcw x ∧ xcw x ≤ 1:=
  ⟨xcw.nonneg,xcw.le_one⟩
theorem xgb {x:ℝ} (hx:x ≤ 1 ∨ 2 ≤ x):xcw x = 0:=by
  apply xcw.zero_of_le_dist
  change (1/4:ℝ) ≤ dist x (11/8:ℝ)
  rw [Real.dist_eq]
  rcases hx with h | h
  · rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    linarith
theorem xga {x:ℝ} (hx:xcw x ≠ 0):1 < x ∧ x < 2:=by
  constructor
  · by_contra h
    exact hx (xgb (Or.inl (le_of_not_gt h)))
  · by_contra h
    exact hx (xgb (Or.inr (le_of_not_gt h)))
noncomputable def xiL (B T a c:ℕ):ℝ:=
  xcw (Real.log c/B)*xcw ((a:ℝ)/((T:ℝ)*c))
open Classical in
theorem xgc {B T:ℕ} (hB:0 < B) (hT:0 < T)
    (a c:ℕ) (h:(a,c) ∉ xdJ B T) :
    xiL B T a c = 0:=by
  by_contra hn
  have hs:=mul_ne_zero_iff.mp hn
  obtain ⟨hcl,hcu⟩:=xga hs.1
  obtain ⟨hal,hau⟩:=xga hs.2
  have hc:0 < c:=by
    by_contra hc
    have hz:c = 0:=by omega
    subst c
    norm_num at hcl
  have hc0:(0:ℝ) < c:=by exact_mod_cast hc
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hT0:(0:ℝ) < T:=by exact_mod_cast hT
  have hTC0:=mul_pos hT0 hc0
  apply h
  apply (xfF hB).mpr
  have hcl' : (B:ℝ) < Real.log c:=by
    have hh:=(lt_div_iff₀ hB0).mp hcl
    simpa only [one_mul] using hh
  have hcu':=(div_lt_iff₀ hB0).mp hcu
  have hal':=(lt_div_iff₀ hTC0).mp hal
  have hau':=(div_lt_iff₀ hTC0).mp hau
  refine ⟨?_,?_,?_,?_⟩
  · exact (Real.exp_le_exp.mpr hcl'.le).trans_eq (Real.exp_log hc0)
  · exact (Real.exp_log hc0).symm.trans_le (Real.exp_le_exp.mpr hcu'.le)
  · exact_mod_cast (by simpa only [one_mul] using hal'.le:(T:ℝ)*c ≤ a)
  · have hh:(a:ℝ) < (2*T*c:ℕ):=by push_cast; nlinarith only [hau']
    exact_mod_cast hh
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xhh (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (D:Finset ℕ) (m:ℕ):ℝ:=
  u (∏ p ∈ D,p)*xat B L τ C (∏ p ∈ D,p) *
    xbY B L τ C m
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem xoH {τ ε:ℝ} (hτ:0 ≤ τ) (hε:0 < ε) :
    ∀ᶠ B:ℕ in atTop,
      xay B^xaO τ ≤ (B:ℝ)^xaO τ ∧
      Real.log (xab B)*xay B^xaO τ ≤
        (B:ℝ)^(xaO τ+ε):=by
  have hh:0 ≤ xaO τ:=by
    have h:=xio hτ
    have hz:xaO 0 = xed:=by simp [xaO]
    rw [hz] at h
    exact xpY.le.trans h
  have hlim:Tendsto (fun B:ℕ => 1000*(Real.log B/(B:ℝ)^ε)) atTop (𝓝 0):=by
    simpa only [mul_zero,Function.comp_def] using
      (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop |>.const_mul 1000
  have hloglarge : ∀ᶠ B:ℕ in atTop,1 ≤ Real.log (xab B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xge)).eventually_ge_atTop 1
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    hloglarge,eventually_gt_atTop 1] with B hsmall hlog hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  have hR0:=(xdM hB).le
  have hr:xay B = (B:ℝ)/Real.log (xab B):=by
    simp [xay,xab,Nat.cast_pow,Real.log_pow]
  have hRB:xay B ≤ B:=by
    rw [hr]
    exact div_le_self hB0.le hlog
  have hpow:=Real.rpow_le_rpow hR0 hRB hh
  refine ⟨hpow,?_⟩
  have hlogsmall:Real.log (xab B) ≤ (B:ℝ)^ε:=by
    have h:=(div_le_one (Real.rpow_pos_of_pos hB0 ε)).mp
      (show (1000*Real.log B)/(B:ℝ)^ε ≤ 1 by simpa only [mul_div_assoc] using hsmall)
    simpa only [xab,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] using h
  calc
    _ ≤ (B:ℝ)^ε*(B:ℝ)^xaO τ:=
      mul_le_mul hlogsmall hpow (Real.rpow_nonneg hR0 _) (by positivity)
    _ = _:=by rw [← Real.rpow_add hB0]; congr 1; ring
theorem xoJ {L:ℕ} (hL:1 ≤ L) {τ ε:ℝ}
    (hτ:0 ≤ τ) (hε:0 < ε) :
    ∀ᶠ B:ℕ in atTop,∀ C:ℝ,
      (∀ S:Finset ℕ,xaL B L τ C S ≤ (B:ℝ)^(xaO τ+ε)) ∧
      (∀ n:ℕ,xat B L τ C n ≤ (B:ℝ)^(xaO τ+ε)):=by
  filter_upwards [xoH hτ hε,eventually_gt_atTop 1] with B hcap hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  intro C
  constructor
  · intro S
    unfold xaL
    split_ifs with hreg
    · have hbase:=xhT hB (hreg.total_lower hL)
      have he:(B:ℝ)^xaO τ ≤ (B:ℝ)^(xaO τ+ε):=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega:1 ≤ B)) (by linarith)
      exact hbase.trans (hcap.1.trans he)
    · positivity
  · intro n
    unfold xat
    split_ifs with hreg
    · by_cases hn:n = 0
      · subst n
        simp [xaC,xbk,xcH]
        positivity
      · calc
          _ ≤ Real.log (xab B)*xbr B (xag B n):=
            xlb hn
          _ ≤ Real.log (xab B)*xay B^xaO τ:=
            mul_le_mul_of_nonneg_left (xhT hB (hreg.total_lower hL))
              (Real.log_natCast_nonneg _)
          _ ≤ _:=hcap.2
    · positivity
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def xbL (B c:ℕ):ℝ:=
  xcw (Real.log c/B)
noncomputable def xbA (T a c:ℕ):ℝ:=
  xcw ((a:ℝ)/((T:ℝ)*c))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
theorem xlz {a b c j m z:ℤ}
    (hcoeff:a - b = j*c) (hquot:c*z = a*m+1) :
    c*(z - j*m) = b*m+1 ∧
      b*z+j = a*(z - j*m):=by
  constructor
  · linear_combination hquot+m*hcoeff
  · linear_combination -z*hcoeff - j*hquot
theorem xlA {a b c j z:ℤ}
    (hcoeff:a - b = j*c) (hcop:IsCoprime a j) :
    (∃ m:ℤ,c*z = a*m+1) ↔ a ∣ b*z+j:=by
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨z - j*m,(xlz hcoeff hm).2⟩
  · rintro ⟨k,hk⟩
    have hdiv:a ∣ j*(c*z - 1):=by
      refine ⟨z - k,?_⟩
      linear_combination -z*hcoeff - hk
    obtain ⟨m,hm⟩:=hcop.dvd_of_dvd_mul_left hdiv
    exact ⟨m,by linarith⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xgQ {a c m:ℕ} (h:c ∣ a*m+1) :
    a.Coprime c ∧ m.Coprime c:=by
  have ha:a.Coprime (a*m+1):=
    (Nat.coprime_mul_left_add_right a 1 m).mpr (Nat.coprime_one_right a)
  have hm:m.Coprime (a*m+1):=
    (Nat.coprime_mul_right_add_right m 1 a).mpr (Nat.coprime_one_right m)
  exact ⟨ha.coprime_dvd_right h,hm.coprime_dvd_right h⟩
theorem xgf {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ xaa B) {d:ℕ} (hd:0 < d)
    (hdsmall:d ≤ xab B):(∏ p ∈ A,p).Coprime d:=by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpd
  have hpos:(∏ p ∈ A,p) ≠ 0:=prod_ne_zero_iff.mpr
    (fun q hq => (xao B q (hA hq)).ne_zero)
  have hpA:=hp.mem_primeFactors hpa hpos
  rw [Nat.primeFactors_prod (fun q hq => xao B q (hA hq))] at hpA
  have hpP:=hA hpA
  have hpgt:xab B < p:=by
    exact_mod_cast (mem_filter.mp hpP).2
  exact (not_lt_of_ge ((Nat.le_of_dvd hd hpd).trans hdsmall)) hpgt
theorem xly {a b c:ℕ} {j:ℤ}
    (hac:a.Coprime c) (haj:a.Coprime j.natAbs)
    (he:(a:ℤ)-b = j*c):a.Coprime b:=by
  apply Nat.coprime_of_dvd'
  intro p hp hpa hpb
  have hpjc:(p:ℤ) ∣ j*c:=by
    rw [← he]
    exact dvd_sub (by exact_mod_cast hpa) (by exact_mod_cast hpb)
  have hpjc' : p ∣ j.natAbs*c:=by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using Int.natCast_dvd.mp hpjc
  have hpj:p ∣ j.natAbs:=(hac.coprime_dvd_left hpa).dvd_mul_right.mp hpjc'
  exact Nat.dvd_one.mpr (Nat.eq_one_of_dvd_coprimes haj hpa hpj)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xfG {a b c m:ℕ} {j:ℤ}
    (hc:0 < c) (ha:c ∣ a*m+1) (hb:c ∣ b*m+1)
    (he:(a:ℤ)-b = j*c) :
    ((b*((a*m+1)/c):ℕ):ℤ)+j = ((a*((b*m+1)/c):ℕ):ℤ):=by
  have hqa:(c:ℤ)*((a*m+1)/c:ℕ) = (a:ℤ)*m+1:=by
    exact_mod_cast Nat.mul_div_cancel' ha
  have hqb:(c:ℤ)*((b*m+1)/c:ℕ) = (b:ℤ)*m+1:=by
    exact_mod_cast Nat.mul_div_cancel' hb
  change (b:ℤ)*(((a*m+1)/c:ℕ):ℤ)+j =
    (a:ℤ)*(((b*m+1)/c:ℕ):ℤ)
  apply mul_left_cancel₀ (show (c:ℤ) ≠ 0 by exact_mod_cast (ne_of_gt hc))
  linear_combination (b:ℤ)*hqa - (a:ℤ)*hqb - he
theorem xhC {a b c n:ℕ} {j:ℤ}
    (ha:0 < a) (hc:0 < c) (hn:0 < n) (hb:b ∣ n)
    (he:(a:ℤ)-b = j*c) (hcop:a.Coprime j.natAbs)
    (hdiv:(a:ℤ) ∣ (n:ℤ)+j) :
    ∃! m:ℕ,c*(n/b) = a*m+1:=by
  have hb0:0 < b:=Nat.pos_of_dvd_of_pos hb hn
  have hnb:b*(n/b) = n:=Nat.mul_div_cancel' hb
  have hcop' : IsCoprime (a:ℤ) j:=by
    have h:=hcop.isCoprime
    exact h.of_isCoprime_of_dvd_right Int.dvd_natAbs_self
  have hd' : (a:ℤ) ∣ (b:ℤ)*((n/b:ℕ):ℤ)+j:=by
    have hid:(b:ℤ)*((n/b:ℕ):ℤ) = n:=by exact_mod_cast hnb
    rwa [hid]
  obtain ⟨m,hm⟩:=(xlA he hcop').mpr hd'
  have hnq:0 < n/b:=Nat.div_pos (Nat.le_of_dvd hn hb) hb0
  have hmul:0 ≤ (a:ℤ)*m:=by
    have hcz:(1:ℤ) ≤ (c:ℤ)*((n/b:ℕ):ℤ):=by
      exact_mod_cast Nat.mul_pos hc hnq
    linarith
  have hm0:0 ≤ m:=nonneg_of_mul_nonneg_right hmul (by exact_mod_cast ha)
  refine ⟨m.toNat,?_,?_⟩
  · have heq:(c:ℤ)*((n/b:ℕ):ℤ) = (a:ℤ)*(m.toNat:ℤ)+1:=by
      simpa only [Int.toNat_of_nonneg hm0] using hm
    exact_mod_cast heq
  · intro m' hm'
    apply Nat.eq_of_mul_eq_mul_left ha
    have hmnat:c*(n/b) = a*m.toNat+1:=by
      have heq:(c:ℤ)*((n/b:ℕ):ℤ) = (a:ℤ)*(m.toNat:ℤ)+1:=by
        simpa only [Int.toNat_of_nonneg hm0] using hm
      exact_mod_cast heq
    omega
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xaF (a b c n:ℕ):ℕ:=(c*(n/b)-1)/a
noncomputable def xeR (a b c N:ℕ):Finset ℕ:=
  (range N).filter (fun m => a*m < N ∧ b*m < N ∧ c ∣ a*m+1 ∧ c ∣ b*m+1)
noncomputable def xcm (a b c N:ℕ) (j:ℤ):Finset ℕ:=
  (Icc 1 (b*N)).filter (fun n => b ∣ n ∧ (a:ℤ) ∣ (n:ℤ)+j ∧
    a*xaF a b c n < N ∧ b*xaF a b c n < N)
theorem xfs {a b c n m:ℕ} (ha:0 < a)
    (h:c*(n/b) = a*m+1):xaF a b c n = m:=by
  unfold xaF
  rw [h,Nat.add_sub_cancel,Nat.mul_div_cancel_left m ha]
theorem xlv {a b c N:ℕ} {j:ℤ}
    (ha:0 < a) (hb:0 < b) (hc:0 < c)
    (he:(a:ℤ)-b = j*c) {m:ℕ} (hm:m ∈ xeR a b c N) :
    b*((a*m+1)/c) ∈ xcm a b c N j ∧
      xaF a b c (b*((a*m+1)/c)) = m:=by
  classical
  obtain ⟨_,ham,hbm,hca,hcb⟩:=mem_filter.mp hm
  let z:=(a*m+1)/c
  have hcz:c*z = a*m+1:=Nat.mul_div_cancel' hca
  have hz:0 < z:=by nlinarith
  have hdiv:b ∣ b*z:=dvd_mul_right b z
  have hnb:(b*z)/b = z:=Nat.mul_div_cancel_left z hb
  have hinv:xaF a b c (b*z) = m:=
    xfs ha (by rw [hnb]; exact hcz)
  refine ⟨?_,hinv⟩
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨Nat.mul_pos hb hz,?_⟩,hdiv,?_,?_,?_⟩
  · have hzN:z ≤ N:=(Nat.div_le_self _ _).trans (by omega)
    exact Nat.mul_le_mul_left b hzN
  · have hends:=xfG hc hca hcb he
    rw [hends]
    exact_mod_cast (dvd_mul_right a ((b*m+1)/c))
  · change a*xaF a b c (b*z) < N
    rwa [hinv]
  · change b*xaF a b c (b*z) < N
    rwa [hinv]
theorem xft {a b c N:ℕ} {j:ℤ}
    (ha:0 < a) (hc:0 < c) (he:(a:ℤ)-b = j*c)
    (hcop:a.Coprime j.natAbs) {n:ℕ} (hn:n ∈ xcm a b c N j) :
    xaF a b c n ∈ xeR a b c N ∧
      b*((a*xaF a b c n+1)/c) = n:=by
  classical
  obtain ⟨hnrange,hbn,hd,ham,hbm⟩:=mem_filter.mp hn
  have hn0:0 < n:=(mem_Icc.mp hnrange).1
  obtain ⟨m,hm,_⟩:=xhC ha hc hn0 hbn he hcop hd
  have hinv:xaF a b c n = m:=xfs ha hm
  have hca:c ∣ a*m+1:=by rw [← hm]; exact dvd_mul_right c (n/b)
  have hcb:c ∣ b*m+1:=by
    have hdiff:(c:ℤ) ∣ (a:ℤ)-b:=⟨j,by simpa only [mul_comm] using he⟩
    have hx:(c:ℤ) ∣ (a:ℤ)*m+1:=by exact_mod_cast hca
    have hy:=dvd_sub hx (dvd_mul_of_dvd_left hdiff (m:ℤ))
    have hz:(a:ℤ)*m+1-((a:ℤ)-b)*m = (b:ℤ)*m+1:=by ring
    rw [hz] at hy
    exact_mod_cast hy
  have hmN:m < N:=by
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
noncomputable def xfz (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (v:ℕ → ℕ → ℝ) (D A E:Finset ℕ) (m:ℕ):ℝ:=
  xhh B L τ C u D m *
    (xat B L τ C (∏ p ∈ A,p) *
      xbY B L τ C (((∏ p ∈ A,p)*m+1)/(∏ p ∈ D,p)) *
        v (∏ p ∈ A,p) (∏ p ∈ D,p)) *
    (xat B L τ C (∏ p ∈ E,p) *
      xbY B L τ C (((∏ p ∈ E,p)*m+1)/(∏ p ∈ D,p)) *
        v (∏ p ∈ E,p) (∏ p ∈ D,p))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xcx (B L:ℕ) (τ C:ℝ)
    (u:ℕ → ℝ) (v:ℕ → ℕ → ℝ) (a b c:ℕ) (j:ℤ) (n:ℕ):ℝ:=
  (u c*xat B L τ C c *
    xbY B L τ C (xaF a b c n)) *
  (xat B L τ C a*xbY B L τ C (n/b)*v a c) *
  (xat B L τ C b *
    xbY B L τ C (((n:ℤ)+j).toNat/a)*v b c)
theorem xlw {a b c N:ℕ} {j:ℤ}
    (ha:0 < a) (hb:0 < b) (hc:0 < c)
    (he:(a:ℤ)-b = j*c) (hcop:a.Coprime j.natAbs)
    {n:ℕ} (hn:n ∈ xcm a b c N j) :
    (a*xaF a b c n+1)/c = n/b ∧
      (b*xaF a b c n+1)/c = ((n:ℤ)+j).toNat/a:=by
  obtain ⟨hm,hback⟩:=xft ha hc he hcop hn
  obtain ⟨_,_,_,hca,hcb⟩:=mem_filter.mp hm
  constructor
  · calc
      _ = (b*((a*xaF a b c n+1)/c))/b:=
        (Nat.mul_div_cancel_left _ hb).symm
      _ = n/b:=congrArg (fun t => t/b) hback
  · have hend:(n:ℤ)+j = ((a*((b*xaF a b c n+1)/c):ℕ):ℤ):=by
      have h:=xfG hc hca hcb he
      rwa [hback] at h
    rw [hend,Int.toNat_natCast,Nat.mul_div_cancel_left _ ha]
theorem xhg {B L:ℕ} (τ C:ℝ)
    (u:ℕ → ℝ) (v:ℕ → ℕ → ℝ) {D A E:Finset ℕ} {N:ℕ} {j:ℤ}
    (ha:0 < ∏ p ∈ A,p) (hb:0 < ∏ p ∈ E,p) (hc:0 < ∏ p ∈ D,p)
    (he:((∏ p ∈ A,p:ℕ):ℤ)-(∏ p ∈ E,p:ℕ) = j*(∏ p ∈ D,p:ℕ))
    (hcop:(∏ p ∈ A,p).Coprime j.natAbs) {n:ℕ}
    (hn:n ∈ xcm (∏ p ∈ A,p) (∏ p ∈ E,p) (∏ p ∈ D,p) N j) :
    xfz B L τ C u v D A E
        (xaF (∏ p ∈ A,p) (∏ p ∈ E,p) (∏ p ∈ D,p) n) =
      xcx B L τ C u v
        (∏ p ∈ A,p) (∏ p ∈ E,p) (∏ p ∈ D,p) j n:=by
  obtain ⟨hqa,hqb⟩:=xlw ha hb hc he hcop hn
  unfold xfz xcx xhh
  rw [hqa,hqb]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xaH.total_upper {B L:ℕ} {τ C:ℝ} {S:Finset ℕ}
    (h:xaH B L τ C S) (hL:1 ≤ L) :
    (S.card:ℝ) ≤ (1/2+τ)*xcV B:=by
  have hL0:(L:ℝ) ≠ 0:=by exact_mod_cast (by omega:L ≠ 0)
  simpa only [div_self hL0,primePrefix,lt_self_iff_false,ite_false] using
    (h.1 L (mem_Icc.mpr ⟨hL,le_rfl⟩)).2
theorem xoI {B L:ℕ} {τ C:ℝ} {S R:Finset ℕ}
    (hS:xaH B L τ C S) (hR:xaH B L τ C R) (hL:1 ≤ L) :
    ((S ∪ R).card:ℝ) ≤ (1+2*τ)*xcV B:=by
  have hcard:((S ∪ R).card:ℝ) ≤ (S.card:ℝ)+(R.card:ℝ):=by
    exact_mod_cast card_union_le S R
  have hs:=hS.total_upper hL
  have hr:=hR.total_upper hL
  nlinarith only [hcard,hs,hr]
theorem xhS {L:ℕ} (hL:1 ≤ L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∀ᶠ B:ℕ in atTop,∀ C:ℝ,∀ S R:Finset ℕ,
      xaH B L τ C S → xaH B L τ C R →
        2^(S ∪ R).card ≤ B:=by
  have hlog2:=Real.log_two_lt_d9
  have hlog20:0 ≤ Real.log 2:=Real.log_nonneg (by norm_num)
  have hc0:0 ≤ (1+2*τ)*Real.log 2:=mul_nonneg (by linarith) hlog20
  have hc1:(1+2*τ)*Real.log 2 ≤ 1:=by
    have ht:τ ≤ 1/1000:=hτsmall
    have hm:=mul_le_mul_of_nonneg_right ht hlog20
    nlinarith
  filter_upwards [xgh.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    eventually_gt_atTop 1] with B hR hlog hB
  intro C S R hS hSR
  change 1 ≤ Real.log (B:ℝ) at hlog
  have hB0:(0:ℝ) < B:=by exact_mod_cast (lt_trans Nat.zero_lt_one hB)
  have hB1:(1:ℝ) ≤ B:=by exact_mod_cast hB.le
  have hRB:xay B ≤ (B:ℝ):=by
    unfold xay
    apply div_le_self hB0.le
    linarith only [hlog]
  have hcount:=xoI hS hSR hL
  have hp:(2:ℝ)^(S ∪ R).card ≤ (B:ℝ):=by
    calc
      _ = Real.exp (Real.log 2*((S ∪ R).card:ℝ)):=by
        rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num)]
      _ ≤ Real.exp (Real.log 2*((1+2*τ)*xcV B)):=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcount hlog20)
      _ = (xay B)^((1+2*τ)*Real.log 2):=by
        rw [Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hR)]
        unfold xcV
        congr 1
        ring
      _ ≤ (B:ℝ)^((1+2*τ)*Real.log 2):=
        Real.rpow_le_rpow (by linarith only [hR]) hRB hc0
      _ ≤ (B:ℝ)^((1:ℝ)):=Real.rpow_le_rpow_of_exponent_le hB1 hc1
      _ = _:=Real.rpow_one _
  exact_mod_cast hp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xeo (D A E:Finset ℕ):ℤ:=
  (((∏ p ∈ A,p:ℕ):ℤ)-(∏ p ∈ E,p:ℕ))/(∏ p ∈ D,p:ℕ)
abbrev xfW (T:ℕ) (D A E:Finset ℕ):Prop:=
  A ≠ E ∧ xeo D A E ≠ 0 ∧ (xeo D A E).natAbs < T ∧
    ((∏ p ∈ A,p:ℕ):ℤ)-(∏ p ∈ E,p:ℕ) = xeo D A E*(∏ p ∈ D,p:ℕ) ∧
    (∏ p ∈ A,p).Coprime (xeo D A E).natAbs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
abbrev xaN:=Finset ℕ × (Finset ℕ × Finset ℕ)
open Classical in
noncomputable def xbF (B T:ℕ):Finset xaN:=
  ((xaa B).powerset ×ˢ
    ((xaa B).powerset ×ˢ (xaa B).powerset)).filter
      (fun i => xfW T i.1 i.2.1 i.2.2)
noncomputable def xap (i:xaN):ℤ:=
  xeo i.1 i.2.1 i.2.2
noncomputable def xbi (N:ℕ) (i:xaN):Finset ℕ:=
  xcm (∏ p ∈ i.2.1,p) (∏ p ∈ i.2.2,p) (∏ p ∈ i.1,p) N (xap i)
noncomputable def xbj (B L:ℕ) (τ C:ℝ) (T:ℕ)
    (i:xaN) (n:ℕ):ℝ:=
  xcx B L τ C (xbL B) (xbA T)
    (∏ p ∈ i.2.1,p) (∏ p ∈ i.2.2,p) (∏ p ∈ i.1,p) (xap i) n
open Classical in
noncomputable def xcf (B L:ℕ) (τ C:ℝ) (T N:ℕ)
    (j:ℤ) (n:ℕ):ℝ:=
  ∑ i ∈ xbF B T,
    if xap i = j ∧ n ∈ xbi N i then xbj B L τ C T i n else 0
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xiO (B L:ℕ) (τ C:ℝ)
    (u:ℕ → ℝ) (v:ℕ → ℕ → ℝ) (hu : ∀ c,0 ≤ u c)
    (hv : ∀ a c,0 ≤ v a c) (a b c:ℕ) (j:ℤ) (n:ℕ) :
    0 ≤ xcx B L τ C u v a b c j n:=by
  have hA (d l:ℕ):0 ≤ xat B L τ C d *
      xbY B L τ C l*v d c:=
    mul_nonneg (mul_nonneg (xcR B L τ C d)
      (xcF B L τ C _)) (hv d c)
  have hC:0 ≤ u c*xat B L τ C c *
      xbY B L τ C (xaF a b c n):=
    mul_nonneg (mul_nonneg (hu c) (xcR B L τ C c))
      (xcF B L τ C _)
  exact mul_nonneg (mul_nonneg hC (hA a (n/b))) (hA b (((n:ℤ)+j).toNat/a))
theorem xoy (B L:ℕ) (τ C:ℝ)
    (T N:ℕ) (j:ℤ) (n:ℕ):0 ≤ xcf B L τ C T N j n:=by
  classical
  apply sum_nonneg
  intro i _
  split_ifs
  · exact xiO B L τ C (xbL B)
      (xbA T) (fun _ => (xbX _).1)
      (fun _ _ => (xbX _).1) _ _ _ _ _
  · rfl
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem xih {L:ℕ} (hL:1 ≤ L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (a b c:ℕ) (S₀ S₁ S₂:Finset ℕ),
      (xat B L τ C a*xaL B L τ C S₀ *
        (xat B L τ C b*xaL B L τ C S₁) *
        (xat B L τ C c*xaL B L τ C S₂))/(B:ℝ) ≤
          (B:ℝ)^(-(7/100:ℝ)):=by
  let ε:=(1-6*xaO τ-(7/100:ℝ))/12
  have hm:=(xpZ hτsmall).2.1
  have hε:0 < ε:=by dsimp [ε]; linarith
  have hexp:6*(xaO τ+ε)-1 ≤ -(7/100:ℝ):=by dsimp [ε]; linarith
  filter_upwards [xoJ hL hτ hε,eventually_gt_atTop 1] with B hcap hB
  intro C a b c S₀ S₁ S₂
  have hBpos:(0:ℝ) < B:=by exact_mod_cast (lt_trans Nat.zero_lt_one hB)
  have hB1:(1:ℝ) ≤ B:=by exact_mod_cast hB.le
  let Q:=(B:ℝ)^(xaO τ+ε)
  have hQ:0 ≤ Q:=Real.rpow_nonneg (Nat.cast_nonneg B) _
  have hpair (n:ℕ) (S:Finset ℕ) :
      xat B L τ C n*xaL B L τ C S ≤ Q*Q:=
    mul_le_mul ((hcap C).2 n) ((hcap C).1 S)
      (xcF B L τ C S) hQ
  have hprod:xat B L τ C a*xaL B L τ C S₀ *
      (xat B L τ C b*xaL B L τ C S₁) *
      (xat B L τ C c*xaL B L τ C S₂) ≤ Q^6:=by
    have h:=mul_le_mul (mul_le_mul (hpair a S₀) (hpair b S₁)
      (mul_nonneg (xcR B L τ C b)
        (xcF B L τ C S₁)) (mul_nonneg hQ hQ)) (hpair c S₂)
      (mul_nonneg (xcR B L τ C c)
        (xcF B L τ C S₂)) (by positivity)
    convert! h using 1; ring
  calc
    _ ≤ Q^6/(B:ℝ):=div_le_div_of_nonneg_right hprod hBpos.le
    _ = (B:ℝ)^(6*(xaO τ+ε)-1):=by
      dsimp [Q]
      rw [Real.rpow_sub hBpos,Real.rpow_one,
        show 6*(xaO τ+ε) = (xaO τ+ε)*(6:ℝ) by ring,
        Real.rpow_mul hBpos.le]
      norm_num
    _ ≤ _:=Real.rpow_le_rpow_of_exponent_le hB1 hexp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
open Classical in
noncomputable def xau (B L:ℕ) (τ C:ℝ) (S:Finset ℕ):Finset (Finset ℕ):=
  S.powerset.filter (fun A => xaH B L τ C A ∧ xaH B L τ C (S \ A))
theorem xbb {B L:ℕ} {τ C:ℝ} {S A:Finset ℕ} :
    A ∈ xau B L τ C S ↔
      A ⊆ S ∧ xaH B L τ C A ∧ xaH B L τ C (S \ A):=by
  classical
  simp [xau]
theorem xfu {L:ℕ} (hL:1 ≤ L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∀ᶠ B:ℕ in atTop,∀ C:ℝ,∀ S:Finset ℕ,
      (xau B L τ C S).card ≤ B:=by
  classical
  filter_upwards [xhS hL hτ hτsmall] with B hB
  intro C S
  by_cases hn:(xau B L τ C S).Nonempty
  · obtain ⟨A,hA⟩:=hn
    obtain ⟨hAS,hreg,hrem⟩:=xbb.mp hA
    have hcount:=hB C A (S \ A) hreg hrem
    have he:A ∪ (S \ A) = S:=union_sdiff_of_subset hAS
    rw [he] at hcount
    exact (card_le_card (filter_subset _ _)).trans (by simpa only [card_powerset] using hcount)
  · simp only [not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact Nat.zero_le B
abbrev xac (M:ℕ):=(Fin M × Fin M) × (Finset ℕ × Finset ℕ)
noncomputable def xah {M:ℕ} (e:xac M):ℕ:=∏ p ∈ e.2.1,p
noncomputable def xan {M:ℕ} (e:xac M):ℕ:=∏ p ∈ e.2.2,p
def xaP {M:ℕ} (e:xac M):ℕ:=e.1.2.val-e.1.1.val
noncomputable def xae {M:ℕ} (e:xac M):ℕ:=
  (xan e-xah e)/xaP e
open Classical in
noncomputable def xej (B L M:ℕ) (τ C:ℝ) (S:Fin M → Finset ℕ) :
    Finset (xac M):=
  (univ:Finset (Fin M × Fin M)).biUnion (fun ik =>
    ((xau B L τ C (S ik.1)).product (xau B L τ C (S ik.2))).image
      (fun ab => (ik,ab)))
def xaq {M:ℕ} (B L T H:ℕ) (τ C:ℝ)
    (e:xac M):Prop:=
  e.1.1 < e.1.2 ∧ H < xaP e ∧ xaP e < T ∧
  0 < xae e ∧
  xan e = xah e+xaP e*xae e ∧
  (xah e).Coprime (xan e) ∧
  (xah e).Coprime (xae e) ∧
  (xan e).Coprime (xae e) ∧
  xae e = ∏ p ∈ xag B (xae e),p ∧
  xaH B L τ C (xag B (xae e)) ∧
  (B:ℝ) ≤ Real.log (xae e) ∧
  Real.log (xae e) ≤ 2*B ∧
  T*xae e ≤ xah e ∧ xah e ≤ 2*T*xae e ∧
  T*xae e ≤ xan e ∧ xan e ≤ 2*T*xae e
open Classical in
noncomputable def xai (B L T H M:ℕ) (τ C:ℝ) (S:Fin M → Finset ℕ) :
    Finset (xac M):=
  (xej B L M τ C S).filter (xaq B L T H τ C)
theorem xjo {L:ℕ} (hL:1 ≤ L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (M:ℕ) (S:Fin M → Finset ℕ),
      (xej B L M τ C S).card ≤ M^2*B^2:=by
  classical
  filter_upwards [xfu hL hτ hτsmall] with B hB
  intro C M S
  unfold xej
  calc
    _ ≤ ∑ ik:Fin M × Fin M,
        (((xau B L τ C (S ik.1)).product
          (xau B L τ C (S ik.2))).image (fun ab => (ik,ab))).card:=card_biUnion_le
    _ ≤ ∑ _ik:Fin M × Fin M,B*B:=by
      apply sum_le_sum
      intro ik _
      exact card_image_le.trans (by
        rw [Finset.product_eq_sprod,Finset.card_product]
        exact Nat.mul_le_mul (hB C (S ik.1)) (hB C (S ik.2)))
    _ = _:=by simp [pow_two,mul_assoc]
theorem xfl {L:ℕ} (hL:1 ≤ L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M:ℕ) (S:Fin M → Finset ℕ),
      (xai B L T H M τ C S).card ≤ M^2*B^2:=by
  classical
  filter_upwards [xjo hL hτ hτsmall] with B hB
  intro C T H M S
  exact (card_le_card (filter_subset _ _)).trans (hB C M S)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
noncomputable def xez (b c:ℕ) (i:ℤ):ℚ:=(b:ℚ)/c-i
theorem xic {b c:ℕ} (hbc:b.Coprime c) (i:ℤ) :
    ((b:ℤ)-i*c).natAbs.Coprime c:=by
  change Int.gcd ((b:ℤ)-i*c) (c:ℤ) = 1
  rw [Int.gcd_sub_mul_right_left]
  simpa only [Int.gcd,Int.natAbs_natCast] using hbc
theorem xfP (b c:ℕ) (i:ℤ) (hc:c ≠ 0) :
    xez b c i = (((b:ℤ)-i*c:ℤ):ℚ)/(c:ℚ):=by
  unfold xez
  push_cast
  have hcq:(c:ℚ) ≠ 0:=by exact_mod_cast hc
  field_simp
theorem xib {b c b' c' : ℕ} {i i' : ℤ}
    (hc:0 < c) (hc' : 0 < c') (hbc:b.Coprime c) (hbc' : b'.Coprime c')
    (he:xez b c i = xez b' c' i') :
    c = c' ∧ (b' : ℤ) = b+(i'-i)*c:=by
  rw [xfP b c i hc.ne',
    xfP b' c' i' hc'.ne'] at he
  have hr:=Rat.div_int_inj (by exact_mod_cast hc:(0:ℤ) < c)
    (by exact_mod_cast hc' : (0:ℤ) < c')
    (by simpa only [Int.natAbs_natCast] using xic hbc i)
    (by simpa only [Int.natAbs_natCast] using xic hbc' i') he
  have hcc:c = c':=by exact_mod_cast hr.2
  refine ⟨hcc,?_⟩
  subst c'
  linear_combination -hr.1
theorem xpM {b c:ℕ}
    (hbc:b.Coprime c) (hc:1 < c) (t:ℤ):(b:ℤ)+t*c ≠ 0:=by
  intro he
  have hg:Int.gcd ((b:ℤ)+t*c) (c:ℤ) = 1:=by
    rw [Int.gcd_add_mul_right_left]
    simpa only [Int.gcd,Int.natAbs_natCast] using hbc
  rw [he,Int.zero_gcd,Int.natAbs_natCast] at hg
  omega
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem xnA {B L M:ℕ} {τ C:ℝ} {S:Fin M → Finset ℕ}
    {e:xac M} :
    e ∈ xej B L M τ C S ↔
      e.2.1 ∈ xau B L τ C (S e.1.1) ∧
      e.2.2 ∈ xau B L τ C (S e.1.2):=by
  unfold xej
  constructor
  · intro h
    obtain ⟨ik,_,h⟩:=mem_biUnion.mp h
    obtain ⟨ab,hab,he⟩:=mem_image.mp h
    subst e
    simpa only [Finset.product_eq_sprod,mem_product] using hab
  · rintro ⟨hlo,hhi⟩
    apply mem_biUnion.mpr
    refine ⟨e.1,mem_univ _,mem_image.mpr ⟨e.2,?_,by cases e; rfl⟩⟩
    simpa only [Finset.product_eq_sprod,mem_product] using And.intro hlo hhi
open Classical in
theorem xaW {B L T H M:ℕ} {τ C:ℝ} {S:Fin M → Finset ℕ}
    {e:xac M} :
    e ∈ xai B L T H M τ C S ↔
      (e.2.1 ∈ xau B L τ C (S e.1.1) ∧
        e.2.2 ∈ xau B L τ C (S e.1.2)) ∧
      xaq B L T H τ C e:=by
  simp only [xai,mem_filter,xnA]
noncomputable def xbt {M:ℕ} (e:xac M):ℚ:=
  xez (xah e) (xae e) (e.1.1.val+1)
theorem xjp {B L T H M:ℕ} {τ C:ℝ}
    {S:Fin M → Finset ℕ} (hS : ∀ i,S i ⊆ xaa B)
    {e f:xac M}
    (he:e ∈ xai B L T H M τ C S)
    (hf:f ∈ xai B L T H M τ C S)
    (hpair:e.1 = f.1) (hroot:xbt e = xbt f):e = f:=by
  obtain ⟨hes,hea⟩:=xaW.mp he
  obtain ⟨hfs,hfa⟩:=xaW.mp hf
  obtain ⟨_,_,_,hec,herel,_,hecop,_⟩:=hea
  obtain ⟨_,_,_,hfc,hfrel,_,hfcop,_⟩:=hfa
  have hlpos:e.1.1.val = f.1.1.val:=congrArg (fun p:Fin M × Fin M => p.1.val) hpair
  have huniq:=xib hec hfc hecop hfcop hroot
  have hlow:xah e = xah f:=by
    have hz:=huniq.2
    rw [hlpos] at hz
    simp only [sub_self,zero_mul,add_zero] at hz
    exact_mod_cast hz.symm
  have hhigh:xan e = xan f:=by
    have hlag:xaP e = xaP f:=congrArg
      (fun p:Fin M × Fin M => p.2.val-p.1.val) hpair
    rw [herel,hfrel,hlow,hlag,huniq.1]
  have heb:=(xbb.mp hes.1).1.trans (hS _)
  have hfb:=(xbb.mp hfs.1).1.trans (hS _)
  have hea':=(xbb.mp hes.2).1.trans (hS _)
  have hfa':=(xbb.mp hfs.2).1.trans (hS _)
  have hb:e.2.1 = f.2.1:=xdW (xao B) heb hfb hlow
  have ha:e.2.2 = f.2.2:=xdW (xao B) hea' hfa' hhigh
  exact Prod.ext hpair (Prod.ext hb ha)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xnd {p:ℕ} (hp:p.Prime) {d:ℝ}
    (hd:0 ≤ d) (hd1:d ≤ 1) :
    ((1 - d/p)⁻¹)^2 ≤ 1+24/(p:ℝ):=by
  have hp2:(2:ℝ) ≤ p:=by exact_mod_cast hp.two_le
  have hp0:(0:ℝ) < p:=by linarith
  have hx:1/(p:ℝ) ≤ 1/2:=one_div_le_one_div_of_le (by norm_num) hp2
  have hs0:0 < 1 - d/(p:ℝ):=by
    have:d/(p:ℝ) ≤ 1/2:=(div_le_iff₀ hp0).mpr (by linarith)
    linarith
  have hs1:1 - d/(p:ℝ) ≤ 1:=sub_le_self _ (div_nonneg hd hp0.le)
  have hcube:1 ≤ (1 - d/(p:ℝ))^3*(1+24/(p:ℝ)):=by
    simpa only [div_eq_mul_inv,one_mul] using
      xnD (by positivity:(0:ℝ) ≤ 1/p) hx hd hd1
  have hsquare:(1 - d/(p:ℝ))^3 ≤ (1 - d/(p:ℝ))^2:=by
    exact pow_le_pow_of_le_one hs0.le hs1 (by norm_num)
  have hsq:1 ≤ (1 - d/(p:ℝ))^2*(1+24/(p:ℝ)):=
    hcube.trans (mul_le_mul_of_nonneg_right hsquare (by positivity))
  rw [inv_pow]
  exact (inv_le_iff_one_le_mul₀ (sq_pos_of_pos hs0)).mpr (by simpa only [mul_comm] using hsq)
open Classical in
theorem xlr (P:Finset ℕ) (a b:ℕ → Prop) (f:ℕ → ℝ)
    (hf : ∀ p ∈ P,0 < f p ∧ f p ≤ 1) :
    (∏ p ∈ P.filter (fun p => ¬a p ∧ ¬b p),f p)^2 ≤
      (∏ p ∈ P,f p)^2*(∏ p ∈ P.filter a,(f p)⁻¹)^2 *
        (∏ p ∈ P.filter b,(f p)⁻¹)^2:=by
  rw [← prod_pow,prod_filter]
  have hlocal (p:ℕ) (hp:p ∈ P) :
      (if ¬a p ∧ ¬b p then f p^2 else 1) ≤
        f p^2*(if a p then (f p)⁻¹^2 else 1)*(if b p then (f p)⁻¹^2 else 1):=by
    have heq:f p^2*(f p)⁻¹^2 = 1:=by
      rw [← mul_pow,mul_inv_cancel₀ (hf p hp).1.ne',one_pow]
    have hinv:1 ≤ (f p)⁻¹^2:=one_le_pow₀ ((one_le_inv₀ (hf p hp).1).mpr (hf p hp).2)
    by_cases ha:a p <;> by_cases hb:b p <;>
      simp only [ha,hb,not_true_eq_false,not_false_eq_true,and_self,and_false,
        false_and,ite_true,ite_false,mul_one,heq,one_mul] <;>
      first | exact hinv | exact le_rfl
  calc
    _ ≤ ∏ p ∈ P,f p^2*(if a p then (f p)⁻¹^2 else 1) *
        (if b p then (f p)⁻¹^2 else 1):=by
      apply Finset.prod_le_prod
      · intro p _
        split_ifs <;> positivity
      · exact hlocal
    _ = _:=by
      simp only [prod_mul_distrib,← prod_pow,← prod_filter]
open Classical in
theorem xls (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (d:ℕ → ℝ) (hd : ∀ p ∈ P,0 ≤ d p ∧ d p ≤ 1) {j:ℕ} (hj:j ≠ 0) :
    (∏ p ∈ P.filter (fun p => p ∣ j),(1 - d p/p)⁻¹)^2 ≤ xaw 24 j:=by
  rw [← prod_pow]
  calc
    _ ≤ ∏ p ∈ P.filter (fun p => p ∣ j),(1+24/(p:ℝ)):=by
      apply Finset.prod_le_prod (fun _ _ => sq_nonneg _)
      intro p hp
      exact xnd (hP p (mem_filter.mp hp).1)
        (hd p (mem_filter.mp hp).1).1 (hd p (mem_filter.mp hp).1).2
    _ ≤ _:=by
      apply prod_le_prod_of_subset_of_one_le
      · intro p hp
        exact (hP p (mem_filter.mp hp).1).mem_primeFactors (mem_filter.mp hp).2 hj
      · intros; positivity
      · intro p _ _
        exact le_add_of_nonneg_right (by positivity)
theorem xnl (κ:ℝ) :
    ∀ᶠ B:ℕ in atTop,∀ (b:ℕ) (S:Finset ℕ),b ≠ 0 →
      (b:ℝ) ≤ Real.exp (κ*B) → S ⊆ b.primeFactors →
      (∀ p ∈ S,xab B ≤ p) →
      (∏ p ∈ S,(1 - 1/(p:ℝ))⁻¹)^2 ≤ Real.exp 1:=by
  have hlim:Tendsto (fun B:ℕ => (4*κ/Real.log 2) *
      ((B:ℝ)/(xab B:ℝ))) atTop (𝓝 0):=by
    have h:=((xey (k:=1) (by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul (4*κ/Real.log 2)
    simpa only [Function.comp_def,xab,Nat.cast_pow,pow_one,mul_zero] using h
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_gt_atTop 1] with B hsmall hB
  intro b S hb hbsize hS hcut
  have hP0:(0:ℝ) < xab B:=by exact_mod_cast pow_pos (Nat.zero_lt_of_lt hB) 1000
  have hprime : ∀ p ∈ S,p.Prime:=fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
  have hprod:(∏ p ∈ S,p) ∣ b:=
    (prod_dvd_prod_of_subset _ _ id hS).trans (Nat.prod_primeFactors_dvd b)
  have hcard:(S.card:ℝ)*Real.log 2 ≤ κ*B:=by
    refine (xfO S hprime).trans ?_
    have hle:(∏ p ∈ S,p:ℕ) ≤ b:=Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hprod
    have hp0:(0:ℝ) < (∏ p ∈ S,p:ℕ):=by exact_mod_cast prod_pos (fun p hp => (hprime p hp).pos)
    have hle' : (∏ p ∈ S,p:ℕ) ≤ (b:ℝ):=by exact_mod_cast hle
    have hbpos:(0:ℝ) < b:=by exact_mod_cast Nat.pos_of_ne_zero hb
    exact (Real.log_le_log hp0 hle').trans
      (by simpa only [Real.log_exp] using Real.log_le_log hbpos hbsize)
  have hinv:=xhp hP0 (by norm_num:(0:ℝ) ≤ 1)
    le_rfl S hprime (fun p hp => by exact_mod_cast hcut p hp)
  have hs0:0 ≤ ∏ p ∈ S,(1 - 1/(p:ℝ))⁻¹:=by
    apply prod_nonneg
    intro p hp
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hprime p hp).two_le
    have hinvp:1/(p:ℝ) ≤ 1/2:=one_div_le_one_div_of_le (by norm_num) hp2
    exact inv_nonneg.mpr (by linarith)
  calc
    _ ≤ (Real.exp (2*(S.card:ℝ)/xab B))^2:=pow_le_pow_left₀ hs0 hinv 2
    _ = Real.exp (4*(S.card:ℝ)/xab B):=by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp 1:=by
      apply Real.exp_le_exp.mpr
      have hlog2:0 < Real.log 2:=Real.log_pos (by norm_num)
      have hcard':=(le_div_iff₀ hlog2).mpr hcard
      have h:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard' (by norm_num:(0:ℝ) ≤ 4)) hP0.le
      apply h.trans
      calc
        _ = (4*κ/Real.log 2)*((B:ℝ)/(xab B:ℝ)):=by ring
        _ ≤ 1:=hsmall
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xof {b:ℕ} (hb:b ≠ 0) (S:Finset ℕ)
    (hS:S ⊆ b.primeFactors) :
    (S.card:ℝ)*Real.log 2 ≤ Real.log b:=by
  have hprime : ∀ p ∈ S,p.Prime:=fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
  have hd:(∏ p ∈ S,p) ∣ b:=
    (prod_dvd_prod_of_subset _ _ id hS).trans (Nat.prod_primeFactors_dvd b)
  have hle:(∏ p ∈ S,p:ℕ) ≤ b:=Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hd
  have hp0:(0:ℝ) < (∏ p ∈ S,p:ℕ):=by
    exact_mod_cast prod_pos (fun p hp => (hprime p hp).pos)
  exact (xfO S hprime).trans
    (Real.log_le_log hp0 (by exact_mod_cast hle))
theorem xhw {b:ℤ} (hb:b ≠ 0)
    (S:Finset ℕ) (hS:S ⊆ b.natAbs.primeFactors)
    {P H:ℝ} (hP:0 < P) (hcut : ∀ p ∈ S,P ≤ (p:ℝ))
    (hsize:(b.natAbs:ℝ) ≤ Real.exp H) :
    ∑ p ∈ S,1/(p:ℝ) ≤ H/(Real.log 2*P):=by
  have hb0:b.natAbs ≠ 0:=Int.natAbs_ne_zero.mpr hb
  have hlog:=xof hb0 S hS
  have hbpos:(0:ℝ) < b.natAbs:=by exact_mod_cast Nat.pos_of_ne_zero hb0
  have hcard:(S.card:ℝ)*Real.log 2 ≤ H:=
    hlog.trans (by simpa only [Real.log_exp] using Real.log_le_log hbpos hsize)
  have hlog2:0 < Real.log 2:=Real.log_pos (by norm_num)
  calc
    _ ≤ ∑ _p ∈ S,1/P:=sum_le_sum (fun p hp => one_div_le_one_div_of_le hP (hcut p hp))
    _ = (S.card:ℝ)/P:=by simp [div_eq_mul_inv]
    _ ≤ (H/Real.log 2)/P:=div_le_div_of_nonneg_right ((le_div_iff₀ hlog2).mpr hcard) hP.le
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbN {M:ℕ} (e:xac M):ℤ:=
  (xah e:ℤ)-(e.1.1.val+1)*xae e
noncomputable def xaT {M:ℕ} (e:xac M) (s:Fin M):ℤ:=
  (xah e:ℤ)+((s.val:ℤ)-e.1.1.val)*xae e
noncomputable def xcc {M:ℕ} (e f:xac M):ℤ:=
  xbN e*xae f-xbN f*xae e
theorem xdg {B L T H M:ℕ} {τ C:ℝ}
    {e:xac M} (he:xaq B L T H τ C e) :
    Real.exp (B:ℝ) ≤ xae e ∧
      (xae e:ℝ) ≤ Real.exp (2*B):=by
  have hc:(0:ℝ) < xae e:=by exact_mod_cast he.2.2.2.1
  have hlo:=he.2.2.2.2.2.2.2.2.2.2.1
  have hhi:=he.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨(Real.exp_le_exp.mpr hlo).trans_eq (Real.exp_log hc),
    (Real.exp_log hc).symm.trans_le (Real.exp_le_exp.mpr hhi)⟩
theorem xfY {B T M b c:ℕ} {t:ℤ}
    (hB:2 ≤ B) (hT:(T:ℝ) ≤ Real.exp B) (hM:(M:ℝ) ≤ Real.exp B)
    (hc:(c:ℝ) ≤ Real.exp (2*B)) (hb:b ≤ 2*T*c) (ht:t.natAbs ≤ M) :
    (((b:ℤ)+t*c).natAbs:ℝ) ≤ Real.exp (5*B):=by
  have habs:((b:ℤ)+t*c).natAbs ≤ b+t.natAbs*c:=by
    simpa only [Int.natAbs_natCast,Int.natAbs_mul] using Int.natAbs_add_le (b:ℤ) (t*c)
  have ht' : (t.natAbs:ℝ) ≤ M:=by exact_mod_cast ht
  have hb' : (b:ℝ) ≤ 2*T*c:=by exact_mod_cast hb
  have hB' : (2:ℝ) ≤ B:=by exact_mod_cast hB
  have hbig:(3:ℝ) ≤ Real.exp (2*B):=by
    have h:=Real.add_one_le_exp (2*(B:ℝ))
    linarith
  calc
    (((b:ℤ)+t*c).natAbs:ℝ) ≤ (b:ℝ)+(t.natAbs:ℝ)*c:=by exact_mod_cast habs
    _ ≤ (2*(T:ℝ)+M)*c:=by nlinarith
    _ ≤ (3*Real.exp B)*Real.exp (2*B):=
      mul_le_mul (by linarith) hc (Nat.cast_nonneg c) (by positivity)
    _ = 3*Real.exp (3*B):=by rw [mul_assoc,← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (2*B)*Real.exp (3*B):=mul_le_mul_of_nonneg_right hbig (Real.exp_pos _).le
    _ = _:=by rw [← Real.exp_add]; congr 1; ring
theorem xgC {B L T H M:ℕ} {τ C:ℝ}
    (hB:2 ≤ B) (hT:(T:ℝ) ≤ Real.exp B) (hM:(M:ℝ) ≤ Real.exp B)
    {e:xac M} (he:xaq B L T H τ C e) :
    ((xbN e).natAbs:ℝ) ≤ Real.exp (5*B):=by
  have hi:e.1.1.val+1 ≤ M:=by have h:=e.1.1.isLt; omega
  have ht:(-(e.1.1.val+1:ℤ)).natAbs ≤ M:=by
    have hn:((e.1.1.val:ℤ)+1) = ((e.1.1.val+1:ℕ):ℤ):=by push_cast; rfl
    rw [Int.natAbs_neg,hn,Int.natAbs_natCast]
    exact hi
  have hh:=xfY hB hT hM (xdg he).2
    he.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ht
  simpa only [xbN,sub_eq_add_neg,neg_mul] using hh
theorem xeO {B L T H M:ℕ} {τ C:ℝ}
    (hB:2 ≤ B) (hT:(T:ℝ) ≤ Real.exp B) (hM:(M:ℝ) ≤ Real.exp B)
    {e:xac M} (he:xaq B L T H τ C e) (s:Fin M) :
    ((xaT e s).natAbs:ℝ) ≤ Real.exp (5*B):=by
  have ht:((s.val:ℤ)-e.1.1.val).natAbs ≤ M:=by
    have hh : |(s.val:ℤ)-e.1.1.val| ≤ (M:ℤ):=by
      apply abs_le.mpr
      have hs:=s.isLt
      have hi:=e.1.1.isLt
      constructor <;> omega
    rw [← Int.natCast_natAbs] at hh
    exact_mod_cast hh
  exact xfY hB hT hM (xdg he).2
    he.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ht
theorem xen {B L T H M:ℕ} {τ C:ℝ} (hB:2 ≤ B)
    {e:xac M} (he:xaq B L T H τ C e) (s:Fin M) :
    xaT e s ≠ 0:=by
  have hc:1 < xae e:=by
    have h:=(xdg he).1
    have hb:(2:ℝ) ≤ B:=by exact_mod_cast hB
    have hx:=Real.add_one_le_exp (B:ℝ)
    have:(1:ℝ) < xae e:=by linarith
    exact_mod_cast this
  exact xpM he.2.2.2.2.2.2.1 hc _
theorem xkA {B L T H M:ℕ} {τ C:ℝ}
    (hB:2 ≤ B) (hT:(T:ℝ) ≤ Real.exp B) (hM:(M:ℝ) ≤ Real.exp B)
    {e:xac M} (he:xaq B L T H τ C e) (s:Fin M)
    (P:ℝ) (hP:0 < P) (Q:Finset ℕ)
    (hQ:Q ⊆ (xaT e s).natAbs.primeFactors)
    (hcut : ∀ p ∈ Q,P ≤ (p:ℝ)) :
    (∑ p ∈ Q,1/(p:ℝ)) ≤ (5*(B:ℝ))/(Real.log 2*P):=
  xhw (xen hB he s) Q hQ hP hcut
    (xeO hB hT hM he s)
theorem xgE {B L T H M:ℕ} {τ C:ℝ}
    {e:xac M} (he:xaq B L T H τ C e) :
    xbt e = (xbN e:ℚ)/(xae e:ℚ):=by
  exact xfP _ _ _ he.2.2.2.1.ne'
theorem xky {B L T H M:ℕ} {τ C:ℝ}
    {e f:xac M}
    (he:xaq B L T H τ C e)
    (hf:xaq B L T H τ C f)
    (hroots:xbt e ≠ xbt f) :
    xcc e f ≠ 0:=by
  intro hzero
  apply hroots
  rw [xgE he,xgE hf]
  have he0:(xae e:ℚ) ≠ 0:=by exact_mod_cast he.2.2.2.1.ne'
  have hf0:(xae f:ℚ) ≠ 0:=by exact_mod_cast hf.2.2.2.1.ne'
  apply (div_eq_div_iff he0 hf0).mpr
  unfold xcc at hzero
  have hz:=sub_eq_zero.mp hzero
  exact_mod_cast hz
theorem xkz {B L T H M:ℕ} {τ C:ℝ}
    (hB:2 ≤ B) (hT:(T:ℝ) ≤ Real.exp B) (hM:(M:ℝ) ≤ Real.exp B)
    {e f:xac M}
    (he:xaq B L T H τ C e)
    (hf:xaq B L T H τ C f) :
    ((xcc e f).natAbs:ℝ) ≤ Real.exp (8*B):=by
  have hne:=xgC hB hT hM he
  have hnf:=xgC hB hT hM hf
  have hce:=(xdg he).2
  have hcf:=(xdg hf).2
  have hn:(xcc e f).natAbs ≤
      (xbN e).natAbs*xae f+
        (xbN f).natAbs*xae e:=by
    simpa only [xcc,sub_eq_add_neg,Int.natAbs_neg,Int.natAbs_mul,
      Int.natAbs_natCast] using Int.natAbs_add_le
      (xbN e*xae f)
      (-(xbN f*xae e))
  have hB' : (2:ℝ) ≤ B:=by exact_mod_cast hB
  have hexp2:(2:ℝ) ≤ Real.exp B:=by
    have h:=Real.add_one_le_exp (B:ℝ)
    linarith
  calc
    ((xcc e f).natAbs:ℝ) ≤
        ((xbN e).natAbs:ℝ)*xae f+
        ((xbN f).natAbs:ℝ)*xae e:=by exact_mod_cast hn
    _ ≤ Real.exp (5*B)*Real.exp (2*B)+Real.exp (5*B)*Real.exp (2*B):=
      add_le_add (mul_le_mul hne hcf (Nat.cast_nonneg _) (Real.exp_pos _).le)
        (mul_le_mul hnf hce (Nat.cast_nonneg _) (Real.exp_pos _).le)
    _ = 2*Real.exp (7*B):=by
      have hh:(5:ℝ)*B+2*B = 7*B:=by ring
      rw [← Real.exp_add,hh]
      ring
    _ ≤ Real.exp B*Real.exp (7*B):=mul_le_mul_of_nonneg_right hexp2 (Real.exp_pos _).le
    _ = _:=by rw [← Real.exp_add]; congr 1; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def rootHitSet {ι:Type*} [DecidableEq ι]
    (I:Finset ι) {p:ℕ} (root:ι → ZMod p) (r:ZMod p):Finset ι:=
  I.filter (fun i => root i = r)
theorem xoY {ι:Type*} [DecidableEq ι]
    (I:Finset ι) {p:ℕ} (root:ι → ZMod p) (hinj:Set.InjOn root I)
    {i:ι} (hi:i ∈ I):rootHitSet I root (root i) = {i}:=by
  classical
  ext j
  simp only [rootHitSet,mem_filter,mem_singleton]
  constructor
  · rintro ⟨hj,he⟩
    exact hinj hj hi he
  · rintro rfl
    exact ⟨hi,rfl⟩
theorem xhZ {ι:Type*} [DecidableEq ι]
    (I:Finset ι) {p:ℕ} (root:ι → ZMod p) (hinj:Set.InjOn root I)
    (F:Finset ι → ℝ) (r:ZMod p) :
    F (rootHitSet I root r) = F ∅+
      ∑ i ∈ I,if root i = r then F {i}-F ∅ else 0:=by
  classical
  by_cases h : ∃ i ∈ I,root i = r
  · obtain ⟨i,hi,rfl⟩:=h
    rw [xoY I root hinj hi]
    have he (j:ι) (hj:j ∈ I) :
        (if root j = root i then F {j}-F ∅ else 0) =
          if j = i then F {j}-F ∅ else 0:=by
      have hh:root j = root i ↔ j = i:=⟨hinj hj hi,fun h => congrArg root h⟩
      simp only [hh]
    rw [sum_congr rfl he]
    simp [hi]
  · have hh (i:ι) (hi:i ∈ I):root i ≠ r:=fun he => h ⟨i,hi,he⟩
    have hzero:rootHitSet I root r = ∅:=by
      apply filter_eq_empty_iff.mpr
      exact hh
    rw [hzero]
    have hs:(∑ i ∈ I,if root i = r then F {i}-F ∅ else 0) = 0:=
      sum_eq_zero (fun i hi => if_neg (hh i hi))
    rw [hs,add_zero]
theorem xgL {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (q:ι → ℝ) (F:Finset ι → ℝ) :
    (∑ S ∈ I.powerset,xaE I q S*F S) =
      (1-∑ i ∈ I,q i)*F ∅+∑ i ∈ I,q i*F {i}:=by
  classical
  unfold xaE
  simp only [add_mul,sum_add_distrib,sum_mul,ite_mul,zero_mul]
  congr 1
  · simp
  · rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    simp [mem_powerset,singleton_subset_iff,hi]
theorem xpc {ι:Type*} [DecidableEq ι]
    (I:Finset ι) {p:ℕ} [NeZero p] (root:ι → ZMod p)
    (hinj:Set.InjOn root I) (F:Finset ι → ℝ) :
    (∑ r:ZMod p,F (rootHitSet I root r))/(p:ℝ) =
      ∑ S ∈ I.powerset,xaE I (fun _ => 1/(p:ℝ)) S*F S:=by
  classical
  simp_rw [xhZ I root hinj F]
  rw [sum_add_distrib,sum_comm,xgL]
  have he (i:ι):(∑ r:ZMod p,if root i = r then F {i}-F ∅ else 0) =
      F {i}-F ∅:=by simp [eq_comm]
  simp_rw [he]
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_sub_distrib,
    ← mul_sum]
  have hp:(p:ℝ) ≠ 0:=by exact_mod_cast (NeZero.ne p)
  field_simp
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbU {ι:Type*} [DecidableEq ι]
    (I:Finset ι) {p:ℕ} (root:ι → ZMod p) (r:ZMod p):I.powerset:=
  ⟨rootHitSet I root r,mem_powerset.mpr (filter_subset _ _)⟩
theorem xpb {ι:Type*} [DecidableEq ι]
    (I:Finset ι) {p:ℕ} [NeZero p] (root:ι → ZMod p)
    (hinj:Set.InjOn root I) :
    xaU (fun (_:ZMod p) => 1/(p:ℝ)) (xbU I root) =
      fun S => xaE I (fun _ => 1/(p:ℝ)) S.val:=by
  classical
  funext S
  have h:=xpc I root hinj
    (fun R => if R = S.val then (1:ℝ) else 0)
  have hr:(∑ R ∈ I.powerset,xaE I (fun _ => 1/(p:ℝ)) R *
      (if R = S.val then (1:ℝ) else 0)) =
      xaE I (fun _ => 1/(p:ℝ)) S.val:=by
    simp only [mul_ite,mul_one,mul_zero]
    exact sum_ite_eq' I.powerset S.val _ |>.trans (if_pos S.property)
  rw [hr] at h
  simpa only [xaU,xbU,Subtype.ext_iff,sum_div,
    ite_div,zero_div] using h
noncomputable def xaJ (M p:ℕ) (i:Fin M):ZMod p:=
  -((i.val+1:ℕ):ZMod p)
theorem xgr (M p:ℕ) (hp:M < p) :
    Function.Injective (xaJ M p):=by
  intro i k hik
  have hcast:((i.val+1:ℕ):ZMod p) = ((k.val+1:ℕ):ZMod p):=
    neg_injective hik
  have hv:=congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at hv
  apply Fin.ext
  omega
noncomputable def xas (M p:ℕ) (r:ZMod p):(univ:Finset (Fin M)).powerset:=
  xbU univ (xaJ M p) r
theorem xgp (M p n:ℕ) (i:Fin M) :
    i ∈ (xas M p (n:ZMod p)).val ↔ p ∣ n+(i.val+1):=by
  change (i ∈ rootHitSet univ (xaJ M p) (n:ZMod p)) ↔ _
  unfold rootHitSet
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,xaJ]
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add,Nat.cast_one]
  constructor
  · intro h
    rw [← h]
    ring
  · intro h
    exact (eq_neg_of_add_eq_zero_left h).symm
theorem xfm (M p:ℕ) [NeZero p] (hp:M < p) :
    xaU (fun (_:ZMod p) => 1/(p:ℝ)) (xas M p) =
      fun S => xaE univ (fun _:Fin M => 1/(p:ℝ)) S.val:=
  xpb univ (xaJ M p)
    (fun _ _ _ _ h => xgr M p hp h)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
noncomputable def xbu {M:ℕ} (p:ℕ) [Fact p.Prime]
    (e:xac M):ZMod p:=
  (xbN e:ZMod p)/(xae e:ZMod p)
theorem xkx {M p:ℕ} [Fact p.Prime]
    (e f:xac M)
    (he : ¬ p ∣ xae e) (hf : ¬ p ∣ xae f)
    (hroot:xbu p e = xbu p f) :
    p ∣ (xcc e f).natAbs:=by
  have he0:(xae e:ZMod p) ≠ 0:=
    fun h => he ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hf0:(xae f:ZMod p) ≠ 0:=
    fun h => hf ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hh:=(div_eq_div_iff he0 hf0).mp hroot
  apply Int.natCast_dvd.mp
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  simpa only [xcc,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    sub_eq_zero] using hh
theorem xgB {M p:ℕ} [Fact p.Prime]
    (e:xac M) (s:Fin M) (he : ¬ p ∣ xae e)
    (hroot:xbu p e = xaJ M p s) :
    p ∣ (xaT e s).natAbs:=by
  have he0:(xae e:ZMod p) ≠ 0:=
    fun h => he ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hh:=(div_eq_iff he0).mp hroot
  have hv:xaT e s =
      xbN e+(s.val+1)*xae e:=by
    unfold xaT xbN
    ring
  apply Int.natCast_dvd.mp
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  rw [hv,Int.cast_add,Int.cast_mul]
  rw [hh]
  simp only [xaJ,Int.cast_add,Int.cast_one,Int.cast_natCast,
    Nat.cast_add,Nat.cast_one,neg_mul]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xiK {a b c m n p:ℕ} [Fact p.Prime]
    (he:a*b*m+b = c*n) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b)
    (hc : ¬ p ∣ c) :
    p ∣ m ↔ (n:ZMod p) = (b:ZMod p)/(c:ZMod p):=by
  have ha0:(a:ZMod p) ≠ 0:=fun h => ha ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hb0:(b:ZMod p) ≠ 0:=fun h => hb ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hc0:(c:ZMod p) ≠ 0:=fun h => hc ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hz:(a:ZMod p)*b*m+b = (c:ZMod p)*n:=by
    simpa only [Nat.cast_add,Nat.cast_mul] using congrArg (fun t:ℕ => (t:ZMod p)) he
  rw [← ZMod.natCast_eq_zero_iff,eq_div_iff hc0]
  constructor
  · intro hm
    simpa only [hm,mul_zero,zero_add,mul_comm] using hz.symm
  · intro hn
    have hm:(a:ZMod p)*b*m = 0:=by linear_combination hz+hn
    exact (mul_eq_zero.mp hm).resolve_left (mul_ne_zero ha0 hb0)
theorem xiJ {a b c m n p:ℕ} [Fact p.Prime]
    (he:a*b*m+b = c*n) (hb : ¬ p ∣ b) (hc:p ∣ c) : ¬ p ∣ m:=by
  intro hm
  have hleft:p ∣ a*b*m+b:=by
    rw [he]
    exact dvd_mul_of_dvd_left hc n
  have habm:p ∣ a*b*m:=dvd_mul_of_dvd_right hm (a*b)
  exact hb ((Nat.dvd_add_iff_right habm).mpr hleft)
theorem xhO {p d m:ℕ} (hp:p.Prime)
    (hd:p ∣ d) (hdd : ¬ p^2 ∣ d):p^2 ∣ d*m ↔ p ∣ m:=by
  obtain ⟨k,rfl⟩:=hd
  have hk : ¬ p ∣ k:=by
    intro h
    apply hdd
    simpa only [pow_two] using Nat.mul_dvd_mul_left p h
  rw [pow_two,mul_assoc,Nat.mul_dvd_mul_iff_left hp.pos]
  exact ⟨fun h => (hp.dvd_mul.mp h).resolve_left hk,fun h => dvd_mul_of_dvd_right h k⟩
theorem xkC {M p u m:ℕ} [Fact p.Prime]
    (e:xac M)
    (he:xan e*xah e*m+xah e =
      xae e*(u+(e.1.1.val+1)))
    (ha : ¬ p ∣ xan e) (hb : ¬ p ∣ xah e)
    (hc : ¬ p ∣ xae e) :
    p ∣ m ↔ (u:ZMod p) = xbu p e:=by
  rw [xiK he ha hb hc]
  have hc0:(xae e:ZMod p) ≠ 0:=
    fun h => hc ((ZMod.natCast_eq_zero_iff _ _).mp h)
  unfold xbu xbN
  simp only [Nat.cast_add,Nat.cast_one,Int.cast_sub,Int.cast_natCast,Int.cast_mul,
    Int.cast_add,Int.cast_one]
  rw [eq_div_iff hc0,eq_div_iff hc0]
  constructor <;> intro h <;> linear_combination h
end JointDickman
end OAI

namespace OAI
open scoped BigOperators ComplexConjugate
namespace JointDickman
def cutSign (b:Bool):ℝ:=if b then 1 else -1
theorem xff (b:Bool) : |cutSign b| = 1:=by
  cases b <;> norm_num [cutSign]
noncomputable def xbn {ι:Type*} [Fintype ι]
    (K:ι → ι → ℝ) (f g:ι → ℝ):ℝ:=
  ∑ i,∑ j,K i j*f i*g j
end JointDickman
end OAI

namespace OAI
open Finset
open scoped BigOperators
namespace JointDickman
section Extension
variable {ι A:Type*} [Fintype ι] [DecidableEq A]
end Extension
section FiniteProbability
variable {Ω:Type*} [Fintype Ω]
noncomputable def xad (w:Ω → ℝ) (f:Ω → ℝ):ℝ:=
  ∑ x,w x*f x
noncomputable def xaj (w:Ω → ℝ) (E:Ω → Prop):ℝ:=
  by classical exact ∑ x,if E x then w x else 0
theorem xhb (w:Ω → ℝ) (hw : ∀ x,0 ≤ w x)
    {E F:Ω → Prop} (hEF : ∀ x,E x → F x) :
    xaj w E ≤ xaj w F:=by
  classical
  apply sum_le_sum
  intro x _
  by_cases hE:E x
  · simp [hE,hEF x hE]
  · by_cases hF:F x <;> simp [hE,hF,hw x]
theorem xdB {J:Type*} [Fintype J]
    (w:Ω → ℝ) (hw : ∀ x,0 ≤ w x) (E:J → Ω → Prop) :
    xaj w (fun x => ∃ j,E j x) ≤ ∑ j,xaj w (E j):=by
  classical
  unfold xaj
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  by_cases h : ∃ j,E j x
  · obtain ⟨j,hj⟩:=h
    simp only [show (∃ j,E j x) from ⟨j,hj⟩,ite_true]
    have ht:(if E j x then w x else 0) ≤ ∑ k,if E k x then w x else 0:=
      single_le_sum (f:=fun k => if E k x then w x else 0)
        (fun k _ => by by_cases hk:E k x <;> simp [hk,hw x]) (mem_univ j)
    simpa [hj] using ht
  · simp only [h,ite_false]
    exact sum_nonneg (fun j _ => by by_cases hj:E j x <;> simp [hj,hw x])
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
end FiniteProbability
namespace PublishedInputs
noncomputable def xal {ι A:Type*} [Fintype ι]
    (p:ι → A → ℝ) (x:ι → A):ℝ:=∏ i,p i (x i)
end PublishedInputs
section TailBound
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
end TailBound
section SparseKernel
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {A:Type*} [DecidableEq A]
end SparseKernel
end JointDickman
end OAI

namespace OAI
open Finset
open scoped BigOperators
open JointDickman.PublishedInputs
namespace JointDickman
section Expectation
variable {Ω:Type*} [Fintype Ω]
theorem xdO (w f g:Ω → ℝ) :
    xad w (fun x => f x+g x) = xad w f+xad w g:=by
  simp [xad,mul_add,sum_add_distrib]
theorem xfv (w f g:Ω → ℝ) :
    xad w (fun x => f x - g x) = xad w f - xad w g:=by
  simp [xad,mul_sub,sum_sub_distrib]
theorem xcP (w f:Ω → ℝ) (c:ℝ) :
    xad w (fun x => c*f x) = c*xad w f:=by
  simp only [xad,mul_sum]
  apply sum_congr rfl
  intro x _
  ring
theorem xgY (w f:Ω → ℝ) (c:ℝ) :
    xad w (fun x => f x*c) = xad w f*c:=by
  simp only [xad,sum_mul,mul_assoc]
theorem xbT (w:Ω → ℝ) (hw:(∑ x,w x) = 1) (c:ℝ) :
    xad w (fun _ => c) = c:=by
  rw [xad,← sum_mul,hw,one_mul]
theorem xgZ {J:Type*} [Fintype J] (w:Ω → ℝ) (f:J → Ω → ℝ) :
    xad w (fun x => ∑ j,f j x) = ∑ j,xad w (f j):=by
  simp only [xad,mul_sum]
  exact sum_comm
theorem xbJ (w:Ω → ℝ) (hw : ∀ x,0 ≤ w x)
    {f g:Ω → ℝ} (hfg : ∀ x,f x ≤ g x):xad w f ≤ xad w g:=by
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfg x) (hw x)
theorem xlV (w f:Ω → ℝ) (hwone:(∑ x,w x) = 1) :
    xad w (fun x => (f x - xad w f)^2) =
      xad w (fun x => f x^2) - (xad w f)^2:=by
  simp_rw [sub_sq,xdO,xfv]
  rw [xbT w hwone,xgY,
    xcP]
  ring
end Expectation
section IndependentSites
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
omit [DecidableEq ι] [Fintype A] in
theorem xbW (p:ι → A → ℝ) (hp : ∀ i a,0 ≤ p i a) (x:ι → A) :
    0 ≤ xal p x:=prod_nonneg fun i _ => hp i (x i)
theorem xfT (p f:ι → A → ℝ) :
    xad (xal p) (fun x => ∏ i,f i (x i)) =
      ∏ i,xad (p i) (f i):=by
  simp only [xad,xal,← prod_mul_distrib]
  simpa using (prod_univ_sum (fun _:ι => (univ:Finset A))
    (fun i a => p i a*f i a)).symm
theorem xfb (p:ι → A → ℝ) (hpone : ∀ i,∑ a,p i a = 1) :
    (∑ x,xal p x) = 1:=by
  have h:=xfT p (fun _ _ => 1)
  simpa [xad,hpone] using h
theorem xfc (p:ι → A → ℝ)
    (hpone : ∀ i,∑ a,p i a = 1) (i:ι) (f:A → ℝ) :
    xad (xal p) (fun x => f (x i)) = xad (p i) f:=by
  classical
  let g:ι → A → ℝ:=fun j a => if j = i then f a else 1
  have hl (x:ι → A):(∏ j,g j (x j)) = f (x i):=by simp [g]
  have hr:(∏ j,xad (p j) (g j)) = xad (p i) f:=by
    rw [prod_eq_single i]
    · simp [g]
    · intro j _ hji
      simp [g,hji,xad,hpone]
    · simp
  simpa only [hl,hr] using xfT p g
end IndependentSites
section ConditionalSite
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
def insertSite (k:ι) (a:A) (x : {i:ι // i ≠ k} → A) (i:ι):A:=
  if h:i = k then a else x ⟨i,h⟩
omit [Fintype ι] [Fintype A] in
@[simp] theorem insertSite_self (k:ι) (a:A) (x : {i:ι // i ≠ k} → A) :
    insertSite k a x k = a:=by simp [insertSite]
omit [Fintype ι] [Fintype A] in
@[simp] theorem insertSite_other (k:ι) (a:A) (x : {i:ι // i ≠ k} → A)
    (i : {i:ι // i ≠ k}):insertSite k a x i = x i:=by simp [insertSite,i.property]
omit [Fintype ι] [Fintype A] in
theorem xnc (k:ι) (x:ι → A) :
    insertSite k (x k) (fun i => x i) = x:=by
  funext i
  by_cases hi:i = k <;> simp [insertSite,hi]
omit [Fintype A] in
theorem xpw (p:ι → A → ℝ) (k:ι) (a:A)
    (x : {i:ι // i ≠ k} → A) :
    xal p (insertSite k a x) =
      p k a*xal (fun i : {i:ι // i ≠ k} => p i) x:=by
  unfold xal
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ k]
  simp
theorem xpy (p:ι → A → ℝ) (k:ι) (F:(ι → A) → ℝ) :
    xad (xal p) F =
      xad (p k) (fun a =>
        xad (xal (fun i : {i:ι // i ≠ k} => p i))
          (fun x => F (insertSite k a x))):=by
  classical
  unfold xad
  calc
    _ = ∑ z:A × ({i:ι // i ≠ k} → A),
        xal p (insertSite k z.1 z.2)*F (insertSite k z.1 z.2):=by
      refine Fintype.sum_equiv (Equiv.funSplitAt k A) _ _ ?_
      intro x
      change xal p x*F x =
        xal p (insertSite k (x k) (fun i => x i)) *
          F (insertSite k (x k) (fun i => x i))
      rw [xnc]
    _ = _:=by
      rw [Fintype.sum_prod_type]
      simp only [xpw,mul_sum,mul_assoc]
theorem xpz (p:ι → A → ℝ)
    (hpone : ∀ i,∑ a,p i a = 1) {k j:ι} (hkj:k ≠ j) (F:A → A → ℝ) :
    xad (xal p) (fun x => F (x k) (x j)) =
      xad (p k) (fun a => xad (p j) (F a)):=by
  rw [xpy p k]
  congr 1
  funext a
  have hj:j ≠ k:=hkj.symm
  have hh:=xfc
    (fun i : {i:ι // i ≠ k} => p i) (fun i => hpone i) ⟨j,hj⟩ (F a)
  simpa [insertSite,hj] using hh
end ConditionalSite
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset PublishedInputs
open Classical in
theorem xdm {Ω ι:Type*} [Fintype Ω] [DecidableEq ι]
    (w:Ω → ℝ) (hw : ∀ x,0 ≤ w x) (I:Finset ι) (E:ι → Ω → Prop) :
    xaj w (fun x => ∃ i ∈ I,E i x) ≤ ∑ i ∈ I,xaj w (E i):=by
  have he:(fun x => ∃ i ∈ I,E i x) = (fun x => ∃ i:I,E i.val x):=by
    funext x
    apply propext
    constructor
    · rintro ⟨i,hi,hE⟩
      exact ⟨⟨i,hi⟩,hE⟩
    · rintro ⟨i,hE⟩
      exact ⟨i.val,i.property,hE⟩
  rw [he]
  exact (xdB w hw (fun i:I => E i.val)).trans_eq
    (sum_coe_sort I (fun i => xaj w (E i)))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset PublishedInputs
theorem xme {A:Type*} [Fintype A] (w v:A → ℝ)
    (hw : ∀ a,0 ≤ w a) (hv : ∀ a,0 ≤ v a)
    (hwone : ∑ a,w a = 1) (hvone : ∑ a,v a = 1) :
    (∑ a,|w a-v a|) ≤ 2:=by
  calc
    _ ≤ ∑ a,(w a+v a):=sum_le_sum (fun a _ => abs_sub_le_iff.mpr ⟨by linarith [hv a],by linarith [hw a]⟩)
    _ = 2:=by rw [sum_add_distrib,hwone,hvone]; norm_num
theorem xml {Ω A:Type*} [Fintype Ω]
    (w:Ω → ℝ) (hw : ∀ x,0 ≤ w x) (f:Ω → A) (a:A) :
    0 ≤ xaU w f a:=by
  classical
  unfold xaU
  exact sum_nonneg (fun x _ => by split_ifs <;> first | exact hw x | rfl)
theorem xhf {Ω A:Type*} [Fintype Ω] [Fintype A]
    (w:Ω → ℝ) (f:Ω → A):(∑ a,xaU w f a) = ∑ x,w x:=by
  classical
  unfold xaU
  rw [sum_comm]
  simp
theorem xmn {Ω A:Type*} [Fintype Ω] [Fintype A]
    (w:Ω → ℝ) (f:Ω → A) (F:A → ℝ) :
    (∑ a,xaU w f a*F a) = ∑ x,w x*F (f x):=by
  classical
  unfold xaU
  simp_rw [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp
open Classical in
theorem xmf {A:Type*} [Fintype A] [DecidableEq A]
    (w:A → ℝ) (hw : ∀ a,0 ≤ w a) (hwone : ∑ a,w a = 1) (a₀:A) :
    (∑ a,|w a-(if a = a₀ then 1 else 0)|) =
      2*xaj w (fun a => a ≠ a₀):=by
  have hw0:w a₀ ≤ 1:=by
    rw [← hwone]
    exact single_le_sum (fun a _ => hw a) (mem_univ _)
  have hs:(∑ a ∈ univ.erase a₀,w a)+w a₀ = 1:=by
    rw [sum_erase_add _ _ (mem_univ _),hwone]
  rw [← sum_erase_add _ _ (mem_univ a₀)]
  have he:(∑ a ∈ univ.erase a₀,|w a-(if a = a₀ then 1 else 0)|) =
      ∑ a ∈ univ.erase a₀,w a:=by
    apply sum_congr rfl
    intro a ha
    rw [if_neg (ne_of_mem_erase ha),sub_zero,abs_of_nonneg (hw a)]
  have hp:xaj w (fun a => a ≠ a₀) = ∑ a ∈ univ.erase a₀,w a:=by
    unfold xaj
    dsimp only
    have heq:univ.erase a₀ = univ.filter (fun a => a ≠ a₀):=by ext a; simp [and_comm]
    rw [heq,sum_filter]
    apply sum_congr rfl
    intro a _
    by_cases ha:a = a₀ <;> simp [ha]
  rw [he,if_pos rfl,abs_of_nonpos (sub_nonpos.mpr hw0),hp]
  linarith only [hs]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xby {Ω α:Type*} [Fintype Ω]
    (f:Ω → α) (y:α):Finset Ω:=univ.filter (fun x => f x = y)
noncomputable def xcS {Ω α:Type*} [Fintype Ω]
    (f:Ω → α) (y:α):ℝ:=(xby f y).card/(Fintype.card Ω:ℝ)
noncomputable def xds {Ω α:Type*} [Fintype Ω]
    (f:Ω → α) (y:α) (x:Ω):ℝ:=
  if f x = y then 1/((xby f y).card:ℝ) else 0
theorem xpV {Ω α:Type*} [Fintype Ω]
    (f:Ω → α) (y:α) (x:Ω) :
    xcS f y*xds f y x =
      if f x = y then 1/(Fintype.card Ω:ℝ) else 0:=by
  by_cases h:f x = y
  · have hc:(xby f y).card ≠ 0:=by
      apply card_ne_zero.mpr
      exact ⟨x,by simp [xby,h]⟩
    simp only [xcS,xds,h,ite_true]
    have hc' : ((xby f y).card:ℝ) ≠ 0:=by exact_mod_cast hc
    field_simp
  · simp [xds,h]
theorem xmj {ι:Type*} [Fintype ι] [DecidableEq ι]
    {Ω α:ι → Type*} [∀ i,Fintype (Ω i)] [∀ i,Fintype (α i)]
    (f : ∀ i,Ω i → α i) (w : ∀ i,Ω i → ℝ)
    (a : ∀ i,α i → ℝ) (k : ∀ i,α i → Ω i → ℝ)
    (hk : ∀ i y x,a i y*k i y x = if f i x = y then w i x else 0)
    (F:(∀ i,α i) → (∀ i,Ω i) → ℝ) :
    (∑ x,xak w x*F (fun i => f i (x i)) x) =
      ∑ y,xak a y *
        ∑ x,xak (fun i => k i (y i)) x*F y x:=by
  have hprod (x : ∀ i,Ω i) (y : ∀ i,α i) :
      xak a y*xak (fun i => k i (y i)) x =
        if (fun i => f i (x i)) = y then xak w x else 0:=by
    simp only [xak,← prod_mul_distrib,hk]
    by_cases he:(fun i => f i (x i)) = y
    · have he' (i:ι):f i (x i) = y i:=congrFun he i
      simp [he']
    · rw [if_neg he]
      obtain ⟨i,hi⟩ : ∃ i,f i (x i) ≠ y i:=by
        by_contra h
        push Not at h
        exact he (funext h)
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  symm
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [hprod,ite_mul,zero_mul]
  simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xim {Ω α:Type*} [Fintype Ω] [Fintype α]
    (f:Ω → α) (y:α) :
    xcS f y = xaU (fun _:Ω => 1/(Fintype.card Ω:ℝ)) f y:=by
  unfold xcS xaU xby
  simp only [← sum_filter,sum_const,nsmul_eq_mul]
  ring
theorem xpU {Ω α:Type*} [Fintype Ω]
    (f:Ω → α) (y:α) (hy:0 < (xby f y).card) :
    (∑ x,xds f y x) = 1:=by
  unfold xds
  rw [← sum_filter]
  change (∑ _x ∈ xby f y,1/((xby f y).card:ℝ)) = 1
  simp only [sum_const,nsmul_eq_mul]
  have h:((xby f y).card:ℝ) ≠ 0:=by exact_mod_cast hy.ne'
  field_simp
noncomputable def xbs {Ω α:Type*} [Fintype Ω] [Inhabited Ω]
    (f:Ω → α) (y:α) (x:Ω):ℝ:=
  if (xby f y).card = 0 then (if x = default then 1 else 0)
  else xds f y x
theorem xpK {Ω α:Type*} [Fintype Ω] [Inhabited Ω]
    (f:Ω → α) (y:α) (x:Ω):0 ≤ xbs f y x:=by
  unfold xbs xds
  split_ifs <;> positivity
theorem xij {Ω α:Type*} [Fintype Ω] [Inhabited Ω]
    (f:Ω → α) (y:α):(∑ x,xbs f y x) = 1:=by
  by_cases h:(xby f y).card = 0
  · simp [xbs,h]
  · simp only [xbs,h,ite_false]
    exact xpU f y (Nat.pos_of_ne_zero h)
theorem xpL {Ω α:Type*} [Fintype Ω] [Inhabited Ω]
    (f:Ω → α) (y:α) (x:Ω) :
    xcS f y*xbs f y x =
      if f x = y then 1/(Fintype.card Ω:ℝ) else 0:=by
  by_cases h:(xby f y).card = 0
  · have hn:f x ≠ y:=by
      intro hx
      have hm:x ∈ xby f y:=by simp [xby,hx]
      have hc:=card_pos.mpr ⟨x,hm⟩
      omega
    simp [xcS,xbs,h,hn]
  · simp only [xbs,h,ite_false]
    exact xpV f y x
theorem xik {ι:Type*} [Fintype ι] [DecidableEq ι]
    {Ω α:ι → Type*} [∀ i,Fintype (Ω i)] [∀ i,Fintype (α i)] [∀ i,Inhabited (Ω i)]
    (f : ∀ i,Ω i → α i) (F:(∀ i,α i) → (∀ i,Ω i) → ℝ) :
    (∑ x,xak (fun i (_:Ω i) => 1/(Fintype.card (Ω i):ℝ)) x *
      F (fun i => f i (x i)) x) =
    ∑ y,xak (fun i => xcS (f i)) y *
      ∑ x,xak (fun i => xbs (f i) (y i)) x*F y x:=
  xmj f _ _ _ (fun i y x => xpL (f i) y x) F
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xeA {α:Type*} [DecidableEq α] (S T:Finset α)
    (f:α → ℝ) (hf : ∀ x,0 ≤ f x) :
    (∑ x ∈ S ∪ T,f x) ≤ (∑ x ∈ S,f x)+(∑ x ∈ T,f x):=by
  have h:=sum_union_inter (s₁:=S) (s₂:=T) (f:=f)
  have hi:0 ≤ ∑ x ∈ S ∩ T,f x:=sum_nonneg (fun x _ => hf x)
  linarith only [h,hi]
theorem xfU {α ι:Type*} [DecidableEq α] [DecidableEq ι]
    (I:Finset ι) (S:ι → Finset α) (f:α → ℝ) (hf : ∀ x,0 ≤ f x) :
    (∑ x ∈ I.biUnion S,f x) ≤ ∑ i ∈ I,∑ x ∈ S i,f x:=by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (xeA _ _ f hf).trans (add_le_add le_rfl ih)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbf (B:ℕ) (z:ℤ):Finset ℕ:=
  (xaa B).filter (fun p => p ∣ z.natAbs)
theorem xdL {B:ℕ} {z:ℤ} (hz:z ≠ 0) {K:ℝ}
    (hsize:(z.natAbs:ℝ) ≤ Real.exp K) (hP:0 < xab B) :
    (∑ p ∈ xbf B z,1/(p:ℝ)) ≤ K/(Real.log 2*xab B):=by
  apply xhw hz _ _ (by exact_mod_cast hP) _ hsize
  · intro p hp
    obtain ⟨hp,hdiv⟩:=mem_filter.mp hp
    exact (xao B p hp).mem_primeFactors hdiv (Int.natAbs_ne_zero.mpr hz)
  · intro p hp
    exact (mem_filter.mp (mem_filter.mp hp).1).2.le
open Classical in
noncomputable def xbH {M:ℕ} (B:ℕ)
    (I:Finset (xac M)):Finset ℕ:=
  I.biUnion (fun e => xbf B (xae e:ℤ) ∪
    (univ.biUnion (fun s:Fin M => xbf B (xaT e s))) ∪
    (I.biUnion (fun f => if e = f then ∅ else xbf B (xcc e f))))
open Classical in
theorem xkg {B L T H M:ℕ} {τ C:ℝ}
    (hB:2 ≤ B) (hT:(T:ℝ) ≤ Real.exp B) (hM:(M:ℝ) ≤ Real.exp B)
    (hP:0 < xab B) (I:Finset (xac M))
    (ha : ∀ e ∈ I,xaq B L T H τ C e)
    (hr:Set.InjOn xbt (I:Set (xac M))) :
    (∑ p ∈ xbH B I,1/(p:ℝ)) ≤
      (I.card:ℝ)*(2+5*(M:ℝ)+8*I.card)*(B:ℝ)/(Real.log 2*xab B):=by
  let D:=(B:ℝ)/(Real.log 2*xab B)
  have hD:0 ≤ D:=by dsimp [D]; positivity
  have hlocal (e:xac M) (he:e ∈ I) :
      (∑ p ∈ xbf B (xae e:ℤ) ∪
        (univ.biUnion (fun s:Fin M => xbf B (xaT e s))) ∪
        (I.biUnion (fun f => if e = f then ∅ else xbf B (xcc e f))),
        1/(p:ℝ)) ≤ (2+5*(M:ℝ)+8*I.card)*D:=by
    have hc:(∑ p ∈ xbf B (xae e:ℤ),1/(p:ℝ)) ≤ 2*D:=by
      have hh:=xdL (z:=(xae e:ℤ))
        (by exact_mod_cast (ha e he).2.2.2.1.ne')
        (by simpa only [Int.natAbs_natCast] using (xdg (ha e he)).2) hP
      convert! hh using 1; dsimp [D]; ring
    have hs:(∑ p ∈ univ.biUnion (fun s:Fin M => xbf B (xaT e s)),
        1/(p:ℝ)) ≤ (M:ℝ)*(5*D):=by
      apply (xfU _ _ _ (fun _ => by positivity)).trans
      calc
        _ ≤ ∑ _s:Fin M,5*D:=sum_le_sum (fun s _ => by
          have hh:=xdL (xen hB (ha e he) s)
            (xeO hB hT hM (ha e he) s) hP
          convert! hh using 1; dsimp [D]; ring)
        _ = _:=by simp
    have hd:(∑ p ∈ I.biUnion (fun f => if e = f then ∅ else
        xbf B (xcc e f)),1/(p:ℝ)) ≤ (I.card:ℝ)*(8*D):=by
      apply (xfU _ _ _ (fun _ => by positivity)).trans
      calc
        _ ≤ ∑ _f ∈ I,8*D:=sum_le_sum (fun f hf => by
          by_cases hef:e = f
          · simp only [hef,ite_true,sum_empty]; positivity
          · rw [if_neg hef]
            have hroots:xbt e ≠ xbt f:=fun h => hef (hr he hf h)
            have hh:=xdL
              (xky (ha e he) (ha f hf) hroots)
              (xkz hB hT hM (ha e he) (ha f hf)) hP
            convert! hh using 1; dsimp [D]; ring)
        _ = _:=by simp
    calc
      _ ≤ ((∑ p ∈ xbf B (xae e:ℤ),1/(p:ℝ))+
          ∑ p ∈ univ.biUnion (fun s:Fin M => xbf B (xaT e s)),1/(p:ℝ))+
          ∑ p ∈ I.biUnion (fun f => if e = f then ∅ else
            xbf B (xcc e f)),1/(p:ℝ):=
        (xeA _ _ (fun p:ℕ => 1/(p:ℝ)) (fun _ => by positivity)).trans
          (add_le_add (xeA _ _ (fun p:ℕ => 1/(p:ℝ))
            (fun _ => by positivity)) le_rfl)
      _ ≤ 2*D+(M:ℝ)*(5*D)+(I.card:ℝ)*(8*D):=add_le_add (add_le_add hc hs) hd
      _ = _:=by ring
  calc
    _ ≤ ∑ e ∈ I,_:=xfU _ _ _ (fun _ => by positivity)
    _ ≤ ∑ _e ∈ I,(2+5*(M:ℝ)+8*I.card)*D:=sum_le_sum hlocal
    _ = _:=by simp only [sum_const,nsmul_eq_mul]; dsimp [D]; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xpd {ι:Type*} [DecidableEq ι]
    (I:Finset ι) {p:ℕ} (root:ι → ZMod p) (hinj:Set.InjOn root I)
    (U:Finset (ZMod p)) (hU:0 < U.card) (hroot : ∀ i ∈ I,root i ∈ U)
    (F:Finset ι → ℝ) :
    (∑ r ∈ U,F (rootHitSet I root r))/(U.card:ℝ) =
      ∑ S ∈ I.powerset,xaE I (fun _ => 1/(U.card:ℝ)) S*F S:=by
  classical
  simp_rw [xhZ I root hinj F]
  rw [sum_add_distrib,sum_comm,xgL]
  have he (i:ι) (hi:i ∈ I):(∑ r ∈ U,if root i = r then F {i}-F ∅ else 0) =
      F {i}-F ∅:=by simp [eq_comm,hroot i hi]
  rw [sum_congr rfl he]
  simp only [sum_const,nsmul_eq_mul,sum_sub_distrib,← mul_sum]
  have hc:(U.card:ℝ) ≠ 0:=by exact_mod_cast hU.ne'
  field_simp
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xkQ {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (q r:ℝ) (hq:0 ≤ q ∧ q ≤ 1) (hr:0 ≤ r ∧ r ≤ 1) :
    (∑ S ∈ I.powerset,|xaE I (fun _ => q) S -
      xaf I (fun _ => r) S|) ≤
        2*((I.card:ℝ)*q)^2+2*(I.card:ℝ)*|q-r|:=by
  have h1:=xgK I (fun _ => q) (fun _ _ => hq)
  have h2:=xjk I (fun _ => q) (fun _ => r)
    (fun _ _ => hq) (fun _ _ => hr)
  have htri:(∑ S ∈ I.powerset,|xaE I (fun _ => q) S -
      xaf I (fun _ => r) S|) ≤
      (∑ S ∈ I.powerset,|xaE I (fun _ => q) S -
        xaf I (fun _ => q) S|)+
      ∑ S ∈ I.powerset,|xaf I (fun _ => q) S -
        xaf I (fun _ => r) S|:=by
    rw [← sum_add_distrib]
    exact sum_le_sum (fun _ _ => abs_sub_le _ _ _)
  simp only [sum_const,nsmul_eq_mul] at h1 h2
  linarith only [htri,h1,h2]
theorem xfV (p M:ℕ) (hp:M < p) (hhalf:2*M ≤ p) :
    1/((p-M:ℕ):ℝ) ≤ 2/(p:ℝ) ∧
      |1/((p-M:ℕ):ℝ)-1/(p:ℝ)| ≤ 2*(M:ℝ)/(p:ℝ)^2:=by
  have hp0:(0:ℝ) < p:=by exact_mod_cast (Nat.zero_le M).trans_lt hp
  have hd0:(0:ℝ) < (p-M:ℕ):=by exact_mod_cast Nat.sub_pos_of_lt hp
  have hd:((p-M:ℕ):ℝ) = (p:ℝ)-M:=Nat.cast_sub hp.le
  have hmreal:2*(M:ℝ) ≤ (p:ℝ):=by exact_mod_cast hhalf
  have hden:(p:ℝ)/2 ≤ ((p-M:ℕ):ℝ):=by rw [hd]; linarith only [hmreal]
  have hq:1/((p-M:ℕ):ℝ) ≤ 2/(p:ℝ):=by
    calc
      _ ≤ 1/((p:ℝ)/2):=one_div_le_one_div_of_le (by positivity) hden
      _ = _:=by ring
  refine ⟨hq,?_⟩
  have hdiff:0 ≤ 1/((p-M:ℕ):ℝ)-1/(p:ℝ):=by
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le hd0
    rw [hd]
    exact sub_le_self _ (Nat.cast_nonneg M)
  have he:1/((p-M:ℕ):ℝ)-1/(p:ℝ) =
      (1/((p-M:ℕ):ℝ))*((M:ℝ)/p):=by
    field_simp
    rw [hd]
    ring
  rw [abs_of_nonneg hdiff,he]
  calc
    _ ≤ (2/(p:ℝ))*((M:ℝ)/p):=mul_le_mul_of_nonneg_right hq (by positivity)
    _ = _:=by ring
theorem xpX {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (p M:ℕ) (hp:M < p) (hhalf:2*M ≤ p) :
    (∑ S ∈ I.powerset,
      |xaE I (fun _ => 1/((p-M:ℕ):ℝ)) S -
        xaf I (fun _ => 1/(p:ℝ)) S|) ≤
          8*((I.card:ℝ)+(M:ℝ))^2/(p:ℝ)^2:=by
  have hpd:0 < p-M:=Nat.sub_pos_of_lt hp
  have hp0:0 < p:=(Nat.zero_le M).trans_lt hp
  have hq:0 ≤ 1/((p-M:ℕ):ℝ) ∧ 1/((p-M:ℕ):ℝ) ≤ 1:=by
    refine ⟨by positivity,?_⟩
    apply (div_le_one (by exact_mod_cast hpd:(0:ℝ) < (p-M:ℕ))).mpr
    exact_mod_cast hpd
  have hr:0 ≤ 1/(p:ℝ) ∧ 1/(p:ℝ) ≤ 1:=by
    refine ⟨by positivity,?_⟩
    apply (div_le_one (by exact_mod_cast hp0:(0:ℝ) < p)).mpr
    exact_mod_cast hp0
  obtain ⟨h1,h2⟩:=xfV p M hp hhalf
  apply (xkQ I _ _ hq hr).trans
  have hcard:(0:ℝ) ≤ I.card:=Nat.cast_nonneg _
  calc
    _ ≤ 2*((I.card:ℝ)*(2/(p:ℝ)))^2+
        2*(I.card:ℝ)*(2*(M:ℝ)/(p:ℝ)^2):=by gcongr
    _ ≤ 8*((I.card:ℝ)+(M:ℝ))^2/(p:ℝ)^2:=by
      have hnon:0 ≤ (12*(I.card:ℝ)*(M:ℝ)+8*(M:ℝ)^2)/(p:ℝ)^2:=by positivity
      have he:8*((I.card:ℝ)+(M:ℝ))^2/(p:ℝ)^2 =
          2*((I.card:ℝ)*(2/(p:ℝ)))^2+2*(I.card:ℝ)*(2*(M:ℝ)/(p:ℝ)^2)+
            (12*(I.card:ℝ)*(M:ℝ)+8*(M:ℝ)^2)/(p:ℝ)^2:=by ring
      rw [he]
      linarith only [hnon]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem xkh {B M p:ℕ}
    {I:Finset (xac M)} {e:xac M}
    (he:e ∈ I) (hp:p ∈ xaa B) (hd:p ∣ xae e) :
    p ∈ xbH B I:=by
  apply mem_biUnion.mpr
  refine ⟨e,he,mem_union.mpr (Or.inl (mem_union.mpr (Or.inl ?_)))⟩
  exact mem_filter.mpr ⟨hp,by simpa only [Int.natAbs_natCast] using hd⟩
open Classical in
theorem xki {B M p:ℕ}
    {I:Finset (xac M)} {e:xac M}
    (he:e ∈ I) (hp:p ∈ xaa B) (s:Fin M)
    (hd:p ∣ (xaT e s).natAbs):p ∈ xbH B I:=by
  apply mem_biUnion.mpr
  refine ⟨e,he,mem_union.mpr (Or.inl (mem_union.mpr (Or.inr ?_)))⟩
  exact mem_biUnion.mpr ⟨s,mem_univ _,mem_filter.mpr ⟨hp,hd⟩⟩
open Classical in
theorem xkf {B M p:ℕ}
    {I:Finset (xac M)} {e f:xac M}
    (he:e ∈ I) (hf:f ∈ I) (hne:e ≠ f) (hp:p ∈ xaa B)
    (hd:p ∣ (xcc e f).natAbs):p ∈ xbH B I:=by
  apply mem_biUnion.mpr
  refine ⟨e,he,mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨f,hf,?_⟩))⟩
  rw [if_neg hne]
  exact mem_filter.mpr ⟨hp,hd⟩
open Classical in
theorem xkE {B M p:ℕ} [Fact p.Prime]
    (I:Finset (xac M)) (hp:p ∈ xaa B)
    (hgood:p ∉ xbH B I) :
    Set.InjOn (xbu p) (I:Set (xac M)) ∧
      ∀ e ∈ I,∀ s:Fin M,xbu p e ≠ xaJ M p s:=by
  have hc (e:xac M) (he:e ∈ I) : ¬ p ∣ xae e:=
    fun hd => hgood (xkh he hp hd)
  constructor
  · intro e he f hf hroot
    by_contra hne
    exact hgood (xkf he hf hne hp
      (xkx e f (hc e he) (hc f hf) hroot))
  · intro e he s hroot
    exact hgood (xki he hp s
      (xgB e s (hc e he) hroot))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem xeG {α:Type*} [DecidableEq α]
    (P A:Finset α) (q:α → ℝ) (hA:A ⊆ P) :
    (∑ S ∈ P.powerset,if A ⊆ S then xaf P q S else 0) =
      ∏ p ∈ A,q p:=by
  have hm {S:Finset α} (hS:S ⊆ P) (hAS:A ⊆ S) :
      xaf P q S =
        (∏ p ∈ A,q p)*xaf (P \ A) q (S \ A):=by
    have he:(P \ A) \ (S \ A) = P \ S:=by
      ext p
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hp,ha⟩,hs⟩
        exact ⟨hp,fun h => hs ⟨h,ha⟩⟩
      · rintro ⟨hp,hs⟩
        exact ⟨⟨hp,fun h => hs (hAS h)⟩,fun h => hs h.1⟩
    unfold xaf
    rw [he,← prod_sdiff hAS]
    ring
  calc
    _ = ∑ S ∈ P.powerset.filter (fun S => A ⊆ S),xaf P q S:=by
      rw [sum_filter]
    _ = ∑ T ∈ (P \ A).powerset,(∏ p ∈ A,q p)*xaf (P \ A) q T:=by
      apply sum_bij (fun S _ => S \ A)
      · intro S hS
        apply mem_powerset.mpr
        intro p hp
        exact Finset.mem_sdiff.mpr ⟨(mem_powerset.mp (mem_filter.mp hS).1)
          (Finset.mem_sdiff.mp hp).1,(Finset.mem_sdiff.mp hp).2⟩
      · intro S hS T hT he
        have hAS:=(mem_filter.mp hS).2
        have hAT:=(mem_filter.mp hT).2
        have hs:=sdiff_union_of_subset hAS
        have ht:=sdiff_union_of_subset hAT
        rw [he] at hs
        exact hs.symm.trans ht
      · intro T hT
        have ht:=mem_powerset.mp hT
        refine ⟨A ∪ T,mem_filter.mpr ⟨mem_powerset.mpr (union_subset hA (ht.trans sdiff_subset)),
          subset_union_left⟩,?_⟩
        ext p
        have hp:p ∈ T → p ∉ A:=fun h => (Finset.mem_sdiff.mp (ht h)).2
        simp only [Finset.mem_sdiff,mem_union]
        tauto
      · intro S hS
        exact hm (mem_powerset.mp (mem_filter.mp hS).1) (mem_filter.mp hS).2
    _ = _:=by rw [← mul_sum,xcM,mul_one]
theorem xmY (P A:Finset ℕ) (hA:A ⊆ P) :
    (∑ S ∈ P.powerset,if A ⊆ S then
      xaf P (fun p => 1/(p:ℝ)) S else 0) =
        1/(∏ p ∈ A,p:ℕ):=by
  rw [xeG P A _ hA]
  simp only [one_div,prod_inv_distrib,Nat.cast_prod]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
def xbz (n:ℕ) (S:Finset ℕ):Prop:=
  ∃ A ⊆ S,(∏ p ∈ A,p) = n
open Classical in
theorem xmX (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (n:ℕ) :
    (∑ S ∈ P.powerset,if xbz n S then
      xaf P (fun p => 1/(p:ℝ)) S else 0) ≤ 1/(n:ℝ):=by
  by_cases hav : ∃ A ⊆ P,(∏ p ∈ A,p) = n
  · obtain ⟨A,hAP,hAn⟩:=hav
    have he (S:Finset ℕ) (hS:S ⊆ P):xbz n S ↔ A ⊆ S:=by
      constructor
      · rintro ⟨R,hRS,hRn⟩
        have hr:R = A:=xdW hP (hRS.trans hS) hAP (hRn.trans hAn.symm)
        simpa only [hr] using hRS
      · intro hAS
        exact ⟨A,hAS,hAn⟩
    calc
      _ = ∑ S ∈ P.powerset,if A ⊆ S then
          xaf P (fun p => 1/(p:ℝ)) S else 0:=by
        apply sum_congr rfl
        intro S hS
        simp only [he S (mem_powerset.mp hS)]
      _ = 1/(n:ℝ):=by rw [xmY P A hAP,hAn]
      _ ≤ _:=le_rfl
  · have he (S:Finset ℕ) (hS:S ⊆ P) : ¬xbz n S:=by
      rintro ⟨A,hAS,hAn⟩
      exact hav ⟨A,hAS.trans hS,hAn⟩
    have hz:(∑ S ∈ P.powerset,if xbz n S then
        xaf P (fun p => 1/(p:ℝ)) S else 0) = 0:=by
      apply sum_eq_zero
      intro S hS
      simp only [he S (mem_powerset.mp hS),ite_false]
    rw [hz]
    positivity
open Classical in
theorem xmZ (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    {n:ℕ} {X:ℝ} (hX:0 < X) (hn:X ≤ (n:ℝ)) :
    (∑ S ∈ P.powerset,if xbz n S then
      xaf P (fun p => 1/(p:ℝ)) S else 0) ≤ 1/X:=
  (xmX P hP n).trans (one_div_le_one_div_of_le hX hn)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xgW {B L T H M:ℕ} {τ C:ℝ}
    {e f:xac M}
    (he:xaq B L T H τ C e)
    (hf:xaq B L T H τ C f)
    (hr:xbt e = xbt f) :
    xae e = xae f ∧
      (xah f:ℤ) = xah e+
        ((f.1.1.val:ℤ)-e.1.1.val)*xae e:=by
  have hh:=xib he.2.2.2.1 hf.2.2.2.1
    he.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.1 hr
  refine ⟨hh.1,?_⟩
  convert! hh.2 using 1; ring
theorem xlM {B L T H M:ℕ} {τ C:ℝ}
    {e f:xac M}
    (he:xaq B L T H τ C e)
    (hf:xaq B L T H τ C f)
    (hr:xbt e = xbt f) :
    xaT e f.1.1 = xah f ∧
      xaT e f.1.2 = xan f:=by
  obtain ⟨hc,hl⟩:=xgW he hf hr
  refine ⟨hl.symm,?_⟩
  have hrel:=hf.2.2.2.2.1
  have horder:f.1.1.val ≤ f.1.2.val:=le_of_lt hf.1
  have hcast:(xan f:ℤ) = xah f+
      ((f.1.2.val:ℤ)-f.1.1.val)*xae f:=by
    exact_mod_cast hrel
  dsimp [xaT]
  rw [hcast,← hc,hl]
  ring
theorem xlt {M:ℕ} {e f:xac M}
    (he:e.1.1 < e.1.2) (hf:f.1.1 < f.1.2) (hp:e.1 ≠ f.1) :
    (f.1.1 ≠ e.1.1 ∧ f.1.1 ≠ e.1.2) ∨ (f.1.2 ≠ e.1.1 ∧ f.1.2 ≠ e.1.2):=by
  by_contra hn
  push Not at hn
  have hvals:e.1.1 = f.1.1 ∧ e.1.2 = f.1.2:=by
    rcases eq_or_ne f.1.1 e.1.1 with hl | hl
    · refine ⟨hl.symm,?_⟩
      by_contra hr
      have hx:=hn.2 (by intro hx; rw [hl,hx] at hf; exact lt_irrefl _ hf)
      exact hr hx.symm
    · have hl':=hn.1 hl
      have hr:f.1.2 ≠ e.1.2:=by intro hr; rw [hl',hr] at hf; exact lt_irrefl _ hf
      have hx:=hn.2 (by intro hx; rw [hl',hx] at hf; exact lt_asymm he hf)
      exact False.elim (hr hx)
  exact hp (Prod.ext hvals.1 hvals.2)
theorem xlk {B L T H M:ℕ} {τ C:ℝ}
    {S:Fin M → Finset ℕ} {e f:xac M}
    (he:e ∈ xai B L T H M τ C S)
    (hf:f ∈ xai B L T H M τ C S)
    (hp:e.1 ≠ f.1) (hr:xbt e = xbt f) :
    ∃ s:Fin M,s ≠ e.1.1 ∧ s ≠ e.1.2 ∧
      xbz (xaT e s).natAbs (S s) ∧
      T*xae e ≤ (xaT e s).natAbs:=by
  obtain ⟨hes,hea⟩:=xaW.mp he
  obtain ⟨hfs,hfa⟩:=xaW.mp hf
  have hval:=xlM hea hfa hr
  have hc:=(xgW hea hfa hr).1
  rcases xlt hea.1 hfa.1 hp with hs | hs
  · refine ⟨f.1.1,hs.1,hs.2,?_,?_⟩
    · rw [hval.1,Int.natAbs_natCast]
      exact ⟨f.2.1,(xbb.mp hfs.1).1,rfl⟩
    · rw [hval.1,Int.natAbs_natCast,hc]
      exact hfa.2.2.2.2.2.2.2.2.2.2.2.2.1
  · refine ⟨f.1.2,hs.1,hs.2,?_,?_⟩
    · rw [hval.2,Int.natAbs_natCast]
      exact ⟨f.2.2,(xbb.mp hfs.2).1,rfl⟩
    · rw [hval.2,Int.natAbs_natCast,hc]
      exact hfa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
end JointDickman
end OAI

namespace OAI
open Finset
open scoped BigOperators
open JointDickman.PublishedInputs
namespace JointDickman
section ProbabilityTransfer
variable {Ω:Type*} [Fintype Ω]
theorem xes (w f:Ω → ℝ) (hw : ∀ x,0 ≤ w x)
    (hf : ∀ x,0 ≤ f x):0 ≤ xad w f:=
  sum_nonneg fun x _ => mul_nonneg (hw x) (hf x)
end ProbabilityTransfer
section CutFamily
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
noncomputable def xdb (K:ι → ι → ℝ):ℝ:=
  (univ:Finset ((ι → Bool) × (ι → Bool))).sup' univ_nonempty
    (fun st => |xbn K (fun i => cutSign (st.1 i)) (fun j => cutSign (st.2 j))|)
theorem xfE (K:ι → ι → ℝ) (C:ℝ)
    (hC : ∀ s t:ι → Bool,
      |xbn K (fun i => cutSign (s i)) (fun j => cutSign (t j))| ≤ C) :
    xdb K ≤ C:=by
  apply Finset.sup'_le
  intro st _
  exact hC st.1 st.2
theorem xnf (K:ι → ι → ℝ):0 ≤ xdb K:=by
  exact (abs_nonneg _).trans (Finset.le_sup'
    (fun st:(ι → Bool) × (ι → Bool) =>
      |xbn K (fun i => cutSign (st.1 i)) (fun j => cutSign (st.2 j))|)
    (mem_univ ((fun _ => false),(fun _ => false))))
theorem xne (K:ι → ι → ℝ) :
    xdb K ≤ ∑ i,∑ j,|K i j|:=by
  apply xfE
  intro s t
  unfold xbn
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp [abs_mul,xff]
noncomputable def xaV (K:ι → ι → ℝ):ℝ:=
  xdb K/Fintype.card ι
noncomputable def xex (K:ι → ι → ℝ):ℝ:=
  (∑ i,∑ j,|K i j|)/Fintype.card ι
theorem xht (K:ι → ι → ℝ) :
    xaV K ≤ xex K:=
  div_le_div_of_nonneg_right (xne K) (Nat.cast_nonneg _)
end CutFamily
section RandomMatrix
variable {Ω ι:Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
end RandomMatrix
section KernelMoments
variable {Ω ι:Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
end KernelMoments
section SiteKernel
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype A]
end SiteKernel
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open PublishedInputs
theorem xlO {x:ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1+x+x^2:=by
  have h:=(le_abs_self (Real.exp x-1-x)).trans (Real.abs_exp_sub_one_sub_id_le hx)
  linarith only [h]
theorem xjz {Ω:Type*} [Fintype Ω]
    (w Y:Ω → ℝ) (hw : ∀ x,0 ≤ w x) (hwone:(∑ x,w x) = 1)
    {a:ℝ} (ha:0 ≤ a) (hY : ∀ x,0 ≤ Y x ∧ Y x ≤ a)
    {σ t:ℝ} (hσ : |σ| ≤ 2) (ht:0 ≤ t) (hsmall:2*t*a ≤ 1) :
    xad w (fun x => Real.exp (t*(σ*(Y x-xad w Y)))) ≤
      Real.exp (4*t^2*a*xad w Y):=by
  let μ:=xad w Y
  have hμ0:0 ≤ μ:=xes w Y hw (fun x => (hY x).1)
  have hμa:μ ≤ a:=by
    have h:=xbJ w hw (fun x => (hY x).2)
    simpa only [xbT w hwone] using h
  have hdelta (x:Ω) : |Y x-μ| ≤ a:=by
    rw [abs_le]
    constructor <;> linarith [hY x]
  have harg (x:Ω) : |t*(σ*(Y x-μ))| ≤ 1:=by
    rw [abs_mul,abs_mul,abs_of_nonneg ht]
    calc
      _ ≤ t*(2*a):=mul_le_mul_of_nonneg_left
        (mul_le_mul hσ (hdelta x) (abs_nonneg _) (by norm_num)) ht
      _ ≤ 1:=by nlinarith only [hsmall]
  have hmean:xad w (fun x => t*(σ*(Y x-μ))) = 0:=by
    rw [xcP,xcP,xfv,
      xbT w hwone]
    change t*(σ*(μ-μ)) = 0
    ring
  have hYsq:xad w (fun x => Y x^2) ≤ a*μ:=by
    have h:=xbJ w hw (fun x =>
      show Y x^2 ≤ a*Y x by nlinarith [hY x])
    simpa only [xcP] using h
  have hvar0:0 ≤ xad w (fun x => (Y x-μ)^2):=
    xes w _ hw (fun _ => sq_nonneg _)
  have hvar:xad w (fun x => (Y x-μ)^2) ≤ a*μ:=by
    rw [xlV w Y hwone]
    change xad w (fun x => Y x^2)-μ^2 ≤ a*μ
    nlinarith only [hYsq,sq_nonneg μ]
  have hσsq:σ^2 ≤ 4:=by nlinarith [sq_abs σ,abs_nonneg σ]
  have hsquare:xad w (fun x => (t*(σ*(Y x-μ)))^2) ≤ 4*t^2*a*μ:=by
    calc
      _ = (t^2*σ^2)*xad w (fun x => (Y x-μ)^2):=by
        simp only [mul_pow,xcP,mul_assoc]
      _ ≤ (t^2*σ^2)*(a*μ):=mul_le_mul_of_nonneg_left hvar (by positivity)
      _ ≤ (t^2*4)*(a*μ):=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hσsq (sq_nonneg t)) (mul_nonneg ha hμ0)
      _ = _:=by ring
  have hTaylor:=xbJ w hw (fun x => xlO (harg x))
  rw [xdO,xdO,xbT w hwone,hmean] at hTaylor
  calc
    _ ≤ 1+4*t^2*a*μ:=by linarith only [hTaylor,hsquare]
    _ ≤ Real.exp (4*t^2*a*μ):=by simpa only [add_comm] using Real.add_one_le_exp (4*t^2*a*μ)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open PublishedInputs
theorem xmq {Ω:Type*} [Fintype Ω]
    (w f:Ω → ℝ) (hw : ∀ x,0 ≤ w x) (hwone:(∑ x,w x) = 1) :
    Real.exp (xad w f) ≤ xad w (fun x => Real.exp (f x)):=by
  have h:=convexOn_exp.map_sum_le (t:=univ) (w:=w) (p:=f)
    (fun x _ => hw x) hwone (fun _ _ => Set.mem_univ _)
  simpa only [smul_eq_mul,xad] using h
noncomputable def xdA {J Ω:Type*} [Fintype J] [Nonempty J]
    (X:J → Ω → ℝ) (x:Ω):ℝ:=
  univ.sup' univ_nonempty (fun j => X j x)
theorem xmt {J Ω:Type*} [Fintype J] [Nonempty J] [Fintype Ω]
    (w:Ω → ℝ) (hw : ∀ x,0 ≤ w x) (hwone:(∑ x,w x) = 1)
    (X:J → Ω → ℝ) {t V:ℝ} (ht:0 < t)
    (hmgf : ∀ j,xad w (fun x => Real.exp (t*X j x)) ≤ Real.exp V) :
    xad w (xdA X) ≤
      (Real.log (Fintype.card J)+V)/t:=by
  classical
  have hp (x:Ω):Real.exp (t*xdA X x) ≤
      ∑ j,Real.exp (t*X j x):=by
    obtain ⟨j,hj,he⟩:=exists_mem_eq_sup' univ_nonempty (fun j => X j x)
    change univ.sup' univ_nonempty (fun j => X j x) = _ at he
    rw [show xdA X x = X j x from he]
    exact single_le_sum (f:=fun j => Real.exp (t*X j x))
      (fun k _ => (Real.exp_pos _).le) hj
  have hupper:=(xbJ w hw hp).trans
    (show xad w (fun x => ∑ j,Real.exp (t*X j x)) ≤
      (Fintype.card J:ℝ)*Real.exp V from by
      rw [xgZ]
      simpa only [sum_const,card_univ,nsmul_eq_mul] using
        sum_le_sum (fun j (_:j ∈ (univ:Finset J)) => hmgf j))
  have hjensen:=xmq w
    (fun x => t*xdA X x) hw hwone
  rw [xcP] at hjensen
  have hcard:(0:ℝ) < Fintype.card J:=by exact_mod_cast Fintype.card_pos
  have hexp:(Fintype.card J:ℝ)*Real.exp V =
      Real.exp (Real.log (Fintype.card J)+V):=by
    rw [Real.exp_add,Real.exp_log hcard]
  rw [hexp] at hupper
  have h:=Real.exp_le_exp.mp (hjensen.trans hupper)
  apply (le_div_iff₀ ht).mpr
  nlinarith only [h]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open PublishedInputs
theorem xmW {ι Ω:Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (w Y:ι → Ω → ℝ) (hw : ∀ i x,0 ≤ w i x) (hwone : ∀ i,(∑ x,w i x) = 1)
    {a:ℝ} (ha:0 ≤ a) (hY : ∀ i x,0 ≤ Y i x ∧ Y i x ≤ a)
    (σ:ι → ℝ) (hσ : ∀ i,|σ i| ≤ 2) {t:ℝ} (ht:0 ≤ t) (hsmall:2*t*a ≤ 1) :
    xad (xal w)
      (fun x => Real.exp (t*∑ i,σ i*(Y i (x i)-xad (w i) (Y i)))) ≤
        Real.exp (4*t^2*a*(∑ i,xad (w i) (Y i))):=by
  have hexp (x:ι → Ω) :
      Real.exp (t*∑ i,σ i*(Y i (x i)-xad (w i) (Y i))) =
        ∏ i,Real.exp (t*(σ i*(Y i (x i)-xad (w i) (Y i)))):=by
    rw [mul_sum,Real.exp_sum]
  simp_rw [hexp]
  rw [xfT w
    (fun i x => Real.exp (t*(σ i*(Y i x-xad (w i) (Y i)))))]
  calc
    _ ≤ ∏ i,Real.exp (4*t^2*a*xad (w i) (Y i)):=by
      apply Finset.prod_le_prod
      · intro i _
        exact xes _ _ (hw i) (fun _ => (Real.exp_pos _).le)
      · intro i _
        exact xjz (w i) (Y i) (hw i) (hwone i) ha (hY i) (hσ i) ht hsmall
    _ = _:=by rw [← Real.exp_sum,← mul_sum]
theorem xmV {ι Ω J:Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Ω] [Fintype J] [Nonempty J]
    (w Y:ι → Ω → ℝ) (hw : ∀ i x,0 ≤ w i x) (hwone : ∀ i,(∑ x,w i x) = 1)
    {a:ℝ} (ha:0 ≤ a) (hY : ∀ i x,0 ≤ Y i x ∧ Y i x ≤ a)
    (σ:J → ι → ℝ) (hσ : ∀ j i,|σ j i| ≤ 2)
    {t:ℝ} (ht:0 < t) (hsmall:2*t*a ≤ 1) :
    xad (xal w)
      (xdA (fun j x => ∑ i,σ j i*(Y i (x i)-xad (w i) (Y i)))) ≤
        (Real.log (Fintype.card J)+4*t^2*a*(∑ i,xad (w i) (Y i)))/t:=by
  apply xmt (xal w) (xbW w hw)
    (xfb w hwone) _ ht
  intro j
  exact xmW w Y hw hwone ha hY (σ j) (hσ j) ht.le hsmall
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xoA {ι κ:Type*} [Fintype ι] [Fintype κ]
    (K:ι → κ → κ → ℝ) (f g:κ → ℝ) :
    xbn (fun i k => ∑ e,K e i k) f g = ∑ e,xbn (K e) f g:=by
  unfold xbn
  simp only [sum_mul]
  calc
    _ = ∑ i,∑ e,∑ k,K e i k*f i*g k:=by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _:=by rw [sum_comm]
noncomputable def xaB {ι κ:Type*} [Fintype ι] [DecidableEq κ]
    (row col:ι → κ) (v:ι → ℝ) (i k:κ):ℝ:=
  ∑ e,((if i = row e then if k = col e then v e else 0 else 0)+
    (if i = col e then if k = row e then v e else 0 else 0))
theorem xgA {ι κ:Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (row col:ι → κ) (v:ι → ℝ) (f g:κ → ℝ) :
    xbn (xaB row col v) f g =
      ∑ e,v e*(f (row e)*g (col e)+f (col e)*g (row e)):=by
  unfold xaB
  rw [xoA]
  apply sum_congr rfl
  intro e _
  simp [xbn,add_mul,ite_mul,sum_add_distrib]; ring
abbrev xcT (κ:Type*):=((κ → Bool) × (κ → Bool)) × Bool
noncomputable def xdl {ι κ:Type*} (row col:ι → κ)
    (s:xcT κ) (e:ι):ℝ:=
  cutSign s.2*(cutSign (s.1.1 (row e))*cutSign (s.1.2 (col e))+
    cutSign (s.1.1 (col e))*cutSign (s.1.2 (row e)))
theorem xlD {ι κ:Type*} (row col:ι → κ)
    (s:xcT κ) (e:ι) : |xdl row col s e| ≤ 2:=by
  unfold xdl
  rw [abs_mul,xff,one_mul]
  have h:=abs_add_le
    (cutSign (s.1.1 (row e))*cutSign (s.1.2 (col e)))
    (cutSign (s.1.1 (col e))*cutSign (s.1.2 (row e)))
  simpa only [abs_mul,xff,one_mul,one_add_one_eq_two] using h
theorem xkn {ι κ:Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (row col:ι → κ) (v:ι → ℝ) :
    xdb (xaB row col v) ≤
      xdA (fun s:xcT κ => fun _:Unit =>
        ∑ e,xdl row col s e*v e) ():=by
  classical
  apply xfE
  intro s t
  let b:=decide (0 ≤ xbn (xaB row col v)
    (fun i => cutSign (s i)) (fun i => cutSign (t i)))
  have hb:cutSign b*xbn (xaB row col v)
      (fun i => cutSign (s i)) (fun i => cutSign (t i)) =
      |xbn (xaB row col v) (fun i => cutSign (s i)) (fun i => cutSign (t i))|:=by
    have hscalar (x:ℝ):cutSign (decide (0 ≤ x))*x = |x|:=by
      by_cases hx:0 ≤ x
      · simp [cutSign,hx,abs_of_nonneg hx]
      · simp [cutSign,hx,abs_of_neg (lt_of_not_ge hx)]
    exact hscalar _
  have he:(∑ e,xdl row col ((s,t),b) e*v e) =
      cutSign b*xbn (xaB row col v) (fun i => cutSign (s i))
        (fun i => cutSign (t i)):=by
    rw [xgA,mul_sum]
    apply sum_congr rfl
    intro e _
    dsimp [xdl]
    ring
  rw [← hb,← he]
  exact le_sup' (fun q:xcT κ => ∑ e,xdl row col q e*v e)
    (mem_univ ((s,t),b))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open PublishedInputs
theorem xmM {ι Ω κ:Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (row col:ι → κ) (w Y:ι → Ω → ℝ)
    (hw : ∀ i x,0 ≤ w i x) (hwone : ∀ i,(∑ x,w i x) = 1)
    {a:ℝ} (ha:0 ≤ a) (hY : ∀ i x,0 ≤ Y i x ∧ Y i x ≤ a)
    {t:ℝ} (ht:0 < t) (hsmall:2*t*a ≤ 1) :
    xad (xal w) (fun x =>
      xdb (xaB row col
        (fun i => Y i (x i)-xad (w i) (Y i)))) ≤
      (Real.log (Fintype.card (xcT κ))+
        4*t^2*a*(∑ i,xad (w i) (Y i)))/t:=by
  have hdom : ∀ x:ι → Ω,
      xdb (xaB row col
        (fun i => Y i (x i)-xad (w i) (Y i))) ≤
      xdA (fun s:xcT κ => fun x:ι → Ω =>
        ∑ i,xdl row col s i*(Y i (x i)-xad (w i) (Y i))) x:=by
    intro x
    exact xkn row col _
  exact (xbJ (xal w) (xbW w hw) hdom).trans
    (xmV w Y hw hwone ha hY (xdl row col)
      (xlD row col) ht hsmall)
theorem xkJ (κ:Type*) [Fintype κ] [DecidableEq κ] :
    Fintype.card (xcT κ) = 2^(Fintype.card κ+Fintype.card κ+1):=by
  simp [xcT,pow_add,mul_assoc]
theorem xnq (κ:Type*) [Fintype κ] [DecidableEq κ] :
    Real.log (Fintype.card (xcT κ)) =
      (2*(Fintype.card κ:ℝ)+1)*Real.log 2:=by
  rw [xkJ,Nat.cast_pow,Real.log_pow]
  push_cast
  ring
theorem xmN {ι Ω κ:Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (row col:ι → κ) (w Y:ι → Ω → ℝ)
    (hw : ∀ i x,0 ≤ w i x) (hwone : ∀ i,(∑ x,w i x) = 1)
    {a:ℝ} (ha:0 ≤ a) (hY : ∀ i x,0 ≤ Y i x ∧ Y i x ≤ a)
    {t:ℝ} (ht:0 < t) (hsmall:2*t*a ≤ 1) :
    xad (xal w) (fun x =>
      xaV (xaB row col
        (fun i => Y i (x i)-xad (w i) (Y i)))) ≤
      ((2*(Fintype.card κ:ℝ)+1)*Real.log 2+
        4*t^2*a*(∑ i,xad (w i) (Y i)))/(t*Fintype.card κ):=by
  have h:=div_le_div_of_nonneg_right
    (xmM row col w Y hw hwone ha hY ht hsmall)
    (Nat.cast_nonneg (Fintype.card κ):(0:ℝ) ≤ _)
  rw [xnq,div_div] at h
  convert! h using 1
  unfold xaV xad
  simp only [mul_div_assoc,sum_div]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open PublishedInputs
theorem xmO {ι Ω κ:Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Ω]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (row col:ι → κ) (w Y:ι → Ω → ℝ)
    (hw : ∀ i x,0 ≤ w i x) (hwone : ∀ i,(∑ x,w i x) = 1)
    {δ:ℝ} (hδ:0 < δ) (hδsmall:δ ≤ 1/2)
    (hY : ∀ i x,0 ≤ Y i x ∧ Y i x ≤ δ^2) :
    xad (xal w) (fun x =>
      xaV (xaB row col
        (fun i => Y i (x i)-xad (w i) (Y i)))) ≤
      δ*(3*Real.log 2+4*(∑ i,xad (w i) (Y i))/(Fintype.card κ:ℝ)):=by
  have hsmall:2*(1/δ)*δ^2 ≤ 1:=by
    have he:2*(1/δ)*δ^2 = 2*δ:=by field_simp
    rw [he]
    linarith only [hδsmall]
  have h:=xmN row col w Y hw hwone (sq_nonneg δ) hY
    (one_div_pos.mpr hδ) hsmall
  have hM:(1:ℝ) ≤ Fintype.card κ:=by exact_mod_cast Fintype.card_pos
  have hM0:(Fintype.card κ:ℝ) ≠ 0:=ne_of_gt (lt_of_lt_of_le zero_lt_one hM)
  have hinv:1/(Fintype.card κ:ℝ) ≤ 1:=
    (div_le_one (lt_of_lt_of_le zero_lt_one hM)).mpr hM
  apply h.trans
  calc
    _ = δ*((2+1/(Fintype.card κ:ℝ))*Real.log 2+
        4*(∑ i,xad (w i) (Y i))/(Fintype.card κ:ℝ)):=by
      field_simp
    _ ≤ _:=by
      gcongr
      linarith only [hinv]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open PublishedInputs
open scoped Topology
noncomputable def xaK {M:ℕ} (B L:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xac M → ℝ)
    (e:xac M) (R:Finset ℕ):ℝ:=
  (xat B L τ C (xah e) *
    xaL B L τ C (S e.1.1 \ e.2.1) *
    (xat B L τ C (xan e) *
      xaL B L τ C (S e.1.2 \ e.2.2)) *
    (xat B L τ C (xae e) *
      xaL B L τ C R))/(B:ℝ)*χ e
noncomputable def xam (B:ℕ) (R:(xaa B).powerset):ℝ:=
  xaf (xaa B) (fun p => 1/(p:ℝ)) R.val
theorem xbv (B:ℕ) (R:(xaa B).powerset) :
    0 ≤ xam B R:=by
  apply xbZ (mem_powerset.mp R.property)
  intro p hp
  have hp1:(1:ℝ) ≤ p:=by exact_mod_cast (xao B p hp).one_le
  exact ⟨by positivity,(div_le_one (by linarith:(0:ℝ) < p)).mpr hp1⟩
theorem xcC (B:ℕ):(∑ R,xam B R) = 1:=by
  exact (sum_coe_sort _ _).trans (xcM _ _)
theorem xeN {M:ℕ} (B L:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xac M → ℝ)
    (hχ : ∀ e,0 ≤ χ e) (e:xac M) (R:Finset ℕ) :
    0 ≤ xaK B L τ C S χ e R:=by
  unfold xaK
  exact mul_nonneg (div_nonneg
    (mul_nonneg
      (mul_nonneg (mul_nonneg (xcR _ _ _ _ _)
        (xcF _ _ _ _ _))
        (mul_nonneg (xcR _ _ _ _ _)
          (xcF _ _ _ _ _)))
      (mul_nonneg (xcR _ _ _ _ _)
        (xcF _ _ _ _ _))) (Nat.cast_nonneg B)) (hχ e)
theorem xgD {L:ℕ} (hL:1 ≤ L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (M:ℕ) (S:Fin M → Finset ℕ)
      (χ:xac M → ℝ),(∀ e,χ e ≤ 1) →
      ∀ (e:xac M) (R:Finset ℕ),
        xaK B L τ C S χ e R ≤ (B:ℝ)^(-(7/100:ℝ)):=by
  filter_upwards [xih hL hτ hτsmall] with B hB
  intro C M S χ hχ e R
  have hn:=xeN B L τ C S (fun _ => 1) (by simp) e R
  have he:xaK B L τ C S χ e R =
      xaK B L τ C S (fun _ => 1) e R*χ e:=by
    simp only [xaK,mul_one]
  rw [he]
  exact (mul_le_of_le_one_right hn (hχ e)).trans
    (by simpa only [xaK,mul_one] using
      hB C (xah e) (xan e) (xae e)
          (S e.1.1 \ e.2.1) (S e.1.2 \ e.2.2) R)
noncomputable def xaS {M:ℕ} (B L:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xac M → ℝ)
    (e:xac M):ℝ:=
  xad (xam B)
    (fun R => xaK B L τ C S χ e R.val)
noncomputable def xbh (B L T H M:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xac M → ℝ):Fin M → Fin M → ℝ:=
  xaB (fun e:xai B L T H M τ C S => e.val.1.1)
    (fun e => e.val.1.2) (fun e => xaS B L τ C S χ e.val)
noncomputable def xcd (B L T H M:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xac M → ℝ)
    (R:xai B L T H M τ C S → (xaa B).powerset) :
    Fin M → Fin M → ℝ:=
  xaB (fun e:xai B L T H M τ C S => e.val.1.1)
    (fun e => e.val.1.2) (fun e => xaK B L τ C S χ e.val (R e).val)
theorem xkr {ι κ:Type*} [Fintype ι] [DecidableEq κ]
    (row col:ι → κ) (v w:ι → ℝ) (i k:κ) :
    xaB row col (fun e => v e-w e) i k =
      xaB row col v i k-xaB row col w i k:=by
  unfold xaB
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  split_ifs <;> ring
theorem xkH {B L M:ℕ} (τ C:ℝ)
    (I:Finset (xac M)) (S:Fin M → Finset ℕ)
    (χ:xac M → ℝ) (hM:0 < M) {δ:ℝ}
    (hδ:0 < δ) (hδsmall:δ ≤ 1/2)
    (hY : ∀ (e:I) (R:(xaa B).powerset),
      0 ≤ xaK B L τ C S χ e.val R.val ∧
        xaK B L τ C S χ e.val R.val ≤ δ^2) :
    xad (xal (fun _:I => xam B))
      (fun R => xaV (xaB (fun e:I => e.val.1.1)
        (fun e:I => e.val.1.2) (fun e:I =>
          xaK B L τ C S χ e.val (R e).val-xaS B L τ C S χ e.val))) ≤
      δ*(3*Real.log 2+4*(∑ e:I,xaS B L τ C S χ e.val)/(M:ℝ)):=by
  have:NeZero M:=⟨hM.ne'⟩
  simpa only [xaS,Fintype.card_fin] using
    xmO (ι:=I)
    (Ω:=(xaa B).powerset) (κ:=Fin M)
    (fun e:I => e.val.1.1) (fun e:I => e.val.1.2)
    (fun _:I => xam B)
    (fun (e:I) (R:(xaa B).powerset) =>
      xaK B L τ C S χ e.val R.val)
    (fun _ R => xbv B R)
    (fun _ => xcC B) hδ hδsmall hY
theorem xkI {L:ℕ} (hL:1 ≤ L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∀ᶠ B:ℕ in atTop,
      0 < (B:ℝ)^(-(7/200:ℝ)) ∧ (B:ℝ)^(-(7/200:ℝ)) ≤ 1/2 ∧
      ∀ (C:ℝ) (M:ℕ) (S:Fin M → Finset ℕ) (χ:xac M → ℝ),
      (∀ e,0 ≤ χ e ∧ χ e ≤ 1) → ∀ (e:xac M) (R:Finset ℕ),
        0 ≤ xaK B L τ C S χ e R ∧
        xaK B L τ C S χ e R ≤ ((B:ℝ)^(-(7/200:ℝ)))^2:=by
  have hlim:=(tendsto_rpow_neg_atTop (by norm_num:(0:ℝ) < 7/200)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [xgD hL hτ hτsmall,
    hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1/2)),
    eventually_gt_atTop 0] with B hB hδsmall hB0
  refine ⟨Real.rpow_pos_of_pos (by exact_mod_cast hB0) _,hδsmall,?_⟩
  intro C M S χ hχ e R
  refine ⟨xeN B L τ C S χ (fun e => (hχ e).1) e R,?_⟩
  have hsq:((B:ℝ)^(-(7/200:ℝ)))^2 = (B:ℝ)^(-(7/100:ℝ)):=by
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg B)]
    congr 1
    norm_num
  rw [hsq]
  exact hB C M S χ (fun e => (hχ e).2) e R
theorem xiD {L:ℕ} (hL:1 ≤ L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M:ℕ),0 < M →
      ∀ (S:Fin M → Finset ℕ) (χ:xac M → ℝ),
      (∀ e,0 ≤ χ e ∧ χ e ≤ 1) →
      xad (xal (fun _:xai B L T H M τ C S =>
        xam B)) (fun R => xaV (fun i k =>
          xcd B L T H M τ C S χ R i k-
            xbh B L T H M τ C S χ i k)) ≤
        (B:ℝ)^(-(7/200:ℝ))*(3*Real.log 2+
          4*(∑ e:xai B L T H M τ C S,
            xaS B L τ C S χ e.val)/(M:ℝ)):=by
  filter_upwards [xkI hL hτ hτsmall] with B hB
  intro C T H M hM S χ hχ
  have hh:=xkH τ C (xai B L T H M τ C S)
    S χ hM hB.1 hB.2.1 (fun e R => hB.2.2 C M S χ hχ e.val R.val)
  have heq (R:xai B L T H M τ C S → (xaa B).powerset) :
      (fun i k => xcd B L T H M τ C S χ R i k-
        xbh B L T H M τ C S χ i k) =
      xaB (fun e:xai B L T H M τ C S => e.val.1.1)
        (fun e => e.val.1.2) (fun e => xaK B L τ C S χ e.val (R e).val-
          xaS B L τ C S χ e.val):=by
    funext i k
    exact (xkr _ _ _ _ i k).symm
  simp_rw [heq]
  exact hh
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem xnb {α:Type*} [DecidableEq α]
    (P Q:Finset α) (q:α → ℝ) (hQ:Q ⊆ P)
    (hq : ∀ p ∈ P,0 ≤ q p ∧ q p ≤ 1) :
    (∑ S ∈ P.powerset,if ∃ p ∈ Q,p ∈ S then xaf P q S else 0) ≤
      ∑ p ∈ Q,q p:=by
  have hpoint (S:Finset α) (hS:S ∈ P.powerset) :
      (if ∃ p ∈ Q,p ∈ S then xaf P q S else 0) ≤
        ∑ p ∈ Q,if p ∈ S then xaf P q S else 0:=by
    have hm:=xbZ (mem_powerset.mp hS) hq
    by_cases hh : ∃ p ∈ Q,p ∈ S
    · obtain ⟨p,hpQ,hpS⟩:=hh
      rw [if_pos ⟨p,hpQ,hpS⟩]
      calc
        _ = (if p ∈ S then xaf P q S else 0):=by rw [if_pos hpS]
        _ ≤ _:=single_le_sum (f:=fun r => if r ∈ S then xaf P q S else 0)
          (fun r _ => by split_ifs <;> first | exact hm | exact le_rfl) hpQ
    · rw [if_neg hh]
      exact sum_nonneg (fun p _ => by split_ifs; exact hm; rfl)
  calc
    _ ≤ ∑ S ∈ P.powerset,∑ p ∈ Q,if p ∈ S then xaf P q S else 0:=
      sum_le_sum hpoint
    _ = ∑ p ∈ Q,∑ S ∈ P.powerset,if p ∈ S then xaf P q S else 0:=sum_comm
    _ = _:=by
      apply sum_congr rfl
      intro p hp
      simpa only [singleton_subset_iff,prod_singleton] using
        xeG P {p} q (singleton_subset_iff.mpr (hQ hp))
open Classical in
noncomputable def xcb {M:ℕ} (B:ℕ) (e:xac M)
    (s:Fin M):Finset ℕ:=
  (xaa B).filter (fun p => p ∣ (xaT e s).natAbs)
theorem xkD {B L T H M:ℕ} {τ C:ℝ}
    (hB:2 ≤ B) (hT:(T:ℝ) ≤ Real.exp B) (hM:(M:ℝ) ≤ Real.exp B)
    (hP:0 < xab B) {e:xac M}
    (he:xaq B L T H τ C e) (s:Fin M) :
    xad (xam B) (fun R =>
      if ∃ p ∈ xcb B e s,p ∈ R.val then 1 else 0) ≤
        (5*(B:ℝ))/(Real.log 2*xab B):=by
  classical
  have hsub:xcb B e s ⊆ xaa B:=filter_subset _ _
  have hq (p:ℕ) (hp:p ∈ xaa B) :
      0 ≤ 1/(p:ℝ) ∧ 1/(p:ℝ) ≤ 1:=by
    have hp1:(1:ℝ) ≤ p:=by exact_mod_cast (xao B p hp).one_le
    exact ⟨by positivity,(div_le_one (by linarith)).mpr hp1⟩
  have hhit:=xnb (xaa B)
    (xcb B e s) (fun p => 1/(p:ℝ)) hsub hq
  have heq:xad (xam B) (fun R =>
      if ∃ p ∈ xcb B e s,p ∈ R.val then 1 else 0) =
      ∑ S ∈ (xaa B).powerset,
        if ∃ p ∈ xcb B e s,p ∈ S then
          xaf (xaa B) (fun p => 1/(p:ℝ)) S else 0:=by
    unfold xad xam
    simp_rw [mul_ite,mul_one,mul_zero]
    exact sum_coe_sort (xaa B).powerset
      (fun S:Finset ℕ => if ∃ p ∈ xcb B e s,p ∈ S then
        xaf (xaa B) (fun p => 1/(p:ℝ)) S else 0)
  rw [heq]
  apply hhit.trans
  apply xkA hB hT hM he s (xab B)
    (by exact_mod_cast hP) (xcb B e s)
  · intro p hp
    have hh:=mem_filter.mp hp
    exact (xao B p hh.1).mem_primeFactors hh.2
      (Int.natAbs_ne_zero.mpr (xen hB he s))
  · intro p hp
    exact (mem_filter.mp (hsub hp)).2.le
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset PublishedInputs
open Classical in
theorem xbK {Ω:Type*} [Fintype Ω]
    (w:Ω → ℝ) (E:Ω → Prop) :
    xaj w E = xad w (fun x => if E x then 1 else 0):=by
  simp only [xaj,xad,mul_ite,mul_one,mul_zero]
open Classical in
theorem xmL {B n:ℕ} {X:ℝ} (hX:0 < X) (hn:X ≤ n) :
    xaj (xam B) (fun R => xbz n R.val) ≤ 1/X:=by
  have hh:=xmZ (xaa B) (xao B) hX hn
  have he:xaj (xam B) (fun R => xbz n R.val) =
      ∑ S ∈ (xaa B).powerset,if xbz n S then
        xaf (xaa B) (fun p => 1/(p:ℝ)) S else 0:=by
    exact sum_coe_sort (xaa B).powerset (fun S =>
      if xbz n S then xaf (xaa B) (fun p => 1/(p:ℝ)) S else 0)
  exact he.trans_le hh
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset PublishedInputs
open Classical in
theorem xhe {Ω A:Type*} [Fintype Ω] [Fintype A]
    (w:Ω → ℝ) (f:Ω → A) (E:A → Prop) :
    xaj (xaU w f) E = xaj w (fun x => E (f x)):=by
  simp only [xbK,xad]
  exact xmn w f (fun a => if E a then 1 else 0)
open Classical in
theorem xfw {α:Type*} [DecidableEq α]
    (I:Finset α) (w:I.powerset → ℝ) (hw : ∀ S,0 ≤ w S)
    (hwone : ∑ S,w S = 1) :
    (∑ S,|w S-(if S.val = ∅ then 1 else 0)|) ≤
      2*∑ i ∈ I,xaj w (fun S => i ∈ S.val):=by
  let empty:I.powerset:=⟨∅,by simp⟩
  have hempty (S:I.powerset):S = empty ↔ S.val = ∅:=Subtype.ext_iff
  have hp:=xmf w hw hwone empty
  simp only [hempty] at hp
  rw [hp]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hevent:(fun S:I.powerset => S.val ≠ ∅) =
      (fun S => ∃ i ∈ I,i ∈ S.val):=by
    funext S
    apply propext
    constructor
    · intro h
      obtain ⟨i,hi⟩:=nonempty_iff_ne_empty.mpr h
      exact ⟨i,mem_powerset.mp S.property hi,hi⟩
    · rintro ⟨i,_,hi⟩ h
      simp only [h,Finset.notMem_empty] at hi
  simp only [ne_eq,hempty] at ⊢
  rw [hevent]
  exact xdm w hw I (fun i S => i ∈ S.val)
open Classical in
theorem xmd {α:Type*} [DecidableEq α]
    (I:Finset α) (w v:I.powerset → ℝ)
    (hw : ∀ S,0 ≤ w S) (hv : ∀ S,0 ≤ v S)
    (hwone : ∑ S,w S = 1) (hvone : ∑ S,v S = 1) :
    (∑ S,|w S-v S|) ≤
      2*∑ i ∈ I,xaj w (fun S => i ∈ S.val)+
      2*∑ i ∈ I,xaj v (fun S => i ∈ S.val):=by
  calc
    _ ≤ (∑ S,|w S-(if S.val = ∅ then 1 else 0)|)+
        ∑ S,|v S-(if S.val = ∅ then 1 else 0)|:=by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro S _
      simpa only [abs_sub_comm] using
        abs_sub_le (w S) (if S.val = ∅ then 1 else 0) (v S)
    _ ≤ _:=add_le_add (xfw I w hw hwone)
      (xfw I v hv hvone)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset PublishedInputs
noncomputable def xcr {α:Type*} [DecidableEq α]
    (I:Finset α) {p:ℕ} (root:α → ZMod p) (U:Finset (ZMod p))
    (S:I.powerset):ℝ:=
  xaU (fun _:U => 1/(U.card:ℝ)) (fun r => xbU I root r.val) S
theorem xhX {α:Type*} [DecidableEq α]
    (I:Finset α) {p:ℕ} (root:α → ZMod p) (U:Finset (ZMod p))
    (S:I.powerset):0 ≤ xcr I root U S:=
  xml _ (fun _ => by positivity) _ _
theorem xhY {α:Type*} [DecidableEq α]
    (I:Finset α) {p:ℕ} (root:α → ZMod p) (U:Finset (ZMod p)) (hU:0 < U.card) :
    (∑ S,xcr I root U S) = 1:=by
  classical
  unfold xcr
  rw [xhf]
  simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  field_simp
open Classical in
theorem xhW {α:Type*} [DecidableEq α]
    (I:Finset α) {p:ℕ} (root:α → ZMod p) (U:Finset (ZMod p))
    {i:α} (hi:i ∈ I) :
    xaj (xcr I root U) (fun S => i ∈ S.val) ≤ 1/(U.card:ℝ):=by
  unfold xcr
  rw [xhe]
  unfold xaj
  have he (r:U):i ∈ (xbU I root r.val).val ↔ root i = r.val:=by
    simp only [xbU,rootHitSet,mem_filter,hi,true_and]
  simp only [he]
  have hh:(∑ r:U,if root i = r.val then 1/(U.card:ℝ) else 0) =
      ∑ r ∈ U,if root i = r then 1/(U.card:ℝ) else 0:=
    sum_coe_sort U (fun r => if root i = r then 1/(U.card:ℝ) else 0)
  rw [hh]
  by_cases hr:root i ∈ U
  · simp [eq_comm,hr]
  · simp [eq_comm,hr]
open Classical in
theorem xfk {α:Type*} [DecidableEq α]
    (I:Finset α) (q:α → ℝ) {i:α} (hi:i ∈ I) :
    xaj (fun S:I.powerset => xaf I q S.val)
      (fun S => i ∈ S.val) = q i:=by
  unfold xaj
  dsimp only
  have hh:=sum_coe_sort I.powerset
    (fun S => if i ∈ S then xaf I q S else 0)
  calc
    _ = ∑ S ∈ I.powerset,if i ∈ S then xaf I q S else 0:=by
      convert! hh using 1
      apply sum_congr rfl
      intro S _
      by_cases hs:i ∈ S.val <;> simp [hs]
    _ = q i:=by
      simpa only [singleton_subset_iff,prod_singleton] using
        xeG I {i} q (singleton_subset_iff.mpr hi)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset PublishedInputs
open Classical in
theorem xoV {α:Type*} [DecidableEq α]
    (I:Finset α) {p:ℕ} (root:α → ZMod p)
    (hinj:Set.InjOn root I) (U:Finset (ZMod p)) (hU:0 < U.card)
    (hroot : ∀ i ∈ I,root i ∈ U) (S:I.powerset) :
    xcr I root U S =
      xaE I (fun _ => 1/(U.card:ℝ)) S.val:=by
  have h:=xpd I root hinj U hU hroot
    (fun R => if R = S.val then (1:ℝ) else 0)
  have hr:(∑ R ∈ I.powerset,xaE I (fun _ => 1/(U.card:ℝ)) R*
      (if R = S.val then 1 else 0)) =
      xaE I (fun _ => 1/(U.card:ℝ)) S.val:=by
    simp only [mul_ite,mul_one,mul_zero]
    exact (sum_ite_eq' I.powerset S.val _).trans (if_pos S.property)
  rw [hr] at h
  apply Eq.trans _ h
  unfold xcr xaU
  simp only [xbU,Subtype.ext_iff,sum_div,ite_div,zero_div]
  exact sum_coe_sort U (fun r => if rootHitSet I root r = S.val then 1/(U.card:ℝ) else 0)
open Classical in
theorem xoW {α:Type*} [DecidableEq α]
    (I:Finset α) {p:ℕ} (hp:p.Prime) (root:α → ZMod p)
    (U:Finset (ZMod p)) (hU:0 < U.card) :
    (∑ S:I.powerset,|xcr I root U S-
      xaf I (fun _ => 1/(p:ℝ)) S.val|) ≤
      2*(I.card:ℝ)/(U.card:ℝ)+2*(I.card:ℝ)/(p:ℝ):=by
  have hq (i:α) (_hi:i ∈ I):0 ≤ 1/(p:ℝ) ∧ 1/(p:ℝ) ≤ 1:=by
    have hpos:(0:ℝ) < p:=by exact_mod_cast hp.pos
    exact ⟨by positivity,(div_le_one hpos).mpr (by exact_mod_cast hp.one_le)⟩
  have hv:(∑ S:I.powerset,xaf I (fun _ => 1/(p:ℝ)) S.val) = 1:=
    (sum_coe_sort _ _).trans (xcM _ _)
  apply (xmd I (xcr I root U)
    (fun S => xaf I (fun _ => 1/(p:ℝ)) S.val)
    (xhX I root U)
    (fun S => xbZ (mem_powerset.mp S.property) hq)
    (xhY I root U hU) hv).trans
  calc
    _ ≤ 2*(∑ _i ∈ I,1/(U.card:ℝ))+2*(∑ _i ∈ I,1/(p:ℝ)):=by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (sum_le_sum (fun i hi =>
          xhW I root U hi)) (by norm_num)
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum (fun i hi => (xfk I _ hi).le)
    _ = _:=by simp [div_eq_mul_inv]; ring
open Classical in
theorem xoX {α:Type*} [DecidableEq α]
    (I:Finset α) {p:ℕ} [NeZero p] (root:α → ZMod p)
    (hinj:Set.InjOn root I) (forbidden:Finset (ZMod p))
    (hsize:forbidden.card < p) (hhalf:2*forbidden.card ≤ p)
    (havoid : ∀ i ∈ I,root i ∉ forbidden) :
    (∑ S:I.powerset,|xcr I root (univ \ forbidden) S-
      xaf I (fun _ => 1/(p:ℝ)) S.val|) ≤
      8*((I.card:ℝ)+(forbidden.card:ℝ))^2/(p:ℝ)^2:=by
  have hcard:(univ \ forbidden).card = p-forbidden.card:=by
    rw [card_sdiff_of_subset (subset_univ forbidden),card_univ,ZMod.card]
  have hU:0 < (univ \ forbidden).card:=by rw [hcard]; omega
  have hroot (i:α) (hi:i ∈ I):root i ∈ univ \ forbidden:=
    Finset.mem_sdiff.mpr ⟨mem_univ _,havoid i hi⟩
  simp_rw [xoV I root hinj _ hU hroot,hcard]
  exact (sum_coe_sort _ _).trans_le (xpX I p forbidden.card hsize hhalf)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xdc {M:ℕ} (I:Finset (xac M))
    (p:ℕ) [Fact p.Prime] (S:I.powerset):ℝ:=
  xcr I (xbu p) (univ \ univ.image (xaJ M p)) S
theorem xeI {M p:ℕ} (hp:M < p) :
    (univ.image (xaJ M p)).card = M:=by
  classical
  rw [card_image_of_injective _ (xgr M p hp),card_univ,Fintype.card_fin]
theorem xnF {M:ℕ} (I:Finset (xac M))
    (p:ℕ) [Fact p.Prime] (S:I.powerset):0 ≤ xdc I p S:=
  xhX _ _ _ _
theorem xnG {M:ℕ} (I:Finset (xac M))
    (p:ℕ) [Fact p.Prime] (hp:M < p):(∑ S,xdc I p S) = 1:=by
  apply xhY
  rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card,xeI hp]
  omega
open Classical in
theorem xnE {B M p:ℕ} [Fact p.Prime]
    (I:Finset (xac M)) (hp:p ∈ xaa B)
    (hsize:M < p) (hhalf:2*M ≤ p) :
    (∑ S:I.powerset,|xdc I p S-
      xaf I (fun _ => 1/(p:ℝ)) S.val|) ≤
      8*((I.card:ℝ)+(M:ℝ))^2/(p:ℝ)^2+
        if p ∈ xbH B I then 6*(I.card:ℝ)/(p:ℝ) else 0:=by
  have hcard:=xeI hsize
  by_cases hbad:p ∈ xbH B I
  · rw [if_pos hbad]
    have hU:0 < (univ \ univ.image (xaJ M p)).card:=by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card,hcard]
      omega
    have hh:=xoW I (Fact.out:p.Prime) (xbu p)
      (univ \ univ.image (xaJ M p)) hU
    have hc:(univ \ univ.image (xaJ M p)).card = p-M:=by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card,hcard]
    rw [hc] at hh
    have hrec:=(xfV p M hsize hhalf).1
    calc
      _ ≤ 2*(I.card:ℝ)/((p-M:ℕ):ℝ)+2*(I.card:ℝ)/(p:ℝ):=hh
      _ ≤ 6*(I.card:ℝ)/(p:ℝ):=by
        have h:=mul_le_mul_of_nonneg_left hrec (show 0 ≤ 2*(I.card:ℝ) by positivity)
        calc
          _ = (2*(I.card:ℝ))*(1/((p-M:ℕ):ℝ))+2*(I.card:ℝ)/(p:ℝ):=by ring
          _ ≤ (2*(I.card:ℝ))*(2/(p:ℝ))+2*(I.card:ℝ)/(p:ℝ):=add_le_add h le_rfl
          _ = _:=by ring
      _ ≤ _:=le_add_of_nonneg_left (by positivity)
  · rw [if_neg hbad,add_zero]
    obtain ⟨hinj,havoid⟩:=xkE I hp hbad
    have hn (e:xac M) (he:e ∈ I) :
        xbu p e ∉ univ.image (xaJ M p):=by
      rintro h
      obtain ⟨s,_,hs⟩:=mem_image.mp h
      exact havoid e he s hs.symm
    have hh:=xoX I (xbu p) hinj
      (univ.image (xaJ M p)) (by rwa [hcard]) (by rwa [hcard]) hn
    simpa only [xdc,hcard] using hh
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xbD (M:ℕ):(univ:Finset (Fin M)).powerset:=
  ⟨∅,by simp⟩
theorem xgq (M p:ℕ) (r:ZMod p) :
    xas M p r = xbD M ↔
      r ∉ univ.image (xaJ M p):=by
  constructor
  · intro h hr
    obtain ⟨i,_,hi⟩:=mem_image.mp hr
    have hm:i ∈ (xas M p r).val:=by
      change i ∈ rootHitSet univ (xaJ M p) r
      simp [rootHitSet,hi]
    rw [h] at hm
    simp only [xbD,Finset.notMem_empty] at hm
  · intro hr
    apply Subtype.ext
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hi' : xaJ M p i = r:=(mem_filter.mp hi).2
    exact hr (mem_image.mpr ⟨i,mem_univ _,hi'⟩)
theorem xeJ (M p:ℕ) [NeZero p] :
    xby (xas M p) (xbD M) =
      univ \ univ.image (xaJ M p):=by
  ext r
  simp only [xby,mem_filter,mem_univ,true_and,Finset.mem_sdiff,
    xgq]
theorem xlE {M p:ℕ} [NeZero p] (hp:M < p) :
    0 < (xby (xas M p) (xbD M)).card:=by
  rw [xeJ,card_sdiff_of_subset (subset_univ _),card_univ,
    ZMod.card,xeI hp]
  omega
theorem xjt (M p:ℕ) [NeZero p] (hp:M < p)
    (H:(univ:Finset (Fin M)).powerset) :
    xcS (xas M p) H =
      xaE univ (fun _:Fin M => 1/(p:ℝ)) H.val:=by
  rw [xim]
  simpa only [ZMod.card] using congrFun (xfm M p hp) H
noncomputable def xaY {M:ℕ}
    (I:Finset (xac M)) (p:ℕ) [Fact p.Prime]
    (H:(univ:Finset (Fin M)).powerset) (r:ZMod p):I.powerset:=
  if H = xbD M then xbU I (xbu p) r else
    ⟨∅,by simp⟩
theorem xlF {M p:ℕ} [Fact p.Prime]
    (I:Finset (xac M)) (hp:M < p) (R:I.powerset) :
    xaU (xbs (xas M p) (xbD M))
      (xbU I (xbu p)) R = xdc I p R:=by
  have hpos:=xlE hp
  have hn:(xby (xas M p) (xbD M)).card ≠ 0:=hpos.ne'
  have hn' : (univ \ univ.image (xaJ M p)).card ≠ 0:=by
    rwa [xeJ] at hn
  have he (r:ZMod p) :
      xbs (xas M p) (xbD M) r =
      if r ∈ univ \ univ.image (xaJ M p) then
        1/((univ \ univ.image (xaJ M p)).card:ℝ) else 0:=by
    simp only [xbs,xeJ,hn',ite_false,xds,
      xgq,xeJ,Finset.mem_sdiff,mem_univ,true_and]
  unfold xdc xcr xaU
  simp only [he]
  rw [sum_coe_sort (univ \ univ.image (xaJ M p))
    (fun r => if xbU I (xbu p) r = R then
      1/((univ \ univ.image (xaJ M p)).card:ℝ) else 0)]
  have hU:univ.filter (fun r:ZMod p => r ∈ univ \ univ.image (xaJ M p)) =
      univ \ univ.image (xaJ M p):=by ext r; simp
  have hs:=sum_filter (s:=univ)
    (p:=fun r:ZMod p => r ∈ univ \ univ.image (xaJ M p))
    (f:=fun r => if xbU I (xbu p) r = R then
      1/((univ \ univ.image (xaJ M p)).card:ℝ) else 0)
  rw [hU] at hs
  rw [hs]
  apply sum_congr rfl
  intro r _
  by_cases hr:r ∈ univ.image (xaJ M p) <;>
    by_cases hh:xbU I (xbu p) r = R <;> simp [hr,hh]
theorem xhA {M p:ℕ} [Fact p.Prime]
    (I:Finset (xac M)) (hp:M < p)
    (H:(univ:Finset (Fin M)).powerset) (R:I.powerset) :
    xaU (xbs (xas M p) H)
      (xaY I p H) R =
    if H = xbD M then xdc I p R else
      (if R.val = ∅ then 1 else 0):=by
  by_cases hH:H = xbD M
  · subst H
    have hf:xaY I p (xbD M) =
        xbU I (xbu p):=by funext r; simp [xaY]
    rw [hf,if_pos rfl]
    exact xlF I hp R
  · simp only [xaY,hH,ite_false,xaU]
    have he:(⟨∅,by simp⟩ : I.powerset) = R ↔ R.val = ∅:=by
      constructor
      · intro h; exact (congrArg Subtype.val h).symm
      · intro h; exact Subtype.ext h.symm
    simp only [he]
    by_cases hR:R.val = ∅
    · simp only [hR,ite_true]
      exact xij _ _
    · simp [hR]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset PublishedInputs
section
variable {ι Ω:Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
noncomputable def xaA (I:Finset ι) (a:I → Ω)
    (b : {i:ι // i ∉ I} → Ω) (i:ι):Ω:=
  if h:i ∈ I then a ⟨i,h⟩ else b ⟨i,h⟩
omit [Fintype ι] [Fintype Ω] in
theorem xnB (I:Finset ι) (S:ι → Ω) :
    xaA I (fun i => S i.val) (fun i => S i.val) = S:=by
  funext i
  unfold xaA
  split_ifs <;> rfl
omit [Fintype Ω] in
theorem xpx (p:ι → Ω → ℝ) (I:Finset ι)
    (a:I → Ω) (b : {i:ι // i ∉ I} → Ω) :
    xal p (xaA I a b) =
      xal (fun i:I => p i.val) a*
        xal (fun i : {i:ι // i ∉ I} => p i.val) b:=by
  unfold xal
  have hh:=Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ I)
    (fun i => p i (xaA I a b i))
  apply hh.symm.trans
  apply congrArg₂ (fun a b:ℝ => a*b)
  · apply Finset.prod_congr (by ext; simp)
    intro i _
    simp only [xaA,dif_pos i.property]
  · apply Finset.prod_congr rfl
    intro i _
    simp only [xaA,dif_neg i.property]
theorem xpA (p:ι → Ω → ℝ) (I:Finset ι) (F:(ι → Ω) → ℝ) :
    xad (xal p) F =
      xad (xal (fun i:I => p i.val)) (fun a =>
        xad (xal (fun i : {i:ι // i ∉ I} => p i.val))
          (fun b => F (xaA I a b))):=by
  classical
  unfold xad
  calc
    _ = ∑ ab:(I → Ω) × ({i:ι // i ∉ I} → Ω),
        xal p (xaA I ab.1 ab.2)*F (xaA I ab.1 ab.2):=by
      refine Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (fun i => i ∈ I) (fun _ => Ω)) _ _ ?_
      intro S
      change xal p S*F S =
        xal p (xaA I (fun i => S i.val) (fun i => S i.val))*
          F (xaA I (fun i => S i.val) (fun i => S i.val))
      rw [xnB]
    _ = _:=by
      rw [Fintype.sum_prod_type]
      simp only [xpx,mul_sum,mul_assoc]
end
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset PublishedInputs
theorem xlX {Ω ι:Type*} [Fintype Ω]
    (w:Ω → ℝ) (I:Finset ι) (f:ι → Ω → ℝ) :
    xad w (fun x => ∑ i ∈ I,f i x) = ∑ i ∈ I,xad w (f i):=by
  unfold xad
  simp only [mul_sum]
  exact sum_comm
open Classical in
noncomputable def xcD {M:ℕ} (B:ℕ) (S:Fin M → Finset ℕ):ℝ:=
  ∑ p ∈ xaa B,if ∃ i,p ∈ S i then 1/(p:ℝ) else 0
open Classical in
theorem xna {B M:ℕ} {p:ℕ} (hp:p ∈ xaa B) (i:Fin M) :
    xaj (xal (fun _:Fin M => xam B))
      (fun S => p ∈ (S i).val) = 1/(p:ℝ):=by
  rw [xbK]
  have hc:=xfc (fun _:Fin M => xam B)
    (fun _ => xcC B) i
    (fun R => if p ∈ R.val then (1:ℝ) else 0)
  have hm:=xfk (xaa B) (fun p => 1/(p:ℝ)) hp
  rw [xbK] at hm
  trans xad (xam B) (fun R => if p ∈ R.val then (1:ℝ) else 0)
  · convert! hc using 1
    apply congrArg (xad (xal (fun _:Fin M => xam B)))
    funext S
    by_cases hs:p ∈ (S i).val <;> simp [hs]
  · convert! hm using 1
    apply congrArg (xad (xam B))
    funext R
    by_cases hs:p ∈ R.val <;> simp [hs]
open Classical in
theorem xmT {B M:ℕ} {p:ℕ}
    (hp:p ∈ xaa B) :
    xaj (xal (fun _:Fin M => xam B))
      (fun S => ∃ i,p ∈ (S i).val) ≤ (M:ℝ)/(p:ℝ):=by
  calc
    _ ≤ ∑ i:Fin M,xaj
        (xal (fun _:Fin M => xam B))
        (fun S => p ∈ (S i).val):=xdB _
      (xbW _ (fun _ => xbv B)) _
    _ = _:=by simp_rw [xna hp]; simp [div_eq_mul_inv]
open Classical in
theorem xmS (B M:ℕ) :
    xad (xal (fun _:Fin M => xam B))
      (fun S => xcD B (fun i => (S i).val)) ≤
      (M:ℝ)*(∑ p ∈ xaa B,1/(p:ℝ)^2):=by
  let w:=xal (fun _:Fin M => xam B)
  have he (p:ℕ):xad w
      (fun S => if ∃ i,p ∈ (S i).val then 1/(p:ℝ) else 0) =
      (1/(p:ℝ))*xaj w (fun S => ∃ i,p ∈ (S i).val):=by
    unfold xad xaj
    dsimp only
    rw [mul_sum]
    apply sum_congr rfl
    intro S _
    by_cases hs : ∃ i,p ∈ (S i).val <;> simp [hs,mul_comm]
  unfold xcD
  rw [xlX]
  calc
    _ = ∑ p ∈ xaa B,
        (1/(p:ℝ))*xaj w (fun S => ∃ i,p ∈ (S i).val):=sum_congr rfl (fun p _ => he p)
    _ ≤ ∑ p ∈ xaa B,(1/(p:ℝ))*((M:ℝ)/(p:ℝ)):=by
      apply sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_left (xmT hp) (by positivity)
    _ = _:=by rw [mul_sum]; apply sum_congr rfl; intro p _; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem xjl {α:Type*} [DecidableEq α] (I:Finset α)
    (p:ℕ) (hp:p.Prime) :
    (∑ S:I.powerset,|(if S.val = ∅ then 1 else 0)-
      xaf I (fun _ => 1/(p:ℝ)) S.val|) ≤ 2*(I.card:ℝ)/(p:ℝ):=by
  have hq (_i:α) (_hi:_i ∈ I):0 ≤ 1/(p:ℝ) ∧ 1/(p:ℝ) ≤ 1:=by
    have hp0:(0:ℝ) < p:=by exact_mod_cast hp.pos
    exact ⟨by positivity,(div_le_one hp0).mpr (by exact_mod_cast hp.one_le)⟩
  have h:=xfw I
    (fun S:I.powerset => xaf I (fun _ => 1/(p:ℝ)) S.val)
    (fun S => xbZ (mem_powerset.mp S.property) hq)
    ((sum_coe_sort _ _).trans (xcM _ _))
  have hh:(∑ i ∈ I,xaj
      (fun S:I.powerset => xaf I (fun _ => 1/(p:ℝ)) S.val)
      (fun S => i ∈ S.val)) = (I.card:ℝ)/(p:ℝ):=by
    calc
      _ = ∑ _i ∈ I,1/(p:ℝ):=sum_congr rfl (fun i hi => xfk I _ hi)
      _ = _:=by simp [div_eq_mul_inv]
  rw [hh] at h
  simpa only [abs_sub_comm,mul_div_assoc] using h
open Classical in
noncomputable def xcj {M:ℕ}
    (I:Finset (xac M)) (S:Fin M → Finset ℕ)
    (p:ℕ) [Fact p.Prime] (R:I.powerset):ℝ:=
  if ∃ i,p ∈ S i then (if R.val = ∅ then 1 else 0) else xdc I p R
open Classical in
theorem xfR {M:ℕ}
    (I:Finset (xac M)) (S:Fin M → Finset ℕ)
    (p:ℕ) [Fact p.Prime] (R:I.powerset):0 ≤ xcj I S p R:=by
  unfold xcj
  split_ifs <;> first | positivity | exact xnF I p R
open Classical in
theorem xfS {M:ℕ}
    (I:Finset (xac M)) (S:Fin M → Finset ℕ)
    (p:ℕ) [Fact p.Prime] (hp:M < p):(∑ R,xcj I S p R) = 1:=by
  by_cases ho : ∃ i,p ∈ S i
  · simp only [xcj,ho,ite_true]
    let empty:I.powerset:=⟨∅,by simp⟩
    have he (R:I.powerset):R.val = ∅ ↔ R = empty:=
      ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    simp only [he]
    simp
  · simpa only [xcj,ho,ite_false] using xnG I p hp
open Classical in
theorem xps {B M p:ℕ} [Fact p.Prime]
    (I:Finset (xac M)) (S:Fin M → Finset ℕ)
    (hp:p ∈ xaa B) (hsize:M < p) (hhalf:2*M ≤ p) :
    (∑ R:I.powerset,|xcj I S p R-
      xaf I (fun _ => 1/(p:ℝ)) R.val|) ≤
      8*((I.card:ℝ)+(M:ℝ))^2/(p:ℝ)^2+
      (if p ∈ xbH B I then 6*(I.card:ℝ)/(p:ℝ) else 0)+
      (if ∃ i,p ∈ S i then 2*(I.card:ℝ)/(p:ℝ) else 0):=by
  by_cases ho : ∃ i,p ∈ S i
  · simp only [xcj,ho,ite_true]
    apply (xjl I p Fact.out).trans
    have hn:0 ≤ 8*((I.card:ℝ)+(M:ℝ))^2/(p:ℝ)^2+
        (if p ∈ xbH B I then 6*(I.card:ℝ)/(p:ℝ) else 0):=by
      split_ifs <;> positivity
    exact le_add_of_nonneg_left hn
  · simpa only [xcj,ho,ite_false,add_zero] using
      xnE I hp hsize hhalf
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xck {M:ℕ} (B:ℕ)
    (I:Finset (xac M)) (S:Fin M → Finset ℕ)
    (R:xaa B → I.powerset):ℝ:=
  xak (fun p:xaa B => @xcj M I S p.val
    ⟨xao B p.val p.property⟩) R
open Classical in
theorem xpt {B M:ℕ} (I:Finset (xac M))
    (S:Fin M → Finset ℕ) (hsize : ∀ p ∈ xaa B,M < p)
    (hhalf : ∀ p ∈ xaa B,2*M ≤ p) :
    (∑ R,|xck B I S R-
      xcl I (fun p:xaa B => fun _ => 1/(p.val:ℝ)) R|) ≤
      8*((I.card:ℝ)+(M:ℝ))^2*(∑ p ∈ xaa B,1/(p:ℝ)^2)+
      6*(I.card:ℝ)*(∑ p ∈ xbH B I,1/(p:ℝ))+
      2*(I.card:ℝ)*xcD B S:=by
  let a:=fun p:xaa B => @xcj M I S p.val
    ⟨xao B p.val p.property⟩
  let b:=fun p:xaa B => fun R:I.powerset =>
    xaf I (fun _ => 1/(p.val:ℝ)) R.val
  have ha (p:xaa B) (R:I.powerset):0 ≤ a p R:=by
    let:Fact p.val.Prime:=⟨xao B p.val p.property⟩
    exact xfR I S p.val R
  have haone (p:xaa B) : ∑ R,a p R = 1:=by
    let:Fact p.val.Prime:=⟨xao B p.val p.property⟩
    exact xfS I S p.val (hsize p.val p.property)
  have hb (p:xaa B) (R:I.powerset):0 ≤ b p R:=by
    apply xbZ (mem_powerset.mp R.property)
    intro _ _
    have hp:(1:ℝ) ≤ p.val:=by exact_mod_cast (xao B p.val p.property).one_le
    exact ⟨by positivity,(div_le_one (by linarith)).mpr hp⟩
  have hbone (p:xaa B) : ∑ R,b p R = 1:=
    (sum_coe_sort _ _).trans (xcM _ _)
  let F:=fun p:ℕ => 8*((I.card:ℝ)+(M:ℝ))^2/(p:ℝ)^2+
    (if p ∈ xbH B I then 6*(I.card:ℝ)/(p:ℝ) else 0)+
    (if ∃ i,p ∈ S i then 2*(I.card:ℝ)/(p:ℝ) else 0)
  have hlocal (p:xaa B):(∑ R,|a p R-b p R|) ≤ F p.val:=
    @xps B M p.val
      ⟨xao B p.val p.property⟩ I S p.property
      (hsize p.val p.property) (hhalf p.val p.property)
  have hdef:(xaa B).filter (fun p => p ∈ xbH B I) ⊆
      xbH B I:=fun _ hp => (mem_filter.mp hp).2
  have hrec:(∑ p ∈ xaa B,if p ∈ xbH B I then 1/(p:ℝ) else 0) ≤
      ∑ p ∈ xbH B I,1/(p:ℝ):=by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg hdef (fun _ _ _ => by positivity)
  calc
    _ ≤ ∑ p:xaa B,∑ R,|a p R-b p R|:=
      xfx a b ha hb haone hbone
    _ ≤ ∑ p:xaa B,F p.val:=sum_le_sum (fun p _ => hlocal p)
    _ = ∑ p ∈ xaa B,F p:=sum_coe_sort _ F
    _ = 8*((I.card:ℝ)+(M:ℝ))^2*(∑ p ∈ xaa B,1/(p:ℝ)^2)+
        6*(I.card:ℝ)*(∑ p ∈ xaa B,if p ∈ xbH B I then 1/(p:ℝ) else 0)+
        2*(I.card:ℝ)*xcD B S:=by
      simp only [F,xcD,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro p _
      split_ifs <;> ring
    _ ≤ _:=add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrec (by positivity))) le_rfl
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xfo (M:ℕ) (P:Finset ℕ) (n:ℕ) :
    P → (univ:Finset (Fin M)).powerset:=
  fun p => xas M p.val (n:ZMod p.val)
theorem xfp (M:ℕ) (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (hlarge : ∀ p ∈ P,M < p)
    (F:(P → (univ:Finset (Fin M)).powerset) → ℝ) :
    (∑ n ∈ range (∏ p ∈ P,p),F (xfo M P n))/
        (∏ p ∈ P,(p:ℝ)) =
      ∑ x,xcX univ (fun p:P => fun _:Fin M => 1/(p.val:ℝ)) x*F x:=by
  classical
  let : ∀ p:P,NeZero p.val:=fun p => ⟨(hP p.val p.property).ne_zero⟩
  have hcop:Pairwise (fun p q:P => p.val.Coprime q.val):=by
    intro p q hpq
    exact (Nat.coprime_primes (hP p p.property) (hP q q.property)).mpr
      (fun h => hpq (Subtype.ext h))
  have hc:=xgR (fun p:P => p.val) hcop
    (fun x => F (fun p => xas M p.val (x p)))
  have hp:=xfy
    (fun (p:P) (_:ZMod p.val) => 1/(p.val:ℝ))
    (fun p:P => xas M p.val) (fun x => (F x:ℂ))
  simp only [xfm M _ (hlarge _ (Subtype.property _))] at hp
  have hp' : (∑ x,xcX univ
      (fun p:P => fun _:Fin M => 1/(p.val:ℝ)) x*F x) =
      ∑ x,xak (fun (p:P) (_:ZMod p.val) => 1/(p.val:ℝ)) x *
        F (fun p => xas M p.val (x p)):=by
    exact_mod_cast hp
  rw [P.prod_coe_sort (fun p:ℕ => p),P.prod_coe_sort (fun p:ℕ => (p:ℝ))] at hc
  exact hc.trans hp'.symm
theorem xjx (M:ℕ) (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (hlarge : ∀ p ∈ P,M < p)
    (F:(P → (univ:Finset (Fin M)).powerset) → ℝ)
    {L:ℝ} (hL:0 ≤ L) (hF : ∀ x,|F x| ≤ L) :
    |(∑ n ∈ range (∏ p ∈ P,p),F (xfo M P n))/
        (∏ p ∈ P,(p:ℝ)) -
      ∑ x,xcl univ (fun p:P => fun _:Fin M => 1/(p.val:ℝ)) x*F x| ≤
        2*L*(M:ℝ)^2*(∑ p ∈ P,1/(p:ℝ)^2):=by
  have hcard : ∀ p ∈ P,(univ:Finset (Fin M)).card ≤ p:=by
    intro p hp
    simpa using (hlarge p hp).le
  have h:=xkK (univ:Finset (Fin M)) P hP hcard
    (fun x => (F x:ℂ)) hL
    (fun x => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hF x)
  rw [xfp M P hP hlarge F]
  simpa only [← Complex.ofReal_mul,← Complex.ofReal_sum,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,card_univ,Fintype.card_fin] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xaR {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (P:Finset ℕ):(P → I.powerset) ≃ (I → P.powerset):=
  (Equiv.piCongrRight (fun _:P => xbl I)).trans
    ((Equiv.piComm (fun (_:P) (_:I) => Bool)).trans
      (Equiv.piCongrRight (fun _:I => (xbl P).symm)))
theorem xhJ {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (P:Finset ℕ) (x:P → I.powerset) (i:I) (p:P) :
    xbl P (xaR I P x i) p = xbl I (x p) i:=by
  simp [xaR]
  rfl
theorem xhL {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (P:Finset ℕ) (x:P → I.powerset) (i:I) (p:P) :
    p.val ∈ (xaR I P x i).val ↔ i.val ∈ (x p).val:=by
  have h:=xhJ I P x i p
  by_cases hp:p.val ∈ (xaR I P x i).val <;>
    by_cases hi:i.val ∈ (x p).val <;> simp_all [xbl]
theorem xhK {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (P:Finset ℕ) (q:ℕ → ℝ) (x:P → I.powerset) :
    xcl I (fun p:P => fun _ => q p.val) x =
      xak (fun _:I => fun S:P.powerset => xaf P q S.val)
        (xaR I P x):=by
  classical
  have hl (p:P):xaf I (fun _:ι => q p.val) (x p).val =
      ∏ i:I,xba (q p.val) (xbl I (x p) i):=
    (xei I (fun _:ι => q p.val) (x p)).symm
  have hr (i:I):xaf P q (xaR I P x i).val =
      ∏ p:P,xba (q p.val) (xbl I (x p) i):=by
    rw [← xei P q (xaR I P x i)]
    simp only [xak,xhJ]
  change (∏ p:P,xaf I (fun _:ι => q p.val) (x p).val) =
    ∏ i:I,xaf P q (xaR I P x i).val
  simp_rw [hl,hr]
  exact prod_comm
theorem xoc {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (P:Finset ℕ) (q:ℕ → ℝ) (F:(I → P.powerset) → ℝ) :
    (∑ x,xcl I (fun p:P => fun _ => q p.val) x *
      F (xaR I P x)) =
      ∑ S,xak
        (fun _:I => fun R:P.powerset => xaf P q R.val) S*F S:=by
  rw [← (xaR I P).sum_comp]
  apply sum_congr rfl
  intro x _
  rw [xhK]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
abbrev xaD (B M:ℕ):=xaa B → (univ:Finset (Fin M)).powerset
noncomputable def xaZ {B M:ℕ} (H:xaD B M)
    (i:Fin M):Finset ℕ:=
  (xaR univ (xaa B) H ⟨i,mem_univ _⟩).val
theorem xfJ {B M:ℕ} (H:xaD B M)
    (p:xaa B) (i:Fin M) :
    p.val ∈ xaZ H i ↔ i ∈ (H p).val:=
  xhL univ (xaa B) H ⟨i,mem_univ _⟩ p
theorem xnX {B M:ℕ} (H:xaD B M)
    (p:xaa B) :
    H p = xbD M ↔ ¬ ∃ i,p.val ∈ xaZ H i:=by
  constructor
  · intro h ⟨i,hi⟩
    have hh:=(xfJ H p i).mp hi
    rw [h] at hh
    simp [xbD] at hh
  · intro h
    apply Subtype.ext
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact h ⟨i,(xfJ H p i).mpr hi⟩
noncomputable def xdU {B M:ℕ}
    (I:Finset (xac M)) (H:xaD B M)
    (r : ∀ p:xaa B,ZMod p.val):xaa B → I.powerset:=
  fun p => @xaY M I p.val
    ⟨xao B p.val p.property⟩ (H p) (r p)
theorem xnu {B M:ℕ}
    (I:Finset (xac M)) (H:xaD B M)
    (p:xaa B) [NeZero p.val] (hp:M < p.val) (R:I.powerset) :
    xaU (xbs (xas M p.val) (H p))
      (@xaY M I p.val ⟨xao B p.val p.property⟩ (H p)) R =
      @xcj M I (xaZ H) p.val
        ⟨xao B p.val p.property⟩ R:=by
  let:Fact p.val.Prime:=⟨xao B p.val p.property⟩
  rw [xhA I hp]
  have he:=xnX H p
  unfold xcj
  by_cases hh:H p = xbD M
  · simp only [hh,ite_true,he.mp hh,ite_false]
  · have hn : ∃ i,p.val ∈ xaZ H i:=by simpa only [he,not_not] using hh
    simp only [hh,ite_false,hn,ite_true]
theorem xnz {B M:ℕ}
    [∀ p:xaa B,NeZero p.val]
    (hlarge : ∀ p ∈ xaa B,M < p)
    (I:xaD B M → Finset (xac M))
    (F:(H:xaD B M) → (xaa B → (I H).powerset) → ℝ) :
    (∑ r : ∀ p:xaa B,ZMod p.val,
      xak (fun (p:xaa B) (_:ZMod p.val) => 1/(p.val:ℝ)) r *
        F (fun p => xas M p.val (r p))
          (xdU (I (fun p => xas M p.val (r p)))
            (fun p => xas M p.val (r p)) r)) =
    ∑ H:xaD B M,
      xcX univ (fun p:xaa B => fun _:Fin M => 1/(p.val:ℝ)) H *
        ∑ R,xck B (I H) (xaZ H) R*F H R:=by
  have hinner (H:xaD B M) :
      (∑ r,xak
        (fun p:xaa B => xbs (xas M p.val) (H p)) r *
          F H (xdU (I H) H r)) =
      ∑ R,xck B (I H) (xaZ H) R*F H R:=by
    let a:=fun p:xaa B => xbs (xas M p.val) (H p)
    let f:=fun p:xaa B => @xaY M (I H) p.val
      ⟨xao B p.val p.property⟩ (H p)
    have hmass:xak (fun p => xaU (a p) (f p)) =
        xck B (I H) (xaZ H):=by
      funext R
      apply prod_congr rfl
      intro p _
      exact xnu (I H) H p (hlarge p.val p.property) (R p)
    have ht:=xfy a f (fun R => (F H R:ℂ))
    rw [hmass] at ht
    exact_mod_cast ht.symm
  have hm (H:xaD B M) :
      xak (fun p:xaa B => xcS (xas M p.val)) H =
        xcX univ (fun p:xaa B => fun _:Fin M => 1/(p.val:ℝ)) H:=by
    apply prod_congr rfl
    intro p _
    exact xjt M p.val (hlarge p.val p.property) (H p)
  have hd:=xik
    (fun p:xaa B => xas M p.val)
    (fun H r => F H (xdU (I H) H r))
  simp only [ZMod.card] at hd
  rw [hd]
  apply sum_congr rfl
  intro H _
  rw [hm H,hinner H]
noncomputable def xbB (B M u:ℕ):xaD B M:=
  fun p => xas M p.val (u:ZMod p.val)
theorem xfI (B M u:ℕ) (i:Fin M) :
    xaZ (xbB B M u) i =
      xag B (u+(i.val+1)):=by
  ext p
  by_cases hp:p ∈ xaa B
  · have hs:=xfJ (xbB B M u) ⟨p,hp⟩ i
    rw [hs]
    change i ∈ (xas M p (u:ZMod p)).val ↔ _
    rw [xgp]
    simp [xag,hp]
  · have hs:p ∉ xaZ (xbB B M u) i:=by
      intro h
      exact hp (mem_powerset.mp
        (xaR univ (xaa B) (xbB B M u)
          ⟨i,mem_univ _⟩).property h)
    simp [hs,xag,hp]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset PublishedInputs
open Classical in
theorem xmR {ι:Type*} [Fintype ι] [DecidableEq ι]
    (B N:ℕ) (hN:0 < N) (n:ι → ℕ) :
    xaj (xal (fun _:ι => xam B))
      (fun S => ∃ s,N ≤ n s ∧ xbz (n s) (S s).val) ≤
        (Fintype.card ι:ℝ)/(N:ℝ):=by
  let w:=xal (fun _:ι => xam B)
  have hNr:(0:ℝ) < N:=by exact_mod_cast hN
  have hs (s:ι):xaj w
      (fun S => N ≤ n s ∧ xbz (n s) (S s).val) ≤ 1/(N:ℝ):=by
    by_cases hn:N ≤ n s
    · simp only [hn,true_and]
      rw [xbK]
      change xad (xal (fun _:ι => xam B))
        (fun S => if xbz (n s) (S s).val then 1 else 0) ≤ _
      rw [xfc _ (fun _ => xcC B) s
        (fun R => if xbz (n s) R.val then 1 else 0),
        ← xbK]
      exact xmL hNr (by exact_mod_cast hn)
    · simp only [hn,false_and,xaj,ite_false,sum_const_zero]
      exact one_div_nonneg.mpr hNr.le
  calc
    _ ≤ ∑ s:ι,xaj w
        (fun S => N ≤ n s ∧ xbz (n s) (S s).val):=
      xdB w
        (xbW _ (fun _ => xbv B)) _
    _ ≤ ∑ _s:ι,1/(N:ℝ):=sum_le_sum (fun s _ => hs s)
    _ = _:=by simp [div_eq_mul_inv]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset PublishedInputs
open Classical in
noncomputable def xdn (B L:ℕ) (τ C:ℝ) (S R:Finset ℕ) :
    Finset (Finset ℕ × Finset ℕ):=
  (xau B L τ C S).product (xau B L τ C R)
def xee {M:ℕ} (T:ℕ) (e:xac M)
    (S:Fin M → Finset ℕ):Prop:=
  ∃ s:Fin M,s ≠ e.1.1 ∧ s ≠ e.1.2 ∧
    T*xae e ≤ (xaT e s).natAbs ∧
    xbz (xaT e s).natAbs (S s)
def xde (B L T H M:ℕ) (τ C:ℝ) (i k:Fin M)
    (S:Fin M → Finset ℕ):Prop:=
  ∃ ab ∈ xdn B L τ C (S i) (S k),
    xaq B L T H τ C ((i,k),ab) ∧
    xee T ((i,k),ab) S
theorem xll {B L T H M:ℕ} {τ C:ℝ}
    {S:Fin M → Finset ℕ} {e f:xac M}
    (he:e ∈ xai B L T H M τ C S)
    (hf:f ∈ xai B L T H M τ C S)
    (hp:e.1 ≠ f.1) (hr:xbt e = xbt f) :
    xde B L T H M τ C e.1.1 e.1.2 S:=by
  have hw:=xlk he hf hp hr
  obtain ⟨hs,ha⟩:=xaW.mp he
  refine ⟨e.2,?_,?_,?_⟩
  · simpa only [xdn,Finset.product_eq_sprod,mem_product] using hs
  · exact ha
  · obtain ⟨s,hi,hk,havail,hlarge⟩:=hw
    exact ⟨s,hi,hk,hlarge,havail⟩
open Classical in
theorem xoK {B T M:ℕ} (e:xac M)
    (a:({e.1.1,e.1.2} : Finset (Fin M)) → (xaa B).powerset)
    (b : {s:Fin M // s ∉ ({e.1.1,e.1.2} : Finset (Fin M))} → (xaa B).powerset) :
    xee T e (fun i => (xaA {e.1.1,e.1.2} a b i).val) ↔
      ∃ s : {s:Fin M // s ∉ ({e.1.1,e.1.2} : Finset (Fin M))},
        T*xae e ≤ (xaT e s.val).natAbs ∧
        xbz (xaT e s.val).natAbs (b s).val:=by
  constructor
  · rintro ⟨s,hi,hk,hlarge,havail⟩
    have hs:s ∉ ({e.1.1,e.1.2} : Finset (Fin M)):=by simp only [mem_insert,mem_singleton]; tauto
    refine ⟨⟨s,hs⟩,hlarge,?_⟩
    simpa only [xaA,dif_neg hs] using havail
  · rintro ⟨s,hlarge,havail⟩
    have hs:s.val ≠ e.1.1 ∧ s.val ≠ e.1.2:=by simpa only [mem_insert,mem_singleton,not_or] using s.property
    refine ⟨s.val,hs.1,hs.2,hlarge,?_⟩
    simpa only [xaA,dif_neg s.property] using havail
open Classical in
theorem xoL {B L T H M:ℕ} {τ C:ℝ}
    (hT:0 < T) {e:xac M}
    (he:xaq B L T H τ C e)
    (a:({e.1.1,e.1.2} : Finset (Fin M)) → (xaa B).powerset) :
    xaj
      (xal (fun _ : {s:Fin M // s ∉ ({e.1.1,e.1.2} : Finset (Fin M))} =>
        xam B))
      (fun b => xee T e
        (fun i => (xaA {e.1.1,e.1.2} a b i).val)) ≤
      (M:ℝ)/((T:ℝ)*Real.exp B):=by
  let I:Finset (Fin M):={e.1.1,e.1.2}
  have hN:0 < T*xae e:=Nat.mul_pos hT he.2.2.2.1
  have hq:(0:ℝ) < (T:ℝ)*xae e:=by exact_mod_cast hN
  have hbig:(T:ℝ)*Real.exp B ≤ (T:ℝ)*xae e:=
    mul_le_mul_of_nonneg_left (xdg he).1 (Nat.cast_nonneg T)
  have hevent:(fun b => xee T e (fun i => (xaA I a b i).val)) =
      (fun b => ∃ s : {s:Fin M // s ∉ I},
        T*xae e ≤ (xaT e s.val).natAbs ∧
        xbz (xaT e s.val).natAbs (b s).val):=by
    funext b
    exact propext (xoK e a b)
  rw [hevent]
  calc
    _ ≤ (Fintype.card {s:Fin M // s ∉ I} : ℝ)/(T*xae e:ℕ):=
      xmR (ι:={s:Fin M // s ∉ I})
        B (T*xae e) hN (fun s => (xaT e s.val).natAbs)
    _ ≤ (M:ℝ)/((T:ℝ)*xae e):=by
      push_cast
      apply div_le_div_of_nonneg_right _ hq.le
      exact_mod_cast (show Fintype.card {s:Fin M // s ∉ I} ≤ M from by
        simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun s:Fin M => s ∉ I))
    _ ≤ _:=div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity) hbig
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology
theorem xnJ {L:ℕ} (hL:1 ≤ L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M:ℕ),0 < T → ∀ (i k:Fin M),
      ∀ a:({i,k} : Finset (Fin M)) → (xaa B).powerset,
      xaj (xal
        (fun _ : {s:Fin M // s ∉ ({i,k} : Finset (Fin M))} => xam B))
        (fun b => xde B L T H M τ C i k
          (fun s => (xaA {i,k} a b s).val)) ≤
        (B:ℝ)^2*(M:ℝ)/((T:ℝ)*Real.exp B):=by
  classical
  filter_upwards [xfu hL hτ hτsmall] with B hcard
  intro C T H M hT i k a
  let I:Finset (Fin M):={i,k}
  let S₁:=(a ⟨i,by simp⟩).val
  let S₂:=(a ⟨k,by simp⟩).val
  let J:=xdn B L τ C S₁ S₂
  let w:=xal (fun _ : {s:Fin M // s ∉ I} => xam B)
  let Z:=(M:ℝ)/((T:ℝ)*Real.exp B)
  have hZ:0 ≤ Z:=by dsimp [Z]; positivity
  have hJ:(J.card:ℝ) ≤ (B:ℝ)^2:=by
    have hn:J.card ≤ B*B:=by
      dsimp [J,xdn]
      rw [card_product]
      exact Nat.mul_le_mul (hcard C S₁) (hcard C S₂)
    simpa only [pow_two] using (show (J.card:ℝ) ≤ (B:ℝ)*B by exact_mod_cast hn)
  have hmerge₁ (b : {s:Fin M // s ∉ I} → (xaa B).powerset) :
      (xaA I a b i).val = S₁:=by simp [xaA,I,S₁]
  have hmerge₂ (b : {s:Fin M // s ∉ I} → (xaa B).powerset) :
      (xaA I a b k).val = S₂:=by simp [xaA,I,S₂]
  let E:=fun (ab:Finset ℕ × Finset ℕ) (b : {s:Fin M // s ∉ I} → (xaa B).powerset) =>
    xaq B L T H τ C ((i,k),ab) ∧
      xee T ((i,k),ab) (fun s => (xaA I a b s).val)
  have hprob (ab:Finset ℕ × Finset ℕ):xaj w (E ab) ≤ Z:=by
    by_cases he:xaq B L T H τ C ((i,k),ab)
    · simpa only [E,he,true_and] using xoL hT he a
    · simpa only [E,he,false_and,xaj,ite_false,sum_const_zero] using hZ
  have hevent:(fun b => xde B L T H M τ C i k
      (fun s => (xaA I a b s).val)) = (fun b => ∃ ab ∈ J,E ab b):=by
    funext b
    simp only [xde,hmerge₁,hmerge₂,J,E]
  rw [hevent]
  calc
    _ ≤ ∑ ab ∈ J,xaj w (E ab):=xdm w
      (xbW _ (fun _ => xbv B)) J E
    _ ≤ ∑ _ab ∈ J,Z:=sum_le_sum (fun ab _ => hprob ab)
    _ = (J.card:ℝ)*Z:=by simp
    _ ≤ (B:ℝ)^2*Z:=mul_le_mul_of_nonneg_right hJ hZ
    _ = _:=by dsimp [Z]; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset PublishedInputs
open Classical in
theorem xig
    {ι Ω:Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (p:ι → Ω → ℝ) (hp : ∀ i x,0 ≤ p i x)
    (hpone : ∀ i,∑ x,p i x = 1) (I:Finset ι)
    (E:(ι → Ω) → Prop) {K:ℝ}
    (hK : ∀ a:I → Ω,
      xaj (xal (fun i : {i:ι // i ∉ I} => p i.val))
        (fun b => E (xaA I a b)) ≤ K) :
    xaj (xal p) E ≤ K:=by
  rw [xbK,xpA p I]
  calc
    _ ≤ xad (xal (fun i:I => p i.val)) (fun _ => K):=by
      apply xbJ _
        (xbW (fun i:I => p i.val) (fun i => hp i.val))
      intro a
      simpa only [← xbK] using hK a
    _ = K:=xbT _
      (xfb (fun i:I => p i.val) (fun i => hpone i.val)) K
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology
def xcJ (B L T H M:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ):Prop:=
  ∃ e ∈ xai B L T H M τ C S,
    ∃ f ∈ xai B L T H M τ C S,
      e ≠ f ∧ xbt e = xbt f
open Classical in
theorem xoM {B L T H M:ℕ} {τ C:ℝ}
    {S:Fin M → Finset ℕ} (hS : ∀ i,S i ⊆ xaa B)
    (h:xcJ B L T H M τ C S) :
    ∃ ik:Fin M × Fin M,xde B L T H M τ C ik.1 ik.2 S:=by
  obtain ⟨e,he,f,hf,hne,hr⟩:=h
  have hp:e.1 ≠ f.1:=fun hp => hne (xjp hS he hf hp hr)
  exact ⟨e.1,xll he hf hp hr⟩
open Classical in
theorem xnK {L:ℕ} (hL:1 ≤ L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M:ℕ),0 < T → ∀ (i k:Fin M),
      xaj (xal (fun _:Fin M => xam B))
        (fun S => xde B L T H M τ C i k (fun s => (S s).val)) ≤
        (B:ℝ)^2*(M:ℝ)/((T:ℝ)*Real.exp B):=by
  filter_upwards [xnJ hL hτ hτsmall] with B hB
  intro C T H M hT i k
  apply xig _
    (fun _ => xbv B)
    (fun _ => xcC B) {i,k}
  exact hB C T H M hT i k
open Classical in
theorem xoN {L:ℕ} (hL:1 ≤ L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M:ℕ),0 < T →
      xaj (xal (fun _:Fin M => xam B))
        (fun S => xcJ B L T H M τ C (fun s => (S s).val)) ≤
        (M:ℝ)^3*(B:ℝ)^2/((T:ℝ)*Real.exp B):=by
  filter_upwards [xnK hL hτ hτsmall] with B hB
  intro C T H M hT
  let w:=xal (fun _:Fin M => xam B)
  have hw : ∀ S,0 ≤ w S:=xbW _ (fun _ => xbv B)
  calc
    _ ≤ xaj w (fun S => ∃ ik:Fin M × Fin M,
        xde B L T H M τ C ik.1 ik.2 (fun s => (S s).val)):=by
      apply xhb w hw
      intro S hS
      exact xoM (fun i => mem_powerset.mp (S i).property) hS
    _ ≤ ∑ ik:Fin M × Fin M,xaj w
        (fun S => xde B L T H M τ C ik.1 ik.2 (fun s => (S s).val)):=
      xdB w hw _
    _ ≤ ∑ _ik:Fin M × Fin M,(B:ℝ)^2*(M:ℝ)/((T:ℝ)*Real.exp B):=
      sum_le_sum (fun ik _ => hB C T H M hT ik.1 ik.2)
    _ = _:=by simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset PublishedInputs
def xcu {M:ℕ} (B:ℕ) (e:xac M)
    (S:Fin M → Finset ℕ):Prop:=
  ∃ s:Fin M,s ≠ e.1.1 ∧ s ≠ e.1.2 ∧
    ∃ p ∈ xcb B e s,p ∈ S s
open Classical in
theorem xmx {B M:ℕ} (e:xac M)
    (a:({e.1.1,e.1.2} : Finset (Fin M)) → (xaa B).powerset)
    (b : {s:Fin M // s ∉ ({e.1.1,e.1.2} : Finset (Fin M))} → (xaa B).powerset) :
    xcu B e (fun i => (xaA {e.1.1,e.1.2} a b i).val) ↔
      ∃ s : {s:Fin M // s ∉ ({e.1.1,e.1.2} : Finset (Fin M))},
        ∃ p ∈ xcb B e s.val,p ∈ (b s).val:=by
  constructor
  · rintro ⟨s,hi,hk,p,hp,hS⟩
    have hs:s ∉ ({e.1.1,e.1.2} : Finset (Fin M)):=by
      simp only [mem_insert,mem_singleton]; tauto
    refine ⟨⟨s,hs⟩,p,hp,?_⟩
    simpa only [xaA,dif_neg hs] using hS
  · rintro ⟨s,p,hp,hS⟩
    have hs:s.val ≠ e.1.1 ∧ s.val ≠ e.1.2:=by
      simpa only [mem_insert,mem_singleton,not_or] using s.property
    refine ⟨s.val,hs.1,hs.2,p,hp,?_⟩
    simpa only [xaA,dif_neg s.property] using hS
open Classical in
theorem xmy {B L T H M:ℕ} {τ C:ℝ}
    (hB:2 ≤ B) (hT:(T:ℝ) ≤ Real.exp B) (hM:(M:ℝ) ≤ Real.exp B)
    (hP:0 < xab B) {e:xac M}
    (he:xaq B L T H τ C e)
    (a:({e.1.1,e.1.2} : Finset (Fin M)) → (xaa B).powerset) :
    xaj
      (xal (fun _ : {s:Fin M // s ∉ ({e.1.1,e.1.2} : Finset (Fin M))} =>
        xam B))
      (fun b => xcu B e
        (fun i => (xaA {e.1.1,e.1.2} a b i).val)) ≤
      (M:ℝ)*(5*(B:ℝ)/(Real.log 2*xab B)):=by
  classical
  let I:Finset (Fin M):={e.1.1,e.1.2}
  let w:=xal (fun _ : {s:Fin M // s ∉ I} => xam B)
  let D:=5*(B:ℝ)/(Real.log 2*xab B)
  have hD:0 ≤ D:=by dsimp [D]; positivity
  have hs (s : {s:Fin M // s ∉ I}):xaj w
      (fun b => ∃ p ∈ xcb B e s.val,p ∈ (b s).val) ≤ D:=by
    have hm:=xfc
      (fun _ : {s:Fin M // s ∉ I} => xam B)
      (fun _ => xcC B) s
      (fun R => if ∃ p ∈ xcb B e s.val,p ∈ R.val then 1 else 0)
    have hh:=hm.le.trans (xkD hB hT hM hP he s.val)
    rw [xbK]
    convert! hh using 1
    apply congrArg (xad w)
    funext b
    split_ifs <;> rfl
  have hevent:(fun b => xcu B e
      (fun i => (xaA I a b i).val)) =
      (fun b => ∃ s : {s:Fin M // s ∉ I},
        ∃ p ∈ xcb B e s.val,p ∈ (b s).val):=by
    funext b
    exact propext (xmx e a b)
  rw [hevent]
  calc
    _ ≤ ∑ s : {s:Fin M // s ∉ I},xaj w
        (fun b => ∃ p ∈ xcb B e s.val,p ∈ (b s).val):=
      xdB w
        (xbW _ (fun _ => xbv B)) _
    _ ≤ ∑ _s : {s:Fin M // s ∉ I},D:=sum_le_sum (fun s _ => hs s)
    _ = (Fintype.card {s:Fin M // s ∉ I} : ℝ)*D:=by simp
    _ ≤ (M:ℝ)*D:=by
      apply mul_le_mul_of_nonneg_right _ hD
      exact_mod_cast (show Fintype.card {s:Fin M // s ∉ I} ≤ M from by
        simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun s:Fin M => s ∉ I))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xgG {M:ℕ} (e:xac M) :
    xaT e e.1.1 = (xah e:ℤ):=by
  simp [xaT]
theorem xgF {B L T H M:ℕ} {τ C:ℝ}
    {e:xac M} (he:xaq B L T H τ C e) :
    xaT e e.1.2 = (xan e:ℤ):=by
  have hi:e.1.1.val ≤ e.1.2.val:=(show e.1.1.val < e.1.2.val from he.1).le
  have hlag:(xaP e:ℤ) = (e.1.2.val:ℤ)-e.1.1.val:=by
    unfold xaP
    exact Int.ofNat_sub hi
  have hco:(xan e:ℤ) = xah e+
      (xaP e:ℤ)*xae e:=by
    exact_mod_cast he.2.2.2.2.1
  rw [hlag] at hco
  exact hco.symm
theorem xkF {B L T H M p u:ℕ} {τ C:ℝ}
    [Fact p.Prime] {e:xac M}
    (he:xaq B L T H τ C e) (hp:p ∈ xaa B)
    (ha : ¬ p ∣ xan e) (hb : ¬ p ∣ xah e)
    (hc : ¬ p ∣ xae e)
    (hno : ¬ xcu B e (fun i => xag B (u+(i.val+1))))
    (hocc:xas M p (u:ZMod p) ≠ xbD M) :
    (u:ZMod p) ≠ xbu p e:=by
  intro hroot
  have hnonempty:(xas M p (u:ZMod p)).val.Nonempty:=by
    apply nonempty_iff_ne_empty.mpr
    intro h
    exact hocc (Subtype.ext h)
  obtain ⟨s,hs⟩:=hnonempty
  have hsite:xaJ M p s = (u:ZMod p):=(mem_filter.mp hs).2
  have hd:=xgB e s hc (hroot.symm.trans hsite.symm)
  by_cases hslo:s = e.1.1
  · subst s
    rw [xgG,Int.natAbs_natCast] at hd
    exact hb hd
  by_cases hshi:s = e.1.2
  · subst s
    rw [xgF he,Int.natAbs_natCast] at hd
    exact ha hd
  apply hno
  refine ⟨s,hslo,hshi,p,mem_filter.mpr ⟨hp,hd⟩,?_⟩
  exact mem_filter.mpr ⟨hp,(xgp M p u s).mp hs⟩
theorem xiW {B L T H M p u m:ℕ} {τ C:ℝ}
    [Fact p.Prime] (I:Finset (xac M))
    {e:xac M} (heI:e ∈ I)
    (he:xaq B L T H τ C e) (hp:p ∈ xaa B)
    (heq:xan e*xah e*m+xah e =
      xae e*(u+(e.1.1.val+1)))
    (ha : ¬ p ∣ xan e) (hb : ¬ p ∣ xah e)
    (hc : ¬ p ∣ xae e)
    (hno : ¬ xcu B e (fun i => xag B (u+(i.val+1)))) :
    p ∣ m ↔ e ∈ (xaY I p
      (xas M p (u:ZMod p)) (u:ZMod p)).val:=by
  have hr:=xkC e heq ha hb hc
  by_cases hocc:xas M p (u:ZMod p) = xbD M
  · simp only [xaY,hocc,ite_true,xbU,rootHitSet,
      mem_filter,heI,true_and]
    exact hr.trans eq_comm
  · have hn:=xkF he hp ha hb hc hno hocc
    have hm : ¬ p ∣ m:=fun h => hn (hr.mp h)
    simp [xaY,hocc,hm]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xbq {M:ℕ} (B:ℕ)
    (e:xac M):Finset ℕ:=
  xbf B (xah e:ℤ) ∪
    xbf B (xan e:ℤ) ∪
    xbf B (xae e:ℤ)
theorem xeS {B M p:ℕ} (e:xac M) :
    p ∈ xbq B e ↔ p ∈ xaa B ∧
      (p ∣ xah e ∨ p ∣ xan e ∨ p ∣ xae e):=by
  simp only [xbq,xbf,mem_union,mem_filter,
    Int.natAbs_natCast]
  tauto
theorem xgw {B L T H M:ℕ} {τ C:ℝ}
    (hB:2 ≤ B) (hT:(T:ℝ) ≤ Real.exp B) (hM:(M:ℝ) ≤ Real.exp B)
    (hP:0 < xab B) {e:xac M}
    (he:xaq B L T H τ C e) :
    (∑ p ∈ xbq B e,1/(p:ℝ)) ≤
      12*(B:ℝ)/(Real.log 2*xab B):=by
  have hl:(∑ p ∈ xbf B (xah e:ℤ),1/(p:ℝ)) ≤
      5*(B:ℝ)/(Real.log 2*xab B):=by
    have hh:=xdL (xen hB he e.1.1)
      (xeO hB hT hM he e.1.1) hP
    simpa only [xgG] using hh
  have hh:(∑ p ∈ xbf B (xan e:ℤ),1/(p:ℝ)) ≤
      5*(B:ℝ)/(Real.log 2*xab B):=by
    have hh:=xdL (xen hB he e.1.2)
      (xeO hB hT hM he e.1.2) hP
    simpa only [xgF he] using hh
  have hc:(∑ p ∈ xbf B (xae e:ℤ),1/(p:ℝ)) ≤
      2*(B:ℝ)/(Real.log 2*xab B):=by
    apply xdL (by exact_mod_cast he.2.2.2.1.ne') _ hP
    simpa only [Int.natAbs_natCast] using (xdg he).2
  unfold xbq
  calc
    _ ≤ ((∑ p ∈ xbf B (xah e:ℤ),1/(p:ℝ))+
        ∑ p ∈ xbf B (xan e:ℤ),1/(p:ℝ))+
        ∑ p ∈ xbf B (xae e:ℤ),1/(p:ℝ):=
      (xeA _ _ (fun p:ℕ => 1/(p:ℝ)) (fun _ => by positivity)).trans
        (add_le_add (xeA _ _ (fun p:ℕ => 1/(p:ℝ))
          (fun _ => by positivity)) le_rfl)
    _ ≤ 5*(B:ℝ)/(Real.log 2*xab B)+
        5*(B:ℝ)/(Real.log 2*xab B)+
        2*(B:ℝ)/(Real.log 2*xab B):=add_le_add (add_le_add hl hh) hc
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset PublishedInputs Classical
theorem xmk {ι:Type*} [Fintype ι] [DecidableEq ι]
    {Ω:ι → Type*} [∀ i,Fintype (Ω i)]
    (p f : ∀ i,Ω i → ℝ) :
    xad (xak p) (fun x => ∏ i,f i (x i)) =
      ∏ i,xad (p i) (f i):=by
  simp only [xad,xak,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => p i x*f i x)).symm
theorem xhd {ι:Type*} [Fintype ι] [DecidableEq ι]
    {Ω:ι → Type*} [∀ i,Fintype (Ω i)]
    (p : ∀ i,Ω i → ℝ) (hp : ∀ i,∑ x,p i x = 1)
    (i:ι) (f:Ω i → ℝ) :
    xad (xak p) (fun x => f (x i)) =
      xad (p i) f:=by
  let g : ∀ j,Ω j → ℝ:=fun j x => if h:j = i then f (h ▸ x) else 1
  have hl (x : ∀ j,Ω j):(∏ j,g j (x j)) = f (x i):=by
    rw [prod_eq_single i]
    · simp [g]
    · intro j _ hji; simp [g,hji]
    · simp
  have hr:(∏ j,xad (p j) (g j)) = xad (p i) f:=by
    rw [prod_eq_single i]
    · simp [g]
    · intro j _ hji; simp [g,hji,xad,hp]
    · simp
  simpa only [hl,hr] using xmk p g
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xok {p:ℕ} (hp:p ≠ 0) {z c t:ℤ}
    (hz:(p:ℤ) ∣ z) :
    (p:ℤ)^2 ∣ z+(p:ℤ)*c*t ↔ (p:ℤ) ∣ z/p+c*t:=by
  obtain ⟨k,rfl⟩:=hz
  have hp0:(p:ℤ) ≠ 0:=by exact_mod_cast hp
  rw [Int.mul_ediv_cancel_left _ hp0,pow_two]
  have he:(p:ℤ)*k+(p:ℤ)*c*t = (p:ℤ)*(k+c*t):=by ring
  rw [he,Int.mul_dvd_mul_iff_left hp0]
noncomputable def xho (p:ℕ) [Fact p.Prime] (z c:ℤ):ZMod p:=
  -(z/p:ℤ)/(c:ZMod p)
theorem xop {p:ℕ} [Fact p.Prime] {z c:ℤ}
    (hz:(p:ℤ) ∣ z) (hc : ¬ (p:ℤ) ∣ c) (t:ZMod p) :
    ((p:ℤ)^2 ∣ z+(p:ℤ)*c*(t.val:ℤ)) ↔ t = xho p z c:=by
  rw [xok (Fact.out:p.Prime).ne_zero hz]
  have hc0:(c:ZMod p) ≠ 0:=
    fun h => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,xho,eq_div_iff hc0]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  constructor <;> intro h <;> linear_combination h
theorem xon {p:ℕ} [Fact p.Prime] {z c:ℤ}
    (hz:(p:ℤ) ∣ z) (hc : ¬ (p:ℤ) ∣ c) :
    (∑ t:ZMod p,if (p:ℤ)^2 ∣ z+(p:ℤ)*c*(t.val:ℤ)
      then (1:ℝ) else 0)/(p:ℝ) = 1/(p:ℝ):=by
  simp_rw [xop hz hc]
  simp
theorem xoo {p:ℕ} [Fact p.Prime] (z c:ℤ)
    (hc : ¬ (p:ℤ) ∣ c) :
    (∑ t:ZMod p,if (p:ℤ)^2 ∣ z+(p:ℤ)*c*(t.val:ℤ)
      then (1:ℝ) else 0)/(p:ℝ) ≤ 1/(p:ℝ):=by
  by_cases hz:(p:ℤ) ∣ z
  · exact (xon hz hc).le
  · have hn (t:ZMod p) : ¬ (p:ℤ)^2 ∣ z+(p:ℤ)*c*(t.val:ℤ):=by
      intro h
      have hpz:(p:ℤ) ∣ z+(p:ℤ)*c*(t.val:ℤ):=
        (dvd_pow_self _ (by omega:2 ≠ 0)).trans h
      have hpt:(p:ℤ) ∣ (p:ℤ)*c*(t.val:ℤ):=by
        exact ⟨c*(t.val:ℤ),by ring⟩
      exact hz (by simpa using dvd_sub hpz hpt)
    simp only [hn,ite_false,sum_const_zero,zero_div]
    positivity
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset PublishedInputs Classical
noncomputable def xaQ (B:ℕ) [∀ p:xaa B,NeZero p.val]
    (t : ∀ p:xaa B,ZMod p.val):ℝ:=
  xak (fun (p:xaa B) (_:ZMod p.val) => 1/(p.val:ℝ)) t
theorem xhH (B:ℕ) [∀ p:xaa B,NeZero p.val]
    (t : ∀ p:xaa B,ZMod p.val):0 ≤ xaQ B t:=
  xdC _ (fun _ _ => by positivity) t
theorem xoe {B:ℕ} [∀ p:xaa B,NeZero p.val]
    (p:xaa B) (z c:ℤ) (hc : ¬ (p.val:ℤ) ∣ c) :
    xaj (xaQ B) (fun t =>
      (p.val:ℤ)^2 ∣ z+(p.val:ℤ)*c*((t p).val:ℤ)) ≤ 1/(p.val:ℝ):=by
  let:Fact p.val.Prime:=⟨xao B p.val p.property⟩
  have hone (q:xaa B) :
      (∑ _t:ZMod q.val,1/(q.val:ℝ)) = 1:=by
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    have hq:(q.val:ℝ) ≠ 0:=by exact_mod_cast (NeZero.ne q.val)
    field_simp
  let f:=fun t:ZMod p.val =>
    if (p.val:ℤ)^2 ∣ z+(p.val:ℤ)*c*(t.val:ℤ) then (1:ℝ) else 0
  have hb:xad (fun _:ZMod p.val => 1/(p.val:ℝ)) f ≤ 1/(p.val:ℝ):=by
    have h:=xoo z c hc
    convert! h using 1
    simp only [xad,f,mul_ite,mul_one,mul_zero,sum_div,ite_div,zero_div]
  have hh:=(xhd _ hone p f).trans_le hb
  rw [xbK]
  convert! hh using 1
  apply congrArg (xad (xaQ B))
  funext t
  dsimp only [f]
  split_ifs <;> rfl
noncomputable def xdh {M:ℕ} (B:ℕ) (e:xac M)
    (r t : ∀ p:xaa B,ZMod p.val) (p:ℕ):Prop:=
  if hp:p ∈ xaa B then
    p ∣ xah e*xan e ∧
    (p:ℤ)^2 ∣ (xae e:ℤ)*
      ((r ⟨p,hp⟩).val+(p:ℤ)*(t ⟨p,hp⟩).val+(e.1.1.val+1))-xah e
  else False
theorem xle {B L T H M:ℕ} {τ C:ℝ}
    [∀ p:xaa B,NeZero p.val]
    {e:xac M} (he:xaq B L T H τ C e)
    (r : ∀ p:xaa B,ZMod p.val) {p:ℕ} (hp:p ∈ xaa B) :
    xaj (xaQ B) (fun t => xdh B e r t p) ≤ 1/(p:ℝ):=by
  by_cases hd:p ∣ xah e*xan e
  · have hcop:=he.2.2.2.2.2.2.1.mul_left he.2.2.2.2.2.2.2.1
    have hc : ¬ p ∣ xae e:=
      (xao B p hp).coprime_iff_not_dvd.mp (hcop.coprime_dvd_left hd)
    have hc' : ¬ (p:ℤ) ∣ (xae e:ℤ):=by exact_mod_cast hc
    have hh:=xoe (B:=B) ⟨p,hp⟩
      ((xae e:ℤ)*((r ⟨p,hp⟩).val+(e.1.1.val+1))-xah e)
      (xae e) hc'
    convert! hh using 1
    apply congrArg (xaj (xaQ B))
    funext t
    apply propext
    simp only [xdh,dif_pos hp,hd,true_and]
    ring_nf
  · have hz:xaj (xaQ B) (fun t => xdh B e r t p) = 0:=by
      simp [xdh,hp,hd,xaj]
    rw [hz]
    positivity
def xdH {M:ℕ} (B:ℕ) (I:Finset (xac M))
    (r t : ∀ p:xaa B,ZMod p.val):Prop:=
  ∃ e ∈ I,∃ p ∈ xbq B e,xdh B e r t p
theorem xld {B L T H M:ℕ} {τ C:ℝ}
    [∀ p:xaa B,NeZero p.val]
    (hB:2 ≤ B) (hT:(T:ℝ) ≤ Real.exp B) (hM:(M:ℝ) ≤ Real.exp B)
    (hP:0 < xab B) (I:Finset (xac M))
    (he : ∀ e ∈ I,xaq B L T H τ C e)
    (r : ∀ p:xaa B,ZMod p.val) :
    xaj (xaQ B) (xdH B I r) ≤
      12*(I.card:ℝ)*(B:ℝ)/(Real.log 2*xab B):=by
  have hw:=xhH B
  calc
    _ ≤ ∑ e ∈ I,xaj (xaQ B)
        (fun t => ∃ p ∈ xbq B e,xdh B e r t p):=
      xdm _ hw I _
    _ ≤ ∑ e ∈ I,∑ p ∈ xbq B e,
        xaj (xaQ B) (fun t => xdh B e r t p):=
      sum_le_sum (fun e _ => xdm _ hw _ _)
    _ ≤ ∑ e ∈ I,∑ p ∈ xbq B e,1/(p:ℝ):=by
      apply sum_le_sum
      intro e hei
      apply sum_le_sum
      intro p hp
      exact xle (he e hei) r ((xeS e).mp hp).1
    _ ≤ ∑ _e ∈ I,12*(B:ℝ)/(Real.log 2*xab B):=
      sum_le_sum (fun e hei => xgw hB hT hM hP (he e hei))
    _ = _:=by simp only [sum_const,nsmul_eq_mul]; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbw (p:ℕ) (x:ZMod (p^2)):ZMod p × ZMod p:=
  ((x.val:ZMod p),(x.val/p:ZMod p))
noncomputable def xew (p:ℕ) (x:ZMod p × ZMod p):ZMod (p^2):=
  (x.1.val+p*x.2.val:ℕ)
theorem xhI {p:ℕ} [NeZero p] (x:ZMod p × ZMod p) :
    xbw p (xew p x) = x:=by
  have hp:0 < p:=NeZero.pos p
  have hb:x.1.val+p*x.2.val < p^2:=by
    have h1:=x.1.val_lt
    have h2:=x.2.val_lt
    nlinarith
  unfold xbw xew
  rw [ZMod.val_natCast_of_lt hb]
  apply Prod.ext
  · simp
  · rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt x.1.val_lt,zero_add]
    exact ZMod.natCast_zmod_val _
theorem xhr {p:ℕ} [NeZero p] (x:ZMod (p^2)) :
    xew p (xbw p x) = x:=by
  have hp:0 < p:=NeZero.pos p
  have hq:x.val/p < p:=(Nat.div_lt_iff_lt_mul hp).mpr (by
    simpa only [pow_two] using x.val_lt)
  unfold xew xbw
  rw [ZMod.val_natCast,ZMod.val_natCast_of_lt hq,Nat.mod_add_div]
  exact ZMod.natCast_zmod_val _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
theorem xfH {p:ℕ} [NeZero p] (u:ℕ) :
    (xbw p (u:ZMod (p^2))).1 = (u:ZMod p):=by
  change (((u:ZMod (p^2)).val:ℕ):ZMod p) = (u:ZMod p)
  rw [ZMod.val_natCast,← ZMod.natCast_mod _ p,← ZMod.natCast_mod u p]
  congr 1
  exact Nat.mod_mod_of_dvd u (dvd_pow_self _ (by omega:2 ≠ 0))
theorem xol {p:ℕ} [NeZero p] (u:ℕ) (c b i:ℤ) :
    (p:ℤ)^2 ∣ c*((u:ℤ)+i)-b ↔
    (p:ℤ)^2 ∣ c*((xbw p (u:ZMod (p^2))).1.val+
      (p:ℤ)*(xbw p (u:ZMod (p^2))).2.val+i)-b:=by
  have he:=xhr (u:ZMod (p^2))
  change (((xbw p (u:ZMod (p^2))).1.val+
    p*(xbw p (u:ZMod (p^2))).2.val:ℕ):ZMod (p^2)) = (u:ZMod (p^2)) at he
  have hv:((c*((u:ℤ)+i)-b:ℤ):ZMod (p^2)) =
      ((c*((xbw p (u:ZMod (p^2))).1.val+
        (p:ℤ)*(xbw p (u:ZMod (p^2))).2.val+i)-b:ℤ):ZMod (p^2)):=by
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_natCast]
    have he':=he
    push_cast at he'
    conv_lhs => rw [← he']
  have hi (z:ℤ):(z:ZMod (p^2)) = 0 ↔ (p:ℤ)^2 ∣ z:=by
    have heq:((p^2:ℕ):ℤ) = (p:ℤ)^2:=by simp
    rw [← heq]
    exact ZMod.intCast_zmod_eq_zero_iff_dvd z (p^2)
  rw [← hi,← hi,hv]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
def xeC {M:ℕ} (B:ℕ) (I:Finset (xac M))
    (m:xac M → ℕ):Prop:=
  ∃ e ∈ I,∃ p ∈ xbq B e,p ∣ m e
noncomputable def xbc (B u:ℕ) : ∀ p:xaa B,ZMod p.val:=
  fun p => (xbw p.val (u:ZMod (p.val^2))).1
noncomputable def xeg (B u:ℕ) : ∀ p:xaa B,ZMod p.val:=
  fun p => (xbw p.val (u:ZMod (p.val^2))).2
theorem xiT {B L T H M u:ℕ} {τ C:ℝ}
    (I:Finset (xac M)) (m:xac M → ℕ)
    (he : ∀ e ∈ I,xaq B L T H τ C e)
    (heq : ∀ e ∈ I,xan e*xah e*m e+xah e =
      xae e*(u+(e.1.1.val+1)))
    (hhit:xeC B I m) :
    xdH B I (xbc B u) (xeg B u):=by
  obtain ⟨e,hei,p,hpc,hpm⟩:=hhit
  obtain ⟨hp,hl|hh|hc⟩:=(xeS e).mp hpc
  all_goals
    let:Fact p.Prime:=⟨xao B p hp⟩
    have hpcop:=he e hei
  case inr.inr =>
    have hpn : ¬ p ∣ xah e:=
      (xao B p hp).coprime_iff_not_dvd.mp
        (hpcop.2.2.2.2.2.2.1.symm.coprime_dvd_left hc)
    exact False.elim (xiJ (heq e hei) hpn hc hpm)
  all_goals
    have hab:p ∣ xah e*xan e:=by
      first | exact dvd_mul_of_dvd_left hl _ | exact dvd_mul_of_dvd_right hh _
    refine ⟨e,hei,p,hpc,?_⟩
    simp only [xdh,dif_pos hp]
    refine ⟨hab,?_⟩
    have hd:(p:ℤ)^2 ∣ (xae e:ℤ)*((u:ℤ)+(e.1.1.val+1))-xah e:=by
      have hm:p^2 ∣ xan e*xah e*m e:=by
        simpa only [pow_two,mul_comm (xah e) (xan e)] using Nat.mul_dvd_mul hab hpm
      have hm' : (p:ℤ)^2 ∣ (xan e:ℤ)*xah e*m e:=by exact_mod_cast hm
      have heq' : (xan e:ℤ)*xah e*m e+xah e =
          (xae e:ℤ)*((u:ℤ)+(e.1.1.val+1)):=by exact_mod_cast heq e hei
      have hz:(xae e:ℤ)*((u:ℤ)+(e.1.1.val+1))-xah e =
          (xan e:ℤ)*xah e*m e:=by linear_combination -heq'
      rwa [hz]
    exact (xol u (xae e) (xah e) (e.1.1.val+1)).mp hd
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xdK {M:ℕ} (I:Finset (xac M))
    (p:ℕ) (m:xac M → ℕ):I.powerset:=
  ⟨I.filter (fun e => p ∣ m e),mem_powerset.mpr (filter_subset _ _)⟩
noncomputable def xeB {M:ℕ} (B:ℕ)
    (I:Finset (xac M)) (p:ℕ) [Fact p.Prime]
    (H:(univ:Finset (Fin M)).powerset) (r:ZMod p):I.powerset:=
  ⟨(xaY I p H r).val.filter (fun e => p ∉ xbq B e),
    mem_powerset.mpr ((filter_subset _ _).trans (mem_powerset.mp (xaY I p H r).property))⟩
theorem xiS {B L T H M p u:ℕ} {τ C:ℝ}
    [Fact p.Prime] (I:Finset (xac M))
    (m:xac M → ℕ) (hp:p ∈ xaa B)
    (he : ∀ e ∈ I,xaq B L T H τ C e)
    (heq : ∀ e ∈ I,xan e*xah e*m e+xah e =
      xae e*(u+(e.1.1.val+1)))
    (hforce : ∀ e ∈ I,¬ xcu B e
      (fun i => xag B (u+(i.val+1))))
    (hcoeff : ∀ e ∈ I,p ∈ xbq B e → ¬ p ∣ m e) :
    xdK I p m = xeB B I p
      (xas M p (u:ZMod p)) (u:ZMod p):=by
  apply Subtype.ext
  ext e
  by_cases hei:e ∈ I
  · by_cases hc:p ∈ xbq B e
    · have hn:=hcoeff e hei hc
      simp [xdK,xeB,hei,hc,hn]
    · have hn : ¬ p ∣ xah e ∧ ¬ p ∣ xan e ∧ ¬ p ∣ xae e:=by
        have hh : ¬ (p ∣ xah e ∨ p ∣ xan e ∨ p ∣ xae e):=
          fun h => hc ((xeS e).mpr ⟨hp,h⟩)
        tauto
      have hr:=xiW I hei (he e hei) hp (heq e hei)
        hn.2.1 hn.1 hn.2.2 (hforce e hei)
      simpa only [xdK,xeB,mem_filter,hei,true_and,
        hc,not_false_eq_true,and_true] using hr
  · have hm:e ∉ (xaY I p (xas M p (u:ZMod p))
        (u:ZMod p)).val:=fun h => hei (mem_powerset.mp
          (xaY I p (xas M p (u:ZMod p)) (u:ZMod p)).property h)
    simp [xdK,xeB,hei,hm]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset PublishedInputs Classical
theorem xnt {M p:ℕ} [Fact p.Prime]
    (I:Finset (xac M)) (H:(univ:Finset (Fin M)).powerset)
    (hp:M < p) (hhalf:2*M ≤ p) {e:xac M} (he:e ∈ I) :
    xaj (xbs (xas M p) H)
      (fun r => e ∈ (xaY I p H r).val) ≤ 2/(p:ℝ):=by
  rw [← xhe _ (xaY I p H)
    (fun R:I.powerset => e ∈ R.val)]
  have hm:xaU (xbs (xas M p) H)
      (xaY I p H) =
      (fun R => if H = xbD M then xdc I p R
        else (if R.val = ∅ then 1 else 0)):=by
    funext R
    exact xhA I hp H R
  rw [hm]
  by_cases hH:H = xbD M
  · simp only [hH,ite_true]
    have hh:=xhW I (xbu p)
      (univ \ univ.image (xaJ M p)) he
    have hc:(univ \ univ.image (xaJ M p)).card = p-M:=by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card,xeI hp]
    rw [hc] at hh
    exact hh.trans (xfV p M hp hhalf).1
  · simp only [hH,ite_false,xaj]
    have hz:(∑ R:I.powerset,if e ∈ R.val then (if R.val = ∅ then (1:ℝ) else 0) else 0) = 0:=by
      apply sum_eq_zero
      intro R _
      by_cases hr:R.val = ∅ <;> simp [hr]
    rw [hz]
    positivity
noncomputable def xdk {B M:ℕ}
    [∀ p:xaa B,NeZero p.val] (H:xaD B M)
    (r : ∀ p:xaa B,ZMod p.val):ℝ:=
  xak (fun p:xaa B => xbs (xas M p.val) (H p)) r
noncomputable def xdE {B M:ℕ} (I:Finset (xac M))
    (H:xaD B M) (e:xac M) (p:ℕ)
    (r : ∀ p:xaa B,ZMod p.val):Prop:=
  if hp:p ∈ xaa B then
    e ∈ (@xaY M I p ⟨xao B p hp⟩ (H ⟨p,hp⟩) (r ⟨p,hp⟩)).val
  else False
theorem xny {B M p:ℕ}
    [∀ p:xaa B,NeZero p.val]
    (I:Finset (xac M)) (H:xaD B M)
    {e:xac M} (he:e ∈ I) (hp:p ∈ xaa B)
    (hsize:M < p) (hhalf:2*M ≤ p) :
    xaj (xdk H) (xdE I H e p) ≤ 2/(p:ℝ):=by
  let q:xaa B:=⟨p,hp⟩
  let:Fact p.Prime:=⟨xao B p hp⟩
  let a:=fun q:xaa B => xbs (xas M q.val) (H q)
  let f:=fun r:ZMod p => if e ∈ (xaY I p (H q) r).val then (1:ℝ) else 0
  have ha : ∀ q:xaa B,∑ r,a q r = 1:=fun q => xij _ _
  have hb:xad (a q) f ≤ 2/(p:ℝ):=by
    have h:=xnt I (H q) hsize hhalf he
    rw [xbK] at h
    convert! h using 1
    apply congrArg (xad (a q))
    funext r
    by_cases hr:e ∈ (xaY I p (H q) r).val <;> simp [f,hr]
  have hc:=(xhd a ha q f).trans_le hb
  rw [xbK]
  convert! hc using 1
  apply congrArg (xad (xdk H))
  funext r
  have ht:xdE I H e p r ↔
      e ∈ (xaY I p (H q) (r q)).val:=by
    simp [xdE,hp,q]
  by_cases hr:e ∈ (xaY I p (H q) (r q)).val <;> simp [f,ht,hr]
def xcU {B M:ℕ} (I:Finset (xac M))
    (H:xaD B M) (r : ∀ p:xaa B,ZMod p.val):Prop:=
  ∃ e ∈ I,∃ p ∈ xbq B e,xdE I H e p r
theorem xnw {B L T H M:ℕ} {τ C:ℝ}
    [∀ p:xaa B,NeZero p.val]
    (hB:2 ≤ B) (hT:(T:ℝ) ≤ Real.exp B) (hM:(M:ℝ) ≤ Real.exp B)
    (hP:0 < xab B) (I:Finset (xac M))
    (he : ∀ e ∈ I,xaq B L T H τ C e)
    (hsize : ∀ p ∈ xaa B,M < p) (hhalf : ∀ p ∈ xaa B,2*M ≤ p)
    (S:xaD B M) :
    xaj (xdk S) (xcU I S) ≤
      24*(I.card:ℝ)*(B:ℝ)/(Real.log 2*xab B):=by
  have hw : ∀ r,0 ≤ xdk S r:=
    xdC _ (fun _ => xpK _ _)
  calc
    _ ≤ ∑ e ∈ I,xaj (xdk S)
        (fun r => ∃ p ∈ xbq B e,xdE I S e p r):=
      xdm _ hw I _
    _ ≤ ∑ e ∈ I,∑ p ∈ xbq B e,
        xaj (xdk S) (xdE I S e p):=
      sum_le_sum (fun e _ => xdm _ hw _ _)
    _ ≤ ∑ e ∈ I,∑ p ∈ xbq B e,2/(p:ℝ):=by
      apply sum_le_sum
      intro e hei
      apply sum_le_sum
      intro p hp
      have hpa:=((xeS e).mp hp).1
      exact xny I S hei hpa (hsize p hpa) (hhalf p hpa)
    _ = ∑ e ∈ I,2*(∑ p ∈ xbq B e,1/(p:ℝ)):=by
      simp only [mul_sum]
      apply sum_congr rfl
      intro e _
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ ∑ _e ∈ I,2*(12*(B:ℝ)/(Real.log 2*xab B)):=
      sum_le_sum (fun e hei => mul_le_mul_of_nonneg_left
        (xgw hB hT hM hP (he e hei)) (by norm_num))
    _ = _:=by simp only [sum_const,nsmul_eq_mul]; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xpN {B M p:ℕ} [Fact p.Prime]
    (I:Finset (xac M)) (H:(univ:Finset (Fin M)).powerset)
    (r:ZMod p)
    (hno : ∀ e ∈ I,p ∈ xbq B e →
      e ∉ (xaY I p H r).val) :
    xeB B I p H r = xaY I p H r:=by
  apply Subtype.ext
  apply filter_eq_self.mpr
  intro e he
  have hei:e ∈ I:=mem_powerset.mp (xaY I p H r).property he
  exact fun hc => hno e hei hc he
noncomputable def xcK {M:ℕ} (B:ℕ)
    (I:Finset (xac M)) (m:xac M → ℕ) :
    xaa B → I.powerset:=fun p => xdK I p.val m
theorem xiX {B L T H M u:ℕ} {τ C:ℝ}
    (I:Finset (xac M)) (m:xac M → ℕ)
    (he : ∀ e ∈ I,xaq B L T H τ C e)
    (heq : ∀ e ∈ I,xan e*xah e*m e+xah e =
      xae e*(u+(e.1.1.val+1)))
    (hforce : ∀ e ∈ I,¬ xcu B e
      (fun i => xag B (u+(i.val+1))))
    (hactual : ¬ xeC B I m)
    (hmasked : ¬ xcU I (xbB B M u)
      (fun p => (u:ZMod p.val))) :
    xcK B I m =
      xdU I (xbB B M u) (fun p => (u:ZMod p.val)):=by
  funext p
  let:Fact p.val.Prime:=⟨xao B p.val p.property⟩
  have hc : ∀ e ∈ I,p.val ∈ xbq B e → ¬ p.val ∣ m e:=by
    intro e hei hcoef hdiv
    exact hactual ⟨e,hei,p.val,hcoef,hdiv⟩
  have hm : ∀ e ∈ I,p.val ∈ xbq B e →
      e ∉ (xaY I p.val (xas M p.val (u:ZMod p.val))
        (u:ZMod p.val)).val:=by
    intro e hei hcoef hdiv
    apply hmasked
    refine ⟨e,hei,p.val,hcoef,?_⟩
    simpa only [xdE,dif_pos p.property,xbB] using hdiv
  exact (xiS I m p.property he heq hforce hc).trans
    (xpN I _ _ hm)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xjw {B M:ℕ} (hB:1 < B) (hM:M ≤ B^2)
    {C:ℝ} (hC:0 ≤ C) :
    2*(C*(B:ℝ)^10)*(M:ℝ)^2*(∑ p ∈ xaa B,1/(p:ℝ)^2) ≤
      2*C/(B:ℝ):=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  have hB1:(1:ℝ) ≤ B:=by exact_mod_cast (by omega:1 ≤ B)
  have ht:=xec (xaa B)
    (show xab B ≠ 0 from pow_ne_zero _ (by omega)) (by
      intro p hp
      exact_mod_cast (mem_filter.mp hp).2)
  have hpow:(B:ℝ)^15 ≤ (xab B:ℝ):=by
    simp only [xab,Nat.cast_pow]
    exact pow_le_pow_right₀ hB1 (by norm_num:15 ≤ 1000)
  have ht':=ht.trans (one_div_le_one_div_of_le (pow_pos hB0 15) hpow)
  have hMreal:(M:ℝ) ≤ (B:ℝ)^2:=by exact_mod_cast hM
  calc
    _ ≤ 2*(C*(B:ℝ)^10)*((B:ℝ)^2)^2*(1/(B:ℝ)^15):=by gcongr
    _ = _:=by field_simp
theorem xgs {B M:ℕ} (hB:1 < B) (hM:M ≤ B^2)
    (F:(xaa B → (univ:Finset (Fin M)).powerset) → ℝ)
    {C:ℝ} (hC:0 ≤ C) (hF : ∀ x,|F x| ≤ C*(B:ℝ)^10) :
    |(∑ n ∈ range (∏ p ∈ xaa B,p),F (xfo M (xaa B) n))/
        (∏ p ∈ xaa B,(p:ℝ)) -
      ∑ x,xcl univ
        (fun p:xaa B => fun _:Fin M => 1/(p.val:ℝ)) x*F x| ≤
      2*C/(B:ℝ):=by
  have hP : ∀ p ∈ xaa B,p.Prime:=by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hlarge : ∀ p ∈ xaa B,M < p:=by
    intro p hp
    have hp' : (xab B:ℝ) < p:=(mem_filter.mp hp).2
    have hcut:B^2 ≤ xab B:=by
      change B^2 ≤ B^1000
      exact pow_le_pow_right₀ (Nat.le_of_lt hB) (by decide:2 ≤ 1000)
    have hpi:xab B < p:=by exact_mod_cast hp'
    exact (hM.trans hcut).trans_lt hpi
  exact (xjx M (xaa B) hP hlarge F
    (by positivity) hF).trans (xjw hB hM hC)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset PublishedInputs Classical
def xbQ (B M u:ℕ):Prop:=
  ∃ i:Fin M,∃ p ∈ xaa B,p^2 ∣ u+(i.val+1)
theorem xoS (B M:ℕ) :
    (∑ u:ZMod (xar B),
      if xbQ B M u.val then (1:ℝ) else 0)/
        (xar B:ℝ) ≤
      (M:ℝ)*∑ p ∈ xaa B,1/(p:ℝ)^2:=by
  let w:=fun _:ZMod (xar B) => 1/(xar B:ℝ)
  have hw : ∀ u,0 ≤ w u:=by intro u; dsimp [w]; positivity
  have hunif (E:ZMod (xar B) → Prop) :
      xaj w E = (∑ u,if E u then (1:ℝ) else 0)/(xar B:ℝ):=by
    simp only [xaj,w,ite_div,one_div,zero_div,sum_div]
  have hp (i:Fin M) (p:ℕ) (hp:p ∈ xaa B) :
      xaj w (fun u => p^2 ∣ u.val+(i.val+1)) = 1/(p:ℝ)^2:=by
    rw [hunif]
    convert! xoU hp (i.val+1) using 1
    congr 1
    apply sum_congr rfl
    intro u _
    by_cases h:p^2 ∣ u.val+(i.val+1) <;> simp [h]
  rw [← hunif]
  change xaj w (fun u => ∃ i:Fin M,∃ p ∈ xaa B,
    p^2 ∣ u.val+(i.val+1)) ≤ _
  calc
    _ ≤ ∑ i:Fin M,xaj w
        (fun u => ∃ p ∈ xaa B,p^2 ∣ u.val+(i.val+1)):=
      xdB w hw _
    _ ≤ ∑ i:Fin M,∑ p ∈ xaa B,
        xaj w (fun u => p^2 ∣ u.val+(i.val+1)):=
      sum_le_sum (fun i _ => xdm w hw _ _)
    _ = _:=by simp_rw [sum_congr rfl (fun p h => hp _ p h)]; simp
theorem xjy {B M:ℕ} (hB:1 < B) (hM:M ≤ B^2) :
    (B:ℝ)^10*((∑ u:ZMod (xar B),
      if xbQ B M u.val then (1:ℝ) else 0)/(xar B:ℝ)) ≤
        1/(B:ℝ):=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  have hB1:(1:ℝ) ≤ B:=by exact_mod_cast (by omega:1 ≤ B)
  have ht:=xec (xaa B)
    (show xab B ≠ 0 from pow_ne_zero _ (by omega)) (by
      intro p hp
      exact_mod_cast (mem_filter.mp hp).2)
  have hpow:(B:ℝ)^13 ≤ (xab B:ℝ):=by
    simp only [xab,Nat.cast_pow]
    exact pow_le_pow_right₀ hB1 (by norm_num:13 ≤ 1000)
  have ht':=ht.trans (one_div_le_one_div_of_le (pow_pos hB0 13) hpow)
  have hMr:(M:ℝ) ≤ (B:ℝ)^2:=by exact_mod_cast hM
  calc
    _ ≤ (B:ℝ)^10*((M:ℝ)*∑ p ∈ xaa B,1/(p:ℝ)^2):=
      mul_le_mul_of_nonneg_left (xoS B M) (by positivity)
    _ ≤ (B:ℝ)^10*((B:ℝ)^2*(1/(B:ℝ)^13)):=by gcongr
    _ = _:=by field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xdf {M:ℕ} (w:ℕ → ℝ) (v:ℕ → ℕ → ℝ)
    (e:xac M):ℝ:=
  w (xae e)*v (xan e) (xae e)*
    v (xah e) (xae e)
theorem xiV {B L T H M u:ℕ} {τ C:ℝ}
    (w:ℕ → ℝ) (v:ℕ → ℕ → ℝ) {e:xac M}
    (he:e ∈ xai B L T H M τ C
      (fun i => xag B (u+(i.val+1))))
    (hsq : ¬ xbQ B M u) :
    xcx B L τ C w v
      (xan e) (xah e) (xae e) (xaP e)
      (u+(e.1.1.val+1))/(B:ℝ) =
    xaK B L τ C (fun i => xag B (u+(i.val+1)))
      (xdf w v) e
      (xag B (xaF (xan e) (xah e)
        (xae e) (u+(e.1.1.val+1)))):=by
  obtain ⟨hs,hadm⟩:=xaW.mp he
  obtain ⟨hlo,_,_⟩:=xbb.mp hs.1
  obtain ⟨hhi,_,_⟩:=xbb.mp hs.2
  have hlowP:e.2.1 ⊆ xaa B:=hlo.trans (filter_subset _ _)
  have hhighP:e.2.2 ⊆ xaa B:=hhi.trans (filter_subset _ _)
  have hlowD:xah e ∣ u+(e.1.1.val+1):=
    (xcq hlowP).mpr hlo
  have hhighD:xan e ∣ u+(e.1.2.val+1):=
    (xcq hhighP).mpr hhi
  have hno (i:Fin M) (p:ℕ) (hp:p ∈ xaa B) : ¬ p^2 ∣ u+(i.val+1):=
    fun hd => hsq ⟨i,p,hp,hd⟩
  have hqlow:=xeQ hlowP hlowD (hno e.1.1)
  have hqhigh:=xeQ hhighP hhighD (hno e.1.2)
  change xag B ((u+(e.1.1.val+1))/xah e) = _ at hqlow
  change xag B ((u+(e.1.2.val+1))/xan e) = _ at hqhigh
  have hshift:(((u+(e.1.1.val+1):ℕ):ℤ)+(xaP e:ℤ)).toNat =
      u+(e.1.2.val+1):=by
    have hi:e.1.1.val ≤ e.1.2.val:=(show e.1.1.val < e.1.2.val from hadm.1).le
    have hl:(xaP e:ℤ) = (e.1.2.val:ℤ)-e.1.1.val:=Int.ofNat_sub hi
    rw [hl]
    omega
  unfold xcx xbY xaK xdf
  rw [hshift]
  change (_*(_*xaL B L τ C
      (xag B ((u+(e.1.1.val+1))/xah e))*_) *
    (_*xaL B L τ C
      (xag B ((u+(e.1.2.val+1))/xan e))*_))/(B:ℝ) = _
  rw [hqlow,hqhigh]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def xmF (i:xaN):ℕ × ℕ:=
  (∏ p ∈ i.2.2,p,∏ p ∈ i.1,p)
open Classical in
noncomputable def xfd (B T:ℕ) (j:ℤ):Finset xaN:=
  (xbF B T).filter (fun i => xap i = j ∧
    (∏ p ∈ i.2.1,p,∏ p ∈ i.1,p) ∈ xdJ B T ∧
    xmF i ∈ xdJ B T)
theorem xcZ {B T:ℕ} {i:xaN}
    (hi:i ∈ xbF B T) :
    i.1 ⊆ xaa B ∧ i.2.1 ⊆ xaa B ∧ i.2.2 ⊆ xaa B:=by
  classical
  have h:=mem_product.mp (mem_filter.mp hi).1
  exact ⟨mem_powerset.mp h.1,mem_powerset.mp (mem_product.mp h.2).1,
    mem_powerset.mp (mem_product.mp h.2).2⟩
theorem xhm {B T j:ℕ} {i:xaN}
    (hi:i ∈ xfd B T (j:ℤ)) :
    (∏ p ∈ i.2.1,p) = (∏ p ∈ i.2.2,p)+j*(∏ p ∈ i.1,p):=by
  classical
  have h:=(mem_filter.mp (mem_filter.mp hi).1).2.2.2.2.1
  change ((∏ p ∈ i.2.1,p:ℕ):ℤ)-(∏ p ∈ i.2.2,p:ℕ) =
    xap i*(∏ p ∈ i.1,p:ℕ) at h
  rw [(mem_filter.mp hi).2.1] at h
  have h' : ((∏ p ∈ i.2.1,p:ℕ):ℤ) =
      (∏ p ∈ i.2.2,p:ℕ)+(j:ℤ)*(∏ p ∈ i.1,p:ℕ):=by linarith
  exact_mod_cast h'
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xdS {B L T:ℕ} (hB:0 < B) (hT:0 < T)
    (τ C:ℝ) {i:xaN} {j:ℤ}
    (hi:i ∈ xbF B T) (hlag:xap i = j)
    {n:ℕ} (hw:xbj B L τ C T i n ≠ 0) :
    i ∈ xfd B T j:=by
  classical
  let a:=∏ p ∈ i.2.1,p
  let b:=∏ p ∈ i.2.2,p
  let c:=∏ p ∈ i.1,p
  have hzero (hu:xbL B c = 0):False:=by
    apply hw
    simp only [xbj,xcx]
    change (xbL B c*_*_)*_*_ = 0
    rw [hu,zero_mul,zero_mul,zero_mul,zero_mul]
  have hza (hu:xbA T a c = 0):False:=by
    apply hw
    simp only [xbj,xcx]
    change _*(_*_*xbA T a c)*_ = 0
    rw [hu,mul_zero,mul_zero,zero_mul]
  have hzb (hu:xbA T b c = 0):False:=by
    apply hw
    simp only [xbj,xcx]
    change _*(_*_*xbA T b c) = 0
    rw [hu,mul_zero,mul_zero]
  have hpa:(a,c) ∈ xdJ B T:=by
    by_contra hn
    have hs:=xgc hB hT a c hn
    exact (mul_ne_zero hzero hza) hs
  have hpb:(b,c) ∈ xdJ B T:=by
    by_contra hn
    have hs:=xgc hB hT b c hn
    exact (mul_ne_zero hzero hzb) hs
  exact mem_filter.mpr ⟨hi,hlag,hpa,hpb⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xbC {M:ℕ} (B:ℕ) (e:xac M) :
    xaN:=(xag B (xae e),e.2.2,e.2.1)
theorem xgy {B L T H M:ℕ} {τ C:ℝ} {e:xac M}
    (he:xaq B L T H τ C e):0 < xaP e:=by
  unfold xaP
  exact Nat.sub_pos_of_lt he.1
theorem xeM {B L T H M:ℕ} {τ C:ℝ}
    {e:xac M} (he:xaq B L T H τ C e) :
    xap (xbC B e) = (xaP e:ℤ):=by
  have hq:=he.2.2.2.2.2.2.2.2.1
  have hq0:(xae e:ℤ) ≠ 0:=by exact_mod_cast he.2.2.2.1.ne'
  have heq:(xan e:ℤ)-xah e =
      (xaP e:ℤ)*xae e:=by
    have h:(xan e:ℤ) = xah e+(xaP e:ℤ)*xae e:=by
      exact_mod_cast he.2.2.2.2.1
    linarith
  change ((xan e:ℤ)-xah e)/
    ((∏ p ∈ xag B (xae e),p:ℕ):ℤ) = _
  rw [← hq,heq,Int.mul_ediv_cancel _ hq0]
theorem xkk {B L T H M:ℕ} {τ C:ℝ}
    (S:Fin M → Finset ℕ) (hS : ∀ i,S i ⊆ xaa B)
    (hT:T ≤ xab B) {e:xac M}
    (he:e ∈ xai B L T H M τ C S) :
    xbC B e ∈ xbF B T:=by
  obtain ⟨hs,ha⟩:=xaW.mp he
  have hlo:=(xbb.mp hs.1).1.trans (hS e.1.1)
  have hhi:=(xbb.mp hs.2).1.trans (hS e.1.2)
  have hj:=xgy ha
  have hq:=ha.2.2.2.2.2.2.2.2.1
  have hab:e.2.2 ≠ e.2.1:=by
    intro hab
    have hsame:xan e = xah e:=by
      change (∏ p ∈ e.2.2,p) = ∏ p ∈ e.2.1,p
      rw [hab]
    have hrel:=ha.2.2.2.2.1
    have hc:=ha.2.2.2.1
    nlinarith
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _),
    mem_product.mpr ⟨mem_powerset.mpr hhi,mem_powerset.mpr hlo⟩⟩,?_⟩
  unfold xfW
  change e.2.2 ≠ e.2.1 ∧ xap (xbC B e) ≠ 0 ∧
    (xap (xbC B e)).natAbs < T ∧
    (xan e:ℤ)-xah e = xap (xbC B e)*
      ((∏ p ∈ xag B (xae e),p:ℕ):ℤ) ∧
    (xan e).Coprime (xap (xbC B e)).natAbs
  rw [xeM ha,Int.natAbs_natCast,← hq]
  refine ⟨hab,by exact_mod_cast hj.ne',ha.2.2.1,?_,?_⟩
  · have hh:(xan e:ℤ) = xah e+(xaP e:ℤ)*xae e:=by
      exact_mod_cast ha.2.2.2.2.1
    linarith
  · exact xgf hhi hj (ha.2.2.1.le.trans hT)
theorem xgx {B L T H M u:ℕ} {τ C:ℝ}
    {e:xac M}
    (he:e ∈ xai B L T H M τ C
      (fun i => xag B (u+(i.val+1))))
    (hsq : ¬ xbQ B M u) :
    xbj B L τ C T (xbC B e) (u+(e.1.1.val+1))/(B:ℝ) =
      xaK B L τ C (fun i => xag B (u+(i.val+1)))
        (xdf (xbL B) (xbA T)) e
        (xag B (xaF (xan e) (xah e)
          (xae e) (u+(e.1.1.val+1)))):=by
  have ha:=(xaW.mp he).2
  have hq:=ha.2.2.2.2.2.2.2.2.1
  unfold xbj
  rw [xeM ha]
  change xcx B L τ C _ _ _ _
    (∏ p ∈ xag B (xae e),p) _ _/_ = _
  rw [← hq]
  exact xiV _ _ he hsq
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xcB {M:ℕ} (i k:Fin M)
    (g:xaN):xac M:=((i,k),(g.2.2,g.2.1))
theorem xhk {B T M:ℕ} {i k:Fin M}
    {g:xaN} (hik:i < k)
    (hg:g ∈ xfd B T ((k.val-i.val:ℕ):ℤ)) :
    xae (xcB i k g) = ∏ p ∈ g.1,p:=by
  have hj:0 < k.val-i.val:=Nat.sub_pos_of_lt hik
  have he:=xhm hg
  change ((∏ p ∈ g.2.1,p)-(∏ p ∈ g.2.2,p))/(k.val-i.val) = _
  rw [he,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hj]
theorem xev {B T M:ℕ} {i k:Fin M}
    {g:xaN} (hik:i < k)
    (hg:g ∈ xfd B T ((k.val-i.val:ℕ):ℤ)) :
    xbC B (xcB i k g) = g:=by
  have hs:=xcZ (mem_filter.mp hg).1
  unfold xbC
  rw [xhk hik hg,xdi hs.1]
  rfl
theorem xkl {B M:ℕ} {i k:Fin M}
    {e:xac M} (he:e.1 = (i,k)) :
    xcB i k (xbC B e) = e:=by
  exact Prod.ext he.symm rfl
theorem xhl {B L T n:ℕ} {τ C:ℝ}
    {g:xaN} (hg:g ∈ xbF B T)
    (hw:xbj B L τ C T g n ≠ 0) :
    xaH B L τ C g.1 ∧
    xaH B L τ C g.2.1 ∧
    xaH B L τ C g.2.2 ∧
    xaH B L τ C (xag B (n/(∏ p ∈ g.2.2,p))) ∧
    xaH B L τ C
      (xag B (((n:ℤ)+xap g).toNat/(∏ p ∈ g.2.1,p))):=by
  have hs:=xcZ hg
  have hc (d:ℕ) (h:xat B L τ C d ≠ 0) :
      xaH B L τ C (xag B d):=by
    by_contra hn
    exact h (by simp [xat,hn])
  have hr (d:ℕ) (h:xbY B L τ C d ≠ 0) :
      xaH B L τ C (xag B d):=by
    by_contra hn
    exact h (by simp [xbY,xaL,hn])
  change (_*_*_)*(_*_*_)*(_*_*_) ≠ 0 at hw
  obtain ⟨hca,heb⟩:=mul_ne_zero_iff.mp hw
  obtain ⟨hcc,hea⟩:=mul_ne_zero_iff.mp hca
  obtain ⟨huc,_⟩:=mul_ne_zero_iff.mp hcc
  obtain ⟨_,hregc⟩:=mul_ne_zero_iff.mp huc
  obtain ⟨hara,_⟩:=mul_ne_zero_iff.mp hea
  obtain ⟨hrega,hra⟩:=mul_ne_zero_iff.mp hara
  obtain ⟨hbrb,_⟩:=mul_ne_zero_iff.mp heb
  obtain ⟨hregb,hrb⟩:=mul_ne_zero_iff.mp hbrb
  refine ⟨?_,?_,?_,hr _ hra,hr _ hrb⟩
  · simpa only [xdi hs.1] using hc _ hregc
  · simpa only [xdi hs.2.1] using hc _ hrega
  · simpa only [xdi hs.2.2] using hc _ hregb
theorem xhj {B L T H M N u:ℕ} {τ C:ℝ}
    (hB:0 < B) (hT:0 < T) {i k:Fin M} (hik:i < k)
    (hH:H < k.val-i.val) {g:xaN}
    (hg:g ∈ xbF B T)
    (hlag:xap g = ((k.val-i.val:ℕ):ℤ))
    (hn:u+(i.val+1) ∈ xbi N g)
    (hw:xbj B L τ C T g (u+(i.val+1)) ≠ 0)
    (hsq : ¬ xbQ B M u) :
    xcB i k g ∈ xai B L T H M τ C
      (fun l => xag B (u+(l.val+1))):=by
  have hs:=xcZ hg
  have hsup:=xdS hB hT τ C hg hlag hw
  have hq:=xhk hik hsup
  have hreg:=xhl hg hw
  have hj:0 < k.val-i.val:=Nat.sub_pos_of_lt hik
  have hshift:(((u+(i.val+1):ℕ):ℤ)+xap g).toNat = u+(k.val+1):=by
    rw [hlag,Int.ofNat_sub hik.le]
    omega
  have hbdiv:(∏ p ∈ g.2.2,p) ∣ u+(i.val+1):=(mem_filter.mp hn).2.1
  have hadiv:(∏ p ∈ g.2.1,p) ∣ u+(k.val+1):=by
    have h:=(mem_filter.mp hn).2.2.1
    have he:(((u+(i.val+1):ℕ):ℤ)+xap g) = (u+(k.val+1):ℕ):=by
      rw [hlag,Int.ofNat_sub hik.le]
      push_cast
      ring
    rw [he] at h
    exact_mod_cast h
  have hno (l:Fin M) (p:ℕ) (hp:p ∈ xaa B) : ¬ p^2 ∣ u+(l.val+1):=
    fun hd => hsq ⟨l,p,hp,hd⟩
  have hcompb:=xeQ hs.2.2 hbdiv (hno i)
  have hcompa:=xeQ hs.2.1 hadiv (hno k)
  have hrega:xaH B L τ C (xag B (u+(k.val+1)) \ g.2.1):=by
    rw [hshift,hcompa] at hreg
    exact hreg.2.2.2.2
  have hregb:xaH B L τ C (xag B (u+(i.val+1)) \ g.2.2):=by
    rw [hcompb] at hreg
    exact hreg.2.2.2.1
  apply xaW.mpr
  refine ⟨⟨xbb.mpr ⟨(xcq hs.2.2).mp hbdiv,
    hreg.2.2.1,hregb⟩,xbb.mpr
    ⟨(xcq hs.2.1).mp hadiv,hreg.2.1,hrega⟩⟩,?_⟩
  have ha:0 < ∏ p ∈ g.2.1,p:=prod_pos (fun p hp => (xao B p (hs.2.1 hp)).pos)
  have hc:0 < ∏ p ∈ g.1,p:=prod_pos (fun p hp => (xao B p (hs.1 hp)).pos)
  have hadm:=(mem_filter.mp hg).2
  have he:((∏ p ∈ g.2.1,p:ℕ):ℤ)-(∏ p ∈ g.2.2,p) =
      xap g*(∏ p ∈ g.1,p):=hadm.2.2.2.1
  have hm:=(xft ha hc he hadm.2.2.2.2 hn).1
  have hca:=(xgQ (mem_filter.mp hm).2.2.2.1).1
  have hcb:=(xgQ (mem_filter.mp hm).2.2.2.2).1
  have hab:=xly hca hadm.2.2.2.2 he
  have hwa:=(xfF hB).mp (mem_filter.mp hsup).2.2.1
  have hwb:=(xfF hB).mp (mem_filter.mp hsup).2.2.2
  unfold xaq
  change i < k ∧ H < k.val-i.val ∧ k.val-i.val < T ∧
    0 < xae (xcB i k g) ∧ _
  rw [hq]
  refine ⟨hik,hH,?_,hc,xhm hsup,hab.symm,hcb,hca,?_,?_,?_,?_,
    hwb.2.2.1,hwb.2.2.2.le,hwa.2.2.1,hwa.2.2.2.le⟩
  · have hjlt:(xap g).natAbs < T:=hadm.2.2.1
    simpa only [hlag,Int.natAbs_natCast] using hjlt
  · rw [xdi hs.1]
  · simpa only [xdi hs.1] using hreg.1
  · exact (Real.le_log_iff_exp_le (by positivity)).mpr hwa.1
  · exact (Real.log_le_iff_le_exp (by positivity)).mpr hwa.2.1
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xeD (B L T:ℕ) (τ C:ℝ)
    {M:ℕ} (u:ℕ) (e:xac M):ℝ:=
  xaK B L τ C (fun i => xag B (u+(i.val+1)))
    (xdf (xbL B) (xbA T)) e
    (xag B (xaF (xan e) (xah e)
      (xae e) (u+(e.1.1.val+1))))
theorem xov {B L T H M N u:ℕ} {τ C:ℝ}
    (hB:0 < B) (hT:0 < T) (hTP:T ≤ xab B)
    {i k:Fin M} (hik:i < k) (hH:H < k.val-i.val)
    (hsq : ¬ xbQ B M u) :
    xcf B L τ C T N ((k.val-i.val:ℕ):ℤ)
        (u+(i.val+1))/(B:ℝ) =
      ∑ e ∈ xai B L T H M τ C
          (fun l => xag B (u+(l.val+1))),
        if e.1 = (i,k) ∧ u+(i.val+1) ∈ xbi N (xbC B e)
        then xeD B L T τ C u e else 0:=by
  unfold xcf
  rw [sum_div]
  let f (g:xaN):ℝ:=
    (if xap g = ((k.val-i.val:ℕ):ℤ) ∧
        u+(i.val+1) ∈ xbi N g
      then xbj B L τ C T g (u+(i.val+1)) else 0)/(B:ℝ)
  have hsupport (g:xaN) (hf:f g ≠ 0) :
      xap g = ((k.val-i.val:ℕ):ℤ) ∧
      u+(i.val+1) ∈ xbi N g ∧
      xbj B L τ C T g (u+(i.val+1)) ≠ 0:=by
    dsimp [f] at hf
    by_cases h:xap g = ((k.val-i.val:ℕ):ℤ) ∧
        u+(i.val+1) ∈ xbi N g
    · refine ⟨h.1,h.2,?_⟩
      intro hz
      simp [h,hz] at hf
    · simp [h] at hf
  apply sum_bij_ne_zero (fun g _ _ => xcB i k g)
  · intro g hg hf
    obtain ⟨hlag,hn,hw⟩:=hsupport g hf
    exact xhj hB hT hik hH hg hlag hn hw hsq
  · intro g hg hf g' hg' hf' heq
    have hs:=hsupport g hf
    have hs':=hsupport g' hf'
    have hr:=xev hik
      (xdS hB hT τ C hg hs.1 hs.2.2)
    have hr':=xev hik
      (xdS hB hT τ C hg' hs'.1 hs'.2.2)
    exact hr.symm.trans ((congrArg (xbC B) heq).trans hr')
  · intro e he hwe
    have hp:e.1 = (i,k) ∧
        u+(i.val+1) ∈ xbi N (xbC B e):=by
      by_contra h
      simp only [if_neg h,ne_eq,not_true_eq_false] at hwe
    have hg:=xkk _ (fun l => filter_subset _ _) hTP he
    have ha:=(xaW.mp he).2
    have hj:xaP e = k.val-i.val:=by
      change e.1.2.val-e.1.1.val = _
      rw [hp.1]
    have hlag:xap (xbC B e) = ((k.val-i.val:ℕ):ℤ):=
      (xeM ha).trans (congrArg (fun j:ℕ => (j:ℤ)) hj)
    refine ⟨xbC B e,hg,?_,xkl hp.1⟩
    have heweight:=xgx he hsq
    have hilow:e.1.1 = i:=congrArg Prod.fst hp.1
    change _ = xeD B L T τ C u e at heweight
    rw [hilow] at heweight
    dsimp [f]
    rw [if_pos ⟨hlag,hp.2⟩,heweight]
    simpa only [if_pos hp] using hwe
  · intro g hg hf
    obtain ⟨hlag,hn,hw⟩:=hsupport g hf
    have hs:=xdS hB hT τ C hg hlag hw
    have he:=xhj hB hT hik hH hg hlag hn hw hsq
    have hr:=xev hik hs
    have hwgt:=xgx he hsq
    change _ = xeD B L T τ C u (xcB i k g) at hwgt
    rw [hr] at hwgt
    rw [if_pos ⟨hlag,hn⟩,if_pos (show
      (xcB i k g).1 = (i,k) ∧
        u+(i.val+1) ∈ xbi N (xbC B (xcB i k g))
      from ⟨rfl,hr.symm ▸ hn⟩)]
    exact hwgt
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xbM {M:ℕ} (u:ℕ)
    (e:xac M):ℕ:=
  xaF (xan e) (xah e) (xae e)
    (u+(e.1.1.val+1))
theorem xem {B L T H M u:ℕ} {τ C:ℝ}
    (hT:T ≤ xab B) {e:xac M}
    (he:e ∈ xai B L T H M τ C
      (fun i => xag B (u+(i.val+1)))) :
    xan e*xah e*xbM u e+xah e =
      xae e*(u+(e.1.1.val+1)):=by
  obtain ⟨hs,ha⟩:=xaW.mp he
  have hlo:=(xbb.mp hs.1).1
  have hhi:=(xbb.mp hs.2).1
  have hloP:=hlo.trans (show xag B (u+(e.1.1.val+1)) ⊆ xaa B
    from filter_subset _ _)
  have hhiP:=hhi.trans (show xag B (u+(e.1.2.val+1)) ⊆ xaa B
    from filter_subset _ _)
  have hloD:xah e ∣ u+(e.1.1.val+1):=(xcq hloP).mpr hlo
  have hhiD:xan e ∣ u+(e.1.2.val+1):=(xcq hhiP).mpr hhi
  have hapos:0 < xan e:=
    prod_pos (fun p hp => (xao B p (hhiP hp)).pos)
  have hj:=xgy ha
  have heq:(xan e:ℤ)-xah e = (xaP e:ℤ)*xae e:=by
    have h:(xan e:ℤ) = xah e+(xaP e:ℤ)*xae e:=
      by exact_mod_cast ha.2.2.2.2.1
    linarith
  have hcop:(xan e).Coprime (Int.natAbs (xaP e:ℤ)):=by
    rw [Int.natAbs_natCast]
    exact xgf hhiP hj (ha.2.2.1.le.trans hT)
  have hshift:((u+(e.1.1.val+1):ℕ):ℤ)+(xaP e:ℤ) =
      (u+(e.1.2.val+1):ℕ):=by
    rw [show (xaP e:ℤ) = (e.1.2.val:ℤ)-e.1.1.val from Int.ofNat_sub ha.1.le]
    push_cast
    ring
  obtain ⟨m,hm,_⟩:=xhC hapos ha.2.2.2.1
    (by omega:0 < u+(e.1.1.val+1)) hloD heq hcop
    (by rw [hshift]; exact_mod_cast hhiD)
  have hinv:xbM u e = m:=xfs hapos hm
  rw [hinv]
  calc
    _ = xah e*(xan e*m+1):=by ring
    _ = xah e*(xae e*((u+(e.1.1.val+1))/xah e)):=by rw [hm]
    _ = xae e*(xah e*((u+(e.1.1.val+1))/xah e)):=by ring
    _ = _:=by rw [Nat.mul_div_cancel' hloD]
theorem xiM {M B:ℕ}
    (I:Finset (xac M)) (m:xac M → ℕ) (e:I) :
    (xaR I (xaa B) (xcK B I m) e).val =
      xag B (m e.val):=by
  ext p
  by_cases hp:p ∈ xaa B
  · rw [xhL I (xaa B)
      (xcK B I m) e ⟨p,hp⟩]
    simp [xcK,xdK,xag,hp,e.property]
  · have hleft:p ∉ (xaR I (xaa B)
        (xcK B I m) e).val:=
      fun h => hp (mem_powerset.mp
        (xaR I (xaa B) (xcK B I m) e).property h)
    simp [xag,hp,hleft]
noncomputable def xbo (B L T H M:ℕ) (τ C:ℝ)
    (χ:xac M → ℝ) (u:ℕ):Fin M → Fin M → ℝ:=
  let I:=xai B L T H M τ C (fun i => xag B (u+(i.val+1)))
  xcd B L T H M τ C
    (fun i => xag B (u+(i.val+1))) χ
    (xaR I (xaa B)
      (xcK B I (xbM u)))
theorem xix {B L T H M u:ℕ} {τ C:ℝ}
    (hT:T ≤ xab B) (χ:xac M → ℝ)
    (hforce : ∀ e ∈ xai B L T H M τ C
      (fun i => xag B (u+(i.val+1))),
      ¬ xcu B e (fun i => xag B (u+(i.val+1))))
    (hactual : ¬ xeC B
      (xai B L T H M τ C (fun i => xag B (u+(i.val+1))))
      (xbM u))
    (hmasked : ¬ xcU
      (xai B L T H M τ C (fun i => xag B (u+(i.val+1))))
      (xbB B M u) (fun p => (u:ZMod p.val))) :
    xbo B L T H M τ C χ u =
      xcd B L T H M τ C
        (fun i => xag B (u+(i.val+1))) χ
        (xaR _ (xaa B)
          (xdU _ (xbB B M u) (fun p => (u:ZMod p.val)))):=by
  have heq:=xiX
    (xai B L T H M τ C (fun i => xag B (u+(i.val+1))))
    (xbM u) (fun _ he => (xaW.mp he).2)
    (fun _ he => xem hT he) hforce hactual hmasked
  unfold xbo
  dsimp only
  rw [heq]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xnS (P:Finset ℕ)
    [∀ p:P,NeZero p.val] :
    (∀ p:P,ZMod (p.val^2)) ≃ ((∀ p:P,ZMod p.val) × (∀ p:P,ZMod p.val)) where
  toFun x:=(fun p => (xbw p.val (x p)).1,fun p => (xbw p.val (x p)).2)
  invFun x:=fun p => xew p.val (x.1 p,x.2 p)
  left_inv x:=by funext p; exact xhr (x p)
  right_inv x:=by
    apply Prod.ext <;> funext p
    · exact congrArg Prod.fst (xhI (x.1 p,x.2 p))
    · exact congrArg Prod.snd (xhI (x.1 p,x.2 p))
theorem xom (P:Finset ℕ) [∀ p:P,NeZero p.val]
    (hP : ∀ p ∈ P,p.Prime)
    (F:(∀ p:P,ZMod p.val) → (∀ p:P,ZMod p.val) → ℝ) :
    (∑ n ∈ range (∏ p ∈ P,p^2),
      F (fun p => (xbw p.val (n:ZMod (p.val^2))).1)
        (fun p => (xbw p.val (n:ZMod (p.val^2))).2)) /
      (∏ p ∈ P,(p:ℝ)^2) =
    (∑ r,∑ t,F r t)/(∏ p ∈ P,(p:ℝ)^2):=by
  classical
  have hcop:Pairwise (fun p q:P => (p.val^2).Coprime (q.val^2)):=by
    intro p q hpq
    exact ((Nat.coprime_primes (hP p.val p.property) (hP q.val q.property)).mpr
      (fun h => hpq (Subtype.ext h))).pow _ _
  let G:=fun x : ∀ p:P,ZMod (p.val^2) =>
    F (fun p => (xbw p.val (x p)).1) (fun p => (xbw p.val (x p)).2)
  have h:=xgR (fun p:P => p.val^2) hcop G
  rw [P.prod_coe_sort (fun p:ℕ => p^2)] at h
  have hd:(∏ p:P,((p.val^2:ℕ):ℝ)) = ∏ p ∈ P,(p:ℝ)^2:=by
    simp only [Nat.cast_pow]
    exact prod_coe_sort P (fun p:ℕ => (p:ℝ)^2)
  rw [hd] at h
  have hw (x : ∀ p:P,ZMod (p.val^2)) :
      xak (fun p:P => fun _:ZMod (p.val^2) => 1/((p.val^2:ℕ):ℝ)) x =
        1/(∏ p ∈ P,(p:ℝ)^2):=by
    simp only [xak,prod_div_distrib,prod_const_one,hd]
  simp_rw [hw,one_div_mul_eq_div] at h
  rw [← sum_div] at h
  have hs:(∑ x,G x) = ∑ r,∑ t,F r t:=by
    have he:=(xnS P).sum_comp (fun x => F x.1 x.2)
    exact he.trans (Fintype.sum_prod_type _)
  exact h.trans (congrArg (fun x => x/(∏ p ∈ P,(p:ℝ)^2)) hs)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset PublishedInputs Classical
theorem xin (p:ℕ) [NeZero p] :
    (∑ _:ZMod p,(1:ℝ)/p) = 1:=by
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  have hp:(p:ℝ) ≠ 0:=by exact_mod_cast NeZero.ne p
  field_simp
theorem xeU (B:ℕ) [∀ p:xaa B,NeZero p.val] :
    (∑ r,xaQ B r) = 1:=
  xdP _ (fun p => xin p.val)
noncomputable def xbE {B M:ℕ}
    (r : ∀ p:xaa B,ZMod p.val):xaD B M:=
  fun p => xas M p.val (r p)
theorem xeZ (B M u:ℕ) :
    xbE (M:=M) (xbc B u) = xbB B M u:=by
  funext p
  let:NeZero p.val:=⟨(xao B p.val p.property).ne_zero⟩
  simp only [xbE,xbc,xfH,xbB]
theorem xeX (B:ℕ) [∀ p:xaa B,NeZero p.val]
    (F:(∀ p:xaa B,ZMod p.val) →
      (∀ p:xaa B,ZMod p.val) → ℝ) :
    (∑ u ∈ range (∏ p ∈ xaa B,p^2),
      F (xbc B u) (xeg B u)) /
        (∏ p ∈ xaa B,(p:ℝ)^2) =
      xad (xaQ B)
        (fun r => xad (xaQ B) (F r)):=by
  trans (∑ r,∑ t,F r t)/(∏ p ∈ xaa B,(p:ℝ)^2)
  · exact xom (xaa B) (xao B) F
  · have hw (r : ∀ p:xaa B,ZMod p.val) :
        xaQ B r = 1/(∏ p ∈ xaa B,(p:ℝ)):=by
      simp only [xaQ,xak,prod_div_distrib,prod_const_one]
      rw [(xaa B).prod_coe_sort]
    have hsq:(∏ p ∈ xaa B,(p:ℝ)^2) =
        (∏ p ∈ xaa B,(p:ℝ))^2:=prod_pow _ _ _
    simp only [xad,hw,hsq]
    simp_rw [mul_sum,one_div_mul_eq_div,div_div]
    rw [sum_div]
    apply sum_congr rfl
    intro r _
    rw [sum_div]
    congr 1
    funext t
    ring
theorem xnT {B M:ℕ}
    [∀ p:xaa B,NeZero p.val]
    (F:xaD B M → (∀ p:xaa B,ZMod p.val) → ℝ)
    {K:ℝ} (hF : ∀ H,xad (xdk H) (F H) ≤ K) :
    xad (xaQ B) (fun r => F (xbE r) r) ≤ K:=by
  let a:=fun p:xaa B => xcS (xas M p.val)
  have ha (p:xaa B):(∑ H,a p H) = 1:=by
    simp only [a,xim,xhf]
    simpa only [ZMod.card] using xin p.val
  have han : ∀ H,0 ≤ xak a H:=by
    apply xdC
    intro p H
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hd:=xik
    (fun p:xaa B => xas M p.val) F
  simp only [ZMod.card] at hd
  change xad (xaQ B) (fun r => F (xbE r) r) =
    xad (xak a)
      (fun H => xad (xdk H) (F H)) at hd
  rw [hd]
  exact (xbJ _ han hF).trans_eq
    (xbT _ (xdP a ha) K)
theorem xiH {B L T H M N:ℕ} {τ C:ℝ}
    [∀ p:xaa B,NeZero p.val]
    (hB:2 ≤ B) (hT:(T:ℝ) ≤ Real.exp B) (hM:(M:ℝ) ≤ Real.exp B)
    (hP:0 < xab B)
    (hsize : ∀ p ∈ xaa B,M < p)
    (hhalf : ∀ p ∈ xaa B,2*M ≤ p)
    (I:xaD B M → Finset (xac M))
    (he : ∀ S e,e ∈ I S → xaq B L T H τ C e)
    (hcard : ∀ S,(I S).card ≤ N) :
    xaj (xaQ B) (fun r =>
      xcU (I (xbE r)) (xbE r) r) ≤
      24*(N:ℝ)*(B:ℝ)/(Real.log 2*xab B):=by
  rw [xbK]
  apply xnT (fun S r => if xcU (I S) S r then 1 else 0)
  intro S
  have h:=xnw hB hT hM hP (I S) (he S) hsize hhalf S
  rw [xbK] at h
  exact h.trans (by gcongr; exact_mod_cast hcard S)
theorem xiG {B L T H M N:ℕ} {τ C:ℝ}
    [∀ p:xaa B,NeZero p.val]
    (hB:2 ≤ B) (hT:(T:ℝ) ≤ Real.exp B) (hM:(M:ℝ) ≤ Real.exp B)
    (hP:0 < xab B)
    (I:(∀ p:xaa B,ZMod p.val) → Finset (xac M))
    (he : ∀ r e,e ∈ I r → xaq B L T H τ C e)
    (hcard : ∀ r,(I r).card ≤ N) :
    xad (xaQ B) (fun r =>
      xaj (xaQ B) (xdH B (I r) r)) ≤
      12*(N:ℝ)*(B:ℝ)/(Real.log 2*xab B):=by
  have hpoint r:=(xld hB hT hM hP (I r) (he r) r).trans
    (show 12*((I r).card:ℝ)*(B:ℝ)/(Real.log 2*xab B) ≤
      12*(N:ℝ)*(B:ℝ)/(Real.log 2*xab B) by
        gcongr; exact_mod_cast hcard r)
  exact (xbJ _ (xhH B) hpoint).trans_eq
    (xbT _ (xeU B) _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical PublishedInputs
noncomputable def xpW (α β:Type*) [Fintype α] :
    (↥(univ:Finset α) → β) ≃ (α → β) where
  toFun f a:=f ⟨a,mem_univ a⟩
  invFun f a:=f a.val
  left_inv f:=by funext a; rfl
  right_inv f:=rfl
noncomputable def xcy (B M:ℕ) :
    xaD B M ≃ (Fin M → (xaa B).powerset):=
  (xaR (univ:Finset (Fin M)) (xaa B)).trans
    (xpW (Fin M) ((xaa B).powerset))
theorem xjr {B M:ℕ} (H:xaD B M) :
    xcl univ
      (fun p:xaa B => fun _:Fin M => 1/(p.val:ℝ)) H =
    xal (fun _:Fin M => xam B) (xcy B M H):=by
  rw [xhK univ (xaa B) (fun p:ℕ => 1/(p:ℝ)) H]
  change (∏ i:(univ:Finset (Fin M)),
    xam B (xcy B M H i.val)) =
      ∏ i:Fin M,xam B (xcy B M H i)
  exact (univ:Finset (Fin M)).prod_coe_sort
    (fun i => xam B (xcy B M H i))
theorem xgo {B M:ℕ}
    (F:(Fin M → (xaa B).powerset) → ℝ) :
    (∑ H:xaD B M,xcl univ
      (fun p:xaa B => fun _:Fin M => 1/(p.val:ℝ)) H *
        F (xcy B M H)) =
      xad (xal (fun _:Fin M => xam B)) F:=by
  simp only [xjr]
  exact (xcy B M).sum_comp
    (fun S => xal (fun _:Fin M => xam B) S*F S)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset PublishedInputs Classical
noncomputable def xax (B:ℕ) (f:ℕ → ℝ):ℝ:=
  (∑ u ∈ range (∏ p ∈ xaa B,p^2),f u)/
    (∏ p ∈ xaa B,(p:ℝ)^2)
noncomputable def residueCandidates (B L T H M:ℕ) (τ C:ℝ)
    (r : ∀ p:xaa B,ZMod p.val):Finset (xac M):=
  xai B L T H M τ C (xaZ (xbE r))
theorem xhU (B L T H M u:ℕ) (τ C:ℝ) :
    residueCandidates B L T H M τ C (xbc B u) =
      xai B L T H M τ C (fun i => xag B (u+(i.val+1))):=by
  unfold residueCandidates
  rw [xeZ]
  have hs:xaZ (xbB B M u) =
      (fun i => xag B (u+(i.val+1))):=
    funext (xfI B M u)
  rw [hs]
def xdt (B L T H M:ℕ) (τ C:ℝ) (u:ℕ):Prop:=
  xeC B
    (xai B L T H M τ C (fun i => xag B (u+(i.val+1))))
    (xbM u)
def xdu (B L T H M:ℕ) (τ C:ℝ) (u:ℕ):Prop:=
  xcU
    (xai B L T H M τ C (fun i => xag B (u+(i.val+1))))
    (xbB B M u) (fun p => (u:ZMod p.val))
theorem xiF {B L T H M N:ℕ} {τ C:ℝ}
    (hB:2 ≤ B) (hT:(T:ℝ) ≤ Real.exp B) (hM:(M:ℝ) ≤ Real.exp B)
    (hP:0 < xab B) (hTP:T ≤ xab B)
    (hcard : ∀ S:Fin M → Finset ℕ,(xai B L T H M τ C S).card ≤ N) :
    xax B (fun u => if xdt B L T H M τ C u then 1 else 0) ≤
      12*(N:ℝ)*(B:ℝ)/(Real.log 2*xab B):=by
  let : ∀ p:xaa B,NeZero p.val:=
    fun p => ⟨(xao B p.val p.property).ne_zero⟩
  let I:=residueCandidates B L T H M τ C
  let F:=fun r t => if xdH B (I r) r t then (1:ℝ) else 0
  have hpoint (u:ℕ) :
      (if xdt B L T H M τ C u then (1:ℝ) else 0) ≤
        F (xbc B u) (xeg B u):=by
    by_cases hu:xdt B L T H M τ C u
    · have hd:=xiT _ (xbM u)
        (fun _ he => (xaW.mp he).2)
        (fun _ he => xem hTP he) hu
      have he:xdH B (I (xbc B u))
          (xbc B u) (xeg B u):=by
        simpa only [I,xhU] using hd
      simp only [F,hu,he,ite_true,le_refl]
    · simp only [hu,ite_false,F]
      split_ifs <;> norm_num
  calc
    _ ≤ xax B (fun u => F (xbc B u) (xeg B u)):=by
      apply div_le_div_of_nonneg_right (sum_le_sum (fun u _ => hpoint u))
      positivity
    _ = xad (xaQ B) (fun r => xaj (xaQ B)
        (xdH B (I r) r)):=by
      rw [xax,xeX]
      apply congrArg (xad (xaQ B))
      funext r
      exact (xbK _ _).symm
    _ ≤ _:=xiG hB hT hM hP I
      (fun _ _ he => (xaW.mp he).2) (fun r => hcard _)
theorem xnx {B L T H M N:ℕ} {τ C:ℝ}
    (hB:2 ≤ B) (hT:(T:ℝ) ≤ Real.exp B) (hM:(M:ℝ) ≤ Real.exp B)
    (hP:0 < xab B)
    (hsize : ∀ p ∈ xaa B,M < p)
    (hhalf : ∀ p ∈ xaa B,2*M ≤ p)
    (hcard : ∀ S:Fin M → Finset ℕ,(xai B L T H M τ C S).card ≤ N) :
    xax B (fun u => if xdu B L T H M τ C u then 1 else 0) ≤
      24*(N:ℝ)*(B:ℝ)/(Real.log 2*xab B):=by
  let : ∀ p:xaa B,NeZero p.val:=
    fun p => ⟨(xao B p.val p.property).ne_zero⟩
  let I:=fun S:xaD B M => xai B L T H M τ C (xaZ S)
  let F:=fun r : ∀ p:xaa B,ZMod p.val =>
    if xcU (I (xbE r)) (xbE r) r then (1:ℝ) else 0
  have hF (u:ℕ) :
      (if xdu B L T H M τ C u then (1:ℝ) else 0) =
        F (xbc B u):=by
    have hd:xbc B u = (fun p:xaa B => (u:ZMod p.val)):=
      funext (fun (p:xaa B) => xfH u)
    have hs:=xhU B L T H M u τ C
    change (if xdu B L T H M τ C u then (1:ℝ) else 0) =
      if xcU (residueCandidates B L T H M τ C (xbc B u))
        (xbE (xbc B u)) (xbc B u) then 1 else 0
    rw [hs,xeZ,hd]
    rfl
  calc
    _ = xax B (fun u => F (xbc B u)):=
      congrArg (xax B) (funext hF)
    _ = xad (xaQ B) F:=by
      rw [xax,xeX B (fun r _ => F r)]
      simp only [xbT _ (xeU B)]
    _ = xaj (xaQ B) (fun r =>
        xcU (I (xbE r)) (xbE r) r):=
      (xbK _ _).symm
    _ ≤ _:=xiH hB hT hM hP hsize hhalf I
      (fun _ _ he => (xaW.mp he).2) (fun _ => hcard _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset PublishedInputs Classical
theorem xoR {B M:ℕ}
    [∀ p:xaa B,NeZero p.val]
    (hsize : ∀ p ∈ xaa B,M < p) (F:xaD B M → ℝ) :
    xad (xaQ B) (fun r => F (xbE r)) =
      ∑ S:xaD B M,xcX univ
        (fun p:xaa B => fun _:Fin M => 1/(p.val:ℝ)) S*F S:=by
  have ht:=xfy
    (fun (p:xaa B) (_:ZMod p.val) => 1/(p.val:ℝ))
    (fun p:xaa B => xas M p.val) (fun S => (F S:ℂ))
  simp only [xfm M _ (hsize _ (Subtype.property _))] at ht
  exact_mod_cast ht.symm
theorem xiR {B M:ℕ}
    (hsize : ∀ p ∈ xaa B,M < p) (F:xaD B M → ℝ) :
    xax B (fun u => F (xbB B M u)) =
      ∑ S:xaD B M,xcX univ
        (fun p:xaa B => fun _:Fin M => 1/(p.val:ℝ)) S*F S:=by
  let : ∀ p:xaa B,NeZero p.val:=
    fun p => ⟨(xao B p.val p.property).ne_zero⟩
  have hh:=xeX B (fun r _ => F (xbE r))
  change xax B (fun u => F (xbE (xbc B u))) = _ at hh
  simp only [xeZ,xbT _ (xeU B)] at hh
  exact hh.trans (xoR hsize F)
theorem xiQ {B M:ℕ}
    (hB:1 < B) (hM:M ≤ B^2) (hsize : ∀ p ∈ xaa B,M < p)
    (F:xaD B M → ℝ) {C:ℝ} (hC:0 ≤ C)
    (hF : ∀ S,|F S| ≤ C*(B:ℝ)^10) :
    |xax B (fun u => F (xbB B M u))-
      xad (xal (fun _:Fin M => xam B))
        (fun S => F ((xcy B M).symm S))| ≤ 2*C/(B:ℝ):=by
  have hc:=xgs hB hM F hC hF
  rw [xfp M (xaa B) (xao B) hsize] at hc
  rw [← xiR hsize F] at hc
  have ht:=xgo (fun S => F ((xcy B M).symm S))
  simp only [Equiv.symm_apply_apply] at ht
  rwa [ht] at hc
theorem xfg (B:ℕ) (f g:ℕ → ℝ) :
    xax B (fun u => f u+g u) = xax B f+xax B g:=by
  simp only [xax,sum_add_distrib,add_div]
theorem xgd (B:ℕ) (c:ℝ) (f:ℕ → ℝ) :
    xax B (fun u => c*f u) = c*xax B f:=by
  simp only [xax,← mul_sum,mul_div_assoc]
theorem xiP (B:ℕ) {f g:ℕ → ℝ} (h : ∀ u,f u ≤ g u) :
    xax B f ≤ xax B g:=
  div_le_div_of_nonneg_right (sum_le_sum (fun u _ => h u)) (by positivity)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology
def xdv (B L T H M:ℕ) (τ C:ℝ) (i k:Fin M)
    (S:Fin M → Finset ℕ):Prop:=
  ∃ ab ∈ xdn B L τ C (S i) (S k),
    xaq B L T H τ C ((i,k),ab) ∧
    xcu B ((i,k),ab) S
theorem xnH {L:ℕ} (hL:1 ≤ L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M:ℕ),(T:ℝ) ≤ Real.exp B →
      (M:ℝ) ≤ Real.exp B → ∀ (i k:Fin M),
      ∀ a:({i,k} : Finset (Fin M)) → (xaa B).powerset,
      xaj (xal
        (fun _ : {s:Fin M // s ∉ ({i,k} : Finset (Fin M))} => xam B))
        (fun b => xdv B L T H M τ C i k
          (fun s => (xaA {i,k} a b s).val)) ≤
        (B:ℝ)^2*(M:ℝ)*(5*(B:ℝ)/(Real.log 2*xab B)):=by
  classical
  filter_upwards [xfu hL hτ hτsmall,eventually_ge_atTop 2] with B hcard hB
  intro C T H M hT hM i k a
  have hP:0 < xab B:=pow_pos (by omega) 1000
  let I:Finset (Fin M):={i,k}
  let S₁:=(a ⟨i,by simp⟩).val
  let S₂:=(a ⟨k,by simp⟩).val
  let J:=xdn B L τ C S₁ S₂
  let w:=xal (fun _ : {s:Fin M // s ∉ I} => xam B)
  let Z:=(M:ℝ)*(5*(B:ℝ)/(Real.log 2*xab B))
  have hZ:0 ≤ Z:=by dsimp [Z]; positivity
  have hJ:(J.card:ℝ) ≤ (B:ℝ)^2:=by
    have hn:J.card ≤ B*B:=by
      dsimp [J,xdn]
      rw [card_product]
      exact Nat.mul_le_mul (hcard C S₁) (hcard C S₂)
    simpa only [pow_two] using (show (J.card:ℝ) ≤ (B:ℝ)*B by exact_mod_cast hn)
  have hmerge₁ (b : {s:Fin M // s ∉ I} → (xaa B).powerset) :
      (xaA I a b i).val = S₁:=by simp [xaA,I,S₁]
  have hmerge₂ (b : {s:Fin M // s ∉ I} → (xaa B).powerset) :
      (xaA I a b k).val = S₂:=by simp [xaA,I,S₂]
  let E:=fun (ab:Finset ℕ × Finset ℕ) (b : {s:Fin M // s ∉ I} → (xaa B).powerset) =>
    xaq B L T H τ C ((i,k),ab) ∧
      xcu B ((i,k),ab) (fun s => (xaA I a b s).val)
  have hprob (ab:Finset ℕ × Finset ℕ):xaj w (E ab) ≤ Z:=by
    by_cases he:xaq B L T H τ C ((i,k),ab)
    · simpa only [E,he,true_and] using xmy hB hT hM hP he a
    · simpa only [E,he,false_and,xaj,ite_false,sum_const_zero] using hZ
  have hevent:(fun b => xdv B L T H M τ C i k
      (fun s => (xaA I a b s).val)) = (fun b => ∃ ab ∈ J,E ab b):=by
    funext b
    simp only [xdv,hmerge₁,hmerge₂,J,E]
  rw [hevent]
  calc
    _ ≤ ∑ ab ∈ J,xaj w (E ab):=xdm w
      (xbW _ (fun _ => xbv B)) J E
    _ ≤ ∑ _ab ∈ J,Z:=sum_le_sum (fun ab _ => hprob ab)
    _ = (J.card:ℝ)*Z:=by simp
    _ ≤ (B:ℝ)^2*Z:=mul_le_mul_of_nonneg_right hJ hZ
    _ = _:=by dsimp [Z]; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology
def xcI (B L T H M:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ):Prop:=
  ∃ e ∈ xai B L T H M τ C S,xcu B e S
open Classical in
theorem xmv {B L T H M:ℕ} {τ C:ℝ}
    {S:Fin M → Finset ℕ} (h:xcI B L T H M τ C S) :
    ∃ ik:Fin M × Fin M,xdv B L T H M τ C ik.1 ik.2 S:=by
  obtain ⟨e,he,hw⟩:=h
  obtain ⟨hs,ha⟩:=xaW.mp he
  refine ⟨e.1,e.2,?_,ha,hw⟩
  simpa only [xdn,Finset.product_eq_sprod,mem_product] using hs
open Classical in
theorem xnI {L:ℕ} (hL:1 ≤ L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M:ℕ),(T:ℝ) ≤ Real.exp B → (M:ℝ) ≤ Real.exp B → ∀ (i k:Fin M),
      xaj (xal (fun _:Fin M => xam B))
        (fun S => xdv B L T H M τ C i k (fun s => (S s).val)) ≤
        (B:ℝ)^2*(M:ℝ)*(5*(B:ℝ)/(Real.log 2*xab B)):=by
  filter_upwards [xnH hL hτ hτsmall] with B hB
  intro C T H M hT hM i k
  apply xig _
    (fun _ => xbv B)
    (fun _ => xcC B) {i,k}
  exact hB C T H M hT hM i k
open Classical in
theorem xmw {L:ℕ} (hL:1 ≤ L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M:ℕ),(T:ℝ) ≤ Real.exp B → (M:ℝ) ≤ Real.exp B →
      xaj (xal (fun _:Fin M => xam B))
        (fun S => xcI B L T H M τ C (fun s => (S s).val)) ≤
        5*(M:ℝ)^3*(B:ℝ)^3/(Real.log 2*xab B):=by
  filter_upwards [xnI hL hτ hτsmall] with B hB
  intro C T H M hT hM
  let w:=xal (fun _:Fin M => xam B)
  have hw : ∀ S,0 ≤ w S:=xbW _ (fun _ => xbv B)
  calc
    _ ≤ xaj w (fun S => ∃ ik:Fin M × Fin M,
        xdv B L T H M τ C ik.1 ik.2 (fun s => (S s).val)):=by
      apply xhb w hw
      intro S hS
      exact xmv hS
    _ ≤ ∑ ik:Fin M × Fin M,xaj w
        (fun S => xdv B L T H M τ C ik.1 ik.2 (fun s => (S s).val)):=
      xdB w hw _
    _ ≤ ∑ _ik:Fin M × Fin M,(B:ℝ)^2*(M:ℝ)*(5*(B:ℝ)/(Real.log 2*xab B)):=
      sum_le_sum (fun ik _ => hB C T H M hT hM ik.1 ik.2)
    _ = _:=by simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xgH {B M N:ℕ} (hM:M ≤ B^2) (hN:N ≤ M^2*B^2) :
    N ≤ B^6:=by
  calc
    N ≤ M^2*B^2:=hN
    _ ≤ (B^2)^2*B^2:=Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM 2)
    _ = B^6:=by ring
theorem xoZ {B M N:ℕ} (hB:1 ≤ B)
    (hM:M ≤ B^2) (hN:N ≤ M^2*B^2) {U D:ℝ}
    (hU:U ≤ 1/(xab B:ℝ))
    (hD:D ≤ (N:ℝ)*(2+5*(M:ℝ)+8*N)*(B:ℝ)/(Real.log 2*xab B)) :
    8*((N:ℝ)+(M:ℝ))^2*U+6*(N:ℝ)*D ≤
      212*(B:ℝ)^19/(xab B:ℝ):=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hB)
  have hB1:(1:ℝ) ≤ B:=by exact_mod_cast hB
  have hP:(0:ℝ) < xab B:=by
    exact_mod_cast (pow_pos (lt_of_lt_of_le Nat.zero_lt_one hB) 1000)
  have hn:(N:ℝ) ≤ (B:ℝ)^6:=by exact_mod_cast xgH hM hN
  have hm:(M:ℝ) ≤ (B:ℝ)^6:=by
    exact (show (M:ℝ) ≤ (B:ℝ)^2 by exact_mod_cast hM).trans
      (pow_le_pow_right₀ hB1 (by norm_num:2 ≤ 6))
  have hb6:(1:ℝ) ≤ (B:ℝ)^6:=one_le_pow₀ hB1
  have hlog:(1/2:ℝ) ≤ Real.log 2:=by have h:=Real.log_two_gt_d9; linarith
  have hrec:1/(Real.log 2*xab B) ≤ 2/(xab B:ℝ):=by
    have hh:(xab B:ℝ)/2 ≤ Real.log 2*xab B:=by nlinarith
    calc
      _ ≤ 1/((xab B:ℝ)/2):=one_div_le_one_div_of_le (by positivity) hh
      _ = _:=by ring
  have hd:D ≤ 30*(B:ℝ)^13/(xab B:ℝ):=by
    calc
      D ≤ (N:ℝ)*(2+5*(M:ℝ)+8*N)*(B:ℝ)*(1/(Real.log 2*xab B)):=by
        convert! hD using 1; ring
      _ ≤ (B:ℝ)^6*(15*(B:ℝ)^6)*(B:ℝ)*(2/(xab B:ℝ)):=by
        gcongr
        nlinarith
      _ = _:=by ring
  have hf:8*((N:ℝ)+(M:ℝ))^2*U ≤ 32*(B:ℝ)^19/(xab B:ℝ):=by
    calc
      _ ≤ 8*((N:ℝ)+(M:ℝ))^2*(1/(xab B:ℝ)):=by gcongr
      _ ≤ 8*(2*(B:ℝ)^6)^2*(1/(xab B:ℝ)):=by gcongr; linarith
      _ = 32*(B:ℝ)^12/(xab B:ℝ):=by ring
      _ ≤ _:=by gcongr; norm_num
  have hg:6*(N:ℝ)*D ≤ 180*(B:ℝ)^19/(xab B:ℝ):=by
    calc
      _ ≤ 6*(N:ℝ)*(30*(B:ℝ)^13/(xab B:ℝ)):=by gcongr
      _ ≤ 6*(B:ℝ)^6*(30*(B:ℝ)^13/(xab B:ℝ)):=by gcongr
      _ = _:=by ring
  calc
    _ ≤ 32*(B:ℝ)^19/(xab B:ℝ)+180*(B:ℝ)^19/(xab B:ℝ):=
      add_le_add hf hg
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xdy {B M p:ℕ} (hB:2 ≤ B) (hM:M ≤ B^2)
    (hp:p ∈ xaa B):M < p ∧ 2*M ≤ p:=by
  have hcut:xab B < p:=by exact_mod_cast (mem_filter.mp hp).2
  have hpow:2*M ≤ xab B:=by
    change 2*M ≤ B^1000
    have hmul:B*B^2 = B^3:=by rw [pow_succ]; exact Nat.mul_comm _ _
    have hpower:B^3 ≤ B^1000:=
      pow_le_pow_right₀ (show 1 ≤ B from Nat.le_trans (by decide:1 ≤ 2) hB)
        (show (3:ℕ) ≤ 1000 by decide)
    exact (Nat.mul_le_mul_left 2 hM).trans
      ((Nat.mul_le_mul_right (B^2) hB).trans (hmul.le.trans hpower))
  exact ⟨by omega,(hpow.trans hcut.le)⟩
theorem xiE {B L T H M:ℕ} {τ C:ℝ}
    {S:Fin M → Finset ℕ} (h : ¬ xcJ B L T H M τ C S) :
    Set.InjOn xbt (xai B L T H M τ C S:Set (xac M)):=by
  intro e he f hf hr
  by_contra hne
  exact h ⟨e,he,f,hf,hne,hr⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter PublishedInputs Classical
open scoped Topology
theorem xjs {B M:ℕ}
    (S:Fin M → (xaa B).powerset) :
    xaZ ((xcy B M).symm S) = (fun i => (S i).val):=by
  have h:=(xcy B M).apply_symm_apply S
  funext i
  exact congrArg Subtype.val (congrFun h i)
theorem xiU {L:ℕ} (hL:1 ≤ L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M:ℕ),
      (T:ℝ) ≤ Real.exp B → (M:ℝ) ≤ Real.exp B → M ≤ B^2 →
      xax B (fun u => (B:ℝ)^10 *
        (if xcI B L T H M τ C
          (fun i => xag B (u+(i.val+1))) then 1 else 0)) ≤
      (B:ℝ)^10*(5*(M:ℝ)^3*(B:ℝ)^3/(Real.log 2*xab B))+2/(B:ℝ):=by
  filter_upwards [xmw hL hτ hτsmall,eventually_ge_atTop 2]
    with B hprob hB
  intro C T H M hT hMexp hM
  let F:=fun S:xaD B M => (B:ℝ)^10 *
    (if xcI B L T H M τ C (xaZ S) then (1:ℝ) else 0)
  have hcap S : |F S| ≤ 1*(B:ℝ)^10:=by
    dsimp only [F]
    split_ifs <;> simp [abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) B) 10)]
  have hsize : ∀ p ∈ xaa B,M < p:=
    fun _ hp => (xdy hB hM hp).1
  have hc:=xiQ (by omega:1 < B) hM hsize F
    (C:=1) (by norm_num) hcap
  have hleft:xax B (fun u => F (xbB B M u)) =
      xax B (fun u => (B:ℝ)^10 *
        (if xcI B L T H M τ C
          (fun i => xag B (u+(i.val+1))) then 1 else 0)):=by
    apply congrArg (xax B)
    funext u
    have hs:xaZ (xbB B M u) =
        (fun i => xag B (u+(i.val+1))):=
      funext (xfI B M u)
    dsimp only [F]
    rw [hs]
  have hright:xad (xal (fun _:Fin M => xam B))
      (fun S => F ((xcy B M).symm S)) =
      (B:ℝ)^10*xaj (xal (fun _:Fin M => xam B))
        (fun S => xcI B L T H M τ C (fun i => (S i).val)):=by
    simp only [F,xjs,xbK,
      xcP]
  rw [hleft,hright] at hc
  have hp:=mul_le_mul_of_nonneg_left (hprob C T H M hT hMexp)
    (pow_nonneg (Nat.cast_nonneg (α:=ℝ) B) 10)
  have hu:=(le_abs_self _).trans hc
  simp only [mul_one] at hu
  linarith only [hp,hu]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology
noncomputable def xeb (B L T H M:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ):ℝ:=
  let I:=xai B L T H M τ C S
  ∑ R,|xck B I S R-
    xcl I (fun p:xaa B => fun _ => 1/(p.val:ℝ)) R|
theorem xpq {B L T H M:ℕ} {τ C:ℝ}
    (S:Fin M → Finset ℕ) (hsize : ∀ p ∈ xaa B,M < p) :
    xeb B L T H M τ C S ≤ 2:=by
  let I:=xai B L T H M τ C S
  let a:=fun p:xaa B => @xcj M I S p.val
    ⟨xao B p.val p.property⟩
  let b:=fun p:xaa B => fun R:I.powerset =>
    xaf I (fun _ => 1/(p.val:ℝ)) R.val
  have ha (p:xaa B) (R:I.powerset):0 ≤ a p R:=by
    let:Fact p.val.Prime:=⟨xao B p.val p.property⟩
    exact xfR I S p.val R
  have haone (p:xaa B) : ∑ R,a p R = 1:=by
    let:Fact p.val.Prime:=⟨xao B p.val p.property⟩
    exact xfS I S p.val (hsize p.val p.property)
  have hb (p:xaa B) (R:I.powerset):0 ≤ b p R:=by
    apply xbZ (mem_powerset.mp R.property)
    intro _ _
    have hp:(1:ℝ) ≤ p.val:=by exact_mod_cast (xao B p.val p.property).one_le
    exact ⟨by positivity,(div_le_one (by linarith)).mpr hp⟩
  have hbone (p:xaa B) : ∑ R,b p R = 1:=
    (sum_coe_sort _ _).trans (xcM _ _)
  exact xme (xak a) (xak b)
    (xdC a ha) (xdC b hb)
    (xdP a haone) (xdP b hbone)
open Classical in
theorem xpr {L:ℕ} (hL:1 ≤ L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M:ℕ) (S:Fin M → Finset ℕ),
      (T:ℝ) ≤ Real.exp B → (M:ℝ) ≤ Real.exp B → M ≤ B^2 →
      xeb B L T H M τ C S ≤
        212*(B:ℝ)^19/(xab B:ℝ)+
        2*(B:ℝ)^6*xcD B S+
        if xcJ B L T H M τ C S then 2 else 0:=by
  filter_upwards [xfl hL hτ hτsmall,eventually_ge_atTop 2] with B hcard hB
  intro C T H M S hT hMexp hM
  have ho:0 ≤ xcD B S:=by
    unfold xcD
    exact sum_nonneg (fun _ _ => by split_ifs <;> positivity)
  by_cases hr:xcJ B L T H M τ C S
  · rw [if_pos hr]
    exact (xpq S (fun p hp => (xdy hB hM hp).1)).trans
      (le_add_of_nonneg_left (by positivity))
  · rw [if_neg hr,add_zero]
    let I:=xai B L T H M τ C S
    have hP:0 < xab B:=pow_pos (by omega) 1000
    have hs:(∑ p ∈ xaa B,1/(p:ℝ)^2) ≤ 1/(xab B:ℝ):=
      xec _ hP.ne' (fun p hp => by exact_mod_cast (mem_filter.mp hp).2)
    have hd:=xkg hB hT hMexp hP I
      (fun _ he => (xaW.mp he).2) (xiE hr)
    have hn:(I.card:ℝ) ≤ (B:ℝ)^6:=by
      exact_mod_cast xgH hM (hcard C T H M S)
    exact (xpt I S
      (fun p hp => (xdy hB hM hp).1)
      (fun p hp => (xdy hB hM hp).2)).trans
      (add_le_add (xoZ (by omega) hM (hcard C T H M S) hs hd)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num)) ho))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology
open Classical in
theorem xje {L:ℕ} (hL:1 ≤ L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M:ℕ),0 < T →
      (T:ℝ) ≤ Real.exp B → (M:ℝ) ≤ Real.exp B → M ≤ B^2 →
      xad (xal (fun _:Fin M => xam B))
        (fun S => xeb B L T H M τ C (fun i => (S i).val)) ≤
        212*(B:ℝ)^19/(xab B:ℝ)+
        2*(B:ℝ)^6*(M:ℝ)/(xab B:ℝ)+
        2*((M:ℝ)^3*(B:ℝ)^2/((T:ℝ)*Real.exp B)):=by
  filter_upwards [xpr hL hτ hτsmall,
    xoN hL hτ hτsmall,eventually_ge_atTop 2]
    with B hpoint hrepeat hB
  intro C T H M hT hTexp hMexp hM
  let w:=xal (fun _:Fin M => xam B)
  have hw : ∀ S,0 ≤ w S:=xbW _ (fun _ => xbv B)
  have hwone : ∑ S,w S = 1:=xfb _ (fun _ => xcC B)
  have hind:xad w (fun S =>
      if xcJ B L T H M τ C (fun i => (S i).val) then 2 else 0) =
      2*xaj w (fun S => xcJ B L T H M τ C (fun i => (S i).val)):=by
    unfold xad xaj
    dsimp only
    rw [mul_sum]
    apply sum_congr rfl
    intro S _
    by_cases h:xcJ B L T H M τ C (fun i => (S i).val) <;> simp [h,mul_comm]
  have hs:(∑ p ∈ xaa B,1/(p:ℝ)^2) ≤ 1/(xab B:ℝ):=
    xec _ (pow_ne_zero _ (by omega))
      (fun p hp => by exact_mod_cast (mem_filter.mp hp).2)
  have hoc:xad w (fun S => xcD B (fun i => (S i).val)) ≤
      (M:ℝ)/(xab B:ℝ):=
    (xmS B M).trans (by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg M))
  calc
    _ ≤ xad w (fun S =>
        212*(B:ℝ)^19/(xab B:ℝ)+
        2*(B:ℝ)^6*xcD B (fun i => (S i).val)+
        if xcJ B L T H M τ C (fun i => (S i).val) then 2 else 0):=
      xbJ w hw (fun S => hpoint C T H M _ hTexp hMexp hM)
    _ = 212*(B:ℝ)^19/(xab B:ℝ)+
        2*(B:ℝ)^6*xad w (fun S => xcD B (fun i => (S i).val))+
        2*xaj w (fun S => xcJ B L T H M τ C (fun i => (S i).val)):=by
      rw [xdO,xdO,xbT w hwone,
        xcP,hind]
    _ ≤ _:=by
      have ha:=mul_le_mul_of_nonneg_left hoc (show 0 ≤ 2*(B:ℝ)^6 by positivity)
      have hb:=mul_le_mul_of_nonneg_left (hrepeat C T H M hT) (show (0:ℝ) ≤ 2 by norm_num)
      convert! add_le_add (add_le_add le_rfl ha) hb using 1
      ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
noncomputable def xcA (B:ℕ):ℝ:=
  214*(B:ℝ)^19/(xab B:ℝ)+2*(B:ℝ)^8/Real.exp B
theorem xlm {B T M:ℕ} (hB:1 ≤ B) (hT:0 < T) (hM:M ≤ B^2) :
    212*(B:ℝ)^19/(xab B:ℝ)+
      2*(B:ℝ)^6*(M:ℝ)/(xab B:ℝ)+
      2*((M:ℝ)^3*(B:ℝ)^2/((T:ℝ)*Real.exp B)) ≤ xcA B:=by
  have hB1:(1:ℝ) ≤ B:=by exact_mod_cast hB
  have hMr:(M:ℝ) ≤ (B:ℝ)^2:=by exact_mod_cast hM
  have hTr:(1:ℝ) ≤ T:=by exact_mod_cast hT
  have hp:(0:ℝ) ≤ xab B:=Nat.cast_nonneg _
  have hmid:2*(B:ℝ)^6*(M:ℝ)/(xab B:ℝ) ≤
      2*(B:ℝ)^19/(xab B:ℝ):=by
    calc
      _ ≤ 2*(B:ℝ)^6*(B:ℝ)^2/(xab B:ℝ):=by gcongr
      _ = 2*(B:ℝ)^8/(xab B:ℝ):=by ring
      _ ≤ _:=by gcongr; norm_num
  have hlast:2*((M:ℝ)^3*(B:ℝ)^2/((T:ℝ)*Real.exp B)) ≤ 2*(B:ℝ)^8/Real.exp B:=by
    calc
      _ ≤ 2*(((B:ℝ)^2)^3*(B:ℝ)^2/((T:ℝ)*Real.exp B)):=by gcongr
      _ = 2*((B:ℝ)^8/((T:ℝ)*Real.exp B)):=by ring
      _ ≤ 2*((B:ℝ)^8/(1*Real.exp B)):=by gcongr
      _ = _:=by ring
  calc
    _ ≤ (212*(B:ℝ)^19/(xab B:ℝ)+2*(B:ℝ)^19/(xab B:ℝ))+
        2*(B:ℝ)^8/Real.exp B:=add_le_add (add_le_add le_rfl hmid) hlast
    _ = _:=by unfold xcA; ring
theorem xln :
    Tendsto (fun B:ℕ => (B:ℝ)^10*xcA B) atTop (𝓝 0):=by
  have hp:=(xey (k:=29) (by norm_num)).comp
    tendsto_natCast_atTop_atTop
  have he:=((isLittleO_pow_exp_pos_mul_atTop 18 (by norm_num:(0:ℝ) < 1)).tendsto_div_nhds_zero).comp
    tendsto_natCast_atTop_atTop
  have he' : Tendsto (fun B:ℕ => (B:ℝ)^18/Real.exp B) atTop (𝓝 0):=by
    simpa only [Function.comp_def,one_mul] using he
  have hp' : Tendsto (fun B:ℕ => (B:ℝ)^29/(xab B:ℝ)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,xab,Nat.cast_pow] using hp
  have hh:=(hp'.const_mul 214).add (he'.const_mul 2)
  simp only [mul_zero,add_zero] at hh
  apply hh.congr'
  filter_upwards [] with B
  unfold xcA
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology
theorem xgX {Ω:Type*} [Fintype Ω]
    (w f:Ω → ℝ) (hw : ∀ x,0 ≤ w x) :
    |xad w f| ≤ xad w (fun x => |f x|):=by
  unfold xad
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x _
  rw [abs_mul,abs_of_nonneg (hw x)]
theorem xlW {Ω:Type*} [Fintype Ω]
    (w v f:Ω → ℝ) {L:ℝ} (hf : ∀ x,|f x| ≤ L) :
    |xad w f-xad v f| ≤ L*(∑ x,|w x-v x|):=by
  unfold xad
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ x,|w x*f x-v x*f x|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ x,|w x-v x| * L:=by
      apply sum_le_sum
      intro x _
      rw [← sub_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)
    _ = _:=by rw [← sum_mul,mul_comm]
theorem xpv {B L T H M:ℕ} {τ C:ℝ}
    (S:Fin M → Finset ℕ)
    (F:(xai B L T H M τ C S → (xaa B).powerset) → ℝ)
    {K:ℝ} (hF : ∀ R,|F R| ≤ K) :
    |xad (xck B (xai B L T H M τ C S) S)
        (fun R => F (xaR (xai B L T H M τ C S) (xaa B) R))-
      xad (xal
        (fun _:xai B L T H M τ C S => xam B)) F| ≤
      K*xeb B L T H M τ C S:=by
  let I:=xai B L T H M τ C S
  have hind:xad (xal (fun _:I => xam B)) F =
      xad (xcl I (fun p:xaa B => fun _ => 1/(p.val:ℝ)))
        (fun R => F (xaR I (xaa B) R)):=
    (xoc I (xaa B) (fun p => 1/(p:ℝ)) F).symm
  rw [hind]
  exact xlW _ _ _ (fun R => hF (xaR I (xaa B) R))
open Classical in
theorem xjf {L:ℕ} (hL:1 ≤ L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M:ℕ),0 < T →
      (T:ℝ) ≤ Real.exp B → (M:ℝ) ≤ Real.exp B → M ≤ B^2 →
      ∀ F:(S:Fin M → (xaa B).powerset) →
        (xai B L T H M τ C (fun i => (S i).val) → (xaa B).powerset) → ℝ,
      (∀ S R,|F S R| ≤ (B:ℝ)^10) →
      |xad (xal (fun _:Fin M => xam B))
        (fun S => xad
          (xck B (xai B L T H M τ C (fun i => (S i).val))
            (fun i => (S i).val))
          (fun R => F S (xaR
            (xai B L T H M τ C (fun i => (S i).val)) (xaa B) R)))-
       xad (xal (fun _:Fin M => xam B))
        (fun S => xad (xal
          (fun _:xai B L T H M τ C (fun i => (S i).val) => xam B)) (F S))| ≤
        (B:ℝ)^10*xcA B:=by
  filter_upwards [xje hL hτ hτsmall,eventually_ge_atTop 1] with B hB hB1
  intro C T H M hT hTexp hMexp hM F hF
  let w:=xal (fun _:Fin M => xam B)
  have hw : ∀ S,0 ≤ w S:=xbW _ (fun _ => xbv B)
  rw [← xfv]
  apply (xgX w _ hw).trans
  calc
    _ ≤ xad w (fun S => (B:ℝ)^10*
        xeb B L T H M τ C (fun i => (S i).val)):=
      xbJ w hw (fun S => xpv _ (F S) (hF S))
    _ = (B:ℝ)^10*xad w
        (fun S => xeb B L T H M τ C (fun i => (S i).val)):=xcP _ _ _
    _ ≤ _:=mul_le_mul_of_nonneg_left
      ((hB C T H M hT hTexp hMexp hM).trans (xlm hB1 hT hM))
      (by positivity)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open PublishedInputs
open scoped Topology
theorem xkq {ι κ:Type*} [Fintype ι] [DecidableEq κ]
    (row col:ι → κ) (v:ι → ℝ) (hv : ∀ e,0 ≤ v e) (i k:κ) :
    0 ≤ xaB row col v i k:=by
  apply sum_nonneg
  intro e _
  apply add_nonneg <;> split_ifs <;> first | exact hv e | exact le_rfl
theorem xks {ι κ:Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (row col:ι → κ) (v:ι → ℝ) :
    (∑ i,∑ k,xaB row col v i k) = 2*∑ e,v e:=by
  have h:=xgA row col v (fun _ => 1) (fun _ => 1)
  simp only [xbn,mul_one,one_add_one_eq_two] at h
  rw [← sum_mul] at h
  exact h.trans (mul_comm _ _)
theorem xgz {ι κ:Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (row col:ι → κ) (v:ι → ℝ) (hv : ∀ e,0 ≤ v e ∧ v e ≤ 1) :
    (∑ i,∑ k,|xaB row col v i k|) ≤ 2*(Fintype.card ι:ℝ):=by
  simp_rw [abs_of_nonneg (xkq row col v (fun e => (hv e).1) _ _)]
  rw [xks]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (sum_le_sum (fun e _ => (hv e).2)).trans_eq (by simp)
theorem xkv {M:ℕ} (B L:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xac M → ℝ)
    (hχ : ∀ e,0 ≤ χ e) (e:xac M) :
    0 ≤ xaS B L τ C S χ e:=by
  exact xes _ _ (xbv B)
    (fun R => xeN B L τ C S χ hχ e R.val)
theorem xkB {L:ℕ} (hL:1 ≤ L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (M:ℕ) (S:Fin M → Finset ℕ)
      (χ:xac M → ℝ),(∀ e,0 ≤ χ e ∧ χ e ≤ 1) →
      (∀ e R,xaK B L τ C S χ e R ≤ 1) ∧
      (∀ e,xaS B L τ C S χ e ≤ 1):=by
  filter_upwards [xgD hL hτ hτsmall,eventually_ge_atTop 1] with B hB hB1
  intro C M S χ hχ
  have hw (e:xac M) (R:Finset ℕ) :
      xaK B L τ C S χ e R ≤ 1:=
    (hB C M S χ (fun e => (hχ e).2) e R).trans
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hB1) (by norm_num))
  refine ⟨hw,?_⟩
  intro e
  exact (xbJ _ (xbv B)
    (fun R => hw e R.val)).trans_eq (by
      simp only [xad,mul_one,xcC])
theorem xgI {L:ℕ} (hL:1 ≤ L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M:ℕ) (S:Fin M → Finset ℕ)
      (χ:xac M → ℝ),(∀ e,0 ≤ χ e ∧ χ e ≤ 1) →
      (∑ i,∑ k,|xbh B L T H M τ C S χ i k|) ≤
        2*(M:ℝ)^2*(B:ℝ)^2 ∧
      ∀ R,(∑ i,∑ k,|xcd B L T H M τ C S χ R i k|) ≤
        2*(M:ℝ)^2*(B:ℝ)^2:=by
  filter_upwards [xfl hL hτ hτsmall,
    xkB hL hτ hτsmall] with B hcard hweight
  intro C T H M S χ hχ
  have hcount:(Fintype.card (xai B L T H M τ C S):ℝ) ≤ (M:ℝ)^2*(B:ℝ)^2:=by
    simpa only [Fintype.card_coe,Nat.cast_mul,Nat.cast_pow] using
      (show ((xai B L T H M τ C S).card:ℝ) ≤ (M^2*B^2:ℕ) by
        exact_mod_cast hcard C T H M S)
  have hb:=hweight C M S χ hχ
  constructor
  · exact (xgz
      (fun e:xai B L T H M τ C S => e.val.1.1)
      (fun e:xai B L T H M τ C S => e.val.1.2)
      (fun e:xai B L T H M τ C S => xaS B L τ C S χ e.val)
      (fun e =>
      ⟨xkv B L τ C S χ (fun e => (hχ e).1) e.val,hb.2 e.val⟩)).trans
      (by nlinarith only [hcount])
  · intro R
    exact (xgz
      (fun e:xai B L T H M τ C S => e.val.1.1)
      (fun e:xai B L T H M τ C S => e.val.1.2)
      (fun e:xai B L T H M τ C S => xaK B L τ C S χ e.val (R e).val)
      (fun e =>
      ⟨xeN B L τ C S χ (fun e => (hχ e).1) e.val (R e).val,
        hb.1 e.val (R e).val⟩)).trans (by nlinarith only [hcount])
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xhu {ι:Type*} [Fintype ι] [DecidableEq ι] (K:ι → ι → ℝ) :
    0 ≤ xaV K:=div_nonneg (xnf K) (Nat.cast_nonneg _)
theorem xhv {ι:Type*} [Fintype ι] (K L:ι → ι → ℝ) :
    (∑ i,∑ j,|K i j-L i j|) ≤ (∑ i,∑ j,|K i j|)+(∑ i,∑ j,|L i j|):=by
  simp only [← sum_add_distrib]
  exact sum_le_sum (fun i _ => sum_le_sum (fun j _ => abs_sub (K i j) (L i j)))
theorem xeP {L:ℕ} (hL:1 ≤ L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M:ℕ),0 < M → M ≤ B^2 →
      ∀ (S:Fin M → Finset ℕ) (χ:xac M → ℝ),
      (∀ e,0 ≤ χ e ∧ χ e ≤ 1) → ∀ R,
      |xaV (fun i k => xcd B L T H M τ C S χ R i k-
        xbh B L T H M τ C S χ i k)| ≤ (B:ℝ)^10:=by
  filter_upwards [xgI hL hτ hτsmall,eventually_ge_atTop 2]
    with B hmass hB
  intro C T H M hM0 hM S χ hχ R
  obtain ⟨hlat,hind⟩:=hmass C T H M S χ hχ
  let K:=fun i k => xcd B L T H M τ C S χ R i k-
    xbh B L T H M τ C S χ i k
  have habs:(∑ i,∑ k,|K i k|) ≤ 4*(M:ℝ)^2*(B:ℝ)^2:=
    (xhv _ _).trans (by linarith [hind R,hlat])
  have hm1:(1:ℝ) ≤ M:=by exact_mod_cast hM0
  have hm2:(M:ℝ) ≤ (B:ℝ)^2:=by exact_mod_cast hM
  have hb2:(2:ℝ) ≤ B:=by exact_mod_cast hB
  have hb1:(1:ℝ) ≤ B:=by linarith
  have hb4:(4:ℝ) ≤ (B:ℝ)^4:=by
    have hsq:(4:ℝ) ≤ (B:ℝ)^2:=by nlinarith
    exact hsq.trans (pow_le_pow_right₀ hb1 (by norm_num:2 ≤ 4))
  rw [abs_of_nonneg (xhu _)]
  calc
    xaV K ≤ xex K:=xht K
    _ ≤ (4*(M:ℝ)^2*(B:ℝ)^2)/(M:ℝ):=by
      simpa only [xex,Fintype.card_fin] using
        div_le_div_of_nonneg_right habs (Nat.cast_nonneg M)
    _ ≤ 4*(M:ℝ)^2*(B:ℝ)^2:=div_le_self (by positivity) hm1
    _ ≤ 4*((B:ℝ)^2)^2*(B:ℝ)^2:=by gcongr
    _ = 4*(B:ℝ)^6:=by ring
    _ ≤ (B:ℝ)^4*(B:ℝ)^6:=mul_le_mul_of_nonneg_right hb4 (by positivity)
    _ = (B:ℝ)^10:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open PublishedInputs
open scoped Topology
noncomputable def xce (B L:ℕ) (τ C:ℝ):ℝ:=
  xad (xam B)
    (fun R => xaL B L τ C R.val)
theorem xoG (B L:ℕ) (τ C:ℝ) (S:Finset ℕ) :
    xaL B L τ C S ≤ xbr B S:=by
  unfold xaL
  split_ifs
  · exact le_rfl
  · unfold xbr
    exact mul_nonneg (Real.rpow_nonneg (by unfold xay; positivity) _) (by positivity)
theorem xmU (B:ℕ) :
    xad (xam B) (fun R => xbr B R.val) =
      xay B^(1/2:ℝ)*xbm (xaa B) (1/2):=by
  have he:=xeH (xaa B)
    (fun p => 1/(p:ℝ)) (fun _ => (1/2:ℝ))
  simp only [prod_const] at he
  have hlocal (p:ℕ):1-1/(p:ℝ)+1/(p:ℝ)*(1/2) = 1-(1/2)/(p:ℝ):=by ring
  simp_rw [hlocal] at he
  unfold xad xam
  change (∑ x:(xaa B).powerset,
    (fun R:Finset ℕ => xaf (xaa B) (fun p => 1/(p:ℝ)) R *
      xbr B R) x.val) = _
  calc
    _ = ∑ R ∈ (xaa B).powerset,
        xaf (xaa B) (fun p => 1/(p:ℝ)) R*xbr B R:=
      Finset.sum_coe_sort _ _
    _ = xay B^(1/2:ℝ)*
        ∑ R ∈ (xaa B).powerset,
          xaf (xaa B) (fun p => 1/(p:ℝ)) R*(1/2:ℝ)^R.card:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro R _
      unfold xbr
      ring
    _ = _:=by rw [he]; rfl
theorem xfD (B L:ℕ) (τ C:ℝ) :
    0 ≤ xce B L τ C:=
  xes _ _ (xbv B)
    (fun R => xcF B L τ C R.val)
theorem xmK (hM:xaG) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ (L:ℕ) (τ C:ℝ),
      xce B L τ C ≤ K:=by
  let K:ℝ:=(4:ℝ)^(-(1/2:ℝ))+1
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  have ht:=xgj hM (z:=1/2) (by norm_num) (by norm_num)
  filter_upwards [ht.eventually (Iio_mem_nhds (show (4:ℝ)^(-(1/2:ℝ)) < K by
    dsimp [K]; linarith))] with B hB
  intro L τ C
  calc
    _ ≤ xad (xam B) (fun R => xbr B R.val):=
      xbJ _ (xbv B)
        (fun R => xoG B L τ C R.val)
    _ = xay B^(1/2:ℝ)*xbm (xaa B) (1/2):=
      xmU B
    _ ≤ K:=by simpa only [mul_comm] using hB.le
theorem xkt {M:ℕ} (B L:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xac M → ℝ)
    (e:xac M) :
    xaS B L τ C S χ e =
      (xat B L τ C (xah e)*
        xaL B L τ C (S e.1.1 \ e.2.1)*
        (xat B L τ C (xan e)*
          xaL B L τ C (S e.1.2 \ e.2.2))*
        xat B L τ C (xae e))/(B:ℝ)*χ e*
          xce B L τ C:=by
  unfold xaS xce xad xaK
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
theorem xkG {M:ℕ} (B L T H:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (w:xac M → ℝ) (i k:Fin M) :
    (∑ e ∈ xai B L T H M τ C S,
      if e.1 = (i,k) then w e else 0) =
      ∑ A ∈ xau B L τ C (S i),
        ∑ D ∈ xau B L τ C (S k),
          if xaq B L T H τ C ((i,k),(A,D))
          then w ((i,k),(A,D)) else 0:=by
  rw [← sum_filter]
  let J:=((xau B L τ C (S i)).product
    (xau B L τ C (S k))).filter
      (fun ab => xaq B L T H τ C ((i,k),ab))
  have heq:(∑ e ∈ (xai B L T H M τ C S).filter (fun e => e.1 = (i,k)),w e) =
      ∑ ab ∈ J,w ((i,k),ab):=by
    apply sum_bij (fun e _ => e.2)
    · intro e he
      obtain ⟨he,hpair⟩:=mem_filter.mp he
      obtain ⟨hs,ha⟩:=xaW.mp he
      apply mem_filter.mpr
      constructor
      · simp only [Finset.product_eq_sprod,mem_product]
        simpa only [hpair] using hs
      · have heq:e = ((i,k),e.2):=Prod.ext hpair rfl
        exact heq ▸ ha
    · intro e he f hf hef
      have hepair:=(mem_filter.mp he).2
      have hfpair:=(mem_filter.mp hf).2
      exact Prod.ext (hepair.trans hfpair.symm) hef
    · intro ab hab
      obtain ⟨hs,ha⟩:=mem_filter.mp hab
      refine ⟨((i,k),ab),?_,rfl⟩
      apply mem_filter.mpr
      refine ⟨xaW.mpr ⟨?_,ha⟩,rfl⟩
      simpa only [Finset.product_eq_sprod,mem_product] using hs
    · intro e he
      exact congrArg w (Prod.ext (mem_filter.mp he).2 rfl)
  rw [heq]
  dsimp [J]
  rw [sum_filter,sum_product]
open Classical in
theorem xhx {M:ℕ} (B L T H:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xac M → ℝ) (i k:Fin M) (hik:i < k) :
    xbh B L T H M τ C S χ i k =
      ∑ A ∈ xau B L τ C (S i),
        ∑ D ∈ xau B L τ C (S k),
          if xaq B L T H τ C ((i,k),(A,D))
          then xaS B L τ C S χ ((i,k),(A,D)) else 0:=by
  classical
  rw [← xkG B L T H τ C S (xaS B L τ C S χ) i k]
  unfold xbh xaB
  change (∑ e:xai B L T H M τ C S,
    (fun e:xac M =>
      (if i = e.1.1 then if k = e.1.2 then xaS B L τ C S χ e else 0 else 0)+
      (if i = e.1.2 then if k = e.1.1 then xaS B L τ C S χ e else 0 else 0)) e.val) = _
  trans ∑ e ∈ xai B L T H M τ C S,
    ((if i = e.1.1 then if k = e.1.2 then xaS B L τ C S χ e else 0 else 0)+
      (if i = e.1.2 then if k = e.1.1 then xaS B L τ C S χ e else 0 else 0))
  · exact sum_coe_sort (xai B L T H M τ C S)
      (fun (e:xac M) =>
        (if i = e.1.1 then if k = e.1.2 then xaS B L τ C S χ e else 0 else 0)+
        (if i = e.1.2 then if k = e.1.1 then xaS B L τ C S χ e else 0 else 0))
  · apply sum_congr rfl
    intro e he
    have heord:=(xaW.mp he).2.1
    have hback : ¬(i = e.1.2 ∧ k = e.1.1):=by
      rintro ⟨hi,hk⟩
      rw [← hi,← hk] at heord
      exact (not_lt_of_ge hik.le) heord
    have hpair:e.1 = (i,k) ↔ i = e.1.1 ∧ k = e.1.2:=by
      simp only [Prod.ext_iff]
      exact and_congr eq_comm eq_comm
    by_cases hi:i = e.1.1 <;> by_cases hk:k = e.1.2 <;>
      by_cases hi' : i = e.1.2 <;> by_cases hk' : k = e.1.1 <;>
      simp_all only [ite_true,ite_false,add_zero,not_true_eq_false,and_self,
        and_false,false_and,not_false_eq_true]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xdQ (Z j b:ℕ):Finset ℕ:=
  (xch Z).filter (fun p => ¬p ∣ j ∧ ¬p ∣ b)
theorem xmE (κ:ℝ) :
    ∀ᶠ B:ℕ in atTop,∀ Z j b:ℕ,j ≠ 0 → b ≠ 0 →
      (b:ℝ) ≤ Real.exp (κ*B) → Disjoint b.primeFactors (Nat.primesLE (xab B)) →
      (∏ p ∈ xdQ Z j b,(1 - xbx (xab B) p))^2 ≤
        xcG (xab B) Z^2*xaw 24 j*Real.exp 1:=by
  classical
  filter_upwards [xnl κ] with B hlarge
  intro Z j b hj hb hbsize hbrough
  let P:=xch Z
  let d:=fun p => 1 - xbV (xab B) p
  let f:=fun p => 1 - xbx (xab B) p
  have hP (p:ℕ) (hp:p ∈ P):p.Prime:=(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hd (p:ℕ) (_hp:p ∈ P):0 ≤ d p ∧ d p ≤ 1:=by
    have h:=xdd (xab B) p
    dsimp [d]
    constructor <;> linarith
  have hf (p:ℕ) (hp:p ∈ P):0 < f p ∧ f p ≤ 1:=by
    have h:=xdZ (xab B) p (hP p hp)
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hP p hp).two_le
    have hp0:(0:ℝ) < p:=by linarith
    have hinv:1/(p:ℝ) ≤ 1/2:=one_div_le_one_div_of_le (by norm_num) hp2
    dsimp [f]
    constructor <;> linarith
  have hjfactor:(∏ p ∈ P.filter (fun p => p ∣ j),(f p)⁻¹)^2 ≤ xaw 24 j:=
    xls P hP d hd hj
  let S:=P.filter (fun p => p ∣ b)
  have hS:S ⊆ b.primeFactors:=fun p hp =>
    (hP p (mem_filter.mp hp).1).mem_primeFactors (mem_filter.mp hp).2 hb
  have hcut (p:ℕ) (hp:p ∈ S):xab B ≤ p:=by
    by_contra h
    have hpP:p ∈ Nat.primesLE (xab B):=
      Nat.mem_primesLE.mpr ⟨Nat.le_of_lt (Nat.lt_of_not_ge h),hP p (mem_filter.mp hp).1⟩
    exact disjoint_left.mp hbrough (hS hp) hpP
  have hinv:=hlarge b S hb hbsize hS hcut
  have hbprod:(∏ p ∈ S,(f p)⁻¹) ≤ ∏ p ∈ S,(1 - 1/(p:ℝ))⁻¹:=by
    apply Finset.prod_le_prod
    · intro p hp
      exact inv_nonneg.mpr (hf p (mem_filter.mp hp).1).1.le
    · intro p hp
      have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hP p (mem_filter.mp hp).1).two_le
      have hinvp:1/(p:ℝ) ≤ 1/2:=one_div_le_one_div_of_le (by norm_num) hp2
      apply (inv_le_inv₀ (hf p (mem_filter.mp hp).1).1 (by linarith:0 < 1 - 1/(p:ℝ))).mpr
      have h:=(xdZ (xab B) p (hP p (mem_filter.mp hp).1)).2.1
      dsimp [f]
      linarith
  have hbfactor:(∏ p ∈ S,(f p)⁻¹)^2 ≤ Real.exp 1:=
    (pow_le_pow_left₀ (prod_nonneg (fun p hp => inv_nonneg.mpr (hf p (mem_filter.mp hp).1).1.le)) hbprod 2).trans hinv
  have hdelete:=xlr P (fun p => p ∣ j) (fun p => p ∣ b) f hf
  have hpost:(∏ p ∈ P,f p)^2*(∏ p ∈ P.filter (fun p => p ∣ j),(f p)⁻¹)^2 *
      (∏ p ∈ S,(f p)⁻¹)^2 ≤
      xcG (xab B) Z^2*xaw 24 j*Real.exp 1:=by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hjfactor (sq_nonneg _)
    · exact hbfactor
    · exact sq_nonneg _
    · exact mul_nonneg (sq_nonneg _) (zero_le_one.trans (xea (by norm_num) j))
  have hdelete' : (∏ p ∈ xdQ Z j b,f p)^2 ≤
      (∏ p ∈ P,f p)^2*(∏ p ∈ P.filter (fun p => p ∣ j),(f p)⁻¹)^2 *
        (∏ p ∈ S,(f p)⁻¹)^2:=by
    convert! hdelete using 1 <;> simp only [xdQ,P,S] <;> congr!
  exact hdelete'.trans hpost
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xco {k p:ℕ}
    (root:Fin k → ZMod p) (θ:Fin k → ℝ) (r:ZMod p):ℝ:=
  ∏ i ∈ univ.filter (fun i => root i = r),θ i
theorem xmC
    (hFord:PublishedInputs.xbe)
    (hM:PublishedInputs.xaG) {k:ℕ} (hk:0 < k) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ)
      (root : ∀ p:P,Fin k → ZMod p.val) (θ:P → Fin k → ℝ)
      (a b Z:ℕ),a ≤ b → 2 ≤ Z →
      (∀ p ∈ P,p.Prime ∧ p ≤ Z ∧ 2*k ≤ p) →
      (∀ p i,0 ≤ θ p i ∧ θ p i ≤ 1) →
      (∑ n ∈ Ico a b,∏ p:P,xco (root p) (θ p) (n:ZMod p.val)) ≤
      C*((b:ℝ) - a) *
        (∏ p:P,(∑ r ∈ range p.val,
          xco (root p) (θ p) (r:ZMod p.val))/p.val) +
        2*(Z+1:ℝ)*(Z:ℝ)^k:=by
  classical
  obtain ⟨C,hC,hbound⟩:=xor hFord hM hk
  refine ⟨C,hC,?_⟩
  intro P root θ a b Z hab hZ hP hθ
  let I:Finset (Fin k):=univ
  let Ω:={S:Finset (Fin k) // S ∈ I.powerset}
  let μ (p:P) (S:Ω):=xaf I (fun i => 1 - θ p i) S.val
  let A (p:P) (S:Ω):=S.val.image (root p)
  have hμ (p:P) (S:Ω):0 ≤ μ p S:=
    xbZ (mem_powerset.mp S.property) (by
      intro i _
      constructor <;> linarith [(hθ p i).1,(hθ p i).2])
  have hμ1 (p:P) : ∑ S:Ω,μ p S = 1:=by
    rw [I.powerset.sum_coe_sort (fun S => xaf I (fun i => 1 - θ p i) S)]
    exact xcM I _
  have hA (p:P) (S:Ω):(A p S).card ≤ k:=by
    calc
      _ ≤ S.val.card:=card_image_le
      _ ≤ I.card:=card_le_card (mem_powerset.mp S.property)
      _ = k:=by simp [I]
  have hpoint (p:P) (n:ℕ) :
      (∑ S:Ω,μ p S*(if (n:ZMod p.val) ∈ A p S then 0 else 1)) =
        xco (root p) (θ p) (n:ZMod p.val):=by
    change (∑ S:Ω,xaf I (fun i => 1 - θ p i) S.val *
      (if (n:ZMod p.val) ∈ S.val.image (root p) then 0 else 1)) = _
    rw [I.powerset.sum_coe_sort (fun S => xaf I (fun i => 1 - θ p i) S *
      (if (n:ZMod p.val) ∈ S.image (root p) then 0 else 1))]
    exact xgn I (root p) (θ p) n
  have hdensity (p:P) :
      (∑ S:Ω,μ p S*(1 - ((A p S).card:ℝ)/p.val)) =
        (∑ r ∈ range p.val,xco (root p) (θ p) (r:ZMod p.val))/p.val:=by
    let:NeZero p.val:=⟨(hP p.val p.property).1.ne_zero⟩
    have h:=xjm (show 0 < Fintype.card (ZMod p.val) by
      rw [ZMod.card]; exact (hP p.val p.property).1.pos) I (root p) (θ p)
    simp only [ZMod.card] at h
    change (∑ S:Ω,xaf I (fun i => 1 - θ p i) S.val *
      (1 - ((S.val.image (root p)).card:ℝ)/p.val)) = _
    rw [I.powerset.sum_coe_sort (fun S => xaf I (fun i => 1 - θ p i) S *
      (1 - ((S.image (root p)).card:ℝ)/p.val)),h]
    congr 1
    have hp:=xdq (fun r:ZMod p.val =>
      (xco (root p) (θ p) r:ℂ))
    exact_mod_cast hp
  have h:=hbound P (fun _ => Ω) μ A a b Z hab hZ hP hμ hμ1 hA
  simpa only [hpoint,hdensity] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xpG {p:ℕ} [NeZero p]
    (t:ℝ) (a b:ZMod p) (hab:a ≠ b) :
    (∑ x:ZMod p,xav t a x*xav t b x)/p ≤
      (1 - (1 - t)/p)^2:=by
  have hp0:(0:ℝ) < p:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  rw [xpF t t a b hab,ZMod.card]
  have heq:(1 - (1 - t)/(p:ℝ))^2 - ((p:ℝ) - 2+t+t)/p =
      ((1 - t)/p)^2:=by field_simp; ring
  nlinarith [sq_nonneg ((1 - t)/(p:ℝ))]
theorem xfZ {p:ℕ} [Fact p.Prime] (b j x:ZMod p) (hj:j ≠ 0) :
    b+j*x = 0 ↔ x = -b/j:=by
  rw [eq_div_iff hj]
  constructor <;> intro h <;> linear_combination h
open Classical in
theorem xhi {p:ℕ} (a b x:ZMod p) (t:ℝ) :
    xco ![a,b] (fun _ => t) x = xav t a x*xav t b x:=by
  unfold xco
  rw [prod_filter,Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,xav]
  apply congrArg₂ (fun u v:ℝ => u*v)
  · exact @ite_cond_congr ℝ (a = x) (x = a) _ (Classical.propDecidable (x = a)) t 1 (propext eq_comm)
  · exact @ite_cond_congr ℝ (b = x) (x = b) _ (Classical.propDecidable (x = b)) t 1 (propext eq_comm)
theorem xpP
    (hFord:PublishedInputs.xbe)
    (hM:PublishedInputs.xaG) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ) (θ:ℕ → ℝ) (j b u v Z:ℕ),
      u ≤ v → 2 ≤ Z →
      (∀ p ∈ P,p.Prime ∧ p ≤ Z ∧ 4 ≤ p ∧ ¬ p ∣ j ∧ ¬ p ∣ b) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p ≤ 1) →
      (∑ n ∈ Ico u v,∏ p ∈ P,
        xav (θ p) 0 (n:ZMod p) *
          xav (θ p) 0 ((b:ZMod p)+j*n)) ≤
        C*((v:ℝ) - u)*(∏ p ∈ P,(1 - (1 - θ p)/p))^2 +
          2*(Z+1:ℝ)*(Z:ℝ)^2:=by
  obtain ⟨C,hC,hbound⟩:=xmC hFord hM (by norm_num:0 < (2:ℕ))
  refine ⟨C,hC,?_⟩
  intro P θ j b u v Z huv hZ hP hθ
  classical
  let : ∀ p:P,Fact p.val.Prime:=fun p => ⟨(hP p.val p.property).1⟩
  let root:(p:P) → Fin 2 → ZMod p.val:=fun p => ![0,-(b:ZMod p.val)/(j:ZMod p.val)]
  let t:P → Fin 2 → ℝ:=fun p _ => θ p.val
  have hroot (p:P):(0:ZMod p.val) ≠ -(b:ZMod p.val)/(j:ZMod p.val):=by
    let:Fact p.val.Prime:=⟨(hP p.val p.property).1⟩
    have hb:(b:ZMod p.val) ≠ 0:=by simpa only [ne_eq,ZMod.natCast_eq_zero_iff] using (hP p.val p.property).2.2.2.2
    have hj:(j:ZMod p.val) ≠ 0:=by simpa only [ne_eq,ZMod.natCast_eq_zero_iff] using (hP p.val p.property).2.2.2.1
    exact (div_ne_zero (neg_ne_zero.mpr hb) hj).symm
  have heq (p:P) (x:ZMod p.val):xco (root p) (t p) x =
      xav (θ p.val) 0 x*xav (θ p.val) 0 ((b:ZMod p.val)+j*x):=by
    let:Fact p.val.Prime:=⟨(hP p.val p.property).1⟩
    have hj:(j:ZMod p.val) ≠ 0:=by simpa only [ne_eq,ZMod.natCast_eq_zero_iff] using (hP p.val p.property).2.2.2.1
    change xco ![0,-(b:ZMod p.val)/(j:ZMod p.val)] (fun _ => θ p.val) x = _
    rw [xhi]
    congr 1
    by_cases hx:x = -(b:ZMod p.val)/(j:ZMod p.val)
    · simp [xav,xfZ _ _ _ hj,hx]
    · simp [xav,xfZ _ _ _ hj,hx]
  have hmean (p:P):(∑ x ∈ range p.val,xco (root p) (t p) (x:ZMod p.val))/p.val ≤
      (1 - (1 - θ p.val)/p.val)^2:=by
    let:Fact p.val.Prime:=⟨(hP p.val p.property).1⟩
    have h:=xpG (θ p.val) (0:ZMod p.val)
      (-(b:ZMod p.val)/(j:ZMod p.val)) (hroot p)
    rw [xoD] at h
    have hpoint (x:ZMod p.val):xco (root p) (t p) x =
        xav (θ p.val) 0 x*xav (θ p.val) (-(b:ZMod p.val)/(j:ZMod p.val)) x:=by
      exact xhi _ _ _ _
    simpa only [hpoint] using h
  have hh:=hbound P root t u v Z huv hZ
    (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1,(hP p hp).2.2.1⟩)
    (fun p _ => hθ p.val p.property)
  simp_rw [heq] at hh
  have hprod:(∏ p:P,(∑ x ∈ range p.val,xco (root p) (t p) (x:ZMod p.val))/p.val) ≤
      (∏ p ∈ P,(1 - (1 - θ p)/p))^2:=by
    calc
      _ ≤ ∏ p:P,(1 - (1 - θ p.val)/p.val)^2:=Finset.prod_le_prod
        (fun p _ => div_nonneg (sum_nonneg (fun x _ => by
          rw [heq]
          exact mul_nonneg (xdY _ _ (hθ p.val p.property).1)
            (xdY _ _ (hθ p.val p.property).1))) (Nat.cast_nonneg _))
        (fun p _ => hmean p)
      _ = _:=by rw [prod_pow,P.prod_coe_sort (fun p:ℕ => (1 - (1 - θ p)/p))]
  have hweight (n:ℕ):(∏ p:P,xav (θ p.val) 0 (n:ZMod p.val) *
      xav (θ p.val) 0 ((b:ZMod p.val)+j*n)) =
      ∏ p ∈ P,xav (θ p) 0 (n:ZMod p)*xav (θ p) 0 ((b:ZMod p)+j*n):=
    P.prod_coe_sort (fun p:ℕ => xav (θ p) 0 (n:ZMod p) *
      xav (θ p) 0 ((b:ZMod p)+j*n))
  simp_rw [hweight] at hh
  simp_rw [heq] at hprod
  refine hh.trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_left hprod (mul_nonneg hC.le (sub_nonneg.mpr (by exact_mod_cast huv)))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xlh (B Z b j n:ℕ) :
    xaC B n*xaC B (b+j*n) ≤ xaM B^2 *
      ∏ p ∈ xdQ Z j b,xav (xbV (xab B) p) 0 (n:ZMod p) *
        xav (xbV (xab B) p) 0 ((b:ZMod p)+j*n):=by
  classical
  let f:=fun p => xav (xbV (xab B) p) 0 (n:ZMod p) *
    xav (xbV (xab B) p) 0 ((b:ZMod p)+j*n)
  have hf0 (p:ℕ):0 ≤ f p:=mul_nonneg
    (xdY _ _ (xdd (xab B) p).1)
    (xdY _ _ (xdd (xab B) p).1)
  have hf1 (p:ℕ):f p ≤ 1:=by
    have h:=mul_le_mul (xhV (0:ZMod p) n (xdd (xab B) p).2)
      (xhV (0:ZMod p) ((b:ZMod p)+j*n) (xdd (xab B) p).2)
      (xdY _ _ (xdd (xab B) p).1) zero_le_one
    simpa only [mul_one] using h
  have hprod:(∏ p ∈ xch Z,f p) ≤ ∏ p ∈ xdQ Z j b,f p:=
    prod_le_prod_of_subset_of_le_one (filter_subset _ _) (fun p _ => hf0 p) (fun p _ _ => hf1 p)
  calc
    _ ≤ (xaM B*xdr (xab B) Z n) *
        (xaM B*xdr (xab B) Z (b+j*n)):=
      mul_le_mul (xgO B Z n) (xgO B Z (b+j*n))
        (xcz _ _) (mul_nonneg (xdj _) (xfQ _ _ _))
    _ = xaM B^2 * ∏ p ∈ xch Z,f p:=by
      simp only [xdr,f,prod_mul_distrib,Nat.cast_add,Nat.cast_mul]
      ring
    _ ≤ _:=mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem xlg {δ:ℝ} (hδ:0 < δ) :
    ∀ᶠ B:ℕ in atTop,∀ L:ℝ,Real.exp (δ*B) ≤ L →
      xaM B^2 *
        (2*(xcg (δ/8) B+1:ℝ)*(xcg (δ/8) B:ℝ)^2) ≤ L:=by
  have hlim:Tendsto (fun B:ℕ => 4*((B:ℝ)^2 /
      Real.exp ((5*δ/8)*B))) atTop (𝓝 0):=by
    have h:=(isLittleO_pow_exp_pos_mul_atTop 2 (by linarith:0 < 5*δ/8)).tendsto_div_nhds_zero
    simpa only [Function.comp_def,mul_zero] using
      (h.comp tendsto_natCast_atTop_atTop).const_mul 4
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    xkY,xid (by linarith:0 < δ/8)]
    with B hsmall hscale hcut
  intro L hL
  have hF:1 ≤ Real.exp ((δ/8)*B):=by
    have hZ1:(1:ℝ) ≤ xcg (δ/8) B:=by exact_mod_cast (show 1 ≤ xcg (δ/8) B by omega)
    exact hZ1.trans hcut.2.2.2
  have hZ0:(0:ℝ) ≤ xcg (δ/8) B:=Nat.cast_nonneg _
  have hZF:(xcg (δ/8) B:ℝ)+1 ≤ 2*Real.exp ((δ/8)*B):=by linarith [hcut.2.2.2]
  have heq:Real.exp ((δ/8)*B)^3*Real.exp ((5*δ/8)*B) = Real.exp (δ*B):=by
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ (B:ℝ)^2*(2*(2*Real.exp ((δ/8)*B))*Real.exp ((δ/8)*B)^2):=by
      apply mul_le_mul (pow_le_pow_left₀ (xdj B) hscale 2)
      · gcongr
        exact hcut.2.2.2
      · positivity
      · positivity
    _ = (4*((B:ℝ)^2/Real.exp ((5*δ/8)*B)))*Real.exp (δ*B):=by
      rw [← heq]
      field_simp
      ring
    _ ≤ 1*Real.exp (δ*B):=mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le
    _ ≤ L:=by simpa only [one_mul] using hL
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xlj
    (hFord:PublishedInputs.xbe)
    (hM:PublishedInputs.xaG)
    {δ:ℝ} (hδ:0 < δ) (κ:ℝ) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,∀ j b u v:ℕ,
      j ≠ 0 → b ≠ 0 → (b:ℝ) ≤ Real.exp (κ*B) →
      Disjoint b.primeFactors (Nat.primesLE (xab B)) →
      u ≤ v → Real.exp (δ*B) ≤ (v:ℝ) - u →
      (∑ n ∈ Ico u v,xaC B n*xaC B (b+j*n)) ≤
        C*((v:ℝ) - u)*xaw 24 j:=by
  classical
  obtain ⟨C,hC,hsieve⟩:=xpP hFord hM
  obtain ⟨M,hM0,hnorm⟩:=xli hM
    (by linarith:0 < (δ/8)/2)
  refine ⟨C*M^2*Real.exp 1+1,by positivity,?_⟩
  filter_upwards [xid (by linarith:0 < δ/8),
    xmE κ,xlg hδ,
    eventually_gt_atTop 1] with B hcut hgood herror hB
  intro j b u v hj hb hbsize hbrough huv hL
  let Z:=xcg (δ/8) B
  let P:=xdQ Z j b
  let θ:=xbV (xab B)
  have hP (p:ℕ) (hp:p ∈ P) :
      p.Prime ∧ p ≤ Z ∧ 4 ≤ p ∧ ¬p ∣ j ∧ ¬p ∣ b:=by
    obtain ⟨hpS,hpj,hpb⟩:=mem_filter.mp hp
    obtain ⟨hpZ,hp6⟩:=mem_filter.mp hpS
    obtain ⟨hpZ,hpp⟩:=Nat.mem_primesLE.mp hpZ
    exact ⟨hpp,hpZ,by omega,hpj,hpb⟩
  have hs:=hsieve P θ j b u v Z huv hcut.1 hP (fun p _ => xdd _ p)
  have hg:=hgood Z j b hj hb hbsize hbrough
  have hn:=hnorm B Z hB hcut.2.1 hcut.2.2.1
  have hL0:0 ≤ (v:ℝ) - u:=sub_nonneg.mpr (by exact_mod_cast huv)
  have hS0:0 ≤ xaw 24 j:=zero_le_one.trans (xea (by norm_num) j)
  have hscaled:xaM B^2*(∏ p ∈ P,(1 - (1 - θ p)/p))^2 ≤
      M^2*xaw 24 j*Real.exp 1:=by
    calc
      _ ≤ xaM B^2 *
          (xcG (xab B) Z^2*xaw 24 j*Real.exp 1):=
        mul_le_mul_of_nonneg_left hg (sq_nonneg _)
      _ = (xaM B*xcG (xab B) Z)^2 *
          xaw 24 j*Real.exp 1:=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg (xdj B) (xia _ _)) hn 2) hS0)
        (Real.exp_pos _).le
  have herr:=herror ((v:ℝ) - u) hL
  calc
    _ ≤ ∑ n ∈ Ico u v,xaM B^2 *
        ∏ p ∈ P,xav (θ p) 0 (n:ZMod p) *
          xav (θ p) 0 ((b:ZMod p)+j*n):=
      sum_le_sum (fun n _ => xlh B Z b j n)
    _ = xaM B^2*(∑ n ∈ Ico u v,
        ∏ p ∈ P,xav (θ p) 0 (n:ZMod p) *
          xav (θ p) 0 ((b:ZMod p)+j*n)):=by rw [mul_sum]
    _ ≤ xaM B^2 *
        (C*((v:ℝ) - u)*(∏ p ∈ P,(1 - (1 - θ p)/p))^2 +
          2*(Z+1:ℝ)*(Z:ℝ)^2):=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ ≤ C*((v:ℝ) - u)*(M^2*xaw 24 j*Real.exp 1)+((v:ℝ) - u):=by
      rw [mul_add]
      apply add_le_add (b:=C*((v:ℝ) - u)*(M^2*xaw 24 j*Real.exp 1)) ?_ herr
      calc
        _ = C*((v:ℝ) - u)*(xaM B^2*(∏ p ∈ P,(1 - (1 - θ p)/p))^2):=by ring
        _ ≤ _:=mul_le_mul_of_nonneg_left hscaled (mul_nonneg hC.le hL0)
    _ ≤ C*((v:ℝ) - u)*(M^2*xaw 24 j*Real.exp 1) +
        ((v:ℝ) - u)*xaw 24 j:=
      add_le_add le_rfl (le_mul_of_one_le_right hL0 (xea (by norm_num) j))
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xpO
    (hFord:PublishedInputs.xbe)
    (hM:PublishedInputs.xaG) {δ:ℝ} (hδ:0 < δ) (κ:ℝ) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T q j b:ℕ,
      0 < T → Real.exp (δ*B) ≤ (q:ℝ) → T*q ≤ b → j ≠ 0 →
      (b:ℝ) ≤ Real.exp (κ*B) →
      Disjoint b.primeFactors (Nat.primesLE (xab B)) →
      (∑ c ∈ Ico q (4*q),
        (xaC B c*xaC B (b+j*c))/(b+j*c:ℕ)) ≤
          K/(T:ℝ)*xaw 24 j:=by
  obtain ⟨K,hK,hbound⟩:=xlj hFord hM hδ κ
  refine ⟨3*K,by positivity,?_⟩
  filter_upwards [hbound] with B hB
  intro T q j b hT hq hTb hj hbsize hbrough
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  have hqr:(0:ℝ) < q:=lt_of_lt_of_le (Real.exp_pos _) hq
  have hq0:0 < q:=by exact_mod_cast hqr
  have hb:b ≠ 0:=Nat.ne_of_gt (lt_of_lt_of_le (Nat.mul_pos hT hq0) hTb)
  have hlen:Real.exp (δ*B) ≤ (4*q:ℕ)-(q:ℝ):=by
    push_cast
    linarith
  have hsum:=hB j b q (4*q) hj hb hbsize hbrough (by omega) hlen
  have hden0:(0:ℝ) < (T:ℝ)*q:=mul_pos hTr hqr
  calc
    _ ≤ (∑ c ∈ Ico q (4*q),xaC B c*xaC B (b+j*c))/((T:ℝ)*q):=by
      rw [sum_div]
      apply sum_le_sum
      intro c _
      have hden:(T:ℝ)*q ≤ (b+j*c:ℕ):=by
        exact_mod_cast hTb.trans (Nat.le_add_right b (j*c))
      exact div_le_div_of_nonneg_left
        (mul_nonneg (xcz _ _) (xcz _ _)) hden0 hden
    _ ≤ (K*((4*q:ℕ)-(q:ℝ))*xaw 24 j)/((T:ℝ)*q):=
      div_le_div_of_nonneg_right hsum hden0.le
    _ = _:=by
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
noncomputable def xep (B b j q:ℕ):ℝ:=
  ∑ c ∈ Ico q (4*q),if (b+j*c:ℕ) ≤ Real.exp ((16/5:ℝ)*B) then
    xdo (xaa B) (1/2) (b+j*c)*xaC B c else 0
theorem xlG
    (hFord:PublishedInputs.xbe)
    (hM:PublishedInputs.xaG) {δ:ℝ} (hδ:0 < δ) (κ:ℝ) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T q j b:ℕ,
      0 < T → Real.exp (δ*B) ≤ (q:ℝ) → T*q ≤ b → j ≠ 0 →
      (b:ℝ) ≤ Real.exp (κ*B) →
      Disjoint b.primeFactors (Nat.primesLE (xab B)) →
      xep B b j q ≤ K/((B:ℝ)*T)*xaw 24 j:=by
  obtain ⟨K,hK,harmonic⟩:=xpO hFord hM hδ κ
  obtain ⟨D,hD,hdom⟩:=xnZ hM
  refine ⟨D*K,by positivity,?_⟩
  filter_upwards [harmonic,hdom,eventually_gt_atTop 0] with B hB hmass hB0
  intro T q j b hT hq hTb hj hbsize hbrough
  have hBr:(0:ℝ) < B:=by exact_mod_cast hB0
  have hqr:(0:ℝ) < q:=lt_of_lt_of_le (Real.exp_pos _) hq
  have hq0:0 < q:=by exact_mod_cast hqr
  have hb:0 < b:=lt_of_lt_of_le (Nat.mul_pos hT hq0) hTb
  have hs:=hB T q j b hT hq hTb hj hbsize hbrough
  have hpoint (c:ℕ):(if (b+j*c:ℕ) ≤ Real.exp ((16/5:ℝ)*B) then
      xdo (xaa B) (1/2) (b+j*c)*xaC B c else 0) ≤
      D/(B:ℝ)*(xaC B c*xaC B (b+j*c)/(b+j*c:ℕ)):=by
    split_ifs with ha
    · have hh:=mul_le_mul_of_nonneg_right (hmass (b+j*c)
        (lt_of_lt_of_le hb (Nat.le_add_right _ _)) ha) (xcz B c)
      exact hh.trans_eq (by ring)
    · exact mul_nonneg (div_nonneg hD.le hBr.le)
        (div_nonneg (mul_nonneg (xcz B c) (xcz B (b+j*c)))
          (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ c ∈ Ico q (4*q),D/(B:ℝ)*
        (xaC B c*xaC B (b+j*c)/(b+j*c:ℕ)):=
      sum_le_sum (fun c _ => hpoint c)
    _ = D/(B:ℝ)*(∑ c ∈ Ico q (4*q),
        xaC B c*xaC B (b+j*c)/(b+j*c:ℕ)):=(mul_sum _ _ _).symm
    _ ≤ D/(B:ℝ)*(K/(T:ℝ)*xaw 24 j):=
      mul_le_mul_of_nonneg_left hs (div_nonneg hD.le hBr.le)
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem xlL {B L:ℕ} {τ C:ℝ} (hB:1 < B)
    (S:Finset ℕ) (hS:S ⊆ xaa B) (F:Finset ℕ → ℝ)
    (hF : ∀ A ⊆ xaa B,0 ≤ F A) :
    (∑ A ∈ xau B L τ C S,
      xat B L τ C (∏ p ∈ A,p)*
        xaL B L τ C (S \ A)*F A) ≤
      (B:ℝ)*∑ A ∈ (xaa B).powerset,xbP S A*F A:=by
  have hsub:xau B L τ C S ⊆ (xaa B).powerset:=by
    intro A hA
    exact mem_powerset.mpr ((xbb.mp hA).1.trans hS)
  calc
    _ = (B:ℝ)*∑ A ∈ xau B L τ C S,xbP S A*F A:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro A hA
      obtain ⟨hAS,hreg,hrem⟩:=xbb.mp hA
      rw [xhR hB hS hAS]
      simp only [hreg,hrem,and_self,ite_true,mul_one,mul_assoc]
    _ ≤ _:=by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg B)
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro A hA _
      apply mul_nonneg _ (hF A (mem_powerset.mp hA))
      unfold xbP
      split_ifs <;> positivity
open Classical in
theorem xmQ {B L:ℕ} {τ C:ℝ} (hB:1 < B)
    (F:Finset ℕ → ℝ) (hF : ∀ A ⊆ xaa B,0 ≤ F A) :
    (∑ S ∈ (xaa B).powerset,
      xaf (xaa B) (fun p => 1/(p:ℝ)) S*
      ∑ A ∈ xau B L τ C S,
        xat B L τ C (∏ p ∈ A,p)*
          xaL B L τ C (S \ A)*F A) ≤
      (B:ℝ)*∑ A ∈ (xaa B).powerset,
        xaf (xaa B) (fun p => (1/2:ℝ)/p) A*F A:=by
  have hprob (p:ℕ) (hp:p ∈ xaa B) :
      0 ≤ 1/(p:ℝ) ∧ 1/(p:ℝ) ≤ 1:=by
    have h1:(1:ℝ) ≤ p:=by exact_mod_cast (xao B p hp).one_le
    exact ⟨by positivity,(div_le_one (by linarith)).mpr h1⟩
  calc
    _ ≤ ∑ S ∈ (xaa B).powerset,
        xaf (xaa B) (fun p => 1/(p:ℝ)) S*
        ((B:ℝ)*∑ A ∈ (xaa B).powerset,xbP S A*F A):=by
      apply sum_le_sum
      intro S hS
      exact mul_le_mul_of_nonneg_left
        (xlL hB S (mem_powerset.mp hS) F hF)
        (xbZ (mem_powerset.mp hS) hprob)
    _ = (B:ℝ)*∑ S ∈ (xaa B).powerset,
        xaf (xaa B) (fun p => 1/(p:ℝ)) S*
        ∑ A ∈ (xaa B).powerset,xbP S A*F A:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro S _
      ring
    _ = _:=by
      rw [xpB]
      have hq:(fun p:ℕ => (1/(p:ℝ))/2) = (fun p:ℕ => (1/2:ℝ)/p):=by
        funext p
        ring
      rw [hq]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
noncomputable def xdz (B b j q a:ℕ):ℝ:=
  ∑ c ∈ Ico q (4*q),if a = b+j*c ∧ (a:ℝ) ≤ Real.exp ((16/5:ℝ)*B)
    then xaC B c else 0
theorem xgT (B b j q a:ℕ) :
    0 ≤ xdz B b j q a:=by
  apply sum_nonneg
  intro c _
  split_ifs
  · exact xcz B c
  · rfl
theorem xlH {B b j q a c:ℕ}
    (hc:c ∈ Ico q (4*q)) (ha:a = b+j*c)
    (hsize:(a:ℝ) ≤ Real.exp ((16/5:ℝ)*B)) :
    xaC B c ≤ xdz B b j q a:=by
  classical
  calc
    _ = (if a = b+j*c ∧ (a:ℝ) ≤ Real.exp ((16/5:ℝ)*B)
        then xaC B c else 0):=by rw [if_pos ⟨ha,hsize⟩]
    _ ≤ _:=single_le_sum (f:=fun d => if a = b+j*d ∧ (a:ℝ) ≤ Real.exp ((16/5:ℝ)*B) then xaC B d else 0) (fun d _ => by split_ifs; exact xcz B d; rfl) hc
theorem xlI (B b j q:ℕ) :
    (∑ A ∈ (xaa B).powerset,
      xaf (xaa B) (fun p => (1/2:ℝ)/p) A*
        xdz B b j q (∏ p ∈ A,p)) =
      xep B b j q:=by
  classical
  unfold xdz xep
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  by_cases hs:(b+j*c:ℕ) ≤ Real.exp ((16/5:ℝ)*B)
  · simp only [hs,ite_true]
    unfold xdo
    rw [sum_mul]
    apply sum_congr rfl
    intro A _
    by_cases ha:(∏ p ∈ A,p) = b+j*c
    · rw [ha]
      simp only [eq_self,true_and,hs,ite_true]
    · simp only [ha,false_and,ite_false,mul_zero,zero_mul]
  · rw [if_neg hs]
    apply sum_eq_zero
    intro A _
    by_cases ha:(∏ p ∈ A,p) = b+j*c
    · rw [ha]
      simp only [eq_self,true_and,hs,ite_false,mul_zero]
    · simp only [ha,false_and,ite_false,mul_zero]
theorem xmP {B L:ℕ} {τ C:ℝ}
    (hB:1 < B) (b j q:ℕ) :
    (∑ S ∈ (xaa B).powerset,
      xaf (xaa B) (fun p => 1/(p:ℝ)) S*
      ∑ A ∈ xau B L τ C S,
        xat B L τ C (∏ p ∈ A,p)*
          xaL B L τ C (S \ A)*
            xdz B b j q (∏ p ∈ A,p)) ≤
      (B:ℝ)*xep B b j q:=by
  simpa only [xlI] using
    xmQ (L:=L) (τ:=τ) (C:=C) hB
      (fun A => xdz B b j q (∏ p ∈ A,p))
      (fun A _ => xgT B b j q _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xcn (T b:ℕ):ℕ:=⌈(b:ℝ)/(2*T)⌉₊
def xef (B T b:ℕ):Prop:=
  ∃ c:ℕ,0 < c ∧ (B:ℝ) ≤ Real.log c ∧ Real.log c ≤ 2*B ∧
    T*c ≤ b ∧ b ≤ 2*T*c
theorem xgV {B T b c:ℕ} (hB:2 ≤ B) (hT:0 < T)
    (hc:0 < c) (hlog:(B:ℝ) ≤ Real.log c)
    (hlo:T*c ≤ b) (hhi:b ≤ 2*T*c) :
    Real.exp ((1/2:ℝ)*B) ≤ (xcn T b:ℝ) ∧
      c ∈ Ico (xcn T b) (4*xcn T b) ∧
      T*xcn T b ≤ b:=by
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  have hcr:(0:ℝ) < c:=by exact_mod_cast hc
  have hlo' : (T:ℝ)*c ≤ b:=by exact_mod_cast hlo
  have hhi' : (b:ℝ) ≤ 2*T*c:=by exact_mod_cast hhi
  have hqc:xcn T b ≤ c:=by
    apply Nat.ceil_le.mpr
    exact (div_le_iff₀ (by positivity:(0:ℝ) < 2*T)).mpr (by nlinarith)
  have hbq:(b:ℝ) ≤ (xcn T b:ℝ)*(2*T):=by
    exact (div_le_iff₀ (by positivity:(0:ℝ) < 2*T)).mp (Nat.le_ceil _)
  have hcq:(c:ℝ) ≤ 2*(xcn T b:ℝ):=by nlinarith
  have hq0:(0:ℝ) < xcn T b:=by nlinarith
  have hclt:c < 4*xcn T b:=by exact_mod_cast (by nlinarith:(c:ℝ) < 4*(xcn T b:ℝ))
  have hexp:Real.exp (B:ℝ) ≤ c:=(Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hcr)
  have hB' : (2:ℝ) ≤ B:=by exact_mod_cast hB
  have he2:(2:ℝ) ≤ Real.exp ((1/2:ℝ)*B):=by
    have hh:=Real.add_one_le_exp ((1/2:ℝ)*B)
    linarith
  have he:Real.exp (B:ℝ) = Real.exp ((1/2:ℝ)*B)^2:=by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  refine ⟨?_,mem_Ico.mpr ⟨hqc,hclt⟩,(Nat.mul_le_mul_left T hqc).trans hlo⟩
  rw [he] at hexp
  nlinarith
theorem xgU {B T b:ℕ} (hB:10 ≤ B)
    (hT:(T:ℝ) ≤ Real.exp ((1/10:ℝ)*B))
    (hw:xef B T b) :
    (b:ℝ) ≤ Real.exp ((16/5:ℝ)*B):=by
  obtain ⟨c,hc,_,hcsize,_,hbc⟩:=hw
  have hcr:(0:ℝ) < c:=by exact_mod_cast hc
  have hce:(c:ℝ) ≤ Real.exp (2*B):=by
    rw [← Real.exp_log hcr]
    exact Real.exp_le_exp.mpr hcsize
  have hB' : (10:ℝ) ≤ B:=by exact_mod_cast hB
  have he2:(2:ℝ) ≤ Real.exp ((1/10:ℝ)*B):=by
    have hh:=Real.add_one_le_exp ((1/10:ℝ)*B)
    linarith
  calc
    (b:ℝ) ≤ 2*(T:ℝ)*c:=by exact_mod_cast hbc
    _ ≤ Real.exp ((1/10:ℝ)*B)*Real.exp ((1/10:ℝ)*B)*Real.exp (2*B):=by
      exact mul_le_mul (mul_le_mul he2 hT (Nat.cast_nonneg T) (Real.exp_pos _).le)
        hce (Nat.cast_nonneg c) (by positivity)
    _ = Real.exp ((11/5:ℝ)*B):=by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    _ ≤ _:=Real.exp_le_exp.mpr (by nlinarith [show (0:ℝ) ≤ B from Nat.cast_nonneg B])
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
open Classical in
noncomputable def xcs (B T b j a:ℕ):ℝ:=
  if xef B T b then
    xdz B b j (xcn T b) a else 0
theorem xpJ (B T b j a:ℕ) :
    0 ≤ xcs B T b j a:=by
  unfold xcs
  split_ifs
  · exact xgT _ _ _ _ _
  · rfl
theorem xpH {B T b j a c:ℕ}
    (hB:10 ≤ B) (hT:0 < T) (hTs:(T:ℝ) ≤ Real.exp ((1/10:ℝ)*B))
    (hc:0 < c) (hlog:(B:ℝ) ≤ Real.log c) (hlog' : Real.log c ≤ 2*B)
    (hlo:T*c ≤ b) (hhi:b ≤ 2*T*c) (ha:a = b+j*c)
    (hasize:a ≤ 2*T*c) :
    xaC B c ≤ xcs B T b j a:=by
  have hw:xef B T b:=⟨c,hc,hlog,hlog',hlo,hhi⟩
  have hwa:xef B T a:=
    ⟨c,hc,hlog,hlog',by omega,hasize⟩
  rw [xcs,if_pos hw]
  exact xlH (xgV (by omega) hT hc hlog hlo hhi).2.1
    ha (xgU hB hTs hwa)
theorem xpI
    (hFord:PublishedInputs.xbe)
    (hM:PublishedInputs.xaG) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ (L T b j:ℕ) (τ C:ℝ),
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) → j ≠ 0 →
      Disjoint b.primeFactors (Nat.primesLE (xab B)) →
      (∑ S ∈ (xaa B).powerset,
        xaf (xaa B) (fun p => 1/(p:ℝ)) S*
        ∑ A ∈ xau B L τ C S,
          xat B L τ C (∏ p ∈ A,p)*
            xaL B L τ C (S \ A)*
              xcs B T b j (∏ p ∈ A,p)) ≤
        K/(T:ℝ)*xaw 24 j:=by
  classical
  obtain ⟨K,hK,hbound⟩:=xlG hFord hM
    (show (0:ℝ) < 1/2 by norm_num) (16/5)
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 10] with B hmass hB
  intro L T b j τ C hT hTs hj hbrough
  by_cases hw:xef B T b
  · have hwcopy:=hw
    obtain ⟨c,hc,hlog,_,hlo,hhi⟩:=hwcopy
    have hscale:=xgV (by omega) hT hc hlog hlo hhi
    have hbsize:=xgU hB hTs hw
    simp only [xcs,hw,ite_true]
    calc
      _ ≤ (B:ℝ)*xep B b j (xcn T b):=
        xmP (by omega) b j _
      _ ≤ (B:ℝ)*(K/((B:ℝ)*T)*xaw 24 j):=
        mul_le_mul_of_nonneg_left
          (hmass T _ j b hT hscale.1 hscale.2.2 hj hbsize hbrough) (Nat.cast_nonneg B)
      _ = _:=by
        have hBr:(B:ℝ) ≠ 0:=by exact_mod_cast (show B ≠ 0 by omega)
        field_simp
  · simp only [xcs,hw,ite_false,mul_zero,sum_const_zero]
    exact mul_nonneg (div_nonneg hK.le (Nat.cast_nonneg T))
      ((xea (by norm_num) j).trans' zero_le_one)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def xbI (B L:ℕ) (τ C:ℝ) (S A:Finset ℕ):ℝ:=
  xat B L τ C (∏ p ∈ A,p)*xaL B L τ C (S \ A)
theorem xeq (B L:ℕ) (τ C:ℝ) (S A:Finset ℕ) :
    0 ≤ xbI B L τ C S A:=
  mul_nonneg (xcR _ _ _ _ _) (xcF _ _ _ _ _)
theorem xlK {B L:ℕ} {τ C:ℝ} (hB:1 < B)
    {S:Finset ℕ} (hS:S ⊆ xaa B) :
    (∑ A ∈ xau B L τ C S,xbI B L τ C S A) ≤ B:=by
  classical
  have he (A:Finset ℕ) (hA:A ∈ xau B L τ C S) :
      xbI B L τ C S A = (B:ℝ)*(1/2:ℝ)^S.card:=by
    obtain ⟨hAS,hr,hrem⟩:=xbb.mp hA
    unfold xbI
    rw [xhR hB hS hAS]
    simp only [hr,hrem,and_self,ite_true,mul_one,xbP,hAS]
  have hcard:((xau B L τ C S).card:ℝ) ≤ (2:ℝ)^S.card:=by
    exact_mod_cast (show (xau B L τ C S).card ≤ 2^S.card from by
      simpa only [card_powerset] using
        card_le_card (show xau B L τ C S ⊆ S.powerset from filter_subset _ _))
  have hp:(2:ℝ)^S.card*(1/2:ℝ)^S.card = 1:=by rw [← mul_pow]; norm_num
  calc
    _ = ((xau B L τ C S).card:ℝ)*((B:ℝ)*(1/2:ℝ)^S.card):=by
      rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
    _ ≤ (2:ℝ)^S.card*((B:ℝ)*(1/2:ℝ)^S.card):=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _:=by nlinarith [hp]
noncomputable def xcN (B L T j:ℕ) (τ C:ℝ) (S R:Finset ℕ):ℝ:=
  xce B L τ C/(B:ℝ)*
    ∑ A ∈ xau B L τ C S,xbI B L τ C S A*
      ∑ D ∈ xau B L τ C R,xbI B L τ C R D*
        xcs B T (∏ p ∈ A,p) j (∏ p ∈ D,p)
theorem xlJ
    (hFord:PublishedInputs.xbe)
    (hM:PublishedInputs.xaG) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ (L T j:ℕ) (τ C:ℝ),
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) → j ≠ 0 →
      ∀ S ⊆ xaa B,
      xad (xam B)
        (fun R => xcN B L T j τ C S R.val) ≤
          K/(T:ℝ)*xaw 24 j:=by
  classical
  obtain ⟨D,hD,hsecond⟩:=xpI hFord hM
  obtain ⟨K,hK,hroot⟩:=xmK hM
  refine ⟨K*D,by positivity,?_⟩
  filter_upwards [hsecond,hroot,eventually_gt_atTop 1] with B hsecond hroot hB
  intro L T j τ C hT hTs hj S hS
  have hm:=xfD B L τ C
  have hBpos:(0:ℝ) < B:=by exact_mod_cast (show 0 < B by omega)
  have hD0:0 ≤ D/(T:ℝ)*xaw 24 j:=
    mul_nonneg (div_nonneg hD.le (Nat.cast_nonneg T))
      (zero_le_one.trans (xea (by norm_num) j))
  have hfixed (A:Finset ℕ) (hA:A ∈ xau B L τ C S) :
      (∑ R ∈ (xaa B).powerset,
        xaf (xaa B) (fun p => 1/(p:ℝ)) R*
        ∑ E ∈ xau B L τ C R,xbI B L τ C R E*
          xcs B T (∏ p ∈ A,p) j (∏ p ∈ E,p)) ≤
      D/(T:ℝ)*xaw 24 j:=by
    have hAsub:=(xbb.mp hA).1.trans hS
    have hr:Disjoint (∏ p ∈ A,p).primeFactors (Nat.primesLE (xab B)):=by
      rw [Nat.primeFactors_prod (fun p hp => xao B p (hAsub hp))]
      exact xgi hAsub
    exact hsecond L T _ j τ C hT hTs hj hr
  have he:xad (xam B)
      (fun R => xcN B L T j τ C S R.val) =
      xce B L τ C/(B:ℝ)*
      ∑ A ∈ xau B L τ C S,xbI B L τ C S A*
        ∑ R ∈ (xaa B).powerset,
          xaf (xaa B) (fun p => 1/(p:ℝ)) R*
          ∑ E ∈ xau B L τ C R,xbI B L τ C R E*
            xcs B T (∏ p ∈ A,p) j (∏ p ∈ E,p):=by
    unfold xad xam
    change (∑ R:(xaa B).powerset,
      (fun R:Finset ℕ => xaf (xaa B) (fun p => 1/(p:ℝ)) R*
        xcN B L T j τ C S R) R.val) = _
    calc
      _ = ∑ R ∈ (xaa B).powerset,
          xaf (xaa B) (fun p => 1/(p:ℝ)) R*
            xcN B L T j τ C S R:=sum_coe_sort _ _
      _ = _:=by
        unfold xcN
        simp_rw [mul_left_comm (xaf _ _ _) (xce _ _ _ _/(B:ℝ)),← mul_sum]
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
    _ ≤ xce B L τ C/(B:ℝ)*
        ∑ A ∈ xau B L τ C S,xbI B L τ C S A*
          (D/(T:ℝ)*xaw 24 j):=by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hm hBpos.le)
      exact sum_le_sum (fun A hA => mul_le_mul_of_nonneg_left (hfixed A hA)
        (xeq _ _ _ _ _ _))
    _ = xce B L τ C/(B:ℝ)*
        ((∑ A ∈ xau B L τ C S,xbI B L τ C S A)*
          (D/(T:ℝ)*xaw 24 j)):=by rw [sum_mul]
    _ ≤ xce B L τ C/(B:ℝ)*
        ((B:ℝ)*(D/(T:ℝ)*xaw 24 j)):=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (xlK hB hS) hD0) (div_nonneg hm hBpos.le)
    _ = xce B L τ C*(D/(T:ℝ)*xaw 24 j):=by field_simp
    _ ≤ K*(D/(T:ℝ)*xaw 24 j):=mul_le_mul_of_nonneg_right (hroot L τ C) hD0
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xku {M B L T H:ℕ} {τ C:ℝ}
    (S:Fin M → Finset ℕ) (χ:xac M → ℝ)
    (hB:10 ≤ B) (hT:0 < T) (hTs:(T:ℝ) ≤ Real.exp ((1/10:ℝ)*B))
    {e:xac M} (he:xaq B L T H τ C e)
    (hχ:χ e ≤ 1) :
    xaS B L τ C S χ e ≤
      xce B L τ C/(B:ℝ)*
        (xbI B L τ C (S e.1.1) e.2.1*
          (xbI B L τ C (S e.1.2) e.2.2*
            xcs B T (xah e) (xaP e) (xan e))):=by
  obtain ⟨_,_,_,hc,hrel,_,_,_,_,_,hclo,hchi,hblo,hbhi,_,hahi⟩:=he
  have ht:=(xoE B L τ C (xae e)).trans
    (xpH hB hT hTs hc hclo hchi hblo hbhi hrel hahi)
  let d:=xce B L τ C/(B:ℝ)*
    (xbI B L τ C (S e.1.1) e.2.1*
      xbI B L τ C (S e.1.2) e.2.2)
  have hd:0 ≤ d:=mul_nonneg
    (div_nonneg (xfD _ _ _ _) (Nat.cast_nonneg B))
    (mul_nonneg (xeq _ _ _ _ _ _) (xeq _ _ _ _ _ _))
  have hreg:=xcR B L τ C (xae e)
  calc
    _ = (d*xat B L τ C (xae e))*χ e:=by
      rw [xkt]
      dsimp [d,xbI,xah,xan]
      ring
    _ ≤ d*xat B L τ C (xae e):=
      mul_le_of_le_one_right (mul_nonneg hd hreg) hχ
    _ ≤ d*xcs B T (xah e) (xaP e) (xan e):=
      mul_le_mul_of_nonneg_left ht hd
    _ = _:=by dsimp [d]; ring
theorem xnp {M B L T H:ℕ} {τ C:ℝ}
    (S:Fin M → Finset ℕ) (χ:xac M → ℝ)
    (hB:10 ≤ B) (hT:0 < T) (hTs:(T:ℝ) ≤ Real.exp ((1/10:ℝ)*B))
    (hχ : ∀ e,χ e ≤ 1) (i k:Fin M) (hik:i < k) :
    xbh B L T H M τ C S χ i k ≤
      xcN B L T (k.val-i.val) τ C (S i) (S k):=by
  classical
  rw [xhx B L T H τ C S χ i k hik]
  unfold xcN
  simp_rw [mul_sum]
  apply sum_le_sum
  intro A _
  apply sum_le_sum
  intro D _
  split_ifs with he
  · exact xku S χ hB hT hTs he (hχ _)
  · exact mul_nonneg
      (div_nonneg (xfD _ _ _ _) (Nat.cast_nonneg B))
      (mul_nonneg (xeq _ _ _ _ _ _)
        (mul_nonneg (xeq _ _ _ _ _ _)
          (xpJ _ _ _ _ _)))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology
theorem xnm
    (hFord:PublishedInputs.xbe)
    (hM:PublishedInputs.xaG) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ (L T H M:ℕ) (τ C:ℝ),
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
      ∀ χ:xac M → ℝ,(∀ e,χ e ≤ 1) → ∀ i k:Fin M,i < k →
      xad (xal (fun _:Fin M => xam B))
        (fun S => xbh B L T H M τ C (fun i => (S i).val) χ i k) ≤
          K/(T:ℝ)*xaw 24 (k.val-i.val):=by
  classical
  obtain ⟨K,hK,hbound⟩:=xlJ hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 10] with B hbound hB
  intro L T H M τ C hT hTs χ hχ i k hik
  have hj:k.val-i.val ≠ 0:=by have hi:i.val < k.val:=hik; omega
  calc
    _ ≤ xad (xal (fun _:Fin M => xam B))
        (fun S => xcN B L T (k.val-i.val) τ C (S i).val (S k).val):=by
      apply xbJ _
        (xbW _ (fun _ => xbv B))
      intro S
      exact xnp (fun i => (S i).val) χ hB hT hTs hχ i k hik
    _ = xad (xam B) (fun S =>
        xad (xam B)
          (fun R => xcN B L T (k.val-i.val) τ C S.val R.val)):=
      xpz (fun _:Fin M => xam B)
        (fun _ => xcC B) (ne_of_lt hik)
        (fun S R:(xaa B).powerset =>
          xcN B L T (k.val-i.val) τ C S.val R.val)
    _ ≤ xad (xam B)
        (fun _ => K/(T:ℝ)*xaw 24 (k.val-i.val)):=by
      apply xbJ _ (xbv B)
      intro S
      exact hbound L T _ τ C hT hTs hj S.val (mem_powerset.mp S.property)
    _ = _:=xbT _ (xcC B) _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem xmD {M:ℕ} (i:Fin M) (T:ℕ) :
    (∑ k:Fin M,if i < k ∧ k.val-i.val < T then xaw 24 (k.val-i.val) else 0) ≤
      Real.exp 24*(T:ℝ):=by
  let I:Finset (Fin M):=univ.filter (fun k => i < k ∧ k.val-i.val < T)
  have hinj:Set.InjOn (fun k:Fin M => k.val-i.val) I:=by
    intro k hk l hl he
    have hk' : i.val < k.val:=(mem_filter.mp hk).2.1
    have hl' : i.val < l.val:=(mem_filter.mp hl).2.1
    apply Fin.ext
    dsimp only at he
    omega
  have hsub:I.image (fun k => k.val-i.val) ⊆ Ioc 0 T:=by
    intro j hj
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hj
    have hk:=(mem_filter.mp hk).2
    have hik:i.val < k.val:=hk.1
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  calc
    _ = ∑ k ∈ I,xaw 24 (k.val-i.val):=(sum_filter _ _).symm
    _ = ∑ j ∈ I.image (fun k => k.val-i.val),xaw 24 j:=(sum_image hinj).symm
    _ ≤ ∑ j ∈ Ioc 0 T,xaw 24 j:=sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => zero_le_one.trans (xea (by norm_num) j))
    _ ≤ _:=by
      simpa only [pow_one,Nat.cast_one,Nat.sub_self,pow_zero,one_mul,mul_one] using
        xpp (by norm_num:(0:ℝ) ≤ 24) 1 T
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology
theorem xkp {ι:Type*} [Fintype ι] {M:ℕ}
    (row col:ι → Fin M) (v:ι → ℝ) (hord : ∀ e,row e < col e) :
    (∑ i:Fin M,∑ k:Fin M,if i < k then xaB row col v i k else 0) = ∑ e,v e:=by
  classical
  have hpoint (i k:Fin M) (e:ι) :
      (if i < k then
        (if i = row e then if k = col e then v e else 0 else 0)+
        (if i = col e then if k = row e then v e else 0 else 0)
        else 0) = (if i = row e then if k = col e then v e else 0 else 0):=by
    by_cases hik:i < k
    · rw [if_pos hik]
      have hz:(if i = col e then if k = row e then v e else 0 else 0) = 0:=by
        split_ifs with hi hk
        · have ho:k < i:=by simpa only [hi,hk] using hord e
          exact False.elim ((not_lt_of_ge hik.le) ho)
        · rfl
        · rfl
      rw [hz,add_zero]
    · rw [if_neg hik]
      symm
      split_ifs with hi hk
      · have ho:i < k:=by simpa only [hi,hk] using hord e
        exact False.elim (hik ho)
      · rfl
      · rfl
  have hexpand (i k:Fin M) :
      (if i < k then xaB row col v i k else 0) =
        ∑ e,if i < k then
          (if i = row e then if k = col e then v e else 0 else 0)+
          (if i = col e then if k = row e then v e else 0 else 0) else 0:=by
    by_cases h:i < k
    · simp only [h,ite_true,xaB]
    · simp only [h,ite_false,sum_const_zero]
  simp_rw [hexpand,hpoint]
  calc
    _ = ∑ e:ι,∑ i:Fin M,∑ k:Fin M,
        (if i = row e then if k = col e then v e else 0 else 0):=by
      conv_lhs => arg 2; ext i; rw [sum_comm]
      rw [sum_comm]
    _ = _:=by simp
theorem xno {B L T H M:ℕ} {τ C:ℝ}
    (S:Fin M → Finset ℕ) (χ:xac M → ℝ) (i k:Fin M)
    (hik:i < k) (hlag:T ≤ k.val-i.val) :
    xbh B L T H M τ C S χ i k = 0:=by
  classical
  rw [xhx B L T H τ C S χ i k hik]
  apply sum_eq_zero
  intro A _
  apply sum_eq_zero
  intro D _
  have hn : ¬ xaq B L T H τ C ((i,k),(A,D)):=by
    intro he
    have ht:=he.2.2.1
    change k.val-i.val < T at ht
    omega
  exact if_neg hn
theorem xnn
    (hFord:PublishedInputs.xbe)
    (hM:PublishedInputs.xaG) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ (L T H M:ℕ) (τ C:ℝ),
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
      ∀ χ:xac M → ℝ,(∀ e,χ e ≤ 1) →
      xad (xal (fun _:Fin M => xam B))
        (fun S => ∑ i:Fin M,∑ k:Fin M,
          if i < k then xbh B L T H M τ C (fun i => (S i).val) χ i k else 0) ≤
        K*M:=by
  classical
  obtain ⟨K,hK,hbound⟩:=xnm hFord hM
  refine ⟨K*Real.exp 24,by positivity,?_⟩
  filter_upwards [hbound] with B hbound
  intro L T H M τ C hT hTs χ hχ
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  simp_rw [xgZ]
  calc
    _ ≤ ∑ i:Fin M,∑ k:Fin M,
        if i < k ∧ k.val-i.val < T then K/(T:ℝ)*xaw 24 (k.val-i.val) else 0:=by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro k _
      by_cases hik:i < k
      · simp only [hik,ite_true,true_and]
        by_cases ht:k.val-i.val < T
        · simp only [ht,ite_true]
          exact hbound L T H M τ C hT hTs χ hχ i k hik
        · simp only [ht,ite_false]
          have hz (S:Fin M → (xaa B).powerset):=
            xno (B:=B) (L:=L) (T:=T) (H:=H) (τ:=τ) (C:=C)
              (fun i => (S i).val) χ i k hik (by omega)
          simp only [hz,xad,mul_zero,sum_const_zero,le_refl]
      · simp only [hik,ite_false,false_and,xad,mul_zero,sum_const_zero,le_refl]
    _ = ∑ i:Fin M,K/(T:ℝ)*
        ∑ k:Fin M,if i < k ∧ k.val-i.val < T then xaw 24 (k.val-i.val) else 0:=by
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      split_ifs <;> simp only [mul_zero]
    _ ≤ ∑ _i:Fin M,K/(T:ℝ)*(Real.exp 24*T):=
      sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (xmD i T)
        (div_nonneg hK.le hTr.le))
    _ = _:=by simp; field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology
theorem xkw
    (hFord:xbe) (hM:xaG) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ (L T H M:ℕ) (τ C:ℝ),
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
      ∀ χ:xac M → ℝ,(∀ e,χ e ≤ 1) →
      xad (xal (fun _:Fin M => xam B))
        (fun S => ∑ e:xai B L T H M τ C (fun i => (S i).val),
          xaS B L τ C (fun i => (S i).val) χ e.val) ≤ K*M:=by
  obtain ⟨K,hK,hbound⟩:=xnn hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with B hbound
  intro L T H M τ C hT hTs χ hχ
  have he (S:Fin M → (xaa B).powerset) :
      (∑ i:Fin M,∑ k:Fin M,
        if i < k then xbh B L T H M τ C (fun i => (S i).val) χ i k else 0) =
      ∑ e:xai B L T H M τ C (fun i => (S i).val),
        xaS B L τ C (fun i => (S i).val) χ e.val:=by
    exact xkp
      (fun e:xai B L T H M τ C (fun i => (S i).val) => e.val.1.1)
      (fun e => e.val.1.2)
      (fun e => xaS B L τ C (fun i => (S i).val) χ e.val)
      (fun e => (xaW.mp e.property).2.1)
  simpa only [he] using hbound L T H M τ C hT hTs χ hχ
noncomputable def xfi (B L T H M:ℕ) (τ C:ℝ)
    (χ:xac M → ℝ):ℝ:=
  xad (xal (fun _:Fin M => xam B)) (fun S =>
    xad (xal
      (fun _:xai B L T H M τ C (fun i => (S i).val) => xam B))
      (fun R => xaV (fun i k =>
        xcd B L T H M τ C (fun i => (S i).val) χ R i k-
          xbh B L T H M τ C (fun i => (S i).val) χ i k)))
theorem xjd
    (hFord:xbe) (hM:xaG)
    {L:ℕ} (hL:1 ≤ L) {τ:ℝ} (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M:ℕ),
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) → 0 < M →
      ∀ χ:xac M → ℝ,(∀ e,0 ≤ χ e ∧ χ e ≤ 1) →
      xfi B L T H M τ C χ ≤
        K*(B:ℝ)^(-(7/200:ℝ)):=by
  obtain ⟨K,hK,hmean⟩:=xkw hFord hM
  refine ⟨3*Real.log 2+4*K,by positivity,?_⟩
  filter_upwards [hmean,xiD hL hτ hτsmall] with B hmean hfluc
  intro C T H M hT hTs hM0 χ hχ
  let w:=xal (fun _:Fin M => xam B)
  let f:=fun S:Fin M → (xaa B).powerset =>
    ∑ e:xai B L T H M τ C (fun i => (S i).val),
      xaS B L τ C (fun i => (S i).val) χ e.val
  let δ:ℝ:=(B:ℝ)^(-(7/200:ℝ))
  have hw : ∀ S,0 ≤ w S:=xbW _ (fun _ => xbv B)
  have hwone:(∑ S,w S) = 1:=xfb _ (fun _ => xcC B)
  have hMr:(0:ℝ) < M:=by exact_mod_cast hM0
  have hm:xad w f/(M:ℝ) ≤ K:=by
    exact (div_le_iff₀ hMr).mpr (hmean L T H M τ C hT hTs χ (fun e => (hχ e).2))
  calc
    _ ≤ xad w (fun S => δ*(3*Real.log 2+4*f S/(M:ℝ))):=
      xbJ w hw (fun S => hfluc C T H M hM0 (fun i => (S i).val) χ hχ)
    _ = δ*(3*Real.log 2+4*xad w f/(M:ℝ)):=by
      simp only [div_eq_mul_inv,xcP,xdO,
        xgY,xbT w hwone]
    _ ≤ δ*(3*Real.log 2+4*K):=by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg B) _)
      rw [mul_div_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 4 by norm_num))
    _ = _:=mul_comm _ _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology
noncomputable def xeh (B L T H M:ℕ) (τ C:ℝ)
    (χ:xac M → ℝ):ℝ:=
  xad (xal (fun _:Fin M => xam B)) (fun S =>
    xad
      (xck B (xai B L T H M τ C (fun i => (S i).val))
        (fun i => (S i).val))
      (fun R => xaV (fun i k =>
        xcd B L T H M τ C (fun i => (S i).val) χ
          (xaR (xai B L T H M τ C (fun i => (S i).val)) (xaa B) R) i k-
        xbh B L T H M τ C (fun i => (S i).val) χ i k)))
theorem xjc
    (hFord:xbe) (hMertens:xaG)
    {L:ℕ} (hL:1 ≤ L) {τ:ℝ} (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M:ℕ),
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) → 0 < M → M ≤ B^2 →
      (M:ℝ) ≤ Real.exp B → ∀ χ:xac M → ℝ,
      (∀ e,0 ≤ χ e ∧ χ e ≤ 1) →
      xeh B L T H M τ C χ ≤
        K*(B:ℝ)^(-(7/200:ℝ))+(B:ℝ)^10*xcA B:=by
  obtain ⟨K,hK,hind⟩:=xjd hFord hMertens hL hτ hτsmall
  refine ⟨K,hK,?_⟩
  filter_upwards [hind,xjf hL hτ hτsmall,
    xeP hL hτ hτsmall] with B hind htest hcap
  intro C T H M hT hTs hM0 hM hMexp χ hχ
  have hTe:(T:ℝ) ≤ Real.exp B:=hTs.trans (Real.exp_le_exp.mpr (by
    have hB:(0:ℝ) ≤ B:=Nat.cast_nonneg B
    nlinarith))
  let F:=fun (S:Fin M → (xaa B).powerset)
    (R:xai B L T H M τ C (fun i => (S i).val) → (xaa B).powerset) =>
    xaV (fun i k => xcd B L T H M τ C (fun i => (S i).val) χ R i k-
      xbh B L T H M τ C (fun i => (S i).val) χ i k)
  have hc:=htest C T H M hT hTe hMexp hM F
    (fun S R => hcap C T H M hM0 hM (fun i => (S i).val) χ hχ R)
  change |xeh B L T H M τ C χ-
    xfi B L T H M τ C χ| ≤ (B:ℝ)^10*xcA B at hc
  have hi:=hind C T H M hT hTs hM0 χ hχ
  have hl:=(le_abs_self (xeh B L T H M τ C χ-
    xfi B L T H M τ C χ)).trans hc
  linarith only [hl,hi]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter PublishedInputs Classical
open scoped Topology
theorem xif {B M:ℕ}
    (I:Finset (xac M)) (S:Fin M → Finset ℕ)
    (R:xaa B → I.powerset) :
    0 ≤ xck B I S R:=by
  apply xdC
  intro p A
  let:Fact p.val.Prime:=⟨xao B p.val p.property⟩
  exact xfR I S p.val A
theorem xpu {B M:ℕ}
    (I:Finset (xac M)) (S:Fin M → Finset ℕ)
    (hsize : ∀ p ∈ xaa B,M < p) :
    (∑ R,xck B I S R) = 1:=by
  apply xdP
  intro p
  let:Fact p.val.Prime:=⟨xao B p.val p.property⟩
  exact xfS I S p.val (hsize p.val p.property)
noncomputable def xdV (B L T H M:ℕ) (τ C:ℝ)
    (χ:xac M → ℝ) (S:xaD B M)
    (R:xaa B → (xai B L T H M τ C (xaZ S)).powerset):ℝ:=
  xaV (fun i k => xcd B L T H M τ C (xaZ S) χ
      (xaR _ (xaa B) R) i k-
    xbh B L T H M τ C (xaZ S) χ i k)
noncomputable def xeT (B L T H M:ℕ) (τ C:ℝ)
    (χ:xac M → ℝ) (S:xaD B M):ℝ:=
  xad
    (xck B (xai B L T H M τ C (xaZ S))
      (xaZ S)) (xdV B L T H M τ C χ S)
noncomputable def xcp (B L T H M:ℕ) (τ C:ℝ)
    (χ:xac M → ℝ) (r : ∀ p:xaa B,ZMod p.val):ℝ:=
  xdV B L T H M τ C χ (xbE r)
    (xdU (xai B L T H M τ C (xaZ (xbE r)))
      (xbE r) r)
theorem xnM (B L T H M:ℕ) (τ C:ℝ)
    (χ:xac M → ℝ) :
    (∑ S:xaD B M,xcl univ
      (fun p:xaa B => fun _:Fin M => 1/(p.val:ℝ)) S *
        xeT B L T H M τ C χ S) =
      xeh B L T H M τ C χ:=by
  exact xgo (fun S => xad
    (xck B (xai B L T H M τ C (fun i => (S i).val))
      (fun i => (S i).val))
    (fun R => xaV (fun i k =>
      xcd B L T H M τ C (fun i => (S i).val) χ
        (xaR _ (xaa B) R) i k-
      xbh B L T H M τ C (fun i => (S i).val) χ i k)))
theorem xnL {B L T H M:ℕ} {τ C:ℝ}
    (χ:xac M → ℝ) (hsize : ∀ p ∈ xaa B,M < p)
    (hcap : ∀ S R,|xdV B L T H M τ C χ S R| ≤ (B:ℝ)^10)
    (S:xaD B M) : |xeT B L T H M τ C χ S| ≤ (B:ℝ)^10:=by
  let w:=xck B (xai B L T H M τ C (xaZ S))
    (xaZ S)
  exact (xgX w _ (xif _ _)).trans
    ((xbJ w (xif _ _) (hcap S)).trans_eq
      (xbT w (xpu _ _ hsize) _))
theorem xns {B L T H M:ℕ} {τ C:ℝ}
    [∀ p:xaa B,NeZero p.val]
    (χ:xac M → ℝ) (hsize : ∀ p ∈ xaa B,M < p) :
    xad (xaQ B) (xcp B L T H M τ C χ) =
      ∑ S:xaD B M,xcX univ
        (fun p:xaa B => fun _:Fin M => 1/(p.val:ℝ)) S *
          xeT B L T H M τ C χ S:=by
  exact xnz hsize
    (fun S => xai B L T H M τ C (xaZ S))
    (xdV B L T H M τ C χ)
theorem xnr {B L T H M:ℕ} {τ C:ℝ}
    [∀ p:xaa B,NeZero p.val]
    (hB:1 < B) (hM:M ≤ B^2) (χ:xac M → ℝ)
    (hsize : ∀ p ∈ xaa B,M < p)
    (hcap : ∀ S R,|xdV B L T H M τ C χ S R| ≤ (B:ℝ)^10) :
    |xad (xaQ B) (xcp B L T H M τ C χ)-
      xeh B L T H M τ C χ| ≤ 2/(B:ℝ):=by
  have hc:=xgs hB hM
    (xeT B L T H M τ C χ) (C:=1) (by norm_num)
    (fun S => by simpa only [one_mul] using xnL χ hsize hcap S)
  rw [xfp M (xaa B) (xao B) hsize] at hc
  rw [← xns χ hsize,xnM] at hc
  simpa only [mul_one] using hc
theorem xnv
    (hFord:xbe) (hMertens:xaG)
    {L:ℕ} (hL:1 ≤ L) {τ:ℝ} (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M:ℕ),
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) → 0 < M → M ≤ B^2 →
      (M:ℝ) ≤ Real.exp B → ∀ χ:xac M → ℝ,
      (∀ e,0 ≤ χ e ∧ χ e ≤ 1) →
      xax B (fun u => xcp B L T H M τ C χ
        (xbc B u)) ≤
        K*(B:ℝ)^(-(7/200:ℝ))+(B:ℝ)^10*xcA B+2/(B:ℝ):=by
  obtain ⟨K,hK,hbound⟩:=xjc hFord hMertens hL hτ hτsmall
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,xeP hL hτ hτsmall,eventually_ge_atTop 2]
    with B hbound hcap hB
  intro C T H M hT hTs hM0 hM hMexp χ hχ
  let : ∀ p:xaa B,NeZero p.val:=
    fun p => ⟨(xao B p.val p.property).ne_zero⟩
  have hsize : ∀ p ∈ xaa B,M < p:=fun _ hp => (xdy hB hM hp).1
  have hc:=xnr (by omega:1 < B) hM χ hsize
    (fun S R => hcap C T H M hM0 hM (xaZ S) χ hχ
      (xaR _ (xaa B) R))
  have he:xax B (fun u => xcp B L T H M τ C χ
      (xbc B u)) =
      xad (xaQ B) (xcp B L T H M τ C χ):=by
    exact (xeX B (fun r _ => xcp B L T H M τ C χ r)).trans
      (congrArg (xad (xaQ B))
        (funext (fun _ => xbT _ (xeU B) _)))
  rw [he]
  have hi:=hbound C T H M hT hTs hM0 hM hMexp χ hχ
  have hu:=(le_abs_self _).trans hc
  linarith only [hi,hu]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter PublishedInputs Classical
open scoped Topology
noncomputable def xaI (B L T H M:ℕ) (τ C:ℝ)
    (χ:xac M → ℝ) (u:ℕ):ℝ:=
  xaV (fun i k => xbo B L T H M τ C χ u i k-
    xbh B L T H M τ C (fun i => xag B (u+(i.val+1))) χ i k)
theorem xir {B L T H M u:ℕ} {τ C:ℝ}
    (hT:T ≤ xab B) (χ:xac M → ℝ)
    (hf : ¬ xcI B L T H M τ C (fun i => xag B (u+(i.val+1))))
    (ha : ¬ xdt B L T H M τ C u)
    (hm : ¬ xdu B L T H M τ C u) :
    xaI B L T H M τ C χ u =
      xcp B L T H M τ C χ (xbc B u):=by
  have hk:=xix hT χ
    (fun e he hw => hf ⟨e,he,hw⟩) ha hm
  unfold xaI
  rw [hk]
  unfold xcp xdV
  rw [xeZ]
  have hs:xaZ (xbB B M u) =
      (fun i => xag B (u+(i.val+1))):=
    funext (xfI B M u)
  rw [hs]
  have hd:xbc B u = (fun p:xaa B => (u:ZMod p.val)):=by
    funext p
    let:NeZero p.val:=⟨(xao B p.val p.property).ne_zero⟩
    exact xfH u
  rw [hd]
theorem xiv {B L T H M u:ℕ} {τ C:ℝ}
    (hT:T ≤ xab B) (χ:xac M → ℝ)
    (hcap:xaI B L T H M τ C χ u ≤ (B:ℝ)^10) :
    xaI B L T H M τ C χ u ≤
      xcp B L T H M τ C χ (xbc B u)+
        (B:ℝ)^10 *
          ((if xcI B L T H M τ C
            (fun i => xag B (u+(i.val+1))) then 1 else 0)+
           (if xdt B L T H M τ C u then 1 else 0)+
           (if xdu B L T H M τ C u then 1 else 0)):=by
  have hg:0 ≤ xcp B L T H M τ C χ (xbc B u):=
    xhu _
  have hQ:0 ≤ (B:ℝ)^10:=pow_nonneg (Nat.cast_nonneg B) _
  by_cases hf:xcI B L T H M τ C
      (fun i => xag B (u+(i.val+1)))
  · simp only [hf,ite_true]
    split_ifs <;> nlinarith
  · by_cases ha:xdt B L T H M τ C u
    · simp only [hf,ha,ite_false,ite_true]
      split_ifs <;> nlinarith
    · by_cases hm:xdu B L T H M τ C u
      · simp only [hf,ha,hm,ite_false,ite_true]
        nlinarith
      · rw [xir hT χ hf ha hm]
        simp only [hf,ha,hm,ite_false,mul_zero,add_zero,le_refl]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
noncomputable def xcY (B:ℕ):ℝ:=
  72*(B:ℝ)^17/(xab B:ℝ)
theorem xlf {B N:ℕ} (hB:2 ≤ B) (hN:N ≤ B^6)
    {a b:ℝ}
    (ha:a ≤ 12*(N:ℝ)*(B:ℝ)/(Real.log 2*xab B))
    (hb:b ≤ 24*(N:ℝ)*(B:ℝ)/(Real.log 2*xab B)) :
    (B:ℝ)^10*(a+b) ≤ xcY B:=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  have hP:(0:ℝ) < xab B:=by
    exact_mod_cast (show 0 < xab B from pow_pos (by omega) 1000)
  have hNr:(N:ℝ) ≤ (B:ℝ)^6:=by exact_mod_cast hN
  have hlog:(1/2:ℝ) ≤ Real.log 2:=by have h:=Real.log_two_gt_d9; linarith
  have hr:1/(Real.log 2*xab B) ≤ 2/(xab B:ℝ):=by
    have hm:(xab B:ℝ)/2 ≤ Real.log 2*xab B:=by nlinarith
    exact (one_div_le_one_div_of_le (by positivity) hm).trans_eq (by ring)
  calc
    _ ≤ (B:ℝ)^10*(12*(N:ℝ)*B/(Real.log 2*xab B)+
        24*(N:ℝ)*B/(Real.log 2*xab B)):=
      mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity)
    _ = 36*(B:ℝ)^10*(N:ℝ)*B*(1/(Real.log 2*xab B)):=by ring
    _ ≤ 36*(B:ℝ)^10*((B:ℝ)^6)*B*(2/(xab B:ℝ)):=by gcongr
    _ = xcY B:=by unfold xcY; ring
theorem xkX :
    Tendsto xcY atTop (𝓝 0):=by
  have h:=(xey (k:=17) (by norm_num)).comp
    tendsto_natCast_atTop_atTop
  have hh:Tendsto (fun B:ℕ => (B:ℝ)^17/(xab B:ℝ)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,xab,Nat.cast_pow] using h
  have ht:=hh.const_mul 72
  simp only [mul_zero] at ht
  convert! ht using 1
  funext B
  unfold xcY
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter PublishedInputs Classical
open scoped Topology
theorem xiB
    (hFord:xbe) (hMertens:xaG)
    {L:ℕ} (hL:1 ≤ L) {τ:ℝ} (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M:ℕ),
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) → T ≤ xab B →
      0 < M → M ≤ B^2 → (M:ℝ) ≤ Real.exp B →
      ∀ χ:xac M → ℝ,(∀ e,0 ≤ χ e ∧ χ e ≤ 1) →
      xax B (xaI B L T H M τ C χ) ≤
        K*(B:ℝ)^(-(7/200:ℝ))+(B:ℝ)^10*xcA B+
        xcY B+
        (B:ℝ)^10*(5*(M:ℝ)^3*(B:ℝ)^3/(Real.log 2*xab B))+4/(B:ℝ):=by
  obtain ⟨K,hK,hmask⟩:=xnv hFord hMertens hL hτ hτsmall
  refine ⟨K,hK,?_⟩
  filter_upwards [hmask,xiU hL hτ hτsmall,
    xeP hL hτ hτsmall,xfl hL hτ hτsmall,
    eventually_ge_atTop 2] with B hmask hforced hcap hcount hB
  intro C T H M hT hTs hTP hM0 hM hMexp χ hχ
  have hTe:(T:ℝ) ≤ Real.exp B:=hTs.trans (Real.exp_le_exp.mpr (by
    have hBr:=Nat.cast_nonneg (α:=ℝ) B
    nlinarith))
  have hP:0 < xab B:=pow_pos (by omega) _
  have hsize : ∀ p ∈ xaa B,M < p:=
    fun _ hp => (xdy hB hM hp).1
  have hhalf : ∀ p ∈ xaa B,2*M ≤ p:=
    fun _ hp => (xdy hB hM hp).2
  have hN:M^2*B^2 ≤ B^6:=by
    calc
      _ ≤ (B^2)^2*B^2:=Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM 2)
      _ = _:=by ring
  let fa:=fun u => if xdt B L T H M τ C u then (1:ℝ) else 0
  let fm:=fun u => if xdu B L T H M τ C u then (1:ℝ) else 0
  let ff:=fun u => if xcI B L T H M τ C
    (fun i => xag B (u+(i.val+1))) then (1:ℝ) else 0
  have ha:=xiF hB hTe hMexp hP hTP
    (fun S => hcount C T H M S)
  have hm:=xnx hB hTe hMexp hP hsize hhalf
    (fun S => hcount C T H M S)
  have hcoeff:(B:ℝ)^10*(xax B fa+xax B fm) ≤
      xcY B:=xlf hB hN ha hm
  have hpoint u:xaI B L T H M τ C χ u ≤
      xcp B L T H M τ C χ (xbc B u)+
        (B:ℝ)^10*(ff u+fa u+fm u):=by
    apply xiv hTP χ
    have hc : |xaI B L T H M τ C χ u| ≤ (B:ℝ)^10:=
      hcap C T H M hM0 hM (fun i => xag B (u+(i.val+1))) χ hχ
        (xaR _ (xaa B)
          (xcK B _ (xbM u)))
    exact (le_abs_self _).trans hc
  have he:=xiP B hpoint
  rw [xfg,xgd,
    xfg,xfg] at he
  have hfo:=hforced C T H M hTe hMexp hM
  rw [xgd] at hfo
  have hma:=hmask C T H M hT hTs hM0 hM hMexp χ hχ
  change (B:ℝ)^10*xax B ff ≤
    (B:ℝ)^10*(5*(M:ℝ)^3*(B:ℝ)^3/(Real.log 2*xab B))+2/(B:ℝ) at hfo
  calc
    _ ≤ xax B (fun u => xcp B L T H M τ C χ (xbc B u))+
        (B:ℝ)^10*xax B ff+
        (B:ℝ)^10*(xax B fa+xax B fm):=he.trans_eq (by ring)
    _ ≤ (K*(B:ℝ)^(-(7/200:ℝ))+(B:ℝ)^10*xcA B+2/(B:ℝ))+
        ((B:ℝ)^10*(5*(M:ℝ)^3*(B:ℝ)^3/(Real.log 2*xab B))+2/(B:ℝ))+
        xcY B:=add_le_add (add_le_add hma hfo) hcoeff
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
noncomputable def xeE (K:ℝ) (B:ℕ):ℝ:=
  K*(B:ℝ)^(-(7/200:ℝ))+(B:ℝ)^10*xcA B+
    xcY B+10*(B:ℝ)^19/(xab B:ℝ)+4/(B:ℝ)
theorem xiN (K:ℝ) :
    Tendsto (xeE K) atTop (𝓝 0):=by
  have hr:=(tendsto_rpow_neg_atTop (by norm_num:(0:ℝ) < 7/200)).comp
    tendsto_natCast_atTop_atTop
  have hp:=(xey (k:=19) (by norm_num)).comp
    tendsto_natCast_atTop_atTop
  have hp' : Tendsto (fun B:ℕ => (B:ℝ)^19/(xab B:ℝ)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,xab,Nat.cast_pow] using hp
  have hi:Tendsto (fun B:ℕ => 4/(B:ℝ)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht:=((((hr.const_mul K).add xln).add
    xkX).add (hp'.const_mul 10)).add hi
  simp only [mul_zero,add_zero] at ht
  convert! ht using 1
  funext B
  unfold xeE
  simp only [Function.comp_def]
  ring
theorem xmz {B M:ℕ} (hB:2 ≤ B) (hM:M ≤ B^2) :
    (B:ℝ)^10*(5*(M:ℝ)^3*(B:ℝ)^3/(Real.log 2*xab B)) ≤
      10*(B:ℝ)^19/(xab B:ℝ):=by
  have hP:(0:ℝ) < xab B:=by
    exact_mod_cast (show 0 < xab B from pow_pos (by omega) _)
  have hMr:(M:ℝ) ≤ (B:ℝ)^2:=by exact_mod_cast hM
  have hlog:(1/2:ℝ) ≤ Real.log 2:=by have h:=Real.log_two_gt_d9; linarith
  have hinv:1/(Real.log 2*xab B) ≤ 2/(xab B:ℝ):=by
    have hh:(xab B:ℝ)/2 ≤ Real.log 2*xab B:=by nlinarith
    exact (one_div_le_one_div_of_le (by positivity) hh).trans_eq (by ring)
  calc
    _ = 5*(B:ℝ)^10*(M:ℝ)^3*(B:ℝ)^3*(1/(Real.log 2*xab B)):=by ring
    _ ≤ 5*(B:ℝ)^10*((B:ℝ)^2)^3*(B:ℝ)^3*(2/(xab B:ℝ)):=by gcongr
    _ = _:=by ring
theorem xiC
    (hFord:PublishedInputs.xbe)
    (hMertens:PublishedInputs.xaG)
    {L:ℕ} (hL:1 ≤ L) {τ:ℝ} (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∃ E:ℕ → ℝ,Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M:ℕ),
        0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) → T ≤ xab B →
        0 < M → M ≤ B^2 → (M:ℝ) ≤ Real.exp B →
        ∀ χ:xac M → ℝ,(∀ e,0 ≤ χ e ∧ χ e ≤ 1) →
          xax B (xaI B L T H M τ C χ) ≤ E B:=by
  obtain ⟨K,_,hbound⟩:=xiB hFord hMertens hL hτ hτsmall
  refine ⟨xeE K,xiN K,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 2] with B hbound hB
  intro C T H M hT hTs hTP hM0 hM hMexp χ hχ
  exact (hbound C T H M hT hTs hTP hM0 hM hMexp χ hχ).trans
    (by unfold xeE; linarith only [xmz hB hM])
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xiI {a b c m m' n n' p:ℕ}
    (hp:p.Prime) (hsq:Squarefree (a*b))
    (he:a*b*m+b = c*n) (he' : a*b*m'+b = c*n')
    (hn:n ≡ n' [MOD p^2]):p ∣ m ↔ p ∣ m':=by
  have hab:a*b*m ≡ a*b*m' [MOD p^2]:=
    Nat.ModEq.add_right_cancel' b (by simpa only [he,he'] using hn.mul_left c)
  by_cases hd:p ∣ a*b
  · have hdd : ¬ p^2 ∣ a*b:=by
      simpa only [pow_two] using (Nat.squarefree_iff_prime_squarefree.mp hsq p hp)
    rw [← xhO hp hd hdd,← xhO hp hd hdd]
    exact hab.dvd_iff (dvd_refl _)
  · have h:=hab.dvd_iff (dvd_pow_self p (by omega:2 ≠ 0))
    have hna : ¬ p ∣ a:=fun ha => hd (dvd_mul_of_dvd_left ha b)
    have hnb : ¬ p ∣ b:=fun hb => hd (dvd_mul_of_dvd_right hb a)
    simpa only [hp.dvd_mul,hna,hnb,false_or] using h
theorem xkV {B n m:ℕ}
    (h:n ≡ m [MOD xar B]) :
    xag B n = xag B m:=by
  simpa only [prod_empty,Nat.div_one] using
    xkW (A:=∅) h (empty_subset _) (one_dvd n) (one_dvd m)
theorem xfn {B M u v:ℕ}
    (h:u ≡ v [MOD xar B]) :
    (fun i:Fin M => xag B (u+(i.val+1))) =
      (fun i:Fin M => xag B (v+(i.val+1))):=by
  funext i
  exact xkV (h.add_right _)
theorem xkm {B L T H M:ℕ} {τ C:ℝ}
    {S:Fin M → Finset ℕ} (hS : ∀ i,S i ⊆ xaa B)
    {e:xac M} (he:e ∈ xai B L T H M τ C S) :
    Squarefree (xan e*xah e):=by
  obtain ⟨hs,ha⟩:=xaW.mp he
  have hlow:=(xbb.mp hs.1).1.trans (hS e.1.1)
  have hhigh:=(xbb.mp hs.2).1.trans (hS e.1.2)
  apply (Nat.squarefree_mul ha.2.2.2.2.2.1.symm).mpr
  exact ⟨xeW _ (fun p hp => xao B p (hhigh hp)),
    xeW _ (fun p hp => xao B p (hlow hp))⟩
theorem xke {B L T H M u v:ℕ} {τ C:ℝ}
    (hT:T ≤ xab B) (h:u ≡ v [MOD xar B])
    {e:xac M}
    (he:e ∈ xai B L T H M τ C
      (fun i => xag B (u+(i.val+1)))) :
    xag B (xbM u e) =
      xag B (xbM v e):=by
  have hs:=xfn (M:=M) h
  have he':=he
  rw [hs] at he'
  have hsq:=xkm (fun _ => filter_subset _ _) he
  have heq:=xem hT he
  have heq':=xem hT he'
  ext p
  by_cases hp:p ∈ xaa B
  · have hprime:=xao B p hp
    have hn:=(h.add_right (e.1.1.val+1)).of_dvd (xfh hp)
    simp only [xag,mem_filter,hp,true_and]
    exact xiI hprime hsq heq heq' hn
  · simp [xag,hp]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xdw (B L T H M:ℕ) (τ C:ℝ)
    (χ:xac M → ℝ) (u:ℕ) :
    xbo B L T H M τ C χ u =
      xaB
        (fun e:xai B L T H M τ C (fun i => xag B (u+(i.val+1))) => e.val.1.1)
        (fun e => e.val.1.2)
        (fun e => xaK B L τ C (fun i => xag B (u+(i.val+1))) χ e.val
          (xag B (xbM u e.val))):=by
  funext i k
  unfold xbo xcd xaB
  simp only [xiM]
theorem xiy {B L T H M u v:ℕ} {τ C:ℝ}
    (hT:T ≤ xab B) (h:u ≡ v [MOD xar B])
    (χ:xac M → ℝ) :
    xbo B L T H M τ C χ u = xbo B L T H M τ C χ v:=by
  rw [xdw,xdw]
  have hs:=xfn (M:=M) h
  rw [hs]
  funext i k
  unfold xaB
  apply sum_congr rfl
  intro e _
  have he:e.val ∈ xai B L T H M τ C
      (fun i => xag B (u+(i.val+1))):=by
    rw [hs]
    exact e.property
  dsimp only
  rw [xke hT h he]
theorem xiu {B L T H M u v:ℕ} {τ C:ℝ}
    (hT:T ≤ xab B) (h:u ≡ v [MOD xar B])
    (χ:xac M → ℝ) :
    xaI B L T H M τ C χ u = xaI B L T H M τ C χ v:=by
  unfold xaI
  rw [xiy hT h χ,xfn h]
noncomputable def xdX (B L T H M:ℕ) (τ C:ℝ)
    (χ:xac M → ℝ) (a:ZMod (xar B)):ℝ:=
  xaI B L T H M τ C χ a.val
theorem xfN {B L T H M:ℕ} {τ C:ℝ}
    (hT:T ≤ xab B) (χ:xac M → ℝ) (u:ℕ) :
    xdX B L T H M τ C χ u = xaI B L T H M τ C χ u:=by
  unfold xdX
  rw [ZMod.val_natCast]
  exact xiu hT (Nat.mod_modEq u _) χ
theorem xit {B L T H M:ℕ} {τ C:ℝ}
    (hT:T ≤ xab B) (χ:xac M → ℝ) :
    Tendsto (fun N:ℕ => (∑ u ∈ range N,xaI B L T H M τ C χ u)/(N:ℝ))
      atTop (𝓝 (xax B (xaI B L T H M τ C χ))):=by
  let f:=xdX B L T H M τ C χ
  have hf (u:ℕ):f u = xaI B L T H M τ C χ u:=
    xfN hT χ u
  have ht:=xfM f 1
  simp only [pow_one,hf] at ht
  have hs:=xdq (fun a:ZMod (xar B) => (f a:ℂ))
  have hs' : (∑ a:ZMod (xar B),f a) =
      ∑ u ∈ range (xar B),xaI B L T H M τ C χ u:=by
    simp only [hf] at hs
    exact_mod_cast hs
  have hQ:xar B = ∏ p ∈ xaa B,p^2:=by
    unfold xar
    exact (prod_pow _ _ _).symm
  have hQr:(xar B:ℝ) = ∏ p ∈ xaa B,(p:ℝ)^2:=by
    rw [hQ]
    simp only [Nat.cast_prod,Nat.cast_pow]
  rw [hs',hQr,hQ] at ht
  exact ht
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xlu {a b c n m N:ℕ} {j:ℤ}
    (_ha:0 < a) (hb:0 < b) (hc:0 < c) (hba:b ≤ a)
    (hn:0 < n) (hbn:b ∣ n) (han:(a:ℤ) ∣ (n:ℤ)+j)
    (hm:xaF a b c n = m) (he:c*n = a*b*m+b) :
    n ∈ xcm a b c N j ↔ c*n < b*(N+1):=by
  have hcut:c*n < b*(N+1) ↔ a*m < N:=by
    rw [he]
    constructor <;> intro h <;> nlinarith
  rw [hcut]
  constructor
  · intro h
    simpa only [hm] using (mem_filter.mp h).2.2.2.1
  · intro h
    have hbm:b*m < N:=(Nat.mul_le_mul_right m hba).trans_lt h
    have hnN:n ≤ b*N:=by
      have h1:a*m+1 ≤ N:=h
      have h2:c*n ≤ b*N:=by nlinarith
      have h3:n ≤ c*n:=Nat.le_mul_of_pos_left n hc
      exact h3.trans h2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,hnN⟩,hbn,han,
      by simpa only [hm] using h,by simpa only [hm] using hbm⟩
theorem xkj {B L T H M u N:ℕ} {τ C:ℝ}
    (hT:T ≤ xab B) {e:xac M}
    (he:e ∈ xai B L T H M τ C
      (fun i => xag B (u+(i.val+1)))) :
    u+(e.1.1.val+1) ∈ xbi N (xbC B e) ↔
      xae e*(u+(e.1.1.val+1)) < xah e*(N+1):=by
  obtain ⟨hs,ha⟩:=xaW.mp he
  have hlo:=(xbb.mp hs.1).1
  have hhi:=(xbb.mp hs.2).1
  have hloP:=hlo.trans (show xag B (u+(e.1.1.val+1)) ⊆ xaa B
    from filter_subset _ _)
  have hhiP:=hhi.trans (show xag B (u+(e.1.2.val+1)) ⊆ xaa B
    from filter_subset _ _)
  have hb:0 < xah e:=prod_pos (fun p hp => (xao B p (hloP hp)).pos)
  have haa:0 < xan e:=prod_pos (fun p hp => (xao B p (hhiP hp)).pos)
  have hbd:xah e ∣ u+(e.1.1.val+1):=(xcq hloP).mpr hlo
  have had:xan e ∣ u+(e.1.2.val+1):=(xcq hhiP).mpr hhi
  have hshift:((u+(e.1.1.val+1):ℕ):ℤ)+(xaP e:ℤ) =
      (u+(e.1.2.val+1):ℕ):=by
    rw [show (xaP e:ℤ) = (e.1.2.val:ℤ)-e.1.1.val from Int.ofNat_sub ha.1.le]
    push_cast
    ring
  have hcoeff:=ha.2.2.2.2.2.2.2.2.1
  unfold xbi
  rw [xeM ha]
  change _ ∈ xcm (xan e) (xah e)
    (∏ p ∈ xag B (xae e),p) N (xaP e) ↔ _
  rw [← hcoeff]
  apply xlu haa hb ha.2.2.2.1
    (by have:=ha.2.2.2.2.1; omega) (by omega) hbd
    (by rw [hshift]; exact_mod_cast had) rfl
  exact (xem hT he).symm
noncomputable def xbg {M:ℕ} (B T N u:ℕ)
    (e:xac M):ℝ:=
  if xae e*(u+(e.1.1.val+1)) < xah e*(N+1) then
    xdf (xbL B) (xbA T) e else 0
theorem xlT {M:ℕ} (B T N u:ℕ) (e:xac M) :
    0 ≤ xbg B T N u e ∧ xbg B T N u e ≤ 1:=by
  unfold xbg xdf xbL xbA
  split_ifs
  · have h1:=xbX (Real.log (xae e)/(B:ℝ))
    have h2:=xbX ((xan e:ℝ)/(T*xae e))
    have h3:=xbX ((xah e:ℝ)/(T*xae e))
    exact ⟨mul_nonneg (mul_nonneg h1.1 h2.1) h3.1,
      (mul_le_mul (mul_le_mul h1.2 h2.2 h2.1 (by norm_num)) h3.2 h3.1 (by norm_num)).trans_eq (by norm_num)⟩
  · exact ⟨le_rfl,by norm_num⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbS (S:Finset ℕ) (m:ℕ):ℝ:=
  ∑ D ∈ S.powerset.filter (fun D => D.card ≤ m),(-1:ℝ)^D.card
theorem xjU (S:Finset ℕ) (m:ℕ) :
    xbS S m = ∑ k ∈ range (m+1),(-1:ℝ)^k*(S.card.choose k):=by
  classical
  have hf:=sum_fiberwise_of_maps_to (g:=Finset.card)
    (s:=S.powerset.filter (fun D => D.card ≤ m)) (t:=range (m+1))
    (fun D hD => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hD).2))
    (fun D => (-1:ℝ)^D.card)
  rw [xbS,← hf]
  apply sum_congr rfl
  intro k hk
  have hkm:k ≤ m:=Nat.le_of_lt_succ (mem_range.mp hk)
  have he:(S.powerset.filter (fun D => D.card ≤ m)).filter (fun D => D.card = k) =
      S.powersetCard k:=by
    ext D
    simp only [mem_filter,mem_powerset,mem_powersetCard]
    constructor
    · rintro ⟨⟨hDS,_⟩,hDk⟩
      exact ⟨hDS,hDk⟩
    · rintro ⟨hDS,hDk⟩
      exact ⟨⟨hDS,hDk.trans_le hkm⟩,hDk⟩
  rw [he]
  trans ∑ _D ∈ S.powersetCard k,(-1:ℝ)^k
  · apply sum_congr rfl
    intro D hD
    rw [(mem_powersetCard.mp hD).2]
  · simp [mul_comm]
theorem xfr (S:Finset ℕ) (r:ℕ) :
    xbS S (2*r) = if S = ∅ then 1 else ((S.card-1).choose (2*r):ℝ):=by
  classical
  rw [xjU]
  by_cases hS:S = ∅
  · subst S
    rw [if_pos rfl,sum_eq_single 0]
    · simp
    · intro k _ hk
      simp only [card_empty]
      rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
      simp
    · simp
  · rw [if_neg hS]
    have hs:S.card = (S.card-1)+1:=by have:=card_pos.mpr (nonempty_iff_ne_empty.mpr hS); omega
    have h:=Int.alternating_sum_range_choose_eq_choose (n:=S.card-1) (m:=2*r)
    have hr:(-1:ℤ)^(2*r) = 1:=by simp [pow_mul]
    rw [← hs,hr,one_mul] at h
    exact_mod_cast h
theorem xgv (S:Finset ℕ) (r:ℕ):0 ≤ xbS S (2*r):=by
  rw [xfr]
  split_ifs <;> positivity
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xjV (S:Finset ℕ) (r:ℕ) :
    xbS S (2*r) ≤ (if S = ∅ then 1 else 0)+(4:ℝ)^S.card/(4:ℝ)^r:=by
  classical
  rw [xfr]
  by_cases hS:S = ∅
  · simp only [hS,ite_true,card_empty,pow_zero]
    have h:0 ≤ (1:ℝ)/4^r:=by positivity
    linarith
  · simp only [hS,ite_false,zero_add]
    by_cases hcard:S.card ≤ 2*r
    · have hlt:S.card-1 < 2*r:=by
        have hp:=card_pos.mpr (nonempty_iff_ne_empty.mpr hS)
        omega
      rw [Nat.choose_eq_zero_of_lt hlt,Nat.cast_zero]
      positivity
    · have hcr:2*r ≤ S.card:=by omega
      have hchoose:((S.card-1).choose (2*r):ℝ) ≤ (2:ℝ)^(S.card-1):=by
        exact_mod_cast Nat.choose_le_two_pow (S.card-1) (2*r)
      apply hchoose.trans
      apply (le_div_iff₀ (by positivity:(0:ℝ) < 4^r)).mpr
      calc
        (2:ℝ)^(S.card-1)*4^r = 2^(S.card-1+2*r):=by
          rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_add]
        _ ≤ 2^(2*S.card):=pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 4^S.card:=by rw [show (4:ℝ) = 2^2 by norm_num,pow_mul]
noncomputable def brunMean (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ):ℝ:=
  ∑ E ∈ P.powerset,xaf P g E*xbS E (2*r)
theorem xjK (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p ≤ 1) {B:ℝ} (hB : ∑ p ∈ P,g p ≤ B) :
    brunMean P g r ≤ (∏ p ∈ P,(1-g p))+Real.exp (3*B)/(4:ℝ)^r:=by
  classical
  have he:(∑ E ∈ P.powerset,xaf P g E*(if E = ∅ then 1 else 0)) =
      ∏ p ∈ P,(1-g p):=by
    rw [sum_eq_single ∅]
    · simp [xaf]
    · intro E _ hE
      simp [hE]
    · simp
  have hm:(∑ E ∈ P.powerset,xaf P g E*(4:ℝ)^E.card) =
      ∏ p ∈ P,(1+3*g p):=by
    simpa only [prod_const,show ∀ p,1-g p+g p*4 = 1+3*g p by intro p; ring] using
      xeH P g (fun _ => 4)
  have hp:(∏ p ∈ P,(1+3*g p)) ≤ Real.exp (3*B):=by
    calc
      _ ≤ ∏ p ∈ P,Real.exp (3*g p):=Finset.prod_le_prod
        (fun p hp => by linarith [(hg p hp).1])
        (fun p _ => by simpa only [add_comm] using Real.add_one_le_exp (3*g p))
      _ = Real.exp (3*∑ p ∈ P,g p):=by rw [mul_sum,Real.exp_sum]
      _ ≤ _:=Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ ∑ E ∈ P.powerset,xaf P g E *
        ((if E = ∅ then 1 else 0)+(4:ℝ)^E.card/(4:ℝ)^r):=by
      apply sum_le_sum
      intro E hE
      exact mul_le_mul_of_nonneg_left (xjV E r)
        (xbZ (mem_powerset.mp hE) hg)
    _ = (∏ p ∈ P,(1-g p))+(∏ p ∈ P,(1+3*g p))/(4:ℝ)^r:=by
      simp only [mul_add,← mul_div_assoc,sum_add_distrib,← sum_div,he,hm]
    _ ≤ _:=add_le_add le_rfl (div_le_div_of_nonneg_right hp (pow_nonneg (by norm_num:(0:ℝ) ≤ 4) r))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xgu (P E:Finset ℕ) (m:ℕ) :
    xbS (P ∩ E) m = ∑ D ∈ P.powerset.filter (fun D => D.card ≤ m),
      if D ⊆ E then (-1:ℝ)^D.card else 0:=by
  classical
  rw [xbS,← sum_filter]
  apply sum_congr
  · ext D
    simp only [mem_filter,mem_powerset,subset_inter_iff]
    tauto
  · intros; rfl
theorem xjJ (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ) :
    brunMean P g r = ∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2*r),
      (-1:ℝ)^D.card * ∏ p ∈ D,g p:=by
  classical
  have he (E:Finset ℕ) (hE:E ∈ P.powerset):E = P ∩ E:=by
    symm
    exact inter_eq_right.mpr (mem_powerset.mp hE)
  have hexp (E:Finset ℕ) (hE:E ∈ P.powerset):xbS E (2*r) =
      ∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2*r),
        if D ⊆ E then (-1:ℝ)^D.card else 0:=
    (congrArg (fun T => xbS T (2*r)) (he E hE)).trans (xgu P E (2*r))
  unfold brunMean
  rw [sum_congr rfl (fun E hE => congrArg (fun t => xaf P g E*t) (hexp E hE))]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D hD
  calc
    _ = (-1:ℝ)^D.card * ∑ E ∈ P.powerset,
        if D ⊆ E then xaf P g E else 0:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro E _
      split_ifs <;> ring
    _ = _:=by rw [xeG P D g (mem_powerset.mp (mem_filter.mp hD).1)]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xca {ι:Type*} [Fintype ι]
    (P:ι → Finset ℕ) (r:ι → ℕ):Finset (ι → Finset ℕ):=by
  classical
  exact Fintype.piFinset (fun i => (P i).powerset.filter (fun D => D.card ≤ 2*r i))
noncomputable def xbd {ι:Type*} [Fintype ι] (D:ι → Finset ℕ):Finset ℕ:=
  univ.biUnion D
noncomputable def xcW {ι:Type*} [Fintype ι] (D:ι → Finset ℕ):ℝ:=
  ∏ i,(-1:ℝ)^(D i).card
theorem xek {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (D:ι → Finset ℕ):D ∈ xca P r ↔ ∀ i,D i ⊆ P i ∧ (D i).card ≤ 2*r i:=by
  classical
  simp only [xca,Fintype.mem_piFinset,mem_filter,mem_powerset]
theorem xjC {ι:Type*} [Fintype ι] (D:ι → Finset ℕ) : |xcW D| = 1:=by
  simp [xcW,abs_prod,abs_pow]
theorem xgt {ι:Type*} [Fintype ι] (P D:ι → Finset ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) (hD : ∀ i,D i ⊆ P i) (i:ι) :
    xbd D ∩ P i = D i:=by
  classical
  ext p
  simp only [mem_inter]
  constructor
  · rintro ⟨hp,hpi⟩
    obtain ⟨j,_,hpj⟩:=mem_biUnion.mp hp
    by_cases hji:j = i
    · simpa [hji] using hpj
    · exact False.elim (disjoint_left.mp (hP hji) (hD j hpj) hpi)
  · intro hp
    exact ⟨mem_biUnion.mpr ⟨i,mem_univ i,hp⟩,hD i hp⟩
theorem xjD {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) :
    Set.InjOn xbd (xca P r:Set (ι → Finset ℕ)):=by
  intro D hD F hF he
  funext i
  rw [← xgt P D hP (fun i => (xek P r D).mp hD i |>.1),
    ← xgt P F hP (fun i => (xek P r F).mp hF i |>.1),he]
theorem xjI {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (E:Finset ℕ):xbp (xbd P) E ≤
      ∏ i,xbS (P i ∩ E) (2*r i):=by
  classical
  by_cases hd:Disjoint (xbd P) E
  · have he (i:ι):P i ∩ E = ∅:=by
      apply disjoint_iff_inter_eq_empty.mp
      apply disjoint_left.mpr
      intro p hp hpe
      exact disjoint_left.mp hd (mem_biUnion.mpr ⟨i,mem_univ i,hp⟩) hpe
    simp [xbp,hd,he,xfr]
  · simp only [xbp,hd,ite_false]
    exact prod_nonneg (fun i _ => xgv _ _)
theorem xjE {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (E:Finset ℕ) :
    (∏ i,xbS (P i ∩ E) (2*r i)) =
      ∑ D ∈ xca P r,if xbd D ⊆ E then xcW D else 0:=by
  classical
  simp_rw [xgu]
  rw [prod_univ_sum]
  unfold xca
  apply sum_congr rfl
  intro D _
  rw [Fintype.prod_ite_zero]
  have he:(∀ i,D i ⊆ E) ↔ xbd D ⊆ E:=by
    simp only [xbd,biUnion_subset,mem_univ,forall_true_left]
  simp only [he,xcW]
theorem xjF {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) (g:ℕ → ℝ) :
    (∑ D ∈ xca P r,xcW D * ∏ p ∈ xbd D,g p) =
      ∏ i,brunMean (P i) g (r i):=by
  classical
  simp_rw [xjJ]
  rw [prod_univ_sum]
  unfold xca
  apply sum_congr rfl
  intro D hD
  have hDP (i:ι):D i ⊆ P i:=((xek P r D).mp hD i).1
  have hd:(↑(univ:Finset ι):Set ι).PairwiseDisjoint D:=by
    intro i _ j _ hij
    exact (hP hij).mono (hDP i) (hDP j)
  rw [xbd,prod_biUnion hd,xcW,← prod_mul_distrib]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xjg {P Q E:Finset ℕ} (hQP:Q ⊆ P) :
    xbp P E ≤ xbp Q E:=by
  classical
  by_cases h:Disjoint P E
  · simp [xbp,h,h.mono_left hQP]
  · simp only [xbp,h,ite_false]
    split_ifs <;> norm_num
theorem xjH {X ι:Type*} [Fintype X] [Fintype ι]
    (P:ι → Finset ℕ) (r:ι → ℕ) (E:X → Finset ℕ) (w:X → ℝ) :
    (∑ x,w x * ∏ i,xbS (P i ∩ E x) (2*r i)) =
      ∑ D ∈ xca P r,xcW D*xfa E w (xbd D):=by
  classical
  simp_rw [xjE,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  rw [xfa,mul_sum]
  apply sum_congr rfl
  intro x _
  split_ifs <;> ring
theorem xjG {X ι:Type*} [Fintype X] [Fintype ι]
    (Q:Finset ℕ) (P:ι → Finset ℕ) (r:ι → ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) (hPQ : ∀ i,P i ⊆ Q)
    (E:X → Finset ℕ) (w:X → ℝ) (hw : ∀ x,0 ≤ w x)
    (M z:ℝ) (g:ℕ → ℝ)
    (hcut : ∀ D ∈ xca P r,(∏ p ∈ xbd D,p:ℕ) ≤ z) :
    (∑ x,w x*xbp Q (E x)) ≤
      M*(∏ i,brunMean (P i) g (r i)) +
      ∑ D ∈ Q.powerset.filter (fun D => (∏ p ∈ D,p:ℕ) ≤ z),|xci E w M g D|:=by
  classical
  have hUQ:xbd P ⊆ Q:=by
    intro p hp
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hp
    exact hPQ i hi
  calc
    _ ≤ ∑ x,w x * ∏ i,xbS (P i ∩ E x) (2*r i):=by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hw x)
      exact (xjg hUQ).trans (xjI P r (E x))
    _ = M*(∏ i,brunMean (P i) g (r i)) +
        ∑ D ∈ xca P r,xcW D*xci E w M g (xbd D):=by
      rw [xjH,← xjF P r hP,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro D _
      rw [xci]
      ring
    _ ≤ M*(∏ i,brunMean (P i) g (r i)) +
        ∑ D ∈ xca P r,|xci E w M g (xbd D)|:=by
      apply add_le_add le_rfl
      apply sum_le_sum
      intro D _
      calc
        _ ≤ |xcW D*xci E w M g (xbd D)|:=le_abs_self _
        _ = _:=by rw [abs_mul,xjC,one_mul]
    _ ≤ _:=by
      apply add_le_add le_rfl
      refine le_trans (b:=∑ D ∈ (xca P r).image xbd,
        |xci E w M g D|) ?_ ?_
      · rw [Finset.sum_image (xjD P r hP)]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro F hF
        obtain ⟨D,hD,rfl⟩:=mem_image.mp hF
        apply mem_filter.mpr
        refine ⟨mem_powerset.mpr ?_,hcut D hD⟩
        intro p hp
        obtain ⟨i,_,hi⟩:=mem_biUnion.mp hp
        exact hPQ i (((xek P r D).mp hD i).1 hi)
      · intro D _ _
        exact abs_nonneg _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xpD (P:Finset ℕ) (g:ℕ → ℝ)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) :
    (∑ p ∈ P,g p) ≤ Real.log (∏ p ∈ P,(1-g p)⁻¹):=by
  rw [Real.log_prod (fun p hp => inv_ne_zero (by linarith [(hg p hp).2]))]
  apply sum_le_sum
  intro p hp
  rw [Real.log_inv]
  have h:=Real.log_le_sub_one_of_pos (show 0 < 1-g p by linarith [(hg p hp).2])
  linarith
theorem xjL (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p ≤ 1):0 ≤ brunMean P g r:=by
  classical
  apply sum_nonneg
  intro E hE
  exact mul_nonneg (xbZ (mem_powerset.mp hE) hg)
    (xgv E r)
theorem xjM (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) {B:ℝ}
    (hB:(∏ p ∈ P,(1-g p)⁻¹) ≤ Real.exp B) :
    brunMean P g r ≤ (∏ p ∈ P,(1-g p))*(1+Real.exp (4*B)/(4:ℝ)^r):=by
  have hpos:0 < ∏ p ∈ P,(1-g p):=prod_pos (fun p hp => by linarith [(hg p hp).2])
  have hsum:(∑ p ∈ P,g p) ≤ B:=by
    apply (xpD P g hg).trans
    exact (Real.log_le_log (prod_pos (fun p hp => inv_pos.mpr (by linarith [(hg p hp).2]))) hB).trans_eq (Real.log_exp B)
  have hmul:1 ≤ (∏ p ∈ P,(1-g p))*Real.exp B:=by
    rw [prod_inv_distrib] at hB
    have h:=mul_le_mul_of_nonneg_left hB hpos.le
    rwa [mul_inv_cancel₀ hpos.ne'] at h
  have he:Real.exp (3*B) ≤ (∏ p ∈ P,(1-g p))*Real.exp (4*B):=by
    have h:=mul_le_mul_of_nonneg_right hmul (Real.exp_pos (3*B)).le
    rw [show 4*B = B+3*B by ring,Real.exp_add]
    nlinarith
  calc
    _ ≤ (∏ p ∈ P,(1-g p))+Real.exp (3*B)/(4:ℝ)^r:=
      xjK P g r (fun p hp => ⟨(hg p hp).1,(hg p hp).2.le⟩) hsum
    _ ≤ (∏ p ∈ P,(1-g p))+((∏ p ∈ P,(1-g p))*Real.exp (4*B))/(4:ℝ)^r:=
      add_le_add le_rfl (div_le_div_of_nonneg_right he (by positivity))
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xkc (N:ℕ) :
    (∑ j ∈ range N,((j:ℝ)+1)/(2:ℝ)^j) = 4-2*((N:ℝ)+2)/(2:ℝ)^N:=by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,ih,pow_succ]
    push_cast
    field_simp
    ring
theorem xkd (N:ℕ) :
    (∑ j ∈ range N,((j:ℝ)+1)/(2:ℝ)^j) ≤ 4:=by
  rw [xkc]
  have:0 ≤ 2*((N:ℝ)+2)/(2:ℝ)^N:=by positivity
  linarith
theorem xjZ (N:ℕ) :
    (∑ j ∈ range N,1/(4:ℝ)^(j+1)) = (1-1/(4:ℝ)^N)/3:=by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,ih,pow_succ]
    field_simp
    ring
theorem xkb (N:ℕ):(∑ j ∈ range N,1/(4:ℝ)^(j+1)) ≤ 1:=by
  rw [xjZ]
  have:0 ≤ 1/(4:ℝ)^N:=by positivity
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xjY {ι:Type*} [Fintype ι] (e:ι → ℝ)
    (he : ∀ i,0 ≤ e i):(∏ i,(1+e i)) ≤ Real.exp (∑ i,e i):=by
  calc
    _ ≤ ∏ i,Real.exp (e i):=Finset.prod_le_prod (fun i _ => by linarith [he i])
      (fun i _ => by simpa only [add_comm] using Real.add_one_le_exp (e i))
    _ = _:=(Real.exp_sum _ _).symm
theorem xka (N:ℕ):(∑ i:Fin N,1/(4:ℝ)^(i.val+1)) ≤ 1:=by
  rw [Fin.sum_univ_eq_sum_range (fun j:ℕ => 1/(4:ℝ)^(j+1)) N]
  exact xkb N
theorem xjX (N:ℕ) (B:ℝ) :
    (∏ i:Fin N,(1+Real.exp (4*B)/(4:ℝ)^(i.val+1))) ≤ Real.exp (Real.exp (4*B)):=by
  have hs:(∑ i:Fin N,Real.exp (4*B)/(4:ℝ)^(i.val+1)) ≤ Real.exp (4*B):=by
    calc
      _ = Real.exp (4*B)*(∑ i:Fin N,1/(4:ℝ)^(i.val+1)):=by rw [mul_sum]; simp only [mul_one_div]
      _ ≤ _:=mul_le_of_le_one_right (Real.exp_pos _).le (xka N)
  exact (xjY (fun i:Fin N => Real.exp (4*B)/(4:ℝ)^(i.val+1))
    (fun i => by positivity)).trans (Real.exp_le_exp.mpr hs)
theorem xjW {ι:Type*} [Fintype ι]
    (P:ι → Finset ℕ) (g:ℕ → ℝ) (hg : ∀ i p,p ∈ P i → g p ≤ 1) :
    0 ≤ ∏ i,∏ p ∈ P i,(1-g p):=by
  apply prod_nonneg
  intro i _
  exact prod_nonneg (fun p hp => sub_nonneg.mpr (hg i p hp))
theorem xjB {ι:Type*} [Fintype ι]
    (P:ι → Finset ℕ) (g:ℕ → ℝ) (r:ι → ℕ) {B:ℝ}
    (hg : ∀ i p,p ∈ P i → 0 ≤ g p ∧ g p < 1)
    (hB : ∀ i,(∏ p ∈ P i,(1-g p)⁻¹) ≤ Real.exp B) :
    (∏ i,brunMean (P i) g (r i)) ≤
      (∏ i,∏ p ∈ P i,(1-g p)) * ∏ i,(1+Real.exp (4*B)/(4:ℝ)^(r i)):=by
  rw [← prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i _
    exact xjL (P i) g (r i) (fun p hp => ⟨(hg i p hp).1,(hg i p hp).2.le⟩)
  · intro i _
    exact xjM (P i) g (r i) (hg i) (hB i)
theorem xjA (N:ℕ) (P:Fin N → Finset ℕ) (g:ℕ → ℝ) {B:ℝ}
    (hg : ∀ i p,p ∈ P i → 0 ≤ g p ∧ g p < 1)
    (hB : ∀ i,(∏ p ∈ P i,(1-g p)⁻¹) ≤ Real.exp B) :
    (∏ i,brunMean (P i) g (i.val+1)) ≤
      (∏ i,∏ p ∈ P i,(1-g p))*Real.exp (Real.exp (4*B)):=by
  exact (xjB P g (fun i => i.val+1) hg hB).trans
    (mul_le_mul_of_nonneg_left (xjX N B)
      (xjW P g (fun i p hp => (hg i p hp).2.le)))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xie {P Q:Finset ℕ} {g:ℕ → ℝ} {κ A z a b R:ℝ}
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1)
    (hp : ∀ p ∈ P,0 < (p:ℝ)) (hκ:0 ≤ κ) (hA:0 ≤ A)
    (hd:xcv P g κ A z) (hQP:Q ⊆ P)
    (ha:Real.log 2 ≤ a) (hab:a ≤ b) (hbz:b ≤ Real.log z) (hz:0 < z)
    (hQ : ∀ p ∈ Q,a ≤ Real.log p ∧ Real.log p ≤ b)
    (hR:0 < R) (hba:b ≤ R*a) :
    (∏ p ∈ Q,(1-g p)⁻¹) ≤ Real.exp (κ*Real.log R+A/Real.log 2):=by
  have h2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have ha0:0 < a:=h2.trans_le ha
  have hsub:Q ⊆ P.filter (fun p:ℕ => Real.exp a ≤ (p:ℝ) ∧ (p:ℝ) ≤ Real.exp b):=by
    intro p hq
    refine mem_filter.mpr ⟨hQP hq,?_,?_⟩
    · exact (Real.exp_le_exp.mpr (hQ p hq).1).trans_eq (Real.exp_log (hp p (hQP hq)))
    · exact (Real.exp_log (hp p (hQP hq))).symm.trans_le (Real.exp_le_exp.mpr (hQ p hq).2)
  calc
    _ ≤ ∏ p ∈ P.filter (fun p:ℕ => Real.exp a ≤ (p:ℝ) ∧ (p:ℝ) ≤ Real.exp b),(1-g p)⁻¹:=by
      apply prod_le_prod_of_subset_of_one_le hsub
      · intro p hq
        exact inv_nonneg.mpr (by linarith [(hg p (hQP hq)).2])
      · intro p hq _
        exact (one_le_inv₀ (by linarith [(hg p (mem_filter.mp hq).1).2])).mpr
          (by linarith [(hg p (mem_filter.mp hq).1).1])
    _ ≤ (Real.log (Real.exp b)/Real.log (Real.exp a))^κ *
        Real.exp (A/Real.log (Real.exp a)):=by
      apply hd
      · calc (2:ℝ) = Real.exp (Real.log 2):=(Real.exp_log (by norm_num)).symm
             _ ≤ _:=Real.exp_le_exp.mpr ha
      · exact Real.exp_le_exp.mpr hab
      · exact (Real.exp_le_exp.mpr hbz).trans_eq (Real.exp_log hz)
    _ ≤ R^κ*Real.exp (A/Real.log 2):=by
      simp only [Real.log_exp]
      apply mul_le_mul
      · exact Real.rpow_le_rpow (div_nonneg (ha0.le.trans hab) ha0.le)
          ((div_le_iff₀ ha0).mpr hba) hκ
      · exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hA h2 ha)
      · exact (Real.exp_pos _).le
      · exact Real.rpow_nonneg hR.le κ
    _ = _:=by rw [Real.rpow_def_of_pos hR,← Real.exp_add]; congr 1; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbR (P:Finset ℕ) (L:ℝ) (j:ℕ):Finset ℕ:=
  P.filter (fun p => L/(2:ℝ)^(j+1) < Real.log p ∧ Real.log p ≤ L/(2:ℝ)^j)
theorem xeK (P:Finset ℕ) (L:ℝ) (j:ℕ):xbR P L j ⊆ P:=
  filter_subset _ _
theorem xel {L:ℝ} (hL:0 ≤ L) {i j:ℕ} (hij:i ≤ j) :
    L/(2:ℝ)^j ≤ L/(2:ℝ)^i:=by
  exact div_le_div_of_nonneg_left hL (by positivity)
    (pow_le_pow_right₀ (by norm_num) hij)
theorem xjN (P:Finset ℕ) {L:ℝ} (hL:0 ≤ L) :
    Pairwise (fun i j:ℕ => Disjoint (xbR P L i) (xbR P L j)):=by
  intro i j hij
  apply disjoint_left.mpr
  intro p hpi hpj
  have hi:=(mem_filter.mp hpi).2
  have hj:=(mem_filter.mp hpj).2
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (not_lt_of_ge (hj.2.trans (xel hL hlt))) hi.1
  · exact (not_lt_of_ge (hi.2.trans (xel hL hgt))) hj.1
theorem xfq (P:Finset ℕ) {L:ℝ} (hL:0 ≤ L) (N:ℕ) :
    Pairwise (fun i j:Fin N => Disjoint (xbR P L i.val) (xbR P L j.val)):=by
  intro i j hij
  exact xjN P hL (fun h => hij (Fin.ext h))
theorem xjS (P:Finset ℕ) {L:ℝ} (hL:0 ≤ L) (N:ℕ)
    (hN : ∀ p ∈ P,L/(2:ℝ)^N < Real.log p) :
    xbd (fun j:Fin N => xbR P L j.val) =
      P.filter (fun p:ℕ => Real.log p ≤ L):=by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hp
    obtain ⟨hp,hlo,hhi⟩:=mem_filter.mp hi
    exact mem_filter.mpr ⟨hp,hhi.trans (by simpa using xel hL (Nat.zero_le i.val))⟩
  · intro hp
    obtain ⟨hp,hpL⟩:=mem_filter.mp hp
    have hex : ∃ n:ℕ,L/(2:ℝ)^n < Real.log p:=⟨N,hN p hp⟩
    let n:=Nat.find hex
    have hn:L/(2:ℝ)^n < Real.log p:=Nat.find_spec hex
    have hnN:n ≤ N:=Nat.find_min' hex (hN p hp)
    have hn0:n ≠ 0:=by
      intro he
      simp only [he,pow_zero,div_one] at hn
      exact (not_lt_of_ge hpL) hn
    have hj:n-1 < N:=by omega
    have hjp:Real.log p ≤ L/(2:ℝ)^(n-1):=by
      exact le_of_not_gt (Nat.find_min hex (show n-1 < n by omega))
    apply mem_biUnion.mpr
    refine ⟨⟨n-1,hj⟩,mem_univ _,mem_filter.mpr ⟨hp,?_,hjp⟩⟩
    simpa only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn0)] using hn
theorem xlN (L:ℝ) : ∃ N:ℕ,L/(2:ℝ)^N < Real.log 2:=by
  have hlog:0 < Real.log 2:=Real.log_pos (by norm_num)
  obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt (L/Real.log 2) (by norm_num:(1:ℝ)<2)
  refine ⟨N,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  exact (div_lt_iff₀ hlog).mp hN |>.trans_eq (mul_comm _ _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xfK {p:ℕ} (hp:p.Prime):Real.log 2 ≤ Real.log p:=
  Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
theorem xjO {P:Finset ℕ} {g:ℕ → ℝ} {κ A z L:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0 ≤ A)
    (hd:xcv P g κ A z) (hz:2 ≤ z) (hL:0 ≤ L) (hLz:L ≤ Real.log z)
    (j:ℕ) :
    (∏ p ∈ xbR P L j,(1-g p)⁻¹) ≤ Real.exp (κ*Real.log 2+A/Real.log 2):=by
  let a:=max (Real.log 2) (L/(2:ℝ)^(j+1))
  let b:=max (Real.log 2) (L/(2:ℝ)^j)
  have ha0:0 ≤ a:=(Real.log_pos (by norm_num:(1:ℝ)<2)).le.trans (le_max_left _ _)
  have hb:b ≤ Real.log z:=max_le
    (Real.log_le_log (by norm_num) hz)
    ((xel hL (Nat.zero_le j)).trans (by simpa using hLz))
  have hba:b ≤ 2*a:=by
    apply max_le
    · have:=le_max_left (Real.log 2) (L/(2:ℝ)^(j+1))
      dsimp [a] at ha0 ⊢
      linarith
    · have hh:L/(2:ℝ)^j = 2*(L/(2:ℝ)^(j+1)):=by rw [pow_succ]; field_simp
      rw [hh]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  apply xie hg (fun p hp => by exact_mod_cast (hP p hp).1.pos)
    hκ hA hd (xeK P L j) (le_max_left _ _)
    (max_le_max le_rfl (xel hL (Nat.le_succ j))) hb (by linarith) _ (by norm_num) hba
  intro p hp
  have hh:=mem_filter.mp hp
  exact ⟨max_le (xfK (hP p hh.1).1) hh.2.1.le,hh.2.2.trans (le_max_right _ _)⟩
theorem xjT {P:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0 ≤ A)
    (hd:xcv P g κ A z) (hz:2 ≤ z) :
    (∏ p ∈ P \ P.filter (fun p:ℕ => Real.log p ≤ Real.log z/8),(1-g p)⁻¹) ≤
      Real.exp (κ*Real.log 8+A/Real.log 2):=by
  have hz0:0 < z:=by linarith
  have hlz:0 ≤ Real.log z:=Real.log_nonneg (by linarith)
  apply xie (a:=max (Real.log 2) (Real.log z/8)) (b:=Real.log z) (R:=8)
    hg (fun p hp => by exact_mod_cast (hP p hp).1.pos)
    hκ hA hd sdiff_subset (le_max_left _ _)
    (max_le (Real.log_le_log (by norm_num) hz) (by linarith)) le_rfl hz0 _ (by norm_num) _
  · intro p hp
    have hh:=Finset.mem_sdiff.mp hp
    have hlo:Real.log z/8 ≤ Real.log p:=by
      have hn : ¬ Real.log p ≤ Real.log z/8:=fun h => hh.2 (mem_filter.mpr ⟨hh.1,h⟩)
      linarith
    exact ⟨max_le (xfK (hP p hh.1).1) hlo,
      Real.log_le_log (by exact_mod_cast (hP p hh.1).1.pos) (hP p hh.1).2⟩
  · have hh:=le_max_right (Real.log 2) (Real.log z/8)
    linarith
theorem xpn {P Q:Finset ℕ} {g:ℕ → ℝ} {C:ℝ}
    (hQP:Q ⊆ P) (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1)
    (hC:(∏ p ∈ P \ Q,(1-g p)⁻¹) ≤ C) :
    (∏ p ∈ Q,(1-g p)) ≤ C*(∏ p ∈ P,(1-g p)):=by
  have hpos:0 < ∏ p ∈ P,(1-g p):=prod_pos (fun p hp => by linarith [(hg p hp).2])
  have hne:(∏ p ∈ P \ Q,(1-g p)) ≠ 0:=
    (prod_pos (fun p hp => by linarith [(hg p (Finset.mem_sdiff.mp hp).1).2])).ne'
  have heq:(∏ p ∈ P,(1-g p))*(∏ p ∈ P \ Q,(1-g p)⁻¹) = ∏ p ∈ Q,(1-g p):=by
    rw [prod_inv_distrib,← prod_sdiff hQP]
    field_simp
  calc
    _ = (∏ p ∈ P,(1-g p))*(∏ p ∈ P \ Q,(1-g p)⁻¹):=heq.symm
    _ ≤ (∏ p ∈ P,(1-g p))*C:=mul_le_mul_of_nonneg_left hC hpos.le
    _ = _:=mul_comm _ _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xjP (P:Finset ℕ) {L z:ℝ} (hL:0 ≤ L)
    (hscale:8*L ≤ Real.log z) (hz:0 < z) (hp : ∀ p ∈ P,0 < (p:ℝ)) (N:ℕ)
    (D:Fin N → Finset ℕ)
    (hD:D ∈ xca (fun j:Fin N => xbR P L j.val) (fun j => j.val+1)) :
    (∏ p ∈ xbd D,p:ℕ) ≤ z:=by
  classical
  have hchoice:=(xek _ _ D).mp hD
  have hd:(↑(univ:Finset (Fin N)):Set (Fin N)).PairwiseDisjoint D:=by
    intro i _ j _ hij
    exact (xfq P hL N hij).mono (hchoice i).1 (hchoice j).1
  have hDP (p:ℕ) (hpu:p ∈ xbd D):p ∈ P:=by
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hpu
    exact xeK P L i.val ((hchoice i).1 hi)
  have hpos:0 < (∏ p ∈ xbd D,(p:ℝ)):=prod_pos (fun p hpu => hp p (hDP p hpu))
  have heq:((∏ p ∈ xbd D,p:ℕ):ℝ) = ∏ p ∈ xbd D,(p:ℝ):=by simp only [Nat.cast_prod]
  rw [heq]
  apply (Real.log_le_log_iff hpos hz).mp
  calc
    _ = ∑ i:Fin N,∑ p ∈ D i,Real.log p:=by
      rw [Real.log_prod (fun p hpu => (hp p (hDP p hpu)).ne'),xbd,sum_biUnion hd]
    _ ≤ ∑ i:Fin N,(2*((i.val:ℝ)+1))*(L/(2:ℝ)^i.val):=by
      apply sum_le_sum
      intro i _
      calc
        _ ≤ ∑ _p ∈ D i,L/(2:ℝ)^i.val:=by
          apply sum_le_sum
          intro p hpi
          exact (mem_filter.mp ((hchoice i).1 hpi)).2.2
        _ = (D i).card*(L/(2:ℝ)^i.val):=by simp
        _ ≤ _:=mul_le_mul_of_nonneg_right (by exact_mod_cast (hchoice i).2) (by positivity)
    _ = 2*L*(∑ j ∈ range N,((j:ℝ)+1)/(2:ℝ)^j):=by
      rw [Fin.sum_univ_eq_sum_range (fun i:ℕ => (2*((i:ℝ)+1))*(L/(2:ℝ)^i)) N,mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ 2*L*4:=mul_le_mul_of_nonneg_left (xkd N) (by positivity)
    _ ≤ Real.log z:=by linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xeL (κ A:ℝ):ℝ:=
  Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))+(κ*Real.log 8+A/Real.log 2))
theorem xjR {P:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0 ≤ A)
    (hd:xcv P g κ A z) (hz:2 ≤ z) (N:ℕ)
    (hN : ∀ p ∈ P,(Real.log z/8)/(2:ℝ)^N < Real.log p) :
    (∏ i:Fin N,∏ p ∈ xbR P (Real.log z/8) i.val,(1-g p)) ≤
      Real.exp (κ*Real.log 8+A/Real.log 2)*(∏ p ∈ P,(1-g p)):=by
  have hL:0 ≤ Real.log z/8:=div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  have hdj:(↑(univ:Finset (Fin N)):Set (Fin N)).PairwiseDisjoint
      (fun i:Fin N => xbR P (Real.log z/8) i.val):=by
    intro i _ j _ hij
    exact xfq P hL N hij
  rw [← prod_biUnion hdj]
  change (∏ p ∈ xbd (fun i:Fin N => xbR P (Real.log z/8) i.val),(1-g p)) ≤ _
  rw [xjS P hL N hN]
  exact xpn (filter_subset _ _) hg (xjT hP hg hκ hA hd hz)
theorem xjQ {P:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0 ≤ A)
    (hd:xcv P g κ A z) (hz:2 ≤ z) (N:ℕ)
    (hN : ∀ p ∈ P,(Real.log z/8)/(2:ℝ)^N < Real.log p) :
    (∏ i:Fin N,brunMean (xbR P (Real.log z/8) i.val) g (i.val+1)) ≤
      xeL κ A*(∏ p ∈ P,(1-g p)):=by
  have hlog:0 ≤ Real.log z:=Real.log_nonneg (by linarith)
  have hL:0 ≤ Real.log z/8:=by positivity
  have hLz:Real.log z/8 ≤ Real.log z:=by linarith
  calc
    _ ≤ (∏ i:Fin N,∏ p ∈ xbR P (Real.log z/8) i.val,(1-g p))*
        Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))):=by
      apply xjA
      · intro i p hp
        exact hg p (xeK _ _ _ hp)
      · intro i
        exact xjO hP hg hκ hA hd hz hL hLz i.val
    _ ≤ (Real.exp (κ*Real.log 8+A/Real.log 2)*(∏ p ∈ P,(1-g p)))*
        Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))):=
      mul_le_mul_of_nonneg_right (xjR hP hg hκ hA hd hz N hN) (Real.exp_pos _).le
    _ = _:=by
      conv_rhs => rw [xeL,Real.exp_add]
      ring
theorem xmA:PublishedInputs.xbe:=by
  intro κ A hκ hA
  refine ⟨xeL κ A,Real.exp_pos _,?_⟩
  intro X _ P E w M z g hz hM hw hP hg hd
  have hlog:0 ≤ Real.log z:=Real.log_nonneg (by linarith)
  have hL:0 ≤ Real.log z/8:=by positivity
  obtain ⟨N,hN⟩:=xlN (Real.log z/8)
  have hNP : ∀ p ∈ P,(Real.log z/8)/(2:ℝ)^N < Real.log p:=
    fun p hp => hN.trans_le (xfK (hP p hp).1)
  have hpop:=xjG P (fun i:Fin N => xbR P (Real.log z/8) i.val)
    (fun i => i.val+1) (xfq P hL N)
    (fun i => xeK _ _ _) E w hw M z g
    (fun D hD => xjP P hL (by linarith) (by linarith)
      (fun p hp => by exact_mod_cast (hP p hp).1.pos) N D hD)
  apply hpop.trans
  apply add_le_add _ le_rfl
  calc
    _ ≤ M*(xeL κ A*(∏ p ∈ P,(1-g p))):=
      mul_le_mul_of_nonneg_left (xjQ hP hg hκ.le hA hd hz N hNP) hM
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xog (N:ℕ) :
    (Icc 2 N).filter Nat.Prime = (Ioc 0 N).filter Nat.Prime:=by
  ext p
  simp only [mem_filter,mem_Icc,mem_Ioc]
  constructor
  · rintro ⟨⟨hp,hN⟩,hprime⟩
    exact ⟨⟨by omega,hN⟩,hprime⟩
  · rintro ⟨⟨_,hN⟩,hprime⟩
    exact ⟨⟨hprime.two_le,hN⟩,hprime⟩
theorem xob:PublishedInputs.xaG:=by
  refine ⟨Erdos970.Mertens.M,Real.log 4+6+Erdos970.Mertens.E₁,?_,?_⟩
  · have hE:=Erdos970.Mertens.E₁.nonneg
    positivity
  · intro x hx
    rw [xog]
    exact Erdos970.Mertens.E₂p.abs_le hx
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xhs {ι:Type*} [Fintype ι] [DecidableEq ι]
    (K:ι → ι → ℝ) (s t:ι → Bool) :
    |xbn K (fun i => cutSign (s i)) (fun i => cutSign (t i))| ≤ xdb K:=
  le_sup' (fun st:(ι → Bool) × (ι → Bool) =>
    |xbn K (fun i => cutSign (st.1 i)) (fun i => cutSign (st.2 i))|) (mem_univ (s,t))
theorem xng {ι:Type*} [Fintype ι] [DecidableEq ι]
    (K L:ι → ι → ℝ) :
    xaV (fun i k => K i k+L i k) ≤ xaV K+xaV L:=by
  unfold xaV
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply xfE
  intro s t
  have he:xbn (fun i k => K i k+L i k) (fun i => cutSign (s i)) (fun i => cutSign (t i)) =
      xbn K (fun i => cutSign (s i)) (fun i => cutSign (t i))+
        xbn L (fun i => cutSign (s i)) (fun i => cutSign (t i)):=by
    simp [xbn,add_mul,sum_add_distrib]
  rw [he]
  exact (abs_add_le _ _).trans
    (add_le_add (xhs K s t) (xhs L s t))
theorem xnh {ι:Type*} [Fintype ι] [DecidableEq ι]
    (K A L:ι → ι → ℝ) :
    xaV (fun i k => K i k-L i k) ≤
      xaV (fun i k => K i k-A i k)+xaV (fun i k => A i k-L i k):=by
  convert! xng (fun i k => K i k-A i k) (fun i k => A i k-L i k) using 1
  congr 1
  funext i k
  ring
theorem xni {ι:Type*} [Fintype ι] [DecidableEq ι] :
    xaV (fun _ _:ι => (0:ℝ)) = 0:=by
  simp [xaV,xdb,xbn]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xhQ {q:ℕ} [NeZero q]
    (f:ZMod q → ℝ) {C:ℝ} (hC:0 ≤ C) (hf : ∀ a,|f a| ≤ C) (N:ℕ) :
    |(∑ n ∈ range N,f n) - (N:ℝ)*((∑ a,f a)/(q:ℝ))| ≤ (q:ℝ)*C:=by
  by_cases hN:N = 0
  · simp only [hN,range_zero,sum_empty,Nat.cast_zero,zero_mul,sub_self,abs_zero]
    positivity
  have hNr:(0:ℝ) < N:=by exact_mod_cast Nat.pos_of_ne_zero hN
  let fc:ZMod q → ℂ:=fun a => f a
  have hfc : ‖fc‖ ≤ C:=(pi_norm_le_iff_of_nonneg hC).mpr (fun a => by
    simpa only [fc,Complex.norm_real,Real.norm_eq_abs] using hf a)
  have herr:=xhE fc (Nat.pos_of_ne_zero hN)
  have heq:xdF fc N-xdG fc =
      (((∑ n ∈ range N,f n)/(N:ℝ)-(∑ a,f a)/(q:ℝ):ℝ):ℂ):=by
    simp [xdF,xdG,fc]
  rw [heq,Complex.norm_real,Real.norm_eq_abs] at herr
  have hh:=mul_le_mul_of_nonneg_right herr hNr.le
  have halg : |(∑ n ∈ range N,f n)-(N:ℝ)*((∑ a,f a)/(q:ℝ))| =
      |(∑ n ∈ range N,f n)/(N:ℝ)-(∑ a,f a)/(q:ℝ)| * (N:ℝ):=by
    calc
      _ = |((∑ n ∈ range N,f n)/(N:ℝ)-(∑ a,f a)/(q:ℝ))*(N:ℝ)|:=by
        congr 1
        field_simp
      _ = _:=by rw [abs_mul,abs_of_pos hNr]
  rw [halg]
  calc
    _ ≤ ((q:ℝ)*‖fc‖/(N:ℝ))*(N:ℝ):=hh
    _ = (q:ℝ)*‖fc‖:=div_mul_cancel₀ _ hNr.ne'
    _ ≤ (q:ℝ)*C:=mul_le_mul_of_nonneg_left hfc (Nat.cast_nonneg q)
theorem xoB {q:ℕ} [NeZero q]
    (f:ZMod q → ℝ) {C:ℝ} (hC:0 ≤ C) (hf : ∀ a,|f a| ≤ C)
    {a b:ℕ} (hab:a ≤ b) :
    |(∑ n ∈ Ico a b,f n) - ((b-a:ℕ):ℝ)*((∑ x,f x)/(q:ℝ))| ≤ 2*q*C:=by
  have ha:=xhQ f hC hf a
  have hb:=xhQ f hC hf b
  rw [sum_Ico_eq_sub _ hab,Nat.cast_sub hab]
  calc
    _ = |((∑ n ∈ range b,f n)-(b:ℝ)*((∑ x,f x)/(q:ℝ)))-
        ((∑ n ∈ range a,f n)-(a:ℝ)*((∑ x,f x)/(q:ℝ)))|:=by congr 1; ring
    _ ≤ |(∑ n ∈ range b,f n)-(b:ℝ)*((∑ x,f x)/(q:ℝ))|+
        |(∑ n ∈ range a,f n)-(a:ℝ)*((∑ x,f x)/(q:ℝ))|:=abs_sub _ _
    _ ≤ (q:ℝ)*C+(q:ℝ)*C:=add_le_add hb ha
    _ = _:=by ring
theorem xmu (S:Finset ℕ)
    (hc : ∀ a ∈ S,∀ b ∈ S,∀ n,a ≤ n → n ≤ b → n ∈ S) :
    ∃ a b,a ≤ b ∧ S = Ico a b:=by
  by_cases hs:S.Nonempty
  · refine ⟨S.min' hs,S.max' hs+1,?_,?_⟩
    · exact (min'_le S _ (max'_mem S hs)).trans (Nat.le_succ _)
    · ext n
      constructor
      · intro hn
        exact mem_Ico.mpr ⟨min'_le S n hn,Nat.lt_succ_of_le (le_max' S n hn)⟩
      · intro hn
        obtain ⟨hlo,hhi⟩:=mem_Ico.mp hn
        exact hc _ (min'_mem S hs) _ (max'_mem S hs) n hlo (Nat.le_of_lt_succ hhi)
  · exact ⟨0,0,le_rfl,by simp [not_nonempty_iff_eq_empty.mp hs]⟩
theorem xnO {q:ℕ} [NeZero q]
    {α:Type*} [Fintype α] (F:α → ZMod q → ℝ)
    {C E:ℝ} (hC:0 ≤ C) (hF : ∀ a r,|F a r| ≤ C)
    (hmean : ∀ a,(∑ r,F a r)/(q:ℝ) ≤ E)
    (profile:ℕ → α)
    (hconv : ∀ u v w,u ≤ v → v ≤ w → profile u = profile w → profile v = profile u)
    (N:ℕ) :
    (∑ n ∈ range N,F (profile n) n) ≤
      (N:ℝ)*E+(Fintype.card α:ℝ)*(2*q*C):=by
  let S:α → Finset ℕ:=fun a => (range N).filter (fun n => profile n = a)
  have hlocal (a:α):(∑ n ∈ S a,F a n) ≤ (S a).card*E+2*q*C:=by
    obtain ⟨lo,hi,hle,hI⟩:=xmu (S a) (by
      intro u hu w hw v huv hvw
      obtain ⟨huN,hua⟩:=mem_filter.mp hu
      obtain ⟨hwN,hwa⟩:=mem_filter.mp hw
      exact mem_filter.mpr ⟨mem_range.mpr (hvw.trans_lt (mem_range.mp hwN)),
        (hconv u v w huv hvw (hua.trans hwa.symm)).trans hua⟩)
    rw [hI,Nat.card_Ico]
    have herr:=(le_abs_self _).trans (xoB (F a) hC (hF a) hle)
    have hm:=mul_le_mul_of_nonneg_left (hmean a) (Nat.cast_nonneg (hi-lo))
    linarith
  have hsum:(∑ a,∑ n ∈ S a,F a n) = ∑ n ∈ range N,F (profile n) n:=by
    dsimp only [S]
    convert! sum_fiberwise_of_maps_to (g:=profile) (s:=range N) (t:=univ)
      (fun _ _ => mem_univ _) (fun n => F (profile n) n) using 1
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro n hn
    rw [(mem_filter.mp hn).2]
  have hcard:(∑ a,(S a).card) = N:=by
    exact (card_eq_sum_card_fiberwise (s:=range N) (t:=univ) (f:=profile)
      (fun _ _ => mem_univ _)).symm.trans (card_range N)
  rw [← hsum]
  calc
    _ ≤ ∑ a,((S a).card*E+2*q*C):=sum_le_sum (fun a _ => hlocal a)
    _ = (N:ℝ)*E+(Fintype.card α:ℝ)*(2*q*C):=by
      rw [sum_add_distrib,← sum_mul,← Nat.cast_sum,hcard]
      simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xko {M:ℕ} (I:Finset (xac M))
    (hI : ∀ e ∈ I,e.1.1 < e.1.2) (w:xac M → ℝ)
    (i k:Fin M) (hik:i < k) :
    xaB (fun e:I => e.val.1.1) (fun e:I => e.val.1.2)
      (fun e => w e.val) i k = ∑ e ∈ I,if e.1 = (i,k) then w e else 0:=by
  unfold xaB
  change (∑ e:I,(fun e:xac M =>
    ((if i = e.1.1 then if k = e.1.2 then w e else 0 else 0)+
      (if i = e.1.2 then if k = e.1.1 then w e else 0 else 0))) e.val) = _
  trans ∑ e ∈ I,((if i = e.1.1 then if k = e.1.2 then w e else 0 else 0)+
    (if i = e.1.2 then if k = e.1.1 then w e else 0 else 0))
  · exact sum_coe_sort I (fun e:xac M =>
      ((if i = e.1.1 then if k = e.1.2 then w e else 0 else 0)+
        (if i = e.1.2 then if k = e.1.1 then w e else 0 else 0)))
  · apply sum_congr rfl
    intro e he
    have hord:=hI e he
    have hback : ¬ (i = e.1.2 ∧ k = e.1.1):=by
      rintro ⟨hi,hk⟩
      rw [← hi,← hk] at hord
      exact (not_lt_of_ge hik.le) hord
    have hpair:e.1 = (i,k) ↔ i = e.1.1 ∧ k = e.1.2:=by
      simp only [Prod.ext_iff]
      exact and_congr eq_comm eq_comm
    by_cases hi:i = e.1.1 <;> by_cases hk:k = e.1.2 <;>
      by_cases hi' : i = e.1.2 <;> by_cases hk' : k = e.1.1 <;>
      simp_all only [ite_true,ite_false,add_zero,not_true_eq_false,and_self,
        and_false,false_and,not_false_eq_true]
theorem xfX {B L T H M u:ℕ} {τ C:ℝ}
    (χ:xac M → ℝ) (i k:Fin M) (hik:i < k) :
    xbo B L T H M τ C χ u i k =
      ∑ e ∈ xai B L T H M τ C
        (fun l => xag B (u+(l.val+1))),
        if e.1 = (i,k) then xaK B L τ C
          (fun l => xag B (u+(l.val+1))) χ e
          (xag B (xbM u e)) else 0:=by
  rw [xdw]
  exact xko
    (xai B L T H M τ C (fun l => xag B (u+(l.val+1))))
    (fun e he => (xaW.mp he).2.1)
    (fun e => xaK B L τ C (fun l => xag B (u+(l.val+1)))
      χ e (xag B (xbM u e))) i k hik
theorem xow {B L T H M N u:ℕ} {τ C:ℝ}
    (hB:0 < B) (hT:0 < T) (hTP:T ≤ xab B)
    {i k:Fin M} (hik:i < k) (hH:H < k.val-i.val)
    (hsq : ¬ xbQ B M u) :
    xcf B L τ C T N ((k.val-i.val:ℕ):ℤ)
      (u+(i.val+1))/(B:ℝ) =
      xbo B L T H M τ C (xbg B T N u) u i k:=by
  rw [xov hB hT hTP hik hH hsq,
    xfX _ i k hik]
  apply sum_congr rfl
  intro e he
  by_cases hp:e.1 = (i,k)
  · have hi:e.1.1 = i:=congrArg Prod.fst hp
    simp only [hp,true_and,ite_true]
    have hedge:=xkj hTP he (N:=N)
    rw [hi] at hedge
    simp only [hedge]
    by_cases hc:xae e*(u+(e.1.1.val+1)) < xah e*(N+1)
    · have hci:xae e*(u+(i.val+1)) < xah e*(N+1):=by
        simpa only [hi] using hc
      simp only [hci,ite_true]
      unfold xeD xaK xbg
      simp only [hc,ite_true]
      rfl
    · have hci : ¬ xae e*(u+(i.val+1)) < xah e*(N+1):=by
        simpa only [hi] using hc
      simp only [hci,ite_false]
      unfold xaK xbg
      simp only [hc,ite_false,mul_zero]
  · simp only [hp,false_and,ite_false]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xcE (B M:ℕ):Finset (xac M):=
  univ ×ˢ ((xaa B).powerset ×ˢ (xaa B).powerset)
theorem xjq {B L T H M:ℕ} {τ C:ℝ}
    {S:Fin M → Finset ℕ} (hS : ∀ i,S i ⊆ xaa B) :
    xai B L T H M τ C S ⊆ xcE B M:=by
  intro e he
  have hs:=(xaW.mp he).1
  exact mem_product.mpr ⟨mem_univ _,mem_product.mpr
    ⟨mem_powerset.mpr ((xbb.mp hs.1).1.trans (hS _)),
      mem_powerset.mpr ((xbb.mp hs.2).1.trans (hS _))⟩⟩
noncomputable def xcO (B M N u:ℕ):xcE B M → Bool:=
  fun e => decide (xae e.val*(u+(e.val.1.1.val+1)) < xah e.val*(N+1))
noncomputable def xdp (B T M:ℕ) (s:xcE B M → Bool)
    (e:xac M):ℝ:=
  if he:e ∈ xcE B M then
    if s ⟨e,he⟩ then xdf (xbL B) (xbA T) e else 0
  else 0
theorem xhP (B T M:ℕ) (s:xcE B M → Bool)
    (e:xac M) :
    0 ≤ xdp B T M s e ∧ xdp B T M s e ≤ 1:=by
  unfold xdp
  split_ifs
  · unfold xdf xbL xbA
    have h1:=xbX (Real.log (xae e)/(B:ℝ))
    have h2:=xbX ((xan e:ℝ)/(T*xae e))
    have h3:=xbX ((xah e:ℝ)/(T*xae e))
    exact ⟨mul_nonneg (mul_nonneg h1.1 h2.1) h3.1,
      (mul_le_mul (mul_le_mul h1.2 h2.2 h2.1 (by norm_num)) h3.2 h3.1
        (by norm_num)).trans_eq (by norm_num)⟩
  all_goals exact ⟨le_rfl,by norm_num⟩
theorem xlU (B M N:ℕ) (u v w:ℕ) (huv:u ≤ v) (hvw:v ≤ w)
    (he:xcO B M N u = xcO B M N w) :
    xcO B M N v = xcO B M N u:=by
  funext e
  have he':=congrFun he e
  dsimp only [xcO] at he' ⊢
  have hlo:xae e.val*(u+(e.val.1.1.val+1)) ≤
      xae e.val*(v+(e.val.1.1.val+1)):=Nat.mul_le_mul_left _ (Nat.add_le_add_right huv _)
  have hhi:xae e.val*(v+(e.val.1.1.val+1)) ≤
      xae e.val*(w+(e.val.1.1.val+1)):=Nat.mul_le_mul_left _ (Nat.add_le_add_right hvw _)
  by_cases hu:xae e.val*(u+(e.val.1.1.val+1)) < xah e.val*(N+1)
  · have hw:xae e.val*(w+(e.val.1.1.val+1)) < xah e.val*(N+1):=by
      have hh:decide (xae e.val*(w+(e.val.1.1.val+1)) < xah e.val*(N+1)) = true:=by
        simpa only [hu,decide_true] using he'.symm
      exact of_decide_eq_true hh
    simp only [hu,hhi.trans_lt hw,decide_true]
  · have hv : ¬ xae e.val*(v+(e.val.1.1.val+1)) < xah e.val*(N+1):=
      fun h => hu (hlo.trans_lt h)
    simp only [hu,hv,decide_false]
theorem xoq {B T M N u:ℕ} {e:xac M}
    (he:e ∈ xcE B M) :
    xdp B T M (xcO B M N u) e = xbg B T N u e:=by
  simp [xdp,he,xcO,xbg]
theorem xiq {B L T H M u:ℕ} {τ C:ℝ}
    {χ ψ:xac M → ℝ}
    (hχ : ∀ e ∈ xai B L T H M τ C
      (fun i => xag B (u+(i.val+1))),χ e = ψ e) :
    xaI B L T H M τ C χ u = xaI B L T H M τ C ψ u:=by
  have hroot (e:xai B L T H M τ C
      (fun i => xag B (u+(i.val+1)))) (R:Finset ℕ) :
      xaK B L τ C (fun i => xag B (u+(i.val+1))) χ e.val R =
      xaK B L τ C (fun i => xag B (u+(i.val+1))) ψ e.val R:=by
    unfold xaK
    rw [hχ e.val e.property]
  have hactual:xbo B L T H M τ C χ u =
      xbo B L T H M τ C ψ u:=by
    rw [xdw,xdw]
    funext i k
    unfold xaB
    apply sum_congr rfl
    intro e _
    dsimp only
    rw [hroot]
  have hlatent:xbh B L T H M τ C
      (fun i => xag B (u+(i.val+1))) χ =
      xbh B L T H M τ C (fun i => xag B (u+(i.val+1))) ψ:=by
    funext i k
    unfold xbh xaB
    apply sum_congr rfl
    intro e _
    have hw:xaS B L τ C (fun i => xag B (u+(i.val+1))) χ e.val =
        xaS B L τ C (fun i => xag B (u+(i.val+1))) ψ e.val:=by
      unfold xaS xad
      apply sum_congr rfl
      intro R _
      dsimp only
      rw [hroot]
    dsimp only
    rw [hw]
  unfold xaI
  rw [hactual,hlatent]
theorem xis (B L T H M N u:ℕ) (τ C:ℝ) :
    xaI B L T H M τ C
      (xdp B T M (xcO B M N u)) u =
    xaI B L T H M τ C (xbg B T N u) u:=by
  apply xiq
  intro e he
  exact xoq (xjq (fun _ => filter_subset _ _) he)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
def xbG (i:xaN):xaN:=
  (i.1,i.2.2,i.2.1)
theorem xfB:Function.Involutive xbG:=fun _ => rfl
theorem xgS {a b c:ℕ} {j:ℤ}
    (he:(a:ℤ)-b = j*c) (ha:a.Coprime j.natAbs):b.Coprime j.natAbs:=by
  apply Nat.coprime_of_dvd'
  intro p _ hpb hpj
  have hpj' : (p:ℤ) ∣ j:=Int.natCast_dvd.mpr hpj
  have hpb' : (p:ℤ) ∣ (b:ℤ):=by exact_mod_cast hpb
  have hd:=dvd_add hpb' (dvd_mul_of_dvd_left hpj' (c:ℤ))
  have hpa' : (p:ℤ) ∣ (a:ℤ):=by
    have hae:(a:ℤ) = b+j*c:=by linarith
    rwa [← hae] at hd
  have hpa:p ∣ a:=by exact_mod_cast hpa'
  exact Nat.dvd_one.mpr (Nat.eq_one_of_dvd_coprimes ha hpa hpj)
theorem xdR {B T:ℕ} {i:xaN}
    (hi:i ∈ xbF B T) :
    xap (xbG i) = -xap i:=by
  classical
  have hs:=xcZ hi
  have hc:(∏ p ∈ i.1,p:ℕ) ≠ 0:=prod_ne_zero_iff.mpr
    (fun p hp => (xao B p (hs.1 hp)).ne_zero)
  have he:=(mem_filter.mp hi).2.2.2.2.1
  change ((∏ p ∈ i.2.1,p:ℕ):ℤ)-(∏ p ∈ i.2.2,p:ℕ) =
    xap i*(∏ p ∈ i.1,p:ℕ) at he
  have hflip:((∏ p ∈ i.2.2,p:ℕ):ℤ)-(∏ p ∈ i.2.1,p:ℕ) =
      (-xap i)*(∏ p ∈ i.1,p:ℕ):=by linarith
  change (((∏ p ∈ i.2.2,p:ℕ):ℤ)-(∏ p ∈ i.2.1,p:ℕ)) /
      (∏ p ∈ i.1,p:ℕ) = -xap i
  rw [hflip,Int.mul_ediv_cancel _ (by exact_mod_cast hc)]
theorem xfC {B T:ℕ} {i:xaN}
    (hi:i ∈ xbF B T):xbG i ∈ xbF B T:=by
  classical
  have hs:=xcZ hi
  have hg:=(mem_filter.mp hi).2
  have hlag:=xdR hi
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨mem_powerset.mpr hs.1,
    mem_product.mpr ⟨mem_powerset.mpr hs.2.2,mem_powerset.mpr hs.2.1⟩⟩,?_⟩
  change i.2.2 ≠ i.2.1 ∧ xap (xbG i) ≠ 0 ∧
    (xap (xbG i)).natAbs < T ∧
    ((∏ p ∈ i.2.2,p:ℕ):ℤ)-(∏ p ∈ i.2.1,p:ℕ) =
      xap (xbG i)*(∏ p ∈ i.1,p:ℕ) ∧
    (∏ p ∈ i.2.2,p).Coprime (xap (xbG i)).natAbs
  rw [hlag,Int.natAbs_neg,neg_ne_zero]
  refine ⟨Ne.symm hg.1,hg.2.1,hg.2.2.1,?_,?_⟩
  · have he:=hg.2.2.2.1
    change ((∏ p ∈ i.2.1,p:ℕ):ℤ)-(∏ p ∈ i.2.2,p:ℕ) =
      xap i*(∏ p ∈ i.1,p:ℕ) at he
    linarith
  · exact xgS hg.2.2.2.1 hg.2.2.2.2
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xlx {a b c N n:ℕ} {j:ℤ}
    (ha:0 < a) (hb:0 < b) (hc:0 < c)
    (he:(a:ℤ)-b = j*c) (hcop:a.Coprime j.natAbs)
    (hn:n ∈ xcm a b c N j) :
    ((n:ℤ)+j).toNat ∈ xcm b a c N (-j) ∧
      xaF b a c ((n:ℤ)+j).toNat = xaF a b c n:=by
  obtain ⟨hm,hback⟩:=xft ha hc he hcop hn
  have he' : (b:ℤ)-a = (-j)*c:=by linarith
  have hm' : xaF a b c n ∈ xeR b a c N:=by
    simpa only [xeR,mem_filter,mem_range,and_assoc,and_left_comm,and_comm] using hm
  have hends:=xfG hc (mem_filter.mp hm).2.2.2.1
    (mem_filter.mp hm).2.2.2.2 he
  rw [hback] at hends
  have hends' : ((n:ℤ)+j).toNat = a*((b*xaF a b c n+1)/c):=by
    rw [hends,Int.toNat_natCast]
  rw [hends']
  exact xlv hb ha hc he' hm'
theorem xfA {B T N n:ℕ} {g:xaN}
    (hg:g ∈ xbF B T) (hn:n ∈ xbi N g) :
    ((n:ℤ)+xap g).toNat ∈ xbi N (xbG g) ∧
      xaF (∏ p ∈ g.2.2,p) (∏ p ∈ g.2.1,p) (∏ p ∈ g.1,p)
        ((n:ℤ)+xap g).toNat =
      xaF (∏ p ∈ g.2.1,p) (∏ p ∈ g.2.2,p) (∏ p ∈ g.1,p) n:=by
  have hs:=xcZ hg
  have ha:0 < ∏ p ∈ g.2.1,p:=prod_pos (fun p hp => (xao B p (hs.2.1 hp)).pos)
  have hb:0 < ∏ p ∈ g.2.2,p:=prod_pos (fun p hp => (xao B p (hs.2.2 hp)).pos)
  have hc:0 < ∏ p ∈ g.1,p:=prod_pos (fun p hp => (xao B p (hs.1 hp)).pos)
  have hadm:=(mem_filter.mp hg).2
  have h:=xlx ha hb hc hadm.2.2.2.1 hadm.2.2.2.2 hn
  change ((n:ℤ)+xap g).toNat ∈ xcm
    (∏ p ∈ g.2.2,p) (∏ p ∈ g.2.1,p) (∏ p ∈ g.1,p) N (xap (xbG g)) ∧ _
  rw [xdR hg]
  exact h
theorem xmH {B L T N n:ℕ} {τ C:ℝ} {g:xaN}
    (hg:g ∈ xbF B T) (hn:n ∈ xbi N g) :
    xbj B L τ C T (xbG g) ((n:ℤ)+xap g).toNat =
      xbj B L τ C T g n:=by
  have hs:=xcZ hg
  have ha:0 < ∏ p ∈ g.2.1,p:=prod_pos (fun p hp => (xao B p (hs.2.1 hp)).pos)
  have hb:0 < ∏ p ∈ g.2.2,p:=prod_pos (fun p hp => (xao B p (hs.2.2 hp)).pos)
  have hc:0 < ∏ p ∈ g.1,p:=prod_pos (fun p hp => (xao B p (hs.1 hp)).pos)
  have hadm:=(mem_filter.mp hg).2
  have hswap:=xfA hg hn
  have he' : ((∏ p ∈ g.2.2,p:ℕ):ℤ)-(∏ p ∈ g.2.1,p) =
      (-xap g)*(∏ p ∈ g.1,p):=by
    have he:=hadm.2.2.2.1
    change ((∏ p ∈ g.2.1,p:ℕ):ℤ)-(∏ p ∈ g.2.2,p) =
      xap g*(∏ p ∈ g.1,p) at he
    linarith
  have hcop:=xgS hadm.2.2.2.1 hadm.2.2.2.2
  have hw:=xhg (B:=B) (L:=L) τ C (xbL B) (xbA T)
    ha hb hc hadm.2.2.2.1 hadm.2.2.2.2 hn
  have hw':=xhg (B:=B) (L:=L) τ C (xbL B) (xbA T)
    hb ha hc he' (by simpa only [Int.natAbs_neg,xap] using hcop)
    (show ((n:ℤ)+xap g).toNat ∈ xcm _ _ _ _ (-xap g) from by
      have hh:=hswap.1
      change _ ∈ xcm _ _ _ _ (xap (xbG g)) at hh
      rwa [xdR hg] at hh)
  unfold xbj
  rw [xdR hg]
  change xcx B L τ C _ _ _ _ _ (-xap g) _ = _
  dsimp only [xbG]
  dsimp only [xap] at *
  rw [← hw',← hw,hswap.2]
  unfold xfz
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xmI {L:ℕ} (hL:1 ≤ L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T n:ℕ) (g:xaN),
      xbj B L τ C T g n/(B:ℝ) ≤ 1:=by
  filter_upwards [xih hL hτ hτsmall,eventually_ge_atTop 1] with B hB hB1
  intro C T n g
  let a:=∏ p ∈ g.2.1,p
  let b:=∏ p ∈ g.2.2,p
  let c:=∏ p ∈ g.1,p
  let j:=xap g
  let W:=fun d m => xat B L τ C d*xbY B L τ C m
  have hW d m:0 ≤ W d m:=mul_nonneg (xcR _ _ _ _ _)
    (xcF _ _ _ _ _)
  have hc:xbL B c*W c (xaF a b c n) ≤
      W c (xaF a b c n):=
    mul_le_of_le_one_left (hW _ _) (xbX _).2
  have ha:W a (n/b)*xbA T a c ≤ W a (n/b):=
    mul_le_of_le_one_right (hW _ _) (xbX _).2
  have hb:W b (((n:ℤ)+j).toNat/a)*xbA T b c ≤ W b (((n:ℤ)+j).toNat/a):=
    mul_le_of_le_one_right (hW _ _) (xbX _).2
  have hp:xbj B L τ C T g n ≤
      W c (xaF a b c n)*W a (n/b)*W b (((n:ℤ)+j).toNat/a):=by
    change (xbL B c*xat B L τ C c*
      xbY B L τ C (xaF a b c n))*
      (W a (n/b)*xbA T a c)*
      (W b (((n:ℤ)+j).toNat/a)*xbA T b c) ≤ _
    rw [mul_assoc (xbL B c)]
    exact mul_le_mul (mul_le_mul hc ha (mul_nonneg (hW _ _) (xbX _).1)
      (hW _ _)) hb (mul_nonneg (hW _ _) (xbX _).1)
        (mul_nonneg (hW _ _) (hW _ _))
  calc
    _ ≤ (W c (xaF a b c n)*W a (n/b)*W b (((n:ℤ)+j).toNat/a))/(B:ℝ):=
      div_le_div_of_nonneg_right hp (Nat.cast_nonneg B)
    _ ≤ (B:ℝ)^(-(7/100:ℝ)):=hB C c a b _ _ _
    _ ≤ 1:=Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hB1) (by norm_num)
theorem xhn {B T M N u:ℕ} {i k:Fin M}
    (hik:i < k) {g:xaN} (hg:g ∈ xbF B T)
    (hlag:xap g = ((k.val-i.val:ℕ):ℤ))
    (hn:u+(i.val+1) ∈ xbi N g) :
    g.2.2 ⊆ xag B (u+(i.val+1)) ∧
      g.2.1 ⊆ xag B (u+(k.val+1)):=by
  have hs:=xcZ hg
  have hbdiv:(∏ p ∈ g.2.2,p) ∣ u+(i.val+1):=(mem_filter.mp hn).2.1
  have hadiv:(∏ p ∈ g.2.1,p) ∣ u+(k.val+1):=by
    have h:=(mem_filter.mp hn).2.2.1
    have he:(((u+(i.val+1):ℕ):ℤ)+xap g) = (u+(k.val+1):ℕ):=by
      rw [hlag,Int.ofNat_sub hik.le]
      push_cast
      ring
    rw [he] at h
    exact_mod_cast h
  exact ⟨(xcq hs.2.2).mp hbdiv,
    (xcq hs.2.1).mp hadiv⟩
theorem xmJ {B L T M N u:ℕ} {τ C:ℝ}
    (hcount : ∀ S R:Finset ℕ,xaH B L τ C S → xaH B L τ C R →
      2^(S ∪ R).card ≤ B)
    {i k:Fin M} (hik:i < k) {g:xaN}
    (hg:g ∈ xbF B T)
    (hlag:xap g = ((k.val-i.val:ℕ):ℤ))
    (hn:u+(i.val+1) ∈ xbi N g)
    (hw:xbj B L τ C T g (u+(i.val+1)) ≠ 0) :
    2^(xag B (u+(i.val+1))).card ≤ B ∧
      2^(xag B (u+(k.val+1))).card ≤ B:=by
  have hs:=xcZ hg
  have hr:=xhl hg hw
  have hbdiv:(∏ p ∈ g.2.2,p) ∣ u+(i.val+1):=(mem_filter.mp hn).2.1
  have hshift:(((u+(i.val+1):ℕ):ℤ)+xap g).toNat = u+(k.val+1):=by
    rw [hlag,Int.ofNat_sub hik.le]
    omega
  have hsub:=xhn hik hg hlag hn
  have hadiv:=(xcq hs.2.1).mpr hsub.2
  have hlo:=hcount g.2.2 _ hr.2.2.1 hr.2.2.2.1
  have hhi:=hcount g.2.1 _ hr.2.1 hr.2.2.2.2
  rw [xgN hs.2.2 hbdiv] at hlo
  rw [hshift,xgN hs.2.1 hadiv] at hhi
  exact ⟨hlo,hhi⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
noncomputable def xdI (B L T N:ℕ) (τ C:ℝ) (j:ℤ) (n:ℕ) :
    Finset xaN:=
  (xbF B T).filter (fun g => xap g = j ∧
    n ∈ xbi N g ∧ xbj B L τ C T g n ≠ 0)
theorem xot (B L T N:ℕ) (τ C:ℝ) (j:ℤ) (n:ℕ) :
    xcf B L τ C T N j n/(B:ℝ) =
      ∑ g ∈ xdI B L T N τ C j n,xbj B L τ C T g n/(B:ℝ):=by
  unfold xcf xdI
  rw [sum_div,sum_filter]
  apply sum_congr rfl
  intro g _
  by_cases hc:xap g = j ∧ n ∈ xbi N g
  · by_cases hw:xbj B L τ C T g n = 0
    · simp [hc,hw]
    · simp [hc.1,hc.2,hw]
  · have hn : ¬ (xap g = j ∧ n ∈ xbi N g ∧
        xbj B L τ C T g n ≠ 0):=fun h => hc ⟨h.1,h.2.1⟩
    simp [hc,hn]
theorem xip {B L T M N u:ℕ} {τ C:ℝ}
    (hB:0 < B) (hT:0 < T)
    (hcount : ∀ S R:Finset ℕ,xaH B L τ C S → xaH B L τ C R →
      2^(S ∪ R).card ≤ B)
    {i k:Fin M} (hik:i < k) :
    (xdI B L T N τ C ((k.val-i.val:ℕ):ℤ) (u+(i.val+1))).card ≤ B^2:=by
  let G:=xdI B L T N τ C ((k.val-i.val:ℕ):ℤ) (u+(i.val+1))
  have hg (g:xaN) (h:g ∈ G) :
      g ∈ xbF B T ∧ xap g = ((k.val-i.val:ℕ):ℤ) ∧
      u+(i.val+1) ∈ xbi N g ∧ xbj B L τ C T g (u+(i.val+1)) ≠ 0:=
    mem_filter.mp h
  change G.card ≤ B^2
  by_cases hne:G.Nonempty
  · obtain ⟨g0,hg0⟩:=hne
    obtain ⟨h0,hj0,hn0,hw0⟩:=hg g0 hg0
    have hcounts:=xmJ hcount hik h0 hj0 hn0 hw0
    let S:=(xag B (u+(i.val+1))).powerset ×ˢ
      (xag B (u+(k.val+1))).powerset
    have hmap : ∀ g ∈ G,(g.2.2,g.2.1) ∈ S:=by
      intro g h
      obtain ⟨hgg,hj,hn,_⟩:=hg g h
      have hs:=xhn hik hgg hj hn
      exact mem_product.mpr ⟨mem_powerset.mpr hs.1,mem_powerset.mpr hs.2⟩
    have hinj:(G:Set xaN).InjOn (fun g => (g.2.2,g.2.1)):=by
      intro g h g' h' heq
      obtain ⟨hgg,hj,_,hw⟩:=hg g h
      obtain ⟨hgg',hj',_,hw'⟩:=hg g' h'
      have hr:=xev hik (xdS hB hT τ C hgg hj hw)
      have hr':=xev hik (xdS hB hT τ C hgg' hj' hw')
      have he:xcB i k g = xcB i k g':=Prod.ext rfl heq
      exact hr.symm.trans ((congrArg (xbC B) he).trans hr')
    calc
      G.card ≤ S.card:=card_le_card_of_injOn _ hmap hinj
      _ = 2^(xag B (u+(i.val+1))).card *
          2^(xag B (u+(k.val+1))).card:=by simp [S]
      _ ≤ B*B:=Nat.mul_le_mul hcounts.1 hcounts.2
      _ = B^2:=by ring
  · simp only [not_nonempty_iff_eq_empty.mp hne,card_empty]
    exact Nat.zero_le _
theorem xox {L:ℕ} (hL:1 ≤ L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T M N u:ℕ),0 < T →
      ∀ (i k:Fin M),i < k →
      xcf B L τ C T N ((k.val-i.val:ℕ):ℤ) (u+(i.val+1))/(B:ℝ) ≤
        (B:ℝ)^2:=by
  filter_upwards [xhS hL hτ hτsmall,
    xmI hL hτ hτsmall,eventually_gt_atTop 0] with B hcount hweight hB
  intro C T M N u hT i k hik
  rw [xot]
  calc
    _ ≤ ∑ _g ∈ xdI B L T N τ C ((k.val-i.val:ℕ):ℤ) (u+(i.val+1)),(1:ℝ):=
      sum_le_sum (fun g _ => hweight C T _ g)
    _ = ((xdI B L T N τ C ((k.val-i.val:ℕ):ℤ) (u+(i.val+1))).card:ℝ):=by simp
    _ ≤ (B:ℝ)^2:=by exact_mod_cast xip hB hT (hcount C) hik
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xmG {B T N n n' : ℕ} {j:ℤ} {g:xaN}
    (hg:g ∈ xbF B T) (he:(n:ℤ)+j = n') :
    (xap (xbG g) = -j ∧ n' ∈ xbi N (xbG g)) ↔
      (xap g = j ∧ n ∈ xbi N g):=by
  rw [xdR hg,neg_inj]
  constructor
  · rintro ⟨hlag,hn⟩
    have hs:=(xfA (xfC hg) hn).1
    have hback:((n' : ℤ)+xap (xbG g)).toNat = n:=by
      rw [xdR hg,hlag]
      omega
    rw [hback,xfB g] at hs
    exact ⟨hlag,hs⟩
  · rintro ⟨hlag,hn⟩
    have hs:=(xfA hg hn).1
    have hforward:((n:ℤ)+xap g).toNat = n':=by rw [hlag,he,Int.toNat_natCast]
    rw [hforward] at hs
    exact ⟨hlag,hs⟩
theorem xoz {B L T N n n' : ℕ} {τ C:ℝ} {j:ℤ}
    (he:(n:ℤ)+j = n') :
    xcf B L τ C T N (-j) n' =
      xcf B L τ C T N j n:=by
  unfold xcf
  symm
  apply sum_bij (fun g _ => xbG g)
  · intro g hg
    exact xfC hg
  · intro g _ g' _ heq
    exact xfB.injective heq
  · intro g hg
    exact ⟨xbG g,xfC hg,xfB g⟩
  · intro g hg
    have hc:=xmG (N:=N) hg he
    by_cases hh:xap g = j ∧ n ∈ xbi N g
    · have hs:=hc.mpr hh
      rw [if_pos hh,if_pos hs]
      have hw:=xmH (L:=L) (τ:=τ) (C:=C) hg hh.2
      have hn:((n:ℤ)+xap g).toNat = n':=by rw [hh.1,he,Int.toNat_natCast]
      rw [hn] at hw
      exact hw.symm
    · rw [if_neg hh,if_neg (fun h => hh (hc.mp h))]
theorem xou {B L T M N u:ℕ} {τ C:ℝ}
    (i k:Fin M) :
    xcf B L τ C T N ((i.val:ℤ)-k.val) (u+(k.val+1)) =
      xcf B L τ C T N ((k.val:ℤ)-i.val) (u+(i.val+1)):=by
  have he:((u+(i.val+1):ℕ):ℤ)+((k.val:ℤ)-i.val) = (u+(k.val+1):ℕ):=by
    push_cast
    ring
  simpa only [neg_sub] using xoz (B:=B) (L:=L)
    (T:=T) (N:=N) (τ:=τ) (C:=C) he
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xoP {B L T H M:ℕ} {τ C:ℝ}
    (hT:T ≤ xab B) (χ:xac M → ℝ) :
    (∑ r:ZMod (xar B),xdX B L T H M τ C χ r)/
        (xar B:ℝ) =
      xax B (xaI B L T H M τ C χ):=by
  have ht:=xfM (xdX B L T H M τ C χ) 1
  simp only [pow_one,xfN hT χ] at ht
  exact tendsto_nhds_unique ht (xit hT χ)
theorem xmp {B L T H M:ℕ} {τ C A E:ℝ}
    (hT:T ≤ xab B) (hA:0 ≤ A)
    (hcap : ∀ χ:xac M → ℝ,(∀ e,0 ≤ χ e ∧ χ e ≤ 1) →
      ∀ u,|xaI B L T H M τ C χ u| ≤ A)
    (hmean : ∀ χ:xac M → ℝ,(∀ e,0 ≤ χ e ∧ χ e ≤ 1) →
      xax B (xaI B L T H M τ C χ) ≤ E)
    (N K:ℕ) :
    (∑ u ∈ range K,xaI B L T H M τ C (xbg B T N u) u) ≤
      (K:ℝ)*E+(Fintype.card (xcE B M → Bool):ℝ)*
        (2*(xar B:ℝ)*A):=by
  let F:=fun (s:xcE B M → Bool) =>
    xdX B L T H M τ C (xdp B T M s)
  have hf (s:xcE B M → Bool) (r:ZMod (xar B)) :
      |F s r| ≤ A:=hcap _ (xhP B T M s) r.val
  have hm (s:xcE B M → Bool) :
      (∑ r,F s r)/(xar B:ℝ) ≤ E:=by
    rw [show (∑ r,F s r)/(xar B:ℝ) =
      xax B (xaI B L T H M τ C
        (xdp B T M s)) from xoP hT _]
    exact hmean _ (xhP B T M s)
  have hh:=xnO F hA hf hm (xcO B M N)
    (xlU B M N) K
  have heq u:F (xcO B M N u) (u:ZMod (xar B)) =
      xaI B L T H M τ C (xbg B T N u) u:=by
    dsimp only [F]
    rw [xfN hT,xis]
  simpa only [heq] using hh
theorem xmo
    (hFord:PublishedInputs.xbe)
    (hMertens:PublishedInputs.xaG)
    {L:ℕ} (hL:1 ≤ L) {τ:ℝ} (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∃ E:ℕ → ℝ,Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M:ℕ),
        0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) → T ≤ xab B →
        0 < M → M ≤ B^2 → (M:ℝ) ≤ Real.exp B →
        ∀ ε:ℝ,0 < ε → ∀ᶠ K:ℕ in atTop,∀ N:ℕ,
          (∑ u ∈ range K,xaI B L T H M τ C
            (xbg B T N u) u)/(K:ℝ) < E B+ε:=by
  obtain ⟨E,hE,hm⟩:=xiC hFord hMertens hL hτ hτsmall
  refine ⟨E,hE,?_⟩
  filter_upwards [hm,xeP hL hτ hτsmall] with B hm hcap
  intro C T H M hT hTs hTP hM0 hM hMexp ε hε
  let A:ℝ:=(Fintype.card (xcE B M → Bool):ℝ)*
    (2*(xar B:ℝ)*(B:ℝ)^10)
  have hlim:Tendsto (fun K:ℕ => A/(K:ℝ)) atTop (𝓝 0):=
    tendsto_const_div_atTop_nhds_zero_nat A
  filter_upwards [hlim.eventually (Iio_mem_nhds hε),eventually_gt_atTop 0] with K hK hK0
  intro N
  have hs:=xmp (L:=L) (H:=H) (τ:=τ) (C:=C) hTP
    (pow_nonneg (Nat.cast_nonneg B) 10)
    (fun χ hχ u => hcap C T H M hM0 hM (fun i => xag B (u+(i.val+1)))
      χ hχ (xaR _ (xaa B)
        (xcK B _ (xbM u))))
    (fun χ hχ => hm C T H M hT hTs hTP hM0 hM hMexp χ hχ) N K
  have hKr:(0:ℝ) < K:=by exact_mod_cast hK0
  calc
    _ ≤ ((K:ℝ)*E B+A)/(K:ℝ):=div_le_div_of_nonneg_right hs hKr.le
    _ = E B+A/(K:ℝ):=by field_simp
    _ < E B+ε:=by linarith only [hK]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
noncomputable def xbO (B L T H M N u:ℕ) (τ C:ℝ) (i k:Fin M):ℝ:=
  if H < ((k.val:ℤ)-i.val).natAbs then
    xcf B L τ C T N ((k.val:ℤ)-i.val) (u+(i.val+1))/(B:ℝ)
  else 0
theorem xha (B L T H M N u:ℕ) (τ C:ℝ) (i k:Fin M) :
    xbO B L T H M N u τ C i k = xbO B L T H M N u τ C k i:=by
  have habs:((i.val:ℤ)-k.val).natAbs = ((k.val:ℤ)-i.val).natAbs:=by
    rw [show (i.val:ℤ)-k.val = -((k.val:ℤ)-i.val) by ring,Int.natAbs_neg]
  unfold xbO
  rw [habs]
  split_ifs
  · exact congrArg (fun x:ℝ => x/(B:ℝ)) (xou i k).symm
  · rfl
theorem xiA (B L T H M:ℕ) (τ C:ℝ)
    (χ:xac M → ℝ) (u:ℕ) (i k:Fin M) :
    xbo B L T H M τ C χ u i k = xbo B L T H M τ C χ u k i:=by
  rw [xdw]
  unfold xaB
  apply sum_congr rfl
  intro e _
  dsimp only
  split_ifs <;> simp_all
theorem xiw (B L T H M:ℕ) (τ C:ℝ)
    (χ:xac M → ℝ) (u:ℕ) (i:Fin M) :
    xbo B L T H M τ C χ u i i = 0:=by
  rw [xdw]
  unfold xaB
  apply sum_eq_zero
  intro e _
  have hord:=(xaW.mp e.property).2.1
  dsimp only
  by_cases hi:i = e.val.1.1 <;> by_cases hk:i = e.val.1.2
  · have hh:e.val.1.1 = e.val.1.2:=hi.symm.trans hk
    rw [hh] at hord
    exact False.elim (lt_irrefl _ hord)
  all_goals simp [hi,hk,ne_of_lt hord,Ne.symm (ne_of_lt hord)]
theorem xiz {B L T H M:ℕ} {τ C:ℝ}
    (χ:xac M → ℝ) (u:ℕ) {i k:Fin M}
    (hik:i < k) (hH:k.val-i.val ≤ H) :
    xbo B L T H M τ C χ u i k = 0:=by
  rw [xfX χ i k hik]
  apply sum_eq_zero
  intro e he
  have ha:=(xaW.mp he).2
  have hp:e.1 ≠ (i,k):=by
    intro hp
    have heH:=ha.2.1
    change H < e.1.2.val-e.1.1.val at heH
    rw [hp] at heH
    dsimp only at heH
    omega
  exact if_neg hp
theorem xmb {B L T H M N u:ℕ} {τ C:ℝ}
    (hB:0 < B) (hT:0 < T) (hTP:T ≤ xab B)
    (hsq : ¬ xbQ B M u) :
    xbO B L T H M N u τ C =
      xbo B L T H M τ C (xbg B T N u) u:=by
  have hforward (i k:Fin M) (hik:i < k) :
      xbO B L T H M N u τ C i k =
        xbo B L T H M τ C (xbg B T N u) u i k:=by
    have hdiff:((k.val:ℤ)-i.val) = ((k.val-i.val:ℕ):ℤ):=(Int.ofNat_sub hik.le).symm
    unfold xbO
    rw [hdiff,Int.natAbs_natCast]
    split_ifs with hh
    · exact xow hB hT hTP hik hh hsq
    · exact (xiz _ u hik (Nat.le_of_not_gt hh)).symm
  funext i k
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact hforward i k hik
  · simp only [xbO,sub_self,Int.natAbs_zero,not_lt_zero,ite_false,
      xiw]
  · rw [xha,xiA]
    exact hforward k i hki
theorem xma {L:ℕ} (hL:1 ≤ L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M N u:ℕ),0 < T →
      ∀ i k:Fin M,|xbO B L T H M N u τ C i k| ≤ (B:ℝ)^2:=by
  filter_upwards [xox hL hτ hτsmall] with B hcap
  intro C T H M N u hT
  have hf (i k:Fin M) (hik:i < k) :
      |xbO B L T H M N u τ C i k| ≤ (B:ℝ)^2:=by
    have hdiff:((k.val:ℤ)-i.val) = ((k.val-i.val:ℕ):ℤ):=(Int.ofNat_sub hik.le).symm
    unfold xbO
    split_ifs
    · rw [abs_of_nonneg (div_nonneg (xoy _ _ _ _ _ _ _ _)
        (Nat.cast_nonneg B)),hdiff]
      exact hcap C T M N u hT i k hik
    · simp only [abs_zero]
      positivity
  intro i k
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact hf i k hik
  · simp only [xbO,sub_self,Int.natAbs_zero,not_lt_zero,ite_false,abs_zero]
    positivity
  · rw [xha]
    exact hf k i hki
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
noncomputable def xet (B L T H M N u:ℕ) (τ C:ℝ):ℝ:=
  xaV (fun i k => xbO B L T H M N u τ C i k-
    xbo B L T H M τ C (xbg B T N u) u i k)
noncomputable def xeu (B L T H M N u:ℕ) (τ C:ℝ):ℝ:=
  xaV (fun i k => xbO B L T H M N u τ C i k-
    xbh B L T H M τ C (fun i => xag B (u+(i.val+1)))
      (xbg B T N u) i k)
theorem xlZ {B L T H M N u:ℕ} {τ C:ℝ}
    (hB:0 < B) (hT:0 < T) (hTP:T ≤ xab B)
    (hsq : ¬ xbQ B M u) :
    xet B L T H M N u τ C = 0:=by
  unfold xet
  rw [xmb hB hT hTP hsq]
  simp only [sub_self]
  exact xni
theorem xlY {L:ℕ} (hL:1 ≤ L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M N u:ℕ),0 < T → 0 < M → M ≤ B^2 →
      xet B L T H M N u τ C ≤ (B:ℝ)^10:=by
  filter_upwards [xma hL hτ hτsmall,
    xgI hL hτ hτsmall,eventually_ge_atTop 2] with B hfg hmass hB
  intro C T H M N u hT hM0 hM
  let G:=xbO B L T H M N u τ C
  let A:=xbo B L T H M τ C (xbg B T N u) u
  have hg:(∑ i,∑ k,|G i k|) ≤ (M:ℝ)^2*(B:ℝ)^2:=by
    calc
      _ ≤ ∑ _i:Fin M,∑ _k:Fin M,(B:ℝ)^2:=
        sum_le_sum (fun i _ => sum_le_sum (fun k _ => hfg C T H M N u hT i k))
      _ = _:=by simp [pow_two,mul_assoc]
  have ha:(∑ i,∑ k,|A i k|) ≤ 2*(M:ℝ)^2*(B:ℝ)^2:=
    (hmass C T H M (fun i => xag B (u+(i.val+1)))
      (xbg B T N u) (xlT B T N u)).2
      (xaR _ (xaa B)
        (xcK B _ (xbM u)))
  have hd:(∑ i,∑ k,|G i k-A i k|) ≤ 3*(M:ℝ)^2*(B:ℝ)^2:=
    (xhv G A).trans (by linarith)
  have hm1:(1:ℝ) ≤ M:=by exact_mod_cast hM0
  have hm2:(M:ℝ) ≤ (B:ℝ)^2:=by exact_mod_cast hM
  have hb2:(2:ℝ) ≤ B:=by exact_mod_cast hB
  have hb1:(1:ℝ) ≤ B:=by linarith
  have hb4:(3:ℝ) ≤ (B:ℝ)^4:=by
    have hs:(4:ℝ) ≤ (B:ℝ)^2:=by nlinarith
    exact (by linarith:(3:ℝ) ≤ (B:ℝ)^2).trans
      (pow_le_pow_right₀ hb1 (by norm_num:2 ≤ 4))
  change xaV (fun i k => G i k-A i k) ≤ _
  calc
    _ ≤ xex (fun i k => G i k-A i k):=xht _
    _ ≤ (3*(M:ℝ)^2*(B:ℝ)^2)/(M:ℝ):=by
      simpa only [xex,Fintype.card_fin] using
        div_le_div_of_nonneg_right hd (Nat.cast_nonneg M)
    _ ≤ 3*(M:ℝ)^2*(B:ℝ)^2:=div_le_self (by positivity) hm1
    _ ≤ 3*((B:ℝ)^2)^2*(B:ℝ)^2:=by gcongr
    _ = 3*(B:ℝ)^6:=by ring
    _ ≤ (B:ℝ)^4*(B:ℝ)^6:=mul_le_mul_of_nonneg_right hb4 (by positivity)
    _ = _:=by ring
theorem xmc {B L T H M N u:ℕ} {τ C:ℝ}
    (hB:0 < B) (hT:0 < T) (hTP:T ≤ xab B)
    (hcap:xet B L T H M N u τ C ≤ (B:ℝ)^10) :
    xeu B L T H M N u τ C ≤
      xaI B L T H M τ C (xbg B T N u) u+
        (B:ℝ)^10*(if xbQ B M u then 1 else 0):=by
  have ht:=xnh (xbO B L T H M N u τ C)
    (xbo B L T H M τ C (xbg B T N u) u)
    (xbh B L T H M τ C (fun i => xag B (u+(i.val+1)))
      (xbg B T N u))
  change xeu B L T H M N u τ C ≤
    xet B L T H M N u τ C+
      xaI B L T H M τ C (xbg B T N u) u at ht
  by_cases hs:xbQ B M u
  · simp only [hs,ite_true,mul_one]
    linarith
  · rw [xlZ hB hT hTP hs] at ht
    simpa only [hs,ite_false,mul_zero,add_zero,zero_add] using ht
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xju {B M u v:ℕ} (h:u ≡ v [MOD xar B]) :
    xbQ B M u ↔ xbQ B M v:=by
  have hd (i:Fin M) (p:ℕ) (hp:p ∈ xaa B) :
      p^2 ∣ u+(i.val+1) ↔ p^2 ∣ v+(i.val+1):=
    ((h.of_dvd (xfh hp)).add_right (i.val+1)).dvd_iff (dvd_refl _)
  constructor
  · rintro ⟨i,p,hp,hpu⟩
    exact ⟨i,p,hp,(hd i p hp).mp hpu⟩
  · rintro ⟨i,p,hp,hpv⟩
    exact ⟨i,p,hp,(hd i p hp).mpr hpv⟩
noncomputable def xdx (B M u:ℕ):ℝ:=
  (B:ℝ)^10*(if xbQ B M u then 1 else 0)
noncomputable def xeY (B M:ℕ) (r:ZMod (xar B)):ℝ:=
  xdx B M r.val
theorem xoO (B M u:ℕ) :
    xeY B M u = xdx B M u:=by
  unfold xeY xdx
  rw [ZMod.val_natCast]
  simp only [xju (Nat.mod_modEq u (xar B))]
theorem xjv {B M:ℕ} (hB:1 < B) (hM:M ≤ B^2)
    {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ K:ℕ in atTop,(∑ u ∈ range K,xdx B M u)/(K:ℝ) < 1/(B:ℝ)+ε:=by
  let f:=xeY B M
  have ht:=xfM f 1
  have hf (u:ℕ):f u = xdx B M u:=xoO B M u
  simp only [pow_one,hf] at ht
  have hmean:(∑ r,f r)/(xar B:ℝ) ≤ 1/(B:ℝ):=by
    simpa only [f,xeY,xdx,← mul_sum,mul_div_assoc]
      using xjy hB hM
  exact ht.eventually (Iio_mem_nhds (lt_add_of_le_of_pos hmean hε))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xmr
    (hFord:PublishedInputs.xbe)
    (hMertens:PublishedInputs.xaG)
    {L:ℕ} (hL:1 ≤ L) {τ:ℝ} (hτ:0 ≤ τ) (hτsmall:τ ≤ xaz) :
    ∃ E:ℕ → ℝ,Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M:ℕ),
        0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) → T ≤ xab B →
        0 < M → M ≤ B^2 → (M:ℝ) ≤ Real.exp B →
        ∀ ε:ℝ,0 < ε → ∀ᶠ K:ℕ in atTop,∀ N:ℕ,
          (∑ u ∈ range K,xeu B L T H M N u τ C)/(K:ℝ) < E B+ε:=by
  obtain ⟨E,hE,hcut⟩:=xmo hFord hMertens hL hτ hτsmall
  refine ⟨fun B => E B+1/(B:ℝ),?_,?_⟩
  · simpa only [add_zero] using hE.add (tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) 1)
  filter_upwards [hcut,xlY hL hτ hτsmall,eventually_gt_atTop 1]
    with B hcut hcap hB
  intro C T H M hT hTs hTP hM0 hM hMexp ε hε
  have heps:0 < ε/2:=by linarith
  filter_upwards [hcut C T H M hT hTs hTP hM0 hM hMexp (ε/2) heps,
    xjv hB hM heps] with K hcut hsquare
  intro N
  have hsum:(∑ u ∈ range K,xeu B L T H M N u τ C)/(K:ℝ) ≤
      (∑ u ∈ range K,xaI B L T H M τ C (xbg B T N u) u)/(K:ℝ)+
        (∑ u ∈ range K,xdx B M u)/(K:ℝ):=by
    rw [← add_div,← sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg K)
    apply sum_le_sum
    intro u _
    exact xmc (by omega) hT hTP (hcap C T H M N u hT hM0 hM)
  have hcutN:=hcut N
  linarith
end JointDickman
end OAI

open OAI.JointDickman Filter Topology
set_option maxRecDepth 4096 in
set_option maxHeartbeats 850000 in
theorem OMA.solution:OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H3_R1.H1:=by
  unfold OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H3_R1.H1
  have ident:OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H3_R1.latentError.choose = xeu:=
    OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H3_R1.latentError.choose_spec
  rw [ident]
  intro L hL t ht ht'
  exact xmr xmA xob hL ht ht'
