import OMAStatements.S_wp_do_siegel_zeros_exist

/-
本文件按 Apache-2.0 许可移植、裁剪和合并下列 Lean 证明，并针对 Mathlib 4.33.1 修改。
* OpenAI, Uniform exclusion of Landau–Siegel zeros, 分析估计和 Gauss 和部分。
  https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/SiegelZeros
* Blomer, Green, Pascadi, Pratt, Silberman, Tao 的行列式估计，取自
  https://github.com/teorth/heegner-stark/tree/main/LandauSiegel
  Lattice.lean, Copyright (c) 2025. All rights reserved.
  Mertens.lean, Copyright (c) 2026 Terence Tao. All rights reserved.
  Authors: Alastair Irving, Pietro Monticone, Robby Sneiderman, Guiseppe Sorge,
  Terence Tao, Yan Yablonovskiy, Yi Yuan.
* Tau Ceti 的 Gram 行列式不等式，Copyright (c) 2026 The Tau Ceti contributors.
  All rights reserved. https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Analysis/InnerProductSpace/Gram/Hadamard.lean

这里把行列式估计推广到绝对值至少为三的非平方整数。若所选素数集非空，
其中任一素数的 Jacobi 符号都能排除带符号导子为平方数的情形。
取 N = q ^ A 后比较两侧的素数权重，得到对所有导子同时有效的正下界。
-/

namespace OAI

namespace SiegelZeros

section

namespace SiegelZerosAwei.W03

open Complex

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
theorem gammaFactor_ne_zero_of_re_pos (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) : DirichletCharacter.gammaFactor χ s ≠ 0 := by
  unfold DirichletCharacter.gammaFactor
  split_ifs
  · exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp only [Complex.add_re, Complex.one_re]
    linarith

theorem LFunction_zero_iff_completed_zero (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s = 0 ↔
      DirichletCharacter.completedLFunction χ s = 0 := by
  have hs0 : s ≠ 0 := by
    intro h
    simp [h] at hs
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0)]
  simp only [div_eq_zero_iff, gammaFactor_ne_zero_of_re_pos χ hs, or_false]

theorem zero_contribution_nonneg {s : ℝ} {ρ : ℂ}
    (hs : 1 < s) (hρ : ρ.re ≤ 1) :
    0 ≤ (((s : ℂ) - ρ)⁻¹).re := by
  rw [Complex.inv_re]
  apply div_nonneg
  · simp only [Complex.sub_re, Complex.ofReal_re]
    linarith
  · exact Complex.normSq_nonneg _

theorem real_zero_contribution (s β : ℝ) :
    (((s : ℂ) - (β : ℂ))⁻¹).re = (s - β)⁻¹ := by
  rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]

end SiegelZerosAwei.W03

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

section

namespace SiegelZerosAwei.W03

variable {q : ℕ} [NeZero q]

theorem LFunction_zero_re_lt_one (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {ρ : ℂ} (hρ : DirichletCharacter.LFunction χ ρ = 0) : ρ.re < 1 := by
  by_contra h
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
    (le_of_not_gt h) hρ

theorem actual_zero_contribution_nonneg (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {ρ : ℂ} (hρ : DirichletCharacter.LFunction χ ρ = 0)
    {s : ℝ} (hs : 1 < s) : 0 ≤ (((s : ℂ) - ρ)⁻¹).re :=
  zero_contribution_nonneg hs (LFunction_zero_re_lt_one χ hχ hρ).le

theorem retain_real_zero {ι : Type*} (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (ρ : ι → ℂ) (hzeros : ∀ i, DirichletCharacter.LFunction χ (ρ i) = 0)
    {s β : ℝ} (hs : 1 < s) (iβ : ι) (hiβ : ρ iβ = (β : ℂ))
    (hsum : Summable (fun i => (((s : ℂ) - ρ i)⁻¹).re)) :
    (s - β)⁻¹ ≤ ∑' i, (((s : ℂ) - ρ i)⁻¹).re := by
  have hle := hsum.le_tsum iβ (fun i _ =>
    actual_zero_contribution_nonneg χ hχ (hzeros i) hs)
  simpa only [hiβ, real_zero_contribution] using hle

end SiegelZerosAwei.W03

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

section

namespace SiegelZerosAwei.W51

variable {q : ℕ} [NeZero q]

noncomputable def normalizedCompletion (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (q : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction χ s

theorem conductorFactor_ne_zero (s : ℂ) : (q : ℂ) ^ (s / 2) ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))

theorem differentiable_conductorFactor :
    Differentiable ℂ (fun s : ℂ => (q : ℂ) ^ (s / 2)) :=
  (differentiable_id.div_const 2).const_cpow
    (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))

theorem differentiable_normalizedCompletion (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    Differentiable ℂ (normalizedCompletion χ) :=
  differentiable_conductorFactor.mul (DirichletCharacter.differentiable_completedLFunction hχ)

theorem normalizedCompletion_zero_iff (χ : DirichletCharacter ℂ q) (s : ℂ) :
    normalizedCompletion χ s = 0 ↔ DirichletCharacter.completedLFunction χ s = 0 := by
  simp only [normalizedCompletion, mul_eq_zero, conductorFactor_ne_zero, false_or]

theorem LFunction_zero_iff_normalizedCompletion_zero (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s = 0 ↔ normalizedCompletion χ s = 0 := by
  rw [normalizedCompletion_zero_iff]
  exact W03.LFunction_zero_iff_completed_zero χ hs

theorem normalizedCompletion_ne_zero_of_one_le_re (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) : normalizedCompletion χ s ≠ 0 := by
  intro hz
  have hs0 : 0 < s.re := lt_of_lt_of_le zero_lt_one hs
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs
    ((LFunction_zero_iff_normalizedCompletion_zero χ hs0).mpr hz)

theorem normalizedCompletion_one_sub (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (s : ℂ) :
    normalizedCompletion χ (1 - s) =
      DirichletCharacter.rootNumber χ * normalizedCompletion χ⁻¹ s := by
  unfold normalizedCompletion
  rw [hχ.completedLFunction_one_sub]
  have hp : (q : ℂ) ^ ((1 - s) / 2) * (q : ℂ) ^ (s - 1 / 2) =
      (q : ℂ) ^ (s / 2) := by
    rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (NeZero.ne q))]
    congr 1
    ring
  calc
    (q : ℂ) ^ ((1 - s) / 2) *
        ((q : ℂ) ^ (s - 1 / 2) * DirichletCharacter.rootNumber χ *
          DirichletCharacter.completedLFunction χ⁻¹ s) =
        ((q : ℂ) ^ ((1 - s) / 2) * (q : ℂ) ^ (s - 1 / 2)) *
          (DirichletCharacter.rootNumber χ * DirichletCharacter.completedLFunction χ⁻¹ s) := by
            ring
    _ = _ := by rw [hp]; ring

theorem logDeriv_conductorFactor (s : ℂ) :
    logDeriv (fun z : ℂ => (q : ℂ) ^ (z / 2)) s = Complex.log (q : ℂ) / 2 := by
  have hd := ((hasDerivAt_id s).div_const (2 : ℂ)).const_cpow
    (Or.inl (show (q : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne q)))
  simp only [id_eq] at hd
  rw [logDeriv_apply, hd.deriv]
  field_simp [conductorFactor_ne_zero (q := q) s]

theorem logDeriv_normalizedCompletion (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : DirichletCharacter.completedLFunction χ s ≠ 0) :
    logDeriv (normalizedCompletion χ) s = Complex.log (q : ℂ) / 2 +
      logDeriv (DirichletCharacter.completedLFunction χ) s := by
  unfold normalizedCompletion
  rw [logDeriv_mul s (conductorFactor_ne_zero (q := q) s) hs
    (differentiable_conductorFactor s)
    (DirichletCharacter.differentiable_completedLFunction hχ s), logDeriv_conductorFactor]

end SiegelZerosAwei.W51

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

section

namespace SiegelZerosAwei.W52

noncomputable def gammaLogDerivative (z : ℂ) : ℂ :=
  deriv Complex.Gamma z / Complex.Gamma z

theorem analyticAt_Gamma_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ Complex.Gamma z := by
  have ho : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ Complex.Gamma {w : ℂ | 0 < w.re} := by
    intro w hw
    apply (Complex.differentiableAt_Gamma w ?_).differentiableWithinAt
    intro m hm
    have hr := congrArg Complex.re hm
    simp only [Complex.neg_re, Complex.natCast_re] at hr
    have hn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    change 0 < w.re at hw
    linarith
  exact hd.analyticAt (ho.mem_nhds hz)

theorem continuousAt_gammaLogDerivative {z : ℂ} (hz : 0 < z.re) :
    ContinuousAt gammaLogDerivative z := by
  have ha := analyticAt_Gamma_of_re_pos hz
  exact ha.deriv.continuousAt.div ha.continuousAt (Complex.Gamma_ne_zero_of_re_pos hz)

theorem exists_gammaLogDerivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2 : ℝ) →
      ‖gammaLogDerivative (x : ℂ)‖ ≤ C := by
  have hc : ContinuousOn (fun x : ℝ => gammaLogDerivative (x : ℂ))
      (Set.Icc (1 / 2 : ℝ) (3 / 2 : ℝ)) := by
    intro x hx
    have hp : 0 < (x : ℂ).re := by
      simp only [Complex.ofReal_re]
      linarith [hx.1]
    exact ((continuousAt_gammaLogDerivative hp).comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max B 0 + 1, by positivity, ?_⟩
  intro x hx
  exact (hB x hx).trans (le_trans (le_max_left B 0) (by linarith))

theorem exists_uniform_parity_gamma_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ) (ε : ℕ),
      1 < s → s ≤ 2 → (ε = 0 ∨ ε = 1) →
      ‖deriv Complex.Gamma (((s + (ε : ℝ)) / 2 : ℝ) : ℂ) /
        Complex.Gamma (((s + (ε : ℝ)) / 2 : ℝ) : ℂ)‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_gammaLogDerivative_bound
  refine ⟨C, hC, ?_⟩
  intro s ε hs hs' hε
  apply hbound
  rcases hε with rfl | rfl <;> simp only [Nat.cast_zero, Nat.cast_one] <;>
    constructor <;> linarith

end SiegelZerosAwei.W52

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

section

namespace SiegelZerosAwei.W52
open Complex
open scoped Topology Classical

private theorem re_half_pos {s : ℂ} (hs : 0 < s.re) : 0 < (s / 2).re := by
  simpa only [Complex.div_ofNat_re] using half_pos hs

theorem hasDerivAt_Gammaℝ {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt Complex.Gammaℝ
      (((Real.pi : ℂ) ^ (-s / 2) * Complex.log (Real.pi : ℂ) * (-1 / 2)) *
        Complex.Gamma (s / 2) +
        (Real.pi : ℂ) ^ (-s / 2) * (deriv Complex.Gamma (s / 2) * (1 / 2))) s := by
  have hp := ((hasDerivAt_id s).neg.div_const (2 : ℂ)).const_cpow
    (Or.inl (show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero))
  have hg := ((analyticAt_Gamma_of_re_pos (re_half_pos hs)).differentiableAt.hasDerivAt).comp s ((hasDerivAt_id s).div_const (2 : ℂ))
  exact hp.mul hg

theorem logDeriv_Gammaℝ {s : ℂ} (hs : 0 < s.re) :
    logDeriv Complex.Gammaℝ s =
      -Complex.log (Real.pi : ℂ) / 2 + gammaLogDerivative (s / 2) / 2 := by
  have hp : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have hg : Complex.Gamma (s / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (re_half_pos hs)
  rw [logDeriv_apply, (hasDerivAt_Gammaℝ hs).deriv, Complex.Gammaℝ_def,
    gammaLogDerivative]
  field_simp [hp, hg]

theorem logDeriv_shifted_Gammaℝ {s a : ℂ} (hs : 0 < (s + a).re) :
    logDeriv (fun z : ℂ => Complex.Gammaℝ (z + a)) s =
      -Complex.log (Real.pi : ℂ) / 2 + gammaLogDerivative ((s + a) / 2) / 2 := by
  have hd := logDeriv_comp (f := Complex.Gammaℝ) (g := fun z : ℂ => z + a)
    (x := s) (hasDerivAt_Gammaℝ hs).differentiableAt
    (differentiableAt_id.add_const a)
  simpa only [Function.comp_def, deriv_id'', deriv_add_const, mul_one,
    logDeriv_Gammaℝ hs] using hd

variable {q : ℕ}

theorem differentiableAt_gammaFactor (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (DirichletCharacter.gammaFactor χ) s := by
  unfold DirichletCharacter.gammaFactor
  split_ifs
  · exact (hasDerivAt_Gammaℝ hs).differentiableAt
  · have hp : 0 < (s + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
    exact ((hasDerivAt_Gammaℝ hp).comp s ((hasDerivAt_id s).add_const 1)).differentiableAt

theorem logDeriv_gammaFactor (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    logDeriv (DirichletCharacter.gammaFactor χ) s =
      -Complex.log (Real.pi : ℂ) / 2 +
      gammaLogDerivative ((s + if χ.Even then (0 : ℂ) else 1) / 2) / 2 := by
  by_cases hχ : χ.Even
  · have hfun : DirichletCharacter.gammaFactor χ = Complex.Gammaℝ := by
      funext z
      simp only [DirichletCharacter.gammaFactor, hχ, ite_true]
    rw [hfun]
    simpa only [hχ, ite_true, add_zero] using (logDeriv_Gammaℝ hs)
  · have hp : 0 < (s + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
    have hfun : DirichletCharacter.gammaFactor χ =
        (fun z : ℂ => Complex.Gammaℝ (z + 1)) := by
      funext z
      simp only [DirichletCharacter.gammaFactor, hχ, ite_false]
    rw [hfun]
    simpa only [hχ, ite_false] using (logDeriv_shifted_Gammaℝ (s := s) (a := 1) hp)

variable [NeZero q]

theorem logDeriv_LFunction_eq_completed_sub (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 < s.re) :
    logDeriv χ.LFunction s = logDeriv (DirichletCharacter.completedLFunction χ) s -
      logDeriv (DirichletCharacter.gammaFactor χ) s := by
  have hp : 0 < s.re := lt_trans zero_lt_one hs
  have hne : DirichletCharacter.completedLFunction χ s ≠ 0 := by
    intro hz
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs.le
      ((W03.LFunction_zero_iff_completed_zero χ hp).mpr hz)
  have he : χ.LFunction =ᶠ[𝓝 s]
      (fun z => DirichletCharacter.completedLFunction χ z / DirichletCharacter.gammaFactor χ z) := by
    have hn : ∀ᶠ z : ℂ in 𝓝 s, 0 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hp
    filter_upwards [hn] with z hz
    apply DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z
    left
    intro heq
    simp [heq] at hz
  rw [logDeriv_apply, he.deriv_eq, he.eq_of_nhds]
  change logDeriv (fun z => DirichletCharacter.completedLFunction χ z /
    DirichletCharacter.gammaFactor χ z) s = _
  exact logDeriv_div s hne (W03.gammaFactor_ne_zero_of_re_pos χ hp)
    (DirichletCharacter.differentiable_completedLFunction hχ s)
    (differentiableAt_gammaFactor χ hp)

theorem logDeriv_normalizedCompletion_eq (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 < s.re) :
    logDeriv (W51.normalizedCompletion χ) s =
      Complex.log (q : ℂ) / 2 - Complex.log (Real.pi : ℂ) / 2 +
      gammaLogDerivative ((s + if χ.Even then (0 : ℂ) else 1) / 2) / 2 +
      logDeriv χ.LFunction s := by
  have hp : 0 < s.re := lt_trans zero_lt_one hs
  have hne : DirichletCharacter.completedLFunction χ s ≠ 0 := by
    intro hz
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs.le
      ((W03.LFunction_zero_iff_completed_zero χ hp).mpr hz)
  rw [W51.logDeriv_normalizedCompletion χ hχ hne]
  have h := logDeriv_LFunction_eq_completed_sub χ hχ hs
  rw [logDeriv_gammaFactor χ hp] at h
  linear_combination -h

end SiegelZerosAwei.W52

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

section

open Finset
open scoped BigOperators

namespace Result.W54

theorem sum_log_eq_log_factorial (n : ℕ) :
    (∑ d ∈ Ioc 0 n, Real.log (d : ℝ)) = Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    ring

theorem log_factorial_eq_sum_vonMangoldt_mul_div (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d * (n / d : ℕ) := by
  rw [← sum_log_eq_log_factorial]
  simpa using ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum ArithmeticFunction.vonMangoldt n

theorem log_factorial_le_mul_vonMangoldt_mass (n : ℕ) :
    Real.log (n.factorial : ℝ) ≤
      (n : ℝ) * ∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d / d := by
  rw [log_factorial_eq_sum_vonMangoldt_mul_div, mul_sum]
  refine sum_le_sum fun d hd => ?_
  calc
    ArithmeticFunction.vonMangoldt d * (n / d : ℕ) ≤
        ArithmeticFunction.vonMangoldt d * ((n : ℝ) / d) :=
      mul_le_mul_of_nonneg_left Nat.cast_div_le ArithmeticFunction.vonMangoldt_nonneg
    _ = (n : ℝ) * (ArithmeticFunction.vonMangoldt d / d) := by ring

theorem sum_vonMangoldt_div_lower {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) - 1 ≤
      ∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d / d := by
  have hn0 : n ≠ 0 := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hpi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
  have hst := Stirling.le_log_factorial_stirling hn0
  have hmass := log_factorial_le_mul_vonMangoldt_mass n
  apply (mul_le_mul_iff_right₀ hnr).mp
  nlinarith

end Result.W54

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

section

namespace W55

open scoped BigOperators
open ArithmeticFunction

noncomputable def higherPrimePowerTerm (n : ℕ) : ℝ :=
  (if n.Prime then 0 else vonMangoldt n) / (n : ℝ)

lemma higherPrimePowerTerm_nonneg (n : ℕ) : 0 ≤ higherPrimePowerTerm n := by
  unfold higherPrimePowerTerm
  positivity [vonMangoldt_nonneg (n := n)]

theorem summable_higherPrimePowerTerm : Summable higherPrimePowerTerm := by
  have h := vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
  convert! h using 1
  funext n
  simp [higherPrimePowerTerm, vonMangoldt.residueClass,
    show (n : ZMod 1) = 0 from Subsingleton.elim _ _]

noncomputable def higherPrimePowerConstant : ℝ := ∑' n, higherPrimePowerTerm n

lemma higherPrimePowerConstant_nonneg : 0 ≤ higherPrimePowerConstant :=
  tsum_nonneg higherPrimePowerTerm_nonneg

theorem higherPrimePower_sum_le (s : Finset ℕ) :
    (∑ n ∈ s, higherPrimePowerTerm n) ≤ higherPrimePowerConstant :=
  summable_higherPrimePowerTerm.sum_le_tsum s (fun n _ => higherPrimePowerTerm_nonneg n)

theorem vonMangoldt_mass_split (s : Finset ℕ) :
    (∑ n ∈ s, vonMangoldt n / (n : ℝ)) =
      (∑ p ∈ s.filter Nat.Prime, Real.log p / (p : ℝ)) +
      ∑ n ∈ s, higherPrimePowerTerm n := by
  classical
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hp : n.Prime
  · simp [higherPrimePowerTerm, hp, vonMangoldt_apply_prime hp]
  · simp [higherPrimePowerTerm, hp]

theorem prime_mass_lower_of_vonMangoldt_mass_lower
    (s : Finset ℕ) (L : ℝ)
    (hL : L ≤ ∑ n ∈ s, vonMangoldt n / (n : ℝ)) :
    L - higherPrimePowerConstant ≤
      ∑ p ∈ s.filter Nat.Prime, Real.log p / (p : ℝ) := by
  have htail := higherPrimePower_sum_le s
  rw [vonMangoldt_mass_split] at hL
  linarith

end W55

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

section

noncomputable section
open Complex Set Filter
open scoped Topology
namespace Awei.W53

def zetaPoleRemoved (s : ℂ) : ℂ :=
  ((s - 1) * (completedRiemannZeta₀ s - 1 / s) + 1) * (Gammaℝ s)⁻¹

@[simp] theorem zetaPoleRemoved_one : zetaPoleRemoved 1 = 1 := by
  simp [zetaPoleRemoved]

theorem analyticAt_zetaPoleRemoved {s : ℂ} (hs : s ≠ 0) :
    AnalyticAt ℂ zetaPoleRemoved s := by
  exact (((analyticAt_id.sub analyticAt_const).mul
    ((differentiable_completedZeta₀.analyticAt s).sub
      (analyticAt_const.div analyticAt_id hs))).add analyticAt_const).mul
        (differentiable_Gammaℝ_inv.analyticAt s)

theorem zetaPoleRemoved_eq {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    zetaPoleRemoved s = (s - 1) * riemannZeta s := by
  rw [riemannZeta_def_of_ne_zero hs0, completedRiemannZeta_eq]
  unfold zetaPoleRemoved
  have h1 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  simp only [div_eq_mul_inv]
  rw [← mul_assoc]
  congr 1
  field_simp
  ring

theorem deriv_zetaPoleRemoved {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    deriv zetaPoleRemoved s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
  have heq : zetaPoleRemoved =ᶠ[𝓝 s] (fun z => (z - 1) * riemannZeta z) := by
    filter_upwards [eventually_ne_nhds hs0, eventually_ne_nhds hs1] with z hz0 hz1
    exact zetaPoleRemoved_eq hz0 hz1
  rw [heq.deriv_eq]
  simpa [Pi.mul_def] using (((hasDerivAt_id s).sub_const 1).mul
    (differentiableAt_riemannZeta hs1).hasDerivAt).deriv

theorem zeta_logDerivative_identity {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hz : riemannZeta s ≠ 0) :
    -deriv riemannZeta s / riemannZeta s - 1 / (s - 1) =
      -deriv zetaPoleRemoved s / zetaPoleRemoved s := by
  rw [deriv_zetaPoleRemoved hs0 hs1, zetaPoleRemoved_eq hs0 hs1]
  have h : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp
  ring

theorem zetaPoleRemoved_ne_zero_real {s : ℝ} (hs : 1 ≤ s) :
    zetaPoleRemoved (s : ℂ) ≠ 0 := by
  rcases eq_or_lt_of_le hs with h | h
  · subst s
    simp
  · have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by linarith)
    have hs1 : (s : ℂ) ≠ 1 := by exact_mod_cast (ne_of_gt h)
    rw [zetaPoleRemoved_eq hs0 hs1]
    exact mul_ne_zero (sub_ne_zero.mpr hs1) (riemannZeta_ne_zero_of_one_lt_re h)

theorem zeta_logDerivative_uniform_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 1 < s → s ≤ 2 →
      ‖-deriv riemannZeta (s : ℂ) / riemannZeta (s : ℂ) - 1 / ((s : ℂ) - 1)‖ ≤ C := by
  let f : ℝ → ℝ := fun s => ‖-deriv zetaPoleRemoved (s : ℂ) / zetaPoleRemoved (s : ℂ)‖
  have hc : ContinuousOn f (Icc 1 2) := by
    intro s hs
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by linarith [hs.1])
    have ha := analyticAt_zetaPoleRemoved hs0
    exact (((ha.deriv.continuousAt.neg.div ha.continuousAt
      (zetaPoleRemoved_ne_zero_real hs.1)).comp continuous_ofReal.continuousAt).norm).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro s hs hs2
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by linarith)
  have hs1 : (s : ℂ) ≠ 1 := by exact_mod_cast (ne_of_gt hs)
  rw [zeta_logDerivative_identity hs0 hs1 (riemannZeta_ne_zero_of_one_lt_re hs)]
  exact (hB (mem_image_of_mem f ⟨hs.le, hs2⟩)).trans (le_max_left _ _)

theorem zeta_logDerivative_re_upper :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 1 < s → s ≤ 2 →
      (-deriv riemannZeta (s : ℂ) / riemannZeta (s : ℂ)).re ≤ C + 1 / (s - 1) := by
  obtain ⟨C, hC, hbound⟩ := zeta_logDerivative_uniform_bound
  refine ⟨C, hC, ?_⟩
  intro s hs hs2
  have h := (Complex.re_le_norm
    (-deriv riemannZeta (s : ℂ) / riemannZeta (s : ℂ) - 1 / ((s : ℂ) - 1))).trans
    (hbound s hs hs2)
  have hid : (1 / ((s : ℂ) - 1)).re = 1 / (s - 1) := by
    norm_cast
  rw [Complex.sub_re, hid] at h
  linarith

end Awei.W53

end

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros.W08

open Finset

noncomputable def primesUpTo (x : ℝ) : Finset ℕ :=
  (Ioc 0 ⌊x⌋₊).filter Nat.Prime

end SiegelZeros.W08

end OAI

namespace OAI

section

namespace SiegelZeros.W07
open scoped BigOperators

theorem quadratic_of_real {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hreal : ∀ a, (χ a).im = 0) : χ.IsQuadratic := by
  intro a
  by_cases ha : IsUnit a
  · have hn : ‖χ a‖ = 1 := χ.unit_norm_eq_one ha.unit
    have he : ((χ a).re : ℂ) = χ a := by
      apply Complex.ext <;> simp [hreal]
    rw [← he, Complex.norm_real, Real.norm_eq_abs] at hn
    rcases (abs_eq (show (0 : ℝ) ≤ 1 by norm_num)).mp hn with h | h
    · right; left
      apply Complex.ext <;> simp [hreal, h]
    · right; right
      apply Complex.ext <;> simp [hreal, h]
  · exact Or.inl (χ.map_nonunit ha)

noncomputable def primeWeight (p : ℕ) : ℝ := Real.log p / p

noncomputable def primeMass (S : Finset ℕ) : ℝ := ∑ p ∈ S, primeWeight p

noncomputable def valuePrimes {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (v : ℂ) : Finset ℕ := by
  classical
  exact S.filter (fun p => χ (p : ZMod q) = v)

noncomputable def goodPrimes {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (H : ℕ) : Finset ℕ := by
  classical
  exact (valuePrimes χ S (-1)).filter (fun p => H < p ∧ ¬ p ∣ 2 * q)

noncomputable def discardedNegativePrimes {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (H : ℕ) : Finset ℕ := by
  classical
  exact (valuePrimes χ S (-1)).filter (fun p => ¬ (H < p ∧ ¬ p ∣ 2 * q))

theorem prime_mass_partition {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsQuadratic) (S : Finset ℕ) :
    primeMass S = primeMass (valuePrimes χ S 0) +
      primeMass (valuePrimes χ S 1) + primeMass (valuePrimes χ S (-1)) := by
  classical
  simp only [primeMass, valuePrimes, Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rcases hχ (p : ZMod q) with h | h | h <;> norm_num [h]

theorem negative_mass_partition {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (H : ℕ) :
    primeMass (valuePrimes χ S (-1)) = primeMass (goodPrimes χ S H) +
      primeMass (discardedNegativePrimes χ S H) := by
  classical
  simp only [primeMass, goodPrimes, discardedNegativePrimes, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  split_ifs <;> simp_all

theorem good_mass_lower_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsQuadratic) (S : Finset ℕ) (H : ℕ)
    (logX ell delta C Bm Br Bd : ℝ)
    (mertens : logX - Bm ≤ primeMass S)
    (primebias : primeMass (valuePrimes χ S 1) ≤
      C * ell + C * delta * logX ^ 2 / ell)
    (ramified : primeMass (valuePrimes χ S 0) ≤ Br)
    (deletion : primeMass (discardedNegativePrimes χ S H) ≤ Bd) :
    logX - C * ell - C * delta * logX ^ 2 / ell - (Bm + Br + Bd) ≤
      primeMass (goodPrimes χ S H) := by
  have hp := prime_mass_partition χ hχ S
  have hn := negative_mass_partition χ S H
  linarith

theorem negative_prime_not_dvd {q p : ℕ} (χ : DirichletCharacter ℂ q)
    (hp : p.Prime) (hχ : χ (p : ZMod q) = -1) : ¬ p ∣ q := by
  apply (ZMod.isUnit_prime_iff_not_dvd hp).mp
  by_contra hu
  have hz := χ.map_nonunit hu
  rw [hχ] at hz
  norm_num at hz

theorem negative_large_prime_not_dvd_two_mul {q p H : ℕ}
    (χ : DirichletCharacter ℂ q) (hp : p.Prime) (hH : 2 ≤ H)
    (hlarge : H < p) (hχ : χ (p : ZMod q) = -1) : ¬ p ∣ 2 * q := by
  intro hd
  rcases hp.dvd_mul.mp hd with h2 | hq
  · have := Nat.le_of_dvd (show 0 < 2 by norm_num) h2
    omega
  · exact negative_prime_not_dvd χ hp hχ hq

theorem prime_value_zero_iff_dvd {q p : ℕ} (χ : DirichletCharacter ℂ q)
    (hp : p.Prime) : χ (p : ZMod q) = 0 ↔ p ∣ q := by
  constructor
  · intro hz
    by_contra hn
    have hu := (ZMod.isUnit_prime_iff_not_dvd hp).mpr hn
    exact (hu.map χ).ne_zero hz
  · intro hd
    apply χ.map_nonunit
    simpa only [ZMod.isUnit_prime_iff_not_dvd hp, not_not] using hd

theorem discarded_eq_small_negative {q H : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (hH : 2 ≤ H) :
    discardedNegativePrimes χ S H = (valuePrimes χ S (-1)).filter (fun p => p ≤ H) := by
  classical
  ext p
  simp only [discardedNegativePrimes, Finset.mem_filter]
  constructor
  · rintro ⟨hp, hd⟩
    refine ⟨hp, ?_⟩
    by_contra hn
    have hp' := Finset.mem_filter.mp hp
    exact hd ⟨by omega, negative_large_prime_not_dvd_two_mul χ (hS p hp'.1)
      hH (by omega) hp'.2⟩
  · rintro ⟨hp, hs⟩
    exact ⟨hp, fun h => (Nat.not_lt_of_ge hs) h.1⟩

end SiegelZeros.W07
end
end OAI

namespace OAI

section

namespace SiegelZeros.W07
open scoped BigOperators

theorem primeWeight_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ primeWeight p := by
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)) (Nat.cast_nonneg p)

theorem primeWeight_le_log {p : ℕ} (hp : p.Prime) : primeWeight p ≤ Real.log p := by
  exact div_le_self (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
    (by exact_mod_cast hp.one_lt.le)

theorem ramified_prime_mass_le_log {q : ℕ} (hq : 0 < q) :
    primeMass q.primeFactors ≤ Real.log q := by
  calc
    primeMass q.primeFactors ≤ ∑ p ∈ q.primeFactors, Real.log (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      exact primeWeight_le_log (Nat.prime_of_mem_primeFactors hp)
    _ = Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) := by
      symm
      apply Real.log_prod
      intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    _ ≤ Real.log q := by
      apply Real.log_le_log
      · apply Finset.prod_pos
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      · rw [← Nat.cast_prod]
        exact_mod_cast Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)

theorem zero_value_mass_le_log {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hq : 0 < q) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    primeMass (valuePrimes χ S 0) ≤ Real.log q := by
  classical
  apply le_trans _ (ramified_prime_mass_le_log hq)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hs, hz⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hS p hs, (prime_value_zero_iff_dvd χ (hS p hs)).mp hz,
      Nat.ne_of_gt hq⟩
  · intro p hp hn
    exact primeWeight_nonneg (Nat.prime_of_mem_primeFactors hp)

noncomputable def smallPrimeMass (H : ℕ) : ℝ :=
  primeMass ((Finset.range (H + 1)).filter Nat.Prime)

theorem discarded_mass_le_smallPrimeMass {q H : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (hH : 2 ≤ H) :
    primeMass (discardedNegativePrimes χ S H) ≤ smallPrimeMass H := by
  classical
  rw [discarded_eq_small_negative χ S hS hH]
  unfold smallPrimeMass primeMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hv, hsmall⟩ := Finset.mem_filter.mp hp
    obtain ⟨hs, _⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hS p hs⟩
  · intro p hp hn
    exact primeWeight_nonneg (Finset.mem_filter.mp hp).2

theorem good_mass_from_primebias_mertens {q H : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsQuadratic) (hq : 0 < q) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hH : 2 ≤ H) (logX delta C Bm : ℝ)
    (mertens : logX - Bm ≤ primeMass S)
    (primebias : primeMass (valuePrimes χ S 1) ≤
      C * Real.log q + C * delta * logX ^ 2 / Real.log q) :
    logX - (C + 1) * Real.log q - C * delta * logX ^ 2 / Real.log q -
      (Bm + smallPrimeMass H) ≤ primeMass (goodPrimes χ S H) := by
  have h := good_mass_lower_bound χ hχ S H logX (Real.log q) delta C Bm
    (Real.log q) (smallPrimeMass H) mertens primebias
    (zero_value_mass_le_log χ hq S hS) (discarded_mass_le_smallPrimeMass χ S hS hH)
  linarith

end SiegelZeros.W07

end

end OAI

namespace OAI

namespace SiegelZeros

section

namespace WeightedTorusJets.W05

theorem primeTermComparison {X n : ℝ} (hX : 1 < X) (hn : 0 < n) (hnX : n ≤ X) :
    Real.exp (-1) / n ≤ n ^ (-(1 + 1 / Real.log X)) := by
  have hlogX : 0 < Real.log X := Real.log_pos hX
  have hratio : Real.log n / Real.log X ≤ 1 :=
    (div_le_one hlogX).2 (Real.log_le_log hn hnX)
  rw [Real.rpow_def_of_pos hn]
  calc
    Real.exp (-1) / n = Real.exp (-1 - Real.log n) := by
      rw [Real.exp_sub, Real.exp_log hn]
    _ ≤ Real.exp (Real.log n * -(1 + 1 / Real.log X)) := by
      apply Real.exp_le_exp.mpr
      have heq : Real.log n * -(1 + 1 / Real.log X) =
          -Real.log n - Real.log n / Real.log X := by ring
      rw [heq]
      linarith

noncomputable def eulerTerm (χ : ℕ → ℝ) (s : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * (1 + χ n) * (n : ℝ) ^ (-s)

theorem eulerTerm_nonneg {χ : ℕ → ℝ} {s : ℝ} {n : ℕ} (hχ : -1 ≤ χ n) :
    0 ≤ eulerTerm χ s n := by
  unfold eulerTerm
  exact mul_nonneg
    (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by linarith))
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem finite_prime_restriction {χ : ℕ → ℝ} {X : ℝ} (hX : 1 < X)
    (P S : Finset ℕ) (hPS : P ⊆ S)
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ X ∧ χ p = 1)
    (hχ : ∀ n ∈ S, -1 ≤ χ n) :
    2 * Real.exp (-1) * (∑ p ∈ P, Real.log p / p) ≤
      ∑ n ∈ S, eulerTerm χ (1 + 1 / Real.log X) n := by
  calc
    2 * Real.exp (-1) * (∑ p ∈ P, Real.log p / p) =
        ∑ p ∈ P, 2 * Real.exp (-1) * (Real.log p / p) := by
      rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ P, eulerTerm χ (1 + 1 / Real.log X) p := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpp, hpX, hpχ⟩ := hP p hp
      have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hpp.pos
      have hterm := mul_le_mul_of_nonneg_left (primeTermComparison hX hp0 hpX)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.log_natCast_nonneg p))
      simp only [eulerTerm, ArithmeticFunction.vonMangoldt_apply_prime hpp, hpχ]
      convert! hterm using 1 <;> ring
    _ ≤ ∑ n ∈ S, eulerTerm χ (1 + 1 / Real.log X) n :=
      Finset.sum_le_sum_of_subset_of_nonneg hPS
        (fun n hn _ => eulerTerm_nonneg (hχ n hn))

theorem infinite_prime_restriction {χ : ℕ → ℝ} {X : ℝ} (hX : 1 < X)
    (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ X ∧ χ p = 1)
    (hχ : ∀ n, -1 ≤ χ n)
    (hsum : Summable (eulerTerm χ (1 + 1 / Real.log X))) :
    2 * Real.exp (-1) * (∑ p ∈ P, Real.log p / p) ≤
      ∑' n, eulerTerm χ (1 + 1 / Real.log X) n := by
  apply (finite_prime_restriction hX P P (fun _ h => h) hP (fun n _ => hχ n)).trans
  exact hsum.sum_le_tsum P (fun n _ => eulerTerm_nonneg (hχ n))

end WeightedTorusJets.W05

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

section

namespace WeightedTorusJets.W05

theorem twisted_mangoldt_eq_logDerivative {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      -deriv χ.LFunction s / χ.LFunction s := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
  exact DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs

theorem combined_mangoldt_summable {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) +
      χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  change LSeriesSummable
    ((fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) +
      (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ))) s
  apply LSeriesSummable.add
  · exact ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  · exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs

theorem combined_mangoldt_eq_logDerivatives {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) +
      χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      -deriv riemannZeta s / riemannZeta s +
      -deriv χ.LFunction s / χ.LFunction s := by
  calc
    _ = LSeries (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) s +
        LSeries (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
      exact LSeries_add
        (f := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))
        (g := fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ))
        (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)
        (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs)
    _ = _ := congrArg₂ (fun x y : ℂ => x + y)
      (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs)
      (twisted_mangoldt_eq_logDerivative χ hs)

end WeightedTorusJets.W05

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

section

namespace WeightedTorusJets.W05

theorem eulerTerm_ofReal_eq {q : ℕ} (χ : DirichletCharacter ℂ q)
    (c : ℕ → ℝ) (hc : ∀ n : ℕ, χ n = (c n : ℂ)) (s : ℝ) (n : ℕ) :
    (eulerTerm c s n : ℂ) =
      LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) +
        χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (s : ℂ) n := by
  rw [LSeries.term_def₀ (by simp)]
  simp only [eulerTerm, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg n),
    Complex.ofReal_natCast, Complex.ofReal_neg, hc n]
  ring

theorem real_eulerTerm_summable {q : ℕ} (χ : DirichletCharacter ℂ q)
    (c : ℕ → ℝ) (hc : ∀ n : ℕ, χ n = (c n : ℂ)) {s : ℝ} (hs : 1 < s) :
    Summable (eulerTerm c s) := by
  apply Complex.summable_ofReal.mp
  have h := combined_mangoldt_summable χ (s := (s : ℂ)) (by simpa using hs)
  exact Summable.congr h (fun n : ℕ => (eulerTerm_ofReal_eq χ c hc s n).symm)

theorem actual_character_prime_restriction {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (c : ℕ → ℝ)
    (hc : ∀ n : ℕ, χ n = (c n : ℂ)) {X : ℝ} (hX : 1 < X)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ X ∧ c p = 1) :
    2 * Real.exp (-1) * (∑ p ∈ P, Real.log p / p) ≤
      ∑' n, eulerTerm c (1 + 1 / Real.log X) n := by
  apply infinite_prime_restriction hX P hP
  · intro n
    have hnorm := χ.norm_le_one (n : ZMod q)
    rw [hc n, Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact (abs_le.mp hnorm).1
  · apply real_eulerTerm_summable χ c hc
    exact lt_add_of_pos_right 1 (one_div_pos.mpr (Real.log_pos hX))

theorem real_eulerSum_eq_logDerivatives {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (c : ℕ → ℝ) (hc : ∀ n : ℕ, χ n = (c n : ℂ)) {s : ℝ} (hs : 1 < s) :
    (∑' n, eulerTerm c s n) =
      (-deriv riemannZeta (s : ℂ) / riemannZeta (s : ℂ) +
        -deriv χ.LFunction (s : ℂ) / χ.LFunction (s : ℂ)).re := by
  have heq : Complex.ofReal (∑' n, eulerTerm c s n) =
      -deriv riemannZeta (s : ℂ) / riemannZeta (s : ℂ) +
        -deriv χ.LFunction (s : ℂ) / χ.LFunction (s : ℂ) := by
    calc
      _ = ∑' n, (eulerTerm c s n : ℂ) := Complex.ofReal_tsum _
      _ = LSeries (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) +
          χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (s : ℂ) :=
        tsum_congr (fun n : ℕ => eulerTerm_ofReal_eq χ c hc s n)
      _ = _ := combined_mangoldt_eq_logDerivatives χ (by simpa using hs)
  exact congrArg Complex.re heq

theorem prime_mass_le_logDerivatives {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (c : ℕ → ℝ)
    (hc : ∀ n : ℕ, χ n = (c n : ℂ)) {X : ℝ} (hX : 1 < X)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ X ∧ c p = 1) :
    2 * Real.exp (-1) * (∑ p ∈ P, Real.log p / p) ≤
      (-deriv riemannZeta ((1 + 1 / Real.log X : ℝ) : ℂ) /
        riemannZeta ((1 + 1 / Real.log X : ℝ) : ℂ) +
        -deriv χ.LFunction ((1 + 1 / Real.log X : ℝ) : ℂ) /
        χ.LFunction ((1 + 1 / Real.log X : ℝ) : ℂ)).re := by
  rw [← real_eulerSum_eq_logDerivatives χ c hc
    (lt_add_of_pos_right 1 (one_div_pos.mpr (Real.log_pos hX)))]
  exact actual_character_prime_restriction χ c hc hX P hP

theorem real_character_prime_mass_le_logDerivatives {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hreal : ∀ a : ZMod q, (χ a).im = 0)
    {X : ℝ} (hX : 1 < X) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ X ∧ χ p = 1) :
    2 * Real.exp (-1) * (∑ p ∈ P, Real.log p / p) ≤
      (-deriv riemannZeta ((1 + 1 / Real.log X : ℝ) : ℂ) /
        riemannZeta ((1 + 1 / Real.log X : ℝ) : ℂ) +
        -deriv χ.LFunction ((1 + 1 / Real.log X : ℝ) : ℂ) /
        χ.LFunction ((1 + 1 / Real.log X : ℝ) : ℂ)).re := by
  have hc : ∀ n : ℕ, χ n = ((χ n).re : ℂ) := by
    intro n
    apply Complex.ext
    · rfl
    · simpa using hreal (n : ZMod q)
  apply prime_mass_le_logDerivatives χ (fun n : ℕ => (χ n).re) hc hX P
  intro p hp
  obtain ⟨hpp, hpX, hpχ⟩ := hP p hp
  exact ⟨hpp, hpX, by simp [hpχ]⟩

end WeightedTorusJets.W05

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

section

namespace WeightedTorusJets.W04

theorem logarithmic_parameter_range (X : ℝ) (hX : 3 ≤ X) :
    1 < 1 + 1 / Real.log X ∧ 1 + 1 / Real.log X ≤ 2 := by
  have hXp : 0 < X := by linarith
  have hlog1 : 1 < Real.log X :=
    (Real.lt_log_iff_exp_lt hXp).2 (Real.exp_one_lt_three.trans_le hX)
  have hlog : 0 < Real.log X := by linarith
  have hinvpos : 0 < 1 / Real.log X := one_div_pos.mpr hlog
  have hinvle : 1 / Real.log X ≤ 1 :=
    (div_le_iff₀ hlog).2 (by linarith)
  constructor <;> linarith

theorem reciprocal_gap (t d : ℝ) (ht : 0 < t) (hd : 0 ≤ d) :
    1 / t - 1 / (t + d) = d / (t * (t + d)) := by
  have htd : t + d ≠ 0 := ne_of_gt (by linarith)
  field_simp [ne_of_gt ht, htd]
  ring

theorem reciprocal_gap_le (t d : ℝ) (ht : 0 < t) (hd : 0 ≤ d) :
    1 / t - 1 / (t + d) ≤ d / t ^ 2 := by
  rw [reciprocal_gap t d ht hd]
  apply div_le_div_of_nonneg_left hd (sq_pos_of_pos ht)
  nlinarith [mul_nonneg (le_of_lt ht) hd]

theorem logarithmic_reciprocal_gap_le (X β : ℝ) (hX : 1 < X) (hβ : β ≤ 1) :
    1 / ((1 + 1 / Real.log X) - 1) -
        1 / ((1 + 1 / Real.log X) - β) ≤
      (1 - β) * (Real.log X) ^ 2 := by
  have hlog : 0 < Real.log X := Real.log_pos hX
  have h := reciprocal_gap_le (1 / Real.log X) (1 - β)
    (one_div_pos.mpr hlog) (sub_nonneg.mpr hβ)
  have heq : (1 + 1 / Real.log X) - β = 1 / Real.log X + (1 - β) := by ring
  rw [heq]
  simpa [div_pow, div_div] using h

theorem delta_substitution (q X β : ℝ) (hq : 1 < q) :
    (1 - β) * Real.log X ^ 2 =
      ((1 - β) * Real.log q) * Real.log X ^ 2 / Real.log q := by
  have hlog : Real.log q ≠ 0 := ne_of_gt (Real.log_pos hq)
  field_simp [hlog]

end WeightedTorusJets.W04

end

section

noncomputable section
open scoped BigOperators Classical
namespace WeightedTorusJets.W63

def parity {q : ℕ} (χ : DirichletCharacter ℂ q) : ℕ :=
  if χ.Even then 0 else 1

theorem parity_cases {q : ℕ} (χ : DirichletCharacter ℂ q) :
    parity χ = 0 ∨ parity χ = 1 := by
  unfold parity
  split_ifs <;> simp

def HadamardExpansionAt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (β s : ℝ) : Prop :=
  ∃ (ι : Type) (ρ : ι → ℂ),
    (∀ i, χ.LFunction (ρ i) = 0) ∧
    Summable (fun i => (((s : ℂ) - ρ i)⁻¹).re) ∧
    (∃ i, ρ i = (β : ℂ)) ∧
    (-deriv χ.LFunction (s : ℂ) / χ.LFunction (s : ℂ)).re =
      (1 / 2 : ℝ) * Real.log ((q : ℝ) / Real.pi) +
      (1 / 2 : ℝ) *
        (SiegelZerosAwei.W52.gammaLogDerivative
          (((s + (parity χ : ℝ)) / 2 : ℝ) : ℂ)).re -
      ∑' i, (((s : ℂ) - ρ i)⁻¹).re

theorem L_logDerivative_upper_of_hadamard {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hnp : χ ≠ 1) {s β : ℝ} (hs : 1 < s)
    (hhad : HadamardExpansionAt χ β s) :
    (-deriv χ.LFunction (s : ℂ) / χ.LFunction (s : ℂ)).re ≤
      (1 / 2 : ℝ) * Real.log ((q : ℝ) / Real.pi) +
      (1 / 2 : ℝ) *
        (SiegelZerosAwei.W52.gammaLogDerivative
          (((s + (parity χ : ℝ)) / 2 : ℝ) : ℂ)).re - 1 / (s - β) := by
  obtain ⟨ι, ρ, hzeros, hsum, ⟨iβ, hiβ⟩, heq⟩ := hhad
  have hz := SiegelZerosAwei.W03.retain_real_zero χ hnp ρ hzeros hs iβ hiβ hsum
  rw [heq]
  simpa only [one_div] using sub_le_sub_left hz _

theorem exists_logDerivative_upper_of_hadamard :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ β s : ℝ, 1 < s → s ≤ 2 → HadamardExpansionAt χ β s →
      (-deriv riemannZeta (s : ℂ) / riemannZeta (s : ℂ) +
        -deriv χ.LFunction (s : ℂ) / χ.LFunction (s : ℂ)).re ≤
      C * Real.log q + (1 / (s - 1) - 1 / (s - β)) := by
  obtain ⟨CZ, hCZ, hzeta⟩ := Awei.W53.zeta_logDerivative_re_upper
  obtain ⟨CG, hCG, hgamma⟩ := SiegelZerosAwei.W52.exists_uniform_parity_gamma_bound
  refine ⟨CZ + CG + 1, by linarith, ?_⟩
  intro q _ hq χ hnp β s hs hs2 hhad
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hlog : 1 ≤ Real.log (q : ℝ) := by
    have := (Real.lt_log_iff_exp_lt hqpos).2 (Real.exp_one_lt_three.trans_le hq3)
    linarith
  have hlogpi : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.two_le_pi])
  have hconductor : Real.log ((q : ℝ) / Real.pi) ≤ Real.log q := by
    rw [Real.log_div (ne_of_gt hqpos) (ne_of_gt Real.pi_pos)]
    linarith
  have hg := hgamma s (parity χ) hs hs2 (parity_cases χ)
  have hgre : (SiegelZerosAwei.W52.gammaLogDerivative
      (((s + (parity χ : ℝ)) / 2 : ℝ) : ℂ)).re ≤ CG := by
    exact (Complex.re_le_norm _).trans hg
  have hl := L_logDerivative_upper_of_hadamard χ hnp hs hhad
  have hz := hzeta s hs hs2
  have hprod : 0 ≤ (CZ + CG) * (Real.log (q : ℝ) - 1) :=
    mul_nonneg (by linarith) (by linarith)
  simp only [Complex.add_re]
  nlinarith

theorem exists_scaled_prime_bias_of_hadamard :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      (∀ a : ZMod q, (χ a).im = 0) → ∀ β X : ℝ, β ≤ 1 → 3 ≤ X →
      HadamardExpansionAt χ β (1 + 1 / Real.log X) →
      2 * Real.exp (-1) * SiegelZeros.W07.primeMass
        (SiegelZeros.W07.valuePrimes χ (SiegelZeros.W08.primesUpTo X) 1) ≤
      C * Real.log q + (1 - β) * Real.log X ^ 2 := by
  obtain ⟨C, hC, hupper⟩ := exists_logDerivative_upper_of_hadamard
  refine ⟨C, hC, ?_⟩
  intro q _ hq χ hnp hreal β X hβ hX hhad
  have hX1 : 1 < X := by linarith
  have hrange := W04.logarithmic_parameter_range X hX
  have hu := hupper q hq χ hnp β (1 + 1 / Real.log X) hrange.1 hrange.2 hhad
  have hl := W05.real_character_prime_mass_le_logDerivatives χ hreal hX1
    (SiegelZeros.W07.valuePrimes χ (SiegelZeros.W08.primesUpTo X) 1) (by
      intro p hp
      obtain ⟨hpS, hpχ⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpI, hprime⟩ := Finset.mem_filter.mp hpS
      refine ⟨hprime, ?_, hpχ⟩
      exact (Nat.cast_le.mpr (Finset.mem_Ioc.mp hpI).2).trans
        (Nat.floor_le (by linarith)))
  have hgap := W04.logarithmic_reciprocal_gap_le X β hX1 hβ
  dsimp only [SiegelZeros.W07.primeMass, SiegelZeros.W07.primeWeight]
  linarith

theorem exists_prime_bias_of_hadamard :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      (∀ a : ZMod q, (χ a).im = 0) → ∀ β X : ℝ, β ≤ 1 → 3 ≤ X →
      HadamardExpansionAt χ β (1 + 1 / Real.log X) →
      SiegelZeros.W07.primeMass
        (SiegelZeros.W07.valuePrimes χ (SiegelZeros.W08.primesUpTo X) 1) ≤
      C * Real.log q + C * (1 - β) * Real.log X ^ 2 := by
  obtain ⟨K, hK, hscaled⟩ := exists_scaled_prime_bias_of_hadamard
  have ha : 0 < 2 * Real.exp (-1) := mul_pos (by norm_num) (Real.exp_pos _)
  refine ⟨K / (2 * Real.exp (-1)), div_pos (by linarith) ha, ?_⟩
  intro q _ hq χ hnp hreal β X hβ hX hhad
  have h := hscaled q hq χ hnp hreal β X hβ hX hhad
  have herror : 0 ≤ (1 - β) * Real.log X ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hmore : (1 - β) * Real.log X ^ 2 ≤ K * ((1 - β) * Real.log X ^ 2) := by
    nlinarith
  calc
    _ ≤ (K * Real.log q + K * ((1 - β) * Real.log X ^ 2)) /
        (2 * Real.exp (-1)) := (le_div_iff₀ ha).mpr (by nlinarith)
    _ = _ := by ring

end WeightedTorusJets.W63

end

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

section

namespace SiegelZerosAwei.W03

noncomputable def genusOneFactor (ρ z : ℂ) : ℂ :=
  (1 - z / ρ) * Complex.exp (z / ρ)

theorem differentiable_genusOneFactor (ρ : ℂ) :
    Differentiable ℂ (genusOneFactor ρ) := by
  unfold genusOneFactor
  fun_prop

theorem genusOneFactor_ne_zero {ρ z : ℂ} (hρ : ρ ≠ 0) (hz : z ≠ ρ) :
    genusOneFactor ρ z ≠ 0 := by
  apply mul_ne_zero _ (Complex.exp_ne_zero _)
  intro h
  apply hz
  exact (div_eq_one_iff_eq hρ).mp (sub_eq_zero.mp h).symm

theorem logDeriv_genusOneFactor {ρ z : ℂ} (hρ : ρ ≠ 0) (hz : z ≠ ρ) :
    logDeriv (genusOneFactor ρ) z = (z - ρ)⁻¹ + ρ⁻¹ := by
  have hd₁ : HasDerivAt (fun w : ℂ => 1 - w / ρ) (-1 / ρ) z := by
    convert! (hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_id z).div_const ρ) using 1
    simp [div_eq_mul_inv]
  have hd₂ : HasDerivAt (fun w : ℂ => Complex.exp (w / ρ))
      (Complex.exp (z / ρ) * (1 / ρ)) z := by
    simpa only [id_eq] using ((hasDerivAt_id z).div_const ρ).cexp
  have hlin : 1 - z / ρ ≠ 0 := by
    intro h
    apply hz
    exact (div_eq_one_iff_eq hρ).mp (sub_eq_zero.mp h).symm
  unfold genusOneFactor
  rw [logDeriv_mul (f := fun w : ℂ => 1 - w / ρ)
    (g := fun w : ℂ => Complex.exp (w / ρ)) z hlin (Complex.exp_ne_zero (z / ρ))
    hd₁.differentiableAt hd₂.differentiableAt]
  rw [logDeriv_apply, logDeriv_apply, hd₁.deriv, hd₂.deriv]
  field_simp [hρ, hlin, sub_ne_zero.mpr hz, Complex.exp_ne_zero]
  ring

end SiegelZerosAwei.W03

end

section

namespace SiegelZerosAwei.W03

theorem regularized_reciprocal_eq {ρ z : ℂ} (hρ : ρ ≠ 0) (hz : z ≠ ρ) :
    (z - ρ)⁻¹ + ρ⁻¹ = z / ((z - ρ) * ρ) := by
  field_simp [hρ, sub_ne_zero.mpr hz]
  ring

theorem norm_regularized_reciprocal_le {ρ z : ℂ}
    (hρ : ρ ≠ 0) (hz : z ≠ ρ) (hfar : 2 * ‖z‖ ≤ ‖ρ‖) :
    ‖(z - ρ)⁻¹ + ρ⁻¹‖ ≤ 2 * ‖z‖ / ‖ρ‖ ^ 2 := by
  have hρpos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have hdist : ‖ρ‖ / 2 ≤ ‖z - ρ‖ := by
    have hn := norm_sub_norm_le ρ z
    rw [norm_sub_rev ρ z] at hn
    linarith
  have hden : ‖ρ‖ ^ 2 / 2 ≤ ‖z - ρ‖ * ‖ρ‖ := by
    nlinarith [mul_le_mul_of_nonneg_right hdist hρpos.le]
  rw [regularized_reciprocal_eq hρ hz, norm_div, norm_mul]
  calc
    ‖z‖ / (‖z - ρ‖ * ‖ρ‖) ≤ ‖z‖ / (‖ρ‖ ^ 2 / 2) :=
      div_le_div_of_nonneg_left (norm_nonneg z) (by positivity) hden
    _ = 2 * ‖z‖ / ‖ρ‖ ^ 2 := by ring

end SiegelZerosAwei.W03

end

section

namespace SiegelZerosAwei.W03

theorem norm_primaryFactor_sub_one_le {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖(1 - x) * Complex.exp x - 1‖ ≤ 3 * ‖x‖ ^ 2 := by
  calc
    ‖(1 - x) * Complex.exp x - 1‖ =
        ‖(Complex.exp x - 1 - x) - x * (Complex.exp x - 1)‖ := by
      congr 1
      ring
    _ ≤ ‖Complex.exp x - 1 - x‖ + ‖x * (Complex.exp x - 1)‖ := norm_sub_le _ _
    _ ≤ ‖x‖ ^ 2 + ‖x‖ * (2 * ‖x‖) := by
      rw [norm_mul]
      exact add_le_add (Complex.norm_exp_sub_one_sub_id_le hx)
        (mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hx) (norm_nonneg x))
    _ = _ := by ring

theorem norm_genusOneFactor_sub_one_le {ρ z : ℂ} {R : ℝ}
    (_hR : 0 ≤ R) (hρ : ρ ≠ 0) (hz : ‖z‖ ≤ R) (hfar : R ≤ ‖ρ‖) :
    ‖genusOneFactor ρ z - 1‖ ≤ (3 * R ^ 2) * (1 / ‖ρ‖ ^ 2) := by
  have hρpos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have hquot : ‖z / ρ‖ ≤ 1 := by
    rw [norm_div, div_le_one hρpos]
    exact hz.trans hfar
  calc
    ‖genusOneFactor ρ z - 1‖ ≤ 3 * ‖z / ρ‖ ^ 2 := norm_primaryFactor_sub_one_le hquot
    _ ≤ 3 * (R / ‖ρ‖) ^ 2 := by
      rw [norm_div]
      gcongr
    _ = _ := by ring

theorem multipliableLocallyUniformlyOn_genusOne {ι : Type*} (ρ : ι → ℂ)
    (hρ : ∀ i, ρ i ≠ 0) (hsquare : Summable (fun i => 1 / ‖ρ i‖ ^ 2))
    {R : ℝ} (hR : 0 < R)
    (hfar : ∀ᶠ i in Filter.cofinite, R ≤ ‖ρ i‖) :
    MultipliableLocallyUniformlyOn (fun i => genusOneFactor (ρ i)) (Metric.ball 0 R) := by
  have hmajorant := hsquare.mul_left (3 * R ^ 2)
  have hbound : ∀ᶠ i in Filter.cofinite,
      ∀ z ∈ Metric.ball (0 : ℂ) R,
        ‖genusOneFactor (ρ i) z - 1‖ ≤ (3 * R ^ 2) * (1 / ‖ρ i‖ ^ 2) := by
    filter_upwards [hfar] with i hi z hz
    apply norm_genusOneFactor_sub_one_le hR.le (hρ i) _ hi
    exact le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  have hcts : ∀ i, ContinuousOn (fun z => genusOneFactor (ρ i) z - 1) (Metric.ball 0 R) := by
    intro i
    exact ((differentiable_genusOneFactor (ρ i)).continuous.sub continuous_const).continuousOn
  simpa using
    Summable.multipliableLocallyUniformlyOn_one_add Metric.isOpen_ball hmajorant hbound hcts

theorem summable_norm_genusOneFactor_sub_one {ι : Type*} (ρ : ι → ℂ)
    (hρ : ∀ i, ρ i ≠ 0) (hsquare : Summable (fun i => 1 / ‖ρ i‖ ^ 2))
    {z : ℂ} (hfar : ∀ᶠ i in Filter.cofinite, ‖z‖ ≤ ‖ρ i‖) :
    Summable (fun i => ‖genusOneFactor (ρ i) z - 1‖) := by
  apply (hsquare.mul_left (3 * ‖z‖ ^ 2)).of_norm_bounded_eventually
  filter_upwards [hfar] with i hi
  simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
    norm_genusOneFactor_sub_one_le (norm_nonneg z) (hρ i) le_rfl hi

theorem genusOneProduct_ne_zero {ι : Type*} (ρ : ι → ℂ)
    (hρ : ∀ i, ρ i ≠ 0) (hsquare : Summable (fun i => 1 / ‖ρ i‖ ^ 2))
    {z : ℂ} (hz : ∀ i, z ≠ ρ i)
    (hfar : ∀ᶠ i in Filter.cofinite, ‖z‖ ≤ ‖ρ i‖) :
    (∏' i, genusOneFactor (ρ i) z) ≠ 0 := by
  have hn : ∀ i, 1 + (genusOneFactor (ρ i) z - 1) ≠ 0 := by
    intro i
    simpa using genusOneFactor_ne_zero (hρ i) (hz i)
  simpa using tprod_one_add_ne_zero_of_summable hn
    (summable_norm_genusOneFactor_sub_one ρ hρ hsquare hfar)

end SiegelZerosAwei.W03

end

section

namespace SiegelZerosAwei.W03

theorem reciprocal_re_bounds {ρ : ℂ} (hlo : 0 ≤ ρ.re) (hhi : ρ.re ≤ 1) :
    0 ≤ (ρ⁻¹).re ∧ (ρ⁻¹).re ≤ 1 / ‖ρ‖ ^ 2 := by
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
  exact ⟨div_nonneg hlo (sq_nonneg _),
    div_le_div_of_nonneg_right hhi (sq_nonneg _)⟩

theorem summable_reciprocal_re {ι : Type*} (ρ : ι → ℂ)
    (hstrip : ∀ i, 0 ≤ (ρ i).re ∧ (ρ i).re ≤ 1)
    (hsquare : Summable (fun i => 1 / ‖ρ i‖ ^ 2)) :
    Summable (fun i => ((ρ i)⁻¹).re) :=
  hsquare.of_nonneg_of_le
    (fun i => (reciprocal_re_bounds (hstrip i).1 (hstrip i).2).1)
    (fun i => (reciprocal_re_bounds (hstrip i).1 (hstrip i).2).2)

theorem summable_real_zero_contributions {ι : Type*} (ρ : ι → ℂ) (z : ℂ)
    (hreg : Summable (fun i => (z - ρ i)⁻¹ + (ρ i)⁻¹))
    (hinv : Summable (fun i => ((ρ i)⁻¹).re)) :
    Summable (fun i => ((z - ρ i)⁻¹).re) := by
  have hreal : Summable (fun i => ((z - ρ i)⁻¹ + (ρ i)⁻¹).re) :=
    Complex.reCLM.summable hreg
  simpa only [Complex.add_re, add_sub_cancel_right] using hreal.sub hinv

theorem real_regularized_tsum {ι : Type*} (ρ : ι → ℂ) (z : ℂ)
    (hreg : Summable (fun i => (z - ρ i)⁻¹ + (ρ i)⁻¹))
    (hinv : Summable (fun i => ((ρ i)⁻¹).re)) :
    (∑' i, ((z - ρ i)⁻¹ + (ρ i)⁻¹).re) =
      (∑' i, ((z - ρ i)⁻¹).re) + ∑' i, ((ρ i)⁻¹).re := by
  simp only [Complex.add_re]
  exact (summable_real_zero_contributions ρ z hreg hinv).tsum_add hinv

end SiegelZerosAwei.W03

end

section

namespace SiegelZerosAwei.W03

theorem logDeriv_indexedGenusOneProduct {ι : Type*} (ρ : ι → ℂ)
    (hρ : ∀ i, ρ i ≠ 0) {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hzU : z ∈ U)
    (hz : ∀ i, z ≠ ρ i)
    (hsum : Summable (fun i => (z - ρ i)⁻¹ + (ρ i)⁻¹))
    (hprod : MultipliableLocallyUniformlyOn (fun i => genusOneFactor (ρ i)) U)
    (hprod_ne : (∏' i, genusOneFactor (ρ i) z) ≠ 0) :
    logDeriv (fun w => ∏' i, genusOneFactor (ρ i) w) z =
      ∑' i, ((z - ρ i)⁻¹ + (ρ i)⁻¹) := by
  have hid : (fun i => logDeriv (genusOneFactor (ρ i)) z) =
      (fun i => (z - ρ i)⁻¹ + (ρ i)⁻¹) := by
    funext i
    exact logDeriv_genusOneFactor (hρ i) (hz i)
  rw [← hid]
  apply logDeriv_tprod_eq_tsum hU hzU
  · exact fun i => genusOneFactor_ne_zero (hρ i) (hz i)
  · exact fun i => (differentiable_genusOneFactor (ρ i)).differentiableOn
  · rwa [hid]
  · exact hprod
  · exact hprod_ne

end SiegelZerosAwei.W03

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

section

noncomputable section
namespace WeightedTorusJets.W04

theorem summable_dyadic_shell_majorant (C : ℝ) :
    Summable (fun k : ℕ => 2 * C * ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ k) := by
  have hlinear : Summable (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (r := (1 / 2 : ℝ)) (by norm_num)
  have hconstant := summable_geometric_two.mul_left (2 : ℝ)
  convert! (hlinear.add hconstant).mul_left (2 * C) using 1
  ext k
  ring

theorem summable_inv_norm_sq_of_dyadic_count
    {ι : Type*} (ρ : ι → ℂ) (C : ℝ)
    (hfinite : ∀ R : ℝ, {i | ‖ρ i‖ ≤ R}.Finite)
    (hcount : ∀ k : ℕ,
      ({i | ‖ρ i‖ ≤ (2 : ℝ) ^ k}.ncard : ℝ) ≤
        C * ((k : ℝ) + 1) * (2 : ℝ) ^ k) :
    Summable (fun i => 1 / ‖ρ i‖ ^ 2) := by
  classical
  have hex (i : ι) : ∃ k : ℕ, ‖ρ i‖ ≤ (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := exists_nat_gt ‖ρ i‖
    refine ⟨k, hk.le.trans ?_⟩
    exact_mod_cast (show k < 2 ^ k from Nat.lt_two_pow_self).le
  let level (i : ι) : ℕ := Nat.find (hex i)
  let shell (k : ℕ) : Set ι := {i | level i = k}
  have hupper (k : ℕ) : shell k ⊆ {i | ‖ρ i‖ ≤ (2 : ℝ) ^ k} := by
    intro i hi
    have h := Nat.find_spec (hex i)
    change level i = k at hi
    change ‖ρ i‖ ≤ (2 : ℝ) ^ level i at h
    simpa [hi] using h
  have hfin (k : ℕ) : (shell k).Finite :=
    (hfinite ((2 : ℝ) ^ k)).subset (hupper k)
  let (k : ℕ) : Fintype (shell k) := (hfin k).fintype
  have hpartition : ∀ i : ι, ∃! k : ℕ, i ∈ shell k := by
    intro i
    exact ⟨level i, rfl, fun k hk => hk.symm⟩
  apply (summable_partition (f := fun i => 1 / ‖ρ i‖ ^ 2)
    (fun i => by positivity) hpartition).2
  refine ⟨fun k => (hasSum_fintype _).summable, ?_⟩
  rw [← summable_nat_add_iff 1]
  apply (summable_dyadic_shell_majorant C).of_nonneg_of_le
  · intro k
    exact tsum_nonneg (fun i => by positivity)
  · intro k
    have hnorm (i : shell (k + 1)) : (2 : ℝ) ^ k < ‖ρ i.val‖ := by
      have hi : level i.val = k + 1 := i.property
      apply lt_of_not_ge
      exact Nat.find_min (hex i.val) (by change k < level i.val; omega)
    have hpoint (i : shell (k + 1)) :
        1 / ‖ρ i.val‖ ^ 2 ≤ 1 / ((2 : ℝ) ^ k) ^ 2 := by
      apply div_le_div_of_nonneg_left (by norm_num)
        (sq_pos_of_pos (by positivity))
      exact pow_le_pow_left₀ (by positivity) (hnorm i).le 2
    have hcard : ((shell (k + 1)).ncard : ℝ) ≤
        C * ((k : ℝ) + 2) * (2 : ℝ) ^ (k + 1) := by
      have hsub := Set.ncard_le_ncard (hupper (k + 1))
        (hfinite ((2 : ℝ) ^ (k + 1)))
      have hc := hcount (k + 1)
      have hcast : ((shell (k + 1)).ncard : ℝ) ≤
          ({i | ‖ρ i‖ ≤ (2 : ℝ) ^ (k + 1)}.ncard : ℝ) := by
        exact_mod_cast hsub
      push_cast at hc
      linarith
    calc
      (∑' i : shell (k + 1), 1 / ‖ρ i.val‖ ^ 2) =
          ∑ i : shell (k + 1), 1 / ‖ρ i.val‖ ^ 2 := tsum_fintype _
      _ ≤ ∑ _i : shell (k + 1), 1 / ((2 : ℝ) ^ k) ^ 2 :=
        Finset.sum_le_sum (fun i _ => hpoint i)
      _ = ((shell (k + 1)).ncard : ℝ) / ((2 : ℝ) ^ k) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        ring
      _ ≤ (C * ((k : ℝ) + 2) * (2 : ℝ) ^ (k + 1)) /
          ((2 : ℝ) ^ k) ^ 2 :=
        div_le_div_of_nonneg_right hcard (by positivity)
      _ = 2 * C * ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ k := by
        rw [div_pow, one_pow, pow_succ]
        field_simp

end WeightedTorusJets.W04

end

end

section

noncomputable section
open scoped BigOperators
open Filter

namespace WeightedTorusJets.W48

private theorem exists_dyadic_bound {ι : Type*} (ρ : ι → ℂ) (K : ℕ) (i : ι) :
    ∃ n : ℕ, ‖ρ i‖ ≤ (2 : ℝ) ^ (K + n + 1) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ‖ρ i‖
  refine ⟨n, hn.le.trans ?_⟩
  have hnat : n ≤ 2 ^ (K + n + 1) :=
    (show n < 2 ^ n from Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact_mod_cast hnat

def dyadicShellIndex {ι : Type*} (ρ : ι → ℂ) (K : ℕ) (i : ι) : ℕ :=
  Nat.find (exists_dyadic_bound ρ K i)

theorem dyadicShell_upper {ι : Type*} (ρ : ι → ℂ) (K : ℕ) (i : ι) :
    ‖ρ i‖ ≤ (2 : ℝ) ^ (K + dyadicShellIndex ρ K i + 1) :=
  Nat.find_spec (exists_dyadic_bound ρ K i)

theorem dyadicShell_lower {ι : Type*} (ρ : ι → ℂ) (K : ℕ) (i : ι)
    (hi : (2 : ℝ) ^ K < ‖ρ i‖) :
    (2 : ℝ) ^ (K + dyadicShellIndex ρ K i) < ‖ρ i‖ := by
  cases hn : dyadicShellIndex ρ K i with
  | zero => simpa only [hn, Nat.add_zero] using hi
  | succ n =>
    have hmin := Nat.find_min (exists_dyadic_bound ρ K i)
      (show n < Nat.find (exists_dyadic_bound ρ K i) by
        change n < dyadicShellIndex ρ K i
        omega)
    simpa only [hn, Nat.succ_eq_add_one, Nat.add_assoc] using lt_of_not_ge hmin

private theorem finite_count_le {ι : Type*} (ρ : ι → ℂ) (C : ℝ)
    (hfinite : ∀ R : ℝ, {i | ‖ρ i‖ ≤ R}.Finite)
    (hcount : ∀ k : ℕ, ({i | ‖ρ i‖ ≤ (2 : ℝ) ^ k}.ncard : ℝ) ≤
      C * ((k : ℝ) + 1) * (2 : ℝ) ^ k)
    (s : Finset ι) (k : ℕ) (hs : ∀ i ∈ s, ‖ρ i‖ ≤ (2 : ℝ) ^ k) :
    (s.card : ℝ) ≤ C * ((k : ℝ) + 1) * (2 : ℝ) ^ k := by
  have hn := Set.ncard_le_ncard (show (s : Set ι) ⊆ {i | ‖ρ i‖ ≤ (2 : ℝ) ^ k}
    from fun i hi => hs i hi) (hfinite _)
  simp only [Set.ncard_coe_finset] at hn
  exact (show (s.card : ℝ) ≤ ({i | ‖ρ i‖ ≤ (2 : ℝ) ^ k}.ncard : ℝ)
    by exact_mod_cast hn).trans (hcount k)

theorem finite_shell_reciprocal_le {ι : Type*} (ρ : ι → ℂ) (C : ℝ)
    (hfinite : ∀ R : ℝ, {i | ‖ρ i‖ ≤ R}.Finite)
    (hcount : ∀ k : ℕ, ({i | ‖ρ i‖ ≤ (2 : ℝ) ^ k}.ncard : ℝ) ≤
      C * ((k : ℝ) + 1) * (2 : ℝ) ^ k)
    (s : Finset ι) (k : ℕ)
    (hlo : ∀ i ∈ s, (2 : ℝ) ^ k ≤ ‖ρ i‖)
    (hhi : ∀ i ∈ s, ‖ρ i‖ ≤ (2 : ℝ) ^ (k + 1)) :
    ∑ i ∈ s, 1 / ‖ρ i‖ ≤ 2 * C * ((k : ℝ) + 2) := by
  have hc := finite_count_le ρ C hfinite hcount s (k + 1) hhi
  push_cast at hc
  simp only [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] at hc
  calc
    _ ≤ ∑ _i ∈ s, 1 / (2 : ℝ) ^ k := Finset.sum_le_sum fun i hi =>
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (hlo i hi)
    _ = (s.card : ℝ) / (2 : ℝ) ^ k := by simp [div_eq_mul_inv]
    _ ≤ (C * ((k : ℝ) + 2) * (2 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ k :=
      div_le_div_of_nonneg_right hc (by positivity)
    _ = _ := by rw [pow_succ]; field_simp

theorem finite_shell_inverse_square_le {ι : Type*} (ρ : ι → ℂ) (C : ℝ)
    (hfinite : ∀ R : ℝ, {i | ‖ρ i‖ ≤ R}.Finite)
    (hcount : ∀ k : ℕ, ({i | ‖ρ i‖ ≤ (2 : ℝ) ^ k}.ncard : ℝ) ≤
      C * ((k : ℝ) + 1) * (2 : ℝ) ^ k)
    (s : Finset ι) (k : ℕ)
    (hlo : ∀ i ∈ s, (2 : ℝ) ^ k ≤ ‖ρ i‖)
    (hhi : ∀ i ∈ s, ‖ρ i‖ ≤ (2 : ℝ) ^ (k + 1)) :
    ∑ i ∈ s, 1 / ‖ρ i‖ ^ 2 ≤ 2 * C * ((k : ℝ) + 2) / (2 : ℝ) ^ k := by
  have hc := finite_count_le ρ C hfinite hcount s (k + 1) hhi
  push_cast at hc
  simp only [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] at hc
  calc
    _ ≤ ∑ _i ∈ s, 1 / ((2 : ℝ) ^ k) ^ 2 := Finset.sum_le_sum fun i hi =>
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) (hlo i hi) 2)
    _ = (s.card : ℝ) / ((2 : ℝ) ^ k) ^ 2 := by simp [div_eq_mul_inv]
    _ ≤ (C * ((k : ℝ) + 2) * (2 : ℝ) ^ (k + 1)) / ((2 : ℝ) ^ k) ^ 2 :=
      div_le_div_of_nonneg_right hc (by positivity)
    _ = _ := by rw [pow_succ]; field_simp

theorem dyadic_tail_majorant_hasSum (C : ℝ) (K : ℕ) :
    HasSum (fun n : ℕ => 2 * C * ((K + n : ℕ) + 2 : ℝ) /
      (2 : ℝ) ^ (K + n)) (4 * C * ((K : ℝ) + 3) / (2 : ℝ) ^ K) := by
  have hg : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 :=
    hasSum_geometric_two
  have hn : HasSum (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n) 2 := by
    convert! hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) using 1
    norm_num
  convert! ((hg.mul_left ((K : ℝ) + 2)).add hn).mul_left
    (2 * C / (2 : ℝ) ^ K) using 1
  · ext n
    push_cast
    rw [pow_add, div_pow, one_pow]
    field_simp
    ring
  · ring

theorem finite_tail_inverse_square_le {ι : Type*} (ρ : ι → ℂ) (C : ℝ)
    (hC : 0 ≤ C)
    (hfinite : ∀ R : ℝ, {i | ‖ρ i‖ ≤ R}.Finite)
    (hcount : ∀ k : ℕ, ({i | ‖ρ i‖ ≤ (2 : ℝ) ^ k}.ncard : ℝ) ≤
      C * ((k : ℝ) + 1) * (2 : ℝ) ^ k)
    (s : Finset ι) (K : ℕ) (hs : ∀ i ∈ s, (2 : ℝ) ^ K < ‖ρ i‖) :
    ∑ i ∈ s, 1 / ‖ρ i‖ ^ 2 ≤ 4 * C * ((K : ℝ) + 3) / (2 : ℝ) ^ K := by
  classical
  let level := dyadicShellIndex ρ K
  let t := s.image level
  have hmaps : ∀ i ∈ s, level i ∈ t := fun i hi => Finset.mem_image_of_mem level hi
  calc
    _ = ∑ n ∈ t, ∑ i ∈ s.filter (fun i => level i = n), 1 / ‖ρ i‖ ^ 2 :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ n ∈ t, 2 * C * ((K + n : ℕ) + 2 : ℝ) / (2 : ℝ) ^ (K + n) := by
      apply Finset.sum_le_sum
      intro n hn
      apply finite_shell_inverse_square_le ρ C hfinite hcount _ (K + n)
      · intro i hi
        obtain ⟨his, hil⟩ := Finset.mem_filter.mp hi
        have hh := (dyadicShell_lower ρ K i (hs i his)).le
        change (2 : ℝ) ^ (K + level i) ≤ ‖ρ i‖ at hh
        simpa only [hil] using hh
      · intro i hi
        obtain ⟨_, hil⟩ := Finset.mem_filter.mp hi
        have hh := dyadicShell_upper ρ K i
        change ‖ρ i‖ ≤ (2 : ℝ) ^ (K + level i + 1) at hh
        simpa only [hil] using hh
    _ ≤ ∑' n : ℕ, 2 * C * ((K + n : ℕ) + 2 : ℝ) / (2 : ℝ) ^ (K + n) :=
      (dyadic_tail_majorant_hasSum C K).summable.sum_le_tsum t (fun n _ => by positivity)
    _ = _ := (dyadic_tail_majorant_hasSum C K).tsum_eq

theorem finite_near_reciprocal_le {ι : Type*} (ρ : ι → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hfinite : ∀ R : ℝ, {i | ‖ρ i‖ ≤ R}.Finite)
    (hcount : ∀ k : ℕ, ({i | ‖ρ i‖ ≤ (2 : ℝ) ^ k}.ncard : ℝ) ≤
      C * ((k : ℝ) + 1) * (2 : ℝ) ^ k)
    (s : Finset ι) (L : ℕ) (hs : ∀ i ∈ s, ‖ρ i‖ ≤ (2 : ℝ) ^ L) :
    ∑ i ∈ s, 1 / ‖ρ i‖ ≤
      (∑ i ∈ (hfinite 1).toFinset, 1 / ‖ρ i‖) +
        2 * C * (L : ℝ) * ((L : ℝ) + 1) := by
  classical
  let small := s.filter (fun i => ‖ρ i‖ ≤ 1)
  let outer := s.filter (fun i => ¬ ‖ρ i‖ ≤ 1)
  let level := dyadicShellIndex ρ 0
  have hsmall : ∑ i ∈ small, 1 / ‖ρ i‖ ≤
      ∑ i ∈ (hfinite 1).toFinset, 1 / ‖ρ i‖ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact (hfinite 1).mem_toFinset.mpr (Finset.mem_filter.mp hi).2
    · intro i _ _
      positivity
  have hmaps : ∀ i ∈ outer, level i ∈ Finset.range L := by
    intro i hi
    obtain ⟨his, hiout⟩ := Finset.mem_filter.mp hi
    rw [Finset.mem_range]
    by_contra h
    have hn := dyadicShell_lower ρ 0 i (by simpa using lt_of_not_ge hiout)
    have hp : (2 : ℝ) ^ L ≤ (2 : ℝ) ^ level i :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_of_not_gt h)
    simp only [Nat.zero_add] at hn
    exact (not_lt_of_ge (hs i his)) (hp.trans_lt hn)
  have houter : ∑ i ∈ outer, 1 / ‖ρ i‖ ≤
      2 * C * (L : ℝ) * ((L : ℝ) + 1) := by
    calc
      _ = ∑ n ∈ Finset.range L,
          ∑ i ∈ outer.filter (fun i => level i = n), 1 / ‖ρ i‖ :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ _n ∈ Finset.range L, 2 * C * ((L : ℝ) + 1) := by
        apply Finset.sum_le_sum
        intro n hn
        have hshell : ∑ i ∈ outer.filter (fun i => level i = n), 1 / ‖ρ i‖ ≤
            2 * C * ((n : ℝ) + 2) := by
          apply finite_shell_reciprocal_le ρ C hfinite hcount _ n
          · intro i hi
            obtain ⟨hiout, hil⟩ := Finset.mem_filter.mp hi
            have hi1 : (2 : ℝ) ^ 0 < ‖ρ i‖ := by
              simpa using lt_of_not_ge (Finset.mem_filter.mp hiout).2
            have hh := (dyadicShell_lower ρ 0 i hi1).le
            change (2 : ℝ) ^ (0 + level i) ≤ ‖ρ i‖ at hh
            simpa only [hil, Nat.zero_add] using hh
          · intro i hi
            have hil := (Finset.mem_filter.mp hi).2
            have hh := dyadicShell_upper ρ 0 i
            change ‖ρ i‖ ≤ (2 : ℝ) ^ (0 + level i + 1) at hh
            simpa only [hil, Nat.zero_add] using hh
        apply hshell.trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hn' : n + 1 ≤ L := Finset.mem_range.mp hn
        have hnR : (n : ℝ) + 1 ≤ L := by exact_mod_cast hn'
        linarith
      _ = _ := by simp; ring
  have hsplit : (∑ i ∈ small, 1 / ‖ρ i‖) + (∑ i ∈ outer, 1 / ‖ρ i‖) =
      ∑ i ∈ s, 1 / ‖ρ i‖ := Finset.sum_filter_add_sum_filter_not s _ _
  linarith

end WeightedTorusJets.W48

end

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

section

namespace SiegelZerosAwei.W51

variable {q : ℕ} [NeZero q]

theorem analyticOrderAt_normalizedCompletion_ne_top (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (s : ℂ) : analyticOrderAt (normalizedCompletion χ) s ≠ ⊤ := by
  intro htop
  have ha : AnalyticOnNhd ℂ (normalizedCompletion χ) Set.univ :=
    fun z _ => (differentiable_normalizedCompletion χ hχ).analyticAt z
  have hz := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ s) (analyticOrderAt_eq_top.mp htop)
  exact normalizedCompletion_ne_zero_of_one_le_re χ hχ (s := 1) (by simp)
    (hz (Set.mem_univ 1))

theorem natCast_order_normalizedCompletion (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (s : ℂ) :
    (analyticOrderNatAt (normalizedCompletion χ) s : ℕ∞) =
      analyticOrderAt (normalizedCompletion χ) s :=
  Nat.cast_analyticOrderNatAt (analyticOrderAt_normalizedCompletion_ne_top χ hχ s)

theorem order_normalizedCompletion_pos (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hz : normalizedCompletion χ s = 0) :
    0 < analyticOrderNatAt (normalizedCompletion χ) s := by
  have hn : analyticOrderAt (normalizedCompletion χ) s ≠ 0 :=
    analyticOrderAt_ne_zero.mpr
      ⟨(differentiable_normalizedCompletion χ hχ).analyticAt s, hz⟩
  apply Nat.pos_of_ne_zero
  intro hzero
  apply hn
  rw [← natCast_order_normalizedCompletion χ hχ s, hzero]
  rfl

end SiegelZerosAwei.W51

end

section

namespace SiegelZerosAwei.W51

variable {q : ℕ} [NeZero q]

theorem rootNumber_ne_zero (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hprimitive : χ.IsPrimitive) : DirichletCharacter.rootNumber χ ≠ 0 := by
  intro hroot
  have h := normalizedCompletion_one_sub χ hprimitive 0
  simp only [sub_zero, hroot, zero_mul] at h
  exact normalizedCompletion_ne_zero_of_one_le_re χ hχ (s := 1) (by simp) h

theorem normalizedCompletion_zero_mem_strip (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hprimitive : χ.IsPrimitive) {ρ : ℂ} (hzero : normalizedCompletion χ ρ = 0) :
    0 < ρ.re ∧ ρ.re < 1 := by
  constructor
  · by_contra hn
    have hχinv : χ⁻¹ ≠ 1 := by simpa only [ne_eq, inv_eq_one] using hχ
    have hs : 1 ≤ (1 - ρ).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have h := normalizedCompletion_one_sub χ hprimitive (1 - ρ)
    rw [sub_sub_cancel, hzero] at h
    exact (mul_ne_zero (rootNumber_ne_zero χ hχ hprimitive)
      (normalizedCompletion_ne_zero_of_one_le_re χ⁻¹ hχinv hs)) h.symm
  · by_contra hn
    exact normalizedCompletion_ne_zero_of_one_le_re χ hχ (le_of_not_gt hn) hzero

theorem LFunction_zero_of_normalizedCompletion_zero (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hprimitive : χ.IsPrimitive) {ρ : ℂ}
    (hzero : normalizedCompletion χ ρ = 0) : DirichletCharacter.LFunction χ ρ = 0 :=
  (LFunction_zero_iff_normalizedCompletion_zero χ
    (normalizedCompletion_zero_mem_strip χ hχ hprimitive hzero).1).mpr hzero

end SiegelZerosAwei.W51

end

section

namespace SiegelZerosAwei.W51

variable {q : ℕ} [NeZero q]

def ZeroIndex (χ : DirichletCharacter ℂ q) : Type :=
  (ρ : {z : ℂ // normalizedCompletion χ z = 0}) ×
    Fin (analyticOrderNatAt (normalizedCompletion χ) ρ.val)

def zeroValue (χ : DirichletCharacter ℂ q) (i : ZeroIndex χ) : ℂ := i.1.val

theorem zeroValue_is_zero (χ : DirichletCharacter ℂ q) (i : ZeroIndex χ) :
    normalizedCompletion χ (zeroValue χ i) = 0 := i.1.property

theorem exists_zeroIndex_iff (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (ρ : ℂ) :
    (∃ i : ZeroIndex χ, zeroValue χ i = ρ) ↔ normalizedCompletion χ ρ = 0 := by
  constructor
  · rintro ⟨i, rfl⟩
    exact zeroValue_is_zero χ i
  · intro hz
    exact ⟨⟨⟨ρ, hz⟩, ⟨0, order_normalizedCompletion_pos χ hχ hz⟩⟩, rfl⟩

theorem exists_zeroIndex_of_real_zero (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {β : ℝ} (hβ : 0 < β) (hzero : DirichletCharacter.LFunction χ (β : ℂ) = 0) :
    ∃ i : ZeroIndex χ, zeroValue χ i = (β : ℂ) := by
  apply (exists_zeroIndex_iff χ hχ (β : ℂ)).mpr
  exact (LFunction_zero_iff_normalizedCompletion_zero χ (by simpa using hβ)).mp hzero

theorem zeroValue_mem_strip (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hprimitive : χ.IsPrimitive) (i : ZeroIndex χ) :
    0 < (zeroValue χ i).re ∧ (zeroValue χ i).re < 1 :=
  normalizedCompletion_zero_mem_strip χ hχ hprimitive (zeroValue_is_zero χ i)

end SiegelZerosAwei.W51

end

section

namespace SiegelZerosAwei.W51

open Filter Set
open scoped Topology

variable {q : ℕ} [NeZero q]

theorem normalizedCompletion_zeros_closed_discrete (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) :
    IsClosed {z : ℂ | normalizedCompletion χ z = 0} ∧
      IsDiscrete {z : ℂ | normalizedCompletion χ z = 0} := by
  have ha : AnalyticOnNhd ℂ (normalizedCompletion χ) univ :=
    fun z _ => (differentiable_normalizedCompletion χ hχ).analyticAt z
  have hne := ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ
  have hnot : ¬ EqOn (normalizedCompletion χ) 0 univ := by
    intro hz
    exact normalizedCompletion_ne_zero_of_one_le_re χ hχ (s := 1) (by simp)
      (hz (mem_univ 1))
  have hcompl : {z : ℂ | normalizedCompletion χ z = 0}ᶜ ∈ codiscrete ℂ :=
    hne.resolve_left hnot
  have h := compl_mem_codiscrete_iff.mp hcompl
  exact h

theorem finite_zeroSubtype_preimage_compact (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {K : Set ℂ} (hK : IsCompact K) :
    ((Subtype.val : {z : ℂ // normalizedCompletion χ z = 0} → ℂ) ⁻¹' K).Finite := by
  obtain ⟨hc, hd⟩ := normalizedCompletion_zeros_closed_discrete χ hχ
  exact tendsto_cofinite_cocompact_iff.mp
    (hc.tendsto_coe_cofinite_of_isDiscrete hd) K hK

theorem finite_zeroIndex_fiber (χ : DirichletCharacter ℂ q)
    (ρ : {z : ℂ // normalizedCompletion χ z = 0}) :
    ((Sigma.fst : ZeroIndex χ → {z : ℂ // normalizedCompletion χ z = 0}) ⁻¹' {ρ}).Finite := by
  apply (Set.finite_range
    (fun k : Fin (analyticOrderNatAt (normalizedCompletion χ) ρ.val) =>
      (⟨ρ, k⟩ : ZeroIndex χ))).subset
  rintro ⟨r, k⟩ hr
  have heq : r = ρ := hr
  subst r
  exact ⟨k, rfl⟩

theorem finite_zeroIndex_preimage_compact (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {K : Set ℂ} (hK : IsCompact K) :
    (zeroValue χ ⁻¹' K).Finite := by
  exact (finite_zeroSubtype_preimage_compact χ hχ hK).preimage'
    (fun ρ _ => finite_zeroIndex_fiber χ ρ)

theorem finite_zeroIndex_norm_le (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (R : ℝ) :
    {i : ZeroIndex χ | ‖zeroValue χ i‖ ≤ R}.Finite := by
  simpa only [Metric.closedBall, preimage_ofPred_eq, dist_zero_right] using
    (finite_zeroIndex_preimage_compact χ hχ (isCompact_closedBall (0 : ℂ) R))

theorem zeroValue_tendsto_cofinite_cocompact (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    Tendsto (zeroValue χ) cofinite (cocompact ℂ) :=
  tendsto_cofinite_cocompact_iff.mpr (fun _ hK => finite_zeroIndex_preimage_compact χ hχ hK)

theorem zeroValue_cofinite_far (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (R : ℝ) :
    ∀ᶠ i : ZeroIndex χ in cofinite, R ≤ ‖zeroValue χ i‖ :=
  (tendsto_atTop.mp
    (tendsto_norm_cocompact_atTop.comp (zeroValue_tendsto_cofinite_cocompact χ hχ))) R

end SiegelZerosAwei.W51

end

section

noncomputable section
namespace WeightedTorusJets.W63

def HadamardFormulaAt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℝ) : Prop :=
  Summable (fun i : SiegelZerosAwei.W51.ZeroIndex χ =>
    (((s : ℂ) - SiegelZerosAwei.W51.zeroValue χ i)⁻¹).re) ∧
  (-deriv χ.LFunction (s : ℂ) / χ.LFunction (s : ℂ)).re =
    (1 / 2 : ℝ) * Real.log ((q : ℝ) / Real.pi) +
    (1 / 2 : ℝ) *
      (SiegelZerosAwei.W52.gammaLogDerivative
        (((s + (parity χ : ℝ)) / 2 : ℝ) : ℂ)).re -
    ∑' i : SiegelZerosAwei.W51.ZeroIndex χ,
      (((s : ℂ) - SiegelZerosAwei.W51.zeroValue χ i)⁻¹).re

theorem HadamardFormulaAt.to_expansion {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hnp : χ ≠ 1) (hprimitive : χ.IsPrimitive)
    {β s : ℝ} (hβ : 0 < β) (hzero : χ.LFunction (β : ℂ) = 0)
    (hformula : HadamardFormulaAt χ s) : HadamardExpansionAt χ β s := by
  refine ⟨SiegelZerosAwei.W51.ZeroIndex χ, SiegelZerosAwei.W51.zeroValue χ,
    ?_, hformula.1, ?_, hformula.2⟩
  · intro i
    exact SiegelZerosAwei.W51.LFunction_zero_of_normalizedCompletion_zero
      χ hnp hprimitive (SiegelZerosAwei.W51.zeroValue_is_zero χ i)
  · exact SiegelZerosAwei.W51.exists_zeroIndex_of_real_zero χ hnp hβ hzero

end WeightedTorusJets.W63

end

end

section

namespace SiegelZerosAwei.W03

open Complex Real Metric

theorem entire_order_ne_top (f : ℂ → ℂ) (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0)
    (z : ℂ) : analyticOrderAt f z ≠ ⊤ := by
  intro hz
  have ha : AnalyticOnNhd ℂ f Set.univ := fun w _ => hf.analyticAt w
  have hall := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z) (analyticOrderAt_eq_top.mp hz)
  exact h0 (hall (Set.mem_univ 0))

theorem divisor_eq_nat_order (f : ℂ → ℂ) (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0)
    {U : Set ℂ} {z : ℂ} (hz : z ∈ U) :
    MeromorphicOn.divisor f U z = (analyticOrderNatAt f z : ℤ) := by
  rw [MeromorphicOn.divisor_apply (fun w _ => (hf.analyticAt w).meromorphicAt) hz,
    (hf.analyticAt z).meromorphicOrderAt_eq,
    ← Nat.cast_analyticOrderNatAt (entire_order_ne_top f hf h0 z)]
  simp

theorem jensen_identity_at_zero (f : ℂ → ℂ) (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    (∑ᶠ u : ℂ, (MeromorphicOn.divisor f (closedBall 0 r) u : ℝ) *
      Real.log (r * ‖u‖⁻¹)) =
      circleAverage (fun z => Real.log ‖f z‖) 0 r - Real.log ‖f 0‖ := by
  have hj := MeromorphicOn.circleAverage_log_norm (f := f) (c := 0) hr.ne'
    (fun z _ => (hf.analyticAt z).meromorphicAt)
  have hd0 : MeromorphicOn.divisor f (closedBall 0 r) 0 = 0 := by
    rw [divisor_eq_nat_order f hf h0 (by simp [hr.le])]
    have ho : analyticOrderAt f 0 = 0 := analyticOrderAt_eq_zero.mpr (Or.inr h0)
    simp [analyticOrderNatAt, ho]
  rw [abs_of_pos hr, hd0, Int.cast_zero, zero_mul, add_zero,
    (hf.analyticAt 0).meromorphicTrailingCoeffAt_of_ne_zero h0] at hj
  simp only [zero_sub, norm_neg] at hj
  linarith

theorem circleAverage_log_norm_le (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    {r M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ z ∈ sphere (0 : ℂ) |r|, ‖f z‖ ≤ Real.exp M) :
    circleAverage (fun z => Real.log ‖f z‖) 0 r ≤ M := by
  apply circleAverage_mono_on_of_le_circle
    (MeromorphicOn.circleIntegrable_log_norm (fun z _ => (hf.analyticAt z).meromorphicAt))
  intro z hz
  by_cases hzero : f z = 0
  · simpa [hzero] using hM
  · have h := Real.log_le_log (norm_pos_iff.mpr hzero) (hbound z hz)
    simpa only [Real.log_exp] using h

theorem finite_zero_count_mul_log_two_le (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (h0 : f 0 ≠ 0) (s : Finset ℂ) {R : ℝ} (hR : 0 < R)
    (hs : ∀ u ∈ s, u ≠ 0 ∧ ‖u‖ ≤ R) :
    (∑ u ∈ s, (analyticOrderNatAt f u : ℝ)) * Real.log 2 ≤
      circleAverage (fun z => Real.log ‖f z‖) 0 (2 * R) - Real.log ‖f 0‖ := by
  classical
  let D := MeromorphicOn.divisor f (closedBall 0 (2 * R))
  let j : ℂ → ℝ := fun u => (D u : ℝ) * Real.log ((2 * R) * ‖u‖⁻¹)
  have hDnonneg : ∀ u, 0 ≤ (D u : ℝ) := by
    intro u
    exact_mod_cast (show 0 ≤ D u from
      MeromorphicOn.AnalyticOnNhd.divisor_nonneg
        (show AnalyticOnNhd ℂ f (closedBall 0 (2 * R)) from
          fun z _ => hf.analyticAt z) u)
  have hjnonneg : ∀ u, 0 ≤ j u := by
    intro u
    by_cases huD : D u = 0
    · simp [j, huD]
    · have humem : u ∈ closedBall (0 : ℂ) (2 * R) :=
        D.supportWithinDomain huD
      have hunorm : ‖u‖ ≤ 2 * R := by simpa only [mem_closedBall, dist_zero_right] using humem
      by_cases hu0 : u = 0
      · simp [j, hu0]
      · apply mul_nonneg (hDnonneg u)
        apply Real.log_nonneg
        rw [← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.mpr hu0)]
        simpa using hunorm
  have hDfinite := D.finiteSupport (isCompact_closedBall (0 : ℂ) (2 * R))
  let t : Finset ℂ := hDfinite.toFinset ∪ s
  have hj_support : Function.support j ⊆ (t : Set ℂ) := by
    intro u hu
    apply Finset.mem_union_left
    apply hDfinite.mem_toFinset.mpr
    intro huD
    apply hu
    simp [j, huD]
  have hs_j : (∑ u ∈ s, (analyticOrderNatAt f u : ℝ)) * Real.log 2 ≤ ∑ u ∈ s, j u := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro u hu
    have hu0 := (hs u hu).1
    have hunorm := (hs u hu).2
    have humem : u ∈ closedBall (0 : ℂ) (2 * R) := by
      simp only [mem_closedBall, dist_zero_right]
      linarith
    have hDu : D u = (analyticOrderNatAt f u : ℤ) := divisor_eq_nat_order f hf h0 humem
    have hlog : Real.log 2 ≤ Real.log ((2 * R) * ‖u‖⁻¹) := by
      apply Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      rw [← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.mpr hu0)]
      linarith
    change (analyticOrderNatAt f u : ℝ) * Real.log 2 ≤ (D u : ℝ) * _
    rw [hDu, Int.cast_natCast]
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  calc
    _ ≤ ∑ u ∈ s, j u := hs_j
    _ ≤ ∑ u ∈ t, j u := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_union_right) (fun u _ _ => hjnonneg u)
    _ = ∑ᶠ u, j u := (finsum_eq_sum_of_support_subset j hj_support).symm
    _ = _ := jensen_identity_at_zero f hf h0 (by positivity)

section ActualZeroCount

variable {q : ℕ} [NeZero q]

noncomputable def zeroRootFinset (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (R : ℝ) :
    Finset {z : ℂ // W51.normalizedCompletion χ z = 0} :=
  (W51.finite_zeroSubtype_preimage_compact χ hχ
    (isCompact_closedBall (0 : ℂ) R)).toFinset

@[simp] theorem mem_zeroRootFinset (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (R : ℝ)
    (ρ : {z : ℂ // W51.normalizedCompletion χ z = 0}) :
    ρ ∈ zeroRootFinset χ hχ R ↔ ‖ρ.val‖ ≤ R := by
  simp only [zeroRootFinset, Set.Finite.mem_toFinset, Set.mem_preimage,
    mem_closedBall, dist_zero_right]

noncomputable def zeroIndexFinset (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (R : ℝ) :
    Finset (W51.ZeroIndex χ) :=
  (zeroRootFinset χ hχ R).sigma (fun _ => Finset.univ)

@[simp] theorem mem_zeroIndexFinset (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (R : ℝ)
    (i : W51.ZeroIndex χ) :
    i ∈ zeroIndexFinset χ hχ R ↔ ‖W51.zeroValue χ i‖ ≤ R := by
  unfold W51.ZeroIndex at i
  unfold zeroIndexFinset W51.ZeroIndex
  simp only [Finset.mem_sigma, Finset.mem_univ, and_true,
    mem_zeroRootFinset, W51.zeroValue]

theorem zeroIndex_ncard_eq_sum_orders (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (R : ℝ) :
    {i : W51.ZeroIndex χ | ‖W51.zeroValue χ i‖ ≤ R}.ncard =
      ∑ ρ ∈ zeroRootFinset χ hχ R, analyticOrderNatAt (W51.normalizedCompletion χ) ρ.val := by
  have heq : {i : W51.ZeroIndex χ | ‖W51.zeroValue χ i‖ ≤ R} =
      (zeroIndexFinset χ hχ R : Set (W51.ZeroIndex χ)) := by
    ext i
    exact (mem_zeroIndexFinset χ hχ R i).symm
  rw [heq, Set.ncard_coe_finset]
  unfold zeroIndexFinset W51.ZeroIndex
  rw [Finset.card_sigma]
  simp only [Finset.card_univ, Fintype.card_fin]

theorem actual_zero_count_jensen (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hprimitive : χ.IsPrimitive) {R : ℝ} (hR : 0 < R) :
    ({i : W51.ZeroIndex χ | ‖W51.zeroValue χ i‖ ≤ R}.ncard : ℝ) * Real.log 2 ≤
      circleAverage (fun z => Real.log ‖W51.normalizedCompletion χ z‖) 0 (2 * R) -
        Real.log ‖W51.normalizedCompletion χ 0‖ := by
  classical
  let f := W51.normalizedCompletion χ
  have hf : Differentiable ℂ f := W51.differentiable_normalizedCompletion χ hχ
  have h0 : f 0 ≠ 0 := by
    intro hz
    have h := (W51.normalizedCompletion_zero_mem_strip χ hχ hprimitive hz).1
    simp at h
  let s : Finset ℂ := (zeroRootFinset χ hχ R).image Subtype.val
  have hs : ∀ u ∈ s, u ≠ 0 ∧ ‖u‖ ≤ R := by
    intro u hu
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hu
    refine ⟨?_, (mem_zeroRootFinset χ hχ R ρ).mp hρ⟩
    intro hρ0
    apply h0
    simpa only [hρ0] using ρ.property
  have hj := finite_zero_count_mul_log_two_le f hf h0 s hR hs
  have hcount : ({i : W51.ZeroIndex χ | ‖W51.zeroValue χ i‖ ≤ R}.ncard : ℝ) =
      ∑ u ∈ s, (analyticOrderNatAt f u : ℝ) := by
    rw [zeroIndex_ncard_eq_sum_orders χ hχ R, Nat.cast_sum]
    dsimp only [s]
    rw [Finset.sum_image Subtype.val_injective.injOn]
  rw [hcount]
  exact hj

theorem actual_zero_count_le_of_growth (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hprimitive : χ.IsPrimitive) {C : ℝ} (hC : 0 ≤ C)
    (hgrowth : ∀ z : ℂ, ‖W51.normalizedCompletion χ z‖ ≤
      Real.exp (C * (1 + ‖z‖) * Real.log (2 + ‖z‖)))
    {R : ℝ} (hR : 0 < R) :
    ({i : W51.ZeroIndex χ | ‖W51.zeroValue χ i‖ ≤ R}.ncard : ℝ) * Real.log 2 ≤
      C * (1 + 2 * R) * Real.log (2 + 2 * R) -
        Real.log ‖W51.normalizedCompletion χ 0‖ := by
  have havg := circleAverage_log_norm_le (W51.normalizedCompletion χ)
    (W51.differentiable_normalizedCompletion χ hχ)
    (r := 2 * R) (M := C * (1 + 2 * R) * Real.log (2 + 2 * R))
    (mul_nonneg (mul_nonneg hC (by linarith)) (Real.log_nonneg (by linarith))) (by
      intro z hz
      have hn : ‖z‖ = 2 * R := by
        simpa only [mem_sphere, dist_zero_right, abs_of_pos (show 0 < 2 * R by positivity)] using hz
      simpa only [hn] using hgrowth z)
  exact (actual_zero_count_jensen χ hχ hprimitive hR).trans (sub_le_sub_right havg _)

end ActualZeroCount

end SiegelZerosAwei.W03

end

section

namespace SiegelZerosAwei.W51

open Filter Set
open scoped Topology

variable {q : ℕ} [NeZero q]

noncomputable def canonicalProduct (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  ∏' i : ZeroIndex χ, W03.genusOneFactor (zeroValue χ i) z

noncomputable def deletedRootProduct (χ : DirichletCharacter ℂ q)
    (r : {z : ℂ // normalizedCompletion χ z = 0}) (z : ℂ) : ℂ :=
  ∏' i : {i : ZeroIndex χ // i.1 ≠ r}, W03.genusOneFactor (zeroValue χ i.val) z

def zeroRootFiberEquiv (χ : DirichletCharacter ℂ q)
    (r : {z : ℂ // normalizedCompletion χ z = 0}) :
    {i : ZeroIndex χ // i.1 = r} ≃
      Fin (analyticOrderNatAt (normalizedCompletion χ) r.val) where
  toFun i := i.property ▸ i.val.2
  invFun k := ⟨⟨r, k⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨a, k⟩, h⟩
    cases h
    rfl
  right_inv := by intro k; rfl

theorem zeroRootFiber_tprod (χ : DirichletCharacter ℂ q)
    (r : {z : ℂ // normalizedCompletion χ z = 0}) (z : ℂ) :
    (∏' i : {i : ZeroIndex χ // i.1 = r}, W03.genusOneFactor (zeroValue χ i.val) z) =
      W03.genusOneFactor r.val z ^ analyticOrderNatAt (normalizedCompletion χ) r.val := by
  rw [← (zeroRootFiberEquiv χ r).symm.tprod_eq]
  simp only [zeroRootFiberEquiv, zeroValue]
  rw [tprod_fintype]
  simp

theorem analyticOrderAt_genusOneFactor {ρ : ℂ} (hρ : ρ ≠ 0) :
    analyticOrderAt (W03.genusOneFactor ρ) ρ = 1 := by
  apply ((W03.differentiable_genusOneFactor ρ).analyticAt ρ).analyticOrderAt_eq_natCast.mpr
  refine ⟨fun z : ℂ => -ρ⁻¹ * Complex.exp (z / ρ), ?_, ?_, ?_⟩
  · fun_prop
  · exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hρ)) (Complex.exp_ne_zero _)
  · apply Filter.Eventually.of_forall
    intro z
    simp only [pow_one, smul_eq_mul, W03.genusOneFactor]
    field_simp [hρ]
    ring

theorem analyticOrderAt_genusOneFactor_pow {ρ : ℂ} (hρ : ρ ≠ 0) (n : ℕ) :
    analyticOrderAt (fun z => W03.genusOneFactor ρ z ^ n) ρ = (n : ℕ∞) := by
  rw [show (fun z => W03.genusOneFactor ρ z ^ n) = (W03.genusOneFactor ρ) ^ n from rfl,
    analyticOrderAt_pow ((W03.differentiable_genusOneFactor ρ).analyticAt ρ),
    analyticOrderAt_genusOneFactor hρ]
  simp

theorem canonicalProduct_split_root (χ : DirichletCharacter ℂ q)
    (r : {z : ℂ // normalizedCompletion χ z = 0}) (z : ℂ)
    (htail : Multipliable (fun i : {i : ZeroIndex χ // i.1 ≠ r} =>
      W03.genusOneFactor (zeroValue χ i.val) z)) :
    canonicalProduct χ z =
      W03.genusOneFactor r.val z ^ analyticOrderNatAt (normalizedCompletion χ) r.val *
        deletedRootProduct χ r z := by
  let : Fintype {i : ZeroIndex χ // i.1 = r} :=
    Fintype.ofEquiv (Fin (analyticOrderNatAt (normalizedCompletion χ) r.val))
      (zeroRootFiberEquiv χ r).symm
  have hhead : Multipliable (fun i : {i : ZeroIndex χ // i.1 = r} =>
      W03.genusOneFactor (zeroValue χ i.val) z) := (hasProd_fintype _).multipliable
  have hsplit := Multipliable.tprod_mul_tprod_compl
    (f := fun i : ZeroIndex χ => W03.genusOneFactor (zeroValue χ i) z)
    (s := {i : ZeroIndex χ | i.1 = r}) hhead htail
  change (∏' i : {i : ZeroIndex χ // i.1 = r},
      W03.genusOneFactor (zeroValue χ i.val) z) * deletedRootProduct χ r z =
      canonicalProduct χ z at hsplit
  rw [zeroRootFiber_tprod χ r z] at hsplit
  exact hsplit.symm

theorem analyticOrderAt_canonicalProduct_at_root
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (r : {z : ℂ // normalizedCompletion χ z = 0}) (hr : r.val ≠ 0)
    (htail : ∀ z, Multipliable (fun i : {i : ZeroIndex χ // i.1 ≠ r} =>
      W03.genusOneFactor (zeroValue χ i.val) z))
    (hd : AnalyticAt ℂ (deletedRootProduct χ r) r.val)
    (hne : deletedRootProduct χ r r.val ≠ 0) :
    analyticOrderAt (canonicalProduct χ) r.val =
      analyticOrderAt (normalizedCompletion χ) r.val := by
  have heq : canonicalProduct χ =
      (fun z => W03.genusOneFactor r.val z ^ analyticOrderNatAt (normalizedCompletion χ) r.val) *
        deletedRootProduct χ r := by
    funext z
    exact canonicalProduct_split_root χ r z (htail z)
  have hfactor : AnalyticAt ℂ
      (fun z => W03.genusOneFactor r.val z ^ analyticOrderNatAt (normalizedCompletion χ) r.val)
      r.val := ((W03.differentiable_genusOneFactor r.val).analyticAt r.val).pow _
  have htailOrder : analyticOrderAt (deletedRootProduct χ r) r.val = 0 :=
    (analyticOrderAt_eq_zero (f := deletedRootProduct χ r) (z₀ := r.val)).mpr (Or.inr hne)
  rw [heq, analyticOrderAt_mul hfactor hd,
    analyticOrderAt_genusOneFactor_pow hr, htailOrder, add_zero]
  exact natCast_order_normalizedCompletion χ hχ r.val

end SiegelZerosAwei.W51

end

section

namespace SiegelZerosAwei.W03

theorem dyadic_count_bound_of_jensen (a : ℝ → ℝ) {C A : ℝ} (hC : 0 ≤ C)
    (hj : ∀ R > 0, a R * Real.log 2 ≤
      C * (1 + 2 * R) * Real.log (2 + 2 * R) - A) (k : ℕ) :
    a ((2 : ℝ) ^ k) ≤ ((6 * C + |A|) / Real.log 2) *
      ((k : ℝ) + 1) * (2 : ℝ) ^ k := by
  let R : ℝ := 2 ^ k
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL1 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog_eq : Real.log (4 * R) = ((k : ℝ) + 2) * Real.log 2 := by
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hRpos.ne']
    dsimp only [R]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlog : Real.log (2 + 2 * R) ≤ (k : ℝ) + 2 := by
    calc
      Real.log (2 + 2 * R) ≤ Real.log (4 * R) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = ((k : ℝ) + 2) * Real.log 2 := hlog_eq
      _ ≤ ((k : ℝ) + 2) * 1 :=
        mul_le_mul_of_nonneg_left hL1 (by positivity)
      _ = _ := mul_one _
  have hg : C * (1 + 2 * R) * Real.log (2 + 2 * R) ≤
      6 * C * ((k : ℝ) + 1) * R := by
    calc
      C * (1 + 2 * R) * Real.log (2 + 2 * R) ≤ C * (3 * R) * ((k : ℝ) + 2) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (by linarith : 1 + 2 * R ≤ 3 * R) hC)
          hlog (Real.log_nonneg (by linarith)) (mul_nonneg hC (by positivity))
      _ = (3 * C * R) * ((k : ℝ) + 2) := by ring
      _ ≤ (3 * C * R) * (2 * ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hKR : 1 ≤ ((k : ℝ) + 1) * R := by nlinarith
  have habs : |A| ≤ |A| * (((k : ℝ) + 1) * R) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hKR (abs_nonneg A)
  have hj' := hj R hRpos
  have hnum : a R * Real.log 2 ≤ (6 * C + |A|) * ((k : ℝ) + 1) * R := by
    nlinarith [neg_le_abs A]
  have hresult := (le_div_iff₀ hL).mpr hnum
  convert! hresult using 1; dsimp only [R]; ring

variable {q : ℕ} [NeZero q]

theorem actual_zero_inverse_square_summable_of_growth (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hprimitive : χ.IsPrimitive) {C : ℝ} (hC : 0 ≤ C)
    (hgrowth : ∀ z : ℂ, ‖W51.normalizedCompletion χ z‖ ≤
      Real.exp (C * (1 + ‖z‖) * Real.log (2 + ‖z‖))) :
    Summable (fun i : W51.ZeroIndex χ => 1 / ‖W51.zeroValue χ i‖ ^ 2) := by
  apply WeightedTorusJets.W04.summable_inv_norm_sq_of_dyadic_count
    (W51.zeroValue χ)
    ((6 * C + |Real.log ‖W51.normalizedCompletion χ 0‖|) / Real.log 2)
    (W51.finite_zeroIndex_norm_le χ hχ)
  intro k
  exact dyadic_count_bound_of_jensen
    (fun R => ({i : W51.ZeroIndex χ | ‖W51.zeroValue χ i‖ ≤ R}.ncard : ℝ)) hC
    (fun R hR => actual_zero_count_le_of_growth χ hχ hprimitive hC hgrowth hR) k

end SiegelZerosAwei.W03

end

section

noncomputable section
open Filter
open scoped Topology
namespace WeightedTorusJets.W04

theorem exists_radius_avoiding_finite {α : Type*} [Fintype α]
    (a : α → ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, R ≤ r ∧ r ≤ 2 * R ∧
      ∀ i : α, R / (4 * ((Fintype.card α : ℝ) + 1)) ≤ |r - a i| := by
  classical
  let n : ℕ := Fintype.card α
  let t : ℝ := R / ((n : ℝ) + 1)
  let radius (j : Fin (n + 1)) : ℝ := R + (j.val : ℝ) * t
  have ht : 0 < t := div_pos hR (by positivity)
  have hdelta : R / (4 * ((Fintype.card α : ℝ) + 1)) = t / 4 := by
    dsimp [t, n]
    field_simp [ne_of_gt (show 0 < (Fintype.card α : ℝ) + 1 by positivity)]
  have hgrid : ∃ j : Fin (n + 1), ∀ i : α, t / 4 ≤ |radius j - a i| := by
    by_contra! h
    choose f hf using h
    have hinj : Function.Injective f := by
      intro j k heq
      have hj := (abs_lt.mp (hf j))
      have hk := (abs_lt.mp (hf k))
      rw [← heq] at hk
      have hnot (u v : Fin (n + 1))
          (hu : - (t / 4) < radius u - a (f j) ∧ radius u - a (f j) < t / 4)
          (hv : - (t / 4) < radius v - a (f j) ∧ radius v - a (f j) < t / 4) :
          ¬ u.val < v.val := by
        intro huv
        have huvR : (u.val : ℝ) + 1 ≤ (v.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt huv)
        have hmul := mul_nonneg (show 0 ≤ (v.val : ℝ) - (u.val : ℝ) - 1 by linarith) ht.le
        dsimp only [radius] at hu hv
        nlinarith
      have hjk := hnot j k hj hk
      have hkj := hnot k j hk hj
      apply Fin.ext
      omega
    have hcard := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hcard
    dsimp only [n] at hcard
    omega
  obtain ⟨j, hj⟩ := hgrid
  refine ⟨radius j, ?_, ?_, ?_⟩
  · have hnonneg : 0 ≤ (j.val : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) ht.le
    dsimp only [radius]
    linarith
  · have hjn : (j.val : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast j.isLt.le
    have hmul := mul_le_mul_of_nonneg_right hjn ht.le
    have hcancel : ((n : ℝ) + 1) * t = R := by
      dsimp [t]
      field_simp [ne_of_gt (show 0 < (n : ℝ) + 1 by positivity)]
    dsimp only [radius]
    linarith
  · intro i
    rw [hdelta]
    exact hj i

theorem exists_radius_avoiding_finite_set {ι : Type*} (S : Set ι) (hS : S.Finite)
    (a : ι → ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, R ≤ r ∧ r ≤ 2 * R ∧
      ∀ i ∈ S, R / (4 * ((S.ncard : ℝ) + 1)) ≤ |r - a i| := by
  let : Fintype S := hS.fintype
  obtain ⟨r, hr, hr2, hsep⟩ := exists_radius_avoiding_finite (fun i : S => a i.val) hR
  refine ⟨r, hr, hr2, ?_⟩
  intro i hi
  have h := hsep ⟨i, hi⟩
  simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using h

theorem eventually_count_denominator_le_cube (N : ℕ → ℝ) (C : ℝ)
    (hN : ∀ k : ℕ, N k ≤ 8 * C * ((k : ℝ) + 4) * (2 : ℝ) ^ k) :
    ∀ᶠ k : ℕ in atTop, 4 * (N k + 1) ≤ ((2 : ℝ) ^ k) ^ 3 := by
  let f : ℕ → ℝ := fun k =>
    32 * C * ((k : ℝ) + 4) * (1 / 2 : ℝ) ^ k + 4 * (1 / 4 : ℝ) ^ k
  have hlinear : Summable (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (r := (1 / 2 : ℝ)) (by norm_num)
  have hfirst : Summable (fun k : ℕ => 32 * C * ((k : ℝ) + 4) * (1 / 2 : ℝ) ^ k) := by
    convert! (hlinear.add (summable_geometric_two.mul_left (4 : ℝ))).mul_left (32 * C) using 1
    ext k
    ring
  have hlast : Summable (fun k : ℕ => 4 * (1 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).mul_left 4
  have hlim : Tendsto f atTop (𝓝 0) := (hfirst.add hlast).tendsto_atTop_zero
  have he : ∀ᶠ k : ℕ in atTop, f k < 1 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [he] with k hk
  have hR : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right hk.le
    (sq_nonneg ((2 : ℝ) ^ k))
  have hfour : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, pow_right_comm]
  have hid : f k * ((2 : ℝ) ^ k) ^ 2 =
      32 * C * ((k : ℝ) + 4) * (2 : ℝ) ^ k + 4 := by
    dsimp only [f]
    rw [div_pow, one_pow, div_pow, one_pow, hfour]
    field_simp
  rw [hid, one_mul] at hmul
  have hsq : ((2 : ℝ) ^ k) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg ((2 : ℝ) ^ k)) (sub_nonneg.mpr hR)]
  have hn := hN k
  nlinarith

theorem eventually_radius_avoiding_of_dyadic_count {ι : Type*}
    (ρ : ι → ℂ) (C : ℝ)
    (hfinite : ∀ R : ℝ, {i | ‖ρ i‖ ≤ R}.Finite)
    (hcount : ∀ k : ℕ, ({i | ‖ρ i‖ ≤ (2 : ℝ) ^ k}.ncard : ℝ) ≤
      C * ((k : ℝ) + 1) * (2 : ℝ) ^ k) :
    ∀ᶠ k : ℕ in atTop, ∃ r : ℝ,
      (2 : ℝ) ^ k ≤ r ∧ r ≤ 2 * (2 : ℝ) ^ k ∧
      ∀ i : ι, ‖ρ i‖ ≤ 6 * (2 : ℝ) ^ k →
        1 / ((2 : ℝ) ^ k) ^ 2 ≤ |r - ‖ρ i‖| := by
  let N : ℕ → ℝ := fun k => ({i | ‖ρ i‖ ≤ 6 * (2 : ℝ) ^ k}.ncard : ℝ)
  have hN : ∀ k : ℕ, N k ≤ 8 * C * ((k : ℝ) + 4) * (2 : ℝ) ^ k := by
    intro k
    have hsub : {i | ‖ρ i‖ ≤ 6 * (2 : ℝ) ^ k} ⊆
        {i | ‖ρ i‖ ≤ (2 : ℝ) ^ (k + 3)} := by
      intro i hi
      change ‖ρ i‖ ≤ (2 : ℝ) ^ (k + 3)
      change ‖ρ i‖ ≤ 6 * (2 : ℝ) ^ k at hi
      rw [pow_add]
      norm_num
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
    have hc : N k ≤ ({i | ‖ρ i‖ ≤ (2 : ℝ) ^ (k + 3)}.ncard : ℝ) := by
      dsimp only [N]
      exact_mod_cast Set.ncard_le_ncard hsub (hfinite ((2 : ℝ) ^ (k + 3)))
    have hh := hc.trans (hcount (k + 3))
    convert! hh using 1; push_cast; rw [pow_add]; ring
  filter_upwards [eventually_count_denominator_le_cube N C hN] with k hk
  have hR : 0 < (2 : ℝ) ^ k := by positivity
  obtain ⟨r, hr, hr2, hsep⟩ := exists_radius_avoiding_finite_set
    {i | ‖ρ i‖ ≤ 6 * (2 : ℝ) ^ k} (hfinite (6 * (2 : ℝ) ^ k))
    (fun i => ‖ρ i‖) hR
  refine ⟨r, hr, hr2, fun i hi => le_trans ?_ (hsep i hi)⟩
  change 1 / ((2 : ℝ) ^ k) ^ 2 ≤ (2 : ℝ) ^ k / (4 * (N k + 1))
  have hden : 0 < 4 * (N k + 1) := by dsimp only [N]; positivity
  apply (div_le_div_iff₀ (sq_pos_of_pos hR) hden).2
  nlinarith

end WeightedTorusJets.W04

end

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

section

namespace W55

open scoped BigOperators

theorem prime_mass_nat_lower {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) - (1 + higherPrimePowerConstant) ≤
      ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, Real.log p / (p : ℝ) := by
  have h := prime_mass_lower_of_vonMangoldt_mass_lower (Finset.Ioc 0 n)
    (Real.log (n : ℝ) - 1) (Result.W54.sum_vonMangoldt_div_lower hn)
  linarith

lemma log_floor_lower {X : ℝ} (hX : 1 ≤ X) :
    Real.log X - Real.log 2 ≤ Real.log (⌊X⌋₊ : ℝ) := by
  have hn : 1 ≤ ⌊X⌋₊ := Nat.floor_pos.mpr hX
  have hnR : (1 : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast hn
  have hxpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hfloorpos : (0 : ℝ) < (⌊X⌋₊ : ℝ) := lt_of_lt_of_le zero_lt_one hnR
  have hxlt := Nat.lt_floor_add_one X
  have hdouble : X ≤ 2 * (⌊X⌋₊ : ℝ) := by linarith
  have hlog := Real.log_le_log hxpos hdouble
  rw [Real.log_mul (by norm_num) (ne_of_gt hfloorpos)] at hlog
  linarith

theorem prime_mass_real_lower {X : ℝ} (hX : 1 ≤ X) :
    Real.log X - (1 + higherPrimePowerConstant + Real.log 2) ≤
      ∑ p ∈ (Finset.Ioc 0 ⌊X⌋₊).filter Nat.Prime, Real.log p / (p : ℝ) := by
  have hnat := prime_mass_nat_lower (Nat.floor_pos.mpr hX)
  have hlog := log_floor_lower hX
  linarith

theorem exists_absolute_prime_mass_lower :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X →
      Real.log X - C ≤
        ∑ p ∈ (Finset.Ioc 0 ⌊X⌋₊).filter Nat.Prime, Real.log p / (p : ℝ) := by
  refine ⟨1 + higherPrimePowerConstant + Real.log 2, ?_, fun X hX => prime_mass_real_lower hX⟩
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have htail := higherPrimePowerConstant_nonneg
  linarith

end W55

end

noncomputable section
namespace WeightedTorusJets.W63

theorem exists_good_prime_mass_of_hadamard :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 2 ≤ H → ∃ CH : ℝ,
      ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      (∀ a : ZMod q, (χ a).im = 0) → ∀ β X : ℝ, β ≤ 1 → 3 ≤ X →
      HadamardExpansionAt χ β (1 + 1 / Real.log X) →
      Real.log X - C * Real.log q -
        C * (((1 - β) * Real.log q) * Real.log X ^ 2 / Real.log q) - CH ≤
      SiegelZeros.W07.primeMass
        (SiegelZeros.W07.goodPrimes χ (SiegelZeros.W08.primesUpTo X) H) := by
  obtain ⟨C, hC, hbias⟩ := exists_prime_bias_of_hadamard
  obtain ⟨Bm, hBm, hmertens⟩ := SiegelZeros.W55.exists_absolute_prime_mass_lower
  refine ⟨C + 1, by linarith, ?_⟩
  intro H hH
  refine ⟨Bm + SiegelZeros.W07.smallPrimeMass H, ?_⟩
  intro q _ hq χ hnp hreal β X hβ hX hhad
  have hqpos : 0 < q := by omega
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hb := hbias q hq χ hnp hreal β X hβ hX hhad
  have hdelta := W04.delta_substitution (q : ℝ) X β hq1
  have hS : ∀ p ∈ SiegelZeros.W08.primesUpTo X, Nat.Prime p := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have hm : Real.log X - Bm ≤
      SiegelZeros.W07.primeMass (SiegelZeros.W08.primesUpTo X) :=
    hmertens X (by linarith)
  have hb' : SiegelZeros.W07.primeMass
      (SiegelZeros.W07.valuePrimes χ (SiegelZeros.W08.primesUpTo X) 1) ≤
      C * Real.log q + C * ((1 - β) * Real.log q) * Real.log X ^ 2 / Real.log q := by
    calc
      _ ≤ C * Real.log q + C * ((1 - β) * Real.log X ^ 2) := by nlinarith [hb]
      _ = _ := by rw [hdelta]; ring
  have hg := SiegelZeros.W07.good_mass_from_primebias_mertens χ
    (SiegelZeros.W07.quadratic_of_real χ hreal) hqpos
    (SiegelZeros.W08.primesUpTo X) hS hH (Real.log X)
    ((1 - β) * Real.log q) C Bm hm hb'
  have herr : 0 ≤ ((1 - β) * Real.log q) * Real.log X ^ 2 / Real.log q := by
    rw [← hdelta]
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hcoefficient : C * ((1 - β) * Real.log q) * Real.log X ^ 2 / Real.log q =
      C * (((1 - β) * Real.log q) * Real.log X ^ 2 / Real.log q) := by ring
  rw [hcoefficient] at hg
  have hweaken := mul_le_mul_of_nonneg_right (show C ≤ C + 1 by linarith) herr
  exact (sub_le_sub_right (sub_le_sub_left hweaken _) _).trans hg

theorem exists_good_prime_mass_for_target_zeros_of_hadamard :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 2 ≤ H → ∃ CH : ℝ,
      ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
      (∀ a : ZMod q, (χ a).im = 0) → ∀ β X : ℝ,
      0 < β → β < 1 → χ.LFunction (β : ℂ) = 0 → 3 ≤ X →
      HadamardExpansionAt χ β (1 + 1 / Real.log X) →
      Real.log X - C * Real.log q -
        C * (((1 - β) * Real.log q) * Real.log X ^ 2 / Real.log q) - CH ≤
      SiegelZeros.W07.primeMass
        (SiegelZeros.W07.goodPrimes χ (SiegelZeros.W08.primesUpTo X) H) := by
  obtain ⟨C, hC, hmass⟩ := exists_good_prime_mass_of_hadamard
  refine ⟨C, hC, ?_⟩
  intro H hH
  obtain ⟨CH, hCH⟩ := hmass H hH
  refine ⟨CH, ?_⟩
  intro q _ hq χ _ hnp hreal β X _ hβ _ hX hhad
  exact hCH q hq χ hnp hreal β X hβ.le hX hhad

end WeightedTorusJets.W63

end

noncomputable section
namespace WeightedTorusJets.W63

theorem exists_good_mass_for_actual_zeros_of_HadamardFormula :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 2 ≤ H → ∃ CH : ℝ,
      ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
      (∀ a : ZMod q, (χ a).im = 0) → ∀ β X : ℝ,
      0 < β → β < 1 → χ.LFunction (β : ℂ) = 0 → 3 ≤ X →
      HadamardFormulaAt χ (1 + 1 / Real.log X) →
      Real.log X - C * Real.log q -
        C * (((1 - β) * Real.log q) * Real.log X ^ 2 / Real.log q) - CH ≤
      SiegelZeros.W07.primeMass
        (SiegelZeros.W07.goodPrimes χ (SiegelZeros.W08.primesUpTo X) H) := by
  obtain ⟨C, hC, hmass⟩ := exists_good_prime_mass_for_target_zeros_of_hadamard
  refine ⟨C, hC, ?_⟩
  intro H hH
  obtain ⟨CH, hCH⟩ := hmass H hH
  refine ⟨CH, ?_⟩
  intro q _ hq χ hprimitive hnp hreal β X hβ0 hβ1 hzero hX hformula
  exact hCH q hq χ hprimitive hnp hreal β X hβ0 hβ1 hzero hX
    (hformula.to_expansion hnp hprimitive hβ0 hzero)

end WeightedTorusJets.W63

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

noncomputable section
open scoped Classical
namespace WeightedTorusJets.W63

def NormalizedZeroSumAt {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℝ) : Prop :=
  Summable (fun i : SiegelZerosAwei.W51.ZeroIndex χ =>
    (((s : ℂ) - SiegelZerosAwei.W51.zeroValue χ i)⁻¹).re) ∧
  (logDeriv (SiegelZerosAwei.W51.normalizedCompletion χ) (s : ℂ)).re =
    ∑' i : SiegelZerosAwei.W51.ZeroIndex χ,
      (((s : ℂ) - SiegelZerosAwei.W51.zeroValue χ i)⁻¹).re

theorem parity_complex_cast {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ((parity χ : ℝ) : ℂ) = if χ.Even then (0 : ℂ) else 1 := by
  unfold parity
  split_ifs <;> norm_num

theorem normalized_logDerivative_real {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hnp : χ ≠ 1) {s : ℝ} (hs : 1 < s) :
    (logDeriv (SiegelZerosAwei.W51.normalizedCompletion χ) (s : ℂ)).re =
      (1 / 2 : ℝ) * Real.log ((q : ℝ) / Real.pi) +
      (1 / 2 : ℝ) *
        (SiegelZerosAwei.W52.gammaLogDerivative
          (((s + (parity χ : ℝ)) / 2 : ℝ) : ℂ)).re +
      (logDeriv χ.LFunction (s : ℂ)).re := by
  have h := congrArg Complex.re
    (SiegelZerosAwei.W52.logDeriv_normalizedCompletion_eq χ hnp
      (s := (s : ℂ)) (by simpa using hs))
  have harg : (((s + (parity χ : ℝ)) / 2 : ℝ) : ℂ) =
      ((s : ℂ) + if χ.Even then (0 : ℂ) else 1) / 2 := by
    rw [Complex.ofReal_div, Complex.ofReal_add, parity_complex_cast]
    norm_num
  rw [harg]
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [Real.log_div hq Real.pi_ne_zero]
  simp only [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re,
    Complex.log_ofReal_re, ← Complex.ofReal_natCast] at h
  linarith

theorem NormalizedZeroSumAt.to_HadamardFormulaAt {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hnp : χ ≠ 1) {s : ℝ} (hs : 1 < s)
    (hzeroSum : NormalizedZeroSumAt χ s) : HadamardFormulaAt χ s := by
  refine ⟨hzeroSum.1, ?_⟩
  have hnormal := normalized_logDerivative_real χ hnp hs
  have hneg : (-deriv χ.LFunction (s : ℂ) / χ.LFunction (s : ℂ)).re =
      -(logDeriv χ.LFunction (s : ℂ)).re := by
    rw [logDeriv_apply, neg_div, Complex.neg_re]
  rw [hneg]
  linarith [hzeroSum.2]

end WeightedTorusJets.W63

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

section

namespace SiegelZerosAwei.Workers.W01

open Complex Filter Metric
open scoped Topology

theorem log_norm_genusOneFactor {ρ z : ℂ} (hρ : ρ ≠ 0) (hz : z ≠ ρ) :
    Real.log ‖SiegelZerosAwei.W03.genusOneFactor ρ z‖ =
      Real.log ‖z - ρ‖ - Real.log ‖ρ‖ + (z / ρ).re := by
  have hlin : 1 - z / ρ = (ρ - z) / ρ := by field_simp
  have hdiff : ρ - z ≠ 0 := sub_ne_zero.mpr hz.symm
  rw [SiegelZerosAwei.W03.genusOneFactor, norm_mul, Complex.norm_exp,
    Real.log_mul (norm_ne_zero_iff.mpr (by rw [hlin]; exact div_ne_zero hdiff hρ))
      (Real.exp_ne_zero _), Real.log_exp, hlin, norm_div,
    Real.log_div (norm_ne_zero_iff.mpr hdiff) (norm_ne_zero_iff.mpr hρ), norm_sub_rev]

theorem log_norm_genusOneFactor_lower {ρ z : ℂ} {R d : ℝ}
    (hρ : ρ ≠ 0) (hd : 0 < d) (hz : ‖z‖ = R)
    (hsep : d ≤ |R - ‖ρ‖|) :
    Real.log d - Real.log ‖ρ‖ - R / ‖ρ‖ ≤
      Real.log ‖SiegelZerosAwei.W03.genusOneFactor ρ z‖ := by
  have hdist : d ≤ ‖z - ρ‖ := hsep.trans (by simpa [hz] using abs_norm_sub_norm_le z ρ)
  have hzρ : z ≠ ρ := by intro he; simp [he] at hdist; linarith
  have hlog := Real.log_le_log hd hdist
  have hre : -(R / ‖ρ‖) ≤ (z / ρ).re := by
    have ha := abs_re_le_norm (z / ρ)
    rw [norm_div, hz] at ha
    exact (abs_le.mp ha).1
  rw [log_norm_genusOneFactor hρ hzρ]
  linarith

theorem log_norm_genusOneFactor_far {ρ z : ℂ} (hρ : ρ ≠ 0)
    (hfar : 3 * ‖z‖ ≤ ‖ρ‖) :
    -(6 * (‖z‖ / ‖ρ‖) ^ 2) ≤
      Real.log ‖SiegelZerosAwei.W03.genusOneFactor ρ z‖ := by
  have hρpos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have hr0 : 0 ≤ ‖z‖ / ‖ρ‖ := div_nonneg (norm_nonneg _) hρpos.le
  have hr : ‖z‖ / ‖ρ‖ ≤ (1 / 3 : ℝ) := by
    apply (div_le_iff₀ hρpos).mpr
    linarith
  have hq : ‖z / ρ‖ ≤ 1 := by rw [norm_div]; linarith
  have hb := SiegelZerosAwei.W03.norm_primaryFactor_sub_one_le hq
  change ‖SiegelZerosAwei.W03.genusOneFactor ρ z - 1‖ ≤ 3 * ‖z / ρ‖ ^ 2 at hb
  rw [norm_div] at hb
  have hsmall : ‖SiegelZerosAwei.W03.genusOneFactor ρ z - 1‖ ≤ (1 / 2 : ℝ) := by
    nlinarith
  have hlog := Complex.norm_log_one_add_half_le_self hsmall
  have hlog' : ‖Complex.log (SiegelZerosAwei.W03.genusOneFactor ρ z)‖ ≤
      (3 / 2 : ℝ) * ‖SiegelZerosAwei.W03.genusOneFactor ρ z - 1‖ := by
    rw [show (1 : ℂ) + (SiegelZerosAwei.W03.genusOneFactor ρ z - 1) =
      SiegelZerosAwei.W03.genusOneFactor ρ z by ring] at hlog
    exact hlog
  have habs := (Complex.abs_re_le_norm (Complex.log (SiegelZerosAwei.W03.genusOneFactor ρ z))).trans hlog'
  rw [Complex.log_re] at habs
  have hneg := neg_le_abs (Real.log ‖SiegelZerosAwei.W03.genusOneFactor ρ z‖)
  nlinarith [sq_nonneg (‖z‖ / ‖ρ‖)]

theorem finite_far_product_log_lower {ι : Type*} (S : Finset ι) (ρ : ι → ℂ) (z : ℂ)
    (hρ : ∀ i ∈ S, ρ i ≠ 0) (hfar : ∀ i ∈ S, 3 * ‖z‖ ≤ ‖ρ i‖) :
    -(6 * ∑ i ∈ S, (‖z‖ / ‖ρ i‖) ^ 2) ≤
      Real.log ‖∏ i ∈ S, SiegelZerosAwei.W03.genusOneFactor (ρ i) z‖ := by
  have hz (i) (hi : i ∈ S) : z ≠ ρ i := by
    intro he
    have hp := norm_pos_iff.mpr (hρ i hi)
    have hf := hfar i hi
    rw [he] at hf
    linarith
  rw [norm_prod, Real.log_prod (fun i hi => norm_ne_zero_iff.mpr
    (SiegelZerosAwei.W03.genusOneFactor_ne_zero (hρ i hi) (hz i hi)))]
  have hb := Finset.sum_le_sum (fun i hi => log_norm_genusOneFactor_far (hρ i hi) (hfar i hi))
  simpa only [Finset.sum_neg_distrib, Finset.mul_sum] using hb

theorem borel_half_radius_bound {g : ℂ → ℂ} {R M : ℝ}
    (hg : Differentiable ℂ g) (hR : 0 < R) (hM : 0 < M)
    (hre : ∀ z : ℂ, ‖z‖ < R → (g z).re ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ R / 2) :
    ‖g z‖ ≤ 2 * M + 3 * ‖g 0‖ := by
  have hzR : ‖z‖ < R := by linarith
  have hd : 0 < R - ‖z‖ := by linarith
  have hb := Complex.borelCaratheodory hM hg.differentiableOn
    (fun w hw => hre w (mem_ball_zero_iff.mp hw)) hR
    (mem_ball_zero_iff.mpr hzR)
  refine hb.trans (add_le_add ?_ ?_)
  · apply (div_le_iff₀ hd).mpr
    nlinarith
  · apply (div_le_iff₀ hd).mpr
    nlinarith [norm_nonneg (g 0)]

theorem affine_of_second_derivative_eq_zero {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hzero : ∀ z : ℂ, iteratedDeriv 2 g z = 0) :
    ∃ a b : ℂ, ∀ z : ℂ, g z = a + b * z := by
  have hd : Differentiable ℂ (deriv g) := hg.contDiff.differentiable_deriv_two
  have hdd : ∀ z : ℂ, deriv (deriv g) z = 0 := by
    intro z
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hzero z
  have hconst : ∀ z : ℂ, deriv g z = deriv g 0 := fun z =>
    is_const_of_deriv_eq_zero hd hdd z 0
  let f : ℂ → ℂ := fun z => g z - deriv g 0 * z
  have hf : Differentiable ℂ f := hg.sub (differentiable_id.const_mul (deriv g 0))
  have hfzero : ∀ z : ℂ, deriv f z = 0 := by
    intro z
    have hh := (hg z).hasDerivAt.fun_sub ((hasDerivAt_id z).const_mul (deriv g 0))
    simpa only [f, id_eq, hconst z, mul_one, sub_self] using hh.deriv
  refine ⟨g 0, deriv g 0, fun z => ?_⟩
  have he := is_const_of_deriv_eq_zero hf hfzero z 0
  dsimp [f] at he
  simp only [mul_zero, sub_zero] at he
  exact sub_eq_iff_eq_add.mp he

end SiegelZerosAwei.Workers.W01

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

section

namespace SiegelZerosAwei.Workers.W01

open Complex Filter Metric Set
open scoped Topology

theorem re_logFactor_le_of_product_lower {f P g : ℂ → ℂ} {z : ℂ} {F L : ℝ}
    (hfact : f z = Complex.exp (g z) * P z) (hP : P z ≠ 0)
    (hf : ‖f z‖ ≤ Real.exp F) (hmin : -L ≤ Real.log ‖P z‖) :
    (g z).re ≤ F + L := by
  have hfn : f z ≠ 0 := by rw [hfact]; exact mul_ne_zero (Complex.exp_ne_zero _) hP
  have hlog : Real.log ‖f z‖ ≤ F := (Real.log_le_iff_le_exp (norm_pos_iff.mpr hfn)).mpr hf
  have he : Real.log ‖f z‖ = (g z).re + Real.log ‖P z‖ := by
    rw [hfact, norm_mul, Complex.norm_exp,
      Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr hP), Real.log_exp]
  rw [he] at hlog
  linarith

theorem re_le_of_sphere_re_le {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {R M : ℝ} (hR : 0 < R)
    (hbound : ∀ z : ℂ, ‖z‖ = R → (g z).re ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ R) : (g z).re ≤ M := by
  have hh : ‖Complex.exp (g z)‖ ≤ Real.exp M := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball : Bornology.IsBounded (ball (0 : ℂ) R))
      (Complex.differentiable_exp.comp hg).diffContOnCl
    · intro w hw
      rw [frontier_ball (0 : ℂ) (ne_of_gt hR)] at hw
      rw [Function.comp_apply, Complex.norm_exp]
      exact Real.exp_le_exp.mpr (hbound w (by simpa only [mem_sphere_iff_norm, sub_zero] using hw))
    · rw [closure_ball (0 : ℂ) (ne_of_gt hR)]
      exact mem_closedBall_zero_iff.mpr hz
  rwa [Complex.norm_exp, Real.exp_le_exp] at hh

theorem affine_of_re_circle_bounds {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (R M : ℕ → ℝ) (hR : ∀ n, 0 < R n) (hM : ∀ n, 0 < M n)
    (hRtop : Tendsto R atTop atTop)
    (hbound : ∀ n, ∀ z : ℂ, ‖z‖ = R n → (g z).re ≤ M n)
    (hlim : Tendsto (fun n => M n / (R n) ^ 2) atTop (𝓝 0)) :
    ∃ a b : ℂ, ∀ z : ℂ, g z = a + b * z := by
  apply affine_of_second_derivative_eq_zero hg
  intro c
  have hi : Tendsto (fun n => 1 / (R n) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_apply, one_div, inv_pow, zero_pow two_ne_zero] using
      (tendsto_inv_atTop_zero.comp hRtop).pow 2
  have htotal : Tendsto (fun n => 32 * (2 * M n + 3 * ‖g 0‖) / (R n) ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    have ht := (hlim.const_mul 64).add (hi.const_mul (96 * ‖g 0‖))
    simpa only [mul_zero, add_zero] using Filter.Tendsto.congr (fun n => by ring) ht
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto htotal
  filter_upwards [hRtop.eventually (eventually_ge_atTop (4 * ‖c‖))] with n hn
  have hb : ∀ z ∈ Metric.sphere c (R n / 4), ‖g z‖ ≤ 2 * M n + 3 * ‖g 0‖ := by
    intro z hz
    have hz' : ‖z - c‖ = R n / 4 := mem_sphere_iff_norm.mp hz
    have hnz : ‖z‖ ≤ R n / 2 := by
      have hh := norm_le_norm_sub_add z c
      rw [hz'] at hh
      linarith
    apply borel_half_radius_bound hg (hR n) (hM n) _ hnz
    intro w hw
    exact re_le_of_sphere_re_le hg (hR n) (hbound n) hw.le
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
    (div_pos (hR n) (by norm_num)) hg.diffContOnCl hb
  have he : (2 : ℝ) * (2 * M n + 3 * ‖g 0‖) / (R n / 4) ^ 2 =
      32 * (2 * M n + 3 * ‖g 0‖) / (R n) ^ 2 := by
    field_simp [(hR n).ne']
    ring
  simpa only [Nat.factorial_two, Nat.cast_ofNat, he] using hc

end SiegelZerosAwei.Workers.W01

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

section

namespace SiegelZerosAwei.Workers.W01

open Filter Asymptotics
open scoped Topology

theorem tendsto_add_div_self (a : ℝ) :
    Tendsto (fun x : ℝ => (a + x) / x) atTop (𝓝 1) := by
  have h := (tendsto_inv_atTop_zero.const_mul a).add_const 1
  have he : (fun x : ℝ => a * x⁻¹ + 1) =ᶠ[atTop] (fun x => (a + x) / x) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hx.ne']
  exact Filter.Tendsto.congr' he (by simpa only [mul_zero, zero_add] using h)

theorem tendsto_logSquare_profile_div_sq :
    Tendsto (fun R : ℝ => (1 + R) * (Real.log (2 + R)) ^ 2 / R ^ 2)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_two, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (s := (1 : ℝ)) zero_lt_one).tendsto_div_nhds_zero
  have hlog' := hlog.comp (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id)
  have h := ((tendsto_add_div_self 1).mul (tendsto_add_div_self 2)).mul hlog'
  have he : (fun R : ℝ => ((1 + R) / R * ((2 + R) / R)) *
      ((Real.log (2 + R)) ^ 2 / (2 + R))) =ᶠ[atTop]
      (fun R : ℝ => (1 + R) * (Real.log (2 + R)) ^ 2 / R ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hR2 : 2 + R ≠ 0 := by linarith
    field_simp [hR.ne', hR2]
  exact Filter.Tendsto.congr' he (by
    simpa only [one_mul, mul_zero, Function.comp_apply, id_eq] using h)

theorem doubled_radius_growth_le_logSquare {R r : ℝ} (hR : 0 ≤ R)
    (hr : 0 ≤ r) (hrR : r ≤ 2 * R) :
    (1 + r) * Real.log (2 + r) ≤ 12 * ((1 + R) * (Real.log (2 + R)) ^ 2) := by
  have htwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hlogtwo : Real.log 2 ≤ (1 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hlower : (1 / 2 : ℝ) ≤ Real.log (2 + R) :=
    htwo.trans (Real.log_le_log (by norm_num) (by linarith))
  have hl : 0 ≤ Real.log (2 + r) := Real.log_nonneg (by linarith)
  have hlog : Real.log (2 + r) ≤ 3 * Real.log (2 + R) := by
    have hh : Real.log (2 + r) ≤ Real.log 2 + Real.log (2 + R) := by
      calc
        _ ≤ Real.log (2 * (2 + R)) := Real.log_le_log (by positivity) (by linarith)
        _ = _ := Real.log_mul (by norm_num) (by positivity)
    linarith
  have hm := mul_le_mul (show 1 + r ≤ 2 * (1 + R) by linarith) hlog hl (by positivity)
  have hsq : Real.log (2 + R) ≤ 2 * (Real.log (2 + R)) ^ 2 := by nlinarith
  have hm' := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 6 * (1 + R) by positivity)
  nlinarith

end SiegelZerosAwei.Workers.W01

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

section

namespace SiegelZerosAwei.W03

theorem summable_indexed_regularized_reciprocals {ι : Type*} (ρ : ι → ℂ)
    (hρ : ∀ i, ρ i ≠ 0) {z : ℂ} (hz : ∀ i, z ≠ ρ i)
    (hsquare : Summable (fun i => 1 / ‖ρ i‖ ^ 2))
    (hfar : ∀ᶠ i in Filter.cofinite, 2 * ‖z‖ ≤ ‖ρ i‖) :
    Summable (fun i => (z - ρ i)⁻¹ + (ρ i)⁻¹) := by
  apply (hsquare.mul_left (2 * ‖z‖)).of_norm_bounded_eventually
  filter_upwards [hfar] with i hi
  convert! norm_regularized_reciprocal_le (hρ i) (hz i) hi using 1; ring

variable {q : ℕ} [NeZero q]

theorem actual_zeroValue_ne_zero (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hprimitive : χ.IsPrimitive) (i : W51.ZeroIndex χ) : W51.zeroValue χ i ≠ 0 := by
  intro hz
  have h := (W51.zeroValue_mem_strip χ hχ hprimitive i).1
  simp only [hz, Complex.zero_re, lt_self_iff_false] at h

theorem actual_zero_sums_summable_of_growth (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hprimitive : χ.IsPrimitive) {C : ℝ} (hC : 0 ≤ C)
    (hgrowth : ∀ z : ℂ, ‖W51.normalizedCompletion χ z‖ ≤
      Real.exp (C * (1 + ‖z‖) * Real.log (2 + ‖z‖)))
    {z : ℂ} (hz : W51.normalizedCompletion χ z ≠ 0) :
    Summable (fun i : W51.ZeroIndex χ =>
      (z - W51.zeroValue χ i)⁻¹ + (W51.zeroValue χ i)⁻¹) ∧
    Summable (fun i : W51.ZeroIndex χ => ((W51.zeroValue χ i)⁻¹).re) ∧
    Summable (fun i : W51.ZeroIndex χ => ((z - W51.zeroValue χ i)⁻¹).re) := by
  have hsquare := actual_zero_inverse_square_summable_of_growth χ hχ hprimitive hC hgrowth
  have hzne : ∀ i : W51.ZeroIndex χ, z ≠ W51.zeroValue χ i := by
    intro i hi
    apply hz
    rw [hi]
    exact W51.zeroValue_is_zero χ i
  have hreg := summable_indexed_regularized_reciprocals (W51.zeroValue χ)
    (actual_zeroValue_ne_zero χ hχ hprimitive) hzne hsquare
    (W51.zeroValue_cofinite_far χ hχ (2 * ‖z‖))
  have hinv := summable_reciprocal_re (W51.zeroValue χ)
    (fun i => ⟨(W51.zeroValue_mem_strip χ hχ hprimitive i).1.le,
      (W51.zeroValue_mem_strip χ hχ hprimitive i).2.le⟩) hsquare
  exact ⟨hreg, hinv, summable_real_zero_contributions (W51.zeroValue χ) z hreg hinv⟩

theorem actual_canonicalProduct_locallyUniform_of_growth (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hprimitive : χ.IsPrimitive) {C : ℝ} (hC : 0 ≤ C)
    (hgrowth : ∀ z : ℂ, ‖W51.normalizedCompletion χ z‖ ≤
      Real.exp (C * (1 + ‖z‖) * Real.log (2 + ‖z‖)))
    {R : ℝ} (hR : 0 < R) :
    MultipliableLocallyUniformlyOn
      (fun i : W51.ZeroIndex χ => genusOneFactor (W51.zeroValue χ i)) (Metric.ball 0 R) :=
  multipliableLocallyUniformlyOn_genusOne (W51.zeroValue χ)
    (actual_zeroValue_ne_zero χ hχ hprimitive)
    (actual_zero_inverse_square_summable_of_growth χ hχ hprimitive hC hgrowth) hR
    (W51.zeroValue_cofinite_far χ hχ R)

theorem actual_canonicalProduct_logDeriv_of_growth (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hprimitive : χ.IsPrimitive) {C : ℝ} (hC : 0 ≤ C)
    (hgrowth : ∀ z : ℂ, ‖W51.normalizedCompletion χ z‖ ≤
      Real.exp (C * (1 + ‖z‖) * Real.log (2 + ‖z‖)))
    {z : ℂ} (hz : W51.normalizedCompletion χ z ≠ 0) :
    logDeriv (fun w => ∏' i : W51.ZeroIndex χ, genusOneFactor (W51.zeroValue χ i) w) z =
      ∑' i : W51.ZeroIndex χ, ((z - W51.zeroValue χ i)⁻¹ + (W51.zeroValue χ i)⁻¹) := by
  have hρ := actual_zeroValue_ne_zero χ hχ hprimitive
  have hsquare := actual_zero_inverse_square_summable_of_growth χ hχ hprimitive hC hgrowth
  have hzne : ∀ i : W51.ZeroIndex χ, z ≠ W51.zeroValue χ i := by
    intro i hi
    apply hz
    rw [hi]
    exact W51.zeroValue_is_zero χ i
  apply logDeriv_indexedGenusOneProduct (W51.zeroValue χ) hρ
    (U := Metric.ball 0 (‖z‖ + 1)) Metric.isOpen_ball
    (by simpa only [Metric.mem_ball, dist_zero_right] using lt_add_one ‖z‖) hzne
  · exact (actual_zero_sums_summable_of_growth χ hχ hprimitive hC hgrowth hz).1
  · exact actual_canonicalProduct_locallyUniform_of_growth χ hχ hprimitive hC hgrowth (by positivity)
  · exact genusOneProduct_ne_zero (W51.zeroValue χ) hρ hsquare hzne
      (W51.zeroValue_cofinite_far χ hχ ‖z‖)

end SiegelZerosAwei.W03

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

section

namespace SiegelZerosAwei.Workers.W01

theorem gamma_le_exp_mul_log {x : ℝ} (hx : 2 ≤ x) :
    Real.Gamma x ≤ Real.exp ((x + 1) * Real.log (x + 1)) := by
  let n : ℕ := ⌈x⌉₊
  have hxn : x ≤ (n : ℝ) := Nat.le_ceil x
  have hnx : (n : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ x)).le
  have hx1 : 0 < x + 1 := by linarith
  have hlog : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
  calc
    Real.Gamma x ≤ Real.Gamma ((n : ℝ) + 1) :=
      Real.Gamma_strictMonoOn_Ici.monotoneOn hx
        (show (2 : ℝ) ≤ (n : ℝ) + 1 by linarith)
        (show x ≤ (n : ℝ) + 1 by linarith)
    _ = (n.factorial : ℝ) := Real.Gamma_nat_eq_factorial n
    _ ≤ ((n : ℝ) ^ n) := by exact_mod_cast Nat.factorial_le_pow n
    _ ≤ (x + 1) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg n) hnx n
    _ = Real.exp (Real.log (x + 1) * (n : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hx1]
    _ ≤ Real.exp ((x + 1) * Real.log (x + 1)) := by
      apply Real.exp_le_exp.mpr
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hnx hlog

end SiegelZerosAwei.Workers.W01

end

section

namespace SiegelZerosAwei.Workers.W01

open Filter Asymptotics Set
open scoped Topology

theorem global_exponential_envelope {f : ℝ → ℝ} {p : ℝ}
    (hf : ContinuousOn f (Ioi 0))
    (hdecay : f =O[atTop] (fun t : ℝ => Real.exp (-p * t))) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → |f t| ≤ C * Real.exp (-p * t) := by
  obtain ⟨C₀, hC₀, hbound⟩ := hdecay.exists_pos
  obtain ⟨T, hT⟩ := eventually_atTop.1 hbound.bound
  have hcont : ContinuousOn (fun t => |f t| * Real.exp (p * t)) (Icc 1 (max 1 T)) := by
    apply ContinuousOn.mul
    · exact (hf.mono (fun t ht => lt_of_lt_of_le zero_lt_one ht.1)).abs
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (⟨1, le_rfl, le_max_left 1 T⟩ : (Icc 1 (max 1 T)).Nonempty) hcont
  let C := max C₀ (|f t₀| * Real.exp (p * t₀))
  refine ⟨C, lt_of_lt_of_le hC₀ (le_max_left _ _), ?_⟩
  intro t ht
  by_cases hlarge : T ≤ t
  · have hb : |f t| ≤ C₀ * Real.exp (-p * t) := by
      simpa only [Real.norm_eq_abs, Real.abs_exp] using hT t hlarge
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hm : |f t| * Real.exp (p * t) ≤ C :=
      (hmax ⟨ht, (le_of_not_ge hlarge).trans (le_max_right _ _)⟩).trans (le_max_right _ _)
    have hm' := mul_le_mul_of_nonneg_right hm (Real.exp_pos (-p * t)).le
    have he : Real.exp (p * t) * Real.exp (-p * t) = 1 := by
      rw [← Real.exp_add, show p * t + -p * t = 0 by ring, Real.exp_zero]
    simpa only [mul_assoc, he, mul_one] using hm'

theorem even_kernel_global_envelope (a : UnitAddCircle) :
    ∃ p : ℝ, 0 < p ∧ ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      |HurwitzZeta.evenKernel a t - (if a = 0 then 1 else 0)| ≤
        C * Real.exp (-p * t) := by
  classical
  obtain ⟨p, hp, hdecay⟩ := HurwitzZeta.isBigO_atTop_evenKernel_sub a
  exact ⟨p, hp, global_exponential_envelope
    ((HurwitzZeta.continuousOn_evenKernel a).sub continuousOn_const) hdecay⟩

theorem cos_kernel_global_envelope (a : UnitAddCircle) :
    ∃ p : ℝ, 0 < p ∧ ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      |HurwitzZeta.cosKernel a t - 1| ≤ C * Real.exp (-p * t) := by
  obtain ⟨p, hp, hdecay⟩ := HurwitzZeta.isBigO_atTop_cosKernel_sub a
  exact ⟨p, hp, global_exponential_envelope
    ((HurwitzZeta.continuousOn_cosKernel a).sub continuousOn_const) hdecay⟩

theorem odd_kernel_global_envelope (a : UnitAddCircle) :
    ∃ p : ℝ, 0 < p ∧ ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      |HurwitzZeta.oddKernel a t| ≤ C * Real.exp (-p * t) := by
  obtain ⟨p, hp, hdecay⟩ := HurwitzZeta.isBigO_atTop_oddKernel a
  exact ⟨p, hp, global_exponential_envelope (HurwitzZeta.continuousOn_oddKernel a) hdecay⟩

theorem sin_kernel_global_envelope (a : UnitAddCircle) :
    ∃ p : ℝ, 0 < p ∧ ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      |HurwitzZeta.sinKernel a t| ≤ C * Real.exp (-p * t) := by
  obtain ⟨p, hp, hdecay⟩ := HurwitzZeta.isBigO_atTop_sinKernel a
  exact ⟨p, hp, global_exponential_envelope (HurwitzZeta.continuousOn_sinKernel a) hdecay⟩

theorem completed_eq_regularized {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) :
    χ.completedLFunction s = ZMod.completedLFunction₀ χ s := by
  have hq : q ≠ 1 := fun h => hχ (DirichletCharacter.level_one' χ h)
  change ZMod.completedLFunction χ s = _
  rw [ZMod.completedLFunction_eq, χ.map_zero' hq, χ.sum_eq_zero_of_ne_one hχ]
  simp

end SiegelZerosAwei.Workers.W01

end

section

namespace SiegelZerosAwei.Workers.W01

open Set MeasureTheory Filter

theorem mellin_integrand_envelope {f : ℝ → ℂ} {C p t : ℝ} (hC : 0 ≤ C)
    (ht : 1 ≤ t) (hf : ‖f t‖ ≤ C * Real.exp (-p * t)) (s : ℂ) :
    ‖(t : ℂ) ^ (s - 1) * f t‖ ≤
      C * (t ^ (‖s‖ + 1) * Real.exp (-p * t)) := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re]
  calc
    t ^ (s.re - 1) * ‖f t‖ ≤ t ^ (s.re - 1) * (C * Real.exp (-p * t)) :=
      mul_le_mul_of_nonneg_left hf (Real.rpow_nonneg ht0.le _)
    _ ≤ t ^ (‖s‖ + 1) * (C * Real.exp (-p * t)) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hC (Real.exp_pos _).le)
      apply Real.rpow_le_rpow_of_exponent_le ht
      linarith [Complex.re_le_norm s]
    _ = _ := by ring

theorem mellin_tail_gamma_bound {f : ℝ → ℂ} {C p : ℝ} (hC : 0 ≤ C) (hp : 0 < p)
    (hf : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ C * Real.exp (-p * t)) (s : ℂ) :
    ‖∫ t : ℝ in Ioi 1, (t : ℂ) ^ (s - 1) * f t‖ ≤
      C * ((1 / p) ^ (‖s‖ + 2) * Real.Gamma (‖s‖ + 2)) := by
  let g : ℝ → ℝ := fun t => C * (t ^ (‖s‖ + 1) * Real.exp (-p * t))
  have hexp : IntegrableOn (fun t : ℝ => t ^ (‖s‖ + 1) * Real.exp (-p * t)) (Ioi 0) := by
    simpa only [Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow
        (s := ‖s‖ + 1) (p := (1 : ℝ)) (b := p)
        (by linarith [norm_nonneg s]) zero_lt_one hp)
  have hg : IntegrableOn g (Ioi 0) := hexp.const_mul C
  have hsub : Ioi (1 : ℝ) ⊆ Ioi 0 :=
    Ioi_subset_Ioi (show (0 : ℝ) ≤ 1 by norm_num)
  have hnorm : ‖∫ t : ℝ in Ioi 1, (t : ℂ) ^ (s - 1) * f t‖ ≤ ∫ t in Ioi 1, g t := by
    apply norm_integral_le_of_norm_le (hg.mono_set hsub)
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact mellin_integrand_envelope hC ht.le (hf t ht.le) s
  have hmono : (∫ t in Ioi 1, g t) ≤ ∫ t in Ioi 0, g t := by
    apply setIntegral_mono_set hg
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      exact mul_nonneg hC (mul_nonneg (Real.rpow_pos_of_pos ht _).le (Real.exp_pos _).le)
    · exact Filter.Eventually.of_forall hsub
  calc
    _ ≤ ∫ t in Ioi 0, g t := hnorm.trans hmono
    _ = C * ((1 / p) ^ (‖s‖ + 2) * Real.Gamma (‖s‖ + 2)) := by
      rw [show g = (fun t : ℝ => C * (t ^ (‖s‖ + 1) * Real.exp (-p * t))) from rfl,
        integral_const_mul]
      congr 1
      simpa only [show ‖s‖ + 2 - 1 = ‖s‖ + 1 by ring, neg_mul] using
        Real.integral_rpow_mul_exp_neg_mul_Ioi (a := ‖s‖ + 2) (by positivity) hp

end SiegelZerosAwei.Workers.W01

end

section

namespace SiegelZerosAwei.Workers.W01

open Set MeasureTheory

theorem mellin_tail_order_one_bound {f : ℝ → ℂ} {C p : ℝ} (hC : 0 ≤ C) (hp : 0 < p)
    (hf : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ C * Real.exp (-p * t)) (s : ℂ) :
    ‖∫ t : ℝ in Ioi 1, (t : ℂ) ^ (s - 1) * f t‖ ≤
      C * Real.exp ((‖s‖ + 2) * |Real.log (1 / p)| +
        (‖s‖ + 3) * Real.log (‖s‖ + 3)) := by
  have hn : 0 ≤ ‖s‖ + 2 := by positivity
  have hg := gamma_le_exp_mul_log (x := ‖s‖ + 2) (by linarith [norm_nonneg s])
  have hp' : 0 < (1 / p : ℝ) := one_div_pos.mpr hp
  have hpow : (1 / p) ^ (‖s‖ + 2) ≤ Real.exp ((‖s‖ + 2) * |Real.log (1 / p)|) := by
    rw [Real.rpow_def_of_pos hp']
    apply Real.exp_le_exp.mpr
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right (le_abs_self (Real.log (1 / p))) hn
  calc
    _ ≤ C * ((1 / p) ^ (‖s‖ + 2) * Real.Gamma (‖s‖ + 2)) :=
      mellin_tail_gamma_bound hC hp hf s
    _ ≤ C * (Real.exp ((‖s‖ + 2) * |Real.log (1 / p)|) *
        Real.exp ((‖s‖ + 3) * Real.log (‖s‖ + 3))) := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply mul_le_mul hpow
      · simpa only [show ‖s‖ + 2 + 1 = ‖s‖ + 3 by ring] using hg
      · exact Real.Gamma_nonneg_of_nonneg hn
      · exact (Real.exp_pos _).le
    _ = _ := by rw [Real.exp_add]

end SiegelZerosAwei.Workers.W01

end

section

namespace SiegelZerosAwei.Workers.W01

open Set MeasureTheory Complex

theorem mellin_upper_indicator (f : ℝ → ℂ) (s : ℂ) :
    mellin ((Ioi (1 : ℝ)).indicator f) s =
      ∫ t : ℝ in Ioi 1, (t : ℂ) ^ (s - 1) * f t := by
  simp only [mellin, ← indicator_smul]
  rw [setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (show Ioi (1 : ℝ) ⊆ Ioi 0 from Ioi_subset_Ioi (show (0 : ℝ) ≤ 1 by norm_num))]
  rfl

theorem strong_lower_mellin (P : WeakFEPair ℂ) (hP : IsStrongFEPair P) (s : ℂ) :
    mellin ((Ioo (0 : ℝ) 1).indicator P.f) s =
      P.ε • mellin ((Ioi (1 : ℝ)).indicator P.g) ((P.k : ℂ) - s) := by
  cases hP
  let u := (Ioi (1 : ℝ)).indicator P.g
  have hpoint (t : ℝ) (ht : 0 < t) :
      (Ioo (0 : ℝ) 1).indicator P.f t =
        P.ε • ((t : ℂ) ^ (-(P.k : ℂ)) • u t⁻¹) := by
    by_cases hlt : t < 1
    · have hinv : 1 < t⁻¹ := by rwa [one_lt_inv₀ ht]
      rw [indicator_of_mem (show t ∈ Ioo (0 : ℝ) 1 from ⟨ht, hlt⟩)]
      dsimp only [u]
      rw [indicator_of_mem (show t⁻¹ ∈ Ioi (1 : ℝ) from hinv),
        ← one_div, P.h_feq' t ht]
      simp only [smul_eq_mul]
      rw [cpow_neg, ofReal_cpow ht.le]
      have hn : ((t ^ P.k : ℝ) : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht P.k).ne'
      have hnc : (t : ℂ) ^ (P.k : ℂ) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr ht.ne'))
      field_simp [P.hε, hn, hnc]
    · have hinv : ¬ 1 < t⁻¹ := by simpa only [one_lt_inv₀ ht] using hlt
      rw [indicator_of_notMem (show t ∉ Ioo (0 : ℝ) 1 from fun h => hlt (mem_Ioo.mp h).2)]
      dsimp only [u]
      rw [indicator_of_notMem (show t⁻¹ ∉ Ioi (1 : ℝ) from hinv), smul_zero, smul_zero]
  calc
    _ = mellin (fun t : ℝ => P.ε • ((t : ℂ) ^ (-(P.k : ℂ)) • u t⁻¹)) s := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [hpoint t (mem_Ioi.mp ht)]
    _ = P.ε • mellin u ((P.k : ℂ) - s) := by
      rw [mellin_const_smul, mellin_cpow_smul, mellin_comp_inv]
      congr 2
      ring

theorem strong_mellin_split (P : WeakFEPair ℂ) (hP : IsStrongFEPair P) (s : ℂ) :
    P.Λ s =
      (∫ t : ℝ in Ioi 1, (t : ℂ) ^ (s - 1) * P.f t) +
      P.ε • (∫ t : ℝ in Ioi 1, (t : ℂ) ^ ((P.k : ℂ) - s - 1) * P.g t) := by
  have hi := (hP.hasMellin s).1
  have hlo : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • P.f t) (Ioc 0 1) :=
    hi.mono_set Ioc_subset_Ioi_self
  have hup : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • P.f t) (Ioi 1) :=
    hi.mono_set (Ioi_subset_Ioi (show (0 : ℝ) ≤ 1 by norm_num))
  have hlower : (∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (s - 1) • P.f t) =
      mellin ((Ioo (0 : ℝ) 1).indicator P.f) s := by
    rw [integral_Ioc_eq_integral_Ioo]
    simp only [mellin, ← indicator_smul]
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
  rw [hP.Λ_eq, mellin, ← Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) zero_le_one,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hlo hup,
    hlower, strong_lower_mellin P hP, mellin_upper_indicator]
  simp only [smul_eq_mul]
  exact add_comm _ _

theorem weak_regularized_mellin_split (P : WeakFEPair ℂ) (s : ℂ) :
    P.Λ₀ s =
      (∫ t : ℝ in Ioi 1, (t : ℂ) ^ (s - 1) * (P.f t - P.f₀)) +
      P.ε • (∫ t : ℝ in Ioi 1,
        (t : ℂ) ^ ((P.k : ℂ) - s - 1) * (P.g t - P.g₀)) := by
  have hs := strong_mellin_split P.toStrongFEPair P.isStrongFEPair_toStrongFEPair s
  rw [P.isStrongFEPair_toStrongFEPair.Λ_eq] at hs
  change P.Λ₀ s = _ at hs
  rw [hs]
  congr 1
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hnot : t ∉ Ioo (0 : ℝ) 1 := by
      intro h
      exact (not_lt_of_ge (mem_Ioi.mp ht).le) (mem_Ioo.mp h).2
    simp only [WeakFEPair.toStrongFEPair, WeakFEPair.f_modif, Pi.add_apply,
      indicator_of_mem ht, indicator_of_notMem hnot, add_zero]
  · congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hnot : t ∉ Ioo (0 : ℝ) 1 := by
      intro h
      exact (not_lt_of_ge (mem_Ioi.mp ht).le) (mem_Ioo.mp h).2
    simp only [WeakFEPair.toStrongFEPair, WeakFEPair.f_modif, WeakFEPair.symm,
      Pi.add_apply, indicator_of_mem ht, indicator_of_notMem hnot, add_zero]

end SiegelZerosAwei.Workers.W01

end

section

namespace SiegelZerosAwei.Workers.W01

open Set MeasureTheory Complex HurwitzZeta

noncomputable def tailGrowth (p : ℝ) (s : ℂ) : ℝ :=
  Real.exp ((‖s‖ + 2) * |Real.log (1 / p)| +
    (‖s‖ + 3) * Real.log (‖s‖ + 3))

theorem weak_regularized_growth (P : WeakFEPair ℂ)
    {p₁ p₂ C₁ C₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hf : ∀ t : ℝ, 1 ≤ t → ‖P.f t - P.f₀‖ ≤ C₁ * Real.exp (-p₁ * t))
    (hg : ∀ t : ℝ, 1 ≤ t → ‖P.g t - P.g₀‖ ≤ C₂ * Real.exp (-p₂ * t)) (s : ℂ) :
    ‖P.Λ₀ s‖ ≤ C₁ * tailGrowth p₁ s + ‖P.ε‖ * (C₂ * tailGrowth p₂ ((P.k : ℂ) - s)) := by
  rw [weak_regularized_mellin_split]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact mellin_tail_order_one_bound hC₁ hp₁ hf s
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left
      (mellin_tail_order_one_bound hC₂ hp₂ hg ((P.k : ℂ) - s)) (norm_nonneg _)

theorem strong_mellin_growth (P : WeakFEPair ℂ) (hP : IsStrongFEPair P)
    {p₁ p₂ C₁ C₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hf : ∀ t : ℝ, 1 ≤ t → ‖P.f t‖ ≤ C₁ * Real.exp (-p₁ * t))
    (hg : ∀ t : ℝ, 1 ≤ t → ‖P.g t‖ ≤ C₂ * Real.exp (-p₂ * t)) (s : ℂ) :
    ‖P.Λ s‖ ≤ C₁ * tailGrowth p₁ s + ‖P.ε‖ * (C₂ * tailGrowth p₂ ((P.k : ℂ) - s)) := by
  rw [strong_mellin_split P hP]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact mellin_tail_order_one_bound hC₁ hp₁ hf s
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left
      (mellin_tail_order_one_bound hC₂ hp₂ hg ((P.k : ℂ) - s)) (norm_nonneg _)

theorem completed_even_growth (a : UnitAddCircle) :
    ∃ p₁ > 0, ∃ p₂ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∀ s : ℂ,
      ‖completedHurwitzZetaEven₀ a s‖ ≤
        (C₁ * tailGrowth p₁ (s / 2) + C₂ * tailGrowth p₂ ((1 : ℂ) / 2 - s / 2)) / 2 := by
  classical
  obtain ⟨p₁, hp₁, C₁, hC₁, hf⟩ := even_kernel_global_envelope a
  obtain ⟨p₂, hp₂, C₂, hC₂, hg⟩ := cos_kernel_global_envelope a
  refine ⟨p₁, hp₁, p₂, hp₂, C₁, hC₁, C₂, hC₂, fun s => ?_⟩
  have hnorm (x : ℝ) : ‖(x : ℂ) - 1‖ = |x - 1| := by
    rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  have hf' : ∀ t : ℝ, 1 ≤ t →
      ‖(hurwitzEvenFEPair a).f t - (hurwitzEvenFEPair a).f₀‖ ≤ C₁ * Real.exp (-p₁ * t) := by
    intro t ht
    by_cases ha : a = 0
    · simpa [hurwitzEvenFEPair, ha, hnorm, norm_real, Real.norm_eq_abs] using hf t ht
    · simpa [hurwitzEvenFEPair, ha, norm_real, Real.norm_eq_abs] using hf t ht
  have hg' : ∀ t : ℝ, 1 ≤ t →
      ‖(hurwitzEvenFEPair a).g t - (hurwitzEvenFEPair a).g₀‖ ≤ C₂ * Real.exp (-p₂ * t) := by
    intro t ht
    simpa [hurwitzEvenFEPair, hnorm, norm_real, Real.norm_eq_abs] using hg t ht
  have hb := weak_regularized_growth (hurwitzEvenFEPair a)
    hp₁ hp₂ hC₁.le hC₂.le hf' hg' (s / 2)
  rw [completedHurwitzZetaEven₀, norm_div, norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simpa [hurwitzEvenFEPair] using hb

theorem completed_odd_growth (a : UnitAddCircle) :
    ∃ p₁ > 0, ∃ p₂ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∀ s : ℂ,
      ‖completedHurwitzZetaOdd a s‖ ≤
        (C₁ * tailGrowth p₁ ((s + 1) / 2) +
          C₂ * tailGrowth p₂ ((3 : ℂ) / 2 - (s + 1) / 2)) / 2 := by
  obtain ⟨p₁, hp₁, C₁, hC₁, hf⟩ := odd_kernel_global_envelope a
  obtain ⟨p₂, hp₂, C₂, hC₂, hg⟩ := sin_kernel_global_envelope a
  refine ⟨p₁, hp₁, p₂, hp₂, C₁, hC₁, C₂, hC₂, fun s => ?_⟩
  have hf' : ∀ t : ℝ, 1 ≤ t → ‖(hurwitzOddFEPair a).f t‖ ≤ C₁ * Real.exp (-p₁ * t) := by
    intro t ht
    simpa [hurwitzOddFEPair, norm_real, Real.norm_eq_abs] using hf t ht
  have hg' : ∀ t : ℝ, 1 ≤ t → ‖(hurwitzOddFEPair a).g t‖ ≤ C₂ * Real.exp (-p₂ * t) := by
    intro t ht
    simpa [hurwitzOddFEPair, norm_real, Real.norm_eq_abs] using hg t ht
  have hb := strong_mellin_growth (hurwitzOddFEPair a)
    (isStrong_hurwitzOddFEPair a) hp₁ hp₂ hC₁.le hC₂.le hf' hg' ((s + 1) / 2)
  rw [completedHurwitzZetaOdd, norm_div, norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simpa [hurwitzOddFEPair] using hb

end SiegelZerosAwei.Workers.W01

end

section

namespace SiegelZerosAwei.Workers.W01

open Complex HurwitzZeta

noncomputable def radiusLog (s : ℂ) : ℝ := (‖s‖ + 5) * (1 + Real.log (‖s‖ + 5))

theorem radiusLog_ge_one (s : ℂ) : 1 ≤ radiusLog s := by
  have hn := norm_nonneg s
  have hl : 0 ≤ Real.log (‖s‖ + 5) := Real.log_nonneg (by linarith)
  dsimp [radiusLog]
  nlinarith

theorem tailGrowth_le_radiusLog (p : ℝ) {z s : ℂ} (hz : ‖z‖ ≤ ‖s‖ + 2) :
    tailGrowth p z ≤ Real.exp ((|Real.log (1 / p)| + 1) * radiusLog s) := by
  have hn := norm_nonneg s
  have hnz := norm_nonneg z
  have ha := abs_nonneg (Real.log (1 / p))
  have hlz : 0 ≤ Real.log (‖z‖ + 3) := Real.log_nonneg (by linarith)
  have hl : 0 ≤ Real.log (‖s‖ + 5) := Real.log_nonneg (by linarith)
  have hlog : Real.log (‖z‖ + 3) ≤ Real.log (‖s‖ + 5) :=
    Real.log_le_log (by positivity) (by linarith)
  have h1 := mul_le_mul_of_nonneg_right (show ‖z‖ + 2 ≤ ‖s‖ + 5 by linarith) ha
  have h2 := mul_le_mul (show ‖z‖ + 3 ≤ ‖s‖ + 5 by linarith) hlog hlz (by positivity)
  have hprod : 0 ≤ |Real.log (1 / p)| * ((‖s‖ + 5) * Real.log (‖s‖ + 5)) := by positivity
  apply Real.exp_le_exp.mpr
  dsimp [radiusLog]
  nlinarith

theorem coeff_tailGrowth_le (C p : ℝ) (hC : 0 ≤ C) {z s : ℂ}
    (hz : ‖z‖ ≤ ‖s‖ + 2) :
    C * tailGrowth p z ≤ Real.exp ((C + |Real.log (1 / p)| + 1) * radiusLog s) := by
  have hR := radiusLog_ge_one s
  have hce : C ≤ Real.exp (C * radiusLog s) := by
    have hmul : C ≤ C * radiusLog s := by nlinarith
    exact (hmul.trans (by linarith [Real.add_one_le_exp (C * radiusLog s)]))
  calc
    _ ≤ Real.exp (C * radiusLog s) * Real.exp ((|Real.log (1 / p)| + 1) * radiusLog s) :=
      mul_le_mul hce (tailGrowth_le_radiusLog p hz) (show 0 ≤ tailGrowth p z from (Real.exp_pos _).le) (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem pair_tailGrowth_le (C₁ C₂ p₁ p₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {z₁ z₂ s : ℂ} (h₁ : ‖z₁‖ ≤ ‖s‖ + 2) (h₂ : ‖z₂‖ ≤ ‖s‖ + 2) :
    (C₁ * tailGrowth p₁ z₁ + C₂ * tailGrowth p₂ z₂) / 2 ≤
      Real.exp ((C₁ + C₂ + |Real.log (1 / p₁)| + |Real.log (1 / p₂)| + 2) * radiusLog s) := by
  let A := C₁ + C₂ + |Real.log (1 / p₁)| + |Real.log (1 / p₂)| + 2
  have hR : 0 ≤ radiusLog s := (radiusLog_ge_one s).trans' zero_le_one
  have hb₁ : C₁ * tailGrowth p₁ z₁ ≤ Real.exp (A * radiusLog s) := by
    refine (coeff_tailGrowth_le C₁ p₁ hC₁ h₁).trans (Real.exp_le_exp.mpr ?_)
    apply mul_le_mul_of_nonneg_right _ hR
    dsimp [A]
    linarith [abs_nonneg (Real.log (1 / p₂))]
  have hb₂ : C₂ * tailGrowth p₂ z₂ ≤ Real.exp (A * radiusLog s) := by
    refine (coeff_tailGrowth_le C₂ p₂ hC₂ h₂).trans (Real.exp_le_exp.mpr ?_)
    apply mul_le_mul_of_nonneg_right _ hR
    dsimp [A]
    linarith [abs_nonneg (Real.log (1 / p₁))]
  change _ ≤ Real.exp (A * radiusLog s)
  linarith

theorem completed_even_radius_growth (a : UnitAddCircle) :
    ∃ A : ℝ, 0 < A ∧ ∀ s : ℂ,
      ‖completedHurwitzZetaEven₀ a s‖ ≤ Real.exp (A * radiusLog s) := by
  obtain ⟨p₁, hp₁, p₂, hp₂, C₁, hC₁, C₂, hC₂, hb⟩ := completed_even_growth a
  refine ⟨C₁ + C₂ + |Real.log (1 / p₁)| + |Real.log (1 / p₂)| + 2, by positivity, fun s => ?_⟩
  refine (hb s).trans (pair_tailGrowth_le C₁ C₂ p₁ p₂ hC₁.le hC₂.le ?_ ?_)
  · rw [norm_div, norm_ofNat]
    linarith [norm_nonneg s]
  · calc
      ‖(1 : ℂ) / 2 - s / 2‖ ≤ ‖(1 : ℂ) / 2‖ + ‖s / 2‖ := norm_sub_le _ _
      _ ≤ ‖s‖ + 2 := by simp only [norm_div, norm_one, norm_ofNat]; linarith [norm_nonneg s]

theorem completed_odd_radius_growth (a : UnitAddCircle) :
    ∃ A : ℝ, 0 < A ∧ ∀ s : ℂ,
      ‖completedHurwitzZetaOdd a s‖ ≤ Real.exp (A * radiusLog s) := by
  obtain ⟨p₁, hp₁, p₂, hp₂, C₁, hC₁, C₂, hC₂, hb⟩ := completed_odd_growth a
  refine ⟨C₁ + C₂ + |Real.log (1 / p₁)| + |Real.log (1 / p₂)| + 2, by positivity, fun s => ?_⟩
  have hsn : ‖s + 1‖ ≤ ‖s‖ + 1 := by simpa using norm_add_le s 1
  refine (hb s).trans (pair_tailGrowth_le C₁ C₂ p₁ p₂ hC₁.le hC₂.le ?_ ?_)
  · rw [norm_div, norm_ofNat]
    linarith [norm_nonneg s]
  · calc
      ‖(3 : ℂ) / 2 - (s + 1) / 2‖ ≤ ‖(3 : ℂ) / 2‖ + ‖(s + 1) / 2‖ := norm_sub_le _ _
      _ ≤ ‖s‖ + 2 := by simp only [norm_div, norm_ofNat]; linarith [norm_nonneg s]

end SiegelZerosAwei.Workers.W01

end

section

namespace SiegelZerosAwei.Workers.W01

open Complex HurwitzZeta Finset

theorem completed_norm_le_common_bound {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) {E : ℝ}
    (he : ∀ j : ZMod q, ‖completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s‖ ≤ E)
    (ho : ∀ j : ZMod q, ‖completedHurwitzZetaOdd (ZMod.toAddCircle j) s‖ ≤ E) :
    ‖χ.completedLFunction s‖ ≤ 2 * (q : ℝ) * ‖(q : ℂ) ^ (-s)‖ * E := by
  have he' : ‖∑ j : ZMod q, χ j * completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s‖ ≤ (q : ℝ) * E := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : ZMod q, E := by
        apply sum_le_sum
        intro j _
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (χ.norm_le_one j) (norm_nonneg _)).trans (by simpa using he j)
      _ = _ := by simp [ZMod.card, nsmul_eq_mul]
  have ho' : ‖∑ j : ZMod q, χ j * completedHurwitzZetaOdd (ZMod.toAddCircle j) s‖ ≤ (q : ℝ) * E := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : ZMod q, E := by
        apply sum_le_sum
        intro j _
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (χ.norm_le_one j) (norm_nonneg _)).trans (by simpa using ho j)
      _ = _ := by simp [ZMod.card, nsmul_eq_mul]
  rw [completed_eq_regularized χ hχ s, ZMod.completedLFunction₀]
  calc
    _ ≤ ‖(q : ℂ) ^ (-s)‖ * ‖∑ j : ZMod q, χ j * completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s‖ +
        ‖(q : ℂ) ^ (-s)‖ * ‖∑ j : ZMod q, χ j * completedHurwitzZetaOdd (ZMod.toAddCircle j) s‖ := by
      simpa only [norm_mul] using norm_add_le
        ((q : ℂ) ^ (-s) * ∑ j : ZMod q, χ j * completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s)
        ((q : ℂ) ^ (-s) * ∑ j : ZMod q, χ j * completedHurwitzZetaOdd (ZMod.toAddCircle j) s)
    _ ≤ ‖(q : ℂ) ^ (-s)‖ * ((q : ℝ) * E) + ‖(q : ℂ) ^ (-s)‖ * ((q : ℝ) * E) :=
      add_le_add (mul_le_mul_of_nonneg_left he' (norm_nonneg _))
        (mul_le_mul_of_nonneg_left ho' (norm_nonneg _))
    _ = _ := by ring

theorem completed_radius_growth {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ s : ℂ, ‖χ.completedLFunction s‖ ≤ Real.exp (A * radiusLog s) := by
  classical
  choose Ae hAe hbe using (fun j : ZMod q => completed_even_radius_growth (ZMod.toAddCircle j))
  choose Ao hAo hbo using (fun j : ZMod q => completed_odd_radius_growth (ZMod.toAddCircle j))
  let B : ℝ := (∑ j : ZMod q, Ae j) + ∑ j : ZMod q, Ao j
  have hse : 0 ≤ ∑ j : ZMod q, Ae j := sum_nonneg (fun j _ => (hAe j).le)
  have hso : 0 ≤ ∑ j : ZMod q, Ao j := sum_nonneg (fun j _ => (hAo j).le)
  have hB : 0 ≤ B := add_nonneg hse hso
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let A := B + |Real.log (q : ℝ)| + 2 * (q : ℝ) + 1
  refine ⟨A, by dsimp [A]; positivity, fun s => ?_⟩
  have hR := radiusLog_ge_one s
  have hR0 : 0 ≤ radiusLog s := le_trans zero_le_one hR
  have he : ∀ j : ZMod q, ‖completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s‖ ≤ Real.exp (B * radiusLog s) := by
    intro j
    refine (hbe j s).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hR0))
    exact (single_le_sum (fun i _ => (hAe i).le) (mem_univ j)).trans (le_add_of_nonneg_right hso)
  have ho : ∀ j : ZMod q, ‖completedHurwitzZetaOdd (ZMod.toAddCircle j) s‖ ≤ Real.exp (B * radiusLog s) := by
    intro j
    refine (hbo j s).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hR0))
    exact (single_le_sum (fun i _ => (hAo i).le) (mem_univ j)).trans (le_add_of_nonneg_left hse)
  have hnormR : ‖s‖ ≤ radiusLog s := by
    have hl : 0 ≤ Real.log (‖s‖ + 5) := Real.log_nonneg (by linarith [norm_nonneg s])
    dsimp [radiusLog]
    nlinarith [norm_nonneg s]
  have hpow : ‖(q : ℂ) ^ (-s)‖ ≤ Real.exp (|Real.log (q : ℝ)| * radiusLog s) := by
    rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hq, Real.rpow_def_of_pos hq]
    apply Real.exp_le_exp.mpr
    have hr : |(-s).re| ≤ ‖s‖ := by simpa using abs_re_le_norm (-s)
    have h1 : Real.log (q : ℝ) * (-s).re ≤ |Real.log (q : ℝ)| * |(-s).re| :=
      (le_abs_self _).trans_eq (abs_mul _ _)
    exact h1.trans (mul_le_mul_of_nonneg_left (hr.trans hnormR) (abs_nonneg _))
  have hc : 2 * (q : ℝ) ≤ Real.exp ((2 * (q : ℝ)) * radiusLog s) := by
    have hm : 2 * (q : ℝ) ≤ (2 * (q : ℝ)) * radiusLog s := by nlinarith
    linarith [Real.add_one_le_exp ((2 * (q : ℝ)) * radiusLog s)]
  calc
    _ ≤ 2 * (q : ℝ) * ‖(q : ℂ) ^ (-s)‖ * Real.exp (B * radiusLog s) :=
      completed_norm_le_common_bound χ hχ s he ho
    _ ≤ (Real.exp ((2 * (q : ℝ)) * radiusLog s) *
        Real.exp (|Real.log (q : ℝ)| * radiusLog s)) * Real.exp (B * radiusLog s) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul hc hpow (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp ((B + |Real.log (q : ℝ)| + 2 * (q : ℝ)) * radiusLog s) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (A * radiusLog s) := by
      apply Real.exp_le_exp.mpr
      dsimp [A]
      nlinarith

end SiegelZerosAwei.Workers.W01

end

section

namespace SiegelZerosAwei.Workers.W01

open Complex

theorem radiusLog_le_standard (s : ℂ) :
    radiusLog s ≤ 35 * ((1 + ‖s‖) * Real.log (2 + ‖s‖)) := by
  have hn := norm_nonneg s
  have htwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hthree : Real.log 3 ≤ (2 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    norm_num at h ⊢
    exact h
  have hlower : (1 / 2 : ℝ) ≤ Real.log (2 + ‖s‖) :=
    htwo.trans (Real.log_le_log (by norm_num) (by linarith))
  have hshift : Real.log (‖s‖ + 5) ≤ 2 + Real.log (2 + ‖s‖) := by
    calc
      _ ≤ Real.log (3 * (2 + ‖s‖)) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 3 + Real.log (2 + ‖s‖) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ _ := by linarith
  have h1 : ‖s‖ + 5 ≤ 5 * (1 + ‖s‖) := by linarith
  have h2 : 1 + Real.log (‖s‖ + 5) ≤ 7 * Real.log (2 + ‖s‖) := by linarith
  have hpos : 0 ≤ 1 + Real.log (‖s‖ + 5) := by
    have h := Real.log_nonneg (show 1 ≤ ‖s‖ + 5 by linarith)
    linarith
  have hmul := mul_le_mul h1 h2 hpos (show 0 ≤ 5 * (1 + ‖s‖) by positivity)
  dsimp [radiusLog]
  nlinarith

theorem normalized_radius_growth {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ s : ℂ,
      ‖SiegelZerosAwei.W51.normalizedCompletion χ s‖ ≤ Real.exp (A * radiusLog s) := by
  obtain ⟨A, hA, hb⟩ := completed_radius_growth χ hχ
  refine ⟨A + |Real.log (q : ℝ)|, by positivity, fun s => ?_⟩
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hnormR : ‖s‖ ≤ radiusLog s := by
    have hl : 0 ≤ Real.log (‖s‖ + 5) := Real.log_nonneg (by linarith [norm_nonneg s])
    dsimp [radiusLog]
    nlinarith [norm_nonneg s]
  have hp : ‖(q : ℂ) ^ (s / 2)‖ ≤ Real.exp (|Real.log (q : ℝ)| * radiusLog s) := by
    rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hq, Real.rpow_def_of_pos hq]
    apply Real.exp_le_exp.mpr
    have hs : |(s / 2).re| ≤ radiusLog s := by
      refine (abs_re_le_norm (s / 2)).trans ?_
      rw [norm_div, norm_ofNat]
      linarith [norm_nonneg s]
    calc
      Real.log (q : ℝ) * (s / 2).re ≤ |Real.log (q : ℝ)| * |(s / 2).re| :=
        (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  rw [SiegelZerosAwei.W51.normalizedCompletion, norm_mul]
  calc
    _ ≤ Real.exp (|Real.log (q : ℝ)| * radiusLog s) * Real.exp (A * radiusLog s) :=
      mul_le_mul hp (hb s) (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem normalizedCompletion_order_one_growth {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
      ‖SiegelZerosAwei.W51.normalizedCompletion χ z‖ ≤
        Real.exp (C * (1 + ‖z‖) * Real.log (2 + ‖z‖)) := by
  obtain ⟨A, hA, hb⟩ := normalized_radius_growth χ hχ
  refine ⟨35 * A, by positivity, fun z => ?_⟩
  refine (hb z).trans (Real.exp_le_exp.mpr ?_)
  have h := mul_le_mul_of_nonneg_left (radiusLog_le_standard z) hA.le
  nlinarith

end SiegelZerosAwei.Workers.W01

end

section

namespace SiegelZerosAwei.W03

theorem differentiable_indexedGenusOneProduct {ι : Type*} (ρ : ι → ℂ)
    (hρ : ∀ i, ρ i ≠ 0) (hsquare : Summable (fun i => 1 / ‖ρ i‖ ^ 2))
    (hfar : ∀ R : ℝ, ∀ᶠ i in Filter.cofinite, R ≤ ‖ρ i‖) :
    Differentiable ℂ (fun z => ∏' i, genusOneFactor (ρ i) z) := by
  classical
  intro z
  have ht := multipliableLocallyUniformlyOn_genusOne ρ hρ hsquare
    (R := ‖z‖ + 1) (by positivity) (hfar (‖z‖ + 1))
  have hfinite : ∀ t : Finset ι,
      DifferentiableOn ℂ (fun w => ∏ i ∈ t, genusOneFactor (ρ i) w)
        (Metric.ball 0 (‖z‖ + 1)) := by
    intro t
    exact (Differentiable.fun_finsetProd
      (fun i _ => differentiable_genusOneFactor (ρ i))).differentiableOn
  have hd := ht.hasProdLocallyUniformlyOn.differentiableOn
    (Filter.Eventually.of_forall hfinite) Metric.isOpen_ball
  apply hd.differentiableAt
  apply Metric.isOpen_ball.mem_nhds
  simpa only [Metric.mem_ball, dist_zero_right] using lt_add_one ‖z‖

variable {q : ℕ} [NeZero q]

theorem actual_zero_inverse_square_summable (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hprimitive : χ.IsPrimitive) :
    Summable (fun i : W51.ZeroIndex χ => 1 / ‖W51.zeroValue χ i‖ ^ 2) := by
  obtain ⟨C, hC, hbound⟩ :=
    SiegelZerosAwei.Workers.W01.normalizedCompletion_order_one_growth χ hχ
  exact actual_zero_inverse_square_summable_of_growth χ hχ hprimitive hC.le hbound

noncomputable def zeroSubproduct (χ : DirichletCharacter ℂ q)
    (S : Set (W51.ZeroIndex χ)) (z : ℂ) : ℂ :=
  ∏' i : S, genusOneFactor (W51.zeroValue χ i.val) z

theorem zeroSubfamily_inverse_square_summable (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hprimitive : χ.IsPrimitive) (S : Set (W51.ZeroIndex χ)) :
    Summable (fun i : S => 1 / ‖W51.zeroValue χ i.val‖ ^ 2) :=
  (actual_zero_inverse_square_summable χ hχ hprimitive).subtype S

theorem zeroSubfamily_cofinite_far (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (S : Set (W51.ZeroIndex χ)) (R : ℝ) :
    ∀ᶠ i : S in Filter.cofinite, R ≤ ‖W51.zeroValue χ i.val‖ :=
  (Subtype.val_injective.tendsto_cofinite).eventually
    (W51.zeroValue_cofinite_far χ hχ R)

theorem differentiable_zeroSubproduct (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hprimitive : χ.IsPrimitive) (S : Set (W51.ZeroIndex χ)) :
    Differentiable ℂ (zeroSubproduct χ S) :=
  differentiable_indexedGenusOneProduct (fun i : S => W51.zeroValue χ i.val)
    (fun i => actual_zeroValue_ne_zero χ hχ hprimitive i.val)
    (zeroSubfamily_inverse_square_summable χ hχ hprimitive S)
    (zeroSubfamily_cofinite_far χ hχ S)

theorem zeroSubproduct_ne_zero (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hprimitive : χ.IsPrimitive) (S : Set (W51.ZeroIndex χ))
    {z : ℂ} (hz : ∀ i ∈ S, z ≠ W51.zeroValue χ i) : zeroSubproduct χ S z ≠ 0 :=
  genusOneProduct_ne_zero (fun i : S => W51.zeroValue χ i.val)
    (fun i => actual_zeroValue_ne_zero χ hχ hprimitive i.val)
    (zeroSubfamily_inverse_square_summable χ hχ hprimitive S)
    (fun i => hz i.val i.property)
    (zeroSubfamily_cofinite_far χ hχ S ‖z‖)

theorem multipliable_zeroSubproduct (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hprimitive : χ.IsPrimitive) (S : Set (W51.ZeroIndex χ)) (z : ℂ) :
    Multipliable (fun i : S => genusOneFactor (W51.zeroValue χ i.val) z) := by
  have ht := multipliableLocallyUniformlyOn_genusOne
    (fun i : S => W51.zeroValue χ i.val)
    (fun i => actual_zeroValue_ne_zero χ hχ hprimitive i.val)
    (zeroSubfamily_inverse_square_summable χ hχ hprimitive S)
    (R := ‖z‖ + 1) (by positivity)
    (zeroSubfamily_cofinite_far χ hχ S (‖z‖ + 1))
  exact ht.multipliable (by
    simpa only [Metric.mem_ball, dist_zero_right] using lt_add_one ‖z‖)

theorem deleted_root_subproduct_ne_zero (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hprimitive : χ.IsPrimitive)
    (r : {z : ℂ // W51.normalizedCompletion χ z = 0}) :
    zeroSubproduct χ {i : W51.ZeroIndex χ | i.1 ≠ r} r.val ≠ 0 := by
  apply zeroSubproduct_ne_zero χ hχ hprimitive
  intro i hi heq
  apply hi
  apply Subtype.val_injective
  exact heq.symm

end SiegelZerosAwei.W03

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

section

namespace SiegelZerosAwei.W03

open Filter Complex Real
open scoped Topology

theorem exp_le_norm_tprod_of_finite_log_lower {ι : Type*} (f : ι → ℂ)
    (hf : Multipliable f) (hne : ∀ i, f i ≠ 0) {b : ℝ}
    (hb : ∀ t : Finset ι, b ≤ Real.log ‖∏ i ∈ t, f i‖) :
    Real.exp b ≤ ‖∏' i, f i‖ := by
  have ht : Tendsto (fun t : Finset ι => ‖∏ i ∈ t, f i‖) atTop
      (𝓝 ‖∏' i, f i‖) := continuous_norm.continuousAt.tendsto.comp hf.hasProd
  apply ge_of_tendsto' ht
  intro t
  exact (Real.le_log_iff_exp_le
    (norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => hne i)))).mp (hb t)

theorem infinite_far_product_log_lower {ι : Type*} (ρ : ι → ℂ) (z : ℂ)
    (hρ : ∀ i, ρ i ≠ 0) (hfar : ∀ i, 3 * ‖z‖ ≤ ‖ρ i‖)
    (hsquare : Summable (fun i => 1 / ‖ρ i‖ ^ 2))
    (hprod : Multipliable (fun i => genusOneFactor (ρ i) z)) :
    -(6 * ∑' i, (‖z‖ / ‖ρ i‖) ^ 2) ≤
      Real.log ‖∏' i, genusOneFactor (ρ i) z‖ ∧
    (∏' i, genusOneFactor (ρ i) z) ≠ 0 := by
  have hzne : ∀ i, z ≠ ρ i := by
    intro i hi
    have hp : 0 < ‖ρ i‖ := norm_pos_iff.mpr (hρ i)
    have hh := hfar i
    rw [hi] at hh
    linarith
  have hrat : Summable (fun i => (‖z‖ / ‖ρ i‖) ^ 2) := by
    convert! hsquare.mul_left (‖z‖ ^ 2) using 1
    funext i
    ring
  have hbound : ∀ t : Finset ι,
      -(6 * ∑' i, (‖z‖ / ‖ρ i‖) ^ 2) ≤
        Real.log ‖∏ i ∈ t, genusOneFactor (ρ i) z‖ := by
    intro t
    have hfinite := SiegelZerosAwei.Workers.W01.finite_far_product_log_lower t ρ z
      (fun i _ => hρ i) (fun i _ => hfar i)
    have hsum := hrat.sum_le_tsum t (fun i _ => sq_nonneg (‖z‖ / ‖ρ i‖))
    linarith
  have he := exp_le_norm_tprod_of_finite_log_lower
    (fun i => genusOneFactor (ρ i) z) hprod
    (fun i => genusOneFactor_ne_zero (hρ i) (hzne i)) hbound
  have hn : 0 < ‖∏' i, genusOneFactor (ρ i) z‖ := (Real.exp_pos _).trans_le he
  exact ⟨(Real.le_log_iff_exp_le hn).mpr he, norm_pos_iff.mp hn⟩

theorem finite_near_product_log_lower {ι : Type*} (S : Finset ι) (ρ : ι → ℂ)
    {z : ℂ} {r d B : ℝ} (hd : 0 < d) (hz : ‖z‖ = r)
    (hρ : ∀ i ∈ S, ρ i ≠ 0) (hupper : ∀ i ∈ S, ‖ρ i‖ ≤ B)
    (hsep : ∀ i ∈ S, d ≤ |r - ‖ρ i‖|) :
    (S.card : ℝ) * (Real.log d - Real.log B) - r * (∑ i ∈ S, 1 / ‖ρ i‖) ≤
      Real.log ‖∏ i ∈ S, genusOneFactor (ρ i) z‖ ∧
    (∏ i ∈ S, genusOneFactor (ρ i) z) ≠ 0 := by
  have hzne : ∀ i ∈ S, z ≠ ρ i := by
    intro i hi he
    have hh := hsep i hi
    rw [← he, hz, sub_self, abs_zero] at hh
    linarith
  have hnonzero : (∏ i ∈ S, genusOneFactor (ρ i) z) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i hi => genusOneFactor_ne_zero (hρ i hi) (hzne i hi))
  refine ⟨?_, hnonzero⟩
  rw [norm_prod, Real.log_prod (fun i hi => norm_ne_zero_iff.mpr
    (genusOneFactor_ne_zero (hρ i hi) (hzne i hi)))]
  have hs := Finset.sum_le_sum (fun i hi =>
    show Real.log d - Real.log B - r / ‖ρ i‖ ≤
      Real.log ‖genusOneFactor (ρ i) z‖ from by
      have hlog := Real.log_le_log (norm_pos_iff.mpr (hρ i hi)) (hupper i hi)
      have hh := SiegelZerosAwei.Workers.W01.log_norm_genusOneFactor_lower
        (hρ i hi) hd hz (hsep i hi)
      linarith)
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv, one_mul, Finset.mul_sum, mul_sub] using hs

variable {q : ℕ} [NeZero q]

theorem actual_canonicalProduct_near_far_lower (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hprimitive : χ.IsPrimitive)
    {R r d : ℝ} (hR : 0 < R) (hr : R ≤ r ∧ r ≤ 2 * R) (hd : 0 < d)
    {z : ℂ} (hz : ‖z‖ = r)
    (hsep : ∀ i ∈ zeroIndexFinset χ hχ (6 * R),
      d ≤ |r - ‖W51.zeroValue χ i‖|) :
    let S := zeroIndexFinset χ hχ (6 * R)
    (S.card : ℝ) * (Real.log d - Real.log (6 * R)) -
        r * (∑ i ∈ S, 1 / ‖W51.zeroValue χ i‖) -
        6 * r ^ 2 * (∑' i : {i : W51.ZeroIndex χ // i ∉ S},
          1 / ‖W51.zeroValue χ i.val‖ ^ 2) ≤
      Real.log ‖W51.canonicalProduct χ z‖ ∧
    W51.canonicalProduct χ z ≠ 0 := by
  classical
  let S := zeroIndexFinset χ hχ (6 * R)
  change (S.card : ℝ) * (Real.log d - Real.log (6 * R)) -
      r * (∑ i ∈ S, 1 / ‖W51.zeroValue χ i‖) -
      6 * r ^ 2 * (∑' i : {i : W51.ZeroIndex χ // i ∉ S},
        1 / ‖W51.zeroValue χ i.val‖ ^ 2) ≤
      Real.log ‖W51.canonicalProduct χ z‖ ∧ W51.canonicalProduct χ z ≠ 0
  have hnear := finite_near_product_log_lower S (W51.zeroValue χ)
    (z := z) (r := r) (d := d) (B := 6 * R) hd hz
    (fun i _ => actual_zeroValue_ne_zero χ hχ hprimitive i)
    (fun i hi => (mem_zeroIndexFinset χ hχ (6 * R) i).mp hi) hsep
  have hfar : ∀ i : {i : W51.ZeroIndex χ // i ∉ S},
      3 * ‖z‖ ≤ ‖W51.zeroValue χ i.val‖ := by
    intro i
    have hh : ¬ ‖W51.zeroValue χ i.val‖ ≤ 6 * R := by
      intro hb
      exact i.property ((mem_zeroIndexFinset χ hχ (6 * R) i.val).mpr hb)
    rw [hz]
    calc
      3 * r ≤ 3 * (2 * R) :=
        mul_le_mul le_rfl hr.2 (hR.le.trans hr.1) (by norm_num)
      _ = 6 * R := by ring
      _ ≤ ‖W51.zeroValue χ i.val‖ := (lt_of_not_ge hh).le
  have htail := infinite_far_product_log_lower
    (fun i : {i : W51.ZeroIndex χ // i ∉ S} => W51.zeroValue χ i.val) z
    (fun i => actual_zeroValue_ne_zero χ hχ hprimitive i.val) hfar
    (zeroSubfamily_inverse_square_summable χ hχ hprimitive (S : Set (W51.ZeroIndex χ))ᶜ)
    (multipliable_zeroSubproduct χ hχ hprimitive (S : Set (W51.ZeroIndex χ))ᶜ z)
  have hhead : Multipliable
      (fun i : (S : Set (W51.ZeroIndex χ)) => genusOneFactor (W51.zeroValue χ i.val) z) :=
    multipliable_zeroSubproduct χ hχ hprimitive (S : Set (W51.ZeroIndex χ)) z
  have hsplit := Multipliable.tprod_mul_tprod_compl
    (f := fun i : W51.ZeroIndex χ => genusOneFactor (W51.zeroValue χ i) z)
    (s := (S : Set (W51.ZeroIndex χ))) hhead
    (multipliable_zeroSubproduct χ hχ hprimitive (S : Set (W51.ZeroIndex χ))ᶜ z)
  rw [Finset.tprod_subtype' S
    (fun i : W51.ZeroIndex χ => genusOneFactor (W51.zeroValue χ i) z)] at hsplit
  change (∏ i ∈ S, genusOneFactor (W51.zeroValue χ i) z) *
    (∏' i : {i : W51.ZeroIndex χ // i ∉ S}, genusOneFactor (W51.zeroValue χ i.val) z) =
      W51.canonicalProduct χ z at hsplit
  have hratio : (∑' i : {i : W51.ZeroIndex χ // i ∉ S},
      (‖z‖ / ‖W51.zeroValue χ i.val‖) ^ 2) =
      r ^ 2 * ∑' i : {i : W51.ZeroIndex χ // i ∉ S}, 1 / ‖W51.zeroValue χ i.val‖ ^ 2 := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    rw [hz]
    ring
  rw [hratio] at htail
  have hlog : Real.log ‖W51.canonicalProduct χ z‖ =
      Real.log ‖∏ i ∈ S, genusOneFactor (W51.zeroValue χ i) z‖ +
      Real.log ‖∏' i : {i : W51.ZeroIndex χ // i ∉ S},
        genusOneFactor (W51.zeroValue χ i.val) z‖ := by
    rw [← hsplit, norm_mul, Real.log_mul
      (norm_ne_zero_iff.mpr hnear.2) (norm_ne_zero_iff.mpr htail.2)]
  refine ⟨?_, ?_⟩
  · rw [hlog]
    nlinarith only [hnear.1, htail.1]
  · rw [← hsplit]
    exact mul_ne_zero hnear.2 htail.2

end SiegelZerosAwei.W03

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

section

namespace SiegelZerosAwei.W03

theorem exists_entire_logarithm (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hne : ∀ z, f z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, f z = Complex.exp (g z) := by
  have hlog : Differentiable ℂ (logDeriv f) := by
    intro z
    exact ((hf.analyticAt z).deriv.differentiableAt).div (hf z) (hne z)
  obtain ⟨g, hg⟩ := hlog.isExactOn_univ
  have hg' : ∀ z, HasDerivAt g (logDeriv f z) z := fun z => hg z (Set.mem_univ z)
  have hgd : Differentiable ℂ g := fun z => (hg' z).differentiableAt
  have he : Differentiable ℂ (fun z => Complex.exp (g z)) := hgd.cexp
  have heq : Set.EqOn (logDeriv f) (logDeriv (fun z => Complex.exp (g z))) Set.univ := by
    intro z _
    have hd := (hg' z).cexp
    rw [logDeriv_apply (fun z => Complex.exp (g z)), hd.deriv]
    simp [Complex.exp_ne_zero]
  obtain ⟨c, hc, hfc⟩ :=
    (logDeriv_eqOn_iff hf.differentiableOn he.differentiableOn
      isOpen_univ isPreconnected_univ (fun z _ => Complex.exp_ne_zero (g z))
      (fun z _ => hne z)).mp heq
  refine ⟨fun z => Complex.log c + g z, hgd.const_add _, ?_⟩
  intro z
  rw [Complex.exp_add, Complex.exp_log hc]
  simpa only [Pi.smul_apply, smul_eq_mul] using hfc (Set.mem_univ z)

end SiegelZerosAwei.W03

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

section

namespace SiegelZerosAwei.W51

open Filter Set
open scoped Topology

variable {q : ℕ} [NeZero q]

noncomputable def normalizedQuotient (χ : DirichletCharacter ℂ q) (P : ℂ → ℂ) : ℂ → ℂ :=
  toMeromorphicNFOn (normalizedCompletion χ / P) univ

theorem normalizedQuotient_meromorphic (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (P : ℂ → ℂ) (hP : Differentiable ℂ P) :
    MeromorphicOn (normalizedCompletion χ / P) univ := by
  intro z _
  exact ((differentiable_normalizedCompletion χ hχ).analyticAt z).meromorphicAt.div
    (hP.analyticAt z).meromorphicAt

theorem meromorphicOrderAt_normalizedQuotient_eq_zero
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (P : ℂ → ℂ)
    (hP : Differentiable ℂ P)
    (horders : ∀ z, analyticOrderAt P z = analyticOrderAt (normalizedCompletion χ) z)
    (z : ℂ) : meromorphicOrderAt (normalizedQuotient χ P) z = 0 := by
  have hf := (differentiable_normalizedCompletion χ hχ).analyticAt z
  have hp := hP.analyticAt z
  have hm := normalizedQuotient_meromorphic χ hχ P hP
  unfold normalizedQuotient
  rw [meromorphicOrderAt_toMeromorphicNFOn hm (mem_univ z),
    meromorphicOrderAt_div hf.meromorphicAt hp.meromorphicAt,
    hf.meromorphicOrderAt_eq, hp.meromorphicOrderAt_eq, horders]
  rw [← natCast_order_normalizedCompletion χ hχ z]
  simp

theorem normalizedQuotient_entire_ne_zero
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (P : ℂ → ℂ)
    (hP : Differentiable ℂ P)
    (horders : ∀ z, analyticOrderAt P z = analyticOrderAt (normalizedCompletion χ) z) :
    Differentiable ℂ (normalizedQuotient χ P) ∧
      ∀ z, normalizedQuotient χ P z ≠ 0 := by
  have hnf : MeromorphicNFOn (normalizedQuotient χ P) univ :=
    meromorphicNFOn_toMeromorphicNFOn _ _
  have ho := meromorphicOrderAt_normalizedQuotient_eq_zero χ hχ P hP horders
  constructor
  · intro z
    exact ((hnf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
      (by rw [ho])).differentiableAt
  · intro z
    exact (hnf (mem_univ z)).meromorphicOrderAt_eq_zero_iff.mp (ho z)

theorem normalizedQuotient_eq_div (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (P : ℂ → ℂ) (hP : Differentiable ℂ P) {z : ℂ} (hz : P z ≠ 0) :
    normalizedQuotient χ P z = normalizedCompletion χ z / P z := by
  have ha := ((differentiable_normalizedCompletion χ hχ).analyticAt z).div
    (hP.analyticAt z) hz
  unfold normalizedQuotient
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt
    (normalizedQuotient_meromorphic χ hχ P hP) (mem_univ z),
    toMeromorphicNFAt_eq_self.mpr ha.meromorphicNFAt]
  rfl

theorem normalizedQuotient_mul (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (P : ℂ → ℂ) (hP : Differentiable ℂ P)
    (horders : ∀ z, analyticOrderAt P z = analyticOrderAt (normalizedCompletion χ) z)
    (z : ℂ) : normalizedQuotient χ P z * P z = normalizedCompletion χ z := by
  by_cases hz : P z = 0
  · have ho : analyticOrderAt (normalizedCompletion χ) z ≠ 0 := by
      rw [← horders]
      exact (hP.analyticAt z).analyticOrderAt_ne_zero.mpr hz
    have hfz := apply_eq_zero_of_analyticOrderAt_ne_zero ho
    simp only [hz, hfz, mul_zero]
  · rw [normalizedQuotient_eq_div χ hχ P hP hz, div_mul_cancel₀ _ hz]

theorem exists_entire_logarithm_normalizedQuotient
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (P : ℂ → ℂ)
    (hP : Differentiable ℂ P)
    (horders : ∀ z, analyticOrderAt P z = analyticOrderAt (normalizedCompletion χ) z) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ z, normalizedCompletion χ z = Complex.exp (g z) * P z := by
  obtain ⟨hd, hn⟩ := normalizedQuotient_entire_ne_zero χ hχ P hP horders
  obtain ⟨g, hg, heq⟩ := W03.exists_entire_logarithm (normalizedQuotient χ P) hd hn
  refine ⟨g, hg, fun z => ?_⟩
  rw [← heq]
  exact (normalizedQuotient_mul χ hχ P hP horders z).symm

end SiegelZerosAwei.W51

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

section

namespace SiegelZerosAwei.Workers.W01

open Complex Filter
open scoped Topology

theorem affine_of_factorization_circle_data {f P g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hfact : ∀ z : ℂ, f z = Complex.exp (g z) * P z)
    {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) * Real.log (2 + ‖z‖)))
    (R r L : ℕ → ℝ) (hR : ∀ n, 0 < R n) (hrlo : ∀ n, R n ≤ r n)
    (hrhi : ∀ n, r n ≤ 2 * R n) (hRtop : Tendsto R atTop atTop)
    (hL : ∀ n, 0 ≤ L n)
    (hLlim : Tendsto (fun n => L n / (R n) ^ 2) atTop (𝓝 0))
    (hP : ∀ n, ∀ z : ℂ, ‖z‖ = r n → P z ≠ 0)
    (hmin : ∀ n, ∀ z : ℂ, ‖z‖ = r n → -L n ≤ Real.log ‖P z‖) :
    ∃ a b : ℂ, ∀ z : ℂ, g z = a + b * z := by
  let Q : ℕ → ℝ := fun n => 12 * C * ((1 + R n) * (Real.log (2 + R n)) ^ 2) + L n + 1
  have hr : ∀ n, 0 < r n := fun n => (hR n).trans_le (hrlo n)
  have hprof : ∀ n, 0 ≤ (1 + R n) * (Real.log (2 + R n)) ^ 2 := by
    intro n
    have := hR n
    positivity
  have hQ : ∀ n, 0 < Q n := by
    intro n
    dsimp [Q]
    have hp := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) hC) (hprof n)
    linarith [hL n]
  have hrTop : Tendsto r atTop atTop := tendsto_atTop_mono hrlo hRtop
  have hbound : ∀ n, ∀ z : ℂ, ‖z‖ = r n → (g z).re ≤ Q n := by
    intro n z hz
    have hfz : ‖f z‖ ≤ Real.exp (C * (1 + r n) * Real.log (2 + r n)) := by simpa only [hz] using hf z
    have hreal := re_logFactor_le_of_product_lower (hfact z) (hP n z hz) hfz (hmin n z hz)
    have hab := mul_le_mul_of_nonneg_left
      (doubled_radius_growth_le_logSquare (hR n).le (hr n).le (hrhi n)) hC
    dsimp [Q]
    nlinarith
  have hi : Tendsto (fun n => 1 / (R n) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_apply, one_div, inv_pow, zero_pow two_ne_zero] using
      (tendsto_inv_atTop_zero.comp hRtop).pow 2
  have hqR : Tendsto (fun n => Q n / (R n) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    have hp := (tendsto_logSquare_profile_div_sq.comp hRtop).const_mul (12 * C)
    have hsum := (hp.add hLlim).add hi
    have he : (fun n => 12 * C * ((1 + R n) * Real.log (2 + R n) ^ 2 / R n ^ 2) +
        L n / R n ^ 2 + 1 / R n ^ 2) = (fun n => Q n / R n ^ 2) := by
      funext n
      dsimp [Q]
      ring
    simpa only [Function.comp_apply, mul_zero, add_zero, he] using hsum
  have hqr : Tendsto (fun n => Q n / (r n) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    apply squeeze_zero (fun n => div_nonneg (hQ n).le (sq_nonneg _)) _ hqR
    intro n
    apply div_le_div_of_nonneg_left (hQ n).le (sq_pos_of_pos (hR n))
    exact pow_le_pow_left₀ (hR n).le (hrlo n) 2
  exact affine_of_re_circle_bounds hg r Q hr hQ hrTop hbound hqr

end SiegelZerosAwei.Workers.W01

end

section

namespace SiegelZerosAwei.Workers.W01

open Complex Filter
open scoped Topology

theorem tendsto_dyadic_logSquare_bound (A : ℝ) :
    Tendsto (fun k : ℕ => (A * ((k : ℝ) + 4) ^ 2 * (2 : ℝ) ^ k) / ((2 : ℝ) ^ k) ^ 2)
      atTop (𝓝 0) := by
  have h2 : Summable (fun k : ℕ => (k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (r := (1 / 2 : ℝ)) (by norm_num)
  have h1 : Summable (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 2 : ℝ)) (by norm_num)
  have hs : Summable (fun k : ℕ => A * ((k : ℝ) + 4) ^ 2 * (1 / 2 : ℝ) ^ k) := by
    convert! ((h2.add (h1.mul_left 8)).add (summable_geometric_two.mul_left 16)).mul_left A using 1
    funext k
    ring
  have he : (fun k : ℕ => A * ((k : ℝ) + 4) ^ 2 * (1 / 2 : ℝ) ^ k) =
      (fun k : ℕ => (A * ((k : ℝ) + 4) ^ 2 * (2 : ℝ) ^ k) / ((2 : ℝ) ^ k) ^ 2) := by
    funext k
    rw [div_pow, one_pow]
    field_simp
  rw [← he]
  exact hs.tendsto_atTop_zero

theorem affine_of_factorization_dyadic_minimum {f P g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hfact : ∀ z : ℂ, f z = Complex.exp (g z) * P z)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hf : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) * Real.log (2 + ‖z‖)))
    (hmin : ∀ᶠ k : ℕ in atTop, ∃ r : ℝ, (2 : ℝ) ^ k ≤ r ∧ r ≤ 2 * (2 : ℝ) ^ k ∧
      ∀ z : ℂ, ‖z‖ = r → P z ≠ 0 ∧
        -(A * ((k : ℝ) + 4) ^ 2 * (2 : ℝ) ^ k) ≤ Real.log ‖P z‖) :
    ∃ a b : ℂ, ∀ z : ℂ, g z = a + b * z := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp hmin
  choose r hrlo hrhi hcircle using (fun n : ℕ => hN (n + N) (Nat.le_add_left N n))
  apply affine_of_factorization_circle_data hg hfact hC hf
    (fun n => (2 : ℝ) ^ (n + N)) r
    (fun n => A * (((n + N : ℕ) : ℝ) + 4) ^ 2 * (2 : ℝ) ^ (n + N))
    (fun n => by positivity) hrlo hrhi
  · exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat N)
  · intro n
    positivity
  · exact (tendsto_dyadic_logSquare_bound A).comp (tendsto_add_atTop_nat N)
  · intro n z hz
    exact (hcircle n z hz).1
  · intro n z hz
    exact (hcircle n z hz).2

end SiegelZerosAwei.Workers.W01

end

section

namespace SiegelZerosAwei.W51

variable {q : ℕ} [NeZero q]

theorem zeroSubproduct_univ (χ : DirichletCharacter ℂ q) :
    W03.zeroSubproduct χ Set.univ = canonicalProduct χ := by
  funext z
  exact tprod_univ (fun i : ZeroIndex χ => W03.genusOneFactor (zeroValue χ i) z)

theorem differentiable_canonicalProduct (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hprimitive : χ.IsPrimitive) :
    Differentiable ℂ (canonicalProduct χ) := by
  rw [← zeroSubproduct_univ]
  exact W03.differentiable_zeroSubproduct χ hχ hprimitive Set.univ

theorem canonicalProduct_ne_zero_of_normalizedCompletion_ne_zero
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hprimitive : χ.IsPrimitive)
    {z : ℂ} (hz : normalizedCompletion χ z ≠ 0) : canonicalProduct χ z ≠ 0 := by
  rw [← zeroSubproduct_univ]
  apply W03.zeroSubproduct_ne_zero χ hχ hprimitive
  intro i _ heq
  apply hz
  rw [heq]
  exact zeroValue_is_zero χ i

theorem analyticOrderAt_canonicalProduct (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hprimitive : χ.IsPrimitive) (z : ℂ) :
    analyticOrderAt (canonicalProduct χ) z = analyticOrderAt (normalizedCompletion χ) z := by
  by_cases hz : normalizedCompletion χ z = 0
  · let r : {z : ℂ // normalizedCompletion χ z = 0} := ⟨z, hz⟩
    have hr : r.val ≠ 0 := by
      intro hzero
      have hpos := (normalizedCompletion_zero_mem_strip χ hχ hprimitive r.property).1
      simp only [hzero, Complex.zero_re, lt_self_iff_false] at hpos
    have htail : ∀ w, Multipliable (fun i : {i : ZeroIndex χ // i.1 ≠ r} =>
        W03.genusOneFactor (zeroValue χ i.val) w) :=
      W03.multipliable_zeroSubproduct χ hχ hprimitive {i | i.1 ≠ r}
    have hd : Differentiable ℂ (deletedRootProduct χ r) :=
      W03.differentiable_zeroSubproduct χ hχ hprimitive {i | i.1 ≠ r}
    have hne : deletedRootProduct χ r r.val ≠ 0 :=
      W03.deleted_root_subproduct_ne_zero χ hχ hprimitive r
    exact analyticOrderAt_canonicalProduct_at_root χ hχ r hr htail (hd.analyticAt r.val) hne
  · rw [analyticOrderAt_eq_zero.mpr (Or.inr
      (canonicalProduct_ne_zero_of_normalizedCompletion_ne_zero χ hχ hprimitive hz)),
      analyticOrderAt_eq_zero.mpr (Or.inr hz)]

theorem exists_entire_canonicalFactorization (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hprimitive : χ.IsPrimitive) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ z, normalizedCompletion χ z = Complex.exp (g z) * canonicalProduct χ z :=
  exists_entire_logarithm_normalizedQuotient χ hχ (canonicalProduct χ)
    (differentiable_canonicalProduct χ hχ hprimitive)
    (analyticOrderAt_canonicalProduct χ hχ hprimitive)

end SiegelZerosAwei.W51

end

section

namespace SiegelZerosAwei.W03

open Filter
open scoped Topology

variable {q : ℕ} [NeZero q]

theorem actual_dyadic_count_bound (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hprimitive : χ.IsPrimitive) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      ({i : W51.ZeroIndex χ | ‖W51.zeroValue χ i‖ ≤ (2 : ℝ) ^ k}.ncard : ℝ) ≤
        C * ((k : ℝ) + 1) * (2 : ℝ) ^ k := by
  obtain ⟨C, hC, hg⟩ :=
    SiegelZerosAwei.Workers.W01.normalizedCompletion_order_one_growth χ hχ
  refine ⟨(6 * C + |Real.log ‖W51.normalizedCompletion χ 0‖|) / Real.log 2,
    by positivity, fun k => ?_⟩
  exact dyadic_count_bound_of_jensen
    (fun R => ({i : W51.ZeroIndex χ | ‖W51.zeroValue χ i‖ ≤ R}.ncard : ℝ)) hC.le
    (fun R hR => actual_zero_count_le_of_growth χ hχ hprimitive hC.le hg hR) k

theorem actual_far_inverse_square_le (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {C : ℝ} (hC : 0 ≤ C)
    (hcount : ∀ k : ℕ,
      ({i : W51.ZeroIndex χ | ‖W51.zeroValue χ i‖ ≤ (2 : ℝ) ^ k}.ncard : ℝ) ≤
        C * ((k : ℝ) + 1) * (2 : ℝ) ^ k) (k : ℕ) :
    (∑' i : {i : W51.ZeroIndex χ // i ∉ zeroIndexFinset χ hχ (6 * (2 : ℝ) ^ k)},
      1 / ‖W51.zeroValue χ i.val‖ ^ 2) ≤ 4 * C * ((k : ℝ) + 3) / (2 : ℝ) ^ k := by
  classical
  apply Real.tsum_le_of_sum_le (fun i => by positivity)
  intro t
  have hh := WeightedTorusJets.W48.finite_tail_inverse_square_le (W51.zeroValue χ) C hC
    (W51.finite_zeroIndex_norm_le χ hχ) hcount (t.image Subtype.val) k (by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      have hn : ¬ ‖W51.zeroValue χ j.val‖ ≤ 6 * (2 : ℝ) ^ k := by
        intro hb
        exact j.property ((mem_zeroIndexFinset χ hχ (6 * (2 : ℝ) ^ k) j.val).mpr hb)
      have hp : 0 < (2 : ℝ) ^ k := by positivity
      linarith [lt_of_not_ge hn])
  rw [Finset.sum_image (fun _ _ _ _ h => Subtype.val_injective h)] at hh
  exact hh

theorem dyadic_minimum_arithmetic {C B k R r n d u t v : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hk : 0 ≤ k) (hR : 0 < R)
    (hr : 0 ≤ r ∧ r ≤ 2 * R) (hn0 : 0 ≤ n) (hu0 : 0 ≤ u) (ht0 : 0 ≤ t)
    (hn : n ≤ 8 * C * (k + 4) * R) (hd : -3 * (k + 1) ≤ d)
    (hu : u ≤ B + 2 * C * (k + 3) * (k + 4))
    (ht : t ≤ 4 * C * (k + 3) / R)
    (hv : n * d - r * u - 6 * r ^ 2 * t ≤ v) :
    -((124 * C + 2 * B + 1) * (k + 4) ^ 2 * R) ≤ v := by
  have hcount : -(24 * C * (k + 4) ^ 2 * R) ≤ n * d := by
    have hm := mul_le_mul_of_nonneg_right hn (show 0 ≤ 3 * (k + 1) by positivity)
    have hpoly : (k + 4) * (k + 1) ≤ (k + 4) ^ 2 := by nlinarith
    have hp := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ 24 * C * R by positivity)
    have hl := mul_le_mul_of_nonneg_left hd hn0
    nlinarith
  have hK : 1 ≤ (k + 4) ^ 2 := by nlinarith
  have hB' := mul_le_mul_of_nonneg_left hK hB
  have hpoly : (k + 3) * (k + 4) ≤ (k + 4) ^ 2 := by nlinarith
  have hC' := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ 2 * C by positivity)
  have hu' : u ≤ (B + 2 * C) * (k + 4) ^ 2 := by nlinarith
  have hnear : r * u ≤ (2 * B + 4 * C) * (k + 4) ^ 2 * R := by
    have hm := mul_le_mul hr.2 hu' hu0 (show 0 ≤ 2 * R by positivity)
    nlinarith
  have htail : 6 * r ^ 2 * t ≤ 96 * C * (k + 4) ^ 2 * R := by
    have hr2 : r ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ hr.1 hr.2 2
    have hm := mul_le_mul hr2 ht ht0 (show 0 ≤ (2 * R) ^ 2 by positivity)
    have heq : (2 * R) ^ 2 * (4 * C * (k + 3) / R) = 16 * C * (k + 3) * R := by
      field_simp [hR.ne']
      ring
    rw [heq] at hm
    have hpoly' : k + 3 ≤ (k + 4) ^ 2 := by nlinarith
    have hp := mul_le_mul_of_nonneg_left hpoly' (show 0 ≤ 96 * C * R by positivity)
    nlinarith
  nlinarith [mul_nonneg (sq_nonneg (k + 4)) hR.le]

theorem dyadic_log_separation_lower (k : ℕ) :
    -3 * ((k : ℝ) + 1) ≤
      Real.log (1 / ((2 : ℝ) ^ k) ^ 2) - Real.log (6 * (2 : ℝ) ^ k) := by
  have hL : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog : Real.log (6 * (2 : ℝ) ^ k) ≤ ((k : ℝ) + 3) * Real.log 2 := by
    calc
      _ ≤ Real.log (8 * (2 : ℝ) ^ k) := Real.log_le_log (by positivity) (by
        have hp : 0 ≤ (2 : ℝ) ^ k := by positivity
        nlinarith)
      _ = _ := by
        rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (by positivity),
          show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, Real.log_pow]
        push_cast
        ring
  have hrecip : Real.log (1 / ((2 : ℝ) ^ k) ^ 2) = -2 * (k : ℝ) * Real.log 2 := by
    rw [one_div, Real.log_inv, Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hrecip]
  have hm := mul_le_mul_of_nonneg_left hL (show 0 ≤ 3 * ((k : ℝ) + 1) by positivity)
  nlinarith

theorem actual_canonicalProduct_dyadic_minimum (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hprimitive : χ.IsPrimitive) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ k : ℕ in atTop, ∃ r : ℝ,
      (2 : ℝ) ^ k ≤ r ∧ r ≤ 2 * (2 : ℝ) ^ k ∧
      ∀ z : ℂ, ‖z‖ = r → W51.canonicalProduct χ z ≠ 0 ∧
        -(A * ((k : ℝ) + 4) ^ 2 * (2 : ℝ) ^ k) ≤
          Real.log ‖W51.canonicalProduct χ z‖ := by
  classical
  obtain ⟨C, hC, hcount⟩ := actual_dyadic_count_bound χ hχ hprimitive
  let B : ℝ := ∑ i ∈ (W51.finite_zeroIndex_norm_le χ hχ 1).toFinset,
    1 / ‖W51.zeroValue χ i‖
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => by positivity)
  refine ⟨124 * C + 2 * B + 1, by positivity, ?_⟩
  have hsep := WeightedTorusJets.W04.eventually_radius_avoiding_of_dyadic_count
    (W51.zeroValue χ) C (W51.finite_zeroIndex_norm_le χ hχ) hcount
  filter_upwards [hsep] with k hk
  obtain ⟨r, hr1, hr2, hrsep⟩ := hk
  refine ⟨r, hr1, hr2, fun z hz => ?_⟩
  let R : ℝ := 2 ^ k
  let S := zeroIndexFinset χ hχ (6 * R)
  have hR : 0 < R := by positivity
  have hSne : ∀ i ∈ S, ‖W51.zeroValue χ i‖ ≤ 6 * R := by
    intro i hi
    exact (mem_zeroIndexFinset χ hχ (6 * R) i).mp hi
  have hSupper : ∀ i ∈ S, ‖W51.zeroValue χ i‖ ≤ (2 : ℝ) ^ (k + 3) := by
    intro i hi
    have hh := hSne i hi
    rw [pow_add]
    norm_num
    change ‖W51.zeroValue χ i‖ ≤ (2 : ℝ) ^ k * 8
    dsimp only [R] at hh
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
  have hcard : (S.card : ℝ) ≤ 8 * C * ((k : ℝ) + 4) * R := by
    have hsset : (S : Set (W51.ZeroIndex χ)) ⊆
        {i : W51.ZeroIndex χ | ‖W51.zeroValue χ i‖ ≤ (2 : ℝ) ^ (k + 3)} := hSupper
    have hn := Set.ncard_le_ncard hsset
      (W51.finite_zeroIndex_norm_le χ hχ ((2 : ℝ) ^ (k + 3)))
    rw [Set.ncard_coe_finset] at hn
    have hh := (show (S.card : ℝ) ≤
        ({i : W51.ZeroIndex χ | ‖W51.zeroValue χ i‖ ≤ (2 : ℝ) ^ (k + 3)}.ncard : ℝ)
      from by exact_mod_cast hn).trans (hcount (k + 3))
    convert! hh using 1
    dsimp only [R]
    push_cast
    rw [pow_add]
    ring
  have hnear := WeightedTorusJets.W48.finite_near_reciprocal_le (W51.zeroValue χ)
    C hC.le (W51.finite_zeroIndex_norm_le χ hχ) hcount S (k + 3) hSupper
  have hnear' : (∑ i ∈ S, 1 / ‖W51.zeroValue χ i‖) ≤
      B + 2 * C * ((k : ℝ) + 3) * ((k : ℝ) + 4) := by
    convert! hnear using 1
    dsimp only [B]
    push_cast
    ring
  have htail := actual_far_inverse_square_le χ hχ hC.le hcount k
  have hlower := actual_canonicalProduct_near_far_lower χ hχ hprimitive hR ⟨hr1, hr2⟩
    (d := 1 / R ^ 2) (by positivity) hz (fun i hi => hrsep i (hSne i hi))
  refine ⟨hlower.2, ?_⟩
  apply dyadic_minimum_arithmetic hC.le hB (Nat.cast_nonneg k) hR
    ⟨le_trans hR.le hr1, hr2⟩ (by positivity)
    (Finset.sum_nonneg (fun i _ => by positivity))
    (tsum_nonneg (fun i => by positivity)) hcard (dyadic_log_separation_lower k)
    hnear' htail hlower.1

end SiegelZerosAwei.W03

end

section

namespace SiegelZerosAwei.Workers.W01

variable {q : ℕ} [NeZero q]

theorem normalizedCompletion_affine_factorization
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hprimitive : χ.IsPrimitive) :
    ∃ a b : ℂ, ∀ z : ℂ,
      SiegelZerosAwei.W51.normalizedCompletion χ z =
        Complex.exp (a + b * z) * SiegelZerosAwei.W51.canonicalProduct χ z := by
  obtain ⟨g, hg, hfact⟩ := SiegelZerosAwei.W51.exists_entire_canonicalFactorization χ hχ hprimitive
  obtain ⟨C, hC, hgrowth⟩ := normalizedCompletion_order_one_growth χ hχ
  obtain ⟨A, hA, hminimum⟩ := SiegelZerosAwei.W03.actual_canonicalProduct_dyadic_minimum χ hχ hprimitive
  obtain ⟨a, b, hab⟩ := affine_of_factorization_dyadic_minimum hg hfact hC.le hA.le hgrowth hminimum
  exact ⟨a, b, fun z => by rw [hfact z, hab z]⟩

end SiegelZerosAwei.Workers.W01

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

section

namespace SiegelZerosAwei.W51

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
theorem realCharacter_inv_eq_self (χ : DirichletCharacter ℂ q)
    (hreal : ∀ a : ZMod q, (χ a).im = 0) : χ⁻¹ = χ := by
  have hs : star χ = χ := by
    ext a
    exact Complex.conj_eq_iff_im.mpr (hreal a)
  exact (MulChar.star_eq_inv χ).symm.trans hs

theorem normalizedCompletion_reflection (χ : DirichletCharacter ℂ q)
    (hprimitive : χ.IsPrimitive) (hreal : ∀ a : ZMod q, (χ a).im = 0) (z : ℂ) :
    normalizedCompletion χ (1 - z) =
      DirichletCharacter.rootNumber χ * normalizedCompletion χ z := by
  simpa only [realCharacter_inv_eq_self χ hreal] using
    normalizedCompletion_one_sub χ hprimitive z

theorem analyticOrderAt_normalizedCompletion_reflection (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hprimitive : χ.IsPrimitive)
    (hreal : ∀ a : ZMod q, (χ a).im = 0) (z : ℂ) :
    analyticOrderAt (normalizedCompletion χ) (1 - z) =
      analyticOrderAt (normalizedCompletion χ) z := by
  have heq : normalizedCompletion χ ∘ (fun w : ℂ => 1 - w) =
      (fun _ : ℂ => DirichletCharacter.rootNumber χ) * normalizedCompletion χ := by
    funext w
    exact normalizedCompletion_reflection χ hprimitive hreal w
  have hslope : deriv (fun w : ℂ => 1 - w) z ≠ 0 := by
    have hd : HasDerivAt (fun w : ℂ => 1 - w) (-1) z :=
      (hasDerivAt_id z).const_sub (1 : ℂ)
    rw [hd.deriv]
    exact neg_ne_zero.mpr one_ne_zero
  rw [← analyticOrderAt_comp_of_deriv_ne_zero (f := normalizedCompletion χ)
    (by fun_prop : AnalyticAt ℂ (fun w : ℂ => 1 - w) z) hslope, heq,
    analyticOrderAt_mul analyticAt_const
      ((differentiable_normalizedCompletion χ hχ).analyticAt z),
    (analyticOrderAt_eq_zero (f := fun _ : ℂ => DirichletCharacter.rootNumber χ)
      (z₀ := z)).mpr (Or.inr (rootNumber_ne_zero χ hχ hprimitive)), zero_add]

def reflectionRootEquiv (χ : DirichletCharacter ℂ q)
    (hprimitive : χ.IsPrimitive) (hreal : ∀ a : ZMod q, (χ a).im = 0) :
    {z : ℂ // normalizedCompletion χ z = 0} ≃
      {z : ℂ // normalizedCompletion χ z = 0} where
  toFun r := ⟨1 - r.val, by rw [normalizedCompletion_reflection χ hprimitive hreal,
    r.property, mul_zero]⟩
  invFun r := ⟨1 - r.val, by rw [normalizedCompletion_reflection χ hprimitive hreal,
    r.property, mul_zero]⟩
  left_inv := by intro r; apply Subtype.ext; simp
  right_inv := by intro r; apply Subtype.ext; simp

def reflectionZeroIndexEquiv (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hprimitive : χ.IsPrimitive) (hreal : ∀ a : ZMod q, (χ a).im = 0) :
    ZeroIndex χ ≃ ZeroIndex χ :=
  Equiv.sigmaCongr (reflectionRootEquiv χ hprimitive hreal) (fun r =>
    Equiv.cast (congrArg Fin
      (congrArg ENat.toNat
        (analyticOrderAt_normalizedCompletion_reflection χ hχ hprimitive hreal r.val)).symm))

theorem real_zero_sum_at_one_eq_correction (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hprimitive : χ.IsPrimitive) (hreal : ∀ a : ZMod q, (χ a).im = 0) :
    (∑' i : ZeroIndex χ, ((1 - zeroValue χ i)⁻¹).re) =
      ∑' i : ZeroIndex χ, ((zeroValue χ i)⁻¹).re := by
  exact
    (reflectionZeroIndexEquiv χ hχ hprimitive hreal).tsum_eq
      (fun i : ZeroIndex χ => ((zeroValue χ i)⁻¹).re)

end SiegelZerosAwei.W51

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

section

namespace SiegelZerosAwei.W51

variable {q : ℕ} [NeZero q]

theorem normalizedCompletion_zero_ne (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hprimitive : χ.IsPrimitive) : normalizedCompletion χ 0 ≠ 0 := by
  intro hz
  have h := (normalizedCompletion_zero_mem_strip χ hχ hprimitive hz).1
  simp only [Complex.zero_re, lt_self_iff_false] at h

theorem actual_zero_sum_convergence (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hprimitive : χ.IsPrimitive) {z : ℂ} (hz : normalizedCompletion χ z ≠ 0) :
    Summable (fun i : ZeroIndex χ => (z - zeroValue χ i)⁻¹ + (zeroValue χ i)⁻¹) ∧
    Summable (fun i : ZeroIndex χ => ((zeroValue χ i)⁻¹).re) ∧
    Summable (fun i : ZeroIndex χ => ((z - zeroValue χ i)⁻¹).re) := by
  obtain ⟨C, hC, hgrowth⟩ :=
    SiegelZerosAwei.Workers.W01.normalizedCompletion_order_one_growth χ hχ
  exact W03.actual_zero_sums_summable_of_growth χ hχ hprimitive hC.le hgrowth hz

theorem logDeriv_canonicalProduct (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hprimitive : χ.IsPrimitive) {z : ℂ} (hz : normalizedCompletion χ z ≠ 0) :
    logDeriv (canonicalProduct χ) z =
      ∑' i : ZeroIndex χ, ((z - zeroValue χ i)⁻¹ + (zeroValue χ i)⁻¹) := by
  obtain ⟨C, hC, hgrowth⟩ :=
    SiegelZerosAwei.Workers.W01.normalizedCompletion_order_one_growth χ hχ
  exact W03.actual_canonicalProduct_logDeriv_of_growth χ hχ hprimitive hC.le hgrowth hz

theorem logDeriv_normalizedCompletion_one_eq_neg_zero
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hprimitive : χ.IsPrimitive)
    (hreal : ∀ a : ZMod q, (χ a).im = 0) :
    logDeriv (normalizedCompletion χ) 1 = -logDeriv (normalizedCompletion χ) 0 := by
  have heq : normalizedCompletion χ ∘ (fun w : ℂ => 1 - w) =
      (fun w : ℂ => DirichletCharacter.rootNumber χ * normalizedCompletion χ w) := by
    funext w
    exact normalizedCompletion_reflection χ hprimitive hreal w
  have h := congrArg (fun f : ℂ → ℂ => logDeriv f 0) heq
  change logDeriv (normalizedCompletion χ ∘ (fun w : ℂ => 1 - w)) 0 =
    logDeriv (fun w : ℂ => DirichletCharacter.rootNumber χ * normalizedCompletion χ w) 0 at h
  have hd : HasDerivAt (fun w : ℂ => 1 - w) (-1) 0 :=
    (hasDerivAt_id (0 : ℂ)).const_sub (1 : ℂ)
  rw [logDeriv_comp (f := normalizedCompletion χ) (g := fun w : ℂ => 1 - w)
    (differentiable_normalizedCompletion χ hχ (1 - 0)) hd.differentiableAt,
    logDeriv_const_mul 0 _ (rootNumber_ne_zero χ hχ hprimitive)] at h
  have hneg : -logDeriv (normalizedCompletion χ) 1 = logDeriv (normalizedCompletion χ) 0 := by
    simpa only [hd.deriv, sub_zero, mul_neg_one] using h
  calc
    logDeriv (normalizedCompletion χ) 1 = -(-logDeriv (normalizedCompletion χ) 1) := by simp
    _ = -logDeriv (normalizedCompletion χ) 0 := congrArg Neg.neg hneg

theorem logDeriv_normalizedCompletion_of_affine
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hprimitive : χ.IsPrimitive)
    (A B : ℂ)
    (haffine : ∀ z, normalizedCompletion χ z = Complex.exp (A + B * z) * canonicalProduct χ z)
    {z : ℂ} (hz : normalizedCompletion χ z ≠ 0) :
    logDeriv (normalizedCompletion χ) z = B +
      ∑' i : ZeroIndex χ, ((z - zeroValue χ i)⁻¹ + (zeroValue χ i)⁻¹) := by
  have hd : HasDerivAt (fun w : ℂ => Complex.exp (A + B * w))
      (Complex.exp (A + B * z) * B) z := by
    convert! (((hasDerivAt_id z).const_mul B).const_add A).cexp using 1; simp
  have he : logDeriv (fun w : ℂ => Complex.exp (A + B * w)) z = B := by
    rw [logDeriv_apply, hd.deriv]
    field_simp [Complex.exp_ne_zero]
  have hfun : normalizedCompletion χ =
      (fun w => Complex.exp (A + B * w) * canonicalProduct χ w) := funext haffine
  rw [hfun, logDeriv_mul (f := fun w : ℂ => Complex.exp (A + B * w))
    (g := canonicalProduct χ) z (Complex.exp_ne_zero (A + B * z))
    (canonicalProduct_ne_zero_of_normalizedCompletion_ne_zero χ hχ hprimitive hz)
    hd.differentiableAt (differentiable_canonicalProduct χ hχ hprimitive z),
    he, logDeriv_canonicalProduct χ hχ hprimitive hz]

theorem logDeriv_normalizedCompletion_zero_of_affine
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hprimitive : χ.IsPrimitive)
    (A B : ℂ)
    (haffine : ∀ z, normalizedCompletion χ z = Complex.exp (A + B * z) * canonicalProduct χ z) :
    logDeriv (normalizedCompletion χ) 0 = B := by
  simpa using logDeriv_normalizedCompletion_of_affine χ hχ hprimitive A B haffine
    (normalizedCompletion_zero_ne χ hχ hprimitive)

theorem real_hadamard_constant_cancels
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hprimitive : χ.IsPrimitive)
    (hreal : ∀ a : ZMod q, (χ a).im = 0) (A B : ℂ)
    (haffine : ∀ z, normalizedCompletion χ z = Complex.exp (A + B * z) * canonicalProduct χ z) :
    B.re + (∑' i : ZeroIndex χ, ((zeroValue χ i)⁻¹).re) = 0 := by
  have hne : normalizedCompletion χ 1 ≠ 0 :=
    normalizedCompletion_ne_zero_of_one_le_re χ hχ (by simp)
  have hs := actual_zero_sum_convergence χ hχ hprimitive hne
  have hlog : logDeriv (normalizedCompletion χ) 1 = -B := by
    rw [logDeriv_normalizedCompletion_one_eq_neg_zero χ hχ hprimitive hreal,
      logDeriv_normalizedCompletion_zero_of_affine χ hχ hprimitive A B haffine]
  have h := congrArg Complex.re
    (logDeriv_normalizedCompletion_of_affine χ hχ hprimitive A B haffine hne)
  have hre : (∑' i : ZeroIndex χ, ((1 - zeroValue χ i)⁻¹ + (zeroValue χ i)⁻¹)).re =
      ∑' i : ZeroIndex χ, ((1 - zeroValue χ i)⁻¹ + (zeroValue χ i)⁻¹).re :=
    Complex.reCLM.map_tsum hs.1
  rw [hlog, Complex.neg_re, Complex.add_re, hre,
    W03.real_regularized_tsum (zeroValue χ) 1 hs.1 hs.2.1,
    real_zero_sum_at_one_eq_correction χ hχ hprimitive hreal] at h
  linarith

theorem real_logDeriv_normalizedCompletion_eq_zero_sum_of_affine
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hprimitive : χ.IsPrimitive)
    (hreal : ∀ a : ZMod q, (χ a).im = 0) (A B : ℂ)
    (haffine : ∀ z, normalizedCompletion χ z = Complex.exp (A + B * z) * canonicalProduct χ z)
    {z : ℂ} (hz : normalizedCompletion χ z ≠ 0) :
    (logDeriv (normalizedCompletion χ) z).re =
      ∑' i : ZeroIndex χ, ((z - zeroValue χ i)⁻¹).re := by
  have hs := actual_zero_sum_convergence χ hχ hprimitive hz
  have h := congrArg Complex.re
    (logDeriv_normalizedCompletion_of_affine χ hχ hprimitive A B haffine hz)
  have hre : (∑' i : ZeroIndex χ, ((z - zeroValue χ i)⁻¹ + (zeroValue χ i)⁻¹)).re =
      ∑' i : ZeroIndex χ, ((z - zeroValue χ i)⁻¹ + (zeroValue χ i)⁻¹).re :=
    Complex.reCLM.map_tsum hs.1
  rw [Complex.add_re, hre, W03.real_regularized_tsum (zeroValue χ) z hs.1 hs.2.1] at h
  have hc := real_hadamard_constant_cancels χ hχ hprimitive hreal A B haffine
  linarith

end SiegelZerosAwei.W51

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

section

noncomputable section
namespace WeightedTorusJets.W63

theorem normalizedZeroSumAt_of_actual_character {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hprimitive : χ.IsPrimitive) (hnp : χ ≠ 1)
    (hreal : ∀ a : ZMod q, (χ a).im = 0) {s : ℝ} (hs : 1 < s) :
    NormalizedZeroSumAt χ s := by
  obtain ⟨A, B, haffine⟩ :=
    SiegelZerosAwei.Workers.W01.normalizedCompletion_affine_factorization
      χ hnp hprimitive
  have hne : SiegelZerosAwei.W51.normalizedCompletion χ (s : ℂ) ≠ 0 :=
    SiegelZerosAwei.W51.normalizedCompletion_ne_zero_of_one_le_re χ hnp
      (by simpa using hs.le)
  refine ⟨(SiegelZerosAwei.W51.actual_zero_sum_convergence χ hnp hprimitive hne).2.2, ?_⟩
  exact SiegelZerosAwei.W51.real_logDeriv_normalizedCompletion_eq_zero_sum_of_affine
    χ hnp hprimitive hreal A B haffine hne

theorem hadamardFormulaAt_of_actual_character {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hprimitive : χ.IsPrimitive) (hnp : χ ≠ 1)
    (hreal : ∀ a : ZMod q, (χ a).im = 0) {s : ℝ} (hs : 1 < s) :
    HadamardFormulaAt χ s :=
  (normalizedZeroSumAt_of_actual_character χ hprimitive hnp hreal hs).to_HadamardFormulaAt hnp hs

theorem exists_good_mass_for_actual_zeros :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 2 ≤ H → ∃ CH : ℝ, 0 ≤ CH ∧
      ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
      (∀ a : ZMod q, (χ a).im = 0) → ∀ β X : ℝ,
      0 < β → β < 1 → χ.LFunction (β : ℂ) = 0 → 3 ≤ X →
      Real.log X - C * Real.log q -
        C * (((1 - β) * Real.log q) * Real.log X ^ 2 / Real.log q) - CH ≤
      SiegelZeros.W07.primeMass
        (SiegelZeros.W07.goodPrimes χ (SiegelZeros.W08.primesUpTo X) H) := by
  obtain ⟨C, hC, hmass⟩ := exists_good_mass_for_actual_zeros_of_HadamardFormula
  refine ⟨C, hC, ?_⟩
  intro H hH
  obtain ⟨CH, hCH⟩ := hmass H hH
  refine ⟨max CH 0, le_max_right _ _, ?_⟩
  intro q _ hq χ hprimitive hnp hreal β X hβ0 hβ1 hzero hX
  have h := hCH q hq χ hprimitive hnp hreal β X hβ0 hβ1 hzero hX
    (hadamardFormulaAt_of_actual_character χ hprimitive hnp hreal
      (W04.logarithmic_parameter_range X hX).1)
  exact (sub_le_sub_left (le_max_left CH 0) _).trans h

end WeightedTorusJets.W63

end

end

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

namespace Awei.W39
section CharacteristicP
variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

theorem legendre_cast_eq_pow (d : ℤ) :
    (legendreSym p d : R) = (d : R) ^ (p / 2) := by
  have h := congrArg (ZMod.castHom (dvd_refl p) R) (legendreSym.eq_pow p d)
  simpa only [map_intCast, map_pow] using h

theorem root_pow_prime (hp : p ≠ 2) (a : R) (d : ℤ) (ha : a ^ 2 = (d : R)) :
    a ^ p = (legendreSym p d : R) * a := by
  have hodd := (Fact.out : p.Prime).odd_of_ne_two hp
  have he : 2 * (p / 2) + 1 = p := by
    simpa only [Nat.odd_iff.mp hodd] using Nat.div_add_mod p 2
  calc
    a ^ p = a ^ (2 * (p / 2) + 1) := congrArg (a ^ ·) he.symm
    _ = (a ^ 2) ^ (p / 2) * a := by rw [pow_add, pow_mul, pow_one]
    _ = (d : R) ^ (p / 2) * a := by rw [ha]
    _ = (legendreSym p d : R) * a := by rw [legendre_cast_eq_pow]

end CharacteristicP
end Awei.W39
end SiegelZeros
end OAI
namespace OAI

namespace SiegelZeros

namespace Awei.W39

theorem intCast_ne_zero_of_not_dvd_natAbs {R : Type*} [Ring R]
    (p : ℕ) [CharP R p] (D : ℤ) (hD : ¬ p ∣ D.natAbs) : (D : R) ≠ 0 := by
  rw [ne_eq, CharP.intCast_eq_zero_iff R p, Int.natCast_dvd]
  exact hD

variable {F : Type*} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]

theorem frobenius_eigenvalue_eq_legendre (hp : p ≠ 2) (a : F) (D c : ℤ)
    (ha : a ^ 2 = (D : F)) (hD : (D : F) ≠ 0)
    (hc : c = 0 ∨ c = 1 ∨ c = -1) (hf : a ^ p = (c : F) * a) :
    c = legendreSym p D := by
  have ha0 : a ≠ 0 := by
    intro hz
    apply hD
    rw [← ha, hz, zero_pow (by decide : 2 ≠ 0)]
  have he : (c : F) = (legendreSym p D : F) :=
    mul_right_cancel₀ ha0 (hf.symm.trans (root_pow_prime p hp a D ha))
  have hDZ : (D : ZMod p) ≠ 0 := by
    intro hz
    apply hD
    have hm := congrArg (ZMod.castHom (dvd_refl p) F) hz
    simpa only [map_intCast, map_zero] using hm
  have hleg : legendreSym p D = 0 ∨ legendreSym p D = 1 ∨
      legendreSym p D = -1 := Or.inr (legendreSym.eq_one_or_neg_one p hDZ)
  have hchar : ringChar F ≠ 2 := by
    simpa only [ringChar.eq F p] using hp
  apply Int.cast_injOn_of_ringChar_ne_two hchar
  · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hc
  · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hleg
  · exact he

theorem integerCharacter_legendre_of_gaussSum_sq
    {S : Type*} [CommRing S] [Fintype S]
    (hp : p ≠ 2) (χ : MulChar S ℤ) (hq : χ.IsQuadratic)
    (hu : IsUnit (p : S)) (ψ : AddChar S F) (D : ℤ)
    (hD : (D : F) ≠ 0)
    (hs : gaussSum (χ.ringHomComp (Int.castRingHom F)) ψ ^ 2 = (D : F)) :
    χ (p : S) = legendreSym p D := by
  apply frobenius_eigenvalue_eq_legendre p hp _ D _ hs hD (hq (p : S))
  exact (hq.comp (Int.castRingHom F)).gaussSum_frob p hu ψ

end Awei.W39

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

namespace SiegelZerosAwei.W09

open scoped ComplexConjugate

variable {q : ℕ} [NeZero q]

noncomputable def characterGaussSum (χ : DirichletCharacter ℂ q) : ℂ :=
  gaussSum χ ZMod.stdAddChar

theorem characterGaussSum_sq (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (hq : χ.IsQuadratic) :
    characterGaussSum χ ^ 2 = χ (-1) * (q : ℂ) := by
  have hf (k : ZMod q) :
      ZMod.dft (χ : ZMod q → ℂ) k = χ (-k) * characterGaussSum χ := by
    simpa only [hq.inv, characterGaussSum] using
      hp.fourierTransform_eq_inv_mul_gaussSum k
  have he : ZMod.dft (χ : ZMod q → ℂ) =
      fun k ↦ χ (-k) * characterGaussSum χ := funext hf
  have hdouble := congr_fun (ZMod.dft_dft (χ : ZMod q → ℂ)) (1 : ZMod q)
  rw [he, ZMod.dft_mul_const, ZMod.dft_comp_neg] at hdouble
  simp only [hf, neg_neg, map_one, one_mul, smul_eq_mul] at hdouble
  simpa only [pow_two, mul_comm] using hdouble

end SiegelZerosAwei.W09

namespace SiegelZerosAwei.W09

variable {q : ℕ}

noncomputable def integerCharacterValue (χ : DirichletCharacter ℂ q) (a : ZMod q) : ℤ :=
  if χ a = 0 then 0 else if χ a = 1 then 1 else -1

theorem integerCharacterValue_cast (χ : DirichletCharacter ℂ q)
    (hq : χ.IsQuadratic) (a : ZMod q) :
    (integerCharacterValue χ a : ℂ) = χ a := by
  rcases hq a with h | h | h <;> simp [integerCharacterValue, h]
  intro he
  exact he.symm

noncomputable def integerCharacter (χ : DirichletCharacter ℂ q)
    (hq : χ.IsQuadratic) : DirichletCharacter ℤ q where
  toFun := integerCharacterValue χ
  map_one' := by
    apply Int.cast_injective (α := ℂ)
    simpa only [integerCharacterValue_cast χ hq, Int.cast_one] using χ.map_one
  map_mul' a b := by
    apply Int.cast_injective (α := ℂ)
    simpa only [integerCharacterValue_cast χ hq, Int.cast_mul] using map_mul χ a b
  map_nonunit' a ha := by
    simp [integerCharacterValue, χ.map_nonunit ha]

@[simp] theorem integerCharacter_cast (χ : DirichletCharacter ℂ q)
    (hq : χ.IsQuadratic) (a : ZMod q) : (integerCharacter χ hq a : ℂ) = χ a :=
  integerCharacterValue_cast χ hq a

theorem integerCharacter_isQuadratic (χ : DirichletCharacter ℂ q)
    (hq : χ.IsQuadratic) : (integerCharacter χ hq).IsQuadratic := by
  intro a
  change integerCharacterValue χ a = 0 ∨ integerCharacterValue χ a = 1 ∨
    integerCharacterValue χ a = -1
  unfold integerCharacterValue
  split_ifs <;> simp

noncomputable def reducedIntegerCharacter (χ : DirichletCharacter ℂ q)
    (hq : χ.IsQuadratic) (R : Type*) [CommRing R] : DirichletCharacter R q :=
  (integerCharacter χ hq).ringHomComp (Int.castRingHom R)

end SiegelZerosAwei.W09

namespace Awei.W39
open SiegelZerosAwei.W09

theorem character_legendre_of_reduced_gaussSum_sq
    {q : ℕ} [NeZero q] {F : Type*} [Field F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : p ≠ 2)
    (χ : DirichletCharacter ℂ q) (hq : χ.IsQuadratic)
    (hu : IsUnit (p : ZMod q)) (ψ : AddChar (ZMod q) F) (D : ℤ)
    (hD : (D : F) ≠ 0)
    (hs : gaussSum (reducedIntegerCharacter χ hq F) ψ ^ 2 = (D : F)) :
    χ (p : ZMod q) = (legendreSym p D : ℂ) := by
  have he := integerCharacter_legendre_of_gaussSum_sq p hp
    (integerCharacter χ hq) (integerCharacter_isQuadratic χ hq) hu ψ D hD hs
  have hc := congrArg (Int.cast : ℤ → ℂ) he
  simpa only [integerCharacter_cast] using hc

theorem character_legendre_of_signed_gaussSum_sq
    {q : ℕ} [NeZero q] {F : Type*} [Field F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : p ≠ 2) (hpq : ¬ p ∣ q)
    (χ : DirichletCharacter ℂ q) (hq : χ.IsQuadratic)
    (ψ : AddChar (ZMod q) F) (D : ℤ) (hDabs : D.natAbs = q)
    (hs : gaussSum (reducedIntegerCharacter χ hq F) ψ ^ 2 = (D : F)) :
    χ (p : ZMod q) = (legendreSym p D : ℂ) := by
  have hu : IsUnit (p : ZMod q) :=
    (ZMod.isUnit_iff_coprime p q).mpr
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpq)
  have hD : (D : F) ≠ 0 := intCast_ne_zero_of_not_dvd_natAbs p D (by rwa [hDabs])
  exact character_legendre_of_reduced_gaussSum_sq p hp χ hq hu ψ D hD hs

end Awei.W39

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

namespace SiegelZerosAwei.W09

variable {q : ℕ} [NeZero q]

noncomputable def standardRoot (q : ℕ) [NeZero q] : ℂ :=
  ZMod.stdAddChar (1 : ZMod q)

noncomputable def complexCyclotomicField (q : ℕ) [NeZero q] : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {standardRoot q}

theorem standardRoot_isPrimitive (q : ℕ) [NeZero q] :
    IsPrimitiveRoot (standardRoot q) q := by
  have hs := ZMod.stdAddChar_coe (N := q) (1 : ℤ)
  simp only [Int.cast_one, mul_one] at hs
  rw [standardRoot, hs]
  exact Complex.isPrimitiveRoot_exp q (NeZero.ne q)

theorem standardAddChar_eq_pow (j : ZMod q) :
    ZMod.stdAddChar j = standardRoot q ^ j.val := by
  rw [standardRoot, ← AddChar.map_nsmul_eq_pow]
  simp only [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one]

theorem standardAddChar_mem (j : ZMod q) :
    ZMod.stdAddChar j ∈ complexCyclotomicField q := by
  rw [standardAddChar_eq_pow]
  have hroot : standardRoot q ∈ complexCyclotomicField q :=
    IntermediateField.subset_adjoin ℚ {standardRoot q} (Set.mem_singleton (standardRoot q))
  exact (complexCyclotomicField q).pow_mem hroot j.val

noncomputable def liftedAddChar (j : ZMod q) : complexCyclotomicField q :=
  ⟨ZMod.stdAddChar j, standardAddChar_mem j⟩

theorem complexCyclotomicField_isCyclotomic :
    IsCyclotomicExtension {q} ℚ (complexCyclotomicField q) := by
  change IsCyclotomicExtension {q} ℚ (complexCyclotomicField q).toSubalgebra
  rw [complexCyclotomicField,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (((standardRoot_isPrimitive q).isIntegral (NeZero.pos q)).tower_top :
        IsIntegral ℚ (standardRoot q)).isAlgebraic]
  exact (standardRoot_isPrimitive q).adjoin_isCyclotomicExtension ℚ

end SiegelZerosAwei.W09
end SiegelZeros
end OAI
namespace OAI

namespace SiegelZeros

namespace SiegelZerosAwei.W09

open Polynomial

variable {q : ℕ} [NeZero q]

noncomputable def signedConductor (χ : DirichletCharacter ℂ q) : ℤ :=
  if χ (-1) = 1 then (q : ℤ) else -(q : ℤ)

omit [NeZero q] in
theorem signedConductor_cast (χ : DirichletCharacter ℂ q) (hq : χ.IsQuadratic) :
    (signedConductor χ : ℂ) = χ (-1) * (q : ℂ) := by
  unfold signedConductor
  split_ifs with he
  · simp [he]
  · rcases hq (-1) with hzero | hone | hneg
    · exact ((isUnit_neg_one.map χ).ne_zero hzero).elim
    · exact (he hone).elim
    · simp [hneg]

omit [NeZero q] in
theorem signedConductor_natAbs (χ : DirichletCharacter ℂ q) :
    (signedConductor χ).natAbs = q := by
  unfold signedConductor
  split <;> simp

theorem characterGaussSum_sq_signedConductor (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (hq : χ.IsQuadratic) :
    characterGaussSum χ ^ 2 = (signedConductor χ : ℂ) := by
  rw [characterGaussSum_sq χ hp hq, signedConductor_cast χ hq]

end SiegelZerosAwei.W09
end SiegelZeros
end OAI
namespace OAI

namespace SiegelZeros

namespace SiegelZerosAwei.W09

open scoped NumberField

variable {q : ℕ} [NeZero q]

theorem liftedAddChar_isIntegral (j : ZMod q) :
    IsIntegral ℤ (liftedAddChar j) := by
  apply IsIntegral.of_pow (n := q) (NeZero.pos q)
  have hp : liftedAddChar j ^ q = 1 := by
    apply Subtype.ext
    change ZMod.stdAddChar j ^ q = 1
    rw [← AddChar.map_nsmul_eq_pow]
    simp only [nsmul_eq_mul, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]
  rw [hp]
  exact isIntegral_one

noncomputable def integralAddChar : AddChar (ZMod q) (𝓞 (complexCyclotomicField q)) where
  toFun j := ⟨liftedAddChar j, liftedAddChar_isIntegral j⟩
  map_zero_eq_one' := by
    apply NumberField.RingOfIntegers.ext
    apply Subtype.ext
    exact ZMod.stdAddChar.map_zero_eq_one
  map_add_eq_mul' j k := by
    apply NumberField.RingOfIntegers.ext
    apply Subtype.ext
    exact ZMod.stdAddChar.map_add_eq_mul j k

noncomputable def integralGaussSum (χ : DirichletCharacter ℂ q) (hq : χ.IsQuadratic) :
    𝓞 (complexCyclotomicField q) :=
  gaussSum (reducedIntegerCharacter χ hq (𝓞 (complexCyclotomicField q))) integralAddChar

theorem integralGaussSum_coe (χ : DirichletCharacter ℂ q) (hq : χ.IsQuadratic) :
    ((integralGaussSum χ hq : complexCyclotomicField q) : ℂ) = characterGaussSum χ := by
  simp [integralGaussSum, gaussSum, reducedIntegerCharacter, integralAddChar,
    liftedAddChar, characterGaussSum, integerCharacter_cast]
  rfl

theorem integralGaussSum_sq (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (hq : χ.IsQuadratic) :
    integralGaussSum χ hq ^ 2 = (signedConductor χ : 𝓞 (complexCyclotomicField q)) := by
  apply NumberField.RingOfIntegers.ext
  apply Subtype.ext
  change ((integralGaussSum χ hq : complexCyclotomicField q) : ℂ) ^ 2 =
    (signedConductor χ : ℂ)
  rw [integralGaussSum_coe]
  exact characterGaussSum_sq_signedConductor χ hp hq

noncomputable def residueAddChar {R : Type*} [CommRing R]
    (ρ : 𝓞 (complexCyclotomicField q) →+* R) : AddChar (ZMod q) R :=
  ρ.toMonoidHom.compAddChar integralAddChar

theorem map_integralGaussSum {R : Type*} [CommRing R]
    (ρ : 𝓞 (complexCyclotomicField q) →+* R)
    (χ : DirichletCharacter ℂ q) (hq : χ.IsQuadratic) :
    ρ (integralGaussSum χ hq) =
      gaussSum (reducedIntegerCharacter χ hq R) (residueAddChar ρ) := by
  simp [integralGaussSum, gaussSum, residueAddChar, reducedIntegerCharacter]

theorem residueGaussSum_sq {R : Type*} [CommRing R]
    (ρ : 𝓞 (complexCyclotomicField q) →+* R)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hq : χ.IsQuadratic) :
    gaussSum (reducedIntegerCharacter χ hq R) (residueAddChar ρ) ^ 2 =
      (signedConductor χ : R) := by
  rw [← map_integralGaussSum ρ χ hq, ← map_pow, integralGaussSum_sq χ hp hq,
    map_intCast]

end SiegelZerosAwei.W09

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

open scoped NumberField

namespace SiegelZerosAwei.W38

variable (K : Type*) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]

theorem exists_maximal_above_prime :
    ∃ Q : Ideal (𝓞 K), Q.IsMaximal ∧ Q.LiesOver (Ideal.span {(p : ℤ)}) :=
  Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) (Ideal.span {(p : ℤ)})

noncomputable def primeIdealAbove : Ideal (𝓞 K) :=
  (exists_maximal_above_prime K p).choose

instance primeIdealAbove_isMaximal : (primeIdealAbove K p).IsMaximal :=
  (exists_maximal_above_prime K p).choose_spec.1

instance primeIdealAbove_liesOver :
    (primeIdealAbove K p).LiesOver (Ideal.span {(p : ℤ)}) :=
  (exists_maximal_above_prime K p).choose_spec.2

abbrev PrimeResidueField : Type _ := (𝓞 K) ⧸ primeIdealAbove K p

noncomputable instance primeResidueField_field : Field (PrimeResidueField K p) :=
  Ideal.Quotient.field (primeIdealAbove K p)

instance primeResidueField_charP : CharP (PrimeResidueField K p) p := by
  apply (CharP.charP_iff_prime_eq_zero (R := PrimeResidueField K p)
    (Fact.out : p.Prime)).mpr
  change Ideal.Quotient.mk (primeIdealAbove K p) (p : 𝓞 K) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  simpa only [map_natCast] using
    (Ideal.mem_of_liesOver (primeIdealAbove K p) (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.mem_span_singleton_self _)

noncomputable def primeReduction : 𝓞 K →+* PrimeResidueField K p :=
  Ideal.Quotient.mk (primeIdealAbove K p)

end SiegelZerosAwei.W38

end SiegelZeros

end OAI

namespace OAI

namespace SiegelZeros

namespace Awei.W39
open SiegelZerosAwei.W09
open scoped NumberField

theorem character_legendre_signedConductor_of_residue
    {q : ℕ} [NeZero q] {F : Type*} [Field F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : p ≠ 2) (hpq : ¬ p ∣ q)
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic)
    (ρ : 𝓞 (complexCyclotomicField q) →+* F) :
    χ (p : ZMod q) = (legendreSym p (signedConductor χ) : ℂ) := by
  exact character_legendre_of_signed_gaussSum_sq p hp hpq χ hquad
    (residueAddChar ρ) (signedConductor χ) (signedConductor_natAbs χ)
    (residueGaussSum_sq ρ χ hprim hquad)

end Awei.W39
namespace Awei.W39
open SiegelZerosAwei.W09 SiegelZerosAwei.W38
open scoped NumberField

theorem character_legendre_signedConductor
    {q : ℕ} [NeZero q] (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) (hpq : ¬ p ∣ q)
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic) :
    χ (p : ZMod q) = (legendreSym p (signedConductor χ) : ℂ) := by
  let cyclotomicExtension := complexCyclotomicField_isCyclotomic (q := q)
  let finiteDimensional : FiniteDimensional ℚ (complexCyclotomicField q) :=
    IsCyclotomicExtension.finiteDimensional {q} ℚ (complexCyclotomicField q)
  let numberField : NumberField (complexCyclotomicField q) := ⟨⟩
  exact character_legendre_signedConductor_of_residue p hp hpq χ hprim hquad
    (primeReduction (complexCyclotomicField q) p)

end Awei.W39
end SiegelZeros
end OAI

section
open Module Submodule
open scoped InnerProductSpace ComplexOrder

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι] [DecidableEq ι]

namespace OrthonormalBasis

theorem norm_det_eq (b c : OrthonormalBasis ι 𝕜 E) (v : ι → E) :
    ‖b.toBasis.det v‖ = ‖c.toBasis.det v‖ := by
  rw [b.toBasis.det.eq_smul_basis_det c.toBasis, AlternatingMap.smul_apply, smul_eq_mul,
    norm_mul, c.coe_toBasis, b.det_to_matrix_orthonormalBasis c, one_mul]

private theorem norm_det_le_prod_norm_fin {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 E)
    (v : Fin n → E) : ‖b.toBasis.det v‖ ≤ ∏ i, ‖v i‖ := by
  have : FiniteDimensional 𝕜 E := Module.Finite.of_basis b.toBasis
  have h : finrank 𝕜 E = Fintype.card (Fin n) := finrank_eq_card_basis b.toBasis
  set e := InnerProductSpace.gramSchmidtOrthonormalBasis h v
  rw [b.norm_det_eq e, InnerProductSpace.gramSchmidtOrthonormalBasis_det, norm_prod]
  gcongr with i
  simpa [e.norm_eq_one i] using norm_inner_le_norm (𝕜 := 𝕜) (e i) (v i)

theorem norm_det_le_prod_norm (b : OrthonormalBasis ι 𝕜 E) (v : ι → E) :
    ‖b.toBasis.det v‖ ≤ ∏ i, ‖v i‖ := by
  set σ := Fintype.equivFin ι
  have := norm_det_le_prod_norm_fin (b.reindex σ) (v ∘ σ.symm)
  rw [reindex_toBasis, Module.Basis.det_reindex] at this
  simpa [Function.comp_assoc, Equiv.prod_comp σ.symm fun i ↦ ‖v i‖] using this

theorem det_gram_eq_norm_det_sq (b : OrthonormalBasis ι 𝕜 E) (v : ι → E) :
    (Matrix.gram 𝕜 v).det = (‖b.toBasis.det v‖ : 𝕜) ^ 2 := by
  rw [Matrix.gram_eq_conjTranspose_mul b, Matrix.det_mul, Matrix.det_conjTranspose,
    RCLike.star_def, RCLike.conj_mul, Module.Basis.det_apply]
  have hM : b.toBasis.toMatrix v = Matrix.of fun i j ↦ b.repr (v j) i := by
    ext; simp [Module.Basis.toMatrix_apply]
  rw [hM]
end OrthonormalBasis

namespace Matrix
theorem re_det_gram_nonneg (v : ι → E) : 0 ≤ RCLike.re (gram 𝕜 v).det :=
  (RCLike.nonneg_iff.1 (posSemidef_gram 𝕜 v).det_nonneg).1

theorem det_gram_le_prod_norm_sq (v : ι → E) :
    (gram 𝕜 v).det ≤ ∏ i, (‖v i‖ : 𝕜) ^ 2 := by
  have hprod : ∏ i, (‖v i‖ : 𝕜) ^ 2 = ((∏ i, ‖v i‖ ^ 2 : ℝ) : 𝕜) := by simp
  rw [hprod]
  by_cases hv : LinearIndependent 𝕜 v
  · 
    set W := span 𝕜 (Set.range v)
    have : FiniteDimensional 𝕜 W := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
    let w : ι → W := fun i ↦ ⟨v i, subset_span (Set.mem_range_self i)⟩
    have hgram : gram 𝕜 w = gram 𝕜 v := by
      ext i j
      simp [w]
    let b : OrthonormalBasis ι 𝕜 W := (stdOrthonormalBasis 𝕜 W).reindex
      ((finCongr (finrank_span_eq_card hv)).trans (Fintype.equivFin ι).symm)
    rw [← hgram, b.det_gram_eq_norm_det_sq w, ← RCLike.ofReal_pow, RCLike.ofReal_le_ofReal,
      Finset.prod_pow]
    gcongr
    simpa [w] using b.norm_det_le_prod_norm w
  · rw [← det_gram_ne_zero_iff_linearIndependent (𝕜 := 𝕜), not_not] at hv
    rw [hv, RCLike.ofReal_nonneg]
    positivity

theorem re_det_gram_le_prod_norm_sq (v : ι → E) :
    RCLike.re (gram 𝕜 v).det ≤ ∏ i, ‖v i‖ ^ 2 := by
  have h := RCLike.re_le_re (det_gram_le_prod_norm_sq (𝕜 := 𝕜) v)
  simpa only [← RCLike.ofReal_pow, ← RCLike.ofReal_prod, RCLike.ofReal_re] using h
end Matrix
end

section
open scoped BigOperators

namespace Mertens

open Nat hiding log log_pos
open Finset Real Chebyshev
open ArithmeticFunction hiding log
open scoped Nat.Prime

variable (N : ℕ)

noncomputable def primeFun : ℕ → ℝ := fun n ↦ if n.Prime then log n / n else 0

private lemma sum_prime_eq' : ∑ n ∈ Ioc 0 N, primeFun n = ∑ p ∈ primesLE N, log p / p := by
  simp [primeFun, primesLE_eq_filter_Ioc_zero, sum_filter]

theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  simp_rw [← log_apply, ← vonMangoldt_mul_zeta, sum_Ioc_mul_zeta_eq_sum, ← floor_div_natCast]

private lemma mul_sum_prime_le (x : ℝ) :
    x * ∑ n ∈ Ioc 0 ⌊x⌋₊, primeFun n ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, log n + θ x := calc
  _ = ∑ p ∈ primesLE ⌊x⌋₊, log p * (x / p) := by
    rw [sum_prime_eq', mul_sum]
    ring_nf
  _ ≤ ∑ p ∈ primesLE ⌊x⌋₊, log p * (⌊x / p⌋₊ + 1) := by
    gcongr
    exact lt_floor_add_one _ |>.le
  _ = ∑ p ∈ primesLE ⌊x⌋₊, log p * ⌊x / p⌋₊ + θ x := by
    simp [mul_add, sum_add_distrib, theta, primesLE_eq_filter_Ioc_zero]
  _ ≤ _ := by
    rw [sum_log_eq_sum_mangoldt, primesLE_eq_filter_Ioc_zero, sum_filter]
    gcongr
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    positivity

private lemma sum_prime_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, primeFun n ≤ log x + log 4 := by
  apply le_of_mul_le_mul_left _ (by linarith : 0 < x)
  have hlog : ∑ n ∈ Ioc 0 ⌊x⌋₊, log n ≤ x * log x := by
    calc
      _ ≤ ∑ _n ∈ Ioc 0 ⌊x⌋₊, log x := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨hn0, hn1⟩ := mem_Ioc.mp hn
        exact Real.log_le_log (by exact_mod_cast hn0)
          ((Nat.cast_le.mpr hn1).trans (Nat.floor_le (by linarith)))
      _ ≤ x * log x := by
        simp only [sum_const, Nat.card_Ioc, tsub_zero, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (Real.log_nonneg hx)
  exact (mul_sum_prime_le x).trans ((_root_.add_le_add hlog
    (theta_le_log4_mul_x (by linarith : 0 ≤ x))).trans_eq (by ring))

theorem sum_log_prime_div_sub_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ p ∈ primesLE ⌊x⌋₊, log p / p - log x ≤ log 4 := by
  have h := sum_prime_le hx
  rw [sum_prime_eq'] at h
  linarith

end Mertens
end

section
namespace LandauSiegel.Lattice

open Finset

noncomputable def Omega (N : ℕ) (p0 : ℝ) : Finset (ℕ × ℕ) :=
  (range N ×ˢ range N).filter fun p => (p.1 : ℝ) + p0 * (p.2 : ℝ) < (N : ℝ)

noncomputable def colCard (N : ℕ) (p0 : ℝ) (s : ℕ) : ℕ := ⌈(N : ℝ) - p0 * (s : ℝ)⌉₊

lemma colCard_eq_zero {N s : ℕ} {p0 : ℝ} (h : (N : ℝ) ≤ p0 * (s : ℝ)) :
    colCard N p0 s = 0 := by
  rw [colCard, Nat.ceil_eq_zero]; linarith

lemma filter_col_eq_colCard {N s : ℕ} {p0 : ℝ} (hp0 : 1 ≤ p0) (_hs : s < N) :
    (Finset.filter (fun r : ℕ => (r : ℝ) + p0 * (s : ℝ) < (N : ℝ)) (range N))
      = range (colCard N p0 s) := by
  ext r
  rw [mem_filter, mem_range, mem_range]
  constructor
  · rintro ⟨-, h⟩
    exact Nat.lt_ceil.mpr (by linarith)
  · intro h
    have h1 : (r : ℝ) < (N : ℝ) - p0 * (s : ℝ) := Nat.lt_ceil.mp h
    have hc : colCard N p0 s ≤ N := by
      rw [colCard, Nat.ceil_le]
      nlinarith [Nat.cast_nonneg (α := ℝ) s, hp0]
    refine ⟨lt_of_lt_of_le ?_ hc, by linarith⟩
    exact_mod_cast h

noncomputable def J (N : ℕ) (p0 : ℝ) : ℕ := (Omega N p0).card

noncomputable def rSum (N : ℕ) (p0 : ℝ) : ℝ :=
  ∑ p ∈ Omega N p0, ((p.1 : ℝ) + 1 / 2)

noncomputable def sSum (N : ℕ) (p0 : ℝ) : ℝ :=
  ∑ p ∈ Omega N p0, ((p.2 : ℝ) - 1 / 2)

theorem J_eq_sum_colCard {N : ℕ} {p0 : ℝ} (hp0 : 1 ≤ p0) :
    J N p0 = ∑ s ∈ range N, colCard N p0 s := by
  rw [J, Omega, card_eq_sum_ones, sum_filter, sum_product, Finset.sum_comm]
  refine sum_congr rfl fun s hs => ?_
  dsimp only
  rw [← card_filter, filter_col_eq_colCard hp0 (mem_range.mp hs)]
  simp

lemma sum_col_r (c : ℕ) :
    ∑ r ∈ range c, ((r : ℝ) + 1 / 2) = (c : ℝ) ^ 2 / 2 := by
  induction c with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_col_s (c s : ℕ) :
    ∑ _r ∈ range c, ((s : ℝ) - 1 / 2) = (c : ℝ) * ((s : ℝ) - 1 / 2) := by
  simp [sum_const, nsmul_eq_mul, mul_sub]

theorem rSum_eq {N : ℕ} {p0 : ℝ} (hp0 : 1 ≤ p0) :
    rSum N p0 = ∑ s ∈ range N, (colCard N p0 s : ℝ) ^ 2 / 2 := by
  rw [rSum, Omega, sum_filter, sum_product, Finset.sum_comm]
  refine sum_congr rfl fun s hs => ?_
  dsimp only
  rw [← sum_filter, filter_col_eq_colCard hp0 (mem_range.mp hs), sum_col_r]

theorem sSum_eq {N : ℕ} {p0 : ℝ} (hp0 : 1 ≤ p0) :
    sSum N p0 = ∑ s ∈ range N, ((s : ℝ) - 1 / 2) * (colCard N p0 s : ℝ) := by
  rw [sSum, Omega, sum_filter, sum_product, Finset.sum_comm]
  refine sum_congr rfl fun s hs => ?_
  dsimp only
  rw [← sum_filter, filter_col_eq_colCard hp0 (mem_range.mp hs), sum_col_s, mul_comm]

section ScalarCore

variable {N : ℕ} {p0 : ℝ}

lemma sum_range_id_real (n : ℕ) :
    ∑ i ∈ range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_range_sq_real (n : ℕ) :
    ∑ i ∈ range n, (i : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

noncomputable def M (N : ℕ) (p0 : ℝ) : ℕ := ⌈(N : ℝ) / p0⌉₊

lemma le_p0_mul_M (hp0 : 0 < p0) : (N : ℝ) ≤ p0 * (M N p0 : ℝ) := by
  have h : (N : ℝ) / p0 ≤ (M N p0 : ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ hp0] at h
  linarith

lemma p0_mul_M_lt (hp0 : 0 < p0) : p0 * (M N p0 : ℝ) < (N : ℝ) + p0 := by
  have h : (M N p0 : ℝ) < (N : ℝ) / p0 + 1 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (N : ℝ) / p0 by positivity)
    simpa [M] using this
  have h' := mul_lt_mul_of_pos_left h hp0
  have h2 : p0 * ((N : ℝ) / p0 + 1) = (N : ℝ) + p0 := by
    field_simp
  linarith

lemma M_le_N (hp0 : 1 ≤ p0) : M N p0 ≤ N := by
  rw [M, Nat.ceil_le]
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

lemma colCard_eq_zero_of_M_le (hp0 : 1 ≤ p0) {s : ℕ} (hs : M N p0 ≤ s) :
    colCard N p0 s = 0 := by
  apply colCard_eq_zero
  have h1 := le_p0_mul_M (N := N) (p0 := p0) (by linarith : (0:ℝ) < p0)
  have hc : (M N p0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h2 : p0 * (M N p0 : ℝ) ≤ p0 * (s : ℝ) := by nlinarith
  linarith

lemma p0_mul_lt_of_lt_M (hp0 : 0 < p0) {s : ℕ} (hs : s < M N p0) :
    p0 * (s : ℝ) < (N : ℝ) := by
  have h := p0_mul_M_lt (N := N) (p0 := p0) hp0
  have : (s : ℝ) ≤ (M N p0 : ℝ) - 1 := by
    have : s + 1 ≤ M N p0 := hs
    have : (s : ℝ) + 1 ≤ (M N p0 : ℝ) := by exact_mod_cast this
    linarith
  nlinarith

lemma j_lower_core (hp0 : 1 ≤ p0) (h1 : (N : ℝ) ≤ p0 * (M N p0 : ℝ))
    (h2 : p0 * (M N p0 : ℝ) < (N : ℝ) + p0) :
    (N : ℝ) ^ 2 / (2 * p0) ≤
      (M N p0 : ℝ) * (N : ℝ) - p0 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) / 2) := by
  have hp : (0 : ℝ) < p0 := by linarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * p0)]
  nlinarith [h1, h2, mul_nonneg (mul_nonneg (le_of_lt (show (0:ℝ) < p0 by linarith)) (le_refl (0:ℝ))) le_rfl]

lemma j_upper_core (hp0 : 1 ≤ p0) (h1 : (N : ℝ) ≤ p0 * (M N p0 : ℝ))
    (h2 : p0 * (M N p0 : ℝ) < (N : ℝ) + p0) :
    (M N p0 : ℝ) * ((N : ℝ) + 1) -
        p0 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) / 2) ≤
      ((N : ℝ) + p0 + 1) ^ 2 / (2 * p0) := by
  have hp : (0 : ℝ) < p0 := by linarith
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * p0)]
  nlinarith [h1, h2]

lemma rSum_core (hp0 : 1 ≤ p0) (_hN : 1 ≤ N)
    (h1 : (N : ℝ) ≤ p0 * (M N p0 : ℝ)) (h2 : p0 * (M N p0 : ℝ) < (N : ℝ) + p0) :
    (N : ℝ) ^ 3 / (6 * p0) ≤
      ∑ s ∈ range (M N p0), ((N : ℝ) - p0 * (s : ℝ)) ^ 2 / 2 := by
  have hp : (0 : ℝ) < p0 := by linarith
  have hsq : ∑ s ∈ range (M N p0), ((N : ℝ) - p0 * (s : ℝ)) ^ 2
      = (M N p0 : ℝ) * (N : ℝ) ^ 2 - 2 * (N : ℝ) * p0 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) / 2)
        + p0 ^ 2 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) * (2 * (M N p0 : ℝ) - 1) / 6) := by
    have : ∀ s : ℕ, ((N : ℝ) - p0 * (s : ℝ)) ^ 2
        = (N : ℝ) ^ 2 - 2 * (N : ℝ) * p0 * (s : ℝ) + p0 ^ 2 * (s : ℝ) ^ 2 := fun s => by ring
    simp only [this]
    rw [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum,
      ← mul_sum, sum_range_id_real, sum_range_sq_real]
  rw [← Finset.sum_div, hsq, div_le_iff₀ (by positivity : (0:ℝ) < 6 * p0)]
  let A : ℝ := p0 * (M N p0 : ℝ) - (N : ℝ)
  have hA0 : 0 ≤ A := by dsimp [A]; linarith
  have hAp : A < p0 := by dsimp [A]; linarith
  by_cases hpn : p0 ≤ (N : ℝ)
  · have hs : p0 ^ 2 ≤ (N : ℝ) ^ 2 :=
      (sq_le_sq₀ hp.le (hp.le.trans hpn)).2 hpn
    have hpcube : p0 ^ 3 ≤ (N : ℝ) ^ 2 * p0 := calc
      p0 ^ 3 = p0 * p0 ^ 2 := by ring
      _ ≤ p0 * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hs hp.le
      _ = (N : ℝ) ^ 2 * p0 := by ring
    have hAA : |A| ≤ p0 := by rw [abs_of_nonneg hA0]; linarith
    have hA2 : |2 * A - p0| ≤ p0 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hAm : |A - p0| ≤ p0 := abs_le.mpr ⟨by linarith, by linarith⟩
    have habs : |A * (2 * A - p0) * (A - p0)| ≤ p0 ^ 3 := by
      rw [abs_mul, abs_mul]
      calc
        |A| * |2 * A - p0| * |A - p0| ≤ p0 * p0 * p0 := by
          exact mul_le_mul
            (mul_le_mul hAA hA2 (abs_nonneg _) (by positivity))
            hAm (abs_nonneg _) (by positivity)
        _ = p0 ^ 3 := by ring
    have hB := (abs_le.mp habs).1
    have hcert :
        3 * p0 * ((M N p0 : ℝ) * (N : ℝ) ^ 2 -
          2 * (N : ℝ) * p0 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) / 2) +
          p0 ^ 2 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) *
            (2 * (M N p0 : ℝ) - 1) / 6)) - (N : ℝ) ^ 3 =
          (2 * A ^ 3 - 3 * A ^ 2 * p0 + A * p0 ^ 2 +
            3 * (N : ℝ) ^ 2 * p0 + (N : ℝ) * p0 ^ 2) / 2 := by
      dsimp [A]
      ring
    nlinarith [sq_nonneg ((N : ℝ) * p0)]
  · have hnp : (N : ℝ) < p0 := lt_of_not_ge hpn
    have hMpos : 0 < M N p0 := by
      by_contra h
      have hzero : M N p0 = 0 := by omega
      rw [hzero] at h1
      norm_num at h1
      have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      linarith
    have hlt : p0 * (M N p0 : ℝ) < p0 * 2 := by nlinarith
    have hMltR : (M N p0 : ℝ) < 2 := lt_of_mul_lt_mul_left hlt hp.le
    have hMlt : M N p0 < 2 := by exact_mod_cast hMltR
    have hM1 : M N p0 = 1 := by omega
    rw [hM1]
    norm_num
    have hsquare : 0 ≤ (N : ℝ) ^ 2 * (p0 - (N : ℝ)) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hnp.le)
    nlinarith [mul_nonneg (sq_nonneg ((N : ℝ))) hp.le]

lemma sSum_core (hp0 : 1 ≤ p0) (_hN : 1 ≤ N)
    (h1 : (N : ℝ) ≤ p0 * (M N p0 : ℝ)) (h2 : p0 * (M N p0 : ℝ) < (N : ℝ) + p0) :
    ∑ s ∈ Finset.Ico 1 (M N p0), ((s : ℝ) - 1 / 2) * ((N : ℝ) + 1 - p0 * (s : ℝ))
      ≤ (N : ℝ) ^ 3 / (6 * p0 ^ 2) + (N : ℝ) ^ 2 / (2 * p0 ^ 2) := by
  have hp : (0 : ℝ) < p0 := by linarith
  have hn : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hMpos : 0 < M N p0 := by
    by_contra h
    have hzero : M N p0 = 0 := by omega
    rw [hzero] at h1
    norm_num at h1
    linarith
  by_cases hM1 : M N p0 = 1
  · rw [hM1]
    simp only [Finset.Ico_self, Finset.sum_empty]
    positivity
  · have hM2 : 2 ≤ M N p0 := by omega
    have hMnat : 1 ≤ M N p0 := by omega
    have hpn : p0 ≤ (N : ℝ) := by
      by_contra h
      have hnp : (N : ℝ) < p0 := lt_of_not_ge h
      have hlt : p0 * (M N p0 : ℝ) < p0 * 2 := by nlinarith
      have hMltR : (M N p0 : ℝ) < 2 := lt_of_mul_lt_mul_left hlt hp.le
      have hMlt : M N p0 < 2 := by exact_mod_cast hMltR
      omega
    have hsum (c : ℝ) :
        ∑ s ∈ Finset.Ico 1 (M N p0), ((s : ℝ) - 1 / 2) * (c - p0 * (s : ℝ)) =
          ((M N p0 : ℝ) - 1) ^ 2 / 2 * c -
            p0 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) *
              (4 * (M N p0 : ℝ) - 5) / 12) := by
      have hterm : ∀ s : ℕ, ((s : ℝ) - 1 / 2) * (c - p0 * (s : ℝ)) =
          (c + p0 / 2) * (s : ℝ) - p0 * (s : ℝ) ^ 2 - c / 2 := fun s => by ring
      simp only [sum_Ico_eq_sub _ hMnat, hterm, sum_sub_distrib, ← mul_sum,
        sum_const, card_range, nsmul_eq_mul, sum_range_id_real, sum_range_sq_real]
      push_cast
      ring
    have hE0 := hsum (N : ℝ)
    have hE := hsum ((N : ℝ) + 1)
    let A : ℝ := p0 * (M N p0 : ℝ) - (N : ℝ)
    have hA0 : 0 ≤ A := by dsimp [A]; linarith
    have hfac : 0 ≤ 6 * A ^ 2 - 6 * A * p0 + 3 * (N : ℝ) * p0 + 2 * p0 ^ 2 := by
      nlinarith [sq_nonneg (2 * A - p0), mul_nonneg hn.le hp.le, sq_nonneg p0]
    have hpos1 : 0 ≤ A * (2 * A - p0) ^ 2 := mul_nonneg hA0 (sq_nonneg _)
    have hpos2 : 0 ≤ p0 * (p0 - A) ^ 2 := mul_nonneg hp.le (sq_nonneg _)
    have hpos3 : 0 ≤ ((N : ℝ) - p0) *
        (6 * A ^ 2 - 6 * A * p0 + 3 * (N : ℝ) * p0 + 2 * p0 ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hpn) hfac
    have hcert :
        (N : ℝ) ^ 3 - 6 * p0 ^ 2 *
          (((M N p0 : ℝ) - 1) ^ 2 / 2 * (N : ℝ) -
            p0 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) *
              (4 * (M N p0 : ℝ) - 5) / 12)) =
          (p0 ^ 3 + A * (2 * A - p0) ^ 2 + p0 * (p0 - A) ^ 2 +
            ((N : ℝ) - p0) *
              (6 * A ^ 2 - 6 * A * p0 + 3 * (N : ℝ) * p0 + 2 * p0 ^ 2)) / 2 := by
      dsimp [A]
      ring
    have hmain :
        ((M N p0 : ℝ) - 1) ^ 2 / 2 * (N : ℝ) -
            p0 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) *
              (4 * (M N p0 : ℝ) - 5) / 12) ≤ (N : ℝ) ^ 3 / (6 * p0 ^ 2) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 6 * p0 ^ 2)]
      nlinarith [pow_pos hp 3]
    have hMUpper : p0 * ((M N p0 : ℝ) - 1) < (N : ℝ) := by nlinarith
    have hmnonneg : 0 ≤ (M N p0 : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (M N p0 : ℝ) := by exact_mod_cast hMnat
      linarith
    have hsquare : (p0 * ((M N p0 : ℝ) - 1)) * (p0 * ((M N p0 : ℝ) - 1)) ≤
        (N : ℝ) * (N : ℝ) :=
      mul_self_le_mul_self (mul_nonneg hp.le hmnonneg) hMUpper.le
    have hcor : ((M N p0 : ℝ) - 1) ^ 2 / 2 ≤ (N : ℝ) ^ 2 / (2 * p0 ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity : (0 : ℝ) < 2 * p0 ^ 2)]
      nlinarith
    calc
      ∑ s ∈ Finset.Ico 1 (M N p0), ((s : ℝ) - 1 / 2) * ((N : ℝ) + 1 - p0 * (s : ℝ)) =
          (((M N p0 : ℝ) - 1) ^ 2 / 2 * (N : ℝ) -
            p0 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) *
              (4 * (M N p0 : ℝ) - 5) / 12)) + ((M N p0 : ℝ) - 1) ^ 2 / 2 := by
        rw [hE]
        ring
      _ ≤ (N : ℝ) ^ 3 / (6 * p0 ^ 2) + (N : ℝ) ^ 2 / (2 * p0 ^ 2) :=
        add_le_add hmain hcor

end ScalarCore

theorem j_bound {N : ℕ} {p0 : ℝ} (_hN : 1 ≤ N) (hp0 : 1 ≤ p0) :
    (N : ℝ) ^ 2 / (2 * p0) ≤ (J N p0 : ℝ) ∧
      (J N p0 : ℝ) ≤ ((N : ℝ) + p0 + 1) ^ 2 / (2 * p0) := by
  have hp : (0 : ℝ) < p0 := by linarith
  have h1 := le_p0_mul_M (N := N) (p0 := p0) hp
  have h2 := p0_mul_M_lt (N := N) (p0 := p0) hp

  have hsplit : J N p0 = ∑ s ∈ range (M N p0), colCard N p0 s := by
    rw [J_eq_sum_colCard hp0]
    refine (sum_subset ?_ ?_).symm
    · exact range_subset_range.mpr (M_le_N hp0)
    · intro x hx hxn
      rw [mem_range] at hx hxn
      exact colCard_eq_zero_of_M_le hp0 (by omega)
  have hclosed : ∀ c : ℝ,
      ∑ s ∈ range (M N p0), (c - p0 * (s : ℝ))
        = (M N p0 : ℝ) * c - p0 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) / 2) := by
    intro c
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_range_id_real]
  constructor
  · rw [hsplit]
    have hle : ∑ s ∈ range (M N p0), ((N : ℝ) - p0 * (s : ℝ))
        ≤ ∑ s ∈ range (M N p0), (colCard N p0 s : ℝ) :=
      sum_le_sum fun s _ => Nat.le_ceil _
    rw [hclosed] at hle
    push_cast
    linarith [j_lower_core (N := N) (p0 := p0) hp0 h1 h2]
  · rw [hsplit]
    have hle : ∑ s ∈ range (M N p0), (colCard N p0 s : ℝ)
        ≤ ∑ s ∈ range (M N p0), (((N : ℝ) + 1) - p0 * (s : ℝ)) := by
      refine sum_le_sum fun s hs => ?_
      have hsM : s < M N p0 := mem_range.mp hs
      have hge : (0 : ℝ) ≤ (N : ℝ) - p0 * (s : ℝ) := by
        linarith [p0_mul_lt_of_lt_M (N := N) (p0 := p0) hp hsM]
      have hlt := Nat.ceil_lt_add_one hge
      have : (colCard N p0 s : ℝ) < (N : ℝ) - p0 * (s : ℝ) + 1 := hlt
      linarith
    rw [hclosed] at hle
    push_cast
    linarith [j_upper_core (N := N) (p0 := p0) hp0 h1 h2]

theorem rSum_bound {N : ℕ} {p0 : ℝ} (hN : 1 ≤ N) (hp0 : 1 ≤ p0) :
    (N : ℝ) ^ 3 / (6 * p0) ≤ rSum N p0 := by
  have hp : (0 : ℝ) < p0 := by linarith
  rw [rSum_eq hp0]

  have hsplit : ∑ s ∈ range N, (colCard N p0 s : ℝ) ^ 2 / 2
      = ∑ s ∈ range (M N p0), (colCard N p0 s : ℝ) ^ 2 / 2 := by
    refine (sum_subset ?_ ?_).symm
    · exact range_subset_range.mpr (M_le_N hp0)
    · intro x hx hxn
      rw [mem_range] at hx hxn
      rw [colCard_eq_zero_of_M_le hp0 (by omega)]
      norm_num
  rw [hsplit]
  refine le_trans (rSum_core (N := N) (p0 := p0) hp0 hN
    (le_p0_mul_M (N := N) (p0 := p0) hp) (p0_mul_M_lt (N := N) (p0 := p0) hp)) ?_
  refine sum_le_sum fun s hs => ?_
  have hsM : s < M N p0 := mem_range.mp hs
  have hge : (0 : ℝ) ≤ (N : ℝ) - p0 * (s : ℝ) := by
    linarith [p0_mul_lt_of_lt_M (N := N) (p0 := p0) hp hsM]
  have hc : (N : ℝ) - p0 * (s : ℝ) ≤ (colCard N p0 s : ℝ) := Nat.le_ceil _
  have : ((N : ℝ) - p0 * (s : ℝ)) ^ 2 ≤ (colCard N p0 s : ℝ) ^ 2 := by nlinarith
  linarith

theorem sSum_bound {N : ℕ} {p0 : ℝ} (hN : 1 ≤ N) (hp0 : 1 ≤ p0) :
    sSum N p0 ≤ (N : ℝ) ^ 3 / (6 * p0 ^ 2) + (N : ℝ) ^ 2 / (2 * p0 ^ 2) := by
  have hp : (0 : ℝ) < p0 := by linarith
  have h1 := le_p0_mul_M (N := N) (p0 := p0) hp
  have h2 := p0_mul_M_lt (N := N) (p0 := p0) hp
  have hMpos : 0 < M N p0 := by
    by_contra h
    have hzero : M N p0 = 0 := by omega
    rw [hzero] at h1
    norm_num at h1
    have hn : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    linarith
  rw [sSum_eq hp0]
  have hsplit : ∑ s ∈ range N, ((s : ℝ) - 1 / 2) * (colCard N p0 s : ℝ) =
      ∑ s ∈ range (M N p0), ((s : ℝ) - 1 / 2) * (colCard N p0 s : ℝ) := by
    refine (sum_subset ?_ ?_).symm
    · exact range_subset_range.mpr (M_le_N hp0)
    · intro x hx hxn
      rw [mem_range] at hx hxn
      rw [colCard_eq_zero_of_M_le hp0 (by omega)]
      simp
  rw [hsplit]
  have hrange : range (M N p0) = insert 0 (Finset.Ico 1 (M N p0)) := by
    ext s
    simp only [mem_range, mem_insert, mem_Ico]
    omega
  rw [hrange, sum_insert (by simp)]
  calc
    (((0 : ℕ) : ℝ) - 1 / 2) * (colCard N p0 0 : ℝ) +
        ∑ s ∈ Finset.Ico 1 (M N p0), ((s : ℝ) - 1 / 2) * (colCard N p0 s : ℝ) ≤
        ∑ s ∈ Finset.Ico 1 (M N p0), ((s : ℝ) - 1 / 2) * (colCard N p0 s : ℝ) := by
      have hz : (((0 : ℕ) : ℝ) - 1 / 2) * (colCard N p0 0 : ℝ) ≤ 0 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (colCard N p0 0)]
      linarith
    _ ≤ ∑ s ∈ Finset.Ico 1 (M N p0),
          ((s : ℝ) - 1 / 2) * ((N : ℝ) + 1 - p0 * (s : ℝ)) := by
      refine sum_le_sum fun s hs => ?_
      have hs1 : 1 ≤ s := (mem_Ico.mp hs).1
      have hsM : s < M N p0 := (mem_Ico.mp hs).2
      have hs1R : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      have hfactor : 0 ≤ (s : ℝ) - 1 / 2 := by linarith
      have hge : 0 ≤ (N : ℝ) - p0 * (s : ℝ) := by
        linarith [p0_mul_lt_of_lt_M (N := N) (p0 := p0) hp hsM]
      have hlt := Nat.ceil_lt_add_one hge
      have hc : (colCard N p0 s : ℝ) ≤ (N : ℝ) + 1 - p0 * (s : ℝ) := by
        dsimp only [colCard]
        linarith
      exact mul_le_mul_of_nonneg_left hc hfactor
    _ ≤ (N : ℝ) ^ 3 / (6 * p0 ^ 2) + (N : ℝ) ^ 2 / (2 * p0 ^ 2) :=
      sSum_core hp0 hN h1 h2

theorem lemma_lattice {N : ℕ} {p0 : ℝ} (hN : 1 ≤ N) (hp0 : 1 ≤ p0) :
    (N : ℝ) ^ 2 / (2 * p0) ≤ (J N p0 : ℝ) ∧
      (J N p0 : ℝ) ≤ ((N : ℝ) + p0 + 1) ^ 2 / (2 * p0) ∧
      (N : ℝ) ^ 3 / (6 * p0) ≤ rSum N p0 ∧
      sSum N p0 ≤ (N : ℝ) ^ 3 / (6 * p0 ^ 2) + (N : ℝ) ^ 2 / (2 * p0 ^ 2) :=
  ⟨(j_bound hN hp0).1, (j_bound hN hp0).2, rSum_bound hN hp0, sSum_bound hN hp0⟩

end LandauSiegel.Lattice
end

section
open scoped BigOperators

namespace LS

variable {k : Type*} [Field k]

theorem derivative_X_sub_C_pow (z : k) (m : ℕ) :
    Polynomial.derivative ((Polynomial.X - Polynomial.C z) ^ m) =
      Polynomial.C (m : k) * (Polynomial.X - Polynomial.C z) ^ (m - 1) := by
  rw [Polynomial.derivative_pow, Polynomial.derivative_X_sub_C, mul_one]

theorem pow_sub_dvd_iterate_derivative (z : k) :
    ∀ (l m : ℕ), l ≤ m → ∀ f : Polynomial k,
      (Polynomial.X - Polynomial.C z) ^ m ∣ f →
      (Polynomial.X - Polynomial.C z) ^ (m - l) ∣ (Polynomial.derivative^[l]) f := by
  intro l
  induction l with
  | zero =>
    intro m _ f hf
    simpa using hf
  | succ l ih =>
    intro m hm f hf
    obtain ⟨g, rfl⟩ := hf
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hder : Polynomial.derivative ((Polynomial.X - Polynomial.C z) ^ (m' + 1) * g) =
        (Polynomial.X - Polynomial.C z) ^ m' *
          (Polynomial.C ((m' + 1 : ℕ) : k) * g +
            (Polynomial.X - Polynomial.C z) * Polynomial.derivative g) := by
      rw [Polynomial.derivative_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel, pow_succ]
      ring
    have hd : (Polynomial.X - Polynomial.C z) ^ m' ∣
        Polynomial.derivative ((Polynomial.X - Polynomial.C z) ^ (m' + 1) * g) := by
      rw [hder]
      exact dvd_mul_right _ _
    have key := ih m' (by omega)
      (Polynomial.derivative ((Polynomial.X - Polynomial.C z) ^ (m' + 1) * g)) hd
    have hsub : m' + 1 - (l + 1) = m' - l := by omega
    rw [hsub, Function.iterate_succ_apply]
    exact key

noncomputable def wron {L : ℕ} (g : Fin L → Polynomial k) : Polynomial k :=
  (Matrix.of fun (j l : Fin L) => (Polynomial.derivative^[l.val]) (g j)).det

theorem pow_sub_dvd_wron {L : ℕ} (g : Fin L → Polynomial k) (J : Fin L) {z : k} {e : ℕ}
    (h : (Polynomial.X - Polynomial.C z) ^ e ∣ g J) :
    (Polynomial.X - Polynomial.C z) ^ (e - (L - 1)) ∣ wron g := by
  classical
  rw [wron, Matrix.det_apply']
  simp only [Matrix.of_apply]
  refine Finset.dvd_sum (fun σ _ => ?_)
  set l0 := σ.symm J with hl0
  have hσ : σ l0 = J := by simp [hl0]
  by_cases hcase : l0.val ≤ e
  · have hfac : (Polynomial.X - Polynomial.C z) ^ (e - l0.val) ∣
        (Polynomial.derivative^[l0.val]) (g J) :=
      pow_sub_dvd_iterate_derivative z l0.val e hcase (g J) h
    have hstep : e - (L - 1) ≤ e - l0.val :=
      Nat.sub_le_sub_left (by have := l0.isLt; omega) e
    have hφ : (Polynomial.X - Polynomial.C z) ^ (e - (L - 1)) ∣
        (Polynomial.derivative^[l0.val]) (g J) :=
      (pow_dvd_pow _ hstep).trans hfac
    have hsplit : ∏ i : Fin L, (Polynomial.derivative^[i.val]) (g (σ i))
        = (Polynomial.derivative^[l0.val]) (g J) *
          ∏ i ∈ Finset.univ.erase l0, (Polynomial.derivative^[i.val]) (g (σ i)) := by
      rw [← Finset.prod_erase_mul Finset.univ
        (fun i => (Polynomial.derivative^[i.val]) (g (σ i))) (Finset.mem_univ l0)]
      simp only [hσ]
      ring
    rw [hsplit]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hφ _) _
  · simp only [not_le] at hcase
    have h0 : e - (L - 1) = 0 := by have := l0.isLt; omega
    simp [h0]

theorem le_rootMultiplicity_wron {L : ℕ} (g : Fin L → Polynomial k) (J : Fin L) {z : k}
    (hw : wron g ≠ 0) :
    Polynomial.rootMultiplicity z (g J) - (L - 1) ≤ Polynomial.rootMultiplicity z (wron g) := by
  refine (Polynomial.le_rootMultiplicity_iff hw).mpr ?_
  exact pow_sub_dvd_wron g J (Polynomial.pow_rootMultiplicity_dvd (g J) z)

theorem rootMultiplicity_C_mul (z : k) {a : k} (ha : a ≠ 0) (p : Polynomial k) :
    Polynomial.rootMultiplicity z (Polynomial.C a * p) = Polynomial.rootMultiplicity z p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr ha) hp),
      Polynomial.rootMultiplicity_C, zero_add]

theorem wron_update_smul {L : ℕ} (g : Fin L → Polynomial k) (j0 : Fin L) (c : Fin L → k)
    (f : Polynomial k) (hf : ∑ l, c l • g l = f) :
    wron (Function.update g j0 f) = Polynomial.C (c j0) * wron g := by
  classical
  set M : Matrix (Fin L) (Fin L) (Polynomial k) :=
    Matrix.of fun (j l : Fin L) => (Polynomial.derivative^[l.val]) (g j) with hM
  have hrowf : (fun l : Fin L => (Polynomial.derivative^[l.val]) f)
      = ∑ l, Polynomial.C (c l) •
          (fun k : Fin L => (Polynomial.derivative^[k.val]) (g l)) := by
    funext k
    rw [Finset.sum_apply, ← hf, Polynomial.iterate_derivative_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Polynomial.iterate_derivative_smul, Polynomial.smul_eq_C_mul, Pi.smul_apply,
      smul_eq_mul]
  have hmat : wron (Function.update g j0 f)
      = (M.updateRow j0 (fun l : Fin L => (Polynomial.derivative^[l.val]) f)).det := by
    rw [wron]
    congr 1
    ext j l
    simp only [Matrix.of_apply, Matrix.updateRow_apply, hM]
    by_cases hj : j = j0
    · subst hj; simp
    · simp [Function.update, hj]
  have key : ∀ s : Finset (Fin L),
      (M.updateRow j0 (∑ l ∈ s, Polynomial.C (c l) •
        (fun k : Fin L => (Polynomial.derivative^[k.val]) (g l)))).det
      = ∑ l ∈ s, Polynomial.C (c l) *
        (M.updateRow j0 (fun k : Fin L => (Polynomial.derivative^[k.val]) (g l))).det := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty,
        show (0 : Fin L → Polynomial k) = (0 : Polynomial k) • (fun _ => (1 : Polynomial k)) by
          simp,
        Matrix.det_updateRow_smul]
      simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
        Finset.sum_insert ha, ih]
  have hself : M.updateRow j0 (fun k : Fin L => (Polynomial.derivative^[k.val]) (g j0)) = M := by
    ext j l
    rw [Matrix.updateRow_apply]
    by_cases hj : j = j0
    · subst hj; simp [hM]
    · simp [hj, hM]
  rw [hmat, hrowf, key Finset.univ, Finset.sum_eq_single j0]
  · rw [hself]
    simp only [wron, hM]
  · intro l _ hl
    have h1 : (M.updateRow j0 (fun k : Fin L => (Polynomial.derivative^[k.val]) (g l))) j0
        = (M.updateRow j0 (fun k : Fin L => (Polynomial.derivative^[k.val]) (g l))) l := by
      rw [Matrix.updateRow_self, Matrix.updateRow_ne hl]
      rfl
    have h0 := Matrix.det_zero_of_row_eq (i := j0) (j := l) hl.symm h1
    rw [h0, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j0) h

theorem le_rootMultiplicity_wron_of_mem {L : ℕ} (g : Fin L → Polynomial k) {z : k}
    (hg : wron g ≠ 0) {f : Polynomial k}
    (hfm : f ∈ Submodule.span k (Set.range g)) (hf0 : f ≠ 0) :
    Polynomial.rootMultiplicity z f - (L - 1) ≤ Polynomial.rootMultiplicity z (wron g) := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := k) (M := Polynomial k)
    (v := g)).mp hfm
  have hex : ∃ j0, c j0 ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hf0 (by rw [← hc]; simp [h])
  obtain ⟨j0, hj0⟩ := hex
  have hupd : wron (Function.update g j0 f) = Polynomial.C (c j0) * wron g :=
    wron_update_smul g j0 c f hc
  have hne : wron (Function.update g j0 f) ≠ 0 := by
    rw [hupd]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hj0) hg
  have h1 : Polynomial.rootMultiplicity z (Function.update g j0 f j0) - (L - 1)
      ≤ Polynomial.rootMultiplicity z (wron (Function.update g j0 f)) :=
    le_rootMultiplicity_wron _ j0 hne
  rw [Function.update_self] at h1
  calc Polynomial.rootMultiplicity z f - (L - 1)
      ≤ Polynomial.rootMultiplicity z (wron (Function.update g j0 f)) := h1
    _ = Polynomial.rootMultiplicity z (Polynomial.C (c j0) * wron g) := by rw [hupd]
    _ = Polynomial.rootMultiplicity z (wron g) := rootMultiplicity_C_mul z hj0 _

theorem pos_part_sum_le {m r N d : ℕ} (hr : 1 ≤ r) (e μ : Fin m → ℕ)
    (hsum : (∑ i, μ i) ≤ N) (hpoint : ∀ i, e i - (r - 1) ≤ μ i)
    (hN : N + r * (r - 1) ≤ r * d) :
    (∑ i, max ((e i : ℤ) - (r : ℤ) + 1) 0) ≤ (r : ℤ) * ((d : ℤ) - (r : ℤ) + 1) := by
  have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
    omega
  have h1 : ∀ i : Fin m, max ((e i : ℤ) - (r : ℤ) + 1) 0 = ((e i - (r - 1) : ℕ) : ℤ) := by
    intro i
    by_cases h : r - 1 ≤ e i
    · have hx : ((e i - (r - 1) : ℕ) : ℤ) = (e i : ℤ) - (r : ℤ) + 1 := by
        rw [Nat.cast_sub h, hr1]; ring
      rw [hx, max_eq_left]
      have h2 : ((r - 1 : ℕ) : ℤ) ≤ (e i : ℤ) := by exact_mod_cast h
      omega
    · have hlt : e i < r - 1 := Nat.lt_of_not_le h
      have hc : e i - (r - 1) = 0 := Nat.sub_eq_zero_of_le (le_of_lt hlt)
      rw [hc, Nat.cast_zero, max_eq_right]
      have h2 : (e i : ℤ) < ((r - 1 : ℕ) : ℤ) := by exact_mod_cast hlt
      omega
  calc ∑ i, max ((e i : ℤ) - (r : ℤ) + 1) 0
      = ∑ i, ((e i - (r - 1) : ℕ) : ℤ) := by simp only [h1]
    _ ≤ ∑ i, ((μ i : ℕ) : ℤ) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        exact_mod_cast hpoint i
    _ = ((∑ i, μ i : ℕ) : ℤ) := by push_cast; ring
    _ ≤ (N : ℤ) := by exact_mod_cast hsum
    _ ≤ (r : ℤ) * ((d : ℤ) - (r : ℤ) + 1) := by
        have h2 : (N : ℤ) + ((r * (r - 1) : ℕ) : ℤ) ≤ ((r * d : ℕ) : ℤ) := by
          exact_mod_cast hN
        have h3 : ((r * (r - 1) : ℕ) : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
          push_cast [hr1]; ring
        rw [h3] at h2
        push_cast at h2 ⊢
        linarith

noncomputable def polySpan {k : Type*} [Field k] {m : ℕ}
    (f : Fin m → Polynomial k) : Submodule k (Polynomial k) :=
  Submodule.span k (Set.range f)

theorem finite_polySpan {k : Type*} [Field k] {m : ℕ} (f : Fin m → Polynomial k) :
    Module.Finite k ↥(polySpan f) := by
  classical
  have h : (Submodule.span k (↑(Finset.univ.image f) : Set (Polynomial k))) = polySpan f := by
    rw [polySpan]
    congr 1
    ext x
    simp
  exact h ▸ inferInstance

theorem sum_rootMultiplicity_le_natDegree {k : Type*} [Field k] {ι : Type*} [Fintype ι]
    (p : Polynomial k) {z : ι → k} (hz : Function.Injective z) :
    ∑ i, Polynomial.rootMultiplicity (z i) p ≤ p.natDegree := by
  classical
  rcases eq_or_ne p 0 with rfl | hp
  · simp [Polynomial.rootMultiplicity_zero]
  have hcop : ∀ i j : ι, i ≠ j →
      IsCoprime ((Polynomial.X - Polynomial.C (z i)) ^ Polynomial.rootMultiplicity (z i) p)
        ((Polynomial.X - Polynomial.C (z j)) ^ Polynomial.rootMultiplicity (z j) p) := by
    intro i j hij
    have hsub : z i - z j ≠ 0 := sub_ne_zero.mpr (fun h => hij (hz h))
    have hunit : IsUnit (z i - z j) := by simpa [isUnit_iff_ne_zero] using hsub
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub hunit).pow_left.pow_right
  have key : ∀ s : Finset ι,
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (z i)) ^ Polynomial.rootMultiplicity (z i) p) ∣ p := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hc : IsCoprime ((Polynomial.X - Polynomial.C (z a)) ^ Polynomial.rootMultiplicity (z a) p)
          (∏ i ∈ s, (Polynomial.X - Polynomial.C (z i)) ^ Polynomial.rootMultiplicity (z i) p) :=
        IsCoprime.prod_right (fun i hi => hcop a i (fun h => ha (h ▸ hi)))
      exact hc.mul_dvd (Polynomial.pow_rootMultiplicity_dvd p (z a)) ih
  have hdeg : (∏ i, (Polynomial.X - Polynomial.C (z i)) ^
        Polynomial.rootMultiplicity (z i) p).natDegree
      = ∑ i, Polynomial.rootMultiplicity (z i) p := by
    rw [Polynomial.natDegree_prod (s := Finset.univ)
      (f := fun i => (Polynomial.X - Polynomial.C (z i)) ^ Polynomial.rootMultiplicity (z i) p)
      (fun i _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero (z i)))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Polynomial.Monic.natDegree_pow (Polynomial.monic_X_sub_C (z i)),
      Polynomial.natDegree_X_sub_C, mul_one]
  calc ∑ i, Polynomial.rootMultiplicity (z i) p
      = (∏ i, (Polynomial.X - Polynomial.C (z i)) ^
          Polynomial.rootMultiplicity (z i) p).natDegree := hdeg.symm
    _ ≤ p.natDegree := Polynomial.natDegree_le_of_dvd (key Finset.univ) hp

theorem lemma_5_4_of_wron {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hz : Function.Injective z)
    (g : Fin (Module.finrank k (polySpan f)) → Polynomial k)
    (hdegW : (wron g).natDegree +
        Module.finrank k (polySpan f) * (Module.finrank k (polySpan f) - 1) ≤
      Module.finrank k (polySpan f) * d)
    (hpoint : ∀ i : Fin m, Polynomial.rootMultiplicity (z i) (f i) -
        (Module.finrank k (polySpan f) - 1) ≤ Polynomial.rootMultiplicity (z i) (wron g)) :
    (∑ i : Fin m, max ((Polynomial.rootMultiplicity (z i) (f i) : ℤ) -
        (Module.finrank k (polySpan f) : ℤ) + 1) 0) ≤
      (Module.finrank k (polySpan f) : ℤ) *
        ((d : ℤ) - (Module.finrank k (polySpan f) : ℤ) + 1) := by
  rcases Nat.eq_zero_or_pos (Module.finrank k (polySpan f)) with hr0 | hr
  · have hm0 : m = 0 := by
      rcases Nat.eq_zero_or_pos m with h | h
      · exact h
      · exfalso
        have := finite_polySpan f
        have hpos : 0 < Module.finrank k ↥(polySpan f) := by
          rw [Module.finrank_pos_iff_exists_ne_zero]
          exact ⟨⟨f ⟨0, h⟩, Submodule.subset_span ⟨⟨0, h⟩, rfl⟩⟩,
            fun hc => hf ⟨0, h⟩ (congrArg Subtype.val hc)⟩
        omega
    subst hm0
    simp [hr0]
  · exact pos_part_sum_le hr (fun i => Polynomial.rootMultiplicity (z i) (f i))
      (fun i => Polynomial.rootMultiplicity (z i) (wron g))
      (sum_rootMultiplicity_le_natDegree (wron g) hz) hpoint hdegW

theorem strong_arith {m d : ℕ} (r : ℤ) (e : Fin m → ℤ)
    (h : (∑ i, max (e i - r + 1) 0) ≤ r * ((d : ℤ) - r + 1)) :
    (∑ i, e i) ≤ r * (d : ℤ) + (r - 1) * ((m : ℤ) - r) := by
  have h1 : ∀ i : Fin m, e i ≤ max (e i - r + 1) 0 + (r - 1) := by
    intro i
    have := le_max_left (e i - r + 1) 0
    linarith
  calc ∑ i, e i ≤ ∑ i, (max (e i - r + 1) 0 + (r - 1)) := Finset.sum_le_sum (fun i _ => h1 i)
    _ = (∑ i, max (e i - r + 1) 0) + (m : ℤ) * (r - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ ≤ r * ((d : ℤ) - r + 1) + (m : ℤ) * (r - 1) := by linarith
    _ = r * (d : ℤ) + (r - 1) * ((m : ℤ) - r) := by ring

theorem lemma_5_4_strong_of_wron {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hz : Function.Injective z)
    (g : Fin (Module.finrank k (polySpan f)) → Polynomial k)
    (hdegW : (wron g).natDegree +
        Module.finrank k (polySpan f) * (Module.finrank k (polySpan f) - 1) ≤
      Module.finrank k (polySpan f) * d)
    (hpoint : ∀ i : Fin m, Polynomial.rootMultiplicity (z i) (f i) -
        (Module.finrank k (polySpan f) - 1) ≤ Polynomial.rootMultiplicity (z i) (wron g)) :
    (∑ i : Fin m, (Polynomial.rootMultiplicity (z i) (f i) : ℤ)) ≤
      (Module.finrank k (polySpan f) : ℤ) * (d : ℤ) +
        ((Module.finrank k (polySpan f) : ℤ) - 1) *
          ((m : ℤ) - (Module.finrank k (polySpan f) : ℤ)) :=
  strong_arith _ _ (lemma_5_4_of_wron f z hf hz g hdegW hpoint)

theorem lemma_5_4_strong_of_spanning {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (_hdeg : ∀ i, (f i).natDegree ≤ d) (hz : Function.Injective z)
    (g : Fin (Module.finrank k (polySpan f)) → Polynomial k)
    (hspan : ∀ i : Fin m, f i ∈ Submodule.span k (Set.range g))
    (hg : wron g ≠ 0)
    (hdegW : (wron g).natDegree + Module.finrank k (polySpan f) *
      (Module.finrank k (polySpan f) - 1) ≤ Module.finrank k (polySpan f) * d) :
    (∑ i : Fin m, (Polynomial.rootMultiplicity (z i) (f i) : ℤ)) ≤
      (Module.finrank k (polySpan f) : ℤ) * (d : ℤ) +
        ((Module.finrank k (polySpan f) : ℤ) - 1) *
          ((m : ℤ) - (Module.finrank k (polySpan f) : ℤ)) :=
  lemma_5_4_strong_of_wron f z hf hz g hdegW
    (fun i => le_rootMultiplicity_wron_of_mem g hg (hspan i) (hf i))

end LS

open scoped BigOperators
open Finset

namespace Wronk

variable {k : Type*} [Field k]

noncomputable def wmat {r : ℕ} (g : Fin r → Polynomial k) :
    Matrix (Fin r) (Fin r) (Polynomial k) :=
  fun l j => (Polynomial.derivative^[l.val]) (g j)

noncomputable def wron {r : ℕ} (g : Fin r → Polynomial k) : Polynomial k :=
  (wmat g).det

theorem natDegree_iterate_derivative_le (l : ℕ) (p : Polynomial k) :
    ((Polynomial.derivative^[l]) p).natDegree ≤ p.natDegree - l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    refine (Polynomial.natDegree_derivative_le _).trans ?_
    omega

theorem sum_tsub_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℕ)
    (h : ∀ i ∈ s, b i ≤ a i) :
    ∑ i ∈ s, (a i - b i) = (∑ i ∈ s, a i) - ∑ i ∈ s, b i := by
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx,
      ih (fun i hi => h i (by simp [hi]))]
    have hxle : b x ≤ a x := h x (by simp)
    have hsum_le : ∑ i ∈ s, b i ≤ ∑ i ∈ s, a i :=
      Finset.sum_le_sum fun i hi => h i (by simp [hi])
    omega

theorem natDegree_wron_le {r : ℕ} (g : Fin r → Polynomial k) :
    (wron g).natDegree ≤ (∑ j, (g j).natDegree) - ∑ l : Fin r, l.val := by
  rw [wron, Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine le_trans (Polynomial.natDegree_smul_le _ _) ?_
  by_cases hcase : ∃ i, (g i).natDegree < (σ i).val
  · obtain ⟨i, hi⟩ := hcase
    have hzero : (Polynomial.derivative^[(σ i).val]) (g i) = 0 :=
      Polynomial.iterate_derivative_eq_zero hi
    have h0 : ∏ i, (Polynomial.derivative^[(σ i).val]) (g i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    simp [wmat, h0]
  · push Not at hcase
    have hbound : (∏ i, (Polynomial.derivative^[(σ i).val]) (g i)).natDegree
        ≤ ∑ i, ((g i).natDegree - (σ i).val) :=
      (Polynomial.natDegree_prod_le Finset.univ _).trans
        (Finset.sum_le_sum fun i _ => natDegree_iterate_derivative_le _ _)
    have hsum : ∑ i : Fin r, ((g i).natDegree - (σ i).val)
        = (∑ i : Fin r, (g i).natDegree) - ∑ i : Fin r, (σ i).val :=
      sum_tsub_eq Finset.univ _ _ (fun i _ => hcase i)
    have hperm : ∑ i : Fin r, (σ i).val = ∑ l : Fin r, l.val :=
      Equiv.sum_comp σ (fun j : Fin r => j.val)
    rw [hsum, hperm] at hbound
    exact hbound

end Wronk

open scoped BigOperators

namespace LS

variable {k : Type*} [Field k]

theorem coeff_mul_of_natDegree_le {p q : Polynomial k} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single (a, b) ?_ ?_
  · rintro ⟨x1, x2⟩ hx hne
    have hx' : x1 + x2 = a + b := by simpa using hx
    rcases lt_trichotomy x1 a with h | h | h
    · have hz : q.coeff x2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hz, mul_zero]
    · exact absurd (by simp [h, show x2 = b by omega]) hne
    · have hz : p.coeff x1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hz, zero_mul]
  · intro h
    exact absurd (by simp) h

theorem coeff_prod_eq {ι : Type*} (s : Finset ι) (f : ι → Polynomial k) (a : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ a i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, a i) = ∏ i ∈ s, (f i).coeff (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hx' : (f x).natDegree ≤ a x := h x (Finset.mem_insert_self x s)
    have hs' : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, a i :=
      (Polynomial.natDegree_prod_le s f).trans
        (Finset.sum_le_sum fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert hx, Finset.sum_insert hx, Finset.prod_insert hx,
      coeff_mul_of_natDegree_le hx' hs', ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem coeff_det_eq {r : ℕ} (A : Matrix (Fin r) (Fin r) (Polynomial k)) (n : Fin r → ℕ)
    (_hn : ∀ j, j.val ≤ n j) (h0 : ∀ l j, n j < l.val → A l j = 0)
    (h : ∀ l j, (A l j).natDegree ≤ n j - l.val) :
    (A.det).coeff ((∑ j, n j) - (∑ l : Fin r, (l.val : ℕ))) =
      (Matrix.of fun l j => (A l j).coeff (n j - l.val)).det := by
  classical
  set N : ℕ := (∑ j, n j) - (∑ l : Fin r, (l.val : ℕ)) with hN
  have hL : (A.det).coeff N
      = ∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • (∏ i, A i (σ i)).coeff N := by
    rw [← Matrix.det_transpose, Matrix.det_apply, ← Polynomial.lcoeff_apply, map_sum]
    exact Finset.sum_congr rfl fun σ _ => Polynomial.coeff_smul _ _ _
  have hR : (Matrix.of fun l j => (A l j).coeff (n j - l.val)).det
      = ∑ σ : Equiv.Perm (Fin r),
          Equiv.Perm.sign σ • ∏ i, (A i (σ i)).coeff (n (σ i) - i.val) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ => by simp [Matrix.transpose_apply]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hcase : ∀ l : Fin r, l.val ≤ n (σ l)
  · have hsum : (∑ l : Fin r, (n (σ l) - l.val)) = N := by
      rw [hN, Finset.sum_tsub_distrib (s := Finset.univ) (f := fun l : Fin r => n (σ l))
        (g := fun l : Fin r => l.val) (fun l _ => hcase l), Equiv.sum_comp]
    rw [← hsum,
      coeff_prod_eq Finset.univ (fun i => A i (σ i)) (fun i => n (σ i) - i.val)
        (fun i _ => h i (σ i))]
  · simp only [not_forall, not_le] at hcase
    obtain ⟨l, hl⟩ := hcase
    have hz1 : (∏ i, A i (σ i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ l) (h0 l (σ l) hl)
    have hz2 : (∏ i, (A i (σ i)).coeff (n (σ i) - i.val)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ l) (by
        rw [h0 l (σ l) hl, Polynomial.coeff_zero])
    simp [hz1, hz2]

theorem coeff_sum_univ {ι : Type*} [Fintype ι] (f : ι → Polynomial k) (n : ℕ) :
    (∑ i, f i).coeff n = ∑ i, (f i).coeff n := by
  simp

noncomputable def fallPoly (l : ℕ) : Polynomial k :=
  ∏ i ∈ Finset.range l, (Polynomial.X - Polynomial.C ((i : ℕ) : k))

theorem fallPoly_monic (l : ℕ) : (fallPoly (k := k) l).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _i _ => Polynomial.monic_X_sub_C _

theorem fallPoly_natDegree (l : ℕ) : (fallPoly (k := k) l).natDegree = l := by
  induction l with
  | zero => simp [fallPoly]
  | succ m ih =>
    have h : fallPoly (k := k) (m + 1)
        = fallPoly (k := k) m * (Polynomial.X - Polynomial.C ((m : ℕ) : k)) := by
      simp [fallPoly, Finset.prod_range_succ]
    rw [h, Polynomial.natDegree_mul (fallPoly_monic m).ne_zero (Polynomial.monic_X_sub_C _).ne_zero,
      ih, Polynomial.natDegree_X_sub_C]

theorem eval_fallPoly (N l : ℕ) :
    (fallPoly (k := k) l).eval ((N : ℕ) : k) = (((N.descFactorial l : ℕ)) : k) := by
  by_cases h : l ≤ N
  · rw [fallPoly, Polynomial.eval_prod, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hi' : i < l := Finset.mem_range.mp hi
    have hle : i ≤ N := by omega
    have hstep : (Polynomial.eval ((N : ℕ) : k)
        (Polynomial.X - Polynomial.C ((i : ℕ) : k))) = ((N : k) - ((i : k))) := by
      simp
    rw [hstep, Nat.cast_sub hle]
  · have hN : N < l := by omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hN, Nat.cast_zero, fallPoly, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (i := N) (Finset.mem_range.mpr hN) (by simp)

theorem det_descFactorial_ne_zero [CharZero k] {r : ℕ} {n : Fin r → ℕ}
    (hn : Function.Injective n) :
    (Matrix.of fun (l j : Fin r) => ((((n j).descFactorial l.val : ℕ)) : k)).det ≠ 0 := by
  classical
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · subst h0
    rw [Matrix.det_fin_zero]
    exact one_ne_zero
  intro hdet
  have hdetT : (Matrix.of fun (j l : Fin r) => ((((n j).descFactorial l.val : ℕ)) : k)).det = 0 := by
    rw [← Matrix.det_transpose]
    exact hdet
  obtain ⟨v, hvne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  set Q : Polynomial k := ∑ l : Fin r, v l • fallPoly (k := k) l.val with hQ
  have hQeval : ∀ j : Fin r, Q.eval (((n j : ℕ)) : k) = 0 := by
    intro j
    have hj := congrFun hv j
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct] at hj
    rw [hQ, Polynomial.eval_finsetSum]
    have h2 : (∑ l : Fin r, v l * ((((n j).descFactorial l.val : ℕ)) : k)) = 0 := by
      rw [← hj]
      exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)
    refine Eq.trans (Finset.sum_congr rfl (fun l _ => ?_)) h2
    rw [Polynomial.eval_smul, eval_fallPoly, smul_eq_mul]
  have hQdeg : Q.natDegree < r := by
    rw [hQ]
    refine lt_of_le_of_lt
      (Polynomial.natDegree_sum_le_of_forall_le (n := r - 1) _ _ ?_) (by omega)
    intro l _
    refine le_trans (Polynomial.natDegree_smul_le _ _) ?_
    rw [fallPoly_natDegree]
    exact Nat.le_pred_of_lt l.isLt
  have hQzero : Q = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q ?_ hQeval ?_
    · intro a b hab
      have hcast : ((n a : ℕ) : k) = ((n b : ℕ) : k) := hab
      exact hn (Nat.cast_injective hcast)
    · simpa using hQdeg
  have hvzero : v = 0 := by
    by_contra hne
    obtain ⟨l₀, hl₀mem, hl₀max⟩ := Finset.exists_max_image
      (Finset.univ.filter (fun l : Fin r => v l ≠ 0)) (fun l : Fin r => l.val) (by
        obtain ⟨l, hl⟩ : ∃ l : Fin r, v l ≠ 0 := Function.ne_iff.mp hne
        exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩⟩)
    have hv₀ : v l₀ ≠ 0 := (Finset.mem_filter.mp hl₀mem).2
    have hcoeff : Q.coeff l₀.val = v l₀ := by
      rw [hQ, coeff_sum_univ]
      rw [Finset.sum_eq_single l₀]
      · rw [Polynomial.coeff_smul, smul_eq_mul]
        have h1 : (fallPoly (k := k) l₀.val).coeff l₀.val = 1 := by
          have hd : (fallPoly (k := k) l₀.val).natDegree = l₀.val := fallPoly_natDegree _
          nth_rewrite 2 [← hd]
          rw [Polynomial.coeff_natDegree, (fallPoly_monic l₀.val).leadingCoeff]
        rw [h1, mul_one]
      · intro l _ hl
        by_cases hvl : v l = 0
        · rw [hvl, zero_smul, Polynomial.coeff_zero]
        · have hle : l.val ≤ l₀.val :=
            hl₀max l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hvl⟩)
          have hlt : l.val < l₀.val := lt_of_le_of_ne hle (fun h => hl (Fin.ext h))
          have h0 : (fallPoly (k := k) l.val).coeff l₀.val = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [fallPoly_natDegree]; exact hlt)
          rw [Polynomial.coeff_smul, smul_eq_mul, h0, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ l₀) h
    rw [hQzero] at hcoeff
    simp only [Polynomial.coeff_zero] at hcoeff
    exact hv₀ hcoeff.symm
  exact hvne hvzero

theorem coeff_iterate_derivative_natDegree (p : Polynomial k) :
    ∀ l : ℕ, l ≤ p.natDegree →
      (Polynomial.derivative^[l] p).coeff (p.natDegree - l)
        = p.leadingCoeff * (((p.natDegree.descFactorial l : ℕ)) : k)
  | 0, _ => by
      rw [Function.iterate_zero, id]
      simp [Polynomial.coeff_natDegree]
  | (l + 1), hl => by
      have hl' : l ≤ p.natDegree := by omega
      have hrec := coeff_iterate_derivative_natDegree p l hl'
      have hstep : (Polynomial.derivative^[l + 1]) p
          = Polynomial.derivative ((Polynomial.derivative^[l]) p) := by
        rw [Function.iterate_succ_apply']
      have h2 : p.natDegree - (l + 1) = p.natDegree - l - 1 := by omega
      have h3 : p.natDegree - l - 1 + 1 = p.natDegree - l := by omega
      rw [hstep, h2, Polynomial.coeff_derivative, h3, hrec, Nat.descFactorial_succ]
      rw [← h3]
      push_cast
      ring

theorem wron_ne_zero_of_staircase [CharZero k] {r : ℕ} (g : Fin r → Polynomial k)
    (hne : ∀ j, g j ≠ 0)
    (hinj : Function.Injective fun j : Fin r => (g j).natDegree)
    (hmono : ∀ j : Fin r, (j : ℕ) ≤ (g j).natDegree) :
    wron g ≠ 0 := by
  classical
  have hbridge : wron g = (Matrix.of fun (l j : Fin r) =>
      (Polynomial.derivative^[l.val]) (g j)).det := by
    unfold wron
    rw [← Matrix.det_transpose]
    congr 1
  rw [hbridge]
  set n : Fin r → ℕ := fun j => (g j).natDegree with hn
  have h0 : ∀ l j : Fin r, n j < l.val → (Polynomial.derivative^[l.val]) (g j) = 0 := by
    intro l j hl
    exact Polynomial.iterate_derivative_eq_zero hl
  have hdeg : ∀ l j : Fin r,
      ((Matrix.of fun (l j : Fin r) => (Polynomial.derivative^[l.val]) (g j)) l j).natDegree
        ≤ n j - l.val := by
    intro l j
    exact Wronk.natDegree_iterate_derivative_le l.val (g j)
  have hcoeff := coeff_det_eq (Matrix.of fun (l j : Fin r) =>
    (Polynomial.derivative^[l.val]) (g j)) n hmono h0 hdeg
  have hdet_ne : (Matrix.of fun (l j : Fin r) =>
      ((Polynomial.derivative^[l.val]) (g j)).coeff (n j - l.val)).det ≠ 0 := by
    have hmat : (Matrix.of fun (l j : Fin r) =>
          ((Polynomial.derivative^[l.val]) (g j)).coeff (n j - l.val))
        = (Matrix.of fun (l j : Fin r) => ((((n j).descFactorial l.val : ℕ)) : k)) *
          Matrix.diagonal (fun j : Fin r => (g j).leadingCoeff) := by
      ext l j
      rw [Matrix.mul_diagonal]
      simp only [Matrix.of_apply]
      by_cases hl : l.val ≤ n j
      · have h1 : ((Polynomial.derivative^[l.val]) (g j)).coeff (n j - l.val)
            = (g j).leadingCoeff * ((((n j).descFactorial l.val : ℕ)) : k) :=
          coeff_iterate_derivative_natDegree (g j) l.val hl
        rw [h1]
        ring
      · have hlt : n j < l.val := by omega
        have h2 : ((Polynomial.derivative^[l.val]) (g j)).coeff (n j - l.val) = 0 := by
          rw [h0 l j hlt]
          exact Polynomial.coeff_zero _
        rw [h2, Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul]
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (det_descFactorial_ne_zero hinj)
      (Finset.prod_ne_zero_iff.mpr (fun j _ => Polynomial.leadingCoeff_ne_zero.mpr (hne j)))
  intro hz
  rw [hz, Polynomial.coeff_zero] at hcoeff
  simp only [Matrix.of_apply] at hcoeff
  exact hdet_ne hcoeff.symm

end LS

open scoped BigOperators

namespace LS

theorem wron_eq_wronk {k : Type*} [Field k] {r : ℕ} (g : Fin r → Polynomial k) :
    wron g = Wronk.wron g := by
  unfold wron Wronk.wron Wronk.wmat
  rw [← Matrix.det_transpose]
  congr 1

theorem natDegree_wron_add_le_of_staircase {k : Type*} [Field k] {r d : ℕ}
    (g : Fin r → Polynomial k)
    (hdeg : ∀ j, (g j).natDegree ≤ d - (r - 1 - (j : ℕ)))
    (hmono : ∀ j : Fin r, (j : ℕ) ≤ (g j).natDegree) :
    (wron g).natDegree + r * (r - 1) ≤ r * d := by
  classical
  have hrd : r ≤ d + 1 := by
    rcases Nat.eq_zero_or_pos r with h | h
    · omega
    · obtain ⟨k, hk⟩ : ∃ k : Fin r, (k : ℕ) = r - 1 := ⟨⟨r - 1, by omega⟩, rfl⟩
      have h1 := hdeg k
      have h2 := hmono k
      rw [hk] at h1 h2
      simp only [Nat.sub_self, Nat.sub_zero] at h1
      omega
  have hS_le : (∑ j : Fin r, (j : ℕ)) ≤ ∑ j : Fin r, (g j).natDegree :=
    Finset.sum_le_sum (fun j _ => hmono j)
  have hrev : (∑ j : Fin r, (r - 1 - (j : ℕ))) = ∑ j : Fin r, (j : ℕ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => r - 1 - i) r,
      Fin.sum_univ_eq_sum_range (fun i => i) r]
    exact Finset.sum_range_reflect (fun i => i) r
  have hsum_le : (∑ j : Fin r, (g j).natDegree) ≤ r * d - ∑ j : Fin r, (j : ℕ) := by
    refine le_trans (Finset.sum_le_sum (fun j _ => hdeg j)) ?_
    rw [Finset.sum_tsub_distrib (s := Finset.univ) (f := fun _ : Fin r => d)
      (g := fun j : Fin r => (r - 1 - (j : ℕ))) (fun j _ => by omega), hrev,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have htwo : (∑ j : Fin r, (j : ℕ)) + ∑ j : Fin r, (j : ℕ) = r * (r - 1) := by
    have hsplit : (∑ j : Fin r, (j : ℕ)) + ∑ j : Fin r, (j : ℕ)
        = ∑ j : Fin r, ((j : ℕ) + (r - 1 - (j : ℕ))) := by
      rw [Finset.sum_add_distrib, hrev]
    rw [hsplit]
    have hconst : ∀ j : Fin r, ((j : ℕ) + (r - 1 - (j : ℕ))) = (r - 1) := by
      intro j; have := j.isLt; omega
    rw [Finset.sum_congr rfl (fun j _ => hconst j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hbridge := wron_eq_wronk (k := k) g
  rw [hbridge]
  have h1 := Wronk.natDegree_wron_le g
  omega

theorem hdegW_of_staircase {k : Type*} [Field k] {r d : ℕ} (g : Fin r → Polynomial k)
    (hdeg : ∀ j, (g j).natDegree ≤ d - (r - 1 - (j : ℕ)))
    (hmono : ∀ j : Fin r, (j : ℕ) ≤ (g j).natDegree) :
    (wron g).natDegree + r * (r - 1) ≤ r * d :=
  natDegree_wron_add_le_of_staircase g hdeg hmono

theorem lemma_5_4_strong_of_staircase {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hdeg : ∀ i, (f i).natDegree ≤ d) (hz : Function.Injective z)
    (g : Fin (Module.finrank k (polySpan f)) → Polynomial k)
    (hspan : ∀ i : Fin m, f i ∈ Submodule.span k (Set.range g))
    (hstair : ∀ j : Fin (Module.finrank k (polySpan f)),
      (g j).natDegree ≤ d - (Module.finrank k (polySpan f) - 1 - (j : ℕ)))
    (hmono : ∀ j : Fin (Module.finrank k (polySpan f)), (j : ℕ) ≤ (g j).natDegree)
    (hWne : wron g ≠ 0) :
    (∑ i : Fin m, (Polynomial.rootMultiplicity (z i) (f i) : ℤ)) ≤
      (Module.finrank k (polySpan f) : ℤ) * (d : ℤ) +
        ((Module.finrank k (polySpan f) : ℤ) - 1) *
          ((m : ℤ) - (Module.finrank k (polySpan f) : ℤ)) :=
  lemma_5_4_strong_of_spanning f z hf hdeg hz g hspan hWne
    (hdegW_of_staircase g hstair hmono)

end LS

open scoped BigOperators

namespace LS

theorem lemma_5_4_strong_of_staircase' {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hdeg : ∀ i, (f i).natDegree ≤ d) (hz : Function.Injective z)
    (g : Fin (Module.finrank k (polySpan f)) → Polynomial k)
    (hspan : ∀ i : Fin m, f i ∈ Submodule.span k (Set.range g))
    (hne : ∀ j, g j ≠ 0)
    (hinj : Function.Injective fun j : Fin (Module.finrank k (polySpan f)) => (g j).natDegree)
    (hstair : ∀ j : Fin (Module.finrank k (polySpan f)),
      (g j).natDegree ≤ d - (Module.finrank k (polySpan f) - 1 - (j : ℕ)))
    (hmono : ∀ j : Fin (Module.finrank k (polySpan f)), (j : ℕ) ≤ (g j).natDegree) :
    (∑ i : Fin m, (Polynomial.rootMultiplicity (z i) (f i) : ℤ)) ≤
      (Module.finrank k (polySpan f) : ℤ) * (d : ℤ) +
        ((Module.finrank k (polySpan f) : ℤ) - 1) *
          ((m : ℤ) - (Module.finrank k (polySpan f) : ℤ)) :=
  lemma_5_4_strong_of_staircase f z hf hdeg hz g hspan hstair hmono
    (wron_ne_zero_of_staircase g hne hinj hmono)

end LS

open scoped BigOperators

namespace LS

variable {k : Type*} [Field k]

theorem coeff_sum_finset {ι : Type*} (s : Finset ι) (f : ι → Polynomial k) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  simp

theorem exists_staggered (V : Submodule k (Polynomial k)) [FiniteDimensional k V] (d : ℕ)
    (hdeg : ∀ p ∈ V, p.natDegree ≤ d) :
    ∃ g : Fin (Module.finrank k V) → Polynomial k,
      Submodule.span k (Set.range g) = V ∧
      (∀ j, g j ≠ 0) ∧
      Function.Injective (fun j : Fin (Module.finrank k V) => (g j).natDegree) ∧
      (∀ j : Fin (Module.finrank k V), (j : ℕ) ≤ (g j).natDegree) ∧
      (∀ j : Fin (Module.finrank k V),
        (g j).natDegree ≤ d - (Module.finrank k V - 1 - (j : ℕ))) := by
  classical
  set T : Finset ℕ := (Finset.range (d + 1)).filter (fun n => ∃ p ∈ V, p ≠ 0 ∧ p.natDegree = n)
    with hT
  set P : ℕ → Polynomial k := fun n =>
    if h : ∃ p ∈ V, p ≠ 0 ∧ p.natDegree = n then Classical.choose h else 0 with hP
  have hPspec : ∀ n, (∃ p ∈ V, p ≠ 0 ∧ p.natDegree = n) →
      P n ∈ V ∧ P n ≠ 0 ∧ (P n).natDegree = n := by
    intro n h
    have h1 : P n = Classical.choose h := by simp only [hP]; rw [dif_pos h]
    rw [h1]
    exact Classical.choose_spec h
  have hmemT : ∀ p ∈ V, p ≠ 0 → p.natDegree ∈ T := by
    intro p hp hp0
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hdeg p hp; omega), p, hp, hp0, rfl⟩
  set e := T.orderEmbOfFin (rfl : T.card = T.card) with he
  have hemem : ∀ j : Fin T.card, (e j : ℕ) ∈ T := fun j => Finset.orderEmbOfFin_mem T rfl j
  set G : Fin T.card → Polynomial k := fun j => P (e j) with hG
  have hGspec : ∀ j : Fin T.card, G j ∈ V ∧ G j ≠ 0 ∧ (G j).natDegree = (e j : ℕ) := fun j =>
    hPspec (e j) (Finset.mem_filter.mp (hemem j)).2
  have hrange : ∀ n ∈ T, ∃ j : Fin T.card, (e j : ℕ) = n := by
    intro n hn
    have h2 : n ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hn
    obtain ⟨j, hj⟩ := h2
    exact ⟨j, hj⟩

  set φ : ℕ → ℕ := fun m => if h : m < T.card then (e ⟨m, h⟩ : ℕ) else 0 with hφ
  have hφj : ∀ m (hm : m < T.card), φ m = (e ⟨m, hm⟩ : ℕ) := by
    intro m hm
    rw [hφ]
    simp only [dif_pos hm]
  have hmono_e : ∀ j : Fin T.card, (j : ℕ) ≤ (e j : ℕ) := by
    intro j
    have himg : ((Finset.range ((j : ℕ) + 1))).image φ ⊆ Finset.range ((e j : ℕ) + 1) := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_range] at hm ⊢
      rw [hφj m (by omega)]
      have hm' : m ≤ (j : ℕ) := by omega
      have hle : ((⟨m, by omega⟩ : Fin T.card)) ≤ j := by
        simp only [Fin.le_def]
        exact hm'
      have h1 := e.monotone hle
      omega
    have hc : (((Finset.range ((j : ℕ) + 1))).image φ).card = (j : ℕ) + 1 := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_range] at ha hb
        simp only [hφj a (by omega), hφj b (by omega)] at hab
        have h2 : (⟨a, by omega⟩ : Fin T.card) = ⟨b, by omega⟩ := e.injective hab
        simpa using congrArg Fin.val h2
    have h2 := Finset.card_le_card himg
    rw [hc, Finset.card_range] at h2
    omega
  have hdeg_le : ∀ j : Fin T.card, (e j : ℕ) ≤ d - (T.card - 1 - (j : ℕ)) := by
    intro j
    have hjT : (e j : ℕ) ∈ T := hemem j
    have hjd : (e j : ℕ) ≤ d := by
      have h3 := Finset.mem_range.mp (Finset.mem_filter.mp hjT).1
      omega
    have himg : (((Finset.range T.card).filter (fun m => (j : ℕ) < m)).image φ) ⊆
        Finset.Icc ((e j : ℕ) + 1) d := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hm1, hm2⟩ := Finset.mem_filter.mp hm
      have hmlt : m < T.card := Finset.mem_range.mp hm1
      rw [hφj m hmlt]
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · have hm' : (j : ℕ) < m := hm2
        have hlt : j < (⟨m, by omega⟩ : Fin T.card) := by
          simp only [Fin.lt_def]
          exact hm'
        have h1 := e.strictMono hlt
        omega
      · have h3 := Finset.mem_range.mp (Finset.mem_filter.mp (hemem ⟨m, hmlt⟩)).1
        omega
    have hc : ((((Finset.range T.card).filter (fun m => (j : ℕ) < m)).image φ)).card
        = T.card - 1 - (j : ℕ) := by
      have hA : ((Finset.range T.card).filter (fun m => (j : ℕ) < m))
          = Finset.Ico ((j : ℕ) + 1) T.card := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [Finset.card_image_of_injOn, hA, Nat.card_Ico]
      · omega
      · intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
        simp only [hφj a (by omega), hφj b (by omega)] at hab
        have h2 : (⟨a, by omega⟩ : Fin T.card) = ⟨b, by omega⟩ := e.injective hab
        simpa using congrArg Fin.val h2
    have h2 := Finset.card_le_card himg
    rw [hc, Nat.card_Icc] at h2
    omega

  have hLI : LinearIndependent k G := by
    refine linearIndependent_iff'.mpr ?_
    intro s a ha i0 hi0s
    by_contra hi0a
    have hne : ({i ∈ s | a i ≠ 0} : Finset (Fin T.card)).Nonempty :=
      ⟨i0, Finset.mem_filter.mpr ⟨hi0s, hi0a⟩⟩
    obtain ⟨i1, hi1mem, hi1max⟩ :=
      Finset.exists_max_image {i ∈ s | a i ≠ 0} (fun i : Fin T.card => (e i : ℕ)) hne
    have hi1s : i1 ∈ s := (Finset.mem_filter.mp hi1mem).1
    have hi1a : a i1 ≠ 0 := (Finset.mem_filter.mp hi1mem).2
    have hcoeff : (∑ i ∈ s, a i • G i).coeff (e i1 : ℕ) = a i1 * (G i1).coeff (e i1 : ℕ) := by
      rw [coeff_sum_finset, Finset.sum_eq_single i1]
      · rw [Polynomial.coeff_smul, smul_eq_mul]
      · intro i his hne'
        rw [Polynomial.coeff_smul, smul_eq_mul]
        by_cases hai : a i = 0
        · rw [hai, zero_mul]
        · have hmem : i ∈ {j ∈ s | a j ≠ 0} := Finset.mem_filter.mpr ⟨his, hai⟩
          have hle := hi1max i hmem
          have hlt : (e i : ℕ) < (e i1 : ℕ) := lt_of_le_of_ne hle (fun h => hne' (e.injective h))
          have h0 : (G i).coeff (e i1 : ℕ) = 0 := by
            refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
            rw [(hGspec i).2.2]
            exact hlt
          rw [h0, mul_zero]
      · intro h
        exact absurd hi1s h
    have hlc : (G i1).coeff (e i1 : ℕ) ≠ 0 := by
      have hd : (G i1).natDegree = (e i1 : ℕ) := (hGspec i1).2.2
      rw [← hd, Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr (hGspec i1).2.1
    have h5 : (∑ i ∈ s, a i • G i).coeff (e i1 : ℕ) = 0 := by rw [ha, Polynomial.coeff_zero]
    rw [hcoeff] at h5
    exact mul_ne_zero hi1a hlc h5

  have hspan_eq : Submodule.span k (Set.range G) = V := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro p ⟨j, rfl⟩
      exact (hGspec j).1
    · intro q hq
      have hmain : ∀ n : ℕ, ∀ p ∈ V, p.natDegree ≤ n → p ∈ Submodule.span k (Set.range G) := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro p hp hpn
          rcases eq_or_ne p 0 with rfl | hp0
          · exact Submodule.zero_mem _
          · obtain ⟨j, hj⟩ := hrange p.natDegree (hmemT p hp hp0)
            have hgjdeg : (G j).natDegree = p.natDegree := by rw [(hGspec j).2.2, hj]
            have hcoeffj : (G j).coeff p.natDegree ≠ 0 := by
              rw [← hgjdeg, Polynomial.coeff_natDegree]
              exact Polynomial.leadingCoeff_ne_zero.mpr (hGspec j).2.1
            set c : k := p.coeff p.natDegree / (G j).coeff p.natDegree with hc
            have hcoeff0 : (p - c • G j).coeff p.natDegree = 0 := by
              rw [Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul, hc,
                div_mul_cancel₀ _ hcoeffj, sub_self]
            have hp'V : p - c • G j ∈ V :=
              Submodule.sub_mem V hp (Submodule.smul_mem V c (hGspec j).1)
            rcases eq_or_ne (p - c • G j) 0 with hzero | hne'
            · have hpc : p = c • G j := by
                rw [← sub_eq_zero]
                exact hzero
              rw [hpc]
              exact Submodule.smul_mem _ c (Submodule.subset_span ⟨j, rfl⟩)
            · have hle : (p - c • G j).natDegree ≤ p.natDegree := by
                refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
                refine max_le le_rfl ?_
                rw [Polynomial.smul_eq_C_mul]
                by_cases hc0 : c = 0
                · simp [hc0]
                · rw [Polynomial.natDegree_C_mul hc0, hgjdeg]
              have hne2 : (p - c • G j).natDegree ≠ p.natDegree := by
                intro h3
                have h4 : (p - c • G j).coeff (p - c • G j).natDegree ≠ 0 := by
                  rw [Polynomial.coeff_natDegree]
                  exact Polynomial.leadingCoeff_ne_zero.mpr hne'
                rw [h3, hcoeff0] at h4
                exact h4 rfl
              have hlt : (p - c • G j).natDegree < n := by omega
              have hih := ih (p - c • G j).natDegree hlt (p - c • G j) hp'V le_rfl
              have heq : p = (p - c • G j) + c • G j := by abel
              rw [heq]
              exact Submodule.add_mem _ hih (Submodule.smul_mem _ c (Submodule.subset_span ⟨j, rfl⟩))
      exact hmain q.natDegree q hq le_rfl

  have hcard : T.card = Module.finrank k V := by
    have h1 : Module.finrank k (Submodule.span k (Set.range G)) = T.card := by
      simpa using finrank_span_eq_card hLI
    rw [hspan_eq] at h1
    exact h1.symm
  refine ⟨fun j => G (Fin.cast hcard.symm j), ?_, ?_, ?_, ?_, ?_⟩
  · have hrange' : Set.range (fun j : Fin (Module.finrank k V) => G (Fin.cast hcard.symm j))
        = Set.range G := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨Fin.cast hcard j, by simp⟩
    rw [hrange']
    exact hspan_eq
  · intro j
    exact (hGspec _).2.1
  · intro i j hij
    have h3 : (e (Fin.cast hcard.symm i) : ℕ) = (e (Fin.cast hcard.symm j) : ℕ) := by
      rw [← (hGspec (Fin.cast hcard.symm i)).2.2, ← (hGspec (Fin.cast hcard.symm j)).2.2]
      exact hij
    have h4 : Fin.cast hcard.symm i = Fin.cast hcard.symm j := e.injective h3
    exact Fin.cast_injective hcard.symm h4
  · intro j
    have h1 := hmono_e (Fin.cast hcard.symm j)
    have h2 := (hGspec (Fin.cast hcard.symm j)).2.2
    simp only [Fin.val_cast] at h1
    rw [h2]
    exact h1
  · intro j
    have h1 := hdeg_le (Fin.cast hcard.symm j)
    have h2 := (hGspec (Fin.cast hcard.symm j)).2.2
    rw [h2]
    simpa [hcard, Fin.val_cast] using h1

end LS

open scoped BigOperators

namespace LS

theorem natDegree_le_of_mem_polySpan {k : Type*} [Field k] {m d : ℕ} {f : Fin m → Polynomial k}
    (hdeg : ∀ i, (f i).natDegree ≤ d) {g : Polynomial k} (hg : g ∈ polySpan f) :
    g.natDegree ≤ d := by
  classical
  induction hg using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hdeg i
  | zero => simp
  | add x y _ _ hx hy => exact le_trans (Polynomial.natDegree_add_le x y) (max_le hx hy)
  | smul a x _ hx => exact le_trans (Polynomial.natDegree_smul_le a x) hx

theorem lemma_5_4_strong {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hdeg : ∀ i, (f i).natDegree ≤ d)
    (hz : Function.Injective z) :
    (∑ i : Fin m, (Polynomial.rootMultiplicity (z i) (f i) : ℤ)) ≤
      (Module.finrank k (polySpan f) : ℤ) * (d : ℤ) +
        ((Module.finrank k (polySpan f) : ℤ) - 1) *
          ((m : ℤ) - (Module.finrank k (polySpan f) : ℤ)) := by
  have : FiniteDimensional k ↥(polySpan f) := finite_polySpan f
  obtain ⟨g, hspan, hne, hinj, hmono, hstair⟩ :=
    exists_staggered (polySpan f) d (fun p hp => natDegree_le_of_mem_polySpan hdeg hp)
  exact lemma_5_4_strong_of_staircase' f z hf hdeg hz g
    (fun i => by rw [hspan]; exact Submodule.subset_span ⟨i, rfl⟩) hne hinj hstair hmono

end LS
end

section
open scoped BigOperators
open Finset

namespace LandauSiegel

def absD (D : ℤ) : ℝ := |(D : ℝ)|

def Admissible (D : ℤ) : Prop :=
  3 ≤ absD D ∧ ∀ n : ℤ, D ≠ n * n

theorem three_le_absD {D : ℤ} (hD : Admissible D) : 3 ≤ absD D := hD.1

def kroneckerPrime (D : ℤ) (p : ℕ) : ℤ :=
  if p = 2 then
    (if Even D then 0 else if D % 8 = 1 ∨ D % 8 = 7 then 1 else -1)
  else jacobiSym D p

noncomputable def primeSum (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ (range (N + 1)).filter Nat.Prime, f p

noncomputable def inertSum (D : ℤ) (N : ℕ) : ℝ :=
  primeSum (fun p ↦ if kroneckerPrime D p = -1 then Real.log p / p else 0) N

noncomputable def inertSumGe (D : ℤ) (p₀ : ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ ((range (N + 1)).filter Nat.Prime).filter (fun p : ℕ ↦ p₀ ≤ (p : ℝ)),
    if kroneckerPrime D p = -1 then Real.log p / p else 0

noncomputable def mfun (x : ℝ) : ℝ :=
  primeSum (fun p ↦ Real.log p / p) ⌊x⌋₊ - Real.log x

theorem chebyshev_theta (N : ℕ) :
    primeSum (fun p ↦ Real.log p) N ≤ (N : ℝ) * Real.log 4 := by
  have h : primeSum (fun p => Real.log p) N = Chebyshev.theta (N : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range, primeSum]
  rw [h]
  calc Chebyshev.theta (N : ℝ) ≤ Real.log 4 * (N : ℝ) :=
        Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)
    _ = (N : ℝ) * Real.log 4 := by ring

theorem mertens_upper {N : ℕ} (hN : 1 ≤ N) :
    primeSum (fun p ↦ Real.log p / p) N ≤ Real.log (4 * (N : ℝ)) := by
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h := Mertens.sum_log_prime_div_sub_le hNR
  simp only [Nat.floor_natCast] at h
  calc
    primeSum (fun p ↦ Real.log p / p) N
        = ∑ p ∈ Nat.primesLE N, Real.log p / p := by
          rw [primeSum, ← Nat.primesLE_eq_filter_range]
    _ ≤ Real.log (N : ℝ) + Real.log 4 := by linarith
    _ = Real.log (4 * (N : ℝ)) := by
      rw [Real.log_mul (by norm_num) hNpos.ne']
      ring

theorem inertSum_le_inertSumGe_add {D : ℤ} {N : ℕ} {p₀ : ℝ} :
    inertSum D N ≤ inertSumGe D p₀ N + (mfun p₀ + Real.log p₀) := by
  classical
  set s := (range (N + 1)).filter Nat.Prime with hs
  have hi : inertSum D N = ∑ p ∈ s, (if kroneckerPrime D p = -1 then Real.log p / p else 0) := by
    simp only [inertSum, primeSum, hs]
  have hge : inertSumGe D p₀ N
      = ∑ p ∈ s.filter (fun p : ℕ => p₀ ≤ (p : ℝ)),
          (if kroneckerPrime D p = -1 then Real.log p / p else 0) := by
    simp only [inertSumGe, hs]
  have hsplit := Finset.sum_filter_add_sum_filter_not s (fun p : ℕ => p₀ ≤ (p : ℝ))
    (f := fun p => if kroneckerPrime D p = -1 then Real.log p / p else 0)
  have hB : ∑ p ∈ s.filter (fun p : ℕ => ¬ (p₀ ≤ (p : ℝ))),
        (if kroneckerPrime D p = -1 then Real.log p / p else 0)
      ≤ primeSum (fun p => Real.log p / p) ⌊p₀⌋₊ := by
    have h1 : ∑ p ∈ s.filter (fun p : ℕ => ¬ (p₀ ≤ (p : ℝ))),
          (if kroneckerPrime D p = -1 then Real.log p / p else 0)
        ≤ ∑ p ∈ s.filter (fun p : ℕ => ¬ (p₀ ≤ (p : ℝ))), Real.log p / p := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpp : p.Prime := by
        rw [Finset.mem_filter, hs, Finset.mem_filter] at hp
        exact hp.1.2
      split_ifs with h
      · exact le_rfl
      · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_le)) (by positivity)
    refine le_trans h1 ?_
    have hsub : s.filter (fun p : ℕ => ¬ (p₀ ≤ (p : ℝ)))
        ⊆ (range (⌊p₀⌋₊ + 1)).filter Nat.Prime := by
      intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hps, hlt⟩ := hp
      rw [Finset.mem_filter] at hps
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hps.2⟩
      have hple : (p : ℝ) ≤ p₀ := by
        have : (p : ℝ) < p₀ := not_le.mp hlt
        linarith
      have := Nat.le_floor hple
      omega
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro p hp _
    rw [Finset.mem_filter] at hp
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.2.one_le)) (by positivity)
  have hB2 : primeSum (fun p => Real.log p / p) ⌊p₀⌋₊ = mfun p₀ + Real.log p₀ := by
    simp only [mfun, primeSum]
    ring
  rw [hi, hge]
  linarith [hsplit, hB, hB2]

theorem log_product_prime_sum_le {M : ℤ} (_hM : M ≠ 0) (N : ℕ) :
    (∑ p ∈ (range (N + 1)).filter Nat.Prime,
      (padicValNat p M.natAbs : ℝ) * Real.log p) ≤ Real.log |(M : ℝ)| := by
  set s := (range (N + 1)).filter Nat.Prime with hs
  have hcast : ((M.natAbs : ℕ) : ℝ) = |(M : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hfac : ∀ p ∈ s, (padicValNat p M.natAbs : ℝ) = (M.natAbs.factorization p : ℝ) := by
    intro p hp
    rw [Nat.factorization_def _ (Finset.mem_filter.mp hp).2]
  have hstep0 : ∑ p ∈ s, (padicValNat p M.natAbs : ℝ) * Real.log p
      = ∑ p ∈ s, (M.natAbs.factorization p : ℝ) * Real.log p :=
    Finset.sum_congr rfl fun p hp => by rw [hfac p hp]
  have hstep1 : ∑ p ∈ s, (M.natAbs.factorization p : ℝ) * Real.log p
      = ∑ p ∈ s ∩ M.natAbs.factorization.support,
          (M.natAbs.factorization p : ℝ) * Real.log p := by
    refine (Finset.sum_subset (Finset.inter_subset_left) ?_).symm
    intro x hx hxnot
    have hx0 : M.natAbs.factorization x = 0 := by
      by_contra h
      exact hxnot (Finset.mem_inter.mpr ⟨hx, Finsupp.mem_support_iff.mpr h⟩)
    rw [hx0]
    simp
  rw [hstep0, hstep1]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right) ?_) ?_
  · intro p hp hpnot
    have hpp : p.Prime := by
      rw [Nat.support_factorization] at hp
      exact Nat.prime_of_mem_primeFactors hp
    have h1 : (0 : ℝ) ≤ (M.natAbs.factorization p : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_le)
    positivity
  · rw [← hcast, Real.log_nat_eq_sum_factorization, Finsupp.sum]

noncomputable def Omega (N : ℕ) (p₀ : ℝ) : Finset (ℕ × ℕ) :=
  (range N ×ˢ range N).filter
    (fun q : ℕ × ℕ ↦ (q.1 : ℝ) + p₀ * (q.2 : ℝ) < (N : ℝ))

noncomputable def J (N : ℕ) (p₀ : ℝ) : ℕ := (Omega N p₀).card

noncomputable def rBareSum (N : ℕ) (p₀ : ℝ) : ℝ :=
  ∑ q ∈ Omega N p₀, (q.1 : ℝ)

noncomputable def rSum (N : ℕ) (p₀ : ℝ) : ℝ :=
  ∑ q ∈ Omega N p₀, ((q.1 : ℝ) + 1 / 2)

noncomputable def sSum (N : ℕ) (p₀ : ℝ) : ℝ :=
  ∑ q ∈ Omega N p₀, ((q.2 : ℝ) - 1 / 2)

theorem mem_Omega_iff {N : ℕ} {p₀ : ℝ} {q : ℕ × ℕ} :
    q ∈ Omega N p₀ ↔
      q.1 < N ∧ q.2 < N ∧ (q.1 : ℝ) + p₀ * (q.2 : ℝ) < (N : ℝ) := by
  simp [Omega, and_assoc]

theorem Omega_mem_totalDegree {N : ℕ} {p₀ : ℝ} (hp₀ : 1 ≤ p₀)
    {q : ℕ × ℕ} (hq : q ∈ Omega N p₀) : q.1 + q.2 < N := by
  rw [mem_Omega_iff] at hq
  obtain ⟨h1, h2, h3⟩ := hq
  have hq2 : (q.2 : ℝ) ≤ p₀ * (q.2 : ℝ) := by
    have h0 : (0 : ℝ) ≤ (q.2 : ℝ) := by positivity
    nlinarith
  have : ((q.1 + q.2 : ℕ) : ℝ) < (N : ℝ) := by push_cast; linarith
  exact_mod_cast this

theorem Omega_mem_wDegree {N : ℕ} {p₀ : ℝ} (_hp₀ : 0 < p₀)
    {q : ℕ × ℕ} (hq : q ∈ Omega N p₀) : p₀ * (q.2 : ℝ) < N := by
  rw [mem_Omega_iff] at hq
  have h1 : (0 : ℝ) ≤ (q.1 : ℝ) := by positivity
  linarith [hq.2.2]

theorem lemma_5_3 {N : ℕ} (hN : 1 ≤ N) {p₀ : ℝ} (hp₀ : 1 ≤ p₀) :
    (N : ℝ) ^ 2 / (2 * p₀) ≤ (J N p₀ : ℝ) ∧
      (J N p₀ : ℝ) ≤ ((N : ℝ) + p₀ + 1) ^ 2 / (2 * p₀) ∧
      (N : ℝ) ^ 3 / (6 * p₀) ≤ rSum N p₀ ∧
      sSum N p₀ ≤ (N : ℝ) ^ 3 / (6 * p₀ ^ 2) + (N : ℝ) ^ 2 / (2 * p₀ ^ 2) := by
  exact Lattice.lemma_lattice hN hp₀

noncomputable def polySpan {k : Type*} [Field k] {m : ℕ}
    (f : Fin m → Polynomial k) : Submodule k (Polynomial k) :=
  Submodule.span k (Set.range f)

theorem lemma_5_4_strong {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hdeg : ∀ i, (f i).natDegree ≤ d)
    (hz : Function.Injective z) :
    (∑ i : Fin m, (Polynomial.rootMultiplicity (z i) (f i) : ℤ)) ≤
      (Module.finrank k (polySpan f) : ℤ) * (d : ℤ) +
        ((Module.finrank k (polySpan f) : ℤ) - 1) *
          ((m : ℤ) - (Module.finrank k (polySpan f) : ℤ)) := by
  exact LS.lemma_5_4_strong f z hf hdeg hz

noncomputable def sizeO (D : ℤ) (A : ℤ√D) : ℝ :=
  |(A.re : ℝ)| + |(A.im : ℝ)| * Real.sqrt (absD D)

def absDInt (D : ℤ) : ℤ := (D.natAbs : ℤ)

noncomputable def coeffO (D : ℤ) (r s ℓ : ℕ) (A : ℤ√D) : ℤ√D :=
  ((r.descFactorial ℓ : ℕ) : ℤ√D) * A ^ (r - ℓ) * (star A) ^ s

def tracePair (D : ℤ) (A B : ℤ√D) : ℤ :=
  2 * (A.re * B.re + absDInt D * A.im * B.im)

noncomputable def gramMatrix (D : ℤ) (N L : ℕ) (Ω : Finset (ℕ × ℕ))
    (Z : Fin N → ℤ√D) : Matrix ↥Ω ↥Ω ℤ :=
  Matrix.of fun j j' ↦ ∑ k : Fin L × Fin N,
    tracePair D (coeffO D j.1.1 j.1.2 k.1 (Z k.2))
      (coeffO D j'.1.1 j'.1.2 k.1 (Z k.2))

noncomputable def bigM (D : ℤ) (N L : ℕ) (Ω : Finset (ℕ × ℕ))
    (Z : Fin N → ℤ√D) : ℤ :=
  (gramMatrix D N L Ω Z).det

noncomputable def embC (D : ℤ) (A : ℤ√D) : ℂ :=
  if 0 ≤ D then
    (((A.re : ℝ) + (A.im : ℝ) * Real.sqrt (absD D) : ℝ) : ℂ)
  else
    (A.re : ℂ) + (A.im : ℂ) * ((Real.sqrt (absD D) : ℝ) * Complex.I)

noncomputable def vVecC (D : ℤ) (N L : ℕ) (Ω : Finset (ℕ × ℕ))
    (Z : Fin N → ℤ√D) (j : ↥Ω) (k : Fin L × Fin N × Fin 2) : ℂ :=
  if k.2.2 = 0 then
    embC D (coeffO D j.1.1 j.1.2 k.1 (Z k.2.1))
  else
    embC D (star (coeffO D j.1.1 j.1.2 k.1 (Z k.2.1)))

noncomputable def gramC (D : ℤ) (N L : ℕ) (Ω : Finset (ℕ × ℕ))
    (Z : Fin N → ℤ√D) : Matrix ↥Ω ↥Ω ℂ :=
  Matrix.of fun j j' ↦ ∑ k,
    vVecC D N L Ω Z j k * starRingEnd ℂ (vVecC D N L Ω Z j' k)

theorem bigM_eq_det_gramC {D : ℤ} (hD : Admissible D)
    (N L : ℕ) (Ω : Finset (ℕ × ℕ)) (Z : Fin N → ℤ√D) :
    (bigM D N L Ω Z : ℂ) = (gramC D N L Ω Z).det := by

  obtain ⟨-, -⟩ := hD
  have hs : Real.sqrt (absD D) * Real.sqrt (absD D) = absD D :=
    Real.mul_self_sqrt (abs_nonneg _)
  have hcast : ((absDInt D : ℤ) : ℝ) = absD D := by
    simp [absDInt, absD, Nat.cast_natAbs]

  have hmul : ∀ A B : ℤ√D,
      ((tracePair D A B : ℤ) : ℂ) =
        embC D A * starRingEnd ℂ (embC D B) +
          embC D (star A) * starRingEnd ℂ (embC D (star B)) := by
    intro A B
    by_cases h : 0 ≤ D
    · apply Complex.ext
      · simp [embC, if_pos h, Zsqrtd.re_star, Zsqrtd.im_star, tracePair, hcast]
        linear_combination (-(2 * (A.im : ℝ) * (B.im : ℝ))) * hs
      · simp [embC, if_pos h, Zsqrtd.re_star, Zsqrtd.im_star, tracePair, hcast]
    · apply Complex.ext
      · simp [embC, if_neg h, Zsqrtd.re_star, Zsqrtd.im_star, tracePair, hcast]
        linear_combination (-(2 * (A.im : ℝ) * (B.im : ℝ))) * hs
      · simp [embC, if_neg h, Zsqrtd.re_star, Zsqrtd.im_star, tracePair, hcast]
        ring

  have hstep : ∀ (j j' : ↥Ω),
      (∑ k : Fin L × Fin N, ((tracePair D (coeffO D j.1.1 j.1.2 k.1 (Z k.2))
        (coeffO D j'.1.1 j'.1.2 k.1 (Z k.2)) : ℤ) : ℂ))
      = ∑ k : Fin L × Fin N × Fin 2,
          vVecC D N L Ω Z j k * starRingEnd ℂ (vVecC D N L Ω Z j' k) := by
    intro j j'
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fin.sum_univ_two]
    have h0 : vVecC D N L Ω Z j (a, b, 0) =
        embC D (coeffO D j.1.1 j.1.2 a (Z b)) := by simp [vVecC]
    have h0' : vVecC D N L Ω Z j' (a, b, 0) =
        embC D (coeffO D j'.1.1 j'.1.2 a (Z b)) := by simp [vVecC]
    have h1 : vVecC D N L Ω Z j (a, b, 1) =
        embC D (star (coeffO D j.1.1 j.1.2 a (Z b))) := by simp [vVecC]
    have h1' : vVecC D N L Ω Z j' (a, b, 1) =
        embC D (star (coeffO D j'.1.1 j'.1.2 a (Z b))) := by simp [vVecC]
    rw [h0, h0', h1, h1']
    exact hmul _ _
  have hmat : (gramMatrix D N L Ω Z).map (Int.castRingHom ℂ) = gramC D N L Ω Z := by
    ext j j'
    simp only [Matrix.map_apply, gramMatrix, gramC, Matrix.of_apply, Int.coe_castRingHom]
    push_cast
    exact hstep j j'
  show ((gramMatrix D N L Ω Z).det : ℂ) = (gramC D N L Ω Z).det
  rw [show ((gramMatrix D N L Ω Z).det : ℂ)
      = (Int.castRingHom ℂ) (gramMatrix D N L Ω Z).det from rfl]
  rw [RingHom.map_det]
  rw [show (Int.castRingHom ℂ).mapMatrix (gramMatrix D N L Ω Z)
      = (gramMatrix D N L Ω Z).map (Int.castRingHom ℂ) from rfl, hmat]

namespace Theorem5_2

noncomputable def evalBound (D : ℤ) (N : ℕ) : ℝ :=
  2 * Real.sqrt (N : ℝ) * (absD D) ^ ((1 : ℝ) / 4)

def SmallEvaluations (D : ℤ) {N : ℕ} (Z : Fin N → ℤ√D) : Prop :=
  ∀ i, ‖embC D (Z i)‖ ≤ evalBound D N ∧
    ‖embC D (star (Z i))‖ ≤ evalBound D N

section Parameters

variable (D : ℤ) (N L : ℕ) (p₀ : ℝ)
variable (hD : Admissible D)
variable (hND : Real.sqrt (absD D) ≤ (N : ℝ))
variable (hp₀ : 1 ≤ p₀)
variable (hL : 1 ≤ L)
variable (hL_lower : 2 * (N : ℝ) / p₀ ≤ (L : ℝ))
variable (Ω : Finset (ℕ × ℕ))
variable (Z : Fin N → ℤ√D)
variable (hZ : Function.Injective Z)
variable (hZb : SmallEvaluations D Z)

theorem two_le_N (hD : Admissible D)
    (hND : Real.sqrt (absD D) ≤ (N : ℝ)) : 2 ≤ N := by
  have h3 : 3 ≤ absD D := three_le_absD hD
  have hs : Real.sqrt 3 ≤ (N : ℝ) := le_trans (Real.sqrt_le_sqrt h3) hND
  have h1 : (1 : ℝ) < (N : ℝ) := by
    have h13 : (1 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have h1' : 1 < N := by exact_mod_cast h1
  omega

theorem exists_small_set (hD : Admissible D) (hN : 1 ≤ N) :
    ∃ S : Finset (ℤ√D), S.card = N ∧
      ∀ A ∈ S, sizeO D A ≤ evalBound D N := by

  have hDpos : 0 < absD D := by
    have h3 := three_le_absD hD
    linarith
  set r : ℝ := (absD D) ^ ((1 : ℝ) / 4) with hr
  have hrpos : 0 < r := Real.rpow_pos_of_pos hDpos _
  have hrr : r * r = Real.sqrt (absD D) := by
    have key : absD D ^ ((1 : ℝ) / 4) * absD D ^ ((1 : ℝ) / 4) = absD D ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hDpos]
      norm_num
    rw [hr, key, ← Real.sqrt_eq_rpow]
  set M : ℕ := ⌊Real.sqrt (N : ℝ) * r⌋₊ with hM
  set K : ℕ := ⌊Real.sqrt (N : ℝ) / r⌋₊ with hK
  set f : ℕ × ℕ → ℤ√D := fun p => (⟨((p.1 : ℤ)), ((p.2 : ℤ))⟩ : ℤ√D) with hf
  have hfinj : Function.Injective f := by
    intro p q hpq
    have h1 : ((p.1 : ℤ)) = ((q.1 : ℤ)) := by
      have := congrArg Zsqrtd.re hpq
      simpa [hf] using this
    have h2 : ((p.2 : ℤ)) = ((q.2 : ℤ)) := by
      have := congrArg Zsqrtd.im hpq
      simpa [hf] using this
    have h1' : p.1 = q.1 := by exact_mod_cast h1
    have h2' : p.2 = q.2 := by exact_mod_cast h2
    exact Prod.ext h1' h2'
  set T : Finset (ℤ√D) := ((Finset.range (M + 1)) ×ˢ (Finset.range (K + 1))).image f with hT
  have hTcard : T.card = (M + 1) * (K + 1) := by
    rw [hT, Finset.card_image_of_injective _ hfinj, Finset.card_product, Finset.card_range,
      Finset.card_range]
  have hMle : Real.sqrt (N : ℝ) * r ≤ (M : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one (Real.sqrt (N : ℝ) * r)
    have h2 : Real.sqrt (N : ℝ) * r < (M : ℝ) + 1 := by rw [hM]; exact h
    linarith
  have hKle : Real.sqrt (N : ℝ) / r ≤ (K : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one (Real.sqrt (N : ℝ) / r)
    have h2 : Real.sqrt (N : ℝ) / r < (K : ℝ) + 1 := by rw [hK]; exact h
    linarith
  have hNle : N ≤ (M + 1) * (K + 1) := by
    have hprod : (N : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) := by
      have hsq : (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]
      have hsplit : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)
          = (Real.sqrt (N : ℝ) * r) * (Real.sqrt (N : ℝ) / r) := by
        field_simp
      rw [hsq, hsplit]
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · rw [show ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 by push_cast; ring]; exact hMle
      · rw [show ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 by push_cast; ring]; exact hKle
    exact_mod_cast hprod
  obtain ⟨S, hST, hScard⟩ :=
    Finset.exists_subset_card_eq (s := T) (n := N) (by rw [hTcard]; exact hNle)
  refine ⟨S, hScard, ?_⟩
  intro A hA
  have hAT : A ∈ T := hST hA
  rw [hT, Finset.mem_image] at hAT
  obtain ⟨p, hp, rfl⟩ := hAT
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
  have hp1 : p.1 ≤ M := Nat.lt_succ_iff.mp hp.1
  have hp2 : p.2 ≤ K := Nat.lt_succ_iff.mp hp.2
  have hsize : sizeO D (f p) ≤ (M : ℝ) + (K : ℝ) * Real.sqrt (absD D) := by
    have hre : (f p).re = (p.1 : ℤ) := rfl
    have him : (f p).im = (p.2 : ℤ) := rfl
    rw [sizeO, hre, him]
    have h1 : |((((p.1 : ℤ)) : ℝ))| = (p.1 : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
      push_cast
      ring
    have h2 : |((((p.2 : ℤ)) : ℝ))| = (p.2 : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
      push_cast
      ring
    rw [h1, h2]
    have hp1' : (p.1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hp1
    have hp2' : (p.2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hp2
    have hs : (0 : ℝ) ≤ Real.sqrt (absD D) := Real.sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hp2' hs]
  have hMcast : ((M : ℝ)) = ((⌊Real.sqrt (N : ℝ) * r⌋₊ : ℕ) : ℝ) := by rw [hM]
  have hKcast : ((K : ℝ)) = ((⌊Real.sqrt (N : ℝ) / r⌋₊ : ℕ) : ℝ) := by rw [hK]
  have hMle' : (M : ℝ) ≤ Real.sqrt (N : ℝ) * r := by
    rw [hMcast]
    exact Nat.floor_le (by positivity)
  have hKle' : (K : ℝ) ≤ Real.sqrt (N : ℝ) / r := by
    rw [hKcast]
    exact Nat.floor_le (by positivity)
  have hfinal : (Real.sqrt (N : ℝ) * r) + (Real.sqrt (N : ℝ) / r) * Real.sqrt (absD D)
      = 2 * Real.sqrt (N : ℝ) * r := by
    rw [← hrr]
    field_simp
    ring
  calc sizeO D (f p) ≤ (M : ℝ) + (K : ℝ) * Real.sqrt (absD D) := hsize
    _ ≤ Real.sqrt (N : ℝ) * r + (Real.sqrt (N : ℝ) / r) * Real.sqrt (absD D) := by
        linarith [mul_le_mul_of_nonneg_right hKle' (Real.sqrt_nonneg (absD D))]
    _ = 2 * Real.sqrt (N : ℝ) * r := hfinal
    _ = evalBound D N := by simp [evalBound, hr]

section ArchimedeanInfrastructure

noncomputable def vLp (j : ↥Ω) : EuclideanSpace ℂ (Fin L × Fin N × Fin 2) :=
  WithLp.toLp 2 (vVecC D N L Ω Z j)

lemma inner_vLp (j j' : ↥Ω) :
    inner ℂ (vLp D N L Ω Z j') (vLp D N L Ω Z j)
      = ∑ k, vVecC D N L Ω Z j k * starRingEnd ℂ (vVecC D N L Ω Z j' k) := by
  rw [PiLp.inner_apply]
  simp [RCLike.inner_apply, vLp]

theorem gramC_eq_transpose_gram :
    gramC D N L Ω Z = (Matrix.gram ℂ (vLp D N L Ω Z)).transpose := by
  ext j j'
  simp [gramC, Matrix.gram_apply, inner_vLp]

theorem re_det_gramC_nonneg : 0 ≤ (gramC D N L Ω Z).det.re := by
  rw [gramC_eq_transpose_gram, Matrix.det_transpose]
  exact Matrix.re_det_gram_nonneg (𝕜 := ℂ) (vLp D N L Ω Z)

theorem re_det_gramC_le_prod :
    (gramC D N L Ω Z).det.re ≤ ∏ j, ‖vLp D N L Ω Z j‖ ^ 2 := by
  rw [gramC_eq_transpose_gram, Matrix.det_transpose]
  exact Matrix.re_det_gram_le_prod_norm_sq (𝕜 := ℂ) (vLp D N L Ω Z)

theorem norm_sq_vLp (j : ↥Ω) :
    ‖vLp D N L Ω Z j‖ ^ 2 = ∑ k, ‖vVecC D N L Ω Z j k‖ ^ 2 := by
  rw [vLp, PiLp.norm_sq_eq_of_L2]

theorem bigM_re_eq (hD : Admissible D) :
    (bigM D N L Ω Z : ℝ) = (gramC D N L Ω Z).det.re := by
  have h := congrArg Complex.re (bigM_eq_det_gramC hD N L Ω Z)
  simpa using h

theorem abs_bigM_eq_det_re (hD : Admissible D) :
    |(bigM D N L Ω Z : ℝ)| = (gramC D N L Ω Z).det.re := by
  rw [bigM_re_eq D N L Ω Z hD, abs_of_nonneg (re_det_gramC_nonneg D N L Ω Z)]

namespace RowBound

noncomputable def embCHom (D : ℤ) : ℤ√D →+* ℂ :=
  if hD : 0 ≤ D then
    Zsqrtd.lift ⟨(((Real.sqrt (absD D) : ℝ)) : ℂ), by
      have h0 : 0 ≤ absD D := abs_nonneg _
      have h : Real.sqrt (absD D) * Real.sqrt (absD D) = (D : ℝ) := by
        rw [Real.mul_self_sqrt h0, absD, abs_of_nonneg]
        exact_mod_cast hD
      have h' := congrArg ((↑) : ℝ → ℂ) h
      simpa using h'⟩
  else
    Zsqrtd.lift ⟨(Real.sqrt (absD D) : ℂ) * Complex.I, by
      have hlt : (D : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hD
      have habs : ((D : ℝ)) = -(absD D) := by
        rw [absD, abs_of_neg hlt]; ring
      have h0 : 0 ≤ absD D := abs_nonneg _
      have hsq : (Real.sqrt (absD D) : ℂ) * (Real.sqrt (absD D) : ℂ) = ((absD D : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0]
      have hI : Complex.I * Complex.I = (-1 : ℂ) := Complex.I_mul_I
      calc (Real.sqrt (absD D) : ℂ) * Complex.I * ((Real.sqrt (absD D) : ℂ) * Complex.I)
          = ((Real.sqrt (absD D) : ℂ) * (Real.sqrt (absD D) : ℂ)) * (Complex.I * Complex.I) := by
            ring
        _ = -(((absD D : ℝ)) : ℂ) := by rw [hsq, hI]; ring
        _ = (((D : ℝ)) : ℂ) := by rw [habs]; push_cast; ring
        _ = ((D : ℤ) : ℂ) := by push_cast; ring⟩

theorem embCHom_apply (D : ℤ) (A : ℤ√D) :
    embCHom D A = (A.re : ℂ) + (A.im : ℂ) *
      (if 0 ≤ D then ((Real.sqrt (absD D) : ℝ) : ℂ)
       else (Real.sqrt (absD D) : ℂ) * Complex.I) := by
  by_cases h : 0 ≤ D
  · simp only [embCHom, dif_pos h, if_pos h, Zsqrtd.lift_apply_apply]
    try push_cast
    try ring
  · simp only [embCHom, dif_neg h, if_neg h, Zsqrtd.lift_apply_apply]
    try ring

theorem embC_eq (D : ℤ) (A : ℤ√D) : embC D A = embCHom D A := by
  rw [embCHom_apply]
  by_cases h : 0 ≤ D
  · rw [embC, if_pos h, if_pos h]; try push_cast; try ring
  · rw [embC, if_neg h, if_neg h]; try ring

theorem embC_mul (D : ℤ) (A B : ℤ√D) :
    embC D (A * B) = embC D A * embC D B := by
  rw [embC_eq, embC_eq, embC_eq, map_mul]

theorem embC_pow (D : ℤ) (A : ℤ√D) (n : ℕ) : embC D (A ^ n) = embC D A ^ n := by
  rw [embC_eq, embC_eq, map_pow]

theorem embC_natCast (D : ℤ) (n : ℕ) : embC D (n : ℤ√D) = (n : ℂ) := by
  rw [embC_eq, map_natCast]

theorem norm_embC_coeffO_le {D : ℤ} {x : ℝ} (hx : 1 ≤ x) {A B : ℤ√D}
    (hA : ‖embC D A‖ ≤ x) (hB : ‖embC D B‖ ≤ x) (c u v : ℕ) :
    ‖embC D ((c : ℤ√D) * A ^ u * B ^ v)‖ ≤ (c : ℝ) * x ^ (u + v) := by
  rw [embC_mul, embC_mul, embC_pow, embC_pow, embC_natCast]
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
  have h1 : ‖embC D A‖ ^ u ≤ x ^ u := pow_le_pow_left₀ (norm_nonneg _) hA u
  have h2 : ‖embC D B‖ ^ v ≤ x ^ v := pow_le_pow_left₀ (norm_nonneg _) hB v
  have hc : (0:ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  calc (c : ℝ) * ‖embC D A‖ ^ u * ‖embC D B‖ ^ v
      ≤ (c : ℝ) * x ^ u * x ^ v := by gcongr
    _ = (c : ℝ) * x ^ (u + v) := by rw [pow_add]; ring

end RowBound

lemma one_le_evalBound {D : ℤ} (hD : Admissible D) {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ evalBound D N := by
  have hs : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hN
  have hd : 1 ≤ (absD D) ^ ((1 : ℝ) / 4) := by
    apply Real.one_le_rpow
    · linarith [three_le_absD hD]
    · norm_num
  have hp : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have hprod : 1 ≤ Real.sqrt (N : ℝ) * (absD D) ^ ((1 : ℝ) / 4) := by
    have h := mul_le_mul hs hd (by positivity) hp
    simpa using h
  rw [evalBound]
  nlinarith

theorem norm_vVecC_le {D : ℤ} (hD : Admissible D)
    {N L : ℕ} (hN : 1 ≤ N) (Ω : Finset (ℕ × ℕ)) (Z : Fin N → ℤ√D)
    (hZb : SmallEvaluations D Z) (hΩ : ∀ q ∈ Ω, q.1 + q.2 < N)
    (j : ↥Ω) (k : Fin L × Fin N × Fin 2) :
    ‖vVecC D N L Ω Z j k‖ ≤
      (N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hB : (1 : ℝ) ≤ evalBound D N := one_le_evalBound hD hN
  have hr : j.1.1 < N := by
    have h := hΩ j.1 j.2
    omega
  have hdescNat : j.1.1.descFactorial k.1.val ≤ N ^ k.1.val := by
    calc j.1.1.descFactorial k.1.val ≤ j.1.1 ^ k.1.val := Nat.descFactorial_le_pow _ _
      _ ≤ N ^ k.1.val := Nat.pow_le_pow_left (Nat.le_of_lt hr) _
  have hdesc : (j.1.1.descFactorial k.1.val : ℝ) ≤ (N : ℝ) ^ k.1.val := by
    exact_mod_cast hdescNat
  have hNL : (N : ℝ) ^ k.1.val ≤ (N : ℝ) ^ L := by
    exact pow_le_pow_right₀ hN1 (Nat.le_of_lt k.1.isLt)
  have hexp : j.1.1 - k.1.val + j.1.2 ≤ j.1.1 + j.1.2 := by omega
  have hpow : (evalBound D N) ^ (j.1.1 - k.1.val + j.1.2) ≤
      (evalBound D N) ^ (j.1.1 + j.1.2) := by
    exact pow_le_pow_right₀ hB hexp
  rw [vVecC]
  split_ifs with hε
  · apply le_trans (b := (j.1.1.descFactorial k.1.val : ℝ) *
        (evalBound D N) ^ (j.1.1 - k.1.val + j.1.2)) ?_ ?_
    · exact RowBound.norm_embC_coeffO_le hB (hZb k.2.1).1 (hZb k.2.1).2
        (j.1.1.descFactorial k.1.val) (j.1.1 - k.1.val) j.1.2
    · exact (mul_le_mul hdesc hpow (by positivity) (by positivity)).trans
        (mul_le_mul_of_nonneg_right hNL (by positivity))
  · simp only [coeffO, star_mul, star_pow, star_natCast, star_star]
    apply le_trans (b := (j.1.1.descFactorial k.1.val : ℝ) *
        (evalBound D N) ^ (j.1.1 - k.1.val + j.1.2)) ?_ ?_
    · simpa only [RowBound.embC_mul, RowBound.embC_pow, RowBound.embC_natCast,
        norm_mul, norm_pow, Complex.norm_natCast, mul_comm, mul_left_comm, mul_assoc] using
        (RowBound.norm_embC_coeffO_le hB (hZb k.2.1).2 (hZb k.2.1).1
          (j.1.1.descFactorial k.1.val) (j.1.1 - k.1.val) j.1.2)
    · exact (mul_le_mul hdesc hpow (by positivity) (by positivity)).trans
        (mul_le_mul_of_nonneg_right hNL (by positivity))

theorem norm_sq_vLp_le {D : ℤ} (hD : Admissible D)
    {N L : ℕ} (hN : 1 ≤ N) (Ω : Finset (ℕ × ℕ)) (Z : Fin N → ℤ√D)
    (hZb : SmallEvaluations D Z) (hΩ : ∀ q ∈ Ω, q.1 + q.2 < N)
    (j : ↥Ω) :
    ‖vLp D N L Ω Z j‖ ^ 2 ≤
      (2 * (N : ℝ) * (L : ℝ)) *
        ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2 := by
  rw [norm_sq_vLp]
  calc ∑ k : Fin L × Fin N × Fin 2, ‖vVecC D N L Ω Z j k‖ ^ 2
      ≤ ∑ _k : Fin L × Fin N × Fin 2,
          ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2 := by
        apply Finset.sum_le_sum
        intro k hk
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_vVecC_le hD hN Ω Z hZb hΩ j k) 2
    _ = (2 * (N : ℝ) * (L : ℝ)) *
          ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
        ring

end ArchimedeanInfrastructure

theorem archimedean {D : ℤ} (hD : Admissible D)
    {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) (Ω : Finset (ℕ × ℕ)) (Z : Fin N → ℤ√D)
    (hZb : SmallEvaluations D Z) (hΩ : ∀ q ∈ Ω, q.1 + q.2 < N) :
    Real.log |(bigM D N L Ω Z : ℝ)| ≤
      (Ω.card : ℝ) * Real.log (2 * (N : ℝ) * (L : ℝ)) +
        2 * (L : ℝ) * (Ω.card : ℝ) * Real.log (N : ℝ) +
        ∑ q : ↥Ω, (((q.1.1 + q.1.2 : ℕ) : ℝ)) *
          (Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D)) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hDpos : (0 : ℝ) < absD D := lt_of_lt_of_le (by norm_num) (three_le_absD hD)
  have hBpos : (0 : ℝ) < evalBound D N := lt_of_lt_of_le zero_lt_one (one_le_evalBound hD hN)
  have hprod : |(bigM D N L Ω Z : ℝ)| ≤ ∏ j : ↥Ω,
      (2 * (N : ℝ) * (L : ℝ)) *
        ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2 := by
    rw [abs_bigM_eq_det_re D N L Ω Z hD]
    calc (gramC D N L Ω Z).det.re ≤ ∏ j, ‖vLp D N L Ω Z j‖ ^ 2 :=
        re_det_gramC_le_prod D N L Ω Z
      _ ≤ ∏ j : ↥Ω, (2 * (N : ℝ) * (L : ℝ)) *
          ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2 := by
        refine Finset.prod_le_prod (fun _ _ => pow_nonneg (norm_nonneg _) 2) ?_
        intro j hj
        exact norm_sq_vLp_le hD hN Ω Z hZb hΩ j
  have hlogB : 2 * Real.log (evalBound D N) =
      Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D) := by
    have hsNpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hNpos
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have h : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h, Real.log_pow]; norm_num
    rw [evalBound, Real.log_mul (mul_ne_zero (by norm_num) hsNpos.ne')
      (ne_of_gt (Real.rpow_pos_of_pos hDpos _)),
      Real.log_mul (by norm_num) hsNpos.ne', Real.log_sqrt hNpos.le,
      Real.log_rpow hDpos, Real.log_mul (by norm_num) hNpos.ne', hlog4]
    ring
  have hlogc (j : ↥Ω) : Real.log ((2 * (N : ℝ) * (L : ℝ)) *
        ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2) =
      Real.log (2 * (N : ℝ) * (L : ℝ)) +
        2 * (L : ℝ) * Real.log (N : ℝ) +
        (((j.1.1 + j.1.2 : ℕ) : ℝ)) *
          (Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D)) := by
    have hfirst : 0 < 2 * (N : ℝ) * (L : ℝ) := by positivity
    have hsecond : 0 < ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2 := by
      positivity
    rw [Real.log_mul hfirst.ne' hsecond.ne', Real.log_pow]
    have hin : Real.log ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) =
        (L : ℝ) * Real.log (N : ℝ) + (j.1.1 + j.1.2 : ℕ) * Real.log (evalBound D N) := by
      rw [Real.log_mul (pow_ne_zero _ hNpos.ne') (pow_ne_zero _ hBpos.ne'),
        Real.log_pow, Real.log_pow]
    rw [hin]
    push_cast
    rw [← hlogB]
    ring
  have hlogtwo : 0 ≤ Real.log (2 * (N : ℝ) * (L : ℝ)) := by
    have hNL : (1 : ℝ) ≤ (N : ℝ) * (L : ℝ) := by
      have h := mul_le_mul hN1 hL1 (by norm_num : (0 : ℝ) ≤ 1) hNpos.le
      simpa using h
    have htwo : (1 : ℝ) ≤ 2 * ((N : ℝ) * (L : ℝ)) := by nlinarith
    simpa [mul_assoc] using (Real.log_nonneg htwo)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hlogD : 0 ≤ Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D) := by
    have h4N : 0 ≤ Real.log (4 * (N : ℝ)) := by
      apply Real.log_nonneg
      nlinarith
    have habs : 0 ≤ Real.log (absD D) := by
      apply Real.log_nonneg
      linarith [three_le_absD hD]
    nlinarith
  have hRHS : 0 ≤ (Ω.card : ℝ) * Real.log (2 * (N : ℝ) * (L : ℝ)) +
        2 * (L : ℝ) * (Ω.card : ℝ) * Real.log (N : ℝ) +
        ∑ q : ↥Ω, (((q.1.1 + q.1.2 : ℕ) : ℝ)) *
          (Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D)) := by
    apply add_nonneg
    · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogtwo) (by positivity)
    · exact Finset.sum_nonneg fun q hq => by positivity
  by_cases hM : bigM D N L Ω Z = 0
  · rw [hM]
    simpa using hRHS
  · have hMpos : 0 < |(bigM D N L Ω Z : ℝ)| := abs_pos.mpr (by exact_mod_cast hM)
    calc Real.log |(bigM D N L Ω Z : ℝ)|
        ≤ Real.log (∏ j : ↥Ω, (2 * (N : ℝ) * (L : ℝ)) *
          ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2) :=
          Real.log_le_log hMpos hprod
      _ = ∑ j : ↥Ω, Real.log ((2 * (N : ℝ) * (L : ℝ)) *
          ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2) := by
        apply Real.log_prod
        intro j hj
        have hfirst : 0 < 2 * (N : ℝ) * (L : ℝ) := by positivity
        have hsecond : 0 < ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2 := by
          positivity
        exact (mul_pos hfirst hsecond).ne'
      _ = ∑ q : ↥Ω, (Real.log (2 * (N : ℝ) * (L : ℝ)) +
          2 * (L : ℝ) * Real.log (N : ℝ) +
          (((q.1.1 + q.1.2 : ℕ) : ℝ)) *
            (Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D))) := by
        exact Finset.sum_congr rfl fun q hq => hlogc q
      _ = (Ω.card : ℝ) * Real.log (2 * (N : ℝ) * (L : ℝ)) +
          2 * (L : ℝ) * (Ω.card : ℝ) * Real.log (N : ℝ) +
          ∑ q : ↥Ω, (((q.1.1 + q.1.2 : ℕ) : ℝ)) *
            (Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          Finset.univ_eq_attach, Finset.card_attach]
        ring

open Polynomial

namespace Frob

variable {D : ℤ} {p : ℕ}

lemma kroneckerPrime_eq_legendreSym (hp : p.Prime) (hp2 : p ≠ 2) :
    kroneckerPrime D p = @legendreSym p ⟨hp⟩ D := by
  rw [kroneckerPrime, if_neg hp2]
  exact (@jacobiSym.legendreSym.to_jacobiSym p ⟨hp⟩ D).symm

abbrev QuadAlg (p : ℕ) (D : ℤ) : Type :=
  (ZMod p)[X] ⧸ Ideal.span ({X ^ 2 - C (D : ZMod p)} : Set ((ZMod p)[X]))

noncomputable def QuadAlg.sqrt (p : ℕ) (D : ℤ) : QuadAlg p D :=
  Ideal.Quotient.mk _ (X : (ZMod p)[X])

noncomputable def QuadAlg.mk (p : ℕ) (D : ℤ) (x y : ℤ) : QuadAlg p D :=
  Ideal.Quotient.mk _ (C (x : ZMod p) + C (y : ZMod p) * X)

theorem intCast_eq_mk_C (p : ℕ) (D : ℤ) (x : ℤ) :
    ((x : ℤ) : QuadAlg p D) =
      Ideal.Quotient.mk (Ideal.span ({X ^ 2 - C (D : ZMod p)} : Set ((ZMod p)[X])))
        (C (x : ZMod p)) := by
  simpa only [← Polynomial.C_eq_intCast] using
    (map_intCast (Ideal.Quotient.mk
      (Ideal.span ({X ^ 2 - C (D : ZMod p)} : Set ((ZMod p)[X])))) x).symm

theorem sq_sqrt (p : ℕ) (D : ℤ) :
    QuadAlg.sqrt p D * QuadAlg.sqrt p D = ((D : ℤ) : QuadAlg p D) := by
  have hX : QuadAlg.sqrt p D * QuadAlg.sqrt p D =
      Ideal.Quotient.mk _ ((X : (ZMod p)[X]) ^ 2) := by
    rw [QuadAlg.sqrt, ← map_mul, ← pow_two]
  rw [hX]
  have hcast := intCast_eq_mk_C p D D
  refine (show Ideal.Quotient.mk _ ((X : (ZMod p)[X]) ^ 2)
      = Ideal.Quotient.mk _ (C (D : ZMod p)) from ?_).trans hcast
  rw [Ideal.Quotient.eq]
  exact Ideal.subset_span (by simp)

theorem pow_odd_add_self {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    a ^ (2 * k + 1) + a = a * ((a ^ 2) ^ k + 1) := by
  rw [pow_succ', pow_mul]
  ring

theorem dvd_X_pow_add_X (hp : p.Prime) (hp2 : p ≠ 2)
    (hD : (D : ZMod p) ^ (p / 2) = -1) :
    (X ^ 2 - C (D : ZMod p)) ∣ (X ^ p + X : (ZMod p)[X]) := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
  have hXp : (X : (ZMod p)[X]) ^ p = X ^ (2 * k + 1) := by rw [hk]
  have hk1 : k = (p - 1) / 2 := by omega
  have hCk : C ((D : ZMod p) ^ k) = (-1 : (ZMod p)[X]) := by
    rw [hk1]
    have hpk : p / 2 = (p - 1) / 2 := by omega
    rw [← hpk, hD]
    simp
  have hsub' : (X ^ 2 - C (D : ZMod p)) ∣ (X ^ 2) ^ k - (C (D : ZMod p)) ^ k :=
    sub_dvd_pow_sub_pow (X ^ 2) (C (D : ZMod p)) k
  have hsub : (X ^ 2 - C (D : ZMod p)) ∣ (X ^ 2) ^ k - C ((D : ZMod p) ^ k) := by
    simpa only [map_pow] using hsub'
  have h1 : (X : (ZMod p)[X]) ^ p + X = X ^ (2 * k + 1) + X := by rw [hXp]
  have h2 : (X : (ZMod p)[X]) ^ (2 * k + 1) + X = X * ((X ^ 2) ^ k + 1) :=
    pow_odd_add_self _ k
  have h3 : X * ((X ^ 2) ^ k + 1) = X * ((X ^ 2) ^ k - C ((D : ZMod p) ^ k)) := by
    rw [hCk]; ring
  rw [h1.trans (h2.trans h3)]
  exact dvd_mul_of_dvd_right hsub X

theorem quad_frobenius (hp : p.Prime) (hp2 : p ≠ 2)
    (hD : (D : ZMod p) ^ (p / 2) = -1) (x y : ℤ) :
    (QuadAlg.mk p D x y) ^ p = QuadAlg.mk p D x (-y) := by
  have : Fact p.Prime := ⟨hp⟩
  have hdiv : (X ^ 2 - C (D : ZMod p)) ∣ (X ^ p + X : (ZMod p)[X]) :=
    dvd_X_pow_add_X hp hp2 hD
  have hFD : (C (x : ZMod p) + C (y : ZMod p) * X : (ZMod p)[X]) ^ p =
      C (x : ZMod p) + C (y : ZMod p) * X ^ p := by
    rw [add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card]
  have hsub : (X ^ 2 - C (D : ZMod p)) ∣
      ((C (x : ZMod p) + C (y : ZMod p) * X) ^ p -
        (C (x : ZMod p) - C (y : ZMod p) * X)) := by
    rw [hFD]
    have : (C (x : ZMod p) + C (y : ZMod p) * X ^ p) -
        (C (x : ZMod p) - C (y : ZMod p) * X) = C (y : ZMod p) * (X ^ p + X) := by ring
    rw [this]
    exact dvd_mul_of_dvd_right hdiv _
  have hmk : (QuadAlg.mk p D x y) ^ p = Ideal.Quotient.mk
      (Ideal.span ({X ^ 2 - C (D : ZMod p)} : Set ((ZMod p)[X])))
      ((C (x : ZMod p) + C (y : ZMod p) * X) ^ p) := by
    rw [QuadAlg.mk, ← map_pow]
  have hR : QuadAlg.mk p D x (-y) = Ideal.Quotient.mk
      (Ideal.span ({X ^ 2 - C (D : ZMod p)} : Set ((ZMod p)[X])))
      (C (x : ZMod p) - C (y : ZMod p) * X) := by
    rw [QuadAlg.mk, Int.cast_neg, map_neg, neg_mul]
    congr 1
  rw [hmk, hR]
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hsub)

theorem eq_zero_of_dvd_of_natDegree_le_one (hp : p.Prime) {f : (ZMod p)[X]}
    (hdiv : (X ^ 2 - C (D : ZMod p)) ∣ f) (hdeg : f.natDegree ≤ 1) : f = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hne
  have h2 : (X ^ 2 - C (D : ZMod p)).natDegree ≤ f.natDegree :=
    Polynomial.natDegree_le_of_dvd hdiv hne
  rw [Polynomial.natDegree_X_pow_sub_C] at h2
  omega

theorem mk_eq_zero_iff (hp : p.Prime) {a b : ℤ} :
    QuadAlg.mk p D a b = (0 : QuadAlg p D) ↔
      ((a : ZMod p) = 0 ∧ (b : ZMod p) = 0) := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro h
    have hmem : (C (a : ZMod p) + C (b : ZMod p) * X : (ZMod p)[X]) ∈
        Ideal.span ({X ^ 2 - C (D : ZMod p)} : Set ((ZMod p)[X])) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact h
    rw [Ideal.mem_span_singleton] at hmem
    have hdeg : (C (a : ZMod p) + C (b : ZMod p) * X : (ZMod p)[X]).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · simp
      · calc (C (b : ZMod p) * X : (ZMod p)[X]).natDegree
            ≤ (C (b : ZMod p)).natDegree + (X : (ZMod p)[X]).natDegree :=
              Polynomial.natDegree_mul_le
          _ = 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
    have hf : (C (a : ZMod p) + C (b : ZMod p) * X : (ZMod p)[X]) = 0 :=
      eq_zero_of_dvd_of_natDegree_le_one hp hmem hdeg
    constructor
    · have h0 := congrArg (fun f : (ZMod p)[X] => f.coeff 0) hf
      simpa using h0
    · have h1 := congrArg (fun f : (ZMod p)[X] => f.coeff 1) hf
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, if_pos rfl, mul_one,
        Polynomial.coeff_C, if_neg (by norm_num : (1 : ℕ) ≠ 0), zero_add] at h1
      simpa using h1
  · rintro ⟨ha, hb⟩
    rw [QuadAlg.mk, ha, hb]
    simp

noncomputable def redHom (p : ℕ) (D : ℤ) : ℤ√D →+* QuadAlg p D :=
  Zsqrtd.lift ⟨QuadAlg.sqrt p D, sq_sqrt p D⟩

theorem redHom_apply (p : ℕ) (D : ℤ) (x y : ℤ) :
    redHom p D ⟨x, y⟩ = (x : QuadAlg p D) + (y : QuadAlg p D) * QuadAlg.sqrt p D := rfl

theorem redHom_mk (p : ℕ) (D : ℤ) (x y : ℤ) :
    redHom p D ⟨x, y⟩ = QuadAlg.mk p D x y := by
  rw [redHom_apply, QuadAlg.mk, map_add, map_mul, QuadAlg.sqrt,
    ← intCast_eq_mk_C p D x, ← intCast_eq_mk_C p D y]

theorem zmod_pow_div_two_eq_neg_one (hp : p.Prime) (hp2 : p ≠ 2)
    (hDp : kroneckerPrime D p = -1) : (D : ZMod p) ^ (p / 2) = -1 := by
  have hleg : @legendreSym p ⟨hp⟩ D = -1 := by
    rw [← kroneckerPrime_eq_legendreSym hp hp2]; exact hDp
  rw [← @legendreSym.eq_pow p ⟨hp⟩ D, hleg]
  norm_num

theorem dvd_coords_of_redHom_eq_zero (hp : p.Prime) {z : ℤ√D}
    (hz : redHom p D z = 0) : (p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im := by
  obtain ⟨x, y⟩ := z
  rw [redHom_mk] at hz
  obtain ⟨hx, hy⟩ := (mk_eq_zero_iff hp).mp hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy⟩

theorem frobenius_inert_proof (_hD : Admissible D) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hDp : kroneckerPrime D p = -1) (A : ℤ√D) :
    (p : ℤ√D) ∣ A ^ p - star A := by
  have hE := zmod_pow_div_two_eq_neg_one (D := D) hp hp2 hDp
  obtain ⟨a, b⟩ := A
  have hquad : QuadAlg.mk p D a b ^ p = QuadAlg.mk p D a (-b) := quad_frobenius hp hp2 hE a b
  have hred : redHom p D ((⟨a, b⟩ : ℤ√D) ^ p - star ⟨a, b⟩) = 0 := by
    rw [map_sub, map_pow, redHom_mk, hquad, Zsqrtd.star_mk, redHom_mk, sub_self]
  have hcoords := dvd_coords_of_redHom_eq_zero (D := D) hp hred
  rw [show ((p : ℤ√D)) = ((p : ℤ) : ℤ√D) from by push_cast; rfl, Zsqrtd.intCast_dvd]
  exact hcoords

end Frob

theorem frobenius_inert (hD : Admissible D)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hDp : kroneckerPrime D p = -1)
    (A : ℤ√D) : (p : ℤ√D) ∣ A ^ p - star A :=
  Frob.frobenius_inert_proof hD hp hp2 hDp A

namespace PadicM7

theorem pow_sum_eq_prod_pow {ι : Type*} (s : Finset ι) (b : ℤ) (f : ι → ℕ) :
    b ^ (∑ i ∈ s, f i) = ∏ i ∈ s, b ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, pow_add, ih]

theorem det_dvd_of_pow_dvd_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (p : ℕ) (a : ι → ℕ)
    (h : ∀ i j, (p : ℤ) ^ (a i + a j) ∣ M i j) :
    (p : ℤ) ^ (2 * ∑ i, a i) ∣ M.det := by
  classical
  rw [Matrix.det_apply']
  refine Finset.dvd_sum fun σ _ => ?_
  have hprod : (p : ℤ) ^ (∑ i, (a (σ i) + a i)) ∣ ∏ i, M (σ i) i := by
    rw [pow_sum_eq_prod_pow]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => h (σ i) i
  have hsum : (∑ i, (a (σ i) + a i)) = 2 * ∑ i, a i := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ a]; ring
  rw [hsum] at hprod
  exact dvd_mul_of_dvd_right hprod _

theorem monomial_eq_sum_modified {R : Type*} [CommRing R] (x c : R) (p a n s : ℕ) :
    x ^ (a + p * n) * c ^ s =
      ∑ m ∈ range (n + 1),
        (n.choose m : R) * (x ^ a * (x ^ p - c) ^ m * c ^ (s + n - m)) := by
  have hx : x ^ (a + p * n) = x ^ a * (x ^ p) ^ n := by rw [pow_add, pow_mul]
  rw [hx, ← sub_add_cancel (x ^ p) c, add_pow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := by simpa using hm
  rw [show s + n - m = n - m + s by omega, pow_add]
  ring

theorem Omega_expansion_mem {N : ℕ} {p₀ : ℝ} (hp₀ : 1 ≤ p₀) {p : ℕ} (hp : 1 ≤ p)
    (hp₀p : p₀ ≤ (p : ℝ)) {r s : ℕ} (hrs : (r, s) ∈ Omega N p₀) {m : ℕ}
    (hm : m ≤ r / p) : (r % p + p * m, s + r / p - m) ∈ Omega N p₀ := by
  obtain ⟨hrN, hsN, hmain⟩ := mem_Omega_iff.mp hrs
  have hp0 : (0:ℝ) < (p:ℝ) := by exact_mod_cast hp
  have hp₀0 : (0:ℝ) < p₀ := lt_of_lt_of_le (by norm_num) hp₀
  have hn : r / p ≤ r := Nat.div_le_self r p
  have hcast : ((r % p + p * m : ℕ) : ℝ) + p₀ * ((s + r / p - m : ℕ) : ℝ)
      = ((r : ℝ) + p₀ * (s : ℝ)) - (((r / p : ℕ) : ℝ) - (m : ℝ)) * ((p : ℝ) - p₀) := by
    have hdiv : ((r % p : ℕ) : ℝ) + (p : ℝ) * ((r / p : ℕ) : ℝ) = (r : ℝ) := by
      have h : r % p + p * (r / p) = r := Nat.mod_add_div r p
      exact_mod_cast h
    have hsm : ((s + r / p - m : ℕ) : ℝ) = (s : ℝ) + ((r / p : ℕ) : ℝ) - (m : ℝ) := by
      rw [Nat.cast_sub (by omega : m ≤ s + r / p), Nat.cast_add]
    rw [hsm]
    push_cast
    nlinarith [hdiv]
  have hnonneg : 0 ≤ (((r / p : ℕ) : ℝ) - (m : ℝ)) * ((p : ℝ) - p₀) := by
    have h1 : (m : ℝ) ≤ ((r / p : ℕ) : ℝ) := by exact_mod_cast hm
    have h2 : p₀ ≤ (p : ℝ) := hp₀p
    nlinarith
  have hle : ((r % p + p * m : ℕ) : ℝ) + p₀ * ((s + r / p - m : ℕ) : ℝ)
      < (N : ℝ) := by
    rw [hcast]; linarith
  have hab : ((r % p + p * m : ℕ) : ℝ) ≤
      ((r % p + p * m : ℕ) : ℝ) + p₀ * ((s + r / p - m : ℕ) : ℝ) := by
    have : 0 ≤ p₀ * ((s + r / p - m : ℕ) : ℝ) := by positivity
    linarith
  have hsb : ((s + r / p - m : ℕ) : ℝ) ≤
      ((r % p + p * m : ℕ) : ℝ) + p₀ * ((s + r / p - m : ℕ) : ℝ) := by
    have h1 : (0:ℝ) ≤ ((r % p + p * m : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : ((s + r / p - m : ℕ) : ℝ) ≤ p₀ * ((s + r / p - m : ℕ) : ℝ) := by
      have h3 : (0:ℝ) ≤ ((s + r / p - m : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith
  rw [mem_Omega_iff]
  refine ⟨by exact_mod_cast lt_of_le_of_lt hab hle, by exact_mod_cast lt_of_le_of_lt hsb hle, hle⟩

section Derivative

variable {R : Type*} [CommRing R]

theorem C_dvd_iterate_derivative_X_pow_sub_C (c : R) {p j : ℕ} (hj : 1 ≤ j) :
    (Polynomial.C (p : R)) ∣
      Polynomial.derivative^[j] ((Polynomial.X : R[X]) ^ p - Polynomial.C c) := by
  have hjc : 0 < j := Nat.lt_of_lt_of_le Nat.zero_lt_one hj
  rw [Polynomial.iterate_derivative_sub, Polynomial.iterate_derivative_X_pow_eq_C_mul,
    Polynomial.iterate_derivative_C hjc, sub_zero]
  have hdvd : p ∣ p.descFactorial j := by
    rw [Nat.descFactorial_eq_prod_range]
    simpa using (Finset.dvd_prod_of_mem (fun i => p - i) (s := Finset.range j) (a := 0)
      (Finset.mem_range.mpr (by omega)))
  obtain ⟨k, hk⟩ := hdvd
  rw [hk]
  refine ⟨Polynomial.C (k : R) * Polynomial.X ^ (p - j), ?_⟩
  rw [Nat.cast_mul, Polynomial.C_mul, mul_assoc]

theorem dvd_eval_iterate_derivative_pow (A c : R) (p : ℕ)
    (hp : (p : R) ∣ A ^ p - c) :
    ∀ n k : ℕ, (p : R) ^ n ∣
      Polynomial.eval A (Polynomial.derivative^[k]
        (((Polynomial.X : R[X]) ^ p - Polynomial.C c) ^ n)) := by
  intro n
  induction n with
  | zero => intro k; simp
  | succ n ih =>
    intro k
    set g : R[X] := (Polynomial.X : R[X]) ^ p - Polynomial.C c with hg
    have hgn : g ^ (n + 1) = g ^ n * g := pow_succ g n
    have hkey : ∀ x y : R, (p : R) ^ n ∣ x → (p : R) ∣ y → (p : R) ^ (n + 1) ∣ x * y := by
      intro x y hx hy
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      refine ⟨x' * y', ?_⟩
      rw [pow_succ]
      ring
    rw [hgn, Polynomial.iterate_derivative_mul, Polynomial.eval_finsetSum]
    refine Finset.dvd_sum fun j hj => ?_
    have hval : Polynomial.eval A
        ((k.choose j) • (Polynomial.derivative^[k - j] (g ^ n) * Polynomial.derivative^[j] g))
        = (k.choose j : R) * (Polynomial.eval A (Polynomial.derivative^[k - j] (g ^ n))
            * Polynomial.eval A (Polynomial.derivative^[j] g)) := by
      simp only [nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast]
    rw [hval]
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0
      rw [Nat.sub_zero, Function.iterate_zero_apply]
      have hgA : Polynomial.eval A g = A ^ p - c := by simp [hg]
      obtain ⟨u, hu⟩ := ih (k := k)
      have hy : (p : R) ∣ Polynomial.eval A g := by rw [hgA]; exact hp
      obtain ⟨y', hy'⟩ := hy
      rw [hu, hy']
      refine ⟨(k.choose 0 : R) * (u * y'), ?_⟩
      rw [pow_succ]
      ring
    · have hpdvd : (Polynomial.C (p : R)) ∣ Polynomial.derivative^[j] g := by
        rw [hg]; exact C_dvd_iterate_derivative_X_pow_sub_C c hjpos
      obtain ⟨Q, hQ⟩ := hpdvd
      have hy : (p : R) ∣ Polynomial.eval A (Polynomial.derivative^[j] g) := by
        rw [hQ, Polynomial.eval_mul, Polynomial.eval_C]
        exact dvd_mul_right _ _
      obtain ⟨u, hu⟩ := ih (k := k - j)
      obtain ⟨y', hy'⟩ := hkey (Polynomial.eval A (Polynomial.derivative^[k - j] (g ^ n)))
        (Polynomial.eval A (Polynomial.derivative^[j] g)) ⟨u, hu⟩ hy
      refine ⟨(k.choose j : R) * y', ?_⟩
      rw [hy']; ring

theorem dvd_eval_iterate_derivative_T (A c : R) (p : ℕ) (hp : (p : R) ∣ A ^ p - c)
    (a n s ℓ : ℕ) :
    (p : R) ^ n ∣ Polynomial.eval A (Polynomial.derivative^[ℓ]
      (((Polynomial.X : R[X]) ^ a * ((Polynomial.X : R[X]) ^ p - Polynomial.C c) ^ n)
        * Polynomial.C (c ^ s))) := by
  have hpoly : (Polynomial.X : R[X]) ^ a * ((Polynomial.X : R[X]) ^ p - Polynomial.C c) ^ n
        * Polynomial.C (c ^ s)
      = (Polynomial.C (c ^ s) * (Polynomial.X : R[X]) ^ a)
        * ((Polynomial.X : R[X]) ^ p - Polynomial.C c) ^ n := by ring
  rw [hpoly, Polynomial.iterate_derivative_mul, Polynomial.eval_finsetSum]
  refine Finset.dvd_sum fun j hj => ?_
  have hval : Polynomial.eval A
      ((ℓ.choose j) • (Polynomial.derivative^[ℓ - j] (Polynomial.C (c ^ s) * (Polynomial.X : R[X]) ^ a)
        * Polynomial.derivative^[j] (((Polynomial.X : R[X]) ^ p - Polynomial.C c) ^ n)))
      = (ℓ.choose j : R) * (Polynomial.eval A (Polynomial.derivative^[ℓ - j]
          (Polynomial.C (c ^ s) * (Polynomial.X : R[X]) ^ a))
        * Polynomial.eval A (Polynomial.derivative^[j]
          (((Polynomial.X : R[X]) ^ p - Polynomial.C c) ^ n))) := by
    simp only [nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast]
  rw [hval]
  obtain ⟨z, hz⟩ := dvd_eval_iterate_derivative_pow A c p hp n j
  refine ⟨(ℓ.choose j : R) * (Polynomial.eval A (Polynomial.derivative^[ℓ - j]
    (Polynomial.C (c ^ s) * (Polynomial.X : R[X]) ^ a)) * z), ?_⟩
  rw [hz]
  ring

theorem eval_iterate_derivative_X_pow_mul_C (A c : R) (r s ℓ : ℕ) :
    Polynomial.eval A (Polynomial.derivative^[ℓ]
        ((Polynomial.X : R[X]) ^ r * Polynomial.C (c ^ s)))
      = ((r.descFactorial ℓ : ℕ) : R) * A ^ (r - ℓ) * c ^ s := by
  rw [mul_comm ((Polynomial.X : R[X]) ^ r) (Polynomial.C (c ^ s)),
    Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_C_mul]
  simp [mul_assoc, mul_comm]

end Derivative

noncomputable def Tpoly (D : ℤ) (p r s : ℕ) (c : ℤ√D) : (ℤ√D)[X] :=
  (Polynomial.X : (ℤ√D)[X]) ^ (r % p)
    * ((Polynomial.X : (ℤ√D)[X]) ^ p - Polynomial.C c) ^ (r / p)
    * Polynomial.C (c ^ s)

noncomputable def Tcoeff (D : ℤ) (p r s ℓ : ℕ) (A : ℤ√D) : ℤ√D :=
  Polynomial.eval A (Polynomial.derivative^[ℓ] (Tpoly D p r s (star A)))

theorem coeffO_eq_eval (D : ℤ) (r s ℓ : ℕ) (A : ℤ√D) :
    coeffO D r s ℓ A = Polynomial.eval A (Polynomial.derivative^[ℓ]
      ((Polynomial.X : (ℤ√D)[X]) ^ r * Polynomial.C ((star A) ^ s))) :=
  (eval_iterate_derivative_X_pow_mul_C A (star A) r s ℓ).symm

theorem Tcoeff_add_mul (D : ℤ) {p a m s ℓ : ℕ} (ha : a < p) (A : ℤ√D) :
    Tcoeff D p (a + p * m) s ℓ A = Polynomial.eval A (Polynomial.derivative^[ℓ]
      (((Polynomial.X : (ℤ√D)[X]) ^ a
        * ((Polynomial.X : (ℤ√D)[X]) ^ p - Polynomial.C (star A)) ^ m)
        * Polynomial.C ((star A) ^ s))) := by
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le a) ha
  have h1 : (a + p * m) % p = a := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have h2 : (a + p * m) / p = m := by
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ha, Nat.zero_add]
  simp only [Tcoeff, Tpoly, h1, h2]

theorem dvd_Tcoeff (D : ℤ) (p : ℕ) {A : ℤ√D} (hp : (p : ℤ√D) ∣ A ^ p - star A)
    (r s ℓ : ℕ) :
    (p : ℤ√D) ^ (r / p) ∣ Tcoeff D p r s ℓ A :=
  dvd_eval_iterate_derivative_T A (star A) p hp (r % p) (r / p) s ℓ

theorem coeffO_eq_sum_Tcoeff (D : ℤ) (p a n s ℓ : ℕ) (ha : a < p) (A : ℤ√D) :
    coeffO D (a + p * n) s ℓ A
      = ∑ m ∈ range (n + 1),
          ((n.choose m : ℤ) : ℤ√D) * Tcoeff D p (a + p * m) (s + n - m) ℓ A := by
  have hT : ∀ m, Tcoeff D p (a + p * m) (s + n - m) ℓ A = Polynomial.eval A
      (Polynomial.derivative^[ℓ] (((Polynomial.X : (ℤ√D)[X]) ^ a
        * ((Polynomial.X : (ℤ√D)[X]) ^ p - Polynomial.C (star A)) ^ m)
        * Polynomial.C ((star A) ^ (s + n - m)))) := fun m =>
    Tcoeff_add_mul D ha A
  rw [coeffO_eq_eval]
  simp only [hT]
  have hexp := monomial_eq_sum_modified (x := (Polynomial.X : (ℤ√D)[X]))
    (c := (Polynomial.C (star A) : (ℤ√D)[X])) p a n s
  simp only [← Polynomial.C_pow] at hexp
  conv_lhs => rw [hexp]
  rw [Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Polynomial.iterate_derivative_natCast_mul, Polynomial.eval_mul, Polynomial.eval_natCast]
  norm_cast

theorem tracePair_add_left (D : ℤ) (A B C : ℤ√D) :
    tracePair D (A + B) C = tracePair D A C + tracePair D B C := by
  simp only [tracePair, Zsqrtd.re_add, Zsqrtd.im_add]; ring

theorem tracePair_add_right (D : ℤ) (A B C : ℤ√D) :
    tracePair D A (B + C) = tracePair D A B + tracePair D A C := by
  simp only [tracePair, Zsqrtd.re_add, Zsqrtd.im_add]; ring

theorem tracePair_int_mul_left (D : ℤ) (m : ℤ) (A B : ℤ√D) :
    tracePair D ((m : ℤ√D) * A) B = m * tracePair D A B := by
  simp only [tracePair, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
  ring

theorem tracePair_int_mul_right (D : ℤ) (m : ℤ) (A B : ℤ√D) :
    tracePair D A ((m : ℤ√D) * B) = m * tracePair D A B := by
  simp only [tracePair, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
  ring

theorem tracePair_sum_left (D : ℤ) {ι : Type*} (s : Finset ι) (f : ι → ℤ√D) (B : ℤ√D) :
    tracePair D (∑ i ∈ s, f i) B = ∑ i ∈ s, tracePair D (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tracePair]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tracePair_add_left D, ih]

theorem tracePair_sum_right (D : ℤ) {ι : Type*} (s : Finset ι) (f : ι → ℤ√D) (A : ℤ√D) :
    tracePair D A (∑ i ∈ s, f i) = ∑ i ∈ s, tracePair D A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tracePair]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tracePair_add_right D, ih]

theorem tracePair_sum_sum (D : ℤ) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ι → ℤ) (d : κ → ℤ) (X : ι → ℤ√D) (Y : κ → ℤ√D) :
    tracePair D (∑ i, ((c i : ℤ) : ℤ√D) * X i) (∑ j, ((d j : ℤ) : ℤ√D) * Y j)
      = ∑ i, ∑ j, c i * d j * tracePair D (X i) (Y j) := by
  classical
  rw [tracePair_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tracePair_sum_right]
  exact Finset.sum_congr rfl fun j _ => by
    rw [tracePair_int_mul_left, tracePair_int_mul_right]; ring

theorem tracePair_dvd (D : ℤ) {p : ℕ} {m n : ℕ} (A B : ℤ√D)
    (hA : (p : ℤ√D) ^ m ∣ A) (hB : (p : ℤ√D) ^ n ∣ B) :
    (p : ℤ) ^ (m + n) ∣ tracePair D A B := by
  have h1 : ((p : ℤ√D) ^ m) = (((p : ℤ) ^ m : ℤ) : ℤ√D) := by push_cast; ring
  have h2 : ((p : ℤ√D) ^ n) = (((p : ℤ) ^ n : ℤ) : ℤ√D) := by push_cast; ring
  rw [h1] at hA
  rw [h2] at hB
  obtain ⟨x, rfl⟩ := hA
  obtain ⟨y, rfl⟩ := hB
  rw [tracePair_int_mul_left D ((p : ℤ) ^ m) x, tracePair_int_mul_right D ((p : ℤ) ^ n)]
  refine ⟨tracePair D x y, ?_⟩
  rw [pow_add]; ring

noncomputable def gramOf {ι κ : Type*} [Fintype κ] (D : ℤ) (U V : ι → κ → ℤ√D) :
    Matrix ι ι ℤ :=
  Matrix.of fun j j' => ∑ k, tracePair D (U j k) (V j' k)

noncomputable def rowV (D : ℤ) (L : ℕ) {N : ℕ} {Ω : Finset (ℕ × ℕ)} (Z : Fin N → ℤ√D)
    (j : ↥Ω) (k : Fin L × Fin N) : ℤ√D := coeffO D j.1.1 j.1.2 k.1 (Z k.2)

noncomputable def rowW (D : ℤ) (p : ℕ) (L : ℕ) {N : ℕ} {Ω : Finset (ℕ × ℕ)}
    (Z : Fin N → ℤ√D) (j : ↥Ω) (k : Fin L × Fin N) : ℤ√D :=
  Tcoeff D p j.1.1 j.1.2 k.1 (Z k.2)

theorem gramOf_transfer {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {D : ℤ}
    (U V : ι → κ → ℤ√D) (Am : Matrix ι ι ℤ)
    (hV : ∀ j k, U j k = ∑ j', ((Am j j' : ℤ) : ℤ√D) * V j' k) :
    gramOf D U U = Am * gramOf D V V * Matrix.transpose Am := by
  classical
  ext j j'
  have hU : ∀ k, U j k = ∑ i, ((Am j i : ℤ) : ℤ√D) * V i k := fun k => hV j k
  have hU' : ∀ k, U j' k = ∑ i, ((Am j' i : ℤ) : ℤ√D) * V i k := fun k => hV j' k
  have hL : gramOf D U U j j'
      = ∑ i, ∑ i', (Am j i * Am j' i') * (∑ k, tracePair D (V i k) (V i' k)) := by
    simp only [gramOf, Matrix.of_apply]
    calc ∑ k, tracePair D (U j k) (U j' k)
        = ∑ k, ∑ i, ∑ i', Am j i * Am j' i' * tracePair D (V i k) (V i' k) :=
          Finset.sum_congr rfl fun k _ => by rw [hU k, hU' k, tracePair_sum_sum]
      _ = ∑ i, ∑ i', (Am j i * Am j' i') * (∑ k, tracePair D (V i k) (V i' k)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i' _ => (Finset.mul_sum ..).symm
  have hR : (Am * gramOf D V V * Matrix.transpose Am : Matrix ι ι ℤ) j j'
      = ∑ i, ∑ i', (Am j i * Am j' i') * (∑ k, tracePair D (V i k) (V i' k)) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, gramOf,
      Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun i' _ => ?_
    ring
  rw [hL, hR]

noncomputable def transMat (p : ℕ) (Ω : Finset (ℕ × ℕ)) : Matrix ↥Ω ↥Ω ℤ :=
  Matrix.of fun j j' =>
    ∑ m ∈ range (j.1.1 / p + 1),
      if j'.1 = (j.1.1 % p + p * m, j.1.2 + j.1.1 / p - m) then (j.1.1 / p).choose m else 0

theorem rowV_eq_transMat_mul_rowW (D : ℤ) {N L : ℕ} {p₀ : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hp₀ : 1 ≤ p₀) (hp₀p : p₀ ≤ (p : ℝ)) (Z : Fin N → ℤ√D)
    (j : ↥(Omega N p₀)) (k : Fin L × Fin N) :
    rowV D L Z j k
      = ∑ j' : ↥(Omega N p₀),
          ((transMat p (Omega N p₀) j j' : ℤ) : ℤ√D) * rowW D p L Z j' k := by
  obtain ⟨⟨r, s⟩, hrs⟩ := j
  have hp0 : 0 < p := lt_of_lt_of_le Nat.zero_lt_one hp

  have hexp : rowV D L Z ⟨(r, s), hrs⟩ k
      = ∑ m ∈ range (r / p + 1),
          (((r / p).choose m : ℤ) : ℤ√D) *
            Tcoeff D p (r % p + p * m) (s + r / p - m) k.1 (Z k.2) := by
    have h := coeffO_eq_sum_Tcoeff D p (r % p) (r / p) s k.1 (Nat.mod_lt r hp0) (Z k.2)
    rw [Nat.mod_add_div] at h
    simpa only [rowV] using h

  have hmem : ∀ m ∈ range (r / p + 1), (r % p + p * m, s + r / p - m) ∈ Omega N p₀ := by
    intro m hm
    refine Omega_expansion_mem hp₀ hp hp₀p hrs ?_
    simp only [mem_range] at hm
    omega

  have h1 : ∀ j' : ↥(Omega N p₀),
      ((transMat p (Omega N p₀) ⟨(r, s), hrs⟩ j' : ℤ) : ℤ√D)
        = ∑ m ∈ range (r / p + 1),
            (((if j'.1 = (r % p + p * m, s + r / p - m) then (r / p).choose m else 0 : ℤ))
              : ℤ√D) := by
    intro j'
    simp only [transMat, Matrix.of_apply]
    rw [Int.cast_sum]

  have hstep : ∀ m ∈ range (r / p + 1),
      (∑ j' : ↥(Omega N p₀),
          ((((if j'.1 = (r % p + p * m, s + r / p - m) then (r / p).choose m else 0 : ℤ))
              : ℤ√D)) * Tcoeff D p j'.1.1 j'.1.2 k.1 (Z k.2))
        = ((r / p).choose m : ℤ√D) *
            Tcoeff D p (r % p + p * m) (s + r / p - m) k.1 (Z k.2) := by
    intro m hm
    rw [Fintype.sum_eq_single (a := (⟨(r % p + p * m, s + r / p - m), hmem m hm⟩ :
      ↥(Omega N p₀)))
      (f := fun b : ↥(Omega N p₀) =>
        ((((if b.1 = (r % p + p * m, s + r / p - m) then (r / p).choose m else 0 : ℤ))
          : ℤ√D)) * Tcoeff D p b.1.1 b.1.2 k.1 (Z k.2))]
    · simp
    · intro b hb
      have h1' : ¬ b.1 = (r % p + p * m, s + r / p - m) := fun h => hb (Subtype.ext h)
      rw [if_neg h1', Int.cast_zero]
      simp
  have hR : (∑ j' : ↥(Omega N p₀),
          ((transMat p (Omega N p₀) ⟨(r, s), hrs⟩ j' : ℤ) : ℤ√D) * rowW D p L Z j' k)
      = ∑ m ∈ range (r / p + 1),
          (((r / p).choose m : ℤ) : ℤ√D) *
            Tcoeff D p (r % p + p * m) (s + r / p - m) k.1 (Z k.2) := by
    calc ∑ j' : ↥(Omega N p₀),
            ((transMat p (Omega N p₀) ⟨(r, s), hrs⟩ j' : ℤ) : ℤ√D) * rowW D p L Z j' k
        = ∑ j' : ↥(Omega N p₀), ∑ m ∈ range (r / p + 1),
            ((((if j'.1 = (r % p + p * m, s + r / p - m) then (r / p).choose m else 0 : ℤ))
              : ℤ√D)) * Tcoeff D p j'.1.1 j'.1.2 k.1 (Z k.2) := by
          refine Finset.sum_congr rfl fun j' _ => ?_
          rw [h1 j', Finset.sum_mul]
          rfl
      _ = ∑ m ∈ range (r / p + 1), ∑ j' : ↥(Omega N p₀),
            ((((if j'.1 = (r % p + p * m, s + r / p - m) then (r / p).choose m else 0 : ℤ))
              : ℤ√D)) * Tcoeff D p j'.1.1 j'.1.2 k.1 (Z k.2) :=
          Finset.sum_comm
      _ = ∑ m ∈ range (r / p + 1),
            (((r / p).choose m : ℤ) : ℤ√D) *
              Tcoeff D p (r % p + p * m) (s + r / p - m) k.1 (Z k.2) :=
          Finset.sum_congr rfl hstep
  rw [hexp, hR]

theorem padic_divisibility_m7 {D : ℤ} (hD : Admissible D)
    {N L : ℕ} {p₀ : ℝ} (hp₀ : 1 ≤ p₀) (Z : Fin N → ℤ√D)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp₀p : p₀ ≤ (p : ℝ))
    (hDp : kroneckerPrime D p = -1) :
    (p : ℤ) ^ (2 * ∑ q : ↥(Omega N p₀), q.1.1 / p) ∣
      bigM D N L (Omega N p₀) Z := by
  classical
  have hp1 : 1 ≤ p := hp.one_le

  have hbig : bigM D N L (Omega N p₀) Z
      = (gramOf D (rowV D L Z) (rowV D L Z)).det := rfl

  have htr : gramOf D (rowV D L Z) (rowV D L Z)
      = transMat p (Omega N p₀) * gramOf D (rowW D p L Z) (rowW D p L Z)
        * Matrix.transpose (transMat p (Omega N p₀)) :=
    gramOf_transfer (rowV D L Z) (rowW D p L Z) (transMat p (Omega N p₀))
      (fun j k => rowV_eq_transMat_mul_rowW D hp1 hp₀ hp₀p Z j k)

  have hW : ∀ j j' : ↥(Omega N p₀),
      (p : ℤ) ^ (j.1.1 / p + j'.1.1 / p) ∣
        gramOf D (rowW D p L Z) (rowW D p L Z) j j' := by
    intro j j'
    simp only [gramOf, Matrix.of_apply]
    exact Finset.dvd_sum fun k _ => tracePair_dvd D _ _
      (dvd_Tcoeff D p (frobenius_inert D hD hp hp2 hDp (Z k.2)) j.1.1 j.1.2 k.1)
      (dvd_Tcoeff D p (frobenius_inert D hD hp hp2 hDp (Z k.2)) j'.1.1 j'.1.2 k.1)

  have hdetW : (p : ℤ) ^ (2 * ∑ q : ↥(Omega N p₀), q.1.1 / p) ∣
      (gramOf D (rowW D p L Z) (rowW D p L Z)).det :=
    det_dvd_of_pow_dvd_entries _ p (fun q : ↥(Omega N p₀) => q.1.1 / p) hW

  rw [hbig, htr, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  obtain ⟨e, he⟩ := hdetW
  refine ⟨(transMat p (Omega N p₀)).det * e * (transMat p (Omega N p₀)).det, ?_⟩
  rw [he]; ring

end PadicM7

theorem padic_divisibility (hD : Admissible D)
    (hp₀ : 1 ≤ p₀) (Z : Fin N → ℤ√D)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp₀p : p₀ ≤ (p : ℝ))
    (hDp : kroneckerPrime D p = -1) :
    (p : ℤ) ^ (2 * ∑ q : ↥(Omega N p₀), q.1.1 / p) ∣
      bigM D N L (Omega N p₀) Z := by
  exact PadicM7.padic_divisibility_m7 hD hp₀ Z hp hp2 hp₀p hDp

section Prop55Aux

open Polynomial
open scoped BigOperators

namespace MonomialSupport

lemma smul_eq_C_mul' {R : Type*} [CommSemiring R] (a : R) (p : Polynomial R) :
    a • p = Polynomial.C a * p := by
  rw [Algebra.smul_def, Polynomial.C_eq_algebraMap]

lemma smul_eq_C_C_mul (a : ℂ) (F : Polynomial (Polynomial ℂ)) :
    a • F = Polynomial.C (Polynomial.C a) * F := by
  rw [Algebra.smul_def]
  simp

noncomputable def mon (j k : ℕ) : Polynomial (Polynomial ℂ) := Polynomial.monomial k (Polynomial.X ^ j)

lemma coeff_mon (j k k' : ℕ) : (mon j k).coeff k' = if k = k' then Polynomial.X ^ j else 0 := by
  simp [mon, Polynomial.coeff_monomial]

noncomputable def bicoeff (F : Polynomial (Polynomial ℂ)) (j k : ℕ) : ℂ := (F.coeff k).coeff j

lemma bicoeff_mon_self (j k : ℕ) : bicoeff (mon j k) j k = 1 := by
  rw [bicoeff, coeff_mon, if_pos rfl, Polynomial.coeff_X_pow, if_pos rfl]

lemma bicoeff_mon_ne {j k j' k' : ℕ} (h : j' ≠ j ∨ k' ≠ k) : bicoeff (mon j k) j' k' = 0 := by
  rcases h with h | h
  · rw [bicoeff, coeff_mon]
    by_cases hc : k = k'
    · rw [if_pos hc, Polynomial.coeff_X_pow, if_neg h]
    · rw [if_neg hc, Polynomial.coeff_zero]
  · rw [bicoeff, coeff_mon, if_neg (Ne.symm h), Polynomial.coeff_zero]

lemma bicoeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Polynomial ℂ)) (j k : ℕ) :
    bicoeff (∑ i ∈ s, f i) j k = ∑ i ∈ s, bicoeff (f i) j k := by
  simp only [bicoeff, Polynomial.finsetSum_coeff]

lemma bicoeff_smul (a : ℂ) (F : Polynomial (Polynomial ℂ)) (j k : ℕ) :
    bicoeff (a • F) j k = a * bicoeff F j k := by
  rw [smul_eq_C_C_mul, bicoeff, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  rfl

end MonomialSupport

open MonomialSupport

noncomputable def OmegaPoly (Ω : Finset (ℕ × ℕ)) (c : ↥Ω → ℂ) : Polynomial (Polynomial ℂ) :=
  ∑ q : ↥Ω, c q • mon q.1.1 q.1.2

lemma bicoeff_OmegaPoly (Ω : Finset (ℕ × ℕ)) (c : ↥Ω → ℂ) (j k : ℕ) :
    bicoeff (OmegaPoly Ω c) j k
      = ∑ q : ↥Ω, c q * bicoeff (mon q.1.1 q.1.2) j k := by
  simp only [OmegaPoly, bicoeff_sum, bicoeff_smul]

lemma bicoeff_OmegaPoly_mem {Ω : Finset (ℕ × ℕ)} {c : ↥Ω → ℂ} {q : ℕ × ℕ} (hq : q ∈ Ω) :
    bicoeff (OmegaPoly Ω c) q.1 q.2 = c ⟨q, hq⟩ := by
  have hne : ∀ b : ↥Ω, b ≠ (⟨q, hq⟩ : ↥Ω) → q.1 ≠ b.1.1 ∨ q.2 ≠ b.1.2 := by
    intro b hb
    by_contra hc
    push Not at hc
    exact hb (Subtype.ext (Prod.ext hc.1.symm hc.2.symm))
  have key : ∑ b : ↥Ω, c b * bicoeff (mon b.1.1 b.1.2) q.1 q.2
      = c ⟨q, hq⟩ * bicoeff (mon q.1 q.2) q.1 q.2 := by
    refine Finset.sum_eq_single (a := (⟨q, hq⟩ : ↥Ω)) ?_ ?_
    · intro b _ hb
      rw [bicoeff_mon_ne (hne b hb), mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [bicoeff_OmegaPoly, key, bicoeff_mon_self, mul_one]

theorem OmegaPoly_ne_zero {Ω : Finset (ℕ × ℕ)} {c : ↥Ω → ℂ} (h : ∃ q, c q ≠ 0) :
    OmegaPoly Ω c ≠ 0 := by
  obtain ⟨q, hq⟩ := h
  intro hzero
  have h1 : bicoeff (OmegaPoly Ω c) q.1.1 q.1.2 = c q := bicoeff_OmegaPoly_mem q.2
  rw [hzero] at h1
  simp only [bicoeff, Polynomial.coeff_zero] at h1
  exact hq h1.symm

section Dependence

theorem exists_coeffs_of_gramC_det_zero {D : ℤ} {N L : ℕ} {Ω : Finset (ℕ × ℕ)}
    {Z : Fin N → ℤ√D} (hdet : (gramC D N L Ω Z).det = 0) :
    ∃ c : ↥Ω → ℂ, (∃ q, c q ≠ 0) ∧
      ∀ k : Fin L × Fin N × Fin 2, ∑ j : ↥Ω, c j * vVecC D N L Ω Z j k = 0 := by
  have hgram : (Matrix.gram ℂ (Theorem5_2.vLp D N L Ω Z)).det = 0 := by
    have h := Theorem5_2.gramC_eq_transpose_gram D N L Ω Z
    rw [h, Matrix.det_transpose] at hdet
    exact hdet
  have hli : ¬ LinearIndependent ℂ (Theorem5_2.vLp D N L Ω Z) := by
    intro hlin
    have hne := (Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℂ)
      (v := Theorem5_2.vLp D N L Ω Z)).mpr hlin
    exact hne hgram
  obtain ⟨g, hsum, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hli
  refine ⟨g, ⟨i0, hi0⟩, fun k => ?_⟩
  have h := congrArg (fun w => w.ofLp k) hsum
  simpa [Theorem5_2.vLp, Pi.smul_apply, smul_eq_mul] using h

end Dependence

namespace MonomialSupport

noncomputable def wHom (w₀ : ℂ) : Polynomial (Polynomial ℂ) →+* Polynomial ℂ :=
  Polynomial.eval₂RingHom (RingHom.id _) (Polynomial.C w₀)

noncomputable def wEval (F : Polynomial (Polynomial ℂ)) (w₀ : ℂ) : Polynomial ℂ := wHom w₀ F

lemma wEval_eq_eval (F : Polynomial (Polynomial ℂ)) (w₀ : ℂ) :
    wEval F w₀ = F.eval (Polynomial.C w₀) := rfl

lemma wEval_mon (j k : ℕ) (w₀ : ℂ) :
    wEval (mon j k) w₀ = (Polynomial.C w₀) ^ k * Polynomial.X ^ j := by
  simp [wEval, wHom, mon, Polynomial.eval₂_monomial, mul_comm]

lemma wEval_X_sub (a w₀ : ℂ) :
    wEval (Polynomial.X - Polynomial.C (Polynomial.C a)) w₀ = Polynomial.C (w₀ - a) := by
  simp [wEval, wHom]

lemma wEval_C (p : Polynomial ℂ) (w₀ : ℂ) : wEval (Polynomial.C p) w₀ = p := by
  simp [wEval, wHom]

lemma wEval_mul (F G : Polynomial (Polynomial ℂ)) (w₀ : ℂ) :
    wEval (F * G) w₀ = wEval F w₀ * wEval G w₀ := map_mul _ _ _

theorem card_bad_le_natDegree (F : Polynomial (Polynomial ℂ)) {N : ℕ} (w : Fin N → ℂ)
    (hw : Function.Injective w) (hF : F ≠ 0) :
    (Finset.univ.filter (fun i => wEval F (w i) = 0)).card ≤ F.natDegree := by
  suffices H : ∀ n : ℕ, ∀ F : Polynomial (Polynomial ℂ), F ≠ 0 → F.natDegree ≤ n →
      (Finset.univ.filter (fun i => wEval F (w i) = 0)).card ≤ F.natDegree from
    H _ F hF le_rfl
  intro n
  induction n with
  | zero =>
      intro F hF hdeg
      obtain hp := Polynomial.eq_C_of_natDegree_le_zero (le_of_eq (Nat.le_zero.mp hdeg) :
        F.natDegree ≤ 0)
      rw [hp] at hF ⊢
      have hpp : F.coeff 0 ≠ 0 := by simpa [Polynomial.C_eq_zero] using hF
      have hempty : (Finset.univ.filter (fun i => wEval (Polynomial.C (F.coeff 0)) (w i) = 0))
          = ∅ := by
        apply Finset.filter_false_of_mem
        intro i _
        rw [wEval_C]
        exact hpp
      rw [hempty, Finset.card_empty, Polynomial.natDegree_C]
  | succ n ih =>
      intro F hF hdeg
      by_cases hS : (Finset.univ.filter (fun i => wEval F (w i) = 0)).Nonempty
      · obtain ⟨i0, hi0⟩ := hS
        have hi0' : wEval F (w i0) = 0 := (Finset.mem_filter.mp hi0).2
        have hdvd : (Polynomial.X - Polynomial.C (Polynomial.C (w i0))) ∣ F := by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, ← wEval_eq_eval]
          exact hi0'
        obtain ⟨G, hG⟩ := hdvd
        have hG0 : G ≠ 0 := by
          rintro rfl
          rw [mul_zero] at hG
          exact hF hG
        have hdegG : G.natDegree ≤ n := by
          have hfac : (Polynomial.X - Polynomial.C (Polynomial.C (w i0))).natDegree = 1 :=
            Polynomial.natDegree_X_sub_C _
          have hone : (Polynomial.X - Polynomial.C (Polynomial.C (w i0))) ≠ 0 :=
            Polynomial.X_sub_C_ne_zero _
          have hmul : F.natDegree
              = (Polynomial.X - Polynomial.C (Polynomial.C (w i0))).natDegree + G.natDegree := by
            rw [hG, Polynomial.natDegree_mul hone hG0]
          omega
        have hsub : (Finset.univ.filter (fun i => wEval F (w i) = 0))
            ⊆ insert i0 (Finset.univ.filter (fun i => wEval G (w i) = 0)) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          by_cases hii : i = i0
          · subst hii; exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert.mpr (Or.inr ?_)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hfac : wEval F (w i) = Polynomial.C (w i - w i0) * wEval G (w i) := by
              rw [hG, wEval_mul, wEval_X_sub]
            rw [hfac] at hi
            rcases mul_eq_zero.mp hi with h1 | h1
            · exfalso
              rw [Polynomial.C_eq_zero, sub_eq_zero] at h1
              exact hii (hw h1)
            · exact h1
        calc (Finset.univ.filter (fun i => wEval F (w i) = 0)).card
            ≤ (insert i0 (Finset.univ.filter (fun i => wEval G (w i) = 0))).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.univ.filter (fun i => wEval G (w i) = 0)).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ G.natDegree + 1 := by
              have := ih G hG0 hdegG
              omega
          _ = F.natDegree := by
              have hfac : (Polynomial.X - Polynomial.C (Polynomial.C (w i0))).natDegree = 1 :=
                Polynomial.natDegree_X_sub_C _
              have hone : (Polynomial.X - Polynomial.C (Polynomial.C (w i0))) ≠ 0 :=
                Polynomial.X_sub_C_ne_zero _
              rw [hG, Polynomial.natDegree_mul hone hG0, hfac]
              omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
        exact Nat.zero_le _

noncomputable def zDeriv (F : Polynomial (Polynomial ℂ)) (ℓ : ℕ) (z₀ w₀ : ℂ) : ℂ :=
  (((Polynomial.derivative^[ℓ]) (wEval F w₀))).eval z₀

lemma wEval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Polynomial ℂ)) (w₀ : ℂ) :
    wEval (∑ i ∈ s, f i) w₀ = ∑ i ∈ s, wEval (f i) w₀ := map_sum (wHom w₀) _ _

lemma wEval_smul (a : ℂ) (F : Polynomial (Polynomial ℂ)) (w₀ : ℂ) :
    wEval (a • F) w₀ = Polynomial.C a * wEval F w₀ := by
  rw [smul_eq_C_C_mul, wEval_mul]
  congr 1
  simpa using wEval_C (Polynomial.C a) w₀

lemma zDeriv_OmegaPoly (Ω : Finset (ℕ × ℕ)) (c : ↥Ω → ℂ) (ℓ : ℕ) (z₀ w₀ : ℂ) :
    zDeriv (OmegaPoly Ω c) ℓ z₀ w₀
      = ∑ q : ↥Ω, c q * (((Nat.descFactorial q.1.1 ℓ : ℕ) : ℂ) * z₀ ^ (q.1.1 - ℓ)
          * w₀ ^ q.1.2) := by
  have hw : wEval (OmegaPoly Ω c) w₀
      = ∑ q : ↥Ω, Polynomial.C (c q) * ((Polynomial.C w₀) ^ q.1.2 * Polynomial.X ^ q.1.1) := by
    rw [OmegaPoly, wEval_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [wEval_smul, wEval_mon]
  rw [zDeriv, hw, Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Polynomial.iterate_derivative_C_mul, ← Polynomial.C_pow,
    Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_C_mul]
  simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    mul_assoc, mul_comm, mul_left_comm]

section Bridge

variable {D : ℤ} {N L : ℕ} {Ω : Finset (ℕ × ℕ)} {Z : Fin N → ℤ√D}

lemma vVecC_eq (q : ↥Ω) (ℓ : Fin L) (i : Fin N) :
    vVecC D N L Ω Z q (ℓ, i, 0)
      = ((Nat.descFactorial q.1.1 (ℓ : ℕ) : ℕ) : ℂ) * (embC D (Z i)) ^ (q.1.1 - (ℓ : ℕ))
        * (embC D (star (Z i))) ^ q.1.2 := by
  simp only [vVecC, coeffO, Fin.isValue, if_pos, coeffO]
  rw [Theorem5_2.RowBound.embC_mul, Theorem5_2.RowBound.embC_mul,
    Theorem5_2.RowBound.embC_pow, Theorem5_2.RowBound.embC_pow,
    Theorem5_2.RowBound.embC_natCast]

theorem zDeriv_OmegaPoly_eq_zero {c : ↥Ω → ℂ}
    (hrel : ∀ k : Fin L × Fin N × Fin 2, ∑ j : ↥Ω, c j * vVecC D N L Ω Z j k = 0)
    (ℓ : Fin L) (i : Fin N) :
    zDeriv (OmegaPoly Ω c) (ℓ : ℕ) (embC D (Z i)) (embC D (star (Z i))) = 0 := by
  rw [zDeriv_OmegaPoly]
  have h := hrel (ℓ, i, 0)
  refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) h
  rw [vVecC_eq]

theorem le_rootMultiplicity {c : ↥Ω → ℂ}
    (hrel : ∀ k : Fin L × Fin N × Fin 2, ∑ j : ↥Ω, c j * vVecC D N L Ω Z j k = 0)
    (i : Fin N) (hLpos : 1 ≤ L) (hne : wEval (OmegaPoly Ω c) (embC D (star (Z i))) ≠ 0) :
    L ≤ (wEval (OmegaPoly Ω c) (embC D (star (Z i)))).rootMultiplicity (embC D (Z i)) := by
  have hmain := Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors
    (p := wEval (OmegaPoly Ω c) (embC D (star (Z i)))) (t := embC D (Z i)) (n := L - 1)
    hne ?_ ?_
  · omega
  · intro m hm
    rw [Polynomial.IsRoot]
    have h := zDeriv_OmegaPoly_eq_zero (L := L) (c := c) hrel ⟨m, by omega⟩ i
    simpa [zDeriv] using h
  · have hfac : ((L - 1).factorial : ℂ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (L - 1)
    exact mem_nonZeroDivisors_of_ne_zero hfac

theorem natDegree_wEval_OmegaPoly_le {c : ↥Ω → ℂ} (hΩ : ∀ q ∈ Ω, q.1 + q.2 < N)
    (w₀ : ℂ) : (wEval (OmegaPoly Ω c) w₀).natDegree ≤ N - 1 := by
  have hw : wEval (OmegaPoly Ω c) w₀
      = ∑ q : ↥Ω, Polynomial.C (c q) * ((Polynomial.C w₀) ^ q.1.2 * Polynomial.X ^ q.1.1) := by
    rw [OmegaPoly, wEval_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [wEval_smul, wEval_mon]
  rw [hw]
  refine Polynomial.natDegree_sum_le_of_forall_le (s := Finset.univ) _ ?_
  intro q _
  refine le_trans (Polynomial.natDegree_mul_le) ?_
  have h2 : ((Polynomial.C w₀) ^ q.1.2 * Polynomial.X ^ q.1.1).natDegree ≤ q.1.1 := by
    rw [← Polynomial.C_pow]
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [Polynomial.natDegree_X_pow]
  have h1 : (Polynomial.C (c q)).natDegree = 0 := Polynomial.natDegree_C _
  have := hΩ q.1 q.2
  omega

lemma wEval_X_pow (k : ℕ) (w₀ : ℂ) :
    wEval ((Polynomial.X : Polynomial (Polynomial ℂ)) ^ k) w₀ = (Polynomial.C w₀) ^ k := by
  simp [wEval, wHom]

set_option maxHeartbeats 1000000 in

theorem wEval_mem_span_coeff (F : Polynomial (Polynomial ℂ)) (w₀ : ℂ) :
    wEval F w₀ ∈ Submodule.span ℂ
      (↑((Finset.range (F.natDegree + 1)).image (fun k => F.coeff k)) :
        Set (Polynomial ℂ)) := by
  set T : Finset (Polynomial ℂ) := (Finset.range (F.natDegree + 1)).image (fun k => F.coeff k)
    with hT
  have hgoal : Submodule.span ℂ
      (↑((Finset.range (F.natDegree + 1)).image (fun k => F.coeff k)) : Set (Polynomial ℂ))
      = Submodule.span ℂ (↑T : Set (Polynomial ℂ)) := by rw [hT]
  rw [hgoal]
  have hsum : wEval F w₀ = ∑ k ∈ F.support, (w₀ ^ k) • F.coeff k := by
    have hF : F = ∑ k ∈ F.support, Polynomial.C (F.coeff k) * Polynomial.X ^ k :=
      F.as_sum_support_C_mul_X_pow
    conv_lhs => rw [hF]
    rw [wEval_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [wEval_mul, wEval_C, wEval_X_pow, smul_eq_C_mul', ← Polynomial.C_pow, mul_comm]
  rw [hsum]
  refine Submodule.sum_mem (p := Submodule.span ℂ (↑T : Set (Polynomial ℂ)))
    (f := fun k => (w₀ ^ k) • F.coeff k) ?_
  intro k hk
  exact Submodule.smul_mem (Submodule.span ℂ (↑T : Set (Polynomial ℂ)))
    (w₀ ^ k) (by
    by_cases hle : k ≤ F.natDegree
    · have hk' : k ∈ Finset.range (F.natDegree + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
      have hmem : F.coeff k ∈ T := by
        rw [hT]
        exact Finset.mem_image.mpr ⟨k, hk', rfl⟩
      exact Submodule.subset_span (Finset.mem_coe.mpr hmem)
    · have hzero : F.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_le hle)
      rw [hzero]
      exact Submodule.zero_mem _)

set_option maxHeartbeats 1000000 in

theorem finrank_polySpan_wEval_le {m : ℕ} (F : Polynomial (Polynomial ℂ)) (w : Fin m → ℂ)
    (f : Fin m → Polynomial ℂ) (hf : ∀ i, f i = wEval F (w i)) :
    Module.finrank ℂ (polySpan f) ≤ F.natDegree + 1 := by
  set T : Finset (Polynomial ℂ) := (Finset.range (F.natDegree + 1)).image (fun k => F.coeff k)
    with hT
  have hle : polySpan f ≤ Submodule.span ℂ (↑T : Set (Polynomial ℂ)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    rw [hf i]
    exact wEval_mem_span_coeff F (w i)
  have : Module.Finite ℂ ↥(Submodule.span ℂ (↑T : Set (Polynomial ℂ))) :=
    Module.Finite.span_of_finite ℂ (Finset.finite_toSet T)
  have h1 : Module.finrank ℂ (polySpan f)
      ≤ Module.finrank ℂ ↥(Submodule.span ℂ (↑T : Set (Polynomial ℂ))) :=
    Submodule.finrank_mono hle
  have h2 : Module.finrank ℂ ↥(Submodule.span ℂ (↑T : Set (Polynomial ℂ))) ≤ T.card :=
    finrank_span_finset_le_card T
  have h3 : T.card ≤ F.natDegree + 1 := by
    rw [hT]
    exact le_trans Finset.card_image_le (by simp)
  omega

end Bridge

theorem wdeg_OmegaPoly_lt {N : ℕ} {p₀ : ℝ} (hp₀ : 0 < p₀) {c : ↥(Omega N p₀) → ℂ}
    (hc : ∃ q, c q ≠ 0) :
    p₀ * ((OmegaPoly (Omega N p₀) c).natDegree : ℝ) < (N : ℝ) := by
  set F := OmegaPoly (Omega N p₀) c with hF
  have hFne : F ≠ 0 := OmegaPoly_ne_zero hc
  have hcoeff : F.coeff F.natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff]
    exact Polynomial.leadingCoeff_ne_zero.mpr hFne
  by_contra hcon
  push Not at hcon

  have hzero : ∀ q : ↥(Omega N p₀), q.1.2 = F.natDegree → c q = 0 := by
    intro q hq
    by_contra hcq
    have hmem : q.1 ∈ Omega N p₀ := q.2
    have := Omega_mem_wDegree (N := N) (p₀ := p₀) hp₀ (q := q.1) hmem
    rw [hq] at this
    exact absurd this (not_lt.mpr hcon)
  have hcoeffk : ∀ k : ℕ, F.coeff k = ∑ q : ↥(Omega N p₀),
      (if q.1.2 = k then c q • Polynomial.X ^ q.1.1 else 0) := by
    intro k
    rw [hF, OmegaPoly, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [smul_eq_C_C_mul, Polynomial.coeff_C_mul, MonomialSupport.coeff_mon]
    split_ifs with hk
    · exact (smul_eq_C_mul' _ _).symm
    · simp
  have hsum0 : F.coeff F.natDegree = 0 := by
    rw [hcoeffk F.natDegree]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hk : q.1.2 = F.natDegree
    · rw [if_pos hk, hzero q hk, zero_smul]
    · rw [if_neg hk]
  exact hcoeff hsum0

end MonomialSupport

namespace QuadraticMap

theorem fundamentalDiscriminant_ne_sq {D : ℤ} (hD : Admissible D) :
    ∀ n : ℤ, D ≠ n * n := hD.2

theorem embC_re_of_neg {D : ℤ} (hD : ¬ 0 ≤ D) (A : ℤ√D) :
    (embC D A).re = (A.re : ℝ) := by
  rw [embC, if_neg hD]
  simp

theorem embC_im_of_neg {D : ℤ} (hD : ¬ 0 ≤ D) (A : ℤ√D) :
    (embC D A).im = (A.im : ℝ) * Real.sqrt (absD D) := by
  rw [embC, if_neg hD]
  simp

theorem embC_injective {D : ℤ} (hD : Admissible D) :
    Function.Injective (embC D) := by
  intro A B hAB
  have hnsq := fundamentalDiscriminant_ne_sq hD
  rcases le_or_gt 0 D with hD0 | hDneg
  · 
    have habs : absD D = (D : ℝ) := by
      rw [absD, abs_of_nonneg]
      exact_mod_cast hD0
    have h : Zsqrtd.toReal hD0 A = Zsqrtd.toReal hD0 B := by
      rw [Zsqrtd.toReal_apply, Zsqrtd.toReal_apply]
      have h' := congrArg Complex.re hAB
      simp only [embC, if_pos hD0, Complex.ofReal_re] at h'
      rwa [habs] at h'
    exact Zsqrtd.toReal_injective hD0 hnsq h
  · 

    have hDnot : ¬ 0 ≤ D := not_le.2 hDneg
    have habs : (0 : ℝ) < absD D := by
      have h1 : absD D = -((D : ℝ)) := by
        rw [absD, abs_of_neg]
        exact_mod_cast hDneg
      rw [h1]
      have h2 : (D : ℝ) < 0 := by exact_mod_cast hDneg
      linarith
    have hs : Real.sqrt (absD D) ≠ 0 := (Real.sqrt_pos.2 habs).ne'
    have hre : A.re = B.re := by
      have h' := congrArg Complex.re hAB
      rw [embC_re_of_neg hDnot, embC_re_of_neg hDnot] at h'
      exact_mod_cast h'
    have him : A.im = B.im := by
      have h' := congrArg Complex.im hAB
      rw [embC_im_of_neg hDnot, embC_im_of_neg hDnot] at h'
      have h'' : (A.im : ℝ) = (B.im : ℝ) := mul_right_cancel₀ hs h'
      exact_mod_cast h''
    exact Zsqrtd.ext hre him

theorem embC_star_injective {D : ℤ} (hD : Admissible D) :
    Function.Injective (fun A : ℤ√D => embC D (star A)) := by
  intro A B hAB
  have h : star A = star B := embC_injective hD hAB
  simpa using h

theorem embC_comp_injective {D : ℤ} (hD : Admissible D) {N : ℕ}
    {Z : Fin N → ℤ√D} (hZ : Function.Injective Z) :
    Function.Injective (fun i : Fin N => embC D (Z i)) :=
  fun _ _ h => hZ (embC_injective hD h)

theorem embC_star_comp_injective {D : ℤ} (hD : Admissible D) {N : ℕ}
    {Z : Fin N → ℤ√D} (hZ : Function.Injective Z) :
    Function.Injective (fun i : Fin N => embC D (star (Z i))) :=
  fun _ _ h => hZ (embC_star_injective hD h)

end QuadraticMap

theorem endgame_real {N L m D r : ℕ} {p₀ : ℝ}
    (hp : 1 ≤ p₀) (hN : 1 ≤ N) (hD : p₀ * (D : ℝ) < (N : ℝ))
    (hL : 2 * (N : ℝ) / p₀ ≤ (L : ℝ))
    (hm : (N : ℝ) - (D : ℝ) ≤ (m : ℝ)) (_hmN : (m : ℝ) ≤ (N : ℝ))
    (hr : (r : ℝ) ≤ (D : ℝ) + 1) (hrm : (r : ℝ) ≤ (m : ℝ)) (hr1 : 1 ≤ r) :
    (r : ℝ) * ((N : ℝ) - 1) + ((r : ℝ) - 1) * ((m : ℝ) - (r : ℝ)) < (m : ℝ) * (L : ℝ) := by
  have hp0 : (0 : ℝ) < p₀ := lt_of_lt_of_le zero_lt_one hp
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hDR : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r

  have hDN : (D : ℝ) < (N : ℝ) := by
    have h1 : (D : ℝ) ≤ p₀ * (D : ℝ) := by nlinarith
    linarith

  have h2D : 2 * (D : ℝ) < (L : ℝ) := by
    have h1 : 2 * (D : ℝ) < 2 * (N : ℝ) / p₀ := by
      rw [lt_div_iff₀ hp0]
      nlinarith
    linarith
  have hLge : 2 * (D : ℝ) + 1 ≤ (L : ℝ) := by
    have hlt : 2 * D < L := by
      have hcast : ((2 * D : ℕ) : ℝ) < (L : ℝ) := by push_cast; linarith
      exact_mod_cast hcast
    have hle : 2 * D + 1 ≤ L := by omega
    have : ((2 * D + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hle
    simpa using this

  have hmain : (r : ℝ) * ((N : ℝ) - (r : ℝ)) < (m : ℝ) * ((L : ℝ) - (r : ℝ) + 1) := by
    by_cases hcase : 2 * D + 2 ≤ N
    · 
      have hcaseR : (2 * (D : ℝ) + 2) ≤ (N : ℝ) := by exact_mod_cast hcase
      have hkey : (r : ℝ) * ((N : ℝ) - (r : ℝ)) + ((D : ℝ) + 1)
          ≤ ((N : ℝ) - (D : ℝ)) * (2 * (D : ℝ) + 2 - (r : ℝ)) := by
        have hfac : ((N : ℝ) - (D : ℝ)) * (2 * (D : ℝ) + 2 - (r : ℝ))
            - ((r : ℝ) * ((N : ℝ) - (r : ℝ)) + ((D : ℝ) + 1))
            = (((D : ℝ) + 1) - (r : ℝ)) * (2 * (N : ℝ) - 2 * (D : ℝ) - 1 - (r : ℝ)) := by
          ring
        have h1 : (0 : ℝ) ≤ ((D : ℝ) + 1) - (r : ℝ) := by linarith
        have h2 : (0 : ℝ) ≤ 2 * (N : ℝ) - 2 * (D : ℝ) - 1 - (r : ℝ) := by
          nlinarith
        nlinarith [mul_nonneg h1 h2]
      have hstep1 : ((N : ℝ) - (D : ℝ)) * (2 * (D : ℝ) + 2 - (r : ℝ))
          ≤ (m : ℝ) * (2 * (D : ℝ) + 2 - (r : ℝ)) := by
        apply mul_le_mul_of_nonneg_right hm
        linarith
      have hstep2 : (m : ℝ) * (2 * (D : ℝ) + 2 - (r : ℝ))
          ≤ (m : ℝ) * ((L : ℝ) - (r : ℝ) + 1) := by
        apply mul_le_mul_of_nonneg_left _ hm0
        linarith
      linarith
    · 
      have hcaseR : ((N : ℝ)) < 2 * (D : ℝ) + 2 := by
        have : ((2 * D + 2 : ℕ) : ℝ) > (N : ℝ) := by
          have hlt : N < 2 * D + 2 := by omega
          exact_mod_cast hlt
        simpa using this

      have hLN : (N : ℝ) ≤ (L : ℝ) := by
        have hprod : p₀ * ((N : ℝ) - 1) < 2 * (N : ℝ) := by
          have hNI : N ≤ 2 * D + 1 := by omega
          have h2D' : ((N : ℝ) - 1) ≤ 2 * (D : ℝ) := by
            have : (N : ℝ) ≤ 2 * (D : ℝ) + 1 := by exact_mod_cast hNI
            linarith
          have h1 : p₀ * ((N : ℝ) - 1) ≤ p₀ * (2 * (D : ℝ)) :=
            mul_le_mul_of_nonneg_left h2D' (le_of_lt hp0)
          nlinarith
        have hlt : ((N : ℝ) - 1) < (L : ℝ) := by
          rcases Nat.eq_zero_or_pos N with hzero | hpos
          · omega
          · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpos
            by_contra hcon
            push Not at hcon
            have h2 : p₀ * (L : ℝ) ≤ p₀ * ((N : ℝ) - 1) :=
              mul_le_mul_of_nonneg_left hcon (le_of_lt hp0)
            have h3 : 2 * (N : ℝ) ≤ p₀ * (L : ℝ) := by
              have h4 := hL
              rw [div_le_iff₀ hp0] at h4
              linarith
            linarith
        have hcast : ((N - 1 : ℕ) : ℝ) < (L : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ N)]
          push_cast
          linarith
        have hlt2 : N - 1 < L := by exact_mod_cast hcast
        have : N ≤ L := by omega
        exact_mod_cast this
      have hstep1 : (m : ℝ) * ((L : ℝ) - (r : ℝ) + 1) ≥ (m : ℝ) * ((N : ℝ) - (r : ℝ) + 1) := by
        have : ((N : ℝ) - (r : ℝ) + 1) ≤ ((L : ℝ) - (r : ℝ) + 1) := by linarith
        exact mul_le_mul_of_nonneg_left this hm0
      have hstep2 : (m : ℝ) * ((N : ℝ) - (r : ℝ) + 1) ≥ (r : ℝ) * ((N : ℝ) - (r : ℝ) + 1) := by
        have hNr : (0 : ℝ) ≤ (N : ℝ) - (r : ℝ) + 1 := by linarith
        exact mul_le_mul_of_nonneg_right hrm hNr
      have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      have hstep3 : (r : ℝ) * ((N : ℝ) - (r : ℝ) + 1) > (r : ℝ) * ((N : ℝ) - (r : ℝ)) := by
        nlinarith
      linarith
  nlinarith [hmain]

theorem endgame_int {N L m D r : ℕ} {p₀ : ℝ}
    (hp : 1 ≤ p₀) (hN : 1 ≤ N) (hD : p₀ * (D : ℝ) < (N : ℝ))
    (hL : 2 * (N : ℝ) / p₀ ≤ (L : ℝ))
    (hm : N - D ≤ m) (hmN : m ≤ N) (hr : r ≤ D + 1) (hrm : r ≤ m) (hr1 : 1 ≤ r) :
    (r : ℤ) * ((N : ℤ) - 1) + ((r : ℤ) - 1) * ((m : ℤ) - (r : ℤ)) < (m : ℤ) * (L : ℤ) := by
  have hDle : D ≤ N := by
    have hp0 : (0 : ℝ) < p₀ := lt_of_lt_of_le zero_lt_one hp
    have hDR : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    have : (D : ℝ) ≤ p₀ * (D : ℝ) := by nlinarith
    have : (D : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast le_of_lt this
  have hmR : (N : ℝ) - (D : ℝ) ≤ (m : ℝ) := by
    have h1 : ((N - D : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rwa [Nat.cast_sub hDle] at h1
  have hmNR : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
  have hrR : (r : ℝ) ≤ (D : ℝ) + 1 := by
    have : ((r : ℕ) : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by exact_mod_cast hr
    simpa using this
  have hrmR : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm
  have hreal := endgame_real hp hN hD hL hmR hmNR hrR hrmR hr1
  have hcast : (((r : ℤ) * ((N : ℤ) - 1) + ((r : ℤ) - 1) * ((m : ℤ) - (r : ℤ)) : ℤ) : ℝ)
      < (((m : ℤ) * (L : ℤ) : ℤ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hcast

end Prop55Aux

theorem proposition_5_5 (hD : Admissible D) (hN : 1 ≤ N)
    (hp₀ : 1 ≤ p₀) (hL : 1 ≤ L)
    (hL_lower : 2 * (N : ℝ) / p₀ ≤ (L : ℝ))
    (Z : Fin N → ℤ√D) (hZ : Function.Injective Z) :
    bigM D N L (Omega N p₀) Z ≠ 0 := by
  classical
  intro hzero
  have hp₀pos : (0 : ℝ) < p₀ := lt_of_lt_of_le zero_lt_one hp₀

  have hdet : (gramC D N L (Omega N p₀) Z).det = 0 := by
    have h := bigM_eq_det_gramC hD N L (Omega N p₀) Z
    rw [hzero] at h
    simpa using h.symm

  obtain ⟨c, hcne, hrel⟩ := exists_coeffs_of_gramC_det_zero hdet

  let F : Polynomial (Polynomial ℂ) := OmegaPoly (Omega N p₀) c
  have hFne : F ≠ 0 := OmegaPoly_ne_zero hcne
  have hΩtot : ∀ q ∈ Omega N p₀, q.1 + q.2 < N := fun q hq => Omega_mem_totalDegree hp₀ hq
  have hDlt : p₀ * (F.natDegree : ℝ) < (N : ℝ) :=
    MonomialSupport.wdeg_OmegaPoly_lt hp₀pos hcne

  let w : Fin N → ℂ := fun i => embC D (star (Z i))
  have hw_inj : Function.Injective w := QuadraticMap.embC_star_comp_injective hD hZ
  let bad : Finset (Fin N) := Finset.univ.filter (fun i => MonomialSupport.wEval F (w i) = 0)
  have hbad : bad.card ≤ F.natDegree :=
    MonomialSupport.card_bad_le_natDegree F w hw_inj hFne

  let G := {i : Fin N // MonomialSupport.wEval F (w i) ≠ 0}
  let m := Fintype.card G
  have hsum_raw : (Finset.univ.filter (fun i : Fin N => MonomialSupport.wEval F (w i) = 0)).card
      + Fintype.card {i : Fin N // MonomialSupport.wEval F (w i) ≠ 0} = N := by
    have hcard : Fintype.card {i : Fin N // MonomialSupport.wEval F (w i) ≠ 0}
        = (Finset.univ.filter (fun i : Fin N => MonomialSupport.wEval F (w i) ≠ 0)).card :=
      Fintype.card_subtype _
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin N)))
      (p := fun i => MonomialSupport.wEval F (w i) = 0)
    rw [hcard]
    simpa using hsplit
  have hmcard : m = N - bad.card := by
    have h := hsum_raw
    dsimp only [m, G, bad] at h ⊢
    omega
  have hm_le : N - F.natDegree ≤ m := by
    have h := Nat.sub_le_sub_left hbad N
    omega
  have hmN : m ≤ N := by omega
  have hm1 : 1 ≤ m := by
    have h1 : F.natDegree < N := by
      have : (F.natDegree : ℝ) ≤ p₀ * (F.natDegree : ℝ) := by
        nlinarith
      have h2 : (F.natDegree : ℝ) < (N : ℝ) := by linarith
      exact_mod_cast h2
    omega

  let e : G ≃ Fin m := Fintype.equivFin G
  let w' : Fin m → ℂ := fun t => w (e.symm t).1
  let f : Fin m → Polynomial ℂ := fun t => MonomialSupport.wEval F (w' t)
  let z : Fin m → ℂ := fun t => embC D (Z (e.symm t).1)
  have hf : ∀ t, f t ≠ 0 := fun t => (e.symm t).2
  have hz : Function.Injective z := by
    intro s t hst
    have h1 : (e.symm s).1 = (e.symm t).1 := QuadraticMap.embC_comp_injective hD hZ hst
    exact e.symm.injective (Subtype.ext h1)
  have hdeg : ∀ t, (f t).natDegree ≤ N - 1 := fun t =>
    MonomialSupport.natDegree_wEval_OmegaPoly_le hΩtot (w' t)
  have hmult : ∀ t, L ≤ Polynomial.rootMultiplicity (z t) (f t) := fun t =>
    MonomialSupport.le_rootMultiplicity hrel (e.symm t).1 hL (e.symm t).2

  let r : ℕ := Module.finrank ℂ (polySpan f)
  have hstrong : (∑ t : Fin m, (Polynomial.rootMultiplicity (z t) (f t) : ℤ))
      ≤ (r : ℤ) * ((N : ℤ) - 1) + ((r : ℤ) - 1) * ((m : ℤ) - (r : ℤ)) := by
    have h := lemma_5_4_strong (k := ℂ) (m := m) (d := N - 1) f z hf hdeg hz
    have hcast : (((N - 1 : ℕ)) : ℤ) = (N : ℤ) - 1 := by
      have h1 : 1 ≤ N := hN
      omega
    simpa [r, hcast] using h
  have hlower : (m : ℤ) * (L : ℤ)
      ≤ ∑ t : Fin m, (Polynomial.rootMultiplicity (z t) (f t) : ℤ) := by
    have h1 : ∑ t : Fin m, (L : ℤ)
        ≤ ∑ t : Fin m, (Polynomial.rootMultiplicity (z t) (f t) : ℤ) := by
      refine Finset.sum_le_sum fun t _ => ?_
      exact_mod_cast hmult t
    simpa using h1
  have hrle : r ≤ m := by
    have h : Set.finrank ℂ (Set.range f) ≤ m := by
      simpa using finrank_range_le_card (R := ℂ) f
    exact h
  have hrspan : r ≤ F.natDegree + 1 :=
    MonomialSupport.finrank_polySpan_wEval_le F w' f (fun t => rfl)
  have hr1 : 1 ≤ r := by
    obtain ⟨t⟩ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    have hne : f t ≠ 0 := hf t
    have : Module.Finite ℂ (polySpan f) :=
      Module.Finite.span_of_finite ℂ (Set.finite_range f)
    have hle : Submodule.span ℂ {f t} ≤ polySpan f := by
      refine Submodule.span_le.mpr ?_
      rintro _ rfl
      exact Submodule.subset_span ⟨t, rfl⟩
    have hone : Module.finrank ℂ (Submodule.span ℂ {f t}) = 1 := finrank_span_singleton hne
    have hmono : Module.finrank ℂ (Submodule.span ℂ {f t}) ≤ Module.finrank ℂ (polySpan f) :=
      Submodule.finrank_mono hle
    omega

  have hend : (r : ℤ) * ((N : ℤ) - 1) + ((r : ℤ) - 1) * ((m : ℤ) - (r : ℤ)) < (m : ℤ) * (L : ℤ) :=
    endgame_int (p₀ := p₀) hp₀ hN hDlt hL_lower hm_le hmN hrspan hrle hr1
  omega

section JmixReduction

lemma nat_div_cast_sub_one_le (n m : ℕ) : (n : ℝ) / m - 1 ≤ (n / m : ℕ) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · simp [hm]
  · have hcast : ((n / m : ℕ) : ℝ) * (m : ℝ) + ((n % m : ℕ) : ℝ) = (n : ℝ) := by
      have h := Nat.div_add_mod n m
      have := congrArg (fun x : ℕ => (x : ℝ)) h
      push_cast at this
      linarith
    have h2 : ((n % m : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast Nat.mod_lt n hm
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hkey : (n : ℝ) / (m : ℝ) ≤ ((n / m : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hmpos]
      nlinarith [hcast, h2]
    linarith

noncomputable def inertPrimes (D : ℤ) (N : ℕ) (p₀ : ℝ) : Finset ℕ :=
  (((range (N + 1)).filter Nat.Prime).filter (fun p : ℕ => p₀ ≤ (p : ℝ))).filter
    (fun p : ℕ => kroneckerPrime D p = -1)

lemma mem_inertPrimes {D : ℤ} {N : ℕ} {p₀ : ℝ} {p : ℕ} :
    p ∈ inertPrimes D N p₀ ↔
      p ≤ N ∧ p.Prime ∧ p₀ ≤ (p : ℝ) ∧ kroneckerPrime D p = -1 := by
  simp [inertPrimes, and_assoc]

theorem inertSumGe_eq_sum_inertPrimes (D : ℤ) (N : ℕ) (p₀ : ℝ) :
    inertSumGe D p₀ N = ∑ p ∈ inertPrimes D N p₀, Real.log p / p := by
  unfold inertSumGe inertPrimes
  conv_rhs => rw [Finset.sum_filter]

lemma le_padicValNat_of_dvd {p k : ℕ} (hp : p.Prime) {M : ℤ} (hM : M ≠ 0)
    (h : (p : ℤ) ^ k ∣ M) : k ≤ padicValNat p M.natAbs := by
  have hnat : M.natAbs ≠ 0 := by simpa [Int.natAbs_eq_zero] using hM
  have hdvd : p ^ k ∣ M.natAbs := by
    rw [← Int.natCast_dvd]
    push_cast
    exact h
  exact (padicValNat_dvd_iff_le_of_ne_one hp.ne_one hnat).mp hdvd

theorem log_abs_bigM_ge {D : ℤ} {N L : ℕ} {p₀ : ℝ} (hp₀ : 2 < p₀) (_hN : 1 ≤ N)
    (Z : Fin N → ℤ√D) (hM : bigM D N L (Omega N p₀) Z ≠ 0)
    (hpadic : ∀ (p : ℕ), p.Prime → p ≠ 2 → p₀ ≤ (p : ℝ) →
      kroneckerPrime D p = -1 →
      (p : ℤ) ^ (2 * ∑ q : ↥(Omega N p₀), q.1.1 / p) ∣ bigM D N L (Omega N p₀) Z) :
    2 * rBareSum N p₀ * inertSumGe D p₀ N - 2 * (J N p₀ : ℝ) * ((N : ℝ) * Real.log 4)
      ≤ Real.log |(bigM D N L (Omega N p₀) Z : ℝ)| := by
  set M := bigM D N L (Omega N p₀) Z with hMdef
  have hM' : M ≠ 0 := hM
  have hmem : ∀ p ∈ inertPrimes D N p₀,
      p ≤ N ∧ p.Prime ∧ p₀ ≤ (p : ℝ) ∧ kroneckerPrime D p = -1 :=
    fun p hp => mem_inertPrimes.mp hp
  have hsub : inertPrimes D N p₀ ⊆ (range (N + 1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨h1, h2, -, -⟩ := hmem p hp
    simp [h2, h1]

  have hlog1 : ∑ p ∈ inertPrimes D N p₀,
      ((2 * ∑ q : ↥(Omega N p₀), q.1.1 / p : ℕ) : ℝ) * Real.log p
        ≤ Real.log |(M : ℝ)| := by
    refine le_trans (le_trans (Finset.sum_le_sum ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)) (log_product_prime_sum_le hM' N)
    · intro p hp
      obtain ⟨-, hpp, hp0, hkr⟩ := hmem p hp
      have hp2 : p ≠ 2 := by
        have : (2 : ℝ) < (p : ℝ) := lt_of_lt_of_le hp₀ hp0
        intro h; rw [h] at this; norm_num at this
      have hk : 2 * ∑ q : ↥(Omega N p₀), q.1.1 / p ≤ padicValNat p M.natAbs :=
        le_padicValNat_of_dvd hpp hM' (hpadic p hpp hp2 hp0 hkr)
      have hcast : ((2 * ∑ q : ↥(Omega N p₀), q.1.1 / p : ℕ) : ℝ)
          ≤ (padicValNat p M.natAbs : ℝ) := by exact_mod_cast hk
      have hlogp : (0 : ℝ) ≤ Real.log p :=
        Real.log_nonneg (by exact_mod_cast hpp.one_le)
      exact mul_le_mul_of_nonneg_right hcast hlogp
    · intro p hp _
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have h1 : (0 : ℝ) ≤ (padicValNat p M.natAbs : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_le)
      exact mul_nonneg h1 h2

  have hK : ∀ p ∈ inertPrimes D N p₀,
      rBareSum N p₀ / p - (J N p₀ : ℝ)
        ≤ ((∑ q : ↥(Omega N p₀), q.1.1 / p : ℕ) : ℝ) := by
    intro p hp
    have hpp : p.Prime := (hmem p hp).2.1
    have hp0 : p ≠ 0 := hpp.ne_zero
    have h1 : ∑ q : ↥(Omega N p₀), ((q.1.1 : ℝ) / p - 1)
        ≤ ((∑ q : ↥(Omega N p₀), q.1.1 / p : ℕ) : ℝ) := by
      calc ∑ q : ↥(Omega N p₀), ((q.1.1 : ℝ) / p - 1)
          ≤ ∑ q : ↥(Omega N p₀), ((q.1.1 / p : ℕ) : ℝ) :=
            Finset.sum_le_sum (fun q _ => nat_div_cast_sub_one_le _ _)
        _ = ((∑ q : ↥(Omega N p₀), q.1.1 / p : ℕ) : ℝ) := by push_cast; ring
    have hs : ∑ q : ↥(Omega N p₀), (q.1.1 : ℝ) = rBareSum N p₀ := by
      rw [rBareSum]
      exact Finset.sum_coe_sort (s := Omega N p₀) (f := fun q : ℕ × ℕ => (q.1 : ℝ))
    have hc : ∑ _q : ↥(Omega N p₀), (1 : ℝ) = (J N p₀ : ℝ) := by simp [J]
    have hdiv : ∑ q : ↥(Omega N p₀), ((q.1.1 : ℝ) / p) = rBareSum N p₀ / p := by
      rw [← Finset.sum_div, hs]
    have h2 : ∑ q : ↥(Omega N p₀), ((q.1.1 : ℝ) / p - 1)
        = rBareSum N p₀ / p - (J N p₀ : ℝ) := by
      rw [Finset.sum_sub_distrib, hdiv, hc]
    linarith [h1, h2]
  have hfloor : rBareSum N p₀ * (∑ p ∈ inertPrimes D N p₀, Real.log p / p)
      - (J N p₀ : ℝ) * (∑ p ∈ inertPrimes D N p₀, Real.log p)
      ≤ ∑ p ∈ inertPrimes D N p₀,
          ((∑ q : ↥(Omega N p₀), q.1.1 / p : ℕ) : ℝ) * Real.log p := by
    have hstep : ∑ p ∈ inertPrimes D N p₀,
        (rBareSum N p₀ / p - (J N p₀ : ℝ)) * Real.log p
        ≤ ∑ p ∈ inertPrimes D N p₀,
          ((∑ q : ↥(Omega N p₀), q.1.1 / p : ℕ) : ℝ) * Real.log p := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      have hpp : p.Prime := (hmem p hp).2.1
      have hlogp : (0 : ℝ) ≤ Real.log p :=
        Real.log_nonneg (by exact_mod_cast hpp.one_le)
      exact mul_le_mul_of_nonneg_right (hK p hp) hlogp
    have hsplit : ∑ p ∈ inertPrimes D N p₀,
        (rBareSum N p₀ / p - (J N p₀ : ℝ)) * Real.log p
        = rBareSum N p₀ * (∑ p ∈ inertPrimes D N p₀, Real.log p / p)
          - (J N p₀ : ℝ) * (∑ p ∈ inertPrimes D N p₀, Real.log p) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      have hpp : p.Prime := (hmem p hp).2.1
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      field_simp
    rwa [hsplit] at hstep

  have hTle : ∑ p ∈ inertPrimes D N p₀, Real.log p ≤ (N : ℝ) * Real.log 4 := by
    have h1 : ∑ p ∈ inertPrimes D N p₀, Real.log p
        ≤ ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
    have h2 : ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log p
        = primeSum (fun p => Real.log p) N := rfl
    linarith [h1, chebyshev_theta N]

  have hJnn : (0 : ℝ) ≤ (J N p₀ : ℝ) := Nat.cast_nonneg _
  have hlog2 : 2 * (∑ p ∈ inertPrimes D N p₀,
      ((∑ q : ↥(Omega N p₀), q.1.1 / p : ℕ) : ℝ) * Real.log p)
      = ∑ p ∈ inertPrimes D N p₀,
        ((2 * ∑ q : ↥(Omega N p₀), q.1.1 / p : ℕ) : ℝ) * Real.log p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    push_cast
    ring
  rw [inertSumGe_eq_sum_inertPrimes]
  rw [← hlog2] at hlog1
  nlinarith [hlog1, hfloor, hTle, hJnn]

lemma inertPrimes_subset (D : ℤ) (N : ℕ) (p₀ : ℝ) :
    inertPrimes D N p₀ ⊆ (range (N + 1)).filter Nat.Prime := by
  intro p hp
  obtain ⟨h1, h2, -, -⟩ := mem_inertPrimes.mp hp
  simp [h2, h1]

lemma inertSumGe_le_primeSum (D : ℤ) (N : ℕ) (p₀ : ℝ) :
    inertSumGe D p₀ N ≤ primeSum (fun p => Real.log p / p) N := by
  rw [inertSumGe_eq_sum_inertPrimes]
  have h1 : ∑ p ∈ inertPrimes D N p₀, Real.log p / p
      ≤ ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log p / p := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (inertPrimes_subset D N p₀) ?_
    intro p hp _
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_le)) (Nat.cast_nonneg _)
  have h2 : (∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log p / p)
      = primeSum (fun p => Real.log p / p) N := rfl
  linarith [h1]

lemma sum_fst_eq_rBareSum (N : ℕ) (p₀ : ℝ) :
    ∑ q : ↥(Omega N p₀), (q.1.1 : ℝ) = rBareSum N p₀ := by
  rw [rBareSum]
  exact Finset.sum_coe_sort (s := Omega N p₀) (f := fun q : ℕ × ℕ => (q.1 : ℝ))

theorem jmix_of_inputs {D : ℤ} {N L : ℕ} {p₀ : ℝ}
    (hD : Admissible D) (hN : 1 ≤ N) (hp₀ : 2 < p₀)
    (hL : 1 ≤ L) (_hL_lower : 2 * (N : ℝ) / p₀ ≤ (L : ℝ))
    (Z : Fin N → ℤ√D) (_hZ : Function.Injective Z) (hZb : SmallEvaluations D Z)
    (hM : bigM D N L (Omega N p₀) Z ≠ 0)
    (hpadic : ∀ (p : ℕ), p.Prime → p ≠ 2 → p₀ ≤ (p : ℝ) →
      kroneckerPrime D p = -1 →
      (p : ℤ) ^ (2 * ∑ q : ↥(Omega N p₀), q.1.1 / p) ∣ bigM D N L (Omega N p₀) Z)
    (hmertens : primeSum (fun p => Real.log p / p) N ≤ Real.log (4 * (N : ℝ))) :
    rSum N p₀ *
        (inertSumGe D p₀ N - 1 / 2 * Real.log (4 * (N : ℝ)) -
          1 / 4 * Real.log (absD D)) ≤
      (J N p₀ : ℝ) / 2 * Real.log (4 * (N : ℝ)) +
        (J N p₀ : ℝ) * (N : ℝ) * Real.log 4 +
        (J N p₀ : ℝ) / 2 * Real.log (2 * (N : ℝ) * (L : ℝ)) +
        (L : ℝ) * (J N p₀ : ℝ) * Real.log (N : ℝ) +
        ∑ q : ↥(Omega N p₀), ((q.1.2 : ℝ) - 1 / 2) *
          (1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D)) := by
  set L4 : ℝ := 1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D) with hL4
  set Sr : ℝ := ∑ q : ↥(Omega N p₀), (q.1.1 : ℝ) with hSr
  set Ss : ℝ := ∑ q : ↥(Omega N p₀), (q.1.2 : ℝ) with hSs
  set Jc : ℝ := (J N p₀ : ℝ) with hJc
  set S : ℝ := inertSumGe D p₀ N with hSdef
  set A2 : ℝ := ∑ q : ↥(Omega N p₀),
    (((q.1.1 + q.1.2 : ℕ) : ℝ)) * (Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D)) with hA2
  have hp₀1 : 1 ≤ p₀ := le_of_lt (lt_trans (by norm_num) hp₀)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hcard : (((Omega N p₀).card : ℕ) : ℝ) = Jc := by rw [hJc, J]

  have hΩ : ∀ q ∈ Omega N p₀, q.1 + q.2 < N :=
    fun q hq => Omega_mem_totalDegree hp₀1 hq
  have hArch0 := archimedean hD hN hL (Omega N p₀) Z hZb hΩ

  have hLow0 := log_abs_bigM_ge (D := D) (N := N) (L := L) (p₀ := p₀) hp₀ hN Z hM hpadic

  have hmert : S ≤ Real.log (4 * (N : ℝ)) := by
    rw [hSdef]
    linarith [inertSumGe_le_primeSum D N p₀, hmertens]

  have hArch : Real.log |(bigM D N L (Omega N p₀) Z : ℝ)| ≤
      Jc * Real.log (2 * (N : ℝ) * (L : ℝ)) + 2 * (L : ℝ) * Jc * Real.log (N : ℝ) + A2 := by
    have h := hArch0
    rw [hcard, ← hA2] at h
    simpa using h
  have hLow : 2 * Sr * S - 2 * Jc * ((N : ℝ) * Real.log 4)
      ≤ Real.log |(bigM D N L (Omega N p₀) Z : ℝ)| := by
    have h := hLow0
    rw [← sum_fst_eq_rBareSum, ← hSr, ← hSdef, ← hJc] at h
    simpa using h

  have hsumAdd : ∑ q : ↥(Omega N p₀), (((q.1.1 + q.1.2 : ℕ) : ℝ)) = Sr + Ss := by
    have hstep : ∀ q : ↥(Omega N p₀),
        (((q.1.1 + q.1.2 : ℕ) : ℝ)) = (q.1.1 : ℝ) + (q.1.2 : ℝ) := by
      intro q; push_cast; ring
    rw [Finset.sum_congr rfl (fun q _ => hstep q), Finset.sum_add_distrib, ← hSr, ← hSs]
  have hA2eq : A2 = 2 * (Sr + Ss) * L4 := by
    have hstep : ∀ q : ↥(Omega N p₀),
        (((q.1.1 + q.1.2 : ℕ) : ℝ)) *
            (Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D))
          = 2 * ((((q.1.1 + q.1.2 : ℕ) : ℝ)) * L4) := by
      intro q; rw [hL4]; ring
    calc A2 = ∑ q : ↥(Omega N p₀), (((q.1.1 + q.1.2 : ℕ) : ℝ)) *
            (Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D)) := hA2
      _ = ∑ q : ↥(Omega N p₀), 2 * ((((q.1.1 + q.1.2 : ℕ) : ℝ)) * L4) :=
            Finset.sum_congr rfl (fun q _ => hstep q)
      _ = 2 * ∑ q : ↥(Omega N p₀), ((((q.1.1 + q.1.2 : ℕ) : ℝ)) * L4) := by
            rw [Finset.mul_sum]
      _ = 2 * ((∑ q : ↥(Omega N p₀), (((q.1.1 + q.1.2 : ℕ) : ℝ))) * L4) := by
            rw [Finset.sum_mul]
      _ = 2 * ((Sr + Ss) * L4) := by rw [hsumAdd]
      _ = 2 * (Sr + Ss) * L4 := by ring

  have hhalf : ∑ _q : ↥(Omega N p₀), (1 / 2 : ℝ) = Jc / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hJc, J]
    simp
    ring
  have hrSum : rSum N p₀ = Sr + Jc / 2 := by
    have hcoe : rSum N p₀ = ∑ q : ↥(Omega N p₀), ((q.1.1 : ℝ) + 1 / 2) := by
      rw [rSum]
      exact (Finset.sum_coe_sort (s := Omega N p₀)
        (f := fun q : ℕ × ℕ => (q.1 : ℝ) + 1 / 2)).symm
    rw [hcoe, Finset.sum_add_distrib, ← hSr, hhalf]

  have hsSum : ∑ q : ↥(Omega N p₀), ((q.1.2 : ℝ) - 1 / 2) * L4 = Ss * L4 - Jc / 2 * L4 := by
    have hsub : ∑ q : ↥(Omega N p₀), ((q.1.2 : ℝ) - 1 / 2) = Ss - Jc / 2 := by
      rw [Finset.sum_sub_distrib, ← hSs, hhalf]
    calc ∑ q : ↥(Omega N p₀), ((q.1.2 : ℝ) - 1 / 2) * L4
        = (∑ q : ↥(Omega N p₀), ((q.1.2 : ℝ) - 1 / 2)) * L4 := by rw [Finset.sum_mul]
      _ = (Ss - Jc / 2) * L4 := by rw [hsub]
      _ = Ss * L4 - Jc / 2 * L4 := by ring

  have h1 : Sr * S ≤ Jc / 2 * Real.log (2 * (N : ℝ) * (L : ℝ)) +
      (L : ℝ) * Jc * Real.log (N : ℝ) + (Sr + Ss) * L4 + Jc * ((N : ℝ) * Real.log 4) := by
    rw [hA2eq] at hArch
    linarith [hArch, hLow]
  have h2 : Jc / 2 * S ≤ Jc / 2 * Real.log (4 * (N : ℝ)) := by
    refine mul_le_mul_of_nonneg_left hmert ?_
    rw [hJc]; positivity
  have hgoal : rSum N p₀ * (inertSumGe D p₀ N - 1 / 2 * Real.log (4 * (N : ℝ)) -
      1 / 4 * Real.log (absD D)) = (Sr + Jc / 2) * (S - L4) := by
    rw [hL4, hSdef, hrSum]
    ring
  rw [hgoal, hsSum]
  have hmain : Sr * S - Sr * L4 + Jc / 2 * S - Jc / 2 * L4
      ≤ Jc / 2 * Real.log (4 * (N : ℝ)) + Jc * ((N : ℝ) * Real.log 4) +
        Jc / 2 * Real.log (2 * (N : ℝ) * (L : ℝ)) + (L : ℝ) * Jc * Real.log (N : ℝ) +
        (Ss * L4 - Jc / 2 * L4) := by
    linarith [h1, h2]
  linarith [hmain]

end JmixReduction

end Parameters

noncomputable def auxiliaryBound (D : ℤ) (N L : ℕ) (p₀ : ℝ) : ℝ :=
  1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D) +
    Real.log p₀ + mfun p₀ +
    3 * (1 + (p₀ + 1) / (N : ℝ)) ^ 2 *
      (1 / 2 * Real.log (4 * (N : ℝ)) +
        1 / 2 * Real.log (2 * (N : ℝ) * (L : ℝ)) +
        (N : ℝ) * Real.log 4 + (L : ℝ) * Real.log (N : ℝ)) / (N : ℝ) +
    (1 + 3 / (N : ℝ)) *
      (1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D)) / p₀

lemma prime_log_div_nonneg {p : ℕ} (hp : p.Prime) : (0 : ℝ) ≤ Real.log p / p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (Nat.cast_nonneg _)

lemma primeSum_log_div_nonneg (N : ℕ) : (0 : ℝ) ≤ primeSum (fun p => Real.log p / p) N := by
  refine Finset.sum_nonneg (fun p hp => ?_)
  exact prime_log_div_nonneg (Finset.mem_filter.mp hp).2

lemma log_add_mfun_nonneg (x : ℝ) : 0 ≤ Real.log x + mfun x := by
  have h := primeSum_log_div_nonneg ⌊x⌋₊
  simp only [mfun]
  linarith

set_option maxHeartbeats 1200000 in
theorem siegel_char_est_of_inputs {D : ℤ} {N L : ℕ} {p₀ : ℝ}
    (hD : Admissible D) (hN : 1 ≤ N) (hp₀ : 2 < p₀)
    (hL : 1 ≤ L) (hL_lower : 2 * (N : ℝ) / p₀ ≤ (L : ℝ))
    (Z : Fin N → ℤ√D) (hZ : Function.Injective Z) (hZb : SmallEvaluations D Z)
    (hM : bigM D N L (Omega N p₀) Z ≠ 0)
    (hpadic : ∀ (p : ℕ), p.Prime → p ≠ 2 → p₀ ≤ (p : ℝ) →
      kroneckerPrime D p = -1 →
      (p : ℤ) ^ (2 * ∑ q : ↥(Omega N p₀), q.1.1 / p) ∣ bigM D N L (Omega N p₀) Z)
    (hmertens : primeSum (fun p => Real.log p / p) N ≤ Real.log (4 * (N : ℝ)))
    (hJ : (J N p₀ : ℝ) ≤ ((N : ℝ) + p₀ + 1) ^ 2 / (2 * p₀))
    (hR : (N : ℝ) ^ 3 / (6 * p₀) ≤ rSum N p₀)
    (hSs : sSum N p₀ ≤ (N : ℝ) ^ 3 / (6 * p₀ ^ 2) + (N : ℝ) ^ 2 / (2 * p₀ ^ 2)) :
    inertSum D N ≤ auxiliaryBound D N L p₀ := by
  have hp₀' : (0 : ℝ) < p₀ := lt_trans (by norm_num) hp₀
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hD3 : (3 : ℝ) ≤ absD D := three_le_absD hD
  have hlog4N : 0 ≤ Real.log (4 * (N : ℝ)) := Real.log_nonneg (by nlinarith)
  have hlogD : 0 ≤ Real.log (absD D) := Real.log_nonneg (by linarith)
  have hlog2NL : 0 ≤ Real.log (2 * (N : ℝ) * (L : ℝ)) := Real.log_nonneg (by nlinarith)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  set L4 : ℝ := 1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D) with hL4
  set R : ℝ := rSum N p₀ with hRdef
  set Jc : ℝ := (J N p₀ : ℝ) with hJc
  set A : ℝ := 1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (2 * (N : ℝ) * (L : ℝ)) +
    (N : ℝ) * Real.log 4 + (L : ℝ) * Real.log (N : ℝ) with hA
  set S : ℝ := inertSumGe D p₀ N with hS
  set Ssm : ℝ := sSum N p₀ with hSsm
  have hL4nn : 0 ≤ L4 := by rw [hL4]; linarith
  have hAnn : 0 ≤ A := by rw [hA]; nlinarith
  have hRpos : 0 < R := by
    have hK : 0 < (N : ℝ) ^ 3 / (6 * p₀) := by positivity
    rw [hRdef]; linarith
  have hcoef : 0 ≤ 6 * p₀ / (N : ℝ) ^ 3 := by positivity

  have hjS : ∑ q : ↥(Omega N p₀), ((q.1.2 : ℝ) - 1 / 2) = Ssm := by
    rw [hSsm, sSum]
    exact Finset.sum_coe_sort (s := Omega N p₀) (f := fun q : ℕ × ℕ => (q.2 : ℝ) - 1 / 2)
  have hmix0 : R * (S - L4) ≤ Jc * A + Ssm * L4 := by
    have hj := jmix_of_inputs hD hN hp₀ hL hL_lower Z hZ hZb hM hpadic hmertens
    have h1 : rSum N p₀ * (inertSumGe D p₀ N - 1 / 2 * Real.log (4 * (N : ℝ)) -
        1 / 4 * Real.log (absD D)) = R * (S - L4) := by
      rw [hL4, hS, hRdef]; ring
    have hs1 : ∑ q : ↥(Omega N p₀), ((q.1.2 : ℝ) - 1 / 2) *
        (1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D)) = Ssm * L4 := by
      rw [hL4, ← Finset.sum_mul, hjS]
    have h2 : (J N p₀ : ℝ) / 2 * Real.log (4 * (N : ℝ)) + (J N p₀ : ℝ) * (N : ℝ) * Real.log 4 +
        (J N p₀ : ℝ) / 2 * Real.log (2 * (N : ℝ) * (L : ℝ)) + (L : ℝ) * (J N p₀ : ℝ) * Real.log (N : ℝ) +
        ∑ q : ↥(Omega N p₀), ((q.1.2 : ℝ) - 1 / 2) *
          (1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D)) = Jc * A + Ssm * L4 := by
      rw [hs1, hA, hJc]; ring
    rw [h1, h2] at hj
    exact hj

  have hmix : (6 * p₀ / (N : ℝ) ^ 3) * (Jc * A + Ssm * L4) ≤
      3 * (1 + (p₀ + 1) / (N : ℝ)) ^ 2 * A / (N : ℝ) + (1 + 3 / (N : ℝ)) * L4 / p₀ := by
    have hb1 : Jc * A ≤ ((N : ℝ) + p₀ + 1) ^ 2 / (2 * p₀) * A :=
      mul_le_mul_of_nonneg_right hJ hAnn
    have hb2 : Ssm * L4 ≤ ((N : ℝ) ^ 3 / (6 * p₀ ^ 2) + (N : ℝ) ^ 2 / (2 * p₀ ^ 2)) * L4 :=
      mul_le_mul_of_nonneg_right hSs hL4nn
    have hkey : Jc * A + Ssm * L4 ≤ ((N : ℝ) + p₀ + 1) ^ 2 / (2 * p₀) * A +
        ((N : ℝ) ^ 3 / (6 * p₀ ^ 2) + (N : ℝ) ^ 2 / (2 * p₀ ^ 2)) * L4 := by linarith
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have hpne : p₀ ≠ 0 := ne_of_gt hp₀'
    have hcalc : (6 * p₀ / (N : ℝ) ^ 3) * (((N : ℝ) + p₀ + 1) ^ 2 / (2 * p₀) * A +
            ((N : ℝ) ^ 3 / (6 * p₀ ^ 2) + (N : ℝ) ^ 2 / (2 * p₀ ^ 2)) * L4)
        = 3 * (1 + (p₀ + 1) / (N : ℝ)) ^ 2 * A / (N : ℝ) + (1 + 3 / (N : ℝ)) * L4 / p₀ := by
      field_simp
      ring
    exact le_trans (mul_le_mul_of_nonneg_left hkey hcoef) (le_of_eq hcalc)

  have hdiv : S - L4 ≤ (Jc * A + Ssm * L4) / R := by
    rw [le_div_iff₀ hRpos, mul_comm]
    exact hmix0

  have hsmall : inertSum D N ≤ S + (Real.log p₀ + mfun p₀) := by
    have h := inertSum_le_inertSumGe_add (D := D) (N := N) (p₀ := p₀)
    simpa only [add_comm] using h
  have hml : 0 ≤ Real.log p₀ + mfun p₀ := log_add_mfun_nonneg p₀
  have haux : auxiliaryBound D N L p₀ = L4 + (Real.log p₀ + mfun p₀) +
      3 * (1 + (p₀ + 1) / (N : ℝ)) ^ 2 * A / (N : ℝ) + (1 + 3 / (N : ℝ)) * L4 / p₀ := by
    rw [auxiliaryBound, hL4, hA]
    ring
  have hnonneg1 : 0 ≤ 3 * (1 + (p₀ + 1) / (N : ℝ)) ^ 2 * A / (N : ℝ) := by
    have h1 : 0 ≤ 3 * (1 + (p₀ + 1) / (N : ℝ)) ^ 2 := by positivity
    exact div_nonneg (mul_nonneg h1 hAnn) (le_of_lt hNpos)
  have hnonneg2 : 0 ≤ (1 + 3 / (N : ℝ)) * L4 / p₀ := by
    have h1 : 0 ≤ 1 + 3 / (N : ℝ) := by positivity
    exact div_nonneg (mul_nonneg h1 hL4nn) (le_of_lt hp₀')
  rw [haux]
  by_cases hpos : 0 ≤ Jc * A + Ssm * L4
  · have hcoefR : 1 ≤ (6 * p₀ / (N : ℝ) ^ 3) * R := by
      have h1 : (6 * p₀ / (N : ℝ) ^ 3) * ((N : ℝ) ^ 3 / (6 * p₀)) = 1 := by
        have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
        have hpne : p₀ ≠ 0 := ne_of_gt hp₀'
        field_simp
      nlinarith [hR, hcoef, h1]
    have hle : (Jc * A + Ssm * L4) / R ≤ (6 * p₀ / (N : ℝ) ^ 3) * (Jc * A + Ssm * L4) := by
      rw [div_le_iff₀ hRpos]
      nlinarith [hcoefR, hpos]
    have hbound : S ≤ L4 + (6 * p₀ / (N : ℝ) ^ 3) * (Jc * A + Ssm * L4) := by
      linarith [hdiv, hle]
    linarith [hsmall, hbound, hmix, hml]
  · have hneg : Jc * A + Ssm * L4 ≤ 0 := le_of_lt (not_le.mp hpos)
    have hle0 : (Jc * A + Ssm * L4) / R ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hneg (le_of_lt hRpos)
    have hSle : S ≤ L4 := by linarith [hdiv, hle0]
    linarith [hsmall, hSle, hml, hnonneg1, hnonneg2]

theorem siegel_char_est {D : ℤ} (hD : Admissible D)
    {N L : ℕ} (hN : 1 ≤ N) {p₀ : ℝ} (hp₀ : 2 < p₀)
    (hL : 1 ≤ L) (hL_lower : 2 * (N : ℝ) / p₀ ≤ (L : ℝ))
    (Z : Fin N → ℤ√D) (hZ : Function.Injective Z) (hZb : SmallEvaluations D Z) :
    inertSum D N ≤ auxiliaryBound D N L p₀ := by
  have hp₀1 : 1 ≤ p₀ := le_of_lt (lt_trans (by norm_num) hp₀)
  obtain ⟨-, hJ, hR, hSs⟩ := lemma_5_3 hN hp₀1
  exact siegel_char_est_of_inputs hD hN hp₀ hL hL_lower Z hZ hZb
    (proposition_5_5 D N L p₀ hD hN hp₀1 hL hL_lower Z hZ)
    (fun p hpp hp2 hp0 hkr => padic_divisibility D N L p₀ hD hp₀1 Z hpp hp2 hp0 hkr)
    (mertens_upper hN) hJ hR hSs

noncomputable def Aparam (t : ℝ) : ℝ :=
  3 * (1 + (13 * t + 2) / (2 * Real.exp t)) ^ 2 *
    (Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * Real.exp t))

noncomputable def Bparam (s t : ℝ) : ℝ :=
  (1 + 3 / Real.exp t) *
    (1 / 13 + (2 * Real.log s + 4 * Real.log 2) / (26 * t))

noncomputable def p₀Chosen (N : ℕ) : ℝ := (13 / 2 : ℝ) * Real.log N

noncomputable def LChosen (N : ℕ) : ℕ := ⌈2 * (N : ℝ) / p₀Chosen N⌉₊

noncomputable def explicitRemainder (D : ℤ) (N : ℕ) : ℝ :=
  let t := Real.log (N : ℝ)
  Real.log 13 + Aparam t + Bparam (Real.sqrt (absD D)) t + mfun (13 * t / 2)

noncomputable def mainBound (D : ℤ) (N : ℕ) : ℝ :=
  1 / 2 * Real.log (N : ℝ) + 1 / 4 * Real.log (absD D) +
    Real.log (Real.log (N : ℝ)) + explicitRemainder D N

theorem p₀Chosen_gt_two {N : ℕ} (hN : 2 ≤ N) : 2 < p₀Chosen N := by
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN'
  have h2 : (4 / 13 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  unfold p₀Chosen
  linarith

theorem LChosen_pos {N : ℕ} (hN : 2 ≤ N) : 1 ≤ LChosen N := by
  have h2 : 2 < p₀Chosen N := p₀Chosen_gt_two hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  unfold LChosen
  exact Nat.one_le_ceil_iff.mpr (by positivity)

theorem LChosen_lower {N : ℕ} (_hN : 2 ≤ N) :
    2 * (N : ℝ) / p₀Chosen N ≤ (LChosen N : ℝ) := by
  unfold LChosen
  exact Nat.le_ceil _

theorem LChosen_upper {N : ℕ} (hN : 2 ≤ N) :
    (LChosen N : ℝ) ≤ 2 * (N : ℝ) / p₀Chosen N + 1 := by
  have h2 : 2 < p₀Chosen N := p₀Chosen_gt_two hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hnn : (0 : ℝ) ≤ 2 * (N : ℝ) / p₀Chosen N := by positivity
  unfold LChosen
  have := Nat.ceil_lt_add_one hnn
  linarith

theorem two_LChosen_le {N : ℕ} (hN : 2 ≤ N) : 2 * LChosen N ≤ N := by
  have hlog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  suffices h : 2 * (N : ℝ) / p₀Chosen N ≤ ((N / 2 : ℕ) : ℝ) by
    have hL : LChosen N ≤ N / 2 := by
      rw [LChosen]
      exact Nat.ceil_le.mpr h
    rw [Nat.mul_comm 2, ← Nat.le_div_iff_mul_le (show 0 < 2 by norm_num)]
    exact hL
  rcases lt_or_ge N 4 with h4 | h4
  · interval_cases N
    · have hden : (4 : ℝ) < (13 / 2) * Real.log 2 := by nlinarith
      have h1 : (2 : ℝ) * 2 / ((13 / 2) * Real.log 2) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      simpa [p₀Chosen] using h1
    · have h3 : (1 : ℝ) < Real.log 3 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        exact Real.exp_one_lt_three
      have hden : (6 : ℝ) < (13 / 2) * Real.log 3 := by nlinarith
      have h1 : (2 : ℝ) * 3 / ((13 / 2) * Real.log 3) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      simpa [p₀Chosen] using h1
  · have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h4
    have hlogN : 2 * Real.log 2 ≤ Real.log (N : ℝ) := by
      have h1 : Real.log 4 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN4
      have h2 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      rwa [h2] at h1
    have hdiv : ((N : ℝ) - 1) / 2 ≤ ((N / 2 : ℕ) : ℝ) := by
      have h := Nat.div_add_mod N 2
      have hmod : ((N % 2 : ℕ) : ℝ) ≤ 1 := by
        have h2 : N % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have h3 : (N % 2 : ℕ) ≤ 1 := by omega
        exact_mod_cast h3
      have hcast : ((N / 2 : ℕ) : ℝ) * 2 + ((N % 2 : ℕ) : ℝ) = (N : ℝ) := by
        have := congrArg (fun x : ℕ => (x : ℝ)) h
        push_cast at this
        linarith
      linarith
    have hkey : 2 * (N : ℝ) / p₀Chosen N ≤ ((N : ℝ) - 1) / 2 := by
      rw [p₀Chosen]
      rw [div_le_iff₀ (by nlinarith)]
      nlinarith
    linarith

theorem auxiliaryBound_le_mainBound {D : ℤ} (hD : Admissible D)
    {N : ℕ} (hND : Real.sqrt (absD D) ≤ (N : ℝ)) :
    auxiliaryBound D N (LChosen N) (p₀Chosen N) ≤ mainBound D N := by
  have hN2 : 2 ≤ N := two_le_N D N hD hND
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hN1 : (1 : ℝ) < (N : ℝ) := by linarith
  set t := Real.log (N : ℝ) with ht
  have htpos : 0 < t := Real.log_pos hN1
  have htne : t ≠ 0 := ne_of_gt htpos
  have hexp : Real.exp t = (N : ℝ) := by
    rw [ht]; exact Real.exp_log hNpos
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h, Real.log_pow]; norm_num
  have hlog4N : Real.log (4 * (N : ℝ)) = Real.log 4 + t := by
    rw [Real.log_mul (by norm_num) hNne, ht]
  have hp0eq : p₀Chosen N = 13 * t / 2 := by
    rw [p₀Chosen, ← ht]; ring
  have hlogp0 : Real.log (p₀Chosen N) = Real.log 13 + Real.log t - Real.log 2 := by
    rw [hp0eq, Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by norm_num) htne]
  have hlogsqrt : Real.log (Real.sqrt (absD D)) = Real.log (absD D) / 2 :=
    Real.log_sqrt (abs_nonneg (D : ℝ))
  have hlogD : Real.log (absD D) = 2 * Real.log (Real.sqrt (absD D)) := by
    rw [hlogsqrt]; ring
  have hL1 : (1 : ℝ) ≤ (LChosen N : ℝ) := by exact_mod_cast LChosen_pos hN2
  have hLposR : (0 : ℝ) < (LChosen N : ℝ) := by linarith
  have h2L : 2 * (LChosen N : ℝ) ≤ (N : ℝ) := by exact_mod_cast two_LChosen_le hN2

  have h1 : 1 / 2 * Real.log (4 * (N : ℝ)) + Real.log (p₀Chosen N)
      = 1 / 2 * t + (Real.log 13 + Real.log t) := by
    rw [hlog4N, hlogp0, hlog4]; ring

  have h2 : mfun (p₀Chosen N) = mfun (13 * t / 2) := by rw [hp0eq]

  have hB : (1 + 3 / (N : ℝ)) *
        (1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D)) /
          (p₀Chosen N) = Bparam (Real.sqrt (absD D)) t := by
    have hinner : (1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D)) /
          (p₀Chosen N)
        = 1 / 13 + (2 * Real.log (Real.sqrt (absD D)) + 4 * Real.log 2) /
            (26 * t) := by
      rw [hlog4N, hlog4, hp0eq, hlogD]
      field_simp
      ring
    rw [mul_div_assoc, hinner, Bparam, ← hexp]

  have hlog2NL : Real.log (2 * (N : ℝ) * (LChosen N : ℝ)) ≤ 2 * t := by
    have hpos : (0 : ℝ) < 2 * (N : ℝ) * (LChosen N : ℝ) := by positivity
    have hle : 2 * (N : ℝ) * (LChosen N : ℝ) ≤ (N : ℝ) * (N : ℝ) := by nlinarith
    calc Real.log (2 * (N : ℝ) * (LChosen N : ℝ))
        ≤ Real.log ((N : ℝ) * (N : ℝ)) := Real.log_le_log hpos hle
      _ = 2 * t := by rw [Real.log_mul hNne hNne, ← ht]; ring
  have hLt : (LChosen N : ℝ) * t ≤ 4 * (N : ℝ) / 13 + t := by
    have hup : (LChosen N : ℝ) ≤ 2 * (N : ℝ) / p₀Chosen N + 1 :=
      LChosen_upper hN2
    have step1 : (LChosen N : ℝ) * t ≤ (2 * (N : ℝ) / p₀Chosen N + 1) * t :=
      mul_le_mul_of_nonneg_right hup (le_of_lt htpos)
    have step2 : (2 * (N : ℝ) / p₀Chosen N + 1) * t = 4 * (N : ℝ) / 13 + t := by
      rw [hp0eq]; field_simp; ring
    linarith [step1, step2]
  have hlogN : Real.log (N : ℝ) = t := ht.symm
  have hS : 1 / 2 * Real.log (4 * (N : ℝ)) +
        1 / 2 * Real.log (2 * (N : ℝ) * (LChosen N : ℝ)) +
        (N : ℝ) * Real.log 4 + (LChosen N : ℝ) * Real.log (N : ℝ)
      ≤ (N : ℝ) * (Real.log 4 + 4 / 13) + (Real.log 4 + 5 * t) / 2 := by
    rw [hlog4N, hlogN]
    nlinarith [hlog2NL, hLt]
  have hbr : (1 / 2 * Real.log (4 * (N : ℝ)) +
        1 / 2 * Real.log (2 * (N : ℝ) * (LChosen N : ℝ)) +
        (N : ℝ) * Real.log 4 + (LChosen N : ℝ) * Real.log (N : ℝ)) / (N : ℝ)
      ≤ Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * Real.exp t) := by
    have hgoal : Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * Real.exp t)
        = Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * (N : ℝ)) := by
      rw [hexp]
    have hkey : (Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * (N : ℝ))) *
          (N : ℝ) = (N : ℝ) * (Real.log 4 + 4 / 13) + (Real.log 4 + 5 * t) / 2 := by
      field_simp
    rw [hgoal, div_le_iff₀ hNpos, hkey]
    exact hS
  have hcoef : (0 : ℝ) ≤ 3 * (1 + (p₀Chosen N + 1) / (N : ℝ)) ^ 2 := by positivity
  have hAcorr : 3 * (1 + (p₀Chosen N + 1) / (N : ℝ)) ^ 2 *
        (1 / 2 * Real.log (4 * (N : ℝ)) +
          1 / 2 * Real.log (2 * (N : ℝ) * (LChosen N : ℝ)) +
          (N : ℝ) * Real.log 4 + (LChosen N : ℝ) * Real.log (N : ℝ)) / (N : ℝ)
      ≤ Aparam t := by
    have hmul : 3 * (1 + (p₀Chosen N + 1) / (N : ℝ)) ^ 2 *
          ((1 / 2 * Real.log (4 * (N : ℝ)) +
            1 / 2 * Real.log (2 * (N : ℝ) * (LChosen N : ℝ)) +
            (N : ℝ) * Real.log 4 + (LChosen N : ℝ) * Real.log (N : ℝ)) / (N : ℝ))
        ≤ 3 * (1 + (p₀Chosen N + 1) / (N : ℝ)) ^ 2 *
          (Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * Real.exp t)) :=
      mul_le_mul_of_nonneg_left hbr hcoef
    have hp0div : (p₀Chosen N + 1) / (N : ℝ) = (13 * t + 2) / (2 * Real.exp t) := by
      rw [hp0eq, ← hexp]
      field_simp
    have hcoefeq : 3 * (1 + (p₀Chosen N + 1) / (N : ℝ)) ^ 2
        = 3 * (1 + (13 * t + 2) / (2 * Real.exp t)) ^ 2 := by rw [hp0div]
    calc 3 * (1 + (p₀Chosen N + 1) / (N : ℝ)) ^ 2 *
          (1 / 2 * Real.log (4 * (N : ℝ)) +
            1 / 2 * Real.log (2 * (N : ℝ) * (LChosen N : ℝ)) +
            (N : ℝ) * Real.log 4 + (LChosen N : ℝ) * Real.log (N : ℝ)) / (N : ℝ)
        = 3 * (1 + (p₀Chosen N + 1) / (N : ℝ)) ^ 2 *
          ((1 / 2 * Real.log (4 * (N : ℝ)) +
            1 / 2 * Real.log (2 * (N : ℝ) * (LChosen N : ℝ)) +
            (N : ℝ) * Real.log 4 + (LChosen N : ℝ) * Real.log (N : ℝ)) / (N : ℝ)) := by
          ring
      _ ≤ _ := hmul
      _ = Aparam t := by rw [hcoefeq, Aparam]

  have hmain : mainBound D N = 1 / 2 * t + 1 / 4 * Real.log (absD D) +
      Real.log t + (Real.log 13 + Aparam t + Bparam (Real.sqrt (absD D)) t +
        mfun (13 * t / 2)) := by
    simp only [mainBound, explicitRemainder]
    rw [← ht]
  rw [hmain, auxiliaryBound]
  linarith [h1, h2, hB, hAcorr]

theorem norm_embC_le_sizeO (D : ℤ) (A : ℤ√D) : ‖embC D A‖ ≤ sizeO D A := by
  rw [embC]
  split_ifs with hD
  · have hs : 0 ≤ Real.sqrt (absD D) := Real.sqrt_nonneg _
    rw [Complex.norm_real, Real.norm_eq_abs, sizeO]
    calc |(A.re : ℝ) + (A.im : ℝ) * Real.sqrt (absD D)|
        ≤ |(A.re : ℝ)| + |(A.im : ℝ) * Real.sqrt (absD D)| := abs_add_le _ _
      _ = |(A.re : ℝ)| + |(A.im : ℝ)| * Real.sqrt (absD D) := by
          rw [abs_mul, abs_of_nonneg hs]
  · have hs : 0 ≤ Real.sqrt (absD D) := Real.sqrt_nonneg _
    rw [sizeO]
    refine le_trans (norm_add_le _ _) ?_
    simp [Complex.norm_intCast, abs_of_nonneg hs]

theorem sizeO_star (D : ℤ) (A : ℤ√D) : sizeO D (star A) = sizeO D A := by
  simp [sizeO, Zsqrtd.re_star, Zsqrtd.im_star]

theorem smallEvaluations_of_sizeO (D : ℤ) {N : ℕ} {Z : Fin N → ℤ√D}
    (h : ∀ i, sizeO D (Z i) ≤ evalBound D N) : SmallEvaluations D Z := by
  intro i
  have h1 : ‖embC D (star (Z i))‖ ≤ sizeO D (star (Z i)) := norm_embC_le_sizeO D _
  rw [sizeO_star] at h1
  exact ⟨le_trans (norm_embC_le_sizeO D (Z i)) (h i), le_trans h1 (h i)⟩

theorem theorem_5_2 {D : ℤ} (hD : Admissible D)
    {N : ℕ} (hND : Real.sqrt (absD D) ≤ (N : ℝ)) :
    inertSum D N ≤ mainBound D N := by
  have hN2 : 2 ≤ N := two_le_N D N hD hND
  have hN : 1 ≤ N := le_trans (by norm_num) hN2
  obtain ⟨S, hScard, hSsize⟩ := exists_small_set D N hD hN
  let e : Fin N ≃ ↥S := (S.equivFinOfCardEq hScard).symm
  let Z : Fin N → ℤ√D := fun i => (e i).1
  have hZ : Function.Injective Z := fun i j hij => e.injective (Subtype.ext hij)
  have hZb : SmallEvaluations D Z :=
    smallEvaluations_of_sizeO D (fun i => hSsize (Z i) (e i).2)
  exact le_trans
    (siegel_char_est hD hN (p₀Chosen_gt_two hN2) (LChosen_pos hN2)
      (LChosen_lower hN2) Z hZ hZb)
    (auxiliaryBound_le_mainBound hD hND)

theorem explicitRemainder_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℤ) (N : ℕ), Admissible D →
      Real.sqrt (absD D) ≤ (N : ℝ) → explicitRemainder D N ≤ C := by
  refine ⟨Real.log 13 + (3 * (1 + 13 / 2) ^ 2 * (3 + 4 / 13 + (3 / 4 + 5 / 2)) + 10 / 13 + 3),
    ?_, ?_⟩
  · have h13 : (0 : ℝ) ≤ Real.log 13 := Real.log_nonneg (by norm_num)
    nlinarith
  intro D N hD hND
  have hN2 : 2 ≤ N := two_le_N D N hD hND
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1 : (1 : ℝ) < (N : ℝ) := by linarith
  set t := Real.log (N : ℝ) with htdef
  have hexp : Real.exp t = (N : ℝ) := by rw [htdef]; exact Real.exp_log hNpos
  have htpos : 0 < t := by rw [htdef]; exact Real.log_pos hN1
  have htlb : Real.log 2 ≤ t := by
    rw [htdef]; exact Real.log_le_log (by norm_num) hN2R
  have htub : t ≤ (N : ℝ) - 1 := by
    rw [htdef]; exact Real.log_le_sub_one_of_pos hNpos
  have hlog4ub : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have hlog4nn : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)

  have hA : Aparam t ≤ 3 * (1 + 13 / 2) ^ 2 * (3 + 4 / 13 + (3 / 4 + 5 / 2)) := by
    have harg_nn : (0 : ℝ) ≤ (13 * t + 2) / (2 * Real.exp t) := by
      apply div_nonneg _ (by positivity)
      linarith
    have harg : (13 * t + 2) / (2 * Real.exp t) ≤ 13 / 2 := by
      rw [hexp, div_le_iff₀ (by linarith)]
      nlinarith
    have hfac_nn : (0 : ℝ) ≤ Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * Real.exp t) := by
      have : (0 : ℝ) ≤ (Real.log 4 + 5 * t) / (2 * Real.exp t) := by
        apply div_nonneg _ (by positivity)
        linarith
      linarith
    have hfac : Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * Real.exp t)
        ≤ 3 + 4 / 13 + (3 / 4 + 5 / 2) := by
      have h2 : (Real.log 4 + 5 * t) / (2 * Real.exp t) ≤ 3 / 4 + 5 / 2 := by
        rw [hexp, div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    have hsq : (1 + (13 * t + 2) / (2 * Real.exp t)) ^ 2 ≤ (1 + 13 / 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    unfold Aparam
    calc 3 * (1 + (13 * t + 2) / (2 * Real.exp t)) ^ 2 *
          (Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * Real.exp t))
        = 3 * ((1 + (13 * t + 2) / (2 * Real.exp t)) ^ 2 *
          (Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * Real.exp t))) := by ring
      _ ≤ 3 * ((1 + 13 / 2) ^ 2 * (3 + 4 / 13 + (3 / 4 + 5 / 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul hsq hfac hfac_nn (by positivity)
      _ = 3 * (1 + 13 / 2) ^ 2 * (3 + 4 / 13 + (3 / 4 + 5 / 2)) := by ring

  have hB : Bparam (Real.sqrt (absD D)) t ≤ 10 / 13 := by
    have hsq3 : Real.sqrt (absD D) ≤ (N : ℝ) := hND
    have hs1 : (1 : ℝ) ≤ Real.sqrt (absD D) := by
      have h3 : (3 : ℝ) ≤ absD D := three_le_absD hD
      have : (1 : ℝ) ≤ Real.sqrt 3 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith [Real.sqrt_le_sqrt h3]
    have hsnn : (0 : ℝ) ≤ Real.log (Real.sqrt (absD D)) := Real.log_nonneg hs1
    have hlogs : Real.log (Real.sqrt (absD D)) ≤ t := by
      rw [htdef]; exact Real.log_le_log (by linarith) hsq3
    have hexpnn : (0 : ℝ) < Real.exp t := Real.exp_pos t
    have hfirst : 1 + 3 / Real.exp t ≤ 5 / 2 := by
      have h3 : 3 / Real.exp t ≤ 3 / 2 := by
        rw [hexp, div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    have hfirst_nn : (0 : ℝ) ≤ 1 + 3 / Real.exp t := by
      have : (0 : ℝ) ≤ 3 / Real.exp t := by positivity
      linarith
    have hsecond : 1 / 13 + (2 * Real.log (Real.sqrt (absD D)) + 4 * Real.log 2) / (26 * t)
        ≤ 1 / 13 + 3 / 13 := by
      have hd : (0 : ℝ) < 26 * t := by linarith
      have hfrac : (2 * Real.log (Real.sqrt (absD D)) + 4 * Real.log 2) / (26 * t) ≤ 3 / 13 := by
        rw [div_le_iff₀ hd]
        nlinarith
      linarith
    have hsecond_nn : (0 : ℝ) ≤
        1 / 13 + (2 * Real.log (Real.sqrt (absD D)) + 4 * Real.log 2) / (26 * t) := by
      have hlog2nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have : (0 : ℝ) ≤ (2 * Real.log (Real.sqrt (absD D)) + 4 * Real.log 2) / (26 * t) := by
        apply div_nonneg _ (by linarith)
        linarith
      linarith
    unfold Bparam
    calc (1 + 3 / Real.exp t) *
          (1 / 13 + (2 * Real.log (Real.sqrt (absD D)) + 4 * Real.log 2) / (26 * t))
        ≤ (5 / 2) * (1 / 13 + 3 / 13) :=
          mul_le_mul hfirst hsecond hsecond_nn (by norm_num)
      _ = 10 / 13 := by norm_num

  have hmf : mfun (13 * t / 2) ≤ 3 := by
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hx4 : (4 : ℝ) ≤ 13 * t / 2 := by nlinarith
    have hxpos : (0 : ℝ) < 13 * t / 2 := by linarith
    have hfloor : 1 ≤ ⌊13 * t / 2⌋₊ := Nat.le_floor (by push_cast; linarith)
    have hm := mertens_upper (N := ⌊13 * t / 2⌋₊) hfloor
    have hxfloor : ((⌊13 * t / 2⌋₊ : ℕ) : ℝ) ≤ 13 * t / 2 := Nat.floor_le (le_of_lt hxpos)
    have hstep : primeSum (fun p => Real.log p / p) ⌊13 * t / 2⌋₊ ≤ Real.log (4 * (13 * t / 2)) := by
      refine le_trans hm (Real.log_le_log (by positivity) ?_)
      nlinarith
    have hlog : Real.log (4 * (13 * t / 2)) - Real.log (13 * t / 2) = Real.log 4 := by
      rw [Real.log_mul (by norm_num) (ne_of_gt hxpos)]
      ring
    simp only [mfun]
    linarith

  have hexpR : explicitRemainder D N
      = Real.log 13 + Aparam t + Bparam (Real.sqrt (absD D)) t + mfun (13 * t / 2) := by
    simp only [explicitRemainder, ← htdef]
  rw [hexpR]
  linarith

theorem theorem_5_1 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℤ) (N : ℕ), Admissible D →
      Real.sqrt (absD D) ≤ (N : ℝ) →
        inertSum D N ≤ 1 / 2 * Real.log (N : ℝ) + 1 / 4 * Real.log (absD D) +
          Real.log (Real.log (N : ℝ)) + C := by
  obtain ⟨C, hC0, hC⟩ := explicitRemainder_bounded
  refine ⟨C, hC0, fun D N hD hND => ?_⟩
  have h := theorem_5_2 hD hND
  have hr := hC D N hD hND
  simp only [mainBound] at h
  linarith

end Theorem5_2
end LandauSiegel
end

namespace SiegelGap
open OAI.SiegelZeros OAI.SiegelZeros.SiegelZerosAwei.W09
open LandauSiegel Finset

theorem good_prime_symbol {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive) (hreal : ∀ a, (χ a).im = 0) (N : ℕ) {p : ℕ}
    (hp : p ∈ W07.goodPrimes χ (W08.primesUpTo N) 2) :
    p ∈ (range (N + 1)).filter Nat.Prime ∧
    p ≠ 2 ∧ jacobiSym (signedConductor χ) p = -1 := by
  classical
  obtain ⟨hval, h2, hnd⟩ := mem_filter.mp hp
  obtain ⟨hS, hneg⟩ := mem_filter.mp hval
  obtain ⟨hi, hpr⟩ := mem_filter.mp hS
  have hle := (mem_Ioc.mp hi).2
  rw [Nat.floor_natCast] at hle
  have : Fact p.Prime := ⟨hpr⟩
  have hp2 : p ≠ 2 := ne_of_gt h2
  have hpq : ¬p ∣ q := fun hd => hnd (dvd_mul_of_dvd_right hd 2)
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), hpr⟩, hp2, ?_⟩
  rw [Awei.W39.character_legendre_signedConductor p hp2 hpq χ hprim
    (W07.quadratic_of_real χ hreal), jacobiSym.legendreSym.to_jacobiSym] at hneg
  exact_mod_cast hneg

theorem compare_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive) (hreal : ∀ a, (χ a).im = 0) (N : ℕ) :
    W07.primeMass (W07.goodPrimes χ (W08.primesUpTo N) 2) ≤
      inertSum (signedConductor χ) N := by
  classical
  let f := fun p : ℕ => if kroneckerPrime (signedConductor χ) p = -1
    then Real.log p / p else 0
  calc
    _ = ∑ p ∈ W07.goodPrimes χ (W08.primesUpTo N) 2, f p := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨_, hp2, hs⟩ := good_prime_symbol χ hprim hreal N hp
      simp [f, kroneckerPrime, hp2, hs, W07.primeWeight]
    _ ≤ _ := by
      change _ ≤ ∑ p ∈ (range (N + 1)).filter Nat.Prime, f p
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun _ hp => (good_prime_symbol χ hprim hreal N hp).1
      · intro p hp _
        dsimp only [f]
        split <;> positivity

theorem log_log_estimate {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ x / 4 + Real.log 4 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < x / 4 by positivity)
  rw [Real.log_div hx.ne' (by norm_num)] at h
  linarith

theorem gap_estimate (A C B K L δ : ℝ) (hC : 0 < C) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hL : 1 ≤ L) (ha : 8 * (C + B + K + Real.log 4 + 1) ≤ A)
    (h : A * L - C * L - C * (δ * (A * L) ^ 2 / L) - B ≤
      1 / 2 * (A * L) + 1 / 4 * L + Real.log (A * L) + K) :
    1 / (8 * C * A) ≤ δ := by
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hA : 0 < A := by linarith
  have hL0 : 0 < L := by linarith
  have hrewrite : δ * (A * L) ^ 2 / L = δ * A ^ 2 * L := by field_simp
  rw [hrewrite] at h
  have hb := mul_le_mul_of_nonneg_right ha hL0.le
  have hk := le_mul_of_one_le_right (show 0 ≤ B + K + Real.log 4 by positivity) hL
  apply (div_le_iff₀ (by positivity : 0 < 8 * C * A)).mpr
  apply le_of_mul_le_mul_right _ (mul_pos hA hL0)
  linarith only [h, hb, hk, log_log_estimate (mul_pos hA hL0), hL0]

theorem uniform_gap
    (upper : ∃ K : ℝ, 0 ≤ K ∧ ∀ (D : ℤ) (N : ℕ), Admissible D →
      Real.sqrt (absD D) ≤ (N : ℝ) →
        inertSum D N ≤ 1 / 2 * Real.log (N : ℝ) + 1 / 4 * Real.log (absD D) +
          Real.log (Real.log (N : ℝ)) + K) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → χ ≠ 1 → (∀ a : ZMod q, (χ a).im = 0) →
      ∀ β : ℝ, 0 < β → β < 1 → χ.LFunction (β : ℂ) = 0 →
        c ≤ (1 - β) * Real.log (q : ℝ) := by
  obtain ⟨C, hC, hbias⟩ := WeightedTorusJets.W63.exists_good_mass_for_actual_zeros
  obtain ⟨B, hB, hmass⟩ := hbias 2 le_rfl
  obtain ⟨K, hK, hinert⟩ := upper
  obtain ⟨A, hA⟩ := exists_nat_gt (8 * (C + B + K + Real.log 4 + 1))
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hA1 : 1 ≤ (A : ℝ) := by linarith
  have hAn : 1 ≤ A := by exact_mod_cast hA1
  refine ⟨1 / (8 * C * A), by positivity, ?_⟩
  intro q _ hq χ hprim hne hreal β hpos hlt hz
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hL : 1 ≤ Real.log (q : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < q)]
    linarith [Real.exp_one_lt_d9]
  let N := q ^ A
  have hqN : (q : ℝ) ≤ N := by
    exact_mod_cast (le_self_pow₀ (show 1 ≤ q by omega) (show A ≠ 0 by omega))
  have hN := hq3.trans hqN
  have hlog : Real.log (N : ℝ) = A * Real.log q := by
    simp only [N, Nat.cast_pow, Real.log_pow]
  have hlow := hmass q hq χ hprim hne hreal β N hpos hlt hz hN
  have hhigh : W07.primeMass (W07.goodPrimes χ (W08.primesUpTo N) 2) ≤
      1 / 2 * Real.log (N : ℝ) + 1 / 4 * Real.log q + Real.log (Real.log (N : ℝ)) + K := by
    by_cases hS : (W07.goodPrimes χ (W08.primesUpTo N) 2).Nonempty
    · obtain ⟨p, hp⟩ := hS
      have hs := (good_prime_symbol χ hprim hreal N hp).2.2
      have hD : absD (signedConductor χ) = q := by
        rw [absD, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, signedConductor_natAbs]
      have hadm : Admissible (signedConductor χ) := by
        refine ⟨hD.symm ▸ hq3, fun n hn => ?_⟩
        exact ZMod.nonsquare_of_jacobiSym_eq_neg_one hs
          ⟨(n : ZMod p), by rw [hn, Int.cast_mul]⟩
      have hsqrt : Real.sqrt (absD (signedConductor χ)) ≤ (N : ℝ) := by
        rw [hD]
        exact (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩).trans hqN
      have hu := hinert _ _ hadm hsqrt
      rw [hD] at hu
      exact (compare_mass χ hprim hreal N).trans hu
    · rw [not_nonempty_iff_eq_empty.mp hS, W07.primeMass, sum_empty, hlog]
      have h1 := one_le_mul_of_one_le_of_one_le hA1 hL
      have := Real.log_nonneg h1
      positivity
  rw [hlog] at hlow hhigh
  exact gap_estimate A C B K (Real.log q) _ hC hB hK hL hA.le (hlow.trans hhigh)

end SiegelGap

theorem OMA.solution : type_of% @OMA.S_wp_do_siegel_zeros_exist.main :=
  SiegelGap.uniform_gap LandauSiegel.Theorem5_2.theorem_5_1

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
