import OMAReductions.R_oeis_a262447_R1

-- Step oeis-a262447.R1.H1. Low frequencies in the prime squares sum.
-- Credit: @Antimony67
/-
Write A(n) for the number of primes up to n^2. On every integer subinterval
of [X,7X], sum_{a<p<=b} p differs from A(b)-A(a) by O(X^2/log^8 X).
Indeed after multiplying the two measures by log n the first is n dθ(n)
and the second is essentially dθ(n²)/2. Use the effective prime number
theorem twice and then remove the log weight by summation by parts.

Thus the Fourier sums weighted by p are close to geometric sums. This gives
1/t decay on removing p and also permits a direct comparison for a positive
Fejér kernel. For q>3.1X and 4X<r<=5X the centre A(q)+A(r) stays in the
interior of (A(5X),A(7X)]. Its Fejér mass gives a strict lower bound even
after removing the p weight. The 1/t bound for all three factors lets us
recover the sharp frequency cutoff, including its single unpaired endpoint.
-/

/- Quantitative theta estimate. Extracted and re-sectioned from the PrimeStandalone
parts of @GusEllerm's port, https://github.com/lefttosolve2/open-math-agents/pull/413529
Original source openai/math d8a83e95f2784780115951f4e26343f0de305676
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/PrimeEstimate
Licensed under the Apache License, Version 2.0 (the License).
You may not use this file except in compliance with the License.
You may obtain a copy of the License at http://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an AS IS BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND.
See the License for the specific language governing permissions and
limitations under the License.
-/

-- === MOD: PrimeStandalone.NumberTheory.Beal.PrimeEstimate.ErrorTerm ===
noncomputable section
open Real Filter
open scoped Classical
namespace PrimeStandalone.NumberTheory.Beal.PrimeEstimate
lemma finite_log_le (x : ℝ) : {p : Nat.Primes | log p.val ≤ x}.Finite := by
  refine ((Set.finite_Iic ⌊exp x⌋₊).preimage Nat.Primes.coe_nat_injective.injOn).subset ?_
  intro p (hp : log p.val ≤ x)
  exact Nat.le_floor ((log_le_iff_le_exp (by exact_mod_cast p.property.pos)).mp hp)
def primes (x : ℝ) : Finset Nat.Primes :=
  (finite_log_le x).toFinset
lemma mem_primes {x : ℝ} {p : Nat.Primes} :
    p ∈ primes x ↔ log p.val ≤ x := by
  simp [primes]
structure Result : Prop where
  theta : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    |(∑ p ∈ primes x, log p.val) - exp x| ≤ exp (x - c * √x)
  mertens : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    ∀ y : ℝ, x ≤ y → ∀ s : Finset Nat.Primes,
      (∀ p : Nat.Primes, x < log p.val → log p.val < y → p ∈ s) →
      (∀ p ∈ s, x ≤ log p.val ∧ log p.val ≤ y) →
      |(∑ p ∈ s, log p.val / p.val) - (y - x)| ≤ exp (-c * √x)
  exists_prime : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    ∃ p : Nat.Primes, x < log p.val ∧ log p.val < x + exp (-c * √x)
end PrimeStandalone.NumberTheory.Beal.PrimeEstimate
end

-- === MOD: PrimeStandalone.NumberTheory.Beal.PrimeEstimate.Laplace ===
noncomputable section
open MeasureTheory Complex Set Filter Asymptotics
namespace PrimeStandalone.NumberTheory.Beal.PrimeEstimate
def lap (f : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in Ioi 0, (f x : ℂ) * exp (-s*x)
structure Growth (f : ℝ → ℝ) (a C : ℝ) : Prop where
  meas : Measurable f
  bound : ∀ x, 0 ≤ x → |f x| ≤ C * Real.exp (a*x)
variable {f g : ℝ → ℝ} {a C D : ℝ} {s : ℂ}
lemma Growth.nonneg (h : Growth f a C) : 0 ≤ C := by
  simpa using (abs_nonneg _).trans (h.bound 0 le_rfl)
lemma Growth.bound_mul (h : Growth f a C) (s : ℂ) (x : ℝ) (hx : 0 ≤ x) :
    ‖(f x : ℂ) * exp (-s*x)‖ ≤ C * Real.exp ((a-s.re)*x) := by
  rw [norm_mul,norm_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,neg_re,norm_real, Real.norm_eq_abs,
    sub_eq_add_neg, add_mul, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.bound x hx) (by positivity)
lemma Growth.integrable (h : Growth f a C) (hs : a < s.re) :
    Integrable (fun x : ℝ => (f x : ℂ) * exp (-s*x)) (volume.restrict (Ioi 0)) := by
  have hm := h.meas
  exact ((integrableOn_exp_mul_Ioi (sub_neg.mpr hs) 0).integrable.const_mul C).mono'
    (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => h.bound_mul s x hx.le)
lemma Growth.norm_lap (h : Growth f a C) (hs : a < s.re) :
    ‖lap f s‖ ≤ C / (s.re - a) := by
  apply (norm_integral_le_of_norm_le
    ((integrableOn_exp_mul_Ioi (sub_neg.mpr hs) 0).integrable.const_mul C)
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => h.bound_mul s x hx.le)).trans
  rw [integral_const_mul,integral_exp_mul_Ioi (sub_neg.mpr hs), mul_zero, Real.exp_zero,
    neg_div, ← div_neg, neg_sub, mul_one_div]
lemma Growth.differentiable (h : Growth f a C) (hs : a < s.re) :
    DifferentiableAt ℂ (lap f) s := by
  have hm := h.meas
  let b := (s.re-a)/4
  have hb : 0 < b := by unfold b; linarith
  have hn : {z : ℂ | a + 2*b < z.re} ∈ nhds s :=
    (isOpen_lt continuous_const continuous_re).mem_nhds
      (show a + 2*b < s.re by unfold b; linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z x => (f x : ℂ) * exp (-z*x)) hn
    (Eventually.of_forall fun _ => ?_) (h.integrable hs)
    (F' := fun z x => (f x : ℂ) * exp (-z*x) * (-(x : ℂ))) ?_ ?_
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hb) 0).integrable.const_mul (C/b))
    ?_).2.differentiableAt
  · fun_prop
  · fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z hz
    change 0 < x at hx
    change a + 2 * b < z.re at hz
    have hc := h.nonneg
    rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hx.le]
    have hx' : x ≤ b⁻¹ * Real.exp (b*x) :=
      (le_inv_mul_iff₀ hb).mpr (by linarith [Real.add_one_le_exp (b*x)])
    calc
      _ ≤ (C * Real.exp ((a-z.re)*x)) * (b⁻¹ * Real.exp (b*x)) :=
        mul_le_mul (h.bound_mul z x hx.le) hx' hx.le (by positivity)
      _ = C/b * Real.exp ((a-z.re+b)*x) := by rw [add_mul, Real.exp_add]; ring
      _ ≤ C/b * Real.exp (-b*x) := by gcongr; linarith
  · refine Eventually.of_forall fun x z _ => ?_
    simpa [← mul_assoc] using
      (((hasDerivAt_id' z).neg.mul_const (x : ℂ)).cexp.const_mul (f x : ℂ))
lemma Growth.sub (hf : Growth f a C) (hg : Growth g a D) :
    Growth (fun x => f x - g x) a (C+D) :=
  ⟨hf.meas.sub hg.meas, fun x hx => by
    rw [add_mul]; exact (abs_sub _ _).trans (add_le_add (hf.bound x hx) (hg.bound x hx))⟩
lemma growth_exp : Growth Real.exp 1 1 :=
  ⟨Real.measurable_exp, fun x _ => by rw [abs_of_pos (Real.exp_pos _), one_mul, one_mul]⟩
lemma lap_sub_exp (hf : Growth f 1 C) (hs : 1 < s.re) :
    lap (fun x => f x - Real.exp x) s = lap f s - 1/(s-1) := by
  have he : lap Real.exp s = 1/(s-1) := by
    have he (x : ℝ) : (Real.exp x : ℂ) * exp (-s * x) = exp ((1-s)*x) := by
      rw [ofReal_exp, ← exp_add]
      congr 1
      ring
    simp_rw [lap, he]
    rw [integral_exp_mul_complex_Ioi (by simpa using hs)]
    rw [← neg_sub s 1]
    simp only [ofReal_zero, mul_zero, exp_zero, neg_div_neg_eq]
  rw [← he]
  unfold lap
  simp only [ofReal_sub, sub_mul]
  exact integral_sub (hf.integrable hs) (growth_exp.integrable hs)
lemma lseries_lap (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (hf : Growth f 1 C)
    (he : ∀ x, f x = ∑ k ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, c k) (hs : 1 < s.re) :
    LSeries (fun n => (c n : ℂ)) s = s * lap f s := by
  have hi : Real.exp '' Ioi 0 = Ioi 1 := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact Real.one_lt_exp_iff.mpr hx
    · intro (ht : 1 < t)
      exact ⟨Real.log t,Real.log_pos ht,Real.exp_log (by linarith)⟩
  rw [LSeries_eq_mul_integral_of_nonneg c zero_le_one hs _ hc, ← hi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  · congr 1
    unfold lap
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    rw [abs_of_pos (Real.exp_pos _), real_smul, he, ofReal_sum, mul_left_comm,
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
      ← ofReal_log (Real.exp_pos x).le, Real.log_exp, ofReal_exp, ← exp_add]
    rw [show (x : ℂ) + (x : ℂ)* -(s+1) = -s*x by ring]
  · refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h := hf.bound _ (Real.log_nonneg hn')
    rw [he,one_mul,Real.exp_log (by linarith), Nat.floor_natCast] at h
    simpa [Real.norm_eq_abs] using h
end PrimeStandalone.NumberTheory.Beal.PrimeEstimate
end

-- === MOD: PrimeStandalone.NumberTheory.Beal.PrimeEstimate.Right ===
noncomputable section
open Complex Filter ArithmeticFunction Chebyshev
open scoped ArithmeticFunction.Moebius
namespace PrimeStandalone.NumberTheory.Beal.PrimeEstimate
variable {s : ℂ}
def A (x : ℝ) : ℝ := ⌊Real.exp x⌋₊
lemma growth_A : Growth A 1 1 := by
  unfold A
  refine ⟨by fun_prop, fun x _ => ?_⟩
  rw [abs_of_nonneg (by positivity),one_mul,one_mul]
  exact Nat.floor_le (by positivity)
lemma growth_floorErr : Growth (fun x => A x - Real.exp x) 0 1 := by
  refine ⟨growth_A.meas.sub Real.measurable_exp, fun x _ => ?_⟩
  rw [zero_mul,Real.exp_zero,one_mul,A]
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (Real.exp x)],
    by linarith [Nat.floor_le (Real.exp_pos x).le]⟩
lemma A_series (hs : 1 < s.re) : LSeries 1 s = s * lap A s := by
  have h := lseries_lap (fun _ => 1) (fun _ => zero_le_one) growth_A (by simp [A]) hs
  simp only [ofReal_one] at h
  exact h
def F (s : ℂ) := s * (1 + (s-1) * lap (fun x => A x - Real.exp x) s)
lemma F_diff (hs : 0 < s.re) : DifferentiableAt ℂ F s :=
  differentiableAt_id.mul (differentiableAt_const _ |>.add
    ((differentiableAt_id.sub_const _).mul (growth_floorErr.differentiable hs)))
lemma F_one : F 1 = 1 := by simp [F]
lemma F_bound (hs : 1/2 ≤ s.re) : ‖F s‖ ≤ ‖s‖ * (1 + (‖s‖ + 1) * 2) := by
  rw [F,norm_mul]
  gcongr
  apply (norm_add_le ..).trans
  rw [norm_one,norm_mul]
  gcongr
  · simpa using norm_sub_le s 1
  · exact (growth_floorErr.norm_lap (by linarith)).trans
      ((div_le_iff₀ (by linarith)).mpr (by linarith))
lemma sub_one_ne (hs : 1 < s.re) : s-1 ≠ 0 := by
  intro h
  rw [sub_eq_zero.mp h,one_re] at hs
  exact lt_irrefl _ hs
lemma F_eq (hs : 1 < s.re) : F s = (s-1) * riemannZeta s := by
  rw [← LSeries_one_eq_riemannZeta hs, A_series hs, F, lap_sub_exp growth_A hs]
  have := sub_one_ne hs
  field_simp
  ring
lemma F_ne (hs : 1 < s.re) : F s ≠ 0 := by
  rw [F_eq hs]
  exact mul_ne_zero (sub_one_ne hs) (riemannZeta_ne_zero_of_one_lt_re hs)
def W (s : ℂ) := LSeries (fun n => (Λ n : ℂ)) s
lemma W_eq (hs : 1 < s.re) : W s = 1/(s-1) - logDeriv F s := by
  have he : F =ᶠ[nhds s] (fun z => (z-1)*riemannZeta z) :=
    Eventually.mono ((isOpen_lt continuous_const continuous_re).mem_nhds hs) (fun _ h => F_eq h)
  have hL : logDeriv F s = logDeriv (fun z => (z - 1) * riemannZeta z) s := by
    rw [logDeriv_apply,logDeriv_apply,he.deriv_eq,F_eq hs]
  rw [W,LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,hL,
    logDeriv_mul (f := fun z => z - 1) s (sub_one_ne hs) (riemannZeta_ne_zero_of_one_lt_re hs) (by fun_prop)
      (differentiableAt_riemannZeta (sub_ne_zero.mp (sub_one_ne hs))),
    logDeriv_apply,logDeriv_apply,deriv_sub_const,deriv_id'']
  ring
lemma growth_psi : Growth (fun x => ψ (Real.exp x)) 1 (Real.log 4 + 4) := by
  refine ⟨psi_mono.measurable.comp Real.measurable_exp, ?_⟩
  intro x _
  rw [abs_of_nonneg (psi_nonneg _),one_mul]
  exact psi_le_const_mul_self (Real.exp_pos x).le
lemma W_lap (hs : 1 < s.re) : W s = s * lap (fun x => ψ (Real.exp x)) s := by
  apply lseries_lap _ (fun _ => vonMangoldt_nonneg) growth_psi _ hs
  intro x
  rw [psi, ← Finset.Icc_succ_left_eq_Ioc]
  rfl
def error (x : ℝ) := ψ (Real.exp x) - Real.exp x
lemma growth_error : Growth error 1 (Real.log 4 + 4 + 1) := growth_psi.sub growth_exp
def D (s : ℂ) := -1 - logDeriv F s
lemma D_eq (hs : 1 < s.re) : D s = W s - 1/(s-1) - 1 := by rw [W_eq hs,D]; ring
lemma D_lap (hs : 1 < s.re) : D s = s * lap error s := by
  unfold error
  rw [D_eq hs,W_lap hs,lap_sub_exp growth_psi hs]
  have := sub_one_ne hs
  field_simp
  ring
lemma D_diff (hs : 0 < s.re) (hne : F s ≠ 0) : DifferentiableAt ℂ D s := by
  have hd : DifferentiableOn ℂ F {s | 0 < s.re} :=
    fun _ h => (F_diff h).differentiableWithinAt
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  exact (differentiableAt_const _).sub
    (((hd.deriv ho).differentiableAt (ho.mem_nhds hs)).div (F_diff hs) hne)
lemma term_re (g : ℕ → ℝ) (s : ℂ) (n : ℕ) :
    (LSeries.term (fun n => (g n : ℂ)) s n).re =
      if n = 0 then 0 else (g n / (n : ℝ)^s.re) * Real.cos (Real.log n * s.im) := by
  rw [LSeries.term_def]
  split
  · rfl
  · rename_i hn
    have hn' : (0:ℝ) < n := by positivity
    rw [cpow_def_of_ne_zero (by exact_mod_cast hn), div_eq_mul_inv, ← exp_neg, mul_re,
      ofReal_re, ofReal_im, zero_mul, sub_zero, exp_re, ← ofReal_natCast,
      ← ofReal_log hn'.le, Real.rpow_def_of_pos hn', neg_re, neg_im, Real.cos_neg,
      Real.exp_neg, mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,zero_mul,sub_zero,add_zero]
    ring
lemma norm_series_le (g : ℕ → ℝ) {f : ℕ → ℂ} (hfg : ∀ n, ‖f n‖ ≤ g n)
    (hf : LSeriesSummable f s)
    (hg : LSeriesSummable (fun n => (g n : ℂ)) s.re) :
    ‖LSeries f s‖ ≤ ‖LSeries (fun n => (g n : ℂ)) s.re‖ := by
  unfold LSeriesSummable at hf hg
  unfold LSeries
  refine ((norm_tsum_le_tsum_norm hf.norm).trans ?_).trans (re_le_norm _)
  rw [re_tsum hg]
  refine hf.norm.tsum_le_tsum (fun n => ?_) (reCLM.summable hg)
  rw [term_re, LSeries.norm_term_eq]
  simp only [ofReal_re,ofReal_im,mul_zero,Real.cos_zero,mul_one]
  split
  · exact le_rfl
  · exact div_le_div_of_nonneg_right (hfg n) (by positivity)
lemma W_bound (hs : 1 < s.re) :
    ‖W s‖ ≤ s.re * ((Real.log 4 + 4) / (s.re - 1)) := by
  have hs' : 1 < (s.re : ℂ).re := hs
  have hw : ‖W s‖ ≤ ‖W s.re‖ :=
    norm_series_le _ (fun n => by simp [abs_of_nonneg vonMangoldt_nonneg])
      (LSeriesSummable_vonMangoldt hs) (LSeriesSummable_vonMangoldt hs')
  rw [W_lap hs',norm_mul,norm_real,Real.norm_of_nonneg (by linarith)] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left (growth_psi.norm_lap hs') (by linarith))
lemma D_bound (hs : 1 < s.re) (hs₂ : s.re ≤ 2) : ‖D s‖ ≤ 20 / (s.re - 1) := by
  have hW : ‖W s‖ ≤ 16 / (s.re - 1) := by
    refine (W_bound hs).trans ?_
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by linarith)
    calc
       _ ≤ 2 * 8 := mul_le_mul hs₂
          (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)])
          (by positivity) (by norm_num)
       _ = _ := by norm_num
  have h₁ : ‖1/(s-1)‖ ≤ 1 / (s.re - 1) := by
    rw [norm_div,norm_one]
    exact one_div_le_one_div_of_le (by linarith) (by simpa using re_le_norm (s-1))
  rw [D_eq hs]
  apply (norm_sub_le ..).trans
  rw [norm_one]
  apply (add_le_add ((norm_sub_le ..).trans (add_le_add hW h₁)) le_rfl).trans
  have h : 0 < s.re - 1 := by linarith
  field_simp
  linarith
lemma F_lower (hs : 1 < s.re) (hs₂ : s.re ≤ 2) :
    (s.re - 1)^2 ≤ 2 * ‖F s‖ := by
  let f (n : ℕ) := (μ n : ℂ)
  have hs' : 1 < (s.re : ℂ).re := hs
  have h : ‖LSeries f s‖ ≤ ‖LSeries 1 s.re‖ := by
    have e : (fun _ : ℕ => ((1 : ℝ) : ℂ)) = 1 := by ext; simp
    rw [← e]
    refine norm_series_le _ (fun n => ?_) (LSeriesSummable_moebius_iff.mpr hs) ?_
    · dsimp [f]
      norm_cast
      exact abs_moebius_le_one
    · rw [e]
      exact LSeriesSummable_one_iff.mpr hs'
  have hpos : 0 < s.re - 1 := sub_pos.mpr hs
  have h₂ : ‖LSeries f s‖ * (s.re-1) ≤ 2 := by
    rw [← le_div_iff₀ hpos]
    apply h.trans
    rw [A_series hs',norm_mul,norm_real,Real.norm_of_nonneg (by linarith)]
    simpa [div_eq_mul_inv] using
      mul_le_mul hs₂ (growth_A.norm_lap hs') (norm_nonneg _) (by norm_num)
  have he : F s * LSeries f s = s-1 := by
    rw [F_eq hs,← LSeries_one_eq_riemannZeta hs,mul_assoc]
    unfold f
    rw [LSeries_one_mul_Lseries_moebius hs,mul_one]
  calc
    _ ≤ ‖s-1‖ * (s.re-1) := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by simpa using re_le_norm (s-1)) hpos.le
    _ = (‖LSeries f s‖ * (s.re-1)) * ‖F s‖ := by rw [← he,norm_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (by positivity)
lemma three_four_one {σ : ℝ} (hs : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (W ⟨σ,0⟩).re + 4 * (W ⟨σ,t⟩).re + (W ⟨σ,2*t⟩).re := by
  let f (n : ℕ) := (Λ n : ℂ)
  have h (u : ℝ) : HasSum (fun n => (LSeries.term f ⟨σ,u⟩ n).re) (W ⟨σ,u⟩).re :=
    reCLM.hasSum (show Summable (LSeries.term f ⟨σ,u⟩) from
      LSeriesSummable_vonMangoldt hs).hasSum
  rw [← ((((h 0).mul_left 3).add ((h t).mul_left 4)).add (h (2*t))).tsum_eq]
  apply tsum_nonneg
  intro n
  simp only [f,term_re,mul_zero,Real.cos_zero,mul_one]
  split
  · norm_num
  · rw [mul_left_comm _ 2, Real.cos_two_mul]
    have hnn : 0 ≤ Λ n / (n : ℝ)^σ :=
      div_nonneg vonMangoldt_nonneg (by positivity)
    exact (show 0 ≤ Λ n / (n : ℝ)^σ * (2 * (1 + Real.cos (Real.log n*t))^2)
      from mul_nonneg hnn (by positivity)).trans (by apply le_of_eq; ring)
end PrimeStandalone.NumberTheory.Beal.PrimeEstimate
end

-- === MOD: PrimeStandalone.NumberTheory.Beal.PrimeEstimate.Inversion ===
noncomputable section
open MeasureTheory FourierTransform Convolution Complex Filter Set
open scoped Real
namespace PrimeStandalone.NumberTheory.Beal.PrimeEstimate
def kernel (s : ℂ) : ℂ := D s / s ^ 2
def integrand (x : ℝ) (s : ℂ) : ℂ := exp ((s-1)*x) * kernel s
lemma error_ii (a b : ℝ) : IntervalIntegrable error volume a b :=
  (Chebyshev.psi_mono.comp Real.exp_monotone).intervalIntegrable.sub
    (Real.continuous_exp.intervalIntegrable _ _)
def smooth (x : ℝ) : ℝ := ∫ t in 0..x, error t
lemma smooth_cont : Continuous smooth :=
  intervalIntegral.continuous_primitive error_ii 0
variable {σ : ℝ}
def weight (f : ℝ → ℝ) (σ : ℝ) : ℝ → ℂ :=
  (Ioi 0).indicator fun x => f x * exp (-(σ : ℂ)*x)
lemma weight_transform (f : ℝ → ℝ) (σ t : ℝ) :
    𝓕 (weight f σ) t = lap f ⟨σ,2*π*t⟩ := by
  rw [Real.fourier_eq', lap, ← integral_indicator measurableSet_Ioi]
  congr 1
  funext x
  simp only [weight,smul_eq_mul,Real.inner_apply]
  by_cases h : x ∈ Ioi 0
  · rw [indicator_of_mem h,indicator_of_mem h,mul_left_comm,← exp_add,mk_eq_add_mul_I]
    congr 2
    push_cast
    ring
  · rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero]
lemma weight_int_error (h : 1 < σ) : Integrable (weight error σ) :=
  (integrable_indicator_iff measurableSet_Ioi).mpr (growth_error.integrable h)
lemma weight_int_one (h : 1 < σ) : Integrable (weight (fun _ => 1) σ) := by
  have hone : Growth (fun _ => 1) 0 1 := ⟨measurable_const, by simp⟩
  exact (integrable_indicator_iff measurableSet_Ioi).mpr
    (hone.integrable (show 0 < σ by linarith))
def u (σ : ℝ) : ℝ → ℂ :=
  weight error σ ⋆[ContinuousLinearMap.mul ℂ ℂ] weight (fun _ => 1) σ
lemma u_int (h : 1 < σ) : Integrable (u σ) :=
  (weight_int_error h).integrable_convolution _ (weight_int_one h)
lemma u_apply {x : ℝ} (σ : ℝ) (hx : 0 ≤ x) :
    u σ x = smooth x * exp (-(σ : ℂ)*x) := by
  rw [u,convolution_def,smooth,intervalIntegral.integral_of_le hx,
    integral_Ioc_eq_integral_Ioo,← integral_complex_ofReal,← integral_mul_const,
    ← integral_indicator measurableSet_Ioo]
  congr 1
  funext t
  simp only [ContinuousLinearMap.mul_apply', weight,indicator,mem_Ioi,mem_Ioo,sub_pos,
    ofReal_one,one_mul]
  split_ifs with h₁ h₂ <;> try simp_all
  rw [mul_assoc,← exp_add]
  ring_nf
lemma u_cont {x : ℝ} (σ : ℝ) (hx : 0 < x) : ContinuousAt (u σ) x :=
  ((continuous_ofReal.comp smooth_cont).continuousAt.mul (show ContinuousAt
      (fun t : ℝ => exp (-(σ : ℂ)*t)) x by fun_prop)).congr
    ((eventually_ge_nhds hx).mono fun _ h => (u_apply σ h).symm)
lemma line_ne {s : ℂ} (hs : 0 < s.re) : s ≠ 0 := by
  intro he; rw [he,zero_re] at hs; exact lt_irrefl _ hs
lemma lap_one {s : ℂ} (hs : 0 < s.re) : lap (fun _ => 1) s = 1/s := by
  unfold lap
  simp only [ofReal_one,one_mul]
  rw [integral_exp_mul_complex_Ioi (by simpa using hs),
    ofReal_zero,mul_zero,exp_zero,neg_div_neg_eq]
lemma transform (h : 1 < σ) (t : ℝ) :
    𝓕 (u σ) t = kernel ⟨σ,2*π*t⟩ := by
  have hs : 0 < (⟨σ,2*π*t⟩ : ℂ).re := (show 0 < σ by linarith)
  rw [u,Real.fourier_mul_convolution_eq (weight_int_error h) (weight_int_one h),
    weight_transform,weight_transform,kernel,D_lap h,lap_one hs]
  have := line_ne hs
  field_simp
lemma norm_sq_mk (x y : ℝ) : ‖(⟨x,y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← normSq_eq_norm_sq,normSq_apply]
  ring
lemma kernel_right (h : 1 < σ) (h₂ : σ ≤ 2) (v : ℝ) :
    ‖kernel ⟨σ,v⟩‖ ≤ (20/(σ-1)) / (1+v^2) := by
  rw [kernel,norm_div,norm_pow,norm_sq_mk]
  exact div_le_div₀ (div_nonneg (by norm_num) (by linarith)) (D_bound h h₂) (by positivity)
    (add_le_add (by nlinarith) le_rfl)
lemma line_cont (σ : ℝ) : Continuous (fun v : ℝ => (⟨σ,v⟩ : ℂ)) := by
  simp only [mk_eq_add_mul_I]
  fun_prop
lemma kernel_cont (h : 1 < σ) : Continuous (fun v => kernel ⟨σ,v⟩) := by
  refine continuous_iff_continuousAt.mpr fun v => ?_
  have hs : 0 < (⟨σ,v⟩ : ℂ).re := zero_lt_one.trans h
  exact (((D_diff hs (F_ne h)).continuousAt.div (continuousAt_id.pow _) (pow_ne_zero _ (line_ne hs))).comp
    (line_cont σ).continuousAt)
lemma kernel_int (h : 1 < σ) (h₂ : σ ≤ 2) : Integrable (fun v => kernel ⟨σ,v⟩) :=
  (integrable_inv_one_add_sq.const_mul (20/(σ-1))).mono'
    (kernel_cont h).aestronglyMeasurable
    (Eventually.of_forall fun v => by simpa only [div_eq_mul_inv] using kernel_right h h₂ v)
lemma integrand_norm (x : ℝ) (s : ℂ) :
    ‖integrand x s‖ = Real.exp ((s.re-1)*x) * ‖kernel s‖ := by
  simp [integrand, norm_exp, mul_re]
lemma integrand_int (h : 1 < σ) (h₂ : σ ≤ 2) (x : ℝ) :
    Integrable (fun v => integrand x ⟨σ,v⟩) :=
  ((kernel_int h h₂).norm.const_mul (Real.exp ((σ-1)*x))).mono'
    ((((line_cont σ).sub continuous_const).mul continuous_const).cexp.mul
      (kernel_cont h)).aestronglyMeasurable
    (Eventually.of_forall fun _ => (integrand_norm _ _).le)
lemma inversion {x : ℝ} (hx : 0 < x) (h : 1 < σ) (h₂ : σ ≤ 2) :
    ((Real.exp (-x) * smooth x : ℝ) : ℂ) =
      |(2*π)⁻¹| • ∫ v : ℝ, integrand x ⟨σ,v⟩ := by
  have hi : Integrable (𝓕 (u σ)) := by
    rw [funext (transform h)]
    exact (kernel_int h h₂).comp_mul_left' (by positivity)
  have he : ((Real.exp (-x) * smooth x : ℝ) : ℂ) = exp (((σ : ℂ)-1)*x) * u σ x := by
    rw [u_apply σ hx.le, mul_left_comm, ← exp_add]
    push_cast
    ring_nf
  rw [he, ← (u_int h).fourierInv_fourier_eq hi (u_cont σ hx), Real.fourierInv_eq',
    ← integral_const_mul, ← Measure.integral_comp_mul_left]
  congr 1
  funext v
  rw [transform h,integrand,smul_eq_mul,← mul_assoc,← exp_add]
  congr 2
  rw [Real.inner_apply,mk_eq_add_mul_I]
  push_cast
  ring
end PrimeStandalone.NumberTheory.Beal.PrimeEstimate
end

-- === MOD: PrimeStandalone.NumberTheory.Beal.PrimeEstimate.Disk ===
noncomputable section
open Complex Metric
namespace PrimeStandalone.NumberTheory.Beal.PrimeEstimate
variable {f : ℂ → ℂ} {c : ℂ} {R L : ℝ}
theorem disk_free (hR : 0 < R) (hL : 0 < L)
    (hf : DifferentiableOn ℂ f (ball c R)) (hn : ∀ z ∈ ball c R, f z ≠ 0)
    (hb : ∀ z ∈ ball c R, ‖f z‖ ≤ Real.exp L * ‖f c‖)
    {z : ℂ} (hz : dist z c ≤ R/4) :
    ‖logDeriv f z‖ ≤ 16 * L / R := by
  have hc : c ∈ ball c R := mem_ball_self hR
  have hd : DifferentiableOn ℂ (logDeriv f) (ball c R) :=
    (hf.deriv isOpen_ball).div hf hn
  obtain ⟨g,hc0,hg⟩ := hd.isExactOn_ball.with_val_at c 0
  have hgd : DifferentiableOn ℂ g (ball c R) :=
    fun w hw => (hg w hw).differentiableAt.differentiableWithinAt
  have hlog : Set.EqOn (logDeriv f) (logDeriv (fun w => exp (g w))) (ball c R) := by
    intro w hw
    symm
    rw [logDeriv_apply,(hg w hw).cexp.deriv]
    exact mul_div_cancel_left₀ _ (exp_ne_zero _)
  obtain ⟨a,ha,he⟩ := (logDeriv_eqOn_iff hf hgd.cexp isOpen_ball
    (convex_ball ..).isPreconnected (fun _ _ => exp_ne_zero _) hn).mp hlog
  have hre (w : ℂ) (hw : w ∈ ball c R) : (g w).re ≤ L := by
    have h := hb w hw
    rw [he hw,he hc] at h
    simp only [Pi.smul_apply, smul_eq_mul, hc0, exp_zero, mul_one, norm_mul, norm_exp] at h
    rw [mul_comm (Real.exp L)] at h
    exact Real.exp_le_exp.mp ((mul_le_mul_iff_right₀ (norm_pos_iff.mpr ha)).mp h)
  have hsub : ball z (R/4) ⊆ ball c R :=
    fun w hw => mem_ball.mpr (by linarith [mem_ball.mp hw,dist_triangle w z c])
  have hz' : z ∈ ball z (R/4) := mem_ball_self (by positivity)
  have hnorm (w : ℂ) (hw : w ∈ ball z (R/4)) : ‖g w‖ ≤ 2*L := by
    have hw' : ‖w-c‖ < R/2 := by
      rw [← dist_eq_norm_sub]
      linarith [mem_ball.mp hw,dist_triangle w z c]
    have hm : Set.MapsTo (· + c) (ball 0 R) (ball c R) := by
      intro u hu
      simpa [mem_ball,dist_eq_norm_sub] using hu
    have hh := borelCaratheodory_zero hL
      (hgd.comp (by fun_prop) hm) (fun u hu => hre _ (hm hu)) hR
      (show w-c ∈ ball 0 R from mem_ball_zero_iff.mpr (by linarith)) (by simpa)
    rw [Function.comp_apply,sub_add_cancel] at hh
    exact hh.trans ((div_le_iff₀ (by linarith)).mpr
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
  rw [← (hg z (hsub hz')).deriv, show 16 * L / R = 4 * L / (R/4) by field_simp; ring]
  apply norm_deriv_le_div_of_mapsTo_ball (hgd.mono hsub) _ (by positivity)
  intro w hw
  rw [mem_closedBall, dist_eq_norm_sub]
  linarith [hnorm z hz', hnorm w hw, norm_sub_le (g w) (g z)]
lemma peel_bound (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R))
    {m : ℝ} (hm : 0 < m) (hb : ∀ z ∈ ball c R, ‖f z‖ ≤ m * ‖f c‖)
    {ρ : ℂ} (hr : ρ ∈ ball c (R/4)) (h0 : f ρ = 0) :
    ∀ z ∈ ball c R, ‖dslope f ρ z‖ ≤ (m/2) * ‖dslope f ρ c‖ := by
  intro z hz
  have hn (w : ℂ) : ‖f w‖ = dist w ρ * ‖dslope f ρ w‖ := by
    rw [dist_eq_norm_sub, ← norm_smul, sub_smul_dslope, h0, sub_zero]
  have hr := mem_ball.mp hr
  calc
    _ ≤ m * ‖f c‖ / (R/2) := by
      by_cases h : z ∈ ball ρ (R/2)
      · have hsub : ball ρ (R/2) ⊆ ball c R :=
          fun w hw => mem_ball.mpr (by linarith [mem_ball.mp hw,dist_triangle w ρ c])
        refine norm_dslope_le_div_of_mapsTo_ball (hf.mono hsub) ?_ h
        intro w hw
        rw [mem_closedBall,h0,dist_zero_right]
        exact hb w (hsub hw)
      · rw [le_div_iff₀ (by positivity),mul_comm]
        refine (mul_le_mul_of_nonneg_right (not_lt.mp (mt mem_ball.mpr h)) (norm_nonneg _)).trans ?_
        rw [← hn]
        exact hb z hz
    _ ≤ m * ((R/4) * ‖dslope f ρ c‖) / (R/2) := by
      rw [hn,dist_comm]
      gcongr
    _ = _ := by field_simp; ring
theorem disk_lower (hR : 0 < R) (hL : 0 < L)
    (hf : DifferentiableOn ℂ f (ball c R)) (hc : f c ≠ 0)
    (hl : ∀ z ∈ ball c R, f z = 0 → z.re ≤ c.re)
    (hb : ∀ z ∈ ball c R, ‖f z‖ ≤ Real.exp L * ‖f c‖) :
    -(64 * L / R) ≤ (logDeriv f c).re ∧
      ∀ ρ ∈ ball c (R/4), f ρ = 0 →
      (1 / (c-ρ)).re - 64 * L / R ≤ (logDeriv f c).re := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (Real.exp L) (by norm_num : (1:ℝ) < 2)
  have hm : 0 < Real.exp L := Real.exp_pos _
  generalize he : Real.exp L = m at hn hb hm
  replace he := he.symm.le
  have hsub : ball c (R/4) ⊆ ball c R := ball_subset_ball (by linarith)
  induction n generalizing f m with
  | zero =>
    have hh := hb c (mem_ball_self hR)
    rw [pow_zero] at hn
    exact (not_lt_of_ge hh (mul_lt_of_lt_one_left (norm_pos_iff.mpr hc) hn)).elim
  | succ n ih =>
    have bonus (ρ : ℂ) (hr : ρ ∈ ball c (R/4)) (h0 : f ρ = 0) :
        (1 / (c-ρ)).re - 64 * L / R ≤ (logDeriv f c).re := by
      let g := dslope f ρ
      have hprod (w) : (w-ρ) * g w = f w := by
        simpa [h0] using sub_smul_dslope f ρ w
      obtain ⟨hc₁,hc₂⟩ := mul_ne_zero_iff.mp (show (c-ρ) * g c ≠ 0 by rw [hprod]; exact hc)
      have hg : DifferentiableOn ℂ g (ball c R) :=
        (differentiableOn_dslope (isOpen_ball.mem_nhds (hsub hr))).mpr hf
      have hgl (z) (hz : z ∈ ball c R) (h : g z = 0) : z.re ≤ c.re :=
        hl z hz (by rw [← hprod,h,mul_zero])
      rw [pow_succ] at hn
      have hg' := (ih hg hc₂ hgl (m/2) (by linarith)
        (peel_bound hR hf hm hb hr h0) (by positivity) (by linarith)).1
      have heq := logDeriv_mul (f := fun w => w-ρ) c hc₁ hc₂ (by fun_prop)
        (hg.differentiableAt (ball_mem_nhds c hR))
      rw [show (fun z => (z - ρ) * g z) = f from funext hprod] at heq
      rw [heq,add_re,logDeriv_apply,deriv_sub_const,deriv_id'']
      exact add_le_add le_rfl hg'
    refine ⟨?_,bonus⟩
    by_cases hnz : ∀ z ∈ ball c (R/4), f z ≠ 0
    · have h := disk_free (by positivity) hL (hf.mono hsub) hnz
        (fun z hz => (hb z (hsub hz)).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)))
        (z := c) (by rw [dist_self]; positivity)
      rw [show 64*L/R = 16*L/(R/4) by field_simp; ring]
      exact (abs_le.mp ((abs_re_le_norm _).trans h)).1
    · push Not at hnz
      obtain ⟨ρ,hr,h0⟩ := hnz
      refine le_trans ?_ (bonus ρ hr h0)
      suffices 0 ≤ (1 / (c-ρ)).re by linarith
      rw [one_div,inv_re,sub_re]
      exact div_nonneg (sub_nonneg.mpr (hl ρ (hsub hr) h0)) (normSq_nonneg _)
end PrimeStandalone.NumberTheory.Beal.PrimeEstimate
end

-- === MOD: PrimeStandalone.NumberTheory.Beal.PrimeEstimate.Strip ===
noncomputable section
open Complex Filter Metric
namespace PrimeStandalone.NumberTheory.Beal.PrimeEstimate
structure Large (L : ℝ) : Prop where
  one : 1 ≤ L
  big : 10^24 * L^2 ≤ Real.exp L
def width (L : ℝ) := 1 / (10^9 * L)
def height (L : ℝ) := Real.exp (10*L)
variable {L : ℝ}
lemma Large.pos (h : Large L) : 0 < L := zero_lt_one.trans_le h.one
lemma Large.exp (h : Large L) : 10^24 ≤ Real.exp L :=
  (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h.one)).trans h.big
lemma Large.width_pos (h : Large L) : 0 < width L := by
  have := h.pos
  unfold width
  positivity
lemma Large.width_le (h : Large L) : width L ≤ 1 / 10^9 :=
  one_div_le_one_div_of_le (by norm_num) (le_mul_of_one_le_right (by norm_num) h.one)
lemma Large.height (h : Large L) : 1 ≤ PrimeStandalone.NumberTheory.Beal.PrimeEstimate.height L :=
  Real.one_le_exp (by linarith [h.one])
lemma eventually_large : ∀ᶠ L in atTop, Large L := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (Real.tendsto_exp_div_pow_atTop 2).eventually (eventually_ge_atTop (10^24))] with L hL hh
  exact ⟨hL,(le_div_iff₀ (by positivity)).mp hh⟩
variable {c : ℂ}
lemma disk_re {z : ℂ} {r : ℝ} (hz : z ∈ ball c r) : c.re - r < z.re := by
  have := re_le_norm (c-z)
  rw [sub_re, ← dist_eq, dist_comm] at this
  linarith [mem_ball.mp hz]
lemma disk_Fdiff (hc : 1 < c.re) : DifferentiableOn ℂ F (ball c (1/2)) :=
  fun _ hz => (F_diff (by linarith [disk_re hz])).differentiableWithinAt
lemma ratio_bound (h : Large L) (hc : 1 + width L ≤ c.re) (hc₂ : c.re ≤ 2)
    (hi : |c.im| ≤ 4 * height L) :
    ∀ z ∈ ball c (1/2), ‖F z‖ ≤ Real.exp (21*L) * ‖F c‖ := by
  intro z hz
  have hc' : 1 < c.re := by linarith [h.width_pos]
  have hz' : 1/2 ≤ z.re := by linarith [disk_re hz]
  have ht := h.height
  have hzsmall : ‖z‖ ≤ 7 * height L := by
    rw [← dist_zero_right]
    apply (dist_triangle z c 0).trans
    rw [dist_zero_right]
    have hn := norm_le_abs_re_add_abs_im c
    rw [abs_of_pos (show 0 < c.re by linarith)] at hn
    linarith [mem_ball.mp hz, dist_comm c z]
  have hcenter : 140 ≤ Real.exp L * ‖F c‖ := by
    have hlow : (width L)^2 / 2 ≤ ‖F c‖ := by
      have hh : (width L)^2 ≤ (c.re-1)^2 :=
        pow_le_pow_left₀ h.width_pos.le (by linarith) 2
      linarith [F_lower hc' hc₂]
    calc
      _ ≤ 10^24 * L^2 * ((width L)^2 / 2) := by
        have := h.pos
        unfold width
        field_simp
        norm_num
      _ ≤ _ := mul_le_mul h.big hlow (by positivity) (by positivity)
  apply (F_bound hz').trans
  calc
    _ ≤ (7 * height L) * (20 * height L) :=
      mul_le_mul hzsmall (by linarith) (by positivity) (by linarith)
    _ = (height L)^2 * 140 := by ring
    _ ≤ (height L)^2 * (Real.exp L * ‖F c‖) := by gcongr
    _ = _ := by
      rw [height, sq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
        show 10*L + 10*L + L = 21*L by ring]
lemma W_strip (h : Large L) (hc : 1 + width L ≤ c.re) (hc₂ : c.re ≤ 2)
    (hi : |c.im| ≤ 4 * height L) :
    (W c).re ≤ ‖c-1‖⁻¹ + 2688 * L ∧
      ∀ ρ : ℂ, dist ρ c < 1/8 → F ρ = 0 →
        (W c).re ≤ ‖c-1‖⁻¹ + 2688 * L - (1/(c-ρ)).re := by
  have hc' : 1 < c.re := by linarith [h.width_pos]
  have hl (z) (_hz : z ∈ ball c (1/2)) (he : F z = 0) : z.re ≤ c.re :=
    le_of_not_gt fun hg => F_ne (hc'.trans hg) he
  obtain ⟨h₁,h₂⟩ := disk_lower (by norm_num) (by linarith [h.one])
    (disk_Fdiff hc') (F_ne hc') hl (ratio_bound h hc hc₂ hi)
  have hp := re_le_norm (1/(c-1))
  rw [norm_div, norm_one, one_div ‖c-1‖] at hp
  rw [W_eq hc',sub_re]
  refine ⟨by linarith, ?_⟩
  intro ρ hρ he
  linarith [h₂ ρ (mem_ball.mpr (by linarith)) he]
lemma zero_far {z : ℂ} (hz : 1/2 ≤ z.re) (h : F z = 0) : 1/2 ≤ ‖z-1‖ := by
  have hn : z ≠ 0 := by intro he; rw [he, zero_re] at hz; linarith
  rw [F,mul_eq_zero] at h
  have hh := congrArg (fun x => ‖x‖) (eq_neg_of_add_eq_zero_left (h.resolve_left hn))
  rw [norm_one,norm_neg,norm_mul] at hh
  have hb := growth_floorErr.norm_lap (show 0 < z.re by linarith)
  have hb₂ := hb.trans (show 1/(z.re-0) ≤ 2 from (div_le_iff₀ (by linarith)).mpr (by linarith))
  linarith [mul_le_mul_of_nonneg_left hb₂ (norm_nonneg (z-1))]
lemma pole_high (σ t : ℝ) (ht : 1/4 ≤ |t|) :
    ‖(⟨σ,t⟩ : ℂ) - 1‖⁻¹ ≤ 4 := by
  have h : 1/4 ≤ ‖(⟨σ,t⟩ : ℂ) - 1‖ :=
    ht.trans (by simpa using abs_im_le_norm ((⟨σ,t⟩ : ℂ) - 1))
  exact (inv_anti₀ (by norm_num) h).trans (by norm_num)
lemma zero_free (h : Large L) {ρ : ℂ} (hr : 1 - 100 * width L ≤ ρ.re)
    (hi : |ρ.im| ≤ 2 * height L) : F ρ ≠ 0 := by
  intro he
  have hd := h.width_pos
  have hd' := h.width_le
  have hr' : ρ.re ≤ 1 := le_of_not_gt fun hh => F_ne hh he
  have ht := h.height
  let t := ρ.im
  have ht' : 1/4 ≤ |t| := by
    have hn := norm_le_abs_re_add_abs_im (ρ-1)
    rw [sub_re,one_re,abs_of_nonpos (by linarith),sub_im,one_im,sub_zero] at hn
    unfold t
    linarith [zero_far (by linarith) he]
  let σ := 1 + 1000 * width L
  have hs : 1 < σ := by unfold σ; linarith
  have hs' : 1 + width L ≤ σ := by unfold σ; linarith
  have hs₂ : σ ≤ 2 := by unfold σ; linarith
  have hpos := three_four_one hs t
  have h₁ := (W_strip h (c := ⟨σ,0⟩) hs' hs₂
    (show |(0:ℝ)| ≤ 4 * height L by rw [abs_zero]; linarith)).1
  have h₂ := (W_strip h (c := ⟨σ,t⟩) hs' hs₂
    (show |ρ.im| ≤ 4 * height L by linarith)).2 ρ
  have h₃ := (W_strip h (c := ⟨σ,2*t⟩) hs' hs₂
    (show |2*ρ.im| ≤ 4 * height L by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)).1
  have e₁ : ‖(⟨σ,0⟩ : ℂ) - 1‖⁻¹ = 1000000 * L := by
    change ‖(σ : ℂ) - 1‖⁻¹ = _
    rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_of_nonneg (by linarith)]
    unfold σ width
    rw [add_sub_cancel_left]
    have := h.pos
    field_simp
    ring
  have hp : 0 < σ - ρ.re := by linarith
  have hp' : σ - ρ.re ≤ 1100 * width L := by unfold σ; linarith
  have e : (⟨σ,t⟩ : ℂ) - ρ = ((σ - ρ.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [t]
  have dist' : dist ρ ⟨σ,t⟩ < 1/8 := by
    rw [dist_comm,dist_eq,e,norm_real,Real.norm_of_nonneg hp.le]
    linarith
  specialize h₂ dist' he
  rw [e, ← ofReal_one, ← ofReal_div, ofReal_re, ofReal_one] at h₂
  have hinv : 900000 * L ≤ 1 / (σ - ρ.re) := by
    refine le_trans ?_ (one_div_le_one_div_of_le hp hp')
    have := h.pos
    unfold width
    field_simp
    norm_num
  have ht₂ : 1/4 ≤ |2*t| := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  linarith only [hpos,h₁,h₂,h₃,e₁,hinv,h.one,pole_high σ t ht',pole_high σ _ ht₂]
theorem D_strip (h : Large L) {z : ℂ} (hl : 1 - width L ≤ z.re)
    (hr : z.re ≤ 1 + width L) (hi : |z.im| ≤ height L) :
    DifferentiableAt ℂ D z ∧ ‖D z‖ ≤ Real.exp L := by
  have hd := h.width_pos
  have hd' := h.width_le
  have ht := h.height
  let c : ℂ := ⟨1 + width L, z.im⟩
  have hc : c.re = 1 + width L := rfl
  have hz : dist z c ≤ 2 * width L := by
    rw [dist_eq]
    apply (norm_le_abs_re_add_abs_im _).trans
    rw [sub_re,sub_im,hc,show z.im - c.im = 0 by simp [c],
      abs_zero,add_zero,abs_of_nonpos (by linarith)]
    linarith
  have hn (w : ℂ) (hw : w ∈ ball c (8 * width L)) : F w ≠ 0 := by
    apply zero_free h (by linarith [disk_re hw])
    have hi' := abs_im_le_norm (w-c)
    rw [sub_im, ← dist_eq, show c.im = z.im from rfl] at hi'
    linarith [abs_sub_abs_le_abs_sub w.im z.im,mem_ball.mp hw]
  refine ⟨D_diff (by linarith) (hn z (mem_ball.mpr (by linarith))), ?_⟩
  have hsub : ball c (8*width L) ⊆ ball c (1/2) := ball_subset_ball (by linarith)
  have hb := ratio_bound h hc.ge (by linarith) (show |z.im| ≤ _ by linarith)
  have hL := h.pos
  have hlog := disk_free (z := z) (by positivity) (by positivity)
    ((disk_Fdiff (by linarith)).mono hsub) hn (fun w hw => hb w (hsub hw)) (by linarith)
  rw [D]
  apply (norm_sub_le ..).trans
  rw [norm_neg,norm_one]
  refine (add_le_add le_rfl hlog).trans (le_trans ?_ h.big)
  rw [show 16 * (21 * L) / (8 * width L) = 42000000000 * L ^ 2 by
    unfold width
    field_simp
    ring]
  linarith [one_le_pow₀ (n := 2) h.one]
end PrimeStandalone.NumberTheory.Beal.PrimeEstimate
end

-- === MOD: PrimeStandalone.NumberTheory.Beal.PrimeEstimate.Contour ===
noncomputable section
open Complex MeasureTheory Set
namespace PrimeStandalone.NumberTheory.Beal.PrimeEstimate
lemma shifted {a b T M : ℝ} (hab : a ≤ b) (hw : b-a ≤ T) (hM : 0 ≤ M) (f : ℂ → ℂ)
    (hd : ∀ s : ℂ, s.re ∈ Icc a b → |s.im| ≤ T → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, s.re ∈ Icc a b → |s.im| ≤ T → (s.re = a ∨ |s.im| = T) → ‖f s‖ ≤ M) :
    ‖∫ t in Ioc (-T) T, f ⟨b,t⟩‖ ≤ 4 * T * M := by
  have hT : 0 ≤ T := by linarith
  have ht : -T ≤ T := by linarith
  let h (y : ℝ) := ∫ x in a..b, f ⟨x,y⟩
  let v (x : ℝ) := ∫ y in -T..T, f ⟨x,y⟩
  have he : h (-T) - h T + I * v b - I * v a = 0 := by
    simp only [h,v,mk_eq_add_mul_I]
    apply integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a,-T⟩ ⟨b,T⟩
    simp only [uIcc_of_le hab,uIcc_of_le ht]
    exact fun s hs => (hd s hs.1 (abs_le.mpr hs.2)).differentiableWithinAt
  have hh (y : ℝ) (hy : |y| = T) : ‖h y‖ ≤ M*T := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans
    · gcongr
      rwa [abs_of_nonneg (sub_nonneg.mpr hab)]
    rw [uIoc_of_le hab]
    exact fun x hx => hb _ ⟨hx.1.le,hx.2⟩ hy.le (.inr hy)
  have hv : ‖v a‖ ≤ M*|T - -T| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le ht]
    exact fun y hy => hb _ ⟨le_rfl,hab⟩ (abs_le.mpr ⟨hy.1.le,hy.2⟩) (.inl rfl)
  rw [abs_of_nonneg (by linarith)] at hv
  rw [← intervalIntegral.integral_of_le ht]
  calc
    ‖v b‖ = ‖I * v b‖ := by simp
    _ ≤ ‖I * v a‖ + ‖h (-T) - h T‖ := by
      rw [show I * v b = I * v a - (h (-T) - h T) by linear_combination he]
      exact norm_sub_le ..
    _ ≤ _ := by
      rw [norm_mul,norm_I]
      linarith [hh T (abs_of_nonneg hT), hh (-T) (by simp [abs_of_nonneg hT]),
        norm_sub_le (h (-T)) (h T)]
lemma tail {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B) (f : ℝ → ℂ)
    (hf : ∀ v, ‖f v‖ ≤ B / (1+v^2)) :
    ‖∫ v in (Ioc (-T) T)ᶜ, f v‖ ≤ 2 * B / T := by
  apply (norm_integral_le_of_norm_le
    (integrable_inv_one_add_sq.const_mul B).integrableOn
    (Filter.Eventually.of_forall fun v => by simpa only [div_eq_mul_inv] using hf v)).trans
  rw [integral_const_mul, mul_comm 2, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hB
  have he := integral_add_compl (s := Ioc (-T) T) measurableSet_Ioc integrable_inv_one_add_sq
  rw [integral_univ_inv_one_add_sq,← intervalIntegral.integral_of_le (by linarith),
    integral_inv_one_add_sq,Real.arctan_neg] at he
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := T⁻¹) (C := 1) (f := fun v => (1+v^2)⁻¹)
    (fun v _ => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by nlinarith))
  rw [integral_inv_one_add_sq,Real.arctan_zero,sub_zero,sub_zero, Real.arctan_inv_of_pos hT,
    abs_of_pos (by positivity), Real.norm_eq_abs] at h
  rw [div_eq_mul_inv]
  linarith [(le_abs_self _).trans h]
variable {L x b : ℝ}
lemma rectangle (h : Large L) (hx : 0 ≤ x) (hb : 1 < b)
    (hb' : b ≤ 1 + width L) (hr : (b-1)*x ≤ 1) (hl : 100*L ≤ width L*x) :
    ‖∫ t in Ioc (-height L) (height L), integrand x ⟨b,t⟩‖ ≤
      4 * height L * Real.exp (-18*L) := by
  have hw := h.width_pos
  have hw' := h.width_le
  have hL := h.one
  apply shifted (a := 1 - width L) (by linarith) (by linarith [h.height]) (by positivity)
  · intro s hs hi
    have hd := (D_strip h hs.1 (hs.2.trans hb') hi).1
    have hn : s ^ 2 ≠ 0 := pow_ne_zero _ (line_ne (by linarith [hs.1]))
    unfold integrand kernel
    fun_prop
  intro s hs hi he
  have hD := (D_strip h hs.1 (hs.2.trans hb') hi).2
  have hn : 1/2 ≤ ‖s‖ := by linarith [hs.1,re_le_norm s]
  rw [integrand_norm,kernel,norm_div,norm_pow, ← mul_div_assoc,
    div_le_iff₀ (pow_pos (by linarith) _)]
  apply (mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  rcases he with he|he
  · have hh : Real.exp (-L) ≤ ‖s‖ ^ 2 := by
      rw [Real.exp_neg]
      exact (inv_anti₀ (by norm_num) h.exp).trans (by nlinarith)
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.exp_le_exp,he]
    linarith
  · have hh : height L ^ 2 ≤ ‖s‖ ^ 2 := by
      rw [← he]
      gcongr
      exact abs_im_le_norm s
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
    rw [height,sq,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hs.2 hx]
theorem smooth_bound (h : Large L)
    (hx : 10^11 * L^2 ≤ x) (hx' : x ≤ 10^13 * L^2) :
    |smooth x| ≤ Real.exp (x - 6*L) := by
  let b := 1 + (Real.exp L)⁻¹
  have he : b - 1 = (Real.exp L)⁻¹ := by dsimp [b]; ring
  have hb : 1 < b := by rw [← sub_pos, he]; positivity
  have hL := h.one
  have hb' : b ≤ 1 + width L :=
    add_le_add le_rfl (by
      rw [width,one_div]
      exact inv_anti₀ (by linarith) (by nlinarith [h.big]))
  have hb₂ : b ≤ 2 := by linarith [h.width_le]
  have hr : (b-1)*x ≤ 1 := by
    rw [he, inv_mul_le_iff₀ (by positivity)]
    nlinarith [h.big]
  have hl : 100*L ≤ width L*x := by
    rw [width,one_div, le_inv_mul_iff₀ (by linarith)]
    linarith
  have hx₀ : 0 < x := by nlinarith
  have hright (v : ℝ) : ‖integrand x ⟨b,v⟩‖ ≤ 60 * Real.exp L / (1+v^2) := by
    rw [integrand_norm]
    apply (mul_le_mul ((Real.exp_le_exp.mpr hr).trans Real.exp_one_lt_three.le)
      (kernel_right hb hb₂ v) (norm_nonneg _) (by norm_num)).trans
    rw [he, div_inv_eq_mul]
    apply le_of_eq
    ring
  rw [← mul_le_mul_iff_right₀ (Real.exp_pos (-x)), ← Real.exp_add,
    ← abs_of_pos (Real.exp_pos (-x)), ← abs_mul, ← Real.norm_eq_abs,
    ← norm_real, inversion hx₀ hb hb₂,norm_smul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (by
    rw [Real.norm_eq_abs, abs_abs, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi]))).trans
  rw [← integral_add_compl (s := Ioc (-height L) (height L))
    measurableSet_Ioc (integrand_int hb hb₂ x)]
  apply ((norm_add_le ..).trans (add_le_add
    (rectangle h hx₀.le hb hb' hr hl)
    (tail (zero_lt_one.trans_le h.height) (by positivity) _ hright))).trans
  rw [height,mul_assoc,← Real.exp_add, mul_div_assoc,mul_div_assoc,← Real.exp_sub]
  calc
    _ ≤ 4 * Real.exp (-8*L) + 2 * (60 * Real.exp (-8*L)) := by
      gcongr <;> linarith
    _ = 124 * Real.exp (-8*L) := by ring
    _ ≤ Real.exp L * Real.exp (-8*L) := by
      gcongr
      linarith [h.exp]
    _ ≤ _ := by rw [← Real.exp_add,Real.exp_le_exp]; linarith
end PrimeStandalone.NumberTheory.Beal.PrimeEstimate
end

-- === MOD: PrimeStandalone.NumberTheory.Beal.PrimeEstimate.Desmooth ===
noncomputable section
open Real Filter Chebyshev MeasureTheory
namespace PrimeStandalone.NumberTheory.Beal.PrimeEstimate
variable {L x : ℝ}
lemma error_change {s t : ℝ} (h : s ≤ t) :
    error s ≤ error t + (t-s)*exp t := by
  unfold error
  have he : (s-t+1)*exp t ≤ exp s := by
    apply (mul_le_mul_of_nonneg_right (add_one_le_exp (s-t)) (exp_pos _).le).trans
    rw [← exp_add,sub_add_cancel]
  linarith [psi_mono (exp_le_exp.mpr h)]
lemma desmooth {d B : ℝ} (hd : 0 < d)
    (hb : ∀ t ∈ Set.Icc (x-d) (x+d), |smooth t| ≤ d*B) :
    |error x| ≤ 2*B + d*exp (x+d) := by
  let D := d*exp (x+d)
  have e (a b : ℝ) : ∫ t in a..b, error t = smooth b - smooth a :=
    (eq_sub_iff_add_eq'.mpr
      (intervalIntegral.integral_add_adjacent_intervals (error_ii _ _) (error_ii _ _)))
  have hl : x-d ≤ x := by linarith
  have hr : x ≤ x+d := by linarith
  have hx := abs_le.mp (hb x ⟨hl,hr⟩)
  apply abs_le.mpr
  constructor
  · have h : (∫ t in x-d..x, error t) ≤ ∫ _t : ℝ in x-d..x, error x + D :=
      intervalIntegral.integral_mono_on hl (error_ii _ _) intervalIntegrable_const
        (fun t ht => (error_change ht.2).trans (add_le_add le_rfl
          (mul_le_mul (by linarith [ht.1]) (exp_le_exp.mpr hr) (exp_pos _).le hd.le)))
    rw [e, intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at h
    change -(2*B+D) ≤ _
    apply le_of_mul_le_mul_left _ hd
    linarith [(abs_le.mp (hb _ ⟨le_rfl,hl.trans hr⟩)).2]
  · have h : (∫ _t : ℝ in x..x+d, error x - D) ≤ ∫ t in x..x+d, error t :=
      intervalIntegral.integral_mono_on hr intervalIntegrable_const (error_ii _ _)
        (fun t ht => sub_le_iff_le_add.mpr ((error_change ht.1).trans (add_le_add le_rfl
          (mul_le_mul (by linarith [ht.2]) (exp_le_exp.mpr ht.2) (exp_pos _).le hd.le))))
    rw [e, intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at h
    change _ ≤ 2*B+D
    apply le_of_mul_le_mul_left _ hd
    linarith [(abs_le.mp (hb _ ⟨hl.trans hr,le_rfl⟩)).2]
lemma psi_estimate (h : Large L) (hx : x = 10^12 * L^2) :
    |error x| ≤ 3 * exp (x - 2*L) := by
  have hL := h.one
  have hd : exp (-3*L) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  apply (desmooth (exp_pos (-3*L)) (B := exp (x-2*L)) ?_).trans
  · rw [← exp_add]
    linarith [exp_le_exp.mpr (show -3*L + (x + exp (-3*L)) ≤ x - 2*L by linarith)]
  rintro t ⟨hl,hr⟩
  apply (smooth_bound h (by nlinarith) (by nlinarith)).trans
  rw [← exp_add,exp_le_exp]
  linarith
lemma theta_estimate (h : Large L) (hx : x = 10^12 * L^2) :
    |θ (exp x) - exp x| ≤ exp (x-L) := by
  have hL := h.one
  have he : √(exp x) = exp (x/2) := by
    rw [sqrt_eq_rpow,rpow_def_of_pos (exp_pos x),log_exp]
    ring_nf
  have hz := abs_psi_sub_theta_le_sqrt_mul_log
    (one_le_exp (show 0 ≤ x by rw [hx]; positivity))
  rw [he,log_exp,mul_right_comm] at hz
  have hz' : |ψ (exp x) - θ (exp x)| ≤ exp (x-2*L) := by
    apply (hz.trans (mul_le_mul_of_nonneg_right
      (show 2*x ≤ exp L by nlinarith [h.big]) (exp_pos _).le)).trans
    rw [← exp_add, exp_le_exp]
    nlinarith
  calc
    _ ≤ |θ (exp x) - ψ (exp x)| + |error x| := abs_sub_le _ _ _
    _ ≤ exp (x-2*L) + 3 * exp (x-2*L) :=
      add_le_add (by rwa [abs_sub_comm]) (psi_estimate h hx)
    _ = 4 * exp (x-2*L) := by ring
    _ ≤ exp L * exp (x-2*L) := mul_le_mul_of_nonneg_right (by linarith [h.exp]) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring
noncomputable def th (x : ℝ) := ∑ p ∈ primes x, log p.val
lemma th_eq (x : ℝ) : th x = θ (exp x) := by
  rw [th, theta]
  refine Finset.sum_bij (fun p _ => p.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
    (fun _ _ => rfl)
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨p.property.pos,
      Nat.le_floor ((log_le_iff_le_exp (by exact_mod_cast p.property.pos)).mp
        (mem_primes.mp hp))⟩, p.property⟩
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨h,hp⟩
    exact ⟨⟨p,hp⟩, mem_primes.mpr ((log_le_iff_le_exp
      (show (0:ℝ) < p by exact_mod_cast hp.pos)).mpr
      ((Nat.le_floor_iff (exp_pos _).le).mp (Finset.mem_Ioc.mp h).2)), rfl⟩
lemma th_mono : Monotone th :=
  fun _ _ h => by rw [th_eq, th_eq]; exact theta_mono (exp_le_exp.mpr h)
theorem pnt :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, |th x - exp x| ≤ exp (x - c * √x) := by
  have hc : (0:ℝ) < 1/10^6 := by norm_num
  refine ⟨_, hc, ?_⟩
  filter_upwards [(tendsto_sqrt_atTop.const_mul_atTop hc).eventually eventually_large,
    eventually_ge_atTop 0] with x h hx
  rw [th_eq]
  exact theta_estimate h (by rw [mul_pow, sq_sqrt hx]; ring)
end PrimeStandalone.NumberTheory.Beal.PrimeEstimate
end

/- Discrete Abel summation and interval identities. -/
noncomputable section
open Finset Filter
open scoped Topology ComplexConjugate
namespace SunLow

/- Finite summation by parts. All bounds include the endpoints even
when the interval contains no primes. -/

lemma telescope {E : Type*} [AddCommGroup E] (f : ℕ → E) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Ioc a b, (f i - f (i-1)) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ioc_succ_top hab, ih, Nat.add_sub_cancel]
    abel

lemma parts {E : Type*} [Ring E] (f g : ℕ → E) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Ioc a b, f i * g i =
      (∑ i ∈ Ioc a b, f i) * g b +
        ∑ i ∈ Ico a b, (∑ j ∈ Ioc a i, f j) * (g i - g (i+1)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ioc_succ_top hab, ih, sum_Ioc_succ_top hab, sum_Ico_succ_top hab]
    simp only [add_mul, mul_sub]
    abel

lemma by_parts {E : Type*} [NormedField E] (f g : ℕ → E) (v : ℕ → ℝ) {a b : ℕ}
    (hab : a ≤ b) {M : ℝ} (hm : 0 ≤ M)
    (hf : ∀ n ∈ Icc a b, ‖∑ j ∈ Ioc a n, f j‖ ≤ M)
    (hg : ∀ n ∈ Ico a b, ‖g n - g (n+1)‖ ≤ v (n+1) - v n) :
    ‖∑ i ∈ Ioc a b, f i * g i‖ ≤ M * (‖g b‖ + (v b - v a)) := by
  rw [parts f g hab, mul_add, ← sum_Ico_sub v hab, mul_sum]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hf b (mem_Icc.mpr ⟨hab,le_rfl⟩)) (norm_nonneg _)
  · apply sum_le_sum
    intro n hn
    rw [norm_mul]
    obtain ⟨h1,h2⟩ := mem_Ico.mp hn
    exact mul_le_mul (hf n (mem_Icc.mpr ⟨h1,h2.le⟩)) (hg n hn) (norm_nonneg _) hm

lemma with_decreasing {E : Type*} [NormedField E] (f g : ℕ → E) {a b : ℕ}
    (hab : a ≤ b) {M : ℝ} (hm : 0 ≤ M)
    (hf : ∀ n ∈ Icc a b, ‖∑ j ∈ Ioc a n, f j‖ ≤ M)
    (hg : ∀ n ∈ Ico a b, ‖g n - g (n+1)‖ ≤ ‖g n‖ - ‖g (n+1)‖) :
    ‖∑ i ∈ Ioc a b, f i * g i‖ ≤ M * ‖g a‖ := by
  have h := by_parts f g (fun n => -‖g n‖) hab hm hf (by
    intro n hn
    simpa only [neg_sub_neg] using hg n hn)
  simpa only [neg_sub_neg, add_sub_cancel] using h

def seg (a b : ℕ) := (Ioc a b).filter Nat.Prime
def A (n : ℕ) := Nat.primeCounting (n^2)
def T (n : ℕ) := Chebyshev.theta (n:ℝ)
def D (n : ℕ) : ℝ := (A n : ℝ) - A (n-1)
def W (n : ℕ) : ℝ := if n.Prime then n else 0
def U (n : ℕ) : ℝ := if n.Prime then Real.log n else 0
def E (n : ℕ) : ℝ := T n - n

lemma seg_sub {a b : ℕ} (_hab : a ≤ b) :
    seg a b = b.primesLE \ a.primesLE := by
  ext n
  simp [seg, Nat.primesLE_eq_filter_Icc_zero]
  grind

lemma seg_card {a b : ℕ} (hab : a ≤ b) :
    ((seg a b).card : ℝ) = (Nat.primeCounting b : ℝ) - Nat.primeCounting a := by
  have h : a.primesLE ⊆ b.primesLE := by
    simp only [Nat.primesLE_eq_filter_Icc_zero]
    exact filter_subset_filter _ (Icc_subset_Icc le_rfl hab)
  rw [seg_sub hab, card_sdiff_of_subset h, Nat.cast_sub (card_le_card h),
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]

lemma seg_theta {a b : ℕ} (hab : a ≤ b) :
    ∑ p ∈ seg a b, Real.log p = T b - T a := by
  have h : a.primesLE ⊆ b.primesLE := by
    simp only [Nat.primesLE_eq_filter_Icc_zero]
    exact filter_subset_filter _ (Icc_subset_Icc le_rfl hab)
  rw [seg_sub hab, sum_sdiff_eq_sub h, T, T,
    Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]

lemma sum_U {a b : ℕ} (hab : a ≤ b) :
    ∑ p ∈ Ioc a b, U p = T b - T a := by
  simpa only [seg, sum_filter, U] using seg_theta hab

lemma sum_error {a b : ℕ} (hab : a ≤ b) :
    ∑ p ∈ Ioc a b, (U p - 1) = E b - E a := by
  rw [sum_sub_distrib, sum_U hab, sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.cast_sub hab]
  unfold E
  ring

lemma sum_nat {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Ioc a b, (n:ℝ) = ((b:ℝ)^2 - (a:ℝ)^2 + (b-a:ℝ))/2 := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ioc_succ_top hab, ih]
    push_cast
    ring

lemma A_mono : Monotone A := fun _ _ h =>
  Nat.monotone_primeCounting (Nat.pow_le_pow_left h 2)

lemma D_nonneg (n : ℕ) : 0 ≤ D n :=
  sub_nonneg.mpr (Nat.cast_le.mpr (A_mono (Nat.sub_le n 1)))

lemma inc_size {n : ℕ} (hn : 0 < n) : D n ≤ 2 * n := by
  have h : (n-1)^2 ≤ n^2 := Nat.pow_le_pow_left (Nat.sub_le n 1) 2
  have hc := card_le_card (filter_subset Nat.Prime (Ioc ((n-1)^2) (n^2)))
  change (seg ((n-1)^2) (n^2)).card ≤ _ at hc
  rw [Nat.card_Ioc] at hc
  have hr : ((seg ((n-1)^2) (n^2)).card : ℝ) ≤ ((n^2 - (n-1)^2 : ℕ) : ℝ) := Nat.cast_le.mpr hc
  rw [seg_card h, Nat.cast_sub h, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hn, Nat.cast_one] at hr
  unfold D A
  linarith

lemma D_sum {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Ioc a b, D i = (A b:ℝ) - A a := telescope (fun i => (A i : ℝ)) hab

end SunLow
end

/- An effective PNT and the eventual size conditions. -/
noncomputable section
open Finset Filter
open scoped Topology ComplexConjugate
namespace SunLow

open Real
open PrimeStandalone.NumberTheory.Beal.PrimeEstimate (pnt th_eq)

def L (X : ℕ) := log (X:ℝ)
def K (X : ℕ) := Nat.log 2 X + 1
def M (X : ℕ) := 2 * A (7*X) + 1
def Z (X : ℕ) : ℝ := X / L X
def B (X : ℕ) : ℝ := X * Z X
def ε (X : ℕ) : ℝ := X / L X ^ 8

lemma theta_precise : ∀ᶠ n : ℕ in atTop, |E n| ≤ n / L n ^ 8 := by
  obtain ⟨c, hc, h⟩ := pnt
  have ht : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr := (tendsto_exp_mul_div_rpow_atTop (↑(16:ℕ)) c hc).eventually
    (eventually_ge_atTop 1)
  filter_upwards [ht.eventually h, ht.eventually (eventually_gt_atTop 0),
    ht.eventually (tendsto_sqrt_atTop.eventually hr), eventually_gt_atTop 0] with n hn hp hu hn0
  have hexp : exp (L n) = (n:ℝ) := exp_log (by exact_mod_cast hn0)
  rw [th_eq, exp_sub, hexp] at hn
  change |E n| ≤ _ at hn
  rw [rpow_natCast] at hu
  apply hn.trans
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hs : (√(L n)) ^ 16 = L n ^ 8 := by
    rw [show 16 = 2 * 8 by norm_num, pow_mul, sq_sqrt hp.le]
  rw [← hs]
  exact (one_le_div (by positivity)).mp hu

lemma pi_precise : ∀ᶠ n : ℕ in atTop,
    |(Nat.primeCounting n:ℝ) - T n / L n| ≤ (1/100000) * (n / L n) := by
  have h := Chebyshev.integral_theta_div_log_sq_isLittleO.bound (show (0:ℝ) < 1/100000 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 2] with n hh hn
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < log n := log_pos (by linarith)
  rw [Real.norm_eq_abs, norm_of_nonneg (by positivity : (0:ℝ) ≤ n / log n)] at hh
  have hp := Chebyshev.primeCounting_eq_theta_div_log_add_integral h2
  rw [Nat.floor_natCast] at hp
  rw [hp, T, L, add_sub_cancel_left]
  exact hh

structure Good (X : ℕ) : Prop where
  two : 2 ≤ X
  large : 100000000000000000000 ≤ L X
  grows : L X ^ 10 ≤ (X:ℝ)
  theta : ∀ n : ℕ, X ≤ n → |E n| ≤ n / L n ^ 8
  pi : ∀ n : ℕ, X ≤ n →
    |(Nat.primeCounting n:ℝ) - T n / L n| ≤ (1/100000) * (n / L n)

lemma good_eventually : ∀ᶠ X in atTop, Good X := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp theta_precise
  obtain ⟨b,hb⟩ := eventually_atTop.mp pi_precise
  have ht : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg := (tendsto_exp_div_rpow_atTop (↑(10:ℕ))).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop b, eventually_ge_atTop 2,
    ht.eventually (eventually_ge_atTop 100000000000000000000), ht.eventually hg] with X h1 h2 h3 h4 h5
  refine ⟨h3,h4,?_,fun n hn => ha n (h1.trans hn),fun n hn => hb n (h2.trans hn)⟩
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hl : 0 < L X := by linarith
  rw [rpow_natCast, show exp (L X) = (X:ℝ) from exp_log hx] at h5
  exact (one_le_div (by positivity)).mp h5

namespace Good
variable {X : ℕ} (h : Good X)
include h

lemma xp : (0:ℝ) < X := by exact_mod_cast (show 0 < X from lt_of_lt_of_le (by norm_num) h.two)
lemma lp : 0 < L X := by linarith [h.large]
lemma zp : 0 < Z X := div_pos h.xp h.lp
lemma bp : 0 < B X := mul_pos h.xp h.zp
lemma ep : 0 < ε X := div_pos h.xp (pow_pos h.lp 8)

lemma one_eps : 1 ≤ ε X := by
  rw [ε, one_le_div (pow_pos h.lp 8)]
  exact (pow_le_pow_right₀ (by linarith [h.large] : 1 ≤ L X) (by norm_num : 8 ≤ 10)).trans h.grows

lemma l_le : L X ≤ X := (log_le_sub_one_of_pos h.xp).trans (by linarith)

lemma k_bounds : L X ≤ K X ∧ (K X:ℝ) ≤ 3 * L X := by
  have hx0 : X ≠ 0 := by have := h.two; omega
  have lo : ((2:ℝ) ^ Nat.log 2 X) ≤ X := by exact_mod_cast Nat.pow_log_le_self 2 hx0
  have hi : (X:ℝ) < (2:ℝ)^K X := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  have hlo := log_le_log (by positivity) lo
  have hhi := log_le_log h.xp hi.le
  rw [log_pow] at hlo hhi
  have hll : (Nat.log 2 X : ℝ) * log 2 ≤ L X := hlo
  have hlh : L X ≤ (K X:ℝ) * log 2 := hhi
  have hk : (K X:ℝ) = Nat.log 2 X + (1:ℝ) := by simp [K]
  constructor
  · exact hlh.trans (mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9]))
  · have he := mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9] : 1/2 ≤ log 2)
      (by positivity : (0:ℝ) ≤ Nat.log 2 X)
    linarith [h.large]

lemma kp : 0 < (K X:ℝ) := h.lp.trans_le h.k_bounds.1
lemma kl : 100000000000000000000 ≤ (K X:ℝ) := h.large.trans h.k_bounds.1

lemma log_ge {n : ℕ} (hn : X ≤ n) : L X ≤ log n :=
  log_le_log h.xp (Nat.cast_le.mpr hn)

lemma log_le {n : ℕ} (hn : X ≤ n) (hu : n ≤ 7*X) : log n ≤ L X + 6 := by
  have he := log_le_log (h.xp.trans_le (Nat.cast_le.mpr hn)) (Nat.cast_le (α := ℝ) |>.mpr hu)
  rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) h.xp.ne'] at he
  unfold L
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<7)]

lemma theta1 {n : ℕ} (hn : X ≤ n) (hu : n ≤ 7*X) : |E n| ≤ 7 * ε X := by
  refine (h.theta n hn).trans ?_
  rw [ε, ← mul_div_assoc]
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (pow_pos h.lp 8)
    (pow_le_pow_left₀ h.lp.le (h.log_ge hn) 8)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hu) (pow_pos h.lp _).le)

lemma theta2 {n : ℕ} (hn : X ≤ n) (hu : n ≤ 7*X) :
    |E (n^2)| ≤ 49 * X * ε X := by
  have hsq : X ≤ n^2 := hn.trans (Nat.le_self_pow (by norm_num) n)
  refine (h.theta (n^2) hsq).trans ?_
  rw [ε, ← mul_div_assoc]
  have ht : (n:ℝ) ≤ 7 * X := by exact_mod_cast hu
  have hn2 : ((n^2:ℕ):ℝ) ≤ 49 * X * X := by
    rw [Nat.cast_pow]
    nlinarith [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ n) ht 2]
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg (n^2)) (pow_pos h.lp 8)
    (pow_le_pow_left₀ h.lp.le (h.log_ge hsq) 8)).trans
      (div_le_div_of_nonneg_right hn2 (pow_pos h.lp _).le)
end Good

end SunLow
end

/- Comparison of the prime weights with the increments of A. -/
noncomputable section
open Finset Filter
open scoped Topology ComplexConjugate
namespace SunLow

open Real

lemma square_step {n : ℕ} (hn : 2 ≤ n) :
    |D n * log n - (T (n^2) - T ((n-1)^2))/2| ≤ 4 := by
  have hp : (1:ℝ) ≤ (n-1:ℕ) := by exact_mod_cast (show 1 ≤ n-1 by omega)
  have hn0 : 0 < ((n-1:ℕ):ℝ) := by linarith
  have hn1 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hab : (n-1)^2 ≤ n^2 := Nat.pow_le_pow_left (Nat.sub_le n 1) _
  have low : D n * (2 * log (n-1:ℕ)) ≤ T (n^2) - T ((n-1)^2) := by
    rw [← seg_theta hab]
    have e : D n = ((seg ((n-1)^2) (n^2)).card : ℝ) := (seg_card hab).symm
    rw [e, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    have hlt := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have he := log_le_log (pow_pos hn0 2) (show ((n-1:ℕ):ℝ)^2 ≤ p by exact_mod_cast hlt.le)
    simpa only [log_pow, Nat.cast_ofNat] using he
  have high : T (n^2) - T ((n-1)^2) ≤ D n * (2 * log n) := by
    rw [← seg_theta hab]
    have e : D n = ((seg ((n-1)^2) (n^2)).card : ℝ) := (seg_card hab).symm
    rw [e, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    have hle := (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
    have he := log_le_log hp0 (show (p:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast hle)
    simpa only [log_pow, Nat.cast_ofNat] using he
  have diff : log n - log (n-1:ℕ) ≤ 1 / (n-1:ℕ) := by
    rw [← log_div hn1.ne' hn0.ne']
    apply (log_le_sub_one_of_pos (div_pos hn1 hn0)).trans
    rw [div_sub_one hn0.ne', Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    simp
  have db := mul_le_mul_of_nonneg_left diff (D_nonneg n)
  have up : D n * (1 / (n-1:ℕ)) ≤ 4 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hn0, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have ht : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith [inc_size (by omega : 0 < n)]
  rw [abs_le]
  constructor <;> linarith

lemma square_sum {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    |(∑ i ∈ Ioc a b, D i * log i) - (T (b^2) - T (a^2))/2| ≤ 4 * (b-a:ℝ) := by
  have ht := telescope (fun i => T (i^2)) hab
  rw [← ht, sum_div, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ Ioc a b, (4:ℝ) := by
      exact sum_le_sum fun i hi => square_step (ha.trans (mem_Ioc.mp hi).1.le)
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.cast_sub hab, mul_comm]

namespace Good
variable {X : ℕ} (h : Good X)
include h

lemma wsum {a b : ℕ} (ha : X ≤ a) (hab : a ≤ b) (hb : b ≤ 7*X) :
    |(∑ i ∈ Ioc a b, W i * log i) - ((b:ℝ)^2 - (a:ℝ)^2 + (b-a:ℝ))/2|
      ≤ 196 * X * ε X := by
  have hs : ∀ n ∈ Icc a b, ‖∑ i ∈ Ioc a n, (U i - 1)‖ ≤ 14 * ε X := by
    intro n hn
    obtain ⟨han,hnb⟩ := mem_Icc.mp hn
    rw [sum_error han, Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [h.theta1 (ha.trans han) (hnb.trans hb), h.theta1 ha (hab.trans hb)])
  have hp := h.ep
  have hc := by_parts (fun i => U i - 1) (fun i => (i:ℝ)) (fun i => (i:ℝ)) hab
    (by positivity) hs (fun n _ => by simp)
  have he : (∑ i ∈ Ioc a b, W i * log i) - ((b:ℝ)^2 - (a:ℝ)^2 + (b-a:ℝ))/2 =
      ∑ i ∈ Ioc a b, (U i - 1) * (i:ℝ) := by
    rw [← sum_nat hab, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hpr : i.Prime <;> simp [W, U, hpr]
    ring
  rw [he, ← Real.norm_eq_abs]
  refine hc.trans ?_
  rw [Real.norm_of_nonneg (Nat.cast_nonneg b)]
  have hb' : (b:ℝ) ≤ 7 * X := by exact_mod_cast hb
  nlinarith [mul_le_mul_of_nonneg_right hb' hp.le, mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hp.le]

lemma log_bias {a b : ℕ} (ha : X ≤ a) (hab : a ≤ b) (hb : b ≤ 7*X) :
    ‖∑ i ∈ Ioc a b, (W i - D i) * log i‖ ≤ 300 * X * ε X := by
  simp only [sub_mul, sum_sub_distrib, Real.norm_eq_abs]
  have hp := h.ep
  have hb' : (b:ℝ) ≤ 7 * X := by exact_mod_cast hb
  have hx := le_mul_of_one_le_right h.xp.le h.one_eps
  have he1 := abs_le.mp (h.theta2 ha (hab.trans hb))
  have he2 := abs_le.mp (h.theta2 (ha.trans hab) hb)
  unfold E at he1 he2
  rw [Nat.cast_pow] at he1 he2
  have he3 := abs_le.mp (h.wsum ha hab hb)
  have he4 := abs_le.mp (square_sum (h.two.trans ha) hab)
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a]

/-- Weights p turn the point process A(p) into uniform mass at low resolution. -/
lemma bias {a b : ℕ} (ha : X ≤ a) (hab : a ≤ b) (hb : b ≤ 7*X) :
    |(∑ i ∈ Ioc a b, W i) - ((A b:ℝ) - A a)| ≤ 300 * X * ε X := by
  have hp := h.ep
  have hs := with_decreasing (fun i => (W i - D i) * log i) (fun i => (log i)⁻¹) hab
    (M := 300 * X * ε X) (by positivity)
    (fun n hn => h.log_bias ha (mem_Icc.mp hn).1 ((mem_Icc.mp hn).2.trans hb)) (by
      intro n hn
      have h1 := h.lp.trans_le (h.log_ge (ha.trans (mem_Ico.mp hn).1))
      have h2 : log n ≤ log (↑(n+1:ℕ)) := log_le_log
        (h.xp.trans_le (Nat.cast_le.mpr (ha.trans (mem_Ico.mp hn).1))) (by simp)
      have h3 := (inv_le_inv₀ (h1.trans_le h2) h1).mpr h2
      rw [Real.norm_of_nonneg (sub_nonneg.mpr h3), Real.norm_of_nonneg (inv_pos.mpr h1).le,
        Real.norm_of_nonneg (inv_pos.mpr (h1.trans_le h2)).le])
  have he : (∑ i ∈ Ioc a b, W i) - ((A b:ℝ) - A a) =
      ∑ i ∈ Ioc a b, (W i - D i) * log i * (log i)⁻¹ := by
    rw [← D_sum hab, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi0 := h.lp.trans_le (h.log_ge (ha.trans (mem_Ioc.mp hi).1.le))
    rw [mul_assoc, mul_inv_cancel₀ hi0.ne', mul_one]
  rw [he, ← Real.norm_eq_abs]
  refine hs.trans (mul_le_of_le_one_right (by positivity) ?_)
  have hl := h.large.trans (h.log_ge ha)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (show 0 ≤ log a by linarith))]
  exact inv_le_one_of_one_le₀ (by linarith)
end Good

end SunLow
end

/- Endpoint separation and the sizes of the three prime intervals. -/
noncomputable section
open Finset Filter
open scoped Topology ComplexConjugate
namespace SunLow

open Real

def P (X : ℕ) := seg (5*X) (7*X)
def Q (X : ℕ) := seg (3*X) (4*X)
def R (X : ℕ) := seg (4*X) (5*X)
def Q' (X : ℕ) := seg (3*X + X/10) (4*X)

lemma Q'_sub (X : ℕ) : Q' X ⊆ Q X := by
  unfold Q' Q seg
  exact filter_subset_filter _ (Ioc_subset_Ioc (by omega) le_rfl)

namespace Good
variable {X : ℕ} (h : Good X)
include h

lemma small : 1000000 * ε X ≤ X := by
  rw [ε, ← mul_div_assoc, div_le_iff₀ (pow_pos h.lp _), mul_comm]
  have hl : 1000000 ≤ L X ^ 8 := le_trans (by linarith [h.large] : 1000000 ≤ L X)
    (le_self_pow₀ (by linarith [h.large]) (by norm_num))
  exact mul_le_mul_of_nonneg_left hl h.xp.le

lemma ez : ε X ≤ Z X := div_le_div_of_nonneg_left h.xp.le h.lp
  (le_self_pow₀ (by linarith [h.large]) (by norm_num))

lemma zl : Z X * L X = X := div_mul_cancel₀ _ h.lp.ne'
lemma bl : B X * L X = (X:ℝ)^2 := by rw [B, mul_assoc, h.zl, sq]
lemma one_b : 1 ≤ B X := one_le_mul_of_one_le_of_one_le
  (by exact_mod_cast (show 1 ≤ X from le_trans (by norm_num) h.two)) (h.one_eps.trans h.ez)

lemma lognear {n : ℕ} (hn : X ≤ n) (hu : n ≤ 7*X) :
    log n ≤ 1.00001 * L X := by linarith [h.log_le hn hu, h.large]

lemma approxA {n : ℕ} (hn : X ≤ n) (hu : n ≤ 7*X) :
    |(A n : ℝ) * L X - (n:ℝ)^2 / 2| ≤ 0.01 * (X:ℝ)^2 := by
  have hp := h.pi (n^2) (hn.trans (Nat.le_self_pow (by norm_num) n))
  have hl := h.log_ge hn
  have hln : 0 < 2 * log n := by linarith [h.lp]
  have hv : L (n^2) = 2 * log n := by simp [L, Nat.cast_pow, log_pow]
  rw [hv, Nat.cast_pow, show (Nat.primeCounting (n^2):ℝ) - T (n^2) / (2 * log n) = ((A n:ℝ) * (2 * log n) - T (n^2)) / (2 * log n) by
    rw [sub_div, mul_div_cancel_right₀ _ hln.ne']; rfl] at hp
  have he := h.theta2 hn hu
  unfold E at he
  rw [Nat.cast_pow] at he
  have hx : (n:ℝ) ≤ 7*X := by exact_mod_cast hu
  have hn2 : (n:ℝ)^2 ≤ 49 * (X:ℝ)^2 := by
    nlinarith [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ n) hx 2]
  have heps := mul_le_mul_of_nonneg_left h.small h.xp.le
  have hpp : |(A n:ℝ) * (2 * log n) - T (n^2)| ≤ 1/100000 * (n:ℝ)^2 := by
    rw [abs_div, abs_of_pos hln, ← mul_div_assoc] at hp
    exact (div_le_div_iff_of_pos_right hln).mp hp
  have hlow := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (A n))
  have hupp := mul_le_mul_of_nonneg_left (h.lognear hn hu) (Nat.cast_nonneg (α := ℝ) (A n))
  rw [abs_le] at he hpp ⊢
  constructor <;> linarith [sq_nonneg (X:ℝ)]

lemma card_bounds {a b : ℕ} (ha : X ≤ a) (hab : a ≤ b) (hb : b ≤ 7*X) :
    |((seg a b).card:ℝ) * L X - (b-a:ℝ)| ≤ 0.001 * X := by
  have hlo : ((seg a b).card:ℝ) * L X ≤ T b - T a := by
    rw [← seg_theta hab, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun n hn => h.log_ge (ha.trans (mem_Ioc.mp (mem_filter.mp hn).1).1.le)
  have hhi : T b - T a ≤ ((seg a b).card:ℝ) * (1.00001 * L X) := by
    rw [← seg_theta hab, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro n hn
    obtain ⟨han,hnb⟩ := mem_Ioc.mp (mem_filter.mp hn).1
    exact h.lognear (ha.trans han.le) (hnb.trans hb)
  have he := abs_le.mp (h.theta1 ha (hab.trans hb))
  have he' := abs_le.mp (h.theta1 (ha.trans hab) hb)
  have hbb : (b:ℝ) ≤ 7*X := by exact_mod_cast hb
  unfold E at he he'
  rw [abs_le]
  constructor <;> linarith [h.small,h.xp,Nat.cast_nonneg (α := ℝ) a]

lemma counts :
    (↑(P X).card : ℝ) ≤ 2.001 * Z X ∧
    (↑(Q X).card : ℝ) ≤ 1.001 * Z X ∧
    (↑(R X).card : ℝ) ≤ 1.001 * Z X ∧
    0.899 * Z X ≤ (↑(Q' X).card : ℝ) ∧
    0.999 * Z X ≤ (↑(R X).card : ℝ) := by
  have hP := abs_le.mp (h.card_bounds (show X ≤ 5*X by omega) (b:=7*X) (by omega) le_rfl)
  have hQ := abs_le.mp (h.card_bounds (show X ≤ 3*X by omega) (b:=4*X) (by omega) (by omega))
  have hR := abs_le.mp (h.card_bounds (show X ≤ 4*X by omega) (b:=5*X) (by omega) (by omega))
  have hQ' := abs_le.mp (h.card_bounds (show X ≤ 3*X+X/10 by omega) (b:=4*X) (by omega) (by omega))
  have ht : 10 * ((X/10:ℕ):ℝ) ≤ X := by exact_mod_cast Nat.mul_div_le X 10
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add] at hP hQ hR hQ'
  unfold P Q R Q'
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply (mul_le_mul_iff_left₀ h.lp).mp <;> linarith [h.zl]

lemma at_scale (c : ℕ) (hc : 1 ≤ c) (hc' : c ≤ 7) :
    |(A (c*X):ℝ) - (c:ℝ)^2 / 2 * B X| ≤ 0.01 * B X := by
  have he := h.approxA (show X ≤ c*X by simpa using Nat.mul_le_mul_right X hc)
    (Nat.mul_le_mul_right X hc')
  rw [Nat.cast_mul, mul_pow] at he
  apply (mul_le_mul_iff_left₀ h.lp).mp
  rw [← abs_of_pos h.lp, ← abs_mul, abs_of_pos h.lp]
  rw [sub_mul, mul_assoc _ (B X), mul_assoc _ (B X), h.bl]
  rw [show (c:ℝ)^2 / 2 * (X:ℝ)^2 = (c:ℝ)^2 * (X:ℝ)^2 / 2 by ring]
  exact he

lemma modulus : 48.9 * B X ≤ (M X:ℝ) ∧ (M X:ℝ) ≤ 51 * B X := by
  have hp := abs_le.mp (h.at_scale 7 (by decide) (by decide))
  norm_num at hp
  unfold M
  push_cast
  constructor <;> linarith [h.one_b]

lemma separated {q r : ℕ} (hq : q ∈ Q' X) (hr : r ∈ R X) :
    (A (5*X):ℝ) + (M X:ℝ)/1000 ≤ (A q:ℝ) + A r ∧
    (A q:ℝ) + A r + (M X:ℝ)/1000 ≤ A (7*X) := by
  obtain ⟨hq1,hq2⟩ := mem_Ioc.mp (mem_filter.mp hq).1
  obtain ⟨hr1,hr2⟩ := mem_Ioc.mp (mem_filter.mp hr).1
  have hu := abs_le.mp (h.at_scale 5 (by decide) (by decide))
  have hv := abs_le.mp (h.at_scale 4 (by decide) (by decide))
  have hw := abs_le.mp (h.at_scale 7 (by decide) (by decide))
  norm_num at hu hv hw
  have hqt := abs_le.mp (h.approxA (show X ≤ q by omega) (by omega))
  have hlq : 3.1 * X ≤ (q:ℝ) := by
    have : 31 * (X:ℝ) ≤ 10 * q := by exact_mod_cast (show 31 * X ≤ 10 * q by omega)
    linarith
  have hsq := pow_le_pow_left₀ (by positivity) hlq 2
  have hqa : 4.79 * B X ≤ (A q:ℝ) := by
    apply (mul_le_mul_iff_left₀ h.lp).mp
    rw [mul_assoc, h.bl]
    linarith [sq_nonneg (X:ℝ)]
  have hm := h.modulus.2
  constructor
  · have har : (A (4*X):ℝ) ≤ A r := by exact_mod_cast A_mono hr1.le
    linarith [h.bp]
  · have har : (A r:ℝ) ≤ A (5*X) := by exact_mod_cast A_mono hr2
    have haq : (A q:ℝ) ≤ A (4*X) := by exact_mod_cast A_mono hq2
    linarith [h.bp]
end Good

end SunLow
end

/- Characters, geometric sums and scale separation. -/
noncomputable section
open Finset Filter
open scoped Topology ComplexConjugate
namespace SunLow

def z (X : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (M X : ℂ))
def wave (X t n : ℕ) := (z X ^ t) ^ n
def rot (X u v : ℕ) := z X ^ u * conj (z X ^ v)

lemma mp (X : ℕ) : 0 < M X := by unfold M; omega
lemma mr (X : ℕ) : 0 < (M X:ℝ) := by exact_mod_cast mp X

lemma root (X : ℕ) : IsPrimitiveRoot (z X) (M X) :=
  Complex.isPrimitiveRoot_exp _ (mp X).ne'

lemma zpow (X t : ℕ) : z X ^ t =
    Complex.exp (Complex.I * ((2 * Real.pi * t / (M X:ℝ) : ℝ):ℂ)) := by
  unfold z
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

lemma zn (X : ℕ) : ‖z X‖ = 1 := by
  rw [← pow_one (z X), zpow, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

lemma wn (X t n : ℕ) : ‖wave X t n‖ = 1 := by simp [wave, norm_pow, zn]
lemma rn (X u v : ℕ) : ‖rot X u v‖ = 1 := by simp [rot, norm_pow, zn]

lemma pow_rot (X u v t : ℕ) :
    rot X u v ^ t = wave X t u * conj (wave X t v) := by
  rw [rot, mul_pow, ← map_pow, wave, wave, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    mul_comm u t, mul_comm v t]

lemma z_upper (X t : ℕ) : ‖z X ^ t - 1‖ ≤ 8 * t / (M X:ℝ) := by
  rw [zpow]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 2 * Real.pi * t / M X)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four] : 2 * Real.pi ≤ 8)
      (Nat.cast_nonneg _)) (mr _).le

lemma z_lower {X t : ℕ} (ht : 2 * t ≤ M X) : 4 * (t:ℝ) / M X ≤ ‖z X ^ t - 1‖ := by
  rw [zpow, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hm := mr X
  have hp := Real.pi_pos
  have ht' : 2 * (t:ℝ) ≤ M X := by exact_mod_cast ht
  have he : 2 * Real.pi * t / M X / 2 ≤ Real.pi / 2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [div_le_iff₀ hm]
    linarith [mul_le_mul_of_nonneg_left ht' hp.le]
  calc
    _ = 2 * (2 / Real.pi * (2 * Real.pi * t / M X / 2)) := by field_simp; ring
    _ ≤ 2 * Real.sin (2 * Real.pi * t / M X / 2) :=
      mul_le_mul_of_nonneg_left (Real.mul_le_sin (by positivity) he) (by norm_num)
    _ ≤ _ := le_abs_self _

lemma unit_var {w : ℂ} (hw : ‖w‖ = 1) {a b : ℕ} (hab : a ≤ b) :
    ‖w^b - w^a‖ ≤ ‖w - 1‖ * ((b:ℝ) - a) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    have he : ‖w^(b+1) - w^b‖ = ‖w - 1‖ := by
      rw [pow_succ, ← mul_sub_one, norm_mul, norm_pow, hw, one_pow, one_mul]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (w^b) _).trans
    rw [he, Nat.cast_succ]
    linarith

lemma wave_var (X t : ℕ) {a b : ℕ} (hab : a ≤ b) :
    ‖wave X t b - wave X t a‖ ≤ (8 * t / (M X:ℝ)) * ((b:ℝ)-a) := by
  unfold wave
  have he := unit_var (show ‖z X ^ t‖ = 1 by simp [norm_pow, zn]) hab
  exact he.trans (mul_le_mul_of_nonneg_right (z_upper X t) (sub_nonneg.mpr (by exact_mod_cast hab)))

lemma geom_interval {a b : ℕ} (hab : a ≤ b) (w : ℂ) :
    (∑ i ∈ Ioc a b, w^i) * (w-1) = w^(b+1) - w^(a+1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ioc_succ_top hab, add_mul, ih, pow_succ w (b+1)]
    ring

lemma uniform_bound {X t a b : ℕ} (hab : a ≤ b) (ht : 2*t ≤ M X) :
    ‖∑ i ∈ Ioc a b, wave X t i‖ * t ≤ M X := by
  have hw : ‖z X ^ t‖ = 1 := by simp [norm_pow, zn]
  have he := congrArg norm (geom_interval hab (z X ^ t))
  rw [norm_mul] at he
  have hu := (le_of_eq he).trans (norm_sub_le _ _)
  rw [norm_pow (z X ^ t) (b+1), norm_pow (z X ^ t) (a+1), hw, one_pow, one_pow] at hu
  have hq := (mul_le_mul_of_nonneg_left (z_lower ht)
    (norm_nonneg (∑ i ∈ Ioc a b, wave X t i))).trans hu
  rw [← mul_div_assoc, div_le_iff₀ (mr X)] at hq
  linarith [mr X]

namespace Good
variable {X : ℕ} (h : Good X)
include h

lemma exponential_margin :
    100000000 * (X:ℝ) * ε X * (K X:ℝ)^2 ≤ M X := by
  have hp := h.ep
  have hl := h.lp
  have h1 : 1000000000 ≤ L X ^ 5 :=
    le_trans (by linarith [h.large] : 1000000000 ≤ L X)
      (le_self_pow₀ (by linarith [h.large]) (by norm_num))
  have h2 := pow_le_pow_left₀ (by positivity) h.k_bounds.2 2
  have h3 : 100000000 * (K X:ℝ)^2 ≤ L X ^ 7 := by
    rw [show (7:ℕ)=5+2 by decide, pow_add]
    linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (L X)),sq_nonneg (L X)]
  calc
    _ = (X:ℝ) * ε X * (100000000 * (K X:ℝ)^2) := by ring
    _ ≤ (X:ℝ) * ε X * L X ^ 7 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = B X := by unfold B ε Z; field_simp
    _ ≤ M X := by linarith [h.modulus.1, h.bp]

lemma freq_range : 2*K X ≤ M X := by
  have h1 : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X from le_trans (by norm_num) h.two)
  have h2 := one_le_mul_of_one_le_of_one_le h1 h.one_eps
  have h3 : 1 ≤ (K X:ℝ) := by linarith [h.kl]
  have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (K X:ℝ))
  have h5 := le_self_pow₀ h3 (by norm_num : (2:ℕ) ≠ 0)
  have : 2 * (K X:ℝ) ≤ (M X:ℝ) := by linarith [h.exponential_margin]
  exact_mod_cast this
end Good

end SunLow
end

/- Comparison with the full integer measure, allowing flat spots and jumps in A. -/
noncomputable section
open Finset Filter
open scoped Topology ComplexConjugate
namespace SunLow

def weighted (X t a b : ℕ) : ℂ := ∑ i ∈ Ioc a b, (W i:ℂ) * wave X t (A i)
def uniform (X t a b : ℕ) : ℂ := ∑ i ∈ Ioc (A a) (A b), wave X t i
def S (X t : ℕ) (s : Finset ℕ) : ℂ := ∑ p ∈ s, wave X t (A p)

lemma split_jumps {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℂ) :
    ∑ n ∈ Ioc a b, ∑ j ∈ Ioc (A (n-1)) (A n), f j =
      ∑ j ∈ Ioc (A a) (A b), f j := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [sum_Ioc_succ_top h, ih, Nat.add_sub_cancel,
      sum_Ioc_consecutive _ (A_mono h) (A_mono (Nat.le_succ _))]

lemma jump {X t n : ℕ} (hn : n ≤ 7*X) (hn' : 0 < n) :
    ‖(D n : ℂ) * wave X t (A n) -
      ∑ j ∈ Ioc (A (n-1)) (A n), wave X t j‖ ≤
        14 * X * (8 * t / (M X:ℝ)) * D n := by
  have hD : ((Ioc (A (n-1)) (A n)).card : ℝ) = D n := by
    rw [Nat.card_Ioc, Nat.cast_sub (A_mono (Nat.sub_le n 1))]
    rfl
  have h1 : (D n : ℂ) * wave X t (A n) =
      ∑ _j ∈ Ioc (A (n-1)) (A n), wave X t (A n) := by
    rw [← hD, sum_const, nsmul_eq_mul, Complex.ofReal_natCast]
  rw [h1, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Ioc (A (n-1)) (A n), (8 * t / (M X:ℝ)) * D n := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hj1,hj2⟩ := mem_Ioc.mp hj
      exact (wave_var X t hj2).trans (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (Nat.cast_le.mpr hj1.le) _) (by positivity))
    _ ≤ _ := by
      have hl : (n:ℝ) ≤ 7 * X := by exact_mod_cast hn
      have hs : D n ≤ 14 * X := by linarith [inc_size hn']
      rw [sum_const, nsmul_eq_mul, hD, mul_assoc (14 * _)]
      exact mul_le_mul_of_nonneg_right hs (mul_nonneg (by positivity) (D_nonneg _))

lemma variation_estimate {X t a b : ℕ} (hb : b ≤ 7*X) :
    8 * (t:ℝ) / M X * ((A b:ℝ) - A a) ≤ 8 * t := by
  have hp := mr X
  have hu : (A b:ℝ) ≤ M X := by
    exact_mod_cast (show A b ≤ M X by have := A_mono hb; unfold M; omega)
  calc
    _ ≤ 8 * (t:ℝ) / M X * M X := mul_le_mul_of_nonneg_left
      ((sub_le_self _ (Nat.cast_nonneg _)).trans hu) (by positivity)
    _ = _ := div_mul_cancel₀ _ hp.ne'

lemma jumping {X a b : ℕ} (hab : a ≤ b) (hb : b ≤ 7*X) (t : ℕ) :
    ‖(∑ i ∈ Ioc a b, (D i:ℂ) * wave X t (A i)) - uniform X t a b‖ ≤
      14 * (X:ℝ) * (8 * t) := by
  rw [uniform, ← split_jumps hab, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ Ioc a b, 14 * X * (8 * t / (M X:ℝ)) * D n := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
      exact jump (h2.trans hb) (by omega)
    _ ≤ _ := by
      rw [← mul_sum, D_sum hab, mul_assoc (14 * _)]
      exact mul_le_mul_of_nonneg_left (variation_estimate hb) (by positivity)

namespace Good
variable {X : ℕ} (h : Good X)
include h

lemma weighted_error {a b : ℕ} (ha : X ≤ a) (hab : a ≤ b) (hb : b ≤ 7*X) (t : ℕ) :
    ‖weighted X t a b - ∑ i ∈ Ioc a b, (D i:ℂ) * wave X t (A i)‖ ≤
      300 * X * ε X * (1 + 8 * t) := by
  have hp := h.ep
  have hf : ∀ n ∈ Icc a b, ‖∑ j ∈ Ioc a n, ((W j:ℂ) - D j)‖ ≤ 300 * X * ε X := by
    intro n hn
    obtain ⟨han,hnb⟩ := mem_Icc.mp hn
    simp only [← Complex.ofReal_sub, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      sum_sub_distrib, D_sum han]
    exact h.bias ha han (hnb.trans hb)
  have hs := by_parts (fun i => (W i:ℂ) - D i) (fun i => wave X t (A i))
    (fun n => (8 * t / (M X:ℝ)) * A n) hab (by positivity) hf (by
      intro n _
      rw [norm_sub_rev, ← mul_sub]
      exact wave_var X t (A_mono (Nat.le_succ _)))
  rw [weighted, ← sum_sub_distrib]
  simp only [← sub_mul]
  refine hs.trans ?_
  rw [wn, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (variation_estimate hb) _) (by positivity)

lemma fourier {a b t : ℕ} (ha : X ≤ a) (hab : a ≤ b) (hb : b ≤ 7*X) (ht : t ≤ K X) :
    ‖weighted X t a b - uniform X t a b‖ * (K X:ℝ) ≤ (M X:ℝ)/10000 := by
  have he := (norm_sub_le_norm_sub_add_norm_sub (weighted X t a b)
    (∑ i ∈ Ioc a b, (D i:ℂ) * wave X t (A i)) (uniform X t a b)).trans
      (add_le_add (h.weighted_error ha hab hb t) (jumping hab hb t))
  have hke : 1 ≤ (K X:ℝ) := by linarith [h.kl]
  have htr : (t:ℝ) ≤ K X := by exact_mod_cast ht
  have hp := h.ep
  have he1 := mul_le_mul_of_nonneg_left
    (show 1+8*(t:ℝ) ≤ 9 * K X by linarith) (by positivity : 0 ≤ 300 * X * ε X)
  have he2 := mul_le_mul_of_nonneg_left htr (by positivity : (0:ℝ) ≤ X)
  have he3 := mul_le_mul_of_nonneg_left h.one_eps (by positivity : (0:ℝ) ≤ X * K X)
  have hb' : ‖weighted X t a b - uniform X t a b‖ ≤ 3000 * X * ε X * K X := by
    linarith [show (0:ℝ) ≤ X * ε X * K X by positivity]
  linarith [mul_le_mul_of_nonneg_right hb' h.kp.le,h.exponential_margin,mr X]
end Good

end SunLow
end

/- Decay for each unweighted sum and the product. -/
noncomputable section
open Finset Filter
open scoped Topology ComplexConjugate
namespace SunLow

def F (X t : ℕ) : ℂ := S X t (P X) * conj (S X t (Q X)) * conj (S X t (R X))

lemma recip_var {n : ℕ} (hn : 0 < (n:ℝ)) :
    ‖(n:ℂ)⁻¹ - ((n+1:ℕ):ℂ)⁻¹‖ ≤ ‖(n:ℂ)⁻¹‖ - ‖((n+1:ℕ):ℂ)⁻¹‖ := by
  have h1 : (n:ℝ) ≤ (↑(n+1:ℕ)) := by simp
  have h2 := (inv_le_inv₀ (hn.trans_le h1) hn).mpr h1
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr h2),
    Real.norm_of_nonneg (inv_pos.mpr hn).le, Real.norm_of_nonneg (inv_pos.mpr (hn.trans_le h1)).le]
  exact le_rfl

lemma series_bound (k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ Ico 1 k, (1:ℝ) / (i:ℝ)^2 ≤ 2 := by
  let v : ℕ → ℝ := fun i => -(2/(i:ℝ))
  calc
    _ ≤ ∑ i ∈ Ico 1 k, (v (i+1) - v i) := by
      refine sum_le_sum fun i hi => ?_
      have hp : (1:ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
      have hp' : 0 < (i:ℝ) := by linarith
      unfold v
      rw [Nat.cast_succ]
      field_simp
      linarith
    _ ≤ _ := by
      rw [sum_Ico_sub _ hk]
      simp only [v,Nat.cast_one,div_one]
      linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg (α := ℝ) k)]

namespace Good
variable {X : ℕ} (h : Good X)
include h

lemma weighted_decay {a b t : ℕ} (ha : X ≤ a) (hab : a ≤ b) (hb : b ≤ 7*X) (ht : t ≤ K X) :
    ‖weighted X t a b‖ * t ≤ 2 * M X := by
  have ht' : (t:ℝ) ≤ K X := by exact_mod_cast ht
  have heu := uniform_bound (A_mono hab)
    (show 2*t ≤ M X by exact (Nat.mul_le_mul_left _ ht).trans h.freq_range)
  change ‖uniform X t a b‖ * t ≤ M X at heu
  have he := (mul_le_mul_of_nonneg_left ht'
    (norm_nonneg (weighted X t a b - uniform X t a b))).trans (h.fourier ha hab hb ht)
  have hh := norm_le_norm_sub_add (weighted X t a b) (uniform X t a b)
  linarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg t),mr X]

lemma decay {a b t : ℕ} (ha : X ≤ a) (hab : a ≤ b) (hb : b ≤ 7*X) (ht : t ≤ K X) :
    ‖S X t (seg a b)‖ * t ≤ 110 * Z X := by
  have hp := h.bp
  have ha' := h.xp.trans_le (Nat.cast_le.mpr ha)
  have hv : ∀ n ∈ Icc a b,
      ‖∑ i ∈ Ioc a n, (W i:ℂ) * wave X t (A i) * t‖ ≤ 2 * (M X:ℝ) := by
    intro n hn
    rw [← sum_mul, norm_mul, Complex.norm_natCast]
    exact h.weighted_decay ha (mem_Icc.mp hn).1 ((mem_Icc.mp hn).2.trans hb) ht
  have hd := with_decreasing (fun i => (W i:ℂ) * wave X t (A i) * t)
    (fun i => (i:ℂ)⁻¹) hab (by positivity) hv (fun n hn =>
      recip_var (ha'.trans_le (Nat.cast_le.mpr (mem_Ico.mp hn).1)))
  have he : S X t (seg a b) * t =
      ∑ i ∈ Ioc a b, (W i:ℂ) * wave X t (A i) * t * (i:ℂ)⁻¹ := by
    rw [S, seg, sum_filter, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have hi' : (i:ℂ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp hi).1.ne_zero
    by_cases hpr : i.Prime
    · simp only [W, if_pos hpr, Complex.ofReal_natCast]
      field_simp
    · simp [W, hpr]
  rw [← he, norm_mul, Complex.norm_natCast, norm_inv, Complex.norm_natCast] at hd
  refine hd.trans ?_
  rw [← div_eq_mul_inv, div_le_iff₀ ha']
  have he' := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr ha) h.zp.le
  have hm := h.modulus.2
  unfold B at hm hp
  linarith

lemma triple_decay {t : ℕ} (ht : t ≤ K X) (ht0 : 0 < t) :
    (t:ℝ) * ‖F X t‖ ≤ 1400000 * Z X ^ 3 * (1 / (t:ℝ)^2) := by
  have hp := h.zp
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht0
  have p : ‖S X t (P X)‖ * t ≤ 110 * Z X :=
    h.decay (by omega) (by omega) (by omega) ht
  have q : ‖S X t (Q X)‖ * t ≤ 110 * Z X :=
    h.decay (by omega) (by omega) (by omega) ht
  have r : ‖S X t (R X)‖ * t ≤ 110 * Z X :=
    h.decay (by omega) (by omega) (by omega) ht
  have hq := mul_le_mul (mul_le_mul p q (by positivity) (by positivity)) r
    (by positivity) (by positivity)
  rw [F,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj,← mul_div_assoc,mul_one,
    le_div_iff₀ (by positivity)]
  linarith [pow_pos hp 3]
end Good

end SunLow
end

/- Positivity of the finite Fejér mean. -/
noncomputable section
open Finset Filter
open scoped Topology ComplexConjugate
namespace SunLow

/- Unnormalized Fejér means, mass k on a circle of normalized length one. -/

def ces (k : ℕ) (f : ℕ → ℂ) : ℝ :=
  k * (f 0).re + ∑ i ∈ Ico 1 k, 2 * ((k:ℝ) - i) * (f i).re

def kernel (k : ℕ) (w : ℂ) : ℝ := ‖∑ i ∈ range k, w^i‖ ^ 2

lemma ces_sum {α : Type*} (k : ℕ) (s : Finset α) (f : α → ℕ → ℂ) :
    ces k (fun i => ∑ x ∈ s, f x i) = ∑ x ∈ s, ces k (f x) := by
  unfold ces
  simp only [Complex.re_sum, mul_sum, sum_add_distrib]
  rw [sum_comm (s := Ico 1 k)]

lemma ces_scale (k : ℕ) (r : ℝ) (f : ℕ → ℂ) :
    ces k (fun i => (r:ℂ) * f i) = r * ces k f := by
  simp only [ces,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    mul_add,mul_sum]
  congr 1
  · ring
  · exact sum_congr rfl fun i _ => by ring

lemma ces_sub (k : ℕ) (f g : ℕ → ℂ) :
    ces k (fun i => f i - g i) = ces k f - ces k g := by
  simp only [ces, Complex.sub_re, mul_sub, sum_sub_distrib]
  ring

lemma ces_succ {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℂ) :
    ces (k+1) f = ces k f + (f 0).re + 2 * ∑ i ∈ Ico 1 (k+1), (f i).re := by
  have hs : ∑ i ∈ Ico 1 k, 2 * (((k:ℝ)+1) - i) * (f i).re =
      (∑ i ∈ Ico 1 k, 2 * ((k:ℝ) - i) * (f i).re) +
        2 * ∑ i ∈ Ico 1 k, (f i).re := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [ces, ces, Nat.cast_succ,sum_Ico_succ_top hk, sum_Ico_succ_top hk, hs]
  ring

lemma ces_kernel {k : ℕ} (hk : 1 ≤ k) {w : ℂ} (hw : ‖w‖ = 1) :
    ces k (fun i => w^i) = kernel k w := by
  induction k,hk using Nat.le_induction with
  | base => simp [ces,kernel]
  | succ k hk ih =>
    have he : (∑ i ∈ Ico 1 (k+1), (w^i).re) = (w * ∑ i ∈ range k, w^i).re := by
      rw [← Complex.re_sum, sum_Ico_eq_sub _ (by omega : 1 ≤ k+1), geom_sum_succ,
        geom_sum_one, add_sub_cancel_right]
    rw [ces_succ hk,ih,he,pow_zero,Complex.one_re,kernel,kernel,geom_sum_succ,
      Complex.sq_norm (w * _ + 1), Complex.normSq_add, Complex.normSq_eq_norm_sq,
      norm_mul, hw,one_mul,Complex.normSq_one,map_one,mul_one]

lemma ces_bound {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℂ) {d : ℝ} (hd : 0 ≤ d)
    (hf : ∀ i < k, ‖f i‖ * k ≤ d) :
    |ces k f| ≤ 3 * k * d := by
  have h0 : |(k:ℝ) * (f 0).re| ≤ d := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_comm]
    exact (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (Nat.cast_nonneg k)).trans
      (hf 0 hk)
  have he : |∑ i ∈ Ico 1 k, 2 * ((k:ℝ) - i) * (f i).re| ≤ k * (2 * d) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ Ico 1 k, 2 * d := by
        refine sum_le_sum fun i hi => ?_
        have ht := (mem_Ico.mp hi).2
        have ht' : (i:ℝ) ≤ k := by exact_mod_cast ht.le
        rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht'))]
        have hcc := mul_le_mul (show 2 * ((k:ℝ)-i) ≤ 2 * k by linarith [Nat.cast_nonneg (α:=ℝ) i])
          (Complex.abs_re_le_norm (f i)) (abs_nonneg _) (by positivity)
        linarith [hf i ht]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k 1)) (by positivity)
  unfold ces
  apply (abs_add_le _ _).trans
  have hx : (1:ℝ) ≤ k := by exact_mod_cast hk
  linarith [le_mul_of_one_le_left hd hx]

lemma kernel_le {w : ℂ} (hw : ‖w‖ = 1) (hd : 1/250 ≤ ‖w - 1‖) (k : ℕ) :
    kernel k w ≤ 250000 := by
  have he := congrArg norm (geom_sum_mul w k)
  rw [norm_mul] at he
  have hu := (le_of_eq he).trans (norm_sub_le _ _)
  rw [norm_pow, hw, one_pow, norm_one] at hu
  have hb : ‖∑ i ∈ range k, w^i‖ ≤ 500 := by
    linarith [mul_le_mul_of_nonneg_left hd (norm_nonneg (∑ i ∈ range k, w^i))]
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans (by norm_num)

end SunLow
end

/- Exact total mass and the contribution of the two exterior arcs. -/
noncomputable section
open Finset Filter
open scoped Topology ComplexConjugate
namespace SunLow

lemma rot_dist (X a b : ℕ) : ‖rot X a b - 1‖ = ‖z X ^ a - z X ^ b‖ := by
  have h : ‖z X ^ b‖ = 1 := by simp [norm_pow, zn]
  have e : (rot X a b - 1) * z X ^ b = z X ^ a - z X ^ b := by
    rw [rot,sub_mul,mul_assoc,Complex.conj_mul',h,Complex.ofReal_one,one_pow,one_mul,mul_one]
  rw [← e, norm_mul, h, mul_one]

lemma chord {a b : ℕ} (X : ℕ) (hab : a ≤ b) :
    ‖z X ^ a - z X ^ b‖ = ‖z X ^ (b-a) - 1‖ := by
  have he : (z X ^ (b-a) - 1) * z X ^ a = z X ^ b - z X ^ a := by
    rw [sub_mul, ← pow_add, Nat.sub_add_cancel hab, one_mul]
  rw [norm_sub_rev, ← he, norm_mul, norm_pow, zn, one_pow, mul_one]

lemma far_chord {X a b : ℕ} (hab : a ≤ b) (hb : b ≤ M X)
    (h1 : (M X:ℝ)/1000 ≤ (b:ℝ)-a) (h2 : (b:ℝ)-a + (M X:ℝ)/1000 ≤ M X) :
    1/250 ≤ ‖z X ^ a - z X ^ b‖ := by
  have hm := mr X
  rw [chord X hab]
  by_cases hh : 2*(b-a) ≤ M X
  · apply le_trans _ (z_lower hh)
    rw [le_div_iff₀ hm, Nat.cast_sub hab]
    linarith
  have he : b-a ≤ M X := by omega
  have hf := chord X he
  rw [(root X).pow_eq_one] at hf
  rw [hf]
  apply le_trans _ (z_lower (show 2*(M X-(b-a)) ≤ M X by omega))
  rw [le_div_iff₀ hm, Nat.cast_sub he, Nat.cast_sub hab]
  linarith

lemma ces_area (X k v : ℕ) (hk : 1 ≤ k) (s : Finset ℕ) :
    ces k (fun t => (∑ j ∈ s, wave X t j) * conj (wave X t v)) =
      ∑ j ∈ s, kernel k (rot X j v) := by
  simp only [sum_mul]
  rw [ces_sum k s (fun j t => wave X t j * conj (wave X t v))]
  exact sum_congr rfl fun j _ => by simpa only [pow_rot] using ces_kernel hk (rn X j v)

lemma full_area (X k v : ℕ) (hk : 1 ≤ k) (hk' : k ≤ M X) :
    ∑ j ∈ Ioc 0 (M X), kernel k (rot X j v) = (k:ℝ) * M X := by
  have hel : ∀ t ∈ Ico 1 k, ∑ j ∈ Ioc 0 (M X), wave X t j = 0 := by
    intro t ht
    obtain ⟨ht1,ht2⟩ := mem_Ico.mp ht
    have hne := (root X).pow_ne_one_of_pos_of_lt (by omega : t ≠ 0) (ht2.trans_le hk')
    have he := geom_interval (Nat.zero_le (M X)) (z X ^ t)
    have hpow : (z X ^ t) ^ (M X) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, (root X).pow_eq_one, one_pow]
    rw [pow_succ _ (M X),hpow,one_mul,zero_add,pow_one,sub_self] at he
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hne)
  rw [← ces_area X k v hk, ces, sum_eq_zero (s := Ico 1 k) (fun t ht => by rw [hel t ht]; simp), add_zero]
  simp [wave, Nat.card_Ioc]

def Interior (X v : ℕ) : Prop :=
  (A (5*X):ℝ) + (M X:ℝ)/1000 ≤ (v:ℝ) ∧
  (v:ℝ) + (M X:ℝ)/1000 ≤ A (7*X)

lemma outside {X v j : ℕ} (hv : Interior X v) (hj : j ≤ M X)
    (ho : j ∉ Ioc (A (5*X)) (A (7*X))) :
    kernel (K X) (rot X j v) ≤ 250000 := by
  have hm := mr X
  have hv0 : 0 ≤ (v:ℝ) := by positivity
  have hl := hv.1
  have hu := hv.2
  have hm' : (A (7*X):ℝ) ≤ M X :=
    Nat.cast_le.mpr (show A (7*X) ≤ M X by unfold M; omega)
  have hv' : v ≤ M X := (Nat.cast_le (α := ℝ)).mp (by linarith)
  have hj0 := Nat.cast_nonneg (α := ℝ) j
  have hjm := Nat.cast_le (α := ℝ) |>.mpr hj
  apply kernel_le (rn X j v)
  rw [rot_dist]
  by_cases hle : j ≤ A (5*X)
  · have hjv : (j:ℝ) ≤ A (5*X) := by exact_mod_cast hle
    exact far_chord ((Nat.cast_le (α:=ℝ)).mp (by linarith)) hv' (by linarith) (by linarith)
  · have hjv : (A (7*X):ℝ) ≤ j := Nat.cast_le.mpr (by rw [mem_Ioc] at ho; omega)
    rw [norm_sub_rev]
    exact far_chord ((Nat.cast_le (α:=ℝ)).mp (by linarith)) hj (by linarith)
      (by linarith [Nat.cast_nonneg (α:=ℝ) (A (5*X))])

namespace Good
variable {X : ℕ} (h : Good X)
include h

lemma area {v : ℕ} (hv : Interior X v) :
    0.999 * (K X:ℝ) * M X ≤
      ces (K X) (fun t => uniform X t (5*X) (7*X) * conj (wave X t v)) := by
  let U := Ioc 0 (M X)
  let s := Ioc (A (5*X)) (A (7*X))
  let f := fun j => kernel (K X) (rot X j v)
  have hsub : s ⊆ U := Ioc_subset_Ioc (Nat.zero_le _) (by unfold M; omega)
  have hcard : ((U \ s).card:ℝ) ≤ M X := by
    exact Nat.cast_le.mpr ((card_le_card sdiff_subset).trans (by simp [U, Nat.card_Ioc]))
  have htail : ∑ j ∈ U \ s, f j ≤ (M X:ℝ) * 250000 := by
    calc
      _ ≤ ∑ _j ∈ U \ s, (250000:ℝ) := by
        refine sum_le_sum fun j hj => ?_
        exact outside hv (mem_Ioc.mp (mem_sdiff.mp hj).1).2 (mem_sdiff.mp hj).2
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by norm_num)
  have h1 : 1 ≤ K X := Nat.succ_pos _
  have hall : (∑ j ∈ U \ s, f j) + ∑ j ∈ s, f j = (K X:ℝ)*M X :=
    (sum_sdiff hsub).trans (full_area X (K X) v h1 (by have := h.freq_range; omega))
  unfold uniform
  rw [ces_area X (K X) v h1]
  change _ ≤ ∑ j ∈ s, f j
  linarith [mul_le_mul_of_nonneg_right h.kl (mr X).le,mr X]
end Good

end SunLow
end

/- A lower bound after discarding only a short initial interval of q. -/
noncomputable section
open Finset Filter
open scoped Topology ComplexConjugate
namespace SunLow

def tally (X v : ℕ) : ℝ :=
  ∑ p ∈ P X, kernel (K X) (rot X (A p) v)

def wp (X v t : ℕ) : ℂ :=
  weighted X t (5*X) (7*X) * conj (wave X t v)

def up (X v t : ℕ) : ℂ :=
  uniform X t (5*X) (7*X) * conj (wave X t v)

lemma wp_expand (X v : ℕ) :
    ces (K X) (wp X v) =
      ∑ p ∈ P X, (p:ℝ) * kernel (K X) (rot X (A p) v) := by
  have he : wp X v = fun t => ∑ p ∈ P X, ((p:ℝ):ℂ) * (rot X (A p) v ^ t) := by
    funext t
    rw [wp, weighted, sum_mul, P, seg, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p.Prime <;> simp [W, hp, pow_rot, mul_assoc]
  rw [he,ces_sum (K X) (P X) (fun p t => ((p:ℝ):ℂ) * (rot X (A p) v ^ t))]
  refine sum_congr rfl fun p _ => ?_
  rw [ces_scale (K X) (p:ℝ) (fun t => rot X (A p) v ^ t),
    ces_kernel (show 1 ≤ K X from Nat.succ_pos _) (rn X (A p) v)]

lemma wp_le (X v : ℕ) : ces (K X) (wp X v) ≤ 7 * X * tally X v := by
  rw [wp_expand,tally,mul_sum]
  refine sum_le_sum fun p hp => ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2

lemma F_expand (X : ℕ) :
    ces (K X) (F X) = ∑ q ∈ Q X, ∑ r ∈ R X, tally X (A q + A r) := by
  have h1 : F X = fun t => ∑ q ∈ Q X, ∑ r ∈ R X, ∑ p ∈ P X, rot X (A p) (A q+A r) ^ t := by
    funext t
    rw [F,S,S,S,map_sum,map_sum,mul_sum (s:=Q X),sum_mul (s:=Q X)]
    refine sum_congr rfl fun q _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_mul,sum_mul]
    refine sum_congr rfl fun p _ => ?_
    simp only [pow_rot,wave,pow_add,map_mul,mul_assoc]
  rw [h1]
  let f := fun q r p t => rot X (A p) (A q+A r) ^ t
  rw [ces_sum (K X) (Q X) (fun q t => ∑ r ∈ R X, ∑ p ∈ P X, f q r p t)]
  refine sum_congr rfl fun q _ => ?_
  rw [ces_sum (K X) (R X) (fun r t => ∑ p ∈ P X, f q r p t)]
  refine sum_congr rfl fun r _ => ?_
  rw [ces_sum (K X) (P X) (f q r), tally]
  exact sum_congr rfl fun p _ => ces_kernel (Nat.succ_pos _) (rn _ _ _)

namespace Good
variable {X : ℕ} (h : Good X)
include h

lemma wp_close (v : ℕ) :
    |ces (K X) (wp X v) - ces (K X) (up X v)| ≤ 3 * K X * ((M X:ℝ)/10000) := by
  rw [← ces_sub]
  refine ces_bound (Nat.succ_pos _) _ (by positivity) ?_
  intro t ht
  rw [wp,up,← sub_mul,norm_mul,Complex.norm_conj,wn,mul_one]
  exact h.fourier (by omega) (by omega) le_rfl ht.le

lemma tally_lower {v : ℕ} (hv : Interior X v) :
    6.9 * K X * Z X ≤ tally X v := by
  have hu : 0.999 * (K X:ℝ) * M X ≤ ces (K X) (up X v) := h.area hv
  have hc := abs_le.mp (h.wp_close v)
  have hw : 0.998 * (K X:ℝ) * M X ≤ 7 * X * tally X v := by
    linarith [wp_le X v,mul_pos h.kp (mr X)]
  apply (mul_le_mul_iff_right₀ (mul_pos (by norm_num : (0:ℝ)<7) h.xp)).mp
  refine le_trans ?_ hw
  have he := mul_le_mul_of_nonneg_left h.modulus.1 h.kp.le
  have hp := mul_pos h.kp h.bp
  unfold B at he hp
  linarith

lemma ces_lower : 6.19 * K X * Z X ^ 3 ≤ ces (K X) (F X) := by
  have hp := h.zp
  have hk := h.kp
  have hpair : ∀ q ∈ Q' X, ∀ r ∈ R X,
      6.9 * K X * Z X ≤ tally X (A q+A r) := by
    intro q hq r hr
    apply h.tally_lower
    simpa only [Interior, Nat.cast_add] using h.separated hq hr
  obtain ⟨_,_,_,hq',hr⟩ := h.counts
  rw [F_expand]
  calc
    _ ≤ 0.899 * Z X * (0.999 * Z X * (6.9 * K X * Z X)) := by
      linarith [mul_pos hk (pow_pos hp 3)]
    _ ≤ (↑(Q' X).card:ℝ) * ((↑(R X).card:ℝ) * (6.9 * K X * Z X)) :=
      mul_le_mul hq' (mul_le_mul_of_nonneg_right hr (by positivity)) (by positivity) (by positivity)
    _ = ∑ _q ∈ Q' X, ∑ _r ∈ R X, 6.9 * (K X:ℝ) * Z X := by
      simp only [sum_const,nsmul_eq_mul]
    _ ≤ ∑ q ∈ Q' X, ∑ r ∈ R X, tally X (A q + A r) :=
      sum_le_sum fun q hq => sum_le_sum fun r hr => hpair q hq r hr
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Q'_sub X) (by
      intro q _ _
      exact sum_nonneg fun r _ => sum_nonneg fun p _ => sq_nonneg _)

lemma threshold :
    3 * (↑(P X).card:ℝ) * (Q X).card * (R X).card ≤ 6.02 * Z X ^ 3 := by
  obtain ⟨hp,hq,hr,_,_⟩ := h.counts
  have hz := h.zp
  have he := mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 3)) hq
      (by positivity) (by positivity)) hr (by positivity) (by positivity)
  linarith [pow_pos hz 3]
end Good

end SunLow
end

/- Transfer to the exact frequency set of the reduction. -/
noncomputable section
open Finset Filter
open scoped Topology ComplexConjugate
namespace SunLow

def lowFreq (X : ℕ) := range (M X) \ Ico (K X) (M X - K X)
def low (X : ℕ) : ℝ := (∑ t ∈ lowFreq X, F X t).re

lemma reflS {X t : ℕ} (s : Finset ℕ) (ht : t ≤ M X) :
    S X (M X - t) s = conj (S X t s) := by
  unfold S
  rw [map_sum]
  refine sum_congr rfl fun p _ => ?_
  have hn : ‖z X ^ t‖ = 1 := by simp [norm_pow,zn]
  rw [wave,wave,pow_sub₀ (z X) ((root X).ne_zero (mp X).ne') ht,
    (root X).pow_eq_one,one_mul,Complex.inv_eq_conj hn,← map_pow]

lemma reflF {X t : ℕ} (ht : t ≤ M X) :
    (F X (M X-t)).re = (F X t).re := by
  have he : F X (M X-t) = conj (F X t) := by
    rw [F,F,reflS _ ht,reflS _ ht,reflS _ ht,map_mul,map_mul]
  rw [he,Complex.conj_re]

lemma low_split {X : ℕ} (hk : 2*K X ≤ M X) :
    low X = (F X 0).re + 2 * ∑ i ∈ Ico 1 (K X), (F X i).re + (F X (K X)).re := by
  have hk1 : 1 ≤ K X := Nat.succ_pos _
  have he : lowFreq X = range (K X) ∪ Ico (M X - K X) (M X) := by
    ext i
    rw [lowFreq, Finset.mem_sdiff, mem_range, mem_Ico, mem_union, mem_range, mem_Ico]
    omega
  have hd : Disjoint (range (K X)) (Ico (M X - K X) (M X)) := by
    simp only [disjoint_left,mem_range,mem_Ico]
    omega
  have hr : ∑ i ∈ Ico 1 (K X+1), (F X i).re =
      ∑ i ∈ Ico (M X - K X) (M X), (F X i).re := by
    refine sum_bij' (fun i _ => M X-i) (fun i _ => M X-i) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_Ico] at hi ⊢
      omega
    · intro i hi
      rw [mem_Ico] at hi ⊢
      omega
    · intro i hi
      rw [mem_Ico] at hi
      omega
    · intro i hi
      rw [mem_Ico] at hi
      omega
    · intro i hi
      rw [mem_Ico] at hi
      exact (reflF (by omega : i ≤ M X)).symm
  rw [low, he, Complex.re_sum, sum_union hd, ← hr, sum_Ico_succ_top hk1,
    sum_Ico_eq_sub _ hk1, sum_range_one]
  ring

lemma low_identity {X : ℕ} (hk : 2*K X ≤ M X) :
    (K X:ℝ) * low X =
      ces (K X) (F X) + 2 * (∑ i ∈ Ico 1 (K X), (i:ℝ) * (F X i).re)
        + K X * (F X (K X)).re := by
  have hs : (∑ i ∈ Ico 1 (K X), 2 * ((K X:ℝ)-i) * (F X i).re)
      + 2 * (∑ i ∈ Ico 1 (K X), (i:ℝ) * (F X i).re) =
        (K X:ℝ) * 2 * ∑ i ∈ Ico 1 (K X), (F X i).re := by
    rw [mul_sum,mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [low_split hk,ces]
  linarith

namespace Good
variable {X : ℕ} (h : Good X)
include h

lemma endpoint {i : ℕ} (hi : 0 < i) (hi' : i ≤ K X) :
    -((i:ℝ) * (F X i).re) ≤ 1400000 * Z X ^ 3 * (1 / (i:ℝ)^2) := by
  rw [← mul_neg]
  have ht := (neg_le_abs _).trans (Complex.abs_re_le_norm (F X i))
  exact (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg i)).trans (h.triple_decay hi' hi)

lemma total_loss :
    -(∑ i ∈ Ico 1 (K X), (i:ℝ) * (F X i).re) ≤ 2800000 * Z X ^ 3 := by
  have hp := h.zp
  rw [← sum_neg_distrib]
  calc
    _ ≤ ∑ i ∈ Ico 1 (K X), 1400000 * Z X ^ 3 * (1 / (i:ℝ)^2) := by
      refine sum_le_sum fun i hi => ?_
      exact h.endpoint (mem_Ico.mp hi).1 (mem_Ico.mp hi).2.le
    _ ≤ _ := by
      rw [← mul_sum]
      linarith [mul_le_mul_of_nonneg_left (series_bound (K X) (Nat.succ_pos _))
        (by positivity : 0 ≤ Z X ^ 3)]

lemma low_main : 6.18 * Z X ^ 3 ≤ low X := by
  have hp := h.zp
  have hk := h.kp
  have hkl : 1 ≤ (K X:ℝ) := by linarith [h.kl]
  have he := h.endpoint (show 0 < K X from Nat.succ_pos _) le_rfl
  have ho : -(K X * (F X (K X)).re) ≤ 1400000 * Z X ^ 3 :=
    he.trans (mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).mpr (one_le_pow₀ hkl)))
  apply (mul_le_mul_iff_right₀ hk).mp
  rw [low_identity h.freq_range]
  linarith [h.ces_lower,h.total_loss,mul_le_mul_of_nonneg_right h.kl (pow_pos hp 3).le,
    pow_pos hp 3]

lemma sharp_volume :
    3.07 * (((P X).card:ℝ) * (Q X).card * (R X).card) ≤ low X := by
  linarith [h.threshold,h.low_main,pow_pos h.zp 3]

lemma conclusion : 3 * ((P X).card:ℝ) * (Q X).card * (R X).card < low X := by
  linarith [h.threshold,h.low_main,pow_pos h.zp 3]
end Good

lemma S_formula (s : Finset ℕ) (X t : ℕ) :
    S X t s = ∑ p ∈ s, (z X ^ A p)^t := by
  refine sum_congr rfl fun p _ => ?_
  rw [wave,← pow_mul,mul_comm, pow_mul]

lemma S_conj (s : Finset ℕ) (X t : ℕ) :
    conj (S X t s) = ∑ p ∈ s, ((z X ^ A p)⁻¹)^t := by
  rw [S_formula,map_sum]
  refine sum_congr rfl fun p _ => ?_
  have hp : ‖z X ^ A p‖ = 1 := by simp [norm_pow,zn]
  rw [map_pow,Complex.inv_eq_conj hp]

lemma F_target (X t : ℕ) :
    F X t =
      (∑ p ∈ P X, (z X ^ A p)^t) *
      (∑ q ∈ Q X, ((z X ^ A q)⁻¹)^t) *
      (∑ r ∈ R X, ((z X ^ A r)⁻¹)^t) := by
  rw [F,S_conj,S_conj,S_formula]

end SunLow
end

open SunLow in
theorem OMA.solution : OMA.R_oeis_a262447_R1.H1 := by
  obtain ⟨x,hx⟩ := Filter.eventually_atTop.mp good_eventually
  refine ⟨x,fun X hX => ?_⟩
  have h := (hx X hX.le).conclusion
  unfold low at h
  simp only [F_target] at h
  exact h
