/-
Adapted under Apache License 2.0 from:
- dawncx0825/JSP-000300-Lean (commit d1344db5b7ea267daa381975388b9969ba17aa5e, relative/Prime*.lean)
- openai/math (commit d8a83e95f2784780115951f4e26343f0de305676, lean/OAI/NumberTheory/Beal/PrimeEstimate/*.lean)
Licensed under the Apache License, Version 2.0 (the License);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at http://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an AS IS BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND.
See the License for the specific language governing permissions and
limitations under the License.
-/
-- Credit: @GusEllerm
import OMAReductions.R_arxiv_1801_04770_R2_H1_R2_H1_R1_H4_R1_H2_R1


-- === MOD: OAI.NumberTheory.Beal.PrimeEstimate.ErrorTerm ===
section
section
noncomputable section
open Real Filter
open scoped Classical
namespace OAI.NumberTheory.Beal.PrimeEstimate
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
end OAI.NumberTheory.Beal.PrimeEstimate
end

-- === MOD: RelativePrime ===
section
namespace Erdos364.Relative
open Real Filter OAI.NumberTheory.Beal.PrimeEstimate
open scoped Classical
def split12 (p : Nat.Primes) : Prop := p.val % 12 = 1 ∨ p.val % 12 = 11
def inert12 (p : Nat.Primes) : Prop := p.val % 12 = 5 ∨ p.val % 12 = 7
structure PrimeResult (S : Nat.Primes → Prop) : Prop where
  theta : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    |(∑ p ∈ (primes x).filter S, log p.val) - exp x/2| ≤ exp (x - c * √x)
  mertens : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    ∀ y : ℝ, x ≤ y → ∀ s : Finset Nat.Primes,
      (∀ p : Nat.Primes, x < log p.val → log p.val < y → p ∈ s) →
      (∀ p ∈ s, x ≤ log p.val ∧ log p.val ≤ y) →
      |(∑ p ∈ s.filter S, log p.val / p.val) - (y - x)/2| ≤ exp (-c * √x)
end Erdos364.Relative
end

-- === MOD: PrimeCharacter ===
section
namespace Erdos364.Relative.AP12
noncomputable section
def table (x : ZMod 12) : ℤ :=
  if x.val = 1 ∨ x.val = 11 then 1 else if x.val = 5 ∨ x.val = 7 then -1 else 0
lemma table_mul : ∀ x y : ZMod 12, table (x*y) = table x * table y := by decide
lemma table_unit : ∀ x : ZMod 12, table x ≠ 0 → x*x = 1 := by decide
def chi : DirichletCharacter ℂ 12 where
  toFun x := table x
  map_one' := by rw [show table 1 = 1 by decide,Int.cast_one]
  map_mul' x y := by rw [table_mul,Int.cast_mul]
  map_nonunit' x hx := by
    have h : table x = 0 := by
      by_contra hh
      exact hx ⟨⟨x,x,table_unit x hh,table_unit x hh⟩,rfl⟩
    rw [h,Int.cast_zero]
lemma chi_nontrivial : chi ≠ 1 := by
  intro h
  have hu : IsUnit (5 : ZMod 12) := ⟨⟨5,5,by decide,by decide⟩,rfl⟩
  have hh : chi 5 = -1 := by
    change (table 5:ℂ) = -1
    rw [show table 5 = -1 by decide]; norm_num
  rw [h,MulChar.one_apply hu] at hh
  norm_num at hh
def sign (n : ℕ) : ℝ := table n
lemma chi_eq (n : ℕ) : chi n = (sign n : ℂ) := by
  change (table n:ℂ) = ((table n:ℝ):ℂ)
  norm_cast
lemma sign_cases (n : ℕ) : sign n = 1 ∨ sign n = -1 ∨ sign n = 0 := by
  unfold sign table
  split_ifs <;> simp
lemma sign_bound (n : ℕ) : |sign n| ≤ 1 := by
  rcases sign_cases n with h|h|h <;> simp [h]
open scoped Classical in
lemma sign_prime (p : Nat.Primes) :
    sign p.val = if split12 p then 1 else if inert12 p then -1 else 0 := by
  simp only [sign,table,ZMod.val_natCast,split12,inert12]
  split_ifs <;> simp_all
def prefixValue (x : ZMod 12) : ℤ :=
  if 1 ≤ x.val ∧ x.val ≤ 4 then 1 else if 7 ≤ x.val ∧ x.val ≤ 10 then -1 else 0
lemma prefix_step : ∀ x : ZMod 12, prefixValue x + table (x+1) = prefixValue (x+1) := by
  decide
lemma partial_sum (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, sign k = (prefixValue n : ℝ) := by
  induction n with
  | zero => simp [show prefixValue 0 = 0 by decide]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega),ih,sign,Nat.cast_succ,← Int.cast_add,prefix_step]
lemma partial_bound (n : ℕ) : |∑ k ∈ Finset.Icc 1 n, sign k| ≤ 1 := by
  rw [partial_sum]
  unfold prefixValue
  split_ifs <;> simp
end
end Erdos364.Relative.AP12
end

-- === MOD: OAI.NumberTheory.Beal.PrimeEstimate.Laplace ===
section
section
noncomputable section
open MeasureTheory Complex Set Filter Asymptotics
namespace OAI.NumberTheory.Beal.PrimeEstimate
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
end OAI.NumberTheory.Beal.PrimeEstimate
end

-- === MOD: OAI.NumberTheory.Beal.PrimeEstimate.Right ===
section
section
noncomputable section
open Complex Filter ArithmeticFunction Chebyshev
open scoped ArithmeticFunction.Moebius
namespace OAI.NumberTheory.Beal.PrimeEstimate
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
end OAI.NumberTheory.Beal.PrimeEstimate
end

-- === MOD: PrimeLaplace ===
section
namespace Erdos364.Relative.AP12
noncomputable section
open MeasureTheory Complex Set Filter Asymptotics OAI.NumberTheory.Beal.PrimeEstimate
variable {s : ℂ} {f : ℝ → ℝ} {C : ℝ}
lemma signed_lap (c : ℕ → ℝ) (hf : Growth f 1 C)
    (he : ∀ x, f x = ∑ k ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, c k) (hs : 1 < s.re)
    (hc : LSeriesSummable (fun n => (c n : ℂ)) s) :
    LSeries (fun n => (c n : ℂ)) s = s * lap f s := by
  have hi : Real.exp '' Ioi 0 = Ioi 1 := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact Real.one_lt_exp_iff.mpr hx
    · intro (ht : 1 < t)
      exact ⟨Real.log t,Real.log_pos ht,Real.exp_log (by linarith)⟩
  rw [LSeries_eq_mul_integral _ zero_le_one hs hc, ← hi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  · congr 1
    unfold lap
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    rw [abs_of_pos (Real.exp_pos _),real_smul,he,ofReal_sum,mul_left_comm,
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
      ← ofReal_log (Real.exp_pos x).le,Real.log_exp,ofReal_exp,← exp_add]
    rw [show (x : ℂ) + (x : ℂ)* -(s+1) = -s*x by ring]
  · refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h := hf.bound _ (Real.log_nonneg hn')
    rw [he,one_mul,Real.exp_log (by linarith),Nat.floor_natCast] at h
    simpa [← ofReal_sum,Real.norm_eq_abs] using h
def prefixSum (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, sign n
lemma growth_prefix : Growth prefixSum 0 1 := by
  constructor
  · exact (measurable_of_countable
      (fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, sign n)).comp (by fun_prop : Measurable
        (fun x : ℝ => ⌊Real.exp x⌋₊))
  · intro x _
    rw [zero_mul,Real.exp_zero,one_mul]
    exact partial_bound _
def L (s : ℂ) : ℂ := s * lap prefixSum s
lemma L_eq (hs : 1 < s.re) : L s = LSeries (fun n : ℕ => chi n) s := by
  have hg : Growth prefixSum 1 1 := by
    refine ⟨growth_prefix.meas,?_⟩
    intro x hx
    exact (partial_bound _).trans (by rw [one_mul,one_mul]; exact Real.one_le_exp hx)
  have h := chi.LSeriesSummable_of_one_lt_re hs
  have hfun : (fun n : ℕ => chi n) = (fun n => (sign n:ℂ)) := funext chi_eq
  rw [hfun]
  exact (signed_lap sign hg (fun _ => rfl) hs (hfun ▸ h)).symm
lemma L_diff (hs : 0 < s.re) : DifferentiableAt ℂ L s :=
  differentiableAt_id.mul (growth_prefix.differentiable hs)
lemma L_bound (hs : 1/2 ≤ s.re) : ‖L s‖ ≤ ‖s‖*2 := by
  rw [L,norm_mul]
  exact mul_le_mul_of_nonneg_left
    ((growth_prefix.norm_lap (by linarith : 0 < s.re)).trans
      ((div_le_iff₀ (by linarith)).mpr (by linarith))) (norm_nonneg _)
lemma L_ne (hs : 1 < s.re) : L s ≠ 0 := by
  rw [L_eq hs]
  exact chi.LSeries_ne_zero_of_one_lt_re hs
end
end Erdos364.Relative.AP12
end

-- === MOD: PrimeRight ===
section
namespace Erdos364.Relative.AP12
noncomputable section
open Complex Filter ArithmeticFunction OAI.NumberTheory.Beal.PrimeEstimate
open scoped ArithmeticFunction.Moebius Topology
variable {s : ℂ}
lemma L_one : L 1 ≠ 0 := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (continuous_ofReal.tendsto (1:ℝ)).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi 1))
  have h1 := (L_diff (s:=1) (by simp)).continuousAt.tendsto.comp ht
  have h2 := (DirichletCharacter.differentiable_LFunction chi_nontrivial 1).continuousAt.tendsto.comp ht
  have he : L 1 = chi.LFunction 1 := by
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    filter_upwards [self_mem_nhdsWithin] with x hx
    change L (x:ℂ) = chi.LFunction x
    have hh : 1 < (x:ℂ).re := hx
    rw [L_eq hh,chi.LFunction_eq_LSeries hh]
  rw [he]
  exact DirichletCharacter.LFunction_apply_one_ne_zero chi_nontrivial
lemma L_lower (hs : 1 < s.re) (hs₂ : s.re ≤ 2) :
    s.re - 1 ≤ 2 * ‖L s‖ := by
  let f (n : ℕ) := chi n * (μ n : ℂ)
  have hs' : 1 < (s.re : ℂ).re := hs
  have h : ‖LSeries f s‖ ≤ ‖LSeries 1 s.re‖ := by
    have e : (fun _ : ℕ => ((1 : ℝ) : ℂ)) = 1 := by ext; simp
    rw [← e]
    have hf : LSeriesSummable f s :=
      chi.LSeriesSummable_mul (LSeriesSummable_moebius_iff.mpr hs)
    refine norm_series_le _ (fun n => ?_) hf ?_
    · dsimp [f]
      rw [norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (chi.norm_le_one n)).trans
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
  have he : L s * LSeries f s = 1 := by
    rw [L_eq hs]
    exact DirichletCharacter.LSeries.mul_mu_eq_one chi hs
  calc
    _ = (‖LSeries f s‖ * (s.re-1)) * ‖L s‖ := by
      rw [mul_comm _ ‖L s‖,← mul_assoc,← norm_mul,he,norm_one,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (by positivity)
def coeff (n : ℕ) : ℝ := sign n * Λ n
def T (s : ℂ) := -logDeriv L s
lemma coeff_bound (n : ℕ) : |coeff n| ≤ Λ n := by
  rw [coeff,abs_mul,abs_of_nonneg vonMangoldt_nonneg]
  exact mul_le_of_le_one_left vonMangoldt_nonneg (sign_bound n)
lemma coeff_sum (hs : 1 < s.re) : LSeriesSummable (fun n => (coeff n:ℂ)) s := by
  simpa only [coeff,ofReal_mul,← chi_eq] using
    (show LSeriesSummable (fun n : ℕ => chi n * (Λ n:ℂ)) s from
      chi.LSeriesSummable_twist_vonMangoldt hs)
lemma T_eq (hs : 1 < s.re) : T s = LSeries (fun n => (coeff n:ℂ)) s := by
  have he : L =ᶠ[𝓝 s] LSeries (fun n : ℕ => chi n) :=
    Eventually.mono ((isOpen_lt continuous_const continuous_re).mem_nhds hs) (fun _ h => L_eq h)
  rw [T,logDeriv_apply,he.deriv_eq,L_eq hs,← neg_div]
  simp only [coeff,ofReal_mul,← chi_eq]
  exact (chi.LSeries_twist_vonMangoldt_eq hs).symm
lemma T_diff (hs : 0 < s.re) (hne : L s ≠ 0) : DifferentiableAt ℂ T s := by
  have hd : DifferentiableOn ℂ L {s | 0 < s.re} :=
    fun _ h => (L_diff h).differentiableWithinAt
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  exact (((hd.deriv ho).differentiableAt (ho.mem_nhds hs)).div (L_diff hs) hne).neg
lemma T_bound (hs : 1 < s.re) (hs₂ : s.re ≤ 2) : ‖T s‖ ≤ 20 / (s.re - 1) := by
  have hs' : 1 < (s.re : ℂ).re := hs
  have h : ‖T s‖ ≤ ‖W s.re‖ := by
    rw [T_eq hs]
    exact norm_series_le (fun n => Λ n) (fun n => by
      rw [norm_real,Real.norm_eq_abs]; exact coeff_bound _) (coeff_sum hs)
      (LSeriesSummable_vonMangoldt hs')
  refine (h.trans (W_bound hs')).trans ?_
  rw [ofReal_re,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by linarith)
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
end
end Erdos364.Relative.AP12
end

-- === MOD: PrimePsi ===
section
namespace Erdos364.Relative.AP12
open Real ArithmeticFunction Chebyshev Finset MeasureTheory
open OAI.NumberTheory.Beal.PrimeEstimate
noncomputable section
def twistedPsi (x : ℝ) : ℝ := ∑ k ∈ Icc 1 ⌊exp x⌋₊, coeff k
lemma ordinary_eq (x : ℝ) : ψ (exp x) = ∑ k ∈ Icc 1 ⌊exp x⌋₊, Λ k := by
  rw [psi,← Finset.Icc_succ_left_eq_Ioc]; rfl
lemma twisted_bound (x : ℝ) : |twistedPsi x| ≤ ψ (exp x) := by
  rw [twistedPsi,ordinary_eq]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => coeff_bound n)
lemma twist_mono : Monotone (fun x : ℝ => ψ (exp x) + twistedPsi x) := by
  intro x y hxy
  simp only [ordinary_eq,twistedPsi,← sum_add_distrib]
  apply sum_le_sum_of_subset_of_nonneg
  · exact Finset.Icc_subset_Icc le_rfl (Nat.floor_mono (exp_le_exp.mpr hxy))
  · intro n _ _
    linarith [(abs_le.mp (coeff_bound n)).1]
lemma twisted_integrable (a b : ℝ) : IntervalIntegrable twistedPsi volume a b := by
  have h := (twist_mono.intervalIntegrable (a:=a) (b:=b) (μ:=volume)).sub
    ((psi_mono.comp Real.exp_monotone).intervalIntegrable)
  simpa only [Pi.sub_def,Function.comp_def,add_sub_cancel_left] using h
lemma twisted_growth : Growth twistedPsi 1 (Real.log 4 + 4) := by
  refine ⟨(measurable_of_countable
      (fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, coeff n)).comp (by fun_prop : Measurable
        (fun x : ℝ => ⌊exp x⌋₊)),?_⟩
  intro x _
  rw [one_mul]
  exact (twisted_bound x).trans (psi_le_const_mul_self (exp_pos x).le)
lemma T_lap {s : ℂ} (hs : 1 < s.re) : T s = s * lap twistedPsi s := by
  rw [T_eq hs]
  exact signed_lap coeff twisted_growth (fun _ => rfl) hs (coeff_sum hs)
end
end Erdos364.Relative.AP12
end

-- === MOD: PrimeInversion ===
section
noncomputable section
open MeasureTheory FourierTransform Convolution Complex Filter Set
open scoped Real
namespace Erdos364.Relative.AP12
open OAI.NumberTheory.Beal.PrimeEstimate (lap Growth)
def kernel (s : ℂ) : ℂ := T s / s ^ 2
def integrand (x : ℝ) (s : ℂ) : ℂ := exp ((s-1)*x) * kernel s
def smooth (x : ℝ) : ℝ := ∫ t in 0..x, twistedPsi t
lemma smooth_cont : Continuous smooth :=
  intervalIntegral.continuous_primitive twisted_integrable 0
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
lemma weight_int_error (h : 1 < σ) : Integrable (weight twistedPsi σ) :=
  (integrable_indicator_iff measurableSet_Ioi).mpr (twisted_growth.integrable h)
lemma weight_int_one (h : 1 < σ) : Integrable (weight (fun _ => 1) σ) := by
  have hone : Growth (fun _ => 1) 0 1 := ⟨measurable_const, by simp⟩
  exact (integrable_indicator_iff measurableSet_Ioi).mpr
    (hone.integrable (show 0 < σ by linarith))
def u (σ : ℝ) : ℝ → ℂ :=
  weight twistedPsi σ ⋆[ContinuousLinearMap.mul ℂ ℂ] weight (fun _ => 1) σ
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
    weight_transform,weight_transform,kernel,T_lap h,lap_one hs]
  have := line_ne hs
  field_simp
lemma norm_sq_mk (x y : ℝ) : ‖(⟨x,y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← normSq_eq_norm_sq,normSq_apply]
  ring
lemma kernel_right (h : 1 < σ) (h₂ : σ ≤ 2) (v : ℝ) :
    ‖kernel ⟨σ,v⟩‖ ≤ (20/(σ-1)) / (1+v^2) := by
  rw [kernel,norm_div,norm_pow,norm_sq_mk]
  exact div_le_div₀ (div_nonneg (by norm_num) (by linarith)) (T_bound h h₂) (by positivity)
    (add_le_add (by nlinarith) le_rfl)
lemma line_cont (σ : ℝ) : Continuous (fun v : ℝ => (⟨σ,v⟩ : ℂ)) := by
  simp only [mk_eq_add_mul_I]
  fun_prop
lemma kernel_cont (h : 1 < σ) : Continuous (fun v => kernel ⟨σ,v⟩) := by
  refine continuous_iff_continuousAt.mpr fun v => ?_
  have hs : 0 < (⟨σ,v⟩ : ℂ).re := zero_lt_one.trans h
  exact (((T_diff hs (L_ne h)).continuousAt.div (continuousAt_id.pow _) (pow_ne_zero _ (line_ne hs))).comp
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
end Erdos364.Relative.AP12
end

-- === MOD: PrimePositivity ===
section
namespace Erdos364.Relative.AP12
open Complex ArithmeticFunction OAI.NumberTheory.Beal.PrimeEstimate
lemma mixed_pos {σ : ℝ} (hs : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (W ⟨σ,0⟩).re + 4 * (T ⟨σ,t⟩).re + (W ⟨σ,2*t⟩).re := by
  let f (n : ℕ) := (Λ n : ℂ)
  let g (n : ℕ) := (coeff n : ℂ)
  have h (u : ℝ) : HasSum (fun n => (LSeries.term f ⟨σ,u⟩ n).re) (W ⟨σ,u⟩).re :=
    reCLM.hasSum (show Summable (LSeries.term f ⟨σ,u⟩) from
      LSeriesSummable_vonMangoldt hs).hasSum
  have h' : HasSum (fun n => (LSeries.term g ⟨σ,t⟩ n).re) (T ⟨σ,t⟩).re := by
    rw [T_eq (show 1 < (⟨σ,t⟩:ℂ).re from hs)]
    exact reCLM.hasSum (show Summable (LSeries.term g ⟨σ,t⟩) from coeff_sum hs).hasSum
  rw [← ((((h 0).mul_left 3).add (h'.mul_left 4)).add (h (2*t))).tsum_eq]
  apply tsum_nonneg
  intro n
  simp only [f,g,term_re,mul_zero,Real.cos_zero,mul_one]
  split
  · norm_num
  · rw [mul_left_comm _ 2,Real.cos_two_mul,coeff]
    have hnn : 0 ≤ Λ n / (n : ℝ)^σ :=
      div_nonneg vonMangoldt_nonneg (by positivity)
    have hs' : 0 ≤ 1-(sign n)^2 := by
      rcases sign_cases n with h|h|h <;> rw [h] <;> norm_num
    exact (show 0 ≤ Λ n / (n : ℝ)^σ *
      (2 * ((sign n + Real.cos (Real.log n*t))^2 + (1-(sign n)^2))) from
      mul_nonneg hnn (by positivity)).trans (by apply le_of_eq; ring)
end Erdos364.Relative.AP12
end

-- === MOD: OAI.NumberTheory.Beal.PrimeEstimate.Inversion ===
section
section
noncomputable section
open MeasureTheory FourierTransform Convolution Complex Filter Set
open scoped Real
namespace OAI.NumberTheory.Beal.PrimeEstimate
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
end OAI.NumberTheory.Beal.PrimeEstimate
end

-- === MOD: OAI.NumberTheory.Beal.PrimeEstimate.Disk ===
section
noncomputable section
open Complex Metric
namespace OAI.NumberTheory.Beal.PrimeEstimate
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
end OAI.NumberTheory.Beal.PrimeEstimate
end

-- === MOD: OAI.NumberTheory.Beal.PrimeEstimate.Strip ===
section
noncomputable section
open Complex Filter Metric
namespace OAI.NumberTheory.Beal.PrimeEstimate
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
lemma Large.height (h : Large L) : 1 ≤ OAI.NumberTheory.Beal.PrimeEstimate.height L :=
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
end OAI.NumberTheory.Beal.PrimeEstimate
end

-- === MOD: OAI.NumberTheory.Beal.PrimeEstimate.Contour ===
section
noncomputable section
open Complex MeasureTheory Set
namespace OAI.NumberTheory.Beal.PrimeEstimate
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
end OAI.NumberTheory.Beal.PrimeEstimate
end

-- === MOD: OAI.NumberTheory.Beal.PrimeEstimate.Desmooth ===
section
open Real Filter Chebyshev MeasureTheory
namespace OAI.NumberTheory.Beal.PrimeEstimate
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
end OAI.NumberTheory.Beal.PrimeEstimate
end

-- === MOD: PrimeBridge ===
section
namespace Erdos364.Relative.AP12
open Complex Filter Metric OAI.NumberTheory.Beal.PrimeEstimate
lemma real_disk {c z : ℂ} {r : ℝ} (hz : z ∈ ball c r) : c.re - r < z.re :=
  disk_re hz
lemma ordinary_strip {c : ℂ} {t : ℝ} (h : Large t) (hc : 1 + width t ≤ c.re)
    (hc₂ : c.re ≤ 2) (hi : |c.im| ≤ 4 * height t) :
    (W c).re ≤ ‖c-1‖⁻¹ + 2688*t :=
  (W_strip h hc hc₂ hi).1
lemma ordinary_psi {x t : ℝ} (h : Large t) (hx : x = 10^12 * t^2) :
    |error x| ≤ 3 * Real.exp (x - 2*t) :=
  psi_estimate h hx
end Erdos364.Relative.AP12
end

-- === MOD: PrimeStrip ===
section
namespace Erdos364.Relative.AP12
open Complex Filter Metric OAI.NumberTheory.Beal.PrimeEstimate
open scoped Topology
variable {c : ℂ} {u : ℝ}
lemma disk_Ldiff (hc : 1 < c.re) : DifferentiableOn ℂ L (ball c (1/2)) :=
  fun _ hz => (L_diff (by linarith [real_disk hz])).differentiableWithinAt
lemma L_ratio_bound (h : Large u) (hc : 1 + width u ≤ c.re) (hc₂ : c.re ≤ 2)
    (hi : |c.im| ≤ 4 * height u) :
    ∀ z ∈ ball c (1/2), ‖L z‖ ≤ Real.exp (21*u) * ‖L c‖ := by
  intro z hz
  have hc' : 1 < c.re := by linarith [h.width_pos]
  have hz' : 1/2 ≤ z.re := by linarith [real_disk hz]
  have ht := h.height
  have hzsmall : ‖z‖ ≤ 7 * height u := by
    rw [← dist_zero_right]
    apply (dist_triangle z c 0).trans
    rw [dist_zero_right]
    have hn := norm_le_abs_re_add_abs_im c
    rw [abs_of_pos (show 0 < c.re by linarith)] at hn
    linarith [mem_ball.mp hz, dist_comm c z]
  have hcenter : 140 ≤ Real.exp u * ‖L c‖ := by
    have hlow : (width u)^2 / 2 ≤ ‖L c‖ := by
      have hh : (width u)^2 ≤ (c.re-1)^2 :=
        pow_le_pow_left₀ h.width_pos.le (by linarith) 2
      nlinarith [L_lower hc' hc₂]
    calc
      _ ≤ 10^24 * u^2 * ((width u)^2 / 2) := by
        have := h.pos
        unfold width
        field_simp
        norm_num
      _ ≤ _ := mul_le_mul h.big hlow (by positivity) (by positivity)
  apply (L_bound hz').trans
  calc
    _ ≤ (7 * height u) * (20 * height u) :=
      mul_le_mul hzsmall (by linarith) (by positivity) (by linarith)
    _ = (height u)^2 * 140 := by ring
    _ ≤ (height u)^2 * (Real.exp u * ‖L c‖) := by gcongr
    _ = _ := by
      rw [height, sq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
        show 10*u + 10*u + u = 21*u by ring]
lemma T_strip (h : Large u) (hc : 1 + width u ≤ c.re) (hc₂ : c.re ≤ 2)
    (hi : |c.im| ≤ 4 * height u) :
    (T c).re ≤ 2688 * u ∧
      ∀ ρ : ℂ, dist ρ c < 1/8 → L ρ = 0 →
        (T c).re ≤ 2688 * u - (1/(c-ρ)).re := by
  have hc' : 1 < c.re := by linarith [h.width_pos]
  have hl (z) (_hz : z ∈ ball c (1/2)) (he : L z = 0) : z.re ≤ c.re :=
    le_of_not_gt fun hg => L_ne (hc'.trans hg) he
  obtain ⟨h₁,h₂⟩ := disk_lower (by norm_num) (by linarith [h.one])
    (disk_Ldiff hc') (L_ne hc') hl (L_ratio_bound h hc hc₂ hi)
  rw [T,neg_re]
  refine ⟨by linarith, ?_⟩
  intro ρ hρ he
  linarith [h₂ ρ (mem_ball.mpr (by linarith)) he]
def Safe (u : ℝ) := ∀ z : ℂ, ‖z-1‖ < 4/u → L z ≠ 0
lemma eventually_safe : ∀ᶠ u in atTop, Safe u := by
  have h := (L_diff (s:=1) (by simp)).continuousAt.eventually_ne L_one
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [eventually_gt_atTop (4/δ)] with u hu
  intro z hz
  apply hh
  rw [dist_eq]
  have hu' : 0 < u := lt_trans (by positivity) hu
  exact hz.trans ((div_lt_iff₀ hu').mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hu))
lemma high_pole (σ t : ℝ) (hu : 0 < u) (ht : 1/u ≤ |t|) :
    ‖(⟨σ,t⟩ : ℂ) - 1‖⁻¹ ≤ u := by
  have hh : 1/u ≤ ‖(⟨σ,t⟩ : ℂ) - 1‖ :=
    ht.trans (by simpa using abs_im_le_norm ((⟨σ,t⟩ : ℂ) - 1))
  exact (inv_anti₀ (by positivity) hh).trans (by simp)
lemma L_zero_free (h : Large u) (hsafe : Safe u) {ρ : ℂ} (hr : 1 - 100 * width u ≤ ρ.re)
    (hi : |ρ.im| ≤ 2 * height u) : L ρ ≠ 0 := by
  intro he
  have hd := h.width_pos
  have hd' := h.width_le
  have hr' : ρ.re ≤ 1 := le_of_not_gt fun hh => L_ne hh he
  have ht := h.height
  let t := ρ.im
  have ht' : 1/u ≤ |t| := by
    have hn := norm_le_abs_re_add_abs_im (ρ-1)
    rw [sub_re,one_re,abs_of_nonpos (by linarith),sub_im,one_im,sub_zero] at hn
    unfold t
    have hh : 4/u ≤ ‖ρ-1‖ := le_of_not_gt fun hh => hsafe ρ hh he
    have hd'' : 100 * width u ≤ 1/u := by
      have := h.pos
      unfold width
      field_simp
      norm_num
    linarith [show 4/u = 4*(1/u) by ring]
  let σ := 1 + 1000 * width u
  have hs : 1 < σ := by unfold σ; linarith
  have hs' : 1 + width u ≤ σ := by unfold σ; linarith
  have hs₂ : σ ≤ 2 := by unfold σ; linarith
  have hpos := mixed_pos hs t
  have h₁ := (ordinary_strip h (c := ⟨σ,0⟩) hs' hs₂
    (show |(0:ℝ)| ≤ 4 * height u by rw [abs_zero]; linarith))
  have h₂ := (T_strip h (c := ⟨σ,t⟩) hs' hs₂
    (show |ρ.im| ≤ 4 * height u by linarith)).2 ρ
  have h₃ := (ordinary_strip h (c := ⟨σ,2*t⟩) hs' hs₂
    (show |2*ρ.im| ≤ 4 * height u by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith))
  have e₁ : ‖(⟨σ,0⟩ : ℂ) - 1‖⁻¹ = 1000000 * u := by
    change ‖(σ : ℂ) - 1‖⁻¹ = _
    rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_of_nonneg (by linarith)]
    unfold σ width
    rw [add_sub_cancel_left]
    have := h.pos
    field_simp
    ring
  have hp : 0 < σ - ρ.re := by linarith
  have hp' : σ - ρ.re ≤ 1100 * width u := by unfold σ; linarith
  have e : (⟨σ,t⟩ : ℂ) - ρ = ((σ - ρ.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [t]
  have dist' : dist ρ ⟨σ,t⟩ < 1/8 := by
    rw [dist_comm,dist_eq,e,norm_real,Real.norm_of_nonneg hp.le]
    linarith
  specialize h₂ dist' he
  rw [e, ← ofReal_one, ← ofReal_div, ofReal_re] at h₂
  have hinv : 900000 * u ≤ 1 / (σ - ρ.re) := by
    refine le_trans ?_ (one_div_le_one_div_of_le hp hp')
    have := h.pos
    unfold width
    field_simp
    norm_num
  have ht₂ : 1/u ≤ |2*t| := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_nonneg t]
  linarith only [hpos,h₁,h₂,h₃,e₁,hinv,h.one,high_pole σ _ h.pos ht₂]
theorem T_uniform (h : Large u) (hsafe : Safe u) {z : ℂ} (hl : 1 - width u ≤ z.re)
    (hr : z.re ≤ 1 + width u) (hi : |z.im| ≤ height u) :
    DifferentiableAt ℂ T z ∧ ‖T z‖ ≤ Real.exp u := by
  have hd := h.width_pos
  have hd' := h.width_le
  have ht := h.height
  let c : ℂ := ⟨1 + width u, z.im⟩
  have hc : c.re = 1 + width u := rfl
  have hz : dist z c ≤ 2 * width u := by
    rw [dist_eq]
    apply (norm_le_abs_re_add_abs_im _).trans
    rw [sub_re,sub_im,hc,show z.im - c.im = 0 by simp [c],
      abs_zero,add_zero,abs_of_nonpos (by linarith)]
    linarith
  have hn (w : ℂ) (hw : w ∈ ball c (8 * width u)) : L w ≠ 0 := by
    apply L_zero_free h hsafe (by linarith [real_disk hw])
    have hi' := abs_im_le_norm (w-c)
    rw [sub_im, ← dist_eq, show c.im = z.im from rfl] at hi'
    linarith [abs_sub_abs_le_abs_sub w.im z.im,mem_ball.mp hw]
  refine ⟨T_diff (by linarith) (hn z (mem_ball.mpr (by linarith))), ?_⟩
  have hsub : ball c (8*width u) ⊆ ball c (1/2) := ball_subset_ball (by linarith)
  have hb := L_ratio_bound h hc.ge (by linarith) (show |z.im| ≤ _ by linarith)
  have hL := h.pos
  have hlog := disk_free (z := z) (by positivity) (by positivity)
    ((disk_Ldiff (by linarith)).mono hsub) hn (fun w hw => hb w (hsub hw)) (by linarith)
  rw [T,norm_neg]
  refine hlog.trans (le_trans ?_ h.big)
  rw [show 16 * (21 * u) / (8 * width u) = 42000000000 * u ^ 2 by
    unfold width
    field_simp
    ring]
  linarith [one_le_pow₀ (n := 2) h.one]
end Erdos364.Relative.AP12
end

-- === MOD: PrimeContour ===
section
noncomputable section
open Complex MeasureTheory Set
namespace Erdos364.Relative.AP12
open OAI.NumberTheory.Beal.PrimeEstimate (Large width height)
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
lemma rectangle (h : Large L) (hsafe : Safe L) (hx : 0 ≤ x) (hb : 1 < b)
    (hb' : b ≤ 1 + width L) (hr : (b-1)*x ≤ 1) (hl : 100*L ≤ width L*x) :
    ‖∫ t in Ioc (-height L) (height L), integrand x ⟨b,t⟩‖ ≤
      4 * height L * Real.exp (-18*L) := by
  have hw := h.width_pos
  have hw' := h.width_le
  have hL := h.one
  apply shifted (a := 1 - width L) (by linarith) (by linarith [h.height]) (by positivity)
  · intro s hs hi
    have hd := (T_uniform h hsafe hs.1 (hs.2.trans hb') hi).1
    have hn : s ^ 2 ≠ 0 := pow_ne_zero _ (line_ne (by linarith [hs.1]))
    unfold integrand kernel
    fun_prop
  intro s hs hi he
  have hD := (T_uniform h hsafe hs.1 (hs.2.trans hb') hi).2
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
theorem smooth_bound (h : Large L) (hsafe : Safe L)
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
    (rectangle h hsafe hx₀.le hb hb' hr hl)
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
end Erdos364.Relative.AP12
end

-- === MOD: PrimeDesmooth ===
section
namespace Erdos364.Relative.AP12
open Real Filter Chebyshev MeasureTheory
open OAI.NumberTheory.Beal.PrimeEstimate (Large error error_ii)
noncomputable section
variable {L x : ℝ}
def jointError (x : ℝ) := error x + twistedPsi x
def jointSmooth (x : ℝ) := ∫ t in 0..x, jointError t
lemma joint_ii (a b : ℝ) : IntervalIntegrable jointError volume a b :=
  (error_ii a b).add (twisted_integrable a b)
lemma joint_eq (x : ℝ) :
    jointSmooth x = OAI.NumberTheory.Beal.PrimeEstimate.smooth x + smooth x := by
  unfold jointSmooth jointError
  exact intervalIntegral.integral_add (error_ii _ _) (twisted_integrable _ _)
lemma error_change {s t : ℝ} (h : s ≤ t) :
    jointError s ≤ jointError t + (t-s)*exp t := by
  unfold jointError error
  have he : (s-t+1)*exp t ≤ exp s := by
    apply (mul_le_mul_of_nonneg_right (add_one_le_exp (s-t)) (exp_pos _).le).trans
    rw [← exp_add,sub_add_cancel]
  linarith [show ψ (exp s)+twistedPsi s ≤ ψ (exp t)+twistedPsi t from twist_mono h]
lemma desmooth {d B : ℝ} (hd : 0 < d)
    (hb : ∀ t ∈ Set.Icc (x-d) (x+d), |jointSmooth t| ≤ d*B) :
    |jointError x| ≤ 2*B + d*exp (x+d) := by
  let D := d*exp (x+d)
  have e (a b : ℝ) : ∫ t in a..b, jointError t = jointSmooth b - jointSmooth a :=
    (eq_sub_iff_add_eq'.mpr
      (intervalIntegral.integral_add_adjacent_intervals (joint_ii _ _) (joint_ii _ _)))
  have hl : x-d ≤ x := by linarith
  have hr : x ≤ x+d := by linarith
  have hx := abs_le.mp (hb x ⟨hl,hr⟩)
  apply abs_le.mpr
  constructor
  · have h : (∫ t in x-d..x, jointError t) ≤ ∫ _t : ℝ in x-d..x, jointError x + D :=
      intervalIntegral.integral_mono_on hl (joint_ii _ _) intervalIntegrable_const
        (fun t ht => (error_change ht.2).trans (add_le_add le_rfl
          (mul_le_mul (by linarith [ht.1]) (exp_le_exp.mpr hr) (exp_pos _).le hd.le)))
    rw [e, intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at h
    change -(2*B+D) ≤ _
    apply le_of_mul_le_mul_left _ hd
    linarith [(abs_le.mp (hb _ ⟨le_rfl,hl.trans hr⟩)).2]
  · have h : (∫ _t : ℝ in x..x+d, jointError x - D) ≤ ∫ t in x..x+d, jointError t :=
      intervalIntegral.integral_mono_on hr intervalIntegrable_const (joint_ii _ _)
        (fun t ht => sub_le_iff_le_add.mpr ((error_change ht.1).trans (add_le_add le_rfl
          (mul_le_mul (by linarith [ht.2]) (exp_le_exp.mpr ht.2) (exp_pos _).le hd.le))))
    rw [e, intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at h
    change _ ≤ 2*B+D
    apply le_of_mul_le_mul_left _ hd
    linarith [(abs_le.mp (hb _ ⟨hl.trans hr,le_rfl⟩)).2]
lemma joint_estimate (h : Large L) (hs : Safe L) (hx : x = 10^12 * L^2) :
    |jointError x| ≤ 5 * exp (x - 2*L) := by
  have hL := h.one
  have hd : exp (-3*L) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  apply (desmooth (exp_pos (-3*L)) (B := 2*exp (x-2*L)) ?_).trans
  · rw [← exp_add]
    linarith [exp_le_exp.mpr (show -3*L + (x + exp (-3*L)) ≤ x - 2*L by linarith)]
  rintro t ⟨hl,hr⟩
  rw [joint_eq]
  apply (abs_add_le _ _).trans
  have ha : 10^11 * L^2 ≤ t := by nlinarith
  have hb : t ≤ 10^13 * L^2 := by nlinarith
  refine (add_le_add (OAI.NumberTheory.Beal.PrimeEstimate.smooth_bound h ha hb)
    (smooth_bound h hs ha hb)).trans ?_
  rw [← two_mul,mul_left_comm,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
theorem twist_estimate (h : Large L) (hs : Safe L) (hx : x = 10^12 * L^2) :
    |twistedPsi x| ≤ 8 * exp (x - 2*L) := by
  have h1 := abs_le.mp (joint_estimate h hs hx)
  have h2 := abs_le.mp (ordinary_psi h hx)
  unfold jointError at h1
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end
end Erdos364.Relative.AP12
end

-- === MOD: PrimeTheta ===
section
namespace Erdos364.Relative.AP12
open Real ArithmeticFunction Chebyshev Finset OAI.NumberTheory.Beal.PrimeEstimate
open scoped Classical
noncomputable section
def twistedTheta (x : ℝ) := ∑ p ∈ primes x, sign p.val * Real.log p.val
lemma prime_sum (x : ℝ) (f : ℕ → ℝ) :
    ∑ p ∈ primes x, f p.val = ∑ n ∈ (Icc 1 ⌊exp x⌋₊).filter Nat.Prime, f n := by
  refine sum_bij (fun p _ => p.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
    (fun _ _ => rfl)
  · intro p hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨p.property.pos,
      Nat.le_floor ((log_le_iff_le_exp (by exact_mod_cast p.property.pos)).mp
        (mem_primes.mp hp))⟩, p.property⟩
  · intro p hp
    rcases mem_filter.mp hp with ⟨h,hp⟩
    exact ⟨⟨p,hp⟩, mem_primes.mpr ((log_le_iff_le_exp
      (show (0:ℝ) < p by exact_mod_cast hp.pos)).mpr
      ((Nat.le_floor_iff (exp_pos _).le).mp (mem_Icc.mp h).2)), rfl⟩
lemma th_real (x : ℝ) : th x = θ (exp x) := by
  rw [th,theta,← Finset.Icc_succ_left_eq_Ioc]
  exact prime_sum x (fun n => Real.log n)
lemma remove_powers (x : ℝ) :
    |twistedPsi x - twistedTheta x| ≤ ψ (exp x) - θ (exp x) := by
  let s := Icc 1 ⌊exp x⌋₊
  have ht : twistedTheta x = ∑ n ∈ s.filter Nat.Prime, coeff n := by
    unfold s twistedTheta
    rw [← prime_sum x coeff]
    apply sum_congr rfl
    intro p _
    rw [coeff,vonMangoldt_apply_prime p.prop]
  have ho : θ (exp x) = ∑ n ∈ s.filter Nat.Prime, Λ n := by
    unfold s
    rw [← th_real,th,← prime_sum x (fun n => Λ n)]
    apply sum_congr rfl
    intro p _
    rw [vonMangoldt_apply_prime p.prop]
  rw [ht,ho,twistedPsi,ordinary_eq,← sum_filter_add_sum_filter_not s Nat.Prime coeff,
    ← sum_filter_add_sum_filter_not s Nat.Prime (fun n => Λ n),
    add_sub_cancel_left,add_sub_cancel_left]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => coeff_bound n)
def doubled (S : Nat.Primes → Prop) (x : ℝ) :=
  2 * ∑ p ∈ (primes x).filter S, Real.log p.val
lemma small_or_sign (p : Nat.Primes) (hp2 : p.val ≠ 2) (hp3 : p.val ≠ 3) :
    split12 p ∨ inert12 p := by
  have h2 : ¬ 2 ∣ p.val := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two p.prop).mp h).symm
  have h3 : ¬ 3 ∣ p.val := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three p.prop).mp h).symm
  unfold split12 inert12
  omega
lemma compare_sums (x : ℝ) (S : Nat.Primes → Prop) (a : ℝ)
    (ha : (S = split12 ∧ a = 1) ∨ (S = inert12 ∧ a = -1)) :
    |doubled S x - (th x + a * twistedTheta x)| ≤ 3 := by
  let p2 : Nat.Primes := ⟨2,Nat.prime_two⟩
  let p3 : Nat.Primes := ⟨3,Nat.prime_three⟩
  let B : Finset Nat.Primes := {p2,p3}
  let f (p : Nat.Primes) := 2*(if S p then Real.log p.val else 0) -
    (Real.log p.val + a*(sign p.val * Real.log p.val))
  have hout (p : Nat.Primes) (hp : p ∉ B) : f p = 0 := by
    have h2 : p.val ≠ 2 := fun h => hp (by rw [show p = p2 from Subtype.ext h]; simp [B])
    have h3 : p.val ≠ 3 := fun h => hp (by rw [show p = p3 from Subtype.ext h]; simp [B])
    have hc := small_or_sign p h2 h3
    have hd : ¬(split12 p ∧ inert12 p) := by unfold split12 inert12; omega
    unfold f
    rw [sign_prime]
    rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> split_ifs <;> first | ring1 | tauto
  have hin (p : Nat.Primes) (hp : p ∈ B) : |f p| ≤ Real.log p.val := by
    have h₂ : ¬split12 p := by
      rcases mem_insert.mp hp with hp|hp
      · rw [hp]; norm_num [split12,p2]
      · rw [mem_singleton.mp hp]; norm_num [split12,p3]
    have h₃ : ¬inert12 p := by
      rcases mem_insert.mp hp with hp|hp
      · rw [hp]; norm_num [inert12,p2]
      · rw [mem_singleton.mp hp]; norm_num [inert12,p3]
    have hs : ¬ S p := by rcases ha with ⟨rfl,_⟩|⟨rfl,_⟩ <;> assumption
    have hn : 0 ≤ Real.log p.val := log_nonneg (by exact_mod_cast p.prop.one_lt.le)
    simp [f,hs,sign_prime,h₂,h₃,abs_of_nonneg hn]
  have he : doubled S x - (th x + a * twistedTheta x) = ∑ p ∈ primes x, f p := by
    rw [doubled,sum_filter,th,twistedTheta,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  have ht : ∑ p ∈ primes x, |f p| = ∑ p ∈ (primes x ∩ B), |f p| := by
    symm
    refine sum_subset inter_subset_left ?_
    intro p hp h
    rw [hout p (fun h' => h (mem_inter.mpr ⟨hp,h'⟩)),abs_zero]
  rw [ht]
  refine (sum_le_sum (fun p hp => hin p (mem_inter.mp hp).2)).trans ?_
  apply (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p _ _ =>
    log_nonneg (by exact_mod_cast p.prop.one_lt.le))).trans
  unfold B
  rw [sum_pair (by intro h; have := congrArg Subtype.val h; norm_num [p2,p3] at this : p2 ≠ p3)]
  change Real.log (↑(2:ℕ)) + Real.log (↑(3:ℕ)) ≤ 3
  push_cast
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
end
end Erdos364.Relative.AP12
end

-- === MOD: PrimeAsymptotic ===
section
namespace Erdos364.Relative.AP12
open Real Filter Chebyshev OAI.NumberTheory.Beal.PrimeEstimate
open scoped Classical
noncomputable section
lemma doubled_estimate {L x : ℝ} (h : Large L) (hs : Safe L) (hx : x = 10^12 * L^2)
    (S : Nat.Primes → Prop) (a : ℝ)
    (ha : (S = split12 ∧ a = 1) ∨ (S = inert12 ∧ a = -1)) :
    |doubled S x - exp x| ≤ exp (x-L) := by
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
    rw [← exp_add,exp_le_exp]
    nlinarith
  have hψ := ordinary_psi h hx
  unfold OAI.NumberTheory.Beal.PrimeEstimate.error at hψ
  have hc := compare_sums x S a ha
  rw [th_real] at hc
  have h0 : 1 ≤ exp (x-2*L) := one_le_exp (by nlinarith)
  have hh : |twistedTheta x| ≤ 9 * exp (x-2*L) := by
    have h1 := abs_le.mp (twist_estimate h hs hx)
    have h2 := abs_le.mp ((remove_powers x).trans (le_of_abs_le hz'))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h3 : |a * twistedTheta x| ≤ 9 * exp (x-2*L) := by
    rcases ha with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simpa using hh
  calc
    _ ≤ 16 * exp (x-2*L) := by
      have h4 := abs_le.mp hc
      have h5 := abs_le.mp h3
      have h6 := abs_le.mp hψ
      have h7 := abs_le.mp hz'
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    _ ≤ exp L * exp (x-2*L) := mul_le_mul_of_nonneg_right (by linarith [h.exp]) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring
theorem doubled_pnt (S : Nat.Primes → Prop) (ha : S = split12 ∨ S = inert12) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, |doubled S x - exp x| ≤ exp (x - c * √x) := by
  have hc : (0:ℝ) < 1/10^6 := by norm_num
  have ht := tendsto_sqrt_atTop.const_mul_atTop hc
  refine ⟨_,hc,?_⟩
  filter_upwards [ht.eventually eventually_large,ht.eventually eventually_safe,
    eventually_ge_atTop 0] with x h hs hx
  have he : x = 10^12 * ((1/10^6) * √x)^2 := by rw [mul_pow,sq_sqrt hx]; ring
  rcases ha with h₁|h₂
  · exact doubled_estimate h hs he S 1 (.inl ⟨h₁,rfl⟩)
  · exact doubled_estimate h hs he S (-1) (.inr ⟨h₂,rfl⟩)
end
end Erdos364.Relative.AP12
end

-- === MOD: PrimeMertens ===
section
noncomputable section
open Real Filter MeasureTheory Set
open OAI.NumberTheory.Beal.PrimeEstimate (primes mem_primes)
open scoped Topology Classical
namespace Erdos364.Relative.AP12
namespace Partial
abbrev P := Nat.Primes
def lp (p : P) := log p.val
lemma pp (p : P) : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
lemma lp_pos (p : P) : 0 < lp p := log_pos (by exact_mod_cast p.property.one_lt)
variable (S : P → Prop)
def amt (p : P) := if S p then 2 * lp p else 0
def wt (p : P) := amt S p / p.val
def th (x : ℝ) := ∑ p ∈ primes x, amt S p
lemma amt_nonneg (p : P) : 0 ≤ amt S p := by
  unfold amt
  split
  · exact mul_nonneg (by norm_num) (lp_pos p).le
  · exact le_rfl
lemma wt_nonneg (p : P) : 0 ≤ wt S p := div_nonneg (amt_nonneg S p) (pp p).le
lemma th_mono : Monotone (th S) := by
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact fun _ hp => mem_primes.mpr ((mem_primes.mp hp).trans hxy)
  · exact fun p _ _ => amt_nonneg S p
lemma th_eq (x : ℝ) : th S x = doubled S x := by
  rw [th,doubled,Finset.sum_filter,Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by simp [amt,lp,mul_ite]
lemma wt_eq (s : Finset P) : ∑ p ∈ s, wt S p = 2 * ∑ p ∈ s.filter S, log p.val / p.val := by
  rw [Finset.sum_filter,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : S p <;> simp [wt,amt,lp,hp,mul_div_assoc]
def e (t : ℝ) := th S t * exp (-t) - 1
lemma e_ii (a b : ℝ) : IntervalIntegrable (e S) volume a b :=
  (((th_mono S).intervalIntegrable.mul_continuousOn
    (continuous_id'.neg.rexp.continuousOn)).sub intervalIntegrable_const)
def step (p : P) : ℝ → ℝ :=
  (Ici (lp p)).indicator (fun t => amt S p * exp (-t))
lemma step_integral {p : P} {x : ℝ} (hp : p ∈ primes x) :
    ∫ t in Ioc 0 x, step S p t = wt S p - amt S p * exp (-x) := by
  have hx : lp p ≤ x := mem_primes.mp hp
  have h : Ioc 0 x ∩ Ici (lp p) = Icc (lp p) x := by
    ext t
    simp only [mem_inter_iff,mem_Ioc,mem_Ici,mem_Icc]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨(lp_pos p).trans_le h.1,h.2⟩,h.1⟩⟩
  rw [step,setIntegral_indicator measurableSet_Ici,h, integral_const_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -exp (-t)) (f' := fun t => exp (-t)) _
      (continuous_id'.neg.rexp.intervalIntegrable _ _)]
  · rw [exp_neg (lp p), lp, exp_log (pp p)]
    unfold wt
    ring
  · intro t _
    simpa using! (hasDerivAt_id' t).neg.exp.neg
lemma step_sum {x t : ℝ} (ht : t ≤ x) :
    th S t * exp (-t) = ∑ p ∈ primes x, step S p t := by
  have h : primes t = (primes x).filter (fun p => lp p ≤ t) := by
    ext p
    rw [Finset.mem_filter,mem_primes,mem_primes]
    exact ⟨fun h => ⟨h.trans ht,h⟩, And.right⟩
  rw [th,h,Finset.sum_mul,Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [step]
  split
  · rw [indicator_of_mem (by assumption)]
  · rw [indicator_of_notMem (by assumption)]
lemma cum {x : ℝ} (hx : 0 ≤ x) :
    ∑ p ∈ primes x, wt S p = x + 1 + e S x + ∫ t in 0..x, e S t := by
  have he : (∫ t in 0..x, e S t) + x = (∑ p ∈ primes x, wt S p) - th S x * exp (-x) := by
    calc
      _ = ∫ t in 0..x, e S t + 1 := by
        rw [intervalIntegral.integral_add (e_ii S ..) intervalIntegrable_const]
        simp
      _ = ∫ t in Ioc 0 x, ∑ p ∈ primes x, step S p t := by
        rw [intervalIntegral.integral_of_le hx]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        rw [e,sub_add_cancel,step_sum S ht.2]
      _ = _ := by
        rw [integral_finsetSum, th, Finset.sum_mul, ← Finset.sum_sub_distrib]
        · exact Finset.sum_congr rfl fun _ hp => step_integral S hp
        · exact fun p _ =>
            ((continuous_const.mul continuous_id'.neg.rexp).intervalIntegrable 0 x).1.integrable.indicator
              measurableSet_Ici
  rw [show th S x * exp (-x) = e S x + 1 by rw [e]; ring] at he
  linarith
def δ (d t : ℝ) := exp (-d * √t)
def major (d t : ℝ) := δ d t * (d / (4 * √t))
lemma delta_cont (d : ℝ) : Continuous (δ d) := by unfold δ; fun_prop
lemma majorant (ha : S = split12 ∨ S = inert12) :
    ∃ d, 0 < d ∧ ∀ᶠ t in atTop,
      0 < t ∧ |e S t| ≤ major d t ∧ |e S t| ≤ δ d t / 2 := by
  obtain ⟨c,hc,h⟩ := doubled_pnt S ha
  let d := c/2
  have hd : 0 < d := by positivity
  refine ⟨d, hd, ?_⟩
  filter_upwards [h, tendsto_sqrt_atTop.eventually (eventually_ge_atTop d),
    eventually_gt_atTop 0, tendsto_sqrt_atTop.eventually
      ((tendsto_exp_mul_div_rpow_atTop 1 d hd).eventually (eventually_ge_atTop (4/d)))]
    with t he ht ht₀ hb
  rw [rpow_one] at hb
  have he' : |e S t| ≤ major d t := by
    calc
      _ = |th S t - exp t| * exp (-t) := by
        rw [← abs_of_pos (exp_pos (-t)), ← abs_mul]
        rw [sub_mul, ← exp_add, add_neg_cancel, exp_zero,e]
      _ ≤ exp (t - c * √t) * exp (-t) :=
        mul_le_mul_of_nonneg_right (by rw [th_eq]; exact he) (by positivity)
      _ = δ d t * (1 / exp (d * √t)) := by
        rw [δ,mul_one_div,← exp_sub,← exp_add]
        dsimp [d]
        ring_nf
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        rw [div_le_div_iff₀ hd (by positivity)] at hb
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
  refine ⟨ht₀, he', he'.trans ?_⟩
  rw [major,div_eq_mul_one_div (δ d t)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [div_le_iff₀ (by positivity)]
  linarith
lemma major_ii {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) (d : ℝ) :
    IntervalIntegrable (major d) volume x y := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hy]
  refine (delta_cont d).continuousOn.mul (continuousOn_const.div
    (continuousOn_const.mul continuousOn_id.sqrt) (fun t ht => ?_))
  have := hx.trans_le ht.1
  positivity
lemma major_deriv (d : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => -(δ d t / 2)) (major d t) t := by
  convert! ((((hasDerivAt_sqrt ht.ne').const_mul (-d)).exp).div_const 2).neg using 1
  unfold major δ
  ring
def interval (x y : ℝ) := primes y \ primes x
lemma interval_mem {x y : ℝ} {p : P} :
    p ∈ interval x y ↔ lp p ≤ y ∧ x < lp p := by
  rw [interval,Finset.mem_sdiff,mem_primes,mem_primes,not_le]
  rfl
lemma mertens_interval (ha : S = split12 ∨ S = inert12) :
    ∃ d, 0 < d ∧ ∃ a, ∀ x y : ℝ, a ≤ x → x ≤ y →
      |(∑ p ∈ interval x y, wt S p) - (y-x)| ≤ δ d x := by
  obtain ⟨d,hd,h⟩ := majorant S ha
  obtain ⟨a,ha⟩ := eventually_atTop.1 h
  refine ⟨d,hd,a, fun x y hx hy => ?_⟩
  obtain ⟨hx₀,_,hx'⟩ := ha x hx
  have hy' := (ha y (hx.trans hy)).2.2
  have hi := intervalIntegral.norm_integral_le_of_norm_le hy (f := e S)
    (Eventually.of_forall fun t ht => (ha t (hx.trans ht.1.le)).2.1)
    (major_ii hx₀ hy d)
  rw [Real.norm_eq_abs, intervalIntegral.integral_eq_sub_of_hasDerivAt _
    (major_ii hx₀ hy d) (f := fun t => -(δ d t / 2))] at hi
  · have hs : primes x ⊆ primes y :=
      fun _ hp => mem_primes.mpr ((mem_primes.mp hp).trans hy)
    rw [interval,Finset.sum_sdiff_eq_sub hs,cum S hx₀.le,cum S (hx₀.le.trans hy),abs_le]
    have := intervalIntegral.integral_add_adjacent_intervals (e_ii S 0 x) (e_ii S x y)
    rw [abs_le] at hx' hy' hi
    constructor <;> linarith
  · rw [uIcc_of_le hy]
    exact fun t ht => major_deriv d (hx₀.trans_le ht.1)
lemma wt_mono {s t : Finset P} (h : s ⊆ t) :
    ∑ p ∈ s, wt S p ≤ ∑ p ∈ t, wt S p :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun p _ _ => wt_nonneg S p)
lemma mertens (ha : S = split12 ∨ S = inert12) :
    ∃ d, 0 < d ∧ ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x ≤ y → ∀ s : Finset P,
      (∀ p, x < lp p → lp p < y → p ∈ s) →
      (∀ p ∈ s, x ≤ lp p ∧ lp p ≤ y) →
      |(∑ p ∈ s, wt S p) - (y-x)| ≤ δ d x := by
  obtain ⟨d,hd,a,h⟩ := mertens_interval S ha
  refine ⟨d,hd,?_⟩
  filter_upwards [eventually_gt_atTop a] with x hx y hy s h₁ h₂
  let W := ∑ p ∈ s, wt S p
  refine abs_le.mpr ⟨?_, ?_⟩
  · rcases hy.eq_or_lt with rfl|hy
    · rw [sub_self, sub_zero]
      exact (neg_nonpos.mpr (exp_pos _).le).trans (Finset.sum_nonneg fun p _ => wt_nonneg S p)
    have hc : Continuous (fun t => W - (t-x)) := by fun_prop
    apply ge_of_tendsto (hc.continuousWithinAt (s := Iio y) (x := y))
    filter_upwards [Ioo_mem_nhdsLT hy] with t ht
    exact (abs_le.mp (h x t hx.le ht.1.le)).1.trans (sub_le_sub (wt_mono S (by
      intro p hp
      exact h₁ p (interval_mem.mp hp).2 ((interval_mem.mp hp).1.trans_lt ht.2))) le_rfl)
  · have hc : Continuous (fun t => W - (y-t)) := by fun_prop
    apply le_of_tendsto_of_tendsto (hc.continuousWithinAt (s := Iio x) (x := x))
      (delta_cont d).continuousWithinAt
    filter_upwards [Ioo_mem_nhdsLT hx] with t ht
    have hs : s ⊆ interval t y :=
      fun p hp => interval_mem.mpr ⟨(h₂ p hp).2,ht.2.trans_le (h₂ p hp).1⟩
    exact (sub_le_sub (wt_mono S hs) le_rfl).trans
      (abs_le.mp (h t y ht.1.le (ht.2.le.trans hy))).2
end Partial
theorem primeResult (S : Nat.Primes → Prop) (ha : S = split12 ∨ S = inert12) :
    PrimeResult S where
  theta := by
    obtain ⟨c,hc,h⟩ := doubled_pnt S ha
    refine ⟨c,hc,?_⟩
    filter_upwards [h] with x hx
    unfold doubled at hx
    rw [abs_le] at hx ⊢
    constructor <;> linarith [exp_pos (x-c*√x)]
  mertens := by
    obtain ⟨d,hd,h⟩ := Partial.mertens S ha
    refine ⟨d,hd,?_⟩
    filter_upwards [h] with x hx y hy s h₁ h₂
    specialize hx y hy s h₁ h₂
    rw [Partial.wt_eq,Partial.δ,abs_le] at hx
    exact abs_le.mpr ⟨by linarith [exp_pos (-d*√x)],by linarith [exp_pos (-d*√x)]⟩
end Erdos364.Relative.AP12
namespace Erdos364.Relative
theorem split12_result : PrimeResult split12 := AP12.primeResult _ (.inl rfl)
theorem inert12_result : PrimeResult inert12 := AP12.primeResult _ (.inr rfl)
end Erdos364.Relative
end


theorem OMA.solution : OMA.R_arxiv_1801_04770_R2_H1_R2_H1_R1_H4_R1_H2_R1.H2 := by
  intro S hS
  have h := Erdos364.Relative.AP12.primeResult S hS
  refine ⟨?_, h.mertens⟩
  obtain ⟨c, hc, hx⟩ := h.theta
  refine ⟨c, hc, ?_⟩
  filter_upwards [hx] with x hxx s hs
  have heq : s = OAI.NumberTheory.Beal.PrimeEstimate.primes x := by
    ext p
    rw [hs, OAI.NumberTheory.Beal.PrimeEstimate.mem_primes]
  simpa only [heq] using hxx
