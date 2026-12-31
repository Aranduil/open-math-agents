import OMAStatements.S_mo_464624
import Mathlib

namespace OMA.S_mo_464624_sol
open OMA.S_mo_464624
open MeasureTheory intervalIntegral

lemma kc : Continuous kernel := by
  unfold kernel
  have h1 := Real.continuous_mul_log
  have h2 : Continuous fun x : ℝ => (1-x) * Real.log (1-x) :=
    h1.comp (continuous_const.sub continuous_id)
  exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
    (Real.continuous_exp.comp (h1.add h2))

noncomputable def I (p q : ℕ) (x : ℝ) : ℝ := ∫ y in (0:ℝ)..1, x^p * y^q * kernel (x*y)

lemma Fc (p q : ℕ) : Continuous (Function.uncurry fun x y : ℝ => x^p * y^q * kernel (x*y)) := by
  have := kc
  fun_prop

lemma Ic (p q : ℕ) : Continuous (I p q) := by
  unfold I
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (Fc p q) 0 1

lemma mixed_eq (p q : ℕ) : mixed p q = ∫ x in (0:ℝ)..1, I p q x := rfl

lemma mixed_symm (p q : ℕ) : mixed p q = mixed q p := by
  unfold mixed
  rw [intervalIntegral_intervalIntegral_swap]
  · congr 1; ext x; congr 1; ext y; rw [mul_comm y x]; ring
  · have h : IntegrableOn (Function.uncurry fun x y : ℝ => x^p * y^q * kernel (x*y))
        (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) :=
      (Fc p q).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine h.mono_set ?_
    simp only [Set.uIoc_of_le zero_le_one]
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self

noncomputable def G (q : ℕ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, t^q * kernel t

lemma gc (q : ℕ) : Continuous fun t : ℝ => t^q * kernel t := by
  have := kc; fun_prop

lemma I_eq (p q : ℕ) (hpq : q < p) (hp : 0 < p) (x : ℝ) (hx : 0 ≤ x) :
    I p q x = x^(p-q-1) * G q x := by
  rcases hx.eq_or_lt with h | h
  · subst h; simp [I, G, zero_pow hp.ne']
  · unfold I G
    have e : ∀ y : ℝ, x^p * y^q * kernel (x*y) = x^(p-q) * ((x*y)^q * kernel (x*y)) := by
      intro y
      have : x^p = x^(p-q) * x^q := by rw [← pow_add]; congr 1; omega
      rw [this, mul_pow]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun t => t^q * kernel t) h.ne']
    simp only [mul_zero, mul_one, smul_eq_mul]
    have : x^(p-q) = x^(p-q-1) * x := by rw [← pow_succ]; congr 1; omega
    rw [this]; field_simp

lemma part1 (p q : ℕ) (hq : 0 < q) (hpq : q < p) : mixed p q = divided p q := by
  have hp : 0 < p := by omega
  rw [mixed_eq]
  rw [intervalIntegral.integral_congr (g := fun x => x^(p-q-1) * G q x)]
  swap
  · intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact I_eq p q hpq hp x hx.1
  have hne : ((p:ℝ) - q) ≠ 0 := by
    have : (q:ℝ) < p := by exact_mod_cast hpq
    linarith
  have hcast : ((p - q : ℕ) : ℝ) = (p:ℝ) - q := by push_cast [hpq.le]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => (s^(p-q) * G q s - G p s) / ((p:ℝ) - q))]
  · simp [G, divided]
    field_simp
    rfl
  · intro x _
    have h1 := ((gc q).integral_hasStrictDerivAt 0 x).hasDerivAt
    have h2 := ((gc p).integral_hasStrictDerivAt 0 x).hasDerivAt
    have h3 := ((hasDerivAt_pow (p-q) x).mul h1).sub h2
    have h4 := h3.div_const ((p:ℝ) - q)
    refine h4.congr_deriv ?_
    rw [hcast]
    have : x^p = x^(p-q) * x^q := by rw [← pow_add]; congr 1; omega
    have h5 : x^(p-q) = x^(p-q-1) * x := by rw [← pow_succ]; congr 1; omega
    rw [this, h5]
    field_simp
    unfold G
    ring
  · apply Continuous.intervalIntegrable
    have : Continuous (G q) := by
      unfold G; exact continuous_primitive (fun a b => (gc q).intervalIntegrable a b) 0
    fun_prop

lemma part1' (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) : mixed p q = divided p q := by
  rcases lt_or_gt_of_ne hpq with h | h
  · rw [mixed_symm, part1 q p hp h]
    unfold divided
    rw [← neg_sub (moment q), ← neg_sub (q:ℝ), div_neg, neg_div]
  · exact part1 p q hq h

lemma I_shift (p i : ℕ) (x : ℝ) : I (p+1+i) p x = x^(i+1) * I p p x := by
  unfold I
  rw [← intervalIntegral.integral_const_mul]
  congr 1; ext y; ring

lemma diff_eq (p : ℕ) (hp : 0 < p) : ∀ j i : ℕ,
    difference (fun i => divided (p+1+i) p) j i
      = ∫ x in (0:ℝ)..1, x^(i+1) * (1-x)^j * I p p x := by
  intro j
  induction j with
  | zero =>
    intro i
    simp only [difference]
    rw [← part1' (p+1+i) p (by omega) hp (by omega), mixed_eq]
    congr 1; ext x; rw [I_shift]; ring
  | succ j ih =>
    intro i
    simp only [difference]
    rw [ih i, ih (i+1), ← intervalIntegral.integral_sub]
    · congr 1; ext x; ring
    · apply Continuous.intervalIntegrable; have := Ic p p; fun_prop
    · apply Continuous.intervalIntegrable; have := Ic p p; fun_prop

theorem sol : (∀ p q : ℕ, 0 < p → 0 < q → p ≠ q → mixed p q = divided p q) ∧
    (∀ p : ℕ, 0 < p → HasSum
      (fun j => difference (fun i => divided (p+1+i) p) j 0) (mixed p p)) := by
  refine ⟨fun p q hp hq hpq => part1' p q hp hq hpq, ?_⟩
  intro p hp
  have hd := diff_eq p hp
  simp_rw [hd]
  rw [mixed_eq]
  have hJ := Ic p p
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n x => x^(0+1) * (1-x)^n * |I p p x|)
  · intro n; exact (by fun_prop : Continuous fun x : ℝ => x^(0+1) * (1-x)^n * I p p x).aestronglyMeasurable
  · intro n
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by have := hx.1.le; positivity),
      abs_of_nonneg (by have := hx.2; exact pow_nonneg (by linarith) _)]
  · refine Filter.Eventually.of_forall (fun x hx => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hx
    have := (summable_geometric_of_lt_one (r := 1-x) (by linarith [hx.2]) (by linarith [hx.1]))
    exact (this.mul_left _).mul_right _
  · rw [intervalIntegrable_congr (g := fun x => |I p p x|)]
    · exact (continuous_abs.comp hJ).intervalIntegrable _ _
    · intro x hx
      rw [Set.uIoc_of_le zero_le_one] at hx
      have h := (hasSum_geometric_of_lt_one (r := 1-x) (by linarith [hx.2]) (by linarith [hx.1]))
      have h2 := (h.mul_left (x^(0+1))).mul_right (|I p p x|)
      simp only at h2 ⊢
      rw [h2.tsum_eq]
      have : x ≠ 0 := hx.1.ne'
      simp only [sub_sub_cancel, zero_add, pow_one]
      rw [mul_inv_cancel₀ this, one_mul]
  · refine Filter.Eventually.of_forall (fun x hx => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hx
    have h := (hasSum_geometric_of_lt_one (r := 1-x) (by linarith [hx.2]) (by linarith [hx.1]))
    have h2 := (h.mul_left (x^(0+1))).mul_right (I p p x)
    show HasSum (fun n => x^(0+1)*(1-x)^n*I p p x) (I p p x)
    have : x ≠ 0 := hx.1.ne'
    have e : x ^ (0 + 1) * (1 - (1 - x))⁻¹ * I p p x = I p p x := by
      rw [sub_sub_cancel, zero_add, pow_one, mul_inv_cancel₀ this, one_mul]
    rw [e] at h2
    exact h2

end OMA.S_mo_464624_sol

theorem OMA.solution : type_of% @OMA.S_mo_464624.main := OMA.S_mo_464624_sol.sol
