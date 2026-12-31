import OMAStatements.S_mo_421973
import Mathlib

namespace OMA.P_mo_421973

open OMA.S_mo_421973
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p)[X] K]
  [Algebra (RatFunc (ZMod p)) K] [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) K]
  [FunctionField (ZMod p) K]

noncomputable def gen (S : Subalgebra (ZMod p)[X] K) (P : MaximalSpectrum S) : (ZMod p)[X] :=
  Submodule.IsPrincipal.generator (Ideal.comap (algebraMap (ZMod p)[X] S) P.asIdeal)

lemma fiber_card (S : Subalgebra (ZMod p)[X] K) (g : (ZMod p)[X])
    (t : Finset (MaximalSpectrum S)) (ht : ∀ P ∈ t, gen S P = g) :
    t.card ≤ Module.finrank (RatFunc (ZMod p)) K := by
  classical
  have hcomap : ∀ P ∈ t,
      Ideal.comap (algebraMap (ZMod p)[X] S) P.asIdeal = Ideal.span {g} := fun P hP =>
    ht P hP ▸ (Ideal.span_singleton_generator _).symm
  have hcrt : ∀ j : t, ∃ r : S, ∀ i : t, r - (Pi.single j 1 : t → S) i ∈ i.1.asIdeal := fun _ =>
    Ideal.exists_forall_sub_mem_ideal (fun a b h => Ideal.isCoprime_iff_sup_eq.2
      (a.1.isMaximal.coprime_of_ne b.1.isMaximal
        fun h' => h (Subtype.ext (MaximalSpectrum.ext h')))) _
  choose e he using hcrt
  have hS : ∀ c : t → (ZMod p)[X], ∑ P, c P • e P = 0 → ∀ j : t, g ∣ c j := by
    intro c hc j
    have h := congrArg (Ideal.Quotient.mk j.1.asIdeal) hc
    simp only [map_sum, Algebra.smul_def, map_mul, fun P => Ideal.Quotient.eq.2 (he P j),
      Pi.single_apply, apply_ite, map_one, map_zero, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hcomap j.1 j.2] at h
    exact Ideal.mem_span_singleton.1 h
  have hli : LinearIndependent (ZMod p)[X] e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    by_contra hcj
    obtain ⟨c', hc', h1⟩ := Finset.extract_gcd c ⟨j, Finset.mem_univ j⟩
    have hc'0 : ∑ P, c' P • e P = 0 := by
      have h7 : Finset.univ.gcd c • ∑ P, c' P • e P = 0 := by
        rw [Finset.smul_sum, ← hc]
        exact Finset.sum_congr rfl fun P hP => by rw [hc' P hP, mul_smul]
      rw [Algebra.smul_def] at h7
      refine (mul_eq_zero.1 h7).resolve_left fun h => hcj ?_
      refine Finset.gcd_eq_zero_iff.1 (FunctionField.algebraMap_injective (ZMod p) K ?_) j
        (Finset.mem_univ j)
      rw [map_zero]
      exact congrArg Subtype.val h
    have := isUnit_of_dvd_one (h1 ▸ Finset.dvd_gcd fun P _ => hS c' hc'0 P)
    exact j.1.isMaximal.ne_top (Ideal.comap_eq_top_iff.1
      (hcomap j.1 j.2 ▸ Ideal.span_singleton_eq_top.2 this))
  simpa using ((LinearIndependent.iff_fractionRing (ZMod p)[X] (RatFunc (ZMod p))).1
    (hli.map' S.val.toLinearMap
      (LinearMap.ker_eq_bot.2 Subtype.val_injective))).fintype_card_le_finrank

lemma card_ge (S : Subalgebra (ZMod p)[X] K) (P : MaximalSpectrum S)
    (hfin : Finite (S ⧸ P.asIdeal)) :
    p ^ (gen S P).natDegree ≤ Nat.card (S ⧸ P.asIdeal) := by
  have hinj : Function.Injective
      (fun q : Polynomial.degreeLT (ZMod p) (gen S P).natDegree =>
        Ideal.Quotient.mk P.asIdeal (algebraMap (ZMod p)[X] S q.1)) := by
    intro q1 q2 h
    rw [Ideal.Quotient.eq, ← map_sub, ← Ideal.mem_comap,
      Submodule.IsPrincipal.mem_iff_generator_dvd] at h
    by_contra hne
    replace hne : q1.1 - q2.1 ≠ 0 := sub_ne_zero.2 (Subtype.coe_ne_coe.2 hne)
    exact ((Polynomial.natDegree_le_of_dvd h hne).trans_lt
      ((Polynomial.natDegree_lt_iff_degree_lt hne).2
        (Polynomial.mem_degreeLT.1 (sub_mem q1.2 q2.2)))).false
  simpa [Nat.card_congr (Polynomial.degreeLTEquiv (ZMod p) _).toEquiv] using
    Nat.card_le_card_of_injective _ hinj

noncomputable def u (S : Subalgebra (ZMod p)[X] K) (P : MaximalSpectrum S) : ℝ :=
  ((p : ℝ) ^ (2 * (gen S P).natDegree))⁻¹

lemma summable_u (S : Subalgebra (ZMod p)[X] K) : Summable (u S) := by
  classical
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hs := (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp)).mul_left
    ((Module.finrank (RatFunc (ZMod p)) K : ℝ) * p)
  refine summable_of_sum_le (fun _ => by unfold u; positivity) fun v => (?_ : _ ≤ _).trans
    (hs.sum_le_tsum (v.image fun P => (gen S P).natDegree) fun _ _ => by positivity)
  unfold u
  rw [Finset.sum_comp (fun d => ((p : ℝ) ^ (2 * d))⁻¹)]
  refine Finset.sum_le_sum fun d _ => ?_
  have : (v.filter fun P => (gen S P).natDegree = d).card ≤
      Module.finrank (RatFunc (ZMod p)) K * p ^ (d + 1) := by
    refine (Finset.card_le_mul_card_image
      (f := fun P (i : Fin (d + 1)) => (gen S P).coeff i) _ _ fun a ha => ?_).trans
      (Nat.mul_le_mul_left _ ((Finset.card_le_univ _).trans_eq (by simp)))
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 ha
    refine fiber_card S (gen S Q) _ fun P hP => ?_
    rw [Finset.mem_filter] at hP
    exact (Polynomial.ext_iff_natDegree_le (Finset.mem_filter.1 hP.1).2.le
      (Finset.mem_filter.1 hQ).2.le).2 fun i hi => congrFun hP.2 ⟨i, Nat.lt_succ_of_le hi⟩
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 this) (by positivity)).trans_eq ?_
  push_cast
  rw [inv_pow, pow_succ, pow_mul']
  field_simp

lemma norm_x_le (S : Subalgebra (ZMod p)[X] K) (P : MaximalSpectrum S) (s : ℂ)
    (hs : 3 < s.re) :
    ‖(Nat.card (S ⧸ P.asIdeal) : ℂ) ^ (-s)‖ ≤ u S P ∧
      ‖(Nat.card (S ⧸ P.asIdeal) : ℂ) ^ (-s)‖ < 1 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rcases (Nat.card (S ⧸ P.asIdeal)).eq_zero_or_pos with h0 | hpos
  · rw [h0, Nat.cast_zero, Complex.zero_cpow (neg_ne_zero.2 (by rintro rfl; norm_num at hs)),
      norm_zero]
    exact ⟨by unfold u; positivity, one_pos⟩
  · have : Finite (S ⧸ P.asIdeal) := Nat.finite_of_card_ne_zero hpos.ne'
    have := P.isMaximal
    let := Ideal.Quotient.field P.asIdeal
    have hN1 : (1 : ℝ) < Nat.card (S ⧸ P.asIdeal) := Nat.one_lt_cast.2 Finite.one_lt_card
    rw [Complex.norm_natCast_cpow_of_pos hpos, Complex.neg_re]
    refine ⟨(Real.rpow_le_rpow_of_exponent_le hN1.le (show -s.re ≤ -2 by linarith)).trans ?_,
      Real.rpow_lt_one_of_one_lt_of_neg hN1 (by linarith)⟩
    rw [Real.rpow_neg (by positivity), Real.rpow_two, u, pow_mul']
    gcongr
    exact_mod_cast card_ge S P inferInstance

noncomputable def G (S : Subalgebra (ZMod p)[X] K) (s : ℂ) : ℂ :=
  ∏' P : MaximalSpectrum S, (1 + -((Nat.card (S ⧸ P.asIdeal) : ℂ) ^ (-s)))

lemma hasProd_factor (S : Subalgebra (ZMod p)[X] K) (s : ℂ) (hs : 3 < s.re) :
    G S s ≠ 0 ∧ HasProd (factor (R := S) s) (G S s)⁻¹ := by
  have hm : Summable (fun P : MaximalSpectrum S => ‖-((Nat.card (S ⧸ P.asIdeal) : ℂ) ^ (-s))‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun P => by rw [norm_neg]; exact (norm_x_le S P s hs).1) (summable_u S)
  have h0 : G S s ≠ 0 := tprod_one_add_ne_zero_of_summable
    (fun P h => (norm_x_le S P s hs).2.ne (by rw [← add_neg_eq_zero.1 h, norm_one])) hm
  exact ⟨h0, ((multipliable_one_add_of_summable hm).hasProd.inv₀ h0).congr_fun
    fun _ => by rw [factor, sub_eq_add_neg]⟩

lemma diffOn_zeta (S : Subalgebra (ZMod p)[X] K) :
    DifferentiableOn ℂ (zeta S) {s : ℂ | 3 < s.re} := by
  have hU : IsOpen {s : ℂ | 3 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdx : ∀ P : MaximalSpectrum S, DifferentiableOn ℂ
      (fun s : ℂ => -((Nat.card (S ⧸ P.asIdeal) : ℂ) ^ (-s))) {s : ℂ | 3 < s.re} := fun P s hs =>
    (differentiableAt_id.neg.const_cpow (Or.inr (neg_ne_zero.2
      (by rintro rfl; norm_num at hs)))).neg.differentiableWithinAt
  have hloc := Summable.hasProdLocallyUniformlyOn_one_add
    (f := fun (P : MaximalSpectrum S) (s : ℂ) => -((Nat.card (S ⧸ P.asIdeal) : ℂ) ^ (-s)))
    hU (summable_u S)
    (.of_forall fun P s hs => by rw [norm_neg]; exact (norm_x_le S P s hs).1)
    (fun P => (hdx P).continuousOn)
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hloc
  exact ((hloc.differentiableOn (.of_forall fun _ => DifferentiableOn.fun_finsetProd
    fun P _ => (differentiableOn_const 1).add (hdx P)) hU).inv
      fun w hw => (hasProd_factor S w hw).1).congr fun w hw => (hasProd_factor S w hw).2.tprod_eq

lemma cpow_periodic (S : Subalgebra (ZMod p)[X] K) (P : MaximalSpectrum S) (s : ℂ)
    (hs : 3 < s.re) :
    (Nat.card (S ⧸ P.asIdeal) : ℂ) ^ (-(s + period p)) =
      (Nat.card (S ⧸ P.asIdeal) : ℂ) ^ (-s) := by
  rcases (Nat.card (S ⧸ P.asIdeal)).eq_zero_or_pos with h0 | hpos
  · rw [h0, Nat.cast_zero, Complex.zero_cpow (ne_of_apply_ne Complex.re
        (by simp [period, -Complex.natCast_log, Complex.div_ofReal_re]; linarith)),
      Complex.zero_cpow (ne_of_apply_ne Complex.re (by simp; linarith))]
  · have : Finite (S ⧸ P.asIdeal) := Nat.finite_of_card_ne_zero hpos.ne'
    have := P.isMaximal
    let := Ideal.Quotient.field P.asIdeal
    have := charP_of_injective_ringHom ((Ideal.Quotient.mk P.asIdeal).comp
      ((algebraMap (ZMod p)[X] S).comp Polynomial.C)).injective p
    let := Fintype.ofFinite (S ⧸ P.asIdeal)
    obtain ⟨k, -, hk⟩ := FiniteField.card (S ⧸ P.asIdeal) p
    have hlogC : Complex.log p ≠ 0 := Complex.natCast_log ▸ Complex.ofReal_ne_zero.2
      (Real.log_pos (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).ne'
    have hNne : (Nat.card (S ⧸ P.asIdeal) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
    suffices h1 : (Nat.card (S ⧸ P.asIdeal) : ℂ) ^ (-period p) = 1 by
      rw [neg_add, Complex.cpow_add _ _ hNne, h1, mul_one]
    rw [Complex.cpow_def_of_ne_zero hNne, Complex.exp_eq_one_iff]
    refine ⟨-k, ?_⟩
    rw [← Complex.natCast_log, Nat.card_eq_fintype_card, hk, Nat.cast_pow, Real.log_pow, period]
    push_cast
    field_simp

lemma taylor_zero (S : Subalgebra (ZMod p)[X] K) (s : ℂ) (hs : 3 + ‖period p‖ < s.re) :
    HasSum (fun n : ℕ => ((n + 1).factorial : ℂ)⁻¹ * (period p ^ (n + 1) *
      iteratedDeriv (n + 1) (zeta S) s)) 0 := by
  have hs3 : 3 < s.re := by linarith [norm_nonneg (period p)]
  have hsub : Metric.ball s (s.re - 3) ⊆ {w : ℂ | 3 < w.re} := fun w hw => by
    rw [mem_ball_iff_norm] at hw
    have := (abs_le.1 (Complex.abs_re_le_norm (w - s))).1
    rw [Complex.sub_re] at this
    show 3 < w.re
    linarith
  have hT := Complex.hasSum_taylorSeries_on_ball ((diffOn_zeta S).mono hsub)
    (show s + period p ∈ Metric.ball s (s.re - 3) by
      rw [mem_ball_iff_norm, add_sub_cancel_left]; linarith)
  have hper : zeta S (s + period p) = zeta S s :=
    tprod_congr fun P => by unfold factor; rw [cpow_periodic S P s hs3]
  simpa [hper] using (hasSum_nat_add_iff' 1).2 hT

end OMA.P_mo_421973

open OMA.P_mo_421973 in
theorem OMA.solution : type_of% @OMA.S_mo_421973.main := by
  intro p _ K _ _ _ _ _ R
  refine ⟨div_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) ?_, fun s hs => ?_,
    taylor_zero R⟩
  · exact_mod_cast (Real.log_pos (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).ne'
  · have h := hasProd_factor R s hs
    exact ⟨h.2.multipliable.hasProd, h.2.tprod_eq.trans_ne (inv_ne_zero h.1)⟩
