import OMAStatements.S_arxiv_2502_01466_c2
import Mathlib

namespace OMA.S_arxiv_2502_01466_c2.Proof

open MeasureTheory Set Function

lemma d_int {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v : Plane) :
    Integrable fun p => fderiv ℝ f p v ^ 2 :=
  (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hc.fderiv_apply ℝ v)).integrable_sq

lemma f_int {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable fun p => f p ^ 2 :=
  (hf.continuous.memLp_of_hasCompactSupport hc).integrable_sq

lemma isSubcritical_mono {D₁ D₂ : Set Plane} (hsub : D₁ ⊆ D₂) {k : ℝ}
    (hk : IsSubcritical D₂ k) : IsSubcritical D₁ k := by
  intro f hf hc
  refine (hk f hf hc).trans ?_
  have := setIntegral_mono_set (f_int hf hc).integrableOn
    (ae_of_all _ fun p => sq_nonneg (f p)) hsub.eventuallyLE
  unfold quadraticForm
  gcongr

lemma line_bound {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (c x y : ℝ) :
    c * f (x, y) ^ 2 ≤ ∫ t, (f (t, y) ^ 2 + c ^ 2 * fderiv ℝ f (t, y) (1, 0) ^ 2) := by
  have h : Integrable fun t => f (t, y) ^ 2 + c ^ 2 * fderiv ℝ f (t, y) (1, 0) ^ 2 := by
    have := hf.continuous
    have := hf.continuous_fderiv one_ne_zero
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (.intro (hc.image continuous_fst) fun t ht => ?_)
    have h' : (t, y) ∉ tsupport f := fun h => ht ⟨_, h, rfl⟩
    simp [image_eq_zero_of_notMem_tsupport h', fderiv_of_notMem_tsupport ℝ h']
  have hg : ContDiff ℝ 1 fun t : ℝ => f (t, y) ^ 2 := (hf.comp (contDiff_prodMk_left y)).pow 2
  have hgc : HasCompactSupport fun t : ℝ => f (t, y) ^ 2 :=
    .intro (hc.image continuous_fst) fun t ht => by
      simp [image_eq_zero_of_notMem_tsupport (f := f) (x := (t, y)) fun h => ht ⟨_, h, rfl⟩]
  rw [← hgc.integral_Iic_deriv_eq hg x, ← integral_const_mul]
  refine (Real.le_norm_self _).trans ((norm_integral_le_of_norm_le h.integrableOn
    (ae_of_all _ fun t => ?_)).trans (setIntegral_le_integral h (ae_of_all _ fun t => by positivity)))
  have hd : HasDerivAt (fun s => f (s, y)) (fderiv ℝ f (t, y) (1, 0)) t :=
    (hf.differentiable one_ne_zero (t, y)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
  rw [deriv_fun_pow hd.differentiableAt, hd.deriv, Real.norm_eq_abs, abs_le]
  norm_num
  constructor <;> nlinarith [sq_nonneg (f (t, y) - c * fderiv ℝ f (t, y) (1, 0)),
    sq_nonneg (f (t, y) + c * fderiv ℝ f (t, y) (1, 0))]

lemma strip_subcritical {D : Set Plane} (hb : Bornology.IsBounded D) :
    ∃ k : ℝ, 0 < k ∧ IsSubcritical D k := by
  obtain ⟨R, hR, hD⟩ := hb.subset_ball_lt 0 0
  refine ⟨1 / (4 * R), by positivity, fun f hf hc => ?_⟩
  have hF : Integrable (fun p : Plane => f p ^ 2 + (4 * R) ^ 2 * fderiv ℝ f p (1, 0) ^ 2) :=
    (f_int hf hc).add ((d_int hf hc _).const_mul _)
  have key : ∀ x : ℝ, ‖4 * R * ∫ y, f (x, y) ^ 2‖ ≤
      ∫ p : Plane, (f p ^ 2 + (4 * R) ^ 2 * fderiv ℝ f p (1, 0) ^ 2) := by
    intro x
    rw [Real.norm_of_nonneg (by positivity), ← integral_const_mul, Measure.volume_eq_prod,
      integral_prod_symm _ hF]
    exact integral_mono_of_nonneg (ae_of_all _ fun y => by positivity) hF.integral_prod_right
      (ae_of_all _ fun y => line_bound hf hc _ x y)
  have h1 := (Real.le_norm_self _).trans
    (norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top (μ := volume) (a := -R) (b := R)) fun x _ => key x)
  rw [integral_const_mul, Real.volume_real_Icc_of_le (by linarith)] at h1
  have h2 : ∫ p in D, f p ^ 2 ≤ ∫ x in Icc (-R) R, ∫ y, f (x, y) ^ 2 := by
    refine (setIntegral_mono_set (f_int hf hc).integrableOn (ae_of_all _ fun p => sq_nonneg (f p))
      (show D ⊆ Icc (-R) R ×ˢ univ from fun p hp => ?_).eventuallyLE).trans_eq ?_
    · exact ⟨abs_le.1 ((norm_fst_le p).trans (mem_ball_zero_iff.1 (hD hp)).le), trivial⟩
    · exact (setIntegral_prod (s := Icc (-R) R) (t := univ) (fun p => f p ^ 2)
        (f_int hf hc).integrableOn).trans (by simp)
  have h3 : ∫ p : Plane, (f p ^ 2 + (4 * R) ^ 2 * fderiv ℝ f p (1, 0) ^ 2) ≤
      (∫ p, f p ^ 2) + (4 * R) ^ 2 * ∫ p, energyDensity f p := by
    rw [integral_add (f_int hf hc) ((d_int hf hc _).const_mul _), integral_const_mul]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    exact integral_mono (d_int hf hc _) ((d_int hf hc _).add (d_int hf hc (0, 1)))
      fun p => le_add_of_nonneg_right (sq_nonneg _)
  have h4 : 2 * ∫ p in D, f p ^ 2 ≤ (∫ p, f p ^ 2) + (4 * R) ^ 2 * ∫ p, energyDensity f p := by
    nlinarith
  have h5 := mul_nonneg (sq_nonneg (1 / (4 * R))) (sub_nonneg.2 h4)
  have h6 : (1 / (4 * R)) ^ 2 * (4 * R) ^ 2 = 1 := by field_simp
  unfold quadraticForm
  linear_combination h5 + (∫ p, energyDensity f p) * h6

lemma subcritical_bddAbove {D : Set Plane} (hopen : IsOpen D) (hne : D.Nonempty) :
    BddAbove {k : ℝ | 0 < k ∧ IsSubcritical D k} := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨f, hfD, hc, hf, -, hfp⟩ := exists_contDiff_tsupport_subset (n := 1) (hopen.mem_nhds hp)
  have hD : ∫ q in D, f q ^ 2 = ∫ q, f q ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by
      simp [image_eq_zero_of_notMem_tsupport fun h => hq (hfD h)]
  have hpos : 0 < ∫ q, f q ^ 2 :=
    integral_pos_of_integrable_nonneg_nonzero (x := p) (hf.continuous.pow 2) (f_int hf hc)
      (fun q => sq_nonneg (f q)) (by simp [hfp])
  refine ⟨1 + (∫ q, energyDensity f q) / ∫ q, f q ^ 2, fun k hk => ?_⟩
  have hq := hk.2 f hf hc
  rw [quadraticForm, hD] at hq
  have : k ^ 2 ≤ (∫ q, energyDensity f q) / ∫ q, f q ^ 2 := by
    rw [le_div_iff₀ hpos]
    linarith
  nlinarith [sq_nonneg (k - 1), sq_nonneg k]

end OMA.S_arxiv_2502_01466_c2.Proof

open OMA.S_arxiv_2502_01466_c2 OMA.S_arxiv_2502_01466_c2.Proof in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_01466_c2.main := by
  refine ⟨fun D₁ D₂ _ _ h k _ hk => isSubcritical_mono h hk, fun D hD => ?_,
    fun D₁ D₂ h₁ h₂ h => csSup_le_csSup (subcritical_bddAbove h₁.1 h₁.2.2.1.nonempty)
      (strip_subcritical h₂.2.1) fun k hk => ⟨hk.1, isSubcritical_mono h hk.2⟩⟩
  have hne := strip_subcritical hD.2.1
  have hbdd := subcritical_bddAbove hD.1 hD.2.2.1.nonempty
  obtain ⟨k0, hk0⟩ := hne
  refine ⟨hk0.1.trans_le (le_csSup hbdd hk0), hbdd, fun f hf hc => ?_⟩
  have hclosed : IsClosed {k : ℝ | 0 ≤ quadraticForm D k f} :=
    isClosed_le continuous_const (by unfold quadraticForm; fun_prop)
  exact closure_minimal (fun k hk => hk.2 f hf hc) hclosed (csSup_mem_closure ⟨k0, hk0⟩ hbdd)
