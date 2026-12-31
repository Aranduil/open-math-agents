import OMAReductions.R_g_two_sided_simes_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof idea. For each index `i`, the p-values with `R i j ≠ 0` equal `p i` almost surely,
and the others are jointly independent of `p i`. Let `r` be the largest rejection count.
On the event that the count is `r`, exactly `r` indices satisfy `p i ≤ r α / m`. Setting the
p-values dependent on `p i` to zero does not change `r` there, so the event factors.
Summation over `r` and `i` gives the bound `α`.
-/

namespace OMA.P_g_two_sided_simes_R1_H1

open ProbabilityTheory MeasureTheory OMA.S_g_two_sided_simes
open scoped ENNReal

/-- Number of p-values under the k-th Simes threshold. -/
noncomputable def cnt {m : ℕ} (α : ℝ) (q : Fin m → ℝ) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin m => q i ≤ (k : ℝ) * α / (m : ℝ)).card

/-- `r` is the largest index that meets the Simes condition. -/
def Ev {m : ℕ} (α : ℝ) (r : ℕ) (q : Fin m → ℝ) : Prop :=
  r ≤ cnt α q r ∧ ∀ k, r < k → k ≤ m → cnt α q k < k

lemma thr_mono {m : ℕ} {α : ℝ} (hα : 0 < α) {a b : ℕ} (h : a ≤ b) :
    (a : ℝ) * α / (m : ℝ) ≤ (b : ℝ) * α / (m : ℝ) := by
  have : (a : ℝ) ≤ b := by exact_mod_cast h
  gcongr

lemma cnt_mono {m : ℕ} {α : ℝ} (hα : 0 < α) (q : Fin m → ℝ) {a b : ℕ} (h : a ≤ b) :
    cnt α q a ≤ cnt α q b := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans (thr_mono hα h)

lemma cnt_le {m : ℕ} (α : ℝ) (q : Fin m → ℝ) (k : ℕ) : cnt α q k ≤ m := by
  unfold cnt
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m))
    (fun i : Fin m => q i ≤ (k : ℝ) * α / (m : ℝ))

lemma cnt_eq {m : ℕ} {α : ℝ} (hα : 0 < α) {q : Fin m → ℝ} {r : ℕ} (hr : r ≤ m)
    (h : Ev α r q) : cnt α q r = r := by
  apply le_antisymm _ h.1
  rcases hr.eq_or_lt with h1 | h1
  · exact (cnt_le α q r).trans h1.ge
  · have := h.2 (r + 1) (by omega) (by omega)
    have := cnt_mono hα q (show r ≤ r + 1 by omega)
    omega

lemma exists_Ev {m : ℕ} {α : ℝ} {q : Fin m → ℝ} (h : rejects α q) :
    ∃ r ∈ Finset.Icc 1 m, Ev α r q := by
  classical
  obtain ⟨k, h1, h2, h3⟩ := h
  let S := (Finset.Icc 1 m).filter fun k => k ≤ cnt α q k
  have hS : S.Nonempty := ⟨k, by simp only [S, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨h1, h2⟩, h3⟩⟩
  have hmem := S.max'_mem hS
  have hmem' := hmem
  simp only [S, Finset.mem_filter] at hmem'
  refine ⟨S.max' hS, hmem'.1, hmem'.2, ?_⟩
  intro k hk hkm
  by_contra hc
  have : k ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, hkm⟩, by omega⟩
  have := S.le_max' k this
  omega

lemma Ev_disj {m : ℕ} {α : ℝ} {q : Fin m → ℝ} {r s : ℕ} (hr : r ≤ m) (hs : s ≤ m)
    (h : Ev α r q) (h' : Ev α s q) : r = s := by
  rcases lt_trichotomy r s with hl | hl | hl
  · have := h.2 s hl hs; have := h'.1; omega
  · exact hl
  · have := h'.2 r hl hr; have := h.1; omega

lemma measurable_cnt {m : ℕ} (α : ℝ) (k : ℕ) :
    Measurable (fun q : Fin m → ℝ => cnt α q k) := by
  unfold cnt
  simp only [Finset.card_filter]
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
    measurable_const measurable_const

lemma measurableSet_Ev {m : ℕ} (α : ℝ) (r : ℕ) :
    MeasurableSet {q : Fin m → ℝ | Ev α r q} := by
  have : {q : Fin m → ℝ | Ev α r q} = {q | r ≤ cnt α q r} ∩
      ⋂ k : ℕ, ⋂ _ : r < k, ⋂ _ : k ≤ m, {q | cnt α q k < k} := by
    ext q; simp [Ev]
  rw [this]
  refine (measurableSet_le measurable_const (measurable_cnt α r)).inter ?_
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_lt (measurable_cnt α k) measurable_const

/-- Setting to zero p-values that lie under the r-th threshold keeps the event. -/
lemma Ev_zero {m : ℕ} {α : ℝ} (hα : 0 < α) {q q' : Fin m → ℝ} {r : ℕ}
    (hq : ∀ j, q' j = q j ∨ (q' j = 0 ∧ q j ≤ (r : ℝ) * α / (m : ℝ)))
    (h : Ev α r q) : Ev α r q' := by
  have key : ∀ k, r ≤ k → cnt α q' k = cnt α q k := by
    intro k hk
    unfold cnt
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hq j with h1 | ⟨h1, h2⟩
    · rw [h1]
    · rw [h1]
      exact ⟨fun _ => h2.trans (thr_mono hα hk), fun _ => by positivity⟩
  refine ⟨by rw [key r le_rfl]; exact h.1, fun k hk hkm => ?_⟩
  rw [key k hk.le]
  exact h.2 k hk hkm

theorem core {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 0 < m) (p : Fin m → Ω → ℝ) (hp : ∀ i, Measurable (p i))
    (D : Fin m → Fin m → Prop) [∀ i j, Decidable (D i j)]
    (hD : ∀ i j, ¬ D i j → ∀ᵐ ω ∂μ, p j ω = p i ω)
    (hind : ∀ i, IndepFun (p i) (fun ω j => if D i j then p j ω else 0) μ)
    (hu : ∀ i t, μ {ω | p i ω ≤ t} ≤ ENNReal.ofReal t) {α : ℝ} (hα : 0 < α) :
    μ {ω | rejects α (fun i => p i ω)} ≤ ENNReal.ofReal α := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let p0 : Fin m → Ω → Fin m → ℝ := fun i ω j => if D i j then p j ω else 0
  have hp0 : ∀ i, Measurable (p0 i) := by
    intro i
    refine measurable_pi_lambda _ fun j => ?_
    by_cases h : D i j
    · simpa [p0, h] using hp j
    · simp [p0, h]
  let E : ℕ → Set Ω := fun r => {ω | Ev α r (fun i => p i ω)}
  let F : Fin m → ℕ → Set Ω := fun i r => p0 i ⁻¹' {q | Ev α r q}
  have hE : ∀ r, MeasurableSet (E r) := fun r =>
    (measurable_pi_lambda (fun ω i => p i ω) hp) (measurableSet_Ev α r)
  have hF : ∀ i r, MeasurableSet (F i r) := fun i r => hp0 i (measurableSet_Ev α r)
  let A : Fin m → ℕ → Set Ω := fun i r => {ω | p i ω ≤ (r : ℝ) * α / (m : ℝ)}
  have hA : ∀ i r, MeasurableSet (A i r) := fun i r => measurableSet_le (hp i) measurable_const
  have h1 : ∀ i r, μ (E r ∩ A i r) ≤ ENNReal.ofReal ((r : ℝ) * α / m) * μ (F i r) := by
    intro i r
    have hae : ∀ᵐ ω ∂μ, ∀ j, ¬ D i j → p j ω = p i ω := by
      rw [ae_all_iff]; intro j
      by_cases h : D i j
      · exact ae_of_all _ fun ω h' => absurd h h'
      · filter_upwards [hD i j h] with ω hω _ using hω
    have hle : μ (E r ∩ A i r) ≤ μ (A i r ∩ F i r) := by
      apply measure_mono_ae
      filter_upwards [hae] with ω hω hmem
      refine ⟨hmem.2, ?_⟩
      refine Ev_zero hα (q := fun i => p i ω) (fun j => ?_) hmem.1
      by_cases h : D i j
      · left; simp [p0, h]
      · right
        refine ⟨by simp [p0, h], ?_⟩
        show p j ω ≤ _
        rw [hω j h]; exact hmem.2
    refine hle.trans ?_
    have := (hind i).measure_inter_preimage_eq_mul (Set.Iic ((r : ℝ) * α / m)) {q | Ev α r q}
      measurableSet_Iic (measurableSet_Ev α r)
    change μ (A i r ∩ F i r) = μ (A i r) * μ (F i r) at this
    rw [this]
    gcongr
    exact hu i _
  have h2 : ∀ r, r ≤ m → (r : ℝ≥0∞) * μ (E r) = ∑ i, μ (E r ∩ A i r) := by
    intro r hr
    have e1 : ∀ i, μ (E r ∩ A i r) = ∫⁻ ω in E r, (A i r).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ := by
      intro i
      rw [lintegral_indicator (hA i r), setLIntegral_const, one_mul,
        Measure.restrict_apply (hA i r), Set.inter_comm]
    simp_rw [e1]
    rw [← lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hA i r)),
      ← setLIntegral_const]
    refine setLIntegral_congr_fun (hE r) fun ω hω => ?_
    have := cnt_eq hα hr hω
    simp only [Set.indicator_apply, Finset.sum_boole, A, Set.mem_ofPred_eq]
    exact_mod_cast this.symm
  have h3 : ∀ r ∈ Finset.Icc 1 m, μ (E r) ≤ ∑ i, ENNReal.ofReal (α / m) * μ (F i r) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hr0 : (r : ℝ≥0∞) ≠ 0 := by
      have : r ≠ 0 := by omega
      exact_mod_cast this
    rw [← ENNReal.mul_le_mul_iff_right hr0 (ENNReal.natCast_ne_top r), h2 r hr.2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (h1 i r).trans (le_of_eq ?_)
    rw [← mul_assoc, mul_div_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have h4 : ∀ i, ∑ r ∈ Finset.Icc 1 m, μ (F i r) ≤ 1 := by
    intro i
    rw [← measure_biUnion_finset _ (fun r _ => hF i r)]
    · exact prob_le_one
    · intro r hr s hs hrs
      rw [Function.onFun, Set.disjoint_left]
      intro ω h h'
      simp only [Finset.coe_Icc, Set.mem_Icc] at hr hs
      exact hrs (Ev_disj hr.2 hs.2 h h')
  calc μ {ω | rejects α (fun i => p i ω)}
      ≤ μ (⋃ r ∈ Finset.Icc 1 m, E r) := by
        apply measure_mono
        intro ω hω
        obtain ⟨r, hr, h⟩ := exists_Ev hω
        exact Set.mem_biUnion hr h
    _ ≤ ∑ r ∈ Finset.Icc 1 m, μ (E r) := measure_biUnion_finset_le _ _
    _ ≤ ∑ r ∈ Finset.Icc 1 m, ∑ i, ENNReal.ofReal (α / m) * μ (F i r) := Finset.sum_le_sum h3
    _ = ∑ i, ENNReal.ofReal (α / m) * ∑ r ∈ Finset.Icc 1 m, μ (F i r) := by
        rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ _i : Fin m, ENNReal.ofReal (α / m) * 1 := by
        gcongr with i _
        exact h4 i
    _ = ENNReal.ofReal α := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_one, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

lemma measurable_twoSidedP : Measurable twoSidedP := by
  have h : Antitone (fun x : ℝ => 2 * (gaussianReal 0 1).real (Set.Ioi x)) := by
    intro a b hab
    have : (gaussianReal 0 1).real (Set.Ioi b) ≤ (gaussianReal 0 1).real (Set.Ioi a) :=
      measureReal_mono (Set.Ioi_subset_Ioi hab)
    show 2 * _ ≤ 2 * _
    linarith
  exact h.measurable.comp measurable_norm

lemma twoSidedP_law (t : ℝ) :
    gaussianReal 0 1 {z | twoSidedP z ≤ t} ≤ ENNReal.ofReal t := by
  have hmeas : MeasurableSet {z | twoSidedP z ≤ t} :=
    measurableSet_le measurable_twoSidedP measurable_const
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨K, hKs, hK, hcK⟩ := hmeas.exists_lt_isCompact hc
  refine hcK.trans_le ?_
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨a, haK, ha⟩ := hK.exists_isMinOn hne (continuous_abs (G := ℝ)).continuousOn
  have hsub : K ⊆ Set.Iic (-|a|) ∪ Set.Ici |a| := by
    intro z hz
    have : |a| ≤ |z| := ha hz
    rcases le_abs'.1 this with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hsymm : gaussianReal 0 1 (Set.Iic (-|a|)) = gaussianReal 0 1 (Set.Ici |a|) := by
    have h := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at h
    conv_lhs => rw [← h]
    rw [Measure.map_apply measurable_neg measurableSet_Iic]
    congr 1
    ext z; simp
  have hici : gaussianReal 0 1 (Set.Ici |a|) = gaussianReal 0 1 (Set.Ioi |a|) :=
    (measure_congr Ioi_ae_eq_Ici).symm
  calc gaussianReal 0 1 K ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ = ENNReal.ofReal (twoSidedP a) := by
        rw [hsymm, hici, twoSidedP, ENNReal.ofReal_mul (by norm_num), ofReal_measureReal,
          ENNReal.ofReal_ofNat, two_mul]
    _ ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal (hKs haK)

section Gauss
variable {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}

lemma memLp_eval (i : Fin m) :
    MemLp (fun x : EuclideanSpace ℝ (Fin m) => x i) 2 (multivariateGaussian 0 R) :=
  ((IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian 0 R)).map
    (EuclideanSpace.proj (𝕜 := ℝ) i)).memLp_two

lemma integral_eval (hR : R.PosSemidef) (i : Fin m) :
    ∫ x, x i ∂(multivariateGaussian 0 R) = 0 := by
  have h := measurePreserving_eval_multivariateGaussian (μ := 0) hR (i := i)
  have h2 := integral_map (μ := multivariateGaussian 0 R)
    (φ := fun x : EuclideanSpace ℝ (Fin m) => x i) h.measurable.aemeasurable
    (f := fun y : ℝ => y) (by fun_prop)
  rw [← h2, h.map_eq]
  simp

lemma ae_abs_eq (hR : R.PosSemidef) (hd : ∀ i, R i i = 1) (i j : Fin m)
    (h : R i j = -1 ∨ R i j = 1) :
    ∀ᵐ x ∂(multivariateGaussian 0 R), |x j| = |x i| := by
  have hi := memLp_eval (R := R) i
  have hj := memLp_eval (R := R) j
  have Ii := hi.integrable one_le_two
  have Ij := hj.integrable one_le_two
  rcases h with h | h
  · have hv := variance_add hi hj
    rw [variance_eval_multivariateGaussian hR, variance_eval_multivariateGaussian hR,
      covariance_eval_multivariateGaussian hR, hd, hd, h] at hv
    have := ae_eq_integral_of_variance_eq_zero (hi.add hj) (by rw [hv]; norm_num)
    simp only [Pi.add_apply] at this
    rw [integral_add Ii Ij, integral_eval hR, integral_eval hR] at this
    filter_upwards [this] with x hx
    rw [show x j = - x i by linarith, abs_neg]
  · have hv := variance_sub hi hj
    rw [variance_eval_multivariateGaussian hR, variance_eval_multivariateGaussian hR,
      covariance_eval_multivariateGaussian hR, hd, hd, h] at hv
    have := ae_eq_integral_of_variance_eq_zero (hi.sub hj) (by rw [hv]; norm_num)
    simp only [Pi.sub_apply] at this
    rw [integral_sub Ii Ij, integral_eval hR, integral_eval hR] at this
    filter_upwards [this] with x hx
    rw [show x j = x i by linarith]

lemma indep_eval (hR : R.PosSemidef) (i : Fin m) :
    IndepFun (fun (x : EuclideanSpace ℝ (Fin m)) (_ : Unit) => x i)
      (fun (x : EuclideanSpace ℝ (Fin m)) (j : {j // R i j = 0}) => x j.1)
      (multivariateGaussian 0 R) := by
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] (Unit → ℝ) × ({j // R i j = 0} → ℝ) :=
    (ContinuousLinearMap.pi fun _ => EuclideanSpace.proj (𝕜 := ℝ) i).prod
      (ContinuousLinearMap.pi fun j => EuclideanSpace.proj (𝕜 := ℝ) j.1)
  have hL := (IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian 0 R)).map L
  refine HasGaussianLaw.indepFun_of_covariance_eval
    (X := fun (_ : Unit) (x : EuclideanSpace ℝ (Fin m)) => x i)
    (Y := fun (j : {j // R i j = 0}) (x : EuclideanSpace ℝ (Fin m)) => x j.1) hL ?_
  intro _ j
  rw [covariance_eval_multivariateGaussian hR]
  exact j.2

end Gauss

end OMA.P_g_two_sided_simes_R1_H1

open OMA.P_g_two_sided_simes_R1_H1 OMA.S_g_two_sided_simes ProbabilityTheory MeasureTheory in
theorem OMA.solution : OMA.R_g_two_sided_simes_R1.H1 := by
  classical
  intro m hm R hR hd hc α hα _
  have hev : ∀ i : Fin m, Measurable (fun x : EuclideanSpace ℝ (Fin m) => x i) :=
    fun i => by fun_prop
  refine core (multivariateGaussian 0 R) (by omega)
    (fun i x => twoSidedP (x i)) (fun i => measurable_twoSidedP.comp (hev i))
    (fun i j => R i j = 0) ?_ ?_ ?_ hα
  · intro i j hij
    have h : R i j = -1 ∨ R i j = 1 := by
      rcases hc i j with h | h | h
      · exact Or.inl h
      · exact absurd h hij
      · exact Or.inr h
    filter_upwards [ae_abs_eq hR hd i j h] with x hx
    unfold twoSidedP
    rw [hx]
  · intro i
    have h := (indep_eval hR i).comp
      (φ := fun y : Unit → ℝ => twoSidedP (y ()))
      (ψ := fun (y : {j // R i j = 0} → ℝ) (j : Fin m) =>
        if h : R i j = 0 then twoSidedP (y ⟨j, h⟩) else 0)
      (measurable_twoSidedP.comp (measurable_pi_apply ()))
      (by
        refine measurable_pi_lambda _ fun j => ?_
        by_cases h : R i j = 0
        · simp only [h, dite_true]
          exact measurable_twoSidedP.comp (measurable_pi_apply _)
        · simp only [h, dite_false]
          exact measurable_const)
    convert h using 1
    · funext x
      rfl
    · funext x j
      by_cases h' : R i j = 0 <;> simp [h']
  · intro i t
    have h := measurePreserving_eval_multivariateGaussian (μ := 0) hR (i := i)
    have hs : MeasurableSet {z | twoSidedP z ≤ t} :=
      measurableSet_le measurable_twoSidedP measurable_const
    have h2 := h.measure_preimage hs.nullMeasurableSet
    refine (le_of_eq h2).trans ?_
    simpa [hd] using twoSidedP_law t
