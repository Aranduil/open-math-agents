import OMAStatements.S_mo_262560_c2

namespace OMA.P_mo_262560_c2

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open OMA.S_mo_262560_c2 Complex

variable {n : ℕ} {A B : Mat n}

noncomputable instance : NormedAlgebra ℚ (Mat n) := NormedAlgebra.restrictScalars ℚ ℂ (Mat n)

lemma contOn (U : Mat n) (f : ℂ → ℂ) : ContinuousOn f (spectrum ℂ U) :=
  (Matrix.finite_spectrum U).continuousOn f

lemma uAB (hA : A ∈ unitary (Mat n)) (hB : B ∈ unitary (Mat n)) : star A * B ∈ unitary (Mat n) :=
  mul_mem (Unitary.star_mem hA) hB

lemma cancel (hA : A ∈ unitary (Mat n)) (B : Mat n) : A * (star A * B) = B := by
  rw [← mul_assoc, Unitary.mul_star_self_of_mem hA, one_mul]

lemma inv_eq (hA : A ∈ unitary (Mat n)) : A⁻¹ = star A :=
  Matrix.inv_eq_right_inv (Unitary.mul_star_self_of_mem hA)

lemma dom (N : Seminorm ℂ (Mat n)) (hN : IsUnitarilyInvariant N) (U : Mat n) [IsStarNormal U]
    (g h : ℂ → ℂ) (hgh : ∀ z ∈ spectrum ℂ U, ‖g z‖ ≤ ‖h z‖) : N (cfc g U) ≤ N (cfc h U) := by
  let v (s : ℝ) := cfc (fun z => exp ((arg (g z / h z) + s * Real.arccos ‖g z / h z‖ : ℝ) * I)) U
  have hv : ∀ s, v s ∈ unitary (Mat n) := fun s =>
    (cfc_unitary_iff _ U (hf := contOn U _)).2 fun z _ => by
      rw [star_def, conj_mul', norm_exp_ofReal_mul_I]; norm_num
  have e : cfc g U = (2⁻¹ : ℂ) • (v 1 * cfc h U + v (-1) * cfc h U) := by
    simp only [v]
    rw [← cfc_mul _ _ U (contOn U _) (contOn U _), ← cfc_mul _ _ U (contOn U _) (contOn U _),
      ← cfc_add _ _ _ (contOn U _) (contOn U _), ← cfc_const_mul _ _ U (contOn U _)]
    refine cfc_congr fun z hz => ?_
    have hk : ‖g z / h z‖ ≤ 1 := by
      rw [norm_div]; exact div_le_one_of_le₀ (hgh z hz) (norm_nonneg _)
    have h3 : g z / h z * h z = g z := div_mul_cancel_of_imp fun h0 => by simpa [h0] using hgh z hz
    generalize g z / h z = k at hk h3 ⊢
    have h2 := two_cos (Real.arccos ‖k‖)
    rw [← ofReal_cos, Real.cos_arccos (by linarith [norm_nonneg k]) hk] at h2
    push_cast
    rw [← h3, one_mul, neg_one_mul, add_mul, add_mul, exp_add, exp_add]
    linear_combination (exp (arg k * I) * h z / 2) * h2 - h z * norm_mul_exp_arg_mul_I k
  have h2 : ∀ s, N (v s * cfc h U) = N (cfc h U) := fun s => by
    simpa using hN _ (hv s) 1 (one_mem _) (cfc h U)
  have h1 := map_add_le_add N (v 1 * cfc h U) (v (-1) * cfc h U)
  rw [h2, h2] at h1
  rw [e, map_smul_eq_mul]
  norm_num
  linarith

lemma interp (hA : A ∈ unitary (Mat n)) (hB : B ∈ unitary (Mat n)) (C : ℝ → Mat n)
    (g : ℝ → ℂ → ℂ) (e : ∀ t, C t = A * cfc (g t) (star A * B))
    (hc : ContinuousOn C (Set.Icc 0 1)) (g0 : ∀ z ∈ spectrum ℂ (star A * B), g 0 z = 1)
    (g1 : ∀ z ∈ spectrum ℂ (star A * B), g 1 z = z)
    (hg : ∀ t, 0 ≤ t → t ≤ 1 → ∀ z ∈ spectrum ℂ (star A * B),
      ‖g t z‖ = 1 ∧ ‖1 - g t z‖ ≤ ‖1 - z‖ ∧ ‖z - g t z‖ ≤ ‖1 - z‖) : Interpolates A B C := by
  have := isStarNormal_of_mem_unitary (uAB hA hB)
  have hAB := cancel hA B
  generalize star A * B = U at *
  refine ⟨?_, ?_, hc, fun t ht => ?_, fun N hN ε hε t h0 h1 => ?_⟩
  · rw [e, cfc_congr g0, cfc_const_one ℂ U, mul_one]
  · rw [e, cfc_congr g1, cfc_id' ℂ U, hAB]
  · rw [e]
    refine mul_mem hA ((cfc_unitary_iff _ _ (hf := contOn _ _)).2 fun z hz => ?_)
    rw [star_def, conj_mul', (hg t ht.1 ht.2 z hz).1]; norm_num
  · have key : ∀ f : ℂ → ℂ, (∀ z ∈ spectrum ℂ U, ‖f z - g t z‖ ≤ ‖1 - z‖) →
        N (A * cfc f U - C t) ≤ N (A - B) := fun f hf => by
      have i : ∀ X : Mat n, N (A * X) = N X := fun X => by simpa using hN A hA 1 (one_mem _) X
      have := dom N hN U _ _ hf
      rw [cfc_sub _ _ _ (contOn _ _) (contOn _ _), cfc_sub _ _ _ (contOn _ _) (contOn _ _),
        cfc_const_one ℂ U, cfc_id' ℂ U, ← i, ← i (1 - U), mul_sub,
        mul_sub, mul_one, hAB] at this
      rwa [e]
    have h := hg t h0.le h1.le
    have h2 := key (fun _ => 1) fun z hz => (h z hz).2.1
    have h3 := key (fun z => z) fun z hz => (h z hz).2.2
    rw [cfc_const_one ℂ U, mul_one] at h2
    rw [cfc_id' ℂ U, hAB] at h3
    exact ⟨h2.trans_lt hε, h3.trans_lt hε⟩

/-! scalar facts -/

lemma le_of_re {u z : ℂ} (hu : ‖u‖ = 1) (hz : ‖z‖ = 1) (h : z.re ≤ u.re) : ‖1 - u‖ ≤ ‖1 - z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  simp only [Complex.sq_norm, normSq_sub]
  simp [normSq_eq_norm_sq, hu, hz]; linarith

lemma geo_scalar {z : ℂ} (hz : ‖z‖ = 1) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ‖exp (t * log z)‖ = 1 ∧ ‖1 - exp (t * log z)‖ ≤ ‖1 - z‖ ∧ ‖z - exp (t * log z)‖ ≤ ‖1 - z‖ := by
  have hz' : exp (arg z * I) = z := by simpa [hz] using norm_mul_exp_arg_mul_I z
  have mono : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ‖1 - exp ((s * arg z : ℝ) * I)‖ ≤ ‖1 - z‖ :=
    fun s hs hs1 => by
      refine le_of_re (norm_exp_ofReal_mul_I _) hz ?_
      rw [← norm_mul_cos_arg z, hz, one_mul, exp_ofReal_mul_I_re, ← Real.cos_abs,
        ← Real.cos_abs (s * _)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (abs_arg_le_pi z) ?_
      rw [abs_mul, abs_of_nonneg hs]
      exact mul_le_of_le_one_left (abs_nonneg _) hs1
  have e : (t : ℂ) * log z = (t * arg z : ℝ) * I := by simp [log, hz, mul_assoc]
  have e2 : exp ((t * arg z : ℝ) * I) * exp (((1 - t) * arg z : ℝ) * I) = z := by
    rw [← exp_add]; convert hz' using 2; push_cast; ring
  rw [e]
  refine ⟨norm_exp_ofReal_mul_I _, mono t h0 h1, ?_⟩
  nth_rw 1 [← e2]
  rw [← mul_sub_one, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_sub_rev]
  exact mono (1 - t) (by linarith) (by linarith)

/-- the segment from 1 to z -/
noncomputable def w (t : ℝ) (z : ℂ) : ℂ := (1 - (t : ℂ)) + t * z

lemma w_ne {z : ℂ} (hz : ‖z‖ = 1) (hz2 : ‖1 - z‖ < 2) (t : ℝ) : w t z ≠ 0 := by
  intro h
  unfold w at h
  have h2 : ‖(t : ℂ) * z‖ = ‖((t - 1 : ℝ) : ℂ)‖ :=
    congrArg _ (by push_cast; linear_combination h)
  simp only [norm_mul, hz, mul_one, norm_real, Real.norm_eq_abs] at h2
  rcases abs_eq_abs.1 h2 with h3 | h3
  · linarith
  obtain rfl : t = 2⁻¹ := by linarith
  obtain rfl : z = -1 := by push_cast at h; linear_combination 2 * h
  norm_num at hz2

lemma re_le {z : ℂ} (hz : ‖z‖ = 1) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    z.re * ‖w t z‖ ≤ (w t z).re := by
  have hc := abs_le.1 (hz ▸ abs_re_le_norm z)
  have e : (w t z).re = (1 - t) + t * z.re := by simp [w]
  have ha : ‖(t : ℂ) * z‖ = t := by simp [hz, abs_of_nonneg h0]
  have hb : ‖(1 : ℂ) - t‖ = 1 - t := by exact_mod_cast Complex.norm_of_nonneg (sub_nonneg.2 h1)
  have hm : ‖w t z‖ ≤ 1 := (norm_add_le _ _).trans (by rw [ha, hb, sub_add_cancel])
  have hm' : t - (1 - t) ≤ ‖w t z‖ := by
    have := norm_sub_le_norm_add (t * z) (1 - (t : ℂ))
    rwa [ha, hb, add_comm (t * z)] at this
  rw [e]
  rcases le_total 0 z.re with h | h
  · nlinarith [mul_le_mul_of_nonneg_left hm h, mul_le_mul_of_nonneg_left hc.2 (sub_nonneg.2 h1)]
  · nlinarith [mul_le_mul_of_nonpos_left hm' h,
      mul_nonneg (sub_nonneg.2 h1) (neg_le_iff_add_nonneg'.1 hc.1)]

lemma polar_re {z : ℂ} (hz : ‖z‖ = 1) (hz2 : ‖1 - z‖ < 2) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ‖w t z * (‖w t z‖⁻¹ : ℝ)‖ = 1 ∧ ‖1 - w t z * (‖w t z‖⁻¹ : ℝ)‖ ≤ ‖1 - z‖ := by
  have hm := norm_pos_iff.2 (w_ne hz hz2 t)
  have n1 : ‖w t z * (‖w t z‖⁻¹ : ℝ)‖ = 1 := by
    rw [norm_mul, norm_real, norm_inv, norm_norm, mul_inv_cancel₀ hm.ne']
  refine ⟨n1, le_of_re n1 hz ?_⟩
  rw [re_mul_ofReal, ← div_eq_mul_inv, le_div_iff₀ hm]
  exact re_le hz h0 h1

lemma polar_scalar {z : ℂ} (hz : ‖z‖ = 1) (hz2 : ‖1 - z‖ < 2) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ‖w t z * (‖w t z‖⁻¹ : ℝ)‖ = 1 ∧ ‖1 - w t z * (‖w t z‖⁻¹ : ℝ)‖ ≤ ‖1 - z‖ ∧
    ‖z - w t z * (‖w t z‖⁻¹ : ℝ)‖ ≤ ‖1 - z‖ := by
  obtain ⟨n1, n2⟩ := polar_re hz hz2 h0 h1
  refine ⟨n1, n2, ?_⟩
  have hc : star z * z = 1 := by rw [star_def, conj_mul', hz]; norm_num
  have e : w (1 - t) (star z) = star z * w t z := by
    unfold w; push_cast; linear_combination -(t : ℂ) * hc
  have hz3 : ‖1 - star z‖ = ‖1 - z‖ := by rw [← norm_star]; simp
  have := (polar_re (z := star z) (by simpa) (hz3 ▸ hz2) (t := 1 - t) (by linarith)
    (by linarith)).2
  rw [e, norm_mul, norm_star, hz, one_mul, hz3, mul_assoc] at this
  refine le_of_eq_of_le ?_ this
  rw [← hc, ← mul_sub, norm_mul, norm_star, hz, one_mul]

/-! the two paths as functions of `star A * B` -/

lemma geodesic_eq (hA : A ∈ unitary (Mat n)) (hB : B ∈ unitary (Mat n)) (t : ℝ) :
    geodesic A B t = A * cfc (fun z => exp (t * log z)) (star A * B) := by
  have := isStarNormal_of_mem_unitary (uAB hA hB)
  rw [geodesic, inv_eq hA, ← cfc_const_mul (t : ℂ) log _ (contOn _ _),
    ← CFC.complex_exp_eq_normedSpace_exp (cfc_predicate _ _),
    ← cfc_comp' exp (fun z => t * log z) (star A * B) (hf := contOn _ _)]

lemma near_spec (hA : A ∈ unitary (Mat n)) (hAB : ‖A - B‖ < 2) {z : ℂ}
    (hz : z ∈ spectrum ℂ (star A * B)) : ‖1 - z‖ < 2 := by
  have h1 : 1 - z ∈ spectrum ℂ (1 - star A * B) := by
    rw [← map_one (algebraMap ℂ (Mat n)), ← spectrum.singleton_sub_eq]
    exact Set.sub_mem_sub rfl hz
  obtain _ | _ := subsingleton_or_nontrivial (Mat n)
  · simp [spectrum.of_subsingleton] at hz
  have h2 := CStarRing.norm_mem_unitary_mul (1 - star A * B) hA
  rw [mul_sub, mul_one, cancel hA] at h2
  exact (spectrum.norm_le_norm_of_mem h1).trans_lt (h2 ▸ hAB)

lemma polar_eq (hA : A ∈ unitary (Mat n)) (hB : B ∈ unitary (Mat n)) (hAB : ‖A - B‖ < 2)
    (t : ℝ) :
    polarPath A B t = A * cfc (fun z => w t z * (‖w t z‖⁻¹ : ℝ)) (star A * B) ∧
    IsUnit (CFC.sqrt (star ((1 - (t : ℂ)) • A + (t : ℂ) • B) * ((1 - (t : ℂ)) • A + (t : ℂ) • B)))
    := by
  have hU := uAB hA hB
  have := isStarNormal_of_mem_unitary hU
  have hM : (1 - (t : ℂ)) • A + (t : ℂ) • B = A * cfc (w t) (star A * B) := by
    unfold w
    rw [cfc_const_add _ _ _ (contOn _ _), cfc_const_mul_id _ _, Algebra.algebraMap_eq_smul_one]
    simp [mul_add, cancel hA]
  have hS : CFC.sqrt (star (A * cfc (w t) (star A * B)) * (A * cfc (w t) (star A * B)))
      = cfc (fun z => (‖w t z‖ : ℂ)) (star A * B) := by
    apply CFC.sqrt_unique
    · rw [star_mul, mul_assoc, ← mul_assoc (star A), Unitary.star_mul_self_of_mem hA, one_mul,
        ← cfc_star, ← cfc_mul _ _ _ (contOn _ _) (contOn _ _),
        ← cfc_mul _ _ _ (contOn _ _) (contOn _ _)]
      exact cfc_congr fun z _ => by simp only [star_def, conj_mul', sq]
    · exact cfc_nonneg fun z _ => by simp
  have hinv : cfc (fun z => (‖w t z‖ : ℂ)) (star A * B) *
      cfc (fun z => ((‖w t z‖⁻¹ : ℝ) : ℂ)) (star A * B) = 1 := by
    rw [← cfc_mul _ _ _ (contOn _ _) (contOn _ _), ← cfc_const_one ℂ (star A * B)]
    refine cfc_congr fun z hz => ?_
    have := norm_ne_zero_iff.2
      (w_ne (spectrum.norm_eq_one_of_unitary hU hz) (near_spec hA hAB hz) t)
    simp [this]
  rw [polarPath, polarUnitary, hM, hS, Matrix.inv_eq_right_inv hinv, mul_assoc,
    ← cfc_mul _ _ _ (contOn _ _) (contOn _ _)]
  exact ⟨rfl, IsUnit.of_mul_eq_one _ hinv⟩

lemma interp_geodesic (hA : A ∈ unitary (Mat n)) (hB : B ∈ unitary (Mat n)) :
    Interpolates A B (geodesic A B) := by
  have hn := spectrum.norm_eq_one_of_unitary (𝕜 := ℂ) (uAB hA hB)
  refine interp hA hB _ (fun t z => exp (t * log z)) (geodesic_eq hA hB) ?_ (by simp)
    (fun z hz => ?_) fun t h0 h1 z hz => geo_scalar (hn hz) h0 h1
  · unfold geodesic
    exact (continuous_const.mul (NormedSpace.exp_continuous.comp
      (continuous_ofReal.smul continuous_const))).continuousOn
  · have : z ≠ 0 := by rintro rfl; simpa using hn hz
    simp [exp_log this]

lemma cont_polar : ContinuousOn (fun p : Mat n × Mat n × ℝ => polarPath p.1 p.2.1 p.2.2)
    (nearTriples n) := by
  let M (p : Mat n × Mat n × ℝ) : Mat n := (1 - (p.2.2 : ℂ)) • p.1 + (p.2.2 : ℂ) • p.2.1
  have hM : Continuous M := by unfold M; fun_prop
  have hs : Continuous fun p => CFC.sqrt (star (M p) * M p) :=
    CFC.continuousOn_sqrt.comp_continuous (hM.star.mul hM) fun p => star_mul_self_nonneg (M p)
  unfold polarPath polarUnitary
  refine hM.continuousOn.mul fun p hp => ?_
  obtain ⟨u, hu⟩ := (polar_eq hp.1 hp.2.1 hp.2.2.1 p.2.2).2
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  exact ContinuousAt.comp_continuousWithinAt (g := Ring.inverse)
    (hu ▸ NormedRing.inverse_continuousAt u) hs.continuousWithinAt

lemma cont_geodesic : ContinuousOn (fun p : Mat n × Mat n × ℝ => geodesic p.1 p.2.1 p.2.2)
    (nearTriples n) := by
  have hl : ContinuousOn (fun p : Mat n × Mat n × ℝ => cfc log (star p.1 * p.2.1))
      (nearTriples n) := by
    refine ContinuousOn.cfc_of_mem_nhdsSet (s := slitPlane) log ?_ (by fun_prop)
      (fun p hp => isStarNormal_of_mem_unitary (uAB hp.1 hp.2.1))
      fun z hz => (_root_.continuousAt_clog hz).continuousWithinAt
    refine isOpen_slitPlane.mem_nhdsSet.2 (Set.iUnion₂_subset fun p hp z hz => ?_)
    have hn := spectrum.norm_eq_one_of_unitary (uAB hp.1 hp.2.1) hz
    have h2 := near_spec hp.1 hp.2.2.1 hz
    refine mem_slitPlane_iff_arg.2 ⟨fun harg => ?_, by rintro rfl; simp at hn⟩
    have := norm_mul_exp_arg_mul_I z
    rw [hn, harg, exp_pi_mul_I, ofReal_one, one_mul] at this
    norm_num [← this] at h2
  refine (continuousOn_fst.mul (NormedSpace.exp_continuous.comp_continuousOn
    ((by fun_prop : Continuous fun p : Mat n × Mat n × ℝ => (p.2.2 : ℂ)).continuousOn.smul
      hl))).congr fun p hp => ?_
  rw [geodesic, inv_eq hp.1]; rfl

lemma interp_polar (hA : A ∈ unitary (Mat n)) (hB : B ∈ unitary (Mat n)) (hAB : ‖A - B‖ < 2) :
    Interpolates A B (polarPath A B) := by
  have hn := spectrum.norm_eq_one_of_unitary (𝕜 := ℂ) (uAB hA hB)
  exact interp hA hB _ (fun t z => w t z * (‖w t z‖⁻¹ : ℝ)) (fun t => (polar_eq hA hB hAB t).1)
    (cont_polar.comp (f := fun t : ℝ => (A, B, t)) (by fun_prop) fun t ht => ⟨hA, hB, hAB, ht⟩)
    (by simp [w]) (fun z hz => by simp [w, hn hz])
    fun t h0 h1 z hz => polar_scalar (hn hz) (near_spec hA hAB hz) h0 h1

end OMA.P_mo_262560_c2

theorem OMA.solution : type_of% @OMA.S_mo_262560_c2.main := by
  intro n
  exact ⟨fun A hA B hB => OMA.P_mo_262560_c2.interp_geodesic hA hB,
    fun A hA B hB hAB => OMA.P_mo_262560_c2.interp_polar hA hB hAB,
    OMA.P_mo_262560_c2.cont_geodesic, OMA.P_mo_262560_c2.cont_polar⟩
