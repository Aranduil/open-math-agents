import OMAStatements.S_mo_431214_c2

open MeasureTheory Finset OMA.S_mo_431214_c2

private lemma cAux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E}
    (hS : Convex ℝ S) (hU : UniqueDiffOn ℝ S) {f : E → ℝ} (hf : ContDiffOn ℝ 2 f S) {M : ℝ}
    (hM : ∀ x ∈ S, ‖iteratedFDerivWithin ℝ 2 f S x‖ ≤ M) : ConvexOn ℝ S (fun x => f x + M / 2 * ‖x‖ ^ 2) := by
  refine ⟨hS, fun a ha b hb p q hp hq hpq => ?_⟩
  set u := b - a; set l : ℝ → E := fun s => a + s • u
  have hmap : Set.MapsTo l (Set.Icc 0 1) S := fun s hs => by
    convert hS ha hb (sub_nonneg.2 hs.2) hs.1 (by ring) using 1
    simp only [l, u, smul_sub, sub_smul, one_smul]; abel
  have hld : ∀ s, HasDerivAt l u s := fun s => by have := ((hasDerivAt_id s).smul_const u).const_add a; rwa [one_smul] at this
  have hf1 : ContDiffOn ℝ 1 (fderivWithin ℝ f S) S := hf.fderivWithin hU (by norm_num)
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun s => f (l s) + M / 2 * ‖l s‖ ^ 2) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (f' := fun s => fderivWithin ℝ f S (l s) u + M / 2 * (2 * inner ℝ (l s) u))
      (f'' := fun s => fderivWithin ℝ (fderivWithin ℝ f S) S (l s) u u + M / 2 * (2 * inner ℝ u u))
      ((hf.continuousOn.comp (by fun_prop) hmap).add (by fun_prop))
      (fun s hs => (((hf.differentiableOn (by norm_num) (l s) (hmap (interior_subset hs))).hasFDerivWithinAt).comp_hasDerivWithinAt s
        (hld s).hasDerivWithinAt (hmap.mono_left interior_subset)).add ((hld s).norm_sq.const_mul (M / 2)).hasDerivWithinAt)
      (fun s hs => by
        refine HasDerivWithinAt.add ?_ (by simpa using (((hld s).inner ℝ (hasDerivAt_const s u)).const_mul 2 |>.const_mul (M / 2)).hasDerivWithinAt)
        simpa using (((hf1.differentiableOn (by norm_num) (l s) (hmap (interior_subset hs))).hasFDerivWithinAt).comp_hasDerivWithinAt s
          (hld s).hasDerivWithinAt (hmap.mono_left interior_subset)).clm_apply (hasDerivWithinAt_const s _ u))
      fun s hs => by
        have hx := hmap (interior_subset hs)
        have h2 := (iteratedFDerivWithin ℝ 2 f S (l s)).le_opNorm ![u, u]
        rw [iteratedFDerivWithin_two_apply f hU hx ![u, u]] at h2
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs] at h2
        have := (abs_le.1 h2).1
        have := mul_le_mul_of_nonneg_right (hM _ hx) (show 0 ≤ ‖u‖ * ‖u‖ by positivity)
        rw [real_inner_self_eq_norm_sq]; nlinarith
  have := hconv.2 (x := 0) (by simp) (y := 1) (by simp) hp hq hpq
  have e2 : l (p • 0 + q • 1) = p • a + q • b := by
    have : p = 1 - q := by linarith
    subst this; simp only [l, u, smul_sub, sub_smul, one_smul, smul_eq_mul, mul_zero, mul_one, zero_add]; abel
  have e0 : l 0 = a := by simp [l]
  have e1 : l 1 = b := by simp [l, u]
  simp only [e0, e1, e2] at this; exact this

private lemma vId {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (w : Fin m → ℝ) (hw : ∑ i, w i = 1) (v : Fin m → E) :
    ∑ i, w i * ‖v i‖ ^ 2 - ‖∑ i, w i • v i‖ ^ 2 = ∑ i, ∑ j ∈ Ioi i, w i * w j * ‖v i - v j‖ ^ 2 := by
  have sym : ∀ (F : Fin m → Fin m → ℝ), (∀ i j, F i j = F j i) → (∀ i, F i i = 0) →
      ∑ i, ∑ j, F i j = 2 * ∑ i, ∑ j ∈ Ioi i, F i j := fun F hs h0 => by
    have h1 : ∀ i, ∑ j ∈ Ioi i, F i j = ∑ j, if i < j then F i j else 0 := fun i => by
      rw [← sum_filter]; congr 1; ext j; simp
    simp_rw [h1]
    have h2 : ∑ i, ∑ j, (if i < j then F i j else 0) = ∑ i, ∑ j, (if j < i then F i j else 0) := by
      rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs]
    rw [two_mul]; nth_rewrite 2 [h2]; rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rcases lt_trichotomy i j with h | rfl | h <;> simp [*, lt_asymm]
  have h := sym (fun i j => w i * w j * ‖v i - v j‖ ^ 2) (fun i j => by rw [norm_sub_rev]; ring) fun i => by simp
  have h1 : ‖∑ i, w i • v i‖ ^ 2 = ∑ i, ∑ j, w i * w j * inner ℝ (v i) (v j) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact sum_congr rfl fun i _ => by rw [inner_sum]; exact sum_congr rfl fun j _ => by rw [real_inner_smul_left, real_inner_smul_right]; ring
  have e1 : ∑ i, ∑ j, w i * w j * ‖v i‖ ^ 2 = ∑ i, w i * ‖v i‖ ^ 2 :=
    sum_congr rfl fun i _ => by rw [show ∑ j, w i * w j * ‖v i‖ ^ 2 = (∑ j, w j) * (w i * ‖v i‖ ^ 2) by
      rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring, hw, one_mul]
  have e2 : ∑ i, ∑ j, w i * w j * ‖v j‖ ^ 2 = ∑ i, w i * ‖v i‖ ^ 2 := by
    rw [sum_comm, ← e1]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h2 : ∑ i, ∑ j, w i * w j * ‖v i - v j‖ ^ 2 = 2 * ∑ i, w i * ‖v i‖ ^ 2 - 2 * ∑ i, ∑ j, w i * w j * inner ℝ (v i) (v j) := by
    rw [two_mul]; nth_rewrite 1 [← e1]; nth_rewrite 1 [← e2]
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [norm_sub_sq_real]; ring
  linarith

private lemma qBd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E}
    (hU : UniqueDiffOn ℝ S) {M : ℝ} (hM : 0 ≤ M) (x : E) (hx : x ∈ S) :
    ‖iteratedFDerivWithin ℝ 2 (fun x : E => M / 2 * ‖x‖ ^ 2) S x‖ ≤ M := by
  refine ContinuousMultilinearMap.opNorm_le_bound hM fun m => ?_
  rw [iteratedFDerivWithin_two_apply _ hU hx]
  have h2 : ∀ y ∈ S, fderivWithin ℝ (fun x : E => M / 2 * ‖x‖ ^ 2) S y = M • innerSL ℝ y := fun y hy =>
    (((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (M / 2)).congr_fderiv (by ext z; simp; ring)).hasFDerivWithinAt.fderivWithin (hU y hy)
  let J : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have h3 : HasFDerivAt (fun y : E => M • J y) (M • J) x := J.hasFDerivAt.const_smul M
  rw [fderivWithin_congr h2 (h2 x hx), h3.hasFDerivWithinAt.fderivWithin (hU x hx)]
  simp only [Fin.prod_univ_two, smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hM

private def T (n : ℕ) (s : ℝ) : Set (Fin n → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ s}

private lemma volT (n : ℕ) : ∀ s : ℝ, 0 ≤ s → volume (T n s) = ENNReal.ofReal (s ^ n / n.factorial) := by
  induction n with
  | zero => intro s hs; rw [show T 0 s = Set.univ by ext; simp [T, hs], volume_pi, Measure.pi_of_empty]; simp
  | succ n ih =>
    intro s hs
    set R : Set (ℝ × (Fin n → ℝ)) := {q | 0 ≤ q.1 ∧ (∀ i, 0 ≤ q.2 i) ∧ ∑ i, q.2 i ≤ s - q.1} with hR
    have hRm : MeasurableSet R := by
      rw [show R = {q : ℝ × (Fin n → ℝ) | 0 ≤ q.1} ∩ ((⋂ i, {q | 0 ≤ q.2 i}) ∩ {q | ∑ i, q.2 i ≤ s - q.1}) by ext; simp [hR]]
      exact ((isClosed_le (by fun_prop) (by fun_prop)).inter
        ((isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))).measurableSet
    have h1 : T (n + 1) s = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) ⁻¹' R := by
      ext x; simp only [T, hR, Set.mem_ofPred_eq, Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.insertNthEquiv_symm_apply, Fin.removeNth, Fin.succAbove_zero]
      exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, by linarith⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, by linarith⟩⟩
    rw [h1, (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).measure_preimage_equiv,
      Measure.volume_eq_prod, Measure.prod_apply hRm]
    have h2 : ∀ y : ℝ, volume (Prod.mk y ⁻¹' R) = (Set.Icc 0 s).indicator (fun y => ENNReal.ofReal ((s - y) ^ n / n.factorial)) y := fun y => by
      by_cases hy : y ∈ Set.Icc 0 s
      · rw [Set.indicator_of_mem hy, ← ih (s - y) (by linarith [hy.2])]; congr 1; ext; simp [hR, T, hy.1]
      · rw [Set.indicator_of_notMem hy, show Prod.mk y ⁻¹' R = ∅ by
          ext; simp only [hR, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨a, b, c⟩; exact hy ⟨a, by linarith [sum_nonneg fun i (_ : i ∈ univ) => b i]⟩]; simp
    simp_rw [h2]; rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs, intervalIntegral.integral_div,
        intervalIntegral.integral_comp_sub_left (fun x => x ^ n), integral_pow, Nat.factorial_succ]
      congr 1; push_cast; field_simp; simp
    · exact Continuous.integrableOn_Icc (by fun_prop)
    · refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun y hy => ?_)
      have : 0 ≤ s - y := by linarith [hy.2]
      show (0 : ℝ) ≤ _; positivity

variable {n : ℕ}
private abbrev EE (n : ℕ) := EuclideanSpace ℝ (Fin n)
private instance (n : ℕ) : ContinuousSMul ℝ (EE n) := IsBoundedSMul.continuousSMul
private def A (v : Fin (n + 1) → EE n) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k => v k.succ i - v 0 i
private noncomputable def L (v : Fin (n + 1) → EE n) : EE n →ₗ[ℝ] EE n :=
  Matrix.toLin (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (A v)

private lemma Lapp (v : Fin (n + 1) → EE n) (y : EE n) : L v y = ∑ k, y k • (v k.succ - v 0) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr y]
  rw [map_sum]; refine sum_congr rfl fun k _ => ?_
  rw [map_smul, L, Matrix.toLin_self]; congr 1; ext i; simp [A, Finset.sum_apply, Pi.single_apply]

private lemma vHull (v : Fin (n + 1) → EE n) : volume.real (convexHull ℝ (Set.range v)) = |(A v).det| / n.factorial := by
  have heq : convexHull ℝ (Set.range v) = (fun x => v 0 + x) '' (L v '' ((WithLp.ofLp) ⁻¹' T n 1)) := by
    refine Set.Subset.antisymm (convexHull_min ?_ (Convex.translate (Convex.linear_image ?_ _) _)) ?_
    · rintro _ ⟨i, rfl⟩; refine Fin.cases ⟨0, ⟨0, by simp [T], by simp⟩, by simp⟩ (fun k =>
        ⟨v k.succ - v 0, ⟨EuclideanSpace.single k 1, ⟨fun i => by simp only [PiLp.single_apply]; split_ifs <;> norm_num, by simp⟩,
          by rw [Lapp]; simp⟩, by simp⟩) i
    · intro x hx y hy a b ha hb hab
      refine ⟨fun i => by have := hx.1 i; have := hy.1 i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; positivity, ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]; nlinarith [hx.2, hy.2]
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      convert (convex_convexHull ℝ (Set.range v)).sum_mem (t := univ) (w := Fin.cons (1 - ∑ k, y k) fun k => y k) (z := v)
        (fun i _ => Fin.cases (by simp only [Fin.cons_zero]; linarith [hy.2]) (fun k => by simpa using hy.1 k) i)
        (by rw [Fin.sum_univ_succ]; simp) (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩) using 1
      rw [Fin.sum_univ_succ, Lapp]; simp only [Fin.cons_zero, Fin.cons_succ, smul_sub, sum_sub_distrib, ← sum_smul, sub_smul, one_smul]; abel
  have hmT : MeasurableSet (T n 1) := by unfold T; measurability
  rw [heq, Measure.real, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    (show volume ((WithLp.ofLp : EE n → _) ⁻¹' T n 1) = volume (T n 1) from
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage hmT.nullMeasurableSet),
    volT n 1 zero_le_one, L, LinearMap.det_toLin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal (by positivity)]
  simp [div_eq_mul_inv]

private lemma dEq (v : Fin (n + 1) → EE n) :
    |(Matrix.of fun i j => Fin.snoc (α := fun _ => ℝ) (fun k => v j k) 1 i : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det| = |(A v).det| := by
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j => Fin.snoc (α := fun _ => ℝ) (fun k => v j k) 1 i
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j => B i j - if j = 0 then 0 else B i 0
  have h : C.det = B.det := by
    rw [← Matrix.det_transpose C, ← Matrix.det_transpose B]
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const (fun j => if j = 0 then 0 else -1) 0 (by simp) fun i j => ?_
    simp only [C, Matrix.transpose_apply, Matrix.of_apply]; split_ifs <;> ring
  rw [← h, Matrix.det_succ_row C (Fin.last n), Fin.sum_univ_succ, sum_eq_zero fun _ _ => by simp [C, B, Fin.succ_ne_zero]]
  rw [show C.submatrix (Fin.last n).succAbove (Fin.succAbove 0) = A v by ext i k; simp [C, B, A, Fin.snoc_castSucc, Fin.succ_ne_zero]]
  simp [C, B, abs_mul, abs_pow]

private def SS (b : AffineBasis (Fin (n + 1)) ℝ (EE n)) : Set (EE n) := {x | ∀ i, 0 ≤ b.coord i x}
private lemma hSS (b : AffineBasis (Fin (n + 1)) ℝ (EE n)) : convexHull ℝ (Set.range b) = SS b := by rw [b.convexHull_eq_nonneg_coord]; rfl
private lemma SSc (b : AffineBasis (Fin (n + 1)) ℝ (EE n)) : IsCompact (SS b) := by rw [← hSS]; exact (Set.finite_range b).isCompact_convexHull (𝕜 := ℝ)
private lemma cCb (b : AffineBasis (Fin (n + 1)) ℝ (EE n)) (i j) (s : ℝ) (x : EE n) :
    b.coord j (s • b i + (1 - s) • x) = s * (if j = i then 1 else 0) + (1 - s) * b.coord j x := by
  rw [Convex.combo_affine_apply (by ring), b.coord_apply]; rfl

private lemma mom (b : AffineBasis (Fin (n + 1)) ℝ (EE n)) (i) (k : ℕ) (h : EE n → ℝ) (hc : Continuous h)
    (hh : ∀ s x, h (s • b i + (1 - s) • x) = (1 - s) ^ k * h x) :
    ∫ x in SS b, b.coord i x * h x = (∫ x in SS b, h x) / (n + k + 1) := by
  have hm1 := (SSc b).measurableSet
  have hint : IntegrableOn h (SS b) := hc.continuousOn.integrableOn_compact (SSc b)
  have : IsFiniteMeasure (volume.restrict (SS b)) := ⟨by rw [Measure.restrict_apply_univ]; exact (SSc b).measure_lt_top⟩
  have cC := continuous_barycentric_coord b
  let G : EE n → ℝ → ℝ := fun x s => if s ≤ b.coord i x then h x else 0
  have s1 : ∫ x in SS b, b.coord i x * h x = ∫ x in SS b, ∫ s in Set.Ioc (0 : ℝ) 1, G x s := by
    refine setIntegral_congr_fun hm1 fun x hx => ?_
    have hx1 : b.coord i x ≤ 1 := by
      rw [← b.sum_coord_apply_eq_one x]; exact single_le_sum (f := fun i => b.coord i x) (fun j _ => hx j) (mem_univ i)
    simp_rw [show ∀ s, G x s = (Set.Iic (b.coord i x)).indicator (fun _ => h x) s from fun _ => by simp [G, Set.indicator]]
    rw [setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic, min_eq_right hx1]; simp [hx i]
  have s2 : ∫ x in SS b, ∫ s in Set.Ioc (0 : ℝ) 1, G x s = ∫ s in Set.Ioc (0 : ℝ) 1, ∫ x in SS b, G x s := by
    apply integral_integral_swap
    refine ((Integrable.comp_fst (ν := volume.restrict (Set.Ioc (0 : ℝ) 1)) hint).indicator
      (isClosed_le continuous_snd ((cC i).comp continuous_fst)).measurableSet).congr (ae_of_all _ fun _ => by simp [G, Set.indicator, Function.uncurry])
  have s3 : ∫ s in Set.Ioc (0 : ℝ) 1, ∫ x in SS b, G x s = ∫ s in Set.Ioc (0 : ℝ) 1, (1 - s) ^ (n + k) * ∫ x in SS b, h x := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hr : 0 < 1 - s := by linarith [hs.2]
    have hm2 : MeasurableSet (SS b ∩ {x | s ≤ b.coord i x}) := hm1.inter (isClosed_le continuous_const (cC i)).measurableSet
    simp_rw [show ∀ x, G x s = ({x | s ≤ b.coord i x}).indicator h x from fun _ => by simp [G, Set.indicator]]
    rw [setIntegral_indicator (isClosed_le continuous_const (cC i)).measurableSet, ← integral_indicator hm2]
    set F := (SS b ∩ {x | s ≤ b.coord i x}).indicator h with hF
    have e1 : ∀ x, (SS b).indicator (fun x => h (s • b i + (1 - s) • x)) x = F (s • b i + (1 - s) • x) := fun x => by
      have iff : x ∈ SS b ↔ (s • b i + (1 - s) • x) ∈ SS b ∩ {x | s ≤ b.coord i x} := by
        simp only [SS, Set.mem_inter_iff, Set.mem_ofPred_eq, cCb]
        refine ⟨fun hx => ⟨fun j => by have := hx j; have := hs.1; split_ifs <;> positivity, by simp; linarith [mul_nonneg hr.le (hx i), hs.1]⟩,
          fun ⟨hx, hi⟩ j => ?_⟩
        by_cases hj : j = i
        · subst hj; simp only [if_true, mul_one] at hi; exact nonneg_of_mul_nonneg_right (by linarith) hr
        · have := hx j; simp only [hj, if_false, mul_zero, zero_add] at this; exact nonneg_of_mul_nonneg_right this hr
      by_cases hx : x ∈ SS b
      · rw [Set.indicator_of_mem hx, hF, Set.indicator_of_mem (iff.1 hx)]
      · rw [Set.indicator_of_notMem hx, hF, Set.indicator_of_notMem fun h => hx (iff.2 h)]
    have cut : ∫ x, F x = (1 - s) ^ n * ∫ x in SS b, h (s • b i + (1 - s) • x) := by
      rw [← integral_indicator hm1]; simp_rw [e1]
      rw [Measure.integral_comp_smul volume (fun y => F (s • b i + y)) (1 - s), integral_add_left_eq_self F,
        finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [cut]; simp_rw [hh]; rw [integral_const_mul]; ring
  rw [s1, s2, s3, integral_mul_const, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun x => x ^ (n + k)), integral_pow]; simp; ring

private lemma grt (v : Fin (n + 1) → EE n) (hv : AffineIndependent ℝ v) (M : ℝ) (hM : 0 ≤ M) :
    IsGreatest (errors v M) (M * volume.real (simplex v) * (∑ i, ∑ j ∈ Ioi i, ‖v i - v j‖ ^ 2) / (2 * (n + 1) * (n + 2))) := by
  have htop : affineSpan ℝ (Set.range v) = ⊤ := by rw [hv.affineSpan_eq_top_iff_card_eq_finrank_add_one]; simp
  let b : AffineBasis (Fin (n + 1)) ℝ (EE n) := ⟨v, hv, htop⟩
  have hS : simplex v = SS b := hSS b
  have hconv : Convex ℝ (SS b) := hS ▸ convex_convexHull ℝ _
  have hU : UniqueDiffOn ℝ (SS b) := uniqueDiffOn_convex hconv (hS ▸ interior_convexHull_nonempty_iff_affineSpan_eq_top.2 htop)
  have hm := (SSc b).measurableSet
  have hint : ∀ g : EE n → ℝ, ContinuousOn g (SS b) → IntegrableOn g (SS b) := fun _ hg => hg.integrableOn_compact (SSc b)
  have hcc := continuous_barycentric_coord b
  have hvS : ∀ i, v i ∈ SS b := fun i => hS ▸ subset_convexHull ℝ _ ⟨i, rfl⟩
  have hrep : ∀ x, ∑ i, b.coord i x • v i = x := fun x => b.linear_combination_coord_eq_self x
  have m1 : ∀ i, ∫ x in SS b, b.coord i x = volume.real (SS b) / (n + 1) := fun i => by simpa using mom b i 0 (fun _ => 1) continuous_const (by simp)
  have m2 : ∀ i j, i ≠ j → ∫ x in SS b, b.coord i x * b.coord j x = volume.real (SS b) / ((n + 1) * (n + 2)) := fun i j hij => by
    rw [mom b i 1 (b.coord j) (hcc j) fun s x => by rw [cCb]; simp [hij.symm], m1, div_div]; push_cast; ring
  have herr : ∀ f : EE n → ℝ, ContinuousOn f (SS b) → (∫ x in simplex v, f x) - trapezoid v f = ∫ x in SS b, (f x - ∑ i, b.coord i x * f (v i)) := fun f hf => by
    have htrap : trapezoid v f = ∫ x in SS b, ∑ i, b.coord i x * f (v i) := by
      rw [integral_finsetSum _ fun _ _ => hint _ (by fun_prop)]; simp_rw [integral_mul_const, m1]
      rw [← mul_sum, ← hS, trapezoid, vertexMatrix, dEq, simplex, vHull, Nat.factorial_succ]; push_cast; field_simp
    rw [htrap, hS, integral_sub (hint _ hf) (hint _ (by fun_prop))]
  let Q : EE n → ℝ := fun x => ∑ i, b.coord i x * ‖v i‖ ^ 2 - ‖x‖ ^ 2
  have hQe : ∀ x, Q x = ∑ i, ∑ j ∈ Ioi i, b.coord i x * b.coord j x * ‖v i - v j‖ ^ 2 := fun x => by
    rw [← vId (fun i => b.coord i x) (b.sum_coord_apply_eq_one x) v, hrep]
  have hQi : ∫ x in SS b, M / 2 * Q x = M * volume.real (simplex v) * (∑ i, ∑ j ∈ Ioi i, ‖v i - v j‖ ^ 2) / (2 * (n + 1) * (n + 2)) := by
    simp_rw [hQe]; rw [integral_const_mul, integral_finsetSum _ fun _ _ => hint _ (by fun_prop)]
    simp_rw [show ∀ i, ∫ x in SS b, ∑ j ∈ Ioi i, b.coord i x * b.coord j x * ‖v i - v j‖ ^ 2 =
        volume.real (SS b) / ((n + 1) * (n + 2)) * ∑ j ∈ Ioi i, ‖v i - v j‖ ^ 2 from fun i => by
      rw [integral_finsetSum _ fun _ _ => hint _ (by fun_prop), mul_sum]
      exact sum_congr rfl fun j hj => by rw [integral_mul_const, m2 i j (mem_Ioi.1 hj).ne]]
    rw [← mul_sum, hS]; field_simp
  rw [← hQi]
  refine ⟨⟨fun x => M / 2 * ‖x‖ ^ 2, (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffOn, hS ▸ fun x hx => qBd hU hM x hx, ?_⟩, ?_⟩
  · rw [herr _ (by fun_prop)]
    simp_rw [show ∀ x, M / 2 * ‖x‖ ^ 2 - ∑ i, b.coord i x * (M / 2 * ‖v i‖ ^ 2) = -(M / 2 * Q x) from fun x => by
      simp only [Q, mul_sub, mul_sum]; simp_rw [show ∀ i, b.coord i x * (M / 2 * ‖v i‖ ^ 2) = M / 2 * (b.coord i x * ‖v i‖ ^ 2) from fun _ => by ring]; ring]
    rw [integral_neg, abs_neg, abs_of_nonneg (setIntegral_nonneg hm fun x hx => mul_nonneg (by linarith)
      (hQe x ▸ sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (hx _) (hx _)) (by positivity)))]
  · rintro _ ⟨f, hf, hb, rfl⟩; rw [hS] at hf hb; rw [herr f hf.continuousOn]
    have key : ∀ g : EE n → ℝ, ContDiffOn ℝ 2 g (SS b) → (∀ x ∈ SS b, ‖iteratedFDerivWithin ℝ 2 g (SS b) x‖ ≤ M) →
        ∀ x ∈ SS b, g x - ∑ i, b.coord i x * g (v i) ≤ M / 2 * Q x := fun g hg hgb x hx => by
      have := (cAux hconv hU hg hgb).map_sum_le (t := univ) (w := fun i => b.coord i x) (p := v) (fun i _ => hx i) (b.sum_coord_apply_eq_one x) (fun i _ => hvS i)
      rw [hrep] at this; simp only [smul_eq_mul, mul_add, sum_add_distrib] at this
      rw [show ∑ i, b.coord i x * (M / 2 * ‖v i‖ ^ 2) = M / 2 * ∑ i, b.coord i x * ‖v i‖ ^ 2 by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring] at this
      simp only [Q]; linarith
    have hfi : IntegrableOn (fun x => f x - ∑ i, b.coord i x * f (v i)) (SS b) := hint _ (hf.continuousOn.sub (by fun_prop))
    have hQint : IntegrableOn (fun x => M / 2 * Q x) (SS b) := hint _ (by fun_prop)
    rw [abs_le]; refine ⟨?_, setIntegral_mono_on hfi hQint hm (key f hf hb)⟩
    rw [← integral_neg]
    refine setIntegral_mono_on hQint.neg hfi hm fun x hx => ?_
    have := key (-f) hf.neg (fun y hy => by rw [iteratedFDerivWithin_neg_apply hU hy, norm_neg]; exact hb y hy) x hx
    simp only [Pi.neg_apply, mul_neg, sum_neg_distrib] at this; linarith

theorem OMA.solution : type_of% @OMA.S_mo_431214_c2.main := by
  intro n hn v hv
  refine ⟨fun M hM => grt v hv M hM, ?_⟩
  set D := ∑ i, ∑ j ∈ Ioi i, ‖v i - v j‖ ^ 2; set V := volume.real (simplex v)
  have hVp : 0 < V := ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume
    (interior_convexHull_nonempty_iff_affineSpan_eq_top.2 (by rw [hv.affineSpan_eq_top_iff_card_eq_finrank_add_one]; simp))).ne'
    ((Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)).measure_lt_top.ne
  have hDp : 0 < D := by
    have hlt : (⟨0, by omega⟩ : Fin (n + 1)) < ⟨1, by omega⟩ := Fin.mk_lt_mk.2 zero_lt_one
    exact sum_pos' (fun _ _ => sum_nonneg fun _ _ => by positivity) ⟨⟨0, by omega⟩, mem_univ _,
      sum_pos' (fun _ _ => by positivity) ⟨⟨1, by omega⟩, mem_Ioi.2 hlt,
        by have := norm_pos_iff.2 (sub_ne_zero.2 (hv.injective.ne hlt.ne)); positivity⟩⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨D / (V ^ (2 / (n : ℝ)) * (2 * (n + 1) * (n + 2))), by positivity, fun p t ht M hM => ?_⟩
  have hw : AffineIndependent ℝ (fun i => p + t • v i) := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0] at hv ⊢
    convert hv.units_smul (fun _ => Units.mk0 t ht.ne') using 1; ext1 i; simp [Units.smul_def, smul_sub]
  have hg := grt _ hw M hM
  have e1 : ∑ i, ∑ j ∈ Ioi i, ‖(p + t • v i) - (p + t • v j)‖ ^ 2 = t ^ 2 * D := by
    simp only [D, mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have e2 : volume.real (simplex fun i => p + t • v i) = t ^ n * V := by
    dsimp only [V]
    rw [simplex, simplex, vHull, vHull, show A (fun i => p + t • v i) = t • A v from by ext; simp [A]; ring,
      Matrix.det_smul, abs_mul, abs_pow, abs_of_pos ht, Fintype.card_fin]; ring
  rw [e1, e2] at hg; rw [e2]; convert hg using 1
  have e3 : (t ^ n * V) ^ (1 + 2 / (n : ℝ)) = t ^ n * V * (t ^ 2 * V ^ (2 / (n : ℝ))) := by
    rw [Real.rpow_add (by positivity), Real.rpow_one, Real.mul_rpow (by positivity) hVp.le,
      ← Real.rpow_natCast t n, ← Real.rpow_mul ht.le, mul_div_cancel₀ _ hn'.ne']; norm_num
  rw [e3]; have := (Real.rpow_pos_of_pos hVp (2 / (n : ℝ))).ne'; field_simp
