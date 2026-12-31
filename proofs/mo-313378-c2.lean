import OMAStatements.S_mo_313378_c2

namespace MO313378C2Proof

open MeasureTheory Filter Topology OMA.S_mo_313378_c2

/-! ### Section 1: Basic Measure, Density, and Core One-Step Lemma -/

private noncomputable def nextAtom (fN fP g : ℝ → ℝ) : ℝ :=
  (∫ y in Set.Ioi (0 : ℝ), g y * ∫ u in Set.Iic (-y), fP u) +
  (∫ y in Set.Iio (0 : ℝ), g y * ∫ u in Set.Ici (-y), fN u)

private noncomputable def nextDens (fZ fN fP : ℝ → ℝ) (p₀ : ℝ) (g : ℝ → ℝ) : ℝ → ℝ :=
  fun x =>
    if 0 < x then p₀ * fZ x + ∫ y in Set.Ioi (0 : ℝ), g y * fP (x - y)
    else if x < 0 then p₀ * fZ x + ∫ y in Set.Iio (0 : ℝ), g y * fN (x - y)
    else 0

private lemma disjoint_Ioi_Iio_zero : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iio (0 : ℝ)) :=
  Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm (Set.mem_Ioi.mp h1) (Set.mem_Iio.mp h2)

private lemma disjoint_Iic_Ioi (a : ℝ) : Disjoint (Set.Iic a) (Set.Ioi a) :=
  Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr (Set.mem_Iic.mp h1) (Set.mem_Ioi.mp h2)

private lemma disjoint_Ici_Iio (a : ℝ) : Disjoint (Set.Ici a) (Set.Iio a) :=
  Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr (Set.mem_Ici.mp h1) (Set.mem_Iio.mp h2)

private lemma measurable_step_quad :
    Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => step q.1.1 q.1.2 q.2.1 q.2.2) := by
  unfold step
  have h1 : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.1) := measurable_fst.comp measurable_fst
  have h2 : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.2) := measurable_snd.comp measurable_fst
  have h3 : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.2.1) := measurable_fst.comp measurable_snd
  have h4 : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.2.2) := measurable_snd.comp measurable_snd
  refine Measurable.ite (measurableSet_eq_fun h1 measurable_const) h2 ?_
  refine Measurable.ite (measurableSet_lt h1 measurable_const) ?_ ?_
  · exact (h1.add h3).min measurable_const
  · exact (h1.add h4).max measurable_const

private lemma lintegral_ofReal_set_eq {g : ℝ → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g volume) (s : Set ℝ) :
    (∫⁻ x in s, ENNReal.ofReal (g x)) = ENNReal.ofReal (∫ x in s, g x) :=
  (ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (ae_of_all _ fun x => hg_nn x)).symm

private lemma densMeasure_apply_eq {g : ℝ → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g volume) {s : Set ℝ} (hs : MeasurableSet s) :
    densMeasure g s = ENNReal.ofReal (∫ x in s, g x) := by
  rw [densMeasure, withDensity_apply _ hs, lintegral_ofReal_set_eq hg_nn hg_int s]

private lemma isFiniteMeasure_densMeasure {g : ℝ → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g volume) : IsFiniteMeasure (densMeasure g) := by
  constructor
  rw [densMeasure_apply_eq hg_nn hg_int MeasurableSet.univ]
  exact ENNReal.ofReal_lt_top

private lemma isProbabilityMeasure_densMeasure {f : ℝ → ℝ} (hf : IsDensity f) :
    IsProbabilityMeasure (densMeasure f) := by
  constructor
  rw [densMeasure_apply_eq hf.2.1 hf.2.2.1 MeasurableSet.univ,
    Measure.restrict_univ, hf.2.2.2, ENNReal.ofReal_one]

private lemma restrict_Ioi_union_Iio :
    volume.restrict (Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ)) = (volume : Measure ℝ) := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  have hmem : ∀ᵐ x : ℝ ∂volume, x ∉ ({(0 : ℝ)} : Set ℝ) := by
    rw [ae_iff]
    simp
  filter_upwards [hmem] with x hx
  rcases lt_trichotomy x 0 with hlt | heq | hgt
  · exact Or.inr hlt
  · exact False.elim (hx heq)
  · exact Or.inl hgt

private lemma ae_of_ae_Ioi_Iio {P : ℝ → Prop}
    (hpos : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), P x)
    (hneg : ∀ᵐ x ∂(volume.restrict (Set.Iio (0 : ℝ))), P x) :
    ∀ᵐ x ∂volume, P x := by
  rw [ae_iff] at hpos hneg ⊢
  rw [← restrict_Ioi_union_Iio]
  have hle := Measure.restrict_union_le (μ := (volume : Measure ℝ))
    (Set.Ioi (0 : ℝ)) (Set.Iio (0 : ℝ)) {x | ¬ P x}
  rw [Measure.add_apply, hpos, hneg, add_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

private lemma lintegral_split_zero (f : ℝ → ENNReal) :
    (∫⁻ x in Set.Ioi (0 : ℝ), f x) + (∫⁻ x in Set.Iio (0 : ℝ), f x) = ∫⁻ x, f x := by
  rw [← lintegral_union measurableSet_Iio disjoint_Ioi_Iio_zero, restrict_Ioi_union_Iio]

private lemma integral_split_zero {f : ℝ → ℝ} (hf : Integrable f volume) :
    (∫ x in Set.Ioi (0 : ℝ), f x) + (∫ x in Set.Iio (0 : ℝ), f x) = ∫ x, f x := by
  rw [← setIntegral_union disjoint_Ioi_Iio_zero measurableSet_Iio
    hf.integrableOn hf.integrableOn, restrict_Ioi_union_Iio]

private lemma lintegral_preimage_add_right (f : ℝ → ENNReal) (t : Set ℝ)
    (ht : MeasurableSet t) (c : ℝ) :
    (∫⁻ x in (fun x => x + c) ⁻¹' t, f (x + c)) = ∫⁻ u in t, f u := by
  have hpre : MeasurableSet ((fun x : ℝ => x + c) ⁻¹' t) :=
    ht.preimage (measurable_id.add_const c)
  rw [← lintegral_indicator hpre, ← lintegral_indicator ht]
  have hEq : (fun x => ((fun x => x + c) ⁻¹' t).indicator (fun x => f (x + c)) x) =
      fun x => t.indicator f (x + c) := by
    ext x
    by_cases hx : x + c ∈ t <;> simp [Set.indicator, hx]
  rw [hEq, lintegral_add_right_eq_self]

private lemma lintegral_Ioi_sub (f : ℝ → ENNReal) (y : ℝ) :
    (∫⁻ x in Set.Ioi (0 : ℝ), f (x - y)) = ∫⁻ u in Set.Ioi (-y), f u := by
  have hpre : (fun x : ℝ => x + (-y)) ⁻¹' Set.Ioi (-y) = Set.Ioi (0 : ℝ) := by
    ext x; simp [Set.mem_Ioi]
  have h := lintegral_preimage_add_right f (Set.Ioi (-y)) measurableSet_Ioi (-y)
  rw [hpre] at h
  simpa [sub_eq_add_neg] using h

private lemma lintegral_Iio_sub (f : ℝ → ENNReal) (y : ℝ) :
    (∫⁻ x in Set.Iio (0 : ℝ), f (x - y)) = ∫⁻ u in Set.Iio (-y), f u := by
  have hpre : (fun x : ℝ => x + (-y)) ⁻¹' Set.Iio (-y) = Set.Iio (0 : ℝ) := by
    ext x; simp [Set.mem_Iio]
  have h := lintegral_preimage_add_right f (Set.Iio (-y)) measurableSet_Iio (-y)
  rw [hpre] at h
  simpa [sub_eq_add_neg] using h

private lemma lintegral_Ioi_add_left (f : ℝ → ENNReal) (x : ℝ) :
    (∫⁻ p in Set.Ioi (-x), f (x + p)) = ∫⁻ u in Set.Ioi (0 : ℝ), f u := by
  have hpre : (fun p : ℝ => p + x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi (-x) := by
    ext p; simp only [Set.mem_preimage, Set.mem_Ioi]; constructor <;> intro h <;> linarith
  have h := lintegral_preimage_add_right f (Set.Ioi (0 : ℝ)) measurableSet_Ioi x
  rw [hpre] at h
  simpa [add_comm] using h

private lemma lintegral_Iio_add_left (f : ℝ → ENNReal) (x : ℝ) :
    (∫⁻ m in Set.Iio (-x), f (x + m)) = ∫⁻ u in Set.Iio (0 : ℝ), f u := by
  have hpre : (fun m : ℝ => m + x) ⁻¹' Set.Iio (0 : ℝ) = Set.Iio (-x) := by
    ext m; simp only [Set.mem_preimage, Set.mem_Iio]; constructor <;> intro h <;> linarith
  have h := lintegral_preimage_add_right f (Set.Iio (0 : ℝ)) measurableSet_Iio x
  rw [hpre] at h
  simpa [add_comm] using h

private lemma measurable_absP_real {fP : ℝ → ℝ} (hfP : IsDensity fP) :
    Measurable (fun y : ℝ => ∫ u in Set.Iic (-y), fP u) := by
  have h1 : Measurable (fun p : ℝ × ℝ => (Set.Iic (-p.1)).indicator fP p.2) := by
    have hs : MeasurableSet {p : ℝ × ℝ | p.2 ≤ -p.1} :=
      measurableSet_le measurable_snd measurable_fst.neg
    have heq : (fun p : ℝ × ℝ => (Set.Iic (-p.1)).indicator fP p.2) =
        {p : ℝ × ℝ | p.2 ≤ -p.1}.indicator (fun p => fP p.2) := by
      ext ⟨y, u⟩; simp [Set.indicator]
    rw [heq]
    exact (hfP.1.comp measurable_snd).indicator hs
  have h2 : (fun y : ℝ => ∫ u in Set.Iic (-y), fP u) =
      fun y => ∫ u, (Set.Iic (-y)).indicator fP u := by
    ext y; rw [integral_indicator measurableSet_Iic]
  rw [h2]
  exact h1.stronglyMeasurable.integral_prod_right.measurable

private lemma measurable_absN_real {fN : ℝ → ℝ} (hfN : IsDensity fN) :
    Measurable (fun y : ℝ => ∫ u in Set.Ici (-y), fN u) := by
  have h1 : Measurable (fun p : ℝ × ℝ => (Set.Ici (-p.1)).indicator fN p.2) := by
    have hs : MeasurableSet {p : ℝ × ℝ | -p.1 ≤ p.2} :=
      measurableSet_le measurable_fst.neg measurable_snd
    have heq : (fun p : ℝ × ℝ => (Set.Ici (-p.1)).indicator fN p.2) =
        {p : ℝ × ℝ | -p.1 ≤ p.2}.indicator (fun p => fN p.2) := by
      ext ⟨y, u⟩; simp [Set.indicator]
    rw [heq]
    exact (hfN.1.comp measurable_snd).indicator hs
  have h2 : (fun y : ℝ => ∫ u in Set.Ici (-y), fN u) =
      fun y => ∫ u, (Set.Ici (-y)).indicator fN u := by
    ext y; rw [integral_indicator measurableSet_Ici]
  rw [h2]
  exact h1.stronglyMeasurable.integral_prod_right.measurable

private lemma measurable_absP_enn {fP : ℝ → ℝ} (hfP : IsDensity fP) :
    Measurable (fun y : ℝ => ∫⁻ u in Set.Iic (-y), ENNReal.ofReal (fP u)) := by
  have hEq : (fun y : ℝ => ∫⁻ u in Set.Iic (-y), ENNReal.ofReal (fP u)) =
      fun y => ENNReal.ofReal (∫ u in Set.Iic (-y), fP u) := by
    ext y; exact lintegral_ofReal_set_eq hfP.2.1 hfP.2.2.1 _
  rw [hEq]
  exact (measurable_absP_real hfP).ennreal_ofReal

private lemma measurable_absN_enn {fN : ℝ → ℝ} (hfN : IsDensity fN) :
    Measurable (fun y : ℝ => ∫⁻ u in Set.Ici (-y), ENNReal.ofReal (fN u)) := by
  have hEq : (fun y : ℝ => ∫⁻ u in Set.Ici (-y), ENNReal.ofReal (fN u)) =
      fun y => ENNReal.ofReal (∫ u in Set.Ici (-y), fN u) := by
    ext y; exact lintegral_ofReal_set_eq hfN.2.1 hfN.2.2.1 _
  rw [hEq]
  exact (measurable_absN_real hfN).ennreal_ofReal

private lemma lintegral_convP_swap {fP g : ℝ → ℝ} (hfP : IsDensity fP)
    (hg_m : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) :
    (∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (g y * fP (x - y))) =
      ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (g y) * ∫⁻ u in Set.Ioi (-y), ENNReal.ofReal (fP u) := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (g p.2 * fP (p.1 - p.2))) :=
    ((hg_m.comp measurable_snd).mul (hfP.1.comp (measurable_fst.sub measurable_snd))).ennreal_ofReal
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun y => ?_
  have hmul : (fun x => ENNReal.ofReal (g y * fP (x - y))) =
      fun x => ENNReal.ofReal (g y) * ENNReal.ofReal (fP (x - y)) := by
    ext x; exact ENNReal.ofReal_mul (hg_nn y)
  have hm_x : Measurable (fun x : ℝ => ENNReal.ofReal (fP (x - y))) :=
    (hfP.1.comp (measurable_id.sub_const y)).ennreal_ofReal
  rw [hmul, lintegral_const_mul _ hm_x, lintegral_Ioi_sub (fun u => ENNReal.ofReal (fP u)) y]

private lemma lintegral_convN_swap {fN g : ℝ → ℝ} (hfN : IsDensity fN)
    (hg_m : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) :
    (∫⁻ x in Set.Iio (0 : ℝ), ∫⁻ y in Set.Iio (0 : ℝ), ENNReal.ofReal (g y * fN (x - y))) =
      ∫⁻ y in Set.Iio (0 : ℝ), ENNReal.ofReal (g y) * ∫⁻ u in Set.Iio (-y), ENNReal.ofReal (fN u) := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (g p.2 * fN (p.1 - p.2))) :=
    ((hg_m.comp measurable_snd).mul (hfN.1.comp (measurable_fst.sub measurable_snd))).ennreal_ofReal
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun y => ?_
  have hmul : (fun x => ENNReal.ofReal (g y * fN (x - y))) =
      fun x => ENNReal.ofReal (g y) * ENNReal.ofReal (fN (x - y)) := by
    ext x; exact ENNReal.ofReal_mul (hg_nn y)
  have hm_x : Measurable (fun x : ℝ => ENNReal.ofReal (fN (x - y))) :=
    (hfN.1.comp (measurable_id.sub_const y)).ennreal_ofReal
  rw [hmul, lintegral_const_mul _ hm_x, lintegral_Iio_sub (fun u => ENNReal.ofReal (fN u)) y]

private lemma lintegral_convP_lt_top {fP g : ℝ → ℝ} (hfP : IsDensity fP)
    (hg_m : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g volume) :
    (∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (g y * fP (x - y))) < ⊤ := by
  rw [lintegral_convP_swap hfP hg_m hg_nn]
  calc
    (∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (g y) * ∫⁻ u in Set.Ioi (-y), ENNReal.ofReal (fP u))
      ≤ ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (g y) * 1 := by
        refine lintegral_mono fun y => ?_
        gcongr
        calc
          (∫⁻ u in Set.Ioi (-y), ENNReal.ofReal (fP u))
            ≤ ∫⁻ u, ENNReal.ofReal (fP u) := setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal (∫ u, fP u) := by
              simpa using lintegral_ofReal_set_eq hfP.2.1 hfP.2.2.1 Set.univ
          _ = 1 := by rw [hfP.2.2.2, ENNReal.ofReal_one]
    _ = ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (g y) := by simp
    _ = ENNReal.ofReal (∫ y in Set.Ioi (0 : ℝ), g y) := lintegral_ofReal_set_eq hg_nn hg_int _
    _ < ⊤ := ENNReal.ofReal_lt_top

private lemma lintegral_convN_lt_top {fN g : ℝ → ℝ} (hfN : IsDensity fN)
    (hg_m : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g volume) :
    (∫⁻ x in Set.Iio (0 : ℝ), ∫⁻ y in Set.Iio (0 : ℝ), ENNReal.ofReal (g y * fN (x - y))) < ⊤ := by
  rw [lintegral_convN_swap hfN hg_m hg_nn]
  calc
    (∫⁻ y in Set.Iio (0 : ℝ), ENNReal.ofReal (g y) * ∫⁻ u in Set.Iio (-y), ENNReal.ofReal (fN u))
      ≤ ∫⁻ y in Set.Iio (0 : ℝ), ENNReal.ofReal (g y) * 1 := by
        refine lintegral_mono fun y => ?_
        gcongr
        calc
          (∫⁻ u in Set.Iio (-y), ENNReal.ofReal (fN u))
            ≤ ∫⁻ u, ENNReal.ofReal (fN u) := setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal (∫ u, fN u) := by
              simpa using lintegral_ofReal_set_eq hfN.2.1 hfN.2.2.1 Set.univ
          _ = 1 := by rw [hfN.2.2.2, ENNReal.ofReal_one]
    _ = ∫⁻ y in Set.Iio (0 : ℝ), ENNReal.ofReal (g y) := by simp
    _ = ENNReal.ofReal (∫ y in Set.Iio (0 : ℝ), g y) := lintegral_ofReal_set_eq hg_nn hg_int _
    _ < ⊤ := ENNReal.ofReal_lt_top

private lemma ae_integrableOn_convP {fP g : ℝ → ℝ} (hfP : IsDensity fP)
    (hg_m : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g volume) :
    ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      IntegrableOn (fun y => g y * fP (x - y)) (Set.Ioi (0 : ℝ)) volume := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (g p.2 * fP (p.1 - p.2))) :=
    ((hg_m.comp measurable_snd).mul (hfP.1.comp (measurable_fst.sub measurable_snd))).ennreal_ofReal
  have hlt := ae_lt_top hm.lintegral_prod_right' (lintegral_convP_lt_top hfP hg_m hg_nn hg_int).ne
  filter_upwards [hlt] with x hx
  have hm_x : Measurable (fun y => g y * fP (x - y)) :=
    hg_m.mul (hfP.1.comp (measurable_const.sub measurable_id))
  refine ⟨hm_x.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => mul_nonneg (hg_nn y) (hfP.2.1 _))]
  exact hx

private lemma ae_integrableOn_convN {fN g : ℝ → ℝ} (hfN : IsDensity fN)
    (hg_m : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g volume) :
    ∀ᵐ x ∂(volume.restrict (Set.Iio (0 : ℝ))),
      IntegrableOn (fun y => g y * fN (x - y)) (Set.Iio (0 : ℝ)) volume := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (g p.2 * fN (p.1 - p.2))) :=
    ((hg_m.comp measurable_snd).mul (hfN.1.comp (measurable_fst.sub measurable_snd))).ennreal_ofReal
  have hlt := ae_lt_top hm.lintegral_prod_right' (lintegral_convN_lt_top hfN hg_m hg_nn hg_int).ne
  filter_upwards [hlt] with x hx
  have hm_x : Measurable (fun y => g y * fN (x - y)) :=
    hg_m.mul (hfN.1.comp (measurable_const.sub measurable_id))
  refine ⟨hm_x.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => mul_nonneg (hg_nn y) (hfN.2.1 _))]
  exact hx

private lemma ae_ofReal_convP_eq {fP g : ℝ → ℝ} (hfP : IsDensity fP)
    (hg_m : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g volume) :
    ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ENNReal.ofReal (∫ y in Set.Ioi (0 : ℝ), g y * fP (x - y)) =
        ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (g y * fP (x - y)) := by
  filter_upwards [ae_integrableOn_convP hfP hg_m hg_nn hg_int] with x hx
  exact ofReal_integral_eq_lintegral_ofReal hx
    (ae_of_all _ fun y => mul_nonneg (hg_nn y) (hfP.2.1 _))

private lemma ae_ofReal_convN_eq {fN g : ℝ → ℝ} (hfN : IsDensity fN)
    (hg_m : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g volume) :
    ∀ᵐ x ∂(volume.restrict (Set.Iio (0 : ℝ))),
      ENNReal.ofReal (∫ y in Set.Iio (0 : ℝ), g y * fN (x - y)) =
        ∫⁻ y in Set.Iio (0 : ℝ), ENNReal.ofReal (g y * fN (x - y)) := by
  filter_upwards [ae_integrableOn_convN hfN hg_m hg_nn hg_int] with x hx
  exact ofReal_integral_eq_lintegral_ofReal hx
    (ae_of_all _ fun y => mul_nonneg (hg_nn y) (hfN.2.1 _))

private lemma measurable_convP {fP g : ℝ → ℝ} (hfP : IsDensity fP) (hg_m : Measurable g) :
    Measurable (fun x : ℝ => ∫ y in Set.Ioi (0 : ℝ), g y * fP (x - y)) := by
  have hm : StronglyMeasurable (Function.uncurry fun x y : ℝ => g y * fP (x - y)) :=
    ((hg_m.comp measurable_snd).mul (hfP.1.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable
  exact hm.integral_prod_right.measurable

private lemma measurable_convN {fN g : ℝ → ℝ} (hfN : IsDensity fN) (hg_m : Measurable g) :
    Measurable (fun x : ℝ => ∫ y in Set.Iio (0 : ℝ), g y * fN (x - y)) := by
  have hm : StronglyMeasurable (Function.uncurry fun x y : ℝ => g y * fN (x - y)) :=
    ((hg_m.comp measurable_snd).mul (hfN.1.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable
  exact hm.integral_prod_right.measurable

private lemma measurable_nextDens {fZ fN fP g : ℝ → ℝ} (hfZ : IsDensity fZ)
    (hfN : IsDensity fN) (hfP : IsDensity fP) (p₀ : ℝ) (hg_m : Measurable g) :
    Measurable (nextDens fZ fN fP p₀ g) := by
  unfold nextDens
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id)
    ((measurable_const.mul hfZ.1).add (measurable_convP hfP hg_m)) ?_
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const)
    ((measurable_const.mul hfZ.1).add (measurable_convN hfN hg_m)) measurable_const

private lemma nextDens_nonneg {fZ fN fP g : ℝ → ℝ} (hfZ : IsDensity fZ)
    (hfN : IsDensity fN) (hfP : IsDensity fP) {p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (hg_nn : ∀ x, 0 ≤ g x) (x : ℝ) : 0 ≤ nextDens fZ fN fP p₀ g x := by
  unfold nextDens
  split_ifs
  · exact add_nonneg (mul_nonneg hp₀ (hfZ.2.1 x))
      (integral_nonneg fun y => mul_nonneg (hg_nn y) (hfP.2.1 _))
  · exact add_nonneg (mul_nonneg hp₀ (hfZ.2.1 x))
      (integral_nonneg fun y => mul_nonneg (hg_nn y) (hfN.2.1 _))
  · exact le_rfl

private lemma nextAtom_nonneg {fN fP g : ℝ → ℝ} (hfN : IsDensity fN) (hfP : IsDensity fP)
    (hg_nn : ∀ x, 0 ≤ g x) : 0 ≤ nextAtom fN fP g := by
  unfold nextAtom
  exact add_nonneg
    (integral_nonneg fun y => mul_nonneg (hg_nn y) (integral_nonneg fun u => hfP.2.1 u))
    (integral_nonneg fun y => mul_nonneg (hg_nn y) (integral_nonneg fun u => hfN.2.1 u))

private lemma integrable_nextDens {fZ fN fP g : ℝ → ℝ} (hfZ : IsDensity fZ)
    (hfN : IsDensity fN) (hfP : IsDensity fP) {p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (hg_m : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g volume) :
    Integrable (nextDens fZ fN fP p₀ g) volume := by
  refine ⟨(measurable_nextDens hfZ hfN hfP p₀ hg_m).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => nextDens_nonneg hfZ hfN hfP hp₀ hg_nn x)]
  rw [← lintegral_split_zero]
  have hmZ : Measurable (fun x : ℝ => ENNReal.ofReal (p₀ * fZ x)) :=
    (measurable_const.mul hfZ.1).ennreal_ofReal
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · have hEq : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ENNReal.ofReal (nextDens fZ fN fP p₀ g x) =
          ENNReal.ofReal (p₀ * fZ x) +
            ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (g y * fP (x - y)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi,
        ae_ofReal_convP_eq hfP hg_m hg_nn hg_int] with x hx hconv
      have hx' : 0 < x := hx
      simp only [nextDens, if_pos hx']
      rw [ENNReal.ofReal_add (mul_nonneg hp₀ (hfZ.2.1 x))
        (integral_nonneg fun y => mul_nonneg (hg_nn y) (hfP.2.1 _)), hconv]
    rw [lintegral_congr_ae hEq, lintegral_add_left hmZ]
    refine ENNReal.add_lt_top.mpr ⟨?_, lintegral_convP_lt_top hfP hg_m hg_nn hg_int⟩
    rw [lintegral_ofReal_set_eq (fun x => mul_nonneg hp₀ (hfZ.2.1 x)) (hfZ.2.2.1.const_mul p₀)]
    exact ENNReal.ofReal_lt_top
  · have hEq : ∀ᵐ x ∂(volume.restrict (Set.Iio (0 : ℝ))),
        ENNReal.ofReal (nextDens fZ fN fP p₀ g x) =
          ENNReal.ofReal (p₀ * fZ x) +
            ∫⁻ y in Set.Iio (0 : ℝ), ENNReal.ofReal (g y * fN (x - y)) := by
      filter_upwards [ae_restrict_mem measurableSet_Iio,
        ae_ofReal_convN_eq hfN hg_m hg_nn hg_int] with x hx hconv
      have hx' : x < 0 := hx
      have hnot : ¬ (0 < x) := not_lt.mpr hx'.le
      simp only [nextDens, if_neg hnot, if_pos hx']
      rw [ENNReal.ofReal_add (mul_nonneg hp₀ (hfZ.2.1 x))
        (integral_nonneg fun y => mul_nonneg (hg_nn y) (hfN.2.1 _)), hconv]
    rw [lintegral_congr_ae hEq, lintegral_add_left hmZ]
    refine ENNReal.add_lt_top.mpr ⟨?_, lintegral_convN_lt_top hfN hg_m hg_nn hg_int⟩
    rw [lintegral_ofReal_set_eq (fun x => mul_nonneg hp₀ (hfZ.2.1 x)) (hfZ.2.2.1.const_mul p₀)]
    exact ENNReal.ofReal_lt_top

private lemma integrableOn_absP {fP g : ℝ → ℝ} (hfP : IsDensity fP)
    (hg_m : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g volume) :
    IntegrableOn (fun y : ℝ => g y * ∫ u in Set.Iic (-y), fP u) (Set.Ioi (0 : ℝ)) volume := by
  refine Integrable.mono' hg_int.integrableOn
    (hg_m.mul (measurable_absP_real hfP)).aestronglyMeasurable ?_
  refine ae_of_all _ fun y => ?_
  have h0 : 0 ≤ ∫ u in Set.Iic (-y), fP u := integral_nonneg fun u => hfP.2.1 u
  have h1 : (∫ u in Set.Iic (-y), fP u) ≤ 1 := by
    calc (∫ u in Set.Iic (-y), fP u)
      ≤ ∫ u, fP u := setIntegral_le_integral hfP.2.2.1 (ae_of_all _ hfP.2.1)
    _ = 1 := hfP.2.2.2
  rw [Real.norm_of_nonneg (mul_nonneg (hg_nn y) h0)]
  nlinarith [hg_nn y]

private lemma integrableOn_absN {fN g : ℝ → ℝ} (hfN : IsDensity fN)
    (hg_m : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g volume) :
    IntegrableOn (fun y : ℝ => g y * ∫ u in Set.Ici (-y), fN u) (Set.Iio (0 : ℝ)) volume := by
  refine Integrable.mono' hg_int.integrableOn
    (hg_m.mul (measurable_absN_real hfN)).aestronglyMeasurable ?_
  refine ae_of_all _ fun y => ?_
  have h0 : 0 ≤ ∫ u in Set.Ici (-y), fN u := integral_nonneg fun u => hfN.2.1 u
  have h1 : (∫ u in Set.Ici (-y), fN u) ≤ 1 := by
    calc (∫ u in Set.Ici (-y), fN u)
      ≤ ∫ u, fN u := setIntegral_le_integral hfN.2.2.1 (ae_of_all _ hfN.2.1)
    _ = 1 := hfN.2.2.2
  rw [Real.norm_of_nonneg (mul_nonneg (hg_nn y) h0)]
  nlinarith [hg_nn y]

private lemma nextAtom_add_integral_nextDens {fZ fN fP g : ℝ → ℝ} (hfZ : IsDensity fZ)
    (hfN : IsDensity fN) (hfP : IsDensity fP) {p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (hg_m : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g volume) :
    nextAtom fN fP g + ∫ x, nextDens fZ fN fP p₀ g x = p₀ + ∫ x, g x := by
  have hnd_nn := nextDens_nonneg hfZ hfN hfP hp₀ hg_nn
  have hnd_int := integrable_nextDens hfZ hfN hfP hp₀ hg_m hg_nn hg_int
  have hna_nn := nextAtom_nonneg hfN hfP hg_nn
  have hmZ : Measurable (fun x : ℝ => ENNReal.ofReal (p₀ * fZ x)) :=
    (measurable_const.mul hfZ.1).ennreal_ofReal
  have hLHS : ENNReal.ofReal (nextAtom fN fP g + ∫ x, nextDens fZ fN fP p₀ g x) =
      ENNReal.ofReal (p₀ + ∫ x, g x) := by
    rw [ENNReal.ofReal_add hna_nn (integral_nonneg hnd_nn),
      ofReal_integral_eq_lintegral_ofReal hnd_int (ae_of_all _ hnd_nn),
      ← lintegral_split_zero]
    have hIoi : (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (nextDens fZ fN fP p₀ g x)) =
        (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (p₀ * fZ x)) +
          ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (g y) * ∫⁻ u in Set.Ioi (-y), ENNReal.ofReal (fP u) := by
      have hEq : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
          ENNReal.ofReal (nextDens fZ fN fP p₀ g x) =
            ENNReal.ofReal (p₀ * fZ x) +
              ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (g y * fP (x - y)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi,
          ae_ofReal_convP_eq hfP hg_m hg_nn hg_int] with x hx hconv
        have hx' : 0 < x := hx
        simp only [nextDens, if_pos hx']
        rw [ENNReal.ofReal_add (mul_nonneg hp₀ (hfZ.2.1 x))
          (integral_nonneg fun y => mul_nonneg (hg_nn y) (hfP.2.1 _)), hconv]
      rw [lintegral_congr_ae hEq, lintegral_add_left hmZ, lintegral_convP_swap hfP hg_m hg_nn]
    have hIio : (∫⁻ x in Set.Iio (0 : ℝ), ENNReal.ofReal (nextDens fZ fN fP p₀ g x)) =
        (∫⁻ x in Set.Iio (0 : ℝ), ENNReal.ofReal (p₀ * fZ x)) +
          ∫⁻ y in Set.Iio (0 : ℝ), ENNReal.ofReal (g y) * ∫⁻ u in Set.Iio (-y), ENNReal.ofReal (fN u) := by
      have hEq : ∀ᵐ x ∂(volume.restrict (Set.Iio (0 : ℝ))),
          ENNReal.ofReal (nextDens fZ fN fP p₀ g x) =
            ENNReal.ofReal (p₀ * fZ x) +
              ∫⁻ y in Set.Iio (0 : ℝ), ENNReal.ofReal (g y * fN (x - y)) := by
        filter_upwards [ae_restrict_mem measurableSet_Iio,
          ae_ofReal_convN_eq hfN hg_m hg_nn hg_int] with x hx hconv
        have hx' : x < 0 := hx
        have hnot : ¬ (0 < x) := not_lt.mpr hx'.le
        simp only [nextDens, if_neg hnot, if_pos hx']
        rw [ENNReal.ofReal_add (mul_nonneg hp₀ (hfZ.2.1 x))
          (integral_nonneg fun y => mul_nonneg (hg_nn y) (hfN.2.1 _)), hconv]
      rw [lintegral_congr_ae hEq, lintegral_add_left hmZ, lintegral_convN_swap hfN hg_m hg_nn]
    have hAbs : ENNReal.ofReal (nextAtom fN fP g) =
        (∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (g y) * ∫⁻ u in Set.Iic (-y), ENNReal.ofReal (fP u)) +
        (∫⁻ y in Set.Iio (0 : ℝ), ENNReal.ofReal (g y) * ∫⁻ u in Set.Ici (-y), ENNReal.ofReal (fN u)) := by
      unfold nextAtom
      rw [ENNReal.ofReal_add
        (integral_nonneg fun y => mul_nonneg (hg_nn y) (integral_nonneg fun u => hfP.2.1 u))
        (integral_nonneg fun y => mul_nonneg (hg_nn y) (integral_nonneg fun u => hfN.2.1 u))]
      congr 1
      · rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_absP hfP hg_m hg_nn hg_int)
          (ae_of_all _ fun y => mul_nonneg (hg_nn y) (integral_nonneg fun u => hfP.2.1 u))]
        refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_mul (hg_nn y), lintegral_ofReal_set_eq hfP.2.1 hfP.2.2.1]
      · rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_absN hfN hg_m hg_nn hg_int)
          (ae_of_all _ fun y => mul_nonneg (hg_nn y) (integral_nonneg fun u => hfN.2.1 u))]
        refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_mul (hg_nn y), lintegral_ofReal_set_eq hfN.2.1 hfN.2.2.1]
    rw [hIoi, hIio, hAbs]
    have hP_sum :
        (∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (g y) * ∫⁻ u in Set.Iic (-y), ENNReal.ofReal (fP u)) +
        (∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (g y) * ∫⁻ u in Set.Ioi (-y), ENNReal.ofReal (fP u)) =
        ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (g y) := by
      have hm1 : Measurable (fun y : ℝ => ENNReal.ofReal (g y) * ∫⁻ u in Set.Iic (-y), ENNReal.ofReal (fP u)) :=
        hg_m.ennreal_ofReal.mul (measurable_absP_enn hfP)
      rw [← lintegral_add_left hm1]
      refine lintegral_congr fun y => ?_
      rw [← mul_add, ← lintegral_union measurableSet_Ioi (disjoint_Iic_Ioi (-y)),
        Set.Iic_union_Ioi, Measure.restrict_univ]
      have h1 : (∫⁻ u, ENNReal.ofReal (fP u)) = 1 := by
        simpa [hfP.2.2.2] using lintegral_ofReal_set_eq hfP.2.1 hfP.2.2.1 Set.univ
      rw [h1, mul_one]
    have hN_sum :
        (∫⁻ y in Set.Iio (0 : ℝ), ENNReal.ofReal (g y) * ∫⁻ u in Set.Ici (-y), ENNReal.ofReal (fN u)) +
        (∫⁻ y in Set.Iio (0 : ℝ), ENNReal.ofReal (g y) * ∫⁻ u in Set.Iio (-y), ENNReal.ofReal (fN u)) =
        ∫⁻ y in Set.Iio (0 : ℝ), ENNReal.ofReal (g y) := by
      have hm1 : Measurable (fun y : ℝ => ENNReal.ofReal (g y) * ∫⁻ u in Set.Ici (-y), ENNReal.ofReal (fN u)) :=
        hg_m.ennreal_ofReal.mul (measurable_absN_enn hfN)
      rw [← lintegral_add_left hm1]
      refine lintegral_congr fun y => ?_
      rw [← mul_add, ← lintegral_union measurableSet_Iio (disjoint_Ici_Iio (-y)),
        Set.Ici_union_Iio, Measure.restrict_univ]
      have h1 : (∫⁻ u, ENNReal.ofReal (fN u)) = 1 := by
        simpa [hfN.2.2.2] using lintegral_ofReal_set_eq hfN.2.1 hfN.2.2.1 Set.univ
      rw [h1, mul_one]
    have hZ_sum :
        (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (p₀ * fZ x)) +
        (∫⁻ x in Set.Iio (0 : ℝ), ENNReal.ofReal (p₀ * fZ x)) = ENNReal.ofReal p₀ := by
      rw [lintegral_split_zero]
      have : (∫⁻ x, ENNReal.ofReal (p₀ * fZ x)) = ENNReal.ofReal (∫ x, p₀ * fZ x) := by
        simpa using lintegral_ofReal_set_eq (fun x => mul_nonneg hp₀ (hfZ.2.1 x))
          (hfZ.2.2.1.const_mul p₀) Set.univ
      rw [this, integral_const_mul, hfZ.2.2.2, mul_one]
    have hG_sum :
        (∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (g y)) +
        (∫⁻ y in Set.Iio (0 : ℝ), ENNReal.ofReal (g y)) = ENNReal.ofReal (∫ x, g x) := by
      rw [lintegral_split_zero]
      simpa using lintegral_ofReal_set_eq hg_nn hg_int Set.univ
    rw [ENNReal.ofReal_add hp₀ (integral_nonneg hg_nn), ← hZ_sum, ← hG_sum, ← hP_sum, ← hN_sum]
    ac_rfl
  exact (ENNReal.ofReal_eq_ofReal_iff (add_nonneg hna_nn (integral_nonneg hnd_nn))
    (add_nonneg hp₀ (integral_nonneg hg_nn))).mp hLHS

private lemma stickyStep_decomp {fZ fN fP g : ℝ → ℝ} (hfZ : IsDensity fZ)
    (hfN : IsDensity fN) (hfP : IsDensity fP) {p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (hg_m : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g volume) :
    stickyStep fZ fN fP (ENNReal.ofReal p₀ • Measure.dirac 0 + densMeasure g) =
      ENNReal.ofReal (nextAtom fN fP g) • Measure.dirac 0 +
        densMeasure (nextDens fZ fN fP p₀ g) := by
  have hProbZ : IsProbabilityMeasure (densMeasure fZ) := isProbabilityMeasure_densMeasure hfZ
  have hProbN : IsProbabilityMeasure (densMeasure fN) := isProbabilityMeasure_densMeasure hfN
  have hProbP : IsProbabilityMeasure (densMeasure fP) := isProbabilityMeasure_densMeasure hfP
  have hFinG : IsFiniteMeasure (densMeasure g) := isFiniteMeasure_densMeasure hg_nn hg_int
  set μ : Measure ℝ := ENNReal.ofReal p₀ • Measure.dirac 0 + densMeasure g
  have hFinμ : IsFiniteMeasure μ := by
    constructor
    dsimp [μ]
    simp [ENNReal.add_lt_top, measure_lt_top]
  refine Measure.ext fun s hs => ?_
  rw [stickyStep, Measure.map_apply measurable_step_quad hs]
  have hpre : ((μ.prod (densMeasure fZ)).prod ((densMeasure fN).prod (densMeasure fP)))
      ((fun q : (ℝ × ℝ) × (ℝ × ℝ) => step q.1.1 q.1.2 q.2.1 q.2.2) ⁻¹' s) =
      ∫⁻ q, s.indicator (1 : ℝ → ENNReal) (step q.1.1 q.1.2 q.2.1 q.2.2)
        ∂((μ.prod (densMeasure fZ)).prod ((densMeasure fN).prod (densMeasure fP))) := by
    rw [← lintegral_indicator_one (hs.preimage measurable_step_quad)]
    refine lintegral_congr fun q => ?_
    by_cases hq : step q.1.1 q.1.2 q.2.1 q.2.2 ∈ s <;> simp [Set.indicator, hq]
  rw [hpre]
  have hm_s : Measurable (s.indicator (1 : ℝ → ENNReal)) := measurable_const.indicator hs
  have hm_ind : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      s.indicator (1 : ℝ → ENNReal) (step q.1.1 q.1.2 q.2.1 q.2.2)) :=
    hm_s.comp measurable_step_quad
  rw [lintegral_prod _ hm_ind.aemeasurable]
  have hm_mid : Measurable (fun ab : ℝ × ℝ =>
      ∫⁻ cd : ℝ × ℝ, s.indicator (1 : ℝ → ENNReal) (step ab.1 ab.2 cd.1 cd.2)
        ∂((densMeasure fN).prod (densMeasure fP))) :=
    hm_ind.lintegral_prod_right'
  rw [lintegral_prod _ hm_mid.aemeasurable]
  let K : ℝ → ENNReal := fun x =>
    ∫⁻ z, (∫⁻ cd : ℝ × ℝ, s.indicator (1 : ℝ → ENNReal) (step x z cd.1 cd.2)
      ∂((densMeasure fN).prod (densMeasure fP))) ∂(densMeasure fZ)
  have hm_K : Measurable K := hm_mid.lintegral_prod_right'
  change (∫⁻ x, K x ∂μ) = _
  have hK0 : K 0 = ∫⁻ u, s.indicator 1 u * ENNReal.ofReal (fZ u) := by
    dsimp [K]
    have h1 : ∀ z, (∫⁻ cd : ℝ × ℝ, s.indicator (1 : ℝ → ENNReal) (step 0 z cd.1 cd.2)
        ∂((densMeasure fN).prod (densMeasure fP))) = s.indicator 1 z := by
      intro z
      simp [step, measure_univ]
    simp_rw [h1]
    rw [densMeasure, lintegral_withDensity_eq_lintegral_mul _ hfZ.1.ennreal_ofReal hm_s]
    refine lintegral_congr fun u => mul_comm _ _
  have hKpos : ∀ x : ℝ, 0 < x →
      K x = s.indicator 1 0 * (∫⁻ u in Set.Iic (-x), ENNReal.ofReal (fP u)) +
        ∫⁻ u in Set.Ioi (0 : ℝ), s.indicator 1 u * ENNReal.ofReal (fP (u - x)) := by
    intro x hx
    have hx0 : x ≠ 0 := hx.ne'
    have hxn : ¬ (x < 0) := not_lt.mpr hx.le
    dsimp [K]
    have hstep : ∀ z (cd : ℝ × ℝ), step x z cd.1 cd.2 = max (x + cd.2) 0 := by
      intro z cd; simp [step, hx0, hxn]
    simp_rw [hstep]
    have hm_p : Measurable (fun cd : ℝ × ℝ => s.indicator (1 : ℝ → ENNReal) (max (x + cd.2) 0)) :=
      hm_s.comp ((measurable_const.add measurable_snd).max measurable_const)
    rw [lintegral_const, measure_univ, mul_one, lintegral_prod _ hm_p.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    have hm_p1 : Measurable (fun p : ℝ => s.indicator (1 : ℝ → ENNReal) (max (x + p) 0)) :=
      hm_s.comp ((measurable_const.add measurable_id).max measurable_const)
    rw [densMeasure, lintegral_withDensity_eq_lintegral_mul _ hfP.1.ennreal_ofReal hm_p1]
    simp only [Pi.mul_apply]
    conv_lhs =>
      rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← Set.Iic_union_Ioi (a := -x),
        lintegral_union measurableSet_Ioi (disjoint_Iic_Ioi (-x))]
    congr 1
    · have hEq : ∀ᵐ p ∂(volume.restrict (Set.Iic (-x))),
          ENNReal.ofReal (fP p) * s.indicator (1 : ℝ → ENNReal) (max (x + p) 0) =
            s.indicator 1 0 * ENNReal.ofReal (fP p) := by
        filter_upwards [ae_restrict_mem measurableSet_Iic] with p hp
        have hle : x + p ≤ 0 := by linarith [Set.mem_Iic.mp hp]
        rw [max_eq_right hle, mul_comm]
      rw [lintegral_congr_ae hEq, lintegral_const_mul _ hfP.1.ennreal_ofReal]
    · have hEq : ∀ᵐ p ∂(volume.restrict (Set.Ioi (-x))),
          ENNReal.ofReal (fP p) * s.indicator (1 : ℝ → ENNReal) (max (x + p) 0) =
            s.indicator 1 (x + p) * ENNReal.ofReal (fP ((x + p) - x)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
        have hge : 0 ≤ x + p := by linarith [Set.mem_Ioi.mp hp]
        rw [max_eq_left hge, add_sub_cancel_left, mul_comm]
      rw [lintegral_congr_ae hEq]
      exact lintegral_Ioi_add_left (fun u => s.indicator 1 u * ENNReal.ofReal (fP (u - x))) x
  have hKneg : ∀ x : ℝ, x < 0 →
      K x = s.indicator 1 0 * (∫⁻ u in Set.Ici (-x), ENNReal.ofReal (fN u)) +
        ∫⁻ u in Set.Iio (0 : ℝ), s.indicator 1 u * ENNReal.ofReal (fN (u - x)) := by
    intro x hx
    have hx0 : x ≠ 0 := hx.ne
    dsimp [K]
    have hstep : ∀ z (cd : ℝ × ℝ), step x z cd.1 cd.2 = min (x + cd.1) 0 := by
      intro z cd; simp [step, hx0, hx]
    simp_rw [hstep]
    have hm_m : Measurable (fun cd : ℝ × ℝ => s.indicator (1 : ℝ → ENNReal) (min (x + cd.1) 0)) :=
      hm_s.comp ((measurable_const.add measurable_fst).min measurable_const)
    rw [lintegral_const, measure_univ, mul_one, lintegral_prod _ hm_m.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    have hm_m1 : Measurable (fun m : ℝ => s.indicator (1 : ℝ → ENNReal) (min (x + m) 0)) :=
      hm_s.comp ((measurable_const.add measurable_id).min measurable_const)
    rw [densMeasure, lintegral_withDensity_eq_lintegral_mul _ hfN.1.ennreal_ofReal hm_m1]
    simp only [Pi.mul_apply]
    conv_lhs =>
      rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← Set.Ici_union_Iio (a := -x),
        lintegral_union measurableSet_Iio (disjoint_Ici_Iio (-x))]
    congr 1
    · have hEq : ∀ᵐ m ∂(volume.restrict (Set.Ici (-x))),
          ENNReal.ofReal (fN m) * s.indicator (1 : ℝ → ENNReal) (min (x + m) 0) =
            s.indicator 1 0 * ENNReal.ofReal (fN m) := by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with m hm
        have hge : 0 ≤ x + m := by linarith [Set.mem_Ici.mp hm]
        rw [min_eq_right hge, mul_comm]
      rw [lintegral_congr_ae hEq, lintegral_const_mul _ hfN.1.ennreal_ofReal]
    · have hEq : ∀ᵐ m ∂(volume.restrict (Set.Iio (-x))),
          ENNReal.ofReal (fN m) * s.indicator (1 : ℝ → ENNReal) (min (x + m) 0) =
            s.indicator 1 (x + m) * ENNReal.ofReal (fN ((x + m) - x)) := by
        filter_upwards [ae_restrict_mem measurableSet_Iio] with m hm
        have hle : x + m ≤ 0 := by linarith [Set.mem_Iio.mp hm]
        rw [min_eq_left hle, add_sub_cancel_left, mul_comm]
      rw [lintegral_congr_ae hEq]
      exact lintegral_Iio_add_left (fun u => s.indicator 1 u * ENNReal.ofReal (fN (u - x))) x
  dsimp [μ]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _ hm_K, smul_eq_mul,
    densMeasure, lintegral_withDensity_eq_lintegral_mul _ hg_m.ennreal_ofReal hm_K,
    ← lintegral_split_zero]
  simp only [Pi.mul_apply]
  have hG_pos : (∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (g y) * K y) =
      s.indicator 1 0 * (∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (g y) * ∫⁻ u in Set.Iic (-y), ENNReal.ofReal (fP u)) +
      ∫⁻ u in Set.Ioi (0 : ℝ), s.indicator 1 u * ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (g y * fP (u - y)) := by
    have hEq : ∀ᵐ y ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ENNReal.ofReal (g y) * K y =
          s.indicator 1 0 * (ENNReal.ofReal (g y) * ∫⁻ u in Set.Iic (-y), ENNReal.ofReal (fP u)) +
          ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (g y) * (s.indicator 1 u * ENNReal.ofReal (fP (u - y))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hm_u : Measurable (fun u : ℝ => s.indicator (1 : ℝ → ENNReal) u * ENNReal.ofReal (fP (u - y))) :=
        hm_s.mul (hfP.1.comp (measurable_id.sub_const y)).ennreal_ofReal
      rw [hKpos y hy, mul_add, mul_left_comm, ← lintegral_const_mul _ hm_u]
    rw [lintegral_congr_ae hEq]
    have hm_t1 : Measurable (fun y : ℝ => s.indicator (1 : ℝ → ENNReal) 0 *
        (ENNReal.ofReal (g y) * ∫⁻ u in Set.Iic (-y), ENNReal.ofReal (fP u))) :=
      measurable_const.mul (hg_m.ennreal_ofReal.mul (measurable_absP_enn hfP))
    rw [lintegral_add_left hm_t1]
    congr 1
    · exact lintegral_const_mul _ (hg_m.ennreal_ofReal.mul (measurable_absP_enn hfP))
    · have hm_pair : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal (g p.1) * (s.indicator (1 : ℝ → ENNReal) p.2 * ENNReal.ofReal (fP (p.2 - p.1)))) :=
        (hg_m.comp measurable_fst).ennreal_ofReal.mul
          ((hm_s.comp measurable_snd).mul
            (hfP.1.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal)
      rw [lintegral_lintegral_swap hm_pair.aemeasurable]
      refine lintegral_congr fun u => ?_
      have hcomm : (fun y => ENNReal.ofReal (g y) * (s.indicator (1 : ℝ → ENNReal) u * ENNReal.ofReal (fP (u - y)))) =
          fun y => s.indicator 1 u * ENNReal.ofReal (g y * fP (u - y)) := by
        ext y; rw [ENNReal.ofReal_mul (hg_nn y)]; ring
      have hm_y : Measurable (fun y : ℝ => ENNReal.ofReal (g y * fP (u - y))) :=
        (hg_m.mul (hfP.1.comp (measurable_const.sub measurable_id))).ennreal_ofReal
      rw [hcomm, lintegral_const_mul _ hm_y]
  have hG_neg : (∫⁻ y in Set.Iio (0 : ℝ), ENNReal.ofReal (g y) * K y) =
      s.indicator 1 0 * (∫⁻ y in Set.Iio (0 : ℝ), ENNReal.ofReal (g y) * ∫⁻ u in Set.Ici (-y), ENNReal.ofReal (fN u)) +
      ∫⁻ u in Set.Iio (0 : ℝ), s.indicator 1 u * ∫⁻ y in Set.Iio (0 : ℝ), ENNReal.ofReal (g y * fN (u - y)) := by
    have hEq : ∀ᵐ y ∂(volume.restrict (Set.Iio (0 : ℝ))),
        ENNReal.ofReal (g y) * K y =
          s.indicator 1 0 * (ENNReal.ofReal (g y) * ∫⁻ u in Set.Ici (-y), ENNReal.ofReal (fN u)) +
          ∫⁻ u in Set.Iio (0 : ℝ), ENNReal.ofReal (g y) * (s.indicator 1 u * ENNReal.ofReal (fN (u - y))) := by
      filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
      have hm_u : Measurable (fun u : ℝ => s.indicator (1 : ℝ → ENNReal) u * ENNReal.ofReal (fN (u - y))) :=
        hm_s.mul (hfN.1.comp (measurable_id.sub_const y)).ennreal_ofReal
      rw [hKneg y hy, mul_add, mul_left_comm, ← lintegral_const_mul _ hm_u]
    rw [lintegral_congr_ae hEq]
    have hm_t1 : Measurable (fun y : ℝ => s.indicator (1 : ℝ → ENNReal) 0 *
        (ENNReal.ofReal (g y) * ∫⁻ u in Set.Ici (-y), ENNReal.ofReal (fN u))) :=
      measurable_const.mul (hg_m.ennreal_ofReal.mul (measurable_absN_enn hfN))
    rw [lintegral_add_left hm_t1]
    congr 1
    · exact lintegral_const_mul _ (hg_m.ennreal_ofReal.mul (measurable_absN_enn hfN))
    · have hm_pair : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal (g p.1) * (s.indicator (1 : ℝ → ENNReal) p.2 * ENNReal.ofReal (fN (p.2 - p.1)))) :=
        (hg_m.comp measurable_fst).ennreal_ofReal.mul
          ((hm_s.comp measurable_snd).mul
            (hfN.1.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal)
      rw [lintegral_lintegral_swap hm_pair.aemeasurable]
      refine lintegral_congr fun u => ?_
      have hcomm : (fun y => ENNReal.ofReal (g y) * (s.indicator (1 : ℝ → ENNReal) u * ENNReal.ofReal (fN (u - y)))) =
          fun y => s.indicator 1 u * ENNReal.ofReal (g y * fN (u - y)) := by
        ext y; rw [ENNReal.ofReal_mul (hg_nn y)]; ring
      have hm_y : Measurable (fun y : ℝ => ENNReal.ofReal (g y * fN (u - y))) :=
        (hg_m.mul (hfN.1.comp (measurable_const.sub measurable_id))).ennreal_ofReal
      rw [hcomm, lintegral_const_mul _ hm_y]
  have hZ_split : ENNReal.ofReal p₀ * K 0 =
      (∫⁻ u in Set.Ioi (0 : ℝ), s.indicator 1 u * ENNReal.ofReal (p₀ * fZ u)) +
      (∫⁻ u in Set.Iio (0 : ℝ), s.indicator 1 u * ENNReal.ofReal (p₀ * fZ u)) := by
    have hm_Z0 : Measurable (fun u : ℝ => s.indicator (1 : ℝ → ENNReal) u * ENNReal.ofReal (fZ u)) :=
      hm_s.mul hfZ.1.ennreal_ofReal
    rw [hK0, ← lintegral_const_mul _ hm_Z0, ← lintegral_split_zero]
    congr 1 <;> refine lintegral_congr fun u => ?_ <;> (rw [ENNReal.ofReal_mul hp₀]; ring)
  rw [hG_pos, hG_neg, hZ_split]
  have hRHS : ENNReal.ofReal (nextAtom fN fP g) * (Measure.dirac 0) s +
      (densMeasure (nextDens fZ fN fP p₀ g)) s =
      s.indicator 1 0 * ENNReal.ofReal (nextAtom fN fP g) +
      (∫⁻ u in Set.Ioi (0 : ℝ), s.indicator 1 u * ENNReal.ofReal (nextDens fZ fN fP p₀ g u)) +
      (∫⁻ u in Set.Iio (0 : ℝ), s.indicator 1 u * ENNReal.ofReal (nextDens fZ fN fP p₀ g u)) := by
    rw [Measure.dirac_apply' 0 hs,
      mul_comm (ENNReal.ofReal (nextAtom fN fP g)), densMeasure, withDensity_apply _ hs,
      ← lintegral_indicator hs, ← lintegral_split_zero, add_assoc]
    congr 1
    congr 1 <;> refine lintegral_congr fun u => ?_ <;>
      (by_cases hu : u ∈ s <;> simp [Set.indicator, hu])
  rw [hRHS]
  have hAtom : s.indicator (1 : ℝ → ENNReal) 0 * ENNReal.ofReal (nextAtom fN fP g) =
      s.indicator 1 0 * (∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (g y) * ∫⁻ u in Set.Iic (-y), ENNReal.ofReal (fP u)) +
      s.indicator 1 0 * (∫⁻ y in Set.Iio (0 : ℝ), ENNReal.ofReal (g y) * ∫⁻ u in Set.Ici (-y), ENNReal.ofReal (fN u)) := by
    rw [← mul_add]
    congr 1
    unfold nextAtom
    rw [ENNReal.ofReal_add
      (integral_nonneg fun y => mul_nonneg (hg_nn y) (integral_nonneg fun u => hfP.2.1 u))
      (integral_nonneg fun y => mul_nonneg (hg_nn y) (integral_nonneg fun u => hfN.2.1 u))]
    congr 1
    · rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_absP hfP hg_m hg_nn hg_int)
        (ae_of_all _ fun y => mul_nonneg (hg_nn y) (integral_nonneg fun u => hfP.2.1 u))]
      refine lintegral_congr fun y => ?_
      rw [ENNReal.ofReal_mul (hg_nn y), lintegral_ofReal_set_eq hfP.2.1 hfP.2.2.1]
    · rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_absN hfN hg_m hg_nn hg_int)
        (ae_of_all _ fun y => mul_nonneg (hg_nn y) (integral_nonneg fun u => hfN.2.1 u))]
      refine lintegral_congr fun y => ?_
      rw [ENNReal.ofReal_mul (hg_nn y), lintegral_ofReal_set_eq hfN.2.1 hfN.2.2.1]
  have hm_sZ : Measurable (fun u : ℝ => s.indicator (1 : ℝ → ENNReal) u * ENNReal.ofReal (p₀ * fZ u)) :=
    hm_s.mul (measurable_const.mul hfZ.1).ennreal_ofReal
  have hDensPos : (∫⁻ u in Set.Ioi (0 : ℝ), s.indicator 1 u * ENNReal.ofReal (nextDens fZ fN fP p₀ g u)) =
      (∫⁻ u in Set.Ioi (0 : ℝ), s.indicator 1 u * ENNReal.ofReal (p₀ * fZ u)) +
      (∫⁻ u in Set.Ioi (0 : ℝ), s.indicator 1 u * ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (g y * fP (u - y))) := by
    have hEq : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        s.indicator (1 : ℝ → ENNReal) u * ENNReal.ofReal (nextDens fZ fN fP p₀ g u) =
          s.indicator 1 u * ENNReal.ofReal (p₀ * fZ u) +
          s.indicator 1 u * ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (g y * fP (u - y)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi,
        ae_ofReal_convP_eq hfP hg_m hg_nn hg_int] with u hu hconv
      have hu' : 0 < u := hu
      simp only [nextDens, if_pos hu']
      rw [ENNReal.ofReal_add (mul_nonneg hp₀ (hfZ.2.1 u))
        (integral_nonneg fun y => mul_nonneg (hg_nn y) (hfP.2.1 _)), hconv, mul_add]
    rw [lintegral_congr_ae hEq, lintegral_add_left hm_sZ]
  have hDensNeg : (∫⁻ u in Set.Iio (0 : ℝ), s.indicator 1 u * ENNReal.ofReal (nextDens fZ fN fP p₀ g u)) =
      (∫⁻ u in Set.Iio (0 : ℝ), s.indicator 1 u * ENNReal.ofReal (p₀ * fZ u)) +
      (∫⁻ u in Set.Iio (0 : ℝ), s.indicator 1 u * ∫⁻ y in Set.Iio (0 : ℝ), ENNReal.ofReal (g y * fN (u - y))) := by
    have hEq : ∀ᵐ u ∂(volume.restrict (Set.Iio (0 : ℝ))),
        s.indicator (1 : ℝ → ENNReal) u * ENNReal.ofReal (nextDens fZ fN fP p₀ g u) =
          s.indicator 1 u * ENNReal.ofReal (p₀ * fZ u) +
          s.indicator 1 u * ∫⁻ y in Set.Iio (0 : ℝ), ENNReal.ofReal (g y * fN (u - y)) := by
      filter_upwards [ae_restrict_mem measurableSet_Iio,
        ae_ofReal_convN_eq hfN hg_m hg_nn hg_int] with u hu hconv
      have hu' : u < 0 := hu
      have hnot : ¬ (0 < u) := not_lt.mpr hu'.le
      simp only [nextDens, if_neg hnot, if_pos hu']
      rw [ENNReal.ofReal_add (mul_nonneg hp₀ (hfZ.2.1 u))
        (integral_nonneg fun y => mul_nonneg (hg_nn y) (hfN.2.1 _)), hconv, mul_add]
    rw [lintegral_congr_ae hEq, lintegral_add_left hm_sZ]
  rw [hAtom, hDensPos, hDensNeg]
  ac_rfl

/-! ### Section 2: Part 1 — Decomposition, Taboo Conservation, and Renewal Factorization -/

private lemma walk_step_props {fZ fN fP : ℝ → ℝ} (hfZ : IsDensity fZ)
    (hfN : IsDensity fN) (hfP : IsDensity fP) (n : ℕ) :
    0 ≤ atomMass fZ fN fP n ∧
    Measurable (walkDens fZ fN fP n) ∧
    (∀ x, 0 ≤ walkDens fZ fN fP n x) ∧
    Integrable (walkDens fZ fN fP n) volume ∧
    atomMass fZ fN fP n + (∫ x, walkDens fZ fN fP n x) = 1 ∧
    walkLaw fZ fN fP n =
      ENNReal.ofReal (atomMass fZ fN fP n) • Measure.dirac 0 +
        densMeasure (walkDens fZ fN fP n) := by
  induction n with
  | zero =>
    refine ⟨by simp [atomMass, walkPair], measurable_const, fun _ => le_rfl, integrable_zero _ _ _,
      by simp [atomMass, walkDens, walkPair], ?_⟩
    simp [walkLaw, atomMass, walkDens, walkPair, densMeasure]
  | succ n ih =>
    rcases ih with ⟨hp, hm, hnn, hint, hmass, hlaw⟩
    have hatom : atomMass fZ fN fP (n + 1) = nextAtom fN fP (walkDens fZ fN fP n) := rfl
    have hdens : walkDens fZ fN fP (n + 1) =
        nextDens fZ fN fP (atomMass fZ fN fP n) (walkDens fZ fN fP n) := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hatom]; exact nextAtom_nonneg hfN hfP hnn
    · rw [hdens]; exact measurable_nextDens hfZ hfN hfP _ hm
    · intro x; rw [hdens]; exact nextDens_nonneg hfZ hfN hfP hp hnn x
    · rw [hdens]; exact integrable_nextDens hfZ hfN hfP hp hm hnn hint
    · rw [hatom, hdens, nextAtom_add_integral_nextDens hfZ hfN hfP hp hm hnn hint, hmass]
    · rw [walkLaw, hlaw, hatom, hdens]
      exact stickyStep_decomp hfZ hfN hfP hp hm hnn hint

private lemma tabooDens_succ_eq_nextDens (fZ fN fP : ℝ → ℝ) (k : ℕ) :
    tabooDens fZ fN fP (k + 1) = nextDens fZ fN fP 0 (tabooDens fZ fN fP k) := by
  ext x
  simp [tabooDens, nextDens]

private lemma tabooDens_zero_ae (fZ fN fP : ℝ → ℝ) :
    ∀ᵐ x : ℝ ∂volume, tabooDens fZ fN fP 0 x = fZ x := by
  have hmem : ∀ᵐ x : ℝ ∂volume, x ∉ ({(0 : ℝ)} : Set ℝ) := by
    rw [ae_iff]; simp
  filter_upwards [hmem] with x hx
  have hx0 : x ≠ 0 := by simpa using hx
  simp [tabooDens, hx0]

private lemma tabooDens_props {fZ fN fP : ℝ → ℝ} (hfZ : IsDensity fZ)
    (hfN : IsDensity fN) (hfP : IsDensity fP) (k : ℕ) :
    Measurable (tabooDens fZ fN fP k) ∧
    (∀ x, 0 ≤ tabooDens fZ fN fP k x) ∧
    Integrable (tabooDens fZ fN fP k) volume := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · unfold tabooDens
      exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const hfZ.1
    · intro x; unfold tabooDens; split_ifs; exact le_rfl; exact hfZ.2.1 x
    · exact hfZ.2.2.1.congr ((tabooDens_zero_ae fZ fN fP).mono fun _ h => h.symm)
  | succ k ih =>
    rw [tabooDens_succ_eq_nextDens]
    exact ⟨measurable_nextDens hfZ hfN hfP 0 ih.1,
      nextDens_nonneg hfZ hfN hfP le_rfl ih.2.1,
      integrable_nextDens hfZ hfN hfP le_rfl ih.1 ih.2.1 ih.2.2⟩

private lemma integral_tabooDens_zero {fZ fN fP : ℝ → ℝ} (hfZ : IsDensity fZ) :
    (∫ x, tabooDens fZ fN fP 0 x) = 1 := by
  rw [integral_congr_ae (tabooDens_zero_ae fZ fN fP), hfZ.2.2.2]

private lemma retProb_nonneg {fZ fN fP : ℝ → ℝ} (hfZ : IsDensity fZ)
    (hfN : IsDensity fN) (hfP : IsDensity fP) (k : ℕ) :
    0 ≤ retProb fZ fN fP k := by
  match k with
  | 0 => exact le_rfl
  | 1 => exact le_rfl
  | k + 2 => exact nextAtom_nonneg hfN hfP (tabooDens_props hfZ hfN hfP k).2.1

private lemma taboo_mass_step {fZ fN fP : ℝ → ℝ} (hfZ : IsDensity fZ)
    (hfN : IsDensity fN) (hfP : IsDensity fP) (k : ℕ) :
    retProb fZ fN fP (k + 2) + (∫ x, tabooDens fZ fN fP (k + 1) x) =
      ∫ x, tabooDens fZ fN fP k x := by
  have hp := tabooDens_props hfZ hfN hfP k
  have h := nextAtom_add_integral_nextDens hfZ hfN hfP le_rfl hp.1 hp.2.1 hp.2.2
  rw [← tabooDens_succ_eq_nextDens, zero_add] at h
  exact h

private lemma taboo_mass_telescope {fZ fN fP : ℝ → ℝ} (hfZ : IsDensity fZ)
    (hfN : IsDensity fN) (hfP : IsDensity fP) (k : ℕ) :
    (∫ x, tabooDens fZ fN fP k x) + ∑ j ∈ Finset.range (k + 2), retProb fZ fN fP j = 1 := by
  induction k with
  | zero =>
    simp [Finset.sum_range_succ, retProb, integral_tabooDens_zero hfZ]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hstep := taboo_mass_step hfZ hfN hfP k
    linarith

private lemma summable_retProb {fZ fN fP : ℝ → ℝ} (hfZ : IsDensity fZ)
    (hfN : IsDensity fN) (hfP : IsDensity fP) :
    Summable (retProb fZ fN fP) := by
  refine summable_of_sum_range_le (fun j => retProb_nonneg hfZ hfN hfP j) (c := 1) fun n => ?_
  match n with
  | 0 => simp
  | 1 => simp [retProb]
  | k + 2 =>
    have ht := taboo_mass_telescope hfZ hfN hfP k
    have hnn : 0 ≤ ∫ x, tabooDens fZ fN fP k x :=
      integral_nonneg (tabooDens_props hfZ hfN hfP k).2.1
    linarith

private lemma integral_tabooDens_eq_tsum_tail {fZ fN fP : ℝ → ℝ} (hfZ : IsDensity fZ)
    (hfN : IsDensity fN) (hfP : IsDensity fP)
    (hsum1 : (∑' k : ℕ, retProb fZ fN fP k) = 1) (k : ℕ) :
    (∫ x, tabooDens fZ fN fP k x) = ∑' j : ℕ, retProb fZ fN fP (j + k + 2) := by
  have hs := summable_retProb hfZ hfN hfP
  have hsplit := hs.sum_add_tsum_nat_add (k + 2)
  rw [hsum1] at hsplit
  have ht := taboo_mass_telescope hfZ hfN hfP k
  have heq : (∑' j : ℕ, retProb fZ fN fP (j + (k + 2))) =
      ∑' j : ℕ, retProb fZ fN fP (j + k + 2) := by
    refine tsum_congr fun j => ?_
    rw [add_assoc]
  rw [heq] at hsplit
  linarith

private lemma renewal_factorization_succ {fZ fN fP : ℝ → ℝ} (hfZ : IsDensity fZ)
    (hfN : IsDensity fN) (hfP : IsDensity fP) (m : ℕ) :
    atomMass fZ fN fP (m + 1) =
      ∑ k ∈ Finset.Icc 1 (m + 1), retProb fZ fN fP k * atomMass fZ fN fP (m + 1 - k) ∧
    ∀ᵐ x ∂volume, walkDens fZ fN fP (m + 1) x =
      ∑ k ∈ Finset.range (m + 1), atomMass fZ fN fP (m - k) * tabooDens fZ fN fP k x := by
  induction m with
  | zero =>
    constructor
    · change atomMass fZ fN fP 1 =
        ∑ k ∈ Finset.Icc 1 1, retProb fZ fN fP k * atomMass fZ fN fP (1 - k)
      rw [Finset.Icc_self, Finset.sum_singleton]
      have hL : atomMass fZ fN fP 1 = 0 := by
        change (∫ y in Set.Ioi (0 : ℝ), (0 : ℝ) * ∫ u in Set.Iic (-y), fP u) +
          (∫ y in Set.Iio (0 : ℝ), (0 : ℝ) * ∫ u in Set.Ici (-y), fN u) = 0
        simp
      have hR : retProb fZ fN fP 1 = 0 := rfl
      rw [hL, hR, zero_mul]
    · refine ae_of_all _ fun x => ?_
      change walkDens fZ fN fP 1 x =
        ∑ k ∈ Finset.range 1, atomMass fZ fN fP (0 - k) * tabooDens fZ fN fP k x
      rw [Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
      have ha0 : atomMass fZ fN fP 0 = 1 := rfl
      rw [ha0, one_mul]
      change (if 0 < x then (1 : ℝ) * fZ x + ∫ y in Set.Ioi (0 : ℝ), (0 : ℝ) * fP (x - y)
        else if x < 0 then (1 : ℝ) * fZ x + ∫ y in Set.Iio (0 : ℝ), (0 : ℝ) * fN (x - y)
        else 0) = if x = 0 then 0 else fZ x
      rcases lt_trichotomy x 0 with hlt | heq | hgt
      · have hnot : ¬ (0 < x) := not_lt.mpr hlt.le
        simp [hlt, hnot, hlt.ne]
      · subst heq; simp
      · simp [hgt, hgt.ne']
  | succ m ih =>
    rcases ih with ⟨_, hdens_ae⟩
    constructor
    · have hP : (∫ y in Set.Ioi (0 : ℝ), walkDens fZ fN fP (m + 1) y * ∫ u in Set.Iic (-y), fP u) =
          ∑ k ∈ Finset.range (m + 1),
            atomMass fZ fN fP (m - k) *
              ∫ y in Set.Ioi (0 : ℝ), tabooDens fZ fN fP k y * ∫ u in Set.Iic (-y), fP u := by
        have hEq : ∀ᵐ y ∂(volume.restrict (Set.Ioi (0 : ℝ))),
            walkDens fZ fN fP (m + 1) y * (∫ u in Set.Iic (-y), fP u) =
              ∑ k ∈ Finset.range (m + 1),
                atomMass fZ fN fP (m - k) * (tabooDens fZ fN fP k y * ∫ u in Set.Iic (-y), fP u) := by
          filter_upwards [ae_restrict_of_ae hdens_ae] with y hy
          rw [hy, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [integral_congr_ae hEq, integral_finsetSum]
        · refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
        · intro k _
          have hp := tabooDens_props hfZ hfN hfP k
          exact (integrableOn_absP hfP hp.1 hp.2.1 hp.2.2).const_mul _
      have hN : (∫ y in Set.Iio (0 : ℝ), walkDens fZ fN fP (m + 1) y * ∫ u in Set.Ici (-y), fN u) =
          ∑ k ∈ Finset.range (m + 1),
            atomMass fZ fN fP (m - k) *
              ∫ y in Set.Iio (0 : ℝ), tabooDens fZ fN fP k y * ∫ u in Set.Ici (-y), fN u := by
        have hEq : ∀ᵐ y ∂(volume.restrict (Set.Iio (0 : ℝ))),
            walkDens fZ fN fP (m + 1) y * (∫ u in Set.Ici (-y), fN u) =
              ∑ k ∈ Finset.range (m + 1),
                atomMass fZ fN fP (m - k) * (tabooDens fZ fN fP k y * ∫ u in Set.Ici (-y), fN u) := by
          filter_upwards [ae_restrict_of_ae hdens_ae] with y hy
          rw [hy, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [integral_congr_ae hEq, integral_finsetSum]
        · refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
        · intro k _
          have hp := tabooDens_props hfZ hfN hfP k
          exact (integrableOn_absN hfN hp.1 hp.2.1 hp.2.2).const_mul _
      have hL : atomMass fZ fN fP (m + 2) =
          ∑ k ∈ Finset.range (m + 1),
            retProb fZ fN fP (k + 2) * atomMass fZ fN fP (m - k) := by
        change (∫ y in Set.Ioi (0 : ℝ), walkDens fZ fN fP (m + 1) y * ∫ u in Set.Iic (-y), fP u) +
          (∫ y in Set.Iio (0 : ℝ), walkDens fZ fN fP (m + 1) y * ∫ u in Set.Ici (-y), fN u) = _
        rw [hP, hN, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold retProb
        ring
      rw [hL]
      have hIcc : Finset.Icc 1 (m + 2) = insert 1 (Finset.Icc 2 (m + 2)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), retProb, zero_mul, zero_add]
      refine Finset.sum_bij (fun k _ => k + 2) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
      · intro k₁ _ k₂ _ h; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj
        exact ⟨j - 2, by simp only [Finset.mem_range]; omega, by omega⟩
      · intro k _; congr 2; omega
    · refine ae_of_ae_Ioi_Iio ?_ ?_
      · have hall : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
            ∀ k : ℕ, IntegrableOn (fun y => tabooDens fZ fN fP k y * fP (x - y))
              (Set.Ioi (0 : ℝ)) volume :=
          ae_all_iff.mpr fun k => by
            have hp := tabooDens_props hfZ hfN hfP k
            exact ae_integrableOn_convP hfP hp.1 hp.2.1 hp.2.2
        filter_upwards [ae_restrict_mem measurableSet_Ioi, hall] with x hx hint_all
        have hx' : 0 < x := hx
        have hconv : (∫ y in Set.Ioi (0 : ℝ), walkDens fZ fN fP (m + 1) y * fP (x - y)) =
            ∑ k ∈ Finset.range (m + 1),
              atomMass fZ fN fP (m - k) * tabooDens fZ fN fP (k + 1) x := by
          have hEq : ∀ᵐ y ∂(volume.restrict (Set.Ioi (0 : ℝ))),
              walkDens fZ fN fP (m + 1) y * fP (x - y) =
                ∑ k ∈ Finset.range (m + 1),
                  atomMass fZ fN fP (m - k) * (tabooDens fZ fN fP k y * fP (x - y)) := by
            filter_upwards [ae_restrict_of_ae hdens_ae] with y hy
            rw [hy, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [integral_congr_ae hEq, integral_finsetSum]
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [integral_const_mul]
            simp [tabooDens, hx']
          · intro k _; exact (hint_all k).const_mul _
        change (if 0 < x then atomMass fZ fN fP (m + 1) * fZ x +
            ∫ y in Set.Ioi (0 : ℝ), walkDens fZ fN fP (m + 1) y * fP (x - y)
          else if x < 0 then atomMass fZ fN fP (m + 1) * fZ x +
            ∫ y in Set.Iio (0 : ℝ), walkDens fZ fN fP (m + 1) y * fN (x - y)
          else 0) = _
        rw [if_pos hx', hconv]
        symm
        rw [Finset.sum_range_succ']
        have h0 : tabooDens fZ fN fP 0 x = fZ x := by simp [tabooDens, hx'.ne']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, h0, add_comm]
      · have hall : ∀ᵐ x ∂(volume.restrict (Set.Iio (0 : ℝ))),
            ∀ k : ℕ, IntegrableOn (fun y => tabooDens fZ fN fP k y * fN (x - y))
              (Set.Iio (0 : ℝ)) volume :=
          ae_all_iff.mpr fun k => by
            have hp := tabooDens_props hfZ hfN hfP k
            exact ae_integrableOn_convN hfN hp.1 hp.2.1 hp.2.2
        filter_upwards [ae_restrict_mem measurableSet_Iio, hall] with x hx hint_all
        have hx' : x < 0 := hx
        have hnot : ¬ (0 < x) := not_lt.mpr hx'.le
        have hconv : (∫ y in Set.Iio (0 : ℝ), walkDens fZ fN fP (m + 1) y * fN (x - y)) =
            ∑ k ∈ Finset.range (m + 1),
              atomMass fZ fN fP (m - k) * tabooDens fZ fN fP (k + 1) x := by
          have hEq : ∀ᵐ y ∂(volume.restrict (Set.Iio (0 : ℝ))),
              walkDens fZ fN fP (m + 1) y * fN (x - y) =
                ∑ k ∈ Finset.range (m + 1),
                  atomMass fZ fN fP (m - k) * (tabooDens fZ fN fP k y * fN (x - y)) := by
            filter_upwards [ae_restrict_of_ae hdens_ae] with y hy
            rw [hy, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [integral_congr_ae hEq, integral_finsetSum]
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [integral_const_mul]
            simp [tabooDens, hnot, hx']
          · intro k _; exact (hint_all k).const_mul _
        change (if 0 < x then atomMass fZ fN fP (m + 1) * fZ x +
            ∫ y in Set.Ioi (0 : ℝ), walkDens fZ fN fP (m + 1) y * fP (x - y)
          else if x < 0 then atomMass fZ fN fP (m + 1) * fZ x +
            ∫ y in Set.Iio (0 : ℝ), walkDens fZ fN fP (m + 1) y * fN (x - y)
          else 0) = _
        rw [if_neg hnot, if_pos hx', hconv]
        symm
        rw [Finset.sum_range_succ']
        have h0 : tabooDens fZ fN fP 0 x = fZ x := by simp [tabooDens, hx'.ne]
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, h0, add_comm]

private lemma part1_full (fZ fN fP : ℝ → ℝ) (hfZ : IsDensity fZ)
    (hfN : IsDensity fN) (hfP : IsDensity fP) :
    (∀ n : ℕ,
      0 ≤ atomMass fZ fN fP n ∧
      (∀ x, 0 ≤ walkDens fZ fN fP n x) ∧
      Integrable (walkDens fZ fN fP n) volume ∧
      atomMass fZ fN fP n + (∫ x, walkDens fZ fN fP n x) = 1 ∧
      walkLaw fZ fN fP n =
        ENNReal.ofReal (atomMass fZ fN fP n) • Measure.dirac 0 +
          densMeasure (walkDens fZ fN fP n)) ∧
    (∀ n : ℕ, 1 ≤ n →
      atomMass fZ fN fP n =
        ∑ k ∈ Finset.Icc 1 n, retProb fZ fN fP k * atomMass fZ fN fP (n - k) ∧
      ∀ᵐ x ∂volume, walkDens fZ fN fP n x =
        ∑ k ∈ Finset.range n,
          atomMass fZ fN fP (n - 1 - k) * tabooDens fZ fN fP k x) := by
  refine ⟨fun n => ?_, fun n hn => ?_⟩
  · rcases walk_step_props hfZ hfN hfP n with ⟨h1, _, h3, h4, h5, h6⟩
    exact ⟨h1, h3, h4, h5, h6⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simpa [Nat.succ_sub_one] using renewal_factorization_succ hfZ hfN hfP m

/-! ### Section 3: Part 2 — Invariant Measure, Erdos-Feller-Pollard, and L^1 Convergence -/

private lemma ennreal_tsum_eq_zero_add (f : ℕ → ENNReal) :
    (∑' n : ℕ, f n) = f 0 + ∑' n : ℕ, f (n + 1) := by
  rw [ENNReal.tsum_eq_add_tsum_ite 0]
  congr 1
  refine tsum_eq_tsum_of_ne_zero_bij (fun n => n.1 + 1) ?_ ?_ ?_
  · intro a b h; exact Subtype.ext (Nat.succ.inj h)
  · intro m hm
    simp only [Function.mem_support, ne_eq] at hm
    rcases m with _ | k
    · simp at hm
    · exact ⟨⟨k, by simp only [Function.mem_support, ne_eq]; simpa using hm⟩, rfl⟩
  · intro n; simp

private lemma ennreal_sum_add_tsum_nat_add (k : ℕ) (f : ℕ → ENNReal) :
    (∑ i ∈ Finset.range k, f i) + (∑' i : ℕ, f (i + k)) = ∑' i : ℕ, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_assoc, ← ih]
    congr 1
    have h := ennreal_tsum_eq_zero_add (fun i => f (i + k))
    have hshift : (∑' i : ℕ, f (i + (k + 1))) = ∑' i : ℕ, f (i + 1 + k) := by
      refine tsum_congr fun i => by congr 1; omega
    rw [hshift]
    simpa [Nat.zero_add] using h.symm

private lemma ennreal_tsum_tail_eq (a : ℕ → ENNReal) :
    (∑' k : ℕ, ∑' j : ℕ, a (j + k)) = ∑' m : ℕ, ((m + 1 : ℕ) : ENNReal) * a m := by
  have h1 : ∀ m : ℕ, ((m + 1 : ℕ) : ENNReal) * a m =
      ∑' k : ℕ, if k ≤ m then a m else 0 := by
    intro m
    rw [tsum_eq_sum (s := Finset.range (m + 1))]
    · have hsum : (∑ k ∈ Finset.range (m + 1), if k ≤ m then a m else 0) =
          ∑ _k ∈ Finset.range (m + 1), a m := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      rw [if_neg (by omega)]
  have h2 : ∀ k : ℕ, (∑' m : ℕ, if k ≤ m then a m else 0) = ∑' j : ℕ, a (j + k) := by
    intro k
    rw [← ennreal_sum_add_tsum_nat_add k]
    have hzero : (∑ m ∈ Finset.range k, if k ≤ m then a m else 0) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_range] at hm
      rw [if_neg (by omega)]
    rw [hzero, zero_add]
    refine tsum_congr fun j => ?_
    rw [if_pos (Nat.le_add_left k j)]
  calc
    (∑' k : ℕ, ∑' j : ℕ, a (j + k))
      = ∑' k : ℕ, ∑' m : ℕ, if k ≤ m then a m else 0 := tsum_congr fun k => (h2 k).symm
    _ = ∑' m : ℕ, ∑' k : ℕ, if k ≤ m then a m else 0 := ENNReal.tsum_comm
    _ = ∑' m : ℕ, ((m + 1 : ℕ) : ENNReal) * a m := tsum_congr fun m => (h1 m).symm

private lemma tsum_retProb_shift2 {fZ fN fP : ℝ → ℝ} (hfZ : IsDensity fZ)
    (hfN : IsDensity fN) (hfP : IsDensity fP)
    (hsum1 : (∑' k : ℕ, retProb fZ fN fP k) = 1) :
    Summable (fun m : ℕ => retProb fZ fN fP (m + 2)) ∧
    (∑' m : ℕ, retProb fZ fN fP (m + 2)) = 1 := by
  have hret_sum := summable_retProb hfZ hfN hfP
  have hs : Summable (fun m : ℕ => retProb fZ fN fP (m + 2)) :=
    hret_sum.comp_injective (add_left_injective 2)
  have heq := hret_sum.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, hsum1] at heq
  have h0 : retProb fZ fN fP 0 = 0 := rfl
  have h1 : retProb fZ fN fP 1 = 0 := rfl
  rw [h0, h1, zero_add, zero_add, zero_add] at heq
  exact ⟨hs, heq⟩

private lemma tsum_integral_tabooDens {fZ fN fP : ℝ → ℝ} (hfZ : IsDensity fZ)
    (hfN : IsDensity fN) (hfP : IsDensity fP)
    (hsum1 : (∑' k : ℕ, retProb fZ fN fP k) = 1)
    (hfin : Summable (fun k : ℕ => (k : ℝ) * retProb fZ fN fP k)) :
    let μRet : ℝ := ∑' k : ℕ, (k : ℝ) * retProb fZ fN fP k
    2 ≤ μRet ∧
    Summable (fun k : ℕ => ∫ x, tabooDens fZ fN fP k x) ∧
    (∑' k : ℕ, ∫ x, tabooDens fZ fN fP k x) = μRet - 1 := by
  intro μRet
  have hret_nn := retProb_nonneg hfZ hfN hfP
  have hret_sum := summable_retProb hfZ hfN hfP
  have h2le : 2 ≤ μRet := by
    have hpt : ∀ k : ℕ, 2 * retProb fZ fN fP k ≤ (k : ℝ) * retProb fZ fN fP k := by
      intro k
      match k with
      | 0 => simp [retProb]
      | 1 => simp [retProb]
      | k + 2 =>
        have hle : (2 : ℝ) ≤ (k + 2 : ℕ) := by norm_cast; omega
        exact mul_le_mul_of_nonneg_right hle (hret_nn (k + 2))
    calc
      (2 : ℝ) = 2 * (∑' k : ℕ, retProb fZ fN fP k) := by rw [hsum1, mul_one]
      _ = ∑' k : ℕ, 2 * retProb fZ fN fP k := (tsum_mul_left).symm
      _ ≤ ∑' k : ℕ, (k : ℝ) * retProb fZ fN fP k :=
        (hret_sum.mul_left 2).tsum_le_tsum hpt hfin
  have hshift_ret := tsum_retProb_shift2 hfZ hfN hfP hsum1
  have hshift_kret : Summable (fun m : ℕ => ((m + 2 : ℕ) : ℝ) * retProb fZ fN fP (m + 2)) ∧
      (∑' m : ℕ, ((m + 2 : ℕ) : ℝ) * retProb fZ fN fP (m + 2)) = μRet := by
    have hs : Summable (fun m : ℕ => ((m + 2 : ℕ) : ℝ) * retProb fZ fN fP (m + 2)) :=
      hfin.comp_injective (add_left_injective 2)
    have heq := hfin.sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at heq
    have h0 : retProb fZ fN fP 0 = 0 := rfl
    have h1 : retProb fZ fN fP 1 = 0 := rfl
    rw [h0, h1] at heq
    simp only [mul_zero, add_zero, zero_add] at heq
    exact ⟨hs, heq⟩
  have hshift_m1 : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * retProb fZ fN fP (m + 2)) ∧
      (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * retProb fZ fN fP (m + 2)) = μRet - 1 := by
    have hfun : (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * retProb fZ fN fP (m + 2)) =
        fun m => ((m + 2 : ℕ) : ℝ) * retProb fZ fN fP (m + 2) - retProb fZ fN fP (m + 2) := by
      ext m; push_cast; ring
    rw [hfun]
    exact ⟨hshift_kret.1.sub hshift_ret.1,
      by rw [hshift_kret.1.tsum_sub hshift_ret.1, hshift_kret.2, hshift_ret.2]⟩
  have henn : (∑' k : ℕ, ENNReal.ofReal (∫ x, tabooDens fZ fN fP k x)) =
      ENNReal.ofReal (μRet - 1) := by
    have htail : ∀ k : ℕ, ENNReal.ofReal (∫ x, tabooDens fZ fN fP k x) =
        ∑' j : ℕ, ENNReal.ofReal (retProb fZ fN fP (j + k + 2)) := by
      intro k
      rw [integral_tabooDens_eq_tsum_tail hfZ hfN hfP hsum1 k]
      have hsj : Summable (fun j : ℕ => retProb fZ fN fP (j + k + 2)) :=
        (hret_sum.comp_injective (add_left_injective (k + 2))).congr fun j => by
          simp only [Function.comp_apply, add_assoc]
      exact ENNReal.ofReal_tsum_of_nonneg (fun j => hret_nn _) hsj
    simp_rw [htail]
    have hswap := ennreal_tsum_tail_eq (fun m => ENNReal.ofReal (retProb fZ fN fP (m + 2)))
    rw [hswap]
    rw [← hshift_m1.2, ENNReal.ofReal_tsum_of_nonneg
      (fun m => mul_nonneg (Nat.cast_nonneg _) (hret_nn _)) hshift_m1.1]
    refine tsum_congr fun m => ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hsum_int : Summable (fun k : ℕ => ∫ x, tabooDens fZ fN fP k x) := by
    have htr : Summable (fun k : ℕ => (ENNReal.ofReal (∫ x, tabooDens fZ fN fP k x)).toReal) :=
      ENNReal.summable_toReal (by rw [henn]; exact ENNReal.ofReal_ne_top)
    refine htr.congr fun k => ?_
    exact ENNReal.toReal_ofReal (integral_nonneg (tabooDens_props hfZ hfN hfP k).2.1)
  have hval : (∑' k : ℕ, ∫ x, tabooDens fZ fN fP k x) = μRet - 1 := by
    have hof := ENNReal.ofReal_tsum_of_nonneg
      (fun k => integral_nonneg (tabooDens_props hfZ hfN hfP k).2.1) hsum_int
    rw [← hof] at henn
    have hnn_sum : 0 ≤ ∑' k : ℕ, ∫ x, tabooDens fZ fN fP k x :=
      tsum_nonneg fun k => integral_nonneg (tabooDens_props hfZ hfN hfP k).2.1
    exact (ENNReal.ofReal_eq_ofReal_iff hnn_sum (by linarith)).mp henn
  exact ⟨h2le, hsum_int, hval⟩

private lemma part2_stationary {fZ fN fP : ℝ → ℝ} (hfZ : IsDensity fZ)
    (hfN : IsDensity fN) (hfP : IsDensity fP)
    (hsum1 : (∑' k : ℕ, retProb fZ fN fP k) = 1)
    (hfin : Summable (fun k : ℕ => (k : ℝ) * retProb fZ fN fP k)) :
    let μRet : ℝ := ∑' k : ℕ, (k : ℝ) * retProb fZ fN fP k
    let π₀ : ℝ := μRet⁻¹
    let πg : ℝ → ℝ := fun x => π₀ * ∑' k : ℕ, tabooDens fZ fN fP k x
    let π : Measure ℝ := ENNReal.ofReal π₀ • Measure.dirac 0 + densMeasure πg
    0 < π₀ ∧ Integrable πg volume ∧
    (∀ᵐ x ∂volume, Summable (fun k : ℕ => tabooDens fZ fN fP k x)) ∧
    nextAtom fN fP πg = π₀ ∧
    IsProbabilityMeasure π ∧ stickyStep fZ fN fP π = π := by
  intro μRet π₀ πg π
  obtain ⟨h2le, hsum_r, htsum_r⟩ := tsum_integral_tabooDens hfZ hfN hfP hsum1 hfin
  have hμ_pos : 0 < μRet := by linarith
  have hπ₀_pos : 0 < π₀ := inv_pos.mpr hμ_pos
  let gSumENN : ℝ → ENNReal := fun x => ∑' k : ℕ, ENNReal.ofReal (tabooDens fZ fN fP k x)
  have hm_gSumENN : Measurable gSumENN :=
    Measurable.tsum fun k => (tabooDens_props hfZ hfN hfP k).1.ennreal_ofReal
  have hlint_gSum : (∫⁻ x, gSumENN x) = ENNReal.ofReal (μRet - 1) := by
    dsimp [gSumENN]
    rw [lintegral_tsum fun k => (tabooDens_props hfZ hfN hfP k).1.ennreal_ofReal.aemeasurable]
    have hterm : ∀ k : ℕ, (∫⁻ x, ENNReal.ofReal (tabooDens fZ fN fP k x)) =
        ENNReal.ofReal (∫ x, tabooDens fZ fN fP k x) := by
      intro k
      have hp := tabooDens_props hfZ hfN hfP k
      simpa using lintegral_ofReal_set_eq hp.2.1 hp.2.2 Set.univ
    simp_rw [hterm]
    rw [← htsum_r, ENNReal.ofReal_tsum_of_nonneg
      (fun k => integral_nonneg (tabooDens_props hfZ hfN hfP k).2.1) hsum_r]
  have hae_lt_top : ∀ᵐ x : ℝ ∂volume, gSumENN x < ⊤ :=
    ae_lt_top hm_gSumENN (by rw [hlint_gSum]; exact ENNReal.ofReal_ne_top)
  have hae_summable : ∀ᵐ x : ℝ ∂volume, Summable (fun k : ℕ => tabooDens fZ fN fP k x) := by
    filter_upwards [hae_lt_top] with x hx
    have htr : Summable (fun k : ℕ => (ENNReal.ofReal (tabooDens fZ fN fP k x)).toReal) :=
      ENNReal.summable_toReal hx.ne
    exact htr.congr fun k => ENNReal.toReal_ofReal ((tabooDens_props hfZ hfN hfP k).2.1 x)
  let πg' : ℝ → ℝ := fun x => π₀ * (gSumENN x).toReal
  have hm_πg' : Measurable πg' := measurable_const.mul hm_gSumENN.ennreal_toReal
  have hnn_πg' : ∀ x, 0 ≤ πg' x := fun x => mul_nonneg hπ₀_pos.le ENNReal.toReal_nonneg
  have hae_ofReal_πg' : ∀ᵐ x : ℝ ∂volume,
      ENNReal.ofReal (πg' x) = ENNReal.ofReal π₀ * gSumENN x := by
    filter_upwards [hae_lt_top] with x hx
    dsimp [πg']
    rw [ENNReal.ofReal_mul hπ₀_pos.le, ENNReal.ofReal_toReal hx.ne]
  have hae_eq : ∀ᵐ x : ℝ ∂volume, πg' x = πg x := by
    filter_upwards [hae_lt_top, hae_summable] with x hx hsumx
    dsimp [πg', πg, gSumENN]
    congr 1
    have hof := ENNReal.ofReal_tsum_of_nonneg (fun k => (tabooDens_props hfZ hfN hfP k).2.1 x) hsumx
    have hnn_x : 0 ≤ ∑' k : ℕ, tabooDens fZ fN fP k x :=
      tsum_nonneg fun k => (tabooDens_props hfZ hfN hfP k).2.1 x
    rw [← hof, ENNReal.toReal_ofReal hnn_x]
  have hlint_πg' : (∫⁻ x, ENNReal.ofReal (πg' x)) = ENNReal.ofReal (π₀ * (μRet - 1)) := by
    rw [lintegral_congr_ae hae_ofReal_πg', lintegral_const_mul _ hm_gSumENN, hlint_gSum,
      ← ENNReal.ofReal_mul hπ₀_pos.le]
  have hint_πg' : Integrable πg' volume := by
    refine ⟨hm_πg'.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn_πg'), hlint_πg']
    exact ENNReal.ofReal_lt_top
  have hint_πg : Integrable πg volume := hint_πg'.congr hae_eq
  have hdens_eq : densMeasure πg = densMeasure πg' := by
    unfold densMeasure
    refine withDensity_congr_ae ?_
    filter_upwards [hae_eq] with x hx
    rw [hx]
  have hprob : IsProbabilityMeasure π := by
    constructor
    dsimp [π]
    rw [Measure.dirac_apply' 0 MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one, hdens_eq, densMeasure,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hlint_πg',
      ← ENNReal.ofReal_add hπ₀_pos.le (mul_nonneg hπ₀_pos.le (by linarith))]
    have h1 : π₀ + π₀ * (μRet - 1) = 1 := by
      dsimp [π₀]
      field_simp [hμ_pos.ne']
      ring
    rw [h1, ENNReal.ofReal_one]
  have hatom_eq : nextAtom fN fP πg' = π₀ := by
    have hof : ENNReal.ofReal (nextAtom fN fP πg') = ENNReal.ofReal π₀ := by
      unfold nextAtom
      rw [ENNReal.ofReal_add
        (integral_nonneg fun y => mul_nonneg (hnn_πg' y) (integral_nonneg fun u => hfP.2.1 u))
        (integral_nonneg fun y => mul_nonneg (hnn_πg' y) (integral_nonneg fun u => hfN.2.1 u))]
      rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_absP hfP hm_πg' hnn_πg' hint_πg')
        (ae_of_all _ fun y => mul_nonneg (hnn_πg' y) (integral_nonneg fun u => hfP.2.1 u)),
        ofReal_integral_eq_lintegral_ofReal (integrableOn_absN hfN hm_πg' hnn_πg' hint_πg')
        (ae_of_all _ fun y => mul_nonneg (hnn_πg' y) (integral_nonneg fun u => hfN.2.1 u))]
      have hP_eq : (∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (πg' y * ∫ u in Set.Iic (-y), fP u)) =
          ENNReal.ofReal π₀ * ∑' k : ℕ,
            ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (tabooDens fZ fN fP k y) *
              ∫⁻ u in Set.Iic (-y), ENNReal.ofReal (fP u) := by
        have h1 : ∀ᵐ y ∂(volume.restrict (Set.Ioi (0 : ℝ))),
            ENNReal.ofReal (πg' y * ∫ u in Set.Iic (-y), fP u) =
              ∑' k : ℕ, ENNReal.ofReal π₀ *
                (ENNReal.ofReal (tabooDens fZ fN fP k y) *
                  ∫⁻ u in Set.Iic (-y), ENNReal.ofReal (fP u)) := by
          filter_upwards [ae_restrict_of_ae hae_ofReal_πg'] with y hy
          rw [ENNReal.ofReal_mul (hnn_πg' y), hy, lintegral_ofReal_set_eq hfP.2.1 hfP.2.2.1]
          dsimp [gSumENN]
          rw [mul_assoc, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
        rw [lintegral_congr_ae h1]
        have hm_k : ∀ k : ℕ, AEMeasurable
            (fun y : ℝ => ENNReal.ofReal π₀ *
              (ENNReal.ofReal (tabooDens fZ fN fP k y) *
                ∫⁻ u in Set.Iic (-y), ENNReal.ofReal (fP u)))
            (volume.restrict (Set.Ioi (0 : ℝ))) := fun k =>
          (measurable_const.mul ((tabooDens_props hfZ hfN hfP k).1.ennreal_ofReal.mul
            (measurable_absP_enn hfP))).aemeasurable
        rw [lintegral_tsum hm_k, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun k => ?_
        have hm_inner : Measurable (fun y : ℝ => ENNReal.ofReal (tabooDens fZ fN fP k y) *
            ∫⁻ u in Set.Iic (-y), ENNReal.ofReal (fP u)) :=
          (tabooDens_props hfZ hfN hfP k).1.ennreal_ofReal.mul (measurable_absP_enn hfP)
        exact lintegral_const_mul _ hm_inner
      have hN_eq : (∫⁻ y in Set.Iio (0 : ℝ), ENNReal.ofReal (πg' y * ∫ u in Set.Ici (-y), fN u)) =
          ENNReal.ofReal π₀ * ∑' k : ℕ,
            ∫⁻ y in Set.Iio (0 : ℝ), ENNReal.ofReal (tabooDens fZ fN fP k y) *
              ∫⁻ u in Set.Ici (-y), ENNReal.ofReal (fN u) := by
        have h1 : ∀ᵐ y ∂(volume.restrict (Set.Iio (0 : ℝ))),
            ENNReal.ofReal (πg' y * ∫ u in Set.Ici (-y), fN u) =
              ∑' k : ℕ, ENNReal.ofReal π₀ *
                (ENNReal.ofReal (tabooDens fZ fN fP k y) *
                  ∫⁻ u in Set.Ici (-y), ENNReal.ofReal (fN u)) := by
          filter_upwards [ae_restrict_of_ae hae_ofReal_πg'] with y hy
          rw [ENNReal.ofReal_mul (hnn_πg' y), hy, lintegral_ofReal_set_eq hfN.2.1 hfN.2.2.1]
          dsimp [gSumENN]
          rw [mul_assoc, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
        rw [lintegral_congr_ae h1]
        have hm_k : ∀ k : ℕ, AEMeasurable
            (fun y : ℝ => ENNReal.ofReal π₀ *
              (ENNReal.ofReal (tabooDens fZ fN fP k y) *
                ∫⁻ u in Set.Ici (-y), ENNReal.ofReal (fN u)))
            (volume.restrict (Set.Iio (0 : ℝ))) := fun k =>
          (measurable_const.mul ((tabooDens_props hfZ hfN hfP k).1.ennreal_ofReal.mul
            (measurable_absN_enn hfN))).aemeasurable
        rw [lintegral_tsum hm_k, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun k => ?_
        have hm_inner : Measurable (fun y : ℝ => ENNReal.ofReal (tabooDens fZ fN fP k y) *
            ∫⁻ u in Set.Ici (-y), ENNReal.ofReal (fN u)) :=
          (tabooDens_props hfZ hfN hfP k).1.ennreal_ofReal.mul (measurable_absN_enn hfN)
        exact lintegral_const_mul _ hm_inner
      rw [hP_eq, hN_eq, ← mul_add, ← ENNReal.tsum_add]
      have hterm : ∀ k : ℕ,
          (∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (tabooDens fZ fN fP k y) *
            ∫⁻ u in Set.Iic (-y), ENNReal.ofReal (fP u)) +
          (∫⁻ y in Set.Iio (0 : ℝ), ENNReal.ofReal (tabooDens fZ fN fP k y) *
            ∫⁻ u in Set.Ici (-y), ENNReal.ofReal (fN u)) =
          ENNReal.ofReal (retProb fZ fN fP (k + 2)) := by
        intro k
        have hp := tabooDens_props hfZ hfN hfP k
        unfold retProb
        rw [ENNReal.ofReal_add
          (integral_nonneg fun y => mul_nonneg (hp.2.1 y) (integral_nonneg fun u => hfP.2.1 u))
          (integral_nonneg fun y => mul_nonneg (hp.2.1 y) (integral_nonneg fun u => hfN.2.1 u)),
          ofReal_integral_eq_lintegral_ofReal (integrableOn_absP hfP hp.1 hp.2.1 hp.2.2)
            (ae_of_all _ fun y => mul_nonneg (hp.2.1 y) (integral_nonneg fun u => hfP.2.1 u)),
          ofReal_integral_eq_lintegral_ofReal (integrableOn_absN hfN hp.1 hp.2.1 hp.2.2)
            (ae_of_all _ fun y => mul_nonneg (hp.2.1 y) (integral_nonneg fun u => hfN.2.1 u))]
        congr 1
        · refine lintegral_congr fun y => ?_
          rw [ENNReal.ofReal_mul (hp.2.1 y), lintegral_ofReal_set_eq hfP.2.1 hfP.2.2.1]
        · refine lintegral_congr fun y => ?_
          rw [ENNReal.ofReal_mul (hp.2.1 y), lintegral_ofReal_set_eq hfN.2.1 hfN.2.2.1]
      simp_rw [hterm]
      obtain ⟨hs2, hsum2⟩ := tsum_retProb_shift2 hfZ hfN hfP hsum1
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => retProb_nonneg hfZ hfN hfP (k + 2)) hs2,
        hsum2, ENNReal.ofReal_one, mul_one]
    exact (ENNReal.ofReal_eq_ofReal_iff (nextAtom_nonneg hfN hfP hnn_πg') hπ₀_pos.le).mp hof
  have hatom_πg : nextAtom fN fP πg = π₀ := by
    rw [← hatom_eq]
    unfold nextAtom
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hae_eq] with y hy
      rw [hy]
    · refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hae_eq] with y hy
      rw [hy]
  have hstat : stickyStep fZ fN fP π = π := by
    dsimp [π]
    rw [hdens_eq, stickyStep_decomp hfZ hfN hfP hπ₀_pos.le hm_πg' hnn_πg' hint_πg']
    have hnext_dens_ae : ∀ᵐ x : ℝ ∂volume,
        ENNReal.ofReal (nextDens fZ fN fP π₀ πg' x) = ENNReal.ofReal (πg' x) := by
      refine ae_of_ae_Ioi_Iio ?_ ?_
      · have hall : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
            ∀ k : ℕ, ENNReal.ofReal (∫ y in Set.Ioi (0 : ℝ), tabooDens fZ fN fP k y * fP (x - y)) =
              ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (tabooDens fZ fN fP k y * fP (x - y)) :=
          ae_all_iff.mpr fun k => by
            have hp := tabooDens_props hfZ hfN hfP k
            exact ae_ofReal_convP_eq hfP hp.1 hp.2.1 hp.2.2
        filter_upwards [ae_restrict_mem measurableSet_Ioi,
          ae_restrict_of_ae hae_ofReal_πg',
          ae_ofReal_convP_eq hfP hm_πg' hnn_πg' hint_πg', hall] with x hx hπx hconv hall_x
        have hx' : 0 < x := hx
        simp only [nextDens, if_pos hx']
        rw [ENNReal.ofReal_add (mul_nonneg hπ₀_pos.le (hfZ.2.1 x))
          (integral_nonneg fun y => mul_nonneg (hnn_πg' y) (hfP.2.1 _)),
          hconv, hπx, ENNReal.ofReal_mul hπ₀_pos.le]
        have hconv_eq : (∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (πg' y * fP (x - y))) =
            ENNReal.ofReal π₀ * ∑' k : ℕ, ENNReal.ofReal (tabooDens fZ fN fP (k + 1) x) := by
          have h1 : ∀ᵐ y ∂(volume.restrict (Set.Ioi (0 : ℝ))),
              ENNReal.ofReal (πg' y * fP (x - y)) =
                ∑' k : ℕ, ENNReal.ofReal π₀ * ENNReal.ofReal (tabooDens fZ fN fP k y * fP (x - y)) := by
            filter_upwards [ae_restrict_of_ae hae_ofReal_πg'] with y hy
            rw [ENNReal.ofReal_mul (hnn_πg' y), hy]
            dsimp [gSumENN]
            rw [mul_assoc, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
            refine tsum_congr fun k => ?_
            rw [ENNReal.ofReal_mul ((tabooDens_props hfZ hfN hfP k).2.1 y)]
          rw [lintegral_congr_ae h1]
          have hm_k : ∀ k : ℕ, AEMeasurable
              (fun y : ℝ => ENNReal.ofReal π₀ * ENNReal.ofReal (tabooDens fZ fN fP k y * fP (x - y)))
              (volume.restrict (Set.Ioi (0 : ℝ))) := fun k =>
            (measurable_const.mul (((tabooDens_props hfZ hfN hfP k).1.mul
              (hfP.1.comp (measurable_const.sub measurable_id))).ennreal_ofReal)).aemeasurable
          rw [lintegral_tsum hm_k, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun k => ?_
          have hm_in : Measurable (fun y : ℝ => ENNReal.ofReal (tabooDens fZ fN fP k y * fP (x - y))) :=
            ((tabooDens_props hfZ hfN hfP k).1.mul
              (hfP.1.comp (measurable_const.sub measurable_id))).ennreal_ofReal
          rw [lintegral_const_mul _ hm_in, ← hall_x k]
          simp [tabooDens, hx']
        rw [hconv_eq, ← mul_add]
        congr 1
        dsimp [gSumENN]
        rw [ennreal_tsum_eq_zero_add (fun k => ENNReal.ofReal (tabooDens fZ fN fP k x))]
        simp [tabooDens, hx'.ne']
      · have hall : ∀ᵐ x ∂(volume.restrict (Set.Iio (0 : ℝ))),
            ∀ k : ℕ, ENNReal.ofReal (∫ y in Set.Iio (0 : ℝ), tabooDens fZ fN fP k y * fN (x - y)) =
              ∫⁻ y in Set.Iio (0 : ℝ), ENNReal.ofReal (tabooDens fZ fN fP k y * fN (x - y)) :=
          ae_all_iff.mpr fun k => by
            have hp := tabooDens_props hfZ hfN hfP k
            exact ae_ofReal_convN_eq hfN hp.1 hp.2.1 hp.2.2
        filter_upwards [ae_restrict_mem measurableSet_Iio,
          ae_restrict_of_ae hae_ofReal_πg',
          ae_ofReal_convN_eq hfN hm_πg' hnn_πg' hint_πg', hall] with x hx hπx hconv hall_x
        have hx' : x < 0 := hx
        have hnot : ¬ (0 < x) := not_lt.mpr hx'.le
        simp only [nextDens, if_neg hnot, if_pos hx']
        rw [ENNReal.ofReal_add (mul_nonneg hπ₀_pos.le (hfZ.2.1 x))
          (integral_nonneg fun y => mul_nonneg (hnn_πg' y) (hfN.2.1 _)),
          hconv, hπx, ENNReal.ofReal_mul hπ₀_pos.le]
        have hconv_eq : (∫⁻ y in Set.Iio (0 : ℝ), ENNReal.ofReal (πg' y * fN (x - y))) =
            ENNReal.ofReal π₀ * ∑' k : ℕ, ENNReal.ofReal (tabooDens fZ fN fP (k + 1) x) := by
          have h1 : ∀ᵐ y ∂(volume.restrict (Set.Iio (0 : ℝ))),
              ENNReal.ofReal (πg' y * fN (x - y)) =
                ∑' k : ℕ, ENNReal.ofReal π₀ * ENNReal.ofReal (tabooDens fZ fN fP k y * fN (x - y)) := by
            filter_upwards [ae_restrict_of_ae hae_ofReal_πg'] with y hy
            rw [ENNReal.ofReal_mul (hnn_πg' y), hy]
            dsimp [gSumENN]
            rw [mul_assoc, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
            refine tsum_congr fun k => ?_
            rw [ENNReal.ofReal_mul ((tabooDens_props hfZ hfN hfP k).2.1 y)]
          rw [lintegral_congr_ae h1]
          have hm_k : ∀ k : ℕ, AEMeasurable
              (fun y : ℝ => ENNReal.ofReal π₀ * ENNReal.ofReal (tabooDens fZ fN fP k y * fN (x - y)))
              (volume.restrict (Set.Iio (0 : ℝ))) := fun k =>
            (measurable_const.mul (((tabooDens_props hfZ hfN hfP k).1.mul
              (hfN.1.comp (measurable_const.sub measurable_id))).ennreal_ofReal)).aemeasurable
          rw [lintegral_tsum hm_k, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun k => ?_
          have hm_in : Measurable (fun y : ℝ => ENNReal.ofReal (tabooDens fZ fN fP k y * fN (x - y))) :=
            ((tabooDens_props hfZ hfN hfP k).1.mul
              (hfN.1.comp (measurable_const.sub measurable_id))).ennreal_ofReal
          rw [lintegral_const_mul _ hm_in, ← hall_x k]
          simp [tabooDens, hnot, hx']
        rw [hconv_eq, ← mul_add]
        congr 1
        dsimp [gSumENN]
        rw [ennreal_tsum_eq_zero_add (fun k => ENNReal.ofReal (tabooDens fZ fN fP k x))]
        simp [tabooDens, hx'.ne]
    rw [hatom_eq]
    congr 1
    exact withDensity_congr_ae hnext_dens_ae
  exact ⟨hπ₀_pos, hint_πg, hae_summable, hatom_πg, hprob, hstat⟩

/-! #### Erdos-Feller-Pollard Discrete Renewal Theorem -/

private lemma reach_from_two_three {P : ℕ → Prop} (h0 : P 0)
    (h2 : ∀ s, P s → P (s + 2)) (h3 : ∀ s, P s → P (s + 3)) :
    ∀ d : ℕ, 2 ≤ d → P d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    match d with
    | 0 => omega
    | 1 => omega
    | 2 => exact h2 0 h0
    | 3 => exact h3 0 h0
    | d + 4 => exact h2 (d + 2) (ih (d + 2) (by omega) (by omega))

private lemma exists_subseq_tendsto_limsup {u : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n) (h1 : ∀ n, u n ≤ 1) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ Tendsto (fun t => u (m t)) atTop (nhds (limsup u atTop)) := by
  set L := limsup u atTop
  have hbdd : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of ⟨1, h1⟩
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop u := isCoboundedUnder_le_of_le atTop h0
  have hfreq : ∀ (M : ℕ) (ε : ℝ), 0 < ε → ∃ n : ℕ, M ≤ n ∧ L - ε < u n := by
    intro M ε hε
    have hf := frequently_lt_of_lt_limsup hcobdd (b := L - ε) (by linarith)
    rw [Filter.frequently_atTop] at hf
    exact hf M
  have hbuild : ∀ t : ℕ, {n : ℕ // t ≤ n ∧ L - 1 / ((t : ℝ) + 1) < u n} := fun t =>
    let h := hfreq t (1 / ((t : ℝ) + 1)) (by positivity)
    ⟨Classical.choose h, Classical.choose_spec h⟩
  let m : ℕ → ℕ := fun t => (hbuild t).1
  refine ⟨m, ?_, ?_⟩
  · refine tendsto_atTop_atTop.mpr fun N => ⟨N, fun t ht => le_trans ht (hbuild t).2.1⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hev : ∀ᶠ n : ℕ in atTop, u n < L + ε := eventually_lt_of_limsup_lt (by linarith) hbdd
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N₁, hN₁⟩ := hev
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / ε)
    refine ⟨max N₁ N₂, fun t ht => ?_⟩
    have ht1 : N₁ ≤ m t := le_trans (le_trans (le_max_left _ _) ht) (hbuild t).2.1
    have ht2 : (N₂ : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) ht
    have hupper : u (m t) < L + ε := hN₁ (m t) ht1
    have h1t : 1 / ((t : ℝ) + 1) < ε := by
      have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have hinv : 1 / ε < (t : ℝ) + 1 := by linarith
      rwa [div_lt_iff₀ hε, mul_comm] at hinv
    have hlower : L - ε < u (m t) := lt_trans (by linarith) (hbuild t).2.2
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

private lemma exists_subseq_tendsto_liminf {u : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n) (h1 : ∀ n, u n ≤ 1) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ Tendsto (fun t => u (m t)) atTop (nhds (liminf u atTop)) := by
  set l := liminf u atTop
  have hbdd : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of ⟨0, h0⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop u := isCoboundedUnder_ge_of_le atTop h1
  have hfreq : ∀ (M : ℕ) (ε : ℝ), 0 < ε → ∃ n : ℕ, M ≤ n ∧ u n < l + ε := by
    intro M ε hε
    have hf := frequently_lt_of_liminf_lt hcobdd (b := l + ε) (by linarith)
    rw [Filter.frequently_atTop] at hf
    exact hf M
  have hbuild : ∀ t : ℕ, {n : ℕ // t ≤ n ∧ u n < l + 1 / ((t : ℝ) + 1)} := fun t =>
    let h := hfreq t (1 / ((t : ℝ) + 1)) (by positivity)
    ⟨Classical.choose h, Classical.choose_spec h⟩
  let m : ℕ → ℕ := fun t => (hbuild t).1
  refine ⟨m, ?_, ?_⟩
  · refine tendsto_atTop_atTop.mpr fun N => ⟨N, fun t ht => le_trans ht (hbuild t).2.1⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hev : ∀ᶠ n : ℕ in atTop, l - ε < u n := eventually_lt_of_lt_liminf (by linarith) hbdd
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N₁, hN₁⟩ := hev
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / ε)
    refine ⟨max N₁ N₂, fun t ht => ?_⟩
    have ht1 : N₁ ≤ m t := le_trans (le_trans (le_max_left _ _) ht) (hbuild t).2.1
    have ht2 : (N₂ : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) ht
    have hlower : l - ε < u (m t) := hN₁ (m t) ht1
    have h1t : 1 / ((t : ℝ) + 1) < ε := by
      have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have hinv : 1 / ε < (t : ℝ) + 1 := by linarith
      rwa [div_lt_iff₀ hε, mul_comm] at hinv
    have hupper : u (m t) < l + ε := lt_trans (hbuild t).2.2 (by linarith)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

private lemma erdos_feller_pollard {u f r : ℕ → ℝ} {μ : ℝ}
    (hu0 : ∀ n, 0 ≤ u n) (hu1 : ∀ n, u n ≤ 1)
    (hf0 : ∀ k, 0 ≤ f k) (hf_zero : f 0 = 0)
    (hf_sum : Summable f) (hf_one : (∑' k, f k) = 1)
    (hf2 : 0 < f 2) (hf3 : 0 < f 3)
    (hr0 : ∀ k, 0 ≤ r k) (hr_sum : Summable r) (hμ_eq : 1 + (∑' k, r k) = μ)
    (hren : ∀ n, 1 ≤ n → u n = ∑ k ∈ Finset.Icc 1 n, f k * u (n - k))
    (hcons : ∀ n, u n + ∑ k ∈ Finset.range n, u (n - 1 - k) * r k = 1) :
    Tendsto u atTop (nhds μ⁻¹) := by
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of ⟨1, hu1⟩
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of ⟨0, hu0⟩
  have hmass_lim : ∀ (m' : ℕ → ℕ) (c : ℝ), 0 ≤ c → c ≤ 1 →
      Tendsto m' atTop atTop →
      (∀ j : ℕ, Tendsto (fun t => u (m' t - j)) atTop (nhds c)) →
      c = μ⁻¹ := by
    intro m' c hc0 hc1 hm' hlim
    have hsum_tendsto : Tendsto (fun t => ∑ k ∈ Finset.range (m' t), u (m' t - 1 - k) * r k)
        atTop (nhds (c * ∑' k, r k)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have htail_t : Tendsto (fun K => ∑' k, r (k + K)) atTop (nhds 0) :=
        tendsto_sum_nat_add r
      rw [Metric.tendsto_atTop] at htail_t
      obtain ⟨K, hK⟩ := htail_t (ε / 4) (by linarith)
      have htailK : (∑' k, r (k + K)) < ε / 4 := by
        have h := hK K le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k => hr0 _)] at h
        exact h
      have hfin_lim : Tendsto (fun t => ∑ k ∈ Finset.range K, |u (m' t - (k + 1)) - c| * r k)
          atTop (nhds 0) := by
        have h0 : (0 : ℝ) = ∑ k ∈ Finset.range K, (0 : ℝ) * r k := by simp
        rw [h0]
        refine tendsto_finsetSum _ fun k _ => ?_
        refine Tendsto.mul_const (r k) ?_
        have hsub : Tendsto (fun t => u (m' t - (k + 1)) - c) atTop (nhds (c - c)) :=
          (hlim (k + 1)).sub tendsto_const_nhds
        simpa using hsub.abs
      rw [Metric.tendsto_atTop] at hfin_lim
      obtain ⟨T₁, hT₁⟩ := hfin_lim (ε / 2) (by linarith)
      obtain ⟨T₂, hT₂⟩ := tendsto_atTop_atTop.mp hm' K
      refine ⟨max T₁ T₂, fun t ht => ?_⟩
      have hmtK : K ≤ m' t := hT₂ t (le_trans (le_max_right _ _) ht)
      have hfin_bound : (∑ k ∈ Finset.range K, |u (m' t - (k + 1)) - c| * r k) < ε / 2 := by
        have h := hT₁ t (le_trans (le_max_left _ _) ht)
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (hr0 k))] at h
        exact h
      have hsplit_u : (∑ k ∈ Finset.range (m' t), u (m' t - 1 - k) * r k) =
          (∑ k ∈ Finset.range K, u (m' t - 1 - k) * r k) +
          (∑ k ∈ Finset.Ico K (m' t), u (m' t - 1 - k) * r k) := by
        rw [← Finset.sum_union]
        · congr 1; ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        · rw [Finset.disjoint_left]; intro k hk1 hk2
          simp only [Finset.mem_range] at hk1; simp only [Finset.mem_Ico] at hk2; omega
      have hsplit_r : (∑' k, r k) = (∑ k ∈ Finset.range K, r k) + (∑' k, r (k + K)) :=
        (hr_sum.sum_add_tsum_nat_add K).symm
      have hico_le : (∑ k ∈ Finset.Ico K (m' t), u (m' t - 1 - k) * r k) ≤ ∑' k, r (k + K) := by
        calc
          (∑ k ∈ Finset.Ico K (m' t), u (m' t - 1 - k) * r k)
            ≤ ∑ k ∈ Finset.Ico K (m' t), r k :=
              Finset.sum_le_sum fun k _ => by nlinarith [hu1 (m' t - 1 - k), hr0 k]
          _ = ∑ j ∈ Finset.range (m' t - K), r (j + K) := by
              refine Finset.sum_bij (fun k _ => k - K) ?_ ?_ ?_ ?_
              · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega
              · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
              · intro j hj; simp only [Finset.mem_range] at hj
                exact ⟨j + K, by simp only [Finset.mem_Ico]; omega, by omega⟩
              · intro k hk; simp only [Finset.mem_Ico] at hk; congr 1; omega
          _ ≤ ∑' j, r (j + K) :=
              (hr_sum.comp_injective (add_left_injective K)).sum_le_tsum _ fun j _ => hr0 _
      have hico_nn : 0 ≤ ∑ k ∈ Finset.Ico K (m' t), u (m' t - 1 - k) * r k :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hu0 _) (hr0 _)
      rw [Real.dist_eq, hsplit_u, hsplit_r, mul_add, Finset.mul_sum]
      have hdiff : (∑ k ∈ Finset.range K, u (m' t - 1 - k) * r k) +
            (∑ k ∈ Finset.Ico K (m' t), u (m' t - 1 - k) * r k) -
            ((∑ k ∈ Finset.range K, c * r k) + c * ∑' k, r (k + K)) =
          (∑ k ∈ Finset.range K, (u (m' t - (k + 1)) - c) * r k) +
            ((∑ k ∈ Finset.Ico K (m' t), u (m' t - 1 - k) * r k) - c * ∑' k, r (k + K)) := by
        have hsub_idx : (∑ k ∈ Finset.range K, u (m' t - 1 - k) * r k) -
            (∑ k ∈ Finset.range K, c * r k) =
            ∑ k ∈ Finset.range K, (u (m' t - (k + 1)) - c) * r k := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Nat.sub_sub, add_comm 1 k, sub_mul]
        linarith
      rw [hdiff]
      calc
        |(∑ k ∈ Finset.range K, (u (m' t - (k + 1)) - c) * r k) +
            ((∑ k ∈ Finset.Ico K (m' t), u (m' t - 1 - k) * r k) - c * ∑' k, r (k + K))|
          ≤ |∑ k ∈ Finset.range K, (u (m' t - (k + 1)) - c) * r k| +
            |(∑ k ∈ Finset.Ico K (m' t), u (m' t - 1 - k) * r k) - c * ∑' k, r (k + K)| :=
          abs_add_le _ _
        _ ≤ (∑ k ∈ Finset.range K, |(u (m' t - (k + 1)) - c) * r k|) +
            (|∑ k ∈ Finset.Ico K (m' t), u (m' t - 1 - k) * r k| + |c * ∑' k, r (k + K)|) := by
          gcongr
          · exact Finset.abs_sum_le_sum_abs _ _
          · exact abs_sub _ _
        _ = (∑ k ∈ Finset.range K, |u (m' t - (k + 1)) - c| * r k) +
            ((∑ k ∈ Finset.Ico K (m' t), u (m' t - 1 - k) * r k) + c * ∑' k, r (k + K)) := by
          congr 1
          · refine Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_of_nonneg (hr0 k)]
          · rw [abs_of_nonneg hico_nn, abs_of_nonneg (mul_nonneg hc0 (tsum_nonneg fun k => hr0 _))]
        _ < ε / 2 + (ε / 4 + ε / 4) := by
          have hcr : c * ∑' k, r (k + K) ≤ ∑' k, r (k + K) := by
            have hnn_r : 0 ≤ ∑' k : ℕ, r (k + K) := tsum_nonneg fun k => hr0 (k + K)
            nlinarith
          linarith
        _ = ε := by ring
    have htotal : Tendsto (fun t => u (m' t) + ∑ k ∈ Finset.range (m' t), u (m' t - 1 - k) * r k)
        atTop (nhds (c + c * ∑' k, r k)) := (hlim 0).add hsum_tendsto
    have hconst : (fun t => u (m' t) + ∑ k ∈ Finset.range (m' t), u (m' t - 1 - k) * r k) =
        fun _ => (1 : ℝ) := by
      ext t; exact hcons (m' t)
    rw [hconst] at htotal
    have h1 : (1 : ℝ) = c + c * ∑' k, r k := tendsto_nhds_unique tendsto_const_nhds htotal
    have hcμ : c * μ = 1 := by rw [← hμ_eq]; linarith
    exact eq_inv_of_mul_eq_one_left hcμ
  set L := limsup u atTop
  have hL0 : 0 ≤ L := by
    have : limsup (fun _ : ℕ => (0 : ℝ)) atTop ≤ limsup u atTop :=
      limsup_le_limsup (Filter.Eventually.of_forall hu0)
        (isCoboundedUnder_le_of_le atTop fun _ => le_rfl) hbdd_le
    simpa using this
  have hL1 : L ≤ 1 := by
    have : limsup u atTop ≤ limsup (fun _ : ℕ => (1 : ℝ)) atTop :=
      limsup_le_limsup (Filter.Eventually.of_forall hu1) (isCoboundedUnder_le_of_le atTop hu0)
        (isBoundedUnder_of ⟨1, fun _ => le_rfl⟩)
    simpa using this
  have hL_eq : L = μ⁻¹ := by
    obtain ⟨m, hm_top, hm_lim⟩ := exists_subseq_tendsto_limsup hu0 hu1
    have hback : ∀ s k : ℕ, 1 ≤ k → 0 < f k →
        Tendsto (fun t => u (m t - s)) atTop (nhds L) →
        Tendsto (fun t => u (m t - (s + k))) atTop (nhds L) := by
      intro s k hk hfk hs_lim
      rw [Metric.tendsto_atTop]
      intro ε hε
      set δ := min (ε / 2) (f k * ε / 4)
      have hδ : 0 < δ := lt_min (by linarith) (by positivity)
      have hsum_t : Tendsto (fun K => ∑ j ∈ Finset.range (K + 1), f j) atTop (nhds 1) := by
        have h := hf_sum.hasSum.tendsto_sum_nat
        rw [hf_one] at h
        exact h.comp (tendsto_add_atTop_nat 1)
      rw [Metric.tendsto_atTop] at hsum_t
      obtain ⟨K₀, hK₀⟩ := hsum_t δ hδ
      set K := max K₀ (k + 1)
      have hSK : 1 - δ < ∑ j ∈ Finset.range (K + 1), f j := by
        have h := hK₀ K (le_max_left _ _)
        rw [Real.dist_eq, abs_lt] at h
        linarith
      have hev_up : ∀ᶠ n : ℕ in atTop, u n < L + δ :=
        eventually_lt_of_limsup_lt (by linarith) hbdd_le
      rw [Filter.eventually_atTop] at hev_up
      obtain ⟨N₁, hN₁⟩ := hev_up
      rw [Metric.tendsto_atTop] at hs_lim
      obtain ⟨T₁, hT₁⟩ := hs_lim δ hδ
      obtain ⟨T₂, hT₂⟩ := tendsto_atTop_atTop.mp hm_top (N₁ + s + K + 1)
      refine ⟨max T₁ T₂, fun t ht => ?_⟩
      have hmt : N₁ + s + K + 1 ≤ m t := hT₂ t (le_trans (le_max_right _ _) ht)
      have hts : L - δ < u (m t - s) := by
        have h := hT₁ t (le_trans (le_max_left _ _) ht)
        rw [Real.dist_eq, abs_lt] at h
        linarith
      set n := m t - s
      have hnK : K ≤ n := by omega
      have hnk : k ≤ K := by omega
      have hren_n := hren n (by omega)
      have hsplit : Finset.Icc 1 n = Finset.Icc 1 K ∪ Finset.Icc (K + 1) n := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) n) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj] at hren_n
      have htail_le : (∑ j ∈ Finset.Icc (K + 1) n, f j * u (n - j)) ≤ δ := by
        have h1 : (∑ j ∈ Finset.Icc (K + 1) n, f j * u (n - j)) ≤
            ∑ j ∈ Finset.Icc (K + 1) n, f j :=
          Finset.sum_le_sum fun j _ => by nlinarith [hu1 (n - j), hf0 j]
        have h2 : (∑ j ∈ Finset.range (K + 1), f j) + (∑ j ∈ Finset.Icc (K + 1) n, f j) =
            ∑ j ∈ Finset.range (n + 1), f j := by
          rw [← Finset.sum_union]
          · congr 1; ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
          · rw [Finset.disjoint_left]; intro j h1 h2
            simp only [Finset.mem_range] at h1; simp only [Finset.mem_Icc] at h2; omega
        have h3 : (∑ j ∈ Finset.range (n + 1), f j) ≤ 1 := by
          rw [← hf_one]; exact hf_sum.sum_le_tsum _ fun j _ => hf0 j
        linarith
      have hhead_le : (∑ j ∈ Finset.Icc 1 K, f j * u (n - j)) ≤
          f k * u (n - k) + (1 - f k) * (L + δ) := by
        have hk_mem : k ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hk, hnk⟩
        rw [← Finset.add_sum_erase _ _ hk_mem]
        have herase : (∑ j ∈ (Finset.Icc 1 K).erase k, f j * u (n - j)) ≤
            (∑ j ∈ (Finset.Icc 1 K).erase k, f j) * (L + δ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_mem := Finset.mem_of_mem_erase hj
          have hjK : j ≤ K := (Finset.mem_Icc.mp hj_mem).2
          have hnj : N₁ ≤ n - j := by omega
          exact mul_le_mul_of_nonneg_left (hN₁ (n - j) hnj).le (hf0 j)
        have hsum_le1 : (∑ j ∈ Finset.Icc 1 K, f j) ≤ 1 := by
          rw [← hf_one]; exact hf_sum.sum_le_tsum _ fun j _ => hf0 j
        have herase_sum : (∑ j ∈ (Finset.Icc 1 K).erase k, f j) ≤ 1 - f k := by
          have := Finset.add_sum_erase (Finset.Icc 1 K) f hk_mem
          linarith
        have hLδ : 0 ≤ L + δ := by linarith
        nlinarith
      have hbound : f k * (L + δ - u (n - k)) ≤ 3 * δ := by linarith
      have hlow : L - u (n - k) < ε := by
        have hdiv : L + δ - u (n - k) ≤ 3 * δ / f k := by
          rw [le_div_iff₀ hfk]; linarith
        have hδ2 : δ ≤ f k * ε / 4 := min_le_right _ _
        have h3 : 3 * δ / f k ≤ 3 * ε / 4 := by
          rw [div_le_iff₀ hfk]; linarith
        linarith
      have hup : u (n - k) < L + ε := by
        have h1 : u (n - k) < L + δ := hN₁ (n - k) (by omega)
        have hδ1 : δ ≤ ε / 2 := min_le_left _ _
        linarith
      have hidx : m t - (s + k) = n - k := by dsimp [n]; rw [Nat.sub_sub]
      rw [hidx, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hreach : ∀ d : ℕ, 2 ≤ d → Tendsto (fun t => u (m t - d)) atTop (nhds L) :=
      reach_from_two_three (by simpa using hm_lim)
        (fun s hs => hback s 2 (by omega) hf2 hs)
        (fun s hs => hback s 3 (by omega) hf3 hs)
    refine hmass_lim (fun t => m t - 2) L hL0 hL1
      (tendsto_atTop_atTop.mpr fun N => by
        obtain ⟨T, hT⟩ := tendsto_atTop_atTop.mp hm_top (N + 2)
        exact ⟨T, fun t ht => by have := hT t ht; omega⟩)
      (fun j => ?_)
    have hEq : (fun t => u (m t - 2 - j)) = fun t => u (m t - (j + 2)) := by
      ext t; rw [Nat.sub_sub, add_comm]
    rw [hEq]
    exact hreach (j + 2) (by omega)
  set l := liminf u atTop
  have hl0 : 0 ≤ l := by
    have : liminf (fun _ : ℕ => (0 : ℝ)) atTop ≤ liminf u atTop :=
      liminf_le_liminf (Filter.Eventually.of_forall hu0)
        (isBoundedUnder_of ⟨0, fun _ => le_rfl⟩)
        (isCoboundedUnder_ge_of_le atTop hu1)
    simpa using this
  have hl1 : l ≤ 1 := by
    have : liminf u atTop ≤ liminf (fun _ : ℕ => (1 : ℝ)) atTop :=
      liminf_le_liminf (Filter.Eventually.of_forall hu1) hbdd_ge
        (isCoboundedUnder_ge_of_le atTop fun _ => le_rfl)
    simpa using this
  have hl_eq : l = μ⁻¹ := by
    obtain ⟨m, hm_top, hm_lim⟩ := exists_subseq_tendsto_liminf hu0 hu1
    have hback : ∀ s k : ℕ, 1 ≤ k → 0 < f k →
        Tendsto (fun t => u (m t - s)) atTop (nhds l) →
        Tendsto (fun t => u (m t - (s + k))) atTop (nhds l) := by
      intro s k hk hfk hs_lim
      rw [Metric.tendsto_atTop]
      intro ε hε
      set δ := min (ε / 2) (f k * ε / 4)
      have hδ : 0 < δ := lt_min (by linarith) (by positivity)
      have hsum_t : Tendsto (fun K => ∑ j ∈ Finset.range (K + 1), f j) atTop (nhds 1) := by
        have h := hf_sum.hasSum.tendsto_sum_nat
        rw [hf_one] at h
        exact h.comp (tendsto_add_atTop_nat 1)
      rw [Metric.tendsto_atTop] at hsum_t
      obtain ⟨K₀, hK₀⟩ := hsum_t δ hδ
      set K := max K₀ (k + 1)
      have hSK : 1 - δ < ∑ j ∈ Finset.Icc 1 K, f j := by
        have h := hK₀ K (le_max_left _ _)
        rw [Real.dist_eq, abs_lt] at h
        have hrange : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hrange, Finset.sum_insert (by simp), hf_zero, zero_add] at h
        linarith
      have hev_lo : ∀ᶠ n : ℕ in atTop, l - δ < u n :=
        eventually_lt_of_lt_liminf (by linarith) hbdd_ge
      rw [Filter.eventually_atTop] at hev_lo
      obtain ⟨N₁, hN₁⟩ := hev_lo
      rw [Metric.tendsto_atTop] at hs_lim
      obtain ⟨T₁, hT₁⟩ := hs_lim δ hδ
      obtain ⟨T₂, hT₂⟩ := tendsto_atTop_atTop.mp hm_top (N₁ + s + K + 1)
      refine ⟨max T₁ T₂, fun t ht => ?_⟩
      have hmt : N₁ + s + K + 1 ≤ m t := hT₂ t (le_trans (le_max_right _ _) ht)
      have hts : u (m t - s) < l + δ := by
        have h := hT₁ t (le_trans (le_max_left _ _) ht)
        rw [Real.dist_eq, abs_lt] at h
        linarith
      set n := m t - s
      have hnK : K ≤ n := by omega
      have hnk : k ≤ K := by omega
      have hren_n := hren n (by omega)
      have hsplit : Finset.Icc 1 n = Finset.Icc 1 K ∪ Finset.Icc (K + 1) n := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) n) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj] at hren_n
      have htail_ge : 0 ≤ ∑ j ∈ Finset.Icc (K + 1) n, f j * u (n - j) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hf0 j) (hu0 _)
      set a := max (l - δ) 0
      have ha0 : 0 ≤ a := le_max_right _ _
      have ha1 : a ≤ 1 := max_le (by linarith) (by norm_num)
      have hal : l - δ ≤ a := le_max_left _ _
      have hfk1 : f k ≤ 1 := by
        rw [← hf_one]
        exact le_trans (by simp : f k ≤ ∑ j ∈ ({k} : Finset ℕ), f j)
          (hf_sum.sum_le_tsum _ fun j _ => hf0 j)
      have hhead_ge : f k * u (n - k) + (1 - f k) * (l - δ) - δ ≤
          ∑ j ∈ Finset.Icc 1 K, f j * u (n - j) := by
        have hk_mem : k ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hk, hnk⟩
        rw [← Finset.add_sum_erase _ _ hk_mem]
        have herase : (∑ j ∈ (Finset.Icc 1 K).erase k, f j) * a ≤
            ∑ j ∈ (Finset.Icc 1 K).erase k, f j * u (n - j) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_mem := Finset.mem_of_mem_erase hj
          have hjK : j ≤ K := (Finset.mem_Icc.mp hj_mem).2
          have hnj : N₁ ≤ n - j := by omega
          have hle_a : a ≤ u (n - j) := max_le (hN₁ (n - j) hnj).le (hu0 _)
          exact mul_le_mul_of_nonneg_left hle_a (hf0 j)
        have herase_sum : 1 - δ - f k ≤ ∑ j ∈ (Finset.Icc 1 K).erase k, f j := by
          have := Finset.add_sum_erase (Finset.Icc 1 K) f hk_mem
          linarith
        nlinarith
      have hbound : f k * (u (n - k) - l) ≤ 3 * δ := by nlinarith
      have hup : u (n - k) - l < ε := by
        have hdiv : u (n - k) - l ≤ 3 * δ / f k := by
          rw [le_div_iff₀ hfk]; linarith
        have hδ2 : δ ≤ f k * ε / 4 := min_le_right _ _
        have h3 : 3 * δ / f k ≤ 3 * ε / 4 := by
          rw [div_le_iff₀ hfk]; linarith
        linarith
      have hlow : l - ε < u (n - k) := by
        have h1 : l - δ < u (n - k) := hN₁ (n - k) (by omega)
        have hδ1 : δ ≤ ε / 2 := min_le_left _ _
        linarith
      have hidx : m t - (s + k) = n - k := by dsimp [n]; rw [Nat.sub_sub]
      rw [hidx, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hreach : ∀ d : ℕ, 2 ≤ d → Tendsto (fun t => u (m t - d)) atTop (nhds l) :=
      reach_from_two_three (by simpa using hm_lim)
        (fun s hs => hback s 2 (by omega) hf2 hs)
        (fun s hs => hback s 3 (by omega) hf3 hs)
    refine hmass_lim (fun t => m t - 2) l hl0 hl1
      (tendsto_atTop_atTop.mpr fun N => by
        obtain ⟨T, hT⟩ := tendsto_atTop_atTop.mp hm_top (N + 2)
        exact ⟨T, fun t ht => by have := hT t ht; omega⟩)
      (fun j => ?_)
    have hEq : (fun t => u (m t - 2 - j)) = fun t => u (m t - (j + 2)) := by
      ext t; rw [Nat.sub_sub, add_comm]
    rw [hEq]
    exact hreach (j + 2) (by omega)
  exact tendsto_of_le_liminf_of_limsup_le hl_eq.symm.le hL_eq.le hbdd_le hbdd_ge

private lemma part2_full (fZ fN fP : ℝ → ℝ) (hfZ : IsDensity fZ)
    (hfN : IsDensity fN) (hfP : IsDensity fP)
    (hsum1 : (∑' k : ℕ, retProb fZ fN fP k) = 1)
    (hfin : Summable (fun k : ℕ => (k : ℝ) * retProb fZ fN fP k)) :
    let μRet : ℝ := ∑' k : ℕ, (k : ℝ) * retProb fZ fN fP k
    let π₀ : ℝ := μRet⁻¹
    let πg : ℝ → ℝ := fun x => π₀ * ∑' k : ℕ, tabooDens fZ fN fP k x
    let π : Measure ℝ := ENNReal.ofReal π₀ • Measure.dirac 0 + densMeasure πg
    0 < π₀ ∧ IsProbabilityMeasure π ∧ stickyStep fZ fN fP π = π ∧
    (0 < retProb fZ fN fP 2 → 0 < retProb fZ fN fP 3 →
      Tendsto (atomMass fZ fN fP) atTop (nhds π₀) ∧
      Tendsto (fun n => ∫ x, |walkDens fZ fN fP n x - πg x|) atTop (nhds 0)) := by
  intro μRet π₀ πg π
  obtain ⟨hπ₀_pos, hint_πg, hae_summable, _, hprob, hstat⟩ :=
    part2_stationary hfZ hfN hfP hsum1 hfin
  obtain ⟨h2le, hsum_r, htsum_r⟩ := tsum_integral_tabooDens hfZ hfN hfP hsum1 hfin
  refine ⟨hπ₀_pos, hprob, hstat, fun hret2 hret3 => ?_⟩
  let u := atomMass fZ fN fP
  let r : ℕ → ℝ := fun k => ∫ x, tabooDens fZ fN fP k x
  have hu0 : ∀ n, 0 ≤ u n := fun n => (walk_step_props hfZ hfN hfP n).1
  have hu1 : ∀ n, u n ≤ 1 := fun n => by
    obtain ⟨_, _, hnn_w, _, hmass_w, _⟩ := walk_step_props hfZ hfN hfP n
    have hint_nn : 0 ≤ ∫ x, walkDens fZ fN fP n x := integral_nonneg hnn_w
    linarith [hmass_w]
  have hr0 : ∀ k, 0 ≤ r k := fun k => integral_nonneg (tabooDens_props hfZ hfN hfP k).2.1
  have hcons : ∀ n, u n + ∑ k ∈ Finset.range n, u (n - 1 - k) * r k = 1 := by
    intro n
    match n with
    | 0 => simp [u, atomMass, walkPair]
    | m + 1 =>
      obtain ⟨_, _, _, _, hmass_w, _⟩ := walk_step_props hfZ hfN hfP (m + 1)
      have hfac := (renewal_factorization_succ hfZ hfN hfP m).2
      have hint_eq : (∫ x, walkDens fZ fN fP (m + 1) x) =
          ∑ k ∈ Finset.range (m + 1), u (m - k) * r k := by
        rw [integral_congr_ae hfac, integral_finsetSum]
        · refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
        · intro k _; exact (tabooDens_props hfZ hfN hfP k).2.2.const_mul _
      simpa [Nat.succ_sub_one, hint_eq] using hmass_w
  have hu_tendsto : Tendsto u atTop (nhds π₀) :=
    erdos_feller_pollard hu0 hu1 (retProb_nonneg hfZ hfN hfP) rfl
      (summable_retProb hfZ hfN hfP) hsum1 hret2 hret3 hr0 hsum_r
      (by linarith)
      (fun n hn => ((part1_full fZ fN fP hfZ hfN hfP).2 n hn).1) hcons
  refine ⟨hu_tendsto, ?_⟩
  have hπ₀_le1 : π₀ ≤ 1 := by
    dsimp [π₀]
    rw [inv_le_one₀ (by linarith)]
    linarith
  have hbound_n : ∀ n : ℕ, 1 ≤ n →
      (∫ x, |walkDens fZ fN fP n x - πg x|) ≤
        (∑ k ∈ Finset.range n, |u (n - 1 - k) - π₀| * r k) +
          π₀ * ∑' k : ℕ, r (k + n) := by
    intro n hn
    have hfac := ((part1_full fZ fN fP hfZ hfN hfP).2 n hn).2
    let tailENN : ℝ → ENNReal := fun x => ∑' k : ℕ, ENNReal.ofReal (tabooDens fZ fN fP (k + n) x)
    have hm_tailENN : Measurable tailENN :=
      Measurable.tsum fun k => (tabooDens_props hfZ hfN hfP (k + n)).1.ennreal_ofReal
    have hsum_rn : Summable (fun k : ℕ => r (k + n)) :=
      hsum_r.comp_injective (add_left_injective n)
    have hlint_tail : (∫⁻ x, tailENN x) = ENNReal.ofReal (∑' k : ℕ, r (k + n)) := by
      dsimp [tailENN]
      rw [lintegral_tsum fun k => (tabooDens_props hfZ hfN hfP (k + n)).1.ennreal_ofReal.aemeasurable]
      have hterm : ∀ k : ℕ, (∫⁻ x, ENNReal.ofReal (tabooDens fZ fN fP (k + n) x)) =
          ENNReal.ofReal (r (k + n)) := by
        intro k
        have hp := tabooDens_props hfZ hfN hfP (k + n)
        simpa [r] using lintegral_ofReal_set_eq hp.2.1 hp.2.2 Set.univ
      simp_rw [hterm]
      exact (ENNReal.ofReal_tsum_of_nonneg (fun k => hr0 _) hsum_rn).symm
    let tailR : ℝ → ℝ := fun x => (tailENN x).toReal
    have hint_tail : Integrable tailR volume := by
      refine ⟨hm_tailENN.ennreal_toReal.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
      have hlt : ∀ᵐ x : ℝ ∂volume, tailENN x < ⊤ :=
        ae_lt_top hm_tailENN (by rw [hlint_tail]; exact ENNReal.ofReal_ne_top)
      have hEq : ∀ᵐ x : ℝ ∂volume, ENNReal.ofReal (tailR x) = tailENN x := by
        filter_upwards [hlt] with x hx
        exact ENNReal.ofReal_toReal hx.ne
      rw [lintegral_congr_ae hEq, hlint_tail]
      exact ENNReal.ofReal_lt_top
    have hint_tail_val : (∫ x, tailR x) = ∑' k : ℕ, r (k + n) := by
      have hlt : ∀ᵐ x : ℝ ∂volume, tailENN x < ⊤ :=
        ae_lt_top hm_tailENN (by rw [hlint_tail]; exact ENNReal.ofReal_ne_top)
      have hEq : ∀ᵐ x : ℝ ∂volume, ENNReal.ofReal (tailR x) = tailENN x := by
        filter_upwards [hlt] with x hx
        exact ENNReal.ofReal_toReal hx.ne
      have hof : ENNReal.ofReal (∫ x, tailR x) = ENNReal.ofReal (∑' k : ℕ, r (k + n)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_tail (ae_of_all _ fun _ => ENNReal.toReal_nonneg),
          lintegral_congr_ae hEq, hlint_tail]
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => ENNReal.toReal_nonneg)
        (tsum_nonneg fun k => hr0 _)).mp hof
    let maj : ℝ → ℝ := fun x =>
      (∑ k ∈ Finset.range n, |u (n - 1 - k) - π₀| * tabooDens fZ fN fP k x) + π₀ * tailR x
    have hint_maj : Integrable maj volume := by
      refine Integrable.add ?_ (hint_tail.const_mul π₀)
      exact integrable_finsetSum _ fun k _ => (tabooDens_props hfZ hfN hfP k).2.2.const_mul _
    obtain ⟨_, _, _, hint_w, _, _⟩ := walk_step_props hfZ hfN hfP n
    have hint_lhs : Integrable (fun x => |walkDens fZ fN fP n x - πg x|) volume :=
      (hint_w.sub hint_πg).abs
    have hae_le : ∀ᵐ x : ℝ ∂volume, |walkDens fZ fN fP n x - πg x| ≤ maj x := by
      have hlt : ∀ᵐ x : ℝ ∂volume, tailENN x < ⊤ :=
        ae_lt_top hm_tailENN (by rw [hlint_tail]; exact ENNReal.ofReal_ne_top)
      filter_upwards [hfac, hae_summable, hlt] with x hfx hsumx hltx
      have htail_eq : tailR x = ∑' k : ℕ, tabooDens fZ fN fP (k + n) x := by
        have hsn : Summable (fun k : ℕ => tabooDens fZ fN fP (k + n) x) :=
          hsumx.comp_injective (add_left_injective n)
        have hof := ENNReal.ofReal_tsum_of_nonneg
          (fun k => (tabooDens_props hfZ hfN hfP (k + n)).2.1 x) hsn
        have hnn_tx : 0 ≤ ∑' k : ℕ, tabooDens fZ fN fP (k + n) x :=
          tsum_nonneg fun k => (tabooDens_props hfZ hfN hfP (k + n)).2.1 x
        dsimp [tailR, tailENN]
        rw [← hof, ENNReal.toReal_ofReal hnn_tx]
      have hsplit_πg : πg x =
          (∑ k ∈ Finset.range n, π₀ * tabooDens fZ fN fP k x) + π₀ * tailR x := by
        dsimp [πg]
        rw [← hsumx.sum_add_tsum_nat_add n, mul_add, Finset.mul_sum, htail_eq]
      rw [hfx, hsplit_πg]
      have hrew : (∑ k ∈ Finset.range n, u (n - 1 - k) * tabooDens fZ fN fP k x) -
          ((∑ k ∈ Finset.range n, π₀ * tabooDens fZ fN fP k x) + π₀ * tailR x) =
          (∑ k ∈ Finset.range n, (u (n - 1 - k) - π₀) * tabooDens fZ fN fP k x) - π₀ * tailR x := by
        have : (∑ k ∈ Finset.range n, u (n - 1 - k) * tabooDens fZ fN fP k x) -
            (∑ k ∈ Finset.range n, π₀ * tabooDens fZ fN fP k x) =
            ∑ k ∈ Finset.range n, (u (n - 1 - k) - π₀) * tabooDens fZ fN fP k x := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        linarith
      rw [hrew]
      dsimp [maj]
      calc
        |(∑ k ∈ Finset.range n, (u (n - 1 - k) - π₀) * tabooDens fZ fN fP k x) - π₀ * tailR x|
          ≤ |∑ k ∈ Finset.range n, (u (n - 1 - k) - π₀) * tabooDens fZ fN fP k x| +
            |π₀ * tailR x| := abs_sub _ _
        _ ≤ (∑ k ∈ Finset.range n, |(u (n - 1 - k) - π₀) * tabooDens fZ fN fP k x|) +
            π₀ * tailR x := by
          gcongr
          · exact Finset.abs_sum_le_sum_abs _ _
          · rw [abs_of_nonneg (mul_nonneg hπ₀_pos.le ENNReal.toReal_nonneg)]
        _ = (∑ k ∈ Finset.range n, |u (n - 1 - k) - π₀| * tabooDens fZ fN fP k x) +
            π₀ * tailR x := by
          congr 1
          refine Finset.sum_congr rfl fun k _ => by
            rw [abs_mul, abs_of_nonneg ((tabooDens_props hfZ hfN hfP k).2.1 x)]
    calc
      (∫ x, |walkDens fZ fN fP n x - πg x|)
        ≤ ∫ x, maj x := integral_mono_ae hint_lhs hint_maj hae_le
      _ = (∫ x, ∑ k ∈ Finset.range n, |u (n - 1 - k) - π₀| * tabooDens fZ fN fP k x) +
            ∫ x, π₀ * tailR x :=
          integral_add
            (integrable_finsetSum _ fun k _ => (tabooDens_props hfZ hfN hfP k).2.2.const_mul _)
            (hint_tail.const_mul π₀)
      _ = (∑ k ∈ Finset.range n, |u (n - 1 - k) - π₀| * r k) +
            π₀ * ∑' k : ℕ, r (k + n) := by
          rw [integral_finsetSum _ fun k _ => (tabooDens_props hfZ hfN hfP k).2.2.const_mul _,
            integral_const_mul, hint_tail_val]
          congr 1
          refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_t : Tendsto (fun K => ∑' k, r (k + K)) atTop (nhds 0) := tendsto_sum_nat_add r
  rw [Metric.tendsto_atTop] at htail_t
  obtain ⟨K, hK⟩ := htail_t (ε / 4) (by linarith)
  have htailK : (∑' k, r (k + K)) < ε / 4 := by
    have h := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k => hr0 _)] at h
    exact h
  rw [Metric.tendsto_atTop] at hu_tendsto
  obtain ⟨N, hN⟩ := hu_tendsto (ε / (2 * μRet)) (by positivity)
  refine ⟨K + N + 1, fun n hn => ?_⟩
  have hnn : 0 ≤ ∫ x, |walkDens fZ fN fP n x - πg x| :=
    integral_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hb := hbound_n n (by omega)
  have hsplit : (∑ k ∈ Finset.range n, |u (n - 1 - k) - π₀| * r k) =
      (∑ k ∈ Finset.range K, |u (n - 1 - k) - π₀| * r k) +
      (∑ k ∈ Finset.Ico K n, |u (n - 1 - k) - π₀| * r k) := by
    rw [← Finset.sum_union]
    · congr 1; ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    · rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_range] at h1; simp only [Finset.mem_Ico] at h2; omega
  have hpart1 : (∑ k ∈ Finset.range K, |u (n - 1 - k) - π₀| * r k) ≤ ε / 2 := by
    calc
      (∑ k ∈ Finset.range K, |u (n - 1 - k) - π₀| * r k)
        ≤ ∑ k ∈ Finset.range K, (ε / (2 * μRet)) * r k := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          have hnk : N ≤ n - 1 - k := by omega
          have hd := hN (n - 1 - k) hnk
          rw [Real.dist_eq] at hd
          exact mul_le_mul_of_nonneg_right hd.le (hr0 k)
      _ = (ε / (2 * μRet)) * ∑ k ∈ Finset.range K, r k := (Finset.mul_sum _ _ _).symm
      _ ≤ (ε / (2 * μRet)) * μRet := by
          have hsK : (∑ k ∈ Finset.range K, r k) ≤ μRet := by
            have := hsum_r.sum_le_tsum (Finset.range K) fun k _ => hr0 k
            linarith
          exact mul_le_mul_of_nonneg_left hsK (by positivity)
      _ = ε / 2 := by field_simp [show μRet ≠ 0 by linarith]
  have hpart2 : (∑ k ∈ Finset.Ico K n, |u (n - 1 - k) - π₀| * r k) ≤ ∑' k, r (k + K) := by
    calc
      (∑ k ∈ Finset.Ico K n, |u (n - 1 - k) - π₀| * r k)
        ≤ ∑ k ∈ Finset.Ico K n, r k := by
          refine Finset.sum_le_sum fun k _ => ?_
          have habs : |u (n - 1 - k) - π₀| ≤ 1 := by
            rw [abs_le]
            exact ⟨by linarith [hu0 (n - 1 - k)], by linarith [hu1 (n - 1 - k)]⟩
          nlinarith [hr0 k]
      _ = ∑ j ∈ Finset.range (n - K), r (j + K) := by
          refine Finset.sum_bij (fun k _ => k - K) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega
          · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
          · intro j hj; simp only [Finset.mem_range] at hj
            exact ⟨j + K, by simp only [Finset.mem_Ico]; omega, by omega⟩
          · intro k hk; simp only [Finset.mem_Ico] at hk; congr 1; omega
      _ ≤ ∑' j, r (j + K) :=
          (hsum_r.comp_injective (add_left_injective K)).sum_le_tsum _ fun j _ => hr0 _
  have hpart3 : π₀ * ∑' k : ℕ, r (k + n) ≤ ∑' k : ℕ, r (k + K) := by
    have hle : (∑' k : ℕ, r (k + n)) ≤ ∑' k : ℕ, r (k + K) := by
      have h1 := hsum_r.sum_add_tsum_nat_add n
      have h2 := hsum_r.sum_add_tsum_nat_add K
      have hsub : (∑ k ∈ Finset.range K, r k) ≤ ∑ k ∈ Finset.range n, r k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun k _ _ => hr0 k
      linarith
    have hnn_rn : 0 ≤ ∑' k : ℕ, r (k + n) := tsum_nonneg fun k => hr0 (k + n)
    nlinarith
  linarith

/-! ### Section 4: Part 3 — Double-Exponential Explicit Stationary Law & Convergence -/

private lemma integrableOn_exp_mul_Iio {a : ℝ} (ha : 0 < a) (c : ℝ) :
    IntegrableOn (fun x : ℝ => Real.exp (a * x)) (Set.Iio c) volume :=
  (integrableOn_exp_mul_Iic ha c).mono_set Set.Iio_subset_Iic_self

private lemma integral_exp_mul_Iio {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (∫ x in Set.Iio c, Real.exp (a * x)) = Real.exp (a * c) / a := by
  rw [← integral_Iic_eq_integral_Iio, integral_exp_mul_Iic ha c]

private lemma integrableOn_exp_mul_Ici {a : ℝ} (ha : a < 0) (c : ℝ) :
    IntegrableOn (fun x : ℝ => Real.exp (a * x)) (Set.Ici c) volume := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_exp_mul_Ioi ha c

private lemma integral_exp_mul_Ici {a : ℝ} (ha : a < 0) (c : ℝ) :
    (∫ x in Set.Ici c, Real.exp (a * x)) = -Real.exp (a * c) / a := by
  rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi ha c]

private lemma integral_exp_mul_Ioc {c : ℝ} (hc : c ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Set.Ioc a b, Real.exp (c * x)) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => Real.exp (c * t) / c) (Real.exp (c * x)) x := fun x _ => by
    have h1 : HasDerivAt (fun t : ℝ => c * t) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    simpa [mul_div_cancel_right₀ _ hc] using (h1.exp).div_const c
  have hint : IntervalIntegrable (fun x : ℝ => Real.exp (c * x)) volume a b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

private lemma integral_exp_mul_Ico {c : ℝ} (hc : c ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Set.Ico a b, Real.exp (c * x)) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  have hEq : (volume.restrict (Set.Ico a b)) = volume.restrict (Set.Ioc a b) :=
    Measure.restrict_congr_set (Ioo_ae_eq_Ico.symm.trans Ioo_ae_eq_Ioc)
  rw [hEq, integral_exp_mul_Ioc hc hab]

private lemma isDensity_laplaceP {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    IsDensity (laplaceP α β) := by
  have hα : 0 < α := lt_trans hβ hβα
  have hαβ : 0 < α + β := by linarith
  have hm : Measurable (laplaceP α β) := by
    unfold laplaceP
    refine measurable_const.mul (Measurable.ite (measurableSet_le measurable_const measurable_id)
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
  have hnn : ∀ u, 0 ≤ laplaceP α β u := by
    intro u; unfold laplaceP
    refine mul_nonneg (by positivity) ?_
    split_ifs <;> exact (Real.exp_pos _).le
  have hint_pos : IntegrableOn (laplaceP α β) (Set.Ici (0 : ℝ)) volume := by
    have hEq : Set.EqOn (laplaceP α β) (fun u => (α * β / (α + β)) * Real.exp (-α * u)) (Set.Ici 0) := by
      intro u hu; unfold laplaceP; rw [if_pos (Set.mem_Ici.mp hu)]
    exact IntegrableOn.congr_fun ((integrableOn_exp_mul_Ici (a := -α) (by linarith) 0).const_mul _)
      hEq.symm measurableSet_Ici
  have hint_neg : IntegrableOn (laplaceP α β) (Set.Iio (0 : ℝ)) volume := by
    have hEq : Set.EqOn (laplaceP α β) (fun u => (α * β / (α + β)) * Real.exp (β * u)) (Set.Iio 0) := by
      intro u hu; unfold laplaceP; rw [if_neg (not_le.mpr (Set.mem_Iio.mp hu))]
    exact IntegrableOn.congr_fun ((integrableOn_exp_mul_Iio hβ 0).const_mul _) hEq.symm
      measurableSet_Iio
  have hint : Integrable (laplaceP α β) volume := by
    rw [← integrableOn_univ, ← Set.Ici_union_Iio (a := (0 : ℝ))]
    exact hint_pos.union hint_neg
  have h1 : (∫ u, laplaceP α β u) = 1 := by
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← Set.Ici_union_Iio (a := (0 : ℝ)),
      setIntegral_union (disjoint_Ici_Iio 0) measurableSet_Iio hint_pos hint_neg]
    have hIci : (∫ u in Set.Ici (0 : ℝ), laplaceP α β u) = β / (α + β) := by
      have hEq : Set.EqOn (laplaceP α β) (fun u => (α * β / (α + β)) * Real.exp (-α * u)) (Set.Ici 0) := by
        intro u hu; unfold laplaceP; rw [if_pos (Set.mem_Ici.mp hu)]
      rw [setIntegral_congr_fun measurableSet_Ici hEq, integral_const_mul,
        integral_exp_mul_Ici (a := -α) (by linarith) 0]
      simp only [mul_zero, Real.exp_zero]
      field_simp [hα.ne', hαβ.ne']
    have hIio : (∫ u in Set.Iio (0 : ℝ), laplaceP α β u) = α / (α + β) := by
      have hEq : Set.EqOn (laplaceP α β) (fun u => (α * β / (α + β)) * Real.exp (β * u)) (Set.Iio 0) := by
        intro u hu; unfold laplaceP; rw [if_neg (not_le.mpr (Set.mem_Iio.mp hu))]
      rw [setIntegral_congr_fun measurableSet_Iio hEq, integral_const_mul, integral_exp_mul_Iio hβ 0]
      simp only [mul_zero, Real.exp_zero]
      field_simp [hβ.ne', hαβ.ne']
    rw [hIci, hIio]
    field_simp [hαβ.ne']
    ring
  exact ⟨hm, hnn, hint, h1⟩

private lemma isDensity_laplaceN {γ δ : ℝ} (hδ : 0 < δ) (hδγ : δ < γ) :
    IsDensity (laplaceN γ δ) := by
  have hγ : 0 < γ := lt_trans hδ hδγ
  have hγδ : 0 < γ + δ := by linarith
  have hm : Measurable (laplaceN γ δ) := by
    unfold laplaceN
    refine measurable_const.mul (Measurable.ite (measurableSet_le measurable_id measurable_const)
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
  have hnn : ∀ u, 0 ≤ laplaceN γ δ u := by
    intro u; unfold laplaceN
    refine mul_nonneg (by positivity) ?_
    split_ifs <;> exact (Real.exp_pos _).le
  have hint_neg : IntegrableOn (laplaceN γ δ) (Set.Iic (0 : ℝ)) volume := by
    have hEq : Set.EqOn (laplaceN γ δ) (fun u => (γ * δ / (γ + δ)) * Real.exp (γ * u)) (Set.Iic 0) := by
      intro u hu; unfold laplaceN; rw [if_pos (Set.mem_Iic.mp hu)]
    exact IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic hγ 0).const_mul _) hEq.symm
      measurableSet_Iic
  have hint_pos : IntegrableOn (laplaceN γ δ) (Set.Ioi (0 : ℝ)) volume := by
    have hEq : Set.EqOn (laplaceN γ δ) (fun u => (γ * δ / (γ + δ)) * Real.exp (-δ * u)) (Set.Ioi 0) := by
      intro u hu; unfold laplaceN; rw [if_neg (not_le.mpr (Set.mem_Ioi.mp hu))]
    exact IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (a := -δ) (by linarith) 0).const_mul _)
      hEq.symm measurableSet_Ioi
  have hint : Integrable (laplaceN γ δ) volume := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hint_neg.union hint_pos
  have h1 : (∫ u, laplaceN γ δ u) = 1 := by
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (disjoint_Iic_Ioi 0) measurableSet_Ioi hint_neg hint_pos]
    have hIic : (∫ u in Set.Iic (0 : ℝ), laplaceN γ δ u) = δ / (γ + δ) := by
      have hEq : Set.EqOn (laplaceN γ δ) (fun u => (γ * δ / (γ + δ)) * Real.exp (γ * u)) (Set.Iic 0) := by
        intro u hu; unfold laplaceN; rw [if_pos (Set.mem_Iic.mp hu)]
      rw [setIntegral_congr_fun measurableSet_Iic hEq, integral_const_mul, integral_exp_mul_Iic hγ 0]
      simp only [mul_zero, Real.exp_zero]
      field_simp [hγ.ne', hγδ.ne']
    have hIoi : (∫ u in Set.Ioi (0 : ℝ), laplaceN γ δ u) = γ / (γ + δ) := by
      have hEq : Set.EqOn (laplaceN γ δ) (fun u => (γ * δ / (γ + δ)) * Real.exp (-δ * u)) (Set.Ioi 0) := by
        intro u hu; unfold laplaceN; rw [if_neg (not_le.mpr (Set.mem_Ioi.mp hu))]
      rw [setIntegral_congr_fun measurableSet_Ioi hEq, integral_const_mul,
        integral_exp_mul_Ioi (a := -δ) (by linarith) 0]
      simp only [mul_zero, Real.exp_zero]
      field_simp [hδ.ne', hγδ.ne']
    rw [hIic, hIoi]
    field_simp [hγδ.ne']
    ring
  exact ⟨hm, hnn, hint, h1⟩

private lemma isDensity_laplaceZ {α γ qP qN : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hqP : 0 ≤ qP) (hqN : 0 ≤ qN) (hq : qP + qN = 1) :
    IsDensity (laplaceZ α γ qP qN) := by
  have hm : Measurable (laplaceZ α γ qP qN) := by
    unfold laplaceZ
    refine Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))) ?_
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
      measurable_const
  have hnn : ∀ u, 0 ≤ laplaceZ α γ qP qN u := by
    intro u; unfold laplaceZ
    split_ifs
    · positivity
    · positivity
    · exact le_rfl
  have hint_pos : IntegrableOn (laplaceZ α γ qP qN) (Set.Ioi (0 : ℝ)) volume := by
    have hEq : Set.EqOn (laplaceZ α γ qP qN) (fun u => (qP * α) * Real.exp (-α * u)) (Set.Ioi 0) := by
      intro u hu; unfold laplaceZ; rw [if_pos (Set.mem_Ioi.mp hu)]
    exact IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (a := -α) (by linarith) 0).const_mul _)
      hEq.symm measurableSet_Ioi
  have hint_neg : IntegrableOn (laplaceZ α γ qP qN) (Set.Iio (0 : ℝ)) volume := by
    have hEq : Set.EqOn (laplaceZ α γ qP qN) (fun u => (qN * γ) * Real.exp (γ * u)) (Set.Iio 0) := by
      intro u hu; unfold laplaceZ
      rw [if_neg (not_lt.mpr (Set.mem_Iio.mp hu).le), if_pos (Set.mem_Iio.mp hu)]
    exact IntegrableOn.congr_fun ((integrableOn_exp_mul_Iio hγ 0).const_mul _) hEq.symm
      measurableSet_Iio
  have hint : Integrable (laplaceZ α γ qP qN) volume := by
    rw [← restrict_Ioi_union_Iio]
    exact hint_pos.union hint_neg
  have h1 : (∫ u, laplaceZ α γ qP qN u) = 1 := by
    rw [← integral_split_zero hint]
    have hIoi : (∫ u in Set.Ioi (0 : ℝ), laplaceZ α γ qP qN u) = qP := by
      have hEq : Set.EqOn (laplaceZ α γ qP qN) (fun u => (qP * α) * Real.exp (-α * u)) (Set.Ioi 0) := by
        intro u hu; unfold laplaceZ; rw [if_pos (Set.mem_Ioi.mp hu)]
      rw [setIntegral_congr_fun measurableSet_Ioi hEq, integral_const_mul,
        integral_exp_mul_Ioi (a := -α) (by linarith) 0]
      simp only [mul_zero, Real.exp_zero]
      field_simp [hα.ne']
    have hIio : (∫ u in Set.Iio (0 : ℝ), laplaceZ α γ qP qN u) = qN := by
      have hEq : Set.EqOn (laplaceZ α γ qP qN) (fun u => (qN * γ) * Real.exp (γ * u)) (Set.Iio 0) := by
        intro u hu; unfold laplaceZ
        rw [if_neg (not_lt.mpr (Set.mem_Iio.mp hu).le), if_pos (Set.mem_Iio.mp hu)]
      rw [setIntegral_congr_fun measurableSet_Iio hEq, integral_const_mul, integral_exp_mul_Iio hγ 0]
      simp only [mul_zero, Real.exp_zero]
      field_simp [hγ.ne']
    rw [hIoi, hIio, hq]
  exact ⟨hm, hnn, hint, h1⟩

private lemma laplaceP_le {α β : ℝ} (hβ : 0 < β) (hβα : β < α) (u : ℝ) :
    laplaceP α β u ≤ α * β / (α + β) := by
  have hα : 0 < α := lt_trans hβ hβα
  unfold laplaceP
  have hc : 0 ≤ α * β / (α + β) := by positivity
  have hexp : (if 0 ≤ u then Real.exp (-α * u) else Real.exp (β * u)) ≤ 1 := by
    split_ifs with h
    · exact Real.exp_le_one_iff.mpr (by nlinarith)
    · push Not at h; exact Real.exp_le_one_iff.mpr (by nlinarith)
  nlinarith

private lemma laplaceN_le {γ δ : ℝ} (hδ : 0 < δ) (hδγ : δ < γ) (u : ℝ) :
    laplaceN γ δ u ≤ γ * δ / (γ + δ) := by
  have hγ : 0 < γ := lt_trans hδ hδγ
  unfold laplaceN
  have hc : 0 ≤ γ * δ / (γ + δ) := by positivity
  have hexp : (if u ≤ 0 then Real.exp (γ * u) else Real.exp (-δ * u)) ≤ 1 := by
    split_ifs with h
    · exact Real.exp_le_one_iff.mpr (by nlinarith)
    · push Not at h; exact Real.exp_le_one_iff.mpr (by nlinarith)
  nlinarith

private lemma laplaceP_abs {α β y : ℝ} (hβ : 0 < β) (hβα : β < α) (hy : 0 < y) :
    (∫ u in Set.Iic (-y), laplaceP α β u) = (α / (α + β)) * Real.exp (-β * y) := by
  have hα : 0 < α := lt_trans hβ hβα
  have hαβ : 0 < α + β := by linarith
  have hEq : Set.EqOn (laplaceP α β) (fun u => (α * β / (α + β)) * Real.exp (β * u)) (Set.Iic (-y)) := by
    intro u hu
    have hlt : u < 0 := lt_of_le_of_lt (Set.mem_Iic.mp hu) (by linarith)
    unfold laplaceP; rw [if_neg (not_le.mpr hlt)]
  rw [setIntegral_congr_fun measurableSet_Iic hEq, integral_const_mul, integral_exp_mul_Iic hβ (-y)]
  have hmul : β * (-y) = -β * y := by ring
  rw [hmul]
  field_simp [hβ.ne', hαβ.ne']

private lemma laplaceN_abs {γ δ y : ℝ} (hδ : 0 < δ) (hδγ : δ < γ) (hy : y < 0) :
    (∫ u in Set.Ici (-y), laplaceN γ δ u) = (γ / (γ + δ)) * Real.exp (δ * y) := by
  have hγ : 0 < γ := lt_trans hδ hδγ
  have hγδ : 0 < γ + δ := by linarith
  have hEq : Set.EqOn (laplaceN γ δ) (fun u => (γ * δ / (γ + δ)) * Real.exp (-δ * u)) (Set.Ici (-y)) := by
    intro u hu
    have hgt : 0 < u := lt_of_lt_of_le (by linarith) (Set.mem_Ici.mp hu)
    unfold laplaceN; rw [if_neg (not_le.mpr hgt)]
  rw [setIntegral_congr_fun measurableSet_Ici hEq, integral_const_mul,
    integral_exp_mul_Ici (a := -δ) (by linarith) (-y)]
  have hmul : -δ * (-y) = δ * y := by ring
  rw [hmul]
  field_simp [hδ.ne', hγδ.ne']

private lemma part3_stationary {α β γ δ qP qN : ℝ}
    (hβ : 0 < β) (hβα : β < α) (hδ : 0 < δ) (hδγ : δ < γ)
    (hqP : 0 ≤ qP) (hqN : 0 ≤ qN) (hq : qP + qN = 1) :
    let fZ := laplaceZ α γ qP qN
    let fN := laplaceN γ δ
    let fP := laplaceP α β
    let π₀ : ℝ := (1 + qP * (α + β) / (α - β) + qN * (γ + δ) / (γ - δ))⁻¹
    let πg : ℝ → ℝ := fun x =>
      if 0 < x then π₀ * qP * (α + β) * Real.exp (-(α - β) * x)
      else if x < 0 then π₀ * qN * (γ + δ) * Real.exp ((γ - δ) * x)
      else 0
    let π : Measure ℝ := ENNReal.ofReal π₀ • Measure.dirac 0 + densMeasure πg
    0 < π₀ ∧ Measurable πg ∧ (∀ x, 0 ≤ πg x) ∧
    IntegrableOn πg (Set.Ioi (0 : ℝ)) volume ∧ IntegrableOn πg (Set.Iio (0 : ℝ)) volume ∧
    Integrable πg volume ∧ (∫ x, πg x) = 1 - π₀ ∧
    IsProbabilityMeasure π ∧ nextAtom fN fP πg = π₀ ∧
    (∀ x, nextDens fZ fN fP π₀ πg x = πg x) ∧ stickyStep fZ fN fP π = π := by
  intro fZ fN fP π₀ πg π
  have hα : 0 < α := lt_trans hβ hβα
  have hγ : 0 < γ := lt_trans hδ hδγ
  have hαβ_sub : 0 < α - β := sub_pos.mpr hβα
  have hγδ_sub : 0 < γ - δ := sub_pos.mpr hδγ
  have hαβ_add : 0 < α + β := by linarith
  have hγδ_add : 0 < γ + δ := by linarith
  have hfP : IsDensity fP := isDensity_laplaceP hβ hβα
  have hfN : IsDensity fN := isDensity_laplaceN hδ hδγ
  have hfZ : IsDensity fZ := isDensity_laplaceZ hα hγ hqP hqN hq
  set denom : ℝ := 1 + qP * (α + β) / (α - β) + qN * (γ + δ) / (γ - δ)
  have hdenom_ge1 : 1 ≤ denom := by
    have h1 : 0 ≤ qP * (α + β) / (α - β) := by positivity
    have h2 : 0 ≤ qN * (γ + δ) / (γ - δ) := by positivity
    dsimp [denom]; linarith
  have hdenom_pos : 0 < denom := by linarith
  have hπ₀_pos : 0 < π₀ := inv_pos.mpr hdenom_pos
  have hm_πg : Measurable πg := by
    dsimp [πg]
    refine Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))) ?_
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
      measurable_const
  have hnn_πg : ∀ x, 0 ≤ πg x := by
    intro x; dsimp [πg]
    split_ifs
    · positivity
    · positivity
    · exact le_rfl
  have hint_πg_pos : IntegrableOn πg (Set.Ioi (0 : ℝ)) volume := by
    have hEq : Set.EqOn πg (fun x => (π₀ * qP * (α + β)) * Real.exp (-(α - β) * x)) (Set.Ioi 0) := by
      intro x hx; dsimp [πg]; rw [if_pos (Set.mem_Ioi.mp hx)]
    exact IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (a := -(α - β)) (by linarith) 0).const_mul _)
      hEq.symm measurableSet_Ioi
  have hint_πg_neg : IntegrableOn πg (Set.Iio (0 : ℝ)) volume := by
    have hEq : Set.EqOn πg (fun x => (π₀ * qN * (γ + δ)) * Real.exp ((γ - δ) * x)) (Set.Iio 0) := by
      intro x hx; dsimp [πg]
      rw [if_neg (not_lt.mpr (Set.mem_Iio.mp hx).le), if_pos (Set.mem_Iio.mp hx)]
    exact IntegrableOn.congr_fun ((integrableOn_exp_mul_Iio hγδ_sub 0).const_mul _) hEq.symm
      measurableSet_Iio
  have hint_πg : Integrable πg volume := by
    rw [← restrict_Ioi_union_Iio]
    exact hint_πg_pos.union hint_πg_neg
  have hint_πg_val : (∫ x, πg x) = 1 - π₀ := by
    rw [← integral_split_zero hint_πg]
    have hpos : (∫ x in Set.Ioi (0 : ℝ), πg x) = π₀ * qP * (α + β) / (α - β) := by
      have hEq : Set.EqOn πg (fun x => (π₀ * qP * (α + β)) * Real.exp (-(α - β) * x)) (Set.Ioi 0) := by
        intro x hx; dsimp [πg]; rw [if_pos (Set.mem_Ioi.mp hx)]
      rw [setIntegral_congr_fun measurableSet_Ioi hEq, integral_const_mul,
        integral_exp_mul_Ioi (a := -(α - β)) (by linarith) 0]
      simp only [mul_zero, Real.exp_zero]
      field_simp [hαβ_sub.ne']
    have hneg : (∫ x in Set.Iio (0 : ℝ), πg x) = π₀ * qN * (γ + δ) / (γ - δ) := by
      have hEq : Set.EqOn πg (fun x => (π₀ * qN * (γ + δ)) * Real.exp ((γ - δ) * x)) (Set.Iio 0) := by
        intro x hx; dsimp [πg]
        rw [if_neg (not_lt.mpr (Set.mem_Iio.mp hx).le), if_pos (Set.mem_Iio.mp hx)]
      rw [setIntegral_congr_fun measurableSet_Iio hEq, integral_const_mul,
        integral_exp_mul_Iio hγδ_sub 0]
      simp only [mul_zero, Real.exp_zero]
      field_simp [hγδ_sub.ne']
    rw [hpos, hneg]
    have h1 : π₀ * denom = 1 := inv_mul_cancel₀ hdenom_pos.ne'
    have hsum : π₀ * qP * (α + β) / (α - β) + π₀ * qN * (γ + δ) / (γ - δ) = π₀ * denom - π₀ := by
      dsimp [denom]; ring
    linarith
  have hprob : IsProbabilityMeasure π := by
    constructor
    dsimp [π]
    have hge : 0 ≤ 1 - π₀ := by
      rw [← hint_πg_val]; exact integral_nonneg hnn_πg
    rw [Measure.dirac_apply' 0 MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
      densMeasure_apply_eq hnn_πg hint_πg MeasurableSet.univ, Measure.restrict_univ, hint_πg_val,
      ← ENNReal.ofReal_add hπ₀_pos.le hge]
    simp
  have hnextAtom : nextAtom fN fP πg = π₀ := by
    unfold nextAtom
    have hP : (∫ y in Set.Ioi (0 : ℝ), πg y * ∫ u in Set.Iic (-y), fP u) = π₀ * qP := by
      have hEq : Set.EqOn (fun y => πg y * ∫ u in Set.Iic (-y), fP u)
          (fun y => (π₀ * qP * α) * Real.exp (-α * y)) (Set.Ioi 0) := by
        intro y hy
        have hy' : 0 < y := Set.mem_Ioi.mp hy
        dsimp [πg, fP]
        rw [if_pos hy', laplaceP_abs hβ hβα hy']
        have hexp : Real.exp (-(α - β) * y) * Real.exp (-β * y) = Real.exp (-α * y) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          π₀ * qP * (α + β) * Real.exp (-(α - β) * y) * (α / (α + β) * Real.exp (-β * y))
            = (π₀ * qP * ((α + β) * (α / (α + β)))) * (Real.exp (-(α - β) * y) * Real.exp (-β * y)) := by ring
          _ = π₀ * qP * α * Real.exp (-α * y) := by
            rw [hexp, mul_div_cancel₀ _ hαβ_add.ne']
      rw [setIntegral_congr_fun measurableSet_Ioi hEq, integral_const_mul,
        integral_exp_mul_Ioi (a := -α) (by linarith) 0]
      simp only [mul_zero, Real.exp_zero]
      field_simp [hα.ne']
    have hN : (∫ y in Set.Iio (0 : ℝ), πg y * ∫ u in Set.Ici (-y), fN u) = π₀ * qN := by
      have hEq : Set.EqOn (fun y => πg y * ∫ u in Set.Ici (-y), fN u)
          (fun y => (π₀ * qN * γ) * Real.exp (γ * y)) (Set.Iio 0) := by
        intro y hy
        have hy' : y < 0 := Set.mem_Iio.mp hy
        dsimp [πg, fN]
        rw [if_neg (not_lt.mpr hy'.le), if_pos hy', laplaceN_abs hδ hδγ hy']
        have hexp : Real.exp ((γ - δ) * y) * Real.exp (δ * y) = Real.exp (γ * y) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          π₀ * qN * (γ + δ) * Real.exp ((γ - δ) * y) * (γ / (γ + δ) * Real.exp (δ * y))
            = (π₀ * qN * ((γ + δ) * (γ / (γ + δ)))) * (Real.exp ((γ - δ) * y) * Real.exp (δ * y)) := by ring
          _ = π₀ * qN * γ * Real.exp (γ * y) := by
            rw [hexp, mul_div_cancel₀ _ hγδ_add.ne']
      rw [setIntegral_congr_fun measurableSet_Iio hEq, integral_const_mul,
        integral_exp_mul_Iio hγ 0]
      simp only [mul_zero, Real.exp_zero]
      field_simp [hγ.ne']
    rw [hP, hN, ← mul_add, hq, mul_one]
  have hnextDens : ∀ x : ℝ, nextDens fZ fN fP π₀ πg x = πg x := by
    intro x
    unfold nextDens
    rcases lt_trichotomy x 0 with hx | hx | hx
    · have hnot : ¬ (0 < x) := not_lt.mpr hx.le
      rw [if_neg hnot, if_pos hx]
      have hsplit : Set.Iio (0 : ℝ) = Set.Iio x ∪ Set.Ico x 0 := by
        ext y; simp only [Set.mem_Iio, Set.mem_union, Set.mem_Ico]
        constructor
        · intro hy; rcases lt_or_ge y x with hlt | hge; exact Or.inl hlt; exact Or.inr ⟨hge, hy⟩
        · rintro (hlt | ⟨_, hlt⟩); exact lt_trans hlt hx; exact hlt
      have hdisj : Disjoint (Set.Iio x) (Set.Ico x 0) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr (Set.mem_Ico.mp h2).1 (Set.mem_Iio.mp h1)
      have hint_full : IntegrableOn (fun y => πg y * fN (x - y)) (Set.Iio (0 : ℝ)) volume := by
        refine Integrable.mono' (hint_πg_neg.const_mul (γ * δ / (γ + δ)))
          ((hm_πg.mul (hfN.1.comp (measurable_const.sub measurable_id))).aestronglyMeasurable) ?_
        refine ae_of_all _ fun y => ?_
        rw [Real.norm_of_nonneg (mul_nonneg (hnn_πg y) (hfN.2.1 _))]
        have hle := laplaceN_le hδ hδγ (x - y)
        nlinarith [hnn_πg y]
      have hIio : (∫ y in Set.Iio x, πg y * fN (x - y)) =
          π₀ * qN * δ * Real.exp ((γ - δ) * x) := by
        have hEq : Set.EqOn (fun y => πg y * fN (x - y))
            (fun y => (π₀ * qN * γ * δ * Real.exp (-δ * x)) * Real.exp (γ * y)) (Set.Iio x) := by
          intro y hy
          have hyx : y < x := Set.mem_Iio.mp hy
          have hy0 : y < 0 := lt_trans hyx hx
          have hxy : ¬ (x - y ≤ 0) := not_le.mpr (sub_pos.mpr hyx)
          dsimp [πg, fN, laplaceN]
          rw [if_neg (not_lt.mpr hy0.le), if_pos hy0, if_neg hxy]
          have hexp : Real.exp ((γ - δ) * y) * Real.exp (-δ * (x - y)) =
              Real.exp (-δ * x) * Real.exp (γ * y) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc
            π₀ * qN * (γ + δ) * Real.exp ((γ - δ) * y) * (γ * δ / (γ + δ) * Real.exp (-δ * (x - y)))
              = π₀ * qN * ((γ + δ) * (γ * δ / (γ + δ))) *
                  (Real.exp ((γ - δ) * y) * Real.exp (-δ * (x - y))) := by ring
            _ = π₀ * qN * γ * δ * Real.exp (-δ * x) * Real.exp (γ * y) := by
              rw [hexp, mul_div_cancel₀ _ hγδ_add.ne']; ring
        rw [setIntegral_congr_fun measurableSet_Iio hEq, integral_const_mul, integral_exp_mul_Iio hγ x]
        have hexp : Real.exp (-δ * x) * Real.exp (γ * x) = Real.exp ((γ - δ) * x) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          π₀ * qN * γ * δ * Real.exp (-δ * x) * (Real.exp (γ * x) / γ)
            = π₀ * qN * δ * (γ / γ) * (Real.exp (-δ * x) * Real.exp (γ * x)) := by ring
          _ = π₀ * qN * δ * Real.exp ((γ - δ) * x) := by rw [div_self hγ.ne', mul_one, hexp]
      have hIco : (∫ y in Set.Ico x 0, πg y * fN (x - y)) =
          π₀ * qN * γ * (Real.exp ((γ - δ) * x) - Real.exp (γ * x)) := by
        have hEq : Set.EqOn (fun y => πg y * fN (x - y))
            (fun y => (π₀ * qN * γ * δ * Real.exp (γ * x)) * Real.exp (-δ * y)) (Set.Ico x 0) := by
          intro y hy
          have hxy : x - y ≤ 0 := sub_nonpos.mpr (Set.mem_Ico.mp hy).1
          have hy0 : y < 0 := (Set.mem_Ico.mp hy).2
          dsimp [πg, fN, laplaceN]
          rw [if_neg (not_lt.mpr hy0.le), if_pos hy0, if_pos hxy]
          have hexp : Real.exp ((γ - δ) * y) * Real.exp (γ * (x - y)) =
              Real.exp (γ * x) * Real.exp (-δ * y) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc
            π₀ * qN * (γ + δ) * Real.exp ((γ - δ) * y) * (γ * δ / (γ + δ) * Real.exp (γ * (x - y)))
              = π₀ * qN * ((γ + δ) * (γ * δ / (γ + δ))) *
                  (Real.exp ((γ - δ) * y) * Real.exp (γ * (x - y))) := by ring
            _ = π₀ * qN * γ * δ * Real.exp (γ * x) * Real.exp (-δ * y) := by
              rw [hexp, mul_div_cancel₀ _ hγδ_add.ne']; ring
        rw [setIntegral_congr_fun measurableSet_Ico hEq, integral_const_mul,
          integral_exp_mul_Ico (c := -δ) (by linarith) hx.le]
        simp only [mul_zero, Real.exp_zero]
        have hexp : Real.exp (γ * x) * Real.exp (-δ * x) = Real.exp ((γ - δ) * x) := by
          rw [← Real.exp_add]; congr 1; ring
        have hcalc : (1 - Real.exp (-δ * x)) / (-δ) = (Real.exp (-δ * x) - 1) / δ := by
          field_simp [hδ.ne']; ring
        rw [hcalc]
        calc
          π₀ * qN * γ * δ * Real.exp (γ * x) * ((Real.exp (-δ * x) - 1) / δ)
            = π₀ * qN * γ * (δ / δ) * (Real.exp (γ * x) * Real.exp (-δ * x) - Real.exp (γ * x)) := by ring
          _ = π₀ * qN * γ * (Real.exp ((γ - δ) * x) - Real.exp (γ * x)) := by
            rw [div_self hδ.ne', mul_one, hexp]
      rw [hsplit, setIntegral_union hdisj measurableSet_Ico
        (hint_full.mono_set (by rw [hsplit]; exact Set.subset_union_left))
        (hint_full.mono_set (by rw [hsplit]; exact Set.subset_union_right)),
        hIio, hIco]
      dsimp [fZ, laplaceZ, πg]
      rw [if_neg hnot, if_pos hx, if_neg hnot, if_pos hx]
      ring
    · subst hx; simp [πg]
    · rw [if_pos hx]
      have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 x ∪ Set.Ioi x := by
        ext y; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro hy; rcases le_or_gt y x with hle | hgt; exact Or.inl ⟨hy, hle⟩; exact Or.inr hgt
        · rintro (⟨hy, _⟩ | hgt); exact hy; exact lt_trans hx hgt
      have hdisj : Disjoint (Set.Ioc 0 x) (Set.Ioi x) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr (Set.mem_Ioc.mp h1).2 (Set.mem_Ioi.mp h2)
      have hint_full : IntegrableOn (fun y => πg y * fP (x - y)) (Set.Ioi (0 : ℝ)) volume := by
        refine Integrable.mono' (hint_πg_pos.const_mul (α * β / (α + β)))
          ((hm_πg.mul (hfP.1.comp (measurable_const.sub measurable_id))).aestronglyMeasurable) ?_
        refine ae_of_all _ fun y => ?_
        rw [Real.norm_of_nonneg (mul_nonneg (hnn_πg y) (hfP.2.1 _))]
        have hle := laplaceP_le hβ hβα (x - y)
        nlinarith [hnn_πg y]
      have hIoc : (∫ y in Set.Ioc 0 x, πg y * fP (x - y)) =
          π₀ * qP * α * (Real.exp (-(α - β) * x) - Real.exp (-α * x)) := by
        have hEq : Set.EqOn (fun y => πg y * fP (x - y))
            (fun y => (π₀ * qP * α * β * Real.exp (-α * x)) * Real.exp (β * y)) (Set.Ioc 0 x) := by
          intro y hy
          have hy0 : 0 < y := (Set.mem_Ioc.mp hy).1
          have hxy : 0 ≤ x - y := sub_nonneg.mpr (Set.mem_Ioc.mp hy).2
          dsimp [πg, fP, laplaceP]
          rw [if_pos hy0, if_pos hxy]
          have hexp : Real.exp (-(α - β) * y) * Real.exp (-α * (x - y)) =
              Real.exp (-α * x) * Real.exp (β * y) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc
            π₀ * qP * (α + β) * Real.exp (-(α - β) * y) * (α * β / (α + β) * Real.exp (-α * (x - y)))
              = π₀ * qP * ((α + β) * (α * β / (α + β))) *
                  (Real.exp (-(α - β) * y) * Real.exp (-α * (x - y))) := by ring
            _ = π₀ * qP * α * β * Real.exp (-α * x) * Real.exp (β * y) := by
              rw [hexp, mul_div_cancel₀ _ hαβ_add.ne']; ring
        rw [setIntegral_congr_fun measurableSet_Ioc hEq, integral_const_mul,
          integral_exp_mul_Ioc hβ.ne' hx.le]
        simp only [mul_zero, Real.exp_zero]
        have hexp : Real.exp (-α * x) * Real.exp (β * x) = Real.exp (-(α - β) * x) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          π₀ * qP * α * β * Real.exp (-α * x) * ((Real.exp (β * x) - 1) / β)
            = π₀ * qP * α * (β / β) * (Real.exp (-α * x) * Real.exp (β * x) - Real.exp (-α * x)) := by ring
          _ = π₀ * qP * α * (Real.exp (-(α - β) * x) - Real.exp (-α * x)) := by
            rw [div_self hβ.ne', mul_one, hexp]
      have hIoi : (∫ y in Set.Ioi x, πg y * fP (x - y)) =
          π₀ * qP * β * Real.exp (-(α - β) * x) := by
        have hEq : Set.EqOn (fun y => πg y * fP (x - y))
            (fun y => (π₀ * qP * α * β * Real.exp (β * x)) * Real.exp (-α * y)) (Set.Ioi x) := by
          intro y hy
          have hxy_gt : x < y := Set.mem_Ioi.mp hy
          have hy0 : 0 < y := lt_trans hx hxy_gt
          have hxy : ¬ (0 ≤ x - y) := not_le.mpr (sub_neg.mpr hxy_gt)
          dsimp [πg, fP, laplaceP]
          rw [if_pos hy0, if_neg hxy]
          have hexp : Real.exp (-(α - β) * y) * Real.exp (β * (x - y)) =
              Real.exp (β * x) * Real.exp (-α * y) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc
            π₀ * qP * (α + β) * Real.exp (-(α - β) * y) * (α * β / (α + β) * Real.exp (β * (x - y)))
              = π₀ * qP * ((α + β) * (α * β / (α + β))) *
                  (Real.exp (-(α - β) * y) * Real.exp (β * (x - y))) := by ring
            _ = π₀ * qP * α * β * Real.exp (β * x) * Real.exp (-α * y) := by
              rw [hexp, mul_div_cancel₀ _ hαβ_add.ne']; ring
        rw [setIntegral_congr_fun measurableSet_Ioi hEq, integral_const_mul,
          integral_exp_mul_Ioi (a := -α) (by linarith) x]
        have hexp : Real.exp (β * x) * Real.exp (-α * x) = Real.exp (-(α - β) * x) := by
          rw [← Real.exp_add]; congr 1; ring
        have hcalc : -Real.exp (-α * x) / (-α) = Real.exp (-α * x) / α := by
          field_simp [hα.ne']
        rw [hcalc]
        calc
          π₀ * qP * α * β * Real.exp (β * x) * (Real.exp (-α * x) / α)
            = π₀ * qP * β * (α / α) * (Real.exp (β * x) * Real.exp (-α * x)) := by ring
          _ = π₀ * qP * β * Real.exp (-(α - β) * x) := by rw [div_self hα.ne', mul_one, hexp]
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
        (hint_full.mono_set (by rw [hsplit]; exact Set.subset_union_left))
        (hint_full.mono_set (by rw [hsplit]; exact Set.subset_union_right)),
        hIoc, hIoi]
      dsimp [fZ, laplaceZ, πg]
      rw [if_pos hx, if_pos hx]
      ring
  have hstat : stickyStep fZ fN fP π = π := by
    dsimp [π]
    rw [stickyStep_decomp hfZ hfN hfP hπ₀_pos.le hm_πg hnn_πg hint_πg, hnextAtom]
    have hfun : nextDens fZ fN fP π₀ πg = πg := funext hnextDens
    rw [hfun]
  exact ⟨hπ₀_pos, hm_πg, hnn_πg, hint_πg_pos, hint_πg_neg, hint_πg, hint_πg_val,
    hprob, hnextAtom, hnextDens, hstat⟩

private lemma part3_aperiodic {α β γ δ qP qN : ℝ}
    (hβ : 0 < β) (hβα : β < α) (hδ : 0 < δ) (hδγ : δ < γ)
    (hqP : 0 ≤ qP) (hqN : 0 ≤ qN) (hq : qP + qN = 1) :
    0 < retProb (laplaceZ α γ qP qN) (laplaceN γ δ) (laplaceP α β) 2 ∧
    0 < retProb (laplaceZ α γ qP qN) (laplaceN γ δ) (laplaceP α β) 3 := by
  let fZ := laplaceZ α γ qP qN
  let fN := laplaceN γ δ
  let fP := laplaceP α β
  have hα : 0 < α := lt_trans hβ hβα
  have hγ : 0 < γ := lt_trans hδ hδγ
  have hαβ_add : 0 < α + β := by linarith
  have hγδ_add : 0 < γ + δ := by linarith
  have hfP : IsDensity fP := isDensity_laplaceP hβ hβα
  have hfN : IsDensity fN := isDensity_laplaceN hδ hδγ
  have hfZ : IsDensity fZ := isDensity_laplaceZ hα hγ hqP hqN hq
  have hcases : 0 < qP ∨ 0 < qN := by
    rcases eq_or_lt_of_le hqP with rfl | hpos
    · exact Or.inr (by linarith)
    · exact Or.inl hpos
  rcases hcases with hqP_pos | hqN_pos
  · have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := fun _ hy => hy.1
    have htab0_ge : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
        qP * α * Real.exp (-α) ≤ tabooDens fZ fN fP 0 y := by
      intro y hy
      have hy0 : 0 < y := hy.1
      have hy1 : y < 1 := hy.2
      simp only [tabooDens, if_neg hy0.ne', fZ, laplaceZ, if_pos hy0]
      have hexp : Real.exp (-α) ≤ Real.exp (-α * y) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact mul_le_mul_of_nonneg_left hexp (by positivity)
    have habs_ge : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
        (α / (α + β)) * Real.exp (-β) ≤ ∫ u in Set.Iic (-y), fP u := by
      intro y hy
      rw [laplaceP_abs hβ hβα hy.1]
      have hexp : Real.exp (-β) ≤ Real.exp (-β * y) :=
        Real.exp_le_exp.mpr (by nlinarith [hy.2])
      exact mul_le_mul_of_nonneg_left hexp (by positivity)
    have hret2 : 0 < retProb fZ fN fP 2 := by
      unfold retProb
      have hN_nn : 0 ≤ ∫ y in Set.Iio (0 : ℝ), tabooDens fZ fN fP 0 y * ∫ u in Set.Ici (-y), fN u :=
        integral_nonneg fun y => mul_nonneg ((tabooDens_props hfZ hfN hfP 0).2.1 y)
          (integral_nonneg fun u => hfN.2.1 u)
      have hp0 := tabooDens_props hfZ hfN hfP 0
      have hint_P := integrableOn_absP hfP hp0.1 hp0.2.1 hp0.2.2
      set c₁ := (qP * α * Real.exp (-α)) * ((α / (α + β)) * Real.exp (-β))
      have hc₁_pos : 0 < c₁ := by positivity
      have hle1 : (∫ _y in Set.Ioo (0 : ℝ) 1, c₁) ≤
          ∫ y in Set.Ioo (0 : ℝ) 1, tabooDens fZ fN fP 0 y * ∫ u in Set.Iic (-y), fP u := by
        refine setIntegral_mono_on (integrableOn_const (by simp))
          (hint_P.mono_set hsub) measurableSet_Ioo fun y hy => ?_
        exact mul_le_mul (htab0_ge y hy) (habs_ge y hy) (by positivity) (hp0.2.1 y)
      have hle2 : (∫ y in Set.Ioo (0 : ℝ) 1, tabooDens fZ fN fP 0 y * ∫ u in Set.Iic (-y), fP u) ≤
          ∫ y in Set.Ioi (0 : ℝ), tabooDens fZ fN fP 0 y * ∫ u in Set.Iic (-y), fP u :=
        setIntegral_mono_set hint_P
          (ae_of_all _ fun y => mul_nonneg (hp0.2.1 y) (integral_nonneg fun u => hfP.2.1 u))
          (Filter.Eventually.of_forall hsub)
      have hconst : (∫ _y in Set.Ioo (0 : ℝ) 1, c₁) = c₁ := by simp
      linarith
    have htab1_ge : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
        (qP * α * Real.exp (-α)) * ((α * β / (α + β)) * Real.exp (-α)) ≤
          tabooDens fZ fN fP 1 y := by
      intro y hy
      have hy0 : 0 < y := hy.1
      have htab1_eq : tabooDens fZ fN fP 1 y =
          ∫ z in Set.Ioi (0 : ℝ), tabooDens fZ fN fP 0 z * fP (y - z) := by
        change (if 0 < y then ∫ z in Set.Ioi (0 : ℝ), tabooDens fZ fN fP 0 z * fP (y - z)
          else if y < 0 then ∫ z in Set.Iio (0 : ℝ), tabooDens fZ fN fP 0 z * fN (y - z) else 0) = _
        rw [if_pos hy0]
      rw [htab1_eq]
      have hp0 := tabooDens_props hfZ hfN hfP 0
      have hint_conv : IntegrableOn (fun z => tabooDens fZ fN fP 0 z * fP (y - z))
          (Set.Ioi (0 : ℝ)) volume := by
        refine Integrable.mono' (hp0.2.2.integrableOn.const_mul (α * β / (α + β)))
          ((hp0.1.mul (hfP.1.comp (measurable_const.sub measurable_id))).aestronglyMeasurable) ?_
        refine ae_of_all _ fun z => ?_
        rw [Real.norm_of_nonneg (mul_nonneg (hp0.2.1 z) (hfP.2.1 _))]
        simpa [mul_comm] using mul_le_mul_of_nonneg_left (laplaceP_le hβ hβα (y - z)) (hp0.2.1 z)
      set c₂ := (qP * α * Real.exp (-α)) * ((α * β / (α + β)) * Real.exp (-α))
      have hle1 : (∫ _z in Set.Ioo (0 : ℝ) 1, c₂) ≤
          ∫ z in Set.Ioo (0 : ℝ) 1, tabooDens fZ fN fP 0 z * fP (y - z) := by
        refine setIntegral_mono_on (integrableOn_const (by simp))
          (hint_conv.mono_set hsub) measurableSet_Ioo fun z hz => ?_
        have hfP_ge : (α * β / (α + β)) * Real.exp (-α) ≤ fP (y - z) := by
          dsimp [fP, laplaceP]
          have hexp : Real.exp (-α) ≤ if 0 ≤ y - z then Real.exp (-α * (y - z)) else Real.exp (β * (y - z)) := by
            split_ifs with h
            · exact Real.exp_le_exp.mpr (by nlinarith [hy.2, hz.1])
            · exact Real.exp_le_exp.mpr (by nlinarith [hy.1, hz.2])
          exact mul_le_mul_of_nonneg_left hexp (by positivity)
        exact mul_le_mul (htab0_ge z hz) hfP_ge (by positivity) (hp0.2.1 z)
      have hle2 : (∫ z in Set.Ioo (0 : ℝ) 1, tabooDens fZ fN fP 0 z * fP (y - z)) ≤
          ∫ z in Set.Ioi (0 : ℝ), tabooDens fZ fN fP 0 z * fP (y - z) :=
        setIntegral_mono_set hint_conv
          (ae_of_all _ fun z => mul_nonneg (hp0.2.1 z) (hfP.2.1 _))
          (Filter.Eventually.of_forall hsub)
      have hconst : (∫ _z in Set.Ioo (0 : ℝ) 1, c₂) = c₂ := by simp
      linarith
    have hret3 : 0 < retProb fZ fN fP 3 := by
      unfold retProb
      have hN_nn : 0 ≤ ∫ y in Set.Iio (0 : ℝ), tabooDens fZ fN fP 1 y * ∫ u in Set.Ici (-y), fN u :=
        integral_nonneg fun y => mul_nonneg ((tabooDens_props hfZ hfN hfP 1).2.1 y)
          (integral_nonneg fun u => hfN.2.1 u)
      have hp1 := tabooDens_props hfZ hfN hfP 1
      have hint_P := integrableOn_absP hfP hp1.1 hp1.2.1 hp1.2.2
      set c₃ := ((qP * α * Real.exp (-α)) * ((α * β / (α + β)) * Real.exp (-α))) *
        ((α / (α + β)) * Real.exp (-β))
      have hc₃_pos : 0 < c₃ := by positivity
      have hle1 : (∫ _y in Set.Ioo (0 : ℝ) 1, c₃) ≤
          ∫ y in Set.Ioo (0 : ℝ) 1, tabooDens fZ fN fP 1 y * ∫ u in Set.Iic (-y), fP u := by
        refine setIntegral_mono_on (integrableOn_const (by simp))
          (hint_P.mono_set hsub) measurableSet_Ioo fun y hy => ?_
        exact mul_le_mul (htab1_ge y hy) (habs_ge y hy) (by positivity) (hp1.2.1 y)
      have hle2 : (∫ y in Set.Ioo (0 : ℝ) 1, tabooDens fZ fN fP 1 y * ∫ u in Set.Iic (-y), fP u) ≤
          ∫ y in Set.Ioi (0 : ℝ), tabooDens fZ fN fP 1 y * ∫ u in Set.Iic (-y), fP u :=
        setIntegral_mono_set hint_P
          (ae_of_all _ fun y => mul_nonneg (hp1.2.1 y) (integral_nonneg fun u => hfP.2.1 u))
          (Filter.Eventually.of_forall hsub)
      have hconst : (∫ _y in Set.Ioo (0 : ℝ) 1, c₃) = c₃ := by simp
      linarith
    exact ⟨hret2, hret3⟩
  · have hsub : Set.Ioo (-1 : ℝ) 0 ⊆ Set.Iio (0 : ℝ) := fun _ hy => hy.2
    have htab0_ge : ∀ y ∈ Set.Ioo (-1 : ℝ) 0,
        qN * γ * Real.exp (-γ) ≤ tabooDens fZ fN fP 0 y := by
      intro y hy
      have hy0 : y < 0 := hy.2
      have hnot : ¬ (0 < y) := not_lt.mpr hy0.le
      simp only [tabooDens, if_neg hy0.ne, fZ, laplaceZ, if_neg hnot, if_pos hy0]
      have hexp : Real.exp (-γ) ≤ Real.exp (γ * y) :=
        Real.exp_le_exp.mpr (by nlinarith [hy.1])
      exact mul_le_mul_of_nonneg_left hexp (by positivity)
    have habs_ge : ∀ y ∈ Set.Ioo (-1 : ℝ) 0,
        (γ / (γ + δ)) * Real.exp (-δ) ≤ ∫ u in Set.Ici (-y), fN u := by
      intro y hy
      rw [laplaceN_abs hδ hδγ hy.2]
      have hexp : Real.exp (-δ) ≤ Real.exp (δ * y) :=
        Real.exp_le_exp.mpr (by nlinarith [hy.1])
      exact mul_le_mul_of_nonneg_left hexp (by positivity)
    have hret2 : 0 < retProb fZ fN fP 2 := by
      unfold retProb
      have hP_nn : 0 ≤ ∫ y in Set.Ioi (0 : ℝ), tabooDens fZ fN fP 0 y * ∫ u in Set.Iic (-y), fP u :=
        integral_nonneg fun y => mul_nonneg ((tabooDens_props hfZ hfN hfP 0).2.1 y)
          (integral_nonneg fun u => hfP.2.1 u)
      have hp0 := tabooDens_props hfZ hfN hfP 0
      have hint_N := integrableOn_absN hfN hp0.1 hp0.2.1 hp0.2.2
      set c₁ := (qN * γ * Real.exp (-γ)) * ((γ / (γ + δ)) * Real.exp (-δ))
      have hc₁_pos : 0 < c₁ := by positivity
      have hle1 : (∫ _y in Set.Ioo (-1 : ℝ) 0, c₁) ≤
          ∫ y in Set.Ioo (-1 : ℝ) 0, tabooDens fZ fN fP 0 y * ∫ u in Set.Ici (-y), fN u := by
        refine setIntegral_mono_on (integrableOn_const (by simp))
          (hint_N.mono_set hsub) measurableSet_Ioo fun y hy => ?_
        exact mul_le_mul (htab0_ge y hy) (habs_ge y hy) (by positivity) (hp0.2.1 y)
      have hle2 : (∫ y in Set.Ioo (-1 : ℝ) 0, tabooDens fZ fN fP 0 y * ∫ u in Set.Ici (-y), fN u) ≤
          ∫ y in Set.Iio (0 : ℝ), tabooDens fZ fN fP 0 y * ∫ u in Set.Ici (-y), fN u :=
        setIntegral_mono_set hint_N
          (ae_of_all _ fun y => mul_nonneg (hp0.2.1 y) (integral_nonneg fun u => hfN.2.1 u))
          (Filter.Eventually.of_forall hsub)
      have hconst : (∫ _y in Set.Ioo (-1 : ℝ) 0, c₁) = c₁ := by simp
      linarith
    have htab1_ge : ∀ y ∈ Set.Ioo (-1 : ℝ) 0,
        (qN * γ * Real.exp (-γ)) * ((γ * δ / (γ + δ)) * Real.exp (-γ)) ≤
          tabooDens fZ fN fP 1 y := by
      intro y hy
      have hy0 : y < 0 := hy.2
      have hnot : ¬ (0 < y) := not_lt.mpr hy0.le
      have htab1_eq : tabooDens fZ fN fP 1 y =
          ∫ z in Set.Iio (0 : ℝ), tabooDens fZ fN fP 0 z * fN (y - z) := by
        change (if 0 < y then ∫ z in Set.Ioi (0 : ℝ), tabooDens fZ fN fP 0 z * fP (y - z)
          else if y < 0 then ∫ z in Set.Iio (0 : ℝ), tabooDens fZ fN fP 0 z * fN (y - z) else 0) = _
        rw [if_neg hnot, if_pos hy0]
      rw [htab1_eq]
      have hp0 := tabooDens_props hfZ hfN hfP 0
      have hint_conv : IntegrableOn (fun z => tabooDens fZ fN fP 0 z * fN (y - z))
          (Set.Iio (0 : ℝ)) volume := by
        refine Integrable.mono' (hp0.2.2.integrableOn.const_mul (γ * δ / (γ + δ)))
          ((hp0.1.mul (hfN.1.comp (measurable_const.sub measurable_id))).aestronglyMeasurable) ?_
        refine ae_of_all _ fun z => ?_
        rw [Real.norm_of_nonneg (mul_nonneg (hp0.2.1 z) (hfN.2.1 _))]
        simpa [mul_comm] using mul_le_mul_of_nonneg_left (laplaceN_le hδ hδγ (y - z)) (hp0.2.1 z)
      set c₂ := (qN * γ * Real.exp (-γ)) * ((γ * δ / (γ + δ)) * Real.exp (-γ))
      have hle1 : (∫ _z in Set.Ioo (-1 : ℝ) 0, c₂) ≤
          ∫ z in Set.Ioo (-1 : ℝ) 0, tabooDens fZ fN fP 0 z * fN (y - z) := by
        refine setIntegral_mono_on (integrableOn_const (by simp))
          (hint_conv.mono_set hsub) measurableSet_Ioo fun z hz => ?_
        have hfN_ge : (γ * δ / (γ + δ)) * Real.exp (-γ) ≤ fN (y - z) := by
          dsimp [fN, laplaceN]
          have hexp : Real.exp (-γ) ≤ if y - z ≤ 0 then Real.exp (γ * (y - z)) else Real.exp (-δ * (y - z)) := by
            split_ifs with h
            · exact Real.exp_le_exp.mpr (by nlinarith [hy.1, hz.2])
            · exact Real.exp_le_exp.mpr (by nlinarith [hy.2, hz.1])
          exact mul_le_mul_of_nonneg_left hexp (by positivity)
        exact mul_le_mul (htab0_ge z hz) hfN_ge (by positivity) (hp0.2.1 z)
      have hle2 : (∫ z in Set.Ioo (-1 : ℝ) 0, tabooDens fZ fN fP 0 z * fN (y - z)) ≤
          ∫ z in Set.Iio (0 : ℝ), tabooDens fZ fN fP 0 z * fN (y - z) :=
        setIntegral_mono_set hint_conv
          (ae_of_all _ fun z => mul_nonneg (hp0.2.1 z) (hfN.2.1 _))
          (Filter.Eventually.of_forall hsub)
      have hconst : (∫ _z in Set.Ioo (-1 : ℝ) 0, c₂) = c₂ := by simp
      linarith
    have hret3 : 0 < retProb fZ fN fP 3 := by
      unfold retProb
      have hP_nn : 0 ≤ ∫ y in Set.Ioi (0 : ℝ), tabooDens fZ fN fP 1 y * ∫ u in Set.Iic (-y), fP u :=
        integral_nonneg fun y => mul_nonneg ((tabooDens_props hfZ hfN hfP 1).2.1 y)
          (integral_nonneg fun u => hfP.2.1 u)
      have hp1 := tabooDens_props hfZ hfN hfP 1
      have hint_N := integrableOn_absN hfN hp1.1 hp1.2.1 hp1.2.2
      set c₃ := ((qN * γ * Real.exp (-γ)) * ((γ * δ / (γ + δ)) * Real.exp (-γ))) *
        ((γ / (γ + δ)) * Real.exp (-δ))
      have hc₃_pos : 0 < c₃ := by positivity
      have hle1 : (∫ _y in Set.Ioo (-1 : ℝ) 0, c₃) ≤
          ∫ y in Set.Ioo (-1 : ℝ) 0, tabooDens fZ fN fP 1 y * ∫ u in Set.Ici (-y), fN u := by
        refine setIntegral_mono_on (integrableOn_const (by simp))
          (hint_N.mono_set hsub) measurableSet_Ioo fun y hy => ?_
        exact mul_le_mul (htab1_ge y hy) (habs_ge y hy) (by positivity) (hp1.2.1 y)
      have hle2 : (∫ y in Set.Ioo (-1 : ℝ) 0, tabooDens fZ fN fP 1 y * ∫ u in Set.Ici (-y), fN u) ≤
          ∫ y in Set.Iio (0 : ℝ), tabooDens fZ fN fP 1 y * ∫ u in Set.Ici (-y), fN u :=
        setIntegral_mono_set hint_N
          (ae_of_all _ fun y => mul_nonneg (hp1.2.1 y) (integral_nonneg fun u => hfN.2.1 u))
          (Filter.Eventually.of_forall hsub)
      have hconst : (∫ _y in Set.Ioo (-1 : ℝ) 0, c₃) = c₃ := by simp
      linarith
    exact ⟨hret2, hret3⟩

private lemma part3_full (α β γ δ qP qN : ℝ)
    (hβ : 0 < β) (hβα : β < α) (hδ : 0 < δ) (hδγ : δ < γ)
    (hqP : 0 ≤ qP) (hqN : 0 ≤ qN) (hq : qP + qN = 1) :
    let fZ := laplaceZ α γ qP qN
    let fN := laplaceN γ δ
    let fP := laplaceP α β
    let π₀ : ℝ := (1 + qP * (α + β) / (α - β) + qN * (γ + δ) / (γ - δ))⁻¹
    let πg : ℝ → ℝ := fun x =>
      if 0 < x then π₀ * qP * (α + β) * Real.exp (-(α - β) * x)
      else if x < 0 then π₀ * qN * (γ + δ) * Real.exp ((γ - δ) * x)
      else 0
    let π : Measure ℝ := ENNReal.ofReal π₀ • Measure.dirac 0 + densMeasure πg
    IsDensity fZ ∧ IsDensity fN ∧ IsDensity fP ∧
    IsProbabilityMeasure π ∧ stickyStep fZ fN fP π = π ∧
    Tendsto (atomMass fZ fN fP) atTop (nhds π₀) ∧
    Tendsto (fun n => ∫ x, |walkDens fZ fN fP n x - πg x|) atTop (nhds 0) := by
  intro fZ fN fP π₀ πg π
  have hα : 0 < α := lt_trans hβ hβα
  have hγ : 0 < γ := lt_trans hδ hδγ
  have hαβ_add : 0 < α + β := by linarith
  have hγδ_add : 0 < γ + δ := by linarith
  have hfP : IsDensity fP := isDensity_laplaceP hβ hβα
  have hfN : IsDensity fN := isDensity_laplaceN hδ hδγ
  have hfZ : IsDensity fZ := isDensity_laplaceZ hα hγ hqP hqN hq
  obtain ⟨hπ₀_pos, hm_πg, hnn_πg, hint_πg_pos, hint_πg_neg, hint_πg, hint_πg_val,
    hprob, hnextAtom, hnextDens, hstat⟩ :=
    part3_stationary hβ hβα hδ hδγ hqP hqN hq
  -- Monotonicity bound: ∑ k ∈ range N, π₀ * tabooDens k x ≤ πg x for all N and x
  have hmono : ∀ (N : ℕ) (x : ℝ), (∑ k ∈ Finset.range N, π₀ * tabooDens fZ fN fP k x) ≤ πg x := by
    intro N
    induction N with
    | zero => intro x; simp only [Finset.range_zero, Finset.sum_empty]; exact hnn_πg x
    | succ N ih =>
      intro x
      rw [Finset.sum_range_succ', add_comm]
      have hconv_bound : ∀ g : ℝ → ℝ, Measurable g → (∀ y, 0 ≤ g y) → Integrable g volume →
          (∀ y, g y ≤ πg y) →
          (∀ z, 0 < z → (∫ y in Set.Ioi (0 : ℝ), g y * fP (z - y)) ≤
            ∫ y in Set.Ioi (0 : ℝ), πg y * fP (z - y)) ∧
          (∀ z, z < 0 → (∫ y in Set.Iio (0 : ℝ), g y * fN (z - y)) ≤
            ∫ y in Set.Iio (0 : ℝ), πg y * fN (z - y)) := by
        intro g hgm hgnn hgint hgle
        constructor
        · intro z _
          have hint_g : IntegrableOn (fun y => g y * fP (z - y)) (Set.Ioi (0 : ℝ)) volume := by
            refine Integrable.mono' (hgint.integrableOn.const_mul (α * β / (α + β)))
              ((hgm.mul (hfP.1.comp (measurable_const.sub measurable_id))).aestronglyMeasurable) ?_
            refine ae_of_all _ fun y => ?_
            rw [Real.norm_of_nonneg (mul_nonneg (hgnn y) (hfP.2.1 _))]
            simpa [mul_comm] using mul_le_mul_of_nonneg_left (laplaceP_le hβ hβα (z - y)) (hgnn y)
          have hint_p : IntegrableOn (fun y => πg y * fP (z - y)) (Set.Ioi (0 : ℝ)) volume := by
            refine Integrable.mono' (hint_πg_pos.const_mul (α * β / (α + β)))
              ((hm_πg.mul (hfP.1.comp (measurable_const.sub measurable_id))).aestronglyMeasurable) ?_
            refine ae_of_all _ fun y => ?_
            rw [Real.norm_of_nonneg (mul_nonneg (hnn_πg y) (hfP.2.1 _))]
            simpa [mul_comm] using mul_le_mul_of_nonneg_left (laplaceP_le hβ hβα (z - y)) (hnn_πg y)
          exact setIntegral_mono_on hint_g hint_p measurableSet_Ioi fun y _ =>
            mul_le_mul_of_nonneg_right (hgle y) (hfP.2.1 _)
        · intro z _
          have hint_g : IntegrableOn (fun y => g y * fN (z - y)) (Set.Iio (0 : ℝ)) volume := by
            refine Integrable.mono' (hgint.integrableOn.const_mul (γ * δ / (γ + δ)))
              ((hgm.mul (hfN.1.comp (measurable_const.sub measurable_id))).aestronglyMeasurable) ?_
            refine ae_of_all _ fun y => ?_
            rw [Real.norm_of_nonneg (mul_nonneg (hgnn y) (hfN.2.1 _))]
            simpa [mul_comm] using mul_le_mul_of_nonneg_left (laplaceN_le hδ hδγ (z - y)) (hgnn y)
          have hint_p : IntegrableOn (fun y => πg y * fN (z - y)) (Set.Iio (0 : ℝ)) volume := by
            refine Integrable.mono' (hint_πg_neg.const_mul (γ * δ / (γ + δ)))
              ((hm_πg.mul (hfN.1.comp (measurable_const.sub measurable_id))).aestronglyMeasurable) ?_
            refine ae_of_all _ fun y => ?_
            rw [Real.norm_of_nonneg (mul_nonneg (hnn_πg y) (hfN.2.1 _))]
            simpa [mul_comm] using mul_le_mul_of_nonneg_left (laplaceN_le hδ hδγ (z - y)) (hnn_πg y)
          exact setIntegral_mono_on hint_g hint_p measurableSet_Iio fun y _ =>
            mul_le_mul_of_nonneg_right (hgle y) (hfN.2.1 _)
      let S : ℝ → ℝ := fun y => ∑ k ∈ Finset.range N, π₀ * tabooDens fZ fN fP k y
      have hSm : Measurable S :=
        Finset.measurable_sum _ fun k _ => measurable_const.mul (tabooDens_props hfZ hfN hfP k).1
      have hSnn : ∀ y, 0 ≤ S y := fun y =>
        Finset.sum_nonneg fun k _ => mul_nonneg hπ₀_pos.le ((tabooDens_props hfZ hfN hfP k).2.1 y)
      have hSint : Integrable S volume :=
        integrable_finsetSum _ fun k _ => (tabooDens_props hfZ hfN hfP k).2.2.const_mul π₀
      have hcb := hconv_bound S hSm hSnn hSint ih
      rcases lt_trichotomy x 0 with hx | hx | hx
      · have hnot : ¬ (0 < x) := not_lt.mpr hx.le
        have hsum_conv : (∑ k ∈ Finset.range N, π₀ * tabooDens fZ fN fP (k + 1) x) =
            ∫ y in Set.Iio (0 : ℝ), S y * fN (x - y) := by
          have hint_k : ∀ k ∈ Finset.range N,
              IntegrableOn (fun y => π₀ * tabooDens fZ fN fP k y * fN (x - y))
                (Set.Iio (0 : ℝ)) volume := fun k _ => by
            have hp := tabooDens_props hfZ hfN hfP k
            refine Integrable.mono' ((hp.2.2.integrableOn.const_mul π₀).const_mul (γ * δ / (γ + δ)))
              (((measurable_const.mul hp.1).mul
                (hfN.1.comp (measurable_const.sub measurable_id))).aestronglyMeasurable) ?_
            refine ae_of_all _ fun y => ?_
            rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hπ₀_pos.le (hp.2.1 y)) (hfN.2.1 _))]
            simpa [mul_comm] using mul_le_mul_of_nonneg_left (laplaceN_le hδ hδγ (x - y))
              (mul_nonneg hπ₀_pos.le (hp.2.1 y))
          have hfun : (fun y => S y * fN (x - y)) =
              fun y => ∑ k ∈ Finset.range N, π₀ * tabooDens fZ fN fP k y * fN (x - y) := by
            ext y; dsimp [S]; rw [Finset.sum_mul]
          rw [hfun, integral_finsetSum _ hint_k]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [tabooDens, if_neg hnot, if_pos hx, mul_assoc, integral_const_mul]
        have h0 : tabooDens fZ fN fP 0 x = fZ x := by simp [tabooDens, hx.ne]
        rw [h0, hsum_conv]
        have hstep := hnextDens x
        unfold nextDens at hstep
        rw [if_neg hnot, if_pos hx] at hstep
        linarith [hcb.2 x hx]
      · subst hx
        have h0 : tabooDens fZ fN fP 0 0 = 0 := by simp [tabooDens]
        have hk : ∀ k : ℕ, tabooDens fZ fN fP (k + 1) 0 = 0 := fun k => by simp [tabooDens]
        simp [h0, hk, πg]
      · have hsum_conv : (∑ k ∈ Finset.range N, π₀ * tabooDens fZ fN fP (k + 1) x) =
            ∫ y in Set.Ioi (0 : ℝ), S y * fP (x - y) := by
          have hint_k : ∀ k ∈ Finset.range N,
              IntegrableOn (fun y => π₀ * tabooDens fZ fN fP k y * fP (x - y))
                (Set.Ioi (0 : ℝ)) volume := fun k _ => by
            have hp := tabooDens_props hfZ hfN hfP k
            refine Integrable.mono' ((hp.2.2.integrableOn.const_mul π₀).const_mul (α * β / (α + β)))
              (((measurable_const.mul hp.1).mul
                (hfP.1.comp (measurable_const.sub measurable_id))).aestronglyMeasurable) ?_
            refine ae_of_all _ fun y => ?_
            rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hπ₀_pos.le (hp.2.1 y)) (hfP.2.1 _))]
            simpa [mul_comm] using mul_le_mul_of_nonneg_left (laplaceP_le hβ hβα (x - y))
              (mul_nonneg hπ₀_pos.le (hp.2.1 y))
          have hfun : (fun y => S y * fP (x - y)) =
              fun y => ∑ k ∈ Finset.range N, π₀ * tabooDens fZ fN fP k y * fP (x - y) := by
            ext y; dsimp [S]; rw [Finset.sum_mul]
          rw [hfun, integral_finsetSum _ hint_k]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [tabooDens, if_pos hx, mul_assoc, integral_const_mul]
        have h0 : tabooDens fZ fN fP 0 x = fZ x := by simp [tabooDens, hx.ne']
        rw [h0, hsum_conv]
        have hstep := hnextDens x
        unfold nextDens at hstep
        rw [if_pos hx] at hstep
        linarith [hcb.1 x hx]
  -- Deduce Summable (∫ tabooDens k), ∑' retProb = 1, Summable (k * retProb k)
  have hsum_taboo_int : Summable (fun k : ℕ => ∫ x, tabooDens fZ fN fP k x) := by
    refine summable_of_sum_range_le
      (fun k => integral_nonneg (tabooDens_props hfZ hfN hfP k).2.1)
      (c := (1 - π₀) / π₀) fun N => ?_
    have hint_S : Integrable (fun x => ∑ k ∈ Finset.range N, π₀ * tabooDens fZ fN fP k x) volume :=
      integrable_finsetSum _ fun k _ => (tabooDens_props hfZ hfN hfP k).2.2.const_mul π₀
    have hle : (∫ x, ∑ k ∈ Finset.range N, π₀ * tabooDens fZ fN fP k x) ≤ ∫ x, πg x :=
      integral_mono hint_S hint_πg (hmono N)
    rw [integral_finsetSum _ fun k _ => (tabooDens_props hfZ hfN hfP k).2.2.const_mul π₀, hint_πg_val] at hle
    have hmul : π₀ * ∑ k ∈ Finset.range N, ∫ x, tabooDens fZ fN fP k x ≤ 1 - π₀ := by
      rw [Finset.mul_sum]
      simpa [integral_const_mul] using hle
    rw [le_div_iff₀' hπ₀_pos]
    exact hmul
  have hsum1 : (∑' k : ℕ, retProb fZ fN fP k) = 1 := by
    have hlim1 : Tendsto (fun k => ∑ j ∈ Finset.range (k + 2), retProb fZ fN fP j)
        atTop (nhds (∑' j : ℕ, retProb fZ fN fP j)) :=
      (summable_retProb hfZ hfN hfP).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
    have hlim2 : Tendsto (fun k => ∑ j ∈ Finset.range (k + 2), retProb fZ fN fP j)
        atTop (nhds 1) := by
      have hrew : (fun k => ∑ j ∈ Finset.range (k + 2), retProb fZ fN fP j) =
          fun k => 1 - ∫ x, tabooDens fZ fN fP k x := by
        ext k; linarith [taboo_mass_telescope hfZ hfN hfP k]
      rw [hrew]
      simpa using tendsto_const_nhds.sub hsum_taboo_int.tendsto_atTop_zero
    exact tendsto_nhds_unique hlim1 hlim2
  have hfin : Summable (fun k : ℕ => (k : ℝ) * retProb fZ fN fP k) := by
    have hret_nn := retProb_nonneg hfZ hfN hfP
    have hret_sum := summable_retProb hfZ hfN hfP
    have henn_eq : (∑' m : ℕ, ((m + 1 : ℕ) : ENNReal) * ENNReal.ofReal (retProb fZ fN fP (m + 2))) =
        ENNReal.ofReal (∑' k : ℕ, ∫ x, tabooDens fZ fN fP k x) := by
      rw [← ennreal_tsum_tail_eq (fun m => ENNReal.ofReal (retProb fZ fN fP (m + 2)))]
      have htail : ∀ k : ℕ, (∑' j : ℕ, ENNReal.ofReal (retProb fZ fN fP (j + k + 2))) =
          ENNReal.ofReal (∫ x, tabooDens fZ fN fP k x) := by
        intro k
        rw [integral_tabooDens_eq_tsum_tail hfZ hfN hfP hsum1 k]
        have hsj : Summable (fun j : ℕ => retProb fZ fN fP (j + k + 2)) :=
          (hret_sum.comp_injective (add_left_injective (k + 2))).congr fun j => by
            simp only [Function.comp_apply, add_assoc]
        exact (ENNReal.ofReal_tsum_of_nonneg (fun j => hret_nn _) hsj).symm
      simp_rw [htail]
      exact (ENNReal.ofReal_tsum_of_nonneg
        (fun k => integral_nonneg (tabooDens_props hfZ hfN hfP k).2.1) hsum_taboo_int).symm
    have hsum_m1 : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * retProb fZ fN fP (m + 2)) := by
      have htr : Summable (fun m : ℕ =>
          (((m + 1 : ℕ) : ENNReal) * ENNReal.ofReal (retProb fZ fN fP (m + 2))).toReal) :=
        ENNReal.summable_toReal (by rw [henn_eq]; exact ENNReal.ofReal_ne_top)
      refine htr.congr fun m => ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (hret_nn _))]
    have hsum_shift : Summable (fun m : ℕ => ((m + 2 : ℕ) : ℝ) * retProb fZ fN fP (m + 2)) := by
      have hfun : (fun m : ℕ => ((m + 2 : ℕ) : ℝ) * retProb fZ fN fP (m + 2)) =
          fun m => ((m + 1 : ℕ) : ℝ) * retProb fZ fN fP (m + 2) + retProb fZ fN fP (m + 2) := by
        ext m; push_cast; ring
      rw [hfun]
      exact hsum_m1.add (hret_sum.comp_injective (add_left_injective 2))
    exact (summable_nat_add_iff 2).mp hsum_shift
  -- Identify renewal stationary law with (π₀, πg)
  set μRet : ℝ := ∑' k : ℕ, (k : ℝ) * retProb fZ fN fP k
  set π₀_ren : ℝ := μRet⁻¹
  set πg_ren : ℝ → ℝ := fun x => π₀_ren * ∑' k : ℕ, tabooDens fZ fN fP k x
  obtain ⟨_, hint_πg_ren, _, hatom_ren, _, _⟩ :=
    part2_stationary hfZ hfN hfP hsum1 hfin
  obtain ⟨h2le, _, htsum_r⟩ := tsum_integral_tabooDens hfZ hfN hfP hsum1 hfin
  have hμ_pos : 0 < μRet := by linarith
  let gInf : ℝ → ℝ := fun x => π₀ * ∑' k : ℕ, tabooDens fZ fN fP k x
  have hgInf_le : ∀ x : ℝ, gInf x ≤ πg x := by
    intro x
    have hsumx : Summable (fun k : ℕ => π₀ * tabooDens fZ fN fP k x) :=
      summable_of_sum_range_le
        (fun k => mul_nonneg hπ₀_pos.le ((tabooDens_props hfZ hfN hfP k).2.1 x))
        (c := πg x) (fun N => hmono N x)
    have hle : (∑' k : ℕ, π₀ * tabooDens fZ fN fP k x) ≤ πg x :=
      hsumx.tsum_le_of_sum_range_le fun N => hmono N x
    rwa [tsum_mul_left] at hle
  have hgInf_eq_scale : gInf = fun x => (π₀ * μRet) * πg_ren x := by
    ext x; dsimp [gInf, πg_ren, π₀_ren]
    field_simp [hμ_pos.ne']
  have hint_gInf : Integrable gInf volume := by
    rw [hgInf_eq_scale]; exact hint_πg_ren.const_mul _
  have hnextAtom_gInf : nextAtom fN fP gInf = π₀ := by
    have hscale : nextAtom fN fP gInf = (π₀ * μRet) * nextAtom fN fP πg_ren := by
      unfold nextAtom
      rw [hgInf_eq_scale]
      simp only [mul_assoc, integral_const_mul, mul_add]
    have hμ_ne : (∑' k : ℕ, (k : ℝ) * retProb fZ fN fP k) ≠ 0 := hμ_pos.ne'
    rw [hscale, hatom_ren]
    change (π₀ * (∑' k : ℕ, (k : ℝ) * retProb fZ fN fP k)) *
      (∑' k : ℕ, (k : ℝ) * retProb fZ fN fP k)⁻¹ = π₀
    field_simp [hμ_ne]
  let rdiff : ℝ → ℝ := fun x => πg x - gInf x
  have hrdiff_nn : ∀ x, 0 ≤ rdiff x := fun x => sub_nonneg.mpr (hgInf_le x)
  have hrdiff_int : Integrable rdiff volume := hint_πg.sub hint_gInf
  have hnextAtom_rdiff : nextAtom fN fP rdiff = 0 := by
    have hsub : nextAtom fN fP rdiff = nextAtom fN fP πg - nextAtom fN fP gInf := by
      unfold nextAtom
      have hint_P1 : IntegrableOn (fun y => πg y * ∫ u in Set.Iic (-y), fP u) (Set.Ioi (0 : ℝ)) volume :=
        integrableOn_absP hfP hm_πg hnn_πg hint_πg
      have hint_P2 : IntegrableOn (fun y => gInf y * ∫ u in Set.Iic (-y), fP u) (Set.Ioi (0 : ℝ)) volume := by
        refine Integrable.mono' hint_gInf.integrableOn
          (hint_gInf.aestronglyMeasurable.mul (measurable_absP_real hfP).aestronglyMeasurable).restrict ?_
        refine ae_of_all _ fun y => ?_
        have hgnn : 0 ≤ gInf y := mul_nonneg hπ₀_pos.le
          (tsum_nonneg fun k => (tabooDens_props hfZ hfN hfP k).2.1 y)
        have h0 : 0 ≤ ∫ u in Set.Iic (-y), fP u := integral_nonneg fun u => hfP.2.1 u
        have h1 : (∫ u in Set.Iic (-y), fP u) ≤ 1 := by
          calc (∫ u in Set.Iic (-y), fP u)
            ≤ ∫ u, fP u := setIntegral_le_integral hfP.2.2.1 (ae_of_all _ hfP.2.1)
          _ = 1 := hfP.2.2.2
        rw [Real.norm_of_nonneg (mul_nonneg hgnn h0)]
        nlinarith
      have hint_N1 : IntegrableOn (fun y => πg y * ∫ u in Set.Ici (-y), fN u) (Set.Iio (0 : ℝ)) volume :=
        integrableOn_absN hfN hm_πg hnn_πg hint_πg
      have hint_N2 : IntegrableOn (fun y => gInf y * ∫ u in Set.Ici (-y), fN u) (Set.Iio (0 : ℝ)) volume := by
        refine Integrable.mono' hint_gInf.integrableOn
          (hint_gInf.aestronglyMeasurable.mul (measurable_absN_real hfN).aestronglyMeasurable).restrict ?_
        refine ae_of_all _ fun y => ?_
        have hgnn : 0 ≤ gInf y := mul_nonneg hπ₀_pos.le
          (tsum_nonneg fun k => (tabooDens_props hfZ hfN hfP k).2.1 y)
        have h0 : 0 ≤ ∫ u in Set.Ici (-y), fN u := integral_nonneg fun u => hfN.2.1 u
        have h1 : (∫ u in Set.Ici (-y), fN u) ≤ 1 := by
          calc (∫ u in Set.Ici (-y), fN u)
            ≤ ∫ u, fN u := setIntegral_le_integral hfN.2.2.1 (ae_of_all _ hfN.2.1)
          _ = 1 := hfN.2.2.2
        rw [Real.norm_of_nonneg (mul_nonneg hgnn h0)]
        nlinarith
      have hP_sub : (∫ y in Set.Ioi (0 : ℝ), rdiff y * ∫ u in Set.Iic (-y), fP u) =
          (∫ y in Set.Ioi (0 : ℝ), πg y * ∫ u in Set.Iic (-y), fP u) -
          (∫ y in Set.Ioi (0 : ℝ), gInf y * ∫ u in Set.Iic (-y), fP u) := by
        have hfun : (fun y => rdiff y * ∫ u in Set.Iic (-y), fP u) =
            fun y => πg y * (∫ u in Set.Iic (-y), fP u) - gInf y * ∫ u in Set.Iic (-y), fP u := by
          ext y; dsimp [rdiff]; ring
        rw [hfun, integral_sub hint_P1 hint_P2]
      have hN_sub : (∫ y in Set.Iio (0 : ℝ), rdiff y * ∫ u in Set.Ici (-y), fN u) =
          (∫ y in Set.Iio (0 : ℝ), πg y * ∫ u in Set.Ici (-y), fN u) -
          (∫ y in Set.Iio (0 : ℝ), gInf y * ∫ u in Set.Ici (-y), fN u) := by
        have hfun : (fun y => rdiff y * ∫ u in Set.Ici (-y), fN u) =
            fun y => πg y * (∫ u in Set.Ici (-y), fN u) - gInf y * ∫ u in Set.Ici (-y), fN u := by
          ext y; dsimp [rdiff]; ring
        rw [hfun, integral_sub hint_N1 hint_N2]
      rw [hP_sub, hN_sub]; ring
    rw [hsub, hnextAtom, hnextAtom_gInf, sub_self]
  have hrdiff_ae_zero : ∀ᵐ x : ℝ ∂volume, rdiff x = 0 := by
    unfold nextAtom at hnextAtom_rdiff
    have hP0 : (∫ y in Set.Ioi (0 : ℝ), rdiff y * ∫ u in Set.Iic (-y), fP u) = 0 := by
      have h1 : 0 ≤ ∫ y in Set.Ioi (0 : ℝ), rdiff y * ∫ u in Set.Iic (-y), fP u :=
        integral_nonneg fun y => mul_nonneg (hrdiff_nn y) (integral_nonneg fun u => hfP.2.1 u)
      have h2 : 0 ≤ ∫ y in Set.Iio (0 : ℝ), rdiff y * ∫ u in Set.Ici (-y), fN u :=
        integral_nonneg fun y => mul_nonneg (hrdiff_nn y) (integral_nonneg fun u => hfN.2.1 u)
      linarith
    have hN0 : (∫ y in Set.Iio (0 : ℝ), rdiff y * ∫ u in Set.Ici (-y), fN u) = 0 := by
      have h1 : 0 ≤ ∫ y in Set.Ioi (0 : ℝ), rdiff y * ∫ u in Set.Iic (-y), fP u :=
        integral_nonneg fun y => mul_nonneg (hrdiff_nn y) (integral_nonneg fun u => hfP.2.1 u)
      have h2 : 0 ≤ ∫ y in Set.Iio (0 : ℝ), rdiff y * ∫ u in Set.Ici (-y), fN u :=
        integral_nonneg fun y => mul_nonneg (hrdiff_nn y) (integral_nonneg fun u => hfN.2.1 u)
      linarith
    refine ae_of_ae_Ioi_Iio ?_ ?_
    · have hint_rP : IntegrableOn (fun y => rdiff y * ∫ u in Set.Iic (-y), fP u)
          (Set.Ioi (0 : ℝ)) volume := by
        refine Integrable.mono' hrdiff_int.integrableOn
          (hrdiff_int.aestronglyMeasurable.mul (measurable_absP_real hfP).aestronglyMeasurable).restrict ?_
        refine ae_of_all _ fun y => ?_
        have h0 : 0 ≤ ∫ u in Set.Iic (-y), fP u := integral_nonneg fun u => hfP.2.1 u
        have h1 : (∫ u in Set.Iic (-y), fP u) ≤ 1 := by
          calc (∫ u in Set.Iic (-y), fP u)
            ≤ ∫ u, fP u := setIntegral_le_integral hfP.2.2.1 (ae_of_all _ hfP.2.1)
          _ = 1 := hfP.2.2.2
        rw [Real.norm_of_nonneg (mul_nonneg (hrdiff_nn y) h0)]
        nlinarith [hrdiff_nn y]
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun y => mul_nonneg (hrdiff_nn y) (integral_nonneg fun u => hfP.2.1 u))
        hint_rP).mp hP0
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae0] with y hy hzy
      have hpos_abs : 0 < ∫ u in Set.Iic (-y), fP u := by
        rw [laplaceP_abs hβ hβα (Set.mem_Ioi.mp hy)]; positivity
      exact (mul_eq_zero.mp hzy).resolve_right hpos_abs.ne'
    · have hint_rN : IntegrableOn (fun y => rdiff y * ∫ u in Set.Ici (-y), fN u)
          (Set.Iio (0 : ℝ)) volume := by
        refine Integrable.mono' hrdiff_int.integrableOn
          (hrdiff_int.aestronglyMeasurable.mul (measurable_absN_real hfN).aestronglyMeasurable).restrict ?_
        refine ae_of_all _ fun y => ?_
        have h0 : 0 ≤ ∫ u in Set.Ici (-y), fN u := integral_nonneg fun u => hfN.2.1 u
        have h1 : (∫ u in Set.Ici (-y), fN u) ≤ 1 := by
          calc (∫ u in Set.Ici (-y), fN u)
            ≤ ∫ u, fN u := setIntegral_le_integral hfN.2.2.1 (ae_of_all _ hfN.2.1)
          _ = 1 := hfN.2.2.2
        rw [Real.norm_of_nonneg (mul_nonneg (hrdiff_nn y) h0)]
        nlinarith [hrdiff_nn y]
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun y => mul_nonneg (hrdiff_nn y) (integral_nonneg fun u => hfN.2.1 u))
        hint_rN).mp hN0
      filter_upwards [ae_restrict_mem measurableSet_Iio, hae0] with y hy hzy
      have hpos_abs : 0 < ∫ u in Set.Ici (-y), fN u := by
        rw [laplaceN_abs hδ hδγ (Set.mem_Iio.mp hy)]; positivity
      exact (mul_eq_zero.mp hzy).resolve_right hpos_abs.ne'
  have hgInf_ae_πg : ∀ᵐ x : ℝ ∂volume, gInf x = πg x := by
    filter_upwards [hrdiff_ae_zero] with x hx
    dsimp [rdiff] at hx; linarith
  have hint_gInf_val : (∫ x, gInf x) = π₀ * (μRet - 1) := by
    have hof : ENNReal.ofReal (∫ x, gInf x) = ENNReal.ofReal (π₀ * (μRet - 1)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_gInf
        (ae_of_all _ fun x => mul_nonneg hπ₀_pos.le
          (tsum_nonneg fun k => (tabooDens_props hfZ hfN hfP k).2.1 x))]
      have hfun : ∀ x, ENNReal.ofReal (gInf x) =
          ∑' k : ℕ, ENNReal.ofReal (π₀ * tabooDens fZ fN fP k x) := by
        intro x
        have hsumx : Summable (fun k : ℕ => π₀ * tabooDens fZ fN fP k x) :=
          summable_of_sum_range_le
            (fun k => mul_nonneg hπ₀_pos.le ((tabooDens_props hfZ hfN hfP k).2.1 x))
            (c := πg x) (fun N => hmono N x)
        dsimp [gInf]
        rw [← tsum_mul_left]
        exact ENNReal.ofReal_tsum_of_nonneg
          (fun k => mul_nonneg hπ₀_pos.le ((tabooDens_props hfZ hfN hfP k).2.1 x)) hsumx
      simp_rw [hfun]
      have hm_k : ∀ k : ℕ, AEMeasurable
          (fun x : ℝ => ENNReal.ofReal (π₀ * tabooDens fZ fN fP k x)) volume := fun k =>
        (measurable_const.mul (tabooDens_props hfZ hfN hfP k).1).ennreal_ofReal.aemeasurable
      rw [lintegral_tsum hm_k]
      have hterm : ∀ k : ℕ, (∫⁻ x, ENNReal.ofReal (π₀ * tabooDens fZ fN fP k x)) =
          ENNReal.ofReal (π₀ * ∫ x, tabooDens fZ fN fP k x) := by
        intro k
        have hp := tabooDens_props hfZ hfN hfP k
        have h := lintegral_ofReal_set_eq (fun x => mul_nonneg hπ₀_pos.le (hp.2.1 x))
          (hp.2.2.const_mul π₀) Set.univ
        simpa [integral_const_mul] using h
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun k => mul_nonneg hπ₀_pos.le (integral_nonneg (tabooDens_props hfZ hfN hfP k).2.1))
        (hsum_taboo_int.mul_left π₀), tsum_mul_left, htsum_r]
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun x => mul_nonneg hπ₀_pos.le
        (tsum_nonneg fun k => (tabooDens_props hfZ hfN hfP k).2.1 x))
      (mul_nonneg hπ₀_pos.le (by linarith))).mp hof
  have hπ₀_eq : π₀_ren = π₀ := by
    have heq : π₀ * (μRet - 1) = 1 - π₀ := by
      rw [← hint_gInf_val, integral_congr_ae hgInf_ae_πg, hint_πg_val]
    have hmul : π₀ * μRet = 1 := by linarith
    dsimp [π₀_ren]
    exact (eq_inv_of_mul_eq_one_left hmul).symm
  have hπg_ren_ae : ∀ᵐ x : ℝ ∂volume, πg_ren x = πg x := by
    filter_upwards [hgInf_ae_πg] with x hx
    dsimp [πg_ren, gInf] at hx ⊢
    rwa [hπ₀_eq]
  have haper := part3_aperiodic hβ hβα hδ hδγ hqP hqN hq
  have hconv := (part2_full fZ fN fP hfZ hfN hfP hsum1 hfin).2.2.2 haper.1 haper.2
  have hconv_atom : Tendsto (atomMass fZ fN fP) atTop (nhds π₀) := by
    have h1 : Tendsto (atomMass fZ fN fP) atTop (nhds π₀_ren) := hconv.1
    rwa [hπ₀_eq] at h1
  have hconv_L1 : Tendsto (fun n => ∫ x, |walkDens fZ fN fP n x - πg x|) atTop (nhds 0) := by
    have hEq : (fun n => ∫ x, |walkDens fZ fN fP n x - πg x|) =
        fun n => ∫ x, |walkDens fZ fN fP n x - πg_ren x| := by
      ext n
      refine integral_congr_ae ?_
      filter_upwards [hπg_ren_ae] with x hx
      rw [hx]
    rw [hEq]
    exact hconv.2
  exact ⟨hfZ, hfN, hfP, hprob, hstat, hconv_atom, hconv_L1⟩

end MO313378C2Proof

theorem OMA.solution : type_of% @OMA.S_mo_313378_c2.main :=
  ⟨MO313378C2Proof.part1_full, MO313378C2Proof.part2_full, MO313378C2Proof.part3_full⟩
