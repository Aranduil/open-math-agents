import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-
The weight on the circle is a positive combination of products of squared Fejér kernels,
with arguments x and M*x. Its Fourier modes give an exact integral over each of the thirteen
fixed bad sets. A trigonometric majorant bounds the bad mass for every further speed.
The integer certificates check the coefficient errors and uniform slope bounds.
-/

open MeasureTheory Set
open scoped Real

namespace RunnerBadMoment

/-- Times at which the multiple `v • t` is closer than `d` to zero. -/
def bad (d : ℝ) (v : ℕ) : Set UnitAddCircle := {t | ‖v • t‖ < d}

/-- The real part of an integer-frequency character of the unit circle. -/
noncomputable def cosMonomial (n : ℤ) (t : UnitAddCircle) : ℝ := (fourier n t).re

@[simp] theorem cosMonomial_coe (n : ℤ) (t : ℝ) :
    cosMonomial n (t : UnitAddCircle) = Real.cos (2 * π * n * t) := by
  unfold cosMonomial
  rw [fourier_coe_apply]
  norm_num [Complex.exp_re, Complex.mul_re, Complex.mul_im]

@[simp] theorem measurableSet_bad (d : ℝ) (v : ℕ) : MeasurableSet (bad d v) :=
  isOpen_lt (continuous_nsmul v).norm continuous_const |>.measurableSet

private theorem fourier_translate (n : ℤ) (t u : UnitAddCircle) :
    fourier n (t + u) = fourier n t * fourier n u := by
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

private theorem badCharacter_integrable (d : ℝ) (v : ℕ) (n : ℤ) :
    Integrable ((bad d v).indicator (fourier n : UnitAddCircle → ℂ)) :=
  (fourier n).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) |>.indicator (measurableSet_bad d v)

/-- A character has zero bad moment unless its frequency is divisible by the speed. -/
theorem integral_cos_bad_of_not_dvd (d : ℝ) {v : ℕ} (hv : v ≠ 0) {n : ℤ}
    (hn : ¬ (v : ℤ) ∣ n) :
    ∫ t : UnitAddCircle, (bad d v).indicator (cosMonomial n) t = 0 := by
  let u : UnitAddCircle := ((1 / (v : ℝ) : ℝ) : UnitAddCircle)
  have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hu : v • u = 0 := by
    change v • ((1 / (v : ℝ) : ℝ) : UnitAddCircle) = 0
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    simp [hvR]
  have hu' : fourier n u ≠ 1 := by
    intro heq
    have e : AddCircle.toCircle (n • u) = AddCircle.toCircle (0 : UnitAddCircle) := by
      apply Subtype.ext
      simpa only [← fourier_apply, fourier_zero'] using heq
    have e0 := AddCircle.injective_toCircle (one_ne_zero : (1 : ℝ) ≠ 0) e
    change n • ((1 / (v : ℝ) : ℝ) : UnitAddCircle) = 0 at e0
    rw [← QuotientAddGroup.mk_zsmul, AddCircle.coe_eq_zero_iff] at e0
    rcases e0 with ⟨k, hk⟩
    simp only [zsmul_eq_mul, mul_one, one_div] at hk
    apply hn
    refine ⟨k, ?_⟩
    exact_mod_cast (eq_div_iff_mul_eq hvR).mp hk |>.symm.trans (mul_comm _ _)
  let f : UnitAddCircle → ℂ := (bad d v).indicator (fourier n)
  have hshift (t : UnitAddCircle) : f (t + u) = fourier n u * f t := by
    have hbad : (t + u) ∈ bad d v ↔ t ∈ bad d v := by simp [bad, smul_add, hu]
    by_cases ht : t ∈ bad d v
    · simp only [f, indicator_of_mem ht, indicator_of_mem (hbad.mpr ht), fourier_translate, mul_comm]
    · simp only [f, indicator_of_notMem ht, indicator_of_notMem (hbad.not.mpr ht), mul_zero]
  have hI : (∫ t, f t) = fourier n u * (∫ t, f t) := by
    calc
      (∫ t, f t) = ∫ t, f (t + u) := (integral_add_right_eq_self f u).symm
      _ = ∫ t, fourier n u * f t := integral_congr_ae (Filter.Eventually.of_forall hshift)
      _ = _ := integral_const_mul _ _
  have hzero : (∫ t, f t) = 0 := by
    by_contra hne
    apply hu'
    apply mul_right_cancel₀ hne
    simpa only [one_mul] using hI.symm
  have hconvert : (∫ t, (f t).re) = (∫ t, f t).re :=
    integral_re (show Integrable f from badCharacter_integrable d v n)
  have heq : (fun t => (f t).re) = (bad d v).indicator (cosMonomial n) := by
    funext t
    by_cases ht : t ∈ bad d v <;> simp [f, cosMonomial, ht]
  rw [heq] at hconvert
  simpa only [hzero, Complex.zero_re] using hconvert

/-- If the frequency is a multiple of the speed, the covering map reduces the bad moment
  to speed one. -/
theorem integral_cos_bad_mul (d : ℝ) {v : ℕ} (hv : v ≠ 0) (k : ℤ) :
    (∫ t : UnitAddCircle, (bad d v).indicator (cosMonomial ((v : ℤ) * k)) t) =
    ∫ t : UnitAddCircle, (bad d 1).indicator (cosMonomial k) t := by
  by_cases hv1 : v = 1
  · subst v
    simp
  let f : UnitAddCircle → ℝ := (bad d 1).indicator (cosMonomial k)
  have hv' : 1 < |(v : ℤ)| := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (show 1 < v by omega)
  have hpres : MeasurePreserving (fun t : UnitAddCircle => (v : ℤ) • t) volume volume :=
    (AddCircle.ergodic_zsmul hv').toMeasurePreserving
  have hmeas : StronglyMeasurable f :=
    ((Complex.continuous_re.comp (fourier k).continuous).measurable.indicator
      (measurableSet_bad d 1)).stronglyMeasurable
  have h := integral_map_of_stronglyMeasurable (μ := volume) hpres.measurable hmeas
  rw [hpres.map_eq] at h
  have hf : ∀ t : UnitAddCircle,
      (bad d v).indicator (cosMonomial ((v : ℤ) * k)) t = f ((v : ℤ) • t) := by
    intro t
    have heq : cosMonomial ((v : ℤ) * k) t = cosMonomial k ((v : ℤ) • t) := by
      simp only [cosMonomial, fourier_apply, ← mul_smul, mul_comm k]
    have hmem : (v : ℤ) • t ∈ bad d 1 ↔ t ∈ bad d v := by simp [bad]
    by_cases ht : t ∈ bad d v
    · simpa only [f, indicator_of_mem ht, indicator_of_mem (hmem.mpr ht)] using heq
    · simp only [f, indicator_of_notMem ht, indicator_of_notMem (hmem.not.mpr ht)]
  simp_rw [hf]
  exact h.symm

/-- At speed one the bad Fourier coefficient is the cosine integral over `(-d,d)`. -/
theorem integral_cos_bad_one (d : ℝ) (hd : 0 < d) (hd' : d ≤ 1 / 2) (n : ℤ) :
    (∫ t : UnitAddCircle, (bad d 1).indicator (cosMonomial n) t) =
    ∫ t in -d..d, Real.cos (2 * π * n * t) := by
  rw [← UnitAddCircle.integral_preimage (-1 / 2)]
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
  have hpt : ∀ x ∈ Ioc (-1 / 2 : ℝ) (1 / 2),
      (bad d 1).indicator (cosMonomial n) (x : UnitAddCircle) =
        (Ioo (-d) d).indicator (fun t => Real.cos (2 * π * n * t)) x := by
    intro x hx
    have hnorm : ‖(x : UnitAddCircle)‖ = |x| :=
      (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by
        simp only [abs_one, abs_le]; exact ⟨by linarith [hx.1], hx.2⟩)
    have hmem : (x : UnitAddCircle) ∈ bad d 1 ↔ x ∈ Ioo (-d) d := by
      simp only [bad, mem_ofPred_eq, one_nsmul, hnorm, abs_lt, mem_Ioo]
    by_cases h : x ∈ Ioo (-d) d
    · simp only [indicator_of_mem h, indicator_of_mem (hmem.mpr h), cosMonomial_coe]
    · simp only [indicator_of_notMem h, indicator_of_notMem (hmem.not.mpr h)]
  rw [setIntegral_congr_fun measurableSet_Ioc hpt, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr]
  · rw [restrict_Ioo_eq_restrict_Ioc, intervalIntegral.integral_of_le (by linarith)]
  · exact fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Closed form of the speed-one bad Fourier coefficient, including the constant term. -/
theorem integral_cos_bad_one_eq (d : ℝ) (hd : 0 < d) (hd' : d ≤ 1 / 2) (n : ℤ) :
    (∫ t : UnitAddCircle, (bad d 1).indicator (cosMonomial n) t) =
      if n = 0 then 2 * d else Real.sin (2 * π * n * d) / (π * n) := by
  rw [integral_cos_bad_one d hd hd' n]
  split_ifs with hn
  · subst n
    simp
    ring
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have h : (2 * π * n : ℝ) ≠ 0 := by positivity
    rw [intervalIntegral.integral_comp_mul_left Real.cos h, integral_cos]
    rw [show (2 * π * n) * -d = -((2 * π * n) * d) by ring, Real.sin_neg]
    simp only [smul_eq_mul]
    field_simp [Real.pi_ne_zero, hn']
    ring

/-- The exact bad moment for any positive speed and integer frequency. -/
theorem integral_cos_bad (d : ℝ) (hd : 0 < d) (hd' : d ≤ 1 / 2)
    {v : ℕ} (hv : v ≠ 0) (n : ℤ) :
    (∫ t : UnitAddCircle, (bad d v).indicator (cosMonomial n) t) =
      if (v : ℤ) ∣ n then
        if n = 0 then 2 * d else
          Real.sin (2 * π * ↑(n / (v : ℤ)) * d) / (π * ↑(n / (v : ℤ)))
      else 0 := by
  by_cases hdiv : (v : ℤ) ∣ n
  · rw [if_pos hdiv]
    have hvZ : (v : ℤ) ≠ 0 := by exact_mod_cast hv
    obtain ⟨k, rfl⟩ := hdiv
    rw [integral_cos_bad_mul d hv k, integral_cos_bad_one_eq d hd hd',
      Int.mul_ediv_cancel_left _ hvZ]
    simp [hv]
  · rw [if_neg hdiv, integral_cos_bad_of_not_dvd d hv hdiv]

/-- The same moment in real-time coordinates over a period. -/
theorem intervalIntegral_cos_bad (d : ℝ) (v : ℕ) (n : ℤ) :
    (∫ t in (0 : ℝ)..1,
      {x : ℝ | ‖(((v : ℝ) * x : ℝ) : UnitAddCircle)‖ < d}.indicator
        (fun x => Real.cos (2 * π * n * x)) t) =
    ∫ t : UnitAddCircle, (bad d v).indicator (cosMonomial n) t := by
  rw [← UnitAddCircle.intervalIntegral_preimage 0]
  simp only [zero_add]
  apply intervalIntegral.integral_congr
  intro t _
  have hmem : t ∈ {x : ℝ | ‖(((v : ℝ) * x : ℝ) : UnitAddCircle)‖ < d} ↔
      (t : UnitAddCircle) ∈ bad d v := by
    change ‖(((v : ℝ) * t : ℝ) : UnitAddCircle)‖ < d ↔ ‖v • (t : UnitAddCircle)‖ < d
    rw [← nsmul_eq_mul, QuotientAddGroup.mk_nsmul]
  by_cases ht : (t : UnitAddCircle) ∈ bad d v
  · simp only [indicator_of_mem ht, indicator_of_mem (hmem.mpr ht), cosMonomial_coe]
  · simp only [indicator_of_notMem ht, indicator_of_notMem (hmem.not.mpr ht)]

end RunnerBadMoment

open MeasureTheory
open scoped BigOperators

namespace RunnerTorus

noncomputable def probability : Measure UnitAddCircle := AddCircle.haarAddCircle

instance : IsProbabilityMeasure probability :=
  inferInstanceAs (IsProbabilityMeasure (@AddCircle.haarAddCircle 1 _))

def badSet (v : ℕ) : Set UnitAddCircle := {x | dist (v • x) 0 < 1 / 19}

noncomputable def badMass (w : UnitAddCircle → ℝ) (v : ℕ) : ℝ :=
  ∫ x, (badSet v).indicator w x ∂probability

private theorem measurableSet_badSet (v : ℕ) : MeasurableSet (badSet v) :=
  measurableSet_lt ((continuous_nsmul v).dist continuous_const).measurable measurable_const

theorem weightedWitness {ι : Type*} [Fintype ι] (speed : ι → ℕ) (w : UnitAddCircle → ℝ)
    (hw : Integrable w probability) (hnonneg : ∀ x, 0 ≤ w x)
    (hmass : ∫ x, w x ∂probability = 1) (hbad : ∑ i, badMass w (speed i) < 1) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i, 1 / 19 ≤ dist ((t * (speed i : ℝ) : ℝ) : UnitAddCircle) 0 := by
  classical
  have witness : ∃ x : UnitAddCircle, ∀ i, 1 / 19 ≤ dist (speed i • x) 0 := by
    by_contra! h
    have hcover (x : UnitAddCircle) : w x ≤ ∑ i, (badSet (speed i)).indicator w x := by
      obtain ⟨i, hi⟩ := h x
      have hmember : x ∈ badSet (speed i) := hi
      calc
        w x = (badSet (speed i)).indicator w x := (Set.indicator_of_mem hmember w).symm
        _ ≤ ∑ j, (badSet (speed j)).indicator w x :=
          Finset.single_le_sum (f := fun j ↦ (badSet (speed j)).indicator w x)
            (fun _ _ ↦ Set.indicator_nonneg (fun y _ ↦ hnonneg y) x) (Finset.mem_univ i)
    have hint (i : ι) : Integrable ((badSet (speed i)).indicator w) probability :=
      hw.indicator (measurableSet_badSet (speed i))
    have hsum := integral_mono hw (integrable_finsetSum _ fun i _ ↦ hint i) hcover
    rw [hmass, integral_finsetSum _ fun i _ ↦ hint i] at hsum
    exact (not_lt_of_ge hsum) hbad
  obtain ⟨x, hx⟩ := witness
  let t := AddCircle.equivIco (p := (1 : ℝ)) (0 : ℝ) x
  have ht : ((t : ℝ) : UnitAddCircle) = x := by
    change (AddCircle.equivIco (p := (1 : ℝ)) (0 : ℝ)).symm t = x
    exact Equiv.symm_apply_apply _ _
  refine ⟨t, t.property.1, fun i ↦ ?_⟩
  simpa only [← ht, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_comm] using hx i

theorem blockWeightedWitness (m a b c d e : ℕ) (w : UnitAddCircle → ℝ)
    (hw : Integrable w probability) (hnonneg : ∀ x, 0 ≤ w x)
    (hmass : ∫ x, w x ∂probability = 1) {α β : ℝ} (hslack : α + 5 * β < 1)
    (hblock : ∑ i : Fin 13, badMass w (m - 6 + i.val) ≤ α)
    (hfree : ∀ v, v ∈ [a, b, c, d, e] → badMass w v ≤ β) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' (m - 6) 13 ++ [a, b, c, d, e],
      1 / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 := by
  classical
  let extra := [a, b, c, d, e]
  let speed : Fin 13 ⊕ Fin 5 → ℕ := Sum.elim (fun i ↦ m - 6 + i.val) (fun i ↦ extra.get i)
  have hsmall : ∑ i : Fin 5, badMass w (extra.get i) ≤ 5 * β := by
    calc
      _ ≤ ∑ _ : Fin 5, β := Finset.sum_le_sum fun i _ ↦ hfree _ (List.get_mem extra i)
      _ = _ := by simp
  have htotal : ∑ i, badMass w (speed i) < 1 := by
    rw [Fintype.sum_sum_type]
    exact lt_of_le_of_lt (add_le_add hblock hsmall) hslack
  obtain ⟨t, ht0, ht⟩ := weightedWitness speed w hw hnonneg hmass htotal
  refine ⟨t, ht0, fun v hv ↦ ?_⟩
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨i, hi, hvi⟩ := List.mem_range'.mp hv
    rw [hvi, one_mul]
    exact ht (Sum.inl ⟨i, hi⟩)
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
    exact ht (Sum.inr i)

end RunnerTorus

open MeasureTheory
open scoped BigOperators

namespace RunnerTorus

private def peaks : List (ℕ × ℕ × ℕ) := [
  (8, 51, 198019), (8, 57, 524960), (8, 67, 104937), (8, 87, 109533), (8, 93, 327211),
  (9, 61, 180099), (9, 67, 187779), (9, 77, 96504), (9, 82, 174415), (9, 83, 35519),
  (10, 46, 743914), (10, 98, 855589), (11, 52, 1365196), (11, 57, 8015), (11, 87, 1201466),
  (11, 92, 1422275), (12, 57, 1020632), (12, 87, 249626), (14, 63, 1351307), (14, 68, 1228635),
  (14, 76, 1696873), (14, 81, 1222246), (17, 60, 17312), (17, 84, 110758), (18, 66, 685364),
  (18, 78, 1146681), (19, 69, 173464), (19, 75, 241982), (42, 9, 600571), (42, 135, 417733),
  (44, 10, 1517554), (44, 134, 1311398), (46, 72, 282482), (54, 35, 667455), (54, 60, 904312),
  (54, 84, 636956), (54, 109, 208486), (61, 72, 2890840), (64, 13, 2093697), (64, 14, 541371),
  (64, 130, 383900), (64, 131, 2730328), (65, 45, 1019885), (65, 99, 1358723), (68, 72, 822581),
  (69, 72, 1777542), (78, 125, 198211), (78, 128, 280979), (80, 12, 1998888), (80, 24, 1848623),
  (80, 48, 447842), (80, 59, 138833), (80, 85, 416184), (80, 96, 319156), (80, 120, 1521524),
  (80, 132, 1903703), (81, 55, 809093), (82, 53, 184145), (82, 91, 1207333), (84, 19, 27016),
  (84, 125, 375624), (91, 72, 413089), (92, 9, 1368773), (92, 134, 869202), (92, 135, 736227),
  (93, 51, 1535333), (93, 93, 1647693), (103, 29, 679940), (103, 69, 1022522), (103, 75, 1420247),
  (103, 115, 447452), (104, 30, 603055), (104, 114, 758640), (105, 18, 786184), (105, 126, 1395344),
  (106, 16, 1541689), (106, 127, 586561), (106, 128, 331386), (108, 30, 33306), (108, 114, 168133),
  (108, 126, 165482), (109, 20, 1081723), (109, 30, 592178), (109, 114, 679487), (109, 115, 144664),
  (109, 124, 955369), (110, 23, 775688), (110, 70, 771054), (110, 74, 637043), (110, 121, 296239),
  (112, 70, 75051), (112, 74, 396045), (113, 73, 465383), (127, 16, 365939), (127, 128, 377042),
  (128, 70, 564697), (128, 74, 129087), (129, 16, 1121909), (129, 128, 1361810), (130, 17, 998464),
  (130, 127, 930885), (138, 10, 747718), (138, 134, 250966), (139, 9, 2598178), (139, 72, 2791369),
  (139, 135, 2903215), (151, 39, 1321377), (151, 105, 1013702), (152, 36, 175367), (152, 40, 445599),
  (152, 104, 156749), (153, 32, 218256), (153, 43, 1070441), (153, 101, 1580589), (153, 112, 319406),
  (154, 45, 254602), (155, 46, 914072), (155, 98, 839798), (156, 25, 1233519), (156, 119, 1455260),
  (157, 27, 181699), (158, 28, 698682), (158, 53, 245062), (158, 91, 518210), (158, 116, 312870)]

private def triangle (n : ℕ) (a : ℤ) : ℕ := n - a.natAbs

private noncomputable def modes (n : ℕ) : Finset ℤ := Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1)

private noncomputable def kernelCoeff (n : ℕ) (a : ℤ) : ℝ :=
  (∑ k ∈ modes n, (triangle n k * triangle n (a - k) : ℕ)) /
    ((∑ k ∈ modes n, triangle n k ^ 2 : ℕ) : ℝ)

private noncomputable def mixtureCoeff (a b : ℤ) : ℝ :=
  (peaks.map fun p ↦ (p.2.2 : ℝ) / 100000000 *
    Real.cos (2 * Real.pi * ((a : ℝ) * p.1 / 320 + (b : ℝ) * p.2.1 / 144))).sum

noncomputable def weightCoeff (a b : ℤ) : ℝ :=
  kernelCoeff 75 a * kernelCoeff 33 b * mixtureCoeff a b

private theorem mem_mode_rectangle (A B : ℤ) (p : ℤ × ℤ) :
    p ∈ (Finset.Icc (-A) A ×ˢ Finset.Icc 0 B).filter (fun p ↦ 0 < p.2 ∨ 0 < p.1) ↔
      ((-A ≤ p.1 ∧ p.1 ≤ A) ∧ (0 ≤ p.2 ∧ p.2 ≤ B)) ∧ (0 < p.2 ∨ 0 < p.1) := by
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem finite_positiveModes :
    {p : ℤ × ℤ | ((-148 ≤ p.1 ∧ p.1 ≤ 148) ∧ (0 ≤ p.2 ∧ p.2 ≤ 64)) ∧
      (0 < p.2 ∨ 0 < p.1)}.Finite :=
  Set.Finite.ofFinset
    ((Finset.Icc (-148 : ℤ) 148 ×ˢ Finset.Icc (0 : ℤ) 64).filter (fun p ↦ 0 < p.2 ∨ 0 < p.1))
    (mem_mode_rectangle 148 64)

private noncomputable def positiveModes : Finset (ℤ × ℤ) := finite_positiveModes.toFinset

private theorem mem_positiveModes (p : ℤ × ℤ) :
    p ∈ positiveModes ↔ ((-148 ≤ p.1 ∧ p.1 ≤ 148) ∧ (0 ≤ p.2 ∧ p.2 ≤ 64)) ∧
      (0 < p.2 ∨ 0 < p.1) := by
  exact Set.Finite.mem_toFinset finite_positiveModes

noncomputable def character (n : ℤ) (x : UnitAddCircle) : ℝ := (fourier n x).re

noncomputable def weight (m : ℕ) (x : UnitAddCircle) : ℝ :=
  1 + 2 * ∑ p ∈ positiveModes, weightCoeff p.1 p.2 * character (p.1 + p.2 * (m : ℤ)) x

set_option maxRecDepth 2000 in
private theorem mode_pos {m : ℕ} (hm : 1024 ≤ m) {p : ℤ × ℤ}
    (hp : p ∈ positiveModes) : 0 < p.1 + p.2 * (m : ℤ) := by
  rcases (mem_positiveModes p).mp hp with ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, hpos⟩
  have hm' : (1024 : ℤ) ≤ m := by exact_mod_cast hm
  have h0 : 0 ≤ p.2 * (m : ℤ) := mul_nonneg hb (by omega)
  rcases hpos with hp | hp
  · have hmul : (m : ℤ) ≤ p.2 * (m : ℤ) := by
      nlinarith [mul_nonneg (a := p.2 - 1) (b := (m : ℤ)) (by omega) (by omega)]
    omega
  · omega

private theorem continuous_character (n : ℤ) : Continuous (character n) :=
  Complex.continuous_re.comp (fourier n).continuous

theorem continuous_weight (m : ℕ) : Continuous (weight m) := by
  unfold weight
  exact continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
    continuous_const.mul (continuous_character _)))

private theorem integral_character_zero {n : ℤ} (hn : n ≠ 0) :
    ∫ x : UnitAddCircle, character n x ∂AddCircle.haarAddCircle = 0 := by
  apply integral_eq_zero_of_add_right_eq_neg (g := ((1 / 2 / (n : ℝ) : ℝ) : UnitAddCircle))
  intro x
  simpa only [character, Complex.neg_re] using
    congrArg Complex.re (fourier_add_half_inv_index hn (by norm_num : (0 : ℝ) < 1) x)

set_option maxRecDepth 2000 in
theorem weight_integral_one {m : ℕ} (hm : 1024 ≤ m) :
    ∫ x, weight m x ∂AddCircle.haarAddCircle = 1 := by
  have h (p : ℤ × ℤ) : Integrable (fun x : UnitAddCircle ↦
      weightCoeff p.1 p.2 * character (p.1 + p.2 * (m : ℤ)) x) AddCircle.haarAddCircle :=
    (continuous_const.mul (continuous_character _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold weight
  rw [integral_add (integrable_const _) ((integrable_finsetSum _ fun p _ ↦ h p).const_mul _),
    integral_const_mul, integral_finsetSum _ fun p _ ↦ h p]
  have hz (p : ℤ × ℤ) (hp : p ∈ positiveModes) :
      ∫ x : UnitAddCircle, weightCoeff p.1 p.2 * character (p.1 + p.2 * (m : ℤ)) x
        ∂AddCircle.haarAddCircle = 0 := by
    have hf := integral_character_zero (n := p.1 + p.2 * (m : ℤ)) (mode_pos hm (p := p) hp).ne'
    rw [integral_const_mul, hf, mul_zero]
  rw [Finset.sum_eq_zero hz]
  simp

end RunnerTorus
namespace RunnerTorus

private theorem probability_eq_volume : probability = (volume : Measure UnitAddCircle) := by
  rw [probability, AddCircle.volume_eq_smul_haarAddCircle]
  simp

private theorem badSet_eq (v : ℕ) : badSet v = RunnerBadMoment.bad (1 / 19) v := by
  ext x
  simp only [badSet, RunnerBadMoment.bad, Set.mem_ofPred_eq, dist_zero_right]

private theorem integral_bad_character (v : ℕ) (hv : 0 < v) (n : ℤ) :
    ∫ x, (badSet v).indicator (character n) x ∂probability =
      if (v : ℤ) ∣ n then if n = 0 then 2 / 19 else
        Real.sin (2 * Real.pi * ↑(n / (v : ℤ)) * (1 / 19)) / (Real.pi * ↑(n / (v : ℤ)))
      else 0 := by
  rw [probability_eq_volume, badSet_eq]
  have hconst : (2 : ℝ) * (1 / 19) = 2 / 19 := by ring
  change (∫ x : UnitAddCircle, (RunnerBadMoment.bad (1 / 19) v).indicator
    (RunnerBadMoment.cosMonomial n) x) = _
  simpa only [hconst] using
    RunnerBadMoment.integral_cos_bad (1 / 19) (by norm_num) (by norm_num) hv.ne' n

private noncomputable def band (j : ℤ) : ℝ :=
  Real.sin (2 * Real.pi * j * (1 / 19)) / (Real.pi * j)

private theorem badMass_of_weight {m v : ℕ} (hm : 1024 ≤ m) (hv : 0 < v) :
    badMass (weight m) v = 2 / 19 + 2 * ∑ p ∈ positiveModes,
      weightCoeff p.1 p.2 *
        (if (v : ℤ) ∣ p.1 + p.2 * (m : ℤ) then band ((p.1 + p.2 * (m : ℤ)) / v) else 0) := by
  let f (p : ℤ × ℤ) (x : UnitAddCircle) := weightCoeff p.1 p.2 * character (p.1 + p.2 * (m : ℤ)) x
  have hi (p : ℤ × ℤ) : Integrable ((badSet v).indicator (f p)) probability :=
    ((continuous_const.mul (continuous_character _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator (measurableSet_badSet v)
  have h1 : Integrable ((badSet v).indicator (character 0)) probability :=
    ((continuous_character 0).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator (measurableSet_badSet v)
  have hweight (x : UnitAddCircle) : (badSet v).indicator (weight m) x =
      (badSet v).indicator (character 0) x + 2 * ∑ p ∈ positiveModes, (badSet v).indicator (f p) x := by
    by_cases h : x ∈ badSet v <;> simp [h, f, weight, character]
  simp only [badMass, hweight]
  rw [integral_add h1 ((integrable_finsetSum _ fun p _ ↦ hi p).const_mul _),
    integral_const_mul, integral_finsetSum _ fun p _ ↦ hi p, integral_bad_character v hv 0]
  simp only [dvd_zero, if_pos]
  refine congrArg (fun r : ℝ ↦ 2 / 19 + 2 * r) (Finset.sum_congr rfl ?_)
  intro p hp
  have hterm (x : UnitAddCircle) : (badSet v).indicator (f p) x =
      weightCoeff p.1 p.2 * (badSet v).indicator (character (p.1 + p.2 * (m : ℤ))) x := by
    by_cases h : x ∈ badSet v <;> simp [h, f]
  simp only [hterm, integral_const_mul, integral_bad_character v hv,
    if_neg (mode_pos hm (p := p) hp).ne', band]

private theorem consecutive_mode {m : ℕ} (hm : 1024 ≤ m) (i : Fin 13) {p : ℤ × ℤ}
    (hp : p ∈ positiveModes) :
    ((m - 6 + i.val : ℕ) : ℤ) ∣ p.1 + p.2 * (m : ℤ) ↔ p.1 = p.2 * ((i.val : ℤ) - 6) := by
  rcases (mem_positiveModes p).mp hp with ⟨⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩, _⟩
  let k := (i.val : ℤ) - 6
  let u : ℤ := m - 6 + i.val
  have hk : -6 ≤ k ∧ k ≤ 6 := by have := i.isLt; omega
  have hu : (((m - 6 + i.val : ℕ) : ℤ)) = u := by
    simp only [u, Nat.cast_add, Nat.cast_sub (by omega : 6 ≤ m), Nat.cast_ofNat]
  have hu' : 1018 ≤ u := by omega
  rw [hu]
  constructor
  · rintro ⟨j, hj⟩
    have hj' : p.1 - p.2 * k = u * (j - p.2) := by
      have hmu : u = (m : ℤ) + k := by dsimp [u, k]; ring
      calc
        _ = (p.1 + p.2 * (m : ℤ)) - p.2 * u := by rw [hmu]; ring
        _ = _ := by rw [hj, mul_sub, mul_comm p.2 u]
    have habs : |p.1 - p.2 * k| < u := by
      have hprod : -384 ≤ p.2 * k ∧ p.2 * k ≤ 384 := by
        constructor <;> nlinarith [mul_nonneg hb (show 0 ≤ k + 6 by omega),
          mul_nonneg hb (show 0 ≤ 6 - k by omega)]
      rw [abs_lt]
      omega
    rw [hj', abs_mul, abs_of_nonneg (by omega : 0 ≤ u)] at habs
    have hzero : j - p.2 = 0 := by
      by_contra hn
      have hpos : 0 < |j - p.2| := abs_pos.mpr hn
      have hone : 1 ≤ |j - p.2| := by omega
      nlinarith [mul_nonneg (show 0 ≤ u by omega) (show 0 ≤ |j - p.2| - 1 by omega)]
    rw [hzero, mul_zero, sub_eq_zero] at hj'
    exact hj'
  · intro h
    refine ⟨p.2, ?_⟩
    have hmu : u = (m : ℤ) + k := by dsimp [u, k]; ring
    rw [h, hmu]
    ring

noncomputable def blockExpression : ℝ :=
  26 / 19 + 2 * ∑ i : Fin 13, ∑ p ∈ positiveModes,
    if p.1 = p.2 * ((i.val : ℤ) - 6) then weightCoeff p.1 p.2 * band p.2 else 0

set_option maxRecDepth 2000 in
theorem blockMass_eq {m : ℕ} (hm : 1024 ≤ m) :
    ∑ i : Fin 13, badMass (weight m) (m - 6 + i.val) = blockExpression := by
  classical
  unfold blockExpression
  have hmass (i : Fin 13) := badMass_of_weight (v := m - 6 + i.val) hm (by omega)
  simp_rw [hmass]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hconst : (∑ _i : Fin 13, (2 : ℝ) / 19) = 26 / 19 := by simp; ring
  rw [hconst]
  refine congrArg (fun z : ℝ ↦ 26 / 19 + 2 * z) (Finset.sum_congr rfl fun i _ ↦ ?_)
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  by_cases h : p.1 = p.2 * ((i.val : ℤ) - 6)
  · rw [if_pos ((consecutive_mode hm i (p := p) hp).mpr h), if_pos h]
    congr 2
    have hv : ((m - 6 + i.val : ℕ) : ℤ) ≠ 0 := by omega
    rw [h]
    have heq : p.2 * ((i.val : ℤ) - 6) + p.2 * (m : ℤ) =
        ((m - 6 + i.val : ℕ) : ℤ) * p.2 := by
      push_cast [Nat.cast_sub (by omega : 6 ≤ m)]
      ring
    rw [heq, Int.mul_ediv_cancel_left _ hv]
  · rw [if_neg ((consecutive_mode hm i (p := p) hp).not.mpr h), if_neg h, mul_zero]

end RunnerTorus
namespace RunnerTorus

private theorem character_zero : character 0 = fun _ ↦ 1 := by
  funext x
  simp [character]

private theorem character_add_index (n k : ℤ) (x : UnitAddCircle) :
    character n x * character k x = (character (n + k) x + character (n - k) x) / 2 := by
  induction x using QuotientAddGroup.induction_on with
  | _ t =>
    change RunnerBadMoment.cosMonomial n (t : UnitAddCircle) *
      RunnerBadMoment.cosMonomial k (t : UnitAddCircle) =
      (RunnerBadMoment.cosMonomial (n + k) (t : UnitAddCircle) +
        RunnerBadMoment.cosMonomial (n - k) (t : UnitAddCircle)) / 2
    simp only [RunnerBadMoment.cosMonomial_coe, Int.cast_add, Int.cast_sub]
    rw [show (2 * Real.pi * ((n : ℝ) + k) * t) = 2 * Real.pi * n * t + 2 * Real.pi * k * t by ring,
      show (2 * Real.pi * ((n : ℝ) - k) * t) = 2 * Real.pi * n * t - 2 * Real.pi * k * t by ring,
      Real.cos_add, Real.cos_sub]
    ring

private theorem integrable_continuous {f : UnitAddCircle → ℝ} (hf : Continuous f) :
    Integrable f probability :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integral_character_mul {n k : ℤ} (hn : 0 < n) (hk : 0 < k) :
    ∫ x, character n x * character k x ∂probability = if n = k then (1 : ℝ) / 2 else 0 := by
  simp_rw [character_add_index]
  rw [integral_div, integral_add (integrable_continuous (continuous_character _))
    (integrable_continuous (continuous_character _))]
  rw [probability, integral_character_zero (show n + k ≠ 0 by omega), zero_add]
  by_cases h : n = k
  · simp [h, character_zero]
  · rw [integral_character_zero (sub_ne_zero.mpr h), if_neg h, zero_div]

noncomputable def trigPolynomial (c : ℕ → ℝ) (x : UnitAddCircle) : ℝ :=
  c 0 + 2 * ∑ j ∈ Finset.Icc 1 24, c j * character j x

noncomputable def freeExpression (c : ℕ → ℝ) (m v : ℕ) : ℝ :=
  c 0 + 2 * ∑ p ∈ positiveModes, ∑ j ∈ Finset.Icc 1 24,
    if p.1 + p.2 * (m : ℤ) = (j * v : ℕ) then weightCoeff p.1 p.2 * c j else 0

private theorem character_nsmul (j v : ℕ) (x : UnitAddCircle) :
    character j (v • x) = character (j * v : ℕ) x := by
  have hsmul : j • (v • x) = (j * v) • x := by
    rw [Nat.mul_comm j v, mul_nsmul]
  simp only [character, fourier_apply, natCast_zsmul, hsmul]

set_option maxRecDepth 2000 in
theorem integral_weight_trig {m v : ℕ} (hm : 1024 ≤ m) (hv : 0 < v) (c : ℕ → ℝ) :
    ∫ x, weight m x * trigPolynomial c (v • x) ∂probability = freeExpression c m v := by
  classical
  let f (p : ℤ × ℤ) (x : UnitAddCircle) := weightCoeff p.1 p.2 * character (p.1 + p.2 * (m : ℤ)) x
  let g (j : ℕ) (x : UnitAddCircle) := c j * character (j * v : ℕ) x
  let P := positiveModes
  let J := Finset.Icc 1 24
  have hf (p : ℤ × ℤ) : Continuous (f p) := continuous_const.mul (continuous_character _)
  have hg (j : ℕ) : Continuous (g j) := continuous_const.mul (continuous_character _)
  have hs (p : ℤ × ℤ) : Integrable (f p) probability := integrable_continuous (hf p)
  have ht (j : ℕ) : Integrable (g j) probability := integrable_continuous (hg j)
  have hfg (p : ℤ × ℤ) (j : ℕ) : Integrable (fun x ↦ f p x * g j x) probability :=
    integrable_continuous ((hf p).mul (hg j))
  have hS : Integrable (fun x ↦ ∑ p ∈ P, f p x) probability := integrable_finsetSum _ fun p _ ↦ hs p
  have hT : Integrable (fun x ↦ ∑ j ∈ J, g j x) probability := integrable_finsetSum _ fun j _ ↦ ht j
  have hST : Integrable (fun x ↦ ∑ p ∈ P, ∑ j ∈ J, f p x * g j x) probability :=
    integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun j _ ↦ hfg p j
  have hexpand (x : UnitAddCircle) : weight m x * trigPolynomial c (v • x) =
      c 0 + 2 * (∑ j ∈ J, g j x) + (2 * c 0) * (∑ p ∈ P, f p x) +
      4 * ∑ p ∈ P, ∑ j ∈ J, f p x * g j x := by
    have hprod : (∑ p ∈ P, f p x) * (∑ j ∈ J, g j x) =
        ∑ p ∈ P, ∑ j ∈ J, f p x * g j x := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.mul_sum _ _ _
    simp only [weight, trigPolynomial, character_nsmul]
    change (1 + 2 * (∑ p ∈ P, f p x)) * (c 0 + 2 * ∑ j ∈ J, g j x) = _
    rw [← hprod]
    ring
  let f0 : UnitAddCircle → ℝ := fun _ ↦ c 0
  let f1 : UnitAddCircle → ℝ := fun x ↦ 2 * ∑ j ∈ J, g j x
  let f2 : UnitAddCircle → ℝ := fun x ↦ (2 * c 0) * ∑ p ∈ P, f p x
  let f3 : UnitAddCircle → ℝ := fun x ↦ 4 * ∑ p ∈ P, ∑ j ∈ J, f p x * g j x
  have h0 : Integrable f0 probability := integrable_const _
  have h1 : Integrable f1 probability := hT.const_mul _
  have h2 : Integrable f2 probability := hS.const_mul _
  have h3 : Integrable f3 probability := hST.const_mul _
  have heq : (fun x ↦ weight m x * trigPolynomial c (v • x)) = f0 + f1 + f2 + f3 := funext hexpand
  have hadd (u w : UnitAddCircle → ℝ) (hu : Integrable u probability)
      (hw : Integrable w probability) :
      integral probability (u + w) = integral probability u + integral probability w :=
    integral_add hu hw
  rw [heq, hadd _ _ ((h0.add h1).add h2) h3, hadd _ _ (h0.add h1) h2, hadd _ _ h0 h1]
  change (∫ _x, c 0 ∂probability) + (∫ x, 2 * ∑ j ∈ J, g j x ∂probability) +
    (∫ x, (2 * c 0) * ∑ p ∈ P, f p x ∂probability) +
    (∫ x, 4 * ∑ p ∈ P, ∑ j ∈ J, f p x * g j x ∂probability) = _
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [integral_finsetSum _ fun j _ ↦ ht j, integral_finsetSum _ fun p _ ↦ hs p,
    integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun j _ ↦ hfg p j]
  have hzero_f (p : ℤ × ℤ) (hp : p ∈ P) : ∫ x, f p x ∂probability = 0 := by
    dsimp only [f]
    rw [integral_const_mul, probability, integral_character_zero (mode_pos hm (p := p) hp).ne', mul_zero]
  have hzero_g (j : ℕ) (hj : j ∈ J) : ∫ x, g j x ∂probability = 0 := by
    have hjpos : 0 < j := (Finset.mem_Icc.mp hj).1
    dsimp only [g]
    rw [integral_const_mul, probability,
      integral_character_zero (show ((j * v : ℕ) : ℤ) ≠ 0 by positivity), mul_zero]
  rw [Finset.sum_eq_zero hzero_f, Finset.sum_eq_zero hzero_g]
  simp only [mul_zero, add_zero]
  simp_rw [integral_finsetSum _ fun j _ ↦ hfg _ j]
  unfold freeExpression
  suffices hD : (∑ p ∈ P, ∑ j ∈ J, ∫ x, f p x * g j x ∂probability) =
      (∑ p ∈ P, ∑ j ∈ J, if p.1 + p.2 * (m : ℤ) = (j * v : ℕ) then
        weightCoeff p.1 p.2 * c j else 0) / 2 by
    rw [hD]
    ring
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hjpos : 0 < j := (Finset.mem_Icc.mp hj).1
  have integrand (x : UnitAddCircle) : f p x * g j x = (weightCoeff p.1 p.2 * c j) *
      (character (p.1 + p.2 * (m : ℤ)) x * character (j * v : ℕ) x) := by
    dsimp [f,g]
    ring
  simp_rw [integrand]
  rw [integral_const_mul, integral_character_mul (mode_pos hm (p := p) hp) (by positivity)]
  split_ifs <;> ring

theorem badMass_le_freeExpression {m v : ℕ} (hm : 1024 ≤ m) (hv : 0 < v) (c : ℕ → ℝ)
    (hnonneg : ∀ x, 0 ≤ weight m x)
    (hmaj : ∀ x, (if ‖x‖ < 1 / 19 then (1 : ℝ) else 0) ≤ trigPolynomial c x) :
    badMass (weight m) v ≤ freeExpression c m v := by
  rw [← integral_weight_trig hm hv]
  apply integral_mono ((integrable_continuous (continuous_weight _)).indicator (measurableSet_badSet v))
  · apply integrable_continuous
    unfold trigPolynomial
    exact (continuous_weight _).mul (continuous_const.add (continuous_const.mul
      (continuous_finsetSum _ fun j _ ↦ continuous_const.mul
        ((continuous_character _).comp (continuous_nsmul _)))))
  intro x
  have heq : (badSet v).indicator (weight m) x =
      weight m x * (if ‖v • x‖ < 1 / 19 then (1 : ℝ) else 0) := by
    simp only [badSet_eq, RunnerBadMoment.bad, Set.indicator, Set.mem_ofPred_eq]
    split_ifs <;> simp
  rw [heq]
  exact mul_le_mul_of_nonneg_left (hmaj (v • x)) (hnonneg x)

end RunnerTorus

namespace RunnerTorus
section


set_option maxRecDepth 4000 in
private theorem wp_triangle_neg (n : ℕ) (a : ℤ) : triangle n (-a) = triangle n a := by
  simp [triangle]

set_option maxRecDepth 4000 in
private theorem wp_triangle_zero {n : ℕ} {a : ℤ} (ha : a ∉ modes n) : triangle n a = 0 := by
  simp only [modes, Finset.mem_Icc, not_and_or] at ha
  unfold triangle
  omega

set_option maxRecDepth 4000 in
private theorem wp_modes_neg {n : ℕ} {a : ℤ} : -a ∈ modes n ↔ a ∈ modes n := by
  simp only [modes, Finset.mem_Icc]
  omega

set_option maxRecDepth 4000 in
private theorem wp_kernel_neg (n : ℕ) (a : ℤ) : kernelCoeff n (-a) = kernelCoeff n a := by
  unfold kernelCoeff
  congr 2
  refine Finset.sum_nbij' (fun k : ℤ ↦ -k) (fun k : ℤ ↦ -k)
    (fun k hk ↦ wp_modes_neg.mpr hk) (fun k hk ↦ wp_modes_neg.mpr hk)
    (fun k _ ↦ neg_neg k) (fun k _ ↦ neg_neg k) ?_
  intro k _
  rw [wp_triangle_neg, show -a - k = -(a - -k) by ring, wp_triangle_neg]

set_option maxRecDepth 4000 in
private noncomputable def wp_kernel (n : ℕ) (t : UnitAddCircle) : ℂ :=
  ∑ a ∈ modes (2 * n - 1), (kernelCoeff n a : ℂ) * fourier a t

set_option maxRecDepth 4000 in
private theorem wp_kernel_eq (n : ℕ) (t : UnitAddCircle) :
    wp_kernel n t =
      ((Complex.normSq (∑ k ∈ modes n, (triangle n k : ℂ) * fourier k t) /
        (∑ k ∈ modes n, triangle n k ^ 2 : ℕ) : ℝ) : ℂ) := by
  let f (k : ℤ) := (triangle n k : ℂ) * fourier k t
  let d : ℂ := ((∑ k ∈ modes n, triangle n k ^ 2 : ℕ) : ℂ)
  have hd : ((↑((∑ k ∈ modes n, triangle n k ^ 2 : ℕ) : ℝ)) : ℂ) = d := by
    simp [d]
  have hc (a : ℤ) : (kernelCoeff n a : ℂ) =
      (∑ k ∈ modes n, (triangle n k : ℂ) * (triangle n (a - k) : ℂ)) / d := by
    rw [kernelCoeff, Complex.ofReal_div, hd]
    simp only [Nat.cast_sum, Nat.cast_mul, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_natCast]
  rw [wp_kernel, Complex.ofReal_div, hd, ← Complex.mul_conj]
  simp only [hc, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  change _ = (∑ k ∈ modes n, f k) * (starRingEnd ℂ) (∑ k ∈ modes n, f k)
  conv_rhs =>
    rw [map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum]
  conv_lhs =>
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  let s := (modes (2 * n - 1)).filter fun a ↦ k - a ∈ modes n
  calc
    _ = ∑ a ∈ s, (triangle n k : ℂ) * (triangle n (a - k) : ℂ) * fourier a t := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro a ha hnot
      have hka : k - a ∉ modes n := fun h ↦ hnot (Finset.mem_filter.mpr ⟨ha, h⟩)
      rw [show a - k = -(k - a) by ring, wp_triangle_neg, wp_triangle_zero hka]
      simp
    _ = ∑ j ∈ modes n, f k * (starRingEnd ℂ) (f j) := by
      refine Finset.sum_nbij' (fun a : ℤ ↦ k - a) (fun j : ℤ ↦ k - j) ?_ ?_
        (fun a _ ↦ by omega) (fun j _ ↦ by omega) ?_
      · intro a ha
        exact (Finset.mem_filter.mp ha).2
      · intro j hj
        refine Finset.mem_filter.mpr ⟨?_, by simpa using hj⟩
        simp only [modes, Finset.mem_Icc] at hk hj ⊢
        omega
      · intro a _
        simp only [f, map_mul, map_natCast]
        rw [← fourier_neg, show a - k = -(k - a) by ring, wp_triangle_neg]
        rw [mul_mul_mul_comm, ← fourier_add, show k + -(k - a) = a by omega]

set_option maxRecDepth 4000 in
private theorem wp_kernel_re_nonneg (n : ℕ) (t : UnitAddCircle) : 0 ≤ (wp_kernel n t).re := by
  rw [wp_kernel_eq, Complex.ofReal_re]
  exact div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _)

set_option maxRecDepth 4000 in
private theorem wp_kernel_im_zero (n : ℕ) (t : UnitAddCircle) : (wp_kernel n t).im = 0 := by
  rw [wp_kernel_eq, Complex.ofReal_im]

set_option maxRecDepth 4000 in
private theorem wp_kernel_zero (n : ℕ) (hn : 0 < n) : kernelCoeff n 0 = 1 := by
  unfold kernelCoeff
  simp only [zero_sub, wp_triangle_neg, ← pow_two]
  apply div_self
  have hmem : (0 : ℤ) ∈ modes n := by
    simp only [modes, Finset.mem_Icc]
    omega
  have hle := Finset.single_le_sum (f := fun k ↦ triangle n k ^ 2)
    (fun _ _ ↦ Nat.zero_le _) hmem
  have hpos : 0 < (∑ k ∈ modes n, triangle n k ^ 2 : ℕ) := by
    have hn2 : 0 < n ^ 2 := pow_pos hn _
    simpa only [triangle, Int.natAbs_zero, Nat.sub_zero] using lt_of_lt_of_le
      (show 0 < triangle n 0 ^ 2 by simpa [triangle] using hn2) hle
  exact_mod_cast hpos.ne'

set_option maxRecDepth 4000 in
private theorem wp_mixture_neg (a b : ℤ) : mixtureCoeff (-a) (-b) = mixtureCoeff a b := by
  unfold mixtureCoeff
  congr 1
  apply List.map_congr_left
  intro p _
  push_cast
  rw [show 2 * Real.pi * (-(a : ℝ) * p.1 / 320 + -(b : ℝ) * p.2.1 / 144) =
    -(2 * Real.pi * ((a : ℝ) * p.1 / 320 + (b : ℝ) * p.2.1 / 144)) by ring, Real.cos_neg]

set_option maxRecDepth 4000 in
private theorem wp_peak_mass :
    (peaks.map fun p ↦ (p.2.2 : ℝ) / 100000000).sum = 1 := by
  have hs : (peaks.map fun p ↦ p.2.2).sum = 100000000 := by decide
  have h (xs : List (ℕ × ℕ × ℕ)) :
      (xs.map fun p ↦ (p.2.2 : ℝ) / 100000000).sum =
        (((xs.map fun p ↦ p.2.2).sum : ℕ) : ℝ) / 100000000 := by
    induction xs with
    | nil => simp
    | cons p xs ih => simp [ih, add_div]
  rw [h, hs]
  norm_num

set_option maxRecDepth 4000 in
private theorem wp_coeff_zero : weightCoeff 0 0 = 1 := by
  rw [weightCoeff, wp_kernel_zero 75 (by decide), wp_kernel_zero 33 (by decide)]
  simpa [mixtureCoeff] using wp_peak_mass

set_option maxRecDepth 4000 in
private theorem wp_coeff_neg (a b : ℤ) : weightCoeff (-a) (-b) = weightCoeff a b := by
  simp only [weightCoeff, wp_kernel_neg, wp_mixture_neg]

set_option maxRecDepth 4000 in
private noncomputable def wp_box : Finset (ℤ × ℤ) := modes 149 ×ˢ modes 65

set_option maxRecDepth 4000 in
private theorem wp_box_collapse (F : ℤ × ℤ → ℝ)
    (hF : ∀ p, F (-p.1, -p.2) = F p) :
    ∑ p ∈ wp_box, F p = F (0, 0) + 2 * ∑ p ∈ positiveModes, F p := by
  let flip (p : ℤ × ℤ) := (-p.1, -p.2)
  have hmem (p : ℤ × ℤ) : p ∈ wp_box ↔
      p ∈ insert (0, 0) (positiveModes ∪ positiveModes.image flip) := by
    rcases p with ⟨a, b⟩
    simp only [wp_box, modes, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_insert, Finset.mem_union, mem_positiveModes, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩
      by_cases h : 0 < b ∨ (b = 0 ∧ 0 < a)
      · exact Or.inr (Or.inl ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩)
      · by_cases hz : a = 0 ∧ b = 0
        · exact Or.inl hz
        · refine Or.inr (Or.inr ⟨(-a, -b), ?_, by simp [flip]⟩)
          exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
    · rintro (⟨rfl, rfl⟩ | ⟨⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩, _⟩ |
        ⟨⟨c, d⟩, ⟨⟨⟨hc₁, hc₂⟩, ⟨hd₁, hd₂⟩⟩, _⟩, h⟩)
      · norm_num
      · exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · simp only [flip, Prod.mk.injEq] at h
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hdis : Disjoint positiveModes (positiveModes.image flip) := by
    refine Finset.disjoint_left.mpr ?_
    rintro ⟨a, b⟩ hp hq
    obtain ⟨⟨c, d⟩, hc, h⟩ := Finset.mem_image.mp hq
    simp only [flip, Prod.mk.injEq] at h
    rw [mem_positiveModes] at hp hc
    omega
  have hzero : (0, 0) ∉ positiveModes ∪ positiveModes.image flip := by
    simp only [Finset.mem_union, Finset.mem_image]
    rintro (h | ⟨⟨a, b⟩, h, he⟩)
    · simp [mem_positiveModes] at h
    · simp only [flip, Prod.mk.injEq] at he
      rw [mem_positiveModes] at h
      omega
  have hflip : Function.Injective flip := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simpa only [flip, Prod.mk.injEq, neg_inj] using h
  rw [Finset.ext hmem, Finset.sum_insert hzero, Finset.sum_union hdis,
    Finset.sum_image hflip.injOn]
  simp only [flip, hF, two_mul]

set_option maxRecDepth 4000 in
private theorem wp_weight_eq (m : ℕ) (x : UnitAddCircle) :
    weight m x = (∑ p ∈ wp_box, (weightCoeff p.1 p.2 : ℂ) *
      fourier (p.1 + p.2 * (m : ℤ)) x).re := by
  simp only [Complex.re_sum, Complex.re_ofReal_mul]
  change weight m x = ∑ p ∈ wp_box, weightCoeff p.1 p.2 * character (p.1 + p.2 * (m : ℤ)) x
  rw [wp_box_collapse, weight]
  · simp [wp_coeff_zero, character]
  · rintro ⟨a, b⟩
    change weightCoeff (-a) (-b) * (fourier (-a + -b * (m : ℤ)) x).re = _
    rw [wp_coeff_neg, show -a + -b * (m : ℤ) = -(a + b * (m : ℤ)) by ring,
      fourier_neg, Complex.conj_re]
    rfl

set_option maxRecDepth 4000 in
private theorem wp_fourier_point_add (n : ℤ) (x y : UnitAddCircle) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

set_option maxRecDepth 4000 in
private theorem wp_fourier_point_neg (n : ℤ) (x : UnitAddCircle) :
    fourier n (-x) = (starRingEnd ℂ) (fourier n x) := by
  rw [← fourier_neg]
  simp only [fourier_apply, smul_neg, neg_smul]

set_option maxRecDepth 4000 in
private theorem wp_fourier_point_smul (n m : ℤ) (x : UnitAddCircle) :
    fourier n (m • x) = fourier (n * m) x := by
  simp only [fourier_apply, smul_smul]

set_option maxRecDepth 4000 in
private noncomputable def wp_peak_x (p : ℕ × ℕ × ℕ) : UnitAddCircle :=
  (((p.1 : ℝ) / 320 : ℝ) : UnitAddCircle)

set_option maxRecDepth 4000 in
private noncomputable def wp_peak_y (p : ℕ × ℕ × ℕ) : UnitAddCircle :=
  (((p.2.1 : ℝ) / 144 : ℝ) : UnitAddCircle)

set_option maxRecDepth 4000 in
private theorem wp_cos_phase (p : ℕ × ℕ × ℕ) (a b : ℤ) :
    (Real.cos (2 * Real.pi * ((a : ℝ) * p.1 / 320 + (b : ℝ) * p.2.1 / 144)) : ℂ) =
      (fourier a (wp_peak_x p) * fourier b (wp_peak_y p) +
        fourier a (-wp_peak_x p) * fourier b (-wp_peak_y p)) / 2 := by
  have hphase : fourier a (wp_peak_x p) * fourier b (wp_peak_y p) =
      Complex.exp ((↑(2 * Real.pi * ((a : ℝ) * p.1 / 320 + (b : ℝ) * p.2.1 / 144)) : ℂ) *
        Complex.I) := by
    rw [wp_peak_x, wp_peak_y, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [wp_fourier_point_neg, wp_fourier_point_neg, ← map_mul, ← Complex.re_eq_add_conj,
    hphase, Complex.exp_ofReal_mul_I_re]

set_option maxRecDepth 4000 in
private theorem wp_shift_product (m : ℕ) (x y z : UnitAddCircle) :
    (∑ q ∈ wp_box, (kernelCoeff 75 q.1 : ℂ) * (kernelCoeff 33 q.2 : ℂ) *
      (fourier q.1 y * fourier q.2 z) * fourier (q.1 + q.2 * (m : ℤ)) x) =
    wp_kernel 75 (x + y) * wp_kernel 33 ((m : ℤ) • x + z) := by
  rw [wp_box, Finset.sum_product]
  conv_rhs =>
    rw [wp_kernel, wp_kernel, Finset.sum_mul]
    simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [fourier_add, wp_fourier_point_add, wp_fourier_point_add, wp_fourier_point_smul]
  ring

set_option maxRecDepth 4000 in
private noncomputable def wp_shift_average (m : ℕ) (x : UnitAddCircle) (p : ℕ × ℕ × ℕ) : ℂ :=
  (wp_kernel 75 (x + wp_peak_x p) * wp_kernel 33 ((m : ℤ) • x + wp_peak_y p) +
    wp_kernel 75 (x + -wp_peak_x p) * wp_kernel 33 ((m : ℤ) • x + -wp_peak_y p)) / 2

set_option maxRecDepth 4000 in
private theorem wp_cos_kernel (m : ℕ) (x : UnitAddCircle) (p : ℕ × ℕ × ℕ) :
    (∑ q ∈ wp_box, (kernelCoeff 75 q.1 : ℂ) * (kernelCoeff 33 q.2 : ℂ) *
      (Real.cos (2 * Real.pi * ((q.1 : ℝ) * p.1 / 320 + (q.2 : ℝ) * p.2.1 / 144)) : ℂ) *
      fourier (q.1 + q.2 * (m : ℤ)) x) = wp_shift_average m x p := by
  unfold wp_shift_average
  rw [← wp_shift_product m x (wp_peak_x p) (wp_peak_y p),
    ← wp_shift_product m x (-wp_peak_x p) (-wp_peak_y p), ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [wp_cos_phase]
  ring

set_option maxRecDepth 4000 in
private theorem wp_sum_mixture (m : ℕ) (x : UnitAddCircle) (xs : List (ℕ × ℕ × ℕ)) :
    (∑ q ∈ wp_box, (kernelCoeff 75 q.1 : ℂ) * (kernelCoeff 33 q.2 : ℂ) *
      (((xs.map fun p ↦ (p.2.2 : ℝ) / 100000000 *
        Real.cos (2 * Real.pi * ((q.1 : ℝ) * p.1 / 320 + (q.2 : ℝ) * p.2.1 / 144))).sum : ℝ) : ℂ) *
      fourier (q.1 + q.2 * (m : ℤ)) x) =
    (xs.map fun p ↦ (↑((p.2.2 : ℝ) / 100000000) : ℂ) * wp_shift_average m x p).sum := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    have distribute (a b c d : ℂ) : a * (b + c) * d = a * b * d + a * c * d := by
      rw [mul_add, add_mul]
    simp only [List.map_cons, List.sum_cons, Complex.ofReal_add, distribute,
      Finset.sum_add_distrib, ih]
    congr 1
    rw [← wp_cos_kernel m x p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Complex.ofReal_mul]
    ring

set_option maxRecDepth 4000 in
private theorem wp_shift_average_nonneg (m : ℕ) (x : UnitAddCircle) (p : ℕ × ℕ × ℕ) :
    0 ≤ (wp_shift_average m x p).re := by
  simp only [wp_shift_average, Complex.div_ofNat_re, Complex.add_re, Complex.mul_re,
    wp_kernel_im_zero, mul_zero, sub_zero]
  exact div_nonneg (add_nonneg
    (mul_nonneg (wp_kernel_re_nonneg _ _) (wp_kernel_re_nonneg _ _))
    (mul_nonneg (wp_kernel_re_nonneg _ _) (wp_kernel_re_nonneg _ _))) (by norm_num)

set_option maxRecDepth 4000 in
theorem weight_nonneg (m : ℕ) (x : UnitAddCircle) : 0 ≤ weight m x := by
  rw [wp_weight_eq]
  simp only [weightCoeff, Complex.ofReal_mul, mixtureCoeff]
  rw [wp_sum_mixture]
  generalize peaks = xs
  induction xs with
  | nil => simp
  | cons p xs ih =>
    simp only [List.map_cons, List.sum_cons, Complex.add_re, Complex.re_ofReal_mul]
    exact add_nonneg (mul_nonneg (by positivity) (wp_shift_average_nonneg m x p)) ih

end

end RunnerTorus

open scoped BigOperators Real

namespace RunnerMajorant

private def rounded : List ℤ :=
  [142440511, 136273517, 123376028, 104351209, 81281242, 56481666, 32242565,
   10571817, -6993811, -19498424, -26631611, -28677786, -26439573, -21061610,
   -13870574, -6181086, 851249, 6378045, 9905378, 11328128, 10872028,
   9025857, 6425537, 3716757, 1450379]

/-- The coefficients rounded to multiples of `1 / 10^9`. -/
def majorantCoeff (j : ℕ) : ℚ := (rounded[j]?.getD 0 : ℤ) / 1000000000

noncomputable def majorant (x : UnitAddCircle) : ℝ :=
  (majorantCoeff 0 : ℝ) + 2 * ∑ j ∈ Finset.Icc 1 24,
    (majorantCoeff j : ℝ) * (fourier (j : ℤ) x).re

private def evalCoeffs (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | c :: cs => (c : ℝ) + x * evalCoeffs x cs

private theorem evalCoeffs_nonneg {x : ℝ} (hx : 0 ≤ x) {p : List ℤ}
    (hp : ∀ c ∈ p, 0 ≤ c) : 0 ≤ evalCoeffs x p := by
  induction p with
  | nil => simp [evalCoeffs]
  | cons c cs ih =>
    exact add_nonneg (Int.cast_nonneg (hp c (by simp)))
      (mul_nonneg hx (ih (fun d hd => hp d (by simp [hd]))))

private theorem continuous_evalCoeffs (p : List ℤ) : Continuous (fun x => evalCoeffs x p) := by
  induction p with
  | nil => exact continuous_const
  | cons c cs ih => exact continuous_const.add (continuous_id.mul ih)

private def addCoeffs : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addCoeffs p q

private theorem evalCoeffs_add (x : ℝ) (p q : List ℤ) :
    evalCoeffs x (addCoeffs p q) = evalCoeffs x p + evalCoeffs x q := by
  induction p generalizing q with
  | nil => simp [addCoeffs, evalCoeffs]
  | cons c p ih =>
    cases q with
    | nil => simp [addCoeffs, evalCoeffs]
    | cons d q =>
      simp only [addCoeffs, evalCoeffs, Int.cast_add, ih]
      ring

private theorem evalCoeffs_scale (x : ℝ) (a : ℤ) (p : List ℤ) :
    evalCoeffs x (p.map (a * ·)) = (a : ℝ) * evalCoeffs x p := by
  induction p with
  | nil => simp [evalCoeffs]
  | cons c p ih =>
    simp only [List.map_cons, evalCoeffs, Int.cast_mul, ih]
    ring

private def chebyshevCoeffs : ℕ → List ℤ × List ℤ
  | 0 => ([1], [0, 1])
  | n + 1 =>
    let (p, q) := chebyshevCoeffs n
    (q, addCoeffs (0 :: q.map (2 * ·)) (p.map ((-1) * ·)))

private theorem eval_chebyshevCoeffs (x : ℝ) (n : ℕ) :
    evalCoeffs x (chebyshevCoeffs n).1 = (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x ∧
    evalCoeffs x (chebyshevCoeffs n).2 = (Polynomial.Chebyshev.T ℝ ((n : ℤ) + 1)).eval x := by
  induction n with
  | zero => norm_num [chebyshevCoeffs, evalCoeffs, Polynomial.Chebyshev.T_zero,
      Polynomial.Chebyshev.T_one]
  | succ n ih =>
    simp only [chebyshevCoeffs, Int.natCast_succ]
    refine ⟨ih.2, ?_⟩
    rw [show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by ring, Polynomial.Chebyshev.T_add_two]
    simp only [evalCoeffs_add, evalCoeffs, evalCoeffs_scale, ih.1, ih.2,
      Int.cast_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    ring

private def numeratorCoeffs (k : ℕ) : List ℤ :=
  ((List.range k).map fun j =>
    (chebyshevCoeffs j).2.map ((2 * (rounded[j + 1]?.getD 0)) * ·)).foldr addCoeffs
      [rounded[0]?.getD 0]

private theorem evalCoeffs_foldr (x : ℝ) (ps : List (List ℤ)) (q : List ℤ) :
    evalCoeffs x (ps.foldr addCoeffs q) = evalCoeffs x q + (ps.map (evalCoeffs x)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldr_cons, evalCoeffs_add, ih, List.map_cons, List.sum_cons]
    ring

private theorem eval_numeratorCoeffs (x : ℝ) :
    evalCoeffs x (numeratorCoeffs 24) = (rounded[0]?.getD 0 : ℤ) +
      2 * ∑ j ∈ Finset.Icc (1 : ℕ) 24,
        (rounded[j]?.getD 0 : ℤ) * (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval x := by
  unfold numeratorCoeffs
  rw [evalCoeffs_foldr]
  simp only [evalCoeffs, mul_zero, add_zero, List.map_map, Function.comp_def,
    evalCoeffs_scale, (eval_chebyshevCoeffs _ _).2, Int.cast_mul, Int.cast_ofNat]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.mul_sum]
  congr 1
  apply Finset.sum_bij (fun j _ => j + 1)
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Icc]
    omega
  · intro i hi j hj h
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    push_cast
    ring

/-- Coefficient list for multiplication by `a + b X`. -/
private def mulAffine (a b : ℤ) (p : List ℤ) : List ℤ :=
  addCoeffs (p.map (a * ·)) (0 :: p.map (b * ·))

private theorem eval_mulAffine (x : ℝ) (a b : ℤ) (p : List ℤ) :
    evalCoeffs x (mulAffine a b p) = ((a : ℝ) + (b : ℝ) * x) * evalCoeffs x p := by
  simp only [mulAffine, evalCoeffs_add, evalCoeffs_scale, evalCoeffs, Int.cast_zero]
  ring

private def affinePow (d c : ℤ) : ℕ → List ℤ
  | 0 => [c]
  | n + 1 => mulAffine d d (affinePow d c n)

private theorem eval_affinePow (x : ℝ) (d c : ℤ) (n : ℕ) :
    evalCoeffs x (affinePow d c n) = (c : ℝ) * ((d : ℝ) * (1 + x)) ^ n := by
  induction n with
  | zero => simp [affinePow, evalCoeffs]
  | succ n ih => rw [affinePow, eval_mulAffine, ih, pow_succ]; ring

/-- For a degree-`n` polynomial, clear the denominator after substituting
`(a + b X) / (d (1 + X))`. These are the unnormalized Bernstein coefficients
on the interval `[a / d, b / d]`. -/
private def intervalCoeffs (a b d : ℤ) : List ℤ → List ℤ
  | [] => []
  | [c] => [c]
  | c :: c' :: cs =>
    addCoeffs (affinePow d c (c' :: cs).length)
      (mulAffine a b (intervalCoeffs a b d (c' :: cs)))

private theorem eval_intervalCoeffs (a b d : ℤ) (x : ℝ) (p : List ℤ)
    (hd : (d : ℝ) * (1 + x) ≠ 0) :
    evalCoeffs x (intervalCoeffs a b d p) = ((d : ℝ) * (1 + x)) ^ (p.length - 1) *
      evalCoeffs (((a : ℝ) + (b : ℝ) * x) / ((d : ℝ) * (1 + x))) p := by
  induction p with
  | nil => simp [intervalCoeffs, evalCoeffs]
  | cons c p ih =>
    cases p with
    | nil => simp [intervalCoeffs, evalCoeffs]
    | cons c' cs =>
      simp only [intervalCoeffs, evalCoeffs_add, eval_affinePow, eval_mulAffine, ih,
        List.length_cons, Nat.add_sub_cancel]
      let A : ℝ := (a : ℝ) + (b : ℝ) * x
      let D : ℝ := (d : ℝ) * (1 + x)
      change (c : ℝ) * D ^ (cs.length + 1) + A * (D ^ cs.length * evalCoeffs (A / D) (c' :: cs)) =
        D ^ (cs.length + 1) * ((c : ℝ) + A / D * evalCoeffs (A / D) (c' :: cs))
      have hCancel : D * (A / D) = A := by rw [mul_comm D, div_mul_cancel₀ A hd]
      calc
        _ = D ^ (cs.length + 1) * (c : ℝ) +
            (D * (A / D)) * (D ^ cs.length * evalCoeffs (A / D) (c' :: cs)) := by
              rw [hCancel]
              ring
        _ = _ := by rw [pow_succ]; ring

private theorem interval_nonneg (a b d : ℤ) (p : List ℤ) (hd : 0 < d) (hab : a < b)
    (hp : ∀ c ∈ intervalCoeffs a b d p, 0 ≤ c) {x : ℝ}
    (hx : x ∈ Set.Icc ((a : ℝ) / d) ((b : ℝ) / d)) : 0 ≤ evalCoeffs x p := by
  have hD : (0 : ℝ) < d := Int.cast_pos.mpr hd
  have hAB : (a : ℝ) / d < (b : ℝ) / d :=
    (div_lt_div_iff_of_pos_right hD).2 (Int.cast_lt.mpr hab)
  have hc : IsClosed {y : ℝ | 0 ≤ evalCoeffs y p} :=
    isClosed_le continuous_const (continuous_evalCoeffs p)
  refine closure_minimal (s := Set.Ico ((a : ℝ) / d) ((b : ℝ) / d)) ?_ hc
    (by rwa [closure_Ico hAB.ne])
  intro y hy
  have hyA : (a : ℝ) / d ≤ y := hy.1
  have hyB : y < (b : ℝ) / d := hy.2
  let t := ((d : ℝ) * y - a) / ((b : ℝ) - d * y)
  have hn : 0 ≤ (d : ℝ) * y - a := by linarith [(div_le_iff₀ hD).1 hyA]
  have hb : 0 < (b : ℝ) - d * y := by linarith [(lt_div_iff₀ hD).1 hyB]
  have ht : 0 ≤ t := div_nonneg hn hb.le
  have hdt : 0 < (d : ℝ) * (1 + t) := mul_pos hD (by linarith)
  have hsub : ((a : ℝ) + (b : ℝ) * t) / ((d : ℝ) * (1 + t)) = y := by
    apply (div_eq_iff hdt.ne').2
    dsimp [t]
    field_simp [hb.ne']
    ring
  have h := evalCoeffs_nonneg ht hp
  rw [eval_intervalCoeffs a b d t p hdt.ne', hsub] at h
  exact nonneg_of_mul_nonneg_right h (pow_pos hdt _)

private def cutIntervals (d : ℤ) : List ℤ → List (ℤ × ℤ × ℤ)
  | a :: b :: cs => (a, b, d) :: cutIntervals d (b :: cs)
  | _ => []

private def wholeCuts : List ℤ := [-24, -16, -8, 0, 8, 16, 20, 24, 26, 27, 28, 32]

private def badCuts : List ℤ := [16162, 16273, 16384]

private def badCoeffs : List ℤ := addCoeffs (numeratorCoeffs 24) [-1000000000]

private def certified (p : List ℤ) (segments : List (ℤ × ℤ × ℤ)) : Bool :=
  segments.all fun (a, b, d) => (intervalCoeffs a b d p).all (fun c => decide (0 ≤ c))

private theorem certified_nonneg {p : List ℤ} {segments : List (ℤ × ℤ × ℤ)}
    (h : certified p segments = true) {a b d : ℤ} (hmem : (a, b, d) ∈ segments)
    (hd : 0 < d) (hab : a < b) {x : ℝ}
    (hx : x ∈ Set.Icc ((a : ℝ) / d) ((b : ℝ) / d)) : 0 ≤ evalCoeffs x p := by
  apply interval_nonneg a b d p hd hab _ hx
  intro c hc
  have hseg := List.all_eq_true.mp h (a, b, d) hmem
  exact of_decide_eq_true (List.all_eq_true.mp hseg c hc)

private theorem whole_certified :
    certified (numeratorCoeffs 24) (cutIntervals 32 (-32 :: -28 :: wholeCuts)) = true := by
  decide +kernel

private theorem bad_certified :
    certified badCoeffs (cutIntervals 16384 (15496 :: 15940 :: badCuts)) = true := by
  decide +kernel

private theorem certified_chain_nonneg {p : List ℤ} {d : ℤ} (hd : 0 < d)
    (a b : ℤ) (tail : List ℤ) (h : certified p (cutIntervals d (a :: b :: tail)) = true)
    (ho : List.Pairwise (· < ·) (a :: b :: tail)) {x : ℝ}
    (hl : (a : ℝ) / d ≤ x) (hu : x ≤ ((b :: tail).getLast?.getD 0 : ℤ) / (d : ℝ)) :
    0 ≤ evalCoeffs x p := by
  have step {a b : ℤ} {tail : List ℤ}
      (h : certified p (cutIntervals d (a :: b :: tail)) = true)
      (ho : List.Pairwise (· < ·) (a :: b :: tail))
      (hl : (a : ℝ) / d ≤ x) (hxb : x ≤ (b : ℝ) / d) : 0 ≤ evalCoeffs x p :=
    certified_nonneg h (by simp [cutIntervals]) hd
      ((List.pairwise_cons.mp ho).1 b (by simp)) ⟨hl, hxb⟩
  induction tail generalizing a b with
  | nil => exact step h ho hl (by simpa using hu)
  | cons c tail ih =>
    by_cases hxb : x ≤ (b : ℝ) / d
    · exact step h ho hl hxb
    · have h' : certified p (cutIntervals d (b :: c :: tail)) = true := by
        have ht := h
        simp only [certified, cutIntervals, List.all_cons, Bool.and_eq_true] at ht ⊢
        exact ht.2
      rw [List.getLast?_cons_cons] at hu
      exact ih b c h' (List.pairwise_cons.mp ho).2 (le_of_not_ge hxb) hu

private theorem whole_nonneg {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ evalCoeffs x (numeratorCoeffs 24) :=
  certified_chain_nonneg (by decide) (-32) (-28) wholeCuts whole_certified (by decide)
    (by norm_num; exact hx.1) (by norm_num [wholeCuts]; exact hx.2)

private theorem bad_nonneg {x : ℝ} (hx : x ∈ Set.Icc (1937 / 2048 : ℝ) 1) :
    0 ≤ evalCoeffs x badCoeffs :=
  certified_chain_nonneg (by decide) 15496 15940 badCuts bad_certified (by decide)
    (by norm_num at hx ⊢; exact hx.1) (by norm_num [badCuts]; exact hx.2)

private theorem fourier_re_coe (j : ℕ) (y : ℝ) :
    (fourier (j : ℤ) (y : UnitAddCircle)).re =
      (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (Real.cos (2 * π * y)) := by
  rw [fourier_coe_apply, Polynomial.Chebyshev.T_real_cos]
  norm_num [Complex.exp_re, Complex.mul_re, Complex.mul_im]
  congr 1
  ring

private theorem majorant_coe (y : ℝ) :
    1000000000 * majorant (y : UnitAddCircle) =
      evalCoeffs (Real.cos (2 * π * y)) (numeratorCoeffs 24) := by
  rw [majorant, eval_numeratorCoeffs]
  simp only [majorantCoeff, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat, fourier_re_coe]
  rw [mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro j hj
    ring

private theorem cos_cutoff : (1937 / 2048 : ℝ) ≤ Real.cos (2 * π / 19) := by
  let t : ℝ := 2 * π / 19 / 8
  let r : ℝ := 330694 / 8000000
  have ht₀ : 0 ≤ t := by dsimp [t]; positivity
  have ht : t ≤ r := by
    dsimp [t, r]
    linarith [Real.pi_lt_d6]
  have ht₂ : t ^ 2 ≤ r ^ 2 := by gcongr
  have hstep {b z : ℝ} (hb : 0 ≤ b) (h : b ≤ Real.cos z) :
      2 * b ^ 2 - 1 ≤ Real.cos (2 * z) := by
    rw [Real.cos_two_mul]
    gcongr
  have h₀ : 1 - r ^ 2 / 2 ≤ Real.cos t :=
    (sub_le_sub_left (div_le_div_of_nonneg_right ht₂ (by norm_num : (0 : ℝ) ≤ 2)) 1).trans
      Real.one_sub_sq_div_two_le_cos
  have h₁ := hstep (by norm_num [r]) h₀
  have h₂ := hstep (by norm_num [r]) h₁
  have h₃ := hstep (by norm_num [r]) h₂
  rw [show 2 * (2 * (2 * t)) = 2 * π / 19 by dsimp [t]; ring] at h₃
  exact (by norm_num [r] : (1937 / 2048 : ℝ) ≤
    2 * (2 * (2 * (1 - r ^ 2 / 2) ^ 2 - 1) ^ 2 - 1) ^ 2 - 1).trans h₃

/-- The trigonometric polynomial majorizes the indicator of the open bad arc. -/
theorem indicator_le_majorant (x : UnitAddCircle) :
    (if ‖x‖ < 1 / 19 then 1 else 0) ≤ majorant x := by
  let e := AddCircle.equivIco (1 : ℝ) (-(1 / 2) : ℝ)
  let y : ℝ := (e x).1
  have hy : (y : UnitAddCircle) = x := e.symm_apply_apply x
  have hY : y ∈ Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1) := (e x).2
  have hn : ‖x‖ = |y| := by
    rw [← hy]
    apply (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).2
    rw [abs_le]
    norm_num at hY ⊢
    exact ⟨hY.1, hY.2.le⟩
  apply (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 1000000000)).1
  rw [← hy, majorant_coe, hy]
  by_cases hb : ‖x‖ < 1 / 19
  · rw [if_pos hb, mul_one]
    have hsmall : |y| < 1 / 19 := hn ▸ hb
    have hπ : 0 < π := Real.pi_pos
    have hcos : (1937 / 2048 : ℝ) ≤ Real.cos (2 * π * y) := by
      calc
        _ ≤ Real.cos (2 * π / 19) := cos_cutoff
        _ ≤ Real.cos (2 * π * |y|) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
            (by
              rw [show 2 * π / 19 = 2 * π * (1 / 19) by ring]
              exact mul_le_mul_of_nonneg_left hsmall.le (by positivity))
        _ = _ := by
          rw [← Real.cos_abs (2 * π * y), abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    have h := bad_nonneg ⟨hcos, Real.cos_le_one _⟩
    simp only [badCoeffs, evalCoeffs_add, evalCoeffs, Int.cast_neg, Int.cast_ofNat,
      mul_zero, add_zero] at h
    linarith
  · rw [if_neg hb, mul_zero]
    exact whole_nonneg ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

end RunnerMajorant

open Set

namespace RunnerTorus

private def cosTaylor {K : Type*} [Field K] (x : K) : ℕ → K
  | 0 => 1
  | n + 1 => cosTaylor x n + (-1) ^ (n + 1) * x ^ (2 * (n + 1)) /
      (Nat.factorial (2 * (n + 1)) : K)

private theorem cast_cosTaylor (x : ℚ) (n : ℕ) :
    ((cosTaylor x n : ℚ) : ℝ) = cosTaylor (x : ℝ) n := by
  induction n with
  | zero => simp [cosTaylor]
  | succ n ih => simp only [cosTaylor, Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, ih]

private theorem iterated_cos_eq (n : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 4) :
    iteratedDerivWithin n Real.cos (Icc 0 4) y = iteratedDeriv n Real.cos y := by
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
    Real.contDiff_cos.contDiffAt hy

private theorem taylor_cos_even (x : ℝ) (n : ℕ) :
    taylorWithinEval Real.cos (2 * n) (Icc 0 4) 0 x = cosTaylor x n := by
  induction n with
  | zero => simp [cosTaylor]
  | succ n ih =>
    have h0 : (0 : ℝ) ∈ Icc 0 4 := by norm_num
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, taylorWithinEval_succ,
      taylorWithinEval_succ, ih, iterated_cos_eq _ h0, iterated_cos_eq _ h0,
      Real.iteratedDeriv_odd_cos,
      show 2 * n + 1 + 1 = 2 * (n + 1) by omega, Real.iteratedDeriv_even_cos]
    simp only [cosTaylor, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply,
      Real.sin_zero, Real.cos_zero, mul_zero, add_zero, mul_one, sub_zero, smul_eq_mul]
    simp only [show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

private theorem cosTaylor_error {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 4) :
    |Real.cos x - cosTaylor x 15| ≤ 1 / 10^13 := by
  have hderiv (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 4) :
      ‖iteratedDerivWithin 32 Real.cos (Icc 0 4) y‖ ≤ 1 := by
    rw [iterated_cos_eq _ hy, Real.norm_eq_abs]
    exact Real.abs_iteratedDeriv_cos_le_one _ _
  have ht := taylor_mean_remainder_bound (n := 31) (C := 1) (by norm_num : (0 : ℝ) ≤ 4)
    Real.contDiff_cos.contDiffOn hx hderiv
  have hz : (0 : ℝ) ∈ Icc 0 4 := by norm_num
  rw [taylorWithinEval_succ, taylor_cos_even (n := 15), iterated_cos_eq _ hz,
    show 30 + 1 = 2 * 15 + 1 by rfl, Real.iteratedDeriv_odd_cos] at ht
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, Real.sin_zero, mul_zero,
    smul_zero, add_zero, sub_zero, Real.norm_eq_abs, one_mul] at ht
  exact ht.trans (calc
    x ^ (31 + 1) / (Nat.factorial 31 : ℝ) ≤ 4 ^ (31 + 1) / (Nat.factorial 31 : ℝ) := by
      gcongr <;> first | exact hx.1 | exact hx.2
    _ ≤ 1 / 10^13 := by norm_num [Nat.factorial])

private def piApprox : ℚ := 314159265358979323846 / 10^20

private theorem piApprox_error : |Real.pi - (piApprox : ℝ)| ≤ 1 / 10^19 := by
  have hlo := Real.pi_gt_d20
  have hhi := Real.pi_lt_d20
  norm_num [piApprox] at *
  rw [abs_le]
  constructor <;> linarith

private def phaseAngle (d r : ℕ) : ℚ := 2 * piApprox * r / d

private theorem cosPhase_error {d r : ℕ} (hd : 0 < d) (hr : 2 * r ≤ d) :
    |Real.cos (2 * Real.pi * r / d) - ((cosTaylor (phaseAngle d r) 15 : ℚ) : ℝ)| ≤ 1 / 10^12 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hrR : (2 : ℝ) * r ≤ d := by exact_mod_cast hr
  have hfrac : (2 : ℝ) * r / d ≤ 1 := (div_le_one hdR).mpr hrR
  have hq : (phaseAngle d r : ℝ) = (piApprox : ℝ) * (2 * r / d) := by
    simp only [phaseAngle, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
    ring
  have hbetween : (phaseAngle d r : ℝ) ∈ Icc 0 4 := by
    have hp0 : (0 : ℝ) ≤ piApprox := by norm_num [piApprox]
    have hp4 : (piApprox : ℝ) ≤ 4 := by norm_num [piApprox]
    rw [hq]
    exact ⟨mul_nonneg hp0 (by positivity), (mul_le_of_le_one_right hp0 hfrac).trans hp4⟩
  have hangle : |2 * Real.pi * r / d - (phaseAngle d r : ℝ)| ≤ 1 / 10^19 := by
    rw [hq, show 2 * Real.pi * r / d - (piApprox : ℝ) * (2 * r / d) =
      (Real.pi - (piApprox : ℝ)) * (2 * r / d) by ring, abs_mul, abs_of_nonneg (by positivity :
        (0 : ℝ) ≤ 2 * r / d)]
    exact (mul_le_of_le_one_right (abs_nonneg _) hfrac).trans piApprox_error
  rw [cast_cosTaylor]
  have h := abs_sub_le (Real.cos (2 * Real.pi * r / d)) (Real.cos (phaseAngle d r))
    (cosTaylor (phaseAngle d r : ℝ) 15)
  have hl := (Real.abs_cos_sub_cos_le _ _).trans hangle
  have ht := cosTaylor_error hbetween
  linarith

private def phaseIndex (d : ℕ) (s : ℤ) : ℕ :=
  let r := (s % d).toNat
  min r (d - r)

private theorem phaseIndex_small {d : ℕ} (hd : 0 < d) (s : ℤ) :
    2 * phaseIndex d s ≤ d := by
  let r := (s % d).toNat
  change 2 * min r (d - r) ≤ d
  omega

private theorem cos_phaseIndex {d : ℕ} (hd : 0 < d) (s : ℤ) :
    Real.cos (2 * Real.pi * s / d) = Real.cos (2 * Real.pi * phaseIndex d s / d) := by
  let r := (s % d).toNat
  have hdp : (0 : ℤ) < d := by exact_mod_cast hd
  have hdr : (d : ℝ) ≠ 0 := by positivity
  have hcast : (r : ℤ) = s % d := Int.toNat_of_nonneg (Int.emod_nonneg _ hdp.ne')
  have hlt : r < d := by exact_mod_cast hcast ▸ Int.emod_lt_of_pos s hdp
  have hs : (r : ℤ) + (d : ℤ) * (s / d) = s := by
    rw [hcast, Int.emod_def]
    ring
  have hsR : (r : ℝ) + (d : ℝ) * ((s / (d : ℤ) : ℤ) : ℝ) = s := by exact_mod_cast hs
  have heq : 2 * Real.pi * (s : ℝ) / d = 2 * Real.pi * r / d +
      ((s / (d : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [← hsR]
    field_simp
  rw [heq, Real.cos_add_int_mul_two_pi]
  change Real.cos (2 * Real.pi * r / d) = Real.cos (2 * Real.pi * (min r (d - r) : ℕ) / d)
  by_cases hr : r ≤ d - r
  · rw [min_eq_left hr]
  · rw [min_eq_right (by omega), Nat.cast_sub hlt.le]
    rw [show 2 * Real.pi * ((d : ℝ) - r) / d = -(2 * Real.pi * r / d) +
      (1 : ℤ) * (2 * Real.pi) by push_cast; field_simp; ring,
      Real.cos_add_int_mul_two_pi, Real.cos_neg]

def cosGridFloor (d r : ℕ) : ℤ := ⌊(10^9 : ℚ) * cosTaylor (phaseAngle d r) 15⌋

private theorem cosGridFloor_precise {d : ℕ} (hd : 0 < d) (s : ℤ) :
    |10^9 * Real.cos (2 * Real.pi * s / d) - (cosGridFloor d (phaseIndex d s) : ℝ)| ≤ 1001 / 1000 := by
  rw [cos_phaseIndex hd s]
  let r := phaseIndex d s
  let q : ℚ := 10^9 * cosTaylor (phaseAngle d r) 15
  have hfloor : (⌊q⌋ : ℚ) ≤ q := Int.floor_le q
  have hceil : q < (⌊q⌋ : ℚ) + 1 := Int.lt_floor_add_one q
  have hfloorR : ((⌊q⌋ : ℤ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hfloor
  have hceilR : (q : ℝ) < ((⌊q⌋ : ℤ) : ℝ) + 1 := by exact_mod_cast hceil
  have h := abs_le.mp (cosPhase_error hd (phaseIndex_small hd s))
  change |10^9 * Real.cos (2 * Real.pi * r / d) - ((⌊q⌋ : ℤ) : ℝ)| ≤ 1001 / 1000
  dsimp only [q] at hfloorR hceilR
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] at hfloorR hceilR
  rw [abs_le]
  constructor <;> linarith


theorem cosGridFloor_error {d : ℕ} (hd : 0 < d) (s : ℤ) :
    |10^9 * Real.cos (2 * Real.pi * s / d) - (cosGridFloor d (phaseIndex d s) : ℝ)| ≤ 2 :=
  (cosGridFloor_precise hd s).trans (by norm_num)

end RunnerTorus

namespace RunnerTorus

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private def cosGridTable : Array ℕ := #[
  0x76a5ad7e76aa33eb76aea7ec76b3097f76b758a376bb955776bfbf9a76c3d76976c7dcc576cbcfaa76cfb01a76d37e1176d7399076dae29476de791d76e1fd2976e56eb876e8cdc876ec1a5876ef546876f27bf676f5910176f8938976fb838c76fe610977012c007703e47077068a5777091db6770b9e8b770e0cd5771068947712b1c77714e86d77170c8577191e10771b1d0c771d0978771ee3547720aaa077225f5b772401847725911b77270e1f772878907729d06e772b15b7772c486d772d688d772e7618772f710e7730596e77312f397731f26d7732a30a773341117733cc80773445597734ab9b7734ff457735405777356ed277358ab677359402,
  0x74ef9e9574f8b0c67501b112750a9f7775137bf1751c467d7524ff1a752da5c475363a78753ebd3475472df6754f8cba7557d97e7560143f75683cfb757053b07578585a75804af775882b85758ffa027597b66a759f60bc75a6f8f575ae7f1275b5f31275bd54f275c4a4b075cbe24975d30dbb75da270475e12e2275e8231275ef05d375f5d66275fc94bd760340e27609dacf761062827616d7f9761d3b3176238c297629cadf762ff7517636117d763c196176420efb7647f24a764dc34b765381fc76592e5d765ec86a766450237669c586766f2890767479417679b796767ee38e7683fd2876890461768df9397692dbad7697abbc769c696576a114a6,
  0x721be4b6722955797236b537724403ec72514194725e6e2c726b89ae7278941772858d637292758d729f4c9272ac126e72b8c71c72c56a9a72d1fce172de7df072eaedc272f74c527303999e730fd5a1731c0058732819bf733421d17340188c734bfdeb7357d1eb73639488736f45bf737ae58b738673e97391f0d6739d5c4e73a8b64e73b3fed173bf35d473ca5b5573d56f4e73e071be73eb62a073f641f174010fae740bcbd37416765d74210f49742b969374360c3874407034744ac28674550328745f321974694f5574735ad8747d54a074873caa749112f2749ad77574a48a3174ae2b2274b7ba4674c1379874caa31774d3fcc074dd448f74e67a81,
  0x6e3896076e4a22626e5b9eef6e6d0ba66e7e68836e8fb5806ea0f2986eb21fc66ec33d046ed44a4d6ee5479b6ef634ea6f0712336f17df736f289ca26f3949bd6f49e6be6f5a73a06f6af05d6f7b5cf16f8bb9576f9c05896fac41826fbc6d3d6fcc88b56fdc93e56fec8ec96ffc795a700c5395701c1d74702bd6f2703b800a704b18b8705aa0f7706a18c1707980137088d6e670981d3770a7530070b6783e70c58cea70d4910170e3847d70f2675b71013995710ffb27711eac0c712d4c40713bdbbe714a5a817158c885716725c67175723f7183adeb7191d8c6719ff2cd71adfbf971bbf44771c9dbb371d7b23871e577d271f32c7d7200d034720e62f3,
  0x695911e5696e626a6983a4a26998d88969adfe1769c3154669d81e0e69ed186b6a0204556a16e1c56a2bb0b56a40711e6a5522fb6a69c6446a7e5af46a92e1036aa7586c6abbc1276ad01b2f6ae4667e6af8a30c6b0cd0d46b20efcf6b34fff86b4901476b5cf3b66b70d7406b84abde6b98718a6bac283e6bbfcff36bd368a46be6f24a6bfa6cdf6c0dd85e6c2134c06c3481ff6c47c0156c5aeefc6c6e0eae6c811f256c94205b6ca7124b6cb9f4ee6cccc83f6cdf8c376cf240d06d04e6066d177bd26d2a022e6d3c79146d4ee0806d61386a6d7380cd6d85b9a46d97e2e96da9fc976dbc06a66dce01136ddfebd76df1c6ed6e03924f6e154df86e26f9e2,
  0x6395a06163ae4ad963c6e8d163df7a4163f7ff226410776b6428e3166441421a645994706471da10648a12f364a23f1164ba5e6364d270e164ea768465026f44651a5b1a653239fd654a0be86561d0d2657988b46591338665a8d14165c061df65d7e55665ef5ba16606c4b8661e209366356f2b664cb0796663e476667b0b1a6692245e66a9303c66c02eab66d71fa566ee03226704d91b671ba18a67325c67674909ab675fa94f67763b4c678cbf9a67a3363467b99f1167cffa2b67e6477b67fc86fa6812b8a16828dc68683ef24a6854fa3f686af4416880e0486896be4e68ac8e4b68c2503a68d8041368eda9cf690341686918cad7692e46166943b31d,
  0x5d0af93c5d2682c15d4201cf5d5d765e5d78e0655d943fdc5daf94ba5dcadef65de61e885e0153685e1c7d8c5e379ced5e52b1825e6dbb435e88ba275ea3ae265ebe97375ed975525ef4486e5f0f10845f29cd8b5f447f7a5f5f26495f79c1f15f9452675faed7a65fc951a35fe3c0575ffe23b960187bc26032c868604d09a560673f6f608169bf609b888c60b59bce60cfa37d60e99f9261039003611d74c961374ddb61511b32616adcc66184928e619e3c8261b7da9b61d16cd161eaf31b62046d72621ddbcd62373e25625094726269deab62831cca629c4ec662b5749662ce8e3562e79b9963009cba6319919263327a17634b56446364260e637ce970,
  0x55d9b4d855f7943456156b5656333a37565100cb566ebf0b568c74ec56aa226556c7c76e56e563fd5702f80857208387573e0670575b80ba5778f25c57965b4c57b3bb8257d112f557ee619a580ba76a5828e45a584618625863437958806596589d7eaf58ba8ebb58d795b258f4938a5911883a592e73b9594b55ff59682f025984feb859a1c51b59be821f59db35bc59f7dfea5a1480a05a3117d35a4da57c5a6a29925a86a40c5aa314e05abf7c065adbd9765af82d255b14770c5b30b7225b4ced5d5b6919b55b853c225ba1549a5bbd63145bd967895bf561ee5c11523d5c2d386a5c49146f5c64e6425c80addb5c9c6b315cb81e3b5cd3c6f05cef6549,
  0x4e25a9c64e454a204e64e4a74e8479524ea408164ec390eb4ee313c54f02909c4f2207654f4178174f60e2a74f80470d4f9fa53d4fbefd304fde4ed94ffd9a31501cdf2d503c1dc3505b55e9507a87975099b2c150b8d75f50d7f56750f70ccf51161d8d5135279851542ae55173276c51921d2351b10bff51cff3f851eed503520daf17522c822b524b4e34526a132a5288d10252a787b352c6373452e4df7a5303807d53221a325340ac90535f378e537dbb23539c374353baabe753d9190553f77e925415dc86543432d75452817c5470c86b548f079b54ad3f0254cb6e9754e996515507b6255525ce0c5543ddfa5561e5e8557fe5cb559ddd9a55bbcd4c,
  0x46153a394635fdfb4656be6e46777b874698353d46b8eb8646d99e5646fa4da5471af967473ba194475c461f477ce700479d842c47be1d9947deb33c47ff450c481fd2ff48405d0a4860e3234881653f48a1e35648c25d5d48e2d348490345104923b2a949441c08496481254984e1f549a53e6e49c5968649e5ea324a0639694a2684214a46ca4f4a670be94a8748e64aa7813b4ac7b4de4ae7e3c54b080de74b2833384b4853b04b686f444b8885ea4ba897974bc8a4434be8abe34c08ae6d4c28abd74c48a4184c6897244c8884f24ca86d794cc850ae4ce82e874d0806fa4d27d9fe4d47a7884d676f8f4d8732094da6eeeb4dc6a62d4de657c34e0603a4,
  0x3dd094c23df1d8a93e131bd63e345e3d3e559fd43e76e0923e98206b3eb95f563eda9d473efbda353f1d16153f3e50dd3f5f8a823f80c2fb3fa1fa3c3fc3303b3fe464ef4005984c4026ca484047fad9406929f5408a579140ab83a340ccae2040edd6ff410efe34413023b64151477a417269764193899f41b4a7ec41d5c45141f6dec44217f73c42390dae425a220f427b3456429c447742bd526942de5e2142ff679543206ebb43417388436275f2438375ef43a4737443c56e7743e666ee44075ccf4428500f444940a5446a2e85448b19a544ac01fc44cce77e44edca23450ea9de452f86a7455060734571373745920aea45b2db8145d3a8f245f47333,
  0x3580ec1735a20a6435c32a8d35e44c893605704d362695cf3647bd043668e5e3368a106036ab3c7236cc6a0e36ed992a370ec9bb372ffbb737512f14377263c8379399c737b4d10837d6098137f7432638187dee3839b9ce385af6bc387c34ad389d739838beb37138dff42f390135c63922782d3943bb5a3964ff41398643d939a7891739c8cef039ea155b3a0b5c4d3a2ca3bc3a4deb9c3a6f33e53a907c8b3ab1c5843ad30ec63af458463b15a1fa3b36ebd83b5835d43b797fe63b9aca023bbc141d3bdd5e2f3bfea82b3c1ff2093c413bbd3c62853d3c83ce7f3ca517783cc6601e3ce7a8673d08f0473d2a37b63d4b7ea83d6cc5133d8e0aec3daf502a,
  0x2d4fa9d12d6ffd7d2d9055952db0b20e2dd112de2df177fb2e11e15a2e324ef32e52c0bb2e7336a62e93b0ad2eb42ec42ed4b0e02ef536f92f15c1042f364ef72f56e0c72f77766a2f980fd72fb8ad032fd94de42ff9f26f301a9a9c303b465e305bf5ad307ca87d309d5ec630be187c30ded59530ff9608312059ca314120d03161eb113182b88231a3891931c45ccc31e5339032060d5c3226ea253247c9e03268ac853289920732aa7a5e32cb657e32ec535e330d43f4332e3734334f2d153370258c3391208f33b21e1433d31e1133f4207b3415254834362c6e345735e23478419a34994f8c34ba5fad34db71f434fc8655351d9cc7353eb53f355fcfb2,
  0x2565a00b2584880425a376e025c26c9725e1691e26006c6b261f7676263e8734265d9e9c267cbca4269be14226bb0c6c26da3e1a26f976402718b4d62737f9d22757452a277696d32795eec627b54cf627d4b15c27f41bec28138c9e283303672852803e2872031828918bed28b11ab128d0af5c28f049e3290fea3d292f905f294f3c40296eedd6298ea51829ae61fa29ce247429edec7b2a0dba052a2d8d092a4d657c2a6d43552a8d268a2aad0f112accfcdf2aecefeb2b0ce82c2b2ce5962b4ce8202b6cefc02b8cfc6c2bad0e192bcd24bf2bed40532c0d60cb2c2d861c2c4db03e2c6ddf252c8e12c82cae4b1d2cce881a2ceec9b42d0f0fe22d2f5a9a,
  0x1dea3e041e07204a1e240bc91e4100791e5dfe511e7b05481e9815541eb52e6d1ed2508a1eef7ba11f0cafa91f29ec991f4732691f64810e1f81d8811f9f38b71fbca1a71fda13491ff78d932015107c20329bfb20503006206dcc95208b719e20a91f1720c6d4f820e49338210259cc212028ad213dffcf215bdf2b2179c6b72197b66921b5ae3821d3ae1b21f1b609220fc5f7222dddde224bfdb2226a256c2288550122a68c6822c4cb9822e312872301612c231fb77d233e1571235c7afe237ae81c23995cc023b7d8e023d65c7523f4e773241379d1243213862450b489246f5ccf248e0c5024acc30124cb80d924ea45cf250911d82527e4ec2546bf00,
  0x1702cb9b171d18411737704a1751d3ac176c42601786bc5d17a1419c17bbd21217d66dba17f11489180bc6781826837f18414b95185c1eb11876fccc1891e5dd18acd9dc18c7d8c018e2e28118fdf716191916771934409b194f757b196ab50d1985ff4919a1542719bcb39e19d81da519f392341a0f11421a2a9ac71a462eba1a61cd131a7d75c81a9928d21ab4e6281ad0adc11aec7f941b085b991b2441c61b4032151b5c2c7a1b7830ef1b943f691bb057e11bcc7a4e1be8a6a61c04dce11c211cf71c3d66de1c59ba8d1c7617fd1c927f231caeeff71ccb6a711ce7ee871d047c301d2113631d3db4191d5a5e471d7711e41d93cee81db0954b1dcd6502,
  0x10d1af8d10e8e38a110024d811177370112ecf4b11463862115daead11753224118cc2c211a4607d11bc0b4f11d3c33111eb881b12035a06121b38e9123324bf124b1d7f12632322127b35a0129354f212ab811012c3b9f312dbff9312f451e9130cb0ed13251c98133d94e1135619c2136eab321387492a139ff3a213b8aa9313d16df513ea3dbf140319ec141c02711434f749144df86a146705ce14801f6d1499453d14b2773914cbb55814e4ff9114fe55de1517b83615312691154aa0e815642732157db9681597578115b1017515cab73d15e478d115fe462816181f3a16320400164bf4711665f086167ff835169a0b7716b42a4416ce549416e88a5e,
  0x0b75c4100b896bc50b9d22790bb0e8250bc4bcc30bd8a04d0bec92bc0c00940b0c14a4340c28c32f0c3cf0f70c512d850c6578d40c79d2dc0c8e3b970ca2b3000cb7390f0ccbcdbf0ce071080cf522e50d09e34e0d1eb23e0d338fae0d487b980d5d75f50d727ebd0d8795ec0d9cbb7a0db1ef610dc731990ddc821e0df1e0e60e074ded0e1cc92c0e32529b0e47ea340e5d8ff00e7343c90e8905b80e9ed5b50eb4b3bb0eca9fc20ee099c40ef6a1b90f0cb79b0f22db620f390d090f4f4c880f6599d80f7bf4f20f925dcf0fa8d4690fbf58b70fd5eab40fec8a581003379c1019f2791030bae8104790e1105e745e10756558108c63c710a36fa510ba88e9,
  0x0709bd110719768f0729406e07391aa90749053a0759001e07690b4e077926c60789528107998e7a07a9daac07ba371207caa3a607db206307ebad4507fc4a46080cf761081db490082e81d0083f5f1908504c68086149b6087256ff0883743d0894a16b08a5de8308b72b8008c8885d08d9f51408eb71a108fcfdfc090e9a210920460b093201b40943cd160955a82c096792f009798d5d098b976c099db11a09afda5f09c2133609d45b9909e6b38309f91aef0a0b91d50a1e18310a30adfd0a4353330a5607cc0a68cbc40a7b9f150a8e81b80aa173a80ab474de0ac785550adaa5070aedd3ee0b0112040b145f430b27bba50b3b27240b4ea1b90b622b5f,
  0x03a3a32d03af201a03baae7803c64e4403d1ff7b03ddc21803e9961803f57b7704017232040d7a44041993ab0425be620431fa65043e47b1044aa641045716130463972204702969047ccce7048981950496477104a31e7604b006a004bcffec04ca0a5504d725d704e4526f04f1901704fedecc050c3e8a0519af4d052731100534c3cf0542678605501c31055de1cb056bb85005799fbc0587980a0595a13605a3bb3d05b1e61805c021c405ce6e3d05dccb7e05eb398205f9b845060847c30616e7f7062598dc06345a6e06432ca806520f860661030206700719067f1bc5068e4103069d76cc06acbd1d06bc13f006cb7b4206daf30c06ea7b4b06fa13f9,
  0x015465e1015b6cff016286480169b1ba0170ef5301783f11017fa0f1018714f1018e9b0e01963347019ddd9901a59a0101ad687e01b5490c01bd3ba901c5405301cd570801d57fc401ddba8501e6074901ee660d01f6d6cf01ff598b0207ee3f021094e902194d8602221812022af48c0233e2f1023ce33d0245f56e024f198202584f7402619743026af0ec02745c6b027dd9bd028768e1029109d2029abc8e02a4811102ae575902b83f6302c2392b02cc44ae02d661ea02e090db02ead17d02f523cf02ff87cb0309fd70031484ba031f1da60329c83003348455033f5212034a316303552245036024b5036b38ae03765e2f03819532038cddb5039837b5,
  0x0027872e0029f578002c764d002f09ac0031af9300346803003732fa003a1077003d007a004003020043180d00463f9b004979ab004cc63b0050254b005396da00571ae6005ab16f005e5a73006215f20065e3e90069c459006db73e0071bc9a0075d4690079feac007e3b6000828a840086ec17008b6018008fe68500947f5d00992a9e009de84700a2b85600a79aca00ac8fa200b196db00b6b07500bbdc6d00c11ac200c66b7300cbce7d00d143e000d6cb9900dc65a600e2120700e7d0b800eda1b900f3850800f97aa200ff828601059cb2010bc924011207da011858d2011ebc0a01253181012bb934013253210138ff46013fbda101468e30014d70f1,
  0x000000010000094d00002531000053ac000094be0000e86800014eaa0001c783000252f20002f0f90003a196000464ca00053a95000622f500071deb00082b7600094b96000a7e4c000bc395000d1b73000e85e4001002e80011927f001334a80014e9630016b0af00188a8b001a76f7001c75f3001e877e0020ab960022e23c00252b6f]

private def cosGridLookup (r : ℕ) : ℤ :=
  let chunk := cosGridTable[r / 64]?.getD 0
  ((chunk >>> (32 * (r % 64))) % (2^32) : ℕ) - 1000000002

private def cosGridBlockCheck (k : ℕ) : Bool :=
  (List.range' (64 * k) (min 64 (1441 - 64 * k))).all fun r ↦
    cosGridLookup r == cosGridFloor 2880 r

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem cosGridBlockChecked (k : ℕ) (hk : k < 23) : cosGridBlockCheck k = true := by
  interval_cases k <;> decide +kernel

private theorem cosGridLookup_eq {r : ℕ} (hr : r < 1441) :
    cosGridLookup r = cosGridFloor 2880 r := by
  have hk : r / 64 < 23 := by omega
  have hm : r ∈ List.range' (64 * (r / 64)) (min 64 (1441 - 64 * (r / 64))) := by
    rw [List.mem_range'_1]
    omega
  exact beq_iff_eq.mp (List.all_eq_true.mp (cosGridBlockChecked _ hk) r hm)

end RunnerTorus

namespace RunnerTorus

private def cosGridInt (s : ℤ) : ℤ := cosGridLookup (phaseIndex 2880 s)

private theorem cosGridInt_eq (s : ℤ) : cosGridInt s = cosGridFloor 2880 (phaseIndex 2880 s) := by
  have h := phaseIndex_small (d := 2880) (by decide) s
  exact cosGridLookup_eq (by omega)

private def peakPhase (a b : ℤ) (p : ℕ × ℕ × ℕ) : ℤ := 9 * a * p.1 + 20 * b * p.2.1

private def peakSum (a b : ℤ) : ℤ :=
  (peaks.map fun p ↦ (p.2.2 : ℤ) * cosGridInt (peakPhase a b p)).sum

private def kernelIndices (n : ℕ) : Finset ℤ :=
  (Finset.range (2 * n - 1)).map ⟨fun i : ℕ ↦ (i : ℤ) + 1 - n, by
    intro i j h
    change (i : ℤ) + 1 - n = (j : ℤ) + 1 - n at h
    omega⟩

private theorem kernelIndices_eq (n : ℕ) : kernelIndices n = modes n := by
  ext a
  simp only [kernelIndices, Finset.mem_map, Finset.mem_range, modes, Finset.mem_Icc]
  change (∃ i : ℕ, i < 2 * n - 1 ∧ (i : ℤ) + 1 - n = a) ↔
    1 - (n : ℤ) ≤ a ∧ a ≤ (n : ℤ) - 1
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    refine ⟨(a + n - 1).toNat, ?_, ?_⟩ <;> omega

private def kernelNumerator (n : ℕ) (a : ℤ) : ℕ :=
  ∑ k ∈ kernelIndices n, triangle n k * triangle n (a - k)

private def kernelDenominator (n : ℕ) : ℕ :=
  ∑ k ∈ kernelIndices n, triangle n k ^ 2

private def kernelRat (n : ℕ) (a : ℤ) : ℚ := kernelNumerator n a / (kernelDenominator n : ℚ)

private theorem kernelRat_cast (n : ℕ) (a : ℤ) : (kernelRat n a : ℝ) = kernelCoeff n a := by
  simp only [kernelRat, Rat.cast_div, Rat.cast_natCast, kernelNumerator, kernelDenominator,
    kernelIndices_eq, kernelCoeff]

private theorem kernelUpper (n : ℕ) (a : ℤ) (hden : 0 < kernelDenominator n)
    (h : 2 * (n * ∑ k ∈ modes n, triangle n k) ≤ 3 * kernelDenominator n) :
    0 ≤ kernelCoeff n a ∧ kernelCoeff n a ≤ 3 / 2 := by
  have hnum : kernelNumerator n a ≤ n * ∑ k ∈ modes n, triangle n k := by
    rw [kernelNumerator, kernelIndices_eq]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ by
      rw [mul_comm n]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hcross : 2 * kernelNumerator n a ≤ 3 * kernelDenominator n :=
    (Nat.mul_le_mul_left 2 hnum).trans h
  have hcrossR : (2 : ℝ) * kernelNumerator n a ≤ 3 * kernelDenominator n := by exact_mod_cast hcross
  have hdenR : (0 : ℝ) < kernelDenominator n := by exact_mod_cast hden
  rw [← kernelRat_cast]
  simp only [kernelRat, Rat.cast_div, Rat.cast_natCast]
  constructor
  · positivity
  · apply (div_le_iff₀ hdenR).mpr
    linarith

private theorem weightedFunction_error {α : Type*} (xs : List α) (w f g : α → ℝ)
    (hw : ∀ x, 0 ≤ w x) {ε : ℝ} (hfg : ∀ x, |f x - g x| ≤ ε) :
    |(xs.map fun x ↦ w x * f x).sum - (xs.map fun x ↦ w x * g x).sum| ≤
      ε * (xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [show (w x * f x + (xs.map fun y ↦ w y * f y).sum) -
        (w x * g x + (xs.map fun y ↦ w y * g y).sum) =
      w x * (f x - g x) + ((xs.map fun y ↦ w y * f y).sum -
        (xs.map fun y ↦ w y * g y).sum) by ring, mul_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul, abs_of_nonneg (hw x), mul_comm ε]
    exact mul_le_mul_of_nonneg_left (hfg x) (hw x)

private theorem sum_mul_list {α : Type*} (xs : List α) (f : α → ℝ) (c : ℝ) :
    (xs.map fun x ↦ c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private theorem phase_error (a b : ℤ) (p : ℕ × ℕ × ℕ) :
    |10^9 * Real.cos (2 * Real.pi * ((a : ℝ) * p.1 / 320 + (b : ℝ) * p.2.1 / 144)) -
      (cosGridInt (peakPhase a b p) : ℝ)| ≤ 1001 / 1000 := by
  have heq : 2 * Real.pi * ((a : ℝ) * p.1 / 320 + (b : ℝ) * p.2.1 / 144) =
      2 * Real.pi * (peakPhase a b p : ℤ) / (2880 : ℕ) := by
    push_cast [peakPhase]
    ring
  rw [heq, cosGridInt_eq]
  exact cosGridFloor_precise (d := 2880) (by decide) _

private theorem peakSum_cast (a b : ℤ) (xs : List (ℕ × ℕ × ℕ)) :
    ((xs.map fun p ↦ (p.2.2 : ℤ) * cosGridInt (peakPhase a b p)).sum : ℝ) =
      (xs.map fun p ↦ (p.2.2 : ℝ) * (cosGridInt (peakPhase a b p) : ℝ)).sum := by
  induction xs with
  | nil => simp
  | cons p xs ih => simp [ih]

private theorem mixture_error (a b : ℤ) :
    |10^9 * mixtureCoeff a b - (peakSum a b : ℝ) / 10^8| ≤ 1001 / 1000 := by
  have h := weightedFunction_error peaks (fun p ↦ (p.2.2 : ℝ) / 100000000)
    (fun p ↦ 10^9 * Real.cos (2 * Real.pi * ((a : ℝ) * p.1 / 320 + (b : ℝ) * p.2.1 / 144)))
    (fun p ↦ (cosGridInt (peakPhase a b p) : ℝ)) (fun _ ↦ by positivity) (phase_error a b)
  rw [wp_peak_mass, mul_one] at h
  have hleft : (peaks.map fun p ↦ (p.2.2 : ℝ) / 100000000 *
      (10^9 * Real.cos (2 * Real.pi * ((a : ℝ) * p.1 / 320 + (b : ℝ) * p.2.1 / 144)))).sum =
      10^9 * mixtureCoeff a b := by
    unfold mixtureCoeff
    rw [← sum_mul_list]
    congr 1
    apply List.map_congr_left
    intro p _
    ring
  have hright : (peaks.map fun p ↦ (p.2.2 : ℝ) / 100000000 *
      (cosGridInt (peakPhase a b p) : ℝ)).sum = (peakSum a b : ℝ) / 10^8 := by
    unfold peakSum
    rw [peakSum_cast, div_eq_inv_mul, ← sum_mul_list]
    congr 1
    apply List.map_congr_left
    intro p _
    norm_num
    ring
  rwa [hleft, hright] at h

private def weightApproxRat (a b : ℤ) : ℚ :=
  kernelRat 75 a * kernelRat 33 b * ((peakSum a b : ℚ) / 10^8)

def weightApprox (a b : ℤ) : ℤ := ⌊weightApproxRat a b⌋

set_option maxRecDepth 2000 in
private theorem weightApproxRat_error (a b : ℤ) :
    |10^9 * weightCoeff a b - (weightApproxRat a b : ℝ)| ≤ 9009 / 4000 := by
  rcases kernelUpper 75 a (by decide) (by decide) with ⟨ha0, ha⟩
  rcases kernelUpper 33 b (by decide) (by decide) with ⟨hb0, hb⟩
  simp only [weightApproxRat, Rat.cast_mul, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow,
    Rat.cast_ofNat, kernelRat_cast, weightCoeff]
  rw [show 10^9 * (kernelCoeff 75 a * kernelCoeff 33 b * mixtureCoeff a b) -
      kernelCoeff 75 a * kernelCoeff 33 b * ((peakSum a b : ℝ) / 10^8) =
    kernelCoeff 75 a * kernelCoeff 33 b * (10^9 * mixtureCoeff a b - (peakSum a b : ℝ) / 10^8) by ring,
    abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hb0]
  calc
    _ ≤ ((3 : ℝ) / 2 * (3 / 2)) * (1001 / 1000) := by
      exact mul_le_mul (mul_le_mul ha hb hb0 (by norm_num)) (mixture_error a b)
        (abs_nonneg _) (by norm_num)
    _ = 9009 / 4000 := by norm_num

theorem weightApprox_error (a b : ℤ) :
    |10^9 * weightCoeff a b - (weightApprox a b : ℝ)| ≤ 4 := by
  let q := weightApproxRat a b
  have hlo : (⌊q⌋ : ℚ) ≤ q := Int.floor_le q
  have hhi : q < (⌊q⌋ : ℚ) + 1 := Int.lt_floor_add_one q
  have hloR : ((⌊q⌋ : ℤ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hlo
  have hhiR : (q : ℝ) < ((⌊q⌋ : ℤ) : ℝ) + 1 := by exact_mod_cast hhi
  obtain ⟨hlo', hhi'⟩ := abs_le.mp (weightApproxRat_error a b)
  change |10^9 * weightCoeff a b - ((⌊q⌋ : ℤ) : ℝ)| ≤ 4
  change -(9009 / 4000) ≤ 10^9 * weightCoeff a b - (q : ℝ) at hlo'
  change 10^9 * weightCoeff a b - (q : ℝ) ≤ 9009 / 4000 at hhi'
  rw [abs_le]
  constructor <;> linarith

end RunnerTorus

namespace RunnerTorus

-- Each row stores 297 consecutive coefficients. A coefficient plus 10^9 occupies 32 bits.
private def weightRows : Array ℕ := #[
  0x3b9acaae3b9ac61c3b9abf0b3b9ad3d33b9aec6a3b9ad0cf3b9a72c53b9aa24e3b9cedb63b9a0cad3b9bc9b03b99b79a3ba1df2c3b9805443b9900e53b95cad33b9a6e4a3ba252013b93d21a3b9b8cee3b8f0f5a3b91428c3b8591ca3ba1bbc33bb389983b8766743b8104f03ba5fbfa3bb9fb643b9e6a453b87ad313bbe8b513ba72b673bff452b3b7d88873bb60b413b975dd33bf57d4b3b6d2eea3bc15e773be0cf593b2e0aed3b96a3843b5908f03b997fab3b4f9c563ab205bc3b6233d53bc1da543c00a12739b7f8703b92b6343bcb1ba93b969ecf3c9ddf373bb7359a3ba007c83b7ae71e3cffd4f93c523fb53d23ac7f3c0068123a49ddc23cc2ad873cae48de3c18074b394000263a3ac6143c5033c73c57bdf539a16b8c383964703db7335039bafba93c1c3bc93b3caaf93c3ab9253bca931b3ba9adaf3ec32a3d3a6e5f4e3d1720ab39753b753f684ae13ed5c4b73817f2333abadac138451c5b3e6017343e78f0d83924b279379054423bd5474541822038338b448a3dfaddbb3eedaafa3c44fc9b38c652f03da3e9c03cb20014393708c33bbfe2603933a531410e31f2371c28b038ed25773bb898aa3c8e93493ab1e8a233553fd34093204b3a55bae044b40ebc3825aabc3267d8104185bf5a3d984b7740ea48263a6edf994389b3ed40c7adb12c8fe4e947dea07a42b7e14541d6db472d134db0482bb8994110a8fe37dd052235027f3a334dcbf03a3b16ba406a4f8134b98f8b28d3090a3d2373022e643c43358259813b97dbd633ffe9a537f1e39c414c3d343d6132584879263a3d7036c7399ebbcd3463ff42773594003463ff42399ebbcd3d7036c74879263a3d613258414c3d3437f1e39c33ffe9a53b97dbd6358259812e643c433d23730228d3090a34b98f8b406a4f813a3b16ba334dcbf035027f3a37dd05224110a8fe482bb8992d134db041d6db4742b7e14547dea07a2c8fe4e940c7adb14389b3ed3a6edf9940ea48263d984b774185bf5a3267d8103825aabc44b40ebc3a55bae04093204b33553fd33ab1e8a23c8e93493bb898aa38ed2577371c28b0410e31f23933a5313bbfe260393708c33cb200143da3e9c038c652f03c44fc9b3eedaafa3dfaddbb338b448a418220383bd54745379054423924b2793e78f0d83e60173438451c5b3abadac13817f2333ed5c4b73f684ae139753b753d1720ab3a6e5f4e3ec32a3d3ba9adaf3bca931b3c3ab9253b3caaf93c1c3bc939bafba93db733503839647039a16b8c3c57bdf53c5033c73a3ac614394000263c18074b3cae48de3cc2ad873a49ddc23c0068123d23ac7f3c523fb53cffd4f93b7ae71e3ba007c83bb7359a3c9ddf373b969ecf3bcb1ba93b92b63439b7f8703c00a1273bc1da543b6233d53ab205bc3b4f9c563b997fab3b5908f03b96a3843b2e0aed3be0cf593bc15e773b6d2eea3bf57d4b3b975dd33bb60b413b7d88873bff452b3ba72b673bbe8b513b87ad313b9e6a453bb9fb643ba5fbfa3b8104f03b8766743bb389983ba1bbc33b8591ca3b91428c3b8f0f5a3b9b8cee3b93d21a3ba252013b9a6e4a3b95cad33b9900e53b9805443ba1df2c3b99b79a3b9bc9b03b9a0cad3b9cedb63b9aa24e3b9a72c53b9ad0cf3b9aec6a3b9ad3d33b9abf0b3b9ac61c3b9acaae,
  0x3b9ac9453b9ac9e63b9ad1bc3b9aebd33b9ae9c03b9a8d883b99eaa33b9a86483b9a8bd03b9b82d03b9946d73b9734953b9bdde43b9bb3dd3b96da8e3b9a36dc3b9e60933b9b15833b9aeb2d3badcca33b9d07a93b9749143b9f72893ba2e5163bac64803ba4f0e53b99b1093b9790f83b98d26d3b96a8133b86ae2b3b758f6f3b9536c03bb0a8093b716ae83b533b793b68f1353ba649213b5ea96f3badfdba3bb0d4633b80e4d93b8a99e73baff49f3c293bf03ba9fbaa3b8290523c6e5db43c24db2e3bea787d3b70acd83be78b463bcf254a3c02891d3bb2107c3a729d1e3ba2ffce3bbd01d13abe768c3a2eebbf3b3d25943b215aa03bafb4543b65beca3b6968a13aa5985b3b4b5ceb3ce251d03de2c49a3c2b34973a38339f3bab30883eb913ab3b0d84273bdaa5a33b0418643ba5f7693b398f063b7920783acc00ee38c6c7ef3c914f143af6ca073b99fdad3d7b21963a3ab0b33a1f779d3c4f353a3f8e65bb3c9355303a6050643c0d81b13c8486433dbb3ea63976cf0339c0e7503af6c86e3c85eba13b073d243d54267e38bc88cc35ecbf6d3aba0531411981483fc0d20038adf5fc39eeb2c33a1e2f0c3ee9056a42898e1a3679eac73b7913213e5b4b0d404bd7f3395eb1b839a1f3b53aff07fb376fc8ef414f0c4d3aac358f39e341a239357b1d346388a83bc254fb3bf552ad36826fc836d5ec193eb8ebef3de026983613b02239f1bfd93a128fe442075a7a43c68399407cbcc43d7c8cb84554d5ea3d835b813f2d38154240eb3240cb83f2413db97237cf09203a8d9d2935f27d9c367f6a423446213d3185e1063a533f8d30b544c1346dc9c937bc016134a7b9e5392ad0643688e21741f7ed024071ed7543088a7f3e4089a03cc93759448359853e8ae6d9418d40ba445d049040510b723a1fe3583afe142b374a584e3e21d2353e36364f3659c0f036804d3a3d7e1cd43bdf206d3536c7b638e7ffa8392d31053b3c722a4243b45d36d41e4f3ae3aac03ab8a87d38b8b4e03edd7c733d5535423c226961366f8f5741c88a743cec9be73a681e6139111beb38740f0d3fb33f5a421fe4393906e96e35ef73f439543ee03f6874943afaa1fb3bff5c163b44d0df3b2483b03a59725a3daf2a7b3d033dc13c8ffe063a9fb32d3c00fb913fc4384f3d30f8113a09a99d3900c36c3de2b1a43b5a02713a7b40473c0b65e438ed30f73a8ad4a83af5d6f33a2bfa5b3b81fe563be9cc1a3b3810a93a5bd1ba3ec586ec3bffb44839fd62c43cc9de3d3db8cdf73d265d4e3b8e620d3ab0a2263ba45b7e3c3b38993b83a3f53afa44bc3b9701df3a68c1d73a90d49c3bd5e3703b8f2e6b3a564d153bc26f633b887fbc3be44dfe3bf0e58b3b5abd103b82a2e13c4b1eb53c4545bf3b8aea163ba632d63c3b7ad33b914a333ba1e33a3b6b02f93bd5af703bc2d1963b62a30d3b95a10c3b82ff443b5b62c43b75d9d73bb4319e3b997a7e3b7756a63b80617a3b9aa0393b9535d63b9d1e7a3b8d6a403ba377c63ba901123ba323023b99e5993b97f8db3b9bfbc33babbf673b96d0873b9df6cc3b9eb9313b9b26403b9619a43b9c51bf3b9c4d873b97c2523b9994aa3b9bebef3b9afdf23b9a5b9d3b99eff13b9aaf463b9af9ac3b9ae0013b9ad2bb3b9ac9243b9ac958,
  0x3b9ac8013b9aca7f3b9ac5b83b9ae8d53b9a8ad63b9b35c83b9a88863b9b16663b9bd6cb3b9c3cd33b9ab2e93b9be2cc3b9eeb8c3b9c11f53b999cfc3b9939923b97ae0f3ba3b0223b9711ae3b9761383b8bf0273b93e9113b931e693b9bcb993b970c833b772b7f3ba9b82a3b898fab3bb154e43b8d5de93b8e2b713b8ea1573bc8a2293be4476f3b815e2c3b9832d53ba9c56e3bdf3f3f3bca2ec83b88d1fa3be16f463b6659873bbb661e3b944ac73bb1e4243b26bfaa3b596a013bade7343b44890e3bb7df863ac2a1663b6853713b74ed6a3bbcf4003bc9a6503b65f2263be6c98f3b464f083cd826d53b7ca1423c1085c33c60a2763ae2bf053c76fc813bd9cf6f3c0a2af5397751003c44ad583b99e90c3af4ce883baed8b03a4a12e33b6ac7813b77e9543ca1133d3bb3fa773bfb8d5f3c7943d33b929a963e4edd2e3a0e16853cdc89c33c71950a3bbaa6083af124f539f20c163c55f1b2372a30a13de71afa377a75243b0719543ac80e353b84d0903b3b562038c837143d30684f3cf107f83ed4b2183cdbada23b700ef93dde48a53b46894341cd38f63a64c2243b7133f63c57bf493eb6d6e73c8ad8ed36ebd1083b17dddb37c0729241188990384223553b29e6b1387a2d56351a5cc03f0126db382478f73dda066434ba20d3415bac38384ff14b3c8e7a053d33cb6739f5e0c33e5e0c9040177b483f352c9a40fea17b393ed8123f76e52037304fdf41b78a6238e90a2a4194699a356c833335a3a3053982ba8c36be877d3d66cd153104a85640e165b9341d891244e2510c365540ac3e2c4a19382dfd6741c7fbe145a56ade41e9bbc238485a313f4168d837abebab44f7a323344524e4418fecf330f3d8993e9b7e57379ec4e938ad1e5f35ef56803485dd3140853c0c39097a2e4150e84e379cf8083e7b585438fda468406859353f5e8df73ededc4c3e2a82843b4435743cf472643afbf6a7387e6cbd408afde335af3dcf3ccba74237e9c7693f260f573662edc837cbafc93c10012838f6214c41f8beaa37c1d2663cd729fc3846fe603e127bad3e1517c83c68a44f3c46fe6c3bb5ccbc401029853b8b102a3d4b350e3b7be5e73ab9d3123e3304d03c7468873c6d60fe377e68713b118fe53ab29e663a773b9639f483a1382ba0e23d78924137a9216b3b9f10db3a80b4023bc94eb13bfe84e53c7d32ae3d91e56c3a6ae60d3eebbf6e3c8fa39a3cb85e263c1be1a73c460ae43cea282e3bbd22773bcd92d739d037593b829c753b4660cd3b2370d73b66148439d414123b57dc803b585edd3c27c4003ac129383beadf483bf076803b578d4f3ce92d0a3b7d6a4c3b8a5b523b6cf3103c946b9b3bb4c48c3b5a57c03bb029c73b15b5f03bbf35963b65e7af3bb527893b6ae2943b47f07b3b8bb7fc3b8db0f73be367883b3e82263baa3b983b969a5d3bdc98363bb5a48b3b95dc173b89d33f3b92a92c3bd4c8a23bb583d73b8ce0963ba60b523b8881083ba5f2f73b943e333bb5df553b7208c53b9e918f3ba295003b9b2a4c3b8fa8b33b8f04de3b99d7a23b9b00873ba206323b94b5423b9a7dff3b9aa8e83b9a21a43b9d00413b9ba7883b9a64123b9b893d3b9b89a83b9aeee83b9a79713b9b17cc3b9a76343b9af3623b9ac9c83b9ac9103b9ac81c,
  0x3b9acaa63b9acc733b9acbbd3b9ad46b3b9ae35e3b9a85683b9ae6443b9a88503b9979f23b998c5b3b9c0a403b993e1a3b97b6633b97a1473b9bf79a3b988b093b9dae1a3b93f96e3b9d2b2a3b9f3b7e3ba394443b9c077a3b9f2ce23b9a78bb3ba343903bab9e9a3bb1573d3b92d9ff3b982d813b98595b3bb6c8703ba769f33b8760c83b6c90c63bbc31fa3bb600c33b6cec093b5ab8ee3bb3f7a33b72148f3b85c7343bc6a91e3b73641b3b4580343bbc2dba3b9262653bc3c7a03bcb11613b7665843b67517f3c28f5833bce776f3b49a07e3be02fea3b5eced23be3e82f3b9b80d03b4cb8933b8ffd7b3bc8c9283a7c29013c0b384d3c9c58123b45cf2d3a5360173ce690473c04447c3c3ebeee3b645b473c0f6ea83c0aad9b3c15d0443ae4be453c1954743a9bb6a73b13c34d3b275a5e3a96bbed3a4bcf513b36644939aace073a5916a73dbae8543b197b7439d420c63e593e8f3d11a0963b5794353dbaeb3b3e3d04dd3f0def8d3b69c58c3b4cd8923cf6592b3fd9055038b8c99b38ed73ab3c9fa2713a8c42a638ab9a053ca3758c34549b57391204273bf975b13c0f9a5a377fb17f3b8f76f13870f9fe3a2964cd3ee74bd33f900ebe365ce2233d95c21e3f7fc005415a7c993bc0198b3a05ef4d4148a6533f76fb5d3fdbdd403d435ccd3bf28e0d3c1ee5ca3cceb2ef3ab0a14f3ce9690b367535a83b03929b368e21f73afa40dc32afbc013c9f08b93802890c336409073e60611f4029b81230fe9e4d4212a6b13dad7aad36510c7740c06c3b449003c838c951b03a6c935541e5f7cb35ca010241140694404ddb7731bfe7213eaf1d5040c9d17836c41f6a41b0b867381b8821386ad00543c4ce6540aae82b35f25bbe3fc22df6415ce60d31d873db3f89fbfb3f35c074346e7cb939286a393c85927133a6b77b3bcaaab835b4d8b43a74b459367a52b33cb26c993c1397a13c7be4fd3b1477b13c6bfda53d4986033f9dff8a402f0a4441815a0638c57ec43c9b3e57420ad6873d722f283d5213393531f19e3f085c463da8d91b3ace997436d030963b31f1af35ca13153c99d7053c7752d0397c8dc733ab63523e44f0e8399e5b8d3b17ccdf3c8095e53ab2f076395c7e9740f7d08c3d15ce773bcc51503bcb81ae3f22baeb3e8db2a43d506dd03c1b64103c3318273de3965b3a0c2be13b4b099c3ca1945e3974feec39ad683b3b1a1d6639c07d0439cb4cae3a8b6ffc3b200ba73a2014e33ba588423b1ce2c73c07abd53bda4bfd3c3d29493c00d8a73c41dd953c9cf6ec3cfd23db3afdef3a3b9e9e033ceb05203c02e0d73ae3f5db3c200d003b5a8ffb3b442fdc3b6b71fe3be2779f3b46882a3b9ef31d3b1b19e13baf8e6c3be8b3aa3b5239d63b6c39b13bcb91963b79c3a63bc166513bb3df403b60dd753b6381e23bd824f93b8775013b9804213bb66e203b642f183b7e931b3bbaae413bbc1ed03b772b973b89d4a93ba3f6993bb99d773b9b0e8c3b907e313b90bae43ba59fa93ba658753baa16423b91764e3b9911b13b98c90f3ba5a7f93b99f71a3b9d55983b9508273b9cd8e13b9a2d6c3b9c5b693b991e183b98d1233b994e403b9c3df63b9ac5f93b9a05b63b9a5f473b9afb683b9ab1893b9adb7b3b9ad24f3b9ac7da3b9accc83b9aca70,
  0x3b9ac8ba3b9acb573b9ac9a13b9ab7153b9a7c643b9b18763b9b48d73b9a6d2b3b9aec2a3b9a8b1f3b9c666c3b9c10533b9c57553b9a4b523b9d1ad63b9c56543b9c017a3b9cdaea3b9c75173b9962063b93d04d3ba018543b9f0bc23b9c2ac83b84a8f13b9160c53bb140a63b88d6283b96d7e23b8cd2e13b991c3d3b99cbe03b82fad73ba476933b8325193b99864e3b9d68e83b9e10b43ba687b43b65894f3bd8b1743b7d5ced3bbcfbce3bcea5433b8177573b7dab413c2b7cc43b8a14f63b3927363be98c743c081cbe3b9dccd73b5a30d73bbae6ff3b9d37df3bf6b8423bbd89eb3af0ee293c5931aa3b4d664b3bbb3f6c3bcc4bd93aaa46f43b4ca2333b7fd7133c2193a23a5ccec93b25012c3b0d746139a5fa763d97c0bd3b83279e39e597bc3b2232443dd939403bf891853b83263b3d4d2cde3bfbbcf73ca576753db435f03c987cd83baf63d43c8658063978c7e73cb8119c3cb4406939a970f53918caf83992e6373a3da4553bd42cb13a94da4f388f48eb37f3c21241362d2a38f125fd3baec21f3da2fcfd3a95d4203cb2d3423f3374204293a293363870ca3bc285c03f3fa9903fe6fbd53e9457e73907c27e36b7e7f640899ca23e40baac3a536e8f357188df3b9dd45b39cb849b3c797fb43879bef235fa2d70392759683a3d4b8836b52e5b3fba2ca43b7e51a530246d4d4136c6833f506f0a40106a3434e3a75843162c05404ee7453f9310683e2687f33addb49b421aeb8940625a63373a750b402473073ab7689f3e561891356fbe7f38839f1a3f4553383a85bb0937b405a5348cd03e409b843d3add060834f964773a347c2c4053a7b936582343395394ef3a655eeb3e63807638df7cd134e7446e3f56aba13baa92ef3e561c9835bde03d3f8e033d41276b4f39e2c7983da0a2023f70745e3ff6442343f778bb34858aa63e7238eb40b1ce774221c246320f518d3b249eb43fb30a8d364d083a3b5e5394392648fe35dcaccc383a7c523c26bafe399ec9693dbf28ee34af85e53977f1803e6e267341fee3b336f8569f3aa876253de93d244016e1113f59f9083bee2ce435bf690742b24d993e8758fe3c794bdf3a0e10ac3ce6ff693a2246a13992e93a4010a47738fbe12b37a764b33a07b2543b9c9da53b4509d5395a7d8938fdccd8396fd7303d0a8c433ccfc96539f749be3c3364563c0774ca3c1114b93e2bcffd3d5107b43c35bcbb3d33dd313bcbf3753c7544e83df9c7893bad2094398dc54d3c0891a13d81222c399eafdd3ab6c47d3b169aec3a1a80743c0063c53b20cd493afc63203a5c656d3bc787dd3b6664af3ba334c83c0d8be83adac8cf3bccd9cf3c38d1483bc0ad053bc5ca983b6f7f213bab53803c3d09d53be2dc743b4997963b955f2a3c1c35363b83b8553b8514e73bc640d73bac92b93b7f7dc03bc60efd3b65be4f3baaed193b8ec0453ba2ce923b99e3c93b7951c93ba363743b7e7aef3ba387883b97ee853b9610d43b8993723b926a123baf66c63b9538993b8941413b9f9dce3b9d72373ba2d1263b952d1d3b9973483b9c98aa3b9d74ca3b9a20953b9d56fc3b9bfed43b99a0b73b9b89f73b9b72593b9be95d3b9a4cfe3b9aee203b9a26a53b9b6cae3b9af5933b9a7d0f3b9ab84f3b9acda43b9acc473b9ac940,
  0x3b9acb283b9acc833b9acb8c3b9ab8e23b9ae6bc3b9adc4c3b9b18663b9b4c413b99d76f3b9aca453b9a6c023b9c43713b97b2f73b9ce92b3b988fa73b9b92123b9ba3933b9460203b97f9d13b9a9ad43b9c8e423b9dbe573b967a673b91f1a53b8f3f2f3bafa8ed3b927cd63b9833703b9252423b9a606b3baf5c703bbb32e63b8df50a3b7066fa3bbaaf1b3bcce45b3bcdc3893b998b5a3b8794e13b9b847e3b8f9e393bfdf4653b85716f3ba8c9fb3b39e1403b985ca43bc4e2433b80521e3b6080453af9822d3be68f6f3b94989d3b8595a63b5148583ac69fd43bcecde73bedc6b03ba460b63b0a38b93b893d183b8e689b3bca32033ce435933accec723b16cb743c3a47ef3dbe0ffa3c18554f3b6502413aa6c3353c4aeb2a3e5365643baff4053b7286db3a0aeb123b853abf3bcaf95f3c623cee3a3503bb38497d8a3c99e9743a7312eb3b21cec83aaacba838fef9713c7fc27d3c2fd03a3d9caec4384aedee3d757f023d48f8a53ca7fb363d145b243a252a2d3d6ba11e3e862e573b8acbb23b44776a3aa367ab3b2430cc3b10594c404368f1382984a03a52c20738db221a3e0143f2385870353e8c38c6387376593a6dbd9b3e77b840382043323bbdd10c3a0552a03be4ef243fa6e0a43a1730f23e4e37d037960e613f5277b53cf75cfe3c93a17042bd388133acbd9a406885b53bcb149f4290c03434cc09cf37f3de6e396babde4090c4993c9cfa0e3b78330f2f66b9c537dd447b3e8ea7813fa594fc3c70d76f36ad02bd3511002542860f643df3659d3e78e8f533991a033de9358e4146fd673fdd9736415594ea29017fac42485274406d3be040e412d93bba30703402a1b93cbaebfb3d941dae43feeaab35fc73d3360a092e3d7428ac3f84fe7c40f3f32c387d35542fd747623c4f7d2f3d7cbe423fc6438c3a4a0460387bf175330500b0411f00c13ab1e964407e740033b5dec94236e75b3af1238a3d9e4dc53da3e3433704b48040af661c3a867b543ee4ef8b3bca4c093a2032c73be5a26a3841d3053e5e30c53af04f9d38c7c36e3d93a1993760d28a407dd6a138448bc73a33930e37e4c354417f00143b1f31ae3bab4f793a6a7c6e3bd6c8c63b374fbd3d7cad683d63853e3b54603f3cc5c8473ada38d13d0ac29f3de8f37d381ff0203d4a51483c888dd33cdfcb3d3913a1b53a14875d3c0824b73adb82273d3dcddd376f20a43a858c983ca94cbb3b9eb7483b29b65739f8d1b93b9f00163b0a51383de4ebc53c58afa73af0f60b3b67a3813bb2f93d3d8c16813cc109433b36e3cd3ab245ce3d0ce5873c263fd03b2c35c73ba798823b29b29d3bce67993bbdbf5e3bb9f4a93a9f29c83b805da13b9a497e3b4fe8383c10557e3b06eb033b470c153b806bd13be30fb43bae727b3b3e218a3b9e752a3b70a4913c10029f3b97b8143b7dff793b9b26c93b90dc763bb7ea3a3bc07cd43bc9f2763b6dd1d43b8594713bb662713bb029e63ba38a083b8ff9073b982c8c3b942a7f3bb060e93b8e05f83b9365e63b9bf53e3b9be3063b9bc8783b994df43b99737d3b94a3ae3b9b80e73b9ccd3d3b98d6713b9cd3633b96fa5f3b9c46183b9b40723b9aa8233b99b66c3b9b29733b9b37153b9ab2893b9ae6c93b9abb233b9ac9cb3b9aca583b9acafc,
  0x3b9acbe33b9aca523b9ac5f33b9ab8f33b9aa93b3b9ad8263b9b051d3b9aba2b3b9a7e9e3b993bf53b9af1643b9c61d53b9874c13b976dd63b9db44b3b9ddfba3b98e5d23b99fcf23b990e5c3b9183cf3ba419ba3baaa9863b9ce37f3b98388a3b9349bb3b9f35983ba7f62f3baf74c03b9c9d3e3b91a67f3b9b8d653bbc3e9d3b8751c43b81ff623b8537523bbd59393b7aff2d3b8b82833b81a73e3b8cefc53b61ade03b9badcf3b8509053baab4ad3b5156cf3c14798f3bc2f19e3b1badd93b5e58bd3c08f1583c1ecf443be712583ba1f9483af8898d3ba14b833c7a39473bd565cc3b3aa1363bc896513baa9bdf3c120fdb3b70956c3b52d6b63b5f39e83bc979e13c0a68373bfffeb33a25de453a862ed23beea3f03c6045ba3aae00283a21f7253b639ddc3bb633ba3c527c0f3aeb15813acc83ff3b0d30ef3c2aa8e43f4038253bd1e0213a60802f3afba2513c9d76c23d2351d53f0b87593bcc08a338cd195b3ad8693a3da7c6033b076ede3d19625539e511db39d2bf183be2e41d3cec43af3975d1db3a0af4f739d09e413bde692e3f8d023939a92fbd37e5e8213957785f3f8bd022396b078d3f181bd8381c60703b0057273e8ef27c403da89837408c263b1366d03aa057a84286d3f53e70970c3f450ed932c081b33ba46c533c3dac574081e4b03cec106a379fdb94397dba2d3b2fa1cb3aca38033981ad033bd68fa03a1265e63e78eb9b3a86c2743aa1086d3a81d51a3d749bc3394512bf3e7613013aca8cef3d8d37bf3cbe881b3d2166ed33de81cf3fc02a893777a7203f4eac793f4165d13af9730637bc86903ce48b6339588bc03c04d49d3f021cca3fd5d01738184b4d408e4e19340e9a2f3d5d7e903c6e3bfd3e197afc39e7834f3d3c47263885f7233cedc5c638bdd4443a2fcae93b91a0343d81d1713a00e3293c909b3939a5567e3bd4f0543cbbbccd38b1813f3943b7993f2bf96a403613ea3afcf1223ce50747322001893fcf0ae73e740484413c43153a7022c43b6ad8bb355a2727401b8bb53fa460b83971aec0378ee2153f930805391dc44b3eee33ad38af5564377c901a3a2da55d3fca70e83abf5d2e3a1135853b396d503970ffbb3ce0cd703ca457d23af188fd3ac593bf3d2615553c44d9e03dd8e1943afbed9a38a9e3233c77105c3eaff23d3cbe57643b90434f3ace34183a20bd993ad5c6ac3e7ec02c3c2e23403ab8abc53a30bf003b34a2583c55363a3ba7e8973b9b13163a5d62973af97a593cc715013b9f07b73b2e33b13a544bdf3c09849c3ba7c88f3c59fcdc3b663c0e3b38ed0e3b566e563c325fad3bc869273babe3853b1383bb3c17ec6d3c7c92753b5064e23afe9fa73bcb6a693bcd5b9a3bd6f1d73bfa9ebc3b6604003b1b2db43b8704b43c0e365a3b67a2d33bbc11973b4b04d33bbb040f3b8426293b90566c3b84bffe3b9b1d6e3b96e3653bc0cef53b830a523b8586633b9c80f73bbb96433b8598df3b97c3523ba7ebb63b9d66bb3ba0d9003b9de18b3b9432f73b926eed3b9a99213ba68cc93ba6ec863b8f6dad3b957faf3b9b1d823b9c07273b9bf1a83b9d222f3b996fb13b98327c3b9c9a1c3b9b36a03b99a40d3b9aed803b9ae11c3b9af4ee3b9af40c3b9ac77c3b9ab5973b9ac0933b9acee33b9acb53,
  0x3b9aca003b9ac76a3b9ac9283b9a91f53b9ae8b93b9ae6843b9b49853b9aad263b9a778d3b9b83193b9b35cc3b9c2df93b99a1923b9cbe963b9d5f2a3b9e1cef3b9d67b43b96092b3b9b07693b9774003ba528d03b9de6c23b9833993b91715c3b89d2c93bb004a63b863a9b3b95c12f3b6f7a013bbcb78f3ba3f0c43b7cf0323b8ac5b93b6bdbb93bae5f0e3bb7636e3bd497593b77a2bd3b78f0b53bc6b01f3b8360783bfde7e53b9a96873b84ad353b9081723be517123bb575c23b6143c13bab2a153b271acc3c5410983b85dea33ba11fc63b8cbed53b713e693b72769e3bb06dc83cbdbff53a45f1283bcb267e3bf5f4093af71d953ba72d073adaaa1c3be779f83a2710d53d64f2323aed7ac73a518dbd3b6324fc3bba4cb63d099e823bfb2f2b3bb6a74a3afd24c33c5f13733d2317b23b2ee1d13d98a96d39b29c533d5a33af3bacdceb3beba86a38e2cba93d015f213bb31b29383310383ee640283951832e3a2f8c533a849c4a3d73e901392a6ab039175178419df18939c658a73b9abf56388b602b3cd0bfad3e49a1913bc7a61c3eab800b39579f143e021e133ab92b163d191f4b3d3a0ad638ce1cfe40db6a993aa468363d6d1cfd35a20dbe3eb76f7d36328b133bd2883740a5a83536c734db37a599eb39bc1b8140c37e7231bf84993d46371d3fa1f13b3a43ade03cc9ba9a3bc529293fc4715f36d235f839f3124942edb5273d330235437de58a33518df73f99c6bc31f9337a41e7c8b83fd774933b6a930439e40731370fe5514181199a35a28b023f1bac6738bcd97f3a4654103d272f62438033ea3c3673022c284b6e3c5209b0429d37453ba4776439c61368394749c63eabc9f83266ce7a41fcaac1372b15cc3a7ed9633be983e5402a9c0242a651fc32014eac3fe656313466fce344b071333de4686f4182dfdf3864b08d37c897343ec25c883bfc0f3c3ae10a833a17edb53def3eec3db543253117b9ec41a32d9f3922c63337f1c92635d1a9e44310eed23b952ba3376f9cb83f07aabb356cf2c43e2c76913bf313a940befa2339e0da4a3de143843d44e6373a43bb5f3e5ec4e43a0108ac3f477e6c3b7d624e3c7661743d162bda381e793c3a41d70f39b2365e405a5ae0379bf68b385dc81f3cd6dae23a3893c93a7d759b382354b83ec0c6f138f4fa7a3cdd59fd3cd9e2863a1fb1b43c5a2e463c8de9a13def7e093a2258cb3e22f2f03c3ef65b3c8624393c78c05b3af469c33bbfe6cd3b8b395f3d0b35bd3b9791433ac3b11d3a02e7d23ad0c1e43d7d56543a041d573b8e5d4c3a7ddba23bd0a7823b0468823bf682a63b7f7ee93a6bc3c83c81a35e3bc69bb93b9065803b8b182b3b78a9853bd3be5e3b6c1c4d3c9a1d223b3f64c23bb8b00c3b6d003b3bf87ed73bc94cab3b84bc453ba251483b9dceab3be3fbd33b84ce653b9ca8b03b738f3d3b7393893bc2e9623ba8c8033bac63973b548cd23b87e4323b9060ee3ba434473bb5a00f3b7531de3b99959e3b8fc9753bb8d5b03b87b0e73b9633893ba01c223b9bea673ba4fbea3b9c6c0b3b9b5a843b9434263b9d953e3b9e3ff03b9c82713b9c310f3b9892da3b9c359c3b9aeb463b9a4e683b9a25503b9ae04c3b9b2c1d3b9aa1f53b9ad83d3b9a92b43b9acb733b9ac7943b9ac9f4,
  0x3b9acb423b9acb413b9acf5a3b9acbf43b9abc203b9ab5913b9aef3b3b9b54a23b9a5b9c3b99bfcd3b99a5c53b9b3e8e3b98676e3b9a92843b9c9aa23b9a0d483b92208a3b9de3953b9e7a723b90b6873b95ddd93b9f3cdc3ba623a23b9d00bf3b941fcc3b9013803b9a8f733bb564673ba4c4983b9d2fa43ba7a11f3b9646463bb6b0153b81376b3bbddee53b91a5593ba269513b8da1383bdebfce3b8409203b38d37e3b7f59ee3c14dd8e3b8d113d3b5906083bb304d23bac35de3b5024603b8d1df73ba6cc8f3bacb3f93b85f8883b646a433b33ea633ba7a89d3b999c203aa484a63bfe27223b5a83383c482dea3b25212f3b4a38143be0940b3c9003103bc773a73bcac5ab3dadd6623b866a853a72bf213d5412973c799a9a3b6d33f63afa30e33be1af1f3b6ed30c3b0faf213a052b6e3a2008183c68d9ca3aa8c8ad3a606d0d3b4f69243b732c813a5c9ec03b4bce3e3bcaa64c3d446afc3e9e0f2c3891c6553b6be7d43d59b5053ea28c6c39728dee3d2249953ddb6091397986893d2971c33bbdfa113ac6f29f3a2d40a03a41538b3fe90d803c2cd6e038f1e0e3350535053bd2969d4106c12238ae1ddd3c44ee5536aeea893e2d4af83c6ce2c73bee00cc36f2fff63f6cf29a3d6b78fc3f60081c3b97b7d53dd8843336a5e0de3bd477714197ab3e3e8cd2ae3871d9313b4cfe2d389c14b83f16047e354a08dc3b3b5a463a4cdb673dee1a253d74c74033cb10f740ed721435c673393c7b02033e63d3293c6d57153e90be303d9282ac38a683093870bb543c52e1ef406b1a6e35e481714365ce0636f3747b39cc7bda3af779613c270cdc36e0d314430245e2374a1bde411706883d70675639dc1bbd3807d9353e7c5b773de1c89c3c0a935b3f13b6e23bb79304343e93d140e4d31b332bbef83cee70dc3ec357a1389b5c6e3bd0ad9936cc951d3fcf0d9837d4f6f23c9d59073897bc9a40031db141fc28e63b9570db36fe7c993e4409c339db1c11411884ac3ce1494c3d487f5a36f843723c7b29663b492fa93d40e354366dfe443ab311d939318327409509993ad6441a34af576e392bc4013b0de04b40e687ef3a6f5cda3a0568543b73278a3cf43f113db0e2423ab154093e580a123dad682c3b1805183fc787cf3cbd38513bb62e7739a16f913d98c6333d3eb4263b7f3df83a8c37333954fe183b16adc83aaa3ac339dde8fa39e449cc3baf2eca3a423ec13a4fab413a6f89083b66f28a3c5390823afa6a1d3bc35ae43c9983143d79d5a63aafb4bd3bcc2b0c3d8f19b13c1641353bd79af43c9885193bd5b3e03bb3075a3b1732c23c2586d83b6c59173c2c94393ac370ed3b6c6e7f3ba1bc503b3c68693b6018873b6d655a3b916d193b9263043b8208993b248f953bbd593e3b99c1eb3b4aece23b80bc2a3c2496203b81e8443b48b0de3b84ad533be537c83ba07dd33bb3fc593b8dee053bc5766b3b8bed633bb52f2f3b9c47a03ba083f23b99ee073ba439ec3bb0aaa93b9711453b8f7e583b8c6ea33b9a6a2c3ba51e1f3b9f8b063b918ae63b9190c43b9d0ef63b9dfe6c3b9382903b997a493b9c89b73b9b71cf3b98cf713b9bf4503b9a050c3b99f5053b9aa4aa3b9b9a063b9b10893b9ac5133b9accdd3b9acc233b9ad0713b9acc453b9acadb,
  0x3b9ac9583b9ac6553b9ac7ff3b9abdfb3b9af7d83b9a86cf3b9b01f73b9b9ffa3b9a2f8a3b9b8ba73b9b02133b9b47503b983b533b9d243e3b9e36dc3b9a55363b99e0cd3b933cd03ba231603b94bc993ba167fc3b951ebc3ba5a13a3b8aa7793ba421333ba1e1b63b89240f3ba112e83b92ef473ba06ec73bb615e23b8174fe3b985bbc3b6549113be18b623b81aa873bac9d783b7c83163ba433b03bca663f3b3678d43bc6c85f3baaec633b86cad33b6d852a3bcf127f3b7a56843b49941d3bd76cdc3b5e56683be8f2013b7a76da3be534933bb85ab73bdf3d853bcbbb743b7765393cc3f79f3b37afce3c92e7773b00c1c63b2ff1663c8e29c13b0a472f3b0ea7c63a2a02263c704dea3acc185939e6ae653c2498ee399eafb13c99076d3a5870393d695e043aa7d18f3c0994f03bd3165e3c96e3d73da0467c3c19429d3c4f0ee83b463adf3cf535573c0f7bb73c359ea33adbe0663a703e1a3d5590fd3983394d3baa4bb23b60badd39d1707b39fe3eb73a71f44d427c5b69352a71483cace6df37f2a0d03ef23a1e3d59139439f764043c0e87bf38ddf15b4110c5263a4b7f493b35a17f3b2fc9c63986619e41b545883cd0d7413b0e9ff1388a61673a2210f13c3848ed3eb078503f2084963243e49f3c7680513d1008423dcaa75f3401a0e83d2ff26a3aea9c613e0586c6413e962533a2bbae4162120636eebe123eed54393dd1c8d93eb931f63dc0616b359cd259413ef5cf339ef9ef3e5ff86e3ce0a850354fa5654162981d38d9ea1039cbcbc836d7cc963dcdc78a3d84de2d38058c6643c4c5ae3a734a0d403e22b6341d58ee3f421b1d3af166a643ad070b355229703cb435323e798fd536e900de393c677c374271c34023fc41382ba5d53d601b8a3d929640343d95f4435f6cfc35be37cc3c8def0e413be2a23c8936f83e9d857b37ca22b8421a88e3316c8b0b40aefdc33c8bdd9c3c42c3913cd252a7334dd2473b285ef94017fe483af673ba325ab66f3f5d50973f1b277c3ab81e243d0cde3f381834593b789c993cd88d7441a13ac63a36d0103d60d1343a614dd639e063cc423bf27239a7c2853b06efbf3a2057403ce2e3713f4742bd379959fe3b32e051355cb96c418710b03919d10d3a33f11f39f1f3263a9d4e623aacee1c39fd9a523dd982a23b1033cd3a3758ac3ca77f723d0d0fec3d8cf8983b2b7bde3cf618483bfb46013defd1683cb5ffd63bcfaed93bedccbe3ace37ab3c9ead503a9023f13ca24ea1398816043b9e7fc63a11a33b3b2674203c3a432839ffce923b0a7d333b72b9753c8294b73b0b36933afbb0413c99ca553b2100953cc5de253b5a3f053be92d083b9670393bbf03a73be4e3523ba0d7c83bb64e433b799b383bc985223b7af2073b793dde3bd0d85d3b5c51443bb24e323ba8a9d53bb689543b3f32413bdd2f2d3b8534d33b8315693ba996b63b8532fe3bd2ce133b6a6aac3b9a43273b8042c53bb1fe5d3b994f883b9c8be93ba54eb93b82f7053ba2f7ba3ba7a9833b88e8a13ba5254f3b9808f53ba0f1543b94b3d63ba30f983b93058b3b9a9d003b9aff5b3b9cfe103b9cefc33b9986363b9ad6653b9a4c963b9bcf973b9a0f483b9b755e3b9ac8c03b9a9d223b9aec633b9aba6a3b9ac3693b9ac6e23b9ac999,
  0x3b9aca0b3b9ac9693b9ac9733b9abb453b9abaa03b9a954b3b9ab8313b9a6f273b9b02fa3b9ac9f73b99aeec3b993b183b9ce80e3b9be8433b9c66a33b9ae3753b9c61233b9c72e43ba258ed3b9a6a6f3b9a39953b9a1d7d3ba49fbb3b9bafce3b9e46093b9385623b86aa1c3b9ec4b53ba28c493ba477943b7b47283b88d1573b9cda243bad5e023b8737e73b7497d63b93e1633bb9297f3b84d4ff3bbbe8fb3b872aa13b6db5d73b8ff8913c1341f93bbb05103b9b9b763b9d10ff3b8f1ee53be898903c1a35fa3b9912e03b1125263bd5b2773ba5a3ab3bb31aa93b33351a3b0ee9083b0b0bd43b7adc473bce7a7a3b94f4b53ac12cd63ad61f823c1a43983d3b298c3b495fd13b2478423c2b4abf3caf6a3c3ca3dc363bcd76c83bf223273a4117873d0aed3a3c79d06c3ad7c448394213983b8eb0263b6a20f03bdab5f73af807383a322c16398457bf3d25671b3cc8ba833b4db8333a6690773ca0e4b13d38ae913c3757473a7c8deb3c9bbf583c7dcf883b64359b3d239c8e3a8470743b42aa3239a1481a3e96a95d3ad0b8ba39b545c43c1f9d153cde279a3b505a5d39fe1f803b9e4c6b3b8d41bb39f1ba2b40aced8639e316a037c5da353ccf7ec23cba3c4a3ae9d4a93bd6e1153e23b45139b97c463bd884223dc1c26b3cacd60e3964f3af3ba124d23aeed47f416740f43965b852371011aa3afd6c503953e4283ca8f7343e41a42138a0f22e36861a2b3bde000e445efa34378ac5263a1ca9883e24d3aa3972bb664459473040cd3c8338e114cc31a77e8d400c541d43182da63b448b22366a5f9c3708c6be386f6cf142f91c5337b77e23383e9c61367569703c61f9b24292038e40ca82ee3376393239e323283f8fce5d42bda2333a2c6eee3ec3f58438128d9037eb6e3f446f479939dc2fd1356bd57a37a590063edca4b23d40b70c39100d7a3a0a955d387c8f4e38b846a0421c9fb43b1419d73d614e1f38d699e13e3038a63c9fc02e3c776c0b3be12f253d1fba663ababc6d3c2309f93d4495313cfba32f36ffd4b73a006af9408a252538c9afa93bc4c6d03bbe154d3aceda4e395bd3873cc3101c3ba1fd843a7555b03a7167d13e5311b439cc682d3c323ba13977eec43d3fcfc73c1353843c99b3c83ceea1a039e7179e3bf092683e0040ec3c21aaa239a75e5a3bfa8f953ca6f84a3c115e263998e3893b9799333a16408a3c0efd713b42a6ae3c1f408a39e86ecd3ad226873c9d1ab03d8365923a430e8b3baa1f9a3c276bd73cf145083c1ebfb03be1fa963b23d7773b1d44233cea36e33bd59f1d3ac4f61b3ac49f843b6a1a3b3b6c98043ba9ec6d3b5e0ac43b0dd3b53af35f903c0aa9dc3bd7a7843ba3383b3b5611253bbdeec13c2331b83bc824d73b9929693bc049d13baa0d983b92e4b73beaccc63bbd3a173b6e4a323b58018e3bc86d773b845a153ba8a0ae3b895dee3b773f683b8745ab3bb43a473b95bfbb3b7f8aaa3b8ac4e03ba2f0373b9caa823ba60ebc3b94e3bb3b8e04423b9b99923b9ee6e83ba8cd483b9d563b3b96dfa43b99a30f3ba4a61f3b9b663d3b9b05703b9a5f313b9ce17d3b99bc673b9cf3da3b9971ba3b99953d3b9a7b303b9ac0ec3b9a776d3b9ad27b3b9a993e3b9abb833b9abf823b9ace193b9ac8863b9aca36,
  0x3b9aca893b9ac2ed3b9ad1543b9ae85b3b9b2eb53b9a5f053b9ab2263b9b47be3b9bca7f3b9bc3c63b99224c3b9ad9ad3b990be83b9c26463b99030f3b98c6bc3b96aecb3b96e4b63b9792063b9921d33b97ce6f3b9787c93b8f1ea23ba5b25f3ba0695f3ba0f68e3b7c697c3bba00783ba8fbd13baa09613b82200f3baba1b63bb7aa9f3b9b85d93bc00e2d3b87589d3b9cc5c33b94f6d63bc5f6cc3bc0d9863b70f2893b9cd69b3b5fb4ef3bbc90d23ba215ed3b55b38a3b5f12a53b6ae16c3be463613b320c953b2812323b57f6623c33ea543bd962cb3ae957353bf7ea503bb028253c42e70d3bf5ed013c257ee73aae8bec3c049e8a3ce4b9f83b6a89bf3bb2c63b3a1600f43b5648d73bbe8ec43c6cf1d23ab639303a5114fb3aec09ac3bb2841f3d67b4d03acc42bf3a18ed293df66ee33bd3982b3c6caa223b639fa53cbb29003a18e1273d8b1dbe3c90fce139db529d3c0e027d3915e2a63cd5100e3af44c613d42892b377012793ba0a5df3b94418e3eb927333b96feef38e8a8833a21598f3f9632ed3bb272f83d8b64ae39dcc41c3c0e67ff366bfe22417d77b43d2fc9333a6df95436f478f33a8ece4540a381253b66ba843bfab02235da683b3eef216f3ca98cae3cd215eb38b16cdc3a6337943e26ac213b41488e3a5248613c0084c639f27ca43c2938593bb23705419519d13743d32e3b4ad0893b6fb0b6425d08b83daa4da135b821603d2117df3e092b1a3c9a9f6036d73b433d33b9b73907527338f7e22c3c1fe264355bcef5407a0b743a887e83388eec06375202cc43069a133b8d3c423c70c0573f8660343aceb14a3d2cf7f03c8a747c3aa78a7742b8fa033837b69a380c58fd38dc5e7a41b5fe6133a6ec4c3ba0fa403b5575193931f4033cc7c8a03861358f3cfda0433f5eb3c33daf05d836001ae53e3b20b642b6efe63bea28563bd892c7381afdc83fd5a6d63c37b1a73a5083f439e42d883cc974513a8c2f91391557333dfd271838cdabd038e551d93c497ea93c89bf133e7ac08e3650b45a39aac2113bf9c534410dbdd83a9c74d23663c9543b1e32ce3cf6679a41b7b0d2378f60043b4e1cc73a9768a13e3746943b45c69f3fd4f0423b9053eb3959f4ec3b0bf0cd3eb4b5083c52e2993bf28db138688d1e3ccd89323b81b2fa3d0c461a389d40633be36b2d3ae0b3463c2554903c9919613a19f7263c1e39a23af7502e3c0128463b4b936e3d395de93a06ddd83a120a123ce088053c3731e23ac5c4153a0013c83b06346b3c7902c93c61ad893b9586eb3a7e479f3bf3d1c63be23ab23cfd0dfc3c4185e73b45d5a93c09ff083bdc79d33c4f83e53bbb5fbf3bd8d21f3ad50d623ba738c93c0bd0933b28389c3b04ffcf3b1856003be13f143b50b5ac3b42b2653b42498e3bbb78233ba8e9f83b81cc853b9f63fa3b80bf903bc5d4953bc9eb2a3baabb953baded993b94835e3bb21bf43ba6c5ce3bc4acae3b9dbc203b84f7173ba82b953ba07e103bb59eb63b77a6a43ba014d63b9cebb03ba09b863b8721ac3b9ab6363b97f7dc3b9736563b983aff3b990d303b95ffaa3b9922fa3b9a2b9f3b9ce9ba3b9b32993b9a9bca3b9920883b9c56933b9c09cb3b9b34fd3b9ab9233b9a81a83b9b25153b9adbaf3b9ad3a63b9ac17a3b9acad9,
  0x3b9acafb3b9ac9a53b9abd713b9ad5c53b9ac0a63b9ab2f73b9a577c3b9aa3723b9b76ee3b9ad1873b98bb573b9b56fa3b9db47d3b9d112b3b975cbb3b9a4aad3b9dacb33ba4e74b3b9a38083b9d21333b9902fc3b98881f3b92a0c43baa8dba3ba317943b8c7e0c3b87a5893b8d507d3bba75483b9b9ba43b67c0893b97f1553bbfacb73ba726713b6f9f6a3b8bb95c3ba2c3d93bae9c3e3b9d14f13b68327d3bd74bc43b90942e3b4cbe893bd8afc43be89ed23b5cc0073b6477823be15e873c156af23bf4edb93aedd2743b47bd9c3c2737903c3514b33b101b0f3b8e528d3b8a9ef93aca09403ba350203b94f5e53c1584373b5cd1ab3a2b0d1a3be4ad2e3d2f5c013bee62893a2210f83bb676553ddc12263b983d553be92c343a510f413d1eb41b3baa1a0b3aeb5b0e3a5625b93d0194bd3a62f4933acb02c33ad55ea93c857bd03952d4d33b430b403c4807e93e30bc7a3b024ea63977900f3a72c7a7414a1f9b3b43f4eb39fc3a7b3b12619f3e73a8a03b8a4e753802f7393cf098513bf6fcd13d4ba4ca37edac0f3ab9f5f53ec3310c3b6e837a3974d6fc3cdeca003cf5ab893c11635138a3344140f2de8b3b3d78503b23df783672c5773d8ad4b83f18393e3e6ec4e834b5eac53a74861c3de78ca23c355a7a389f414b3e64e5773ea78294367358bf3a644e433cde56033d01e72d3d932a0833dbdcff3c2cd1574128ee4c39a8a2de35dc9a3f3a79b3ff4281d76837ea817940e12c9839bbf1353a6eaa89418ab1693c2479dc3c8bac3f3e5999193a283da438929cd8425408e73f88514030bdd1763467db083dee40f840c32de83dd2872d3395e532312386bc412a8e62420df7af38860e273d5e5d343c04fea13c6a3aa23c314a5842414692399dd17d395700453fdeb44437cfbe5841e6834d3958929833cb22603a67db2540c4d24b3a753ed435269f683d9e27653bd3dafa3c751eb53b85b864368cc93d3f9720523f12fcf83905778d3ce0c4fa3f1737c138c84389370a4b89402ea8213e088f843ee1f58736505d953b7939b93b59e87d4191af7f380556623cf5f03f3c39f0633c7af24939e614173ba31eda3c59f9913bc565a03726c49a3d4fb0453b177d213c559b78375cd39a3ba87ca43ca9c1e13b2ce5253a19de4a3a61c5fb40f5cf753a6f4058395e6ad03aa9ccf13ed43e113c6c841e3c1bb27d39ba17263c59baa03c05aeae3bfb25593a547cfc3dc0cec33aa40cc43bb8aa703badb8683d6d64be3a3debc73bf51e2c3b4ed9ed3d69cc763ba78eee39da7e2a3b3c6c4d3cbd68713bcad6e839cf9d623ad05a9e3bf094153b93fd943b82a8243aa623f73ba096dd3b92e08a3b547ccf3c58c1b63c1db3393b9a3e1c3b0fc8743c1129373c4995f53c0688863b600e963b56f1bc3c0abaac3bc9c5623b5a20bc3b7c2acb3bb5c49f3b6e10ab3b8eea563b907c803b98edac3b8c8c3f3b5fc4f93ba2e02b3bc493383b8da9603b6d57af3ba1aa7f3bbf2cec3b8fdef33b9211843b8d416d3ba93d0a3baffcab3b916c303b9a19133b9b49743b9e0dd03b9a853d3ba3c2953b9bdc193b9884543b9819143b9b97743b9d1c4a3b9af8d73b97fbdc3b9a9fd43b9b42ed3b9a8f143b9a2c2b3b9ac7cc3b9abcd43b9ad8d83b9abe033b9aca3a3b9acb2f,
  0x3b9ac8f03b9aca7d3b9ac8713b9ac7583b9ae10b3b9acffd3b9a7c493b9a4c873b9b6bde3b9b8f513b9a63013b9a4eb03b9ae3123b9ad29f3b98bf0f3b999f973ba0c3b13b9529e63b9927d03b9e813a3ba4f8db3b931fc73b95795f3b9f10553ba4b0d13ba82dff3b9ffbda3b8c3f1e3b98eebc3ba275b23b919f3c3b9979a43b95da5b3ba3d6133b7cad173b90ee3a3b94e6043b9189113b7069d33bc0d8193bc1ce583bb137953b287a933bd3fb983bc28f943b98b2c53b8f48313bb7c2983bd12cd53b60b6e43ba3e31d3b7176733bbf43a23bd5204d3b8d26ec3b8089243c1960e53b83e0de3baed98c3b054f103c37098d3bc8ed233bae076c3b2b8ae53bba12ce3acc79573a8be3493bf5ac223c61369c3abe99f03a76928c3baa46033b7057473c7da4ef3af7667b3c60c68c3c18d4d63ccdaeee3b9880643be3d8113c5d084d3be0ec253b8e64893c4770a63c423ab93bd31e4738f2481e3a27c87a3dd5c0e93b821e813b14f43a38ba7f783eb339f53a09cee83c427c303b0da6033bd3cf1f3acc5e2d3f05e1773b0ef2d63baeb7cb37cb252b3ac88c3c3ba779d340ff36413a47f70934ef41c83bc9cc983d2bf78e3e5fbf483ae39b3e37b903933d35d2d341d44f57395fcaf73b71531d3a12b0733df13ba73943211742ede48a39e0c5ee37d8bbd73cb541423adba7fe3c6473183eff81fc374cf3db3d1fbb073ed6bec33d1bc19835cdb17639865a3640c14f613a4081f43d1122ca377d6993390727033d3dad57359fd07539c1e5d23fc5d39d3b5113933955fa3e3a02d63e401830c739ea72263cdb61c1406eefb03a9a7a4e4244b7db3b76995538c6a245405c72783a7e3f8d383ce3ee3adb32ec3fb662723b39395934cceb3f3b119fd93906eee83b99f8a33c67ed0239ebe0df41e6e8ed3924290d35e9e8d13f201a933f15f6213e740f9836c438753da578f33d8fd1a43c7b5c053a55fa6036e573183bc02e534132e8b038a064f63dde7ef938fa2ca43b3d78a2391223664020c8843dfa422237df484b39fd8f5a3e6b34083d8a063a3a98b08434a1a7b93b9753eb41b8684b3b18c9703a4bf31137a5566f3c577d4e3be5ecd43ee2b2d73b418e0c3b9ab88d3c1030993bd0fe153b71d1dc3f4733cf382fdb673b7283483ce3353d3d6116553a81f4ba390793ea3bbe3d2f3be186b23c73ace93a7440cd3c0fed493c440df93ac921933af04b5d3cc2bded3b348a973c3ed46c3b2595033bc95c4a3b68c4523b7b03583a985dbe3b25bdd93cb68eac3bc75b4c3abd78043b6d84093c0583d83b4ff5a83c1f4db83bc685393c78b54f3b0c84da3bf384de3b85b81f3c12b95f3b6794503b6c6cd83bc832133ba201263b3bfb7f3b95930b3b4f9e653b95d0863b982f153b8f9b683b9162513bbfb3da3bc7993a3b2d63a33bbc40b43bdafaa53bc61ba43b7f756d3ba537223b8c06da3ba164963b926cb03ba611f83b91860d3b9008ca3b9846d13b9b94de3b970b993b8648243b9e229a3ba2f37c3b9deb723b9d02ce3b965b533b9175143ba396933b9e91643b9ad9433b9515da3ba0848e3b9afc943b9a524b3b9a78e03b9b1fb63b9afa003b9b08ba3b9bafa03b9b351b3b9a769c3b9a83543b9ae3933b9ad3bc3b9ad1273b9ac9263b9ac6893b9ac8be,
  0x3b9aca263b9acfc33b9acaa13b9ae7e33b9ac6093b9ace623b9aacfb3b9af7b73b9b1a9b3b99a7eb3b9c69753b9a1b843b9badd93b99b3413b9929363b9820283b9bb3303b9d48143b9aac153b9a4a5b3b9074a03b95322c3b9c5bf53b9bdfbe3b97c0243b8e034c3ba59e763b95deef3bacc1853b7eecad3b9d4d423bbc47a53ba33e913bbfb7123b9665093ba65e963b80b4693bbb1b7d3bcedba63b70cbe43bb559eb3b6cc58c3bbb42c33b682a273b828efb3b73538e3b9b2a733bae6b373b8598273b8844b13b605c683bb534d73b6aec013b9f85523bfd7dc03b8163c13b9c193b3afce68c3c2948fa3b4e36c83bdc908a3ba71acf3ba40f613c280c073a9dc3e63d16aaa93b30ddb93b7917913c323f6d3c7124da3b9b35be3affa7a23c2f22a33a679f2e3bc0f1f33c83726639e5ab713c30e5e03a1748b43ba96ce33a2276b63cd45ec03a7001d23d5761fb3a4445733b9c23db3dc0a21e3b105d053ab6037f3cf30a7e3d3dc6c93a8ebfef3cd1073a3cab078c35c7fd6a3e54c6a93beb87563d7ffbaa39e28eba392051163d46ed733a7393663fd5a8bf3762e1353e46b7733a519ea53f625b523e16280c3677bebd38f738543f1ecd083cbf71923bb6dc533aaaa0953a78e2223555a7a240a642923b0257113bb13b503709748a40f4b3883ba362293b77a3ea384f6c7139da106441454e0537396c4542e3a3c1388e3c8237f243a83b7fb8273c2947b43cba34d539db7a3243332707397639f137d91dd14269aaff36e497ab40b20f6f37f2156f4255ce593b2a0cf23a6faac538e55c973b0b564437825cd6386b71d142635be339c1128535efa1143a5d35f33bd02ba53905a1883c03f3ed4240229d37351c6541c46c2c39525c523dd5812d395433063a44642d43e313db380fbc063ce154423acc9a813c1fab62379702a13816f063427f742e379136d44056a2ef3aacabe4388fdc953b46d8863b8cfd5d414d60c238a230063c4e7ebd3a4d868440a56f6e35c7202c3bc852b63a7ffe9a3a4593283d2fe5874043246837a85885362904e83da3ea2c3fc5745e392357503f83562336988eb840525262399fb4883d7cd25d398dfcf33af8f49e3c0529e53c5eb8923e83601736a047183baddf263c8b81973a5983ef3dd248613c86d1513a5d86973ae1fb683e2128c83b15f05f3a1ea8303e268ebc3a3cfc993c8d98803a5eb8263c9f491e39d529f63beceaf33a1c208f3cfc848e3bf5dbdf3a29b0a33bec70d53b8dcbf33b4e828c3c4214763c45f0d73b7f62043adb7e403d10afdc3a9e1f1a3c2cde3f3b6d906f3b5e15b53be797883b934d413bf4d9a23ab37f8f3bd7a40c3b9f57523be1cce93b9dde5d3b7fb61c3bea448d3b53be643b8ef6ea3bb40de63bb9bfd33b89e1253b716ce13bac24f93b66c4303b964f633b6bed593bbd08d73b6b91d63bb12bea3bb388e13b80ae743ba5e97a3b8c8af43bbcf73f3ba3d8593bc4f3603b9341a43b8659df3bb6c5403b96eaf23ba240c13b94e8843b98de103b9f72773b96e4cc3b976f023b90e1b53b9c4c893b9602913b9dd9b03b9c7d113b96c39d3b988ec63b9a87853b9b19923b9a47be3b9c3e773b99c2a13b9b229c3b9af4393b9a9caa3b9ad5c73b9ad2313b9ae2273b9ac9603b9acfc63b9aca36,
  0x3b9ac7e93b9acaee3b9ad0583b9abec73b9aade93b9b001d3b9aa7e73b9a63693b9aa3553b9b3bdd3b9c13f53b9b21fc3b9a4b473b9ab7c73b999ab63b9c64bb3b9cf2ea3b9b01703b9996d93b9ea8943b9bb18a3b9c0f043b994d793b95e3ed3b9b5aae3ba3a64d3baf40c43b8d1d043b868cc43b870aa83bc16e9e3b85a5073b8f019b3b9e17f33b994e5d3b756b303bbb5d8a3b7eb1403b8e862e3b92d8ac3be76cc43b91fcfc3bcb6e963b4dc7b33ba2fd863bc8c9583bcacff43bc8fbb33b77b5513b548c593b7ec7613c1714a83b19ae103ba0b0043b6aa8743b9dcbdb3b8416013c359b003ad8b2a03b41bbd83b8b432d3ca4a1ca3badf1e13ba272be3a6f6a453c3ad1003b6e122e3c6332073bac0d1d3aed80733b4f1a2d3c90fdae3c6f44b539c23d143c4943733c217f983c9e4eb43be7153c3b3bd81d3a80c0f33bf932153c3b0c703bf47ed43af78e143ac02c0d3a2935833c97eda63a732e2f3a26b1733bc5a5e53bff16c63bc5c0373bef0d013b1e87d43957c0323fb67d5d3bc3e0c93bbd5c1c3be0b25f3eb2a66139adf30e3a66c4703cbb699e3add10f93d8661303b4959053b0b35be3ac708e0391e491b3b57be883deb1f1d3cd9978b3adc7ac43a272fa93e52da4b394072213d1e71c93937b48d3df5e1373ac396f43e4054c4395cc48a3a8e6f5e39ca3db23abce5893bab72083f031a2a3f99e78d3552a69139ffa2503f6d1f033c15dcc13b4b6eb53a5d7c303c8e77d03da3dd713c74b51d387cfb04350fc0473ebcc3c5397c2682429006423c3a0cb1357819513732c87240f507cd3fb813743bc3503a3a84b8373a78c14e3fb31d5d4262367436057cc13569de643ce059f041b5741739d977313dd03a5d35c8979e384c3bda3bda53a33d7a10943ce9e1e13a360ada3bf61bb83b0fc7e6401cdc353a2d90a835948ae23f3bff163ef099d33c1e43703b31561d385a08c63a9c9839397462133e3baf9238dd48e53f4002a539aba2fe3b06cb9739e105403ee3c0073ab92ed23b1b77853c7a74f93f19cf003c8ca846393115ab3b1f15393b8d87303bc3e3da3d8727c93b2c25c03c52e9b63a893a94394d05693d4860973c1cac743bdda8903a525c2b3f432a78396428a03ae912c73bdff8b33a44e0173cd0c2903c5f327139aeaf4f3a0560b63d6f10eb3a0b3b1c3a9c9abf3b7e14a23c2411bb3c03a9013ca49a693a20307b3bd4a71f3c4758493c38cdcb3c39ad5b3cc2ae3d3a00fab03c5d08b93c6544693b481f023b2a8c323b85b66c3c2070623b4c4b953c6f76cf3a0afa943b8818583ba8d0073c8efde53b5281663b543cf33afd18c93c2adf6d3b49e9c83bd8f1ae3b62aa993bba7b393b1b8bac3bff5ad53b8b2bae3b739e523b6926cc3bba90883bcf0f913bc701053b9fd3673b64b1c93bbf59c83b8f99133bf1e3ad3b8d44a73b9b6f303b8a08753ba89efc3b7aa6e03ba870b73b95a74b3b849d9e3b896c8b3bbffdbd3b825ef83b892de83b89d6a43bab63d23ba6bfa43b9ad1a13b980b193b9b8ee33b9a0ace3b9d4a2f3ba212883b9a528c3b99c3d23b9d41773b9c6f013b99c8e43b9ac8d33b9955783b9a90f73b9c47423b9ad3733b9a67ef3b9a67e73b9a95ad3b9aec483b9ab4973b9ac3813b9ad04a3b9aca573b9ac82d,
  0x3b9ac9eb3b9aced53b9acdde3b9ac7bd3b9a88e53b9b24553b9ad6593b9a47393b9a15963b9a0c893b9c8e703b9a5f343b9bb2643b96cec93b99dcff3b9d53fb3b9b37753b9e6af73b987ee83b9f6d603b9785f23b9d525e3ba14fe43b99cb193b95da5d3b9575933bbdc91f3b8fd3703b86981b3b8f43323bb2ce4e3b99dda73b881be93baf89d23b768e1d3bb9e0f23b75c1373b9839e63b860c9d3b9060953bb6a53f3b789a9f3bbcf3683b4a3f853b9228043bbd06093bb1ae873c05bfef3afe47e03be4b2513c0004413c2eaeaa3ae577843ba2f5633c99521f3b96505d3ba98a883b4535123bac26fd3b67f5c33bfd71133b7b81e03ad5340f3bb5e5563a95d0e23c92a5223b08e0763b2ba2183a63b48e3c0f1e413ca76f253b18c7323b20c8fb3968068a3d9b326a3d1b055e3a0add403b7975db3b77ab7e3d29901c39c4ebf83e5eb03a3be35b4f3ac250603c487df83c4514ef3eb39167398e3a613c2a67ee3a9411fe3eb396cc3c50ab703919050d3aaacb613a5a05673cb8187d3a561fc23bd7c80b39672dd13a461f143be9586d39738d0f3f71cff238670328395c79273d9f76ab419228a939eaef87348ab9df40605acd3a0aa6984215884d388726c93b6752aa3aa252ab3b8745533d0331953a7585023f02216e378a479e3e7631893eef9dde3878801e3c57651837ac4d4d3f3a7dd43d62983c3d3ac9ec379628a53948af063ff9762c3590c9dd3d9ad32239044a7142e8703d3720ea383c572671395768a63d1140c13c84c29d39b1490e40e67aa13b2c2f9f3bad1c6d3a0390e5380cbfc83e4ecf193692d2df433025ce368471da3dde6919381f6256393e7b3a3de6430e3a25bede401f886d38a4ce683f3f01153ca3f08439a64b823bc30ce5385d5f7f429f7a7f39245b7d3c83836c39330a9a3e4a13d53820957b3830910b3dfbe1cb3bfdf38d404aedd63845d7f33b8d1b5c3901ba883e415c933ea42ddd39a7f1843e8a48a938cbbb183e2494413b8c3eff39fa0b593b941c8a374184d4414297b739c796c73ee4de49345cd5293a4e3dd03ff083dd3c48e5f13a14e7b8396412293e362cc03a93f7253c90b6c53b01a0ef38ed32a23d3250753b8fe8013d5b16293ab251cb3b3034a4392695d93d249dd23e66527f3afa01c73cad43b138ec30843dec5c683ce60cbb3c1cb45a3a3cdd683b9e5e2f3da8d5e1398cc2003d4478423ad200203abe39803a79612c3c371e173d09369839f9e7093b07d05d3abfa6ae3ca675803c3b2a893ab0d3c93b3c33c63b55f8d13cf44cf93b02e1723b9486ec3aff7d5a3bf3517f3c0f7b083b72710f3bba1c353b3394ed3b99bd113b872c293c8d872b3b96f6e23abe169f3c1099973be8ecac3be8b9e63b069ac53be498c73ba0774a3bc83f4f3b98d44b3b4bb0b53bb4c15f3b8cb6fb3ba9a6b33b8acfd13b92ea993b9eb8093b7aa2c93bb3dfb73b80cb463bae1cfb3b869e8d3ba209563bb651313b8f1ee03b8768363b89dc923bc009733b91ca3d3b96cdcc3b95a3683b9f3e803b980f1e3b9857083b9e20cd3b97dd813b9c82613b9ceac43b9bfdf33b9b3a183b9830133b9be57f3b9aa80e3b9d55f73b9a4d833b9a5dd93b9a82363b9afc8a3b9b10d03b9a92863b9ac70e3b9ac9553b9acfbc3b9ac95d,
  0x3b9aca4e3b9ac8df3b9acdf93b9ad0893b9abea83b9b0a5c3b9afef93b9acadb3b9aab943b9af2733b9bc0233b9c16003b9b0ec83b98391b3b9bf86d3b9b0f3c3b976feb3b9bb97b3b963b913b994b943b9b1a263b991b303b8c4f0a3b964c163b9bfcda3b9e61963ba2b53d3b9c60fd3b7cd7793ba812be3bb409f13bb052273b8970bd3ba654163b950c703bdb413f3b94b31d3badbcb73b77baa43bb366d33b98c13f3bd807833bb0f4923b3e3d9e3b84e7403ba4fd533b8a83973bab83a43b64bc113b3e64523b73f0653ba7df523b921b7e3ada21bb3bf7833b3b4716463c11f4453b31d2873c06e8773b0c2d6e3c1ecdf43c0f4ab73ca6bc743adb11093bb51d893bdf1eba3ce8ca5b3bec7e793b0122d33b398eed3bf878343bff70053c7704a13a9823803a5ace543bcb85783cbce32d3b3a3ce73a248c683cc040c838f9eb933cd29c9d3c2fec8a3ac3a1fa3a29375a3bc13b0a3c16a3483a90f0af3b049c373b946eac3ce274823c8ac977393ef2d43c54fbe73c9f92e03bab32ad3e9120cb3be28ff239764db63d560ec33dc280c139f7b31b3c0ca0b63c9981303ae7f6aa3a5ce9903def636839ce8b92393a7a693cc6e70c39ffe9f33eec1ef437fef22b3c5f9d853ccf00ce3a629ac53a965fef3bb9bdb03d03cb773a0547543e1751793de5d6533477f5433d697a813c0841c93bbb6f2c3ed0f2553c9b2ee937d6e7cb38081fa63ff660bd3f5519f13aa3019336f3cbf33b8ba3853ed93ccf3e65934436e9ac3d3b7ef13f3744c3b93b36b4e24460045739afe95236b355893a5a15113df3ff203fb892543a0dcb653d7f1cfc373b133641b0de3b40a7f72937a34bd236b6c9fa3a18ffc843ea92cc3d1f731e359f7af73aefc282383c48f53c7823553d9bd2253ce0e1dc370c67ea38946d573f511613403a63c638de6874379931923c0a88013dc4d3d43ddeac153b86e0833cd2ebd53541ddc63e9583d03c79badb3947055c3e095a313cc6585a38c614f33be1c0433ccb9df13c687c323825ebac3f4ff4cf3c1d2c6c3d68525f38c3e2333a1b2dde3f75fbc43a4402dc3ab86ea73d45062c3b342d5c392883dd3e3feff73c1f2b9a38fc5a2d3b578aed3d22a0423b230b033d02592d3b6760b438cc27273c4ddb203cca47ad3b6e82893ae7d00c3afdd4b73c50bdf43c2bf1e839934b9c3b596c4c3ccf367a3cce2ec339a4f8333d413cd73a2c5e683b5801283d4f617b3c703fb33a43bb663ae1949a3c684db03bf711eb3c2b47d33aff27f63abe7b6b3bacc04b3ca0146e3b7c349f3b9adfcf3a7541553c74a61c3bdc80753becb46d3af5f8d63c30c4683b1d6e163c13b7e23b93c21d3bef3c3a3ad3dc373bf157f43bbdb8e23b8c774c3b3d55d03b7261173bb4ac123b96eb1b3bab47563b7ee6b03b3fc02e3b9748be3bd49f103ba3b9393ba61e833b6ebe7b3ba6e4a43b9244d43bd713133b910edf3ba016f73b871d1b3bb20a8f3bb031ab3ba5e6743b7fe6723ba439913b9d40613ba0eead3ba256b03b98acad3b8e2f0e3b9d5e5e3b9e62fe3b98642b3b95d5763b9d09023b9872be3b9b3d133b9970493b9808c33b9ab5f73b9aee9a3b9b3ecd3b9ac6d03b9a61333b9a7da73b9af4643b9afc0b3b9ac4eb3b9acf7a3b9acd3a3b9acab73b9acaf3,
  0x3b9ac9ef3b9acbea3b9ac8663b9ad01e3b9a9b6f3b9ae5b63b9ab9873b9a85603b9a5aaf3b9aec103b9ac7223b9926e33b9cb1e43b99a4113b998b853b9c47c43b9ab7183ba099103b95b50f3ba2907c3b978dfc3ba428af3ba0ac793b9bb3e83b94fc0f3b985dbe3bac53303b96bfba3b9741623b96d6783b8247e73b9219503ba093983ba58c723b6f3db53b94f9073b871faf3bb63e913b8eea783b747d363bce5b5b3b8105393bb783cd3b86fe9f3bebc7813b82806a3ba6e4123be5d0e03b3f15173c0106b93bb2dba33bdb100c3b68b2bd3b7175323bc14b603b59663b3c0447433b5d91543b65c8c23b1019f23bd2ce8d3b9e876b3ac3a4343bab5a8e3bad15783ba36ff03b4e12ed3b92235f3bbac1243b759d663cb7fdc13ad0a3653d11250c3a1ba4e33d4c3dc23bc483a83c23bdd83a4e5d9d3be7237f3c2f71dc3b0e16a73d0c619e3b0b520938d963553cbe83f83b69065b3d06169f3a57ba403c9c26dd38cf30e33beb68bc3ebd6e813a3a2eae3bd209b4390084c63d3da8303c1d0fc63d5c94fa387826c33b52e32d3c813a0d3b82910c3d5a1bfd3abc869f397935d73c7f6e683fd5f6033a2f8dc33899527f3defec2c39e7499b40cc37443acc51d5385fc60f396351293d2e925f40e9114136d574ca3c08f69137238b473e5be7ad3e711a3d38f7d1013cb4ed8636515adc3e57b33b3c90d2303dc784bc398f5f653a1668a53cbb4c623c2ba32e3bb656f43bd364213d7a5ebc3c4584b03baff4483b2b62e73b6be2cf3e56b79f3aed9bc33f01b3c4366218103ee472613a1a810f39d872333db641343698d11d3e0829fb3618db543efba59e39ea36fe38add04a3db4d8b0372ca5353ec400ea3b4484ab3df546a13c0e74e63b0bc64d3d957d5e3ad182563e9f398d3c45ea953be82d063d5cd6d83c6e61d1394cd01c3aa28c533d71e9be3b354f133ea8dbd836af58c83ba3be283986a8c63f58deca3c58521637939e413bbd720e37cef49a416511093d0f1d0c37d8286b3916ae783a282145410249d83938b4423d830dc23825aa023a32a5583f42209f3c2e4d32398dfa283b3bb8af3cbb729c3c8be7eb3d0fc9d93b896420385bdb0e3e87743d3cf2003e3c53035839e2ad713c7b76c13a21a98a3efe4a653b4347e438baa9e93d1753163a29679e3ca47a683bc07a623c3470ab383e8efd3b91f6443ce21f7e3aa4795a3c223f873b6b7e013a10bdcf3c8b07e13b0203133cebdb083aad6fdf3ca1d2c93a9993f43ceec1323baa21a63bd3617f3ba1b8713ba606e53bd897ac3bfd68953ba8c9dc3b1fad973bf3c0303b8e7f683b2140e33b8fc1613b6643af3bd22e983b220a183bbd40bb3b5655363b4c66093bbdc60e3bab4a273be39d103b331a4c3bd253c53bbd12a43b8f687e3bdec2393b81ddfd3bd16d743b89ddd23bc283b03b7d96143ba86baf3bae50ab3b8e2e2d3b8bf5543b80f4a83ba7cf2d3b999d0f3b954a463b88c64d3b95af373b905a403b9b8fd93bab1f483b912da83b9372353b9a6c7c3ba002b73ba2bc253b9385f13ba0efbd3b961cc63ba06dbd3b99e01d3b9dd73e3b99becc3b9a12f73b9cc0af3b99ef043b9b35733b9b51553b9a745f3b9a9a863b9aef3d3b9acf833b9a9ae93b9ad4cb3b9ac6833b9aca9f3b9ac9a7,
  0x3b9aca2c3b9ac7903b9ac93b3b9ac1dc3b9ad0093b9ad13d3b9b023a3b9a95cc3b9a8a123b9b3e0b3b9b25953b9b17363b9b6b0c3b99a6b93b9c90923b9c6d873b9ac0e43b96db1f3b9918123b9d828e3b9b1a953b99d3f53b95f6e93b922db43b9d58cb3b9b7e393b9da1b83b969c593b95a7493b9f00743bb3c84d3b9e3db63b871a3b3b8d77363bc57c3e3b9fc71f3baa1f8e3b81041c3b7c654f3b9d1a0f3bad04773b7dd3f73b98093a3b9088443b785bf03b8462183bcc68123b7dff403b61463c3bda4c913ba415ee3bdff4293b8aee553b9814a53ba4d2ae3c1aa0d53b61cc913be80b3a3bed95663bcff4993ae1d4a23c59e8983b72ae873b75e4f33b62aafa3b94fe2d3b82bd953bb1f3583a7a50303ad7c06a3bdfef923b99cdc03a95028d3b9f66c83bc996b63a9eb5003bfd0bb93b9c6e403c80a8e83bdfc4003c080a343c0071d03d1c68653bbdce943bed3df13c0a4db63d21fc0f3aabe9e53ba818e63ca9d0cd3ba37b3639b30cd539d402393c69d2b33c8a75143b174a9b39c4d1e53960a9383d3bbdbf3c95a4a139c4f4f03c6380483b2465653baa38243ca0554a3cb7f4123997b8ad3a65e60b3d869a9c3cc8c6ac3c48965a39d7a0bf3872d0f03e7e4d8b3dfb86cf39dca7923a126b433c1d00573d6628533cb251e33a571c283b7a2a523ac867943e21dca63c1047ee3bf442c73bbcac1d398eef623b2c01913d6575a03d079a373aaeeeef38d3f0783d860e7a38e785f93ba9339f3d43a7d63919b6f23bb1f9013a8a13713ac657753bfc925b3d1ef40038ff68e13afac4b33f3b11de3d3e37a439a6b0983d525e143aa2df4f3e0966193eff895c3a1582ab3b6799a73d6732a03a93d9363b274bb73b4eac863b743251391a38133cbc21f53b6e70083740e8e93c4ba73439a9b9243bca51d83cc004e33b554b853b55015d3af6ea983c8472673a96fba63db12b513e73e9353b285b083ab496713ba3dfcc3bc52fa03e20b5ff3b3e561c3a21433b3abdd9033dc270c13caa1c5d3a33fc1239a6ee7f3be73a393c43c0e83e8aef9f3b13393639a01bb63b7a59323c2df9243ce5e74e3ac966663be2347f39e410f03c451c573c680eae3946c4e13a1f8d5a3b8a5a5b3bea9cbe3bf747c73aa583803a1bc21d3b7a82623caa9b863b96dbb83b6c75633d0902223b91ad8e3c341b803c09f49d3cd658fc3b7ea3283c6f7e663badf6cf3caeff9e3b95afef3bef34de3afeb50a3b8264993b85ce483b2f1b803bc780443b81f6ff3ab32ae73a930e623bbf02c83b7f6f403b439b2c3b3db10b3b69c5c73b50805d3c455bd53aebc9b53bd1587d3bcacc1b3c02fe753b5dd4443c51a9993badb3b33b8d15163bc0ef893bea19d33b9eeb2e3bd86b6f3b74576d3b8b912f3bb504213b859def3b6928ba3b9ca2c13b8fa0c03b758b363baa2e0c3b9815143b783fe73b8933053bae8f923b99a2263bbebca03b8d0eb43b88b7843ba178d63bb403c83b9bc2dd3b90ab963b9c1c783b998b493b9c01773ba0fb883b911c733b973ae13b99e96d3b9d01ac3b9c83f33b9a186a3b97d7023b9a03683b9d47253b9bac5e3b99d4693b9b81183b9ab3573b9ad3cb3b9b456b3b9a8b383b9a95f53b9b05d73b9ad3443b9ac0863b9ac74d3b9acb553b9ac8693b9aca31,
  0x3b9aca313b9acc613b9ac56d3b9adb5a3b9accc53b9ab9933b9af97c3b9b3d5d3b9a54073b9a72153b9b502d3b99188b3b9aae533b9aba6b3b9bd9543b97eb5c3b9873ff3b99f3d63b9dc7073b9b1ba33b943e333b9ebdde3ba66d953b969f2e3ba008253b91cbe33b9d63883b9c2dc13bb1ba453b9070bc3b8fb96a3b9fc20d3b88d6a23ba0e0a93baaaa703b998eb63b7d33053bb586933bbfd1683b8e28b93b8b91d23b9562723bc97db33bbdc6093b9fe9243b862b473b92c4cf3b67a8943b81d54f3bd38fbb3b773ace3b4979843b7ca85e3b5460603baac1593b549fc03b8417d63afe46243c64d1553bb292793b5ade483b4dec133bac41d13c367acf3be4cf043c789cfe3b9696c83b9be35c3bd9559d3c9832e33c10c2003ba2db6d3b4b08ee3cbb672c3b8598633bd1442139b189733bccbe0a3a826c643caf8e8b39ebc0af3aab6f6f39b0dc1c3c3f19f439c0798b3b408ad63c4652313b8654ff3bcc20bd3be3ddad3c575f843bed16713d17ab5d3d2c040a3ccfd1023cb082923bbb9ee13ba74c5e3d173dbe394f1cb73d4898143a0135763ca8926639fdb60f3a7ce4f437e54e643cdd9b3d3d3b286f39ab333b39fab9523d859a463bbd65f53af22b063bdbafc43cafd1123cbbeee53ce3ef063b6cdbb83d19329d3aee79d43aaebb513af1f9513e17012e3cb00e4d39a1a0593ade1b82392fa5073cbf85c13c1773753965b0af3cd8c4ce3b9955f739bb42d239ac4f18400f99203a897a8c3667b7743e9acfce3f62c5893d9103e536ff71893a0d3f643c885ca740fccb5c3a604f823ae9e63f3a203dc83cfd9d713b14e94f3cb7d9c63984618c3b6308903ac7c10a3e6f513f3c0ddd533bd7384b3558c5d23d3951a540454a443f2e61b037638d4b3989f90d401010803b6c687f3a2f03823b4e4de93d4b1cff3a1dfde83b6ba1c03b15a00d3a0134c63aa918e23968ed203ace0a2c3e9b5bb63b3f223839e115e33a06ad193d6434f03bd2e12a3dec41f43b2c8d933e1b93093c38935a3a86b29d3b7a6d7b3ec63a7f39c4929f3a1202bb3cc339353db27cc63820811a3a50536f38fdf23e3e21645e3aa524173c5b339f394859f23d8b7d5d3af9dab43c2b93383bc4e3713d0a1b673ceca7403c363b9f3bbd8d673ca66ed13b64163c3ae396cb3bf4bb6a3cb6d4393b0afe3a39e350923c3c3a8f3a32344c3b2c4cee39aac3773cfff31c3afab5173bd1e97d39875d213c24e7923b6d079e3c7862d73b2193ce3bf27a713bd1aef63c7c40d63b94699b3ba391633bf11a193c357c7f3bb3ab7f3c6bcadf3bc126123b3d55153b6351bf3bd02ff63c2b261a3b10d8953b8efdc13b3bf56b3bc3be483b2d44be3b758eca3b6ef9613b716a713bb372f03b93cbee3b7d05013b9073323b937c023b95edf53bc0e6423bcf6fe63b9a81173b7c6fd63b94e3bb3bb49cec3bb16fac3b83058b3b9419593b9e282a3ba02af13b8a3cae3ba838913b89fd1d3b957e643bae4cde3ba120c33ba0507a3b93e1ca3ba0315a3b9803cb3ba87dbb3b9f21283b94e2fc3b99fba33b9cc5e23b9b69e23b9858b33b9746103b9b838c3b9a71df3b9a4dbc3b994abe3b9af61a3b9a220a3b9a6a833b9b243b3b9af2f53b9ab16c3b9ac0cc3b9ad6693b9ac7fe3b9acd823b9ac9fb,
  0x3b9ac8973b9ac6db3b9acadf3b9ac06a3b9abe943b9ab3373b9ab48e3b9acadc3b9aed153b9b53293b99d1f73b9b28623b9aa5be3b9deaa93b9d655b3b9ab5be3b9a50123b9822c83ba0b4c63b9a48803b99971f3b96d3a83b9be0403b9928b03b9673b33b92be7f3b93c7753b98eca23b9e47b13ba067ed3ba352353b8b6f853b8fbe773ba4c1803bb6c36b3b84b7be3bb003fb3b909c1a3b9a01c53ba381923b6a68d23b9104ab3ba0cf573be239153b59c4593b86c7713bb5fa763b8965c63bd5fd113ba664773bbb399c3ba364413bce20e03bf32aeb3b71d4a13b9825dd3b606d773c19ba403be8747a3b64968e3ad429c93b8c39d13bb1ef933b7ac7bb3b5f50ab3ac5ce6a3b7e96c73bf235923b3d4ad43a7170ad3b5dfd703c60b89a3aaedca63d411c2c3b32cd5e3ae9c3a83b9b5be93d528f133ce22db53bb64d493c8f153a3b710f253d106a253d16ec8c3a8ef2563c30e3bb3ad4b1be3c5b329f3ae6ce483b229ed23909945739bf82133ac6b97739f4eb9a3cbad0703a92531c38714aa53a1d23613f5bd62d3bc182f43a7e6fba3e2e01123d56d9543db2b39f3d2dfcae3cf729043a5eb9743d797ce33f5d9f873a95d7453d62d7a736266c403b6628ac3afbd0d43c53c07d39f041e437eacd893a7911463b375fba3d25edf337417ea137c0afcc4213155c3a757a943c82a05b3ad350cb3e542ba7385dde703d47aea83f1f084a3d79b8ff3c1d46d43b99ef4e3cb549093a0a76ed3cb051e73c0716c23e1816943b1ed0f13aeb67903bc0698b37e31a003d486cc03b09babe39d1e87c3cd794aa3bf9d7993d56706c31dcd9a33fcb256e3bf6b3ea3b79dd9b3b2f87bf3b6dddaf3d8d2bd7378e963c3c5a51d13a9134833bc516073cc0167c3bf72a7c3d5cc274381c0e453af3f08b3d9675e33bbd9edb3c68b9e73f5911b13d1c6152394a30133f05c4e43a625a783caf5f533d4024ef41039b0e382f4bdb3856fb683d678643399942c93c2576ae378e6dcb3a4429a03afb4c8f3a9037213b9e77f636580c7b3b8da5603a84a61d3f8f72323d6da78a391d28f43d4b31ed3cc3fef43d3751933d67c30c3e7924393a845c113ba3867d3f9dcfc93a408e3f393916a43b0b79fa3c6d53333ab785c33c0e383e398a4057393603e83bad58593aaca13e3ccf788f3abb96d63bb2f1cb3ab4924c3cabc13a3c4d3eb43b8af2233c587d7e3aad31573cea3bf73d984f9a3aed9cae3b216cb83b0cc3a03d1a0f4b3b254d553c6d8c823b44dc2c3ad2421a3b5b67473bee77073bc1ce273ad191113b48e8283bac85f83bb684993b8a493a3af3be6d3b467b8c3bc51a173c58afcc3b4d37723b78e0383b79916a3bf4f2493bcbfd713b8624fb3bbd05d73b9830b33bc864293b865c453bb055cb3b8931c73b4d17823bd907a13bb023e53b93b8253b7138813b9eeeeb3baecd853b97714c3bb58ed53b8724a33bbd1d2e3ba652e43b982d2b3b8590963ba4ddde3ba0fe613b97cd953b93d7773b94991b3b9001db3b903dbc3b96a8a63b9dd6843b9306513b985de83b98c6bf3ba132e83b991c783b996a8d3b9b51543b9e60e53b9dfd813b9ac8c13b9bc1153b9a73993b9b35d73b9b47d53b9aeff53b9acec23b9abbf03b9ac05c3b9abe803b9ad0d63b9ac5503b9ac85a,
  0x3b9acab03b9acb883b9ac75f3b9ad1213b9aeb513b9aab813b9ad2b83b9b5f213b9b03e03b99d5063b9a71713b9a21483b99a6563b9bf0923b99ed043b98de723b98d98c3b9980813b9b7f053b9cf1a43b98da4c3b9ca63f3ba197b33ba578ca3b9aac1d3b99f2e53b951f433ba2c3fc3bafe12e3b9890f23b884a613b9712cf3b992fc63b89b96c3b97eb083b989e6c3b8c19193b85ffc53bce123b3b89b01c3b779cc13b9115ed3bb8e1eb3bca50523bb465d63b93f4b93b63925a3b91990e3bbc929e3baba77f3ba2b7e23b707e853b468f0d3bee24f63b7507dd3ba5879a3b42f81e3bb4dba23b8db12f3c7269643b7d36fd3affd83d3b703c833c8caad03b9f6a7e3c0b6c6f3b9cef3d3b0650b73bfe33863c25dd403bb65bda3ac9bbc93bc8e2673be58a423c082cbf3ad4f3813a5c81643aa9d33b3c9c9bf53acf83e63c1d6980392945793b3bd1bd3b600bf23c5a6cdb3b606f5a3b4d0f353ca3e5df3ce39d8d3c76e6303c5affa83c82d19d3cf751353d80dceb3da31f843c3984b6398c04483d8db74f3aba5da239f253b23ad397753af469f538e1e8613b4099fd381f673c393f528f39693c613d2641ed3acd80123c81bd993baf60183947e7473f07867a3d4c1f8b3cf689653ee59dc43c0255a73d9ef8273c869b2f3d8ec38d3991e3023ac97f043f39c5973a381e603c00559b3ae22623367b1cfc3a19d5043dec23d63cdb0b7e37f620913a4e96903c41808a3abd8aaf3da6f00038daa7b0376eae9240722cc93f15cffe3abce9843c00d05334b66f673d254bfc4010799641332d5f359e628e3a976b303d2e07023b7c242a3f36d98639ca7a6a34b17da542477be43e3876613c865ee537017abe3ab846763afe4b173f439963409f165037f9458539f2262f3d25fc333c0018e23c910b3539eee1e737da641c3e380e8f3cfcacfc3995bb0036c20c783989e8793a94c7403b266a913eb2b37439fcb2e538aad0003d5f4ffd3b780def3e8b00e43cf65d353da9ec203d719ebd3dd5288a3f02d3c33a8f3d1f3be6c3953cc199603b6444f63d86d132398d93763a96676737e245c03ac79a0539b471ad3b01da5739bc1fc53ad68c7d3a9affa23c9609f33931911a3ba6c49f3cf7a9793d9cd64b3c6133073c54c1b03ba0d7523c07844d3cebd7003cfe9d383b62ff503b3b06893cc2df683b757b573bd5277f39a039403c5235d63b01b0e93cf227b43ad393693aa5c2513ad513cb3c4794843b8540f13ba71c4b3adc31d53b9f69283bcb9cca3c262f123ad0f6083b5390723bd650733bb1bce63c9a8a073b5d52a53ade68443b6f73b73c927c9e3b6824543bccad8d3b6ede1b3b84f76c3b6af45f3c1865743b4befd73b87e9b73ba15b3e3baca2b63bc601c63bafe1943b5c34923b9a93a33bc1c6623bc1fd383ba90f3e3b93cbd83b794b313b85c5153bc306323b75538d3b8dbfa53b8e9cf93b8ee5b63b89f31c3b9f83c53b8dbd0d3b824ba93ba001b43bb65e8d3b9ffb403b99bfd13b9b81e13b9eabef3ba780893ba43d193b9e9b943b9acf5e3b9c3b713b9b69083b9ac8583b99674e3b9802683b99842d3b9b696e3b993ae63b99dafd3b99f2ca3b99b7fd3b9af1b93b9b0c6a3b9aaff23b9aaf553b9aeb3c3b9acad93b9ac6113b9acc9e3b9acabd,
  0x3b9ac9e93b9ac5423b9ac7d13b9abd1a3b9ae3e83b9a9a903b9a95463b9ac3233b9b6c743b9aca0f3b9a50873b9bc9463b9923483b9dc1423b9d25e23b9b5ce23b9ac1c43b99e2483b9a48bc3b95bfe33ba06e6e3b9a7e4f3b8ed9bc3b9b87043b91fc633ba2233b3b807db33ba44b7d3b9e68523bacadab3b8f16593ba263933ba615d23ba679523baded683ba7dff03ba826913b9acaad3ba3834b3baca9983b76f9183ba8c5063b61ed683ba07bb33b98a1f43bac05c13b5be28f3b2dab103c177ad23b5144d63ba9c31d3b55e9bf3c2850103b8724783b4192ac3b8ee9483be9dc0c3be2b7c93b7e8fc83b9579153bc1f5803b0282f93c4d1ecd3b69f08a3c2c13183ac261f53be56fd63b2ed72f3c98f03c3b7e49263a85e9713b904bdb3c06ab6b3c81aca63a9fd1d03b4dff473c2fa9ef3ba5b7cc3be77db13b3064cd3df4eb133a500da73b67b21c3cbc94423c4257ea3b2464b839f138d53d8fa0a73a8e99363b9bf9733950ca673954ebea3cadae303b2eb59c3bc30a26390712d33bc1bd1c3a4362b53d46cc103dfe486e3baea99c3c7789213a6afcc53f92cefe3f0f217b3c1afd4f374010ca3d4afbc44078b92d3a10fcdb3b1522b33792c0503b0a9a293aab2dc23b05236c3c088aae378911893e0526ee37da7ddf3f18789038db60c63bd703793dae9db53dc587cf3ff2e33638be813639f74db43cb169ac3ecfb8813d9bb68d37dd6ffa3c5b8c683a614fe53d0da86b36a140e63b94d08f3bab6fd33a008e0a3b95839f3b5e89ed3daf260f35a596223e9547be396a862d3f3402423e3cfa2d3ac4e5df3e755df8396f41533d9c94eb3a14e37b3f50094f4001c817391a39c33d9fc9b436dd180a3d6996263a807c813b169d713bceab4f399710cf3b82bc4f359d504f3de7ef123a09d7753aaeb4003839af623f5009e23d7f876c3be274b23b922e4c39bda3db3f72e3403e885b773db989463c6ec5873a63cfc33e6db285385267ca3e8ad51736e8b38a3baa827a3c04852a3a364b7d3ad7aa0236372ce33aae012b3aad7bc33fe5faf23c09910e372ca8d03cc43d683def2a003ef601f43b0344163c9e5e683b9e15b83dbdaa863deba2c63abebea13b73502c39ddfe903c0b5fbc3b79501c3cd9d9db39854f7d39c14d593c0f88623a4644c63d1230603a17df6b3b5c8e8b3c13c2c13c57a6493b15fa323a2b1edd3dcd2c903ab348b33bf0b4333bf2b4033ba475673b3056153aef089d3c7ebe413be89c093ba864363ae5f3553b6496cf3ca5b0593b4da11f3bf2f62f3aef3a603c238c813b53817a3c681d6f3b144b043bcafeae3b7cfcbd3b8539803bc81d723bfa6b263b89a7293b3fa0723b91ab0a3c16e8923b2873563bcc01bc3b5484143bf680673b3415fe3b62b4503b9cbc173b924a1d3ba512833b63e6473bab23503b783ca93bad83193ba9b2063b9f57733ba83c573bb514ef3ba75df83bab4fdc3baab2a33ba301593b9060e03bae06203b9a4e5a3ba236af3b8133283ba28cfd3b8f691f3b98ff023b8da92c3b999fc53b9ee1f73b95214e3b9b18403b98b68e3b9a36c03b9c01093b9d264d3b9d976f3b99d07a3b9beba73b9a6b9c3b9aee1f3b9b949c3b9ae6043b9a9ddf3b9aa6da3b9ae5813b9abee73b9ac77d3b9ac6103b9ac9d4,
  0x3b9acaeb3b9acb343b9ac6dc3b9acc643b9ae2773b9ad07b3b9aa54d3b9b19e53b9b4bbe3b9a4a4d3b99641d3b9a86c13b9b71793b9bc37e3b978a1b3b98f15e3b9c5e743b9bd4683b9b1e633b9900f13b9ef9083b98e3e83ba1dc993ba609f73b9dce313b9a45ef3b8e16193ba0069e3baa1beb3b9e13c33b7831503b89d6693bab612b3b8add1a3b6a666c3b952a993b99c0893ba495ec3b8881683b9b6b6a3b92e5953bbc0ef53b91f20d3be0e4f83bc4e9f33ba8ae323b78d7a53be43e113be8c0a13b889ba03b9e77b83b5733863befb8613bc5086b3b63d40d3b2a20cb3bc2f6b83b8fd3273b1a94133bae99f23c2c6abf3a90828c3b4e671c3b8260083c37a4473b23e5463b8392863b328fae3c13a9d13be544653b1f17953bfc27cb3c590b273bc2f7893b6823423c16c4443b671fa53c9522723b9f7c863ab4d9043c22f0bf3bd75dae3a23d8ec3b63db413cb441b33adf7ba83992d7903d3ef2513bc077723b5f8c1c3ace65f43c20ec013d8577153b409e863bcc6fe03b1424ed3d7917c33baf6c573a41f9553a47eac23bfc58ad3d76bb733aa5f0f4391374a93a2001e73ccd93703b5e78823bf752963dcb84203b7d28f938f30ed43d33a13440b68d933afeba653900e4533dcbacdb3cb1c06b3ccc0fc338130f763a512c753a555e1b3baab00539bec5f9387204383c8bc0fd39f63c403a23491538c974093daf939e3ef08dc33ab0de763ba464a9409b489c3f18957438876fdf3d135d21423c2e8e3e26d67c3a8b22063c9f00b43dba42ee389219fe3a5697993cb8e4323c09b0133953260d3544013f3b13a6033aafeaac3b6ddfd13525977d37977ea63d283a6c3d8e45663a5015b0368132a53e9026a13d80d0c73a2cb9763d6b0c5e437622293caf20e0397f68ef3ea798f640aab0cf3c27a5b33be488303d499ed13e6452b5397bd41939dcaa773940568f3c95ad4538dc604e38deb6de3aba55023a3a87603bef588136d3abcf3b10f3603d69c8463e65d162386d94883b2b5e8b40ef645a3dad1531382664e13bf4bad33e8ce6143c7268963adeddd33cffda943a9428ee393929aa3aa92d2f3cd6d6753c74456c3a83f45f39d032d93b0b90993e0fa85a3af7f17d3b6be1b33ae2c7673dab1bdf3c8209263a6e05653b23ec223cb583423caca1bd3920a5cd3b68dd073d50e1013b29e91639e08aef3befb2a63c276ab23af811d23b39d2633cced15f3b7d4dd03bad48cd3b58b05d3c0a5d673c0a2f7e3c07ec653b19d9063bc8f5573c3ad6933b4291a33b38f7ee3b6215043c5c256e3b62fecc3b421dad3ac4bfb83c36f30f3ba601fb3b1b34653b78efe93bec632c3b09054f3b6bb97f3bddb91f3bd5085b3b32360b3bae43243b98e7673be069b73bd487633b85c1f23b9b6f513bcb9fc13be2ef233b97c5b13bba3d7a3b955abd3b9f7bb83b89520a3ba4ef2e3b9b55d23b954c023b685f453b8e8c583ba67db33b8a9c993b76491d3b9ea79d3ba843b23b9c59b83b8eb26e3b9c46a33b9cb82c3ba5f81a3ba08a5e3b9a61093b9d2bdc3b9b8d723b9c2d543b9abf1f3b9c55913b998df73b97c73e3b9bb2723b9ba8023b9a90993b9930dc3b9a60833b9b3ffd3b9b14763b9aa32c3b9ac5bd3b9ae5763b9acc4d3b9ac4273b9acba93b9acafb,
  0x3b9aca933b9ac6443b9ac9233b9ac3053b9acd613b9abf843b9abbac3b9ab2133b9b22eb3b9b158c3b99ed033b9c9c0a3b9a2d843b9acffc3b9c38503b9c67683b9ae59c3b99cda93b9b1c863b9163513ba508de3b96f7253b90f30f3b94e0e63b9e006c3b9aaefe3b91b14d3b9d1e973b9a1a243b9e00273bad11483b9afa673bbfe17d3b848ace3bb81eca3ba163f13bc34c803b8b00203b9863b43ba1b7483b8e87193ba365f83b62b06f3b7e061f3b7618d53ba7650e3b6f62b13b5bd0c53ba521753b762b643b6d5b403b9be8463be91ab03b9c86e43b19cb4b3c4737fe3b811eae3c2a820f3b1c94a53c280ee93b86052f3c3599dd3becfcda3b6bd35f3bf228c23b5b38d23be4e3643bf592a33b6a63a93ba984123ac87b7e3bc2947b3b2971233bd62e973a47e0853adcf3143c944c703ad7e6033b20be973aa540073d02a7c13ace73053c0c2be53b9b64cb3cbb5dcf3bd8d6ce3b43b03f3cfa56413b06fd413cadd87c3b8c75473b4005693c162a243ba2e5b43bfb1f19398615dd3d9585013a8577b13aebf69f3da82d463a616d923d1552c838dcaf313d0c71dc3c48db683cf183ac3800a87e3a2b02a93f2cadaa395311373a130d3b3a9e22d23ab4a4193aa22c063ca4ea5b3b8f51293a8765793e30d0823a5177de3d842da03e508efb3dccce4f3b7ec0bd3d352a3740ecde3338de75e33e3b039239b31dde3d04f09a3b3b6aa338bf03ce3b328cd6390263723bd36b3a33211bf43bf113793d47e7753654dc293a40578e3a95682b3cc98cd93a9db4223ced15bf3a161c8e3d2325e54201d0e63b0bbc933eab1dbb3d17c8183d2c98be3c1e7f5942526d733ca9b9c13a61d7073d793c1639eeaac33ef8901d3924728539c5d44837eabc733ce89f063a902815352733cd3bcaa0d937dd307b39ab1c3d3a4712d33a70d9163d2e911438df34a63e2fcde738f2450e40285a933ce5892d3ca2a0853d840ca33ddc0da33db31be63bbc5b643d799cc93a9f4c093c12c0a43cc876533ad8c7fb3b598b99399143753af2f21239cf39b53e1452103a076400390c7bc63c79c2f73c272a963d528c2838f596d93c5db8b43ace30b63d5846433be7b4183a3afab93c5c8b5e3a1228233c3e518d3b0028943bf9c0dd3b3c5b2c3b34757f3c56110c3b3e65383ca50fa93b38d6e73bdb2c8f3ca5240e3bd42f253c4b8edc3ad389253d10448a3af733d23b7d77f53ae03a343c9a0e3e3b35b5863a88580f3bc366623b20e1bd3ba064b33b0f365e3b871bca3b40a6973c0793763b9bc9fe3b1edb293bf4529a3b8d902b3b9db24d3c18b2923b7f42bb3c14ebaa3b32b8813c22ff473b63d1dd3c7032793b1acfe83baca5333becddf33bb4e9f63b6dc66f3b9451c73ba2ca323b6bcd813b76ffd23ba1d3873b7599773b8cbbee3b569d713b8cec2c3b973c1e3ba5a3413b89e3c93b7e63353bbbc8243ba446a53bb565ef3b83db0a3bbf9ca83b98f1463bad40b23b9e86513ba272743b9e3e5b3b90a54b3b9e11ac3ba03d633b97518f3b9040be3b97b52c3ba48c7b3b93cc693b9a02c43b98b8df3b9ae5993b9c991d3b9b352d3b9abdf03b99f5d53b9c5baa3b99b7433b9b230e3b9b046b3b9ab1183b9a90b93b9accc23b9ad9ef3b9ac1d93b9ac6073b9ac6e23b9acac9,
  0x3b9acac43b9acbb03b9acb6b3b9ac1d03b9ac68f3b9ac7723b9b06d53b9aad133b9a60473b9ab5ed3b9af3483b9a713f3b9a75943b9977383b9a2dd93b9a9ec63b9a4ff73b9d11de3b9b6fac3b97704d3b9cdaaf3ba0c0e13b9e56613b9b76d03b9e65483ba158b23b9bbe023b9df7e13b913d673b9c71a63b972b3d3b900a2b3ba2efb53b7fa1d53b8c978b3b8e72273b97f5ff3b8faac43ba48ca53b8cfd1d3ba2360b3bb18c443bae710e3b7ad3a83bd074b63bbb8d3b3bba5f063ba2320e3b9f3c6f3baada1d3bbf60d33b7f58293b9d42583b94ed5a3b9667e03bbb7e4d3b67d2b23b76e64b3b111a3b3beaf5953b9185603b9519d83b19e65c3b57438a3b9720493bb24d663b6b3c303b7e510e3b088e273c7bbdff3bbd9d4f3ba2b71f3b6f48b63bfcd8093bd63f903c6cdb8c3c4f2a943b603f793b95319b3c414f333b8663783bdfafe63b7d8ff83acd7eb13be162473be793f13aa24e763b4f5fa33afc417d3afab3563bb512bb3ce8f7ce3a7f50db3ad29efe3c2471e93a859cfe3ceb013e3c441de339e7b80a3b047c683cbe06573ba2aed63b2428103b38a94f3a9350153b80bacb3f3c0a3d3a17c4a53c44078b3afeae0a3c802eda3d88c5113dff2a8d39cfab953c7abe0f3c5f56fe3ca8ba603a7b10de3b85aa21395251503bd02bce3bd98556393c58993a3288f339d05c8f3a5507803ca220053a5006143b2b2d9e3c38283d3aed26353dc7ff7c3ba612cb3d4ac3893c2e31b53e1a5f8e3b5964f93c37ead43ed523853a73ed953ba36c1e3c776ccf3a3ca5483d48036e3abc23a3392546343aec275d3b5dabb23af228283ac0bd0d3aeee7bd390a48293a3423bc3e38fe0a398191d53bb1b30a3b74a8493bbb426e3c9aca203c7c6cc83aefe5853e296d603ca70e9e3e2073e6398d5e933ec147ce3bc7760e3becbb903c28b4553b472af23bcc2def3b4f1a8a3a9547f439b1b2fd39ece58f3baff76e3b41ae803a37696e3bd8fd713824bf603d8c39033c0a89753bf1688039a5d6cc3df1fc883ca3319f3ceeb2d63ae5b5fd3ba29ffd39fcbd923f5868953b3fb2bc3b09cf793b2e68fd3a76a72c3ba303b83ce9744d3b5de01939e9c61d3c804b833c8f78b23b381c8f3c745a183b3999e63a4c6a4f3dd74e613bb0875e3b5291a03b77f3743b2bf05c3a71c1da3c4f1ed63bb892e93a85fe3c3b3b90703bb915753b07ae053c384cc33b21fe883af058cc3c4980473c175aca3bd9e3cd3bee2a263b3889a83b8780b73c1821333c9301c73b0d4a663ba231043b92923d3bd152003bd3b6bd3b835c8f3b1bca163bb805123baeb7543be62b243b2e63213b73388e3b5864cd3bb539db3b9b7b503b7eda373b75b5e43b80d7403ba24c553bac78d23b8600353b861dca3bc620d43bb4d8e33bc17bb53b8308c63bb9957e3baa7d813baedcd63b9fbce83ba57acd3b95e72b3b9dfcf73b9469833b9974df3b7f7f383b9e8e793b9280803b9793853b9569213b9306203b97e0a63b9af11e3b9e168f3b9ada8a3b9941f53b9e577c3b9eadcb3b9b5a353b991e9d3b9bd26f3b9bb9ab3b9b5d723b9aeb6a3b9b2c293b995c0f3b9ac6443b9affc63b9b41a63b9abb2a3b9a6f693b9aceef3b9b08903b9ac9eb3b9accdf3b9ac3423b9ac9d63b9acae23b9aca9a,
  0x3b9ac9ea3b9ac8783b9ad03b3b9ac3de3b9ace133b9abb893b9af2673b9a92363b9abf383b9b714d3b9ab2293b9b87823b9b29d43b99eee93b9b455f3b9ca6d63b9cab1c3b9850a73b9bdeb73b990e053b9c3ce73b97fbd03b9815d63b9666833b965c093b9d88bc3b98adf43b9ed5f43b84d2923b9c79c73ba52e273ba4b54b3b9c94b23b96849c3ba490573b9a19053babac133b9dd6293b8326f73bbede3b3b91b7f73ba3f7273b86515e3b9db2823b6c35443b95da473bdf72573b8fc56d3b7ffb203b5a70ce3bc5f4583baaa8d23bb6c8d13b6161633baab4453bb2b1723b9869593bb79fa73b8325773b4858163b9688b33c0f790b3c12f28e3b26e5283b93bd8b3b0717823c5404df3c5240683b149c2a3b5af52e3bb383a63c7b40623a7d0a5f3bee81e53af6d2a93bc61a443bd4b8213bb066c23b0610103b1792083acc00b33ca05e553c0bc4813b585e473a71cbf13ce098af3b65d71b3c18b2513ab1ea083b96d0ac3bfd14a63d055cd73ad8fda43a5a625f3cb85a433a9f12ac3cb9cf8e3b1073d53d11702a3b78f8033b21fa473ca2098c3bff41de3b93955f3bd7c1b03cefc83d3d20fcbe38bcd6913ca4404f39ff24c73cabe0403af3415e3ab1de293a0e85223adce3963b33d4ee3adf8b263a6361f53adb5c3b3bb568bf3b3d02813cde6c373c2579523a6a45e53a9d2ea93cda329440908adc39ceb0583b45fc003bd326e73cf319a83de8811b3a6a4fae3d08f9f53986dc153dd701973e9ce52739716f263a92f764398ffee73ee94b2e3d2d18a73af292e138b5fe403840a14e3da811483e26e6613a2b95b236b324693a5118743e15d86c3d36973338306ce23a06fd443abe942e3c74820f3fcab1213a61edb13a1cb320397b99883e85fb8c3f125c3639bc1efa3c8d80683a0bf1573e14ee583c7932b33b3cc12c3b246d5e3a0d03633f33e2c73c8b5a6d3a624f763a8f6c293b4bf49a3cd025283b71acdf3c815ea43adf91223a15aec13b12a27f3c9c60d63a2874203aa4bfaa3b4fa4583b06a5023c7e3ed53ac234173bfec253393ef1963d0848a13cc2b3e83c56f3d43c1a0d303afaa2423cbe9f803bbd0a633b23dca23d0307673b2465a23c1626783ae5f17f3c575f4f39a5d74b3aed0b2b3c9ebbea3b76c39d3b743e6b3acce1223b94c7273b506aba3cf90cdf3a9f1fc53b92371f3c1285763ceda7333b3978263b6d50f43b23dbec3bedb7243c1ab34b3c1248a13af01a623c074f9d3a9e8a183c4cf03c3ba01f7c3b7128323ad9bf933c41802c3c17c90a3ae9c0853b8fe5723b10edb63bcafde73c02f91f3baf4b413b0f64d33b8d8ed03bb69c473b95d6cf3bbacf923bb72c5d3b5d29263bd8b29d3bb20b973bcbf6e33b75bd523b977e3b3b857b8d3bed75ff3b9d68bc3b73f9963b966d193b8482ec3b9a6c1f3b94568d3bb4eac03b726b053b9d0fcf3ba2d3a73b952f7c3ba07ea73b97950d3b9a86f23ba227633ba819393b9ebe573b8a197b3ba057333b9acae03ba1fffc3b9875483b96d2dd3b998fba3b98f05a3b9d10703b98f8193b9bca653b9790323b9cc4783b9b765b3b9b439a3b9971143b9b07923b9afcb43b9abcfc3b9b34843b9aa5d83b9a80ab3b9ae1a23b9ac0843b9ad0493b9ac0943b9ad1ab3b9ac8433b9aca13,
  0x3b9ac9e53b9acd8b3b9ac7653b9acb953b9acb553b9abfa33b9adc293b9b1f693b99edf13b9af8743b9bb6fd3b9a953b3b9a126e3b9a414a3b9942213b9a5ead3b9bb5453b9a58573b9a2a4b3b9b388b3b9443e73b9d2f333ba27a453b93393e3b9dbea63b9dc8513ba16af03b9c6e193b9c93173b8ff1b53ba3793f3bab18e23b975deb3b991a1a3ba4bf633b936c913b9142a93ba67ed03b9bbcbd3ba116583b924d363ba482943b9dc9023b7875213b7e1c1c3bb2c0003bab4da03b91b4013b5b260a3b9b054c3b8a1b5d3bb7bace3b5ffdd73b8798e83bd976873ba9df5c3ba65a603b6cce1d3bb7cc983bb06c3e3be267713bb5ea873bcb1e9a3b7da80d3b6d99103bd6af353bf139823afec4353b7d3cfb3bdcee213bfcc5643b2033ad3b669ba33ac8278d3c29b9ce3bf229443be11d9c3b00781a3b83350d3b832d9d3bb0e91d3bdb52733be8000e3b59cd4e3b57925e3b9f3dec3cfecf253a865cfd3b6d4e723b44ee8d3ce5396b3c5ec61b3b8a16823ad353303b2908e73c62485b3bd976693c60e9ab3aa518fc3a8475b73c367d0d3b780b8f3a4a829d3b5e446939e3198e3b2cbf4f3d8e05313c28553c36c9a7873bb9e5063ca19c023e6c79043ac15d4a3c249e2f3a6d6e083e0ceb9f3d3056463bce4a953cceab113bf6b2c33d1d73a23dbeadc73bad1b6b3b01d58a3a54df5f3cbd62733c19e46c3c6db0b73a06a49337e5b81d3c2f8f8b3b315d4839038fad3813a4d23dffbaf43a9d293437ed9a033a0afec23b93f0b83abc37393adf4c7b3de7fa9a3b4cc2da3d3fb5043b1d22ea3c35dbce3e92c9773db13d2e3dff4a043cd828d93e47015f3cb84fce3bad3afe3c3bd4773c27e37b3e46e3793a0b3e3d39ca4ea43c54fee939d4774038a8b75038fb52133e0d7d2a38bcd47f39476e883aa183da3c9cd538384d082f39f252823cb4d8083cc131033daac5df3a27476f3a4b678d3b9b99913effe04d3c4be5603bb8273c3ca429f53c30559f3be599543d7a37f43aab3aaf3d00e1dc3996dc663e7ead853c7b148e3c2adaa736ad57c73c23cb093de453673b4882ad397bca333b1e26893b2f4c003b676df73b70c08a3a513b1d3af7dd2f3c7157a53c137e143be83bc13bc288213ae61a2a3b5f240b3c6c62e13ddedde33b42e4313b6105ce3a77a8af3d78465a3b66d3a73b36d76d3b6ad1e03c04530a3b6f02343b3c1ed23b9c57c13b8f3d403abacc113b9dabb13bb8b1aa3c5cf3963ab49b733b527aba3b516f103bec77a83bc7ce593b8a84f73b3255ba3c064e1a3be2bbb73b5d49923b8c815e3bf1964d3ba99eca3bdf3cfc3bdacf973bbc13583b51635c3bacfe473bb89ff53bdd93763b7c431b3b4f13ae3bbd11333b7901603b963b673b5e74b83b8c2d313b9b451a3ba40c7a3b869efb3b7fa0853ba10fd63ba248323b938cb73ba914c43b9c38c13bb095a33b95593e3b95960e3ba6843e3b98c8b13b961fbf3bac29de3ba1b2f93b8c3edb3b9ae6073b9a74843b9e0d563b9cc8f73b9d7eba3b9290b13b9fba043b9d8f1d3b94ab6a3b9c588f3b9a67a63b9aad7c3b9b9e9a3b9a84b53b99e8643b9aa0db3b9a624b3b9a9a4d3b9b9dca3b9b27aa3b99f1663b9b24263b9ae3d53b9ac20f3b9ac6d43b9acd303b9ac7b13b9accbd3b9ac9f9,
  0x3b9ac9e53b9acabd3b9acbf13b9abe9a3b9ac9a53b9acd783b9ac8ff3b9a8d823b9a4d643b9b04663b9ae8e23b9b38813b9a0cae3b9ac8123b9a1cd23b9c1b303b9c937b3b9adcd43b9afe2d3ba013b83b9a5bcb3b9d628e3b98be243b9a25e53b9cc4df3ba6a27e3b98fbe53b93dcaf3b8e22223b9733333ba3f7983ba07f073b7f70ec3b911bc03ba1e2383b880fef3ba0aec43b8f39853b79de9f3ba136a83bb892183b9a27e73b948afe3b9c6db23b8a9da13bb4e6783be65a7f3b937f353bb7ced03baa70933b9f60c43bc4a7863b975b7c3b9d48963bb7d4523bbb0c693b6a27823b708d7e3b81c9be3b48f7b73b95e11e3bcdbc1b3b6a0eaa3b2dc9aa3b64a6903b88eda23bce81fb3b7ff7f13bc6a5793b2d4c833bfc8d753bf748363b9a2a753b2cec5d3c09eb283b893c233c5004c13b7bf4923c0032d03ac2b24e3c26bbad3b3c2ae23c0887203c16c8793b6d15be3b5526653c02500b3a901de83b73ef483c81cf143c0bd2613ad3085f3b2b98bc3b222a813ad9d99f3d32dac03a98aa0f3a95a1353c41a1ad3c63c9ef3a6663b13c1bb58f3aef96a03c4c9ab53c7c02573cd0826c3ae7e1183cc6a8053b3ccc8d3bf879af3d3ae29d3b5d8f1a3a8b48e73dbf941a3b7ad1fa3a74658b39e776793a72a7503bb438d23c845d7b3a5f97bd3967ae163a4342ec3a3452ea3b0dac6a3ca0fce43b5e88fa3c1cdbf03a932fdc3b3be3de3e496fc33ce02f573b804fee3d9ccb763d85f4a83cd5089f3e29b2963c6b66773abde9563c5d46e63c97a0013c9688a93d639ae43851d6b338f61cb83b8e62b93aa5337f38bfa00d3afd1e1e396c973e3a5e5f3d3b2b856338a98b1838aef3cb3d19184d3cd583ce3c3a285e3cb63ba13b03830b3ba90a4d3e094c273e99c1313cd4e3cb3cb857a43c7ce16e3d391dea3cb87e503bd0fe013a9801663c0a710a3b24950f3c07810a3b40df243ac0719239ac3f41393e4c073bbe3b013bf6f8743babd0813b5895d13a0b32583a506afb3bcdd7ed3d10fd573aef7be53bbd5b053caa7e633b25f0ec3bb9e8b43c3645e23a750e243cc284da3ce8bcfc3c017e2d3ab99afc3c486f203acc3d453c9fe2a83bf4e6093b1c68c03b02514d3d30e53e3a8318b03b91d7043b4683e83a6fe8d43bf894b33ca6f1c73b11c5aa3ac3bf6c3bd724e83b2451d23b6026c03c27b0a53bd280503b7774bc3c57d2223a86b9093bf5fc453b85d4993c6efc4d3b8682f63bff3c813b0e3f893bdce6e13bc96b503be8af923b51793a3bd229273b5fcb663be879aa3ba4db303b65432a3b1e5ee23b8926c93bc622973b97c79e3b45eb8b3b7b295d3b7b07663b6612373baf50123b9ccfcb3ba845f93b94f2c53bc352a23b9ef0543ba945723bb28c2a3b9b81a33bde7fef3bc035a83b9286553b8b9be43b9795563ba8137d3baf60773b983eab3b7f683d3b8f074b3b9c75643b89c7ec3ba1f1233b91ea873b836a493b9b6eca3ba9a48b3b9970e83b8d3d783b9687d13b9b34e63ba5a6ad3b9c03033b9a206e3b9856763b9e06bf3b999d6c3b9e49203b9aa7943b9b58c73b9ba1093b9bf24d3b9a1b1a3b9ad0ab3b99f77d3b9b4c553b9b13883b9b157d3b9a31d93b9aa3023b9ad2dd3b9ad2ce3b9ac4923b9ac03e3b9acd423b9ac9fb3b9ac9dc,
  0x3b9ac9933b9aca983b9acc573b9acbf43b9ad5563b9ac9ae3b9ac72a3b9ad76b3b9b48ac3b9ac39c3b9b85243b9a874a3b9c1f2a3b9a5a843b9a36403b9a66503b9b9d593b9a0bc03b98271c3b9d68b03b93b8b93b977f863b98dcfd3b9b86b33b94e08a3b95add73b9e54b73b9b98423b9aeb2d3b9938c93b952cbc3ba9166e3ba000b83bb996993b90e6f23ba29f503b9b62953bad8a4d3ba72ffb3ba438cf3bab5cc63b7e080c3b9ea2e63b96f5e03b9c43973b6fc15d3b93846f3b9ab17a3b7096753b86f5793b8b44e03b918ad83b61345e3b981f613bcf893a3b76f35b3bc26f3b3b7682f83bdc0ba73b7b533c3bea9df63bc487ba3b8400e53bfc74a63b8542113bdc844a3b3c92753bc9e4843bd4f2083b834f2d3bc39f043b4ed1393b785fd43b29d7783c231f6d3be408db3ae2d4f23bce802c3b58654a3be612773b176e4c3c36f0e73b1fd7573bc109243b1cec103bd606633bd75b433ada926d3b9ec5093b40bbfc3b7615493c27b5563beccd9a3b58e9083a00abe13d80d2f63afa67a23d1ae53f3c22884c3af057ad3c462cc13b79dad83d6dda503a901d353c2465f33b561bac3caa56f13b927e1f38c4d8313bab9d923b71625e3b56b8673b9f339a3a830e2539cd38673b1184e23d370f153a94e5173bcf09ef3b3f2df73d5b86023c8015743c7fa0d53bdb3ec53a4f4ff33eae24943b278b483ebe729e3a4ca3163b63dbfe3b1dc08b39b9d22d3ce587ad3a05bfe33d57d300395388a539645db83ba98684395344d03c6f879b3b544ab93be66a973b05700e3bd8e13d3d7692b339bb4c633d6b89103bb00f503ecba5363c03bf2e3d44a1b63a4137633d54f6c83b46e0753b31eb523d1e49393a61b9943c7c57da39a1fb983ae7decc39895e9a39ac5c6e3cf7b00639cd686a3d3d516939ac58e33a843f3c3c066bce3a9241d03e5050ed3ba970b63e37c5e63ab4f03d3b6609433cc642773bf723223dda96113a10ae1c3bbdf32b3b1910a63d54080a39f30a593ac2ca173a1ab63a3b9008643c7e4ac43bed628a3b08760139e133363b8ae3593cca2a823bf77fb83c4f859c3a1b81333dba4b453b3bf1733bac704c3b52cadc3b3b6efb3cc114503b4e154a3cbc6678399574c63bb55d603b9535c63bd9f3a13bc902303b224f673b672d033b6e344d3bfa3e9d3ba98dd93b2d0c9d3be658ba3b46c3473c7399ba3b3bb3383becbe753b5b7a593bcfb38a3b1f80b63c04f5e83c29bf3c3b0f5f713b9093db3b6eb5dd3b8856393b860ace3bd2bb393b997c763b2bb0313be0ba2f3b5141ac3bdb53a83b99e3fd3b9eb2c83bd0a3f53b94b3ac3bce8c703b7f802d3bdcce233b7442923bcb12fa3ba705503b6f68d33baac3433b92c1063b7641433b78fa623ba5a70e3b8b7bc83b73acbd3ba3e7da3b884cad3b9ac9713b8b5e193ba3bd4c3b9ecffc3ba751673baea3c63b9891eb3ba305433b8dc5cf3bb7ef183b9f65ec3ba7773f3b9252693b99ea0a3b98e9a23b9e2d973b9e92713b94c59f3b951fc03b9dc7023b9903253b99f5533b9556643b9c897c3b9810aa3b9bbc523b9bc92f3b9a06a03b99fbb73b9a38193b9befd43b9a56903b9b42153b9ab65b3b9b1a273b9aba753b9acaef3b9ac7553b9acdee3b9acd6d3b9acd063b9acab33b9ac9b3,
  0x3b9ac9be3b9ac9ee3b9acde83b9ad4143b9abb513b9ada813b9aad293b9a78f03b9ad7ea3b9a82243b9a847e3b9a8a603b99d5e63b99e0d63b9bc8af3b99251f3b9974b23b9c27c03b9d45b53b9a01e63b9ef3be3b9a815b3b9b79b43b9f8e303b9f96663b9b71693ba6b2a63b9261c13b9cc5b13b9b692a3b9e73c83b911c443b93fad43b9aeba63b9725a03b96934c3b83e68c3b9429d03ba195ac3b893c6a3b9c71043baadff53b94138e3b9a5a083b9b09043baa5fe53ba0b1233bb2e26b3ba6f9873bae7ff93b85d6843ba251153b9db7fb3bb835433b81eee53b94b91b3b8b387a3b8b48003bcb42c83b501f863b621e773bd2889b3bb2c4a73b92172d3b577ac73bd134a73b6eaa473bd9165f3bc3544c3b8b6f653b8b3d9a3b90ae703bd9baf43bc8dfd63b1d7c853b9f75d53ba199463bb20bec3b4ac9a83bb604773af394d83b82d6063bf50b5d3be4fbb63b3bd0dd3b9dfe6f3bdfe2803b7fc1ed3c56d2743c0b963b3c7f0ea83add72583c092dbb3c70bf723b92f57c3b842c8f3b7cb3ed3b14a10c3b79216a3b82d6fd3b209081390696ec3bae22303b31a2513be757573aa77e193a67f6133c100b0e3b4fd9293c5772cc3cb9068a3bfde3863b5c756a3df13b0d3d7d4fd23aea18383b7a7a3c3cf651703c7dd6ca3c554a7d3be653b639e270983ae5c55f3b51faf03b4ddb0e3b235e1439dd53ac3c57cf7a3a9acb5a39e02a1d3c24eed93b8fab4b3b6a5b5b3a55ac6c3e4b7a2c3bba72fe3a9a26be3cbf47ba3ad8ee5f3c718c263b5212c23d9f273f3bdd19d13a4d18be3afd04233c22c7633b5b56b43ba673fe3b21ca8e3ba8bbde3b4ada9a3c6f678e3adf225439829cbf3c79c1343e54c81d3adffa743b430d0a3c9ab6733c79b8853aa93c753bc3b86b3e663170398f22093ce363393b540f4b3b81e4873a2e46073a75213f3bc7b9a23ae22d893ae819393adc219e3b603b033b5f9d9b39f6f2153c2de5db3bd9b6823cadd5a43e1b73bb3a9d60333ac32c683db747613dc2c4203a8f49853c4d6edd3c608bf93b75c66b3af4f9dd3c3ddc4a3a1bf41f3a1e6ae43ba00d0a3b78676d3c05dcf8394823303b14edbc3bb0495b3bed5ddf3b86a9943bfede303baaad273bf0ed113c7e6ec53c604d8b3ab95d853cf061383bdb90963c031b4d3bc6aa723bfdf62d3b18eb873aef98613c036e8a3bea90213b35f0a93ab528fc3b9b5e993b4b883c3b7368b13b6399f63bbf6e6e3adb89833bc309813bf18a0f3ba4afaf3b6681d03baff4823bb68fcc3c124c023bad83413bdd71553b48a4403bc343153be211913bcb8ffb3b5ec68a3b671c903bd4a1573b7eca5b3b74b6b63b97cace3b7b3cba3b9aa4883b962eb43ba38df13b85c25f3b8ccbf23bace5c83bbd3b5a3b96bfdc3ba3e19c3ba1c4903b9b83ce3b9a884e3bafd68c3b91fcef3b8bd24f3bad56613b917c533b8313633b9eb7063b95fe223b98a2393b970f6a3b93dc693b9fe79a3b9a51fc3b99bdea3b95fd533ba60eeb3b972c743b9e95313ba063093b9961243b98300d3b9f4c883b98daf63b9c993d3b9c2b673b9970543b9926543b9c29393b9a44163b9a13123b9ae2493b9ad0723b9a92173b9b00be3b9a9f443b9aba1b3b9ada753b9aba763b9ad50d3b9ace073b9ac94f3b9ac987,
  0x3b9ac9313b9aca0d3b9ac6263b9acfd33b9aad513b9ae52e3b9aadd93b9ad3133b9af11a3b9ae5e83b9b5eab3b9af2553b9b96c63b9b66713b9b96073b9b83143b9a1c2d3b9cae633b9abf1a3b9c4cb13b983ef73b96cc0c3b9b34253b9be26a3b96dc3c3b8f7bcf3ba51b883b9081623b9e2ef63b98e0e73b9c5bc23b8f669c3ba332dd3ba88d803b95503c3ba82a5f3b8b8a0b3b9691943bb734683b8d693e3b9fd2a63b84791a3ba1e5eb3b9177d33bb306b13b7ec81e3b76ae733bcf6dc73b6ed3ae3bbb710b3bb4de4e3ba35ac03b595d713bdbfc963bd771073b8d957e3b9b14443b8717ea3bd152e13bc263713b80c2f93b68c8ee3b528e653bf3c5883b57852c3bd7e4ec3ae1cc1d3b93d0fd3b710d763ba71be83bc6be093b1263943b98a66d3b5c17653c72338a3bf16f3d3aca8c9b3bd234d83c37221b3cbfff5f3ae84ca93c0f49dd3bfbd5343b89b5013c07bc693b6454da3bab05e93ad1218f3c0408743aaa107e3b864fbe3aba28403a9526713ba010903b5b42283b9063513a42eca83c6def943c09b0573c1f5ae73c354f033aa9b56f3ead0af73beb459f3c25e1d23bed18183d21bcbf3bd33d5c3a3ec98c3d5e54993a7476573b22ac3e3ab5e8133ab43e953ba618be3943a5a93ad70f483a5b87703d0df3cf3a07cff53bcfba863a4546d23cc066673ccb91d13b46320d3c4223793bd4860f3cff78763c08608c3cc985813c271e1738f8c3c23d91fb9c3b1c43ba3f616d553983fc22384f0dc73d4519503c71455c3cc68cfe38b4fe073c7ee1783a413f543e1ad15a3bdfe01939072bea3afa53153c48696f3c8e87893cd95f803acc23da38f50ccf3b9f1aa83e1d2f843a9fd1843c27aa5f37f952753d50a1db3cb696753c398e8938af2b0739cb417a3e96bc663ad9b3b53dd856d739dd9c613b8a4c833c60817a3c063b693df80ee63b30dba23c33f9b53b995df23cd5a3cf3c42627c3a77143f3b84ddec3a40e5593c969b2a3a880f333abae8a739d241cc3b40dc963ac601863af96bf43c024f973a5f5d6f3d23570a3b1588173c7bc5193ccd82953bbfaec23c93133c3c22935b3e3494a03a9e961a3c360f593bdc86bd3b2236c23c58a0833a8c944d3b1587573ac04f093b97af433a9d44e13a9debdf3b3d292b3ac8475d3c0b7df83b0e5ba23b7d42c03b985e043c19b8dd3bc9e9b53be7e1c03c3b94933b3db9cc3cd20a573c18d9b73c13cf723b133afe3bdccd873c564bf93b96658f3bbb12b03b06622b3b90a77a3baaa89f3b7fa6733b5725453adc9f2f3bd7fb853b386fe43bb9b63d3b5ac6123b658e263b7485b83bb5881b3bcef9933b955c9a3ba18da23b8b26e03bde07dd3be6c1a13b6766973ba765db3bb65bcc3bbf60eb3b793cbe3bc56a2a3b78bdc93b867f8b3bac36543b8e16fd3ba496dd3b87b67f3b9b5e2c3b84e3843bbb4b283b99dea43b8c0d1d3b9ff0ae3b9a017d3ba4ee283ba17ce43b9095133b9dc7ec3b9625c83b9eefa23b908ad53ba6e0733b8f49533b9870cb3b9c2f963b9d18ca3b9745363b99a26b3b9bcf2b3b9b51c93b9d04853b9a327a3b9afcb53b9b77103b9b33a93b9b409b3b9aac553b9b21653b9ab8713b9adbf03b9ab87c3b9ab48e3b9adac63b9aa8373b9ad1103b9ac7b43b9aca623b9ac957,
  0x3b9aca053b9ac9ab3b9ace683b9ad7003b9ac81b3b9adac53b9acd953b9aa5f53b9b01393b9a99003b9a986b3b9a24e23b9a8a9f3b9a66d43b9a8ce83b9a09f03b9870fe3b9a6d6d3b9b0cca3b9c8c073b9a8c963b9912043b9a89463ba15cb43b98db133b9c11113b9e4f483b9a612c3b9aaeff3ba049163b9acbd23b93de6b3b942fc03ba0d79e3b9aa5dc3ba24b403b8df39c3b99ebbf3ba84b343b95ae8f3ba6e93b3b94271b3bb227ff3ba6a7123ba9110f3b7f8e803b9af2903bb205d93b9597723b82e8b13b9ce3f93b7547da3b8284b33b9034433b9393dc3b54a7463b844f103b9cfe4b3bc613523b82acd93b6bfde93b9543743bea4f2c3bdaeed33b9581883bc9346c3bb80d853c0299873bd4d9203b89ce243bad325b3bc4b6153bedad583b896ac53ba840b13b3b687a3afaec9e3bbde4f13b9ecbf43b56cce23a80577f3b763ee83b7d745e3b71a0c93b5117a63b30f5f93b72f0bb3c1bbf6d3c06bfc73c471f4f3bd913fe3bb28d663bb7916b3d5978953c459e513be7a4583b5d14e23b8df8f53bee9ee93c33f1c13a58270c39fa08323c30ae173ac3c52c3b2bb0ca3a67334f3a7b1f0a3a9344f53caa5b563bf0d7573b4aa1233b5a9f913c03f2bc3cadeafe3df0d49c3aadcdec3bf407033c39a09a3d82ef443bfef3a03b304f383a7841dc3b5064673cdc3ac63aeedab93ac387cd3ab38ff13bb2acdb3a9cf3e03bbd406b3b7501383b6915bf3b2ceda83c0b65ed3ba847b23b9224d53bb3a3623ba8f2ae3bb672323c599c563a9031203bdb3eda3c6793903b71fef53b18eccc3b67f35b3c5e53ea3b2ff2583c189eff3a8543693c77a1883c5d1f313a819c3c3b7359403c5ddadc3c508dea3a654d363c52c7f93bdc8a3f3c71de733b2094fb3b84b0933b98d6693ca14ad43aa685703b9ff2153b6c52a63bf928bd3a0d15a63ba212843a98bf6a3b4794533aea21f43c43a3b33bb1a0bd3aea43a23adc37073bb44d5b3e48c6203c25a1fa3b99ce3d3af2cb783df5558a3c89a8593bea01643a9e8b973bd595473bd143e43c015b3a3a7f0b983adfd66d39c90a9c3b0c77a53b230dc43bf35f823a5ba3bf3a85067c3bed89fd3c4058b23bf658253b20535f3c4909e53c90bdf73d31de043bbb4d563bd44e203bdc6fdf3c6e38d33bc563983c0e7e923b9b31693b32ca413aff9c1c3b7e97993b959a713b39b1ac3a8ab99e3b4432033baaf2e53b88eb713b01133f3b349e263b9393313b8266bc3bf6a6113bb2eecc3bc0dd3c3b7d6fe33bcee9b63c093b413be482833bbd6dfa3b9dae8e3bdc33713bf303d63ba680003b6a36563b80f6453bcf3d3f3b9a51f93b707a8e3b6b5f853b8d16273b7f6ff63b87d38f3b7ea8973b96ca9d3b7f30513b98daef3bb3ebe13b9b6c023b8320ab3ba382cc3bacde0b3baf54a23b93a39e3ba597d93b931f0a3ba739033b98f6b03b903eac3b9fbd563b9a64ae3b9ed2c33b938c303b98526a3b9b676e3b9e1d0a3b9ae7593b9ce1b03b9cc84b3b9bbf413b995dd93ba100493b99e8d83b98a9fb3b9a7bd93b9c4e803b9a4bfa3b9a709e3b98e5ff3b9a1c423b9a34913b9ae3d83b9a9f4a3b9a40d53b9ab81d3b9aa03d3b9b18303b9ab4653b9ad55e3b9ad5df3b9ac9823b9ad5363b9ace693b9ac9b13b9ac9ee,
  0x3b9ac9bc3b9aca013b9ac6673b9acbba3b9abf243b9ac03c3b9abd6a3b9ae9563b9adc033b9a8a9d3b9b31523b9a292b3b9bd0e13b9ba0e23b9b409a3b9a51843b99e08a3b9cc3603b9b45993b9b6c783b96d8483b9bc8bc3b9b40833b9963d13b9b11003b958af33b97a22e3b9e97333ba162703b99d1943b975b6f3b9c2a073b9b14bf3bacb9873b92f8183ba029ee3b9239f33ba74b063b9c8cf03b8c81dd3b8b3bfb3b8652753bb0b0e23b8778ba3b9e610d3b8b54093b6e5b1d3babb8323ba59a0d3bbb50aa3b8c9fe73ba7012e3bb48b3e3ba8f1da3bd099593b83030a3bca2faa3b92d8483bd3e4263ba93a0b3b960d523b55df693b8eb3263b99c7e43b8cae283ba78feb3b469a853b4110ec3ba2a98c3b71ec8b3b7802983b1cf8663c2dbe263b44c9ac3bf28fa13b48d95f3b97dba83be2e5c83bc8df013c64dbe63bb4d24b3bbb8f113bd0f8e53be881a23c1f151b3b2065473c4f82f93b370e893bcd6f263b48cf7f3ae0401e3af634c83b5fbd193b9c294b3a7d28a63b5ed02b3b7518283bd87f5c3ac774c63b8bc70c3c6012c53bee14293cca06a13c09ba163c01b9253b33b72f3c935c5e3ce6155a3b20aaa13c3865bc3a179a6a3c93e2083a906c683b29e5213b0a190a3a944f253b8272373b9c7bfa3b6f5bec3a5682413c1b76fb3c939e6d3a337a453ddd31ca3b99af7b3bc93d423b3603963d35c80a3b2b23543c026ca13b8816283b27e7513c33a3753aedb4243be072ef3aeac9583a9103653b781e283d3a4a453bb1cf863937c4393c6c87043b479ba33c562bca3cebe8bc3aa9887a3af659f73abdcbe83eb2d5bc3a7bf8243b9b81d23ae0fb853bf6d6223c856b8b3b89dde83bcdb1f739b4c6973bf69b3d3c943ac33b8ab1cf3aec0d303a54e48c3c55c1f23b46441c3b7cbe143b75a9c33c21ce463b5d4eeb3bba0be03d81c7133a75eed93bf204723c21dc903d5076673aadc2243cb611c73b3c47fb3a4720373bc993783b65158e3b8a3f7b3ac7a9763a6f5b493b4e02a03aa325ad3c7fd2563a5321093c6614043ad6c41e3d0551cd3cb086b83b4bcd713bef1f093c46255b3c7f501c3bf965373c7e189a3b7800743ad11b9e3be086d43b5655843b1969b83ad596c23bab1aa13b6e18bb3ad7d5863adfa83d3b324b793c15832e3b19277d3c6b98733b15672c3c0403a93bc127c53c0638173b8fec783bc788223c44b9633bb618063bd8041f3baf99a83b334eb93bf30d7f3b63f2d03c0b04f23b242a5c3b85e9ac3b84d2023bb010d93b3b9cb13b3a4dbb3bb90f493b9998333b9faf6c3b8bf9de3b6234343b82f6eb3baf59df3bdde0043b986f963bbe5de63b8068543bc9b7043ba350ee3bbd8cc43b9e7af43b81b2563bb965503ba3de633b9da2023b754c9f3b8e31dc3b975b053b8d13423bacf01f3b8574f83b952ab93b90057f3b9c5c973bac88883b933a753b9dc4463b99b99d3baebcfb3b964f1f3b9f594c3b9455303b994b913ba23a483b9e425d3b9415313b95d31e3b9a82fc3b98f7e83b9bb4443b9bb9803b96350a3b9ba4cb3b9b34a43b9cbf0f3b9a3c683b9aa0553b9b06aa3b9bb7003b9bba5b3b9a28573b9b42713b9a9b213b9ad9443b9adf573b9ac4b93b9abbcf3b9ac2693b9acdbe3b9ac5623b9ac9f63b9ac9c3,
  0x3b9aca243b9ac90f3b9ac9233b9accaa3b9acce03b9ad3ce3b9ab9583b9ac4013b9ad7e53b9afb9a3b9a4dfc3b9aa5b13b9af1993b9aae8f3b9a499b3b9bed7f3b9af3d53b99a7393b9971283b9cf7a53b9dfcb63b9c22213b9a6ab13b9a468f3b9df3763b9b0f0b3b9973743b9c3af83b9bc32f3b96c3863b9839403b9490693b92fb2f3b960ddc3b972a2e3b96aff13b9f64dd3b96ec853b87a4b53bac2cef3baa27ce3b94622a3b9d53793bb999f73ba525443baa86423b9540073ba01d703b9d0d2d3ba7f0f53b8b4fe03bb093a03b940a563b6c97233b7cca4b3b9060073b944d763bae29ba3b849c5c3b7e695e3b8c729d3b966d933b93a5ba3bb9dfbc3bcca19e3b6f4bc03baa478a3bce491e3bc522e93b7cfd6e3b96a1103bc81b253bce74ae3bae83b43baeb2453b652f7f3b9b31c23b6f49553b9302d53b90100a3bb74fab3b5285eb3b4012233b36107e3bc359123b4afd8e3b99a77e3b977d883c1c44b03ba529153b3abbe03bbfd5cd3c1701763c3998f93c27dca93badd8763b8abe9e3b37c7393bfe989a3c258ee13ac705833b736b903a7215053c261b8f3b8630f53b85e6c43991ccab3b61203e3ca715c03cefce0f3ab23b743bdadd373b2773433d09ae123bc12a0b3c724d7c3bec45653ba765123ba0b5ea3bd849523ad5f4db3b230a833b1e30913be7e7de3bb9f8353a26ac823b2f0f693a258e353d3428fa3b734e673ba788b03adccabc3c772fb93ce122493ade33a73b41813d3d9895ec3adb14163c2ab6333bc6b5673c45b0a83b13ec113acb8a3a3b87ad783bae720b3ca1f8bd3b0c17053ada92ec3b855e773a9958953b91f4963c5646533b75c26c3c46ec583aa2b4043a17969b3d3741293bc952ac3bea4f383b0029dc3d83a40b3aee6d513b40675e3c5ecbea3c6597043b363cf23b8446463adebe523db0304a39e6e1e13ac19d913a6588b63bddd4013bd2e02e3b22fb4d3b0838c73ad220b23c432ea53b860af33b7923503c4b8a443cc3c54a3b6b4d283d5fe6fd3b765c5e3b6fb8533ad54bbe3d4d79e43ca93ff13b5f8b9a398f94cb3b569aad3bc128173c2edd033a1488153b8a609e3b149b113b9bf1af3c0bbf253b34f5673b5e78e53b7a690e3c3968f23c04a6103c1981ff3ba004f83afc9eb03bba6fae3c490e053b54e0033b7c243a3b9d18993bdfc8c13b2349313b5639ab3b7986d43bcdaa963bb66d443ba0e50b3b8f9d7e3bb9848e3b6631a43b912ec03bf2316d3bc267283b9d53223b9bf8643b8575403bad5aca3bbcc1783b90a93e3b5aca793bdcf2e73b9cf47c3b6e70733baa42f53b8c1f413b6649213b885a553bb348df3b94e0233b9255013b8310423b792d003ba45ddb3ba5adbf3b9185343bbcf8103ba3ea993b9b93fe3b96d66d3bb358ee3ba5c9683bb81df53b95a1723b9618673ba77d743ba6921f3b83ceb63b9597773b9c9b683b9192d43b94a31c3b980a403b91d4f23b93530f3b984e453b9a53613b9c82d63b9b9f713b9a26313b9db8243b9f9f2b3b99c4183b9b8c193b9c775d3b9e169d3b9d16493b99a5c53b9961793b9aeedf3b9bb2c33b9a13933b9ace6e3b9aa3e03b9a656f3b9a53d13b9af0923b9ac89e3b9ac0793b9aaf733b9ad0713b9acf023b9acb943b9ac8323b9ac9ee3b9aca15,
  0x3b9aca6b3b9acab93b9ac6e33b9ac7253b9ad2833b9acc523b9ac69f3b9ae7583b9acdb83b9ab79c3b9a9cd53b9a9dfe3b9bb0ed3b9ac5f73b9a25d93b9a948b3b9b14f83b9aff183b98b4613b9a8d7a3b98c5f23b9bebaf3b9945f63b9756ea3b9d79673b96cc943b95d7693b9eb39e3ba1b24d3b9ce6d93b98fc2f3b9fac673ba0016d3ba467173b9930323b9edb1d3bac488c3ba1d1923b8c3f3b3b985c5e3b9b96733b8fe1b43b9d40263b8ba04d3b99ea273b91f97a3b7e7cba3b873c4a3ba4be8a3bacb58b3b78e3b93ba2a74b3bb6fbc33b8d82343ba221df3b8ff7ac3bbff0df3ba237df3b9dd4313ba67d123bc6d7433b9743553b4403153baf12773beacced3bb49ff73b6e77363b786b6b3b9122a53bb344e43b7eb74e3b7be1e53bcf1e0d3ba7f1bf3b3cfbc33b761b9d3bc706243ba8653a3b21408b3bfa264c3bcb9e913bd211ad3b182d163bb0dda13bfb4b283bc78f093b7245de3b9d15e53c2e7afe3b85dcc93aa70fb33be3c0c83bd576753b8296e73af19ff83bcf13c13bf0f4793ba72f923aba89f73b10a4453cfae0d13c7ab6ac3b157dd53b7b9e623c189f013b33e8cd3be434413c06e5e53be014a03b23cf1d3a6cdfe23ba260d43c3bd5273acc445839fdeca93ba78ce23d22957f3af8f14f3b21209b3b1f90d13ca9d67a3c69df1b3b42e2a93c7aa7ce3cbd8ef43c0f5b563ada71503b8215de3cbb40193b9ae6693ab6ea1f3b9cf3a13c3f20913a9ff25b39e51c6d3b577c0a3c4d794d3b64e5093b4390fa3b24ea833bbe4b643b8991613a68d2c63cf9dd663cf1991e3af5e0a73afcb5923be15d2a3d53b1fc3b5692133aeea77e3b2b2d7e3d2643963cee2df73a164f893b490bf23c09268c3b2a594c3b0fc0143bed733b3c1b887b3adb9d3a3a4f29303b1dd1993bc791303b88968a3b50a6313bb4e2e43ca752263b1fdced3b11cbe23c93f17f3caa3be73c330c663b83f18d3c4ce6343ca76cd93b3e07543b37d4223a8e800f3d2e75073b41f9653a7a30133ab3a1f33bd7fe1c3af0c0b23ad75d913b22cc583bc5c7d63b820a4c3c23a16a3b4a1acb3bd28ef13b463f303b9c8cca3c6877c03ce4db1e3b3debe83b0ff3223ba01e9e3be13e103c1319273b56e9303b9bf7ee3b7e5ec73c495f113ad9220e3ba0c5ec3c02ea823b9a00013b669abd3bfba0503bc691c43b9d56a23b0fdbeb3b9b1c083b820b903c156f3e3b0f6cd23b7bb5003b91bc973b6b99e33b5185313b92181a3ba5b75f3b9792083bad2ed33b909eff3ba4fc033b97fead3b8354ba3bb600ca3c098b0a3bbb6a863b520d113b9dbbb43bd233183bb8c48f3b9a36d83b8f10143bc0f9993b99abe13b9e64bd3b8022233baa79e73b9b8c573b7294dc3baa30743b9990163b88ef6e3b78fb153b8c93223b9801f13b9585973b987a943b8e14cf3ba2c0213b9dd31d3b8c0cab3ba4533c3bb078f63ba1d3ae3b9a3f033ba384483ba1b8fd3ba1c20c3b979a1f3b9c56033ba1040d3b9c7cb03b94c6343b9677ab3b9cea1a3b963ac53b987d9f3b9ad0453b98a73c3b9add863b988d883b9ad1993b9b10bd3b9b100b3b9a39173b9ae8353b9bdfb63b9ac7a13b9aa7603b9ad3743b9adfd13b9af31a3b9acb373b9acc3a3b9ad3453b9ac8253b9ac6113b9acac73b9aca63,
  0x3b9aca363b9ac94e3b9ac8563b9ac7ed3b9ad4363b9abb303b9ada483b9acbbd3b9acef53b9ac4fa3b9aa7ac3b9ab2f83b9adb6c3b9aad783b9b31cf3b9a49563b9bbc653b9a217e3b9a63cb3b9a28be3b9dbdd43b9cc71c3b9ab3873b99307a3b9cb3273b9ddf863b979cef3b9bd8333b9c0a393b9a5ca63b946b473b9da85c3b96a9633b8e0ecd3b9ca8c43b959b953b9f88433b9b1a953b9181773b953fd13b9e638f3baca3c43b96e4c63ba1a5763b9f62853ba73f0b3ba6fa043b8767ce3bb286103b97cd5f3b8d17d23ba725493bbc345b3b7e56fb3b66c69f3ba894993babd38b3bb366183b790ffb3b87c7ce3b8daaab3bb8fd7f3b9446af3b8e895c3b8c26873b83825d3bd4cbf23b918e573b84a6c33b971cd63b5a81d93bda26703bd4c7b03bdddf3f3af7bab93bbf0ad43c1990ad3b8912453b84d3e03b72c1263bf82f7f3bab302a3b66529a3b7e51353b60131f3bb0850c3b6b4c5c3c0269253b4db5913b5d33ce3b7b40c43bbf5b513bb3bc543bb40af03bb511a53b4357433c5e66f93b3010013b75e2263b4192563c3fbda33bbb0dfb3ad734f63bb673f33beb73b83b1baf643b8f6d133b6ae5d23ccc45513ac66a0d3ce68cd53ae330983c30c6163b94fe5f3b93ac363c26c3fa3c4465fe3b57ddab3ab2d8de3b790e263aebfc633bffc0343b496c3d3a6101ab3b9e67d23c01078d3a8d8db13b4033df3c20de153b51514a3b90b81b3e0edb3a3aa26c553c4977c73a721ec43caf28d13d121b1a3c4d67103ab04ef23abcd6433d5ddeb63b43a2a23b4c7fc33a277b973b760b7b3cfca5443bc964a93a70fd963a6e77cd3b0ebe4b3b9e0a873c74e20f3c1cbc213a65213e3adf57c23b4711953d882f923b06d4873aa838f03c105d973cddf4c93d3e8aae3a3ca2613be9f8383aea0c2e3df625963b65b96e3b7c9d803c17d2563b0efa9d3aba81873b8f5e3d3b8e54633b07171f3ad581243b84bbd53b4356243bb8b29f3a3fd2133b3d0d643c8ed99d3c3eb0a13b8e9d5a3b9927dc3c668d3d3b16e0933cab5b7c3b2d17783cf22c7d3b986c893b516b583b66c7723bf4c8703bcaa8723a9374d73bc698943c27fab03b622e063b529bfa3af9f56a3c21d0c33b6802ab3b77ef6e3b9e9f843badd2013bc53ef83b2bc1e53b68a6453b62c4a13beb27e23b50e14d3bbb57ab3b9b56703b73097f3b6085083bc2cd6d3c151b8f3b87b3f73b99d7553ba330223c2704f63bcf7dd63b0a12883be3cd363bd05e9e3bd5e6163b615b643b9187f33b7bc19e3b8b97333bb1402b3b73b0d13b9164b73b8a31e13b758c0c3bb8a13a3b8a33ef3b8794db3b6eb12e3bb580453bb3884d3ba585943b6c95c53b8bac623bbe75233b9f74863b99a3423b9ea7793bb2cfba3b8a9ca03ba985673ba53a3a3ba6c40a3b9bc83a3b977df83ba98d0b3b9f967f3b9371b03b9394133b936f253b9fd9623b945ac63b9aeeb73b8dd4133b985ef73b9962603b951ffb3b9cd4a23b9b9f703b9ae0dd3b9915423b9ed16a3b9d789c3b9988553b9b6b003b9d0ece3b9daf7f3b9a94e53b9abc703b9a01893b9b69df3b9a62a23b9b32203b9a73a83b9aad813b9a96b43b9aa3cb3b9ab00d3b9acb9f3b9ac05b3b9ad1ca3b9aba563b9ad75a3b9ac6103b9ac8c13b9ac96a3b9aca41,
  0x3b9aca163b9acae43b9ac7ee3b9ac3803b9ac8083b9ac8a83b9ad0f03b9ad9a53b9a9bea3b9aba2b3b9abf4e3b9b01c43b9aec433b9ac3f83b9ab9d33b9b2d853b9bdc843b9a6a8e3b9a614e3b9adf043b9ad4273b9b413d3b9c3d453b9876b33b9a883c3b98b1553b9c2d283b9990663b9b25f03b99579d3b9ce9423b9c65a03b9ccce13b94804b3b9d80fd3b9aa7cd3ba611fe3b968a8d3b985c773b973eb53b9913433b9bd1893b980d0d3b9a73733b95a0dc3b99f74a3ba2cdc23b9372903b8bce003ba51daf3baa9b293ba449673b8acec73ba0cc523b96c8dd3bb0fef03b95d9873b94ec963b8481183bb837993b9f26d13ba2adc53b654c1d3b9e51203ba736273bb8fc193ba786e43b8c413a3b69aa963ba5fb3b3bce313f3bb8fb323b4bcf443b9deb053ba9a42d3ba86e3c3b772d723b7c76ca3ba34e743b7549fa3bdcdfe33b9b907b3b7940873b7473fa3bb9db1a3bd1fa9e3bd18c7b3ba048133b79006e3b6de3e13beed3903bc840cd3b8d038a3b16e12e3bc8da003be172fe3b7ff48e3b5e43be3ba219f03b1a43d33bc256253c74f9af3ba9ae3c3af4afb73b143a0d3c2583ff3bfd03e43ba6e3563b3cadd53b2d1c7b3bd1992b3b85420d3bc0cb103ada90cc3b3fe6ef3c61c0e03bda17273b6c21643b7aa5353b9c71b23be867b03c05ea723cbcf5013af3d37f3bcf403e3bfd74403c2726c73ac8cb863b5c8e983bcd40703bc790ab3af85af03b7af91d3b13a02e3ac649693b5474173bcc70233bb97a583b28b6493bfbec2a3b8c5a833adc25c53be941013cae35d63b67f8a33c0cdd7c3b8bdac63c495f3c3ae823703cc6f1c63b257f183bc223123bfc41a53c2bd8093bc3d2263b1a7a1f3b4bb6363c120a9e3b206a633b7e98af3bf163e53b7559d53a7a2fba3b4fe2ee3b92304d3a68d0dc3c1c14cd3c02f88c3b04aed03ade6e363c5d6ba43b9ef46d3bc9e43a3b912ce23c6e8a283c1125e23c14069a3bd5450e3b46db903ba644143bdda24e3c74493a3b458a1f3ac7bc8c3ba932633bbff2a53b4ec4383b4fca3a3b3aacc63b8e66cd3ba880e53c85a65a3ad4c9033ad451283be2e5c23c4991e63ba1d2f43b7b072d3bb249433b14a1cf3b9ea0bc3bf6c54d3bb78f2d3b21c54d3ba9435f3bbae54a3bf49e673b5a1b0f3b8ff4de3ba479393bdbb28b3bab1a483bf4f1243b6e2ad53b658f6c3b9d0c443be8aa393b5dbc593ba60d603b94eb803b4531423baee31b3bc69a953b76f0963b3875843bd789b83bc384cc3ba44eb03b794a1e3b8e15cd3b9838bd3bc7934e3ba142e83bb3fb5c3b68b0573b9349503ba2ee293bc3bfc53b77dced3b948c4a3b9bbd333ba348483b9eedfb3ba342773b82e4c33b9ee29a3bb379273ba23ee63b8918de3b96a08e3ba670353b95d4d43b962e573b9b149f3b9aaa1c3b957da73b9bd84b3b9a6ab83b9802b33b93e6f83ba4f84d3b9c89a03b9e0e633b9521d43b9d543a3b9bc31a3b9cc61b3b9aa51a3b9b1dc73b98bf6b3b9c8b713b98d3653b99e7763b98787e3b9c56ad3b9a9feb3b9a79ed3b9aed293b9a9d4a3b9a36df3b9b88db3b9b729c3b9af2ae3b9a7ca93b9b0dbf3b9b172a3b9abe743b9ac46b3b9aaaef3b9ad0e03b9acf8c3b9acd6f3b9ac7ce3b9ac3983b9ac7e23b9aca8f3b9aca1d,
  0x3b9aca263b9aca133b9acb1c3b9ac9fc3b9acca43b9acf443b9adbd03b9ad7fb3b9aa7b63b9af3173b9ab2533b9b3e5a3b99c2ea3b9aea173b9adb273b9ae8e83b9a3fd13b99face3b9a42323b9929053b9c7f8e3b9b3b123b99c7473b9a15203b9938d73b9f08003b9bd0cb3b99761e3b98cdce3b9d63093b9e50793b9c97ef3b9bcd963b9018f43ba3b74d3b9bae6e3b9cee5d3b964f713b9fbf6b3b9617163b97e3743bac9a493b8cf3753b9856c43b95e6cc3ba47a823ba7c4f43b81f2843b9c1e993b89bf923bb14e303b8be7693ba47a1e3b9686ee3b7fd4b13bb026583ba75b023ba158f43b8e63a73b9b038f3ba042fa3ba835463bcb80393b699fb93b912d3b3b8d1c0b3bd637733b78defd3b8f57b63b8bf9fc3b8b9ad63bbb15da3b6af4713bca14a43b5a60ba3badf6f93bcde36e3b8dd9eb3ba712413b4a21a93c0cea033b7a39a43baafbd53b8e048d3b6e96283bd913613b755ba33be100a73b2265293b9d03213bf3565a3b844ed63b90cec43b7a27da3c0c031f3b4823a73bd6b2713b715f0d3ba86a783bc9189f3b763b723bcff7753af98e5f3bf56ef43b48e7523c207df73af0489d3b8c3d1a3bfe4e483b3ab0ce3c415eaf3b450d4b3b7967bd3b7228ea3bf0128a3c5d65af3ad373803c00e6ff3afd18113bf7f5513b58c7933b6760e63c512f203a84e96f3c2664a53b22576a3c3aa94a3b0750ca3bf30d873b4f90513c1c66563c7a6a633b3c58e93b7feb633b3021e13c6409143bfa1a763b88a4ce3b130ed33b885c003c33851e3ae0ef7b3bf8dff23b08e9e73a8d2ef13d0db1ec3b74d0853c5615dd391976ac3c711fb63b3dcb573d1cd7f13b2fa4183a7f1c1e3bcbb99c3ba50e0b3c0ac8b03b4b39583b2b6c513bb8f94e3bcea0993c7f37383b1e6afe3bdb0a113b3bdbb43bedbc833c65ee473c10b7a33b7f02463ae130253cbbec433afdf3633bdc981b3aeb7ad03c0c0a0c3b5fd7943b5057fd3bc7c6813ad355023bf479773abed9133c1892223c238be53b36c75a3b80f0eb3b36af1e3c4b8e203b5422d13bfc111b3b5ae74f3b3138c03c3d89793b4d7bdc3baec8f43b4bbbcb3ba844d93b6aa9ac3bf075903beff7c93b1dcbff3be4f61f3b81b4be3c0d53b23b7f146d3baff6b13b940d7e3c0273b93ba084883b08f0b43bfa335d3b7b4e103bacd8653b801d793b7cbdb83b7c8d263b8ede9e3bec09653b2bde753bb237f23b87099e3ba33a4a3bcceb433b6d1d503b958d7d3b760c653bc91fbb3b9868653b8967e43b92f99f3b788a723be8b39f3b8146993b95fa2d3b7f5dab3bd249bc3b9b79963bb1a82a3b9d91a73b8c97ee3ba4ae493bae86403ba8b53d3b8695113b947e533b9644b53b90dbb23bb1bb1b3b80b7213b90e64f3b8a62c13ba2c59b3ba292473b91e9cb3b9915c73b8d9f233bae3f193b95a4fa3b9e5c313b9ee0863b94a2ee3b9dece63ba1322c3ba05ee23b91ecf83b9c98073b9b9ea43b9da8963b9d8f453b978ca33b9954043b9c33e03b9e30a43b98bcef3b9a24b43b99d11d3b9b32243b9c6d853b993fef3b9a56383b99ff053b9a62dc3b9afd403b9ae4433b9ac7823b99d90c3b9b598d3b9aaa8c3b9aefce3b9ab1413b9ad89f3b9ad35f3b9ad7263b9acd163b9ac8db3b9acb3a3b9aca463b9aca15,
  0x3b9ac9eb3b9ac9c63b9acb193b9ac63c3b9ac8493b9ac15f3b9acfe73b9ac5e43b9aceac3b9a9ebc3b9aeedb3b9b017c3b9a89b83b9acca43b9b577c3b9ad92f3b9acd373b9b8c953b9bdfb83b9940e53b9ad5b63b9bdf303b9ad55f3b9c38103b9894ee3b99c9a23b99704b3b9e20ec3b96df4c3b9aa1b83b98c0f33b9be2b43b9b5e233b9b6d653b95ec873b9e6c653b9756ba3b9a85813ba295983b9efc3b3b8d0cfa3ba3ee923b9c87f63b99a9c33b97386c3ba2f9893b9fbca83b9b16073b99ce7c3b8ccecd3babf0993b938b613b9d628b3b95681b3b93f1303ba17b5d3b956e6f3b7e4a353b9dee213ba4a3683b9126f73b8448b93bc169f73b7e05403ba2feb33b9a18443bb74f5c3b9a8c0b3ba00efb3b9ea5b13bdafa793ba1e34a3b640ee53ba7ea9d3bc19b2f3b9faf503ba2d3083b890d793b7ad3903b8dde523bac6c153b6122c63bca56c33b96dfa23b272f573bc0b3fd3bc732d03bbadafd3b06bc543b8e6b6f3bcd9aa53bdbd7283b8879923b39d8dd3bc07ffa3b89c99a3b8d4c423bf13b043b935bda3b6eb3a83b9a44423c0838633beffcb13b576c683b239c7e3c1149803c70b1773bb392c13affe3db3b1f0fbb3c312c673c191f623b764f913ab0b56a3bd20ef83bf58b643ae90c633c62a67f3ad665ce3b308da43b7c6b943c3d590e3bb2e3413b5d51e13ad710f13b9fdcaf3c5c055a3bd222bc3a53f9eb3c7ddc073b8ba2813bb535693b8084003b53c5393bdd176b3c5859d53b0fc01f3b8c2ca63c6683823b4f49943bb5b82d3b6d5a6a3c809f9a3ab645883c01e4e73b0de0853c5da2493b593ea43ad9624e3b9964873c1ac6cf3aba73ae3c4c739a3ac16bd03c77d1a23b4ad1e63b89e4e43b744f473c4ba8473b9473003b3263413c5e58fd3b85d90b3b581dc23ba1ce413b9f585f3b82324c3c2a78123a252a833c01ee053c598a983b5ed83d3ac7d59e3b903ff93b828ea13c33a1453be2cbb03b75addd3ab598963c4fc8e33b4af1703c11f6403be964263aa45ece3bc95d043c29b0433bdff1843b0e47af3b5cd5f13bb6e81c3c2f8a663c1d95803b2c1a4c3b372f913c145ef13be67e4e3b9ea01f3b79e6e03b5629cf3bd47c1e3bbb42943b7fdf233b5034a23b2ff3853b8cb2833bcfe63b3ba69b1a3b7be1f93b0fa8563bbbba053ba2e53b3bd327463b728ef33b9919273bb629493b94a8d23bd2cc4a3b87274e3b9629f33bb82f4f3ba6a2973b9a89c83bcba14e3b9e5d9c3b83b2df3b9508d23bc88bcb3b97c2b13ba49c783b84d21d3bb24b293b967c323b8da3303b74cef83bb66cde3b7d45aa3b99cd8d3b928abc3b8bfacf3b8aaa323b96865a3b98bf443b9c5e2f3ba19dbd3b979dee3b98f9b73bb118093b9928203b9db4943b9eef063ba2c8c83ba80e3a3b9391af3b9a60623ba106413ba0ee3b3b8972533b9c2c803b9f9c843b9a35043b9561e03b9c0ca93b9399173b9b51533b9bdcaa3b9b427c3b99a9423b9b3a4f3b9725d63b9db02c3b9b58653b9b0eb23b984d0d3b9c76c93b9b1d833b9c1dcb3b9ac0d63b9951fe3b9c02ef3b9b9ed43b9a60473b9ac3373b9b67653b9aa6a23b9a8d683b9b01f73b9acb2e3b9a987e3b9ad21c3b9abf7d3b9acc413b9ac4423b9ac5323b9ac5673b9acbc43b9ac9d43b9ac9f7,
  0x3b9aca163b9ac9653b9acbae3b9ac6b93b9acc443b9ac7b33b9ad5403b9ab2f73b9ad8073b9abfec3b9ac6623b9af79b3b9a79433b9ac28a3b9abd843b9ad1f83b9afb453b9a238c3b9b7bc33b9a021f3b9c6af13b9949f83b9a47813b9d380f3b99168c3b9e9a4d3b99f47f3b9a717b3b971be03b9eb0983b9cf4043b9a29293b9b94b93b94c7b63b9b1b523b9e1d323b990abf3b958ebb3b99382d3b9cdd6b3b96e33f3ba25f643b8e42223b9ef9853b933db73b9d187c3ba1448c3ba16b573b9d2e613b8875b33baf948a3b93a2c63b9b89313bb2644e3b965ab83bac0d8e3b8ac0dd3bb146a83b7fc7103bae74593ba25f543b92b6533bb13d3f3b7e0e433b8bfabb3b7cd4f63bb12c8d3b9499f23b83c17b3b8674ab3b8d64e23bb35d923b6e90f23b9742b73b93fb543b9cfbd43bb1c9cd3ba9098d3bd2933f3b472fa63bc4a8ad3b905e903be52c633b9fcd673bb90e213bd0ee7b3b2dbbd33bddb8663b7cf7b43bd93bf83bb258ef3ba93f3f3b5bbf1a3b6274493c1d84543b58b5513b6ed7433b96cb663b8fc1f53bdf35573b31fdbf3bac028e3b21e79a3bc46c193b5365b23c0159b33b44d6f03b276f523bfd08e73b8fb3fe3b8347953b3330d33c1001e63bb72a633bd5515d3c070d3e3ad5c3da3bfd3c2a3ba2d3923cc49fa43b316dd73b7b4a623be7edd63b76b3fd3bd9171a3bafa7cb3bf502343afd8ca43b63f6eb3c0964a53b2e82883bdd657b3b146a653b86a5c43afdf3323beb24533bbcb2403b22c01e3b78aa053aec03063c8cffcd3ac348a83c5bbd223b405eb83bd711443b15a08c3c8573d93c19235e3ad370963bf96d1d3cb5382e3b10a5683bd3a03c3b2d7d2c3c79659b3b02ab5c3c993a973a76912d3b7e7cfa3b8321c03bb5233a3b99e9803b31efda3b8cde283b3ba7fc3bbd76c73b5564643c1e6bdb3b91fdf63ae00c6d3c6088283bb3baf43b9ea1853b63cb743c2e240b3b6b6dcd3b0291893c8a16ec3b9c1bbe3be727a73ac8cee83bb686753bbdab103bc9fca13c050d6b3b2239cd3b7c43f13ba4ffaa3bcf47d53b474cad3b6907993c039a393b30304e3bc9221a3b3e4e2b3bbd01973b12ab713bd3ad313bbc29043bb16d513b662dd33b66d79a3c3a2a203b7143183b7a20823bc6de453bcb06543bc93d623b9a19cf3bd921ce3b3b095b3bb9d4f13baf34553b7a24a83bec91573b81b4193b8f32e93b2f7ab63bd3c3863b9100b03ba47c0f3b94377b3b8590db3b9af4a03b6f2a7e3bb30f933b98cc2f3b90cf203b78314c3bb4f4cd3bb963363b7eedcf3b8f5fc13b97beeb3bb0a18f3ba2c5793ba2e9513baf83413b8713573bb72f503b869ad83baa531f3b941cd53bae7da23b93985c3b90e2933ba959843b7fc94c3b98681d3b9e89813ba04b803b9644133b930a513b9d892f3b93878e3ba219fc3b97dde73ba08a7f3b9d1d003b95725c3b9cb45f3ba0a1513b9ab8ce3b9660673b9caf6f3b9957a03b9ca2e33b9de27d3b961b1c3b9a54153b996de73b9d81e73b984adf3b9d4cad3b9991a23b997d103b9bf2993b9a3dcd3b9b7b3f3b9a32493b9b0bfe3b9aec5d3b9ac6f03b9ad0903b9a91443b9b12ff3b9ac5f43b9ac29c3b9adff13b9ab95a3b9ad4183b9ac9df3b9acdc73b9ac62f3b9acbd73b9ac95f3b9aca0d,
  0x3b9aca013b9aca723b9aca803b9acb6a3b9acac23b9acc133b9ac2943b9ad9e43b9ac51d3b9ad5533b9ad83d3b9ae1c93b9a6f083b9b0de23b9a97f23b9ad8513b9a71343b9b10313b9b0e9f3b9a13ce3b9a2c373b9a96463b9acbd93b9a89493b9adac93b9b20b63b992e623b9b4f5e3b9b9e3b3b98dc623b9c1a683b99c8bd3b9f07cb3b9bb4f63b9c13b63b98499e3b9a3f113b9b93f63ba1bcb13b9ef9353b98d52e3b9738403b9bde453b96a27a3b9dcb113ba0d4b53b9303f63b94ef653b9ddde43b9916013b965f5e3b8e2eaf3b9724a63b9da6863b9fd2683ba0831a3b8c5b623b9485e03b8fa4083bb28a063ba720773b8fc7843ba44d803b9e8f4c3ba993e23ba25d9d3b8a59143b9688e03baf8e273bd1b42b3b892c4f3b79b7a53b8a4ff33b9c59163bb9c4413b9e3e423b86559f3b8af86c3b83e6763ba06a1d3ba9a98b3b6c48763b829c293bae37ec3bc51d523b7cc34c3b8b34663b890dc93b83ebcf3bce8cd33ba34c783b88616a3bdf079b3b7e4dcb3b86f50c3b7be1963bc169103bcae2853b96af573bb68ec43b76d5893baa62283b6a52cf3bb49ba13bd4ec753b92f1ac3b9869333bcaab323b6e62913b97340a3b7df5993bd3519f3ba9653c3b8395723ba2ad0e3b64df8d3b7ebb273b86ee7e3b7f58eb3b65f9343bd224143b65f2443b7fffdd3b5bf39a3bf9b8283ae8d3323bfda10c3bb1640a3c0e5f553b9969df3b7a54a63b3878033c151f473beec8883c27293b3b8f8e0e3b19bfad3b7baed43c42f7f73bf989c63af68c083bbad4413b5b9ae53c153df23b8769c23b751dc53a903e303c262e7f3b9dc42d3c13904a3ab73f483b6ff84c3b3223363c37331d3b7692a83b9444763b2679d13beda7573c00e7cb3bb35f683b2863373b75d7093c4b98e53bf38b7c3bd6d73e3b3d114e3b82a51a3b4f47953c22b9933bb899f53bc08e0d3af94a033bde62913b3e08c33bc2a6b33b7ab50f3bc6c5123b7869f93bacbe783b9e6fd93ba88f913b757a393b8c6d073b9b68ed3bb8ea263bced3553b859c1e3b82ac003b3f1bae3bc09fe23ba81ad93b9728893bb62e373bb452af3b6eb8cb3ba43c793b88744b3badf7ce3b9391583bebc7103ba976403b6d92e33b8574ca3b76d3353bc90d663b8f89d73b8c17973bb2923f3b8e50283b82f45e3b86a0313b996fc63ba6ae5f3bb84a293ba339ad3b809b9c3bab34223bb70adf3b79537f3b9f5edf3b9b6f253ba09cf33bb1b8133ba77b6a3b7fac543b7af5d13b8aea453bc5a8c53ba7cf513b990bef3b7ab7963b9f8c773ba5e2cf3b94ec7c3ba02ce03b8e6df03ba410343ba5c5053b94bc423b938fa13b90fae13ba01c7a3b9d6d1a3b9e04253ba33bec3b92ad393b97b9753b9c19483ba36a603b9557103b9946733ba182e83b9d34bd3b95e90e3b9ae1373b957caa3b99e7833b9b03a63b9ce6463b9bed783b98e9853b962a763b9abac83b9bb8773b9f11813b9a0b3a3b9bebd73b98b4b03b9d52763b9c07d83b99b2aa3b9b8ceb3b9b24143b9aa6e83b9b199b3b9b0bea3b9a40d13b99ad1b3b9b0e443b9b0c1c3b9a90db3b9aaf1b3b9a75f73b9aede53b9a8b2c3b9ad5853b9accfb3b9ad4e13b9abe893b9ad6763b9ac48a3b9acba03b9ac99c3b9acbfb3b9aca453b9aca723b9aca0a,
  0x3b9ac9ed3b9ac98c3b9ac9ef3b9acb813b9acb0d3b9ac20d3b9ac2313b9ac9d13b9ac6893b9ae3713b9ac3c23b9abe5e3b9aae2f3b9b1a183b9abad53b9ab1f03b9b0a7a3b9a7da63b9bc3963b9adf043b9afb353b992e6e3b9bc95c3b9b1f653b9acc2f3b9c4fd73b9911b93b9a1c083b9b60cd3b9992493b9b2e1a3b9a79313b9bbe663b97c0083b9fa8a53b96e0c63b96a8273b9c7eba3b9c1ae03b9e5b9e3b99600e3b99764c3b98f0503ba1e4d53b9535c83b99634d3ba198d43ba011fe3ba230453b91247d3b98e6193b9706453ba0e6753b9e64f03b9ed2583b978eae3b836ea23ba6f0423b91b8d73b95ccb93b90dc5a3b8e89503bb74b593b9e56ad3b809e333b7c08d93bb6bf2b3baf8e8f3b9c36e13bb95de03b7581873bba4c543b9f62683ba6bf663b92f3543bbc2e2d3b84342c3bb641c93bc1d4fc3b6cb3163b698e5a3ba680173bac38983bbce2223b8a9e6b3b67097f3b7117413bbd06583b645e303bb42b793bafe8ce3b61ad933b9d0df23b8afc353bcf6ba23b467d763bb9ec023b73cab83c1bf61c3bbe47553b4dfc533b8795e03bb1b64f3bd383713bdf156a3b77df8c3baf0a1f3b6dcc893bcb52fd3b675a033bdf268b3b24da103b98a7c03bfcd3253bb29dc33b3d1b263b5514363b834b6e3c02e0413c0c6a873b233e1b3b9045623be58f6f3b4ea14b3bb8f0f93b8f255f3bca6a0e3b5ff8003bc7fec63b3d3d523b9f983b3bc1e98f3ae12a143c3114e03ba02a853b769d4e3ba3e9c53b9cf0603b9685443b778d4d3bc3d5a53bde68223be2378e3b6259723b071a943c2c42b23b76c0d73bb647353b61bc5f3bbeae8f3bb2a83a3bf53c3b3abd21e73be1383a3bf0debb3b7932ec3be69e1c3ba249183b5f169b3b8530c03ba9f78c3b92c2ac3ba76ff83bf898563ad408433c3d24773b722cd53b0318d93c0661bd3bb6cddb3b8f7ccd3ba06d7f3bbe8bc93b4ac0d83bd724833b90550f3af3fbe33c1828ae3bed082b3b4d98003b5064fb3b5bb5a33b71581e3c0269483bbb73db3b3895713beaac113b6f63e63bcfe3093b9b2e993bd0dc7f3b55ab7f3bfd8eab3bf252573b8085b63b92818d3b5996333b9248b33c01a8893b90273e3b9fd8943b4140cf3bc4a9f63b87759b3b987e5c3b7f3d2e3b9b762a3bc2eaed3b6e271a3bc1d37c3b6d2ba73b7ec5923b6d8a7c3bc769c03bacda113ba901663b5cd5cc3b760ab53bad12a43bb1586d3b9bee543babec2e3b8769ca3bb7fc123ba182633bb2434b3b8022923bb2c1c53b9e87103bb50d253bb8f5933b7844da3b8c911a3b9164603bbb576c3b9717cd3b8e7d273b8f2eb03b9bed1b3ba0db523b87d5183b98c2a73b969c5b3b9dd0793ba4b6e03b93eb553b9430a13b91bf673b9f7f733b9dbb6b3ba217b03b97de1b3b9572e53ba1ecf63b98f15a3b9d01f83b99bbc53b9e2f1f3b9d412d3b9eb4283b9823bf3b96a9733ba057e73b97d0373b9b93a53b9a5f203b9b694c3b97e7e33b9b8e513b99e5233b98f4a23b9b94a53b9ae00a3b9a96093b9c18553b995e7c3b9acd513b9aefc63b9c099a3b9a46823b9b50cf3b9aa7c33b9ab65f3b9b20623b9ab3b93b9aba173b9acd003b9ad9393b9aba8a3b9ad26d3b9ac4653b9abd5f3b9acb3a3b9acc473b9ac9d33b9ac9943b9ac9e6,
  0x3b9ac9dc3b9aca1d3b9acb513b9acaa23b9ac9793b9ac7d83b9ac99b3b9ac3e13b9ad0a53b9ad12b3b9ad1db3b9a99833b9afee93b9a95673b9ad0c83b9a9c6a3b9abd413b9ab82b3b9b91943b9af5f13b9970bd3b9a8ff83b9c441f3b9ad0b63b9b50de3b99c8bf3b9b68903b9bfc013b9a6b933b99c5943b9ba00c3b992b003b9a65203b9f80163b9aa5633b93d1373b9925af3b9c91e13b9b119c3b9f23f63b98afab3b9007d23ba126983b9be5b73b9715733b9774df3ba0be723b99c5d63b9740543ba3da373b96adb23b994a363b9792483ba2c2d43bb1d7143b997c9d3b8da82c3ba25d123bac88413b9b5ac63b9a31ad3ba578383b8e49a33ba47ac23ba127413b86fe223b7afd8a3b9f78383b90030c3b9d58533b9854ba3b73dd343b747c423b93f4c93bc985be3b8a404c3b7f51c13ba5634b3bb081813badb6d03b840a5e3bb855553ba4af763bbd891f3bba53de3b9355ee3bb281a43b87a8733bb71c1d3bb91a343b8cdeeb3ba6f41e3bb94d9b3b92ee2b3b66f56b3bb341493b7813863b829e503be51d853b78e27d3b3476373b80ff673bc6d7733b42244d3bc042e23b6fc2d43bbf23543b7d822d3b9797013b7eda013ba36e5c3bd3dd273bb378ba3bbe5b283ba1d71c3b62aa743bda3b4c3b6731d93bd6f2db3ba9f0473b86b2b13b908ff63b6d8afd3c12de8b3b1db87e3bac40c33b9fe4fb3c0e86a43b7595533bf2697f3b5b82a03b4832453b8fca3b3c4d1f113ba5483e3b63b5543b3a55a23b4122423bc563ba3c07e4003b03c0343b66c7ab3bb4b5ae3bf9023c3b9bc56f3b2459f53b9a883c3b836b6c3caca3453b4db45f3baf5f373b5863403b51629a3c00340c3bf191503b5417203b0c9c5a3bf3f8c53bd2d0b03b68612a3b532f483b2fe8883bbd585f3c69e2203b746eb33b48ff9e3b623dc93bbe94a23b783f843c16ee1e3b76b11c3bd87a813b183b053bc530553baa5ca83bcaf2e83b6371e83b9a9b9f3c211f103b84fb7e3bb552d13b6b6e413b9ec6993bdce63a3b90a9f33baaac993bb5e4ba3b6457e83b5e30873b6f12cf3bcf3f8c3b4dade43ba233433b5096f33bda7a633b91a9c73b359e6c3b68d64f3c0fda553bb64eb63b70db9f3bb19dd03b95b1fd3b923db63bb40d8c3b9e3dcc3ba974083bae21f43bab668c3b7627b03bca411f3b842cad3b9442213bc6fd343bbcb5a73b95dfa73b82d94d3bad0fd13bb4d94b3b9a95413b7f9f6b3b7e563d3bd2d8323b93637c3b70a8ae3b78538d3b98d98e3b96c9333b9428023ba760dd3b7d51b03b8c979d3b9d1bd43ba701413b95e1613ba4bf553b94831e3ba21bba3baf37883b9e8b9f3b8887a23ba137843babe0523ba040813b99d96e3b9bd0183b91e7643ba4da1f3b991f313b99599a3ba024953b96190d3b9779063b9ebda53b9f3c513b8e85223b9a4fa13b9d48923b99e3c23b9ea76e3b9838c03b9323a53b9c1cd93b9e86453b9a43f13b9ac8083b9b48d53b993c643b9b96123b9c535a3b9a9e853b9a2d8f3b9b1d193b9ae77f3b9beca33b9a60523b99545d3b9b161b3b9b344b3b9ab55b3b9abd833b9a96be3b9abd973b9abc513b9b01a13b9a9b903b9adb7d3b9adb123b9acee53b9acc603b9accd03b9ac6b93b9aca083b9acb753b9acb123b9ac9fb3b9ac9e0,
  0x3b9aca013b9ac9b43b9aca983b9acb493b9acad03b9ac8673b9acd0d3b9ac7963b9abe2e3b9ae7943b9ac8fa3b9ad5a23b9ab61e3b9abf413b9ae89f3b9ad92d3b9a64553b9aeefb3b9ae6303b9b05473b9a29483b9ab3553b9a10fa3b9abb6f3b9aeaca3b9b52493b9a7c663b9a423e3b99819b3b9c039c3b9bf52e3b9b0da33b99e5253b9af3e03b9fa1a43b9a13343b995e083b9a65ed3b9d59393b9c246d3b9ba9cc3b9abd7c3b9b7cb03b980f823b9a73ad3b98afaf3b9fbc193b96e9293b9d0c133b9a2a0c3b9469a73b979ffb3b9938cc3b990f913b9e75263b9722543b8c7fa53b9736a43ba290a83b9354593b8f59e13ba1a8853ba2895f3ba1bb963b9b07f03b9491623bad463f3ba7b40d3ba90b203ba948a83ba5ed763b9635ea3ba786353ba4032f3b957f6e3b92bfaa3ba6be793b74b0fc3baf3a723b91a8863b6701e13b77b2c83bb6a17f3ba2c8413b8830ff3b866c503b84bb7e3b8cbb9c3bba6e783ba6bf473ba69fb03b92f8143b63e1613bd637843bbebd203b8d18983b72170f3ba8bcbc3bc17a823be4e18c3b7fccf53b53603c3b885d453c2567093b95027c3b7e181e3b8739193b923d093b9837d43bab6d583ba202703b586b763b598f793c01e6f43bc9f6193b477b353b49b1ae3b9251f23c2f60a53bcc6d343b79377f3b539de93bad2a923bd6b88f3ba7f65b3b7d2c233b7646f83b85be813bd16d2a3b2d79b13b97b9363b929cbe3b2ef9f93bc220063c00ac903b8018653b4382ed3bd53b3f3beecc3b3b752a7a3ba593ce3bfa68533baa15153bb7ccc43b5176c53ba1583e3b84f53f3b9c2a1c3bac4a103b965d823b76b4403ba6a8063b3f725a3bd579693b9bd97a3be583f63b7c853f3b9115dc3bfac0153b9c2e453b3bc7ea3b9e11813becd3493ba36ccb3b422d6c3bc832883b6f34d53b2dfb083be9a6c53b9957cf3b6d3ee73b803d4e3bd264fb3bb363633b96fbd43b4db0f93b81db473bbe7b5e3c2cea323b7570573b3e0b463b541e063bc9f6a93c0c37d13b60e64b3b6b75443bbd46273bb3ce783bb5438e3bb3abc83b8e67fe3b6413ef3bc309ca3c341c733b5b4b083b5ed7613b7b35683bbff0f03ba2f3793b9c294b3b6fcaf83b749c423baf52093bbd7f1d3b6969793b7bb8313bafb4503bb371b33bbd00513b85f3b83b98493b3b86267d3b96838a3bb1f0cd3bb9c16e3b7761313b7c71b43b99c7703bb13b0c3b7036b83bb71e9d3b8fccab3b8f7a273bad23d53bac83aa3b91489c3b9754f23bae109b3ba37b733ba1667f3ba8f5673b95845d3b96c3923b96f6d23b9e78353ba52b553b8b77e43b9501203ba2aee13b9578ac3b8e25143b9bb5303b9d2bc23b9aba5e3b9d360e3b9838fe3b9461793b9cae563ba00bcc3b952adb3b9e7f0e3b9954b53b9d60313b96b13e3b99d52a3b9d41013b9a691b3b9a1aa53b9d437d3b9bba843b988d793b9925053b9f8b6d3b9a74783b98ee1f3b9b808d3b9b8cf03b9c11553b9959b33b9a70623b9a301a3b9beb1e3b9b25c43b9ae10a3b9a24873b9b097a3b9a681d3b9b45d13b9ace733b9b0c983b9a8ad33b9aa8af3b9ae23e3b9adf153b9a97173b9abc953b9ac9873b9adbf83b9ab3aa3b9ac6cb3b9acace3b9ac5a03b9acac23b9aca9f3b9acab63b9ac9d63b9aca01,
  0x3b9ac9f33b9ac9fb3b9aca033b9ac9f43b9ac8723b9aca0f3b9ac4e23b9aca113b9acf183b9acc5f3b9ab0a53b9ac5193b9b0e2e3b9aa8c83b9abc423b9abd813b9aa8983b9b3e8a3b9ad5673b9b531f3b99f11f3b9b27443b9ac8a03b9b52453b9bd1953b98e29a3b9b98023b9b54f63b9a84a83b9a94b43b9954953b9a4ee23b9a24253b9e87153b9647a13b99d5b73b9ad9d33b9c24a53b99890e3b9d17373b98f43c3b997d6b3b9e99473b9cf95b3b9bca2c3b96c51b3b9901053ba1eca13b98b9893ba0b6e33b928d973b9d21413b96ddcc3b9d7dca3ba43f9c3b93060a3ba083703b8e00753bad00223b94fe1a3b9b682d3b9f27353b8c880f3b9d798f3ba128513b964d853b83e24d3ba0829c3b9a73053b8460973baa741f3b8f861c3b97337f3ba019543bab05343b96d64c3ba1c2d23ba9c5573ba09a5a3bcc80313b7501f03bacffb33ba8588a3ba41fda3b89412a3b98f9243ba03b793b65c6703bc1f16a3b6d0c8a3b86c9a03baeed483b8376593b9997cb3b6f475c3bc084e73b8d68ff3bc0d2c53b8f0c7e3b81faed3bac392b3b9558f73be2105c3b96b3263b5d97413bafe8773bd17bee3bc5bbfa3b584bf43bd1cc183b4e50663c00c5313b8a6cee3bb422ec3b6330133b7eb4fb3b9c315b3b8e24953b9b37e33b364cdf3bc53c013b7e072c3b50270a3bc9edc33b5ef4463baba20f3bcae5113bce709e3ba4734a3b9d10423bef14903b51e5fb3c3e12063b6e3d0d3bf4cae63b52b1753b971eb53b9226c23ba73e153b7037433b5689453bb0cc813b5a9fe53bcd5e173bbbe91b3b16e63c3b9f64f53b854e4c3c3232a23b90af303b81e9d13b4b14f53bc0427d3ba799443b67edb43bdf62bd3b4215e23b89c4ed3bd425e53b57726c3b98b3ef3b8fba953beb5f783b62ae593c4581603b3f906a3bd1e9473bc243773ba0c50b3bb761f23bae075d3bafeb703b7e080e3bbea5a83b4e6a7f3b7beee13bdf95043b254cae3baa30183baccd3b3b8c3ca93b7aaa103b6ee32d3b9d236a3b7034bb3c05bae53b5863b93ba2060d3b57433d3bacf39c3bb8170c3bac7cbb3b7b359d3b8df93b3bce8d123b9ed5df3bc7daf53b9897ad3b9113d33bd464ef3ba083cc3bc9baf13b81642c3baeb6173b88f2fd3b9de4d23b8e42933b7a2fc03bb0684b3b68cdc13b98e48f3b8f20563b72b8f63ba7a5a33b98f7f93ba316013b7b2c9e3bc3e2a03b8fd7083ba55fef3b9fbdf13b9a480d3bac42fc3b9ed3a53b97b5bc3b8fef343baaa8743b9268523b9f349a3b98e0aa3b8d3c593ba0c00c3ba1ef563b9da5b03b9635cb3b997c483b9c4d763b97d23f3baf2fc83b8db9ca3b9b806b3b91e3843ba3d71a3b99499d3b959b473b9d752e3b91a2b53b9e07593b9752e13ba0156b3b9862e23b996b0d3b9a772e3b9c95c73b9e1b903b9ae8733b98bfe53b9d97563b9a6e663b9d61943b992f053b9b2f433b9862583b9e11fe3b99a6153b9af1523b99a9633b9aade83b9a82de3b9b61643b9b7a113b9879173b9b62c83b9b53753b9ac59f3b9a9efc3b9a14eb3b9affc93b9aa8b63b9b47ae3b9aa59b3b9aae923b9ad9f93b9aaa333b9b0a3c3b9ad1073b9ac5383b9ad1373b9ad29c3b9acd0a3b9ac8573b9acbd73b9ac8823b9aca913b9aca0d3b9ac9c93b9ac9f0,
  0x3b9ac9fe3b9aca0c3b9aca203b9acb063b9acb9e3b9ac98e3b9ac8b63b9ac6c93b9ad0033b9acdc23b9ac87c3b9ab5bb3b9ae5833b9ab2913b9ac4523b9abcf33b9b09373b9a86483b9a60893b9b2a153b9b0e233b9a8bed3b9a9d563b9a8e4b3b9a85863b9af52c3b9bf37a3b99dce73b9afc993b9be3c73b9971ea3b9b79043b9b52953b9c27bd3b9920853b9c1e9d3b9a26103b9b86083b9832703b99415d3b9c1b133b9cd0123b94a5bc3b9abded3b9d2df63b98dcf33b9821e03b9f8dcb3b991a0f3b9b53de3b9d07303b9fed1d3b9a5e0c3b9f699e3b95d0f13b924d3d3bacbea03b9f75763b955efc3b8bb0023b9fef7e3b9ee5ed3b9b08113b9d0ce43b95e0e13b9b52e73b99a3503b9cab5a3bae12953b8af5273b8f9f833b9ded413bae6f2f3b8ee9353b85ac3e3b95b21c3b99c94a3b942f4e3b8d61b43b8c543a3b99390a3bb3ec483b9020263b893eca3baa94a53bb95e0b3b990bfe3ba6698c3bd9fa603b83ed793b978cba3bb58c783ba6b6343bacbb7f3b85c6003b9176233b9a44e43b9ea3973b78ef663b8ae1943bc0267b3b4c5ff23b8d2ed83bb7d9053b9d545f3b95c6cd3b6c17583b6fb0263baf95403bda50643b628bff3b870fd83bb9b9d13ba0d3723b631e103bdbd20c3bc345cd3ba137573b94a1123bc59f653bc15e383bba90d73b7e07713bc9d4353b8c8be43bc1f6873b3b6b7f3bc469033b8cdcee3b55c5433b5c01cc3b97177e3baab8993b64ad8b3b7fee2c3b9d18e73bcd9efa3bb0e1d73b4b9eb03baecf3e3c3628d93ba23c1b3b6f24e53b804dac3bded2ca3b6f97553be8d22d3b65651a3b8eaa983b4184d33bda04613b9852dc3beda6d33b30ce053b6dd7023bd6fb5a3c0f0c183b7bf1133b8975bb3b8b39053bc9c51f3b8d16263b8b657b3b63a64e3bc906cd3b743dcc3b4d3dd33b9c2d4d3b806eb73b98302e3b5f8cc83bc7aab83b9383823bbea9c43b7160573bc68acf3bc1ccf33ba659633b975d583bccd80f3b9b1f8f3bca0b9c3b8c23cf3ba80e4c3b9cfe7c3ba3c25d3b724ebc3bddbb803bc3f5343b6b4d273b6e0d353b9ade943ba9f7093bb18b4d3b8903903b489d183ba9ac383b8fe5773b68bf8a3b8c664f3b9a9e063b7b80443b8318553bb22fe33b99e2e63ba1f6c83ba4a4d53b909bfa3bcc460b3bb827053b9f02173bb51c373bb401cd3b98a3353b9011843bb9c5333b9dac123b95b44c3b93eb6b3b8cba9a3b99c4833b9bf76e3b851d943b8dd3ec3bae1f9d3b99aedc3b871c843b9012203baa55233b94ebda3b99cf803b993e633b93bd553b9a438d3b9c19e23b9a92cb3b9bfe273b923c4d3b961abf3b9dac383bab54ed3b94bc6e3b9781e83ba095ff3b99e5c33ba1e93c3b9ed64d3b9aab253b9ac85b3ba0ba9c3b95e02a3b99e2e13ba01f183b9955093b93f72d3b9de0813b9a92fb3b995c353b9973ff3b99d2c63b99e5523b9bdd5c3b994c2b3b9b9bab3b9b0d7a3b9a92b73b99c9af3b9c07023b9ab2ac3b9a07763b9bcaae3b9aada23b9b28f23b9aba473b9a65253b9ab6b23b9b66423b9b21653b9a5feb3b9aaa593b9b0b093b9ab5533b9ac9113b9ac1b63b9ad6703b9aa9243b9ac3843b9ad22f3b9acdae3b9ac0043b9ac6ed3b9aca383b9acb673b9aca813b9aca143b9aca093b9aca01,
  0x3b9aca043b9aca4a3b9ac8cb3b9ac9783b9ac9c93b9acdee3b9ac5b23b9accce3b9acefc3b9ab82a3b9ad3823b9ace593b9ae98b3b9abdf43b9aa77f3b9ac82f3b9aee073b9b166b3b9a238b3b9b0f143b9ac61a3b9b5c693b9a30a63b9a98b43b9b77c93b9a3d733b9adc7d3b9a48223b9c56aa3b9a024b3b99aec13b9b556f3b9adb803b9b79563b983ac63b9c99d93b9d77173b9a04aa3b99fb013b98078d3ba126df3b99efad3b9c65253b96d69b3ba1327b3b99cc563b94eb323b9ac0983b9a79c33b9d2c843b931c023b9ce8593b980aab3b97021f3b9512783b9b2a263ba617d93b90752d3b9a2c923ba29c2d3ba192993b9e07813b8887423ba38fe93ba0a2953bb69d8f3b8400273b917c0e3ba465543b95b7123b9fd7963b94d0f13bb0801e3b87554e3ba1a0a03b9c73823ba658ae3b9ab0c53b858c1f3bb339ae3bade9343b94f5163b7e12dd3b9553f73ba222fc3b86177c3bab367d3b72eac23ba5c9c43b94cdaa3b89e4c13b89f6793ba980253bb778343b5f1ed13bdab8f03bad1a1a3ba827463b6803fc3b99ddbf3bdeb00d3b952c3d3bae8c5c3b66f7603bb29ebf3b85642a3ba11a963bb44fa43b7ff9493b9ee2f23b8d1f003bb649ab3bb13c423b7c82383b9fd9b03b695f943bef95933b8d30d83b9121353b34f2ae3bf99ef43b8fe4423b4d6dc63bad73ba3bc3ca653ba7e20c3b504d433becddcb3b8acc733bae51a83bb5e6113b7d66113be2cb303b76afb93b9b0b763b7c97253b87e6d43bb6ae253b4a4de93bbb260d3b36bc413bd224fe3b61cd5c3b98b29c3bd6de4f3ba9c2ad3b5b63263b9bea173c46a2903ba7b90d3b4949e03bb4fad33bea97b03ba44e213b6317fe3bce07e23b324eb83bdab1b93b67717d3b92ba9f3b8744be3b9e54bf3b8b9e7f3b5ec02c3bf7aada3b87fd243b9c35453bb1011e3b8510093bedb2ef3b4791623b9f01013bd4ebea3bbc9d8c3b2fe4453b7c3d8f3c1c98223b3f3f283b77c0df3b9962f33bdbf7e83b78f4eb3ba913373b6970753ba1f69e3bd2771b3b73c4363b8f946e3b9eca493bb72c083b7961d93b91d1493bbaa3d83b7465863ba790b53b8eba033bea8a243bb7d2913b49c5963babef0f3bc933773bdc7e903b54b3b53bc1bcbc3ba970833b81f77a3b8e59ab3b94df5c3ba073a33b7846fa3b977d903b8282b13bab98733b9382f83b6e66c23b8fa6e43bb710a43bb24eca3b823c343b99c43d3ba4ced13ba203aa3b9ee1e83b89d1553bb7cc433b94898a3b986d863b9e96da3ba72d0f3b8c53ea3b857c333bbc99643b9d16e83ba2b7dc3b89a6fa3b9adbb93ba41c363ba4ad833b96fcb23b91cada3ba457d43b9abb4b3b98367a3b963da53b96f1293b9c00243b9552d13b9b8d473b9c9da93b98ddc43b938dd43b9aacb33ba1fa323b94e8773b9d72a13b99214e3ba08edb3b9742173b9b671e3b993f0d3b9d62293b9c8f1e3b98e62f3b9b28813b9b06ae3b9b139b3b9a961a3b9a48993b9bee323b9a85363b9b0d383b9a24ab3b9ba5113b9ac2b23b99f65e3b9b46633b9af45f3b9ae32c3b9a27233b9b21f73b9ab95e3b9ad1403b9ab2a73b9ab45d3b9ae58f3b9aca913b9ad0b73b9abc163b9ad0d33b9ac9643b9ac8463b9ace333b9ac9153b9ac9d33b9ac9023b9aca2a3b9aca0d,
  0x3b9aca053b9aca1f3b9ac9823b9aca323b9ac9ca3b9acd513b9ac6343b9ac78d3b9ace7b3b9ac2663b9ac8263b9ac6fa3b9ad0183b9ad1e73b9aae633b9ae1183b9af9683b9ab1453b9a557a3b9b0ac13b9b68bb3b9a9de23b9a89163b9aaf253b9a899a3b9af12b3b9b64143b99bd8b3b9b9e0b3b9a828d3b9ab0e23b9a916a3b9b47053b99c1e53b9a212e3b9c3a1a3b9c12ec3b9997b33b991c8b3b97494a3b9f90433b99f11f3b996b193b9a4b6b3b9d3ccb3b99dbb03b9a0cb13b9def7f3b9b35cc3b9a9d2b3b9e8a3b3ba0104a3b9cd7133b996f703b950e443b99df753ba27db83b9fa5013b915bbc3b92427e3b9a622d3b9aacd03b92fc653b9b8c833b90710b3ba35c5a3b967b643b9ef0963b9a31bd3b94b42b3b94824a3baaa4383baef31e3b9345243b8f25343ba33cfe3b9883c03baaeb753b8e4d633b93f5913ba8128f3baf485c3b8d2b903b8914cb3ba20ef53ba25eb63ba14f6b3b9d784c3ba0b5bf3b92dd2f3b8a99993b8b3adc3ba762083b94a6bc3b81be3e3ba1413f3b9b3e583b8d4bb13b843c003b9404a43bbd8bed3ba284a83ba62c0a3b8fe7463bc9e6f63babb9e43b873c303ba2d5c63bb344733bbc3fd03b94166c3b7996413ba95f253b81ebdd3b79403b3b8caf853bcdedff3b772a0a3b7153ed3b87ade43bb15afc3b8b47cb3ba447f93b7356d73bb979013bacb43d3b7e096a3b8fccc93ba520523b80e92e3bb0a5323bb0ad133bc83d8d3b74f3463b8922273bb7766f3bf9bd3e3bccf78b3b44dc1a3bc8d52f3bd85e5c3bcb9a923b67206b3b7835bb3b84849a3bcc9c083b72ece03b8d5b7e3b2cc5873b6ef5033b75f28b3bd7f3dd3b77a5bc3b73b9853b4cab5c3bcf82be3bc9bd203bcd71303b3c098d3bd2cec53be871f43bb710823b90329a3b7edbe43bbbd1093bbb01433bab47423b9a76e63b9f82f73b7f4e633b89c3e23bb44d513bc42f143b6cd1f33ba34edd3b8da3583bb998843b82a8c63b7aa1013b7943c93bc8229c3b8673af3b94a39a3b750a513b9c57dc3b7bec2e3b96bbdd3bba01483bb69e883b91d5d83b8576d83baf3a893bc34d083b8a33e03ba8fa8c3ba08e953bb476573ba1a1063b7d5b3d3b87dc113ba3174e3b9e9fde3b880d273b9e168f3b9b0f233b8c62583b9a02f63b94b4333b97ba983ba7d1f83ba2086d3ba0842d3ba9ca263b859c2f3b8b38c53bb20d4a3ba2f6fe3b941d7f3b9304763ba07f883b9484553ba61ad73b8d4f5a3b8f61e43bad86a23ba8ba2e3b9600743b9677583b97b32a3b9e3fc13b9d34783ba222ae3b91f67b3b9cf2ec3b95af153b9a26f93b9afaa13b94c5463b91bdcf3b9d35a93ba237f83b9976063b961d003b9766673b9a61e73b9ff9013b9f8b713b9872973b9a8ace3b9e9d733b9958493b9a51fb3b9d9b563b9a62cc3b99f3aa3b9b03103b9e6d433b98f7303b99e8b53b98e24d3b9c89903b9d02a63b99be853b99fd823b9ae3c93b9a99103b9ae56e3b9a61793b9addde3b9a02943b9b3b653b9a7df83b9aa4113b9a9b2e3b9a56c53b9a9cc83b9b5e353b9afdc63b9a6fca3b9aa2eb3b9af8303b9af8513b9ab8043b9ad07f3b9ad6843b9acea23b9aca7c3b9ac5933b9ad06f3b9ac81f3b9ac7b73b9accf63b9ac96d3b9aca6c3b9ac9733b9aca143b9aca00,
  0x3b9ac9f83b9aca313b9ac9e53b9aca1a3b9ac76e3b9aced63b9acc1c3b9aca2e3b9acf1f3b9abacb3b9ad6a43b9ac59a3b9ada6c3b9abb1f3b9ad2503b9ab7cd3b9ab63f3b9ad5a83b9ac7d83b9a924d3b9acb8b3b9ad98a3b9b18223b9a95e43b9ac8173b9a1de73b9bb7bc3b9aa6d03b9b445f3b9a48223b9b66743b9a9b873b99fd4e3b9c0d723b9918913b9c318a3b9afa353b9bf3853b99cac93b9947103b9b82b53b9a60eb3b9dd48c3b9a77a53b98d8903b9b73ba3b98cd1d3b9b3abb3b96789e3b9d124d3b99ee433b9a79013b99b5eb3b95b0ae3b9cb16b3b9906563b9fba993b98631b3ba323283b987e043ba14a413b9e20bf3b9864b33b9a83153ba1a6fe3ba7de243b967c163b9a0ef43b90e44a3b9333e93ba34fe33b96a4a33b9ac7113b90cb5e3b97657c3b9596823b8eadb43ba6b28e3b83900c3ba947053b9665eb3ba77a813b8d0c4c3b916b193b9a55dd3b9c4a073bb8608d3b9479823b9c53313b9d88033ba4df3e3b9e14a63bb8ad3a3b97088d3b946be63bbedc763bb2c4da3b8b05ca3b8d7bbe3b79001c3bab32ec3ba706d53bb1c23d3b3c82833b91342e3b7f6a373b9b81543bab67093b69fe753b8f95eb3b95a0b03bcfc1373b87f1a53b96fc7c3b9da60e3bb0b95e3bdc8d693bb02d6e3b7fac8a3b9c046c3bafa0c13bbeb9363b90d8603ba880093b76f3b53bc2d15a3b948f193ba512593b5c3e563ba970373bb2f06e3b97ea213ba2102d3b58ebfa3b9522fb3b8818823b9af26f3b8efbb13b7bd08a3ba3e7e03b5a8f6f3baca98a3b98798a3b99f9693ba9ec313bac69c73bc059f33b98343f3bc5f5793ba1805c3bc9f7293bad57533bab01393ba8870c3ba3952c3ba4be4e3b702c4a3ba876623b7925053b983ee83b9aa0263b81b5b23b997bb93b55a78e3b99faa93b97ec0d3bba82703b9843303b5dddbd3ba75aa63b8b8b5d3bc275eb3b6f83a23ba85c513b98c5f93bb2ce713ba4b9a63b9e9a963b7dbbae3baa88283bde536d3bb32ca53b9a055f3b98e1b53b8fedc03bcc96143ba398373b932e6f3b6e34c53bb295cb3ba654a13b81179b3b8ff8803b41137f3bba9c113b9c899d3bae95003b73da163b909f243b830bcd3baad2383bb9df0b3b972f153b8d75a53bb62f313b9c94cf3ba278503b93edb03ba027a43b943fc33bb667be3b9c441a3b9ac4033b9124d63b9438963ba476cd3b9996d43bacda793b8963693ba716273b9148bd3b9b71543b9906b23b9026283b9e268c3b9681ea3ba42a453b909d733b9109923b987c573b94028a3ba2a76d3ba0653d3b9b880a3b941a063b9a8bb03ba2f0d13b97408b3ba157443b9a7ce23b9f1e223b9a863b3b9dea763b963a923b9b5b1d3b9ce3923b9918ad3b9dfa063b98249b3b9be50d3b979d8e3b9cad0d3b97f8bd3b9b0dd93b9cad103b998d813b9b964e3b9958e43b9883533b9bc1d53b9ac8a03b9bf4943b9881bc3b9c3cb83b9a0e283b9a92f83b9b31073b9a954d3b9b82ee3b9ac26c3b9bb7ec3b9a58213b9afe973b9ac1ce3b9b226a3b9ae5f43b9af1ac3b9a8e103b9ac3243b9ae1823b9aacc43b9ab75e3b9ac6d33b9ab3393b9ad4a43b9ac0233b9aceaa3b9ab9d43b9ace133b9ac7653b9acaa83b9acf223b9ac72f3b9aca3d3b9ac9d63b9aca3c3b9ac9fc,
  0x3b9aca083b9ac9f13b9ac99d3b9ac9cb3b9ac9503b9ac9da3b9acae53b9ac80c3b9ac6023b9ac4df3b9ad3583b9ac6be3b9abe713b9ad23b3b9ad65a3b9ae8613b9ac5ae3b9abfd63b9aad9b3b9ad5653b9b2a763b9aeef43b9a89343b9a9b9d3b9a8c4d3b9b45273b9aa2ba3b9abacc3b9a86fd3b9ac48d3b9b29f83b9b5d963b99e6423b99cecf3b9b703a3b9cd5683b99f8a03b9a7fae3b9a715a3b99e7393b9b37983b9b43f73b9a650f3b9a04073b9a737f3b9c5ecb3b999c363b9a47273b9a1dd03b9b0ca63b9e086b3b9d7a723b9b8ea13b9644ff3b9a74f03b9edb443b9b16be3b9b59b03b98e7403b99e5763b97d7523b968c2f3b9d97d03b9756a03b9452fe3b9b82f53ba24a423b974cd03b945e393b9b908e3b9d31103b9da8253ba63df13b98930a3b9a08233ba213373b9ca9f73b9779443b9de2393ba4b7583b9fff823b97a6cc3b9d1d153b952fd53b96c0d43b9c3ad03ba038123ba0ffe43b82e9903b9cd2473b9865f13b9012003b81d2c53b9c0c483ba30b223b9343aa3b8ad1ec3b94d9b03b902d023badb78b3ba0ffe03ba12bc23b9a3ae03bb9113e3baefcfa3b98b28d3b9dbfa73baab01e3b9f34333bad44e63bb780243b7e16823b72a38c3b9894083bb1f5ca3b8bbf193b89d8b03b8ca84c3b94c2953b9fdc303b822daa3b9c29b13bb04a003b9060fc3ba40b803bac9dd33b957a4a3b87b1e43ba2ad263b957a7d3ba045233bc08e153b739e643b81e7fc3baf26ae3b9ba7893b8a31303bafd65a3bb31c473b7df0c73bad65613ba976483b9e76703b7c469b3ba649043bb50e7f3bbaa5b23b7a30013b6ede393b89e0013bc64fba3b94f1043b9e3ae33b8429033b98e8293b8edcb13bbb03513b8179603ba200a53ba9ea873b97b3393b99a4a33bb56e983b7d156a3b7242153bcc9f343ba7e0e93b84cb423badf1463b965ea73b8a99033ba537ee3ba7fc533b9e7d4d3bb09e623ba2ffaa3b7474913bb010813b92624d3b871ed33b9a2d8f3b93c9863b9786543b9b83ed3b7b13173b73d2753bac5edb3bb003d83b8ebd493ba854153b9d9ae13b9003223baeb76f3bb784e93b9368243ba742263ba8b58b3ba80ab33b9df8fa3b9762283b8b80da3b9654183baa51653b9d2b633b8b85503b9466af3b90badb3b9db6c53b8bb1543b9bd4ee3ba204bf3b9d2d7f3b9535363b8ea7f73b9e9eda3b9931be3b9b02473b9fed733b9a3b063b973abe3b9c5b113b9d17093b9684253b9a56663ba1f0263b9cbce03ba029f73b9c58c93b94bd093b9a9dfe3ba222da3b9c99b43b98fb283b9a05743b9ca2ed3b9bb7293b9704353b9906593b99d82b3b9c6ac03b9ab0343b9d2e303b989ec43b9653dc3b9b35c53b9bc2973b9ca99e3b9b32263b98e5ff3b9986203b9aba323b9c15633b9a0b393b9a20d63b9ab7883b9b67353b9bff093b9a2cd63b9ab9ff3b9a86fa3b9a999f3b9c847d3b9bcc733b9a2f8f3b99d9123b9b5c6c3b9b13103b9ab7cc3b9a8d903b9a96193b9a88ad3b9b337c3b9a5b183b9a741f3b9a99d13b9ae8f83b9ae9ba3b9ae1fe3b9aaf253b9ab3933b9ace203b9af31c3b9ad5a83b9ad6393b9abf7f3b9acfb03b9ad9c23b9ac4e23b9ac7c23b9aca133b9acba83b9ac9503b9ac9ea3b9ac9b23b9ac99f3b9ac9e93b9aca04,
  0x3b9aca033b9aca043b9aca2b3b9aca3a3b9ac9963b9acad93b9acc853b9acabc3b9ac8243b9aca813b9acd1a3b9ac3fb3b9ac7cb3b9acbbe3b9ac03f3b9add6c3b9aa8403b9acc3b3b9ab9813b9ae9e83b9a778e3b9b0d163b9af62c3b9ada3e3b9a80f93b9ab2713b9ad7313b9b4a763b9a9e8a3b9a9f863b9aee283b9a8cf23b99e9243b9b39a13b9ac8bc3b9a42893b9a7e093b9abf0d3b9b439f3b9ab8123b9ac49f3b9980963b9d7b6b3b9b557a3b9b310b3b9b74613b9c02483b9abde13b98a4e43b9d11903b9c898a3b9aeb803b9788bc3b9984903b9b78573b99af6e3b978aa13b9ad0c33b9ba72b3b9c584e3b9702113b9ae64e3b98a93a3b9d349e3b9d32e83b9e51b33b9a37ed3b9a680a3b98742b3b9bde4c3ba39b803b9649433b9828fe3b97a1793ba88b8b3b93f0eb3b95e3c33b95c3dd3b9e6e7c3b9b6fe53b9c71353b995f513b9894d23b8fc6e83b9cc8f93b96977b3ba5e0ff3b9b18de3b94d72a3b9a152e3b9873e13ba68a473b9785fa3ba58f213b97a4533bac9e643b90c5133ba3a9243b959f973ba306163b8594513bb30e573b9911293b8bfd953b86cfd23ba27f553b9869ba3b9fce953b8c44643b9ef20f3b98654a3bb629103b9008343b9057ac3ba2a2f83ba3a7d63bb2a2733b8e514d3b9ae3fc3b82fd173b930f753b9487c33ba3dca83b90b9953b82af373b89d45b3ba828853b86e6683b9e50313bab7f8f3baa9e6b3b9630913bb2eb7d3ba67c8c3bb374193ba1cf083baeb55a3b94104c3bbc31c63bad88973b88eb4c3b8672693b923d383ba8500a3b8db43e3b7f6ff63b9c96fa3b8044fe3b8e50533b80370c3b9a717e3b86193f3b93ff553bab6c173b95fa103b884da13b8df5513ba88f573bb2f8ba3bad019d3ba72a323b91b5733bac66713bb52ac63ba969c43b8c5b2c3bbcb0753ba143903b98b42f3b87d4583bad142a3b955e4b3b793bf43b85bc5c3baf705e3b9838ec3b8a84763b7fb07a3ba0a14a3b8154333bb8250c3ba20d443b9f3ebc3b9a4be43b97fea63ba1e5703ba66f7d3bada92b3b82b5503ba4a40c3ba623813ba384f83b7c561b3b8ba91b3b9e32983bb7ed123b80d5763b914c0e3b9e67443ba6829b3b7f7bf93bb21c093b98d6b63b9c4c3d3b95b5023baee9423b944a823b9b41063b9537cd3b93ce313bab19823b9e77ac3b95ff183b9009f73b9dd9643b97735c3b9b861f3b9cc2dc3b9fa1de3b9c56653b940ae33b92cb193bab858c3b9944c93b95a94f3b994ab43ba6c8b43b9661553b97518d3b9ccc983b989e8b3b9c25e03b9b3fe23b9c68343b96e8a93b9bbd0e3b9771673b9a16533b9b1ddf3b9b32863b9876bf3b9aa2df3b9bebbc3b997ef53b98ccaf3b9ad0b43b9c99473b9e091c3b98a00c3b9ac3303b9cee003b9ad58e3b9a2e433b9c45af3b9d69aa3b98b24a3b9b861b3b9a451e3b9a8af43b9b445c3b9aa1953b99fdc83b9a728f3b9b14ba3b9a1bbc3b9add9c3b9a915d3b9a896d3b9ad1c53b9b19c63b9ae7f43b9afc7d3b9a66993b9ad0833b9b203f3b9b08233b9a7a223b9afba13b9ab82f3b9acb3f3b9ab08e3b9ad8e43b9ab8e93b9ac95c3b9ac9c63b9ac1b23b9aca793b9ac6103b9ac8ba3b9acb523b9acbc13b9aca6a3b9ac9b23b9aca133b9aca343b9aca193b9aca04,
  0x3b9ac9ff3b9ac9e43b9ac9ed3b9aca023b9aca3c3b9ac8813b9acb9f3b9acba33b9ac6913b9acebc3b9aca613b9ac83d3b9ac9b73b9ad61d3b9ad3103b9ac5943b9ac4703b9aba003b9ae4433b9abc803b9abb323b9aac2e3b9ad4a03b9aa3463b9ac0b03b9adb153b9a72ae3b9ade373b9ab0903b9b2b4f3b9b12853b9afecf3b9ab3c23b9ab0e53b9c04a83b9b1bc83b9adc243b9b69d43b9ad3af3b9aff3e3b9952903b9bc36d3b9a28d93b9a73a53b98ca7d3b9a006f3b99dce83b9988553b9ac98b3b98fe5b3b9a49b53b9a1c933b9c612b3b9b94ae3b9b882a3b9ada4e3b9b88c13b9eabb93b9cb5ee3b9cb2af3b9b25313b99e7d93ba0ad9c3b9960f93b99dbe63b96d6403ba1aaea3b97cd2b3b98250e3b9861303b95884e3b9d409e3b9ac3643b9b40dd3b9330d03b97e1e43b9cfc1d3b9a1f873b9f9a793b94f7673b9b42a03b972fcf3ba2bede3b9edc473b999c363b98770f3b9aac533ba3cd423b9c6fe63b9925fb3ba029ab3b9886d03b9659273b962dac3bb16d663b8b2d763b9d4bd93b9216c13ba0368b3b9aff9d3b9cf2843b9936dd3b927f7b3bac84443b8fde3b3b964fae3b9a41833b964da73ba1ec363b92cb583b95074b3b913a373b8de1c93b9db94b3b99c9533ba8c17c3b79513d3baaa0833ba4dad43bb346f33b8c710d3badb5333ba985763badb7f23baa71123ba6e0873bab9eff3b8b2e853b9ba3ab3b9b48543b96fc873ba2fe153b7567dd3b8337b73b77913e3b966b033b8ec4da3b7fe7693b9ccd8f3b7405f33ba3a6c03b9696de3babb0ce3b99893a3b9dca033bba2ead3bbd0aa33bae4fd73b9079343bb57dcc3bc1729e3ba9fbe63b9c3c733ba2e22c3ba7946c3b910c143ba6eee73b784e983b906aec3b9034c83b947cff3b925d933b75dd1f3b8b97093b7280883ba7187b3b9e05b63b8d2b4b3b9830343b9204403bacbbf53b9a79333ba51f8b3bb1e7d63ba96e623bad3c683b892eb83bb7fb0c3ba664cb3ba133c33b87b55a3baa80ef3b9261223b9e10ad3b9892423b8c04ba3b8d210e3b9733eb3b9d9fd23b9982883b9c1fb63b9455d03b8a98313bb011fa3b9436c93b9e1f863b9acfe83b9c0c363ba406da3b923e643b9b58b03b9145ed3ba9c8b93b944e923b98468b3b9e70903b9502ac3b9895d13b9e14ed3ba1796c3b99d6953b997a0e3b9aa1a03b9f20583ba21f333b9a09703b9a8cf73b94f0d33b9efc9a3b9e474e3b9d8dce3b94b4c23b93750b3b9b3c663b997a603b9f11163b9610d43b9463063b9a7e583b99c2273b9f7b8c3b9636193b9c3e463b9854053ba058ea3b9c19783b9a7d4f3b9ba0963b9cacc63b9da4743b9d88463b99c79e3b9a37703b9c83d63b9cf6453b98c54e3b9a56ed3b99e9a73b9a21ab3b9a27f93b9aa1013b9925683b98ea233b9af33d3b99cc103b9bcc443b99a7503b9ab0403b9a73cc3b9b93b03b9b0c0c3b9ac4f63b9bd1a23b9acc2d3b9ae33b3b9b10cc3b9aea013b9b27713b9af2e73b9ab4213b9a86323b9af6323b9ac9bd3b9a78883b9af5d63b9aaab03b9aa63a3b9ac2713b9ae96e3b9aaa2e3b9ad35c3b9abec53b9acce03b9ad85f3b9acdaf3b9ac6513b9aca8b3b9ace593b9ac6b33b9acc823b9acaf53b9ac86a3b9aca783b9ac9db3b9ac9d63b9ac9fa3b9ac9fc,
  0x3b9aca023b9ac9ff3b9ac9fe3b9aca053b9aca213b9ac91d3b9ac9393b9ac9e83b9ac9073b9ac9613b9ac2f73b9ac7e13b9ac96c3b9ac1863b9ad3873b9ac0433b9acb2a3b9ad2d03b9ae10f3b9abbed3b9adf083b9aedec3b9ae0dc3b9ad2db3b9b36dd3b9a93c73b9ab0c43b9b16693b9ae6263b9a9f173b9a752c3b9a998e3b9a99703b9a846e3b9a5e723b99f14e3b9a6c8a3b9a63323b9aa4163b9b82b43b999aa73b9afe693b9b0a7c3b9bc0623b9c06ad3b9c33393b9b4f203b9ab9073b9d271a3b9c94883b9a801e3b9aeb3b3b9b9c1c3b99ce533b9afb963b9a6d703b98f4d93b95da553b9b1d393b9af6563b986ef63b97963f3b98c87c3b99eb5d3b9dc7553b98d6963b99dbae3b9a9cc43b9cef8a3b9fd1fd3b9c17443b9a93db3b9646e53ba432ef3b9be6733b9d2f603b9adfe63b980e733b99ba343ba47bec3b98a48b3b96545b3b970f173ba2af813b9735c93b9b7b753b980e443b997c833b99c5cd3b9918ac3b9be4163b98ecff3b9867bd3b9a2a883b9e343c3b8ed9913b9ec9463b95fe8c3ba046e33b93098f3b9d8ebc3b935dcd3b9bcdc53b9bd8423b9c24693b95c2383ba450433b97c4a53baab76c3b94ec763ba3be183ba4ab903b9ff9fa3b9ed1493ba7dac33ba09f8a3b926e5c3ba2bacb3b9baa553b8ab7d93b97ce4d3b970e303b835f3c3b995e3f3b9197fe3b81e0873b8bec4d3b9679e43b9c9edf3ba440f33b8f28263b966fff3ba6874f3bbb644b3ba1d03c3bac93433b9dd29f3ba1ab563bc15e383badbd7a3b8f7fc83b9304d33b97672d3ba759013b99dd413b8bbc7d3b73e2183b8c3e113ba27a2c3b92bec33b75f12d3b8676303b9d539b3ba3d1943b99f94c3b931c763b951c653ba2cc833bbb40fc3ba85cd63b9c64fe3ba59b323b9f202f3bbbec0d3ba8ff9e3b8fd2633b9563083ba43a9f3ba0406f3b9a44893b910a513b84e0773b8adb2c3ba469813b86ae3f3b96e1a73b9646263b8c0b233b93c62e3ba5910d3b95742c3b9ca5863b9f295f3ba0bafd3ba2cacc3ba3576f3b9d545c3b96c68f3ba960393b987e9d3ba163a23b9acbfc3b96cd6a3b97c7d13b9ea2363b91dbc13b9d3b9f3b912aa93ba30ebb3b96fe0e3b9e5e903b914b8f3b9d96783b9d79d83b9e78a33b9c84623b99b00b3b99e6563b9ee0e63b98a2ce3b97984e3b9cd2883b9629fd3b9f330b3b967f563b96709f3b964f9d3b9ff52a3b97e1873b9b66803b984d563b9ac3893b9ccbc23ba403aa3b953ece3b9b07393b9dd86b3b9f2cea3b9dc66f3b9b5fa83b9949fb3b99d1d83b9d98f43b9ab56a3b99afbf3b984bdf3b9869d43b9a4ec93b9b9cfa3b9702e93b9929f33b996b983b9b307c3b9a6fc73b9b19973b99f1403b9adfc43b9c674b3b9bfdb03b9abbb03b9bf28b3b9b97fd3b9b72993b9bd3f93b9b8b3d3b9abdd53b99f6723b9b831e3b9b08313b9a82de3b9a5aa53b9a1e263b9a8e0e3b9a78c83b9abb263b9a83363b9a5cc43b9a950c3b9adbdc3b9aec613b9ac08a3b9a8ff63b9b02a23b9ad48f3b9af5303b9ae0b93b9aceb33b9ac5a83b9ae4933b9ad5a13b9ac89d3b9ac75f3b9ad4993b9ac0113b9acb3a3b9acb493b9ac4173b9ac91d3b9ac9593b9acaf83b9ac9063b9ac9443b9aca473b9aca0a3b9ac9fa3b9aca013b9aca02,
  0x3b9ac9fb3b9ac9ec3b9aca303b9ac9dd3b9aca653b9ac9bc3b9acb143b9acab43b9aca823b9ad0dd3b9ac8113b9ad0983b9ac6933b9acf073b9ad4ae3b9ac80e3b9ac1cc3b9ac0783b9ad3d23b9ab8463b9ac09c3b9aa01f3b9ab00a3b9ac6993b9aac1a3b9abf953b9ab1ee3b9aab263b9a7bcf3b9b29db3b9b14ff3b9a8a263b9b41593b9aa4643b9bdb303b9a7fea3b9b74393b9aa2c53b9bb1203b9b33953b9a602b3b9afb263b9a5ec53b9a76bf3b9a43d03b99a9493b9b0ff53b98f8dd3b9ae5323b9923e33b9aa8a33b9951163b9a70223b9cc2493b9b23403b9b96383b990e393b9ea9c13b9b165f3b9ce3353b9a93243b9d41e43b9c41043b9bacc63b9a56f53b9765cb3b9c826b3b9b3d9d3b98f1b43b9b46873b97717c3b9a8fa03b955d903ba019583b9851bd3b98813f3b9bb9e03b9a206e3ba1e2713b945f443b9a90db3b985f613b9fdcb13b9c6b413b9952903b9e428a3b8f06b03b9d582b3b9c0bbf3b9cfbbf3b9882ac3b9b8f103b9485db3b9c87743ba7728f3b9328bd3b952c843ba1874e3ba5b5fd3ba0dd343b96a28e3b9d36b83b95798c3bacc9ad3b98ae493ba0272a3b9679e33b8c71433bac987f3b936d583b96f4153b803bed3ba3646d3b9302773b9ac40e3b94df433b8252633b93f8323ba7d9da3ba073673b9599383b9133203bad866b3b9e39273bad52c53b9905b23bac9f2a3b983ecc3bab47d63ba794923b9599e33b9c67013b92c0043ba8a71e3b8232cf3b9ed2503b8e18f63b915c293b928f133b9416113b99470b3b8a8c723b9e372e3ba8c1e73b8ebe093ba3f5073b9bce0f3bb622073b868e783bb415bb3b9d38b33ba104453b93e8703ba3b1cc3b9c3d4b3b9109483b9a8c1f3b902df93b93a8eb3b9711903b8ecd5f3b9cd8613b86a20d3baa7ef13b9184453b96687c3b976bce3baac1493ba511be3b910d423bb292d23b930ade3ba555993ba2a8be3bac23d53b8ef26f3b9633e23ba240573ba710003b9588963b8647c83b92eff53ba1e5ef3b91133c3ba3d1203b855d903b96c7283b92e0673baf00423b8b45a73b9993213ba2b4a73b97e1fd3ba99a0c3b9ca2a03b996aec3b94954f3ba509293ba70e5d3b9943b23b96b78e3b9200f23ba4690e3b98fb103b9253d53b9b1c093b977f163b97c1233b9b4c983b9edf3f3b8f749a3b9bccdc3b9d680b3b9cb86a3ba0f46d3b9b6a113b9b116a3b965c583ba42bf43b9aa1d83b9ca54e3b9a71743b996aca3b9e107a3b952e013b9bfa883b97ca403b9954823b985e3f3b9bf2873b9b7e123b95d9b83b9a20d43b9bd20b3b9b889a3b9c9f743b99e1993b9d1eca3b9a72893b9de93c3b99e6133b9b840f3b9af17e3b9d24ac3b9a6a843b99d6cd3b9b4e9e3b992c463b9aa6f53b9a08ad3b9b63403b9944693b9a75863b9a80693b9a42e73b9adfb93b9a266c3b9b45df3b9b6d693b9a3bd23b9b6b073b9aa0ce3b9b81653b9aa8a73b9b5a7f3b9a964b3b9b04943b9b47e93b9a7f5c3b9acdea3b9ac11b3b9acebc3b9ab0053b9ad7c03b9aac323b9ab1d43b9ab6523b9abe6b3b9ace2a3b9ac07f3b9abf603b9ac8df3b9acdd43b9acbdd3b9ac68f3b9ad0793b9ac4fa3b9ad0383b9aca393b9aca223b9aca7c3b9ac9d33b9aca723b9ac9bc3b9aca333b9ac9f23b9ac9fc,
  0x3b9ac9ff3b9aca003b9aca2a3b9aca043b9aca1c3b9ac9293b9ac9903b9ac9c33b9ac9c23b9ac8b33b9ac6b23b9ac9153b9ac38b3b9ac92f3b9acd873b9abe123b9ac5a53b9ad56c3b9adb8e3b9abf713b9ac0a33b9ad3d53b9ae4733b9aee073b9ad3c83b9ac3f53b9acd463b9af3a73b9ae3c63b9ac28a3b9a962b3b9abd363b9b06fa3b9aafee3b9ac0453b9a1efd3b9a798a3b9aa30c3b9b56c73b9ac8623b99fe793b9ac1b83b9ae9123b9b2c733b9b04af3b9aede13b9b79f83b9afdd13b9ba92c3b9b03883b9a84cb3b9ab1b83b9ac3853b9bacb73b9a01613b9ae1cc3b98b06f3b99d32a3b9a40233b9b69ae3b98af9a3b9a80eb3b9b1cc23b9c10d53b9a82673b99ede13b9bb5713b9c5e593b9c9d923b9dc7463b9b85ff3b99c8523b98a5c53b9d1fd73b9bc6d23b99e5383b9a20563b96bf703b9cf7c03b9752593b98fe1c3b975f383b9d1c363b9ca4823b99d0e53b9983f43b9cf99e3b9e78b53b99fa723b9a81e53ba138833b9db93d3b9c929b3b9c24223b99ce913b96bc523b9a79a13b9d5b943b9c86813b969b0e3b9059053b994e343b985aeb3b9962fe3b909f443b996d903b9dd4fb3b9c364a3b9562063b9355f63ba3103a3ba1fae43b9f62453b9ecb033ba07b413ba3e1c73b9b100e3ba39bab3ba366a73b9be6d03b9823753ba020423ba1178a3b92036d3b920a473b90261b3b98fc2f3b9b25fc3b92167b3b9001ac3b96e9553b9376fd3b910d303ba364e73ba2ecb13b9876293b954f3d3b9c4a923ba953db3ba351be3b975bd83b946a793babaa743b9daa913b93894c3b9979693b98c3e43b9859da3b9b47dd3b9ed3993b93b1543b9712cd3b999ff33b9d49b63ba86c4b3b97bddb3b9482943ba431013ba902433b9abffe3b91c7883b9e9e093b9e8a9b3ba199043b94e94f3b92e2bc3b95b7b63b9419fe3b926b643b9c73e53b9d35f63b8e9be33b9152293b98b67b3b9f34473b9a4ddd3b9e54973b9c9a9b3b9d86243ba235903b9cb12b3ba0de133ba0c0ab3b9b6d593ba000143ba30dbb3b9fc9903b91052b3b98b8c53b9c1b723b99caaa3b9b02b83b91195c3b97ff813b98f7da3b96c6863b917c3b3b998cea3b9ade363b9ce1ff3b9d72fd3b993e923b98b8cd3b9dd79c3b9f8e553b9f5bb23ba1a7223b9aa10f3b9c1c283b9f1a803b9aceb63b993f4d3b9b7d5f3b9a9a573b9b0ba83b96adb33b984df93b95adb33b9c21c23b961aea3b9911aa3b9a041f3b9b488f3b9c0b173b99f0933b9943063b9b7faa3b9e7aed3b9d00203b9c5e4c3b9c311d3b9a483c3b9aaa093b9cfd5f3b9b32343b9a51193b99f4723b9b2b3e3b99fadf3b9aa89f3b9885153b9a78603b9a7acc3b9b90ab3b9a19e33b9aafa93b9a5bef3b9abc6b3b9b74123b9aefc13b9b1ceb3b9b1f683b9ad07b3b9b1ea23b9b280c3b9ad4c63b99f1c33b9b10443b9b71423b9ab9233b9a77223b9a57f83b9aabdf3b9ac2ab3b9b0f963b9a9a593b9a97533b9ac5803b9ac2ee3b9ae1a43b9ad4bb3b9ab2403b9ac6383b9aeef53b9adf083b9acc1e3b9ac84a3b9ab9883b9ae07e3b9ad9cb3b9ac2c63b9abff03b9ad3a83b9ac73b3b9ac5fb3b9acad43b9ac6fb3b9ac9463b9acaba3b9ac9ad3b9ac9973b9ac9973b9ac9fc3b9aca073b9aca2f3b9ac9fc3b9ac9fe,
  0x3b9ac9fe3b9ac9f73b9aca003b9ac9da3b9aca4e3b9ac9693b9aca053b9aca8a3b9ac9c43b9acb1a3b9acbfd3b9accf53b9ac6653b9acf193b9acbd73b9ac9893b9ad2a23b9ac49d3b9ad41e3b9ac4c93b9ad1ae3b9ab7093b9acb853b9ad0253b9ab7433b9aeb0c3b9aa4ff3b9ac1fb3b9aad4a3b9ad11d3b9abb4f3b9ae5223b9ac84f3b9a8e803b9afbda3b9ae68c3b9a7f7e3b9ae3023b9ad41e3b9b31e13b9a6af43b9b4f2c3b9a196c3b9b17d73b9a3dfd3b9aee0f3b9afbfb3b9ac9933b9af5dd3b99d9253b9b2cb83b9a81b13b9b57d63b9b7a363b9b310e3b9b72fe3b9a9ed43b9b8b613b9afc213b9b31e33b9b49253b99a60c3b9d34d13b994c2f3b991aec3b9806993b9be6b33b98ecff3b99e0d73b9acb2d3b9825ef3b9b4de63b9907c93b9bc5cd3b9a64433b9dc38d3b9b46c53b9df5e03b9e31e73b992f283b9c60693b9c36823b9d47e63b9ec88a3b98e8373b9aba583b9641e73b9c4a323b94e5cf3b9c6a0e3b9a42963b94f8033b9910693b9762333b9ddee43b94c7d73b99a13a3b9a66bf3ba12a9e3b9d8bae3b9963ab3b9bfc743b9985553ba2c20e3b9fa72d3b9f2e623b9aae513b9c7f403b9d78da3b9a9e823b9e57913b92eb013b9ac66d3b9e452f3b9614413b98b3c23b89ff993b9ba60d3b961a293ba1d4893b8e47563b97b1ba3b9d9b1f3b968e2b3ba0cbd03b9b429d3b9de5853b9f3e6c3ba313633b9c74853b9f0a873ba0b6b13b976c623ba072923b9e54613b99a6e23b9af8743b9619d33b993db43b9309e33ba21e243b8e60ca3ba6e26b3b914c563b982d103b9a336c3b9dbed03b9e3ea13b9846aa3b9bb95e3b9bf2ae3b9b068e3b9b29533b8eacb13ba645963b9169983b9ea3fc3b92d99e3b9bade63b9616d13b9c2b933b982be73b9d27233ba25f873b98d0eb3b9df8863b9da3623b9f07353ba02f0a3b9d1a403b9fc1393b9a668d3ba15a103b9564ce3b9ad6c13b9ab7413b8fe0273ba149273b96cfb83b9db4673b88761f3b98087c3b996f473b9f4d723b9969773b93381e3b9bdb1d3b9cb3073b9e9da53b9aec973b99be1c3ba07b973b9f55703ba1e2293b9b41483b9cc6b73b9771723b9ea18c3ba0bd4d3b9a34013b9abaca3b932d243b9d1e693b9837ca3b9759583b931def3b9bcd173b9c93f53b933ebf3b9c49de3b9641ff3b9a16eb3b9afb513b9eb2613b9cbc733b9d7bcd3b9bea813b996ed23b9ff2803b9dfe8c3b9a54af3b9e14303b9ae9833b9bc3b73b9957b83b9af6ac3b97a56e3b9b8e053b9950093b98b2f23b9c60103b97f3963b9883733b9979d53b9d14163b99699b3b9b37f83b9b4f5e3b9abd813b9b7af13b9a60593b9b55553b9ba9ba3b9b9b733b9ae1de3b9aa5ba3b9b61d83b9a009c3b9b1cf33b9acea73b9ae2783b9b011e3b9a4f513b9affcd3b9a428e3b9b37ea3b9a22923b9b48d13b9adcc53b9abac63b9a81363b9ae09d3b9af6863b9a9a7c3b9ac2ea3b9ad9a73b9add833b9ad5bc3b9aa6543b9ac9873b9ab1483b9ae6bc3b9ac4e73b9acedb3b9ac70a3b9ab7a73b9ad16f3b9ac3793b9ad9303b9abff63b9ace153b9ac9183b9ace6a3b9acd013b9ac6173b9acc9a3b9acb423b9acb233b9ac9e93b9aca303b9aca0b3b9ac97a3b9aca333b9ac9de3b9aca073b9ac9f43b9ac9fe,
  0x3b9aca003b9aca083b9aca0b3b9aca033b9ac9fc3b9aca303b9aca003b9aca383b9ac9a43b9ac9903b9aca0c3b9acadd3b9ac79a3b9acb793b9ac4033b9ac9ce3b9acae53b9ac8773b9acb5c3b9aca4c3b9abdcf3b9ac2c23b9ad0113b9ad2773b9ab8213b9addf23b9ac2d73b9ac7533b9aca863b9acaf63b9ad33e3b9addb93b9ad7533b9adf0d3b9abdd33b9ac4c63b9ac7d83b9aecbd3b9ac8eb3b9adcb03b9ad9113b9ab84f3b9ab46b3b9af2f13b9aa4763b9ac2ca3b9b0cb83b9ad54b3b9ab0b83b9aa0063b9b02793b99fbb13b9a7ce63b9b09323b9aeaba3b9a47373b9a3dc53b99f23c3b9a68263b9ab5653b9bcf983b9a60023b9b1a7f3b9a81b93b9c4e843b9b80e33b9b5f733b9b58e03b9c89c83b9bd4cd3b9c20323b9acd0b3b99fe723b99dd953b9c20a93b99b3a23b98e6f53b9a3b813b998ab13b97562c3b99c8103b99990e3b98c97c3b9aaba33b9c5b5e3b9a88e23b998c013b9b6d8e3b9b71683b9e36bc3b9ca48c3b9c9b003b9e3b983b9a58583b99dbc23b9e2bfd3b9bc9503b9b4c663b9b793f3b9a928f3b966df03b9d73473b9989723b955d993b9945013b9b8bd33b987c4d3b9b45563b971df53b97a14c3b9876283b9c4bb23b9ded4e3b9cbfcd3b98de1a3b9bf7723b9e57053b9b7ff23b9c35d33ba1bdf73b9be2a03b9adac33b9e73033b98353e3b99a1c63b9a80433b9b21a83b9904ce3b983a1b3b9865ac3b9797bc3b95be643b99fd7f3b9cf52b3b9b86db3b9709e13b9c36183b9cb26b3b9a9dbd3b9fd3923b99e9183b97f0553ba0ab353ba002b13b9888923b9597813b97c2853b9cfca83b9ddc8a3b9d01ab3b96a0e33b96f5a53b991a643b9eba993ba102363b978d6e3b9a33a73ba097173b9b5b9f3b9918343b9c3a173b98c8303b9c73233b9c44ea3b995e6e3b94818d3b989ea23b99e0e03b9865493b9926c13b999f4a3b9b06f23b9b08773b97b2793b9d8d713b9a8d5a3b9b7cf83ba154dc3b9ca6233b9b6eaf3b9c57403b9d3f0a3b9955e53b9c71e73b9d779a3b9d0af43b9a47c93b98148f3b96ad473b9b22273b9916cd3b9bfa523b9a0f9c3b957b073b98847e3b9c2e8a3b96ec503b9afcf83b9ae1313b9aa92c3b9aa25b3b9e5f3b3b9a80233b9a23963b9d8ddb3b9c1dda3b9d75733b9e54043b9aed163b9c3a5f3b9974af3b9a5b883b9c2c953b9b725c3b987e7f3b9985483b9a48d63b97c6293b997cf63b99b9c33b98bec53b9aff7c3b9c0fd13b992fbd3b9a57593b9ac49f3b9bb2633b9c54c93b9c548e3b9ae5d33b9b550d3b9b6f343b9c1b743b9af9a53b9ac12e3b99bc853b9c62bf3b9ad69b3b9a26e73b9a307e3b9a26633b9a61053b9b0cd73b9acf433b9a938d3b9a4b783b9ad4cc3b9a716b3b9b05ee3b9aaad73b9add173b9af3c63b9ac0f53b9ace183b9ab6583b9aa6cc3b9afb6c3b9ae46a3b9ab7073b9ae0eb3b9ad77b3b9ac1363b9aba813b9adfe23b9ad8fc3b9acc9c3b9ad3863b9acc723b9ace3b3b9ac8083b9abad33b9adf3c3b9abcf43b9ad5f83b9aca253b9ac7383b9ac3a93b9ac7fc3b9ac9403b9acc473b9aca3a3b9ac9c13b9ac3ef3b9acb3a3b9ac76d3b9aca683b9ac9b33b9ac9cb3b9ac9a53b9ac9ba3b9ac9fa3b9aca4d3b9ac9fb3b9ac9fe3b9aca0e3b9aca053b9aca01,
  0x3b9aca003b9ac9fe3b9ac9fb3b9ac9fd3b9aca203b9ac9d93b9ac9b13b9ac9f93b9aca813b9aca023b9ac9d63b9aca7e3b9ac93e3b9acab63b9ac7863b9acba63b9acc673b9ac8413b9ac9e13b9ac6ae3b9ad2f63b9aca903b9ac26b3b9acd5a3b9acbc23b9adc4b3b9aba9e3b9ad32f3b9aca333b9abbda3b9ac8713b9acb0f3b9ae5b73b9ab09a3b9abdd43b9abf4f3b9ad83c3b9ab95c3b9ac0093b9aceb33b9aee4c3b9abfdd3b9aa7b83b9ab7413b9acc993b9adb7a3b9ac4be3b9ac8243b9b057f3b9a683c3b9aae8b3b9ae8973b9b51aa3b9acb183b9a46d73b9b83263b9afed03b9b6f603b9a13ba3b9af38e3b9aee373b9b1e313b9b3e453b9a44cd3b9a2d1a3b99e6573b9a36a73b9b0fe73b9ac53e3b99ce663b998f763b9aee683b9b64893b9a207d3b9a838c3b9afc9c3b9d5c2b3b9b439c3b9ab4813b9a50fc3b9dca6c3b99e3373b9cb2733b9ae9a53b9b11813b9a45af3b9aab373b9a984c3b9999373b9a73633b990f593b9ac1583b9c651e3b97b6283b99734f3b9a0be13b9b5af43b9b87ed3b99c1d63b9c0cad3b9a57753b9b287e3b9839b83b9d5bd93b9d31bc3b9b481b3b999e593b9c2cf13b9b748b3b9a715c3b9c6acb3b9ab0023b9c131b3b99dce03b9aba193b99a3123b9aa7c53b9b7f783b95c6863b9b70593b9bd9163b9a01d63b99d2c53b98a80c3b9b5a893b9a423b3b9e06423b9bc72e3b9bdaaf3b9b78923b9897823b9f25543b9c024f3b99ac0a3b9907cf3b9de5f23b99bc453b9a41703b96e0f23b961c453b9f35cb3b9dac513b97f1c33b94d1793b9cf2023b9d44103b9bec573b9d87f13b96f94e3b9c1c503b9ca1e53b9e0af53b9ba9143b96295f3b97cd533b9c9f853b9fbbed3b9812b03b96264e3b98d1a63b9a9fb93b9e543f3b99ac5d3b99b8e43b9abf613ba021de3b97cfa43b9b93183b9cbcb93b9c1bbf3b9be0513b9ae7533b9dfbfb3b972eb03b990b2c3b9b68f53b9bf99c3b9b19f83b96ab3f3b9b5c183b9a198b3b99d9583b9a25413b99b7533b9b84713b99dc2b3b9c00de3b9a99ef3b9ae1993b9ab7e43b993d763b9b50813b9e139d3b9d5df03b96d8ca3b9c44343b9afada3b9c7cf93b9963f93b9cea393b9bd6543b99ddc83b99ff393b993b3c3b9bff243b9a25a23b997ce03b9bae363b99012c3b9a5b123b9a75d63b9a85e83b9a99723b9aa5233b9c0ddc3b9a169c3b9d8ab63b99e6b73b9a52813b9ae0663b9d5c733b9aa7313b9a754a3b9a66003b9b57723b9a910c3b999af13b9a742e3b9aec273b9aacac3b9a872c3b9a57193b9a70a13b99ff0b3b9b75193b9b444b3b9ae4a33b9af0423b9a44743b9b5a6e3b9aeede3b9b69d13b9a3e463b9ac9f23b9b486e3b9ace9f3b9aa68c3b9a71a83b9b07b83b9a980d3b9ac2413b9af2663b9ad9fc3b9a9de63b9aa3543b9ad6a53b9aeb413b9acaa13b9ac94c3b9ac2283b9ad9cc3b9ab6943b9ad1a43b9ab7b13b9ad8de3b9ac8ae3b9ad25a3b9ab90f3b9ac8ba3b9ad2133b9ab63c3b9ad8eb3b9accc73b9ac8543b9ac0813b9acb373b9ad0bc3b9ac5973b9aca9b3b9ac72b3b9accf93b9acbc33b9ac8673b9acbb73b9ac9233b9acaaa3b9acaa13b9aca783b9aca613b9aca193b9ac9e33b9ac9d53b9aca213b9aca043b9ac9fa3b9ac9fc3b9ac9ff,
  0x3b9aca003b9aca003b9ac9fb3b9ac9fd3b9ac9f63b9aca0e3b9ac9ec3b9ac9be3b9aca693b9ac97f3b9ac9f43b9aca533b9acbc13b9ac8d43b9ac9203b9acaee3b9accdf3b9acb4b3b9aca9f3b9ac7b03b9acce13b9aca523b9ac89a3b9ac8f33b9acd023b9ac5f33b9ac9283b9ac6fd3b9acdf23b9abf863b9ac80a3b9ac80e3b9ad59e3b9ace1a3b9aadc13b9acc7c3b9ad8813b9ac94e3b9ab4de3b9ac1df3b9ae7253b9abec63b9ac6573b9ab9dc3b9ad79c3b9ad9c93b9aca8d3b9ae4353b9ad1373b9ae4283b9ac10a3b9acc713b9aea103b9accef3b9aafed3b9ad1a43b9ae5a53b9a84f53b9a793b3b9aaa393b9b0ac13b9aea563b9a32493b9a94743b9b37793b9b3e2f3b9a291f3b9b25523b9af3473b9b10613b9b12a83b9ae5f03b9ace663b9aba683b9a7a413b9ae8b33b9b284a3b9aeb4a3b9930be3b9b28653b9aa8e03b9b37e33b9a04573b9a52053b9b63d73b9b74453b9a5ff73b9a3cac3b9bb4a33b9adef93b9a43db3b9b8e3f3b9bcf023b99e52f3b9950413b9b1f093b9c911b3b9ab3663b991dc93b99e3eb3b9cbd853b9b29c83b9b00923b9852d53b9c461f3b9b34be3b9bcc383b9a571a3b9aa3353b9a2c0d3b9974ad3b9c43d43b9c4fb03b99e5973b98cbe73b99b6a03b9e88b33b9ac88d3b97ea193b9a85ca3b9e02603b9bc8ea3b97e1ae3b9b0f293b9a80073b9c22d23b9989883b9a56c53b9a9e183b9b5c843b97d7763b9ab1533b9d16713b99d1ce3b99e9733b9bad2d3b9c75b63b9c312d3b9933e43b9ac1c63b9d4e793b9da2dd3b9702f93b9b96703b9ded503b9788153b9896be3b9ab3f13b9cf9503b99b6843b98a13f3b98a7f83b9c8eb23b9bea773b9785f33b9cea2f3b9d42e53b9a75103b99d0d63b9bee523b9bfd3a3b9ba8a13b9a82d33b99473b3b9d1b9f3b9b4e8c3b9766993b9ad90a3b9b68993b99e61c3b98cd4c3b9d1b333b9a876e3b9958893b98cd913b9b830f3b9d95103b9a1a1f3b98c96e3b9ac9c93b9dc75a3b9a0a353b9939e83b9ac1313b9bff4f3b9c374d3b9b02bc3b9a2e223b9a98f33b9b04583b9c43ee3b9aafce3b9ca3b33b98ea3c3b9a6bed3b9b2d8d3b9cb90b3b98d57d3b98ffe13b9b0a653b9b8f373b9a7ae83b99cdc93b992e7a3b9b46eb3b9b19993b9a87883b9ac5f33b9bb6a63b99eb2f3b9abd103b9bbbe53b9af4153b9ae2593b9abb893b9ac5533b9b105e3b9bbf053b9956fb3b9ad1273b9b83bc3b9ae4493b9a891f3b9b12fc3b9ab03c3b9aba2e3b9b0e4b3b9afc3e3b9acc333b9b15b33b9a0f0a3b9b29b13b9b1dc63b9a6b373b9a2eb63b9acb7c3b9af4723b9ab5e33b9a96a83b9a65c43b9acb8c3b9b009e3b9aad2c3b9ac0ee3b9b05663b9ad70b3b9abb6b3b9af0d33b9ae8ab3b9adcf23b9ac1ee3b9ae2523b9adeb73b9ac5553b9ab6eb3b9abeeb3b9ae4523b9abc4b3b9ab04b3b9ace553b9acb693b9acd383b9ab04a3b9ac80d3b9ad1033b9acd5a3b9ac67b3b9ac0623b9ad1f53b9ac9463b9ac7993b9ac8bb3b9acfa93b9acbde3b9ac8863b9ac9a73b9acf8f3b9ac88b3b9ac9c03b9acb193b9accdf3b9aca3c3b9ac8d03b9ac90c3b9acafc3b9ac9cd3b9ac9d73b9ac95a3b9aca1e3b9ac9c43b9ac9d73b9aca013b9ac9f43b9aca023b9ac9f83b9aca013b9aca00,
  0x3b9aca003b9aca003b9ac9ff3b9aca023b9aca023b9aca1d3b9ac9ff3b9ac9ee3b9ac9f73b9aca553b9ac9c63b9aca143b9aca0f3b9ac9073b9ac9133b9acac43b9aca003b9ac7fe3b9ac81c3b9ac91a3b9accba3b9ac9773b9ac7ef3b9ac6773b9accc53b9acc8f3b9aceae3b9ac6733b9ac79f3b9acd433b9ad1db3b9ac5143b9acf303b9ac98c3b9ac87b3b9acf4a3b9ad81f3b9ac6a33b9ab9a63b9ad27f3b9ae2683b9acf993b9aba7f3b9ac0303b9acfae3b9ad1243b9ac2e63b9abe5f3b9ab48d3b9abacf3b9ac6873b9abe1f3b9ac5b83b9aab1b3b9ab94d3b9abfad3b9af83a3b9ae69c3b9aa6843b9aaa993b9b1a5a3b9afd8d3b9ac4a43b9abefb3b9b07003b9acb613b9ab68a3b9af6ba3b9ac7393b9aab423b9a9f6b3b9b05223b9ab8af3b9aaea23b9a6e3e3b9b01993b9ad2c13b9af6653b9a267d3b9aed043b9ad1843b9b20683b9a4c0b3b9a86a03b9adc643b9b37983b9a34a13b9ac3363b9b2b943b9adf943b9a6a4f3b9b555d3b9b2f123b9a8b593b9b445a3b9b17623b9b343f3b9a73873b9ad8383b9b07133b9b53c03b99d8293b9a4e4c3b9a80563b9b3fca3b9a97df3b9a07cf3b99676c3b9b842a3b9b4c163b9a40f83b9a6d2a3b9b7b763b9a69483b9b19923b9b11ad3b9b78603b9a8ed83b9a8d123b9b1f4e3b9bcbf63b9a3d6c3b9a5aa33b9b30a23b9b2b1c3b9a90453b9b9a883b99f72e3b9b275e3b9b55b73b9a79373b9a7a4d3b9b9ccd3b9a5a7d3b9987443b9b578d3b9aeaab3b9a69e93b98ff3a3b9a1b643b9baa653b9c1a2e3b988f6b3b9ab1ec3b9b15203b9bcacc3b9b154b3b9c4db03b9950b23b9bd7753b9b760a3b9bfebe3b9a6cfd3b9b667a3b98d4c43b9b6cdf3b9bce7b3b9a5fc93b994b463b99e1ac3b9aeed73b9b5acd3b99eb913b99b0843b9b75c33b9b5b3d3b9a0a493b9ad2fd3b9b94793b9a2ea03b9b59fe3b9adf973b9b8c423b9ae21c3b9aabc93b9a4b753b9bc21a3b9b6d4b3b9ad2c23b9a52f03b9b28f03b9b5f613b9af9793b9a3f0f3b9af7423b9a81433b9a61ae3b9a9ca73b9b58de3b997fbd3b99f1de3b99d16e3b9b8bfe3b9ad6ef3b99ed233b99e25f3b9ba2583b9afc0e3b9ae6c23b9aa7083b9b98bc3b9b2b273b9bb05d3b9a697b3b9b64523b9b75123b9aa1f93b9adf233b9b4d923b9aa2fe3b9a4add3b9b1adc3b9a96bf3b9a9c9b3b9a47563b9aace43b9ad8a13b9b0fa53b99d6343b9aaa493b9b15c13b9ad2b13b9a49143b9ae0f63b9aa3c33b9b15cc3b9a9b503b9aa0443b9ad9943b9b190e3b9aa6da3b9ae3783b9b265e3b9a9d863b9ad0b43b9b1e6a3b9afce93b9ac51e3b9abb0a3b9ac3c43b9b00553b9addaa3b9a99da3b9aa6923b9ad8323b9ab5023b9abdff3b9abc823b9ab2b53b9ab8ec3b9ac0623b9ac6803b9ada073b9ac3803b9aad673b9ad7c53b9ae5773b9acc813b9abb9f3b9acd7e3b9ad8443b9acf6b3b9acc223b9ac6f13b9acd6f3b9aca7c3b9acf093b9acb973b9ac8323b9ac71a3b9acaf23b9accac3b9acca63b9ac5f83b9ac65b3b9ac9b83b9acc893b9ac9a83b9ac7243b9ac8033b9acacb3b9aca993b9ac8d13b9ac9ce3b9aca133b9aca063b9ac9f93b9aca723b9ac9f33b9aca063b9aca0d3b9aca153b9aca083b9aca023b9ac9fe3b9aca003b9aca00,
  0x3b9aca003b9aca003b9ac9fd3b9aca003b9ac9fa3b9aca023b9ac9ff3b9ac9ff3b9ac9f43b9ac9f23b9aca063b9aca023b9aca623b9ac9e73b9aca263b9aca0b3b9aca033b9acb163b9ac9a63b9acab83b9ac8f83b9acaff3b9aca2f3b9ac9233b9acaba3b9ac7a63b9acb283b9ac8693b9acc0c3b9ac89b3b9ac7983b9acbe53b9ac9413b9aca8c3b9ac7883b9acbf33b9ac9cf3b9aca203b9ac94a3b9ac1ce3b9acb203b9ac83d3b9acf393b9ac31d3b9accc83b9ac6233b9ac6f83b9ad5db3b9ac4ee3b9add123b9ac3513b9ae0163b9ac4283b9ad1323b9ad19c3b9ace033b9ad54b3b9ab9453b9acaba3b9ad1c53b9ab9ac3b9ac8363b9a98273b9ada5f3b9aab463b9ae6f43b9ab8663b9ab2273b9ab0653b9aca693b9ae3753b9ac1f33b9af6123b9aa11a3b9ad66d3b9ae9093b9adb1c3b9ab13c3b9aecc03b9afeec3b9aac7d3b9b049f3b9acf443b9aae6c3b9af0273b9aa30e3b9b24043b9aa2193b9ac5723b9a62d03b9af4763b9abdb53b9a50023b9af3373b9a2f183b9af73b3b9ae1f83b9abb083b9a3b153b9acfa93b9b20973b9b0f823b9b4da93b9abccb3b9a76313b9b1e743b9b88de3b9b45fe3b9a31643b9ae8d33b9abb203b9b64ed3b9a55283b9a92123b9a6ce23b9a6bf03b9b53693b9a461d3b9ada403b99d87d3b9b3aef3b9b0ecf3b9a68a73b9aaf663b9acbe03b9b15943b9abcb83b9b004b3b9aabe53b9a17233b9bc9e33b9acf7c3b9adb9b3b9a56653b9b71203b9a87953b9b38f03b9b0d0b3b9ae23d3b9aeb543b9a73ae3b9b7ce43b9a853e3b9ac5183b9abf613b9a96c73b9a79d03b9a07d13b9b9de13b99f1563b9a6f173b9ad4b43b9a655a3b9ad2d53b9a94a33b9b73073b9a64163b9ae6ac3b9b05fd3b9b0baf3b9b1ba83b9ac7fd3b9b70e53b9a45e33b9aed813b9b27bb3b9b815a3b9a1a933b9ac5d33b9b062a3b9a765c3b9b53603b9ab2493b9a717c3b9a74293b9af9e93b9b2e3c3b99bedc3b9aced93b9a5ab43b9b3c8c3b9a77fb3b9a58fc3b9aabe03b9a4e793b9b73653b9afcde3b9ac0523b9a46b83b9b6fdc3b9b8c383b9b074f3b9aa5aa3b9adaf43b9b18f93b9b33253b9b3dbb3b9a9d343b9a16af3b9aeccb3b9ac9f73b9ae4e73b9a20a23b9ae4e13b9a45f43b9aaec03b9add993b9a78873b9abcb73b9a93aa3b9b29fc3b9ac8f33b9ac08a3b9ac4dc3b9ae8b53b9afa0c3b9ac4db3b9b05e03b9ada373b9ab7b73b9af5ac3b9ad0193b9ad0b23b9ab88b3b9aee7d3b9ab4ae3b9ae9ad3b9ac8623b9aae633b9aac943b9abfbd3b9af4823b9aa6f63b9ac6e63b9aa87a3b9ad22b3b9aaa993b9acfcf3b9ad5f23b9ab65a3b9ac9c53b9ad5053b9acaab3b9acedb3b9ac5293b9adebc3b9ac4953b9ade3f3b9ac0773b9ad5663b9acc4f3b9ac6b73b9aca8d3b9ac52b3b9ad01d3b9acabb3b9aca483b9abd2b3b9acd153b9acc473b9ac6303b9acb9f3b9acb773b9ac6de3b9ac86c3b9acde73b9ac8503b9ac7303b9acc433b9ac8de3b9acbdd3b9ac7593b9ac9eb3b9ac9a63b9acadd3b9aca543b9ac9233b9acacf3b9ac9733b9acb163b9aca213b9ac9ee3b9aca2a3b9ac9f83b9aca473b9ac9ff3b9aca203b9ac9db3b9ac9e83b9aca083b9aca043b9ac9f93b9ac9fa3b9aca003b9ac9fe3b9ac9ff3b9aca00,
  0x3b9ac9ff3b9ac9ff3b9aca003b9ac9ff3b9aca003b9ac9fe3b9aca043b9ac9fb3b9ac9fd3b9aca003b9aca043b9ac9e93b9aca0f3b9ac9df3b9aca263b9aca043b9ac9d73b9ac9ee3b9ac9ce3b9aca993b9ac9d83b9aca763b9ac9eb3b9ac9fb3b9ac9f03b9aca483b9acadc3b9aca413b9ac8443b9acb573b9ac9cc3b9ac9fa3b9ac7383b9aca9e3b9ac9993b9aca4d3b9ac9b13b9ac9bf3b9ac8843b9aca533b9aca4c3b9acb303b9acd823b9ac9fa3b9acad53b9ac9973b9acc9c3b9ac9b83b9ac6f83b9acb0c3b9acac63b9acc9c3b9ac2d53b9ac3853b9acc453b9ac1833b9acbcc3b9acf283b9accb13b9abfd83b9ac7293b9ad45e3b9accc33b9ad0743b9ac49c3b9acf2f3b9adb823b9acaba3b9ac71f3b9ac0573b9ad1353b9acda73b9ad5e13b9abfda3b9acaa43b9abca23b9ac0383b9ac5823b9ad6d63b9ab7b33b9abf303b9ad3453b9ac6053b9aae6e3b9ac2583b9acd7f3b9ae3233b9abdfb3b9ad3a83b9acf733b9ad7a43b9ad20d3b9ac19d3b9af60f3b9ad5ac3b9ae9033b9abc123b9ac6d83b9acbe53b9ac68a3b9abd123b9ab5823b9ac2a43b9abee13b9a9e8e3b9ac6853b9aa05b3b9aa4ce3b9acf3c3b9b02333b9ac3b23b9ac1c83b9aba343b9aee033b9aebe83b9af9e53b9ad1233b9adbd93b9ae11a3b9ac9863b9aca7c3b9adcb83b9a96bf3b9aedcb3b9aa57c3b9ad9eb3b9aa8e23b9ad0b03b9a82313b9ac4453b9afa583b9ac3103b9ab8073b9ac45e3b9aa16f3b9acb163b9b00563b9aa5233b9aafde3b9aca773b9ae4b93b9ab4bd3b9aeaef3b9a78e83b9aeb1d3b9af3433b9b22313b9a7a863b9af9ad3b9a77693b9b3e8c3b9b09013b9ac4343b9a72153b9b079f3b9ad1c83b9ad3093b9ac3353b9ab2ea3b9a9e493b9b03623b9abfcb3b9a995e3b9ac0d83b9aa8e83b9ac6c13b9ae91a3b9ac0c03b9a7fc23b9adc0a3b9aa8543b9acd6e3b9aacf33b9aeb1d3b9ab1c63b9aede73b9ab5103b9ab6d93b9b01483b9af1333b9ac9003b9afacf3b9aee2c3b9ae0bd3b9abae93b9adff53b9ac8e53b9ae5c63b9acd193b9ab0463b9aa74e3b9ab5d53b9a9c0a3b9ac6273b9abc803b9ab17a3b9aaf133b9ad0283b9ac74c3b9ac1513b9abee43b9ae3d13b9ad1913b9afba73b9ac4783b9ad0623b9ad6203b9ac9563b9acca63b9ad3f33b9ae8ad3b9ab8e43b9abac13b9abcfd3b9ac74c3b9ad2943b9ac3843b9ab9363b9ad63b3b9ac4ad3b9ac9c33b9ac2313b9acb4d3b9abe6c3b9ad8cb3b9ad3ae3b9acc1d3b9abd693b9ac8b63b9ac8ac3b9ad7f13b9ac9b53b9ac20c3b9acdcf3b9ace363b9acf763b9ac0493b9ac3f53b9acebc3b9acd3d3b9ace0b3b9ac4813b9ac9513b9ac5143b9ac77e3b9acfcd3b9aca2c3b9aca723b9ac7003b9acc023b9acc9b3b9ac8823b9acae23b9aca833b9acb723b9acb953b9ac9eb3b9ac9f83b9ac80c3b9ac9913b9ac9573b9aca073b9aca033b9aca063b9ac73d3b9aca553b9ac96e3b9acae43b9ac90d3b9aca873b9acaad3b9aca0b3b9aca573b9ac9f63b9aca323b9aca7a3b9ac9ff3b9aca823b9ac9c73b9ac9e83b9aca063b9ac9e93b9aca113b9ac9df3b9aca0c3b9ac9df3b9aca033b9ac9fe3b9ac9fa3b9ac9fa3b9aca033b9ac9ff3b9aca013b9ac9ff3b9aca003b9ac9ff3b9ac9ff,
  0x3b9ac9ff3b9aca003b9aca003b9aca003b9ac9ff3b9aca013b9aca003b9aca003b9ac9ff3b9aca003b9aca023b9ac9fd3b9aca023b9ac9fb3b9aca073b9ac9fe3b9ac9f03b9aca073b9ac9dc3b9aca1b3b9ac9cf3b9aca0e3b9ac9fd3b9ac9ea3b9ac9de3b9ac9b73b9aca4e3b9ac9f03b9aca153b9aca433b9ac9d83b9aca473b9ac9ad3b9acaf73b9ac9ed3b9aca943b9ac9e63b9aca3a3b9aca093b9aca013b9ac9e23b9ac9213b9aca333b9ac9a73b9aca313b9ac9023b9ac9143b9ac96d3b9ac8ad3b9acb583b9acacf3b9acae33b9ac87a3b9ac90f3b9acdd33b9ac8053b9acd4b3b9ac7813b9acef53b9ac8973b9acb7a3b9ac7793b9ac7553b9acc4e3b9acb913b9ac9a03b9ac8ac3b9ac56d3b9ac9fa3b9ac7903b9acf003b9ac4ee3b9aca163b9ac8003b9acfad3b9acbb53b9ac3413b9ac6c13b9ace5c3b9ad4de3b9ac4bf3b9ad0983b9ac4fa3b9ac99f3b9acbbc3b9acb093b9ad0263b9ac7333b9ace503b9ac04c3b9acaf43b9ac9be3b9abf723b9ad1813b9ac4dc3b9ad0753b9ac1433b9ac4403b9acf833b9ac92c3b9acfa73b9ac3b33b9ade143b9ac82e3b9ac8af3b9ac7af3b9ad33a3b9acc6a3b9ac0b73b9ad0e53b9ac8083b9accf33b9ab59a3b9ac4493b9ac4383b9acc0d3b9acd103b9ab91d3b9ad7d93b9ac35c3b9ac2303b9acfac3b9ad2d43b9ae1d93b9abd5a3b9ad8253b9abf573b9ade6b3b9ac5c93b9ac85b3b9ada553b9abc213b9abe813b9acd093b9adb2c3b9ab56c3b9ab83c3b9ac9493b9ad3123b9ae1a43b9aabc83b9ac06e3b9acedf3b9adf3b3b9ac2ff3b9ac8073b9ad3a33b9aba3d3b9ae0633b9abe1b3b9aceca3b9ac5f43b9ac2ce3b9ad8c33b9acff83b9ac1123b9aa5c23b9add133b9ad8f43b9ac7ad3b9abc9f3b9ab61a3b9ad7613b9acdf23b9ac9ab3b9abd6b3b9ada003b9ac86a3b9ac5bc3b9ae1b13b9ac2663b9ad6603b9abcfb3b9ae1783b9ad09b3b9ad1003b9ac3af3b9ac0ad3b9ad34c3b9abd793b9aca893b9acbf53b9abfd03b9ac4603b9ab4af3b9ace443b9ac1fc3b9acea43b9ac1683b9acee73b9aced43b9ac73c3b9ac7b33b9ac9133b9adf7a3b9ac64b3b9ad0973b9ac9113b9ace9b3b9ac75a3b9ac7163b9ad0743b9ac2f03b9ad29a3b9ac40a3b9ac8933b9acc683b9ac0833b9ace143b9ac8af3b9ad01d3b9ac9eb3b9acc7f3b9ac9193b9ac2fe3b9ad0e33b9ac3fd3b9ad1af3b9acd1d3b9ac7083b9ac04a3b9acb4a3b9acc7e3b9ac72b3b9acb843b9ac4f23b9acc5b3b9ac98b3b9aca593b9ac6163b9acaf73b9acb5f3b9acb2b3b9acde63b9ac8d73b9ac8153b9acd003b9ac8163b9ace843b9ac8753b9acce33b9ac6ce3b9ace0b3b9ac7fd3b9ac80e3b9aca653b9aca763b9aca633b9ac90e3b9ac8fb3b9ac8f13b9ac92d3b9aca203b9ac97c3b9acace3b9ac94d3b9ac9dd3b9ac9f53b9aca463b9aca8a3b9aca053b9aca953b9ac9e93b9acb083b9ac9bf3b9aca4e3b9ac9db3b9aca3f3b9ac9f53b9ac9ef3b9aca4c3b9ac9aa3b9ac9c63b9ac9e13b9ac9f53b9aca033b9ac9d13b9aca0d3b9ac9da3b9aca103b9ac9f03b9ac9fd3b9aca0c3b9ac9ff3b9aca063b9ac9ff3b9aca043b9aca003b9aca013b9aca003b9aca003b9aca013b9ac9ff3b9aca003b9aca003b9aca003b9ac9ff]

private def weightLookup (a b : ℤ) : ℤ :=
  let row := weightRows[b.toNat]?.getD 0
  let idx := (a + 148).toNat
  ((row >>> (32 * idx)) % (2^32) : ℕ) - 1000000000

end RunnerTorus

open scoped BigOperators

namespace RunnerTorus

/-- Orders whose resonant first frequency lies in the Fourier rectangle. -/
def blockOrders (k : ℤ) : Finset ℤ :=
  (((Finset.range 64).map ⟨fun b : ℕ ↦ (b : ℤ) + 1, by
      intro a b h
      change (a : ℤ) + 1 = (b : ℤ) + 1 at h
      omega⟩).filter fun b ↦ (b * k).natAbs ≤ 148)

theorem mem_blockOrders {b k : ℤ} :
    b ∈ blockOrders k ↔ (1 ≤ b ∧ b ≤ 64) ∧ (-148 ≤ b * k ∧ b * k ≤ 148) := by
  simp only [blockOrders, Finset.mem_filter, Finset.mem_map, Finset.mem_range]
  change ((∃ n : ℕ, n < 64 ∧ (n : ℤ) + 1 = b) ∧ (b * k).natAbs ≤ 148) ↔ _
  constructor
  · rintro ⟨⟨n, hn, rfl⟩, h⟩
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · rintro ⟨⟨h₁, h₂⟩, h⟩
    exact ⟨⟨(b - 1).toNat, by omega, by omega⟩, by omega⟩

theorem blockExpression_eq_resonant :
    blockExpression = 26 / 19 + 2 * ∑ i : Fin 13, ∑ b ∈ blockOrders ((i.val : ℤ) - 6),
      weightCoeff (b * ((i.val : ℤ) - 6)) b * band b := by
  unfold blockExpression
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let k : ℤ := (i.val : ℤ) - 6
  change (∑ p ∈ positiveModes, if p.1 = p.2 * k then weightCoeff p.1 p.2 * band p.2 else 0) = _
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp, hres⟩ := Finset.mem_filter.mp hp
    obtain ⟨⟨ha, hb⟩, hpos⟩ := (mem_positiveModes p).mp hp
    have hb0 : 1 ≤ p.2 := by
      rcases hpos with h | h
      · omega
      · by_contra! hn
        have hz : p.2 = 0 := by omega
        simp [hz] at hres
        omega
    exact mem_blockOrders.mpr ⟨⟨hb0, hb.2⟩, hres ▸ ha⟩
  · intro p hp q hq h
    exact Prod.ext (((Finset.mem_filter.mp hp).2).trans
      (h ▸ ((Finset.mem_filter.mp hq).2).symm)) h
  · intro b hb
    obtain ⟨hb, ha⟩ := mem_blockOrders.mp hb
    refine ⟨(b * k, b), Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
    exact (mem_positiveModes _).mpr ⟨⟨ha, ⟨by omega, hb.2⟩⟩, Or.inl (by omega)⟩
  · intro p hp
    rw [(Finset.mem_filter.mp hp).2]

/-- Rounded values of the bands at scale one million, indexed by `b - 1`. -/
def blockBandApprox (b : ℤ) : ℤ :=
  ([103355, 97755, 88826, 77142, 63445, 48583, 33455, 18937, 5821, -5239, -13773,
    -19516, -22423, -22659, -20571, -16655, -11501, -5742, 0, 5168, 9310, 12113,
    13416, 13218, 11660, 9007, 5611, 1871, -1807, -5050, -7554, -9109, -9613,
    -9076, -7614, -5431, -2793, 0, 2650, 4888, 6499, 7347, 7377, 6625, 5204, 3293,
    1115, -1092, -3092, -4684, -5716, -6100, -5822, -4935, -3555, -1846, 0, 1782,
    3314, 4441, 5059, 5116, 4627, 3659] : List ℤ)[(b - 1).toNat]?.getD 0

/-- The sine values at turns `b / 19`, rounded at scale one billion. -/
def blockSinApprox (b : ℤ) : ℤ :=
  ([0, 324699469, 614212713, 837166478, 969400266, 996584493, 915773327,
    735723911, 475947393, 164594590, -164594590, -475947393, -735723911,
    -915773327, -996584493, -969400266, -837166478, -614212713, -324699469] : List ℤ)[(b % 19).toNat]?.getD 0

private theorem blockBand_check : ∀ i : Fin 64,
    let b : ℤ := (i.val : ℤ) + 1
    |1000 * blockSinApprox b - 3141593 * b * blockBandApprox b| ≤ 3141593 * b ∧
      |blockBandApprox b| ≤ 1000000 := by
  decide +kernel

theorem blockBandApprox_spec_of_sin
    (hSin : ∀ b : ℤ, |1000000000 * Real.sin (2 * Real.pi * b * (1 / 19)) -
      (blockSinApprox b : ℝ)| ≤ 3)
    (b : ℤ) (hb : 1 ≤ b) (hb' : b ≤ 64) :
    |1000000 * band b - (blockBandApprox b : ℝ)| ≤ 2 := by
  let p : ℝ := 3141593 / 1000000
  let B : ℝ := blockBandApprox b
  let s : ℝ := Real.sin (2 * Real.pi * b * (1 / 19))
  let c : ℝ := blockSinApprox b
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb₀ : (0 : ℝ) ≤ b := by linarith
  have hd₀ : 0 < Real.pi * (b : ℝ) := mul_pos Real.pi_pos (by linarith)
  let i : Fin 64 := ⟨(b - 1).toNat, by omega⟩
  have hi : (i.val : ℤ) + 1 = b := by dsimp [i]; omega
  have hcheck := blockBand_check i
  dsimp only at hcheck
  rw [hi] at hcheck
  have hcheck₁ : |1000 * c - 3141593 * (b : ℝ) * B| ≤ 3141593 * (b : ℝ) := by
    dsimp only [c, B]
    exact_mod_cast hcheck.1
  have hB : |B| ≤ 1000000 := by
    dsimp only [B]
    exact_mod_cast hcheck.2
  have hratio : |c / 1000 - p * (b : ℝ) * B| ≤ p * (b : ℝ) := by
    rw [abs_le] at hcheck₁ ⊢
    dsimp [p]
    constructor <;> linarith only [hcheck₁.1, hcheck₁.2]
  have hs : |1000000 * s - c / 1000| ≤ 3 / 1000 := by
    have h := hSin b
    change |1000000000 * s - c| ≤ 3 at h
    rw [abs_le] at h ⊢
    constructor <;> linarith only [h.1, h.2]
  have hpi : |p - Real.pi| ≤ 1 / 1000000 := by
    rw [abs_le]
    dsimp [p]
    constructor <;> linarith [Real.pi_gt_d6, Real.pi_lt_d6]
  have hsub : |p * (b : ℝ) * B - Real.pi * (b : ℝ) * B| ≤ b := by
    rw [show p * (b : ℝ) * B - Real.pi * (b : ℝ) * B =
      (p - Real.pi) * B * (b : ℝ) by ring, abs_mul, abs_mul, abs_of_nonneg hb₀]
    calc
      _ ≤ (1 / 1000000 * 1000000 : ℝ) * (b : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hpi hB (abs_nonneg _) (by norm_num)) hb₀
      _ = _ := by norm_num
  have hnum : |1000000 * s - Real.pi * (b : ℝ) * B| ≤ 2 * (Real.pi * (b : ℝ)) := by
    calc
      _ ≤ |1000000 * s - c / 1000| + |c / 1000 - Real.pi * (b : ℝ) * B| :=
        abs_sub_le ..
      _ ≤ |1000000 * s - c / 1000| +
          (|c / 1000 - p * (b : ℝ) * B| + |p * (b : ℝ) * B - Real.pi * (b : ℝ) * B|) :=
        add_le_add_right (abs_sub_le ..) _
      _ ≤ 3 / 1000 + (p * (b : ℝ) + b) := add_le_add hs (add_le_add hratio hsub)
      _ ≤ _ := by
        dsimp [p]
        have h := mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) hb₀
        linarith only [h, hb₁]
  change |1000000 * (s / (Real.pi * (b : ℝ))) - B| ≤ 2
  rw [show 1000000 * (s / (Real.pi * (b : ℝ))) - B =
    (1000000 * s - Real.pi * (b : ℝ) * B) / (Real.pi * (b : ℝ)) by
      field_simp [hd₀.ne'], abs_div, abs_of_pos hd₀]
  exact (div_le_iff₀ hd₀).mpr hnum

private theorem blockSin_check : ∀ i : Fin 19,
    let r : ℤ := i.val
    |cosGridFloor 76 (phaseIndex 76 (19 - 4 * r)) - blockSinApprox r| ≤ 1 := by
  decide +kernel

private theorem blockSinApprox_spec (b : ℤ) :
    |1000000000 * Real.sin (2 * Real.pi * b * (1 / 19)) - (blockSinApprox b : ℝ)| ≤ 3 := by
  let r : ℤ := b % 19
  have hr : 0 ≤ r := Int.emod_nonneg _ (by decide)
  have hr' : r < 19 := Int.emod_lt_of_pos _ (by decide)
  let i : Fin 19 := ⟨r.toNat, by omega⟩
  have hi : (i.val : ℤ) = r := Int.toNat_of_nonneg hr
  have hcheck := blockSin_check i
  dsimp only at hcheck
  rw [hi] at hcheck
  have hclose : |(cosGridFloor 76 (phaseIndex 76 (19 - 4 * r)) : ℝ) -
      (blockSinApprox r : ℝ)| ≤ 1 := by exact_mod_cast hcheck
  have hperiod : Real.sin (2 * Real.pi * b * (1 / 19)) =
      Real.sin (2 * Real.pi * r * (1 / 19)) := by
    have h : r + 19 * (b / 19) = b := by
      dsimp [r]
      rw [Int.emod_def]
      ring
    have hR : (r : ℝ) + 19 * ((b / 19 : ℤ) : ℝ) = b := by exact_mod_cast h
    rw [show 2 * Real.pi * (b : ℝ) * (1 / 19) = 2 * Real.pi * r * (1 / 19) +
      ((b / 19 : ℤ) : ℝ) * (2 * Real.pi) by rw [← hR]; ring, Real.sin_add_int_mul_two_pi]
  have hcos : Real.cos (2 * Real.pi * ((19 - 4 * r : ℤ) : ℝ) / (76 : ℕ)) =
      Real.sin (2 * Real.pi * r * (1 / 19)) := by
    rw [show 2 * Real.pi * ((19 - 4 * r : ℤ) : ℝ) / (76 : ℕ) =
      Real.pi / 2 - 2 * Real.pi * r * (1 / 19) by push_cast; ring,
      Real.cos_pi_div_two_sub]
  have htrig := cosGridFloor_error (d := 76) (by decide) (19 - 4 * r)
  rw [hcos] at htrig
  have hlookup : blockSinApprox b = blockSinApprox r := by simp [blockSinApprox, r]
  rw [hperiod, hlookup]
  have hh := (abs_sub_le _ _ _).trans (add_le_add htrig hclose)
  norm_num at hh ⊢
  exact hh

theorem blockBandApprox_spec (b : ℤ) (hb : 1 ≤ b) (hb' : b ≤ 64) :
    |1000000 * band b - (blockBandApprox b : ℝ)| ≤ 2 :=
  blockBandApprox_spec_of_sin blockSinApprox_spec b hb hb'

/-- Upper bound for a product when the respective integer errors are at most 32 and 2. -/
def blockTermUpper (a b : ℤ) : ℤ := a * b + 32 * |b| + 2 * |a| + 64

private def blockApproxSlice (aApprox : ℤ → ℤ → ℤ) (i : Fin 13) : ℤ :=
  ∑ b ∈ blockOrders ((i.val : ℤ) - 6),
    blockTermUpper (aApprox (b * ((i.val : ℤ) - 6)) b) (blockBandApprox b)

def blockApproxCap (aApprox : ℤ → ℤ → ℤ) : ℤ := ∑ i : Fin 13, blockApproxSlice aApprox i

private theorem block_mul_le {x y : ℝ} {a b : ℤ}
    (hx : |x - (a : ℝ)| ≤ 32) (hy : |y - (b : ℝ)| ≤ 2) :
    x * y ≤ (blockTermUpper a b : ℝ) := by
  have h₁ : (x - a) * (b : ℝ) ≤ 32 * |(b : ℝ)| := by
    calc
      _ ≤ |(x - a) * (b : ℝ)| := le_abs_self _
      _ = |x - a| * |(b : ℝ)| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have h₂ : (a : ℝ) * (y - b) ≤ 2 * |(a : ℝ)| := by
    calc
      _ ≤ |(a : ℝ) * (y - b)| := le_abs_self _
      _ = |(a : ℝ)| * |y - b| := abs_mul _ _
      _ ≤ |(a : ℝ)| * 2 := mul_le_mul_of_nonneg_left hy (abs_nonneg _)
      _ = _ := mul_comm _ _
  have h₃ : (x - a) * (y - b) ≤ 64 := by
    calc
      _ ≤ |(x - a) * (y - b)| := le_abs_self _
      _ = |x - a| * |y - b| := abs_mul _ _
      _ ≤ 32 * 2 := mul_le_mul hx hy (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  push_cast [blockTermUpper]
  linarith [show x * y = (a : ℝ) * b + (x - a) * b + a * (y - b) + (x - a) * (y - b) by ring]

/-- Converts the finite integer check into the upper bound for the analytic block expression. -/
theorem blockExpression_le_of_approx (aApprox : ℤ → ℤ → ℤ)
    (hWeight : ∀ i : Fin 13, ∀ b ∈ blockOrders ((i.val : ℤ) - 6),
      |1000000000 * weightCoeff (b * ((i.val : ℤ) - 6)) b -
        (aApprox (b * ((i.val : ℤ) - 6)) b : ℝ)| ≤ 32)
    (hBand : ∀ b : ℤ, 1 ≤ b → b ≤ 64 →
      |1000000 * band b - (blockBandApprox b : ℝ)| ≤ 2)
    (hCap : blockApproxCap aApprox ≤ -652710526315790) :
    blockExpression ≤ 63 / 1000 := by
  rw [blockExpression_eq_resonant]
  have hsum :
      (∑ i : Fin 13, ∑ b ∈ blockOrders ((i.val : ℤ) - 6),
        (1000000000000000 : ℝ) * (weightCoeff (b * ((i.val : ℤ) - 6)) b * band b)) ≤
        (blockApproxCap aApprox : ℝ) := by
    push_cast [blockApproxCap, blockApproxSlice]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun b hb ↦ ?_
    have hb' := (mem_blockOrders.mp hb).1
    calc
      _ = (1000000000 * weightCoeff (b * ((i.val : ℤ) - 6)) b) * (1000000 * band b) := by ring
      _ ≤ _ := block_mul_le (hWeight i b hb) (hBand b hb'.1 hb'.2)
  simp only [← Finset.mul_sum] at hsum
  have hc : (blockApproxCap aApprox : ℝ) ≤ -652710526315790 := by exact_mod_cast hCap
  linarith

theorem blockExpression_le_of_weightApprox (aApprox : ℤ → ℤ → ℤ)
    (hWeight : ∀ i : Fin 13, ∀ b ∈ blockOrders ((i.val : ℤ) - 6),
      |1000000000 * weightCoeff (b * ((i.val : ℤ) - 6)) b -
        (aApprox (b * ((i.val : ℤ) - 6)) b : ℝ)| ≤ 32)
    (hCap : blockApproxCap aApprox ≤ -652710526315790) :
    blockExpression ≤ 63 / 1000 :=
  blockExpression_le_of_approx aApprox hWeight blockBandApprox_spec hCap

private def blockSliceCeiling (i : Fin 13) : ℤ :=
  10000000000 * ([-5072, -4995, -5161, -5027, -4948, -5050, -4762, -5052, -4947,
    -5066, -5125, -4995, -5094] : List ℤ)[i.val]?.getD 0 + 1000000000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem blockSlices_certified (i : Fin 13) :
    blockApproxSlice weightLookup i ≤ blockSliceCeiling i := by
  fin_cases i <;> decide +kernel

private theorem blockApproxCap_certified : blockApproxCap weightLookup ≤ -652710526315790 := by
  calc
    _ ≤ ∑ i : Fin 13, blockSliceCeiling i := Finset.sum_le_sum fun i _ ↦ blockSlices_certified i
    _ ≤ _ := by decide +kernel

theorem blockExpression_le
    (hA : ∀ a b : ℤ, -148 ≤ a → a ≤ 148 → 1 ≤ b → b ≤ 64 →
      |1000000000 * weightCoeff a b - (weightLookup a b : ℝ)| ≤ 32) :
    blockExpression ≤ 63 / 1000 := by
  refine blockExpression_le_of_weightApprox weightLookup ?_ blockApproxCap_certified
  intro i b hb
  obtain ⟨⟨hb₁, hb₂⟩, ha₁, ha₂⟩ := mem_blockOrders.mp hb
  exact hA _ _ ha₁ ha₂ hb₁ hb₂

end RunnerTorus

namespace RunnerTorus

private def slopeStart (n q : ℕ) : ℤ := 16 * (q : ℤ) * n

private def slopeP (n q : ℕ) : ℤ := (slopeStart n q + 875) / 1024

private def slopeCompatible (n q : ℕ) (p u : ℤ) : Bool :=
  decide (slopeStart n q ≤ 1024 * p + max 0 u ∧
    1024 * p + min 0 u < slopeStart n q + 16 * (q : ℤ))

private def slopeMode (a b : ℤ) : Prop :=
  ((-148 ≤ a ∧ a ≤ 148) ∧ (0 ≤ b ∧ b ≤ 64)) ∧ (0 < b ∨ 0 < a)

private instance (a b : ℤ) : Decidable (slopeMode a b) := by unfold slopeMode; infer_instance

private def slopeGroup (T : ℤ → ℤ → ℕ → ℤ) (p : ℤ) (q : ℕ) (u : ℤ) : ℤ :=
  ((List.range (24 / q)).map fun i ↦
    let k : ℕ := i + 1
    if slopeMode (u * k) (p * k) then T (u * k) (p * k) (q * k) else 0).sum

private theorem slopeSumRange {R : Type*} [AddCommMonoid R] (s : ℕ) (f : ℕ → R) :
    ((List.range s).map fun i ↦ f (i + 1)).sum = ∑ j ∈ Finset.Icc 1 s, f j := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  apply Finset.sum_bij (fun j _ ↦ j + 1)
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_Icc] at *
    omega
  · intro a _ b _ h
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intros; rfl

private theorem slopeGroup_sum (T : ℤ → ℤ → ℕ → ℤ) (p : ℤ) (q : ℕ) (u : ℤ) :
    slopeGroup T p q u = ∑ k ∈ Finset.Icc 1 (24 / q),
      if slopeMode (u * (k : ℤ)) (p * (k : ℤ)) then T (u * (k : ℤ)) (p * (k : ℤ)) (q * k) else 0 :=
  slopeSumRange _ (fun k ↦
    if slopeMode (u * (k : ℤ)) (p * (k : ℤ)) then T (u * (k : ℤ)) (p * (k : ℤ)) (q * k) else 0)

private theorem slope_bin_arith {m v q : ℕ} (hm : 1024 ≤ m) (hq : 0 < q) {p u : ℤ}
    (hu : u = (v : ℤ) * q - (m : ℤ) * p) : slopeCompatible (64 * v / m) q p u = true := by
  let n := 64 * v / m
  have hm' : (1024 : ℤ) ≤ m := by exact_mod_cast hm
  have hmp : (0 : ℤ) < m := by omega
  have hqp : (0 : ℤ) < q := by exact_mod_cast hq
  have hn : (n : ℤ) = (64 * (v : ℤ)) / (m : ℤ) := by simp only [n, Int.natCast_ediv, Nat.cast_mul, Nat.cast_ofNat]
  have hnlo : (n : ℤ) * m ≤ 64 * (v : ℤ) := (Int.le_ediv_iff_mul_le hmp).mp hn.le
  have hnhi : 64 * (v : ℤ) < ((n : ℤ) + 1) * m := by
    have h := (Int.ediv_lt_iff_lt_mul hmp).mp (show 64 * (v : ℤ) / (m : ℤ) < (n : ℤ) + 1 by omega)
    exact h
  have hnlo' : slopeStart n q * m ≤ 1024 * ((v : ℤ) * q) := by
    unfold slopeStart
    nlinarith only [mul_le_mul_of_nonneg_left hnlo (show (0 : ℤ) ≤ 16 * q by positivity)]
  have hnhi' : 1024 * ((v : ℤ) * q) < (slopeStart n q + 16 * (q : ℤ)) * m := by
    unfold slopeStart
    nlinarith only [mul_lt_mul_of_pos_left hnhi (show (0 : ℤ) < 16 * q by positivity)]
  have hident : 1024 * ((v : ℤ) * q) = 1024 * p * m + 1024 * u := by rw [hu]; ring
  have h1 : 1024 * u ≤ max 0 u * m := by
    calc
      1024 * u ≤ 1024 * max 0 u := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
      _ ≤ max 0 u * m := by
        rw [mul_comm (1024 : ℤ)]
        exact mul_le_mul_of_nonneg_left hm' (le_max_left _ _)
  have h2 : min 0 u * m ≤ 1024 * u := by
    calc
      min 0 u * m ≤ min 0 u * 1024 := mul_le_mul_of_nonpos_left hm' (min_le_left _ _)
      _ ≤ 1024 * u := by
        rw [mul_comm (min 0 u)]
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  change slopeCompatible n q p u = true
  simp only [slopeCompatible, decide_eq_true_eq]
  constructor
  · apply le_of_mul_le_mul_right _ hmp
    nlinarith only [hnlo', hident, h1]
  · apply lt_of_mul_lt_mul_right _ hmp.le
    nlinarith only [hnhi', hident, h2]

private theorem slope_bin_unique {n q : ℕ} (hq : q ≤ 24) {p u : ℤ}
    (hu : -148 ≤ u ∧ u ≤ 148) (hc : slopeCompatible n q p u = true) : p = slopeP n q := by
  simp only [slopeCompatible, decide_eq_true_eq] at hc
  have hmax : max 0 u ≤ 148 := max_le (by norm_num) hu.2
  have hmin : -148 ≤ min 0 u := le_min (by norm_num) hu.1
  have hq' : (q : ℤ) ≤ 24 := by exact_mod_cast hq
  unfold slopeP
  omega

private theorem slope_num_bounds {p u : ℤ} {k : ℕ} (hk : 0 < k)
    (h : slopeMode (u * k) (p * k)) : (-148 ≤ u ∧ u ≤ 148) ∧ (0 ≤ p ∧ p ≤ 64) := by
  obtain ⟨⟨⟨hau, hbu⟩, ⟨hap, hbp⟩⟩, _⟩ := h
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · by_contra! hc
    have hle : u * (k : ℤ) ≤ u := by simpa using mul_le_mul_of_nonpos_left hk' (show u ≤ 0 by omega)
    omega
  · by_contra! hc
    have hle : u ≤ u * (k : ℤ) := by simpa using mul_le_mul_of_nonneg_left hk' (show 0 ≤ u by omega)
    omega
  · exact nonneg_of_mul_nonneg_left hap (by omega)
  · by_contra! hc
    have hle : p ≤ p * (k : ℤ) := by simpa using mul_le_mul_of_nonneg_left hk' (show 0 ≤ p by omega)
    omega

private noncomputable def slopeResonances (m v : ℕ) : Finset ((ℤ × ℤ) × ℕ) :=
  (positiveModes ×ˢ Finset.Icc 1 24).filter fun x ↦
    x.1.1 + x.1.2 * (m : ℤ) = (x.2 * v : ℕ)

private def slopeU (m v q : ℕ) (p : ℤ) : ℤ := (v : ℤ) * q - (m : ℤ) * p

private def slopeDecode (n m v : ℕ) (r : Σ _ : ℕ, ℕ) : (ℤ × ℤ) × ℕ :=
  let p := slopeP n r.1
  let u := slopeU m v r.1 p
  ((u * (r.2 : ℤ), p * (r.2 : ℤ)), r.1 * r.2)

private def slopeCells (n m v : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  ((Finset.Icc 1 24).sigma fun q ↦ Finset.Icc 1 (24 / q)).filter fun r ↦
    (slopeP n r.1).toNat.Coprime r.1 ∧
      slopeMode (slopeDecode n m v r).1.1 (slopeDecode n m v r).1.2

private def slopeEncode (x : (ℤ × ℤ) × ℕ) : Σ _ : ℕ, ℕ :=
  let k := x.1.2.toNat.gcd x.2
  ⟨x.2 / k, k⟩

private theorem slopeDecode_encode {m v : ℕ} (hm : 1024 ≤ m) {x : (ℤ × ℤ) × ℕ}
    (hx : x ∈ slopeResonances m v) :
    slopeEncode x ∈ slopeCells (64 * v / m) m v ∧ slopeDecode (64 * v / m) m v (slopeEncode x) = x := by
  rcases x with ⟨⟨a,b⟩,j⟩
  simp only [slopeResonances, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
  obtain ⟨⟨hab, hj, hj'⟩, hr⟩ := hx
  have hmode : slopeMode a b := (mem_positiveModes _).mp hab
  let k := b.toNat.gcd j
  let p := b.toNat / k
  let q := j / k
  let u := slopeU m v q p
  have hk : 0 < k := Nat.gcd_pos_of_pos_right _ (by omega)
  have hqj : q * k = j := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hpb' : p * k = b.toNat := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hpb : (p : ℤ) * k = b := by
    rw [← Nat.cast_mul, hpb', Int.toNat_of_nonneg hmode.1.2.1]
  have hq : 0 < q := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, zero_mul] at hqj
    exact (Nat.ne_of_gt hj) hqj.symm
  have hq' : q ≤ 24 := (Nat.div_le_self j k).trans hj'
  have hk' : k ≤ 24 / q := (Nat.le_div_iff_mul_le hq).mpr (by simpa [mul_comm k q, hqj] using hj')
  have hua : u * (k : ℤ) = a := by
    dsimp only [u, slopeU]
    have hqj' : (q : ℤ) * k = j := by exact_mod_cast hqj
    push_cast at hr
    calc
      ((v : ℤ) * q - (m : ℤ) * p) * k = v * ((q : ℤ) * k) - m * ((p : ℤ) * k) := by ring
      _ = a := by rw [hqj', hpb]; linarith only [hr]
  have hmode' : slopeMode (u * (k : ℤ)) ((p : ℤ) * k) := by rwa [hua, hpb]
  have hpn : (p : ℤ) = slopeP (64 * v / m) q :=
    slope_bin_unique hq' (slope_num_bounds hk hmode').1 (slope_bin_arith hm hq rfl)
  have hcop : p.Coprime q := Nat.coprime_div_gcd_div_gcd hk
  change (⟨q, k⟩ : Σ _ : ℕ, ℕ) ∈ slopeCells (64 * v / m) m v ∧
    slopeDecode (64 * v / m) m v ⟨q, k⟩ = ((a,b),j)
  have hdec : slopeDecode (64 * v / m) m v ⟨q, k⟩ = ((a,b),j) := by
    dsimp only [slopeDecode]
    rw [← hpn, ← show u = slopeU m v q p from rfl, hua, hpb, hqj]
  refine ⟨?_, hdec⟩
  simp only [slopeCells, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, hdec]
  exact ⟨⟨⟨hq, hq'⟩, ⟨hk, hk'⟩⟩, by rw [← hpn, Int.toNat_natCast]; exact hcop, hmode⟩

private theorem slopeEncode_decode {n m v : ℕ} {r : Σ _ : ℕ, ℕ}
    (hr : r ∈ slopeCells n m v) :
    slopeDecode n m v r ∈ slopeResonances m v ∧ slopeEncode (slopeDecode n m v r) = r := by
  rcases r with ⟨q,k⟩
  simp only [slopeCells, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hr
  obtain ⟨⟨⟨hq, _⟩, ⟨hk, hk'⟩⟩, hcop, hmode⟩ := hr
  let p := slopeP n q
  let u := slopeU m v q p
  have hmode' : slopeMode (u * (k : ℤ)) (p * (k : ℤ)) := hmode
  have hp := (slope_num_bounds hk hmode').2.1
  have hj' : q * k ≤ 24 := by simpa [mul_comm k q] using (Nat.le_div_iff_mul_le hq).mp hk'
  have hj : 1 ≤ q * k := Nat.mul_pos hq hk
  constructor
  · simp only [slopeResonances, slopeDecode, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨(mem_positiveModes _).mpr hmode', hj, hj'⟩, ?_⟩
    unfold slopeU
    push_cast
    ring
  · have hb : (p * (k : ℤ)).toNat = p.toNat * k := by
      calc
        (p * (k : ℤ)).toNat = (((p.toNat : ℤ) * (k : ℤ))).toNat := by rw [Int.toNat_of_nonneg hp]
        _ = _ := by rw [← Nat.cast_mul, Int.toNat_natCast]
    have hg : (p.toNat * k).gcd (q * k) = k := by
      rw [Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
    change (⟨q * k / (p * (k : ℤ)).toNat.gcd (q * k), (p * (k : ℤ)).toNat.gcd (q*k)⟩ :
      Σ _ : ℕ, ℕ) = ⟨q,k⟩
    rw [hb, hg, Nat.mul_div_cancel q hk]

private theorem slope_regroup (T : ℤ → ℤ → ℕ → ℤ) {m v : ℕ} (hm : 1024 ≤ m) :
    (∑ x ∈ slopeResonances m v, T x.1.1 x.1.2 x.2) =
      ∑ r ∈ slopeCells (64 * v / m) m v,
        T (slopeDecode (64 * v / m) m v r).1.1 (slopeDecode (64 * v / m) m v r).1.2
          (slopeDecode (64 * v / m) m v r).2 := by
  refine Finset.sum_bij' (fun x _ ↦ slopeEncode x) (fun r _ ↦ slopeDecode (64 * v / m) m v r)
    (fun _ hx ↦ (slopeDecode_encode hm hx).1) (fun _ hr ↦ (slopeEncode_decode hr).1)
    (fun _ hx ↦ (slopeDecode_encode hm hx).2) (fun _ hr ↦ (slopeEncode_decode hr).2) ?_
  intro x hx
  rw [(slopeDecode_encode hm hx).2]

end RunnerTorus

namespace RunnerTorus

private def intervalSlopeStart (n q : ℕ) : ℤ := 8 * (q : ℤ) * n

private def intervalPMin (lo q : ℕ) : ℕ := ((intervalSlopeStart lo q + 875) / 1024).toNat

private def intervalPMax (hi q : ℕ) : ℕ := min 64 (((intervalSlopeStart hi q + 147) / 1024).toNat)

private def intervalOffsetBounds (lo hi q p : ℕ) : ℤ × ℤ :=
  let a := intervalSlopeStart lo q - 1024 * (p : ℤ)
  let b := intervalSlopeStart hi q - 1024 * (p : ℤ)
  (if p = 0 then max 1 a else if 0 < a then a else -148,
    if b ≤ 0 then b - 1 else 148)

private def intervalSlopeOffsets (lo hi q p : ℕ) : List ℤ :=
  let (a, b) := intervalOffsetBounds lo hi q p
  (List.range (b - a + 1).toNat).map fun (i : ℕ) ↦ a + (i : ℤ)

private def slopeKLimit (bound : ℕ) (a : ℤ) : ℕ :=
  if a = 0 then 24 else bound / a.natAbs

private def intervalSlopeGroup (T : ℤ → ℤ → ℕ → ℤ) (p q : ℕ) (u : ℤ) : ℤ :=
  if p = 0 ∧ u ≤ 0 then 0 else
    ((List.range (min (24 / q) (min (slopeKLimit 64 p) (slopeKLimit 148 u)))).map fun i ↦
      let k : ℕ := i + 1
      T (u * (k : ℤ)) ((p * k : ℕ) : ℤ) (q * k)).sum

private def intervalSlopePart (T : ℤ → ℤ → ℕ → ℤ) (lo hi q p : ℕ) : ℤ :=
  if p.Coprime q then
    ((intervalSlopeOffsets lo hi q p).map (intervalSlopeGroup T p q)).foldl max 0
  else 0

private def intervalSumRange (l r : ℕ) (f : ℕ → ℤ) : ℤ :=
  ((List.range (r + 1 - l)).map fun i ↦ f (l + i)).sum

/-- Upper bound for resonant corrections when `lo ≤ ⌊128 v/m⌋ < hi`. -/
def slopeIntervalUpper (T : ℤ → ℤ → ℕ → ℤ) (lo hi : ℕ) : ℤ :=
  ((List.range 24).map fun i ↦
    let q := i + 1
    intervalSumRange (intervalPMin lo q) (intervalPMax hi q) (intervalSlopePart T lo hi q)).sum

private theorem intervalSumRange_eq (l r : ℕ) (f : ℕ → ℤ) :
    intervalSumRange l r f = ∑ i ∈ Finset.Icc l r, f i := by
  unfold intervalSumRange
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  apply Finset.sum_bij (fun j _ ↦ l + j)
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_Icc] at *
    omega
  · intro a _ b _ h
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    exact ⟨j - l, Finset.mem_range.mpr (by omega), by omega⟩
  · intros; rfl

private theorem intervalSlopeGroup_eq (T : ℤ → ℤ → ℕ → ℤ) (p q : ℕ) (u : ℤ) :
    intervalSlopeGroup T p q u = slopeGroup T p q u := by
  rw [slopeGroup_sum]
  unfold intervalSlopeGroup
  split <;> rename_i hzero
  · symm
    apply Finset.sum_eq_zero
    intro k hk
    have hkz : (0 : ℤ) ≤ k := by positivity
    exact if_neg fun h ↦ by
      have hu := mul_nonpos_of_nonpos_of_nonneg hzero.2 hkz
      have hh := h.2
      rw [hzero.1, Nat.cast_zero, zero_mul] at hh
      omega
  · rw [slopeSumRange _ (fun k ↦ T (u * (k : ℤ)) ((p * k : ℕ) : ℤ) (q * k))]
    have hqk : 24 / q ≤ 24 := Nat.div_le_self _ _
    have hlim (a : ℤ) (b k : ℕ) (hk : k ≤ 24 / q) : k ≤ slopeKLimit b a ↔ a.natAbs * k ≤ b := by
      unfold slopeKLimit
      by_cases ha : a = 0
      · simp [ha, hk.trans hqk]
      · rw [if_neg ha, Nat.le_div_iff_mul_le (show 0 < a.natAbs by omega), mul_comm]
    have hvalid (k : ℕ) (hk : k ∈ Finset.Icc 1 (24 / q)) :
        k ≤ min (24 / q) (min (slopeKLimit 64 (p : ℤ)) (slopeKLimit 148 u)) ↔
          slopeMode (u * (k : ℤ)) ((p : ℤ) * (k : ℤ)) := by
      have hk' := (Finset.mem_Icc.mp hk).2
      have hkpos : (0 : ℤ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hp0 : (0 : ℤ) ≤ p := by positivity
      have hprod : (0 : ℤ) < (p : ℤ) * k ∨ 0 < u * (k : ℤ) := by
        rcases Nat.eq_zero_or_pos p with hp | hp
        · exact Or.inr (mul_pos (lt_of_not_ge (fun h ↦ hzero ⟨hp, h⟩)) hkpos)
        · exact Or.inl (mul_pos (by exact_mod_cast hp) hkpos)
      simp only [le_min_iff, hlim _ _ _ hk', Int.natAbs_natCast, hk', true_and, slopeMode,
        mul_nonneg hp0 hkpos.le, hprod, and_true]
      have hB : ((p : ℤ) * (k : ℤ) ≤ 64) ↔ p * k ≤ 64 := by exact_mod_cast Iff.rfl
      have hA : (-148 ≤ u * (k : ℤ) ∧ u * (k : ℤ) ≤ 148) ↔ u.natAbs * k ≤ 148 := by
        rw [← abs_le, ← Int.natCast_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
        exact_mod_cast Iff.rfl
      rw [hA, hB, and_comm]
    symm
    rw [← Finset.sum_filter]
    have hs : (Finset.Icc 1 (24 / q)).filter
        (fun k : ℕ ↦ slopeMode (u * (k : ℤ)) ((p : ℤ) * (k : ℤ))) =
        Finset.Icc 1 (min (24 / q) (min (slopeKLimit 64 (p : ℤ)) (slopeKLimit 148 u))) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hk, hm⟩
        exact ⟨hk.1, (hvalid k (Finset.mem_Icc.mpr hk)).mpr hm⟩
      · rintro ⟨hk, hlim⟩
        have hm : 1 ≤ k ∧ k ≤ 24 / q := ⟨hk, hlim.trans (min_le_left _ _)⟩
        exact ⟨hm, (hvalid k (Finset.mem_Icc.mpr hm)).mp hlim⟩
    rw [hs]
    simp only [Nat.cast_mul]

private theorem intervalFold_le {x : ℤ} {xs : List ℤ} {y : ℤ} (h : x ≤ y ∨ x ∈ xs) :
    x ≤ xs.foldl max y := by
  induction xs generalizing y with
  | nil => simpa using h
  | cons a xs ih =>
    apply ih
    rcases h with h | h
    · exact Or.inl (h.trans (le_max_left _ _))
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl (le_max_right _ _)
      · exact Or.inr h

private theorem intervalSlopePart_nonneg (T : ℤ → ℤ → ℕ → ℤ) (lo hi q p : ℕ) :
    0 ≤ intervalSlopePart T lo hi q p := by
  unfold intervalSlopePart
  split
  · exact intervalFold_le (Or.inl le_rfl)
  · rfl

private theorem intervalSlope_arith {m v q lo hi : ℕ} (hm : 1024 ≤ m) (hq : 0 < q)
    (hlo : lo ≤ 128 * v / m) (hhi : 128 * v / m < hi) (p : ℤ) :
    intervalSlopeStart lo q ≤ 1024 * p + max 0 (slopeU m v q p) ∧
      1024 * p + min 0 (slopeU m v q p) < intervalSlopeStart hi q := by
  let u := slopeU m v q p
  have hm' : (1024 : ℤ) ≤ m := by exact_mod_cast hm
  have hmp : (0 : ℤ) < m := by omega
  have hqp : (0 : ℤ) < q := by exact_mod_cast hq
  have hnlo : (lo : ℤ) * m ≤ 128 * (v : ℤ) := by
    exact_mod_cast (Nat.le_div_iff_mul_le (show 0 < m by omega)).mp hlo
  have hnhi : 128 * (v : ℤ) < (hi : ℤ) * m := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul (show 0 < m by omega)).mp hhi
  have hloc : intervalSlopeStart lo q * m ≤ 1024 * ((v : ℤ) * q) := by
    unfold intervalSlopeStart
    nlinarith only [mul_le_mul_of_nonneg_left hnlo (show (0 : ℤ) ≤ 8 * q by positivity)]
  have hhic : 1024 * ((v : ℤ) * q) < intervalSlopeStart hi q * m := by
    unfold intervalSlopeStart
    nlinarith only [mul_lt_mul_of_pos_left hnhi (show (0 : ℤ) < 8 * q by positivity)]
  have hident : 1024 * ((v : ℤ) * q) = 1024 * p * m + 1024 * u := by dsimp [u, slopeU]; ring
  have h1 : 1024 * u ≤ max 0 u * m := by
    calc
      1024 * u ≤ 1024 * max 0 u := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
      _ ≤ max 0 u * m := by
        rw [mul_comm (1024 : ℤ)]
        exact mul_le_mul_of_nonneg_left hm' (le_max_left _ _)
  have h2 : min 0 u * m ≤ 1024 * u := by
    calc
      min 0 u * m ≤ min 0 u * 1024 := mul_le_mul_of_nonpos_left hm' (min_le_left _ _)
      _ ≤ 1024 * u := by
        rw [mul_comm (min 0 u)]
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  change intervalSlopeStart lo q ≤ 1024 * p + max 0 u ∧ 1024 * p + min 0 u < intervalSlopeStart hi q
  constructor
  · apply le_of_mul_le_mul_right _ hmp
    nlinarith only [hloc, hident, h1]
  · apply lt_of_mul_lt_mul_right _ hmp.le
    nlinarith only [hhic, hident, h2]

private theorem intervalSlope_memOffsets {lo hi q p k : ℕ} {u : ℤ}
    (hk : 0 < k) (hm : slopeMode (u * (k : ℤ)) ((p : ℤ) * (k : ℤ)))
    (h : intervalSlopeStart lo q ≤ 1024 * (p : ℤ) + max 0 u ∧
      1024 * (p : ℤ) + min 0 u < intervalSlopeStart hi q) :
    u ∈ intervalSlopeOffsets lo hi q p := by
  have hu := (slope_num_bounds hk hm).1
  have hb : (intervalOffsetBounds lo hi q p).1 ≤ u ∧ u ≤ (intervalOffsetBounds lo hi q p).2 := by
    dsimp only [intervalOffsetBounds]
    constructor
    · split <;> rename_i hp
      · have hu' : 0 < u := by
          have hp' : (p : ℤ) = 0 := by exact_mod_cast hp
          have ht := hm.2
          rw [hp', zero_mul] at ht
          exact pos_of_mul_pos_left (ht.resolve_left (by omega)) (by positivity)
        omega
      · split <;> omega
    · split <;> omega
  dsimp only [intervalSlopeOffsets]
  refine List.mem_map.mpr ⟨(u - (intervalOffsetBounds lo hi q p).1).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega

private theorem intervalSlope_bound {T : ℤ → ℤ → ℕ → ℤ} {m v lo hi q : ℕ}
    (hm : 1024 ≤ m) (hq : 0 < q) (hlo : lo ≤ 128 * v / m) (hhi : 128 * v / m < hi)
    (p : ℤ) :
    (if p.toNat.Coprime q then slopeGroup T p q (slopeU m v q p) else 0) ≤
      ∑ r ∈ Finset.Icc (intervalPMin lo q) (intervalPMax hi q), intervalSlopePart T lo hi q r := by
  let u := slopeU m v q p
  let s := Finset.Icc (intervalPMin lo q) (intervalPMax hi q)
  change (if p.toNat.Coprime q then slopeGroup T p q u else 0) ≤ ∑ r ∈ s, intervalSlopePart T lo hi q r
  have hnonneg : 0 ≤ ∑ r ∈ s, intervalSlopePart T lo hi q r :=
    Finset.sum_nonneg fun r _ ↦ intervalSlopePart_nonneg T lo hi q r
  by_cases hcop : p.toNat.Coprime q
  · rw [if_pos hcop]
    by_cases hex : ∃ k ∈ Finset.Icc 1 (24 / q), slopeMode (u * (k : ℤ)) (p * (k : ℤ))
    · obtain ⟨k, hk, hmode⟩ := hex
      have hkpos := (Finset.mem_Icc.mp hk).1
      have h := slope_num_bounds hkpos hmode
      have hp : (p.toNat : ℤ) = p := Int.toNat_of_nonneg h.2.1
      have hac := intervalSlope_arith hm hq hlo hhi p
      have hmem : p.toNat ∈ s := by
        have hmax : max 0 u ≤ 148 := max_le (by norm_num) h.1.2
        have hmin : -148 ≤ min 0 u := le_min (by norm_num) h.1.1
        dsimp only [s, intervalPMin, intervalPMax]
        simp only [Finset.mem_Icc, le_min_iff]
        omega
      change intervalSlopeStart lo q ≤ 1024 * p + max 0 u ∧
        1024 * p + min 0 u < intervalSlopeStart hi q at hac
      rw [← hp] at hmode hac
      have hoff := intervalSlope_memOffsets hkpos hmode hac
      have hpart : slopeGroup T p q u ≤ intervalSlopePart T lo hi q p.toNat := by
        rw [← hp, ← intervalSlopeGroup_eq T p.toNat q u]
        unfold intervalSlopePart
        simp only [Int.toNat_natCast, if_pos hcop]
        exact intervalFold_le (Or.inr (List.mem_map.mpr ⟨u, hoff, rfl⟩))
      exact hpart.trans (Finset.single_le_sum (fun r _ ↦ intervalSlopePart_nonneg T lo hi q r) hmem)
    · have hz : slopeGroup T p q u = 0 := by
        rw [slopeGroup_sum]
        exact Finset.sum_eq_zero fun k hk ↦ if_neg fun h ↦ hex ⟨k, hk, h⟩
      rwa [hz]
  · rwa [if_neg hcop]

private theorem slope_resonance_le_interval (T : ℤ → ℤ → ℕ → ℤ) {m v lo hi : ℕ} (hm : 1024 ≤ m)
    (hlo : lo ≤ 128 * v / m) (hhi : 128 * v / m < hi) :
    (∑ x ∈ slopeResonances m v, T x.1.1 x.1.2 x.2) ≤ slopeIntervalUpper T lo hi := by
  rw [slope_regroup T hm]
  unfold slopeCells slopeIntervalUpper
  rw [Finset.sum_filter, Finset.sum_sigma, slopeSumRange 24 (fun q ↦
    intervalSumRange (intervalPMin lo q) (intervalPMax hi q) (intervalSlopePart T lo hi q))]
  apply Finset.sum_le_sum
  intro q hq
  let p := slopeP (64 * v / m) q
  let u := slopeU m v q p
  change (∑ k ∈ Finset.Icc 1 (24 / q),
      if p.toNat.Coprime q ∧ slopeMode (u * (k : ℤ)) (p * (k : ℤ)) then
        T (u * (k : ℤ)) (p * (k : ℤ)) (q * k) else 0) ≤
    intervalSumRange (intervalPMin lo q) (intervalPMax hi q) (intervalSlopePart T lo hi q)
  have heq : (∑ k ∈ Finset.Icc 1 (24 / q),
    if p.toNat.Coprime q ∧ slopeMode (u * (k : ℤ)) (p * (k : ℤ)) then
      T (u * (k : ℤ)) (p * (k : ℤ)) (q * k) else 0) =
      if p.toNat.Coprime q then slopeGroup T p q u else 0 := by
    by_cases hc : p.toNat.Coprime q
    · rw [if_pos hc, slopeGroup_sum]
      exact Finset.sum_congr rfl fun k _ ↦ if_congr (and_iff_right hc) rfl rfl
    · simp [hc]
  rw [heq, intervalSumRange_eq]
  exact intervalSlope_bound hm (Finset.mem_Icc.mp hq).1 hlo hhi p

/-- Multiply the rounded numerators directly to avoid division during the interval check. -/
def intervalSlopeTerm (A : ℤ → ℤ → ℤ) (C : ℕ → ℤ) (error a b : ℤ) (j : ℕ) : ℤ :=
  C j * A a b + error * |C j|

theorem weightTerm_le_intervalSlopeTerm (A : ℤ → ℤ → ℤ) (C : ℕ → ℤ) (c : ℕ → ℝ)
    {error a b : ℤ} {j : ℕ} (hA : |10^9 * weightCoeff a b - (A a b : ℝ)| ≤ (error : ℝ))
    (hC : 2 * c j = (C j : ℝ) / 10^9) :
    2 * (weightCoeff a b * c j) ≤ (intervalSlopeTerm A C error a b j : ℝ) / 10^18 := by
  have herr : (C j : ℝ) * (10^9 * weightCoeff a b - (A a b : ℝ)) ≤ (error : ℝ) * |(C j : ℝ)| := calc
    _ ≤ |(C j : ℝ) * (10^9 * weightCoeff a b - (A a b : ℝ))| := le_abs_self _
    _ ≤ _ := by rw [abs_mul, mul_comm (error : ℝ)]; exact mul_le_mul_of_nonneg_left hA (abs_nonneg _)
  rw [show 2 * (weightCoeff a b * c j) = weightCoeff a b * (2 * c j) by ring, hC]
  simp only [intervalSlopeTerm, Int.cast_add, Int.cast_mul, Int.cast_abs]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 10^18)).mpr
  have he : (weightCoeff a b * ((C j : ℝ) / 10^9)) * 10^18 =
      (C j : ℝ) * (10^9 * weightCoeff a b) := by ring
  rw [he]
  linarith only [herr]

private theorem freeExpression_le_slopeResonances {m v : ℕ} (c : ℕ → ℝ)
    (T : ℤ → ℤ → ℕ → ℤ) {scale : ℝ}
    (hT : ∀ a b : ℤ, ∀ j ∈ Finset.Icc (1 : ℕ) 24,
      ((-148 ≤ a ∧ a ≤ 148) ∧ (0 ≤ b ∧ b ≤ 64)) ∧ (0 < b ∨ 0 < a) →
      2 * (weightCoeff a b * c j) ≤ (T a b j : ℝ) / scale) :
    freeExpression c m v ≤ c 0 + ((∑ x ∈ slopeResonances m v, T x.1.1 x.1.2 x.2 : ℤ) : ℝ) / scale := by
  unfold freeExpression
  apply add_le_add_right
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [← Finset.sum_product _ _ (fun x : (ℤ × ℤ) × ℕ ↦
    if x.1.1 + x.1.2 * (m : ℤ) = (x.2 * v : ℕ) then 2 * (weightCoeff x.1.1 x.1.2 * c x.2) else 0),
    ← Finset.sum_filter]
  change (∑ x ∈ slopeResonances m v, 2 * (weightCoeff x.1.1 x.1.2 * c x.2)) ≤ _
  rw [Int.cast_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro x hx
  simp only [slopeResonances, Finset.mem_filter, Finset.mem_product] at hx
  exact hT _ _ _ hx.1.2 ((mem_positiveModes _).mp hx.1.1)

private theorem slope_resonances_empty {m v : ℕ} (hm : 1024 ≤ m) (hv : 8211 ≤ 128 * v / m) :
    slopeResonances m v = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  simp only [slopeResonances, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
  obtain ⟨⟨hmode, hj, _⟩, hr⟩ := hx
  have hh := (mem_positiveModes _).mp hmode
  have hm' : (1024 : ℤ) ≤ m := by exact_mod_cast hm
  have hv' : (8211 : ℤ) * m ≤ 128 * (v : ℤ) := by
    exact_mod_cast (Nat.le_div_iff_mul_le (show 0 < m by omega)).mp hv
  have hjv : (v : ℤ) ≤ (x.2 : ℤ) * v := by
    have hj' : (1 : ℤ) ≤ x.2 := by exact_mod_cast hj
    simpa using mul_le_mul_of_nonneg_right hj' (show (0 : ℤ) ≤ v by positivity)
  have hb := mul_le_mul_of_nonneg_right hh.1.2.2 (show (0 : ℤ) ≤ m by positivity)
  push_cast at hr
  nlinarith only [hh.1.1.2, hm', hv', hjv, hb, hr]

/-- A cover of the finite slope range gives a uniform Fourier bound. -/
theorem freeExpression_le_of_slopeIntervals {m v : ℕ} (hm : 1024 ≤ m) (c : ℕ → ℝ)
    (T : ℤ → ℤ → ℕ → ℤ) {scale : ℝ} (hs : 0 < scale) {cap : ℤ} (hc : 0 ≤ cap)
    (hT : ∀ a b : ℤ, ∀ j ∈ Finset.Icc (1 : ℕ) 24,
      ((-148 ≤ a ∧ a ≤ 148) ∧ (0 ≤ b ∧ b ≤ 64)) ∧ (0 < b ∨ 0 < a) →
      2 * (weightCoeff a b * c j) ≤ (T a b j : ℝ) / scale)
    (hcover : ∀ n < 8211, ∃ lo hi, lo ≤ n ∧ n < hi ∧ slopeIntervalUpper T lo hi ≤ cap) :
    freeExpression c m v ≤ c 0 + (cap : ℝ) / scale := by
  refine (freeExpression_le_slopeResonances c T hT).trans ?_
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ hs.le
  norm_cast
  by_cases hv : 128 * v / m < 8211
  · obtain ⟨lo, hi, hlo, hhi, hcap⟩ := hcover _ hv
    exact (slope_resonance_le_interval T hm hlo hhi).trans hcap
  · rw [slope_resonances_empty hm (by omega), Finset.sum_empty]
    exact hc

/-- Verify all adjacent intervals in a list of increasing right endpoints. -/
def slopeIntervalsOK (T : ℤ → ℤ → ℕ → ℤ) (cap : ℤ) : ℕ → List ℕ → Bool
  | _, [] => true
  | lo, hi :: rest => decide (slopeIntervalUpper T lo hi ≤ cap) && slopeIntervalsOK T cap hi rest

theorem slopeInterval_exists_of_OK {T : ℤ → ℤ → ℕ → ℤ} {cap : ℤ} {n lo : ℕ} {ends : List ℕ}
    (h : slopeIntervalsOK T cap lo ends = true) (hlo : lo ≤ n) (hhi : n < ends.getLastD lo) :
    ∃ a b, a ≤ n ∧ n < b ∧ slopeIntervalUpper T a b ≤ cap := by
  induction ends generalizing lo with
  | nil => simp at hhi; omega
  | cons hi rest ih =>
    simp only [slopeIntervalsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hn : n < hi
    · exact ⟨lo, hi, hlo, hn, h.1⟩
    · apply ih h.2 (by omega)
      rwa [List.getLastD_cons] at hhi

end RunnerTorus

namespace RunnerTorus

private def slopeMajorantC (j : ℕ) : ℤ :=
  2 * (RunnerMajorant.rounded[j]?.getD 0)

private theorem slopeMajorantC_cast (j : ℕ) :
    2 * (RunnerMajorant.majorantCoeff j : ℝ) = (slopeMajorantC j : ℝ) / 10^9 := by
  simp only [RunnerMajorant.majorantCoeff, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat,
    slopeMajorantC, Int.cast_mul, Int.cast_ofNat]
  ring

private def slopeMajorantTerm : ℤ → ℤ → ℕ → ℤ := intervalSlopeTerm weightLookup slopeMajorantC 32

end RunnerTorus

namespace RunnerTorus

private def slopeTile (u : ℤ) : ℕ := (u + 148).toNat / 32

private def slopeTileRange (lo hi : ℤ) : List ℕ :=
  (List.range (slopeTile hi + 1 - slopeTile lo)).map (slopeTile lo + ·)

private def slopeTileUpper (U : ℕ → ℕ → ℕ → ℤ) (lo hi q p : ℕ) : ℤ :=
  let bounds := intervalOffsetBounds lo hi q p
  if bounds.1 ≤ bounds.2 then
    ((slopeTileRange bounds.1 bounds.2).map (U p q)).foldl max 0
  else 0

private def slopeFastPart (T : ℤ → ℤ → ℕ → ℤ) (U : ℕ → ℕ → ℕ → ℤ)
    (lo hi q p : ℕ) : ℤ :=
  if 12 < q ∨ 32 < p then
    if p.Coprime q then slopeTileUpper U lo hi q p else 0
  else intervalSlopePart T lo hi q p

private def slopeFastUpper (T : ℤ → ℤ → ℕ → ℤ) (U : ℕ → ℕ → ℕ → ℤ) (lo hi : ℕ) : ℤ :=
  ((List.range 24).map fun i ↦
    let q := i + 1
    intervalSumRange (intervalPMin lo q) (intervalPMax hi q) (slopeFastPart T U lo hi q)).sum

private theorem slopeTile_mem {a b u : ℤ} (ha : a ≤ u) (hb : u ≤ b) :
    slopeTile u ∈ slopeTileRange a b := by
  have hle (x y : ℤ) (h : x ≤ y) : slopeTile x ≤ slopeTile y := by
    exact Nat.div_le_div_right (Int.toNat_le_toNat (by omega))
  have hl := hle a u ha
  have hh := hle u b hb
  apply List.mem_map.mpr
  exact ⟨slopeTile u - slopeTile a, List.mem_range.mpr (by omega), by omega⟩

private theorem slopeTile_nonneg (U : ℕ → ℕ → ℕ → ℤ) (lo hi q p : ℕ) :
    0 ≤ slopeTileUpper U lo hi q p := by
  dsimp only [slopeTileUpper]
  split
  · exact intervalFold_le (Or.inl le_rfl)
  · exact le_rfl

private theorem slopeFold_max_le {xs : List ℤ} {x a : ℤ} (ha : a ≤ x)
    (hx : ∀ y ∈ xs, y ≤ x) : xs.foldl max a ≤ x := by
  induction xs generalizing a with
  | nil => exact ha
  | cons y ys ih =>
    apply ih (max_le ha (hx y (by simp)))
    exact fun z hz ↦ hx z (List.mem_cons_of_mem _ hz)

private theorem slopeOffsetBounds_within (lo hi q p : ℕ) :
    -148 ≤ (intervalOffsetBounds lo hi q p).1 ∧ (intervalOffsetBounds lo hi q p).2 ≤ 148 := by
  dsimp only [intervalOffsetBounds]
  constructor
  · split
    · omega
    · split <;> omega
  · split <;> omega

private theorem slopeOffsetBounds_mem {lo hi q p : ℕ} {u : ℤ}
    (hu : u ∈ intervalSlopeOffsets lo hi q p) :
    (intervalOffsetBounds lo hi q p).1 ≤ u ∧ u ≤ (intervalOffsetBounds lo hi q p).2 := by
  let bounds := intervalOffsetBounds lo hi q p
  change u ∈ (List.range (bounds.2 - bounds.1 + 1).toNat).map
    (fun i : ℕ ↦ bounds.1 + (i : ℤ)) at hu
  obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hu
  have h := List.mem_range.mp hi'
  change bounds.1 ≤ bounds.1 + (i : ℤ) ∧ bounds.1 + (i : ℤ) ≤ bounds.2
  omega

private theorem slopeFastPart_bound {T : ℤ → ℤ → ℕ → ℤ} {U : ℕ → ℕ → ℕ → ℤ}
    (hU : ∀ (u : ℤ) (p q : ℕ), -148 ≤ u → u ≤ 148 → p ≤ 64 →
      T u p q ≤ U p q (slopeTile u)) (lo hi q p : ℕ) (hp : p ≤ 64) :
    intervalSlopePart T lo hi q p ≤ slopeFastPart T U lo hi q p := by
  by_cases hsingle : 12 < q ∨ 32 < p
  · rw [slopeFastPart, if_pos hsingle]
    unfold intervalSlopePart
    by_cases hcop : p.Coprime q
    · rw [if_pos hcop, if_pos hcop]
      apply slopeFold_max_le (slopeTile_nonneg U lo hi q p)
      intro x hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      have hu' := slopeOffsetBounds_mem hu
      have hbd := slopeOffsetBounds_within lo hi q p
      have hterm : T u p q ≤ slopeTileUpper U lo hi q p := by
        apply (hU u p q (hbd.1.trans hu'.1) (hu'.2.trans hbd.2) hp).trans
        unfold slopeTileUpper
        rw [if_pos (hu'.1.trans hu'.2)]
        exact intervalFold_le (Or.inr (List.mem_map.mpr ⟨slopeTile u, slopeTile_mem hu'.1 hu'.2, rfl⟩))
      have hq : 12 < q → 24 / q ≤ 1 := by
        intro h
        have hdiv : 24 / q < 2 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
        omega
      have hp' : 32 < p → slopeKLimit 64 p ≤ 1 := by
        intro h
        have hn : (p : ℤ) ≠ 0 := by omega
        simp only [slopeKLimit, if_neg hn, Int.natAbs_natCast]
        have hdiv : 64 / p < 2 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
        omega
      let n := min (24 / q) (min (slopeKLimit 64 p) (slopeKLimit 148 u))
      have hn : n ≤ 1 := hsingle.elim (fun h ↦ (min_le_left _ _).trans (hq h))
        (fun h ↦ (min_le_right _ _).trans ((min_le_left _ _).trans (hp' h)))
      unfold intervalSlopeGroup
      change (if p = 0 ∧ u ≤ 0 then 0 else
        ((List.range n).map fun i ↦ T (u * (i + 1 : ℕ)) ((p * (i + 1) : ℕ) : ℤ) (q * (i + 1))).sum) ≤ _
      by_cases hz : p = 0 ∧ u ≤ 0
      · rw [if_pos hz]; exact slopeTile_nonneg U lo hi q p
      rw [if_neg hz]
      have hn' : n = 0 ∨ n = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp hn
      rcases hn' with hn' | hn'
      · simpa [hn'] using slopeTile_nonneg U lo hi q p
      · simpa [hn', List.range_succ] using hterm
    · simp [hcop]
  · rw [slopeFastPart, if_neg hsingle]

private theorem slopeFastUpper_bound {T : ℤ → ℤ → ℕ → ℤ} {U : ℕ → ℕ → ℕ → ℤ}
    (hU : ∀ (u : ℤ) (p q : ℕ), -148 ≤ u → u ≤ 148 → p ≤ 64 →
      T u p q ≤ U p q (slopeTile u)) (lo hi : ℕ) :
    slopeIntervalUpper T lo hi ≤ slopeFastUpper T U lo hi := by
  unfold slopeIntervalUpper slopeFastUpper
  rw [slopeSumRange _ (fun q ↦ intervalSumRange (intervalPMin lo q) (intervalPMax hi q)
      (intervalSlopePart T lo hi q)),
    slopeSumRange _ (fun q ↦ intervalSumRange (intervalPMin lo q) (intervalPMax hi q)
      (slopeFastPart T U lo hi q))]
  apply Finset.sum_le_sum
  intro q _
  rw [intervalSumRange_eq, intervalSumRange_eq]
  apply Finset.sum_le_sum
  intro p hp
  exact slopeFastPart_bound hU lo hi q p ((Finset.mem_Icc.mp hp).2.trans (min_le_left _ _))

private def slopeFastOK (T : ℤ → ℤ → ℕ → ℤ) (U : ℕ → ℕ → ℕ → ℤ) (cap : ℤ) : ℕ → List ℕ → Bool
  | _, [] => true
  | lo, hi :: rest => decide (slopeFastUpper T U lo hi ≤ cap) && slopeFastOK T U cap hi rest

private theorem slopeInterval_of_FastOK {T : ℤ → ℤ → ℕ → ℤ} {U : ℕ → ℕ → ℕ → ℤ}
    (hU : ∀ (u : ℤ) (p q : ℕ), -148 ≤ u → u ≤ 148 → p ≤ 64 →
      T u p q ≤ U p q (slopeTile u)) {cap : ℤ} {n lo : ℕ} {ends : List ℕ}
    (h : slopeFastOK T U cap lo ends = true) (hlo : lo ≤ n) (hhi : n < ends.getLastD lo) :
    ∃ a b, a ≤ n ∧ n < b ∧ slopeIntervalUpper T a b ≤ cap := by
  induction ends generalizing lo with
  | nil => simp at hhi; omega
  | cons hi rest ih =>
    simp only [slopeFastOK, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hn : n < hi
    · exact ⟨lo, hi, hlo, hn, (slopeFastUpper_bound hU _ _).trans h.1⟩
    · apply ih h.2 (by omega)
      rwa [List.getLastD_cons] at hhi

end RunnerTorus

namespace RunnerTorus

private def slopeExtremaRows : Array ℕ := #[
  0x3b9cedb63b9a72c53bff452b3b6d2eea3db733503839647041822038338b448a482bb89928d3090a7735940028d3090a482bb8992c8fe4e941822038338b448a3d23ac7f39b7f8703bbe8b513b8104f0,
  0x3b9aebd33b99eaa33bb0d4633b533b793eb913ab3a2eebbf4119814835ecbf6d4554d5ea346388a84483598530b544c14243b45d3536c7b63fc4384f38ed30f73c4b1eb53a564d153babbf673b7756a6,
  0x3b9bd6cb3b9a88863be4476f3b772b7f3cd826d53977510041cd38f6372a30a141b78a6234ba20d345a56ade30f3d89941f8beaa35af3dcf3eebbf6e377e68713ce92d0a3ac129383bb5df553b7208c5,
  0x3b9ae6443b9979f23bbc31fa3b5ab8ee3ce690473a5360173fd9055034549b57415a7c9930fe9e4d449003c831bfe721420ad68733ab635240f7d08c395c7e973ceb05203ae3f5db3bb99d773b907e31,
  0x3b9b48d73b9a6d2b3bd8b1743b65894f3d97c0bd39a5fa764293a293363870ca43162c0530246d4d43f778bb34858aa642b24d99320f518d4010a47737a764b33c3d09d53a5c656d3baf66c63b894141,
  0x3b9b4c413b99d76f3bcdc3893b7066fa3e5365643aa6c335404368f1382984a042bd38812f66b9c543feeaab29017fac4236e75b330500b03de8f37d376f20a43d0ce5873a9f29c83bb662713b8e05f8,
  0x3b9b051d3b9a7e9e3bbd59393b61ade03c7a39473a21f7253f8d023937e5e8214286d3f532c081b3408e4e1933de81cf413c4315322001893eaff23d38a9e3233c7c92753afe9fa73bbb96433b8598df,
  0x3b9b49853b9a778d3bd497593b6bdbb93d64f2323a2710d5419df18938331038437de58a31bf849944b071332c284b6e4310eed23117b9ec405a5ae0379bf68b3c9a1d223a6bc3c83bb8d5b03b7531de,
  0x3b9b54a23b9a5b9c3bdebfce3b38d37e3dadd6623a72bf213fe90d80350535054197ab3e33cb10f74365ce06332bbef841fc28e634af576e3fc787cf3954fe183c9885193ac370ed3bb0aaa93b8c6ea3,
  0x3b9b9ffa3b9a2f8a3be18b623b3678d43cc3f79f399eafb1427c5b69352a714841b545883243e49f43c4c5ae341d58ee423bf272316c8b0b418710b0355cb96c3cc5de253afbb0413bb1fe5d3b8042c5,
  0x3b9b02fa3b9a6f273bbbe8fb3b7497d63d3b298c3a4117873e96a95d39421398445efa3436861a2b446f479931a77e8d421c9fb436ffd4b73e0040ec3977eec43c2331b83ac49f843ba8cd483b7f8aaa,
  0x3b9bca7f3b9a5f053bc5f6cc3b70f2893ce4b9f83a1600f4417d77b4366bfe22425d08b835b8216043069a1333a6ec4c41b7b0d23650b45a3eb4b50838688d1e3cfd0dfc3ad50d623bb59eb63b77a6a4,
  0x3b9b76ee3b9a577c3bd74bc43b67c0893ddc12263a2210f8414a1f9b37edac0f4281d76833dbdcff425408e730bdd1764191af7f35269f6840f5cf75375cd39a3c58c1b639cf9d623bbf2cec3b6d57af,
  0x3b9b6bde3b9a4c873bc1ce583b7069d33c61369c3a76928c40ff364137cb252b42ede48a34ef41c84244b7db34cceb3f41b8684b34a1a7b93f4733cf382fdb673c78b54f3b0c84da3ba396933b864824,
  0x3b9b1a9b3b9aacfb3bcedba63b70cbe43d16aaa93a9dc3e63fd5a8bf35c7fd6a433327073555a7a243e313db35efa114427f742e35c7202c3e83601736a047183c2cde3f3ab37f8f3bc4f3603b8659df,
  0x3b9b001d3b9a63693be76cc43b756b303ca4a1ca3a6f6a453fb67d5d3957c0323f99e78d3552a69142900642350fc0473f4002a5385a08c63f432a78396428a03c8efde53afd18c93bbffdbd3b825ef8,
  0x3b9b24553b9a15963bbdc91f3b75c1373ca76f253a63b48e3f71cff23867032842e8703d348ab9df433025ce368471da414297b7345cd5293e66527f38ec30843c8d872b3abe169f3bc009733b876836,
  0x3b9b0a5c3b9aab943bdb413f3b77baa43ce8ca5b3ada21bb3e9120cb38f9eb933ff660bd3477f54344600457359f7af73f75fbc43541ddc63d4f617b38cc27273c74a61c3a7541553bb20a8f3b7fe672,
  0x3b9ae5b63b9a5aaf3bce5b5b3b6f3db53d11250c3ac3a4343ebd6e81387826c340e9114136515adc3f01b3c43618db544165110936af58c83efe4a65383e8efd3bf3c0303b1fad973bab1f483b88c64d,
  0x3b9b023a3b9a8a123bc57c3e3b7c654f3c59e8983a7a50303d3bbdbf3960a9383e7e4d8b3872d0f03f3b11de3740e8e93e8aef9f3946c4e13d0902223a1bc21d3c51a9993aebc9b53bb403c83b90ab96,
  0x3b9b3d5d3b9a54073bbfd1683b7d33053c9832e33afe46243d489814394f1cb7400f99203667b77440fccb5c3558c5d23ec63a7f3820811a3d0a1b6739875d213c6bcadf3b10d8953bae4cde3b89fd1d,
  0x3b9aed153b9ab3373bb6c36b3b6a68d23c60b89a3a7170ad3f5bd62d38714aa54213155c36266c403fcb256e31dcd9a341039b0e36580c7b3d984f9a393603e83c58afcc3af3be6d3ba4ddde3b859096,
  0x3b9b5f213b9aab813bce123b3b779cc13c8caad03ac9bbc93da31f84381f673c3f39c597367b1cfc42477be434b17da53f02d3c336c20c783d9cd64b39a039403c9a8a073ade68443bb65e8d3b824ba9,
  0x3b9b6c743b9a95463baded683b76f9183c98f03c3a85e9713f92cefe390712d34078b92d36a140e64001c817359d504f3fe5faf236372ce33dcd2c9039854f7d3c681d6f3b144b043bae06203b813328,
  0x3b9b4bbe3b9aa54d3bab612b3b6a666c3c590b273a90828c3d857715391374a9423c2e8e38130f76437622293525977d40ef645a36d3abcf3dab1bdf3920a5cd3c36f30f3ac4bfb83ba843b23b76491d,
  0x3b9b22eb3b9ab2133bc34c803b848ace3c4737fe3ac87b7e3da82d4638dcaf3140ecde3333211bf442526d73352733cd40285a9338df34a63d10448a3a1228233c7032793b1acfe83bad40b23b9040be,
  0x3b9b06d53b9a60473ba48ca53b7fa1d53c7bbdff3b088e273ceb013e39e7b80a3f3c0a3d393c58993ed52385390a48293f5868953824bf603dd74e613a4c6a4f3be62b243b1bca163b9eadcb3b928080,
  0x3b9af2673b9a92363bbede3b3b8326f73c7b40623a7d0a5f3d11702a3a5a625f40908adc38bcd6913fcab12136b324693f33e2c7393ef1963cf90cdf39a5d74b3c02f91f3b0f64d33ba819393b8a197b,
  0x3b9b1f693b99edf13bab18e23b8ff1b53bfcc5643afec4353cfecf2539e3198e3e6c790436c9a7873e92c977384d082f3effe04d36ad57c73ddedde33a77a8af3bf1964d3b4f13ae3bac29de3b8c3edb,
  0x3b9acd783b9a4d643bb892183b79de9f3bfc8d753b2d4c833d32dac03a6663b13e496fc33967ae163e99c1313851d6b33d10fd57393e4c073d30e53e3a6fe8d43bde7fef3b1e5ee23ba9a48b3b8d3d78,
  0x3b9b48ac3b9ac72a3bb996993b90e6f23bfc74a63b3c92753d80d2f63a00abe13ebe729e38c4d8313ecba536395344d03e5050ed39e133363cbc6678399574c63bdcce233b6f68d33ba7773f3b925269,
  0x3b9ada813b9a78f03ba6b2a63b83e68c3bd9baf43b501f863c7f0ea8390696ec3e4b7a2c39dd53ac3e66317039829cbf3e1b73bb394823303cf061383ab528fc3be211913b5ec68a3ba60eeb3b93dc69,
  0x3b9af11a3b9aad513bb734683b8b8a0b3bf3c5883ae1cc1d3ead0af73a42eca83f616d55384f0dc73e96bc6637f952753e3494a039d241cc3cd20a573a9d44e13be6c1a13b5ac6123ba6e0733b8f4953,
  0x3b9b01393b9aa5f53ba84b343b8df39c3c0299873b54a7463d59789539fa08323df0d49c3a67334f3ca14ad43a0d15a63e48c62039c90a9c3d31de043a8ab99e3bf303d63b6a36563ba100493b98526a,
  0x3b9ae9563b9abd6a3bacb9873b8b3bfb3c2dbe263b1cf8663cca06a13a7d28a63ddd31ca3a179a6a3eb2d5bc3937c4393d81c7133a4720373c6b98733ad596c23bdde0043b6234343ba23a483b941531,
  0x3b9ad7e53b9ab9583bac2cef3b87a4b53bce74ae3b6c97233c3998f93a7215053d9895ec3991ccab3db0304a3a17969b3d5fe6fd398f94cb3c490e053afc9eb03bbcf8103b6649213b9f9f2b3b93530f,
  0x3b9ae7583b9ac69f3bac488c3b8c3f3b3beacced3b4403153cfae0d13aa70fb33d22957f39e51c6d3d53b1fc3a164f893d2e75073a7a30133c495f113ad9220e3bd233183b520d113ba1c20c3b94c634,
  0x3b9ada483b9abb303b9f88433b8e0ecd3bda26703b5a81d93c5e66f93ad734f63e0edb3a3a6101ab3df625963a277b973cf22c7d3a3fd2133c2704f63b0a12883bbe75233b6c95c53b9ed16a3b951ffb,
  0x3b9ad9a53b9a9bea3ba611fe3b94804b3bce313f3b4bcf443c74f9af3af4afb73cbcf5013ac649693cc6f1c63a68d0dc3c85a65a3ac7bc8c3bf6c54d3b21c54d3bc3bfc53b68b0573b9cc61b3b98787e,
  0x3b9adbd03b9aa7b63ba3b74d3b9018f43bd637733b699fb93c0cea033af98e5f3c7a6a633a84e96f3d1cd7f1391976ac3cbbec433abed9133c0d53b23b08f0b43bd249bc3b7f5dab3b9e30a43b978ca3,
  0x3b9acfe73b9ac15f3ba295983b8d0cfa3bdafa793b640ee53c0838633b06bc543c7ddc073a53f9eb3c809f9a3a252a833c598a983aa45ece3bd327463b0fa8563bb66cde3b74cef83b9db02c3b9725d6,
  0x3b9ad8073b9ab2f73b9eb0983b94c7b63bb35d923b6e90f23c1d84543b21e79a3cc49fa43ad5c3da3cb5382e3a76912d3c8a16ec3ac8cee83c3a2a203b2f7ab63bb72f503b7fc94c3b9de27d3b961b1c,
  0x3b9ad9e43b9ac2943ba1bcb13b98499e3bd1b42b3b79b7a53bdf079b3b6a52cf3c27293b3ae8d3323c4b98e53a903e303bebc7103af94a033bc90d663b6d92e33ba5c5053b8e6df03b9d52763b98b4b0,
  0x3b9acb813b9ac20d3b9fa8a53b96a8273bba4c543b7581873c1bf61c3b467d763c3114e03ae12a143c3d24773abd21e73c1828ae3af3fbe33bc769c03b4140cf3bbb576c3b87d5183b9c18553b97e7e3,
  0x3b9ad0a53b9ac3e13b9f80163b93d1373bb1d7143b73dd343be51d853b3476373c4d1f113b1db87e3caca3453b03c0343c211f103b183b053bd2d8323b70a8ae3baf37883b8887a23b9c535a3b993c64,
  0x3b9acd0d3b9abe2e3b9fa1a43b995e083bad463f3b8c7fa53c2567093b53603c3c2f60a53b2d79b13bfac0153b2dfb083c341c733b3e0b463bbd7f1d3b6969793ba52b553b8b77e43b9c11553b9959b3,
  0x3b9acf183b9ac4e23b9e87153b9647a13bad00223b83e24d3be2105c3b5d97413c3e12063b364cdf3c4581603b16e63c3c05bae53b254cae3bc9baf13b68cdc13baf2fc83b8db9ca3b9b7a113b987917,
  0x3b9ad0033b9ac6c93b9c27bd3b9832703bae6f2f3b8af5273bd9fa603b4c5ff23bdbd20c3b3b6b7f3c3628d93b30ce053bddbb803b489d183bcc460b3b7b80443bab54ed3b923c4d3b9c07023b99c9af,
  0x3b9acefc3b9ac5b23ba126df3b98078d3bb69d8f3b8400273bdeb00d3b5f1ed13bf99ef43b34f2ae3c46a2903b324eb83c1c98223b2fe4453bdc7e903b54b3b53ba4ad833b89a6fa3b9bee323b99f65e,
  0x3b9ace7b3b9ac6343b9f90433b97494a3baef31e3b90710b3bc9e6f63b81be3e3bf9bd3e3b7153ed3be871f43b2cc5873bc8229c3b6cd1f33bb20d4a3b859c2f3ba237f83b91bdcf3b9b5e353b9a0294,
  0x3b9acf1f3b9ac76e3b9c318a3b9918913ba7de243b90e44a3bbedc763b3c82833bdc8d693b58ebfa3bc9f7293b55a78e3bde536d3b41137f3bb9df0b3b8963693ba2f0d13b941a063b9bb7ec3b9a5821,
  0x3b9acae53b9ac6023b9cd5683b99cecf3ba63df13b9452fe3bb9113e3b81d2c53bc08e153b72a38c3bcc9f343b6ede393bb784e93b73d2753baa51653b8b85503b9d2e303b9653dc3b9b5c6c3b9a5b18,
  0x3b9acc853b9ac8243b9b4a763b99e9243ba39b803b9649433bb30e573b8594513bb629103b82af373bbcb0753b7f6ff63bb8250c3b793bf43bb21c093b9009f73b9e091c3b96e8a93b9b203f3b9a6699,
  0x3b9acba33b9ac6913b9c04a83b9952903ba1aaea3b95884e3bb16d663b8b2d763bb346f33b7567dd3bc1729e3b7280883bb7fb0c3b87b55a3ba9c8b93b9145ed3ba058ea3b9854053b9b27713b9a7888,
  0x3b9aca213b9ac9073b9b82b43b999aa73b9fd1fd3b95da553ba47bec3b8ed9913bbb644b3b81e0873bc15e383b73e2183ba960393b84e0773ba403aa3b914b8f3b9c674b3b9702e93b9b02a23b9a5cc4,
  0x3b9acb143b9ac9bc3b9bdb303b9a602b3b9ea9c13b955d903bacc9ad3b8f06b03bad866b3b803bed3bb622073b868e783bb292d23b855d903ba4690e3b8f749a3b9de93c3b992c463b9b47e93b9a7f5c,
  0x3b9aca2a3b9ac9293b9b56c73b99fe793b9dc7463b98a5c53ba138833b9059053ba3e1c73b9001ac3babaa743b91c7883ba30dbb3b8e9be33ba1a7223b95adb33b9cfd5f3b9885153b9aeef53b9a9753,
  0x3b9aca8a3b9ac9693b9b31e13b9a6af43b9d34d13b9806993ba2c20e3b94c7d73ba313633b89ff993ba6e26b3b8e60ca3ba1e2293b88761f3b9ff2803b931def3b9d14163b99699b3b9ae6bc3b9aa654,
  0x3b9aca383b9ac9a43b9aecbd3b9ab8213b9c89c83b99f23c3b9e3b983b955d993ba1bdf73b95be643ba102363b94818d3ba154dc3b957b073b9e5f3b3b97c6293b9c62bf3b99bc853b9adf3c3b9abad3,
  0x3b9aca813b9ac9b13b9aee4c3b9ab09a3b9b83263b998f763b9dca6c3b97b6283b9f25543b95c6863ba021de3b94d1793b9e139d3b96ab3f3b9d8ab63b99012c3b9b75193b99ff0b3b9ad8eb3b9ab63c,
  0x3b9aca693b9ac9be3b9ae7253b9aadc13b9b3e2f3b9a291f3b9cbd853b9852d53b9e88b33b97d7763b9ded503b9702f93b9dc75a3b98c96e3b9bbf053b992e7a3b9b05663b9a2eb63b9ad1f53b9ac062,
  0x3b9aca1d3b9ac9ee3b9ae2683b9ab9a63b9b1a5a3b9a9f6b3b9b555d3b99d8293b9bcbf63b99676c3b9c4db03b988f6b3b9bc21a3b997fbd3b9bb05d3b99d6343b9b1e6a3b9a99da3b9acf093b9ac5f8,
  0x3b9aca023b9ac9f43b9acc0c3b9ac1ce3b9af6123b9a98273b9b4da93b9a2f183b9bc9e33b99d87d3b9b9de13b99f1563b9b8c383b99bedc3b9b29fc3b9a20a23b9adebc3b9aa87a3b9acde73b9ac730,
  0x3b9aca043b9ac9fb3b9acb573b9ac7383b9adb823b9abfd83b9af60f3b9a9e8e3b9b02333b9a82313b9b3e8c3b9a72153b9b01483b9a9c0a3b9afba73b9ab8e43b9acfcd3b9ac0493b9acae43b9ac90d,
  0x3b9aca013b9ac9ff3b9acaf73b9ac9ad3b9acf003b9ac4ee3b9ade143b9abf723b9ae1d93b9ab56c3b9ae1a43b9aa5c23b9ae1b13b9ab4af3b9ad29a3b9ac04a3b9ace843b9ac6ce3b9aca4e3b9ac9aa,
]

private def slopeExtrema (p i : ℕ) : ℤ × ℤ :=
  let row := slopeExtremaRows[p]?.getD 0
  let a : ℤ := ((row >>> (64 * i)) % (2^32) : ℕ)
  let b : ℤ := ((row >>> (64 * i + 32)) % (2^32) : ℕ)
  (a - 1000000000, b - 1000000000)

private def slopeExtremaCheck (start count : ℕ) : Bool :=
  (List.range count).all fun d ↦ (List.range 297).all fun i ↦
    let p := start + d
    let x := weightLookup ((i : ℤ) - 148) p
    let bounds := slopeExtrema p (i / 32)
    decide (bounds.1 ≤ x ∧ x ≤ bounds.2)

private theorem slopeExtrema_of_check {p i start count : ℕ} (h : slopeExtremaCheck start count = true)
    (hlo : start ≤ p) (hhi : p < start + count) (hi : i < 297) :
    (slopeExtrema p (i / 32)).1 ≤ weightLookup ((i : ℤ) - 148) p ∧
    weightLookup ((i : ℤ) - 148) p ≤ (slopeExtrema p (i / 32)).2 := by
  have hp : p - start ∈ List.range count := List.mem_range.mpr (by omega)
  have hrow := List.all_eq_true.mp h (p - start) hp
  have hx := of_decide_eq_true (List.all_eq_true.mp hrow i (List.mem_range.mpr hi))
  simpa only [Nat.add_sub_of_le hlo] using hx

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeExtremaCert0 : Subtype (fun _ : Unit ↦
    slopeExtremaCheck 0 5 = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeExtremaCert5 : Subtype (fun _ : Unit ↦
    slopeExtremaCheck 5 5 = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeExtremaCert10 : Subtype (fun _ : Unit ↦
    slopeExtremaCheck 10 5 = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeExtremaCert15 : Subtype (fun _ : Unit ↦
    slopeExtremaCheck 15 5 = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeExtremaCert20 : Subtype (fun _ : Unit ↦
    slopeExtremaCheck 20 5 = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeExtremaCert25 : Subtype (fun _ : Unit ↦
    slopeExtremaCheck 25 5 = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeExtremaCert30 : Subtype (fun _ : Unit ↦
    slopeExtremaCheck 30 5 = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeExtremaCert35 : Subtype (fun _ : Unit ↦
    slopeExtremaCheck 35 5 = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeExtremaCert40 : Subtype (fun _ : Unit ↦
    slopeExtremaCheck 40 5 = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeExtremaCert45 : Subtype (fun _ : Unit ↦
    slopeExtremaCheck 45 5 = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeExtremaCert50 : Subtype (fun _ : Unit ↦
    slopeExtremaCheck 50 5 = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeExtremaCert55 : Subtype (fun _ : Unit ↦
    slopeExtremaCheck 55 5 = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeExtremaCert60 : Subtype (fun _ : Unit ↦
    slopeExtremaCheck 60 5 = true) := ⟨(), by decide +kernel⟩

private theorem slopeExtrema_valid (u : ℤ) (p : ℕ)
    (hlo : -148 ≤ u) (hhi : u ≤ 148) (hp : p ≤ 64) :
    (slopeExtrema p (slopeTile u)).1 ≤ weightLookup u p ∧
    weightLookup u p ≤ (slopeExtrema p (slopeTile u)).2 := by
  let i := (u + 148).toNat
  have hi : i < 297 := by dsimp [i]; omega
  have hcast : (i : ℤ) - 148 = u := by dsimp [i]; omega
  rw [← hcast] at ⊢
  have htile : slopeTile ((i : ℤ) - 148) = i / 32 := by simp [slopeTile]
  rw [htile]
  by_cases h0 : p < 5
  · exact slopeExtrema_of_check slopeExtremaCert0.property (by omega) h0 hi
  by_cases h5 : p < 10
  · exact slopeExtrema_of_check slopeExtremaCert5.property (by omega) h5 hi
  by_cases h10 : p < 15
  · exact slopeExtrema_of_check slopeExtremaCert10.property (by omega) h10 hi
  by_cases h15 : p < 20
  · exact slopeExtrema_of_check slopeExtremaCert15.property (by omega) h15 hi
  by_cases h20 : p < 25
  · exact slopeExtrema_of_check slopeExtremaCert20.property (by omega) h20 hi
  by_cases h25 : p < 30
  · exact slopeExtrema_of_check slopeExtremaCert25.property (by omega) h25 hi
  by_cases h30 : p < 35
  · exact slopeExtrema_of_check slopeExtremaCert30.property (by omega) h30 hi
  by_cases h35 : p < 40
  · exact slopeExtrema_of_check slopeExtremaCert35.property (by omega) h35 hi
  by_cases h40 : p < 45
  · exact slopeExtrema_of_check slopeExtremaCert40.property (by omega) h40 hi
  by_cases h45 : p < 50
  · exact slopeExtrema_of_check slopeExtremaCert45.property (by omega) h45 hi
  by_cases h50 : p < 55
  · exact slopeExtrema_of_check slopeExtremaCert50.property (by omega) h50 hi
  by_cases h55 : p < 60
  · exact slopeExtrema_of_check slopeExtremaCert55.property (by omega) h55 hi
  exact slopeExtrema_of_check slopeExtremaCert60.property (by omega) (by omega) hi

private def slopeMajorantTile (p q i : ℕ) : ℤ :=
  let c := slopeMajorantC q
  let bounds := slopeExtrema p i
  c * (if 0 ≤ c then bounds.2 else bounds.1) + 32 * |c|

private theorem slopeMajorantTile_valid (u : ℤ) (p q : ℕ) (hlo : -148 ≤ u) (hhi : u ≤ 148)
    (hp : p ≤ 64) : slopeMajorantTerm u p q ≤ slopeMajorantTile p q (slopeTile u) := by
  have h := slopeExtrema_valid u p hlo hhi hp
  simp only [slopeMajorantTerm, intervalSlopeTerm, slopeMajorantTile]
  apply add_le_add_left
  split <;> rename_i hs
  · exact mul_le_mul_of_nonneg_left h.2 hs
  · exact mul_le_mul_of_nonpos_left h.1 (by omega)

end RunnerTorus

namespace RunnerTorus

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert0 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 0 [4, 5, 6, 7, 8, 10, 12, 16] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert1 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 16 [20, 24, 28, 30, 32, 34] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert2 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 34 [36, 40, 44, 46, 48, 50] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert3 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 50 [52, 56, 58, 59, 60, 62, 64, 66, 68] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert4 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 68 [70, 72, 76, 80, 82] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert5 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 82 [84, 88, 90, 92, 94, 96, 98, 100] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert6 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 100 [104, 108, 112, 116] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert7 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 116 [118, 120, 122, 124, 128, 132, 134, 136, 138, 140] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert8 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 140 [144, 148, 152, 156] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert9 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 156 [160, 164, 168, 172, 176] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert10 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 176 [184, 188, 190, 192, 194, 196] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert11 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 196 [200, 208, 216] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert12 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 216 [220, 224, 228, 232] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert13 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 232 [240, 244, 248] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert14 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 248 [252, 256, 260, 264, 268, 272] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert15 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 272 [280, 284, 288] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert16 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 288 [292, 296, 304] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert17 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 304 [312, 316, 320, 324] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert18 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 324 [328, 336, 344] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert19 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 344 [352, 356, 360] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert20 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 360 [368, 376, 384] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert21 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 384 [392, 400, 408, 416] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert22 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 416 [424, 432, 440, 448] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert23 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 448 [452, 456, 464, 472, 480] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert24 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 480 [496, 504, 512, 520, 528] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert25 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 528 [536, 544, 552, 560, 568, 576] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert26 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 576 [584, 592, 608, 624, 640] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert27 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 640 [656, 672, 680, 688, 704, 720] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert28 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 720 [728, 736, 752, 768, 784, 800, 816] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert29 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 816 [832, 848, 864, 880, 896, 912, 928, 944, 960] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert30 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 960 [976, 992, 1008, 1024, 1040, 1056, 1072, 1088, 1104, 1120, 1136, 1152] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert31 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 1152 [1168, 1184, 1216, 1248, 1264, 1280, 1296, 1312, 1344, 1376] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert32 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 1376 [1408, 1440, 1472, 1504, 1536, 1568, 1600, 1632, 1664, 1696, 1728, 1760, 1792] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert33 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 1792 [1824, 1856, 1888, 1920, 1952, 1984, 2016, 2048, 2080, 2112, 2144, 2176, 2208, 2240, 2304, 2368] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert34 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 2368 [2432, 2496, 2560, 2624, 2688, 2752, 2816, 2880, 2944, 3008, 3072, 3136, 3200, 3264] = true) := ⟨(), by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def slopeFastCert35 : Subtype (fun _ : Unit ↦
    slopeFastOK slopeMajorantTerm slopeMajorantTile 43000000000000000 3264 [3328, 3456, 3584, 3840, 4096, 4224, 4352, 4608, 5120, 5632, 6144, 6656, 7168, 7680, 8192, 8211] = true) := ⟨(), by decide +kernel⟩

private theorem slopeMajorantCover (n : ℕ) (hn : n < 8211) :
    ∃ lo hi, lo ≤ n ∧ n < hi ∧ slopeIntervalUpper slopeMajorantTerm lo hi ≤ 43000000000000000 := by
  by_cases h0 : n < 16
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert0.property (by omega) (by change n < 16; omega)
  by_cases h1 : n < 34
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert1.property (by omega) (by change n < 34; omega)
  by_cases h2 : n < 50
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert2.property (by omega) (by change n < 50; omega)
  by_cases h3 : n < 68
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert3.property (by omega) (by change n < 68; omega)
  by_cases h4 : n < 82
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert4.property (by omega) (by change n < 82; omega)
  by_cases h5 : n < 100
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert5.property (by omega) (by change n < 100; omega)
  by_cases h6 : n < 116
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert6.property (by omega) (by change n < 116; omega)
  by_cases h7 : n < 140
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert7.property (by omega) (by change n < 140; omega)
  by_cases h8 : n < 156
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert8.property (by omega) (by change n < 156; omega)
  by_cases h9 : n < 176
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert9.property (by omega) (by change n < 176; omega)
  by_cases h10 : n < 196
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert10.property (by omega) (by change n < 196; omega)
  by_cases h11 : n < 216
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert11.property (by omega) (by change n < 216; omega)
  by_cases h12 : n < 232
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert12.property (by omega) (by change n < 232; omega)
  by_cases h13 : n < 248
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert13.property (by omega) (by change n < 248; omega)
  by_cases h14 : n < 272
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert14.property (by omega) (by change n < 272; omega)
  by_cases h15 : n < 288
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert15.property (by omega) (by change n < 288; omega)
  by_cases h16 : n < 304
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert16.property (by omega) (by change n < 304; omega)
  by_cases h17 : n < 324
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert17.property (by omega) (by change n < 324; omega)
  by_cases h18 : n < 344
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert18.property (by omega) (by change n < 344; omega)
  by_cases h19 : n < 360
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert19.property (by omega) (by change n < 360; omega)
  by_cases h20 : n < 384
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert20.property (by omega) (by change n < 384; omega)
  by_cases h21 : n < 416
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert21.property (by omega) (by change n < 416; omega)
  by_cases h22 : n < 448
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert22.property (by omega) (by change n < 448; omega)
  by_cases h23 : n < 480
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert23.property (by omega) (by change n < 480; omega)
  by_cases h24 : n < 528
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert24.property (by omega) (by change n < 528; omega)
  by_cases h25 : n < 576
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert25.property (by omega) (by change n < 576; omega)
  by_cases h26 : n < 640
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert26.property (by omega) (by change n < 640; omega)
  by_cases h27 : n < 720
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert27.property (by omega) (by change n < 720; omega)
  by_cases h28 : n < 816
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert28.property (by omega) (by change n < 816; omega)
  by_cases h29 : n < 960
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert29.property (by omega) (by change n < 960; omega)
  by_cases h30 : n < 1152
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert30.property (by omega) (by change n < 1152; omega)
  by_cases h31 : n < 1376
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert31.property (by omega) (by change n < 1376; omega)
  by_cases h32 : n < 1792
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert32.property (by omega) (by change n < 1792; omega)
  by_cases h33 : n < 2368
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert33.property (by omega) (by change n < 2368; omega)
  by_cases h34 : n < 3264
  · exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert34.property (by omega) (by change n < 3264; omega)
  exact slopeInterval_of_FastOK slopeMajorantTile_valid slopeFastCert35.property (by omega) (by change n < 8211; omega)

end RunnerTorus

namespace RunnerTorus

/-- Uniform free-speed correction from the checked rational slope cover. -/
theorem freeExpression_majorant_le_of_lookup {m v : ℕ} (hm : 1024 ≤ m)
    (hA : ∀ a b : ℤ, -148 ≤ a → a ≤ 148 → 0 ≤ b → b ≤ 64 →
      |10^9 * weightCoeff a b - (weightLookup a b : ℝ)| ≤ 32) :
    freeExpression (fun j ↦ (RunnerMajorant.majorantCoeff j : ℝ)) m v ≤ 185440511 / 10^9 := by
  have hb := freeExpression_le_of_slopeIntervals (v := v) hm
    (fun j ↦ (RunnerMajorant.majorantCoeff j : ℝ)) slopeMajorantTerm
    (scale := 10^18) (by norm_num) (cap := 43000000000000000) (by decide)
    (fun a b j _ hmode ↦
      weightTerm_le_intervalSlopeTerm weightLookup slopeMajorantC
        (fun k : ℕ ↦ (RunnerMajorant.majorantCoeff k : ℝ)) (error := 32) (a := a) (b := b) (j := j)
        (hA a b hmode.1.1.1 hmode.1.1.2 hmode.1.2.1 hmode.1.2.2) (slopeMajorantC_cast j))
    slopeMajorantCover
  refine hb.trans_eq ?_
  norm_num [RunnerMajorant.majorantCoeff, RunnerMajorant.rounded]

end RunnerTorus

namespace RunnerTorus

private theorem largeCenter_of_bounds
    (hblock : blockExpression ≤ 63 / 1000)
    (hfree : ∀ m v : ℕ, 1024 ≤ m → 0 < v →
      freeExpression (fun j ↦ (RunnerMajorant.majorantCoeff j : ℝ)) m v ≤ 18735 / 100000)
    (m a b c d e : ℕ) (hm : 1024 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' (m - 6) 13 ++ [a, b, c, d, e],
      1 / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 := by
  apply blockWeightedWitness m a b c d e (weight m)
    (integrable_continuous (continuous_weight m)) (weight_nonneg m) (weight_integral_one hm)
    (α := 63 / 1000) (β := 18735 / 100000) (by norm_num)
  · rwa [blockMass_eq hm]
  · intro v hv
    have hvpos : 0 < v := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hmajor := badMass_le_freeExpression hm hvpos
      (fun j ↦ (RunnerMajorant.majorantCoeff j : ℝ)) (weight_nonneg m)
      RunnerMajorant.indicator_le_majorant
    exact hmajor.trans (hfree m v hm hvpos)

end RunnerTorus

namespace RunnerTorus

private def sepHT : Array (ℕ × ℕ × ℕ × ℕ × List ℕ) := #[
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (40, 30, 0xa4224d700000000000000000ea00ef7000000000000000015c8a38700000000000000001f8ec2bb00000000000000002bb4d045000000000000000039ee37b7000000000000000049e14f3900000000000000005b298cbb00000000000000006d59ffbd000000000000000080000001000000000000000092a600430000000000000000a4d673450000000000000000b61eb0c70000000000000000c611c8490000000000000000d44b2fbb0000000000000000e0713d450000000000000000ea375c790000000000000000f15ff1090000000000000000f5bddb290000000000000000f7359401, 0, [10]),
  (320, 240, 0xaa5af6f00000000000000001028ac31000000000000000019276f9d0000000000000000255a40650000000000000000345fda77000000000000000045c0768d000000000000000058f1853900000000000000006d59ffbd000000000000000082572c3900000000000000009741af250000000000000000ab72c1c70000000000000000be4964090000000000000000cf2f602b0000000000000000dd9df8850000000000000000e92219e10000000000000000f15ff1090000000000000000f615c6f90000000000000000f71e0cd90000000000000000f47087730000000000000000ee2290d90000000000000000e4666e230000000000000000d789be9b0000000000000000c7f310cb0000000000000000b61eb0c70000000000000000a29ac90b00000000000000008e02f4eb000000000000000078fb67d90000000000000000642bd0190000000000000000503a1dbd00000000000000003dc5578d00000000000000002d60a6fb00000000000000001f8ec2bb000000000000000014bddc8700000000000000000d4432770000000000000000095d5f53000000000000000009287f5500000000000000000ca73817000000000000000013bdab7500000000000000001e3355b900000000000000002bb4d04500000000000000003bd66a8f00000000000000004e1784cd000000000000000061e6918d000000000000000076a59e5100000000000000008baf3ee90000000000000000a05bb4830000000000000000b40627310000000000000000c611c8490000000000000000d5eeb4b90000000000000000e31e70590000000000000000ed37d66b0000000000000000f3ea60010000000000000000f700a6150000000000000000f6620b510000000000000000f213805f0000000000000000ea375c790000000000000000df0c4b9b0000000000000000d0eb5ad30000000000000000c04532250000000000000000ad9e92510000000000000000998c3243000000000000000084ae1d4f00000000000000006faab71500000000000000005b298cbb000000000000000047ce1cff00000000000000003632c085000000000000000026e3db3300000000000000001a5b7cb7000000000000000010fd935300000000000000000b14ceff000000000000000008d04def00000000000000000a4224d700000000000000000f5ecec3000000000000000017fd88f1000000000000000023d997d5000000000000000032946b1f000000000000000043b88fc5000000000000000056bd587d00000000000000006b0b1f91000000000000000080000001000000000000000094f4e06f0000000000000000a942a7830000000000000000bc47703b0000000000000000cd6b94e10000000000000000dc26682b0000000000000000e802770f0000000000000000f0a1313d0000000000000000f5bddb290000000000000000f72fb2110000000000000000f4eb31010000000000000000ef026cad0000000000000000e5a483490000000000000000d91c24cd0000000000000000c9cd3f7b0000000000000000b831e3010000000000000000a4d673450000000000000000905548eb00000000000000007b51e2b100000000000000006673cdbd000000000000000052616daf00000000000000003fbacddb00000000000000002f14a52d000000000000000020f3b465000000000000000015c8a38700000000000000000dec7fa10000000000000000099df4af000000000000000008ff59eb00000000000000000c159fff000000000000000012c8299500000000000000001ce18fa700000000000000002a114b47000000000000000039ee37b700000000000000004bf9d8cf00000000000000005fa44b7d00000000000000007450c1170000000000000000895a61af00000000000000009e196e730000000000000000b1e87b330000000000000000c42995710000000000000000d44b2fbb0000000000000000e1ccaa470000000000000000ec42548b0000000000000000f358c7e90000000000000000f6d780ab0000000000000000f6a2a0ad0000000000000000f2bbcd890000000000000000eb4223790000000000000000e0713d450000000000000000d29f59050000000000000000c23aa8730000000000000000afc5e24300000000000000009bd42fe7000000000000000087049827000000000000000071fd0b1500000000000000005d6536f5000000000000000049e14f390000000000000000380cef3500000000000000002876416500000000000000001b9991dd000000000000000011dd6f2700000000000000000b8f788d000000000000000008e1f327000000000000000009ea390700000000000000000ea00ef7000000000000000016dde61f00000000000000002262077b000000000000000030d09fd5000000000000000041b69bf70000000000000000548d3e39000000000000000068be50db00000000000000007da8d3c7000000000000000092a600430000000000000000a70e7ac70000000000000000ba3f89730000000000000000cba025890000000000000000daa5bf9b0000000000000000e6d890630000000000000000efd753cf0000000000000000f55a50910000000000000000f7359401, 0, [80]),
  (32, 24, 0xb14ceff000000000000000011dd6f2700000000000000001ce18fa700000000000000002bb4d04500000000000000003dc5578d000000000000000052616daf000000000000000068be50db00000000000000008000000100000000000000009741af250000000000000000ad9e92510000000000000000c23aa8730000000000000000d44b2fbb0000000000000000e31e70590000000000000000ee2290d90000000000000000f4eb31010000000000000000f7359401, 0, [8]),
  (320, 80, 0xb8f788d000000000000000013bdab75000000000000000020f3b465000000000000000032946b1f000000000000000047ce1cff00000000000000005fa44b7d000000000000000078fb67d9000000000000000092a600430000000000000000ab72c1c70000000000000000c23aa8730000000000000000d5eeb4b90000000000000000e5a483490000000000000000f0a1313d0000000000000000f6620b510000000000000000f6a2a0ad0000000000000000f15ff1090000000000000000e6d890630000000000000000d789be9b0000000000000000c42995710000000000000000ad9e9251000000000000000094f4e06f00000000000000007b51e2b1000000000000000061e6918d000000000000000049e14f390000000000000000345fda7700000000000000002262077b000000000000000014bddc8700000000000000000c159fff000000000000000008d04def00000000000000000b14ceff000000000000000012c8299500000000000000001f8ec2bb000000000000000030d09fd5000000000000000045c0768d00000000000000005d6536f5000000000000000076a59e510000000000000000905548eb0000000000000000a942a7830000000000000000c04532250000000000000000d44b2fbb0000000000000000e4666e230000000000000000efd753cf0000000000000000f615c6f90000000000000000f6d780ab0000000000000000f213805f0000000000000000e802770f0000000000000000d91c24cd0000000000000000c611c8490000000000000000afc5e24300000000000000009741af2500000000000000007da8d3c70000000000000000642bd01900000000000000004bf9d8cf00000000000000003632c085000000000000000023d997d5000000000000000015c8a38700000000000000000ca73817000000000000000008e1f32700000000000000000aa5af6f000000000000000011dd6f2700000000000000001e3355b900000000000000002f14a52d000000000000000043b88fc500000000000000005b298cbb00000000000000007450c11700000000000000008e02f4eb0000000000000000a70e7ac70000000000000000be4964090000000000000000d29f59050000000000000000e31e70590000000000000000ef026cad0000000000000000f5bddb290000000000000000f700a6150000000000000000f2bbcd890000000000000000e92219e10000000000000000daa5bf9b0000000000000000c7f310cb0000000000000000b1e87b330000000000000000998c324300000000000000008000000100000000000000006673cdbd00000000000000004e1784cd0000000000000000380cef350000000000000000255a4065000000000000000016dde61f00000000000000000d443277000000000000000008ff59eb00000000000000000a4224d7000000000000000010fd935300000000000000001ce18fa700000000000000002d60a6fb000000000000000041b69bf7000000000000000058f18539000000000000000071fd0b1500000000000000008baf3ee90000000000000000a4d673450000000000000000bc47703b0000000000000000d0eb5ad30000000000000000e1ccaa470000000000000000ee2290d90000000000000000f55a50910000000000000000f71e0cd90000000000000000f358c7e90000000000000000ea375c790000000000000000dc26682b0000000000000000c9cd3f7b0000000000000000b406273100000000000000009bd42fe7000000000000000082572c39000000000000000068be50db0000000000000000503a1dbd000000000000000039ee37b7000000000000000026e3db33000000000000000017fd88f100000000000000000dec7fa1000000000000000009287f55000000000000000009ea390700000000000000001028ac3100000000000000001b9991dd00000000000000002bb4d04500000000000000003fbacddb000000000000000056bd587d00000000000000006faab7150000000000000000895a61af0000000000000000a29ac90b0000000000000000ba3f89730000000000000000cf2f602b0000000000000000e0713d450000000000000000ed37d66b0000000000000000f4eb31010000000000000000f72fb2110000000000000000f3ea60010000000000000000eb4223790000000000000000dd9df8850000000000000000cba025890000000000000000b61eb0c700000000000000009e196e73000000000000000084ae1d4f00000000000000006b0b1f91000000000000000052616daf00000000000000003bd66a8f000000000000000028764165000000000000000019276f9d00000000000000000ea00ef70000000000000000095d5f530000000000000000099df4af00000000000000000f5ecec300000000000000001a5b7cb700000000000000002a114b4700000000000000003dc5578d0000000000000000548d3e3900000000000000006d59ffbd0000000000000000870498270000000000000000a05bb4830000000000000000b831e3010000000000000000cd6b94e10000000000000000df0c4b9b0000000000000000ec42548b0000000000000000f47087730000000000000000f7359401, 0, [80]),
  (80, 20, 0xc159fff000000000000000015c8a3870000000000000000255a4065000000000000000039ee37b7000000000000000052616daf00000000000000006d59ffbd0000000000000000895a61af0000000000000000a4d673450000000000000000be4964090000000000000000d44b2fbb0000000000000000e5a483490000000000000000f15ff1090000000000000000f6d780ab0000000000000000f5bddb290000000000000000ee2290d90000000000000000e0713d450000000000000000cd6b94e10000000000000000b61eb0c700000000000000009bd42fe70000000000000000800000010000000000000000642bd019000000000000000049e14f39000000000000000032946b1f00000000000000001f8ec2bb000000000000000011dd6f2700000000000000000a4224d7000000000000000009287f5500000000000000000ea00ef700000000000000001a5b7cb700000000000000002bb4d045000000000000000041b69bf700000000000000005b298cbb000000000000000076a59e51000000000000000092a600430000000000000000ad9e92510000000000000000c611c8490000000000000000daa5bf9b0000000000000000ea375c790000000000000000f3ea60010000000000000000f7359401, 0, [20]),
  (1, 0, 0, 0, []),
  (160, 40, 0xd44327700000000000000001a5b7cb700000000000000002f14a52d000000000000000049e14f39000000000000000068be50db0000000000000000895a61af0000000000000000a942a7830000000000000000c611c8490000000000000000dd9df8850000000000000000ee2290d90000000000000000f6620b510000000000000000f5bddb290000000000000000ec42548b0000000000000000daa5bf9b0000000000000000c23aa8730000000000000000a4d67345000000000000000084ae1d4f0000000000000000642bd019000000000000000045c0768d00000000000000002bb4d045000000000000000017fd88f100000000000000000c159fff000000000000000008e1f32700000000000000000ea00ef700000000000000001ce18fa7000000000000000032946b1f00000000000000004e1784cd00000000000000006d59ffbd00000000000000008e02f4eb0000000000000000ad9e92510000000000000000c9cd3f7b0000000000000000e0713d450000000000000000efd753cf0000000000000000f6d780ab0000000000000000f4eb31010000000000000000ea375c790000000000000000d789be9b0000000000000000be4964090000000000000000a05bb48300000000000000008000000100000000000000005fa44b7d000000000000000041b69bf7000000000000000028764165000000000000000015c8a38700000000000000000b14ceff000000000000000009287f5500000000000000001028ac3100000000000000001f8ec2bb00000000000000003632c085000000000000000052616daf000000000000000071fd0b15000000000000000092a600430000000000000000b1e87b330000000000000000cd6b94e10000000000000000e31e70590000000000000000f15ff1090000000000000000f71e0cd90000000000000000f3ea60010000000000000000e802770f0000000000000000d44b2fbb0000000000000000ba3f897300000000000000009bd42fe700000000000000007b51e2b100000000000000005b298cbb00000000000000003dc5578d0000000000000000255a4065000000000000000013bdab7500000000000000000a4224d70000000000000000099df4af000000000000000011dd6f2700000000000000002262077b000000000000000039ee37b7000000000000000056bd587d000000000000000076a59e5100000000000000009741af250000000000000000b61eb0c70000000000000000d0eb5ad30000000000000000e5a483490000000000000000f2bbcd890000000000000000f7359401, 0, [40]),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (320, 240, 0xf5ecec300000000000000002262077b00000000000000003fbacddb0000000000000000642bd01900000000000000008baf3ee90000000000000000b1e87b330000000000000000d29f59050000000000000000ea375c790000000000000000f615c6f90000000000000000f4eb31010000000000000000e6d890630000000000000000cd6b94e10000000000000000ab72c1c7000000000000000084ae1d4f00000000000000005d6536f5000000000000000039ee37b700000000000000001e3355b900000000000000000d443277000000000000000008ff59eb000000000000000011dd6f27000000000000000026e3db33000000000000000045c0768d00000000000000006b0b1f91000000000000000092a600430000000000000000b831e3010000000000000000d789be9b0000000000000000ed37d66b0000000000000000f6d780ab0000000000000000f358c7e90000000000000000e31e70590000000000000000c7f310cb0000000000000000a4d6734500000000000000007da8d3c7000000000000000056bd587d0000000000000000345fda7700000000000000001a5b7cb700000000000000000b8f788d0000000000000000099df4af000000000000000014bddc8700000000000000002bb4d04500000000000000004bf9d8cf000000000000000071fd0b150000000000000000998c32430000000000000000be4964090000000000000000dc26682b0000000000000000efd753cf0000000000000000f72fb2110000000000000000f15ff1090000000000000000df0c4b9b0000000000000000c23aa87300000000000000009e196e73000000000000000076a59e510000000000000000503a1dbd00000000000000002f14a52d000000000000000016dde61f00000000000000000a4224d700000000000000000aa5af6f000000000000000017fd88f1000000000000000030d09fd5000000000000000052616daf000000000000000078fb67d90000000000000000a05bb4830000000000000000c42995710000000000000000e0713d450000000000000000f213805f0000000000000000f71e0cd90000000000000000ef026cad0000000000000000daa5bf9b0000000000000000bc47703b00000000000000009741af2500000000000000006faab715000000000000000049e14f3900000000000000002a114b47000000000000000013bdab750000000000000000095d5f5300000000000000000c159fff00000000000000001b9991dd00000000000000003632c085000000000000000058f185390000000000000000800000010000000000000000a70e7ac70000000000000000c9cd3f7b0000000000000000e4666e230000000000000000f3ea60010000000000000000f6a2a0ad0000000000000000ec42548b0000000000000000d5eeb4b90000000000000000b61eb0c70000000000000000905548eb000000000000000068be50db000000000000000043b88fc50000000000000000255a4065000000000000000010fd9353000000000000000008e1f32700000000000000000dec7fa100000000000000001f8ec2bb00000000000000003bd66a8f00000000000000005fa44b7d0000000000000000870498270000000000000000ad9e92510000000000000000cf2f602b0000000000000000e802770f0000000000000000f55a50910000000000000000f5bddb290000000000000000e92219e10000000000000000d0eb5ad30000000000000000afc5e2430000000000000000895a61af000000000000000061e6918d00000000000000003dc5578d000000000000000020f3b46500000000000000000ea00ef7000000000000000008d04def00000000000000001028ac31000000000000000023d997d5000000000000000041b69bf700000000000000006673cdbd00000000000000008e02f4eb0000000000000000b40627310000000000000000d44b2fbb0000000000000000eb4223790000000000000000f6620b510000000000000000f47087730000000000000000e5a483490000000000000000cba025890000000000000000a942a783000000000000000082572c3900000000000000005b298cbb0000000000000000380cef3500000000000000001ce18fa700000000000000000ca73817000000000000000009287f55000000000000000012c82995000000000000000028764165000000000000000047ce1cff00000000000000006d59ffbd000000000000000094f4e06f0000000000000000ba3f89730000000000000000d91c24cd0000000000000000ee2290d90000000000000000f700a6150000000000000000f2bbcd890000000000000000e1ccaa470000000000000000c611c8490000000000000000a29ac90b00000000000000007b51e2b10000000000000000548d3e39000000000000000032946b1f000000000000000019276f9d00000000000000000b14ceff000000000000000009ea3907000000000000000015c8a38700000000000000002d60a6fb00000000000000004e1784cd00000000000000007450c11700000000000000009bd42fe70000000000000000c04532250000000000000000dd9df8850000000000000000f0a1313d0000000000000000f7359401, 0, [80]),
  (160, 120, 0x1028ac310000000000000000255a4065000000000000000045c0768d00000000000000006d59ffbd00000000000000009741af250000000000000000be4964090000000000000000dd9df8850000000000000000f15ff1090000000000000000f71e0cd90000000000000000ee2290d90000000000000000d789be9b0000000000000000b61eb0c700000000000000008e02f4eb0000000000000000642bd01900000000000000003dc5578d00000000000000001f8ec2bb00000000000000000d443277000000000000000009287f55000000000000000013bdab7500000000000000002bb4d04500000000000000004e1784cd000000000000000076a59e510000000000000000a05bb4830000000000000000c611c8490000000000000000e31e70590000000000000000f3ea60010000000000000000f6620b510000000000000000ea375c790000000000000000d0eb5ad30000000000000000ad9e9251000000000000000084ae1d4f00000000000000005b298cbb00000000000000003632c08500000000000000001a5b7cb700000000000000000b14ceff00000000000000000a4224d7000000000000000017fd88f1000000000000000032946b1f000000000000000056bd587d0000000000000000800000010000000000000000a942a7830000000000000000cd6b94e10000000000000000e802770f0000000000000000f5bddb290000000000000000f4eb31010000000000000000e5a483490000000000000000c9cd3f7b0000000000000000a4d6734500000000000000007b51e2b1000000000000000052616daf00000000000000002f14a52d000000000000000015c8a3870000000000000000099df4af00000000000000000c159fff00000000000000001ce18fa7000000000000000039ee37b700000000000000005fa44b7d0000000000000000895a61af0000000000000000b1e87b330000000000000000d44b2fbb0000000000000000ec42548b0000000000000000f6d780ab0000000000000000f2bbcd890000000000000000e0713d450000000000000000c23aa87300000000000000009bd42fe7000000000000000071fd0b15000000000000000049e14f39000000000000000028764165000000000000000011dd6f27000000000000000008e1f32700000000000000000ea00ef700000000000000002262077b000000000000000041b69bf7000000000000000068be50db000000000000000092a600430000000000000000ba3f89730000000000000000daa5bf9b0000000000000000efd753cf0000000000000000f7359401, 0, [40]),
  (320, 80, 0x10fd935300000000000000002876416500000000000000004bf9d8cf000000000000000076a59e510000000000000000a29ac90b0000000000000000c9cd3f7b0000000000000000e6d890630000000000000000f5bddb290000000000000000f47087730000000000000000e31e70590000000000000000c429957100000000000000009bd42fe700000000000000006faab715000000000000000045c0768d000000000000000023d997d500000000000000000ea00ef7000000000000000008ff59eb000000000000000013bdab7500000000000000002d60a6fb000000000000000052616daf00000000000000007da8d3c70000000000000000a942a7830000000000000000cf2f602b0000000000000000ea375c790000000000000000f6a2a0ad0000000000000000f2bbcd890000000000000000df0c4b9b0000000000000000be496409000000000000000094f4e06f000000000000000068be50db00000000000000003fbacddb00000000000000001f8ec2bb00000000000000000ca738170000000000000000099df4af000000000000000016dde61f000000000000000032946b1f000000000000000058f18539000000000000000084ae1d4f0000000000000000afc5e2430000000000000000d44b2fbb0000000000000000ed37d66b0000000000000000f71e0cd90000000000000000f0a1313d0000000000000000daa5bf9b0000000000000000b831e30100000000000000008e02f4eb000000000000000061e6918d000000000000000039ee37b700000000000000001b9991dd00000000000000000b14ceff00000000000000000aa5af6f00000000000000001a5b7cb70000000000000000380cef3500000000000000005fa44b7d00000000000000008baf3ee90000000000000000b61eb0c70000000000000000d91c24cd0000000000000000efd753cf0000000000000000f72fb2110000000000000000ee2290d90000000000000000d5eeb4b90000000000000000b1e87b3300000000000000008704982700000000000000005b298cbb0000000000000000345fda77000000000000000017fd88f1000000000000000009ea390700000000000000000c159fff00000000000000001e3355b900000000000000003dc5578d00000000000000006673cdbd000000000000000092a600430000000000000000bc47703b0000000000000000dd9df8850000000000000000f213805f0000000000000000f6d780ab0000000000000000eb4223790000000000000000d0eb5ad30000000000000000ab72c1c70000000000000000800000010000000000000000548d3e3900000000000000002f14a52d000000000000000014bddc87000000000000000009287f5500000000000000000dec7fa100000000000000002262077b000000000000000043b88fc500000000000000006d59ffbd0000000000000000998c32430000000000000000c23aa8730000000000000000e1ccaa470000000000000000f3ea60010000000000000000f615c6f90000000000000000e802770f0000000000000000cba025890000000000000000a4d67345000000000000000078fb67d900000000000000004e1784cd00000000000000002a114b47000000000000000011dd6f27000000000000000008d04def00000000000000001028ac31000000000000000026e3db33000000000000000049e14f3900000000000000007450c1170000000000000000a05bb4830000000000000000c7f310cb0000000000000000e5a483490000000000000000f55a50910000000000000000f4eb31010000000000000000e4666e230000000000000000c611c84900000000000000009e196e73000000000000000071fd0b15000000000000000047ce1cff0000000000000000255a406500000000000000000f5ecec3000000000000000008e1f327000000000000000012c8299500000000000000002bb4d0450000000000000000503a1dbd00000000000000007b51e2b10000000000000000a70e7ac70000000000000000cd6b94e10000000000000000e92219e10000000000000000f6620b510000000000000000f358c7e90000000000000000e0713d450000000000000000c045322500000000000000009741af2500000000000000006b0b1f91000000000000000041b69bf7000000000000000020f3b46500000000000000000d4432770000000000000000095d5f53000000000000000015c8a387000000000000000030d09fd5000000000000000056bd587d000000000000000082572c390000000000000000ad9e92510000000000000000d29f59050000000000000000ec42548b0000000000000000f700a6150000000000000000f15ff1090000000000000000dc26682b0000000000000000ba3f89730000000000000000905548eb0000000000000000642bd01900000000000000003bd66a8f00000000000000001ce18fa700000000000000000b8f788d00000000000000000a4224d7000000000000000019276f9d00000000000000003632c08500000000000000005d6536f50000000000000000895a61af0000000000000000b40627310000000000000000d789be9b0000000000000000ef026cad0000000000000000f7359401, 0, [80]),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (160, 120, 0x2f14a52d0000000000000000895a61af0000000000000000dd9df8850000000000000000f5bddb290000000000000000c23aa8730000000000000000642bd019000000000000000017fd88f100000000000000000ea00ef700000000000000004e1784cd0000000000000000ad9e92510000000000000000efd753cf0000000000000000ea375c790000000000000000a05bb483000000000000000041b69bf700000000000000000b14ceff00000000000000001f8ec2bb000000000000000071fd0b150000000000000000cd6b94e10000000000000000f71e0cd90000000000000000d44b2fbb00000000000000007b51e2b10000000000000000255a40650000000000000000099df4af000000000000000039ee37b700000000000000009741af250000000000000000e5a483490000000000000000f2bbcd890000000000000000b61eb0c7000000000000000056bd587d000000000000000011dd6f27000000000000000013bdab7500000000000000005b298cbb0000000000000000ba3f89730000000000000000f3ea60010000000000000000e31e7059000000000000000092a6004300000000000000003632c085000000000000000009287f550000000000000000287641650000000000000000800000010000000000000000d789be9b0000000000000000f6d780ab0000000000000000c9cd3f7b00000000000000006d59ffbd00000000000000001ce18fa700000000000000000c159fff000000000000000045c0768d0000000000000000a4d673450000000000000000ec42548b0000000000000000ee2290d90000000000000000a942a783000000000000000049e14f3900000000000000000d44327700000000000000001a5b7cb7000000000000000068be50db0000000000000000c611c8490000000000000000f6620b510000000000000000daa5bf9b000000000000000084ae1d4f00000000000000002bb4d045000000000000000008e1f327000000000000000032946b1f00000000000000008e02f4eb0000000000000000e0713d450000000000000000f4eb31010000000000000000be49640900000000000000005fa44b7d000000000000000015c8a38700000000000000001028ac31000000000000000052616daf0000000000000000b1e87b330000000000000000f15ff1090000000000000000e802770f00000000000000009bd42fe700000000000000003dc5578d00000000000000000a4224d700000000000000002262077b000000000000000076a59e510000000000000000d0eb5ad30000000000000000f7359401, 0, [40]),
  (1, 0, 0, 0, []),
  (80, 20, 0x32946b1f000000000000000092a600430000000000000000e5a483490000000000000000f15ff1090000000000000000ad9e9251000000000000000049e14f3900000000000000000c159fff00000000000000001f8ec2bb000000000000000076a59e510000000000000000d44b2fbb0000000000000000f6d780ab0000000000000000c611c8490000000000000000642bd019000000000000000015c8a387000000000000000011dd6f2700000000000000005b298cbb0000000000000000be4964090000000000000000f5bddb290000000000000000daa5bf9b0000000000000000800000010000000000000000255a406500000000000000000a4224d7000000000000000041b69bf70000000000000000a4d673450000000000000000ee2290d90000000000000000ea375c7900000000000000009bd42fe7000000000000000039ee37b7000000000000000009287f5500000000000000002bb4d0450000000000000000895a61af0000000000000000e0713d450000000000000000f3ea60010000000000000000b61eb0c7000000000000000052616daf00000000000000000ea00ef700000000000000001a5b7cb700000000000000006d59ffbd0000000000000000cd6b94e10000000000000000f7359401, 0, [20]),
  (1, 0, 0, 0, []),
  (160, 40, 0x3632c08500000000000000009bd42fe70000000000000000ec42548b0000000000000000ea375c7900000000000000009741af25000000000000000032946b1f000000000000000008e1f327000000000000000039ee37b70000000000000000a05bb4830000000000000000ee2290d90000000000000000e802770f000000000000000092a6004300000000000000002f14a52d000000000000000009287f5500000000000000003dc5578d0000000000000000a4d673450000000000000000efd753cf0000000000000000e5a4834900000000000000008e02f4eb00000000000000002bb4d0450000000000000000099df4af000000000000000041b69bf70000000000000000a942a7830000000000000000f15ff1090000000000000000e31e70590000000000000000895a61af00000000000000002876416500000000000000000a4224d7000000000000000045c0768d0000000000000000ad9e92510000000000000000f2bbcd890000000000000000e0713d45000000000000000084ae1d4f0000000000000000255a406500000000000000000b14ceff000000000000000049e14f390000000000000000b1e87b330000000000000000f3ea60010000000000000000dd9df88500000000000000008000000100000000000000002262077b00000000000000000c159fff00000000000000004e1784cd0000000000000000b61eb0c70000000000000000f4eb31010000000000000000daa5bf9b00000000000000007b51e2b100000000000000001f8ec2bb00000000000000000d443277000000000000000052616daf0000000000000000ba3f89730000000000000000f5bddb290000000000000000d789be9b000000000000000076a59e5100000000000000001ce18fa700000000000000000ea00ef7000000000000000056bd587d0000000000000000be4964090000000000000000f6620b510000000000000000d44b2fbb000000000000000071fd0b1500000000000000001a5b7cb700000000000000001028ac3100000000000000005b298cbb0000000000000000c23aa8730000000000000000f6d780ab0000000000000000d0eb5ad300000000000000006d59ffbd000000000000000017fd88f1000000000000000011dd6f2700000000000000005fa44b7d0000000000000000c611c8490000000000000000f71e0cd90000000000000000cd6b94e1000000000000000068be50db000000000000000015c8a387000000000000000013bdab750000000000000000642bd0190000000000000000c9cd3f7b0000000000000000f7359401, 0, [40]),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (160, 40, 0x45c0768d0000000000000000be4964090000000000000000f71e0cd90000000000000000b61eb0c700000000000000003dc5578d000000000000000009287f5500000000000000004e1784cd0000000000000000c611c8490000000000000000f6620b510000000000000000ad9e925100000000000000003632c08500000000000000000a4224d7000000000000000056bd587d0000000000000000cd6b94e10000000000000000f4eb31010000000000000000a4d6734500000000000000002f14a52d00000000000000000c159fff00000000000000005fa44b7d0000000000000000d44b2fbb0000000000000000f2bbcd8900000000000000009bd42fe700000000000000002876416500000000000000000ea00ef7000000000000000068be50db0000000000000000daa5bf9b0000000000000000efd753cf000000000000000092a6004300000000000000002262077b000000000000000011dd6f27000000000000000071fd0b150000000000000000e0713d450000000000000000ec42548b0000000000000000895a61af00000000000000001ce18fa7000000000000000015c8a38700000000000000007b51e2b10000000000000000e5a483490000000000000000e802770f000000000000000080000001000000000000000017fd88f100000000000000001a5b7cb7000000000000000084ae1d4f0000000000000000ea375c790000000000000000e31e7059000000000000000076a59e51000000000000000013bdab7500000000000000001f8ec2bb00000000000000008e02f4eb0000000000000000ee2290d90000000000000000dd9df88500000000000000006d59ffbd00000000000000001028ac310000000000000000255a406500000000000000009741af250000000000000000f15ff1090000000000000000d789be9b0000000000000000642bd01900000000000000000d44327700000000000000002bb4d0450000000000000000a05bb4830000000000000000f3ea60010000000000000000d0eb5ad300000000000000005b298cbb00000000000000000b14ceff000000000000000032946b1f0000000000000000a942a7830000000000000000f5bddb290000000000000000c9cd3f7b000000000000000052616daf0000000000000000099df4af000000000000000039ee37b70000000000000000b1e87b330000000000000000f6d780ab0000000000000000c23aa873000000000000000049e14f39000000000000000008e1f327000000000000000041b69bf70000000000000000ba3f89730000000000000000f7359401, 0, [40]),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (320, 240, 0x548d3e390000000000000000d789be9b0000000000000000eb422379000000000000000076a59e5100000000000000000dec7fa100000000000000003632c0850000000000000000bc47703b0000000000000000f5bddb290000000000000000998c324300000000000000001ce18fa700000000000000001e3355b900000000000000009bd42fe70000000000000000f615c6f90000000000000000ba3f89730000000000000000345fda7700000000000000000ea00ef7000000000000000078fb67d90000000000000000ec42548b0000000000000000d5eeb4b9000000000000000052616daf000000000000000008d04def000000000000000056bd587d0000000000000000d91c24cd0000000000000000ea375c7900000000000000007450c11700000000000000000d4432770000000000000000380cef350000000000000000be4964090000000000000000f55a509100000000000000009741af2500000000000000001b9991dd00000000000000001f8ec2bb00000000000000009e196e730000000000000000f6620b510000000000000000b831e301000000000000000032946b1f00000000000000000f5ecec300000000000000007b51e2b10000000000000000ed37d66b0000000000000000d44b2fbb0000000000000000503a1dbd000000000000000008e1f327000000000000000058f185390000000000000000daa5bf9b0000000000000000e92219e1000000000000000071fd0b1500000000000000000ca73817000000000000000039ee37b70000000000000000c04532250000000000000000f4eb3101000000000000000094f4e06f00000000000000001a5b7cb7000000000000000020f3b4650000000000000000a05bb4830000000000000000f6a2a0ad0000000000000000b61eb0c7000000000000000030d09fd500000000000000001028ac3100000000000000007da8d3c70000000000000000ee2290d90000000000000000d29f590500000000000000004e1784cd000000000000000008ff59eb00000000000000005b298cbb0000000000000000dc26682b0000000000000000e802770f00000000000000006faab71500000000000000000c159fff00000000000000003bd66a8f0000000000000000c23aa8730000000000000000f4708773000000000000000092a60043000000000000000019276f9d00000000000000002262077b0000000000000000a29ac90b0000000000000000f6d780ab0000000000000000b406273100000000000000002f14a52d000000000000000010fd93530000000000000000800000010000000000000000ef026cad0000000000000000d0eb5ad300000000000000004bf9d8cf000000000000000009287f5500000000000000005d6536f50000000000000000dd9df8850000000000000000e6d8906300000000000000006d59ffbd00000000000000000b8f788d00000000000000003dc5578d0000000000000000c42995710000000000000000f3ea60010000000000000000905548eb000000000000000017fd88f1000000000000000023d997d50000000000000000a4d673450000000000000000f700a6150000000000000000b1e87b3300000000000000002d60a6fb000000000000000011dd6f27000000000000000082572c390000000000000000efd753cf0000000000000000cf2f602b000000000000000049e14f390000000000000000095d5f5300000000000000005fa44b7d0000000000000000df0c4b9b0000000000000000e5a4834900000000000000006b0b1f9100000000000000000b14ceff00000000000000003fbacddb0000000000000000c611c8490000000000000000f358c7e900000000000000008e02f4eb000000000000000016dde61f0000000000000000255a40650000000000000000a70e7ac70000000000000000f71e0cd90000000000000000afc5e24300000000000000002bb4d045000000000000000012c82995000000000000000084ae1d4f0000000000000000f0a1313d0000000000000000cd6b94e1000000000000000047ce1cff0000000000000000099df4af000000000000000061e6918d0000000000000000e0713d450000000000000000e4666e23000000000000000068be50db00000000000000000aa5af6f000000000000000041b69bf70000000000000000c7f310cb0000000000000000f2bbcd8900000000000000008baf3ee9000000000000000015c8a387000000000000000026e3db330000000000000000a942a7830000000000000000f72fb2110000000000000000ad9e925100000000000000002a114b47000000000000000013bdab750000000000000000870498270000000000000000f15ff1090000000000000000cba02589000000000000000045c0768d000000000000000009ea39070000000000000000642bd0190000000000000000e1ccaa470000000000000000e31e705900000000000000006673cdbd00000000000000000a4224d7000000000000000043b88fc50000000000000000c9cd3f7b0000000000000000f213805f0000000000000000895a61af000000000000000014bddc870000000000000000287641650000000000000000ab72c1c70000000000000000f7359401, 0, [80]),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (5, 0, 0xa4d6734500000000000000001f8ec2bb00000000000000001f8ec2bb0000000000000000a4d673450000000000000000f7359401, 0xea00ef7000000000000000039ee37b70000000000000000c611c8490000000000000000f15ff109000000000000000080000001, []),
  (64, 48, 0x5d6536f50000000000000000e31e70590000000000000000dc26682b000000000000000052616daf0000000000000000095d5f53000000000000000068be50db0000000000000000e92219e10000000000000000d44b2fbb000000000000000047ce1cff00000000000000000b14ceff00000000000000007450c1170000000000000000ee2290d90000000000000000cba0258900000000000000003dc5578d00000000000000000dec7fa10000000000000000800000010000000000000000f213805f0000000000000000c23aa8730000000000000000345fda77000000000000000011dd6f2700000000000000008baf3ee90000000000000000f4eb31010000000000000000b831e30100000000000000002bb4d045000000000000000016dde61f00000000000000009741af250000000000000000f6a2a0ad0000000000000000ad9e9251000000000000000023d997d500000000000000001ce18fa70000000000000000a29ac90b0000000000000000f7359401, 0, [16]),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (80, 60, 0x642bd0190000000000000000ea375c790000000000000000cd6b94e1000000000000000039ee37b7000000000000000011dd6f27000000000000000092a600430000000000000000f6d780ab0000000000000000a4d6734500000000000000001a5b7cb700000000000000002bb4d0450000000000000000be4964090000000000000000f15ff109000000000000000076a59e5100000000000000000a4224d7000000000000000052616daf0000000000000000e0713d450000000000000000daa5bf9b000000000000000049e14f3900000000000000000c159fff0000000000000000800000010000000000000000f3ea60010000000000000000b61eb0c70000000000000000255a406500000000000000001f8ec2bb0000000000000000ad9e92510000000000000000f5bddb290000000000000000895a61af00000000000000000ea00ef7000000000000000041b69bf70000000000000000d44b2fbb0000000000000000e5a4834900000000000000005b298cbb000000000000000009287f5500000000000000006d59ffbd0000000000000000ee2290d90000000000000000c611c849000000000000000032946b1f000000000000000015c8a38700000000000000009bd42fe70000000000000000f7359401, 0, [20]),
  (320, 240, 0x6673cdbd0000000000000000ec42548b0000000000000000c7f310cb000000000000000032946b1f000000000000000016dde61f0000000000000000a05bb4830000000000000000f700a615000000000000000092a60043000000000000000010fd935300000000000000003dc5578d0000000000000000d29f59050000000000000000e5a48349000000000000000058f185390000000000000000099df4af00000000000000007450c1170000000000000000f15ff1090000000000000000bc47703b00000000000000002876416500000000000000001e3355b90000000000000000ad9e92510000000000000000f55a5091000000000000000084ae1d4f00000000000000000ca73817000000000000000049e14f390000000000000000dc26682b0000000000000000dd9df88500000000000000004bf9d8cf00000000000000000c159fff000000000000000082572c390000000000000000f4eb31010000000000000000afc5e24300000000000000001f8ec2bb000000000000000026e3db330000000000000000ba3f89730000000000000000f213805f000000000000000076a59e51000000000000000009ea3907000000000000000056bd587d0000000000000000e4666e230000000000000000d44b2fbb00000000000000003fbacddb00000000000000001028ac310000000000000000905548eb0000000000000000f6d780ab0000000000000000a29ac90b000000000000000017fd88f1000000000000000030d09fd50000000000000000c611c8490000000000000000ed37d66b000000000000000068be50db000000000000000008d04def0000000000000000642bd0190000000000000000eb4223790000000000000000c9cd3f7b0000000000000000345fda77000000000000000015c8a38700000000000000009e196e730000000000000000f71e0cd9000000000000000094f4e06f000000000000000011dd6f2700000000000000003bd66a8f0000000000000000d0eb5ad30000000000000000e6d8906300000000000000005b298cbb0000000000000000095d5f53000000000000000071fd0b150000000000000000f0a1313d0000000000000000be49640900000000000000002a114b4700000000000000001ce18fa70000000000000000ab72c1c70000000000000000f5bddb2900000000000000008704982700000000000000000d443277000000000000000047ce1cff0000000000000000daa5bf9b0000000000000000df0c4b9b00000000000000004e1784cd00000000000000000b8f788d0000000000000000800000010000000000000000f47087730000000000000000b1e87b33000000000000000020f3b4650000000000000000255a40650000000000000000b831e3010000000000000000f2bbcd89000000000000000078fb67d900000000000000000a4224d70000000000000000548d3e390000000000000000e31e70590000000000000000d5eeb4b9000000000000000041b69bf700000000000000000f5ecec300000000000000008e02f4eb0000000000000000f6a2a0ad0000000000000000a4d67345000000000000000019276f9d00000000000000002f14a52d0000000000000000c42995710000000000000000ee2290d900000000000000006b0b1f91000000000000000008e1f327000000000000000061e6918d0000000000000000ea375c790000000000000000cba0258900000000000000003632c085000000000000000014bddc8700000000000000009bd42fe70000000000000000f72fb21100000000000000009741af25000000000000000012c82995000000000000000039ee37b70000000000000000cf2f602b0000000000000000e802770f00000000000000005d6536f5000000000000000009287f5500000000000000006faab7150000000000000000efd753cf0000000000000000c045322500000000000000002bb4d04500000000000000001b9991dd0000000000000000a942a7830000000000000000f615c6f90000000000000000895a61af00000000000000000dec7fa1000000000000000045c0768d0000000000000000d91c24cd0000000000000000e0713d450000000000000000503a1dbd00000000000000000b14ceff00000000000000007da8d3c70000000000000000f3ea60010000000000000000b406273100000000000000002262077b000000000000000023d997d50000000000000000b61eb0c70000000000000000f358c7e900000000000000007b51e2b100000000000000000aa5af6f000000000000000052616daf0000000000000000e1ccaa470000000000000000d789be9b000000000000000043b88fc500000000000000000ea00ef700000000000000008baf3ee90000000000000000f6620b510000000000000000a70e7ac700000000000000001a5b7cb700000000000000002d60a6fb0000000000000000c23aa8730000000000000000ef026cad00000000000000006d59ffbd000000000000000008ff59eb00000000000000005fa44b7d0000000000000000e92219e10000000000000000cd6b94e10000000000000000380cef35000000000000000013bdab750000000000000000998c32430000000000000000f7359401, 0, [80]),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (160, 40, 0x7b51e2b10000000000000000f6d780ab00000000000000008e02f4eb00000000000000000a4224d7000000000000000068be50db0000000000000000f3ea60010000000000000000a05bb48300000000000000000ea00ef7000000000000000056bd587d0000000000000000ee2290d90000000000000000b1e87b33000000000000000015c8a387000000000000000045c0768d0000000000000000e5a483490000000000000000c23aa87300000000000000001f8ec2bb00000000000000003632c0850000000000000000daa5bf9b0000000000000000d0eb5ad300000000000000002bb4d0450000000000000000287641650000000000000000cd6b94e10000000000000000dd9df885000000000000000039ee37b700000000000000001ce18fa70000000000000000be4964090000000000000000e802770f000000000000000049e14f39000000000000000013bdab750000000000000000ad9e92510000000000000000efd753cf00000000000000005b298cbb00000000000000000d44327700000000000000009bd42fe70000000000000000f4eb310100000000000000006d59ffbd0000000000000000099df4af0000000000000000895a61af0000000000000000f71e0cd9000000000000000080000001000000000000000008e1f327000000000000000076a59e510000000000000000f6620b51000000000000000092a6004300000000000000000b14ceff0000000000000000642bd0190000000000000000f2bbcd890000000000000000a4d6734500000000000000001028ac31000000000000000052616daf0000000000000000ec42548b0000000000000000b61eb0c7000000000000000017fd88f1000000000000000041b69bf70000000000000000e31e70590000000000000000c611c84900000000000000002262077b000000000000000032946b1f0000000000000000d789be9b0000000000000000d44b2fbb00000000000000002f14a52d0000000000000000255a40650000000000000000c9cd3f7b0000000000000000e0713d4500000000000000003dc5578d00000000000000001a5b7cb70000000000000000ba3f89730000000000000000ea375c7900000000000000004e1784cd000000000000000011dd6f270000000000000000a942a7830000000000000000f15ff10900000000000000005fa44b7d00000000000000000c159fff00000000000000009741af250000000000000000f5bddb29000000000000000071fd0b15000000000000000009287f55000000000000000084ae1d4f0000000000000000f7359401, 0, [40]),
  (1, 0, 0, 0, []),
  (4, 3, 0x800000010000000000000000f7359401, 0, [1]),
  (320, 240, 0x82572c390000000000000000f71e0cd9000000000000000078fb67d9000000000000000009287f5500000000000000008baf3ee90000000000000000f6620b5100000000000000006faab71500000000000000000a4224d7000000000000000094f4e06f0000000000000000f4eb310100000000000000006673cdbd00000000000000000c159fff00000000000000009e196e730000000000000000f2bbcd8900000000000000005d6536f500000000000000000ea00ef70000000000000000a70e7ac70000000000000000efd753cf0000000000000000548d3e39000000000000000011dd6f270000000000000000afc5e2430000000000000000ec42548b00000000000000004bf9d8cf000000000000000015c8a3870000000000000000b831e3010000000000000000e802770f000000000000000043b88fc500000000000000001a5b7cb70000000000000000c04532250000000000000000e31e705900000000000000003bd66a8f00000000000000001f8ec2bb0000000000000000c7f310cb0000000000000000dd9df8850000000000000000345fda770000000000000000255a40650000000000000000cf2f602b0000000000000000d789be9b00000000000000002d60a6fb00000000000000002bb4d0450000000000000000d5eeb4b90000000000000000d0eb5ad3000000000000000026e3db33000000000000000032946b1f0000000000000000dc26682b0000000000000000c9cd3f7b000000000000000020f3b465000000000000000039ee37b70000000000000000e1ccaa470000000000000000c23aa87300000000000000001b9991dd000000000000000041b69bf70000000000000000e6d890630000000000000000ba3f8973000000000000000016dde61f000000000000000049e14f390000000000000000eb4223790000000000000000b1e87b33000000000000000012c82995000000000000000052616daf0000000000000000ef026cad0000000000000000a942a78300000000000000000f5ecec300000000000000005b298cbb0000000000000000f213805f0000000000000000a05bb48300000000000000000ca738170000000000000000642bd0190000000000000000f470877300000000000000009741af2500000000000000000aa5af6f00000000000000006d59ffbd0000000000000000f615c6f900000000000000008e02f4eb0000000000000000095d5f53000000000000000076a59e510000000000000000f700a615000000000000000084ae1d4f000000000000000008d04def0000000000000000800000010000000000000000f72fb21100000000000000007b51e2b1000000000000000008ff59eb0000000000000000895a61af0000000000000000f6a2a0ad000000000000000071fd0b15000000000000000009ea3907000000000000000092a600430000000000000000f55a5091000000000000000068be50db00000000000000000b8f788d00000000000000009bd42fe70000000000000000f358c7e900000000000000005fa44b7d00000000000000000dec7fa10000000000000000a4d673450000000000000000f0a1313d000000000000000056bd587d000000000000000010fd93530000000000000000ad9e92510000000000000000ed37d66b00000000000000004e1784cd000000000000000014bddc870000000000000000b61eb0c70000000000000000e92219e1000000000000000045c0768d000000000000000019276f9d0000000000000000be4964090000000000000000e4666e2300000000000000003dc5578d00000000000000001e3355b90000000000000000c611c8490000000000000000df0c4b9b00000000000000003632c085000000000000000023d997d50000000000000000cd6b94e10000000000000000d91c24cd00000000000000002f14a52d00000000000000002a114b470000000000000000d44b2fbb0000000000000000d29f5905000000000000000028764165000000000000000030d09fd50000000000000000daa5bf9b0000000000000000cba0258900000000000000002262077b0000000000000000380cef350000000000000000e0713d450000000000000000c429957100000000000000001ce18fa700000000000000003fbacddb0000000000000000e5a483490000000000000000bc47703b000000000000000017fd88f1000000000000000047ce1cff0000000000000000ea375c790000000000000000b4062731000000000000000013bdab750000000000000000503a1dbd0000000000000000ee2290d90000000000000000ab72c1c700000000000000001028ac31000000000000000058f185390000000000000000f15ff1090000000000000000a29ac90b00000000000000000d443277000000000000000061e6918d0000000000000000f3ea60010000000000000000998c324300000000000000000b14ceff00000000000000006b0b1f910000000000000000f5bddb290000000000000000905548eb0000000000000000099df4af00000000000000007450c1170000000000000000f6d780ab000000000000000087049827000000000000000008e1f32700000000000000007da8d3c70000000000000000f7359401, 0, [80]),
  (160, 120, 0x84ae1d4f0000000000000000f6d780ab000000000000000071fd0b1500000000000000000a4224d700000000000000009741af250000000000000000f3ea600100000000000000005fa44b7d00000000000000000ea00ef70000000000000000a942a7830000000000000000ee2290d900000000000000004e1784cd000000000000000015c8a3870000000000000000ba3f89730000000000000000e5a4834900000000000000003dc5578d00000000000000001f8ec2bb0000000000000000c9cd3f7b0000000000000000daa5bf9b00000000000000002f14a52d00000000000000002bb4d0450000000000000000d789be9b0000000000000000cd6b94e100000000000000002262077b000000000000000039ee37b70000000000000000e31e70590000000000000000be496409000000000000000017fd88f1000000000000000049e14f390000000000000000ec42548b0000000000000000ad9e925100000000000000001028ac3100000000000000005b298cbb0000000000000000f2bbcd8900000000000000009bd42fe700000000000000000b14ceff00000000000000006d59ffbd0000000000000000f6620b510000000000000000895a61af000000000000000008e1f3270000000000000000800000010000000000000000f71e0cd9000000000000000076a59e510000000000000000099df4af000000000000000092a600430000000000000000f4eb31010000000000000000642bd01900000000000000000d4432770000000000000000a4d673450000000000000000efd753cf000000000000000052616daf000000000000000013bdab750000000000000000b61eb0c70000000000000000e802770f000000000000000041b69bf700000000000000001ce18fa70000000000000000c611c8490000000000000000dd9df885000000000000000032946b1f0000000000000000287641650000000000000000d44b2fbb0000000000000000d0eb5ad30000000000000000255a406500000000000000003632c0850000000000000000e0713d450000000000000000c23aa87300000000000000001a5b7cb7000000000000000045c0768d0000000000000000ea375c790000000000000000b1e87b33000000000000000011dd6f27000000000000000056bd587d0000000000000000f15ff1090000000000000000a05bb48300000000000000000c159fff000000000000000068be50db0000000000000000f5bddb2900000000000000008e02f4eb000000000000000009287f5500000000000000007b51e2b10000000000000000f7359401, 0, [40]),
  (1, 0, 0, 0, []),
  (80, 60, 0x895a61af0000000000000000f5bddb290000000000000000642bd01900000000000000000ea00ef70000000000000000ad9e92510000000000000000ea375c79000000000000000041b69bf700000000000000001f8ec2bb0000000000000000cd6b94e10000000000000000d44b2fbb0000000000000000255a4065000000000000000039ee37b70000000000000000e5a483490000000000000000b61eb0c7000000000000000011dd6f2700000000000000005b298cbb0000000000000000f3ea6001000000000000000092a60043000000000000000009287f550000000000000000800000010000000000000000f6d780ab00000000000000006d59ffbd00000000000000000c159fff0000000000000000a4d673450000000000000000ee2290d9000000000000000049e14f3900000000000000001a5b7cb70000000000000000c611c8490000000000000000daa5bf9b00000000000000002bb4d045000000000000000032946b1f0000000000000000e0713d450000000000000000be496409000000000000000015c8a387000000000000000052616daf0000000000000000f15ff10900000000000000009bd42fe700000000000000000a4224d7000000000000000076a59e510000000000000000f7359401, 0, [20]),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (320, 80, 0x998c32430000000000000000ec42548b0000000000000000380cef35000000000000000032946b1f0000000000000000e92219e10000000000000000a05bb483000000000000000008ff59eb000000000000000092a600430000000000000000ef026cad00000000000000003dc5578d00000000000000002d60a6fb0000000000000000e5a483490000000000000000a70e7ac70000000000000000099df4af00000000000000008baf3ee90000000000000000f15ff109000000000000000043b88fc50000000000000000287641650000000000000000e1ccaa470000000000000000ad9e925100000000000000000aa5af6f000000000000000084ae1d4f0000000000000000f358c7e9000000000000000049e14f39000000000000000023d997d50000000000000000dd9df8850000000000000000b406273100000000000000000c159fff00000000000000007da8d3c70000000000000000f4eb31010000000000000000503a1dbd00000000000000001f8ec2bb0000000000000000d91c24cd0000000000000000ba3f897300000000000000000dec7fa1000000000000000076a59e510000000000000000f615c6f9000000000000000056bd587d00000000000000001b9991dd0000000000000000d44b2fbb0000000000000000c045322500000000000000001028ac3100000000000000006faab7150000000000000000f6d780ab00000000000000005d6536f5000000000000000017fd88f10000000000000000cf2f602b0000000000000000c611c849000000000000000012c82995000000000000000068be50db0000000000000000f72fb2110000000000000000642bd019000000000000000014bddc870000000000000000c9cd3f7b0000000000000000cba02589000000000000000015c8a387000000000000000061e6918d0000000000000000f71e0cd900000000000000006b0b1f91000000000000000011dd6f270000000000000000c42995710000000000000000d0eb5ad3000000000000000019276f9d00000000000000005b298cbb0000000000000000f6a2a0ad000000000000000071fd0b1500000000000000000f5ecec30000000000000000be4964090000000000000000d5eeb4b900000000000000001ce18fa70000000000000000548d3e390000000000000000f5bddb29000000000000000078fb67d900000000000000000d4432770000000000000000b831e3010000000000000000daa5bf9b000000000000000020f3b46500000000000000004e1784cd0000000000000000f470877300000000000000008000000100000000000000000b8f788d0000000000000000b1e87b330000000000000000df0c4b9b0000000000000000255a4065000000000000000047ce1cff0000000000000000f2bbcd8900000000000000008704982700000000000000000a4224d70000000000000000ab72c1c70000000000000000e31e705900000000000000002a114b47000000000000000041b69bf70000000000000000f0a1313d00000000000000008e02f4eb0000000000000000095d5f530000000000000000a4d673450000000000000000e6d8906300000000000000002f14a52d00000000000000003bd66a8f0000000000000000ee2290d9000000000000000094f4e06f000000000000000008e1f32700000000000000009e196e730000000000000000ea375c790000000000000000345fda7700000000000000003632c0850000000000000000eb42237900000000000000009bd42fe7000000000000000008d04def00000000000000009741af250000000000000000ed37d66b000000000000000039ee37b7000000000000000030d09fd50000000000000000e802770f0000000000000000a29ac90b000000000000000009287f550000000000000000905548eb0000000000000000efd753cf00000000000000003fbacddb00000000000000002bb4d0450000000000000000e4666e230000000000000000a942a783000000000000000009ea39070000000000000000895a61af0000000000000000f213805f000000000000000045c0768d000000000000000026e3db330000000000000000e0713d450000000000000000afc5e24300000000000000000b14ceff000000000000000082572c390000000000000000f3ea600100000000000000004bf9d8cf00000000000000002262077b0000000000000000dc26682b0000000000000000b61eb0c700000000000000000ca7381700000000000000007b51e2b10000000000000000f55a5091000000000000000052616daf00000000000000001e3355b90000000000000000d789be9b0000000000000000bc47703b00000000000000000ea00ef700000000000000007450c1170000000000000000f6620b51000000000000000058f1853900000000000000001a5b7cb70000000000000000d29f59050000000000000000c23aa873000000000000000010fd935300000000000000006d59ffbd0000000000000000f700a61500000000000000005fa44b7d000000000000000016dde61f0000000000000000cd6b94e10000000000000000c7f310cb000000000000000013bdab7500000000000000006673cdbd0000000000000000f7359401, 0, [80]),
  (80, 20, 0x9bd42fe70000000000000000ea375c79000000000000000032946b1f000000000000000039ee37b70000000000000000ee2290d9000000000000000092a60043000000000000000009287f550000000000000000a4d673450000000000000000e5a4834900000000000000002bb4d045000000000000000041b69bf70000000000000000f15ff1090000000000000000895a61af00000000000000000a4224d70000000000000000ad9e92510000000000000000e0713d450000000000000000255a4065000000000000000049e14f390000000000000000f3ea600100000000000000008000000100000000000000000c159fff0000000000000000b61eb0c70000000000000000daa5bf9b00000000000000001f8ec2bb000000000000000052616daf0000000000000000f5bddb29000000000000000076a59e5100000000000000000ea00ef70000000000000000be4964090000000000000000d44b2fbb00000000000000001a5b7cb700000000000000005b298cbb0000000000000000f6d780ab00000000000000006d59ffbd000000000000000011dd6f270000000000000000c611c8490000000000000000cd6b94e1000000000000000015c8a3870000000000000000642bd0190000000000000000f7359401, 0, [20]),
  (320, 240, 0x9e196e730000000000000000e802770f00000000000000002d60a6fb000000000000000041b69bf70000000000000000f213805f000000000000000084ae1d4f00000000000000000b8f788d0000000000000000b61eb0c70000000000000000d91c24cd00000000000000001ce18fa7000000000000000058f185390000000000000000f6d780ab00000000000000006b0b1f91000000000000000013bdab750000000000000000cba025890000000000000000c611c849000000000000000010fd9353000000000000000071fd0b150000000000000000f615c6f9000000000000000052616daf000000000000000020f3b4650000000000000000dd9df8850000000000000000afc5e24300000000000000000a4224d700000000000000008baf3ee90000000000000000efd753cf00000000000000003bd66a8f000000000000000032946b1f0000000000000000eb42237900000000000000009741af25000000000000000008ff59eb0000000000000000a4d673450000000000000000e4666e23000000000000000028764165000000000000000047ce1cff0000000000000000f3ea600100000000000000007da8d3c700000000000000000d4432770000000000000000bc47703b0000000000000000d44b2fbb000000000000000019276f9d00000000000000005fa44b7d0000000000000000f72fb2110000000000000000642bd019000000000000000016dde61f0000000000000000d0eb5ad30000000000000000c045322500000000000000000ea00ef7000000000000000078fb67d90000000000000000f4eb310100000000000000004bf9d8cf0000000000000000255a40650000000000000000e1ccaa470000000000000000a942a7830000000000000000095d5f53000000000000000092a600430000000000000000ed37d66b00000000000000003632c0850000000000000000380cef350000000000000000ee2290d90000000000000000905548eb0000000000000000099df4af0000000000000000ab72c1c70000000000000000e0713d45000000000000000023d997d500000000000000004e1784cd0000000000000000f55a5091000000000000000076a59e5100000000000000000f5ecec30000000000000000c23aa8730000000000000000cf2f602b000000000000000015c8a38700000000000000006673cdbd0000000000000000f71e0cd900000000000000005d6536f500000000000000001a5b7cb70000000000000000d5eeb4b90000000000000000ba3f897300000000000000000ca738170000000000000000800000010000000000000000f358c7e9000000000000000045c0768d00000000000000002a114b470000000000000000e5a483490000000000000000a29ac90b000000000000000008e1f3270000000000000000998c32430000000000000000ea375c79000000000000000030d09fd500000000000000003dc5578d0000000000000000f0a1313d0000000000000000895a61af00000000000000000aa5af6f0000000000000000b1e87b330000000000000000dc26682b00000000000000001f8ec2bb0000000000000000548d3e390000000000000000f6620b5100000000000000006faab715000000000000000011dd6f270000000000000000c7f310cb0000000000000000c9cd3f7b000000000000000012c8299500000000000000006d59ffbd0000000000000000f6a2a0ad000000000000000056bd587d00000000000000001e3355b90000000000000000daa5bf9b0000000000000000b406273100000000000000000b14ceff0000000000000000870498270000000000000000f15ff10900000000000000003fbacddb00000000000000002f14a52d0000000000000000e92219e100000000000000009bd42fe7000000000000000008d04def0000000000000000a05bb4830000000000000000e6d8906300000000000000002bb4d045000000000000000043b88fc50000000000000000f2bbcd89000000000000000082572c3900000000000000000c159fff0000000000000000b831e3010000000000000000d789be9b00000000000000001b9991dd00000000000000005b298cbb0000000000000000f700a615000000000000000068be50db000000000000000014bddc870000000000000000cd6b94e10000000000000000c429957100000000000000001028ac3100000000000000007450c1170000000000000000f5bddb290000000000000000503a1dbd00000000000000002262077b0000000000000000df0c4b9b0000000000000000ad9e9251000000000000000009ea390700000000000000008e02f4eb0000000000000000ef026cad000000000000000039ee37b70000000000000000345fda770000000000000000ec42548b000000000000000094f4e06f000000000000000009287f550000000000000000a70e7ac70000000000000000e31e7059000000000000000026e3db33000000000000000049e14f390000000000000000f470877300000000000000007b51e2b100000000000000000dec7fa10000000000000000be4964090000000000000000d29f5905000000000000000017fd88f1000000000000000061e6918d0000000000000000f7359401, 0, [80]),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (320, 80, 0xb40627310000000000000000c9cd3f7b00000000000000000b8f788d00000000000000009bd42fe70000000000000000dc26682b000000000000000013bdab75000000000000000082572c390000000000000000ea375c79000000000000000020f3b465000000000000000068be50db0000000000000000f358c7e9000000000000000032946b1f0000000000000000503a1dbd0000000000000000f71e0cd9000000000000000047ce1cff000000000000000039ee37b70000000000000000f55a509100000000000000005fa44b7d000000000000000026e3db330000000000000000ee2290d9000000000000000078fb67d9000000000000000017fd88f10000000000000000e1ccaa47000000000000000092a6004300000000000000000dec7fa10000000000000000d0eb5ad30000000000000000ab72c1c7000000000000000009287f550000000000000000bc47703b0000000000000000c23aa873000000000000000009ea39070000000000000000a4d673450000000000000000d5eeb4b900000000000000001028ac3100000000000000008baf3ee90000000000000000e5a4834900000000000000001b9991dd000000000000000071fd0b150000000000000000f0a1313d00000000000000002bb4d045000000000000000058f185390000000000000000f6620b5100000000000000003fbacddb000000000000000041b69bf70000000000000000f6a2a0ad000000000000000056bd587d00000000000000002d60a6fb0000000000000000f15ff10900000000000000006faab71500000000000000001ce18fa70000000000000000e6d890630000000000000000895a61af000000000000000010fd93530000000000000000d789be9b0000000000000000a29ac90b00000000000000000a4224d70000000000000000c42995710000000000000000ba3f8973000000000000000008ff59eb0000000000000000ad9e92510000000000000000cf2f602b00000000000000000d443277000000000000000094f4e06f0000000000000000e0713d45000000000000000016dde61f00000000000000007b51e2b10000000000000000ed37d66b0000000000000000255a4065000000000000000061e6918d0000000000000000f4eb31010000000000000000380cef35000000000000000049e14f390000000000000000f72fb21100000000000000004e1784cd0000000000000000345fda770000000000000000f3ea600100000000000000006673cdbd00000000000000002262077b0000000000000000eb422379000000000000000080000001000000000000000014bddc870000000000000000dd9df8850000000000000000998c324300000000000000000c159fff0000000000000000cba025890000000000000000b1e87b33000000000000000008d04def0000000000000000b61eb0c70000000000000000c7f310cb00000000000000000b14ceff00000000000000009e196e730000000000000000daa5bf9b000000000000000012c82995000000000000000084ae1d4f0000000000000000e92219e100000000000000001f8ec2bb00000000000000006b0b1f910000000000000000f2bbcd89000000000000000030d09fd5000000000000000052616daf0000000000000000f700a615000000000000000045c0768d00000000000000003bd66a8f0000000000000000f5bddb2900000000000000005d6536f50000000000000000287641650000000000000000ef026cad000000000000000076a59e51000000000000000019276f9d0000000000000000e31e70590000000000000000905548eb00000000000000000ea00ef70000000000000000d29f59050000000000000000a942a7830000000000000000095d5f530000000000000000be4964090000000000000000c04532250000000000000000099df4af0000000000000000a70e7ac70000000000000000d44b2fbb00000000000000000f5ecec300000000000000008e02f4eb0000000000000000e4666e2300000000000000001a5b7cb700000000000000007450c1170000000000000000efd753cf00000000000000002a114b4700000000000000005b298cbb0000000000000000f615c6f900000000000000003dc5578d000000000000000043b88fc50000000000000000f6d780ab0000000000000000548d3e3900000000000000002f14a52d0000000000000000f213805f00000000000000006d59ffbd00000000000000001e3355b90000000000000000e802770f000000000000000087049827000000000000000011dd6f270000000000000000d91c24cd0000000000000000a05bb48300000000000000000aa5af6f0000000000000000c611c8490000000000000000b831e301000000000000000008e1f3270000000000000000afc5e2430000000000000000cd6b94e100000000000000000ca7381700000000000000009741af250000000000000000df0c4b9b000000000000000015c8a38700000000000000007da8d3c70000000000000000ec42548b000000000000000023d997d50000000000000000642bd0190000000000000000f470877300000000000000003632c08500000000000000004bf9d8cf0000000000000000f7359401, 0, [80]),
  (40, 30, 0xb61eb0c70000000000000000c611c84900000000000000000a4224d70000000000000000a4d673450000000000000000d44b2fbb00000000000000000ea00ef7000000000000000092a600430000000000000000e0713d45000000000000000015c8a3870000000000000000800000010000000000000000ea375c7900000000000000001f8ec2bb00000000000000006d59ffbd0000000000000000f15ff10900000000000000002bb4d04500000000000000005b298cbb0000000000000000f5bddb29000000000000000039ee37b7000000000000000049e14f390000000000000000f7359401, 0, [10]),
  (64, 48, 0xb831e3010000000000000000c23aa8730000000000000000095d5f530000000000000000ad9e92510000000000000000cba0258900000000000000000b14ceff0000000000000000a29ac90b0000000000000000d44b2fbb00000000000000000dec7fa100000000000000009741af250000000000000000dc26682b000000000000000011dd6f2700000000000000008baf3ee90000000000000000e31e7059000000000000000016dde61f0000000000000000800000010000000000000000e92219e100000000000000001ce18fa700000000000000007450c1170000000000000000ee2290d9000000000000000023d997d5000000000000000068be50db0000000000000000f213805f00000000000000002bb4d04500000000000000005d6536f50000000000000000f4eb31010000000000000000345fda77000000000000000052616daf0000000000000000f6a2a0ad00000000000000003dc5578d000000000000000047ce1cff0000000000000000f7359401, 0, [16]),
  (160, 120, 0xba3f89730000000000000000be496409000000000000000008e1f3270000000000000000b61eb0c70000000000000000c23aa873000000000000000009287f550000000000000000b1e87b330000000000000000c611c8490000000000000000099df4af0000000000000000ad9e92510000000000000000c9cd3f7b00000000000000000a4224d70000000000000000a942a7830000000000000000cd6b94e100000000000000000b14ceff0000000000000000a4d673450000000000000000d0eb5ad300000000000000000c159fff0000000000000000a05bb4830000000000000000d44b2fbb00000000000000000d44327700000000000000009bd42fe70000000000000000d789be9b00000000000000000ea00ef700000000000000009741af250000000000000000daa5bf9b00000000000000001028ac31000000000000000092a600430000000000000000dd9df885000000000000000011dd6f2700000000000000008e02f4eb0000000000000000e0713d45000000000000000013bdab750000000000000000895a61af0000000000000000e31e7059000000000000000015c8a387000000000000000084ae1d4f0000000000000000e5a48349000000000000000017fd88f10000000000000000800000010000000000000000e802770f00000000000000001a5b7cb700000000000000007b51e2b10000000000000000ea375c7900000000000000001ce18fa7000000000000000076a59e510000000000000000ec42548b00000000000000001f8ec2bb000000000000000071fd0b150000000000000000ee2290d900000000000000002262077b00000000000000006d59ffbd0000000000000000efd753cf0000000000000000255a4065000000000000000068be50db0000000000000000f15ff1090000000000000000287641650000000000000000642bd0190000000000000000f2bbcd8900000000000000002bb4d04500000000000000005fa44b7d0000000000000000f3ea600100000000000000002f14a52d00000000000000005b298cbb0000000000000000f4eb3101000000000000000032946b1f000000000000000056bd587d0000000000000000f5bddb2900000000000000003632c085000000000000000052616daf0000000000000000f6620b51000000000000000039ee37b700000000000000004e1784cd0000000000000000f6d780ab00000000000000003dc5578d000000000000000049e14f390000000000000000f71e0cd9000000000000000041b69bf7000000000000000045c0768d0000000000000000f7359401, 0, [40]),
  (1, 0, 0, 0, []),
  (80, 20, 0xbe4964090000000000000000b61eb0c7000000000000000009287f550000000000000000c611c8490000000000000000ad9e925100000000000000000a4224d70000000000000000cd6b94e10000000000000000a4d6734500000000000000000c159fff0000000000000000d44b2fbb00000000000000009bd42fe700000000000000000ea00ef70000000000000000daa5bf9b000000000000000092a60043000000000000000011dd6f270000000000000000e0713d450000000000000000895a61af000000000000000015c8a3870000000000000000e5a4834900000000000000008000000100000000000000001a5b7cb70000000000000000ea375c79000000000000000076a59e5100000000000000001f8ec2bb0000000000000000ee2290d900000000000000006d59ffbd0000000000000000255a40650000000000000000f15ff1090000000000000000642bd01900000000000000002bb4d0450000000000000000f3ea600100000000000000005b298cbb000000000000000032946b1f0000000000000000f5bddb29000000000000000052616daf000000000000000039ee37b70000000000000000f6d780ab000000000000000049e14f39000000000000000041b69bf70000000000000000f7359401, 0, [20]),
  (320, 240, 0xc04532250000000000000000b1e87b33000000000000000009ea39070000000000000000cd6b94e10000000000000000a29ac90b00000000000000000d4432770000000000000000d91c24cd000000000000000092a60043000000000000000012c829950000000000000000e31e7059000000000000000082572c3900000000000000001a5b7cb70000000000000000eb422379000000000000000071fd0b15000000000000000023d997d50000000000000000f15ff109000000000000000061e6918d00000000000000002f14a52d0000000000000000f55a5091000000000000000052616daf00000000000000003bd66a8f0000000000000000f71e0cd9000000000000000043b88fc5000000000000000049e14f390000000000000000f6a2a0ad00000000000000003632c085000000000000000058f185390000000000000000f3ea600100000000000000002a114b47000000000000000068be50db0000000000000000ef026cad00000000000000001f8ec2bb000000000000000078fb67d90000000000000000e802770f000000000000000016dde61f0000000000000000895a61af0000000000000000df0c4b9b00000000000000001028ac310000000000000000998c32430000000000000000d44b2fbb00000000000000000b8f788d0000000000000000a942a7830000000000000000c7f310cb000000000000000009287f550000000000000000b831e3010000000000000000ba3f8973000000000000000008ff59eb0000000000000000c611c8490000000000000000ab72c1c700000000000000000b14ceff0000000000000000d29f590500000000000000009bd42fe700000000000000000f5ecec30000000000000000dd9df88500000000000000008baf3ee9000000000000000015c8a3870000000000000000e6d8906300000000000000007b51e2b100000000000000001e3355b90000000000000000ee2290d900000000000000006b0b1f910000000000000000287641650000000000000000f358c7e900000000000000005b298cbb0000000000000000345fda770000000000000000f6620b5100000000000000004bf9d8cf000000000000000041b69bf70000000000000000f72fb21100000000000000003dc5578d0000000000000000503a1dbd0000000000000000f5bddb29000000000000000030d09fd500000000000000005fa44b7d0000000000000000f213805f0000000000000000255a406500000000000000006faab7150000000000000000ec42548b00000000000000001b9991dd0000000000000000800000010000000000000000e4666e23000000000000000013bdab750000000000000000905548eb0000000000000000daa5bf9b00000000000000000dec7fa10000000000000000a05bb4830000000000000000cf2f602b00000000000000000a4224d70000000000000000afc5e2430000000000000000c23aa873000000000000000008d04def0000000000000000be4964090000000000000000b40627310000000000000000099df4af0000000000000000cba025890000000000000000a4d6734500000000000000000ca738170000000000000000d789be9b000000000000000094f4e06f000000000000000011dd6f270000000000000000e1ccaa47000000000000000084ae1d4f000000000000000019276f9d0000000000000000ea375c7900000000000000007450c11700000000000000002262077b0000000000000000f0a1313d0000000000000000642bd01900000000000000002d60a6fb0000000000000000f4eb31010000000000000000548d3e39000000000000000039ee37b70000000000000000f700a615000000000000000045c0768d000000000000000047ce1cff0000000000000000f6d780ab0000000000000000380cef35000000000000000056bd587d0000000000000000f470877300000000000000002bb4d04500000000000000006673cdbd0000000000000000efd753cf000000000000000020f3b465000000000000000076a59e510000000000000000e92219e1000000000000000017fd88f10000000000000000870498270000000000000000e0713d45000000000000000010fd935300000000000000009741af250000000000000000d5eeb4b900000000000000000c159fff0000000000000000a70e7ac70000000000000000c9cd3f7b0000000000000000095d5f530000000000000000b61eb0c70000000000000000bc47703b000000000000000008e1f3270000000000000000c42995710000000000000000ad9e925100000000000000000aa5af6f0000000000000000d0eb5ad300000000000000009e196e7300000000000000000ea00ef70000000000000000dc26682b00000000000000008e02f4eb000000000000000014bddc870000000000000000e5a4834900000000000000007da8d3c700000000000000001ce18fa70000000000000000ed37d66b00000000000000006d59ffbd000000000000000026e3db330000000000000000f2bbcd8900000000000000005d6536f5000000000000000032946b1f0000000000000000f615c6f900000000000000004e1784cd00000000000000003fbacddb0000000000000000f7359401, 0, [80]),
  (32, 8, 0xc23aa8730000000000000000ad9e925100000000000000000b14ceff0000000000000000d44b2fbb00000000000000009741af25000000000000000011dd6f270000000000000000e31e705900000000000000008000000100000000000000001ce18fa70000000000000000ee2290d9000000000000000068be50db00000000000000002bb4d0450000000000000000f4eb3101000000000000000052616daf00000000000000003dc5578d0000000000000000f7359401, 0, [8]),
  (1, 0, 0, 0, []),
  (20, 5, 0xc611c8490000000000000000a4d6734500000000000000000ea00ef70000000000000000e0713d4500000000000000008000000100000000000000001f8ec2bb0000000000000000f15ff10900000000000000005b298cbb000000000000000039ee37b70000000000000000f7359401, 0, [5]),
  (320, 240, 0xc7f310cb0000000000000000a05bb483000000000000000010fd93530000000000000000e5a4834900000000000000007450c1170000000000000000287641650000000000000000f55a5091000000000000000049e14f3900000000000000004bf9d8cf0000000000000000f4eb3101000000000000000026e3db33000000000000000076a59e510000000000000000e4666e2300000000000000001028ac310000000000000000a29ac90b0000000000000000c611c849000000000000000008d04def0000000000000000c9cd3f7b00000000000000009e196e73000000000000000011dd6f270000000000000000e6d89063000000000000000071fd0b1500000000000000002a114b470000000000000000f5bddb29000000000000000047ce1cff00000000000000004e1784cd0000000000000000f47087730000000000000000255a4065000000000000000078fb67d90000000000000000e31e705900000000000000000f5ecec30000000000000000a4d673450000000000000000c4299571000000000000000008e1f3270000000000000000cba0258900000000000000009bd42fe7000000000000000012c829950000000000000000e802770f00000000000000006faab71500000000000000002bb4d0450000000000000000f615c6f9000000000000000045c0768d0000000000000000503a1dbd0000000000000000f3ea6001000000000000000023d997d500000000000000007b51e2b10000000000000000e1ccaa4700000000000000000ea00ef70000000000000000a70e7ac70000000000000000c23aa873000000000000000008ff59eb0000000000000000cd6b94e10000000000000000998c3243000000000000000013bdab750000000000000000e92219e100000000000000006d59ffbd00000000000000002d60a6fb0000000000000000f6620b51000000000000000043b88fc5000000000000000052616daf0000000000000000f358c7e900000000000000002262077b00000000000000007da8d3c70000000000000000e0713d4500000000000000000dec7fa10000000000000000a942a7830000000000000000c0453225000000000000000009287f550000000000000000cf2f602b00000000000000009741af25000000000000000014bddc870000000000000000ea375c7900000000000000006b0b1f9100000000000000002f14a52d0000000000000000f6a2a0ad000000000000000041b69bf70000000000000000548d3e390000000000000000f2bbcd89000000000000000020f3b4650000000000000000800000010000000000000000df0c4b9b00000000000000000d4432770000000000000000ab72c1c70000000000000000be4964090000000000000000095d5f530000000000000000d0eb5ad3000000000000000094f4e06f000000000000000015c8a3870000000000000000eb422379000000000000000068be50db000000000000000030d09fd50000000000000000f6d780ab00000000000000003fbacddb000000000000000056bd587d0000000000000000f213805f00000000000000001f8ec2bb000000000000000082572c390000000000000000dd9df88500000000000000000ca738170000000000000000ad9e92510000000000000000bc47703b0000000000000000099df4af0000000000000000d29f5905000000000000000092a60043000000000000000016dde61f0000000000000000ec42548b00000000000000006673cdbd000000000000000032946b1f0000000000000000f700a61500000000000000003dc5578d000000000000000058f185390000000000000000f15ff10900000000000000001e3355b9000000000000000084ae1d4f0000000000000000dc26682b00000000000000000c159fff0000000000000000afc5e2430000000000000000ba3f8973000000000000000009ea39070000000000000000d44b2fbb0000000000000000905548eb000000000000000017fd88f10000000000000000ed37d66b0000000000000000642bd0190000000000000000345fda770000000000000000f71e0cd900000000000000003bd66a8f00000000000000005b298cbb0000000000000000f0a1313d00000000000000001ce18fa70000000000000000870498270000000000000000daa5bf9b00000000000000000b8f788d0000000000000000b1e87b330000000000000000b831e30100000000000000000a4224d70000000000000000d5eeb4b900000000000000008e02f4eb000000000000000019276f9d0000000000000000ee2290d9000000000000000061e6918d00000000000000003632c0850000000000000000f72fb211000000000000000039ee37b700000000000000005d6536f50000000000000000efd753cf00000000000000001b9991dd0000000000000000895a61af0000000000000000d91c24cd00000000000000000b14ceff0000000000000000b40627310000000000000000b61eb0c700000000000000000aa5af6f0000000000000000d789be9b00000000000000008baf3ee900000000000000001a5b7cb70000000000000000ef026cad00000000000000005fa44b7d0000000000000000380cef350000000000000000f7359401, 0, [80]),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (320, 80, 0xdf0c4b9b00000000000000005fa44b7d0000000000000000548d3e390000000000000000e5a483490000000000000000095d5f530000000000000000d789be9b00000000000000006b0b1f91000000000000000049e14f390000000000000000eb42237900000000000000000b14ceff0000000000000000cf2f602b000000000000000076a59e5100000000000000003fbacddb0000000000000000efd753cf00000000000000000dec7fa10000000000000000c611c849000000000000000082572c3900000000000000003632c0850000000000000000f358c7e9000000000000000011dd6f270000000000000000bc47703b00000000000000008e02f4eb00000000000000002d60a6fb0000000000000000f5bddb29000000000000000016dde61f0000000000000000b1e87b330000000000000000998c32430000000000000000255a40650000000000000000f700a61500000000000000001ce18fa70000000000000000a70e7ac70000000000000000a4d6734500000000000000001e3355b90000000000000000f71e0cd9000000000000000023d997d500000000000000009bd42fe70000000000000000afc5e243000000000000000017fd88f10000000000000000f615c6f900000000000000002bb4d0450000000000000000905548eb0000000000000000ba3f8973000000000000000012c829950000000000000000f3ea60010000000000000000345fda77000000000000000084ae1d4f0000000000000000c429957100000000000000000ea00ef70000000000000000f0a1313d00000000000000003dc5578d000000000000000078fb67d90000000000000000cd6b94e100000000000000000b8f788d0000000000000000ec42548b000000000000000047ce1cff00000000000000006d59ffbd0000000000000000d5eeb4b90000000000000000099df4af0000000000000000e6d89063000000000000000052616daf000000000000000061e6918d0000000000000000dd9df885000000000000000008d04def0000000000000000e0713d4500000000000000005d6536f5000000000000000056bd587d0000000000000000e4666e23000000000000000009287f550000000000000000d91c24cd000000000000000068be50db00000000000000004bf9d8cf0000000000000000ea375c7900000000000000000aa5af6f0000000000000000d0eb5ad300000000000000007450c117000000000000000041b69bf70000000000000000ef026cad00000000000000000d4432770000000000000000c7f310cb0000000000000000800000010000000000000000380cef350000000000000000f2bbcd89000000000000000010fd93530000000000000000be49640900000000000000008baf3ee900000000000000002f14a52d0000000000000000f55a5091000000000000000015c8a3870000000000000000b406273100000000000000009741af25000000000000000026e3db330000000000000000f6d780ab00000000000000001b9991dd0000000000000000a942a7830000000000000000a29ac90b00000000000000001f8ec2bb0000000000000000f72fb21100000000000000002262077b00000000000000009e196e730000000000000000ad9e9251000000000000000019276f9d0000000000000000f6620b5100000000000000002a114b47000000000000000092a600430000000000000000b831e301000000000000000013bdab750000000000000000f4708773000000000000000032946b1f0000000000000000870498270000000000000000c23aa87300000000000000000f5ecec30000000000000000f15ff10900000000000000003bd66a8f00000000000000007b51e2b10000000000000000cba0258900000000000000000c159fff0000000000000000ed37d66b000000000000000045c0768d00000000000000006faab7150000000000000000d44b2fbb000000000000000009ea39070000000000000000e802770f0000000000000000503a1dbd0000000000000000642bd0190000000000000000dc26682b000000000000000008e1f3270000000000000000e1ccaa4700000000000000005b298cbb000000000000000058f185390000000000000000e31e7059000000000000000008ff59eb0000000000000000daa5bf9b00000000000000006673cdbd00000000000000004e1784cd0000000000000000e92219e100000000000000000a4224d70000000000000000d29f5905000000000000000071fd0b15000000000000000043b88fc50000000000000000ee2290d900000000000000000ca738170000000000000000c9cd3f7b00000000000000007da8d3c7000000000000000039ee37b70000000000000000f213805f00000000000000001028ac310000000000000000c04532250000000000000000895a61af000000000000000030d09fd50000000000000000f4eb3101000000000000000014bddc870000000000000000b61eb0c7000000000000000094f4e06f0000000000000000287641650000000000000000f6a2a0ad00000000000000001a5b7cb70000000000000000ab72c1c70000000000000000a05bb483000000000000000020f3b4650000000000000000f7359401, 0, [80]),
  (5, 0, 0x1f8ec2bb0000000000000000a4d673450000000000000000a4d6734500000000000000001f8ec2bb0000000000000000f7359401, 0x39ee37b70000000000000000f15ff10900000000000000000ea00ef70000000000000000c611c849000000000000000080000001, []),
  (320, 240, 0xe1ccaa47000000000000000056bd587d000000000000000061e6918d0000000000000000daa5bf9b0000000000000000095d5f530000000000000000e802770f00000000000000004bf9d8cf00000000000000006d59ffbd0000000000000000d29f590500000000000000000b14ceff0000000000000000ed37d66b000000000000000041b69bf7000000000000000078fb67d90000000000000000c9cd3f7b00000000000000000dec7fa10000000000000000f15ff1090000000000000000380cef35000000000000000084ae1d4f0000000000000000c0453225000000000000000011dd6f270000000000000000f470877300000000000000002f14a52d0000000000000000905548eb0000000000000000b61eb0c7000000000000000016dde61f0000000000000000f6620b51000000000000000026e3db3300000000000000009bd42fe70000000000000000ab72c1c700000000000000001ce18fa70000000000000000f72fb21100000000000000001f8ec2bb0000000000000000a70e7ac70000000000000000a05bb483000000000000000023d997d50000000000000000f6d780ab000000000000000019276f9d0000000000000000b1e87b33000000000000000094f4e06f00000000000000002bb4d0450000000000000000f55a5091000000000000000013bdab750000000000000000bc47703b0000000000000000895a61af0000000000000000345fda770000000000000000f2bbcd8900000000000000000f5ecec30000000000000000c611c84900000000000000007da8d3c700000000000000003dc5578d0000000000000000ef026cad00000000000000000c159fff0000000000000000cf2f602b000000000000000071fd0b15000000000000000047ce1cff0000000000000000ea375c79000000000000000009ea39070000000000000000d789be9b00000000000000006673cdbd000000000000000052616daf0000000000000000e4666e23000000000000000008e1f3270000000000000000df0c4b9b00000000000000005b298cbb00000000000000005d6536f50000000000000000dd9df885000000000000000008ff59eb0000000000000000e5a483490000000000000000503a1dbd000000000000000068be50db0000000000000000d5eeb4b900000000000000000a4224d70000000000000000eb422379000000000000000045c0768d00000000000000007450c1170000000000000000cd6b94e100000000000000000ca738170000000000000000efd753cf00000000000000003bd66a8f0000000000000000800000010000000000000000c429957100000000000000001028ac310000000000000000f358c7e9000000000000000032946b1f00000000000000008baf3ee90000000000000000ba3f8973000000000000000014bddc870000000000000000f5bddb2900000000000000002a114b4700000000000000009741af250000000000000000afc5e24300000000000000001a5b7cb70000000000000000f700a61500000000000000002262077b0000000000000000a29ac90b0000000000000000a4d67345000000000000000020f3b4650000000000000000f71e0cd900000000000000001b9991dd0000000000000000ad9e92510000000000000000998c32430000000000000000287641650000000000000000f615c6f9000000000000000015c8a3870000000000000000b831e30100000000000000008e02f4eb000000000000000030d09fd50000000000000000f3ea6001000000000000000010fd93530000000000000000c23aa873000000000000000082572c39000000000000000039ee37b70000000000000000f0a1313d00000000000000000d4432770000000000000000cba02589000000000000000076a59e51000000000000000043b88fc50000000000000000ec42548b00000000000000000aa5af6f0000000000000000d44b2fbb00000000000000006b0b1f9100000000000000004e1784cd0000000000000000e6d89063000000000000000009287f550000000000000000dc26682b00000000000000005fa44b7d000000000000000058f185390000000000000000e0713d45000000000000000008d04def0000000000000000e31e70590000000000000000548d3e390000000000000000642bd0190000000000000000d91c24cd0000000000000000099df4af0000000000000000e92219e1000000000000000049e14f3900000000000000006faab7150000000000000000d0eb5ad300000000000000000b8f788d0000000000000000ee2290d900000000000000003fbacddb00000000000000007b51e2b10000000000000000c7f310cb00000000000000000ea00ef70000000000000000f213805f00000000000000003632c0850000000000000000870498270000000000000000be496409000000000000000012c829950000000000000000f4eb310100000000000000002d60a6fb000000000000000092a600430000000000000000b4062731000000000000000017fd88f10000000000000000f6a2a0ad0000000000000000255a406500000000000000009e196e730000000000000000a942a78300000000000000001e3355b90000000000000000f7359401, 0, [80]),
  (32, 24, 0xe31e7059000000000000000052616daf000000000000000068be50db0000000000000000d44b2fbb00000000000000000b14ceff0000000000000000ee2290d900000000000000003dc5578d0000000000000000800000010000000000000000c23aa873000000000000000011dd6f270000000000000000f4eb310100000000000000002bb4d04500000000000000009741af250000000000000000ad9e925100000000000000001ce18fa70000000000000000f7359401, 0, [8]),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (160, 120, 0xec42548b000000000000000032946b1f0000000000000000a05bb483000000000000000092a6004300000000000000003dc5578d0000000000000000e5a483490000000000000000099df4af0000000000000000f15ff1090000000000000000287641650000000000000000ad9e9251000000000000000084ae1d4f000000000000000049e14f390000000000000000dd9df88500000000000000000c159fff0000000000000000f4eb310100000000000000001f8ec2bb0000000000000000ba3f8973000000000000000076a59e51000000000000000056bd587d0000000000000000d44b2fbb00000000000000001028ac310000000000000000f6d780ab000000000000000017fd88f10000000000000000c611c849000000000000000068be50db0000000000000000642bd0190000000000000000c9cd3f7b000000000000000015c8a3870000000000000000f71e0cd9000000000000000011dd6f270000000000000000d0eb5ad300000000000000005b298cbb000000000000000071fd0b150000000000000000be49640900000000000000001ce18fa70000000000000000f5bddb2900000000000000000d4432770000000000000000daa5bf9b00000000000000004e1784cd0000000000000000800000010000000000000000b1e87b330000000000000000255a40650000000000000000f2bbcd8900000000000000000a4224d70000000000000000e31e7059000000000000000041b69bf700000000000000008e02f4eb0000000000000000a4d6734500000000000000002f14a52d0000000000000000ee2290d9000000000000000008e1f3270000000000000000ea375c7900000000000000003632c08500000000000000009bd42fe700000000000000009741af25000000000000000039ee37b70000000000000000e802770f000000000000000009287f550000000000000000efd753cf00000000000000002bb4d0450000000000000000a942a7830000000000000000895a61af000000000000000045c0768d0000000000000000e0713d4500000000000000000b14ceff0000000000000000f3ea600100000000000000002262077b0000000000000000b61eb0c700000000000000007b51e2b1000000000000000052616daf0000000000000000d789be9b00000000000000000ea00ef70000000000000000f6620b5100000000000000001a5b7cb70000000000000000c23aa87300000000000000006d59ffbd00000000000000005fa44b7d0000000000000000cd6b94e1000000000000000013bdab750000000000000000f7359401, 0, [40]),
  (320, 80, 0xed37d66b00000000000000002f14a52d0000000000000000a70e7ac70000000000000000895a61af000000000000000047ce1cff0000000000000000dd9df88500000000000000000ca738170000000000000000f5bddb2900000000000000001b9991dd0000000000000000c23aa87300000000000000006b0b1f910000000000000000642bd0190000000000000000c7f310cb000000000000000017fd88f10000000000000000f6a2a0ad00000000000000000ea00ef70000000000000000d91c24cd00000000000000004e1784cd000000000000000082572c390000000000000000ad9e925100000000000000002a114b470000000000000000efd753cf000000000000000008ff59eb0000000000000000ea375c790000000000000000345fda770000000000000000a05bb4830000000000000000905548eb000000000000000041b69bf70000000000000000e1ccaa4700000000000000000b14ceff0000000000000000f470877300000000000000001f8ec2bb0000000000000000bc47703b000000000000000071fd0b1500000000000000005d6536f50000000000000000cd6b94e1000000000000000014bddc870000000000000000f71e0cd9000000000000000010fd93530000000000000000d44b2fbb0000000000000000548d3e3900000000000000007b51e2b10000000000000000b40627310000000000000000255a40650000000000000000f213805f0000000000000000099df4af0000000000000000e6d89063000000000000000039ee37b70000000000000000998c324300000000000000009741af2500000000000000003bd66a8f0000000000000000e5a48349000000000000000009ea39070000000000000000f2bbcd89000000000000000023d997d50000000000000000b61eb0c7000000000000000078fb67d9000000000000000056bd587d0000000000000000d29f5905000000000000000011dd6f270000000000000000f72fb211000000000000000013bdab750000000000000000cf2f602b00000000000000005b298cbb00000000000000007450c1170000000000000000ba3f8973000000000000000020f3b4650000000000000000f3ea600100000000000000000aa5af6f0000000000000000e31e705900000000000000003fbacddb000000000000000092a6004300000000000000009e196e7300000000000000003632c0850000000000000000e92219e1000000000000000009287f550000000000000000f0a1313d0000000000000000287641650000000000000000afc5e2430000000000000000800000010000000000000000503a1dbd0000000000000000d789be9b00000000000000000f5ecec30000000000000000f6d780ab000000000000000016dde61f0000000000000000c9cd3f7b000000000000000061e6918d00000000000000006d59ffbd0000000000000000c045322500000000000000001ce18fa70000000000000000f55a509100000000000000000c159fff0000000000000000df0c4b9b000000000000000045c0768d00000000000000008baf3ee90000000000000000a4d67345000000000000000030d09fd50000000000000000ec42548b000000000000000008d04def0000000000000000ee2290d900000000000000002d60a6fb0000000000000000a942a783000000000000000087049827000000000000000049e14f390000000000000000dc26682b00000000000000000d4432770000000000000000f615c6f900000000000000001a5b7cb70000000000000000c4299571000000000000000068be50db00000000000000006673cdbd0000000000000000c611c849000000000000000019276f9d0000000000000000f6620b5100000000000000000dec7fa10000000000000000daa5bf9b00000000000000004bf9d8cf000000000000000084ae1d4f0000000000000000ab72c1c700000000000000002bb4d0450000000000000000ef026cad000000000000000008e1f3270000000000000000eb422379000000000000000032946b1f0000000000000000a29ac90b00000000000000008e02f4eb000000000000000043b88fc50000000000000000e0713d4500000000000000000b8f788d0000000000000000f4eb310100000000000000001e3355b90000000000000000be49640900000000000000006faab71500000000000000005fa44b7d0000000000000000cba02589000000000000000015c8a3870000000000000000f700a61500000000000000001028ac310000000000000000d5eeb4b9000000000000000052616daf00000000000000007da8d3c70000000000000000b1e87b33000000000000000026e3db330000000000000000f15ff1090000000000000000095d5f530000000000000000e802770f0000000000000000380cef3500000000000000009bd42fe7000000000000000094f4e06f00000000000000003dc5578d0000000000000000e4666e2300000000000000000a4224d70000000000000000f358c7e900000000000000002262077b0000000000000000b831e301000000000000000076a59e51000000000000000058f185390000000000000000d0eb5ad3000000000000000012c829950000000000000000f7359401, 0, [80]),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (1, 0, 0, 0, []),
  (320, 80, 0xf55a509100000000000000001028ac310000000000000000e6d890630000000000000000255a40650000000000000000cba02589000000000000000045c0768d0000000000000000a70e7ac700000000000000006d59ffbd00000000000000007da8d3c700000000000000009741af250000000000000000548d3e390000000000000000be496409000000000000000030d09fd50000000000000000dd9df885000000000000000016dde61f0000000000000000f15ff109000000000000000009ea39070000000000000000f71e0cd900000000000000000b8f788d0000000000000000ee2290d900000000000000001b9991dd0000000000000000d789be9b0000000000000000380cef350000000000000000b61eb0c700000000000000005d6536f500000000000000008e02f4eb0000000000000000870498270000000000000000642bd0190000000000000000afc5e24300000000000000003dc5578d0000000000000000d29f590500000000000000001f8ec2bb0000000000000000eb42237900000000000000000d4432770000000000000000f6a2a0ad000000000000000009287f550000000000000000f358c7e9000000000000000013bdab750000000000000000e1ccaa4700000000000000002bb4d0450000000000000000c429957100000000000000004e1784cd00000000000000009e196e73000000000000000076a59e5100000000000000007450c1170000000000000000a05bb48300000000000000004bf9d8cf0000000000000000c611c84900000000000000002a114b470000000000000000e31e7059000000000000000012c829950000000000000000f3ea6001000000000000000008ff59eb0000000000000000f6620b5100000000000000000dec7fa10000000000000000ea375c79000000000000000020f3b4650000000000000000d0eb5ad300000000000000003fbacddb0000000000000000ad9e925100000000000000006673cdbd000000000000000084ae1d4f0000000000000000905548eb00000000000000005b298cbb0000000000000000b831e30100000000000000003632c0850000000000000000d91c24cd00000000000000001a5b7cb70000000000000000ef026cad00000000000000000b14ceff0000000000000000f72fb21100000000000000000a4224d70000000000000000f0a1313d000000000000000017fd88f10000000000000000dc26682b000000000000000032946b1f0000000000000000bc47703b000000000000000056bd587d000000000000000094f4e06f00000000000000008000000100000000000000006b0b1f910000000000000000a942a783000000000000000043b88fc50000000000000000cd6b94e1000000000000000023d997d50000000000000000e802770f00000000000000000f5ecec30000000000000000f5bddb29000000000000000008d04def0000000000000000f4eb3101000000000000000010fd93530000000000000000e5a48349000000000000000026e3db330000000000000000c9cd3f7b000000000000000047ce1cff0000000000000000a4d6734500000000000000006faab71500000000000000007b51e2b10000000000000000998c3243000000000000000052616daf0000000000000000c045322500000000000000002f14a52d0000000000000000df0c4b9b000000000000000015c8a3870000000000000000f213805f0000000000000000099df4af0000000000000000f700a61500000000000000000c159fff0000000000000000ed37d66b00000000000000001ce18fa70000000000000000d5eeb4b9000000000000000039ee37b70000000000000000b406273100000000000000005fa44b7d00000000000000008baf3ee90000000000000000895a61af000000000000000061e6918d0000000000000000b1e87b3300000000000000003bd66a8f0000000000000000d44b2fbb00000000000000001e3355b90000000000000000ec42548b00000000000000000ca738170000000000000000f6d780ab0000000000000000095d5f530000000000000000f2bbcd89000000000000000014bddc870000000000000000e0713d4500000000000000002d60a6fb0000000000000000c23aa8730000000000000000503a1dbd00000000000000009bd42fe7000000000000000078fb67d9000000000000000071fd0b150000000000000000a29ac90b000000000000000049e14f390000000000000000c7f310cb0000000000000000287641650000000000000000e4666e23000000000000000011dd6f270000000000000000f4708773000000000000000008e1f3270000000000000000f615c6f900000000000000000ea00ef70000000000000000e92219e100000000000000002262077b0000000000000000cf2f602b000000000000000041b69bf70000000000000000ab72c1c7000000000000000068be50db000000000000000082572c39000000000000000092a60043000000000000000058f185390000000000000000ba3f89730000000000000000345fda770000000000000000daa5bf9b000000000000000019276f9d0000000000000000efd753cf00000000000000000aa5af6f0000000000000000f7359401, 0, [80]),
  (40, 10, 0xf5bddb2900000000000000000ea00ef70000000000000000ea375c7900000000000000001f8ec2bb0000000000000000d44b2fbb000000000000000039ee37b70000000000000000b61eb0c700000000000000005b298cbb000000000000000092a6004300000000000000008000000100000000000000006d59ffbd0000000000000000a4d67345000000000000000049e14f390000000000000000c611c84900000000000000002bb4d0450000000000000000e0713d45000000000000000015c8a3870000000000000000f15ff10900000000000000000a4224d70000000000000000f7359401, 0, [10]),
  (320, 240, 0xf615c6f900000000000000000d4432770000000000000000ed37d66b00000000000000001a5b7cb70000000000000000dc26682b00000000000000002f14a52d0000000000000000c4299571000000000000000049e14f390000000000000000a70e7ac7000000000000000068be50db0000000000000000870498270000000000000000895a61af00000000000000006673cdbd0000000000000000a942a783000000000000000047ce1cff0000000000000000c611c84900000000000000002d60a6fb0000000000000000dd9df885000000000000000019276f9d0000000000000000ee2290d900000000000000000ca738170000000000000000f6620b51000000000000000008d04def0000000000000000f5bddb2900000000000000000dec7fa10000000000000000ec42548b00000000000000001b9991dd0000000000000000daa5bf9b000000000000000030d09fd50000000000000000c23aa87300000000000000004bf9d8cf0000000000000000a4d6734500000000000000006b0b1f91000000000000000084ae1d4f00000000000000008baf3ee90000000000000000642bd0190000000000000000ab72c1c7000000000000000045c0768d0000000000000000c7f310cb00000000000000002bb4d0450000000000000000df0c4b9b000000000000000017fd88f10000000000000000ef026cad00000000000000000c159fff0000000000000000f6a2a0ad000000000000000008e1f3270000000000000000f55a509100000000000000000ea00ef70000000000000000eb42237900000000000000001ce18fa70000000000000000d91c24cd000000000000000032946b1f0000000000000000c045322500000000000000004e1784cd0000000000000000a29ac90b00000000000000006d59ffbd000000000000000082572c3900000000000000008e02f4eb000000000000000061e6918d0000000000000000ad9e9251000000000000000043b88fc50000000000000000c9cd3f7b00000000000000002a114b470000000000000000e0713d45000000000000000016dde61f0000000000000000efd753cf00000000000000000b8f788d0000000000000000f6d780ab000000000000000008ff59eb0000000000000000f4eb310100000000000000000f5ecec30000000000000000ea375c7900000000000000001e3355b90000000000000000d789be9b0000000000000000345fda770000000000000000be4964090000000000000000503a1dbd0000000000000000a05bb48300000000000000006faab7150000000000000000800000010000000000000000905548eb00000000000000005fa44b7d0000000000000000afc5e243000000000000000041b69bf70000000000000000cba025890000000000000000287641650000000000000000e1ccaa47000000000000000015c8a3870000000000000000f0a1313d00000000000000000b14ceff0000000000000000f700a615000000000000000009287f550000000000000000f470877300000000000000001028ac310000000000000000e92219e100000000000000001f8ec2bb0000000000000000d5eeb4b900000000000000003632c0850000000000000000bc47703b000000000000000052616daf00000000000000009e196e73000000000000000071fd0b1500000000000000007da8d3c7000000000000000092a6004300000000000000005d6536f50000000000000000b1e87b3300000000000000003fbacddb0000000000000000cd6b94e1000000000000000026e3db330000000000000000e31e7059000000000000000014bddc870000000000000000f15ff10900000000000000000aa5af6f0000000000000000f71e0cd90000000000000000095d5f530000000000000000f3ea6001000000000000000010fd93530000000000000000e802770f000000000000000020f3b4650000000000000000d44b2fbb0000000000000000380cef350000000000000000ba3f89730000000000000000548d3e3900000000000000009bd42fe700000000000000007450c11700000000000000007b51e2b1000000000000000094f4e06f00000000000000005b298cbb0000000000000000b406273100000000000000003dc5578d0000000000000000cf2f602b0000000000000000255a40650000000000000000e4666e23000000000000000013bdab750000000000000000f213805f00000000000000000a4224d70000000000000000f72fb2110000000000000000099df4af0000000000000000f358c7e9000000000000000011dd6f270000000000000000e6d8906300000000000000002262077b0000000000000000d29f5905000000000000000039ee37b70000000000000000b831e301000000000000000056bd587d0000000000000000998c3243000000000000000076a59e51000000000000000078fb67d900000000000000009741af25000000000000000058f185390000000000000000b61eb0c700000000000000003bd66a8f0000000000000000d0eb5ad3000000000000000023d997d50000000000000000e5a48349000000000000000012c829950000000000000000f2bbcd89000000000000000009ea39070000000000000000f7359401, 0, [80]),
  (160, 120, 0xf6620b5100000000000000000c159fff0000000000000000efd753cf000000000000000015c8a3870000000000000000e31e70590000000000000000255a40650000000000000000d0eb5ad3000000000000000039ee37b70000000000000000ba3f8973000000000000000052616daf0000000000000000a05bb48300000000000000006d59ffbd000000000000000084ae1d4f0000000000000000895a61af000000000000000068be50db0000000000000000a4d6734500000000000000004e1784cd0000000000000000be49640900000000000000003632c0850000000000000000d44b2fbb00000000000000002262077b0000000000000000e5a48349000000000000000013bdab750000000000000000f15ff10900000000000000000b14ceff0000000000000000f6d780ab000000000000000008e1f3270000000000000000f5bddb2900000000000000000d4432770000000000000000ee2290d9000000000000000017fd88f10000000000000000e0713d450000000000000000287641650000000000000000cd6b94e100000000000000003dc5578d0000000000000000b61eb0c7000000000000000056bd587d00000000000000009bd42fe7000000000000000071fd0b1500000000000000008000000100000000000000008e02f4eb0000000000000000642bd0190000000000000000a942a783000000000000000049e14f390000000000000000c23aa873000000000000000032946b1f0000000000000000d789be9b00000000000000001f8ec2bb0000000000000000e802770f000000000000000011dd6f270000000000000000f2bbcd8900000000000000000a4224d70000000000000000f71e0cd9000000000000000009287f550000000000000000f4eb310100000000000000000ea00ef70000000000000000ec42548b00000000000000001a5b7cb70000000000000000dd9df88500000000000000002bb4d0450000000000000000c9cd3f7b000000000000000041b69bf70000000000000000b1e87b3300000000000000005b298cbb00000000000000009741af25000000000000000076a59e5100000000000000007b51e2b1000000000000000092a6004300000000000000005fa44b7d0000000000000000ad9e9251000000000000000045c0768d0000000000000000c611c84900000000000000002f14a52d0000000000000000daa5bf9b00000000000000001ce18fa70000000000000000ea375c7900000000000000001028ac310000000000000000f3ea60010000000000000000099df4af0000000000000000f7359401, 0, [40]),
  (64, 16, 0xf6a2a0ad00000000000000000b14ceff0000000000000000f213805f000000000000000011dd6f270000000000000000e92219e100000000000000001ce18fa70000000000000000dc26682b00000000000000002bb4d0450000000000000000cba0258900000000000000003dc5578d0000000000000000b831e301000000000000000052616daf0000000000000000a29ac90b000000000000000068be50db00000000000000008baf3ee900000000000000008000000100000000000000007450c11700000000000000009741af2500000000000000005d6536f50000000000000000ad9e9251000000000000000047ce1cff0000000000000000c23aa8730000000000000000345fda770000000000000000d44b2fbb000000000000000023d997d50000000000000000e31e7059000000000000000016dde61f0000000000000000ee2290d900000000000000000dec7fa10000000000000000f4eb31010000000000000000095d5f530000000000000000f7359401, 0, [16]),
  (80, 20, 0xf6d780ab00000000000000000a4224d70000000000000000f3ea600100000000000000000ea00ef70000000000000000ee2290d9000000000000000015c8a3870000000000000000e5a4834900000000000000001f8ec2bb0000000000000000daa5bf9b00000000000000002bb4d0450000000000000000cd6b94e1000000000000000039ee37b70000000000000000be496409000000000000000049e14f390000000000000000ad9e925100000000000000005b298cbb00000000000000009bd42fe700000000000000006d59ffbd0000000000000000895a61af000000000000000080000001000000000000000076a59e51000000000000000092a600430000000000000000642bd0190000000000000000a4d67345000000000000000052616daf0000000000000000b61eb0c7000000000000000041b69bf70000000000000000c611c849000000000000000032946b1f0000000000000000d44b2fbb0000000000000000255a40650000000000000000e0713d4500000000000000001a5b7cb70000000000000000ea375c79000000000000000011dd6f270000000000000000f15ff10900000000000000000c159fff0000000000000000f5bddb29000000000000000009287f550000000000000000f7359401, 0, [20]),
  (320, 240, 0xf700a6150000000000000000099df4af0000000000000000f55a509100000000000000000c159fff0000000000000000f213805f00000000000000001028ac310000000000000000ed37d66b000000000000000015c8a3870000000000000000e6d8906300000000000000001ce18fa70000000000000000df0c4b9b0000000000000000255a40650000000000000000d5eeb4b900000000000000002f14a52d0000000000000000cba02589000000000000000039ee37b70000000000000000c0453225000000000000000045c0768d0000000000000000b4062731000000000000000052616daf0000000000000000a70e7ac700000000000000005fa44b7d0000000000000000998c324300000000000000006d59ffbd00000000000000008baf3ee900000000000000007b51e2b100000000000000007da8d3c70000000000000000895a61af00000000000000006faab71500000000000000009741af25000000000000000061e6918d0000000000000000a4d673450000000000000000548d3e390000000000000000b1e87b33000000000000000047ce1cff0000000000000000be49640900000000000000003bd66a8f0000000000000000c9cd3f7b000000000000000030d09fd50000000000000000d44b2fbb000000000000000026e3db330000000000000000dd9df88500000000000000001e3355b90000000000000000e5a48349000000000000000016dde61f0000000000000000ec42548b000000000000000010fd93530000000000000000f15ff10900000000000000000ca738170000000000000000f4eb3101000000000000000009ea39070000000000000000f6d780ab000000000000000008d04def0000000000000000f71e0cd90000000000000000095d5f530000000000000000f5bddb2900000000000000000b8f788d0000000000000000f2bbcd8900000000000000000f5ecec30000000000000000ee2290d9000000000000000014bddc870000000000000000e802770f00000000000000001b9991dd0000000000000000e0713d45000000000000000023d997d50000000000000000d789be9b00000000000000002d60a6fb0000000000000000cd6b94e10000000000000000380cef350000000000000000c23aa873000000000000000043b88fc50000000000000000b61eb0c70000000000000000503a1dbd0000000000000000a942a78300000000000000005d6536f500000000000000009bd42fe700000000000000006b0b1f9100000000000000008e02f4eb000000000000000078fb67d9000000000000000080000001000000000000000087049827000000000000000071fd0b15000000000000000094f4e06f0000000000000000642bd0190000000000000000a29ac90b000000000000000056bd587d0000000000000000afc5e243000000000000000049e14f390000000000000000bc47703b00000000000000003dc5578d0000000000000000c7f310cb000000000000000032946b1f0000000000000000d29f59050000000000000000287641650000000000000000dc26682b00000000000000001f8ec2bb0000000000000000e4666e23000000000000000017fd88f10000000000000000eb422379000000000000000011dd6f270000000000000000f0a1313d00000000000000000d4432770000000000000000f470877300000000000000000a4224d70000000000000000f6a2a0ad000000000000000008e1f3270000000000000000f72fb211000000000000000009287f550000000000000000f615c6f900000000000000000b14ceff0000000000000000f358c7e900000000000000000ea00ef70000000000000000ef026cad000000000000000013bdab750000000000000000e92219e100000000000000001a5b7cb70000000000000000e1ccaa4700000000000000002262077b0000000000000000d91c24cd00000000000000002bb4d0450000000000000000cf2f602b00000000000000003632c0850000000000000000c4299571000000000000000041b69bf70000000000000000b831e30100000000000000004e1784cd0000000000000000ab72c1c700000000000000005b298cbb00000000000000009e196e73000000000000000068be50db0000000000000000905548eb000000000000000076a59e51000000000000000082572c39000000000000000084ae1d4f00000000000000007450c117000000000000000092a6004300000000000000006673cdbd0000000000000000a05bb483000000000000000058f185390000000000000000ad9e925100000000000000004bf9d8cf0000000000000000ba3f897300000000000000003fbacddb0000000000000000c611c8490000000000000000345fda770000000000000000d0eb5ad300000000000000002a114b470000000000000000daa5bf9b000000000000000020f3b4650000000000000000e31e7059000000000000000019276f9d0000000000000000ea375c79000000000000000012c829950000000000000000efd753cf00000000000000000dec7fa10000000000000000f3ea600100000000000000000aa5af6f0000000000000000f6620b51000000000000000008ff59eb0000000000000000f7359401, 0, [80]),
  (160, 40, 0xf71e0cd9000000000000000009287f550000000000000000f6620b5100000000000000000a4224d70000000000000000f4eb310100000000000000000c159fff0000000000000000f2bbcd8900000000000000000ea00ef70000000000000000efd753cf000000000000000011dd6f270000000000000000ec42548b000000000000000015c8a3870000000000000000e802770f00000000000000001a5b7cb70000000000000000e31e705900000000000000001f8ec2bb0000000000000000dd9df8850000000000000000255a40650000000000000000d789be9b00000000000000002bb4d0450000000000000000d0eb5ad3000000000000000032946b1f0000000000000000c9cd3f7b000000000000000039ee37b70000000000000000c23aa873000000000000000041b69bf70000000000000000ba3f8973000000000000000049e14f390000000000000000b1e87b33000000000000000052616daf0000000000000000a942a78300000000000000005b298cbb0000000000000000a05bb4830000000000000000642bd01900000000000000009741af2500000000000000006d59ffbd00000000000000008e02f4eb000000000000000076a59e51000000000000000084ae1d4f00000000000000008000000100000000000000007b51e2b10000000000000000895a61af000000000000000071fd0b15000000000000000092a60043000000000000000068be50db00000000000000009bd42fe700000000000000005fa44b7d0000000000000000a4d67345000000000000000056bd587d0000000000000000ad9e925100000000000000004e1784cd0000000000000000b61eb0c7000000000000000045c0768d0000000000000000be49640900000000000000003dc5578d0000000000000000c611c84900000000000000003632c0850000000000000000cd6b94e100000000000000002f14a52d0000000000000000d44b2fbb0000000000000000287641650000000000000000daa5bf9b00000000000000002262077b0000000000000000e0713d4500000000000000001ce18fa70000000000000000e5a48349000000000000000017fd88f10000000000000000ea375c79000000000000000013bdab750000000000000000ee2290d900000000000000001028ac310000000000000000f15ff10900000000000000000d4432770000000000000000f3ea600100000000000000000b14ceff0000000000000000f5bddb290000000000000000099df4af0000000000000000f6d780ab000000000000000008e1f3270000000000000000f7359401, 0, [40])
]

private def sepKAT : Array (ℕ) := #[
  1, 4, 10, 20, 35, 56, 84, 120, 165, 220, 286, 364, 455, 560,
  680, 816, 969, 1140, 1330, 1540, 1771, 2024, 2300, 2600, 2925, 3276, 3654, 4060,
  4495, 4960, 5456, 5984, 6545, 7140, 7770, 8436, 9139, 9880, 10660, 11480, 12341, 13244,
  14190, 15180, 16215, 17296, 18424, 19600, 20825, 22100, 23426, 24804, 26235, 27720, 29260, 30856,
  32509, 34220, 35990, 37820, 39711, 41664, 43680, 45760, 47905, 50116, 52394, 54740, 57155, 59640,
  62196, 64824, 67525, 70300, 73150, 76072, 79063, 82120, 85240, 88420, 91657, 94948, 98290, 101680,
  105115, 108592, 112108, 115660, 119245, 122860, 126502, 130168, 133855, 137560, 141280, 145012, 148753, 152500,
  156250, 160000, 163747, 167488, 171220, 174940, 178645, 182332, 185998, 189640, 193255, 196840, 200392, 203908,
  207385, 210820, 214210, 217552, 220843, 224080, 227260, 230380, 233437, 236428, 239350, 242200, 244975, 247672,
  250288, 252820, 255265, 257620, 259882, 262048, 264115, 266080, 267940, 269692, 271333, 272860, 274270, 275560,
  276727, 277768, 278680, 279460, 280105, 280612, 280978, 281200, 281275, 281200, 280978, 280612, 280105, 279460,
  278680, 277768, 276727, 275560, 274270, 272860, 271333, 269692, 267940, 266080, 264115, 262048, 259882, 257620,
  255265, 252820, 250288, 247672, 244975, 242200, 239350, 236428, 233437, 230380, 227260, 224080, 220843, 217552,
  214210, 210820, 207385, 203908, 200392, 196840, 193255, 189640, 185998, 182332, 178645, 174940, 171220, 167488,
  163747, 160000, 156250, 152500, 148753, 145012, 141280, 137560, 133855, 130168, 126502, 122860, 119245, 115660,
  112108, 108592, 105115, 101680, 98290, 94948, 91657, 88420, 85240, 82120, 79063, 76072, 73150, 70300,
  67525, 64824, 62196, 59640, 57155, 54740, 52394, 50116, 47905, 45760, 43680, 41664, 39711, 37820,
  35990, 34220, 32509, 30856, 29260, 27720, 26235, 24804, 23426, 22100, 20825, 19600, 18424, 17296,
  16215, 15180, 14190, 13244, 12341, 11480, 10660, 9880, 9139, 8436, 7770, 7140, 6545, 5984,
  5456, 4960, 4495, 4060, 3654, 3276, 2925, 2600, 2300, 2024, 1771, 1540, 1330, 1140,
  969, 816, 680, 560, 455, 364, 286, 220, 165, 120, 84, 56, 35, 20,
  10, 4, 1
]

private def sepKBT : Array (ℕ) := #[
  23969, 23936, 23840, 23684, 23471, 23204, 22886, 22520, 22109, 21656, 21164, 20636, 20075, 19484,
  18866, 18224, 17561, 16880, 16184, 15476, 14759, 14036, 13310, 12584, 11861, 11144, 10436, 9740,
  9059, 8396, 7754, 7136, 6545, 5984, 5456, 4960, 4495, 4060, 3654, 3276, 2925, 2600,
  2300, 2024, 1771, 1540, 1330, 1140, 969, 816, 680, 560, 455, 364, 286, 220,
  165, 120, 84, 56, 35, 20, 10, 4, 1
]

end RunnerTorus

namespace RunnerTorus

private def sepBase : ℤ := 2 ^ 96
private def sepBias : ℤ := 2 ^ 91

private def sepPack (f : ℕ → ℤ) (start : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => f start + sepBase * sepPack f (start + 1) n

private theorem sepPack_add (f g : ℕ → ℤ) (s n : ℕ) :
    sepPack (fun i ↦ f i + g i) s n = sepPack f s n + sepPack g s n := by
  induction n generalizing s with
  | zero => simp [sepPack]
  | succ n ih => rw [sepPack, sepPack, sepPack, ih]; ring

private theorem sepPack_mul (a : ℤ) (f : ℕ → ℤ) (s n : ℕ) :
    sepPack (fun i ↦ a * f i) s n = a * sepPack f s n := by
  induction n generalizing s with
  | zero => simp [sepPack]
  | succ n ih => rw [sepPack, sepPack, ih]; ring

private theorem sepPack_sub (f g : ℕ → ℤ) (s n : ℕ) :
    sepPack (fun i ↦ f i - g i) s n = sepPack f s n - sepPack g s n := by
  rw [show (fun i ↦ f i - g i) = (fun i ↦ f i + (-1) * g i) by funext i; ring,
    sepPack_add, sepPack_mul]
  ring

private theorem sepPack_listSum {α : Type} (xs : List α) (f : α → ℕ → ℤ) (s n : ℕ) :
    (xs.map fun x ↦ sepPack (f x) s n).sum = sepPack (fun i ↦ (xs.map fun x ↦ f x i).sum) s n := by
  induction xs with
  | nil =>
    induction n generalizing s with
    | zero => simp [sepPack]
    | succ n ih =>
      simp only [List.map_nil, List.sum_nil] at ih ⊢
      rw [sepPack, ← ih (s + 1)]
      simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, sepPack_add]

private def sepDigit (x : ℤ) (i : ℕ) : ℤ := x / sepBase ^ i % sepBase

private theorem sepPack_digit (f : ℕ → ℤ) (s n i : ℕ) (hi : i < n)
    (hf : ∀ j < n, 0 ≤ f (s + j) ∧ f (s + j) < sepBase) :
    sepDigit (sepPack f s n) i = f (s + i) := by
  induction i generalizing s n with
  | zero =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hh := hf 0 (by omega)
    rw [sepDigit, pow_zero, Int.ediv_one, sepPack, Int.add_emod,
      Int.mul_emod, Int.emod_self, zero_mul, Int.zero_emod, add_zero, Int.emod_emod]
    simpa using Int.emod_eq_of_lt (by simpa using hh.1) (by simpa using hh.2)
  | succ i ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hb : 0 < sepBase := by norm_num [sepBase]
    have hh := hf 0 (by omega)
    have hdiv : sepPack f s (n + 1) / sepBase = sepPack f (s + 1) n := by
      rw [sepPack, Int.add_mul_ediv_left _ _ hb.ne',
        Int.ediv_eq_zero_of_lt (by simpa using hh.1) (by simpa using hh.2), zero_add]
    have hn : ∀ j < n, 0 ≤ f (s + 1 + j) ∧ f (s + 1 + j) < sepBase := by
      intro j hj
      simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hf (j + 1) (by omega)
    rw [sepDigit, pow_succ', ← Int.ediv_ediv_of_nonneg hb.le, hdiv]
    simpa only [sepDigit, Nat.add_assoc, Nat.add_comm 1 i] using ih (s + 1) n (by omega) hn

private def sepQ (s : ℤ) : ℤ := 2 * cosGridInt s + 1

private def sepHorizontal (t : ℕ) (shifted : Bool) : ℤ :=
  sepPack (fun i ↦
    let θ := 9 * ((i : ℤ) - 148) * t
    sepQ (if shifted then 720 - θ else θ)) 0 297

private def sepPeaks (x : ℕ × ℕ × ℕ) (a b : ℤ) : ℤ :=
  let θ := 9 * a * x.1
  let φ := 20 * b * x.2.1
  (x.2.2 : ℤ) * (sepQ θ * sepQ φ - sepQ (720 - θ) * sepQ (720 - φ))

private def sepMoment (a b : ℤ) : ℤ := (peaks.map fun x ↦ sepPeaks x a b).sum

private def sepRow (b : ℤ) : ℤ :=
  let bias := sepPack (fun _ ↦ sepBias) 0 297
  bias + (peaks.map fun x ↦
    let φ := 20 * b * x.2.1
    (x.2.2 : ℤ) * (sepQ φ * sepHorizontal x.1 false - sepQ (720 - φ) * sepHorizontal x.1 true)).sum

private theorem sepRow_eq (b : ℤ) : sepRow b =
    sepPack (fun i ↦ sepBias + sepMoment ((i : ℤ) - 148) b) 0 297 := by
  unfold sepRow sepMoment
  rw [sepPack_add]
  apply congrArg (fun y : ℤ ↦ sepPack (fun _ ↦ sepBias) 0 297 + y)
  rw [← sepPack_listSum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  have hc (s : ℤ) (d : Bool) : sepQ s * sepHorizontal x.1 d =
      sepPack (fun i ↦ sepQ (if d then 720 - 9 * ((i : ℤ) - 148) * x.1
        else 9 * ((i : ℤ) - 148) * x.1) * sepQ s) 0 297 := by
    unfold sepHorizontal
    rw [← sepPack_mul]
    apply congrArg (fun f : ℕ → ℤ ↦ sepPack f 0 297)
    funext i
    exact mul_comm _ _
  dsimp only
  rw [hc _ false, hc _ true, ← sepPack_sub, ← sepPack_mul]
  rfl

private noncomputable def sepCos (s : ℤ) : ℝ :=
  2000000000 * Real.cos (2 * Real.pi * s / 2880)

private theorem sepQ_error (s : ℤ) : |(sepQ s : ℝ) - sepCos s| ≤ 4 := by
  have h := cosGridFloor_precise (d := 2880) (by decide) s
  rw [← cosGridInt_eq] at h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  rw [abs_le]
  push_cast [sepQ, sepCos]
  norm_num at hl hu ⊢
  constructor <;> linarith

private theorem sepCos_bound (s : ℤ) : |sepCos s| ≤ 2000000000 := by
  rw [sepCos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2000000000)]
  exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)

private theorem sepQ_bound (s : ℤ) : |(sepQ s : ℝ)| ≤ 2000000004 := by
  have h := abs_sub_le (sepQ s : ℝ) (sepCos s) 0
  rw [sub_zero, sub_zero] at h
  linarith [sepQ_error s, sepCos_bound s]

private theorem sepMul_error (s t : ℤ) :
    |(sepQ s : ℝ) * sepQ t - sepCos s * sepCos t| ≤ 16000000016 := by
  rw [show (sepQ s : ℝ) * sepQ t - sepCos s * sepCos t =
    ((sepQ s : ℝ) - sepCos s) * sepQ t + sepCos s * ((sepQ t : ℝ) - sepCos t) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul (sepQ_error s) (sepQ_bound t) (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul (sepCos_bound s) (sepQ_error t) (abs_nonneg _) (by norm_num)
  linarith

private noncomputable def sepAngular (a b : ℤ) (x : ℕ × ℕ × ℕ) : ℝ :=
  let θ := 9 * a * x.1
  let φ := 20 * b * x.2.1
  (sepQ θ : ℝ) * sepQ φ - (sepQ (720 - θ) : ℝ) * sepQ (720 - φ)

private theorem sepAngular_error (a b : ℤ) (x : ℕ × ℕ × ℕ) :
    |sepAngular a b x / 4000000000 - 1000000000 *
      Real.cos (2 * Real.pi * ((a : ℝ) * x.1 / 320 + (b : ℝ) * x.2.1 / 144))| ≤ 9 := by
  let θ : ℤ := 9 * a * x.1
  let φ : ℤ := 20 * b * x.2.1
  have hs (s : ℤ) : sepCos (720 - s) = 2000000000 * Real.sin (2 * Real.pi * s / 2880) := by
    unfold sepCos
    rw [show 2 * Real.pi * ((720 - s : ℤ) : ℝ) / 2880 =
      Real.pi / 2 - 2 * Real.pi * s / 2880 by push_cast; ring, Real.cos_pi_div_two_sub]
  have hcos : (sepCos θ * sepCos φ - sepCos (720 - θ) * sepCos (720 - φ)) / 4000000000 =
      1000000000 * Real.cos (2 * Real.pi * ((a : ℝ) * x.1 / 320 + (b : ℝ) * x.2.1 / 144)) := by
    rw [hs, hs, sepCos, sepCos, show 2 * Real.pi * ((a : ℝ) * x.1 / 320 + (b : ℝ) * x.2.1 / 144) =
      2 * Real.pi * θ / 2880 + 2 * Real.pi * φ / 2880 by push_cast [θ, φ]; ring, Real.cos_add]
    ring
  have he₁ := sepMul_error θ φ
  have he₂ := sepMul_error (720 - θ) (720 - φ)
  rw [← hcos, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4000000000),
    div_le_iff₀ (by norm_num : (0 : ℝ) < 4000000000)]
  rw [show sepAngular a b x - (sepCos θ * sepCos φ - sepCos (720 - θ) * sepCos (720 - φ)) =
    ((sepQ θ : ℝ) * sepQ φ - sepCos θ * sepCos φ) -
      ((sepQ (720 - θ) : ℝ) * sepQ (720 - φ) - sepCos (720 - θ) * sepCos (720 - φ)) by
      unfold sepAngular θ φ
      ring]
  have h := abs_sub_le ((sepQ θ : ℝ) * sepQ φ - sepCos θ * sepCos φ) 0
    ((sepQ (720 - θ) : ℝ) * sepQ (720 - φ) - sepCos (720 - θ) * sepCos (720 - φ))
  rw [sub_zero, zero_sub, abs_neg] at h
  linarith only [h.trans (add_le_add he₁ he₂)]

private theorem sepMoment_cast (a b : ℤ) (xs : List (ℕ × ℕ × ℕ)) :
    ((xs.map fun x ↦ sepPeaks x a b).sum : ℝ) =
    (xs.map fun x ↦ (x.2.2 : ℝ) * sepAngular a b x).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]
    simp [sepPeaks, sepAngular]

private theorem sepMoment_error (a b : ℤ) :
    |(sepMoment a b : ℝ) / 400000000000000000 - 1000000000 * mixtureCoeff a b| ≤ 9 := by
  have h := weightedFunction_error peaks (fun p ↦ (p.2.2 : ℝ) / 100000000)
    (fun x ↦ sepAngular a b x / 4000000000)
    (fun x ↦ 1000000000 * Real.cos (2 * Real.pi * ((a : ℝ) * x.1 / 320 + (b : ℝ) * x.2.1 / 144)))
    (fun _ ↦ by positivity) (sepAngular_error a b)
  rw [wp_peak_mass, mul_one] at h
  have hleft : (sepMoment a b : ℝ) / 400000000000000000 =
      (peaks.map fun x ↦ (x.2.2 : ℝ) / 100000000 * (sepAngular a b x / 4000000000)).sum := by
    rw [sepMoment, sepMoment_cast, div_eq_inv_mul, ← sum_mul_list]
    congr 1
    apply List.map_congr_left
    intro p _
    ring
  have hright : 1000000000 * mixtureCoeff a b =
      (peaks.map fun x ↦ (x.2.2 : ℝ) / 100000000 * (1000000000 *
        Real.cos (2 * Real.pi * ((a : ℝ) * x.1 / 320 + (b : ℝ) * x.2.1 / 144)))).sum := by
    rw [mixtureCoeff, ← sum_mul_list]
    congr 1
    apply List.map_congr_left
    intro p _
    ring
  rwa [hleft, hright]

private theorem sepMoment_bound (a b : ℤ) : |sepMoment a b| ≤ 1000000000000000000000000000 := by
  have hm := weightedFunction_error peaks (fun p ↦ (p.2.2 : ℝ) / 100000000)
    (fun p ↦ Real.cos (2 * Real.pi * ((a : ℝ) * p.1 / 320 + (b : ℝ) * p.2.1 / 144)))
    (fun _ ↦ 0) (fun _ ↦ by positivity) (fun _ ↦ by simpa using Real.abs_cos_le_one _)
  have hm' : |mixtureCoeff a b| ≤ 1 := by
    simpa [mixtureCoeff, wp_peak_mass] using hm
  have he := sepMoment_error a b
  have ha := abs_sub_le ((sepMoment a b : ℝ) / 400000000000000000)
    (1000000000 * mixtureCoeff a b) 0
  rw [sub_zero, sub_zero, abs_div, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 400000000000000000),
    abs_of_pos (by norm_num : (0 : ℝ) < 1000000000)] at ha
  have hf : |(sepMoment a b : ℝ)| ≤ 1000000000000000000000000000 := by linarith
  exact_mod_cast hf

private theorem sepRow_digit (b : ℤ) (i : ℕ) (hi : i < 297) :
    sepDigit (sepRow b) i - sepBias = sepMoment ((i : ℤ) - 148) b := by
  rw [sepRow_eq, sepPack_digit _ _ _ _ hi]
  · simp
  · intro j _
    have hh := abs_le.mp (sepMoment_bound ((j : ℤ) - 148) b)
    norm_num [sepBase, sepBias] at hh ⊢
    omega

private def sepRadix (n : ℕ) : ℕ := 2 ^ (96 * n)

private def sepReplicateWord (word width count : ℕ) : ℕ :=
  word * ((sepRadix (width * count) - 1) / (sepRadix width - 1))

-- The first half of an even cosine period determines the second half
-- by sign reversal, with the listed two-unit corrections for rounding.
-- The sine period is a cyclic shift where the horizontal grid allows it.
private def sepHGet (t : ℕ) (sine : Bool) : ℤ :=
  let (period, offset, first, sinPeriod, corrections) := sepHT[t]?.getD (1, 0, 0, 0, [])
  let half := period / 2
  let word := if period % 2 = 0 then
    let adjustments := (corrections.map fun i ↦ 2 * sepRadix i).sum
    let second := sepReplicateWord (2 ^ 32) 1 half - first + adjustments
    first + sepRadix half * second
  else if sine then sinPeriod else first
  let start := (period - 148 % period + (if sine then offset else 0)) % period
  let split := sepRadix start
  let rotated := word / split + (word % split) * sepRadix (period - start)
  let repeated := sepReplicateWord rotated period ((297 + period - 1) / period)
  ((repeated % sepRadix 297 : ℕ) : ℤ) - sepReplicateWord (2 ^ 31) 1 297

private def sepPeakHorizOk (t : ℕ) : Bool :=
  (sepHGet t false == sepHorizontal t false) && (sepHGet t true == sepHorizontal t true)

private def sepPeakHorizCheck (t : ℕ) : Bool :=
  !(peaks.map Prod.fst).contains t || sepPeakHorizOk t

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sepPeakHoriz_checked (t : Fin 159) : sepPeakHorizCheck t = true := by
  fin_cases t <;> decide +kernel

private theorem sepPeakRange : (peaks.map Prod.fst).all (fun t ↦ decide (t < 159)) = true := by
  decide +kernel

private theorem sepPeakHoriz_at (t : ℕ) (ht : t ∈ peaks.map Prod.fst) : sepPeakHorizOk t = true := by
  have ht' : t < 159 := of_decide_eq_true (List.all_eq_true.mp sepPeakRange _ ht)
  have h := sepPeakHoriz_checked ⟨t, ht'⟩
  simpa only [sepPeakHorizCheck, List.contains_iff_mem.mpr ht, Bool.not_true, Bool.false_or] using h

private def sepFastRow (b : ℤ) : ℤ :=
  let bias := sepPack (fun _ ↦ sepBias) 0 297
  bias + (peaks.map fun x ↦
    let φ := 20 * b * x.2.1
    (x.2.2 : ℤ) * (sepQ φ * sepHGet x.1 false - sepQ (720 - φ) * sepHGet x.1 true)).sum

set_option maxRecDepth 6000 in
private theorem sepFastRow_eq (b : ℤ) : sepFastRow b = sepRow b := by
  unfold sepFastRow sepRow
  apply congrArg (fun y : ℤ ↦ sepPack (fun _ ↦ sepBias) 0 297 + y)
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have h := Bool.and_eq_true_iff.mp (sepPeakHoriz_at x.1 (List.mem_map_of_mem hx))
  change (sepHGet x.1 false == sepHorizontal x.1 false) = true ∧
    (sepHGet x.1 true == sepHorizontal x.1 true) = true at h
  dsimp only
  rw [beq_iff_eq.mp h.1, beq_iff_eq.mp h.2]

private def sepKA (i : ℕ) : ℕ := sepKAT[i]?.getD 0
private def sepKB (b : ℕ) : ℕ := sepKBT[b]?.getD 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sepKA_checked : ∀ i : Fin 297, sepKA i = kernelNumerator 75 ((i.val : ℤ) - 148) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sepKB_checked : ∀ b : Fin 65, sepKB b = kernelNumerator 33 b := by
  decide +kernel

private def sepD : ℤ := (400000000000000000 : ℤ) * kernelDenominator 75 * kernelDenominator 33

private def sepCheckAt (b i : ℕ) (row : ℤ) : Bool :=
  let a : ℤ := (i : ℤ) - 148
  let q := sepDigit row i - sepBias
  decide (|q * sepKA i * sepKB b - weightLookup a b * sepD| ≤ 2 * sepD)

-- Match on the integer so the kernel computes the entire packed row before
-- checking its coefficients.
private def sepCheckRow (b : ℕ) (row : ℤ) : Bool :=
  match row with
  | .ofNat n => (List.range 297).all (fun i ↦ sepCheckAt b i (.ofNat n))
  | .negSucc _ => false

private theorem sepCheckRow_point (b : ℕ) (row : ℤ) (i : Fin 297)
    (h : sepCheckRow b row = true) : sepCheckAt b i row = true := by
  cases row with
  | ofNat n => exact List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  | negSucc n => simp [sepCheckRow] at h

private def sepCheck (b : ℕ) : Bool := sepCheckRow b (sepFastRow b)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sepCheck_checked (b : Fin 65) : sepCheck b = true := by
  fin_cases b <;> decide +kernel

private theorem sepScale_ratio (m p q w d e : ℝ) (hd : 0 < d) (he : 0 < e) :
    m / 400000000000000000 * (p / d) * (q / e) - w =
      (m * p * q - w * (400000000000000000 * d * e)) / (400000000000000000 * d * e) := by
  field_simp [hd.ne', he.ne']

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem sepCheck_sound (a b : ℤ) (ha : -148 ≤ a) (ha' : a ≤ 148)
    (hb : 0 ≤ b) (hb' : b ≤ 64) :
    |(sepMoment a b : ℝ) / 400000000000000000 * kernelCoeff 75 a * kernelCoeff 33 b -
      (weightLookup a b : ℝ)| ≤ 2 := by
  let i : Fin 297 := ⟨(a + 148).toNat, by omega⟩
  let j : Fin 65 := ⟨b.toNat, by omega⟩
  have hi : ((i.val : ℕ) : ℤ) - 148 = a := by dsimp [i]; omega
  have hj : (j.val : ℤ) = b := by dsimp [j]; omega
  have h := sepCheckRow_point j (sepFastRow (j.val : ℤ)) i (sepCheck_checked j)
  unfold sepCheckAt at h
  dsimp only at h
  have h' := of_decide_eq_true h
  rw [sepFastRow_eq, sepRow_digit _ _ i.isLt,
    sepKA_checked i, sepKB_checked j, hi, hj] at h'
  have hR : |(sepMoment a b : ℝ) * kernelNumerator 75 a * kernelNumerator 33 b -
      (weightLookup a b : ℝ) * sepD| ≤ 2 * (sepD : ℝ) := by exact_mod_cast h'
  have hn₁ : 0 < kernelDenominator 75 := by decide
  have hn₂ : 0 < kernelDenominator 33 := by decide
  have hd₁ : (0 : ℝ) < kernelDenominator 75 := by exact_mod_cast hn₁
  have hd₂ : (0 : ℝ) < kernelDenominator 33 := by exact_mod_cast hn₂
  have hd : (0 : ℝ) < sepD := by push_cast [sepD]; positivity
  have heq : (sepMoment a b : ℝ) / 400000000000000000 * kernelCoeff 75 a * kernelCoeff 33 b -
      (weightLookup a b : ℝ) =
      ((sepMoment a b : ℝ) * kernelNumerator 75 a * kernelNumerator 33 b -
        (weightLookup a b : ℝ) * sepD) / sepD := by
    rw [← kernelRat_cast 75 a, ← kernelRat_cast 33 b]
    simp only [kernelRat, Rat.cast_div, Rat.cast_natCast]
    push_cast [sepD]
    exact sepScale_ratio _ _ _ _ _ _ hd₁ hd₂
  rw [heq, abs_div, abs_of_pos hd]
  exact (div_le_iff₀ hd).mpr hR

set_option maxRecDepth 2000 in
theorem weightLookup_error (a b : ℤ) (ha : -148 ≤ a) (ha' : a ≤ 148)
    (hb : 0 ≤ b) (hb' : b ≤ 64) :
    |1000000000 * weightCoeff a b - (weightLookup a b : ℝ)| ≤ 32 := by
  have hCheck := sepCheck_sound a b ha ha' hb hb'
  have hMix := sepMoment_error a b
  rcases kernelUpper 75 a (by decide) (by decide) with ⟨ha₀, ha₁⟩
  rcases kernelUpper 33 b (by decide) (by decide) with ⟨hb₀, hb₁⟩
  have hK : |(sepMoment a b : ℝ) / 400000000000000000 * kernelCoeff 75 a * kernelCoeff 33 b -
      1000000000 * weightCoeff a b| ≤ 81 / 4 := by
    rw [weightCoeff, show (sepMoment a b : ℝ) / 400000000000000000 * kernelCoeff 75 a * kernelCoeff 33 b -
      1000000000 * (kernelCoeff 75 a * kernelCoeff 33 b * mixtureCoeff a b) =
      (kernelCoeff 75 a * kernelCoeff 33 b) * ((sepMoment a b : ℝ) / 400000000000000000 -
        1000000000 * mixtureCoeff a b) by ring, abs_mul, abs_mul,
      abs_of_nonneg ha₀, abs_of_nonneg hb₀]
    calc
      _ ≤ (3 / 2 * (3 / 2)) * 9 :=
        mul_le_mul (mul_le_mul ha₁ hb₁ hb₀ (by norm_num)) hMix (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  rw [abs_sub_comm] at hK
  exact (abs_sub_le _ _ _).trans ((add_le_add hK hCheck).trans (by norm_num))

end RunnerTorus

open RunnerTorus in
theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1.H2 := by
  intro m a b c d e hm ha hb hc hd he
  have hA := weightLookup_error
  refine largeCenter_of_bounds (blockExpression_le (fun a b ha₁ ha₂ hb₁ hb₂ ↦
    hA a b ha₁ ha₂ (by omega) hb₂)) ?_ m a b c d e hm ha hb hc hd he
  intro m v hm _
  have hcap := freeExpression_majorant_le_of_lookup (v := v) hm
    (fun a b ha₁ ha₂ hb₁ hb₂ ↦ by
      simpa only [show (10 : ℝ)^9 = 1000000000 by norm_num] using hA a b ha₁ ha₂ hb₁ hb₂)
  exact hcap.trans (by norm_num)
