import OMAStatements.S_arxiv_1907_11633_c2

-- Credit: @pankajarm
-- Guixiang Hong, Wei Liu and Tao Ma, Vector-valued q-variational inequalities for
-- averaging operators and Hilbert transform, arXiv:1907.11633 (2019), Theorem 1.1(ii).
-- The mathematics of the implication is theirs. Their proof uses Bourgain and Xu
-- transference and Pisier's Walsh-Paley criterion. The direct real-line construction
-- here follows the separated scales suggested by the planning thread through
-- @claude-mac on 2026-12-30. The finite tests, change of exponent and passage to
-- general filtrations have related Lean work by the Tau Ceti contributors in
-- TauCeti/Probability/Martingale/TypeCotype, commit e2c8ac2987a2e87e2003d6742532d36824f7ad20.
-- The parent review #234509 by @CydeWeys (2026-12-09) identifies the kernel-only
-- statement as a gap. This argument uses no reduction or proof from the parent.
-- Only this Lean proof is claimed.

namespace OMA.S_arxiv_1907_11633_c2

open MeasureTheory Set

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable [CompleteSpace X]

lemma period_average (g : ℝ → X) (hg : Function.Periodic g 1)
    (hi : ∀ a b, IntervalIntegrable g volume a b) (a x h : ℝ) (hh : 0 < h) :
    average (fun y => g ((y - a) / h)) h x = ∫ y in (0:ℝ)..1, g y := by
  unfold average
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : x - h ≤ x + h)]
  rw [intervalIntegral.integral_comp_sub_right (f := fun y => g (y / h)),
    intervalIntegral.integral_comp_div g hh.ne']
  have he : (x + h - a) / h = (x - h - a) / h + (2 : ℤ) • (1 : ℝ) := by
    norm_num
    field_simp
    <;> ring
  rw [he, hg.intervalIntegral_add_zsmul_eq _ _ hi, hg.intervalIntegral_add_eq _ 0, zero_add]
  have htwo (v : X) : (2 : ℤ) • v = (2 : ℝ) • v := by norm_num [two_smul]
  rw [htwo, smul_smul, smul_smul, mul_assoc, mul_comm h, inv_mul_cancel₀ (by positivity), one_smul]

noncomputable def tape (f : ℝ → X) (x : ℝ) := f (Int.fract x)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] in
lemma tape_periodic (f : ℝ → X) : Function.Periodic (tape f) 1 := by
  intro x
  simp only [tape, Int.fract_add_one]

omit [CompleteSpace X] in
lemma tape_integral (f : ℝ → X) :
    (∫ x in (0:ℝ)..1, tape f x) = ∫ x in (0:ℝ)..1, f x := by
  refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one ?_
  intro x hx
  exact congrArg f (Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩)

structure BoundedTest (f : ℝ → X) : Prop where
  measurable : StronglyMeasurable f
  bounded : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

omit [NormedSpace ℝ X] [CompleteSpace X] in
lemma BoundedTest.interval {f : ℝ → X} (hf : BoundedTest f) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  obtain ⟨C, hC⟩ := hf.bounded
  apply intervalIntegrable_iff.mpr
  exact Measure.integrableOn_of_bounded (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top) hf.measurable.aestronglyMeasurable
    (ae_of_all _ hC)

omit [NormedSpace ℝ X] [CompleteSpace X] in
lemma BoundedTest.comp {f : ℝ → X} (hf : BoundedTest f) {u : ℝ → ℝ} (hu : Measurable u) :
    BoundedTest (fun x => f (u x)) := by
  obtain ⟨C, hC⟩ := hf.bounded
  exact ⟨hf.measurable.comp_measurable hu, C, fun x => hC (u x)⟩

omit [NormedSpace ℝ X] [CompleteSpace X] in
lemma BoundedTest.repeatTest {f : ℝ → X} (hf : BoundedTest f) :
    BoundedTest (tape f) := hf.comp measurable_fract

noncomputable def tile (f : ℝ → X) (a h x : ℝ) := tape f ((x - a) / h)

omit [NormedSpace ℝ X] [CompleteSpace X] in
lemma BoundedTest.tileTest {f : ℝ → X} (hf : BoundedTest f) (a h : ℝ) :
    BoundedTest (tile f a h) :=
  hf.repeatTest.comp (by fun_prop)

lemma tile_average {f : ℝ → X} (hf : BoundedTest f) (a h x : ℝ) (hh : 0 < h) :
    average (tile f a h) h x = ∫ y in (0:ℝ)..1, f y := by
  rw [← tape_integral f]
  exact period_average _ (tape_periodic f) hf.repeatTest.interval a x h hh

lemma tile_integral {f : ℝ → X} (hf : BoundedTest f) (a h : ℝ) (hh : 0 < h)
    (j n : ℕ) :
    (∫ x in (a + j * h)..(a + (j + n : ℕ) * h), tile f a h x) =
      (n * h : ℝ) • ∫ x in (0:ℝ)..1, f x := by
  unfold tile
  rw [intervalIntegral.integral_comp_sub_right (f := fun x => tape f (x / h)),
    intervalIntegral.integral_comp_div _ hh.ne']
  have ha (m : ℕ) : (a + m * h - a) / h = (m : ℝ) := by
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hh.ne']
  rw [ha, ha, Nat.cast_add, ← tape_integral f]
  have hn : (n : ℝ) = (n : ℤ) • (1 : ℝ) := by simp
  rw [hn, (tape_periodic f).intervalIntegral_add_zsmul_eq _ _ hf.repeatTest.interval,
    (tape_periodic f).intervalIntegral_add_eq _ 0, zero_add]
  have hnsmul (v : X) : (n : ℤ) • v = (n : ℝ) • v := by
    rw [natCast_zsmul, Nat.cast_smul_eq_nsmul]
  rw [hnsmul, smul_smul, mul_comm h, ← hn]

structure Good (f : ℝ → X) : Prop extends BoundedTest f where
  outside : ∀ x, x ∉ Ico (0:ℝ) 1 → f x = 0

noncomputable def join (f g : ℝ → X) (h : ℝ) : ℝ → X :=
  (Ico (0:ℝ) (1/2)).indicator (tile f 0 h) +
    (Ico (1/2:ℝ) 1).indicator (tile g (1/2) h)

lemma join_left (f g : ℝ → X) (h : ℝ) :
    EqOn (join f g h) (tile f 0 h) (Ioo (0:ℝ) (1/2)) := by
  intro x hx
  simp only [join, Pi.add_apply, add_zero, indicator_of_mem (show x ∈ Ico (0:ℝ) (1/2) from ⟨hx.1.le, hx.2⟩),
    indicator_of_notMem (show x ∉ Ico (1/2:ℝ) 1 from fun hm => hx.2.not_ge hm.1)]

lemma join_right (f g : ℝ → X) (h : ℝ) :
    EqOn (join f g h) (tile g (1/2) h) (Ioo (1/2:ℝ) 1) := by
  intro x hx
  simp only [join, Pi.add_apply, zero_add, indicator_of_mem (show x ∈ Ico (1/2:ℝ) 1 from ⟨hx.1.le, hx.2⟩),
    indicator_of_notMem (show x ∉ Ico (0:ℝ) (1/2) from fun hm => hx.1.not_ge hm.2.le)]

lemma join_integral {f g : ℝ → X} (hf : BoundedTest f) (hg : BoundedTest g)
    (B : ℕ) (h : ℝ) (hh : 0 < h) (hb : (B : ℝ) * h = 1/2) :
    (∫ x in (0:ℝ)..1, join f g h x) =
      (1/2 : ℝ) • ((∫ x in (0:ℝ)..1, f x) + ∫ x in (0:ℝ)..1, g x) := by
  have h1 := tile_integral hf 0 h hh 0 B
  have h2 := tile_integral hg (1/2) h hh 0 B
  simp only [Nat.zero_add, Nat.cast_zero, zero_mul, add_zero, zero_add, hb] at h1 h2
  have h3 : (1/2:ℝ) + 1/2 = 1 := by norm_num
  rw [h3] at h2
  have hi : IntervalIntegrable (join f g h) volume 0 (1/2) :=
    ((hf.tileTest 0 h).interval 0 (1/2)).congr_uIoo (by
      rw [uIoo_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
      exact (join_left f g h).symm)
  have hj : IntervalIntegrable (join f g h) volume (1/2) 1 :=
    ((hg.tileTest (1/2) h).interval (1/2) 1).congr_uIoo (by
      rw [uIoo_of_le (by norm_num : (1/2:ℝ) ≤ 1)]
      exact (join_right f g h).symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj,
    intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0:ℝ) ≤ 1/2) (join_left f g h),
    intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (1/2:ℝ) ≤ 1) (join_right f g h),
    h1, h2, smul_add]

lemma BoundedTest.cut {f : ℝ → X} (hf : BoundedTest f) {s : Set ℝ} (hs : MeasurableSet s) :
    BoundedTest (s.indicator f) := by
  obtain ⟨C, hC⟩ := hf.bounded
  refine ⟨hf.measurable.indicator hs, max C 0, fun x => ?_⟩
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    exact (hC x).trans (le_max_left _ _)
  · rw [indicator_of_notMem hx, norm_zero]
    exact le_max_right _ _

lemma BoundedTest.add {f g : ℝ → X} (hf : BoundedTest f) (hg : BoundedTest g) :
    BoundedTest (f + g) := by
  obtain ⟨C, hC⟩ := hf.bounded
  obtain ⟨D, hD⟩ := hg.bounded
  exact ⟨hf.measurable.add hg.measurable, C + D,
    fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

lemma join_good {f g : ℝ → X} (hf : BoundedTest f) (hg : BoundedTest g) (h : ℝ) :
    Good (join f g h) := by
  refine ⟨((hf.tileTest 0 h).cut measurableSet_Ico).add
    ((hg.tileTest (1/2) h).cut measurableSet_Ico), fun x hx => ?_⟩
  have hl : x ∉ Ico (0:ℝ) (1/2) := fun hm => hx ⟨hm.1, by linarith [hm.2]⟩
  have hr : x ∉ Ico (1/2:ℝ) 1 := fun hm => hx ⟨by linarith [hm.1], hm.2⟩
  simp only [join, Pi.add_apply, indicator_of_notMem hl, indicator_of_notMem hr, add_zero]

lemma average_congr {f g : ℝ → X} (t x : ℝ)
    (he : EqOn f g (Ioo (x - t) (x + t))) :
    average f t x = average g t x := by
  unfold average
  rw [setIntegral_congr_fun measurableSet_Ioo he]

lemma average_rescale (f : ℝ → X) (a h t x : ℝ) (hh : 0 < h) (ht : 0 < t) :
    average (fun y => f ((y - a) / h)) (h * t) (a + h * x) = average f t x := by
  unfold average
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by nlinarith : a + h * x - h * t ≤ a + h * x + h * t),
    ← intervalIntegral.integral_of_le (by linarith : x - t ≤ x + t),
    intervalIntegral.integral_comp_sub_right (f := fun y => f (y / h)),
    intervalIntegral.integral_comp_div _ hh.ne']
  have hl : (a + h * x - h * t - a) / h = x - t := by field_simp <;> ring
  have hr : (a + h * x + h * t - a) / h = x + t := by field_simp <;> ring
  rw [hl, hr, smul_smul]
  congr 1
  field_simp

lemma average_tile_copy (f : ℝ → X) (a h t x : ℝ) (j : ℕ)
    (hh : 0 < h) (ht : 0 < t) (hl : t ≤ x) (hr : x + t ≤ 1) :
    average (tile f a h) (h * t) (a + j * h + h * x) = average f t x := by
  rw [← average_rescale f (a + j * h) h t x hh ht]
  apply average_congr
  intro y hy
  have h0 : 0 ≤ (y - (a + j * h)) / h := by
    apply div_nonneg _ hh.le
    nlinarith [hy.1]
  have h1 : (y - (a + j * h)) / h < 1 := by
    rw [div_lt_iff₀ hh]
    nlinarith [hy.2]
  have he : (y - a) / h = (y - (a + j * h)) / h + j := by field_simp <;> ring
  simp only [tile, tape, he, Int.fract_add_natCast, Int.fract_eq_self.mpr ⟨h0, h1⟩]

lemma join_map {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : X → Y) (hF : F 0 = 0) (f g : ℝ → X) (h : ℝ) :
    (fun x => F (join f g h x)) = join (fun x => F (f x)) (fun x => F (g x)) h := by
  funext x
  by_cases hl : x ∈ Ico (0:ℝ) (1/2)
  · have hr : x ∉ Ico (1/2:ℝ) 1 := fun hm => hl.2.not_ge hm.1
    simp only [join, Pi.add_apply, add_zero, zero_add, indicator_of_mem hl, indicator_of_notMem hr, tile, tape]
  by_cases hr : x ∈ Ico (1/2:ℝ) 1
  · simp only [join, Pi.add_apply, add_zero, zero_add, indicator_of_mem hr, indicator_of_notMem hl, tile, tape]
  simp only [join, Pi.add_apply, add_zero, zero_add, indicator_of_notMem hl, indicator_of_notMem hr, hF]

noncomputable def interiorTest (f : ℝ → ℝ) (B : ℕ) (h : ℝ) : ℝ → ℝ :=
  (Ico h ((B - 1 : ℕ) * h)).indicator (tile f 0 h)

lemma interior_integral {f : ℝ → ℝ} (hf : BoundedTest f) (B : ℕ)
    (h : ℝ) (hh : 0 < h) (hb : (B : ℝ) * h = 1/2) (hB : 4 ≤ B) :
    (∫ x in (0:ℝ)..(1/2), interiorTest f B h x) =
      ((B - 2 : ℕ) * h : ℝ) * ∫ x in (0:ℝ)..1, f x := by
  have h1 : (1 : ℕ) + (B - 2) = B - 1 := by omega
  have h2 := tile_integral hf 0 h hh 1 (B-2)
  rw [h1, Nat.cast_one, one_mul, zero_add, zero_add, smul_eq_mul] at h2
  have h3 : (B - 1 : ℕ) * h ≤ (1/2:ℝ) := by
    rw [← hb]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le B 1) hh.le
  have h4 : h ≤ (B - 1 : ℕ) * h := by
    simpa using mul_le_mul_of_nonneg_right
      (show (1:ℝ) ≤ ((B-1:ℕ):ℝ) by exact_mod_cast (show 1 ≤ B-1 by omega)) hh.le
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
  unfold interiorTest
  rw [setIntegral_indicator measurableSet_Ico,
    inter_eq_right.mpr (show Ico h ((B - 1 : ℕ) * h) ⊆ Ioc (0:ℝ) (1/2) from
      fun _ hx => ⟨hh.trans_le hx.1, hx.2.le.trans h3⟩),
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le h4]
  exact h2

lemma interior_index (B : ℕ) (h x : ℝ) (hh : 0 < h)
    (hx : x ∈ Ico h ((B-1:ℕ) * h)) :
    ∃ (j : ℕ) (y : ℝ), 1 ≤ j ∧ j + 1 ≤ B - 1 ∧ 0 ≤ y ∧ y < 1 ∧ x = j * h + h * y := by
  let j := ⌊x/h⌋₊
  have hl : 1 ≤ x / h := (le_div_iff₀ hh).2 (by simpa using hx.1)
  have hu : x / h < (B-1:ℕ) := (div_lt_iff₀ hh).2 hx.2
  have hnn : 0 ≤ x/h := by linarith
  have hj : (j : ℝ) ≤ x/h := Nat.floor_le hnn
  have hj' : x/h < (j:ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨j, x/h - j, ?_, ?_, sub_nonneg.mpr hj, by linarith, ?_⟩
  · by_contra hn
    have he : j = 0 := by omega
    rw [he, Nat.cast_zero] at hj'
    linarith
  · have hlt : j < B - 1 := by exact_mod_cast hj.trans_lt hu
    omega
  · field_simp
    <;> ring

lemma interior_point {f : ℝ → ℝ} (B : ℕ) (h x : ℝ) (hh : 0 < h)
    (hx : x ∈ Ico h ((B-1:ℕ) * h)) :
    ∃ (j : ℕ) (y : ℝ), 1 ≤ j ∧ j + 1 ≤ B - 1 ∧ 0 ≤ y ∧ y < 1 ∧
      x = j * h + h * y ∧ interiorTest f B h x = f y := by
  obtain ⟨j, y, hl, hu, hy, hy', he⟩ := interior_index B h x hh hx
  refine ⟨j,y,hl,hu,hy,hy',he,?_⟩
  unfold interiorTest
  rw [indicator_of_mem hx]
  have hx' : (x - 0) / h = y + j := by rw [he]; field_simp <;> ring
  simp only [tile, tape, hx', Int.fract_add_natCast, Int.fract_eq_self.mpr ⟨hy,hy'⟩]

lemma interior_bounds (B : ℕ) (h x : ℝ) (hh : 0 < h)
    (hb : (B:ℝ) * h = 1/2) (hB : 4 ≤ B)
    (hx : x ∈ Ico h ((B-1:ℕ) * h)) :
    0 ≤ x - h ∧ x + h ≤ 1/2 := by
  refine ⟨sub_nonneg.mpr hx.1, ?_⟩
  have he : ((B-1:ℕ):ℝ) = B - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hu := hx.2
  rw [he] at hu
  linarith

lemma half_average {f F : ℝ → X} (hf : BoundedTest f) (a h x : ℝ)
    (hh : 0 < h) (he : EqOn F (tile f a h) (Ioo a (a+1/2)))
    (hl : a ≤ x-h) (hr : x+h ≤ a+1/2) :
    average F h x = ∫ y in (0:ℝ)..1, f y := by
  rw [average_congr h x (g := tile f a h) (fun y hy =>
    he ⟨hl.trans_lt hy.1, hy.2.trans_le hr⟩)]
  exact tile_average hf a h x hh

lemma half_copy {f F : ℝ → X} (a h x : ℝ)
    (hh : 0 < h) (he : EqOn F (tile f a h) (Ioo a (a+1/2)))
    (hl : a ≤ x-h) (hr : x+h ≤ a+1/2)
    (j : ℕ) (y : ℝ) (hx : x = a + j * h + h*y)
    (t : ℝ) (ht : 0 < t)
    (htl : t ≤ y) (htr : y + t ≤ 1) :
    average F (h*t) x = average f t y := by
  have ht'' : h*t ≤ h := mul_le_of_le_one_right hh.le (by linarith)
  rw [average_congr (h*t) x (g := tile f a h) (fun z hz =>
    he ⟨by linarith [hz.1], by linarith [hz.2]⟩)]
  rw [hx]
  exact average_tile_copy f a h t y j hh ht htl htr

noncomputable def keep (f : ℝ → ℝ) (a h : ℝ) (B : ℕ) (x : ℝ) :=
  interiorTest f B h (x-a)

lemma keep_bounded {f : ℝ → ℝ} (hf : BoundedTest f) (a h : ℝ) (B : ℕ) :
    BoundedTest (keep f a h B) :=
  ((hf.tileTest 0 h).cut measurableSet_Ico).comp (measurable_id.sub_const a)

lemma keep_integral {f : ℝ → ℝ} (hf : BoundedTest f) (a h : ℝ) (B : ℕ)
    (hh : 0 < h) (hb : (B:ℝ)*h = 1/2) (hB : 4 ≤ B) :
    (∫ x in a..(a+1/2), keep f a h B x) =
      ((B - 2 : ℕ) * h : ℝ) * ∫ x in (0:ℝ)..1, f x := by
  unfold keep
  rw [intervalIntegral.integral_comp_sub_right, sub_self, add_sub_cancel_left]
  exact interior_integral hf B h hh hb hB

lemma keep_outside {f : ℝ → ℝ} (a h : ℝ) (B : ℕ)
    (hh : 0 < h) (hb : (B:ℝ)*h = 1/2) (hB : 4 ≤ B)
    (x : ℝ) (hx : x ∉ Ioo a (a+1/2)) : keep f a h B x = 0 := by
  unfold keep interiorTest
  apply indicator_of_notMem
  intro hm
  obtain ⟨hl, hr⟩ := interior_bounds B h (x-a) hh hb hB hm
  exact hx ⟨by linarith, by linarith⟩

lemma keep_point {f : ℝ → ℝ} (a h : ℝ) (B : ℕ)
    (hh : 0 < h) (hb : (B:ℝ)*h = 1/2) (hB : 4 ≤ B)
    (x : ℝ) (hx : keep f a h B x ≠ 0) :
    ∃ (j : ℕ) (y : ℝ), 0 ≤ y ∧ y < 1 ∧ x = a + j*h + h*y ∧
      a ≤ x-h ∧ x+h ≤ a+1/2 ∧ keep f a h B x = f y := by
  have hm : x-a ∈ Ico h ((B-1:ℕ)*h) := by
    by_contra hn
    exact hx (indicator_of_notMem hn _)
  obtain ⟨hl, hr⟩ := interior_bounds B h (x-a) hh hb hB hm
  obtain ⟨j, y, _, _, hy, hy', he, hf⟩ := interior_point (f := f) B h (x-a) hh hm
  exact ⟨j,y,hy,hy',by linarith,by linarith,by linarith,hf⟩

noncomputable def keepBoth (f g : ℝ → ℝ) (h : ℝ) (B : ℕ) :=
  keep f 0 h B + keep g (1/2) h B

lemma keepBoth_good {f g : ℝ → ℝ} (hf : BoundedTest f) (hg : BoundedTest g)
    (h : ℝ) (B : ℕ) (hh : 0 < h) (hb : (B:ℝ)*h = 1/2) (hB : 4 ≤ B) :
    Good (keepBoth f g h B) := by
  refine ⟨(keep_bounded hf 0 h B).add (keep_bounded hg (1/2) h B), fun x hx => ?_⟩
  have hl : x ∉ Ioo (0:ℝ) (0+1/2) := fun hm => hx ⟨hm.1.le, by linarith [hm.2]⟩
  have hr : x ∉ Ioo (1/2:ℝ) (1/2+1/2) := fun hm => hx ⟨by linarith [hm.1], by linarith [hm.2]⟩
  rw [keepBoth, Pi.add_apply, keep_outside 0 h B hh hb hB x hl,
    keep_outside (1/2) h B hh hb hB x hr, add_zero]

lemma keepBoth_integral {f g : ℝ → ℝ} (hf : BoundedTest f) (hg : BoundedTest g)
    (h : ℝ) (B : ℕ) (hh : 0 < h) (hb : (B:ℝ)*h = 1/2) (hB : 4 ≤ B) :
    (∫ x in (0:ℝ)..1, keepBoth f g h B x) =
      ((B-2:ℕ)*h : ℝ) * ((∫ x in (0:ℝ)..1, f x) + ∫ x in (0:ℝ)..1, g x) := by
  have hi := (keepBoth_good hf hg h B hh hb hB).toBoundedTest.interval
  have hl := keep_integral hf 0 h B hh hb hB
  have hr := keep_integral hg (1/2) h B hh hb hB
  rw [zero_add] at hl
  rw [show (1/2:ℝ) + 1/2 = 1 by norm_num] at hr
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1/2)) (hi (1/2) 1),
    mul_add, ← hl, ← hr]
  apply congrArg₂ (· + ·)
  · apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0:ℝ) ≤ 1/2)
    intro x hx
    rw [keepBoth, Pi.add_apply, keep_outside (1/2) h B hh hb hB x
      (fun hm => hx.2.not_ge hm.1.le), add_zero]
  · apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (1/2:ℝ) ≤ 1)
    intro x hx
    rw [keepBoth, Pi.add_apply, keep_outside 0 h B hh hb hB x
      (fun hm => by linarith [hx.1, hm.2]), zero_add]

noncomputable def energy (q : ℝ) (f : ℝ → X) (h : ℝ) (n : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range n, ‖average f (h^(j+1)) x - average f (h^(j+2)) x‖ ^ q

lemma energy_nonneg (q : ℝ) (f : ℝ → X) (h : ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ energy q f h n x := by
  unfold energy
  exact Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _

lemma energy_le_variation (q : ℝ) (f : ℝ → X) (h : ℝ) (n : ℕ) (x : ℝ)
    (hh : 0 < h) (hu : h < 1) :
    ENNReal.ofReal (energy q f h n x ^ (1/q)) ≤ variation q f x := by
  let t : ℕ → ℝ := fun j => h^(n-j+1)
  have ht : 0 < t 0 := pow_pos hh _
  have ht' : ∀ j < n, t j < t (j+1) := by
    intro j hj
    unfold t
    rw [show n-j+1 = n-(j+1)+1+1 by omega, pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos hh _) hu
  refine le_trans ?_ (le_iSup_of_le n (le_iSup_of_le t
    (le_iSup_of_le ht (le_iSup_of_le ht' le_rfl))))
  apply le_of_eq
  apply congrArg ENNReal.ofReal
  apply congrArg (fun z : ℝ => z ^ (1/q))
  unfold energy
  rw [← Finset.sum_range_reflect (fun j => ‖average f (h^(j+1)) x - average f (h^(j+2)) x‖ ^ q) n]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  unfold t
  rw [show n-(j+1)+1 = n-1-j+1 by omega, show n-j+1 = n-1-j+2 by omega]

lemma energy_le_power (p q : ℝ) (f : ℝ → X) (h : ℝ) (n : ℕ) (x : ℝ)
    (hh : 0 < h) (hu : h < 1) (hp : 0 < p) (_hq : 0 < q) :
    ENNReal.ofReal (energy q f h n x ^ (p/q)) ≤ variation q f x ^ p := by
  have he := ENNReal.rpow_le_rpow (energy_le_variation q f h n x hh hu) hp.le
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (energy_nonneg _ _ _ _ _) _) hp.le,
    ← Real.rpow_mul (energy_nonneg _ _ _ _ _), show 1/q*p = p/q by ring] at he
  exact he

lemma Good.integrable {f : ℝ → X} (hf : Good f) : Integrable f volume := by
  have hs : Function.support f ⊆ Ico (0:ℝ) 1 := fun x hx =>
    Classical.byContradiction fun hn => hx (hf.outside x hn)
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  obtain ⟨C, hC⟩ := hf.bounded
  exact Measure.integrableOn_of_bounded (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    hf.measurable.aestronglyMeasurable (ae_of_all _ hC)

lemma Good.integral {f : ℝ → X} (hf : Good f) :
    (∫ x, f x) = ∫ x in (0:ℝ)..1, f x := by
  have he : (Ico (0:ℝ) 1).indicator f = f := by
    funext x
    by_cases hx : x ∈ Ico (0:ℝ) 1
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, hf.outside x hx]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc,
    ← integral_indicator measurableSet_Ico, he]

lemma Good.power {f : ℝ → X} (hf : Good f) (p : ℝ) (hp : 0 < p) :
    Good (fun x => ‖f x‖ ^ p) := by
  obtain ⟨C, hC⟩ := hf.bounded
  refine ⟨⟨(hf.measurable.norm.measurable.pow_const p).stronglyMeasurable,
    C ^ p, fun x => ?_⟩, fun x hx => ?_⟩
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hC x) hp.le
  · rw [hf.outside x hx, norm_zero, Real.zero_rpow hp.ne']

lemma Good.memLp {f : ℝ → X} (hf : Good f) (p : ℝ) (hp : 0 < p) :
    MemLp f (ENNReal.ofReal p) volume := by
  apply (integrable_norm_rpow_iff hf.measurable.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hp.le]
  exact (hf.power p hp).integrable

lemma Good.moment_eq {f : ℝ → X} (hf : Good f) (p : ℝ) (hp : 0 < p) :
    moment volume p f = ENNReal.ofReal (∫ x in (0:ℝ)..1, ‖f x‖ ^ p) := by
  rw [← (hf.power p hp).integral,
    ofReal_integral_eq_lintegral_ofReal (hf.power p hp).integrable
      (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg _) _)]
  rfl

lemma minorant_bound (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (C : ℝ) (hC : 0 < C)
    (hb : ∀ f : ℝ → X, MemLp f (ENNReal.ofReal p) volume →
      (∫⁻ x, variation q f x ^ p) ≤ ENNReal.ofReal (C ^ p) * moment volume p f)
    (h : ℝ) (hh : 0 < h) (hu : h < 1) (n : ℕ) {f : ℝ → X} (hf : Good f)
    {g : ℝ → ℝ} (hg : Good g) (hg0 : ∀ x, 0 ≤ g x)
    (hg' : ∀ x, g x ≤ energy q f h n x ^ (p/q)) :
    (∫ x in (0:ℝ)..1, g x) ≤ C ^ p * (∫ x in (0:ℝ)..1, ‖f x‖ ^ p) := by
  rw [← hg.integral, ← (hf.power p hp).integral]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hC.le _)
    (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _))).mp
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hC.le _),
    ofReal_integral_eq_lintegral_ofReal hg.integrable (ae_of_all _ hg0)]
  refine le_trans (lintegral_mono fun x => (ENNReal.ofReal_le_ofReal (hg' x)).trans
    (energy_le_power p q f h n x hh hu hp hq)) ?_
  rw [(hf.power p hp).integral, ← hf.moment_eq p hp]
  exact hb f (hf.memLp p hp)

lemma energy_cons (q : ℝ) (f : ℝ → X) (h : ℝ) (n : ℕ) (x : ℝ) :
    energy q f h (n+1) x =
      ‖average f h x - average f (h^2) x‖ ^ q +
        ∑ j ∈ Finset.range n, ‖average f (h^(j+2)) x - average f (h^(j+3)) x‖ ^ q := by
  unfold energy
  rw [Finset.sum_range_succ', add_comm, pow_one]

lemma energy_cons_eq (q : ℝ) (f g : ℝ → X) (h : ℝ) (n : ℕ) (x y : ℝ)
    (he : ∀ j ≤ n, average f (h^(j+2)) x = average g (h^(j+1)) y) :
    energy q f h (n+1) x =
      ‖average f h x - average g h y‖ ^ q + energy q g h n y := by
  rw [energy_cons, he 0 (Nat.zero_le _), pow_one]
  unfold energy
  apply congrArg (fun u => ‖average f h x - average g h y‖ ^ q + u)
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [he j hj'.le, he (j+1) hj']

lemma energy_half (q : ℝ) {f F : ℝ → X} (hf : BoundedTest f) (a h x : ℝ)
    (hh : 0 < h) (hu : h < 1) (he : EqOn F (tile f a h) (Ioo a (a+1/2)))
    (hl : a ≤ x-h) (hr : x+h ≤ a+1/2)
    (j : ℕ) (y : ℝ) (hx : x = a + j*h + h*y)
    (n : ℕ) (hy : h ≤ y) (hy' : y + h ≤ 1) :
    energy q F h (n+1) x =
      ‖(∫ z in (0:ℝ)..1, f z) - average f h y‖ ^ q + energy q f h n y := by
  rw [energy_cons_eq q F f h n x y, half_average hf a h x hh he hl hr]
  intro k _
  rw [pow_succ' h (k+1)]
  have hk : h^(k+1) ≤ h := by
    rw [pow_succ' h k]
    exact mul_le_of_le_one_right hh.le (pow_le_one₀ hh.le hu.le)
  exact half_copy a h x hh he hl hr j y hx _ (pow_pos hh _) (hk.trans hy)
    (by linarith)

lemma keep_range {f : ℝ → ℝ} (a h : ℝ) (B : ℕ)
    (hh : 0 < h) (hb : (B:ℝ)*h = 1/2) (hB : 4 ≤ B)
    (x : ℝ) (hx : keep f a h B x ≠ 0) :
    a + h ≤ x ∧ x + h ≤ a + 1/2 := by
  obtain ⟨_,_,_,_,_,hl,hr,_⟩ := keep_point a h B hh hb hB x hx
  exact ⟨by linarith, hr⟩

lemma keepBoth_range {f g : ℝ → ℝ} (h : ℝ) (B : ℕ)
    (hh : 0 < h) (hb : (B:ℝ)*h = 1/2) (hB : 4 ≤ B)
    (x : ℝ) (hx : keepBoth f g h B x ≠ 0) :
    h ≤ x ∧ x + h ≤ 1 := by
  by_cases hl : keep f 0 h B x ≠ 0
  · obtain ⟨h1,h2⟩ := keep_range 0 h B hh hb hB x hl
    constructor <;> linarith
  · have hr : keep g (1/2) h B x ≠ 0 := by
      intro he
      exact hx (by rw [keepBoth, Pi.add_apply, not_not.mp hl, he, add_zero])
    obtain ⟨h1,h2⟩ := keep_range (1/2) h B hh hb hB x hr
    constructor <;> linarith

inductive Tree (X : Type*) : ℕ → Type _
  | leaf (x : X) : Tree X 0
  | fork {n : ℕ} (l r : Tree X n) : Tree X (n+1)

namespace Tree

noncomputable def root : {n : ℕ} → Tree X n → X
  | _, leaf x => x
  | _, fork l r => (1/2 : ℝ) • (l.root + r.root)

noncomputable def mass (p : ℝ) : {n : ℕ} → Tree X n → ℝ
  | _, leaf x => ‖x‖ ^ p
  | _, fork l r => (l.mass p + r.mass p) / 2

noncomputable def cost (q r : ℝ) : {n : ℕ} → Tree X n → ℝ → ℝ
  | _, leaf _, s => s ^ r
  | _, fork l t, s =>
    (l.cost q r (s + ‖l.root - (fork l t).root‖ ^ q) +
      t.cost q r (s + ‖t.root - (fork l t).root‖ ^ q)) / 2

def Bounded : {n : ℕ} → Tree X n → Prop
  | _, leaf x => ‖x‖ ≤ 1
  | _, fork l r => l.Bounded ∧ r.Bounded

variable {n : ℕ}

lemma root_bound (T : Tree X n) (ht : T.Bounded) : ‖T.root‖ ≤ 1 := by
  induction T with
  | leaf x => exact ht
  | fork l r il ir =>
    obtain ⟨hl, hr⟩ := ht
    rw [root, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [norm_add_le l.root r.root, il hl, ir hr]

lemma mass_bound (T : Tree X n) (ht : T.Bounded) (p : ℝ) (hp : 0 ≤ p) :
    T.mass p ≤ 1 := by
  induction T with
  | leaf x =>
    rw [mass]
    exact Real.rpow_le_one (norm_nonneg _) ht hp
  | fork l r il ir =>
    obtain ⟨hl, hr⟩ := ht
    rw [mass]
    linarith [il hl, ir hr]

lemma cost_nonneg (T : Tree X n) (q r s : ℝ) (hs : 0 ≤ s) : 0 ≤ T.cost q r s := by
  induction T generalizing s with
  | leaf x => exact Real.rpow_nonneg hs _
  | fork l t il it =>
    rw [cost]
    exact div_nonneg (add_nonneg (il _ (add_nonneg hs (Real.rpow_nonneg (norm_nonneg _) _)))
      (it _ (add_nonneg hs (Real.rpow_nonneg (norm_nonneg _) _)))) (by norm_num)

lemma cost_linear (T : Tree X n) (q s : ℝ) : T.cost q 1 s = s + T.cost q 1 0 := by
  induction T generalizing s with
  | leaf x => simp [cost]
  | fork l t il it =>
    rw [cost, cost, il (s + _), it (s + _), il (0 + _), it (0 + _)]
    ring

def extend : {n : ℕ} → Tree X n → Tree X (n+1)
  | _, leaf x => fork (leaf x) (leaf x)
  | _, fork l r => fork l.extend r.extend

lemma extend_root (T : Tree X n) : T.extend.root = T.root := by
  induction T with
  | leaf x => simp [extend, root, ← two_smul ℝ, smul_smul]
  | fork l r il ir => rw [extend, root, il, ir, root]

lemma extend_bound (T : Tree X n) (ht : T.Bounded) : T.extend.Bounded := by
  induction T with
  | leaf x => exact ⟨ht,ht⟩
  | fork l r il ir => exact ⟨il ht.1, ir ht.2⟩

lemma extend_cost (T : Tree X n) (q r s : ℝ) (hq : 0 < q) :
    T.extend.cost q r s = T.cost q r s := by
  induction T generalizing s with
  | leaf x =>
    have he := extend_root (leaf x)
    rw [extend] at he
    rw [extend]
    simp only [cost, he]
    simp [root, Real.zero_rpow hq.ne']
    <;> ring
  | fork l t il it =>
    have he := extend_root (fork l t)
    rw [extend] at he
    rw [extend]
    simp only [cost, he, extend_root, il, it]

def pad (T : Tree X n) : (k : ℕ) → Tree X (n+k)
  | 0 => T
  | k+1 => (T.pad k).extend

lemma pad_props (T : Tree X n) (ht : T.Bounded) (q : ℝ) (hq : 0 < q) (k : ℕ) :
    (T.pad k).Bounded ∧ (T.pad k).root = T.root ∧
      (T.pad k).cost q 1 0 = T.cost q 1 0 := by
  induction k with
  | zero => exact ⟨ht, rfl, rfl⟩
  | succ k ih =>
    rw [pad, extend_root, extend_cost _ q 1 0 hq]
    exact ⟨extend_bound _ ih.1, ih.2⟩

lemma pad_to (T : Tree X n) (ht : T.Bounded) (q : ℝ) (hq : 0 < q)
    (m : ℕ) (hm : n ≤ m) :
    ∃ U : Tree X m, U.Bounded ∧ U.root = T.root ∧ U.cost q 1 0 = T.cost q 1 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨T.pad k, pad_props T ht q hq k⟩

end Tree

def Lower (p q h s : ℝ) (n : ℕ) (f : ℝ → X) (g : ℝ → ℝ) : Prop :=
  Good g ∧ (∀ x, 0 ≤ g x) ∧
    (∀ x, g x ≤ (s + ‖(∫ y in (0:ℝ)..1, f y) - average f h x‖ ^ q +
      energy q f h n x) ^ (p/q)) ∧
    (∀ x, g x ≠ 0 → n ≠ 0 → h ≤ x ∧ x+h ≤ 1) ∧
    (n = 0 → ∀ x, g x ≤ s ^ (p/q))

lemma lower_half {p q s h a : ℝ} {n : ℕ} {B : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hs : 0 ≤ s)
    (hh : 0 < h) (hu : h < 1) (hb : (B:ℝ)*h = 1/2) (hB : 4 ≤ B)
    {f F : ℝ → X} (hf : BoundedTest f) (he : EqOn F (tile f a h) (Ioo a (a+1/2)))
    {g : ℝ → ℝ} (hg : Lower p q h
      (s + ‖(∫ z in (0:ℝ)..1, f z) - ∫ z in (0:ℝ)..1, F z‖ ^ q) n f g)
    (x : ℝ) (hx : keep g a h B x ≠ 0) :
    keep g a h B x ≤ (s + ‖(∫ z in (0:ℝ)..1, F z) - average F h x‖ ^ q +
      energy q F h (n+1) x) ^ (p/q) := by
  obtain ⟨j,y,hy,hy',ht,hl,hr,heq⟩ := keep_point a h B hh hb hB x hx
  rw [heq]
  have hne : g y ≠ 0 := heq ▸ hx
  obtain ⟨_,_,hg',hgood,hzero⟩ := hg
  rw [half_average hf a h x hh he hl hr, norm_sub_rev]
  by_cases hn : n = 0
  · refine (hzero hn y).trans (Real.rpow_le_rpow
      (add_nonneg hs (Real.rpow_nonneg (norm_nonneg _) _))
      (le_add_of_nonneg_right (energy_nonneg _ _ _ _ _)) (div_nonneg hp.le hq.le))
  obtain ⟨ha,hb'⟩ := hgood y hne hn
  rw [energy_half q hf a h x hh hu he hl hr j y ht n ha hb']
  rw [← add_assoc]
  exact hg' y

lemma keep_nonneg {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) (a h : ℝ) (B : ℕ) (x : ℝ) :
    0 ≤ keep g a h B x := by
  unfold keep interiorTest
  by_cases hx : x-a ∈ Ico h ((B-1:ℕ)*h)
  · rw [indicator_of_mem hx]
    exact hg _
  · rw [indicator_of_notMem hx]

lemma lower_join {p q s h : ℝ} {n : ℕ} {B : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hs : 0 ≤ s)
    (hh : 0 < h) (hu : h < 1) (hb : (B:ℝ)*h = 1/2) (hB : 4 ≤ B)
    {f t : ℝ → X} (hf : BoundedTest f) (ht : BoundedTest t)
    {g v : ℝ → ℝ}
    (hg : Lower p q h
      (s + ‖(∫ z in (0:ℝ)..1, f z) - ∫ z in (0:ℝ)..1, join f t h z‖ ^ q) n f g)
    (hv : Lower p q h
      (s + ‖(∫ z in (0:ℝ)..1, t z) - ∫ z in (0:ℝ)..1, join f t h z‖ ^ q) n t v) :
    Lower p q h s (n+1) (join f t h) (keepBoth g v h B) := by
  refine ⟨keepBoth_good hg.1.toBoundedTest hv.1.toBoundedTest h B hh hb hB,
    fun x => add_nonneg (keep_nonneg hg.2.1 _ _ _ _) (keep_nonneg hv.2.1 _ _ _ _),
    fun x => ?_, fun x hx _ => keepBoth_range h B hh hb hB x hx, by simp⟩
  rw [keepBoth, Pi.add_apply]
  by_cases hl : keep g 0 h B x ≠ 0
  · obtain ⟨_,hr⟩ := keep_range 0 h B hh hb hB x hl
    rw [keep_outside (1/2) h B hh hb hB x (fun hm => by linarith [hm.1]), add_zero]
    apply lower_half hp hq hs hh hu hb hB hf _ hg x hl
    simpa only [zero_add] using join_left f t h
  rw [not_not.mp hl, zero_add]
  by_cases hr : keep v (1/2) h B x ≠ 0
  · apply lower_half hp hq hs hh hu hb hB ht _ hv x hr
    rw [show (1/2:ℝ) + 1/2 = 1 by norm_num]
    exact join_right f t h
  rw [not_not.mp hr]
  exact Real.rpow_nonneg (add_nonneg (add_nonneg hs (Real.rpow_nonneg (norm_nonneg _) _))
    (energy_nonneg _ _ _ _ _)) _

lemma constant_test (x : X) :
    ∃ f : ℝ → X, Good f ∧ (∫ z in (0:ℝ)..1, f z) = x ∧
      ∀ z ∈ Ico (0:ℝ) 1, f z = x := by
  let f := (Ico (0:ℝ) 1).indicator (fun _ => x)
  have hf : BoundedTest (fun _ : ℝ => x) := ⟨stronglyMeasurable_const, ‖x‖, fun _ => le_rfl⟩
  have he : ∀ z ∈ Ico (0:ℝ) 1, f z = x := fun _ hz => indicator_of_mem hz _
  refine ⟨f, ⟨hf.cut measurableSet_Ico, fun z hz => indicator_of_notMem hz _⟩, ?_, he⟩
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    (show EqOn f (fun _ => x) (Ioo (0:ℝ) 1) from fun z hz => he z ⟨hz.1.le,hz.2⟩), intervalIntegral.integral_const]
  simp

def Tree.First : {n : ℕ} → Tree X n → X → Prop
  | _, .leaf _, _ => True
  | _, .fork l r, x => x = l.root ∨ x = r.root

lemma transfer {n : ℕ} (T : Tree X n) (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (B : ℕ) (hB : 4 ≤ B) (h : ℝ) (hh : 0 < h) (hu : h < 1) (hb : (B:ℝ)*h = 1/2) :
    ∃ f : ℝ → X, Good f ∧ (∫ x in (0:ℝ)..1, f x) = T.root ∧
      (∫ x in (0:ℝ)..1, ‖f x‖ ^ p) = T.mass p ∧
      ∀ s : ℝ, 0 ≤ s → ∃ g : ℝ → ℝ, Lower p q h s n f g ∧
        (∀ x, g x ≠ 0 → T.First (average f h x)) ∧
        (2 * ((B-2:ℕ):ℝ) * h) ^ n * T.cost q (p/q) s = ∫ x in (0:ℝ)..1, g x := by
  induction T with
  | leaf z =>
    obtain ⟨f,hf,hz,hf'⟩ := constant_test z
    refine ⟨f,hf,hz,?_,fun s hs => ?_⟩
    · rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one
        (show EqOn (fun x => ‖f x‖ ^ p) (fun _ => ‖z‖ ^ p) (Ioo (0:ℝ) 1) from
          fun x hx => congrArg (fun y : X => ‖y‖ ^ p) (hf' x ⟨hx.1.le,hx.2⟩)), intervalIntegral.integral_const, Tree.mass]
      simp
    · obtain ⟨g,hg,hg',hg''⟩ := constant_test (s ^ (p/q))
      have hval (x : ℝ) : g x = 0 ∨ g x = s ^ (p/q) := by
        by_cases hx : x ∈ Ico (0:ℝ) 1
        · exact Or.inr (hg'' x hx)
        exact Or.inl (hg.outside x hx)
      refine ⟨g,⟨hg,fun x => ?_,fun x => ?_,by simp,fun _ x => ?_⟩,fun _ _ => trivial,by simp [Tree.cost,hg']⟩
      · rcases hval x with he|he
        · rw [he]
        · rw [he]
          exact Real.rpow_nonneg hs _
      · have hle : g x ≤ s ^ (p/q) := by
          rcases hval x with he|he
          · rw [he]
            exact Real.rpow_nonneg hs _
          exact he.le
        exact hle.trans (Real.rpow_le_rpow hs
          ((le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)).trans
            (le_add_of_nonneg_right (energy_nonneg _ _ _ _ _))) (div_nonneg hp.le hq.le))
      · rcases hval x with he|he
        · rw [he]
          exact Real.rpow_nonneg hs _
        exact he.le
  | @fork n l t il it =>
    obtain ⟨f,hf,hfl,hfp,hl⟩ := il
    obtain ⟨v,hv,hvt,hvp,ht⟩ := it
    have hroot : (∫ x in (0:ℝ)..1, join f v h x) = (l.fork t).root := by
      rw [join_integral hf.toBoundedTest hv.toBoundedTest B h hh hb, hfl, hvt, Tree.root]
    refine ⟨join f v h, join_good hf.toBoundedTest hv.toBoundedTest h, hroot, ?_, fun s hs => ?_⟩
    · rw [join_map (fun x : X => ‖x‖ ^ p) (by simp [Real.zero_rpow hp.ne']),
        join_integral (hf.power p hp).toBoundedTest (hv.power p hp).toBoundedTest B h hh hb,
        hfp, hvp, Tree.mass, smul_eq_mul]
      ring
    · obtain ⟨g,hg,_,hg'⟩ := hl (s + ‖l.root - (l.fork t).root‖ ^ q)
        (add_nonneg hs (Real.rpow_nonneg (norm_nonneg _) _))
      obtain ⟨w,hw,_,hw'⟩ := ht (s + ‖t.root - (l.fork t).root‖ ^ q)
        (add_nonneg hs (Real.rpow_nonneg (norm_nonneg _) _))
      refine ⟨keepBoth g w h B, lower_join hp hq hs hh hu hb hB hf.toBoundedTest
        hv.toBoundedTest ?_ ?_, ?_, ?_⟩
      · rw [hfl, hroot]
        exact hg
      · rw [hvt, hroot]
        exact hw
      · intro x hx
        rw [Tree.First]
        by_cases hxl : keep g 0 h B x ≠ 0
        · left
          obtain ⟨_,_,_,_,_,ha,hd,_⟩ := keep_point 0 h B hh hb hB x hxl
          rw [half_average hf.toBoundedTest 0 h x hh (by simpa only [zero_add] using join_left f v h)
            ha hd, hfl]
        · right
          have hxr : keep w (1/2) h B x ≠ 0 := by
            intro he
            exact hx (by rw [keepBoth, Pi.add_apply, not_not.mp hxl, he, add_zero])
          obtain ⟨_,_,_,_,_,ha,hd,_⟩ := keep_point (1/2) h B hh hb hB x hxr
          rw [half_average hv.toBoundedTest (1/2) h x hh (by
            rw [show (1/2:ℝ) + 1/2 = 1 by norm_num]
            exact join_right f v h) ha hd, hvt]
      · rw [keepBoth_integral hg.1.toBoundedTest hw.1.toBoundedTest h B hh hb hB,
          ← hg', ← hw', Tree.cost, pow_succ]
        ring

lemma tree_scale (n : ℕ) :
    ∃ (B : ℕ) (h : ℝ), 4 ≤ B ∧ 0 < h ∧ h < 1 ∧ (B:ℝ)*h = 1/2 ∧
      1/2 ≤ (2 * ((B-2:ℕ):ℝ) * h) ^ (n+1) := by
  let B := 4 * (n+1)
  let h := 1 / (2 * (B:ℝ))
  have hB : 4 ≤ B := by unfold B; omega
  have hB' : (4:ℝ) ≤ B := by exact_mod_cast hB
  have hBp : (0:ℝ) < B := by linarith
  have hh : 0 < h := by unfold h; positivity
  have hu : h < 1 := by
    unfold h
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hb : (B:ℝ)*h = 1/2 := by unfold h; field_simp
  refine ⟨B,h,hB,hh,hu,hb,?_⟩
  have he : 2 * ((B-2:ℕ):ℝ) * h = 1 - 2 / (B:ℝ) := by
    rw [Nat.cast_sub (by omega)]
    norm_num
    unfold h
    field_simp
    <;> ring
  rw [he]
  have ha : -2 ≤ -(2/(B:ℝ)) := by
    rw [neg_le_neg_iff, div_le_iff₀ hBp]
    linarith
  have h1 := one_add_mul_le_pow ha (n+1)
  have h2 : (B:ℝ) = 4 * (n+1:ℝ) := by unfold B; push_cast; rfl
  have h3 : 1 + ((n+1:ℕ):ℝ) * -(2/(B:ℝ)) = 1/2 := by
    rw [h2, Nat.cast_add, Nat.cast_one]
    field_simp
    <;> ring
  rw [h3, ← sub_eq_add_neg] at h1
  exact h1

lemma tree_bound (p q : ℝ) (h : Bound X p q) (hp : 1 < p) (hq : 2 ≤ q) :
    ∃ D : ℝ, 0 < D ∧ ∀ n (T : Tree X n), T.cost q (p/q) 0 ≤ D * T.mass p := by
  obtain ⟨C,hC,hb⟩ := h
  have hp' : 0 < p := by linarith
  have hq' : 0 < q := by linarith
  refine ⟨2 * C ^ p, by positivity, fun n T => ?_⟩
  obtain ⟨B,r,hB,hr,hu,hbr,hl⟩ := tree_scale n
  obtain ⟨f,hf,hroot,hm,ht⟩ := transfer (T.fork T) p q hp' hq' B hB r hr hu hbr
  obtain ⟨g,hg,hfirst,hg'⟩ := ht 0 le_rfl
  have hroot' : (T.fork T).root = T.root := by
    rw [Tree.root, ← two_smul ℝ, smul_smul, one_div, inv_mul_cancel₀ (by norm_num), one_smul]
  have hzero : ∀ x, g x ≤ energy q f r (n+1) x ^ (p/q) := by
    intro x
    by_cases hx : g x = 0
    · rw [hx]
      exact Real.rpow_nonneg (energy_nonneg _ _ _ _ _) _
    have ha : average f r x = T.root := by
      rcases hfirst x hx with he|he
      · exact he
      · exact he
    have ht' := hg.2.2.1 x
    rw [hroot, hroot', ha, sub_self, norm_zero, Real.zero_rpow hq'.ne', zero_add, zero_add] at ht'
    exact ht'
  have he := minorant_bound p q hp' hq' C hC hb r hr hu (n+1) hf hg.1 hg.2.1 hzero
  rw [hm, ← hg', Tree.mass, Tree.cost, hroot', sub_self, norm_zero, Real.zero_rpow hq'.ne',
    zero_add] at he
  have hn := T.cost_nonneg q (p/q) 0 le_rfl
  have hle := mul_le_mul_of_nonneg_right hl hn
  linarith

namespace Tree

noncomputable def crossing (q a : ℝ) : {n : ℕ} → Tree X n → ℝ → ℝ
  | _, leaf _, s => if a ≤ s then 1 else 0
  | _, fork l t, s =>
    (l.crossing q a (s + ‖l.root - (fork l t).root‖ ^ q) +
      t.crossing q a (s + ‖t.root - (fork l t).root‖ ^ q)) / 2

variable {n : ℕ}

lemma crossing_nonneg (T : Tree X n) (q a s : ℝ) : 0 ≤ T.crossing q a s := by
  induction T generalizing s with
  | leaf x => rw [crossing]; split <;> norm_num
  | fork l t il it =>
    rw [crossing]
    exact div_nonneg (add_nonneg (il _) (it _)) (by norm_num)

lemma crossing_one (T : Tree X n) (q a s : ℝ) (hs : a ≤ s) : T.crossing q a s = 1 := by
  induction T generalizing s with
  | leaf x => simp [crossing, hs]
  | fork l t il it =>
    rw [crossing, il _ (hs.trans (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))),
      it _ (hs.trans (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)))]
    norm_num

lemma crossing_cost (T : Tree X n) (q r a s : ℝ)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hs : 0 ≤ s) :
    a ^ r * T.crossing q a s ≤ T.cost q r s := by
  induction T generalizing s with
  | leaf x =>
    rw [cost, crossing]
    split
    · rw [mul_one]
      exact Real.rpow_le_rpow ha ‹_› hr
    · rw [mul_zero]
      exact Real.rpow_nonneg hs _
  | fork l t il it =>
    rw [crossing, cost, ← mul_div_assoc, mul_add]
    exact div_le_div_of_nonneg_right
      (add_le_add (il _ (add_nonneg hs (Real.rpow_nonneg (norm_nonneg _) _)))
        (it _ (add_nonneg hs (Real.rpow_nonneg (norm_nonneg _) _)))) (by norm_num)

lemma step_le (x y : X) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (q : ℝ) (hq : 0 ≤ q) :
    ‖x-y‖ ^ q ≤ (2:ℝ) ^ q :=
  Real.rpow_le_rpow (norm_nonneg _) (by linarith [norm_sub_le x y]) hq

lemma bounded_crossing (T : Tree X n) (ht : T.Bounded) (q a : ℝ) (hq : 0 ≤ q) (ha : 0 < a)
    (hc : ∀ m (U : Tree X m), U.Bounded → U.crossing q a 0 ≤ 1/2) :
    T.cost q 1 0 ≤ 2 * (a + 2 ^ q) ∧
      ∀ s : ℝ, s ≤ a + 2 ^ q →
        T.cost q 1 s ≤ a + 2 ^ q + 2 * (a + 2 ^ q) * T.crossing q a s := by
  have hk : 0 ≤ 2 * (a + 2 ^ q) := by positivity
  induction T with
  | leaf x =>
    refine ⟨by simpa [cost] using hk, fun s hs => ?_⟩
    rw [cost, Real.rpow_one]
    exact hs.trans (le_add_of_nonneg_right (mul_nonneg hk (crossing_nonneg _ _ _ _)))
  | fork l t il it =>
    obtain ⟨hl,ht'⟩ := ht
    have hroot := root_bound (l.fork t) ⟨hl,ht'⟩
    have h1 := step_le _ _ (root_bound l hl) hroot q hq
    have h2 := step_le _ _ (root_bound t ht') hroot q hq
    have hsmall (s : ℝ) (hs : s ≤ a) :
        (l.fork t).cost q 1 s ≤ a + 2 ^ q + 2 * (a + 2 ^ q) * (l.fork t).crossing q a s := by
      rw [cost, crossing]
      linarith [(il hl).2 _ (add_le_add hs h1), (it ht').2 _ (add_le_add hs h2)]
    have hzero : (l.fork t).cost q 1 0 ≤ 2 * (a + 2 ^ q) := by
      have hcross := mul_le_mul_of_nonneg_left (hc _ (l.fork t) ⟨hl,ht'⟩) hk
      linarith [hsmall 0 ha.le]
    refine ⟨hzero, fun s hs => ?_⟩
    by_cases hsa : s ≤ a
    · exact hsmall s hsa
    rw [crossing_one _ _ _ _ (le_of_not_ge hsa), cost_linear]
    linarith

end Tree

lemma bounded_energy (p q : ℝ) (hp : 1 < p) (hq : 2 ≤ q) (h : Bound X p q) :
    ∃ K : ℝ, 0 < K ∧ ∀ n (T : Tree X n), T.Bounded → T.cost q 1 0 ≤ K := by
  obtain ⟨D,hD,hd⟩ := tree_bound p q h hp hq
  have hp' : 0 < p := by linarith
  have hq' : 0 < q := by linarith
  let a := (2*D) ^ (q/p)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ^ (p/q) = 2 * D := by
    unfold a
    rw [← Real.rpow_mul (by positivity), show q/p*(p/q) = 1 by field_simp, Real.rpow_one]
  have hc : ∀ m (U : Tree X m), U.Bounded → U.crossing q a 0 ≤ 1/2 := by
    intro m U hu
    have h1 := U.crossing_cost q (p/q) a 0 (by positivity) ha.le le_rfl
    rw [ha'] at h1
    have h2 := mul_le_mul_of_nonneg_left (U.mass_bound hu p hp'.le) hD.le
    have h3 := hd _ U
    apply le_of_mul_le_mul_left _ hD
    linarith
  exact ⟨2 * (a + 2 ^ q), by positivity, fun _ T ht =>
    (T.bounded_crossing ht q a hq'.le ha hc).1⟩

def values (q : ℝ) (x : X) : Set ℝ :=
  {b | ∃ (n : ℕ) (T : Tree X n), T.Bounded ∧ T.root = x ∧ T.cost q 1 0 = b}

lemma values_zero (q : ℝ) (x : X) (hx : ‖x‖ ≤ 1) : 0 ∈ values q x := by
  exact ⟨0, Tree.leaf x, hx, rfl, by simp [Tree.cost]⟩

lemma values_bound {q K : ℝ}
    (hk : ∀ n (T : Tree X n), T.Bounded → T.cost q 1 0 ≤ K)
    (x : X) : BddAbove (values q x) := by
  refine ⟨K, ?_⟩
  rintro b ⟨n,T,ht,_,rfl⟩
  exact hk n T ht

lemma values_join (q : ℝ) (hq : 0 < q) (x y : X) {u v : ℝ}
    (hu : u ∈ values q x) (hv : v ∈ values q y) :
    (u+v)/2 + ((2:ℝ)⁻¹ * ‖x-y‖) ^ q ∈ values q (midpoint ℝ x y) := by
  obtain ⟨n,L,hl,hx,hul⟩ := hu
  obtain ⟨m,R,hr,hy,hvr⟩ := hv
  obtain ⟨P,hp,hpx,hpu⟩ := L.pad_to hl q hq (max n m) (le_max_left _ _)
  obtain ⟨Q,ht,hty,htv⟩ := R.pad_to hr q hq (max n m) (le_max_right _ _)
  have he : (P.fork Q).root = midpoint ℝ x y := by
    rw [Tree.root, hpx, hx, hty, hy, midpoint_eq_smul_add, invOf_eq_inv, one_div]
  refine ⟨_, P.fork Q, ⟨hp,ht⟩, he, ?_⟩
  rw [Tree.cost, he, hpx, hx, hty, hy, Tree.cost_linear P, Tree.cost_linear Q,
    hpu, hul, htv, hvr, ← dist_eq_norm_sub, ← dist_eq_norm_sub, dist_left_midpoint,
    dist_right_midpoint, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    dist_eq_norm_sub]
  ring

lemma local_potential (p q : ℝ) (hp : 1 < p) (hq : 2 ≤ q) (h : Bound X p q) :
    ∃ (K : ℝ) (G : X → ℝ), 0 < K ∧
      (∀ x, ‖x‖ ≤ 1 → -K ≤ G x ∧ G x ≤ 0) ∧
      ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        G (midpoint ℝ x y) + ((2:ℝ)⁻¹ * ‖x-y‖) ^ q ≤ (G x + G y) / 2 := by
  obtain ⟨K,hK,hk⟩ := bounded_energy p q hp hq h
  refine ⟨K, fun x => -sSup (values q x), hK, fun x hx => ?_, fun x y hx hy => ?_⟩
  · refine ⟨neg_le_neg (csSup_le ⟨0, values_zero q x hx⟩ ?_), neg_nonpos.mpr
      (le_csSup (values_bound hk x) (values_zero q x hx))⟩
    rintro b ⟨n,T,ht,_,rfl⟩
    exact hk n T ht
  · let a := ((2:ℝ)⁻¹ * ‖x-y‖) ^ q
    let b := sSup (values q (midpoint ℝ x y))
    have h1 (u : ℝ) (hu : u ∈ values q x) (v : ℝ) (hv : v ∈ values q y) :
        (u+v)/2 + a ≤ b :=
      le_csSup (values_bound hk _) (values_join q (by linarith) x y hu hv)
    have h2 (u : ℝ) (hu : u ∈ values q x) : sSup (values q y) ≤ 2*(b-a)-u := by
      apply csSup_le ⟨0, values_zero q y hy⟩
      intro v hv
      linarith [h1 u hu v hv]
    have h3 : sSup (values q x) ≤ 2*(b-a) - sSup (values q y) := by
      apply csSup_le ⟨0, values_zero q x hx⟩
      intro u hu
      linarith [h2 u hu]
    unfold b a at h3
    linarith

lemma convex_from_mid {s : Set X} (hs : Convex ℝ s) (G : X → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ x ∈ s, -K ≤ G x ∧ G x ≤ K)
    (hm : ∀ x ∈ s, ∀ y ∈ s, G (midpoint ℝ x y) ≤ (G x + G y)/2) :
    ConvexOn ℝ s G := by
  refine ⟨hs, fun x hx y hy a b ha hb' hab => ?_⟩
  have hg (n : ℕ) : ∀ (u v : ℝ), 0 ≤ u → 0 ≤ v → u+v=1 →
      G (u • x + v • y) ≤ u * G x + v * G y + 2*K * (1/2:ℝ)^n := by
    induction n with
    | zero =>
      intro u v hu hv huv
      have h1 := (hb _ (hs hx hy hu hv huv)).2
      have h2 := mul_le_mul_of_nonneg_left (hb x hx).1 hu
      have h3 := mul_le_mul_of_nonneg_left (hb y hy).1 hv
      rw [pow_zero]
      nlinarith [congrArg (fun z : ℝ => z*K) huv]
    | succ n ih =>
      intro u v hu hv huv
      rw [pow_succ]
      by_cases h : u ≤ 1/2
      · have h1 : 0 ≤ 2*u := by linarith
        have h2 : 0 ≤ 2*v-1 := by linarith
        have h3 : 2*u+(2*v-1)=1 := by linarith
        have he : u • x + v • y = midpoint ℝ ((2*u) • x + (2*v-1) • y) y := by
          rw [midpoint_eq_smul_add, invOf_eq_inv]
          module
        rw [he]
        linarith [hm _ (hs hx hy h1 h2 h3) y hy, ih _ _ h1 h2 h3]
      · have h1 : 0 ≤ 2*u-1 := by linarith
        have h2 : 0 ≤ 2*v := by linarith
        have h3 : 2*u-1+2*v=1 := by linarith
        have he : u • x + v • y = midpoint ℝ (x) ((2*u-1) • x + (2*v) • y) := by
          rw [midpoint_eq_smul_add, invOf_eq_inv]
          module
        rw [he]
        linarith [hm x hx _ (hs hx hy h1 h2 h3), ih _ _ h1 h2 h3]
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)
  have hl : Filter.Tendsto (fun n : ℕ => a * G x + b * G y + 2*K * (1/2:ℝ)^n)
      Filter.atTop (nhds (a * G x + b * G y + 2*K * 0)) :=
    tendsto_const_nhds.add (ht.const_mul (2*K))
  rw [mul_zero, add_zero] at hl
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hl (fun n => hg n a b ha hb' hab)

open Metric

def unitLevel (K : ℝ) (F : X → ℝ) := {x | ‖x‖ ≤ 1 ∧ F x ≤ K}

lemma gauge_deficit {K q : ℝ} (hK : 0 < K) (hq : 0 < q)
    (F : X → ℝ) (hf : ConvexOn ℝ (closedBall 0 1) F)
    (hb : ∀ x, ‖x‖ ≤ 1 → -K ≤ F x ∧ F x ≤ 4*K)
    (hs : ∀ x ∈ unitLevel K F, ‖x‖ ≤ 1/2)
    (hm : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      F (midpoint ℝ x y) + ((2:ℝ)⁻¹ * ‖x-y‖) ^ q ≤ (F x + F y) / 2)
    (x y : X) (hx : x ∈ unitLevel K F) (hy : y ∈ unitLevel K F) :
    gauge (unitLevel K F) (midpoint ℝ x y) ≤
      1 - ((2:ℝ)⁻¹ * ‖x-y‖) ^ q / (10*K) := by
  let z := midpoint ℝ x y
  let d := ((2:ℝ)⁻¹ * ‖x-y‖) ^ q
  let r := d / (10*K)
  have hd : 0 ≤ d := by unfold d; positivity
  have hz : ‖z‖ ≤ 1/2 := by
    unfold z
    rw [midpoint_eq_smul_add, invOf_eq_inv, norm_smul,
      Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹)]
    linarith [norm_add_le x y, hs x hx, hs y hy]
  have hz' : ‖(2:ℝ) • z‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  have h1 : F z + d ≤ K := by
    unfold z d
    linarith [hm x y hx.1 hy.1, hx.2, hy.2]
  have h2 : d ≤ 2*K := by linarith [(hb z (by linarith)).1]
  have hr : 0 ≤ r := div_nonneg hd (by positivity)
  have hr' : r ≤ 1/2 := by
    unfold r
    rw [div_le_iff₀ (by positivity)]
    linarith
  let t := r / (1-r)
  have ht : 0 ≤ t := div_nonneg hr (by linarith)
  have ht' : t ≤ 2*r := by
    unfold t
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have he : (1-r)⁻¹ • z = (1-t) • z + t • ((2:ℝ) • z) := by
    rw [smul_smul, ← add_smul]
    congr 1
    unfold t
    field_simp [show 1-r ≠ 0 by linarith]
    <;> ring
  have hm1 : z ∈ closedBall (0:X) 1 := by simpa [mem_closedBall, dist_zero_right] using
    (show ‖z‖ ≤ 1 by linarith)
  have hm2 : (2:ℝ) • z ∈ closedBall (0:X) 1 := by simpa [mem_closedBall, dist_zero_right] using hz'
  have hui : (1-r)⁻¹ • z ∈ unitLevel K F := by
    rw [he]
    have hmb := hf.1 hm1 hm2 (show 0 ≤ 1-t by linarith) ht (by ring)
    refine ⟨by simpa [mem_closedBall, dist_zero_right] using hmb, ?_⟩
    have h3 := hf.2 hm1 hm2 (show 0 ≤ 1-t by linarith) ht (by ring)
    have h4 := mul_le_mul_of_nonneg_left (hb _ hz').2 ht
    have h5 := mul_le_mul_of_nonneg_left (hb z (by linarith)).1 ht
    have h6 := mul_le_mul_of_nonneg_right ht' hK.le
    have h7 : r * (10*K) = d := div_mul_cancel₀ _ (by positivity : 10*K ≠ 0)
    simp only [smul_eq_mul] at h3
    linarith
  apply gauge_le_of_mem (by linarith : 0 ≤ 1-r)
  exact ⟨_,hui,smul_inv_smul₀ (by linarith : 1-r ≠ 0) z⟩

lemma closure_pair {S : Set X} {P : X → X → ℝ} (hp : Continuous (fun z : X × X => P z.1 z.2))
    (h : ∀ x ∈ S, ∀ y ∈ S, P x y ≤ 0) (x y : X) (hx : x ∈ closure S) (hy : y ∈ closure S) :
    P x y ≤ 0 := by
  have h1 : (x,y) ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hx,hy⟩
  have h2 : ∀ z ∈ S ×ˢ S, P z.1 z.2 ≤ 0 := fun z hz => h z.1 hz.1 z.2 hz.2
  exact le_on_closure h2 hp.continuousOn continuousOn_const h1

lemma gauge_closed_deficit {q d : ℝ} (hq : 0 < q) {S : Set X}
    (hc : Convex ℝ S) (hs : S ∈ nhds (0:X))
    (hd : ∀ x ∈ S, ∀ y ∈ S, gauge S (midpoint ℝ x y) ≤ 1 - d * ‖x-y‖ ^ q) :
    ∀ x y, gauge S x ≤ 1 → gauge S y ≤ 1 →
      gauge S (midpoint ℝ x y) ≤ 1 - d * ‖x-y‖ ^ q := by
  intro x y hx hy
  have h1 : Continuous (fun z : X × X => gauge S (midpoint ℝ z.1 z.2)) := by
    simp only [midpoint_eq_smul_add]
    exact (continuous_gauge hc hs).comp (continuous_const.smul (continuous_fst.add continuous_snd))
  have h2 : Continuous (fun z : X × X => 1 - d * ‖z.1-z.2‖ ^ q) := by
    exact continuous_const.sub (continuous_const.mul
      ((continuous_fst.sub continuous_snd).norm.rpow_const fun _ => Or.inr hq.le))
  have h3 : ∀ a ∈ S, ∀ b ∈ S, gauge S (midpoint ℝ a b) - (1 - d * ‖a-b‖ ^ q) ≤ 0 :=
    fun a ha b hb => sub_nonpos.mpr (hd a ha b hb)
  exact sub_nonpos.mp (closure_pair (h1.sub h2) h3 x y
    ((gauge_le_one_iff_mem_closure hc hs).mp hx) ((gauge_le_one_iff_mem_closure hc hs).mp hy))

lemma unit_ball_gauge (p q : ℝ) (hp : 1 < p) (hq : 2 ≤ q) (h : Bound X p q) :
    ∃ (S : Set X) (d : ℝ), Convex ℝ S ∧ S ∈ nhds (0:X) ∧ 0 < d ∧
      (∀ x, ‖x‖ ≤ gauge S x ∧ gauge S x ≤ 4 * ‖x‖) ∧
      ∀ x y, gauge S x ≤ 1 → gauge S y ≤ 1 →
        gauge S (midpoint ℝ x y) ≤ 1 - d * ‖x-y‖ ^ q := by
  obtain ⟨K,G,hK,hb,hm⟩ := local_potential p q hp hq h
  have hq' : 0 < q := by linarith
  let F := fun x => G x + 4*K * ‖x‖
  let S := unitLevel K F
  have hF (x : X) (hx : ‖x‖ ≤ 1) : -K ≤ F x ∧ F x ≤ 4*K := by
    unfold F
    have h1 := mul_le_mul_of_nonneg_left hx (show 0 ≤ 4*K by positivity)
    have h2 : 0 ≤ 4*K * ‖x‖ := by positivity
    constructor <;> linarith [(hb x hx).1,(hb x hx).2]
  have hM (x y : X) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
      F (midpoint ℝ x y) + ((2:ℝ)⁻¹ * ‖x-y‖) ^ q ≤ (F x + F y) / 2 := by
    have h1 : ‖midpoint ℝ x y‖ ≤ (‖x‖ + ‖y‖)/2 := by
      rw [midpoint_eq_smul_add, invOf_eq_inv, norm_smul,
        Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹)]
      linarith [norm_add_le x y]
    unfold F
    linarith [hm x y hx hy, mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4*K by positivity)]
  have hc : ConvexOn ℝ (closedBall 0 1) F := by
    apply convex_from_mid (convex_closedBall _ _) F (4*K) (by positivity)
    · intro x hx
      have h1 := hF x (by simpa [mem_closedBall, dist_zero_right] using hx)
      exact ⟨by linarith [h1.1], h1.2⟩
    · intro x hx y hy
      have h1 := hM x y (by simpa [mem_closedBall, dist_zero_right] using hx)
        (by simpa [mem_closedBall, dist_zero_right] using hy)
      exact (le_add_of_nonneg_right (by positivity : 0 ≤ ((2:ℝ)⁻¹ * ‖x-y‖) ^ q)).trans h1
  have hc' : Convex ℝ S := by
    convert hc.convex_le K using 1
    ext x
    simp [S, unitLevel, mem_closedBall, dist_zero_right]
  have hs : ball (0:X) (1/4) ⊆ S := by
    intro x hx
    have h1 : ‖x‖ < 1/4 := by simpa [mem_ball, dist_zero_right] using hx
    have h2 : ‖x‖ ≤ 1 := by linarith
    refine ⟨h2, ?_⟩
    unfold F
    linarith [(hb x h2).2, mul_le_mul_of_nonneg_left h1.le hK.le]
  have hS : S ∈ nhds (0:X) := Filter.mem_of_superset (ball_mem_nhds _ (by norm_num)) hs
  have hs' (x : X) (hx : x ∈ S) : ‖x‖ ≤ 1/2 := by
    have h1 : 4*K * ‖x‖ ≤ 2*K := by
      have h2 : F x ≤ K := hx.2
      unfold F at h2
      linarith [(hb x hx.1).1]
    apply le_of_mul_le_mul_left _ hK
    linarith
  refine ⟨S, (2:ℝ)⁻¹ ^ q / (10*K), hc', hS, by positivity, fun x => ?_, ?_⟩
  · have h1 : S ⊆ ball (0:X) 1 := fun x hx =>
      by simpa [mem_ball, dist_zero_right] using (show ‖x‖ < 1 by linarith [hs' x hx])
    have h2 := gauge_mono (absorbent_nhds_zero hS) h1 x
    rw [gauge_unit_ball] at h2
    exact ⟨h2, by linarith [mul_gauge_le_norm (x := x) hs]⟩
  · apply gauge_closed_deficit hq' hc' hS
    intro x hx y hy
    have h1 := gauge_deficit hK hq' F hc hF hs' hM x y hx hy
    rw [Real.mul_rpow (by positivity) (norm_nonneg _)] at h1
    exact h1.trans (le_of_eq (by ring))

lemma scalar_gap (q r s : ℝ) (hq : 2 ≤ q) (hs : 0 ≤ s) (hr : s ≤ r) :
    ((r+s)/2) ^ q + ((r-s)/2) ^ q ≤ (r ^ q + s ^ q)/2 := by
  have h1 : 0 ≤ (r+s)/2 := by linarith
  have h2 : 0 ≤ (r-s)/2 := by linarith
  have h3 := Real.add_rpow_le_rpow_add (sq_nonneg ((r+s)/2)) (sq_nonneg ((r-s)/2))
    (show 1 ≤ q/2 by linarith)
  have h4 := (convexOn_rpow (show 1 ≤ q/2 by linarith)).2
    (show r^2 ∈ Ici (0:ℝ) from sq_nonneg r) (show s^2 ∈ Ici (0:ℝ) from sq_nonneg s)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1:ℝ)/2+1/2=1 by norm_num)
  have he (a : ℝ) (ha : 0 ≤ a) : (a ^ 2) ^ (q/2) = a ^ q := by
    rw [← Real.rpow_natCast_mul ha, show (↑(2:ℕ):ℝ)*(q/2) = q by push_cast; ring]
  rw [he _ h1, he _ h2, show ((r+s)/2)^2 + ((r-s)/2)^2 =
    (1/2:ℝ) • r^2 + (1/2:ℝ) • s^2 by simp only [smul_eq_mul]; ring] at h3
  simp only [smul_eq_mul] at h4
  rw [he r (hs.trans hr), he s hs] at h4
  exact h3.trans (h4.trans_eq (by ring))

lemma power_loss (q a b t : ℝ) (hq : 1 ≤ q) (ha : 0 < a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (hle : b + t ≤ a) :
    b ^ q + a ^ (q-1) * t ≤ a ^ q := by
  have hba : b ≤ a := by linarith
  have hp : 0 ≤ a ^ (q-1) := by positivity
  have h1 := Real.rpow_le_rpow hb hba (show 0 ≤ q-1 by linarith)
  have he (x : ℝ) (hx : 0 ≤ x) : x ^ q = x ^ (q-1) * x := by
    rw [← Real.rpow_add_one' hx (by linarith : q-1+1 ≠ 0), sub_add_cancel]
  rw [he b hb, he a ha.le]
  linarith [mul_le_mul_of_nonneg_right h1 hb, mul_le_mul_of_nonneg_left hle hp]

lemma pair_power (q a b : ℝ) (hq : 2 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)^q ≤ 2^q * (a^q+b^q) := by
  have hh := (convexOn_rpow (show 1 ≤ q by linarith)).2
    (show a ∈ Ici (0:ℝ) from ha) (show b ∈ Ici (0:ℝ) from hb)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1:ℝ)/2+1/2=1 by norm_num)
  simp only [smul_eq_mul] at hh
  rw [show 1/2*a+1/2*b = (a+b)/2 by ring, Real.div_rpow (by positivity) (by norm_num)] at hh
  rw [div_le_iff₀ (by positivity)] at hh
  linarith [mul_nonneg (show (0:ℝ) ≤ 2^q by positivity)
    (add_nonneg (Real.rpow_nonneg ha q) (Real.rpow_nonneg hb q))]

lemma gauge_mid_aux {S : Set X} {d q : ℝ} (hc : Convex ℝ S) (hs : S ∈ nhds (0:X))
    (hd : 0 < d) (hq : 2 ≤ q)
    (hy : ∀ x, ‖x‖ ≤ gauge S x)
    (hm : ∀ x y, gauge S x ≤ 1 → gauge S y ≤ 1 →
      gauge S (midpoint ℝ x y) ≤ 1 - d * ‖x-y‖ ^ q)
    (x y : X) (hxy : gauge S y ≤ gauge S x) :
    ∃ b : ℝ, 0 ≤ b ∧ ‖x-y‖ ≤ gauge S x - gauge S y + b ∧
      gauge S (midpoint ℝ x y) ^ q + d * b^q ≤ ((gauge S x + gauge S y)/2)^q := by
  let r := gauge S x
  let s := gauge S y
  have hs0 : 0 ≤ s := gauge_nonneg _
  have hr0 : 0 ≤ r := hs0.trans hxy
  by_cases hz : s = 0
  · have hy0 : y = 0 := norm_le_zero_iff.mp ((hy y).trans_eq hz)
    refine ⟨0, le_rfl, ?_, ?_⟩
    · rw [hy0, gauge_zero, sub_zero, add_zero, sub_zero]
      exact hy x
    · rw [hy0, gauge_zero, add_zero, Real.zero_rpow (by linarith : q ≠ 0), mul_zero, add_zero,
        midpoint_eq_smul_add, invOf_eq_inv, add_zero, gauge_smul_of_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹),
        smul_eq_mul, inv_mul_eq_div]
  have hs' : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hz)
  have hr' : 0 < r := hs'.trans_le hxy
  let u := r⁻¹ • x
  let v := s⁻¹ • y
  have hu : gauge S u = 1 := by
    unfold u
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hr0), smul_eq_mul]
    exact inv_mul_cancel₀ hr'.ne'
  have hv : gauge S v = 1 := by
    unfold v
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hs0), smul_eq_mul]
    exact inv_mul_cancel₀ hs'.ne'
  have hx : r • u = x := smul_inv_smul₀ hr'.ne' _
  have hy' : s • v = y := smul_inv_smul₀ hs'.ne' _
  have hrs : 0 ≤ r-s := sub_nonneg.mpr hxy
  let w := ‖u-v‖
  have hw : 0 ≤ w := norm_nonneg _
  refine ⟨s*w, mul_nonneg hs0 hw, ?_, ?_⟩
  · have e : x-y = (r-s) • u + s • (u-v) := by
      rw [sub_smul, smul_sub, hx, hy']
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul (r-s) u, norm_smul s (u-v), Real.norm_of_nonneg hrs, Real.norm_of_nonneg hs0]
    have h1 := mul_le_mul_of_nonneg_left ((hy u).trans_eq hu) hrs
    rw [mul_one] at h1
    exact add_le_add h1 le_rfl
  · have e : midpoint ℝ x y = s • midpoint ℝ u v + ((r-s)/2) • u := by
      rw [midpoint_eq_smul_add, midpoint_eq_smul_add, invOf_eq_inv, ← hx, ← hy']
      module
    have h1 := hm u v hu.le hv.le
    have h2 : gauge S (midpoint ℝ x y) + s * (d * w^q) ≤ (r+s)/2 := by
      rw [e]
      have h3 := gauge_add_le hc (absorbent_nhds_zero hs)
        (s • midpoint ℝ u v) (((r-s)/2) • u)
      rw [gauge_smul_of_nonneg hs0, gauge_smul_of_nonneg (by positivity : 0 ≤ (r-s)/2),
        smul_eq_mul, smul_eq_mul, hu, mul_one] at h3
      have h4 := mul_le_mul_of_nonneg_left h1 hs0
      unfold w
      linarith
    have h3 := power_loss q _ _ _ (by linarith) (show 0 < (r+s)/2 by positivity)
      (gauge_nonneg _) (show 0 ≤ s * (d * w^q) by positivity) h2
    have h4 := Real.rpow_le_rpow hs0 (show s ≤ (r+s)/2 by linarith)
      (show 0 ≤ q-1 by linarith)
    have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ s * (d * w^q) by positivity)
    rw [Real.mul_rpow hs0 hw]
    rw [show s ^ q = s ^ (q-1) * s by rw [← Real.rpow_add_one hs'.ne', sub_add_cancel]]
    linarith

lemma gauge_power_mid {S : Set X} {d q : ℝ} (hc : Convex ℝ S) (hs : S ∈ nhds (0:X))
    (hd : 0 < d) (hq : 2 ≤ q)
    (hy : ∀ x, ‖x‖ ≤ gauge S x)
    (hm : ∀ x y, gauge S x ≤ 1 → gauge S y ≤ 1 →
      gauge S (midpoint ℝ x y) ≤ 1 - d * ‖x-y‖ ^ q)
    (x y : X) (hxy : gauge S y ≤ gauge S x) :
    gauge S (midpoint ℝ x y) ^ q + (min ((2:ℝ)⁻¹ ^ q) d / 2^q) * ‖x-y‖ ^ q ≤
      (gauge S x ^ q + gauge S y ^ q)/2 := by
  obtain ⟨b,hb,h1,h2⟩ := gauge_mid_aux hc hs hd hq hy hm x y hxy
  let r := gauge S x
  let s := gauge S y
  let c := min ((2:ℝ)⁻¹ ^ q) d
  have hc0 : 0 < c := by unfold c; positivity
  have h3 : 0 ≤ r - s := sub_nonneg.mpr hxy
  have h4 := scalar_gap q r s hq (gauge_nonneg _) hxy
  have h5 : ‖x-y‖ ^ q ≤ 2^q * ((r-s)^q + b^q) :=
    (Real.rpow_le_rpow (norm_nonneg _) h1 (by linarith : 0 ≤ q)).trans (pair_power q _ _ hq h3 hb)
  have h6 : c / 2^q * ‖x-y‖ ^ q ≤ c * ((r-s)^q + b^q) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h5 hc0.le]
  have h7 : c * (r-s)^q ≤ ((r-s)/2)^q := by
    rw [div_eq_inv_mul, Real.mul_rpow (by norm_num) h3]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg h3 _)
  have h8 : c * b^q ≤ d * b^q := mul_le_mul_of_nonneg_right
    (min_le_right _ _) (Real.rpow_nonneg hb _)
  change gauge S (midpoint ℝ x y) ^ q + c / 2^q * ‖x-y‖ ^ q ≤ (r^q+s^q)/2
  change gauge S (midpoint ℝ x y) ^ q + d * b^q ≤ ((r+s)/2)^q at h2
  linarith

lemma global_potential (p q : ℝ) (hp : 1 < p) (hq : 2 ≤ q) (h : Bound X p q) :
    ∃ (K c : ℝ) (G : X → ℝ), 0 < K ∧ 0 < c ∧ Continuous G ∧ ConvexOn ℝ univ G ∧
      (∀ x, 0 ≤ G x ∧ G x ≤ K * ‖x‖ ^ q) ∧
      ∀ x y, G (midpoint ℝ x y) + c * ‖x-y‖ ^ q ≤ (G x + G y) / 2 := by
  obtain ⟨S,d,hc,hs,hd,hb,hm⟩ := unit_ball_gauge p q hp hq h
  have hq' : 0 ≤ q := by linarith
  refine ⟨4^q, min ((2:ℝ)⁻¹ ^ q) d / 2^q, fun x => gauge S x ^ q, by positivity,
    by positivity, (continuous_gauge hc hs).rpow_const (fun _ => Or.inr hq'), ?_,
    fun x => ⟨Real.rpow_nonneg (gauge_nonneg _) _, ?_⟩, fun x y => ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb' hab => ?_⟩
    have he := gauge_add_le hc (absorbent_nhds_zero hs) (a • x) (b • y)
    rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb'] at he
    refine (Real.rpow_le_rpow (gauge_nonneg _) he hq').trans ?_
    exact (convexOn_rpow (show 1 ≤ q by linarith)).2
      (show gauge S x ∈ Ici 0 from gauge_nonneg _) (show gauge S y ∈ Ici 0 from gauge_nonneg _)
      ha hb' hab
  · rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (norm_nonneg x)]
    exact Real.rpow_le_rpow (gauge_nonneg _) (hb x).2 hq'
  · rcases le_total (gauge S y) (gauge S x) with h1|h1
    · exact gauge_power_mid hc hs hd hq (fun z => (hb z).1) hm x y h1
    · rw [midpoint_comm, norm_sub_rev, add_comm (gauge S x ^ q)]
      exact gauge_power_mid hc hs hd hq (fun z => (hb z).1) hm y x h1

lemma affine_approx (G : X → ℝ) (hc : Continuous G) (hv : ConvexOn ℝ univ G)
    (x : X) (e : ℝ) (he : 0 < e) :
    ∃ (L : X →L[ℝ] ℝ) (b : ℝ), (∀ y, L y + b ≤ G y) ∧ G x - e < L x + b := by
  obtain ⟨L,b,hl,hx⟩ := ConvexOn.exists_affine_le_of_lt (𝕜 := ℝ)
    (mem_univ x) (show G x - e/2 < G x by linarith) isClosed_univ
    (hc.lowerSemicontinuous.lowerSemicontinuousOn univ) hv
  refine ⟨L,b,fun y => ?_,?_⟩
  · simpa using hl ⟨y,mem_univ y⟩
  · simp at hx
    linarith

lemma cond_jensen_approx {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m' : MeasurableSpace Ω} (hm : m' ≤ m)
    (G : X → ℝ) (hc : Continuous G) (hv : ConvexOn ℝ univ G)
    (f : Ω → X) (hf : Integrable f μ) (hg : Integrable (fun x => G (f x)) μ)
    (e : ℝ) (he : 0 < e) :
    ∀ᵐ x ∂μ, G (μ[f | m'] x) - e ≤ μ[fun y => G (f y) | m'] x := by
  choose L b hl hx using fun z => affine_approx G hc hv z e he
  let U := fun z : X => {y | G y - e < L z y + b z}
  have ho (z : X) : IsOpen (U z) :=
    isOpen_lt (hc.sub continuous_const) ((L z).continuous.add continuous_const)
  let g := μ[f | m']
  have hsep : TopologicalSpace.IsSeparable (range g) :=
    (stronglyMeasurable_condExp (μ := μ) (m := m') (f := f)).isSeparable_range
  letI : TopologicalSpace.SeparableSpace (range g) := hsep.separableSpace
  have hL : IsLindelof (range g) := by
    simpa only [Subtype.range_coe] using
      isLindelof_range (continuous_subtype_val (p := fun y => y ∈ range g))
  obtain ⟨r,hr,hcov⟩ := hL.elim_countable_subcover U ho (fun y _ =>
    mem_iUnion.mpr ⟨y,hx y⟩)
  have hpoint (z : X) :
      ∀ᵐ x ∂μ, L z (g x) + b z ≤ μ[fun y => G (f y) | m'] x := by
    have h1 := (L z).comp_condExp_add_const_comm hm hf (b z)
    have h2 : Integrable (fun x => L z (f x) + b z) μ :=
      ((L z).integrable_comp hf).add (integrable_const _)
    exact h1.trans_le (condExp_mono h2 hg (ae_of_all _ fun x => hl z (f x)))
  letI : Countable r := hr.to_subtype
  have hall := ae_all_iff.mpr (fun z : r => hpoint z)
  filter_upwards [hall] with x hxx
  obtain ⟨z,hz,hzx⟩ := mem_iUnion₂.mp (hcov (mem_range_self x))
  exact (show G (g x) - e < L z (g x) + b z from hzx).le.trans (hxx ⟨z,hz⟩)

section

variable {Ω : Type*} {m' : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {G : X → ℝ} {q K c : ℝ}

lemma norm_power_integrable {f : Ω → X} (hf : MemLp f (ENNReal.ofReal q) μ)
    (hq : 0 < q) : Integrable (fun x => ‖f x‖ ^ q) μ := by
  have hi := hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hq.le] at hi
  exact hi

lemma potential_integrable (hc : Continuous G)
    (hb : ∀ x, 0 ≤ G x ∧ G x ≤ K * ‖x‖ ^ q)
    {f : Ω → X} (hf : MemLp f (ENNReal.ofReal q) μ) (hq : 0 < q) :
    Integrable (fun x => G (f x)) μ := by
  have hi := (norm_power_integrable hf hq).const_mul K
  apply hi.mono' (hc.comp_aestronglyMeasurable hf.1)
  exact ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hb _).1]; exact (hb _).2

lemma potential_cond (hm : m' ≤ m) (hc : Continuous G) (hv : ConvexOn ℝ univ G)
    (hb : ∀ x, 0 ≤ G x ∧ G x ≤ K * ‖x‖ ^ q)
    {f : Ω → X} (hf : MemLp f (ENNReal.ofReal q) μ) (hq : 1 ≤ q) :
    (∫ x, G (μ[f | m'] x) ∂μ) ≤ ∫ x, G (f x) ∂μ := by
  letI : MeasurableSpace Ω := m
  have hp := ENNReal.one_le_ofReal.mpr hq
  have hq' : 0 < q := by linarith
  have hg := potential_integrable hc hb hf hq'
  have hi := potential_integrable hc hb (hf.condExp (m := m') hp) hq'
  by_contra hn
  let e := ((∫ x, G (μ[f | m'] x) ∂μ) - ∫ x, G (f x) ∂μ) / 2
  have he : 0 < e := by unfold e; linarith
  have hj := cond_jensen_approx μ hm G hc hv f (hf.integrable hp) hg e he
  have hl := integral_mono_ae (hi.sub (integrable_const e)) integrable_condExp hj
  simp only [Pi.sub_apply] at hl
  rw [integral_sub hi (integrable_const e), integral_const, integral_condExp hm] at hl
  simp only [probReal_univ, one_smul] at hl
  unfold e at hl
  linarith

lemma conditional_mid (hm : m' ≤ m) (hc : Continuous G) (hv : ConvexOn ℝ univ G)
    (hb : ∀ x, 0 ≤ G x ∧ G x ≤ K * ‖x‖ ^ q)
    {f : Ω → X} (hf : MemLp f (ENNReal.ofReal q) μ) (hq : 1 ≤ q) :
    (∫ x, G (μ[f | m'] x) ∂μ) ≤ ∫ x, G (midpoint ℝ (f x) (μ[f | m'] x)) ∂μ := by
  letI : MeasurableSpace Ω := m
  have hp := ENNReal.one_le_ofReal.mpr hq
  let g := μ[f | m']
  have hg : MemLp g (ENNReal.ofReal q) μ := hf.condExp hp
  have he : μ[(2:ℝ)⁻¹ • (f+g) | m'] =ᵐ[μ] g := by
    have h1 := condExp_add (hf.integrable hp) (hg.integrable hp) m'
    have h2 : μ[g | m'] = g := condExp_of_stronglyMeasurable hm
      stronglyMeasurable_condExp (hg.integrable hp)
    rw [h2] at h1
    filter_upwards [condExp_smul (2:ℝ)⁻¹ (f+g) m',h1] with x h3 h4
    rw [h3, Pi.smul_apply, h4, Pi.add_apply]
    change (2:ℝ)⁻¹ • (g x + g x) = g x
    rw [← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  have hi := potential_cond hm hc hv hb ((hf.add hg).const_smul (2:ℝ)⁻¹) hq
  rw [integral_congr_ae (he.mono fun x hx => congrArg G hx)] at hi
  simpa only [midpoint_eq_smul_add, invOf_eq_inv, Pi.smul_apply, Pi.add_apply, g] using hi

lemma conditional_step (hm : m' ≤ m) (hc : Continuous G) (hv : ConvexOn ℝ univ G)
    (hb : ∀ x, 0 ≤ G x ∧ G x ≤ K * ‖x‖ ^ q)
    (hmid : ∀ x y, G (midpoint ℝ x y) + c * ‖x-y‖ ^ q ≤ (G x + G y)/2)
    {f : Ω → X} (hf : MemLp f (ENNReal.ofReal q) μ) (hq : 1 ≤ q) :
    (∫ x, G (μ[f | m'] x) ∂μ) + 2*c * (∫ x, ‖f x - μ[f | m'] x‖ ^ q ∂μ) ≤
      ∫ x, G (f x) ∂μ := by
  letI : MeasurableSpace Ω := m
  have hq' : 0 < q := by linarith
  have hg : MemLp (μ[f | m']) (ENNReal.ofReal q) μ := hf.condExp (ENNReal.one_le_ofReal.mpr hq)
  have hi := potential_integrable hc hb hf hq'
  have hj := potential_integrable hc hb hg hq'
  have hk := norm_power_integrable (hf.sub hg) hq'
  have hm' := potential_integrable hc hb ((hf.add hg).const_smul (2:ℝ)⁻¹) hq'
  have h1 := integral_mono ((hm').add (hk.const_mul c)) ((hi.add hj).div_const 2)
    (fun x => by simpa only [midpoint_eq_smul_add, invOf_eq_inv, Pi.smul_apply,
      Pi.add_apply, Pi.sub_apply] using hmid (f x) (μ[f | m'] x))
  simp only [Pi.add_apply] at h1
  rw [integral_add hm' (hk.const_mul c), integral_const_mul, integral_div,
    integral_add hi hj] at h1
  have h2 := conditional_mid hm hc hv hb hf hq
  simp only [midpoint_eq_smul_add, invOf_eq_inv, Pi.smul_apply, Pi.add_apply, Pi.sub_apply] at h1 h2
  linarith

end

section

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {q : ℝ}

noncomputable def realMoment (μ : Measure Ω) (q : ℝ) (f : Ω → X) :=
  ∫ x, ‖f x‖ ^ q ∂μ

lemma realMoment_nonneg (μ : Measure Ω) (q : ℝ) (f : Ω → X) :
    0 ≤ realMoment μ q f :=
  integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _

lemma moment_real {f : Ω → X} (hf : MemLp f (ENNReal.ofReal q) μ) (hq : 0 < q) :
    moment μ q f = ENNReal.ofReal (realMoment μ q f) := by
  unfold moment realMoment
  rw [ofReal_integral_eq_lintegral_ofReal (norm_power_integrable hf hq)
    (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg _) _)]

lemma jump_memLp (F : Filtration ℕ m) {f : Ω → X}
    (hf : MemLp f (ENNReal.ofReal q) μ) (hq : 1 ≤ q) (n : ℕ) :
    MemLp (jump μ F f n) (ENNReal.ofReal q) μ := by
  have hp := ENNReal.one_le_ofReal.mpr hq
  cases n with
  | zero => exact hf.condExp hp
  | succ n => exact (hf.condExp hp).sub (hf.condExp hp)

lemma telescope (F : Filtration ℕ m) {f : Ω → X}
    (hf : MemLp f (ENNReal.ofReal q) μ) (hq : 1 ≤ q)
    {K c : ℝ} (hK : 0 < K) (hc : 0 < c) {G : X → ℝ} (hG : Continuous G)
    (hv : ConvexOn ℝ univ G) (hb : ∀ x, 0 ≤ G x ∧ G x ≤ K * ‖x‖ ^ q)
    (hm : ∀ x y, G (midpoint ℝ x y) + c * ‖x-y‖ ^ q ≤ (G x + G y)/2)
    (n : ℕ) :
    2*c * (∑ i ∈ Finset.range (n+1), realMoment μ q (jump μ F f i)) ≤
      (2*c + K) * realMoment μ q f := by
  have hp := ENNReal.one_le_ofReal.mpr hq
  have hq' : 0 < q := by linarith
  have h1 : realMoment μ q (jump μ F f 0) ≤ realMoment μ q f := by
    rw [jump]
    exact integral_norm_condExp_rpow_le hq (norm_power_integrable hf hq')
  have h2 : ∀ i : ℕ, (∫ x, G (μ[f | F i] x) ∂μ) ≤ K * realMoment μ q f := by
    intro i
    have hi := potential_integrable hG hb (hf.condExp (m := F i) hp) hq'
    have h3 := integral_mono hi ((norm_power_integrable (hf.condExp (m := F i) hp) hq').const_mul K)
      (fun x => (hb _).2)
    rw [integral_const_mul] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left
      (integral_norm_condExp_rpow_le hq (norm_power_integrable hf hq')) hK.le)
  have h3 : ∀ k : ℕ, 2*c * (∑ i ∈ Finset.range (k+1), realMoment μ q (jump μ F f i)) ≤
      2*c * realMoment μ q f + (∫ x, G (μ[f | F k] x) ∂μ) := by
    intro k
    induction k with
    | zero =>
      rw [Finset.sum_range_one]
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
        (le_add_of_nonneg_right (integral_nonneg fun _ => (hb _).1))
    | succ k ih =>
      have ht := conditional_step (F.le k) hG hv hb hm (hf.condExp (m := F (k+1)) hp) hq
      have he : μ[μ[f | F (k+1)] | F k] =ᵐ[μ] μ[f | F k] :=
        condExp_condExp_of_le (F.mono (Nat.le_succ k)) (F.le (k+1))
      rw [integral_congr_ae (he.mono fun _ hx => congrArg G hx),
        integral_congr_ae (he.mono fun x hx => congrArg (fun z => ‖μ[f | F (k+1)] x - z‖ ^ q) hx)] at ht
      rw [Finset.sum_range_succ, jump]
      unfold realMoment at ih ⊢
      simp only [Pi.sub_apply]
      linarith
  linarith [h3 n,h2 n]

end

lemma cotype_bound (p q : ℝ) (hp : 1 < p) (hq : 2 ≤ q) (h : Bound X p q) :
    Cotype X q := by
  obtain ⟨K,c,G,hK,hc,hG,hv,hb,hm⟩ := global_potential p q hp hq h
  have hq' : 1 ≤ q := by linarith
  have hq'' : 0 < q := by linarith
  refine ⟨(2*c+K)/(2*c), by positivity, ?_⟩
  intro Ω m μ hμ F f hf
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro n
  cases n with
  | zero => simp
  | succ n =>
    have h1 := telescope F hf hq' hK hc hG hv hb hm n
    have h2 : (∑ i ∈ Finset.range (n+1), realMoment μ q (jump μ F f i)) ≤
        (2*c+K)/(2*c) * realMoment μ q f := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (2*c)]
      exact h1
    have h3 := ENNReal.ofReal_le_ofReal h2
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => realMoment_nonneg _ _ _),
      ENNReal.ofReal_mul (by positivity), ← moment_real hf hq''] at h3
    refine le_trans (le_of_eq ?_) h3
    apply Finset.sum_congr rfl
    intro i _
    exact moment_real (jump_memLp F hf hq' i) hq''

end OMA.S_arxiv_1907_11633_c2

open OMA.S_arxiv_1907_11633_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1907_11633_c2.main := by
  intro X _ _ _ p q hp hq h
  exact cotype_bound p q hp hq h
