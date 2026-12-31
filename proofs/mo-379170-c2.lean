import OMAStatements.S_mo_379170_c2

/-!
Proof for mo-379170-c2: the expected volume of a tetrahedron with four independent uniform
vertices on the unit sphere is 4π/105.

Outline. Write S for the surface measure of the unit sphere (total mass 4π).

1. `cone`, `rot`: the integral of G over the sphere is three times the integral of
   G(x/|x|) over the unit ball (Mathlib's product decomposition of Lebesgue measure), so S is
   invariant under linear isometries.
2. `star`: in coordinates, the integral of G over the sphere is the integral over the unit
   disc of (G(h, y, z) + G(-h, y, z)) / h, with h = sqrt(1 - y^2 - z^2). Proved from `cone` by
   the substitution x = sqrt(r^2 - y^2 - z^2) in the first coordinate, an exchange of the
   order of integration and a scaling of the plane.
3. `hb_std`, `hb`, `hb_abs`: the inner product of a uniform point with a unit vector is
   uniform on (-1, 1); hence the integral of |D - <N, d>| over d is 2π (|N|^2 + D^2) / |N|
   when |D| ≤ |N|.
4. `K2_map`, `exists_std`: the integral over the third and fourth vertex is invariant under
   isometries (the squared determinant is a Gram determinant), and two points a ≠ b of the
   sphere are moved by two reflections to (-L/2, 0, m) and (L/2, 0, m), with L = |b - a| and
   m = sqrt(1 - L^2/4).
5. `std_d`, `std_c`: in that position the determinant is D - <N, d> with N, D depending on
   the third vertex c only through (c_y, c_z); after the d-integral the c-integral is, by
   `star`, an integral over the disc, computed along the lines through the point (0, m)
   (`polar2`) with the substitution x = ρ sin τ (`lsub`). Result: 4π^3 L (1/2 + m^2/2 - m^4/16).
6. `total`, `first_three`: by `hb` the integral over b is an integral over t = <a, b> in (-1, 1)
   with L = sqrt(2 - 2t), computed with an explicit primitive (`int_outer`); the integral over
   a multiplies by 4π. Dividing by 6 (4π)^4 gives 4π/105.

7. `dependent`: for the vertices a, -a, c, -c with a, c independent and uniform, every
   vertex is uniform (`map_antip`), the vertices are almost surely distinct (`null_pm`) and
   the determinant vanishes identically.

All integrals of nonnegative functions are taken as lower Lebesgue integrals, so no
integrability has to be checked on the way.
-/

namespace OMA.P_mo_379170_c2

open OMA.S_mo_379170_c2
open MeasureTheory Set Metric
open scoped ENNReal

abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Integral over the sphere as an integral over the unit ball. -/
lemma cone (G : E3 → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ x : E3 in ball 0 1, G (‖x‖⁻¹ • x) = 3⁻¹ * ∫⁻ u : S2, G u ∂surfaceMeasure := by
  have mp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure E3)
  rw [finrank_euclideanSpace_fin] at mp
  let one : Ioi (0 : ℝ) := ⟨1, mem_Ioi.2 one_pos⟩
  let g : S2 × Ioi (0 : ℝ) → ℝ≥0∞ := fun p => (Iio one).indicator (fun _ => G p.1) p.2
  have hg : Measurable g := by
    have h1 : Measurable (fun p : S2 × Ioi (0 : ℝ) => G p.1) :=
      hG.comp (measurable_subtype_coe.comp measurable_fst)
    have h2 : MeasurableSet {p : S2 × Ioi (0 : ℝ) | p.2 ∈ Iio one} :=
      measurable_snd measurableSet_Iio
    have : g = {p : S2 × Ioi (0 : ℝ) | p.2 ∈ Iio one}.indicator (fun p => G p.1) := by
      funext p; simp [g, indicator]
    rw [this]; exact h1.indicator h2
  have h1 := mp.lintegral_comp hg
  let F : E3 → ℝ≥0∞ := (ball (0 : E3) 1).indicator (fun x => G (‖x‖⁻¹ • x))
  have h2 : ∀ x : ({0}ᶜ : Set E3), g (homeomorphUnitSphereProd E3 x) = F x := by
    intro x
    have ha := homeomorphUnitSphereProd_apply_fst_coe E3 x
    have hb := homeomorphUnitSphereProd_apply_snd_coe E3 x
    by_cases hx : ‖(x : E3)‖ < 1
    · have : (homeomorphUnitSphereProd E3 x).2 ∈ Iio one := by
        show (homeomorphUnitSphereProd E3 x).2 < one
        rw [← Subtype.coe_lt_coe, hb]; exact hx
      simp [g, F, this, hx, ha]
    · have : (homeomorphUnitSphereProd E3 x).2 ∉ Iio one := by
        show ¬ (homeomorphUnitSphereProd E3 x).2 < one
        rw [← Subtype.coe_lt_coe, hb]; exact hx
      simp [g, F, this, hx]
  simp_rw [h2] at h1
  rw [lintegral_subtype_comap (measurableSet_singleton (0 : E3)).compl F] at h1
  have h3 : ∫⁻ x in ({0}ᶜ : Set E3), F x = ∫⁻ x, F x := by
    rw [Measure.restrict_congr_set (show ({0}ᶜ : Set E3) =ᵐ[volume] univ by
      simp [ae_eq_univ]), Measure.restrict_univ]
  rw [h3, lintegral_indicator measurableSet_ball] at h1
  rw [h1, lintegral_prod _ hg.aemeasurable]
  have h4 : ∀ u : S2, ∫⁻ r, g (u, r) ∂(Measure.volumeIoiPow 2) = 3⁻¹ * G u := by
    intro u
    simp only [g]
    rw [lintegral_indicator measurableSet_Iio, setLIntegral_const,
      Measure.volumeIoiPow_apply_Iio, mul_comm]
    congr 1
    simp only [one]
    norm_num
    rw [show (1 / 3 : ℝ) = 3⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  simp_rw [h4]
  exact lintegral_const_mul _ (hG.comp measurable_subtype_coe)

/-- The surface measure is invariant under linear isometries. -/
lemma rot (R : E3 ≃ₗᵢ[ℝ] E3) (G : E3 → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ u : S2, G (R u) ∂surfaceMeasure = ∫⁻ u : S2, G u ∂surfaceMeasure := by
  have hGR : Measurable (fun x => G (R x)) := hG.comp R.continuous.measurable
  have h1 := cone (fun x => G (R x)) hGR
  have h2 := cone G hG
  have h3 : ∫⁻ x : E3 in ball 0 1, G (R (‖x‖⁻¹ • x)) = ∫⁻ x : E3 in ball 0 1, G (‖x‖⁻¹ • x) := by
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
    have hF : Measurable ((ball (0 : E3) 1).indicator (fun x => G (‖x‖⁻¹ • x))) := by
      refine Measurable.indicator ?_ measurableSet_ball
      exact hG.comp (by fun_prop)
    rw [← R.measurePreserving.lintegral_comp hF]
    congr 1; funext x
    simp only [indicator, mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map, map_smul]
  rw [h3, h2] at h1
  exact ((ENNReal.mul_right_inj (a := (3 : ℝ≥0∞)⁻¹) (by simp) (by simp)).1 h1).symm

/-- The vector with coordinates x, y, z. -/
noncomputable def vec (x y z : ℝ) : E3 := WithLp.toLp 2 ![x, y, z]

@[simp] lemma vec_zero (x y z : ℝ) : vec x y z 0 = x := rfl
@[simp] lemma vec_one (x y z : ℝ) : vec x y z 1 = y := rfl
@[simp] lemma vec_two (x y z : ℝ) : vec x y z 2 = z := rfl

lemma vec_eta (v : E3) : vec (v 0) (v 1) (v 2) = v := by
  ext i; fin_cases i <;> rfl

lemma norm_vec (x y z : ℝ) : ‖vec x y z‖ = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]

lemma norm_sq_vec (x y z : ℝ) : ‖vec x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [norm_vec, Real.sq_sqrt (by positivity)]

lemma inner_vec (x y z : ℝ) (v : E3) : inner ℝ (vec x y z) v = x * v 0 + y * v 1 + z * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

lemma smul_vec (r x y z : ℝ) : r • vec x y z = vec (r * x) (r * y) (r * z) := by
  ext i; fin_cases i <;> simp [vec]

lemma continuous_vec : Continuous (fun p : ℝ × ℝ × ℝ => vec p.1 p.2.1 p.2.2) := by
  unfold vec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

lemma measurable_vec : Measurable (fun p : ℝ × ℝ × ℝ => vec p.1 p.2.1 p.2.2) :=
  continuous_vec.measurable

/-- Lebesgue measure of Euclidean 3-space in coordinates. -/
lemma cart (f : E3 → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ v, f v = ∫⁻ w : ℝ × ℝ, ∫⁻ x : ℝ, f (vec x w.1 w.2) := by
  have e1 := PiLp.volume_preserving_toLp (Fin 3)
  have e2 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have e3 := (volume_preserving_finTwoArrow ℝ).symm
  have m1 : Measurable (fun u : Fin 3 → ℝ => f (WithLp.toLp 2 u)) :=
    hf.comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable
  rw [← e1.lintegral_comp hf, ← e2.lintegral_comp m1, Measure.volume_eq_prod,
    lintegral_prod _ (by
      exact (m1.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.measurable).aemeasurable)]
  have m2 : ∀ x : ℝ, Measurable (fun t : Fin 2 → ℝ =>
      f (WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm (x, t)))) := by
    intro x
    exact (m1.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.measurable).comp
      measurable_prodMk_left
  have h : ∀ x : ℝ, ∫⁻ t : Fin 2 → ℝ,
      f (WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm (x, t))) =
      ∫⁻ w : ℝ × ℝ, f (vec x w.1 w.2) := by
    intro x
    rw [← e3.lintegral_comp (m2 x)]
    congr 1; funext w; congr 1
    unfold vec; congr 1
    funext i; fin_cases i <;> rfl
  simp_rw [h]
  rw [lintegral_lintegral_swap]
  exact (hf.comp (measurable_vec.comp (by fun_prop :
    Measurable (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2))))).aemeasurable

lemma lintegral_split_neg (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ x in Ioi 0, (f x + f (-x)) := by
  rw [lintegral_add_left' hf.aemeasurable.restrict]
  rw [← lintegral_add_compl f (measurableSet_Ioi (a := (0 : ℝ))), compl_Ioi]
  congr 1
  rw [← setLIntegral_congr (Iio_ae_eq_Iic (a := (0 : ℝ)))]
  have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
    (measurableSet_Iio (a := (0 : ℝ))) hf
  rw [← this]
  congr 2
  ext x; simp

/-- The height of the upper hemisphere over the point w of the unit disc. -/
noncomputable def hgt (w : ℝ × ℝ) : ℝ := Real.sqrt (1 - w.1 ^ 2 - w.2 ^ 2)

/-- The open unit disc. -/
def disc : Set (ℝ × ℝ) := {w | w.1 ^ 2 + w.2 ^ 2 < 1}

lemma measurableSet_disc : MeasurableSet disc :=
  measurableSet_lt (by fun_prop) (by fun_prop)

lemma measurable_hgt : Measurable hgt := by unfold hgt; fun_prop

lemma radial_sub (T : E3 → ℝ≥0∞) (w : ℝ × ℝ) :
    ∫⁻ x in Ioi 0, ({x : ℝ | x ^ 2 + (w.1 ^ 2 + w.2 ^ 2) < 1}).indicator
        (fun x => T (‖vec x w.1 w.2‖⁻¹ • vec x w.1 w.2)) x =
      ∫⁻ r in Ioo (0 : ℝ) 1, disc.indicator
        (fun w => T (vec (hgt w) w.1 w.2) / ENNReal.ofReal (hgt w)) (r⁻¹ • w) := by
  set n2 := w.1 ^ 2 + w.2 ^ 2 with hn2
  have hn2nn : 0 ≤ n2 := by positivity
  let B : Set ℝ := {r | 0 < r ∧ r < 1 ∧ n2 < r ^ 2}
  let φ : ℝ → ℝ := fun r => Real.sqrt (r ^ 2 - n2)
  have hB : MeasurableSet B :=
    (measurableSet_lt measurable_const measurable_id).inter
      ((measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_lt measurable_const (measurable_id.pow_const 2)))
  have himg : φ '' B = Ioi 0 ∩ {x : ℝ | x ^ 2 + n2 < 1} := by
    ext x; constructor
    · rintro ⟨r, ⟨h0, h1, h2⟩, rfl⟩
      refine ⟨Real.sqrt_pos.2 (by linarith), ?_⟩
      show Real.sqrt (r ^ 2 - n2) ^ 2 + n2 < 1
      rw [Real.sq_sqrt (by linarith)]; nlinarith
    · rintro ⟨hx0, hx1⟩
      have hx0' : (0 : ℝ) < x := hx0
      have hx1' : x ^ 2 + n2 < 1 := hx1
      refine ⟨Real.sqrt (x ^ 2 + n2), ⟨Real.sqrt_pos.2 (by positivity), ?_, ?_⟩, ?_⟩
      · rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_lt_sqrt (by positivity) hx1'
      · rw [Real.sq_sqrt (by positivity)]; nlinarith
      · show Real.sqrt (Real.sqrt (x ^ 2 + n2) ^ 2 - n2) = x
        rw [Real.sq_sqrt (by positivity), add_sub_cancel_right, Real.sqrt_sq hx0'.le]
  have hder : ∀ r ∈ B, HasDerivWithinAt φ (r / Real.sqrt (r ^ 2 - n2)) B r := by
    rintro r ⟨h0, h1, h2⟩
    have h := ((hasDerivAt_pow 2 r).sub_const n2).sqrt (by nlinarith)
    have hs : Real.sqrt (r ^ 2 - n2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    exact (h.congr_deriv (by simp; field_simp)).hasDerivWithinAt
  have hinj : InjOn φ B := by
    rintro r ⟨h0, h1, h2⟩ r' ⟨h0', h1', h2'⟩ h
    have h' : Real.sqrt (r ^ 2 - n2) = Real.sqrt (r' ^ 2 - n2) := h
    have := congrArg (fun t => t ^ 2) h'
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)] at this
    nlinarith
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  have e1 : ∀ x : ℝ, (Ioi (0 : ℝ)).indicator (({x : ℝ | x ^ 2 + n2 < 1}).indicator
        (fun x => T (‖vec x w.1 w.2‖⁻¹ • vec x w.1 w.2))) x =
      (φ '' B).indicator (fun x => T (‖vec x w.1 w.2‖⁻¹ • vec x w.1 w.2)) x := by
    intro x
    rw [himg, indicator_indicator]
  simp_rw [e1]
  rw [lintegral_indicator (himg ▸ measurableSet_Ioi.inter
      (measurableSet_lt (by fun_prop) measurable_const)),
    lintegral_image_eq_lintegral_abs_deriv_mul hB hder hinj, ← lintegral_indicator hB]
  congr 1; funext r
  by_cases hr : r ∈ B
  · obtain ⟨h0, h1, h2⟩ := hr
    have hφ : 0 < Real.sqrt (r ^ 2 - n2) := Real.sqrt_pos.2 (by linarith)
    have hnorm : ‖vec (φ r) w.1 w.2‖ = r := by
      rw [norm_vec]
      show Real.sqrt (Real.sqrt (r ^ 2 - n2) ^ 2 + w.1 ^ 2 + w.2 ^ 2) = r
      rw [Real.sq_sqrt (by linarith), show r ^ 2 - n2 + w.1 ^ 2 + w.2 ^ 2 = r ^ 2 by
        rw [hn2]; ring, Real.sqrt_sq h0.le]
    have hsq : hgt (r⁻¹ • w) = φ r / r := by
      unfold hgt
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [show 1 - (r⁻¹ * w.1) ^ 2 - (r⁻¹ * w.2) ^ 2 = (r ^ 2 - n2) / r ^ 2 by
        rw [hn2]; field_simp; ring, Real.sqrt_div (by linarith), Real.sqrt_sq h0.le]
    have hd : r⁻¹ • w ∈ disc := by
      show (r⁻¹ • w).1 ^ 2 + (r⁻¹ • w).2 ^ 2 < 1
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [show (r⁻¹ * w.1) ^ 2 + (r⁻¹ * w.2) ^ 2 = n2 / r ^ 2 by rw [hn2]; field_simp,
        div_lt_one (by positivity)]
      exact h2
    have hr01 : r ∈ Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
    rw [indicator_of_mem (show r ∈ B from ⟨h0, h1, h2⟩), indicator_of_mem hr01,
      indicator_of_mem hd, hnorm, hsq, smul_vec]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [show r⁻¹ * φ r = φ r / r by ring, abs_of_pos (div_pos h0 hφ),
      ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (div_pos hφ h0), inv_div]
  · rw [indicator_of_notMem hr]
    by_cases hr01 : r ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hr01, indicator_of_notMem]
      intro hd
      apply hr
      have hd' : (r⁻¹ • w).1 ^ 2 + (r⁻¹ • w).2 ^ 2 < 1 := hd
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hd'
      rw [show (r⁻¹ * w.1) ^ 2 + (r⁻¹ * w.2) ^ 2 = n2 / r ^ 2 by
        rw [hn2]; have := hr01.1.ne'; field_simp,
        div_lt_one (by have := hr01.1; positivity)] at hd'
      exact ⟨hr01.1, hr01.2, hd'⟩
    · rw [indicator_of_notMem hr01]

lemma scale_plane (Q : ℝ × ℝ → ℝ≥0∞) (hQ : Measurable Q) (r : ℝ) (hr : 0 < r) :
    ∫⁻ w : ℝ × ℝ, Q (r⁻¹ • w) = ENNReal.ofReal (r ^ 2) * ∫⁻ w, Q w := by
  have h := Measure.map_addHaar_smul (volume : Measure (ℝ × ℝ)) (inv_ne_zero hr.ne')
  have h2 : ∫⁻ w : ℝ × ℝ, Q (r⁻¹ • w) = ∫⁻ w, Q w ∂(Measure.map (fun x => r⁻¹ • x) volume) := by
    rw [lintegral_map hQ (measurable_const_smul _)]
  rw [h2, h, lintegral_smul_measure]
  simp only [Module.finrank_prod, Module.finrank_self, smul_eq_mul]
  congr 2
  rw [show (1 + 1 : ℕ) = 2 by rfl, inv_pow, inv_inv, abs_of_pos (by positivity)]

/-- The surface measure of the sphere as an integral over the unit disc. -/
lemma star (G : E3 → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ u : S2, G u ∂surfaceMeasure = ∫⁻ w in disc,
      (G (vec (hgt w) w.1 w.2) + G (vec (-hgt w) w.1 w.2)) / ENNReal.ofReal (hgt w) := by
  let T : E3 → ℝ≥0∞ := fun v => G v + G (vec (-v 0) (v 1) (v 2))
  have hflip : Measurable (fun v : E3 => vec (-v 0) (v 1) (v 2)) :=
    measurable_vec.comp (by fun_prop : Measurable (fun v : E3 => (-v 0, v 1, v 2)))
  have hT : Measurable T := hG.add (hG.comp hflip)
  let Q : ℝ × ℝ → ℝ≥0∞ := fun w => T (vec (hgt w) w.1 w.2) / ENNReal.ofReal (hgt w)
  have hsqv : Measurable (fun w : ℝ × ℝ => vec (hgt w) w.1 w.2) :=
    measurable_vec.comp (measurable_hgt.prodMk (measurable_fst.prodMk measurable_snd))
  have hQ : Measurable Q := (hT.comp hsqv).div (measurable_hgt.ennreal_ofReal)
  have hQd : Measurable (disc.indicator Q) := hQ.indicator measurableSet_disc
  let F : E3 → ℝ≥0∞ := (ball (0 : E3) 1).indicator (fun x => G (‖x‖⁻¹ • x))
  have hF : Measurable F := (hG.comp (by fun_prop)).indicator measurableSet_ball
  have h1 := cone G hG
  rw [← lintegral_indicator measurableSet_ball, cart F hF] at h1
  have h2 : ∀ w : ℝ × ℝ, ∫⁻ x : ℝ, F (vec x w.1 w.2) =
      ∫⁻ r in Ioo (0 : ℝ) 1, disc.indicator Q (r⁻¹ • w) := by
    intro w
    have hm : Measurable (fun x : ℝ => F (vec x w.1 w.2)) :=
      hF.comp (measurable_vec.comp (by fun_prop : Measurable (fun x : ℝ => (x, w.1, w.2))))
    rw [lintegral_split_neg _ hm, ← radial_sub T w]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hn : ‖vec (-x) w.1 w.2‖ = ‖vec x w.1 w.2‖ := by
      rw [norm_vec, norm_vec]; congr 1; ring
    by_cases hb : x ^ 2 + (w.1 ^ 2 + w.2 ^ 2) < 1
    · have hb1 : vec x w.1 w.2 ∈ ball (0 : E3) 1 := by
        rw [mem_ball, dist_zero_right, norm_vec, show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
      have hb2 : vec (-x) w.1 w.2 ∈ ball (0 : E3) 1 := by
        rw [mem_ball, dist_zero_right, hn]; simpa using hb1
      simp only [F, T]
      rw [indicator_of_mem hb1, indicator_of_mem hb2,
        indicator_of_mem (show x ∈ {x : ℝ | x ^ 2 + (w.1 ^ 2 + w.2 ^ 2) < 1} from hb), hn]
      congr 2
      rw [smul_vec, smul_vec]
      simp
    · have hb1 : vec x w.1 w.2 ∉ ball (0 : E3) 1 := by
        rw [mem_ball, dist_zero_right, norm_vec, show (1 : ℝ) = Real.sqrt 1 by simp]
        intro h
        exact hb (by have := (Real.sqrt_lt_sqrt_iff (by positivity)).1 h; linarith)
      have hb2 : vec (-x) w.1 w.2 ∉ ball (0 : E3) 1 := by
        rw [mem_ball, dist_zero_right, hn]; simpa using hb1
      simp only [F]
      rw [indicator_of_notMem hb1, indicator_of_notMem hb2,
        indicator_of_notMem (show x ∉ {x : ℝ | x ^ 2 + (w.1 ^ 2 + w.2 ^ 2) < 1} from hb)]
      simp
  simp_rw [h2] at h1
  rw [lintegral_lintegral_swap] at h1
  swap
  · refine Measurable.aemeasurable ?_
    exact hQd.comp (by fun_prop : Measurable (fun p : (ℝ × ℝ) × ℝ => p.2⁻¹ • p.1))
  have h3 : ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ w : ℝ × ℝ, disc.indicator Q (r⁻¹ • w) =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) * ∫⁻ w, disc.indicator Q w :=
    setLIntegral_congr_fun measurableSet_Ioo fun r hr => scale_plane _ hQd r hr.1
  rw [h3, lintegral_mul_const _ (by fun_prop)] at h1
  have h4 : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) = 3⁻¹ := by
    rw [setLIntegral_congr Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_pow 2).1
        (Filter.Eventually.of_forall fun r => by positivity),
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    norm_num
    rw [show (1 / 3 : ℝ) = 3⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  rw [h4, lintegral_indicator measurableSet_disc] at h1
  have h5 := (ENNReal.mul_right_inj (a := (3 : ℝ≥0∞)⁻¹) (by simp) (by simp)).1 h1
  rw [← h5]
  refine setLIntegral_congr_fun measurableSet_disc fun w _ => ?_
  simp [Q, T]

lemma lint_Ioo (f : ℝ → ℝ) (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) (a b : ℝ) (hab : a ≤ b) :
    ∫⁻ t in Ioo a b, ENNReal.ofReal (f t) = ENNReal.ofReal (∫ t in a..b, f t) := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (hf.intervalIntegrable a b).1
      (Filter.Eventually.of_forall h0),
    ← intervalIntegral.integral_of_le hab]

/-- Substitution x = ρ sin τ. -/
lemma lsub (ρ : ℝ) (hρ : 0 < ρ) (F : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioo (-ρ) ρ, F x =
      ∫⁻ τ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
        ENNReal.ofReal (ρ * Real.cos τ) * F (ρ * Real.sin τ) := by
  have himg : (fun τ => ρ * Real.sin τ) '' Ioo (-(Real.pi / 2)) (Real.pi / 2) = Ioo (-ρ) ρ := by
    ext x; constructor
    · rintro ⟨τ, ⟨h1, h2⟩, rfl⟩
      have ha : Real.sin τ < 1 := by
        have := Real.strictMonoOn_sin ⟨h1.le, h2.le⟩ ⟨by linarith [Real.pi_pos], le_refl _⟩ h2
        rwa [Real.sin_pi_div_two] at this
      have hb : -1 < Real.sin τ := by
        have := Real.strictMonoOn_sin ⟨le_refl _, by linarith [Real.pi_pos]⟩ ⟨h1.le, h2.le⟩ h1
        rwa [Real.sin_neg, Real.sin_pi_div_two] at this
      constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      have ha : -1 < x / ρ := by rw [lt_div_iff₀ hρ]; linarith
      have hb : x / ρ < 1 := by rw [div_lt_one hρ]; exact h2
      refine ⟨Real.arcsin (x / ρ), ⟨Real.neg_pi_div_two_lt_arcsin.2 ha,
        Real.arcsin_lt_pi_div_two.2 hb⟩, ?_⟩
      show ρ * Real.sin (Real.arcsin (x / ρ)) = x
      rw [Real.sin_arcsin ha.le hb.le]; field_simp
  have hder : ∀ τ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivWithinAt (fun τ => ρ * Real.sin τ) (ρ * Real.cos τ)
        (Ioo (-(Real.pi / 2)) (Real.pi / 2)) τ :=
    fun τ _ => ((Real.hasDerivAt_sin τ).const_mul ρ).hasDerivWithinAt
  have hinj : InjOn (fun τ => ρ * Real.sin τ) (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
    intro s hs t ht h
    have : Real.sin s = Real.sin t := mul_left_cancel₀ hρ.ne' h
    exact Real.strictMonoOn_sin.injOn ⟨hs.1.le, hs.2.le⟩ ⟨ht.1.le, ht.2.le⟩ this
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hder hinj]
  refine setLIntegral_congr_fun measurableSet_Ioo fun τ hτ => ?_
  rw [abs_of_pos (mul_pos hρ (Real.cos_pos_of_mem_Ioo hτ))]

/-- A coordinate of a uniform point of the sphere is uniform on the interval from -1 to 1. -/
lemma hb_std (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ u : S2, g ((u : E3) 1) ∂surfaceMeasure = ENNReal.ofReal (2 * Real.pi) * ∫⁻ t in Ioo (-1 : ℝ) 1, g t := by
  have hG : Measurable (fun v : E3 => g (v 1)) := hg.comp (by fun_prop)
  rw [star _ hG]
  simp only [vec_one]
  rw [← lintegral_indicator measurableSet_disc, Measure.volume_eq_prod, lintegral_prod]
  swap
  · refine Measurable.aemeasurable (Measurable.indicator ?_ measurableSet_disc)
    exact ((hg.comp measurable_fst).add (hg.comp measurable_fst)).div
      measurable_hgt.ennreal_ofReal
  have h : ∀ y : ℝ, ∫⁻ z : ℝ, disc.indicator
      (fun w : ℝ × ℝ => (g w.1 + g w.1) / ENNReal.ofReal (hgt w)) (y, z) =
      (Ioo (-1 : ℝ) 1).indicator (fun y => ENNReal.ofReal (2 * Real.pi) * g y) y := by
    intro y
    by_cases hy : y ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem hy]
      have hA2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      set A := Real.sqrt (1 - y ^ 2) with hA
      have hApos : 0 < A := Real.sqrt_pos.2 hA2
      have hAsq : A ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hA2.le
      have e1 : ∀ z : ℝ, disc.indicator
          (fun w : ℝ × ℝ => (g w.1 + g w.1) / ENNReal.ofReal (hgt w)) (y, z) =
          (Ioo (-A) A).indicator
            (fun z => (g y + g y) / ENNReal.ofReal (Real.sqrt (1 - y ^ 2 - z ^ 2))) z := by
        intro z
        by_cases hz : z ∈ Ioo (-A) A
        · have : (y, z) ∈ disc := by
            show y ^ 2 + z ^ 2 < 1
            nlinarith [hz.1, hz.2]
          rw [indicator_of_mem hz, indicator_of_mem this]; rfl
        · have : (y, z) ∉ disc := by
            intro hd
            have hd' : y ^ 2 + z ^ 2 < 1 := hd
            exact hz (abs_lt.1 (abs_lt_of_sq_lt_sq (by rw [hAsq]; linarith) hApos.le))
          rw [indicator_of_notMem hz, indicator_of_notMem this]
      simp_rw [e1]
      rw [lintegral_indicator measurableSet_Ioo, lsub A hApos]
      have e2 : ∀ τ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
          ENNReal.ofReal (A * Real.cos τ) *
            ((g y + g y) / ENNReal.ofReal (Real.sqrt (1 - y ^ 2 - (A * Real.sin τ) ^ 2))) =
          g y + g y := by
        intro τ hτ
        have hc := Real.cos_pos_of_mem_Ioo hτ
        rw [show 1 - y ^ 2 - (A * Real.sin τ) ^ 2 = (A * Real.cos τ) ^ 2 by
          rw [← hAsq]; nlinarith [Real.sin_sq_add_cos_sq τ], Real.sqrt_sq (by positivity)]
        rw [ENNReal.mul_div_cancel (by simpa using mul_pos hApos hc) ENNReal.ofReal_ne_top]
      rw [setLIntegral_congr_fun measurableSet_Ioo e2, setLIntegral_const, Real.volume_Ioo,
        show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring, ← two_mul,
        ENNReal.ofReal_mul (by norm_num)]
      simp only [ENNReal.ofReal_ofNat]
      ring
    · rw [indicator_of_notMem hy]
      have : ∀ z : ℝ, (y, z) ∉ disc := by
        intro z hd
        have hd' : y ^ 2 + z ^ 2 < 1 := hd
        exact hy (abs_lt.1 (abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg z]) zero_le_one))
      simp [this]
  simp_rw [h]
  rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- The inner product of a uniform point with a fixed unit vector is uniform on the
interval from -1 to 1. -/
lemma hb (n : E3) (hn : ‖n‖ = 1) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ u : S2, g (inner ℝ n (u : E3)) ∂surfaceMeasure =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ t in Ioo (-1 : ℝ) 1, g t := by
  have he : ‖n‖ = ‖vec 0 1 0‖ := by rw [hn, norm_vec]; simp
  let R : E3 ≃ₗᵢ[ℝ] E3 := (ℝ ∙ (n - vec 0 1 0))ᗮ.reflection
  have hR : R n = vec 0 1 0 := Submodule.reflection_sub he
  have hG : Measurable (fun v : E3 => g (v 1)) := hg.comp (by fun_prop)
  rw [← hb_std g hg, ← rot R _ hG]
  congr 1; funext u; congr 1
  rw [← R.inner_map_map, hR, inner_vec]; simp

lemma abs_integral (D l : ℝ) (hl : 0 < l) (hD : |D| ≤ l) :
    ∫ t in (-1 : ℝ)..1, |D - l * t| = (l ^ 2 + D ^ 2) / l := by
  have hh1 : -1 ≤ D / l := by rw [le_div_iff₀ hl]; linarith [neg_abs_le D]
  have hh2 : D / l ≤ 1 := by rw [div_le_one hl]; linarith [le_abs_self D]
  have c : Continuous (fun t : ℝ => |D - l * t|) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := D / l)
    (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
  have e1 : ∫ t in (-1 : ℝ)..(D / l), |D - l * t| = ∫ t in (-1 : ℝ)..(D / l), (D - l * t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hh1] at ht
    have : l * t ≤ D := by have := (le_div_iff₀ hl).1 ht.2; linarith
    exact abs_of_nonneg (by linarith)
  have e2 : ∫ t in (D / l)..(1 : ℝ), |D - l * t| = ∫ t in (D / l)..(1 : ℝ), (l * t - D) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hh2] at ht
    have : D ≤ l * t := by have := (div_le_iff₀ hl).1 ht.1; linarith
    show |D - l * t| = l * t - D
    rw [abs_of_nonpos (by linarith)]; ring
  rw [e1, e2]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  have i1 : ∀ a b : ℝ, ∫ t in a..b, l * t = l * ((b ^ 2 - a ^ 2) / 2) := by
    intro a b; rw [intervalIntegral.integral_const_mul, integral_id]
  rw [i1, i1]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

/-- Mean of |D - ⟨N, d⟩| over the sphere. -/
lemma hb_abs (N : E3) (D : ℝ) (hD : |D| ≤ ‖N‖) :
    ∫⁻ d : S2, ENNReal.ofReal |D - inner ℝ N (d : E3)| ∂surfaceMeasure =
      ENNReal.ofReal (2 * Real.pi * ((‖N‖ ^ 2 + D ^ 2) / ‖N‖)) := by
  by_cases hN : N = 0
  · subst hN
    have : D = 0 := by simpa using hD
    simp [this]
  have hl : 0 < ‖N‖ := norm_pos_iff.2 hN
  have hn : ‖(‖N‖⁻¹ • N)‖ = 1 := by rw [norm_smul, norm_inv, norm_norm]; field_simp
  have hg : Measurable (fun t : ℝ => ENNReal.ofReal |D - ‖N‖ * t|) := by fun_prop
  have h := hb (‖N‖⁻¹ • N) hn _ hg
  have e : ∀ d : S2, ENNReal.ofReal |D - ‖N‖ * inner ℝ (‖N‖⁻¹ • N) (d : E3)| =
      ENNReal.ofReal |D - inner ℝ N (d : E3)| := by
    intro d
    rw [real_inner_smul_left]; congr 3; field_simp
  simp_rw [e] at h
  rw [h, lint_Ioo _ (by fun_prop) (fun _ => abs_nonneg _) _ _ (by norm_num),
    abs_integral D ‖N‖ hl hD, ← ENNReal.ofReal_mul (by positivity)]

/-- Integration in the plane along the lines through the origin. -/
lemma polar2 (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ v, f v = 2⁻¹ * ∫⁻ ω in Ioo (-Real.pi) Real.pi, ∫⁻ q : ℝ,
      ENNReal.ofReal |q| * f (q * Real.cos ω, q * Real.sin ω) := by
  have hneg : ∫⁻ v, f (-v) = ∫⁻ v, f v :=
    (Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))).lintegral_comp hf
  have hfn : Measurable (fun v : ℝ × ℝ => f (-v)) := hf.comp measurable_neg
  have hsum : ∫⁻ v, (f v + f (-v)) = (∫⁻ v, f v) + ∫⁻ v, f v := by
    rw [lintegral_add_left hf, hneg]
  have hps : Measurable (fun p : ℝ × ℝ => polarCoord.symm p) := by
    have : (fun p : ℝ × ℝ => polarCoord.symm p) =
        fun p => (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := by
      funext p; exact polarCoord_symm_apply p
    rw [this]; fun_prop
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 • (f (polarCoord.symm p) + f (-polarCoord.symm p))) :=
    (measurable_fst.ennreal_ofReal).smul ((hf.comp hps).add (hfn.comp hps))
  have h2 := lintegral_comp_polarCoord_symm (fun v => f v + f (-v))
  rw [hsum, polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ hmeas.aemeasurable, lintegral_lintegral_swap hmeas.aemeasurable] at h2
  have h3 : ∀ ω : ℝ, ∫⁻ q : ℝ, ENNReal.ofReal |q| * f (q * Real.cos ω, q * Real.sin ω) =
      ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal q •
        (f (polarCoord.symm (q, ω)) + f (-polarCoord.symm (q, ω))) := by
    intro ω
    rw [lintegral_split_neg _ (by
      exact (measurable_id.abs.ennreal_ofReal).mul (hf.comp (by fun_prop)))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun q hq => ?_
    have hq' : (0 : ℝ) < q := hq
    simp only [polarCoord_symm_apply, abs_neg, abs_of_pos hq', smul_eq_mul, Prod.neg_mk, neg_mul]
    rw [mul_add]
  simp_rw [h3]
  rw [h2, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul,
    Measure.volume_eq_prod]

/-- The function of the third vertex left after the fourth vertex is integrated. -/
noncomputable def Phi (m v1 v2 : ℝ) : ℝ :=
  (v1 ^ 2 + v2 ^ 2 + m ^ 2 * v1 ^ 2) / Real.sqrt (v1 ^ 2 + v2 ^ 2)

lemma Phi_polar (m q ω : ℝ) :
    Phi m (q * Real.cos ω) (q * Real.sin ω) = |q| * (1 + m ^ 2 * Real.cos ω ^ 2) := by
  unfold Phi
  have h : (q * Real.cos ω) ^ 2 + (q * Real.sin ω) ^ 2 = q ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq ω]
  rw [h, Real.sqrt_sq_eq_abs]
  by_cases hq : q = 0
  · simp [hq]
  have : |q| ≠ 0 := abs_ne_zero.2 hq
  field_simp
  rw [← sq_abs q]

lemma int_sin_sub (ρ lam : ℝ) :
    ∫ τ in (-(Real.pi / 2))..(Real.pi / 2), (ρ * Real.sin τ - lam) ^ 2 =
      Real.pi * (ρ ^ 2 / 2 + lam ^ 2) := by
  have e : ∀ τ : ℝ, (ρ * Real.sin τ - lam) ^ 2 =
      ρ ^ 2 * Real.sin τ ^ 2 - 2 * ρ * lam * Real.sin τ + lam ^ 2 := fun τ => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sin_sq,
    integral_sin, intervalIntegral.integral_const]
  simp only [Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two, smul_eq_mul]
  ring

lemma int_cos_poly (A B C : ℝ) :
    ∫ ω in (-Real.pi)..Real.pi, (A + B * Real.cos ω ^ 2 + C * Real.cos ω ^ 4) =
      Real.pi * (2 * A + B + 3 / 4 * C) := by
  have h2 : ∫ ω in (-Real.pi)..Real.pi, Real.cos ω ^ 2 = Real.pi := by
    rw [integral_cos_sq]; simp
  have h4 : ∫ ω in (-Real.pi)..Real.pi, Real.cos ω ^ 4 = 3 / 4 * Real.pi := by
    have := integral_cos_pow (a := -Real.pi) (b := Real.pi) 2
    rw [show (2 + 2 : ℕ) = 4 by rfl, h2] at this
    rw [this]; simp; ring
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h2, h4,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

/-- The integral over the third vertex, in standard position. -/
lemma std_c (L m : ℝ) (hL : 0 ≤ L) (hm0 : 0 ≤ m) (hm1 : m < 1) :
    ∫⁻ c : S2, ENNReal.ofReal (2 * Real.pi * L * Phi m ((c : E3) 1) ((c : E3) 2 - m)) ∂surfaceMeasure =
      ENNReal.ofReal (4 * Real.pi ^ 3 * L * (1 / 2 + m ^ 2 / 2 - m ^ 4 / 16)) := by
  have hpi := Real.pi_pos
  have hG : Measurable (fun v : E3 => ENNReal.ofReal (2 * Real.pi * L * Phi m (v 1) (v 2 - m))) := by
    unfold Phi; fun_prop
  rw [star _ hG]
  simp only [vec_one, vec_two]
  set Hc : ℝ × ℝ → ℝ≥0∞ := fun w =>
    (ENNReal.ofReal (2 * Real.pi * L * Phi m w.1 (w.2 - m)) +
      ENNReal.ofReal (2 * Real.pi * L * Phi m w.1 (w.2 - m))) / ENNReal.ofReal (hgt w) with hHc
  have hHcm : Measurable Hc := by
    simp only [hHc]; unfold Phi
    exact Measurable.div (by fun_prop) measurable_hgt.ennreal_ofReal
  have hfm : Measurable (fun v : ℝ × ℝ => disc.indicator Hc (v + (0, m))) :=
    (hHcm.indicator measurableSet_disc).comp (by fun_prop)
  rw [← lintegral_indicator measurableSet_disc,
    ← lintegral_add_right_eq_self (disc.indicator Hc) ((0, m) : ℝ × ℝ), polar2 _ hfm]
  have hin : ∀ ω : ℝ, ∫⁻ q : ℝ, ENNReal.ofReal |q| *
      disc.indicator Hc ((q * Real.cos ω, q * Real.sin ω) + (0, m)) =
      ENNReal.ofReal (4 * Real.pi ^ 2 * L *
        (1 / 2 + m ^ 2 + (m ^ 4 - m ^ 2) * Real.cos ω ^ 2 + (-(3 / 2) * m ^ 4) * Real.cos ω ^ 4)) := by
    intro ω
    have hsc := Real.sin_sq_add_cos_sq ω
    set s := Real.sin ω
    set c := Real.cos ω
    have hc1 : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
    have hρ2 : 0 < 1 - m ^ 2 * c ^ 2 := by nlinarith [sq_nonneg c, sq_nonneg m]
    set ρ := Real.sqrt (1 - m ^ 2 * c ^ 2) with hρ
    have hρpos : 0 < ρ := Real.sqrt_pos.2 hρ2
    have hρsq : ρ ^ 2 = 1 - m ^ 2 * c ^ 2 := Real.sq_sqrt hρ2.le
    set k := 2 * Real.pi * L * (1 + m ^ 2 * c ^ 2) with hk
    have hk0 : 0 ≤ k := by positivity
    let g : ℝ → ℝ≥0∞ := (Ioo (-ρ) ρ).indicator (fun x => ENNReal.ofReal |x - m * s| *
      ((ENNReal.ofReal (k * |x - m * s|) + ENNReal.ofReal (k * |x - m * s|)) /
        ENNReal.ofReal (Real.sqrt (ρ ^ 2 - x ^ 2))))
    have e1 : ∀ q : ℝ, ENNReal.ofReal |q| * disc.indicator Hc ((q * c, q * s) + (0, m)) =
        g (q + m * s) := by
      intro q
      have hid : 1 - (q * c) ^ 2 - (q * s + m) ^ 2 = ρ ^ 2 - (q + m * s) ^ 2 := by
        rw [hρsq]; linear_combination (m ^ 2 - q ^ 2) * hsc
      by_cases hq : q + m * s ∈ Ioo (-ρ) ρ
      · have hd : ((q * c, q * s) + (0, m) : ℝ × ℝ) ∈ disc := by
          show (q * c + 0) ^ 2 + (q * s + m) ^ 2 < 1
          have : (q + m * s) ^ 2 < ρ ^ 2 := by
            rw [sq_lt_sq, abs_of_pos hρpos]; exact abs_lt.2 hq
          nlinarith
        simp only [g]
        rw [indicator_of_mem hq, indicator_of_mem hd]
        simp only [hHc, hgt, Prod.fst_add, Prod.snd_add, add_zero, add_sub_cancel_right]
        rw [Phi_polar, hid, show 2 * Real.pi * L * (|q| * (1 + m ^ 2 * Real.cos ω ^ 2)) = k * |q| by
          simp only [hk, c]; ring]
      · have hd : ((q * c, q * s) + (0, m) : ℝ × ℝ) ∉ disc := by
          intro hd
          have hd' : (q * c + 0) ^ 2 + (q * s + m) ^ 2 < 1 := hd
          apply hq
          refine abs_lt.1 (abs_lt_of_sq_lt_sq ?_ hρpos.le)
          nlinarith
        simp only [g]
        rw [indicator_of_notMem hq, indicator_of_notMem hd, mul_zero]
    simp_rw [e1]
    rw [lintegral_add_right_eq_self g (m * s)]
    simp only [g]
    rw [lintegral_indicator measurableSet_Ioo, lsub ρ hρpos]
    have e2 : ∀ τ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
        ENNReal.ofReal (ρ * Real.cos τ) * (ENNReal.ofReal |ρ * Real.sin τ - m * s| *
          ((ENNReal.ofReal (k * |ρ * Real.sin τ - m * s|) +
            ENNReal.ofReal (k * |ρ * Real.sin τ - m * s|)) /
            ENNReal.ofReal (Real.sqrt (ρ ^ 2 - (ρ * Real.sin τ) ^ 2)))) =
        ENNReal.ofReal (2 * k * (ρ * Real.sin τ - m * s) ^ 2) := by
      intro τ hτ
      have hc := Real.cos_pos_of_mem_Ioo hτ
      have hpos : 0 < ρ * Real.cos τ := mul_pos hρpos hc
      rw [show ρ ^ 2 - (ρ * Real.sin τ) ^ 2 = (ρ * Real.cos τ) ^ 2 by
        nlinarith [Real.sin_sq_add_cos_sq τ], Real.sqrt_sq hpos.le, ENNReal.div_eq_inv_mul,
        mul_left_comm, ← mul_assoc (ENNReal.ofReal (ρ * Real.cos τ)),
        ENNReal.mul_inv_cancel (by simpa using hpos) ENNReal.ofReal_ne_top, one_mul,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (abs_nonneg _)]
      congr 1
      rw [← sq_abs (ρ * Real.sin τ - m * s)]; ring
    rw [setLIntegral_congr_fun measurableSet_Ioo e2,
      lint_Ioo _ (by fun_prop) (fun τ => by positivity) _ _ (by linarith),
      intervalIntegral.integral_const_mul, int_sin_sub]
    congr 1
    have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
    simp only [hk]
    rw [hρsq, mul_pow, hs2]; ring
  simp_rw [hin]
  rw [lint_Ioo _ (by fun_prop) (fun ω => by
      have hc1 : Real.cos ω ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq ω, sq_nonneg (Real.sin ω)]
      have : 0 ≤ 1 / 2 + m ^ 2 + (m ^ 4 - m ^ 2) * Real.cos ω ^ 2 +
          (-(3 / 2) * m ^ 4) * Real.cos ω ^ 4 := by
        have h1 : 0 ≤ Real.cos ω ^ 2 := sq_nonneg _
        have hm2 : m ^ 2 < 1 := by nlinarith
        nlinarith [mul_nonneg h1 (sq_nonneg m), mul_nonneg (sq_nonneg (m ^ 2)) h1,
          mul_nonneg (mul_nonneg (sq_nonneg (m ^ 2)) h1) (sub_nonneg.2 hc1), sq_nonneg (m ^ 2)]
      positivity) _ _ (by linarith),
    intervalIntegral.integral_const_mul, int_cos_poly,
    show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹) by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

instance : IsFiniteMeasure surfaceMeasure := by unfold surfaceMeasure; infer_instance

/-- The determinant in the volume formula. -/
noncomputable def det3 (a b c d : E3) : ℝ :=
  Matrix.det (Matrix.of ![fun i => a i - d i, fun i => b i - d i, fun i => c i - d i])

lemma det3_eq (a b c d : E3) : det3 a b c d =
    (a 0 - d 0) * (b 1 - d 1) * (c 2 - d 2) - (a 0 - d 0) * (b 2 - d 2) * (c 1 - d 1)
    - (a 1 - d 1) * (b 0 - d 0) * (c 2 - d 2) + (a 1 - d 1) * (b 2 - d 2) * (c 0 - d 0)
    + (a 2 - d 2) * (b 0 - d 0) * (c 1 - d 1) - (a 2 - d 2) * (b 1 - d 1) * (c 0 - d 0) := by
  unfold det3; rw [Matrix.det_fin_three]; simp

lemma continuous_det3 :
    Continuous (fun p : E3 × E3 × E3 × E3 => det3 p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  simp_rw [det3_eq]; fun_prop

lemma inner_coord (x y : E3) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [← vec_eta x, inner_vec]; simp

/-- The Gram determinant of three vectors. -/
noncomputable def gram (x y z : E3) : ℝ :=
  inner ℝ x x * (inner ℝ y y * inner ℝ z z - inner ℝ y z * inner ℝ z y)
  - inner ℝ x y * (inner ℝ y x * inner ℝ z z - inner ℝ y z * inner ℝ z x)
  + inner ℝ x z * (inner ℝ y x * inner ℝ z y - inner ℝ y y * inner ℝ z x)

lemma det3_sq (a b c d : E3) : det3 a b c d ^ 2 = gram (a - d) (b - d) (c - d) := by
  rw [det3_eq, gram]
  simp only [inner_coord, PiLp.sub_apply]
  ring

lemma abs_det3_map (R : E3 ≃ₗᵢ[ℝ] E3) (a b c d : E3) :
    |det3 (R a) (R b) (R c) (R d)| = |det3 a b c d| := by
  rw [← sq_eq_sq_iff_abs_eq_abs, det3_sq, det3_sq, gram, gram]
  simp only [← map_sub, LinearIsometryEquiv.inner_map_map]

lemma measurable_inner_int (A B : E3) :
    Measurable (fun c : E3 => ∫⁻ d : S2, ENNReal.ofReal |det3 A B c d| ∂surfaceMeasure) := by
  have : Measurable (fun p : E3 × S2 => ENNReal.ofReal |det3 A B p.1 p.2|) := by
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    have h : Continuous (fun p : E3 × S2 => det3 A B p.1 p.2) := by
      simp_rw [det3_eq]; fun_prop
    exact continuous_abs.comp h
  exact this.lintegral_prod_right'

/-- The integral over the third and fourth vertex. -/
noncomputable def K2 (a b : E3) : ℝ≥0∞ :=
  ∫⁻ c : S2, ∫⁻ d : S2, ENNReal.ofReal |det3 a b c d| ∂surfaceMeasure ∂surfaceMeasure

lemma K2_map (R : E3 ≃ₗᵢ[ℝ] E3) (a b : E3) : K2 (R a) (R b) = K2 a b := by
  unfold K2
  rw [← rot R _ (measurable_inner_int (R a) (R b))]
  congr 1; funext c
  have hm : Measurable (fun d : E3 => ENNReal.ofReal |det3 (R a) (R b) (R c) d|) := by
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    have h : Continuous (fun d : E3 => det3 (R a) (R b) (R c) d) := by
      simp_rw [det3_eq]; fun_prop
    exact continuous_abs.comp h
  rw [← rot R _ hm]
  simp_rw [abs_det3_map]

/-- The integral over the fourth vertex, in standard position. -/
lemma std_d (L m : ℝ) (hL : 0 ≤ L) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (c : E3) :
    ∫⁻ d : S2, ENNReal.ofReal |det3 (vec (-L / 2) 0 m) (vec (L / 2) 0 m) c d| ∂surfaceMeasure =
      ENNReal.ofReal (2 * Real.pi * L * Phi m (c 1) (c 2 - m)) := by
  set N : E3 := vec 0 (L * (m - c 2)) (L * c 1) with hN
  set D : ℝ := L * m * c 1 with hDdef
  set s := Real.sqrt (c 1 ^ 2 + (c 2 - m) ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hssq : s ^ 2 = c 1 ^ 2 + (c 2 - m) ^ 2 := Real.sq_sqrt (by positivity)
  have e : ∀ d : S2, det3 (vec (-L / 2) 0 m) (vec (L / 2) 0 m) c d = D - inner ℝ N (d : E3) := by
    intro d
    rw [det3_eq, hN, inner_vec]
    simp only [vec_zero, vec_one, vec_two, hDdef]
    ring
  have hnorm : ‖N‖ = L * s := by
    rw [hN, norm_vec, hs, ← Real.sqrt_sq hL, ← Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL]
    congr 1; ring
  have hD : |D| ≤ ‖N‖ := by
    rw [hnorm, hDdef, abs_mul, abs_mul, abs_of_nonneg hL, abs_of_nonneg hm0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hL
    have h1 : |c 1| ≤ s := Real.abs_le_sqrt (by nlinarith [sq_nonneg (c 2 - m)])
    nlinarith [abs_nonneg (c 1)]
  simp_rw [e]
  rw [hb_abs N D hD, hnorm]
  congr 1
  unfold Phi
  rw [← hs]
  by_cases hL0 : L = 0
  · simp [hL0, hDdef]
  by_cases hs00 : s = 0
  · simp [hs00]
  rw [hDdef]
  field_simp
  rw [hssq]

lemma exists_std (a b : E3) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
    ∃ R : E3 ≃ₗᵢ[ℝ] E3, R a = vec (-‖b - a‖ / 2) 0 (Real.sqrt (1 - ‖b - a‖ ^ 2 / 4)) ∧
      R b = vec (‖b - a‖ / 2) 0 (Real.sqrt (1 - ‖b - a‖ ^ 2 / 4)) := by
  set L := ‖b - a‖ with hLdef
  have hL : 0 < L := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hab))
  have he : ‖L⁻¹ • (b - a)‖ = ‖vec 1 0 0‖ := by
    rw [norm_smul, norm_inv, norm_norm, norm_vec, ← hLdef, inv_mul_cancel₀ hL.ne']; simp
  let R1 : E3 ≃ₗᵢ[ℝ] E3 := (ℝ ∙ (L⁻¹ • (b - a) - vec 1 0 0))ᗮ.reflection
  have hR1 : R1 (L⁻¹ • (b - a)) = vec 1 0 0 := Submodule.reflection_sub he
  have hsub : R1 b - R1 a = vec L 0 0 := by
    have := congrArg (fun v => L • v) hR1
    simp only [map_smul, smul_smul, mul_inv_cancel₀ hL.ne', one_smul, map_sub, smul_vec] at this
    simpa using this
  have h0 : R1 b 0 = R1 a 0 + L := by
    have := congrArg (fun v : E3 => v 0) hsub; simp at this; linarith
  have h1 : R1 b 1 = R1 a 1 := by
    have := congrArg (fun v : E3 => v 1) hsub; simp at this; linarith
  have h2 : R1 b 2 = R1 a 2 := by
    have := congrArg (fun v : E3 => v 2) hsub; simp at this; linarith
  have na : R1 a 0 ^ 2 + R1 a 1 ^ 2 + R1 a 2 ^ 2 = 1 := by
    rw [← norm_sq_vec, vec_eta, LinearIsometryEquiv.norm_map, ha]; norm_num
  have nb : R1 b 0 ^ 2 + R1 b 1 ^ 2 + R1 b 2 ^ 2 = 1 := by
    rw [← norm_sq_vec, vec_eta, LinearIsometryEquiv.norm_map, hb]; norm_num
  rw [h0, h1, h2] at nb
  have hx : R1 a 0 = -L / 2 := by
    have : L * (2 * R1 a 0 + L) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hL.ne'
    · linarith
  have hyz : R1 a 1 ^ 2 + R1 a 2 ^ 2 = 1 - L ^ 2 / 4 := by rw [hx] at na; nlinarith
  set m := Real.sqrt (1 - L ^ 2 / 4) with hm
  have hmsq : m ^ 2 = 1 - L ^ 2 / 4 := Real.sq_sqrt (by nlinarith [sq_nonneg (R1 a 1), sq_nonneg (R1 a 2)])
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  set u : E3 := vec 0 (R1 a 1) (R1 a 2) with hu
  have he2 : ‖u‖ = ‖vec 0 0 m‖ := by
    rw [hu, norm_vec, norm_vec]
    congr 1; rw [hmsq]; nlinarith
  let R2 : E3 ≃ₗᵢ[ℝ] E3 := (ℝ ∙ (u - vec 0 0 m))ᗮ.reflection
  have hR2u : R2 u = vec 0 0 m := Submodule.reflection_sub he2
  have hR2e : R2 (vec 1 0 0) = vec 1 0 0 := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm, inner_vec]
    simp [hu]
  have ea : R1 a = (-L / 2) • vec 1 0 0 + u := by
    rw [← vec_eta (R1 a), hx, hu, smul_vec]
    ext i; fin_cases i <;> simp
  have eb : R1 b = (L / 2) • vec 1 0 0 + u := by
    rw [← vec_eta (R1 b), h0, h1, h2, hx, hu, smul_vec]
    ext i; fin_cases i <;> simp <;> ring
  refine ⟨R1.trans R2, ?_, ?_⟩
  · show R2 (R1 a) = _
    rw [ea, map_add, map_smul, hR2u, hR2e, smul_vec]
    ext i; fin_cases i <;> simp
  · show R2 (R1 b) = _
    rw [eb, map_add, map_smul, hR2u, hR2e, smul_vec]
    ext i; fin_cases i <;> simp

/-- The integral over the third and fourth vertex depends only on the distance of the
first two. -/
lemma K2_eq (a b : E3) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    K2 a b = ENNReal.ofReal (4 * Real.pi ^ 3 * ‖b - a‖ *
      (1 / 2 + (1 - ‖b - a‖ ^ 2 / 4) / 2 - (1 - ‖b - a‖ ^ 2 / 4) ^ 2 / 16)) := by
  by_cases hab : a = b
  · subst hab
    have : ∀ c d : E3, det3 a a c d = 0 := by
      intro c d; rw [det3_eq]; ring
    simp [K2, this]
  obtain ⟨R, hRa, hRb⟩ := exists_std a b ha hb hab
  set L := ‖b - a‖ with hLdef
  have hL : 0 < L := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hab))
  have hL2 : L ≤ 2 := by
    have := norm_sub_le b a; rw [ha, hb] at this; linarith
  have hq : 0 ≤ 1 - L ^ 2 / 4 := by nlinarith
  set m := Real.sqrt (1 - L ^ 2 / 4) with hm
  have hmsq : m ^ 2 = 1 - L ^ 2 / 4 := Real.sq_sqrt hq
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hm1 : m < 1 := by
    rw [hm, Real.sqrt_lt' one_pos]; nlinarith
  rw [← K2_map R a b, hRa, hRb]
  unfold K2
  simp_rw [std_d L m hL.le hm0 hm1.le]
  rw [std_c L m hL.le hm0 hm1, ← hmsq]
  congr 1; ring

lemma lint_Ioo' (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) (hab : a ≤ b)
    (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ∫⁻ t in Ioo a b, ENNReal.ofReal (f t) = ENNReal.ofReal (∫ t in a..b, f t) := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (hf.intervalIntegrable a b).1
      ((ae_restrict_iff' measurableSet_Ioc).2
        (Filter.Eventually.of_forall fun x hx => h0 x ⟨hx.1.le, hx.2⟩)),
    ← intervalIntegral.integral_of_le hab]

lemma int_outer :
    ∫ t in (-1 : ℝ)..1, Real.sqrt (2 - 2 * t) * (1 / 2 + (1 + t) / 4 - (1 + t) ^ 2 / 64) =
      64 / 35 := by
  let Gp : ℝ → ℝ := fun t => -(1 / 224) * t ^ 3 + 99 / 1120 * t ^ 2 + 517 / 1120 * t - 611 / 1120
  have hcont : ContinuousOn (fun t : ℝ => Real.sqrt (2 - 2 * t) * Gp t) (Icc (-1) 1) := by
    apply Continuous.continuousOn; simp only [Gp]; fun_prop
  have hder : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun t : ℝ => Real.sqrt (2 - 2 * t) * Gp t)
      (Real.sqrt (2 - 2 * t) * (1 / 2 + (1 + t) / 4 - (1 + t) ^ 2 / 64)) t := by
    intro t ht
    have hu : 0 < 2 - 2 * t := by linarith [ht.2]
    have hne : Real.sqrt (2 - 2 * t) ≠ 0 := (Real.sqrt_pos.2 hu).ne'
    have hss : Real.sqrt (2 - 2 * t) * Real.sqrt (2 - 2 * t) = 2 - 2 * t :=
      Real.mul_self_sqrt hu.le
    have h1 : HasDerivAt (fun t : ℝ => Real.sqrt (2 - 2 * t)) (-2 / (2 * Real.sqrt (2 - 2 * t))) t := by
      have := (((hasDerivAt_id t).const_mul 2).const_sub 2).sqrt hu.ne'
      simpa using this
    have h2 : HasDerivAt Gp (-(3 / 224) * t ^ 2 + 99 / 560 * t + 517 / 1120) t := by
      have := ((((hasDerivAt_pow 3 t).const_mul (-(1 / 224))).add
        ((hasDerivAt_pow 2 t).const_mul (99 / 1120))).add
        ((hasDerivAt_id t).const_mul (517 / 1120))).sub_const (611 / 1120)
      refine this.congr_deriv ?_
      simp; ring
    refine (h1.mul h2).congr_deriv ?_
    simp only [Gp]
    rw [div_mul_eq_mul_div, div_add' _ _ _ (by positivity), div_eq_iff (by positivity)]
    linear_combination (2 * (-(3 / 224) * t ^ 2 + 99 / 560 * t + 517 / 1120) -
      2 * (1 / 2 + (1 + t) / 4 - (1 + t) ^ 2 / 64)) * hss
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont hder
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [Gp]
  norm_num

/-- The integral over all four vertices. -/
lemma total :
    ∫⁻ a : S2, ∫⁻ b : S2, K2 a b ∂surfaceMeasure ∂surfaceMeasure =
      ENNReal.ofReal (4 * Real.pi) * (ENNReal.ofReal (2 * Real.pi) *
        ENNReal.ofReal (4 * Real.pi ^ 3 * (64 / 35))) := by
  have hpi := Real.pi_pos
  let kk : ℝ → ℝ := fun t => 4 * Real.pi ^ 3 *
    (Real.sqrt (2 - 2 * t) * (1 / 2 + (1 + t) / 4 - (1 + t) ^ 2 / 64))
  have hkk : Continuous kk := by simp only [kk]; fun_prop
  have h1 : ∀ a b : S2, K2 a b = ENNReal.ofReal (kk (inner ℝ (a : E3) (b : E3))) := by
    intro a b
    have ha : ‖(a : E3)‖ = 1 := by simp
    have hb : ‖(b : E3)‖ = 1 := by simp
    rw [K2_eq a b ha hb]
    have hsq : ‖(b : E3) - a‖ ^ 2 = 2 - 2 * inner ℝ (a : E3) (b : E3) := by
      rw [@norm_sub_sq_real, ha, hb, real_inner_comm]; ring
    have hn : ‖(b : E3) - a‖ = Real.sqrt (2 - 2 * inner ℝ (a : E3) (b : E3)) := by
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    congr 1
    simp only [kk]
    rw [hsq, hn]; ring
  have h2 : ∀ a : S2, ∫⁻ b : S2, K2 a b ∂surfaceMeasure =
      ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (4 * Real.pi ^ 3 * (64 / 35)) := by
    intro a
    have ha : ‖(a : E3)‖ = 1 := by simp
    simp_rw [h1]
    rw [hb (a : E3) ha (fun t => ENNReal.ofReal (kk t)) (ENNReal.measurable_ofReal.comp hkk.measurable),
      lint_Ioo' kk hkk _ _ (by norm_num)]
    · simp only [kk]
      rw [intervalIntegral.integral_const_mul, int_outer]
    · intro t ht
      simp only [kk]
      have : 0 ≤ 1 / 2 + (1 + t) / 4 - (1 + t) ^ 2 / 64 := by nlinarith [ht.1, ht.2]
      positivity
  simp_rw [h2]
  rw [lintegral_const]
  have h3 := hb_std (fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioo] at h3
  rw [h3, mul_comm]
  congr 1
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

lemma surface_total : surfaceMeasure univ = ENNReal.ofReal (4 * Real.pi) := by
  have h3 := hb_std (fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioo] at h3
  rw [h3, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

theorem first_three :
    IsProbabilityMeasure uniformSphere ∧
    Integrable (fun p : S2 × S2 × S2 × S2 =>
        tetrahedronVolume (p.1 : EuclideanSpace ℝ (Fin 3)) p.2.1 p.2.2.1 p.2.2.2)
      (uniformSphere.prod (uniformSphere.prod (uniformSphere.prod uniformSphere))) ∧
    ∫ p : S2 × S2 × S2 × S2,
        tetrahedronVolume (p.1 : EuclideanSpace ℝ (Fin 3)) p.2.1 p.2.2.1 p.2.2.2
      ∂(uniformSphere.prod (uniformSphere.prod (uniformSphere.prod uniformSphere))) =
      4 * Real.pi / 105 := by
  have hpi := Real.pi_pos
  have h4pi : (0 : ℝ) < 4 * Real.pi := by positivity
  have hprob : IsProbabilityMeasure uniformSphere := by
    refine ⟨?_⟩
    rw [uniformSphere, Measure.smul_apply, smul_eq_mul, surface_total]
    exact ENNReal.inv_mul_cancel (by simpa using h4pi) ENNReal.ofReal_ne_top
  have hc0 : (surfaceMeasure univ)⁻¹ = ENNReal.ofReal ((4 * Real.pi)⁻¹) := by
    rw [surface_total, ENNReal.ofReal_inv_of_pos h4pi]
  have hc0top : (surfaceMeasure univ)⁻¹ ≠ ⊤ := by rw [hc0]; exact ENNReal.ofReal_ne_top
  have hdet : Continuous (fun p : S2 × S2 × S2 × S2 =>
      det3 (p.1 : E3) p.2.1 p.2.2.1 p.2.2.2) := by
    simp_rw [det3_eq]; fun_prop
  have hcont : Continuous (fun p : S2 × S2 × S2 × S2 =>
      tetrahedronVolume (p.1 : E3) p.2.1 p.2.2.1 p.2.2.2) :=
    (continuous_abs.comp hdet).div_const 6
  refine ⟨hprob, hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun p => by unfold tetrahedronVolume; positivity)
    hcont.aestronglyMeasurable]
  set F : S2 × S2 × S2 × S2 → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (tetrahedronVolume (p.1 : E3) p.2.1 p.2.2.1 p.2.2.2) with hFdef
  have hF : Measurable F := ENNReal.measurable_ofReal.comp hcont.measurable
  have hFe : ∀ a b c d : S2, F (a, b, c, d) =
      ENNReal.ofReal 6⁻¹ * ENNReal.ofReal |det3 (a : E3) b c d| := by
    intro a b c d
    show ENNReal.ofReal (|det3 (a : E3) b c d| / 6) = _
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have h1 : ∀ a b c : S2, ∫⁻ d, F (a, b, c, d) ∂uniformSphere =
      (surfaceMeasure univ)⁻¹ * (ENNReal.ofReal 6⁻¹ * ∫⁻ d : S2, ENNReal.ofReal |det3 (a : E3) b c d| ∂surfaceMeasure) := by
    intro a b c
    simp_rw [hFe]
    rw [uniformSphere, lintegral_smul_measure, smul_eq_mul,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h2 : ∀ a b : S2, ∫⁻ q, F (a, b, q) ∂(uniformSphere.prod uniformSphere) =
      (surfaceMeasure univ)⁻¹ ^ 2 * (ENNReal.ofReal 6⁻¹ * K2 a b) := by
    intro a b
    rw [lintegral_prod (fun q : S2 × S2 => F (a, b, q)) (hF.comp (by fun_prop :
      Measurable (fun q : S2 × S2 => (a, b, q)))).aemeasurable]
    simp_rw [h1]
    rw [uniformSphere, lintegral_smul_measure, smul_eq_mul,
      lintegral_const_mul' _ _ hc0top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, K2]
    ring
  have h3 : ∀ a : S2, ∫⁻ q, F (a, q) ∂(uniformSphere.prod (uniformSphere.prod uniformSphere)) =
      (surfaceMeasure univ)⁻¹ ^ 3 * (ENNReal.ofReal 6⁻¹ * ∫⁻ b : S2, K2 a b ∂surfaceMeasure) := by
    intro a
    rw [lintegral_prod (fun q : S2 × S2 × S2 => F (a, q)) (hF.comp (by fun_prop :
      Measurable (fun q : S2 × S2 × S2 => (a, q)))).aemeasurable]
    simp_rw [h2]
    rw [uniformSphere, lintegral_smul_measure, smul_eq_mul,
      lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc0top),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    ring
  have h4 : ∫⁻ p, F p ∂(uniformSphere.prod (uniformSphere.prod (uniformSphere.prod uniformSphere))) =
      (surfaceMeasure univ)⁻¹ ^ 4 * (ENNReal.ofReal 6⁻¹ * ∫⁻ a : S2, ∫⁻ b : S2, K2 a b ∂surfaceMeasure ∂surfaceMeasure) := by
    rw [lintegral_prod _ hF.aemeasurable]
    simp_rw [h3]
    rw [uniformSphere, lintegral_smul_measure, smul_eq_mul,
      lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc0top),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    ring
  rw [h4, total, hc0, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  field_simp
  ring

/-- The antipodal map of the sphere. -/
noncomputable def antip (a : S2) : S2 := ⟨-(a : E3), by simp⟩

lemma measurable_antip : Measurable antip := by
  unfold antip; exact (measurable_subtype_coe.neg).subtype_mk

lemma map_antip : Measure.map antip surfaceMeasure = surfaceMeasure := by
  ext s hs
  rw [Measure.map_apply measurable_antip hs]
  have hemb : MeasurableEmbedding (Subtype.val : S2 → E3) :=
    MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet
  let G : E3 → ℝ≥0∞ := (Subtype.val '' s).indicator 1
  have hG : Measurable G := measurable_one.indicator (hemb.measurableSet_image.2 hs)
  have h := rot (LinearIsometryEquiv.neg ℝ) G hG
  have e1 : ∀ u : S2, G (LinearIsometryEquiv.neg ℝ (u : E3)) = (antip ⁻¹' s).indicator 1 u := by
    intro u
    have hu : LinearIsometryEquiv.neg ℝ (u : E3) = ((antip u : S2) : E3) := rfl
    by_cases hmem : antip u ∈ s
    · have : ((antip u : S2) : E3) ∈ Subtype.val '' s := ⟨antip u, hmem, rfl⟩
      simp [G, hu, this, hmem]
    · have : ((antip u : S2) : E3) ∉ Subtype.val '' s := by
        rintro ⟨v, hv, hveq⟩
        exact hmem (Subtype.val_injective hveq ▸ hv)
      simp [G, hu, this, hmem]
  have e2 : ∀ u : S2, G (u : E3) = s.indicator 1 u := by
    intro u
    by_cases hmem : u ∈ s
    · have : (u : E3) ∈ Subtype.val '' s := ⟨u, hmem, rfl⟩
      simp [G, this, hmem]
    · have : (u : E3) ∉ Subtype.val '' s := by
        rintro ⟨v, hv, hveq⟩
        exact hmem (Subtype.val_injective hveq ▸ hv)
      simp [G, this, hmem]
  simp_rw [e1, e2] at h
  rwa [lintegral_indicator_one (measurable_antip hs), lintegral_indicator_one hs] at h

lemma null_pm (a : S2) :
    surfaceMeasure {c : S2 | inner ℝ (a : E3) (c : E3) = 1 ∨ inner ℝ (a : E3) (c : E3) = -1} = 0 := by
  have ha : ‖(a : E3)‖ = 1 := by simp
  have hg : Measurable (({1, -1} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator ((Set.toFinite _).measurableSet)
  have h := hb (a : E3) ha _ hg
  have hm : MeasurableSet {c : S2 | inner ℝ (a : E3) (c : E3) = 1 ∨ inner ℝ (a : E3) (c : E3) = -1} := by
    have : Measurable (fun c : S2 => inner ℝ (a : E3) (c : E3)) := by fun_prop
    exact this ((Set.toFinite ({1, -1} : Set ℝ)).measurableSet)
  have e : ∀ c : S2, ({1, -1} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) (inner ℝ (a : E3) (c : E3)) =
      {c : S2 | inner ℝ (a : E3) (c : E3) = 1 ∨ inner ℝ (a : E3) (c : E3) = -1}.indicator 1 c := by
    intro c; simp [indicator]
  simp_rw [e] at h
  rw [lintegral_indicator_one hm, lintegral_indicator_one ((Set.toFinite _).measurableSet)] at h
  rw [h]
  have : (volume.restrict (Ioo (-1 : ℝ) 1)) ({1, -1} : Set ℝ) = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans (le_of_eq ((Set.toFinite _).measure_zero _))) bot_le
  rw [this, mul_zero]

/-- A joint law with uniform vertices, almost surely distinct, and expected volume 0. -/
lemma dependent (hprob : IsProbabilityMeasure uniformSphere) :
    ∃ ν : Measure (S2 × S2 × S2 × S2), IsProbabilityMeasure ν ∧
      ν.map (fun p => p.1) = uniformSphere ∧ ν.map (fun p => p.2.1) = uniformSphere ∧
      ν.map (fun p => p.2.2.1) = uniformSphere ∧ ν.map (fun p => p.2.2.2) = uniformSphere ∧
      (∀ᵐ p ∂ν, p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧ p.2.1 ≠ p.2.2.1 ∧
        p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2) ∧
      ∫ p : S2 × S2 × S2 × S2,
        tetrahedronVolume (p.1 : EuclideanSpace ℝ (Fin 3)) p.2.1 p.2.2.1 p.2.2.2 ∂ν = 0 := by
  let T : S2 × S2 → S2 × S2 × S2 × S2 := fun q => (q.1, antip q.1, q.2, antip q.2)
  have hT : Measurable T :=
    measurable_fst.prodMk ((measurable_antip.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_antip.comp measurable_snd)))
  have hmapu : Measure.map antip uniformSphere = uniformSphere := by
    rw [uniformSphere, Measure.map_smul, map_antip]
  have hfst : Measure.map (fun q : S2 × S2 => q.1) (uniformSphere.prod uniformSphere) =
      uniformSphere := by
    have := Measure.map_fst_prod (μ := uniformSphere) (ν := uniformSphere)
    rw [measure_univ, one_smul] at this; exact this
  have hsnd : Measure.map (fun q : S2 × S2 => q.2) (uniformSphere.prod uniformSphere) =
      uniformSphere := by
    have := Measure.map_snd_prod (μ := uniformSphere) (ν := uniformSphere)
    rw [measure_univ, one_smul] at this; exact this
  refine ⟨(uniformSphere.prod uniformSphere).map T, Measure.isProbabilityMeasure_map hT.aemeasurable,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_map (g := fun p : S2 × S2 × S2 × S2 => p.1) (by fun_prop) hT]; exact hfst
  · rw [Measure.map_map (g := fun p : S2 × S2 × S2 × S2 => p.2.1) (by fun_prop) hT]
    show Measure.map (antip ∘ fun q : S2 × S2 => q.1) _ = _
    rw [← Measure.map_map measurable_antip measurable_fst, hfst, hmapu]
  · rw [Measure.map_map (g := fun p : S2 × S2 × S2 × S2 => p.2.2.1) (by fun_prop) hT]
    exact hsnd
  · rw [Measure.map_map (g := fun p : S2 × S2 × S2 × S2 => p.2.2.2) (by fun_prop) hT]
    show Measure.map (antip ∘ fun q : S2 × S2 => q.2) _ = _
    rw [← Measure.map_map measurable_antip measurable_snd, hsnd, hmapu]
  · have hopen : IsOpen {p : S2 × S2 × S2 × S2 | p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧
        p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2} := by
      refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_))))
      all_goals exact (isClosed_eq (by fun_prop) (by fun_prop)).isOpen_compl
    rw [ae_map_iff hT.aemeasurable hopen.measurableSet]
    have hB : MeasurableSet {q : S2 × S2 | inner ℝ (q.1 : E3) (q.2 : E3) = 1 ∨
        inner ℝ (q.1 : E3) (q.2 : E3) = -1} := by
      have : Measurable (fun q : S2 × S2 => inner ℝ (q.1 : E3) (q.2 : E3)) := by fun_prop
      exact this ((Set.toFinite ({1, -1} : Set ℝ)).measurableSet)
    have hnull : (uniformSphere.prod uniformSphere) {q : S2 × S2 |
        inner ℝ (q.1 : E3) (q.2 : E3) = 1 ∨ inner ℝ (q.1 : E3) (q.2 : E3) = -1} = 0 := by
      rw [Measure.measure_prod_null hB]
      refine Filter.Eventually.of_forall fun a => ?_
      show uniformSphere {c : S2 | inner ℝ (a : E3) (c : E3) = 1 ∨ inner ℝ (a : E3) (c : E3) = -1} = 0
      rw [uniformSphere, Measure.smul_apply, null_pm, smul_zero]
    have hae : ∀ᵐ q ∂(uniformSphere.prod uniformSphere),
        ¬ (inner ℝ (q.1 : E3) (q.2 : E3) = 1 ∨ inner ℝ (q.1 : E3) (q.2 : E3) = -1) :=
      measure_eq_zero_iff_ae_notMem.1 hnull
    filter_upwards [hae] with q hq
    obtain ⟨a, c⟩ := q
    have ha : ‖(a : E3)‖ = 1 := by simp
    have hc : ‖(c : E3)‖ = 1 := by simp
    have haa : inner ℝ (a : E3) (a : E3) = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
    have hcc : inner ℝ (c : E3) (c : E3) = 1 := by rw [real_inner_self_eq_norm_sq, hc]; norm_num
    have hq1 : inner ℝ (a : E3) (c : E3) ≠ 1 := fun h => hq (Or.inl h)
    have hq2 : inner ℝ (a : E3) (c : E3) ≠ -1 := fun h => hq (Or.inr h)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have h' : inner ℝ (a : E3) (a : E3) = inner ℝ (a : E3) (-(a : E3)) :=
        congrArg (fun x : S2 => inner ℝ (a : E3) (x : E3)) h
      rw [inner_neg_right, haa] at h'; norm_num at h'
    · intro h
      have h' : inner ℝ (a : E3) (a : E3) = inner ℝ (a : E3) (c : E3) :=
        congrArg (fun x : S2 => inner ℝ (a : E3) (x : E3)) h
      rw [haa] at h'; exact hq1 h'.symm
    · intro h
      have h' : inner ℝ (a : E3) (a : E3) = inner ℝ (a : E3) (-(c : E3)) :=
        congrArg (fun x : S2 => inner ℝ (a : E3) (x : E3)) h
      rw [inner_neg_right, haa] at h'; exact hq2 (by linarith)
    · intro h
      have h' : inner ℝ (a : E3) (-(a : E3)) = inner ℝ (a : E3) (c : E3) :=
        congrArg (fun x : S2 => inner ℝ (a : E3) (x : E3)) h
      rw [inner_neg_right, haa] at h'; exact hq2 (by linarith)
    · intro h
      have h' : inner ℝ (a : E3) (-(a : E3)) = inner ℝ (a : E3) (-(c : E3)) :=
        congrArg (fun x : S2 => inner ℝ (a : E3) (x : E3)) h
      rw [inner_neg_right, inner_neg_right, haa] at h'; exact hq1 (by linarith)
    · intro h
      have h' : inner ℝ (c : E3) (c : E3) = inner ℝ (c : E3) (-(c : E3)) :=
        congrArg (fun x : S2 => inner ℝ (c : E3) (x : E3)) h
      rw [inner_neg_right, hcc] at h'; norm_num at h'
  · have hdet : Continuous (fun p : S2 × S2 × S2 × S2 =>
        det3 (p.1 : E3) p.2.1 p.2.2.1 p.2.2.2) := by
      simp_rw [det3_eq]; fun_prop
    have hcont : Continuous (fun p : S2 × S2 × S2 × S2 =>
        tetrahedronVolume (p.1 : E3) p.2.1 p.2.2.1 p.2.2.2) :=
      (continuous_abs.comp hdet).div_const 6
    rw [integral_map hT.aemeasurable hcont.aestronglyMeasurable]
    have hz : ∀ q : S2 × S2, tetrahedronVolume ((T q).1 : E3) (T q).2.1 (T q).2.2.1 (T q).2.2.2 = 0 := by
      intro q
      show |det3 (q.1 : E3) (-(q.1 : E3)) (q.2 : E3) (-(q.2 : E3))| / 6 = 0
      rw [det3_eq]
      simp only [PiLp.neg_apply]
      have : ∀ x y z u v w : ℝ, (x - -u) * (-y - -v) * (w - -w) - (x - -u) * (-z - -w) * (v - -v)
          - (y - -v) * (-x - -u) * (w - -w) + (y - -v) * (-z - -w) * (u - -u)
          + (z - -w) * (-x - -u) * (v - -v) - (z - -w) * (-y - -v) * (u - -u) = 0 := by
        intros; ring
      rw [this]; simp
    simp_rw [hz]
    simp

end OMA.P_mo_379170_c2

theorem OMA.solution : type_of% @OMA.S_mo_379170_c2.main :=
  ⟨OMA.P_mo_379170_c2.first_three.1, OMA.P_mo_379170_c2.first_three.2.1,
    OMA.P_mo_379170_c2.first_three.2.2,
    OMA.P_mo_379170_c2.dependent OMA.P_mo_379170_c2.first_three.1⟩
