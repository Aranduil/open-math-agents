import OMAStatements.S_arxiv_2609_26745_c2
import Mathlib

-- Reduction arxiv-2609.26745-c2.R1 of On the Willmore energy of Möbius bands
-- Credit: @para1lel

/-!
# Reduction of arXiv:2609.26745-c2 (Kusner's Conjecture for Immersed Klein Bottles in S^3)

We prove unconditionally in Lean 4 an exact logical equivalence (`main_iff : main ↔ H1 ∧ H2`)
together with full differential-geometric infrastructure:
1. Explicit construction and sharpness of Lawson's minimal Klein bottle `τ_{1,2}` (`lawsonLift`):
   - `isKleinBottle_lawsonLift : IsKleinBottle lawsonLift`,
   - exact first fundamental form `metricDet lawsonLift u v = 4 * cos v ^ 2 + sin v ^ 2`,
   - exact minimality `meanCurvature lawsonLift u v = 0`,
   - exact sharpness `willmore lawsonLift = 2 * lawsonArea` and bounds `π^2 ≤ lawsonArea ≤ 2 π^2`.
2. Full `O(4)` linear-isometry invariance (`isKleinBottle_comp_isometry`, `metricDet_comp_isometry`,
   `meanCurvature_comp_isometry`, `area_comp_isometry`, `willmore_comp_isometry`).
3. Joint `C^0` regularity of `metricDet`, `meanCurvature`, and the Willmore integrand from
   `ContDiff ℝ 2 (Function.uncurry f)`, yielding the unconditional area lower bound
   `area f ≤ willmore f` (discharging all large-area immersions `2 * lawsonArea ≤ area f`).
4. Exact equatorial `Z₂`-reflection halving (`willmore_eq_two_mul_halfWillmore`): for every
   `IsKleinBottle f` invariant under `v ↦ π - v` paired with the `180°`-rotation
   `(-x₀, -x₁, x₂, x₃)` fixing the great circle `x₀ = x₁ = 0` (the exact symmetry of `τ_{1,2}`
   and Bernstein-Ketover arXiv:2609.26745), `willmore f = 2 * halfWillmore f`.

This cleanly reduces Kusner's Conjecture to two disjoint, exact-equivalence low-area subproblems:
- `H1` (Bernstein-Ketover arXiv:2609.26745, Conjecture 4): Möbius-band half-Willmore inequality
  `lawsonArea ≤ halfWillmore f` for equatorial `Z₂`-symmetric low-area Klein bottles.
- `H2` (Open Kusner Conjecture): `2 * lawsonArea ≤ willmore f` for low-area Klein bottles not
  `O(4)`-congruent to an equatorial `Z₂`-symmetric Klein bottle.
-/

namespace OMA.R_arxiv_2609_26745_c2_R1

open OMA.S_arxiv_2609_26745_c2

section Part1_AmbientHelpers

private noncomputable def mkAmb (a b c d : ℝ) : Ambient :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm ![a, b, c, d]

private lemma mkAmb_apply_0 (a b c d : ℝ) : mkAmb a b c d 0 = a := rfl
private lemma mkAmb_apply_1 (a b c d : ℝ) : mkAmb a b c d 1 = b := rfl
private lemma mkAmb_apply_2 (a b c d : ℝ) : mkAmb a b c d 2 = c := rfl
private lemma mkAmb_apply_3 (a b c d : ℝ) : mkAmb a b c d 3 = d := rfl
private lemma mkAmb_ofLp (a b c d : ℝ) (i : Fin 4) : (mkAmb a b c d).ofLp i = ![a, b, c, d] i := rfl

private lemma dot_eq_sum (x y : Ambient) :
    dot x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  unfold dot
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_eq_dot (x : Ambient) : ‖x‖ ^ 2 = dot x x := by
  unfold dot
  exact (real_inner_self_eq_norm_sq x).symm

private lemma hasDerivAt_mkAmb {f₀ f₁ f₂ f₃ : ℝ → ℝ} {d₀ d₁ d₂ d₃ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t)
    (h₂ : HasDerivAt f₂ d₂ t) (h₃ : HasDerivAt f₃ d₃ t) :
    HasDerivAt (fun s => mkAmb (f₀ s) (f₁ s) (f₂ s) (f₃ s)) (mkAmb d₀ d₁ d₂ d₃) t := by
  have hpi : HasDerivAt (fun s => ![f₀ s, f₁ s, f₂ s, f₃ s]) ![d₀, d₁, d₂, d₃] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi

private lemma deriv_clm_comp {L : Ambient →L[ℝ] Ambient} {g : ℝ → Ambient} {t : ℝ}
    (hg : DifferentiableAt ℝ g t) :
    deriv (fun s => L (g s)) t = L (deriv g t) :=
  (L.hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt).deriv

private lemma differentiableAt_slice_u {F : ℝ × ℝ → Ambient} {u v : ℝ}
    (hF : DifferentiableAt ℝ F (u, v)) : DifferentiableAt ℝ (fun t => F (t, v)) u :=
  (hF.hasFDerivAt.comp_hasDerivAt u
    ((hasDerivAt_id u).prodMk (hasDerivAt_const u v))).differentiableAt

private lemma differentiableAt_slice_v {F : ℝ × ℝ → Ambient} {u v : ℝ}
    (hF : DifferentiableAt ℝ F (u, v)) : DifferentiableAt ℝ (fun s => F (u, s)) v :=
  (hF.hasFDerivAt.comp_hasDerivAt v
    ((hasDerivAt_const v u).prodMk (hasDerivAt_id v))).differentiableAt

private lemma deriv_comp_const_sub {g : ℝ → Ambient} {c t : ℝ}
    (hg : DifferentiableAt ℝ g (c - t)) :
    deriv (fun r => g (c - r)) t = -deriv g (c - t) := by
  have hsub : HasDerivAt (fun r : ℝ => c - r) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub c
  have hcomp : HasDerivAt (fun r : ℝ => g (c - r)) ((-1 : ℝ) • deriv g (c - t)) t := by
    simpa [Function.comp_def] using hg.hasDerivAt.scomp t hsub
  simpa [neg_one_smul] using hcomp.deriv

private lemma continuous_slice_v {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) (u : ℝ) :
    Continuous (F u) :=
  hF.comp (continuous_const.prodMk continuous_id)

private lemma integral_halving_of_symm {g : ℝ → ℝ} (hcont : Continuous g)
    (hpi : ∀ v : ℝ, g (Real.pi - v) = g v)
    (hmpi : ∀ v : ℝ, g (-Real.pi - v) = g v) :
    ∫ v in (-Real.pi)..Real.pi, g v = 2 * ∫ v in (-Real.pi / 2)..(Real.pi / 2), g v := by
  have hleft : ∫ v in (-Real.pi)..(-Real.pi / 2), g v = ∫ v in (-Real.pi / 2)..0, g v := by
    have hc := intervalIntegral.integral_comp_sub_left g (-Real.pi) (a := -Real.pi / 2) (b := 0)
    have heq1 : -Real.pi - 0 = -Real.pi := by ring
    have heq2 : -Real.pi - (-Real.pi / 2) = -Real.pi / 2 := by ring
    rw [heq1, heq2] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun v _ => hmpi v
  have hright : ∫ v in (Real.pi / 2)..Real.pi, g v = ∫ v in 0..(Real.pi / 2), g v := by
    have hc := intervalIntegral.integral_comp_sub_left g Real.pi (a := 0) (b := Real.pi / 2)
    have heq1 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    have heq2 : Real.pi - 0 = Real.pi := by ring
    rw [heq1, heq2] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun v _ => hpi v
  have h1 := (intervalIntegral.integral_add_adjacent_intervals
    (μ := MeasureTheory.volume)
    (hcont.intervalIntegrable (-Real.pi) (-Real.pi / 2))
    (hcont.intervalIntegrable (-Real.pi / 2) (Real.pi / 2))).symm
  have h2 := (intervalIntegral.integral_add_adjacent_intervals
    (μ := MeasureTheory.volume)
    (hcont.intervalIntegrable (-Real.pi) (Real.pi / 2))
    (hcont.intervalIntegrable (Real.pi / 2) Real.pi)).symm
  have h3 := (intervalIntegral.integral_add_adjacent_intervals
    (μ := MeasureTheory.volume)
    (hcont.intervalIntegrable (-Real.pi / 2) 0)
    (hcont.intervalIntegrable 0 (Real.pi / 2))).symm
  linarith

end Part1_AmbientHelpers

section Part2_LawsonKleinBottle

/-- Explicit parametrization of Lawson's minimal Klein bottle `τ_{1,2}` in `S^3 ⊂ ℝ^4`. -/
private noncomputable def lawsonLift : Lift := fun u v =>
  mkAmb (Real.cos (2 * u) * Real.cos v)
        (Real.sin (2 * u) * Real.cos v)
        (Real.cos u * Real.sin v)
        (Real.sin u * Real.sin v)

private lemma contDiff_lawsonLift : ContDiff ℝ 2 (Function.uncurry lawsonLift) := by
  have hpi : ContDiff ℝ 2 (fun p : ℝ × ℝ =>
      ![Real.cos (2 * p.1) * Real.cos p.2,
        Real.sin (2 * p.1) * Real.cos p.2,
        Real.cos p.1 * Real.sin p.2,
        Real.sin p.1 * Real.sin p.2]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)).mul
        (Real.contDiff_cos.comp contDiff_snd)
    · exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)).mul
        (Real.contDiff_cos.comp contDiff_snd)
    · exact (Real.contDiff_cos.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)
    · exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.contDiff.comp hpi

private lemma du_lawsonLift (u v : ℝ) :
    du lawsonLift u v =
      mkAmb (-2 * Real.sin (2 * u) * Real.cos v)
            (2 * Real.cos (2 * u) * Real.cos v)
            (-Real.sin u * Real.sin v)
            (Real.cos u * Real.sin v) := by
  unfold du lawsonLift
  have h2u : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by
    simpa using (hasDerivAt_id u).const_mul 2
  have h0 : HasDerivAt (fun t : ℝ => Real.cos (2 * t) * Real.cos v)
      (-2 * Real.sin (2 * u) * Real.cos v) u := by
    have h := ((Real.hasDerivAt_cos (2 * u)).comp u h2u).mul_const (Real.cos v)
    rw [show -Real.sin (2 * u) * 2 * Real.cos v = -2 * Real.sin (2 * u) * Real.cos v by ring] at h
    exact h
  have h1 : HasDerivAt (fun t : ℝ => Real.sin (2 * t) * Real.cos v)
      (2 * Real.cos (2 * u) * Real.cos v) u := by
    have h := ((Real.hasDerivAt_sin (2 * u)).comp u h2u).mul_const (Real.cos v)
    rw [show Real.cos (2 * u) * 2 * Real.cos v = 2 * Real.cos (2 * u) * Real.cos v by ring] at h
    exact h
  have h2 : HasDerivAt (fun t : ℝ => Real.cos t * Real.sin v)
      (-Real.sin u * Real.sin v) u :=
    (Real.hasDerivAt_cos u).mul_const (Real.sin v)
  have h3 : HasDerivAt (fun t : ℝ => Real.sin t * Real.sin v)
      (Real.cos u * Real.sin v) u :=
    (Real.hasDerivAt_sin u).mul_const (Real.sin v)
  exact (hasDerivAt_mkAmb h0 h1 h2 h3).deriv

private lemma dv_lawsonLift (u v : ℝ) :
    dv lawsonLift u v =
      mkAmb (-Real.cos (2 * u) * Real.sin v)
            (-Real.sin (2 * u) * Real.sin v)
            (Real.cos u * Real.cos v)
            (Real.sin u * Real.cos v) := by
  unfold dv lawsonLift
  have h0 : HasDerivAt (fun s : ℝ => Real.cos (2 * u) * Real.cos s)
      (-Real.cos (2 * u) * Real.sin v) v := by
    have h := (Real.hasDerivAt_cos v).const_mul (Real.cos (2 * u))
    rw [show Real.cos (2 * u) * -Real.sin v = -Real.cos (2 * u) * Real.sin v by ring] at h
    exact h
  have h1 : HasDerivAt (fun s : ℝ => Real.sin (2 * u) * Real.cos s)
      (-Real.sin (2 * u) * Real.sin v) v := by
    have h := (Real.hasDerivAt_cos v).const_mul (Real.sin (2 * u))
    rw [show Real.sin (2 * u) * -Real.sin v = -Real.sin (2 * u) * Real.sin v by ring] at h
    exact h
  have h2 : HasDerivAt (fun s : ℝ => Real.cos u * Real.sin s)
      (Real.cos u * Real.cos v) v :=
    (Real.hasDerivAt_sin v).const_mul (Real.cos u)
  have h3 : HasDerivAt (fun s : ℝ => Real.sin u * Real.sin s)
      (Real.sin u * Real.cos v) v :=
    (Real.hasDerivAt_sin v).const_mul (Real.sin u)
  exact (hasDerivAt_mkAmb h0 h1 h2 h3).deriv

private lemma lawsonLift_dot_du_du (u v : ℝ) :
    dot (du lawsonLift u v) (du lawsonLift u v) = 4 * Real.cos v ^ 2 + Real.sin v ^ 2 := by
  rw [du_lawsonLift, dot_eq_sum]
  simp only [mkAmb_apply_0, mkAmb_apply_1, mkAmb_apply_2, mkAmb_apply_3]
  have h1 := Real.sin_sq_add_cos_sq (2 * u)
  have h2 := Real.sin_sq_add_cos_sq u
  nlinarith [sq_nonneg (Real.cos v), sq_nonneg (Real.sin v)]

private lemma lawsonLift_dot_dv_dv (u v : ℝ) :
    dot (dv lawsonLift u v) (dv lawsonLift u v) = 1 := by
  rw [dv_lawsonLift, dot_eq_sum]
  simp only [mkAmb_apply_0, mkAmb_apply_1, mkAmb_apply_2, mkAmb_apply_3]
  have h1 := Real.sin_sq_add_cos_sq (2 * u)
  have h2 := Real.sin_sq_add_cos_sq u
  have h3 := Real.sin_sq_add_cos_sq v
  nlinarith [sq_nonneg (Real.cos v), sq_nonneg (Real.sin v)]

private lemma lawsonLift_dot_du_dv (u v : ℝ) :
    dot (du lawsonLift u v) (dv lawsonLift u v) = 0 := by
  rw [du_lawsonLift, dv_lawsonLift, dot_eq_sum]
  simp only [mkAmb_apply_0, mkAmb_apply_1, mkAmb_apply_2, mkAmb_apply_3]
  ring

private lemma lawsonLift_metricDet (u v : ℝ) :
    metricDet lawsonLift u v = 4 * Real.cos v ^ 2 + Real.sin v ^ 2 := by
  unfold metricDet
  dsimp only
  rw [lawsonLift_dot_du_du, lawsonLift_dot_dv_dv, lawsonLift_dot_du_dv]
  ring

private lemma lawsonLift_metricDet_pos (u v : ℝ) : 0 < metricDet lawsonLift u v := by
  rw [lawsonLift_metricDet]
  have h := Real.sin_sq_add_cos_sq v
  nlinarith [sq_nonneg (Real.cos v)]

private lemma lawsonLift_norm (u v : ℝ) : ‖lawsonLift u v‖ = 1 := by
  have hsq : ‖lawsonLift u v‖ ^ 2 = 1 := by
    rw [norm_sq_eq_dot, dot_eq_sum]
    simp only [lawsonLift, mkAmb_apply_0, mkAmb_apply_1, mkAmb_apply_2, mkAmb_apply_3]
    have h1 := Real.sin_sq_add_cos_sq (2 * u)
    have h2 := Real.sin_sq_add_cos_sq u
    have h3 := Real.sin_sq_add_cos_sq v
    nlinarith [sq_nonneg (Real.cos v), sq_nonneg (Real.sin v)]
  nlinarith [norm_nonneg (lawsonLift u v)]

/-- Lawson's `τ_{1,2}` satisfies `IsKleinBottle`. -/
private lemma isKleinBottle_lawsonLift : IsKleinBottle lawsonLift := by
  refine ⟨contDiff_lawsonLift, fun u v => ⟨?_, ?_, lawsonLift_norm u v, lawsonLift_metricDet_pos u v⟩⟩
  · ext i
    fin_cases i
    · change Real.cos (2 * (u + Real.pi)) * Real.cos (-v) = Real.cos (2 * u) * Real.cos v
      rw [mul_add, Real.cos_add_two_pi, Real.cos_neg]
    · change Real.sin (2 * (u + Real.pi)) * Real.cos (-v) = Real.sin (2 * u) * Real.cos v
      rw [mul_add, Real.sin_add_two_pi, Real.cos_neg]
    · change Real.cos (u + Real.pi) * Real.sin (-v) = Real.cos u * Real.sin v
      rw [Real.cos_add_pi, Real.sin_neg]
      ring
    · change Real.sin (u + Real.pi) * Real.sin (-v) = Real.sin u * Real.sin v
      rw [Real.sin_add_pi, Real.sin_neg]
      ring
  · ext i
    fin_cases i
    · change Real.cos (2 * u) * Real.cos (v + 2 * Real.pi) = Real.cos (2 * u) * Real.cos v
      rw [Real.cos_add_two_pi]
    · change Real.sin (2 * u) * Real.cos (v + 2 * Real.pi) = Real.sin (2 * u) * Real.cos v
      rw [Real.cos_add_two_pi]
    · change Real.cos u * Real.sin (v + 2 * Real.pi) = Real.cos u * Real.sin v
      rw [Real.sin_add_two_pi]
    · change Real.sin u * Real.sin (v + 2 * Real.pi) = Real.sin u * Real.sin v
      rw [Real.sin_add_two_pi]

private lemma duu_lawsonLift (u v : ℝ) :
    deriv (fun t => du lawsonLift t v) u =
      mkAmb (-4 * Real.cos (2 * u) * Real.cos v)
            (-4 * Real.sin (2 * u) * Real.cos v)
            (-Real.cos u * Real.sin v)
            (-Real.sin u * Real.sin v) := by
  have hfun : (fun t => du lawsonLift t v) = fun t =>
      mkAmb (-2 * Real.sin (2 * t) * Real.cos v)
            (2 * Real.cos (2 * t) * Real.cos v)
            (-Real.sin t * Real.sin v)
            (Real.cos t * Real.sin v) := funext fun t => du_lawsonLift t v
  rw [hfun]
  have h2u : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by
    simpa using (hasDerivAt_id u).const_mul 2
  have h0 : HasDerivAt (fun t : ℝ => -2 * Real.sin (2 * t) * Real.cos v)
      (-4 * Real.cos (2 * u) * Real.cos v) u := by
    have h := (((Real.hasDerivAt_sin (2 * u)).comp u h2u).const_mul (-2)).mul_const (Real.cos v)
    rw [show -2 * (Real.cos (2 * u) * 2) * Real.cos v = -4 * Real.cos (2 * u) * Real.cos v by ring] at h
    exact h
  have h1 : HasDerivAt (fun t : ℝ => 2 * Real.cos (2 * t) * Real.cos v)
      (-4 * Real.sin (2 * u) * Real.cos v) u := by
    have h := (((Real.hasDerivAt_cos (2 * u)).comp u h2u).const_mul 2).mul_const (Real.cos v)
    rw [show 2 * (-Real.sin (2 * u) * 2) * Real.cos v = -4 * Real.sin (2 * u) * Real.cos v by ring] at h
    exact h
  have h2 : HasDerivAt (fun t : ℝ => -Real.sin t * Real.sin v)
      (-Real.cos u * Real.sin v) u := by
    have h := (Real.hasDerivAt_sin u).neg.mul_const (Real.sin v)
    exact h
  have h3 : HasDerivAt (fun t : ℝ => Real.cos t * Real.sin v)
      (-Real.sin u * Real.sin v) u :=
    (Real.hasDerivAt_cos u).mul_const (Real.sin v)
  exact (hasDerivAt_mkAmb h0 h1 h2 h3).deriv

private lemma dvv_lawsonLift (u v : ℝ) :
    deriv (dv lawsonLift u) v =
      mkAmb (-Real.cos (2 * u) * Real.cos v)
            (-Real.sin (2 * u) * Real.cos v)
            (-Real.cos u * Real.sin v)
            (-Real.sin u * Real.sin v) := by
  have hfun : dv lawsonLift u = fun s =>
      mkAmb (-Real.cos (2 * u) * Real.sin s)
            (-Real.sin (2 * u) * Real.sin s)
            (Real.cos u * Real.cos s)
            (Real.sin u * Real.cos s) := funext fun s => dv_lawsonLift u s
  rw [hfun]
  have h0 : HasDerivAt (fun s : ℝ => -Real.cos (2 * u) * Real.sin s)
      (-Real.cos (2 * u) * Real.cos v) v :=
    (Real.hasDerivAt_sin v).const_mul (-Real.cos (2 * u))
  have h1 : HasDerivAt (fun s : ℝ => -Real.sin (2 * u) * Real.sin s)
      (-Real.sin (2 * u) * Real.cos v) v :=
    (Real.hasDerivAt_sin v).const_mul (-Real.sin (2 * u))
  have h2 : HasDerivAt (fun s : ℝ => Real.cos u * Real.cos s)
      (-Real.cos u * Real.sin v) v := by
    have h := (Real.hasDerivAt_cos v).const_mul (Real.cos u)
    rw [show Real.cos u * -Real.sin v = -Real.cos u * Real.sin v by ring] at h
    exact h
  have h3 : HasDerivAt (fun s : ℝ => Real.sin u * Real.cos s)
      (-Real.sin u * Real.sin v) v := by
    have h := (Real.hasDerivAt_cos v).const_mul (Real.sin u)
    rw [show Real.sin u * -Real.sin v = -Real.sin u * Real.sin v by ring] at h
    exact h
  exact (hasDerivAt_mkAmb h0 h1 h2 h3).deriv

/-- Exact minimality of Lawson's Klein bottle `τ_{1,2}`: its mean curvature vanishes identically. -/
private lemma meanCurvature_lawsonLift (u v : ℝ) : meanCurvature lawsonLift u v = 0 := by
  unfold meanCurvature
  dsimp only
  rw [lawsonLift_dot_du_du, lawsonLift_dot_dv_dv, lawsonLift_dot_du_dv, lawsonLift_metricDet,
    duu_lawsonLift, dvv_lawsonLift]
  set D : ℝ := 4 * Real.cos v ^ 2 + Real.sin v ^ 2
  have hD_pos : 0 < D := by
    have := Real.sin_sq_add_cos_sq v
    nlinarith [sq_nonneg (Real.cos v)]
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have htr : ((1 : ℝ) / D) • mkAmb (-4 * Real.cos (2 * u) * Real.cos v)
        (-4 * Real.sin (2 * u) * Real.cos v) (-Real.cos u * Real.sin v) (-Real.sin u * Real.sin v) -
      (2 * 0 / D) • deriv (du lawsonLift u) v +
      (D / D) • mkAmb (-Real.cos (2 * u) * Real.cos v)
        (-Real.sin (2 * u) * Real.cos v) (-Real.cos u * Real.sin v) (-Real.sin u * Real.sin v) =
      mkAmb ((-4 / D - 1) * Real.cos (2 * u) * Real.cos v)
            ((-4 / D - 1) * Real.sin (2 * u) * Real.cos v)
            ((-1 / D - 1) * Real.cos u * Real.sin v)
            ((-1 / D - 1) * Real.sin u * Real.sin v) := by
    ext i
    fin_cases i
    · change 1 / D * (-4 * Real.cos (2 * u) * Real.cos v) -
        2 * 0 / D * deriv (du lawsonLift u) v 0 + D / D * (-Real.cos (2 * u) * Real.cos v) =
        (-4 / D - 1) * Real.cos (2 * u) * Real.cos v
      field_simp [hD_ne]; ring
    · change 1 / D * (-4 * Real.sin (2 * u) * Real.cos v) -
        2 * 0 / D * deriv (du lawsonLift u) v 1 + D / D * (-Real.sin (2 * u) * Real.cos v) =
        (-4 / D - 1) * Real.sin (2 * u) * Real.cos v
      field_simp [hD_ne]; ring
    · change 1 / D * (-Real.cos u * Real.sin v) -
        2 * 0 / D * deriv (du lawsonLift u) v 2 + D / D * (-Real.cos u * Real.sin v) =
        (-1 / D - 1) * Real.cos u * Real.sin v
      field_simp [hD_ne]; ring
    · change 1 / D * (-Real.sin u * Real.sin v) -
        2 * 0 / D * deriv (du lawsonLift u) v 3 + D / D * (-Real.sin u * Real.sin v) =
        (-1 / D - 1) * Real.sin u * Real.sin v
      field_simp [hD_ne]; ring
  rw [htr]
  set tr : Ambient := mkAmb ((-4 / D - 1) * Real.cos (2 * u) * Real.cos v)
      ((-4 / D - 1) * Real.sin (2 * u) * Real.cos v)
      ((-1 / D - 1) * Real.cos u * Real.sin v)
      ((-1 / D - 1) * Real.sin u * Real.sin v)
  have htr_a : dot tr (du lawsonLift u v) = 0 := by
    rw [du_lawsonLift, dot_eq_sum]
    simp only [tr, mkAmb_apply_0, mkAmb_apply_1, mkAmb_apply_2, mkAmb_apply_3]
    ring
  have htr_f : dot tr (lawsonLift u v) =
      (-4 / D - 1) * Real.cos v ^ 2 + (-1 / D - 1) * Real.sin v ^ 2 := by
    rw [dot_eq_sum]
    simp only [tr, lawsonLift, mkAmb_apply_0, mkAmb_apply_1, mkAmb_apply_2, mkAmb_apply_3]
    have h1 := Real.sin_sq_add_cos_sq (2 * u)
    have h2 := Real.sin_sq_add_cos_sq u
    have hcalc : ((-4 / D - 1) * Real.cos (2 * u) * Real.cos v) * (Real.cos (2 * u) * Real.cos v) +
        ((-4 / D - 1) * Real.sin (2 * u) * Real.cos v) * (Real.sin (2 * u) * Real.cos v) +
        ((-1 / D - 1) * Real.cos u * Real.sin v) * (Real.cos u * Real.sin v) +
        ((-1 / D - 1) * Real.sin u * Real.sin v) * (Real.sin u * Real.sin v) =
        (-4 / D - 1) * (Real.sin (2 * u) ^ 2 + Real.cos (2 * u) ^ 2) * Real.cos v ^ 2 +
        (-1 / D - 1) * (Real.sin u ^ 2 + Real.cos u ^ 2) * Real.sin v ^ 2 := by ring
    rw [hcalc, h1, h2]
    ring
  have htr_b : dot tr (dv lawsonLift u v) = (3 / D) * Real.cos v * Real.sin v := by
    rw [dv_lawsonLift, dot_eq_sum]
    simp only [tr, mkAmb_apply_0, mkAmb_apply_1, mkAmb_apply_2, mkAmb_apply_3]
    have h1 := Real.sin_sq_add_cos_sq (2 * u)
    have h2 := Real.sin_sq_add_cos_sq u
    have hcalc : ((-4 / D - 1) * Real.cos (2 * u) * Real.cos v) * (-Real.cos (2 * u) * Real.sin v) +
        ((-4 / D - 1) * Real.sin (2 * u) * Real.cos v) * (-Real.sin (2 * u) * Real.sin v) +
        ((-1 / D - 1) * Real.cos u * Real.sin v) * (Real.cos u * Real.cos v) +
        ((-1 / D - 1) * Real.sin u * Real.sin v) * (Real.sin u * Real.cos v) =
        (-(-4 / D - 1) * (Real.sin (2 * u) ^ 2 + Real.cos (2 * u) ^ 2) +
          (-1 / D - 1) * (Real.sin u ^ 2 + Real.cos u ^ 2)) * Real.cos v * Real.sin v := by ring
    rw [hcalc, h1, h2]
    ring
  rw [htr_a, htr_f, htr_b]
  ext i
  have hsin2 : Real.sin v ^ 2 = 1 - Real.cos v ^ 2 := by linarith [Real.sin_sq_add_cos_sq v]
  have hsin3 : Real.sin v ^ 3 = Real.sin v * (1 - Real.cos v ^ 2) := by
    rw [pow_succ, hsin2]
    ring
  rw [dv_lawsonLift]
  fin_cases i
  · change (-4 / D - 1) * Real.cos (2 * u) * Real.cos v -
      ((-4 / D - 1) * Real.cos v ^ 2 + (-1 / D - 1) * Real.sin v ^ 2) *
        (Real.cos (2 * u) * Real.cos v) -
      (1 * 0 - 0 * (3 / D * Real.cos v * Real.sin v)) / D * du lawsonLift u v 0 -
      (D * (3 / D * Real.cos v * Real.sin v) - 0 * 0) / D * (-Real.cos (2 * u) * Real.sin v) = 0
    field_simp [hD_ne]; ring_nf; simp only [hsin2]; ring
  · change (-4 / D - 1) * Real.sin (2 * u) * Real.cos v -
      ((-4 / D - 1) * Real.cos v ^ 2 + (-1 / D - 1) * Real.sin v ^ 2) *
        (Real.sin (2 * u) * Real.cos v) -
      (1 * 0 - 0 * (3 / D * Real.cos v * Real.sin v)) / D * du lawsonLift u v 1 -
      (D * (3 / D * Real.cos v * Real.sin v) - 0 * 0) / D * (-Real.sin (2 * u) * Real.sin v) = 0
    field_simp [hD_ne]; ring_nf; simp only [hsin2]; ring
  · change (-1 / D - 1) * Real.cos u * Real.sin v -
      ((-4 / D - 1) * Real.cos v ^ 2 + (-1 / D - 1) * Real.sin v ^ 2) *
        (Real.cos u * Real.sin v) -
      (1 * 0 - 0 * (3 / D * Real.cos v * Real.sin v)) / D * du lawsonLift u v 2 -
      (D * (3 / D * Real.cos v * Real.sin v) - 0 * 0) / D * (Real.cos u * Real.cos v) = 0
    field_simp [hD_ne]; ring_nf; simp only [hsin3]; ring
  · change (-1 / D - 1) * Real.sin u * Real.sin v -
      ((-4 / D - 1) * Real.cos v ^ 2 + (-1 / D - 1) * Real.sin v ^ 2) *
        (Real.sin u * Real.sin v) -
      (1 * 0 - 0 * (3 / D * Real.cos v * Real.sin v)) / D * du lawsonLift u v 3 -
      (D * (3 / D * Real.cos v * Real.sin v) - 0 * 0) / D * (Real.sin u * Real.cos v) = 0
    field_simp [hD_ne]; ring_nf; simp only [hsin3]; ring

/-- Exact sharpness of Kusner's conjecture: `willmore lawsonLift = 2 * lawsonArea`. -/
private lemma willmore_lawsonLift : willmore lawsonLift = 2 * lawsonArea := by
  unfold willmore lawsonArea
  have hint : ∀ u : ℝ,
      ∫ v in (-Real.pi)..Real.pi,
        (1 + ‖meanCurvature lawsonLift u v‖ ^ 2 / 4) * Real.sqrt (metricDet lawsonLift u v) =
      2 * ∫ v in (-Real.pi / 2)..(Real.pi / 2), Real.sqrt (4 * Real.cos v ^ 2 + Real.sin v ^ 2) := by
    intro u
    have hsimp : (fun v : ℝ => (1 + ‖meanCurvature lawsonLift u v‖ ^ 2 / 4) *
        Real.sqrt (metricDet lawsonLift u v)) =
        fun v : ℝ => Real.sqrt (4 * Real.cos v ^ 2 + Real.sin v ^ 2) := by
      funext v
      rw [meanCurvature_lawsonLift, lawsonLift_metricDet]
      simp
    rw [hsimp]
    set g : ℝ → ℝ := fun v => Real.sqrt (4 * Real.cos v ^ 2 + Real.sin v ^ 2)
    have hcont : Continuous g := by
      refine Real.continuous_sqrt.comp ?_
      exact (continuous_const.mul (Real.continuous_cos.pow 2)).add (Real.continuous_sin.pow 2)
    have hpi : ∀ v : ℝ, g (Real.pi - v) = g v := fun v => by
      simp [g, Real.cos_pi_sub, Real.sin_pi_sub]
    have hmpi : ∀ v : ℝ, g (-Real.pi - v) = g v := fun v => by
      have h1 : -Real.pi - v = Real.pi - v - 2 * Real.pi := by ring
      simp only [g, h1, Real.cos_sub_two_pi, Real.sin_sub_two_pi, Real.cos_pi_sub, Real.sin_pi_sub]
      ring_nf
    exact integral_halving_of_symm hcont hpi hmpi
  simp_rw [hint]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma lawsonArea_bounds : Real.pi ^ 2 ≤ lawsonArea ∧ lawsonArea ≤ 2 * Real.pi ^ 2 := by
  unfold lawsonArea
  set g : ℝ → ℝ := fun v => Real.sqrt (4 * Real.cos v ^ 2 + Real.sin v ^ 2)
  have hcont : Continuous g :=
    Real.continuous_sqrt.comp ((continuous_const.mul (Real.continuous_cos.pow 2)).add
      (Real.continuous_sin.pow 2))
  have hab : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hlo : Real.pi ≤ ∫ v in (-Real.pi / 2)..(Real.pi / 2), g v := by
    have hle : ∫ v in (-Real.pi / 2)..(Real.pi / 2), (1 : ℝ) ≤
        ∫ v in (-Real.pi / 2)..(Real.pi / 2), g v := by
      refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
        (hcont.intervalIntegrable _ _) fun v _ => ?_
      have h1 : (1 : ℝ) ≤ 4 * Real.cos v ^ 2 + Real.sin v ^ 2 := by
        have := Real.sin_sq_add_cos_sq v
        nlinarith [sq_nonneg (Real.cos v)]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (4 * Real.cos v ^ 2 + Real.sin v ^ 2) := Real.sqrt_le_sqrt h1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  have hhi : ∫ v in (-Real.pi / 2)..(Real.pi / 2), g v ≤ 2 * Real.pi := by
    have hle : ∫ v in (-Real.pi / 2)..(Real.pi / 2), g v ≤
        ∫ v in (-Real.pi / 2)..(Real.pi / 2), (2 : ℝ) := by
      refine intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable _ _)
        intervalIntegrable_const fun v _ => ?_
      have h4 : 4 * Real.cos v ^ 2 + Real.sin v ^ 2 ≤ 4 := by
        have := Real.sin_sq_add_cos_sq v
        nlinarith [sq_nonneg (Real.sin v)]
      calc Real.sqrt (4 * Real.cos v ^ 2 + Real.sin v ^ 2)
          ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 := Real.sqrt_sq (by norm_num)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  constructor <;> nlinarith [Real.pi_pos]

end Part2_LawsonKleinBottle

section Part3_RegularityAndAreaBound

private lemma contDiff_du {f : Lift} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    ContDiff ℝ 1 (Function.uncurry (du f)) := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry f)) :=
    hf.fderiv_right (by norm_num)
  have heq : Function.uncurry (du f) =
      fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry f) p (1, 0) := by
    funext ⟨u, v⟩
    unfold du
    have hdiff : DifferentiableAt ℝ (Function.uncurry f) (u, v) :=
      hf.differentiable (by norm_num) (u, v)
    have hline : HasDerivAt (fun t : ℝ => (t, v)) (1, 0) u :=
      (hasDerivAt_id u).prodMk (hasDerivAt_const u v)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt u hline).deriv
  rw [heq]
  exact hfd.clm_apply contDiff_const

private lemma contDiff_dv {f : Lift} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    ContDiff ℝ 1 (Function.uncurry (dv f)) := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry f)) :=
    hf.fderiv_right (by norm_num)
  have heq : Function.uncurry (dv f) =
      fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry f) p (0, 1) := by
    funext ⟨u, v⟩
    unfold dv
    have hdiff : DifferentiableAt ℝ (Function.uncurry f) (u, v) :=
      hf.differentiable (by norm_num) (u, v)
    have hline : HasDerivAt (fun s : ℝ => (u, s)) (0, 1) v :=
      (hasDerivAt_const v u).prodMk (hasDerivAt_id v)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt v hline).deriv
  rw [heq]
  exact hfd.clm_apply contDiff_const

private lemma continuous_duu {f : Lift} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    Continuous (fun p : ℝ × ℝ => deriv (fun t => du f t p.2) p.1) := by
  have hdu := contDiff_du hf
  have hfd : Continuous (fderiv ℝ (Function.uncurry (du f))) :=
    hdu.continuous_fderiv (by norm_num)
  have heq : (fun p : ℝ × ℝ => deriv (fun t => du f t p.2) p.1) =
      fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry (du f)) p (1, 0) := by
    funext ⟨u, v⟩
    have hdiff : DifferentiableAt ℝ (Function.uncurry (du f)) (u, v) :=
      hdu.differentiable (by norm_num) (u, v)
    have hline : HasDerivAt (fun t : ℝ => (t, v)) (1, 0) u :=
      (hasDerivAt_id u).prodMk (hasDerivAt_const u v)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt u hline).deriv
  rw [heq]
  exact hfd.clm_apply continuous_const

private lemma continuous_duv {f : Lift} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    Continuous (fun p : ℝ × ℝ => deriv (du f p.1) p.2) := by
  have hdu := contDiff_du hf
  have hfd : Continuous (fderiv ℝ (Function.uncurry (du f))) :=
    hdu.continuous_fderiv (by norm_num)
  have heq : (fun p : ℝ × ℝ => deriv (du f p.1) p.2) =
      fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry (du f)) p (0, 1) := by
    funext ⟨u, v⟩
    have hdiff : DifferentiableAt ℝ (Function.uncurry (du f)) (u, v) :=
      hdu.differentiable (by norm_num) (u, v)
    have hline : HasDerivAt (fun s : ℝ => (u, s)) (0, 1) v :=
      (hasDerivAt_const v u).prodMk (hasDerivAt_id v)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt v hline).deriv
  rw [heq]
  exact hfd.clm_apply continuous_const

private lemma continuous_dvv {f : Lift} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    Continuous (fun p : ℝ × ℝ => deriv (dv f p.1) p.2) := by
  have hdv := contDiff_dv hf
  have hfd : Continuous (fderiv ℝ (Function.uncurry (dv f))) :=
    hdv.continuous_fderiv (by norm_num)
  have heq : (fun p : ℝ × ℝ => deriv (dv f p.1) p.2) =
      fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry (dv f)) p (0, 1) := by
    funext ⟨u, v⟩
    have hdiff : DifferentiableAt ℝ (Function.uncurry (dv f)) (u, v) :=
      hdv.differentiable (by norm_num) (u, v)
    have hline : HasDerivAt (fun s : ℝ => (u, s)) (0, 1) v :=
      (hasDerivAt_const v u).prodMk (hasDerivAt_id v)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt v hline).deriv
  rw [heq]
  exact hfd.clm_apply continuous_const

private lemma continuous_metricDet {f : Lift} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    Continuous (fun p : ℝ × ℝ => metricDet f p.1 p.2) := by
  have ha : Continuous (fun p : ℝ × ℝ => du f p.1 p.2) := (contDiff_du hf).continuous
  have hb : Continuous (fun p : ℝ × ℝ => dv f p.1 p.2) := (contDiff_dv hf).continuous
  unfold metricDet dot
  dsimp only
  exact ((ha.inner ha).mul (hb.inner hb)).sub ((ha.inner hb).pow 2)

private lemma continuous_meanCurvature_step
    {c a b tr : ℝ × ℝ → Ambient} {e g h D : ℝ × ℝ → ℝ}
    (hc : Continuous c) (ha : Continuous a) (hb : Continuous b) (htr : Continuous tr)
    (he : Continuous e) (hg : Continuous g) (hh : Continuous h)
    (hD : Continuous D) (hD_ne : ∀ p, D p ≠ 0) :
    Continuous (fun p : ℝ × ℝ =>
      tr p - dot (tr p) (c p) • c p -
      ((g p * dot (tr p) (a p) - h p * dot (tr p) (b p)) / D p) • a p -
      ((e p * dot (tr p) (b p) - h p * dot (tr p) (a p)) / D p) • b p) := by
  have htr_c : Continuous (fun p => dot (tr p) (c p)) := htr.inner hc
  have htr_a : Continuous (fun p => dot (tr p) (a p)) := htr.inner ha
  have htr_b : Continuous (fun p => dot (tr p) (b p)) := htr.inner hb
  exact ((htr.sub (htr_c.smul hc)).sub
    ((((hg.mul htr_a).sub (hh.mul htr_b)).div hD hD_ne).smul ha)).sub
    ((((he.mul htr_b).sub (hh.mul htr_a)).div hD hD_ne).smul hb)

private lemma continuous_meanCurvature {f : Lift} (hf : IsKleinBottle f) :
    Continuous (fun p : ℝ × ℝ => meanCurvature f p.1 p.2) := by
  have hc : Continuous (fun p : ℝ × ℝ => f p.1 p.2) := hf.1.continuous
  have ha : Continuous (fun p : ℝ × ℝ => du f p.1 p.2) := (contDiff_du hf.1).continuous
  have hb : Continuous (fun p : ℝ × ℝ => dv f p.1 p.2) := (contDiff_dv hf.1).continuous
  have huu := continuous_duu hf.1
  have huv := continuous_duv hf.1
  have hvv := continuous_dvv hf.1
  have hD := continuous_metricDet hf.1
  have hD_ne : ∀ p : ℝ × ℝ, metricDet f p.1 p.2 ≠ 0 :=
    fun p => (hf.2 p.1 p.2).2.2.2.ne'
  have he : Continuous (fun p : ℝ × ℝ => dot (du f p.1 p.2) (du f p.1 p.2)) := ha.inner ha
  have hg : Continuous (fun p : ℝ × ℝ => dot (dv f p.1 p.2) (dv f p.1 p.2)) := hb.inner hb
  have hh : Continuous (fun p : ℝ × ℝ => dot (du f p.1 p.2) (dv f p.1 p.2)) := ha.inner hb
  have htr : Continuous (fun p : ℝ × ℝ =>
      (dot (dv f p.1 p.2) (dv f p.1 p.2) / metricDet f p.1 p.2) • deriv (fun t => du f t p.2) p.1 -
      (2 * dot (du f p.1 p.2) (dv f p.1 p.2) / metricDet f p.1 p.2) • deriv (du f p.1) p.2 +
      (dot (du f p.1 p.2) (du f p.1 p.2) / metricDet f p.1 p.2) • deriv (dv f p.1) p.2) :=
    (((hg.div hD hD_ne).smul huu).sub
      (((continuous_const.mul hh).div hD hD_ne).smul huv)).add
      ((he.div hD hD_ne).smul hvv)
  exact continuous_meanCurvature_step hc ha hb htr he hg hh hD hD_ne

private noncomputable def areaIntegrand (f : Lift) (u v : ℝ) : ℝ :=
  Real.sqrt (metricDet f u v)

private noncomputable def willmoreIntegrand (f : Lift) (u v : ℝ) : ℝ :=
  (1 + ‖meanCurvature f u v‖ ^ 2 / 4) * Real.sqrt (metricDet f u v)

private lemma continuous_areaIntegrand {f : Lift} (hf : IsKleinBottle f) :
    Continuous (Function.uncurry (areaIntegrand f)) := by
  have heq : Function.uncurry (areaIntegrand f) = fun p : ℝ × ℝ => Real.sqrt (metricDet f p.1 p.2) :=
    funext fun ⟨_, _⟩ => rfl
  rw [heq]
  exact Real.continuous_sqrt.comp (continuous_metricDet hf.1)

private lemma continuous_willmoreIntegrand {f : Lift} (hf : IsKleinBottle f) :
    Continuous (Function.uncurry (willmoreIntegrand f)) := by
  have heq : Function.uncurry (willmoreIntegrand f) =
      fun p : ℝ × ℝ => (1 + ‖meanCurvature f p.1 p.2‖ ^ 2 / 4) * Real.sqrt (metricDet f p.1 p.2) :=
    funext fun ⟨_, _⟩ => rfl
  rw [heq]
  exact (continuous_const.add (((continuous_meanCurvature hf).norm.pow 2).div_const 4)).mul
    (Real.continuous_sqrt.comp (continuous_metricDet hf.1))

private noncomputable def surfaceArea (f : Lift) : ℝ :=
  ∫ u in 0..Real.pi, ∫ v in (-Real.pi)..Real.pi, Real.sqrt (metricDet f u v)

private lemma surfaceArea_eq_integrand (f : Lift) :
    surfaceArea f = ∫ u in 0..Real.pi, ∫ v in (-Real.pi)..Real.pi, areaIntegrand f u v := rfl

private lemma willmore_eq_integrand (f : Lift) :
    willmore f = ∫ u in 0..Real.pi, ∫ v in (-Real.pi)..Real.pi, willmoreIntegrand f u v := rfl

/-- Unconditional area lower bound `surfaceArea f ≤ willmore f` for every C² Klein bottle. -/
private lemma surfaceArea_le_willmore {f : Lift} (hf : IsKleinBottle f) :
    surfaceArea f ≤ willmore f := by
  have hca := continuous_areaIntegrand hf
  have hcw := continuous_willmoreIntegrand hf
  have hca_u : Continuous (fun u : ℝ => ∫ v in (-Real.pi)..Real.pi, areaIntegrand f u v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hca (-Real.pi) Real.pi
  have hcw_u : Continuous (fun u : ℝ => ∫ v in (-Real.pi)..Real.pi, willmoreIntegrand f u v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcw (-Real.pi) Real.pi
  rw [surfaceArea_eq_integrand, willmore_eq_integrand]
  refine intervalIntegral.integral_mono_on Real.pi_pos.le
    (hca_u.intervalIntegrable 0 Real.pi) (hcw_u.intervalIntegrable 0 Real.pi) fun u _ => ?_
  have hca_v : Continuous (areaIntegrand f u) := continuous_slice_v hca u
  have hcw_v : Continuous (willmoreIntegrand f u) := continuous_slice_v hcw u
  refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    (hca_v.intervalIntegrable _ _) (hcw_v.intervalIntegrable _ _) fun v _ => ?_
  unfold areaIntegrand willmoreIntegrand
  have hsq : 0 ≤ ‖meanCurvature f u v‖ ^ 2 / 4 := by positivity
  have hrt : 0 ≤ Real.sqrt (metricDet f u v) := Real.sqrt_nonneg _
  nlinarith

end Part3_RegularityAndAreaBound

section Part4_IsometryInvarianceAndZ2Halving

private lemma du_comp_isometry {f : Lift} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (R : Ambient ≃ₗᵢ[ℝ] Ambient) (u v : ℝ) :
    du (fun s t => R (f s t)) u v = R (du f u v) := by
  unfold du
  have hdiff : DifferentiableAt ℝ (fun t => f t v) u :=
    differentiableAt_slice_u (hf.differentiable (by norm_num) (u, v))
  exact deriv_clm_comp (L := R.toContinuousLinearMap) hdiff

private lemma dv_comp_isometry {f : Lift} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (R : Ambient ≃ₗᵢ[ℝ] Ambient) (u v : ℝ) :
    dv (fun s t => R (f s t)) u v = R (dv f u v) := by
  unfold dv
  have hdiff : DifferentiableAt ℝ (f u) v :=
    differentiableAt_slice_v (hf.differentiable (by norm_num) (u, v))
  exact deriv_clm_comp (L := R.toContinuousLinearMap) hdiff

private lemma metricDet_comp_isometry {f : Lift} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (R : Ambient ≃ₗᵢ[ℝ] Ambient) (u v : ℝ) :
    metricDet (fun s t => R (f s t)) u v = metricDet f u v := by
  unfold metricDet dot
  dsimp only
  rw [du_comp_isometry hf R, dv_comp_isometry hf R,
    R.inner_map_map, R.inner_map_map, R.inner_map_map]

private lemma isKleinBottle_comp_isometry {f : Lift} (hf : IsKleinBottle f)
    (R : Ambient ≃ₗᵢ[ℝ] Ambient) : IsKleinBottle (fun u v => R (f u v)) := by
  refine ⟨R.toContinuousLinearMap.contDiff.comp hf.1, fun u v => ?_⟩
  rcases hf.2 u v with ⟨h1, h2, h3, h4⟩
  refine ⟨congrArg R h1, congrArg R h2, ?_, ?_⟩
  · rw [R.norm_map, h3]
  · rw [metricDet_comp_isometry hf.1 R]; exact h4

private lemma meanCurvature_comp_isometry {f : Lift} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (R : Ambient ≃ₗᵢ[ℝ] Ambient) (u v : ℝ) :
    meanCurvature (fun s t => R (f s t)) u v = R (meanCurvature f u v) := by
  have hdu := contDiff_du hf
  have hdv := contDiff_dv hf
  have huu : deriv (fun t => du (fun s r => R (f s r)) t v) u =
      R (deriv (fun t => du f t v) u) := by
    have hfun : (fun t => du (fun s r => R (f s r)) t v) = fun t => R (du f t v) :=
      funext fun t => du_comp_isometry hf R t v
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (fun t => du f t v) u :=
      differentiableAt_slice_u (hdu.differentiable (by norm_num) (u, v))
    exact deriv_clm_comp (L := R.toContinuousLinearMap) hdiff
  have huv : deriv (du (fun s r => R (f s r)) u) v = R (deriv (du f u) v) := by
    have hfun : du (fun s r => R (f s r)) u = fun s => R (du f u s) :=
      funext fun s => du_comp_isometry hf R u s
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (du f u) v :=
      differentiableAt_slice_v (hdu.differentiable (by norm_num) (u, v))
    exact deriv_clm_comp (L := R.toContinuousLinearMap) hdiff
  have hvv : deriv (dv (fun s r => R (f s r)) u) v = R (deriv (dv f u) v) := by
    have hfun : dv (fun s r => R (f s r)) u = fun s => R (dv f u s) :=
      funext fun s => dv_comp_isometry hf R u s
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (dv f u) v :=
      differentiableAt_slice_v (hdv.differentiable (by norm_num) (u, v))
    exact deriv_clm_comp (L := R.toContinuousLinearMap) hdiff
  unfold meanCurvature
  dsimp only
  rw [du_comp_isometry hf R, dv_comp_isometry hf R, metricDet_comp_isometry hf R,
    huu, huv, hvv]
  have hdot : ∀ x y : Ambient, dot (R x) (R y) = dot x y := fun x y => R.inner_map_map x y
  simp only [hdot, ← map_smul, ← map_sub, ← map_add]

private lemma surfaceArea_comp_isometry {f : Lift} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (R : Ambient ≃ₗᵢ[ℝ] Ambient) :
    surfaceArea (fun u v => R (f u v)) = surfaceArea f := by
  unfold surfaceArea
  simp_rw [metricDet_comp_isometry hf R]

private lemma willmore_comp_isometry {f : Lift} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (R : Ambient ≃ₗᵢ[ℝ] Ambient) :
    willmore (fun u v => R (f u v)) = willmore f := by
  unfold willmore
  simp_rw [meanCurvature_comp_isometry hf R, R.norm_map, metricDet_comp_isometry hf R]

/-- The `180°`-rotation `(-x₀, -x₁, x₂, x₃)` in `O(4)` fixing the equatorial great circle
`x₀ = x₁ = 0`. -/
private noncomputable def z2Refl : Ambient ≃ₗᵢ[ℝ] Ambient :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun x => mkAmb (-x 0) (-x 1) (x 2) (x 3)
      map_add' := fun x y => by ext i; fin_cases i <;> simp [mkAmb_apply_0, mkAmb_apply_1, mkAmb_apply_2, mkAmb_apply_3] <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [mkAmb_apply_0, mkAmb_apply_1, mkAmb_apply_2, mkAmb_apply_3]
      invFun := fun x => mkAmb (-x 0) (-x 1) (x 2) (x 3)
      left_inv := fun x => by ext i; fin_cases i <;> simp [mkAmb_apply_0, mkAmb_apply_1, mkAmb_apply_2, mkAmb_apply_3]
      right_inv := fun x => by ext i; fin_cases i <;> simp [mkAmb_apply_0, mkAmb_apply_1, mkAmb_apply_2, mkAmb_apply_3] }
    (fun x => by
      have hsq : ‖mkAmb (-x 0) (-x 1) (x 2) (x 3)‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sq_eq_dot, norm_sq_eq_dot, dot_eq_sum, dot_eq_sum]
        simp only [mkAmb_apply_0, mkAmb_apply_1, mkAmb_apply_2, mkAmb_apply_3]
        ring
      have heq : ‖mkAmb (-x 0) (-x 1) (x 2) (x 3)‖ = ‖x‖ := by
        nlinarith [norm_nonneg x, norm_nonneg (mkAmb (-x 0) (-x 1) (x 2) (x 3))]
      exact le_of_eq heq)
    (fun x => by
      have hsq : ‖mkAmb (-x 0) (-x 1) (x 2) (x 3)‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sq_eq_dot, norm_sq_eq_dot, dot_eq_sum, dot_eq_sum]
        simp only [mkAmb_apply_0, mkAmb_apply_1, mkAmb_apply_2, mkAmb_apply_3]
        ring
      have heq : ‖mkAmb (-x 0) (-x 1) (x 2) (x 3)‖ = ‖x‖ := by
        nlinarith [norm_nonneg x, norm_nonneg (mkAmb (-x 0) (-x 1) (x 2) (x 3))]
      exact le_of_eq heq)

private lemma willmoreIntegrand_reflect_v {f : Lift} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (c u v : ℝ) :
    willmoreIntegrand (fun s t => f s (c - t)) u v = willmoreIntegrand f u (c - v) := by
  have hdu_c : ∀ s t, du (fun s' t' => f s' (c - t')) s t = du f s (c - t) :=
    fun _ _ => rfl
  have hdv_c : ∀ s t, dv (fun s' t' => f s' (c - t')) s t = -dv f s (c - t) := by
    intro s t
    unfold dv
    have hdiff : DifferentiableAt ℝ (f s) (c - t) :=
      differentiableAt_slice_v (hf.differentiable (by norm_num) (s, c - t))
    exact deriv_comp_const_sub hdiff
  have hD_c : metricDet (fun s t => f s (c - t)) u v = metricDet f u (c - v) := by
    unfold metricDet dot
    dsimp only
    rw [hdu_c, hdv_c, inner_neg_left, inner_neg_right, inner_neg_right]
    ring
  have hdu_smooth := contDiff_du hf
  have hdv_smooth := contDiff_dv hf
  have huu_c : deriv (fun t => du (fun s r => f s (c - r)) t v) u =
      deriv (fun t => du f t (c - v)) u := rfl
  have huv_c : deriv (du (fun s r => f s (c - r)) u) v = -deriv (du f u) (c - v) := by
    have hfun : du (fun s r => f s (c - r)) u = fun t => du f u (c - t) :=
      funext fun t => hdu_c u t
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (du f u) (c - v) :=
      differentiableAt_slice_v (hdu_smooth.differentiable (by norm_num) (u, c - v))
    exact deriv_comp_const_sub hdiff
  have hvv_c : deriv (dv (fun s r => f s (c - r)) u) v = deriv (dv f u) (c - v) := by
    have hfun : dv (fun s r => f s (c - r)) u = fun t => -dv f u (c - t) :=
      funext fun t => hdv_c u t
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (dv f u) (c - v) :=
      differentiableAt_slice_v (hdv_smooth.differentiable (by norm_num) (u, c - v))
    have hneg : deriv (fun t => -(dv f u (c - t))) v = -deriv (fun t => dv f u (c - t)) v :=
      deriv.neg
    rw [hneg, deriv_comp_const_sub hdiff, neg_neg]
  have hH_c : meanCurvature (fun s t => f s (c - t)) u v = meanCurvature f u (c - v) := by
    unfold meanCurvature
    dsimp only
    rw [hdu_c, hdv_c, hD_c, huu_c, huv_c, hvv_c]
    have h1 : dot (-dv f u (c - v)) (-dv f u (c - v)) = dot (dv f u (c - v)) (dv f u (c - v)) := by
      unfold dot; rw [inner_neg_left, inner_neg_right, neg_neg]
    have h2 : dot (du f u (c - v)) (-dv f u (c - v)) = -dot (du f u (c - v)) (dv f u (c - v)) := by
      unfold dot; rw [inner_neg_right]
    have h3 : ∀ x : Ambient, dot x (-dv f u (c - v)) = -dot x (dv f u (c - v)) := by
      intro x; unfold dot; rw [inner_neg_right]
    rw [h1, h2]
    set tr : Ambient :=
      (dot (dv f u (c - v)) (dv f u (c - v)) / metricDet f u (c - v)) •
        deriv (fun t => du f t (c - v)) u -
      (2 * dot (du f u (c - v)) (dv f u (c - v)) / metricDet f u (c - v)) •
        deriv (du f u) (c - v) +
      (dot (du f u (c - v)) (du f u (c - v)) / metricDet f u (c - v)) •
        deriv (dv f u) (c - v)
    have htr_eq : (dot (dv f u (c - v)) (dv f u (c - v)) / metricDet f u (c - v)) •
          deriv (fun t => du f t (c - v)) u -
        (2 * -dot (du f u (c - v)) (dv f u (c - v)) / metricDet f u (c - v)) •
          -deriv (du f u) (c - v) +
        (dot (du f u (c - v)) (du f u (c - v)) / metricDet f u (c - v)) •
          deriv (dv f u) (c - v) = tr := by
      dsimp only [tr]
      congr 1; congr 1
      rw [smul_neg, mul_neg, neg_div, neg_smul, neg_neg]
    rw [htr_eq]
    simp only [h3, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, smul_neg]
    have halongB : (-(dot (du f u (c - v)) (du f u (c - v)) *
          dot tr (dv f u (c - v))) +
        dot (du f u (c - v)) (dv f u (c - v)) * dot tr (du f u (c - v))) / metricDet f u (c - v) =
      -((dot (du f u (c - v)) (du f u (c - v)) *
          dot tr (dv f u (c - v)) -
        dot (du f u (c - v)) (dv f u (c - v)) * dot tr (du f u (c - v))) / metricDet f u (c - v)) := by
      ring
    rw [halongB, neg_smul, ← sub_eq_add_neg]
  unfold willmoreIntegrand
  rw [hH_c, hD_c]

/-- Exact reflection halving: for every equatorial `Z₂`-symmetric Klein bottle, the Willmore
energy equals twice the Möbius-band Willmore energy on `|v| ≤ π / 2`. -/
private lemma willmore_eq_two_mul_halfWillmore {f : Lift} (hf : IsKleinBottle f)
    (hsym : ∀ u v : ℝ, f u (Real.pi - v) 0 = -f u v 0 ∧ f u (Real.pi - v) 1 = -f u v 1 ∧
      f u (Real.pi - v) 2 = f u v 2 ∧ f u (Real.pi - v) 3 = f u v 3) :
    willmore f = 2 * ∫ u in 0..Real.pi, ∫ v in (-Real.pi / 2)..(Real.pi / 2),
      (1 + ‖meanCurvature f u v‖ ^ 2 / 4) * Real.sqrt (metricDet f u v) := by
  have hpi_eq : (fun u v => f u (Real.pi - v)) = (fun u v => z2Refl (f u v)) := by
    funext u v
    ext i
    rcases hsym u v with ⟨h0, h1, h2, h3⟩
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hmpi_eq : (fun u v => f u (-Real.pi - v)) = (fun u v => z2Refl (f u v)) := by
    funext u v
    have hshift : -Real.pi - v + 2 * Real.pi = Real.pi - v := by ring
    have hper := (hf.2 u (-Real.pi - v)).2.1
    rw [hshift] at hper
    rw [← hper]
    exact congrFun (congrFun hpi_eq u) v
  have hW_pi : ∀ u v, willmoreIntegrand f u (Real.pi - v) = willmoreIntegrand f u v := by
    intro u v
    rw [← willmoreIntegrand_reflect_v hf.1 Real.pi u v, hpi_eq]
    unfold willmoreIntegrand
    rw [meanCurvature_comp_isometry hf.1 z2Refl, z2Refl.norm_map,
      metricDet_comp_isometry hf.1 z2Refl]
  have hW_mpi : ∀ u v, willmoreIntegrand f u (-Real.pi - v) = willmoreIntegrand f u v := by
    intro u v
    rw [← willmoreIntegrand_reflect_v hf.1 (-Real.pi) u v, hmpi_eq]
    unfold willmoreIntegrand
    rw [meanCurvature_comp_isometry hf.1 z2Refl, z2Refl.norm_map,
      metricDet_comp_isometry hf.1 z2Refl]
  have hcw := continuous_willmoreIntegrand hf
  have hinner : ∀ u : ℝ,
      ∫ v in (-Real.pi)..Real.pi, willmoreIntegrand f u v =
      2 * ∫ v in (-Real.pi / 2)..(Real.pi / 2), willmoreIntegrand f u v := fun u =>
    integral_halving_of_symm (continuous_slice_v hcw u) (hW_pi u) (hW_mpi u)
  rw [willmore_eq_integrand]
  have houter : (∫ u in 0..Real.pi, ∫ v in (-Real.pi)..Real.pi, willmoreIntegrand f u v) =
      ∫ u in 0..Real.pi, 2 * ∫ v in (-Real.pi / 2)..(Real.pi / 2), willmoreIntegrand f u v := by
    refine intervalIntegral.integral_congr fun u _ => hinner u
  rw [houter, intervalIntegral.integral_const_mul]
  rfl

end Part4_IsometryInvarianceAndZ2Halving

section Reduction

/-- Hypothesis 1 (Bernstein-Ketover arXiv:2609.26745, Conjecture 4):
Every equatorial `Z₂`-symmetric low-area immersed Klein bottle in `S^3` (symmetric under
`v ↦ π - v` paired with `(-x₀, -x₁, x₂, x₃)`, whose `|v| ≤ π / 2` half is a Möbius band bounded
by the equatorial great circle `x₀ = x₁ = 0`) has Möbius-band Willmore energy at least
`lawsonArea`. -/
def H1 : Prop :=
  ∀ f : Lift, IsKleinBottle f →
    (∫ u in 0..Real.pi, ∫ v in (-Real.pi)..Real.pi, Real.sqrt (metricDet f u v)) <
      2 * lawsonArea →
    (∀ u v : ℝ, f u (Real.pi - v) 0 = -f u v 0 ∧ f u (Real.pi - v) 1 = -f u v 1 ∧
      f u (Real.pi - v) 2 = f u v 2 ∧ f u (Real.pi - v) 3 = f u v 3) →
    lawsonArea ≤ ∫ u in 0..Real.pi, ∫ v in (-Real.pi / 2)..(Real.pi / 2),
      (1 + ‖meanCurvature f u v‖ ^ 2 / 4) * Real.sqrt (metricDet f u v)

/-- Hypothesis 2 (Open Kusner Conjecture for non-`Z₂`-symmetric low-area Klein bottles):
Every low-area immersed Klein bottle in `S^3` that is not `O(4)`-congruent to an equatorial
`Z₂`-symmetric Klein bottle has Willmore energy at least `2 * lawsonArea`. -/
def H2 : Prop :=
  ∀ f : Lift, IsKleinBottle f →
    (∫ u in 0..Real.pi, ∫ v in (-Real.pi)..Real.pi, Real.sqrt (metricDet f u v)) <
      2 * lawsonArea →
    (¬ ∃ R : Ambient ≃ₗᵢ[ℝ] Ambient,
      ∀ u v : ℝ, R (f u (Real.pi - v)) 0 = -R (f u v) 0 ∧ R (f u (Real.pi - v)) 1 = -R (f u v) 1 ∧
        R (f u (Real.pi - v)) 2 = R (f u v) 2 ∧ R (f u (Real.pi - v)) 3 = R (f u v) 3) →
    2 * lawsonArea ≤ willmore f

/-- Main reduction theorem: `H1` (Möbius-band / `Z₂`-symmetric case) and `H2`
(non-`Z₂`-symmetric low-area case) imply Kusner's Conjecture. -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_26745_c2.main := by
  intro h1 h2 f hf
  by_cases hArea : 2 * lawsonArea ≤ surfaceArea f
  · exact le_trans hArea (surfaceArea_le_willmore hf)
  · have hAreaLt : surfaceArea f < 2 * lawsonArea := lt_of_not_ge hArea
    by_cases hSym : ∃ R : Ambient ≃ₗᵢ[ℝ] Ambient,
        ∀ u v : ℝ, R (f u (Real.pi - v)) 0 = -R (f u v) 0 ∧
          R (f u (Real.pi - v)) 1 = -R (f u v) 1 ∧
          R (f u (Real.pi - v)) 2 = R (f u v) 2 ∧
          R (f u (Real.pi - v)) 3 = R (f u v) 3
    · rcases hSym with ⟨R, hR⟩
      let g : Lift := fun u v => R (f u v)
      have hg_kb : IsKleinBottle g := isKleinBottle_comp_isometry hf R
      have hg_area : surfaceArea g < 2 * lawsonArea := by
        simpa [g, surfaceArea_comp_isometry hf.1 R] using hAreaLt
      have hhalf := h1 g hg_kb hg_area hR
      have hwh : willmore g = 2 * ∫ u in 0..Real.pi, ∫ v in (-Real.pi / 2)..(Real.pi / 2),
          (1 + ‖meanCurvature g u v‖ ^ 2 / 4) * Real.sqrt (metricDet g u v) :=
        willmore_eq_two_mul_halfWillmore hg_kb hR
      have hwg : willmore g = willmore f := willmore_comp_isometry hf.1 R
      linarith
    · exact h2 f hf hAreaLt hSym

/-- Exact equivalence certificate: Kusner's Conjecture implies both `H1` and `H2`. -/
private lemma main_implies : type_of% @OMA.S_arxiv_2609_26745_c2.main → H1 ∧ H2 := by
  intro hmain
  refine ⟨?_, fun f hf _ _ => hmain f hf⟩
  intro f hf _ hsym
  have hw := hmain f hf
  rw [willmore_eq_two_mul_halfWillmore hf hsym] at hw
  linarith

end Reduction

end OMA.R_arxiv_2609_26745_c2_R1
