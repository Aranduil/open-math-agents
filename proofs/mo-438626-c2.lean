import OMAStatements.S_mo_438626_c2

open OMA.S_mo_438626_c2

namespace OMA.P_mo_438626_c2

-- Section 0: Basic 2D geometry and support functions

def subPt (a b : Point) : Point := (a.1 - b.1, a.2 - b.2)
def addPt (a b : Point) : Point := (a.1 + b.1, a.2 + b.2)
def negPt (a : Point) : Point := (-a.1, -a.2)
def smulPt (r : ℝ) (a : Point) : Point := (r * a.1, r * a.2)
def cross (a b : Point) : ℝ := a.1 * b.2 - a.2 * b.1
def rot90 (a : Point) : Point := (-a.2, a.1)
def normSq (a : Point) : ℝ := dot a a
noncomputable def normPt (a : Point) : ℝ := Real.sqrt (normSq a)
noncomputable def uAngle (θ : ℝ) : Point := (Real.cos θ, Real.sin θ)

def unitVec (u : Point) : Prop := dot u u = 1

def hT (t : Triangle) (u : Point) : ℝ :=
  max (dot t.1 u) (max (dot t.2.1 u) (dot t.2.2 u))

def quad (e : Ellipse) (u : Point) : ℝ :=
  e.2.1 * u.1 ^ 2 + 2 * e.2.2.1 * u.1 * u.2 + e.2.2.2 * u.2 ^ 2

def bilin (e : Ellipse) (u v : Point) : ℝ :=
  e.2.1 * u.1 * v.1 + e.2.2.1 * (u.1 * v.2 + u.2 * v.1) + e.2.2.2 * u.2 * v.2

noncomputable def hE (e : Ellipse) (u : Point) : ℝ :=
  dot e.1 u + Real.sqrt (quad e u)

def semipos (e : Ellipse) : Prop :=
  0 ≤ e.2.1 ∧ 0 ≤ e.2.2.2 ∧ e.2.2.1 ^ 2 ≤ e.2.1 * e.2.2.2

lemma dot_comm (u v : Point) : dot u v = dot v u := by
  simp [dot]; ring

lemma dot_add_left (u v w : Point) : dot (addPt u v) w = dot u w + dot v w := by
  simp [dot, addPt]; ring

lemma dot_add_right (u v w : Point) : dot u (addPt v w) = dot u v + dot u w := by
  simp [dot, addPt]; ring

lemma dot_sub_left (u v w : Point) : dot (subPt u v) w = dot u w - dot v w := by
  simp [dot, subPt]; ring

lemma dot_sub_right (u v w : Point) : dot u (subPt v w) = dot u v - dot u w := by
  simp [dot, subPt]; ring

lemma dot_smul_left (r : ℝ) (u v : Point) : dot (smulPt r u) v = r * dot u v := by
  simp [dot, smulPt]; ring

lemma dot_smul_right (r : ℝ) (u v : Point) : dot u (smulPt r v) = r * dot u v := by
  simp [dot, smulPt]; ring

lemma dot_neg_right (u v : Point) : dot u (negPt v) = -dot u v := by
  simp [dot, negPt]; ring

lemma dot_neg_left (u v : Point) : dot (negPt u) v = -dot u v := by
  simp [dot, negPt]; ring

lemma normSq_nonneg (u : Point) : 0 ≤ normSq u := by
  simp [normSq, dot]; nlinarith

lemma normSq_eq_zero_iff (u : Point) : normSq u = 0 ↔ u = (0, 0) := by
  constructor
  · intro h
    have h1 : u.1 ^ 2 + u.2 ^ 2 = 0 := by simpa [normSq, dot, sq] using h
    have hx : u.1 = 0 := by nlinarith
    have hy : u.2 = 0 := by nlinarith
    exact Prod.ext hx hy
  · rintro rfl; simp [normSq, dot]

lemma normPt_nonneg (u : Point) : 0 ≤ normPt u := Real.sqrt_nonneg _

lemma normPt_sq (u : Point) : normPt u ^ 2 = normSq u :=
  Real.sq_sqrt (normSq_nonneg u)

lemma normPt_pos_iff (u : Point) : 0 < normPt u ↔ u ≠ (0, 0) := by
  rw [normPt, Real.sqrt_pos, lt_iff_le_and_ne]
  simp only [normSq_nonneg, true_and]
  rw [ne_comm, ne_eq, normSq_eq_zero_iff]

lemma normPt_smul_nonneg {r : ℝ} (hr : 0 ≤ r) (u : Point) :
    normPt (smulPt r u) = r * normPt u := by
  simp only [normPt, normSq, dot, smulPt]
  rw [show r * u.1 * (r * u.1) + r * u.2 * (r * u.2) = r ^ 2 * (u.1 * u.1 + u.2 * u.2) by ring]
  rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

lemma dot_le_normPt_mul (u v : Point) : dot u v ≤ normPt u * normPt v := by
  have hsq : (dot u v) ^ 2 ≤ normSq u * normSq v := by
    simp only [normSq, dot]
    nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
  have h1 : (dot u v) ^ 2 ≤ (normPt u * normPt v) ^ 2 := by
    rw [mul_pow, normPt_sq, normPt_sq]; exact hsq
  exact le_of_sq_le_sq h1 (mul_nonneg (normPt_nonneg u) (normPt_nonneg v))

lemma abs_dot_le_normPt_mul (u v : Point) : |dot u v| ≤ normPt u * normPt v := by
  rw [abs_le]
  refine ⟨?_, dot_le_normPt_mul u v⟩
  have h := dot_le_normPt_mul (negPt u) v
  have hnorm : normPt (negPt u) = normPt u := by
    simp [normPt, normSq, dot, negPt]
  rw [hnorm, dot_neg_left] at h
  linarith

lemma dot_le_one_of_unit {u v : Point} (hu : unitVec u) (hv : unitVec v) :
    dot u v ≤ 1 := by
  have h := dot_le_normPt_mul u v
  have h1 : normPt u = 1 := by simp [normPt, normSq, show dot u u = 1 from hu]
  have h2 : normPt v = 1 := by simp [normPt, normSq, show dot v v = 1 from hv]
  rw [h1, h2, mul_one] at h
  exact h

lemma eq_of_unit_dot_one {u v : Point} (hu : unitVec u) (hv : unitVec v)
    (hd : dot u v = 1) : u = v := by
  have hsq : normSq (subPt u v) = 0 := by
    have : normSq (subPt u v) = dot u u - 2 * dot u v + dot v v := by
      simp [normSq, subPt, dot]; ring
    rw [this, hu, hv, hd]; ring
  have hsub := (normSq_eq_zero_iff (subPt u v)).mp hsq
  have h1 : u.1 - v.1 = 0 := congrArg Prod.fst hsub
  have h2 : u.2 - v.2 = 0 := congrArg Prod.snd hsub
  exact Prod.ext (by linarith) (by linarith)

lemma unitVec_uAngle (θ : ℝ) : unitVec (uAngle θ) := by
  simp [unitVec, uAngle, dot, ← sq, Real.cos_sq_add_sin_sq]

lemma unitVec_neg {u : Point} (hu : unitVec u) : unitVec (negPt u) := by
  simpa [unitVec, negPt, dot] using hu

lemma unitVec_normalize {u : Point} (hu : u ≠ (0, 0)) :
    unitVec (smulPt (1 / normPt u) u) := by
  have hp : 0 < normPt u := (normPt_pos_iff u).mpr hu
  have hsq : normPt u ^ 2 = normSq u := normPt_sq u
  simp only [unitVec, smulPt, dot]
  have hns : u.1 * u.1 + u.2 * u.2 = normPt u ^ 2 := by
    rw [hsq]; simp [normSq, dot]
  field_simp [hp.ne']
  nlinarith

lemma normPt_add_lt_two {u v : Point} (hu : unitVec u) (hv : unitVec v)
    (hne : u ≠ v) (hne_neg : u ≠ negPt v) :
    0 < normPt (addPt u v) ∧ normPt (addPt u v) < 2 := by
  have hpos : addPt u v ≠ (0, 0) := by
    intro h
    apply hne_neg
    have h1 : u.1 + v.1 = 0 := congrArg Prod.fst h
    have h2 : u.2 + v.2 = 0 := congrArg Prod.snd h
    exact Prod.ext (by dsimp [negPt]; linarith) (by dsimp [negPt]; linarith)
  refine ⟨(normPt_pos_iff _).mpr hpos, ?_⟩
  have hlt : dot u v < 1 := by
    refine lt_of_le_of_ne (dot_le_one_of_unit hu hv) ?_
    intro hd
    exact hne (eq_of_unit_dot_one hu hv hd)
  have hsq : normSq (addPt u v) < 4 := by
    have : normSq (addPt u v) = dot u u + 2 * dot u v + dot v v := by
      simp [normSq, addPt, dot]; ring
    rw [this, hu, hv]; linarith
  have hsq2 : normPt (addPt u v) ^ 2 < 2 ^ 2 := by
    rw [normPt_sq]; linarith
  nlinarith [normPt_nonneg (addPt u v)]

lemma exists_angle_of_unit {u : Point} (hu : unitVec u) :
    ∃ θ ∈ Set.Ico 0 (2 * Real.pi), uAngle θ = u := by
  let z : ℂ := ⟨u.1, u.2⟩
  have hz : z ≠ 0 := by
    intro h
    have h1 : u.1 = 0 := congrArg Complex.re h
    have h2 : u.2 = 0 := congrArg Complex.im h
    simp [unitVec, dot, h1, h2] at hu
  have hnorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have h1 : u.1 * u.1 + u.2 * u.2 = 1 := hu
    simp [z, h1]
  have hcos : Real.cos (Complex.arg z) = u.1 := by
    rw [Complex.cos_arg hz, hnorm, div_one]
  have hsin : Real.sin (Complex.arg z) = u.2 := by
    rw [Complex.sin_arg, hnorm, div_one]
  have hlt : -Real.pi < Complex.arg z := Complex.neg_pi_lt_arg z
  have hle : Complex.arg z ≤ Real.pi := Complex.arg_le_pi z
  by_cases h0 : 0 ≤ Complex.arg z
  · refine ⟨Complex.arg z, ⟨h0, by linarith [Real.pi_pos]⟩, ?_⟩
    exact Prod.ext hcos hsin
  · push Not at h0
    refine ⟨Complex.arg z + 2 * Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
    simp [uAngle, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos, hsin]

lemma uAngle_add_two_pi (θ : ℝ) : uAngle (θ + 2 * Real.pi) = uAngle θ := by
  simp [uAngle, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma uAngle_add_pi (θ : ℝ) : uAngle (θ + Real.pi) = negPt (uAngle θ) := by
  simp [uAngle, negPt, Real.cos_add_pi, Real.sin_add_pi]

lemma uAngle_inj_Ico {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Set.Ico 0 (2 * Real.pi))
    (h₂ : θ₂ ∈ Set.Ico 0 (2 * Real.pi)) (heq : uAngle θ₁ = uAngle θ₂) :
    θ₁ = θ₂ := by
  have hcos : Real.cos θ₁ = Real.cos θ₂ := congrArg Prod.fst heq
  have hsin : Real.sin θ₁ = Real.sin θ₂ := congrArg Prod.snd heq
  have hc : Real.cos (θ₁ - θ₂) = 1 := by
    rw [Real.cos_sub, hcos, hsin, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  rw [Real.cos_eq_one_iff] at hc
  rcases hc with ⟨k, hk⟩
  have hk0 : k = 0 := by
    by_contra hne
    rcases le_or_gt k 0 with hk' | hk'
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (lt_of_le_of_ne hk' hne)
      nlinarith [Real.pi_pos, h₁.1, h₂.2]
    · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'
      nlinarith [Real.pi_pos, h₁.2, h₂.1]
  subst hk0
  simp at hk
  linarith

open Classical in
noncomputable def angleOf (u : Point) : ℝ :=
  if hu : unitVec u then (exists_angle_of_unit hu).choose else 0

open Classical in
lemma angleOf_mem {u : Point} (hu : unitVec u) :
    angleOf u ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [angleOf, dif_pos hu]
  exact (exists_angle_of_unit hu).choose_spec.1

open Classical in
lemma uAngle_angleOf {u : Point} (hu : unitVec u) :
    uAngle (angleOf u) = u := by
  rw [angleOf, dif_pos hu]
  exact (exists_angle_of_unit hu).choose_spec.2

lemma angleOf_injOn : Set.InjOn angleOf { u : Point | unitVec u } := by
  intro u hu v hv heq
  rw [← uAngle_angleOf hu, ← uAngle_angleOf hv, heq]

lemma positive_imp_semipos {e : Ellipse} (he : positive e) : semipos e := by
  rcases he with ⟨ha, hdet⟩
  have hc : 0 ≤ e.2.2.2 := by nlinarith [sq_nonneg e.2.2.1]
  exact ⟨ha.le, hc, hdet.le⟩

lemma quad_nonneg_of_semipos {e : Ellipse} (he : semipos e) (u : Point) : 0 ≤ quad e u := by
  rcases he with ⟨ha, hc, hdet⟩
  simp only [quad]
  by_cases ha0 : e.2.1 = 0
  · have hb0 : e.2.2.1 = 0 := by
      have : e.2.2.1 ^ 2 ≤ 0 := by simpa [ha0] using hdet
      nlinarith [sq_nonneg e.2.2.1]
    simp only [ha0, hb0, zero_mul, add_zero, zero_add, mul_zero]
    exact mul_nonneg hc (sq_nonneg u.2)
  · have ha_pos : 0 < e.2.1 := lt_of_le_of_ne ha (Ne.symm ha0)
    have hmul : 0 ≤ e.2.1 * quad e u := by
      dsimp only [quad]
      have hring : e.2.1 * (e.2.1 * u.1 ^ 2 + 2 * e.2.2.1 * u.1 * u.2 + e.2.2.2 * u.2 ^ 2) =
          (e.2.1 * u.1 + e.2.2.1 * u.2) ^ 2 + (e.2.1 * e.2.2.2 - e.2.2.1 ^ 2) * u.2 ^ 2 := by
        ring
      rw [hring]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right hmul ha_pos

lemma quad_pos_of_positive {e : Ellipse} (he : positive e) {u : Point} (hu : u ≠ (0, 0)) :
    0 < quad e u := by
  rcases he with ⟨ha, hdet⟩
  have hmul : 0 < e.2.1 * quad e u := by
    have hring : e.2.1 * quad e u =
        (e.2.1 * u.1 + e.2.2.1 * u.2) ^ 2 + (e.2.1 * e.2.2.2 - e.2.2.1 ^ 2) * u.2 ^ 2 := by
      simp [quad]; ring
    rw [hring]
    by_cases hu2 : u.2 = 0
    · have hu1 : u.1 ≠ 0 := fun h => hu (Prod.ext h hu2)
      simp only [hu2, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      positivity
    · have h2 : 0 < (e.2.1 * e.2.2.2 - e.2.2.1 ^ 2) * u.2 ^ 2 :=
        mul_pos (sub_pos.mpr hdet) (sq_pos_iff.mpr hu2)
      linarith [sq_nonneg (e.2.1 * u.1 + e.2.2.1 * u.2)]
  exact pos_of_mul_pos_right hmul ha.le

lemma quad_pos_of_unit {e : Ellipse} (he : positive e) {u : Point} (hu : unitVec u) :
    0 < quad e u := by
  apply quad_pos_of_positive he
  intro h
  simp [unitVec, dot, h] at hu

lemma bilin_sq_le {e : Ellipse} (he : semipos e) (u v : Point) :
    (bilin e u v) ^ 2 ≤ quad e u * quad e v := by
  by_cases hv : quad e v = 0
  · have hquad_all : ∀ t : ℝ, 0 ≤ quad e (addPt u (smulPt t v)) :=
      fun t => quad_nonneg_of_semipos he _
    have hquad_exp : ∀ t : ℝ, quad e (addPt u (smulPt t v)) =
        quad e u + 2 * t * bilin e u v + t ^ 2 * quad e v := by
      intro t; simp [quad, bilin, addPt, smulPt]; ring
    have hb0 : bilin e u v = 0 := by
      by_contra hne
      have h1 := hquad_all (-(quad e u + 1) / (2 * bilin e u v))
      rw [hquad_exp, hv, mul_zero, add_zero] at h1
      have h2 : 2 * (-(quad e u + 1) / (2 * bilin e u v)) * bilin e u v = -(quad e u + 1) := by
        field_simp [hne]
      linarith
    rw [hb0, hv, mul_zero, sq, zero_mul]
  · have hv_pos : 0 < quad e v := lt_of_le_of_ne (quad_nonneg_of_semipos he v) (Ne.symm hv)
    have h1 := quad_nonneg_of_semipos he (addPt (smulPt (quad e v) u) (smulPt (-bilin e u v) v))
    have hring : quad e (addPt (smulPt (quad e v) u) (smulPt (-bilin e u v) v)) =
        quad e v * (quad e u * quad e v - (bilin e u v) ^ 2) := by
      simp [quad, bilin, addPt, smulPt]; ring
    rw [hring] at h1
    nlinarith [nonneg_of_mul_nonneg_right h1 hv_pos]

lemma bilin_le_sqrt_mul {e : Ellipse} (he : semipos e) (u v : Point) :
    bilin e u v ≤ Real.sqrt (quad e u) * Real.sqrt (quad e v) := by
  have hb := bilin_sq_le he u v
  have hsq : (Real.sqrt (quad e u) * Real.sqrt (quad e v)) ^ 2 = quad e u * quad e v := by
    rw [mul_pow, Real.sq_sqrt (quad_nonneg_of_semipos he u),
      Real.sq_sqrt (quad_nonneg_of_semipos he v)]
  rw [← hsq] at hb
  exact le_of_sq_le_sq hb (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma sqrt_quad_subadd {e : Ellipse} (he : semipos e) (u v : Point) :
    Real.sqrt (quad e (addPt u v)) ≤ Real.sqrt (quad e u) + Real.sqrt (quad e v) := by
  have h1 : quad e (addPt u v) = quad e u + 2 * bilin e u v + quad e v := by
    simp [quad, bilin, addPt]; ring
  have h2 := bilin_le_sqrt_mul he u v
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg (quad e u)) (Real.sqrt_nonneg (quad e v)))]
  apply Real.sqrt_le_sqrt
  have hsq : (Real.sqrt (quad e u) + Real.sqrt (quad e v)) ^ 2 =
      quad e u + 2 * (Real.sqrt (quad e u) * Real.sqrt (quad e v)) + quad e v := by
    rw [add_sq, Real.sq_sqrt (quad_nonneg_of_semipos he u),
      Real.sq_sqrt (quad_nonneg_of_semipos he v)]
    ring
  linarith

lemma hE_subadd {e : Ellipse} (he : semipos e) (u v : Point) :
    hE e (addPt u v) ≤ hE e u + hE e v := by
  simp only [hE]
  rw [dot_add_right]
  linarith [sqrt_quad_subadd he u v]

lemma hE_smul_nonneg (e : Ellipse) {r : ℝ} (hr : 0 ≤ r) (u : Point) :
    hE e (smulPt r u) = r * hE e u := by
  simp only [hE, dot_smul_right]
  have hq : quad e (smulPt r u) = r ^ 2 * quad e u := by
    simp [quad, smulPt]; ring
  rw [hq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  ring

lemma hT_subadd (t : Triangle) (u v : Point) :
    hT t (addPt u v) ≤ hT t u + hT t v := by
  simp only [hT, dot_add_right]
  rcases max_choice (dot t.1 u + dot t.1 v)
      (max (dot t.2.1 u + dot t.2.1 v) (dot t.2.2 u + dot t.2.2 v)) with h | h
  · rw [h]; linarith [le_max_left (dot t.1 u) (max (dot t.2.1 u) (dot t.2.2 u)),
      le_max_left (dot t.1 v) (max (dot t.2.1 v) (dot t.2.2 v))]
  · rw [h]
    rcases max_choice (dot t.2.1 u + dot t.2.1 v) (dot t.2.2 u + dot t.2.2 v) with h2 | h2
    · rw [h2]; linarith [le_trans (le_max_left (dot t.2.1 u) (dot t.2.2 u)) (le_max_right (dot t.1 u) _),
        le_trans (le_max_left (dot t.2.1 v) (dot t.2.2 v)) (le_max_right (dot t.1 v) _)]
    · rw [h2]; linarith [le_trans (le_max_right (dot t.2.1 u) (dot t.2.2 u)) (le_max_right (dot t.1 u) _),
        le_trans (le_max_right (dot t.2.1 v) (dot t.2.2 v)) (le_max_right (dot t.1 v) _)]

lemma hT_smul_nonneg (t : Triangle) {r : ℝ} (hr : 0 ≤ r) (u : Point) :
    hT t (smulPt r u) = r * hT t u := by
  simp only [hT, dot_smul_right]
  rw [mul_max_of_nonneg _ _ hr, mul_max_of_nonneg _ _ hr]

lemma error_eq (t : Triangle) (e : Ellipse) (u : Point) :
    error t e u = hE e u - hT t u := rfl

lemma hE_neg_add_hE (e : Ellipse) (u : Point) :
    hE e u + hE e (negPt u) = 2 * Real.sqrt (quad e u) := by
  have hq : quad e (negPt u) = quad e u := by simp [quad, negPt]
  simp [hE, dot_neg_right, hq]; ring

lemma hE_sub_hE_neg (e : Ellipse) (u : Point) :
    hE e u - hE e (negPt u) = 2 * dot e.1 u := by
  have hq : quad e (negPt u) = quad e u := by simp [quad, negPt]
  simp [hE, dot_neg_right, hq]; ring

lemma width_T_pos {t : Triangle} (ht : triangle t) {u : Point} (hu : unitVec u) :
    0 < hT t u + hT t (negPt u) := by
  by_contra hle
  push Not at hle
  have h11 : dot t.1 u ≤ hT t u := le_max_left _ _
  have h21 : dot t.2.1 u ≤ hT t u := le_trans (le_max_left _ _) (le_max_right _ _)
  have h22 : dot t.2.2 u ≤ hT t u := le_trans (le_max_right _ _) (le_max_right _ _)
  have h11n : -dot t.1 u ≤ hT t (negPt u) := by
    rw [← dot_neg_right]; exact le_max_left _ _
  have h21n : -dot t.2.1 u ≤ hT t (negPt u) := by
    rw [← dot_neg_right]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have h22n : -dot t.2.2 u ≤ hT t (negPt u) := by
    rw [← dot_neg_right]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have eq12 : dot t.1 u = dot t.2.1 u := by linarith
  have eq13 : dot t.1 u = dot t.2.2 u := by linarith
  have h1' : (t.2.1.1 - t.1.1) * u.1 + (t.2.1.2 - t.1.2) * u.2 = 0 := by
    have : dot (subPt t.2.1 t.1) u = 0 := by rw [dot_sub_left]; linarith
    exact this
  have h2' : (t.2.2.1 - t.1.1) * u.1 + (t.2.2.2 - t.1.2) * u.2 = 0 := by
    have : dot (subPt t.2.2 t.1) u = 0 := by rw [dot_sub_left]; linarith
    exact this
  have hdet0 : (t.2.1.1 - t.1.1) * (t.2.2.2 - t.1.2) =
      (t.2.2.1 - t.1.1) * (t.2.1.2 - t.1.2) := by
    have hu0 : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
      by_contra h0; push Not at h0
      simp [unitVec, dot, h0.1, h0.2] at hu
    rcases hu0 with hu1 | hu2
    · apply mul_left_cancel₀ hu1
      linear_combination (t.2.2.2 - t.1.2) * h1' - (t.2.1.2 - t.1.2) * h2'
    · apply mul_left_cancel₀ hu2
      linear_combination -(t.2.2.1 - t.1.1) * h1' + (t.2.1.1 - t.1.1) * h2'
  exact ht hdet0

-- Section 1: Vanishing order, degree-4 homogeneous polynomials, and alternating zeros on S^1

def van (k : ℕ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ j < k, iteratedDeriv j f x = 0

lemma van_zero (f : ℝ → ℝ) (x : ℝ) : van 0 f x := fun _ hj => by omega

lemma van_one {f : ℝ → ℝ} {x : ℝ} (h : f x = 0) : van 1 f x := by
  intro j hj
  have : j = 0 := by omega
  subst this; simpa

lemma van_two {f : ℝ → ℝ} {x : ℝ} (h0 : f x = 0) (h1 : deriv f x = 0) : van 2 f x := by
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
  · have : j = 0 := by omega
    subst this; simpa
  · subst heq; simpa [iteratedDeriv_one]

lemma van_mono {k m : ℕ} (hkm : k ≤ m) {f : ℝ → ℝ} {x : ℝ} (hm : van m f x) : van k f x :=
  fun j hj => hm j (lt_of_lt_of_le hj hkm)

lemma van_deriv {k : ℕ} {f : ℝ → ℝ} {x : ℝ} (h : van (k + 1) f x) : van k (deriv f) x := by
  intro j hj
  rw [← iteratedDeriv_succ']
  exact h (j + 1) (Nat.succ_lt_succ hj)

lemma van_add {k : ℕ} {f g : ℝ → ℝ} {x : ℝ} (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g)
    (hvf : van k f x) (hvg : van k g x) : van k (f + g) x := by
  intro j hj
  rw [iteratedDeriv_add (hf.of_le (by exact_mod_cast hj.le)).contDiffAt
    (hg.of_le (by exact_mod_cast hj.le)).contDiffAt]
  rw [hvf j hj, hvg j hj, add_zero]

lemma van_mul_aux : ∀ s : ℕ, ∀ m n : ℕ, m + n = s →
    ∀ f g : ℝ → ℝ, ContDiff ℝ s f → ContDiff ℝ s g →
    ∀ x : ℝ, van m f x → van n g x → van s (f * g) x := by
  intro s
  induction s with
  | zero =>
    intro m n hmn f g _ _ x _ _; exact van_zero _ _
  | succ s ih =>
    intro m n hmn f g hf hg x hvf hvg
    intro j hj
    rcases j with _ | j
    · simp only [iteratedDeriv_zero, Pi.mul_apply]
      have hmn_pos : 0 < m ∨ 0 < n := by omega
      rcases hmn_pos with hm | hn
      · rw [show f x = 0 from by simpa using hvf 0 hm, zero_mul]
      · rw [show g x = 0 from by simpa using hvg 0 hn, mul_zero]
    · rw [iteratedDeriv_succ']
      have hderiv : deriv (f * g) = deriv f * g + f * deriv g := by
        ext y
        exact deriv_mul (hf.differentiable (by simp)).differentiableAt
          (hg.differentiable (by simp)).differentiableAt
      rw [hderiv]
      have hf' : ContDiff ℝ s (deriv f) := by
        rw [show ((s + 1 : ℕ) : WithTop ℕ∞) = (s : ℕ) + 1 by push_cast; rfl, contDiff_succ_iff_deriv] at hf
        exact hf.2.2
      have hg' : ContDiff ℝ s (deriv g) := by
        rw [show ((s + 1 : ℕ) : WithTop ℕ∞) = (s : ℕ) + 1 by push_cast; rfl, contDiff_succ_iff_deriv] at hg
        exact hg.2.2
      have hfs : ContDiff ℝ s f := hf.of_le (by exact_mod_cast Nat.le_succ s)
      have hgs : ContDiff ℝ s g := hg.of_le (by exact_mod_cast Nat.le_succ s)
      have h1 : van s (deriv f * g) x := by
        rcases m with _ | m
        · have hvg' : van s g x := van_mono (by omega) hvg
          exact ih 0 s (by omega) (deriv f) g hf' hgs x (van_zero _ _) hvg'
        · exact ih m n (by omega) (deriv f) g hf' hgs x (van_deriv hvf) hvg
      have h2 : van s (f * deriv g) x := by
        rcases n with _ | n
        · have hvf' : van s f x := van_mono (by omega) hvf
          exact ih s 0 (by omega) f (deriv g) hfs hg' x hvf' (van_zero _ _)
        · exact ih m n (by omega) f (deriv g) hfs hg' x hvf (van_deriv hvg)
      exact van_add (hf'.mul hgs) (hfs.mul hg') h1 h2 j (Nat.lt_of_succ_lt_succ hj)

lemma van_mul {m n : ℕ} {f g : ℝ → ℝ} {x : ℝ} (hf : ContDiff ℝ (m + n) f)
    (hg : ContDiff ℝ (m + n) g) (hvf : van m f x) (hvg : van n g x) :
    van (m + n) (f * g) x :=
  van_mul_aux (m + n) m n rfl f g hf hg x hvf hvg

lemma van_comp_arctan : ∀ k : ℕ, ∀ h : ℝ → ℝ, ContDiff ℝ k h → ∀ t : ℝ,
    van k h (Real.arctan t) → van k (fun s => h (Real.arctan s)) t := by
  intro k
  induction k with
  | zero => intro _ _ _ _; exact van_zero _ _
  | succ k ih =>
    intro h hh t hvh
    intro j hj
    rcases j with _ | j
    · simpa using hvh 0 (Nat.zero_lt_succ k)
    · rw [iteratedDeriv_succ']
      have hderiv : deriv (fun s => h (Real.arctan s)) =
          (fun s => deriv h (Real.arctan s)) * (fun s => (1 + s ^ 2)⁻¹) := by
        ext s
        have hdh := (hh.differentiable (by simp)).differentiableAt (x := Real.arctan s)
        have hda := Real.hasDerivAt_arctan s
        simpa [Function.comp_def, Pi.mul_apply, one_div] using (hdh.hasDerivAt.comp s hda).deriv
      rw [hderiv]
      have hh' : ContDiff ℝ k (deriv h) := by
        rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : ℕ) + 1 by push_cast; rfl, contDiff_succ_iff_deriv] at hh
        exact hh.2.2
      have hcomp : ContDiff ℝ k (fun s => deriv h (Real.arctan s)) :=
        hh'.comp (Real.contDiff_arctan.of_le le_top)
      have hinv : ContDiff ℝ k (fun s : ℝ => (1 + s ^ 2)⁻¹) := by
        refine (contDiff_const.add (contDiff_id.pow 2)).inv fun s => ?_
        positivity
      have hvan1 : van k (fun s => deriv h (Real.arctan s)) t :=
        ih (deriv h) hh' t (van_deriv hvh)
      have hvan2 : van 0 (fun s : ℝ => (1 + s ^ 2)⁻¹) t := van_zero _ _
      have hmul := van_mul (m := k) (n := 0) (by simpa using hcomp) (by simpa using hinv) hvan1 hvan2
      exact hmul j (Nat.lt_of_succ_lt_succ hj)

lemma iteratedDeriv_poly_eval (p : Polynomial ℝ) :
    ∀ j : ℕ, ∀ t : ℝ, iteratedDeriv j p.eval t = (Polynomial.derivative^[j] p).eval t := by
  intro j
  induction j generalizing p with
  | zero => intro t; simp
  | succ j ih =>
    intro t
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hd : deriv p.eval = p.derivative.eval := by
      ext x; exact (p.hasDerivAt x).deriv
    rw [hd, ih p.derivative t]

lemma van_le_rootMultiplicity {p : Polynomial ℝ} (hp : p ≠ 0) {k : ℕ} {t : ℝ}
    (hk : van k p.eval t) : k ≤ p.rootMultiplicity t := by
  rcases k with _ | k
  · exact Nat.zero_le _
  · rw [← Nat.lt_iff_add_one_le]
    apply Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors hp
    · intro m hm
      rw [Polynomial.IsRoot, ← iteratedDeriv_poly_eval]
      exact hk m (Nat.lt_succ_of_le hm)
    · exact mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

structure Homog4 where
  c4 : ℝ
  c3 : ℝ
  c2 : ℝ
  c1 : ℝ
  c0 : ℝ

def Homog4.eval (P : Homog4) (u : Point) : ℝ :=
  P.c4 * u.1 ^ 4 + P.c3 * u.1 ^ 3 * u.2 + P.c2 * u.1 ^ 2 * u.2 ^ 2 +
    P.c1 * u.1 * u.2 ^ 3 + P.c0 * u.2 ^ 4

lemma Homog4.eval_neg (P : Homog4) (u : Point) :
    P.eval (negPt u) = P.eval u := by
  simp [Homog4.eval, negPt]; ring

noncomputable def Homog4.rotPoly (P : Homog4) (β : ℝ) : Polynomial ℝ :=
  let X := Polynomial.X
  let C := Polynomial.C
  let x := C (Real.cos β) - X * C (Real.sin β)
  let y := X * C (Real.cos β) + C (Real.sin β)
  C P.c4 * x ^ 4 + C P.c3 * x ^ 3 * y + C P.c2 * x ^ 2 * y ^ 2 +
    C P.c1 * x * y ^ 3 + C P.c0 * y ^ 4

lemma Homog4.rotPoly_natDegree_le (P : Homog4) (β : ℝ) :
    (P.rotPoly β).natDegree ≤ 4 := by
  dsimp [Homog4.rotPoly]
  have hx : (Polynomial.C (Real.cos β) - Polynomial.X * Polynomial.C (Real.sin β)).natDegree ≤ 1 := by
    compute_degree!
  have hy : (Polynomial.X * Polynomial.C (Real.cos β) + Polynomial.C (Real.sin β)).natDegree ≤ 1 := by
    compute_degree!
  compute_degree!

lemma Homog4.rotPoly_eval (P : Homog4) (β t : ℝ) :
    (P.rotPoly β).eval t = (1 + t ^ 2) ^ 2 * P.eval (uAngle (Real.arctan t + β)) := by
  have hcos : Real.cos (Real.arctan t + β) =
      (Real.cos β - t * Real.sin β) / Real.sqrt (1 + t ^ 2) := by
    rw [Real.cos_add, Real.cos_arctan, Real.sin_arctan]; ring
  have hsin : Real.sin (Real.arctan t + β) =
      (t * Real.cos β + Real.sin β) / Real.sqrt (1 + t ^ 2) := by
    rw [Real.sin_add, Real.sin_arctan, Real.cos_arctan]; ring
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsq : Real.sqrt (1 + t ^ 2) ^ 4 = (1 + t ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hpos.le]
  simp only [Homog4.rotPoly, Homog4.eval, uAngle, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  rw [hcos, hsin]
  field_simp [Real.sqrt_ne_zero'.mpr hpos]
  rw [hsq]
  try ring

lemma Homog4.rotPoly_ne_zero (P : Homog4) {α : ℝ} (hP : P.eval (uAngle α) ≠ 0) :
    P.rotPoly (α - Real.pi / 2) ≠ 0 := by
  set β := α - Real.pi / 2
  intro h0
  have hzero : ∀ θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2), P.eval (uAngle (θ + β)) = 0 := by
    intro θ hθ
    have hev : (P.rotPoly β).eval (Real.tan θ) = 0 := by rw [h0]; simp
    rw [P.rotPoly_eval, Real.arctan_tan (by linarith [hθ.1]) hθ.2] at hev
    have hpos : (0 : ℝ) < (1 + Real.tan θ ^ 2) ^ 2 := by positivity
    exact (mul_eq_zero.mp hev).resolve_left hpos.ne'
  have hcont : Continuous (fun θ : ℝ => P.eval (uAngle (θ + β))) := by
    unfold Homog4.eval uAngle
    continuity
  have htend : Filter.Tendsto (fun θ : ℝ => P.eval (uAngle (θ + β)))
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds (P.eval (uAngle (Real.pi / 2 + β)))) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev0 : Filter.Tendsto (fun θ : ℝ => P.eval (uAngle (θ + β)))
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-Real.pi / 2) < Real.pi / 2 by linarith [Real.pi_pos])] with θ hθ
    exact (hzero θ hθ).symm
  have heq : P.eval (uAngle (Real.pi / 2 + β)) = 0 := tendsto_nhds_unique htend hev0
  rw [show Real.pi / 2 + β = α by dsimp [β]; ring] at heq
  exact hP heq

noncomputable def mult2 (f : ℝ → ℝ) (θ : ℝ) : ℕ :=
  if f θ = 0 then (if deriv f θ = 0 then 2 else 1) else 0

lemma mult2_pos_of_zero {f : ℝ → ℝ} {θ : ℝ} (h : f θ = 0) : 1 ≤ mult2 f θ := by
  simp only [mult2, if_pos h]
  split_ifs <;> omega

lemma mult2_eq_two {f : ℝ → ℝ} {θ : ℝ} (h0 : f θ = 0) (h1 : deriv f θ = 0) :
    mult2 f θ = 2 := by
  simp [mult2, h0, h1]

lemma van_mult2 {f : ℝ → ℝ} {θ : ℝ} : van (mult2 f θ) f θ := by
  simp only [mult2]
  split_ifs with h0 h1
  · exact van_two h0 h1
  · exact van_one h0
  · exact van_zero f θ

lemma shift_into_half_pi (x : ℝ) :
    ∃ k : ℤ, -Real.pi / 2 < x - (k : ℝ) * Real.pi ∧ x - (k : ℝ) * Real.pi ≤ Real.pi / 2 := by
  let k : ℤ := ⌈x / Real.pi + 1 / 2⌉ - 1
  refine ⟨k, ?_, ?_⟩
  · have hlt : (k : ℝ) < x / Real.pi + 1 / 2 := by
      have : (⌈x / Real.pi + 1 / 2⌉ : ℝ) - 1 < x / Real.pi + 1 / 2 := by
        linarith [Int.ceil_lt_add_one (x / Real.pi + 1 / 2)]
      simpa [k] using this
    have hmul := mul_lt_mul_of_pos_right hlt Real.pi_pos
    linarith [mul_div_cancel₀ x Real.pi_pos.ne']
  · have hle : x / Real.pi + 1 / 2 ≤ (k : ℝ) + 1 := by
      have : x / Real.pi + 1 / 2 ≤ (⌈x / Real.pi + 1 / 2⌉ : ℝ) := Int.le_ceil _
      simpa [k] using this
    have hmul := mul_le_mul_of_nonneg_right hle Real.pi_pos.le
    linarith [mul_div_cancel₀ x Real.pi_pos.ne']

lemma shift_periodic_even {f : ℝ → ℝ} (hf : ∀ θ, f (θ + 2 * Real.pi) = f θ) :
    ∀ m : ℤ, ∀ θ : ℝ, f (θ + (2 * m : ℤ) * Real.pi) = f θ := by
  have hsub : ∀ θ, f (θ - 2 * Real.pi) = f θ := fun θ => by
    have := hf (θ - 2 * Real.pi); simpa [sub_add_cancel] using this.symm
  intro m
  induction m using Int.induction_on with
  | zero => intro θ; simp
  | succ m ih =>
    intro θ
    push_cast
    rw [show θ + 2 * ((m : ℝ) + 1) * Real.pi = (θ + 2 * (m : ℝ) * Real.pi) + 2 * Real.pi by ring]
    rw [hf]; simpa using ih θ
  | pred m ih =>
    intro θ
    push_cast
    rw [show θ + 2 * (-(m : ℝ) - 1) * Real.pi = (θ + 2 * (-(m : ℝ)) * Real.pi) - 2 * Real.pi by ring]
    rw [hsub]; simpa using ih θ

lemma iteratedDeriv_comp_add_const (f : ℝ → ℝ) (c : ℝ) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun y => f (y + c)) x = iteratedDeriv j f (x + c) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv j (fun z => f (z + c)) = fun y => iteratedDeriv j f (y + c) :=
      funext ih
    rw [hfun]
    exact deriv_comp_add_const (iteratedDeriv j f) c x

lemma van_comp_add_const {f : ℝ → ℝ} (c : ℝ) {k : ℕ} {x : ℝ}
    (hv : van k f (x + c)) : van k (fun y => f (y + c)) x := by
  intro j hj
  rw [iteratedDeriv_comp_add_const]
  exact hv j hj

lemma van_shift_periodic {f : ℝ → ℝ} (hf : ∀ θ, f (θ + 2 * Real.pi) = f θ) (m : ℤ)
    {k : ℕ} {x : ℝ} (hv : van k f x) : van k f (x + (2 * m : ℤ) * Real.pi) := by
  have hper : ∀ j : ℕ, ∀ y : ℝ, iteratedDeriv j f (y + (2 * m : ℤ) * Real.pi) = iteratedDeriv j f y := by
    intro j
    induction j with
    | zero => intro y; exact shift_periodic_even hf m y
    | succ j ih =>
      intro y
      rw [iteratedDeriv_succ]
      have hcongr : (fun z => iteratedDeriv j f (z + (2 * m : ℤ) * Real.pi)) = iteratedDeriv j f := by
        ext z; exact ih z
      have h1 := (deriv_comp_add_const (iteratedDeriv j f) ((2 * m : ℤ) * Real.pi) y).symm
      rw [hcongr] at h1
      exact h1
  intro j hj
  rw [hper j x]
  exact hv j hj

lemma root_mult2_sum_le_four {P : Homog4} {u0 : Point} (hu0 : unitVec u0) (hPu0 : P.eval u0 ≠ 0)
    {f M : ℝ → ℝ} (hfC : ContDiff ℝ 4 f) (hMC : ContDiff ℝ 4 M)
    (hf_per : ∀ θ, f (θ + 2 * Real.pi) = f θ)
    (hP_eq : ∀ θ, P.eval (uAngle θ) = M θ * f θ * f (θ + Real.pi))
    (S : Finset ℝ) (hS_mem : ∀ θ ∈ S, θ ∈ Set.Ico 0 (2 * Real.pi))
    (hS_zero : ∀ θ ∈ S, f θ = 0) :
    ∑ θ ∈ S, mult2 f θ ≤ 4 := by
  obtain ⟨α, _, hα⟩ := exists_angle_of_unit hu0
  set β := α - Real.pi / 2
  have hPu0' : P.eval (uAngle α) ≠ 0 := by rwa [hα]
  set q := P.rotPoly β
  have hq_ne : q ≠ 0 := P.rotPoly_ne_zero hPu0'
  have hq_deg : q.natDegree ≤ 4 := P.rotPoly_natDegree_le β
  have hshift : ∀ θ : ℝ, ∃ k : ℤ,
      -Real.pi / 2 < θ - β - (k : ℝ) * Real.pi ∧ θ - β - (k : ℝ) * Real.pi ≤ Real.pi / 2 :=
    fun θ => shift_into_half_pi (θ - β)
  let kOf : ℝ → ℤ := fun θ => (hshift θ).choose
  let ψOf : ℝ → ℝ := fun θ => θ - β - (kOf θ : ℝ) * Real.pi
  let tOf : ℝ → ℝ := fun θ => Real.tan (ψOf θ)
  have hψ_lt : ∀ θ, -Real.pi / 2 < ψOf θ := fun θ => (hshift θ).choose_spec.1
  have hψ_le : ∀ θ, ψOf θ ≤ Real.pi / 2 := fun θ => (hshift θ).choose_spec.2
  have hψ_strict : ∀ θ, f θ = 0 → ψOf θ < Real.pi / 2 := by
    intro θ hf0
    refine lt_of_le_of_ne (hψ_le θ) ?_
    intro heq
    have hθ_eq : θ = α + (kOf θ : ℝ) * Real.pi := by
      have : θ - β - (kOf θ : ℝ) * Real.pi = Real.pi / 2 := heq
      dsimp [β] at this; linarith
    have hu_eq : P.eval (uAngle θ) = P.eval (uAngle α) := by
      rw [hθ_eq]
      induction (kOf θ) using Int.induction_on with
      | zero => simp
      | succ m ih =>
        push_cast
        rw [show α + ((m : ℝ) + 1) * Real.pi = (α + (m : ℝ) * Real.pi) + Real.pi by ring]
        rw [uAngle_add_pi, P.eval_neg]; simpa using ih
      | pred m ih =>
        push_cast
        rw [show α + (-(m : ℝ) - 1) * Real.pi = (α + (-(m : ℝ)) * Real.pi) - Real.pi by ring]
        have h1 : uAngle (α + (-(m : ℝ)) * Real.pi) = uAngle ((α + (-(m : ℝ)) * Real.pi - Real.pi) + Real.pi) := by
          ring_nf
        have ih' : P.eval (uAngle (α + (-(m : ℝ)) * Real.pi)) = P.eval (uAngle α) := by simpa using ih
        rw [← ih', h1, uAngle_add_pi, P.eval_neg]
    have h0 : P.eval (uAngle θ) = 0 := by rw [hP_eq, hf0, mul_zero, zero_mul]
    exact hPu0' (hu_eq.symm.trans h0)
  have hvan_fiber : ∀ t ∈ S.image tOf,
      ∑ θ ∈ S.filter (fun θ => tOf θ = t), mult2 f θ ≤ q.rootMultiplicity t := by
    intro t _
    set F := S.filter (fun θ => tOf θ = t)
    have hF_prop : ∀ θ ∈ F, θ ∈ Set.Ico 0 (2 * Real.pi) ∧ f θ = 0 ∧ ψOf θ = Real.arctan t := by
      intro θ hθ
      have hθS := (Finset.mem_filter.mp hθ).1
      have ht := (Finset.mem_filter.mp hθ).2
      refine ⟨hS_mem θ hθS, hS_zero θ hθS, ?_⟩
      rw [← ht]
      exact (Real.arctan_tan (by linarith [hψ_lt θ]) (hψ_strict θ (hS_zero θ hθS))).symm
    set Fe := F.filter (fun θ => Even (kOf θ))
    set Fo := F.filter (fun θ => ¬ Even (kOf θ))
    have hFe_sub : Fe.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro θ₁ h₁ θ₂ h₂
      obtain ⟨hI₁, _, hψ₁⟩ := hF_prop θ₁ (Finset.mem_filter.mp h₁).1
      obtain ⟨hI₂, _, hψ₂⟩ := hF_prop θ₂ (Finset.mem_filter.mp h₂).1
      obtain ⟨m₁, hm₁⟩ := (Finset.mem_filter.mp h₁).2
      obtain ⟨m₂, hm₂⟩ := (Finset.mem_filter.mp h₂).2
      have hk_diff : θ₁ - θ₂ = (2 * (m₁ - m₂) : ℤ) * Real.pi := by
        have h1 : θ₁ - β - (kOf θ₁ : ℝ) * Real.pi = θ₂ - β - (kOf θ₂ : ℝ) * Real.pi := hψ₁.trans hψ₂.symm
        have hk1 : kOf θ₁ = 2 * m₁ := by omega
        have hk2 : kOf θ₂ = 2 * m₂ := by omega
        rw [hk1, hk2] at h1
        push_cast at h1 ⊢
        linarith
      have hm_eq : m₁ = m₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ((m₁ - m₂ : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (show m₁ - m₂ ≤ -1 by omega)
          push_cast at this hk_diff; nlinarith [Real.pi_pos, hI₁.1, hI₂.2]
        · have : (1 : ℝ) ≤ ((m₁ - m₂ : ℤ) : ℝ) := by exact_mod_cast (show 1 ≤ m₁ - m₂ by omega)
          push_cast at this hk_diff; nlinarith [Real.pi_pos, hI₁.2, hI₂.1]
      rw [hm_eq, sub_self] at hk_diff
      simp at hk_diff; linarith
    have hFo_sub : Fo.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro θ₁ h₁ θ₂ h₂
      obtain ⟨hI₁, _, hψ₁⟩ := hF_prop θ₁ (Finset.mem_filter.mp h₁).1
      obtain ⟨hI₂, _, hψ₂⟩ := hF_prop θ₂ (Finset.mem_filter.mp h₂).1
      have ho₁ : ∃ m₁ : ℤ, kOf θ₁ = 2 * m₁ + 1 := Int.not_even_iff_odd.mp (Finset.mem_filter.mp h₁).2
      have ho₂ : ∃ m₂ : ℤ, kOf θ₂ = 2 * m₂ + 1 := Int.not_even_iff_odd.mp (Finset.mem_filter.mp h₂).2
      rcases ho₁ with ⟨m₁, hm₁⟩
      rcases ho₂ with ⟨m₂, hm₂⟩
      have hk_diff : θ₁ - θ₂ = (2 * (m₁ - m₂) : ℤ) * Real.pi := by
        have h1 : θ₁ - β - (kOf θ₁ : ℝ) * Real.pi = θ₂ - β - (kOf θ₂ : ℝ) * Real.pi := hψ₁.trans hψ₂.symm
        rw [hm₁, hm₂] at h1
        push_cast at h1 ⊢
        linarith
      have hm_eq : m₁ = m₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ((m₁ - m₂ : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (show m₁ - m₂ ≤ -1 by omega)
          push_cast at this hk_diff; nlinarith [Real.pi_pos, hI₁.1, hI₂.2]
        · have : (1 : ℝ) ≤ ((m₁ - m₂ : ℤ) : ℝ) := by exact_mod_cast (show 1 ≤ m₁ - m₂ by omega)
          push_cast at this hk_diff; nlinarith [Real.pi_pos, hI₁.2, hI₂.1]
      rw [hm_eq, sub_self] at hk_diff
      simp at hk_diff; linarith
    let f0 : ℝ → ℝ := fun θ => f (θ + β)
    let f1 : ℝ → ℝ := fun θ => f (θ + β + Real.pi)
    have hf0C : ContDiff ℝ 4 f0 := hfC.comp (contDiff_id.add contDiff_const)
    have hf1C : ContDiff ℝ 4 f1 := hfC.comp ((contDiff_id.add contDiff_const).add contDiff_const)
    have hM0C : ContDiff ℝ 4 (fun θ => M (θ + β)) := hMC.comp (contDiff_id.add contDiff_const)
    let me : ℕ := ∑ θ ∈ Fe, mult2 f θ
    let mo : ℕ := ∑ θ ∈ Fo, mult2 f θ
    have hme_le : me ≤ 2 := by
      calc me ≤ ∑ _ ∈ Fe, 2 := Finset.sum_le_sum fun θ _ => by simp only [mult2]; split_ifs <;> omega
        _ = Fe.card * 2 := by simp
        _ ≤ 1 * 2 := Nat.mul_le_mul_right 2 hFe_sub
        _ = 2 := rfl
    have hmo_le : mo ≤ 2 := by
      calc mo ≤ ∑ _ ∈ Fo, 2 := Finset.sum_le_sum fun θ _ => by simp only [mult2]; split_ifs <;> omega
        _ = Fo.card * 2 := by simp
        _ ≤ 1 * 2 := Nat.mul_le_mul_right 2 hFo_sub
        _ = 2 := rfl
    have hvan_e : van me f0 (Real.arctan t) := by
      by_cases hne : Fe = ∅
      · simp [me, hne, van_zero]
      · obtain ⟨θe, hθe⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hFe_eq : Fe = {θe} := by
          rw [Finset.eq_singleton_iff_unique_mem]
          exact ⟨hθe, fun x hx => Finset.card_le_one.mp hFe_sub x hx θe hθe⟩
        simp only [me, hFe_eq, Finset.sum_singleton]
        obtain ⟨_, _, hψ⟩ := hF_prop θe (Finset.mem_filter.mp hθe).1
        obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hθe).2
        have hshift_eq : Real.arctan t + β = θe + (2 * (-m) : ℤ) * Real.pi := by
          have : ψOf θe = θe - β - (kOf θe : ℝ) * Real.pi := rfl
          have hk : kOf θe = 2 * m := by omega
          rw [hψ, hk] at this
          push_cast at this ⊢
          linarith
        apply van_comp_add_const β
        rw [hshift_eq]
        exact van_shift_periodic hf_per (-m) van_mult2
    have hvan_o : van mo f1 (Real.arctan t) := by
      by_cases hne : Fo = ∅
      · simp [mo, hne, van_zero]
      · obtain ⟨θo, hθo⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hFo_eq : Fo = {θo} := by
          rw [Finset.eq_singleton_iff_unique_mem]
          exact ⟨hθo, fun x hx => Finset.card_le_one.mp hFo_sub x hx θo hθo⟩
        simp only [mo, hFo_eq, Finset.sum_singleton]
        obtain ⟨_, _, hψ⟩ := hF_prop θo (Finset.mem_filter.mp hθo).1
        have ho : ∃ m : ℤ, kOf θo = 2 * m + 1 := Int.not_even_iff_odd.mp (Finset.mem_filter.mp hθo).2
        rcases ho with ⟨m, hm⟩
        have hshift_eq : Real.arctan t + (β + Real.pi) = θo + (2 * (-m) : ℤ) * Real.pi := by
          have : ψOf θo = θo - β - (kOf θo : ℝ) * Real.pi := rfl
          rw [hψ, hm] at this
          push_cast at this ⊢
          linarith
        have hvan_f1 : van (mult2 f θo) (fun y => f (y + (β + Real.pi))) (Real.arctan t) := by
          apply van_comp_add_const (β + Real.pi)
          rw [hshift_eq]
          exact van_shift_periodic hf_per (-m) van_mult2
        have hfeq : (fun y => f (y + (β + Real.pi))) = f1 := by ext y; simp [f1, add_assoc]
        rwa [hfeq] at hvan_f1
    have hsum_F : ∑ θ ∈ F, mult2 f θ = me + mo :=
      (Finset.sum_filter_add_sum_filter_not F (fun θ => Even (kOf θ)) (mult2 f)).symm
    have hvan_prod : van (me + mo) (fun θ => M (θ + β) * f0 θ * f1 θ) (Real.arctan t) := by
      have hm_le4 : me + mo ≤ 4 := by omega
      have hf0' : ContDiff ℝ (me + mo : ℕ) f0 := hf0C.of_le (by exact_mod_cast hm_le4)
      have hf1' : ContDiff ℝ (me + mo : ℕ) f1 := hf1C.of_le (by exact_mod_cast hm_le4)
      have hM' : ContDiff ℝ (me + mo : ℕ) (fun θ => M (θ + β)) := hM0C.of_le (by exact_mod_cast hm_le4)
      have h12 : van (me + mo) (f0 * f1) (Real.arctan t) := van_mul hf0' hf1' hvan_e hvan_o
      have hf01 : ContDiff ℝ (me + mo : ℕ) (f0 * f1) := hf0'.mul hf1'
      have hmul : van (0 + (me + mo)) ((fun θ => M (θ + β)) * (f0 * f1)) (Real.arctan t) :=
        van_mul (m := 0) (n := me + mo) (by simpa using hM') (by simpa using hf01) (van_zero _ _) h12
      rw [zero_add] at hmul
      have hfeq : (fun θ => M (θ + β)) * (f0 * f1) = fun θ => M (θ + β) * f0 θ * f1 θ := by
        ext θ; simp [Pi.mul_apply, mul_assoc]
      rwa [hfeq] at hmul
    have hvan_P : van (me + mo) (fun θ => P.eval (uAngle (θ + β))) (Real.arctan t) := by
      have heq_fun : (fun θ => P.eval (uAngle (θ + β))) = fun θ => M (θ + β) * f0 θ * f1 θ := by
        ext θ; exact hP_eq (θ + β)
      rw [heq_fun]
      exact hvan_prod
    have hPC : ContDiff ℝ (me + mo) (fun θ => P.eval (uAngle (θ + β))) := by
      have : ContDiff ℝ ⊤ (fun θ => P.eval (uAngle (θ + β))) := by
        unfold Homog4.eval uAngle
        fun_prop
      exact this.of_le le_top
    have hvan_arc := van_comp_arctan (me + mo) (fun θ => P.eval (uAngle (θ + β))) hPC t hvan_P
    have hpowC : ContDiff ℝ (me + mo) (fun s : ℝ => (1 + s ^ 2) ^ 2) := by fun_prop
    have hcompC : ContDiff ℝ (me + mo) (fun s => P.eval (uAngle (Real.arctan s + β))) :=
      hPC.comp (Real.contDiff_arctan.of_le le_top)
    have hvan_q : van (me + mo) q.eval t := by
      have heq_q : q.eval = (fun s : ℝ => (1 + s ^ 2) ^ 2) * (fun s => P.eval (uAngle (Real.arctan s + β))) := by
        ext s; exact P.rotPoly_eval β s
      rw [heq_q]
      have hmul := van_mul (m := 0) (n := me + mo) (by simpa using hpowC) (by simpa using hcompC)
        (van_zero _ _) hvan_arc
      simpa using hmul
    rw [hsum_F]
    exact van_le_rootMultiplicity hq_ne hvan_q
  calc ∑ θ ∈ S, mult2 f θ
      = ∑ t ∈ S.image tOf, ∑ θ ∈ S.filter (fun θ => tOf θ = t), mult2 f θ :=
        (Finset.sum_fiberwise_of_maps_to (fun θ hθ => Finset.mem_image_of_mem tOf hθ) (mult2 f)).symm
    _ ≤ ∑ t ∈ S.image tOf, q.rootMultiplicity t := Finset.sum_le_sum hvan_fiber
    _ = ∑ t ∈ S.image tOf, q.roots.count t := by
        congr 1; ext t; rw [Polynomial.count_roots]
    _ ≤ Multiset.card q.roots := by
        calc ∑ t ∈ S.image tOf, q.roots.count t
            = ∑ t ∈ (S.image tOf).filter (· ∈ q.roots), q.roots.count t := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun t _ => ?_
              split_ifs with ht
              · rfl
              · exact Multiset.count_eq_zero.mpr ht
          _ ≤ ∑ t ∈ q.roots.toFinset, q.roots.count t :=
              Finset.sum_le_sum_of_subset (fun t ht => Multiset.mem_toFinset.mpr (Finset.mem_filter.mp ht).2)
          _ = Multiset.card q.roots := Multiset.toFinset_sum_count_eq q.roots
    _ ≤ q.natDegree := q.card_roots'
    _ ≤ 4 := hq_deg

lemma six_alternating_contradiction {P : Homog4} {u0 : Point} (hu0 : unitVec u0) (hPu0 : P.eval u0 ≠ 0)
    {f M : ℝ → ℝ} (hfC : ContDiff ℝ 4 f) (hMC : ContDiff ℝ 4 M)
    (hf_per : ∀ θ, f (θ + 2 * Real.pi) = f θ)
    (hP_eq : ∀ θ, P.eval (uAngle θ) = M θ * f θ * f (θ + Real.pi))
    (θ : Fin 6 → ℝ)
    (hθ_inc : ∀ i : Fin 5, θ i.castSucc < θ i.succ)
    (hθ_wrap : θ 5 < θ 0 + 2 * Real.pi)
    (hsign : ∀ i : Fin 6, (-1 : ℝ) ^ (i : ℕ) * f (θ i) ≤ 0) : False := by
  let s := θ 0
  let toIco : ℝ → ℝ := fun y => y - (⌊y / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)
  have htoIco_mem : ∀ y, toIco y ∈ Set.Ico 0 (2 * Real.pi) := by
    intro y
    have h2pi : 0 < 2 * Real.pi := by positivity
    have h1 := Int.floor_le (y / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one (y / (2 * Real.pi))
    constructor
    · have := mul_le_mul_of_nonneg_right h1 h2pi.le
      rw [div_mul_cancel₀ _ h2pi.ne'] at this
      linarith [show y - (⌊y / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) = toIco y by rfl]
    · have := mul_lt_mul_of_pos_right h2 h2pi
      rw [div_mul_cancel₀ _ h2pi.ne'] at this
      linarith [show y - (⌊y / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) = toIco y by rfl]
  have htoIco_inj : ∀ a b, a ∈ Set.Ico s (s + 2 * Real.pi) → b ∈ Set.Ico s (s + 2 * Real.pi) →
      toIco a = toIco b → a = b := by
    intro a b ha hb heq
    have hdiff : a - b = ((⌊a / (2 * Real.pi)⌋ - ⌊b / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
      have : toIco a = toIco b := heq
      dsimp [toIco] at this
      push_cast; linarith
    have hk0 : (⌊a / (2 * Real.pi)⌋ - ⌊b / (2 * Real.pi)⌋ : ℤ) = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((⌊a / (2 * Real.pi)⌋ - ⌊b / (2 * Real.pi)⌋ : ℤ) : ℝ) ≤ -1 := by
          exact_mod_cast (show ⌊a / (2 * Real.pi)⌋ - ⌊b / (2 * Real.pi)⌋ ≤ -1 by omega)
        nlinarith [Real.pi_pos, ha.1, hb.2]
      · have : (1 : ℝ) ≤ ((⌊a / (2 * Real.pi)⌋ - ⌊b / (2 * Real.pi)⌋ : ℤ) : ℝ) := by
          exact_mod_cast (show 1 ≤ ⌊a / (2 * Real.pi)⌋ - ⌊b / (2 * Real.pi)⌋ by omega)
        nlinarith [Real.pi_pos, ha.2, hb.1]
    rw [hk0] at hdiff
    simp at hdiff
    linarith
  have hf_toIco : ∀ y, f (toIco y) = f y := fun y => by
    have heq2 : toIco y = y + (2 * (-⌊y / (2 * Real.pi)⌋) : ℤ) * Real.pi := by
      dsimp [toIco]; push_cast; ring
    rw [heq2]
    exact shift_periodic_even hf_per (-⌊y / (2 * Real.pi)⌋) y
  have hmult_toIco : ∀ y, mult2 f (toIco y) = mult2 f y := fun y => by
    have heq2 : toIco y = y + (2 * (-⌊y / (2 * Real.pi)⌋) : ℤ) * Real.pi := by
      dsimp [toIco]; push_cast; ring
    have h1 : f (toIco y) = f y := hf_toIco y
    have h2 : deriv f (toIco y) = deriv f y := by
      rw [heq2]
      have hcongr : (fun z => f (z + (2 * (-⌊y / (2 * Real.pi)⌋) : ℤ) * Real.pi)) = f := by
        ext z; exact shift_periodic_even hf_per (-⌊y / (2 * Real.pi)⌋) z
      rw [← deriv_comp_add_const f ((2 * (-⌊y / (2 * Real.pi)⌋) : ℤ) * Real.pi) y, hcongr]
    simp [mult2, h1, h2]
  let θ7 : Fin 7 → ℝ := fun i => if h : (i : ℕ) < 6 then θ ⟨i, h⟩ else θ 0 + 2 * Real.pi
  have hθ7_inc : ∀ i : Fin 6, θ7 i.castSucc < θ7 i.succ := by
    intro i
    by_cases h5 : (i : ℕ) < 5
    · simpa [θ7, i.isLt, h5, show (i : ℕ) + 1 < 6 by omega] using hθ_inc ⟨i, h5⟩
    · have hi5 : (i : ℕ) = 5 := by omega
      simpa [θ7, hi5] using hθ_wrap
  have hθ_mono : Monotone θ := by
    intro a b hab
    induction' b using Fin.induction with b ih
    · have ha : a = 0 := Fin.ext (by omega); subst ha; rfl
    · rcases eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · exact le_trans (ih (Fin.le_castSucc_iff.mpr hlt)) (hθ_inc b).le
  have hθ_mem : ∀ i : Fin 6, θ i ∈ Set.Ico s (s + 2 * Real.pi) :=
    fun i => ⟨hθ_mono (Fin.zero_le i), lt_of_le_of_lt (hθ_mono (Fin.le_last i)) hθ_wrap⟩
  have hcont : Continuous f := hfC.continuous
  have hint_class : ∀ k : Fin 6,
      (∃ y ∈ Set.Ioo (θ7 k.castSucc) (θ7 k.succ), f y = 0) ∨
      ((∀ y ∈ Set.Ioo (θ7 k.castSucc) (θ7 k.succ), 0 < f y) ∨
       (∀ y ∈ Set.Ioo (θ7 k.castSucc) (θ7 k.succ), f y < 0)) := by
    intro k
    by_cases hex : ∃ y ∈ Set.Ioo (θ7 k.castSucc) (θ7 k.succ), f y = 0
    · exact Or.inl hex
    · right
      have hne0 : ∀ y ∈ Set.Ioo (θ7 k.castSucc) (θ7 k.succ), f y ≠ 0 :=
        fun y hy h0 => hex ⟨y, hy, h0⟩
      let m := (θ7 k.castSucc + θ7 k.succ) / 2
      have hm : m ∈ Set.Ioo (θ7 k.castSucc) (θ7 k.succ) :=
        ⟨by dsimp [m]; linarith [hθ7_inc k], by dsimp [m]; linarith [hθ7_inc k]⟩
      rcases lt_or_gt_of_ne (hne0 m hm) with hm_lt | hm_gt
      · right
        intro y hy
        by_contra hy_ge
        push Not at hy_ge
        have hy_gt : 0 < f y := lt_of_le_of_ne hy_ge (hne0 y hy).symm
        rcases le_or_gt y m with hym | hmy
        · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hym hcont.continuousOn ⟨hm_lt.le, hy_gt.le⟩
          exact hne0 z (Set.Icc_subset_Ioo hy.1 hm.2 hz) hz0
        · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hmy.le hcont.continuousOn ⟨hm_lt.le, hy_gt.le⟩
          exact hne0 z (Set.Icc_subset_Ioo hm.1 hy.2 hz) hz0
      · left
        intro y hy
        by_contra hy_le
        push Not at hy_le
        have hy_lt : f y < 0 := lt_of_le_of_ne hy_le (hne0 y hy)
        rcases le_or_gt y m with hym | hmy
        · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hym hcont.continuousOn ⟨hy_lt.le, hm_gt.le⟩
          exact hne0 z (Set.Icc_subset_Ioo hy.1 hm.2 hz) hz0
        · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hmy.le hcont.continuousOn ⟨hy_lt.le, hm_gt.le⟩
          exact hne0 z (Set.Icc_subset_Ioo hm.1 hy.2 hz) hz0
  have hlim_pos_left : ∀ a b, a < b → (∀ y ∈ Set.Ioo a b, 0 < f y) → 0 ≤ f a := by
    intro a b hab hpos
    by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (-f a / 2) (by linarith)
    let y := a + min (δ / 2) ((b - a) / 2)
    have hy : y ∈ Set.Ioo a b := ⟨by dsimp [y]; linarith [half_pos hδ, half_pos (sub_pos.mpr hab), lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))],
      by dsimp [y]; linarith [min_le_right (δ / 2) ((b - a) / 2), sub_pos.mpr hab]⟩
    have hdist : dist y a < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
      have : y - a ≤ δ / 2 := by dsimp [y]; linarith [min_le_left (δ / 2) ((b - a) / 2)]
      linarith
    have hfd := hball hdist
    rw [Real.dist_eq, abs_lt] at hfd
    linarith [hpos y hy]
  have hlim_pos_right : ∀ a b, a < b → (∀ y ∈ Set.Ioo a b, 0 < f y) → 0 ≤ f b := by
    intro a b hab hpos
    by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (-f b / 2) (by linarith)
    let y := b - min (δ / 2) ((b - a) / 2)
    have hy : y ∈ Set.Ioo a b := ⟨by dsimp [y]; linarith [min_le_right (δ / 2) ((b - a) / 2), sub_pos.mpr hab],
      by dsimp [y]; linarith [half_pos hδ, half_pos (sub_pos.mpr hab), lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))]⟩
    have hdist : dist y b < δ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hy.2])]
      have : b - y ≤ δ / 2 := by dsimp [y]; linarith [min_le_left (δ / 2) ((b - a) / 2)]
      linarith
    have hfd := hball hdist
    rw [Real.dist_eq, abs_lt] at hfd
    linarith [hpos y hy]
  have hlim_neg_left : ∀ a b, a < b → (∀ y ∈ Set.Ioo a b, f y < 0) → f a ≤ 0 := by
    intro a b hab hneg
    by_contra hgt; push Not at hgt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (f a / 2) (by linarith)
    let y := a + min (δ / 2) ((b - a) / 2)
    have hy : y ∈ Set.Ioo a b := ⟨by dsimp [y]; linarith [half_pos hδ, half_pos (sub_pos.mpr hab), lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))],
      by dsimp [y]; linarith [min_le_right (δ / 2) ((b - a) / 2), sub_pos.mpr hab]⟩
    have hdist : dist y a < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
      have : y - a ≤ δ / 2 := by dsimp [y]; linarith [min_le_left (δ / 2) ((b - a) / 2)]
      linarith
    have hfd := hball hdist
    rw [Real.dist_eq, abs_lt] at hfd
    linarith [hneg y hy]
  have hlim_neg_right : ∀ a b, a < b → (∀ y ∈ Set.Ioo a b, f y < 0) → f b ≤ 0 := by
    intro a b hab hneg
    by_contra hgt; push Not at hgt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (f b / 2) (by linarith)
    let y := b - min (δ / 2) ((b - a) / 2)
    have hy : y ∈ Set.Ioo a b := ⟨by dsimp [y]; linarith [min_le_right (δ / 2) ((b - a) / 2), sub_pos.mpr hab],
      by dsimp [y]; linarith [half_pos hδ, half_pos (sub_pos.mpr hab), lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))]⟩
    have hdist : dist y b < δ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hy.2])]
      have : b - y ≤ δ / 2 := by dsimp [y]; linarith [min_le_left (δ / 2) ((b - a) / 2)]
      linarith
    have hfd := hball hdist
    rw [Real.dist_eq, abs_lt] at hfd
    linarith [hneg y hy]
  let hasInt : Fin 6 → Prop := fun k => ∃ y ∈ Set.Ioo (θ7 k.castSucc) (θ7 k.succ), f y = 0
  classical
  let yInt : Fin 6 → ℝ := fun k => if hk : hasInt k then hk.choose else 0
  let S_int : Finset ℝ := (Finset.univ.filter hasInt).image (fun k => toIco (yInt k))
  let S_vert : Finset ℝ := (Finset.univ.filter (fun k : Fin 6 => f (θ k) = 0)).image (fun k => toIco (θ k))
  let S := S_int ∪ S_vert
  have hS_int_mem : ∀ k : Fin 6, hasInt k → yInt k ∈ Set.Ioo (θ7 k.castSucc) (θ7 k.succ) ∧ f (yInt k) = 0 := by
    intro k hk; simp only [yInt, dif_pos hk]; exact hk.choose_spec
  have hθ7_mono : Monotone θ7 := by
    intro a b hab
    induction' b using Fin.induction with b ih
    · have : a = 0 := Fin.ext (by omega); subst this; rfl
    · rcases eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · exact le_trans (ih (Fin.le_castSucc_iff.mpr hlt)) (hθ7_inc b).le
  have hy_mem_s : ∀ k : Fin 6, hasInt k → yInt k ∈ Set.Ico s (s + 2 * Real.pi) := by
    intro k hk
    have hy1 := (hS_int_mem k hk).1
    have ha : s ≤ θ7 k.castSucc := by simpa [θ7, k.isLt] using (hθ_mem k).1
    have hb : θ7 k.succ ≤ s + 2 * Real.pi := by
      dsimp only [θ7]
      split_ifs with hlt
      · exact (hθ_mem ⟨(k.succ : ℕ), hlt⟩).2.le
      · exact le_rfl
    exact ⟨le_trans ha hy1.1.le, lt_of_lt_of_le hy1.2 hb⟩
  have hS_disj : Disjoint S_int S_vert := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨k1, hk1, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨k2, _, heq⟩
    have hk1' := (Finset.mem_filter.mp hk1).2
    have hy1 := (hS_int_mem k1 hk1').1
    have hy_eq : yInt k1 = θ k2 := htoIco_inj _ _ (hy_mem_s k1 hk1') (hθ_mem k2) heq.symm
    rw [hy_eq] at hy1
    rcases le_or_gt k2 k1 with hle | hgt
    · have : θ k2 ≤ θ7 k1.castSucc := by simpa [θ7, k1.isLt] using hθ_mono hle
      linarith [hy1.1]
    · have hge1 : (k1 : ℕ) + 1 ≤ (k2 : ℕ) := hgt
      have h6 : (k1 : ℕ) + 1 < 6 := lt_of_le_of_lt hge1 k2.isLt
      have : θ7 k1.succ ≤ θ k2 := by
        simpa [θ7, h6] using hθ_mono (show (⟨k1 + 1, h6⟩ : Fin 6) ≤ k2 from hge1)
      linarith [hy1.2]
  have h_yInt_inj : Set.InjOn (fun k => toIco (yInt k)) (Finset.univ.filter hasInt) := by
    intro k1 hk1 k2 hk2 heq
    have hk1' := (Finset.mem_filter.mp hk1).2
    have hk2' := (Finset.mem_filter.mp hk2).2
    have hy1 := (hS_int_mem k1 hk1').1
    have hy2 := (hS_int_mem k2 hk2').1
    have hy_eq : yInt k1 = yInt k2 := htoIco_inj _ _ (hy_mem_s k1 hk1') (hy_mem_s k2 hk2') heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : θ7 k1.succ ≤ θ7 k2.castSucc := hθ7_mono (show k1.succ ≤ k2.castSucc from hlt)
      linarith [hy1.2, hy2.1]
    · have hle : θ7 k2.succ ≤ θ7 k1.castSucc := hθ7_mono (show k2.succ ≤ k1.castSucc from hgt)
      linarith [hy2.2, hy1.1]
  have h_vert_inj : Set.InjOn (fun k : Fin 6 => toIco (θ k)) (Finset.univ.filter (fun k : Fin 6 => f (θ k) = 0)) := by
    intro k1 _ k2 _ heq
    have heq' := htoIco_inj _ _ (hθ_mem k1) (hθ_mem k2) heq
    by_contra hne
    have hlt_lt : ∀ a b : Fin 6, a < b → θ a < θ b := by
      intro a b hab
      have hinc : θ a < θ7 a.succ := by simpa [θ7, a.isLt] using hθ7_inc a
      rcases Nat.lt_or_eq_of_le (Fin.lt_iff_val_lt_val.mp hab) with hlt' | heq_val
      · have hle : a.succ ≤ b.castSucc := by change (a : ℕ) + 1 ≤ (b : ℕ); omega
        have h6 : (a : ℕ) + 1 < 6 := lt_of_le_of_lt hle b.isLt
        have : θ7 a.succ ≤ θ b := by
          dsimp [θ7]; rw [dif_pos h6]
          exact hθ_mono (show (⟨a + 1, h6⟩ : Fin 6) ≤ b from by change (a : ℕ) + 1 ≤ (b : ℕ); omega)
        exact lt_of_lt_of_le hinc this
      · have : θ7 a.succ = θ b := by
          have h6 : (a : ℕ) + 1 < 6 := by omega
          simp [θ7, h6]; congr 1; exact Fin.ext heq_val
        linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hlt_lt k1 k2 hlt).ne heq'
    · exact (hlt_lt k2 k1 hgt).ne heq'.symm
  let prev (j : Fin 6) : Fin 6 := ⟨(j + 5) % 6, Nat.mod_lt _ (by omega)⟩
  let next (j : Fin 6) : Fin 6 := ⟨(j + 1) % 6, Nat.mod_lt _ (by omega)⟩
  have hcharge : ∀ k : Fin 6, hasInt k ∨
      (f (θ k) = 0 ∧ ((Even (k : ℕ) ∧ ∀ y ∈ Set.Ioo (θ7 k.castSucc) (θ7 k.succ), 0 < f y) ∨
                      (Odd (k : ℕ) ∧ ∀ y ∈ Set.Ioo (θ7 k.castSucc) (θ7 k.succ), f y < 0))) ∨
      (f (θ (next k)) = 0 ∧ ((Even (k : ℕ) ∧ ∀ y ∈ Set.Ioo (θ7 k.castSucc) (θ7 k.succ), f y < 0) ∨
                             (Odd (k : ℕ) ∧ ∀ y ∈ Set.Ioo (θ7 k.castSucc) (θ7 k.succ), 0 < f y))) := by
    intro k
    rcases hint_class k with hint | (hpos | hneg)
    · exact Or.inl hint
    · have hk_val : f (θ7 k.castSucc) = f (θ k) := by simp [θ7, k.isLt]
      have hk1_val : f (θ7 k.succ) = f (θ (next k)) := by
        by_cases h5 : (k : ℕ) < 5
        · have hnext : (next k : ℕ) = (k : ℕ) + 1 := by simp [next]; omega
          have hlt6 : (k : ℕ) + 1 < 6 := by omega
          dsimp [θ7]; rw [dif_pos hlt6]; congr 2; exact Fin.ext hnext.symm
        · have hk5 : (k : ℕ) = 5 := by omega
          have hnext : next k = 0 := Fin.ext (by simp [next, hk5])
          simp [θ7, hk5, hnext, hf_per]
      have h0_left : 0 ≤ f (θ k) := hk_val ▸ hlim_pos_left _ _ (hθ7_inc k) hpos
      have h0_right : 0 ≤ f (θ (next k)) := hk1_val ▸ hlim_pos_right _ _ (hθ7_inc k) hpos
      rcases Nat.even_or_odd (k : ℕ) with hev | hod
      · have hs := hsign k
        have hpow : (-1 : ℝ) ^ (k : ℕ) = 1 := Even.neg_one_pow hev
        rw [hpow, one_mul] at hs
        right; left
        exact ⟨le_antisymm hs h0_left, Or.inl ⟨hev, hpos⟩⟩
      · have hs := hsign (next k)
        have hev_next : Even (next k : ℕ) := by
          rcases hod with ⟨m, hm⟩
          by_cases h5 : (k : ℕ) = 5
          · simp [next, h5]
          · have hlt : (k : ℕ) + 1 < 6 := by omega
            simp only [next, Fin.val_mk]
            rw [Nat.mod_eq_of_lt hlt, hm]; exact ⟨m + 1, by omega⟩
        have hpow : (-1 : ℝ) ^ (next k : ℕ) = 1 := Even.neg_one_pow hev_next
        rw [hpow, one_mul] at hs
        right; right
        exact ⟨le_antisymm hs h0_right, Or.inr ⟨hod, hpos⟩⟩
    · have hk_val : f (θ7 k.castSucc) = f (θ k) := by simp [θ7, k.isLt]
      have hk1_val : f (θ7 k.succ) = f (θ (next k)) := by
        by_cases h5 : (k : ℕ) < 5
        · have hnext : (next k : ℕ) = (k : ℕ) + 1 := by simp [next]; omega
          have hlt6 : (k : ℕ) + 1 < 6 := by omega
          dsimp [θ7]; rw [dif_pos hlt6]; congr 2; exact Fin.ext hnext.symm
        · have hk5 : (k : ℕ) = 5 := by omega
          have hnext : next k = 0 := Fin.ext (by simp [next, hk5])
          simp [θ7, hk5, hnext, hf_per]
      have h0_left : f (θ k) ≤ 0 := hk_val ▸ hlim_neg_left _ _ (hθ7_inc k) hneg
      have h0_right : f (θ (next k)) ≤ 0 := hk1_val ▸ hlim_neg_right _ _ (hθ7_inc k) hneg
      rcases Nat.even_or_odd (k : ℕ) with hev | hod
      · have hs := hsign (next k)
        have hod_next : Odd (next k : ℕ) := by
          rcases hev with ⟨m, hm⟩
          have hlt : (k : ℕ) + 1 < 6 := by omega
          simp only [next, Fin.val_mk]
          rw [Nat.mod_eq_of_lt hlt, hm]; exact ⟨m, by omega⟩
        have hpow : (-1 : ℝ) ^ (next k : ℕ) = -1 := Odd.neg_one_pow hod_next
        rw [hpow, neg_one_mul, neg_nonpos] at hs
        right; right
        exact ⟨le_antisymm h0_right hs, Or.inl ⟨hev, hneg⟩⟩
      · have hs := hsign k
        have hpow : (-1 : ℝ) ^ (k : ℕ) = -1 := Odd.neg_one_pow hod
        rw [hpow, neg_one_mul, neg_nonpos] at hs
        right; left
        exact ⟨le_antisymm h0_left hs, Or.inr ⟨hod, hneg⟩⟩
  let rc : Fin 6 → ℕ := fun j =>
    if ¬ hasInt j ∧ f (θ j) = 0 ∧
      ((Even (j : ℕ) ∧ ∀ y ∈ Set.Ioo (θ7 j.castSucc) (θ7 j.succ), 0 < f y) ∨
       (Odd (j : ℕ) ∧ ∀ y ∈ Set.Ioo (θ7 j.castSucc) (θ7 j.succ), f y < 0))
    then 1 else 0
  let lc : Fin 6 → ℕ := fun j =>
    let k := prev j
    if ¬ hasInt k ∧ f (θ j) = 0 ∧
      ((Even (k : ℕ) ∧ ∀ y ∈ Set.Ioo (θ7 k.castSucc) (θ7 k.succ), f y < 0) ∨
       (Odd (k : ℕ) ∧ ∀ y ∈ Set.Ioo (θ7 k.castSucc) (θ7 k.succ), 0 < f y))
    then 1 else 0
  have hnext_prev : ∀ k : Fin 6, prev (next k) = k := fun k => by
    ext; simp [prev, next]; omega
  have hprev_next : ∀ j : Fin 6, next (prev j) = j := fun j => by
    ext; simp [prev, next]; omega
  have hsum_6 : 6 ≤ (Finset.univ.filter hasInt).card + ∑ j : Fin 6, (rc j + lc j) := by
    have h1 : ∀ k : Fin 6, 1 ≤ (if hasInt k then 1 else 0) + rc k + lc (next k) := by
      intro k
      rcases hcharge k with hk | hk | hk
      · rw [if_pos hk]; omega
      · by_cases hi : hasInt k
        · rw [if_pos hi]; omega
        · have hrc : rc k = 1 := if_pos ⟨hi, hk⟩
          omega
      · by_cases hi : hasInt k
        · rw [if_pos hi]; omega
        · have hlc : lc (next k) = 1 := by
            dsimp [lc]
            rw [hnext_prev k]
            exact if_pos ⟨hi, hk⟩
          omega
    have hsum_le := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => h1 k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      Finset.sum_add_distrib] at hsum_le
    have hbij : ∑ k : Fin 6, lc (next k) = ∑ j : Fin 6, lc j := by
      refine Fintype.sum_bijective next ?_ _ _ (fun _ => rfl)
      exact ⟨fun a b hab => by rw [← hnext_prev a, ← hnext_prev b, hab],
        fun j => ⟨prev j, hprev_next j⟩⟩
    rw [hbij] at hsum_le
    have hfilt : ∑ k : Fin 6, (if hasInt k then 1 else 0) = (Finset.univ.filter hasInt).card :=
      (Finset.card_filter hasInt Finset.univ).symm
    rw [hfilt] at hsum_le
    rw [Finset.sum_add_distrib]
    omega
  have hrc_lc_le : ∀ j : Fin 6, rc j + lc j ≤ if f (θ j) = 0 then mult2 f (θ j) else 0 := by
    intro j
    by_cases hf0 : f (θ j) = 0
    · rw [if_pos hf0]
      by_cases hboth : rc j = 1 ∧ lc j = 1
      · have hrc_cond : ¬ hasInt j ∧ f (θ j) = 0 ∧
            ((Even (j : ℕ) ∧ ∀ y ∈ Set.Ioo (θ7 j.castSucc) (θ7 j.succ), 0 < f y) ∨
             (Odd (j : ℕ) ∧ ∀ y ∈ Set.Ioo (θ7 j.castSucc) (θ7 j.succ), f y < 0)) := by
          by_contra hc; dsimp [rc] at hboth; rw [if_neg hc] at hboth; omega
        have hlc_cond : ¬ hasInt (prev j) ∧ f (θ j) = 0 ∧
            ((Even (prev j : ℕ) ∧ ∀ y ∈ Set.Ioo (θ7 (prev j).castSucc) (θ7 (prev j).succ), f y < 0) ∨
             (Odd (prev j : ℕ) ∧ ∀ y ∈ Set.Ioo (θ7 (prev j).castSucc) (θ7 (prev j).succ), 0 < f y)) := by
          by_contra hc; dsimp [lc] at hboth; rw [if_neg hc] at hboth; omega
        have hderiv0 : deriv f (θ j) = 0 := by
          have hright : ∀ y ∈ Set.Ioo (θ j) (θ7 j.succ),
              (Even (j : ℕ) → 0 < f y) ∧ (Odd (j : ℕ) → f y < 0) := by
            intro y hy
            have hy' : y ∈ Set.Ioo (θ7 j.castSucc) (θ7 j.succ) := by
              simpa [θ7, j.isLt] using hy
            rcases hrc_cond.2.2 with ⟨hev, hpos⟩ | ⟨hod, hneg⟩
            · exact ⟨fun _ => hpos y hy', fun h => absurd hev (Nat.not_even_iff_odd.mpr h)⟩
            · exact ⟨fun h => absurd h (Nat.not_even_iff_odd.mpr hod), fun _ => hneg y hy'⟩
          have hleft_ex : ∃ a < θ j, ∀ y ∈ Set.Ioo a (θ j),
              (Even (j : ℕ) → 0 < f y) ∧ (Odd (j : ℕ) → f y < 0) := by
            by_cases hj0 : (j : ℕ) = 0
            · have hj_eq : j = 0 := Fin.ext hj0
              have hprev5 : prev j = ⟨5, by omega⟩ := Fin.ext (by simp [prev, hj0])
              refine ⟨θ ⟨5, by omega⟩ - 2 * Real.pi, by have hw : θ ⟨5, by omega⟩ < θ 0 + 2 * Real.pi := hθ_wrap; rw [hj_eq]; linarith, fun y hy => ?_⟩
              have hy' : y + 2 * Real.pi ∈ Set.Ioo (θ7 (prev j).castSucc) (θ7 (prev j).succ) := by
                have h1 : θ7 (prev j).castSucc = θ ⟨5, by omega⟩ := by
                  dsimp [θ7]; rw [hprev5]; simp
                have h2 : θ7 (prev j).succ = θ 0 + 2 * Real.pi := by
                  dsimp [θ7]; rw [hprev5]; simp
                rw [h1, h2]
                rw [hj_eq] at hy
                exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
              have hfy : f y = f (y + 2 * Real.pi) := (hf_per y).symm
              rw [hfy]
              have hodd_prev : Odd ((prev j : ℕ)) := by rw [hprev5]; exact ⟨2, by norm_num⟩
              rcases hlc_cond.2.2 with ⟨hev_p, _⟩ | ⟨_, hpos⟩
              · exact absurd hev_p (Nat.not_even_iff_odd.mpr hodd_prev)
              · exact ⟨fun _ => hpos _ hy', fun h => absurd (show Even (j : ℕ) by simp [hj0]) (Nat.not_even_iff_odd.mpr h)⟩
            · have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
              have hj_lt := j.isLt
              have hprev_eq : (prev j : ℕ) = (j : ℕ) - 1 := by simp [prev]; omega
              have hprev_lt5 : (prev j : ℕ) < 5 := by omega
              have hθ_lt : θ (prev j) < θ j := by
                have h := hθ_inc ⟨(prev j : ℕ), hprev_lt5⟩
                have h1 : (⟨(prev j : ℕ), hprev_lt5⟩ : Fin 5).castSucc = prev j := Fin.ext rfl
                have h2 : (⟨(prev j : ℕ), hprev_lt5⟩ : Fin 5).succ = j := Fin.ext (by change (prev j : ℕ) + 1 = (j : ℕ); omega)
                rw [h1, h2] at h
                exact h
              refine ⟨θ (prev j), hθ_lt, fun y hy => ?_⟩
              have hy' : y ∈ Set.Ioo (θ7 (prev j).castSucc) (θ7 (prev j).succ) := by
                have h1 : θ7 (prev j).castSucc = θ (prev j) := by dsimp [θ7]; simp [(prev j).isLt]
                have h2 : θ7 (prev j).succ = θ j := by
                  dsimp [θ7]; rw [dif_pos (by change (prev j : ℕ) + 1 < 6; omega)]
                  congr 1; exact Fin.ext (by change (prev j : ℕ) + 1 = (j : ℕ); omega)
                rw [h1, h2]; exact hy
              rcases Nat.even_or_odd (j : ℕ) with hev | hod
              · have hod_p : Odd (prev j : ℕ) := by
                  rcases hev with ⟨m, hm⟩
                  rw [hprev_eq]; exact ⟨m - 1, by omega⟩
                rcases hlc_cond.2.2 with ⟨hev_p, _⟩ | ⟨_, hpos⟩
                · exact absurd hev_p (Nat.not_even_iff_odd.mpr hod_p)
                · exact ⟨fun _ => hpos y hy', fun h => absurd hev (Nat.not_even_iff_odd.mpr h)⟩
              · have hev_p : Even (prev j : ℕ) := by
                  rcases hod with ⟨m, hm⟩
                  rw [hprev_eq]; exact ⟨m, by omega⟩
                rcases hlc_cond.2.2 with ⟨_, hneg⟩ | ⟨hod_p, _⟩
                · exact ⟨fun h => absurd h (Nat.not_even_iff_odd.mpr hod), fun _ => hneg y hy'⟩
                · exact absurd hev_p (Nat.not_even_iff_odd.mpr hod_p)
          obtain ⟨a, ha, hleft⟩ := hleft_ex
          have hb : θ j < θ7 j.succ := by
            simpa [θ7, j.isLt] using hθ7_inc j
          rcases Nat.even_or_odd (j : ℕ) with hev | hod
          · have hmin : IsLocalMin f (θ j) := by
              refine Filter.eventually_of_mem (Ioo_mem_nhds ha hb) fun y hy => ?_
              rcases lt_trichotomy y (θ j) with hlt | rfl | hgt
              · exact hf0 ▸ ((hleft y ⟨hy.1, hlt⟩).1 hev).le
              · exact le_rfl
              · exact hf0 ▸ ((hright y ⟨hgt, hy.2⟩).1 hev).le
            exact hmin.deriv_eq_zero
          · have hmax : IsLocalMax f (θ j) := by
              refine Filter.eventually_of_mem (Ioo_mem_nhds ha hb) fun y hy => ?_
              rcases lt_trichotomy y (θ j) with hlt | rfl | hgt
              · exact hf0 ▸ ((hleft y ⟨hy.1, hlt⟩).2 hod).le
              · exact le_rfl
              · exact hf0 ▸ ((hright y ⟨hgt, hy.2⟩).2 hod).le
            exact hmax.deriv_eq_zero
        rw [mult2_eq_two hf0 hderiv0, hboth.1, hboth.2]
      · have : rc j ≤ 1 := by simp only [rc]; split_ifs <;> omega
        have : lc j ≤ 1 := by simp only [lc]; split_ifs <;> omega
        have : rc j + lc j ≤ 1 := by omega
        exact le_trans this (mult2_pos_of_zero hf0)
    · rw [if_neg hf0]
      have hrc0 : rc j = 0 := by simp [rc, hf0]
      have hlc0 : lc j = 0 := by simp [lc, hf0]
      omega
  have hS_mem : ∀ x ∈ S, x ∈ Set.Ico 0 (2 * Real.pi) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact htoIco_mem _
    · rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact htoIco_mem _
  have hS_zero : ∀ x ∈ S, f x = 0 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      rw [hf_toIco]
      exact (hS_int_mem k (Finset.mem_filter.mp hk).2).2
    · rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      rw [hf_toIco]
      exact (Finset.mem_filter.mp hk).2
  have hle4 := root_mult2_sum_le_four hu0 hPu0 hfC hMC hf_per hP_eq S hS_mem hS_zero
  have hsum_split : ∑ x ∈ S, mult2 f x = (∑ x ∈ S_int, mult2 f x) + (∑ x ∈ S_vert, mult2 f x) :=
    Finset.sum_union hS_disj
  have h1_int : (Finset.univ.filter hasInt).card ≤ ∑ x ∈ S_int, mult2 f x := by
    rw [← Finset.card_image_of_injOn h_yInt_inj]
    calc ((Finset.univ.filter hasInt).image (fun k => toIco (yInt k))).card
        = ∑ _ ∈ S_int, 1 := by simp [S_int]
      _ ≤ ∑ x ∈ S_int, mult2 f x := Finset.sum_le_sum fun x hx =>
          mult2_pos_of_zero (hS_zero x (Finset.mem_union_left _ hx))
  have h2_vert : ∑ j : Fin 6, (rc j + lc j) ≤ ∑ x ∈ S_vert, mult2 f x := by
    calc ∑ j : Fin 6, (rc j + lc j)
        ≤ ∑ j : Fin 6, (if f (θ j) = 0 then mult2 f (θ j) else 0) :=
          Finset.sum_le_sum fun j _ => hrc_lc_le j
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin 6 => f (θ j) = 0), mult2 f (θ j) := by
          rw [Finset.sum_filter]
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin 6 => f (θ j) = 0), mult2 f (toIco (θ j)) := by
          congr 1; ext j; rw [hmult_toIco]
      _ = ∑ x ∈ S_vert, mult2 f x := by
          rw [Finset.sum_image]
          intro a ha b hb heq; exact h_vert_inj ha hb heq
  omega

-- Section 2: Orientation, triangle cones, and alternates -> best + uniqueness

def posOrient (t : Triangle) : Prop :=
  0 < cross (subPt t.2.1 t.1) (subPt t.2.2 t.1)

lemma swap_triangle_iff (a b c : Point) :
    triangle (a, c, b) ↔ triangle (a, b, c) := by
  simp only [triangle, ne_eq]
  tauto

lemma swap_error_eq (a b c : Point) (e : Ellipse) (u : Point) :
    error (a, c, b) e u = error (a, b, c) e u := by
  simp only [error]
  rw [max_comm (dot c u) (dot b u)]

lemma swap_within_iff (a b c : Point) (e : Ellipse) (d : ℝ) :
    within (a, c, b) e d ↔ within (a, b, c) e d := by
  simp only [within, swap_error_eq]

lemma swap_best_iff (a b c : Point) (e : Ellipse) :
    best (a, c, b) e ↔ best (a, b, c) e := by
  simp only [best, swap_within_iff]

lemma contacts_comm_edge (t : Triangle) (e : Ellipse) (d : ℝ) (a b c : Point) :
    (∃ u, dot u u = 1 ∧ dot a u = dot b u ∧ dot c u < dot a u ∧ error t e u = d) ↔
    (∃ u, dot u u = 1 ∧ dot b u = dot a u ∧ dot c u < dot b u ∧ error t e u = d) := by
  constructor <;> rintro ⟨u, h1, h2, h3, h4⟩ <;> exact ⟨u, h1, h2.symm, by linarith, h4⟩

lemma swap_alternates_iff (a b c : Point) (e : Ellipse) :
    alternates (a, c, b) e ↔ alternates (a, b, c) e := by
  simp only [alternates, swap_within_iff, contacts, swap_error_eq]
  constructor
  · rintro ⟨d, hd, hw, ⟨hAB, hA⟩, ⟨hBC, hB⟩, ⟨hCA, hC⟩⟩
    refine ⟨d, hd, hw, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact (contacts_comm_edge _ _ _ _ _ _).mp hCA
    · rcases hA with ⟨v, h1, h2, h3, h4⟩; exact ⟨v, h1, h3, h2, h4⟩
    · exact (contacts_comm_edge _ _ _ _ _ _).mp hBC
    · rcases hC with ⟨v, h1, h2, h3, h4⟩; exact ⟨v, h1, h3, h2, h4⟩
    · exact (contacts_comm_edge _ _ _ _ _ _).mp hAB
    · rcases hB with ⟨v, h1, h2, h3, h4⟩; exact ⟨v, h1, h3, h2, h4⟩
  · rintro ⟨d, hd, hw, ⟨hAB, hA⟩, ⟨hBC, hB⟩, ⟨hCA, hC⟩⟩
    refine ⟨d, hd, hw, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact (contacts_comm_edge _ _ _ _ _ _).mp hCA
    · rcases hA with ⟨v, h1, h2, h3, h4⟩; exact ⟨v, h1, h3, h2, h4⟩
    · exact (contacts_comm_edge _ _ _ _ _ _).mp hBC
    · rcases hC with ⟨v, h1, h2, h3, h4⟩; exact ⟨v, h1, h3, h2, h4⟩
    · exact (contacts_comm_edge _ _ _ _ _ _).mp hAB
    · rcases hB with ⟨v, h1, h2, h3, h4⟩; exact ⟨v, h1, h3, h2, h4⟩

def diffHomog4 (e f : Ellipse) : Homog4 :=
  let dx := f.1.1 - e.1.1
  let dy := f.1.2 - e.1.2
  let a := e.2.1 - f.2.1
  let b := e.2.2.1 - f.2.2.1
  let c := e.2.2.2 - f.2.2.2
  let A := e.2.1 + f.2.1
  let B := e.2.2.1 + f.2.2.1
  let C := e.2.2.2 + f.2.2.2
  { c4 := a ^ 2 + dx ^ 4 - 2 * dx ^ 2 * A
    c3 := 4 * a * b + 4 * dx ^ 3 * dy - 2 * (dx ^ 2 * (2 * B) + 2 * dx * dy * A)
    c2 := 2 * a * c + 4 * b ^ 2 + 6 * dx ^ 2 * dy ^ 2 -
            2 * (dx ^ 2 * C + 2 * dx * dy * (2 * B) + dy ^ 2 * A)
    c1 := 4 * b * c + 4 * dx * dy ^ 3 - 2 * (2 * dx * dy * C + dy ^ 2 * (2 * B))
    c0 := c ^ 2 + dy ^ 4 - 2 * dy ^ 2 * C }

lemma diffHomog4_eval (e f : Ellipse) (u : Point) :
    (diffHomog4 e f).eval u =
      (quad e u - quad f u) ^ 2 + (dot (subPt f.1 e.1) u) ^ 4 -
        2 * (dot (subPt f.1 e.1) u) ^ 2 * (quad e u + quad f u) := by
  simp [diffHomog4, Homog4.eval, quad, dot, subPt]
  ring

lemma diffHomog4_factor (e f : Ellipse) (he : positive e) (hf : positive f) (θ : ℝ) :
    let u := uAngle θ
    let Δ := fun φ => hE f (uAngle φ) - hE e (uAngle φ)
    let M := fun φ => (Real.sqrt (quad e (uAngle φ)) + Real.sqrt (quad f (uAngle φ))) ^ 2 -
        (dot (subPt f.1 e.1) (uAngle φ)) ^ 2
    (diffHomog4 e f).eval u = M θ * Δ θ * Δ (θ + Real.pi) := by
  intro u Δ M
  have hq1 : quad e u ≥ 0 := quad_nonneg_of_semipos (positive_imp_semipos he) u
  have hq2 : quad f u ≥ 0 := quad_nonneg_of_semipos (positive_imp_semipos hf) u
  have hpi : uAngle (θ + Real.pi) = negPt u := uAngle_add_pi θ
  have hΔ1 : Δ θ = dot (subPt f.1 e.1) u + Real.sqrt (quad f u) - Real.sqrt (quad e u) := by
    simp only [Δ, hE, u, dot_sub_left]; ring
  have hΔ2 : Δ (θ + Real.pi) =
      -(dot (subPt f.1 e.1) u) + Real.sqrt (quad f u) - Real.sqrt (quad e u) := by
    simp only [Δ, hpi, hE, dot_neg_right, dot_sub_left]
    have hqe : quad e (negPt u) = quad e u := by simp [quad, negPt]
    have hqf : quad f (negPt u) = quad f u := by simp [quad, negPt]
    rw [hqe, hqf]; ring
  have hprod : M θ * Δ θ * Δ (θ + Real.pi) =
      ((Real.sqrt (quad f u) + Real.sqrt (quad e u)) ^ 2 - (dot (subPt f.1 e.1) u) ^ 2) *
      ((Real.sqrt (quad f u) - Real.sqrt (quad e u)) ^ 2 - (dot (subPt f.1 e.1) u) ^ 2) := by
    rw [hΔ1, hΔ2]; dsimp [M]; ring
  rw [hprod, diffHomog4_eval]
  have hr : ((Real.sqrt (quad f u) + Real.sqrt (quad e u)) ^ 2 - (dot (subPt f.1 e.1) u) ^ 2) *
      ((Real.sqrt (quad f u) - Real.sqrt (quad e u)) ^ 2 - (dot (subPt f.1 e.1) u) ^ 2) =
      (Real.sqrt (quad e u) ^ 2 - Real.sqrt (quad f u) ^ 2) ^ 2 + (dot (subPt f.1 e.1) u) ^ 4 -
        2 * (dot (subPt f.1 e.1) u) ^ 2 * (Real.sqrt (quad e u) ^ 2 + Real.sqrt (quad f u) ^ 2) := by
    ring
  rw [hr, Real.sq_sqrt hq1, Real.sq_sqrt hq2]

lemma diffHomog4_ne_zero {e f : Ellipse} (he : positive e) (hf : positive f) (hne : f ≠ e) :
    ∃ u : Point, unitVec u ∧ (diffHomog4 e f).eval u ≠ 0 := by
  by_contra hall
  push Not at hall
  have hzero : ∀ u : Point, (diffHomog4 e f).eval u = 0 := by
    intro u
    by_cases hu : u = (0, 0)
    · subst hu; simp [Homog4.eval]
    · have hun := unitVec_normalize hu
      have h := hall (smulPt (1 / normPt u) u) hun
      have hpos : 0 < normPt u := (normPt_pos_iff u).mpr hu
      have heq : (diffHomog4 e f).eval (smulPt (1 / normPt u) u) =
          (1 / normPt u) ^ 4 * (diffHomog4 e f).eval u := by
        simp [Homog4.eval, smulPt]; ring
      rw [heq] at h
      exact (mul_eq_zero.mp h).resolve_left (by positivity)
  set d := subPt f.1 e.1
  by_cases hd0 : d = (0, 0)
  · have hc_eq : f.1 = e.1 := by
      have h1 : f.1.1 - e.1.1 = 0 := congrArg Prod.fst hd0
      have h2 : f.1.2 - e.1.2 = 0 := congrArg Prod.snd hd0
      exact Prod.ext (by linarith) (by linarith)
    have hq_eq : ∀ u, quad e u = quad f u := by
      intro u
      have hu := hzero u
      rw [diffHomog4_eval] at hu
      have hd_dot : dot d u = 0 := by simp [d, hd0, dot]
      rw [hd_dot] at hu
      nlinarith
    have h1 : e.2.1 = f.2.1 := by
      have := hq_eq (1, 0); simp [quad] at this; exact this
    have h3 : e.2.2.2 = f.2.2.2 := by
      have := hq_eq (0, 1); simp [quad] at this; exact this
    have h2 : e.2.2.1 = f.2.2.1 := by
      have := hq_eq (1, 1); simp [quad, h1, h3] at this; linarith
    apply hne
    rcases e with ⟨e1, e21, e22, e23⟩
    rcases f with ⟨f1, f21, f22, f23⟩
    simp only at hc_eq h1 h2 h3
    subst hc_eq; subst h1; subst h2; subst h3; rfl
  · have hd_perp : quad e (-d.2, d.1) = quad f (-d.2, d.1) := by
      have hu := hzero (-d.2, d.1)
      rw [diffHomog4_eval] at hu
      have hdot : dot d (-d.2, d.1) = 0 := by simp [dot]; ring
      rw [hdot] at hu
      nlinarith
    have hdx_ne : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
      by_contra h; push Not at h; exact hd0 (Prod.ext h.1 h.2)
    have hfactor : ∃ l1 l2 : ℝ, ∀ u : Point,
        quad e u - quad f u = (d.1 * u.1 + d.2 * u.2) * (l1 * u.1 + l2 * u.2) := by
      set a := e.2.1 - f.2.1
      set b := e.2.2.1 - f.2.2.1
      set c := e.2.2.2 - f.2.2.2
      have h0 : a * d.2 ^ 2 - 2 * b * d.1 * d.2 + c * d.1 ^ 2 = 0 := by
        have := hd_perp
        simp only [quad] at this
        linear_combination this
      rcases hdx_ne with hx | hy
      · refine ⟨a / d.1, (2 * b - (a / d.1) * d.2) / d.1, fun u => ?_⟩
        have hq : quad e u - quad f u = a * u.1 ^ 2 + 2 * b * u.1 * u.2 + c * u.2 ^ 2 := by
          simp only [quad, a, b, c]; ring
        have hc_eq : c = (2 * b * d.1 * d.2 - a * d.2 ^ 2) / d.1 ^ 2 := by
          field_simp [hx]; linarith
        rw [hq, hc_eq]
        field_simp [hx]
        ring
      · refine ⟨(2 * b - (c / d.2) * d.1) / d.2, c / d.2, fun u => ?_⟩
        have hq : quad e u - quad f u = a * u.1 ^ 2 + 2 * b * u.1 * u.2 + c * u.2 ^ 2 := by
          simp only [quad, a, b, c]; ring
        have ha_eq : a = (2 * b * d.1 * d.2 - c * d.1 ^ 2) / d.2 ^ 2 := by
          field_simp [hy]; linarith
        rw [hq, ha_eq]
        field_simp [hy]
        ring
    rcases hfactor with ⟨l1, l2, hfac⟩
    have hquad_zero : ∀ u : Point, d.1 * u.1 + d.2 * u.2 ≠ 0 →
        (l1 * u.1 + l2 * u.2) ^ 2 + (d.1 * u.1 + d.2 * u.2) ^ 2 = 2 * (quad e u + quad f u) := by
      intro u hdu
      have hu := hzero u
      rw [diffHomog4_eval] at hu
      have hdot : dot d u = d.1 * u.1 + d.2 * u.2 := rfl
      rw [hdot, hfac u] at hu
      have hring : ((d.1 * u.1 + d.2 * u.2) * (l1 * u.1 + l2 * u.2)) ^ 2 +
          (d.1 * u.1 + d.2 * u.2) ^ 4 -
          2 * (d.1 * u.1 + d.2 * u.2) ^ 2 * (quad e u + quad f u) =
          (d.1 * u.1 + d.2 * u.2) ^ 2 * ((l1 * u.1 + l2 * u.2) ^ 2 +
          (d.1 * u.1 + d.2 * u.2) ^ 2 - 2 * (quad e u + quad f u)) := by ring
      rw [hring] at hu
      have hsq : (d.1 * u.1 + d.2 * u.2) ^ 2 ≠ 0 := pow_ne_zero 2 hdu
      linarith [(mul_eq_zero.mp hu).resolve_left hsq]
    have hquad_all : ∀ u : Point,
        (l1 * u.1 + l2 * u.2) ^ 2 + (d.1 * u.1 + d.2 * u.2) ^ 2 = 2 * (quad e u + quad f u) := by
      intro u
      by_cases hdu : d.1 * u.1 + d.2 * u.2 ≠ 0
      · exact hquad_zero u hdu
      · push Not at hdu
        have hd_sq : d.1 ^ 2 + d.2 ^ 2 > 0 := by
          rcases hdx_ne with hx | hy <;> positivity
        have h_t : ∀ t : ℝ, t ≠ 0 →
            (l1 * (u.1 + t * d.1) + l2 * (u.2 + t * d.2)) ^ 2 +
            (d.1 * (u.1 + t * d.1) + d.2 * (u.2 + t * d.2)) ^ 2 -
            2 * (quad e (u.1 + t * d.1, u.2 + t * d.2) + quad f (u.1 + t * d.1, u.2 + t * d.2)) = 0 := by
          intro t ht
          have hne_t : d.1 * (u.1 + t * d.1) + d.2 * (u.2 + t * d.2) ≠ 0 := by
            have : d.1 * (u.1 + t * d.1) + d.2 * (u.2 + t * d.2) =
                (d.1 * u.1 + d.2 * u.2) + t * (d.1 ^ 2 + d.2 ^ 2) := by ring
            rw [this, hdu, zero_add]
            exact mul_ne_zero ht hd_sq.ne'
          linarith [hquad_zero (u.1 + t * d.1, u.2 + t * d.2) hne_t]
        have hp1 := h_t 1 one_ne_zero
        have hm1 := h_t (-1) (by norm_num)
        have hp2 := h_t 2 (by norm_num)
        simp only [quad] at hp1 hm1 hp2 ⊢
        have hsum1 : 2 * ((l1 * u.1 + l2 * u.2) ^ 2 + (d.1 * u.1 + d.2 * u.2) ^ 2 -
            2 * (e.2.1 * u.1 ^ 2 + 2 * e.2.2.1 * u.1 * u.2 + e.2.2.2 * u.2 ^ 2 +
                (f.2.1 * u.1 ^ 2 + 2 * f.2.2.1 * u.1 * u.2 + f.2.2.2 * u.2 ^ 2))) +
            2 * ((l1 * d.1 + l2 * d.2) ^ 2 + (d.1 ^ 2 + d.2 ^ 2) ^ 2 -
            2 * (e.2.1 * d.1 ^ 2 + 2 * e.2.2.1 * d.1 * d.2 + e.2.2.2 * d.2 ^ 2 +
                (f.2.1 * d.1 ^ 2 + 2 * f.2.2.1 * d.1 * d.2 + f.2.2.2 * d.2 ^ 2))) = 0 := by
          linear_combination hp1 + hm1
        have hsum2 : 3 * ((l1 * u.1 + l2 * u.2) ^ 2 + (d.1 * u.1 + d.2 * u.2) ^ 2 -
            2 * (e.2.1 * u.1 ^ 2 + 2 * e.2.2.1 * u.1 * u.2 + e.2.2.2 * u.2 ^ 2 +
                (f.2.1 * u.1 ^ 2 + 2 * f.2.2.1 * u.1 * u.2 + f.2.2.2 * u.2 ^ 2))) +
            6 * ((l1 * d.1 + l2 * d.2) ^ 2 + (d.1 ^ 2 + d.2 ^ 2) ^ 2 -
            2 * (e.2.1 * d.1 ^ 2 + 2 * e.2.2.1 * d.1 * d.2 + e.2.2.2 * d.2 ^ 2 +
                (f.2.1 * d.1 ^ 2 + 2 * f.2.2.1 * d.1 * d.2 + f.2.2.2 * d.2 ^ 2))) = 0 := by
          linear_combination hp2 + 2 * hm1
        linarith
    have h4e : ∀ u : Point, 4 * quad e u = ((l1 + d.1) * u.1 + (l2 + d.2) * u.2) ^ 2 := by
      intro u
      have hA := hfac u
      have hB := hquad_all u
      linear_combination -hB + 2 * hA
    by_cases hld : l1 + d.1 = 0 ∧ l2 + d.2 = 0
    · have h0 := h4e (1, 0)
      rw [hld.1, hld.2] at h0
      have hpos : 0 < quad e (1, 0) := quad_pos_of_positive he (by norm_num)
      linarith
    · have hw : (-(l2 + d.2), l1 + d.1) ≠ (0, 0) := by
        intro h; apply hld
        exact ⟨by linarith [congrArg Prod.snd h], by linarith [congrArg Prod.fst h]⟩
      have h0 := h4e (-(l2 + d.2), l1 + d.1)
      have hring : (l1 + d.1) * -(l2 + d.2) + (l2 + d.2) * (l1 + d.1) = 0 := by ring
      rw [hring] at h0
      have hpos : 0 < quad e (-(l2 + d.2), l1 + d.1) := quad_pos_of_positive he hw
      linarith

lemma contDiff_hE_uAngle {e : Ellipse} (he : positive e) :
    ContDiff ℝ ⊤ (fun θ => hE e (uAngle θ)) := by
  have h1 : ContDiff ℝ ⊤ (fun θ => dot e.1 (uAngle θ)) := by
    unfold dot uAngle; fun_prop
  have h2 : ContDiff ℝ ⊤ (fun θ => quad e (uAngle θ)) := by
    unfold quad uAngle; fun_prop
  have h3 : ContDiff ℝ ⊤ (fun θ => Real.sqrt (quad e (uAngle θ))) :=
    h2.sqrt fun θ => (quad_pos_of_unit he (unitVec_uAngle θ)).ne'
  exact h1.add h3

lemma edge_normal_exists_and_unique (P Q R : Point) (hcr : 0 < cross (subPt Q P) (subPt R P)) :
    let u0 := smulPt (1 / normPt (subPt Q P)) (Q.2 - P.2, -(Q.1 - P.1))
    unitVec u0 ∧ dot P u0 = dot Q u0 ∧ dot R u0 < dot P u0 ∧
    (∀ u : Point, unitVec u → dot P u = dot Q u → dot R u < dot P u → u = u0) ∧
    (∀ v : Point, dot (subPt Q P) v = cross u0 v * normPt (subPt Q P)) := by
  intro u0
  have hPQ_ne : subPt Q P ≠ (0, 0) := by
    intro h; simp [h, cross] at hcr
  have hnorm : 0 < normPt (subPt Q P) := (normPt_pos_iff _).mpr hPQ_ne
  let n : Point := (Q.2 - P.2, -(Q.1 - P.1))
  have hn_norm : normPt n = normPt (subPt Q P) := by
    simp only [normPt, normSq, dot, n, subPt]; ring_nf
  have hu0_unit : unitVec u0 := by
    have hn_ne : n ≠ (0, 0) := fun h => hnorm.ne' (by rw [← hn_norm, h]; simp [normPt, normSq, dot])
    change unitVec (smulPt (1 / normPt (subPt Q P)) n)
    rw [← hn_norm]; exact unitVec_normalize hn_ne
  have hPQ_u0 : dot P u0 = dot Q u0 := by
    have : dot (subPt Q P) u0 = 0 := by simp [dot, subPt, u0, smulPt]; ring
    rw [dot_sub_left] at this; linarith
  have hPR_u0 : dot R u0 < dot P u0 := by
    have hdot : dot (subPt R P) u0 = (1 / normPt (subPt Q P)) * (-cross (subPt Q P) (subPt R P)) := by
      simp [dot, subPt, u0, smulPt, cross]; ring
    have hlt : dot (subPt R P) u0 < 0 := by rw [hdot]; exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
    rw [dot_sub_left] at hlt; linarith
  refine ⟨hu0_unit, hPQ_u0, hPR_u0, ?_, ?_⟩
  · intro u hu hPQ hPR
    have hdot_r : (R.1 - P.1) * u.1 + (R.2 - P.2) * u.2 < 0 := by
      have : dot (subPt R P) u < 0 := by rw [dot_sub_left]; linarith
      exact this
    have hcol : ∃ k : ℝ, u = smulPt k n := by
      by_cases hx : Q.1 - P.1 = 0
      · have hy : Q.2 - P.2 ≠ 0 := fun hy => hPQ_ne (Prod.ext hx hy)
        have hdot_e : (Q.1 - P.1) * u.1 + (Q.2 - P.2) * u.2 = 0 := by
          have : dot (subPt Q P) u = 0 := by rw [dot_sub_left]; linarith
          exact this
        have hu2 : u.2 = 0 := by
          rw [hx, zero_mul, zero_add] at hdot_e
          exact (mul_eq_zero.mp hdot_e).resolve_left hy
        refine ⟨u.1 / (Q.2 - P.2), Prod.ext ?_ ?_⟩
        · simp [smulPt, n]; field_simp [hy]
        · simp [smulPt, n, hx, hu2]
      · have hdot_e : (Q.1 - P.1) * u.1 + (Q.2 - P.2) * u.2 = 0 := by
          have : dot (subPt Q P) u = 0 := by rw [dot_sub_left]; linarith
          exact this
        refine ⟨-u.2 / (Q.1 - P.1), Prod.ext ?_ ?_⟩
        · simp [smulPt, n]; field_simp [hx]; linarith
        · simp [smulPt, n]; field_simp [hx]; ring
    rcases hcol with ⟨k, rfl⟩
    have hk_pos : 0 < k := by
      have h1 : dot (subPt R P) (smulPt k n) < 0 := hdot_r
      rw [dot_smul_right] at h1
      have h2 : dot (subPt R P) n = -cross (subPt Q P) (subPt R P) := by
        simp [dot, subPt, n, cross]; ring
      rw [h2] at h1
      nlinarith
    have hksq : k ^ 2 * normSq n = 1 := by
      have h1 : dot (smulPt k n) (smulPt k n) = 1 := hu
      simp only [dot_smul_left, dot_smul_right] at h1
      dsimp [normSq]; linarith [show k * (k * dot n n) = k ^ 2 * dot n n by ring]
    have hnsq : normSq n = normPt (subPt Q P) ^ 2 := by rw [← hn_norm, normPt_sq]
    have hk_eq : k = 1 / normPt (subPt Q P) := by
      have hkn : (k * normPt (subPt Q P)) ^ 2 = 1 := by rw [mul_pow, ← hnsq]; linarith
      have : k * normPt (subPt Q P) = 1 := by nlinarith [mul_pos hk_pos hnorm]
      field_simp [hnorm.ne']; linarith
    rw [hk_eq]
  · intro v
    simp only [dot, subPt, cross, smulPt, u0]
    have hne : normPt (subPt Q P) ≠ 0 := hnorm.ne'
    simp only [subPt] at hne
    field_simp [hne]
    ring

lemma sin_pos_iff_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    0 < Real.sin θ ↔ θ ∈ Set.Ioo 0 Real.pi := by
  constructor
  · intro h
    refine ⟨lt_of_le_of_ne hθ.1 ?_, ?_⟩
    · intro h0; subst h0; simp at h
    · by_contra hge; push Not at hge
      have hle : Real.sin θ ≤ 0 := by
        have h1 : Real.sin (θ - Real.pi) ≥ 0 :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ.2])
        rw [Real.sin_sub_pi] at h1
        linarith
      linarith
  · intro h; exact Real.sin_pos_of_pos_of_lt_pi h.1 h.2

lemma sin_neg_iff_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    Real.sin θ < 0 ↔ θ ∈ Set.Ioo Real.pi (2 * Real.pi) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      have hge : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hle
      linarith
    · refine lt_of_le_of_ne (le_of_lt hθ.2) ?_
      intro h2pi
      have : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
      linarith [hθ.2]
  · intro h
    have h1 : 0 < Real.sin (θ - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])
    rw [Real.sin_sub_pi] at h1
    linarith

lemma sin_sub_neg_of_Ioo {θ α : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (hα : α ∈ Set.Ioo 0 Real.pi) :
    Real.sin (θ - α) < 0 ↔ θ < α := by
  constructor
  · intro h
    by_contra hge; push Not at hge
    have hge0 : 0 ≤ Real.sin (θ - α) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ.2, hα.1])
    linarith
  · intro hlt
    have h1 : 0 < Real.sin (α - θ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.1, hα.2])
    have h2 : Real.sin (θ - α) = -Real.sin (α - θ) := by rw [← Real.sin_neg, neg_sub]
    linarith

lemma sin_sub_pos_of_Ioo_pi_two_pi {θ α : ℝ} (hθ : θ ∈ Set.Ioo Real.pi (2 * Real.pi))
    (hα : α ∈ Set.Ioo Real.pi (2 * Real.pi)) :
    0 < Real.sin (θ - α) ↔ α < θ := by
  constructor
  · intro h
    by_contra hle; push Not at hle
    have hpos : 0 ≤ Real.sin (α - θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ.1, hα.2])
    have h2 : Real.sin (θ - α) = -Real.sin (α - θ) := by rw [← Real.sin_neg, neg_sub]
    linarith
  · intro hgt
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.2, hα.1])

lemma triangle_relAngles {t : Triangle} (ht : posOrient t) :
    let uAB := smulPt (1 / normPt (subPt t.2.1 t.1)) (t.2.1.2 - t.1.2, -(t.2.1.1 - t.1.1))
    let uBC := smulPt (1 / normPt (subPt t.2.2 t.2.1)) (t.2.2.2 - t.2.1.2, -(t.2.2.1 - t.2.1.1))
    let uCA := smulPt (1 / normPt (subPt t.1 t.2.2)) (t.1.2 - t.2.2.2, -(t.1.1 - t.2.2.1))
    let θ0 := angleOf uCA
    let rel := fun u => let a := angleOf u - θ0; if 0 ≤ a then a else a + 2 * Real.pi
    rel uCA = 0 ∧
    rel uAB ∈ Set.Ioo 0 Real.pi ∧
    rel uBC ∈ Set.Ioo Real.pi (2 * Real.pi) ∧
    rel uBC - rel uAB ∈ Set.Ioo 0 Real.pi ∧
    (∀ u, unitVec u → rel u ∈ Set.Ico 0 (2 * Real.pi) ∧ uAngle (θ0 + rel u) = u) ∧
    (∀ v, unitVec v → ((dot t.2.1 v < dot t.1 v ∧ dot t.2.2 v < dot t.1 v) ↔ rel v ∈ Set.Ioo 0 (rel uAB))) ∧
    (∀ v, unitVec v → ((dot t.1 v < dot t.2.1 v ∧ dot t.2.2 v < dot t.2.1 v) ↔ rel v ∈ Set.Ioo (rel uAB) (rel uBC))) ∧
    (∀ v, unitVec v → ((dot t.1 v < dot t.2.2 v ∧ dot t.2.1 v < dot t.2.2 v) ↔ rel v ∈ Set.Ioo (rel uBC) (2 * Real.pi))) := by
  have hcr_BC : 0 < cross (subPt t.2.2 t.2.1) (subPt t.1 t.2.1) := by
    have : cross (subPt t.2.2 t.2.1) (subPt t.1 t.2.1) = cross (subPt t.2.1 t.1) (subPt t.2.2 t.1) := by
      simp [cross, subPt]; ring
    have ht' : 0 < cross (subPt t.2.1 t.1) (subPt t.2.2 t.1) := ht
    linarith [ht']
  have hcr_CA : 0 < cross (subPt t.1 t.2.2) (subPt t.2.1 t.2.2) := by
    have : cross (subPt t.1 t.2.2) (subPt t.2.1 t.2.2) = cross (subPt t.2.1 t.1) (subPt t.2.2 t.1) := by
      simp [cross, subPt]; ring
    have ht' : 0 < cross (subPt t.2.1 t.1) (subPt t.2.2 t.1) := ht
    linarith [ht']
  obtain ⟨huAB_unit, hAB_eq, hC_lt, _, hdot_AB⟩ := edge_normal_exists_and_unique t.1 t.2.1 t.2.2 ht
  obtain ⟨huBC_unit, hBC_eq, hA_lt, _, hdot_BC⟩ := edge_normal_exists_and_unique t.2.1 t.2.2 t.1 hcr_BC
  obtain ⟨huCA_unit, hCA_eq, hB_lt, _, hdot_CA⟩ := edge_normal_exists_and_unique t.2.2 t.1 t.2.1 hcr_CA
  set uAB := smulPt (1 / normPt (subPt t.2.1 t.1)) (t.2.1.2 - t.1.2, -(t.2.1.1 - t.1.1))
  set uBC := smulPt (1 / normPt (subPt t.2.2 t.2.1)) (t.2.2.2 - t.2.1.2, -(t.2.2.1 - t.2.1.1))
  set uCA := smulPt (1 / normPt (subPt t.1 t.2.2)) (t.1.2 - t.2.2.2, -(t.1.1 - t.2.2.1))
  set θ0 := angleOf uCA
  set rel : Point → ℝ := fun u => let a := angleOf u - θ0; if 0 ≤ a then a else a + 2 * Real.pi
  have hAB_ne : subPt t.2.1 t.1 ≠ (0, 0) := fun h => by unfold posOrient at ht; rw [h] at ht; simp [cross] at ht
  have hBC_ne : subPt t.2.2 t.2.1 ≠ (0, 0) := fun h => by simp [h, cross] at hcr_BC
  have hCA_ne : subPt t.1 t.2.2 ≠ (0, 0) := fun h => by simp [h, cross] at hcr_CA
  have hnorm_AB : 0 < normPt (subPt t.2.1 t.1) := (normPt_pos_iff _).mpr hAB_ne
  have hnorm_BC : 0 < normPt (subPt t.2.2 t.2.1) := (normPt_pos_iff _).mpr hBC_ne
  have hnorm_CA : 0 < normPt (subPt t.1 t.2.2) := (normPt_pos_iff _).mpr hCA_ne
  have hrel_uCA : rel uCA = 0 := by simp [rel, θ0]
  have hrel_prop : ∀ u, unitVec u → rel u ∈ Set.Ico 0 (2 * Real.pi) ∧ uAngle (θ0 + rel u) = u := by
    intro u hu
    have h1 := angleOf_mem hu
    have h2 := angleOf_mem huCA_unit
    refine ⟨?_, ?_⟩
    · dsimp [rel]; split_ifs with h <;> exact ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩
    · dsimp [rel]; split_ifs with h
      · rw [add_sub_cancel]; exact uAngle_angleOf hu
      · rw [show θ0 + (angleOf u - θ0 + 2 * Real.pi) = angleOf u + 2 * Real.pi by ring]
        rw [uAngle_add_two_pi]; exact uAngle_angleOf hu
  have hcross_uAngle : ∀ φ₁ φ₂ : ℝ, cross (uAngle φ₁) (uAngle φ₂) = Real.sin (φ₂ - φ₁) := by
    intro φ₁ φ₂; simp [uAngle, cross, Real.sin_sub]; ring
  have hsin_CA : ∀ {u}, unitVec u → Real.sin (rel u) = cross uCA u := by
    intro u hu
    have h1 := (hrel_prop u hu).2
    have h0 := uAngle_angleOf huCA_unit
    calc Real.sin (rel u) = Real.sin ((θ0 + rel u) - θ0) := by ring_nf
      _ = cross (uAngle θ0) (uAngle (θ0 + rel u)) := (hcross_uAngle _ _).symm
      _ = cross uCA u := by rw [h0, h1]
  have hsin_AB : ∀ {u}, unitVec u → Real.sin (rel u - rel uAB) = cross uAB u := by
    intro u hu
    have h1 := (hrel_prop u hu).2
    have h2 := (hrel_prop uAB huAB_unit).2
    calc Real.sin (rel u - rel uAB) = Real.sin ((θ0 + rel u) - (θ0 + rel uAB)) := by ring_nf
      _ = cross (uAngle (θ0 + rel uAB)) (uAngle (θ0 + rel u)) := (hcross_uAngle _ _).symm
      _ = cross uAB u := by rw [h2, h1]
  have hsin_BC : ∀ {u}, unitVec u → Real.sin (rel u - rel uBC) = cross uBC u := by
    intro u hu
    have h1 := (hrel_prop u hu).2
    have h2 := (hrel_prop uBC huBC_unit).2
    calc Real.sin (rel u - rel uBC) = Real.sin ((θ0 + rel u) - (θ0 + rel uBC)) := by ring_nf
      _ = cross (uAngle (θ0 + rel uBC)) (uAngle (θ0 + rel u)) := (hcross_uAngle _ _).symm
      _ = cross uBC u := by rw [h2, h1]
  have hcross_CA_AB : 0 < cross uCA uAB := by
    have h1 := hdot_CA uAB
    have h2 : 0 < dot (subPt t.1 t.2.2) uAB := by rw [dot_sub_left]; linarith
    exact pos_of_mul_pos_left (h1 ▸ h2) hnorm_CA.le
  have hcross_BC_CA : 0 < cross uBC uCA := by
    have h1 := hdot_BC uCA
    have h2 : 0 < dot (subPt t.2.2 t.2.1) uCA := by rw [dot_sub_left]; linarith
    exact pos_of_mul_pos_left (h1 ▸ h2) hnorm_BC.le
  have hcross_AB_BC : 0 < cross uAB uBC := by
    have h1 := hdot_AB uBC
    have h2 : 0 < dot (subPt t.2.1 t.1) uBC := by rw [dot_sub_left]; linarith
    exact pos_of_mul_pos_left (h1 ▸ h2) hnorm_AB.le
  have hrel_AB_Ioo : rel uAB ∈ Set.Ioo 0 Real.pi := by
    rw [← sin_pos_iff_mem_Ioo (hrel_prop uAB huAB_unit).1, hsin_CA huAB_unit]
    exact hcross_CA_AB
  have hrel_BC_Ioo : rel uBC ∈ Set.Ioo Real.pi (2 * Real.pi) := by
    rw [← sin_neg_iff_mem_Ioo (hrel_prop uBC huBC_unit).1, hsin_CA huBC_unit]
    have hneg : cross uCA uBC = -cross uBC uCA := by simp [cross]; ring
    linarith
  have hdiff_Ioo : rel uBC - rel uAB ∈ Set.Ioo 0 Real.pi := by
    exact ⟨by linarith [hrel_AB_Ioo.2, hrel_BC_Ioo.1], by
      by_contra hge; push Not at hge
      have hle : Real.sin (rel uBC - rel uAB) ≤ 0 := by
        have h1 : 0 ≤ Real.sin ((rel uBC - rel uAB) - Real.pi) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hrel_BC_Ioo.2, hrel_AB_Ioo.1])
        rw [Real.sin_sub_pi] at h1; linarith
      have hpos : 0 < Real.sin (rel uBC - rel uAB) := (hsin_AB huBC_unit).symm ▸ hcross_AB_BC
      linarith⟩
  refine ⟨hrel_uCA, hrel_AB_Ioo, hrel_BC_Ioo, hdiff_Ioo, hrel_prop, ?_, ?_, ?_⟩
  · intro v hv
    have hv_mem := (hrel_prop v hv).1
    have hCA_iff : dot t.2.2 v < dot t.1 v ↔ 0 < Real.sin (rel v) := by
      have h1 : dot t.2.2 v < dot t.1 v ↔ 0 < dot (subPt t.1 t.2.2) v := by
        rw [dot_sub_left]; constructor <;> intro h <;> linarith
      rw [h1, hdot_CA v, hsin_CA hv]
      exact ⟨fun h => pos_of_mul_pos_left h hnorm_CA.le, fun h => mul_pos h hnorm_CA⟩
    have hBA_iff : dot t.2.1 v < dot t.1 v ↔ Real.sin (rel v - rel uAB) < 0 := by
      have h1 : dot t.2.1 v < dot t.1 v ↔ dot (subPt t.2.1 t.1) v < 0 := by
        rw [dot_sub_left]; constructor <;> intro h <;> linarith
      rw [h1, hdot_AB v, hsin_AB hv]
      exact ⟨fun h => neg_of_mul_neg_left h hnorm_AB.le, fun h => mul_neg_of_neg_of_pos h hnorm_AB⟩
    rw [hBA_iff, hCA_iff, sin_pos_iff_mem_Ioo hv_mem]
    constructor
    · rintro ⟨hBA, hCA⟩
      rw [sin_sub_neg_of_Ioo hCA hrel_AB_Ioo] at hBA
      exact ⟨hCA.1, hBA⟩
    · intro hmem
      have hCA : rel v ∈ Set.Ioo 0 Real.pi := ⟨hmem.1, lt_trans hmem.2 hrel_AB_Ioo.2⟩
      exact ⟨(sin_sub_neg_of_Ioo hCA hrel_AB_Ioo).mpr hmem.2, hCA⟩
  · intro v hv
    have hv_mem := (hrel_prop v hv).1
    have hAB_iff : dot t.1 v < dot t.2.1 v ↔ 0 < Real.sin (rel v - rel uAB) := by
      have h1 : dot t.1 v < dot t.2.1 v ↔ 0 < dot (subPt t.2.1 t.1) v := by
        rw [dot_sub_left]; constructor <;> intro h <;> linarith
      rw [h1, hdot_AB v, hsin_AB hv]
      exact ⟨fun h => pos_of_mul_pos_left h hnorm_AB.le, fun h => mul_pos h hnorm_AB⟩
    have hCB_iff : dot t.2.2 v < dot t.2.1 v ↔ Real.sin (rel v - rel uBC) < 0 := by
      have h1 : dot t.2.2 v < dot t.2.1 v ↔ dot (subPt t.2.2 t.2.1) v < 0 := by
        rw [dot_sub_left]; constructor <;> intro h <;> linarith
      rw [h1, hdot_BC v, hsin_BC hv]
      exact ⟨fun h => neg_of_mul_neg_left h hnorm_BC.le, fun h => mul_neg_of_neg_of_pos h hnorm_BC⟩
    rw [hAB_iff, hCB_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have hsub1 : rel v - rel uAB ∈ Set.Ioo 0 Real.pi := by
        constructor
        · by_contra hle; push Not at hle
          have hle0 : Real.sin (rel v - rel uAB) ≤ 0 := by
            have := Real.sin_nonneg_of_nonneg_of_le_pi (x := rel uAB - rel v) (by linarith) (by linarith [hv_mem.1, hrel_AB_Ioo.2])
            have hneg : Real.sin (rel v - rel uAB) = -Real.sin (rel uAB - rel v) := by rw [← Real.sin_neg, neg_sub]
            linarith
          linarith
        · by_contra hge; push Not at hge
          have hle0 : Real.sin (rel v - rel uAB) ≤ 0 := by
            have := Real.sin_nonneg_of_nonneg_of_le_pi (x := (rel v - rel uAB) - Real.pi) (by linarith) (by linarith [hv_mem.2, hrel_AB_Ioo.1])
            rw [Real.sin_sub_pi] at this; linarith
          linarith
      have hlt2 : rel v < rel uBC := by
        by_contra hge; push Not at hge
        have hge0 : 0 ≤ Real.sin (rel v - rel uBC) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hsub1.2, hdiff_Ioo.1])
        linarith
      exact ⟨by linarith [hsub1.1], hlt2⟩
    · intro hmem
      refine ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith [hmem.1]) (by linarith [hmem.2, hdiff_Ioo.2]), ?_⟩
      have hpos : 0 < Real.sin (rel uBC - rel v) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hmem.2]) (by linarith [hmem.1, hdiff_Ioo.2])
      have hneg : Real.sin (rel v - rel uBC) = -Real.sin (rel uBC - rel v) := by
        rw [← Real.sin_neg, neg_sub]
      linarith
  · intro v hv
    have hv_mem := (hrel_prop v hv).1
    have hAC_iff : dot t.1 v < dot t.2.2 v ↔ Real.sin (rel v) < 0 := by
      have h1 : dot t.1 v < dot t.2.2 v ↔ dot (subPt t.1 t.2.2) v < 0 := by
        rw [dot_sub_left]; constructor <;> intro h <;> linarith
      rw [h1, hdot_CA v, hsin_CA hv]
      exact ⟨fun h => neg_of_mul_neg_left h hnorm_CA.le, fun h => mul_neg_of_neg_of_pos h hnorm_CA⟩
    have hBC_iff : dot t.2.1 v < dot t.2.2 v ↔ 0 < Real.sin (rel v - rel uBC) := by
      have h1 : dot t.2.1 v < dot t.2.2 v ↔ 0 < dot (subPt t.2.2 t.2.1) v := by
        rw [dot_sub_left]; constructor <;> intro h <;> linarith
      rw [h1, hdot_BC v, hsin_BC hv]
      exact ⟨fun h => pos_of_mul_pos_left h hnorm_BC.le, fun h => mul_pos h hnorm_BC⟩
    rw [hAC_iff, hBC_iff, sin_neg_iff_mem_Ioo hv_mem]
    constructor
    · rintro ⟨hAC, hBC⟩
      rw [sin_sub_pos_of_Ioo_pi_two_pi hAC hrel_BC_Ioo] at hBC
      exact ⟨hBC, hAC.2⟩
    · intro hmem
      have hAC : rel v ∈ Set.Ioo Real.pi (2 * Real.pi) := ⟨lt_trans hrel_BC_Ioo.1 hmem.1, hmem.2⟩
      exact ⟨hAC, (sin_sub_pos_of_Ioo_pi_two_pi hAC hrel_BC_Ioo).mpr hmem.1⟩

lemma alternates_imp_best_and_unique {t : Triangle} (ht : posOrient t)
    {e : Ellipse} (he : positive e) (halt : alternates t e) :
    best t e ∧ ∀ f : Ellipse, positive f → ∀ r : ℝ, within t f r → r ≤ (halt.choose) → f = e := by
  have hspec := halt.choose_spec
  set d := halt.choose
  rcases hspec with ⟨hd, hw, ⟨⟨uAB', huAB'_unit, hAB'_eq, hC'_lt, hAB'_err⟩, ⟨vA, hvA_unit, hBA_lt, hCA_lt, hvA_err⟩⟩,
    ⟨⟨uBC', huBC'_unit, hBC'_eq, hA'_lt, hBC'_err⟩, ⟨vB, hvB_unit, hCB_lt, hAB_lt, hvB_err⟩⟩,
    ⟨⟨uCA', huCA'_unit, hCA'_eq, hB'_lt, hCA'_err⟩, ⟨vC, hvC_unit, hAC_lt, hBC_lt, hvC_err⟩⟩⟩
  have hcr_BC : 0 < cross (subPt t.2.2 t.2.1) (subPt t.1 t.2.1) := by
    have : cross (subPt t.2.2 t.2.1) (subPt t.1 t.2.1) = cross (subPt t.2.1 t.1) (subPt t.2.2 t.1) := by
      simp [cross, subPt]; ring
    have ht' : 0 < cross (subPt t.2.1 t.1) (subPt t.2.2 t.1) := ht
    linarith [ht']
  have hcr_CA : 0 < cross (subPt t.1 t.2.2) (subPt t.2.1 t.2.2) := by
    have : cross (subPt t.1 t.2.2) (subPt t.2.1 t.2.2) = cross (subPt t.2.1 t.1) (subPt t.2.2 t.1) := by
      simp [cross, subPt]; ring
    have ht' : 0 < cross (subPt t.2.1 t.1) (subPt t.2.2 t.1) := ht
    linarith [ht']
  obtain ⟨_, _, _, huAB_uniq, _⟩ := edge_normal_exists_and_unique t.1 t.2.1 t.2.2 ht
  obtain ⟨_, _, _, huBC_uniq, _⟩ := edge_normal_exists_and_unique t.2.1 t.2.2 t.1 hcr_BC
  obtain ⟨_, _, _, huCA_uniq, _⟩ := edge_normal_exists_and_unique t.2.2 t.1 t.2.1 hcr_CA
  have huAB_eq := huAB_uniq uAB' huAB'_unit hAB'_eq hC'_lt
  have huBC_eq := huBC_uniq uBC' huBC'_unit hBC'_eq hA'_lt
  have huCA_eq := huCA_uniq uCA' huCA'_unit hCA'_eq hB'_lt
  obtain ⟨hrel_uCA, hrel_AB, hrel_BC, _, hrel_prop, hVA, hVB, hVC⟩ := triangle_relAngles ht
  set uAB := smulPt (1 / normPt (subPt t.2.1 t.1)) (t.2.1.2 - t.1.2, -(t.2.1.1 - t.1.1))
  set uBC := smulPt (1 / normPt (subPt t.2.2 t.2.1)) (t.2.2.2 - t.2.1.2, -(t.2.2.1 - t.2.1.1))
  set uCA := smulPt (1 / normPt (subPt t.1 t.2.2)) (t.1.2 - t.2.2.2, -(t.1.1 - t.2.2.1))
  set θ0 := angleOf uCA
  set rel : Point → ℝ := fun u => let a := angleOf u - θ0; if 0 ≤ a then a else a + 2 * Real.pi
  have hvA_rel : rel vA ∈ Set.Ioo 0 (rel uAB) := (hVA vA hvA_unit).mp ⟨hBA_lt, hCA_lt⟩
  have hvB_rel : rel vB ∈ Set.Ioo (rel uAB) (rel uBC) := (hVB vB hvB_unit).mp ⟨hAB_lt, hCB_lt⟩
  have hvC_rel : rel vC ∈ Set.Ioo (rel uBC) (2 * Real.pi) := (hVC vC hvC_unit).mp ⟨hAC_lt, hBC_lt⟩
  have huniq : ∀ f : Ellipse, positive f → ∀ r : ℝ, within t f r → r ≤ d → f = e := by
    intro f hf r hrw hrd
    by_contra hne
    obtain ⟨u0, hu0, hPu0⟩ := diffHomog4_ne_zero he hf hne
    let Δ : ℝ → ℝ := fun θ => hE f (uAngle θ) - hE e (uAngle θ)
    let M : ℝ → ℝ := fun θ =>
      (Real.sqrt (quad e (uAngle θ)) + Real.sqrt (quad f (uAngle θ))) ^ 2 -
        (dot (subPt f.1 e.1) (uAngle θ)) ^ 2
    have hΔC : ContDiff ℝ 4 Δ := ((contDiff_hE_uAngle hf).sub (contDiff_hE_uAngle he)).of_le le_top
    have hMC : ContDiff ℝ 4 M := by
      have hqe : ContDiff ℝ ⊤ (fun θ => Real.sqrt (quad e (uAngle θ))) :=
        (by unfold quad uAngle; fun_prop : ContDiff ℝ ⊤ _).sqrt
          fun θ => (quad_pos_of_unit he (unitVec_uAngle θ)).ne'
      have hqf : ContDiff ℝ ⊤ (fun θ => Real.sqrt (quad f (uAngle θ))) :=
        (by unfold quad uAngle; fun_prop : ContDiff ℝ ⊤ _).sqrt
          fun θ => (quad_pos_of_unit hf (unitVec_uAngle θ)).ne'
      have hdot : ContDiff ℝ ⊤ (fun θ => dot (subPt f.1 e.1) (uAngle θ)) := by
        unfold dot uAngle; fun_prop
      exact (((hqe.add hqf).pow 2).sub (hdot.pow 2)).of_le le_top
    have hper : ∀ θ, Δ (θ + 2 * Real.pi) = Δ θ := fun θ => by
      simp [Δ, uAngle_add_two_pi]
    have hP_eq : ∀ θ, (diffHomog4 e f).eval (uAngle θ) = M θ * Δ θ * Δ (θ + Real.pi) :=
      fun θ => diffHomog4_factor e f he hf θ
    let θs : Fin 6 → ℝ := ![θ0 + rel uCA, θ0 + rel vA, θ0 + rel uAB, θ0 + rel vB, θ0 + rel uBC, θ0 + rel vC]
    have hθ_inc : ∀ i : Fin 5, θs i.castSucc < θs i.succ := by
      intro i
      fin_cases i <;> simp [θs, hrel_uCA] <;> linarith [hvA_rel.1, hvA_rel.2, hvB_rel.1, hvB_rel.2, hvC_rel.1]
    have hθ_wrap : θs 5 < θs 0 + 2 * Real.pi := by
      simp [θs, hrel_uCA]; linarith [hvC_rel.2]
    have hΔ_err : ∀ u, unitVec u → Δ (θ0 + rel u) = error t f u - error t e u := by
      intro u hu
      dsimp [Δ]
      rw [(hrel_prop u hu).2, error_eq, error_eq]
      ring
    have hsign : ∀ i : Fin 6, (-1 : ℝ) ^ (i : ℕ) * Δ (θs i) ≤ 0 := by
      intro i
      fin_cases i
      · change (-1 : ℝ) ^ 0 * Δ (θ0 + rel uCA) ≤ 0
        norm_num only
        rw [hΔ_err uCA (by rw [← huCA_eq]; exact huCA'_unit), ← huCA_eq, hCA'_err]
        have hf_bd := (abs_le.mp (hrw.2 uCA' huCA'_unit)).2
        linarith
      · change (-1 : ℝ) ^ 1 * Δ (θ0 + rel vA) ≤ 0
        norm_num only
        rw [hΔ_err vA hvA_unit, hvA_err]
        have hf_bd := (abs_le.mp (hrw.2 vA hvA_unit)).1
        linarith
      · change (-1 : ℝ) ^ 2 * Δ (θ0 + rel uAB) ≤ 0
        norm_num only
        rw [hΔ_err uAB (by rw [← huAB_eq]; exact huAB'_unit), ← huAB_eq, hAB'_err]
        have hf_bd := (abs_le.mp (hrw.2 uAB' huAB'_unit)).2
        linarith
      · change (-1 : ℝ) ^ 3 * Δ (θ0 + rel vB) ≤ 0
        norm_num only
        rw [hΔ_err vB hvB_unit, hvB_err]
        have hf_bd := (abs_le.mp (hrw.2 vB hvB_unit)).1
        linarith
      · change (-1 : ℝ) ^ 4 * Δ (θ0 + rel uBC) ≤ 0
        norm_num only
        rw [hΔ_err uBC (by rw [← huBC_eq]; exact huBC'_unit), ← huBC_eq, hBC'_err]
        have hf_bd := (abs_le.mp (hrw.2 uBC' huBC'_unit)).2
        linarith
      · change (-1 : ℝ) ^ 5 * Δ (θ0 + rel vC) ≤ 0
        norm_num only
        rw [hΔ_err vC hvC_unit, hvC_err]
        have hf_bd := (abs_le.mp (hrw.2 vC hvC_unit)).1
        linarith
    exact six_alternating_contradiction hu0 hPu0 hΔC hMC hper hP_eq θs hθ_inc hθ_wrap hsign
  refine ⟨⟨he, d, hw, ?_⟩, huniq⟩
  intro f hf r hrw
  by_contra hlt; push Not at hlt
  have hfeq : f = e := huniq f hf r hrw hlt.le
  have hle : |error t f uCA'| ≤ r := hrw.2 uCA' huCA'_unit
  rw [hfeq, hCA'_err, abs_of_pos hd] at hle
  linarith

-- Section 3: Existence and non-degeneracy of a best ellipse

noncomputable def maxErr (t : Triangle) (e : Ellipse) : ℝ :=
  sSup ((fun u => |error t e u|) '' { u : Point | unitVec u })

lemma isCompact_unitCircle : IsCompact { u : Point | unitVec u } := by
  have hsub : { u : Point | unitVec u } ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    intro u hu
    have h1 : u.1 ^ 2 + u.2 ^ 2 = 1 := by simpa [unitVec, dot, sq] using hu
    have hx : u.1 ^ 2 ≤ 1 := by linarith [sq_nonneg u.2]
    have hy : u.2 ^ 2 ≤ 1 := by linarith [sq_nonneg u.1]
    exact ⟨abs_le.mp (sq_le_one_iff_abs_le_one u.1 |>.mp hx),
      abs_le.mp (sq_le_one_iff_abs_le_one u.2 |>.mp hy)⟩
  have hclosed : IsClosed { u : Point | unitVec u } :=
    isClosed_eq (by change Continuous (fun u : Point => u.1 * u.1 + u.2 * u.2); fun_prop) continuous_const
  exact IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc) hclosed hsub

lemma unitCircle_nonempty : ({ u : Point | unitVec u } : Set Point).Nonempty :=
  ⟨(1, 0), by simp [unitVec, dot]⟩

lemma continuous_error_on_pair (t : Triangle) :
    Continuous (fun p : Ellipse × Point => error t p.1 p.2) := by
  unfold error dot
  fun_prop

lemma exists_maxErr (t : Triangle) (e : Ellipse) :
    ∃ u : Point, unitVec u ∧ |error t e u| = maxErr t e := by
  have hcont : ContinuousOn (fun u => |error t e u|) { u : Point | unitVec u } :=
    ((continuous_error_on_pair t).comp (continuous_const.prodMk continuous_id)).abs.continuousOn
  obtain ⟨u, hu, hmax⟩ := isCompact_unitCircle.exists_isMaxOn unitCircle_nonempty hcont
  refine ⟨u, hu, ?_⟩
  apply le_antisymm
  · refine le_csSup ?_ ⟨u, hu, rfl⟩
    exact (isCompact_unitCircle.image_of_continuousOn hcont).bddAbove
  · refine csSup_le (Set.Nonempty.image _ unitCircle_nonempty) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hmax hv

lemma maxErr_nonneg (t : Triangle) (e : Ellipse) : 0 ≤ maxErr t e := by
  obtain ⟨u, _, hu⟩ := exists_maxErr t e
  rw [← hu]; exact abs_nonneg _

lemma within_iff_maxErr_le (t : Triangle) (e : Ellipse) (d : ℝ) :
    within t e d ↔ maxErr t e ≤ d := by
  constructor
  · intro ⟨_, h⟩
    obtain ⟨u, hu, hmax⟩ := exists_maxErr t e
    rw [← hmax]; exact h u hu
  · intro h
    refine ⟨le_trans (maxErr_nonneg t e) h, fun u hu => ?_⟩
    have hle : |error t e u| ≤ maxErr t e := by
      refine le_csSup ?_ ⟨u, hu, rfl⟩
      have hcont : ContinuousOn (fun u => |error t e u|) { u : Point | unitVec u } :=
        ((continuous_error_on_pair t).comp (continuous_const.prodMk continuous_id)).abs.continuousOn
      exact (isCompact_unitCircle.image_of_continuousOn hcont).bddAbove
    linarith

lemma semipos_bound_box {t : Triangle} {e : Ellipse} (he : semipos e) {M : ℝ} (hM : maxErr t e ≤ M) :
    let R := max (normPt t.1) (max (normPt t.2.1) (normPt t.2.2)) + M
    normPt e.1 ≤ R ∧ e.2.1 ≤ R ^ 2 ∧ e.2.2.2 ≤ R ^ 2 ∧ |e.2.2.1| ≤ R ^ 2 := by
  intro R
  have hw := (within_iff_maxErr_le t e M).mpr hM
  have hT_bd : ∀ u, unitVec u → |hT t u| ≤ max (normPt t.1) (max (normPt t.2.1) (normPt t.2.2)) := by
    intro u hu
    have hu' : dot u u = 1 := hu
    have hnu : normPt u = 1 := by simp [normPt, normSq, hu']
    have h1 : |dot t.1 u| ≤ normPt t.1 := by simpa [hnu] using abs_dot_le_normPt_mul t.1 u
    have h2 : |dot t.2.1 u| ≤ normPt t.2.1 := by simpa [hnu] using abs_dot_le_normPt_mul t.2.1 u
    have h3 : |dot t.2.2 u| ≤ normPt t.2.2 := by simpa [hnu] using abs_dot_le_normPt_mul t.2.2 u
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1l := (abs_le.mp h1).1
      have : -max (normPt t.1) (max (normPt t.2.1) (normPt t.2.2)) ≤ dot t.1 u := by
        linarith [le_max_left (normPt t.1) (max (normPt t.2.1) (normPt t.2.2))]
      exact le_trans this (le_max_left _ _)
    · simp only [hT, max_le_iff]
      exact ⟨le_trans (abs_le.mp h1).2 (le_max_left _ _),
        le_trans (abs_le.mp h2).2 (le_trans (le_max_left _ _) (le_max_right _ _)),
        le_trans (abs_le.mp h3).2 (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  have hE_bd : ∀ u, unitVec u → |hE e u| ≤ R := by
    intro u hu
    have h1 := abs_le.mp (hw.2 u hu)
    have h2 := abs_le.mp (hT_bd u hu)
    rw [error_eq] at h1
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hR_nonneg : 0 ≤ R := le_trans (abs_nonneg _) (hE_bd (1, 0) (by simp [unitVec, dot]))
  have hc_bd : normPt e.1 ≤ R := by
    by_cases hc0 : e.1 = (0, 0)
    · simp [hc0, normPt, normSq, dot]; exact hR_nonneg
    · let u := smulPt (1 / normPt e.1) e.1
      have hu : unitVec u := unitVec_normalize hc0
      have h1 := (abs_le.mp (hE_bd u hu)).2
      have h2 := (abs_le.mp (hE_bd (negPt u) (unitVec_neg hu))).1
      have hsub := hE_sub_hE_neg e u
      have hnorm : 0 < normPt e.1 := (normPt_pos_iff e.1).mpr hc0
      have hdot : dot e.1 u = normPt e.1 := by
        simp only [u, dot, smulPt, normPt]
        have hsqrt_ne : Real.sqrt (normSq e.1) ≠ 0 := by simpa [normPt] using hnorm.ne'
        field_simp [hsqrt_ne]
        rw [Real.sq_sqrt (normSq_nonneg e.1)]; simp [normSq, dot]; ring
      linarith
  have ha_bd : e.2.1 ≤ R ^ 2 := by
    have h1 := (abs_le.mp (hE_bd (1, 0) (by simp [unitVec, dot]))).2
    have h2 := (abs_le.mp (hE_bd (negPt (1, 0)) (unitVec_neg (by simp [unitVec, dot])))).2
    have hadd := hE_neg_add_hE e (1, 0)
    have hsq : Real.sqrt (quad e (1, 0)) ≤ R := by linarith
    have hq : quad e (1, 0) = e.2.1 := by simp [quad]
    rw [hq] at hsq
    calc e.2.1 = Real.sqrt e.2.1 ^ 2 := (Real.sq_sqrt he.1).symm
      _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
  have hc2_bd : e.2.2.2 ≤ R ^ 2 := by
    have h1 := (abs_le.mp (hE_bd (0, 1) (by simp [unitVec, dot]))).2
    have h2 := (abs_le.mp (hE_bd (negPt (0, 1)) (unitVec_neg (by simp [unitVec, dot])))).2
    have hadd := hE_neg_add_hE e (0, 1)
    have hsq : Real.sqrt (quad e (0, 1)) ≤ R := by linarith
    have hq : quad e (0, 1) = e.2.2.2 := by simp [quad]
    rw [hq] at hsq
    calc e.2.2.2 = Real.sqrt e.2.2.2 ^ 2 := (Real.sq_sqrt he.2.1).symm
      _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
  have hb_bd : |e.2.2.1| ≤ R ^ 2 := by
    have hsq : e.2.2.1 ^ 2 ≤ (R ^ 2) ^ 2 := by
      calc e.2.2.1 ^ 2 ≤ e.2.1 * e.2.2.2 := he.2.2
        _ ≤ R ^ 2 * R ^ 2 := mul_le_mul ha_bd hc2_bd he.2.1 (sq_nonneg R)
        _ = (R ^ 2) ^ 2 := by ring
    exact (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (sq_nonneg R))
  exact ⟨hc_bd, ha_bd, hc2_bd, hb_bd⟩

lemma exists_semipos_min (t : Triangle) :
    ∃ e : Ellipse, semipos e ∧ ∀ f : Ellipse, semipos f → maxErr t e ≤ maxErr t f := by
  let e0 : Ellipse := ((0, 0), 1, 0, 1)
  have he0 : semipos e0 := by simp [semipos, e0]
  let M0 := maxErr t e0
  let R := max (normPt t.1) (max (normPt t.2.1) (normPt t.2.2)) + M0
  let K : Set Ellipse := { e | normPt e.1 ≤ R ∧ semipos e ∧ e.2.1 ≤ R ^ 2 ∧ e.2.2.2 ≤ R ^ 2 ∧ |e.2.2.1| ≤ R ^ 2 }
  have he0_K : e0 ∈ K := by
    have hbox := semipos_bound_box he0 (le_refl M0)
    exact ⟨hbox.1, he0, hbox.2.1, hbox.2.2.1, hbox.2.2.2⟩
  have hK_compact : IsCompact K := by
    let B : Set Ellipse :=
      (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) ×ˢ
      (Set.Icc 0 (R ^ 2) ×ˢ (Set.Icc (-(R ^ 2)) (R ^ 2) ×ˢ Set.Icc 0 (R ^ 2)))
    have hB_compact : IsCompact B :=
      (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    have hK_sub : K ⊆ B := by
      intro e he
      have h1 : |e.1.1| ≤ R := by
        have hsq : e.1.1 ^ 2 ≤ R ^ 2 := by
          have : e.1.1 ^ 2 ≤ normPt e.1 ^ 2 := by rw [normPt_sq]; simp [normSq, dot]; linarith [sq_nonneg e.1.2]
          exact le_trans this (pow_le_pow_left₀ (normPt_nonneg _) he.1 2)
        have hR : 0 ≤ R := le_trans (normPt_nonneg _) he.1
        exact (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg hR)
      have h2 : |e.1.2| ≤ R := by
        have hsq : e.1.2 ^ 2 ≤ R ^ 2 := by
          have : e.1.2 ^ 2 ≤ normPt e.1 ^ 2 := by rw [normPt_sq]; simp [normSq, dot]; linarith [sq_nonneg e.1.1]
          exact le_trans this (pow_le_pow_left₀ (normPt_nonneg _) he.1 2)
        have hR : 0 ≤ R := le_trans (normPt_nonneg _) he.1
        exact (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg hR)
      exact ⟨⟨abs_le.mp h1, abs_le.mp h2⟩,
        ⟨⟨he.2.1.1, he.2.2.1⟩, abs_le.mp he.2.2.2.2, ⟨he.2.1.2.1, he.2.2.2.1⟩⟩⟩
    have hK_closed : IsClosed K := by
      have c1 : IsClosed { e : Ellipse | normPt e.1 ≤ R } :=
        isClosed_le (by unfold normPt normSq dot; fun_prop) continuous_const
      have c2 : IsClosed { e : Ellipse | semipos e } := by
        have h1 : IsClosed { e : Ellipse | (0 : ℝ) ≤ e.2.1 } :=
          isClosed_le continuous_const (by fun_prop)
        have h2 : IsClosed { e : Ellipse | (0 : ℝ) ≤ e.2.2.2 } :=
          isClosed_le continuous_const (by fun_prop)
        have h3 : IsClosed { e : Ellipse | e.2.2.1 ^ 2 ≤ e.2.1 * e.2.2.2 } :=
          isClosed_le (by fun_prop) (by fun_prop)
        exact h1.inter (h2.inter h3)
      have c3 : IsClosed { e : Ellipse | e.2.1 ≤ R ^ 2 } := isClosed_le (by fun_prop) continuous_const
      have c4 : IsClosed { e : Ellipse | e.2.2.2 ≤ R ^ 2 } := isClosed_le (by fun_prop) continuous_const
      have c5 : IsClosed { e : Ellipse | |e.2.2.1| ≤ R ^ 2 } :=
        isClosed_le (by fun_prop) continuous_const
      exact c1.inter (c2.inter (c3.inter (c4.inter c5)))
    exact IsCompact.of_isClosed_subset hB_compact hK_closed hK_sub
  have hmaxErr_cont : ContinuousOn (maxErr t) K := by
    rw [Metric.continuousOn_iff]
    intro e heK ε hε
    have hcont_pair : ContinuousOn (fun p : Ellipse × Point => |error t p.1 p.2|)
        (K ×ˢ { u : Point | unitVec u }) :=
      ((continuous_error_on_pair t).abs).continuousOn
    have hunif := (hK_compact.prod isCompact_unitCircle).uniformContinuousOn_of_continuous hcont_pair
    obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun f hfK hfe => ?_⟩
    have hdiff : ∀ u, unitVec u → |(|error t f u| - |error t e u|)| < ε / 2 := by
      intro u hu
      have hd_pair : dist (f, u) (e, u) < δ := by
        rw [Prod.dist_eq, dist_self]
        exact max_lt hfe hδ
      exact by simpa [Real.dist_eq] using hdist (f, u) ⟨hfK, hu⟩ (e, u) ⟨heK, hu⟩ hd_pair
    obtain ⟨uf, huf, hmaxf⟩ := exists_maxErr t f
    obtain ⟨ue, hue, hmaxe⟩ := exists_maxErr t e
    have hle1 : maxErr t f - maxErr t e < ε := by
      have hf_le : |error t f uf| ≤ |error t e uf| + ε / 2 := by
        linarith [(abs_lt.mp (hdiff uf huf)).2]
      have he_ge : |error t e uf| ≤ maxErr t e := by
        have := (within_iff_maxErr_le t e (maxErr t e)).mpr (le_refl _)
        exact this.2 uf huf
      linarith [hmaxf]
    have hle2 : maxErr t e - maxErr t f < ε := by
      have he_le : |error t e ue| ≤ |error t f ue| + ε / 2 := by
        linarith [(abs_lt.mp (hdiff ue hue)).1]
      have hf_ge : |error t f ue| ≤ maxErr t f := by
        have := (within_iff_maxErr_le t f (maxErr t f)).mpr (le_refl _)
        exact this.2 ue hue
      linarith [hmaxe]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, hle1⟩
  obtain ⟨e_star, he_star_K, he_star_min⟩ :=
    hK_compact.exists_isMinOn ⟨e0, he0_K⟩ hmaxErr_cont
  refine ⟨e_star, he_star_K.2.1, fun f hf => ?_⟩
  by_cases hfM : maxErr t f ≤ M0
  · have hbox := semipos_bound_box hf hfM
    exact he_star_min ⟨hbox.1, hf, hbox.2.1, hbox.2.2.1, hbox.2.2.2⟩
  · push Not at hfM
    have he_le : maxErr t e_star ≤ M0 := he_star_min he0_K
    linarith

lemma exists_open_vertex_dir {t : Triangle} (ht : triangle t) :
    ∃ u0 : Point, unitVec u0 ∧ dot t.2.1 u0 < dot t.1 u0 ∧ dot t.2.2 u0 < dot t.1 u0 := by
  have hcr_ne : cross (subPt t.2.1 t.1) (subPt t.2.2 t.1) ≠ 0 := by
    intro h; apply ht
    have : (t.2.1.1 - t.1.1) * (t.2.2.2 - t.1.2) - (t.2.2.1 - t.1.1) * (t.2.1.2 - t.1.2) =
        cross (subPt t.2.1 t.1) (subPt t.2.2 t.1) := by simp [cross, subPt]; ring
    linarith
  have hhelper : ∀ (a b c : Point), 0 < cross (subPt b a) (subPt c a) →
      ∃ u0 : Point, unitVec u0 ∧ dot b u0 < dot a u0 ∧ dot c u0 < dot a u0 := by
    intro a b c hcr
    have hba_ne : subPt b a ≠ (0, 0) := fun h => by simp [h, cross] at hcr
    have hca_ne : subPt c a ≠ (0, 0) := fun h => by simp [h, cross] at hcr
    have hnba : 0 < normPt (subPt b a) := (normPt_pos_iff _).mpr hba_ne
    have hnca : 0 < normPt (subPt c a) := (normPt_pos_iff _).mpr hca_ne
    let e1 := smulPt (1 / normPt (subPt b a)) (subPt b a)
    let e2 := smulPt (1 / normPt (subPt c a)) (subPt c a)
    have he1 : unitVec e1 := unitVec_normalize hba_ne
    have he2 : unitVec e2 := unitVec_normalize hca_ne
    have hsum_ne : addPt e1 e2 ≠ (0, 0) := by
      intro hs0
      have hx : e2.1 = -e1.1 := by
        have h := congrArg Prod.fst hs0; simp [addPt] at h; linarith
      have hy : e2.2 = -e1.2 := by
        have h := congrArg Prod.snd hs0; simp [addPt] at h; linarith
      have hcr_e : cross e1 e2 = 0 := by simp [cross, hx, hy]; ring
      have hcr_eq : cross (subPt b a) (subPt c a) =
          normPt (subPt b a) * normPt (subPt c a) * cross e1 e2 := by
        simp only [e1, e2, cross, smulPt]
        field_simp [hnba.ne', hnca.ne']
      rw [hcr_e, mul_zero] at hcr_eq
      linarith
    have hdot_pos : 0 < 1 + dot e1 e2 := by
      have hns : 0 < normSq (addPt e1 e2) :=
        lt_of_le_of_ne (normSq_nonneg _) (Ne.symm ((normSq_eq_zero_iff _).not.mpr hsum_ne))
      have h1 : e1.1 * e1.1 + e1.2 * e1.2 = 1 := he1
      have h2 : e2.1 * e2.1 + e2.2 * e2.2 = 1 := he2
      have hexp : normSq (addPt e1 e2) = 2 * (1 + dot e1 e2) := by
        simp only [normSq, dot, addPt]
        linarith
      dsimp [dot] at hexp ⊢; linarith
    let v := negPt (addPt e1 e2)
    have hv_ne : v ≠ (0, 0) := fun h => hsum_ne (by
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      simp [v, negPt] at h1 h2; ext <;> linarith)
    have hnv : 0 < normPt v := (normPt_pos_iff v).mpr hv_ne
    let u0 := smulPt (1 / normPt v) v
    have hu0 : unitVec u0 := unitVec_normalize hv_ne
    have hv1 : dot e1 v < 0 := by
      have h1 : e1.1 * e1.1 + e1.2 * e1.2 = 1 := he1
      have : dot e1 v = -(1 + dot e1 e2) := by simp [v, negPt, addPt, dot]; linarith
      linarith
    have hv2 : dot e2 v < 0 := by
      have h2 : e2.1 * e2.1 + e2.2 * e2.2 = 1 := he2
      have : dot e2 v = -(1 + dot e1 e2) := by simp [v, negPt, addPt, dot]; linarith
      linarith
    have hb_lt : dot b u0 < dot a u0 := by
      have h1 : dot (subPt b a) u0 = (normPt (subPt b a) / normPt v) * dot e1 v := by
        have hnba' : normPt (b.1 - a.1, b.2 - a.2) ≠ 0 := hnba.ne'
        simp only [u0, e1, dot, smulPt, subPt]
        field_simp [hnba', hnv.ne']
      have hneg : dot (subPt b a) u0 < 0 := by
        rw [h1]
        exact mul_neg_of_pos_of_neg (div_pos hnba hnv) hv1
      rw [dot_sub_left] at hneg; linarith
    have hc_lt : dot c u0 < dot a u0 := by
      have h1 : dot (subPt c a) u0 = (normPt (subPt c a) / normPt v) * dot e2 v := by
        have hnca' : normPt (c.1 - a.1, c.2 - a.2) ≠ 0 := hnca.ne'
        simp only [u0, e2, dot, smulPt, subPt]
        field_simp [hnca', hnv.ne']
      have hneg : dot (subPt c a) u0 < 0 := by
        rw [h1]
        exact mul_neg_of_pos_of_neg (div_pos hnca hnv) hv2
      rw [dot_sub_left] at hneg; linarith
    exact ⟨u0, hu0, hb_lt, hc_lt⟩
  rcases lt_or_gt_of_ne hcr_ne with hneg | hpos
  · have hcr' : 0 < cross (subPt t.2.2 t.1) (subPt t.2.1 t.1) := by
      simp only [cross, subPt] at hneg ⊢; linarith
    obtain ⟨u0, hu0, h1, h2⟩ := hhelper t.1 t.2.2 t.2.1 hcr'
    exact ⟨u0, hu0, h2, h1⟩
  · exact hhelper t.1 t.2.1 t.2.2 hpos

lemma maxErr_pos_of_semipos {t : Triangle} (ht : triangle t) {e : Ellipse} (he : semipos e) :
    0 < maxErr t e := by
  refine lt_of_le_of_ne (maxErr_nonneg t e) ?_
  intro h0
  have hw := (within_iff_maxErr_le t e 0).mpr h0.symm.le
  have herr0 : ∀ u, unitVec u → error t e u = 0 :=
    fun u hu => abs_eq_zero.mp (le_antisymm (hw.2 u hu) (abs_nonneg _))
  by_cases hpos : positive e
  · obtain ⟨u0, hu0, hBA, hCA⟩ := exists_open_vertex_dir ht
    let w0 : Point := (-u0.2, u0.1)
    have hw0 : unitVec w0 := by
      unfold unitVec dot; dsimp [w0]; unfold unitVec dot at hu0; linarith
    have hnorm_u : ∀ s : ℝ, normPt (addPt u0 (smulPt s w0)) = Real.sqrt (1 + s ^ 2) := by
      intro s
      simp only [normPt, normSq, addPt, smulPt, w0, dot]
      have h1 : u0.1 * u0.1 + u0.2 * u0.2 = 1 := hu0
      congr 1; nlinarith
    have hquad_cone : ∀ s : ℝ, |s| < min ((dot t.1 u0 - dot t.2.1 u0) / (|dot t.2.1 w0 - dot t.1 w0| + 1))
        ((dot t.1 u0 - dot t.2.2 u0) / (|dot t.2.2 w0 - dot t.1 w0| + 1)) →
        quad e (addPt u0 (smulPt s w0)) = (dot (subPt t.1 e.1) (addPt u0 (smulPt s w0))) ^ 2 := by
      intro s hs
      have hlt1 := lt_of_lt_of_le hs (min_le_left _ _)
      have hlt2 := lt_of_lt_of_le hs (min_le_right _ _)
      have hd1 : 0 < |dot t.2.1 w0 - dot t.1 w0| + 1 := by positivity
      have hd2 : 0 < |dot t.2.2 w0 - dot t.1 w0| + 1 := by positivity
      have hs1 : |s * (dot t.2.1 w0 - dot t.1 w0)| < dot t.1 u0 - dot t.2.1 u0 := by
        rw [abs_mul]
        calc |s| * |dot t.2.1 w0 - dot t.1 w0| ≤ |s| * (|dot t.2.1 w0 - dot t.1 w0| + 1) := by
              nlinarith [abs_nonneg s]
          _ < dot t.1 u0 - dot t.2.1 u0 := (lt_div_iff₀ hd1).mp hlt1
      have hs2 : |s * (dot t.2.2 w0 - dot t.1 w0)| < dot t.1 u0 - dot t.2.2 u0 := by
        rw [abs_mul]
        calc |s| * |dot t.2.2 w0 - dot t.1 w0| ≤ |s| * (|dot t.2.2 w0 - dot t.1 w0| + 1) := by
              nlinarith [abs_nonneg s]
          _ < dot t.1 u0 - dot t.2.2 u0 := (lt_div_iff₀ hd2).mp hlt2
      let v := addPt u0 (smulPt s w0)
      have hv_ne : v ≠ (0, 0) := by
        intro h
        have := hnorm_u s
        dsimp [v] at h
        rw [h] at this
        have hpos_r : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
        simp [normPt, normSq, dot] at this; linarith
      let n := normPt v
      have hn_pos : 0 < n := (normPt_pos_iff v).mpr hv_ne
      let u := smulPt (1 / n) v
      have hu : unitVec u := unitVec_normalize hv_ne
      have herr := herr0 u hu
      have hBA_v : dot t.2.1 v < dot t.1 v := by
        rw [dot_add_right, dot_add_right, dot_smul_right, dot_smul_right]
        linarith [(abs_lt.mp hs1).2]
      have hCA_v : dot t.2.2 v < dot t.1 v := by
        rw [dot_add_right, dot_add_right, dot_smul_right, dot_smul_right]
        linarith [(abs_lt.mp hs2).2]
      have hT_v : hT t v = dot t.1 v := by
        simp only [hT]
        rw [max_eq_left (max_le hBA_v.le hCA_v.le)]
      have hT_u : hT t u = dot t.1 u := by
        rw [show u = smulPt (1 / n) v from rfl, hT_smul_nonneg t (by positivity), hT_v, dot_smul_right]
      rw [error_eq, hT_u, hE] at herr
      have hsqrt_u : Real.sqrt (quad e u) = dot (subPt t.1 e.1) u := by
        rw [dot_sub_left]; linarith
      have hquad_u : quad e u = (dot (subPt t.1 e.1) u) ^ 2 := by
        rw [← hsqrt_u, Real.sq_sqrt (quad_nonneg_of_semipos he u)]
      have hquad_scale : quad e u = (1 / n) ^ 2 * quad e v := by
        simp only [quad, u, smulPt]; ring
      have hdot_scale : (dot (subPt t.1 e.1) u) ^ 2 = (1 / n) ^ 2 * (dot (subPt t.1 e.1) v) ^ 2 := by
        rw [dot_smul_right]; ring
      rw [hquad_scale, hdot_scale] at hquad_u
      exact mul_left_cancel₀ (pow_ne_zero 2 (one_div_ne_zero hn_pos.ne')) hquad_u
    let bnd := min ((dot t.1 u0 - dot t.2.1 u0) / (|dot t.2.1 w0 - dot t.1 w0| + 1))
        ((dot t.1 u0 - dot t.2.2 u0) / (|dot t.2.2 w0 - dot t.1 w0| + 1))
    have hbnd_pos : 0 < bnd := lt_min (div_pos (by linarith) (by positivity)) (div_pos (by linarith) (by positivity))
    let s1 := bnd / 2
    have h0 := hquad_cone 0 (by rw [abs_zero]; exact hbnd_pos)
    have hp := hquad_cone s1 (by rw [abs_of_pos (half_pos hbnd_pos)]; linarith)
    have hm := hquad_cone (-s1) (by rw [abs_neg, abs_of_pos (half_pos hbnd_pos)]; linarith)
    have hq_exp : ∀ s : ℝ, quad e (addPt u0 (smulPt s w0)) - (dot (subPt t.1 e.1) (addPt u0 (smulPt s w0))) ^ 2 =
        (quad e u0 - (dot (subPt t.1 e.1) u0) ^ 2) +
        2 * s * (bilin e u0 w0 - dot (subPt t.1 e.1) u0 * dot (subPt t.1 e.1) w0) +
        s ^ 2 * (quad e w0 - (dot (subPt t.1 e.1) w0) ^ 2) := by
      intro s; simp [quad, bilin, dot, addPt, smulPt, subPt]; ring
    have h0' : quad e u0 - (dot (subPt t.1 e.1) u0) ^ 2 = 0 := by
      simpa [addPt, smulPt] using sub_eq_zero.mpr h0
    have hp' := hq_exp s1; rw [sub_eq_zero.mpr hp, h0', zero_add] at hp'
    have hm' := hq_exp (-s1); rw [sub_eq_zero.mpr hm, h0', zero_add] at hm'
    have hw_eq : quad e w0 - (dot (subPt t.1 e.1) w0) ^ 2 = 0 := by
      have hsum : 2 * s1 ^ 2 * (quad e w0 - (dot (subPt t.1 e.1) w0) ^ 2) = 0 := by
        linarith
      exact (mul_eq_zero.mp hsum).resolve_left (by positivity)
    have hbilin_eq : bilin e u0 w0 - dot (subPt t.1 e.1) u0 * dot (subPt t.1 e.1) w0 = 0 := by
      rw [hw_eq, mul_zero, add_zero] at hp'
      have hs1_ne : 2 * s1 ≠ 0 := by positivity
      exact (mul_eq_zero.mp hp'.symm).resolve_left hs1_ne
    have hall_u : ∀ v : Point, quad e v = (dot (subPt t.1 e.1) v) ^ 2 := by
      intro v
      let a := dot v u0
      let b := dot v w0
      have hv_eq : v = addPt (smulPt a u0) (smulPt b w0) := by
        have h1 : u0.1 * u0.1 + u0.2 * u0.2 = 1 := hu0
        ext
        · simp only [addPt, smulPt, a, b, dot, w0]
          calc v.1 = v.1 * (u0.1 * u0.1 + u0.2 * u0.2) := by rw [h1, mul_one]
            _ = (v.1 * u0.1 + v.2 * u0.2) * u0.1 + (v.1 * -u0.2 + v.2 * u0.1) * -u0.2 := by ring
        · simp only [addPt, smulPt, a, b, dot, w0]
          calc v.2 = v.2 * (u0.1 * u0.1 + u0.2 * u0.2) := by rw [h1, mul_one]
            _ = (v.1 * u0.1 + v.2 * u0.2) * u0.2 + (v.1 * -u0.2 + v.2 * u0.1) * u0.1 := by ring
      rw [hv_eq]
      have hql : quad e (addPt (smulPt a u0) (smulPt b w0)) =
          a ^ 2 * quad e u0 + 2 * a * b * bilin e u0 w0 + b ^ 2 * quad e w0 := by
        simp [quad, bilin, addPt, smulPt]; ring
      have hdl : (dot (subPt t.1 e.1) (addPt (smulPt a u0) (smulPt b w0))) ^ 2 =
          a ^ 2 * (dot (subPt t.1 e.1) u0) ^ 2 +
          2 * a * b * (dot (subPt t.1 e.1) u0 * dot (subPt t.1 e.1) w0) +
          b ^ 2 * (dot (subPt t.1 e.1) w0) ^ 2 := by
        rw [dot_add_right, dot_smul_right, dot_smul_right]; ring
      rw [hql, hdl]
      linear_combination a ^ 2 * h0' + 2 * a * b * hbilin_eq + b ^ 2 * hw_eq
    let d_vec := subPt t.1 e.1
    by_cases hd0 : d_vec = (0, 0)
    · have h0_q := hall_u (1, 0)
      have : dot d_vec (1, 0) = 0 := by simp [hd0, dot]
      rw [this, zero_pow (by norm_num)] at h0_q
      linarith [quad_pos_of_positive hpos (u := (1, 0)) (fun h => by simp at h)]
    · have hw_ne : (-d_vec.2, d_vec.1) ≠ (0, 0) := by
        intro h; apply hd0; ext <;> linarith [congrArg Prod.fst h, congrArg Prod.snd h]
      have h0_q := hall_u (-d_vec.2, d_vec.1)
      have : dot d_vec (-d_vec.2, d_vec.1) = 0 := by simp [dot]; ring
      rw [this, zero_pow (by norm_num)] at h0_q
      linarith [quad_pos_of_positive hpos hw_ne]
  · -- ¬ positive e ∧ semipos e: find u0 ≠ 0 with quad e u0 = 0
    have hex : ∃ u : Point, u ≠ (0, 0) ∧ quad e u = 0 := by
      rcases he with ⟨ha, hc, hdet⟩
      by_cases ha0 : e.2.1 = 0
      · exact ⟨(1, 0), fun h => by norm_num at h, by simp [quad, ha0]⟩
      · have ha_pos : 0 < e.2.1 := lt_of_le_of_ne ha (Ne.symm ha0)
        have hdet_eq : e.2.2.1 ^ 2 = e.2.1 * e.2.2.2 := by
          by_contra hlt
          exact hpos ⟨ha_pos, lt_of_le_of_ne hdet hlt⟩
        refine ⟨(-e.2.2.1, e.2.1), fun h => ha0 (congrArg Prod.snd h), ?_⟩
        simp only [quad]
        have hcalc : e.2.1 * (-e.2.2.1) ^ 2 + 2 * e.2.2.1 * (-e.2.2.1) * e.2.1 + e.2.2.2 * e.2.1 ^ 2 =
            e.2.1 * (e.2.1 * e.2.2.2 - e.2.2.1 ^ 2) := by ring
        rw [hcalc, ← hdet_eq]; ring
    obtain ⟨v, hv_ne, hqv⟩ := hex
    let u := smulPt (1 / normPt v) v
    have hu : unitVec u := unitVec_normalize hv_ne
    have hqu : quad e u = 0 := by
      have hq_sc : quad e u = (1 / normPt v) ^ 2 * quad e v := by simp [quad, u, smulPt]; ring
      rw [hq_sc, hqv, mul_zero]
    have h1 := herr0 u hu
    have h2 := herr0 (negPt u) (unitVec_neg hu)
    have hadd := hE_neg_add_hE e u
    rw [hqu, Real.sqrt_zero, mul_zero] at hadd
    have hT0 : hT t u + hT t (negPt u) = 0 := by
      rw [error_eq] at h1 h2; linarith
    linarith [width_T_pos ht hu]

private lemma best_is_positive_rank0 {t : Triangle} (ht : triangle t) {e : Ellipse}
    (he : semipos e) (hmin : ∀ f : Ellipse, semipos f → maxErr t e ≤ maxErr t f)
    (hzero : e.2.1 = 0 ∧ e.2.2.2 = 0) : False := by
  set d := maxErr t e
  have hd : 0 < d := maxErr_pos_of_semipos ht he
  have hw := (within_iff_maxErr_le t e d).mpr (le_refl d)
  have hb0 : e.2.2.1 = 0 := by
    have : e.2.2.1 ^ 2 ≤ 0 := by simpa [hzero.1] using he.2.2
    nlinarith [sq_nonneg e.2.2.1]
  have hplus_lt : ∀ u : Point, unitVec u → error t e u < d := by
    intro u hu
    have hle := (abs_le.mp (hw.2 u hu)).2
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hqu : quad e u = 0 := by simp [quad, hzero.1, hzero.2, hb0]
    have hqnu : quad e (negPt u) = 0 := by simp [quad, hzero.1, hzero.2, hb0]
    have he1 : hE e u = dot e.1 u := by simp [hE, hqu]
    have he2 : hE e (negPt u) = -dot e.1 u := by simp [hE, hqnu, dot_neg_right]
    have hneg := (abs_le.mp (hw.2 (negPt u) (unitVec_neg hu))).1
    rw [error_eq, he1] at heq
    rw [error_eq, he2] at hneg
    have hwt := width_T_pos ht hu
    linarith
  -- Compactness gives max of error t e u on S^1 < d
  have hcont : ContinuousOn (fun u => error t e u) { u : Point | unitVec u } :=
    ((continuous_error_on_pair t).comp (continuous_const.prodMk continuous_id)).continuousOn
  obtain ⟨u_max, hu_max, hmax⟩ := isCompact_unitCircle.exists_isMaxOn unitCircle_nonempty hcont
  have hM_lt : error t e u_max < d := hplus_lt u_max hu_max
  let ε := min ((d - error t e u_max) / 2) (d / 2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  let e' : Ellipse := (e.1, ε ^ 2, 0, ε ^ 2)
  have he' : semipos e' := by dsimp [e', semipos]; refine ⟨by positivity, by positivity, by norm_num; positivity⟩
  have hlt_d : maxErr t e' < d := by
    obtain ⟨u, hu, hu_max_err⟩ := exists_maxErr t e'
    rw [← hu_max_err]
    have herr_eq : error t e' u = error t e u + ε := by
      have hq1 : quad e u = 0 := by simp [quad, hzero.1, hzero.2, hb0]
      have hq2 : quad e' u = ε ^ 2 := by
        have : u.1 ^ 2 + u.2 ^ 2 = 1 := by simpa [unitVec, dot, sq] using hu
        simp [quad, e']; nlinarith
      rw [error_eq, error_eq]
      simp only [hE, hq1, hq2, Real.sqrt_zero, Real.sqrt_sq hε.le]; ring
    rw [herr_eq, abs_lt]
    have h1 : -d < error t e u + ε := by
      have := (abs_le.mp (hw.2 u hu)).1
      linarith
    have h2 : error t e u + ε < d := by
      have hle_u : error t e u ≤ error t e u_max := hmax hu
      have : ε ≤ (d - error t e u_max) / 2 := min_le_left _ _
      linarith
    exact ⟨h1, h2⟩
  have hle_d : d ≤ maxErr t e' := hmin e' he'
  linarith

private lemma rank1_side_lower (t : Triangle) (e : Ellipse) (d Mδ : ℝ)
    (hd : 0 < d) (hw : within t e d) (hMδ_pos : 0 < Mδ)
    (c' w' : ℝ → Point) (e' : ℝ → Ellipse)
    (hhE_e' : ∀ ε u, 0 ≤ ε → unitVec u →
      hE (e' ε) u = dot (c' (Mδ * ε ^ 2)) u + Real.sqrt ((dot (w' (Mδ * ε ^ 2)) u) ^ 2 + ε ^ 2))
    (X pt other wdir : Point) (hasU : Prop) [Decidable hasU] (u_bad : Point)
    (pt' other' : ℝ → Point)
    (hpt'_def : ∀ δ, pt' δ = if hasU then subPt pt (smulPt δ u_bad) else pt)
    (hwdir_eq : subPt pt other = smulPt 2 wdir)
    (hpt'_diff : ∀ δ u, unitVec u → 0 ≤ δ → dot pt u - δ ≤ dot (pt' δ) u)
    (hother'_diff : ∀ δ u, unitVec u → 0 ≤ δ → |dot (other' δ) u - dot other u| ≤ δ)
    (hc'_max : ∀ δ u, dot (c' δ) u + |dot (w' δ) u| = max (dot (pt' δ) u) (dot (other' δ) u))
    (hw'_abs : ∀ δ u, |dot (w' δ) u| = |dot (pt' δ) u - dot (other' δ) u| / 2)
    (hpt_eq_hE : ∀ u, 0 ≤ dot wdir u → dot pt u = hE e u)
    (hbad_spec : hasU → unitVec u_bad ∧ 0 < dot wdir u_bad ∧ dot pt u_bad - hT t u_bad = d)
    (hX_le_T : ∀ u, dot X u ≤ hT t u)
    (hX_seg : ∃ tX ∈ Set.Icc (0 : ℝ) 1,
      normPt (subPt X (addPt (smulPt (1 - tX) pt) (smulPt tX other))) ≤ d) :
    ∃ εS > 0, ∀ ε ∈ Set.Ioo 0 εS, ∀ u : Point, unitVec u → 0 ≤ dot wdir u →
      dot X u - hE (e' ε) u < d := by
  have hsqrt_gap : ∀ x ε : ℝ, 0 < ε → |x| < Real.sqrt (x ^ 2 + ε ^ 2) := by
    intro x ε hε
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith [sq_pos_of_pos hε])
  have hpt_ge_e' : ∀ ε u, 0 ≤ ε → unitVec u → dot (pt' (Mδ * ε ^ 2)) u ≤ hE (e' ε) u := by
    intro ε u hε hu
    rw [hhE_e' ε u hε hu]
    have hsq : |dot (w' (Mδ * ε ^ 2)) u| ≤ Real.sqrt ((dot (w' (Mδ * ε ^ 2)) u) ^ 2 + ε ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    linarith [hc'_max (Mδ * ε ^ 2) u, le_max_left (dot (pt' (Mδ * ε ^ 2)) u) (dot (other' (Mδ * ε ^ 2)) u)]
  -- Shared helper near dot wdir u = 0: if ε < 1, √ε < 1/(6 Mδ), 0 ≤ dot wdir u ≤ √ε, then dot pt u < hE (e' ε) u
  have hnear_zero : ∀ ε : ℝ, 0 < ε → ε < 1 → Real.sqrt ε < 1 / (6 * Mδ) →
      ∀ u : Point, unitVec u → 0 ≤ dot wdir u → dot wdir u ≤ Real.sqrt ε →
      dot pt u < hE (e' ε) u := by
    intro ε hε hε1 hε_rt u hu hw_nonneg hwu_le
    set δ := Mδ * ε ^ 2
    have hε_le_rt : ε ≤ Real.sqrt ε := by
      calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
        _ ≤ Real.sqrt ε := Real.sqrt_le_sqrt (by nlinarith)
    have hMδ_rt : Mδ * Real.sqrt ε < 1 / 6 := by
      calc Mδ * Real.sqrt ε < Mδ * (1 / (6 * Mδ)) := mul_lt_mul_of_pos_left hε_rt hMδ_pos
        _ = 1 / 6 := by field_simp [hMδ_pos.ne']
    have hδ_lt_rt : δ < Real.sqrt ε := by
      dsimp [δ]
      calc Mδ * ε ^ 2 = (Mδ * ε) * ε := by ring
        _ ≤ (Mδ * Real.sqrt ε) * Real.sqrt ε :=
            mul_le_mul (by nlinarith) hε_le_rt hε.le (by positivity)
        _ ≤ (1 / 6) * Real.sqrt ε := by nlinarith [Real.sqrt_nonneg ε]
        _ < Real.sqrt ε := by linarith [Real.sqrt_pos.mpr hε]
    have hdiff_pt : |dot (pt' δ) u - dot pt u| ≤ δ := by
      rw [abs_le]
      refine ⟨by linarith [hpt'_diff δ u hu (by positivity)], ?_⟩
      rw [hpt'_def δ]
      by_cases h : hasU
      · rw [if_pos h, dot_sub_left, dot_smul_left]
        have habs := abs_dot_le_normPt_mul u_bad u
        have hnu1' : dot u_bad u_bad = 1 := (hbad_spec h).1
        have hnu2' : dot u u = 1 := hu
        have hnu1 : normPt u_bad = 1 := by simp [normPt, normSq, hnu1']
        have hnu2 : normPt u = 1 := by simp [normPt, normSq, hnu2']
        have : -1 ≤ dot u_bad u := by
          have := (abs_le.mp habs).1
          rw [hnu1, hnu2, mul_one] at this; linarith
        nlinarith [show 0 ≤ δ by positivity]
      · rw [if_neg h]; linarith [show 0 ≤ δ by positivity]
    have hw'_bd : |dot (w' δ) u| ≤ 2 * Real.sqrt ε := by
      rw [hw'_abs δ u]
      have hpo : dot pt u - dot other u = 2 * dot wdir u := by
        rw [← dot_sub_left, hwdir_eq, dot_smul_left]
      have h1 := abs_le.mp hdiff_pt
      have h2 := abs_le.mp (hother'_diff δ u hu (by positivity))
      have h3 : |dot (pt' δ) u - dot (other' δ) u| ≤ 2 * dot wdir u + 2 * δ := by
        rw [abs_le]; constructor <;> linarith
      linarith
    have hsqrt_bd : Real.sqrt ((dot (w' δ) u) ^ 2 + ε ^ 2) + |dot (w' δ) u| < 5 * Real.sqrt ε := by
      have hsq1 : (dot (w' δ) u) ^ 2 + ε ^ 2 < 9 * ε := by
        have hsq_w : (dot (w' δ) u) ^ 2 ≤ 4 * ε := by
          have := pow_le_pow_left₀ (abs_nonneg _) hw'_bd 2
          rw [sq_abs, mul_pow, Real.sq_sqrt hε.le] at this
          linarith
        nlinarith
      have hsq_rt : Real.sqrt ((dot (w' δ) u) ^ 2 + ε ^ 2) < 3 * Real.sqrt ε := by
        have h1 : Real.sqrt (9 * ε) = 3 * Real.sqrt ε := by
          rw [show (9 : ℝ) * ε = 3 ^ 2 * ε by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        rw [← h1]
        exact Real.sqrt_lt_sqrt (by positivity) hsq1
      linarith
    have hgain : δ < Real.sqrt ((dot (w' δ) u) ^ 2 + ε ^ 2) - |dot (w' δ) u| := by
      have hden : 0 < Real.sqrt ((dot (w' δ) u) ^ 2 + ε ^ 2) + |dot (w' δ) u| := by
        linarith [Real.sqrt_pos.mpr (by positivity : 0 < (dot (w' δ) u) ^ 2 + ε ^ 2), abs_nonneg (dot (w' δ) u)]
      have hid : Real.sqrt ((dot (w' δ) u) ^ 2 + ε ^ 2) - |dot (w' δ) u| =
          ε ^ 2 / (Real.sqrt ((dot (w' δ) u) ^ 2 + ε ^ 2) + |dot (w' δ) u|) := by
        field_simp [hden.ne']
        linear_combination Real.sq_sqrt (add_nonneg (sq_nonneg (dot (w' δ) u)) (sq_nonneg ε)) - sq_abs (dot (w' δ) u)
      rw [hid]
      have hfrac : ε ^ 2 / (5 * Real.sqrt ε) < ε ^ 2 / (Real.sqrt ((dot (w' δ) u) ^ 2 + ε ^ 2) + |dot (w' δ) u|) :=
        div_lt_div_of_pos_left (sq_pos_of_pos hε) hden hsqrt_bd
      have hM_lt : δ < ε ^ 2 / (5 * Real.sqrt ε) := by
        dsimp [δ]
        rw [lt_div_iff₀ (by positivity)]
        have : Mδ * (5 * Real.sqrt ε) < 5 / 6 := by linarith
        nlinarith [sq_pos_of_pos hε]
      linarith
    rw [hhE_e' ε u hε.le hu]
    have hmax := hc'_max δ u
    have hle_m : dot (pt' δ) u ≤ max (dot (pt' δ) u) (dot (other' δ) u) := le_max_left _ _
    have h2 := hpt'_diff δ u hu (by positivity)
    linarith
  by_cases hu_bad : hasU
  · obtain ⟨tX, htX, hnorm_z⟩ := hX_seg
    let z := addPt (smulPt (1 - tX) pt) (smulPt tX other)
    by_cases htX0 : tX = 0
    · have hpt_le_d : normPt (subPt X pt) ≤ d := by
        have hz_eq : z = pt := by
          dsimp [z]; rw [htX0]; ext <;> simp [smulPt, addPt]
        rwa [← hz_eq]
      by_cases hlt_d : normPt (subPt X pt) < d
      · let gap := d - normPt (subPt X pt)
        have hgap : 0 < gap := sub_pos.mpr hlt_d
        refine ⟨Real.sqrt (gap / (2 * Mδ)), Real.sqrt_pos.mpr (by positivity), fun ε hε u hu _ => ?_⟩
        have hδ_lt : Mδ * ε ^ 2 < gap / 2 := by
          have h1 : ε ^ 2 < gap / (2 * Mδ) := by
            have := pow_lt_pow_left₀ hε.2 hε.1.le (show 2 ≠ 0 by norm_num)
            rwa [Real.sq_sqrt (by positivity)] at this
          rw [lt_div_iff₀ (by positivity)] at h1; linarith
        have h1 : dot X u - dot pt u ≤ normPt (subPt X pt) := by
          rw [← dot_sub_left]
          simpa [normPt, normSq, show dot u u = 1 from hu] using dot_le_normPt_mul (subPt X pt) u
        have h2 := hpt'_diff (Mδ * ε ^ 2) u hu (by positivity)
        have h3 := hpt_ge_e' ε u hε.1.le hu
        linarith
      · have heq_d : normPt (subPt X pt) = d := le_antisymm hpt_le_d (by linarith)
        let vX := smulPt (1 / d) (subPt X pt)
        have hvX_unit : unitVec vX := by
          have hne : subPt X pt ≠ (0, 0) := fun h => hd.ne' (by rw [← heq_d, h]; simp [normPt, normSq, dot])
          change unitVec (smulPt (1 / d) (subPt X pt))
          rw [← heq_d]; exact unitVec_normalize hne
        have hw_vX_le : dot wdir vX ≤ 0 := by
          by_contra hgt; push Not at hgt
          have hvX_neg : vX = negPt u_bad := by
            have h1 : dot pt u_bad - dot X u_bad ≥ d := by
              have := (hbad_spec hu_bad).2.2
              have := hX_le_T u_bad
              linarith
            have hdot : dot vX u_bad ≤ -1 := by
              have hsub : subPt X pt = smulPt d vX := by
                ext <;> (simp [vX, smulPt]; field_simp [hd.ne'])
              have h2 : dot (smulPt d vX) u_bad ≤ -d := by
                rw [← hsub, dot_sub_left]; linarith
              rw [dot_smul_left] at h2
              nlinarith [hd]
            have hdot1 : dot vX (negPt u_bad) = 1 := by
              rw [dot_neg_right]
              have := dot_le_one_of_unit hvX_unit (unitVec_neg (hbad_spec hu_bad).1)
              rw [dot_neg_right] at this
              linarith
            exact eq_of_unit_dot_one hvX_unit (unitVec_neg (hbad_spec hu_bad).1) hdot1
          have hcontra : dot wdir vX < 0 := by
            rw [hvX_neg, dot_neg_right]; linarith [(hbad_spec hu_bad).2.1]
          linarith
        have hwdir_ne : wdir ≠ (0, 0) := by
          intro h
          have := (hbad_spec hu_bad).2.1
          simp [h, dot] at this
        rcases lt_or_eq_of_le hw_vX_le with hw_vX_lt | hw_vX_0
        · have hwn_pos : 0 < normPt wdir := (normPt_pos_iff wdir).mpr hwdir_ne
          let wh := smulPt (1 / normPt wdir) wdir
          have hwh : unitVec wh := unitVec_normalize hwdir_ne
          have hwh_lt : dot wh vX < 0 := by
            simp only [wh, dot_smul_left]
            exact mul_neg_of_pos_of_neg (by positivity) hw_vX_lt
          let η := (dot wh vX) ^ 2 / 2
          have hη : 0 < η := div_pos (sq_pos_of_ne_zero hwh_lt.ne) two_pos
          refine ⟨Real.sqrt (d * η / (2 * Mδ)), Real.sqrt_pos.mpr (by positivity), fun ε hε u hu hw_nonneg => ?_⟩
          have hwh_u : 0 ≤ dot wh u := by
            simp only [wh, dot_smul_left]; exact mul_nonneg (by positivity) hw_nonneg
          have hnorm_diff : normPt (subPt u vX) ≥ -dot wh vX := by
            have h1 : dot wh (subPt u vX) = dot wh u - dot wh vX := dot_sub_right _ _ _
            have h2 : dot wh (subPt u vX) ≤ normPt wh * normPt (subPt u vX) := dot_le_normPt_mul _ _
            have hwh' : dot wh wh = 1 := hwh
            have hwh_n : normPt wh = 1 := by simp [normPt, normSq, hwh']
            rw [hwh_n, one_mul] at h2
            linarith
          have hsq_diff : normSq (subPt u vX) ≥ (dot wh vX) ^ 2 := by
            have := normPt_sq (subPt u vX)
            nlinarith [normPt_nonneg (subPt u vX)]
          have hident : normSq (subPt u vX) = 2 - 2 * dot vX u := by
            simp [normSq, subPt, dot]
            have h1 : u.1 * u.1 + u.2 * u.2 = 1 := hu
            have h2 : vX.1 * vX.1 + vX.2 * vX.2 = 1 := hvX_unit
            linarith
          have hdot_le : dot vX u ≤ 1 - η := by dsimp [η]; linarith
          have hδ_lt : Mδ * ε ^ 2 < d * η / 2 := by
            have h1 : ε ^ 2 < d * η / (2 * Mδ) := by
              have := pow_lt_pow_left₀ hε.2 hε.1.le (show 2 ≠ 0 by norm_num)
              rwa [Real.sq_sqrt (by positivity)] at this
            rw [lt_div_iff₀ (by positivity)] at h1; linarith
          have hXp : dot X u - dot pt u = d * dot vX u := by
            have : subPt X pt = smulPt d vX := by
              ext <;> (simp [vX, smulPt]; field_simp [hd.ne'])
            rw [← dot_sub_left, this, dot_smul_left]
          have h2 := hpt'_diff (Mδ * ε ^ 2) u hu (by positivity)
          have h3 := hpt_ge_e' ε u hε.1.le hu
          nlinarith
        · have hwn_pos : 0 < normPt wdir := (normPt_pos_iff wdir).mpr hwdir_ne
          let wh := smulPt (1 / normPt wdir) wdir
          have hwh : unitVec wh := unitVec_normalize hwdir_ne
          have hwh_vX : dot wh vX = 0 := by simp [wh, dot_smul_left, hw_vX_0]
          have horth : ∀ u, unitVec u → (dot vX u) ^ 2 + (dot wh u) ^ 2 = 1 := by
            intro u hu
            have hv1 : vX.1 * vX.1 + vX.2 * vX.2 = 1 := hvX_unit
            have hw1 : wh.1 * wh.1 + wh.2 * wh.2 = 1 := hwh
            have h0 : vX.1 * wh.1 + vX.2 * wh.2 = 0 := by rw [← dot_comm] at hwh_vX; exact hwh_vX
            have hdet : (vX.1 * wh.2 - vX.2 * wh.1) ^ 2 = 1 := by
              calc (vX.1 * wh.2 - vX.2 * wh.1) ^ 2 =
                    (vX.1 * vX.1 + vX.2 * vX.2) * (wh.1 * wh.1 + wh.2 * wh.2) -
                    (vX.1 * wh.1 + vX.2 * wh.2) ^ 2 := by ring
                _ = 1 * 1 - 0 ^ 2 := by rw [hv1, hw1, h0]
                _ = 1 := by ring
            have hu1 : u.1 * u.1 + u.2 * u.2 = 1 := hu
            have hmul0 : ((wh.1 + vX.2) ^ 2 + (wh.2 - vX.1) ^ 2) *
                ((wh.1 - vX.2) ^ 2 + (wh.2 + vX.1) ^ 2) = 0 := by
              have hsum : wh.1 * wh.1 + wh.2 * wh.2 + (vX.1 * vX.1 + vX.2 * vX.2) = 2 := by linarith
              have hexp : ((wh.1 + vX.2) ^ 2 + (wh.2 - vX.1) ^ 2) *
                  ((wh.1 - vX.2) ^ 2 + (wh.2 + vX.1) ^ 2) =
                  (wh.1 * wh.1 + wh.2 * wh.2 + (vX.1 * vX.1 + vX.2 * vX.2)) ^ 2 -
                    4 * (vX.1 * wh.2 - vX.2 * wh.1) ^ 2 := by ring
              rw [hexp, hsum, hdet]; ring
            simp only [dot]
            rcases mul_eq_zero.mp hmul0 with hcase | hcase
            · have hwh1 : wh.1 = -vX.2 := by
                have hsq : (wh.1 + vX.2) ^ 2 = 0 := by linarith [sq_nonneg (wh.1 + vX.2), sq_nonneg (wh.2 - vX.1)]
                linarith [sq_eq_zero_iff.mp hsq]
              have hwh2 : wh.2 = vX.1 := by
                have hsq : (wh.2 - vX.1) ^ 2 = 0 := by linarith [sq_nonneg (wh.1 + vX.2), sq_nonneg (wh.2 - vX.1)]
                linarith [sq_eq_zero_iff.mp hsq]
              calc (vX.1 * u.1 + vX.2 * u.2) ^ 2 + (wh.1 * u.1 + wh.2 * u.2) ^ 2 =
                    (vX.1 * vX.1 + vX.2 * vX.2) * (u.1 * u.1 + u.2 * u.2) := by rw [hwh1, hwh2]; ring
                _ = 1 := by rw [hv1, hu1, mul_one]
            · have hwh1 : wh.1 = vX.2 := by
                have hsq : (wh.1 - vX.2) ^ 2 = 0 := by linarith [sq_nonneg (wh.1 - vX.2), sq_nonneg (wh.2 + vX.1)]
                linarith [sq_eq_zero_iff.mp hsq]
              have hwh2 : wh.2 = -vX.1 := by
                have hsq : (wh.2 + vX.1) ^ 2 = 0 := by linarith [sq_nonneg (wh.1 - vX.2), sq_nonneg (wh.2 + vX.1)]
                linarith [sq_eq_zero_iff.mp hsq]
              calc (vX.1 * u.1 + vX.2 * u.2) ^ 2 + (wh.1 * u.1 + wh.2 * u.2) ^ 2 =
                    (vX.1 * vX.1 + vX.2 * vX.2) * (u.1 * u.1 + u.2 * u.2) := by rw [hwh1, hwh2]; ring
                _ = 1 := by rw [hv1, hu1, mul_one]
          have hns_pos : 0 < normSq wdir := by
            rw [← normPt_sq]; exact sq_pos_of_pos ((normPt_pos_iff wdir).mpr hwdir_ne)
          let c_gain := d / (2 * normSq wdir)
          let εp := min 1 (min ((1 / (6 * Mδ)) ^ 2) (c_gain / (2 * Mδ)))
          have hεp : 0 < εp := lt_min one_pos (lt_min (by positivity) (by positivity))
          refine ⟨εp, hεp, fun ε hε u hu hw_nonneg => ?_⟩
          set δ := Mδ * ε ^ 2
          have hε1 : ε < 1 := lt_of_lt_of_le hε.2 (min_le_left _ _)
          have hε_rt : Real.sqrt ε < 1 / (6 * Mδ) := by
            have h1 : ε < (1 / (6 * Mδ)) ^ 2 := lt_of_lt_of_le hε.2 (min_le_right _ _ |>.trans (min_le_left _ _))
            calc Real.sqrt ε < Real.sqrt ((1 / (6 * Mδ)) ^ 2) := Real.sqrt_lt_sqrt hε.1.le h1
              _ = 1 / (6 * Mδ) := Real.sqrt_sq (by positivity)
          have hXp : dot X u - dot pt u = d * dot vX u := by
            have : subPt X pt = smulPt d vX := by
              ext <;> (simp [vX, smulPt]; field_simp [hd.ne'])
            rw [← dot_sub_left, this, dot_smul_left]
          by_cases hwu_le : dot wdir u ≤ Real.sqrt ε
          · have hlt := hnear_zero ε hε.1 hε1 hε_rt u hu hw_nonneg hwu_le
            have hvX_le1 : dot vX u ≤ 1 := dot_le_one_of_unit hvX_unit hu
            nlinarith
          · push Not at hwu_le
            have hwh_sq : (dot wh u) ^ 2 > ε / normSq wdir := by
              have h1 : dot wh u = dot wdir u / normPt wdir := by
                simp [wh, dot_smul_left, div_eq_inv_mul]
              rw [h1, div_pow, normPt_sq]
              have hlt : Real.sqrt ε ^ 2 < (dot wdir u) ^ 2 :=
                pow_lt_pow_left₀ hwu_le (Real.sqrt_nonneg _) (show 2 ≠ 0 by norm_num)
              rw [Real.sq_sqrt hε.1.le] at hlt
              exact div_lt_div_of_pos_right hlt hns_pos
            have hvX_sq : (dot vX u) ^ 2 < 1 - ε / normSq wdir := by linarith [horth u hu]
            have hvX_lt : dot vX u < 1 - ε / (2 * normSq wdir) := by
              have hwh_le1 : (dot wh u) ^ 2 ≤ 1 := by linarith [sq_nonneg (dot vX u), horth u hu]
              have hpos1 : 0 ≤ 1 - ε / (2 * normSq wdir) := by
                have hlt1 : ε / normSq wdir < 1 := by linarith [sq_nonneg (dot vX u)]
                have hnn : 0 ≤ ε / normSq wdir := div_nonneg hε.1.le hns_pos.le
                rw [show ε / (2 * normSq wdir) = (1 / 2) * (ε / normSq wdir) by ring]
                linarith
              have hsq_lt : (dot vX u) ^ 2 < (1 - ε / (2 * normSq wdir)) ^ 2 := by
                have : (1 - ε / (2 * normSq wdir)) ^ 2 = 1 - ε / normSq wdir + (ε / (2 * normSq wdir)) ^ 2 := by ring
                linarith [sq_nonneg (ε / (2 * normSq wdir))]
              by_contra hge; push Not at hge
              have hsq_ge : (1 - ε / (2 * normSq wdir)) ^ 2 ≤ (dot vX u) ^ 2 :=
                pow_le_pow_left₀ hpos1 hge 2
              linarith
            have hδ_lt : δ < d * ε / (2 * normSq wdir) := by
              have h1 : ε < c_gain / (2 * Mδ) := lt_of_lt_of_le hε.2 (min_le_right _ _ |>.trans (min_le_right _ _))
              dsimp [δ, c_gain] at *
              rw [lt_div_iff₀ (by positivity)] at h1
              have h2 : Mδ * ε < d / (2 * normSq wdir) := by nlinarith [hMδ_pos, hε.1]
              have h3 : Mδ * ε ^ 2 < (d / (2 * normSq wdir)) * ε := by nlinarith [hε.1]
              linarith [show (d / (2 * normSq wdir)) * ε = d * ε / (2 * normSq wdir) by ring]
            have h2 := hpt'_diff δ u hu (by positivity)
            have h3 := hpt_ge_e' ε u hε.1.le hu
            have hXd : dot X u - dot pt u < d - d * ε / (2 * normSq wdir) := by
              rw [hXp]
              have := mul_lt_mul_of_pos_left hvX_lt hd
              linarith [show d * (1 - ε / (2 * normSq wdir)) = d - d * ε / (2 * normSq wdir) by ring]
            dsimp [δ] at h2 hδ_lt
            linarith [h2, h3, hδ_lt, hXd]
    · have htX_pos : 0 < tX := lt_of_le_of_ne htX.1 (Ne.symm htX0)
      let εp := min 1 (min ((1 / (6 * Mδ)) ^ 2) (2 * tX / (2 * Mδ)))
      have hεp : 0 < εp := lt_min one_pos (lt_min (by positivity) (by positivity))
      refine ⟨εp, hεp, fun ε hε u hu hw_nonneg => ?_⟩
      set δ := Mδ * ε ^ 2
      have hXz : dot X u - dot z u ≤ d := by
        have h1 : dot X u - dot z u ≤ normPt (subPt X z) := by
          rw [← dot_sub_left]
          have hu' : dot u u = 1 := hu
          simpa [normPt, normSq, hu'] using dot_le_normPt_mul (subPt X z) u
        linarith
      have hz_pt : dot z u - dot pt u = -(2 * tX * dot wdir u) := by
        have hsub : subPt z pt = smulPt (-2 * tX) wdir := by
          have h1 : subPt z pt = smulPt tX (subPt other pt) := by
            ext <;> simp [z, subPt, addPt, smulPt] <;> ring
          have h2 : subPt other pt = smulPt (-2) wdir := by
            have hf := congrArg Prod.fst hwdir_eq; have hs := congrArg Prod.snd hwdir_eq
            simp [subPt, smulPt] at hf hs
            ext <;> simp [subPt, smulPt] <;> linarith
          rw [h1, h2]; ext <;> simp [smulPt] <;> ring
        rw [← dot_sub_left, hsub, dot_smul_left]; ring
      have hXpt : dot X u - dot pt u ≤ d - 2 * tX * dot wdir u := by linarith
      by_cases hwu_le : dot wdir u ≤ Real.sqrt ε
      · have hε1 : ε < 1 := lt_of_lt_of_le hε.2 (min_le_left _ _)
        have hε_rt : Real.sqrt ε < 1 / (6 * Mδ) := by
          have h1 : ε < (1 / (6 * Mδ)) ^ 2 := lt_of_lt_of_le hε.2 (min_le_right _ _ |>.trans (min_le_left _ _))
          calc Real.sqrt ε < Real.sqrt ((1 / (6 * Mδ)) ^ 2) := Real.sqrt_lt_sqrt hε.1.le h1
            _ = 1 / (6 * Mδ) := Real.sqrt_sq (by positivity)
        have hlt := hnear_zero ε hε.1 hε1 hε_rt u hu hw_nonneg hwu_le
        have h2 : 0 ≤ 2 * tX * dot wdir u := by positivity
        linarith
      · push Not at hwu_le
        have h1 : ε < 2 * tX / (2 * Mδ) := lt_of_lt_of_le hε.2 (min_le_right _ _ |>.trans (min_le_right _ _))
        have hε_le_rt : ε ≤ Real.sqrt ε := by
          have hε1 : ε < 1 := lt_of_lt_of_le hε.2 (min_le_left _ _)
          calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.1.le).symm
            _ ≤ Real.sqrt ε := Real.sqrt_le_sqrt (by nlinarith [hε.1])
        have hδ_lt : δ < 2 * tX * Real.sqrt ε := by
          dsimp [δ]; rw [lt_div_iff₀ (by positivity)] at h1
          have h1' : Mδ * ε < tX := by linarith
          have h2' : Mδ * ε ^ 2 < tX * ε := by nlinarith [hε.1]
          have h3' : tX * ε ≤ tX * Real.sqrt ε := mul_le_mul_of_nonneg_left hε_le_rt htX_pos.le
          linarith [mul_pos htX_pos (Real.sqrt_pos.mpr hε.1)]
        have h2 := hpt'_diff δ u hu (by positivity)
        have h3 := hpt_ge_e' ε u hε.1.le hu
        nlinarith
  · refine ⟨1, one_pos, fun ε hε u hu hw_nonneg => ?_⟩
    have hpt'_eq : pt' (Mδ * ε ^ 2) = pt := by rw [hpt'_def]; exact if_neg hu_bad
    have hlt : dot pt u < hE (e' ε) u := by
      rw [hhE_e' ε u hε.1.le hu, ← hpt'_eq]
      have h1 := hsqrt_gap (dot (w' (Mδ * ε ^ 2)) u) ε hε.1
      have h2 := hc'_max (Mδ * ε ^ 2) u
      have h3 := le_max_left (dot (pt' (Mδ * ε ^ 2)) u) (dot (other' (Mδ * ε ^ 2)) u)
      linarith
    have hXpt : dot X u - dot pt u ≤ d := by
      have h1 := hpt_eq_hE u hw_nonneg
      have h2 := (abs_le.mp (hw.2 u hu)).1
      have h3 := hX_le_T u
      rw [error_eq] at h2
      linarith
    linarith

private lemma rank1_vert_seg (e : Ellipse) (d : ℝ) (hd : 0 < d)
    (w p q : Point) (hw_ne : w ≠ (0, 0))
    (hp_eq : p = addPt e.1 w) (hq_eq : q = subPt e.1 w)
    (hhE_w : ∀ u : Point, hE e u = max (dot p u) (dot q u)) :
    ∀ X : Point, (∀ u, unitVec u → dot X u - hE e u ≤ d) →
      ∃ tX ∈ Set.Icc (0 : ℝ) 1, normPt (subPt X (addPt (smulPt (1 - tX) p) (smulPt tX q))) ≤ d := by
  intro X hX
  let pq := subPt q p
  have hpq_ne : pq ≠ (0, 0) := by
    intro h; apply hw_ne
    have h1 : pq = smulPt (-2) w := by
      dsimp only [pq]; rw [hp_eq, hq_eq]; ext <;> simp [subPt, addPt, smulPt] <;> ring
    rw [h1] at h
    have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h
    simp [smulPt] at hx hy; ext <;> linarith
  have hpq_sq : 0 < normSq pq := by
    rcases (normSq_eq_zero_iff pq).not.mpr hpq_ne with hne
    exact lt_of_le_of_ne (normSq_nonneg pq) (Ne.symm hne)
  let t0 := dot (subPt X p) pq / normSq pq
  let tX := min 1 (max 0 t0)
  have htX : tX ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  refine ⟨tX, htX, ?_⟩
  let z := addPt (smulPt (1 - tX) p) (smulPt tX q)
  by_cases hXz : subPt X z = (0, 0)
  · rw [hXz]; simp [normPt, normSq, dot]; exact hd.le
  · let u := smulPt (1 / normPt (subPt X z)) (subPt X z)
    have hu : unitVec u := unitVec_normalize hXz
    have hnorm : 0 < normPt (subPt X z) := (normPt_pos_iff _).mpr hXz
    have hdot_pq : dot (subPt X z) pq = dot (subPt X p) pq - tX * normSq pq := by
      have hz_eq : subPt X z = subPt (subPt X p) (smulPt tX pq) := by
        ext <;> simp [z, pq, subPt, addPt, smulPt] <;> ring
      rw [hz_eq, dot_sub_left, dot_smul_left]
      simp [normSq]
    have hz_le_p : dot (subPt X z) p ≤ dot (subPt X z) z := by
      have h1 : subPt p z = smulPt (-tX) pq := by
        ext <;> simp [z, pq, subPt, addPt, smulPt] <;> ring
      have : dot (subPt X z) p - dot (subPt X z) z = -tX * dot (subPt X z) pq := by
        rw [← dot_sub_right, h1, dot_smul_right]
      have hnonpos : -tX * dot (subPt X z) pq ≤ 0 := by
        by_cases ht0 : tX = 0
        · simp [ht0]
        · have ht_pos : 0 < tX := lt_of_le_of_ne htX.1 (Ne.symm ht0)
          have ht_max : tX ≤ t0 := by
            have : 0 < max 0 t0 := lt_of_lt_of_le ht_pos (min_le_right _ _)
            have : max 0 t0 = t0 := max_eq_right_of_lt (by
              by_contra hle; push Not at hle
              have : max 0 t0 = 0 := max_eq_left hle
              linarith)
            calc tX ≤ max 0 t0 := min_le_right _ _
              _ = t0 := this
          have hpq_nonneg : 0 ≤ dot (subPt X z) pq := by
            rw [hdot_pq]
            have := mul_le_mul_of_nonneg_right ht_max hpq_sq.le
            rw [div_mul_cancel₀ _ hpq_sq.ne'] at this
            linarith
          nlinarith
      linarith
    have hz_le_q : dot (subPt X z) q ≤ dot (subPt X z) z := by
      have h1 : subPt q z = smulPt (1 - tX) pq := by
        ext <;> simp [z, pq, subPt, addPt, smulPt] <;> ring
      have : dot (subPt X z) q - dot (subPt X z) z = (1 - tX) * dot (subPt X z) pq := by
        rw [← dot_sub_right, h1, dot_smul_right]
      have hnonpos : (1 - tX) * dot (subPt X z) pq ≤ 0 := by
        by_cases ht1 : tX = 1
        · simp [ht1]
        · have ht_lt : tX < 1 := lt_of_le_of_ne htX.2 ht1
          have ht_ge : t0 ≤ tX := by
            have : max 0 t0 < 1 := by
              by_contra hge; push Not at hge
              have : tX = 1 := min_eq_left hge
              exact ht1 this
            have : tX = max 0 t0 := min_eq_right this.le
            rw [this]; exact le_max_right _ _
          have hpq_nonpos : dot (subPt X z) pq ≤ 0 := by
            rw [hdot_pq]
            have := mul_le_mul_of_nonneg_right ht_ge hpq_sq.le
            rw [div_mul_cancel₀ _ hpq_sq.ne'] at this
            linarith
          nlinarith [sub_nonneg.mpr htX.2]
      linarith
    have hzu : hE e u = dot z u := by
      rw [hhE_w]
      have h1 : dot p u ≤ dot z u := by
        rw [dot_comm p u, dot_comm z u]
        simp only [u, dot_smul_left]
        exact mul_le_mul_of_nonneg_left hz_le_p (one_div_nonneg.mpr hnorm.le)
      have h2 : dot q u ≤ dot z u := by
        rw [dot_comm q u, dot_comm z u]
        simp only [u, dot_smul_left]
        exact mul_le_mul_of_nonneg_left hz_le_q (one_div_nonneg.mpr hnorm.le)
      have hge : dot z u ≤ max (dot p u) (dot q u) := by
        have hconv : dot z u = (1 - tX) * dot p u + tX * dot q u := by
          simp only [z, dot_add_left, dot_smul_left]
        rw [hconv]
        nlinarith [htX.1, sub_nonneg.mpr htX.2, le_max_left (dot p u) (dot q u), le_max_right (dot p u) (dot q u)]
      exact le_antisymm (max_le h1 h2) hge
    have hXu : dot X u - dot z u = normPt (subPt X z) := by
      rw [← dot_sub_left]
      simp only [u, dot_smul_right, normPt]
      have hsqrt_ne : Real.sqrt (normSq (subPt X z)) ≠ 0 := by simpa [normPt] using hnorm.ne'
      field_simp [hsqrt_ne]
      rw [Real.sq_sqrt (normSq_nonneg _)]; simp [normSq, dot]
    rw [← hXu, ← hzu]
    exact hX u hu

private lemma rank1_vert_both (t : Triangle) (e : Ellipse) (d Mδ : ℝ)
    (hd : 0 < d) (hw : within t e d) (hMδ_pos : 0 < Mδ)
    (w p q up uq : Point) (hasUp hasUq : Prop) [Decidable hasUp] [Decidable hasUq]
    (p' q' c' w' : ℝ → Point) (e' : ℝ → Ellipse)
    (hp_eq : p = addPt e.1 w) (hq_eq : q = subPt e.1 w)
    (hp'_def : ∀ δ, p' δ = if hasUp then subPt p (smulPt δ up) else p)
    (hq'_def : ∀ δ, q' δ = if hasUq then subPt q (smulPt δ uq) else q)
    (hhE_w : ∀ u : Point, hE e u = max (dot p u) (dot q u))
    (hhE_e' : ∀ ε u, 0 ≤ ε → unitVec u →
      hE (e' ε) u = dot (c' (Mδ * ε ^ 2)) u + Real.sqrt ((dot (w' (Mδ * ε ^ 2)) u) ^ 2 + ε ^ 2))
    (hup_spec : hasUp → unitVec up ∧ 0 < dot w up ∧ dot p up - hT t up = d)
    (huq_spec : hasUq → unitVec uq ∧ dot w uq < 0 ∧ dot q uq - hT t uq = d)
    (hc'_max_pq : ∀ δ u, dot (c' δ) u + |dot (w' δ) u| = max (dot (p' δ) u) (dot (q' δ) u))
    (hw'_abs_pq : ∀ δ u, |dot (w' δ) u| = |dot (p' δ) u - dot (q' δ) u| / 2)
    (hp'_diff_gen : ∀ δ u, unitVec u → 0 ≤ δ → |dot (p' δ) u - dot p u| ≤ δ)
    (hq'_diff_gen : ∀ δ u, unitVec u → 0 ≤ δ → |dot (q' δ) u - dot q u| ≤ δ)
    (hvert_seg : ∀ X : Point, (∀ u, unitVec u → dot X u - hE e u ≤ d) →
      ∃ tX ∈ Set.Icc (0 : ℝ) 1, normPt (subPt X (addPt (smulPt (1 - tX) p) (smulPt tX q))) ≤ d) :
    ∀ X : Point, (∀ u, dot X u ≤ hT t u) →
      ∃ εX > 0, ∀ ε ∈ Set.Ioo 0 εX, ∀ u : Point, unitVec u → dot X u - hE (e' ε) u < d := by
  have hside_lower := rank1_side_lower t e d Mδ hd hw hMδ_pos c' w' e' hhE_e'
  intro X hXT
  have hX_bd : ∀ u, unitVec u → dot X u - hE e u ≤ d := fun u hu => by
    have := (abs_le.mp (hw.2 u hu)).1
    rw [error_eq] at this
    linarith [hXT u]
  have hX_seg_p := hvert_seg X hX_bd
  obtain ⟨εp, hεp, hpos⟩ := hside_lower X p q w hasUp up p' q'
    hp'_def
    (by rw [hp_eq, hq_eq]; ext <;> simp [subPt, addPt, smulPt] <;> ring)
    (fun δ u hu hδ => by linarith [(abs_le.mp (hp'_diff_gen δ u hu hδ)).1])
    hq'_diff_gen
    hc'_max_pq
    hw'_abs_pq
    (fun u hw0 => by
      rw [hhE_w]; apply (max_eq_left ?_).symm
      have : dot p u - dot q u = 2 * dot w u := by
        rw [hp_eq, hq_eq]; simp [dot_add_left, dot_sub_left]; ring
      linarith)
    hup_spec
    hXT
    hX_seg_p
  have hX_seg_q : ∃ tX ∈ Set.Icc (0 : ℝ) 1,
      normPt (subPt X (addPt (smulPt (1 - tX) q) (smulPt tX p))) ≤ d := by
    obtain ⟨tX, htX, hz⟩ := hX_seg_p
    refine ⟨1 - tX, ⟨sub_nonneg.mpr htX.2, by linarith [htX.1]⟩, ?_⟩
    have heq : addPt (smulPt (1 - (1 - tX)) q) (smulPt (1 - tX) p) =
        addPt (smulPt (1 - tX) p) (smulPt tX q) := by
      ext <;> simp [addPt, smulPt] <;> ring
    rwa [heq]
  obtain ⟨εq, hεq, hneg⟩ := hside_lower X q p (negPt w) hasUq uq q' p'
    hq'_def
    (by rw [hp_eq, hq_eq]; ext <;> simp [subPt, addPt, smulPt, negPt] <;> ring)
    (fun δ u hu hδ => by linarith [(abs_le.mp (hq'_diff_gen δ u hu hδ)).1])
    hp'_diff_gen
    (fun δ u => by rw [max_comm]; exact hc'_max_pq δ u)
    (fun δ u => by rw [abs_sub_comm]; exact hw'_abs_pq δ u)
    (fun u hw0 => by
      rw [hhE_w]; apply (max_eq_right ?_).symm
      have : dot p u - dot q u = 2 * dot w u := by
        rw [hp_eq, hq_eq]; simp [dot_add_left, dot_sub_left]; ring
      rw [dot_neg_left] at hw0; linarith)
    (fun h => by
      rcases huq_spec h with ⟨h1, h2, h3⟩
      exact ⟨h1, by rw [dot_neg_left]; linarith, h3⟩)
    hXT
    hX_seg_q
  refine ⟨min εp εq, lt_min hεp hεq, fun ε hε u hu => ?_⟩
  rcases le_or_gt 0 (dot w u) with hw0 | hw0
  · exact hpos ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩ u hu hw0
  · exact hneg ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩ u hu (by rw [dot_neg_left]; linarith)

private lemma rank1_lower_strict (t : Triangle) (e : Ellipse) (d Mδ : ℝ)
    (hd : 0 < d) (hw : within t e d) (hMδ_pos : 0 < Mδ)
    (w p q up uq : Point) (hasUp hasUq : Prop) [Decidable hasUp] [Decidable hasUq]
    (p' q' c' w' : ℝ → Point) (e' : ℝ → Ellipse)
    (hp_eq : p = addPt e.1 w) (hq_eq : q = subPt e.1 w)
    (hp'_def : ∀ δ, p' δ = if hasUp then subPt p (smulPt δ up) else p)
    (hq'_def : ∀ δ, q' δ = if hasUq then subPt q (smulPt δ uq) else q)
    (hw'_def : ∀ δ, w' δ = smulPt (1 / 2) (subPt (p' δ) (q' δ)))
    (hc'_def : ∀ δ, c' δ = smulPt (1 / 2) (addPt (p' δ) (q' δ)))
    (hhE_w : ∀ u : Point, hE e u = max (dot p u) (dot q u))
    (hhE_e' : ∀ ε u, 0 ≤ ε → unitVec u →
      hE (e' ε) u = dot (c' (Mδ * ε ^ 2)) u + Real.sqrt ((dot (w' (Mδ * ε ^ 2)) u) ^ 2 + ε ^ 2))
    (hup_spec : hasUp → unitVec up ∧ 0 < dot w up ∧ dot p up - hT t up = d)
    (huq_spec : hasUq → unitVec uq ∧ dot w uq < 0 ∧ dot q uq - hT t uq = d)
    (hvert_seg : ∀ X : Point, (∀ u, unitVec u → dot X u - hE e u ≤ d) →
      ∃ tX ∈ Set.Icc (0 : ℝ) 1, normPt (subPt X (addPt (smulPt (1 - tX) p) (smulPt tX q))) ≤ d) :
    ∃ ε₂ > 0, ∀ ε ∈ Set.Ioo 0 ε₂, ∀ u : Point, unitVec u → -d < error t (e' ε) u := by
  have hc'_max_pq : ∀ δ u, dot (c' δ) u + |dot (w' δ) u| = max (dot (p' δ) u) (dot (q' δ) u) := by
    intro δ u
    have hc1 : dot (c' δ) u = (dot (p' δ) u + dot (q' δ) u) / 2 := by
      rw [hc'_def]; simp [dot_smul_left, dot_add_left]; ring
    have hw1 : dot (w' δ) u = (dot (p' δ) u - dot (q' δ) u) / 2 := by
      rw [hw'_def]; simp [dot_smul_left, dot_sub_left]; ring
    rw [hc1, hw1]
    rcases le_or_gt (dot (p' δ) u) (dot (q' δ) u) with h | h
    · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left h.le, abs_of_pos (by linarith)]; ring
  have hw'_abs_pq : ∀ δ u, |dot (w' δ) u| = |dot (p' δ) u - dot (q' δ) u| / 2 := by
    intro δ u
    have hw1 : dot (w' δ) u = (dot (p' δ) u - dot (q' δ) u) / 2 := by
      rw [hw'_def]; simp [dot_smul_left, dot_sub_left]; ring
    rw [hw1, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  have hp'_diff_gen : ∀ δ u, unitVec u → 0 ≤ δ → |dot (p' δ) u - dot p u| ≤ δ := by
    intro δ u hu hδ
    rw [hp'_def]
    split_ifs with h
    · rw [dot_sub_left, dot_smul_left]
      have habs : |dot up u| ≤ 1 := by
        have hle := abs_dot_le_normPt_mul up u
        have hnu1' : dot up up = 1 := (hup_spec h).1
        have hnu2' : dot u u = 1 := hu
        have hnu1 : normPt up = 1 := by simp [normPt, normSq, hnu1']
        have hnu2 : normPt u = 1 := by simp [normPt, normSq, hnu2']
        rw [hnu1, hnu2, mul_one] at hle
        exact hle
      rw [show dot p u - δ * dot up u - dot p u = -(δ * dot up u) by ring, abs_neg, abs_mul, abs_of_nonneg hδ]
      calc δ * |dot up u| ≤ δ * 1 := mul_le_mul_of_nonneg_left habs hδ
        _ = δ := mul_one δ
    · simp [hδ]
  have hq'_diff_gen : ∀ δ u, unitVec u → 0 ≤ δ → |dot (q' δ) u - dot q u| ≤ δ := by
    intro δ u hu hδ
    rw [hq'_def]
    split_ifs with h
    · rw [dot_sub_left, dot_smul_left]
      have habs : |dot uq u| ≤ 1 := by
        have hle := abs_dot_le_normPt_mul uq u
        have hnu1' : dot uq uq = 1 := (huq_spec h).1
        have hnu2' : dot u u = 1 := hu
        have hnu1 : normPt uq = 1 := by simp [normPt, normSq, hnu1']
        have hnu2 : normPt u = 1 := by simp [normPt, normSq, hnu2']
        rw [hnu1, hnu2, mul_one] at hle
        exact hle
      rw [show dot q u - δ * dot uq u - dot q u = -(δ * dot uq u) by ring, abs_neg, abs_mul, abs_of_nonneg hδ]
      calc δ * |dot uq u| ≤ δ * 1 := mul_le_mul_of_nonneg_left habs hδ
        _ = δ := mul_one δ
    · simp [hδ]
  have hvert_both := rank1_vert_both t e d Mδ hd hw hMδ_pos w p q up uq hasUp hasUq
    p' q' c' w' e' hp_eq hq_eq hp'_def hq'_def hhE_w hhE_e'
    hup_spec huq_spec hc'_max_pq hw'_abs_pq hp'_diff_gen hq'_diff_gen hvert_seg
  obtain ⟨ε1, hε1, hb1⟩ := hvert_both t.1 (fun u => le_max_left _ _)
  obtain ⟨ε2, hε2, hb2⟩ := hvert_both t.2.1 (fun u => le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨ε3, hε3, hb3⟩ := hvert_both t.2.2 (fun u => le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨min ε1 (min ε2 ε3), lt_min hε1 (lt_min hε2 hε3), fun ε hε u hu => ?_⟩
  have h1 := hb1 ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩ u hu
  have h2 := hb2 ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _ |>.trans (min_le_left _ _))⟩ u hu
  have h3 := hb3 ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _ |>.trans (min_le_right _ _))⟩ u hu
  rw [error_eq]
  simp only [hT]
  rcases max_choice (dot t.1 u) (max (dot t.2.1 u) (dot t.2.2 u)) with hmax | hmax
  · rw [hmax]; linarith
  · rw [hmax]
    rcases max_choice (dot t.2.1 u) (dot t.2.2 u) with hmax2 | hmax2
    · rw [hmax2]; linarith
    · rw [hmax2]; linarith

private lemma rank1_upper_strict (t : Triangle) (e : Ellipse) (d cw Mδ : ℝ)
    (_hd : 0 < d) (hw : within t e d) (hcw_pos : 0 < cw) (hMδ_pos : 0 < Mδ)
    (hMδ_def : Mδ = 8 / cw + 1)
    (w p q up uq : Point) (hasUp hasUq : Prop) [Decidable hasUp] [Decidable hasUq]
    (p' q' c' w' : ℝ → Point) (e' : ℝ → Ellipse)
    (hp_eq : p = addPt e.1 w) (hq_eq : q = subPt e.1 w)
    (hp'_def : ∀ δ, p' δ = if hasUp then subPt p (smulPt δ up) else p)
    (hq'_def : ∀ δ, q' δ = if hasUq then subPt q (smulPt δ uq) else q)
    (hw'_def : ∀ δ, w' δ = smulPt (1 / 2) (subPt (p' δ) (q' δ)))
    (hc'_def : ∀ δ, c' δ = smulPt (1 / 2) (addPt (p' δ) (q' δ)))
    (hhE_w : ∀ u : Point, hE e u = max (dot p u) (dot q u))
    (hhE_e' : ∀ ε u, 0 ≤ ε → unitVec u →
      hE (e' ε) u = dot (c' (Mδ * ε ^ 2)) u + Real.sqrt ((dot (w' (Mδ * ε ^ 2)) u) ^ 2 + ε ^ 2))
    (hbd_p : ∀ u, unitVec u → dot p u - hT t u ≤ d)
    (hbd_q : ∀ u, unitVec u → dot q u - hT t u ≤ d)
    (huniq_pt_max : ∀ (pt : Point) (u₁ u₂ : Point), unitVec u₁ → unitVec u₂ →
      (∀ u, unitVec u → dot pt u - hT t u ≤ d) →
      dot pt u₁ - hT t u₁ = d → dot pt u₂ - hT t u₂ = d → u₁ = u₂)
    (hperp_lt : ∀ u, unitVec u → dot w u = 0 → error t e u < d)
    (hup_spec : hasUp → unitVec up ∧ 0 < dot w up ∧ dot p up - hT t up = d)
    (huq_spec : hasUq → unitVec uq ∧ dot w uq < 0 ∧ dot q uq - hT t uq = d)
    (hcw_min_p : hasUp → cw ≤ dot w up)
    (hcw_min_q : hasUq → cw ≤ -dot w uq)
    (hhasUp_mk : (∃ u, unitVec u ∧ 0 < dot w u ∧ dot p u - hT t u = d) → hasUp)
    (hhasUq_mk : (∃ u, unitVec u ∧ dot w u < 0 ∧ dot q u - hT t u = d) → hasUq) :
    ∃ ε₁ > 0, ∀ ε ∈ Set.Ioo 0 ε₁, ∀ u : Point, unitVec u → error t (e' ε) u < d := by
  classical
  let S_away : Set Point := { u : Point | unitVec u ∧ ¬ (hasUp ∧ dot w u > cw / 2 ∧ dot up u > 1 / 2) ∧
      ¬ (hasUq ∧ dot w u < -(cw / 2) ∧ dot uq u > 1 / 2) }
  have hS_away_closed : IsClosed S_away := by
    have h1 : IsClosed { u : Point | unitVec u } :=
      isClosed_eq (by change Continuous (fun u : Point => u.1 * u.1 + u.2 * u.2); fun_prop) continuous_const
    have ho1 : IsOpen { u : Point | hasUp ∧ dot w u > cw / 2 ∧ dot up u > 1 / 2 } := by
      by_cases h : hasUp
      · have hset : { u : Point | hasUp ∧ dot w u > cw / 2 ∧ dot up u > 1 / 2 } =
            { u : Point | cw / 2 < dot w u } ∩ { u : Point | (1 : ℝ) / 2 < dot up u } := by
          ext u; simp [h]
        rw [hset]
        exact (isOpen_lt continuous_const (by unfold dot; fun_prop)).inter
          (isOpen_lt continuous_const (by unfold dot; fun_prop))
      · have hset : { u : Point | hasUp ∧ dot w u > cw / 2 ∧ dot up u > 1 / 2 } = ∅ := by
          ext u; simp [h]
        rw [hset]; exact isOpen_empty
    have ho2 : IsOpen { u : Point | hasUq ∧ dot w u < -(cw / 2) ∧ dot uq u > 1 / 2 } := by
      by_cases h : hasUq
      · have hset : { u : Point | hasUq ∧ dot w u < -(cw / 2) ∧ dot uq u > 1 / 2 } =
            { u : Point | dot w u < -(cw / 2) } ∩ { u : Point | (1 : ℝ) / 2 < dot uq u } := by
          ext u; simp [h]
        rw [hset]
        exact (isOpen_lt (by unfold dot; fun_prop) continuous_const).inter
          (isOpen_lt continuous_const (by unfold dot; fun_prop))
      · have hset : { u : Point | hasUq ∧ dot w u < -(cw / 2) ∧ dot uq u > 1 / 2 } = ∅ := by
          ext u; simp [h]
        rw [hset]; exact isOpen_empty
    exact h1.inter (ho1.isClosed_compl.inter ho2.isClosed_compl)
  have hS_away_comp : IsCompact S_away :=
    IsCompact.of_isClosed_subset isCompact_unitCircle hS_away_closed (fun _ h => h.1)
  have haway_lt : ∀ u ∈ S_away, error t e u < d := by
    intro u hu
    have hle := (abs_le.mp (hw.2 u hu.1)).2
    refine lt_of_le_of_ne hle ?_
    intro heq
    rcases lt_trichotomy (dot w u) 0 with hlt | h0 | hgt
    · have hqu : dot q u - hT t u = d := by
        rw [error_eq, hhE_w] at heq
        have hq_max : max (dot p u) (dot q u) = dot q u := by
          apply max_eq_right
          have : dot p u - dot q u = 2 * dot w u := by
            rw [hp_eq, hq_eq]; simp only [dot_add_left, dot_sub_left]; ring
          linarith
        linarith
      have huq_ex : hasUq := hhasUq_mk ⟨u, hu.1, hlt, hqu⟩
      have hu_eq : u = uq := huniq_pt_max q u uq hu.1 (huq_spec huq_ex).1 hbd_q hqu (huq_spec huq_ex).2.2
      apply hu.2.2
      refine ⟨huq_ex, ?_, ?_⟩
      · rw [hu_eq]
        have : cw ≤ -dot w uq := hcw_min_q huq_ex
        linarith [hcw_pos]
      · rw [hu_eq]
        have hdot1 : dot uq uq = 1 := (huq_spec huq_ex).1
        linarith
    · exact (hperp_lt u hu.1 h0).ne heq
    · have hpu : dot p u - hT t u = d := by
        rw [error_eq, hhE_w] at heq
        have hp_max : max (dot p u) (dot q u) = dot p u := by
          apply max_eq_left
          have : dot p u - dot q u = 2 * dot w u := by
            rw [hp_eq, hq_eq]; simp only [dot_add_left, dot_sub_left]; ring
          linarith
        linarith
      have hup_ex : hasUp := hhasUp_mk ⟨u, hu.1, hgt, hpu⟩
      have hu_eq : u = up := huniq_pt_max p u up hu.1 (hup_spec hup_ex).1 hbd_p hpu (hup_spec hup_ex).2.2
      apply hu.2.1
      refine ⟨hup_ex, ?_, ?_⟩
      · rw [hu_eq]
        have : cw ≤ dot w up := hcw_min_p hup_ex
        linarith [hcw_pos]
      · rw [hu_eq]
        have hdot1 : dot up up = 1 := (hup_spec hup_ex).1
        linarith
  obtain ⟨η, hη_pos, hη⟩ : ∃ η > 0, ∀ u ∈ S_away, error t e u ≤ d - η := by
    by_cases hne : S_away.Nonempty
    · have hcont : ContinuousOn (fun u => error t e u) S_away :=
        ((continuous_error_on_pair t).comp (continuous_const.prodMk continuous_id)).continuousOn
      obtain ⟨u0, hu0, hmax⟩ := hS_away_comp.exists_isMaxOn hne hcont
      have hlt := haway_lt u0 hu0
      exact ⟨d - error t e u0, by linarith, fun u hu => by have hle : error t e u ≤ error t e u0 := hmax hu; linarith⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, fun u hu => by simp [hne] at hu⟩
  let ε₁' := min (η / 4) (min (Real.sqrt (η / (4 * Mδ))) (Real.sqrt (cw / (8 * Mδ))))
  have hε₁_pos : 0 < ε₁' :=
    lt_min (by positivity) (lt_min (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)))
  refine ⟨ε₁', hε₁_pos, fun ε hε u hu => ?_⟩
  set δ := Mδ * ε ^ 2
  have hδ_pos : 0 < δ := mul_pos hMδ_pos (sq_pos_of_pos hε.1)
  have hδ_lt_cw : δ < cw / 8 := by
    have h1 : ε < Real.sqrt (cw / (8 * Mδ)) := lt_of_lt_of_le hε.2 (min_le_right _ _ |>.trans (min_le_right _ _))
    have h2 : ε ^ 2 < cw / (8 * Mδ) := by
      have := pow_lt_pow_left₀ h1 hε.1.le (show 2 ≠ 0 by norm_num)
      rwa [Real.sq_sqrt (by positivity)] at this
    dsimp [δ]; rw [lt_div_iff₀ (by positivity)] at h2
    rw [show ε ^ 2 * (8 * Mδ) = 8 * (Mδ * ε ^ 2) by ring] at h2; linarith
  have hδ_lt_eta : δ < η / 4 := by
    have h1 : ε < Real.sqrt (η / (4 * Mδ)) := lt_of_lt_of_le hε.2 (min_le_right _ _ |>.trans (min_le_left _ _))
    have h2 : ε ^ 2 < η / (4 * Mδ) := by
      have := pow_lt_pow_left₀ h1 hε.1.le (show 2 ≠ 0 by norm_num)
      rwa [Real.sq_sqrt (by positivity)] at this
    dsimp [δ]; rw [lt_div_iff₀ (by positivity)] at h2
    rw [show ε ^ 2 * (4 * Mδ) = 4 * (Mδ * ε ^ 2) by ring] at h2; linarith
  have hε_lt_eta : ε < η / 4 := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hp'_diff : |dot (p' δ) u - dot p u| ≤ δ := by
    rw [hp'_def]
    split_ifs with h
    · rw [dot_sub_left, dot_smul_left]
      have habs : |dot up u| ≤ 1 := by
        have hle := abs_dot_le_normPt_mul up u
        have hnu1' : dot up up = 1 := (hup_spec h).1
        have hnu2' : dot u u = 1 := hu
        have hnu1 : normPt up = 1 := by simp [normPt, normSq, hnu1']
        have hnu2 : normPt u = 1 := by simp [normPt, normSq, hnu2']
        rw [hnu1, hnu2, mul_one] at hle
        exact hle
      rw [show dot p u - δ * dot up u - dot p u = -(δ * dot up u) by ring, abs_neg, abs_mul,
        abs_of_pos hδ_pos]
      calc δ * |dot up u| ≤ δ * 1 := mul_le_mul_of_nonneg_left habs hδ_pos.le
        _ = δ := mul_one δ
    · simp [hδ_pos.le]
  have hq'_diff : |dot (q' δ) u - dot q u| ≤ δ := by
    rw [hq'_def]
    split_ifs with h
    · rw [dot_sub_left, dot_smul_left]
      have habs : |dot uq u| ≤ 1 := by
        have hle := abs_dot_le_normPt_mul uq u
        have hnu1' : dot uq uq = 1 := (huq_spec h).1
        have hnu2' : dot u u = 1 := hu
        have hnu1 : normPt uq = 1 := by simp [normPt, normSq, hnu1']
        have hnu2 : normPt u = 1 := by simp [normPt, normSq, hnu2']
        rw [hnu1, hnu2, mul_one] at hle
        exact hle
      rw [show dot q u - δ * dot uq u - dot q u = -(δ * dot uq u) by ring, abs_neg, abs_mul,
        abs_of_pos hδ_pos]
      calc δ * |dot uq u| ≤ δ * 1 := mul_le_mul_of_nonneg_left habs hδ_pos.le
        _ = δ := mul_one δ
    · simp [hδ_pos.le]
  have hE_diff_gen : hE (e' ε) u ≤ hE e u + δ + ε := by
    rw [hhE_e' ε u hε.1.le hu, hhE_w]
    have hsqrt_le : Real.sqrt ((dot (w' δ) u) ^ 2 + ε ^ 2) ≤ |dot (w' δ) u| + ε := by
      rw [← Real.sqrt_sq (add_nonneg (abs_nonneg (dot (w' δ) u)) hε.1.le)]
      apply Real.sqrt_le_sqrt
      nlinarith [sq_abs (dot (w' δ) u), mul_nonneg (abs_nonneg (dot (w' δ) u)) hε.1.le]
    have hc_eq : dot (c' δ) u + |dot (w' δ) u| = max (dot (p' δ) u) (dot (q' δ) u) := by
      have hc1 : dot (c' δ) u = (dot (p' δ) u + dot (q' δ) u) / 2 := by
        rw [hc'_def]; simp [dot_smul_left, dot_add_left]; ring
      have hw1 : dot (w' δ) u = (dot (p' δ) u - dot (q' δ) u) / 2 := by
        rw [hw'_def]; simp [dot_smul_left, dot_sub_left]; ring
      rw [hc1, hw1]
      rcases le_or_gt (dot (p' δ) u) (dot (q' δ) u) with h | h
      · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
      · rw [max_eq_left h.le, abs_of_pos (by linarith)]; ring
    have hmax_le : max (dot (p' δ) u) (dot (q' δ) u) ≤ max (dot p u) (dot q u) + δ := by
      exact max_le (by linarith [(abs_le.mp hp'_diff).2, le_max_left (dot p u) (dot q u)])
        (by linarith [(abs_le.mp hq'_diff).2, le_max_right (dot p u) (dot q u)])
    linarith
  by_cases hNp : hasUp ∧ dot w u > cw / 2 ∧ dot up u > 1 / 2
  · rcases hNp with ⟨hup, hwu, hupu⟩
    have hw'_ge : cw / 4 ≤ dot (w' δ) u := by
      have hp_eq' : dot (p' δ) u = dot p u - δ * dot up u := by
        rw [hp'_def, if_pos hup, dot_sub_left, dot_smul_left]
      have hq_le : dot (q' δ) u ≤ dot q u + δ := by linarith [(abs_le.mp hq'_diff).2]
      have hw_eq : dot (w' δ) u = (dot (p' δ) u - dot (q' δ) u) / 2 := by
        rw [hw'_def, dot_smul_left, dot_sub_left]; ring
      have hpw : dot p u - dot q u = 2 * dot w u := by
        rw [hp_eq, hq_eq]; rw [dot_add_left, dot_sub_left]; ring
      have hdu : δ * dot up u ≤ δ := by
        have hle := (abs_le.mp (abs_dot_le_normPt_mul up u)).2
        have hnu1' : dot up up = 1 := (hup_spec hup).1
        have hnu2' : dot u u = 1 := hu
        have hnu1 : normPt up = 1 := by simp [normPt, normSq, hnu1']
        have hnu2 : normPt u = 1 := by simp [normPt, normSq, hnu2']
        rw [hnu1, hnu2, mul_one] at hle
        exact mul_le_of_le_one_right hδ_pos.le hle
      linarith
    have hcw4_pos : 0 < cw / 4 := by linarith
    have hsqrt_tight : Real.sqrt ((dot (w' δ) u) ^ 2 + ε ^ 2) ≤ dot (w' δ) u + ε ^ 2 / (cw / 2) := by
      have h1 : Real.sqrt ((dot (w' δ) u) ^ 2 + ε ^ 2) - dot (w' δ) u =
          ε ^ 2 / (Real.sqrt ((dot (w' δ) u) ^ 2 + ε ^ 2) + dot (w' δ) u) := by
        have hden : 0 < Real.sqrt ((dot (w' δ) u) ^ 2 + ε ^ 2) + dot (w' δ) u := by
          linarith [Real.sqrt_nonneg ((dot (w' δ) u) ^ 2 + ε ^ 2)]
        field_simp [hden.ne']
        linear_combination Real.sq_sqrt (add_nonneg (sq_nonneg (dot (w' δ) u)) (sq_nonneg ε))
      have hden_ge : cw / 2 ≤ Real.sqrt ((dot (w' δ) u) ^ 2 + ε ^ 2) + dot (w' δ) u := by
        have hge : dot (w' δ) u ≤ Real.sqrt ((dot (w' δ) u) ^ 2 + ε ^ 2) := by
          calc dot (w' δ) u = Real.sqrt ((dot (w' δ) u) ^ 2) :=
                (Real.sqrt_sq (le_trans hcw4_pos.le hw'_ge)).symm
            _ ≤ Real.sqrt ((dot (w' δ) u) ^ 2 + ε ^ 2) :=
                Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
        linarith
      have hfrac : ε ^ 2 / (Real.sqrt ((dot (w' δ) u) ^ 2 + ε ^ 2) + dot (w' δ) u) ≤ ε ^ 2 / (cw / 2) :=
        div_le_div_of_nonneg_left (sq_nonneg ε) (by linarith) hden_ge
      linarith
    have hc_add : dot (c' δ) u + dot (w' δ) u = dot (p' δ) u := by
      rw [hc'_def, hw'_def]; simp [dot_smul_left, dot_add_left, dot_sub_left]; ring
    have hp_drop : dot (p' δ) u ≤ dot p u - δ / 2 := by
      rw [hp'_def, if_pos hup, dot_sub_left, dot_smul_left]
      nlinarith
    have hM_beat : ε ^ 2 / (cw / 2) < δ / 2 := by
      dsimp [δ]; rw [hMδ_def]
      have h1 : ε ^ 2 / (cw / 2) = 2 * ε ^ 2 / cw := by ring
      have h2 : (8 / cw + 1) * ε ^ 2 / 2 = 4 * ε ^ 2 / cw + ε ^ 2 / 2 := by ring
      rw [h1, h2]
      have hsq : 0 < ε ^ 2 := sq_pos_of_pos hε.1
      have h24 : 2 * ε ^ 2 / cw < 4 * ε ^ 2 / cw :=
        div_lt_div_of_pos_right (by linarith) hcw_pos
      linarith
    have hE_lt : hE (e' ε) u < hE e u := by
      rw [hhE_e' ε u hε.1.le hu, hhE_w]
      have : dot p u ≤ max (dot p u) (dot q u) := le_max_left _ _
      linarith
    rw [error_eq]
    have := (abs_le.mp (hw.2 u hu)).2
    rw [error_eq] at this
    linarith
  · by_cases hNq : hasUq ∧ dot w u < -(cw / 2) ∧ dot uq u > 1 / 2
    · rcases hNq with ⟨huq, hwu, huqu⟩
      have hw'_le : dot (w' δ) u ≤ -(cw / 4) := by
        have hq_eq' : dot (q' δ) u = dot q u - δ * dot uq u := by
          rw [hq'_def, if_pos huq, dot_sub_left, dot_smul_left]
        have hp_le : dot (p' δ) u ≤ dot p u + δ := by linarith [(abs_le.mp hp'_diff).2]
        have hw_eq : dot (w' δ) u = (dot (p' δ) u - dot (q' δ) u) / 2 := by
          rw [hw'_def, dot_smul_left, dot_sub_left]; ring
        have hpw : dot p u - dot q u = 2 * dot w u := by
          rw [hp_eq, hq_eq]; rw [dot_add_left, dot_sub_left]; ring
        have hdu : δ * dot uq u ≤ δ := by
          have hle := (abs_le.mp (abs_dot_le_normPt_mul uq u)).2
          have hnu1' : dot uq uq = 1 := (huq_spec huq).1
          have hnu2' : dot u u = 1 := hu
          have hnu1 : normPt uq = 1 := by simp [normPt, normSq, hnu1']
          have hnu2 : normPt u = 1 := by simp [normPt, normSq, hnu2']
          rw [hnu1, hnu2, mul_one] at hle
          exact mul_le_of_le_one_right hδ_pos.le hle
        linarith
      have hcw4_pos : 0 < cw / 4 := by linarith
      have hsqrt_tight : Real.sqrt ((dot (w' δ) u) ^ 2 + ε ^ 2) ≤ -dot (w' δ) u + ε ^ 2 / (cw / 2) := by
        have h1 : Real.sqrt ((dot (w' δ) u) ^ 2 + ε ^ 2) - (-dot (w' δ) u) =
            ε ^ 2 / (Real.sqrt ((dot (w' δ) u) ^ 2 + ε ^ 2) + (-dot (w' δ) u)) := by
          have hden : 0 < Real.sqrt ((dot (w' δ) u) ^ 2 + ε ^ 2) + (-dot (w' δ) u) := by
            linarith [Real.sqrt_nonneg ((dot (w' δ) u) ^ 2 + ε ^ 2)]
          field_simp [hden.ne']
          linear_combination Real.sq_sqrt (add_nonneg (sq_nonneg (dot (w' δ) u)) (sq_nonneg ε))
        have hden_ge : cw / 2 ≤ Real.sqrt ((dot (w' δ) u) ^ 2 + ε ^ 2) + (-dot (w' δ) u) := by
          have hge : -dot (w' δ) u ≤ Real.sqrt ((dot (w' δ) u) ^ 2 + ε ^ 2) := by
            calc -dot (w' δ) u = Real.sqrt ((-dot (w' δ) u) ^ 2) :=
                  (Real.sqrt_sq (by linarith)).symm
              _ = Real.sqrt ((dot (w' δ) u) ^ 2) := by rw [neg_sq]
              _ ≤ Real.sqrt ((dot (w' δ) u) ^ 2 + ε ^ 2) :=
                  Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
          linarith
        have hfrac : ε ^ 2 / (Real.sqrt ((dot (w' δ) u) ^ 2 + ε ^ 2) + (-dot (w' δ) u)) ≤ ε ^ 2 / (cw / 2) :=
          div_le_div_of_nonneg_left (sq_nonneg ε) (by linarith) hden_ge
        linarith
      have hc_sub : dot (c' δ) u - dot (w' δ) u = dot (q' δ) u := by
        rw [hc'_def, hw'_def, dot_smul_left, dot_smul_left, dot_add_left, dot_sub_left]; ring
      have hq_drop : dot (q' δ) u ≤ dot q u - δ / 2 := by
        rw [hq'_def, if_pos huq, dot_sub_left, dot_smul_left]
        nlinarith
      have hM_beat : ε ^ 2 / (cw / 2) < δ / 2 := by
        dsimp [δ]; rw [hMδ_def]
        have h1 : ε ^ 2 / (cw / 2) = 2 * ε ^ 2 / cw := by ring
        have h2 : (8 / cw + 1) * ε ^ 2 / 2 = 4 * ε ^ 2 / cw + ε ^ 2 / 2 := by ring
        rw [h1, h2]
        have hsq : 0 < ε ^ 2 := sq_pos_of_pos hε.1
        have h24 : 2 * ε ^ 2 / cw < 4 * ε ^ 2 / cw :=
          div_lt_div_of_pos_right (by linarith) hcw_pos
        linarith
      have hE_lt : hE (e' ε) u < hE e u := by
        rw [hhE_e' ε u hε.1.le hu, hhE_w]
        have : dot q u ≤ max (dot p u) (dot q u) := le_max_right _ _
        linarith
      rw [error_eq]
      have := (abs_le.mp (hw.2 u hu)).2
      rw [error_eq] at this
      linarith
    · have hu_away : u ∈ S_away := ⟨hu, hNp, hNq⟩
      have h1 := hη u hu_away
      rw [error_eq] at h1 ⊢
      linarith only [h1, hE_diff_gen, hδ_lt_eta, hε_lt_eta, hη_pos]

lemma best_is_positive {t : Triangle} (ht : triangle t) {e : Ellipse}
    (he : semipos e) (hmin : ∀ f : Ellipse, semipos f → maxErr t e ≤ maxErr t f) :
    positive e := by
  by_contra hnotpos
  set d := maxErr t e
  have hd : 0 < d := maxErr_pos_of_semipos ht he
  have hw := (within_iff_maxErr_le t e d).mpr (le_refl d)
  by_cases hzero : e.2.1 = 0 ∧ e.2.2.2 = 0
  · exact best_is_positive_rank0 ht he hmin hzero
  · -- Rank 1 case: e.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0, and det = 0
    have hdet0 : e.2.2.1 ^ 2 = e.2.1 * e.2.2.2 := by
      by_contra hne
      have ha_pos : 0 < e.2.1 := by
        by_contra hle
        have ha0 : e.2.1 = 0 := le_antisymm (by linarith) he.1
        have hb0 : e.2.2.1 = 0 := by
          have : e.2.2.1 ^ 2 ≤ 0 := by simpa [ha0] using he.2.2
          nlinarith [sq_nonneg e.2.2.1]
        apply hne; simp [ha0, hb0]
      exact hnotpos ⟨ha_pos, lt_of_le_of_ne he.2.2 hne⟩
    -- Express quad e u = (dot w u)^2 for w ≠ (0, 0)
    let w : Point :=
      (Real.sqrt e.2.1, if 0 ≤ e.2.2.1 then Real.sqrt e.2.2.2 else -Real.sqrt e.2.2.2)
    have hw_ne : w ≠ (0, 0) := by
      intro hw0; apply hzero
      have hx : Real.sqrt e.2.1 = 0 := congrArg Prod.fst hw0
      have hy : (if 0 ≤ e.2.2.1 then Real.sqrt e.2.2.2 else -Real.sqrt e.2.2.2) = 0 :=
        congrArg Prod.snd hw0
      have ha0 : e.2.1 = 0 := by rw [← Real.sq_sqrt he.1, hx]; ring
      have hc0 : e.2.2.2 = 0 := by
        split_ifs at hy
        · rw [← Real.sq_sqrt he.2.1, hy]; ring
        · have : Real.sqrt e.2.2.2 = 0 := by linarith
          rw [← Real.sq_sqrt he.2.1, this]; ring
      exact ⟨ha0, hc0⟩
    have hquad_w : ∀ u : Point, quad e u = (dot w u) ^ 2 := by
      intro u
      simp only [quad, dot, w]
      have hsq1 : Real.sqrt e.2.1 ^ 2 = e.2.1 := Real.sq_sqrt he.1
      have hsq2 : Real.sqrt e.2.2.2 ^ 2 = e.2.2.2 := Real.sq_sqrt he.2.1
      have hb_eq : Real.sqrt e.2.1 * (if 0 ≤ e.2.2.1 then Real.sqrt e.2.2.2 else -Real.sqrt e.2.2.2) = e.2.2.1 := by
        have hmul : (Real.sqrt e.2.1 * Real.sqrt e.2.2.2) ^ 2 = e.2.2.1 ^ 2 := by
          rw [mul_pow, hsq1, hsq2, hdet0]
        split_ifs with hb
        · have hpos : 0 ≤ Real.sqrt e.2.1 * Real.sqrt e.2.2.2 := by positivity
          exact (sq_eq_sq₀ hpos hb).mp hmul
        · push Not at hb
          have hpos : 0 ≤ Real.sqrt e.2.1 * Real.sqrt e.2.2.2 := by positivity
          have h1 : Real.sqrt e.2.1 * Real.sqrt e.2.2.2 = -e.2.2.1 :=
            (sq_eq_sq₀ hpos (by linarith)).mp (by simpa using hmul)
          linarith
      split_ifs with hb
      · have hb_eq' : Real.sqrt e.2.1 * Real.sqrt e.2.2.2 = e.2.2.1 := by
          simpa [hb] using hb_eq
        have : (Real.sqrt e.2.1 * u.1 + Real.sqrt e.2.2.2 * u.2) ^ 2 =
            Real.sqrt e.2.1 ^ 2 * u.1 ^ 2 + 2 * (Real.sqrt e.2.1 * Real.sqrt e.2.2.2) * u.1 * u.2 +
            Real.sqrt e.2.2.2 ^ 2 * u.2 ^ 2 := by ring
        rw [this, hsq1, hsq2, hb_eq']
      · have hb_eq' : Real.sqrt e.2.1 * -Real.sqrt e.2.2.2 = e.2.2.1 := by
          simpa [hb] using hb_eq
        have : (Real.sqrt e.2.1 * u.1 + -Real.sqrt e.2.2.2 * u.2) ^ 2 =
            Real.sqrt e.2.1 ^ 2 * u.1 ^ 2 + 2 * (Real.sqrt e.2.1 * -Real.sqrt e.2.2.2) * u.1 * u.2 +
            Real.sqrt e.2.2.2 ^ 2 * u.2 ^ 2 := by ring
        rw [this, hsq1, hsq2, hb_eq']
    have hhE_w : ∀ u : Point, hE e u = max (dot (addPt e.1 w) u) (dot (subPt e.1 w) u) := by
      intro u
      simp only [hE, hquad_w, Real.sqrt_sq_eq_abs, dot_add_left, dot_sub_left]
      rcases le_or_gt 0 (dot w u) with h | h
      · rw [abs_of_nonneg h, max_eq_left (by linarith)]
      · rw [abs_of_neg h, max_eq_right (by linarith)]; ring
    let p := addPt e.1 w
    let q := subPt e.1 w
    have hpq_c : smulPt (1 / 2) (addPt p q) = e.1 := by
      ext <;> simp [p, q, smulPt, addPt, subPt] <;> ring
    have hpq_w : smulPt (1 / 2) (subPt p q) = w := by
      ext <;> simp [p, q, smulPt, addPt, subPt] <;> ring
    -- Analyze U+ for p (dot w u > 0 ∧ dot p u - hT t u = d) and q (dot w u < 0 ∧ dot q u - hT t u = d)
    have huniq_pt_max : ∀ (pt : Point) (u₁ u₂ : Point), unitVec u₁ → unitVec u₂ →
        (∀ u, unitVec u → dot pt u - hT t u ≤ d) →
        dot pt u₁ - hT t u₁ = d → dot pt u₂ - hT t u₂ = d → u₁ = u₂ := by
      intro pt u₁ u₂ hu₁ hu₂ hbd h1 h2
      by_contra hne
      have hne_neg : u₁ ≠ negPt u₂ := by
        intro heq
        have h1' := h1
        rw [heq] at h1'
        have hdot : dot pt (negPt u₂) = -dot pt u₂ := dot_neg_right pt u₂
        have hw := width_T_pos ht hu₂
        linarith
      obtain ⟨hn_pos, hn_lt⟩ := normPt_add_lt_two hu₁ hu₂ hne hne_neg
      let u := smulPt (1 / normPt (addPt u₁ u₂)) (addPt u₁ u₂)
      have hu : unitVec u := unitVec_normalize (by
        intro h; exact hn_pos.ne' (by rw [h]; simp [normPt, normSq, dot]))
      have hsub := hT_subadd t u₁ u₂
      have hsum : dot pt (addPt u₁ u₂) - hT t (addPt u₁ u₂) ≥ 2 * d := by
        rw [dot_add_right]; linarith
      have hu_val : dot pt u - hT t u = (1 / normPt (addPt u₁ u₂)) * (dot pt (addPt u₁ u₂) - hT t (addPt u₁ u₂)) := by
        dsimp only [u]; rw [dot_smul_right, hT_smul_nonneg t (by positivity)]; ring
      have hcontra : d < dot pt u - hT t u := by
        rw [hu_val]
        have h2 : d < (1 / normPt (addPt u₁ u₂)) * (2 * d) := by
          have : (1 / normPt (addPt u₁ u₂)) * (2 * d) = 2 * d / normPt (addPt u₁ u₂) := by ring
          rw [this, lt_div_iff₀ hn_pos]
          nlinarith [hd]
        have h3 : (1 / normPt (addPt u₁ u₂)) * (2 * d) ≤
            (1 / normPt (addPt u₁ u₂)) * (dot pt (addPt u₁ u₂) - hT t (addPt u₁ u₂)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        linarith
      linarith [hbd u hu]
    have hbd_p : ∀ u, unitVec u → dot p u - hT t u ≤ d := fun u hu => by
      have h1 := (abs_le.mp (hw.2 u hu)).2
      rw [error_eq, hhE_w] at h1
      linarith [le_max_left (dot p u) (dot q u)]
    have hbd_q : ∀ u, unitVec u → dot q u - hT t u ≤ d := fun u hu => by
      have h1 := (abs_le.mp (hw.2 u hu)).2
      rw [error_eq, hhE_w] at h1
      linarith [le_max_right (dot p u) (dot q u)]
    -- At dot w u = 0, error < d!
    have hperp_lt : ∀ u, unitVec u → dot w u = 0 → error t e u < d := by
      intro u hu hw0
      have h1 := (abs_le.mp (hw.2 u hu)).2
      refine lt_of_le_of_ne h1 ?_
      intro heq
      have hq0 : quad e u = 0 := by rw [hquad_w, hw0]; ring
      have hq0n : quad e (negPt u) = 0 := by rw [hquad_w, dot_neg_right, hw0]; ring
      have he1 : hE e u = dot e.1 u := by simp [hE, hq0]
      have he2 : hE e (negPt u) = -dot e.1 u := by simp [hE, hq0n, dot_neg_right]
      have hneg := (abs_le.mp (hw.2 (negPt u) (unitVec_neg hu))).1
      rw [error_eq, he1] at heq
      rw [error_eq, he2] at hneg
      linarith [width_T_pos ht hu]
    -- Key segment projection bound for each vertex X ∈ {t.1, t.2.1, t.2.2}
    -- For any X, there exists t_X ∈ [0, 1] such that z_X = (1 - t_X) p + t_X q has ‖X - z_X‖ ≤ d!
    have hvert_seg := rank1_vert_seg e d hd w p q hw_ne rfl rfl hhE_w
    -- Now perturb e = (c, w w^T) using δ = M_δ * ε^2 and + ε^2 I!
    -- Even cleaner: build perturbation in two steps or directly with explicit (M_δ, ε)!
    classical
    let hasUp := ∃ u, unitVec u ∧ 0 < dot w u ∧ dot p u - hT t u = d
    let hasUq := ∃ u, unitVec u ∧ dot w u < 0 ∧ dot q u - hT t u = d
    let up : Point := if h : hasUp then h.choose else (0, 0)
    let uq : Point := if h : hasUq then h.choose else (0, 0)
    have hup_spec : hasUp → unitVec up ∧ 0 < dot w up ∧ dot p up - hT t up = d := fun h => by
      simpa [up, dif_pos h] using h.choose_spec
    have huq_spec : hasUq → unitVec uq ∧ dot w uq < 0 ∧ dot q uq - hT t uq = d := fun h => by
      simpa [uq, dif_pos h] using h.choose_spec
    -- Check that for each vertex X ∈ {t.1, t.2.1, t.2.2}, we have the linear/quadratic margin!
    -- Actually, let's check both U+ and U- conditions for p(δ) = p - δ * up (if hasUp) and q(δ) = q - δ * uq (if hasUq)!
    -- Let's package the U+ bound: for small r > 0, outside B_p ∪ B_q, error < d - η!
    -- Wait: let's prove ∃ M_δ ≥ 0 and ∃ ε0 > 0 such that ∀ ε ∈ (0, ε0), maxErr t (e'(M_δ, ε)) < d!
    -- Wait: let's choose c_w > 0 so that on {u | dot u up ≥ 1/2} (if hasUp), dot w u ≥ c_w, etc.!
    -- Even simpler: pick ANY M_δ large enough, wait: what does M_δ need to satisfy?
    -- On a neighborhood N_p of up (where dot w u ≥ (dot w up)/2 and dot up u ≥ 1/2):
    --   √((w'·u)^2 + ε^2) - |w'·u| ≤ ε^2 / (2 |w'·u|) ≤ ε^2 / (dot w up / 2) for small δ!
    --   while p'·u - p·u = -δ (up·u) ≤ -δ / 2!
    -- So we just need M_δ / 2 > 2 / (dot w up) (and similarly for uq)!
    let cw := min (if h : hasUp then dot w up else 1) (if h : hasUq then -dot w uq else 1)
    have hcw_pos : 0 < cw := by
      refine lt_min ?_ ?_
      · split_ifs with h
        · exact (hup_spec h).2.1
        · exact zero_lt_one
      · split_ifs with h
        · linarith [(huq_spec h).2.1]
        · exact zero_lt_one
    let Mδ : ℝ := 8 / cw + 1
    have hMδ_pos : 0 < Mδ := by positivity
    -- Perturbed ellipse e_pert ε := ((p' + q')/2, w'.1^2 + ε^2, w'.1*w'.2, w'.2^2 + ε^2)
    let p' : ℝ → Point := fun δ => if hasUp then subPt p (smulPt δ up) else p
    let q' : ℝ → Point := fun δ => if hasUq then subPt q (smulPt δ uq) else q
    let w' : ℝ → Point := fun δ => smulPt (1 / 2) (subPt (p' δ) (q' δ))
    let c' : ℝ → Point := fun δ => smulPt (1 / 2) (addPt (p' δ) (q' δ))
    let e' : ℝ → Ellipse := fun ε =>
      let δ := Mδ * ε ^ 2
      (c' δ, (w' δ).1 ^ 2 + ε ^ 2, (w' δ).1 * (w' δ).2, (w' δ).2 ^ 2 + ε ^ 2)
    have he'_semipos : ∀ ε, semipos (e' ε) := by
      intro ε
      dsimp [e', semipos]
      refine ⟨by positivity, by positivity, ?_⟩
      set δ := Mδ * ε ^ 2
      have hring : ((w' δ).1 ^ 2 + ε ^ 2) * ((w' δ).2 ^ 2 + ε ^ 2) - ((w' δ).1 * (w' δ).2) ^ 2 =
          ε ^ 2 * ((w' δ).1 ^ 2 + (w' δ).2 ^ 2 + ε ^ 2) := by ring
      nlinarith [sq_nonneg (w' δ).1, sq_nonneg (w' δ).2, sq_nonneg ε]
    have hhE_e' : ∀ ε u, 0 ≤ ε → unitVec u →
        hE (e' ε) u = dot (c' (Mδ * ε ^ 2)) u + Real.sqrt ((dot (w' (Mδ * ε ^ 2)) u) ^ 2 + ε ^ 2) := by
      intro ε u _ hu
      have hu1 : u.1 * u.1 + u.2 * u.2 = 1 := hu
      simp only [hE, e', quad, dot]
      congr 1; congr 1
      linear_combination ε ^ 2 * hu1
    -- Prove both strict upper and lower bounds for e' ε!
    have hupper_strict := rank1_upper_strict t e d cw Mδ hd hw hcw_pos hMδ_pos rfl
      w p q up uq hasUp hasUq p' q' c' w' e' rfl rfl (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) hhE_w hhE_e' hbd_p hbd_q huniq_pt_max hperp_lt
      hup_spec huq_spec
      (fun h => le_trans (min_le_left _ _) (by rw [dif_pos h]))
      (fun h => le_trans (min_le_right _ _) (by rw [dif_pos h]))
      id id
    -- Now prove the lower bound using one symmetric side helper for (pt, other, wdir, hasU, u_bad)
    have hlower_strict := rank1_lower_strict t e d Mδ hd hw hMδ_pos w p q up uq hasUp hasUq
      p' q' c' w' e' rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      hhE_w hhE_e' hup_spec huq_spec hvert_seg
    obtain ⟨ε₁, hε₁, hup_str⟩ := hupper_strict
    obtain ⟨ε₂, hε₂, hlo_str⟩ := hlower_strict
    let ε := min ε₁ ε₂ / 2
    have hε_pos : 0 < ε := div_pos (lt_min hε₁ hε₂) two_pos
    have hε1 : ε ∈ Set.Ioo 0 ε₁ := ⟨hε_pos, by dsimp [ε]; linarith [min_le_left ε₁ ε₂, lt_min hε₁ hε₂]⟩
    have hε2 : ε ∈ Set.Ioo 0 ε₂ := ⟨hε_pos, by dsimp [ε]; linarith [min_le_right ε₁ ε₂, lt_min hε₁ hε₂]⟩
    have hlt_d : maxErr t (e' ε) < d := by
      obtain ⟨u, hu, hu_max⟩ := exists_maxErr t (e' ε)
      rw [← hu_max, abs_lt]
      exact ⟨hlo_str ε hε2 u hu, hup_str ε hε1 u hu⟩
    have hle_d : d ≤ maxErr t (e' ε) := hmin (e' ε) (he'_semipos ε)
    linarith only [hlt_d, hle_d]

lemma exists_best_ellipse {t : Triangle} (ht : triangle t) :
    ∃ e : Ellipse, best t e := by
  obtain ⟨e, he, hmin⟩ := exists_semipos_min t
  have hpos : positive e := best_is_positive ht he hmin
  refine ⟨e, hpos, maxErr t e, (within_iff_maxErr_le t e (maxErr t e)).mpr (le_refl _), ?_⟩
  intro f hf r hrw
  have hf_sp : semipos f := positive_imp_semipos hf
  exact le_trans (hmin f hf_sp) ((within_iff_maxErr_le t f r).mp hrw)

-- Section 4: best -> alternates

noncomputable def phiKKT (e : Ellipse) (u : Point) : Fin 5 → ℝ :=
  ![u.1, u.2, u.1 ^ 2 / (2 * Real.sqrt (quad e u)),
    u.1 * u.2 / Real.sqrt (quad e u), u.2 ^ 2 / (2 * Real.sqrt (quad e u))]

noncomputable def Ldelta (e : Ellipse) (δ : Fin 5 → ℝ) (u : Point) : ℝ :=
  δ 0 * u.1 + δ 1 * u.2 +
    (δ 2 * u.1 ^ 2 + 2 * δ 3 * u.1 * u.2 + δ 4 * u.2 ^ 2) / (2 * Real.sqrt (quad e u))

lemma sum_mul_phiKKT (e : Ellipse) (δ : Fin 5 → ℝ) (u : Point) :
    (∑ i : Fin 5, δ i * phiKKT e u i) = Ldelta e δ u := by
  simp only [Fin.sum_univ_five, phiKKT, Ldelta, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

lemma phiKKT_injOn {e : Ellipse} : Set.InjOn (phiKKT e) { u : Point | unitVec u } := by
  intro u _ v _ heq
  have h1 : u.1 = v.1 := by simpa [phiKKT] using congrFun heq 0
  have h2 : u.2 = v.2 := by simpa [phiKKT] using congrFun heq 1
  exact Prod.ext h1 h2

lemma phiKKT_ne_neg {e : Ellipse} (he : positive e) {u v : Point}
    (hu : unitVec u) (hv : unitVec v) : phiKKT e u ≠ -phiKKT e v := by
  intro heq
  have h2 : (phiKKT e u) 2 = -(phiKKT e v) 2 := congrFun heq 2
  have h4 : (phiKKT e u) 4 = -(phiKKT e v) 4 := congrFun heq 4
  have hqu : 0 < Real.sqrt (quad e u) := Real.sqrt_pos.mpr (quad_pos_of_unit he hu)
  have hqv : 0 < Real.sqrt (quad e v) := Real.sqrt_pos.mpr (quad_pos_of_unit he hv)
  have hsum_u : (phiKKT e u) 2 + (phiKKT e u) 4 = 1 / (2 * Real.sqrt (quad e u)) := by
    simp only [phiKKT, Matrix.cons_val]
    have hu1 : u.1 ^ 2 + u.2 ^ 2 = 1 := by simpa [unitVec, dot, sq] using hu
    field_simp [hqu.ne']; nlinarith
  have hsum_v : (phiKKT e v) 2 + (phiKKT e v) 4 = 1 / (2 * Real.sqrt (quad e v)) := by
    simp only [phiKKT, Matrix.cons_val]
    have hv1 : v.1 ^ 2 + v.2 ^ 2 = 1 := by simpa [unitVec, dot, sq] using hv
    field_simp [hqv.ne']; nlinarith
  have hpos_u : 0 < (phiKKT e u) 2 + (phiKKT e u) 4 := by rw [hsum_u]; positivity
  have hpos_v : 0 < (phiKKT e v) 2 + (phiKKT e v) 4 := by rw [hsum_v]; positivity
  linarith

def gradHomog4 (e : Ellipse) (δ : Fin 5 → ℝ) : Homog4 :=
  { c4 := 4 * (δ 0) ^ 2 * e.2.1 - (δ 2) ^ 2
    c3 := 4 * ((δ 0) ^ 2 * (2 * e.2.2.1) + 2 * δ 0 * δ 1 * e.2.1) - 4 * δ 2 * δ 3
    c2 := 4 * ((δ 0) ^ 2 * e.2.2.2 + 2 * δ 0 * δ 1 * (2 * e.2.2.1) + (δ 1) ^ 2 * e.2.1) -
            (2 * δ 2 * δ 4 + 4 * (δ 3) ^ 2)
    c1 := 4 * (2 * δ 0 * δ 1 * e.2.2.2 + (δ 1) ^ 2 * (2 * e.2.2.1)) - 4 * δ 3 * δ 4
    c0 := 4 * (δ 1) ^ 2 * e.2.2.2 - (δ 4) ^ 2 }

lemma gradHomog4_eval (e : Ellipse) (δ : Fin 5 → ℝ) (u : Point) :
    (gradHomog4 e δ).eval u =
      4 * (δ 0 * u.1 + δ 1 * u.2) ^ 2 * quad e u -
        (δ 2 * u.1 ^ 2 + 2 * δ 3 * u.1 * u.2 + δ 4 * u.2 ^ 2) ^ 2 := by
  simp [gradHomog4, Homog4.eval, quad]; ring

lemma gradHomog4_factor {e : Ellipse} (he : positive e) (δ : Fin 5 → ℝ) (θ : ℝ) :
    let u := uAngle θ
    let f := fun φ => Ldelta e δ (uAngle φ)
    let M := fun φ => -(4 * quad e (uAngle φ))
    (gradHomog4 e δ).eval u = M θ * f θ * f (θ + Real.pi) := by
  intro u f M
  have hqu : 0 < quad e u := quad_pos_of_unit he (unitVec_uAngle θ)
  have hpi : uAngle (θ + Real.pi) = negPt u := uAngle_add_pi θ
  have hf1 : f θ = δ 0 * u.1 + δ 1 * u.2 +
      (δ 2 * u.1 ^ 2 + 2 * δ 3 * u.1 * u.2 + δ 4 * u.2 ^ 2) / (2 * Real.sqrt (quad e u)) := rfl
  have hf2 : f (θ + Real.pi) = -(δ 0 * u.1 + δ 1 * u.2) +
      (δ 2 * u.1 ^ 2 + 2 * δ 3 * u.1 * u.2 + δ 4 * u.2 ^ 2) / (2 * Real.sqrt (quad e u)) := by
    simp only [f, hpi, Ldelta, negPt]
    have hq : quad e (-u.1, -u.2) = quad e u := by simp [quad]
    rw [hq]; ring
  rw [gradHomog4_eval, hf1, hf2]
  dsimp [M, u] at hqu ⊢
  set A := δ 0 * (uAngle θ).1 + δ 1 * (uAngle θ).2
  set B := δ 2 * (uAngle θ).1 ^ 2 + 2 * δ 3 * (uAngle θ).1 * (uAngle θ).2 + δ 4 * (uAngle θ).2 ^ 2
  set Q := quad e (uAngle θ)
  set S := Real.sqrt Q
  have hS2 : S ^ 2 = Q := Real.sq_sqrt hqu.le
  have hrhs : -(4 * Q) * (A + B / (2 * S)) * (-A + B / (2 * S)) = 4 * A ^ 2 * Q - B ^ 2 := by
    have h1 : (A + B / (2 * S)) * (-A + B / (2 * S)) = (B / (2 * S)) ^ 2 - A ^ 2 := by ring
    rw [mul_assoc, h1, div_pow, mul_pow, hS2]
    field_simp [hqu.ne']
    ring
  exact hrhs.symm

lemma gradHomog4_ne_zero {e : Ellipse} (he : positive e) {δ : Fin 5 → ℝ} (hδ : δ ≠ 0) :
    ∃ u : Point, unitVec u ∧ (gradHomog4 e δ).eval u ≠ 0 := by
  by_contra hall
  push Not at hall
  have hzero : ∀ u : Point, (gradHomog4 e δ).eval u = 0 := by
    intro u
    by_cases hu : u = (0, 0)
    · subst hu; simp [Homog4.eval]
    · have hun := unitVec_normalize hu
      have h := hall (smulPt (1 / normPt u) u) hun
      have hpos : 0 < normPt u := (normPt_pos_iff u).mpr hu
      have heq : (gradHomog4 e δ).eval (smulPt (1 / normPt u) u) =
          (1 / normPt u) ^ 4 * (gradHomog4 e δ).eval u := by
        simp [Homog4.eval, smulPt]; ring
      rw [heq] at h
      exact (mul_eq_zero.mp h).resolve_left (by positivity)
  by_cases hc : δ 0 = 0 ∧ δ 1 = 0
  · have hq0 : ∀ u : Point, δ 2 * u.1 ^ 2 + 2 * δ 3 * u.1 * u.2 + δ 4 * u.2 ^ 2 = 0 := by
      intro u
      have hu := hzero u
      rw [gradHomog4_eval, hc.1, hc.2] at hu
      nlinarith
    have h2 : δ 2 = 0 := by simpa using hq0 (1, 0)
    have h4 : δ 4 = 0 := by simpa using hq0 (0, 1)
    have h3 : δ 3 = 0 := by have := hq0 (1, 1); simp [h2, h4] at this; linarith
    apply hδ
    ext i; fin_cases i <;> simp [hc.1, hc.2, h2, h3, h4]
  · have hperp : δ 2 * (-δ 1) ^ 2 + 2 * δ 3 * (-δ 1) * δ 0 + δ 4 * (δ 0) ^ 2 = 0 := by
      have hu := hzero (-δ 1, δ 0)
      rw [gradHomog4_eval] at hu
      have hdot : δ 0 * (-δ 1) + δ 1 * δ 0 = 0 := by ring
      rw [hdot] at hu
      nlinarith
    have hfactor : ∃ l1 l2 : ℝ, ∀ u : Point,
        δ 2 * u.1 ^ 2 + 2 * δ 3 * u.1 * u.2 + δ 4 * u.2 ^ 2 =
          (δ 0 * u.1 + δ 1 * u.2) * (l1 * u.1 + l2 * u.2) := by
      have hperp' : δ 2 * δ 1 ^ 2 - 2 * δ 3 * δ 0 * δ 1 + δ 4 * δ 0 ^ 2 = 0 := by
        rw [← hperp]; ring
      rcases not_and_or.mp hc with h0 | h1
      · refine ⟨δ 2 / δ 0, (2 * δ 3 - (δ 2 / δ 0) * δ 1) / δ 0, fun u => ?_⟩
        have h4 : δ 4 = (2 * δ 3 * δ 0 * δ 1 - δ 2 * δ 1 ^ 2) / δ 0 ^ 2 := by
          field_simp [h0]; linarith [hperp']
        rw [h4]; field_simp [h0]; ring
      · refine ⟨(2 * δ 3 - (δ 4 / δ 1) * δ 0) / δ 1, δ 4 / δ 1, fun u => ?_⟩
        have h2 : δ 2 = (2 * δ 3 * δ 0 * δ 1 - δ 4 * δ 0 ^ 2) / δ 1 ^ 2 := by
          field_simp [h1]; linarith [hperp']
        rw [h2]; field_simp [h1]; ring
    rcases hfactor with ⟨l1, l2, hfac⟩
    have h4e : ∀ u : Point, 4 * quad e u = (l1 * u.1 + l2 * u.2) ^ 2 := by
      have hnz : ∀ u : Point, δ 0 * u.1 + δ 1 * u.2 ≠ 0 →
          4 * quad e u = (l1 * u.1 + l2 * u.2) ^ 2 := by
        intro u hdu
        have hu := hzero u
        rw [gradHomog4_eval, hfac u] at hu
        have hsq : (δ 0 * u.1 + δ 1 * u.2) ^ 2 ≠ 0 := pow_ne_zero 2 hdu
        have hmul : (δ 0 * u.1 + δ 1 * u.2) ^ 2 * (4 * quad e u - (l1 * u.1 + l2 * u.2) ^ 2) = 0 := by
          linear_combination hu
        linarith [(mul_eq_zero.mp hmul).resolve_left hsq]
      intro u
      by_cases hdu : δ 0 * u.1 + δ 1 * u.2 ≠ 0
      · exact hnz u hdu
      · push Not at hdu
        have hdsq : 0 < δ 0 ^ 2 + δ 1 ^ 2 := by
          rcases not_and_or.mp hc with h0 | h1 <;> positivity
        have ht : ∀ s : ℝ, s ≠ 0 →
            4 * quad e (u.1 + s * δ 0, u.2 + s * δ 1) -
              (l1 * (u.1 + s * δ 0) + l2 * (u.2 + s * δ 1)) ^ 2 = 0 := by
          intro s hs
          have hne : δ 0 * (u.1 + s * δ 0) + δ 1 * (u.2 + s * δ 1) ≠ 0 := by
            have : δ 0 * (u.1 + s * δ 0) + δ 1 * (u.2 + s * δ 1) =
                (δ 0 * u.1 + δ 1 * u.2) + s * (δ 0 ^ 2 + δ 1 ^ 2) := by ring
            rw [this, hdu, zero_add]
            exact mul_ne_zero hs hdsq.ne'
          linarith [hnz (u.1 + s * δ 0, u.2 + s * δ 1) hne]
        have hp1 := ht 1 one_ne_zero
        have hm1 := ht (-1) (by norm_num)
        have hp2 := ht 2 (by norm_num)
        simp only [quad] at hp1 hm1 hp2 ⊢
        linear_combination (hp1 + hm1) - (hp2 + 2 * hm1) / 3
    by_cases hl : l1 = 0 ∧ l2 = 0
    · have := h4e (1, 0)
      rw [hl.1, hl.2] at this
      linarith [quad_pos_of_positive he (u := (1, 0)) (fun h => by simp at h)]
    · have hw : (-l2, l1) ≠ (0, 0) := by
        intro h; apply hl; exact ⟨by linarith [congrArg Prod.snd h], by linarith [congrArg Prod.fst h]⟩
      have := h4e (-l2, l1)
      have hr : l1 * (-l2) + l2 * l1 = 0 := by ring
      rw [hr] at this
      linarith [quad_pos_of_positive he hw]

lemma contDiff_Ldelta {e : Ellipse} (he : positive e) (δ : Fin 5 → ℝ) :
    ContDiff ℝ ⊤ (fun θ => Ldelta e δ (uAngle θ)) := by
  unfold Ldelta uAngle
  have hq : ContDiff ℝ ⊤ (fun θ => quad e (Real.cos θ, Real.sin θ)) := by
    unfold quad; fun_prop
  have hsqrt : ContDiff ℝ ⊤ (fun θ => 2 * Real.sqrt (quad e (Real.cos θ, Real.sin θ))) :=
    contDiff_const.mul (hq.sqrt fun θ => (quad_pos_of_unit he (unitVec_uAngle θ)).ne')
  have hne0 : ∀ θ, 2 * Real.sqrt (quad e (Real.cos θ, Real.sin θ)) ≠ 0 := fun θ =>
    (mul_pos two_pos (Real.sqrt_pos.mpr (quad_pos_of_unit he (unitVec_uAngle θ)))).ne'
  fun_prop (disch := exact hne0)

lemma linear_vanish_at_four (e : Ellipse) (z : Fin 4 → Point) :
    ∃ δ : Fin 5 → ℝ, δ ≠ 0 ∧ ∀ j : Fin 4, Ldelta e δ (z j) = 0 := by
  let T : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun δ j => Ldelta e δ (z j)
      map_add' := fun δ₁ δ₂ => by
        ext j; simp only [Ldelta, Pi.add_apply]; ring
      map_smul' := fun r δ => by
        ext j; simp only [Ldelta, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hdim : Module.finrank ℝ (LinearMap.range T) + Module.finrank ℝ (LinearMap.ker T) =
      Module.finrank ℝ (Fin 5 → ℝ) := LinearMap.finrank_range_add_finrank_ker T
  have h5 : Module.finrank ℝ (Fin 5 → ℝ) = 5 := Module.finrank_fin_fun ℝ
  have hr : Module.finrank ℝ (LinearMap.range T) ≤ 4 := by
    calc Module.finrank ℝ (LinearMap.range T)
        ≤ Module.finrank ℝ (Fin 4 → ℝ) := Submodule.finrank_le (LinearMap.range T)
      _ = 4 := Module.finrank_fin_fun ℝ
  have hker : 0 < Module.finrank ℝ (LinearMap.ker T) := by omega
  have hne_bot : LinearMap.ker T ≠ ⊥ := by
    intro h; rw [h] at hker; simp at hker
  obtain ⟨δ, hδ_mem, hδ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  refine ⟨δ, hδ_ne, fun j => ?_⟩
  have h0 : T δ = 0 := LinearMap.mem_ker.mp hδ_mem
  exact congrFun h0 j

private def UplusSet (t : Triangle) (e : Ellipse) (d : ℝ) : Set Point :=
  { u : Point | unitVec u ∧ error t e u = d }

private def UminusSet (t : Triangle) (e : Ellipse) (d : ℝ) : Set Point :=
  { u : Point | unitVec u ∧ error t e u = -d }

private def SkktSet (t : Triangle) (e : Ellipse) (d : ℝ) : Set (Fin 5 → ℝ) :=
  (phiKKT e '' UplusSet t e d) ∪ ((fun u => -phiKKT e u) '' UminusSet t e d)

private def pertKkt (e : Ellipse) (δ : Fin 5 → ℝ) (s : ℝ) : Ellipse :=
  ((e.1.1 + s * δ 0, e.1.2 + s * δ 1), e.2.1 + s * δ 2, e.2.2.1 + s * δ 3, e.2.2.2 + s * δ 4)

private lemma kkt_pert_bounds {e : Ellipse} (he : positive e) (δ : Fin 5 → ℝ) (qmin Bmax : ℝ)
    (hqmin_pos : 0 < qmin) (hBmax_pos : 0 < Bmax)
    (hq_min : ∀ u, unitVec u → qmin ≤ quad e u)
    (hB_le : ∀ u, unitVec u → |δ 2 * u.1 ^ 2 + 2 * δ 3 * u.1 * u.2 + δ 4 * u.2 ^ 2| ≤ Bmax) :
    ∃ s₀ > 0, ∀ s ∈ Set.Ioo 0 s₀, ∀ u, unitVec u →
      positive (pertKkt e δ s) ∧
      hE (pertKkt e δ s) u - hE e u ≤ s * Ldelta e δ u ∧
      s * Ldelta e δ u - s ^ 2 * (Bmax ^ 2 / (2 * qmin * Real.sqrt qmin)) ≤ hE (pertKkt e δ s) u - hE e u := by
  have ha_pos : 0 < e.2.1 := he.1
  have hdet_pos : 0 < e.2.1 * e.2.2.2 - e.2.2.1 ^ 2 := sub_pos.mpr he.2
  let Ddet := e.2.1 * e.2.2.2 - e.2.2.1 ^ 2
  let Mdet := |δ 2| * (|e.2.2.2| + |δ 4|) + |e.2.1| * |δ 4| + 2 * |e.2.2.1| * |δ 3| + |δ 3| ^ 2 + 1
  let s_pos := min (e.2.1 / (2 * (|δ 2| + 1))) (min 1 (Ddet / (2 * Mdet)))
  let s₀ := min s_pos (qmin / (2 * Bmax))
  have hs₀ : 0 < s₀ := lt_min (lt_min (by positivity) (lt_min one_pos (by positivity))) (by positivity)
  refine ⟨s₀, hs₀, fun s hs u hu => ?_⟩
  have hs_pos1 : s < e.2.1 / (2 * (|δ 2| + 1)) := lt_of_lt_of_le hs.2 (min_le_left _ _ |>.trans (min_le_left _ _))
  have hs_1 : s < 1 := lt_of_lt_of_le hs.2 (min_le_left _ _ |>.trans (min_le_right _ _ |>.trans (min_le_left _ _)))
  have hs_det : s < Ddet / (2 * Mdet) := lt_of_lt_of_le hs.2 (min_le_left _ _ |>.trans (min_le_right _ _ |>.trans (min_le_right _ _)))
  have hs_q : s < qmin / (2 * Bmax) := lt_of_lt_of_le hs.2 (min_le_right _ _)
  have hp_pos : positive (pertKkt e δ s) := by
    refine ⟨?_, ?_⟩
    · have h1 : s * |δ 2| < e.2.1 / 2 := by
        have := (lt_div_iff₀ (by positivity : 0 < 2 * (|δ 2| + 1))).mp hs_pos1
        nlinarith [hs.1]
      have := (abs_lt.mp (show |s * δ 2| < e.2.1 / 2 by rwa [abs_mul, abs_of_pos hs.1])).1
      dsimp [pertKkt]; linarith
    · have hdet_eq : (e.2.1 + s * δ 2) * (e.2.2.2 + s * δ 4) - (e.2.2.1 + s * δ 3) ^ 2 =
          Ddet + s * (δ 2 * e.2.2.2 + e.2.1 * δ 4 - 2 * e.2.2.1 * δ 3) + s ^ 2 * (δ 2 * δ 4 - δ 3 ^ 2) := by
        dsimp [Ddet]; ring
      have hrem_bd : |s * (δ 2 * e.2.2.2 + e.2.1 * δ 4 - 2 * e.2.2.1 * δ 3) + s ^ 2 * (δ 2 * δ 4 - δ 3 ^ 2)| ≤ s * Mdet := by
        have hs2 : s ^ 2 ≤ s := by nlinarith [hs.1, hs_1]
        calc |s * (δ 2 * e.2.2.2 + e.2.1 * δ 4 - 2 * e.2.2.1 * δ 3) + s ^ 2 * (δ 2 * δ 4 - δ 3 ^ 2)|
            ≤ |s * (δ 2 * e.2.2.2 + e.2.1 * δ 4 - 2 * e.2.2.1 * δ 3)| + |s ^ 2 * (δ 2 * δ 4 - δ 3 ^ 2)| :=
              abs_add_le _ _
          _ = s * |δ 2 * e.2.2.2 + e.2.1 * δ 4 - 2 * e.2.2.1 * δ 3| + s ^ 2 * |δ 2 * δ 4 - δ 3 ^ 2| := by
              rw [abs_mul, abs_mul, abs_of_pos hs.1, abs_of_nonneg (sq_nonneg s)]
          _ ≤ s * (|δ 2| * |e.2.2.2| + |e.2.1| * |δ 4| + 2 * |e.2.2.1| * |δ 3|) + s * (|δ 2| * |δ 4| + |δ 3| ^ 2) := by
              apply add_le_add
              · refine mul_le_mul_of_nonneg_left ?_ hs.1.le
                calc |δ 2 * e.2.2.2 + e.2.1 * δ 4 - 2 * e.2.2.1 * δ 3|
                    = |(δ 2 * e.2.2.2 + e.2.1 * δ 4) + -(2 * e.2.2.1 * δ 3)| := by rw [sub_eq_add_neg]
                  _ ≤ |δ 2 * e.2.2.2 + e.2.1 * δ 4| + |-(2 * e.2.2.1 * δ 3)| := abs_add_le _ _
                  _ ≤ (|δ 2 * e.2.2.2| + |e.2.1 * δ 4|) + |-(2 * e.2.2.1 * δ 3)| :=
                      add_le_add (abs_add_le _ _) le_rfl
                  _ = |δ 2| * |e.2.2.2| + |e.2.1| * |δ 4| + 2 * |e.2.2.1| * |δ 3| := by
                      rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
              · refine mul_le_mul hs2 ?_ (abs_nonneg _) hs.1.le
                calc |δ 2 * δ 4 - δ 3 ^ 2| = |δ 2 * δ 4 + -(δ 3 ^ 2)| := by rw [sub_eq_add_neg]
                  _ ≤ |δ 2 * δ 4| + |-(δ 3 ^ 2)| := abs_add_le _ _
                  _ = |δ 2| * |δ 4| + |δ 3| ^ 2 := by rw [abs_neg, abs_mul, abs_pow]
          _ ≤ s * Mdet := by
              have hexp : s * (|δ 2| * |e.2.2.2| + |e.2.1| * |δ 4| + 2 * |e.2.2.1| * |δ 3|) +
                  s * (|δ 2| * |δ 4| + |δ 3| ^ 2) = s * (Mdet - 1) := by
                dsimp [Mdet]; ring
              rw [hexp]; linarith [hs.1]
      have hsM : s * Mdet < Ddet / 2 := by
        have := (lt_div_iff₀ (by positivity : 0 < 2 * Mdet)).mp hs_det
        linarith
      have h1 := (abs_lt.mp (lt_of_le_of_lt hrem_bd hsM)).1
      dsimp [pertKkt]
      linarith
  set A := quad e u
  set B := δ 2 * u.1 ^ 2 + 2 * δ 3 * u.1 * u.2 + δ 4 * u.2 ^ 2
  have hA : qmin ≤ A := hq_min u hu
  have hB : |B| ≤ Bmax := hB_le u hu
  have hq_eq : quad (pertKkt e δ s) u = A + s * B := by simp [quad, pertKkt, A, B]; ring
  have hsB : |s * B| < qmin / 2 := by
    rw [abs_mul, abs_of_pos hs.1]
    have h1 : s * |B| ≤ s * Bmax := mul_le_mul_of_nonneg_left hB hs.1.le
    have h2 : s * Bmax < qmin / 2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * Bmax)).mp hs_q
      linarith
    linarith
  have hge : A + s * B ≥ qmin / 2 := by linarith [(abs_lt.mp hsB).1]
  have hA_pos : 0 < A := lt_of_lt_of_le hqmin_pos hA
  have hAsB_pos : 0 < A + s * B := lt_of_lt_of_le (by positivity) hge
  have hid : Real.sqrt (A + s * B) - Real.sqrt A - s * B / (2 * Real.sqrt A) =
      -(s ^ 2 * B ^ 2) / (2 * Real.sqrt A * (Real.sqrt (A + s * B) + Real.sqrt A) ^ 2) := by
    have hden1 : 0 < Real.sqrt (A + s * B) + Real.sqrt A := by positivity
    have hden2 : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
    have hsq1 : Real.sqrt (A + s * B) ^ 2 = A + s * B := Real.sq_sqrt hAsB_pos.le
    have hsq2 : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA_pos.le
    have hconj : Real.sqrt (A + s * B) - Real.sqrt A =
        s * B / (Real.sqrt (A + s * B) + Real.sqrt A) := by
      field_simp [hden1.ne']
      linear_combination hsq1 - hsq2
    rw [hconj]
    field_simp [hden1.ne', hden2.ne']
    linear_combination s * B * (hsq2 - hsq1)
  have hnonpos : -(s ^ 2 * B ^ 2) / (2 * Real.sqrt A * (Real.sqrt (A + s * B) + Real.sqrt A) ^ 2) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg
    · linarith [sq_nonneg (s * B)]
    · positivity
  have hlow_err : -(s ^ 2 * (Bmax ^ 2 / (2 * qmin * Real.sqrt qmin))) ≤
      -(s ^ 2 * B ^ 2) / (2 * Real.sqrt A * (Real.sqrt (A + s * B) + Real.sqrt A) ^ 2) := by
    have hden_ge : 2 * qmin * Real.sqrt qmin ≤ 2 * Real.sqrt A * (Real.sqrt (A + s * B) + Real.sqrt A) ^ 2 := by
      have h1 : Real.sqrt qmin ≤ Real.sqrt A := Real.sqrt_le_sqrt hA
      have h2 : A ≤ (Real.sqrt (A + s * B) + Real.sqrt A) ^ 2 := by
        have h3 : Real.sqrt A ≤ Real.sqrt (A + s * B) + Real.sqrt A := by linarith [Real.sqrt_nonneg (A + s * B)]
        calc A = Real.sqrt A ^ 2 := (Real.sq_sqrt hA_pos.le).symm
          _ ≤ (Real.sqrt (A + s * B) + Real.sqrt A) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg A) h3 2
      nlinarith [Real.sqrt_pos.mpr hqmin_pos, hA_pos]
    have hB2 : B ^ 2 ≤ Bmax ^ 2 := by
      rw [← sq_abs B]
      exact pow_le_pow_left₀ (abs_nonneg B) hB 2
    have hfrac : s ^ 2 * B ^ 2 / (2 * Real.sqrt A * (Real.sqrt (A + s * B) + Real.sqrt A) ^ 2) ≤
        s ^ 2 * Bmax ^ 2 / (2 * qmin * Real.sqrt qmin) := by
      calc s ^ 2 * B ^ 2 / (2 * Real.sqrt A * (Real.sqrt (A + s * B) + Real.sqrt A) ^ 2)
          ≤ s ^ 2 * Bmax ^ 2 / (2 * Real.sqrt A * (Real.sqrt (A + s * B) + Real.sqrt A) ^ 2) :=
            div_le_div_of_nonneg_right (by gcongr) (by positivity)
        _ ≤ s ^ 2 * Bmax ^ 2 / (2 * qmin * Real.sqrt qmin) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    linarith [show -(s ^ 2 * B ^ 2) / (2 * Real.sqrt A * (Real.sqrt (A + s * B) + Real.sqrt A) ^ 2) =
      -(s ^ 2 * B ^ 2 / (2 * Real.sqrt A * (Real.sqrt (A + s * B) + Real.sqrt A) ^ 2)) by ring,
      show s ^ 2 * (Bmax ^ 2 / (2 * qmin * Real.sqrt qmin)) = s ^ 2 * Bmax ^ 2 / (2 * qmin * Real.sqrt qmin) by ring]
  have hE_diff : hE (pertKkt e δ s) u - hE e u =
      s * (δ 0 * u.1 + δ 1 * u.2) + (Real.sqrt (A + s * B) - Real.sqrt A) := by
    dsimp [hE]; rw [hq_eq]; simp only [pertKkt, dot]; ring
  have hL_eq' : Ldelta e δ u = δ 0 * u.1 + δ 1 * u.2 + B / (2 * Real.sqrt A) := rfl
  refine ⟨hp_pos, ?_, ?_⟩
  · rw [hE_diff, hL_eq']
    linarith [hid, hnonpos, show s * (δ 0 * u.1 + δ 1 * u.2 + B / (2 * Real.sqrt A)) =
      s * (δ 0 * u.1 + δ 1 * u.2) + s * B / (2 * Real.sqrt A) by ring]
  · rw [hE_diff, hL_eq']
    linarith [hid, hlow_err, show s * (δ 0 * u.1 + δ 1 * u.2 + B / (2 * Real.sqrt A)) =
      s * (δ 0 * u.1 + δ 1 * u.2) + s * B / (2 * Real.sqrt A) by ring]

private lemma best_imp_zero_in_convexHull (t : Triangle) {e : Ellipse} (he : positive e) (d : ℝ)
    (hd : 0 < d) (hw : within t e d)
    (hmin : ∀ f, positive f → ∀ r, within t f r → d ≤ r) :
    (0 : Fin 5 → ℝ) ∈ convexHull ℝ (SkktSet t e d) := by
  let Uplus : Set Point := UplusSet t e d
  let Uminus : Set Point := UminusSet t e d
  let Skkt : Set (Fin 5 → ℝ) := SkktSet t e d
  have hphi_cont : ContinuousOn (phiKKT e) { u : Point | unitVec u } := by
    have hq_cont : Continuous (fun u : Point => quad e u) := by unfold quad; fun_prop
    have hq_ne : ∀ u ∈ { u : Point | unitVec u }, 2 * Real.sqrt (quad e u) ≠ 0 := fun u hu =>
      (mul_pos two_pos (Real.sqrt_pos.mpr (quad_pos_of_unit he hu))).ne'
    have hq_ne1 : ∀ u ∈ { u : Point | unitVec u }, Real.sqrt (quad e u) ≠ 0 := fun u hu =>
      (Real.sqrt_pos.mpr (quad_pos_of_unit he hu)).ne'
    rw [continuousOn_iff_continuous_domRestrict]
    apply continuous_pi
    intro i; fin_cases i
    · exact continuous_fst.comp continuous_subtype_val
    · exact continuous_snd.comp continuous_subtype_val
    · exact (continuous_fst.comp continuous_subtype_val |>.pow 2).div
        (continuous_const.mul ((hq_cont.comp continuous_subtype_val).sqrt))
        fun u => hq_ne u.1 u.2
    · exact ((continuous_fst.comp continuous_subtype_val).mul (continuous_snd.comp continuous_subtype_val)).div
        ((hq_cont.comp continuous_subtype_val).sqrt)
        fun u => hq_ne1 u.1 u.2
    · exact (continuous_snd.comp continuous_subtype_val |>.pow 2).div
        (continuous_const.mul ((hq_cont.comp continuous_subtype_val).sqrt))
        fun u => hq_ne u.1 u.2
  have hUplus_comp : IsCompact Uplus := by
    have hcl : IsClosed Uplus :=
      (isClosed_eq (by change Continuous (fun u : Point => u.1 * u.1 + u.2 * u.2); fun_prop) continuous_const).inter
        (isClosed_eq ((continuous_error_on_pair t).comp (continuous_const.prodMk continuous_id)) continuous_const)
    exact IsCompact.of_isClosed_subset isCompact_unitCircle hcl (fun _ h => h.1)
  have hUminus_comp : IsCompact Uminus := by
    have hcl : IsClosed Uminus :=
      (isClosed_eq (by change Continuous (fun u : Point => u.1 * u.1 + u.2 * u.2); fun_prop) continuous_const).inter
        (isClosed_eq ((continuous_error_on_pair t).comp (continuous_const.prodMk continuous_id)) continuous_const)
    exact IsCompact.of_isClosed_subset isCompact_unitCircle hcl (fun _ h => h.1)
  have hSkkt_comp : IsCompact Skkt :=
    (hUplus_comp.image_of_continuousOn (hphi_cont.mono (fun _ h => h.1))).union
      (hUminus_comp.image_of_continuousOn ((hphi_cont.mono (fun _ h => h.1)).neg))
  have hSkkt_ne : Skkt.Nonempty := by
    obtain ⟨u, hu, hmax⟩ := exists_maxErr t e
    have h1 : maxErr t e ≤ d := (within_iff_maxErr_le t e d).mp hw
    have h2 : d ≤ maxErr t e :=
      hmin e he (maxErr t e) ((within_iff_maxErr_le t e (maxErr t e)).mpr (le_refl _))
    have hmax' : |error t e u| = d := hmax.trans (le_antisymm h1 h2)
    rw [abs_eq hd.le] at hmax'
    rcases hmax' with h1 | h2
    · exact ⟨phiKKT e u, Or.inl ⟨u, ⟨hu, h1⟩, rfl⟩⟩
    · exact ⟨-phiKKT e u, Or.inr ⟨u, ⟨hu, h2⟩, rfl⟩⟩
  have hconv_comp : IsCompact (convexHull ℝ Skkt) := by
    let Pset := stdSimplex ℝ (Fin 6) ×ˢ (Set.univ : Set (Fin 6 → Skkt))
    haveI : CompactSpace Skkt := isCompact_iff_compactSpace.mp hSkkt_comp
    have hP_comp : IsCompact Pset := (isCompact_stdSimplex ℝ (Fin 6)).prod isCompact_univ
    let f_comb : (Fin 6 → ℝ) × (Fin 6 → Skkt) → (Fin 5 → ℝ) :=
      fun p => ∑ i : Fin 6, p.1 i • (p.2 i : Fin 5 → ℝ)
    have hf_cont : Continuous f_comb :=
      continuous_finsetSum Finset.univ fun i _ =>
        ((continuous_apply i).comp continuous_fst).smul
          (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
    have himg : convexHull ℝ Skkt = f_comb '' Pset := by
      apply Set.Subset.antisymm
      · intro x hx
        rw [convexHull_eq_union] at hx
        simp only [Set.mem_iUnion, exists_prop] at hx
        rcases hx with ⟨F, hF_sub, hF_ind, hxF⟩
        have hF_card : F.card ≤ 6 := by
          have h1 : Fintype.card ↥F ≤ Module.finrank ℝ ↥(vectorSpan ℝ (Set.range ((↑) : F → Fin 5 → ℝ))) + 1 :=
            hF_ind.card_le_finrank_succ
          have h2 : Module.finrank ℝ ↥(vectorSpan ℝ (Set.range ((↑) : F → Fin 5 → ℝ))) ≤
              Module.finrank ℝ (Fin 5 → ℝ) := Submodule.finrank_le _
          have h3 : Module.finrank ℝ (Fin 5 → ℝ) = 5 := Module.finrank_fin_fun ℝ
          have h4 : Fintype.card ↥F = F.card := Fintype.card_coe F
          omega
        rw [Finset.mem_convexHull'] at hxF
        rcases hxF with ⟨w, hw0, hw1, hwx⟩
        by_cases hF0 : F = ∅
        · simp [hF0] at hw1
        · obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hF0
          let emb := F.equivFin
          let g : Fin 6 → (Fin 5 → ℝ) := fun i =>
            if h : (i : ℕ) < F.card then (emb.symm ⟨i, h⟩ : Fin 5 → ℝ) else x0
          let w6 : Fin 6 → ℝ := fun i =>
            if h : (i : ℕ) < F.card then w (emb.symm ⟨i, h⟩ : Fin 5 → ℝ) else 0
          have hg_mem : ∀ i : Fin 6, g i ∈ Skkt := fun i => by
            dsimp [g]; split_ifs with h
            · exact hF_sub (emb.symm ⟨i, h⟩).2
            · exact hF_sub hx0
          have hsum_gen : ∀ {α : Type} [AddCommMonoid α] (φ : (Fin 5 → ℝ) → α),
              (∑ i : Fin 6, if h : (i : ℕ) < F.card then φ (emb.symm ⟨i, h⟩ : Fin 5 → ℝ) else 0) =
                ∑ y ∈ F, φ y := by
            intro α _ φ
            have hite : ∀ i : Fin 6,
                (if h : (i : ℕ) < F.card then φ (emb.symm ⟨i, h⟩ : Fin 5 → ℝ) else 0) =
                if (i : ℕ) < F.card then
                  (if h : (i : ℕ) < F.card then φ (emb.symm ⟨i, h⟩ : Fin 5 → ℝ) else 0)
                else 0 := fun i => by
              by_cases h : (i : ℕ) < F.card <;> simp [h]
            rw [Finset.sum_congr rfl (fun i _ => hite i), ← Finset.sum_filter]
            have hset : Finset.univ.filter (fun j : Fin 6 => (j : ℕ) < F.card) =
                (Finset.univ : Finset (Fin F.card)).image (Fin.castLE hF_card) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              exact ⟨fun h => ⟨⟨i, h⟩, rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt⟩
            rw [hset, Finset.sum_image (fun a _ b _ hab => Fin.castLE_injective hF_card hab)]
            have hsimp : (∑ j : Fin F.card,
                if h : ((Fin.castLE hF_card j : Fin 6) : ℕ) < F.card then
                  φ (emb.symm ⟨(Fin.castLE hF_card j : Fin 6), h⟩ : Fin 5 → ℝ)
                else 0) = ∑ j : Fin F.card, φ (emb.symm j : Fin 5 → ℝ) := by
              congr 1; ext j
              split_ifs with h
              · rfl
              · exact absurd j.isLt h
            rw [hsimp, Fintype.sum_equiv emb.symm (fun j => φ (emb.symm j).1) (fun y => φ y.1) (fun _ => rfl)]
            exact Finset.sum_coe_sort F (fun y => φ y)
          refine ⟨(w6, fun i => ⟨g i, hg_mem i⟩), ⟨⟨fun i => ?_, ?_⟩, Set.mem_univ _⟩, ?_⟩
          · dsimp [w6]; split_ifs with h
            · exact hw0 _ (emb.symm ⟨i, h⟩).2
            · exact le_refl 0
          · dsimp [w6]; rw [hsum_gen w, hw1]
          · dsimp [f_comb, w6, g]
            have hsmul : ∀ i : Fin 6,
                (if h : (i : ℕ) < F.card then w (emb.symm ⟨i, h⟩ : Fin 5 → ℝ) else 0) •
                  (if h : (i : ℕ) < F.card then (emb.symm ⟨i, h⟩ : Fin 5 → ℝ) else x0) =
                if h : (i : ℕ) < F.card then
                  w (emb.symm ⟨i, h⟩ : Fin 5 → ℝ) • (emb.symm ⟨i, h⟩ : Fin 5 → ℝ)
                else 0 := fun i => by split_ifs <;> simp
            rw [Finset.sum_congr rfl (fun i _ => hsmul i)]
            rw [hsum_gen (fun y => w y • y), hwx]
      · rintro x ⟨⟨w, g⟩, ⟨hw, _⟩, rfl⟩
        exact (convex_convexHull ℝ Skkt).sum_mem (fun i _ => hw.1 i) hw.2
          (fun i _ => subset_convexHull ℝ Skkt (g i).2)
    rw [himg]
    exact hP_comp.image hf_cont
  have h0_mem : (0 : Fin 5 → ℝ) ∈ convexHull ℝ Skkt := by
    by_contra h0
    obtain ⟨L, u_sep, hL0, hLS⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ Skkt) hconv_comp.isClosed h0
    rw [map_zero] at hL0
    let δ : Fin 5 → ℝ := fun i => -L (Pi.single i 1)
    have hL_eq : ∀ x : Fin 5 → ℝ, L x = -(∑ i : Fin 5, δ i * x i) := by
      intro x
      have hx : x = ∑ i : Fin 5, x i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      simp only [map_smul, smul_eq_mul, δ]
      rw [← Finset.sum_neg_distrib]
      congr 1; ext i; ring
    have hUplus_neg : ∀ u ∈ Uplus, Ldelta e δ u < 0 := by
      intro u hu
      have h1 := lt_trans hL0 (hLS (phiKKT e u) (subset_convexHull ℝ Skkt (Or.inl ⟨u, hu, rfl⟩)))
      rw [hL_eq, sum_mul_phiKKT] at h1
      linarith
    have hUminus_pos : ∀ v ∈ Uminus, 0 < Ldelta e δ v := by
      intro v hv
      have h1 := lt_trans hL0 (hLS (-phiKKT e v) (subset_convexHull ℝ Skkt (Or.inr ⟨v, hv, rfl⟩)))
      rw [hL_eq] at h1
      have hsum : (∑ i : Fin 5, δ i * (-phiKKT e v) i) = -Ldelta e δ v := by
        rw [← sum_mul_phiKKT e δ v, ← Finset.sum_neg_distrib]
        congr 1; ext i; simp [Pi.neg_apply]
      rw [hsum, neg_neg] at h1
      exact h1
    let pert : ℝ → Ellipse := pertKkt e δ
    have hq_cont : ContinuousOn (quad e) { u : Point | unitVec u } :=
      (by unfold quad; fun_prop : Continuous _).continuousOn
    obtain ⟨u_qmin, hu_qmin, hq_min⟩ := isCompact_unitCircle.exists_isMinOn unitCircle_nonempty hq_cont
    set qmin := quad e u_qmin
    have hqmin_pos : 0 < qmin := quad_pos_of_unit he hu_qmin
    -- Continuous extension of Ldelta e δ on all of Point using max (quad e u) (qmin / 2)
    let Lsafe : Point → ℝ := fun u =>
      δ 0 * u.1 + δ 1 * u.2 +
        (δ 2 * u.1 ^ 2 + 2 * δ 3 * u.1 * u.2 + δ 4 * u.2 ^ 2) /
          (2 * Real.sqrt (max (quad e u) (qmin / 2)))
    have hLsafe_cont : Continuous Lsafe := by
      have hq_c : Continuous (quad e) := by unfold quad; fun_prop
      have hden_c : Continuous (fun u : Point => 2 * Real.sqrt (max (quad e u) (qmin / 2))) :=
        continuous_const.mul ((hq_c.max continuous_const).sqrt)
      have hne0 : ∀ u : Point, 2 * Real.sqrt (max (quad e u) (qmin / 2)) ≠ 0 := fun u => by
        have : 0 < max (quad e u) (qmin / 2) := lt_of_lt_of_le (by positivity) (le_max_right _ _)
        positivity
      have hnum_c : Continuous (fun u : Point => δ 2 * u.1 ^ 2 + 2 * δ 3 * u.1 * u.2 + δ 4 * u.2 ^ 2) := by
        fun_prop
      have hlin_c : Continuous (fun u : Point => δ 0 * u.1 + δ 1 * u.2) := by fun_prop
      exact hlin_c.add (hnum_c.div hden_c hne0)
    have hLsafe_eq : ∀ u, unitVec u → Lsafe u = Ldelta e δ u := fun u hu => by
      simp only [Lsafe, Ldelta]
      rw [max_eq_left (by have hle : quad e u_qmin ≤ quad e u := hq_min hu; linarith)]
    let Bmax := |δ 2| + 2 * |δ 3| + |δ 4| + 1
    have hB_le : ∀ u, unitVec u → |δ 2 * u.1 ^ 2 + 2 * δ 3 * u.1 * u.2 + δ 4 * u.2 ^ 2| ≤ Bmax := by
      intro u hu
      have h1 : u.1 ^ 2 + u.2 ^ 2 = 1 := by simpa [unitVec, dot, sq] using hu
      have hx : u.1 ^ 2 ≤ 1 := by linarith [sq_nonneg u.2]
      have hy : u.2 ^ 2 ≤ 1 := by linarith [sq_nonneg u.1]
      have hxy : |u.1 * u.2| ≤ 1 := by
        have := abs_mul u.1 u.2
        nlinarith [sq_abs u.1, sq_abs u.2, (sq_le_one_iff_abs_le_one u.1).mp hx, (sq_le_one_iff_abs_le_one u.2).mp hy]
      calc |δ 2 * u.1 ^ 2 + 2 * δ 3 * u.1 * u.2 + δ 4 * u.2 ^ 2|
          ≤ |δ 2 * u.1 ^ 2| + |2 * δ 3 * u.1 * u.2| + |δ 4 * u.2 ^ 2| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ = |δ 2| * u.1 ^ 2 + 2 * |δ 3| * |u.1 * u.2| + |δ 4| * u.2 ^ 2 := by
            rw [show 2 * δ 3 * u.1 * u.2 = (2 * δ 3) * (u.1 * u.2) by ring,
              abs_mul (δ 2), abs_of_nonneg (sq_nonneg u.1),
              abs_mul (2 * δ 3), abs_mul 2 (δ 3), show |(2 : ℝ)| = 2 by norm_num,
              abs_mul (δ 4), abs_of_nonneg (sq_nonneg u.2)]
        _ ≤ |δ 2| * 1 + 2 * |δ 3| * 1 + |δ 4| * 1 := by gcongr
        _ ≤ Bmax := by dsimp [Bmax]; linarith
    let Lmax_unit := |δ 0| + |δ 1| + Bmax / (2 * Real.sqrt qmin) + 1
    have hL_bd : ∀ u, unitVec u → |Ldelta e δ u| ≤ Lmax_unit := by
      intro u hu
      have h1 : u.1 ^ 2 + u.2 ^ 2 = 1 := by simpa [unitVec, dot, sq] using hu
      have hu1 : |u.1| ≤ 1 := (sq_le_one_iff_abs_le_one u.1).mp (by linarith [sq_nonneg u.2])
      have hu2 : |u.2| ≤ 1 := (sq_le_one_iff_abs_le_one u.2).mp (by linarith [sq_nonneg u.1])
      have hqu : qmin ≤ quad e u := hq_min hu
      have hsq : Real.sqrt qmin ≤ Real.sqrt (quad e u) := Real.sqrt_le_sqrt hqu
      have hden : 2 * Real.sqrt qmin ≤ 2 * Real.sqrt (quad e u) := by linarith
      have hfrac : |δ 2 * u.1 ^ 2 + 2 * δ 3 * u.1 * u.2 + δ 4 * u.2 ^ 2| / (2 * Real.sqrt (quad e u)) ≤
          Bmax / (2 * Real.sqrt qmin) := by
        calc |δ 2 * u.1 ^ 2 + 2 * δ 3 * u.1 * u.2 + δ 4 * u.2 ^ 2| / (2 * Real.sqrt (quad e u))
            ≤ Bmax / (2 * Real.sqrt (quad e u)) :=
              div_le_div_of_nonneg_right (hB_le u hu) (by positivity)
          _ ≤ Bmax / (2 * Real.sqrt qmin) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      dsimp [Ldelta, Lmax_unit]
      calc |δ 0 * u.1 + δ 1 * u.2 + (δ 2 * u.1 ^ 2 + 2 * δ 3 * u.1 * u.2 + δ 4 * u.2 ^ 2) / (2 * Real.sqrt (quad e u))|
          ≤ |δ 0 * u.1| + |δ 1 * u.2| + |(δ 2 * u.1 ^ 2 + 2 * δ 3 * u.1 * u.2 + δ 4 * u.2 ^ 2) / (2 * Real.sqrt (quad e u))| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ = |δ 0| * |u.1| + |δ 1| * |u.2| + |δ 2 * u.1 ^ 2 + 2 * δ 3 * u.1 * u.2 + δ 4 * u.2 ^ 2| / (2 * Real.sqrt (quad e u)) := by
            rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg _))]
        _ ≤ |δ 0| * 1 + |δ 1| * 1 + Bmax / (2 * Real.sqrt qmin) := by gcongr
        _ ≤ |δ 0| + |δ 1| + Bmax / (2 * Real.sqrt qmin) + 1 := by linarith
    have hBmax_pos : 0 < Bmax := by positivity
    have hpert_bounds := kkt_pert_bounds he δ qmin Bmax hqmin_pos hBmax_pos hq_min hB_le
    obtain ⟨s₀, hs₀, hpert⟩ := hpert_bounds
    have hupper_pert : ∃ s₁ > 0, ∀ s ∈ Set.Ioo 0 s₁, ∀ u, unitVec u → error t (pert s) u < d := by
      by_cases hU : Uplus.Nonempty
      · have hL_contU : ContinuousOn (Ldelta e δ) Uplus :=
          (hLsafe_cont.continuousOn).congr (fun u hu => (hLsafe_eq u hu.1).symm)
        obtain ⟨u0, hu0, hLmax⟩ := hUplus_comp.exists_isMaxOn hU hL_contU
        let c1 := -Ldelta e δ u0 / 2
        have hc1 : 0 < c1 := by dsimp [c1]; linarith [hUplus_neg u0 hu0]
        let S_away := { u : Point | unitVec u ∧ -c1 ≤ Lsafe u }
        have hS_away_comp : IsCompact S_away :=
          IsCompact.of_isClosed_subset isCompact_unitCircle
            ((isClosed_eq (by change Continuous (fun u : Point => u.1 * u.1 + u.2 * u.2); fun_prop) continuous_const).inter
              (isClosed_Ici.preimage hLsafe_cont)) (fun _ h => h.1)
        obtain ⟨η, hη, hη_bd⟩ : ∃ η > 0, ∀ u ∈ S_away, error t e u ≤ d - η := by
          by_cases hne : S_away.Nonempty
          · have hcont : ContinuousOn (fun u => error t e u) S_away :=
              ((continuous_error_on_pair t).comp (continuous_const.prodMk continuous_id)).continuousOn
            obtain ⟨ua, hua, hmax⟩ := hS_away_comp.exists_isMaxOn hne hcont
            have hlt : error t e ua < d := by
              refine lt_of_le_of_ne (abs_le.mp (hw.2 ua hua.1)).2 ?_
              intro heq
              have h1 : ua ∈ Uplus := ⟨hua.1, heq⟩
              have h2 : Ldelta e δ ua ≤ Ldelta e δ u0 := hLmax h1
              have h3 := hua.2
              rw [hLsafe_eq ua hua.1] at h3
              dsimp [c1] at hc1 h3
              linarith
            exact ⟨d - error t e ua, by linarith, fun u hu => by have hle : error t e u ≤ error t e ua := hmax hu; linarith⟩
          · rw [Set.not_nonempty_iff_eq_empty] at hne
            exact ⟨1, one_pos, fun u hu => by simp [hne] at hu⟩
        refine ⟨min s₀ (η / (2 * Lmax_unit)), lt_min hs₀ (by positivity), fun s hs u hu => ?_⟩
        have hs0 : s ∈ Set.Ioo 0 s₀ := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
        have hup := (hpert s hs0 u hu).2.1
        dsimp [pert]; rw [error_eq]
        by_cases hL : -c1 ≤ Lsafe u
        · have h1 := hη_bd u ⟨hu, hL⟩
          have h2 : s * Ldelta e δ u ≤ s * Lmax_unit :=
            mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hL_bd u hu)) hs.1.le
          have h3 : s * Lmax_unit < η / 2 := by
            have := lt_of_lt_of_le hs.2 (min_le_right _ _)
            rw [lt_div_iff₀ (by positivity)] at this; linarith
          rw [error_eq] at h1; linarith
        · push Not at hL
          rw [hLsafe_eq u hu] at hL
          have h1 := (abs_le.mp (hw.2 u hu)).2
          rw [error_eq] at h1
          have h2 : s * Ldelta e δ u < 0 := mul_neg_of_pos_of_neg hs.1 (by linarith)
          linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hU
        have hlt_all : ∀ u, unitVec u → error t e u < d := fun u hu =>
          lt_of_le_of_ne (abs_le.mp (hw.2 u hu)).2 (fun heq => by
            have : u ∈ Uplus := ⟨hu, heq⟩; simp [hU] at this)
        have hcont : ContinuousOn (fun u => error t e u) { u : Point | unitVec u } :=
          ((continuous_error_on_pair t).comp (continuous_const.prodMk continuous_id)).continuousOn
        obtain ⟨ua, hua, hmax⟩ := isCompact_unitCircle.exists_isMaxOn unitCircle_nonempty hcont
        let η := d - error t e ua
        have hη : 0 < η := sub_pos.mpr (hlt_all ua hua)
        refine ⟨min s₀ (η / (2 * Lmax_unit)), lt_min hs₀ (by positivity), fun s hs u hu => ?_⟩
        have hs0 : s ∈ Set.Ioo 0 s₀ := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
        have hup := (hpert s hs0 u hu).2.1
        have h1 : error t e u ≤ d - η := by
          have hle : error t e u ≤ error t e ua := hmax hu
          dsimp [η]; linarith
        have h2 : s * Ldelta e δ u ≤ s * Lmax_unit :=
          mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hL_bd u hu)) hs.1.le
        have h3 : s * Lmax_unit < η / 2 := by
          have := lt_of_lt_of_le hs.2 (min_le_right _ _)
          rw [lt_div_iff₀ (by positivity)] at this; linarith
        dsimp [pert]; rw [error_eq] at h1 ⊢; linarith
    have hlower_pert : ∃ s₂ > 0, ∀ s ∈ Set.Ioo 0 s₂, ∀ u, unitVec u → -d < error t (pert s) u := by
      let C2 := Bmax ^ 2 / (2 * qmin * Real.sqrt qmin) + 1
      have hC2 : 0 < C2 := by positivity
      by_cases hU : Uminus.Nonempty
      · have hL_contU : ContinuousOn (Ldelta e δ) Uminus :=
          (hLsafe_cont.continuousOn).congr (fun u hu => (hLsafe_eq u hu.1).symm)
        obtain ⟨u0, hu0, hLmin⟩ := hUminus_comp.exists_isMinOn hU hL_contU
        let c2 := Ldelta e δ u0 / 2
        have hc2 : 0 < c2 := by dsimp [c2]; linarith [hUminus_pos u0 hu0]
        let S_away := { u : Point | unitVec u ∧ Lsafe u ≤ c2 }
        have hS_away_comp : IsCompact S_away :=
          IsCompact.of_isClosed_subset isCompact_unitCircle
            ((isClosed_eq (by change Continuous (fun u : Point => u.1 * u.1 + u.2 * u.2); fun_prop) continuous_const).inter
              (isClosed_Iic.preimage hLsafe_cont)) (fun _ h => h.1)
        obtain ⟨η, hη, hη_bd⟩ : ∃ η > 0, ∀ u ∈ S_away, -d + η ≤ error t e u := by
          by_cases hne : S_away.Nonempty
          · have hcont : ContinuousOn (fun u => error t e u) S_away :=
              ((continuous_error_on_pair t).comp (continuous_const.prodMk continuous_id)).continuousOn
            obtain ⟨ua, hua, hmin_err⟩ := hS_away_comp.exists_isMinOn hne hcont
            have hgt : -d < error t e ua := by
              refine lt_of_le_of_ne (abs_le.mp (hw.2 ua hua.1)).1 ?_
              intro heq
              have h1 : ua ∈ Uminus := ⟨hua.1, heq.symm⟩
              have h2 : Ldelta e δ u0 ≤ Ldelta e δ ua := hLmin h1
              have h3 := hua.2
              rw [hLsafe_eq ua hua.1] at h3
              dsimp [c2] at hc2 h3
              linarith
            exact ⟨error t e ua + d, by linarith, fun u hu => by have hle : error t e ua ≤ error t e u := hmin_err hu; linarith⟩
          · rw [Set.not_nonempty_iff_eq_empty] at hne
            exact ⟨1, one_pos, fun u hu => by simp [hne] at hu⟩
        refine ⟨min s₀ (min (c2 / C2) (min 1 (η / (2 * (Lmax_unit + C2))))),
            lt_min hs₀ (lt_min (by positivity) (lt_min one_pos (by positivity))), fun s hs u hu => ?_⟩
        have hs0 : s ∈ Set.Ioo 0 s₀ := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
        have hlo := (hpert s hs0 u hu).2.2
        have hC2_ge : Bmax ^ 2 / (2 * qmin * Real.sqrt qmin) ≤ C2 := by dsimp [C2]; linarith
        have hs1 : s < 1 := lt_of_lt_of_le hs.2 (min_le_right _ _ |>.trans (min_le_right _ _ |>.trans (min_le_left _ _)))
        have hs_c2 : s < c2 / C2 := lt_of_lt_of_le hs.2 (min_le_right _ _ |>.trans (min_le_left _ _))
        have hs_eta : s < η / (2 * (Lmax_unit + C2)) :=
          lt_of_lt_of_le hs.2 (min_le_right _ _ |>.trans (min_le_right _ _ |>.trans (min_le_right _ _)))
        by_cases hL : Lsafe u ≤ c2
        · have h1 := hη_bd u ⟨hu, hL⟩
          have h2 : -(s * Lmax_unit) ≤ s * Ldelta e δ u := by
            have := (abs_le.mp (hL_bd u hu)).1
            nlinarith [hs.1]
          have h3 : s ^ 2 * (Bmax ^ 2 / (2 * qmin * Real.sqrt qmin)) ≤ s * C2 := by
            have : s ^ 2 ≤ s := by nlinarith [hs.1, hs1]
            calc s ^ 2 * (Bmax ^ 2 / (2 * qmin * Real.sqrt qmin))
                ≤ s * (Bmax ^ 2 / (2 * qmin * Real.sqrt qmin)) :=
                  mul_le_mul_of_nonneg_right this (by positivity)
              _ ≤ s * C2 := mul_le_mul_of_nonneg_left hC2_ge hs.1.le
          have h4 : s * (Lmax_unit + C2) < η / 2 := by
            rw [lt_div_iff₀ (by positivity)] at hs_eta; linarith
          dsimp [pert]; rw [error_eq] at h1 ⊢; linarith
        · push Not at hL
          rw [hLsafe_eq u hu] at hL
          have h1 := (abs_le.mp (hw.2 u hu)).1
          have hs_bd : s * C2 < c2 := by rw [lt_div_iff₀ hC2] at hs_c2; linarith
          have h3 : s ^ 2 * (Bmax ^ 2 / (2 * qmin * Real.sqrt qmin)) ≤ s * s * C2 := by
            calc s ^ 2 * (Bmax ^ 2 / (2 * qmin * Real.sqrt qmin))
                ≤ s ^ 2 * C2 := mul_le_mul_of_nonneg_left hC2_ge (sq_nonneg s)
              _ = s * s * C2 := by ring
          have h4a : s * c2 < s * Ldelta e δ u := mul_lt_mul_of_pos_left hL hs.1
          have h4b : s * (s * C2) < s * c2 := mul_lt_mul_of_pos_left hs_bd hs.1
          have h4 : s * Ldelta e δ u - s ^ 2 * (Bmax ^ 2 / (2 * qmin * Real.sqrt qmin)) > 0 := by
            linarith [h3, h4a, h4b]
          dsimp [pert]; rw [error_eq] at h1 ⊢; linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hU
        have hgt_all : ∀ u, unitVec u → -d < error t e u := fun u hu =>
          lt_of_le_of_ne (abs_le.mp (hw.2 u hu)).1 (fun heq => by
            have : u ∈ Uminus := ⟨hu, heq.symm⟩; simp [hU] at this)
        have hcont : ContinuousOn (fun u => error t e u) { u : Point | unitVec u } :=
          ((continuous_error_on_pair t).comp (continuous_const.prodMk continuous_id)).continuousOn
        obtain ⟨ua, hua, hmin_err⟩ := isCompact_unitCircle.exists_isMinOn unitCircle_nonempty hcont
        let η := error t e ua + d
        have hη : 0 < η := by linarith [hgt_all ua hua]
        refine ⟨min s₀ (min 1 (η / (2 * (Lmax_unit + C2)))),
            lt_min hs₀ (lt_min one_pos (by positivity)), fun s hs u hu => ?_⟩
        have hs0 : s ∈ Set.Ioo 0 s₀ := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
        have hlo := (hpert s hs0 u hu).2.2
        have hs1 : s < 1 := lt_of_lt_of_le hs.2 (min_le_right _ _ |>.trans (min_le_left _ _))
        have hs_eta : s < η / (2 * (Lmax_unit + C2)) :=
          lt_of_lt_of_le hs.2 (min_le_right _ _ |>.trans (min_le_right _ _))
        have h1 : -d + η ≤ error t e u := by
          have hle : error t e ua ≤ error t e u := hmin_err hu
          dsimp [η]; linarith
        have h2 : -(s * Lmax_unit) ≤ s * Ldelta e δ u := by
          have := (abs_le.mp (hL_bd u hu)).1; nlinarith [hs.1]
        have hC2_ge : Bmax ^ 2 / (2 * qmin * Real.sqrt qmin) ≤ C2 := by dsimp [C2]; linarith
        have h3 : s ^ 2 * (Bmax ^ 2 / (2 * qmin * Real.sqrt qmin)) ≤ s * C2 := by
          have : s ^ 2 ≤ s := by nlinarith [hs.1, hs1]
          calc s ^ 2 * (Bmax ^ 2 / (2 * qmin * Real.sqrt qmin))
              ≤ s * (Bmax ^ 2 / (2 * qmin * Real.sqrt qmin)) :=
                mul_le_mul_of_nonneg_right this (by positivity)
            _ ≤ s * C2 := mul_le_mul_of_nonneg_left hC2_ge hs.1.le
        have h4 : s * (Lmax_unit + C2) < η / 2 := by
          rw [lt_div_iff₀ (by positivity)] at hs_eta; linarith
        dsimp [pert]; rw [error_eq] at h1 ⊢; linarith
    obtain ⟨s₁, hs₁, hup_s⟩ := hupper_pert
    obtain ⟨s₂, hs₂, hlo_s⟩ := hlower_pert
    let s := min s₀ (min s₁ s₂) / 2
    have hs_pos : 0 < s := by positivity
    have hs0' : s ∈ Set.Ioo 0 s₀ := ⟨hs_pos, by dsimp [s]; linarith [min_le_left s₀ (min s₁ s₂), hs₀]⟩
    have hs1' : s ∈ Set.Ioo 0 s₁ := ⟨hs_pos, by dsimp [s]; linarith [min_le_right s₀ (min s₁ s₂), min_le_left s₁ s₂, hs₁]⟩
    have hs2' : s ∈ Set.Ioo 0 s₂ := ⟨hs_pos, by dsimp [s]; linarith [min_le_right s₀ (min s₁ s₂), min_le_right s₁ s₂, hs₂]⟩
    have hpos_s : positive (pert s) := (hpert s hs0' (1, 0) (by simp [unitVec, dot])).1
    have hlt_d : maxErr t (pert s) < d := by
      obtain ⟨u, hu, hmax⟩ := exists_maxErr t (pert s)
      rw [← hmax, abs_lt]
      exact ⟨hlo_s s hs2' u hu, hup_s s hs1' u hu⟩
    have hw_s : within t (pert s) (maxErr t (pert s)) := (within_iff_maxErr_le t (pert s) _).mpr (le_refl _)
    linarith [hmin (pert s) hpos_s (maxErr t (pert s)) hw_s]
  exact h0_mem

private lemma kkt_card_eq_six {e : Ellipse} (he : positive e) {F : Finset (Fin 5 → ℝ)}
    (hF_ne_empty : F.Nonempty) (hF_card_le6 : F.card ≤ 6)
    (uOf : (Fin 5 → ℝ) → Point) (σOf : (Fin 5 → ℝ) → ℝ)
    (huOf_spec : ∀ x ∈ F, unitVec (uOf x) ∧ σOf x ≠ 0 ∧ x = σOf x • phiKKT e (uOf x))
    (huOf_inj : Set.InjOn uOf F)
    {w : (Fin 5 → ℝ) → ℝ} (hw_pos : ∀ x ∈ F, 0 < w x) (hwx : ∑ x ∈ F, w x • x = 0) :
    F.card = 6 := by
  have hle6 := hF_card_le6
  by_contra hne6
  have hle5 : F.card ≤ 5 := by omega
  obtain ⟨x0, hx0⟩ := hF_ne_empty
  let F' := F.erase x0
  have hF'_card : F'.card ≤ 4 := by
    dsimp [F']; have := Finset.card_erase_lt_of_mem hx0; omega
  -- Pick any 4 points on S^1 covering uOf '' F' and avoiding uOf x0 (if F'.card < 4, pad with arbitrary unit vectors != uOf x0)
  -- Actually, we only need Ldelta e δ to vanish on uOf '' F' AND be 0 at 4 - F'.card other distinct points ≠ uOf x0!
  -- Even simpler: find 5 distinct points on S^1 containing uOf '' F!
  -- Wait: uOf '' F has card ≤ 5, and if card ≤ 4, we can pick 4 - F'.card extra points on S^1 \ (uOf '' F)!
  have hextra : ∃ z : Fin 4 → Point, (∀ j, unitVec (z j)) ∧ Function.Injective z ∧
      (∀ x ∈ F', ∃ j, z j = uOf x) ∧ (∀ j, z j ≠ uOf x0) := by
    -- Since {θ ∈ [0, 2π)} is infinite and (angleOf '' (uOf '' F)) is finite, pick 4 - F'.card fresh angles!
    let usedAngles : Finset ℝ := F.image (fun x => angleOf (uOf x))
    have hfresh : ∀ n : ℕ, ∃ S_new : Finset ℝ, S_new.card = n ∧
        (∀ θ ∈ S_new, θ ∈ Set.Ico 0 (2 * Real.pi)) ∧ Disjoint S_new usedAngles := by
      intro n
      induction n with
      | zero => exact ⟨∅, rfl, fun _ h => by simp at h, Finset.disjoint_empty_left _⟩
      | succ n ih =>
        obtain ⟨Sn, hSn_card, hSn_mem, hSn_disj⟩ := ih
        have hinf : (Set.Ico (0 : ℝ) (2 * Real.pi)).Infinite :=
          Set.Ico_infinite (by linarith [Real.pi_pos])
        obtain ⟨θ, hθ_mem, hθ_notin⟩ := hinf.exists_notMem_finset (Sn ∪ usedAngles)
        refine ⟨insert θ Sn, by rw [Finset.card_insert_of_notMem (fun h => hθ_notin (Finset.mem_union_left _ h)), hSn_card], ?_, ?_⟩
        · intro φ hφ
          rcases Finset.mem_insert.mp hφ with rfl | hφ'
          · exact hθ_mem
          · exact hSn_mem φ hφ'
        · rw [Finset.disjoint_insert_left]
          exact ⟨fun h => hθ_notin (Finset.mem_union_right _ h), hSn_disj⟩
    obtain ⟨S_new, hSn_card, hSn_mem, hSn_disj⟩ := hfresh (4 - F'.card)
    let pts_F' : Finset Point := F'.image uOf
    let pts_new : Finset Point := S_new.image uAngle
    have hdisj_pts : Disjoint pts_F' pts_new := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rcases Finset.mem_image.mp hu1 with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hu2 with ⟨θ, hθ, hθu⟩
      have hmem_x := Finset.mem_of_mem_erase hx
      have h1 : angleOf (uOf x) ∈ usedAngles := Finset.mem_image_of_mem _ hmem_x
      have h2 : angleOf (uOf x) = θ := by
        rw [← hθu]
        exact uAngle_inj_Ico (angleOf_mem (unitVec_uAngle θ)) (hSn_mem θ hθ) (uAngle_angleOf (unitVec_uAngle θ))
      rw [h2] at h1
      exact Finset.disjoint_left.mp hSn_disj hθ h1
    have hcard_F' : pts_F'.card = F'.card :=
      Finset.card_image_of_injOn (huOf_inj.mono (Finset.erase_subset _ _))
    have hcard_new : pts_new.card = 4 - F'.card := by
      rw [← hSn_card]
      refine Finset.card_image_of_injOn fun a ha b hb heq =>
        uAngle_inj_Ico (hSn_mem a ha) (hSn_mem b hb) heq
    let Z := pts_F' ∪ pts_new
    have hZ_card : Z.card = 4 := by
      rw [Finset.card_union_of_disjoint hdisj_pts, hcard_F', hcard_new]; omega
    let embZ := Z.equivFin
    let z : Fin 4 → Point := fun j => (embZ.symm ⟨j.1, by rw [hZ_card]; exact j.2⟩ : Point)
    refine ⟨z, ?_, ?_, ?_, ?_⟩
    · intro j
      have hz_mem : z j ∈ Z := (embZ.symm ⟨j.1, by rw [hZ_card]; exact j.2⟩).2
      rcases Finset.mem_union.mp hz_mem with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨x, hx, hx_eq⟩
        rw [← hx_eq]
        exact (huOf_spec x (Finset.mem_of_mem_erase hx)).1
      · rcases Finset.mem_image.mp h2 with ⟨θ, _, hθ_eq⟩
        rw [← hθ_eq]
        exact unitVec_uAngle θ
    · intro a b hab
      have h1 : (embZ.symm ⟨a.1, by rw [hZ_card]; exact a.2⟩ : Point) =
          (embZ.symm ⟨b.1, by rw [hZ_card]; exact b.2⟩ : Point) := hab
      have h2 := embZ.symm.injective (Subtype.ext h1)
      exact Fin.ext (by simpa using congrArg Fin.val h2)
    · intro x hx
      have hxZ : uOf x ∈ Z := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
      let k := embZ ⟨uOf x, hxZ⟩
      refine ⟨⟨k.1, by rw [← hZ_card]; exact k.2⟩, ?_⟩
      dsimp only [z]
      exact congrArg Subtype.val (embZ.symm_apply_apply ⟨uOf x, hxZ⟩)
    · intro j heq
      have hz_mem : z j ∈ Z := (embZ.symm ⟨j.1, by rw [hZ_card]; exact j.2⟩).2
      rw [heq] at hz_mem
      rcases Finset.mem_union.mp hz_mem with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨x, hx, hux⟩
        have hmem_x := Finset.mem_of_mem_erase hx
        have hxeq : x = x0 := huOf_inj hmem_x hx0 hux
        rw [hxeq] at hx
        exact Finset.notMem_erase x0 F hx
      · rcases Finset.mem_image.mp h2 with ⟨θ, hθ, hθu⟩
        have h1 : angleOf (uOf x0) ∈ usedAngles := Finset.mem_image_of_mem _ hx0
        have h2 : angleOf (uOf x0) = θ := by
          rw [← hθu]
          exact uAngle_inj_Ico (angleOf_mem (unitVec_uAngle θ)) (hSn_mem θ hθ) (uAngle_angleOf (unitVec_uAngle θ))
        rw [h2] at h1
        exact Finset.disjoint_left.mp hSn_disj hθ h1
  obtain ⟨z, hz_unit, hz_inj, hz_cov, hz_ne⟩ := hextra
  obtain ⟨δ, hδ_ne, hδ_z⟩ := linear_vanish_at_four e z
  have hvan_x0 : Ldelta e δ (uOf x0) = 0 := by
    have hsum0 : (∑ x ∈ F, w x * σOf x * Ldelta e δ (uOf x)) = 0 := by
      have h1 : ∀ x ∈ F, w x * σOf x * Ldelta e δ (uOf x) = ∑ i : Fin 5, δ i * (w x • x) i := by
        intro x hx
        obtain ⟨_, _, hrx⟩ := huOf_spec x hx
        rw [← sum_mul_phiKKT e δ (uOf x), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hhrx := congrFun hrx i
        simp only [Pi.smul_apply, smul_eq_mul] at hhrx ⊢
        rw [hhrx]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.mul_sum]
      have hwx0 : (∑ x ∈ F, (w x • x) i) = 0 := by
        have h0 := congrFun hwx i
        simpa only [Finset.sum_apply, Pi.zero_apply] using h0
      rw [hwx0, mul_zero]
    rw [← Finset.add_sum_erase F _ hx0] at hsum0
    have hrest : ∑ x ∈ F', w x * σOf x * Ldelta e δ (uOf x) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      obtain ⟨j, hj⟩ := hz_cov x hx
      rw [← hj, hδ_z j, mul_zero]
    rw [hrest, add_zero] at hsum0
    have hw0_pos : w x0 ≠ 0 := (hw_pos x0 hx0).ne'
    have hσ_ne : σOf x0 ≠ 0 := (huOf_spec x0 hx0).2.1
    exact (mul_eq_zero.mp hsum0).resolve_left (mul_ne_zero hw0_pos hσ_ne)
  -- Now Ldelta e δ vanishes at 5 distinct unit vectors: z 0, z 1, z 2, z 3, uOf x0!
  let S5_pts : Finset Point := insert (uOf x0) (Finset.univ.image z)
  have hS5_card : S5_pts.card = 5 := by
    rw [Finset.card_insert_of_notMem (by
      intro h; rcases Finset.mem_image.mp h with ⟨j, _, hj⟩; exact hz_ne j hj)]
    rw [Finset.card_image_of_injective _ hz_inj, Finset.card_fin]
  let S5 : Finset ℝ := S5_pts.image angleOf
  have hS5_unit : ∀ u ∈ S5_pts, unitVec u := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact (huOf_spec x0 hx0).1
    · rcases Finset.mem_image.mp hu' with ⟨j, _, rfl⟩; exact hz_unit j
  have hS5_card' : S5.card = 5 := by
    rw [← hS5_card]
    exact Finset.card_image_of_injOn (angleOf_injOn.mono hS5_unit)
  have hS5_mem : ∀ θ ∈ S5, θ ∈ Set.Ico 0 (2 * Real.pi) := by
    intro θ hθ; rcases Finset.mem_image.mp hθ with ⟨u, hu, rfl⟩
    exact angleOf_mem (hS5_unit u hu)
  have hS5_zero : ∀ θ ∈ S5, Ldelta e δ (uAngle θ) = 0 := by
    intro θ hθ; rcases Finset.mem_image.mp hθ with ⟨u, hu, rfl⟩
    rw [uAngle_angleOf (hS5_unit u hu)]
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hvan_x0
    · rcases Finset.mem_image.mp hu' with ⟨j, _, rfl⟩; exact hδ_z j
  obtain ⟨u_nz, hu_nz, hP_nz⟩ := gradHomog4_ne_zero he hδ_ne
  have hMC : ContDiff ℝ 4 (fun θ => -(4 * quad e (uAngle θ))) := by
    have : ContDiff ℝ ⊤ (fun θ => -(4 * quad e (uAngle θ))) := by unfold quad uAngle; fun_prop
    exact this.of_le le_top
  have hle4 := root_mult2_sum_le_four hu_nz hP_nz ((contDiff_Ldelta he δ).of_le le_top) hMC
    (fun θ => by simp [uAngle_add_two_pi]) (fun θ => gradHomog4_factor he δ θ) S5 hS5_mem hS5_zero
  have hge5 : 5 ≤ ∑ θ ∈ S5, mult2 (fun φ => Ldelta e δ (uAngle φ)) θ := by
    calc 5 = ∑ _ ∈ S5, 1 := by simp [hS5_card']
      _ ≤ ∑ θ ∈ S5, mult2 (fun φ => Ldelta e δ (uAngle φ)) θ :=
        Finset.sum_le_sum fun θ hθ => mult2_pos_of_zero (hS5_zero θ hθ)
  omega

private lemma kkt_no_Uminus_edge (t : Triangle) (e : Ellipse) (d : ℝ)
    (he : positive e) (hd : 0 < d) (hw : within t e d) :
    ∀ (P Q R v : Point), 0 < cross (subPt Q P) (subPt R P) →
      (∀ u, hT t u = max (dot P u) (max (dot Q u) (dot R u))) →
      v ∈ UminusSet t e d → dot P v = dot Q v → dot R v < dot P v → False := by
  intro P Q R v hcr hT_eq hv hPQ hPR
  have hv_unit := hv.1
  have hv_err := hv.2
  have hPQ_ne : subPt Q P ≠ (0, 0) := fun h => by simp [h, cross] at hcr
  have hnorm_pos : 0 < normPt (subPt Q P) := (normPt_pos_iff _).mpr hPQ_ne
  let w := smulPt (1 / normPt (subPt Q P)) (subPt Q P)
  have hw_unit : unitVec w := unitVec_normalize hPQ_ne
  have hdot_w : dot Q w - dot P w = normPt (subPt Q P) := by
    rw [← dot_sub_left]
    simp only [w, dot_smul_right, normPt]
    have hns : dot (subPt Q P) (subPt Q P) = normSq (subPt Q P) := rfl
    have hsqrt_ne : Real.sqrt (normSq (subPt Q P)) ≠ 0 := by
      simpa [normPt] using hnorm_pos.ne'
    rw [hns, one_div, inv_mul_eq_iff_eq_mul₀ hsqrt_ne]
    exact (Real.mul_self_sqrt (normSq_nonneg _)).symm
  have hvw : dot v w = 0 := by
    simp only [w, dot_smul_right]; rw [dot_sub_right, dot_comm v Q, dot_comm v P, hPQ, sub_self, mul_zero]
  have hTv : hT t v = dot P v := by
    rw [hT_eq v, max_eq_left (max_le hPQ.symm.le hPR.le)]
  have hqv : 0 < quad e v := quad_pos_of_unit he hv_unit
  have hqw : 0 ≤ quad e w := quad_nonneg_of_semipos (positive_imp_semipos he) w
  let Cq := quad e w / Real.sqrt (quad e v)
  let ε := min 1 (normPt (subPt Q P) / (2 * (Cq + d)))
  have hCq : 0 ≤ Cq := by positivity
  have hε : 0 < ε := lt_min one_pos (div_pos hnorm_pos (by positivity))
  let s_norm := Real.sqrt (1 + ε ^ 2)
  have hs_pos : 0 < s_norm := Real.sqrt_pos.mpr (by positivity)
  let v_pos := smulPt (1 / s_norm) (addPt v (smulPt ε w))
  let v_neg := smulPt (1 / s_norm) (subPt v (smulPt ε w))
  have hvp_unit : unitVec v_pos := by
    have h1 : dot (addPt v (smulPt ε w)) (addPt v (smulPt ε w)) = s_norm ^ 2 := by
      dsimp [s_norm]
      rw [Real.sq_sqrt (by positivity)]
      simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right]
      have hvv : dot v v = 1 := hv_unit
      have hww : dot w w = 1 := hw_unit
      have hwv : dot w v = 0 := by rw [dot_comm]; exact hvw
      rw [hvv, hww, hvw, hwv]; ring
    simp only [unitVec, v_pos, dot_smul_left, dot_smul_right, h1]
    field_simp [hs_pos.ne']
  have hvn_unit : unitVec v_neg := by
    have h1 : dot (subPt v (smulPt ε w)) (subPt v (smulPt ε w)) = s_norm ^ 2 := by
      dsimp [s_norm]
      rw [Real.sq_sqrt (by positivity)]
      simp only [dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right]
      have hvv : dot v v = 1 := hv_unit
      have hww : dot w w = 1 := hw_unit
      have hwv : dot w v = 0 := by rw [dot_comm]; exact hvw
      rw [hvv, hww, hvw, hwv]; ring
    simp only [unitVec, v_neg, dot_smul_left, dot_smul_right, h1]
    field_simp [hs_pos.ne']
  -- Bound sum of errors
  have hsqrt_conc : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → Real.sqrt X + Real.sqrt Y ≤ 2 * Real.sqrt ((X + Y) / 2) := by
    intro X Y hX hY
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt X + Real.sqrt Y)]
    have h2 : (2 * Real.sqrt ((X + Y) / 2)) ^ 2 = 2 * (X + Y) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt ((X + Y) / 2))]
    apply Real.sqrt_le_sqrt
    rw [h2, add_sq, Real.sq_sqrt hX, Real.sq_sqrt hY]
    nlinarith [sq_nonneg (Real.sqrt X - Real.sqrt Y),
      show Real.sqrt X * Real.sqrt Y ≤ (X + Y) / 2 by nlinarith [sq_nonneg (Real.sqrt X - Real.sqrt Y), Real.sq_sqrt hX, Real.sq_sqrt hY]]
  have hsum_q : quad e (addPt v (smulPt ε w)) + quad e (subPt v (smulPt ε w)) =
      2 * (quad e v + ε ^ 2 * quad e w) := by
    simp only [quad, addPt, subPt, smulPt]; ring
  have hq_conc : Real.sqrt (quad e (addPt v (smulPt ε w))) + Real.sqrt (quad e (subPt v (smulPt ε w))) ≤
      2 * Real.sqrt (quad e v + ε ^ 2 * quad e w) := by
    have h1 := hsqrt_conc (quad e (addPt v (smulPt ε w))) (quad e (subPt v (smulPt ε w)))
      (quad_nonneg_of_semipos (positive_imp_semipos he) _) (quad_nonneg_of_semipos (positive_imp_semipos he) _)
    rw [hsum_q, mul_div_cancel_left₀ _ (by norm_num)] at h1
    exact h1
  have hsqrt_lin : Real.sqrt (quad e v + ε ^ 2 * quad e w) ≤ Real.sqrt (quad e v) + ε ^ 2 * Cq / 2 := by
    have hsq : (Real.sqrt (quad e v) + ε ^ 2 * Cq / 2) ^ 2 ≥ quad e v + ε ^ 2 * quad e w := by
      rw [add_sq, Real.sq_sqrt hqv.le]
      have hmul : 2 * Real.sqrt (quad e v) * (ε ^ 2 * Cq / 2) = ε ^ 2 * quad e w := by
        dsimp [Cq]; field_simp [(Real.sqrt_pos.mpr hqv).ne']
      nlinarith [sq_nonneg (ε ^ 2 * Cq / 2)]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (quad e v) + ε ^ 2 * Cq / 2)]
    exact Real.sqrt_le_sqrt hsq
  have hE_sum : hE e (addPt v (smulPt ε w)) + hE e (subPt v (smulPt ε w)) ≤
      2 * hE e v + ε ^ 2 * Cq := by
    simp only [hE, dot_add_right, dot_sub_right]
    linarith
  have hT_sum : 2 * hT t v + ε * normPt (subPt Q P) ≤
      hT t (addPt v (smulPt ε w)) + hT t (subPt v (smulPt ε w)) := by
    have h1 : dot Q (addPt v (smulPt ε w)) ≤ hT t (addPt v (smulPt ε w)) := by
      rw [hT_eq]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : dot P (subPt v (smulPt ε w)) ≤ hT t (subPt v (smulPt ε w)) := by
      rw [hT_eq]; exact le_max_left _ _
    rw [dot_add_right, dot_smul_right] at h1
    rw [dot_sub_right, dot_smul_right] at h2
    nlinarith [hdot_w, hPQ, hTv, h1, h2]
  have herr_sum : s_norm * (error t e v_pos + error t e v_neg) ≤
      -2 * d + ε ^ 2 * Cq - ε * normPt (subPt Q P) := by
    have hp_eq : s_norm * error t e v_pos = hE e (addPt v (smulPt ε w)) - hT t (addPt v (smulPt ε w)) := by
      rw [error_eq]
      have h1 : hE e (addPt v (smulPt ε w)) = s_norm * hE e v_pos := by
        dsimp [v_pos]; rw [hE_smul_nonneg e (by positivity)]
        field_simp [hs_pos.ne']
      have h2 : hT t (addPt v (smulPt ε w)) = s_norm * hT t v_pos := by
        dsimp [v_pos]; rw [hT_smul_nonneg t (by positivity)]
        field_simp [hs_pos.ne']
      linarith
    have hn_eq : s_norm * error t e v_neg = hE e (subPt v (smulPt ε w)) - hT t (subPt v (smulPt ε w)) := by
      rw [error_eq]
      have h1 : hE e (subPt v (smulPt ε w)) = s_norm * hE e v_neg := by
        dsimp [v_neg]; rw [hE_smul_nonneg e (by positivity)]
        field_simp [hs_pos.ne']
      have h2 : hT t (subPt v (smulPt ε w)) = s_norm * hT t v_neg := by
        dsimp [v_neg]; rw [hT_smul_nonneg t (by positivity)]
        field_simp [hs_pos.ne']
      linarith
    rw [mul_add, hp_eq, hn_eq]
    rw [error_eq] at hv_err
    linarith
  have hlo1 := (abs_le.mp (hw.2 v_pos hvp_unit)).1
  have hlo2 := (abs_le.mp (hw.2 v_neg hvn_unit)).1
  have hs_le : s_norm ≤ 1 + ε ^ 2 / 2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 + ε ^ 2 / 2)]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (ε ^ 2)]
  have hlo_sum : -2 * d - d * ε ^ 2 ≤ s_norm * (error t e v_pos + error t e v_neg) := by
    have h0 : s_norm * (-2 * d) ≤ s_norm * (error t e v_pos + error t e v_neg) :=
      mul_le_mul_of_nonneg_left (by linarith) hs_pos.le
    have h1 : -2 * d - d * ε ^ 2 ≤ s_norm * (-2 * d) := by
      have := mul_le_mul_of_nonneg_right hs_le (show 0 ≤ 2 * d by linarith)
      linarith
    linarith
  have hε_bd : ε ≤ normPt (subPt Q P) / (2 * (Cq + d)) := min_le_right _ _
  have hmul : ε * (Cq + d) ≤ normPt (subPt Q P) / 2 := by
    rw [le_div_iff₀ (by positivity)] at hε_bd; linarith
  have hε2_bd : ε ^ 2 * Cq + d * ε ^ 2 ≤ ε * normPt (subPt Q P) / 2 := by
    have h2 : ε ^ 2 * (Cq + d) ≤ ε * (normPt (subPt Q P) / 2) := by
      calc ε ^ 2 * (Cq + d) = ε * (ε * (Cq + d)) := by ring
        _ ≤ ε * (normPt (subPt Q P) / 2) := mul_le_mul_of_nonneg_left hmul hε.le
    linarith [show ε ^ 2 * (Cq + d) = ε ^ 2 * Cq + d * ε ^ 2 by ring,
      show ε * (normPt (subPt Q P) / 2) = ε * normPt (subPt Q P) / 2 by ring]
  have hε_norm_pos : 0 < ε * normPt (subPt Q P) := mul_pos hε hnorm_pos
  linarith

private lemma kkt_at_most_one_Uminus (t : Triangle) (e : Ellipse) (d : ℝ)
    (he : positive e) (hd : 0 < d) (hw : within t e d) :
    ∀ (X v₁ v₂ : Point), (∀ u, dot X u ≤ hT t u) →
      v₁ ∈ UminusSet t e d → v₂ ∈ UminusSet t e d →
      hT t v₁ = dot X v₁ → hT t v₂ = dot X v₂ → v₁ = v₂ := by
  intro X v₁ v₂ hXT hv₁ hv₂ hT1 hT2
  by_contra hne
  have hne_neg : v₁ ≠ negPt v₂ := by
    intro heq
    have hv1_err : hE e v₁ - hT t v₁ = -d := hv₁.2
    have h1 : dot X v₁ - hE e v₁ = d := by linarith [hv1_err, hT1]
    have h2 : dot X (negPt v₂) - hE e (negPt v₂) = d := by
      rw [← heq]; exact h1
    have hv2_err : hE e v₂ - hT t v₂ = -d := hv₂.2
    have h3 : dot X v₂ - hE e v₂ = d := by linarith [hv2_err, hT2]
    have hadd := hE_neg_add_hE e v₂
    have hdot : dot X (negPt v₂) = -dot X v₂ := dot_neg_right X v₂
    have hq : 0 < Real.sqrt (quad e v₂) := Real.sqrt_pos.mpr (quad_pos_of_unit he hv₂.1)
    linarith
  obtain ⟨hn_pos, hn_lt⟩ := normPt_add_lt_two hv₁.1 hv₂.1 hne hne_neg
  let u := smulPt (1 / normPt (addPt v₁ v₂)) (addPt v₁ v₂)
  have hu : unitVec u := unitVec_normalize (by
    intro h; exact hn_pos.ne' (by rw [h]; simp [normPt, normSq, dot]))
  have hv1_err : hE e v₁ - hT t v₁ = -d := hv₁.2
  have hv2_err : hE e v₂ - hT t v₂ = -d := hv₂.2
  have h1 : dot X v₁ - hE e v₁ = d := by linarith [hv1_err, hT1]
  have h2 : dot X v₂ - hE e v₂ = d := by linarith [hv2_err, hT2]
  have hsub := hE_subadd (positive_imp_semipos he) v₁ v₂
  have hsum : dot X (addPt v₁ v₂) - hE e (addPt v₁ v₂) ≥ 2 * d := by
    rw [dot_add_right]; linarith
  have hu_val : dot X u - hE e u =
      (1 / normPt (addPt v₁ v₂)) * (dot X (addPt v₁ v₂) - hE e (addPt v₁ v₂)) := by
    dsimp [u]; rw [dot_smul_right, hE_smul_nonneg e (by positivity)]; ring
  have hcontra : d < dot X u - hE e u := by
    rw [hu_val]
    have h2 : d < (1 / normPt (addPt v₁ v₂)) * (2 * d) := by
      have : (1 / normPt (addPt v₁ v₂)) * (2 * d) = 2 * d / normPt (addPt v₁ v₂) := by ring
      rw [this, lt_div_iff₀ hn_pos]; nlinarith [hd]
    have h3 : (1 / normPt (addPt v₁ v₂)) * (2 * d) ≤
        (1 / normPt (addPt v₁ v₂)) * (dot X (addPt v₁ v₂) - hE e (addPt v₁ v₂)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    linarith
  have hbd : dot X u - hE e u ≤ d := by
    have hlo : -d ≤ hE e u - hT t u := (abs_le.mp (hw.2 u hu)).1
    linarith [hXT u]
  linarith

private lemma kkt_no_Uplus_cone (t : Triangle) (e : Ellipse) (d : ℝ)
    (he : positive e) (hd : 0 < d) (hw : within t e d) :
    ∀ (A B C u v : Point), (∀ w, hT t w = max (dot A w) (max (dot B w) (dot C w))) →
      u ∈ UplusSet t e d → v ∈ UminusSet t e d →
      dot B u < dot A u → dot C u < dot A u →
      dot B v < dot A v → dot C v < dot A v → False := by
  intro A B C u v hT_eq hu hv hBu hCu hBv hCv
  have hu_unit := hu.1
  have hv_unit := hv.1
  have hTu : hT t u = dot A u := by rw [hT_eq u, max_eq_left (max_le hBu.le hCu.le)]
  have hTv : hT t v = dot A v := by rw [hT_eq v, max_eq_left (max_le hBv.le hCv.le)]
  have hqu : 0 < Real.sqrt (quad e u) := Real.sqrt_pos.mpr (quad_pos_of_unit he hu_unit)
  let y : Point :=
    (e.1.1 + (e.2.1 * u.1 + e.2.2.1 * u.2) / Real.sqrt (quad e u),
     e.1.2 + (e.2.2.1 * u.1 + e.2.2.2 * u.2) / Real.sqrt (quad e u))
  have hy_u : dot y u = hE e u := by
    have hsq : Real.sqrt (quad e u) ^ 2 = quad e u := Real.sq_sqrt (quad_pos_of_unit he hu_unit).le
    have hq_exp : e.2.1 * u.1 ^ 2 + 2 * e.2.2.1 * u.1 * u.2 + e.2.2.2 * u.2 ^ 2 = Real.sqrt (quad e u) ^ 2 :=
      hsq.symm
    dsimp only [y, dot, hE]
    field_simp [hqu.ne']
    linear_combination hq_exp
  have hy_le : ∀ w : Point, dot y w ≤ hE e w := by
    intro w
    have hbil : dot (subPt y e.1) w = bilin e u w / Real.sqrt (quad e u) := by
      simp only [y, subPt, dot, bilin]
      field_simp [hqu.ne']; ring
    have hb_le := bilin_le_sqrt_mul (positive_imp_semipos he) u w
    have h1 : dot (subPt y e.1) w ≤ Real.sqrt (quad e w) := by
      rw [hbil, div_le_iff₀ hqu]
      linarith
    rw [dot_sub_left] at h1
    simp only [hE]; linarith
  let z : Point := (-u.2, u.1)
  have hz_unit : unitVec z := by
    unfold unitVec dot; dsimp [z]; unfold unitVec dot at hu_unit; linarith
  have huz : dot u z = 0 := by simp [dot, z]; ring
  have hperp_0 : dot (subPt y A) z = 0 := by
    let bnd := min ((dot A u - dot B u) / (|dot B z - dot A z| + 1))
        ((dot A u - dot C u) / (|dot C z - dot A z| + 1))
    have hbnd : 0 < bnd := lt_min (div_pos (by linarith) (by positivity)) (div_pos (by linarith) (by positivity))
    have hbound_dir : ∀ ε : ℝ, |ε| < bnd → ε * dot (subPt y A) z ≤ d * ε ^ 2 / 2 := by
      intro ε hε
      have hs1 : |ε * (dot B z - dot A z)| < dot A u - dot B u := by
        have h1 := lt_of_lt_of_le hε (min_le_left _ _)
        have hd1 : 0 < |dot B z - dot A z| + 1 := by positivity
        rw [abs_mul]
        calc |ε| * |dot B z - dot A z| ≤ |ε| * (|dot B z - dot A z| + 1) := by nlinarith [abs_nonneg ε]
          _ < dot A u - dot B u := (lt_div_iff₀ hd1).mp h1
      have hs2 : |ε * (dot C z - dot A z)| < dot A u - dot C u := by
        have h1 := lt_of_lt_of_le hε (min_le_right _ _)
        have hd2 : 0 < |dot C z - dot A z| + 1 := by positivity
        rw [abs_mul]
        calc |ε| * |dot C z - dot A z| ≤ |ε| * (|dot C z - dot A z| + 1) := by nlinarith [abs_nonneg ε]
          _ < dot A u - dot C u := (lt_div_iff₀ hd2).mp h1
      let s := Real.sqrt (1 + ε ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
      let w := smulPt (1 / s) (addPt u (smulPt ε z))
      have hw_unit : unitVec w := by
        have h1 : dot (addPt u (smulPt ε z)) (addPt u (smulPt ε z)) = s ^ 2 := by
          dsimp [s]
          rw [Real.sq_sqrt (by positivity)]
          simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right]
          have hu1 : dot u u = 1 := hu_unit
          have hz1 : dot z z = 1 := hz_unit
          have hzu : dot z u = 0 := by rw [dot_comm]; exact huz
          rw [hu1, hz1, huz, hzu]; ring
        simp only [unitVec, w, dot_smul_left, dot_smul_right, h1]
        field_simp [hs_pos.ne']
      have hTw : hT t w = dot A w := by
        have hB_lt : dot B (addPt u (smulPt ε z)) < dot A (addPt u (smulPt ε z)) := by
          rw [dot_add_right, dot_add_right, dot_smul_right, dot_smul_right]
          have hs1' := (abs_lt.mp hs1).2
          linarith [show ε * (dot B z - dot A z) = ε * dot B z - ε * dot A z by ring]
        have hC_lt : dot C (addPt u (smulPt ε z)) < dot A (addPt u (smulPt ε z)) := by
          rw [dot_add_right, dot_add_right, dot_smul_right, dot_smul_right]
          have hs2' := (abs_lt.mp hs2).2
          linarith [show ε * (dot C z - dot A z) = ε * dot C z - ε * dot A z by ring]
        have hT_add : hT t (addPt u (smulPt ε z)) = dot A (addPt u (smulPt ε z)) := by
          rw [hT_eq, max_eq_left (max_le hB_lt.le hC_lt.le)]
        dsimp [w]
        rw [hT_smul_nonneg t (by positivity), hT_add, dot_smul_right]
      have h1 : dot y w ≤ dot A w + d := by
        have hle_w := hy_le w
        have hhi_w : hE e w - hT t w ≤ d := (abs_le.mp (hw.2 w hw_unit)).2
        linarith [hle_w, hhi_w, hTw]
      have h2 : dot y (addPt u (smulPt ε z)) ≤ dot A (addPt u (smulPt ε z)) + d * s := by
        have h1' := mul_le_mul_of_nonneg_left h1 hs_pos.le
        have hwy : s * dot y w = dot y (addPt u (smulPt ε z)) := by
          dsimp [w]; rw [dot_smul_right]; field_simp [hs_pos.ne']
        have hwa : s * dot A w = dot A (addPt u (smulPt ε z)) := by
          dsimp [w]; rw [dot_smul_right]; field_simp [hs_pos.ne']
        linarith
      have hyA_u : dot (subPt y A) u = d := by
        have hu_err : hE e u - hT t u = d := hu.2
        rw [dot_sub_left, hy_u]; linarith [hu_err, hTu]
      have hs_le : s ≤ 1 + ε ^ 2 / 2 := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 + ε ^ 2 / 2)]
        apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg (ε ^ 2)]
      have h3 : dot (subPt y A) u + ε * dot (subPt y A) z ≤ d * s := by
        have h2a := h2
        rw [dot_add_right, dot_smul_right] at h2a
        have h2b : dot y u + ε * dot y z ≤ dot A u + ε * dot A z + d * s := by
          rw [dot_add_right, dot_smul_right] at h2a; exact h2a
        rw [dot_sub_left, dot_sub_left]
        linarith
      nlinarith [hd]
    by_contra hne0
    let ε0 := min (bnd / 2) (|dot (subPt y A) z| / (d + 1))
    have hε0 : 0 < ε0 := lt_min (by positivity) (div_pos (abs_pos.mpr hne0) (by positivity))
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · have hb := hbound_dir (-ε0) (by rw [abs_neg, abs_of_pos hε0]; linarith [min_le_left (bnd / 2) (|dot (subPt y A) z| / (d + 1))])
      have hε_le : ε0 ≤ (-dot (subPt y A) z) / (d + 1) := by
        rw [← abs_of_neg hlt]; exact min_le_right _ _
      have h1 : ε0 * (d + 1) ≤ -dot (subPt y A) z := (le_div_iff₀ (by positivity)).mp hε_le
      nlinarith [sq_pos_of_pos hε0, hd]
    · have hb := hbound_dir ε0 (by rw [abs_of_pos hε0]; linarith [min_le_left (bnd / 2) (|dot (subPt y A) z| / (d + 1))])
      have hε_le : ε0 ≤ dot (subPt y A) z / (d + 1) := by
        rw [← abs_of_pos hgt]; exact min_le_right _ _
      have h1 : ε0 * (d + 1) ≤ dot (subPt y A) z := (le_div_iff₀ (by positivity)).mp hε_le
      nlinarith [sq_pos_of_pos hε0, hd]
  have hyA_eq : subPt y A = smulPt d u := by
    have hu_err : hE e u - hT t u = d := hu.2
    have hyA_u : dot (subPt y A) u = d := by
      rw [dot_sub_left, hy_u]; linarith [hu_err, hTu]
    have hu1 : u.1 * u.1 + u.2 * u.2 = 1 := hu_unit
    have h1 : (subPt y A).1 * u.1 + (subPt y A).2 * u.2 = d := hyA_u
    have h2 : (subPt y A).1 * (-u.2) + (subPt y A).2 * u.1 = 0 := hperp_0
    ext
    · simp only [smulPt]; linear_combination u.1 * h1 - u.2 * h2 - (subPt y A).1 * hu1
    · simp only [smulPt]; linear_combination u.2 * h1 + u.1 * h2 - (subPt y A).2 * hu1
  have hy_v : dot y v ≤ hE e v := hy_le v
  have hv_err : hE e v - hT t v = -d := hv.2
  have hE_v : hE e v = dot A v - d := by linarith [hv_err, hTv]
  have hy_v' : dot (subPt y A) v = d * dot u v := by
    rw [hyA_eq, dot_smul_left]
  have hdot_uv : dot u v ≤ -1 := by
    rw [dot_sub_left] at hy_v'
    nlinarith [hd]
  have huv_neg : u = negPt v := by
    have h1 : dot u (negPt v) = 1 := by
      rw [dot_neg_right]
      have := dot_le_one_of_unit hu_unit (unitVec_neg hv_unit)
      rw [dot_neg_right] at this; linarith
    exact eq_of_unit_dot_one hu_unit (unitVec_neg hv_unit) h1
  rw [huv_neg, dot_neg_right, dot_neg_right] at hBu
  linarith

lemma best_imp_alternates {t : Triangle} (ht : posOrient t) {e : Ellipse} (hbest : best t e) :
    alternates t e := by
  have ht_tri : triangle t := by
    have ht' : 0 < cross (subPt t.2.1 t.1) (subPt t.2.2 t.1) := ht
    intro h; apply ht'.ne'; simp [cross, subPt]
    linarith
  rcases hbest with ⟨he, d, hw, hmin⟩
  have hd_eq : d = maxErr t e := by
    apply le_antisymm
    · exact hmin e he (maxErr t e) ((within_iff_maxErr_le t e (maxErr t e)).mpr (le_refl _))
    · exact (within_iff_maxErr_le t e d).mp hw
  have hd : 0 < d := hd_eq ▸ maxErr_pos_of_semipos ht_tri (positive_imp_semipos he)
  let Uplus : Set Point := UplusSet t e d
  let Uminus : Set Point := UminusSet t e d
  let Skkt : Set (Fin 5 → ℝ) := SkktSet t e d
  have h0_mem : (0 : Fin 5 → ℝ) ∈ convexHull ℝ Skkt :=
    best_imp_zero_in_convexHull t he d hd hw hmin
  -- Caratheodory gives F ⊆ Skkt of minimal cardinality (≤ 6) with 0 ∈ convexHull ℝ F!
  let F := Caratheodory.minCardFinsetOfMemConvexHull h0_mem
  have hF_sub : (F : Set (Fin 5 → ℝ)) ⊆ Skkt := Caratheodory.minCardFinsetOfMemConvexHull_subseteq h0_mem
  have hF_0 : (0 : Fin 5 → ℝ) ∈ convexHull ℝ (F : Set (Fin 5 → ℝ)) :=
    Caratheodory.mem_minCardFinsetOfMemConvexHull h0_mem
  have hF_ind : AffineIndependent ℝ ((↑) : F → Fin 5 → ℝ) :=
    Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull h0_mem
  have hF_card_le6 : F.card ≤ 6 := by
    have h1 : Fintype.card ↥F ≤ Module.finrank ℝ ↥(vectorSpan ℝ (Set.range ((↑) : F → Fin 5 → ℝ))) + 1 :=
      hF_ind.card_le_finrank_succ
    have h2 : Module.finrank ℝ ↥(vectorSpan ℝ (Set.range ((↑) : F → Fin 5 → ℝ))) ≤
        Module.finrank ℝ (Fin 5 → ℝ) := Submodule.finrank_le _
    have h3 : Module.finrank ℝ (Fin 5 → ℝ) = 5 := Module.finrank_fin_fun ℝ
    have h4 : Fintype.card ↥F = F.card := Fintype.card_coe F
    omega
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.mp hF_0
  have hw_pos : ∀ x ∈ F, 0 < w x := by
    intro x hx
    refine lt_of_le_of_ne (hw0 x hx) ?_
    intro h0
    have h0_erase : (0 : Fin 5 → ℝ) ∈ convexHull ℝ ((F.erase x : Finset (Fin 5 → ℝ)) : Set (Fin 5 → ℝ)) := by
      rw [Finset.mem_convexHull']
      refine ⟨w, fun y hy => hw0 y (Finset.mem_of_mem_erase hy), ?_, ?_⟩
      · rw [Finset.sum_erase_eq_sub hx, ← h0, sub_zero]; exact hw1
      · rw [Finset.sum_erase_eq_sub hx, ← h0, zero_smul, sub_zero]; exact hwx
    have hle := Caratheodory.minCardFinsetOfMemConvexHull_card_le_card h0_mem
      (Set.Subset.trans (Finset.erase_subset _ _) hF_sub) h0_erase
    have hle' : F.card ≤ (F.erase x).card := hle
    have hcard : (F.erase x).card < F.card := Finset.card_erase_lt_of_mem hx
    omega
  -- Extract unique point uOf x ∈ Uplus ∪ Uminus and sign σOf x ∈ {1, -1} for each x ∈ F
  have hx_dec : ∀ x ∈ F, ∃ (u : Point) (σ : ℝ), unitVec u ∧
      ((σ = 1 ∧ u ∈ Uplus) ∨ (σ = -1 ∧ u ∈ Uminus)) ∧ x = σ • phiKKT e u := by
    intro x hx
    rcases hF_sub hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · exact ⟨u, 1, hu.1, Or.inl ⟨rfl, hu⟩, (one_smul ℝ _).symm⟩
    · exact ⟨u, -1, hu.1, Or.inr ⟨rfl, hu⟩, (neg_one_smul ℝ _).symm⟩
  classical
  let uOf : (Fin 5 → ℝ) → Point := fun x => if hx : x ∈ F then (hx_dec x hx).choose else (1, 0)
  let σOf : (Fin 5 → ℝ) → ℝ := fun x => if hx : x ∈ F then (hx_dec x hx).choose_spec.choose else 1
  have huOf_spec : ∀ x ∈ F, unitVec (uOf x) ∧
      ((σOf x = 1 ∧ uOf x ∈ Uplus) ∨ (σOf x = -1 ∧ uOf x ∈ Uminus)) ∧
      x = σOf x • phiKKT e (uOf x) := by
    intro x hx
    simp only [uOf, σOf, dif_pos hx]
    exact (hx_dec x hx).choose_spec.choose_spec
  have huOf_inj : Set.InjOn uOf F := by
    intro x hx y hy heq
    obtain ⟨_, hsx, hrx⟩ := huOf_spec x hx
    obtain ⟨_, hsy, hry⟩ := huOf_spec y hy
    rcases hsx with ⟨hsx1, huxp⟩ | ⟨hsx1, huxm⟩ <;> rcases hsy with ⟨hsy1, huyp⟩ | ⟨hsy1, huym⟩
    · rw [hrx, hry, hsx1, hsy1, heq]
    · exfalso; have h1 := huxp.2; have h2 := huym.2; rw [← heq] at h2; linarith
    · exfalso; have h1 := huxm.2; have h2 := huyp.2; rw [← heq] at h2; linarith
    · rw [hrx, hry, hsx1, hsy1, heq]
  -- Prove F.card = 6 using Haar lemma root_mult2_sum_le_four on Ldelta e δ
  have hF_ne_empty : F.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hw1
  have hF_card_eq6 : F.card = 6 :=
    kkt_card_eq_six he hF_ne_empty hF_card_le6 uOf σOf
      (fun x hx => by
        obtain ⟨hu, hs, hrx⟩ := huOf_spec x hx
        exact ⟨hu, by rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> norm_num, hrx⟩)
      huOf_inj hw_pos hwx
  -- Now F.card = 6! Sort the 6 points by angleOf (relative to uCA)!
  let uCA := smulPt (1 / normPt (subPt t.1 t.2.2)) (t.1.2 - t.2.2.2, -(t.1.1 - t.2.2.1))
  let θ0 := angleOf uCA
  let rel : Point → ℝ := fun u => let a := angleOf u - θ0; if 0 ≤ a then a else a + 2 * Real.pi
  obtain ⟨hrel_uCA', hrel_AB, hrel_BC, _, hrel_prop', hVA, hVB, hVC⟩ := triangle_relAngles ht
  have hrel_uCA : rel uCA = 0 := hrel_uCA'
  have hrel_prop : ∀ u, unitVec u → rel u ∈ Set.Ico 0 (2 * Real.pi) ∧ uAngle (θ0 + rel u) = u := hrel_prop'
  have hrel_inj : Set.InjOn rel { u : Point | unitVec u } := by
    intro u hu v hv heq
    rw [← (hrel_prop u hu).2, ← (hrel_prop v hv).2, heq]
  let relSet : Finset ℝ := F.image (fun x => rel (uOf x))
  have hrelSet_card : relSet.card = 6 := by
    rw [← hF_card_eq6]
    exact Finset.card_image_of_injOn (fun x hx y hy heq =>
      huOf_inj hx hy (hrel_inj (huOf_spec x hx).1 (huOf_spec y hy).1 heq))
  let ord := relSet.orderEmbOfFin hrelSet_card
  have hord_mem : ∀ i : Fin 6, ord i ∈ relSet := fun i => Finset.orderEmbOfFin_mem relSet hrelSet_card i
  let xOrd : Fin 6 → (Fin 5 → ℝ) := fun i => (Finset.mem_image.mp (hord_mem i)).choose
  have hxOrd_spec : ∀ i : Fin 6, xOrd i ∈ F ∧ rel (uOf (xOrd i)) = ord i := fun i =>
    (Finset.mem_image.mp (hord_mem i)).choose_spec
  let wPt : Fin 6 → Point := fun i => uOf (xOrd i)
  let σPt : Fin 6 → ℝ := fun i => σOf (xOrd i)
  let wtPt : Fin 6 → ℝ := fun i => w (xOrd i)
  have hwPt_unit : ∀ i, unitVec (wPt i) := fun i => (huOf_spec (xOrd i) (hxOrd_spec i).1).1
  have hxOrd_inj : Function.Injective xOrd := by
    intro i j heq
    have h1 : ord i = ord j := by rw [← (hxOrd_spec i).2, ← (hxOrd_spec j).2, heq]
    exact ord.injective h1
  have hwPt_inj : Function.Injective wPt := fun i j heq =>
    hxOrd_inj (huOf_inj (hxOrd_spec i).1 (hxOrd_spec j).1 heq)
  -- Show signs strictly alternate between adjacent pairs (i, next i)!
  let next6 (i : Fin 6) : Fin 6 := ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩
  have hsign_alt : ∀ i : Fin 6, σPt i = -σPt (next6 i) := by
    intro i
    let j := next6 i
    have hij : i ≠ j := by
      intro h; have := congrArg Fin.val h; simp [j, next6] at this; omega
    -- Choose the 4 indices other than i and j
    let rest : Finset (Fin 6) := Finset.univ.erase j |>.erase i
    have hrest_card : rest.card = 4 := by
      dsimp only [rest]
      rw [Finset.card_erase_of_mem (Finset.mem_erase_of_ne_of_mem hij (Finset.mem_univ _)),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    let embR := rest.equivFin
    let z : Fin 4 → Point := fun k => wPt (embR.symm ⟨k.1, by rw [hrest_card]; exact k.2⟩)
    obtain ⟨δ, hδ_ne, hδ_z⟩ := linear_vanish_at_four e z
    let fL : ℝ → ℝ := fun θ => Ldelta e δ (uAngle θ)
    have hfLC : ContDiff ℝ 4 fL := (contDiff_Ldelta he δ).of_le le_top
    have hMC : ContDiff ℝ 4 (fun θ => -(4 * quad e (uAngle θ))) := by
      have : ContDiff ℝ ⊤ (fun θ => -(4 * quad e (uAngle θ))) := by unfold quad uAngle; fun_prop
      exact this.of_le le_top
    have hper : ∀ θ, fL (θ + 2 * Real.pi) = fL θ := fun θ => by simp [fL, uAngle_add_two_pi]
    obtain ⟨u_nz, hu_nz, hP_nz⟩ := gradHomog4_ne_zero he hδ_ne
    have hfL_rest : ∀ k ∈ rest, fL (θ0 + ord k) = 0 := by
      intro k hk
      dsimp [fL]
      rw [← (hxOrd_spec k).2, (hrel_prop (wPt k) (hwPt_unit k)).2]
      let m := embR ⟨k, hk⟩
      let j4 : Fin 4 := ⟨m.1, by rw [← hrest_card]; exact m.2⟩
      have hm : z j4 = wPt k := by
        dsimp only [z]
        have hidx : (⟨j4.1, by rw [hrest_card]; exact j4.2⟩ : Fin rest.card) = embR ⟨k, hk⟩ := Fin.ext rfl
        rw [hidx, embR.symm_apply_apply]
      rw [← hm]; exact hδ_z j4
    -- fL cannot vanish anywhere outside the 4 points in rest!
    have hno_extra_zero : ∀ u : Point, unitVec u → (∀ k ∈ rest, u ≠ wPt k) → fL (θ0 + rel u) ≠ 0 := by
      intro u hu hne h0
      let S5_pts : Finset Point := insert u (rest.image wPt)
      have hS5_card : S5_pts.card = 5 := by
        rw [Finset.card_insert_of_notMem (by
          intro h; rcases Finset.mem_image.mp h with ⟨k, hk, hku⟩; exact hne k hk hku.symm)]
        rw [Finset.card_image_of_injective _ hwPt_inj, hrest_card]
      let S5 : Finset ℝ := S5_pts.image angleOf
      have hS5_unit : ∀ p ∈ S5_pts, unitVec p := by
        intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact hu
        · rcases Finset.mem_image.mp hp' with ⟨k, _, rfl⟩; exact hwPt_unit k
      have hS5_card' : S5.card = 5 := by
        rw [← hS5_card]; exact Finset.card_image_of_injOn (angleOf_injOn.mono hS5_unit)
      have hS5_mem : ∀ θ ∈ S5, θ ∈ Set.Ico 0 (2 * Real.pi) := fun θ hθ => by
        rcases Finset.mem_image.mp hθ with ⟨p, hp, rfl⟩; exact angleOf_mem (hS5_unit p hp)
      have hS5_zero : ∀ θ ∈ S5, fL θ = 0 := fun θ hθ => by
        rcases Finset.mem_image.mp hθ with ⟨p, hp, rfl⟩
        dsimp [fL]; rw [uAngle_angleOf (hS5_unit p hp)]
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · simpa [fL, (hrel_prop p hu).2] using h0
        · rcases Finset.mem_image.mp hp' with ⟨k, hk, rfl⟩
          have hfk := hfL_rest k hk
          dsimp [fL] at hfk
          rw [← (hxOrd_spec k).2, (hrel_prop (wPt k) (hwPt_unit k)).2] at hfk
          exact hfk
      have hle4 := root_mult2_sum_le_four hu_nz hP_nz hfLC hMC hper (fun θ => gradHomog4_factor he δ θ)
        S5 hS5_mem hS5_zero
      have hge5 : 5 ≤ ∑ θ ∈ S5, mult2 fL θ := by
        calc 5 = ∑ _ ∈ S5, 1 := by simp [hS5_card']
          _ ≤ ∑ θ ∈ S5, mult2 fL θ := Finset.sum_le_sum fun θ hθ => mult2_pos_of_zero (hS5_zero θ hθ)
      omega
    -- On the arc from ord i to ord j (wrapping if i = 5), fL has NO zero!
    have hord_Ico : ∀ k : Fin 6, ord k ∈ Set.Ico 0 (2 * Real.pi) := fun k => by
      have h1 : rel (wPt k) ∈ Set.Ico 0 (2 * Real.pi) := (hrel_prop (wPt k) (hwPt_unit k)).1
      dsimp only [wPt] at h1
      rwa [(hxOrd_spec k).2] at h1
    have hsame_sign : 0 < fL (θ0 + ord i) * fL (θ0 + ord j) := by
      have hi_nz : fL (θ0 + ord i) ≠ 0 := by
        rw [← (hxOrd_spec i).2]
        exact hno_extra_zero (wPt i) (hwPt_unit i) (fun k hk heq => by
          have := hwPt_inj heq; subst this; exact Finset.notMem_erase i _ hk)
      have hj_nz : fL (θ0 + ord j) ≠ 0 := by
        rw [← (hxOrd_spec j).2]
        exact hno_extra_zero (wPt j) (hwPt_unit j) (fun k hk heq => by
          have := hwPt_inj heq; subst this
          exact Finset.notMem_erase j _ (Finset.mem_of_mem_erase hk))
      by_cases hi5 : (i : ℕ) < 5
      · have hj_eq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by simp [j, next6]; omega)
        have hlt : θ0 + ord i < θ0 + ord j := by
          have := ord.strictMono (show i < j from Fin.lt_def.mpr (by rw [hj_eq]; simp))
          linarith
        have hno_z : ∀ y ∈ Set.Icc (θ0 + ord i) (θ0 + ord j), fL y ≠ 0 := by
          intro y hy hy0
          rcases eq_or_lt_of_le hy.1 with rfl | hy1
          · exact hi_nz hy0
          · rcases eq_or_lt_of_le hy.2 with rfl | hy2
            · exact hj_nz hy0
            · -- y - θ0 is strictly between ord i and ord j, so it's in (0, 2π), hence rel(uAngle y) = y - θ0!
              have hrel_y : rel (uAngle y) = y - θ0 := by
                have hy_mem : y - θ0 ∈ Set.Ico 0 (2 * Real.pi) :=
                  ⟨le_trans (hord_Ico i).1 (by linarith [hy1]),
                   lt_of_lt_of_le (by linarith [hy2]) (hord_Ico j).2.le⟩
                have hcos : uAngle (rel (uAngle y)) = uAngle (y - θ0) := by
                  have h1 := (hrel_prop (uAngle y) (unitVec_uAngle y)).2
                  have := congrArg (fun p : Point => (p.1 * Real.cos θ0 + p.2 * Real.sin θ0,
                    p.2 * Real.cos θ0 - p.1 * Real.sin θ0)) h1
                  simp only [uAngle] at this ⊢
                  ext
                  · have := congrArg Prod.fst this
                    rw [← Real.cos_sub, ← Real.cos_sub] at this
                    simpa [add_sub_cancel_left] using this
                  · have := congrArg Prod.snd this
                    rw [← Real.sin_sub, ← Real.sin_sub] at this
                    simpa [add_sub_cancel_left] using this
                exact uAngle_inj_Ico (hrel_prop (uAngle y) (unitVec_uAngle y)).1 hy_mem hcos
              apply hno_extra_zero (uAngle y) (unitVec_uAngle y)
              · intro k hk heq
                have hrel_k : rel (uAngle y) = ord k := by rw [heq, (hxOrd_spec k).2]
                rw [hrel_y] at hrel_k
                have hki : ord i < ord k := by linarith
                have hkj : ord k < ord j := by linarith
                have hlt1 : i < k := ord.lt_iff_lt.mp hki
                have hlt2 : k < j := ord.lt_iff_lt.mp hkj
                rw [hj_eq] at hlt2
                have : (i : ℕ) < (k : ℕ) ∧ (k : ℕ) < (i : ℕ) + 1 := ⟨hlt1, hlt2⟩
                omega
              · rw [hrel_y, show θ0 + (y - θ0) = y by ring]; exact hy0
        by_contra hle; push Not at hle
        have hlt_neg : fL (θ0 + ord i) * fL (θ0 + ord j) < 0 :=
          lt_of_le_of_ne hle (mul_ne_zero hi_nz hj_nz)
        have hcont_fL := hfLC.continuous
        rcases lt_or_gt_of_ne hi_nz with hi_neg | hi_pos
        · have hj_pos : 0 < fL (θ0 + ord j) := by nlinarith
          obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hlt.le hcont_fL.continuousOn ⟨hi_neg.le, hj_pos.le⟩
          exact hno_z y hy hy0
        · have hj_neg : fL (θ0 + ord j) < 0 := by nlinarith
          obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hlt.le hcont_fL.continuousOn ⟨hj_neg.le, hi_pos.le⟩
          exact hno_z y hy hy0
      · have hi5_eq : i = ⟨5, by omega⟩ := Fin.ext (by change (i : ℕ) = 5; have := i.isLt; omega)
        have hj0_eq : j = 0 := Fin.ext (by dsimp [j, next6]; rw [hi5_eq]; norm_num)
        have hlt : θ0 + ord i < θ0 + (ord j + 2 * Real.pi) := by
          linarith [(hord_Ico i).2, (hord_Ico j).1]
        have hj_per : fL (θ0 + (ord j + 2 * Real.pi)) = fL (θ0 + ord j) := by
          rw [show θ0 + (ord j + 2 * Real.pi) = (θ0 + ord j) + 2 * Real.pi by ring]
          exact hper _
        have hno_z : ∀ y ∈ Set.Icc (θ0 + ord i) (θ0 + (ord j + 2 * Real.pi)), fL y ≠ 0 := by
          intro y hy hy0
          rcases eq_or_lt_of_le hy.1 with rfl | hy1
          · exact hi_nz hy0
          · rcases eq_or_lt_of_le hy.2 with rfl | hy2
            · rw [hj_per] at hy0; exact hj_nz hy0
            · by_cases hy_lt : y - θ0 < 2 * Real.pi
              · have hy_mem : y - θ0 ∈ Set.Ico 0 (2 * Real.pi) :=
                  ⟨by linarith [(hord_Ico i).1, hy1], hy_lt⟩
                have hrel_y : rel (uAngle y) = y - θ0 := by
                  have hcos : uAngle (rel (uAngle y)) = uAngle (y - θ0) := by
                    have h1 := (hrel_prop (uAngle y) (unitVec_uAngle y)).2
                    have := congrArg (fun p : Point => (p.1 * Real.cos θ0 + p.2 * Real.sin θ0,
                      p.2 * Real.cos θ0 - p.1 * Real.sin θ0)) h1
                    simp only [uAngle] at this ⊢
                    ext
                    · have := congrArg Prod.fst this
                      rw [← Real.cos_sub, ← Real.cos_sub] at this; simpa [add_sub_cancel_left] using this
                    · have := congrArg Prod.snd this
                      rw [← Real.sin_sub, ← Real.sin_sub] at this; simpa [add_sub_cancel_left] using this
                  exact uAngle_inj_Ico (hrel_prop (uAngle y) (unitVec_uAngle y)).1 hy_mem hcos
                apply hno_extra_zero (uAngle y) (unitVec_uAngle y)
                · intro k hk heq
                  have hrel_k : rel (uAngle y) = ord k := by rw [heq, (hxOrd_spec k).2]
                  rw [hrel_y] at hrel_k
                  have hki : ord i < ord k := by linarith
                  have hlt1 : i < k := ord.lt_iff_lt.mp hki
                  rw [hi5_eq] at hlt1
                  have hk5 : 5 < (k : ℕ) := hlt1
                  have := k.isLt; omega
                · rw [hrel_y, show θ0 + (y - θ0) = y by ring]; exact hy0
              · push Not at hy_lt
                have hy_mem : y - θ0 - 2 * Real.pi ∈ Set.Ico 0 (2 * Real.pi) :=
                  ⟨by linarith [hy_lt], by linarith [(hord_Ico j).2, hy2]⟩
                have hrel_y : rel (uAngle y) = y - θ0 - 2 * Real.pi := by
                  have hcos : uAngle (rel (uAngle y)) = uAngle (y - θ0 - 2 * Real.pi) := by
                    have h1 := (hrel_prop (uAngle y) (unitVec_uAngle y)).2
                    have h2 : uAngle (y - 2 * Real.pi) = uAngle y := by
                      rw [← uAngle_add_two_pi (y - 2 * Real.pi)]; ring_nf
                    have h1' : uAngle (θ0 + rel (uAngle y)) = uAngle (y - 2 * Real.pi) := h1.trans h2.symm
                    have := congrArg (fun p : Point => (p.1 * Real.cos θ0 + p.2 * Real.sin θ0,
                      p.2 * Real.cos θ0 - p.1 * Real.sin θ0)) h1'
                    simp only [uAngle] at this ⊢
                    ext
                    · have h := congrArg Prod.fst this
                      rw [← Real.cos_sub, ← Real.cos_sub, add_sub_cancel_left] at h
                      rwa [show y - θ0 - 2 * Real.pi = y - 2 * Real.pi - θ0 by ring]
                    · have h := congrArg Prod.snd this
                      rw [← Real.sin_sub, ← Real.sin_sub, add_sub_cancel_left] at h
                      rwa [show y - θ0 - 2 * Real.pi = y - 2 * Real.pi - θ0 by ring]
                  exact uAngle_inj_Ico (hrel_prop (uAngle y) (unitVec_uAngle y)).1 hy_mem hcos
                apply hno_extra_zero (uAngle y) (unitVec_uAngle y)
                · intro k hk heq
                  have hrel_k : rel (uAngle y) = ord k := by rw [heq, (hxOrd_spec k).2]
                  rw [hrel_y] at hrel_k
                  have hkj : ord k < ord j := by linarith
                  have hlt2 : k < j := ord.lt_iff_lt.mp hkj
                  rw [hj0_eq] at hlt2
                  exact Fin.not_lt.mpr (Fin.zero_le k) hlt2
                · rw [hrel_y, show θ0 + (y - θ0 - 2 * Real.pi) = y - 2 * Real.pi by ring]
                  have : fL (y - 2 * Real.pi) = fL y := by
                    have h := hper (y - 2 * Real.pi); rw [sub_add_cancel] at h; exact h.symm
                  rw [this]; exact hy0
        by_contra hle; push Not at hle
        have hlt_neg : fL (θ0 + ord i) * fL (θ0 + (ord j + 2 * Real.pi)) < 0 := by
          rw [hj_per]; exact lt_of_le_of_ne hle (mul_ne_zero hi_nz hj_nz)
        have hcont_fL := hfLC.continuous
        rcases lt_or_gt_of_ne hi_nz with hi_neg | hi_pos
        · have hj_pos : 0 < fL (θ0 + (ord j + 2 * Real.pi)) := by nlinarith
          obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hlt.le hcont_fL.continuousOn ⟨hi_neg.le, hj_pos.le⟩
          exact hno_z y hy hy0
        · have hj_neg : fL (θ0 + (ord j + 2 * Real.pi)) < 0 := by nlinarith
          obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hlt.le hcont_fL.continuousOn ⟨hj_neg.le, hi_pos.le⟩
          exact hno_z y hy hy0
    -- Now use 0 = ∑ k, wtPt k * σPt k * fL (θ0 + ord k) = wtPt i * σPt i * fL_i + wtPt j * σPt j * fL_j!
    have hsum_ij : wtPt i * σPt i * fL (θ0 + ord i) + wtPt j * σPt j * fL (θ0 + ord j) = 0 := by
      have hsum0 : (∑ k : Fin 6, wtPt k * σPt k * fL (θ0 + ord k)) = 0 := by
        have h1 : ∀ k : Fin 6, wtPt k * σPt k * fL (θ0 + ord k) = ∑ m : Fin 5, δ m * (wtPt k • xOrd k) m := by
          intro k
          obtain ⟨_, _, hrx⟩ := huOf_spec (xOrd k) (hxOrd_spec k).1
          have hf_eq : fL (θ0 + ord k) = Ldelta e δ (wPt k) := by
            dsimp [fL]; rw [← (hxOrd_spec k).2, (hrel_prop (wPt k) (hwPt_unit k)).2]
          rw [hf_eq, ← sum_mul_phiKKT e δ (wPt k), Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hhrx := congrFun hrx m
          dsimp only [σPt, wPt]
          simp only [Pi.smul_apply, smul_eq_mul] at hhrx ⊢
          rw [hhrx]; ring
        rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_comm]
        have hbij_F : ∀ m : Fin 5, (∑ k : Fin 6, (wtPt k • xOrd k) m) = ∑ x ∈ F, (w x • x) m := by
          intro m
          have himg : (Finset.univ : Finset (Fin 6)).image xOrd = F := by
            apply Finset.eq_of_subset_of_card_le
            · intro x hx
              rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
              exact (hxOrd_spec k).1
            · rw [Finset.card_image_of_injective _ hxOrd_inj, Finset.card_fin, hF_card_eq6]
          conv_rhs => rw [← himg]
          rw [Finset.sum_image (fun a _ b _ hab => hxOrd_inj hab)]
        have hwx0 : ∀ m : Fin 5, (∑ k : Fin 6, (wtPt k • xOrd k) m) = 0 := fun m => by
          rw [hbij_F m]
          have h0 := congrFun hwx m
          simpa only [Finset.sum_apply, Pi.zero_apply] using h0
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [← Finset.mul_sum, hwx0 m, mul_zero]
      have hrest0 : ∀ k ∈ rest, wtPt k * σPt k * fL (θ0 + ord k) = 0 := fun k hk => by
        rw [hfL_rest k hk, mul_zero]
      have hsum_split : (∑ k : Fin 6, wtPt k * σPt k * fL (θ0 + ord k)) =
          wtPt i * σPt i * fL (θ0 + ord i) + wtPt j * σPt j * fL (θ0 + ord j) +
          ∑ k ∈ rest, wtPt k * σPt k * fL (θ0 + ord k) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hj_in : j ∈ Finset.univ.erase i := Finset.mem_erase_of_ne_of_mem hij.symm (Finset.mem_univ _)
        rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hj_in]
        have hrest_eq : (Finset.univ.erase i).erase j = rest := by
          ext k; simp only [rest, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
        rw [hrest_eq]; ring
      rw [hsum_split, Finset.sum_eq_zero hrest0, add_zero] at hsum0
      exact hsum0
    have hwi : 0 < wtPt i := hw_pos (xOrd i) (hxOrd_spec i).1
    have hwj : 0 < wtPt j := hw_pos (xOrd j) (hxOrd_spec j).1
    have hσ_cases : (σPt i = 1 ∨ σPt i = -1) ∧ (σPt j = 1 ∨ σPt j = -1) := by
      constructor
      · rcases (huOf_spec (xOrd i) (hxOrd_spec i).1).2.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
      · rcases (huOf_spec (xOrd j) (hxOrd_spec j).1).2.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
    rcases hσ_cases with ⟨hi_c | hi_c, hj_c | hj_c⟩
    · exfalso; simp only [hi_c, hj_c, mul_one] at hsum_ij
      have h1 : fL (θ0 + ord j) = -(wtPt i / wtPt j) * fL (θ0 + ord i) := by
        field_simp [hwj.ne']; linarith
      have hneg : fL (θ0 + ord i) * fL (θ0 + ord j) ≤ 0 := by
        rw [h1, show fL (θ0 + ord i) * (-(wtPt i / wtPt j) * fL (θ0 + ord i)) =
            -((wtPt i / wtPt j) * (fL (θ0 + ord i)) ^ 2) by ring]
        exact neg_nonpos.mpr (mul_nonneg (div_nonneg hwi.le hwj.le) (sq_nonneg _))
      linarith
    · rw [hi_c, hj_c]; ring
    · rw [hi_c, hj_c]
    · exfalso; simp only [hi_c, hj_c, mul_neg, mul_one, neg_mul] at hsum_ij
      have h1 : fL (θ0 + ord j) = -(wtPt i / wtPt j) * fL (θ0 + ord i) := by
        field_simp [hwj.ne']; linarith
      have hneg : fL (θ0 + ord i) * fL (θ0 + ord j) ≤ 0 := by
        rw [h1, show fL (θ0 + ord i) * (-(wtPt i / wtPt j) * fL (θ0 + ord i)) =
            -((wtPt i / wtPt j) * (fL (θ0 + ord i)) ^ 2) by ring]
        exact neg_nonpos.mpr (mul_nonneg (div_nonneg hwi.le hwj.le) (sq_nonneg _))
      linarith
  have hno_Uminus_edge := kkt_no_Uminus_edge t e d he hd hw
  have hat_most_one_Uminus := kkt_at_most_one_Uminus t e d he hd hw
  have hno_Uplus_cone := kkt_no_Uplus_cone t e d he hd hw
  -- Now put the 6 alternating points in the 3 edge normals and 3 open vertex cones!
  have hcr_BC : 0 < cross (subPt t.2.2 t.2.1) (subPt t.1 t.2.1) := by
    have : cross (subPt t.2.2 t.2.1) (subPt t.1 t.2.1) = cross (subPt t.2.1 t.1) (subPt t.2.2 t.1) := by
      simp [cross, subPt]; ring
    have ht' : 0 < cross (subPt t.2.1 t.1) (subPt t.2.2 t.1) := ht
    linarith [ht']
  have hcr_CA : 0 < cross (subPt t.1 t.2.2) (subPt t.2.1 t.2.2) := by
    have : cross (subPt t.1 t.2.2) (subPt t.2.1 t.2.2) = cross (subPt t.2.1 t.1) (subPt t.2.2 t.1) := by
      simp [cross, subPt]; ring
    have ht' : 0 < cross (subPt t.2.1 t.1) (subPt t.2.2 t.1) := ht
    linarith [ht']
  let uAB := smulPt (1 / normPt (subPt t.2.1 t.1)) (t.2.1.2 - t.1.2, -(t.2.1.1 - t.1.1))
  let uBC := smulPt (1 / normPt (subPt t.2.2 t.2.1)) (t.2.2.2 - t.2.1.2, -(t.2.2.1 - t.2.1.1))
  obtain ⟨huAB_unit, hAB_eq, hC_lt, huAB_uniq, _⟩ := edge_normal_exists_and_unique t.1 t.2.1 t.2.2 ht
  obtain ⟨huBC_unit, hBC_eq, hA_lt, huBC_uniq, _⟩ := edge_normal_exists_and_unique t.2.1 t.2.2 t.1 hcr_BC
  obtain ⟨huCA_unit, hCA_eq, hB_lt, huCA_uniq, _⟩ := edge_normal_exists_and_unique t.2.2 t.1 t.2.1 hcr_CA
  have hT_ABC : ∀ w, hT t w = max (dot t.1 w) (max (dot t.2.1 w) (dot t.2.2 w)) := fun _ => rfl
  have hT_BCA : ∀ w, hT t w = max (dot t.2.1 w) (max (dot t.2.2 w) (dot t.1 w)) := fun w => by
    simp only [hT]; ac_rfl
  have hT_CAB : ∀ w, hT t w = max (dot t.2.2 w) (max (dot t.1 w) (dot t.2.1 w)) := fun w => by
    simp only [hT]; ac_rfl
  -- Every v ∈ Uminus lies in one of the 3 open cones!
  have hUminus_in_cones : ∀ v ∈ Uminus,
      rel v ∈ Set.Ioo 0 (rel uAB) ∨ rel v ∈ Set.Ioo (rel uAB) (rel uBC) ∨
        rel v ∈ Set.Ioo (rel uBC) (2 * Real.pi) := by
    intro v hv
    have hv_mem := (hrel_prop v hv.1).1
    have hne0 : rel v ≠ 0 := by
      intro h0
      have hv_eq : v = uCA := hrel_inj hv.1 huCA_unit (by dsimp only [uCA]; exact h0.trans hrel_uCA.symm)
      rw [hv_eq] at hv
      exact hno_Uminus_edge t.2.2 t.1 t.2.1 uCA hcr_CA hT_CAB hv hCA_eq hB_lt
    have hneAB : rel v ≠ rel uAB := by
      intro h0
      have hv_eq : v = uAB := hrel_inj hv.1 huAB_unit h0
      rw [hv_eq] at hv
      exact hno_Uminus_edge t.1 t.2.1 t.2.2 uAB ht hT_ABC hv hAB_eq hC_lt
    have hneBC : rel v ≠ rel uBC := by
      intro h0
      have hv_eq : v = uBC := hrel_inj hv.1 huBC_unit h0
      rw [hv_eq] at hv
      exact hno_Uminus_edge t.2.1 t.2.2 t.1 uBC hcr_BC hT_BCA hv hBC_eq hA_lt
    rcases lt_trichotomy (rel v) (rel uAB) with h1 | h1 | h1
    · exact Or.inl ⟨lt_of_le_of_ne hv_mem.1 hne0.symm, h1⟩
    · exact absurd h1 hneAB
    · rcases lt_trichotomy (rel v) (rel uBC) with h2 | h2 | h2
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact absurd h2 hneBC
      · exact Or.inr (Or.inr ⟨h2, hv_mem.2⟩)
  -- Check parity of σPt: either even indices are Uminus or odd indices are Uminus!
  -- Actually let's define the 3 Uminus indices and 3 Uplus indices from σPt 0!
  have hσ_val : ∀ k : Fin 6, σPt k = 1 ∨ σPt k = -1 := fun k => by
    rcases (huOf_spec (xOrd k) (hxOrd_spec k).1).2.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
  have hσ_step : ∀ k : Fin 6, σPt k = (-1 : ℝ) ^ (k : ℕ) * σPt 0 := by
    intro k
    induction' k using Fin.induction with k ih
    · simp
    · have h1 := hsign_alt k.castSucc
      have hnext : next6 k.castSucc = k.succ := Fin.ext (by simp [next6]; omega)
      rw [hnext] at h1
      have h2 : σPt k.succ = -σPt k.castSucc := by linarith
      rw [h2, ih]
      simp [pow_succ]
  -- Helper: given three indices i0 < i1 < i2 in Fin 6 that are in Uminus, and interspersed indices j0, j1, j2 in Uplus:
  have hfinish_with_order : ∀ (v0 v1 v2 u0 u1 u2 : Point),
      v0 ∈ Uminus → v1 ∈ Uminus → v2 ∈ Uminus →
      u0 ∈ Uplus → u1 ∈ Uplus → u2 ∈ Uplus →
      rel v0 < rel u0 → rel u0 < rel v1 → rel v1 < rel u1 →
      rel u1 < rel v2 → (rel u2 < rel v0 ∨ rel v2 < rel u2) →
      alternates t e := by
    intro v0 v1 v2 u0 u1 u2 hv0 hv1 hv2 hu0 hu1 hu2 h1 h2 h3 h4 h56
    -- By pigeonhole and at_most_one_Uminus, v0 ∈ VA, v1 ∈ VB, v2 ∈ VC (up to cyclic shift? No! rel v0 < rel v1 < rel v2)!
    -- Wait: rel v0 < rel v1 < rel v2, and all 3 are in (0, 2π), partitioned into (0, rel uAB), (rel uAB, rel uBC), (rel uBC, 2π)!
    -- Since each interval has AT MOST ONE of {v0, v1, v2}, strict order rel v0 < rel v1 < rel v2 FORCES:
    --   v0 ∈ (0, rel uAB), v1 ∈ (rel uAB, rel uBC), v2 ∈ (rel uBC, 2π)!!
    have hcone_uniq : ∀ (a b : Point), a ∈ Uminus → b ∈ Uminus →
        ((rel a ∈ Set.Ioo 0 (rel uAB) ∧ rel b ∈ Set.Ioo 0 (rel uAB)) ∨
         (rel a ∈ Set.Ioo (rel uAB) (rel uBC) ∧ rel b ∈ Set.Ioo (rel uAB) (rel uBC)) ∨
         (rel a ∈ Set.Ioo (rel uBC) (2 * Real.pi) ∧ rel b ∈ Set.Ioo (rel uBC) (2 * Real.pi))) →
        a = b := by
      intro a b ha hb hsame
      rcases hsame with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
      · obtain ⟨haB, haC⟩ := (hVA a ha.1).mpr ha1
        obtain ⟨hbB, hbC⟩ := (hVA b hb.1).mpr hb1
        exact hat_most_one_Uminus t.1 a b (fun w => le_max_left _ _) ha hb
          (by rw [hT_ABC, max_eq_left (max_le haB.le haC.le)])
          (by rw [hT_ABC, max_eq_left (max_le hbB.le hbC.le)])
      · obtain ⟨haA, haC⟩ := (hVB a ha.1).mpr ha1
        obtain ⟨hbA, hbC⟩ := (hVB b hb.1).mpr hb1
        exact hat_most_one_Uminus t.2.1 a b (fun w => le_trans (le_max_left _ _) (le_max_right _ _)) ha hb
          (by rw [hT_BCA, max_eq_left (max_le haC.le haA.le)])
          (by rw [hT_BCA, max_eq_left (max_le hbC.le hbA.le)])
      · obtain ⟨haA, haB⟩ := (hVC a ha.1).mpr ha1
        obtain ⟨hbA, hbB⟩ := (hVC b hb.1).mpr hb1
        exact hat_most_one_Uminus t.2.2 a b (fun w => le_trans (le_max_right _ _) (le_max_right _ _)) ha hb
          (by rw [hT_CAB, max_eq_left (max_le haA.le haB.le)])
          (by rw [hT_CAB, max_eq_left (max_le hbA.le hbB.le)])
    have hv0_ne1 : v0 ≠ v1 := fun heq => by subst heq; linarith
    have hv1_ne2 : v1 ≠ v2 := fun heq => by subst heq; linarith
    have hv0_ne2 : v0 ≠ v2 := fun heq => by subst heq; linarith
    have hv012_lt : rel v0 < rel v1 ∧ rel v1 < rel v2 := ⟨by linarith, by linarith⟩
    have hv0_in : rel v0 ∈ Set.Ioo 0 (rel uAB) := by
      rcases hUminus_in_cones v0 hv0 with h | h | h
      · exact h
      · rcases hUminus_in_cones v1 hv1 with g | g | g
        · linarith [h.1, g.2]
        · exact absurd (hcone_uniq v0 v1 hv0 hv1 (Or.inr (Or.inl ⟨h, g⟩))) hv0_ne1
        · rcases hUminus_in_cones v2 hv2 with k | k | k
          · linarith [h.1, k.2]
          · linarith [g.1, k.2]
          · exact absurd (hcone_uniq v1 v2 hv1 hv2 (Or.inr (Or.inr ⟨g, k⟩))) hv1_ne2
      · rcases hUminus_in_cones v1 hv1 with g | g | g
        · linarith [h.1, g.2, hrel_AB.2, hrel_BC.1]
        · linarith [h.1, g.2]
        · exact absurd (hcone_uniq v0 v1 hv0 hv1 (Or.inr (Or.inr ⟨h, g⟩))) hv0_ne1
    have hv1_in : rel v1 ∈ Set.Ioo (rel uAB) (rel uBC) := by
      rcases hUminus_in_cones v1 hv1 with h | h | h
      · exact absurd (hcone_uniq v0 v1 hv0 hv1 (Or.inl ⟨hv0_in, h⟩)) hv0_ne1
      · exact h
      · rcases hUminus_in_cones v2 hv2 with g | g | g
        · linarith [h.1, g.2, hrel_AB.2, hrel_BC.1]
        · linarith [h.1, g.2]
        · exact absurd (hcone_uniq v1 v2 hv1 hv2 (Or.inr (Or.inr ⟨h, g⟩))) hv1_ne2
    have hv2_in : rel v2 ∈ Set.Ioo (rel uBC) (2 * Real.pi) := by
      rcases hUminus_in_cones v2 hv2 with h | h | h
      · linarith [hv1_in.1, h.2]
      · exact absurd (hcone_uniq v1 v2 hv1 hv2 (Or.inr (Or.inl ⟨hv1_in, h⟩))) hv1_ne2
      · exact h
    -- Now prove u0 = uAB, u1 = uBC, u2 = uCA!
    have hu0_eq : u0 = uAB := by
      have hu0_mem := (hrel_prop u0 hu0.1).1
      rcases lt_trichotomy (rel u0) (rel uAB) with hlt | heq | hgt
      · exfalso
        have hVA0 := (hVA u0 hu0.1).mpr ⟨by linarith [hv0_in.1], hlt⟩
        have hVAv := (hVA v0 hv0.1).mpr hv0_in
        exact hno_Uplus_cone t.1 t.2.1 t.2.2 u0 v0 hT_ABC hu0 hv0 hVA0.1 hVA0.2 hVAv.1 hVAv.2
      · exact hrel_inj hu0.1 huAB_unit heq
      · exfalso
        have hVB0 := (hVB u0 hu0.1).mpr ⟨hgt, by linarith [hv1_in.2]⟩
        have hVBv := (hVB v1 hv1.1).mpr hv1_in
        exact hno_Uplus_cone t.2.1 t.2.2 t.1 u0 v1 hT_BCA hu0 hv1 hVB0.2 hVB0.1 hVBv.2 hVBv.1
    have hu1_eq : u1 = uBC := by
      rcases lt_trichotomy (rel u1) (rel uBC) with hlt | heq | hgt
      · exfalso
        have hVB1 := (hVB u1 hu1.1).mpr ⟨by linarith [hv1_in.1], hlt⟩
        have hVBv := (hVB v1 hv1.1).mpr hv1_in
        exact hno_Uplus_cone t.2.1 t.2.2 t.1 u1 v1 hT_BCA hu1 hv1 hVB1.2 hVB1.1 hVBv.2 hVBv.1
      · exact hrel_inj hu1.1 huBC_unit heq
      · exfalso
        have hVC1 := (hVC u1 hu1.1).mpr ⟨hgt, by linarith [hv2_in.2]⟩
        have hVCv := (hVC v2 hv2.1).mpr hv2_in
        exact hno_Uplus_cone t.2.2 t.1 t.2.1 u1 v2 hT_CAB hu1 hv2 hVC1.1 hVC1.2 hVCv.1 hVCv.2
    have hu2_eq : u2 = uCA := by
      have hu2_mem := (hrel_prop u2 hu2.1).1
      rcases h56 with hlt | hgt
      · by_cases h0 : rel u2 = 0
        · exact hrel_inj hu2.1 huCA_unit (by dsimp only [uCA]; exact h0.trans hrel_uCA.symm)
        · exfalso
          have hVA2 := (hVA u2 hu2.1).mpr ⟨lt_of_le_of_ne hu2_mem.1 (Ne.symm h0), by linarith [hv0_in.2]⟩
          have hVAv := (hVA v0 hv0.1).mpr hv0_in
          exact hno_Uplus_cone t.1 t.2.1 t.2.2 u2 v0 hT_ABC hu2 hv0 hVA2.1 hVA2.2 hVAv.1 hVAv.2
      · exfalso
        have hVC2 := (hVC u2 hu2.1).mpr ⟨by linarith [hv2_in.1], hu2_mem.2⟩
        have hVCv := (hVC v2 hv2.1).mpr hv2_in
        exact hno_Uplus_cone t.2.2 t.1 t.2.1 u2 v2 hT_CAB hu2 hv2 hVC2.1 hVC2.2 hVCv.1 hVCv.2
    have hV0 := (hVA v0 hv0.1).mpr hv0_in
    have hV1 := (hVB v1 hv1.1).mpr hv1_in
    have hV2 := (hVC v2 hv2.1).mpr hv2_in
    refine ⟨d, hd, hw, ⟨⟨uAB, huAB_unit, hAB_eq, hC_lt, ?_⟩, ⟨v0, hv0.1, hV0.1, hV0.2, hv0.2⟩⟩,
      ⟨⟨uBC, huBC_unit, hBC_eq, hA_lt, ?_⟩, ⟨v1, hv1.1, hV1.2, hV1.1, hv1.2⟩⟩,
      ⟨⟨uCA, huCA_unit, hCA_eq, hB_lt, ?_⟩, ⟨v2, hv2.1, hV2.1, hV2.2, hv2.2⟩⟩⟩
    · rw [← hu0_eq]; exact hu0.2
    · rw [← hu1_eq]; exact hu1.2
    · rw [← hu2_eq]; exact hu2.2
  -- Dispatch on σPt 0 = 1 vs σPt 0 = -1
  have hmem_U : ∀ k : Fin 6, (σPt k = 1 → wPt k ∈ Uplus) ∧ (σPt k = -1 → wPt k ∈ Uminus) := by
    intro k
    rcases (huOf_spec (xOrd k) (hxOrd_spec k).1).2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun _ => h2, fun h => by linarith⟩
    · exact ⟨fun h => by linarith, fun _ => h2⟩
  have hord_lt : ∀ i j : Fin 6, i < j → rel (wPt i) < rel (wPt j) := by
    intro i j hij
    rw [(hxOrd_spec i).2, (hxOrd_spec j).2]
    exact ord.strictMono hij
  rcases hσ_val 0 with h0_1 | h0_m1
  · -- Even indices are Uplus, odd indices are Uminus: v0=1, u0=2, v1=3, u1=4, v2=5, u2=0 (shifted by 2π!)
    -- Wait: u2 = wPt 0 has rel (wPt 0) < rel (wPt 1)! Note in hfinish_with_order, u2 = wPt 0 is < rel v0!
    -- Check hu2_eq in hfinish_with_order! Wait: in hfinish_with_order we had rel v2 < rel u2 < rel v0 + 2π!
    -- If u2 = wPt 0, then rel(wPt 0) + 2π satisfies rel v2 < 2π ≤ rel(wPt 0) + 2π < rel v0 + 2π!
    -- Wait: in hu2_eq we checked `rcases lt_or_ge (rel u2) (rel v0)`, which ALREADY handles BOTH rel u2 < rel v0 AND rel u2 > rel v2!!
    -- Actually, we can just write a clean direct proof or check `rel u2 < rel v0 ∨ rel v2 < rel u2` in hfinish_with_order!
    -- Let's check: if σPt 0 = 1, wPt 1, 3, 5 ∈ Uminus and wPt 2, 4, 0 ∈ Uplus!
    -- Wait: rel (wPt 0) < rel (wPt 1) < rel (wPt 2) < rel (wPt 3) < rel (wPt 4) < rel (wPt 5) < rel (wPt 0) + 2π!
    -- In hfinish_with_order, let's replace `rel v2 < rel u2 ∧ rel u2 < rel v0 + 2π` by `(rel u2 < rel v0 ∨ rel v2 < rel u2)`!
    -- Even better: for σPt 0 = 1, rel (wPt 0) < rel (wPt 1) holds, and for σPt 0 = -1, rel (wPt 4) < rel (wPt 5)!
    -- Wait: for σPt 0 = -1: v0=0, u0=1, v1=2, u1=3, v2=4, u2=5, so rel v2 < rel u2 < 2π < rel v0 + 2π!
    -- For σPt 0 = 1: v0=1, u0=2, v1=3, u1=4, v2=5, u2=0, so rel u2 < rel v0!
    -- Both satisfy (rel u2 < rel v0 ∨ rel v2 < rel u2)!
    -- Wait: let's just check hfinish_with_order: h5 and h6 weren't used except in hu2_eq!
    -- Oh! Wait: in hfinish_with_order above, we required h5 : rel v2 < rel u2 and h6 : rel u2 < rel v0 + 2π!
    -- So for σPt 0 = 1, we'd have rel (wPt 0) < rel (wPt 1), NOT rel (wPt 5) < rel (wPt 0).
    -- Instead of rewriting hfinish_with_order, let's just add 0? No, `h5` IS false if `u2 = wPt 0`!
    -- Look! Wait: in `hfinish_with_order`, let's just check BOTH cases cleanly right here? No, `hfinish_with_order` is already proved above!
    -- Actually, look at line 4769: `hfinish_with_order` is inside THIS proof, we can just replace `rel v2 < rel u2 → rel u2 < rel v0 + 2 * Real.pi →` with `(rel u2 < rel v0 ∨ rel v2 < rel u2) →`!
    -- Let's double check! Does `(rel u2 < rel v0 ∨ rel v2 < rel u2)` work in `hu2_eq`?!
    -- YES!! Look at `hu2_eq`:
    --   - If `rel u2 < rel v0`: either `rel u2 = 0` (`u2 = uCA`) or `rel u2 ∈ (0, rel v0) ⊆ (0, rel uAB)` (contradicts `hno_Uplus_cone`!).
    --   - If `rel v2 < rel u2`: `rel u2 ∈ (rel v2, 2π) ⊆ (rel uBC, 2π)` (contradicts `hno_Uplus_cone`!).
    -- ZERO extra hypotheses needed!!
    exact hfinish_with_order (wPt 1) (wPt 3) (wPt 5) (wPt 2) (wPt 4) (wPt 0)
      ((hmem_U 1).2 (by rw [hσ_step 1, h0_1]; norm_num))
      ((hmem_U 3).2 (by rw [hσ_step 3, h0_1]; norm_num))
      ((hmem_U 5).2 (by rw [hσ_step 5, h0_1]; norm_num))
      ((hmem_U 2).1 (by rw [hσ_step 2, h0_1]; norm_num))
      ((hmem_U 4).1 (by rw [hσ_step 4, h0_1]; norm_num))
      ((hmem_U 0).1 h0_1)
      (hord_lt 1 2 (by decide)) (hord_lt 2 3 (by decide)) (hord_lt 3 4 (by decide))
      (hord_lt 4 5 (by decide)) (Or.inl (hord_lt 0 1 (by decide)))
  · exact hfinish_with_order (wPt 0) (wPt 2) (wPt 4) (wPt 1) (wPt 3) (wPt 5)
      ((hmem_U 0).2 h0_m1)
      ((hmem_U 2).2 (by rw [hσ_step 2, h0_m1]; norm_num))
      ((hmem_U 4).2 (by rw [hσ_step 4, h0_m1]; norm_num))
      ((hmem_U 1).1 (by rw [hσ_step 1, h0_m1]; norm_num))
      ((hmem_U 3).1 (by rw [hσ_step 3, h0_m1]; norm_num))
      ((hmem_U 5).1 (by rw [hσ_step 5, h0_m1]; norm_num))
      (hord_lt 0 1 (by decide)) (hord_lt 1 2 (by decide)) (hord_lt 2 3 (by decide))
      (hord_lt 3 4 (by decide)) (Or.inr (hord_lt 4 5 (by decide)))

-- Section 5: Main theorem

lemma main_pos_orient {t : Triangle} (ht : posOrient t) :
    (∃! e : Ellipse, best t e) ∧
    (∀ e : Ellipse, positive e → (best t e ↔ alternates t e)) := by
  have ht_tri : triangle t := by
    have ht' : 0 < cross (subPt t.2.1 t.1) (subPt t.2.2 t.1) := ht
    intro h; apply ht'.ne'; simp [cross, subPt]; linarith
  obtain ⟨e0, he0_best⟩ := exists_best_ellipse ht_tri
  have he0_alt : alternates t e0 := best_imp_alternates ht he0_best
  obtain ⟨_, huniq⟩ := alternates_imp_best_and_unique ht he0_best.1 he0_alt
  refine ⟨⟨e0, he0_best, fun f hf => huniq f hf.1 _ hf.2.choose_spec.1 ?_⟩, fun e he => ?_⟩
  · exact hf.2.choose_spec.2 e0 he0_best.1 he0_alt.choose he0_alt.choose_spec.2.1
  · constructor
    · intro hb; exact best_imp_alternates ht hb
    · intro ha; exact (alternates_imp_best_and_unique ht he ha).1

end OMA.P_mo_438626_c2

theorem OMA.solution : type_of% @OMA.S_mo_438626_c2.main := by
  intro t ht
  have hcr_ne : OMA.P_mo_438626_c2.cross (OMA.P_mo_438626_c2.subPt t.2.1 t.1)
      (OMA.P_mo_438626_c2.subPt t.2.2 t.1) ≠ 0 := by
    intro h; apply ht
    simp only [OMA.P_mo_438626_c2.cross, OMA.P_mo_438626_c2.subPt] at h
    linarith
  rcases lt_or_gt_of_ne hcr_ne with hneg | hpos
  · have hpos' : OMA.P_mo_438626_c2.posOrient (t.1, t.2.2, t.2.1) := by
      simp only [OMA.P_mo_438626_c2.posOrient, OMA.P_mo_438626_c2.cross, OMA.P_mo_438626_c2.subPt] at hneg ⊢
      linarith
    obtain ⟨h1, h2⟩ := OMA.P_mo_438626_c2.main_pos_orient hpos'
    refine ⟨?_, ?_⟩
    · rcases h1 with ⟨e, he1, he2⟩
      exact ⟨e, (OMA.P_mo_438626_c2.swap_best_iff t.1 t.2.1 t.2.2 e).mp he1,
        fun f hf => he2 f ((OMA.P_mo_438626_c2.swap_best_iff t.1 t.2.1 t.2.2 f).mpr hf)⟩
    · intro e he
      rw [← OMA.P_mo_438626_c2.swap_best_iff t.1 t.2.1 t.2.2 e,
          ← OMA.P_mo_438626_c2.swap_alternates_iff t.1 t.2.1 t.2.2 e]
      exact h2 e he
  · exact OMA.P_mo_438626_c2.main_pos_orient hpos



