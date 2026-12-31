import OMAStatements.S_mo_34671_c2

namespace OMA.P_mo_34671_c2

open Real Set Filter Topology

/-- entropy of the two-point distribution `(exp (-u), exp (-v))` -/
noncomputable def ent (u v : ℝ) : ℝ := exp (-u) * u + exp (-v) * v

/-- cross entropy of `(exp (-u), exp (-v))` against `(exp (-a), exp (-b))` -/
noncomputable def crs (u v a b : ℝ) : ℝ := exp (-u) * a + exp (-v) * b

/-- the constant `κ` of the lower bound for the relative entropy -/
noncomputable def kap (u v : ℝ) : ℝ :=
  (2 * exp (-v) * ent u v + exp (-u) * u ^ 2) / (2 * exp (-v) * ent u v * u)

private lemma weight_bound {u v : ℝ} (hw : exp (-u) + exp (-v) = 1) :
    u * exp (-u) ≤ exp (-v) := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp u) (exp_pos (-u)).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h
  linarith

lemma two_ent {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : exp (-u) + exp (-v) = 1) :
    u * v ≤ 2 * ent u v := by
  have h₁ := weight_bound hw
  have h₂ := weight_bound (u := v) (v := u) (by linarith)
  unfold ent
  by_cases h : 1 / 2 ≤ exp (-v)
  · linarith [mul_le_mul_of_nonneg_left h₂ hu.le, mul_le_mul_of_nonneg_left h
      (mul_pos hu hv).le, mul_pos (exp_pos (-v)) hv]
  · have h' : 1 / 2 ≤ exp (-u) := by linarith
    linarith [mul_le_mul_of_nonneg_left h₁ hv.le, mul_le_mul_of_nonneg_left h'
      (mul_pos hu hv).le, mul_pos (exp_pos (-u)) hu]

lemma kap_half {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : exp (-u) + exp (-v) = 1) :
    1 / 2 ≤ kap u v * exp (-v) := by
  have he : 0 < ent u v := by unfold ent; positivity
  unfold kap
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_left (two_ent hu hv hw) (exp_pos (-v)).le
  have h' := mul_le_mul_of_nonneg_left h (exp_pos (-v)).le
  unfold ent at h' ⊢
  linarith

lemma kap_third {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : exp (-u) + exp (-v) = 1) :
    2 ≤ 3 * (kap u v * exp (-v)) + exp (-v) := by
  by_cases h : exp (-u) ≤ 1 / 2
  · linarith [kap_half hu hv hw]
  have he : 0 < ent u v := by unfold ent; positivity
  have h' : exp (-u) ≤ kap u v * exp (-v) := by
    unfold kap
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_left (weight_bound hw) (show 0 ≤ 2 * exp (-v) * ent u v by positivity)
    linarith [show 0 ≤ exp (-u) * u ^ 2 * exp (-v) by positivity]
  linarith

private lemma slope_bound {w κ x : ℝ} (hw : 0 < w) (hκ : 0 < κ)
    (h1 : 1 / 2 ≤ κ * w) (h2 : 2 ≤ 3 * (κ * w) + w) (hx : 0 ≤ x) :
    (2 * x + κ * x ^ 2) / (2 * w * (1 + κ * x) ^ 2) ≤
      (exp x - 1) / (exp x - 1 + w) := by
  let z := x + x ^ 2 / 2
  have hz : 0 ≤ z := by unfold z; positivity
  have hze : z ≤ exp x - 1 := by unfold z; linarith [quadratic_le_exp_of_nonneg hx]
  have he : 0 ≤ exp x - 1 := hz.trans hze
  calc
    _ ≤ z / (z + w) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h₁ := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h2)
      have h₂ := mul_nonneg (mul_nonneg (pow_nonneg hx 3) (show 0 ≤ κ + 1 by positivity))
        (show 0 ≤ 2 * κ * w - 1 by linarith)
      have h₃ := mul_nonneg (mul_nonneg (pow_nonneg hx 4) hκ.le) (sub_nonneg.mpr h1)
      unfold z
      linarith
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_right hze hw.le]

lemma K_lower {w₁ w₂ κ s : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hκ : 0 < κ)
    (h1 : 1 / 2 ≤ κ * w₂) (h2 : 2 ≤ 3 * (κ * w₂) + w₂) (hs : 0 ≤ s) :
    w₁ * s ^ 2 / (2 * w₂ * (1 + κ * s)) ≤
      w₁ * s - w₂ * (log (1 - w₁ * exp (-s)) - log w₂) := by
  let f := fun x : ℝ => w₁ * x - w₂ * (log (1 - w₁ * exp (-x)) - log w₂) -
    w₁ * x ^ 2 / (2 * w₂ * (1 + κ * x))
  have hd (x : ℝ) (hx : 0 ≤ x) : ∃ d, HasDerivAt f d x ∧ 0 ≤ d := by
    have hpos : 0 < 1 - w₁ * exp (-x) := by
      have h := exp_le_exp_of_le (show -x ≤ 0 by linarith)
      rw [exp_zero] at h
      linarith [mul_le_mul_of_nonneg_left h hw₁.le]
    have hi := hasDerivAt_id' x
    have hl := ((hi.neg.exp.const_mul w₁).const_sub 1).log hpos.ne'
    have hr := ((hi.pow 2).const_mul w₁).div
      (((hi.const_mul κ).const_add 1).const_mul (2 * w₂))
      (show 2 * w₂ * (1 + κ * x) ≠ 0 by positivity)
    refine ⟨_, ((hi.const_mul w₁).sub ((hl.sub_const (log w₂)).const_mul w₂)).sub hr, ?_⟩
    have he : 0 < exp x - 1 + w₂ := by linarith [add_one_le_exp x]
    have h := mul_le_mul_of_nonneg_left (slope_bound hw₂ hκ h1 h2 hx) hw₁.le
    rw [sub_nonneg]
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
    · simp only [Pi.pow_apply]
      field_simp
      <;> ring
    · simp only [Pi.neg_apply]
      rw [exp_neg, show exp x - 1 + w₂ = exp x - w₁ by linarith]
      have hn : exp x - w₁ ≠ 0 := by linarith
      field_simp
      <;> rw [show w₂ = 1 - w₁ by linarith]
      <;> ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro x hx
      obtain ⟨d, h, _⟩ := hd x hx
      exact h.continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨d, h, _⟩ := hd x (interior_subset hx)
      exact h.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨d, h, hn⟩ := hd x (interior_subset hx)
      rw [h.deriv]
      exact hn
  have h := hm (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (show s ∈ Ici 0 from hs) hs
  have hzero : f 0 = 0 := by simp [f, show 1 - w₁ = w₂ by linarith]
  rw [hzero] at h
  exact sub_nonneg.mp h

private lemma gap_bound {u v a b : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hw : exp (-u) + exp (-v) = 1) (hp : exp (-a) + exp (-b) = 1) (hua : u ≤ a) :
    exp (-u) * (a - u) ^ 2 / (2 * exp (-v) * (1 + kap u v * (a - u))) ≤
      crs u v a b - ent u v := by
  have he : 0 < ent u v := by unfold ent; positivity
  have hk : 0 < kap u v := by unfold kap; positivity
  have h := K_lower (exp_pos _) (exp_pos _) hw hk (kap_half hu hv hw)
    (kap_third hu hv hw) (sub_nonneg.mpr hua)
  rw [← exp_add, show -u + -(a - u) = -a by ring, show 1 - exp (-a) = exp (-b) by linarith,
    log_exp, log_exp] at h
  unfold crs ent
  exact h.trans (le_of_eq (by ring))

lemma star {u v a b : ℝ} (hu : 0 < u) (hv : 0 < v) (_hb : 0 < b)
    (hw : exp (-u) + exp (-v) = 1) (hp : exp (-a) + exp (-b) = 1) (hua : u ≤ a) :
    exp (-u) * u * (a - u) * (a * v - b * u) ≤ 2 * a * ent u v * (crs u v a b - ent u v) := by
  have he : 0 < ent u v := by unfold ent; positivity
  have hs : 0 ≤ a - u := sub_nonneg.mpr hua
  have hk : 0 < kap u v := by unfold kap; positivity
  have h := gap_bound hu hv hw hp hua
  rw [div_le_iff₀ (by positivity)] at h
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ ent u v * u by positivity)
  have hkap : ent u v * u * (2 * exp (-v) * (1 + kap u v * (a - u))) =
      2 * a * ent u v * exp (-v) + exp (-u) * u ^ 2 * (a - u) := by
    unfold kap
    field_simp
    ring
  rw [← mul_assoc (ent u v * u) (crs u v a b - ent u v), mul_right_comm (ent u v * u), hkap] at h'
  apply le_of_mul_le_mul_left _ (exp_pos (-v))
  unfold crs ent at h' ⊢
  linarith

lemma key_le {u v a b q : ℝ} (hu : 0 < u) (hv : 0 < v) (hb : 0 < b)
    (hw : exp (-u) + exp (-v) = 1) (hp : exp (-a) + exp (-b) = 1)
    (hq : 0 < q) (hqa : q * a ≤ u) (hua : u ≤ a) :
    q * (1 - q) * (exp (-u) * exp (-v)) * (a * v - b * u) ^ 2 ≤
      2 * ent u v * (crs u v a b - ent u v) * (ent u v - q * crs u v a b) := by
  have ha := hu.trans_le hua
  have hs : 0 ≤ a - u := sub_nonneg.mpr hua
  have hvb : b ≤ v := by
    have h := exp_le_exp_of_le (neg_le_neg hua)
    have hl : exp (-v) ≤ exp (-b) := by linarith
    linarith [exp_le_exp.mp hl]
  have hg : 0 ≤ a * v - b * u :=
    sub_nonneg.mpr ((mul_le_mul hvb hua hu.le hv.le).trans_eq (mul_comm v a))
  have hk : 0 ≤ crs u v a b - ent u v := by
    have he : 0 < ent u v := by unfold ent; positivity
    have hk' : 0 < kap u v := by unfold kap; positivity
    exact le_trans (by positivity) (gap_bound hu hv hw hp hua)
  have hc : 0 ≤ ent u v - q * crs u v a b := by
    have h := mul_le_mul_of_nonneg_left hqa (exp_pos (-u)).le
    have h' : q * b ≤ v := (mul_le_mul_of_nonneg_right
      (show q ≤ 1 by apply le_of_mul_le_mul_right _ ha; linarith) hb.le).trans (by simpa using hvb)
    unfold ent crs
    linarith [mul_le_mul_of_nonneg_left h' (exp_pos (-v)).le]
  have factor : 0 ≤ u * (a - u) * crs u v a b - exp (-v) * (a * v - b * u) * (u + q * a - a) := by
    have he := mul_nonneg (mul_pos hu ha).le hk
    have hf := mul_nonneg (mul_nonneg (exp_pos (-v)).le hg) (sub_nonneg.mpr hqa)
    have hi := mul_nonneg (mul_nonneg (exp_pos (-v)).le hs) hg
    unfold crs ent at he
    unfold crs
    linarith
  have h : a * q * (1 - q) * exp (-v) * (a * v - b * u) ≤
      u * (a - u) * (ent u v - q * crs u v a b) := by
    apply le_of_mul_le_mul_left _ ha
    have h' := mul_nonneg (sub_nonneg.mpr hqa) factor
    unfold crs at h'
    unfold crs ent
    linarith
  apply le_of_mul_le_mul_left _ ha
  have h' := mul_le_mul_of_nonneg_left h (mul_nonneg (exp_pos (-u)).le hg)
  have h'' := mul_le_mul_of_nonneg_right (star hu hv hb hw hp hua) hc
  linarith

theorem key {u v a b q : ℝ} (hu : 0 < u) (hv : 0 < v) (ha : 0 < a) (hb : 0 < b)
    (hw : exp (-u) + exp (-v) = 1) (hp : exp (-a) + exp (-b) = 1)
    (hq : 0 < q) (hqa : q * a ≤ u) (hqb : q * b ≤ v) :
    q * (1 - q) * (exp (-u) * exp (-v)) * (a * v - b * u) ^ 2 ≤
      2 * ent u v * (crs u v a b - ent u v) * (ent u v - q * crs u v a b) := by
  by_cases h : u ≤ a
  · exact key_le hu hv hb hw hp hq hqa h
  have hvb : v ≤ b := by
    have h' := exp_le_exp_of_le (neg_le_neg (le_of_not_ge h))
    have hl : exp (-b) ≤ exp (-v) := by linarith
    linarith [exp_le_exp.mp hl]
  have h' := key_le hv hu ha (by linarith) (by linarith) hq hqb hvb
  unfold ent crs at h' ⊢
  convert h' using 1 <;> ring

/-- the weight `(p s ^ r) ^ q` with `a = -log p`, `α = -log s` -/
noncomputable def W (a α : ℝ) (q : ℝ → ℝ) (r : ℝ) : ℝ := exp (-(q r * (a + r * α)))

noncomputable def M (a b α β : ℝ) (q : ℝ → ℝ) (r : ℝ) : ℝ :=
  W a α q r * (a + r * α) + W b β q r * (b + r * β)

noncomputable def chi (a b α β : ℝ) (q : ℝ → ℝ) (r : ℝ) : ℝ := W a α q r * α + W b β q r * β

noncomputable def crr (a b α β : ℝ) (q : ℝ → ℝ) (r : ℝ) : ℝ := W a α q r * a + W b β q r * b

/-- `q r` solves the implicit equation for every `r > 0` -/
def Sol (a b α β : ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ r > 0, 0 < q r ∧ q r < 1 ∧ W a α q r + W b β q r = 1

/-- the first derivative of `D` -/
noncomputable def D1 (a b α β : ℝ) (q : ℝ → ℝ) (r : ℝ) : ℝ :=
  q r * (crr a b α β q r - q r * M a b α β q r) / (M a b α β q r * (1 - q r) ^ 2)

/-- the second derivative of `D` -/
noncomputable def D2 (a b α β : ℝ) (q : ℝ → ℝ) (r : ℝ) : ℝ :=
  q r * (q r * (1 - q r) * r * (W a α q r * W b β q r) * (a * β - b * α) ^ 2 -
      2 * chi a b α β q r * (crr a b α β q r - q r * M a b α β q r) * M a b α β q r) /
    (M a b α β q r ^ 3 * (1 - q r) ^ 3)


-- The root and implicit differentiation arguments use julianibarz's
-- mathematics in upstream PR 174091 for the parent problem.

lemma exists_sol {a b α β : ℝ} (_ha : 0 < a) (_hb : 0 < b) (hα : 0 < α) (hβ : 0 < β)
    (hp : exp (-a) + exp (-b) = 1) : ∃ q : ℝ → ℝ, Sol a b α β q := by
  have roots (r : ℝ) : ∃ t : ℝ, 0 < r → 0 < t ∧ t < 1 ∧
      exp (-(t * (a + r * α))) + exp (-(t * (b + r * β))) = 1 := by
    by_cases hr : 0 < r
    · let f (x : ℝ) := exp (-(x * (a + r * α))) + exp (-(x * (b + r * β)))
      have h₀ : 1 < f 0 := by norm_num [f]
      have h₁ : f 1 < 1 := by
        refine lt_of_lt_of_eq ?_ hp
        dsimp [f]
        apply add_lt_add <;> rw [exp_lt_exp, one_mul] <;> linarith [mul_pos hr hα, mul_pos hr hβ]
      have hc : Continuous f := by unfold f; fun_prop
      obtain ⟨t, ⟨ht₀, ht₁⟩, he⟩ :=
        intermediate_value_Icc' zero_le_one hc.continuousOn (show 1 ∈ Icc (f 1) (f 0) from ⟨h₁.le, h₀.le⟩)
      refine ⟨t, fun _ => ⟨ht₀.lt_of_ne ?_, ht₁.lt_of_ne ?_, he⟩⟩
      · rintro rfl
        exact h₀.ne he.symm
      · rintro rfl
        exact h₁.ne he
    · exact ⟨0, fun h => (hr h).elim⟩
  choose q hq using roots
  exact ⟨q, hq⟩

lemma sol_unique {a b α β : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β)
    {q : ℝ → ℝ} (hq : Sol a b α β q) {r t : ℝ} (hr : 0 < r)
    (ht : exp (-(t * (a + r * α))) + exp (-(t * (b + r * β))) = 1) : t = q r := by
  have decrease {x y : ℝ} (hxy : x < y) :
      exp (-(y * (a + r * α))) + exp (-(y * (b + r * β))) <
      exp (-(x * (a + r * α))) + exp (-(x * (b + r * β))) := by
    apply add_lt_add <;> rw [exp_lt_exp, neg_lt_neg_iff] <;>
      apply mul_lt_mul_of_pos_right hxy <;> positivity
  have he := (hq r hr).2.2
  unfold W at he
  rcases lt_trichotomy t (q r) with h | h | h
  · exact ((decrease h).ne (he.trans ht.symm)).elim
  · exact h
  · exact ((decrease h).ne (ht.trans he.symm)).elim

lemma dImplicit {F : ℝ × ℝ → ℝ} {q : ℝ → ℝ} {r A B : ℝ}
    (smooth : ContDiff ℝ 1 F) (nz : B ≠ 0)
    (dx : HasDerivAt (fun x => F (x, q r)) A r)
    (dy : HasDerivAt (fun y => F (r, y)) B (q r))
    (unique : ∀ᶠ x in 𝓝 r, ∀ y, F (x, y) = F (r, q r) → y = q x) :
    HasDerivAt q (-(A / B)) r := by
  let L := fderiv ℝ F (r, q r)
  have strict : HasStrictFDerivAt F L (r, q r) :=
    smooth.contDiffAt.hasStrictFDerivAt one_ne_zero
  have first : L ∘L ContinuousLinearMap.inl ℝ ℝ ℝ = A • ContinuousLinearMap.id ℝ ℝ := by
    have chain := strict.hasFDerivAt.comp r (hasFDerivAt_prodMk_left (𝕜 := ℝ) r (q r))
    rw [chain.unique dx.hasFDerivAt]
    ext
    simp [mul_comm]
  have second : L ∘L ContinuousLinearMap.inr ℝ ℝ ℝ = B • ContinuousLinearMap.id ℝ ℝ := by
    have chain := strict.hasFDerivAt.comp (q r) (hasFDerivAt_prodMk_right (𝕜 := ℝ) r (q r))
    rw [chain.unique dy.hasFDerivAt]
    ext
    simp [mul_comm]
  let inv := B⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have right : (L ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) ∘L inv = ContinuousLinearMap.id ℝ ℝ := by
    rw [second]
    ext
    simp [inv, nz]
  have left : inv ∘L (L ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) = ContinuousLinearMap.id ℝ ℝ := by
    rw [second]
    ext
    simp [inv, nz]
  have invertible := ContinuousLinearMap.IsInvertible.of_inverse right left
  apply HasDerivAt.congr_of_eventuallyEq (f := strict.implicitFunctionOfProdDomain invertible)
  · have derivAt := (strict.hasStrictFDerivAt_implicitFunctionOfProdDomain invertible).hasFDerivAt.hasDerivAt
    rw [first, ContinuousLinearMap.inverse_eq right left] at derivAt
    simpa [inv, div_eq_mul_inv, mul_comm] using derivAt
  · filter_upwards [unique, strict.eventually_apply_implicitFunctionOfProdDomain invertible] with x hx he
    exact (hx _ he).symm

lemma dMpos {a b α β r : ℝ} {q : ℝ → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : 0 < α) (hβ : 0 < β) (hr : 0 < r) : 0 < M a b α β q r := by
  unfold M W
  positivity

lemma q_deriv {a b α β : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β)
    {q : ℝ → ℝ} (hq : Sol a b α β q) {r : ℝ} (hr : 0 < r) :
    HasDerivAt q (-(q r * chi a b α β q r / M a b α β q r)) r := by
  let F (z : ℝ × ℝ) := exp (-(z.2 * (a + z.1 * α))) + exp (-(z.2 * (b + z.1 * β)))
  have dx (c γ : ℝ) : HasDerivAt (fun x => exp (-(q r * (c + x * γ))))
      (W c γ q r * -(q r * γ)) r := by
    simpa only [Pi.neg_apply, W, one_mul] using
      ((((hasDerivAt_id' r).mul_const γ).const_add c).const_mul (q r)).neg.exp
  have dy (c γ : ℝ) : HasDerivAt (fun y => exp (-(y * (c + r * γ))))
      (W c γ q r * -(c + r * γ)) (q r) := by
    simpa only [Pi.neg_apply, W, one_mul] using ((hasDerivAt_id' (q r)).mul_const (c + r * γ)).neg.exp
  have hX : HasDerivAt (fun x => F (x, q r)) (-(q r * chi a b α β q r)) r := by
    refine ((dx a α).add (dx b β)).congr_deriv ?_
    unfold chi
    ring
  have hY : HasDerivAt (fun y => F (r, y)) (-M a b α β q r) (q r) := by
    refine ((dy a α).add (dy b β)).congr_deriv ?_
    unfold M
    ring
  have nz := neg_ne_zero.mpr (dMpos (q := q) ha hb hα hβ hr).ne'
  have sm : ContDiff ℝ 1 F := by unfold F; fun_prop
  have h := dImplicit sm nz hX hY (by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    intro y hy
    exact sol_unique ha hb hα hβ hq hx (hy.trans (hq r hr).2.2))
  simpa only [neg_div_neg_eq] using h

lemma D_deriv {a b α β : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β)
    {q : ℝ → ℝ} (hq : Sol a b α β q) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x => x * q x / (1 - q x)) (D1 a b α β q r) r := by
  have dq := q_deriv ha hb hα hβ hq hr
  have den := sub_pos.mpr (hq r hr).2.1
  have dm := dMpos (q := q) ha hb hα hβ hr
  have h := ((hasDerivAt_id' r).mul dq).div ((hasDerivAt_const r (1 : ℝ)).sub dq) den.ne'
  refine (h).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply, one_mul, zero_sub]
  unfold D1
  have rel : crr a b α β q r = M a b α β q r - r * chi a b α β q r := by
    unfold crr M chi
    ring
  rw [rel]
  field_simp
  ring

lemma dRatio {x m c h k dm dc dk z r : ℝ} (hm : m ≠ 0) (hx : 1 - x ≠ 0)
    (hk : k = c - x * m) (hdk : dk = dc - x * dm + x * h)
    (hcross : m * dc - c * (dm - h) = x * r * z / m) :
    ((-(x * h / m) * k + x * dk) * (m * (1 - x) ^ 2) -
        x * k * (dm * (1 - x) ^ 2 + m * (2 * (1 - x) * (0 - -(x * h / m))))) /
      (m * (1 - x) ^ 2) ^ 2 =
      x * (x * (1 - x) * r * z - 2 * h * k * m) / (m ^ 3 * (1 - x) ^ 3) := by
  have relation : m * (m * dk - k * dm + k * h) = x * r * z := by
    rw [hdk, hk]
    linear_combination (eq_div_iff hm).mp hcross
  field_simp
  linear_combination x * (1 - x) * relation

lemma dWeight {a α r : ℝ} {q : ℝ → ℝ} {d : ℝ} (dq : HasDerivAt q d r) :
    HasDerivAt (W a α q) (W a α q r * -(d * (a + r * α) + q r * α)) r := by
  unfold W
  simpa only [Pi.neg_apply, Pi.mul_apply, one_mul] using
    (dq.mul (((hasDerivAt_id' r).mul_const α).const_add a)).neg.exp

lemma dWeighted {a b α β r d : ℝ} {q : ℝ → ℝ}
    (dw : HasDerivAt (W a α q) (-d) r) (dv : HasDerivAt (W b β q) d r) :
    HasDerivAt (crr a b α β q) (d * (b - a)) r ∧
    HasDerivAt (chi a b α β q) (d * (β - α)) r ∧
    HasDerivAt (M a b α β q) (d * (b + r * β - (a + r * α)) + chi a b α β q r) r := by
  refine ⟨?_, ?_, ?_⟩
  · refine ((dw.mul_const a).add (dv.mul_const b)).congr_deriv ?_
    ring
  · refine ((dw.mul_const α).add (dv.mul_const β)).congr_deriv ?_
    ring
  · have dx (c γ : ℝ) : HasDerivAt (fun t => c + t * γ) γ r := by
      simpa only [one_mul] using ((hasDerivAt_id' r).mul_const γ).const_add c
    refine ((dw.mul (dx a α)).add (dv.mul (dx b β))).congr_deriv ?_
    unfold chi
    ring

lemma D1_deriv {a b α β : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β)
    {q : ℝ → ℝ} (hq : Sol a b α β q) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (D1 a b α β q) (D2 a b α β q r) r := by
  have dq := q_deriv ha hb hα hβ hq hr
  have hm := (dMpos (q := q) ha hb hα hβ hr).ne'
  have hx := (sub_pos.mpr (hq r hr).2.1).ne'
  let d := q r * (W a α q r * W b β q r) * (b * α - a * β) / M a b α β q r
  have dw : HasDerivAt (W a α q) (-d) r := by
    refine (dWeight (a := a) (α := α) dq).congr_deriv ?_
    unfold d chi
    field_simp
    <;> unfold M
    <;> ring
  have dv : HasDerivAt (W b β q) d r := by
    refine (dWeight (a := b) (α := β) dq).congr_deriv ?_
    unfold d chi
    field_simp
    <;> unfold M
    <;> ring
  obtain ⟨dc, _, dm⟩ := dWeighted dw dv
  have dk := dc.sub (dq.mul dm)
  have den := dm.mul (((hasDerivAt_const r (1 : ℝ)).sub dq).pow 2)
  refine ((dq.mul dk).div den (mul_ne_zero hm (pow_ne_zero 2 hx))).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  unfold D2
  rw [mul_assoc (q r * (1 - q r) * r)]
  apply dRatio (dc := d * (b - a)) (z := (W a α q r * W b β q r) * (a * β - b * α) ^ 2) hm hx rfl
  · field_simp
    <;> ring
  · rw [add_sub_cancel_right]
    unfold d
    field_simp
    <;> unfold M crr
    <;> rw [show W b β q r = 1 - W a α q r by linarith [(hq r hr).2.2]]
    <;> ring

lemma dEntropy (a u : ℝ) : exp (-u) * (u - a) ≤ exp (-a) - exp (-u) := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (u - a)) (exp_pos (-u)).le
  rw [mul_add, ← exp_add, show -u + (u - a) = -a by ring] at h
  linarith

lemma D1_nonneg {a b α β : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β)
    (hp : exp (-a) + exp (-b) = 1) {q : ℝ → ℝ} (hq : Sol a b α β q) {r : ℝ} (hr : 0 < r) :
    0 ≤ D1 a b α β q r := by
  have h := add_le_add (dEntropy a (q r * (a + r * α))) (dEntropy b (q r * (b + r * β)))
  have hw := (hq r hr).2.2
  unfold W at hw
  unfold D1
  apply div_nonneg _ (mul_nonneg (dMpos ha hb hα hβ hr).le (sq_nonneg _))
  apply mul_nonneg (hq r hr).1.le
  unfold crr M W
  linarith

lemma D2_nonpos {a b α β : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β)
    (hp : exp (-a) + exp (-b) = 1) {q : ℝ → ℝ} (hq : Sol a b α β q) {r : ℝ} (hr : 0 < r) :
    D2 a b α β q r ≤ 0 := by
  obtain ⟨hpos, _, hw⟩ := hq r hr
  let u := q r * (a + r * α)
  let v := q r * (b + r * β)
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have h := key hu hv ha hb hw hp hpos
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_pos hr hα).le) hpos.le)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_pos hr hβ).le) hpos.le)
  have he : ent u v = q r * M a b α β q r := by
    unfold ent u v M W
    ring
  have hc : crs u v a b = crr a b α β q r := rfl
  have ht : ent u v - q r * crs u v a b = q r * r * chi a b α β q r := by
    rw [he, hc]
    unfold M crr chi
    ring
  have hg : a * v - b * u = q r * r * (a * β - b * α) := by unfold u v; ring
  rw [ht, he, hc, hg] at h
  change q r * (1 - q r) * (W a α q r * W b β q r) * _ ≤ _ at h
  unfold D2
  have hm := dMpos (q := q) ha hb hα hβ hr
  have hx := sub_pos.mpr (hq r hr).2.1
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  apply mul_nonpos_of_nonneg_of_nonpos hpos.le
  apply sub_nonpos.mpr
  apply le_of_mul_le_mul_left _ (show 0 < q r ^ 2 * r by positivity)
  linarith only [h]

lemma dPower {p s : ℝ} (hp : 0 < p) (hs : 0 < s) (r t : ℝ) :
    (p * s ^ r) ^ t = exp (-(t * (-log p + r * -log s))) := by
  rw [rpow_def_of_pos (mul_pos hp (rpow_pos_of_pos hs r)), log_mul hp.ne' (rpow_pos_of_pos hs r).ne',
    rpow_def_of_pos hs, log_exp]
  congr 1
  ring

theorem final (s₁ s₂ p₁ p₂ : ℝ) (hs₁ : 0 < s₁) (hs₁' : s₁ < 1) (hs₂ : 0 < s₂) (hs₂' : s₂ < 1)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ = 1) :
    ∃ D : ℝ → ℝ,
      (∀ r > 0, 0 < D r ∧
        (p₁ * s₁ ^ r) ^ (D r / (r + D r)) + (p₂ * s₂ ^ r) ^ (D r / (r + D r)) = 1) ∧
      (∀ r > 0, ∀ d > 0,
        (p₁ * s₁ ^ r) ^ (d / (r + d)) + (p₂ * s₂ ^ r) ^ (d / (r + d)) = 1 → d = D r) ∧
      (∀ r > 0, DifferentiableAt ℝ D r ∧ 0 ≤ deriv D r) ∧
      (∀ r > 0, DifferentiableAt ℝ (deriv D) r ∧ deriv (deriv D) r ≤ 0) ∧
      ConcaveOn ℝ (Set.Ioi 0) D := by
  let a := -log p₁
  let b := -log p₂
  let α := -log s₁
  let β := -log s₂
  have ha : 0 < a := neg_pos.mpr (log_neg hp₁ (by linarith))
  have hb : 0 < b := neg_pos.mpr (log_neg hp₂ (by linarith))
  have hα : 0 < α := neg_pos.mpr (log_neg hs₁ hs₁')
  have hβ : 0 < β := neg_pos.mpr (log_neg hs₂ hs₂')
  have hprob : exp (-a) + exp (-b) = 1 := by
    simp only [a, b, neg_neg, exp_log hp₁, exp_log hp₂, hp]
  obtain ⟨q, hq⟩ := exists_sol ha hb hα hβ hprob
  let D (r : ℝ) := r * q r / (1 - q r)
  have pos (r : ℝ) (hr : 0 < r) : 0 < D r :=
    div_pos (mul_pos hr (hq r hr).1) (sub_pos.mpr (hq r hr).2.1)
  have first (r : ℝ) (hr : 0 < r) : HasDerivAt D (D1 a b α β q r) r :=
    D_deriv ha hb hα hβ hq hr
  have second (r : ℝ) (hr : 0 < r) : HasDerivAt (deriv D) (D2 a b α β q r) r := by
    apply (D1_deriv ha hb hα hβ hq hr).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact (first x hx).deriv
  have conc (r : ℝ) (hr : 0 < r) : deriv (deriv D) r ≤ 0 := by
    rw [(second r hr).deriv]
    exact D2_nonpos ha hb hα hβ hprob hq hr
  refine ⟨D, ?_, ?_, ?_, fun r hr => ⟨(second r hr).differentiableAt, conc r hr⟩, ?_⟩
  · intro r hr
    refine ⟨pos r hr, ?_⟩
    have hfrac : D r / (r + D r) = q r := by
      rw [div_eq_iff (add_pos hr (pos r hr)).ne']
      have den := (sub_pos.mpr (hq r hr).2.1).ne'
      unfold D
      field_simp
      ring
    rw [hfrac, dPower hp₁ hs₁, dPower hp₂ hs₂]
    exact (hq r hr).2.2
  · intro r hr d hd he
    rw [dPower hp₁ hs₁, dPower hp₂ hs₂] at he
    have heq := sol_unique ha hb hα hβ hq hr he
    have h := (div_eq_iff (add_pos hr hd).ne').mp heq
    apply (eq_div_iff (sub_pos.mpr (hq r hr).2.1).ne').mpr
    linear_combination h
  · intro r hr
    refine ⟨(first r hr).differentiableAt, ?_⟩
    rw [(first r hr).deriv]
    exact D1_nonneg ha hb hα hβ hprob hq hr
  · apply concaveOn_of_deriv2_nonpos' (convex_Ioi 0)
    · exact fun r hr => (first r hr).differentiableAt.differentiableWithinAt
    · exact fun r hr => (second r hr).differentiableAt.differentiableWithinAt
    · exact conc

end OMA.P_mo_34671_c2

theorem OMA.solution : type_of% @OMA.S_mo_34671_c2.main :=
  fun s₁ s₂ p₁ p₂ h1 h2 h3 h4 h5 h6 h7 =>
    OMA.P_mo_34671_c2.final s₁ s₂ p₁ p₂ h1 h2 h3 h4 h5 h6 h7
