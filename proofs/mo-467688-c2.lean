import OMAStatements.S_mo_467688_c2

namespace OMA.Mo467688C2

open Set Filter Topology
open OMA.S_mo_467688_c2

/-! ## Section 1: Optimization equivalence, critical point uniqueness, and substitutions -/

private lemma one_add_cx_pos {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) : 0 < 1 + c * x := by
  nlinarith

private lemma gain_nonneg {c k x : ℝ} (hc : 0 ≤ c) (hk : 0 < k) (hx : 0 ≤ x) :
    0 ≤ gain c k x := by
  unfold gain
  have h1 : 1 ≤ 1 + c * x := by nlinarith
  have h2 : (1 + c * x) ^ (-k) ≤ 1 := by
    calc (1 + c * x) ^ (-k) ≤ (1 : ℝ) ^ (-k) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) h1 (by linarith)
      _ = 1 := Real.one_rpow (-k)
  linarith

private lemma gain_lt_one {c k x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    gain c k x < 1 := by
  unfold gain
  have hpos : 0 < (1 + c * x) ^ (-k) := Real.rpow_pos_of_pos (one_add_cx_pos hc hx) (-k)
  linarith

private lemma denom_pos {d g c k x : ℝ} (hd : 0 < d) (hg : 0 ≤ g) (hc : 0 ≤ c)
    (hk : 0 < k) (hx : 0 ≤ x) : 0 < d + g * gain c k x := by
  have hg' : 0 ≤ g * gain c k x := mul_nonneg hg (gain_nonneg hc hk hx)
  linarith

private lemma hasDerivAt_gain {c k x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    HasDerivAt (gain c k) (c * k * (1 + c * x) ^ (-k - 1)) x := by
  unfold gain
  have hpos : 0 < 1 + c * x := one_add_cx_pos hc hx
  have hlin : HasDerivAt (fun y : ℝ => 1 + c * y) c x := by
    have hmul : HasDerivAt (fun y : ℝ => c * y) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    exact hmul.const_add 1
  have hrpow := hlin.rpow_const (p := -k) (Or.inl hpos.ne')
  exact (hrpow.const_sub 1).congr_deriv (by ring)

private lemma hasDerivAt_score {a d g c k x : ℝ} (hd : 0 < d) (hg : 0 ≤ g)
    (hc : 0 ≤ c) (hk : 0 < k) (hx : 0 ≤ x) :
    HasDerivAt (score a d g c k)
      (-S_mo_467688_c2.residual a d g c k x / (d + g * gain c k x) ^ 2) x := by
  unfold score
  have hG := hasDerivAt_gain (k := k) hc hx
  have hden : d + g * gain c k x ≠ 0 := (denom_pos hd hg hc hk hx).ne'
  have hnum : HasDerivAt (fun y => a * gain c k y)
      (a * (c * k * (1 + c * x) ^ (-k - 1))) x := hG.const_mul a
  have hdend : HasDerivAt (fun y => d + g * gain c k y)
      (g * (c * k * (1 + c * x) ^ (-k - 1))) x := (hG.const_mul g).const_add d
  have hdiv := hnum.div hdend hden
  have hsc := hdiv.sub (hasDerivAt_id x)
  refine hsc.congr_deriv ?_
  unfold S_mo_467688_c2.residual
  field_simp [hden]
  ring

private lemma strictMonoOn_gain {c k : ℝ} (hc : 0 < c) (hk : 0 < k) :
    StrictMonoOn (gain c k) (Ici 0) := by
  intro x hx y hy hxy
  unfold gain
  have h1 : 0 < 1 + c * x := one_add_cx_pos hc.le hx
  have h2 : 1 + c * x < 1 + c * y := by nlinarith
  have h3 : (1 + c * y) ^ (-k) < (1 + c * x) ^ (-k) :=
    Real.rpow_lt_rpow_of_neg h1 h2 (by linarith)
  linarith

private lemma strictMonoOn_residual {a d g c k : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hg : 0 ≤ g) (hc : 0 < c) (hk : 0 < k) :
    StrictMonoOn (S_mo_467688_c2.residual a d g c k) (Ici 0) := by
  intro x hx y hy hxy
  unfold S_mo_467688_c2.residual
  have hg1 : gain c k x < gain c k y := strictMonoOn_gain hc hk hx hy hxy
  have hd1 : 0 < d + g * gain c k x := denom_pos hd hg hc.le hk hx
  have hd2 : d + g * gain c k x ≤ d + g * gain c k y := by nlinarith
  have hsq : (d + g * gain c k x) ^ 2 ≤ (d + g * gain c k y) ^ 2 := by nlinarith
  have hpos : 0 < 1 + c * x := one_add_cx_pos hc.le hx
  have hlt : 1 + c * x < 1 + c * y := by nlinarith
  have hrp : (1 + c * y) ^ (-k - 1) < (1 + c * x) ^ (-k - 1) :=
    Real.rpow_lt_rpow_of_neg hpos hlt (by linarith)
  have hcoeff : 0 < a * d * c * k := by positivity
  nlinarith

private lemma continuousOn_residual {a d g c k : ℝ} (hc : 0 ≤ c) :
    ContinuousOn (S_mo_467688_c2.residual a d g c k) (Ici 0) := by
  unfold S_mo_467688_c2.residual gain
  have hlin : ContinuousOn (fun x : ℝ => 1 + c * x) (Ici 0) :=
    continuousOn_const.add (continuousOn_const.mul continuousOn_id)
  have hne : ∀ x ∈ Ici (0 : ℝ), 1 + c * x ≠ 0 := fun x hx => (one_add_cx_pos hc hx).ne'
  have hr1 : ContinuousOn (fun x : ℝ => (1 + c * x) ^ (-k)) (Ici 0) :=
    hlin.rpow_const (fun x hx => Or.inl (hne x hx))
  have hr2 : ContinuousOn (fun x : ℝ => (1 + c * x) ^ (-k - 1)) (Ici 0) :=
    hlin.rpow_const (fun x hx => Or.inl (hne x hx))
  exact ((continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub hr1))).pow 2).sub
    (continuousOn_const.mul hr2)

private lemma residual_zero {a d g c k : ℝ} :
    S_mo_467688_c2.residual a d g c k 0 = d * (d - a * c * k) := by
  unfold S_mo_467688_c2.residual gain
  simp only [mul_zero, add_zero, Real.one_rpow, sub_self, mul_one]
  ring

private lemma tendsto_residual_atTop {a d g c k : ℝ} (hc : 0 < c) (hk : 0 < k) :
    Tendsto (S_mo_467688_c2.residual a d g c k) atTop (nhds ((d + g) ^ 2)) := by
  have hlin : Tendsto (fun x : ℝ => 1 + c * x) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (Tendsto.const_mul_atTop hc tendsto_id)
  have hr1 : Tendsto (fun x : ℝ => (1 + c * x) ^ (-k)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hk).comp hlin
  have hr2 : Tendsto (fun x : ℝ => (1 + c * x) ^ (-k - 1)) atTop (nhds 0) := by
    have hneg : -k - 1 = -(k + 1) := by ring
    rw [show (fun x : ℝ => (1 + c * x) ^ (-k - 1)) = (fun x : ℝ => (1 + c * x) ^ (-(k + 1)))
      by ext x; rw [hneg]]
    exact (tendsto_rpow_neg_atTop (by linarith)).comp hlin
  have hgain : Tendsto (gain c k) atTop (nhds 1) := by
    unfold gain
    simpa using tendsto_const_nhds.sub hr1
  have hmain : Tendsto (S_mo_467688_c2.residual a d g c k) atTop
      (nhds ((d + g * 1) ^ 2 - a * d * c * k * 0)) :=
    ((tendsto_const_nhds.add (tendsto_const_nhds.mul hgain)).pow 2).sub
      (tendsto_const_nhds.mul hr2)
  simpa using hmain

private lemma max_of_residual_eq_zero {a d g c k x : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hg : 0 ≤ g) (hc : 0 < c) (hk : 0 < k) (hx : 0 < x)
    (hres : S_mo_467688_c2.residual a d g c k x = 0) :
    ∀ y > 0, score a d g c k y ≤ score a d g c k x := by
  intro y hy
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · have hmono : MonotoneOn (score a d g c k) (Icc y x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc y x)
      · intro z hz
        exact (hasDerivAt_score hd hg hc.le hk (by linarith [hy, hz.1])).continuousAt.continuousWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        exact (hasDerivAt_score hd hg hc.le hk (by linarith [hy, hz.1])).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        have hz0 : 0 ≤ z := by linarith [hy, hz.1]
        rw [(hasDerivAt_score hd hg hc.le hk hz0).deriv]
        have hrz : S_mo_467688_c2.residual a d g c k z < S_mo_467688_c2.residual a d g c k x :=
          strictMonoOn_residual ha hd hg hc hk hz0 hx.le hz.2
        rw [hres] at hrz
        have hdpos : 0 < (d + g * gain c k z) ^ 2 :=
          pow_pos (denom_pos hd hg hc.le hk hz0) 2
        exact div_nonneg (by linarith) hdpos.le
    exact hmono (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt.le
  · exact le_rfl
  · have hanti : AntitoneOn (score a d g c k) (Icc x y) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc x y)
      · intro z hz
        exact (hasDerivAt_score hd hg hc.le hk (by linarith [hx, hz.1])).continuousAt.continuousWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        exact (hasDerivAt_score hd hg hc.le hk (by linarith [hx, hz.1])).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        have hz0 : 0 ≤ z := by linarith [hx, hz.1]
        rw [(hasDerivAt_score hd hg hc.le hk hz0).deriv]
        have hrz : S_mo_467688_c2.residual a d g c k x < S_mo_467688_c2.residual a d g c k z :=
          strictMonoOn_residual ha hd hg hc hk hx.le hz0 hz.1
        rw [hres] at hrz
        have hdpos : 0 < (d + g * gain c k z) ^ 2 :=
          pow_pos (denom_pos hd hg hc.le hk hz0) 2
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hdpos.le
    exact hanti (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt.le

private lemma residual_eq_zero_of_max {a d g c k x : ℝ} (hd : 0 < d) (hg : 0 ≤ g)
    (hc : 0 ≤ c) (hk : 0 < k) (hx : 0 < x)
    (hmax : ∀ y > 0, score a d g c k y ≤ score a d g c k x) :
    S_mo_467688_c2.residual a d g c k x = 0 := by
  have hloc : IsLocalMax (score a d g c k) x := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds hx) ?_
    intro y hy
    exact hmax y hy
  have hzero : -S_mo_467688_c2.residual a d g c k x / (d + g * gain c k x) ^ 2 = 0 :=
    hloc.hasDerivAt_eq_zero (hasDerivAt_score hd hg hc hk hx.le)
  have hdne : (d + g * gain c k x) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (denom_pos hd hg hc hk hx.le).ne'
  rw [div_eq_zero_iff] at hzero
  rcases hzero with h1 | h2
  · linarith
  · exact absurd h2 hdne

private lemma existsUnique_residual_eq_zero {a d g c k : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hg : 0 ≤ g) (hc : 0 < c) (hk : 0 < k) (hlt : d < a * c * k) :
    ∃! x : ℝ, 0 < x ∧ S_mo_467688_c2.residual a d g c k x = 0 := by
  have h0 : S_mo_467688_c2.residual a d g c k 0 < 0 := by
    rw [residual_zero]
    nlinarith
  have hlim := tendsto_residual_atTop (a := a) (d := d) (g := g) hc hk
  have hpos_lim : 0 < (d + g) ^ 2 := by positivity
  have hev : ∀ᶠ x in atTop, 0 < S_mo_467688_c2.residual a d g c k x :=
    hlim.eventually (Ioi_mem_nhds hpos_lim)
  rcases (eventually_atTop.mp hev) with ⟨M0, hM0⟩
  let M : ℝ := max M0 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M0 1)
  have hMres : 0 < S_mo_467688_c2.residual a d g c k M := hM0 M (le_max_left M0 1)
  have hcont : ContinuousOn (S_mo_467688_c2.residual a d g c k) (Icc 0 M) :=
    (continuousOn_residual hc.le).mono Icc_subset_Ici_self
  have hmem : (0 : ℝ) ∈ Icc (S_mo_467688_c2.residual a d g c k 0)
      (S_mo_467688_c2.residual a d g c k M) :=
    ⟨h0.le, hMres.le⟩
  rcases intermediate_value_Icc hMpos.le hcont hmem with ⟨x, hxIcc, hxres⟩
  have hxpos : 0 < x := by
    rcases eq_or_lt_of_le hxIcc.1 with rfl | hgt
    · linarith
    · exact hgt
  refine ⟨x, ⟨hxpos, hxres⟩, ?_⟩
  intro y ⟨hypos, hyres⟩
  rcases lt_trichotomy y x with h1 | rfl | h2
  · have := strictMonoOn_residual ha hd hg hc hk hypos.le hxpos.le h1
    linarith
  · rfl
  · have := strictMonoOn_residual ha hd hg hc hk hxpos.le hypos.le h2
    linarith

private lemma clause1 :
    ∀ a d g c k : ℝ, 0 < a → 0 < d → 0 ≤ g → 0 ≤ c → 0 < k →
      ((∀ x > 0, (∀ y > 0, score a d g c k y ≤ score a d g c k x) ↔
          S_mo_467688_c2.residual a d g c k x = 0) ∧
      ((∃! x : ℝ, 0 < x ∧ S_mo_467688_c2.residual a d g c k x = 0) ↔ d < a * c * k) ∧
      (0 < c → ∀ x > 0, ∃ t ∈ Ioo (0 : ℝ) 1, t ^ 4 * (1 + c * x) = 1 ∧
        S_mo_467688_c2.residual a d g c (1 / 4) x = (d + g * (1 - t)) ^ 2 - a * d * c / 4 * t ^ 5 ∧
        S_mo_467688_c2.residual a d g c 4 x = (d + g * (1 - t ^ 16)) ^ 2 - a * d * c * 4 * t ^ 20)) := by
  intro a d g c k ha hd hg hc hk
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      constructor
      · exact residual_eq_zero_of_max hd hg le_rfl hk hx
      · intro hres
        have hpos : S_mo_467688_c2.residual a d g 0 k x = d ^ 2 := by
          unfold S_mo_467688_c2.residual gain
          simp
        nlinarith
    · constructor
      · rintro ⟨x, ⟨_, hres⟩, _⟩
        have hpos : S_mo_467688_c2.residual a d g 0 k x = d ^ 2 := by
          unfold S_mo_467688_c2.residual gain
          simp
        nlinarith
      · intro hlt
        simp at hlt
        linarith
    · intro h0
      exact absurd h0 (lt_irrefl 0)
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact ⟨residual_eq_zero_of_max hd hg hc hk hx,
             max_of_residual_eq_zero ha hd hg hcpos hk hx⟩
    · constructor
      · rintro ⟨x, ⟨hxpos, hres⟩, _⟩
        have hgt : S_mo_467688_c2.residual a d g c k 0 < S_mo_467688_c2.residual a d g c k x :=
          strictMonoOn_residual ha hd hg hcpos hk (Set.mem_Ici.mpr le_rfl) hxpos.le hxpos
        rw [residual_zero, hres] at hgt
        nlinarith
      · exact existsUnique_residual_eq_zero ha hd hg hcpos hk
    · intro _ x hx
      have h1 : 1 < 1 + c * x := by nlinarith
      have hpos : 0 < 1 + c * x := by linarith
      let t : ℝ := (1 + c * x) ^ (-(1 : ℝ) / 4)
      have ht_pos : 0 < t := Real.rpow_pos_of_pos hpos _
      have ht_lt : t < 1 := by
        calc t = (1 + c * x) ^ (-(1 : ℝ) / 4) := rfl
          _ < (1 : ℝ) ^ (-(1 : ℝ) / 4) :=
              Real.rpow_lt_rpow_of_neg (by norm_num) h1 (by norm_num)
          _ = 1 := Real.one_rpow _
      have ht4 : t ^ 4 * (1 + c * x) = 1 := by
        have hpow : t ^ 4 = (1 + c * x) ^ (-1 : ℝ) := by
          change ((1 + c * x) ^ (-(1 : ℝ) / 4)) ^ (4 : ℕ) = _
          rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
          norm_num
        rw [hpow, Real.rpow_neg_one, inv_mul_cancel₀ hpos.ne']
      have ht_pow : ∀ n : ℕ, t ^ n = (1 + c * x) ^ (-(n : ℝ) / 4) := by
        intro n
        change ((1 + c * x) ^ (-(1 : ℝ) / 4)) ^ n = _
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
        congr 1
        ring
      refine ⟨t, ⟨ht_pos, ht_lt⟩, ht4, ?_, ?_⟩
      · unfold S_mo_467688_c2.residual gain
        have h5 : (1 + c * x) ^ (-(1 / 4 : ℝ) - 1) = t ^ 5 := by
          rw [ht_pow 5]
          congr 1
          norm_num
        have h1' : (1 + c * x) ^ (-(1 / 4 : ℝ)) = t := by
          change (1 + c * x) ^ (-(1 / 4 : ℝ)) = (1 + c * x) ^ (-(1 : ℝ) / 4)
          congr 1
          ring
        rw [h1', h5]
        ring
      · unfold S_mo_467688_c2.residual gain
        have h16 : (1 + c * x) ^ (-(4 : ℝ)) = t ^ 16 := by
          rw [ht_pow 16]
          congr 1
          norm_num
        have h20 : (1 + c * x) ^ (-(4 : ℝ) - 1) = t ^ 20 := by
          rw [ht_pow 20]
          congr 1
          norm_num
        rw [h16, h20]

/-! ## Section 2: Exact elementary closed-form maximizer when `g = 0` -/

private lemma clause2 :
    ∀ a d c k : ℝ, 0 < a → 0 < d → 0 < c → 0 < k → d < a * c * k →
      let xStar : ℝ := ((a * c * k / d) ^ (1 / (k + 1)) - 1) / c
      0 < xStar ∧ S_mo_467688_c2.residual a d 0 c k xStar = 0 ∧
      ∀ y > 0, score a d 0 c k y ≤ score a d 0 c k xStar := by
  intro a d c k ha hd hc hk hlt
  dsimp only
  let r : ℝ := a * c * k / d
  have hr1 : 1 < r := (one_lt_div hd).mpr hlt
  have hrpos : 0 < r := by linarith
  have hk1 : 0 < k + 1 := by linarith
  have hpow1 : 1 < r ^ (1 / (k + 1)) :=
    Real.one_lt_rpow hr1 (div_pos zero_lt_one hk1)
  have hxpos : 0 < (r ^ (1 / (k + 1)) - 1) / c := div_pos (by linarith) hc
  have h1cx : 1 + c * ((r ^ (1 / (k + 1)) - 1) / c) = r ^ (1 / (k + 1)) := by
    field_simp [hc.ne']
    ring
  have hres : S_mo_467688_c2.residual a d 0 c k ((r ^ (1 / (k + 1)) - 1) / c) = 0 := by
    unfold S_mo_467688_c2.residual
    rw [zero_mul, add_zero, h1cx, ← Real.rpow_mul hrpos.le]
    have hexp : 1 / (k + 1) * (-k - 1) = -1 := by
      field_simp [hk1.ne']
      ring
    rw [hexp, Real.rpow_neg_one]
    have hprod : a * d * c * k * r⁻¹ = d ^ 2 := by
      dsimp only [r]
      field_simp [ha.ne', hd.ne', hc.ne', hk.ne']
    linarith
  exact ⟨hxpos, hres, max_of_residual_eq_zero ha hd le_rfl hc hk hxpos hres⟩

/-! ## Section 3: Rothe-Hagen identity and Lagrange-Burmann trinomial series -/

private noncomputable def rotCoeff (β α : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1
  else (α / (Nat.factorial n : ℝ)) *
    ∏ j ∈ Finset.range (n - 1), (α + β * (n : ℝ) - ((j + 1 : ℕ) : ℝ))

private noncomputable def rotPoly (β : ℝ) (n : ℕ) : Polynomial ℝ :=
  if n = 0 then 1
  else Polynomial.C (1 / (Nat.factorial n : ℝ)) * Polynomial.X *
    ∏ j ∈ Finset.range (n - 1),
      (Polynomial.X + Polynomial.C (β * (n : ℝ) - ((j + 1 : ℕ) : ℝ)))

private lemma rotPoly_eval (β α : ℝ) (n : ℕ) :
    (rotPoly β n).eval α = rotCoeff β α n := by
  cases n with
  | zero => simp [rotPoly, rotCoeff]
  | succ m =>
    simp only [rotPoly, rotCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod,
      Polynomial.eval_add]
    have hprod :
        ∏ j ∈ Finset.range m, (α + (β * ((m + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ))) =
        ∏ j ∈ Finset.range m, (α + β * ((m + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) := by
      refine Finset.prod_congr rfl ?_
      intro j _
      ring
    rw [hprod]
    ring

private lemma rotCoeff_zero_right (β α : ℝ) : rotCoeff β α 0 = 1 := by
  simp [rotCoeff]

private lemma rotCoeff_one_right (β α : ℝ) : rotCoeff β α 1 = α := by
  simp [rotCoeff]

private lemma rotCoeff_zero_left (β : ℝ) (n : ℕ) :
    rotCoeff β 0 n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [rotCoeff]
  | succ m => simp [rotCoeff]

private lemma rotCoeff_one_succ (β : ℝ) (n : ℕ) :
    rotCoeff β 1 (n + 1) = rotCoeff β β n := by
  cases n with
  | zero => simp [rotCoeff]
  | succ m =>
    simp only [rotCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Finset.prod_range_succ']
    have hfac : (Nat.factorial (m + 2) : ℝ) = ((m + 2 : ℕ) : ℝ) * (Nat.factorial (m + 1) : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hterm0 : (1 : ℝ) + β * ((m + 2 : ℕ) : ℝ) - ((0 + 1 : ℕ) : ℝ) = β * ((m + 2 : ℕ) : ℝ) := by
      norm_num
    have hprod :
        ∏ k ∈ Finset.range m, (1 + β * ((m + 2 : ℕ) : ℝ) - ((k + 1 + 1 : ℕ) : ℝ)) =
        ∏ k ∈ Finset.range m, (β + β * ((m + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) := by
      refine Finset.prod_congr rfl ?_
      intro k _
      push_cast
      ring
    rw [hterm0, hprod, hfac]
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmf : (Nat.factorial (m + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hm2, hmf]

private lemma rotCoeff_add_one (β α : ℝ) (n : ℕ) :
    rotCoeff β α (n + 1) + rotCoeff β (α + β) n = rotCoeff β (α + 1) (n + 1) := by
  cases n with
  | zero =>
    simp [rotCoeff]
  | succ m =>
    simp only [rotCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    let P : ℝ := ∏ j ∈ Finset.range m, (α + β * ((m + 2 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ))
    have h1 :
        ∏ j ∈ Finset.range (m + 1), (α + β * ((m + 2 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) =
        P * (α + β * ((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) := by
      rw [Finset.prod_range_succ]
    have h2 :
        ∏ j ∈ Finset.range m, (α + β + β * ((m + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) = P := by
      refine Finset.prod_congr rfl ?_
      intro j _
      push_cast
      ring
    have h3 :
        ∏ j ∈ Finset.range (m + 1), (α + 1 + β * ((m + 2 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) =
        P * (α + β * ((m + 2 : ℕ) : ℝ)) := by
      rw [Finset.prod_range_succ']
      have h3a :
          ∏ j ∈ Finset.range m, (α + 1 + β * ((m + 2 : ℕ) : ℝ) - ((j + 1 + 1 : ℕ) : ℝ)) = P := by
        refine Finset.prod_congr rfl ?_
        intro j _
        push_cast
        ring
      have h3b : α + 1 + β * ((m + 2 : ℕ) : ℝ) - ((0 + 1 : ℕ) : ℝ) = α + β * ((m + 2 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [h3a, h3b]
    rw [h1, h2, h3]
    have hfac : (Nat.factorial (m + 2) : ℝ) = ((m + 2 : ℕ) : ℝ) * (Nat.factorial (m + 1) : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac]
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmf : (Nat.factorial (m + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hm2, hmf]
    push_cast
    ring

private lemma conv_assoc (f g h : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
        (∑ i ∈ Finset.range (k + 1), f i * g (k - i)) * h (N - k) =
      ∑ i ∈ Finset.range (N + 1),
        f i * (∑ j ∈ Finset.range (N - i + 1), g j * h (N - i - j)) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    omega
  · intro x hx y hy hxy
    simp only [Finset.mem_sigma, Finset.mem_range] at hx hy
    rcases x with ⟨x1, x2⟩
    rcases y with ⟨y1, y2⟩
    have h1 : x2 = y2 := congrArg Sigma.fst hxy
    have h2 : x1 - x2 = y1 - y2 := by
      have := congrArg Sigma.snd hxy
      simpa using this
    dsimp at hx hy
    have h3 : x1 = y1 := by omega
    subst h1; subst h3; rfl
  · intro y hy
    simp only [Finset.mem_sigma, Finset.mem_range] at hy
    refine ⟨⟨y.1 + y.2, y.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · simp
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    have hsub : N - x.1 = N - x.2 - (x.1 - x.2) := by omega
    rw [hsub]
    ring

private lemma rothe_hagen (n : ℕ) :
    ∀ β α1 α2 : ℝ,
      ∑ k ∈ Finset.range (n + 1), rotCoeff β α1 k * rotCoeff β α2 (n - k) =
        rotCoeff β (α1 + α2) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro β α1 α2
    cases n with
    | zero =>
      simp [rotCoeff]
    | succ m =>
      have h1 : ∀ α : ℝ,
          ∑ k ∈ Finset.range (m + 2), rotCoeff β 1 k * rotCoeff β α (m + 1 - k) =
            rotCoeff β (1 + α) (m + 1) := by
        intro α
        rw [Finset.sum_range_succ']
        have h0 : rotCoeff β 1 0 * rotCoeff β α (m + 1 - 0) = rotCoeff β α (m + 1) := by
          simp [rotCoeff]
        rw [h0]
        have hrest :
            ∑ k ∈ Finset.range (m + 1), rotCoeff β 1 (k + 1) * rotCoeff β α (m + 1 - (k + 1)) =
            ∑ k ∈ Finset.range (m + 1), rotCoeff β β k * rotCoeff β α (m - k) := by
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [rotCoeff_one_succ, Nat.succ_sub_succ_eq_sub]
        rw [hrest, ih m (Nat.lt_succ_self m) β β α, add_comm (rotCoeff β (β + α) m),
          add_comm β α, rotCoeff_add_one, add_comm α 1]
      have hnat : ∀ r : ℕ, ∀ α : ℝ,
          ∑ k ∈ Finset.range (m + 2), rotCoeff β (r : ℝ) k * rotCoeff β α (m + 1 - k) =
            rotCoeff β ((r : ℝ) + α) (m + 1) := by
        intro r
        induction r with
        | zero =>
          intro α
          rw [Finset.sum_range_succ']
          have hzero :
              ∑ k ∈ Finset.range (m + 1),
                rotCoeff β ((0 : ℕ) : ℝ) (k + 1) * rotCoeff β α (m + 1 - (k + 1)) = 0 := by
            refine Finset.sum_eq_zero ?_
            intro k _
            simp [rotCoeff]
          rw [hzero, zero_add]
          simp [rotCoeff]
        | succ r ihr =>
          intro α
          have hassoc := conv_assoc (rotCoeff β 1) (rotCoeff β (r : ℝ)) (rotCoeff β α) (m + 1)
          have hlhs :
              ∑ k ∈ Finset.range (m + 2),
                (∑ i ∈ Finset.range (k + 1), rotCoeff β 1 i * rotCoeff β (r : ℝ) (k - i)) *
                  rotCoeff β α (m + 1 - k) =
              ∑ k ∈ Finset.range (m + 2),
                rotCoeff β (((r + 1 : ℕ) : ℝ)) k * rotCoeff β α (m + 1 - k) := by
            refine Finset.sum_congr rfl ?_
            intro k hk
            rw [Finset.mem_range] at hk
            have hinner :
                ∑ i ∈ Finset.range (k + 1), rotCoeff β 1 i * rotCoeff β (r : ℝ) (k - i) =
                  rotCoeff β (1 + (r : ℝ)) k := by
              by_cases hlt : k < m + 1
              · exact ih k hlt β 1 (r : ℝ)
              · have hkeq : k = m + 1 := by omega
                subst hkeq
                exact h1 (r : ℝ)
            rw [hinner]
            congr 2
            push_cast
            ring
          have hrhs :
              ∑ i ∈ Finset.range (m + 2),
                rotCoeff β 1 i *
                  (∑ j ∈ Finset.range (m + 1 - i + 1),
                    rotCoeff β (r : ℝ) j * rotCoeff β α (m + 1 - i - j)) =
              ∑ i ∈ Finset.range (m + 2),
                rotCoeff β 1 i * rotCoeff β ((r : ℝ) + α) (m + 1 - i) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [Finset.mem_range] at hi
            have hinner :
                ∑ j ∈ Finset.range (m + 1 - i + 1),
                  rotCoeff β (r : ℝ) j * rotCoeff β α (m + 1 - i - j) =
                rotCoeff β ((r : ℝ) + α) (m + 1 - i) := by
              cases i with
              | zero =>
                simpa using ihr α
              | succ j =>
                exact ih (m + 1 - (j + 1)) (by omega) β (r : ℝ) α
            rw [hinner]
          rw [hlhs, hrhs, h1] at hassoc
          rw [hassoc]
          congr 1
          push_cast
          ring
      let P : Polynomial ℝ :=
        (∑ k ∈ Finset.range (m + 2), rotPoly β k * Polynomial.C (rotCoeff β α2 (m + 1 - k))) -
          (rotPoly β (m + 1)).comp (Polynomial.X + Polynomial.C α2)
      have hPeval : ∀ x : ℝ, P.eval x =
          (∑ k ∈ Finset.range (m + 2), rotCoeff β x k * rotCoeff β α2 (m + 1 - k)) -
            rotCoeff β (x + α2) (m + 1) := by
        intro x
        simp only [P, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
          rotPoly_eval]
      have hPzero : P = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        have hsub : Set.range (Nat.cast : ℕ → ℝ) ⊆ { x : ℝ | P.IsRoot x } := by
          rintro _ ⟨r, rfl⟩
          change P.eval (r : ℝ) = 0
          rw [hPeval, hnat r α2, sub_self]
        exact (Set.infinite_range_of_injective Nat.cast_injective).mono hsub
      have h0 : P.eval α1 = 0 := by rw [hPzero]; simp
      rw [hPeval] at h0
      linarith

private lemma trinomTerm_eq_rotCoeff (p q : ℕ) (hp : 1 ≤ p) (zeta : ℝ) (n : ℕ) :
    trinomTerm p q zeta n =
      rotCoeff ((q : ℝ) / (p : ℝ)) (1 / (p : ℝ)) n * (-zeta) ^ n := by
  cases n with
  | zero => simp [trinomTerm, rotCoeff]
  | succ m =>
    simp only [trinomTerm, rotCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hprod :
        ∏ j ∈ Finset.range m, (((1 + q * (m + 1) : ℕ) : ℝ) / (p : ℝ) - ((j + 1 : ℕ) : ℝ)) =
        ∏ j ∈ Finset.range m,
          (1 / (p : ℝ) + (q : ℝ) / (p : ℝ) * ((m + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) := by
      refine Finset.prod_congr rfl ?_
      intro j _
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hp0]
    rw [hprod]
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmf : (Nat.factorial (m + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hp0, hmf]

private lemma prod_range_sub_eq_descFactorial (M n : ℕ) :
    ∏ j ∈ Finset.range n, ((M : ℝ) - (j : ℝ)) = (M.descFactorial n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
    by_cases h : k ≤ M
    · rw [Nat.cast_mul, Nat.cast_sub h]
      ring
    · have hlt : M < k := Nat.lt_of_not_ge h
      have hd0 : M.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      simp [hd0]

private lemma prod_range_rev_eq_factorial (k : ℕ) :
    ∏ j ∈ Finset.range k, ((k - j : ℕ) : ℝ) = (Nat.factorial k : ℝ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma prod_range_succ_eq_factorial (k : ℕ) :
    ∏ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) = (Nat.factorial k : ℝ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma inv_choose_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    1 / (Nat.choose n k : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) := by
  have hnpos : 0 < n := by omega
  have hkn_lt : k < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
  let t : ℝ := (k : ℝ) / (n : ℝ)
  have ht0 : 0 < t := div_pos (Nat.cast_pos.mpr (by omega)) hnR
  have ht1 : t < 1 := (div_lt_one hnR).mpr (Nat.cast_lt.mpr hkn_lt)
  have h1t : 0 < 1 - t := by linarith
  let f : ℕ → ℝ := fun j => t ^ j * (1 - t) ^ (n - j) * (Nat.choose n j : ℝ)
  have hstep : ∀ j < n,
      f (j + 1) * ((j + 1 : ℕ) : ℝ) * (1 - t) = f j * t * ((n - j : ℕ) : ℝ) := by
    intro j hj
    dsimp only [f]
    have hch : (Nat.choose n (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (Nat.choose n j : ℝ) * ((n - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n j
    have hpow : (1 - t) ^ (n - (j + 1)) * (1 - t) = (1 - t) ^ (n - j) := by
      have hexp : n - (j + 1) + 1 = n - j := by omega
      rw [← pow_succ, hexp]
    calc t ^ (j + 1) * (1 - t) ^ (n - (j + 1)) * (Nat.choose n (j + 1) : ℝ) *
            ((j + 1 : ℕ) : ℝ) * (1 - t)
        = t ^ j * t * ((1 - t) ^ (n - (j + 1)) * (1 - t)) *
            ((Nat.choose n (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
              rw [pow_succ]; ring
      _ = t ^ j * t * (1 - t) ^ (n - j) * ((Nat.choose n j : ℝ) * ((n - j : ℕ) : ℝ)) := by
              rw [hpow, hch]
      _ = t ^ j * (1 - t) ^ (n - j) * (Nat.choose n j : ℝ) * t * ((n - j : ℕ) : ℝ) := by
              ring
  have hf_nonneg : ∀ j, 0 ≤ f j := fun j => by
    dsimp only [f]
    positivity
  have hinc : ∀ j < k, f j ≤ f (j + 1) := by
    intro j hjk
    have hj : j < n := by omega
    have hst := hstep j hj
    have hden : 0 < ((j + 1 : ℕ) : ℝ) * (1 - t) := by positivity
    have hineq : ((j + 1 : ℕ) : ℝ) * (1 - t) ≤ t * ((n - j : ℕ) : ℝ) := by
      dsimp only [t]
      rw [show 1 - (k : ℝ) / (n : ℝ) = ((n : ℝ) - (k : ℝ)) / (n : ℝ) by field_simp [hnR.ne']]
      rw [Nat.cast_sub hj.le]
      have hnum : ((j + 1 : ℕ) : ℝ) * ((n : ℝ) - (k : ℝ)) ≤ (k : ℝ) * ((n : ℝ) - (j : ℝ)) := by
        have h1 : (1 : ℝ) ≤ (k : ℝ) - (j : ℝ) := by
          have : j + 1 ≤ k := hjk
          have : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr this
          push_cast at this
          linarith
        have h2 : (n : ℝ) - (k : ℝ) ≤ (n : ℝ) * ((k : ℝ) - (j : ℝ)) := by nlinarith
        push_cast
        linarith
      have hdiv := div_le_div_of_nonneg_right hnum hnR.le
      calc ((j + 1 : ℕ) : ℝ) * (((n : ℝ) - (k : ℝ)) / (n : ℝ))
          = ((j + 1 : ℕ) : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ) := by ring
        _ ≤ (k : ℝ) * ((n : ℝ) - (j : ℝ)) / (n : ℝ) := hdiv
        _ = (k : ℝ) / (n : ℝ) * ((n : ℝ) - (j : ℝ)) := by ring
    have hmul : f j * (((j + 1 : ℕ) : ℝ) * (1 - t)) ≤ f (j + 1) * (((j + 1 : ℕ) : ℝ) * (1 - t)) := by
      calc f j * (((j + 1 : ℕ) : ℝ) * (1 - t))
          ≤ f j * (t * ((n - j : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hineq (hf_nonneg j)
        _ = f j * t * ((n - j : ℕ) : ℝ) := by ring
        _ = f (j + 1) * ((j + 1 : ℕ) : ℝ) * (1 - t) := hst.symm
        _ = f (j + 1) * (((j + 1 : ℕ) : ℝ) * (1 - t)) := by ring
    exact le_of_mul_le_mul_right hmul hden
  have hdec : ∀ j < n, k ≤ j → f (j + 1) ≤ f j := by
    intro j hj hkj
    have hst := hstep j hj
    have hden : 0 < ((j + 1 : ℕ) : ℝ) * (1 - t) := by positivity
    have hineq : t * ((n - j : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (1 - t) := by
      dsimp only [t]
      rw [show 1 - (k : ℝ) / (n : ℝ) = ((n : ℝ) - (k : ℝ)) / (n : ℝ) by field_simp [hnR.ne']]
      rw [Nat.cast_sub hj.le]
      have hnum : (k : ℝ) * ((n : ℝ) - (j : ℝ)) ≤ ((j + 1 : ℕ) : ℝ) * ((n : ℝ) - (k : ℝ)) := by
        have h1 : (k : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hkj
        have h2 : (0 : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
          have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn_lt.le
          linarith
        push_cast
        nlinarith
      have hdiv := div_le_div_of_nonneg_right hnum hnR.le
      calc (k : ℝ) / (n : ℝ) * ((n : ℝ) - (j : ℝ))
          = (k : ℝ) * ((n : ℝ) - (j : ℝ)) / (n : ℝ) := by ring
        _ ≤ ((j + 1 : ℕ) : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ) := hdiv
        _ = ((j + 1 : ℕ) : ℝ) * (((n : ℝ) - (k : ℝ)) / (n : ℝ)) := by ring
    have hmul : f (j + 1) * (((j + 1 : ℕ) : ℝ) * (1 - t)) ≤ f j * (((j + 1 : ℕ) : ℝ) * (1 - t)) := by
      calc f (j + 1) * (((j + 1 : ℕ) : ℝ) * (1 - t))
          = f (j + 1) * ((j + 1 : ℕ) : ℝ) * (1 - t) := by ring
        _ = f j * t * ((n - j : ℕ) : ℝ) := hst
        _ = f j * (t * ((n - j : ℕ) : ℝ)) := by ring
        _ ≤ f j * (((j + 1 : ℕ) : ℝ) * (1 - t)) := mul_le_mul_of_nonneg_left hineq (hf_nonneg j)
    exact le_of_mul_le_mul_right hmul hden
  have hle_k : ∀ j ≤ n, f j ≤ f k := by
    intro j hj
    by_cases hjk : j ≤ k
    · have : ∀ d : ℕ, j + d ≤ k → f j ≤ f (j + d) := by
        intro d
        induction d with
        | zero => intro _; exact le_rfl
        | succ d ihd =>
          intro hle
          exact (ihd (by omega)).trans (hinc (j + d) (by omega))
      have := this (k - j) (by omega)
      rwa [Nat.add_sub_of_le hjk] at this
    · have hkj : k ≤ j := by omega
      have : ∀ d : ℕ, k + d ≤ n → f (k + d) ≤ f k := by
        intro d
        induction d with
        | zero => intro _; exact le_rfl
        | succ d ihd =>
          intro hle
          exact (hdec (k + d) (by omega) (by omega)).trans (ihd (by omega))
      have := this (j - k) (by omega)
      rwa [Nat.add_sub_of_le hkj] at this
  have hsum_eq : ∑ j ∈ Finset.range (n + 1), f j = 1 := by
    have hbin := add_pow t (1 - t) n
    rw [add_sub_cancel, one_pow] at hbin
    exact hbin.symm
  have hsum_le : ∑ j ∈ Finset.range (n + 1), f j ≤ ((n + 1 : ℕ) : ℝ) * f k := by
    calc ∑ j ∈ Finset.range (n + 1), f j
        ≤ ∑ _j ∈ Finset.range (n + 1), f k := by
          refine Finset.sum_le_sum ?_
          intro j hj
          exact hle_k j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = ((n + 1 : ℕ) : ℝ) * f k := by
          simp
  have hch_pos : (0 : ℝ) < (Nat.choose n k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hkn_lt.le)
  rw [hsum_eq] at hsum_le
  rw [div_le_iff₀ hch_pos]
  calc (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * f k := hsum_le
    _ = ((n + 1 : ℕ) : ℝ) * t ^ k * (1 - t) ^ (n - k) * (Nat.choose n k : ℝ) := by
          dsimp only [f]; ring

private lemma summable_norm_rotCoeff {β α r : ℝ} (hβpos : 0 < β) (hβne : β ≠ 1)
    (hαpos : 0 < α) (hr0 : 0 ≤ r) (hr : r < |β - 1| ^ (β - 1) / β ^ β) :
    Summable (fun n => ‖rotCoeff β α n * r ^ n‖) := by
  let R : ℝ := |β - 1| ^ (β - 1) / β ^ β
  have hRpos : 0 < R := by
    dsimp only [R]
    have habs : 0 < |β - 1| := abs_pos.mpr (sub_ne_zero.mpr hβne)
    exact div_pos (Real.rpow_pos_of_pos habs _) (Real.rpow_pos_of_pos hβpos _)
  rcases lt_or_gt_of_ne hβne with hβlt | hβgt
  · -- Case 0 < β < 1
    have h1β : 0 < 1 - β := by linarith
    have hRinv : R⁻¹ = β ^ β * (1 - β) ^ (1 - β) := by
      dsimp only [R]
      rw [abs_of_neg (by linarith : β - 1 < 0), neg_sub]
      rw [show β - 1 = -(1 - β) by ring, Real.rpow_neg h1β.le]
      field_simp [(Real.rpow_pos_of_pos h1β _).ne', (Real.rpow_pos_of_pos hβpos _).ne']
    let g : ℝ → ℝ := fun x => x ^ x * (1 - x) ^ (1 - x)
    have hg_cont : ContinuousAt g β := by
      have h1 : ContinuousAt (fun x : ℝ => x ^ x) β :=
        continuousAt_id.rpow continuousAt_id (Or.inl hβpos.ne')
      have h2 : ContinuousAt (fun x : ℝ => (1 - x) ^ (1 - x)) β :=
        (continuousAt_const.sub continuousAt_id).rpow
          (continuousAt_const.sub continuousAt_id) (Or.inl h1β.ne')
      exact h1.mul h2
    have hkn_lim : Tendsto (fun n : ℕ => ((Nat.floor (α + β * (n : ℝ)) : ℕ) : ℝ) / (n : ℝ))
        atTop (nhds β) := by
      have hlo : Tendsto (fun n : ℕ => β + (α - 1) / (n : ℝ)) atTop (nhds β) := by
        have hdiv : Tendsto (fun n : ℕ => (α - 1) / (n : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa using tendsto_const_nhds.add hdiv
      have hhi : Tendsto (fun n : ℕ => β + α / (n : ℝ)) atTop (nhds β) := by
        have hdiv : Tendsto (fun n : ℕ => α / (n : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa using tendsto_const_nhds.add hdiv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
        have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpos_arg : 0 ≤ α + β * (n : ℝ) := by positivity
        have hfl := Nat.sub_one_lt_floor (α + β * (n : ℝ))
        rw [le_div_iff₀ hnR]
        have : β * (n : ℝ) + (α - 1) ≤ ((Nat.floor (α + β * (n : ℝ)) : ℕ) : ℝ) := by linarith
        calc (β + (α - 1) / (n : ℝ)) * (n : ℝ) = β * (n : ℝ) + (α - 1) := by field_simp [hnR.ne']
          _ ≤ ((Nat.floor (α + β * (n : ℝ)) : ℕ) : ℝ) := this
      · refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
        have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpos_arg : 0 ≤ α + β * (n : ℝ) := by positivity
        have hfl := Nat.floor_le hpos_arg
        rw [div_le_iff₀ hnR]
        calc ((Nat.floor (α + β * (n : ℝ)) : ℕ) : ℝ) ≤ α + β * (n : ℝ) := hfl
          _ = (β + α / (n : ℝ)) * (n : ℝ) := by field_simp [hnR.ne']; ring
    have hg_lim : Tendsto (fun n : ℕ => r * g (((Nat.floor (α + β * (n : ℝ)) : ℕ) : ℝ) / (n : ℝ)))
        atTop (nhds (r / R)) := by
      have := (hg_cont.tendsto.comp hkn_lim).const_mul r
      simpa only [Function.comp_def, g, ← hRinv, div_eq_mul_inv] using this
    let θ : ℝ := (r / R + 1) / 2
    have hrR_lt : r / R < 1 := (div_lt_one hRpos).mpr hr
    have hθ_gt : r / R < θ := by dsimp only [θ]; linarith
    have hθ_lt : θ < 1 := by dsimp only [θ]; linarith
    have hθ_pos : 0 < θ := by
      have : 0 ≤ r / R := div_nonneg hr0 hRpos.le
      dsimp only [θ]; linarith
    have hev_g : ∀ᶠ n : ℕ in atTop,
        r * g (((Nat.floor (α + β * (n : ℝ)) : ℕ) : ℝ) / (n : ℝ)) < θ :=
      hg_lim.eventually (Iio_mem_nhds hθ_gt)
    have hN1 : ∃ N1 : ℕ, ∀ n ≥ N1,
        1 ≤ Nat.floor (α + β * (n : ℝ)) ∧ Nat.floor (α + β * (n : ℝ)) ≤ n - 1 ∧ 2 ≤ n := by
      refine ⟨max 2 (max (Nat.ceil (1 / β) + 1) (Nat.ceil (α / (1 - β)) + 1)), fun n hn => ?_⟩
      have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
      have hn1 : (Nat.ceil (1 / β) + 1 : ℕ) ≤ n :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      have hn3 : (Nat.ceil (α / (1 - β)) + 1 : ℕ) ≤ n :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
      have hlo : (1 : ℝ) ≤ α + β * (n : ℝ) := by
        have hceil : 1 / β ≤ (Nat.ceil (1 / β) : ℝ) := Nat.le_ceil _
        have hnR : (Nat.ceil (1 / β) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
        have h1 : 1 ≤ β * (n : ℝ) := by
          have := mul_le_mul_of_nonneg_left (hceil.trans hnR) hβpos.le
          rwa [mul_div_cancel₀ _ hβpos.ne'] at this
        linarith
      have hhi : α + β * (n : ℝ) < (n : ℝ) := by
        have hceil : α / (1 - β) ≤ (Nat.ceil (α / (1 - β)) : ℝ) := Nat.le_ceil _
        have hnR : (Nat.ceil (α / (1 - β)) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega)
        have h1 : α < (1 - β) * (n : ℝ) := by
          have := mul_lt_mul_of_pos_left (hceil.trans_lt hnR) h1β
          rwa [mul_div_cancel₀ _ h1β.ne'] at this
        linarith
      refine ⟨Nat.le_floor (by simpa using hlo), ?_, hn2⟩
      have hlt : Nat.floor (α + β * (n : ℝ)) < n := (Nat.floor_lt (by positivity)).mpr hhi
      omega
    rcases hN1 with ⟨N1, hN1⟩
    have hdom : Summable (fun n : ℕ => α * ((n + 1 : ℕ) : ℝ) * θ ^ n) := by
      have hgeo : Summable (fun n : ℕ => ((n : ℝ) ^ 1) * θ ^ n) := by
        have := summable_pow_mul_geometric_of_norm_lt_one 1 (r := θ) (by rw [Real.norm_of_nonneg hθ_pos.le]; exact hθ_lt)
        exact this
      have hgeo0 : Summable (fun n : ℕ => θ ^ n) := summable_geometric_of_lt_one hθ_pos.le hθ_lt
      have hsum := (hgeo.add hgeo0).mul_left α
      refine hsum.congr (fun n => ?_)
      push_cast
      ring
    refine Summable.of_norm_bounded_eventually (g := fun n : ℕ => α * ((n + 1 : ℕ) : ℝ) * θ ^ n) hdom ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hev_g, eventually_ge_atTop N1] with n hgn hn
    rcases hN1 n hn with ⟨hk1, hkn, hn2⟩
    let k : ℕ := Nat.floor (α + β * (n : ℝ))
    have hn0 : n ≠ 0 := by omega
    have hkn_lt : k < n := by omega
    have hsplit : n - 1 = k + (n - 1 - k) := by omega
    have hprod_le :
        |∏ j ∈ Finset.range (n - 1), (α + β * (n : ℝ) - ((j + 1 : ℕ) : ℝ))| ≤
          (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ) := by
      rw [Finset.abs_prod, hsplit, Finset.prod_range_add]
      have hleft :
          ∏ j ∈ Finset.range k, |α + β * (n : ℝ) - ((j + 1 : ℕ) : ℝ)| ≤ (Nat.factorial k : ℝ) := by
        rw [← prod_range_rev_eq_factorial k]
        refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) ?_
        intro j hj
        rw [Finset.mem_range] at hj
        have hfl_le : (k : ℝ) ≤ α + β * (n : ℝ) := Nat.floor_le (by positivity)
        have hfl_lt : α + β * (n : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
        rw [abs_of_nonneg (by linarith)]
        rw [Nat.cast_sub hj.le]
        push_cast
        linarith
      have hright :
          ∏ i ∈ Finset.range (n - 1 - k), |α + β * (n : ℝ) - ((k + i + 1 : ℕ) : ℝ)| ≤
            (Nat.factorial (n - k) : ℝ) := by
        have h1 :
            ∏ i ∈ Finset.range (n - 1 - k), |α + β * (n : ℝ) - ((k + i + 1 : ℕ) : ℝ)| ≤
              (Nat.factorial (n - 1 - k) : ℝ) := by
          rw [← prod_range_succ_eq_factorial (n - 1 - k)]
          refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) ?_
          intro i _
          have hfl_le : (k : ℝ) ≤ α + β * (n : ℝ) := Nat.floor_le (by positivity)
          have hfl_lt : α + β * (n : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
          have hneg : α + β * (n : ℝ) - ((k + i + 1 : ℕ) : ℝ) ≤ 0 := by
            push_cast
            linarith
          rw [abs_of_nonpos hneg]
          push_cast
          linarith
        exact h1.trans (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
      exact mul_le_mul hleft hright (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (Nat.cast_nonneg _)
    have hcoeff_le : |rotCoeff β α n| ≤ α / (Nat.choose n k : ℝ) := by
      have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      simp only [rotCoeff, hn0, ↓reduceIte, abs_mul, abs_div, abs_of_pos hαpos,
        abs_of_pos hfac_pos]
      have hch_eq : (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ) =
          (Nat.factorial n : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn_lt.le
      have hch_pos : (0 : ℝ) < (Nat.choose n k : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hkn_lt.le)
      calc α / (Nat.factorial n : ℝ) *
              |∏ j ∈ Finset.range (n - 1), (α + β * (n : ℝ) - ((j + 1 : ℕ) : ℝ))|
          ≤ α / (Nat.factorial n : ℝ) * ((Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod_le (by positivity)
        _ = α / (Nat.choose n k : ℝ) := by
            rw [← hch_eq]
            have hkpos : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hnkpos : (Nat.factorial (n - k) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            field_simp [hch_pos.ne', hkpos, hnkpos]
    have hinv := inv_choose_le hk1 hkn
    have hknR : (0 : ℝ) < (k : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    have h1knR : (0 : ℝ) < 1 - (k : ℝ) / (n : ℝ) := by
      rw [sub_pos, div_lt_one (Nat.cast_pos.mpr (by omega))]
      exact Nat.cast_lt.mpr hkn_lt
    have hg_pow : (g ((k : ℝ) / (n : ℝ))) ^ n =
        ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) := by
      dsimp only [g]
      rw [mul_pow, ← Real.rpow_natCast (((k : ℝ) / (n : ℝ)) ^ ((k : ℝ) / (n : ℝ))),
        ← Real.rpow_natCast ((1 - (k : ℝ) / (n : ℝ)) ^ (1 - (k : ℝ) / (n : ℝ))),
        ← Real.rpow_mul hknR.le, ← Real.rpow_mul h1knR.le]
      have hnR0 : ((n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      have he1 : (k : ℝ) / (n : ℝ) * (n : ℝ) = (k : ℝ) := div_mul_cancel₀ _ hnR0
      have he2 : (1 - (k : ℝ) / (n : ℝ)) * (n : ℝ) = ((n - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub hkn_lt.le]
        field_simp [hnR0]
      rw [he1, he2, Real.rpow_natCast, Real.rpow_natCast]
    have hnorm : ‖‖rotCoeff β α n * r ^ n‖‖ = |rotCoeff β α n| * r ^ n := by
      rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr0]
    rw [hnorm]
    calc |rotCoeff β α n| * r ^ n
        ≤ (α / (Nat.choose n k : ℝ)) * r ^ n := mul_le_mul_of_nonneg_right hcoeff_le (pow_nonneg hr0 n)
      _ = α * (1 / (Nat.choose n k : ℝ)) * r ^ n := by ring
      _ ≤ α * (((n + 1 : ℕ) : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k)) * r ^ n := by
            have := mul_le_mul_of_nonneg_left hinv hαpos.le
            exact mul_le_mul_of_nonneg_right this (pow_nonneg hr0 n)
      _ = α * ((n + 1 : ℕ) : ℝ) * (r * g ((k : ℝ) / (n : ℝ))) ^ n := by
            rw [mul_pow, hg_pow]; ring
      _ ≤ α * ((n + 1 : ℕ) : ℝ) * θ ^ n := by
            have hrg_nn : 0 ≤ r * g ((k : ℝ) / (n : ℝ)) := by
              dsimp only [g]
              exact mul_nonneg hr0 (mul_nonneg (Real.rpow_nonneg hknR.le _) (Real.rpow_nonneg h1knR.le _))
            have hpow_le : (r * g ((k : ℝ) / (n : ℝ))) ^ n ≤ θ ^ n :=
              pow_le_pow_left₀ hrg_nn hgn.le n
            exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
  · -- Case 1 < β
    have hβ1 : 0 < β - 1 := by linarith
    let t : ℝ := 1 / β
    have ht0 : 0 < t := div_pos zero_lt_one hβpos
    have ht1 : t < 1 := (div_lt_one hβpos).mpr hβgt
    have h1t : 0 < 1 - t := by linarith
    have h1t_lt : 1 - t < 1 := by linarith
    have hR_eq : t * (1 - t) ^ (β - 1) = R := by
      dsimp only [t, R]
      rw [abs_of_pos hβ1]
      have h1t_eq : 1 - 1 / β = (β - 1) / β := by field_simp [hβpos.ne']
      rw [h1t_eq, Real.div_rpow hβ1.le hβpos.le]
      have hβpow : β * β ^ (β - 1) = β ^ β := by
        rw [← Real.rpow_one_add' hβpos.le (by linarith : (1 : ℝ) + (β - 1) ≠ 0)]
        congr 1; ring
      rw [← hβpow]
      field_simp [hβpos.ne', (Real.rpow_pos_of_pos hβpos (β - 1)).ne']
    let C : ℝ := (1 - t) ^ (-(α + 1))
    have hC_ge1 : 1 ≤ C := by
      dsimp only [C]
      rw [Real.rpow_neg h1t.le]
      have hle : (1 - t) ^ (α + 1) ≤ 1 := by
        calc (1 - t) ^ (α + 1) ≤ (1 : ℝ) ^ (α + 1) :=
              Real.rpow_le_rpow h1t.le h1t_lt.le (by linarith)
          _ = 1 := Real.one_rpow _
      exact one_le_inv₀ (Real.rpow_pos_of_pos h1t _) |>.mpr hle
    have hdom : Summable (fun n : ℕ => C * (r / R) ^ n) :=
      (summable_geometric_of_lt_one (div_nonneg hr0 hRpos.le) ((div_lt_one hRpos).mpr hr)).mul_left C
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hdom
    cases n with
    | zero =>
      simp only [rotCoeff_zero_right, pow_zero, mul_one, norm_one]
      exact hC_ge1
    | succ m =>
      let n := m + 1
      let M : ℕ := Nat.ceil (α + β * (n : ℝ))
      have hM_ge : α + β * (n : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
      have hM_lt : (M : ℝ) < α + β * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hnM : n ≤ M := by
        have hlt : (n : ℝ) < (M : ℝ) := by
          have : (n : ℝ) < α + β * (n : ℝ) := by
            have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
            nlinarith
          linarith
        exact (Nat.cast_lt.mp hlt).le
      have hrot_nn : 0 ≤ rotCoeff β α n := by
        simp only [n, rotCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        refine mul_nonneg (div_nonneg hαpos.le (Nat.cast_nonneg _)) ?_
        refine Finset.prod_nonneg ?_
        intro j hj
        rw [Finset.mem_range] at hj
        have hj' : ((j + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        have hnR : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
        nlinarith
      have hrot_le_ch : rotCoeff β α n ≤ (Nat.choose M n : ℝ) := by
        simp only [n, rotCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hfac_pos : (0 : ℝ) < (Nat.factorial (m + 1) : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos (m + 1))
        have hαM : α ≤ (M : ℝ) := by
          have : 0 ≤ β * (n : ℝ) := by positivity
          linarith
        have hprod_le :
            ∏ j ∈ Finset.range m, (α + β * ((m + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) ≤
              ∏ j ∈ Finset.range m, ((M : ℝ) - ((j + 1 : ℕ) : ℝ)) := by
          refine Finset.prod_le_prod ?_ ?_
          · intro j hj
            rw [Finset.mem_range] at hj
            have hj' : ((j + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
            have hnR : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
            nlinarith
          · intro j _
            linarith
        have hdesc :
            (M : ℝ) * ∏ j ∈ Finset.range m, ((M : ℝ) - ((j + 1 : ℕ) : ℝ)) =
              (M.descFactorial (m + 1) : ℝ) := by
          rw [← prod_range_sub_eq_descFactorial M (m + 1), Finset.prod_range_succ']
          simp only [Nat.cast_zero, sub_zero, mul_comm]
        have hdesc_ch : (M.descFactorial (m + 1) : ℝ) =
            (Nat.factorial (m + 1) : ℝ) * (Nat.choose M (m + 1) : ℝ) := by
          exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose M (m + 1)
        calc α / (Nat.factorial (m + 1) : ℝ) *
                ∏ j ∈ Finset.range m, (α + β * ((m + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ))
            ≤ (M : ℝ) / (Nat.factorial (m + 1) : ℝ) *
                ∏ j ∈ Finset.range m, ((M : ℝ) - ((j + 1 : ℕ) : ℝ)) := by
                  have h1 : α / (Nat.factorial (m + 1) : ℝ) ≤ (M : ℝ) / (Nat.factorial (m + 1) : ℝ) :=
                    div_le_div_of_nonneg_right hαM hfac_pos.le
                  have h2 : 0 ≤ ∏ j ∈ Finset.range m, (α + β * ((m + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) := by
                    refine Finset.prod_nonneg ?_
                    intro j hj
                    rw [Finset.mem_range] at hj
                    have hj' : ((j + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
                    have hnR : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
                    nlinarith
                  exact mul_le_mul h1 hprod_le h2 (by positivity)
          _ = ((M : ℝ) * ∏ j ∈ Finset.range m, ((M : ℝ) - ((j + 1 : ℕ) : ℝ))) /
                (Nat.factorial (m + 1) : ℝ) := by ring
          _ = (Nat.choose M (m + 1) : ℝ) := by
                rw [hdesc, hdesc_ch, mul_div_cancel_left₀ _ hfac_pos.ne']
      have hbin_term : t ^ n * (1 - t) ^ (M - n) * (Nat.choose M n : ℝ) ≤ 1 := by
        have hbin := add_pow t (1 - t) M
        rw [add_sub_cancel, one_pow] at hbin
        calc t ^ n * (1 - t) ^ (M - n) * (Nat.choose M n : ℝ)
            ≤ ∑ k ∈ Finset.range (M + 1), t ^ k * (1 - t) ^ (M - k) * (Nat.choose M k : ℝ) :=
              Finset.single_le_sum (f := fun k => t ^ k * (1 - t) ^ (M - k) * (Nat.choose M k : ℝ))
                (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hnM))
          _ = 1 := hbin.symm
      have hexp_le : ((M - n : ℕ) : ℝ) ≤ (β - 1) * (n : ℝ) + (α + 1) := by
        rw [Nat.cast_sub hnM]
        linarith
      have hpow_ge : (1 - t) ^ (α + 1) * ((1 - t) ^ (β - 1)) ^ n ≤ (1 - t) ^ (M - n) := by
        rw [← Real.rpow_natCast (1 - t) (M - n), ← Real.rpow_natCast ((1 - t) ^ (β - 1)) n,
          ← Real.rpow_mul h1t.le, ← Real.rpow_add h1t]
        refine Real.rpow_le_rpow_of_exponent_ge h1t h1t_lt.le ?_
        linarith
      have hch_bound : (Nat.choose M n : ℝ) ≤ C * R⁻¹ ^ n := by
        have hpos_den : 0 < (1 - t) ^ (α + 1) * R ^ n := by positivity
        have h1 : (Nat.choose M n : ℝ) * ((1 - t) ^ (α + 1) * R ^ n) ≤ 1 := by
          calc (Nat.choose M n : ℝ) * ((1 - t) ^ (α + 1) * R ^ n)
              = (Nat.choose M n : ℝ) * ((1 - t) ^ (α + 1) * (t * (1 - t) ^ (β - 1)) ^ n) := by
                  rw [hR_eq]
            _ = t ^ n * ((1 - t) ^ (α + 1) * ((1 - t) ^ (β - 1)) ^ n) * (Nat.choose M n : ℝ) := by
                  rw [mul_pow]; ring
            _ ≤ t ^ n * (1 - t) ^ (M - n) * (Nat.choose M n : ℝ) := by
                  have := mul_le_mul_of_nonneg_left hpow_ge (pow_nonneg ht0.le n)
                  exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
            _ ≤ 1 := hbin_term
        have hC_eq : C = ((1 - t) ^ (α + 1))⁻¹ := by
          dsimp only [C]; rw [Real.rpow_neg h1t.le]
        rw [hC_eq, inv_pow, ← mul_inv, ← one_div, le_div_iff₀ hpos_den]
        exact h1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hrot_nn, abs_pow, abs_of_nonneg hr0]
      calc rotCoeff β α n * r ^ n
          ≤ (Nat.choose M n : ℝ) * r ^ n := mul_le_mul_of_nonneg_right hrot_le_ch (pow_nonneg hr0 n)
        _ ≤ (C * R⁻¹ ^ n) * r ^ n := mul_le_mul_of_nonneg_right hch_bound (pow_nonneg hr0 n)
        _ = C * (r / R) ^ n := by rw [div_eq_mul_inv, mul_pow]; ring

private noncomputable def rotSum (β α z : ℝ) : ℝ :=
  ∑' n, rotCoeff β α n * z ^ n

private lemma summable_norm_rotCoeff_abs {β α z : ℝ} (hβpos : 0 < β) (hβne : β ≠ 1)
    (hαpos : 0 < α) (hz : |z| < |β - 1| ^ (β - 1) / β ^ β) :
    Summable (fun n => ‖rotCoeff β α n * z ^ n‖) := by
  have h := summable_norm_rotCoeff hβpos hβne hαpos (abs_nonneg z) hz
  refine h.congr (fun n => ?_)
  simp [Real.norm_eq_abs]

private lemma rotSum_mul {β α1 α2 z : ℝ} (hβpos : 0 < β) (hβne : β ≠ 1)
    (hα1 : 0 < α1) (hα2 : 0 < α2) (hz : |z| < |β - 1| ^ (β - 1) / β ^ β) :
    rotSum β α1 z * rotSum β α2 z = rotSum β (α1 + α2) z := by
  unfold rotSum
  have h1 := summable_norm_rotCoeff_abs hβpos hβne hα1 hz
  have h2 := summable_norm_rotCoeff_abs hβpos hβne hα2 hz
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm h1 h2]
  congr 1
  ext n
  have hterm :
      ∑ k ∈ Finset.range (n + 1), (rotCoeff β α1 k * z ^ k) * (rotCoeff β α2 (n - k) * z ^ (n - k)) =
      (∑ k ∈ Finset.range (n + 1), rotCoeff β α1 k * rotCoeff β α2 (n - k)) * z ^ n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc (rotCoeff β α1 k * z ^ k) * (rotCoeff β α2 (n - k) * z ^ (n - k))
        = (rotCoeff β α1 k * rotCoeff β α2 (n - k)) * (z ^ k * z ^ (n - k)) := by ring
      _ = (rotCoeff β α1 k * rotCoeff β α2 (n - k)) * z ^ n := by
            rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [hterm, rothe_hagen n β α1 α2]

private lemma rotSum_pow {β α z : ℝ} (hβpos : 0 < β) (hβne : β ≠ 1)
    (hαpos : 0 < α) (hz : |z| < |β - 1| ^ (β - 1) / β ^ β) :
    ∀ m : ℕ, 1 ≤ m → (rotSum β α z) ^ m = rotSum β ((m : ℝ) * α) z := by
  intro m hm
  cases m with
  | zero => omega
  | succ k =>
    induction k with
    | zero =>
      simp
    | succ k ih =>
      have hk1 : 1 ≤ k + 1 := by omega
      rw [pow_succ, ih hk1, rotSum_mul hβpos hβne (by positivity) hαpos hz]
      congr 1
      push_cast
      ring

private lemma rotSum_one_eq {β z : ℝ} (hβpos : 0 < β) (hβne : β ≠ 1)
    (hz : |z| < |β - 1| ^ (β - 1) / β ^ β) :
    rotSum β 1 z = 1 + z * rotSum β β z := by
  unfold rotSum
  have hs1 : Summable (fun n => rotCoeff β 1 n * z ^ n) :=
    (summable_norm_rotCoeff_abs hβpos hβne zero_lt_one hz).of_norm
  rw [hs1.tsum_eq_zero_add]
  simp only [rotCoeff_zero_right, pow_zero, mul_one]
  congr 1
  rw [← tsum_mul_left]
  congr 1
  ext n
  rw [rotCoeff_one_succ, pow_succ']
  ring

private lemma trinom_general :
    ∀ (p q : ℕ) (zeta : ℝ), 1 ≤ p → 1 ≤ q → p ≠ q → 0 ≤ zeta → zeta < trinomRadius p q →
      ∃ v : ℝ, 0 < v ∧ v ≤ 1 ∧ v ^ p + zeta * v ^ q = 1 ∧
        HasSum (trinomTerm p q zeta) v := by
  intro p q zeta hp hq hpq hzeta hrad
  let β : ℝ := (q : ℝ) / (p : ℝ)
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβpos : 0 < β := div_pos hqR hpR
  have hβne : β ≠ 1 := by
    intro h
    have : (q : ℝ) = (p : ℝ) := (div_eq_one_iff_eq hpR.ne').mp h
    exact hpq (Nat.cast_injective this).symm
  have hrad_eq : trinomRadius p q = |β - 1| ^ (β - 1) / β ^ β := rfl
  let V : ℝ → ℝ := fun w => rotSum β (1 / (p : ℝ)) (-w)
  have hV_eq : ∀ w : ℝ, 0 ≤ w → w < trinomRadius p q →
      (V w) ^ p + w * (V w) ^ q = 1 := by
    intro w hw0 hwlt
    have habs : |-w| < |β - 1| ^ (β - 1) / β ^ β := by
      rw [abs_neg, abs_of_nonneg hw0]
      exact hwlt
    have hαpos : 0 < 1 / (p : ℝ) := div_pos zero_lt_one hpR
    have hVp : (V w) ^ p = rotSum β 1 (-w) := by
      dsimp only [V]
      rw [rotSum_pow hβpos hβne hαpos habs p hp]
      congr 1
      field_simp [hpR.ne']
    have hVq : (V w) ^ q = rotSum β β (-w) := by
      dsimp only [V]
      rw [rotSum_pow hβpos hβne hαpos habs q hq]
      congr 1
      dsimp only [β]
      ring
    rw [hVp, hVq, rotSum_one_eq hβpos hβne habs]
    ring
  have hV_hasSum : ∀ w : ℝ, 0 ≤ w → w < trinomRadius p q →
      HasSum (trinomTerm p q w) (V w) := by
    intro w hw0 hwlt
    have habs : |-w| < |β - 1| ^ (β - 1) / β ^ β := by
      rw [abs_neg, abs_of_nonneg hw0]
      exact hwlt
    have hs : Summable (fun n => rotCoeff β (1 / (p : ℝ)) n * (-w) ^ n) :=
      (summable_norm_rotCoeff_abs hβpos hβne (div_pos zero_lt_one hpR) habs).of_norm
    have hhs := hs.hasSum
    refine hhs.congr_fun (fun n => ?_)
    exact trinomTerm_eq_rotCoeff p q hp w n
  let r : ℝ := (zeta + trinomRadius p q) / 2
  have hr0 : 0 ≤ r := by dsimp only [r]; linarith
  have hzr : zeta ≤ r := by dsimp only [r]; linarith
  have hr_lt : r < |β - 1| ^ (β - 1) / β ^ β := by
    rw [← hrad_eq]; dsimp only [r]; linarith
  have hV_cont : ContinuousOn V (Icc 0 zeta) := by
    have hcont : ContinuousOn (fun w => ∑' n, rotCoeff β (1 / (p : ℝ)) n * (-w) ^ n) (Icc 0 zeta) := by
      refine continuousOn_tsum (u := fun n => ‖rotCoeff β (1 / (p : ℝ)) n * r ^ n‖) ?_ ?_ ?_
      · intro n
        exact (continuous_const.mul (continuous_neg.pow n)).continuousOn
      · exact summable_norm_rotCoeff hβpos hβne (div_pos zero_lt_one hpR) hr0 hr_lt
      · intro n w hw
        simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg hw.1, abs_of_nonneg hr0]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.1 (hw.2.trans hzr) n) (abs_nonneg _)
    exact hcont
  have hV0 : V 0 = 1 := by
    have hs : HasSum (trinomTerm p q 0) (V 0) := hV_hasSum 0 le_rfl (lt_of_le_of_lt hzeta hrad)
    have h1 : HasSum (trinomTerm p q 0) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        rw [Finset.sum_eq_single 0]
        · simp [trinomTerm]
        · intro k _ hk0
          simp [trinomTerm, hk0]
        · intro h0
          exact absurd (Finset.mem_range.mpr hN) h0
      · intro n
        cases n with
        | zero => simp [trinomTerm]
        | succ m => simp [trinomTerm]
    exact hs.unique h1
  have hV_pos : 0 < V zeta := by
    by_contra hle
    push Not at hle
    have hmem : (0 : ℝ) ∈ Icc (V zeta) (V 0) := ⟨hle, by linarith⟩
    rcases intermediate_value_Icc' hzeta hV_cont hmem with ⟨w, hwIcc, hw0⟩
    have heq := hV_eq w hwIcc.1 (lt_of_le_of_lt hwIcc.2 hrad)
    rw [hw0, zero_pow (by omega), zero_pow (by omega), mul_zero, add_zero] at heq
    norm_num at heq
  have hV_le : V zeta ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have heq := hV_eq zeta hzeta hrad
    have hvp : 1 < (V zeta) ^ p := one_lt_pow₀ hgt (by omega)
    have hvq : 0 ≤ zeta * (V zeta) ^ q := mul_nonneg hzeta (pow_nonneg hV_pos.le q)
    linarith
  exact ⟨V zeta, hV_pos, hV_le, hV_eq zeta hzeta hrad, hV_hasSum zeta hzeta hrad⟩

private lemma trinomRadius_recip {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p ≠ q) :
    (trinomRadius p q) ^ ((p : ℝ) / (q : ℝ)) * trinomRadius q p = 1 := by
  unfold trinomRadius
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  let α : ℝ := (q : ℝ) / (p : ℝ)
  have hαpos : 0 < α := div_pos hqR hpR
  have hαne1 : α ≠ 1 := by
    intro h
    have : (q : ℝ) = (p : ℝ) := (div_eq_one_iff_eq hpR.ne').mp h
    exact hpq (Nat.cast_injective this).symm
  have hinv_eq : (p : ℝ) / (q : ℝ) = α⁻¹ := by
    dsimp only [α]; rw [inv_div]
  change ((|α - 1| ^ (α - 1)) / (α ^ α)) ^ ((p : ℝ) / (q : ℝ)) *
      ((|((p : ℝ) / (q : ℝ)) - 1| ^ (((p : ℝ) / (q : ℝ)) - 1)) /
        (((p : ℝ) / (q : ℝ)) ^ ((p : ℝ) / (q : ℝ)))) = 1
  rw [hinv_eq]
  have habs_pos : 0 < |α - 1| := abs_pos.mpr (sub_ne_zero.mpr hαne1)
  have h1 : |α⁻¹ - 1| = |α - 1| / α := by
    have : α⁻¹ - 1 = -(α - 1) / α := by field_simp [hαpos.ne']; ring
    rw [this, abs_div, abs_neg, abs_of_pos hαpos]
  rw [Real.div_rpow (Real.rpow_nonneg habs_pos.le _) (Real.rpow_nonneg hαpos.le _),
    ← Real.rpow_mul habs_pos.le, ← Real.rpow_mul hαpos.le,
    mul_inv_cancel₀ hαpos.ne', Real.rpow_one,
    h1, Real.div_rpow habs_pos.le hαpos.le,
    Real.inv_rpow hαpos.le]
  have hα1 : (α - 1) * α⁻¹ + (α⁻¹ - 1) = 0 := by
    field_simp [hαpos.ne']
    ring
  have hα2 : α ^ (α⁻¹ - 1) * (α ^ α⁻¹)⁻¹ = α⁻¹ := by
    rw [← Real.rpow_neg hαpos.le, ← Real.rpow_add hαpos]
    have : α⁻¹ - 1 + -α⁻¹ = -1 := by ring
    rw [this, Real.rpow_neg_one]
  have hne1 : α ≠ 0 := hαpos.ne'
  have hne2 : α ^ (α⁻¹ - 1) ≠ 0 := (Real.rpow_pos_of_pos hαpos _).ne'
  have hne3 : (α ^ α⁻¹)⁻¹ ≠ 0 := inv_ne_zero (Real.rpow_pos_of_pos hαpos _).ne'
  calc |α - 1| ^ ((α - 1) * α⁻¹) / α * (|α - 1| ^ (α⁻¹ - 1) / α ^ (α⁻¹ - 1) / (α ^ α⁻¹)⁻¹)
      = (|α - 1| ^ ((α - 1) * α⁻¹) * |α - 1| ^ (α⁻¹ - 1)) /
          (α * (α ^ (α⁻¹ - 1) * (α ^ α⁻¹)⁻¹)) := by field_simp [hne1, hne2, hne3]
    _ = |α - 1| ^ ((α - 1) * α⁻¹ + (α⁻¹ - 1)) / (α * α⁻¹) := by
          rw [← Real.rpow_add habs_pos, hα2]
    _ = 1 := by
          rw [hα1, Real.rpow_zero, mul_inv_cancel₀ hne1, div_one]

private lemma clause3_k4 :
    ∀ a d g c : ℝ, 0 < a → 0 < d → 0 < g → 0 < c → d < 4 * a * c →
      let A : ℝ := Real.sqrt (4 * a * d * c)
      let C : ℝ := d + g
      let zeta4 : ℝ := g * C ^ ((3 : ℝ) / 5) / A ^ ((8 : ℝ) / 5)
      (zeta4 < trinomRadius 5 8 →
        ∃ v : ℝ, HasSum (trinomTerm 5 8 zeta4) v ∧
          let yStar : ℝ := (C / A) ^ ((1 : ℝ) / 5) * v
          let xStar : ℝ := (yStar ^ (-2 : ℤ) - 1) / c
          0 < xStar ∧ S_mo_467688_c2.residual a d g c 4 xStar = 0 ∧
          ∀ y > 0, score a d g c 4 y ≤ score a d g c 4 xStar) ∧
      (trinomRadius 5 8 < zeta4 →
        let zeta4' : ℝ := A * C ^ (-(3 : ℝ) / 8) / g ^ ((5 : ℝ) / 8)
        ∃ v : ℝ, HasSum (trinomTerm 8 5 zeta4') v ∧
          let yStar : ℝ := (C / g) ^ ((1 : ℝ) / 8) * v
          let xStar : ℝ := (yStar ^ (-2 : ℤ) - 1) / c
          0 < xStar ∧ S_mo_467688_c2.residual a d g c 4 xStar = 0 ∧
          ∀ y > 0, score a d g c 4 y ≤ score a d g c 4 xStar) := by
  intro a d g c ha hd hg hc hlt
  dsimp only
  let A : ℝ := Real.sqrt (4 * a * d * c)
  let C : ℝ := d + g
  let zeta4 : ℝ := g * C ^ ((3 : ℝ) / 5) / A ^ ((8 : ℝ) / 5)
  have hApos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hAsq : A ^ 2 = 4 * a * d * c := Real.sq_sqrt (by positivity)
  have hd_lt_A : d < A := by
    have : d ^ 2 < A ^ 2 := by rw [hAsq]; nlinarith
    nlinarith [sq_nonneg (A - d)]
  have hCpos : 0 < C := by positivity
  have hfrom_y : ∀ yStar : ℝ, 0 < yStar → A * yStar ^ 5 + g * yStar ^ 8 = C →
      let xStar : ℝ := (yStar ^ (-2 : ℤ) - 1) / c
      0 < xStar ∧ S_mo_467688_c2.residual a d g c 4 xStar = 0 ∧
      ∀ y > 0, score a d g c 4 y ≤ score a d g c 4 xStar := by
    intro yStar hypos hyeq
    dsimp only
    have hylt : yStar < 1 := by
      by_contra hge
      push Not at hge
      have h5 : 1 ≤ yStar ^ 5 := one_le_pow₀ hge
      have h8 : 1 ≤ yStar ^ 8 := one_le_pow₀ hge
      have : C < A * yStar ^ 5 + g * yStar ^ 8 := by dsimp only [C]; nlinarith
      linarith
    have hym2 : 1 < yStar ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_ofNat]
      exact (one_lt_inv₀ (sq_pos_of_pos hypos)).mpr (by nlinarith)
    have hxpos : 0 < (yStar ^ (-2 : ℤ) - 1) / c := div_pos (by linarith) hc
    have h1cx : 1 + c * ((yStar ^ (-2 : ℤ) - 1) / c) = (yStar ^ 2)⁻¹ := by
      rw [zpow_neg, zpow_ofNat]
      field_simp [hc.ne']
      ring
    have hres : S_mo_467688_c2.residual a d g c 4 ((yStar ^ (-2 : ℤ) - 1) / c) = 0 := by
      unfold S_mo_467688_c2.residual gain
      rw [h1cx]
      have hp4 : ((yStar ^ 2)⁻¹) ^ (-(4 : ℝ)) = yStar ^ 8 := by
        rw [Real.inv_rpow (sq_nonneg yStar), Real.rpow_neg (sq_nonneg yStar), inv_inv]
        norm_cast
        ring
      have hp5 : ((yStar ^ 2)⁻¹) ^ (-(4 : ℝ) - 1) = yStar ^ 10 := by
        rw [show -(4 : ℝ) - 1 = -(5 : ℝ) by norm_num, Real.inv_rpow (sq_nonneg yStar),
          Real.rpow_neg (sq_nonneg yStar), inv_inv]
        norm_cast
        ring
      rw [hp4, hp5]
      have h1 : d + g * (1 - yStar ^ 8) = A * yStar ^ 5 := by
        dsimp only [C] at hyeq; linarith
      rw [h1]
      calc (A * yStar ^ 5) ^ 2 - a * d * c * 4 * yStar ^ 10
          = (A ^ 2 - 4 * a * d * c) * yStar ^ 10 := by ring
        _ = 0 := by rw [hAsq]; ring
    exact ⟨hxpos, hres, max_of_residual_eq_zero ha hd hg.le hc (by norm_num) hxpos hres⟩
  constructor
  · intro hzlt
    have hz0 : 0 ≤ zeta4 := by positivity
    rcases trinom_general 5 8 zeta4 (by omega) (by omega) (by omega) hz0 hzlt with
      ⟨v, hvpos, _, hveq, hvsum⟩
    refine ⟨v, hvsum, ?_⟩
    let yStar : ℝ := (C / A) ^ ((1 : ℝ) / 5) * v
    have hypos : 0 < yStar := mul_pos (Real.rpow_pos_of_pos (div_pos hCpos hApos) _) hvpos
    have hyeq : A * yStar ^ 5 + g * yStar ^ 8 = C := by
      dsimp only [yStar]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((C / A) ^ ((1 : ℝ) / 5)) 5,
        ← Real.rpow_natCast ((C / A) ^ ((1 : ℝ) / 5)) 8,
        ← Real.rpow_mul (div_pos hCpos hApos).le, ← Real.rpow_mul (div_pos hCpos hApos).le]
      have he5 : (1 : ℝ) / 5 * (5 : ℕ) = 1 := by norm_num
      have he8 : (1 : ℝ) / 5 * (8 : ℕ) = (8 : ℝ) / 5 := by norm_num
      rw [he5, he8, Real.rpow_one, Real.div_rpow hCpos.le hApos.le]
      have hterm1 : A * (C / A * v ^ 5) = C * v ^ 5 := by field_simp [hApos.ne']
      have hterm2 : g * (C ^ ((8 : ℝ) / 5) / A ^ ((8 : ℝ) / 5) * v ^ 8) = C * (zeta4 * v ^ 8) := by
        dsimp only [zeta4]
        have hC8 : C ^ ((8 : ℝ) / 5) = C * C ^ ((3 : ℝ) / 5) := by
          rw [← Real.rpow_one_add' hCpos.le (by norm_num)]
          congr 1; norm_num
        rw [hC8]
        ring
      rw [hterm1, hterm2, ← mul_add, hveq, mul_one]
    exact hfrom_y yStar hypos hyeq
  · intro hzgt
    let zeta4' : ℝ := A * C ^ (-(3 : ℝ) / 8) / g ^ ((5 : ℝ) / 8)
    have hz0 : 0 ≤ zeta4' := by positivity
    have hzprod : zeta4 ^ ((5 : ℝ) / 8) * zeta4' = 1 := by
      dsimp only [zeta4, zeta4']
      have hgC_nn : 0 ≤ g * C ^ ((3 : ℝ) / 5) := by positivity
      have hA_nn : 0 ≤ A ^ ((8 : ℝ) / 5) := by positivity
      rw [Real.div_rpow hgC_nn hA_nn, Real.mul_rpow hg.le (Real.rpow_nonneg hCpos.le _),
        ← Real.rpow_mul hCpos.le, ← Real.rpow_mul hApos.le]
      have e1 : (3 : ℝ) / 5 * ((5 : ℝ) / 8) = (3 : ℝ) / 8 := by norm_num
      have e2 : (8 : ℝ) / 5 * ((5 : ℝ) / 8) = 1 := by norm_num
      rw [e1, e2, Real.rpow_one, show -(3 : ℝ) / 8 = -((3 : ℝ) / 8) by ring,
        Real.rpow_neg hCpos.le]
      have h1 : g ^ ((5 : ℝ) / 8) ≠ 0 := (Real.rpow_pos_of_pos hg _).ne'
      have h2 : C ^ ((3 : ℝ) / 8) ≠ 0 := (Real.rpow_pos_of_pos hCpos _).ne'
      field_simp [hApos.ne', h1, h2]
    have hrad_pos : 0 < trinomRadius 5 8 := by
      unfold trinomRadius
      have h1 : (0 : ℝ) < |(8 : ℝ) / 5 - 1| := by norm_num
      exact div_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos (by norm_num) _)
    have hrecip : (trinomRadius 5 8) ^ ((5 : ℝ) / 8) * trinomRadius 8 5 = 1 := by
      simpa using trinomRadius_recip (p := 5) (q := 8) (by omega) (by omega) (by omega)
    have hzlt' : zeta4' < trinomRadius 8 5 := by
      have hpow_lt : (trinomRadius 5 8) ^ ((5 : ℝ) / 8) < zeta4 ^ ((5 : ℝ) / 8) :=
        Real.rpow_lt_rpow hrad_pos.le hzgt (by norm_num)
      have hrpow_pos : 0 < (trinomRadius 5 8) ^ ((5 : ℝ) / 8) :=
        Real.rpow_pos_of_pos hrad_pos _
      have heq1 : zeta4' = (zeta4 ^ ((5 : ℝ) / 8))⁻¹ := by
        exact eq_inv_of_mul_eq_one_right hzprod
      have heq2 : trinomRadius 8 5 = ((trinomRadius 5 8) ^ ((5 : ℝ) / 8))⁻¹ := by
        exact eq_inv_of_mul_eq_one_right hrecip
      rw [heq1, heq2]
      exact inv_strictAnti₀ hrpow_pos hpow_lt
    rcases trinom_general 8 5 zeta4' (by omega) (by omega) (by omega) hz0 hzlt' with
      ⟨v, hvpos, _, hveq, hvsum⟩
    refine ⟨v, hvsum, ?_⟩
    let yStar : ℝ := (C / g) ^ ((1 : ℝ) / 8) * v
    have hypos : 0 < yStar := mul_pos (Real.rpow_pos_of_pos (div_pos hCpos hg) _) hvpos
    have hyeq : A * yStar ^ 5 + g * yStar ^ 8 = C := by
      dsimp only [yStar]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((C / g) ^ ((1 : ℝ) / 8)) 5,
        ← Real.rpow_natCast ((C / g) ^ ((1 : ℝ) / 8)) 8,
        ← Real.rpow_mul (div_pos hCpos hg).le, ← Real.rpow_mul (div_pos hCpos hg).le]
      have he5 : (1 : ℝ) / 8 * (5 : ℕ) = (5 : ℝ) / 8 := by norm_num
      have he8 : (1 : ℝ) / 8 * (8 : ℕ) = 1 := by norm_num
      rw [he5, he8, Real.rpow_one, Real.div_rpow hCpos.le hg.le]
      have hterm1 : g * (C / g * v ^ 8) = C * v ^ 8 := by field_simp [hg.ne']
      have hterm2 : A * (C ^ ((5 : ℝ) / 8) / g ^ ((5 : ℝ) / 8) * v ^ 5) = C * (zeta4' * v ^ 5) := by
        dsimp only [zeta4']
        have hC5 : C ^ ((5 : ℝ) / 8) = C * C ^ (-(3 : ℝ) / 8) := by
          rw [← Real.rpow_one_add' hCpos.le (by norm_num)]
          congr 1; norm_num
        rw [hC5]
        ring
      rw [hterm1, hterm2, add_comm, ← mul_add, hveq, mul_one]
    exact hfrom_y yStar hypos hyeq

private lemma clause3_kQuarter :
    ∀ a d g c : ℝ, 0 < a → 0 < d → 0 < g → 0 < c → d < a * c / 4 →
      let A : ℝ := Real.sqrt (a * d * c / 4)
      let C : ℝ := d + g
      let zetaQ : ℝ := g * C ^ (-(3 : ℝ) / 5) / A ^ ((2 : ℝ) / 5)
      (zetaQ < trinomRadius 5 2 →
        ∃ v : ℝ, HasSum (trinomTerm 5 2 zetaQ) v ∧
          let zStar : ℝ := (C / A) ^ ((1 : ℝ) / 5) * v
          let xStar : ℝ := (zStar ^ (-8 : ℤ) - 1) / c
          0 < xStar ∧ S_mo_467688_c2.residual a d g c (1 / 4) xStar = 0 ∧
          ∀ y > 0, score a d g c (1 / 4) y ≤ score a d g c (1 / 4) xStar) ∧
      (trinomRadius 5 2 < zetaQ →
        let zetaQ' : ℝ := A * C ^ ((3 : ℝ) / 2) / g ^ ((5 : ℝ) / 2)
        ∃ v : ℝ, HasSum (trinomTerm 2 5 zetaQ') v ∧
          let zStar : ℝ := (C / g) ^ ((1 : ℝ) / 2) * v
          let xStar : ℝ := (zStar ^ (-8 : ℤ) - 1) / c
          0 < xStar ∧ S_mo_467688_c2.residual a d g c (1 / 4) xStar = 0 ∧
          ∀ y > 0, score a d g c (1 / 4) y ≤ score a d g c (1 / 4) xStar) := by
  intro a d g c ha hd hg hc hlt
  dsimp only
  let A : ℝ := Real.sqrt (a * d * c / 4)
  let C : ℝ := d + g
  let zetaQ : ℝ := g * C ^ (-(3 : ℝ) / 5) / A ^ ((2 : ℝ) / 5)
  have hApos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hAsq : A ^ 2 = a * d * c / 4 := Real.sq_sqrt (by positivity)
  have hd_lt_A : d < A := by
    have : d ^ 2 < A ^ 2 := by rw [hAsq]; nlinarith
    nlinarith [sq_nonneg (A - d)]
  have hCpos : 0 < C := by positivity
  have hfrom_z : ∀ zStar : ℝ, 0 < zStar → A * zStar ^ 5 + g * zStar ^ 2 = C →
      let xStar : ℝ := (zStar ^ (-8 : ℤ) - 1) / c
      0 < xStar ∧ S_mo_467688_c2.residual a d g c (1 / 4) xStar = 0 ∧
      ∀ y > 0, score a d g c (1 / 4) y ≤ score a d g c (1 / 4) xStar := by
    intro zStar hzpos hzeq
    dsimp only
    have hzlt : zStar < 1 := by
      by_contra hge
      push Not at hge
      have h5 : 1 ≤ zStar ^ 5 := one_le_pow₀ hge
      have h2 : 1 ≤ zStar ^ 2 := one_le_pow₀ hge
      have : C < A * zStar ^ 5 + g * zStar ^ 2 := by dsimp only [C]; nlinarith
      linarith
    have hzm8 : 1 < zStar ^ (-8 : ℤ) := by
      rw [zpow_neg, zpow_ofNat]
      exact (one_lt_inv₀ (pow_pos hzpos 8)).mpr (pow_lt_one₀ hzpos.le hzlt (by omega))
    have hxpos : 0 < (zStar ^ (-8 : ℤ) - 1) / c := div_pos (by linarith) hc
    have h1cx : 1 + c * ((zStar ^ (-8 : ℤ) - 1) / c) = (zStar ^ 8)⁻¹ := by
      rw [zpow_neg, zpow_ofNat]
      field_simp [hc.ne']
      ring
    have hres : S_mo_467688_c2.residual a d g c (1 / 4) ((zStar ^ (-8 : ℤ) - 1) / c) = 0 := by
      unfold S_mo_467688_c2.residual gain
      rw [h1cx]
      have hz8nn : 0 ≤ zStar ^ 8 := pow_nonneg hzpos.le 8
      have hp1 : ((zStar ^ 8)⁻¹) ^ (-(1 / 4 : ℝ)) = zStar ^ 2 := by
        rw [Real.inv_rpow hz8nn, Real.rpow_neg hz8nn, inv_inv, ← Real.rpow_natCast zStar 8,
          ← Real.rpow_mul hzpos.le]
        have he : ((8 : ℕ) : ℝ) * (1 / 4 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
        rw [he, Real.rpow_natCast]
      have hp2 : ((zStar ^ 8)⁻¹) ^ (-(1 / 4 : ℝ) - 1) = zStar ^ 10 := by
        rw [show -(1 / 4 : ℝ) - 1 = -(5 / 4 : ℝ) by norm_num, Real.inv_rpow hz8nn,
          Real.rpow_neg hz8nn, inv_inv, ← Real.rpow_natCast zStar 8, ← Real.rpow_mul hzpos.le]
        have he : ((8 : ℕ) : ℝ) * (5 / 4 : ℝ) = ((10 : ℕ) : ℝ) := by norm_num
        rw [he, Real.rpow_natCast]
      rw [hp1, hp2]
      have h1 : d + g * (1 - zStar ^ 2) = A * zStar ^ 5 := by
        dsimp only [C] at hzeq; linarith
      rw [h1]
      calc (A * zStar ^ 5) ^ 2 - a * d * c * (1 / 4) * zStar ^ 10
          = (A ^ 2 - a * d * c / 4) * zStar ^ 10 := by ring
        _ = 0 := by rw [hAsq]; ring
    exact ⟨hxpos, hres, max_of_residual_eq_zero ha hd hg.le hc (by norm_num) hxpos hres⟩
  constructor
  · intro hzlt
    have hz0 : 0 ≤ zetaQ := by positivity
    rcases trinom_general 5 2 zetaQ (by omega) (by omega) (by omega) hz0 hzlt with
      ⟨v, hvpos, _, hveq, hvsum⟩
    refine ⟨v, hvsum, ?_⟩
    let zStar : ℝ := (C / A) ^ ((1 : ℝ) / 5) * v
    have hzpos : 0 < zStar := mul_pos (Real.rpow_pos_of_pos (div_pos hCpos hApos) _) hvpos
    have hzeq : A * zStar ^ 5 + g * zStar ^ 2 = C := by
      dsimp only [zStar]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((C / A) ^ ((1 : ℝ) / 5)) 5,
        ← Real.rpow_natCast ((C / A) ^ ((1 : ℝ) / 5)) 2,
        ← Real.rpow_mul (div_pos hCpos hApos).le, ← Real.rpow_mul (div_pos hCpos hApos).le]
      have he5 : (1 : ℝ) / 5 * (5 : ℕ) = 1 := by norm_num
      have he2 : (1 : ℝ) / 5 * (2 : ℕ) = (2 : ℝ) / 5 := by norm_num
      rw [he5, he2, Real.rpow_one, Real.div_rpow hCpos.le hApos.le]
      have hterm1 : A * (C / A * v ^ 5) = C * v ^ 5 := by field_simp [hApos.ne']
      have hterm2 : g * (C ^ ((2 : ℝ) / 5) / A ^ ((2 : ℝ) / 5) * v ^ 2) = C * (zetaQ * v ^ 2) := by
        dsimp only [zetaQ]
        have hC2 : C ^ ((2 : ℝ) / 5) = C * C ^ (-(3 : ℝ) / 5) := by
          rw [← Real.rpow_one_add' hCpos.le (by norm_num)]
          congr 1; norm_num
        rw [hC2]
        ring
      rw [hterm1, hterm2, ← mul_add, hveq, mul_one]
    exact hfrom_z zStar hzpos hzeq
  · intro hzgt
    let zetaQ' : ℝ := A * C ^ ((3 : ℝ) / 2) / g ^ ((5 : ℝ) / 2)
    have hz0 : 0 ≤ zetaQ' := by positivity
    have hzprod : zetaQ ^ ((5 : ℝ) / 2) * zetaQ' = 1 := by
      dsimp only [zetaQ, zetaQ']
      have hgC_nn : 0 ≤ g * C ^ (-(3 : ℝ) / 5) := by positivity
      have hA_nn : 0 ≤ A ^ ((2 : ℝ) / 5) := by positivity
      rw [Real.div_rpow hgC_nn hA_nn, Real.mul_rpow hg.le (Real.rpow_nonneg hCpos.le _),
        ← Real.rpow_mul hCpos.le, ← Real.rpow_mul hApos.le]
      have e1 : -(3 : ℝ) / 5 * ((5 : ℝ) / 2) = -((3 : ℝ) / 2) := by norm_num
      have e2 : (2 : ℝ) / 5 * ((5 : ℝ) / 2) = 1 := by norm_num
      rw [e1, e2, Real.rpow_one, Real.rpow_neg hCpos.le]
      have h1 : g ^ ((5 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hg _).ne'
      have h2 : C ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hCpos _).ne'
      field_simp [hApos.ne', h1, h2]
    have hrad_pos : 0 < trinomRadius 5 2 := by
      unfold trinomRadius
      have h1 : (0 : ℝ) < |(2 : ℝ) / 5 - 1| := by norm_num
      exact div_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos (by norm_num) _)
    have hrecip : (trinomRadius 5 2) ^ ((5 : ℝ) / 2) * trinomRadius 2 5 = 1 := by
      simpa using trinomRadius_recip (p := 5) (q := 2) (by omega) (by omega) (by omega)
    have hzlt' : zetaQ' < trinomRadius 2 5 := by
      have hpow_lt : (trinomRadius 5 2) ^ ((5 : ℝ) / 2) < zetaQ ^ ((5 : ℝ) / 2) :=
        Real.rpow_lt_rpow hrad_pos.le hzgt (by norm_num)
      have hrpow_pos : 0 < (trinomRadius 5 2) ^ ((5 : ℝ) / 2) :=
        Real.rpow_pos_of_pos hrad_pos _
      have heq1 : zetaQ' = (zetaQ ^ ((5 : ℝ) / 2))⁻¹ := eq_inv_of_mul_eq_one_right hzprod
      have heq2 : trinomRadius 2 5 = ((trinomRadius 5 2) ^ ((5 : ℝ) / 2))⁻¹ :=
        eq_inv_of_mul_eq_one_right hrecip
      rw [heq1, heq2]
      exact inv_strictAnti₀ hrpow_pos hpow_lt
    rcases trinom_general 2 5 zetaQ' (by omega) (by omega) (by omega) hz0 hzlt' with
      ⟨v, hvpos, _, hveq, hvsum⟩
    refine ⟨v, hvsum, ?_⟩
    let zStar : ℝ := (C / g) ^ ((1 : ℝ) / 2) * v
    have hzpos : 0 < zStar := mul_pos (Real.rpow_pos_of_pos (div_pos hCpos hg) _) hvpos
    have hzeq : A * zStar ^ 5 + g * zStar ^ 2 = C := by
      dsimp only [zStar]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((C / g) ^ ((1 : ℝ) / 2)) 5,
        ← Real.rpow_natCast ((C / g) ^ ((1 : ℝ) / 2)) 2,
        ← Real.rpow_mul (div_pos hCpos hg).le, ← Real.rpow_mul (div_pos hCpos hg).le]
      have he5 : (1 : ℝ) / 2 * (5 : ℕ) = (5 : ℝ) / 2 := by norm_num
      have he2 : (1 : ℝ) / 2 * (2 : ℕ) = 1 := by norm_num
      rw [he5, he2, Real.rpow_one, Real.div_rpow hCpos.le hg.le]
      have hterm1 : g * (C / g * v ^ 2) = C * v ^ 2 := by field_simp [hg.ne']
      have hterm2 : A * (C ^ ((5 : ℝ) / 2) / g ^ ((5 : ℝ) / 2) * v ^ 5) = C * (zetaQ' * v ^ 5) := by
        dsimp only [zetaQ']
        have hC5 : C ^ ((5 : ℝ) / 2) = C * C ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_one_add' hCpos.le (by norm_num)]
          congr 1; norm_num
        rw [hC5]
        ring
      rw [hterm1, hterm2, add_comm, ← mul_add, hveq, mul_one]
    exact hfrom_z zStar hzpos hzeq

/-! ## Section 4: Globally convergent explicit binomial-integral series -/

private lemma central_binom_step (n : ℕ) :
    (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) = 2 * (2 * n + 1) * Nat.choose (2 * n) n := by
  have h1 : Nat.choose (2 * (n + 1)) (n + 1) * ((n + 1).factorial * (n + 1).factorial) =
      (2 * (n + 1)).factorial := by
    have hsub : 2 * (n + 1) - (n + 1) = n + 1 := by omega
    have := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 2 * (n + 1) by omega)
    rw [hsub, mul_assoc] at this
    exact this
  have h2 : Nat.choose (2 * n) n * (n.factorial * n.factorial) = (2 * n).factorial := by
    have hsub : 2 * n - n = n := by omega
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [hsub, mul_assoc] at this
    exact this
  have hfac : (2 * (n + 1)).factorial = 2 * (n + 1) * (2 * n + 1) * (2 * n).factorial := by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hpos : 0 < (n + 1) * (n.factorial * n.factorial) := by
    have : 0 < n.factorial := Nat.factorial_pos n
    positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) * ((n + 1) * (n.factorial * n.factorial))
      = Nat.choose (2 * (n + 1)) (n + 1) * (((n + 1) * n.factorial) * ((n + 1) * n.factorial)) := by
          ring
    _ = Nat.choose (2 * (n + 1)) (n + 1) * ((n + 1).factorial * (n + 1).factorial) := by
          rw [Nat.factorial_succ]
    _ = (2 * (n + 1)).factorial := h1
    _ = 2 * (n + 1) * (2 * n + 1) * (2 * n).factorial := hfac
    _ = 2 * (n + 1) * (2 * n + 1) * (Nat.choose (2 * n) n * (n.factorial * n.factorial)) := by
          rw [h2]
    _ = 2 * (2 * n + 1) * Nat.choose (2 * n) n * ((n + 1) * (n.factorial * n.factorial)) := by
          ring

private lemma ring_choose_half (n : ℕ) :
    Ring.choose ((1 / 2 : ℝ) + (n : ℝ) - 1) n = (Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    have hrec := Ring.choose_add_smul_choose ((1 / 2 : ℝ) + (m : ℝ) - 1) m 1
    simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.cast_one] at hrec
    have heq1 : (1 / 2 : ℝ) + (m : ℝ) - 1 + 1 = (1 / 2 : ℝ) + ((m + 1 : ℕ) : ℝ) - 1 := by
      push_cast; ring
    have heq2 : (1 / 2 : ℝ) + (m : ℝ) - 1 + 1 = (1 / 2 : ℝ) + (m : ℝ) := by ring
    rw [heq1] at hrec
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hstep_R :
        ((m + 1 : ℕ) : ℝ) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
        2 * (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by
      exact_mod_cast central_binom_step m
    apply mul_left_cancel₀ hm1
    calc ((m + 1 : ℕ) : ℝ) * Ring.choose ((1 / 2 : ℝ) + ((m + 1 : ℕ) : ℝ) - 1) (m + 1)
        = ((1 / 2 : ℝ) + ((m + 1 : ℕ) : ℝ) - 1) * Ring.choose ((1 / 2 : ℝ) + (m : ℝ) - 1) m := hrec
      _ = ((1 / 2 : ℝ) + (m : ℝ)) * ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) := by
            rw [← heq1, heq2, ih]
      _ = (2 * (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ)) / (4 : ℝ) ^ (m + 1) := by
            rw [pow_succ]; ring
      _ = (((m + 1 : ℕ) : ℝ) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ)) / (4 : ℝ) ^ (m + 1) := by
            rw [hstep_R]
      _ = ((m + 1 : ℕ) : ℝ) * ((Nat.choose (2 * (m + 1)) (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1)) := by
            ring

private lemma hasSum_centralBinom_inv_sqrt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun j : ℕ => ((Nat.choose (2 * j) j : ℝ) / (4 : ℝ) ^ j) * t ^ j)
      (1 / (1 - t) ^ ((1 : ℝ) / 2)) := by
  have hps := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero ((1 : ℝ) / 2)
  have hball : t ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.enorm_eq_ofReal ht0]
    exact ENNReal.ofReal_lt_one.mpr ht1
  have hs := hps.hasSum hball
  simp only [zero_add] at hs
  refine hs.congr_fun (fun j => ?_)
  rw [FormalMultilinearSeries.ofScalars_apply_eq, ring_choose_half, smul_eq_mul, mul_comm]

private lemma hasSum_sign_pos {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    HasSum (fun j : ℕ => ((Nat.choose (2 * j) j : ℝ) / (4 : ℝ) ^ j) * (y * (1 - y ^ 2) ^ j)) 1 := by
  have ht0 : 0 ≤ 1 - y ^ 2 := by nlinarith
  have ht1 : 1 - y ^ 2 < 1 := by nlinarith
  have hs := (hasSum_centralBinom_inv_sqrt ht0 ht1).mul_left y
  have hval : y * (1 / (1 - (1 - y ^ 2)) ^ ((1 : ℝ) / 2)) = 1 := by
    have hsub : 1 - (1 - y ^ 2) = y ^ 2 := by ring
    rw [hsub, ← Real.rpow_natCast y 2, ← Real.rpow_mul hy0.le]
    have he : ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 := by norm_num
    rw [he, Real.rpow_one]
    field_simp [hy0.ne']
  rw [hval] at hs
  refine hs.congr_fun (fun j => ?_)
  ring

private lemma hasSum_sign_neg {y : ℝ} (hy0 : -1 < y) (hy1 : y < 0) :
    HasSum (fun j : ℕ => ((Nat.choose (2 * j) j : ℝ) / (4 : ℝ) ^ j) * (y * (1 - y ^ 2) ^ j)) (-1) := by
  have hs := (hasSum_sign_pos (y := -y) (by linarith) (by linarith)).neg
  refine hs.congr_fun (fun j => ?_)
  ring

private lemma clause4 :
    ∀ a d g c k : ℝ, 0 < a → 0 < d → 0 ≤ g → 0 < c → 0 < k → d < a * c * k →
      ∃ xStar : ℝ, 0 < xStar ∧ S_mo_467688_c2.residual a d g c k xStar = 0 ∧
        (∀ y > 0, score a d g c k y ≤ score a d g c k xStar) ∧
        let uStar : ℝ := (1 + c * xStar)⁻¹
        HasSum
          (fun j : ℕ =>
            ((Nat.choose (2 * j) j : ℝ) / (4 : ℝ) ^ j) *
              ∫ u in (0 : ℝ)..1,
                globalSignArg a d g c k u * (1 - (globalSignArg a d g c k u) ^ 2) ^ j)
          (2 * uStar - 1) := by
  intro a d g c k ha hd hg hc hk hlt
  rcases existsUnique_residual_eq_zero ha hd hg hc hk hlt with ⟨xStar, ⟨hxpos, hres⟩, _⟩
  refine ⟨xStar, hxpos, hres, max_of_residual_eq_zero ha hd hg hc hk hxpos hres, ?_⟩
  dsimp only
  let uStar : ℝ := (1 + c * xStar)⁻¹
  let R : ℝ := Real.sqrt (a * d * c * k)
  let y : ℝ → ℝ := globalSignArg a d g c k
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hRsq : R ^ 2 = a * d * c * k := Real.sq_sqrt (by positivity)
  have hd_lt_R : d < R := by
    have : d ^ 2 < R ^ 2 := by rw [hRsq]; nlinarith
    nlinarith [sq_nonneg (R - d)]
  have hden_pos : 0 < g + R := by linarith
  have h1cx_gt : 1 < 1 + c * xStar := by nlinarith
  have h1cx_pos : 0 < 1 + c * xStar := by linarith
  have huStar_pos : 0 < uStar := inv_pos.mpr h1cx_pos
  have huStar_lt : uStar < 1 := inv_lt_one_of_one_lt₀ h1cx_gt
  have hy_cont : Continuous y := by
    unfold y globalSignArg
    have h1 : Continuous (fun u : ℝ => u ^ k) := continuous_id.rpow_const (fun _ => Or.inr hk.le)
    have h2 : Continuous (fun u : ℝ => u ^ ((k + 1) / 2)) :=
      continuous_id.rpow_const (fun _ => Or.inr (by linarith))
    exact (continuous_const.sub ((continuous_const.mul h1).add (continuous_const.mul h2))).div_const _
  have hy_anti : StrictAntiOn y (Ici 0) := by
    intro u1 hu1 u2 hu2 hlt12
    unfold y globalSignArg
    apply div_lt_div_of_pos_right _ hden_pos
    have hp1 : u1 ^ k ≤ u2 ^ k := Real.rpow_le_rpow hu1 hlt12.le hk.le
    have hp2 : u1 ^ ((k + 1) / 2) < u2 ^ ((k + 1) / 2) :=
      Real.rpow_lt_rpow hu1 hlt12 (by linarith)
    have hg1 : g * u1 ^ k ≤ g * u2 ^ k := mul_le_mul_of_nonneg_left hp1 hg
    have hR1 : R * u1 ^ ((k + 1) / 2) < R * u2 ^ ((k + 1) / 2) :=
      mul_lt_mul_of_pos_left hp2 hRpos
    change (d + g) - (g * u2 ^ k + R * u2 ^ ((k + 1) / 2)) <
      (d + g) - (g * u1 ^ k + R * u1 ^ ((k + 1) / 2))
    linarith
  have hy0_lt : y 0 < 1 := by
    unfold y globalSignArg
    rw [Real.zero_rpow hk.ne', Real.zero_rpow (by linarith : (k + 1) / 2 ≠ 0)]
    simp only [mul_zero, add_zero, sub_zero]
    exact (div_lt_one hden_pos).mpr (by linarith)
  have hy1_gt : -1 < y 1 := by
    unfold y globalSignArg
    rw [Real.one_rpow, Real.one_rpow]
    simp only [mul_one]
    rw [lt_div_iff₀ hden_pos]
    dsimp only [R]
    linarith
  have hy_uStar : y uStar = 0 := by
    unfold y globalSignArg
    have hres' := hres
    unfold S_mo_467688_c2.residual gain at hres'
    have hu_k : (1 + c * xStar) ^ (-k) = uStar ^ k := by
      dsimp only [uStar]
      rw [Real.inv_rpow h1cx_pos.le, Real.rpow_neg h1cx_pos.le]
    have hu_k1 : (1 + c * xStar) ^ (-k - 1) = (uStar ^ ((k + 1) / 2)) ^ 2 := by
      dsimp only [uStar]
      rw [← Real.rpow_natCast ((1 + c * xStar)⁻¹ ^ ((k + 1) / 2)) 2,
        ← Real.rpow_mul (inv_nonneg.mpr h1cx_pos.le)]
      have he : (k + 1) / 2 * ((2 : ℕ) : ℝ) = k + 1 := by norm_num
      rw [he, Real.inv_rpow h1cx_pos.le, ← Real.rpow_neg h1cx_pos.le]
      congr 1; ring
    rw [hu_k, hu_k1] at hres'
    have hsq_eq : ((d + g) - g * uStar ^ k) ^ 2 = (R * uStar ^ ((k + 1) / 2)) ^ 2 := by
      have : (d + g * (1 - uStar ^ k)) ^ 2 = a * d * c * k * (uStar ^ ((k + 1) / 2)) ^ 2 := by linarith
      rw [← hRsq] at this
      calc ((d + g) - g * uStar ^ k) ^ 2 = (d + g * (1 - uStar ^ k)) ^ 2 := by ring
        _ = R ^ 2 * (uStar ^ ((k + 1) / 2)) ^ 2 := this
        _ = (R * uStar ^ ((k + 1) / 2)) ^ 2 := by ring
    have hlhs_pos : 0 < (d + g) - g * uStar ^ k := by
      have : uStar ^ k ≤ 1 := by
        calc uStar ^ k ≤ (1 : ℝ) ^ k := Real.rpow_le_rpow huStar_pos.le huStar_lt.le hk.le
          _ = 1 := Real.one_rpow k
      nlinarith
    have hrhs_pos : 0 < R * uStar ^ ((k + 1) / 2) :=
      mul_pos hRpos (Real.rpow_pos_of_pos huStar_pos _)
    have hlin : (d + g) - g * uStar ^ k = R * uStar ^ ((k + 1) / 2) := by
      nlinarith [sq_nonneg (((d + g) - g * uStar ^ k) - R * uStar ^ ((k + 1) / 2))]
    change ((d + g) - (g * uStar ^ k + R * uStar ^ ((k + 1) / 2))) / (g + R) = 0
    rw [show (d + g) - (g * uStar ^ k + R * uStar ^ ((k + 1) / 2)) = 0 by linarith, zero_div]
  let F : ℕ → ℝ → ℝ := fun j u =>
    ((Nat.choose (2 * j) j : ℝ) / (4 : ℝ) ^ j) * (y u * (1 - (y u) ^ 2) ^ j)
  let B : ℕ → ℝ → ℝ := fun j u =>
    ((Nat.choose (2 * j) j : ℝ) / (4 : ℝ) ^ j) * (|y u| * (1 - (y u) ^ 2) ^ j)
  let f : ℝ → ℝ := fun u => if u < uStar then 1 else -1
  have hae_ne : ∀ᵐ u ∂MeasureTheory.volume, u ≠ uStar := by
    rw [MeasureTheory.ae_iff]
    simp only [not_not]
    exact Real.volume_singleton
  have hy_bounds : ∀ u ∈ Set.uIoc (0 : ℝ) 1, -1 < y u ∧ y u < 1 := by
    intro u hu
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hu0 : 0 ≤ u := hu.1.le
    have hlt0 : y u < y 0 := hy_anti (Set.mem_Ici.mpr le_rfl) hu0 hu.1
    have hle1 : y 1 ≤ y u := by
      rcases eq_or_lt_of_le hu.2 with rfl | hlt1
      · exact le_rfl
      · exact (hy_anti hu0 (by norm_num) hlt1).le
    exact ⟨lt_of_lt_of_le hy1_gt hle1, hlt0.trans hy0_lt⟩
  have hB_hasSum : ∀ u ∈ Set.uIoc (0 : ℝ) 1, u ≠ uStar → HasSum (fun j => B j u) 1 := by
    intro u hu hne
    have hbd := hy_bounds u hu
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hyne : y u ≠ 0 := by
      intro h0
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · have := hy_anti hu.1.le huStar_pos.le hlt'
        linarith
      · have := hy_anti huStar_pos.le hu.1.le hgt'
        linarith
    have habs0 : 0 < |y u| := abs_pos.mpr hyne
    have habs1 : |y u| < 1 := abs_lt.mpr hbd
    have hs := hasSum_sign_pos habs0 habs1
    refine hs.congr_fun (fun j => ?_)
    dsimp only [B]
    rw [sq_abs]
  have hdom : HasSum (fun j : ℕ => ∫ u in (0 : ℝ)..1, F j u) (∫ u in (0 : ℝ)..1, f u) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence B ?_ ?_ ?_ ?_ ?_
    · intro j
      have hcont : Continuous (F j) :=
        continuous_const.mul (hy_cont.mul ((continuous_const.sub (hy_cont.pow 2)).pow j))
      exact hcont.aestronglyMeasurable
    · intro j
      refine Filter.Eventually.of_forall (fun u hu => ?_)
      have hbd := hy_bounds u hu
      have hsq : 0 ≤ 1 - (y u) ^ 2 := by nlinarith [hbd.1, hbd.2]
      dsimp only [F, B]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.choose (2 * j) j : ℝ) / (4 : ℝ) ^ j),
        abs_pow, abs_of_nonneg hsq]
    · filter_upwards [hae_ne] with u hne hu
      exact (hB_hasSum u hu hne).summable
    · have h1int : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 1 :=
        intervalIntegrable_const
      refine h1int.congr_ae ?_
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hae_ne] with u hne hu
      exact (hB_hasSum u hu hne).tsum_eq.symm
    · filter_upwards [hae_ne] with u hne hu
      have hbd := hy_bounds u hu
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      dsimp only [f]
      split_ifs with hlt'
      · have hypos : 0 < y u := by
          have := hy_anti hu.1.le huStar_pos.le hlt'
          linarith
        exact hasSum_sign_pos hypos hbd.2
      · have hgt' : uStar < u := lt_of_le_of_ne (not_lt.mp hlt') hne.symm
        have hyneg : y u < 0 := by
          have := hy_anti huStar_pos.le hu.1.le hgt'
          linarith
        exact hasSum_sign_neg hbd.1 hyneg
  have hf_int1 : IntervalIntegrable f MeasureTheory.volume 0 uStar := by
    have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 uStar :=
      intervalIntegrable_const
    refine h1.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae_ne] with u hne hu
    rw [Set.uIoc_of_le huStar_pos.le] at hu
    have hlt' : u < uStar := lt_of_le_of_ne hu.2 hne
    simp [f, hlt']
  have hf_int2 : IntervalIntegrable f MeasureTheory.volume uStar 1 := by
    have h1 : IntervalIntegrable (fun _ : ℝ => (-1 : ℝ)) MeasureTheory.volume uStar 1 :=
      intervalIntegrable_const
    refine h1.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with u hu
    rw [Set.uIoc_of_le huStar_lt.le] at hu
    have hnot : ¬ u < uStar := not_lt.mpr hu.1.le
    simp [f, hnot]
  have hf_eq : ∫ u in (0 : ℝ)..1, f u = 2 * uStar - 1 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hf_int1 hf_int2]
    have hleft : ∫ u in (0 : ℝ)..uStar, f u = uStar := by
      have hcongr : ∫ u in (0 : ℝ)..uStar, f u = ∫ _u in (0 : ℝ)..uStar, (1 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hae_ne] with u hne hu
        rw [Set.uIoc_of_le huStar_pos.le] at hu
        have hlt' : u < uStar := lt_of_le_of_ne hu.2 hne
        simp [f, hlt']
      rw [hcongr, intervalIntegral.integral_const]
      simp
    have hright : ∫ u in uStar..1, f u = -(1 - uStar) := by
      have hcongr : ∫ u in uStar..1, f u = ∫ _u in uStar..1, (-1 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with u hu
        rw [Set.uIoc_of_le huStar_lt.le] at hu
        have hnot : ¬ u < uStar := not_lt.mpr hu.1.le
        simp [f, hnot]
      rw [hcongr, intervalIntegral.integral_const]
      simp
    rw [hleft, hright]
    ring
  rw [hf_eq] at hdom
  refine hdom.congr_fun (fun j => ?_)
  dsimp only [F]
  rw [intervalIntegral.integral_const_mul]

/-! ## Section 5: Globally quadratically convergent explicit Newton iteration -/

private lemma clause5 :
    ∀ a d g c k : ℝ, 0 < a → 0 < d → 0 ≤ g → 0 < c → 0 < k → d < a * c * k →
      let m : ℝ := min (k / 2) ((k + 1) / 4)
      ∃ xStar C : ℝ, 0 < xStar ∧ 0 < C ∧ S_mo_467688_c2.residual a d g c k xStar = 0 ∧
        (∀ y > 0, score a d g c k y ≤ score a d g c k xStar) ∧
        let wStar : ℝ := (1 + c * xStar) ^ (-m)
        (∀ n : ℕ, wStar ≤ newtonSeq a d g c k (n + 1) ∧
          newtonSeq a d g c k (n + 1) ≤ newtonSeq a d g c k n ∧
          newtonSeq a d g c k (n + 1) - wStar ≤ C * (newtonSeq a d g c k n - wStar) ^ 2) ∧
        Tendsto (fun n : ℕ => ((newtonSeq a d g c k n) ^ (-1 / m) - 1) / c)
          atTop (nhds xStar) := by
  intro a d g c k ha hd hg hc hk hlt
  dsimp only
  let m : ℝ := min (k / 2) ((k + 1) / 4)
  have hm_pos : 0 < m := lt_min (by linarith) (by linarith)
  let α : ℝ := k / m
  let β : ℝ := (k + 1) / (2 * m)
  have hα_ge2 : 2 ≤ α := by
    dsimp only [α]
    rw [le_div_iff₀ hm_pos]
    have : m ≤ k / 2 := min_le_left _ _
    linarith
  have hβ_ge2 : 2 ≤ β := by
    dsimp only [β]
    rw [le_div_iff₀ (by linarith : 0 < 2 * m)]
    have : m ≤ (k + 1) / 4 := min_le_right _ _
    linarith
  let R : ℝ := Real.sqrt (a * d * c * k)
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hRsq : R ^ 2 = a * d * c * k := Real.sq_sqrt (by positivity)
  let F : ℝ → ℝ := convexResidual a d g c k
  let F' : ℝ → ℝ := convexResidualDeriv a d g c k
  let F'' : ℝ → ℝ := fun w =>
    R * β * (β - 1) * w ^ (β - 2) + g * α * (α - 1) * w ^ (α - 2)
  have hF_deriv : ∀ w : ℝ, 0 < w → HasDerivAt F (F' w) w := by
    intro w hw
    unfold F F' convexResidual convexResidualDeriv
    change HasDerivAt (fun x => R * x ^ β + g * x ^ α - (d + g))
      (R * β * w ^ (β - 1) + g * α * w ^ (α - 1)) w
    have h1 : HasDerivAt (fun x : ℝ => R * x ^ β) (R * (β * w ^ (β - 1))) w :=
      (Real.hasDerivAt_rpow_const (Or.inl hw.ne')).const_mul R
    have h2 : HasDerivAt (fun x : ℝ => g * x ^ α) (g * (α * w ^ (α - 1))) w :=
      (Real.hasDerivAt_rpow_const (Or.inl hw.ne')).const_mul g
    exact ((h1.add h2).sub_const (d + g)).congr_deriv (by ring)
  have hF'_deriv : ∀ w : ℝ, 0 < w → HasDerivAt F' (F'' w) w := by
    intro w hw
    unfold F' F'' convexResidualDeriv
    change HasDerivAt (fun x => R * β * x ^ (β - 1) + g * α * x ^ (α - 1))
      (R * β * (β - 1) * w ^ (β - 2) + g * α * (α - 1) * w ^ (α - 2)) w
    have h1 : HasDerivAt (fun x : ℝ => R * β * x ^ (β - 1))
        (R * β * ((β - 1) * w ^ (β - 1 - 1))) w :=
      (Real.hasDerivAt_rpow_const (Or.inl hw.ne')).const_mul (R * β)
    have h2 : HasDerivAt (fun x : ℝ => g * α * x ^ (α - 1))
        (g * α * ((α - 1) * w ^ (α - 1 - 1))) w :=
      (Real.hasDerivAt_rpow_const (Or.inl hw.ne')).const_mul (g * α)
    refine (h1.add h2).congr_deriv ?_
    have e1 : β - 1 - 1 = β - 2 := by ring
    have e2 : α - 1 - 1 = α - 2 := by ring
    rw [e1, e2]
    ring
  have hF'_pos : ∀ w : ℝ, 0 < w → 0 < F' w := by
    intro w hw
    unfold F' convexResidualDeriv
    change 0 < R * β * w ^ (β - 1) + g * α * w ^ (α - 1)
    have h1 : 0 < R * β * w ^ (β - 1) := by
      have : 0 < w ^ (β - 1) := Real.rpow_pos_of_pos hw _
      positivity
    have h2 : 0 ≤ g * α * w ^ (α - 1) := by
      have : 0 ≤ w ^ (α - 1) := Real.rpow_nonneg hw.le _
      positivity
    linarith
  have hF''_nonneg : ∀ w : ℝ, 0 < w → 0 ≤ F'' w := by
    intro w hw
    dsimp only [F'']
    have h1 : 0 ≤ R * β * (β - 1) * w ^ (β - 2) := by
      have : 0 ≤ w ^ (β - 2) := Real.rpow_nonneg hw.le _
      have : 0 ≤ β - 1 := by linarith
      positivity
    have h2 : 0 ≤ g * α * (α - 1) * w ^ (α - 2) := by
      have : 0 ≤ w ^ (α - 2) := Real.rpow_nonneg hw.le _
      have : 0 ≤ α - 1 := by linarith
      positivity
    linarith
  have hF''_mono : ∀ w1 w2 : ℝ, 0 < w1 → w1 ≤ w2 → F'' w1 ≤ F'' w2 := by
    intro w1 w2 hw1 hle
    dsimp only [F'']
    have h1 : w1 ^ (β - 2) ≤ w2 ^ (β - 2) := Real.rpow_le_rpow hw1.le hle (by linarith)
    have h2 : w1 ^ (α - 2) ≤ w2 ^ (α - 2) := Real.rpow_le_rpow hw1.le hle (by linarith)
    have hc1 : 0 ≤ R * β * (β - 1) := by
      have : 0 ≤ β - 1 := by linarith
      positivity
    have hc2 : 0 ≤ g * α * (α - 1) := by
      have : 0 ≤ α - 1 := by linarith
      positivity
    have ha1 := mul_le_mul_of_nonneg_left h1 hc1
    have ha2 := mul_le_mul_of_nonneg_left h2 hc2
    linarith
  have hF'_mono : ∀ w1 w2 : ℝ, 0 < w1 → w1 ≤ w2 → F' w1 ≤ F' w2 := by
    intro w1 w2 hw1 hle
    unfold F' convexResidualDeriv
    change R * β * w1 ^ (β - 1) + g * α * w1 ^ (α - 1) ≤
      R * β * w2 ^ (β - 1) + g * α * w2 ^ (α - 1)
    have h1 : w1 ^ (β - 1) ≤ w2 ^ (β - 1) := Real.rpow_le_rpow hw1.le hle (by linarith)
    have h2 : w1 ^ (α - 1) ≤ w2 ^ (α - 1) := Real.rpow_le_rpow hw1.le hle (by linarith)
    have ha1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ R * β)
    have ha2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ g * α)
    linarith
  have hF_smono : StrictMonoOn F (Ioi 0) := by
    intro w1 hw1 w2 hw2 hlt12
    unfold F convexResidual
    change R * w1 ^ β + g * w1 ^ α - (d + g) < R * w2 ^ β + g * w2 ^ α - (d + g)
    have h1 : w1 ^ β < w2 ^ β := Real.rpow_lt_rpow (le_of_lt hw1) hlt12 (by linarith)
    have h2 : w1 ^ α ≤ w2 ^ α := Real.rpow_le_rpow (le_of_lt hw1) hlt12.le (by linarith)
    have ha1 := mul_lt_mul_of_pos_left h1 hRpos
    have ha2 := mul_le_mul_of_nonneg_left h2 hg
    linarith
  rcases existsUnique_residual_eq_zero ha hd hg hc hk hlt with ⟨xStar, ⟨hxpos, hres⟩, _⟩
  let wStar : ℝ := (1 + c * xStar) ^ (-m)
  have h1cx_gt : 1 < 1 + c * xStar := by nlinarith
  have h1cx_pos : 0 < 1 + c * xStar := by linarith
  have hwStar_pos : 0 < wStar := Real.rpow_pos_of_pos h1cx_pos (-m)
  have hwStar_lt : wStar < 1 := by
    dsimp only [wStar]
    calc (1 + c * xStar) ^ (-m) < (1 : ℝ) ^ (-m) :=
          Real.rpow_lt_rpow_of_neg (by norm_num) h1cx_gt (by linarith)
      _ = 1 := Real.one_rpow (-m)
  have hF_wStar : F wStar = 0 := by
    unfold F convexResidual
    change R * wStar ^ β + g * wStar ^ α - (d + g) = 0
    have hwb : wStar ^ β = (1 + c * xStar) ^ (-((k + 1) / 2)) := by
      dsimp only [wStar, β]
      rw [← Real.rpow_mul h1cx_pos.le]
      congr 1
      field_simp [hm_pos.ne']
    have hwa : wStar ^ α = (1 + c * xStar) ^ (-k) := by
      dsimp only [wStar, α]
      rw [← Real.rpow_mul h1cx_pos.le]
      congr 1
      field_simp [hm_pos.ne']
    rw [hwb, hwa]
    have hres' := hres
    unfold S_mo_467688_c2.residual gain at hres'
    have hsq_eq : ((d + g) - g * (1 + c * xStar) ^ (-k)) ^ 2 =
        (R * (1 + c * xStar) ^ (-((k + 1) / 2))) ^ 2 := by
      have hp2 : ((1 + c * xStar) ^ (-((k + 1) / 2))) ^ 2 = (1 + c * xStar) ^ (-k - 1) := by
        rw [← Real.rpow_natCast ((1 + c * xStar) ^ (-((k + 1) / 2))) 2,
          ← Real.rpow_mul h1cx_pos.le]
        congr 1; norm_num; ring
      calc ((d + g) - g * (1 + c * xStar) ^ (-k)) ^ 2
          = (d + g * (1 - (1 + c * xStar) ^ (-k))) ^ 2 := by ring
        _ = a * d * c * k * (1 + c * xStar) ^ (-k - 1) := by linarith
        _ = R ^ 2 * ((1 + c * xStar) ^ (-((k + 1) / 2))) ^ 2 := by rw [hRsq, hp2]
        _ = (R * (1 + c * xStar) ^ (-((k + 1) / 2))) ^ 2 := by ring
    have hlhs_pos : 0 < (d + g) - g * (1 + c * xStar) ^ (-k) := by
      have : (1 + c * xStar) ^ (-k) ≤ 1 := by
        calc (1 + c * xStar) ^ (-k) ≤ (1 : ℝ) ^ (-k) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) h1cx_gt.le (by linarith)
          _ = 1 := Real.one_rpow (-k)
      nlinarith
    have hrhs_pos : 0 < R * (1 + c * xStar) ^ (-((k + 1) / 2)) :=
      mul_pos hRpos (Real.rpow_pos_of_pos h1cx_pos _)
    nlinarith [sq_nonneg (((d + g) - g * (1 + c * xStar) ^ (-k)) -
      R * (1 + c * xStar) ^ (-((k + 1) / 2)))]
  let C : ℝ := F'' 1 / F' wStar
  have hF''1_pos : 0 < F'' 1 := by
    dsimp only [F'']
    rw [Real.one_rpow, Real.one_rpow, mul_one, mul_one]
    have h1 : 0 < R * β * (β - 1) := by
      have : 0 < β - 1 := by linarith
      positivity
    have h2 : 0 ≤ g * α * (α - 1) := by
      have : 0 ≤ α - 1 := by linarith
      positivity
    linarith
  have hC_pos : 0 < C := div_pos hF''1_pos (hF'_pos wStar hwStar_pos)
  have hstep : ∀ w : ℝ, wStar ≤ w → w ≤ 1 →
      let w' := w - F w / F' w
      wStar ≤ w' ∧ w' ≤ w ∧ w' - wStar ≤ C * (w - wStar) ^ 2 := by
    intro w hlo hhi
    dsimp only
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · rw [hF_wStar, zero_div, sub_zero, sub_self]
      exact ⟨le_rfl, le_rfl, by simp⟩
    · have hw_pos : 0 < w := hwStar_pos.trans hgt
      have hFw_pos : 0 < F w := by
        rw [← hF_wStar]
        exact hF_smono hwStar_pos hw_pos hgt
      have hF'w_pos : 0 < F' w := hF'_pos w hw_pos
      have hdec : w - F w / F' w ≤ w := by
        have : 0 ≤ F w / F' w := div_nonneg hFw_pos.le hF'w_pos.le
        linarith
      have hF_cont : ContinuousOn F (Icc wStar w) := fun x hx =>
        (hF_deriv x (lt_of_lt_of_le hwStar_pos hx.1)).continuousAt.continuousWithinAt
      have hF_d : ∀ x ∈ Ioo wStar w, HasDerivAt F (F' x) x := fun x hx =>
        hF_deriv x (hwStar_pos.trans hx.1)
      rcases exists_hasDerivAt_eq_slope F F' hgt hF_cont hF_d with ⟨ξ, hξ, hξ_eq⟩
      have hFw_eq : F w = F' ξ * (w - wStar) := by
        rw [hF_wStar, sub_zero] at hξ_eq
        have hne : w - wStar ≠ 0 := sub_ne_zero.mpr hgt.ne'
        exact ((eq_div_iff hne).mp hξ_eq).symm
      have hξ_pos : 0 < ξ := hwStar_pos.trans hξ.1
      have hF'ξ_le : F' ξ ≤ F' w := hF'_mono ξ w hξ_pos hξ.2.le
      have hge : wStar ≤ w - F w / F' w := by
        have hdiv_le : F w / F' w ≤ w - wStar := by
          rw [div_le_iff₀ hF'w_pos, hFw_eq]
          nlinarith
        linarith
      have hF'_cont : ContinuousOn F' (Icc ξ w) := fun x hx =>
        (hF'_deriv x (lt_of_lt_of_le hξ_pos hx.1)).continuousAt.continuousWithinAt
      have hF'_d : ∀ x ∈ Ioo ξ w, HasDerivAt F' (F'' x) x := fun x hx =>
        hF'_deriv x (hξ_pos.trans hx.1)
      rcases exists_hasDerivAt_eq_slope F' F'' hξ.2 hF'_cont hF'_d with ⟨η, hη, hη_eq⟩
      have hF'diff : F' w - F' ξ = F'' η * (w - ξ) := by
        have hne : w - ξ ≠ 0 := sub_ne_zero.mpr hξ.2.ne'
        exact ((eq_div_iff hne).mp hη_eq).symm
      have hη_pos : 0 < η := hξ_pos.trans hη.1
      have hη_le1 : η ≤ 1 := hη.2.le.trans hhi
      have hF''η_le : F'' η ≤ F'' 1 := hF''_mono η 1 hη_pos hη_le1
      have hF'w_ge : F' wStar ≤ F' w := hF'_mono wStar w hwStar_pos hgt.le
      have hquad : w - F w / F' w - wStar ≤ C * (w - wStar) ^ 2 := by
        have hrew : w - F w / F' w - wStar = ((F' w - F' ξ) / F' w) * (w - wStar) := by
          rw [hFw_eq]
          field_simp [hF'w_pos.ne']
          ring
        rw [hrew, hF'diff]
        have hnum_le : F'' η * (w - ξ) ≤ F'' 1 * (w - wStar) := by
          exact mul_le_mul hF''η_le (by linarith [hξ.1]) (by linarith [hξ.2]) hF''1_pos.le
        have hfrac_le : F'' η * (w - ξ) / F' w ≤ C * (w - wStar) := by
          dsimp only [C]
          calc F'' η * (w - ξ) / F' w
              ≤ F'' 1 * (w - wStar) / F' w := div_le_div_of_nonneg_right hnum_le hF'w_pos.le
            _ ≤ F'' 1 * (w - wStar) / F' wStar :=
                  div_le_div_of_nonneg_left (mul_nonneg hF''1_pos.le (by linarith))
                    (hF'_pos wStar hwStar_pos) hF'w_ge
            _ = F'' 1 / F' wStar * (w - wStar) := by ring
        calc F'' η * (w - ξ) / F' w * (w - wStar)
            ≤ C * (w - wStar) * (w - wStar) := mul_le_mul_of_nonneg_right hfrac_le (by linarith)
          _ = C * (w - wStar) ^ 2 := by ring
      exact ⟨hge, hdec, hquad⟩
  have hmem : ∀ n : ℕ, wStar ≤ newtonSeq a d g c k n ∧ newtonSeq a d g c k n ≤ 1 := by
    intro n
    induction n with
    | zero =>
      simp only [newtonSeq]
      exact ⟨hwStar_lt.le, le_rfl⟩
    | succ n ih =>
      simp only [newtonSeq]
      have hs := hstep (newtonSeq a d g c k n) ih.1 ih.2
      exact ⟨hs.1, hs.2.1.trans ih.2⟩
  have hstep_all : ∀ n : ℕ, wStar ≤ newtonSeq a d g c k (n + 1) ∧
      newtonSeq a d g c k (n + 1) ≤ newtonSeq a d g c k n ∧
      newtonSeq a d g c k (n + 1) - wStar ≤ C * (newtonSeq a d g c k n - wStar) ^ 2 := by
    intro n
    simp only [newtonSeq]
    exact hstep (newtonSeq a d g c k n) (hmem n).1 (hmem n).2
  have hanti : Antitone (newtonSeq a d g c k) :=
    antitone_nat_of_succ_le (fun n => (hstep_all n).2.1)
  have hbdd : BddBelow (range (newtonSeq a d g c k)) :=
    ⟨wStar, by rintro _ ⟨n, rfl⟩; exact (hmem n).1⟩
  let L : ℝ := ⨅ n, newtonSeq a d g c k n
  have hL_lim : Tendsto (newtonSeq a d g c k) atTop (nhds L) :=
    tendsto_atTop_ciInf hanti hbdd
  have hL_ge : wStar ≤ L := le_ciInf (fun n => (hmem n).1)
  have hL_pos : 0 < L := lt_of_lt_of_le hwStar_pos hL_ge
  have hL_lim_succ : Tendsto (fun n => newtonSeq a d g c k (n + 1)) atTop (nhds L) :=
    (tendsto_add_atTop_iff_nat 1).mpr hL_lim
  have hL_lim_rhs : Tendsto (fun n => newtonSeq a d g c k (n + 1)) atTop
      (nhds (L - F L / F' L)) := by
    have hF_c : ContinuousAt F L := (hF_deriv L hL_pos).continuousAt
    have hF'_c : ContinuousAt F' L := (hF'_deriv L hL_pos).continuousAt
    have hF'L_ne : F' L ≠ 0 := (hF'_pos L hL_pos).ne'
    have hlim : Tendsto (fun n => newtonSeq a d g c k n -
        F (newtonSeq a d g c k n) / F' (newtonSeq a d g c k n)) atTop (nhds (L - F L / F' L)) :=
      hL_lim.sub ((hF_c.tendsto.comp hL_lim).div (hF'_c.tendsto.comp hL_lim) hF'L_ne)
    exact hlim
  have hL_fixed : L = L - F L / F' L := tendsto_nhds_unique hL_lim_succ hL_lim_rhs
  have hFL_zero : F L = 0 := by
    have hdiv0 : F L / F' L = 0 := by linarith
    exact (div_eq_zero_iff.mp hdiv0).resolve_right (hF'_pos L hL_pos).ne'
  have hL_eq : L = wStar := by
    rcases eq_or_lt_of_le hL_ge with h | hgt
    · exact h.symm
    · have := hF_smono hwStar_pos hL_pos hgt
      linarith
  have hw_lim : Tendsto (newtonSeq a d g c k) atTop (nhds wStar) := by
    rwa [hL_eq] at hL_lim
  have hmap_cont : ContinuousAt (fun w : ℝ => (w ^ (-1 / m) - 1) / c) wStar :=
    ((continuousAt_id.rpow_const (Or.inl hwStar_pos.ne')).sub continuousAt_const).div_const c
  have hmap_val : (wStar ^ (-1 / m) - 1) / c = xStar := by
    dsimp only [wStar]
    rw [← Real.rpow_mul h1cx_pos.le]
    have he : -m * (-1 / m) = 1 := by field_simp [hm_pos.ne']
    rw [he, Real.rpow_one]
    field_simp [hc.ne']
    ring
  have hx_lim : Tendsto (fun n : ℕ => ((newtonSeq a d g c k n) ^ (-1 / m) - 1) / c)
      atTop (nhds xStar) := by
    rw [← hmap_val]
    exact hmap_cont.tendsto.comp hw_lim
  exact ⟨xStar, C, hxpos, hC_pos, hres, max_of_residual_eq_zero ha hd hg hc hk hxpos hres,
    hstep_all, hx_lim⟩

end OMA.Mo467688C2

theorem OMA.solution : type_of% @OMA.S_mo_467688_c2.main :=
  ⟨OMA.Mo467688C2.clause1, OMA.Mo467688C2.clause2,
    ⟨OMA.Mo467688C2.trinom_general, OMA.Mo467688C2.clause3_k4, OMA.Mo467688C2.clause3_kQuarter⟩,
    OMA.Mo467688C2.clause4, OMA.Mo467688C2.clause5⟩

