import OMAStatements.S_mo_125867

-- Problem: Concavity of a ratio of Kullback-Leibler divergences
-- Upstream: formal-conjectures statements/mo-125867.lean:0 (declaration OMA.S_mo_125867.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter Set
open scoped Topology

namespace OMA.Mo125867

open OMA.S_mo_125867 (D ratio)

private lemma hasDerivAt_D {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun y => D y p)
      (Real.log (x / p) - Real.log ((1 - x) / (1 - p))) x := by
  have hp : p ≠ 0 := hp0.ne'
  have hp' : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hx : x ≠ 0 := hx0.ne'
  have hx' : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
  have hid := hasDerivAt_id x
  have hleft := hid.mul ((hid.div_const p).log (div_ne_zero hx hp))
  have hsub := hid.const_sub 1
  have hright := hsub.mul ((hsub.div_const (1 - p)).log (div_ne_zero hx' hp'))
  refine (hleft.add hright).congr_deriv ?_
  dsimp only [id_eq]
  field_simp
  ring

private lemma hasDerivAt_D_slope {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun y => Real.log (y / p) - Real.log ((1 - y) / (1 - p)))
      (x⁻¹ + (1 - x)⁻¹) x := by
  have hp : p ≠ 0 := hp0.ne'
  have hp' : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hx : x ≠ 0 := hx0.ne'
  have hx' : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
  have hid := hasDerivAt_id x
  have hleft := (hid.div_const p).log (div_ne_zero hx hp)
  have hright := ((hid.const_sub 1).div_const (1 - p)).log (div_ne_zero hx' hp')
  refine (hleft.sub hright).congr_deriv ?_
  dsimp only [id_eq]
  field_simp
  ring

private lemma slope_ne_zero {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hx0 : 0 < x) (hx1 : x < 1) (hxp : x ≠ p) :
    Real.log (x / p) - Real.log ((1 - x) / (1 - p)) ≠ 0 := by
  intro hz
  have he := Real.strictMonoOn_log.injOn
    (show x / p ∈ Ioi (0 : ℝ) from div_pos hx0 hp0)
    (show (1 - x) / (1 - p) ∈ Ioi (0 : ℝ) from div_pos (sub_pos.mpr hx1) (sub_pos.mpr hp1))
    (sub_eq_zero.mp hz)
  have hc := (div_eq_div_iff hp0.ne' (sub_pos.mpr hp1).ne').mp he
  apply hxp
  nlinarith only [hc]

private lemma continuous_extension {a b p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < p * b + (1 - p) * a) (hq1 : p * b + (1 - p) * a < 1) :
    ∃ η : ℝ → ℝ, (∀ x : ℝ, x ≠ p → η x = ratio a b p x) ∧ ContinuousAt η p := by
  let T (x : ℝ) := x * b + (1 - x) * a
  let q : ℝ := T p
  let f (x : ℝ) := D (T x) q
  let g (x : ℝ) := D x p
  let u (x : ℝ) := (Real.log (T x / q) - Real.log ((1 - T x) / (1 - q))) * (b - a)
  let v (x : ℝ) := Real.log (x / p) - Real.log ((1 - x) / (1 - p))
  let u' (x : ℝ) := ((T x)⁻¹ + (1 - T x)⁻¹) * (b - a) * (b - a)
  let v' (x : ℝ) := x⁻¹ + (1 - x)⁻¹
  have hT (x : ℝ) : HasDerivAt T (b - a) x := by
    simpa [T, sub_eq_add_neg] using
      ((hasDerivAt_id x).mul_const b).fun_add (((hasDerivAt_id x).const_sub 1).mul_const a)
  have hnear : ∀ᶠ x in 𝓝 p, x ∈ Ioo (0 : ℝ) 1 ∧ T x ∈ Ioo (0 : ℝ) 1 :=
    (show ∀ᶠ x in 𝓝 p, x ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhds hp0 hp1).and
      ((hT p).continuousAt.preimage_mem_nhds (Ioo_mem_nhds hq0 hq1))
  have hf : ∀ᶠ x in 𝓝 p, HasDerivAt f (u x) x := by
    filter_upwards [hnear] with x hx
    exact (hasDerivAt_D hq0 hq1 hx.2.1 hx.2.2).comp x (hT x)
  have hg : ∀ᶠ x in 𝓝 p, HasDerivAt g (v x) x := by
    filter_upwards [hnear] with x hx
    exact hasDerivAt_D hp0 hp1 hx.1.1 hx.1.2
  have hu : ∀ᶠ x in 𝓝 p, HasDerivAt u (u' x) x := by
    filter_upwards [hnear] with x hx
    exact ((hasDerivAt_D_slope hq0 hq1 hx.2.1 hx.2.2).comp x (hT x)).mul_const _
  have hv : ∀ᶠ x in 𝓝 p, HasDerivAt v (v' x) x := by
    filter_upwards [hnear] with x hx
    exact hasDerivAt_D_slope hp0 hp1 hx.1.1 hx.1.2
  have hv' : ∀ᶠ x in 𝓝 p, v' x ≠ 0 := by
    filter_upwards [hnear] with x hx
    exact (add_pos (inv_pos.mpr hx.1.1) (inv_pos.mpr (sub_pos.mpr hx.1.2))).ne'
  have hlimit : Tendsto (fun x => u' x / v' x) (𝓝 p) (𝓝 (u' p / v' p)) := by
    have hsubT : ContinuousAt (fun x => 1 - T x) p :=
      continuousAt_const.sub (hT p).continuousAt
    have hsub : ContinuousAt (fun x : ℝ => 1 - x) p := continuousAt_const.sub continuousAt_id
    have huc : ContinuousAt u' p :=
      ((((hT p).continuousAt.inv₀ hq0.ne').add
        (hsubT.inv₀ (sub_pos.mpr hq1).ne')).mul continuousAt_const).mul continuousAt_const
    have hvc : ContinuousAt v' p :=
      (continuousAt_id.inv₀ hp0.ne').add (hsub.inv₀ (sub_pos.mpr hp1).ne')
    exact (huc.div hvc (add_pos (inv_pos.mpr hp0) (inv_pos.mpr (sub_pos.mpr hp1))).ne').tendsto
  have hzero (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
      Real.log (s / s) - Real.log ((1 - s) / (1 - s)) = 0 := by
    rw [div_self hs.ne', div_self (sub_pos.mpr hs').ne', sub_self]
  have hDzero (s : ℝ) (hs : 0 < s) (hs' : s < 1) : D s s = 0 := by
    simp [D, div_self hs.ne', div_self (sub_pos.mpr hs').ne']
  have huf : Tendsto u (𝓝 p) (𝓝 0) := by
    simpa [u, q, hzero q hq0 hq1] using
      ((Eventually.self_of_nhds hu).continuousAt.tendsto)
  have hvf : Tendsto v (𝓝 p) (𝓝 0) := by
    simpa only [v, hzero p hp0 hp1] using (Eventually.self_of_nhds hv).continuousAt.tendsto
  have hff : Tendsto f (𝓝 p) (𝓝 0) := by
    have hfp : f p = 0 := hDzero q hq0 hq1
    simpa only [hfp] using (Eventually.self_of_nhds hf).continuousAt.tendsto
  have hgf : Tendsto g (𝓝 p) (𝓝 0) := by
    simpa only [g, hDzero p hp0 hp1] using (Eventually.self_of_nhds hg).continuousAt.tendsto
  have hvne : ∀ᶠ x in 𝓝[≠] p, v x ≠ 0 := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hnear,
      (self_mem_nhdsWithin : {p}ᶜ ∈ 𝓝[≠] p)] with x hx hxp
    exact slope_ne_zero hp0 hp1 hx.1.1 hx.1.2 (by simpa using hxp)
  -- The divergences and their first derivatives vanish at p.
  have hdiv := HasDerivAt.lhopital_zero_nhds hu hv hv' huf hvf hlimit
  have hl := HasDerivAt.lhopital_zero_nhdsNE
    (eventually_nhdsWithin_of_eventually_nhds hf) (eventually_nhdsWithin_of_eventually_nhds hg)
    hvne (tendsto_nhdsWithin_of_tendsto_nhds hff) (tendsto_nhdsWithin_of_tendsto_nhds hgf) hdiv
  let η (x : ℝ) := if x = p then u' p / v' p else ratio a b p x
  have hη (x : ℝ) (hx : x ≠ p) : η x = ratio a b p x := if_neg hx
  refine ⟨η, hη, continuousAt_iff_punctured_nhds.mpr ?_⟩
  have heq : (fun x => f x / g x) =ᶠ[𝓝[≠] p] η := by
    filter_upwards [(self_mem_nhdsWithin : {p}ᶜ ∈ 𝓝[≠] p)] with x hx
    exact (hη x (by simpa using hx)).symm
  simpa only [η, if_pos rfl] using hl.congr' heq

-- Five terms of the odd power series bound the logarithm by rationals.
set_option maxHeartbeats 3000000 in
private lemma ratio_bounds :
    (244 : ℝ) / 1000 ≤ ratio (1/512) (273/512) (15/16) 0 ∧
    ratio (1/512) (273/512) (15/16) (1/4) ≤ (195 : ℝ) / 1000 ∧
    (154 : ℝ) / 1000 ≤ ratio (1/512) (273/512) (15/16) (1/2) := by
  have b (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :=
    And.intro (Real.sum_range_le_log_div h0 h1 5) (Real.log_div_le_sum_range_add h0 h1 5)
  have h0 := b (1/3) (by norm_num) (by norm_num)
  have h1 := b (255/767) (by norm_num) (by norm_num)
  have h2 := b (5/133) (by norm_num) (by norm_num)
  have h3 := b (187/699) (by norm_num) (by norm_num)
  have h4 := b (9/265) (by norm_num) (by norm_num)
  have h5 := b (119/631) (by norm_num) (by norm_num)
  have h6 := b (1/31) (by norm_num) (by norm_num)
  have h7 := b (1/5) (by norm_num) (by norm_num)
  have log_scaled (r : ℝ) (n : ℕ) (hr : r ≠ 0) :
      Real.log (r / 2 ^ n) = Real.log r - n * Real.log 2 := by
    rw [Real.log_div hr (by positivity), Real.log_pow]
  have a := log_scaled 1 8 one_ne_zero
  have c := log_scaled (69/64) 2 (by norm_num)
  have d := log_scaled (137/128) 1 (by norm_num)
  have e := log_scaled (16/15) 2 (by norm_num)
  have f := log_scaled (16/15) 1 (by norm_num)
  have g := Real.log_pow 2 4
  have i := Real.log_pow 2 3
  have j := Real.log_mul (by norm_num : (3/2 : ℝ) ≠ 0) (by norm_num : (8 : ℝ) ≠ 0)
  clear b log_scaled
  norm_num [ratio, D, Finset.sum_range_succ] at *
  rw [a,c,d,e,f,g,j,i]
  refine ⟨(le_div_iff₀ ?_).2 ?_, (div_le_iff₀ ?_).2 ?_, (le_div_iff₀ ?_).2 ?_⟩
  all_goals linarith

end OMA.Mo125867

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_125867.main) := by
  intro h
  obtain ⟨η, hη, hc⟩ := OMA.Mo125867.continuous_extension
    (a := 1/512) (b := 273/512) (p := 15/16) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hconc := h (1/512) (273/512) (15/16) η
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun r _ hr => hη r hr) hc.continuousWithinAt
  obtain ⟨_, hJensen⟩ := hconc
  have hmid := @hJensen 0 (by constructor <;> norm_num) (1/2) (by constructor <;> norm_num)
    (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  have hpoint : (1/2 : ℝ) • (0 : ℝ) + (1/2 : ℝ) • (1/2 : ℝ) = 1/4 := by
    norm_num [smul_eq_mul]
  rw [hpoint, hη 0 (by norm_num), hη (1/2) (by norm_num), hη (1/4) (by norm_num)] at hmid
  rw [smul_eq_mul, smul_eq_mul] at hmid
  obtain ⟨hzero, hquarter, hhalf⟩ := OMA.Mo125867.ratio_bounds
  linarith only [hmid, hzero, hquarter, hhalf]
