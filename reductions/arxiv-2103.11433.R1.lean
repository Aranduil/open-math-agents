import OMAStatements.S_arxiv_2103_11433
import Mathlib

-- Reduction arxiv-2103.11433.R1 of Livshyts symmetric Ehrhard inequality
-- Credit: @para1lel
-- Proves unconditionally in Lean 4:
--   1. Exact 1D Gaussian normalization, strict monotonicity & inverse-function calculus of radius 0,
--      exact linear identity transform 1 a = C_0 * radius 0 a on (0, 1), classification of 1D
--      closed symmetric convex sets with Gaussian mass in (0, 1) as symmetric intervals [-a, a],
--      and exact equality in dimension n = 1.
--   2. Endpoint elimination t in {0, 1}, equal-set elimination K = L, origin membership 0 in K,
--      and (K, L, t) <-> (L, K, 1 - t) symmetry forcing WLOG gaussianMass K <= gaussianMass L.
-- Splits the remaining open core (t in (0, 1), K != L, gaussianMass K <= gaussianMass L) into:
--   H1: Planar case n = 2 (first open dimension).
--   H2: Higher-dimensional case n >= 3.

namespace OMA.R_arxiv_2103_11433_R1

open OMA.S_arxiv_2103_11433 MeasureTheory Set

def H1 : Prop :=
  ∀ (K L : Set (Space 2)) (t : ℝ),
    symmetricConvex K → symmetricConvex L → K ≠ L →
    t ∈ Ioo (0 : ℝ) 1 →
    gaussianMass K ∈ Ioo (0 : ℝ) 1 → gaussianMass L ∈ Ioo (0 : ℝ) 1 →
    gaussianMass K ≤ gaussianMass L →
    gaussianMass (mix t K L) ∈ Ioo (0 : ℝ) 1 →
    t * transform 2 (gaussianMass K) + (1 - t) * transform 2 (gaussianMass L) ≤
      transform 2 (gaussianMass (mix t K L))

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (K L : Set (Space n)) (t : ℝ),
    symmetricConvex K → symmetricConvex L → K ≠ L →
    t ∈ Ioo (0 : ℝ) 1 →
    gaussianMass K ∈ Ioo (0 : ℝ) 1 → gaussianMass L ∈ Ioo (0 : ℝ) 1 →
    gaussianMass K ≤ gaussianMass L →
    gaussianMass (mix t K L) ∈ Ioo (0 : ℝ) 1 →
    t * transform n (gaussianMass K) + (1 - t) * transform n (gaussianMass L) ≤
      transform n (gaussianMass (mix t K L))

section Helpers

/-! ### Part 1: General symmetries, endpoints, and convexity of mix -/

private lemma mix_zero {n : ℕ} {K L : Set (Space n)} (hK : K.Nonempty) :
    mix 0 K L = L := by
  ext z
  simp only [mix, Set.mem_ofPred_eq, zero_smul, zero_add, sub_zero, one_smul]
  constructor
  · rintro ⟨_, _, y, hy, rfl⟩; exact hy
  · intro hz; obtain ⟨x, hx⟩ := hK; exact ⟨x, hx, z, hz, rfl⟩

private lemma mix_one {n : ℕ} {K L : Set (Space n)} (hL : L.Nonempty) :
    mix 1 K L = K := by
  ext z
  simp only [mix, Set.mem_ofPred_eq, one_smul, sub_self, zero_smul, add_zero]
  constructor
  · rintro ⟨x, hx, _, _, rfl⟩; exact hx
  · intro hz; obtain ⟨y, hy⟩ := hL; exact ⟨z, hz, y, hy, rfl⟩

private lemma mix_self {n : ℕ} {K : Set (Space n)} (hconv : Convex ℝ K)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mix t K K = K := by
  ext z
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact hconv hx hy ht.1 (by linarith [ht.2]) (by linarith)
  · intro hz
    exact ⟨z, hz, z, hz, by rw [← add_smul]; simp⟩

private lemma mix_comm {n : ℕ} (K L : Set (Space n)) (t : ℝ) :
    mix (1 - t) L K = mix t K L := by
  ext z
  simp only [mix, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, x, hx, h⟩
    refine ⟨x, hx, y, hy, ?_⟩
    have : 1 - (1 - t) = t := by ring
    rw [this] at h
    rw [add_comm]
    exact h
  · rintro ⟨x, hx, y, hy, h⟩
    refine ⟨y, hy, x, hx, ?_⟩
    have : 1 - (1 - t) = t := by ring
    rw [this, add_comm]
    exact h

private lemma nonempty_of_gaussianMass_pos {n : ℕ} {K : Set (Space n)}
    (h : 0 < gaussianMass K) : K.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  simp [gaussianMass] at h

/-! ### Part 2: 1D Gaussian normalization, radialIntegral 0, and radius 0 -/

private lemma radialDensity_zero (r : ℝ) :
    radialDensity 0 r = Real.exp (-(1 / 2 : ℝ) * r ^ 2) := by
  unfold radialDensity
  simp only [pow_zero, one_mul]
  congr 1
  ring

private lemma radialDensity_zero_cont : Continuous (radialDensity 0) := by
  unfold radialDensity
  fun_prop

private lemma radialDensity_zero_pos (r : ℝ) : 0 < radialDensity 0 r := by
  rw [radialDensity_zero]
  exact Real.exp_pos _

private lemma normalization_zero_eq :
    normalization 0 = Real.sqrt (2 * Real.pi) / 2 := by
  unfold normalization
  have hfn : radialDensity 0 = fun r : ℝ => Real.exp (-(1 / 2 : ℝ) * r ^ 2) :=
    funext radialDensity_zero
  rw [hfn, integral_gaussian_Ioi]
  congr 1
  congr 1
  ring

private lemma normalization_zero_pos : 0 < normalization 0 := by
  rw [normalization_zero_eq]
  positivity

private lemma integrableOn_radialDensity_zero :
    IntegrableOn (radialDensity 0) (Ioi (0 : ℝ)) := by
  have hfn : radialDensity 0 = fun r : ℝ => Real.exp (-(1 / 2 : ℝ) * r ^ 2) :=
    funext radialDensity_zero
  rw [hfn]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn

private lemma hasDerivAt_radialIntegral_zero (r : ℝ) :
    HasDerivAt (radialIntegral 0) (radialDensity 0 r) r := by
  unfold radialIntegral
  exact intervalIntegral.integral_hasDerivAt_right
    (radialDensity_zero_cont.intervalIntegrable 0 r)
    (radialDensity_zero_cont.stronglyMeasurableAtFilter _ _)
    radialDensity_zero_cont.continuousAt

private lemma continuous_radialIntegral_zero : Continuous (radialIntegral 0) :=
  Differentiable.continuous (fun r => (hasDerivAt_radialIntegral_zero r).differentiableAt)

private lemma strictMono_radialIntegral_zero : StrictMono (radialIntegral 0) :=
  strictMono_of_deriv_pos (fun r => by
    rw [(hasDerivAt_radialIntegral_zero r).deriv]
    exact radialDensity_zero_pos r)

private lemma radialIntegral_zero_zero : radialIntegral 0 0 = 0 := by
  unfold radialIntegral
  exact intervalIntegral.integral_same

private lemma tendsto_radialIntegral_zero :
    Filter.Tendsto (radialIntegral 0) Filter.atTop (nhds (normalization 0)) := by
  unfold radialIntegral normalization
  exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
    integrableOn_radialDensity_zero Filter.tendsto_id

private lemma radialIntegral_zero_lt_norm (r : ℝ) :
    radialIntegral 0 r < normalization 0 := by
  by_contra hge
  push Not at hge
  have hlt : radialIntegral 0 r < radialIntegral 0 (r + 1) :=
    strictMono_radialIntegral_zero (by linarith)
  have hle : radialIntegral 0 (r + 1) ≤ normalization 0 := by
    apply ge_of_tendsto tendsto_radialIntegral_zero
    filter_upwards [Filter.eventually_ge_atTop (r + 1)] with x hx
    exact strictMono_radialIntegral_zero.monotone hx
  linarith

private lemma exists_unique_radial_zero {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) :
    ∃ r : ℝ, 0 ≤ r ∧ radialIntegral 0 r = normalization 0 * a := by
  have h0 : radialIntegral 0 0 ≤ normalization 0 * a := by
    rw [radialIntegral_zero_zero]
    exact mul_nonneg (le_of_lt normalization_zero_pos) ha.1
  have hlt : normalization 0 * a < normalization 0 := by
    have := mul_lt_mul_of_pos_left ha.2 normalization_zero_pos
    simpa using this
  have hev : ∀ᶠ x in Filter.atTop, normalization 0 * a < radialIntegral 0 x :=
    tendsto_radialIntegral_zero.eventually (eventually_gt_nhds hlt)
  obtain ⟨M, hM⟩ := hev.exists_forall_of_atTop
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have hMval : normalization 0 * a ≤ radialIntegral 0 (max M 0) :=
    le_of_lt (hM (max M 0) (le_max_left M 0))
  have hivt := intermediate_value_Icc hM0 continuous_radialIntegral_zero.continuousOn
  have hmem : normalization 0 * a ∈ Icc (radialIntegral 0 0) (radialIntegral 0 (max M 0)) :=
    ⟨h0, hMval⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := hivt hmem
  exact ⟨r, hr_mem.1, hr_eq⟩

private lemma radius_zero_eq_of_eq {a r : ℝ} (hr0 : 0 ≤ r)
    (heq : radialIntegral 0 r = normalization 0 * a) :
    radius 0 a = r := by
  unfold radius
  apply le_antisymm
  · apply csInf_le
    · exact ⟨0, fun x hx => hx.1⟩
    · exact ⟨hr0, le_of_eq heq.symm⟩
  · apply le_csInf
    · exact ⟨r, hr0, le_of_eq heq.symm⟩
    · intro x hx
      by_contra hlt
      push Not at hlt
      have := strictMono_radialIntegral_zero hlt
      linarith [hx.2]

private lemma radialIntegral_radius_zero {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) :
    0 ≤ radius 0 a ∧ radialIntegral 0 (radius 0 a) = normalization 0 * a := by
  obtain ⟨r, hr0, hreq⟩ := exists_unique_radial_zero ha
  rw [radius_zero_eq_of_eq hr0 hreq]
  exact ⟨hr0, hreq⟩

private lemma radius_zero_zero : radius 0 0 = 0 := by
  apply radius_zero_eq_of_eq (le_refl 0)
  rw [radialIntegral_zero_zero, mul_zero]

private lemma radius_zero_pos {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    0 < radius 0 a := by
  obtain ⟨h0, heq⟩ := radialIntegral_radius_zero ⟨le_of_lt ha.1, ha.2⟩
  rcases eq_or_lt_of_le h0 with h | h
  · exfalso
    rw [← h, radialIntegral_zero_zero] at heq
    have : 0 < normalization 0 * a := mul_pos normalization_zero_pos ha.1
    linarith
  · exact h

private lemma continuousOn_radius_zero : ContinuousOn (radius 0) (Ico (0 : ℝ) 1) := by
  intro a ha
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨hr0, hreq⟩ := radialIntegral_radius_zero ha
  set r := radius 0 a
  have hnorm_pos := normalization_zero_pos
  have hhi : a < radialIntegral 0 (r + ε) / normalization 0 := by
    rw [lt_div_iff₀ hnorm_pos, mul_comm, ← hreq]
    exact strictMono_radialIntegral_zero (by linarith)
  by_cases ha0 : a = 0
  · subst ha0
    have hr_eq0 : r = 0 := radius_zero_zero
    refine ⟨radialIntegral 0 ε / normalization 0, ?_, ?_⟩
    · rw [hr_eq0, zero_add] at hhi
      exact hhi
    · intro x hx hdist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1] at hdist
      rw [Real.dist_eq, hr_eq0, sub_zero, abs_of_nonneg (radialIntegral_radius_zero hx).1]
      by_contra hge
      push Not at hge
      have h1 : radialIntegral 0 ε ≤ radialIntegral 0 (radius 0 x) :=
        strictMono_radialIntegral_zero.monotone hge
      rw [(radialIntegral_radius_zero hx).2] at h1
      have h2 := (lt_div_iff₀ hnorm_pos).mp hdist
      linarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm ha0)
    have hr_pos : 0 < r := radius_zero_pos ⟨ha_pos, ha.2⟩
    let ε' := min (ε / 2) (r / 2)
    have hε'_pos : 0 < ε' := lt_min (by linarith) (by linarith)
    have hlo : radialIntegral 0 (r - ε') / normalization 0 < a := by
      rw [div_lt_iff₀ hnorm_pos, mul_comm, ← hreq]
      exact strictMono_radialIntegral_zero (by linarith)
    let δ := min (a - radialIntegral 0 (r - ε') / normalization 0)
                 (radialIntegral 0 (r + ε') / normalization 0 - a)
    have hhi' : a < radialIntegral 0 (r + ε') / normalization 0 := by
      rw [lt_div_iff₀ hnorm_pos, mul_comm, ← hreq]
      exact strictMono_radialIntegral_zero (by linarith)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    refine ⟨δ, hδ_pos, fun x hx hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hx_lo : radialIntegral 0 (r - ε') / normalization 0 < x := by
      have h1 : a - x < δ := by linarith [(abs_lt.mp hdist).1]
      have h2 : δ ≤ a - radialIntegral 0 (r - ε') / normalization 0 := min_le_left _ _
      linarith
    have hx_hi : x < radialIntegral 0 (r + ε') / normalization 0 := by
      have h1 : x - a < δ := by linarith [(abs_lt.mp hdist).2]
      have h2 : δ ≤ radialIntegral 0 (r + ε') / normalization 0 - a := min_le_right _ _
      linarith
    have hr_lo : r - ε' < radius 0 x := by
      by_contra hle
      push Not at hle
      have := strictMono_radialIntegral_zero.monotone hle
      rw [(radialIntegral_radius_zero hx).2] at this
      have := (div_lt_iff₀ hnorm_pos).mp hx_lo
      linarith
    have hr_hi : radius 0 x < r + ε' := by
      by_contra hge
      push Not at hge
      have := strictMono_radialIntegral_zero.monotone hge
      rw [(radialIntegral_radius_zero hx).2] at this
      have := (lt_div_iff₀ hnorm_pos).mp hx_hi
      linarith
    have hε'_lt : ε' < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    rw [abs_lt]
    constructor <;> linarith

private lemma hasDerivAt_radius_zero {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (radius 0) (normalization 0 * Real.exp ((radius 0 a) ^ 2 / 2)) a := by
  let f : ℝ → ℝ := fun r => radialIntegral 0 r / normalization 0
  have hf_deriv : HasDerivAt f (radialDensity 0 (radius 0 a) / normalization 0) (radius 0 a) :=
    (hasDerivAt_radialIntegral_zero (radius 0 a)).div_const (normalization 0)
  have hf'_ne : radialDensity 0 (radius 0 a) / normalization 0 ≠ 0 :=
    div_ne_zero (ne_of_gt (radialDensity_zero_pos _)) (ne_of_gt normalization_zero_pos)
  have hcont_at : ContinuousAt (radius 0) a :=
    continuousOn_radius_zero.continuousAt (Ico_mem_nhds ha.1 ha.2)
  have hleft_inv : ∀ᶠ t in nhds a, f (radius 0 t) = t := by
    filter_upwards [Ioo_mem_nhds ha.1 ha.2] with t ht
    dsimp [f]
    rw [(radialIntegral_radius_zero ⟨le_of_lt ht.1, ht.2⟩).2, mul_div_cancel_left₀ _ (ne_of_gt normalization_zero_pos)]
  have hinv := HasDerivAt.of_local_left_inverse hcont_at hf_deriv hf'_ne hleft_inv
  have heq : (radialDensity 0 (radius 0 a) / normalization 0)⁻¹ =
      normalization 0 * Real.exp ((radius 0 a) ^ 2 / 2) := by
    rw [radialDensity_zero]
    have hexp : Real.exp (-(1 / 2 : ℝ) * radius 0 a ^ 2) = (Real.exp (radius 0 a ^ 2 / 2))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [hexp, div_eq_mul_inv, mul_inv, inv_inv, inv_inv, mul_comm]
  exact heq ▸ hinv

/-! ### Part 3: Exact identity for profile 1 and transform 1 -/

private lemma profile_one_eq {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) :
    profile 1 a = normalization 0 * radius 0 a * Real.exp ((radius 0 a) ^ 2 / 2) := by
  unfold profile
  have hrange : (Set.range fun j : Fin 1 =>
      let r := radius j.val a
      normalization j.val * (r ^ 2 - (j.val : ℝ)) / radialDensity (j.val + 1) r) =
      {normalization 0 * ((radius 0 a) ^ 2 - (0 : ℝ)) / radialDensity 1 (radius 0 a)} := by
    ext y
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      simp
    · rintro rfl
      exact ⟨0, by simp⟩
  rw [hrange, csInf_singleton]
  by_cases ha0 : a = 0
  · subst ha0
    simp [radius_zero_zero, radialDensity]
  · have hr_pos : 0 < radius 0 a := radius_zero_pos ⟨lt_of_le_of_ne ha.1 (Ne.symm ha0), ha.2⟩
    have hr_ne : radius 0 a ≠ 0 := ne_of_gt hr_pos
    unfold radialDensity
    simp only [pow_one, sub_zero]
    rw [show -((radius 0 a) ^ 2) / 2 = -((radius 0 a) ^ 2 / 2) by ring, Real.exp_neg]
    field_simp

private lemma continuousOn_profile_one : ContinuousOn (profile 1) (Ico (0 : ℝ) 1) := by
  have hcont : ContinuousOn (fun a => normalization 0 * radius 0 a * Real.exp ((radius 0 a) ^ 2 / 2))
      (Ico (0 : ℝ) 1) := by
    refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const continuousOn_radius_zero) ?_
    have hexp : Continuous (fun r : ℝ => Real.exp (r ^ 2 / 2)) := by fun_prop
    exact hexp.comp_continuousOn continuousOn_radius_zero
  exact hcont.congr (fun a ha => profile_one_eq ha)

private lemma integral_profile_one {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∫ s in (1 / 2 : ℝ)..t, profile 1 s =
      (radius 0 t) ^ 2 / 2 - (radius 0 (1 / 2)) ^ 2 / 2 := by
  have hsub : uIcc (1 / 2 : ℝ) t ⊆ Ioo (0 : ℝ) 1 := by
    intro s hs
    rw [Set.mem_uIcc] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, lt_of_le_of_lt h2 ht.2⟩
    · exact ⟨lt_of_lt_of_le ht.1 h1, by linarith⟩
  have hderiv : ∀ s ∈ uIcc (1 / 2 : ℝ) t,
      HasDerivAt (fun x => (radius 0 x) ^ 2 / 2) (profile 1 s) s := by
    intro s hs
    have hs_oo : s ∈ Ioo (0 : ℝ) 1 := hsub hs
    have hr := hasDerivAt_radius_zero hs_oo
    have hsq : HasDerivAt (fun x => (radius 0 x) ^ 2 / 2)
        (2 * radius 0 s ^ (2 - 1) * (normalization 0 * Real.exp (radius 0 s ^ 2 / 2)) / 2) s :=
      (hr.pow 2).div_const 2
    rw [profile_one_eq ⟨le_of_lt hs_oo.1, hs_oo.2⟩]
    convert hsq using 1
    ring
  have hint : IntervalIntegrable (profile 1) volume (1 / 2 : ℝ) t :=
    (continuousOn_profile_one.mono (hsub.trans Ioo_subset_Ico_self)).intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma transform_one_eq {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    transform 1 a =
      (Real.exp (-((radius 0 (1 / 2)) ^ 2 / 2)) / normalization 0) * radius 0 a := by
  unfold transform
  set C : ℝ := Real.exp (-((radius 0 (1 / 2)) ^ 2 / 2)) / normalization 0
  let g : ℝ → ℝ := fun t => Real.exp (∫ s in (1 / 2 : ℝ)..t, profile 1 s)
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) a) := by
    have hint_cont : ContinuousOn (fun t => ∫ s in (1 / 2 : ℝ)..t, profile 1 s) (Icc (0 : ℝ) a) := by
      have hsub : Icc (0 : ℝ) (max a (1 / 2)) ⊆ Ico (0 : ℝ) 1 := by
        intro x hx
        exact ⟨hx.1, lt_of_le_of_lt hx.2 (max_lt ha.2 (by norm_num))⟩
      have hcont_big : ContinuousOn (fun t => ∫ s in (1 / 2 : ℝ)..t, profile 1 s) (Icc (0 : ℝ) (max a (1 / 2))) := by
        have h0le : (0 : ℝ) ≤ max a (1 / 2) := le_trans (by norm_num) (le_max_right a (1 / 2))
        rw [← Set.uIcc_of_le h0le]
        refine intervalIntegral.continuousOn_primitive_interval' (f := profile 1) (μ := volume)
          (b₁ := (0 : ℝ)) (b₂ := max a (1 / 2)) ?_ ?_
        · exact (continuousOn_profile_one.mono (by rw [Set.uIcc_of_le h0le]; exact hsub)).intervalIntegrable
        · rw [Set.uIcc_of_le h0le]
          exact ⟨by norm_num, le_max_right a (1 / 2)⟩
      exact hcont_big.mono (Icc_subset_Icc_right (le_max_left a (1 / 2)))
    exact Real.continuous_exp.comp_continuousOn hint_cont
  -- For any δ ∈ (0, a), ∫ t in δ..a, g t = C * (radius 0 a - radius 0 δ)
  have hdelta : ∀ δ : ℝ, δ ∈ Ioo (0 : ℝ) a →
      ∫ t in δ..a, g t = C * radius 0 a - C * radius 0 δ := by
    intro δ hδ
    have hsub : uIcc δ a ⊆ Ioo (0 : ℝ) 1 := by
      intro x hx
      rw [Set.uIcc_of_le (le_of_lt hδ.2)] at hx
      exact ⟨lt_of_lt_of_le hδ.1 hx.1, lt_of_le_of_lt hx.2 ha.2⟩
    have hderiv : ∀ t ∈ uIcc δ a, HasDerivAt (fun x => C * radius 0 x) (g t) t := by
      intro t ht
      have ht_oo : t ∈ Ioo (0 : ℝ) 1 := hsub ht
      have hr := (hasDerivAt_radius_zero ht_oo).const_mul C
      have heq_val : C * (normalization 0 * Real.exp (radius 0 t ^ 2 / 2)) = g t := by
        dsimp only [g, C]
        rw [integral_profile_one ht_oo, sub_eq_add_neg, Real.exp_add]
        have hne : normalization 0 ≠ 0 := ne_of_gt normalization_zero_pos
        field_simp
      exact heq_val ▸ hr
    have hint : IntervalIntegrable g volume δ a :=
      (hg_cont.mono (by rw [Set.uIcc_of_le (le_of_lt hδ.2)]; exact Icc_subset_Icc_left (le_of_lt hδ.1))).intervalIntegrable
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  -- Let δ → 0⁺ along nhdsWithin 0 (Ioo 0 a)
  have hneBot : Filter.NeBot (nhdsWithin (0 : ℝ) (Ioo 0 a)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (ne_of_lt ha.1)]; exact ⟨le_refl 0, le_of_lt ha.1⟩)
  have hlhs : Filter.Tendsto (fun δ => ∫ t in δ..a, g t) (nhdsWithin 0 (Ioo 0 a))
      (nhds (∫ t in (0 : ℝ)..a, g t)) := by
    have hcont_left : ContinuousOn (fun δ => ∫ t in δ..a, g t) (Icc (0 : ℝ) a) := by
      have h : ContinuousOn (fun δ => ∫ t in a..δ, g t) (Icc (0 : ℝ) a) := by
        rw [← Set.uIcc_of_le (le_of_lt ha.1)]
        exact intervalIntegral.continuousOn_primitive_interval' (f := g) (μ := volume)
          (a := a) (b₁ := (0 : ℝ)) (b₂ := a)
          (hg_cont.intervalIntegrable_of_Icc (le_of_lt ha.1))
          (by rw [Set.uIcc_of_le (le_of_lt ha.1)]; exact ⟨le_of_lt ha.1, le_refl a⟩)
      have heq : (fun δ => ∫ t in δ..a, g t) = fun δ => -(∫ t in a..δ, g t) := by
        ext δ; exact intervalIntegral.integral_symm a δ
      rw [heq]
      exact h.neg
    exact (hcont_left.continuousWithinAt ⟨le_refl 0, le_of_lt ha.1⟩).mono Ioo_subset_Icc_self
  have hrhs : Filter.Tendsto (fun δ => C * radius 0 a - C * radius 0 δ) (nhdsWithin 0 (Ioo 0 a))
      (nhds (C * radius 0 a)) := by
    have hrc : Filter.Tendsto (radius 0) (nhdsWithin 0 (Ioo 0 a)) (nhds (radius 0 0)) :=
      (continuousOn_radius_zero.continuousWithinAt ⟨le_refl 0, zero_lt_one⟩).mono
        (fun x hx => ⟨le_of_lt hx.1, lt_trans hx.2 ha.2⟩)
    rw [radius_zero_zero] at hrc
    have h1 := (tendsto_const_nhds (x := C * radius 0 a)).sub (hrc.const_mul C)
    simpa using h1
  have hEq_ev : (fun δ => ∫ t in δ..a, g t) =ᶠ[nhdsWithin 0 (Ioo 0 a)]
      (fun δ => C * radius 0 a - C * radius 0 δ) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact hdelta δ hδ
  exact tendsto_nhds_unique (hlhs.congr' hEq_ev) hrhs

/-! ### Part 4: 1D symmetric closed convex sets and exact equality for n = 1 -/

private lemma gaussianMass_one_eq_real (K : Set (Space 1)) :
    gaussianMass K =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ x in {t : ℝ | (fun _ : Fin 1 => t) ∈ K}, Real.exp (-(x ^ 2) / 2) := by
  unfold gaussianMass
  rw [pow_one]
  congr 1
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hpre : e ⁻¹' {t : ℝ | (fun _ : Fin 1 => t) ∈ K} = K := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, e, MeasurableEquiv.funUnique_apply]
    have hv : (fun _ : Fin 1 => v default) = v := by ext i; fin_cases i; rfl
    rw [hv]
  have hfun : (fun x : Space 1 => Real.exp (-(∑ i : Fin 1, (x i) ^ 2) / 2)) =
      (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) ∘ e := by
    ext x
    simp [e]
  conv_lhs => rw [← hpre, hfun]
  exact hmp.setIntegral_preimage_emb e.measurableEmbedding
    (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) {t : ℝ | (fun _ : Fin 1 => t) ∈ K}

private lemma gaussianMass_one_interval {a : ℝ} (ha : 0 ≤ a) :
    gaussianMass {x : Space 1 | x 0 ∈ Icc (-a) a} =
      radialIntegral 0 a / normalization 0 := by
  have hpre : {t : ℝ | (fun _ : Fin 1 => t) ∈ {x : Space 1 | x 0 ∈ Icc (-a) a}} = Icc (-a) a := by
    ext t; simp
  rw [gaussianMass_one_eq_real, hpre]
  have hint_eq : ∫ x in Icc (-a) a, Real.exp (-(x ^ 2) / 2) =
      ∫ x in (-a)..a, Real.exp (-(x ^ 2) / 2) := by
    rw [intervalIntegral.integral_of_le (by linarith : -a ≤ a),
      MeasureTheory.integral_Icc_eq_integral_Ioc (μ := volume) (f := fun x : ℝ => Real.exp (-(x ^ 2) / 2))]
  rw [hint_eq]
  have heven : ∫ x in (-a)..a, Real.exp (-(x ^ 2) / 2) =
      2 * ∫ x in (0 : ℝ)..a, Real.exp (-(x ^ 2) / 2) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous fun x : ℝ => Real.exp (-(x ^ 2) / 2)).intervalIntegrable (μ := volume) (-a) 0)
      ((by fun_prop : Continuous fun x : ℝ => Real.exp (-(x ^ 2) / 2)).intervalIntegrable (μ := volume) 0 a)
    rw [← hsplit]
    have hneg : ∫ x in (-a)..(0 : ℝ), Real.exp (-(x ^ 2) / 2) =
        ∫ x in (0 : ℝ)..a, Real.exp (-(x ^ 2) / 2) := by
      have := intervalIntegral.integral_comp_neg (f := fun x : ℝ => Real.exp (-(x ^ 2) / 2)) (a := (-a)) (b := 0)
      simp only [neg_neg, neg_zero, neg_sq] at this
      exact this
    linarith
  rw [heven]
  have hrad : ∫ x in (0 : ℝ)..a, Real.exp (-(x ^ 2) / 2) = radialIntegral 0 a := by
    unfold radialIntegral radialDensity
    simp
  rw [hrad, normalization_zero_eq]
  have hsq_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  field_simp

private lemma gaussianMass_one_univ : gaussianMass (Set.univ : Set (Space 1)) = 1 := by
  rw [gaussianMass_one_eq_real]
  simp only [Set.mem_univ, Set.ofPred_true, Measure.restrict_univ]
  have hgauss : ∫ x : ℝ, Real.exp (-(x ^ 2) / 2) = Real.sqrt (2 * Real.pi) := by
    have h1 := integral_gaussian (1 / 2 : ℝ)
    have heq : (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) = fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      ext x; congr 1; ring
    rw [heq, h1]
    congr 1
    field_simp
  rw [hgauss]
  exact inv_mul_cancel₀ (by positivity)

private lemma symm_convex_one_eq_interval {K : Set (Space 1)}
    (hK : symmetricConvex K) (hmass : gaussianMass K ∈ Ioo (0 : ℝ) 1) :
    ∃ a : ℝ, 0 < a ∧ K = {x : Space 1 | x 0 ∈ Icc (-a) a} := by
  let S : Set ℝ := {t : ℝ | (fun _ : Fin 1 => t) ∈ K}
  have hS_closed : IsClosed S := by
    exact hK.2.1.preimage (continuous_pi fun _ => continuous_id)
  have hS_symm : ∀ t ∈ S, -t ∈ S := by
    intro t ht
    have h := hK.2.2 _ ht
    have heq : -(fun _ : Fin 1 => t) = (fun _ : Fin 1 => -t) := by ext i; rfl
    rwa [heq] at h
  have hS_conv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    have h := hK.1 hx hy ha hb hab
    have heq : a • (fun _ : Fin 1 => x) + b • (fun _ : Fin 1 => y) =
        (fun _ : Fin 1 => a * x + b * y) := by ext i; simp
    rwa [heq] at h
  have hK_ne : K.Nonempty := nonempty_of_gaussianMass_pos hmass.1
  have hS_ne : S.Nonempty := by
    obtain ⟨v, hv⟩ := hK_ne
    refine ⟨v 0, ?_⟩
    change (fun _ : Fin 1 => v 0) ∈ K
    have : (fun _ : Fin 1 => v 0) = v := by ext i; fin_cases i; rfl
    rwa [this]
  have h0_mem : (0 : ℝ) ∈ S := by
    obtain ⟨t, ht⟩ := hS_ne
    have := hS_conv ht (hS_symm t ht) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [smul_eq_mul] using this
  have hS_bdd : BddAbove S := by
    by_contra hunb
    have hS_univ : S = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      have hex : ∃ y ∈ S, |x| < y := by
        by_contra hall
        push Not at hall
        exact hunb ⟨|x|, hall⟩
      obtain ⟨y, hy, hxy⟩ := hex
      have hny : -y ∈ S := hS_symm y hy
      have hy_pos : 0 < y := lt_of_le_of_lt (abs_nonneg x) hxy
      have hmem_icc : x ∈ Icc (-y) y := abs_le.mp (le_of_lt hxy)
      exact hS_conv.ordConnected.out hny hy hmem_icc
    have hK_univ : K = Set.univ := by
      ext v
      simp only [Set.mem_univ, iff_true]
      have hv0 : v 0 ∈ S := by rw [hS_univ]; trivial
      change (fun _ : Fin 1 => v 0) ∈ K at hv0
      have : (fun _ : Fin 1 => v 0) = v := by ext i; fin_cases i; rfl
      rwa [this] at hv0
    rw [hK_univ, gaussianMass_one_univ] at hmass
    exact lt_irrefl 1 hmass.2
  let a := sSup S
  have ha0 : 0 ≤ a := le_csSup hS_bdd h0_mem
  have ha_mem : a ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hna_mem : -a ∈ S := hS_symm a ha_mem
  have hS_eq : S = Icc (-a) a := by
    ext x
    constructor
    · intro hx
      refine ⟨?_, le_csSup hS_bdd hx⟩
      have hnx := le_csSup hS_bdd (hS_symm x hx)
      linarith
    · intro hx
      exact hS_conv.ordConnected.out hna_mem ha_mem hx
  have hK_eq : K = {x : Space 1 | x 0 ∈ Icc (-a) a} := by
    ext v
    have hv : (fun _ : Fin 1 => v 0) = v := by ext i; fin_cases i; rfl
    change v ∈ K ↔ v 0 ∈ Icc (-a) a
    rw [← hS_eq]
    simp only [S, Set.mem_ofPred_eq, hv]
  have ha_pos : 0 < a := by
    rcases eq_or_lt_of_le ha0 with h | h
    · exfalso
      rw [hK_eq, ← h, gaussianMass_one_interval (le_refl 0), radialIntegral_zero_zero, zero_div] at hmass
      exact lt_irrefl 0 hmass.1
    · exact h
  exact ⟨a, ha_pos, hK_eq⟩

private lemma mix_one_intervals {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc (0 : ℝ) 1) :
    mix t {x : Space 1 | x 0 ∈ Icc (-a) a} {x : Space 1 | x 0 ∈ Icc (-b) b} =
      {x : Space 1 | x 0 ∈ Icc (-(t * a + (1 - t) * b)) (t * a + (1 - t) * b)} := by
  ext z
  simp only [mix, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have ht1 : 0 ≤ t := ht.1
    have ht2 : 0 ≤ 1 - t := by linarith [ht.2]
    constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  · intro ⟨hlo, hhi⟩
    set r := t * a + (1 - t) * b
    have hr_pos : 0 < r := by
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · subst h0; linarith
      · have : 0 ≤ (1 - t) * b := mul_nonneg (by linarith [ht.2]) (le_of_lt hb)
        nlinarith
    let c := z 0 / r
    have hc_lo : -1 ≤ c := by rw [le_div_iff₀ hr_pos]; linarith
    have hc_hi : c ≤ 1 := by rw [div_le_iff₀ hr_pos]; linarith
    refine ⟨fun _ => c * a, ⟨by nlinarith, by nlinarith⟩,
            fun _ => c * b, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    ext i
    fin_cases i
    change t * (c * a) + (1 - t) * (c * b) = z 0
    dsimp [c]
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    field_simp
    dsimp [r]

private lemma dim_one_eq (K L : Set (Space 1)) (t : ℝ)
    (hK : symmetricConvex K) (hL : symmetricConvex L) (ht : t ∈ Icc (0 : ℝ) 1)
    (hmK : gaussianMass K ∈ Ioo (0 : ℝ) 1) (hmL : gaussianMass L ∈ Ioo (0 : ℝ) 1)
    (hmM : gaussianMass (mix t K L) ∈ Ioo (0 : ℝ) 1) :
    t * transform 1 (gaussianMass K) + (1 - t) * transform 1 (gaussianMass L) =
      transform 1 (gaussianMass (mix t K L)) := by
  obtain ⟨a, ha, rfl⟩ := symm_convex_one_eq_interval hK hmK
  obtain ⟨b, hb, rfl⟩ := symm_convex_one_eq_interval hL hmL
  rw [mix_one_intervals ha hb ht] at hmM ⊢
  have h1 := gaussianMass_one_interval (le_of_lt ha)
  have h2 := gaussianMass_one_interval (le_of_lt hb)
  have htab : 0 ≤ t * a + (1 - t) * b := by
    have : 0 ≤ 1 - t := by linarith [ht.2]
    nlinarith [ht.1, ha, hb]
  have h3 := gaussianMass_one_interval htab
  have hra : radius 0 (gaussianMass {x : Space 1 | x 0 ∈ Icc (-a) a}) = a := by
    apply radius_zero_eq_of_eq (le_of_lt ha)
    rw [h1, mul_div_cancel₀ _ (ne_of_gt normalization_zero_pos)]
  have hrb : radius 0 (gaussianMass {x : Space 1 | x 0 ∈ Icc (-b) b}) = b := by
    apply radius_zero_eq_of_eq (le_of_lt hb)
    rw [h2, mul_div_cancel₀ _ (ne_of_gt normalization_zero_pos)]
  have hrm : radius 0 (gaussianMass {x : Space 1 | x 0 ∈ Icc (-(t * a + (1 - t) * b)) (t * a + (1 - t) * b)}) =
      t * a + (1 - t) * b := by
    apply radius_zero_eq_of_eq htab
    rw [h3, mul_div_cancel₀ _ (ne_of_gt normalization_zero_pos)]
  rw [transform_one_eq hmK, transform_one_eq hmL, transform_one_eq hmM, hra, hrb, hrm]
  ring

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2103_11433.main := by
  intro h1 h2 n hn K L t hK hL ht hmK hmL hmM
  by_cases ht0 : t = 0
  · subst ht0
    rw [mix_zero (nonempty_of_gaussianMass_pos hmK.1)]
    ring_nf
    exact le_refl _
  by_cases ht1 : t = 1
  · subst ht1
    rw [mix_one (nonempty_of_gaussianMass_pos hmL.1)]
    ring_nf
    exact le_refl _
  have ht_oo : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
  by_cases hKL : K = L
  · subst hKL
    rw [mix_self hK.1 ht]
    ring_nf
    exact le_refl _
  by_cases hn1 : n = 1
  · subst hn1
    exact le_of_eq (dim_one_eq K L t hK hL ht hmK hmL hmM)
  by_cases hord : gaussianMass K ≤ gaussianMass L
  · by_cases hn2 : n = 2
    · subst hn2
      exact h1 K L t hK hL hKL ht_oo hmK hmL hord hmM
    · exact h2 n (by omega) K L t hK hL hKL ht_oo hmK hmL hord hmM
  · push Not at hord
    have ht'_oo : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht_oo.2], by linarith [ht_oo.1]⟩
    have hmM' : gaussianMass (mix (1 - t) L K) ∈ Ioo (0 : ℝ) 1 := by
      rwa [mix_comm]
    have hres : (1 - t) * transform n (gaussianMass L) + (1 - (1 - t)) * transform n (gaussianMass K) ≤
        transform n (gaussianMass (mix (1 - t) L K)) := by
      by_cases hn2 : n = 2
      · subst hn2
        exact h1 L K (1 - t) hL hK (Ne.symm hKL) ht'_oo hmL hmK (le_of_lt hord) hmM'
      · exact h2 n (by omega) L K (1 - t) hL hK (Ne.symm hKL) ht'_oo hmL hmK (le_of_lt hord) hmM'
    rw [mix_comm] at hres
    linarith

end OMA.R_arxiv_2103_11433_R1
