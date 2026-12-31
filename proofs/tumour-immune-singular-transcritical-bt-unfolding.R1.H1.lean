import OMAReductions.R_tumour_immune_singular_transcritical_bt_unfolding_R1
import Mathlib

/-!
No periodic orbits on one side of the transcritical value in a tumour-immune model

Fix β₂, γ₂, δ, α₂, γ₁ > 0 with α₂/δ > γ₁. Then there are rU, rV > 0 such that for all
α₁, β₁, ε in (0, rV) with β₁β₂ ≤ α₁γ₂ the three-dimensional system of equation (3) of
Lapuz and Wechselberger has no non-constant periodic orbit contained in (0, rU)³.
The proof takes rU = min(1/2, α₂/γ₁ − δ) and rV = min(γ₂, 1/(4(β₂ + γ₂))).
The condition β₂ ≠ γ₂ of the uniqueness problem is not needed here.

Scope
This proves H1. It does not settle H2, the case α₁γ₂ < β₁β₂, and so it does not settle
the uniqueness problem. It says nothing about orbits that leave the cube.

Credit
T. E. F. Lapuz and M. Wechselberger, Escape, Oscillatory Relapse or Elimination: A Geometric
Blow-up Analysis of a Tumour Model with Singular Bifurcations (2026, arXiv 2609.26327),
study this system. They locate the transcritical value α₁ = β₁β₂/γ₂ and describe the
tumour-free equilibrium as the global attractor above it (Section 6.4, Region C.III),
from their singular limit analysis and numerical computations. The model goes back to
Kuznetsov, Makalkin, Taylor and Perelson (1994) and Osojnik, Gaffney, Davies, Yates and
Byrne (2020). The argument below uses a sign condition for a linear planar
system and a Gronwall estimate, both standard tools. No priority is claimed.

Outline
Put U = β₂M(1 − M) − γ₂C, W = EM − εC and S = W − 2ε²U.
Along a solution (M + C)′ = ε²(M + δ)U, so on a periodic orbit U is neither positive at
all times nor, unless the orbit is constant, nonpositive at all times.
In the cube, U′ = pU − bS and S′ = −qS − kU + F with b > 0, k ≥ 0 and F ≥ 0.
The inequality F ≥ 0 is where β₁β₂ ≤ α₁γ₂ is used.
These signs make the quadrant U ≤ 0 ≤ S forward invariant.
If U takes both signs, it has a zero with U′ ≤ 0. There S ≥ 0, so U ≤ 0 at all later times,
and by periodicity at all times, a contradiction.
-/

namespace TumourTrap

open OMA.S_tumour_immune_singular_transcritical_bt_unfolding

/-- The square of the positive part is differentiable. -/
lemma hasDerivAt_posSq (x : ℝ) : HasDerivAt (fun y : ℝ => (max y 0) ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
    rw [max_eq_right h.le, mul_zero]
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [max_eq_right (le_of_lt hy)]; norm_num
  · subst h
    rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, smul_zero, sub_zero]
    have h2 : (fun h : ℝ => h ^ 2) =o[nhds 0] (fun h : ℝ => h) := by
      simpa using (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by norm_num))
    refine (Asymptotics.IsBigO.of_bound 1 ?_).trans_isLittleO h2
    filter_upwards with y
    simp only [Real.norm_eq_abs, one_mul]
    rcases le_total y 0 with hy | hy
    · rw [max_eq_right hy]; simpa using sq_nonneg y
    · rw [max_eq_left hy]; simp
  · rw [max_eq_left h.le]
    have h0 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [max_eq_left (le_of_lt hy)]

/-- Forward invariance of the quadrant `U ≤ 0 ≤ S` for a linear system with the stated signs. -/
lemma quadrant {U S p b q k F : ℝ → ℝ} {L t0 : ℝ}
    (hU : ∀ t, HasDerivAt U (p t * U t - b t * S t) t)
    (hS : ∀ t, HasDerivAt S (-(q t) * S t - k t * U t + F t) t)
    (hb : ∀ t, 0 ≤ b t) (hk : ∀ t, 0 ≤ k t) (hF : ∀ t, 0 ≤ F t)
    (hp : ∀ t, p t ≤ L) (hq : ∀ t, -(q t) ≤ L) (hbL : ∀ t, b t ≤ L) (hkL : ∀ t, k t ≤ L)
    (h0 : U t0 ≤ 0) (h1 : 0 ≤ S t0) : ∀ t, t0 ≤ t → U t ≤ 0 := by
  have hL : 0 ≤ L := (hb t0).trans (hbL t0)
  let V : ℝ → ℝ := fun t => (max (U t) 0) ^ 2 + (max (-S t) 0) ^ 2
  have hV : ∀ t, HasDerivAt V (2 * max (U t) 0 * (p t * U t - b t * S t)
      + 2 * max (-S t) 0 * (-(-(q t) * S t - k t * U t + F t))) t := by
    intro t
    have hn : HasDerivAt (fun t => -S t) (-(-(q t) * S t - k t * U t + F t)) t := (hS t).neg
    have h1 := (hasDerivAt_posSq (U t)).comp t (hU t)
    have h2 := (hasDerivAt_posSq (-S t)).comp t hn
    exact h1.add h2
  have hbd : ∀ t, 2 * max (U t) 0 * (p t * U t - b t * S t)
      + 2 * max (-S t) 0 * (-(-(q t) * S t - k t * U t + F t)) ≤ 4 * L * V t := by
    intro t
    obtain ⟨u, hu⟩ : ∃ u, u = max (U t) 0 := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, s = max (-S t) 0 := ⟨_, rfl⟩
    have hu0 : 0 ≤ u := hu ▸ le_max_right _ _
    have hs0 : 0 ≤ s := hs ▸ le_max_right _ _
    have hu1 : U t ≤ u := hu ▸ le_max_left _ _
    have hs1 : -S t ≤ s := hs ▸ le_max_left _ _
    have huu : u * U t = u * u := by
      rcases le_total (U t) 0 with h | h
      · rw [hu, max_eq_right h]; simp
      · rw [hu, max_eq_left h]
    have hss : s * S t = -(s * s) := by
      rcases le_total (-S t) 0 with h | h
      · rw [hs, max_eq_right h]; simp
      · rw [hs, max_eq_left h]; ring
    change _ ≤ 4 * L * ((max (U t) 0) ^ 2 + (max (-S t) 0) ^ 2)
    rw [← hu, ← hs]
    have e1 : p t * (u * u) ≤ L * (u * u) := mul_le_mul_of_nonneg_right (hp t) (mul_nonneg hu0 hu0)
    have e2 : -(q t) * (s * s) ≤ L * (s * s) :=
      mul_le_mul_of_nonneg_right (hq t) (mul_nonneg hs0 hs0)
    have e3 : u * b t * (-S t) ≤ u * b t * s := mul_le_mul_of_nonneg_left hs1 (mul_nonneg hu0 (hb t))
    have e4 : s * k t * U t ≤ s * k t * u := mul_le_mul_of_nonneg_left hu1 (mul_nonneg hs0 (hk t))
    have e5 : b t * (u * s) ≤ L * (u * s) := mul_le_mul_of_nonneg_right (hbL t) (mul_nonneg hu0 hs0)
    have e6 : k t * (u * s) ≤ L * (u * s) := mul_le_mul_of_nonneg_right (hkL t) (mul_nonneg hu0 hs0)
    have e7 : 0 ≤ s * F t := mul_nonneg hs0 (hF t)
    have e8 : 0 ≤ L * (u - s) ^ 2 := mul_nonneg hL (sq_nonneg _)
    have i1 : u * (p t * U t - b t * S t) = p t * (u * u) + u * b t * (-S t) := by
      rw [← huu]; ring
    have i2 : s * (-(-(q t) * S t - k t * U t + F t))
        = -(q t) * (s * s) + s * k t * U t - s * F t := by
      have : s * s = -(s * S t) := by rw [hss]; ring
      rw [this]; ring
    nlinarith
  have hanti : Antitone (fun t => V t * Real.exp (-(4 * L) * t)) := by
    refine antitone_of_hasDerivAt_nonpos (f' := fun t =>
      (2 * max (U t) 0 * (p t * U t - b t * S t)
        + 2 * max (-S t) 0 * (-(-(q t) * S t - k t * U t + F t))) * Real.exp (-(4 * L) * t)
        + V t * (Real.exp (-(4 * L) * t) * (-(4 * L)))) ?_ ?_
    · intro t
      refine (hV t).mul ?_
      simpa using ((hasDerivAt_id t).const_mul (-(4 * L))).exp
    · intro t
      have := mul_le_mul_of_nonneg_right (hbd t) (Real.exp_pos (-(4 * L) * t)).le
      change _ ≤ (0 : ℝ)
      linarith
  intro t ht
  have h := hanti ht
  have hz : V t0 = 0 := by
    change (max (U t0) 0) ^ 2 + (max (-S t0) 0) ^ 2 = 0
    rw [max_eq_right h0, max_eq_right (by linarith)]; norm_num
  simp only [hz, zero_mul] at h
  have hVt : V t ≤ 0 := by
    by_contra hc
    exact absurd h (not_le.mpr (mul_pos (not_le.mp hc) (Real.exp_pos _)))
  change (max (U t) 0) ^ 2 + (max (-S t) 0) ^ 2 ≤ 0 at hVt
  have hm : max (U t) 0 = 0 := by
    have := sq_nonneg (max (U t) 0)
    have := sq_nonneg (max (-S t) 0)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
  exact max_eq_right_iff.mp hm

/-- A periodic function with derivative of constant sign has zero derivative. -/
lemma periodic_deriv_zero {f f' : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hper : ∀ t, f (t + T) = f t)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hs : ∀ t, f' t ≤ 0) : ∀ t, f' t = 0 := by
  have hanti : Antitone f := antitone_of_hasDerivAt_nonpos hf hs
  have hp : Function.Periodic f T := hper
  have hconst : ∀ x y, f x = f y := by
    have key : ∀ x y, f x ≤ f y := by
      intro x y
      obtain ⟨n, hn⟩ := exists_nat_ge ((y - x) / T)
      have h1 : y ≤ x + n * T := by
        have := (div_le_iff₀ hT).mp hn
        linarith
      calc f x = f (x + n * T) := (hp.nat_mul n x).symm
        _ ≤ f y := hanti h1
    exact fun x y => le_antisymm (key x y) (key y x)
  intro t
  have hc : HasDerivAt f 0 t := by
    have : f = fun _ => f 0 := funext fun x => hconst x 0
    rw [this]; exact hasDerivAt_const t _
  exact (hf t).unique hc

/-- If `U` is positive at `a` and nonpositive at a later time, it has a zero with nonpositive
derivative. -/
lemma down_crossing {U U' : ℝ → ℝ} (hU : ∀ t, HasDerivAt U (U' t) t) {a c : ℝ}
    (hac : a ≤ c) (ha : 0 < U a) (hc : U c ≤ 0) : ∃ t, U t = 0 ∧ U' t ≤ 0 := by
  have hcont : Continuous U := continuous_iff_continuousAt.mpr fun t => (hU t).continuousAt
  let A : Set ℝ := Set.Icc a c ∩ {t | U t ≤ 0}
  have hA : IsCompact A := isCompact_Icc.inter_right (isClosed_le hcont continuous_const)
  obtain ⟨t, ⟨⟨hat, htc⟩, htU⟩, hmin⟩ := hA.exists_isLeast ⟨c, ⟨hac, le_rfl⟩, hc⟩
  have hpos : ∀ s, a ≤ s → s < t → 0 < U s := by
    intro s has hst
    by_contra hn
    exact absurd (hmin ⟨⟨has, hst.le.trans htc⟩, not_lt.mp hn⟩) (not_le.mpr hst)
  have hat' : a < t := lt_of_le_of_ne hat (by
    rintro rfl
    exact absurd htU (not_le.mpr ha))
  have hev : ∀ᶠ s in nhdsWithin t (Set.Iio t), 0 < U s := by
    filter_upwards [Ioo_mem_nhdsLT hat'] with s hs
    exact hpos s hs.1.le hs.2
  have h0 : U t = 0 := le_antisymm htU
    (ge_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hev.mono fun _ h => h.le))
  refine ⟨t, h0, ?_⟩
  have hsl := ((hasDerivAt_iff_tendsto_slope.mp (hU t)).mono_left
    (nhdsWithin_mono t (show Set.Iio t ⊆ {t}ᶜ from fun s hs => ne_of_lt hs)))
  refine le_of_tendsto hsl ?_
  filter_upwards [hev, self_mem_nhdsWithin] with s hs hst
  rw [slope_def_field, h0]
  exact div_nonpos_of_nonneg_of_nonpos (by linarith) (by
    have : s < t := hst
    linarith)

/-- Bounds for the coefficients of the linear system satisfied by `U` and `S`. -/
lemma coeffs {β2 γ2 δ α2 γ1 α1 β1 ε E M C : ℝ} (hβ : 0 < β2) (hγ : 0 < γ2) (hδ : 0 < δ)
    (hb : 0 < β1) (hbγ : β1 < γ2) (he : 0 < ε)
    (he' : ε * (4 * (β2 + γ2)) < 1) (hc : β1 * β2 ≤ α1 * γ2)
    (hE : 0 < E) (hM : 0 < M) (hM2 : M < 1 / 2) (hC : 0 < C) (hMK : (M + δ) * γ1 < α2) :
    0 < β2 * (1 - 2 * M) + γ2 ∧
    0 ≤ ε ^ 2 * E + 2 * ε ^ 2 * M + ε ^ 3 * (2 - β1 / γ2) + 2 * ε ^ 4 * β1
      - ε ^ 4 * (4 * (β2 * (1 - 2 * M) + γ2) - 2 * β2 * (1 - 2 * M)) ∧
    0 ≤ ε ^ 3 * M * ((M + δ) * (α1 - β1 * β2 / γ2 + β1 * β2 / γ2 * M)
      + C * (α2 - γ1 * (M + δ))) := by
  have h1 : 0 < β2 * (1 - 2 * M) := mul_pos hβ (by linarith)
  refine ⟨by linarith, ?_, ?_⟩
  · have hr : β1 / γ2 < 1 := (div_lt_one hγ).mpr hbγ
    have h2 : 4 * (β2 * (1 - 2 * M) + γ2) - 2 * β2 * (1 - 2 * M) ≤ 4 * (β2 + γ2) := by
      nlinarith [mul_pos hβ hM]
    have h3 : 0 ≤ ε ^ 3 * ((2 - β1 / γ2)
        - ε * (4 * (β2 * (1 - 2 * M) + γ2) - 2 * β2 * (1 - 2 * M))) := by
      refine mul_nonneg (by positivity) ?_
      have := mul_le_mul_of_nonneg_left h2 he.le
      linarith
    have h4 : 0 ≤ ε ^ 2 * E + 2 * ε ^ 2 * M + 2 * ε ^ 4 * β1 := by positivity
    linarith
  · have h2 : β1 * β2 / γ2 ≤ α1 := (div_le_iff₀ hγ).mpr hc
    have h3 : 0 ≤ β1 * β2 / γ2 * M := by positivity
    have h4 : 0 ≤ (M + δ) * (α1 - β1 * β2 / γ2 + β1 * β2 / γ2 * M) :=
      mul_nonneg (by linarith) (by linarith)
    have h5 : 0 ≤ C * (α2 - γ1 * (M + δ)) := mul_nonneg hC.le (by linarith)
    exact mul_nonneg (by positivity) (by linarith)

/-- Explicit radius and parameter bounds under which no such orbit exists. -/
theorem no_orbit {β2 γ2 δ α2 γ1 α1 β1 ε r : ℝ} (hβ : 0 < β2) (hγ : 0 < γ2) (hδ : 0 < δ)
    (hg : 0 < γ1) (hb : 0 < β1) (hbγ : β1 < γ2) (he : 0 < ε)
    (he' : ε * (4 * (β2 + γ2)) < 1) (hc : β1 * β2 ≤ α1 * γ2)
    (hr : r ≤ 1 / 2) (hrK : (r + δ) * γ1 ≤ α2) (γ : ℝ → State)
    (hγo : IsNonConstPeriodicOrbit β2 γ2 δ α2 γ1 α1 β1 ε γ)
    (hcube : ∀ t, InPosCube r (γ t)) : False := by
  obtain ⟨hd, ⟨T, hT, hper⟩, t1, t2, hne⟩ := hγo
  obtain ⟨E, hEd⟩ : ∃ E : ℝ → ℝ, E = fun t => (γ t).1 := ⟨_, rfl⟩
  obtain ⟨M, hMd⟩ : ∃ M : ℝ → ℝ, M = fun t => (γ t).2.1 := ⟨_, rfl⟩
  obtain ⟨C, hCd⟩ : ∃ C : ℝ → ℝ, C = fun t => (γ t).2.2 := ⟨_, rfl⟩
  have hE0 : ∀ t, 0 < E t := fun t => by rw [hEd]; exact (hcube t).1
  have hEr : ∀ t, E t < r := fun t => by rw [hEd]; exact (hcube t).2.1
  have hM0 : ∀ t, 0 < M t := fun t => by rw [hMd]; exact (hcube t).2.2.1
  have hMr : ∀ t, M t < r := fun t => by rw [hMd]; exact (hcube t).2.2.2.1
  have hC0 : ∀ t, 0 < C t := fun t => by rw [hCd]; exact (hcube t).2.2.2.2.1
  have dE : ∀ t, HasDerivAt E (-((M t + δ) * (E t * M t - ε * C t))
      - ε ^ 2 * β1 * E t * (M t + δ)
      + ε ^ 3 * (α2 * C t + α1 * (M t + δ) - γ1 * (M t + δ) * C t)) t := by
    intro t; rw [hEd, hMd, hCd]; exact (hd t).fst
  have dM : ∀ t, HasDerivAt M (-((M t + δ) * (E t * M t - ε * C t))
      + ε ^ 2 * (M t + δ) * (β2 * M t * (1 - M t) - γ2 * C t)) t := by
    intro t; rw [hEd, hMd, hCd]; exact (hd t).snd.fst
  have dC : ∀ t, HasDerivAt C ((M t + δ) * (E t * M t - ε * C t)) t := by
    intro t; rw [hEd, hMd, hCd]; exact (hd t).snd.snd
  have pE : ∀ t, E (t + T) = E t := fun t => by rw [hEd]; simp only [hper t]
  have pM : ∀ t, M (t + T) = M t := fun t => by rw [hMd]; simp only [hper t]
  have pC : ∀ t, C (t + T) = C t := fun t => by rw [hCd]; simp only [hper t]
  have hγeq : ∀ t, γ t = (E t, M t, C t) := fun t => by rw [hEd, hMd, hCd]
  clear hEd hMd hCd hd hcube hper
  -- the two auxiliary functions
  obtain ⟨U, hU⟩ : ∃ U : ℝ → ℝ, U = fun t => β2 * M t * (1 - M t) - γ2 * C t := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ℝ, S = fun t => E t * M t - ε * C t - 2 * ε ^ 2 * U t := ⟨_, rfl⟩
  have eU : ∀ t, U t = β2 * M t * (1 - M t) - γ2 * C t := fun t => by rw [hU]
  have eS : ∀ t, S t = E t * M t - ε * C t - 2 * ε ^ 2 * U t := fun t => by rw [hS]
  obtain ⟨b, hbd⟩ : ∃ b : ℝ → ℝ, b = fun t => β2 * (1 - 2 * M t) + γ2 := ⟨_, rfl⟩
  obtain ⟨k, hkd⟩ : ∃ k : ℝ → ℝ, k = fun t => ε ^ 2 * E t + 2 * ε ^ 2 * M t
      + ε ^ 3 * (2 - β1 / γ2) + 2 * ε ^ 4 * β1
      - ε ^ 4 * (4 * (β2 * (1 - 2 * M t) + γ2) - 2 * β2 * (1 - 2 * M t)) := ⟨_, rfl⟩
  obtain ⟨F, hFd⟩ : ∃ F : ℝ → ℝ, F = fun t => ε ^ 3 * M t *
      ((M t + δ) * (α1 - β1 * β2 / γ2 + β1 * β2 / γ2 * M t)
      + C t * (α2 - γ1 * (M t + δ))) := ⟨_, rfl⟩
  have hco : ∀ t, 0 < b t ∧ 0 ≤ k t ∧ 0 ≤ F t := by
    intro t
    rw [hbd, hkd, hFd]
    refine coeffs hβ hγ hδ hb hbγ he he' hc (hE0 t) (hM0 t) ((hMr t).trans_le hr) (hC0 t) ?_
    refine lt_of_lt_of_le ?_ hrK
    exact mul_lt_mul_of_pos_right (by linarith [hMr t]) hg
  have hgp : ∀ t, 0 < M t + δ := fun t => by linarith [hM0 t]
  have dU0 : ∀ t, HasDerivAt U (β2 * (1 - 2 * M t) * (-((M t + δ) * (E t * M t - ε * C t))
      + ε ^ 2 * (M t + δ) * (β2 * M t * (1 - M t) - γ2 * C t))
      - γ2 * ((M t + δ) * (E t * M t - ε * C t))) t := by
    intro t
    rw [hU]
    exact (((dM t).const_mul β2).mul ((dM t).const_sub 1)).sub ((dC t).const_mul γ2)
      |>.congr_deriv (by ring)
  have dU : ∀ t, HasDerivAt U
      (((M t + δ) * (ε ^ 2 * (β2 * (1 - 2 * M t)) - 2 * ε ^ 2 * b t)) * U t
        - ((M t + δ) * b t) * S t) t := by
    intro t
    refine (dU0 t).congr_deriv ?_
    rw [eS, eU, hbd]; ring
  have dS : ∀ t, HasDerivAt S
      (-((M t + δ) * (M t + E t + ε + ε ^ 2 * β1 - 2 * ε ^ 2 * b t)) * S t
        - ((M t + δ) * k t) * U t + F t) t := by
    intro t
    have h := (((dE t).mul (dM t)).sub ((dC t).const_mul ε)).sub ((dU0 t).const_mul (2 * ε ^ 2))
    rw [hS]
    refine HasDerivAt.congr_deriv h ?_
    simp only [eU, hbd, hkd, hFd]; field_simp; ring
  have dB : ∀ t, HasDerivAt (fun t => M t + C t) (ε ^ 2 * (M t + δ) * U t) t := by
    intro t
    refine ((dM t).add (dC t)).congr_deriv ?_
    rw [eU]; ring
  have pU : ∀ t, U (t + T) = U t := fun t => by rw [eU, eU, pM, pC]
  have pB : ∀ t, (fun t => M t + C t) (t + T) = (fun t => M t + C t) t := fun t => by
    simp only [pM, pC]
  have hge : ∀ t, 0 < ε ^ 2 * (M t + δ) := fun t => mul_pos (by positivity) (hgp t)
  -- `U` cannot be nonpositive throughout
  have caseA : ¬ ∀ t, U t ≤ 0 := by
    intro hneg
    have hz := periodic_deriv_zero hT pB dB fun t =>
      mul_nonpos_of_nonneg_of_nonpos (hge t).le (hneg t)
    have hU0 : ∀ t, U t = 0 := fun t => (mul_eq_zero.mp (hz t)).resolve_left (hge t).ne'
    have hS0 : ∀ t, S t = 0 := by
      intro t
      have h1 : HasDerivAt U 0 t := by
        rw [show U = fun _ => (0 : ℝ) from funext hU0]; exact hasDerivAt_const t _
      have h2 := (dU t).unique h1
      rw [hU0 t, mul_zero, zero_sub, neg_eq_zero] at h2
      exact (mul_eq_zero.mp h2).resolve_left (mul_pos (hgp t) (hco t).1).ne'
    have hW : ∀ t, E t * M t - ε * C t = 0 := fun t => by
      have := eS t; rw [hS0, hU0] at this; linarith
    have cC : ∀ t, C t = C 0 := fun t =>
      is_const_of_deriv_eq_zero (fun t => (dC t).differentiableAt)
        (fun t => by rw [(dC t).deriv, hW t, mul_zero]) t 0
    have cM : ∀ t, M t = M 0 := fun t =>
      is_const_of_deriv_eq_zero (fun t => (dM t).differentiableAt)
        (fun t => by rw [(dM t).deriv, hW t, ← eU t, hU0 t]; ring) t 0
    have cE : ∀ t, E t = E 0 := fun t => by
      have h1 := hW t
      have h2 := hW 0
      rw [cC t, cM t] at h1
      exact mul_right_cancel₀ (hM0 0).ne' (by linarith)
    exact hne (by rw [hγeq, hγeq, cE t1, cM t1, cC t1, cE t2, cM t2, cC t2])
  -- `U` cannot be positive throughout
  have caseB : ¬ ∀ t, 0 < U t := by
    intro hpos
    have hz := periodic_deriv_zero (f := fun t => -(M t + C t)) hT
      (fun t => by simp only [pM, pC]) (fun t => (dB t).neg)
      (fun t => neg_nonpos.mpr (mul_pos (hge t) (hpos t)).le) 0
    exact absurd (neg_eq_zero.mp hz) (mul_pos (hge 0) (hpos 0)).ne'
  simp only [not_forall, not_le, not_lt] at caseA caseB
  obtain ⟨a, ha⟩ := caseA
  obtain ⟨c, hc0⟩ := caseB
  have perU : Function.Periodic U T := pU
  have shift : ∀ x y : ℝ, ∃ z, x ≤ z ∧ U z = U y := by
    intro x y
    obtain ⟨n, hn⟩ := exists_nat_ge ((x - y) / T)
    refine ⟨y + n * T, ?_, perU.nat_mul n y⟩
    have := (div_le_iff₀ hT).mp hn
    linarith
  obtain ⟨c', hac, hc'⟩ := shift a c
  obtain ⟨t0, h0, h0'⟩ := down_crossing dU hac ha (hc'.le.trans hc0)
  have hS0 : 0 ≤ S t0 := by
    rw [h0, mul_zero, zero_sub, neg_nonpos] at h0'
    exact nonneg_of_mul_nonneg_right h0' (mul_pos (hgp t0) (hco t0).1)
  -- uniform bounds on the coefficients
  have hbL : ∀ t, b t ≤ β2 + γ2 := fun t => by
    rw [hbd]; nlinarith [mul_pos hβ (hM0 t)]
  have hgL : ∀ t, M t + δ ≤ 1 + δ := fun t => by linarith [hMr t]
  have hkL : ∀ t, k t ≤ 3 * ε ^ 2 + 2 * ε ^ 3 + 2 * ε ^ 4 * β1 := by
    intro t
    have h1 : 0 < β2 * (1 - 2 * M t) := mul_pos hβ (by linarith [hMr t])
    have h2 : 0 ≤ ε ^ 4 * (4 * (β2 * (1 - 2 * M t) + γ2) - 2 * β2 * (1 - 2 * M t)) :=
      mul_nonneg (by positivity) (by linarith)
    have h3 : 0 ≤ ε ^ 3 * (β1 / γ2) := by positivity
    have h4 : ε ^ 2 * E t ≤ ε ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left (by linarith [hEr t]) (by positivity)
    have h5 : ε ^ 2 * M t ≤ ε ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left (by linarith [hMr t]) (by positivity)
    rw [hkd]; simp only; linarith
  obtain ⟨L, hLd⟩ : ∃ L, L = (1 + δ) * ((β2 + γ2) + 2 * ε ^ 2 * (β2 + γ2)
      + (3 * ε ^ 2 + 2 * ε ^ 3 + 2 * ε ^ 4 * β1)) := ⟨_, rfl⟩
  have bound : ∀ t y : ℝ, y ≤ (β2 + γ2) + 2 * ε ^ 2 * (β2 + γ2)
      + (3 * ε ^ 2 + 2 * ε ^ 3 + 2 * ε ^ 4 * β1) → (M t + δ) * y ≤ L := by
    intro t y hy
    rw [hLd]
    exact (mul_le_mul_of_nonneg_left hy (hgp t).le).trans
      (mul_le_mul_of_nonneg_right (hgL t) (by positivity))
  have hx1 : 0 ≤ 2 * ε ^ 2 * (β2 + γ2) := by positivity
  have hx2 : 0 ≤ 3 * ε ^ 2 + 2 * ε ^ 3 + 2 * ε ^ 4 * β1 := by positivity
  have hx3 : ∀ t, 2 * ε ^ 2 * b t ≤ 2 * ε ^ 2 * (β2 + γ2) := fun t =>
    mul_le_mul_of_nonneg_left (hbL t) (by positivity)
  have hfin := quadrant (L := L) dU dS
    (fun t => (mul_pos (hgp t) (hco t).1).le)
    (fun t => mul_nonneg (hgp t).le (hco t).2.1)
    (fun t => (hco t).2.2)
    (fun t => bound t _ (by
      have h1 : β2 * (1 - 2 * M t) ≤ b t := by rw [hbd]; simp only; linarith
      have h2 : ε ^ 2 * (β2 * (1 - 2 * M t)) ≤ ε ^ 2 * b t :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : 0 ≤ ε ^ 2 * b t := mul_nonneg (by positivity) (hco t).1.le
      linarith))
    (fun t => by
      rw [← mul_neg]
      refine bound t _ ?_
      have h1 : 0 ≤ ε ^ 2 * β1 := by positivity
      linarith [hx3 t, hM0 t, hE0 t])
    (fun t => bound t _ (by linarith [hbL t]))
    (fun t => bound t _ (by linarith [hkL t]))
    h0.le hS0
  obtain ⟨z, hz, hz'⟩ := shift t0 a
  exact absurd (hfin z hz) (not_le.mpr (hz' ▸ ha))

end TumourTrap

theorem OMA.solution : OMA.R_tumour_immune_singular_transcritical_bt_unfolding_R1.H1 := by
  intro β2 γ2 δ α2 γ1 hβ hγ hδ _ hg hK
  have hK' : 0 < α2 / γ1 - δ := by
    have h1 : γ1 * δ < α2 := (lt_div_iff₀ hδ).mp (by linarith)
    have h2 : δ < α2 / γ1 := (lt_div_iff₀ hg).mpr (by linarith)
    linarith
  refine ⟨min (1 / 2) (α2 / γ1 - δ), min γ2 (1 / (4 * (β2 + γ2))),
    lt_min (by norm_num) hK', lt_min hγ (by positivity), ?_⟩
  intro α1 β1 ε _ _ hb hb' he he' hc γ hγo hcube
  refine TumourTrap.no_orbit hβ hγ hδ hg hb (hb'.trans_le (min_le_left _ _)) he ?_ hc
    (min_le_left _ _) ?_ γ hγo hcube
  · exact (lt_div_iff₀ (by positivity)).mp (he'.trans_le (min_le_right _ _))
  · have h := min_le_right (1 / 2) (α2 / γ1 - δ)
    exact (le_div_iff₀ hg).mp (by linarith)
