import OMAStatements.S_mo_222846
import Mathlib

/-!
# Concentration of elliptic functions with prescribed simple zeros

Take the quotient of sigma(z-a) sigma(z+a) by sigma(z-b) sigma(z+b)
and let b approach zero. The same period multiplier occurs above and
below. Each pair of poles is simple but the limiting quotient has a
non-integrable double pole. Hence the L1 norms go to infinity by Fatou.
After normalization the functions converge to zero in measure, their
derivatives at the two fixed zeros go to zero and their reciprocal L1
norms diverge. This uses the ordinary flat metric on C/Λ throughout.
-/

-- Adapted from @apullin, proofs/mo-390388.R1.H2.lean, PR #173744.
-- Only the sigma function and quasi-periodicity prerequisites.
/-!
Parts adapted from Shawn Krisman, A Lean formalization of Waldschmidt's
subgroup theorem with period term for groups with elliptic factors,
https://hexagonmath.org/2611.00170v4,
https://github.com/telaviv/waldschmidt-subgroup-theorem at adcfce9.
The adapted sections are under the Apache License, Version 2.0:
https://www.apache.org/licenses/LICENSE-2.0 .
They were adapted to Lean v4.33.1 and combined into a standalone file.
-/
section Candidate2

-- LSG/Weierstrass/ZetaDef.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# The Weierstrass `ζ` function

For a period pair `L` we define the Weierstrass zeta function as the lattice sum
`ζ(z) = 1/z + Σ'_{ω ≠ 0} (1/(z - ω) + 1/ω + z/ω²)`.

In Lean the term for `ω = 0` is `1/(z - 0) + 1/0 + z/0² = 1/z` (junk value `1/0 = 0`), so we can
sum over the whole lattice.

## Main results
* `LSG.Weierstrass.hasSumLocallyUniformly_zeta`: the series converges locally uniformly on `ℂ`.
* `LSG.Weierstrass.differentiableOn_zeta`: `ζ` is holomorphic off the lattice.
* `LSG.Weierstrass.hasDerivAt_zeta`: `ζ' = -℘` off the lattice.
* `LSG.Weierstrass.zeta_neg`: `ζ` is odd.
-/

open Module Filter
open scoped Topology

noncomputable section FileBody

namespace LSG.Weierstrass

open PeriodPair

variable (L : PeriodPair)

/-- The summand of the Weierstrass `ζ` series: `1/(z - l) + 1/l + z/l²`. For `l = 0` it equals
`1/z`. -/
def zetaSummand (l z : ℂ) : ℂ := 1 / (z - l) + 1 / l + z / l ^ 2

lemma zetaSummand_eq (l z : ℂ) (hl : l ≠ 0) (hz : z ≠ l) :
    zetaSummand l z = z ^ 2 / (l ^ 2 * (z - l)) := by
  have : z - l ≠ 0 := sub_ne_zero.mpr hz
  unfold zetaSummand
  field_simp
  ring

/-- Bound on the summands for `‖z‖ < r ≤ ‖l‖/2`. -/
lemma zetaSummand_bound (r : ℝ) (hr : 0 < r) (z : ℂ) (hz : ‖z‖ < r) (l : ℂ)
    (h : 2 * r ≤ ‖l‖) : ‖zetaSummand l z‖ ≤ 2 * r ^ 2 * ‖l‖ ^ (-3 : ℝ) := by
  have hl0 : 0 < ‖l‖ := by linarith
  have hl : l ≠ 0 := norm_pos_iff.mp hl0
  have hzl : z ≠ l := by rintro rfl; linarith
  have hzl' : ‖l‖ / 2 ≤ ‖z - l‖ := by
    rw [norm_sub_rev]
    have := norm_sub_norm_le l z
    linarith
  rw [zetaSummand_eq l z hl hzl, Real.rpow_neg hl0.le, norm_div, norm_mul, norm_pow, norm_pow]
  have h3 : ‖l‖ ^ (3 : ℝ) = ‖l‖ ^ 3 := by norm_cast
  rw [h3, div_le_iff₀ (mul_pos (by positivity) (by linarith))]
  have hz2 : ‖z‖ ^ 2 ≤ r ^ 2 := by gcongr
  calc ‖z‖ ^ 2 ≤ r ^ 2 := hz2
    _ = 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ * (‖l‖ ^ 2 * (‖l‖ / 2)) := by field_simp
    _ ≤ 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ * (‖l‖ ^ 2 * ‖z - l‖) := by gcongr

/-- The Weierstrass `ζ` function `ζ(z) = 1/z + Σ'_{ω ≠ 0} (1/(z - ω) + 1/ω + z/ω²)`. -/
def zeta (z : ℂ) : ℂ := ∑' l : L.lattice, zetaSummand l z

lemma hasSumLocallyUniformly_zeta :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) ↦ zetaSummand l z) (zeta L) := by
  refine PeriodPair.hasSumLocallyUniformly_aux L (u := fun r l ↦ 2 * r ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ)) _
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro _ h s hs l rfl
  exact zetaSummand_bound r hr s hs l h

lemma hasSum_zeta (z : ℂ) : HasSum (fun l : L.lattice ↦ zetaSummand l z) (zeta L z) :=
  (hasSumLocallyUniformly_zeta L).hasSum

lemma summable_zetaSummand (z : ℂ) : Summable (fun l : L.lattice ↦ zetaSummand l z) :=
  (hasSum_zeta L z).summable

lemma isOpen_compl_coe_lattice : IsOpen (L.latticeᶜ : Set ℂ) :=
  L.isClosed_lattice.isOpen_compl

lemma hasDerivAt_zetaSummand (l x : ℂ) (hxl : x - l ≠ 0) :
    HasDerivAt (zetaSummand l) (-(1 / (x - l) ^ 2 - 1 / l ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℂ ↦ y - l) 1 x := (hasDerivAt_id x).sub_const _
  have h2 : HasDerivAt (fun y : ℂ ↦ 1 / (y - l)) (-(1 : ℂ) / (x - l) ^ 2) x := by
    have hh := h1.inv hxl
    change HasDerivAt (fun y : ℂ => (y - l)⁻¹) (-(1 : ℂ) / (x - l) ^ 2) x at hh
    simpa only [one_div] using hh
  have h3 : HasDerivAt (fun y : ℂ ↦ y / l ^ 2) (1 / l ^ 2) x :=
    (hasDerivAt_id x).div_const _
  have h4 : HasDerivAt (fun y ↦ 1 / (y - l) + 1 / l + y / l ^ 2)
      (-(1 : ℂ) / (x - l) ^ 2 + 0 + 1 / l ^ 2) x :=
    (h2.add (hasDerivAt_const x (1 / l))).add h3
  have : zetaSummand l = fun y ↦ 1 / (y - l) + 1 / l + y / l ^ 2 := rfl
  rw [this]
  convert h4 using 1
  ring

lemma sub_coe_ne_zero {x : ℂ} (hx : x ∉ L.lattice) (l : L.lattice) : x - l ≠ 0 :=
  fun e ↦ hx (by rw [sub_eq_zero.mp e]; exact l.2)

lemma differentiableOn_zetaSummand (l : L.lattice) :
    DifferentiableOn ℂ (zetaSummand l) L.latticeᶜ := fun x hx ↦
  (hasDerivAt_zetaSummand l x (sub_coe_ne_zero L hx l)).differentiableAt.differentiableWithinAt

lemma deriv_zetaSummand (l : L.lattice) (x : ℂ) (hx : x ∉ L.lattice) :
    deriv (zetaSummand l) x = -(1 / (x - l) ^ 2 - 1 / (l : ℂ) ^ 2) :=
  (hasDerivAt_zetaSummand l x (sub_coe_ne_zero L hx l)).deriv

/-- `ζ` is holomorphic off the lattice. -/
lemma differentiableOn_zeta : DifferentiableOn ℂ (zeta L) L.latticeᶜ := by
  refine (hasSumLocallyUniformly_zeta L).hasSumLocallyUniformlyOn.differentiableOn
    (.of_forall fun s ↦ .fun_sum fun i _ ↦ differentiableOn_zetaSummand L i)
    (isOpen_compl_coe_lattice L)

lemma hasSumLocallyUniformly_neg_weierstrassP :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) ↦ -(1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2))
      (fun z ↦ -℘[L] z) := by
  have := PeriodPair.hasSumLocallyUniformly_aux L
    (fun (l : L.lattice) (z : ℂ) ↦ -(1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2))
    (u := fun r l ↦ 10 * r * ‖(l : ℂ)‖ ^ (-3 : ℝ))
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, by
      rintro _ h s hs l rfl
      rw [norm_neg]
      exact PeriodPair.weierstrassP_bound r hr s hs l h⟩
  convert this using 2 with z
  rw [tsum_neg, PeriodPair.weierstrassP]

/-- `ζ' = -℘` off the lattice. -/
lemma eqOn_deriv_zeta : Set.EqOn (deriv (zeta L)) (fun z ↦ -℘[L] z) L.latticeᶜ := by
  refine ((hasSumLocallyUniformly_zeta L).tendstoLocallyUniformlyOn.deriv
    (.of_forall fun s ↦ ?_) (isOpen_compl_coe_lattice L)).unique ?_
  · exact .fun_sum fun i _ ↦ differentiableOn_zetaSummand L i
  · have := (hasSumLocallyUniformly_neg_weierstrassP L).tendstoLocallyUniformlyOn
      (s := L.latticeᶜ)
    refine this.congr ?_
    intro s x hx
    simp only [Function.comp_apply]
    rw [deriv_fun_sum (fun i _ ↦ (differentiableOn_zetaSummand L i x hx).differentiableAt
      ((isOpen_compl_coe_lattice L).mem_nhds hx))]
    exact Finset.sum_congr rfl fun i _ ↦ (deriv_zetaSummand L i x hx).symm

/-- `ζ' = -℘` off the lattice. -/
lemma hasDerivAt_zeta {z : ℂ} (hz : z ∉ L.lattice) : HasDerivAt (zeta L) (-℘[L] z) z := by
  have hd : DifferentiableAt ℂ (zeta L) z :=
    (differentiableOn_zeta L z hz).differentiableAt ((isOpen_compl_coe_lattice L).mem_nhds hz)
  have := hd.hasDerivAt
  rwa [eqOn_deriv_zeta L hz] at this

lemma zetaSummand_neg (l z : ℂ) : zetaSummand (-l) (-z) = -zetaSummand l z := by
  unfold zetaSummand
  have h1 : -z - -l = -(z - l) := by ring
  rw [h1]
  simp only [one_div, inv_neg, neg_sq, neg_div]
  ring

/-- `ζ` is odd. -/
lemma zeta_neg (z : ℂ) : zeta L (-z) = -zeta L z := by
  calc zeta L (-z) = ∑' l : L.lattice, zetaSummand ((Equiv.neg L.lattice l : L.lattice) : ℂ) (-z) :=
        ((Equiv.neg L.lattice).tsum_eq (fun l : L.lattice ↦ zetaSummand (l : ℂ) (-z))).symm
    _ = ∑' l : L.lattice, -zetaSummand (l : ℂ) z := by
        congr 1 with l
        simp only [Equiv.neg_apply, NegMemClass.coe_neg, zetaSummand_neg]
    _ = -zeta L z := tsum_neg

end LSG.Weierstrass

end FileBody
end Candidate2

section Candidate3

-- LSG/Weierstrass/SigmaDef.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# The Weierstrass `σ` function

For a period pair `L` we define the Weierstrass sigma function as the Weierstrass product
`σ(z) = z ∏'_{ω ≠ 0} E(z/ω)`, `E(u) = (1 - u) exp (u + u²/2)`.

In Lean the factor for `ω = 0` is `E(z/0) = E 0 = 1`, so we take the product over the whole
lattice.

## Main results
* `LSG.Weierstrass.differentiable_sigma`: `σ` is entire.
* `LSG.Weierstrass.sigma_eq_zero_iff`: `σ z = 0 ↔ z ∈ L.lattice`.
* `LSG.Weierstrass.sigma_neg`: `σ` is odd.
* `LSG.Weierstrass.hasDerivAt_sigma_zero`: `σ'(0) = 1`.
* `LSG.Weierstrass.logDeriv_sigma`: `σ'/σ = ζ` off the lattice.
* `LSG.Weierstrass.deriv_sigma`: `σ' = ζ σ` off the lattice.
-/

open Module Filter Complex
open scoped Topology

noncomputable section FileBody

namespace LSG.Weierstrass

open PeriodPair

/-! ### The elementary factor -/

/-- Weierstrass' elementary factor of genus two, `E(u) = (1 - u) exp (u + u²/2)`. -/
def weierstrassFactor (u : ℂ) : ℂ := (1 - u) * exp (u + u ^ 2 / 2)

@[simp] lemma weierstrassFactor_zero : weierstrassFactor 0 = 1 := by
  simp [weierstrassFactor]

@[simp] lemma weierstrassFactor_one : weierstrassFactor 1 = 0 := by
  simp [weierstrassFactor]

lemma weierstrassFactor_eq_zero_iff {u : ℂ} : weierstrassFactor u = 0 ↔ u = 1 := by
  rw [weierstrassFactor, mul_eq_zero, sub_eq_zero, or_iff_left (exp_ne_zero _), eq_comm]

lemma differentiable_weierstrassFactor : Differentiable ℂ weierstrassFactor := by
  unfold weierstrassFactor; fun_prop

/-- `E'(u) = -u² exp (u + u²/2)`. -/
lemma hasDerivAt_weierstrassFactor (u : ℂ) :
    HasDerivAt weierstrassFactor (-u ^ 2 * exp (u + u ^ 2 / 2)) u := by
  have h1 : HasDerivAt (fun v : ℂ ↦ v + v ^ 2 / 2) (1 + u) u :=
    ((hasDerivAt_id' u).add ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun v : ℂ ↦ (1 - v) * exp (v + v ^ 2 / 2))
      ((0 - 1) * exp (u + u ^ 2 / 2) + (1 - u) * (exp (u + u ^ 2 / 2) * (1 + u))) u :=
    ((hasDerivAt_const u (1 : ℂ)).sub (hasDerivAt_id' u)).mul h1.cexp
  exact h2.congr_deriv (by ring)

lemma logTaylor_three (z : ℂ) : logTaylor 3 z = z - z ^ 2 / 2 := by
  simp [logTaylor, Finset.sum_range_succ]
  ring

/-- The key estimate `‖E(u) - 1‖ ≤ 2‖u‖³` for `‖u‖ ≤ 1/2`. -/
lemma norm_weierstrassFactor_sub_one_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖weierstrassFactor u - 1‖ ≤ 2 * ‖u‖ ^ 3 := by
  have hu1 : ‖-u‖ < 1 := by rw [norm_neg]; linarith
  have hne : (1 : ℂ) - u ≠ 0 := by
    intro h
    have : u = 1 := by linear_combination -h
    rw [this] at hu; norm_num at hu
  set w := log (1 + -u) - logTaylor (2 + 1) (-u) with hw
  have hwb := norm_log_sub_logTaylor_le 2 hu1
  rw [← hw, norm_neg] at hwb
  have hw' : w = log (1 - u) + (u + u ^ 2 / 2) := by
    rw [hw, show (2 + 1 : ℕ) = 3 from rfl, logTaylor_three, ← sub_eq_add_neg]; ring
  have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hwle : ‖w‖ ≤ ‖u‖ ^ 3 := by
    calc ‖w‖ ≤ ‖u‖ ^ (2 + 1) * (1 - ‖u‖)⁻¹ / (2 + 1) := by exact_mod_cast hwb
      _ ≤ ‖u‖ ^ 3 * 2 / 3 := by
          norm_num
          gcongr
      _ ≤ ‖u‖ ^ 3 := by nlinarith [pow_nonneg (norm_nonneg u) 3]
  have hu3 : ‖u‖ ^ 3 ≤ 1 := by
    calc ‖u‖ ^ 3 ≤ (1 / 2) ^ 3 := by gcongr
      _ ≤ 1 := by norm_num
  have hexp : weierstrassFactor u = exp w := by
    rw [hw', exp_add, exp_log hne, weierstrassFactor]
  rw [hexp]
  calc ‖exp w - 1‖ ≤ 2 * ‖w‖ := norm_exp_sub_one_le (hwle.trans hu3)
    _ ≤ 2 * ‖u‖ ^ 3 := by gcongr

/-! ### Lattice bookkeeping -/

variable (L : PeriodPair)

/-- All but finitely many lattice points have norm at least `R`. -/
lemma eventually_le_norm (R : ℝ) : ∀ᶠ l : L.lattice in cofinite, R ≤ ‖(l : ℂ)‖ := by
  rw [Filter.eventually_cofinite]
  refine (isCompact_iff_finite.mp (isCompact_closedBall (0 : L.lattice) R)).subset ?_
  intro l hl
  simp only [Set.mem_ofPred_eq, not_le] at hl
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact hl.le

lemma summable_norm_rpow_neg_three :
    Summable (fun l : L.lattice ↦ ‖(l : ℂ)‖ ^ (-3 : ℝ)) :=
  ZLattice.summable_norm_rpow _ _ (by simp; norm_num)

/-- Bound on the factors of the product for `‖z‖ ≤ r` and `‖l‖ ≥ 2r`. -/
lemma norm_weierstrassFactor_div_sub_one_le {r : ℝ} (hr : 0 < r) {z l : ℂ} (hz : ‖z‖ ≤ r)
    (hl : 2 * r ≤ ‖l‖) : ‖weierstrassFactor (z / l) - 1‖ ≤ 2 * r ^ 3 * ‖l‖ ^ (-3 : ℝ) := by
  have hl0 : 0 < ‖l‖ := by linarith
  have hzl : ‖z / l‖ ≤ r / ‖l‖ := by rw [norm_div]; gcongr
  have hrl : r / ‖l‖ ≤ 1 / 2 := by rw [div_le_iff₀ hl0]; linarith
  refine (norm_weierstrassFactor_sub_one_le (hzl.trans hrl)).trans ?_
  rw [Real.rpow_neg hl0.le, show ‖l‖ ^ (3 : ℝ) = ‖l‖ ^ 3 by norm_cast]
  calc 2 * ‖z / l‖ ^ 3 ≤ 2 * (r / ‖l‖) ^ 3 := by gcongr
    _ = 2 * r ^ 3 * (‖l‖ ^ 3)⁻¹ := by field_simp

lemma summable_norm_weierstrassFactor_div_sub_one (z : ℂ) :
    Summable (fun l : L.lattice ↦ ‖weierstrassFactor (z / l) - 1‖) := by
  set r := ‖z‖ + 1
  have hr : 0 < r := by positivity
  refine ((summable_norm_rpow_neg_three L).mul_left (2 * r ^ 3)).of_norm_bounded_eventually ?_
  filter_upwards [eventually_le_norm L (2 * r)] with l hl
  rw [norm_norm]
  exact norm_weierstrassFactor_div_sub_one_le hr (by simp [r]) hl

/-! ### The product -/

/-- The product `∏'_{ω} E(z/ω)`, so that `σ(z) = z · sigmaProd L z`. -/
def sigmaProd (z : ℂ) : ℂ := ∏' l : L.lattice, weierstrassFactor (z / l)

/-- The Weierstrass sigma function `σ(z) = z ∏'_{ω ≠ 0} (1 - z/ω) exp (z/ω + z²/(2ω²))`. -/
def sigma (z : ℂ) : ℂ := z * sigmaProd L z

lemma hasProdLocallyUniformlyOn_sigmaProd :
    HasProdLocallyUniformlyOn (fun (l : L.lattice) (z : ℂ) ↦ weierstrassFactor (z / l))
      (sigmaProd L) Set.univ := by
  have key : HasProdLocallyUniformlyOn
      (fun (l : L.lattice) (z : ℂ) ↦ 1 + (weierstrassFactor (z / l) - 1))
      (fun z ↦ ∏' l : L.lattice, (1 + (weierstrassFactor (z / l) - 1))) Set.univ := by
    refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_
    obtain ⟨r₀, hr₀⟩ := hK.isBounded.subset_closedBall 0
    set r := max r₀ 1
    have hr : 0 < r := lt_of_lt_of_le one_pos (le_max_right _ _)
    refine Summable.hasProdUniformlyOn_one_add hK
      ((summable_norm_rpow_neg_three L).mul_left (2 * r ^ 3)) ?_ fun l ↦ ?_
    · filter_upwards [eventually_le_norm L (2 * r)] with l hl x hx
      refine norm_weierstrassFactor_div_sub_one_le hr ?_ hl
      have := hr₀ hx
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    · exact ((differentiable_weierstrassFactor.comp (differentiable_id.div_const _)).sub_const
        _).continuous.continuousOn
  rw [show sigmaProd L = fun z ↦ ∏' l : L.lattice, weierstrassFactor (z / l) from rfl]
  simpa only [add_sub_cancel] using key

/-- The product is entire. -/
lemma differentiable_sigmaProd : Differentiable ℂ (sigmaProd L) := by
  have := (hasProdLocallyUniformlyOn_sigmaProd L).differentiableOn
    (.of_forall fun s ↦ ?_) isOpen_univ
  · exact fun x ↦ (this x (Set.mem_univ x)).differentiableAt (isOpen_univ.mem_nhds trivial)
  · simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (fun i _ ↦
      (differentiable_weierstrassFactor.comp (differentiable_id.div_const _)).differentiableOn)

/-- `σ` is entire. -/
lemma differentiable_sigma : Differentiable ℂ (sigma L) :=
  differentiable_id.mul (differentiable_sigmaProd L)

lemma weierstrassFactor_div_ne_zero {z : ℂ} (hz : z ∉ L.lattice) (l : L.lattice) :
    weierstrassFactor (z / l) ≠ 0 := by
  rw [Ne, weierstrassFactor_eq_zero_iff]
  intro h
  have hl : (l : ℂ) ≠ 0 := by rintro h'; rw [h', div_zero] at h; exact zero_ne_one h
  rw [div_eq_one_iff_eq hl] at h
  exact hz (h ▸ l.2)

lemma sigmaProd_ne_zero {z : ℂ} (hz : z ∉ L.lattice) : sigmaProd L z ≠ 0 := by
  have := tprod_one_add_ne_zero_of_summable
    (f := fun l : L.lattice ↦ weierstrassFactor (z / l) - 1)
    (fun l ↦ by simpa using weierstrassFactor_div_ne_zero L hz l)
    (summable_norm_weierstrassFactor_div_sub_one L z)
  simpa only [add_sub_cancel, sigmaProd] using this

lemma sigmaProd_coe (l : L.lattice) (hl : (l : ℂ) ≠ 0) : sigmaProd L l = 0 :=
  tprod_of_exists_eq_zero ⟨l, by simp [div_self hl]⟩

@[simp] lemma sigmaProd_zero : sigmaProd L 0 = 1 := by
  simp [sigmaProd]

/-- The zeros of `σ` are exactly the lattice points. -/
lemma sigma_eq_zero_iff {z : ℂ} : sigma L z = 0 ↔ z ∈ L.lattice := by
  constructor
  · intro h
    by_contra hz
    have hz0 : z ≠ 0 := fun h0 ↦ hz (h0 ▸ L.lattice.zero_mem)
    exact mul_ne_zero hz0 (sigmaProd_ne_zero L hz) h
  · intro hz
    by_cases hz0 : z = 0
    · simp [sigma, hz0]
    · simp [sigma, sigmaProd_coe L ⟨z, hz⟩ hz0]

lemma sigma_ne_zero {z : ℂ} (hz : z ∉ L.lattice) : sigma L z ≠ 0 :=
  fun h ↦ hz ((sigma_eq_zero_iff L).mp h)

@[simp] lemma sigma_zero : sigma L 0 = 0 := by simp [sigma]

lemma sigma_coe (l : L.lattice) : sigma L l = 0 := (sigma_eq_zero_iff L).mpr l.2

lemma sigmaProd_neg (z : ℂ) : sigmaProd L (-z) = sigmaProd L z := by
  unfold sigmaProd
  rw [← (Equiv.neg L.lattice).tprod_eq]
  congr 1 with l
  simp [neg_div, div_neg]

/-- `σ` is odd. -/
lemma sigma_neg (z : ℂ) : sigma L (-z) = -sigma L z := by
  simp [sigma, sigmaProd_neg]

/-- `σ'(0) = 1`. -/
lemma hasDerivAt_sigma_zero : HasDerivAt (sigma L) 1 0 := by
  have := (hasDerivAt_id' (0 : ℂ)).mul (differentiable_sigmaProd L 0).hasDerivAt
  change HasDerivAt (sigma L) (1 * sigmaProd L 0 + 0 * deriv (sigmaProd L) 0) 0 at this
  simpa using this

lemma deriv_sigma_zero : deriv (sigma L) 0 = 1 := (hasDerivAt_sigma_zero L).deriv

/-! ### Logarithmic derivative -/

lemma hasDerivAt_weierstrassFactor_div (l x : ℂ) :
    HasDerivAt (fun z ↦ weierstrassFactor (z / l))
      (-(x / l) ^ 2 * exp (x / l + (x / l) ^ 2 / 2) * (1 / l)) x := by
  have h := (hasDerivAt_weierstrassFactor (x / l)).comp x ((hasDerivAt_id' x).div_const l)
  exact h

lemma logDeriv_weierstrassFactor_div (l x : ℂ) (hx : x ≠ l) :
    logDeriv (fun z ↦ weierstrassFactor (z / l)) x = if l = 0 then 0 else zetaSummand l x := by
  rw [logDeriv_apply, (hasDerivAt_weierstrassFactor_div l x).deriv]
  split_ifs with hl
  · simp [hl]
  · rw [zetaSummand_eq l x hl hx, weierstrassFactor]
    have h1 : (1 : ℂ) - x / l ≠ 0 := by
      rw [sub_ne_zero, ne_eq, eq_div_iff hl, one_mul]; exact fun h ↦ hx h.symm
    have h2 : x - l ≠ 0 := sub_ne_zero.mpr hx
    have h3 : (1 : ℂ) - x / l = -(x - l) / l := by field_simp; ring
    rw [h3]
    field_simp

lemma summable_logDeriv_weierstrassFactor_div {x : ℂ} (hx : x ∉ L.lattice) :
    Summable fun l : L.lattice ↦ logDeriv (fun z ↦ weierstrassFactor (z / l)) x := by
  have hxl : ∀ l : L.lattice, x ≠ l := fun l h ↦ hx (h ▸ l.2)
  simp_rw [logDeriv_weierstrassFactor_div _ _ (hxl _)]
  refine (summable_zetaSummand L x).congr_cofinite ?_
  filter_upwards [eventually_le_norm L 1] with l hl
  have : (l : ℂ) ≠ 0 := by rintro h; rw [h, norm_zero] at hl; norm_num at hl
  simp [this]

lemma tsum_logDeriv_weierstrassFactor_div {x : ℂ} (hx : x ∉ L.lattice) :
    ∑' l : L.lattice, logDeriv (fun z ↦ weierstrassFactor (z / l)) x = zeta L x - 1 / x := by
  have hxl : ∀ l : L.lattice, x ≠ l := fun l h ↦ hx (h ▸ l.2)
  simp_rw [logDeriv_weierstrassFactor_div _ _ (hxl _)]
  have hs := summable_zetaSummand L x
  have e : ∀ l : L.lattice, (if (l : ℂ) = 0 then 0 else zetaSummand l x) =
      zetaSummand l x - if l = 0 then 1 / x else 0 := by
    intro l
    by_cases hl : l = 0
    · simp [hl, zetaSummand]
    · have : (l : ℂ) ≠ 0 := fun h ↦ hl (Subtype.ext h)
      simp [hl, this]
  simp_rw [e]
  rw [hs.tsum_sub (summable_of_hasFiniteSupport ((Set.finite_singleton 0).subset (by
    intro l hl; by_contra h; simp_all))), tsum_ite_eq]
  rfl

lemma logDeriv_sigmaProd {x : ℂ} (hx : x ∉ L.lattice) :
    logDeriv (sigmaProd L) x = zeta L x - 1 / x := by
  have h := logDeriv_tprod_eq_tsum (isOpen_compl_coe_lattice L) hx
    (f := fun (l : L.lattice) (z : ℂ) ↦ weierstrassFactor (z / l))
    (weierstrassFactor_div_ne_zero L hx)
    (fun l ↦
      (differentiable_weierstrassFactor.comp (differentiable_id.div_const _)).differentiableOn)
    (summable_logDeriv_weierstrassFactor_div L hx)
    ((hasProdLocallyUniformlyOn_sigmaProd L).multipliableLocallyUniformlyOn.mono
      (Set.subset_univ _))
    (sigmaProd_ne_zero L hx)
  rw [← tsum_logDeriv_weierstrassFactor_div L hx, ← h]
  rfl

/-- `σ'/σ = ζ` off the lattice. -/
lemma logDeriv_sigma {x : ℂ} (hx : x ∉ L.lattice) : logDeriv (sigma L) x = zeta L x := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ L.lattice.zero_mem)
  have := logDeriv_mul (f := id) (g := sigmaProd L) x hx0 (sigmaProd_ne_zero L hx)
    differentiableAt_id (differentiable_sigmaProd L x)
  change logDeriv (fun z => id z * sigmaProd L z) x = _
  rw [this, logDeriv_id, logDeriv_sigmaProd L hx]
  ring

/-- `σ' = ζ σ` off the lattice. -/
lemma deriv_sigma {x : ℂ} (hx : x ∉ L.lattice) : deriv (sigma L) x = zeta L x * sigma L x := by
  have := logDeriv_sigma L hx
  rw [logDeriv_apply, div_eq_iff (sigma_ne_zero L hx)] at this
  exact this

end LSG.Weierstrass

end FileBody
end Candidate3

section Candidate4

-- LSG/Weierstrass/SigmaQuasiPeriod.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Quasi-periodicity of `ζ` and `σ`

For `ω` in the period lattice, `ζ(z + ω) - ζ(z)` is a constant `η(ω)` (the quasi-period), since
its derivative `-℘(z + ω) + ℘(z)` vanishes on the connected open set `ℂ ∖ Λ`. Consequently
`σ(z + ω) = c · exp (η(ω) z) σ(z)`, and evaluating at `z = -ω/2` (using that `σ` is odd) gives
`σ(z + ω) = -exp (η(ω) (z + ω/2)) σ(z)` when `ω/2 ∉ Λ`.

## Main results
* `LSG.Weierstrass.eta`: the quasi-period map `η : ℂ → ℂ` (meaningful on the lattice).
* `LSG.Weierstrass.zeta_add_eta`: `ζ(z + ω) = ζ(z) + η(ω)` for `ω ∈ Λ`, `z ∉ Λ`.
* `LSG.Weierstrass.eta_add`: `η` is additive on `Λ`.
* `LSG.Weierstrass.eta_eq_two_mul_zeta_half`: `η(ω) = 2 ζ(ω/2)` if `ω/2 ∉ Λ`.
* `LSG.Weierstrass.sigma_add_of_half_notMem`: `σ(z + ω) = -exp (η(ω) (z + ω/2)) σ(z)` if
  `ω ∈ Λ`, `ω/2 ∉ Λ`.
* `LSG.Weierstrass.sigma_add_ω₁`, `sigma_add_ω₂`: the two basis cases.
-/

open Module Filter Complex
open scoped Topology

noncomputable section FileBody

namespace LSG.Weierstrass

open PeriodPair

variable (L : PeriodPair)

lemma countable_lattice : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := L.latticeEquivProd.injective.countable
  exact Set.countable_coe_iff.mp this

/-- The complement of the lattice is connected. -/
lemma isConnected_compl_lattice : IsConnected (L.lattice : Set ℂ)ᶜ :=
  Set.Countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
    (countable_lattice L)

lemma add_notMem_lattice {z ω : ℂ} (hz : z ∉ L.lattice) (hω : ω ∈ L.lattice) :
    z + ω ∉ L.lattice := fun h ↦ hz ((Submodule.add_mem_iff_left _ hω).mp h)

lemma zero_mem_lattice : (0 : ℂ) ∈ L.lattice := L.lattice.zero_mem

lemma ne_zero_of_notMem_lattice {z : ℂ} (hz : z ∉ L.lattice) : z ≠ 0 :=
  fun h ↦ hz (h ▸ zero_mem_lattice L)

/-- A function on `ℂ ∖ Λ` with vanishing derivative is constant there. -/
lemma eq_of_hasDerivAt_zero {g : ℂ → ℂ} (hg : ∀ z ∉ L.lattice, HasDerivAt g 0 z) {z w : ℂ}
    (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) : g z = g w :=
  (isOpen_compl_coe_lattice L).is_const_of_deriv_eq_zero
    (isConnected_compl_lattice L).isPreconnected
    (fun x hx ↦ (hg x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ (hg x hx).deriv)
    hz hw

/-! ### The quasi-periods of `ζ` -/

/-- The quasi-period `η(ω) = ζ(z + ω) - ζ(z)` (independent of `z ∉ Λ` when `ω ∈ Λ`); we use the
base point `z = ω₁/2`. -/
def eta (ω : ℂ) : ℂ := zeta L (L.ω₁ / 2 + ω) - zeta L (L.ω₁ / 2)

lemma hasDerivAt_zeta_add_sub {ω : ℂ} (hω : ω ∈ L.lattice) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (fun z ↦ zeta L (z + ω) - zeta L z) 0 z := by
  have h1 := (hasDerivAt_zeta L (add_notMem_lattice L hz hω)).comp_add_const z ω
  have h2 : HasDerivAt (fun z ↦ zeta L (z + ω) - zeta L z) (-℘[L] (z + ω) - -℘[L] z) z :=
    h1.sub (hasDerivAt_zeta L hz)
  have hp : ℘[L] (z + ω) = ℘[L] z := L.weierstrassP_add_coe z ⟨ω, hω⟩
  rwa [hp, sub_self] at h2

/-- `ζ(z + ω) = ζ(z) + η(ω)` for `ω ∈ Λ` and `z ∉ Λ`. -/
lemma zeta_add_eta {ω : ℂ} (hω : ω ∈ L.lattice) {z : ℂ} (hz : z ∉ L.lattice) :
    zeta L (z + ω) = zeta L z + eta L ω := by
  have : zeta L (z + ω) - zeta L z = zeta L (L.ω₁ / 2 + ω) - zeta L (L.ω₁ / 2) :=
    eq_of_hasDerivAt_zero L (g := fun z ↦ zeta L (z + ω) - zeta L z)
      (fun x hx ↦ hasDerivAt_zeta_add_sub L hω hx) hz L.ω₁_div_two_notMem_lattice
  rw [eta]
  linear_combination this

@[simp] lemma eta_zero : eta L 0 = 0 := by simp [eta]

/-- `η` is additive on the lattice. -/
lemma eta_add {ω ω' : ℂ} (hω : ω ∈ L.lattice) (hω' : ω' ∈ L.lattice) :
    eta L (ω + ω') = eta L ω + eta L ω' := by
  have h0 := L.ω₁_div_two_notMem_lattice
  have h1 := zeta_add_eta L (add_mem hω hω') h0
  have h2 := zeta_add_eta L hω' (add_notMem_lattice L h0 hω)
  have h3 := zeta_add_eta L hω h0
  rw [← add_assoc, h2, h3] at h1
  linear_combination -h1

lemma eta_neg {ω : ℂ} (hω : ω ∈ L.lattice) : eta L (-ω) = -eta L ω := by
  have := eta_add L hω (neg_mem hω)
  rw [add_neg_cancel, eta_zero] at this
  linear_combination -this

lemma eta_sub {ω ω' : ℂ} (hω : ω ∈ L.lattice) (hω' : ω' ∈ L.lattice) :
    eta L (ω - ω') = eta L ω - eta L ω' := by
  rw [sub_eq_add_neg, eta_add L hω (neg_mem hω'), eta_neg L hω', sub_eq_add_neg]

lemma eta_zsmul {ω : ℂ} (hω : ω ∈ L.lattice) (n : ℤ) : eta L (n * ω) = n * eta L ω := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hn : (n : ℂ) * ω ∈ L.lattice := by
      simpa [zsmul_eq_mul] using L.lattice.smul_mem (n : ℤ) hω
    push_cast at ih ⊢
    rw [add_mul, one_mul, eta_add L hn hω, ih]; ring
  | pred n ih =>
    have hn : (-(n : ℂ)) * ω ∈ L.lattice := by
      simpa [zsmul_eq_mul] using L.lattice.smul_mem (-(n : ℤ)) hω
    push_cast at ih ⊢
    rw [sub_mul, one_mul, eta_sub L hn hω, ih]; ring

/-- `η(ω) = 2 ζ(ω/2)` when `ω/2 ∉ Λ`. -/
lemma eta_eq_two_mul_zeta_half {ω : ℂ} (hω : ω ∈ L.lattice) (hω2 : ω / 2 ∉ L.lattice) :
    eta L ω = 2 * zeta L (ω / 2) := by
  have hm : -(ω / 2) ∉ L.lattice := fun h ↦ hω2 (by simpa using neg_mem h)
  have := zeta_add_eta L hω hm
  rw [show -(ω / 2) + ω = ω / 2 by ring, zeta_neg] at this
  linear_combination -this

/-! ### Quasi-periodicity of `σ` -/

lemma hasDerivAt_sigma (z : ℂ) : HasDerivAt (sigma L) (deriv (sigma L) z) z :=
  (differentiable_sigma L z).hasDerivAt

/-- `σ(z + ω) = c · exp (η(ω) z) · σ(z)` for some constant `c`, for every `ω ∈ Λ`. -/
lemma exists_sigma_add {ω : ℂ} (hω : ω ∈ L.lattice) :
    ∃ c : ℂ, ∀ z, sigma L (z + ω) = c * exp (eta L ω * z) * sigma L z := by
  let G : ℂ → ℂ := fun z ↦ sigma L (z + ω) * exp (-(eta L ω * z)) / sigma L z
  have hG : ∀ z ∉ L.lattice, HasDerivAt G 0 z := by
    intro z hz
    have hz' := add_notMem_lattice L hz hω
    have h1 := (hasDerivAt_sigma L (z + ω)).comp_add_const z ω
    have h2 : HasDerivAt (fun z ↦ exp (-(eta L ω * z))) (exp (-(eta L ω * z)) * -(eta L ω * 1))
        z := ((hasDerivAt_id' z).const_mul (eta L ω)).neg.cexp
    have h3 := (h1.mul h2).div (hasDerivAt_sigma L z) (sigma_ne_zero L hz)
    refine h3.congr_deriv ?_
    rw [deriv_sigma L hz', deriv_sigma L hz, zeta_add_eta L hω hz]
    simp only [Pi.mul_apply]
    ring
  refine ⟨G (L.ω₁ / 2), fun z ↦ ?_⟩
  by_cases hz : z ∈ L.lattice
  · rw [sigma_coe L ⟨z, hz⟩, sigma_coe L ⟨z + ω, add_mem hz hω⟩, mul_zero]
  · have := eq_of_hasDerivAt_zero L hG hz L.ω₁_div_two_notMem_lattice
    have h1 := sigma_ne_zero L hz
    have h2 : exp (-(eta L ω * z)) * exp (eta L ω * z) = 1 := by rw [← exp_add]; simp
    have h3 : sigma L (z + ω) * exp (-(eta L ω * z)) = G (L.ω₁ / 2) * sigma L z := by
      rw [← this]; simp only [G]; rw [div_mul_cancel₀ _ h1]
    calc sigma L (z + ω) = sigma L (z + ω) * (exp (-(eta L ω * z)) * exp (eta L ω * z)) := by
          rw [h2, mul_one]
      _ = (sigma L (z + ω) * exp (-(eta L ω * z))) * exp (eta L ω * z) := by ring
      _ = _ := by rw [h3]; ring

/-- `σ(z + ω) = -exp (η(ω) (z + ω/2)) σ(z)` for `ω ∈ Λ` with `ω/2 ∉ Λ`. -/
lemma sigma_add_of_half_notMem {ω : ℂ} (hω : ω ∈ L.lattice) (hω2 : ω / 2 ∉ L.lattice) (z : ℂ) :
    sigma L (z + ω) = -exp (eta L ω * (z + ω / 2)) * sigma L z := by
  obtain ⟨c, hc⟩ := exists_sigma_add L hω
  set e := eta L ω
  have hs := sigma_ne_zero L hω2
  have h := hc (-(ω / 2))
  rw [show -(ω / 2) + ω = ω / 2 by ring, sigma_neg] at h
  have he : exp (e * -(ω / 2)) * exp (e * (ω / 2)) = 1 := by rw [← exp_add]; ring_nf; simp
  have hce : c * exp (e * -(ω / 2)) = -1 := by
    have : sigma L (ω / 2) * (c * exp (e * -(ω / 2)) + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hs
    · linear_combination h'
  have hc' : c = -exp (e * (ω / 2)) := by linear_combination exp (e * (ω / 2)) * hce - c * he
  rw [hc z, hc', mul_add, exp_add]
  ring

lemma sigma_add_ω₁ (z : ℂ) :
    sigma L (z + L.ω₁) = -exp (eta L L.ω₁ * (z + L.ω₁ / 2)) * sigma L z :=
  sigma_add_of_half_notMem L L.ω₁_mem_lattice L.ω₁_div_two_notMem_lattice z

lemma sigma_add_ω₂ (z : ℂ) :
    sigma L (z + L.ω₂) = -exp (eta L L.ω₂ * (z + L.ω₂ / 2)) * sigma L z :=
  sigma_add_of_half_notMem L L.ω₂_mem_lattice L.ω₂_div_two_notMem_lattice z

/-- The inverse form: `σ(z - ω) = -exp (-η(ω) (z - ω/2)) σ(z)` for `ω ∈ Λ`, `ω/2 ∉ Λ`. -/
lemma sigma_sub_of_half_notMem {ω : ℂ} (hω : ω ∈ L.lattice) (hω2 : ω / 2 ∉ L.lattice) (z : ℂ) :
    sigma L (z - ω) = -exp (-(eta L ω * (z - ω / 2))) * sigma L z := by
  have h := sigma_add_of_half_notMem L hω hω2 (z - ω)
  rw [sub_add_cancel, show z - ω + ω / 2 = z - ω / 2 by ring] at h
  have : exp (-(eta L ω * (z - ω / 2))) * exp (eta L ω * (z - ω / 2)) = 1 := by
    rw [← exp_add]; simp
  linear_combination exp (-(eta L ω * (z - ω / 2))) * h - sigma L (z - ω) * this

end LSG.Weierstrass

end FileBody
end Candidate4
section Candidate12

-- LSG/Weierstrass/SigmaSign.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Quasi-periodicity of `σ` for every period

For every `ω ∈ Λ`,
`σ(z + ω) = ε(ω) · exp (η(ω) (z + ω/2)) · σ(z)`, with `ε(ω) = 1` if `ω/2 ∈ Λ` and `ε(ω) = -1`
otherwise.

The case `ω/2 ∉ Λ` is `sigma_add_of_half_notMem`. If `ω/2 ∈ Λ`, apply the formula for `ω/2`
twice (the signs cancel); the recursion terminates by strong induction on `|m| + |n|`,
`ω = m ω₁ + n ω₂`. No use of Legendre's relation is needed.

As a consequence the zeros of `σ` are simple: `σ'(ω) = ε(ω) exp (η(ω) ω/2) ≠ 0` for `ω ∈ Λ`.
-/

open Module Filter Complex
open scoped Topology

noncomputable section FileBody

namespace LSG.Weierstrass

open PeriodPair

variable (L : PeriodPair)

open scoped Classical in
/-- The sign `ε(ω)` in the quasi-periodicity of `σ`: `1` if `ω/2 ∈ Λ`, `-1` otherwise. -/
def sigmaSign (ω : ℂ) : ℂ := if ω / 2 ∈ L.lattice then 1 else -1

lemma sigmaSign_sq (ω : ℂ) : sigmaSign L ω ^ 2 = 1 := by
  unfold sigmaSign; split_ifs <;> norm_num

lemma sigmaSign_ne_zero (ω : ℂ) : sigmaSign L ω ≠ 0 := by
  unfold sigmaSign; split_ifs <;> norm_num

lemma sigmaSign_of_half_notMem {ω : ℂ} (h : ω / 2 ∉ L.lattice) : sigmaSign L ω = -1 := by
  simp [sigmaSign, h]

lemma sigmaSign_of_half_mem {ω : ℂ} (h : ω / 2 ∈ L.lattice) : sigmaSign L ω = 1 := by
  simp [sigmaSign, h]

/-- The doubling step: the formula for `ω'` implies the formula for `2ω'`. -/
lemma sigma_add_two_mul {ω' : ℂ} (hω' : ω' ∈ L.lattice)
    (ih : ∀ z, sigma L (z + ω') = sigmaSign L ω' * exp (eta L ω' * (z + ω' / 2)) * sigma L z)
    (z : ℂ) :
    sigma L (z + 2 * ω') = sigmaSign L (2 * ω') * exp (eta L (2 * ω') * (z + 2 * ω' / 2)) *
      sigma L z := by
  have h2 : (2 * ω') / 2 ∈ L.lattice := by simpa using hω'
  rw [sigmaSign_of_half_mem L h2, two_mul ω', eta_add L hω' hω',
    show z + (ω' + ω') = (z + ω') + ω' by ring, ih, ih]
  have hs := sigmaSign_sq L ω'
  have e : exp (eta L ω' * (z + ω' + ω' / 2)) * exp (eta L ω' * (z + ω' / 2)) =
      exp ((eta L ω' + eta L ω') * (z + (ω' + ω') / 2)) := by
    rw [← exp_add]; ring_nf
  linear_combination (exp (eta L ω' * (z + ω' + ω' / 2)) * exp (eta L ω' * (z + ω' / 2)) *
    sigma L z) * hs + sigma L z * e

/-- **Quasi-periodicity of `σ`.** For every `ω ∈ Λ`,
`σ(z + ω) = ε(ω) · exp (η(ω) (z + ω/2)) · σ(z)`. -/
theorem sigma_add {ω : ℂ} (hω : ω ∈ L.lattice) (z : ℂ) :
    sigma L (z + ω) = sigmaSign L ω * exp (eta L ω * (z + ω / 2)) * sigma L z := by
  obtain ⟨m, n, rfl⟩ := mem_lattice.mp hω
  revert z
  induction h : m.natAbs + n.natAbs using Nat.strong_induction_on generalizing m n with
  | _ N ih =>
  intro z
  by_cases h2 : ((m : ℂ) * L.ω₁ + n * L.ω₂) / 2 ∈ L.lattice
  · obtain ⟨m', n', hmn⟩ := mem_lattice.mp h2
    -- coordinates of `ω/2` are half those of `ω`
    have hind := LinearIndependent.pair_iff.mp L.indep ((2 * m' - m : ℤ) : ℝ)
      ((2 * n' - n : ℤ) : ℝ) (by
        simp only [Complex.real_smul]
        push_cast
        linear_combination 2 * hmn)
    have hm : 2 * m' = m := by have := Int.cast_eq_zero.mp hind.1; omega
    have hn : 2 * n' = n := by have := Int.cast_eq_zero.mp hind.2; omega
    by_cases h0 : N = 0
    · have hm0 : m = 0 := by omega
      have hn0 : n = 0 := by omega
      subst hm0 hn0
      simp [sigmaSign]
    · have hlt : m'.natAbs + n'.natAbs < N := by omega
      have ih' := ih _ hlt m' n' (by rw [hmn]; exact h2) rfl
      have e : (m : ℂ) * L.ω₁ + n * L.ω₂ = 2 * ((m' : ℂ) * L.ω₁ + n' * L.ω₂) := by
        rw [← hm, ← hn]; push_cast; ring
      rw [e]
      exact sigma_add_two_mul L (by rw [hmn]; exact h2) ih' z
  · rw [sigmaSign_of_half_notMem L h2, sigma_add_of_half_notMem L hω h2 z]
    ring

/-- `σ'(ω) = ε(ω) exp (η(ω) ω/2)` for `ω ∈ Λ`. -/
lemma deriv_sigma_of_mem {ω : ℂ} (hω : ω ∈ L.lattice) :
    deriv (sigma L) ω = sigmaSign L ω * exp (eta L ω * (ω / 2)) := by
  have h1 : HasDerivAt (fun z ↦ sigma L (z + ω)) (deriv (sigma L) (0 + ω)) 0 :=
    (differentiable_sigma L (0 + ω)).hasDerivAt.comp_add_const 0 ω
  have hE : HasDerivAt (fun z ↦ exp (eta L ω * (z + ω / 2)))
      (exp (eta L ω * (0 + ω / 2)) * (eta L ω * 1)) 0 :=
    (((hasDerivAt_id' (0 : ℂ)).add_const (ω / 2)).const_mul (eta L ω)).cexp
  have h2 := ((hasDerivAt_const (0 : ℂ) (sigmaSign L ω)).mul hE).mul (hasDerivAt_sigma_zero L)
  have h3 : HasDerivAt (fun z ↦ sigma L (z + ω)) (((0 * exp (eta L ω * (0 + ω / 2)) +
      sigmaSign L ω * (exp (eta L ω * (0 + ω / 2)) * (eta L ω * 1))) * sigma L 0 +
      sigmaSign L ω * exp (eta L ω * (0 + ω / 2)) * 1)) 0 := by
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    exact sigma_add L hω z
  have := h1.unique h3
  rw [zero_add] at this
  rw [this, sigma_zero, zero_add]
  ring

/-- The zeros of `σ` are simple. -/
lemma deriv_sigma_ne_zero_of_mem {ω : ℂ} (hω : ω ∈ L.lattice) : deriv (sigma L) ω ≠ 0 := by
  rw [deriv_sigma_of_mem L hω]
  exact mul_ne_zero (sigmaSign_ne_zero L ω) (exp_ne_zero _)

end LSG.Weierstrass

end FileBody
end Candidate12

namespace FixedZeros
open PeriodPair LSG.Weierstrass Filter Complex MeasureTheory Set Metric
open scoped Topology ENNReal
noncomputable section

lemma simple_kernel (x : ℂ) {K : Set ℂ} (hk : IsCompact K) :
    IntegrableOn (fun z => (z-x)⁻¹) K := by
  have h : LocallyIntegrable (fun z : ℂ => z⁻¹) :=
    locallyIntegrable_of_norm_le_rpow (by simp) (by norm_num : (1:ℝ) < Module.finrank ℝ ℂ)
      (C := 1) (Eventually.of_forall fun z => by simp [Real.rpow_neg_one]) (by fun_prop)
  have hp := measurePreserving_sub_right (volume : Measure ℂ) x
  have he : MeasurableEmbedding (fun z : ℂ => z-x) :=
    (Homeomorph.subRight x).measurableEmbedding
  have hi := h.integrableOn_isCompact (hk.image (show Continuous (fun z : ℂ => z-x) by fun_prop))
  exact ((hp.integrableOn_comp_preimage he).mpr hi).mono_set (subset_preimage_image _ _)

lemma double_kernel {r : ℝ} (hr : 0 < r) :
    ¬ IntegrableOn (fun z : ℂ => (z^2)⁻¹) (ball 0 r) := by
  intro hi
  have h : IntegrableOn (fun z : ℂ => (‖z‖^2)⁻¹) (ball 0 r) := by
    simpa only [norm_inv,norm_pow] using! hi.norm
  have a := (integrableOn_fun_norm_addHaar (volume : Measure ℂ)
    (f := fun t : ℝ => (t^2)⁻¹)).mp h
  have b : IntegrableOn (fun t : ℝ => t^(-(1:ℝ))) (Ioo 0 r) := by
    apply a.congr_fun _ measurableSet_Ioo
    intro t ht
    have p : 0 < t := ht.1
    dsimp only
    rw [Real.rpow_neg_one]
    norm_num
    field_simp
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff hr).mp b
  linarith

lemma smooth_slope {f : ℂ → ℂ} (h : Differentiable ℂ f) (x : ℂ) :
    Continuous (dslope f x) := by
  have a : Differentiable ℂ (dslope f x) := by
    rw [←differentiableOn_univ,Complex.differentiableOn_dslope univ_mem]
    exact h.differentiableOn
  exact a.continuous

lemma factor {f : ℂ → ℂ} {x : ℂ} (h : f x = 0) (z : ℂ) :
    f z = (z-x)*dslope f x z := by
  by_cases e : z = x
  · simp [e,h]
  rw [dslope_of_ne _ e,slope_def_field,h,sub_zero,mul_div_cancel₀ _ (sub_ne_zero.mpr e)]

lemma integrable_ratio {f g : ℂ → ℂ} (df : Differentiable ℂ f) (dg : Differentiable ℂ g)
    (s : ∀ z, g z = 0 → deriv g z ≠ 0) : LocallyIntegrable (f/g) := by
  intro x
  by_cases h : g x = 0
  · have d := smooth_slope dg x
    have ne : dslope g x x ≠ 0 := by rw [dslope_same]; exact s x h
    obtain ⟨r,hr,u⟩ := nhds_basis_closedBall.mem_iff.mp
      (d.continuousAt.eventually_ne ne : ∀ᶠ z in 𝓝 x, dslope g x z ≠ 0)
    refine ⟨closedBall x r,closedBall_mem_nhds x hr,?_⟩
    have hc : ContinuousOn (fun z => f z / dslope g x z) (closedBall x r) :=
      df.continuous.continuousOn.div d.continuousOn fun _ hz => u hz
    apply ((simple_kernel x (isCompact_closedBall x r)).mul_continuousOn hc
      (isCompact_closedBall x r)).congr_fun _ measurableSet_closedBall
    intro z _
    rw [Pi.div_apply,factor h z]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · obtain ⟨r,hr,u⟩ := nhds_basis_closedBall.mem_iff.mp
      (dg.continuous.continuousAt.eventually_ne h : ∀ᶠ z in 𝓝 x, g z ≠ 0)
    refine ⟨closedBall x r,closedBall_mem_nhds x hr,?_⟩
    exact (df.continuous.continuousOn.div dg.continuous.continuousOn
      fun _ hz => u hz).integrableOn_compact (isCompact_closedBall _ _)

end
end FixedZeros

namespace FixedZeros
open PeriodPair LSG.Weierstrass Filter Complex MeasureTheory Set Metric
open scoped Topology ENNReal
noncomputable section

variable (L : PeriodPair)

/-- The logarithmic quasi-periods of the two translated factors cancel
between numerator and denominator. -/
def pair (a z : ℂ) : ℂ := sigma L (z-a) * sigma L (z+a)

lemma pd (a : ℂ) : Differentiable ℂ (pair L a) :=
  ((differentiable_sigma L).comp (differentiable_id.sub_const a)).mul
    ((differentiable_sigma L).comp (differentiable_id.add_const a))

lemma pz (a z : ℂ) : pair L a z = 0 ↔ z-a ∈ L.lattice ∨ z+a ∈ L.lattice := by
  rw [pair,mul_eq_zero,sigma_eq_zero_iff,sigma_eq_zero_iff]

lemma simple {a : ℂ} (ha : 2*a ∉ L.lattice) (z : ℂ) (hz : pair L a z = 0) :
    deriv (pair L a) z ≠ 0 := by
  have u : HasDerivAt (fun y => sigma L (y-a)) (deriv (sigma L) (z-a)) z := by
    simpa using! (hasDerivAt_sigma L (z-a)).comp z ((hasDerivAt_id' z).sub_const a)
  have v : HasDerivAt (fun y => sigma L (y+a)) (deriv (sigma L) (z+a)) z := by
    simpa using! (hasDerivAt_sigma L (z+a)).comp z ((hasDerivAt_id' z).add_const a)
  have bad (g : z-a ∈ L.lattice) (f : z+a ∈ L.lattice) : False := by
    apply ha
    rw [show 2*a=z+a-(z-a) by ring]
    exact L.lattice.sub_mem f g
  unfold pair
  rw [(u.fun_mul v).deriv]
  rcases (pz L a z).mp hz with h|h
  · rw [(sigma_eq_zero_iff L).mpr h,zero_mul,add_zero]
    exact mul_ne_zero (deriv_sigma_ne_zero_of_mem L h) (sigma_ne_zero L (bad h))
  · rw [(sigma_eq_zero_iff L).mpr h,mul_zero,zero_add]
    exact mul_ne_zero (sigma_ne_zero L (fun g => bad g h)) (deriv_sigma_ne_zero_of_mem L h)

lemma quasi (a z : ℂ) {w : ℂ} (hw : w ∈ L.lattice) :
    pair L a (z+w) = exp (LSG.Weierstrass.eta L w * (2*z+w)) * pair L a z := by
  unfold pair
  rw [show z+w-a=z-a+w by ring,show z+w+a=z+a+w by ring,
    sigma_add L hw,sigma_add L hw]
  have e : exp (LSG.Weierstrass.eta L w * (2*z+w)) =
      exp (LSG.Weierstrass.eta L w * (z-a+w/2)) *
        exp (LSG.Weierstrass.eta L w * (z+a+w/2)) := by
    rw [←exp_add]
    congr 1
    ring
  rw [e]
  linear_combination
    (exp (LSG.Weierstrass.eta L w * (z-a+w/2))*sigma L (z-a)*
      exp (LSG.Weierstrass.eta L w * (z+a+w/2))*sigma L (z+a)) * sigmaSign_sq L w

lemma per (a b : ℂ) {w : ℂ} (hw : w ∈ L.lattice) :
    Function.Periodic (pair L a / pair L b) w := by
  intro z
  rw [Pi.div_apply,Pi.div_apply,quasi L a z hw,quasi L b z hw,
    mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

lemma vanish_ae (a : ℂ) {K : Set ℂ} : ∀ᵐ z ∂volume.restrict K, pair L a z ≠ 0 := by
  apply ae_restrict_of_ae
  rw [ae_iff]
  have u := (countable_lattice L).preimage (show Function.Injective (fun z : ℂ => z-a)
    from fun _ _ h => sub_left_injective h)
  have v := (countable_lattice L).preimage (show Function.Injective (fun z : ℂ => z+a)
    from fun _ _ h => add_right_cancel h)
  apply measure_mono_null _ ((u.union v).measure_zero volume)
  intro z hz
  exact (pz L a z).mp (not_not.mp hz)

end
end FixedZeros

namespace FixedZeros
open PeriodPair LSG.Weierstrass Filter Complex MeasureTheory Set Metric OMA.S_mo_222846
open scoped Topology ENNReal
noncomputable section

lemma diverge {K : Set ℂ} {f : ℕ → ℂ → ℂ} (integral : ∀ n, IntegrableOn (f n) K)
    {g : ℂ → ℝ≥0∞} (big : (∫⁻ z in K, g z) = ∞)
    (lim : ∀ᵐ z ∂volume.restrict K, Tendsto (fun n => ‖f n z‖ₑ) atTop (𝓝 (g z))) :
    Tendsto (fun n => mass K (f n)) atTop atTop := by
  have eq : (∫⁻ z in K, liminf (fun n => ‖f n z‖ₑ) atTop) = ∞ := by
    rw [←big]
    exact lintegral_congr_ae (lim.mono fun z h => h.liminf_eq)
  have h := lintegral_liminf_le' (μ := volume.restrict K) (u := atTop)
    (f := fun n z => ‖f n z‖ₑ)
    (fun n => (integral n).aestronglyMeasurable.aemeasurable.enorm)
  rw [eq] at h
  apply Filter.tendsto_atTop.2
  intro r
  filter_upwards [eventually_lt_of_lt_liminf
    (lt_of_lt_of_le (ENNReal.ofReal_lt_top (r := r)) h)] with n hn
  rw [←ofReal_integral_norm_eq_lintegral_enorm (integral n)] at hn
  exact (lt_of_not_ge (fun e => (not_lt_of_ge (ENNReal.ofReal_le_ofReal e)) hn)).le

variable (L : PeriodPair)

lemma at_zero {a : ℂ} (ha : 2*a ∉ L.lattice) : pair L a 0 ≠ 0 := by
  have h : a ∉ L.lattice := fun g => ha (by rw [two_mul];exact L.lattice.add_mem g g)
  rw [Ne,pz,zero_sub,zero_add]
  exact fun e => Or.elim e (fun n => h (by simpa using L.lattice.neg_mem n)) h

lemma double {a : ℂ} (ha : 2*a ∉ L.lattice) {K : Set ℂ} (hk : K ∈ 𝓝 (0:ℂ)) :
    ¬ IntegrableOn (pair L a / pair L 0) K := by
  intro hi
  have h := smooth_slope (differentiable_sigma L) 0
  have d : dslope (sigma L) 0 0 ≠ 0 := by rw [dslope_same,deriv_sigma_zero];exact one_ne_zero
  obtain ⟨r,hr,u⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hk (inter_mem ((pd L a).continuous.continuousAt.eventually_ne (at_zero L ha))
      (h.continuousAt.eventually_ne d)))
  have c : ContinuousOn (fun z => (dslope (sigma L) 0 z)^2 / pair L a z) (closedBall 0 r) :=
    (h.pow 2).continuousOn.div (pd L a).continuous.continuousOn fun _ hz => (u hz).2.1
  have m := (hi.mono_set (show closedBall 0 r ⊆ K from fun _ hz => (u hz).1)).mul_continuousOn c
    (isCompact_closedBall _ _)
  apply double_kernel hr
  apply (m.mono_set ball_subset_closedBall).congr_fun _ measurableSet_ball
  intro z hz
  have h₁ : pair L a z ≠ 0 := (u (ball_subset_closedBall hz)).2.1
  have h₂ : dslope (sigma L) 0 z ≠ 0 := (u (ball_subset_closedBall hz)).2.2
  have eq : pair L 0 z = z^2 * (dslope (sigma L) 0 z)^2 := by
    rw [pair,sub_zero,add_zero,factor (sigma_zero L) z,sub_zero]
    ring
  dsimp only
  rw [Pi.div_apply,eq]
  by_cases nz : z = 0
  · simp [nz]
  field_simp

lemma grow {a : ℂ} (ha : 2*a ∉ L.lattice) {K : Set ℂ} (hk : IsCompact K)
    (h₀ : K ∈ 𝓝 (0:ℂ)) {b : ℕ → ℂ} (hb : ∀ n, 2*b n ∉ L.lattice)
    (lim : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => mass K (pair L a / pair L (b n))) atTop atTop := by
  have I (n : ℕ) : IntegrableOn (pair L a / pair L (b n)) K :=
    (integrable_ratio (pd L a) (pd L _) (simple L (hb n))).integrableOn_isCompact hk
  have mm : AEStronglyMeasurable (pair L a / pair L 0) (volume.restrict K) :=
    ((pd L a).continuous.measurable.div (pd L 0).continuous.measurable).aestronglyMeasurable
  have e : (∫⁻ z in K, ‖(pair L a / pair L 0) z‖ₑ) = ∞ := by
    by_contra h
    exact double L ha h₀ ⟨mm,lt_top_iff_ne_top.mpr h⟩
  apply diverge I e
  filter_upwards [vanish_ae L 0 (K := K)] with z hz
  have c : Continuous (fun u => pair L u z) := by
    have hs := (differentiable_sigma L).continuous
    unfold pair
    fun_prop
  exact (tendsto_const_nhds.div ((c.tendsto 0).comp lim) hz).enorm

end
end FixedZeros

namespace FixedZeros
open PeriodPair LSG.Weierstrass Filter Complex MeasureTheory Set Metric OMA.S_mo_222846
open scoped Topology ENNReal
noncomputable section

variable (L : PeriodPair)

lemma separation {a : ℂ} (ha : 2*a ∉ L.lattice) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ L.lattice, δ ≤ dist a (-a+w) := by
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp (L.isClosed_lattice.isOpen_compl.mem_nhds ha)
  refine ⟨δ,hδ,fun w hw => le_of_not_gt fun h => ?_⟩
  have x : w ∈ ball (2*a) δ := by
    rw [mem_ball,dist_comm,dist_eq_norm,show 2*a-w=a-(-a+w) by ring,←dist_eq_norm]
    exact h
  exact hs x hw

lemma disjoint {a b : ℂ} (h : pair L a b ≠ 0) {z : ℂ} (hz : pair L a z = 0) :
    pair L b z ≠ 0 := by
  intro g
  apply h
  rw [pz]
  rcases (pz L a z).mp hz with i|i <;> rcases (pz L b z).mp g with j|j
  · left; rw [show b-a = (z-a)-(z-b) by ring];exact L.lattice.sub_mem i j
  · right; rw [show b+a = (z+b)-(z-a) by ring];exact L.lattice.sub_mem j i
  · right; rw [show b+a = (z+a)-(z-b) by ring];exact L.lattice.sub_mem i j
  · left; rw [show b-a = (z+b)-(z+a) by ring];exact L.lattice.sub_mem j i

lemma poles {a : ℂ} (ha : 2*a ∉ L.lattice) :
    ∃ b : ℕ → ℂ, Tendsto b atTop (𝓝 0) ∧
      ∀ n, 2*b n ∉ L.lattice ∧ pair L a (b n) ≠ 0 := by
  obtain ⟨v,hv⟩ := exists_seq_tendsto (𝓝[≠] (0:ℂ))
  have nz := hv.eventually self_mem_nhdsWithin
  have lim := hv.mono_right nhdsWithin_le_nhds
  have d : Tendsto (fun n => 2*v n) atTop (𝓝 0) := by simpa using lim.const_mul 2
  have res : ∀ᶠ n in atTop, 2*v n ∉ L.lattice ∧ pair L a (v n) ≠ 0 := by
    filter_upwards [d.eventually (L.compl_lattice_sdiff_singleton_mem_nhds 0),nz,
      lim.eventually ((pd L a).continuous.continuousAt.eventually_ne (at_zero L ha))] with n h j k
    exact ⟨fun e => h ⟨e,mul_ne_zero two_ne_zero j⟩,k⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 res
  exact ⟨fun n => v (n+N),lim.comp (tendsto_add_atTop_nat N),fun n => hN _ (Nat.le_add_left N n)⟩

lemma posK {K : Set ℂ} (hk : K ∈ 𝓝 (0:ℂ)) : 0 < (volume.restrict K) univ := by
  rw [Measure.restrict_apply_univ]
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hk
  exact (measure_ball_pos volume 0 hr).trans_le (measure_mono hs)

lemma positive {K : Set ℂ} (hk : K ∈ 𝓝 (0:ℂ)) {a b : ℂ}
    (h : IntegrableOn (pair L a / pair L b) K) : 0 < mass K (pair L a / pair L b) := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => norm_nonneg _) h.norm).mpr
  apply (posK hk).trans_le
  apply measure_mono_ae
  filter_upwards [vanish_ae L a (K := K),vanish_ae L b (K := K)] with z x y
  exact fun _ => norm_ne_zero_iff.mpr (div_ne_zero x y)

end
end FixedZeros

namespace FixedZeros
open PeriodPair LSG.Weierstrass Filter Complex MeasureTheory Set Metric OMA.S_mo_222846
open scoped Topology ENNReal
noncomputable section

variable (L : PeriodPair)

def numer (a c : ℂ) (z : ℂ) := c * pair L a z

lemma nder (a b c : ℂ) {z : ℂ} (hz : pair L a z = 0) (hn : pair L b z ≠ 0) :
    deriv (numer L a c / pair L b) z = c * deriv (pair L a) z / pair L b z := by
  have h := (((pd L a z).hasDerivAt.const_mul c).div (pd L b z).hasDerivAt hn).deriv
  unfold numer
  rw [h,hz]
  field_simp
  ring

lemma normal {a b : ℂ} {K : Set ℂ} (hk : IsCompact K) (h₀ : K ∈ 𝓝 (0:ℂ))
    (ha : 2*a ∉ L.lattice) (hb : 2*b ∉ L.lattice) (dis : pair L a b ≠ 0) :
    let c := ((mass K (pair L a / pair L b) : ℂ))⁻¹
    let u := numer L a c
    let v := pair L b
    let f := u / v
    Differentiable ℂ u ∧ Differentiable ℂ v ∧
    Meromorphic f ∧ (∀ w ∈ L.lattice, Function.Periodic f w) ∧
    (∀ z, u z = 0 ↔ z-a ∈ L.lattice ∨ z+a ∈ L.lattice) ∧
    (∀ z, u z = 0 → v z ≠ 0 ∧ deriv f z ≠ 0) ∧
    (∀ z, v z = 0 → u z ≠ 0 ∧ deriv v z ≠ 0) ∧
    IntegrableOn f K ∧ IntegrableOn f⁻¹ K ∧ mass K f = 1 := by
  intro c u v f
  have di := (integrable_ratio (pd L a) (pd L b) (simple L hb)).integrableOn_isCompact hk
  have mp := positive L h₀ di
  have ne : c ≠ 0 := inv_ne_zero (ofReal_ne_zero.mpr mp.ne')
  have du : Differentiable ℂ u := (pd L a).const_mul c
  have dv : Differentiable ℂ v := pd L b
  have df : Meromorphic f := (show Meromorphic u from fun z =>
    (du.analyticAt z).meromorphicAt).div (fun z => (dv.analyticAt z).meromorphicAt)
  have ze (z : ℂ) : u z = 0 ↔ pair L a z = 0 := by simp [u,numer,ne]
  have su (z : ℂ) (hz : u z = 0) : deriv u z ≠ 0 := by
    have e : deriv u z = c * deriv (pair L a) z := ((pd L a z).hasDerivAt.const_mul c).deriv
    rw [e]
    exact mul_ne_zero ne (simple L ha z ((ze z).mp hz))
  have eq (z : ℂ) : f z = c*(pair L a / pair L b) z := by
    simp only [f,u,v,numer,Pi.div_apply,mul_div_assoc]
  refine ⟨du,dv,df,?_,fun z => (ze z).trans (pz L a z),?_,?_,
    (integrable_ratio du dv (simple L hb)).integrableOn_isCompact hk,?_,?_⟩
  · intro w hw z
    rw [eq,eq,per L a b hw z]
  · intro z h
    have x := (ze z).mp h
    have y := disjoint L dis x
    refine ⟨y,?_⟩
    change deriv (numer L a c / pair L b) z ≠ 0
    rw [nder L a b c x y]
    exact div_ne_zero (mul_ne_zero ne (simple L ha z x)) y
  · intro z h
    exact ⟨fun e => disjoint L dis ((ze z).mp e) h,simple L hb z h⟩
  · rw [show f⁻¹ = v/u by exact inv_div _ _]
    exact (integrable_ratio dv du su).integrableOn_isCompact hk
  · unfold mass
    simp_rw [eq,norm_mul]
    rw [integral_const_mul]
    change ‖((mass K (pair L a / pair L b):ℂ))⁻¹‖ * mass K (pair L a / pair L b) = 1
    rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg mp.le,inv_mul_cancel₀ mp.ne']

end
end FixedZeros

namespace FixedZeros
open PeriodPair LSG.Weierstrass Filter Complex MeasureTheory Set Metric OMA.S_mo_222846
open scoped Topology ENNReal
noncomputable section

lemma opposite {K : Set ℂ} (hk : K ∈ 𝓝 (0:ℂ)) {f : ℕ → ℂ → ℂ}
    (hi : ∀ n, IntegrableOn (f n)⁻¹ K)
    (lim : ∀ᵐ z ∂volume.restrict K, Tendsto (fun n => f n z) atTop (𝓝 0))
    (hn : ∀ n, ∀ᵐ z ∂volume.restrict K, f n z ≠ 0) :
    Tendsto (fun n => mass K (f n)⁻¹) atTop atTop := by
  apply diverge hi (g := fun _ => ∞)
  · rw [lintegral_const,ENNReal.top_mul (posK hk).ne']
  filter_upwards [lim,ae_all_iff.mpr hn] with z hz nz
  have t : Tendsto (fun n => f n z) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz,Eventually.of_forall nz⟩
  have m := ENNReal.tendsto_ofReal_atTop.comp
    (tendsto_norm_cobounded_atTop.comp (tendsto_inv₀_nhdsNE_zero.comp t))
  simpa only [Function.comp_def,Pi.inv_apply,ofReal_norm] using m

lemma pt (L : PeriodPair) {b : ℕ → ℂ} (lim : Tendsto b atTop (𝓝 0)) (z : ℂ) :
    Tendsto (fun n => pair L (b n) z) atTop (𝓝 (pair L 0 z)) := by
  have hs := (differentiable_sigma L).continuous
  have p : Continuous (fun c => pair L c z) := by unfold pair;fun_prop
  exact (p.tendsto 0).comp lim

end
end FixedZeros

open FixedZeros Filter MeasureTheory OMA.S_mo_222846
open scoped Topology ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_222846.main := by
  intro L a ha K hk h₀
  obtain ⟨b,lim,good⟩ := poles L ha
  let m := fun n => mass K (pair L a / pair L (b n))
  let c := fun n => ((m n:ℂ))⁻¹
  let f := fun n => numer L a (c n) / pair L (b n)
  have props := fun n => normal L hk h₀ ha (good n).1 (good n).2
  have i (n : ℕ) : IntegrableOn (f n) K := (props n).2.2.2.2.2.2.2.1
  have j (n : ℕ) : IntegrableOn (f n)⁻¹ K := (props n).2.2.2.2.2.2.2.2.1
  have cm : Tendsto m atTop atTop := grow L ha hk h₀ (fun n => (good n).1) lim
  have cl : Tendsto c atTop (𝓝 0) := by
    simpa only [c,Complex.ofReal_inv,Complex.ofReal_zero,Function.comp_def] using!
      (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp cm)
  have l : ∀ᵐ z ∂volume.restrict K, Tendsto (fun n => f n z) atTop (𝓝 0) := by
    filter_upwards [vanish_ae L 0 (K := K)] with z hz
    simpa only [zero_mul,zero_div] using!
      ((cl.mul_const (pair L a z)).div (pt L lim z) hz)
  have nn (n : ℕ) : ∀ᵐ z ∂volume.restrict K, f n z ≠ 0 := by
    filter_upwards [vanish_ae L a (K := K),vanish_ae L (b n) (K := K)] with z x y
    have o : 0 < m n := positive L h₀ ((integrable_ratio (pd L a) (pd L _)
      (simple L (good n).1)).integrableOn_isCompact hk)
    exact div_ne_zero (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr o.ne')) x) y
  have : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
  refine ⟨separation L ha,fun n => numer L a (c n),fun n => pair L (b n),props,
    tendstoInMeasure_of_tendsto_ae (fun n => (i n).aestronglyMeasurable) l,?_,opposite h₀ j l nn⟩
  intro z h
  have x := (pz L a z).mpr h
  have d (n : ℕ) := nder L a (b n) (c n) x (disjoint L (good n).2 x)
  simp_rw [d]
  simpa only [zero_mul,zero_div] using!
    ((cl.mul_const (deriv (pair L a) z)).div (pt L lim z) (disjoint L (at_zero L ha) x))
