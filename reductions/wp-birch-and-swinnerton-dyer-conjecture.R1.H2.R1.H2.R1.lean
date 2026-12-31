-- Reduction R1 for Hasse-Weil Meromorphic Continuation of Elliptic Curves over
-- Number Fields of Degree > 2 (wp-birch-and-swinnerton-dyer-conjecture.R1.H2.R1.H2.R1).
--
-- Proves unconditionally the Hecke-Weil Mellin-transform global meromorphic continuation
-- theorem: any rapid-decay locally integrable kernel f on (0, infty) whose Mellin transform
-- matches Gamma(s)^d * c^s * E.LSeries(s) on Re(s) > 3/2 yields a global meromorphic
-- continuation of E.LSeries to all of C. Splits degree > 2 into totally real (H1) and
-- non-totally-real (H2) number fields.
--
-- Author: Xavier Butler (with AI research assistance).

import OMAReductions.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H2_R1
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Complex.CauchyIntegral

namespace OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H2_R1_H2_R1

private lemma gamma_add_nat_eq_prod (z : ℂ) :
    ∀ k : ℕ, (∀ j ∈ Finset.range k, z + (j : ℂ) ≠ 0) →
      Complex.Gamma (z + (k : ℂ)) =
        (∏ j ∈ Finset.range k, (z + (j : ℂ))) * Complex.Gamma z
  | 0, _ => by simp
  | k + 1, hne => by
    have hk_ne : z + (k : ℂ) ≠ 0 := hne k (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hprev : ∀ j ∈ Finset.range k, z + (j : ℂ) ≠ 0 :=
      fun j hj => hne j (Finset.mem_range.mpr (Nat.lt_trans (Finset.mem_range.mp hj) (Nat.lt_succ_self k)))
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Complex.Gamma_add_one _ hk_ne,
      gamma_add_nat_eq_prod z k hprev, Finset.prod_range_succ]
    ring

private lemma meromorphic_Gamma : Meromorphic Complex.Gamma := by
  intro s
  let m : ℕ := Nat.ceil (max (0 : ℝ) (-s.re)) + 1
  have hm_pos : (0 : ℝ) < s.re + (m : ℝ) := by
    have hle : -s.re ≤ (Nat.ceil (max (0 : ℝ) (-s.re)) : ℝ) :=
      (le_max_right (0 : ℝ) (-s.re)).trans (Nat.le_ceil _)
    have hm_cast : (m : ℝ) = (Nat.ceil (max (0 : ℝ) (-s.re)) : ℝ) + 1 := by
      simp [m]
    linarith
  let U : Set ℂ := {z : ℂ | -(m : ℝ) < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hsU : s ∈ U := by
    show -(m : ℝ) < s.re
    linarith
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => Complex.Gamma (z + (m : ℂ))) U := by
    intro z hz
    have hz_pos : (0 : ℝ) < (z + (m : ℂ)).re := by
      have hz' : -(m : ℝ) < z.re := hz
      simp only [Complex.add_re, Complex.natCast_re]
      linarith
    have hne : ∀ k : ℕ, z + (m : ℂ) ≠ -(k : ℂ) := by
      intro k hk
      have hre := congrArg Complex.re hk
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hd1 : DifferentiableAt ℂ Complex.Gamma (z + (m : ℂ)) :=
      Complex.differentiableAt_Gamma (z + (m : ℂ)) hne
    have hd2 : DifferentiableAt ℂ (fun w : ℂ => w + (m : ℂ)) z :=
      differentiableAt_id.add (differentiableAt_const (m : ℂ))
    exact (hd1.comp z hd2).differentiableWithinAt
  have hnum : MeromorphicAt (fun z : ℂ => Complex.Gamma (z + (m : ℂ))) s :=
    (hdiff.analyticAt (hU_open.mem_nhds hsU)).meromorphicAt
  have hden : MeromorphicAt (fun z : ℂ => ∏ j ∈ Finset.range m, (z + (j : ℂ))) s := by
    refine MeromorphicAt.fun_prod fun j _ => ?_
    exact (MeromorphicAt.id s).add (MeromorphicAt.const (j : ℂ) s)
  have hquot : MeromorphicAt
      (fun z : ℂ => Complex.Gamma (z + (m : ℂ)) / ∏ j ∈ Finset.range m, (z + (j : ℂ))) s :=
    hnum.div hden
  refine hquot.congr ?_
  have hev_j : ∀ j ∈ Finset.range m, ∀ᶠ z in nhdsWithin s ({s}ᶜ), z + (j : ℂ) ≠ 0 := by
    intro j _
    by_cases hsj : s + (j : ℂ) = 0
    · filter_upwards [self_mem_nhdsWithin] with z hz
      intro hzj
      have hzs : z = s := by
        have h1 : z + (j : ℂ) = s + (j : ℂ) := hzj.trans hsj.symm
        exact add_right_cancel h1
      exact hz hzs
    · have hcont : ContinuousAt (fun z : ℂ => z + (j : ℂ)) s :=
        continuousAt_id.add continuousAt_const
      exact nhdsWithin_le_nhds (hcont.eventually_ne hsj)
  have hev_all : ∀ᶠ z in nhdsWithin s ({s}ᶜ), ∀ j ∈ Finset.range m, z + (j : ℂ) ≠ 0 :=
    (Filter.eventually_all_finset (Finset.range m)).mpr hev_j
  filter_upwards [hev_all] with z hz
  have hprod_ne : (∏ j ∈ Finset.range m, (z + (j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hz
  rw [gamma_add_nat_eq_prod z m hz, mul_div_cancel_left₀ _ hprod_ne]

private lemma meromorphic_of_mellin_continuation
    (d : ℕ) (f : ℝ → ℂ) (c : ℝ) (hc : 0 < c)
    (hloc : MeasureTheory.LocallyIntegrableOn f (Set.Ioi 0))
    (htop : ∀ M : ℝ, Asymptotics.IsBigO Filter.atTop f (fun t : ℝ => t ^ (-M)))
    (hbot : ∀ M : ℝ, Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0)) f (fun t : ℝ => t ^ M))
    (g : ℂ → ℂ)
    (heq : ∀ s : ℂ, 3 / 2 < s.re → mellin f s = Complex.Gamma s ^ d * (c : ℂ) ^ s * g s) :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = g s := by
  let L : ℂ → ℂ := fun s =>
    mellin f s / (Complex.Gamma s ^ d * Complex.exp (s * Complex.log (c : ℂ)))
  have hmellin_diff : Differentiable ℂ (mellin f) := by
    intro s
    have h1 : s.re < s.re + 1 := by linarith
    have h2 : s.re - 1 < s.re := by linarith
    have hb : Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0)) f (fun t : ℝ => t ^ (-(s.re - 1))) := by
      simpa only [neg_sub] using hbot (1 - s.re)
    exact mellin_differentiableAt_of_isBigO_rpow hloc (htop (s.re + 1)) h1 hb h2
  have hmellin_mero : Meromorphic (mellin f) :=
    fun s => (hmellin_diff.analyticAt s).meromorphicAt
  have hexp_diff : Differentiable ℂ (fun s : ℂ => Complex.exp (s * Complex.log (c : ℂ))) :=
    (differentiable_id.mul (differentiable_const (Complex.log (c : ℂ)))).cexp
  have hexp_mero : Meromorphic (fun s : ℂ => Complex.exp (s * Complex.log (c : ℂ))) :=
    fun s => (hexp_diff.analyticAt s).meromorphicAt
  have hL_mero : Meromorphic L :=
    hmellin_mero.div ((meromorphic_Gamma.pow (n := d)).mul hexp_mero)
  refine ⟨L, hL_mero, fun s hs => ?_⟩
  have hre_pos : (0 : ℝ) < s.re := by linarith
  have hG_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre_pos
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
  have hcpow : (c : ℂ) ^ s = Complex.exp (s * Complex.log (c : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hc_ne, mul_comm]
  have hdenom_ne : Complex.Gamma s ^ d * Complex.exp (s * Complex.log (c : ℂ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero d hG_ne) (Complex.exp_ne_zero _)
  change mellin f s / (Complex.Gamma s ^ d * Complex.exp (s * Complex.log (c : ℂ))) = g s
  rw [heq s hs, hcpow, mul_div_cancel_left₀ _ hdenom_ne]

/-- Rapid-decay Mellin kernel realization of the completed elliptic L-function over totally
real number fields of degree greater than 2. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 < Module.finrank ℚ K → (∀ v : NumberField.InfinitePlace K, v.IsReal) →
    ∃ (f : ℝ → ℂ) (c : ℝ), 0 < c ∧
      MeasureTheory.LocallyIntegrableOn f (Set.Ioi 0) ∧
      (∀ M : ℝ, Asymptotics.IsBigO Filter.atTop f (fun t : ℝ => t ^ (-M))) ∧
      (∀ M : ℝ, Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0)) f (fun t : ℝ => t ^ M)) ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        mellin f s = Complex.Gamma s ^ Module.finrank ℚ K * (c : ℂ) ^ s * E.LSeries s

/-- Rapid-decay Mellin kernel realization of the completed elliptic L-function over
non-totally-real number fields of degree greater than 2. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 < Module.finrank ℚ K → (∃ v : NumberField.InfinitePlace K, v.IsComplex) →
    ∃ (f : ℝ → ℂ) (c : ℝ), 0 < c ∧
      MeasureTheory.LocallyIntegrableOn f (Set.Ioi 0) ∧
      (∀ M : ℝ, Asymptotics.IsBigO Filter.atTop f (fun t : ℝ => t ^ (-M))) ∧
      (∀ M : ℝ, Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0)) f (fun t : ℝ => t ^ M)) ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        mellin f s = Complex.Gamma s ^ Module.finrank ℚ K * (c : ℂ) ^ s * E.LSeries s

theorem main : H1 → H2 → OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 K _ _ E _ hdeg
  by_cases hreal : ∀ v : NumberField.InfinitePlace K, v.IsReal
  · obtain ⟨f, c, hc, hloc, htop, hbot, heq⟩ := h1 K E hdeg hreal
    exact meromorphic_of_mellin_continuation (Module.finrank ℚ K) f c hc hloc htop hbot E.LSeries heq
  · have hcpx : ∃ v : NumberField.InfinitePlace K, v.IsComplex := by
      rw [Classical.not_forall] at hreal
      obtain ⟨v, hv⟩ := hreal
      exact ⟨v, NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hv⟩
    obtain ⟨f, c, hc, hloc, htop, hbot, heq⟩ := h2 K E hdeg hcpx
    exact meromorphic_of_mellin_continuation (Module.finrank ℚ K) f c hc hloc htop hbot E.LSeries heq

end OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H2_R1_H2_R1
