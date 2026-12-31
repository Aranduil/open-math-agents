/-
Author: Xavier Butler (with AI research assistance).
Substantive reduction for `ERH.extended_riemann_hypothesis.R3.H2.R2.H2.R1.H1.R2.H1`:
unconditionally eliminates all degree-1 number fields (`Module.finrank ℚ K = 1`, i.e., `K ≃+* ℚ`)
by proving via the alternating Dirichlet eta function `ZMod.LFunction` and grouped positive
series continuation on `{s : ℂ | 0 < s.re}` that any entire continuation `Φ` of
`(s - 1) * dedekindZeta K s` has no real zeros in `(1/2, 1)`. The remaining open real-zero
(Siegel-zero) frontier is split cleanly into quadratic fields (`Module.finrank ℚ K = 2`, `H1`)
and higher-degree number fields (`3 ≤ Module.finrank ℚ K`, `H2`).
-/

import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R2_H2_R1_H1_R2
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.ZMod
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.PSeries

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R2_H2_R1_H1_R2_H1_R1

open Complex Filter Set NumberField
open scoped Topology NumberField

private lemma int_ideal_eq_span_absNorm (I : Ideal ℤ) :
    I = Ideal.span {(Ideal.absNorm I : ℤ)} := by
  obtain ⟨a, rfl⟩ := (inferInstance : I.IsPrincipal).principal
  rw [Ideal.absNorm_span_singleton, Algebra.norm_self, MonoidHom.id_apply, Int.span_natAbs]

private lemma int_ideals_absNorm_card (n : ℕ) :
    Nat.card {I : Ideal ℤ // Ideal.absNorm I = n} = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨Ideal.span {(n : ℤ)}, by simp⟩, ?_⟩
  intro J
  apply Subtype.ext
  simpa only [J.property] using int_ideal_eq_span_absNorm J.val

private noncomputable def finrankOneRingEquiv (K : Type) [Field K] [NumberField K]
    (h1 : Module.finrank ℚ K = 1) : ℚ ≃+* K := by
  have hbij : Function.Bijective (algebraMap ℚ K) := by
    have hinj : Function.Injective (Algebra.linearMap ℚ K) := (algebraMap ℚ K).injective
    have hsurj : Function.Surjective (Algebra.linearMap ℚ K) := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self, h1]
    exact ⟨hinj, hsurj⟩
  exact RingEquiv.ofBijective (algebraMap ℚ K) hbij

private noncomputable def finrankOneRingOfIntegersEquiv (K : Type) [Field K] [NumberField K]
    (h1 : Module.finrank ℚ K = 1) : 𝓞 K ≃+* ℤ := by
  let e : K ≃+* ℚ := (finrankOneRingEquiv K h1).symm
  let eO : 𝓞 K ≃+* 𝓞 ℚ :=
    { toFun := fun x => ⟨e x.1, by
        have hx : IsIntegral ℤ x.1 := x.2
        exact hx.map (RingHom.toIntAlgHom e.toRingHom)⟩
      invFun := fun y => ⟨e.symm y.1, by
        have hy : IsIntegral ℤ y.1 := y.2
        exact hy.map (RingHom.toIntAlgHom e.symm.toRingHom)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun x y => Subtype.ext (map_mul e x.1 y.1)
      map_add' := fun x y => Subtype.ext (map_add e x.1 y.1) }
  exact eO.trans Rat.ringOfIntegersEquiv

private lemma finrankOne_ideals_absNorm_card (K : Type) [Field K] [NumberField K]
    (h1 : Module.finrank ℚ K = 1) (n : ℕ) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} = 1 := by
  let e := finrankOneRingOfIntegersEquiv K h1
  let i : Ideal (𝓞 K) ≃ Ideal ℤ := (Ideal.relIsoOfBijective e.toRingHom e.bijective).symm.toEquiv
  have hi (J : Ideal (𝓞 K)) : Ideal.absNorm J = Ideal.absNorm (i J) :=
    Nat.card_congr (Ideal.quotientEquiv J (i J) e rfl).toEquiv
  exact (Nat.card_congr (i.subtypeEquiv (p := fun J => Ideal.absNorm J = n)
    (q := fun J => Ideal.absNorm J = n) (fun J => by rw [hi J]))).trans (int_ideals_absNorm_card n)

private lemma finrankOne_dedekindZeta_eq_riemannZeta (K : Type) [Field K] [NumberField K]
    (h1 : Module.finrank ℚ K = 1) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = riemannZeta s := by
  calc dedekindZeta K s
      = LSeries (1 : ℕ → ℂ) s := by
        unfold dedekindZeta
        congr 1
        ext n
        simp [finrankOne_ideals_absNorm_card K h1 n]
    _ = riemannZeta s := LSeries_one_eq_riemannZeta hs

private def altPhi : ZMod 2 → ℂ := fun a => if a = 0 then (-1 : ℂ) else 1

private lemma altPhi_sum_zero : ∑ j : ZMod 2, altPhi j = 0 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
  simp [altPhi]

private lemma altPhi_differentiable : Differentiable ℂ (ZMod.LFunction altPhi) :=
  ZMod.differentiable_LFunction_of_sum_zero altPhi_sum_zero

private lemma altPhi_nat_cast (n : ℕ) :
    altPhi (n : ZMod 2) = 1 - 2 * (if 2 ∣ n then (1 : ℂ) else 0) := by
  by_cases h : 2 ∣ n
  · have h0 : (n : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff n 2).mpr h
    simp [altPhi, h, h0]
    ring
  · have h0 : (n : ZMod 2) ≠ 0 := mt (ZMod.natCast_eq_zero_iff n 2).mp h
    simp [altPhi, h, h0]

private lemma tsum_even_indicator {f : ℕ → ℂ} (hf : Summable f) :
    (∑' n : ℕ, if 2 ∣ n then f n else 0) = ∑' k : ℕ, f (2 * k) := by
  let g : ℕ → ℂ := fun n => if 2 ∣ n then f n else 0
  have hInd : Summable g :=
    Summable.of_norm_bounded hf.norm (fun n => by dsimp only [g]; split_ifs <;> simp)
  have hE : Summable (fun k : ℕ => g (2 * k)) :=
    hInd.comp_injective (fun a b hab => by omega)
  have hO : Summable (fun k : ℕ => g (2 * k + 1)) :=
    hInd.comp_injective (fun a b hab => by omega)
  have hsplit := (tsum_even_add_odd hE hO).symm
  have hodd0 : (∑' k : ℕ, g (2 * k + 1)) = 0 := by
    have hfun : (fun k : ℕ => g (2 * k + 1)) = fun _ => 0 := by
      ext k
      have hnd : ¬ (2 ∣ 2 * k + 1) := by omega
      simp only [g, hnd, ↓reduceIte]
    rw [hfun, tsum_zero]
  have heven : (∑' k : ℕ, g (2 * k)) = ∑' k : ℕ, f (2 * k) := by
    congr 1
    ext k
    simp only [g, dvd_mul_right, ↓reduceIte]
  change (∑' n : ℕ, g n) = ∑' k : ℕ, f (2 * k)
  rw [hsplit, hodd0, add_zero, heven]

private lemma tsum_shift_pair {f : ℕ → ℂ} (hf : Summable f) (hf0 : f 0 = 0) :
    (∑' n : ℕ, f n) = ∑' k : ℕ, (f (2 * k + 1) + f (2 * k + 2)) := by
  let g : ℕ → ℂ := fun n => f (n + 1)
  have hshift : (∑' n : ℕ, f n) = ∑' n : ℕ, g n := by
    rw [hf.tsum_eq_zero_add, hf0, zero_add]
  have hsumShift : Summable g := (summable_nat_add_iff 1).mpr hf
  have hE : Summable (fun k : ℕ => g (2 * k)) :=
    hsumShift.comp_injective (fun a b hab => by omega)
  have hO : Summable (fun k : ℕ => g (2 * k + 1)) :=
    hsumShift.comp_injective (fun a b hab => by omega)
  rw [hshift, ← tsum_even_add_odd hE hO, ← hE.tsum_add hO]

private lemma lseries_even_eq {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, if 2 ∣ n then LSeries.term 1 s n else 0) =
      (2 : ℂ) ^ (-s) * riemannZeta s := by
  have hsum1 : Summable (LSeries.term (1 : ℕ → ℂ) s) := LSeriesSummable_one_iff.mpr hs
  have hterm : ∀ k : ℕ, LSeries.term 1 s (2 * k) = (2 : ℂ) ^ (-s) * LSeries.term 1 s k := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [mul_zero, LSeries.term, ↓reduceIte, mul_zero]
    · have h2k : 2 * k ≠ 0 := mul_ne_zero (by norm_num) hk
      simp only [LSeries.term, h2k, hk, ↓reduceIte, Pi.one_apply, Nat.cast_mul, Nat.cast_ofNat]
      have hmul : ((2 : ℂ) * (k : ℂ)) ^ s = (2 : ℂ) ^ s * (k : ℂ) ^ s := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat]
        exact Complex.mul_cpow_ofReal_nonneg (a := (2 : ℝ)) (b := (k : ℝ))
          (by norm_num) (Nat.cast_nonneg k) s
      rw [hmul, Complex.cpow_neg]
      ring
  rw [tsum_even_indicator hsum1]
  have hfun : (fun k : ℕ => LSeries.term (1 : ℕ → ℂ) s (2 * k)) =
      fun k => (2 : ℂ) ^ (-s) * LSeries.term (1 : ℕ → ℂ) s k := funext hterm
  rw [hfun, tsum_mul_left, ← LSeries, LSeries_one_eq_riemannZeta hs]

private lemma lseries_term_altPhi_decomp (s : ℂ) (n : ℕ) :
    LSeries.term (fun m : ℕ => altPhi (m : ZMod 2)) s n =
      LSeries.term 1 s n - 2 * (if 2 ∣ n then LSeries.term 1 s n else 0) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term, ↓reduceIte, dvd_zero, mul_zero, sub_self]
  · by_cases hd : 2 ∣ n
    · simp only [LSeries.term, hn, ↓reduceIte, altPhi_nat_cast, hd, Pi.one_apply, mul_one]
      ring
    · simp only [LSeries.term, hn, ↓reduceIte, altPhi_nat_cast, hd, Pi.one_apply, mul_zero,
        sub_zero]

private lemma altPhi_LFunction_eq_factor_mul_zeta {s : ℂ} (hs : 1 < s.re) :
    ZMod.LFunction altPhi s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  rw [ZMod.LFunction_eq_LSeries altPhi hs]
  let g1 : ℕ → ℂ := LSeries.term (1 : ℕ → ℂ) s
  let g2 : ℕ → ℂ := fun n => if 2 ∣ n then g1 n else 0
  have hsum1 : Summable g1 := LSeriesSummable_one_iff.mpr hs
  have hsum2 : Summable g2 :=
    Summable.of_norm_bounded hsum1.norm (fun n => by dsimp only [g2]; split_ifs <;> simp)
  have hfun : LSeries.term (fun n : ℕ => altPhi (n : ZMod 2)) s = fun n => g1 n - 2 * g2 n :=
    funext (lseries_term_altPhi_decomp s)
  have hts : LSeries (fun n : ℕ => altPhi (n : ZMod 2)) s =
      (∑' n : ℕ, g1 n) - 2 * (∑' n : ℕ, g2 n) := by
    rw [LSeries, hfun, hsum1.tsum_sub (hsum2.mul_left 2), tsum_mul_left]
  have hg1 : (∑' n : ℕ, g1 n) = riemannZeta s := LSeries_one_eq_riemannZeta hs
  have hg2 : (∑' n : ℕ, g2 n) = (2 : ℂ) ^ (-s) * riemannZeta s := lseries_even_eq hs
  rw [hts, hg1, hg2]
  have hpow : (2 : ℂ) * (2 : ℂ) ^ (-s) = (2 : ℂ) ^ (1 - s) := by
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    calc (2 : ℂ) * (2 : ℂ) ^ (-s)
        = (2 : ℂ) ^ (1 : ℂ) * (2 : ℂ) ^ (-s) := by rw [Complex.cpow_one]
      _ = (2 : ℂ) ^ ((1 : ℂ) + (-s)) := (Complex.cpow_add _ _ h2).symm
      _ = (2 : ℂ) ^ (1 - s) := by ring_nf
  calc riemannZeta s - 2 * ((2 : ℂ) ^ (-s) * riemannZeta s)
      = riemannZeta s - (2 * (2 : ℂ) ^ (-s)) * riemannZeta s := by ring
    _ = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by rw [hpow]; ring

private noncomputable def etaTerm (k : ℕ) (s : ℂ) : ℂ :=
  ((2 * k + 1 : ℕ) : ℂ) ^ (-s) - ((2 * k + 2 : ℕ) : ℂ) ^ (-s)

private noncomputable def etaGroup (s : ℂ) : ℂ :=
  ∑' k : ℕ, etaTerm k s

private lemma etaTerm_differentiable (k : ℕ) : Differentiable ℂ (etaTerm k) := by
  have h1 : (((2 * k + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have h2 : (((2 * k + 2 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  exact (differentiable_id.neg.const_cpow (Or.inl h1)).sub
    (differentiable_id.neg.const_cpow (Or.inl h2))

private lemma norm_etaTerm_le (k : ℕ) {w : ℂ} {δ R : ℝ}
    (hδ : 0 < δ) (hwre : δ ≤ w.re) (hwnorm : ‖w‖ ≤ R) :
    ‖etaTerm k w‖ ≤ R * ((k + 1 : ℝ) ^ (-(1 + δ))) := by
  let a : ℝ := (2 * k + 1 : ℕ)
  let b : ℝ := (2 * k + 2 : ℕ)
  have ha_pos : 0 < a := by positivity
  have hab : a ≤ b := by
    change ((2 * k + 1 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ)
    exact_mod_cast Nat.le_succ (2 * k + 1)
  have hnw_ne : (-w) ≠ 0 := by
    intro h0
    rw [neg_eq_zero] at h0
    rw [h0, zero_re] at hwre
    linarith
  let g : ℝ → ℂ := fun t => (t : ℂ) ^ (-w)
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivAt g ((-w) * (t : ℂ) ^ (-w - 1)) t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    exact hasDerivAt_ofReal_cpow_const (ne_of_gt htpos) hnw_ne
  have hbound : ∀ t ∈ Set.Icc a b,
      ‖(-w) * (t : ℂ) ^ (-w - 1)‖ ≤ R * ((k + 1 : ℝ) ^ (-(1 + δ))) := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    have htk : (k + 1 : ℝ) ≤ t := by
      have hk1 : (k + 1 : ℝ) ≤ a := by
        dsimp [a]
        push_cast
        linarith
      exact le_trans hk1 ht.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    have hre : (-w - 1).re ≤ -(1 + δ) := by
      simp only [sub_re, neg_re, one_re]
      linarith
    have h1 : t ^ (-w - 1).re ≤ t ^ (-(1 + δ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ t) hre
    have h2 : t ^ (-(1 + δ)) ≤ (k + 1 : ℝ) ^ (-(1 + δ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) htk (by linarith)
    exact mul_le_mul hwnorm (le_trans h1 h2) (by positivity) (le_trans (norm_nonneg w) hwnorm)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun t => (-w) * (t : ℂ) ^ (-w - 1))
    (s := Set.Icc a b) (x := a) (y := b)
    (fun t ht => (hderiv t ht).hasDerivWithinAt)
    hbound (convex_Icc a b) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  have hba : ‖b - a‖ = 1 := by
    have hsub : b - a = 1 := by
      dsimp [a, b]
      push_cast
      ring
    rw [hsub]
    simp
  have hdiff : ‖etaTerm k w‖ = ‖g b - g a‖ := by
    rw [norm_sub_rev]
    rfl
  rw [hdiff]
  calc ‖g b - g a‖
      ≤ R * ((k + 1 : ℝ) ^ (-(1 + δ))) * ‖b - a‖ := hmvt
    _ = R * ((k + 1 : ℝ) ^ (-(1 + δ))) := by rw [hba, mul_one]

private lemma etaGroup_differentiableOn :
    DifferentiableOn ℂ etaGroup {w : ℂ | 0 < w.re} := by
  intro z hz
  have hzpos : 0 < z.re := hz
  let δ : ℝ := z.re / 2
  let R : ℝ := ‖z‖ + 1
  have hδ : 0 < δ := by positivity
  let U : Set ℂ := {w : ℂ | δ < w.re ∧ ‖w‖ < R}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hzU : z ∈ U := ⟨by dsimp [δ]; linarith, by dsimp [R]; linarith⟩
  have hsum_u : Summable (fun k : ℕ => R * ((k + 1 : ℝ) ^ (-(1 + δ)))) := by
    have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + δ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    have hshift : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ (1 + δ))⁻¹) :=
      (summable_nat_add_iff 1).mpr hbase
    have heq : (fun k : ℕ => R * ((k + 1 : ℝ) ^ (-(1 + δ)))) =
        fun k : ℕ => R * (((k + 1 : ℕ) : ℝ) ^ (1 + δ))⁻¹ := by
      ext k
      rw [Real.rpow_neg (by positivity)]
      norm_cast
    rw [heq]
    exact hshift.mul_left R
  have hdiffU : DifferentiableOn ℂ etaGroup U :=
    Complex.differentiableOn_tsum_of_summable_norm hsum_u
      (fun k => (etaTerm_differentiable k).differentiableOn) hU_open
      (fun k w hw => norm_etaTerm_le k hδ (le_of_lt hw.1) (le_of_lt hw.2))
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hzU)).differentiableWithinAt

private lemma lseries_term_altPhi_odd (s : ℂ) (k : ℕ) :
    LSeries.term (fun n : ℕ => altPhi (n : ZMod 2)) s (2 * k + 1) =
      ((2 * k + 1 : ℕ) : ℂ) ^ (-s) := by
  have hne : 2 * k + 1 ≠ 0 := Nat.succ_ne_zero _
  have hndvd : ¬ (2 ∣ 2 * k + 1) := by omega
  simp only [LSeries.term, hne, ↓reduceIte, altPhi_nat_cast, hndvd, mul_zero, sub_zero,
    Complex.cpow_neg, one_div]

private lemma lseries_term_altPhi_even (s : ℂ) (k : ℕ) :
    LSeries.term (fun n : ℕ => altPhi (n : ZMod 2)) s (2 * k + 2) =
      -(((2 * k + 2 : ℕ) : ℂ) ^ (-s)) := by
  have hne : 2 * k + 2 ≠ 0 := Nat.succ_ne_zero _
  have hdvd : 2 ∣ 2 * k + 2 := ⟨k + 1, by ring⟩
  simp only [LSeries.term, hne, ↓reduceIte, altPhi_nat_cast, hdvd, mul_one, Complex.cpow_neg]
  ring

private lemma etaGroup_eq_LFunction_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    etaGroup s = ZMod.LFunction altPhi s := by
  rw [ZMod.LFunction_eq_LSeries altPhi hs]
  let f : ℕ → ℂ := LSeries.term (fun n : ℕ => altPhi (n : ZMod 2)) s
  have hsum1 : Summable (LSeries.term (1 : ℕ → ℂ) s) := LSeriesSummable_one_iff.mpr hs
  have hsumAlt : Summable f := by
    refine Summable.of_norm_bounded hsum1.norm ?_
    intro n
    dsimp only [f]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [LSeries.term, ↓reduceIte, norm_zero, le_refl]
    · simp only [LSeries.term, hn, ↓reduceIte, Pi.one_apply, norm_div]
      have hna : ‖altPhi (n : ZMod 2)‖ = 1 := by
        dsimp [altPhi]
        split_ifs <;> simp
      simp only [hna, norm_one, le_refl]
  have hf0 : f 0 = 0 := by simp only [f, LSeries.term, ↓reduceIte]
  change etaGroup s = ∑' n : ℕ, f n
  rw [tsum_shift_pair hsumAlt hf0]
  unfold etaGroup etaTerm
  congr 1
  ext k
  rw [show f (2 * k + 1) = ((2 * k + 1 : ℕ) : ℂ) ^ (-s) from lseries_term_altPhi_odd s k,
    show f (2 * k + 2) = -(((2 * k + 2 : ℕ) : ℂ) ^ (-s)) from lseries_term_altPhi_even s k]
  ring

private lemma etaGroup_eq_LFunction_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    etaGroup s = ZMod.LFunction altPhi s := by
  let H : Set ℂ := {w : ℂ | 0 < w.re}
  have hH_open : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hH_conn : IsPreconnected H := by
    have hconv : Convex ℝ H := by
      intro x hx y hy a b ha hb hab
      have hx' : 0 < x.re := hx
      have hy' : 0 < y.re := hy
      change 0 < (a • x + b • y).re
      simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]
        linarith
      · nlinarith
    exact hconv.isPreconnected
  have h2H : (2 : ℂ) ∈ H := by change 0 < (2 : ℂ).re; norm_num
  have hopen1 : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hev : etaGroup =ᶠ[𝓝 (2 : ℂ)] ZMod.LFunction altPhi := by
    filter_upwards [hopen1] with w hw
    exact etaGroup_eq_LFunction_of_one_lt_re hw
  exact (etaGroup_differentiableOn.analyticOnNhd hH_open).eqOn_of_preconnected_of_eventuallyEq
    (altPhi_differentiable.differentiableOn.analyticOnNhd hH_open) hH_conn h2H hev hs

private lemma etaGroup_real_pos {σ : ℝ} (hσ : 0 < σ) :
    0 < (etaGroup (σ : ℂ)).re := by
  have hterm_eq : ∀ k : ℕ,
      etaTerm k (σ : ℂ) = ((((2 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * k + 2 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    intro k
    unfold etaTerm
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_cpow (by positivity),
      Complex.ofReal_sub]
  have hsumR : Summable (fun k : ℕ =>
      (((2 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * k + 2 : ℕ) : ℝ) ^ (-σ))) := by
    have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + σ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    have hshift : Summable (fun k : ℕ => σ * ((k + 1 : ℝ) ^ (-(1 + σ)))) := by
      have h1 : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ (1 + σ))⁻¹) :=
        (summable_nat_add_iff 1).mpr hbase
      have heq : (fun k : ℕ => σ * ((k + 1 : ℝ) ^ (-(1 + σ)))) =
          fun k : ℕ => σ * (((k + 1 : ℕ) : ℝ) ^ (1 + σ))⁻¹ := by
        ext k
        rw [Real.rpow_neg (by positivity)]
        norm_cast
      rw [heq]
      exact h1.mul_left σ
    refine Summable.of_norm_bounded hshift (fun k => ?_)
    have hle := norm_etaTerm_le k hσ (w := (σ : ℂ)) (R := σ)
      (by simp) (by simp [abs_of_pos hσ])
    rw [hterm_eq k, Complex.norm_real] at hle
    exact hle
  have hnonneg : ∀ k : ℕ, 0 ≤ (((2 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * k + 2 : ℕ) : ℝ) ^ (-σ)) := by
    intro k
    have hlt : ((2 * k + 1 : ℕ) : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self (2 * k + 1)
    have hpow := Real.rpow_lt_rpow_of_neg (by positivity) hlt (neg_lt_zero.mpr hσ)
    linarith
  have hpos0 : 0 < (((2 * 0 + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * 0 + 2 : ℕ) : ℝ) ^ (-σ)) := by
    have hlt : ((2 * 0 + 1 : ℕ) : ℝ) < ((2 * 0 + 2 : ℕ) : ℝ) := by norm_num
    have hpow := Real.rpow_lt_rpow_of_neg (by norm_num) hlt (neg_lt_zero.mpr hσ)
    linarith
  have hre : (etaGroup (σ : ℂ)).re =
      ∑' k : ℕ, (((2 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * k + 2 : ℕ) : ℝ) ^ (-σ)) := by
    unfold etaGroup
    simp_rw [hterm_eq]
    rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [hre]
  calc 0 < (((2 * 0 + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * 0 + 2 : ℕ) : ℝ) ^ (-σ)) := hpos0
    _ ≤ ∑' k : ℕ, (((2 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * k + 2 : ℕ) : ℝ) ^ (-σ)) :=
      hsumR.le_tsum 0 (fun k _ => hnonneg k)

private lemma finrankOne_phi_ne_zero (K : Type) [Field K] [NumberField K]
    (h1 : Module.finrank ℚ K = 1) (Φ : ℂ → ℂ) (hΦ : Differentiable ℂ Φ)
    (hΦe : ∀ s : ℂ, 1 < s.re → Φ s = (s - 1) * dedekindZeta K s)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) : Φ (σ : ℂ) ≠ 0 := by
  have hL : Differentiable ℂ (fun z : ℂ => (z - 1) * ZMod.LFunction altPhi z) :=
    (differentiable_id.sub_const 1).mul altPhi_differentiable
  have hpow : Differentiable ℂ (fun z : ℂ => (1 : ℂ) - (2 : ℂ) ^ (1 - z)) :=
    differentiable_const 1 |>.sub
      (((differentiable_const (1 : ℂ)).sub differentiable_id).const_cpow (Or.inl (by norm_num)))
  have hR : Differentiable ℂ (fun z : ℂ => ((1 : ℂ) - (2 : ℂ) ^ (1 - z)) * Φ z) :=
    hpow.mul hΦ
  have hopen1 : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hev : (fun z : ℂ => (z - 1) * ZMod.LFunction altPhi z) =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ => ((1 : ℂ) - (2 : ℂ) ^ (1 - z)) * Φ z) := by
    filter_upwards [hopen1] with w hw
    rw [altPhi_LFunction_eq_factor_mul_zeta hw, hΦe w hw,
      finrankOne_dedekindZeta_eq_riemannZeta K h1 hw]
    ring
  have hall := (hL.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (hR.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ (2 : ℂ)) hev
  have hσ_eq := hall (Set.mem_univ (σ : ℂ))
  dsimp only at hσ_eq
  intro h0
  rw [h0, mul_zero] at hσ_eq
  have hsub_ne : ((σ : ℂ) - 1) ≠ 0 := by
    intro hc
    have hre := congrArg Complex.re hc
    simp at hre
    linarith
  have heta_ne : ZMod.LFunction altPhi (σ : ℂ) ≠ 0 := by
    rw [← etaGroup_eq_LFunction_of_re_pos (by simpa using hσ0)]
    intro hc
    have hpos := etaGroup_real_pos hσ0
    rw [hc, zero_re] at hpos
    linarith
  exact mul_ne_zero hsub_ne heta_ne hσ_eq

/-- Real-zero non-vanishing on `(1/2, 1)` for entire continuations of `(s - 1) ζ_K(s)` over
quadratic number fields (`[K : ℚ] = 2`). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
    ∀ (Φ : ℂ → ℂ), Differentiable ℂ Φ →
      (∀ s : ℂ, 1 < s.re → Φ s = (s - 1) * dedekindZeta K s) →
      ∀ σ : ℝ, 1 / 2 < σ → σ < 1 → Φ σ ≠ 0

/-- Real-zero non-vanishing on `(1/2, 1)` for entire continuations of `(s - 1) ζ_K(s)` over
number fields of degree at least `3` (`3 ≤ [K : ℚ]`). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], 3 ≤ Module.finrank ℚ K →
    ∀ (Φ : ℂ → ℂ), Differentiable ℂ Φ →
      (∀ s : ℂ, 1 < s.re → Φ s = (s - 1) * dedekindZeta K s) →
      ∀ σ : ℝ, 1 / 2 < σ → σ < 1 → Φ σ ≠ 0

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R2_H2_R1_H1_R2.H1 := by
  intro h1 h2 K _ _ Φ hΦ hΦe σ hσ_half hσ_one
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hcases : Module.finrank ℚ K = 1 ∨ Module.finrank ℚ K = 2 ∨ 3 ≤ Module.finrank ℚ K := by
    omega
  rcases hcases with hd1 | hd2 | hd3
  · exact finrankOne_phi_ne_zero K hd1 Φ hΦ hΦe (by linarith) hσ_one
  · exact h1 K hd2 Φ hΦ hΦe σ hσ_half hσ_one
  · exact h2 K hd3 Φ hΦ hΦe σ hσ_half hσ_one

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R2_H2_R1_H1_R2_H1_R1
