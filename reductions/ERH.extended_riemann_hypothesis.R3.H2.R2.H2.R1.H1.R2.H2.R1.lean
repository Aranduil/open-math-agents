/-
Author: Xavier Butler (with AI research assistance).
Substantive reduction for `ERH.extended_riemann_hypothesis.R3.H2.R2.H2.R1.H1.R2.H2`:
unconditionally proves an explicit low-height zero-free strip `1/2 < Re s < 1, 0 < Im s < 1/100`
for every degree-1 number field (`Module.finrank ℚ K = 1`, i.e. `K ≃+* ℚ`, where `dedekindZeta K`
coincides with `riemannZeta`), using the alternating Dirichlet eta continuation `ZMod.LFunction`,
MVT uniform convergence of the grouped series `∑' k, ((2k+1)^(-s) - (2k+2)^(-s))` on `{0 < Re s}`,
the elementary telescoping bound `∑' k, (k + 1)^(-5/4) ≤ 5`, and `Re(η(σ)) > 1/4` for `σ > 1/2`.
Splits the remaining upper critical strip into degree-1 fields above height `1/100` (`H1`) and
higher-degree number fields `2 ≤ [K : ℚ]` (`H2`).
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.PSeries

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R2_H2_R1_H1_R2_H2_R1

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

private lemma summable_shift_rpow_neg {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℕ => ((k + 1 : ℝ) ^ (-p))) := by
  have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ p)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hp
  have hshift : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ p)⁻¹) :=
    (summable_nat_add_iff 1).mpr hbase
  have heq : (fun k : ℕ => ((k + 1 : ℝ) ^ (-p))) =
      fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ p)⁻¹ := by
    ext k
    rw [Real.rpow_neg (by positivity)]
    norm_cast
  rw [heq]
  exact hshift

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
  have hsum_u : Summable (fun k : ℕ => R * ((k + 1 : ℝ) ^ (-(1 + δ)))) :=
    (summable_shift_rpow_neg (by linarith)).mul_left R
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

private lemma norm_exp_imag_sub_one_le (r : ℝ) :
    ‖Complex.exp ((r : ℂ) * I) - 1‖ ≤ |r| := by
  let g : ℝ → ℂ := fun u => Complex.exp ((u : ℂ) * I)
  have hderiv : ∀ u : ℝ, HasDerivAt g (I * Complex.exp ((u : ℂ) * I)) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℂ => Complex.exp (x * I))
        (Complex.exp ((u : ℂ) * I) * (1 * I)) (u : ℂ) :=
      ((hasDerivAt_id (u : ℂ)).mul_const I).cexp
    have h2 : HasDerivAt g (Complex.exp ((u : ℂ) * I) * (1 * I)) u := h1.comp_ofReal
    convert h2 using 1
    ring
  have hnorm : ∀ u : ℝ, ‖I * Complex.exp ((u : ℂ) * I)‖ ≤ 1 := by
    intro u
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]
  rcases le_total 0 r with hr | hr
  · have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun u => I * Complex.exp ((u : ℂ) * I))
      (s := Set.Icc 0 r) (x := 0) (y := r)
      (fun u _ => (hderiv u).hasDerivWithinAt) (fun u _ => hnorm u)
      (convex_Icc 0 r) (Set.left_mem_Icc.mpr hr) (Set.right_mem_Icc.mpr hr)
    simpa [g, Real.norm_eq_abs, abs_of_nonneg hr] using hmvt
  · have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun u => I * Complex.exp ((u : ℂ) * I))
      (s := Set.Icc r 0) (x := r) (y := 0)
      (fun u _ => (hderiv u).hasDerivWithinAt) (fun u _ => hnorm u)
      (convex_Icc r 0) (Set.left_mem_Icc.mpr hr) (Set.right_mem_Icc.mpr hr)
    rw [norm_sub_rev] at hmvt
    simpa [g, Real.norm_eq_abs, abs_of_nonpos hr] using hmvt

private lemma real_log_le_four_rpow_quarter {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  have hxpos : 0 < x := by linarith
  have hqpos : 0 < x ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hxpos _
  have h1 : Real.log (x ^ ((1 : ℝ) / 4)) ≤ x ^ ((1 : ℝ) / 4) - 1 :=
    Real.log_le_sub_one_of_pos hqpos
  rw [Real.log_rpow hxpos] at h1
  linarith

private lemma norm_etaTerm_sub_real_le (k : ℕ) {s : ℂ}
    (hs_half : 1 / 2 < s.re) (hs_one : s.re < 1) (hs_im : 0 < s.im) :
    ‖etaTerm k s - etaTerm k (s.re : ℂ)‖ ≤ 5 * s.im * ((k + 1 : ℝ) ^ (-(5 : ℝ) / 4)) := by
  let a : ℝ := (2 * k + 1 : ℕ)
  let b : ℝ := (2 * k + 2 : ℕ)
  have ha_ge1 : 1 ≤ a := by
    change (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ)
    exact_mod_cast Nat.succ_pos (2 * k)
  have ha_pos : 0 < a := by linarith
  have hab : a ≤ b := by
    change ((2 * k + 1 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ)
    exact_mod_cast Nat.le_succ (2 * k + 1)
  have hns_ne : (-s) ≠ 0 := by
    intro h0
    rw [neg_eq_zero] at h0
    rw [h0, zero_re] at hs_half
    linarith
  have hnsre_ne : (-(s.re : ℂ)) ≠ 0 := by
    intro h0
    rw [neg_eq_zero, Complex.ofReal_eq_zero] at h0
    linarith
  let F : ℝ → ℂ := fun x => (x : ℂ) ^ (-s) - (x : ℂ) ^ (-(s.re : ℂ))
  let F' : ℝ → ℂ := fun x => (-s) * (x : ℂ) ^ (-s - 1) - (-(s.re : ℂ)) * (x : ℂ) ^ (-(s.re : ℂ) - 1)
  have hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    exact (hasDerivAt_ofReal_cpow_const (ne_of_gt hxpos) hns_ne).sub
      (hasDerivAt_ofReal_cpow_const (ne_of_gt hxpos) hnsre_ne)
  have hbound : ∀ x ∈ Set.Icc a b,
      ‖F' x‖ ≤ 5 * s.im * ((k + 1 : ℝ) ^ (-(5 : ℝ) / 4)) := by
    intro x hx
    have hx_ge1 : 1 ≤ x := le_trans ha_ge1 hx.1
    have hxpos : 0 < x := by linarith
    have hxk : (k + 1 : ℝ) ≤ x := by
      have hk1 : (k + 1 : ℝ) ≤ a := by
        dsimp [a]
        push_cast
        linarith
      exact le_trans hk1 hx.1
    have hsplit : F' x =
        (-((s.im : ℂ) * I)) * (x : ℂ) ^ (-s - 1) -
          (s.re : ℂ) * ((x : ℂ) ^ (-s - 1) - (x : ℂ) ^ (-(s.re : ℂ) - 1)) := by
      have hsr : -s = -(s.re : ℂ) - (s.im : ℂ) * I := by
        have h := Complex.re_add_im s
        linear_combination h
      dsimp only [F']
      linear_combination hsr * (x : ℂ) ^ (-s - 1)
    have hterm1 : ‖(-((s.im : ℂ) * I)) * (x : ℂ) ^ (-s - 1)‖ ≤
        s.im * x ^ (-(5 : ℝ) / 4) := by
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs_im, Complex.norm_I, mul_one,
        Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
      have hre : (-s - 1).re ≤ -(5 : ℝ) / 4 := by
        simp only [sub_re, neg_re, one_re]
        linarith
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx_ge1 hre) (le_of_lt hs_im)
    have hcpow_factor : (x : ℂ) ^ (-s - 1) - (x : ℂ) ^ (-(s.re : ℂ) - 1) =
        (x : ℂ) ^ (-(s.re : ℂ) - 1) * (Complex.exp (((-s.im * Real.log x : ℝ) : ℂ) * I) - 1) := by
      have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hxpos)
      have hexp : (-s - 1) = (-(s.re : ℂ) - 1) + (-((s.im : ℂ) * I)) := by
        have h := Complex.re_add_im s
        linear_combination h
      have hcexp : (x : ℂ) ^ (-((s.im : ℂ) * I)) =
          Complex.exp (((-s.im * Real.log x : ℝ) : ℂ) * I) := by
        rw [Complex.cpow_def_of_ne_zero hxne, ← Complex.ofReal_log (le_of_lt hxpos)]
        congr 1
        push_cast
        ring
      rw [hexp, Complex.cpow_add _ _ hxne, hcexp]
      ring
    have hterm2 : ‖(s.re : ℂ) * ((x : ℂ) ^ (-s - 1) - (x : ℂ) ^ (-(s.re : ℂ) - 1))‖ ≤
        4 * s.im * x ^ (-(5 : ℝ) / 4) := by
      rw [hcpow_factor, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < s.re),
        Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
      have hexp_le : ‖Complex.exp (((-s.im * Real.log x : ℝ) : ℂ) * I) - 1‖ ≤
          s.im * Real.log x := by
        have h1 := norm_exp_imag_sub_one_le (-s.im * Real.log x)
        have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx_ge1
        have habs : |-s.im * Real.log x| = s.im * Real.log x := by
          rw [abs_mul, abs_neg, abs_of_pos hs_im, abs_of_nonneg hlog0]
        rwa [habs] at h1
      have hlog_le : Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := real_log_le_four_rpow_quarter hx_ge1
      have hre_le : x ^ (-(s.re : ℂ) - 1).re ≤ x ^ (-(3 : ℝ) / 2) := by
        apply Real.rpow_le_rpow_of_exponent_le hx_ge1
        simp only [sub_re, neg_re, ofReal_re, one_re]
        linarith
      have hrpow_mul : x ^ (-(3 : ℝ) / 2) * x ^ ((1 : ℝ) / 4) = x ^ (-(5 : ℝ) / 4) := by
        rw [← Real.rpow_add hxpos]
        norm_num
      calc s.re * (x ^ (-(s.re : ℂ) - 1).re *
              ‖Complex.exp (((-s.im * Real.log x : ℝ) : ℂ) * I) - 1‖)
          ≤ 1 * (x ^ (-(3 : ℝ) / 2) * (s.im * (4 * x ^ ((1 : ℝ) / 4)))) := by
            refine mul_le_mul (le_of_lt hs_one) ?_ (by positivity) (by norm_num)
            exact mul_le_mul hre_le
              (le_trans hexp_le (mul_le_mul_of_nonneg_left hlog_le (le_of_lt hs_im)))
              (norm_nonneg _) (by positivity)
        _ = 4 * s.im * (x ^ (-(3 : ℝ) / 2) * x ^ ((1 : ℝ) / 4)) := by ring
        _ = 4 * s.im * x ^ (-(5 : ℝ) / 4) := by rw [hrpow_mul]
    have hx_mono : x ^ (-(5 : ℝ) / 4) ≤ (k + 1 : ℝ) ^ (-(5 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hxk (by norm_num)
    calc ‖F' x‖
        ≤ ‖(-((s.im : ℂ) * I)) * (x : ℂ) ^ (-s - 1)‖ +
            ‖(s.re : ℂ) * ((x : ℂ) ^ (-s - 1) - (x : ℂ) ^ (-(s.re : ℂ) - 1))‖ := by
          rw [hsplit]
          exact norm_sub_le _ _
      _ ≤ s.im * x ^ (-(5 : ℝ) / 4) + 4 * s.im * x ^ (-(5 : ℝ) / 4) := add_le_add hterm1 hterm2
      _ = 5 * s.im * x ^ (-(5 : ℝ) / 4) := by ring
      _ ≤ 5 * s.im * ((k + 1 : ℝ) ^ (-(5 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hx_mono (by positivity)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := F') (s := Set.Icc a b) (x := a) (y := b)
    (fun x hx => (hderiv x hx).hasDerivWithinAt) hbound
    (convex_Icc a b) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  have hba : ‖b - a‖ = 1 := by
    have hsub : b - a = 1 := by
      dsimp [a, b]
      push_cast
      ring
    rw [hsub]
    simp
  have hdiff : ‖etaTerm k s - etaTerm k (s.re : ℂ)‖ = ‖F b - F a‖ := by
    rw [norm_sub_rev]
    congr 1
    dsimp [F, etaTerm, a, b]
    ring
  rw [hdiff]
  calc ‖F b - F a‖
      ≤ 5 * s.im * ((k + 1 : ℝ) ^ (-(5 : ℝ) / 4)) * ‖b - a‖ := hmvt
    _ = 5 * s.im * ((k + 1 : ℝ) ^ (-(5 : ℝ) / 4)) := by rw [hba, mul_one]

private lemma rpow_neg_five_quarters_step (m : ℕ) (hm : 1 ≤ m) :
    ((m + 1 : ℝ) ^ (-(5 : ℝ) / 4)) ≤
      4 * ((m : ℝ) ^ (-(1 : ℝ) / 4) - ((m + 1 : ℝ) ^ (-(1 : ℝ) / 4))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  let a : ℝ := (m + 1 : ℝ) ^ ((1 : ℝ) / 4)
  let b : ℝ := (m : ℝ) ^ ((1 : ℝ) / 4)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hm1_pos _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hm_pos _
  have hba : b ≤ a := Real.rpow_le_rpow (le_of_lt hm_pos) (by linarith) (by norm_num)
  have ha4 : a ^ 4 = (m + 1 : ℝ) := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hm1_pos)]
    norm_num
  have hb4 : b ^ 4 = (m : ℝ) := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hm_pos)]
    norm_num
  have hdiff1 : (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) = 1 := by
    calc (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3)
        = a ^ 4 - b ^ 4 := by ring
      _ = (m + 1 : ℝ) - (m : ℝ) := by rw [ha4, hb4]
      _ = 1 := by ring
  have hpoly : a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 ≤ 4 * a ^ 3 := by
    have h1 : a ^ 2 * b ≤ a ^ 3 := by nlinarith
    have h2 : a * b ^ 2 ≤ a ^ 3 := by nlinarith
    have h3 : b ^ 3 ≤ a ^ 3 := by nlinarith
    linarith
  have hsub : 1 ≤ 4 * a ^ 3 * (a - b) := by
    have hab0 : 0 ≤ a - b := sub_nonneg.mpr hba
    calc (1 : ℝ) = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := hdiff1.symm
      _ ≤ (a - b) * (4 * a ^ 3) := mul_le_mul_of_nonneg_left hpoly hab0
      _ = 4 * a ^ 3 * (a - b) := by ring
  have hinv_a : (m + 1 : ℝ) ^ (-(1 : ℝ) / 4) = a⁻¹ := by
    dsimp only [a]
    rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg (le_of_lt hm1_pos)]
  have hinv_b : (m : ℝ) ^ (-(1 : ℝ) / 4) = b⁻¹ := by
    dsimp only [b]
    rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg (le_of_lt hm_pos)]
  have hinv_a5 : (m + 1 : ℝ) ^ (-(5 : ℝ) / 4) = (a ^ 5)⁻¹ := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hm1_pos),
      show (-(5 : ℝ) / 4) = -(((1 : ℝ) / 4) * (5 : ℕ)) by norm_num,
      Real.rpow_neg (le_of_lt hm1_pos)]
  rw [hinv_a, hinv_b, hinv_a5]
  have hdenom : 0 < a ^ 5 * b := by positivity
  rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div]
  have hkey : b ≤ 4 * a ^ 4 * (a - b) := by
    calc b ≤ a := hba
      _ = a * 1 := (mul_one a).symm
      _ ≤ a * (4 * a ^ 3 * (a - b)) := mul_le_mul_of_nonneg_left hsub (le_of_lt ha_pos)
      _ = 4 * a ^ 4 * (a - b) := by ring
  have hrhs : 4 * (1 / b - 1 / a) = 4 * (a - b) / (a * b) := by
    field_simp
  rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma tsum_shift_rpow_neg_five_quarters_le_five :
    (∑' k : ℕ, ((k + 1 : ℝ) ^ (-(5 : ℝ) / 4))) ≤ 5 := by
  have hsum : Summable (fun k : ℕ => ((k + 1 : ℝ) ^ (-(5 : ℝ) / 4))) := by
    simpa [show -((5 : ℝ) / 4) = -(5 : ℝ) / 4 by ring] using
      summable_shift_rpow_neg (p := (5 : ℝ) / 4) (by norm_num)
  have hpartial : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((k + 1 : ℝ) ^ (-(5 : ℝ) / 4)) ≤ 5 := by
    intro N
    cases N with
    | zero => simp
    | succ M =>
      rw [Finset.sum_range_succ']
      have h0 : ((0 + 1 : ℝ) ^ (-(5 : ℝ) / 4)) = 1 := by norm_num
      have htail : ∑ m ∈ Finset.range M, (((m + 1 : ℕ) + 1 : ℝ) ^ (-(5 : ℝ) / 4)) ≤ 4 := by
        have htelesc : ∑ m ∈ Finset.range M,
            (((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) -
              (((m + 1 : ℕ) + 1 : ℝ) ^ (-(1 : ℝ) / 4))) =
            ((1 : ℝ) ^ (-(1 : ℝ) / 4)) - (((M + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4)) := by
          induction M with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast
            ring
        have hle : ∑ m ∈ Finset.range M, (((m + 1 : ℕ) + 1 : ℝ) ^ (-(5 : ℝ) / 4)) ≤
            ∑ m ∈ Finset.range M,
              4 * (((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) -
                (((m + 1 : ℕ) + 1 : ℝ) ^ (-(1 : ℝ) / 4))) := by
          refine Finset.sum_le_sum fun m _ => ?_
          simpa using rpow_neg_five_quarters_step (m + 1) (Nat.succ_pos m)
        have hmul : ∑ m ∈ Finset.range M,
            4 * (((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) -
              (((m + 1 : ℕ) + 1 : ℝ) ^ (-(1 : ℝ) / 4))) =
            4 * (((1 : ℝ) ^ (-(1 : ℝ) / 4)) - (((M + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4))) := by
          rw [← Finset.mul_sum, htelesc]
        have h1pow : (1 : ℝ) ^ (-(1 : ℝ) / 4) = 1 := by norm_num
        have hMp : 0 ≤ (((M + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4)) := by positivity
        linarith
      have hcast : ∀ m : ℕ, (((m + 1 : ℕ) : ℝ) + 1) = (((m + 1 : ℕ) + 1 : ℝ)) := by
        intro m; push_cast; rfl
      simp only [Nat.cast_add, Nat.cast_one] at htail ⊢
      linarith
  exact Real.tsum_le_of_sum_range_le (fun k => by positivity) hpartial

private lemma etaGroup_real_gt_quarter {σ : ℝ} (hσ : 1 / 2 < σ) :
    (1 : ℝ) / 4 < (etaGroup (σ : ℂ)).re := by
  have hσ0 : 0 < σ := by linarith
  have hterm_eq : ∀ k : ℕ,
      etaTerm k (σ : ℂ) = ((((2 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * k + 2 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    intro k
    unfold etaTerm
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_cpow (by positivity),
      Complex.ofReal_sub]
  have hsumR : Summable (fun k : ℕ =>
      (((2 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * k + 2 : ℕ) : ℝ) ^ (-σ))) := by
    have hshift : Summable (fun k : ℕ => σ * ((k + 1 : ℝ) ^ (-(1 + σ)))) :=
      (summable_shift_rpow_neg (by linarith)).mul_left σ
    refine Summable.of_norm_bounded hshift (fun k => ?_)
    have hle := norm_etaTerm_le k hσ0 (w := (σ : ℂ)) (R := σ)
      (by simp) (by simp [abs_of_pos hσ0])
    rw [hterm_eq k, Complex.norm_real] at hle
    exact hle
  have hnonneg : ∀ k : ℕ, 0 ≤ (((2 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * k + 2 : ℕ) : ℝ) ^ (-σ)) := by
    intro k
    have hlt : ((2 * k + 1 : ℕ) : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self (2 * k + 1)
    have hpow := Real.rpow_lt_rpow_of_neg (by positivity) hlt (neg_lt_zero.mpr hσ0)
    linarith
  have hre : (etaGroup (σ : ℂ)).re =
      ∑' k : ℕ, (((2 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * k + 2 : ℕ) : ℝ) ^ (-σ)) := by
    unfold etaGroup
    simp_rw [hterm_eq]
    rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  have h2pow : (2 : ℝ) ^ (-σ) < 3 / 4 := by
    have h1 : (2 : ℝ) ^ (-σ) < (2 : ℝ) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    have hsq : ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 = 1 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hpos : 0 ≤ (2 : ℝ) ^ (-(1 : ℝ) / 2) := by positivity
    nlinarith
  have hterm0 : (1 : ℝ) / 4 < (((2 * 0 + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * 0 + 2 : ℕ) : ℝ) ^ (-σ)) := by
    have h1 : (((2 * 0 + 1 : ℕ) : ℝ)) ^ (-σ) = 1 := by norm_num
    have h2 : (((2 * 0 + 2 : ℕ) : ℝ)) ^ (-σ) = (2 : ℝ) ^ (-σ) := by norm_num
    rw [h1, h2]
    linarith
  rw [hre]
  exact lt_of_lt_of_le hterm0 (hsumR.le_tsum 0 (fun k _ => hnonneg k))

private lemma finrankOne_phi_ne_zero_low_height (K : Type) [Field K] [NumberField K]
    (h1 : Module.finrank ℚ K = 1) (Φ : ℂ → ℂ) (hΦ : Differentiable ℂ Φ)
    (hΦe : ∀ s : ℂ, 1 < s.re → Φ s = (s - 1) * dedekindZeta K s)
    {s : ℂ} (hs_half : 1 / 2 < s.re) (hs_one : s.re < 1)
    (hs_im0 : 0 < s.im) (hs_im_small : s.im < 1 / 100) : Φ s ≠ 0 := by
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
  have hs_eq := hall (Set.mem_univ s)
  dsimp only at hs_eq
  intro h0
  rw [h0, mul_zero] at hs_eq
  have hsub_ne : s - 1 ≠ 0 := by
    intro hc
    have him := congrArg Complex.im hc
    simp at him
    linarith
  have hsum_s : Summable (fun k : ℕ => etaTerm k s) := by
    have hmaj : Summable (fun k : ℕ => ‖s‖ * ((k + 1 : ℝ) ^ (-(1 + s.re)))) :=
      (summable_shift_rpow_neg (by linarith)).mul_left ‖s‖
    exact Summable.of_norm_bounded hmaj
      (fun k => norm_etaTerm_le k (by linarith) le_rfl le_rfl)
  have hsum_re : Summable (fun k : ℕ => etaTerm k (s.re : ℂ)) := by
    have hmaj : Summable (fun k : ℕ => ‖(s.re : ℂ)‖ * ((k + 1 : ℝ) ^ (-(1 + s.re)))) :=
      (summable_shift_rpow_neg (by linarith)).mul_left ‖(s.re : ℂ)‖
    exact Summable.of_norm_bounded hmaj
      (fun k => norm_etaTerm_le k (by linarith) (by simp) le_rfl)
  have hsum_maj : Summable (fun k : ℕ => 5 * s.im * ((k + 1 : ℝ) ^ (-(5 : ℝ) / 4))) := by
    have hbase : Summable (fun k : ℕ => ((k + 1 : ℝ) ^ (-(5 : ℝ) / 4))) := by
      simpa [show -((5 : ℝ) / 4) = -(5 : ℝ) / 4 by ring] using
        summable_shift_rpow_neg (p := (5 : ℝ) / 4) (by norm_num)
    exact hbase.mul_left (5 * s.im)
  have hsum_diff_norm : Summable (fun k : ℕ => ‖etaTerm k s - etaTerm k (s.re : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _)
      (fun k => norm_etaTerm_sub_real_le k hs_half hs_one hs_im0) hsum_maj
  have hnorm_diff : ‖etaGroup s - etaGroup (s.re : ℂ)‖ < 1 / 4 := by
    have hsub_tsum : etaGroup s - etaGroup (s.re : ℂ) =
        ∑' k : ℕ, (etaTerm k s - etaTerm k (s.re : ℂ)) :=
      (hsum_s.tsum_sub hsum_re).symm
    rw [hsub_tsum]
    calc ‖∑' k : ℕ, (etaTerm k s - etaTerm k (s.re : ℂ))‖
        ≤ ∑' k : ℕ, ‖etaTerm k s - etaTerm k (s.re : ℂ)‖ :=
          norm_tsum_le_tsum_norm hsum_diff_norm
      _ ≤ ∑' k : ℕ, 5 * s.im * ((k + 1 : ℝ) ^ (-(5 : ℝ) / 4)) :=
          hsum_diff_norm.tsum_le_tsum
            (fun k => norm_etaTerm_sub_real_le k hs_half hs_one hs_im0) hsum_maj
      _ = 5 * s.im * (∑' k : ℕ, ((k + 1 : ℝ) ^ (-(5 : ℝ) / 4))) := tsum_mul_left
      _ ≤ 5 * s.im * 5 :=
          mul_le_mul_of_nonneg_left tsum_shift_rpow_neg_five_quarters_le_five (by positivity)
      _ < 1 / 4 := by linarith
  have hre_pos : 0 < (etaGroup s).re := by
    have hre_base := etaGroup_real_gt_quarter hs_half
    have hre_sub : |(etaGroup s).re - (etaGroup (s.re : ℂ)).re| ≤
        ‖etaGroup s - etaGroup (s.re : ℂ)‖ := by
      rw [← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    have hle := (abs_le.mp hre_sub).1
    linarith
  have heta_ne : ZMod.LFunction altPhi s ≠ 0 := by
    rw [← etaGroup_eq_LFunction_of_re_pos (by linarith)]
    intro hc
    rw [hc, zero_re] at hre_pos
    linarith
  exact mul_ne_zero hsub_ne heta_ne hs_eq

/-- Upper critical-strip non-vanishing for entire continuations of `(s - 1) ζ_K(s)` over
degree-1 fields (`[K : ℚ] = 1`) at heights `1 / 100 ≤ s.im`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 1 →
    ∀ (Φ : ℂ → ℂ), Differentiable ℂ Φ →
      (∀ s : ℂ, 1 < s.re → Φ s = (s - 1) * dedekindZeta K s) →
      ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 1 / 100 ≤ s.im → Φ s ≠ 0

/-- Upper critical-strip non-vanishing for entire continuations of `(s - 1) ζ_K(s)` over
higher-degree number fields (`2 ≤ [K : ℚ]`). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], 2 ≤ Module.finrank ℚ K →
    ∀ (Φ : ℂ → ℂ), Differentiable ℂ Φ →
      (∀ s : ℂ, 1 < s.re → Φ s = (s - 1) * dedekindZeta K s) →
      ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 < s.im → Φ s ≠ 0

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R2_H2_R1_H1_R2.H2 := by
  intro h1 h2 K _ _ Φ hΦ hΦe s hs_half hs_one hs_im
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hcases : Module.finrank ℚ K = 1 ∨ 2 ≤ Module.finrank ℚ K := by omega
  rcases hcases with hd1 | hd2
  · by_cases hsmall : s.im < 1 / 100
    · exact finrankOne_phi_ne_zero_low_height K hd1 Φ hΦ hΦe hs_half hs_one hs_im hsmall
    · exact h1 K hd1 Φ hΦ hΦe s hs_half hs_one (not_lt.mp hsmall)
  · exact h2 K hd2 Φ hΦ hΦe s hs_half hs_one hs_im

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R2_H2_R1_H1_R2_H2_R1
