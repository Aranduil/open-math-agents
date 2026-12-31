import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R3
import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Taylor bounds from weighted ideal Möbius heat sums and Galois descent

The weighted heat transform of the inverse Euler coefficients, evaluated at
\(s-1\), has gamma factor \(\Gamma(s-1)\). Dividing by \(\Gamma(s)\)
regularizes the reciprocal automatically. Small-argument decay of the heat
sum thus gives a holomorphic continuation of the reciprocal past the left
edge of the requested disk.

The relative quotient from a normal closure supplies descent, and Cauchy's
estimate gives the exact coefficient bound at the real center indexed by j.
-/

/-! Absolute Euler product for the Dedekind zeta function.

Source: https://github.com/lefttosolve2/open-math-agents/blob/4006a32b5e/proofs/RegularPrimes.small_regular_primes.R1.H1.lean#L4915-L5072 (via LTS Wiki).
The Euler sieve and the norm-fiber argument are reused from the merged proof.
The source attributes ideal counting to Xavier Roblot in Mathlib (Apache 2.0).
-/


/- The coefficient-count argument follows Mathlib's DedekindZeta.lean by Xavier Roblot (Apache 2.0). -/
noncomputable section
open Filter Ideal NumberField Topology Asymptotics
open scoped nonZeroDivisors

namespace OMA.KummerEuler
variable (K : Type*) [Field K] [NumberField K]

theorem summable_dedekind_coeffs {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ ((Nat.card {I : Ideal (𝓞 K) // absNorm I = n}) : ℂ)) s := by
  have hlim : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, ((Nat.card {I : Ideal (𝓞 K) // absNorm I = k}) : ℝ)) / n)
      atTop (𝓝 (dedekindZeta_residue K)) := by
    refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have h := LSeriesSummable_of_sum_norm_bigO_and_nonneg
    (f := fun n ↦ ((Nat.card {I : Ideal (𝓞 K) // absNorm I = n}) : ℝ))
    (isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using hlim))
    (fun _ ↦ Nat.cast_nonneg _) zero_le_one hs
  simpa using h

private theorem fiber_sum (s : ℂ) (n : ℕ) :
    (∑' I : {I : Ideal (𝓞 K) // absNorm I = n}, LSeries.term (fun _ ↦ 1) s (absNorm I.1)) =
      LSeries.term (fun n ↦ ((Nat.card {I : Ideal (𝓞 K) // absNorm I = n}) : ℂ)) s n := by
  classical
  let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (finite_setOfPred_absNorm_eq n).fintype
  have he (I : {I : Ideal (𝓞 K) // absNorm I = n}) : absNorm I.1 = n := I.2
  simp only [he, tsum_fintype, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  by_cases hn : n = 0
  · simp [hn]
  · simp [LSeries.term_of_ne_zero hn, div_eq_mul_inv]

theorem hasSum_dedekind_ideals {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : Ideal (𝓞 K) ↦ LSeries.term (fun _ ↦ 1) s (absNorm I)) (dedekindZeta K s) := by
  classical
  let f := fun I : Ideal (𝓞 K) ↦ LSeries.term (fun _ ↦ 1) s (absNorm I)
  let e := Equiv.sigmaFiberEquiv (fun I : Ideal (𝓞 K) ↦ absNorm I)
  have hsum : Summable (fun I ↦ ‖f I‖) := by
    apply e.summable_iff.mp
    apply (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
    constructor
    · intro n
      let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} := (finite_setOfPred_absNorm_eq n).fintype
      exact Summable.of_finite
    · apply (summable_dedekind_coeffs K hs).norm.congr
      intro n
      let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} := (finite_setOfPred_absNorm_eq n).fintype
      have he (I : {I : Ideal (𝓞 K) // absNorm I = n}) : absNorm I.1 = n := I.2
      rw [← fiber_sum K s n]
      simp [e, f, Equiv.sigmaFiberEquiv, he, tsum_fintype]
  have h := (e.summable_iff.mpr hsum.of_norm).hasSum
  apply e.hasSum_iff.mp
  change HasSum _ (LSeries _ s)
  apply h.summable.hasSum_iff.mpr
  rw [h.summable.tsum_sigma]
  change (∑' n, ∑' I : {I : Ideal (𝓞 K) // absNorm I = n},
    LSeries.term (fun _ ↦ 1) s (absNorm I.1)) = _
  simp only [fiber_sum]
  rfl

end OMA.KummerEuler
end

noncomputable section
open Filter NumberField IsDedekindDomain Topology
namespace OMA.KummerEuler
variable {K : Type*} [Field K] [NumberField K]

private theorem clean_mul {S : Finset (HeightOneSpectrum (𝓞 K))} {P : HeightOneSpectrum (𝓞 K)}
    (hP : P ∉ S) (I : Ideal (𝓞 K)) : (∀ Q ∈ S, ¬Q.asIdeal ∣ P.asIdeal * I) ↔ (∀ Q ∈ S, ¬Q.asIdeal ∣ I) := by
  constructor
  · intro h Q hQ hd
    exact h Q hQ (dvd_mul_of_dvd_right hd _)
  · intro h Q hQ hd
    rcases Q.prime.dvd_mul.mp hd with hd | hd
    · have hass := (Q.prime.irreducible.dvd_irreducible_iff_associated P.prime.irreducible).mp hd
      exact hP ((HeightOneSpectrum.ext (associated_iff_eq.mp hass)) ▸ hQ)
    · exact h Q hQ hd

omit [NumberField K] in
private theorem clean_insert (S : Finset (HeightOneSpectrum (𝓞 K))) (P : HeightOneSpectrum (𝓞 K)) (I : Ideal (𝓞 K))
    [DecidableEq (HeightOneSpectrum (𝓞 K))] : (∀ Q ∈ insert P S, ¬Q.asIdeal ∣ I) ↔ ¬P.asIdeal ∣ I ∧ (∀ Q ∈ S, ¬Q.asIdeal ∣ I) := by
  simp

open Classical in
private theorem sift_sum (w : Ideal (𝓞 K) →*₀ ℂ) {z : ℂ} (hz : HasSum w z)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    HasSum (fun I ↦ if (∀ Q ∈ S, ¬Q.asIdeal ∣ I) then w I else 0) ((∏ P ∈ S, (1 - w P.asIdeal)) * z) := by
  induction S using Finset.induction_on with
  | empty => simpa using hz
  | @insert P S hP ih =>
    let take := fun I : Ideal (𝓞 K) ↦ if P.asIdeal ∣ I then
      (if (∀ Q ∈ S, ¬Q.asIdeal ∣ I) then w I else 0) else 0
    have hd : HasSum take ((w P.asIdeal) * ((∏ Q ∈ S, (1 - w Q.asIdeal)) * z)) := by
      have hinj : Function.Injective (P.asIdeal * ·) := mul_right_injective₀ P.ne_bot
      apply (hinj.hasSum_iff (f := take) ?_).mp
      · refine (ih.mul_left (w P.asIdeal)).congr_fun fun I ↦ ?_
        simp [take, Function.comp_apply, clean_mul hP, mul_ite]
      · intro I hi
        have hn : ¬ P.asIdeal ∣ I := by
          rintro ⟨J, rfl⟩
          exact hi ⟨J, rfl⟩
        simp [take, hn]
    rw [Finset.prod_insert hP, mul_assoc, sub_mul, one_mul]
    refine (ih.sub hd).congr_fun fun I ↦ ?_
    by_cases h : P.asIdeal ∣ I <;> simp [take, h]

theorem hasProd_ideal_sieve (w : Ideal (𝓞 K) →*₀ ℂ) {z : ℂ} (hz : HasSum w z) :
    HasProd (fun P : HeightOneSpectrum (𝓞 K) ↦ (1 - w P.asIdeal)⁻¹) z := by
  classical
  let val := fun (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (𝓞 K)) ↦ if (∀ Q ∈ S, ¬Q.asIdeal ∣ I) then w I else 0
  have hlim (I : Ideal (𝓞 K)) :
      Tendsto (fun S ↦ val S I) atTop (𝓝 (if I = 1 then 1 else 0)) := by
    by_cases hI : I = 1
    · subst I
      have hone (S : Finset (HeightOneSpectrum (𝓞 K))) : (∀ P ∈ S, ¬P.asIdeal ∣ (1 : Ideal (𝓞 K))) := fun P _ hd ↦ P.prime.not_isUnit (isUnit_iff_dvd_one.mpr hd)
      simp only [val, if_pos (hone _), map_one]
      exact tendsto_const_nhds
    · by_cases h0 : I = 0
      · subst I
        simp only [val, map_zero, ite_self, if_neg hI]
        exact tendsto_const_nhds
      obtain ⟨J, hJ, hd⟩ := WfDvdMonoid.exists_irreducible_factor (fun hu ↦ hI (by simpa only [Ideal.one_eq_top] using (Ideal.isUnit_iff.mp hu))) h0
      let P : HeightOneSpectrum (𝓞 K) := ⟨J, (Ideal.prime_iff_isPrime hJ.ne_zero).mp hJ.prime, hJ.ne_zero⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ({P} : Finset (HeightOneSpectrum (𝓞 K)))] with S hS
      have hn : ¬ (∀ Q ∈ S, ¬Q.asIdeal ∣ I) := fun h ↦ h P (hS (Finset.mem_singleton_self _)) hd
      simp only [val, if_neg hn, if_neg hI]
  have hdom : ∀ᶠ S in atTop, ∀ I, ‖val S I‖ ≤ ‖w I‖ :=
    .of_forall (fun S I ↦ by
      unfold val
      by_cases h : ∀ Q ∈ S, ¬Q.asIdeal ∣ I
      · rw [if_pos h]
      · rw [if_neg h, norm_zero]
        exact norm_nonneg _)
  have hlimit := tendsto_tsum_of_dominated_convergence hz.summable.norm hlim hdom
  have h1 : Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 K)) ↦ (∏ P ∈ S, (1 - w P.asIdeal)) * z) atTop (𝓝 1) := by
    simpa only [val, (sift_sum w hz _).tsum_eq, tsum_ite_eq] using hlimit
  have hz0 : z ≠ 0 := by
    intro hz0
    simp [hz0] at h1
  have hinv := (tendsto_const_nhds (x := z)).div h1 (by norm_num : (1 : ℂ) ≠ 0)
  change Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 K)) ↦ ∏ P ∈ S, (1 - w P.asIdeal)⁻¹) atTop (𝓝 z)
  simpa [Finset.prod_inv_distrib, div_eq_mul_inv, mul_inv_rev, ← mul_assoc, hz0] using
    (show Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 K)) ↦ z / ((∏ P ∈ S, (1 - w P.asIdeal)) * z)) atTop (𝓝 (z / 1)) from hinv)

end OMA.KummerEuler

open Complex Filter Ideal IsDedekindDomain NumberField UniqueFactorizationMonoid
open scoped Topology

namespace ERHIdealMobiusProduct

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private theorem primeProd_ne_zero (S : Finset (HeightOneSpectrum (𝓞 K))) : (∏ P ∈ S, P.asIdeal) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun P _ => P.ne_bot

private theorem ideal_factors (S : Finset (HeightOneSpectrum (𝓞 K))) :
    normalizedFactors ((∏ P ∈ S, P.asIdeal)) = S.val.map HeightOneSpectrum.asIdeal := by
  change normalizedFactors (S.val.map HeightOneSpectrum.asIdeal).prod =
    S.val.map HeightOneSpectrum.asIdeal
  apply normalizedFactors_prod_of_prime
  intro I hI
  obtain ⟨P, _, rfl⟩ := Multiset.mem_map.mp hI
  exact P.prime

omit [NumberField K] in
private theorem asIdeal_injective :
    Function.Injective (HeightOneSpectrum.asIdeal : HeightOneSpectrum (𝓞 K) → Ideal (𝓞 K)) :=
  fun _ _ h => HeightOneSpectrum.ext h

private theorem primeProd_injective :
    Function.Injective (fun T : Finset (HeightOneSpectrum (𝓞 K)) => ∏ P ∈ T, P.asIdeal) := by
  intro S T h
  change (∏ P ∈ S, P.asIdeal) = (∏ P ∈ T, P.asIdeal) at h
  apply Finset.val_inj.mp
  apply Multiset.map_injective asIdeal_injective
  rw [← ideal_factors, ← ideal_factors, h]

private theorem primeProd_squarefree (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Squarefree ((∏ P ∈ S, P.asIdeal)) := by
  rw [squarefree_iff_nodup_normalizedFactors (primeProd_ne_zero S), ideal_factors]
  exact S.nodup.map asIdeal_injective

private theorem primeProd_range {I : Ideal (𝓞 K)} (hI : Squarefree I) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), (∏ P ∈ S, P.asIdeal) = I := by
  classical
  let T := (normalizedFactors I).toFinset
  let extract : {J // J ∈ T} ↪ HeightOneSpectrum (𝓞 K) :=
    ⟨fun J =>
      let hJ : Prime J.1 := prime_of_normalized_factor _ (Multiset.mem_toFinset.mp J.2)
      ⟨J.1, (Ideal.prime_iff_isPrime hJ.ne_zero).mp hJ, hJ.ne_zero⟩,
      fun _ _ he => Subtype.ext (congrArg HeightOneSpectrum.asIdeal he)⟩
  refine ⟨T.attach.map extract, ?_⟩
  rw [Finset.prod_map]
  change (∏ J ∈ T.attach, J.1) = I
  have hatt : (∏ J ∈ T.attach, J.1) = ∏ J ∈ T, J :=
    Finset.prod_attach T (fun J => J)
  rw [hatt]
  rw [Finset.prod_eq_multiset_prod, Multiset.map_id', show T.val = (normalizedFactors I).dedup from
    Multiset.toFinset_val _, Multiset.dedup_eq_self.mpr ((squarefree_iff_nodup_normalizedFactors hI.ne_zero).mp hI),
    Ideal.prod_normalizedFactors_eq_self hI.ne_zero]

private theorem moebius_primeProd (S : Finset (HeightOneSpectrum (𝓞 K))) :
    moebius ((∏ P ∈ S, P.asIdeal)) = (-1) ^ S.card := by
  rw [(primeProd_squarefree S).moebius_eq]
  congr 1
  rw [show (factors ((∏ P ∈ S, P.asIdeal))).card = (normalizedFactors ((∏ P ∈ S, P.asIdeal))).card by
    unfold normalizedFactors
    rw [Multiset.card_map], ideal_factors, Multiset.card_map]
  rfl

private theorem norm_moebius_le_one (I : Ideal (𝓞 K)) : ‖(moebius I : ℂ)‖ ≤ 1 := by
  by_cases hI : Squarefree I
  · rw [hI.moebius_eq]
    simp
  · simp [moebius_of_not_squarefree hI]

/-- Expand the inverse Euler product as a series over squarefree ideals. -/
theorem hasProd_of_ideal_moebius (w : Ideal (𝓞 K) →*₀ ℂ)
    (hw : Summable fun I => ‖w I‖) :
    HasProd (fun P : HeightOneSpectrum (𝓞 K) => 1 - w P.asIdeal)
      (∑' I : Ideal (𝓞 K), (moebius I : ℂ) * w I) := by
  let f (I : Ideal (𝓞 K)) := (moebius I : ℂ) * w I
  have hnorm I : ‖f I‖ ≤ ‖w I‖ := by
    change ‖(moebius I : ℂ) * w I‖ ≤ ‖w I‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_moebius_le_one I)
  have hs : Summable f := (hw.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm).of_norm
  have hrange : ∀ I ∉ Set.range (fun T : Finset (HeightOneSpectrum (𝓞 K)) => ∏ P ∈ T, P.asIdeal), f I = 0 := by
    intro I hI
    have hn : ¬ Squarefree I := fun h => hI (primeProd_range h)
    simp [f, moebius_of_not_squarefree hn]
  have hcomp := (primeProd_injective.hasSum_iff (f := f) hrange).2 hs.hasSum
  have hprod (S : Finset (HeightOneSpectrum (𝓞 K))) :
      f ((∏ P ∈ S, P.asIdeal)) = ∏ P ∈ S, -w P.asIdeal := by
    change (moebius ((∏ P ∈ S, P.asIdeal)) : ℂ) * w ((∏ P ∈ S, P.asIdeal)) = _
    rw [moebius_primeProd, Int.cast_pow, Int.cast_neg, Int.cast_one, map_prod]
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun P _ => neg_one_mul (w P.asIdeal)
  have h := hasProd_one_add_of_hasSum_prod (f := fun P : HeightOneSpectrum (𝓞 K) => -w P.asIdeal)
    (hcomp.congr_fun (fun S => (hprod S).symm))
  simpa only [sub_eq_add_neg] using h

@[simp] theorem coeff_zero (K : Type) [Field K] [NumberField K] : (fun n : ℕ => ∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
      (moebius I.1 : ℂ)) 0 = 0 := by
  have he (I : {I : Ideal (𝓞 K) // Ideal.absNorm I = 0}) : (moebius I.1 : ℂ) = 0 := by
    have hI : I.1 = 0 := Ideal.absNorm_eq_zero_iff.mp I.2
    rw [hI, moebius_zero, Int.cast_zero]
  simp [he]

theorem norm_coeff_le (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ‖(fun n : ℕ => ∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
      (moebius I.1 : ℂ)) n‖ ≤ ((Nat.card {I : Ideal (𝓞 K) // absNorm I = n}) : ℝ) := by
  classical
  let : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).fintype
  dsimp only
  rw [tsum_fintype, Nat.card_eq_fintype_card]
  calc
    _ ≤ ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, ‖(moebius I.1 : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, (1 : ℝ) :=
      Finset.sum_le_sum (fun I _ => norm_moebius_le_one I.1)
    _ = _ := by simp

set_option maxHeartbeats 500000 in
/-- The coefficient series is absolutely convergent and is the inverse
Dedekind zeta series to the right of one. -/
theorem coeff_LSeries (K : Type) [Field K] [NumberField K] (s : ℂ)
    (hs : 1 < s.re) :
    let a := (fun n : ℕ => ∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
      (moebius I.1 : ℂ))
    LSeriesSummable a s ∧ LSeries a s * dedekindZeta K s = 1 := by
  intro a
  classical
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  let w : Ideal (𝓞 K) →*₀ ℂ :=
    { toFun := fun I ↦ (Ideal.absNorm I : ℂ) ^ (-s)
      map_zero' := by simp only [map_zero, Nat.cast_zero, Complex.zero_cpow (neg_ne_zero.mpr hs0)]
      map_one' := by simp only [map_one, Nat.cast_one, Complex.one_cpow]
      map_mul' := fun I J ↦ by rw [map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow] }
  have hw_eq (I : Ideal (𝓞 K)) : w I = LSeries.term (fun _ => 1) s I.absNorm := by
    change (I.absNorm : ℂ) ^ (-s) = _
    rcases eq_or_ne I.absNorm 0 with hn | hn
    · simp [hn, hs0]
    · rw [LSeries.term_of_ne_zero hn, cpow_neg, one_div]
  have hw : HasSum w (dedekindZeta K s) :=
    (OMA.KummerEuler.hasSum_dedekind_ideals K hs).congr_fun
      hw_eq
  have hζ := OMA.KummerEuler.hasProd_ideal_sieve w hw
  have hμ := hasProd_of_ideal_moebius w hw.summable.norm
  have hterm (P : HeightOneSpectrum (𝓞 K)) : 1 - w P.asIdeal ≠ 0 := by
    have hnorm0 : Ideal.absNorm P.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr P.ne_bot
    have hnorm1 : Ideal.absNorm P.asIdeal ≠ 1 := by
      intro h
      exact P.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    have hn : (1 : ℝ) < Ideal.absNorm P.asIdeal := by
      exact_mod_cast (by omega : 1 < Ideal.absNorm P.asIdeal)
    have hsmall : ‖w P.asIdeal‖ < 1 := by
      change ‖(Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ < 1
      rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hn), neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg hn (by linarith)
    intro h
    have he := (sub_eq_zero.mp h).symm
    simp [he] at hsmall
  have hmul : (∑' I : Ideal (𝓞 K), (moebius I : ℂ) * w I) * dedekindZeta K s = 1 :=
    ((hμ.mul hζ).congr_fun (fun P => (mul_inv_cancel₀ (hterm P)).symm)).unique hasProd_one
  have hnormSum : Summable (fun I : Ideal (𝓞 K) => ‖(moebius I : ℂ) * w I‖) :=
    hw.summable.norm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun I => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_moebius_le_one I))
  have hGrouped :
      (∑' I : Ideal (𝓞 K), (moebius I : ℂ) * w I) = LSeries a s := by
    let e := Equiv.sigmaFiberEquiv (fun I : Ideal (𝓞 K) => I.absNorm)
    rw [← e.tsum_eq]
    change (∑' p, ((fun I : Ideal (𝓞 K) => (moebius I : ℂ) * w I) ∘ e) p) =
      LSeries a s
    rw [(e.summable_iff.mpr hnormSum.of_norm).tsum_sigma]
    change (∑' n, ∑' I : {I : Ideal (𝓞 K) // I.absNorm = n}, (moebius I.1 : ℂ) * w I.1) =
      ∑' n, LSeries.term a s n
    apply tsum_congr
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have hz (I : {I : Ideal (𝓞 K) // I.absNorm = 0}) : w I.1 = 0 := by
        have hI : I.1 = 0 := Ideal.absNorm_eq_zero_iff.mp I.2
        rw [hI, map_zero]
      simp [hz]
    · have hwI (I : {I : Ideal (𝓞 K) // I.absNorm = n}) : w I.1 = ((n : ℂ) ^ s)⁻¹ := by
        change (I.1.absNorm : ℂ) ^ (-s) = _
        rw [I.2, cpow_neg]
      rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv]
      dsimp [a]
      rw [← tsum_mul_right]
      exact tsum_congr (fun I => by rw [hwI I])
  constructor
  · have hdom (n : ℕ) : ‖LSeries.term a s n‖ ≤
        ‖LSeries.term (fun j => ((Nat.card {I : Ideal (𝓞 K) // absNorm I = j}) : ℂ)) s n‖ := by
      apply LSeries.norm_term_le
      simpa only [Complex.norm_natCast] using norm_coeff_le K n
    exact ((OMA.KummerEuler.summable_dedekind_coeffs K hs).norm.of_nonneg_of_le
      (fun _ => norm_nonneg _) hdom).of_norm
  · rw [← hGrouped]
    exact hmul

end ERHIdealMobiusProduct

open Complex Filter MeasureTheory Set Asymptotics
open scoped Topology

namespace ERHHeatMellin

private theorem kernel_integral {s : ℂ} (hs : 0 < s.re) {r : ℝ} (hr : 0 < r) :
    (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * (Real.exp (-r * x) : ℂ)) =
      (r : ℂ) ^ (-s) * Gamma s := by
  simpa only [ofReal_exp, ofReal_neg, ofReal_mul, neg_mul, one_div,
    Complex.inv_cpow_ofReal_nonneg hr.le, ← cpow_neg] using
    Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hr

private theorem norm_kernel {s : ℂ} {r x : ℝ} (hx : 0 < x) (a : ℂ) :
    ‖(x : ℂ) ^ (s - 1) * (a * (Real.exp (-r * x) : ℂ))‖ =
      ‖a‖ * (x ^ (s.re - 1) * Real.exp (-r * x)) := by
  rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  ring

/-- Mellin inversion here only uses absolute convergence on the Euler side. -/
theorem mellin_heat_eq {a : ℕ → ℂ} (ha0 : a 0 = 0) {s : ℂ} (hs : 0 < s.re)
    (ha : LSeriesSummable a s) :
    mellin ((fun x : ℝ => ∑' n : ℕ, a n * (Real.exp (-(n : ℝ) * x) : ℂ))) s = Gamma s * LSeries a s := by
  let f (n : ℕ) (x : ℝ) := (x : ℂ) ^ (s - 1) * (a n * (Real.exp (-(n : ℝ) * x) : ℂ))
  have hnorm (n : ℕ) :
      (∫ x in Ioi (0 : ℝ), ‖f n x‖) = Real.Gamma s.re * ‖LSeries.term a s n‖ := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f, ha0, LSeries.term]
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    calc
      _ = ∫ x in Ioi (0 : ℝ), ‖a n‖ * (x ^ (s.re - 1) * Real.exp (-(n : ℝ) * x)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        exact fun x hx => norm_kernel hx _
      _ = _ := by
        rw [integral_const_mul]
        simp_rw [neg_mul]
        rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hs hnpos,
          LSeries.term_of_ne_zero hn, norm_div, ← ofReal_natCast,
          norm_cpow_eq_rpow_re_of_pos hnpos, one_div, Real.inv_rpow hnpos.le]
        ring
  have hint (n : ℕ) : IntegrableOn (f n) (Ioi (0 : ℝ)) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f, ha0]
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hbase : MellinConvergent (fun x : ℝ => (Real.exp (-x) : ℂ)) s := by
      unfold MellinConvergent
      refine (GammaIntegral_convergent hs).congr_fun ?_ measurableSet_Ioi
      intro x hx
      simp only [smul_eq_mul, ofReal_exp, ofReal_neg, mul_comm]
    have hscaled := (MellinConvergent.comp_mul_left (s := s) hnpos).2 hbase
    have hs' : IntegrableOn
        (fun x : ℝ => a n * ((x : ℂ) ^ (s - 1) * (Real.exp (-((n : ℝ) * x)) : ℂ)))
        (Ioi (0 : ℝ)) := by
      simpa only [MellinConvergent, IntegrableOn, smul_eq_mul] using hscaled.const_mul (a n)
    refine hs'.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [f, neg_mul]
    ring
  have hsum : Summable (fun n : ℕ => ∫ x in Ioi (0 : ℝ), ‖f n x‖) := by
    simp_rw [hnorm]
    exact ha.norm.mul_left _
  have hterm (n : ℕ) :
      (∫ x in Ioi (0 : ℝ), f n x) = Gamma s * LSeries.term a s n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f, ha0, LSeries.term]
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hncast : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hfn : f n = fun x : ℝ =>
        a n * ((x : ℂ) ^ (s - 1) * (Real.exp (-(n : ℝ) * x) : ℂ)) := by
      funext x
      dsimp [f]
      ring
    rw [hfn, integral_const_mul, kernel_integral hs hnpos, LSeries.term_of_ne_zero hn]
    simp only [ofReal_natCast, cpow_neg, div_eq_mul_inv]
    ring
  unfold mellin
  calc
    _ = ∫ x in Ioi (0 : ℝ), ∑' n, f n x := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      simp only [smul_eq_mul, tsum_mul_left, f]
    _ = ∑' n, ∫ x in Ioi (0 : ℝ), f n x :=
      (integral_tsum_of_summable_integral_norm hint hsum).symm
    _ = _ := by simp_rw [hterm, LSeries, tsum_mul_left]

private theorem heat_term_le {a : ℕ → ℂ} (ha0 : a 0 = 0) {x c : ℝ}
    (hc : 0 < c) (hx : c ≤ x) (n : ℕ) :
    ‖a n * (Real.exp (-(n : ℝ) * x) : ℂ)‖ ≤
      (2 / c ^ 2) * ‖LSeries.term a 2 n‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ha0]
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hnx : (n : ℝ) * c ≤ n * x := mul_le_mul_of_nonneg_left hx hnpos.le
  have hnc : 0 ≤ (n : ℝ) * c := mul_nonneg hnpos.le hc.le
  have h := Real.quadratic_le_exp_of_nonneg hnc
  have hpos : 0 < (n : ℝ) ^ 2 * c ^ 2 := by positivity
  have he : Real.exp (-(n : ℝ) * x) ≤ 2 / ((n : ℝ) ^ 2 * c ^ 2) := by
    rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _), div_mul_eq_mul_div,
      le_div_iff₀ hpos, one_mul]
    calc
      (n : ℝ) ^ 2 * c ^ 2 = 2 * (((n : ℝ) * c) ^ 2 / 2) := by ring
      _ ≤ 2 * Real.exp ((n : ℝ) * c) := by linarith
      _ ≤ 2 * Real.exp ((n : ℝ) * x) := by gcongr
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, LSeries.term_of_ne_zero hn,
    cpow_ofNat, norm_div, norm_pow, Complex.norm_natCast]
  calc
    _ ≤ ‖a n‖ * (2 / ((n : ℝ) ^ 2 * c ^ 2)) :=
      mul_le_mul_of_nonneg_left he (norm_nonneg _)
    _ = _ := by field_simp

theorem heat_continuousOn {a : ℕ → ℂ} (ha0 : a 0 = 0) (ha : LSeriesSummable a 2) :
    ContinuousOn ((fun x : ℝ => ∑' n : ℕ, a n * (Real.exp (-(n : ℝ) * x) : ℂ))) (Ioi 0) := by
  intro x hx
  have hhalf : (0 : ℝ) < x / 2 := half_pos hx
  have hc : ContinuousOn ((fun x : ℝ => ∑' n : ℕ, a n * (Real.exp (-(n : ℝ) * x) : ℂ))) (Ioi (x / 2)) := by
    refine continuousOn_tsum (fun n => ?_) (ha.norm.mul_left (2 / (x / 2) ^ 2)) ?_
    · fun_prop
    · exact fun n y hy => heat_term_le ha0 hhalf hy.le n
  exact (hc.continuousAt (isOpen_Ioi.mem_nhds (show x ∈ Ioi (x / 2) from mem_Ioi.mpr (half_lt_self (mem_Ioi.mp hx))))).continuousWithinAt

theorem heat_exp_decay {a : ℕ → ℂ} (ha0 : a 0 = 0) (ha : LSeriesSummable a 2) :
    (fun x : ℝ => ∑' n : ℕ, a n * (Real.exp (-(n : ℝ) * x) : ℂ)) =O[atTop] fun x : ℝ => Real.exp (-(1 / 2) * x) := by
  refine IsBigO.of_bound (8 * ∑' n, ‖LSeries.term a 2 n‖) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hbound (n : ℕ) : ‖a n * (Real.exp (-(n : ℝ) * x) : ℂ)‖ ≤
      8 * ‖LSeries.term a 2 n‖ * Real.exp (-(1 / 2) * x) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ha0]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hb := heat_term_le ha0 (c := (1 / 2 : ℝ)) (x := x / 2) (by norm_num) (by linarith) n
    rw [show (2 : ℝ) / (1 / 2) ^ (2 : ℕ) = 8 by norm_num] at hb
    have he : Real.exp (-(n : ℝ) * (x / 2)) ≤ Real.exp (-(1 / 2) * x) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hn1) (zero_le_one.trans hx)]
    rw [show -(n : ℝ) * x = -(n : ℝ) * (x / 2) + -(n : ℝ) * (x / 2) by ring,
      Real.exp_add, ofReal_mul, ← mul_assoc, norm_mul, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul hb he (Real.exp_pos _).le (by positivity)
  have hs : Summable (fun n => 8 * ‖LSeries.term a 2 n‖ * Real.exp (-(1 / 2) * x)) :=
    (ha.norm.mul_left 8).mul_right _
  have hs' := hs.of_nonneg_of_le (fun n => norm_nonneg _) hbound
  calc
    _ ≤ ∑' n, ‖a n * (Real.exp (-(n : ℝ) * x) : ℂ)‖ := norm_tsum_le_tsum_norm hs'
    _ ≤ ∑' n, 8 * ‖LSeries.term a 2 n‖ * Real.exp (-(1 / 2) * x) :=
      hs'.tsum_le_tsum hbound hs
    _ = _ := by simp only [tsum_mul_right, tsum_mul_left]

end ERHHeatMellin

open Complex Filter Set MeasureTheory Asymptotics NumberField
open scoped Topology

namespace ERHWeightedHeat

open ERHHeatMellin

theorem shifted_term (a : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    LSeries.term (fun n => a n / (n : ℂ)) (s - 1) n = LSeries.term a s n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, div_div]
  congr 1
  calc
    _ = (n : ℂ) ^ (1 : ℂ) * (n : ℂ) ^ (s - 1) := by rw [cpow_one]
    _ = _ := by rw [← cpow_add _ _ hnc, add_comm, sub_add_cancel]

/-- Weighting by one over the norm shifts the Mellin variable by one.
The gamma recurrence then incorporates the factor which clears the pole. -/
theorem reciprocal_of_weighted_heat (K : Type) [Field K] [NumberField K] {a : ℕ → ℂ}
    (heuler : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s ∧ LSeries a s * dedekindZeta K s = 1)
    {b : ℝ} (hb0 : 0 < b)
    (hsmall : (fun x : ℝ => ∑' n : ℕ, (a n / (n : ℂ)) * (Real.exp (-(n : ℝ) * x) : ℂ)) =O[𝓝[>] (0 : ℝ)] fun x : ℝ => x ^ (1 - b)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z : ℂ | b < z.re} ∧
      ∀ z : ℂ, 1 < z.re → F z = ((z - 1) * dedekindZeta K z)⁻¹ := by
  let c (n : ℕ) := a n / (n : ℂ)
  let M := mellin ((fun x : ℝ => ∑' n : ℕ, c n * (Real.exp (-(n : ℝ) * x) : ℂ)))
  have hc0 : c 0 = 0 := by simp [c]
  have hc₂ : LSeriesSummable c 2 := by
    have h₃ := (heuler 3 (by norm_num)).1
    unfold LSeriesSummable at h₃ ⊢
    have h (n : ℕ) : LSeries.term c 2 n = LSeries.term a 3 n := by
      simpa only [show (3 : ℂ) - 1 = 2 by norm_num, c] using shifted_term a 3 n
    exact h₃.congr (fun n => (h n).symm)
  have hcSmall : (fun x : ℝ => ∑' n : ℕ, c n * (Real.exp (-(n : ℝ) * x) : ℂ)) =O[𝓝[>] (0 : ℝ)] fun x : ℝ => x ^ (-(b - 1)) := by
    rw [neg_sub]
    exact hsmall
  refine ⟨fun z => M (z - 1) / Gamma z, ?_, ?_⟩
  · intro z hz
    have hz' : b - 1 < (z - 1).re := by
      rw [sub_re, one_re]
      exact sub_lt_sub_right hz _
    have hM : DifferentiableAt ℂ M (z - 1) :=
      mellin_differentiableAt_of_isBigO_rpow_exp (a := 1 / 2) (by norm_num)
        ((heat_continuousOn hc0 hc₂).locallyIntegrableOn measurableSet_Ioi)
        (heat_exp_decay hc0 hc₂) hcSmall hz'
    have hz0 : 0 < z.re := hb0.trans hz
    have hΓ : DifferentiableAt ℂ Gamma z :=
      differentiableAt_Gamma z (fun n he => by
        rw [he, neg_re, natCast_re] at hz0
        linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ((hM.comp z (differentiableAt_id.sub_const 1)).div hΓ
      (Gamma_ne_zero_of_re_pos hz0)).differentiableWithinAt
  · intro z hz
    have hs : 0 < (z - 1).re := by rw [sub_re, one_re]; linarith
    have hs0 : z - 1 ≠ 0 := fun he => by simp [he] at hs
    have hcg (n : ℕ) : LSeries.term c (z - 1) n = LSeries.term a z n := shifted_term a z n
    have hc : LSeriesSummable c (z - 1) := by
      unfold LSeriesSummable
      exact (heuler z hz).1.congr (fun n => (hcg n).symm)
    have hL : LSeries c (z - 1) = LSeries a z := by
      unfold LSeries
      exact tsum_congr hcg
    have hΓ : Gamma z = (z - 1) * Gamma (z - 1) := by
      simpa only [sub_add_cancel] using Gamma_add_one (z - 1) hs0
    have hΓ0 : Gamma (z - 1) ≠ 0 := Gamma_ne_zero_of_re_pos hs
    change mellin ((fun x : ℝ => ∑' n : ℕ, c n * (Real.exp (-(n : ℝ) * x) : ℂ))) (z - 1) / Gamma z = _
    rw [mellin_heat_eq hc0 hs hc, hL, hΓ]
    calc
      _ = LSeries a z / (z - 1) := by field_simp
      _ = _ := by
        rw [eq_inv_of_mul_eq_one_left (heuler z hz).2, div_eq_mul_inv, mul_inv_rev]

end ERHWeightedHeat

open Complex Filter Metric Set
open scoped Topology NNReal ENNReal

namespace ERHRealCenterTaylor

/-- The estimate uses analyticity on a half-plane whose boundary leaves positive
slack beyond the requested disk. Agreement of germs suffices. -/
theorem coefficient_bound_of_halfPlane {F G : ℂ → ℂ} {A r b : ℝ}
    (hr : 0 < r) (hgap : r < A - b)
    (hG : DifferentiableOn ℂ G {z : ℂ | b < z.re})
    (hFG : F =ᶠ[𝓝 (A : ℂ)] G) :
    ∃ C : ℝ, ∀ k : ℕ,
      ‖iteratedDeriv k F (A : ℂ) / (k.factorial : ℂ)‖ * r ^ k ≤ C := by
  let R : ℝ≥0 := ⟨(r + (A - b)) / 2, by linarith⟩
  have hR : 0 < R := by change 0 < (r + (A - b)) / 2; linarith
  have hRgap : (R : ℝ) < A - b := by change (r + (A - b)) / 2 < A - b; linarith
  have hrR : r < (R : ℝ) := by change r < (r + (A - b)) / 2; linarith
  have hball : closedBall (A : ℂ) (R : ℝ) ⊆ {z : ℂ | b < z.re} := by
    intro z hz
    have hzR : ‖(A : ℂ) - z‖ ≤ (R : ℝ) := by
      simpa only [← dist_eq_norm, dist_comm] using mem_closedBall.mp hz
    have hzre : A - z.re ≤ ‖(A : ℂ) - z‖ := by
      simpa only [sub_re, ofReal_re] using re_le_norm ((A : ℂ) - z)
    change b < z.re
    linarith
  let p := cauchyPowerSeries G (A : ℂ) R
  have hp : HasFPowerSeriesOnBall G p (A : ℂ) R :=
    (hG.mono hball).hasFPowerSeriesOnBall hR
  let a (k : ℕ) := iteratedDeriv k G (A : ℂ) / (k.factorial : ℂ)
  have ha : HasFPowerSeriesAt G (FormalMultilinearSeries.ofScalars ℂ a) (A : ℂ) :=
    hp.analyticAt.hasFPowerSeriesAt
  have heq : FormalMultilinearSeries.ofScalars ℂ a = p :=
    ha.eq_formalMultilinearSeries hp.hasFPowerSeriesAt
  let rNN : ℝ≥0 := ⟨r, hr.le⟩
  have hlt : (rNN : ℝ≥0∞) < p.radius := by
    apply lt_of_lt_of_le _ hp.r_le
    rw [ENNReal.coe_lt_coe]
    exact hrR
  obtain ⟨C, _, hC⟩ := p.norm_mul_pow_le_of_lt_radius hlt
  refine ⟨C, fun k => ?_⟩
  have hk := hC k
  rw [← heq, FormalMultilinearSeries.ofScalars_norm] at hk
  rw [hFG.iteratedDeriv_eq]
  exact hk

end ERHRealCenterTaylor

namespace OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R3_H2_R1

/-- Cancellation for the exponentially smoothed, norm-weighted ideal Möbius
sum of a Galois number field. The coefficient at norm zero is zero. -/
def H1 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], IsGalois ℚ L →
    ∀ b : ℝ, 1 / 2 < b →
      let a (n : ℕ) : ℂ :=
        ∑' I : {I : Ideal (𝓞 L) // Ideal.absNorm I = n},
          (UniqueFactorizationMonoid.moebius I.1 : ℂ)
      (fun t : ℝ => ∑' n : ℕ, (a n / (n : ℂ)) * Real.exp (-(n : ℝ) * t))
        =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (1 - b))

/-- A relative zeta quotient only on the half-plane needed for descent
from an overfield which is Galois over the rationals. -/
def H2 : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L], IsGalois K L → IsGalois ℚ L →
    ∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q {s : ℂ | (1 / 2 : ℝ) < s.re} ∧
      ∀ s : ℂ, 1 < s.re → Q s * dedekindZeta K s = dedekindZeta L s

theorem reciprocal_for_number_field (hheat : H1) (hquot : H2)
    (K : Type) [Field K] [NumberField K] {b : ℝ} (hb : 1 / 2 < b) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z : ℂ | b < z.re} ∧
      ∀ z : ℂ, 1 < z.re → F z = ((z - 1) * dedekindZeta K z)⁻¹ := by
  have : Algebra.IsAlgebraic ℚ K := NumberField.isAlgebraic K
  have : IsAlgClosure ℚ (AlgebraicClosure K) :=
    { isAlgebraic := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K),
      isAlgClosed := inferInstance }
  let L := IntermediateField.normalClosure ℚ K (AlgebraicClosure K)
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have hL : IsGalois ℚ L := IsGalois.normalClosure ℚ K (AlgebraicClosure K)
  have hrel : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  let a (n : ℕ) : ℂ :=
    ∑' I : {I : Ideal (𝓞 L) // Ideal.absNorm I = n},
      (UniqueFactorizationMonoid.moebius I.1 : ℂ)
  have hh : (fun t : ℝ => ∑' n : ℕ, (a n / (n : ℂ)) * Real.exp (-(n : ℝ) * t))
      =O[𝓝[>] (0 : ℝ)] fun t : ℝ => t ^ (1 - b) := hheat L hL b hb
  have heuler (z : ℂ) (hz : 1 < z.re) :
      LSeriesSummable a z ∧ LSeries a z * dedekindZeta L z = 1 :=
    ERHIdealMobiusProduct.coeff_LSeries L z hz
  obtain ⟨F, hF, hF_eq⟩ := ERHWeightedHeat.reciprocal_of_weighted_heat L
    heuler (by linarith) hh
  obtain ⟨Q, hQ, hQ_eq⟩ := hquot K L hrel hL
  refine ⟨fun s => F s * Q s, hF.mul (hQ.mono (fun z hz => hb.trans hz)), ?_⟩
  intro z hz
  have hZ : dedekindZeta L z ≠ 0 := by
    intro he
    simpa [he] using (heuler z hz).2
  have hz1 : z - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    rintro rfl
    simp at hz
  apply eq_inv_of_mul_eq_one_left
  calc
    _ = F z * ((z - 1) * (Q z * dedekindZeta K z)) := by ring
    _ = F z * ((z - 1) * dedekindZeta L z) := by rw [hQ_eq z hz]
    _ = 1 := by rw [hF_eq z hz, inv_mul_cancel₀ (mul_ne_zero hz1 hZ)]

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R3.H2 := by
  intro heatBound quotient K _ _ j
  let X := (2 : ℝ) ^ j
  let δ : ℝ := 1 / ((j : ℝ) + 1)
  let b : ℝ := 1 / 2 + δ / 2
  let r : ℝ := X + 3 / 2 - δ
  let A : ℝ := 2 + X
  let T (z : ℂ) := ((z - 1) * dedekindZeta K z)⁻¹
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    change 1 / ((j : ℝ) + 1) ≤ 1
    exact (div_le_one (by positivity : 0 < (j : ℝ) + 1)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hX : 0 < X := by positivity
  have hb : (1 / 2 : ℝ) < b := by dsimp [b]; linarith
  have hr : 0 < r := by dsimp [r]; linarith
  have hgap : r < A - b := by dsimp [r, A, b]; linarith
  obtain ⟨F, hF, hF_eq⟩ := reciprocal_for_number_field heatBound quotient K hb
  have hG : T =ᶠ[𝓝 (A : ℂ)] F := by
    have hA : (A : ℂ) ∈ {z : ℂ | 1 < z.re} := by
      change 1 < (A : ℂ).re
      rw [ofReal_re]
      dsimp [A]
      linarith
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hA] with z hz
    exact (hF_eq z hz).symm
  refine ⟨j, le_rfl, ?_⟩
  exact ERHRealCenterTaylor.coefficient_bound_of_halfPlane hr hgap hF hG

end OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R3_H2_R1
