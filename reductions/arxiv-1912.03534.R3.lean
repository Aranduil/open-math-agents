import OMAStatements.S_arxiv_1912_03534
import Mathlib

/-!
# Reduction of Luzin's spherical Fourier conjecture to uniform weak-type (2, 2) maximal bounds

Source: https://arxiv.org/abs/1912.03534

We reduce almost everywhere convergence of spherical partial sums `S_λ f(x)` for `f ∈ L²(𝕋^N)`
(`OMA.S_arxiv_1912_03534.main`) to two clean quantitative weak-type `(2, 2)` maximal inequalities
stated purely on finite trigonometric polynomials and finite squared-radius truncations:

* `H1`: Carleson's weak-type `(2, 2)` maximal inequality in dimension `N = 1`.
* `H2`: Higher-dimensional (`N ≥ 2`) spherical weak-type `(2, 2)` maximal inequality.

Inside the reduction we prove:
1. The `N = 0` base case directly.
2. Exact discretization of the real radius `λ ≥ 0` to integer squared-radius `k = ⌊λ²⌋₊`.
3. Exact recovery `S_{√k}(P) = P` for finite trigonometric polynomials `P` at all large `k`,
   and Parseval's identity `‖P‖_{L²}² = ∑ |c_n|²`.
4. Extension of the uniform weak-type `(2, 2)` bound from finite trigonometric polynomials and
   finite truncations `K` to all `f ∈ L²(𝕋^N)` and the full discrete spherical maximal operator.
5. The Banach–Stein density transfer from the weak-type `(2, 2)` maximal inequality to
   almost everywhere convergence `S_λ f(x) → f(x)` as `λ → ∞`.
-/

namespace OMA.R_arxiv_1912_03534_R3

open OMA.S_arxiv_1912_03534 MeasureTheory Filter Topology UnitAddTorus Finset
open scoped ENNReal

noncomputable section

private lemma range_succ_nonempty (K : ℕ) : (Finset.range (K + 1)).Nonempty :=
  ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩

/-- Trigonometric polynomial on `𝕋^N` with finitely supported Fourier coefficients `c`. -/
private def trigPoly (N : ℕ) (c : (Fin N → ℤ) →₀ ℂ) (x : UnitAddTorus (Fin N)) : ℂ :=
  ∑ n ∈ c.support, c n * mFourier n x

/-- The discrete spherical partial sum of `f` at squared-radius `k : ℕ`:
`S_{√k} f(x) = ∑_{|n|² ≤ k} f̂(n) e^{2πi ⟨n, x⟩}`. -/
private def discreteSphericalPartialSum (N : ℕ) (f : UnitAddTorus (Fin N) → ℂ) (k : ℕ)
    (x : UnitAddTorus (Fin N)) : ℂ :=
  sphericalPartialSum N f (Real.sqrt k) x

/-- The truncated spherical maximal function of `f` up to squared-radius `K : ℕ`. -/
private def truncatedMaximal (N : ℕ) (f : UnitAddTorus (Fin N) → ℂ) (K : ℕ)
    (x : UnitAddTorus (Fin N)) : ℝ :=
  (Finset.range (K + 1)).sup' (range_succ_nonempty K) fun k =>
    ‖discreteSphericalPartialSum N f k x‖

/-! ### Measure normalization on `UnitAddTorus (Fin N)` -/

private abbrev haarTorus (N : ℕ) : Measure (UnitAddTorus (Fin N)) :=
  Measure.pi fun _ : Fin N => AddCircle.haarAddCircle

private lemma volume_unitAddCircle_eq_haar :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

private lemma prob_unitAddCircle : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
  rw [volume_unitAddCircle_eq_haar]
  infer_instance

private lemma prob_unitAddTorus (N : ℕ) :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin N))) := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := prob_unitAddCircle
  infer_instance

private lemma volume_unitAddTorus_eq_haarTorus (N : ℕ) :
    (volume : Measure (UnitAddTorus (Fin N))) = haarTorus N := by
  change Measure.pi (fun _ : Fin N => (volume : Measure UnitAddCircle)) = _
  simp_rw [volume_unitAddCircle_eq_haar]

private lemma mFourierCoeff_eq_integral_volume {N : ℕ} (f : UnitAddTorus (Fin N) → ℂ)
    (n : Fin N → ℤ) :
    mFourierCoeff f n = ∫ t : UnitAddTorus (Fin N), mFourier (-n) t • f t ∂volume := by
  change ∫ t : UnitAddTorus (Fin N), mFourier (-n) t • f t ∂(haarTorus N) = _
  rw [volume_unitAddTorus_eq_haarTorus N]

/-! ### Discretization of `sphericalFrequencies` and `sphericalPartialSum` -/

private def normSqNat {N : ℕ} (n : Fin N → ℤ) : ℕ :=
  ∑ i : Fin N, (n i).natAbs ^ 2

private lemma sum_sq_eq_normSqNat {N : ℕ} (n : Fin N → ℤ) :
    ∑ i : Fin N, ((n i : ℝ)) ^ 2 = (normSqNat n : ℝ) := by
  unfold normSqNat
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (((n i).natAbs : ℝ)) ^ 2 = ((n i : ℝ)) ^ 2 := by
    rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
  exact h.symm

private lemma mem_sphericalFrequencies_iff {N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (n : Fin N → ℤ) :
    n ∈ sphericalFrequencies N lam ↔ (normSqNat n : ℝ) ≤ lam ^ 2 := by
  unfold sphericalFrequencies
  rw [Finset.mem_filter, sum_sq_eq_normSqNat]
  refine ⟨fun h => h.2, fun hle => ⟨?_, hle⟩⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hsq : ((n i : ℝ)) ^ 2 ≤ lam ^ 2 := by
    calc ((n i : ℝ)) ^ 2
        ≤ ∑ j : Fin N, ((n j : ℝ)) ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin N => ((n j : ℝ)) ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      _ = (normSqNat n : ℝ) := sum_sq_eq_normSqNat n
      _ ≤ lam ^ 2 := hle
  have habs : |(n i : ℝ)| ≤ lam := by
    nlinarith [sq_abs (n i : ℝ), abs_nonneg (n i : ℝ)]
  have hle_ceil : (n i : ℝ) ≤ (⌈lam⌉ : ℝ) := (le_abs_self _).trans (habs.trans (Int.le_ceil lam))
  have hge_neg_ceil : (-(⌈lam⌉ : ℤ) : ℝ) ≤ (n i : ℝ) := by
    linarith [neg_le_of_abs_le habs, Int.le_ceil lam]
  exact ⟨by exact_mod_cast hge_neg_ceil, by exact_mod_cast hle_ceil⟩

private lemma sphericalFrequencies_eq_discrete {N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    sphericalFrequencies N lam = sphericalFrequencies N (Real.sqrt (⌊lam ^ 2⌋₊ : ℕ)) := by
  ext n
  rw [mem_sphericalFrequencies_iff hlam, mem_sphericalFrequencies_iff (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _)]
  have h0 : 0 ≤ lam ^ 2 := sq_nonneg lam
  constructor
  · intro h
    exact_mod_cast (Nat.le_floor_iff h0).mpr h
  · intro h
    have hnat : normSqNat n ≤ ⌊lam ^ 2⌋₊ := by exact_mod_cast h
    exact (Nat.le_floor_iff h0).mp hnat

private lemma sphericalPartialSum_eq_discrete {N : ℕ} (f : UnitAddTorus (Fin N) → ℂ)
    {lam : ℝ} (hlam : 0 ≤ lam) (x : UnitAddTorus (Fin N)) :
    sphericalPartialSum N f lam x = discreteSphericalPartialSum N f ⌊lam ^ 2⌋₊ x := by
  unfold discreteSphericalPartialSum sphericalPartialSum
  rw [sphericalFrequencies_eq_discrete hlam]

private lemma tendsto_spherical_of_discrete {N : ℕ} {f : UnitAddTorus (Fin N) → ℂ}
    {x : UnitAddTorus (Fin N)} {y : ℂ}
    (h : Tendsto (fun k : ℕ => discreteSphericalPartialSum N f k x) atTop (𝓝 y)) :
    Tendsto (fun lam : ℝ => sphericalPartialSum N f lam x) atTop (𝓝 y) := by
  have hfloor : Tendsto (fun lam : ℝ => ⌊lam ^ 2⌋₊) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨Real.sqrt b, fun lam hlam => ?_⟩
    have hsq : (b : ℝ) ≤ lam ^ 2 := by
      have h1 : (Real.sqrt (b : ℝ)) ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b)
      have h2 : 0 ≤ Real.sqrt (b : ℝ) := Real.sqrt_nonneg _
      nlinarith
    exact (Nat.le_floor_iff (sq_nonneg lam)).mpr hsq
  have hcomp : Tendsto (fun lam : ℝ => discreteSphericalPartialSum N f ⌊lam ^ 2⌋₊ x) atTop (𝓝 y) :=
    h.comp hfloor
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
  exact (sphericalPartialSum_eq_discrete f hlam x).symm

/-! ### Base case `N = 0` -/

private lemma main_zero (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 0)))) :
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 0))),
      Tendsto (fun lam : ℝ => sphericalPartialSum 0 f lam x) atTop (𝓝 (f x)) := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 0))) := prob_unitAddTorus 0
  refine Filter.Eventually.of_forall fun x => ?_
  have hconst : ∀ lam : ℝ, 0 ≤ lam → sphericalPartialSum 0 f lam x = f x := by
    intro lam hlam
    have hfreq : sphericalFrequencies 0 lam = {0} := by
      ext n
      rw [mem_sphericalFrequencies_iff hlam, Finset.mem_singleton]
      have hn : n = 0 := Subsingleton.elim n 0
      subst hn
      simp [normSqNat, sq_nonneg]
    unfold sphericalPartialSum
    rw [hfreq, Finset.sum_singleton, mFourier_zero, ContinuousMap.one_apply, mul_one,
      mFourierCoeff_eq_integral_volume]
    simp only [neg_zero, mFourier_zero, ContinuousMap.one_apply, one_smul]
    have hfun : (fun t : UnitAddTorus (Fin 0) => (f : UnitAddTorus (Fin 0) → ℂ) t) =
        fun _ => f x := by
      ext t
      rw [Subsingleton.elim t x]
    rw [hfun, integral_const, probReal_univ, one_smul]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
  exact (hconst lam hlam).symm

/-! ### Trigonometric polynomials, Fourier coefficients, and `L²` approximation -/

private def trigPolyC (N : ℕ) (c : (Fin N → ℤ) →₀ ℂ) : C(UnitAddTorus (Fin N), ℂ) :=
  ∑ n ∈ c.support, c n • mFourier n

private lemma trigPolyC_apply (N : ℕ) (c : (Fin N → ℤ) →₀ ℂ) (x : UnitAddTorus (Fin N)) :
    trigPolyC N c x = trigPoly N c x := by
  unfold trigPolyC trigPoly
  simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
    smul_eq_mul]

private def trigPolyLp (N : ℕ) (c : (Fin N → ℤ) →₀ ℂ) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N))) :=
  (trigPolyC N c).toLp 2 volume ℂ

private lemma coeFn_trigPolyLp (N : ℕ) (c : (Fin N → ℤ) →₀ ℂ) :
    (trigPolyLp N c : UnitAddTorus (Fin N) → ℂ) =ᵐ[volume] trigPoly N c := by
  filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) volume (trigPolyC N c)]
    with x hx
  change (ContinuousMap.toLp 2 volume ℂ (trigPolyC N c) : UnitAddTorus (Fin N) → ℂ) x = _
  rw [hx, trigPolyC_apply]

private lemma mFourierCoeff_congr_ae {N : ℕ} {f g : UnitAddTorus (Fin N) → ℂ}
    (h : f =ᵐ[volume] g) (n : Fin N → ℤ) :
    mFourierCoeff f n = mFourierCoeff g n := by
  rw [mFourierCoeff_eq_integral_volume, mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae (h.mono fun x hx => by simp [hx])

private lemma mFourierCoeff_mFourier {N : ℕ} (m n : Fin N → ℤ) :
    mFourierCoeff (fun x : UnitAddTorus (Fin N) => mFourier m x) n = if n = m then 1 else 0 := by
  have h1 : mFourierCoeff (mFourier (d := Fin N) m) n =
      mFourierCoeff (mFourierLp (d := Fin N) 2 m) n :=
    (mFourierCoeff_toLp (mFourier (d := Fin N) m) n).symm
  have h2 : mFourierCoeff (mFourierLp (d := Fin N) 2 m) n =
      inner ℂ (mFourierLp (d := Fin N) 2 n) (mFourierLp (d := Fin N) 2 m) := by
    rw [← mFourierBasis_repr, mFourierBasis.repr_apply_apply, coe_mFourierBasis]
  change mFourierCoeff (mFourier (d := Fin N) m) n = _
  rw [h1, h2]
  exact orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin N)) n m

private lemma mFourierCoeff_trigPoly (N : ℕ) (c : (Fin N → ℤ) →₀ ℂ) (n : Fin N → ℤ) :
    mFourierCoeff (trigPoly N c) n = c n := by
  rw [mFourierCoeff_eq_integral_volume]
  unfold trigPoly
  have hint : ∀ m ∈ c.support,
      Integrable (fun t : UnitAddTorus (Fin N) => mFourier (-n) t * (c m * mFourier m t))
        volume := fun m _ => by
    have hcont : Continuous (fun t : UnitAddTorus (Fin N) =>
        mFourier (-n) t * (c m * mFourier m t)) := by
      fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [smul_eq_mul, Finset.mul_sum]
  rw [integral_finsetSum c.support hint]
  have hterm : ∀ m ∈ c.support,
      (∫ t : UnitAddTorus (Fin N), mFourier (-n) t * (c m * mFourier m t) ∂volume) =
      c m * if n = m then 1 else 0 := by
    intro m _
    have hmul : (fun t : UnitAddTorus (Fin N) => mFourier (-n) t * (c m * mFourier m t)) =
        fun t => c m • (mFourier (-n) t • mFourier m t) := by
      ext t; simp [smul_eq_mul]; ring
    rw [hmul, integral_smul, smul_eq_mul]
    congr 1
    rw [← mFourierCoeff_eq_integral_volume]
    exact mFourierCoeff_mFourier m n
  rw [Finset.sum_congr rfl hterm]
  by_cases hn : n ∈ c.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hne; simp [Ne.symm hne]
    · intro habs; exact absurd hn habs
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hn).symm
    · intro m hm
      have hne : n ≠ m := fun h => hn (h ▸ hm)
      simp [hne]

private lemma discreteSphericalPartialSum_trigPoly_eq (N : ℕ) (c : (Fin N → ℤ) →₀ ℂ)
    {k : ℕ} (hk : c.support.sup normSqNat ≤ k) (x : UnitAddTorus (Fin N)) :
    discreteSphericalPartialSum N (trigPoly N c) k x = trigPoly N c x := by
  unfold discreteSphericalPartialSum sphericalPartialSum
  simp_rw [mFourierCoeff_trigPoly]
  unfold trigPoly
  symm
  refine Finset.sum_subset ?_ ?_
  · intro n hn
    rw [mem_sphericalFrequencies_iff (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    have hle : normSqNat n ≤ k := (Finset.le_sup (f := normSqNat) hn).trans hk
    exact_mod_cast hle
  · intro n _ hn
    rw [Finsupp.notMem_support_iff.mp hn, zero_mul]

private lemma norm_mFourier_apply {N : ℕ} (n : Fin N → ℤ) (x : UnitAddTorus (Fin N)) :
    ‖mFourier n x‖ = 1 := by
  simp only [mFourier, fourier_apply, ContinuousMap.coe_mk, norm_prod, Circle.norm_coe,
    Finset.prod_const_one]

private lemma norm_mFourierCoeff_le_L2 {N : ℕ}
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N)))) (n : Fin N → ℤ) :
    ‖mFourierCoeff f n‖ ≤ ‖f‖ := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin N))) := prob_unitAddTorus N
  rw [mFourierCoeff_eq_integral_volume]
  have h1 : ‖∫ t : UnitAddTorus (Fin N), mFourier (-n) t • (f : UnitAddTorus (Fin N) → ℂ) t‖ ≤
      ∫ t : UnitAddTorus (Fin N), ‖(f : UnitAddTorus (Fin N) → ℂ) t‖ := by
    calc ‖∫ t : UnitAddTorus (Fin N), mFourier (-n) t • (f : UnitAddTorus (Fin N) → ℂ) t‖
        ≤ ∫ t : UnitAddTorus (Fin N), ‖mFourier (-n) t • (f : UnitAddTorus (Fin N) → ℂ) t‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ t : UnitAddTorus (Fin N), ‖(f : UnitAddTorus (Fin N) → ℂ) t‖ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          dsimp only
          rw [norm_smul, norm_mFourier_apply, one_mul]
  have h2 : ∫ t : UnitAddTorus (Fin N), ‖(f : UnitAddTorus (Fin N) → ℂ) t‖ ≤ ‖f‖ := by
    have hL2 : MemLp (f : UnitAddTorus (Fin N) → ℂ) 2 volume := Lp.memLp f
    have hL1 : MemLp (f : UnitAddTorus (Fin N) → ℂ) 1 volume := hL2.mono_exponent (by norm_num)
    have hle := eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) (by norm_num)
      (μ := (volume : Measure (UnitAddTorus (Fin N)))) hL2.aestronglyMeasurable
    have h1eq : (eLpNorm (f : UnitAddTorus (Fin N) → ℂ) 1 volume).toReal =
        ∫ t : UnitAddTorus (Fin N), ‖(f : UnitAddTorus (Fin N) → ℂ) t‖ := by
      rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm hL1.aestronglyMeasurable]
    have h2eq : (eLpNorm (f : UnitAddTorus (Fin N) → ℂ) 2 volume).toReal = ‖f‖ := by
      rw [Lp.norm_def]
    rw [← h1eq, ← h2eq]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) hle
  exact h1.trans h2

private lemma mFourierCoeff_sub_Lp {N : ℕ}
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N)))) (n : Fin N → ℤ) :
    mFourierCoeff (f - g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N)))) n =
      mFourierCoeff f n - mFourierCoeff g n := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin N))) := prob_unitAddTorus N
  rw [mFourierCoeff_eq_integral_volume, mFourierCoeff_eq_integral_volume,
    mFourierCoeff_eq_integral_volume]
  have hf : Integrable (fun t : UnitAddTorus (Fin N) => mFourier (-n) t • (f : UnitAddTorus (Fin N) → ℂ) t) volume := by
    have h1 : Integrable (f : UnitAddTorus (Fin N) → ℂ) volume :=
      (Lp.memLp f).integrable (by norm_num)
    exact h1.norm.mono' (((mFourier (-n)).continuous.aestronglyMeasurable).smul (Lp.aestronglyMeasurable f))
      (Filter.Eventually.of_forall fun t => by rw [norm_smul, norm_mFourier_apply, one_mul])
  have hg : Integrable (fun t : UnitAddTorus (Fin N) => mFourier (-n) t • (g : UnitAddTorus (Fin N) → ℂ) t) volume := by
    have h1 : Integrable (g : UnitAddTorus (Fin N) → ℂ) volume :=
      (Lp.memLp g).integrable (by norm_num)
    exact h1.norm.mono' (((mFourier (-n)).continuous.aestronglyMeasurable).smul (Lp.aestronglyMeasurable g))
      (Filter.Eventually.of_forall fun t => by rw [norm_smul, norm_mFourier_apply, one_mul])
  rw [← integral_sub hf hg]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with t ht
  rw [ht, Pi.sub_apply, smul_sub]

private lemma discreteSphericalPartialSum_sub_Lp {N : ℕ}
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N)))) (k : ℕ) (x : UnitAddTorus (Fin N)) :
    discreteSphericalPartialSum N (f - g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N)))) k x =
      discreteSphericalPartialSum N f k x - discreteSphericalPartialSum N g k x := by
  unfold discreteSphericalPartialSum sphericalPartialSum
  simp_rw [mFourierCoeff_sub_Lp, sub_mul, Finset.sum_sub_distrib]

private lemma norm_discreteSphericalPartialSum_le {N : ℕ}
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N)))) (k : ℕ) (x : UnitAddTorus (Fin N)) :
    ‖discreteSphericalPartialSum N f k x‖ ≤
      ((sphericalFrequencies N (Real.sqrt k)).card : ℝ) * ‖f‖ := by
  unfold discreteSphericalPartialSum sphericalPartialSum
  calc ‖∑ n ∈ sphericalFrequencies N (Real.sqrt k), mFourierCoeff f n * mFourier n x‖
      ≤ ∑ n ∈ sphericalFrequencies N (Real.sqrt k), ‖mFourierCoeff f n * mFourier n x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n ∈ sphericalFrequencies N (Real.sqrt k), ‖f‖ := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_mul, norm_mFourier_apply, mul_one]
        exact norm_mFourierCoeff_le_L2 f n
    _ = ((sphericalFrequencies N (Real.sqrt k)).card : ℝ) * ‖f‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]

private lemma sphericalFrequencies_mono {N : ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    sphericalFrequencies N (Real.sqrt k₁) ⊆ sphericalFrequencies N (Real.sqrt k₂) := by
  intro n hn
  rw [mem_sphericalFrequencies_iff (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)] at hn ⊢
  exact hn.trans (by exact_mod_cast h)

private lemma lintegral_enorm_sq_eq_ofReal_norm_sq {N : ℕ}
    {μ : Measure (UnitAddTorus (Fin N))} (g : Lp ℂ 2 μ) :
    ∫⁻ x : UnitAddTorus (Fin N), ‖(g : UnitAddTorus (Fin N) → ℂ) x‖ₑ ^ 2 ∂μ =
      ENNReal.ofReal (‖g‖ ^ 2) := by
  have hne : eLpNorm (g : UnitAddTorus (Fin N) → ℂ) 2 μ ≠ ∞ := Lp.eLpNorm_ne_top g
  have h2 : eLpNorm (g : UnitAddTorus (Fin N) → ℂ) 2 μ ^ 2 =
      ∫⁻ x : UnitAddTorus (Fin N), ‖(g : UnitAddTorus (Fin N) → ℂ) x‖ₑ ^ 2 ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [← h2, Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hne]

private lemma norm_toLp_congr {N : ℕ} {μ₁ μ₂ : Measure (UnitAddTorus (Fin N))}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (h : μ₁ = μ₂)
    (f : C(UnitAddTorus (Fin N), ℂ)) :
    ‖f.toLp 2 μ₁ ℂ‖ = ‖f.toLp 2 μ₂ ℂ‖ := by
  subst h
  rfl

private lemma cast_toLp_eq {N : ℕ} {μ₁ μ₂ : Measure (UnitAddTorus (Fin N))}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (h : μ₁ = μ₂)
    (f : C(UnitAddTorus (Fin N), ℂ)) :
    (h ▸ f.toLp 2 μ₁ ℂ : Lp ℂ 2 μ₂) = f.toLp 2 μ₂ ℂ := by
  subst h
  rfl

private lemma norm_sub_cast_eq {N : ℕ} {μ₁ μ₂ : Measure (UnitAddTorus (Fin N))} (h : μ₁ = μ₂)
    (f g : Lp ℂ 2 μ₁) :
    ‖f - g‖ = ‖(h ▸ f : Lp ℂ 2 μ₂) - (h ▸ g : Lp ℂ 2 μ₂)‖ := by
  subst h
  rfl

private lemma norm_trigPolyLp_sq (N : ℕ) (c : (Fin N → ℤ) →₀ ℂ) :
    ‖trigPolyLp N c‖ ^ 2 = ∑ n ∈ c.support, ‖c n‖ ^ 2 := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin N))) := prob_unitAddTorus N
  have hvol := volume_unitAddTorus_eq_haarTorus N
  let pH : Lp ℂ 2 (haarTorus N) := ContinuousMap.toLp 2 (haarTorus N) ℂ (trigPolyC N c)
  have hnorm_eq : ‖trigPolyLp N c‖ = ‖pH‖ := norm_toLp_congr hvol (trigPolyC N c)
  have hL2 : ∫ t : UnitAddTorus (Fin N), ‖(pH : UnitAddTorus (Fin N) → ℂ) t‖ ^ 2 ∂(haarTorus N) =
      ‖pH‖ ^ 2 := by
    have hl := lintegral_enorm_sq_eq_ofReal_norm_sq pH
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      ((Lp.aestronglyMeasurable pH).norm.pow 2)]
    have hfun : (fun t : UnitAddTorus (Fin N) => ENNReal.ofReal (‖(pH : UnitAddTorus (Fin N) → ℂ) t‖ ^ 2)) =
        fun t => ‖(pH : UnitAddTorus (Fin N) → ℂ) t‖ₑ ^ 2 := by
      ext t
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [hfun, hl, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hparseval : HasSum (fun n : Fin N → ℤ => ‖mFourierCoeff pH n‖ ^ 2)
      (∫ t : UnitAddTorus (Fin N), ‖(pH : UnitAddTorus (Fin N) → ℂ) t‖ ^ 2 ∂(haarTorus N)) :=
    hasSum_sq_mFourierCoeff (d := Fin N) pH
  have hcoeff : ∀ n : Fin N → ℤ, mFourierCoeff pH n = c n := by
    intro n
    have h1 : mFourierCoeff pH n = mFourierCoeff (trigPolyC N c) n :=
      mFourierCoeff_toLp (trigPolyC N c) n
    rw [h1]
    have heq : (fun x => trigPolyC N c x) = trigPoly N c := funext (trigPolyC_apply N c)
    change mFourierCoeff (fun x => trigPolyC N c x) n = c n
    rw [heq]
    exact mFourierCoeff_trigPoly N c n
  have hsum : HasSum (fun n : Fin N → ℤ => ‖c n‖ ^ 2) (‖pH‖ ^ 2) := by
    rw [← hL2]
    exact hparseval.congr_fun fun n => by rw [hcoeff n]
  have hfin : HasSum (fun n : Fin N → ℤ => ‖c n‖ ^ 2) (∑ n ∈ c.support, ‖c n‖ ^ 2) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    simp [Finsupp.notMem_support_iff.mp hn]
  rw [hnorm_eq]
  exact hsum.unique hfin

private lemma exists_trigPoly_approx {N : ℕ}
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N)))) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : (Fin N → ℤ) →₀ ℂ, ‖f - trigPolyLp N c‖ < ε := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin N))) := prob_unitAddTorus N
  have hvol := volume_unitAddTorus_eq_haarTorus N
  let f' : Lp ℂ 2 (haarTorus N) := hvol ▸ f
  have hsum : HasSum (fun i : Fin N → ℤ => mFourierCoeff f' i • mFourierLp (d := Fin N) 2 i) f' :=
    hasSum_mFourier_series_L2 (d := Fin N) f'
  obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.mp hsum ε hε).exists
  let c : (Fin N → ℤ) →₀ ℂ :=
    Finsupp.onFinset s (fun i => if i ∈ s then mFourierCoeff f' i else 0) (fun i hi => by
      by_contra hns; exact hi (by simp [hns]))
  refine ⟨c, ?_⟩
  have hpoly_eq : (hvol ▸ trigPolyLp N c : Lp ℂ 2 (haarTorus N)) =
      ∑ i ∈ s, mFourierCoeff f' i • mFourierLp (d := Fin N) 2 i := by
    rw [show trigPolyLp N c = (trigPolyC N c).toLp 2 volume ℂ from rfl,
      cast_toLp_eq hvol (trigPolyC N c)]
    unfold trigPolyC
    rw [map_sum]
    have hsum_c : ∑ n ∈ c.support, (c n • mFourier n).toLp 2 (haarTorus N) ℂ =
        ∑ n ∈ s, (if n ∈ s then mFourierCoeff f' n else 0) • mFourierLp (d := Fin N) 2 n := by
      simp_rw [map_smul]
      refine Finset.sum_subset ?_ ?_
      · intro n hn
        by_contra hns
        have h0 : c n = 0 := by simp [c, hns]
        exact Finsupp.mem_support_iff.mp hn h0
      · intro n _ hnc
        rw [Finsupp.notMem_support_iff.mp hnc, zero_smul]
    rw [hsum_c]
    refine Finset.sum_congr rfl fun n hn => by simp [hn]
  have hnorm : ‖f - trigPolyLp N c‖ =
      ‖f' - (hvol ▸ trigPolyLp N c : Lp ℂ 2 (haarTorus N))‖ :=
    norm_sub_cast_eq hvol f (trigPolyLp N c)
  rw [hnorm, hpoly_eq, ← dist_eq_norm, dist_comm]
  exact hs

/-! ### Weak-type `(2, 2)` extension from trig polynomials to `L²(𝕋^N)` and full maximal operator -/

private lemma truncatedMaximal_sub_le {N : ℕ}
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N)))) (K : ℕ) (x : UnitAddTorus (Fin N)) :
    truncatedMaximal N f K x ≤
      truncatedMaximal N g K x +
        ((sphericalFrequencies N (Real.sqrt K)).card : ℝ) * ‖f - g‖ := by
  unfold truncatedMaximal
  rw [Finset.sup'_le_iff]
  intro k hk
  have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have htri : ‖discreteSphericalPartialSum N f k x‖ ≤
      ‖discreteSphericalPartialSum N g k x‖ +
        ‖discreteSphericalPartialSum N (f - g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N)))) k x‖ := by
    rw [discreteSphericalPartialSum_sub_Lp]
    calc ‖discreteSphericalPartialSum N f k x‖
        = ‖discreteSphericalPartialSum N g k x +
            (discreteSphericalPartialSum N f k x - discreteSphericalPartialSum N g k x)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
  have h1 : ‖discreteSphericalPartialSum N g k x‖ ≤
      (Finset.range (K + 1)).sup' (range_succ_nonempty K) fun j =>
        ‖discreteSphericalPartialSum N g j x‖ :=
    Finset.le_sup' (f := fun j => ‖discreteSphericalPartialSum N g j x‖) hk
  have h2 : ‖discreteSphericalPartialSum N (f - g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N)))) k x‖ ≤
      ((sphericalFrequencies N (Real.sqrt K)).card : ℝ) * ‖f - g‖ := by
    calc _ ≤ ((sphericalFrequencies N (Real.sqrt k)).card : ℝ) * ‖f - g‖ :=
          norm_discreteSphericalPartialSum_le (f - g) k x
      _ ≤ ((sphericalFrequencies N (Real.sqrt K)).card : ℝ) * ‖f - g‖ := by
          gcongr
          exact sphericalFrequencies_mono hk_le
  linarith

private lemma truncatedMaximal_trigPolyLp_eq (N : ℕ) (c : (Fin N → ℤ) →₀ ℂ) (K : ℕ)
    (x : UnitAddTorus (Fin N)) :
    truncatedMaximal N (trigPolyLp N c) K x = truncatedMaximal N (trigPoly N c) K x := by
  unfold truncatedMaximal discreteSphericalPartialSum sphericalPartialSum
  congr 1
  ext k
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mFourierCoeff_congr_ae (coeFn_trigPolyLp N c) n]

private lemma weak_type_truncated_Lp {N : ℕ} {C : ℝ} (hC : 0 < C)
    (hpoly : ∀ (c : (Fin N → ℤ) →₀ ℂ) (K : ℕ) (t : ℝ), 0 < t →
      volume {x : UnitAddTorus (Fin N) | t < truncatedMaximal N (trigPoly N c) K x} ≤
        ENNReal.ofReal (C * (∑ n ∈ c.support, ‖c n‖ ^ 2) / t ^ 2))
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N)))) (K : ℕ) {t : ℝ} (ht : 0 < t) :
    volume {x : UnitAddTorus (Fin N) | t < truncatedMaximal N f K x} ≤
      ENNReal.ofReal (C * ‖f‖ ^ 2 / t ^ 2) := by
  have hstep : ∀ δ : ℝ, 0 < δ → δ < t →
      volume {x : UnitAddTorus (Fin N) | t < truncatedMaximal N f K x} ≤
        ENNReal.ofReal (C * (‖f‖ + δ) ^ 2 / (t - δ) ^ 2) := by
    intro δ hδ hδt
    let B : ℝ := ((sphericalFrequencies N (Real.sqrt K)).card : ℝ) + 1
    have hB : 0 < B := by positivity
    have hε : 0 < min δ (δ / B) := lt_min hδ (div_pos hδ hB)
    obtain ⟨c, hc⟩ := exists_trigPoly_approx f hε
    have hc_δ : ‖f - trigPolyLp N c‖ < δ := hc.trans_le (min_le_left _ _)
    have hc_B : ((sphericalFrequencies N (Real.sqrt K)).card : ℝ) * ‖f - trigPolyLp N c‖ < δ := by
      have h1 : ‖f - trigPolyLp N c‖ < δ / B := hc.trans_le (min_le_right _ _)
      have hcard : ((sphericalFrequencies N (Real.sqrt K)).card : ℝ) < B := by simp [B]
      calc ((sphericalFrequencies N (Real.sqrt K)).card : ℝ) * ‖f - trigPolyLp N c‖
          ≤ B * ‖f - trigPolyLp N c‖ := by gcongr
        _ < B * (δ / B) := by gcongr
        _ = δ := mul_div_cancel₀ δ hB.ne'
    have hsub : {x : UnitAddTorus (Fin N) | t < truncatedMaximal N f K x} ⊆
        {x : UnitAddTorus (Fin N) | t - δ < truncatedMaximal N (trigPoly N c) K x} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      have hle := truncatedMaximal_sub_le f (trigPolyLp N c) K x
      rw [truncatedMaximal_trigPolyLp_eq] at hle
      linarith
    have hnorm_c : ‖trigPolyLp N c‖ ≤ ‖f‖ + δ := by
      have htri : ‖trigPolyLp N c‖ ≤ ‖f‖ + ‖f - trigPolyLp N c‖ := by
        calc ‖trigPolyLp N c‖ = ‖f - (f - trigPolyLp N c)‖ := by abel_nf
          _ ≤ ‖f‖ + ‖f - trigPolyLp N c‖ := norm_sub_le _ _
      linarith
    calc volume {x : UnitAddTorus (Fin N) | t < truncatedMaximal N f K x}
        ≤ volume {x : UnitAddTorus (Fin N) | t - δ < truncatedMaximal N (trigPoly N c) K x} :=
          measure_mono hsub
      _ ≤ ENNReal.ofReal (C * (∑ n ∈ c.support, ‖c n‖ ^ 2) / (t - δ) ^ 2) :=
          hpoly c K (t - δ) (by linarith)
      _ = ENNReal.ofReal (C * ‖trigPolyLp N c‖ ^ 2 / (t - δ) ^ 2) := by
          rw [norm_trigPolyLp_sq]
      _ ≤ ENNReal.ofReal (C * (‖f‖ + δ) ^ 2 / (t - δ) ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have htd : 0 < t - δ := by linarith
          gcongr
  have htend : Tendsto (fun δ : ℝ => ENNReal.ofReal (C * (‖f‖ + δ) ^ 2 / (t - δ) ^ 2))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (C * ‖f‖ ^ 2 / t ^ 2))) := by
    have hcont : ContinuousAt (fun δ : ℝ => ENNReal.ofReal (C * (‖f‖ + δ) ^ 2 / (t - δ) ^ 2)) 0 := by
      refine ENNReal.continuous_ofReal.continuousAt.comp ?_
      have hden : (t - (0 : ℝ)) ^ 2 ≠ 0 := by positivity
      fun_prop (disch := assumption)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT ht] with δ hδ1 hδ2
  exact hstep δ hδ1 hδ2.2

private lemma weak_type_full_Lp {N : ℕ} {C : ℝ} (hC : 0 < C)
    (hpoly : ∀ (c : (Fin N → ℤ) →₀ ℂ) (K : ℕ) (t : ℝ), 0 < t →
      volume {x : UnitAddTorus (Fin N) | t < truncatedMaximal N (trigPoly N c) K x} ≤
        ENNReal.ofReal (C * (∑ n ∈ c.support, ‖c n‖ ^ 2) / t ^ 2))
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N)))) {t : ℝ} (ht : 0 < t) :
    volume {x : UnitAddTorus (Fin N) | ∃ k : ℕ, t < ‖discreteSphericalPartialSum N f k x‖} ≤
      ENNReal.ofReal (C * ‖f‖ ^ 2 / t ^ 2) := by
  have hunion : {x : UnitAddTorus (Fin N) | ∃ k : ℕ, t < ‖discreteSphericalPartialSum N f k x‖} =
      ⋃ K : ℕ, {x : UnitAddTorus (Fin N) | t < truncatedMaximal N f K x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, truncatedMaximal, Finset.lt_sup'_iff,
      Finset.mem_range]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, k, Nat.lt_succ_self k, hk⟩
    · rintro ⟨_, k, _, hk⟩
      exact ⟨k, hk⟩
  rw [hunion]
  have hmono : Monotone (fun K : ℕ => {x : UnitAddTorus (Fin N) | t < truncatedMaximal N f K x}) := by
    intro K₁ K₂ hle x hx
    simp only [Set.mem_ofPred_eq, truncatedMaximal, Finset.lt_sup'_iff, Finset.mem_range] at hx ⊢
    obtain ⟨k, hk, hlt⟩ := hx
    exact ⟨k, lt_of_lt_of_le hk (Nat.add_le_add_right hle 1), hlt⟩
  rw [hmono.measure_iUnion]
  exact iSup_le fun K => weak_type_truncated_Lp hC hpoly f K ht

/-! ### Chebyshev inequality in `L²` and Banach–Stein a.e. convergence transfer -/

private lemma chebyshev_L2 {N : ℕ}
    (g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N)))) {t : ℝ} (ht : 0 < t) :
    volume {x : UnitAddTorus (Fin N) | t < ‖(g : UnitAddTorus (Fin N) → ℂ) x‖} ≤
      ENNReal.ofReal (‖g‖ ^ 2 / t ^ 2) := by
  have hmeas : AEStronglyMeasurable (g : UnitAddTorus (Fin N) → ℂ) volume := Lp.aestronglyMeasurable g
  have hsub : {x : UnitAddTorus (Fin N) | t < ‖(g : UnitAddTorus (Fin N) → ℂ) x‖} ⊆
      {x : UnitAddTorus (Fin N) | ENNReal.ofReal (t ^ 2) ≤ ‖(g : UnitAddTorus (Fin N) → ℂ) x‖ₑ ^ 2} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hmarkov := mul_meas_ge_le_lintegral₀ (hmeas.enorm.pow_const 2) (ENNReal.ofReal (t ^ 2))
  have hlint := lintegral_enorm_sq_eq_ofReal_norm_sq g
  have ht2_pos : 0 < ENNReal.ofReal (t ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos ht)
  have ht2_ne : ENNReal.ofReal (t ^ 2) ≠ ∞ := ENNReal.ofReal_ne_top
  calc volume {x : UnitAddTorus (Fin N) | t < ‖(g : UnitAddTorus (Fin N) → ℂ) x‖}
      ≤ volume {x : UnitAddTorus (Fin N) | ENNReal.ofReal (t ^ 2) ≤ ‖(g : UnitAddTorus (Fin N) → ℂ) x‖ₑ ^ 2} :=
        measure_mono hsub
    _ ≤ (∫⁻ x : UnitAddTorus (Fin N), ‖(g : UnitAddTorus (Fin N) → ℂ) x‖ₑ ^ 2 ∂volume) /
          ENNReal.ofReal (t ^ 2) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl ht2_pos.ne') (Or.inl ht2_ne), mul_comm]
        exact hmarkov
    _ = ENNReal.ofReal (‖g‖ ^ 2) / ENNReal.ofReal (t ^ 2) := by rw [hlint]
    _ = ENNReal.ofReal (‖g‖ ^ 2 / t ^ 2) := by
        rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos ht)]

private lemma ae_tendsto_of_weak_type {N : ℕ} {C : ℝ} (hC : 0 < C)
    (hpoly : ∀ (c : (Fin N → ℤ) →₀ ℂ) (K : ℕ) (t : ℝ), 0 < t →
      volume {x : UnitAddTorus (Fin N) | t < truncatedMaximal N (trigPoly N c) K x} ≤
        ENNReal.ofReal (C * (∑ n ∈ c.support, ‖c n‖ ^ 2) / t ^ 2))
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N)))) :
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin N))),
      Tendsto (fun lam : ℝ => sphericalPartialSum N f lam x) atTop (𝓝 (f x)) := by
  let E : ℕ → Set (UnitAddTorus (Fin N)) := fun m =>
    {x | ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ (1 / ((m : ℝ) + 1)) < ‖discreteSphericalPartialSum N f k x - f x‖}
  have hE_zero : ∀ m : ℕ, volume (E m) = 0 := by
    intro m
    let ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    rw [zero_add]
    have hη_pos : (0 : ℝ) < η := NNReal.coe_pos.mpr hη
    let δ : ℝ := Real.sqrt ((η : ℝ) * (ε / 2) ^ 2 / (C + 1))
    have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨c, hc⟩ := exists_trigPoly_approx f hδ
    let K₀ : ℕ := c.support.sup normSqNat
    let g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N))) := f - trigPolyLp N c
    have hg_norm : ‖g‖ < δ := hc
    have hae_eq : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin N))),
        (f : UnitAddTorus (Fin N) → ℂ) x - trigPoly N c x = g x := by
      filter_upwards [Lp.coeFn_sub f (trigPolyLp N c), coeFn_trigPolyLp N c] with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2]
    let Nset : Set (UnitAddTorus (Fin N)) :=
      {x | (f : UnitAddTorus (Fin N) → ℂ) x - trigPoly N c x ≠ g x}
    have hNset : volume Nset = 0 := ae_iff.mp hae_eq
    have hsub : E m ⊆
        Nset ∪
        {x | ∃ k : ℕ, ε / 2 < ‖discreteSphericalPartialSum N g k x‖} ∪
        {x | ε / 2 < ‖(g : UnitAddTorus (Fin N) → ℂ) x‖} := by
      intro x hx
      by_cases hxN : x ∈ Nset
      · exact Or.inl (Or.inl hxN)
      · have hxeq : (f : UnitAddTorus (Fin N) → ℂ) x - trigPoly N c x = g x := by
          simpa [Nset] using hxN
        obtain ⟨k, hk, hlt⟩ := hx K₀
        have hP : discreteSphericalPartialSum N (trigPolyLp N c) k x = trigPoly N c x := by
          have h1 : discreteSphericalPartialSum N (trigPolyLp N c) k x =
              discreteSphericalPartialSum N (trigPoly N c) k x := by
            unfold discreteSphericalPartialSum sphericalPartialSum
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [mFourierCoeff_congr_ae (coeFn_trigPolyLp N c) n]
          rw [h1, discreteSphericalPartialSum_trigPoly_eq N c hk x]
        have hdecomp : discreteSphericalPartialSum N f k x - (f : UnitAddTorus (Fin N) → ℂ) x =
            discreteSphericalPartialSum N g k x - g x := by
          have hsub_sum := discreteSphericalPartialSum_sub_Lp f (trigPolyLp N c) k x
          change discreteSphericalPartialSum N g k x = _ at hsub_sum
          rw [hsub_sum, hP, ← hxeq]
          ring
        rw [hdecomp] at hlt
        have htri : ‖discreteSphericalPartialSum N g k x - g x‖ ≤
            ‖discreteSphericalPartialSum N g k x‖ + ‖g x‖ := norm_sub_le _ _
        by_cases h1 : ε / 2 < ‖discreteSphericalPartialSum N g k x‖
        · exact Or.inl (Or.inr ⟨k, h1⟩)
        · refine Or.inr ?_
          simp only [Set.mem_ofPred_eq]
          linarith
    have hbound1 := weak_type_full_Lp hC hpoly g (t := ε / 2) (by positivity)
    have hbound2 := chebyshev_L2 g (t := ε / 2) (by positivity)
    have hsum_real : C * ‖g‖ ^ 2 / (ε / 2) ^ 2 + ‖g‖ ^ 2 / (ε / 2) ^ 2 ≤ (η : ℝ) := by
      have hgsq : ‖g‖ ^ 2 ≤ (η : ℝ) * (ε / 2) ^ 2 / (C + 1) := by
        have h1 : ‖g‖ ^ 2 ≤ δ ^ 2 := by nlinarith [norm_nonneg g]
        rwa [Real.sq_sqrt (by positivity)] at h1
      have hfact : C * ‖g‖ ^ 2 / (ε / 2) ^ 2 + ‖g‖ ^ 2 / (ε / 2) ^ 2 =
          (C + 1) * ‖g‖ ^ 2 / (ε / 2) ^ 2 := by ring
      rw [hfact]
      have hpos1 : 0 < (ε / 2) ^ 2 := by positivity
      have hpos2 : 0 < C + 1 := by positivity
      rw [div_le_iff₀ hpos1]
      have := mul_le_mul_of_nonneg_left hgsq hpos2.le
      rwa [mul_div_cancel₀ _ hpos2.ne'] at this
    calc volume (E m)
        ≤ volume (Nset ∪ {x | ∃ k : ℕ, ε / 2 < ‖discreteSphericalPartialSum N g k x‖} ∪
            {x | ε / 2 < ‖(g : UnitAddTorus (Fin N) → ℂ) x‖}) := measure_mono hsub
      _ ≤ volume Nset + volume {x | ∃ k : ℕ, ε / 2 < ‖discreteSphericalPartialSum N g k x‖} +
            volume {x | ε / 2 < ‖(g : UnitAddTorus (Fin N) → ℂ) x‖} := by
          calc volume (Nset ∪ {x | ∃ k : ℕ, ε / 2 < ‖discreteSphericalPartialSum N g k x‖} ∪
                  {x | ε / 2 < ‖(g : UnitAddTorus (Fin N) → ℂ) x‖})
              ≤ volume (Nset ∪ {x | ∃ k : ℕ, ε / 2 < ‖discreteSphericalPartialSum N g k x‖}) +
                  volume {x | ε / 2 < ‖(g : UnitAddTorus (Fin N) → ℂ) x‖} := measure_union_le _ _
            _ ≤ volume Nset + volume {x | ∃ k : ℕ, ε / 2 < ‖discreteSphericalPartialSum N g k x‖} +
                  volume {x | ε / 2 < ‖(g : UnitAddTorus (Fin N) → ℂ) x‖} := by
                gcongr
                exact measure_union_le _ _
      _ ≤ 0 + ENNReal.ofReal (C * ‖g‖ ^ 2 / (ε / 2) ^ 2) +
            ENNReal.ofReal (‖g‖ ^ 2 / (ε / 2) ^ 2) := by
          rw [hNset]
          gcongr
      _ = ENNReal.ofReal (C * ‖g‖ ^ 2 / (ε / 2) ^ 2 + ‖g‖ ^ 2 / (ε / 2) ^ 2) := by
          rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (η : ℝ) := ENNReal.ofReal_le_ofReal hsum_real
      _ = (η : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  have hUnion : volume (⋃ m : ℕ, E m) = 0 := measure_iUnion_null hE_zero
  have hae_good : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin N))), x ∉ ⋃ m : ℕ, E m := by
    rw [ae_iff]
    have hset : {a : UnitAddTorus (Fin N) | ¬a ∉ ⋃ m : ℕ, E m} = ⋃ m : ℕ, E m := by
      ext x
      simp
    rw [hset]
    exact hUnion
  filter_upwards [hae_good] with x hx
  refine tendsto_spherical_of_discrete ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  have hxE : x ∉ E m := fun h => hx (Set.mem_iUnion.mpr ⟨m, h⟩)
  simp only [E, Set.mem_ofPred_eq, not_forall, not_exists, not_and, not_lt] at hxE
  obtain ⟨K, hK⟩ := hxE
  refine ⟨K, fun k hk => ?_⟩
  rw [dist_eq_norm]
  exact (hK k hk).trans_lt hm

/-- `H1`: Carleson's weak-type `(2, 2)` maximal inequality in dimension `N = 1`,
stated on finite trigonometric polynomials with a constant uniform across truncations `K`. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (c : (Fin 1 → ℤ) →₀ ℂ) (K : ℕ) (t : ℝ), 0 < t →
      volume {x : UnitAddTorus (Fin 1) | t < truncatedMaximal 1 (trigPoly 1 c) K x} ≤
        ENNReal.ofReal (C * (∑ n ∈ c.support, ‖c n‖ ^ 2) / t ^ 2)

/-- `H2`: Higher-dimensional (`N ≥ 2`) spherical weak-type `(2, 2)` maximal inequality,
stated on finite trigonometric polynomials with a constant uniform across truncations `K`. -/
def H2 : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    ∃ C : ℝ, 0 < C ∧
      ∀ (c : (Fin N → ℤ) →₀ ℂ) (K : ℕ) (t : ℝ), 0 < t →
        volume {x : UnitAddTorus (Fin N) | t < truncatedMaximal N (trigPoly N c) K x} ≤
          ENNReal.ofReal (C * (∑ n ∈ c.support, ‖c n‖ ^ 2) / t ^ 2)

end

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1912_03534.main := by
  intro h1 h2 N f
  match N with
  | 0 => exact main_zero f
  | 1 =>
      obtain ⟨C, hC, hpoly⟩ := h1
      exact ae_tendsto_of_weak_type hC hpoly f
  | n + 2 =>
      obtain ⟨C, hC, hpoly⟩ := h2 (n + 2) (by omega)
      exact ae_tendsto_of_weak_type hC hpoly f

end OMA.R_arxiv_1912_03534_R3
