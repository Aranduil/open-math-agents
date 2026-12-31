import OMAReductions.R_mo_81906_R1
import Mathlib
section
open NumberField Height Module Real Matrix

def ColumnGap : Prop :=
  ∀ {K : Type} [Field K] [NumberField K], let d := finrank ℚ K
  ∀ {ι φ:Type} [Fintype ι] [DecidableEq ι] [Fintype φ] [Nontrivial ι]
   (L J g:ℝ) (X:ℕ) (A:φ→Matrix ι ι (𝓞 K)) (Y:Matrix ι ι K) (t:ι→ℝ) (j:ι)
   (w:InfinitePlace K→φ) (v:FinitePlace K→φ)
   (a:InfinitePlace K→ι→ℝ) (b:FinitePlace K→ι→ℝ)
   (S:Finset (FinitePlace K)),
   let n := Fintype.card ι
   let q := Fintype.card φ
   let r := q+d
   let V := ∑ i, ((∑ u, u.mult*a u i)+∑ᶠ u, b u i)/d
   let M := fun c => (A c).map (algebraMap _ K)
   (∀ c, (M c).det≠0)→(∀ c i l, house (A c i l:K)≤exp L) →
   8*(1+log d)+log (rootDiscr K)≤L →
   (∑ u ∈ S, log (Ideal.absNorm u.maximalIdeal.asIdeal))/d≤L →
   (∀ u ∉ S, b u=0)→0≤a→0≤b →
   Y.det≠0→(∀ i l, absLogHeight₁ (Y i l)≤8*J) →
   (∀ (u:InfinitePlace K) i l, u ((M (w u)*ᵥ Y.col l) i)≤exp (a u i+t l)) →
   (∀ (u:FinitePlace K) i l, u ((M (v u)*ᵥ Y.col l) i)≤exp (b u i)) →
   8≤X→(∀ i, |t i|≤J)→0≤g→(∀ i≠j, t j+g≤t i) →
   2^(2^48*(5*(q+1)*n^2)*X^4*(max ((r+1)*n) X).size^3)*L≤J →
   V≤2*J→(2*n+1/8)*J≤(X+1)*(g-V-∑ i, t i) →
   (r:ℕ)*X*(logHeight (Y.col j)/d)≤J

def EffectiveSchmidt : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {d n R : ℕ},
    finrank ℚ K = d → ∀ (F : Finset (Fin n → K)), F.card = R → ∀ {η : ℝ},
    (∀ a ∈ F, logHeight (Fin.cons 1 a : Fin (n+1) → K) / d ≤ η) →
    ∀ (S : Finset (FinitePlace K))
      (L : InfinitePlace K → Fin n → Fin n → K) (M : FinitePlace K → Fin n → Fin n → K),
    (∀ w i, L w i ∈ F) → (∀ v ∈ S, ∀ i, M v i ∈ F) →
    (∀ w, LinearIndependent K (L w)) → (∀ v ∈ S, LinearIndependent K (M v)) →
    ∀ (t : ℕ) {x : Fin n → K}, x ≠ 0 → ∀ {H : ℝ}, mulHeight x ≤ H →
    (∏ w : InfinitePlace K, ∏ i, (w (L w i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
      ∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ x) / ⨆ j, v (x j) ≤ H ^ (-(n + 1 / (t+1)) : ℝ) →
    2 ^ ((16*(n+R+1))^(3*n+37)*(t+1)^4*(Nat.log 2 ((d+1)*(t+1))+1)^3) *
      (1+η+Real.log |(discr K : ℝ)|+(∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal))/d)
      ≤ Real.log H / d →
    ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ logHeight y / d ≤ 4^n*(n+1)^2*(1+η)

end


/-!
由首列高度估计推出有效子空间定理。基于 Luke Sernau 整理的 abc-lean。
https://github.com/lsernau/abc-lean/tree/main/src
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0.
为 Mathlib 4.33.1 调整数域、赋值、高度及格点引理。
通过有限处的局部次数把边长转为 Mathlib 的正规化绝对值。
-/
noncomputable section

section
theorem finsum_le_finsum {ι : Type*} {f g : ι → ℝ}
    (a : Function.HasFiniteSupport f) (b : Function.HasFiniteSupport g) (le : ∀ i, f i ≤ g i) :
    ∑ᶠ i, f i ≤ ∑ᶠ i, g i := by
  classical
  let s := (Set.Finite.union a b).toFinset
  rw [finsum_eq_sum_of_support_subset _ (s := s) (by simp [s]),
    finsum_eq_sum_of_support_subset _ (s := s) (by simp [s])]
  exact Finset.sum_le_sum fun i _ => le i
/-
Copyright (c) 2020 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin Buzzard, Johan Commelin, Patrick Massot, Filippo A. E. Nuccio
-/
namespace Valuation
variable {R Γ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ)
theorem exists_map_eq_of_map_sum_eq_zero {ι : Type*} {s : Finset ι} {f : ι → R}
    {k : ι} (hk : k ∈ s) (hs : v (f k) ≠ 0) (h : v (∑ i ∈ s, f i) = 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ v (f i) ≠ 0 ∧ v (f j) ≠ 0 ∧ v (f i) = v (f j) := by
  classical
  by_contra! hne
  obtain ⟨c, hck, hc⟩ := Finset.exists_max_image s (fun i => v (f i)) ⟨k, hk⟩
  have hvc : 0 < v (f c) := (zero_lt_iff.2 hs).trans_le (hc k hk)
  apply hvc.ne
  rw [← h]
  refine map_sum_eq_of_lt v hck fun i hi => ?_
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
  by_cases hfi : v (f i) = 0
  · rwa [hfi]
  · exact lt_of_le_of_ne (hc i hi.1) (hne i hi.1 c hck hi.2 hfi hvc.ne')

end Valuation
/-
Copyright (c) 2026 Aaron Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aaron Liu
-/
namespace Valuation

variable {K A Γ : Type*} [Field K] [Ring A] [Algebra K A]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation A Γ)

/-- If `x` is algebraic over `K`, then `v x` is an `n`-th root of some `v (algebraMap K A r)`. -/
theorem exists_map_pow_eq_map_algebraMap_of_isAlgebraic {x : A} (hx : IsAlgebraic K x) :
    ∃ (n : ℕ) (r : K), 0 < n ∧ n ≤ (minpoly K x).natDegree ∧ v x ^ n = v (algebraMap K A r) := by
  have : Nontrivial A := ⟨0, 1, ne_of_apply_ne v (by simp)⟩
  obtain hx0 | hx0 := eq_or_ne (v x) 0
  · exact ⟨1, 0, one_pos, Nat.one_le_of_lt (minpoly.natDegree_pos hx.isIntegral), by simp [hx0]⟩
  have hne := minpoly.aeval K x
  rw [Polynomial.aeval_eq_sum_range] at hne
  obtain ⟨i, hid, j, hjd, hij, hi0, hj0, hv⟩ :=
    exists_map_eq_of_map_sum_eq_zero v (Finset.self_mem_range_succ (minpoly K x).natDegree)
      (by simp [minpoly.monic hx.isIntegral, hx0]) ((congrArg v hne).trans (map_zero v))
  simp only [Algebra.smul_def, map_mul, map_pow] at hv
  rw [Finset.mem_range, Nat.lt_add_one_iff] at hid hjd
  wlog hji : j < i generalizing i j with ih
  · exact ih j hjd i hid hij.symm hj0 hi0 hv.symm (by order)
  refine ⟨i - j, (minpoly K x).coeff j / (minpoly K x).coeff i,
    Nat.sub_pos_of_lt hji, (Nat.sub_le _ _).trans hid, ?_⟩
  rw [pow_sub_of_lt (v x) hji, ← comap_apply, map_div₀, comap_apply, comap_apply, ← div_eq_mul_inv]
  refine (div_eq_div_iff ?_ ?_).2 ((mul_comm _ _).trans hv)
  · simp [hx0]
  · rw [Algebra.smul_def, map_mul, map_pow, mul_ne_zero_iff] at hi0
    exact hi0.left

end Valuation

-- 0-Lib.NumberField.House.MeanLogNorm
section
open Module Real
open scoped BigOperators
namespace NumberField
variable {F : Type*} [Field F] [NumberField F]
noncomputable def normalizedLogAbsNorm (x : F) : ℝ := log |(Algebra.norm ℚ x : ℝ)| / finrank ℚ F
theorem normalizedLogAbsNorm_nonneg (a : 𝓞 F) : 0 ≤ normalizedLogAbsNorm (a : F) := by
  rw [normalizedLogAbsNorm, ← Algebra.coe_norm_int, Rat.cast_intCast, log_abs]
  positivity [log_intCast_nonneg (Algebra.norm ℤ a)]
@[simp]
theorem normalizedLogAbsNorm_natCast (n : ℕ) : normalizedLogAbsNorm (n : F) = log n := by
  simp [normalizedLogAbsNorm, Algebra.norm_natCast, finrank_pos.ne']
@[simp]
theorem normalizedLogAbsNorm_one : normalizedLogAbsNorm (1 : F) = 0 := by
  simp [normalizedLogAbsNorm]
theorem normalizedLogAbsNorm_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    normalizedLogAbsNorm (x * y) = normalizedLogAbsNorm x + normalizedLogAbsNorm y := by
  simp [normalizedLogAbsNorm, log_mul, hx, hy, add_div]
theorem abs_norm_eq_prod_embeddings (x : F) :
    |(Algebra.norm ℚ x : ℝ)| = ∏ σ : F →+* ℂ, ‖σ x‖ := by
  rw [← Complex.norm_ratCast, ← norm_prod, ← eq_ratCast (algebraMap ℚ ℂ),
    Algebra.norm_eq_prod_embeddings ℚ ℂ x]
  exact congrArg _ (Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) _ _ fun _ ↦ rfl).symm
theorem exists_dvd_natCast_le_pow {z : 𝓞 F} (ne : z ≠ 0) {R : ℝ} (le : house (z : F) ≤ R) :
    ∃ N : ℕ, 0 < N ∧ z ∣ N ∧ N ≤ R ^ finrank ℚ F := by
  refine ⟨(Ideal.span {z}).absNorm, by simpa [pos_iff_ne_zero],
    Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _), ?_⟩
  calc _ = |(Algebra.norm ℚ (z : F) : ℝ)| := by simp [← Algebra.coe_norm_int]
    _ ≤ _ := by
      grw [abs_norm_eq_prod_embeddings, norm_embedding_le_house, Finset.prod_const,
        Finset.card_univ, Embeddings.card, le]
      exact house_nonneg _
theorem sum_log_norm_embedding (x : F) :
    ∑ σ : F →+* ℂ, log ‖σ x‖ = log (Algebra.norm ℚ x) := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  rw [← log_prod (by simp [hx]), ← abs_norm_eq_prod_embeddings, log_abs]
theorem normalizedLogAbsNorm_eq_expect (x : F) :
    normalizedLogAbsNorm x = 𝔼 σ : F →+* ℂ, log ‖σ x‖ := by
  rw [normalizedLogAbsNorm, log_abs, ← sum_log_norm_embedding, Fintype.expect_eq_sum_div_card,
    Embeddings.card]
theorem log_le_normalizedLogAbsNorm {x : F} {q : ℝ} (hq : 0 < q) (h : ∀ σ : F →+* ℂ, q ≤ ‖σ x‖) :
    log q ≤ normalizedLogAbsNorm x := by
  rw [normalizedLogAbsNorm_eq_expect]
  exact Finset.le_expect Finset.univ_nonempty fun σ _ => log_le_log hq (h σ)
theorem normalizedLogAbsNorm_le_log_of_house_le {x : F} {q : ℝ} (hq : 1 ≤ q) (h : house x ≤ q) :
    normalizedLogAbsNorm x ≤ log q := by
  rw [normalizedLogAbsNorm_eq_expect]
  refine Finset.expect_le Finset.univ_nonempty fun σ _ => ?_
  obtain rfl | hx := eq_or_ne x 0
  · simpa using log_nonneg hq
  · exact log_le_log (by simpa) ((norm_embedding_le_house x σ).trans h)
end NumberField
end

-- 1-Definitions.NumberField.Radical
section
open Module Real NumberField IsDedekindDomain
variable {K : Type*} [Field K] [NumberField K]
noncomputable def IsDedekindDomain.HeightOneSpectrum.logNorm (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  log (Ideal.absNorm v.asIdeal)
namespace NumberField
noncomputable def truncatedCount (S : Set (HeightOneSpectrum (𝓞 K))) : ℝ :=
  (∑ᶠ v ∈ S, v.logNorm) / finrank ℚ K
end NumberField
end

-- 2-Lib.CommAlg.Generators
section
open Set
theorem Algebra.mem_span_prod_pow {R A N : Type*} [CommRing R] [Nontrivial R] [CommRing A]
    [Algebra R A] [Algebra.IsIntegral R A] [Fintype N] {x : N → A} {d : ℕ}
    (degree : ∀ c, (minpoly R (x c)).natDegree ≤ d) {a : A} (ha : a ∈ adjoin R (range x)) :
    a ∈ Submodule.span R (range fun ν : N → Fin d ↦ ∏ c, x c ^ (ν c : ℕ)) := by
  classical
  have lower (c) (n : ℕ) : ∃ z : Fin d → R, ∑ i, z i • x c ^ (i : ℕ) = x c ^ n :=
    (Submodule.mem_span_range_iff_exists_fun R).1 <| Submodule.span_mono
      (range_comp_subset_range (Fin.castLE (degree c)) _)
      ((IsIntegral.isIntegral _).mem_span_pow ⟨.X ^ n, by simp⟩)
  choose z power_eq using lower
  refine Submodule.span_le.2 (fun _ monomial ↦ ?_) ((adjoin_eq_span R _).le ha)
  obtain ⟨n, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 monomial
  simp only [← power_eq _ (n _), Fintype.prod_sum, Finset.prod_smul]
  exact sum_mem fun ν _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν, rfl⟩)
section EssFiniteType
variable {R A K L : Type*} [CommRing R] [CommRing A] [CommRing K] [CommRing L] [Algebra R A]
  [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
end EssFiniteType
namespace Valuation
variable {R K Γ : Type*} [CommSemiring R] [CommRing K] [Algebra R K]
  [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {γ : Γ}
theorem lt_of_mem_span {s : Set K} {x : K} (hx : x ∈ Submodule.span R s) (hγ : γ ≠ 0)
    (scalars : ∀ c : R, v (algebraMap R K c) ≤ 1) (generators : ∀ y ∈ s, v y < γ) : v x < γ := by
  obtain ⟨n, c, y, rfl⟩ := Submodule.mem_span_set'.1 hx
  refine v.map_sum_lt hγ fun i _ ↦ ?_
  grw [Algebra.smul_def, v.map_mul, scalars, one_mul]
  exact generators _ (y i).2
theorem le_of_mem_span {s : Set K} {x : K} (hx : x ∈ Submodule.span R s)
    (scalars : ∀ c : R, v (algebraMap R K c) ≤ 1) (generators : ∀ y ∈ s, v y ≤ γ) : v x ≤ γ :=
  le_of_forall_gt fun _ lt ↦
    v.lt_of_mem_span hx lt.ne_zero scalars fun y hy ↦ (generators y hy).trans_lt lt
theorem exists_forall_le_of_fg {R ι : Type*} [CommRing R] [IsNoetherianRing R] [Algebra R K]
    [Nonempty ι] {M : Submodule R K} (fg : M.FG) (scalars : ∀ c : R, v (algebraMap R K c) ≤ 1)
    {a : ι → K} (mem : ∀ i, a i ∈ M) : ∃ i, ∀ j, v (a j) ≤ v (a i) := by
  obtain ⟨s, subset, spans⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (range a)).1
    (fg.of_le (Submodule.span_le.2 (range_subset_iff.2 mem)))
  choose g eq using fun x : s ↦ subset x.2
  obtain ⟨i, largest⟩ : ∃ i, ∀ x, v (a (g x)) ≤ v (a i) :=
    (Std.Total.directed fun i ↦ v (a i)).finite_le g
  refine ⟨i, fun j ↦ ?_⟩
  have combination : a j ∈ Submodule.span R s := spans.le (Submodule.subset_span ⟨j, rfl⟩)
  exact v.le_of_mem_span combination scalars fun y hy ↦ by simpa [eq] using largest ⟨y, hy⟩
end Valuation
end

-- 3-Lib.Valuation.Congruence
section
section Size
variable {F K Γ ι : Type*} [Field K] [GroupWithZero Γ] [LinearOrder Γ] [FunLike F K Γ]
  [MonoidWithZeroHomClass F K Γ] [NonnegHomClass F K Γ] (v : F)
end Size
namespace Valuation
section Elements
variable {R K Γ ι : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation R Γ) {r : Γ}
theorem le_one_of_isIntegral {x : R} (hx : IsIntegral ℤ x) : v x ≤ 1 :=
  (integer.integers v).mem_of_integral hx.tower_top
end Elements
end Valuation
end

-- 4-Lib.Valuation.Discrete.Basic
section
open WithZero
namespace Valuation
variable {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) {x y : K}
def ord (x : K) : ℤ := -log (v x)
@[simp] theorem ord_zero : v.ord 0 = 0 := by simp [ord]
@[simp] theorem ord_one : v.ord 1 = 0 := by simp [ord]
@[simp] theorem ord_neg (x : K) : v.ord (-x) = v.ord x := by simp [ord]
@[simp] theorem ord_inv (x : K) : v.ord x⁻¹ = -v.ord x := by simp [ord]
@[simp] theorem ord_pow (x : K) (n : ℕ) : v.ord (x ^ n) = n * v.ord x := by simp [ord]
@[simp] theorem ord_zpow (x : K) (n : ℤ) : v.ord (x ^ n) = n * v.ord x := by simp [ord]
theorem ord_mul (hx : x ≠ 0) (hy : y ≠ 0) : v.ord (x * y) = v.ord x + v.ord y := by
  simp [ord, log_mul, hx, hy, add_comm]
theorem apply_eq_exp_neg_ord (hx : x ≠ 0) : v x = exp (-v.ord x) := by
  rw [ord, neg_neg, exp_log (v.ne_zero_iff.mpr hx)]
theorem le_ord_iff (hx : x ≠ 0) {n : ℤ} : n ≤ v.ord x ↔ v x ≤ exp (-n) := by
  rw [v.apply_eq_exp_neg_ord hx, exp_le_exp, neg_le_neg_iff]
theorem ord_nonneg_iff : 0 ≤ v.ord x ↔ v x ≤ 1 := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  · rw [v.le_ord_iff hx, neg_zero, exp_zero]
variable {v} {π ϖ : K}
theorem exists_ord_eq (onto : Function.Surjective v) (n : ℤ) : ∃ x ≠ 0, v.ord x = n := by
  obtain ⟨x, hx⟩ := onto (exp (-n))
  exact ⟨x, v.ne_zero_iff.1 (by simp [hx]), by simp [ord, hx]⟩
namespace IsEquiv
variable {w : Valuation K ℤᵐ⁰} (equiv : v.IsEquiv w) (hπ : v.ord π = 1)
include equiv hπ
end IsEquiv
end Valuation
end

-- 5-Lib.Valuation.Discrete.Dedekind
section
open Module Function nonZeroDivisors
namespace IsDedekindDomain.HeightOneSpectrum
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)
noncomputable abbrev ord (x : K) : ℤ := (v.valuation K).ord x
theorem valuation_eq_exp_neg_ord {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (-v.ord x) := Valuation.apply_eq_exp_neg_ord _ hx
theorem le_ord_iff {x : K} (hx : x ≠ 0) {n : ℤ} :
    n ≤ v.ord x ↔ v.valuation K x ≤ WithZero.exp (-n) := Valuation.le_ord_iff _ hx
theorem ord_nonneg_iff {x : K} : 0 ≤ v.ord x ↔ v.valuation K x ≤ 1 := Valuation.ord_nonneg_iff _
theorem ord_algebraMap_nonneg (a : R) : 0 ≤ v.ord (algebraMap R K a) :=
  v.ord_nonneg_iff.2 (v.valuation_le_one a)
theorem le_ord_iff_mem_pow {a : R} (ha : a ≠ 0) {e : ℕ} :
    e ≤ v.ord (algebraMap R K a) ↔ a ∈ v.asIdeal ^ e := by
  rw [v.le_ord_iff (by simpa), valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]
variable (K) in
theorem exists_ord_eq (n : ℤ) : ∃ x : K, x ≠ 0 ∧ v.ord x = n :=
  Valuation.exists_ord_eq (v.valuation_surjective K) n
theorem ord_eq_count (x : K) :
    v.ord x = FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ x) := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [FractionalIdeal.count_zero]
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective R⁰ x
  have ha : a ≠ 0 := IsLocalization.ne_zero_of_mk'_ne_zero hx
  rw [FractionalIdeal.count_well_defined K v (FractionalIdeal.spanSingleton_ne_zero_iff.2 hx)
    (a := b) (J := .span {a}) (by simp [div_eq_inv_mul])]
  simp [Valuation.ord, valuation_of_algebraMap, v.intValuation_if_neg ha,
    v.intValuation_if_neg (nonZeroDivisors.coe_ne_zero b), neg_add_eq_sub]
open FractionalIdeal in
theorem _root_.FractionalIdeal.le_iff_forall_count_le {I J : FractionalIdeal R⁰ K} (hI : I ≠ 0)
    (hJ : J ≠ 0) : I ≤ J ↔ ∀ v : HeightOneSpectrum R, count K v J ≤ count K v I := by
  refine ⟨fun le v ↦ count_mono K v hI le, fun le ↦ (div_le_one₀ hJ.bot_lt).1 ?_⟩
  have nonneg (v) : 0 ≤ count K v (I / J) := by simp [div_eq_mul_inv, count_mul, count_inv, *]
  rw [← finprod_heightOneSpectrum_factorization' K (div_ne_zero hI hJ)]
  refine finprod_induction (· ≤ 1) le_rfl (fun _ _ ↦ mul_le_one') fun v ↦ ?_
  exact zpow_le_one₀ (coeIdeal_ne_zero.2 v.ne_bot).bot_lt coeIdeal_le_one (nonneg v)
theorem count_le_ord {I : FractionalIdeal R⁰ K} {x : K} (hxI : x ∈ I)
    (hx : x ≠ 0) : FractionalIdeal.count K v I ≤ v.ord x := by
  rw [v.ord_eq_count]
  exact FractionalIdeal.count_mono K v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx) (I.spanSingleton_le_iff_mem.mpr hxI)
theorem _root_.FractionalIdeal.mem_iff_forall_valuation_le {I : FractionalIdeal R⁰ K} (hI : I ≠ 0)
    {x : K} : x ∈ I ↔ ∀ v : HeightOneSpectrum R, v.valuation K x ≤ .exp (-I.count K v) := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [I.zero_mem]
  rw [← I.spanSingleton_le_iff_mem, FractionalIdeal.le_iff_forall_count_le (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx) hI]
  simp only [← ord_eq_count, le_ord_iff _ hx]
variable (K) in
theorem _root_.FractionalIdeal.exists_count_eq {n : HeightOneSpectrum R → ℤ}
    (hn : HasFiniteSupport n) :
    ∃ I : FractionalIdeal R⁰ K, I ≠ 0 ∧ ∀ v, FractionalIdeal.count K v I = n v :=
  ⟨∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^ n v,
    finprod_ne_zero fun v ↦ zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot),
    fun v ↦ FractionalIdeal.count_finprod K v n hn⟩
open FractionalIdeal in
theorem exists_mem_ord_eq_count {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) :
    ∃ x ∈ I, x ≠ 0 ∧ v.ord x = FractionalIdeal.count K v I := by
  classical
  by_contra! larger
  have hv : (v.asIdeal : FractionalIdeal R⁰ K) ≠ 0 := coeIdeal_ne_zero.2 v.ne_bot
  have le : I ≤ v.asIdeal * I := fun x mem ↦ by
    obtain rfl | hx := eq_or_ne x 0
    · exact FractionalIdeal.zero_mem _
    refine (mem_iff_forall_valuation_le (mul_ne_zero hv hI)).2 fun w ↦ (w.le_ord_iff hx).1 ?_
    rw [count_mul K w hv hI, count_maximal]
    grind [w.count_le_ord mem hx]
  simpa [count_mul K v hv hI, count_self] using count_mono K v hI le
variable (K) in
theorem exists_ord_eq_and_forall_le_ord {n : HeightOneSpectrum R → ℤ} (hn : HasFiniteSupport n) :
    ∃ x : K, x ≠ 0 ∧ v.ord x = n v ∧ ∀ w, n w ≤ w.ord x := by
  obtain ⟨I, hI, count_eq⟩ := FractionalIdeal.exists_count_eq K hn
  obtain ⟨x, mem, hx, ord_eq⟩ := v.exists_mem_ord_eq_count hI
  exact ⟨x, hx, ord_eq.trans (count_eq v), fun w ↦
    (count_eq w).ge.trans (w.count_le_ord mem hx)⟩
theorem hasFiniteSupport_ord (x : K) :
    HasFiniteSupport fun v : HeightOneSpectrum R ↦ v.ord x := by
  simp only [ord_eq_count]
  exact FractionalIdeal.finite_factors _
theorem eventually_notMem {a : R} (ha : a ≠ 0) :
    ∀ᶠ v : HeightOneSpectrum R in .cofinite, a ∉ v.asIdeal := by
  simpa using Ideal.finite_factors (I := .span {a}) (by simpa)
theorem exists_forall_sub_mem_pow {e : HeightOneSpectrum R → ℕ} (he : e.HasFiniteSupport)
    (a : HeightOneSpectrum R → R) :
    ∃ y, ∀ v : HeightOneSpectrum R, y - a v ∈ v.asIdeal ^ e v := by
  obtain ⟨y, hy⟩ : ∃ y, ∀ v ∈ he.toFinset, y - a v ∈ v.asIdeal ^ e v :=
    exists_forall_sub_mem_ideal _ _ (prime := fun v _ ↦ v.prime)
      (coprime := fun _ _ _ _ ↦ mt HeightOneSpectrum.ext) fun v ↦ a v
  refine ⟨y, fun v ↦ ?_⟩
  by_cases zero : e v = 0
  · simp [zero]
  · exact hy v (he.mem_toFinset.2 zero)
theorem exists_valuation_sub_le {n : HeightOneSpectrum R → ℤ} (hn : n.HasFiniteSupport)
    {a : HeightOneSpectrum R → K} (integral : ∀ᶠ v in .cofinite, valuation K v (a v) ≤ 1) :
    ∃ y : K, ∀ v : HeightOneSpectrum R, v.valuation K (y - a v) ≤ .exp (n v) := by
  obtain ⟨S, small⟩ : ∃ S : Finset _, ∀ v ∉ S, valuation K v (a v) ≤ .exp (n v) :=
    ⟨(Set.Finite.union integral hn).toFinset, by simp +contextual⟩
  obtain ⟨⟨d, hd⟩, multiples⟩ := IsLocalization.exist_integer_multiples R⁰ S a
  have ne : algebraMap R K d ≠ 0 := by simpa using hd
  choose! b eq using multiples
  obtain ⟨c, congruent⟩ := exists_forall_sub_mem_pow
    (e := fun v ↦ (v.ord (algebraMap R K d) - n v).toNat) (.comp ((hasFiniteSupport_ord _).fun_sub hn) Int.toNat_zero)
    (Set.indicator S b)
  have near (v) : valuation K v (algebraMap R K (c - Set.indicator S b v) / algebraMap R K d) ≤
      .exp (n v) := by
    grw [map_div₀, div_eq_mul_inv, valuation_of_algebraMap,
      (v.intValuation_le_pow_iff_mem ..).2 (congruent v), v.valuation_eq_exp_neg_ord ne,
      ← WithZero.exp_neg, ← WithZero.exp_add, WithZero.exp_le_exp]
    omega
  refine ⟨algebraMap R K c / algebraMap R K d, fun v ↦ ?_⟩
  by_cases mem : v ∈ S
  ·
    simpa [mem, eq, sub_div, Algebra.smul_def, ne] using near v
  ·
    simpa [mem] using (v.valuation K).map_sub_le (near v) (small v mem)
end IsDedekindDomain.HeightOneSpectrum
end

-- 6-Lib.NumberField.Order
section
open Module Function Real
namespace Function.HasFiniteSupport
variable {α : Type*}
theorem intCast {f : α → ℤ} (hf : HasFiniteSupport f) : HasFiniteSupport fun a ↦ (f a : ℝ) :=
  hf.fun_comp (by simp)
end Function.HasFiniteSupport
open NumberField IsDedekindDomain
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
namespace IsDedekindDomain.HeightOneSpectrum
variable (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
noncomputable def p : ℕ := ringChar (𝓞 K ⧸ v.asIdeal)
noncomputable abbrev valuationRing : ValuationSubring K := (v.valuation K).valuationSubring
theorem eventually_mem_valuationRing (a : K) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in .cofinite, a ∈ v.valuationRing :=
  (Support.finite (𝓞 K) a).subset fun v (pole : ¬v.valuation K a ≤ 1) ↦ not_le.1 pole
theorem logNorm_pos : 0 < v.logNorm :=
  log_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
theorem prime_p : v.p.Prime :=
  CharP.prime_ringChar (𝓞 K ⧸ v.asIdeal)
instance fact_prime_p : Fact v.p.Prime :=
  ⟨v.prime_p⟩
omit [NumberField K] in
theorem natCast_mem_iff {n : ℕ} : (n : 𝓞 K) ∈ v.asIdeal ↔ v.p ∣ n := by
  rw [p, ← ringChar.spec, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
theorem p_eq_iff {p : ℕ} (hp : p.Prime) : v.p = p ↔ (p : 𝓞 K) ∈ v.asIdeal := by
  rw [natCast_mem_iff, Nat.prime_dvd_prime_iff_eq v.prime_p hp]
variable (K) in
theorem _root_.NumberField.exists_prime_above (p : ℕ) [Fact p.Prime] :
    ∃ v : HeightOneSpectrum (𝓞 K), v.p = p := by
  obtain ⟨P, prime, above⟩ := (Ideal.span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 K)
  have mem : (p : 𝓞 K) ∈ P := by simpa using above.over.le (Ideal.mem_span_singleton_self _)
  exact ⟨⟨P, prime, fun bot ↦ NeZero.ne p (by simpa [bot] using mem)⟩,
    (p_eq_iff _ Fact.out).2 mem⟩
instance liesOver_span_p : v.asIdeal.LiesOver (Ideal.span {(v.p : ℤ)}) := by
  rw [p, Ideal.ringChar_quot]
  exact Int.liesOver_span_absNorm v.asIdeal
theorem logNorm_eq_inertiaDeg_mul : v.logNorm = v.asIdeal.inertiaDeg ℤ * log v.p := by
  rw [logNorm, ← Ideal.pow_inertiaDeg v.p v.asIdeal, Nat.cast_pow, log_pow]
theorem pow_absNorm_pow_sub_mem (a : 𝓞 K) (k : ℕ) :
    a ^ Ideal.absNorm v.asIdeal ^ k - a ∈ v.asIdeal := by
  let := Ideal.Quotient.field v.asIdeal
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  rw [← Ideal.Quotient.eq, map_pow, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card,
    FiniteField.pow_card_pow]
instance liesOver_under : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
theorem ord_algebraMap (x : K) :
    w.ord (algebraMap K L x) = w.asIdeal.ramificationIdx (𝓞 K) * (w.under (𝓞 K)).ord x := by
  simp [ord, Valuation.ord, ← valuation_liesOver L (w.under (𝓞 K)) w]
  exact .inl (Ideal.ramificationIdx'_eq_ramificationIdx _ w.asIdeal (w.under (𝓞 K)).ne_bot)
omit [NumberField K] [NumberField L] in
variable (L) in
theorem bijOn_asIdeal_primesOver :
    Set.BijOn asIdeal {w | w.under (𝓞 K) = v} (v.asIdeal.primesOver (𝓞 L)) := by
  refine ⟨?maps, asIdeal_injective.injOn, fun P ⟨prime, above⟩ ↦ ?onto⟩
  case maps =>
    rintro w rfl
    exact ⟨w.isPrime, inferInstance⟩
  case onto =>
    exact ⟨⟨P, prime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩,
      HeightOneSpectrum.ext above.over.symm, rfl⟩
variable (L) in
theorem finite_setOf_under_eq : {w : HeightOneSpectrum (𝓞 L) | w.under (𝓞 K) = v}.Finite :=
  (v.bijOn_asIdeal_primesOver L).finite_iff_finite.2 (Algebra.QuasiFinite.finite_primesOver _)
variable (L) in
theorem sum_ramificationIdx_mul_inertiaDeg : ∑ w ∈ (v.finite_setOf_under_eq L).toFinset,
    w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) = finrank K L := by
  have := (v.finite_setOf_under_eq L).fintype
  have := (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) v.asIdeal).fintype
  rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L,
    ← v.asIdeal.sum_ramification_inertia_eq_finrank (𝓞 L),
    ← (v.bijOn_asIdeal_primesOver L).equiv.sum_comp]
  exact Finset.sum_subtype _ (by simp) _
variable (L) in
theorem _root_.NumberField.sum_ramificationIdx_mul_logNorm :
    ∑ w ∈ (v.finite_setOf_under_eq L).toFinset, w.asIdeal.ramificationIdx (𝓞 K) * w.logNorm =
      finrank K L * v.logNorm := by
  rw [← v.sum_ramificationIdx_mul_inertiaDeg L, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  obtain rfl : w.under (𝓞 K) = v := by simpa using hw
  simp [logNorm, ← (w.asIdeal.under (𝓞 K)).absNorm_pow_inertiaDeg w.asIdeal, mul_assoc]
variable (L) in
theorem _root_.NumberField.finite_preimage_under {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Finite) : {w : HeightOneSpectrum (𝓞 L) | w.under (𝓞 K) ∈ S}.Finite :=
  hS.preimage' fun v _ ↦ v.finite_setOf_under_eq L
omit [NumberField K] [NumberField L] in
variable (L) in
theorem _root_.NumberField.under_surjective :
    Surjective fun w : HeightOneSpectrum (𝓞 L) ↦ w.under (𝓞 K) := fun v ↦
  have ⟨_, above⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 L)
  ((v.bijOn_asIdeal_primesOver L).surjOn above).imp fun _ ↦ And.left
instance _root_.NumberField.infinite_heightOneSpectrum : Infinite (HeightOneSpectrum (𝓞 K)) :=
  .of_surjective _ (Rat.HeightOneSpectrum.primesEquiv.surjective.comp (under_surjective (K := ℚ) K))
omit [NumberField K] [NumberField L] in
@[simp] theorem p_under : (w.under (𝓞 K)).p = w.p := by
  simp [p, Ideal.ringChar_quot]
end IsDedekindDomain.HeightOneSpectrum
namespace NumberField
noncomputable def primeAverage (b : HeightOneSpectrum (𝓞 K) → ℝ) : ℝ :=
  (∑ᶠ v, b v * v.logNorm) / finrank ℚ K
section PrimeAverage
variable {a b : HeightOneSpectrum (𝓞 K) → ℝ}
@[simp] theorem primeAverage_zero : primeAverage (fun _ : HeightOneSpectrum (𝓞 K) ↦ 0) = 0 := by
  simp [primeAverage]
@[simp] theorem primeAverage_neg : primeAverage (fun v ↦ -a v) = -primeAverage a := by
  simp only [primeAverage, neg_mul, finsum_neg_distrib, neg_div]
@[simp] theorem primeAverage_const_mul (c : ℝ) :
    primeAverage (fun v ↦ c * a v) = c * primeAverage a := by
  simp only [primeAverage, mul_assoc, ← mul_finsum, mul_div_assoc]
theorem primeAverage_mono (hab : ∀ v, a v ≤ b v) (ha : HasFiniteSupport a := by fun_prop)
    (hb : HasFiniteSupport b := by fun_prop) : primeAverage a ≤ primeAverage b := by
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact finsum_le_finsum (by fun_prop) (by fun_prop) fun v ↦
    mul_le_mul_of_nonneg_right (hab v) v.logNorm_pos.le
theorem primeAverage_eq_sum {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : ∀ v ∉ S, b v = 0) :
    primeAverage b = (∑ v ∈ S, b v * v.logNorm) / finrank ℚ K := by
  rw [primeAverage, finsum_eq_sum_of_support_subset]
  exact support_subset_iff'.2 fun v hv ↦ by simp [hS v hv]
theorem finsum_count_mul_logNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 K), I.count K v * v.logNorm = log (FractionalIdeal.absNorm I) := by
  obtain rfl | hI := eq_or_ne I 0
  · simp [FractionalIdeal.count_zero]
  obtain ⟨S, hS⟩ : ∃ S : Finset _, ∀ v, v ∈ S ↔ I.count K v ≠ 0 :=
    Set.Finite.exists_finset I.finite_factors
  have factors : ∏ v ∈ S, (v.asIdeal : FractionalIdeal _ K) ^ I.count K v = I := by
    rw [← finprod_eq_prod_of_mulSupport_subset, I.finprod_heightOneSpectrum_factorization' K hI]
    exact mulSupport_subset_iff'.2 (by simp +contextual [hS])
  rw [finsum_eq_sum_of_support_subset (s := S) _ (support_subset_iff'.2 (by simp +contextual [hS]))]
  have pn (v : HeightOneSpectrum (𝓞 K)) : (v.asIdeal.absNorm : ℝ) ≠ 0 :=
    by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne_zero
  simpa [log_prod, FractionalIdeal.coeIdeal_absNorm, zpow_ne_zero, pn, HeightOneSpectrum.logNorm]
    using! congr(log (FractionalIdeal.absNorm $factors))
theorem primeAverage_count (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :
    primeAverage (fun v : HeightOneSpectrum (𝓞 K) ↦ FractionalIdeal.count K v I) =
      log (FractionalIdeal.absNorm I) / finrank ℚ K := by
  rw [primeAverage, finsum_count_mul_logNorm]
theorem primeAverage_ord (x : K) :
    primeAverage (fun v : HeightOneSpectrum (𝓞 K) ↦ v.ord x) = normalizedLogAbsNorm x := by
  simp only [HeightOneSpectrum.ord_eq_count]
  rw [primeAverage_count, FractionalIdeal.absNorm_span_singleton, Rat.cast_abs,
    normalizedLogAbsNorm]
variable (L) in
theorem primeAverage_under (hb : HasFiniteSupport b := by fun_prop) :
    primeAverage (fun w : HeightOneSpectrum (𝓞 L) ↦
      w.asIdeal.ramificationIdx (𝓞 K) * b (w.under (𝓞 K))) = primeAverage b := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset _, ∀ v, v ∈ S ↔ b v ≠ 0 := Set.Finite.exists_finset hb
  let above (v : HeightOneSpectrum (𝓞 K)) := (v.finite_setOf_under_eq L).toFinset
  have fibre (v) : ∑ w ∈ above v, w.asIdeal.ramificationIdx (𝓞 K) * b (w.under (𝓞 K)) * w.logNorm =
      finrank K L * (b v * v.logNorm) := by
    rw [mul_left_comm, ← sum_ramificationIdx_mul_logNorm L, Finset.mul_sum]
    exact Finset.sum_congr rfl (by simp +contextual [mul_assoc, mul_left_comm])
  have degree_pos : 0 < finrank K L := finrank_pos
  calc _ = (∑ v ∈ S, finrank K L * (b v * v.logNorm)) / finrank ℚ L := by
        rw [primeAverage_eq_sum (S := S.biUnion above) (by simp +contextual [hS, above]),
          Finset.sum_biUnion fun _ _ _ _ ↦ by simp +contextual [above, Finset.disjoint_left]]
        simp only [fibre]
    _ = primeAverage b := by
        rw [primeAverage_eq_sum (S := S) (by simp [hS]), ← Finset.mul_sum,
          ← finrank_mul_finrank ℚ K L]
        simp [field]
end PrimeAverage
section TruncatedCount
variable {S T : Set (HeightOneSpectrum (𝓞 K))}
theorem truncatedCount_eq_primeAverage :
    truncatedCount S = primeAverage (S.indicator fun _ ↦ 1) := by
  simp only [truncatedCount, primeAverage, finsum_mem_def, ← Set.indicator_mul_left, one_mul]
theorem truncatedCount_coe (S : Finset (HeightOneSpectrum (𝓞 K))) :
    truncatedCount (S : Set (HeightOneSpectrum (𝓞 K))) = (∑ v ∈ S, v.logNorm) / finrank ℚ K := by
  rw [truncatedCount, finsum_mem_coe_finset]
@[simp] theorem truncatedCount_empty : truncatedCount (∅ : Set (HeightOneSpectrum (𝓞 K))) = 0 := by
  simp [truncatedCount]
theorem truncatedCount_nonneg : 0 ≤ truncatedCount S :=
  div_nonneg (finsum_nonneg fun v ↦ finsum_nonneg fun _ ↦ v.logNorm_pos.le) (Nat.cast_nonneg _)
end TruncatedCount
end NumberField
end

-- 7-Lib.NumberField.Prime.CoprimeIntegers
section
open Module Real IsDedekindDomain Chebyshev
theorem Chebyshev.sq_div_ten_le_theta {y : ℝ} (hy : 100 ≤ y) : y ^ 2 / 10 ≤ θ (y ^ 2) := by
  have log_le : log y ≤ y / 7 := (log_le_iff_le_exp (by positivity)).2 <| by
    nlinarith [quadratic_le_exp_of_nonneg (x := y / 7) (by positivity)]
  have cube : y ^ 2 + 2 ≤ y ^ 3 := by nlinarith
  calc y ^ 2 / 10 ≤ (y ^ 2 - 1) * log 2 - 3 * log y - 2 * y * (2 * log y) := by
        nlinarith [log_two_gt_d9, log_two_lt_d9]
    _ ≤ θ (y ^ 2) := by
        grw [← theta_ge' (by nlinarith), cube, sqrt_sq (by linarith)]
        simp
theorem Nat.exists_coprime_mem_Ioc {N : ℕ} (hN : N ≠ 0) {x : ℝ} (hx : 100 ≤ x)
    (small : Real.log N ≤ x) : ∃ n : ℕ, n.Coprime N ∧ (n : ℝ) ∈ Set.Ioc x (x ^ 2) := by
  by_contra! none
  have dvd : primorial ⌊x ^ 2⌋₊ ∣ N * primorial ⌊x⌋₊ := by
    refine Finset.prod_primes_dvd _ (fun q hq ↦ (prime_of_mem_primesLE hq).prime) fun q hq ↦ ?_
    obtain ⟨le, prime⟩ := mem_primesLE.1 hq
    rw [prime.dvd_mul, prime.dvd_primorial_iff, le_floor_iff (by linarith), or_iff_not_imp_left]
    exact fun not_dvd ↦ le_of_not_gt fun lt ↦
      none q (prime.coprime_iff_not_dvd.2 not_dvd) ⟨lt, (le_floor_iff (sq_nonneg x)).1 le⟩
  have le_mul := calc x ^ 2 / 10
    _ ≤ θ (x ^ 2) := sq_div_ten_le_theta hx
    _ ≤ Real.log N + θ x := by
        grw [theta_eq_log_primorial, theta_eq_log_primorial, le_of_dvd ?_ dvd, cast_mul,
          log_mul] <;> simp [hN, pos_iff_ne_zero, primorial_ne_zero]
    _ ≤ x + (4 - 1) * x := by
        grw [small, theta_le_log4_mul_x (by linarith), log_le_sub_one_of_pos four_pos]
  nlinarith
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
theorem exists_isCoprime_mem_Ioc {M : 𝓞 K} (hM : M ≠ 0) {q x : ℝ} (le : house (M : K) ≤ q)
    (hx : 100 ≤ x) (small : finrank ℚ K * log q ≤ x) :
    ∃ n : ℕ, IsCoprime (n : 𝓞 K) M ∧ (n : ℝ) ∈ Set.Ioc x (x ^ 2) := by
  obtain ⟨N, pos, dvd, N_le⟩ : ∃ N : ℕ, 0 < N ∧ M ∣ N ∧ N ≤ q ^ finrank ℚ K :=
    exists_dvd_natCast_le_pow hM le
  have log_le : log N ≤ x := by grw [N_le, log_pow, small]
  obtain ⟨n, coprime, mem⟩ := Nat.exists_coprime_mem_Ioc pos.ne' hx log_le
  exact ⟨n, coprime.cast.of_isCoprime_of_dvd_right dvd, mem⟩
end NumberField
end

-- 8-Lib.Valuation.AbsoluteValue.Basic
section
namespace AbsoluteValue
variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
section Triangle
variable (w : AbsoluteValue K ℝ)
open Classical in
noncomputable def arch : ℕ := if IsNonarchimedean w then 0 else 1
variable {w} in
theorem arch_eq_one (two : w 2 = 2) : w.arch = 1 :=
  if_neg fun le ↦ by simpa [one_add_one_eq_two, two] using le 1 1
theorem add_le_add_pow_mul {x y : K} {a b B : ℝ} (hx : w x ≤ a ^ w.arch * B)
    (hy : w y ≤ b ^ w.arch * B) : w (x + y) ≤ (a + b) ^ w.arch * B := by
  unfold arch at *
  split_ifs at * with nonarchimedean
  · exact (nonarchimedean x y).trans (max_le hx hy)
  · linarith [w.add_le x y]
theorem sum_le_card_pow_arch_mul {ι : Type*} {s : Finset ι} {x : ι → K} {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ i ∈ s, w (x i) ≤ B) : w (∑ i ∈ s, x i) ≤ s.card ^ w.arch * B := by
  induction s using Finset.cons_induction with
  | empty => simpa using mul_nonneg (pow_nonneg le_rfl _) hB
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at hx
    simpa [add_comm] using w.add_le_add_pow_mul (a := 1) (by simpa using hx.1) (ih hx.2)
theorem natCast_le_pow_arch (n : ℕ) : w n ≤ n ^ w.arch := by
  simpa using w.sum_le_card_pow_arch_mul (s := .range n) (x := 1) zero_le_one
theorem intCast_le_pow_arch (n : ℤ) : w n ≤ |(n : ℝ)| ^ w.arch := by
  grw [← w.apply_natAbs_eq, w.natCast_le_pow_arch, Nat.cast_natAbs, Int.cast_abs]
end Triangle
def _root_.Valuation.toAbsoluteValue (V : Valuation K NNReal) : AbsoluteValue K ℝ where
  toFun a := V a
  map_mul' a b := by simp
  nonneg' a := (V a).coe_nonneg
  eq_zero' a := by simp
  add_le' a b := IsNonarchimedean.add_le (fun a ↦ (V a).coe_nonneg) V.map_add
theorem _root_.Valuation.exists_isEquiv_real {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    [MulArchimedean Γ] (V : Valuation K Γ) : ∃ W : Valuation K NNReal, W.IsEquiv V := by
  let := ValuativeRel.ofValuation V
  have := Valuation.Compatible.ofValuation V
  obtain ⟨⟨f, mono⟩⟩ := ValuativeRel.IsRankLeOne.of_compatible_mulArchimedean V
  exact ⟨(ValuativeRel.valuation K).map f mono.monotone,
    (Valuation.isEquiv_map_self_of_strictMono f mono).trans (ValuativeRel.isEquiv _ V)⟩
noncomputable def _root_.Valuation.rpow (V : Valuation K NNReal) {c : ℝ} (hc : 0 < c) :
    Valuation K NNReal :=
  V.map { NNReal.rpowMonoidHom c with
    map_zero' := NNReal.zero_rpow hc.ne'
    } (NNReal.monotone_rpow_of_nonneg hc.le)
theorem _root_.Valuation.isEquiv_rpow (V : Valuation K NNReal) {c : ℝ} (hc : 0 < c) :
    V.IsEquiv (V.rpow hc) :=
  fun _ _ ↦ (NNReal.rpow_le_rpow_iff hc).symm
theorem _root_.Valuation.IsEquiv.exists_rpow_eq {V W : Valuation K NNReal} (equiv : W.IsEquiv V) :
    ∃ (c : ℝ) (hc : 0 < c), W.rpow hc = V := by
  have equiv' : W.toAbsoluteValue.IsEquiv V.toAbsoluteValue := equiv
  obtain ⟨c, hc, power⟩ := isEquiv_iff_exists_rpow_eq.1 equiv'
  exact ⟨c, hc, Valuation.ext fun a ↦ NNReal.eq (congrFun power a)⟩
variable {v hv}
theorem _root_.IsNonarchimedean.abs_add_le (hv : IsNonarchimedean v) {a b : K} {B : ℝ}
    (ha : v a ≤ B) (hb : v b ≤ B) : v (a + b) ≤ B :=
  (hv a b).trans (max_le ha hb)
theorem _root_.IsNonarchimedean.abs_sum_le_of_forall_le (hv : IsNonarchimedean v) {ι : Type*}
    {s : Finset ι} {f : ι → K} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, v (f i) ≤ B) :
    v (∑ i ∈ s, f i) ≤ B :=
  Finset.sum_induction f (v · ≤ B) (fun _ _ ↦ hv.abs_add_le) (by simpa) hf
end AbsoluteValue
end

-- 9-Lib.LinearAlgebra.Determinant.Bounds
section
namespace Matrix
variable {R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]
section AbsoluteValue
variable {K : Type*} [Field K] {w : AbsoluteValue K ℝ} {A : Matrix κ κ K} {a c : κ → ℝ}
variable (w) in
theorem _root_.AbsoluteValue.apply_det_le (le : ∀ i j, w (A i j) ≤ a i * c j) :
    w A.det ≤ (Fintype.card κ).factorial ^ w.arch * ((∏ i, a i) * ∏ j, c j) := by
  have term_le (σ : Equiv.Perm κ) : w (σ.sign • ∏ j, A (σ j) j) ≤ (∏ i, a i) * ∏ j, c j :=
    calc w (σ.sign • ∏ j, A (σ j) j) = ∏ j, w (A (σ j) j) := by
          rw [w.map_units_int_smul, w.map_prod]
      _ ≤ ∏ j, a (σ j) * c j := by
          gcongr with j
          exact le _ j
      _ = (∏ i, a i) * ∏ j, c j := by rw [Finset.prod_mul_distrib, Equiv.prod_comp σ a]
  rw [det_apply, ← Fintype.card_perm]
  exact w.sum_le_card_pow_arch_mul ((w.nonneg _).trans (term_le 1)) fun σ _ ↦ term_le σ
end AbsoluteValue
section Subring
variable {S : Type*} [SetLike S R] [SubringClass S R] {s : S} {Y : Matrix κ κ R}
  (hY : ∀ i j, Y i j ∈ s)
include hY
end Subring
theorem det_mem_graded_sum_add_sum {M S : Type*} [AddCommMonoid M] [SetLike S R]
    [AddSubgroupClass S R] (𝒜 : M → S) [SetLike.GradedMonoid 𝒜] {T : Matrix κ κ R} {r c : κ → M}
    (h : ∀ i j, T i j ∈ 𝒜 (r i + c j)) : T.det ∈ 𝒜 (∑ i, r i + ∑ j, c j) := by
  rw [det_apply]
  refine sum_mem fun σ _ ↦ zsmul_mem ?_ _
  rw [← Equiv.sum_comp σ r, ← Finset.sum_add_distrib]
  exact SetLike.prod_mem_graded 𝒜 _ _ fun i _ ↦ h (σ i) i
end Matrix
end

-- 10-Lib.LinearAlgebra.Determinant.AlternatingMap
section
open Set Matrix Module
variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Fintype ι] [DecidableEq ι] (f : M [⋀^ι]→ₗ[R] N)
theorem AlternatingMap.apply_eq_det_smul (e : Basis ι R M) (θ : ι → M) : f θ = e.det θ • f e := by
  suffices f = e.det.smulRight (f e) from congr($this θ)
  refine e.ext_alternating fun i hi ↦ ?_
  lift i to Equiv.Perm ι using hi.bijective_of_finite
  simp [← Function.comp_def e i, map_perm, e.det_self]
theorem AlternatingMap.map_sum_smul_eq_det_smul (A : Matrix ι ι R) (v : ι → M) :
    f (fun i => ∑ j, A i j • v j) = A.det • f v := by
  simpa [Pi.basisFun_det] using!
    (f.compLinearMap (Fintype.linearCombination R v)).apply_eq_det_smul (Pi.basisFun R ι) A
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
theorem LinearIndependent.ιMulti_ne_zero {p : ℕ} {v : Fin p → V} (hv : LinearIndependent K v) :
    exteriorPower.ιMulti K p v ≠ 0 := by
  simpa [exteriorPower.ιMulti_family] using
    (exteriorPower.ιMulti_family_linearIndependent_field p hv).ne_zero
      (powersetCard.ofFinEmbEquiv (OrderIso.refl (Fin p)).toOrderEmbedding)
end

-- 11-Lib.LinearAlgebra.Determinant.Pivoting
section
variable {ι : Type*}
theorem Matrix.BlockTriangular.det_congr {R α : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [LinearOrder α] {A B : Matrix ι ι R} {b : ι → α} (hB : B.BlockTriangular b)
    (eq : ∀ i j, b j ≤ b i → A i j = B i j) : A.det = B.det := by
  have hA : A.BlockTriangular b := fun i j lt => (eq i j lt.le).trans (hB lt)
  have blocks (a : α) : A.toSquareBlock b a = B.toSquareBlock b a :=
    Matrix.ext fun i j => eq i j (j.2.trans i.2.symm).le
  simp only [hA.det, hB.det, blocks]
theorem Matrix.det_eq_prod_diag_of_triangular {R α : Type*} [CommRing R] [PartialOrder α]
    [Fintype ι] [DecidableEq ι] {t : Matrix ι ι R} (level : ι → α)
    (triangular : ∀ i j, t i j ≠ 0 → i = j ∨ level j < level i) : t.det = ∏ i, t i i := by
  rw [← det_diagonal]
  refine (blockTriangular_diagonal (b := OrderDual.toDual ∘ toLinearExtension ∘ level) _).det_congr
    fun i j le => ?_
  have : ¬ level j < level i := fun lt =>
    (toLinearExtension.monotone.strictMono_of_injective Function.injective_id lt).not_ge le
  grind [diagonal_apply]
end

-- 12-Lib.LinearAlgebra.Rank.Basic
section
open Module Function
namespace Module.Basis
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] (e : Basis ι K V) {s t : Set V}
include e
theorem exists_subset_range_subset (hs : LinearIndepOn K id s) (subset : s ⊆ t)
    (spans : ⊤ ≤ Submodule.span K t) : ∃ b : Basis ι K V, s ⊆ .range b ∧ .range b ⊆ t := by
  let b := extendLe hs subset spans
  use b.reindex (b.indexEquiv e)
  rw [range_reindex]
  exact ⟨subset_extendLe .., extendLe_subset ..⟩
theorem exists_forall_mem_of_span_eq_top (spans : Submodule.span K s = ⊤) :
    ∃ b : Basis ι K V, ∀ i, b i ∈ s := by
  simpa [Set.range_subset_iff] using
    e.exists_subset_range_subset (linearIndepOn_empty ..) s.empty_subset spans.ge
end Module.Basis
def Submodule.IsSpannedBy {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (M : Submodule K V)
    (p : V → Prop) : Prop :=
  M ≤ span K {x ∈ M | p x}
namespace Submodule.IsSpannedBy
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {M : Submodule K V} {p p' : V → Prop}
end Submodule.IsSpannedBy
theorem MultilinearMap.map_mem_of_mem_span {R κ M N : Type*} [CommRing R] [Fintype κ]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : MultilinearMap R (fun _ : κ => M) N) {G : κ → Set M} {W : Submodule R N}
    (hG : ∀ x, (∀ k, x k ∈ G k) → f x ∈ W) {y : κ → M}
    (hy : ∀ k, y k ∈ Submodule.span R (G k)) : f y ∈ W := by
  classical
  choose n c g eq using fun k ↦ Submodule.mem_span_set'.1 (hy k)
  rw [← funext eq, f.map_sum]
  refine sum_mem fun r _ ↦ ?_
  rw [f.map_smul_univ]
  exact W.smul_mem _ (hG _ fun k ↦ (g k (r k)).2)
namespace Submodule
variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
end Submodule
namespace Matrix
section ColumnSpace
variable {R m r : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Fintype m] [Fintype r]
theorem exists_range_mulVecLin_eq_of_finrank_le {L : Submodule R (m → R)}
    (le : Module.finrank R L ≤ Fintype.card r) : ∃ C : Matrix m r R, C.mulVecLin.range = L := by
  classical
  obtain ⟨k, eq⟩ := Nat.exists_eq_add_of_le le
  let e : (r → R) ≃ₗ[R] L × (Fin k → R) := .ofFinrankEq _ _ (by simp [eq])
  refine ⟨(L.subtype ∘ₗ .fst R L _ ∘ₗ e.toLinearMap).toMatrix', ?_⟩
  simp [← toLin'_apply', LinearMap.range_comp, Submodule.map_top]
end ColumnSpace
section Complement
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {G : Matrix ι ι R}
  {U : Submodule R (ι → R)} {a : ι → R}
variable (G U) in
def perp : Submodule R (ι → R) := G.toBilin'.orthogonal U
theorem mem_perp_span {S : Set (ι → R)} : a ∈ G.perp (.span R S) ↔ ∀ x ∈ S, x ⬝ᵥ G *ᵥ a = 0 :=
  by
    simp only [perp, LinearMap.BilinForm.mem_orthogonal_iff, toBilin'_apply']
    constructor
    · exact fun h x hx => h x (Submodule.subset_span hx)
    · intro h x hx
      induction hx using Submodule.span_induction with
      | mem y hy => exact h y hy
      | zero => simp
      | add y z _ _ h1 h2 => simp [add_dotProduct,h1,h2]
      | smul r y _ h => simp [smul_dotProduct,h]
end Complement
variable {α ι K : Type*} [Fintype ι] [Field K]
section Maximal
variable [DecidableEq ι]
theorem _root_.LinearIndependent.det_ne_zero {R : Type*} [CommRing R] [IsDomain R] {v : ι → ι → R}
    (hv : LinearIndependent R v) : (of v).det ≠ 0 :=
  nonsingular_iff_det_ne_zero.1 (.of_linearIndependent_row hv)
theorem exists_det_ne_zero_of_span_eq_top {g : α → ι → K}
    (span_eq : Submodule.span K (Set.range g) = ⊤) : ∃ p : ι → α, (of fun i ↦ g (p i)).det ≠ 0 := by
  obtain ⟨e, mem⟩ := (Pi.basisFun K ι).exists_forall_mem_of_span_eq_top span_eq
  choose p eq using mem
  use p
  simpa only [eq] using! e.linearIndependent.det_ne_zero
theorem exists_forall_mem_det_ne_zero_of_mem_span {R : Type*} [CommRing R] {A : Matrix α ι R}
    {S : ι → Set α} {M : Matrix ι ι R} (ne : M.det ≠ 0)
    (mem : ∀ i, M i ∈ Submodule.span R (A '' S i)) :
    ∃ p : ι → α, (∀ i, p i ∈ S i) ∧ (A.submatrix p id).det ≠ 0 := by
  contrapose! ne
  refine detRowAlternating.toMultilinearMap.map_mem_of_mem_span (W := ⊥) (fun C hC ↦ ?_) mem
  choose p hp eq using hC
  exact funext eq ▸ ne p hp
variable {R C : Type*} [CommRing R] [Preorder C] {A : Matrix α ι R} {cost : α → C} {r : ι → α}
  (best : MinimalFor (fun r ↦ (A.submatrix r id).det ≠ 0) (cost ∘ ·) r)
include best
theorem det_eq_of_sub_mem_span_cheaper {B : Matrix ι ι R}
    (hB : ∀ i, B i - A (r i) ∈ Submodule.span R (A '' {a | cost a < cost (r i)})) :
    B.det = (A.submatrix r id).det := by
  let M (i) := A (r i)
  let E (i) := B i - M i
  have expand : B.det = ∑ t : Finset ι, det (t.piecewise E M) := by
    rw [← sub_add_cancel B M]
    exact detRowAlternating.toMultilinearMap.map_add_univ E M
  have mixed (t : Finset ι) (ht : t ≠ ∅) : det (t.piecewise E M) = 0 := by
    by_contra ne
    let S (i) := {a | cost a ≤ cost (r i) ∧ (i ∈ t → cost a < cost (r i))}
    have mem (i) : t.piecewise E M i ∈ Submodule.span R (A '' S i) := by
      by_cases hi : i ∈ t
      · simpa [S, hi, and_iff_right_of_imp le_of_lt] using hB i
      · exact Submodule.subset_span ⟨r i, by simp [S, hi, M]⟩
    obtain ⟨p, hp, minor_ne⟩ := exists_forall_mem_det_ne_zero_of_mem_span ne mem
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 ht
    have cheaper : cost ∘ p < cost ∘ r := Pi.lt_def.2 ⟨fun i ↦ (hp i).1, j, (hp j).2 hj⟩
    exact best.not_prop_of_lt cheaper minor_ne
  rw [expand, Fintype.sum_eq_single ∅ mixed, Finset.piecewise_empty]
  rfl
theorem smul_notMem_span_cheaper [IsDomain R] {c : R} (hc : c ≠ 0) (j : ι) :
    c • A (r j) ∉ Submodule.span R (A '' {a | cost a < cost (r j)}) := fun mem ↦ by
  let M := A.submatrix r id
  have row (i) : M i = A (r i) := rfl
  have same : (M.updateRow j ((c + 1) • M j)).det = M.det :=
    det_eq_of_sub_mem_span_cheaper best fun i ↦ by
      by_cases i = j <;> simp [*, add_smul]
  simp [det_updateRow_smul, add_mul, hc, M, best.prop] at same
end Maximal
end Matrix
end

-- 13-Lib.LinearAlgebra.Integral.IntegerMatrix
section
namespace Matrix
variable {l m n : Type} [Fintype m]
variable [Fintype l]
end Matrix
theorem Int.exists_dotProduct_eq_zero_norm_le {μ : Type} [Fintype μ] [Nonempty μ] {d : ℕ}
    {M : Fin d → μ → ℤ} (half : 2 * d ≤ Fintype.card μ) {U : ℝ} (hU : 1 ≤ U)
    (hM : ∀ j, ‖M j‖ ≤ U) :
    ∃ c ≠ 0, (∀ j, M j ⬝ᵥ c = 0) ∧ ‖c‖ ≤ Fintype.card μ * U := by
  set n := Fintype.card μ
  have hn : (1 : ℝ) ≤ n := mod_cast Fintype.card_pos
  obtain rfl | pos := d.eq_zero_or_pos
  · exact ⟨1, one_ne_zero, by simp, by simpa using by bound⟩
  obtain ⟨c, ne, zero, le⟩ :=
    Int.Matrix.exists_ne_zero_int_vec_norm_le (.of M) (by simpa using by omega) (by simpa)
  have d_le : (d : ℝ) ≤ n - d := le_sub_iff_add_le.2 (mod_cast by omega)
  refine ⟨c, ne, congrFun zero, ?_⟩
  calc ‖c‖ ≤ (n * max 1 ‖M‖) ^ (d / (n - d) : ℝ) := by simpa using! le
    _ ≤ n * max 1 ‖M‖ := Real.rpow_le_self_of_one_le (by bound)
        (div_le_one_of_le₀ d_le (d.cast_nonneg.trans d_le))
    _ ≤ n * U := by grw [(pi_norm_le_iff_of_nonneg (by positivity)).2 hM, max_eq_right hU]
end

-- 14-Lib.LinearAlgebra.Subspace.Avoidance
section
open Set
section Grid
open MvPolynomial
variable {R ι κ : Type*} [CommRing R] [IsDomain R] {N : ℕ}
theorem MvPolynomial.exists_eval_add_natCast_ne_zero [Finite κ] {P : MvPolynomial κ R} (ne : P ≠ 0)
    (deg : P.totalDegree ≤ N) (inj : InjOn (Nat.cast : ℕ → R) (Iic N)) (x : κ → R) :
    ∃ n : κ → ℕ, (∀ j, n j ≤ N) ∧ eval (fun j ↦ x j + n j) P ≠ 0 := by
  classical
  contrapose! ne with vanish
  refine eq_zero_of_eval_zero_at_prod_finset P (fun j ↦ (Finset.Iic N).image fun n : ℕ ↦ x j + n)
    (fun j ↦ ?_) fun y hy ↦ ?_
  · rw [Finset.card_image_of_injOn (by simpa [InjOn] using inj), Nat.card_Iic]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree P j).trans deg)
  · choose n n_le eq using fun j ↦ Finset.mem_image.1 (hy j)
    exact _root_.funext eq ▸ vanish n fun j ↦ Finset.mem_Iic.1 (n_le j)
end Grid
section Infinite
variable {R M N : Type*} [Field R] [Infinite R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]
end Infinite
end

-- 15-Lib.Field.FiniteExtension.TraceDual
section
theorem Module.Basis.sum_apply_mul_apply_traceDual {L Ω ι : Type*} [Field L] [NumberField L]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [DecidableEq (L →+* Ω)] [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ L) (σ τ : L →+* Ω) :
    ∑ i, σ (b i) * τ (b.traceDual i) = if σ = τ then 1 else 0 := by
  classical
  let A : Matrix ι (L →ₐ[ℚ] Ω) Ω := .of fun i τ ↦ τ (b.traceDual i)
  let B : Matrix (L →ₐ[ℚ] Ω) ι Ω := .of fun σ i ↦ σ (b i)
  have traces : A * B = 1 := Matrix.ext fun i j ↦ by
    simp [A, B, Matrix.mul_apply, ← map_mul, ← trace_eq_sum_embeddings, b.trace_traceDual_mul,
      Matrix.one_apply, eq_comm]
  have square : Fintype.card ι = Fintype.card (L →ₐ[ℚ] Ω) := by
    rw [AlgHom.card, finrank_eq_card_basis b]
  have inverse : B * A = 1 := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ square).1 traces
  simpa [A, B, Matrix.mul_apply, Matrix.one_apply, DFunLike.ext_iff] using
    congr($inverse σ.toRatAlgHom τ.toRatAlgHom)
end

-- 16-Lib.Field.Transcendence.AlgebraicIndependent
section
open Cardinal Set
variable {R A ι κ : Type*} [CommRing R] [CommRing A] [Algebra R A]
instance {k l : Type*} [Field k] [Field l] [Algebra k l] : FaithfulSMul k l := inferInstance
namespace AlgebraicIndependent
variable [IsDomain A] {x : ι → A}
end AlgebraicIndependent
section AlgebraicClosure
variable {F E : Type*} [Field F] [Field E] [Algebra F E]
end AlgebraicClosure
section Selection
variable {k : Type*} [Field k] [IsDomain A] [Algebra k A] {x : ι → A}
end Selection
variable {k W L : Type*} [Field k] [Field W] [Field L] [Algebra k W] [Algebra k L] [Algebra W L]
  [IsScalarTower k W L]
end

-- 17-Lib.Field.Embedding
section
open Cardinal IntermediateField MvPolynomial Set
universe u
theorem eventually_map_ne_zero {R : Type*} [CommRing R] [IsDomain R] [Algebra.IsAlgebraic ℤ R]
    {a : R} (ne : a ≠ 0) :
    ∀ᶠ p in Filter.atTop, ∀ (κ : Type) [CommRing κ] [CharP κ p] (ψ : R →+* κ), ψ a ≠ 0 := by
  obtain ⟨n, n_ne, dvd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) a).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero ne)
  filter_upwards [Filter.eventually_gt_atTop n.natAbs] with p lt κ _ _ ψ zero
  have p_dvd : (p : ℤ) ∣ n := by simpa [zero, CharP.intCast_eq_zero_iff κ p] using map_dvd ψ dvd
  exact n_ne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs p_dvd lt)
end

-- 18-Lib.CommAlg.Localization.UnitIn
section
def IsUnitIn {F S : Type*} [Field F] [SetLike S F] (A : S) (x : F) : Prop :=
  x ≠ 0 ∧ x ∈ A ∧ x⁻¹ ∈ A
namespace IsUnitIn
variable {F S : Type*} [Field F] [SetLike S F] {A : S} {x y : F}
theorem ne_zero (hx : IsUnitIn A x) : x ≠ 0 := hx.1
theorem mem (hx : IsUnitIn A x) : x ∈ A := hx.2.1
theorem inv_mem (hx : IsUnitIn A x) : x⁻¹ ∈ A := hx.2.2
theorem mono {S' : Type*} [SetLike S' F] {B : S'} (hx : IsUnitIn A x) (hAB : (A : Set F) ⊆ B) :
    IsUnitIn B x :=
  ⟨hx.ne_zero, hAB hx.mem, hAB hx.inv_mem⟩
variable [SubmonoidClass S F]
end IsUnitIn
variable {F S : Type*} [Field F] [SetLike S F] [SubmonoidClass S F] {A : S} {a : A}
theorem isUnitIn_iff_isUnit : IsUnitIn A (a : F) ↔ IsUnit a := by
  simp [IsUnitIn, Submonoid.isUnit_iff_and]
theorem IsUnit.isUnitIn (ha : IsUnit a) : IsUnitIn A (a : F) := isUnitIn_iff_isUnit.2 ha
theorem ValuationSubring.valuation_eq_one_iff_isUnitIn (U : ValuationSubring F) {x : F} :
    U.valuation x = 1 ↔ IsUnitIn U x :=
  ⟨fun one ↦ ((U.valuation_eq_one_iff ⟨x, U.mem_of_valuation_le_one x one.le⟩).2 one).isUnitIn,
    fun unit ↦ (U.valuation_eq_one_iff ⟨x, unit.mem⟩).1 (isUnitIn_iff_isUnit.1 unit)⟩
omit [SubmonoidClass S F] in
theorem IsUnitIn.valuation_eq_one {x : F} (hx : IsUnitIn A x) {U : ValuationSubring F}
    (hU : (A : Set F) ⊆ U) : U.valuation x = 1 :=
  U.valuation_eq_one_iff_isUnitIn.2 (hx.mono hU)
end

-- 19-Definitions.Variety.GeneralType
section
abbrev ValuationSubring.IsOver {K : Type*} [Field K] (O : ValuationSubring K) (k : Type*)
    [CommSemiring k] [Algebra k K] : Prop :=
  ∀ a : k, algebraMap k K a ∈ O
namespace FunctionField
variable {k K : Type*} [Field k] [Field K] [Algebra k K] {n m : ℕ}
end FunctionField
end

-- 20-Lib.Valuation.Polynomial.Basic
section
open Polynomial
namespace Valuation
variable {R A Γ σ : Type*} [CommRing A] [LinearOrderedCommGroupWithZero Γ] (v : Valuation A Γ)
variable [CommRing R] [Algebra R A]
theorem map_aeval_le_mul_pow {P : MvPolynomial σ R} {M γ : Γ} {d : ℕ} {x : σ → A}
    (bound : ∀ ν, v (algebraMap R A (P.coeff ν)) ≤ M) (one_le : 1 ≤ γ) (hx : ∀ i, v (x i) ≤ γ)
    (degree_le : P.totalDegree ≤ d) : v (MvPolynomial.aeval x P) ≤ M * γ ^ d := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine v.map_sum_le fun ν hν ↦ ?_
  simp only [map_mul, map_prod, map_pow]
  grw [bound, hx, Finset.prod_pow_eq_pow_sum, ← degree_le, ← MvPolynomial.le_totalDegree hν]
  exacts [le_rfl, fun _ _ ↦ zero_le]
theorem map_aeval_le {P : MvPolynomial σ R} {M : Γ}
    (bound : ∀ d, v (algebraMap R A (P.coeff d)) ≤ M) {x : σ → A} (hx : ∀ i, v (x i) ≤ 1) :
    v (MvPolynomial.aeval x P) ≤ M := by
  simpa using v.map_aeval_le_mul_pow bound le_rfl hx le_rfl
end Valuation
namespace ValuationSubring
variable {K : Type*} [Field K]
end ValuationSubring
end

-- 21-Lib.Valuation.Basic
section
namespace ValuationSubring
variable {k K : Type*} [CommSemiring k] [Field K] [Algebra k K] {O : ValuationSubring K}
def IsOver.toSubalgebra (hO : O.IsOver k) : Subalgebra k K := { O with algebraMap_mem' := hO }
theorem div_mem_of_valuation_le (O : ValuationSubring K) {a b : K}
    (le : O.valuation a ≤ O.valuation b) : a / b ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ le zero_le
end ValuationSubring
namespace FunctionField
open MvPolynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
section Dual
variable {R A σ : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype σ] [DecidableEq σ]
  {D : σ → Derivation R A A} {u : σ → A} (dual : ∀ i j, D i (u j) = if i = j then 1 else 0)
include dual
end Dual
noncomputable def localAt {R : Type*} [CommRing R] [Algebra R K] (A : Subalgebra R K)
    (O : ValuationSubring K) : Subalgebra R K :=
  (A.saturation (A.toSubmonoid ⊓ MonoidHom.mker O.valuation) inf_le_left).copy
    {x | ∃ s ∈ A, O.valuation s = 1 ∧ s * x ∈ A}
    (Set.ext (by simp [Subalgebra.mem_saturation_iff, and_assoc]))
structure Dominates {k : Type*} [CommRing k] [Algebra k K] (O : ValuationSubring K)
    (R : Subalgebra k K) : Prop where
  subset : (R : Set K) ⊆ O
  inv_mem : ∀ a ∈ R, O.valuation a = 1 → a⁻¹ ∈ R
end FunctionField
end

-- 22-Lib.Valuation.ZariskiRiemann.Compact
section
open Filter Topology
namespace ValuationSubring
variable {K ι : Type*} [Field K] {O : ValuationSubring K}
theorem valuation_le_iff_div_mem (O : ValuationSubring K) {a b : K} (hb : b ≠ 0) :
    O.valuation a ≤ O.valuation b ↔ a / b ∈ O := by
  rw [← valuation_le_one_iff, map_div₀, div_le_one₀ (O.valuation.pos_iff.mpr hb)]
end ValuationSubring
end

-- 23-Lib.Valuation.Extension.Basic
section
open IsLocalRing Polynomial
theorem Ideal.exists_valuationSubring_lt_one_iff {A K : Type*} [CommRing A] [Field K]
    (p : Ideal A) [p.IsPrime] (j : A →+* K) (hp : RingHom.ker j ≤ p) :
    ∃ O : ValuationSubring K, ∀ a, j a ∈ O ∧ (O.valuation (j a) < 1 ↔ a ∈ p) := by
  have units (s : p.primeCompl) : IsUnit (j s) := Ne.isUnit fun zero ↦ s.2 (hp zero)
  let f : Localization.AtPrime p →+* K := IsLocalization.lift units
  obtain ⟨O, mem, _⟩ := exists_factor_valuationRing f
  refine ⟨O, fun a ↦ ?_⟩
  rw [← IsLocalization.lift_eq (S := Localization.AtPrime p) units,
    ← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p]
  exact ⟨mem _,
    (O.valuation_lt_one_iff _).symm.trans (map_mem_nonunits_iff (f.codRestrict _ mem) _)⟩
theorem Valuation.residue_eq_zero_iff_lt_one {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (x : v.valuationSubring) :
    residue v.valuationSubring x = 0 ↔ v x < 1 := by
  rw [residue_eq_zero_iff, mem_maximalIdeal_iff]
namespace Valuation.IsEquiv
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] {O : ValuationSubring K}
  {v : Valuation K Γ} (equiv : O.valuation.IsEquiv v)
end Valuation.IsEquiv
namespace ValuationSubring
variable {K L : Type*} [Field K] [Field L] (O : ValuationSubring K)
theorem isEquiv_valuation_comap (f : L →+* K) :
    (O.comap f).valuation.IsEquiv (O.valuation.comap f) :=
  Valuation.isEquiv_iff_val_le_one.mpr (by simp [valuation_le_one_iff])
theorem valuation_comap_lt_one_iff (f : L →+* K) {z : L} :
    (O.comap f).valuation z < 1 ↔ O.valuation (f z) < 1 :=
  (O.isEquiv_valuation_comap f).lt_one_iff_lt_one
abbrev LiesOver [Algebra K L] (U : ValuationSubring L) (O : ValuationSubring K) : Prop :=
  U.comap (algebraMap K L) = O
variable {O} in
theorem liesOver_of_valuation_lt_one [Algebra K L] {U : ValuationSubring L} (subset : U.IsOver O)
    (lt_one : ∀ a ∈ maximalIdeal O, U.valuation (algebraMap O L a) < 1) : U.LiesOver O := by
  refine le_antisymm (nonunits_le_nonunits.1 fun a ha ↦ ?_) fun a ha ↦ subset ⟨a, ha⟩
  obtain ⟨mem, small⟩ := mem_nonunits_iff_exists_mem_maximalIdeal.1 ha
  exact (U.valuation_comap_lt_one_iff _).2 (lt_one ⟨a, mem⟩ small)
variable [IsAlgClosed K] (W : ValuationSubring K)
end ValuationSubring
end

-- 24-Lib.Curve.FunctionField
section
open IntermediateField Module
namespace Curve
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
instance [CharZero k] (n : ℕ) : NeZero (n.factorial : k) := ⟨mod_cast n.factorial_ne_zero⟩
end Curve
end

-- 25-Lib.Valuation.Gauss.Norm
section
namespace Valuation
variable {R Γ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ]
theorem exists_comap_eq_of_isFractionRing [IsDomain R] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (u : Valuation R Γ) (hu : u.supp = ⊥) :
    ∃ w : Valuation K Γ, w.comap (algebraMap R K) = u := by
  have le : nonZeroDivisors R ≤ u.supp.primeCompl := fun a ha ↦ by
    simpa [Ideal.primeCompl, hu] using nonZeroDivisors.ne_zero ha
  exact ⟨u.extendToLocalization le K, Valuation.ext (u.extendToLocalization_apply_map_apply le K)⟩
section MonoidAlgebra
open AddMonoidAlgebra Finset
variable {M : Type*} [AddCommMonoid M] (u : Valuation R Γ) (χ : AddChar M Γ)
noncomputable def supTerms (P : R[M]) : Γ := P.coeff.support.sup fun d ↦ u (P.coeff d) * χ d
theorem supTerms_le_iff {P : R[M]} {γ : Γ} :
    u.supTerms χ P ≤ γ ↔ ∀ d, u (P.coeff d) * χ d ≤ γ :=
  Finset.sup_le_iff.trans <| forall_congr' fun d ↦ by by_cases P.coeff d = 0 <;> simp [*]
theorem le_supTerms (P : R[M]) (d : M) : u (P.coeff d) * χ d ≤ u.supTerms χ P :=
  (u.supTerms_le_iff χ).1 le_rfl d
theorem supTerms_single (d : M) (a : R) : u.supTerms χ (single d a) = u a * χ d := by
  obtain rfl | ne := eq_or_ne a 0 <;> simp [supTerms, bot_eq_zero, *]
theorem supTerms_add_le (P Q : R[M]) :
    u.supTerms χ (P + Q) ≤ max (u.supTerms χ P) (u.supTerms χ Q) :=
  Finset.sup_le fun d _ ↦ by
    grw [coeff_add, Finsupp.add_apply, u.map_add, ← max_mul_mul_right, le_supTerms, le_supTerms]
theorem supTerms_mul_le (P Q : R[M]) : u.supTerms χ (P * Q) ≤ u.supTerms χ P * u.supTerms χ Q := by
  simp only [AddMonoidAlgebra.mul_def, Finsupp.sum, ← sum_product']
  refine sum_induction _ (u.supTerms χ · ≤ _)
    (fun F G hF hG ↦ (u.supTerms_add_le χ F G).trans (max_le hF hG)) bot_le fun (a, b) _ ↦ ?_
  grw [supTerms_single, map_mul, χ.map_add_eq_mul, mul_mul_mul_comm, le_supTerms, le_supTerms]
theorem exists_supTerms_lt_and_forall_eq {P : R[M]} (ne : u.supTerms χ P ≠ 0) :
    ∃ P', u.supTerms χ P' < u.supTerms χ P ∧ (P + P').coeff.support.Nonempty ∧
      ∀ d ∈ (P + P').coeff.support, u ((P + P').coeff d) * χ d = u.supTerms χ P := by
  classical
  have pos : ⊥ < u.supTerms χ P := bot_eq_zero.trans_lt (zero_lt_iff.2 ne)
  obtain ⟨d, mem, largest⟩ := (Finset.le_sup_iff pos).1 le_rfl
  let P' : R[M] := .ofCoeff (-P.coeff.filter fun d ↦ u (P.coeff d) * χ d < u.supTerms χ P)
  refine ⟨P', (Finset.sup_lt_iff pos).2 (by simp +contextual [P']),
    ⟨d, by simpa [P', largest.not_gt] using mem⟩, fun e ↦ ?_⟩
  obtain large | small := (u.le_supTerms χ P e).eq_or_lt
  · simp [P', large]
  · simp [P', small]
variable [UniqueSums M]
theorem supTerms_mul (P Q : R[M]) : u.supTerms χ (P * Q) = u.supTerms χ P * u.supTerms χ Q := by
  set N := u.supTerms χ
  refine (u.supTerms_mul_le χ P Q).eq_of_not_lt fun lt : N (P * Q) < N P * N Q ↦ ?_
  obtain ⟨P', P_lt : N P' < N P, P_ne, P_eq⟩ :=
    u.exists_supTerms_lt_and_forall_eq χ (left_ne_zero_of_mul lt.ne_zero)
  obtain ⟨Q', Q_lt : N Q' < N Q, Q_ne, Q_eq⟩ :=
    u.exists_supTerms_lt_and_forall_eq χ (right_ne_zero_of_mul lt.ne_zero)
  have small := calc N ((P + P') * (Q + Q'))
    _ ≤ max (max (N (P * Q)) (N P * N Q')) (max (N P' * N Q) (N P' * N Q')) := by
      grw [add_mul, mul_add, mul_add, ← supTerms_mul_le, ← supTerms_mul_le, ← supTerms_mul_le,
        ← supTerms_add_le, ← supTerms_add_le, ← supTerms_add_le]
    _ < N P * N Q := by simp [lt, P_lt, Q_lt, P_lt.pos, Q_lt.pos, mul_lt_mul'']
  obtain ⟨a, ha, b, hb, unique⟩ := UniqueSums.uniqueAdd_of_nonempty P_ne Q_ne
  refine small.not_ge (le_of_eq_of_le ?_ (u.le_supTerms χ _ (a + b)))
  rw [coeff_mul_add_of_uniqueAdd unique, map_mul, χ.map_add_eq_mul, mul_mul_mul_comm, P_eq a ha,
    Q_eq b hb]
noncomputable def monoidGauss : Valuation R[M] Γ where
  toFun := u.supTerms χ
  map_zero' := bot_eq_zero
  map_one' := by simp [one_def, supTerms_single]
  map_mul' := u.supTerms_mul χ
  map_add_le_max' := u.supTerms_add_le χ
end MonoidAlgebra
end Valuation
open MvPolynomial in
theorem ValuationSubring.exists_mvPolynomial_eq_C_mul_residue_ne_zero {K : Type*} [Field K]
    (O : ValuationSubring K) {τ : Type*} (P : MvPolynomial τ K) :
    ∃ (c : K) (Q : MvPolynomial τ O), Q.map (IsLocalRing.residue O) ≠ 0 ∧
      P = .C c * Q.map (algebraMap O K) := by
  obtain rfl | hP := eq_or_ne P 0
  · exact ⟨0, 1, by simp⟩
  obtain ⟨m, hm, largest⟩ :=
    P.support.exists_max_image (O.valuation <| P.coeff ·) (support_nonempty.2 hP)
  have ne : P.coeff m ≠ 0 := mem_support_iff.1 hm
  obtain ⟨Q, hQ⟩ : (P.coeff m)⁻¹ • P ∈ Set.range (MvPolynomial.map (algebraMap O K)) := by
    refine mem_range_map_iff_coeffs_subset.2 fun c hc ↦ ?_
    obtain ⟨d, hd, rfl⟩ := mem_coeffs_iff.1 hc
    exact ⟨⟨_, O.div_mem_of_valuation_le (largest d (support_smul hd))⟩, div_eq_inv_mul ..⟩
  have one : Q.coeff m = 1 := Subtype.ext (by simpa [coeff_map, ne] using congr(($hQ).coeff m))
  exact ⟨P.coeff m, Q, fun zero ↦ by simpa [coeff_map, one] using congr(($zero).coeff m),
    by rw [hQ, ← smul_eq_C_mul, smul_inv_smul₀ ne]⟩
section Integral
open Polynomial
variable {A L : Type*} [CommRing A] [Field L] [Algebra A L] {O : ValuationSubring L} {x : L}
end Integral
end

-- 26-Lib.Valuation.LocalAt
section
theorem ValuationSubring.ne_zero_of_valuation_eq_one {K : Type*} [Field K] {O : ValuationSubring K}
    {a : K} (ha : O.valuation a = 1) : a ≠ 0 :=
  O.valuation.ne_zero_iff.1 (ne_zero_of_eq_one ha)
namespace FunctionField
open ValuationSubring (ne_zero_of_valuation_eq_one)
variable {k K : Type*} [CommRing k] [Field K] [Algebra k K]
  {A B R : Subalgebra k K} {O : ValuationSubring K}
section Fractions
variable {N : Submonoid K} (eq : R = A.saturation (A.toSubmonoid ⊓ N) inf_le_left) (ne : 0 ∉ N)
include eq ne
theorem isLocalization_of_eq_saturation (le : A ≤ R) :
    letI := (Subalgebra.inclusion le).toAlgebra
    IsLocalization (N.comap A.val) R := by
  let := (Subalgebra.inclusion le).toAlgebra
  refine (isLocalization_iff _ _).mpr ⟨fun ⟨s, hs⟩ ↦ ?_, fun x ↦ ?_, fun {a b} hab ↦ ?_⟩
  · have s_ne : (s : K) ≠ 0 := ne_of_mem_of_not_mem hs ne
    have inv_mem : (s : K)⁻¹ ∈ R := eq.ge ⟨s, ⟨s.2, hs⟩, by simp [s_ne]⟩
    exact isUnitIn_iff_isUnit.mp ⟨s_ne, le s.2, inv_mem⟩
  · obtain ⟨s, ⟨hsA, hs⟩, hsx⟩ := eq.le x.2
    exact ⟨(⟨s * x, hsx⟩, ⟨⟨s, hsA⟩, hs⟩), Subtype.ext (mul_comm (x : K) s)⟩
  · exact ⟨1, by rw [Subalgebra.inclusion_injective le hab]⟩
end Fractions
theorem mem_localAt {a : K} : a ∈ localAt A O ↔ ∃ s ∈ A, O.valuation s = 1 ∧ s * a ∈ A :=
  Iff.rfl
theorem le_localAt (A : Subalgebra k K) (O : ValuationSubring K) : A ≤ localAt A O :=
  fun a ha => mem_localAt.2 ⟨1, one_mem A, map_one _, by rwa [one_mul]⟩
theorem localAt_subset {S : Type*} [SetLike S K] [MulMemClass S K] {D : S}
    (subset : (A : Set K) ⊆ D)
    (inverses : ∀ s ∈ A, O.valuation s = 1 → s⁻¹ ∈ D) : (localAt A O : Set K) ⊆ D := by
  rintro a ⟨s, hs, unit, cleared⟩
  simpa [ne_zero_of_valuation_eq_one unit] using mul_mem (inverses s hs unit) (subset cleared)
theorem isUnitIn_localAt_of_valuation_eq_one {a : K} (ha : a ∈ localAt A O)
    (unit : O.valuation a = 1) : IsUnitIn (localAt A O) a := by
  have ne := ne_zero_of_valuation_eq_one unit
  have ⟨s, hs, s_unit, cleared⟩ := ha
  exact ⟨ne, ha, s * a, cleared, by simp [s_unit, unit], by simpa [ne]⟩
theorem dominates_localAt (hA : (A : Set K) ⊆ O) : Dominates O (localAt A O) where
  subset := localAt_subset hA fun _ _ unit ↦ (O.valuation_eq_one_iff_isUnitIn.1 unit).inv_mem
  inv_mem _ ha unit := (isUnitIn_localAt_of_valuation_eq_one ha unit).inv_mem
noncomputable instance : Algebra A (localAt A O) :=
  (Subalgebra.inclusion (le_localAt A O)).toAlgebra
variable (A O) in
noncomputable abbrev valueOneSubmonoid : Submonoid A := (MonoidHom.mker O.valuation).comap A.val
instance isLocalization_localAt_valuation_eq_one (A : Subalgebra k K) (O : ValuationSubring K) :
    IsLocalization (valueOneSubmonoid A O) (localAt A O) :=
  isLocalization_of_eq_saturation (Subalgebra.copy_eq ..) (by simp) _
def centre (A : Subalgebra k K) (O : ValuationSubring K) (hA : (A : Set K) ⊆ O) : Ideal A :=
  (IsLocalRing.maximalIdeal O).comap (A.val.toRingHom.codRestrict O fun a => hA a.2)
instance (hA : (A : Set K) ⊆ O) : (centre A O hA).IsPrime := Ideal.comap_isPrime _ _
theorem mem_centre (hA : (A : Set K) ⊆ O) {a : A} :
    a ∈ centre A O hA ↔ O.valuation (a : K) < 1 :=
  O.valuation_lt_one_iff ⟨a, hA a.2⟩
theorem notMem_centre (hA : (A : Set K) ⊆ O) {a : A} :
    a ∉ centre A O hA ↔ O.valuation (a : K) = 1 := by
  rw [mem_centre, not_lt, ((O.valuation_le_one_iff a).mpr (hA a.2)).ge_iff_eq]
instance (hA : (A : Set K) ⊆ O) : IsLocalization.AtPrime (localAt A O) (centre A O hA) := by
  convert isLocalization_localAt_valuation_eq_one A O
  exact Submonoid.ext fun _ ↦ notMem_centre hA
theorem exists_eq_centre (p : Ideal A) [p.IsPrime] :
    ∃ (O : ValuationSubring K) (hA : (A : Set K) ⊆ O), p = centre A O hA := by
  obtain ⟨O, chevalley : ∀ a : A, a.1 ∈ O ∧ (O.valuation a < 1 ↔ a ∈ p)⟩ :=
    p.exists_valuationSubring_lt_one_iff A.val.toRingHom
      fun a zero ↦ by simp [show a = 0 from Subtype.ext zero]
  exact ⟨O, fun a ha ↦ (chevalley ⟨a, ha⟩).1,
    Ideal.ext fun a ↦ ((mem_centre _).trans (chevalley a).2).symm⟩
section Curve
variable {F : Type*} [Field F] [Algebra F K] {B : Subalgebra F K} [IsIntegrallyClosedIn B K]
end Curve
end FunctionField
end

-- 27-Lib.Valuation.Gauss.Family
section
open MvPolynomial IsLocalRing IntermediateField
namespace Valuation
variable {K E L Γ ι τ : Type*} [Field K] [Field E] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation L Γ} {T : ι → L}
variable (K) in
structure IsGaussFamily (v : Valuation L Γ) (T : ι → L) : Prop where
  le_one (i : ι) : v (T i) ≤ 1
  coeff_le (P : MvPolynomial ι K) (d : ι →₀ ℕ) : v (algebraMap K L (P.coeff d)) ≤ v (aeval T P)
namespace IsGaussFamily
variable (h : v.IsGaussFamily K T)
include h
theorem of_isEquiv {Γ' : Type*} [LinearOrderedCommGroupWithZero Γ'] {v' : Valuation L Γ'}
    (equiv : v.IsEquiv v') : v'.IsGaussFamily K T where
  le_one i := equiv.le_one_iff_le_one.1 (h.le_one i)
  coeff_le P d := (equiv _ _).1 (h.coeff_le P d)
end IsGaussFamily
theorem isGaussFamily_iff_primitive {O : ValuationSubring K}
    (hO : (v.comap (algebraMap K L)).valuationSubring = O) :
    v.IsGaussFamily K T ↔ ∀ Q : MvPolynomial ι O, Q.map (residue O) ≠ 0 → v (aeval T Q) = 1 := by
  refine ⟨fun h Q primitive ↦ ?_, fun unit ↦ ⟨fun i ↦ ?_, fun P d ↦ ?_⟩⟩
  ·
    subst hO
    obtain ⟨d, unit⟩ := MvPolynomial.ne_zero_iff.1 primitive
    rw [coeff_map, Ne, residue_eq_zero_iff_lt_one, not_lt] at unit
    refine le_antisymm (v.map_aeval_le (Q.coeff · |>.2) h.le_one) (unit.trans ?_)
    simpa [coeff_map, aeval_map_algebraMap] using h.coeff_le (Q.map (algebraMap _ K)) d
  · simpa using (unit (X i) (by simp)).le
  ·
    obtain ⟨c, Q, primitive, rfl⟩ := O.exists_mvPolynomial_eq_C_mul_residue_ne_zero P
    have integral : v (algebraMap K L (Q.coeff d).1) ≤ 1 := hO.ge (Q.coeff d).2
    simpa [coeff_map, aeval_map_algebraMap, unit Q primitive] using
      mul_le_mul_right integral (v (algebraMap K L c))
namespace IsGaussFamily
variable (h : v.IsGaussFamily K T)
include h
omit h in
theorem _root_.ValuationSubring.exists_eq_mul_aeval_div_aeval (O : ValuationSubring K) {x : L}
    (hx : x ∈ adjoin K (Set.range T)) : ∃ (c : K) (P Q : MvPolynomial ι O), P.map (residue O) ≠ 0 ∧
      Q.map (residue O) ≠ 0 ∧ x = algebraMap K L c * (aeval T P / aeval T Q) := by
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff K T x).1 hx
  obtain ⟨a, P, hP, rfl⟩ := O.exists_mvPolynomial_eq_C_mul_residue_ne_zero P
  obtain ⟨b, Q, hQ, rfl⟩ := O.exists_mvPolynomial_eq_C_mul_residue_ne_zero Q
  exact ⟨a / b, P, Q, hP, hQ, by simp [aeval_map_algebraMap, mul_div_mul_comm]⟩
section LocalRing
variable {B : Subring L} (mem : ∀ i, T i ∈ B)
  (constants : ∀ c, v (algebraMap K L c) ≤ 1 → algebraMap K L c ∈ B)
  (inverses : ∀ b ∈ B, v b = 1 → b⁻¹ ∈ B) {x : L} (hx : x ∈ adjoin K (Set.range T))
include mem constants inverses hx
theorem exists_eq_mul_unit : ∃ c, ∃ u ∈ B, v u = 1 ∧ x = algebraMap K L c * u := by
  let O := (v.comap (algebraMap K L)).valuationSubring
  have polynomial (P : MvPolynomial ι O) : aeval T P ∈ B :=
    P.eval₂_mem (fun d _ ↦ constants _ (P.coeff d).2) mem
  obtain ⟨c, P, Q, hP, hQ, rfl⟩ := O.exists_eq_mul_aeval_div_aeval hx
  have unit := (isGaussFamily_iff_primitive rfl).1 h
  exact ⟨c, _, mul_mem (polynomial P) (inverses _ (polynomial Q) (unit Q hQ)),
    by simp [unit P hP, unit Q hQ], by rw [div_eq_mul_inv]⟩
end LocalRing
variable {x : L}
theorem exists_valuation_eq_valuation_algebraMap (hx : x ∈ adjoin K (Set.range T)) :
    ∃ c : K, v x = v (algebraMap K L c) := by
  obtain ⟨c, u, -, unit, rfl⟩ := h.exists_eq_mul_unit (B := ⊤) (by simp) (by simp) (by simp) hx
  exact ⟨c, by simp [unit]⟩
end IsGaussFamily
theorem _root_.ValuationSubring.exists_isGaussFamily (O : ValuationSubring K)
    (hT : AlgebraicIndependent K T) :
    ∃ U : ValuationSubring L, U.LiesOver O ∧ U.valuation.IsGaussFamily K T := by
  have independent : AlgebraicIndependent O T := hT.restrictScalars O.subtype_injective
  obtain ⟨U, centre⟩ : ∃ U : ValuationSubring L, ∀ Q : MvPolynomial ι O,
      aeval T Q ∈ U ∧ (U.valuation (aeval T Q) < 1 ↔ Q.map (residue O) = 0) :=
    have := RingHom.ker_isPrime (MvPolynomial.map (σ := ι) (residue O))
    (RingHom.ker (MvPolynomial.map (residue O))).exists_valuationSubring_lt_one_iff
      (aeval T).toRingHom fun Q root ↦ by simp [independent.eq_zero_of_aeval_eq_zero Q root]
  have constants : U.IsOver O := fun c ↦ by simpa using (centre (C c)).1
  have above : U.LiesOver O := ValuationSubring.liesOver_of_valuation_lt_one constants fun c hc ↦ by
    simpa using (centre (C c)).2.mpr (by simpa)
  have ring : (U.valuation.comap (algebraMap K L)).valuationSubring = O :=
    SetLike.ext (by simp [← above])
  refine ⟨U, above, (isGaussFamily_iff_primitive ring).2 fun Q primitive ↦ ?_⟩
  exact (U.valuation_le_one ⟨_, (centre Q).1⟩).eq_of_not_lt (mt (centre Q).2.mp primitive)
variable [Algebra K E] [Algebra E L] [IsScalarTower K E L] {S : τ → E}
end Valuation
end

-- 28-Lib.Valuation.Extension.Finite
section
open FunctionField IsLocalRing Module Polynomial
noncomputable section
namespace ValuationSubring
variable {F L : Type*} [Field F] [Field L] [Algebra F L] {O : ValuationSubring F}
  {U : ValuationSubring L} {x y : L}
theorem LiesOver.isEquiv (hU : U.LiesOver O) :
    O.valuation.IsEquiv (U.valuation.comap (algebraMap F L)) :=
  hU ▸ U.isEquiv_valuation_comap _
section Valuation
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation F Γ} {a : F}
  (hU : U.LiesOver v.valuationSubring)
include hU
theorem LiesOver.comap_isEquiv : (U.valuation.comap (algebraMap F L)).IsEquiv v :=
  (v.isEquiv_valuation_valuationSubring.trans hU.isEquiv).symm
end Valuation
section IntegralClosure
variable (hU : U.LiesOver O)
include hU
variable [Algebra.IsAlgebraic F L]
end IntegralClosure
end ValuationSubring
end
end

-- 29-Lib.NumberField.Discriminant.Basic
section
open Module Function Real IsDedekindDomain
namespace NumberField
noncomputable def logDegreeRootDiscr (K : Type*) [Field K] [NumberField K] : ℝ :=
  8 * (1 + log (finrank ℚ K)) + log (rootDiscr K)
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
variable (K)
theorem log_rootDiscr : log (rootDiscr K) = log |(discr K : ℝ)| / finrank ℚ K := by
  rw [rootDiscr_def, log_rpow (by simpa using discr_ne_zero K), Int.cast_abs, inv_mul_eq_div]
theorem log_abs_discr_nonneg : 0 ≤ log |(discr K : ℝ)| := by
  simpa using log_intCast_nonneg (discr K)
theorem log_rootDiscr_nonneg : 0 ≤ log (rootDiscr K) := by
  rw [log_rootDiscr]
  exact div_nonneg (log_abs_discr_nonneg K) (Nat.cast_nonneg _)
theorem log_rootDiscr_le_log_abs_discr : log (rootDiscr K) ≤ log |(discr K : ℝ)| := by
  rw [log_rootDiscr]
  exact div_le_self (log_abs_discr_nonneg K) (Nat.one_le_cast.mpr finrank_pos)
@[simp] theorem log_rootDiscr_rat : log (rootDiscr ℚ) = 0 := by
  rw [rootDiscr_rat, log_one]
theorem one_le_logDegreeRootDiscr : 1 ≤ logDegreeRootDiscr K := by
  rw [logDegreeRootDiscr]
  linarith [log_natCast_nonneg (finrank ℚ K), log_rootDiscr_nonneg K]
theorem hundred_mul_finrank_le_exp : 100 * finrank ℚ K ≤ exp (logDegreeRootDiscr K) := by
  have le : (8 : ℕ) + log (finrank ℚ K) ≤ logDegreeRootDiscr K := by
    rw [logDegreeRootDiscr, Nat.cast_ofNat]
    linarith [log_natCast_nonneg (finrank ℚ K), log_rootDiscr_nonneg K]
  grw [← le, exp_add, exp_log (mod_cast finrank_pos), ← exp_one_pow, ← exp_one_gt_two]
  gcongr
  norm_num
theorem log_rootDiscr_le_logDegreeRootDiscr : log (rootDiscr K) ≤ logDegreeRootDiscr K :=
  le_add_of_nonneg_left (by positivity)
theorem one_le_one_add_log_finrank : 1 ≤ 1 + log (finrank ℚ K) :=
  le_add_of_nonneg_right (log_natCast_nonneg _)
theorem one_add_log_finrank_le : 1 + log (finrank ℚ K) ≤ finrank ℚ K := by
  linarith [log_le_sub_one_of_pos (Nat.cast_pos.2 (finrank_pos (R := ℚ) (M := K)))]
noncomputable def degreeDiscrError (B : ℕ) : ℝ := (1 + log (finrank ℚ K)) ^ B + log (rootDiscr K)
section
variable {K} {A A' B B' : ℕ}
end
theorem logDegreeRootDiscr_le_mul_degreeDiscrError {B : ℕ} (hB : 0 < B) :
    logDegreeRootDiscr K ≤ 8 * degreeDiscrError K B := by
  grw [logDegreeRootDiscr, degreeDiscrError, ← le_self_pow₀ (one_le_one_add_log_finrank K) hB.ne']
  linarith [log_rootDiscr_nonneg K]
theorem degreeDiscrError_le (B : ℕ) :
    degreeDiscrError K B ≤ finrank ℚ K ^ B + log (rootDiscr K) := by
  grw [degreeDiscrError, one_add_log_finrank_le]
theorem degreeDiscrError_le_finrank_pow_mul (B : ℕ) :
    degreeDiscrError K B ≤ finrank ℚ K ^ B * (1 + log |(discr K : ℝ)|) := by
  grw [degreeDiscrError_le, log_rootDiscr_le_log_abs_discr, mul_one_add,
    ← le_mul_of_one_le_left (log_abs_discr_nonneg K) (one_le_pow₀ (mod_cast finrank_pos))]
theorem logDegreeRootDiscr_le_mul :
    logDegreeRootDiscr K ≤ 8 * (finrank ℚ K * (1 + log |(discr K : ℝ)|)) := by
  grw [logDegreeRootDiscr_le_mul_degreeDiscrError K one_pos, degreeDiscrError_le_finrank_pow_mul,
    pow_one]
end NumberField
end

-- 30-Lib.Valuation.AbsoluteValue.Real
section
open scoped NNReal
namespace FunctionField
universe u
variable {L K : Type*} [Field L] [Field K] [Algebra L K]
theorem exists_valuation_comap_eq_and_valuationSubring_eq (u : Valuation L ℝ≥0)
    (O : ValuationSubring K)
    (powers : ∀ x, ∃ n : ℕ, 0 < n ∧ ∃ c : L, O.valuation x ^ n = O.valuation (algebraMap L K c))
    (above : O.LiesOver u.valuationSubring) :
    ∃ v : Valuation K ℝ≥0, v.comap (algebraMap L K) = u ∧ v.valuationSubring = O := by
  have below := above.comap_isEquiv
  have : MulArchimedean O.ValueGroup := by
    refine ⟨O.valuation_surjective.forall₂.2 fun x y large ↦ ?_⟩
    obtain ⟨m, hm, c, hc⟩ := powers x
    obtain ⟨n, hn, d, hd⟩ := powers y
    have one_lt : 1 < u d := below.one_lt_iff_one_lt.1 ((one_lt_pow₀ large hn.ne').trans_eq hd)
    obtain ⟨e, le : u c ≤ u d ^ e⟩ := MulArchimedean.arch _ one_lt
    refine ⟨n * e, le_of_pow_le_pow_left₀ hm.ne' zero_le ?_⟩
    calc O.valuation x ^ m ≤ O.valuation (algebraMap L K (d ^ e)) :=
          hc.trans_le ((below ..).2 (by simpa))
      _ = O.valuation y ^ (n * e) := by simp [pow_mul, hd]
      _ ≤ _ := le_self_pow (one_le_pow₀ large.le) hm.ne'
  obtain ⟨w, hw : w.IsEquiv O.valuation⟩ := O.valuation.exists_isEquiv_real
  obtain ⟨c, hc, power : (w.rpow hc).comap (algebraMap L K) = u⟩ :=
    ((hw.comap _).trans below).exists_rpow_eq
  have equiv : (w.rpow hc).IsEquiv O.valuation := (w.isEquiv_rpow hc).symm.trans hw
  exact ⟨w.rpow hc, power, by simpa using (Valuation.isEquiv_iff_valuationSubring ..).1 equiv⟩
section Values
variable {ι Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {T : ι → K}
  (h : v.IsGaussFamily L T) (basis : IsTranscendenceBasis L T) (z : K)
include h basis
theorem _root_.Valuation.IsGaussFamily.exists_pow_eq :
    ∃ n : ℕ, 0 < n ∧ ∃ c : L, v z ^ n = v (algebraMap L K c) := by
  obtain ⟨n, a, pos, -, ha⟩ :=
    v.exists_map_pow_eq_map_algebraMap_of_isAlgebraic (basis.isAlgebraic_field.isAlgebraic z)
  obtain ⟨c, hc⟩ := h.exists_valuation_eq_valuation_algebraMap a.2
  exact ⟨n, pos, c, ha.trans hc⟩
end Values
theorem _root_.IsTranscendenceBasis.exists_isGaussFamily {ι : Type*} {T : ι → K}
    (hT : IsTranscendenceBasis L T) (u : Valuation L ℝ≥0) :
    ∃ v : Valuation K ℝ≥0, v.comap (algebraMap L K) = u ∧ v.IsGaussFamily L T := by
  obtain ⟨O, above, gauss⟩ := u.valuationSubring.exists_isGaussFamily hT.1
  obtain ⟨v, extension, rfl⟩ :=
    exists_valuation_comap_eq_and_valuationSubring_eq u O (gauss.exists_pow_eq hT) above
  exact ⟨v, extension, gauss.of_isEquiv v.isEquiv_valuation_valuationSubring.symm⟩
variable (K) in
theorem exists_valuation_comap_eq (u : Valuation L ℝ≥0) :
    ∃ v : Valuation K ℝ≥0, v.comap (algebraMap L K) = u :=
  let ⟨_, basis⟩ := exists_isTranscendenceBasis L K
  (basis.exists_isGaussFamily u).imp fun _ ↦ And.left
end FunctionField
end

-- 31-Definitions.NumberField.Place
section
open IsDedekindDomain
namespace NumberField
inductive Place (K : Type*) [Field K] [NumberField K]
  | infinite (v : InfinitePlace K)
  | finite (v : HeightOneSpectrum (𝓞 K))
namespace Place
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable (K) in
noncomputable def under : Place L → Place K
  | infinite v => infinite (v.comap (algebraMap K L))
  | finite v => finite (v.under (𝓞 K))
end Place
end NumberField
end

-- 32-Lib.NumberField.Place.Basic
section
open Module Function Real IsDedekindDomain
theorem AbsoluteValue.det_le_exp {K ι : Type*} [Field K] (w : AbsoluteValue K ℝ) [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι K} {a b : ι → ℝ} (hA : ∀ i j, w (A i j) ≤ exp (a i + b j)) :
    w A.det ≤ exp (∑ i, a i + ∑ j, b j + w.arch * log (Fintype.card ι).factorial) := by
  grw [w.apply_det_le (by simpa only [exp_add] using hA), ← exp_sum, ← exp_sum, ← exp_add,
    exp_add _ (_ * _), exp_nat_mul, ← le_exp_log, mul_comm]
namespace NumberField
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
namespace Place
noncomputable def localDegree : Place K → ℕ
  | infinite v => v.mult
  | finite v => v.asIdeal.ramificationIdx (𝓞 ℚ) * v.asIdeal.inertiaDeg ℤ
noncomputable def valueGroupStep : Place K → ℝ
  | infinite _ => 0
  | finite v => log v.p / v.asIdeal.ramificationIdx (𝓞 ℚ)
theorem valueGroupStep_finite_pos (v : HeightOneSpectrum (𝓞 K)) : 0 < (finite v).valueGroupStep :=
  div_pos (log_pos (mod_cast v.prime_p.one_lt))
    (mod_cast v.asIdeal.ramificationIdx_pos _)
theorem valueGroupStep_nonneg : ∀ w : Place K, 0 ≤ w.valueGroupStep
  | infinite _ => le_rfl
  | finite v => (valueGroupStep_finite_pos v).le
protected noncomputable def abs : Place K → AbsoluteValue K ℝ
  | infinite v => v.val
  | finite v => v.adicAbv (b := ⟨exp (finite v).valueGroupStep, (exp_pos _).le⟩)
      (by exact_mod_cast one_lt_exp_iff.mpr (valueGroupStep_finite_pos v))
noncomputable abbrev arch (w : Place K) : ℕ := w.abs.arch
@[simp] theorem arch_infinite (v : InfinitePlace K) : (infinite v).arch = 1 :=
  AbsoluteValue.arch_eq_one (v.map_natCast 2)
@[simp] theorem arch_finite (v : HeightOneSpectrum (𝓞 K)) : (finite v).arch = 0 :=
  if_pos (v.isNonarchimedean_adicAbv _)
@[simp] theorem abs_infinite (v : InfinitePlace K) (x : K) : (infinite v).abs x = v x := rfl
@[simp] theorem under_finite (v : HeightOneSpectrum (𝓞 L)) :
    (finite v).under K = finite (v.under (𝓞 K)) := rfl
theorem localDegree_pos (w : Place K) : 0 < w.localDegree := by
  cases w with
  | infinite v => exact v.mult_pos
  | finite v => exact mul_pos (v.asIdeal.ramificationIdx_pos _) (v.asIdeal.inertiaDeg_pos ℤ)
theorem valueGroupStep_under (w : HeightOneSpectrum (𝓞 L)) :
    ((finite w).under K).valueGroupStep = w.asIdeal.ramificationIdx (𝓞 K) *
    (finite w).valueGroupStep := by
  have he : 0 < w.asIdeal.ramificationIdx (𝓞 K) := w.asIdeal.ramificationIdx_pos (𝓞 K)
  simp only [under_finite, valueGroupStep, w.p_under,
    (w.under (𝓞 K)).asIdeal.ramificationIdx_tower (R := 𝓞 ℚ) w.asIdeal, Nat.cast_mul]
  field_simp
theorem valueGroupStep_under_rat (v : HeightOneSpectrum (𝓞 K)) :
    ((finite v).under ℚ).valueGroupStep = log v.p := by
  rw [valueGroupStep_under]
  exact mul_div_cancel₀ _ (mod_cast (v.asIdeal.ramificationIdx_pos _).ne')
theorem localDegree_mul_valueGroupStep (v : HeightOneSpectrum (𝓞 K)) :
    (finite v).localDegree * (finite v).valueGroupStep = v.logNorm := by
  rw [localDegree, Nat.cast_mul, mul_right_comm, ← valueGroupStep_under, valueGroupStep_under_rat,
    v.logNorm_eq_inertiaDeg_mul, mul_comm]
section Finite
variable (v : HeightOneSpectrum (𝓞 K))
theorem isNonarchimedean_abs_finite : IsNonarchimedean (finite v).abs :=
  v.isNonarchimedean_adicAbv _
theorem _root_.IsDedekindDomain.HeightOneSpectrum.adicAbv_eq_exp {b : NNReal} (hb : 1 < b) {x : K}
    (hx : x ≠ 0) : v.adicAbv hb x = exp (-(v.ord x * log b)) :=
  calc v.adicAbv hb x = b ^ WithZero.log (v.valuation K x) :=
        by
          have hh := WithZeroMulInt.toNNReal_neg_apply hb.ne_bot ((v.valuation K).ne_zero_iff.mpr hx)
          simpa only [NNReal.coe_zpow, WithZero.toAdd_unzero_eq_log] using! congrArg NNReal.toReal hh
    _ = _ := by
        rw [← rpow_intCast, rpow_def_of_pos (mod_cast hb.pos)]
        simp [HeightOneSpectrum.ord, Valuation.ord, mul_comm]
theorem abs_finite_eq_exp {x : K} (hx : x ≠ 0) :
    (finite v).abs x = exp (-(v.ord x * (finite v).valueGroupStep)) :=
  (v.adicAbv_eq_exp _ hx).trans congr(exp (-(_ * $(log_exp _))))
theorem log_abs_finite (x : K) :
    log ((finite v).abs x) = -(v.ord x * (finite v).valueGroupStep) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [abs_finite_eq_exp v hx, log_exp]
theorem abs_finite_le_iff {x y : K} :
    (finite v).abs x ≤ (finite v).abs y ↔ v.valuation K x ≤ v.valuation K y :=
  (WithZeroMulInt.toNNReal_strictMono (one_lt_exp_iff.mpr (valueGroupStep_finite_pos v))).le_iff_le
theorem abs_finite_le_one_iff {x : K} : (finite v).abs x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  simpa using abs_finite_le_iff v (x := x) (y := 1)
theorem abs_finite_le_exp_mul_valueGroupStep_iff {x : K} {n : ℤ} :
    (finite v).abs x ≤ exp (n * (finite v).valueGroupStep) ↔ v.valuation K x ≤ WithZero.exp n := by
  obtain ⟨y, ne, ord_eq⟩ := v.exists_ord_eq K (-n)
  simpa [abs_finite_eq_exp v ne, v.valuation_eq_exp_neg_ord ne, ord_eq] using
    abs_finite_le_iff v (y := y)
theorem abs_finite_le_one_of_isIntegral {x : K} (hx : IsIntegral ℤ x) : (finite v).abs x ≤ 1 :=
  (abs_finite_le_one_iff v).mpr (v.valuation_le_one (⟨x, hx⟩ : 𝓞 K))
noncomputable def valueGroup : Place K → AddSubgroup ℝ
  | infinite _ => ⊤
  | finite v => .zmultiples (finite v).valueGroupStep
variable (w : Place K) {a b : ℝ}
@[simp] theorem log_abs_mem (x : K) : log (w.abs x) ∈ w.valueGroup := by
  cases w <;> simp [valueGroup, log_abs_finite]
@[simp] theorem log_iSup_abs_mem {ι : Type*} [Finite ι] (x : ι → K) :
    log (⨆ i, w.abs (x i)) ∈ w.valueGroup := by
  cases isEmpty_or_nonempty ι
  · simp
  obtain ⟨i, attained⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ w.abs (x i))
  simp [← attained]
theorem abs_finite_pow_localDegree (x : K) :
    (finite v).abs x ^ (finite v).localDegree = FinitePlace.mk v x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [(localDegree_pos _).ne']
  calc (finite v).abs x ^ (finite v).localDegree = exp (-(v.ord x * v.logNorm)) := by
        rw [abs_finite_eq_exp v hx, ← exp_nat_mul, ← localDegree_mul_valueGroupStep]
        ring_nf
    _ = FinitePlace.mk v x := ((FinitePlace.norm_embedding v x).trans (v.adicAbv_eq_exp _ hx)).symm
end Finite
theorem isIntegral_iff_abs_finite_le_one {x : K} :
    IsIntegral ℤ x ↔ ∀ v, (finite v).abs x ≤ 1 := by
  refine ⟨fun hx v ↦ abs_finite_le_one_of_isIntegral v hx, fun hx ↦ ?_⟩
  obtain ⟨a, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x
    fun v ↦ (abs_finite_le_one_iff v).mp (hx v)
  exact a.isIntegral_coe
@[simp] theorem abs_algebraMap (w : Place L) (x : K) :
    w.abs (algebraMap K L x) = (w.under K).abs x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  cases w with
  | infinite w => rfl
  | finite w =>
    rw [abs_finite_eq_exp w (by simpa), w.ord_algebraMap, under_finite, abs_finite_eq_exp _ hx,
      ← under_finite, valueGroupStep_under]
    push_cast
    ring_nf
end Place
end NumberField
end

-- 33-Lib.NumberField.Place.Average
section
open Module Function Real IsDedekindDomain
open scoped BigOperators
namespace NumberField
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
namespace Place
theorem finsum_eq {M : Type*} [AddCommMonoid M] {f : Place K → M} (hf : HasFiniteSupport f) :
    ∑ᶠ w, f w = ∑ v, f (infinite v) + ∑ᶠ v, f (finite v) := by
  have compl : (Set.range infinite)ᶜ = Set.range (finite (K := K)) := by ext (v | v) <;> simp
  rw [← finsum_mem_univ, ← Set.union_compl_self (Set.range infinite),
    finsum_mem_union' disjoint_compl_right (hf.inter_of_right _) (hf.inter_of_right _), compl,
    finsum_mem_range fun _ _ ↦ infinite.inj, finsum_mem_range fun _ _ ↦ finite.inj,
    finsum_eq_sum_of_fintype]
theorem hasFiniteSupport_iff_comp_finite {M : Type*} [Zero M] {f : Place K → M} :
    HasFiniteSupport f ↔ HasFiniteSupport fun v ↦ f (finite v) := by
  refine ⟨fun hf ↦ Set.Finite.preimage (fun _ _ _ _ ↦ finite.inj) hf, fun hf ↦ ?_⟩
  refine ((Set.finite_range infinite).union (hf.image finite)).subset ?_
  rintro (v | v) <;> simp
theorem hasFiniteSupport_log_abs (x : K) :
    HasFiniteSupport fun w : Place K ↦ log (w.abs x) := by
  simp only [hasFiniteSupport_iff_comp_finite, log_abs_finite]
  have u : HasFiniteSupport fun v : HeightOneSpectrum (𝓞 K) => (v.ord x : ℝ) :=
    (HeightOneSpectrum.hasFiniteSupport_ord _).intCast
  exact (u.fun_mul_left _).fun_neg
theorem _root_.Function.HasFiniteSupport.posLog {α : Type*} {f : α → ℝ}
    (hf : HasFiniteSupport fun w ↦ log (f w)) : HasFiniteSupport fun w ↦ log⁺ (f w) := by
  simp only [posLog_apply]
  fun_prop
theorem _root_.NumberField.hasFiniteSupport_log_abs_apply {ι : Type*} [Finite ι] (x : ι → K)
    (c : Place K → ι) : HasFiniteSupport fun w : Place K ↦ log (w.abs (x (c w))) :=
  (Set.finite_iUnion fun i ↦ hasFiniteSupport_log_abs (x i)).subset fun w hw ↦
    Set.mem_iUnion.2 ⟨c w, hw⟩
theorem hasFiniteSupport_log_iSup_abs {ι : Type*} [Finite ι] (x : ι → K) :
    HasFiniteSupport fun w : Place K ↦ log (⨆ i, w.abs (x i)) := by
  cases isEmpty_or_nonempty ι
  · simp [HasFiniteSupport]
  choose c attained using fun w : Place K ↦ exists_eq_ciSup_of_finite (f := fun i ↦ w.abs (x i))
  simpa only [attained] using hasFiniteSupport_log_abs_apply x c
theorem hasFiniteSupport_arch : HasFiniteSupport fun w : Place K ↦ (w.arch : ℝ) :=
  hasFiniteSupport_iff_comp_finite.2 (by simp [HasFiniteSupport])
variable (L) in
theorem hasFiniteSupport_comp_under {M : Type*} [Zero M] {f : Place K → M}
    (hf : HasFiniteSupport f) :
    HasFiniteSupport fun w : Place L ↦ f (w.under K) :=
  hasFiniteSupport_iff_comp_finite.2
    (finite_preimage_under L (hasFiniteSupport_iff_comp_finite.1 hf))
end Place
noncomputable def placeAverage (f : Place K → ℝ) : ℝ :=
  (∑ᶠ w, w.localDegree * f w) / finrank ℚ K
variable {f g : Place K → ℝ}
@[simp] theorem placeAverage_zero : placeAverage (fun _ : Place K ↦ 0) = 0 := by
  simp [placeAverage]
theorem placeAverage_add (hf : HasFiniteSupport f := by fun_prop)
    (hg : HasFiniteSupport g := by fun_prop) :
    placeAverage (fun w ↦ f w + g w) = placeAverage f + placeAverage g := by
  simp only [placeAverage, mul_add]
  rw [finsum_add_distrib (by fun_prop) (by fun_prop), add_div]
@[simp] theorem placeAverage_neg : placeAverage (fun w ↦ -f w) = -placeAverage f := by
  simp only [placeAverage, mul_neg, finsum_neg_distrib, neg_div]
theorem placeAverage_sub (hf : HasFiniteSupport f := by fun_prop)
    (hg : HasFiniteSupport g := by fun_prop) :
    placeAverage (fun w ↦ f w - g w) = placeAverage f - placeAverage g := by
  simpa [sub_eq_add_neg] using placeAverage_add hf hg.fun_neg
@[simp] theorem placeAverage_const_mul (c : ℝ) :
    placeAverage (fun w ↦ c * f w) = c * placeAverage f := by
  simp only [placeAverage, ← mul_div_assoc, mul_finsum, mul_left_comm]
theorem placeAverage_sum {ι : Type*} {s : Finset ι} {f : ι → Place K → ℝ}
    (hf : ∀ i ∈ s, HasFiniteSupport (f i) := by fun_prop) :
    placeAverage (fun w ↦ ∑ i ∈ s, f i w) = ∑ i ∈ s, placeAverage (f i) := by
  simp only [placeAverage, Finset.mul_sum]
  rw [finsum_sum_comm s _ fun i hi ↦ (hf i hi).fun_mul_right _, Finset.sum_div]
theorem placeAverage_mono (hfg : ∀ w, f w ≤ g w) (hf : HasFiniteSupport f := by fun_prop)
    (hg : HasFiniteSupport g := by fun_prop) : placeAverage f ≤ placeAverage g := by
  unfold placeAverage
  gcongr
  exact finsum_le_finsum (by fun_prop) (by fun_prop) fun w ↦ by grw [hfg]
theorem placeAverage_nonneg (hf : ∀ w, 0 ≤ f w) : 0 ≤ placeAverage f :=
  div_nonneg (finsum_nonneg fun w ↦ by positivity [hf w]) (by positivity)
theorem placeAverage_eq_sum {T : Finset (Place K)} (hT : ∀ w ∉ T, f w = 0) :
    placeAverage f = (∑ w ∈ T, w.localDegree * f w) / finrank ℚ K := by
  rw [placeAverage, finsum_eq_sum_of_support_subset]
  exact support_subset_iff'.mpr fun w hw ↦ by simp [hT w hw]
section Divisor
variable {b : HeightOneSpectrum (𝓞 K) → ℝ}
variable (b) in
noncomputable def Place.divisorSize : Place K → ℝ
  | infinite _ => 0
  | finite v => b v * (finite v).valueGroupStep
theorem Place.divisorSize_nonneg (hb : ∀ v, 0 ≤ b v) : ∀ w, 0 ≤ divisorSize b w
  | infinite _ => le_rfl
  | finite v => mul_nonneg (hb v) (valueGroupStep_nonneg _)
@[simp] theorem Place.divisorSize_mem (n : HeightOneSpectrum (𝓞 K) → ℤ) :
    ∀ w, divisorSize (n ·) w ∈ w.valueGroup
  | infinite _ => trivial
  | finite _ => ⟨_, zsmul_eq_mul ..⟩
theorem Place.hasFiniteSupport_divisorSize (hb : HasFiniteSupport b) :
    HasFiniteSupport (divisorSize b) :=
  hasFiniteSupport_iff_comp_finite.2 (hb.mul_left _)
@[simp] theorem placeAverage_divisorSize : placeAverage (Place.divisorSize b) = primeAverage b := by
  refine congrArg (· / _) ?_
  calc _ = ∑ᶠ w ∈ Set.range Place.finite, w.localDegree * w.divisorSize b :=
        finsum_congr fun w ↦ by cases w <;> simp [Place.divisorSize]
    _ = ∑ᶠ v, b v * v.logNorm := by
        rw [finsum_mem_range fun _ _ ↦ Place.finite.inj]
        simp only [Place.divisorSize, mul_left_comm _ (b _), Place.localDegree_mul_valueGroupStep]
end Divisor
theorem InfinitePlace.sum_comp_mk_eq_sum_mult_mul (g : InfinitePlace K → ℝ) :
    ∑ σ : K →+* ℂ, g (InfinitePlace.mk σ) = ∑ v : InfinitePlace K, v.mult * g v := by
  classical
  rw [← Finset.sum_fiberwise' Finset.univ InfinitePlace.mk]
  simp [InfinitePlace.card_filter_mk_eq]
theorem placeAverage_eq_embeddings_add_primeAverage {b : HeightOneSpectrum (𝓞 K) → ℝ}
    (hb : ∀ v, f (.finite v) = b v * (Place.finite v).valueGroupStep)
    (hf : HasFiniteSupport f := by fun_prop) :
    placeAverage f =
      (∑ σ : K →+* ℂ, f (.infinite (InfinitePlace.mk σ))) / finrank ℚ K + primeAverage b := by
  have infinite : ∑ v, (Place.infinite v).localDegree * f (.infinite v) =
      ∑ σ : K →+* ℂ, f (.infinite (.mk σ)) :=
    (InfinitePlace.sum_comp_mk_eq_sum_mult_mul fun v ↦ f (.infinite v)).symm
  have finite (v) : (Place.finite v).localDegree * f (.finite v) = b v * v.logNorm := by
    rw [hb, mul_left_comm, Place.localDegree_mul_valueGroupStep]
  rw [placeAverage, Place.finsum_eq (by fun_prop), infinite, finsum_congr finite, add_div,
    primeAverage]
@[simp] theorem placeAverage_arch : placeAverage (fun w : Place K ↦ (w.arch : ℝ)) = 1 := by
  rw [placeAverage_eq_embeddings_add_primeAverage (b := fun _ ↦ 0) (by simp) (Place.hasFiniteSupport_iff_comp_finite.mpr (by simp [Function.HasFiniteSupport]))]
  simp [Embeddings.card, finrank_pos.ne']
@[simp] theorem placeAverage_arch_mul (c : ℝ) :
    placeAverage (fun w : Place K ↦ w.arch * c) = c := by
  simp [mul_comm _ c, placeAverage_const_mul]
@[simp] theorem placeAverage_log_abs (x : K) :
    placeAverage (fun w : Place K ↦ log (w.abs x)) = 0 := by
  rw [placeAverage_eq_embeddings_add_primeAverage (b := fun v ↦ -v.ord x)
    (fun v ↦ by rw [Place.log_abs_finite, neg_mul]) (Place.hasFiniteSupport_log_abs _)]
  simp [sum_log_norm_embedding, primeAverage_ord, normalizedLogAbsNorm]
variable (L) in
theorem sum_embeddings_comp_div_finrank (F : (K →+* ℂ) → ℝ) :
    (∑ φ : L →+* ℂ, F (φ.comp (algebraMap K L))) / finrank ℚ L = (∑ ψ, F ψ) / finrank ℚ K := by
  classical
  have card (ψ : K →+* ℂ) :
      Fintype.card {φ : L →+* ℂ // φ.comp (algebraMap K L) = ψ} = finrank K L := by
    let := ψ.toAlgebra
    rw [← AlgHom.card K L ℂ]
    exact Fintype.card_congr
      { toFun φ := ⟨φ.1, RingHom.congr_fun φ.2⟩
        invFun φ := ⟨φ, φ.comp_algebraMap⟩ }
  rw [← Fintype.sum_fiberwise' (RingHom.comp · (algebraMap K L)), ← finrank_mul_finrank ℚ K L]
  simp [card, ← Finset.mul_sum, mul_comm (finrank ℚ K : ℝ), mul_div_mul_left, finrank_pos.ne']
variable (L) in
theorem placeAverage_under (hf : HasFiniteSupport f := by fun_prop) :
    placeAverage (fun w : Place L ↦ f (w.under K)) = placeAverage f := by
  let b (v : HeightOneSpectrum (𝓞 K)) := f (.finite v) / (Place.finite v).valueGroupStep
  have hb (v) : f (.finite v) = b v * (Place.finite v).valueGroupStep :=
    (div_mul_cancel₀ _ (Place.valueGroupStep_finite_pos v).ne').symm
  have finite : HasFiniteSupport b := (Place.hasFiniteSupport_iff_comp_finite.1 hf).fun_mul_left _
  rw [placeAverage_eq_embeddings_add_primeAverage hb,
    ← sum_embeddings_comp_div_finrank L, ← primeAverage_under L finite]
  refine placeAverage_eq_embeddings_add_primeAverage (fun w ↦ ?_)
    (Place.hasFiniteSupport_comp_under L hf)
  rw [Place.under_finite, hb, ← Place.under_finite, Place.valueGroupStep_under]
  ring
theorem placeAverage_indicator_valueGroupStep (S : Set (Place K)) :
    placeAverage (S.indicator Place.valueGroupStep) = truncatedCount {v | .finite v ∈ S} := by
  rw [truncatedCount_eq_primeAverage, ← placeAverage_divisorSize]
  congr with (_ | _) <;> simp [Set.indicator, Place.divisorSize, Place.valueGroupStep]
namespace FinitePlace
variable (v : FinitePlace K)
theorem apply_eq_abs_pow (x : K) :
    v x = (Place.finite v.maximalIdeal).abs x ^ (Place.finite v.maximalIdeal).localDegree := by
  rw [Place.abs_finite_pow_localDegree, mk_maximalIdeal]
theorem finrank_mul_placeAverage (hf : HasFiniteSupport f := by fun_prop) :
    finrank ℚ K * placeAverage f = ∑ v : InfinitePlace K, v.mult * f (.infinite v) +
      ∑ᶠ v : FinitePlace K,
        (Place.finite v.maximalIdeal).localDegree * f (.finite v.maximalIdeal) := by
  rw [placeAverage, mul_div_cancel₀ _ (mod_cast finrank_pos.ne'), Place.finsum_eq (by fun_prop),
    ← finsum_comp_equiv equivHeightOneSpectrum]
  rfl
end FinitePlace
end NumberField
end

-- 34-Lib.NumberField.Discriminant.Different
section
open Module Function Real IsDedekindDomain NumberField
variable {F K L : Type*} [Field F] [NumberField F] [Field K] [NumberField K] [Field L]
  [NumberField L] [Algebra K L]
variable (K L) in
noncomputable abbrev NumberField.inverseDifferent : Submodule (𝓞 L) L :=
  Submodule.traceDual (𝓞 K) K 1
namespace IsDedekindDomain.HeightOneSpectrum
variable (K) in
noncomputable def differentExponent (w : HeightOneSpectrum (𝓞 L)) : ℕ :=
  multiplicity w.asIdeal (differentIdeal (𝓞 K) (𝓞 L))
variable (K L) in
theorem hasFiniteSupport_differentExponent :
    HasFiniteSupport fun w : HeightOneSpectrum (𝓞 L) ↦ (w.differentExponent K : ℝ) :=
  (Ideal.finite_factors differentIdeal_ne_bot).subset fun _ ne ↦
    dvd_of_multiplicity_pos (Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp ne))
variable (w : HeightOneSpectrum (𝓞 L))
theorem count_differentIdeal :
    FractionalIdeal.count L w (differentIdeal (𝓞 K) (𝓞 L)) = w.differentExponent K := by
  rw [FractionalIdeal.count_coe L w differentIdeal_ne_bot,
    Ideal.count_associates_factors_eq differentIdeal_ne_bot w.isPrime w.ne_bot,
    w.count_normalizedFactors_eq_multiplicity differentIdeal_ne_bot, differentExponent]
theorem _root_.NumberField.mem_inverseDifferent_iff_valuation_le {x : L} :
    x ∈ inverseDifferent K L ↔
      ∀ v : HeightOneSpectrum (𝓞 L), v.valuation L x ≤ .exp (v.differentExponent K : ℤ) := by
  let 𝔇 : FractionalIdeal (nonZeroDivisors (𝓞 L)) L := differentIdeal (𝓞 K) (𝓞 L)
  calc _ ↔ x ∈ 𝔇⁻¹ := by
        rw [show 𝔇 = _ from coeIdeal_differentIdeal (𝓞 K) K L (𝓞 L), inv_inv,
          ← FractionalIdeal.mem_coe, FractionalIdeal.coe_dual_one]
    _ ↔ _ := by
        rw [𝔇⁻¹.mem_iff_forall_valuation_le (by simp [𝔇, differentIdeal_ne_bot])]
        simp [FractionalIdeal.count_inv, 𝔇, count_differentIdeal]
end IsDedekindDomain.HeightOneSpectrum
namespace NumberField
variable (K L) in
theorem log_rootDiscr_eq_add_primeAverage : log (rootDiscr L) = log (rootDiscr K) +
    primeAverage fun w : HeightOneSpectrum (𝓞 L) ↦ w.differentExponent K := by
  have discr_eq : |(discr L : ℝ)| =
      Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) * |(discr K : ℝ)| ^ finrank K L := by
    simpa [Nat.cast_natAbs] using congrArg (Nat.cast : ℕ → ℝ)
      (natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L))
  have degree_eq : primeAverage (fun w : HeightOneSpectrum (𝓞 L) ↦ w.differentExponent K) =
      log (Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L))) / finrank ℚ L := by
    simpa [HeightOneSpectrum.count_differentIdeal, FractionalIdeal.coeIdeal_absNorm] using
      primeAverage_count (K := L) (differentIdeal (𝓞 K) (𝓞 L))
  have : 0 < finrank K L := finrank_pos
  rw [log_rootDiscr, log_rootDiscr, degree_eq, discr_eq,
    log_mul (by simp [Ideal.absNorm_eq_zero_iff, differentIdeal_ne_bot]) (by simp [discr_ne_zero]),
    log_pow, ← finrank_mul_finrank ℚ K L]
  push_cast
  field
variable (K) in
theorem log_rootDiscr_eq_primeAverage :
    log (rootDiscr K) = primeAverage fun v : HeightOneSpectrum (𝓞 K) ↦ v.differentExponent ℚ := by
  rw [log_rootDiscr_eq_add_primeAverage ℚ K, log_rootDiscr_rat, zero_add]
noncomputable abbrev Place.differentSize : Place K → ℝ := divisorSize (·.differentExponent ℚ)
theorem placeAverage_differentSize :
    placeAverage (Place.differentSize (K := K)) = log (rootDiscr K) := by
  simp [log_rootDiscr_eq_primeAverage]
theorem mem_inverseDifferent {z : F} :
    z ∈ inverseDifferent ℚ F ↔ ∀ x : 𝓞 F, ∃ c : ℤ, Algebra.trace ℚ F (z * x) = c := by
  simp [Submodule.mem_traceDual, Submodule.mem_one, eq_comm,
    Rat.ringOfIntegersEquiv.symm.surjective.exists]
variable (F) in
theorem exists_mem_inverseDifferent_sum_mul_eq_ite (Ω : Type*) [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [DecidableEq (F →+* Ω)] :
    ∃ β : Free.ChooseBasisIndex ℤ (𝓞 F) → F, (∀ i, β i ∈ inverseDifferent ℚ F) ∧
      ∀ σ τ : F →+* Ω, ∑ i, σ (RingOfIntegers.basis F i) * τ (β i) = if σ = τ then 1 else 0 := by
  classical
  refine ⟨(integralBasis F).traceDual, fun i ↦ mem_inverseDifferent.2 fun x ↦ ?_, fun σ τ ↦ ?_⟩
  · exact ⟨(RingOfIntegers.basis F).repr x i, by
      simpa [mul_comm] using ((integralBasis F).traceDual.traceDual_repr_apply x i).symm⟩
  · simpa using (integralBasis F).sum_apply_mul_apply_traceDual σ τ
end NumberField
end


end

section
-- 35-Lib.WittJet.Weight
section
section Family
open SetLike
variable {K A B M : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A] [AddCommMonoid M]
  {𝒜 : M → Submodule K A}
instance SetLike.GradedMonoid.map [CommSemiring B] [Algebra K B] [GradedMonoid 𝒜]
    (f : A →ₐ[K] B) : GradedMonoid fun c ↦ (𝒜 c).map f.toLinearMap where
  one_mem := ⟨1, one_mem_graded 𝒜, map_one f⟩
  mul_mem := by
    rintro _ _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_mem_graded ha hb, map_mul f a b⟩
variable (𝒜) [GradedMonoid 𝒜]
theorem Submodule.graded_pow_le (c : M) (m : ℕ) : 𝒜 c ^ m ≤ 𝒜 (m • c) := by
  induction m with
  | zero => simpa using one_mem_graded 𝒜
  | succ m ih =>
    rw [succ_nsmul]
    exact mul_le.mpr fun _ hx _ hy => mul_mem_graded (ih hx) hy
noncomputable def SetLike.reesRing : Subalgebra K (AddMonoidAlgebra A M) where
  carrier := {f | ∀ c, f.coeff c ∈ 𝒜 c}
  add_mem' hf hg c := add_mem (hf c) (hg c)
  mul_mem' hf hg c := by
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    refine sum_mem fun a _ => sum_mem fun b _ => ite_mem.mpr ⟨?_, fun _ => zero_mem _⟩
    rintro rfl
    exact mul_mem_graded (hf a) (hg b)
  algebraMap_mem' a := (Finsupp.comap_lsingle_submodule 𝒜 0).ge (algebraMap_mem_graded 𝒜 a)
theorem SetLike.single_mem_reesRing {c : M} {a : A} : .single c a ∈ reesRing 𝒜 ↔ a ∈ 𝒜 c :=
  SetLike.ext_iff.1 (Finsupp.comap_lsingle_submodule 𝒜 c) a
end Family
namespace MvPolynomial
variable {σ M R : Type*} [CommSemiring R] [AddCommMonoid M] {w : σ → M} {c c' : M}
  {f g : MvPolynomial σ R}
section Filtration
variable (R) [PartialOrder M]
noncomputable def weightLE (w : σ → M) (c : M) : Submodule R (MvPolynomial σ R) :=
  restrictSupport R {a | Finsupp.weight w a ≤ c}
noncomputable def weightGE (w : σ → M) (c : M) : Submodule R (MvPolynomial σ R) :=
  restrictSupport R {a | c ≤ Finsupp.weight w a}
variable {R}
theorem mem_weightLE : f ∈ weightLE R w c ↔ ∀ a ∈ f.support, Finsupp.weight w a ≤ c :=
  mem_restrictSupport_iff R
theorem mem_weightGE : f ∈ weightGE R w c ↔ ∀ a ∈ f.support, c ≤ Finsupp.weight w a :=
  mem_restrictSupport_iff R
theorem mem_weightLE_one_iff_totalDegree_le {d : ℕ} :
    f ∈ weightLE R (1 : σ → ℕ) d ↔ f.totalDegree ≤ d := by
  simp [mem_weightLE, totalDegree, Finsupp.weight_apply]
theorem monomial_mem_weightLE (a : σ →₀ ℕ) (r : R) :
    monomial a r ∈ weightLE R w (Finsupp.weight w a) := by
  simp [weightLE]
theorem monomial_mem_weightGE (a : σ →₀ ℕ) (r : R) :
    monomial a r ∈ weightGE R w (Finsupp.weight w a) :=
  monomial_mem_weightLE (M := Mᵒᵈ) a r
theorem X_mem_weightLE (v : σ) : X v ∈ weightLE R w (w v) := by
  simp [X, weightLE, Finsupp.weight_single]
theorem X_mem_weightGE (v : σ) : X v ∈ weightGE R w (w v) :=
  X_mem_weightLE (M := Mᵒᵈ) v
theorem weightLE_mono : Monotone (weightLE R w) :=
  fun _ _ h => restrictSupport_mono R fun _ ha => ha.trans h
theorem exists_mem_weightLE [IsDirectedOrder M] (w : σ → M) (f : MvPolynomial σ R) :
    ∃ c, f ∈ weightLE R w c :=
  (f.support.finite_toSet.image (Finsupp.weight w)).bddAbove.imp fun _ hc ↦
    mem_weightLE.2 fun a ha ↦ hc ⟨a, ha, rfl⟩
variable [IsOrderedAddMonoid M]
theorem weightLE_le_weightLE_nsmul {w' : σ → ℕ} {d : ℕ} (hc : 0 ≤ c) (le : ∀ v, w v ≤ w' v • c) :
    weightLE R w' d ≤ weightLE R w (d • c) :=
  restrictSupport_mono R fun a ha ↦ calc
    a.weight w ≤ a.weight w' • c := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.sum_smul, smul_assoc]
      grw [le]
    _ ≤ d • c := nsmul_le_nsmul_left hc ha
instance gradedMonoid_weightLE (w : σ → M) : SetLike.GradedMonoid (weightLE R w) where
  one_mem := monomial_mem_weightLE 0 1
  mul_mem _ _ f g hf hg := by
    classical
    refine mem_weightLE.mpr fun a ha => ?_
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (support_mul f g ha)
    rw [map_add]
    exact add_le_add (mem_weightLE.mp hf x hx) (mem_weightLE.mp hg y hy)


instance gradedMonoid_weightGE (w : σ → M) : SetLike.GradedMonoid (weightGE R w) :=
  gradedMonoid_weightLE (M := Mᵒᵈ) w
end Filtration
section Substitution
variable {A τ : Type*} [CommSemiring A] [SetLike τ A] [AddSubmonoidClass τ A] (𝒜 : M → τ)
  [SetLike.GradedMonoid 𝒜] {φ : R →+* A} {x : σ → A}
theorem IsWeightedHomogeneous.eval₂_mem (hf : f.IsWeightedHomogeneous w c) (hφ : ∀ r, φ r ∈ 𝒜 0)
    (hx : ∀ v, x v ∈ 𝒜 (w v)) : eval₂ φ x f ∈ 𝒜 c := by
  rw [eval₂_eq]
  refine sum_mem fun a ha => ?_
  rw [← hf (mem_support_iff.mp ha), ← zero_add (Finsupp.weight w a), Finsupp.weight_apply]
  exact SetLike.mul_mem_graded (hφ _) (SetLike.prod_pow_mem_graded 𝒜 w x a fun v _ => hx v)
theorem eval₂_mem_of_mem_weightLE [PartialOrder M] (mono : Monotone fun c ↦ (𝒜 c : Set A))
    (hφ : ∀ r, φ r ∈ 𝒜 0) (hx : ∀ v, x v ∈ 𝒜 (w v)) (hf : f ∈ weightLE R w c) :
    eval₂ φ x f ∈ 𝒜 c := by
  rw [f.as_sum, eval₂_sum]
  exact sum_mem fun a ha => mono (mem_weightLE.mp hf a ha)
    ((isWeightedHomogeneous_monomial w a _ rfl).eval₂_mem 𝒜 hφ hx)
variable [Algebra R A] (ℬ : M → Submodule R A) [SetLike.GradedMonoid ℬ]
theorem IsWeightedHomogeneous.aeval_mem (hf : f.IsWeightedHomogeneous w c)
    (hx : ∀ v, x v ∈ ℬ (w v)) : aeval x f ∈ ℬ c :=
  hf.eval₂_mem ℬ (SetLike.algebraMap_mem_graded ℬ) hx
theorem aeval_mem_of_mem_weightLE [PartialOrder M] (mono : Monotone ℬ) (hx : ∀ v, x v ∈ ℬ (w v))
    (hf : f ∈ weightLE R w c) : aeval x f ∈ ℬ c :=
  eval₂_mem_of_mem_weightLE ℬ mono (SetLike.algebraMap_mem_graded ℬ) hx hf
end Substitution
theorem exists_ne_zero_forall_eq_zero_of_card_lt {σ K C : Type*} [Field K] {S : Set (σ →₀ ℕ)}
    (f : C → Module.Dual K (MvPolynomial σ K)) (fewer : ENat.card C < S.encard) :
    ∃ P ∈ restrictSupport K S, P ≠ 0 ∧ ∀ c, f c P = 0 := by
  have : Finite C := ENat.card_lt_top.1 fewer.lt_top
  let Φ := LinearMap.pi f ∘ₗ (restrictSupport K S).subtype
  obtain ⟨P, solves, ne_zero⟩ := Φ.ker.ne_bot_iff.1 fun injective ↦ fewer.not_ge <| by
    have independent := (basisRestrictSupport K S).linearIndependent.map' Φ injective
    simpa [rank_pi, ENat.card] using! Cardinal.toENat.monotone' independent.cardinal_lift_le_rank
  exact ⟨P, P.2, by simpa, congrFun solves⟩
end MvPolynomial
end

-- 36-Lib.Polynomial.Multivariate.TotalDegree
section
namespace MvPolynomial
section Semiring
variable {R σ τ : Type*} [CommSemiring R]
theorem totalDegree_map_le {S : Type*} [CommSemiring S] (φ : R →+* S) (p : MvPolynomial σ R) :
    (p.map φ).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset φ p)
end Semiring
variable {R σ ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι (MvPolynomial σ R)} {D : ℕ}
end MvPolynomial
end

-- 37-Lib.LinearAlgebra.Rank.Factorization
section
namespace Matrix
variable {R K m n r : Type*} [CommRing R] [Field K] [Fintype n] [Fintype r] {d : ℕ}
omit [Fintype n] in
theorem exists_eq_mul_iff_forall_col_mem {M : Matrix m r R} {N : Matrix m n R} :
    (∃ A : Matrix r n R, N = M * A) ↔ ∀ j, N.col j ∈ M.mulVecLin.range := by
  constructor
  · rintro ⟨A, rfl⟩ j
    exact ⟨A.col j, rfl⟩
  · intro mem
    choose v hv using mem
    exact ⟨(of v)ᵀ, ext fun i j ↦ (congrFun (hv j) i).symm⟩
theorem exists_mul_eq_of_range_mulVecLin_le {M : Matrix m r R} {N : Matrix m n R}
    (le : N.mulVecLin.range ≤ M.mulVecLin.range) :
    ∃ A : Matrix r n R, M * A = N := by
  classical
  simpa only [eq_comm] using exists_eq_mul_iff_forall_col_mem.2 fun j ↦
    le ⟨Pi.single j 1, N.mulVec_single_one j⟩
variable [Fintype m] [IsDomain R] [IsPrincipalIdealRing R]
theorem exists_mul_eq_of_rank_le {M : Matrix m n R} (hM : M.rank ≤ d) :
    ∃ (C : Matrix m (Fin d) R) (D : Matrix (Fin d) n R), C * D = M :=
  (exists_range_mulVecLin_eq_of_finrank_le (by simpa)).imp fun _ eq ↦
    exists_mul_eq_of_range_mulVecLin_le eq.ge
variable [DecidableEq r]
end Matrix
end

-- 38-Lib.LinearAlgebra.Determinant.Cramer
section
open Module Function
theorem Submodule.exists_apply_ne_zero_of_mem_span {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] {s : Set M} {x : M} (hx : x ∈ span R s)
    (f : M →ₗ[R] N) (ne_zero : f x ≠ 0) : ∃ y ∈ s, f y ≠ 0 := by
  contrapose! ne_zero
  exact (span_le (p := f.ker)).2 ne_zero hx
namespace Matrix
variable {m n R : Type*} [CommRing R]
theorem isSpannedBy_adjugate_col {K : Type*} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix m n K) {T : Set (n → K)} (rows : ∀ i, A i ∈ T) (units : ∀ i, Pi.single i 1 ∈ T) :
    A.mulVecLin.ker.IsSpannedBy
      fun v ↦ ∃ G : Matrix n n K, (∀ i, G i ∈ T) ∧ ∃ j, v = G.adjugate.col j := by
  intro x solves
  obtain ⟨s, among, spans, independent⟩ := exists_linearIndependent K (Set.range A.row)
  let e := Pi.basisFun K n
  obtain ⟨b, extended : s ⊆ Set.range b, mem : Set.range b ⊆ T⟩ :=
    e.exists_subset_range_subset independent (among.trans (Set.range_subset_iff.2 rows))
      (e.span_eq.ge.trans (Submodule.span_mono (by simpa [e, Set.range_subset_iff])))
  let G := of b
  have det_ne : G.det ≠ 0 := b.linearIndependent.det_ne_zero
  have solves_iff {v} : A *ᵥ v = 0 ↔ ∀ y ∈ s, y ⬝ᵥ v = 0 := funext_iff.trans <| by
    simpa [mem_perp_span] using! congr(v ∈ perp 1 $spans).symm.to_iff
  have expand := calc G.det • x
    _ = G.adjugate *ᵥ G *ᵥ x := by simp [adjugate_mul, smul_mulVec]
    _ = ∑ j, (b j ⬝ᵥ x) • G.adjugate.col j := by
      simpa only [op_smul_eq_smul] using! G.adjugate.mulVec_eq_sum _
  rw [← Submodule.smul_mem_iff _ det_ne, expand]
  refine sum_mem fun j _ ↦ ?_
  by_cases inside : b j ∈ s
  ·
    simp [solves_iff.1 solves _ inside]
  have solution : A *ᵥ G.adjugate.col j = 0 := solves_iff.2 fun y hy ↦ by
    obtain ⟨l, rfl⟩ := extended hy
    have other : l ≠ j := ne_of_apply_ne b (ne_of_mem_of_not_mem hy inside)
    simpa [other] using! congr($G.mul_adjugate l j)
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨solution, G, fun i ↦ mem ⟨i, rfl⟩, j, rfl⟩)
end Matrix
end

-- 39-Lib.Height.Absolute
section
open Module Function Real IsDedekindDomain IntermediateField Height
theorem Real.le_exp_posLog (t : ℝ) : t ≤ exp (log⁺ t) :=
  (le_exp_log t).trans (exp_le_exp.mpr (le_max_right _ _))
theorem AbsoluteValue.iSup_apply_pos {K ι : Type*} [Field K] [Finite ι] (w : AbsoluteValue K ℝ)
    {x : ι → K} (hx : x ≠ 0) : 0 < ⨆ i, w (x i) :=
  have ⟨i, hi⟩ := ne_iff.1 hx
  (w.pos hi).trans_le (Finite.le_ciSup_of_le i le_rfl)
theorem AbsoluteValue.log_iSup_elim_one {K ι : Type*} [Field K] [Finite ι] (w : AbsoluteValue K ℝ)
    (x : ι → K) : log (⨆ o : Option ι, w (o.elim 1 x)) = log⁺ (⨆ i, w (x i)) := by
  rw [posLog_eq_log_max_one (Real.iSup_nonneg fun _ ↦ w.nonneg _)]
  refine congrArg log (eq_of_forall_ge_iff fun c ↦ ?_)
  cases isEmpty_or_nonempty ι <;> simp [ciSup_le_iff, Option.forall, -ciSup_unique]
namespace NumberField
instance {K : Type*} [Field K] [CharZero K] (F : IntermediateField ℚ K) [FiniteDimensional ℚ F] :
    NumberField F where
noncomputable def absLogHeight {K ι : Type*} [Field K] [CharZero K]
    (x : ι → K) : ℝ :=
  sSup {h | ∃ (F : IntermediateField ℚ K) (_ : NumberField F), ∃ c ≠ (0 : K), ∃ y : ι → F,
    (x = fun i ↦ c * y i) ∧ h = logHeight y / finrank ℚ F}
noncomputable def affineAbsLogHeight {K ι : Type*} [Field K] [CharZero K] (x : ι → K) : ℝ :=
  absLogHeight fun o : Option ι ↦ o.elim 1 x
variable {ι κ : Type*} [Finite ι] [Finite κ]
section Relative
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
theorem logHeight_div_finrank_eq_placeAverage (x : ι → K) :
    logHeight x / finrank ℚ K = placeAverage fun w : Place K ↦ log (⨆ i, w.abs (x i)) := by
  rw [div_eq_iff_mul_eq (mod_cast finrank_pos.ne'), mul_comm, eq_comm]
  obtain rfl | ne := eq_or_ne x 0
  · simp
  have infinite (v : InfinitePlace K) : (⨆ i, v (x i)) ^ v.mult ≠ 0 :=
    (pow_pos (v.1.iSup_apply_pos ne) _).ne'
  have finite (v : FinitePlace K) : 0 < ⨆ i, v (x i) := v.1.iSup_apply_pos ne
  calc logHeight x = ∑ v : InfinitePlace K, log ((⨆ i, v (x i)) ^ v.mult) +
        ∑ᶠ v : FinitePlace K, log (⨆ i, v (x i)) := by
        rw [logHeight_eq_log_mulHeight, mulHeight_eq ne, ← log_finprod finite,
          ← log_prod fun v _ ↦ infinite v, log_mul (Finset.prod_ne_zero_iff.2 fun v _ ↦ infinite v)
            (finprod_ne_zero fun v ↦ (finite v).ne')]
    _ = _ := by
        have : Nonempty ι := (ne_iff.1 ne).nonempty
        rw [FinitePlace.finrank_mul_placeAverage (Place.hasFiniteSupport_log_iSup_abs x)]
        simp only [← log_pow, Real.iSup_pow fun _ ↦ apply_nonneg _ _, FinitePlace.apply_eq_abs_pow,
          Place.abs_infinite]
theorem logHeight_map_div_finrank (φ : K →+* L) (x : ι → K) :
    logHeight (fun i ↦ φ (x i)) / finrank ℚ L = logHeight x / finrank ℚ K := by
  let := φ.toAlgebra
  rw [logHeight_div_finrank_eq_placeAverage, logHeight_div_finrank_eq_placeAverage,
    ← placeAverage_under (K := K) L (Place.hasFiniteSupport_log_iSup_abs x)]
  simp only [← Place.abs_algebraMap, φ.algebraMap_toAlgebra]
theorem absLogHeight_mul_map_eq_div {Ω : Type*} [Field Ω] [CharZero Ω] (φ : K →+* Ω) (x : ι → K)
    {c : Ω} (hc : c ≠ 0) : absLogHeight (fun i ↦ c * φ (x i)) = logHeight x / finrank ℚ K := by
  let K' := φ.toRatAlgHom.fieldRange
  let e : K ≃ₐ[ℚ] K' := φ.toRatAlgHom.equivFieldRange
  have : FiniteDimensional ℚ K' := e.toLinearEquiv.finiteDimensional
  rw [absLogHeight, ← logHeight_map_div_finrank e.toRingHom]
  refine IsGreatest.csSup_eq ⟨⟨K', {}, c, hc, _, rfl, rfl⟩, ?_⟩
  rintro _ ⟨F, _, a, ha, y, eq, rfl⟩
  obtain rfl | ne := eq_or_ne y 0
  · simpa using by positivity
  obtain ⟨j, hj : y j ≠ 0⟩ := ne_iff.1 ne
  let E := F ⊔ K'
  let y' (i) : E := inclusion le_sup_left (y i)
  let x' (i) : E := inclusion le_sup_right (e (x i))
  have value (i) : (x' i : Ω) = a / c * y' i := by
    rw [div_mul_eq_mul_div, eq_div_iff hc, mul_comm]
    exact congrFun eq i
  have multiple : x' = (x' j / y' j) • y' := funext fun i ↦ Subtype.ext (by simp [value, y', hj])
  have factor_ne : x' j / y' j ≠ 0 := by simp [Subtype.ext_iff, value, y', ha, hc, hj]
  calc logHeight y / finrank ℚ F = logHeight y' / finrank ℚ E :=
        (logHeight_map_div_finrank (inclusion le_sup_left).toRingHom y).symm
    _ = logHeight x' / finrank ℚ E := by rw [multiple, logHeight_smul_eq_logHeight _ factor_ne]
    _ ≤ _ := (logHeight_map_div_finrank (inclusion le_sup_right).toRingHom _).le
theorem absLogHeight_eq_logHeight_div_finrank (x : ι → K) :
    absLogHeight x = logHeight x / finrank ℚ K := by
  simpa using absLogHeight_mul_map_eq_div (.id K) x one_ne_zero
theorem absLogHeight_eq_placeAverage (x : ι → K) :
    absLogHeight x = placeAverage fun w : Place K ↦ log (⨆ i, w.abs (x i)) :=
  (absLogHeight_eq_logHeight_div_finrank x).trans (logHeight_div_finrank_eq_placeAverage x)
end Relative
section CharZero
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
theorem absLogHeight_nonneg (x : ι → K) : 0 ≤ absLogHeight x := by
  rw [absLogHeight]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨F, _, c, -, y, -, rfl⟩
  positivity
omit [Finite ι] in
theorem absLogHeight_of_not_isIntegral {x : ι → K} (i j : ι) (hx : ¬IsIntegral ℚ (x i / x j)) :
    absLogHeight x = 0 := by
  rw [absLogHeight, ← Real.sSup_empty]
  refine congrArg _ (Set.eq_empty_of_forall_notMem ?_)
  rintro _ ⟨F, _, c, hc, y, rfl, -⟩
  exact hx (by simpa [mul_div_mul_left, hc] using (IsIntegral.of_finite ℚ (y i / y j)).map F.val)
theorem exists_numberField_map_eq_of_isIntegral {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i)) :
    ∃ (F : IntermediateField ℚ K) (_ : NumberField F) (y : ι → F), x = fun i ↦ (y i : K) :=
  have := finiteDimensional_adjoin (Set.forall_mem_range.mpr hx)
  ⟨adjoin ℚ (Set.range x), {}, fun i ↦ ⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩, rfl⟩
omit [Finite ι] in
theorem _root_.IntermediateField.exists_eq_mul_coe_of_div_mem {E : Type*} [Field E] [Algebra E K]
    (F : IntermediateField E K) {x : ι → K} (h : ∀ i j, x i / x j ∈ F) :
    ∃ c ≠ (0 : K), ∃ y : ι → F, x = fun i ↦ c * y i := by
  by_cases! zero : ∀ i, x i = 0
  · exact ⟨1, one_ne_zero, 0, by simp [funext_iff, zero]⟩
  · obtain ⟨i, hi⟩ := zero
    exact ⟨x i, hi, fun j ↦ ⟨x j / x i, h j i⟩, funext fun j ↦ (mul_div_cancel₀ _ hi).symm⟩
theorem exists_numberField_eq_mul_coe {x : ι → K} (hx : ∀ i j, IsIntegral ℚ (x i / x j)) :
    ∃ (F : IntermediateField ℚ K) (_ : NumberField F), ∃ c ≠ (0 : K), ∃ y : ι → F,
      x = fun i ↦ c * y i := by
  obtain ⟨F, _, r, eq⟩ := exists_numberField_map_eq_of_isIntegral fun p : ι × ι ↦ hx p.1 p.2
  exact ⟨F, ‹_›, F.exists_eq_mul_coe_of_div_mem fun i j ↦ (congrFun eq (i, j)).symm ▸ (r (i, j)).2⟩
theorem absLogHeight_mul_map_comp_pow (φ : K →+* L) {f : κ → ι} (hf : Surjective f) (x : ι → K)
    {c : L} (hc : c ≠ 0) {n : ℕ} (hn : 0 < n) :
    absLogHeight (fun j ↦ c * φ (x (f j) ^ n)) = n * absLogHeight x := by
  obtain ⟨g, section_eq⟩ := hf.hasRightInverse
  by_cases! hx : ∀ i j, IsIntegral ℚ (x i / x j)
  ·
    obtain ⟨F, _, a, ha, x, rfl⟩ := exists_numberField_eq_mul_coe hx
    have same : logHeight (x ∘ f) = logHeight x := le_antisymm (logHeight_comp_le f x) <| by
      simpa [comp_assoc, section_eq.comp_eq_id] using logHeight_comp_le g (x ∘ f)
    simp only [mul_pow, map_mul, ← mul_assoc]
    calc _ = logHeight ((x ∘ f) ^ n) / finrank ℚ F :=
          absLogHeight_mul_map_eq_div (φ.comp (algebraMap F K)) ((x ∘ f) ^ n) (by simp [hc, ha])
      _ = n * (logHeight x / finrank ℚ F) := by rw [logHeight_pow, same, mul_div_assoc]
      _ = _ := congrArg _ (absLogHeight_mul_map_eq_div (algebraMap F K) x ha).symm
  ·
    obtain ⟨i, j, hij⟩ := hx
    rw [absLogHeight_of_not_isIntegral i j hij, mul_zero,
      absLogHeight_of_not_isIntegral (g i) (g j)]
    simpa [mul_div_mul_left, hc, section_eq _, ← div_pow, IsIntegral.pow_iff hn] using
      mt (isIntegral_algHom_iff φ.toRatAlgHom φ.injective).1 hij
@[simp] theorem absLogHeight_map {Φ : Type*} [FunLike Φ K L] [RingHomClass Φ K L] (φ : Φ)
    (x : ι → K) : absLogHeight (fun i ↦ φ (x i)) = absLogHeight x := by
  simpa using absLogHeight_mul_map_comp_pow (φ : K →+* L) surjective_id x one_ne_zero one_pos
theorem absLogHeight_comp_of_surjective {f : κ → ι} (hf : Surjective f) (x : ι → K) :
    absLogHeight (fun j ↦ x (f j)) = absLogHeight x := by
  simpa using absLogHeight_mul_map_comp_pow (.id K) hf x one_ne_zero one_pos
theorem absLogHeight_const_mul (x : ι → K) {c : K} (hc : c ≠ 0) :
    absLogHeight (fun i ↦ c * x i) = absLogHeight x := by
  simpa using absLogHeight_mul_map_comp_pow (.id K) surjective_id x hc one_pos
theorem absLogHeight_eq_affineAbsLogHeight_div {x : ι → K} {j : ι} (hj : x j ≠ 0) :
    absLogHeight x = affineAbsLogHeight fun i ↦ x i / x j := by
  have onto : Surjective fun o : Option ι ↦ o.getD j := fun i ↦ ⟨some i, rfl⟩
  rw [← absLogHeight_const_mul x (inv_ne_zero hj), ← absLogHeight_comp_of_surjective onto,
    affineAbsLogHeight]
  congr with (_ | i) <;> simp [hj, div_eq_inv_mul]
theorem absLogHeight₁_eq_absLogHeight (x : K) : absLogHeight₁ x = absLogHeight ![x, 1] := by
  by_cases hx : IsIntegral ℚ x
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
    have eq : ![x, 1] = fun i ↦ algebraMap ℚ⟮x⟯ K (![AdjoinSimple.gen ℚ x, 1] i) := by
      ext i
      fin_cases i <;> rfl
    rw [eq, absLogHeight_map, absLogHeight_eq_logHeight_div_finrank, ← logHeight₁_eq_logHeight,
      logHeight₁_eq_log_mulHeight₁, absLogHeight₁, absMulHeight₁, dif_pos hx,
      log_rpow (mulHeight₁_pos _), inv_mul_eq_div]
  · rw [absLogHeight_of_not_isIntegral 0 1 (by simpa)]
    simp [absLogHeight₁, absMulHeight₁, hx]
theorem absLogHeight₁_eq_affineAbsLogHeight (x : K) :
    absLogHeight₁ x = affineAbsLogHeight fun _ : Fin 1 ↦ x := by
  rw [absLogHeight₁_eq_absLogHeight, affineAbsLogHeight,
    ← absLogHeight_comp_of_surjective finSuccEquivLast.surjective]
  congr with i
  fin_cases i <;> rfl
@[simp] theorem affineAbsLogHeight_map {Φ : Type*} [FunLike Φ K L] [RingHomClass Φ K L] (φ : Φ)
    (x : ι → K) : affineAbsLogHeight (fun i ↦ φ (x i)) = affineAbsLogHeight x := by
  rw [affineAbsLogHeight, affineAbsLogHeight, ← absLogHeight_map φ]
  congr 1
  ext (_ | i) <;> simp
@[simp] theorem absLogHeight₁_map {Φ : Type*} [FunLike Φ K L] [RingHomClass Φ K L] (φ : Φ)
    (x : K) : absLogHeight₁ (φ x) = absLogHeight₁ x := by
  simp only [absLogHeight₁_eq_affineAbsLogHeight, affineAbsLogHeight_map φ fun _ ↦ x]
section Coe
variable {E Ω : Type*} [Field E] [Field Ω] [CharZero Ω] [Algebra E Ω] (F : IntermediateField E Ω)
@[simp] theorem absLogHeight_coe (x : ι → F) : absLogHeight (fun i ↦ (x i : Ω)) = absLogHeight x :=
  absLogHeight_map F.val x
@[simp] theorem affineAbsLogHeight_coe (x : ι → F) :
    affineAbsLogHeight (fun i ↦ (x i : Ω)) = affineAbsLogHeight x :=
  affineAbsLogHeight_map F.val x
@[simp] theorem absLogHeight₁_coe (x : F) : absLogHeight₁ (x : Ω) = absLogHeight₁ x :=
  absLogHeight₁_map F.val x
end Coe
theorem affineAbsLogHeight_nonneg (x : ι → K) : 0 ≤ affineAbsLogHeight x := absLogHeight_nonneg _
theorem absLogHeight₁_nonneg (x : K) : 0 ≤ absLogHeight₁ x :=
  (absLogHeight_nonneg _).trans_eq (absLogHeight₁_eq_absLogHeight x).symm
theorem sum_absLogHeight₁_nonneg {ι : Type*} [Fintype ι] (x : ι → K) :
    0 ≤ ∑ i, absLogHeight₁ (x i) :=
  Finset.sum_nonneg fun _ _ ↦ absLogHeight₁_nonneg _
theorem absLogHeight₁_eq_logHeight₁_div_finrank {F : Type*} [Field F] [NumberField F] (x : F) :
    absLogHeight₁ x = logHeight₁ x / finrank ℚ F := by
  rw [absLogHeight₁_eq_absLogHeight, absLogHeight_eq_logHeight_div_finrank, logHeight₁_eq_logHeight]
theorem affineAbsLogHeight_eq_absLogHeight_cons {n : ℕ} (x : Fin n → K) :
    affineAbsLogHeight x = absLogHeight (Fin.cons 1 x : Fin (n + 1) → K) := by
  rw [affineAbsLogHeight, ← absLogHeight_comp_of_surjective (finSuccEquiv n).surjective]
  congr with i
  cases i using Fin.cases <;> simp
@[simp] theorem absLogHeight_zero : absLogHeight (0 : ι → K) = 0 := by
  simpa [absLogHeight_eq_logHeight_div_finrank,
    ← Pi.zero_def] using absLogHeight_map (algebraMap ℚ K) (0 : ι → ℚ)
@[simp] theorem absLogHeight_one : absLogHeight (fun _ : ι ↦ (1 : K)) = 0 := by
  simpa [absLogHeight_eq_logHeight_div_finrank] using absLogHeight_map (algebraMap ℚ K) (1 : ι → ℚ)
theorem absLogHeight_pow (x : ι → K) (n : ℕ) :
    absLogHeight (fun i ↦ x i ^ n) = n * absLogHeight x := by
  obtain rfl | hn := n.eq_zero_or_pos
  · simp
  · simpa using absLogHeight_mul_map_comp_pow (.id K) surjective_id x one_ne_zero hn
@[simp] theorem absLogHeight₁_inv (x : K) : absLogHeight₁ x⁻¹ = absLogHeight₁ x := by
  obtain rfl | hx := eq_or_ne x 0
  · rw [inv_zero]
  simp only [absLogHeight₁_eq_absLogHeight]
  rw [← absLogHeight_const_mul _ hx, ← absLogHeight_comp_of_surjective Fin.rev_surjective]
  congr with i
  fin_cases i <;> simp [hx]
theorem absLogHeight₁_ratCast (q : ℚ) : absLogHeight₁ (q : K) = log (max q.num.natAbs q.den) := by
  rw [← eq_ratCast (algebraMap ℚ K), absLogHeight₁_map, absLogHeight₁_eq_logHeight₁_div_finrank,
    Rat.logHeight₁_eq_log_max]
  simp
@[simp] theorem absLogHeight₁_natCast (n : ℕ) : absLogHeight₁ (n : K) = log n := by
  rw [← Rat.cast_natCast, absLogHeight₁_ratCast, ← log_of_nat_eq_posLog,
    posLog_eq_log_max_one n.cast_nonneg]
  simp [max_comm]
@[simp] theorem absLogHeight₁_zero : absLogHeight₁ (0 : K) = 0 := by
  simpa using absLogHeight₁_natCast (K := K) 0
end CharZero
section NumberField
variable {K : Type*} [Field K] [NumberField K]
theorem affineAbsLogHeight_eq_placeAverage (x : ι → K) :
    affineAbsLogHeight x = placeAverage fun w : Place K ↦ log⁺ (⨆ i, w.abs (x i)) := by
  simp only [affineAbsLogHeight, absLogHeight_eq_placeAverage, AbsoluteValue.log_iSup_elim_one]
theorem Place.abs_le_exp_log_iSup (w : Place K) (x : ι → K) (i : ι) :
    w.abs (x i) ≤ exp (log (⨆ i, w.abs (x i))) :=
  (Finite.le_ciSup (fun i ↦ w.abs (x i)) i).trans (le_exp_log _)
theorem Place.abs_le_exp_posLog_iSup (w : Place K) (x : ι → K) (i : ι) :
    w.abs (x i) ≤ exp (log⁺ (⨆ i, w.abs (x i))) :=
  (Finite.le_ciSup (fun i ↦ w.abs (x i)) i).trans (le_exp_posLog _)
theorem absLogHeight_le_placeAverage {x : ι → K} (hx : x ≠ 0) {f : Place K → ℝ}
    (hf : ∀ w i, w.abs (x i) ≤ exp (f w)) (hf_fin : HasFiniteSupport f := by fun_prop) :
    absLogHeight x ≤ placeAverage f := by
  rw [absLogHeight_eq_placeAverage]
  refine placeAverage_mono (fun w ↦ ?_) (Place.hasFiniteSupport_log_iSup_abs x) hf_fin
  rw [log_le_iff_le_exp (w.abs.iSup_apply_pos hx)]
  exact Real.iSup_le (hf w) (exp_nonneg _)
theorem affineAbsLogHeight_le_placeAverage {x : ι → K} {f : Place K → ℝ} (hf₀ : ∀ w, 0 ≤ f w)
    (hf : ∀ w i, w.abs (x i) ≤ exp (f w)) (hf_fin : HasFiniteSupport f := by fun_prop) :
    affineAbsLogHeight x ≤ placeAverage f :=
  absLogHeight_le_placeAverage (ne_iff.mpr ⟨none, one_ne_zero⟩) (by simp [Option.forall, *])
theorem absLogHeight₁_le_placeAverage {x : K} {f : Place K → ℝ} (hf₀ : ∀ w, 0 ≤ f w)
    (hf : ∀ w, w.abs x ≤ exp (f w)) (hf_fin : HasFiniteSupport f := by fun_prop) :
    absLogHeight₁ x ≤ placeAverage f := by
  rw [absLogHeight₁_eq_affineAbsLogHeight]
  exact affineAbsLogHeight_le_placeAverage hf₀ fun w _ ↦ hf w
end NumberField
section Algebraic
variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
theorem exists_numberField_map_eq₂ (x : ι → K) (y : κ → K) :
    ∃ (F : IntermediateField ℚ K) (_ : NumberField F) (x' : ι → F) (y' : κ → F),
      (x = fun i ↦ (x' i : K)) ∧ y = fun j ↦ (y' j : K) := by
  obtain ⟨F, hF, z, hz⟩ := exists_numberField_map_eq_of_isIntegral fun i ↦
    Algebra.IsIntegral.isIntegral (Sum.elim x y i)
  exact ⟨F, hF, z ∘ Sum.inl, z ∘ Sum.inr, congr($hz ∘ Sum.inl), congr($hz ∘ Sum.inr)⟩
end Algebraic
end NumberField
end

-- 40-Lib.Height.Combination
section
open Module Function Real Height Matrix
namespace NumberField
variable {K ι κ α : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [Finite ι] [Finite κ]
theorem absLogHeight_le_of_range_subset {x : ι → K} {y : κ → K}
    (hxy : ∀ i, x i = 0 ∨ ∃ j, x i = y j) : absLogHeight x ≤ absLogHeight y := by
  obtain ⟨F, _, x, y, rfl, rfl⟩ := exists_numberField_map_eq₂ x y
  have subset : Set.range x ⊆ Set.range (Sum.elim y (0 : Unit → F)) :=
    Set.range_subset_iff.2 fun i ↦ by simpa [eq_comm, or_comm] using hxy i
  obtain ⟨f, rfl⟩ := Set.range_subset_range_iff_exists_comp.1 subset
  simp only [absLogHeight_coe, absLogHeight_eq_logHeight_div_finrank]
  grw [logHeight_comp_le, logHeight_sumElim_zero_eq]
theorem absLogHeight_eq_zero_of_eq_zero_or_one {x : ι → K} (hx : ∀ i, x i = 0 ∨ x i = 1) :
    absLogHeight x = 0 :=
  (absLogHeight_nonneg x).antisymm' <|
    (absLogHeight_le_of_range_subset (by simpa)).trans_eq (absLogHeight_one (ι := Unit))
theorem absLogHeight_comp_le (f : κ → ι) (x : ι → K) :
    absLogHeight (fun j ↦ x (f j)) ≤ absLogHeight x :=
  absLogHeight_le_of_range_subset fun j ↦ .inr ⟨f j, rfl⟩
theorem absLogHeight_le_affineAbsLogHeight (x : ι → K) : absLogHeight x ≤ affineAbsLogHeight x :=
  absLogHeight_comp_le some fun o : Option ι ↦ o.elim 1 x
theorem affineAbsLogHeight_comp_le (f : κ → ι) (x : ι → K) :
    affineAbsLogHeight (fun j ↦ x (f j)) ≤ affineAbsLogHeight x :=
  absLogHeight_le_of_range_subset (by simp [Option.forall, Option.exists])
theorem absLogHeight₁_le_affineAbsLogHeight (x : ι → K) (i : ι) :
    absLogHeight₁ (x i) ≤ affineAbsLogHeight x := by
  rw [absLogHeight₁_eq_affineAbsLogHeight]
  exact affineAbsLogHeight_comp_le _ x
theorem affineAbsLogHeight_div_le_absLogHeight (x : ι → K) (f : κ → ι) (j : ι) :
    affineAbsLogHeight (fun k ↦ x (f k) / x j) ≤ absLogHeight x := by
  obtain hj | hj := eq_or_ne (x j) 0
  ·
    grw [← absLogHeight_nonneg]
    exact (absLogHeight_eq_zero_of_eq_zero_or_one (by simp [Option.forall, hj])).le
  · rw [absLogHeight_eq_affineAbsLogHeight_div hj]
    exact affineAbsLogHeight_comp_le f fun i ↦ x i / x j
theorem absLogHeight₁_div_le_absLogHeight (x : ι → K) (i j : ι) :
    absLogHeight₁ (x i / x j) ≤ absLogHeight x :=
  (absLogHeight₁_eq_affineAbsLogHeight _).trans_le
    (affineAbsLogHeight_div_le_absLogHeight x (fun _ ↦ i) j)
theorem absLogHeight_mul_le (x y : ι → K) :
    absLogHeight (fun i ↦ x i * y i) ≤ absLogHeight x + absLogHeight y := by
  obtain ⟨F, _, x, y, rfl, rfl⟩ := exists_numberField_map_eq₂ x y
  simp only [← IntermediateField.coe_mul, absLogHeight_coe, absLogHeight_eq_logHeight_div_finrank,
    ← add_div]
  gcongr
  exact logHeight_mul_le x y
theorem absLogHeight₁_mul_le (x y : K) :
    absLogHeight₁ (x * y) ≤ absLogHeight₁ x + absLogHeight₁ y := by
  simp only [absLogHeight₁_eq_absLogHeight]
  convert absLogHeight_mul_le ![x, 1] ![y, 1] with i
  fin_cases i <;> simp
theorem absLogHeight₁_div_le (x y : K) :
    absLogHeight₁ (x / y) ≤ absLogHeight₁ x + absLogHeight₁ y := by
  simpa [div_eq_mul_inv] using absLogHeight₁_mul_le x y⁻¹
theorem absLogHeight_prod_le_sum (s : Finset α) (x : α → ι → K) :
    absLogHeight (fun i ↦ ∏ a ∈ s, x a i) ≤ ∑ a ∈ s, absLogHeight (x a) := by
  rw [← Finset.prod_fn]
  exact Finset.apply_prod_le_sum_apply s absLogHeight absLogHeight_one.le absLogHeight_mul_le
theorem absLogHeight_prod_comp_le [Fintype α] (x : ι → K) (f : α → κ → ι) :
    absLogHeight (fun j ↦ ∏ a, x (f a j)) ≤ Fintype.card α * absLogHeight x := by
  grw [absLogHeight_prod_le_sum, absLogHeight_comp_le]
  simp
theorem absLogHeight_powers_le (x : K) {n : ι → ℕ} {D : ℕ} (hn : ∀ i, n i ≤ D) :
    absLogHeight (fun i ↦ x ^ n i) ≤ D * absLogHeight₁ x := by
  simpa [absLogHeight₁_eq_absLogHeight, apply_ite ![x, 1], Finset.prod_ite,
    Fin.card_filter_val_lt, hn] using
    absLogHeight_prod_comp_le ![x, 1] fun (k : Fin D) i ↦ if k < n i then 0 else 1
theorem absLogHeight_prod_pow_le [Fintype α] (x : α → K) {n : ι → α → ℕ} {d : α → ℕ}
    (hn : ∀ i a, n i a ≤ d a) :
    absLogHeight (fun i ↦ ∏ a, x a ^ n i a) ≤ ∑ a, d a * absLogHeight₁ (x a) := by
  grw [absLogHeight_prod_le_sum]
  gcongr with a
  exact absLogHeight_powers_le (x a) (hn · a)
theorem absLogHeight_prod_finset_le [Fintype α] (x : α → K) (t : ι → Finset α) :
    absLogHeight (fun i ↦ ∏ a ∈ t i, x a) ≤ ∑ a, absLogHeight₁ (x a) := by
  classical
  simpa using absLogHeight_prod_pow_le x (d := 1) (n := fun i a ↦ if a ∈ t i then 1 else 0)
    fun _ _ ↦ by split_ifs <;> simp
section CharZero
omit [Algebra.IsAlgebraic ℚ K] [Finite ι]
variable [Fintype ι]
theorem affineAbsLogHeight_le_sum (x : ι → K) :
    affineAbsLogHeight x ≤ ∑ i, absLogHeight₁ (x i) := by
  by_cases! hx : ∀ i, IsIntegral ℚ (x i)
  ·
    obtain ⟨F, _, x, rfl⟩ := exists_numberField_map_eq_of_isIntegral hx
    have product (o : Option ι) : o.elim 1 x = ∏ i ∈ o.toFinset, x i := by
      cases o <;> simp
    rw [affineAbsLogHeight_coe]
    simpa [affineAbsLogHeight, product] using absLogHeight_prod_finset_le x Option.toFinset
  ·
    obtain ⟨i, hi⟩ := hx
    exact (absLogHeight_of_not_isIntegral (some i) none (by simpa)).trans_le
      (sum_absLogHeight₁_nonneg x)
theorem affineAbsLogHeight_le_mul {x : ι → K} {n : ℕ} {B : ℝ} (card_le : Fintype.card ι ≤ n)
    (le : ∀ i, absLogHeight₁ (x i) ≤ B) (hB : 0 ≤ B := by positivity) :
    affineAbsLogHeight x ≤ n * B := by
  grw [affineAbsLogHeight_le_sum, le, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_le]
end CharZero
theorem absLogHeight_mulVec_le [Fintype α] (A : Matrix κ α K) (x : α → K) :
    absLogHeight (A.mulVec x) ≤
      log (Fintype.card α) + absLogHeight (fun p : κ × α ↦ A p.1 p.2) + absLogHeight x := by
  obtain ⟨F, _, B, x, eq, rfl⟩ := exists_numberField_map_eq₂ (fun p : κ × α ↦ A p.1 p.2) x
  have image : A *ᵥ (fun a ↦ (x a : K)) = fun j ↦ (↑(∑ a, B (j, a) * x a) : K) := by
    simp [funext_iff, mulVec, dotProduct, ← congrFun eq]
  simp only [image, eq, absLogHeight_coe, absLogHeight_eq_logHeight_div_finrank]
  grw [logHeight_linearMap_apply_le, totalWeight_eq_finrank]
  simp [add_div, finrank_pos.ne']
end NumberField
end

-- 41-Lib.Height.Linear
section
open Real NumberField
theorem Real.log_factorial_le_sq (n : ℕ) : log n.factorial ≤ n ^ 2 :=
  calc log n.factorial ≤ log ((n : ℝ) ^ n) :=
        log_le_log (by positivity) (mod_cast n.factorial_le_pow)
    _ = n * log n := log_pow n n
    _ ≤ n ^ 2 := by grw [log_le_self n.cast_nonneg, sq]
namespace Matrix
variable {K σ m n : Type*} [Field K] [NumberField K] [Finite σ] {H : ℝ}
theorem absLogHeight_det_le [Fintype m] [DecidableEq m] {M : σ → Matrix m m K}
    (row_le : ∀ i, absLogHeight (fun (s, j) ↦ M s i j) ≤ H) :
    absLogHeight (fun s ↦ (M s).det) ≤ Fintype.card m * (H + log (Fintype.card m)) := by
  let x (i) : σ × m → K := fun (s, j) ↦ M s i j
  let a (w : Place K) (i) := log (⨆ k, w.abs (x i k))
  have det_le (w : Place K) (s) :
      w.abs (M s).det ≤ exp (∑ i, a w i + w.arch * log (Fintype.card m).factorial) := by
    have entry_le (i j) : w.abs (M s i j) ≤ exp (a w i + 0) := by
      simpa using w.abs_le_exp_log_iSup (x i) (s, j)
    simpa using w.abs.det_le_exp entry_le
  calc _ ≤ ∑ i, absLogHeight (x i) + log (Fintype.card m).factorial := by
        obtain zero | ne := eq_or_ne (fun s ↦ (M s).det) 0
        · rw [zero, absLogHeight_zero]
          exact add_nonneg (Finset.sum_nonneg fun i _ => absLogHeight_nonneg (x i)) (log_natCast_nonneg _)
        · have af (i) : Function.HasFiniteSupport (fun w => a w i) := Place.hasFiniteSupport_log_iSup_abs (x i)
          have fac := Place.hasFiniteSupport_arch (K := K)
          grw [absLogHeight_le_placeAverage ne det_le, placeAverage_add, placeAverage_sum,
            placeAverage_arch_mul]
          simp only [a, absLogHeight_eq_placeAverage, le_rfl]
    _ ≤ _ := by
        grw [row_le, Nat.factorial_le_pow]
        simp [mul_add]
theorem absLogHeight_adjugate_le [Fintype m] [DecidableEq m] {G : Matrix m m K}
    (hG : ∀ i, absLogHeight (G i) ≤ H) (j : m) :
    absLogHeight (G.adjugate.col j) ≤ Fintype.card m * (H + log (Fintype.card m)) := by
  rw [show G.adjugate.col j = fun l ↦ (G.updateRow j (Pi.single l 1)).det from
    funext (adjugate_apply G · j)]
  refine absLogHeight_det_le fun i ↦ le_trans ?_ (hG i)
  obtain rfl | ne := eq_or_ne i j
  · grw [← absLogHeight_nonneg (G i)]
    exact (absLogHeight_eq_zero_of_eq_zero_or_one (by simp [Pi.single_apply, em'])).le
  · exact absLogHeight_le_of_range_subset (by simp [ne])
theorem exists_ne_zero_mulVec_eq_zero_absLogHeight_le [Fintype n] {A : Matrix m n K}
    (hH : 0 ≤ H) (hA : ∀ i, absLogHeight (A i) ≤ H) {y} (y_ne : y ≠ 0) (hy : A *ᵥ y = 0) :
    ∃ x ≠ 0, A *ᵥ x = 0 ∧ absLogHeight x ≤ Fintype.card n * (H + log (Fintype.card n)) := by
  classical
  have units (i) : absLogHeight (Pi.single i (1 : K) : n → K) ≤ H :=
    (absLogHeight_eq_zero_of_eq_zero_or_one (by grind)).trans_le hH
  have spanned : A.mulVecLin.ker.IsSpannedBy fun v ↦
      ∃ G : Matrix n n K, (∀ i, absLogHeight (G i) ≤ H) ∧ ∃ j, v = G.adjugate.col j :=
    A.isSpannedBy_adjugate_col (T := {x | absLogHeight x ≤ H}) hA units
  obtain ⟨_, ⟨solves, G, row_le, j, rfl⟩, ne⟩ :=
    Submodule.exists_apply_ne_zero_of_mem_span (spanned hy) .id y_ne
  exact ⟨_, ne, solves, absLogHeight_adjugate_le row_le j⟩
end Matrix
end

-- 42-Lib.Growth.Logarithm
section
theorem Real.exp_le_two_pow {x : ℝ} {n : ℕ} (le : 2 * x ≤ n) : exp x ≤ 2 ^ n :=
  have half_le : 1 / 2 ≤ log 2 := by linarith [log_two_gt_d9]
  calc exp x ≤ exp (n * (1 / 2)) := exp_le_exp.2 (by linarith)
    _ ≤ exp (n * log 2) := by grw [half_le]
    _ = 2 ^ n := by rw [exp_nat_mul, exp_log two_pos]
theorem Real.pow_le_exp_mul {c : ℝ} (hc : 0 ≤ c) (m : ℕ) : c ^ m ≤ exp (m * c) :=
  (pow_le_pow_left₀ hc (by linarith [add_one_le_exp c]) m).trans_eq (exp_nat_mul ..).symm
theorem Real.log_natCast_le_log_natCast {a b : ℕ} (le : a ≤ b) : log a ≤ log b := by
  obtain rfl | pos := a.eq_zero_or_pos
  · simpa using log_natCast_nonneg b
  · gcongr
theorem Real.mul_log_le_div_add {x c a : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (ha : 0 < a) :
    c * log x ≤ x / a + a * c ^ 2 :=
  calc c * log x = 2 * c * log √x := by linear_combination -2 * c * log_sqrt hx
    _ ≤ 2 * c * √x := by grw [log_le_self (sqrt_nonneg x)]
    _ ≤ a * c ^ 2 + a⁻¹ * √x ^ 2 := two_mul_le_add_mul_sq ha
    _ = x / a + a * c ^ 2 := by rw [sq_sqrt hx, inv_mul_eq_div, add_comm]
end

-- 43-Lib.Polynomial.Homogeneous.Basic
section
section WeightedSMul
variable {σ M : Type*} [CommMonoid M] {w : σ → ℕ} {x : σ → M}
def weightedSMul (w : σ → ℕ) (t : M) (x : σ → M) (i : σ) : M := t ^ w i * x i
@[simp] theorem weightedSMul_weight_one (t : M) : weightedSMul 1 t x = t • x :=
  funext fun _ ↦ by simp [weightedSMul]
end WeightedSMul
namespace MvPolynomial
variable {σ τ ι R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [Fintype ι]
  {w : σ → ℕ} {d : ℕ} {P : MvPolynomial σ R}
theorem IsWeightedHomogeneous.aeval_weightedSMul (hP : P.IsWeightedHomogeneous w d) (t : A)
    (y : σ → A) : aeval (weightedSMul w t y) P = t ^ d * aeval y P := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [← hP (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_pow,
    weightedSMul, ← pow_mul', Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring
theorem IsHomogeneous.aeval_smul_eq_pow_mul (hP : P.IsHomogeneous d) (t : A) (x : σ → A) :
    MvPolynomial.aeval (t • x) P = t ^ d * MvPolynomial.aeval x P := by
  simpa using IsWeightedHomogeneous.aeval_weightedSMul hP t x
section Domain
variable {K : Type*} [CommRing K] [IsDomain K] [Infinite K] [Algebra R K] {x : σ → K}
end Domain
section Determinant
variable {S : Type*} [CommRing S] [DecidableEq ι] {m : ι → ℕ} {N : Matrix ι ι (MvPolynomial σ S)}
end Determinant
end MvPolynomial
end

-- 44-Lib.Polynomial.Homogeneous.Homogenize
section
namespace MvPolynomial
theorem IsWeightedHomogeneous.rename {σ τ R : Type*} [CommSemiring R] {w : τ → ℕ}
    {e : σ → τ} {P : MvPolynomial σ R} {d} (hP : P.IsWeightedHomogeneous (w ∘ e) d) :
    (rename e P).IsWeightedHomogeneous w d := fun m ne ↦ by
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ ne
  exact (Finsupp.linearCombination_mapDomain ..).trans (hP hu)
theorem IsWeightedHomogeneous.smul_const {σ R M : Type*} [CommSemiring R]
    [AddCommMonoid M] {w : σ → ℕ} {e} {f : MvPolynomial σ R} (hf : f.IsWeightedHomogeneous w e)
    (a : M) : f.IsWeightedHomogeneous (w · • a) (e • a) :=
  fun _ ne ↦ by simp [← hf ne, Finsupp.weight_apply, Finsupp.sum, Finset.sum_smul, mul_smul]
variable {R A ι τ : Type*} [CommRing R] [CommRing A]
noncomputable def homogenize (b : ι) (T : τ → ι) (e : ℕ) (f : MvPolynomial τ R) :
    MvPolynomial ι R :=
  ∑ i ∈ Finset.range (e + 1), X b ^ (e - i) * rename T (homogeneousComponent i f)
theorem isHomogeneous_homogenize (b : ι) (T : τ → ι) (e : ℕ) (f : MvPolynomial τ R) :
    (homogenize b T e f).IsHomogeneous e := by
  refine IsHomogeneous.sum _ _ _ fun i hi ↦ ?_
  simpa [Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hi)] using
    (isHomogeneous_X_pow b (e - i)).mul
      ((homogeneousComponent_isHomogeneous i f).rename_isHomogeneous (f := T))
section Value
variable {b : ι} {T : τ → ι} {e : ℕ} {f : MvPolynomial τ R} {y : ι → A} {x : τ → A}
theorem aeval_homogenize [Algebra R A] (degree_le : f.totalDegree ≤ e)
    (hy : ∀ l, y (T l) = x l * y b) : aeval y (homogenize b T e f) = y b ^ e * aeval x f := by
  have scaled : y ∘ T = y b • x := by simp [_root_.funext_iff, hy, mul_comm]
  have components : ∑ i ∈ Finset.range (e + 1), homogeneousComponent i f = f := by
    rw [Finset.eventually_constant_sum (fun i ↦ homogeneousComponent_eq_zero i f)
      (Nat.succ_le_succ degree_le), sum_homogeneousComponent]
  calc aeval y (homogenize b T e f)
      = ∑ i ∈ Finset.range (e + 1), y b ^ e * aeval x (homogeneousComponent i f) := by
        rw [homogenize, map_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [aeval_rename, scaled, (homogeneousComponent_isHomogeneous i f).aeval_smul_eq_pow_mul,
          ← mul_assoc, pow_sub_mul_pow _ (Finset.mem_range_succ_iff.1 hi)]
    _ = y b ^ e * aeval x f := by rw [← Finset.mul_sum, ← map_sum, components]
theorem eval₂_homogenize (degree_le : f.totalDegree ≤ e) (φ : R →+* A)
    (hy : ∀ l, y (T l) = x l * y b) : eval₂ φ y (homogenize b T e f) = y b ^ e * eval₂ φ x f :=
  let := φ.toAlgebra
  aeval_homogenize degree_le hy
variable {K L : Type*} [Field K] [Field L] [Algebra R K] [Algebra R L]
end Value
variable {H : MvPolynomial (Option τ) R} {d : ℕ}
end MvPolynomial
end

-- 45-Lib.Polynomial.Homogeneous.Direction
section
open Set
namespace MvPolynomial
variable {R K A ι : Type*} [CommRing R] [Field K] [CommRing A] [Algebra R A] [Algebra K A]
noncomputable def onLine (y : ι → A) (v : ι → R) : MvPolynomial ι R →ₐ[R] Polynomial A :=
  aeval fun i ↦ .C (y i) + v i • .X
@[simp]
theorem onLine_X (y : ι → A) (v : ι → R) (i : ι) :
    onLine y v (X i) = .C (y i) + v i • .X :=
  aeval_X _ _
theorem coeff_zero_onLine (y : ι → A) (v : ι → R) (P : MvPolynomial ι R) :
    (onLine y v P).coeff 0 = aeval y P := by
  induction P using induction_on <;> simp [*]
theorem natDegree_onLine_le (y : ι → A) (v : ι → R) (P : MvPolynomial ι R) :
    (onLine y v P).natDegree ≤ P.totalDegree := by
  have linear (i) : (.C (y i) + v i • .X : Polynomial A).natDegree ≤ 1 := by compute_degree
  rw [onLine, ← aeval_map_algebraMap A, ← mul_one P.totalDegree]
  exact aeval_natDegree_le _ (totalDegree_map_le _ P) _ linear
theorem IsHomogeneous.coeff_onLine (y : ι → A) (v : ι → R) {H : MvPolynomial ι R} {d : ℕ}
    (hH : H.IsHomogeneous d) : (onLine y v H).coeff d = algebraMap R A (MvPolynomial.eval v H) := by
  rw [← mem_homogeneousSubmodule, ← homogeneousSubmodule_one_pow,
    homogeneousSubmodule_one_eq_span_X, Submodule.span_pow] at hH
  induction hH using Submodule.span_induction with
  | mem H product =>
    obtain ⟨f, isVariable, rfl⟩ := mem_pow_iff_prod.1 product
    choose i hi using isVariable
    simpa [← hi, Algebra.algebraMap_eq_smul_one] using Polynomial.coeff_prod_of_natDegree_le .univ
      (fun k ↦ .C (y (i k)) + v (i k) • .X) 1 fun k _ ↦ by compute_degree
  | _ => simp [*, Algebra.smul_def]
end MvPolynomial
end

-- 46-Lib.NumberField.House.Bounds
section
open Module
namespace NumberField
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] {B : ℝ}
theorem house_le_iff_forall_embedding {x : K} : house x ≤ B ↔ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ B :=
  canonicalEmbedding.norm_le_iff x B
theorem house_le_iff_forall_infinitePlace {x : K} :
    house x ≤ B ↔ ∀ w : InfinitePlace K, w x ≤ B := by
  rw [house_le_iff_forall_embedding, InfinitePlace.le_iff_le]
theorem house_sub_le (x y : K) : house (x - y) ≤ house x + house y := by
  simpa only [house, map_sub] using norm_sub_le _ _
namespace House
noncomputable scoped instance normedCommRing : NormedCommRing (𝓞 K) :=
  .induced _ _ ((canonicalEmbedding K).comp (algebraMap _ K))
    ((canonicalEmbedding_injective K).comp RingOfIntegers.coe_injective)
scoped instance : NormOneClass (𝓞 K) := ⟨by change ‖canonicalEmbedding K ((1 : 𝓞 K) : K)‖ = 1; simp⟩
end House
theorem ratCast_trace_eq_sum (x : K) : (Algebra.trace ℚ K x : ℂ) = ∑ τ : K →+* ℂ, τ x := by
  rw [← eq_ratCast (algebraMap ℚ ℂ), trace_eq_sum_embeddings ℂ]
  exact (Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) _ _ fun _ ↦ rfl).symm
theorem abs_trace_le_finrank_mul_house (θ : K) :
    |(Algebra.trace ℚ K θ : ℝ)| ≤ finrank ℚ K * house θ :=
  calc |(Algebra.trace ℚ K θ : ℝ)| = ‖∑ τ : K →+* ℂ, τ θ‖ := by simp [← ratCast_trace_eq_sum]
    _ ≤ ∑ _τ : K →+* ℂ, house θ := norm_sum_le_of_le _ fun τ _ ↦ norm_embedding_le_house θ τ
    _ = finrank ℚ K * house θ := by simp [Embeddings.card]
end NumberField
end

-- 47-Lib.Polynomial.Divisibility.FractionField
section
namespace Polynomial
variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
theorem exists_mul_add_mul_eq_C_of_isCoprime {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {a b : R[X]}
    (coprime : IsCoprime (a.map (algebraMap R K)) (b.map (algebraMap R K))) :
    ∃ r ≠ 0, ∃ u v : R[X], u * a + v * b = C r := by
  let := algebra R K
  have := isLocalization (nonZeroDivisors R) K
  have one : algebraMap R[X] K[X] 1 ∈ (Ideal.span {a, b}).map (algebraMap R[X] K[X]) := by
    simpa [Ideal.map_span, Set.image_pair, Ideal.mem_span_pair] using! coprime
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff ((nonZeroDivisors R).map C)] at one
  simpa [Ideal.mem_span_pair] using one
theorem _root_.Irreducible.exists_mul_add_mul_eq_C [UniqueFactorizationMonoid R] {p q : R[X]}
    (hp : Irreducible p) (pos : 0 < p.natDegree) (not_dvd : ¬p ∣ q) :
    ∃ r ≠ 0, ∃ u v : R[X], u * p + v * q = C r := by
  have primitive : p.IsPrimitive := hp.isPrimitive pos.ne'
  have irreducible : Irreducible (p.map (algebraMap R (FractionRing R))) :=
    primitive.irreducible_iff_irreducible_map_fraction_map.1 hp
  exact exists_mul_add_mul_eq_C_of_isCoprime
    (irreducible.coprime_iff_not_dvd.2 (mt primitive.dvd_of_fraction_map_dvd_fraction_map not_dvd))
theorem _root_.Irreducible.eval₂_eq_zero_iff_dvd [UniqueFactorizationMonoid R] {φ : R →+* S}
    {p : R[X]} {y : S} (hp : Irreducible p) (injective : Function.Injective φ)
    (root : p.eval₂ φ y = 0) (q : R[X]) : q.eval₂ φ y = 0 ↔ p ∣ q := by
  refine ⟨fun hq ↦ by_contra fun not_dvd ↦ ?_,
    fun dvd ↦ eval₂_eq_zero_of_dvd_of_eval₂_eq_zero φ y dvd root⟩
  rw [injective_iff_map_eq_zero] at injective
  obtain ⟨r, ne, u, v, bezout⟩ :=
    hp.exists_mul_add_mul_eq_C (natDegree_pos_of_eval₂_root hp.ne_zero φ root injective) not_dvd
  exact ne (injective r (by simpa [root, hq] using congr(eval₂ φ y $bezout).symm))
theorem exists_isPrimitive_eq_C_mul {P : ℚ[X]} (ne : P ≠ 0) : ∃ f : ℤ[X], f.IsPrimitive ∧
    f.natDegree = P.natDegree ∧ ∃ c ≠ 0, P = C c * f.map (algebraMap ℤ ℚ) := by
  obtain ⟨b, hb, clear⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
  set Q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P
  have eq : P = C (Q.content / b : ℚ) * Q.primPart.map (algebraMap ℤ ℚ) := by
    ext i
    rw [Q.eq_C_content_mul_primPart] at clear
    simpa [field, mul_comm, nonZeroDivisors.ne_zero hb] using congr(($clear).coeff i).symm
  have c_ne := C_ne_zero.1 (left_ne_zero_of_mul (eq.symm.trans_ne ne))
  refine ⟨_, Q.isPrimitive_primPart, ?_, _, c_ne, eq⟩
  rw [eq, natDegree_C_mul c_ne, natDegree_map_eq_of_injective (RingHom.injective_int _)]
end Polynomial
end

-- 48-Lib.Height.House
section
open Module Function Real Matrix IsDedekindDomain
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
theorem isIntegral_and_house_le_iff {x : K} {t : ℝ} :
    IsIntegral ℤ x ∧ house x ≤ exp t ↔ ∀ w : Place K, w.abs x ≤ exp (w.arch * t) := by
  rw [Place.isIntegral_iff_abs_finite_le_one, house_le_iff_forall_infinitePlace]
  constructor
  · rintro ⟨finite_le, infinite_le⟩ (v | v) <;> simp [finite_le, infinite_le]
  · exact fun le ↦ ⟨fun v ↦ by simpa using le (.finite v), fun v ↦ by simpa using le (.infinite v)⟩
theorem absLogHeight₁_le_abs_of_abs_le {x : K} {t : ℝ}
    (le : ∀ w : Place K, w.abs x ≤ exp (w.arch * t)) : absLogHeight₁ x ≤ |t| := by
  have le_abs (w : Place K) : w.abs x ≤ exp (w.arch * |t|) := by grw [le, le_abs_self t]
  have := Place.hasFiniteSupport_arch (K := K)
  simpa using absLogHeight₁_le_placeAverage (fun w ↦ by positivity) le_abs
end NumberField
end

-- 49-Lib.Growth.Scale
section
theorem Nat.iterate_le_apply_add_mul {f u : ℕ → ℕ} {c s a : ℕ}
    (hf : ∀ s, ∀ x ≤ u s, f x ≤ u (s + c)) (ha : a ≤ u s) (k : ℕ) :
    f^[k] a ≤ u (s + c * k) := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    rw [Function.iterate_succ_apply', mul_add_one, ← add_assoc]
    exact hf _ _ ih
structure GrowthScale where
  dim : ℕ → ℕ
  size : ℕ → ℕ
  two_le_dim (s : ℕ) : 2 ≤ dim s
  dim_le_size (s : ℕ) : dim s ≤ size s
  two_mul_dim_le (s : ℕ) : 2 * dim s ≤ dim (s + 1)
  size_pow_dim_le (s : ℕ) : size s ^ dim s ≤ size (s + 1)
namespace GrowthScale
instance : CoeFun GrowthScale fun _ => ℕ → ℕ := ⟨size⟩
variable {σ : GrowthScale} {s t a b : ℕ} {f g : ℕ → ℕ}
theorem two_le (σ : GrowthScale) (s : ℕ) : 2 ≤ σ s := (σ.two_le_dim s).trans (σ.dim_le_size s)
theorem one_le (σ : GrowthScale) (s : ℕ) : 1 ≤ σ s := one_le_two.trans (σ.two_le s)
theorem pow_le_size_succ_of_le_dim (ha : a ≤ σ s) (hb : b ≤ σ.dim s) : a ^ b ≤ σ (s + 1) :=
  (pow_le_pow ha (σ.one_le s) hb).trans (σ.size_pow_dim_le s)
theorem mul_self_le (σ : GrowthScale) (s : ℕ) : σ s * σ s ≤ σ (s + 1) :=
  sq (σ s) ▸ pow_le_size_succ_of_le_dim le_rfl (σ.two_le_dim s)
theorem strictMono (σ : GrowthScale) : StrictMono σ :=
  strictMono_nat_of_lt_succ fun s => (Nat.lt_mul_self_iff.2 (σ.two_le s)).trans_le (σ.mul_self_le s)
theorem mono (σ : GrowthScale) : Monotone σ := σ.strictMono.monotone
theorem two_pow_mul_le_dim (ha : a ≤ σ.dim s) (k : ℕ) : 2 ^ k * a ≤ σ.dim (s + k) := by
  simpa using Nat.iterate_le_apply_add_mul (f := (2 * ·))
    (fun s _ hx => (Nat.mul_le_mul_left 2 hx).trans (σ.two_mul_dim_le s)) ha k
theorem two_pow_le_dim (σ : GrowthScale) (s : ℕ) : 2 ^ (s + 1) ≤ σ.dim s := by
  simpa [pow_succ] using two_pow_mul_le_dim (σ.two_le_dim 0) s
theorem le_dim_of_le_add_two (ha : a ≤ s + 2) : a ≤ σ.dim s :=
  ha.trans (Nat.lt_two_pow_self.trans_le (σ.two_pow_le_dim s))
theorem le_dim_of_le_two_pow {k : ℕ} (ha : a ≤ 2 ^ k) (hk : k ≤ s + 1) : a ≤ σ.dim s :=
  ha.trans ((Nat.pow_le_pow_right two_pos hk).trans (σ.two_pow_le_dim s))
theorem le_size_of_level_le (ha : a ≤ σ s) (hst : s ≤ t) : a ≤ σ t := ha.trans (σ.mono hst)
theorem le_size_of_le_dim (ha : a ≤ σ.dim s) (hst : s ≤ t) : a ≤ σ t :=
  le_size_of_level_le (ha.trans (σ.dim_le_size s)) hst
theorem add_le (ha : a ≤ σ s) (hb : b ≤ σ s) : a + b ≤ σ (s + 1) := by
  nlinarith [σ.mul_self_le s, σ.two_le s]
theorem mul_le (ha : a ≤ σ s) (hb : b ≤ σ s) : a * b ≤ σ (s + 1) :=
  (Nat.mul_le_mul ha hb).trans (σ.mul_self_le s)
theorem exists_lt_two_pow_le (σ : GrowthScale) (s : ℕ) :
    ∃ m : ℕ, σ s < 2 ^ m ∧ 2 ^ m ≤ σ (s + 1) :=
  have ⟨m, le, lt⟩ := exists_nat_pow_near (σ.one_le s) one_lt_two
  ⟨m + 1, lt, mul_le le (σ.two_le s)⟩
section Real
variable {x y : ℝ}
end Real
def slowest : GrowthScale where
  dim s := 2 ^ (s + 1)
  size s := 2 ^ 2 ^ ((s + 1) * s)
  two_le_dim s := Nat.le_self_pow s.succ_ne_zero 2
  dim_le_size s := Nat.pow_le_pow_right two_pos (by nlinarith [((s + 1) * s).lt_two_pow_self])
  two_mul_dim_le s := (pow_succ' ..).ge
  size_pow_dim_le s := by
    rw [← pow_mul, ← pow_add]
    gcongr <;> nlinarith
end GrowthScale
end

-- 50-Lib.LinearAlgebra.Small.EntryBound
section
namespace Matrix
variable {ι κ R : Type*} [SeminormedRing R] {a b C : ℝ}
variable [Fintype ι] [Fintype κ]
theorem abs_dotProduct_le_card_mul {u v : ι → ℝ} (hu : ∀ i, |u i| ≤ a) (hv : ∀ i, |v i| ≤ b) :
    |u ⬝ᵥ v| ≤ Fintype.card ι * (a * b) := by
  simpa [dotProduct] using
    norm_sum_le_of_le (E := ℝ) Finset.univ fun k _ => norm_mul_le_of_le (hu k) (hv k)
theorem dotProduct_self_le_card_mul_norm_sq (v : ι → ℝ) : v ⬝ᵥ v ≤ Fintype.card ι * ‖v‖ ^ 2 :=
  sq ‖v‖ ▸ le_of_abs_le (abs_dotProduct_le_card_mul (norm_le_pi_norm v) (norm_le_pi_norm v))
end Matrix
end

-- 51-Lib.Analysis.SumBounds
section
open Finset
theorem Finset.add_le_sum_add_card_mul {ι : Type*} {s : Finset ι} {t : ι → ℝ} {h : ℝ}
    (lower : ∀ b ∈ s, -h ≤ t b) {a : ι} (mem : a ∈ s) :
    t a + h ≤ ∑ b ∈ s, t b + #s * h := by
  simpa [sum_add_distrib] using
    single_le_sum (fun b hb ↦ neg_le_iff_add_nonneg.1 (lower b hb)) mem
namespace Real
theorem sum_exp_neg_pow_natAbs_le {s : ℝ} (pos : 0 < s) (t : Finset ℤ) :
    ∑ z ∈ t, exp (-s) ^ z.natAbs ≤ 1 + 2 / s := by
  set x := exp (-s)
  have x_le : x * (s + 1) ≤ 1 := by grw [add_one_le_exp, ← exp_add, neg_add_cancel, exp_zero]
  have geometric :=
    hasSum_geometric_of_lt_one (exp_nonneg _) (exp_lt_one_iff.2 (neg_neg_of_pos pos) : x < 1)
  have both : HasSum (fun z : ℤ => x ^ z.natAbs) ((1 - x)⁻¹ + (1 - x)⁻¹ * x) :=
    .of_nat_of_neg_add_one geometric (geometric.mul_right x)
  grw [sum_le_hasSum t (by bound) both, ← mul_one_add, inv_mul_le_iff₀ (by simpa [x])]
  field_simp
  linarith
end Real
end

-- 52-Lib.LinearAlgebra.Determinant.MaximalMinors
section
open Matrix
variable {m n R S F K : Type*} [Fintype m] [DecidableEq m] [CommRing R] [CommRing S] [FunLike F R S]
  [RingHomClass F R S] (φ : F) [Field K]
namespace Matrix
variable {A A' : Matrix m n K}
end Matrix
theorem LinearIndependent.exists_det_ne_zero_of_mem_span {V : Type*} [AddCommGroup V] [Module K V]
    {v w : m → V} (hw : LinearIndependent K w) (mem : ∀ i, w i ∈ Submodule.span K (Set.range v)) :
    ∃ g : Matrix m m K, g.det ≠ 0 ∧ ∀ i, ∑ j, g i j • v j = w i := by
  choose g hg using fun i ↦ (Submodule.mem_span_range_iff_exists_fun K).1 (mem i)
  have rows : LinearIndependent K g := .of_comp (Fintype.linearCombination K v) <| by
    simpa [Function.comp_def, Fintype.linearCombination_apply, hg] using hw
  exact ⟨of g, rows.det_ne_zero, hg⟩
end

-- 53-Lib.NumberField.Adelic.Norm
section
open Module Real Function Filter IsDedekindDomain
namespace NumberField
variable {K V W ι : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
section Radii
variable {r : Place K → ℝ}
theorem placeAverage_nonneg_of_abs_le {c : K} (hc : c ≠ 0) (le : ∀ w, w.abs c ≤ exp (r w))
    (hr : r.HasFiniteSupport := by fun_prop) : 0 ≤ placeAverage r :=
  (placeAverage_log_abs c).ge.trans <|
    placeAverage_mono (fun w ↦ (log_le_iff_le_exp (w.abs.pos hc)).2 (le w)) (Place.hasFiniteSupport_log_abs _) hr
theorem exists_forall_eq_mul_valueGroupStep (hr : r.HasFiniteSupport)
    (mem : ∀ w, r w ∈ w.valueGroup) :
    ∃ n : HeightOneSpectrum (𝓞 K) → ℤ, n.HasFiniteSupport ∧
      ∀ v, r (.finite v) = n v * (Place.finite v).valueGroupStep := by
  choose n hn using fun v ↦ AddSubgroup.mem_zmultiples_iff.1 (mem (.finite v))
  refine ⟨n, (Place.hasFiniteSupport_iff_comp_finite.1 hr).subset fun v ↦ ?_, by simp [← hn]⟩
  simp [← hn, (Place.valueGroupStep_finite_pos v).ne']
end Radii
variable (K V ι) in
structure AdelicNorm where
  forms : Place K → V →ₗ[K] ι → K
  side : Place K → ι → ℝ
  injective : ∀ w, Injective (forms w)
  finite_range : (Set.range forms).Finite
  hasFiniteSupport_side : HasFiniteSupport side
  side_mem : ∀ w i, side w i ∈ w.valueGroup
namespace AdelicNorm
variable [Finite ι] (N : AdelicNorm K V ι)
noncomputable def localNorm (w : Place K) : AddGroupNorm V where
  toFun x := ⨆ i, exp (-N.side w i) * w.abs (N.forms w x i)
  map_zero' := by simp
  neg' := by simp
  add_le' x y := by
    cases isEmpty_or_nonempty ι
    · simp
    refine ciSup_le fun i ↦ ?_
    grw [← Finite.le_ciSup _ i, ← Finite.le_ciSup _ i, map_add, Pi.add_apply, w.abs.add_le, mul_add]
  eq_zero_of_map_eq_zero' x zero := N.injective w <| funext fun i ↦ by
    simpa using nonpos_of_mul_nonpos_right ((Finite.le_ciSup _ i).trans zero.le) (exp_pos _)
noncomputable instance : CoeFun (AdelicNorm K V ι) fun _ ↦ Place K → AddGroupNorm V := ⟨localNorm⟩
theorem apply_eq (w : Place K) (x : V) : N w x = ⨆ i, exp (-N.side w i) * w.abs (N.forms w x i) :=
  rfl
theorem smul_eq (w : Place K) (c : K) (x : V) : N w (c • x) = w.abs c * N w x := by
  simp [apply_eq, mul_iSup_of_nonneg (w.abs.nonneg c), mul_left_comm]
def comap (f : W →ₗ[K] V) (hf : Injective f) : AdelicNorm K W ι :=
  { N with
    forms w := N.forms w ∘ₗ f
    injective w := (N.injective w).comp hf
    finite_range := by simpa only [← Set.range_comp'] using N.finite_range.image (· ∘ₗ f) }
abbrev restrict (U : Submodule K V) : AdelicNorm K U ι := N.comap U.subtype U.injective_subtype
def IsShort (t : ℝ) (x : V) : Prop := ∀ w, N w x ≤ exp (w.arch * t)
def IsFormOfHeightLE (U : Submodule K V) (s : ℝ) (φ : Dual K V) : Prop :=
  ∃ β, HasFiniteSupport β ∧ placeAverage β ≤ s ∧ ∀ w, ∀ x ∈ U, w.abs (φ x) ≤ exp (β w) * N w x
def MeanLogDistLE (U : Submodule K V) (t : ℝ) (x : V) : Prop :=
  ∃ μ, HasFiniteSupport μ ∧ placeAverage μ ≤ t ∧ ∀ w, ∃ z ∈ U, N w (x + z) ≤ exp (μ w)
section
variable {N} {U U' : Submodule K V} {s t : ℝ} {x : V} {β : Place K → ℝ}
  {κ : Type*} [Finite κ] {N' : AdelicNorm K W κ}
theorem meanLogDistLE_of_mem (hx : x ∈ U) : N.MeanLogDistLE U t x :=
  ⟨(·.arch * t), by have := Place.hasFiniteSupport_arch (K := K); fun_prop, by simp, fun _ ↦ ⟨_, neg_mem hx, by simp [exp_nonneg]⟩⟩
namespace MeanLogDistLE
variable (h : N.MeanLogDistLE U s x)
include h
end MeanLogDistLE
theorem IsFormOfHeightLE.add_nonneg {φ : Dual K V} (short : N.IsFormOfHeightLE U s φ)
    (near : N.MeanLogDistLE (U ⊓ φ.ker) t x) (hx : x ∈ U) (ne : φ x ≠ 0) : 0 ≤ s + t := by
  obtain ⟨β, _, β_le, bounded⟩ := short
  obtain ⟨μ, _, μ_le, near⟩ := near
  have value_le (w : Place K) : w.abs (φ x) ≤ exp (β w + μ w) := by
    obtain ⟨z, hz, norm_le⟩ := near w
    calc w.abs (φ x) = w.abs (φ (x + z)) := by simp [φ.mem_ker.1 hz.2]
      _ ≤ exp (β w + μ w) := by grw [bounded w _ (add_mem hx hz.1), norm_le, exp_add]
  grw [placeAverage_nonneg_of_abs_le ne value_le, placeAverage_add, β_le, μ_le]
end
variable {w : Place K} {x : V} {r t : ℝ}
theorem le_iff (hr : 0 ≤ r := by positivity) :
    N w x ≤ r ↔ ∀ i, w.abs (N.forms w x i) ≤ exp (N.side w i) * r := by
  simp only [← inv_mul_le_iff₀ (exp_pos _), ← exp_neg]
  exact ⟨fun le i ↦ (Finite.le_ciSup _ i).trans le, (Real.iSup_le · hr)⟩
theorem abs_forms_le (i : ι) : w.abs (N.forms w x i) ≤ exp (N.side w i) * N w x :=
  N.le_iff.1 le_rfl i
theorem isShort_iff : N.IsShort t x ↔ ∀ w i, w.abs (N.forms w x i) ≤
    exp (N.side w i + w.arch * t) := by
  simp only [IsShort, N.le_iff (exp_nonneg _), exp_add]
theorem exists_forms_eq (pos : 0 < N w x) :
    ∃ i, N.forms w x i ≠ 0 ∧ exp (-N.side w i) * w.abs (N.forms w x i) = N w x := by
  cases isEmpty_or_nonempty ι
  · simp [apply_eq] at pos
  obtain ⟨i, eq : _ = N w x⟩ :=
    exists_eq_ciSup_of_finite (f := fun i ↦ exp (-N.side w i) * w.abs (N.forms w x i))
  exact ⟨i, fun zero ↦ by simp [← eq, zero] at pos, eq⟩
variable (w) in
theorem log_mem_valueGroup (hx : x ≠ 0) : log (N w x) ∈ w.valueGroup := by
  obtain ⟨i, ne, eq⟩ := N.exists_forms_eq (map_pos_of_ne_zero (N w) hx)
  simp [← eq, ne, log_mul, add_mem, N.side_mem]
theorem hasFiniteSupport_log (x : V) : HasFiniteSupport fun w ↦ log (N w x) := by
  have sides : ∀ᶠ w in cofinite, N.side w = 0 := N.hasFiniteSupport_side
  have values : ∀ᶠ w : Place K in cofinite, ∀ φ ∈ Set.range N.forms, log (⨆ i, w.abs (φ x i)) = 0 :=
    N.finite_range.eventually_all.2 fun φ _ ↦ Place.hasFiniteSupport_log_iSup_abs (φ x)
  show ∀ᶠ w in cofinite, log (N w x) = 0
  filter_upwards [sides, values] with w side_eq value_eq
  simpa [apply_eq, side_eq] using value_eq _ ⟨w, rfl⟩
theorem meanLogDistLE_log {U : Submodule K V} :
    N.MeanLogDistLE U (placeAverage fun w ↦ log (N w x)) x :=
  ⟨_, N.hasFiniteSupport_log x, le_rfl, fun w ↦ ⟨0, zero_mem _, by grw [add_zero, ← le_exp_log]⟩⟩
end AdelicNorm
end NumberField
end


end

section
-- 54-Lib.NumberField.Adelic.Volume
section
open Module Real Function Matrix Submodule Set exteriorPower
namespace Submodule
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {U H : Submodule K V}
theorem inf_ker_sup_span {φ : Dual K V} {x : V} (hx : x ∈ H) (ne : φ x ≠ 0) :
    H ⊓ φ.ker ⊔ K ∙ x = H := by
  rw [inf_sup_assoc_of_le _ (by simpa), sup_comm, φ.span_singleton_sup_ker_eq_top ne, inf_top_eq]
variable [FiniteDimensional K V]
variable (U) in
theorem exists_linearIndependent_span_eq :
    ∃ (m : ℕ) (u : Fin m → V), LinearIndependent K u ∧ span K (range u) = U :=
  have ⟨u, _, span_eq, hu⟩ := exists_fun_fin_finrank_span_eq K (U : Set V)
  ⟨_, u, hu, span_eq.trans U.span_eq⟩
end Submodule
namespace NumberField.AdelicNorm
variable {K V W ι : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Finite ι] (N : AdelicNorm K V ι) (w : Place K) {m : ℕ}
variable (m) in
noncomputable def exteriorPower : AdelicNorm K (⋀[K]^m V) (Fin m → ι) where
  forms w := .pi (fun p ↦ pairingDual K _ m (ιMulti K m (.proj ∘ p))) ∘ₗ map m (N.forms w)
  side w p := ∑ j, N.side w (p j)
  injective w ξ η eq := by
    classical
    let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
    refine map_injective_field (N.injective w) <|
      ((Pi.basisFun K ι).exteriorPower m).ext_elem fun s ↦ ?_
    simpa only [basis_repr_apply] using! congrFun eq (powersetCard.ofFinEmbEquiv.symm s)
  finite_range := by
    simpa only [← range_comp'] using N.finite_range.image (_ ∘ₗ map m ·)
  hasFiniteSupport_side :=
    N.hasFiniteSupport_side.subset fun w ↦ mt fun zero ↦ by simp [zero, Pi.zero_def]
  side_mem w p := sum_mem fun j _ ↦ N.side_mem w (p j)
@[simp] theorem exteriorPower_side (m : ℕ) (p : Fin m → ι) :
    (N.exteriorPower m).side w p = ∑ j, N.side w (p j) := rfl
@[simp] theorem forms_exteriorPower (u : Fin m → V) (p : Fin m → ι) :
    (N.exteriorPower m).forms w (ιMulti K m u) p = (of fun i j ↦ N.forms w (u i) (p j)).det := by
  simp [exteriorPower, pairingDual_ιMulti_ιMulti]
noncomputable abbrev maxMinor (u : Fin m → V) : ℝ := N.exteriorPower m w (ιMulti K m u)
variable {u : Fin m → V} {x z : V}
theorem logMinorSupport (u : Fin m → V) :
    Function.HasFiniteSupport fun w ↦ log (N.maxMinor w u) :=
  (N.exteriorPower m).hasFiniteSupport_log _
theorem maxMinor_cons_add (hz : z ∈ span K (range u)) :
    N.maxMinor w (vecCons (x + z) u) = N.maxMinor w (vecCons x u) := by
  have zero : ιMulti K _ (vecCons z u) = 0 :=
    AlternatingMap.map_linearDependent _ _ fun hzu ↦ (linearIndependent_finCons.1 hzu).2 hz
  rw [maxMinor, AlternatingMap.map_vecCons_add, zero, add_zero]
theorem maxMinor_pos (hu : LinearIndependent K u) : 0 < N.maxMinor w u :=
  map_pos_of_ne_zero _ hu.ιMulti_ne_zero
theorem maxMinor_cons_le : N.maxMinor w (vecCons x u) ≤
    (m + 1) ^ w.arch * (N w x * N.maxMinor w u) := by
  refine (le_iff _).2 fun p ↦ ?_
  let minor := (N.exteriorPower m).forms w (ιMulti K m u)
  let term (j : Fin (m + 1)) := (-1) ^ (j : ℕ) * N.forms w x (p j) * minor (p ∘ j.succAbove)
  have term_le (j) : w.abs (term j) ≤ exp (∑ i, N.side w (p i)) * (N w x * N.maxMinor w u) := by
    grw [map_mul, map_mul, abs_forms_le, abs_forms_le, j.sum_univ_succAbove, exp_add]
    simp [mul_mul_mul_comm]
  have expansion : (N.exteriorPower _).forms w (ιMulti K _ (vecCons x u)) p = ∑ j, term j := by
    simp only [term, minor, forms_exteriorPower, det_succ_row_zero]
    rfl
  grw [expansion, w.abs.sum_le_card_pow_arch_mul (by positivity) fun j _ ↦ term_le j, mul_left_comm]
  simp
theorem exists_det_eq_maxMinor (hu : LinearIndependent K u) : ∃ p : Fin m → ι,
    (of fun i j ↦ N.forms w (u i) (p j)).det ≠ 0 ∧ exp (-∑ j, N.side w (p j)) *
      w.abs (of fun i j ↦ N.forms w (u i) (p j)).det = N.maxMinor w u := by
  simpa only [forms_exteriorPower, exteriorPower_side] using
    exists_forms_eq _ (N.maxMinor_pos w hu)
theorem exists_mul_maxMinor_le (hu : LinearIndependent K u) (x : V) :
    ∃ z ∈ span K (range u), N w (x + z) * N.maxMinor w u ≤ N.maxMinor w (vecCons x u) := by
  obtain ⟨p, ne, largest⟩ := N.exists_det_eq_maxMinor w hu
  set A := of fun i j ↦ N.forms w (u i) (p j)
  obtain ⟨c, hc : c ᵥ* A = fun j ↦ -N.forms w x (p j)⟩ :=
    vecMul_surjective_iff_isUnit.2 (A.isUnit_iff_isUnit_det.2 ne.isUnit) _
  let z := ∑ i, c i • u i
  have hz : z ∈ span K (range u) := (mem_span_range_iff_exists_fun K).2 ⟨_, rfl⟩
  have zero (j) : N.forms w (x + z) (p j) = 0 := by
    simpa [z, A, vecMul, dotProduct, eq_neg_iff_add_eq_zero, add_comm] using congrFun hc j
  let minor := (N.exteriorPower _).forms w (ιMulti K _ (vecCons (x + z) u))
  have value_le (k) := calc exp (-N.side w k) * w.abs (N.forms w (x + z) k) * N.maxMinor w u
    _ = exp (-∑ j, N.side w (vecCons k p j)) * w.abs (minor (vecCons k p)) := by
      simp [← largest, minor, det_succ_row_zero, Fin.sum_univ_succ, zero, exp_add,
        submatrix, A, mul_mul_mul_comm, mul_comm, -map_add]
    _ ≤ N.maxMinor w (vecCons (x + z) u) := Finite.le_ciSup_of_le _ le_rfl
    _ = N.maxMinor w (vecCons x u) := N.maxMinor_cons_add w hz
  exact ⟨z, hz, (iSup_mul_of_nonneg (by positivity) _).trans_le
    (Real.iSup_le value_le (by positivity))⟩
variable [FiniteDimensional K V] {U H : Submodule K V}
variable (U) in
noncomputable def height : ℝ := placeAverage fun w ↦ log (N.maxMinor w ((↑) ∘ finBasis K U))
theorem height_span (hu : LinearIndependent K u) :
    N.height (span K (range u)) = placeAverage fun w ↦ log (N.maxMinor w u) := by
  generalize span_eq : span K (range u) = U
  obtain rfl : m = finrank K U := by rw [← span_eq, finrank_span_eq_card hu, Fintype.card_fin]
  let b : _ → V := (↑) ∘ finBasis K U
  have hb : LinearIndependent K b := (finBasis K U).linearIndependent.map' _ U.ker_subtype
  obtain ⟨g, ne : g.det ≠ 0, eq : ∀ i, ∑ j, g i j • u j = b i⟩ :=
    hb.exists_det_ne_zero_of_mem_span fun i ↦ span_eq.ge (coe_mem _)
  have log_eq (w : Place K) : log (N.maxMinor w b) = log (w.abs g.det) + log (N.maxMinor w u) := by
    rw [← funext eq, maxMinor, AlternatingMap.map_sum_smul_eq_det_smul, smul_eq,
      log_mul (w.abs.ne_zero ne) (N.maxMinor_pos w hu).ne']
  rw [height, funext log_eq, placeAverage_add (Place.hasFiniteSupport_log_abs _) (N.logMinorSupport _), placeAverage_log_abs, zero_add]
@[simp] theorem height_bot : N.height ⊥ = 0 := by
  simpa [apply_eq] using N.height_span (u := ![]) linearIndependent_empty_type
@[simp] theorem height_comap [FiniteDimensional K W] {f : W →ₗ[K] V} (hf : Injective f)
    (U : Submodule K W) : (N.comap f hf).height U = N.height (U.map f) := by
  obtain ⟨m, u, hu, rfl⟩ := U.exists_linearIndependent_span_eq
  rw [map_span, ← range_comp, height_span _ hu,
    N.height_span (hu.map' f (LinearMap.ker_eq_bot.2 hf))]
  simp [apply_eq, comap]
theorem height_top_eq {ι : Type*} [Fintype ι] (N : AdelicNorm K (ι → K) ι) :
    N.height ⊤ = placeAverage fun w ↦ log (w.abs (N.forms w).det) - ∑ i, N.side w i := by
  classical
  let e := Fintype.equivFin ι
  let u := (Pi.basisFun K ι).reindex e
  rw [← u.span_eq, N.height_span u.linearIndependent]
  congr with w
  obtain ⟨p, ne, largest⟩ := N.exists_det_eq_maxMinor w u.linearIndependent
  have injective : Injective p := fun i j eq ↦
    by_contra fun ne' ↦ ne (det_zero_of_column_eq ne' (by simp [eq]))
  obtain ⟨σ, rfl⟩ : ∃ σ : _ ≃ ι, ⇑σ = p :=
    ⟨.ofBijective p (injective.bijective_of_nat_card_le (by simp)), rfl⟩
  have minor_eq : (of fun i j ↦ N.forms w (u i) (σ j)) =
      (N.forms w).toMatrix'ᵀ.reindex e σ.symm := by simp [u, submatrix]
  rw [← largest, log_mul (exp_ne_zero _) (w.abs.ne_zero ne), minor_eq, det_reindex]
  simp [neg_add_eq_sub, σ.sum_comp]
theorem height_span_sup (hu : LinearIndependent K u) (hx : x ∉ span K (range u)) :
    N.height (span K (range u) ⊔ K ∙ x) =
      placeAverage fun w ↦ log (N.maxMinor w (vecCons x u)) := by
  simpa [span_insert, sup_comm] using N.height_span (u := vecCons x u) (hu.finCons hx)
variable {N} {s t : ℝ} {φ : Dual K V}
theorem meanLogDistLE_height_sub : N.MeanLogDistLE U (N.height (U ⊔ K ∙ x) - N.height U) x := by
  by_cases hx : x ∈ U
  · exact meanLogDistLE_of_mem hx
  obtain ⟨m, u, hu, rfl⟩ := U.exists_linearIndependent_span_eq
  have h1 := N.logMinorSupport (vecCons x u)
  have h2 := N.logMinorSupport u
  rw [N.height_span_sup hu hx, N.height_span hu, ← placeAverage_sub]
  refine ⟨_, by fun_prop, le_rfl, fun w ↦ ?_⟩
  have pos := N.maxMinor_pos w hu
  obtain ⟨z, hz, le⟩ := N.exists_mul_maxMinor_le w hu x
  exact ⟨z, hz, by grw [exp_sub, exp_log pos, le_div_iff₀ pos, le, ← le_exp_log]⟩
theorem MeanLogDistLE.height_le (near : N.MeanLogDistLE U t x) (hx : x ∉ U) :
    N.height (U ⊔ K ∙ x) ≤ N.height U + (t + finrank K U) := by
  obtain ⟨m, u, hu, rfl⟩ := U.exists_linearIndependent_span_eq
  obtain ⟨μ, mu_fin, average, near⟩ := near
  have log_le (w : Place K) :
      log (N.maxMinor w (vecCons x u)) ≤ w.arch * m + (μ w + log (N.maxMinor w u)) := by
    obtain ⟨z, hz, norm_le⟩ := near w
    have pos := N.maxMinor_pos w hu
    refine (log_le_iff_le_exp (N.maxMinor_pos w (hu.finCons hx))).2 ?_
    grw [exp_add, exp_add, exp_log pos, exp_nat_mul, ← add_one_le_exp, ← norm_le]
    exact (N.maxMinor_cons_add w hz).ge.trans (N.maxMinor_cons_le w)
  have h1 := N.logMinorSupport (vecCons x u)
  have h2 := N.logMinorSupport u
  have h3 := Place.hasFiniteSupport_arch (K := K)
  grw [N.height_span_sup hu hx, placeAverage_mono log_le, placeAverage_add, placeAverage_add,
    placeAverage_arch_mul, average, N.height_span hu, finrank_span_eq_card hu, Fintype.card_fin]
  exact le_of_eq (by ring)
variable (N) in
theorem IsFormOfHeightLE.height_inf_ker_le (short : N.IsFormOfHeightLE H s φ) (hx : x ∈ H)
    (ne : φ x ≠ 0) :
    N.height (H ⊓ φ.ker) ≤ N.height H + s := by
  have near : N.MeanLogDistLE (H ⊓ φ.ker) _ x := meanLogDistLE_height_sub
  rw [inf_ker_sup_span hx ne] at near
  linarith [short.add_nonneg near hx ne]
variable {ι : Type*} [Finite ι] {B : Matrix (Fin m) ι K}
end NumberField.AdelicNorm
end

-- 55-Lib.GeometryOfNumbers.Minkowski
section
open Finset Module
theorem Int.exists_eq_smul_dotProduct_eq_one {ι : Type*} [Fintype ι] {a : ι → ℤ} (ne : a ≠ 0) :
    ∃ d ≠ (0 : ℤ), ∃ m u : ι → ℤ, a = d • m ∧ m ⬝ᵥ u = 1 := by
  have := (Function.ne_iff.1 ne).nonempty
  obtain ⟨m, eq, one⟩ := Finset.univ.extract_gcd a Finset.univ_nonempty
  obtain ⟨u, hu⟩ := Finset.univ.gcd_eq_sum_mul m
  exact ⟨_, by simpa [Finset.gcd_eq_zero_iff, funext_iff] using ne, m, u, funext (eq · (by simp)),
    hu.symm.trans one⟩
open Matrix MeasureTheory Submodule in
theorem Matrix.exists_ne_zero_norm_mulVec_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (ne : A.det ≠ 0) {R : ℝ} (hR : 0 < R) (lt : |A.det| < R ^ Fintype.card ι) :
    ∃ x : ι → ℤ, x ≠ 0 ∧ ‖A *ᵥ (↑) ∘ x‖ < R := by
  let b := Pi.basisFun ℝ ι
  have volume_lt : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (ι → ℝ) <
      volume (A.toLin' ⁻¹' Metric.ball 0 R) := by
    rw [Measure.addHaar_preimage_linearMap _ (by simpa), ZSpan.fundamentalDomain_pi_basisFun,
      Real.volume_pi_Ico, Real.volume_pi_ball _ hR, ← ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.lt_ofReal_iff_toReal_lt (by simp)]
    simpa [mul_pow, lt_inv_mul_iff₀, ne, mul_comm (2 ^ _ : ℝ)] using lt
  have : Countable (span ℤ (.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (span ℤ (.range b)))
  obtain ⟨⟨y, mem⟩, y_ne, small⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) (by simp [mulVec_neg])
    ((convex_ball 0 R).linear_preimage _) volume_lt
  choose x hx using (b.mem_span_iff_repr_mem ℤ y).1 mem
  obtain rfl : (↑) ∘ x = y := funext hx
  exact ⟨x, fun zero ↦ y_ne (by simp [zero]), mem_ball_zero_iff.1 small⟩
namespace Matrix
open Submodule
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {c : ℝ}
open Topology in
open scoped MatrixOrder in
theorem PosSemidef.one_le_pow_mul_det [Nonempty ι] (hA : A.PosSemidef) (hc : 0 < c)
    (long : ∀ x : ι → ℤ, x ≠ 0 → 1 ≤ c * ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x)) :
    1 ≤ (c * Fintype.card ι) ^ Fintype.card ι * A.det := by
  by_contra! lt
  let R := (c * Fintype.card ι)⁻¹
  have hR : 0 < R := by positivity
  rw [← lt_inv_mul_iff₀ (by positivity), mul_one, ← inv_pow] at lt
  have near : ∀ᶠ ε in 𝓝 (0 : ℝ), (A + ε • 1).det < R ^ Fintype.card ι :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)
  obtain ⟨ε, ε_pos, lt⟩ := near.exists_gt
  have scalar : (ε • 1 : Matrix ι ι ℝ).PosDef := .smul .one ε_pos
  have posDef : (A + ε • 1).PosDef := .posSemidef_add hA scalar
  obtain ⟨M, hM : A + ε • 1 = Mᵀ * M⟩ :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.1 posDef.posSemidef.nonneg
  have det_lt : |M.det| < √R ^ Fintype.card ι :=
    abs_lt_of_sq_lt_sq (by simpa [hM, ← sq, pow_right_comm _ _ 2, hR.le] using lt) (by positivity)
  obtain ⟨x, ne, small⟩ : ∃ x : ι → ℤ, x ≠ 0 ∧ ‖M *ᵥ (↑) ∘ x‖ < √R :=
    exists_ne_zero_norm_mulVec_lt (by simpa [hM] using posDef.det_pos.ne') (by positivity) det_lt
  set y := M *ᵥ (↑) ∘ x
  refine (long x ne).not_gt ((lt_div_iff₀' hc).1 ?_)
  calc _ ≤ (↑) ∘ x ⬝ᵥ (A + ε • 1) *ᵥ (↑) ∘ x := by
        simpa [add_mulVec] using scalar.posSemidef.dotProduct_mulVec_nonneg ((↑) ∘ x)
    _ = y ⬝ᵥ y := by rw [hM, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    _ ≤ Fintype.card ι * ‖y‖ ^ 2 := dotProduct_self_le_card_mul_norm_sq y
    _ < Fintype.card ι * √R ^ 2 := by gcongr
    _ = _ := by simp [R, hc.le, field]
omit [DecidableEq ι] in
theorem PosSemidef.exists_dotProduct_eq_one_le (hA : A.PosSemidef) {y : ι → ℤ} (ne : y ≠ 0) :
    ∃ x u : ι → ℤ, x ⬝ᵥ u = 1 ∧ (↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x ≤ (↑) ∘ y ⬝ᵥ A *ᵥ (↑) ∘ y := by
  obtain ⟨d, d_ne, x, u, rfl, one⟩ := Int.exists_eq_smul_dotProduct_eq_one ne
  have one_le : (1 : ℝ) ≤ d * d := mod_cast Int.add_one_le_of_lt (mul_self_pos.2 d_ne)
  have cast_eq : ((↑) ∘ (d • x) : ι → ℝ) = (d : ℝ) • (↑) ∘ x := funext (by simp)
  refine ⟨x, u, one, ?_⟩
  simpa [cast_eq, mulVec_smul, mul_assoc, -zsmul_eq_mul] using
    le_mul_of_one_le_left (hA.dotProduct_mulVec_nonneg ((↑) ∘ x)) one_le
theorem PosSemidef.posDef_of_one_le_mul [Nonempty ι] (hA : A.PosSemidef) (hc : 0 < c)
    (long : ∀ x : ι → ℤ, x ≠ 0 → 1 ≤ c * ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x)) : A.PosDef :=
  hA.posDef_iff_det_ne_zero.2 <|
    right_ne_zero_of_mul (one_pos.trans_le (hA.one_le_pow_mul_det hc long)).ne'
theorem PosDef.exists_dotProduct_eq_one_inv_lt [Nonempty ι] (hA : A.PosDef) (hc : 0 < c) {c' : ℝ}
    (hc' : 0 < c') (lt : c * Fintype.card ι * (c' * Fintype.card ι) < 1)
    (long : ∀ x : ι → ℤ, x ≠ 0 → 1 ≤ c * ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x)) :
    ∃ x u : ι → ℤ, x ⬝ᵥ u = 1 ∧ c' * ((↑) ∘ x ⬝ᵥ A⁻¹ *ᵥ (↑) ∘ x) < 1 := by
  have inverse := hA.inv.posSemidef
  obtain ⟨y, ne, short⟩ : ∃ y : ι → ℤ, y ≠ 0 ∧ c' * ((↑) ∘ y ⬝ᵥ A⁻¹ *ᵥ (↑) ∘ y) < 1 := by
    by_contra! inverse_long
    refine (pow_lt_one₀ (by positivity) lt (Fintype.card_ne_zero (α := ι))).not_ge ?_
    set n := Fintype.card ι
    calc 1 ≤ (c * n) ^ n * A.det * ((c' * n) ^ n * A⁻¹.det) :=
          one_le_mul_of_one_le_of_one_le (hA.posSemidef.one_le_pow_mul_det hc long)
            (inverse.one_le_pow_mul_det hc' inverse_long)
      _ = (c * n * (c' * n)) ^ n := by simp [mul_mul_mul_comm _ A.det, ← mul_pow, hA.det_pos.ne']
  obtain ⟨x, u, one, le⟩ := inverse.exists_dotProduct_eq_one_le ne
  exact ⟨x, u, one, by grw [le, short]⟩
end Matrix
end

-- 56-Lib.Group.Macbeath
section
theorem AddSubgroup.mem_of_isPreconnected {G X : Type*} [AddGroup G] [PseudoMetricSpace X]
    {N : AddSubgroup G} {S : Set X} {r : ℝ} {g : G} (p : G → X) (hS : IsPreconnected S)
    (dense : ∀ x ∈ S, ∃ a, dist x (p a) < r) (near : ∀ a b, dist (p a) (p b) < 2 * r → -a + b ∈ N)
    (zero_mem : p 0 ∈ S) (mem : p g ∈ S) : g ∈ N := by
  by_contra notMem
  let U (A : Set G) := Metric.thickening r (p '' A)
  have cover : S ⊆ U N ∪ U Nᶜ := by grind [Metric.mem_thickening_iff]
  have pos : 0 < r := (dense _ mem).elim fun _ ↦ dist_nonneg.trans_lt
  obtain ⟨x, -, near_in, near_out⟩ : (S ∩ (U N ∩ U Nᶜ)).Nonempty :=
    hS _ _ Metric.isOpen_thickening Metric.isOpen_thickening cover
      ⟨_, zero_mem, Metric.self_subset_thickening pos _ ⟨0, N.zero_mem, rfl⟩⟩
      ⟨_, mem, Metric.self_subset_thickening pos _ ⟨g, notMem, rfl⟩⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, near_a⟩ := Metric.mem_thickening_iff.1 near_in
  obtain ⟨_, ⟨b, hb, rfl⟩, near_b⟩ := Metric.mem_thickening_iff.1 near_out
  exact hb ((N.add_mem_cancel_left (neg_mem ha)).1
    (near a b (by linarith [dist_triangle_left (p a) (p b) x])))


end

-- 57-Lib.GeometryOfNumbers.Transference
section
open Finset Module Submodule Matrix
open scoped RealInnerProductSpace
universe u
theorem Real.inv_two_notMem_zmultiples_one : 2⁻¹ ∉ (AddSubgroup.zmultiples (1 : ℝ)) := fun ⟨k, eq⟩ ↦ by
  have double : 2 * k = 1 := Int.cast_injective (α := ℝ) (by simp_all)
  omega
section
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : AddSubgroup E)
variable [FiniteDimensional ℝ E] {ρ : ℝ} {m : ℕ} (hρ : 0 < ρ) (hm : finrank ℝ E = m)
include hρ hm
theorem AddSubgroup.exists_inner_eq_one_mul_norm_le_one [NeZero m] [Nontrivial L]
    (long : ∀ z ∈ L, z ≠ 0 → 2 * m * ρ ≤ ‖z‖) :
    ∃ a, ∃ v ∈ L, ⟪a, v⟫ = 1 ∧ ρ * ‖a‖ ≤ 1 ∧ ∀ z ∈ L, ⟪a, z⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ)) := by
  have pos : (0 : ℝ) < m := mod_cast NeZero.pos m
  have : DiscreteTopology L.toIntSubmodule :=
    .of_forall_le_norm (by positivity) fun z ne ↦ long z z.2 (Subtype.coe_ne_coe.2 ne)
  let b : Basis _ ℤ L := finBasis ℤ L.toIntSubmodule
  have := b.index_nonempty
  let e := b.equivFun.symm
  let f := Fintype.linearCombination ℝ fun i ↦ (b i : E)
  let G := gram ℝ fun i ↦ (b i : E)
  have inner_eq (x y) : x ⬝ᵥ G *ᵥ y = ⟪f x, f y⟫ := star_dotProduct_gram_mulVec _ x y
  have f_eq (x) : f ((↑) ∘ x) = e x := by
    simp [e, f, Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]
  have large (x : _ → ℤ) (ne : x ≠ 0) : 1 ≤ (2 * m * ρ)⁻¹ ^ 2 * ((↑) ∘ x ⬝ᵥ G *ᵥ (↑) ∘ x) := by
    have le := long _ (e x).2 (by simpa)
    grw [inner_eq, real_inner_self_eq_norm_sq, f_eq, ← le]
    simp [field]
  have posDef : G.PosDef := (posSemidef_gram ℝ _).posDef_of_one_le_mul (by positivity) large
  have rank_le := (linearIndependent_of_posDef_gram posDef).fintype_card_le_finrank.trans_eq hm
  obtain ⟨x, u, one, short : ρ ^ 2 * ((↑) ∘ x ⬝ᵥ G⁻¹ *ᵥ (↑) ∘ x) < 1⟩ :=
    posDef.exists_dotProduct_eq_one_inv_lt (c' := ρ ^ 2) (by positivity) (by positivity)
      (by grw [rank_le, rank_le]; simp [field]) large
  let a := f (G⁻¹ *ᵥ (↑) ∘ x)
  have product (y) : ⟪a, f y⟫ = (↑) ∘ x ⬝ᵥ y := by
    rw [real_inner_comm, ← inner_eq]
    simp [posDef.det_pos.ne', dotProduct_comm]
  have integer (y) : ⟪a, e y⟫ = (x ⬝ᵥ y : ℤ) := by simp [← f_eq, product, dotProduct]
  refine ⟨a, e u, (e u).2, by simp [integer, one], ?_, fun z hz ↦ ?_⟩
  · grw [← sq_le_one_iff₀ (by positivity), mul_pow, ← real_inner_self_eq_norm_sq, product, short]
  · exact ⟨x ⬝ᵥ e.symm ⟨z, hz⟩, by simp [← integer]⟩
theorem AddSubgroup.exists_norm_sub_le {y : E}
    (hy : ∀ c, ρ * ‖c‖ ≤ m → (∀ z ∈ L, ⟪c, z⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ))) → ⟪c, y⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ))) :
    ∃ z ∈ L, ‖y - z‖ ≤ m ^ 2 * ρ := by
  induction m generalizing E with
  | zero => exact ⟨0, L.zero_mem, by simp [finrank_zero_iff_forall_zero.1 hm y]⟩
  | succ m ih =>
  have : Fact (finrank ℝ E = m + 1) := ⟨hm⟩
  rw [Nat.cast_succ] at hy ⊢
  obtain rfl | _ := L.bot_or_nontrivial
  ·
    suffices ‖y‖ ≤ ρ from ⟨0, zero_mem _, by grw [sub_zero, this, ← m.cast_nonneg]; simp⟩
    refine le_of_not_gt fun long ↦ Real.inv_two_notMem_zmultiples_one ?_
    have pos : 0 < ‖y‖ := hρ.trans long
    have half : ⟪(2 * ‖y‖ ^ 2)⁻¹ • y, y⟫ = 2⁻¹ := by simp [inner_smul_left, field]
    refine half ▸ hy _ ?_ (by simp)
    grw [long, ← m.cast_nonneg]
    simp [norm_smul, field]
  have project {a v} (one : ⟪a, v⟫ = 1)
      (dual : ∀ c, ⟪c, a⟫ = 0 → ρ * ‖c‖ ≤ m →
        (∀ z ∈ L, ⟪c - ⟪c, v⟫ • a, z⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ))) → ⟪c - ⟪c, v⟫ • a, y⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ))) :
      ∃ z ∈ L, ‖y - z - ⟪a, y - z⟫ • v‖ ≤ m ^ 2 * ρ := by
    let p : E →ₗ[ℝ] (ℝ ∙ a)ᗮ := (LinearMap.id - (innerₗ E a).smulRight v).codRestrict _ fun x ↦
      mem_orthogonal_singleton_iff_inner_right.2 (by simp [inner_sub_right, inner_smul_right, one])
    have adjoint (c : (ℝ ∙ a)ᗮ) (x) : ⟪c.1, p x⟫ = ⟪c - ⟪c.1, v⟫ • a, x⟫ := by
      simp [p, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, mul_comm]
    obtain ⟨_, ⟨z, hz, rfl⟩, near⟩ := ih (L.map p.toAddMonoidHom)
      (finrank_orthogonal_span_singleton fun zero ↦ by simp [zero] at one) (y := p y) fun c le ↦ by
        simpa [adjoint] using dual c (mem_orthogonal_singleton_iff_inner_left.1 c.2) le
    exact ⟨z, hz, (congrArg norm (map_sub p y z)).trans_le near⟩
  by_cases! short : ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ < 2 * (m + 1) * ρ
  ·
    obtain ⟨v, hv, ne, short⟩ := short
    let a := (‖v‖ ^ 2)⁻¹ • v
    obtain ⟨z, hz, near⟩ := project (show ⟪a, v⟫ = 1 by simp [a, inner_smul_left, ne])
      fun c zero le ↦ by
        have orthogonal : ⟪c, v⟫ = 0 := by simpa [a, inner_smul_right, ne] using zero
        simpa [orthogonal] using hy c (le.trans (by simp))
    set t := ⟪a, y - z⟫
    refine ⟨z + round t • v, add_mem hz (zsmul_mem hv _), ?_⟩
    calc _ = ‖y - z - t • v + (t - round t) • v‖ := congrArg norm (by module)
      _ ≤ m ^ 2 * ρ + 1 / 2 * (2 * (m + 1) * ρ) := by
          grw [norm_add_le, near, norm_smul, Real.norm_eq_abs, abs_sub_round, short]
      _ ≤ _ := by linarith [show 0 ≤ m * ρ by positivity]
  obtain ⟨a, v, hv, one, a_le, integer⟩ :=
    L.exists_inner_eq_one_mul_norm_le_one hρ hm (mod_cast short)
  have at_y : ⟪a, y⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ)) := hy a (a_le.trans (by simp)) integer
  obtain ⟨z, hz, near⟩ := project one fun c _ le hc ↦ by
    set t := ⟪c, v⟫
    have short : ρ * ‖c - (t - round t) • a‖ ≤ m + 1 := by
      grw [norm_sub_le, norm_smul, Real.norm_eq_abs, abs_sub_round]
      linarith
    have shift {x} (hx : ⟪a, x⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ))) : ⟪c - (t - round t) • a, x⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ)) ↔ ⟪c - t • a, x⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ)) := by
      rw [sub_smul, ← sub_add, inner_add_left, Int.cast_smul_eq_zsmul, inner_smul_left_eq_smul]
      exact AddSubgroup.add_mem_cancel_right _ (zsmul_mem hx _)
    rw [← shift at_y]
    exact hy _ short fun z hz ↦ (shift (integer z hz)).2 (hc z hz)
  obtain ⟨k, hk⟩ := sub_mem at_y (integer z hz)
  refine ⟨z + k • v, add_mem hz (zsmul_mem hv k), ?_⟩
  calc _ = ‖y - z - ⟪a, y - z⟫ • v‖ := by
        simp [inner_sub_right, ← hk, sub_sub, Int.cast_smul_eq_zsmul]
    _ ≤ m ^ 2 * ρ := near
    _ ≤ _ := by gcongr; simp
omit hρ hm in
theorem AddMonoidHom.mem_closure_of_dual {G : Type*} [AddCommGroup G] (f : G →+ E) {D R : ℝ}
    (hD : finrank ℝ E ≤ D) (D_pos : 0 < D) (hR : 0 < R) {g : G}
    (dual : ∀ c, ‖c‖ ≤ R → (∀ h, ⟪c, f h⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ))) → ⟪c, f g⟫ = 0) :
    g ∈ AddSubgroup.closure {h | ‖f h‖ ≤ 3 * (D ^ 3 / R)} := by
  have dense (t : ℝ) : ∃ h, dist (t • f g) (f h) < 3 / 2 * (D ^ 3 / R) := by
    obtain ⟨_, ⟨h, rfl⟩, near⟩ := f.range.exists_norm_sub_le (ρ := D / R) (by positivity) rfl
      (y := t • f g) fun c short integer ↦ by
        have le : ‖c‖ ≤ R := by simpa [field] using short.trans hD
        simp [inner_smul_right, dual c le fun h ↦ integer _ ⟨h, rfl⟩]
    refine ⟨h, ?_⟩
    grw [dist_eq_norm, near, hD]
    exact (lt_mul_left (by positivity) (by norm_num)).trans_eq' (by ring)
  refine AddSubgroup.mem_of_isPreconnected f
    (isPreconnected_range (f := fun t : ℝ ↦ t • f g) (by fun_prop)) (Set.forall_mem_range.2 dense)
    (fun a b lt ↦ AddSubgroup.subset_closure ?_) ⟨0, by simp⟩ ⟨1, by simp⟩
  show ‖f (-a + b)‖ ≤ _
  rw [map_add, map_neg, ← dist_eq_norm_neg_add]
  linarith
end
section
variable {ι : Type} [Fintype ι] {H : AddSubgroup (ι → ℝ)}
variable (H) in
theorem AddSubgroup.exists_pi_norm_sub_le {R : ℝ} (hR : 0 < R) {y : ι → ℝ}
    (hy : ∀ c : ι → ℝ, (∀ i, |c i| ≤ R) → (∀ x ∈ H, c ⬝ᵥ x ∈ (AddSubgroup.zmultiples (1 : ℝ))) → c ⬝ᵥ y ∈ (AddSubgroup.zmultiples (1 : ℝ))) :
    ∃ x ∈ H, ‖y - x‖ ≤ Fintype.card ι ^ 3 / R := by
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact ⟨0, H.zero_mem, by simp [Subsingleton.elim y 0]⟩
  let L := H.comap (WithLp.addEquiv 2 _).toAddMonoidHom
  have dual (c) (short : ‖c‖ ≤ R) (integer : ∀ z ∈ L, ⟪c, z⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ))) : ⟪c, .toLp 2 y⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ)) := by
    have value (z) : ⟪c, z⟫ = c ⬝ᵥ z := by simp [PiLp.inner_apply, dotProduct, mul_comm]
    have entry_le (i) : |c i| ≤ ‖c‖ := PiLp.norm_apply_le c i
    simp only [value] at integer ⊢
    exact hy c (fun i ↦ (entry_le i).trans short) fun x ↦ integer (.toLp 2 x)
  obtain ⟨x, hx, near⟩ := L.exists_norm_sub_le (ρ := Fintype.card ι / R) (by positivity)
    finrank_euclideanSpace fun c short ↦ dual c (by simpa [field] using short)
  exact ⟨_, hx, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
    (PiLp.norm_apply_le _ i).trans (near.trans_eq (by ring))⟩
variable (lattice : ∀ a : ι → ℤ, (↑) ∘ a ∈ H)
include lattice
theorem AddSubgroup.exists_norm_sub_le_of_intCast_mem {R : ℝ} (hR : 0 < R) {y : ι → ℝ}
    (hy : ∀ l : ι → ℤ, (∀ i, |(l i : ℝ)| ≤ R) → (∀ x ∈ H, (↑) ∘ l ⬝ᵥ x ∈ (AddSubgroup.zmultiples (1 : ℝ))) → (↑) ∘ l ⬝ᵥ y ∈ (AddSubgroup.zmultiples (1 : ℝ))) :
    ∃ x ∈ H, ‖y - x‖ ≤ Fintype.card ι ^ 3 / R := by
  classical
  refine H.exists_pi_norm_sub_le hR fun c short integer ↦ ?_
  choose l hl using fun i ↦ integer _ (lattice (Pi.single i 1))
  obtain rfl : (↑) ∘ l = c := funext fun i ↦ by simpa [dotProduct, Pi.single_apply] using hl i
  exact hy l short integer
end
open Fintype (card)
variable {X J : Type} [Fintype X] [Fintype J] {R : J → X → ℤ} {S : X → ℤ} {q : ℕ}
  (hq : 0 < q) (h : ∀ y : X → ℤ, (∀ x, |y x| ≤ q) → (∀ j, y ⬝ᵥ R j = 0) → y ⬝ᵥ S = 0)
include hq h
theorem exists_abs_sub_le_of_orthogonal : ∃ (k : J → ℤ) (Z : X → ℤ),
    ∀ x, |S x - (∑ j, k j * R j x + Z x * q)| ≤ card X ^ 3 + ∑ j, |R j x| := by
  classical
  let φ := Fintype.linearCombination ℝ fun j ↦ ((↑) ∘ R j : X → ℝ)
  let H := (φ.toAddMonoidHom.coprod ((Int.castAddHom ℝ).compLeft X)).range
  let s : X → ℝ := (q : ℝ)⁻¹ • (↑) ∘ S
  have value (y u : X → ℤ) : (↑) ∘ y ⬝ᵥ (↑) ∘ u = ((y ⬝ᵥ u : ℤ) : ℝ) := by simp [dotProduct]
  have relations (y : X → ℤ) (short : ∀ x, |(y x : ℝ)| ≤ q)
      (integer : ∀ x ∈ H, (↑) ∘ y ⬝ᵥ x ∈ (AddSubgroup.zmultiples (1 : ℝ))) : y ⬝ᵥ S = 0 := by
    refine h y (mod_cast short ·) fun j ↦ ?_
    have multiple (c : ℝ) : c * (y ⬝ᵥ R j : ℤ) ∈ (AddSubgroup.zmultiples (1 : ℝ)) := by
      simpa [φ, value] using integer _ ⟨(Pi.single j c, 0), rfl⟩
    by_contra ne
    exact Real.inv_two_notMem_zmultiples_one (by simpa [ne] using multiple (2⁻¹ / (y ⬝ᵥ R j : ℤ)))
  have lattice (Z : X → ℤ) : (↑) ∘ Z ∈ H := ⟨(0, Z), by simp [funext_iff]⟩
  obtain ⟨_, ⟨⟨g, Z⟩, rfl⟩, near⟩ : ∃ x ∈ H, ‖s - x‖ ≤ card X ^ 3 / q :=
    H.exists_norm_sub_le_of_intCast_mem lattice (by positivity) fun y short integer ↦ by
      have orthogonal : (↑) ∘ y ⬝ᵥ s = 0 := by simp [s, value, relations y short integer]
      exact orthogonal ▸ zero_mem _
  refine ⟨fun j ↦ round (q * g j), Z, fun x ↦ ?_⟩
  have le : |s x - (φ g x + Z x)| ≤ card X ^ 3 / q := (norm_le_pi_norm _ x).trans near
  rify
  calc _ = |q * (s x - (φ g x + Z x)) + ∑ j, (q * g j - round (q * g j)) * R j x| := by
        congr 1
        simp [s, φ, Fintype.linearCombination_apply, sub_mul, mul_assoc, ← mul_sum, field]
        ring
    _ ≤ q * |s x - (φ g x + Z x)| + ∑ j, |q * g j - round (q * g j)| * |(R j x : ℝ)| := by
      grw [abs_add_le, abs_sum_le_sum_abs]
      simp
    _ ≤ card X ^ 3 + ∑ j, |(R j x : ℝ)| := by
      grw [le, abs_sub_round, one_half_lt_one]
      simp [field]
end

-- 58-Lib.NumberField.Adelic.Duality
section
open Module Real Function Submodule Finset IsDedekindDomain Fintype NumberField.ComplexEmbedding
open scoped ComplexConjugate RealInnerProductSpace
namespace NumberField
variable {K V κ : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
theorem sum_mul_embedding_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K)
    (x : (K →+* ℂ) → ℂ) (σ : K →+* ℂ) :
    ∑ i, (∑ τ, τ (b.traceDual i) * x τ) * σ (b i) = x σ := by
  classical
  simp_rw [sum_mul, ← mul_rotate (σ _)]
  simp [sum_comm (γ := ι), ← sum_mul, b.sum_apply_mul_apply_traceDual]
theorem sum_re_mul_embedding_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K)
    (x : (K →+* ℂ) → ℂ) (σ : K →+* ℂ) :
    ∑ i, (∑ τ, τ (b.traceDual i) * x τ).re * σ (b i) = (x σ + conj (x (conjugate σ))) / 2 := by
  rw [← sum_mul_embedding_eq b x σ, ← sum_mul_embedding_eq b x (conjugate σ)]
  simp [Complex.re_eq_add_conj, div_mul_eq_mul_div, ← sum_div, add_mul, sum_add_distrib,
    -Complex.re_sum]
namespace AdelicNorm
variable [Finite κ] (N : AdelicNorm K V κ) {x : V} {s t : ℝ}
def lattice : AddSubgroup V where
  carrier := {y | ∀ v, N (.finite v) y ≤ 1}
  add_mem' ha hb v := by
    simp only [Set.mem_ofPred, N.le_iff zero_le_one, map_add] at ha hb ⊢
    exact fun i ↦ (Place.isNonarchimedean_abs_finite v).abs_add_le (ha v i) (hb v i)
  zero_mem' := by simp
  neg_mem' := by simp
theorem smul_mem_lattice (hx : x ∈ N.lattice) {a : K} (ha : IsIntegral ℤ a) :
    a • x ∈ N.lattice := fun v ↦ by
  grw [N.smul_eq, hx v, mul_one, Place.abs_finite_le_one_of_isIntegral v ha]
theorem exists_smul_mem_lattice (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 K)) :
    ∃ a ≠ (0 : K), a • x ∈ N.lattice ∧ N (.finite v) (a • x) = 1 := by
  obtain ⟨n, finite, log_eq⟩ :=
    exists_forall_eq_mul_valueGroupStep (N.hasFiniteSupport_log x) (N.log_mem_valueGroup · hx)
  obtain ⟨a, ne, ord_eq, le_ord⟩ := v.exists_ord_eq_and_forall_le_ord K finite
  have norm_eq (u) :
      N (.finite u) (a • x) = exp ((n u - u.ord a) * (Place.finite u).valueGroupStep) := by
    rw [N.smul_eq, ← exp_log (map_pos_of_ne_zero (N _) hx), log_eq, Place.abs_finite_eq_exp u ne,
      ← exp_add, sub_mul, neg_add_eq_sub]
  refine ⟨a, ne, fun u ↦ ?_, by simp [norm_eq, ord_eq]⟩
  grw [norm_eq, ← le_ord, sub_self, zero_mul, exp_zero]
  exact Place.valueGroupStep_nonneg _
theorem exists_zsmul_mem_lattice (x : V) : ∃ m ≠ (0 : ℤ), m • x ∈ N.lattice := by
  obtain rfl | hx := eq_or_ne x 0
  · exact ⟨1, by simp⟩
  obtain ⟨a, ne, mem, -⟩ := N.exists_smul_mem_lattice hx (Classical.arbitrary _)
  obtain ⟨m, hm, integral⟩ : ∃ m ≠ (0 : ℤ), IsIntegral ℤ (m • a⁻¹) := by
    simpa using exists_integral_multiples ℤ ℚ {a⁻¹}
  exact ⟨m, hm, by
    simpa [ne, smul_smul, Int.cast_smul_eq_zsmul] using N.smul_mem_lattice mem integral⟩
theorem abs_le_of_trace_eq_intCast {φ : Dual K V}
    (integer : ∀ x : N.lattice, ∃ k : ℤ, k = Algebra.trace ℚ K (φ x)) (v x) :
    (Place.finite v).abs (φ x) ≤ exp (Place.finite v).differentSize * N (.finite v) x := by
  obtain rfl | ne := eq_or_ne x 0
  · simp
  obtain ⟨a, ha, mem, norm_eq⟩ := N.exists_smul_mem_lattice ne v
  have dual : a * φ x ∈ inverseDifferent ℚ K := mem_inverseDifferent.2 fun b ↦ by
    simpa [mul_comm, eq_comm] using integer ⟨_, N.smul_mem_lattice mem b.isIntegral_coe⟩
  have value_le : v.valuation K (a * φ x) ≤ .exp (v.differentExponent ℚ : ℤ) :=
    mem_inverseDifferent_iff_valuation_le.1 dual v
  refine le_of_mul_le_mul_left ?_ ((Place.finite v).abs.pos ha)
  rw [← map_mul, mul_left_comm, ← N.smul_eq, norm_eq, mul_one]
  exact (Place.abs_finite_le_exp_mul_valueGroupStep_iff v).2 value_le
noncomputable def conjugates : V →+ (EuclideanSpace ℂ ((K →+* ℂ) × κ)) :=
  .mk' (fun x ↦ .toLp 2 fun (σ, i) ↦
      exp (-N.side (.infinite (.mk σ)) i) * σ (N.forms (.infinite (.mk σ)) x i))
    (by simp [PiLp.ext_iff, mul_add])
theorem le_iff_norm_conjugates_le {σ : K →+* ℂ} {r : ℝ} (hr : 0 ≤ r := by positivity) :
    N (.infinite (.mk σ)) x ≤ r ↔ ∀ i, ‖N.conjugates x (σ, i)‖ ≤ r := by
  simp [conjugates, N.le_iff hr, Complex.norm_exp, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
variable [Fintype κ]
theorem isShort_of_norm_conjugates_le (hx : x ∈ N.lattice) (le : ‖N.conjugates x‖ ≤ exp t) :
    N.IsShort t x
  | .infinite w => by
    simpa using N.le_iff_norm_conjugates_le.2 fun i ↦
      (PiLp.norm_apply_le _ (w.embedding, i)).trans le
  | .finite v => by simpa using hx v
theorem exists_trace_eq_inner {c : (EuclideanSpace ℂ ((K →+* ℂ) × κ))} (rational : ∀ x, ∃ q : ℚ, q = ⟪c, N.conjugates x⟫) :
    ∃ φ : Dual K V, (∀ x, Algebra.trace ℚ K (φ x) = ⟪c, N.conjugates x⟫) ∧
      ∀ (w : InfinitePlace K) x, w (φ x) ≤ card κ * ‖c‖ * N (.infinite w) x := by
  let γ (x σ) := ∑ i, inner ℂ (c (σ, i)) (N.conjugates x (σ, i))
  have inner_eq (x) : ⟪c, N.conjugates x⟫ = (∑ σ, γ x σ).re := by
    simp [γ, PiLp.inner_apply, sum_prod_type]
  have smul (z : K) (x σ) : γ (z • x) σ = σ z * γ x σ := by
    simp [γ, conjugates, mul_sum, mul_left_comm, mul_assoc]
  have γ_le (x σ) : ‖γ x σ‖ ≤ card κ * ‖c‖ * N (.infinite (.mk σ)) x := by
    grw [norm_sum_le, norm_inner_le_norm, PiLp.norm_apply_le c,
      N.le_iff_norm_conjugates_le.1 le_rfl]
    simp [mul_assoc]
  choose q hq using rational
  let b := finBasis ℚ K
  let φ (x : V) := ∑ i, q (b.traceDual i • x) * b i
  have apply (σ x) : σ (φ x) = (γ x σ + conj (γ x (conjugate σ))) / 2 :=
    calc σ (φ x) = ∑ i, (∑ τ, τ (b.traceDual i) * γ x τ).re * σ (b i) := by
          simp [φ, ← smul, ← inner_eq, ← hq, -Complex.re_sum]
      _ = _ := sum_re_mul_embedding_eq ..
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
  let linear : Dual K V :=
    { toFun := φ
      map_add' x y := σ.injective <| by
        simp [apply, γ, add_mul, sum_add_distrib]
        ring
      map_smul' z x := σ.injective (by simp [apply, smul, ← mul_add, mul_div_assoc]) }
  refine ⟨linear, fun x ↦ Complex.ofReal_injective ?_, fun w x ↦ ?_⟩
  ·
    have swap : ∑ σ, conj (γ x (conjugate σ)) = ∑ σ, conj (γ x σ) :=
      (involutive_conjugate K).bijective.sum_comp fun σ ↦ conj (γ x σ)
    simp [linear, inner_eq, ratCast_trace_eq_sum, apply, Complex.re_eq_add_conj, ← sum_div,
      sum_add_distrib, swap]
  · change w (φ x) ≤ _
    grw [← w.norm_embedding_eq, apply, norm_div, norm_add_le, Complex.norm_conj, γ_le, γ_le]
    simp [InfinitePlace.mk_conjugate_eq]
theorem exists_isFormOfHeightLE_trace_eq_inner {c : (EuclideanSpace ℂ ((K →+* ℂ) × κ))}
    (integer : ∀ z : N.lattice, ⟪c, N.conjugates z⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ)))
    (small : card κ * ‖c‖ ≤ exp (s - log (rootDiscr K))) :
    ∃ φ, N.IsFormOfHeightLE ⊤ s φ ∧ ∀ x, Algebra.trace ℚ K (φ x) = ⟪c, N.conjugates x⟫ := by
  have rational (x) : ∃ q : ℚ, q = ⟪c, N.conjugates x⟫ := by
    obtain ⟨m, ne, mem⟩ := N.exists_zsmul_mem_lattice x
    obtain ⟨k, hk⟩ := integer ⟨_, mem⟩
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ m, inner_smul_right] at hk
    exact ⟨k / m, by simpa [div_eq_iff, ne, mul_comm] using hk⟩
  obtain ⟨φ, trace_eq, bounded⟩ := N.exists_trace_eq_inner rational
  have af := Place.hasFiniteSupport_arch (K := K)
  have sf : Function.HasFiniteSupport (Place.differentSize (K := K)) :=
    Place.hasFiniteSupport_divisorSize (HeightOneSpectrum.hasFiniteSupport_differentExponent ℚ K)
  let β (w : Place K) := w.differentSize + w.arch * (s - log (rootDiscr K))
  have average : placeAverage β = s := by
    rw [placeAverage_add, placeAverage_differentSize, placeAverage_arch_mul]
    ring
  have traces : ∀ z : N.lattice, ∃ k : ℤ, k = Algebra.trace ℚ K (φ z) := by
    simpa [AddSubgroup.mem_zmultiples_iff, ← trace_eq, ← Rat.cast_inj (α := ℝ)] using integer
  have le : ∀ (w : Place K) x, w.abs (φ x) ≤ exp (β w) * N w x
    | .finite v, x => by simpa [β] using N.abs_le_of_trace_eq_intCast traces v x
    | .infinite w, x => by
      grw [Place.abs_infinite, bounded, small]
      simp [β, Place.differentSize, Place.divisorSize]
  exact ⟨φ, ⟨β, by fun_prop, average.le, fun w x _ ↦ le w x⟩, trace_eq⟩
theorem mem_span_isShort_of_le (F : Type*) [Field F] [CharZero F] [Module F V]
    (killed : ∀ φ, N.IsFormOfHeightLE ⊤ s φ → φ x = 0)
    (ht : log (rootDiscr K) + 2 + 4 * (log (finrank ℚ K) + card κ) ≤ s + t) :
    x ∈ span F {u | N.IsShort t u} := by
  obtain ⟨m, ne, mem⟩ := N.exists_zsmul_mem_lattice x
  let g : N.lattice := ⟨m • x, mem⟩
  let D := exp (log (finrank ℚ K) + card κ)
  have rank : finrank ℝ (EuclideanSpace ℂ ((K →+* ℂ) × κ)) = finrank ℚ K * (2 * card κ) := by
    simpa [Embeddings.card, mul_left_comm] using (finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ ((K →+* ℂ) × κ))).symm
  have rank_le : finrank ℝ (EuclideanSpace ℂ ((K →+* ℂ) × κ)) ≤ D := by
    grw [rank, Nat.cast_mul, Nat.cast_mul, Nat.cast_two, two_mul_le_exp, le_exp_log (finrank ℚ K),
      ← exp_add]
  have card_le : card κ ≤ D :=
    rank_le.trans' (mod_cast by nlinarith [finrank_pos (R := ℚ) (M := K)])
  let f := N.conjugates.comp N.lattice.subtype
  let R := exp (s - log (rootDiscr K)) / D
  have dual (c) (small : ‖c‖ ≤ R) (integer : ∀ u, ⟪c, f u⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ))) : ⟪c, f g⟫ = 0 := by
    have norm_le : card κ * ‖c‖ ≤ exp (s - log (rootDiscr K)) := by
      grw [card_le, small, mul_div_cancel₀ _ (by positivity)]
    obtain ⟨φ, short, trace_eq⟩ := N.exists_isFormOfHeightLE_trace_eq_inner integer norm_le
    calc ⟪c, f g⟫ = Algebra.trace ℚ K (φ (m • x)) := (trace_eq _).symm
      _ = 0 := by simp [killed φ short]
  have sum : g ∈ AddSubgroup.closure {u | ‖f u‖ ≤ 3 * (D ^ 3 / R)} :=
    f.mem_closure_of_dual rank_le (by positivity) (by positivity) dual
  have loss_le : 3 * (D ^ 3 / R) ≤ exp t := calc
    _ = (2 + 1) * exp (log (rootDiscr K) - s) * D ^ 4 := by
      rw [← neg_sub, exp_neg]
      simp [R, D, field]
      ring
    _ ≤ exp t := by
      grw [add_one_le_exp, ← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp, Nat.cast_ofNat]
      linarith
  let S := (span F {u | N.IsShort t u}).toAddSubgroup.comap N.lattice.subtype
  have short : {u | ‖f u‖ ≤ 3 * (D ^ 3 / R)} ⊆ S := fun u le ↦
    subset_span (N.isShort_of_norm_conjugates_le u.2 (le.trans loss_le))
  have multiple : m • x ∈ span F {u | N.IsShort t u} := S.closure_le.2 short sum
  rwa [← Int.cast_smul_eq_zsmul F, smul_mem_iff _ (mod_cast ne)] at multiple
theorem mem_span_isShort {W : Type*} [AddCommGroup W] [Module K W] (p : W →ₗ[K] V)
    {T : Submodule K W} {y : W} (hy : y ∈ T)
    (killed : ∀ φ, N.IsFormOfHeightLE (T.map p) s φ → φ (p y) = 0)
    (ht : (card κ + 1) * logDegreeRootDiscr K ≤ s + t) :
    y ∈ span K {u ∈ T | N.IsShort t (p u)} := by
  let q := p.submoduleMap T
  have image : q ⟨y, hy⟩ ∈ span K {u | (N.restrict (T.map p)).IsShort t u} := by
    refine mem_span_isShort_of_le _ K (s := s) (fun φ short ↦ ?_) ?_
    · obtain ⟨φ, rfl⟩ := φ.exists_extend
      apply killed φ
      obtain ⟨β,hf,hb,h⟩ := short
      exact ⟨β,hf,hb,fun w x hx => h w ⟨x,hx⟩ (Submodule.mem_top)⟩
    · grw [← ht, logDegreeRootDiscr]
      nlinarith [log_natCast_nonneg (finrank ℚ K), log_rootDiscr_nonneg K,
        (card κ).cast_nonneg (α := ℝ)]
  rw [← mem_comap, ← span_preimage_eq ⟨0, by simp [IsShort, exp_nonneg]⟩
    fun u _ ↦ p.submoduleMap_surjective T u] at image
  refine span_mono ?_ (apply_mem_span_image_of_mem_span T.subtype image)
  exact Set.image_subset_iff.2 fun u short ↦ ⟨u.2, short⟩
end AdelicNorm
end NumberField
end

-- 59-Lib.NumberField.Approximation.Covering
section
open Module Function Real IsDedekindDomain Submodule Finset
open scoped ComplexConjugate
namespace NumberField
variable {K : Type*} [Field K] [NumberField K] {r : Place K → ℝ}
theorem exists_basis_abs_le_exp (hr : r.HasFiniteSupport) (mem : ∀ w, r w ∈ w.valueGroup)
    (volume : logDegreeRootDiscr K - log (finrank ℚ K) ≤ placeAverage r) :
    ∃ b : Basis (Fin (finrank ℚ K)) ℚ K, ∀ i w, w.abs (b i) ≤ exp (r w) := by
  let N : AdelicNorm K K Unit :=
    { forms _ := .pi fun _ ↦ .id
      side w _ := r w
      injective _ _ _ eq := congrFun eq ()
      finite_range := Set.finite_range_const
      hasFiniteSupport_side := hr.subset fun w ↦ by simp [funext_iff]
      side_mem w _ := mem w }
  let C := log (rootDiscr K) + 2 + 4 * (log (finrank ℚ K) + 1)
  have C_lt : C < placeAverage r := by
    linarith [logDegreeRootDiscr.eq_def K, log_natCast_nonneg (finrank ℚ K)]
  have near (U) : N.MeanLogDistLE U (-placeAverage r) 1 := by
    simpa [N, AdelicNorm.apply_eq] using N.meanLogDistLE_log (x := 1)
  have long (φ) (short : N.IsFormOfHeightLE ⊤ C φ) : φ = 0 := LinearMap.ext_ring <|
    by_contra fun ne ↦ C_lt.not_ge (by simpa using short.add_nonneg (near _) mem_top ne)
  have spans (z) : z ∈ span ℚ {z | N.IsShort 0 z} :=
    N.mem_span_isShort_of_le ℚ (s := C) (fun φ short ↦ by simp [long φ short]) (by simp [C])
  obtain ⟨b, short⟩ := (finBasis ℚ K).exists_forall_mem_of_span_eq_top (eq_top_iff'.2 spans)
  exact ⟨b, fun i w ↦ by simpa using! N.isShort_iff.1 (short i) w ()⟩
section Interval
variable (hr : r.HasFiniteSupport) (mem : ∀ w, r w ∈ w.valueGroup)
  (volume : logDegreeRootDiscr K ≤ placeAverage r)
include hr mem volume
theorem exists_ne_zero_abs_le_exp : ∃ c : K, c ≠ 0 ∧ ∀ w, w.abs c ≤ exp (r w) :=
  have ⟨b, hb⟩ :=
    exists_basis_abs_le_exp hr mem ((sub_le_self _ (log_natCast_nonneg _)).trans volume)
  ⟨b ⟨0, finrank_pos⟩, b.ne_zero _, hb _⟩
omit hr mem volume in
@[simp] theorem Place.arch_mul_mem (w : Place K) (t : ℝ) : w.arch * t ∈ w.valueGroup := by
  cases w <;> simp [Place.valueGroup]
theorem exists_abs_le_and_norm_sub_le {x : (K →+* ℂ) → ℂ}
    (hx : ∀ σ, x (ComplexEmbedding.conjugate σ) = conj (x σ)) :
    ∃ z : K, (∀ v, (Place.finite v).abs z ≤ exp (r (.finite v))) ∧
      ∀ σ : K →+* ℂ, ‖x σ - σ z‖ ≤ exp (r (.infinite (.mk σ))) := by
  have archf := Place.hasFiniteSupport_arch (K := K)
  set d := finrank ℚ K
  have pos : (0 : ℝ) < d := mod_cast finrank_pos
  have large : logDegreeRootDiscr K - log d ≤ placeAverage fun w ↦ r w - w.arch * log d := by
    grw [placeAverage_sub, placeAverage_arch_mul, volume]
  obtain ⟨e, he⟩ := exists_basis_abs_le_exp (by fun_prop) (by simp [sub_mem, mem]) large
  let c (i) := (∑ τ, τ (e.traceDual i) * x τ).re
  have hc (σ) : x σ = ∑ i, c i * σ (e i) := by
    simp [c, sum_re_mul_embedding_eq, hx, -Complex.re_sum]
  refine ⟨∑ i, ⌊c i⌋ * e i, fun v ↦ ?_, fun σ ↦ ?_⟩
  · refine (Place.isNonarchimedean_abs_finite v).abs_sum_le_of_forall_le (exp_nonneg _) fun i _ ↦ ?_
    grw [map_mul, AbsoluteValue.intCast_le_pow_arch, he]
    simp
  have e_le (i) : ‖σ (e i)‖ ≤ exp (r (.infinite (.mk σ))) / d := by
    simpa [exp_sub, exp_log, pos] using he i (.infinite (.mk σ))
  calc _ = ‖∑ i, Int.fract (c i) • σ (e i)‖ := by
        simp [hc, Int.fract, sub_mul, -Int.self_sub_floor]
    _ ≤ ∑ _ : Fin d, 1 * (exp (r (.infinite (.mk σ))) / d) := by
        grw [norm_sum_le, norm_smul_le, e_le,
          (norm_of_nonneg (Int.fract_nonneg _)).le, Int.fract_lt_one]
    _ = _ := by simp [field]
end Interval
variable (K) in
theorem exists_basis_house_le : ∃ b : Basis (Fin (finrank ℚ K)) ℚ K,
    ∀ i, IsIntegral ℤ (b i) ∧ house (b i) ≤ exp (logDegreeRootDiscr K) := by
  have archf := Place.hasFiniteSupport_arch (K := K)
  obtain ⟨b, hb⟩ :=
    exists_basis_abs_le_exp (r := fun w : Place K ↦ w.arch * logDegreeRootDiscr K)
      (by fun_prop) (by simp) (by simp [log_natCast_nonneg])
  exact ⟨b, fun i ↦ isIntegral_and_house_le_iff.2 (hb i)⟩
theorem exists_integer_norm_sub_le {x : (K →+* ℂ) → ℂ}
    (hx : ∀ σ, x (ComplexEmbedding.conjugate σ) = conj (x σ)) :
    ∃ u : 𝓞 K, ∀ σ : K →+* ℂ, ‖x σ - σ u‖ ≤ exp (logDegreeRootDiscr K) := by
  have archf := Place.hasFiniteSupport_arch (K := K)
  obtain ⟨u, integral, near⟩ :=
    exists_abs_le_and_norm_sub_le (r := (·.arch * logDegreeRootDiscr K)) (by fun_prop) (by simp)
      (by simp) hx
  exact ⟨⟨u, Place.isIntegral_iff_abs_finite_le_one.2 (by simpa using integral)⟩,
    by simpa using! near⟩
end NumberField
end

-- 60-Lib.NumberField.Approximation.Strong
section
open Module Function Real IsDedekindDomain
namespace NumberField
variable {K : Type*} [Field K] [NumberField K] {r : Place K → ℝ}
theorem exists_abs_sub_le_exp (hr : r.HasFiniteSupport) (mem : ∀ w, r w ∈ w.valueGroup)
    (volume : logDegreeRootDiscr K ≤ placeAverage r) {a : Place K → K}
    (integral : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in .cofinite, a (.finite v) ∈ v.valuationRing) :
    ∃ z : K, ∀ w : Place K, w.abs (z - a w) ≤ exp (r w) := by
  obtain ⟨n, steps, hn⟩ := exists_forall_eq_mul_valueGroupStep hr mem
  obtain ⟨b, hb⟩ : ∃ b, ∀ v, (Place.finite v).abs (b - a (.finite v)) ≤ exp (r (.finite v)) := by
    simpa only [hn, Place.abs_finite_le_exp_mul_valueGroupStep_iff] using!
      HeightOneSpectrum.exists_valuation_sub_le steps integral
  obtain ⟨u, small, near⟩ := exists_abs_le_and_norm_sub_le hr mem volume
    (x := fun σ ↦ σ (a (.infinite (.mk σ)) - b)) (by simp [InfinitePlace.mk_conjugate_eq])
  refine ⟨b + u, Place.rec (fun w ↦ ?_) fun v ↦ ?_⟩
  · simpa [← w.norm_embedding_eq, sub_sub, norm_sub_rev] using near w.embedding
  · rw [add_sub_right_comm]
    exact (Place.isNonarchimedean_abs_finite v).abs_add_le (hb v) (small v)
theorem exists_ne_zero_abs_le_of_truncatedCount_le {f : Place K → ℝ}
    {T : Set (HeightOneSpectrum (𝓞 K))}
    (hT : T.Finite) (mem : ∀ v ∉ T, f (.finite v) ∈ (Place.finite v).valueGroup)
    (le : truncatedCount T + logDegreeRootDiscr K ≤ placeAverage f)
    (hf : HasFiniteSupport f := by fun_prop) : ∃ c : K, c ≠ 0 ∧ ∀ w, w.abs c ≤ exp (f w) := by
  let loss := (Place.finite '' T).indicator Place.valueGroupStep
  have round (w : Place K) : ∃ r ∈ w.valueGroup, f w - loss w ≤ r ∧ r ≤ f w := by
    obtain w | v := w
    · exact ⟨f (.infinite w), trivial, by simp [loss]⟩
    by_cases hv : v ∈ T
    · obtain ⟨n, le, lt⟩ :=
        (existsUnique_zsmul_near_of_pos (Place.valueGroupStep_finite_pos v) (f (.finite v))).exists
      exact ⟨_, ⟨n, rfl⟩, by simpa [loss, hv, add_mul] using lt.le, le⟩
    · exact ⟨_, mem v hv, by simp [loss, hv]⟩
  choose r r_mem lower upper using round
  have finite_loss : HasFiniteSupport loss := (hT.image _).subset Set.support_indicator_subset
  have finite : HasFiniteSupport r := (hf.union finite_loss).subset fun w ↦ by
    simp only [Set.mem_union, Function.mem_support]
    intro hr
    by_contra! hh
    exact hr (by linarith [hh.1, hh.2, lower w, upper w])
  have volume : logDegreeRootDiscr K ≤ placeAverage r := by
    grw [← placeAverage_mono lower, placeAverage_sub, ← le]
    simp [loss, placeAverage_indicator_valueGroupStep]
  obtain ⟨c, ne, abs_le⟩ := exists_ne_zero_abs_le_exp finite r_mem volume
  exact ⟨c, ne, fun w ↦ by grw [abs_le w, upper]⟩
theorem exists_abs_pow_mul_le {N : ℕ} (hN : N ≠ 0) {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Finite) {ι : Type*} [Finite ι] {x : ι → K} (power : ∀ v ∉ S,
      (N : ℝ)⁻¹ * log (⨆ i, (Place.finite v).abs (x i)) ∈ (Place.finite v).valueGroup) {B : ℝ}
    (hB : absLogHeight x + N * (truncatedCount S + logDegreeRootDiscr K) ≤ B) :
    ∃ c : K, c ≠ 0 ∧ ∀ i (w : Place K), w.abs (c ^ N * x i) ≤ exp (w.arch * B) := by
  have archf := Place.hasFiniteSupport_arch (K := K)
  let r (w : Place K) := (N : ℝ)⁻¹ * (w.arch * B - log (⨆ i, w.abs (x i)))
  have xfin := Place.hasFiniteSupport_log_iSup_abs x
  have average : truncatedCount S + logDegreeRootDiscr K ≤ placeAverage r := by
    rwa [placeAverage_const_mul, placeAverage_sub, placeAverage_arch_mul,
      ← absLogHeight_eq_placeAverage, le_inv_mul_iff₀ (by positivity), le_sub_iff_add_le']
  obtain ⟨c, hc, size⟩ :=
    exists_ne_zero_abs_le_of_truncatedCount_le hS (by simpa [r] using power) average
  refine ⟨c, hc, fun i w ↦ ?_⟩
  grw [map_mul, map_pow, size, w.abs_le_exp_log_iSup x i, ← exp_nat_mul, ← exp_add,
    mul_inv_cancel_left₀ (by positivity), sub_add_cancel]
end NumberField
end

-- 61-Lib.NumberField.Adelic.Minkowski
section
open Module Real Function Submodule Filter Finset Fintype
namespace NumberField.AdelicNorm
variable {K V ι κ : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
    [Fintype ι] [Fintype κ]
  (N : AdelicNorm K V κ)
include N in
theorem finrank_le_card : finrank K V ≤ card κ := by
  simpa using
    LinearMap.finrank_le_finrank_of_injective (N.injective (.infinite (Classical.arbitrary _)))
variable [FiniteDimensional K V]
theorem exists_isShort_height_sub [Nontrivial V] : ∃ (φ : Dual K V) (x : V), φ x ≠ 0 ∧
    N.IsShort (N.height ⊤ - N.height φ.ker + (card κ + 2) * logDegreeRootDiscr K) x := by
  obtain ⟨y, y_ne⟩ := exists_ne (0 : V)
  let A := (N.height ·.ker) '' {φ : Dual K V | φ y ≠ 0}
  let r := placeAverage fun w ↦ log (N w y)
  have bounded (φ : Dual K V) (ne : φ y ≠ 0) :
      N.height ⊤ - (r + finrank K V) ≤ N.height φ.ker := by
    grw [← φ.span_singleton_sup_ker_eq_top ne, sup_comm, N.meanLogDistLE_log.height_le ne,
      φ.ker.finrank_le, add_sub_cancel_right]
  obtain ⟨ψ, ψ_ne⟩ := Projective.exists_dual_ne_zero K y_ne
  obtain ⟨_, ⟨φ, ne, rfl⟩, almost⟩ : ∃ a ∈ A, a < sInf A + 1 :=
    exists_lt_of_csInf_lt ⟨_, ψ, ψ_ne, rfl⟩ (lt_add_one _)
  let s := N.height φ.ker - N.height ⊤ - 1
  have killed (ψ) (short : N.IsFormOfHeightLE ⊤ s ψ) : ψ y = 0 := by_contra fun ne ↦ by
    have kernel_le : N.height ψ.ker ≤ N.height ⊤ + s := by
      simpa using short.height_inf_ker_le N mem_top ne
    linarith [csInf_le (s := A) ⟨_, Set.forall_mem_image.2 bounded⟩ ⟨ψ, ne, rfl⟩]
  have mem : y ∈ span K {x ∈ ⊤ |
      N.IsShort (N.height ⊤ - N.height φ.ker + (card κ + 2) * logDegreeRootDiscr K) x} :=
    N.mem_span_isShort .id mem_top (s := s) (by simpa using killed)
      (by linarith [one_le_logDegreeRootDiscr K])
  obtain ⟨x, ⟨-, hx⟩, outside⟩ := exists_apply_ne_zero_of_mem_span mem φ ne
  exact ⟨φ, x, outside, hx⟩
theorem exists_basis_isShort_sum_le_height (hι : card ι = finrank K V) :
    ∃ (x : Basis ι K V) (t : ι → ℝ), (∀ j, N.IsShort (t j) (x j)) ∧
      ∑ j, t j ≤ N.height ⊤ + (card κ + 1) ^ 2 * logDegreeRootDiscr K := by
  have one_le := one_le_logDegreeRootDiscr K
  have σ := (Fintype.equivFin ι).symm
  generalize card ι = n at *
  suffices ∃ (x : Basis (Fin n) K V) (t : Fin n → ℝ), (∀ j, N.IsShort (t j) (x j)) ∧
      ∑ j, t j ≤ N.height ⊤ + n * (card κ + 2) * logDegreeRootDiscr K by
    obtain ⟨x, t, short, sum_le⟩ := this
    have error_le : (n * (card κ + 2) : ℝ) ≤ (card κ + 1) ^ 2 :=
      mod_cast by grw [hι, N.finrank_le_card]; lia
    grw [error_le] at sum_le
    exact ⟨x.reindex σ, t ∘ σ.symm, by simp [short], (σ.symm.sum_comp t).trans_le sum_le⟩
  clear σ
  induction n generalizing V with
  | zero =>
    have trivial : (⊤ : Submodule K V) = ⊥ := by simp [← Submodule.finrank_eq_zero, ← hι]
    exact ⟨finBasisOfFinrankEq K V hι.symm, 0, nofun, by simp [trivial]⟩
  | succ n ih =>
    have := nontrivial_of_finrank_eq_succ hι.symm
    obtain ⟨φ, y, ne, short⟩ := N.exists_isShort_height_sub
    have rank : finrank K φ.ker + 1 = finrank K V :=
      φ.finrank_ker_add_one_of_ne_zero (DFunLike.ne_iff.2 ⟨y, ne⟩)
    obtain ⟨x, t, x_short, sum_le⟩ := ih (N.restrict φ.ker) (by omega)
    let b := Basis.mkFinCons y x (fun c z hz eq ↦ by simpa [φ.mem_ker.1 hz, ne] using congr(φ $eq))
      fun z ↦ ⟨-(φ z / φ y), by simp [ne]⟩
    refine ⟨b, Fin.cons _ t, Fin.cases (by simpa [b] using short) (by simpa [b] using! x_short), ?_⟩
    grw [Fin.sum_cons, sum_le, height_comap, map_subtype_top, Nat.cast_succ]
    exact le_of_eq (by ring)
end NumberField.AdelicNorm
namespace NumberField
variable {F μ : Type*} [Field F] [NumberField F] [Fintype μ] {Y : Option μ → F}
end NumberField
end


end

section
-- 62-Lib.CommAlg.Submodule.Pow
section
open Set
namespace Submodule
variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
theorem map_homogeneousSubmodule_aeval {ι : Type*} (x : ι → A) (n : ℕ) :
    (MvPolynomial.homogeneousSubmodule ι R n).map (MvPolynomial.aeval x).toLinearMap =
      span R (range x) ^ n := by
  rw [← MvPolynomial.homogeneousSubmodule_one_pow, Submodule.map_pow,
    MvPolynomial.homogeneousSubmodule_one_eq_span_X, map_span, ← Set.range_comp]
  simp [Function.comp_def]
theorem mem_span_range_pow_iff {ι : Type*} {x : ι → A} {n : ℕ} {y : A} :
    y ∈ span R (range x) ^ n ↔
      ∃ F : MvPolynomial ι R, F.IsHomogeneous n ∧ MvPolynomial.aeval x F = y := by
  simp [← map_homogeneousSubmodule_aeval]
end Submodule
end

-- 63-Lib.Polynomial.Divisibility.Relations
section
open MvPolynomial
namespace MvPolynomial
variable {σ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
theorem aeval_optionElim (P : MvPolynomial (Option σ) R) (x : S) (y : σ → S) :
    aeval (fun o ↦ o.elim x y) P = ((optionEquivLeft R σ P).map (aeval y).toRingHom).eval x := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P o hP => cases o <;> simp [hP]
theorem eval₂_optionEquivLeft_rename {ι : Type*} (e : Option σ ≃ ι) (P : MvPolynomial ι R)
    (x : ι → S) : (optionEquivLeft R σ (rename e.symm P)).eval₂ (aeval (x ∘ e ∘ some)).toRingHom
      (x (e none)) = aeval x P := by
  have x_eq : (·.elim (x (e none)) (x ∘ e ∘ some)) ∘ e.symm = x :=
    (e.comp_symm_eq ..).2 (by ext (_ | _) <;> rfl)
  rw [← Polynomial.eval_map, ← aeval_optionElim, aeval_rename, x_eq]
end MvPolynomial
namespace MvPolynomial
open Set
variable {K A ι τ : Type*} [Field K] [CommRing A] [Algebra K A] [IsDomain A] {y : τ → A} {d : ℕ}
end MvPolynomial
namespace AlgebraicIndependent
variable {R A ι τ : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [CommRing A]
  [IsDomain A] [Algebra R A]
omit [IsDomain A] in
theorem aeval_eq_zero_iff_dvd {x : ι → A} {e : Option τ ≃ ι}
    (hx : AlgebraicIndependent R (x ∘ e ∘ some))
    {Q : MvPolynomial ι R} (hQ : Irreducible Q) (root : aeval x Q = 0) (P : MvPolynomial ι R) :
    aeval x P = 0 ↔ Q ∣ P := by
  let φ := (renameEquiv R e.symm).trans (optionEquivLeft R τ)
  have value (P) : (φ P).eval₂ (aeval (x ∘ e ∘ some)).toRingHom (x (e none)) = aeval x P :=
    eval₂_optionEquivLeft_rename e P x
  rw [← value, (hQ.map φ).eval₂_eq_zero_iff_dvd hx ((value Q).trans root), map_dvd_iff]
theorem exists_prime_forall_aeval_eq_zero_iff_dvd {x : ι → A}
    (dependent : ¬ AlgebraicIndependent R x) (e : Option τ ≃ ι)
    (hx : AlgebraicIndependent R (x ∘ e ∘ some)) :
    ∃ Q : MvPolynomial ι R, Prime Q ∧ ∀ P, aeval x P = 0 ↔ Q ∣ P := by
  obtain ⟨Q, root, prime⟩ := (RingHom.ker_isPrime (aeval (R := R) x)).exists_mem_prime_of_ne_bot
    (mt algebraicIndependent_iff_ker_eq_bot.2 dependent)
  exact ⟨Q, prime, hx.aeval_eq_zero_iff_dvd prime.irreducible root⟩
end AlgebraicIndependent
end

-- 64-Lib.CommAlg.WeightedNorm
section
open Finset NNReal
namespace MvPolynomial
variable (R : Type*) {ι : Type*} [SeminormedCommRing R] (r : ι → ℝ≥0)
noncomputable def majorant : RingSeminorm (MvPolynomial ι R) :=
  let N (P : MvPolynomial ι R) : MvPolynomial ι ℝ := .ofCoeff ((AddMonoidAlgebra.coeff P).mapRange norm norm_zero)
  have mono {F G : MvPolynomial ι ℝ} (le : ∀ e, F.coeff e ≤ G.coeff e) :
      eval (fun i ↦ (r i : ℝ)) F ≤ eval (fun i ↦ (r i : ℝ)) G := by
    rw [← sub_nonneg, ← map_sub, eval_eq]
    exact sum_nonneg fun e _ ↦ mul_nonneg (by simpa using le e) (by positivity)
  { toFun P := eval (fun i ↦ (r i : ℝ)) (N P)
    map_zero' := by simp [N]
    neg' P := congrArg _ (by ext e; change ‖(-P).coeff e‖ = ‖P.coeff e‖; simp)
    add_le' P Q := by
      rw [← map_add]
      exact mono fun e ↦ norm_add_le (P.coeff e) (Q.coeff e)
    mul_le' P Q := by
      classical
      rw [← map_mul]
      refine mono fun e ↦ ?_
      rw [coeff_mul]
      change ‖(P * Q).coeff e‖ ≤ ∑ x ∈ antidiagonal e, ‖P.coeff x.1‖ * ‖Q.coeff x.2‖
      grw [coeff_mul, norm_sum_le, norm_mul_le] }
theorem majorant_apply (P : MvPolynomial ι R) :
    majorant R r P = ∑ e ∈ P.support, ‖P.coeff e‖ * e.prod fun i (k : ℕ) ↦ (r i : ℝ) ^ k :=
  (AddMonoidAlgebra.coeff P).sum_mapRange_index (hf := norm_zero) (h := fun e t ↦ t * e.prod _) fun _ ↦ zero_mul _
theorem majorant_monomial (e : ι →₀ ℕ) (a : R) :
    majorant R r (monomial e a) = ‖a‖ * e.prod fun i (k : ℕ) ↦ (r i : ℝ) ^ k := by
  classical
  by_cases zero : a = 0 <;> simp [majorant_apply, support_monomial, zero]
variable (ι) in
noncomputable abbrev length : RingSeminorm (MvPolynomial ι ℤ) := majorant ℤ 1
theorem length_monomial (e : ι →₀ ℕ) (c : ℤ) : length ι (monomial e c) = |(c : ℝ)| := by
  simp [majorant_monomial, Int.norm_eq_abs]
theorem length_C (c : ℤ) : length ι (C c) = |(c : ℝ)| := length_monomial 0 c
theorem abs_coeff_mul_le {R : MvPolynomial ι ℤ} {N : ℝ} (le : ∀ e, |((R.coeff e : ℤ) : ℝ)| ≤ N) (Q e) :
    |(((R * Q).coeff e : ℤ) : ℝ)| ≤ N * length ι Q := by
  classical
  have term (m) (c : ℤ) : |(((R * monomial m c :).coeff e : ℤ) : ℝ)| ≤ N * |(c : ℝ)| := by
    rw [coeff_mul_monomial']
    split_ifs
    · grw [Int.cast_mul, abs_mul, le]
    · simpa using mul_nonneg ((abs_nonneg _).trans (le 0)) (abs_nonneg _)
  conv_lhs => rw [Q.as_sum, mul_sum, coeff_sum, Int.cast_sum]
  grw [abs_sum_le_sum_abs, term, ← mul_sum]
  simp [majorant_apply, Int.norm_eq_abs]
theorem abs_coeff_le_length (P : MvPolynomial ι ℤ) (e) : |((P.coeff e : ℤ) : ℝ)| ≤ length ι P := by
  classical
  simpa using abs_coeff_mul_le (R := 1) (N := 1)
    (by simp [coeff_one, apply_ite abs, ite_le_one]) P e
end MvPolynomial
end

-- 65-Lib.Elimination.Polynomial.Combination
section
open MvPolynomial Set
namespace Size
variable {R R' ι τ : Type*} [CommRing R] [CommRing R'] {S : Set R} {a b : R}
inductive IsSignedMonomialSum (S : Set R) : ℕ → ℕ → R → Prop
  | intCast {N d} (n : ℤ) : n.natAbs ≤ N → IsSignedMonomialSum S N d n
  | add {N N' d a b} : IsSignedMonomialSum S N d a → IsSignedMonomialSum S N' d b →
    IsSignedMonomialSum S (N + N') d (a + b)
  | mul_left {N d x a} : x ∈ S → IsSignedMonomialSum S N d a →
    IsSignedMonomialSum S N (d + 1) (x * a)
namespace IsSignedMonomialSum
variable {N N' d d' : ℕ}
theorem zero : IsSignedMonomialSum S N d 0 := by simpa using intCast 0 N.zero_le
theorem one : IsSignedMonomialSum S 1 d 1 := by simpa using intCast 1 le_rfl
theorem of_mem (ha : a ∈ S) : IsSignedMonomialSum S 1 1 a := by simpa using mul_left ha one
theorem mul (ha : IsSignedMonomialSum S N d a) (hb : IsSignedMonomialSum S N' d' b) :
    IsSignedMonomialSum S (N * N') (d + d') (a * b) := by
  induction ha with
  | intCast n hn =>
    induction hb with
    | intCast m hm => simpa using intCast (S := S) (n * m) (by grw [Int.natAbs_mul, hn, hm])
    | add _ _ ih ih' => simpa [mul_add] using ih.add ih'
    | mul_left hx _ ih => simpa [mul_left_comm, add_assoc] using mul_left hx ih
  | add _ _ ih ih' => simpa [add_mul] using ih.add ih'
  | mul_left hx _ ih => simpa [mul_assoc, add_right_comm] using mul_left hx ih
theorem mono (ha : IsSignedMonomialSum S N d a) (hN : N ≤ N') (hd : d ≤ d') :
    IsSignedMonomialSum S N' d' a := by
  obtain ⟨k, rfl⟩ := exists_add_of_le hN
  obtain ⟨e, rfl⟩ := exists_add_of_le hd
  simpa using (ha.mul one).add zero
theorem neg (ha : IsSignedMonomialSum S N d a) : IsSignedMonomialSum S N d (-a) := by
  simpa using ha.mul (intCast (d := 0) (-1) le_rfl)
theorem sum {I : Finset ι} {n : ι → ℕ} {u : ι → R}
    (hu : ∀ i ∈ I, IsSignedMonomialSum S (n i) d (u i)) :
    IsSignedMonomialSum S (∑ i ∈ I, n i) d (∑ i ∈ I, u i) := by
  induction I using Finset.cons_induction with
  | empty => exact zero
  | cons i I hi ih =>
    rw [Finset.forall_mem_cons] at hu
    simpa only [Finset.sum_cons] using hu.1.add (ih hu.2)
theorem prod {I : Finset ι} {n e : ι → ℕ} {u : ι → R}
    (hu : ∀ i ∈ I, IsSignedMonomialSum S (n i) (e i) (u i)) :
    IsSignedMonomialSum S (∏ i ∈ I, n i) (∑ i ∈ I, e i) (∏ i ∈ I, u i) := by
  induction I using Finset.cons_induction with
  | empty => exact one
  | cons i I hi ih =>
    rw [Finset.forall_mem_cons] at hu
    simpa using hu.1.mul (ih hu.2)
theorem pow (ha : IsSignedMonomialSum S N d a) (n : ℕ) :
    IsSignedMonomialSum S (N ^ n) (n * d) (a ^ n) := by
  simpa using prod (I := .range n) fun _ _ ↦ ha
theorem pow_of_mem (ha : a ∈ S) (n : ℕ) : IsSignedMonomialSum S 1 n (a ^ n) := by
  simpa using (of_mem ha).pow n
theorem pow_mul_map (ha : IsSignedMonomialSum S N d a) {F : Type*} [FunLike F R R']
    [RingHomClass F R R'] (φ : F) {S' : Set R'} {q : R'} (hq : IsSignedMonomialSum S' N' d' q)
    (hS : ∀ x ∈ S, IsSignedMonomialSum S' N' d' (q * φ x)) :
    IsSignedMonomialSum S' (N * N' ^ d) (d * d') (q ^ d * φ a) := by
  induction ha with
  | intCast n hn => simpa [mul_comm] using (hq.pow _).mul (intCast (d := 0) n hn)
  | add _ _ ih ih' => simpa [add_mul, mul_add] using ih.add ih'
  | mul_left hx _ ih =>
    rw [map_mul]
    convert (hS _ hx).mul ih using 1 <;> ring
theorem map_of_degree_one {F : Type*} [FunLike F R R'] [RingHomClass F R R'] (φ : F) {S' : Set R'}
    (hS : ∀ x ∈ S, IsSignedMonomialSum S' 1 1 (φ x)) (ha : IsSignedMonomialSum S N d a) :
    IsSignedMonomialSum S' N d (φ a) := by
  simpa using ha.pow_mul_map φ (one (d := 1)) (by simpa)
theorem mono_left {S' : Set R} (ha : IsSignedMonomialSum S N d a) (le : S ⊆ S') :
    IsSignedMonomialSum S' N d a :=
  ha.map_of_degree_one (RingHom.id R) fun _ hx ↦ of_mem (le hx)
theorem image_iff (φ : R →+* R') {a' : R'} : IsSignedMonomialSum (φ '' S) N d a' ↔
    ∃ a, IsSignedMonomialSum S N d a ∧ φ a = a' := by
  refine ⟨fun ha ↦ ?_, fun ⟨_, ha, eq⟩ ↦
    eq ▸ ha.map_of_degree_one φ fun _ hx ↦ of_mem (mem_image_of_mem φ hx)⟩
  induction ha with
  | intCast n hn => exact ⟨n, intCast n hn, map_intCast φ n⟩
  | add _ _ ih ih' =>
    obtain ⟨⟨a, ha, rfl⟩, b, hb, rfl⟩ := And.intro ih ih'
    exact ⟨a + b, ha.add hb, map_add φ a b⟩
  | mul_left hx _ ih =>
    obtain ⟨⟨x, mem, rfl⟩, a, ha, rfl⟩ := And.intro hx ih
    exact ⟨x * a, mul_left mem ha, map_mul φ x a⟩
theorem mem_of_subset {A : Type*} [SetLike A R] [SubringClass A R] {B : A}
    (ha : IsSignedMonomialSum S N d a) (h : S ⊆ B) : a ∈ B := by
  induction ha with
  | intCast n => exact intCast_mem B n
  | add _ _ ih ih' => exact add_mem ih ih'
  | mul_left hx _ ih => exact mul_mem (h hx) ih
theorem totalDegree_le {P : MvPolynomial τ R}
    (hP : IsSignedMonomialSum (C '' S ∪ range X) N d P) : P.totalDegree ≤ d := by
  induction hP with
  | intCast n => exact (totalDegree_C (n : R)).trans_le (Nat.zero_le _)
  | add _ _ ih ih' => exact (totalDegree_add _ _).trans (max_le ih ih')
  | mul_left hx _ ih =>
    obtain ⟨c, -, rfl⟩ | ⟨i, rfl⟩ := hx
    · grw [totalDegree_mul, totalDegree_C, zero_add, ih, ← le_self_add]
    · grw [totalDegree_mul, (isHomogeneous_X R i).totalDegree_le, ih, add_comm]
theorem map_of_monomial {P : MvPolynomial τ R} (hP : IsSignedMonomialSum (C '' S ∪ range X) N d P)
    (f : MvPolynomial τ R →+ R') {S' : Set R'} (hf : ∀ m {c n k}, IsSignedMonomialSum S n k c →
      k + m.degree ≤ d → IsSignedMonomialSum S' n d' (f (monomial m c))) :
    IsSignedMonomialSum S' N d' (f P) := by
  induction hP generalizing f with
  | intCast n hn => exact hf 0 (intCast n hn) le_rfl
  | add _ _ ih ih' => simpa using (ih f hf).add (ih' f hf)
  | @mul_left _ _ x _ hx _ ih =>
    refine ih (f.comp (.mulLeft x)) fun m c n k hc le ↦ ?_
    show IsSignedMonomialSum S' n d' (f (x * monomial m c))
    obtain ⟨a, ha, rfl⟩ | ⟨i, rfl⟩ := hx
    · simpa [C_mul_monomial] using hf m (mul_left ha hc) (by omega)
    · simpa [X, monomial_mul, add_comm] using
        hf (m + .single i 1) hc (by simpa [← add_assoc])
theorem monomial {c : R} (hc : IsSignedMonomialSum S N d c) (m : τ →₀ ℕ) :
    IsSignedMonomialSum (C '' S ∪ range X) N (d + m.degree) (monomial m c) := by
  rw [monomial_eq, ← mul_one N]
  refine mul (hc.map_of_degree_one C fun x hx ↦ of_mem (.inl ⟨x, hx, rfl⟩)) ?_
  simpa using! prod (I := m.support) fun i _ ↦
    pow_of_mem (mem_union_right _ (mem_range_self i)) (m i)
theorem seminorm_le_mul_pow {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ] (ν : F)
    (one : ν 1 ≤ 1) {M : ℝ} (hM : 1 ≤ M)
    (hS : ∀ c ∈ S, ν c ≤ M) (ha : IsSignedMonomialSum S N d a) : ν a ≤ N * M ^ d := by
  induction ha with
  | intCast n hn =>
    let _ := AddGroupSeminormClass.toSeminormedAddCommGroup ν
    have le : ν n ≤ n.natAbs * ν 1 := by
      simpa [Int.norm_eq_abs] using! norm_zsmul_le n (1 : R)
    grw [le, hn, one, ← one_le_pow₀ hM]
  | add _ _ ih ih' => grw [map_add_le_add, ih, ih', Nat.cast_add, add_mul]
  | mul_left hx _ ih => grw [map_mul_le_mul, hS _ hx, ih, pow_succ', mul_left_comm]
end IsSignedMonomialSum
end Size
end

-- 66-Lib.Growth.Exponential
section
namespace GrowthScale
section Scales
variable (σ : GrowthScale) (s : ℕ)
def exp (b : ℕ) [b.AtLeastTwo] : GrowthScale where
  dim := σ.size
  size s := b ^ σ s
  two_le_dim := σ.two_le
  dim_le_size _ := (Nat.lt_pow_self Nat.AtLeastTwo.one_lt).le
  two_mul_dim_le s := mul_le (σ.two_le s) le_rfl
  size_pow_dim_le s :=
    (pow_mul ..).ge.trans (Nat.pow_le_pow_right (NeZero.pos b) (σ.mul_self_le s))
theorem add_two_le_pow (X : ℕ) : X + 2 ≤ σ.exp (X + 2) s :=
  Nat.le_self_pow (Nat.ne_zero_of_lt (σ.two_le s)) _
end Scales
variable {σ : GrowthScale} {s t a b : ℕ}
end GrowthScale
end

-- 67-Lib.Elimination.Ball
section
open MvPolynomial Set
namespace Size
variable {R R' ι τ : Type*} [CommRing R] [CommRing R']
def smallPolyValues (g : ℕ) (S : Set R) : Set R :=
  {a | IsSignedMonomialSum S (2 ^ g) g a}
noncomputable def smallPolysOver (g : ℕ) (S : Set R) (τ : Type*) : Set (MvPolynomial τ R) :=
  smallPolyValues g (C '' S ∪ range X)
noncomputable abbrev smallUnivariatePolys (g : ℕ) (S : Set R) : Set (Polynomial R) :=
  smallPolyValues g (insert .X (.C '' S))
variable {σ : GrowthScale} {s t g g' : ℕ} {S T : Set R} {a b : R}
theorem map_mem_smallPolyValues {F : Type*} [FunLike F R R'] [RingHomClass F R R'] (φ : F)
    {S' : Set R'}
    (hS : MapsTo φ S S') (ha : a ∈ smallPolyValues g S) : φ a ∈ smallPolyValues g S' :=
  ha.map_of_degree_one φ fun _ hx => .of_mem (hS hx)
theorem smallPolyValues_mono (hg : g ≤ g') (hS : S ⊆ T) :
    smallPolyValues g S ⊆ smallPolyValues g' T := fun _ ha =>
  (ha.mono_left hS).mono (by gcongr; norm_num) hg
theorem image_smallPolyValues (φ : R →+* R') :
    φ '' smallPolyValues g S = smallPolyValues g (φ '' S) :=
  Set.ext fun _ => (IsSignedMonomialSum.image_iff φ).symm
theorem mem_smallPolyValues_iff_exists_aeval {k A τ : Type*} [CommRing k] {S : Set k} [CommRing A]
    [Algebra k A] {t : τ → A} {a : A} : a ∈ smallPolyValues g (algebraMap k A '' S ∪ range t) ↔
      ∃ P ∈ smallPolysOver g S τ, aeval t P = a := by
  have image : algebraMap k A '' S ∪ range t = (aeval t).toRingHom '' (C '' S ∪ range X) := by
    simp [image_union, image_image, ← range_comp, Function.comp_def]
  rw [image, ← image_smallPolyValues]
  rfl
theorem smallPolyValues_subset_subring {A : Type*} [SetLike A R] [SubringClass A R] {B : A}
    (h : S ⊆ B) : smallPolyValues g S ⊆ B := fun _ ha => ha.mem_of_subset h
theorem mem_smallPolyValues_self (hg : 1 ≤ g) (ha : a ∈ S) : a ∈ smallPolyValues g S :=
  (IsSignedMonomialSum.of_mem ha).mono Nat.one_le_two_pow hg
theorem intCast_mem_smallPolyValues {n : ℤ} (hn : n.natAbs ≤ 2 ^ g) :
    (n : R) ∈ smallPolyValues g S :=
  IsSignedMonomialSum.intCast n hn
theorem zero_mem_smallPolyValues : (0 : R) ∈ smallPolyValues g S :=
  IsSignedMonomialSum.zero
theorem one_mem_smallPolyValues : (1 : R) ∈ smallPolyValues g S :=
  IsSignedMonomialSum.one.mono Nat.one_le_two_pow le_rfl
theorem neg_mem_smallPolyValues (ha : a ∈ smallPolyValues g S) : -a ∈ smallPolyValues g S :=
  ha.neg
theorem add_mem_smallPolyValues_of_lt {k : ℕ} (ha : a ∈ smallPolyValues g S)
    (hb : b ∈ smallPolyValues g' S) (lt : max g g' < k) : a + b ∈ smallPolyValues k S :=
  have sum : a + b ∈ smallPolyValues (max g g' + 1) S :=
    ((smallPolyValues_mono le_sup_left .rfl ha).add
      (smallPolyValues_mono le_sup_right .rfl hb)).mono (by omega) (Nat.le_succ _)
  smallPolyValues_mono lt .rfl sum
theorem sub_mem_smallPolyValues_of_lt {k : ℕ} (ha : a ∈ smallPolyValues g S)
    (hb : b ∈ smallPolyValues g' S) (lt : max g g' < k) : a - b ∈ smallPolyValues k S :=
  sub_eq_add_neg a b ▸ add_mem_smallPolyValues_of_lt ha (neg_mem_smallPolyValues hb) lt
theorem mul_mem_smallPolyValues_add (ha : a ∈ smallPolyValues g S)
    (hb : b ∈ smallPolyValues g' S) : a * b ∈ smallPolyValues (g + g') S :=
  (ha.mul hb).mono (pow_add 2 g g').ge le_rfl
theorem sum_mem_smallPolyValues_add {I : Finset ι} {u : ι → R} (hI : I.card ≤ 2 ^ g')
    (hu : ∀ i ∈ I, u i ∈ smallPolyValues g S) : ∑ i ∈ I, u i ∈ smallPolyValues (g' + g) S :=
  (IsSignedMonomialSum.sum hu).mono (by simpa [pow_add] using hI) le_add_self
theorem prod_mem_smallPolyValues_mul {I : Finset ι} {u : ι → R}
    (hu : ∀ i ∈ I, u i ∈ smallPolyValues g S) :
    ∏ i ∈ I, u i ∈ smallPolyValues (I.card * g) S :=
  (IsSignedMonomialSum.prod hu).mono (by simp [pow_mul']) (by simp)
theorem pow_mem_smallPolyValues_mul (ha : a ∈ smallPolyValues g S) (n : ℕ) :
    a ^ n ∈ smallPolyValues (n * g) S :=
  (ha.pow n).mono (pow_mul' 2 n g).ge le_rfl
theorem pow_mul_mem_smallPolyValues {δ : R} (ha : a ∈ smallPolyValues g T)
    (hδ : δ ∈ smallPolyValues g' S) (hT : ∀ u ∈ T, δ * u ∈ smallPolyValues g' S) :
    δ ^ g * a ∈ smallPolyValues (g * (g' + 1)) S :=
  (ha.pow_mul_map (RingHom.id R) hδ hT).mono
    (le_of_eq (by ring)) (Nat.mul_le_mul_left g g'.le_succ)
theorem smallPolyValues_smallPolyValues_subset :
    smallPolyValues g (smallPolyValues g' S) ⊆ smallPolyValues (g * (g' + 1)) S := fun _ ha => by
  simpa using pow_mul_mem_smallPolyValues ha one_mem_smallPolyValues (by simp)
theorem det_mem_smallPolyValues_of_le [Fintype ι] [DecidableEq ι] {M : Matrix ι ι R}
    (hM : ∀ i j, M i j ∈ smallPolyValues g S)
    (le : Fintype.card ι * (g + Fintype.card ι) ≤ g' := by simp) :
    M.det ∈ smallPolyValues g' S := by
  refine smallPolyValues_mono le subset_rfl ?_
  rw [Matrix.det_apply', mul_add, add_comm]
  refine sum_mem_smallPolyValues_add ?_ fun π _ => ?_
  · grw [Finset.card_univ, Fintype.card_perm, Nat.factorial_le_pow, pow_mul, ← Nat.lt_two_pow_self]
  ·
    simpa using mul_mem_smallPolyValues_add (intCast_mem_smallPolyValues (g := 0) (by simp))
      (prod_mem_smallPolyValues_mul (I := .univ) fun i _ => hM (π i) i)
theorem sum_mem_smallPolyValues_add_card {I : Finset ι} {u : ι → R}
    (hu : ∀ i ∈ I, u i ∈ smallPolyValues g S) :
    ∑ i ∈ I, u i ∈ smallPolyValues (g + I.card) S :=
  add_comm g _ ▸ sum_mem_smallPolyValues_add Nat.lt_two_pow_self.le hu
theorem mul_apply_mem_smallPolyValues_add [Fintype ι] {κ : Type*} {M : Matrix κ ι R}
    {N : Matrix ι τ R}
    (hM : ∀ i j, M i j ∈ smallPolyValues g S) (hN : ∀ i j, N i j ∈ smallPolyValues g' S) (i : κ)
    (j : τ) : (M * N) i j ∈ smallPolyValues (g + g' + Fintype.card ι) S :=
  sum_mem_smallPolyValues_add_card fun k _ => mul_mem_smallPolyValues_add (hM i k) (hN k j)
end Size
end

-- 68-Lib.Elimination.Polynomial.Ball
section
open MvPolynomial Set
namespace Size
variable {R R' ι τ : Type*} [CommRing R] [CommRing R'] {σ : GrowthScale} {s t g g' : ℕ}
    {S T : Set R}
  {a b : R} {P : MvPolynomial τ R}
theorem totalDegree_le_of_mem_smallPolysOver (hP : P ∈ smallPolysOver g S τ) :
    P.totalDegree ≤ g :=
  hP.totalDegree_le
theorem smallPolysOver_mono (hg : g ≤ g') (hS : S ⊆ T) :
    smallPolysOver g S τ ⊆ smallPolysOver g' T τ :=
  smallPolyValues_mono hg (by gcongr)
theorem X_mem_smallPolysOver (i : τ) : X i ∈ smallPolysOver 1 S τ :=
  mem_smallPolyValues_self le_rfl (.inr (mem_range_self i))
theorem X_pow_mem_smallPolysOver (i : τ) (m : ℕ) : X i ^ m ∈ smallPolysOver m S τ := by
  simpa using! pow_mem_smallPolyValues_mul (X_mem_smallPolysOver i) m
theorem C_mem_smallPolyValues (ha : a ∈ smallPolyValues g S) :
    (C a : MvPolynomial τ R) ∈ smallPolyValues g (C '' S ∪ range X) :=
  map_mem_smallPolyValues C (fun _ hx => Or.inl (mem_image_of_mem _ hx)) ha
theorem weightedHomogeneousComponent_mem_smallPolysOver (hP : P ∈ smallPolysOver g S τ) (w : τ → ℕ)
    (e : ℕ) : weightedHomogeneousComponent w e P ∈ smallPolysOver g S τ :=
  hP.map_of_monomial (weightedHomogeneousComponent w e).toAddMonoidHom fun m c N k hc le ↦ by
    rw [LinearMap.toAddMonoidHom_coe,
      weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w m c rfl)]
    split_ifs
    · exact (hc.monomial m).mono le_rfl le
    · exact .zero
theorem eval_mem_smallPolyValues (hP : P ∈ smallPolysOver g S τ) (x : τ → R) :
    eval x P ∈ smallPolyValues g (S ∪ range x) := by
  simpa using (mem_smallPolyValues_iff_exists_aeval (t := x)).2 ⟨P, hP, rfl⟩
theorem bind₁_mem_smallPolysOver (hP : P ∈ smallPolysOver g S τ) (hg' : 0 < g')
    {u : τ → MvPolynomial ι R}
    (hu : ∀ l, u l ∈ smallPolysOver g' S ι) : bind₁ u P ∈ smallPolysOver (g * (g' + 1)) S ι :=
  have generators : C '' S ∪ range u ⊆ smallPolysOver g' S ι :=
    union_subset (fun _ hc ↦ mem_smallPolyValues_self hg' (.inl hc)) (range_subset_iff.2 hu)
  smallPolyValues_smallPolyValues_subset <| smallPolyValues_mono le_rfl generators <|
    mem_smallPolyValues_iff_exists_aeval.2 ⟨P, hP, rfl⟩
theorem rename_mem_smallPolysOver (hP : P ∈ smallPolysOver g S τ) (f : τ → ι) :
    rename f P ∈ smallPolysOver g S ι :=
  map_mem_smallPolyValues (rename f) (by rintro _ (⟨a, ha, rfl⟩ | ⟨i, rfl⟩) <;> simp [*]) hP
theorem homogenize_mem_smallPolysOver (hP : P ∈ smallPolysOver g S τ) (b : ι) (ν : τ → ι) :
    homogenize b ν g P ∈ smallPolysOver (2 * g) S ι := by
  have component (i) : homogeneousComponent i P ∈ smallPolysOver g S τ :=
    weightedHomogeneousComponent_mem_smallPolysOver hP 1 i
  have term (i) (_ : i ∈ Finset.range (g + 1)) : IsSignedMonomialSum (C '' S ∪ range X)
      (1 * 2 ^ g) (2 * g) (X b ^ (g - i) * rename ν (homogeneousComponent i P)) :=
    ((IsSignedMonomialSum.pow_of_mem (mem_union_right _ (mem_range_self b)) _).mul
      (rename_mem_smallPolysOver (component i) ν)).mono le_rfl (by omega)
  exact (IsSignedMonomialSum.sum term).mono
    (by simpa [two_mul, pow_add] using Nat.lt_two_pow_self) le_rfl
theorem polynomial_C_mem_smallPolyValues (ha : a ∈ smallPolyValues g S) :
    Polynomial.C a ∈ smallUnivariatePolys g S :=
  map_mem_smallPolyValues Polynomial.C (fun _ hx => Or.inr (mem_image_of_mem _ hx)) ha
theorem polynomial_mem_smallPolyValues_of_coeff {P : Polynomial R} {n : ℕ} (deg : P.natDegree ≤ n)
    (hP : ∀ i, P.coeff i ∈ smallPolyValues g S) : P ∈ smallUnivariatePolys (g + 2 * n) S := by
  rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le deg), show g + 2 * n = n + (g + n) by ring]
  refine sum_mem_smallPolyValues_add (by simpa using n.lt_two_pow_self) fun i hi ↦
    mul_mem_smallPolyValues_add (polynomial_C_mem_smallPolyValues (hP i)) ?_
  exact (IsSignedMonomialSum.pow_of_mem (mem_insert ..) i).mono Nat.one_le_two_pow
    (Finset.mem_range_succ_iff.1 hi)
end Size
end

-- 69-Lib.NumberField.Place.LocalError
section
open IsDedekindDomain Real Function
namespace NumberField
variable {F : Type*} [Field F] [NumberField F] {K K' : ℝ} {m m' : Place F → ℝ}
structure IsEffectiveOfDegreeLE (K : ℝ) (m : Place F → ℝ) : Prop where
  hasFiniteSupport : HasFiniteSupport m
  nonneg : ∀ w, 0 ≤ m w
  placeAverage_le : placeAverage m ≤ K
theorem IsEffectiveOfDegreeLE.add (h : IsEffectiveOfDegreeLE K m)
    (h' : IsEffectiveOfDegreeLE K' m') : IsEffectiveOfDegreeLE (K + K') (m + m') where
  hasFiniteSupport := h.hasFiniteSupport.add h'.hasFiniteSupport
  nonneg w := add_nonneg (h.nonneg w) (h'.nonneg w)
  placeAverage_le := (placeAverage_add h.hasFiniteSupport h'.hasFiniteSupport).trans_le
    (add_le_add h.placeAverage_le h'.placeAverage_le)
theorem IsEffectiveOfDegreeLE.const_mul (h : IsEffectiveOfDegreeLE K m) {r : ℝ} (hr : 0 ≤ r) :
    IsEffectiveOfDegreeLE (r * K) fun w => r * m w where
  hasFiniteSupport := h.hasFiniteSupport.comp (mul_zero r)
  nonneg w := mul_nonneg hr (h.nonneg w)
  placeAverage_le := by grw [placeAverage_const_mul, h.placeAverage_le]
theorem Place.natCast_pow_arch_le (w : Place F) (n : ℕ) :
    (n : ℝ) ^ w.arch ≤ exp (n * w.arch) := by
  grw [mul_comm, exp_nat_mul, ← add_one_le_exp, ← zero_le_one, add_zero]
theorem isEffectiveOfDegreeLE_arch : IsEffectiveOfDegreeLE 1 fun w : Place F => (w.arch : ℝ) where
  hasFiniteSupport := Place.hasFiniteSupport_arch
  nonneg _ := Nat.cast_nonneg _
  placeAverage_le := placeAverage_arch.le
theorem exists_isEffectiveOfDegreeLE_abs_le {ι : Type*} [Finite ι] (c : ι → F) :
    ∃ m : Place F → ℝ,
      IsEffectiveOfDegreeLE (affineAbsLogHeight c) m ∧ ∀ w i, w.abs (c i) ≤ exp (m w) :=
  ⟨fun w ↦ log⁺ (⨆ i, w.abs (c i)),
    ⟨(Place.hasFiniteSupport_log_iSup_abs c).posLog, fun _ ↦ posLog_nonneg, (affineAbsLogHeight_eq_placeAverage c).ge⟩,
    fun w ↦ w.abs_le_exp_posLog_iSup c⟩
end NumberField
end

-- 70-Lib.Elimination.Arithmetic.HeightBound
section
open Set Height NumberField MvPolynomial
namespace Size
variable {g : ℕ}
theorem abs_le_of_mem_smallPolyValues {K : Type*} [Field K] (w : AbsoluteValue K ℝ) {S : Set K}
    {M : ℝ} (hM : 1 ≤ M) (hS : ∀ c ∈ S, w c ≤ M) {a : K} (ha : a ∈ smallPolyValues g S) :
    w a ≤ (2 ^ g : ℕ) ^ w.arch * M ^ g := by
  suffices ∀ {N d a}, IsSignedMonomialSum S N d a → w a ≤ N ^ w.arch * M ^ d from this ha
  intro N d a ha
  induction ha with
  | @intCast N d n hn =>
    calc w n ≤ n.natAbs ^ w.arch := by grw [← w.apply_natAbs_eq, w.natCast_le_pow_arch]
      _ ≤ N ^ w.arch * M ^ d := by grw [hn, ← one_le_pow₀ hM, mul_one]
  | add _ _ ih ih' => simpa using w.add_le_add_pow_mul ih ih'
  | mul_left hx _ ih => grw [map_mul, hS _ hx, ih, pow_succ', mul_left_comm]
open Real in
theorem abs_le_exp_of_mem_smallPolyValues {K : Type*} [Field K] (w : AbsoluteValue K ℝ)
    {S : Set K} {m : ℝ} (hm : 0 ≤ m) (hS : ∀ c ∈ S, w c ≤ exp m)
    {a : K} (ha : a ∈ smallPolyValues g S) :
    w a ≤ exp (g * (m + w.arch)) := by
  grw [abs_le_of_mem_smallPolyValues w (one_le_exp hm) hS ha, exp_nat_mul, exp_add m,
    ← exp_one_pow, ← exp_one_gt_two]
  simp [mul_pow, mul_comm, ← pow_mul]
open Real in
theorem affineAbsLogHeight_le_of_abs_le_exp {F κ : Type*} [Field F] [NumberField F] [Finite κ]
    {S : Set F} {u : κ → F} (hu : ∀ j, u j ∈ smallPolyValues g S) {B : ℝ} {m : Place F → ℝ}
    (cost : IsEffectiveOfDegreeLE B m) (le : ∀ w, ∀ c ∈ S, w.abs c ≤ exp (m w)) :
    affineAbsLogHeight u ≤ g * (B + 1) := by
  have bound : IsEffectiveOfDegreeLE (g * (B + 1)) fun w ↦ g * (m w + w.arch) :=
    (cost.add isEffectiveOfDegreeLE_arch).const_mul g.cast_nonneg
  have local_le (w : Place F) (j) : w.abs (u j) ≤ exp (g * (m w + w.arch)) :=
    abs_le_exp_of_mem_smallPolyValues w.abs (cost.nonneg w) (le w) (hu j)
  exact (affineAbsLogHeight_le_placeAverage bound.nonneg local_le bound.hasFiniteSupport).trans
    bound.placeAverage_le
section Algebraic
variable {K ι κ : Type*} [Field K] [Finite ι] {c : ι → K} {a : K}
variable [CharZero K]
end Algebraic
end Size
end

-- 71-Lib.NumberField.House.Ball
section
open NumberField Module
noncomputable section
variable {F : Type} [Field F] [NumberField F]
namespace Subring
variable (Λ : Subring (𝓞 F))
def logHouseBall (z : ℝ) : Set (𝓞 F) := {x ∈ Λ | house (x : F) ≤ Real.exp z}
theorem mul_mem_logHouseBall {x y : 𝓞 F} {w z : ℝ} (hx : x ∈ Λ.logHouseBall w)
    (hy : y ∈ Λ.logHouseBall z) :
    x * y ∈ Λ.logHouseBall (w + z) :=
  ⟨mul_mem hx.1 hy.1, (house_mul_le (x : F) y).trans <|
    (mul_le_mul hx.2 hy.2 (house_nonneg _) (Real.exp_nonneg w)).trans_eq (Real.exp_add w z).symm⟩
theorem zero_mem_logHouseBall {z : ℝ} : 0 ∈ Λ.logHouseBall z :=
  ⟨zero_mem _, by simp [house, Real.exp_nonneg]⟩
theorem one_mem_logHouseBall {z : ℝ} (hz : 0 ≤ z) : 1 ∈ Λ.logHouseBall z :=
  ⟨one_mem _, by simpa [house]⟩
theorem logHouseBall_mono {w z : ℝ} (hwz : w ≤ z) : Λ.logHouseBall w ⊆ Λ.logHouseBall z :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans (Real.exp_le_exp.2 hwz)⟩
variable {Λ} {a b : 𝓞 F} {y z : ℝ}
theorem add_mem_logHouseBall (ha : a ∈ Λ.logHouseBall z) (hb : b ∈ Λ.logHouseBall z) :
    a + b ∈ Λ.logHouseBall (z + 1) := by
  refine ⟨add_mem ha.1 hb.1, (house_add_le (a : F) b).trans ?_⟩
  grw [ha.2, hb.2, ← mul_two, Real.exp_one_gt_two, Real.exp_add]
theorem neg_mem_logHouseBall (ha : a ∈ Λ.logHouseBall z) : -a ∈ Λ.logHouseBall z :=
  ⟨neg_mem ha.1, by simpa [house] using ha.2⟩
theorem intCast_mem_logHouseBall_of_le_exp {c : ℤ} (le : |(c : ℝ)| ≤ Real.exp z) :
    ↑c ∈ Λ.logHouseBall z :=
  ⟨intCast_mem _ c, by simpa⟩
theorem natCast_mem_logHouseBall {k : ℕ} (le : k ≤ Real.exp z) : ↑k ∈ Λ.logHouseBall z :=
  mod_cast intCast_mem_logHouseBall_of_le_exp (c := k) (by simpa)
theorem choose_mem_logHouseBall (m k : ℕ) : ↑(m.choose k) ∈ Λ.logHouseBall m := by
  refine natCast_mem_logHouseBall ?_
  grw [← Real.exp_one_pow, ← Real.exp_one_gt_two]
  exact mod_cast m.choose_le_two_pow k
theorem sum_mem_logHouseBall {σ : Type} [Fintype σ] {f : σ → 𝓞 F}
    (mem : ∀ x, f x ∈ Λ.logHouseBall z) (le : Fintype.card σ ≤ Real.exp y) :
    ∑ x, f x ∈ Λ.logHouseBall (z + y) := by
  refine ⟨sum_mem fun x _ => (mem x).1, ?_⟩
  push_cast
  grw [house_sum_le_sum_house, (mem _).2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, le,
    Real.exp_add, mul_comm]
theorem prod_mem_logHouseBall {σ : Type} [Fintype σ] {f : σ → 𝓞 F} {z : σ → ℝ}
    (mem : ∀ x, f x ∈ Λ.logHouseBall (z x)) : ∏ x, f x ∈ Λ.logHouseBall (∑ x, z x) := by
  induction (Finset.univ : Finset σ) using Finset.cons_induction with
  | empty => exact Λ.one_mem_logHouseBall le_rfl
  | cons x I _ ih => simpa using Λ.mul_mem_logHouseBall (mem x) ih
theorem pow_mem_logHouseBall (ha : a ∈ Λ.logHouseBall y) (j : ℕ) :
    a ^ j ∈ Λ.logHouseBall (j * y) := by
  simpa using prod_mem_logHouseBall fun _ : Fin j ↦ ha
theorem exists_intCast_eq (ha : a ∈ logHouseBall ⊥ z) :
    ∃ k : ℤ, |(k : ℝ)| ≤ Real.exp z ∧ k = a := by
  obtain ⟨⟨k, rfl⟩, le⟩ := ha
  exact ⟨k, by simpa using le, rfl⟩
end Subring
end
end

-- 72-Lib.NumberField.House.BallSize
section
open MvPolynomial NumberField Real Size IsDedekindDomain
variable {F : Type} [Field F] [NumberField F] {g : ℕ} {B : ℝ}
namespace Subring
variable {R : Subring (𝓞 F)}
open scoped NumberField.House in
theorem eval_mem_logHouseBall {σ : Type*} {Λ : ℝ} {P : MvPolynomial σ (𝓞 F)} {z : σ → 𝓞 F}
    (hP : P ∈ smallPolysOver g (R.logHouseBall Λ) σ) (hB : 0 ≤ B) (hΛ : Λ ≤ B)
    (hz : ∀ i, z i ∈ R.logHouseBall B) : eval z P ∈ R.logHouseBall (g * (B + 1)) := by
  have mem : eval z P ∈ smallPolyValues g (R.logHouseBall B) := smallPolyValues_mono le_rfl
    (Set.union_subset (R.logHouseBall_mono hΛ) (Set.range_subset_iff.2 hz))
    (eval_mem_smallPolyValues hP z)
  refine ⟨smallPolyValues_subset_subring (Set.sep_subset _ _) mem, ?_⟩
  calc ‖eval z P‖ ≤ (2 ^ g : ℕ) * exp B ^ g :=
        mem.seminorm_le_mul_pow (normRingSeminorm (𝓞 F)) (norm_one (α := 𝓞 F)).le
          (one_le_exp hB) fun _ ↦ And.right
    _ = (exp B * 2) ^ g := by simp [mul_pow, mul_comm]
    _ ≤ exp (g * (B + 1)) := by grw [exp_nat_mul, exp_add, exp_one_gt_two]
end Subring
namespace Size
variable {σ α : Type*} {Λ : ℝ}
theorem abs_le_of_mem_logHouseBall {R : Subring (𝓞 F)} {y : 𝓞 F} (hy : y ∈ R.logHouseBall Λ)
    (w : Place F) : w.abs (y : F) ≤ exp (w.arch * Λ) :=
  isIntegral_and_house_le_iff.1 ⟨y.isIntegral_coe, hy.2⟩ w
theorem absLogHeight₁_aeval_le_of_mem_smallPolysOver [Finite σ] {R : Subring (𝓞 F)} (hΛ : 0 ≤ Λ)
    {P : MvPolynomial σ (𝓞 F)} (hP : P ∈ smallPolysOver g (R.logHouseBall Λ) σ) (x : σ → F) :
    absLogHeight₁ (aeval x P) ≤ g * (affineAbsLogHeight x + (Λ + 1)) := by
  obtain ⟨m, cost, abs_le⟩ := exists_isEffectiveOfDegreeLE_abs_le x
  let S := {a : F | ∀ w : Place F, w.abs a ≤ exp (m w + Λ * w.arch)}
  have mem : aeval x P ∈ smallPolyValues g S := by
    refine map_mem_smallPolyValues (aeval x) ?_ hP
    rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩) w
    · grw [← cost.nonneg w]
      simpa [mul_comm] using abs_le_of_mem_logHouseBall hc w
    · grw [← hΛ]
      simpa using abs_le w i
  have degree : IsEffectiveOfDegreeLE (affineAbsLogHeight x + Λ) fun w ↦ m w + Λ * w.arch := by
    simpa using! cost.add (isEffectiveOfDegreeLE_arch.const_mul hΛ)
  rw [← add_assoc, absLogHeight₁_eq_affineAbsLogHeight]
  exact affineAbsLogHeight_le_of_abs_le_exp (fun _ ↦ mem) degree fun w a ha ↦ ha w
theorem exists_mul_mem_logHouseBall {x : α → F} [Finite α]
    (hB : absLogHeight x + logDegreeRootDiscr F ≤ B) :
    ∃ c ≠ (0 : F), ∀ i, c * x i ∈ algebraMap (𝓞 F) F '' Subring.logHouseBall ⊤ B := by
  obtain ⟨c, hc, abs_le⟩ :
      ∃ c ≠ (0 : F), ∀ i (w : Place F), w.abs (c * x i) ≤ exp (w.arch * B) := by
    simpa using exists_abs_pow_mul_le one_ne_zero Set.finite_empty (x := x) (by simp)
      (by simpa using hB)
  choose integral house_le using fun i ↦ isIntegral_and_house_le_iff.2 (abs_le i)
  exact ⟨c, hc, fun i ↦ ⟨⟨c * x i, integral i⟩, ⟨trivial, house_le i⟩, rfl⟩⟩
end Size
end

-- 73-Lib.Approximation.AdelicBox
section
open Module Real Function Matrix Size
open Subring (logHouseBall)
theorem NumberField.Place.abs_dotProduct_le {F ι : Type} [Field F] [NumberField F] [Fintype ι]
    (w : Place F) {x y : ι → F} {b : ℝ} (le : ∀ l, w.abs (x l) * w.abs (y l) ≤ exp b) :
    w.abs (x ⬝ᵥ y) ≤ exp (b + w.arch * log (Fintype.card ι)) := by
  grw [exp_add, mul_comm, exp_nat_mul, ← le_exp_log]
  exact w.abs.sum_le_card_pow_arch_mul (exp_nonneg b) fun l _ ↦ (map_mul ..).trans_le (le l)
theorem Real.mul_add_log_factorial_le {p m : ℕ} {x : ℝ} (hp : p ≤ m) (one_le : 1 ≤ x) :
    p * x + log p.factorial ≤ (m + 1) ^ 2 * x := by
  grw [log_factorial_le_sq, hp]
  nlinarith [mul_le_mul_of_nonneg_left one_le (sq_nonneg (m : ℝ)), m.cast_nonneg (α := ℝ)]
namespace Subspace
open NumberField
variable {F ι φ : Type} [Field F] [NumberField F] [Fintype ι]
noncomputable abbrev logSize (side : Place F → ι → ℝ) : ℝ := ∑ i, placeAverage (side · i)
variable [DecidableEq ι] {Λ η s : ℝ}
variable (F ι φ Λ) in
structure AdelicBox where
  A : φ → Matrix ι ι (𝓞 F)
  chart : Place F → φ
  side : Place F → ι → ℝ
  det_ne : ∀ c, ((A c).map (algebraMap _ F)).det ≠ 0
  A_mem : ∀ c i l, A c i l ∈ logHouseBall ⊤ Λ
  side_nonneg : ∀ w i, 0 ≤ side w i
  field_le : logDegreeRootDiscr F ≤ Λ
  primes_le : ∃ T, T.Finite ∧ truncatedCount T ≤ Λ ∧ ∀ v ∉ T, side (.finite v) = 0
namespace AdelicBox
variable (B : AdelicBox F ι φ Λ) {Y : Matrix ι ι F} {t : ι → ℝ} {μ : Place F → ℝ} {x y : ι → F}
def frame (c : φ) : Matrix ι ι F := (B.A c).map (algebraMap _ F)
def Fits (μ : Place F → ℝ) (x : ι → F) : Prop :=
  ∀ w i, w.abs ((B.frame (B.chart w) *ᵥ x) i) ≤ exp (B.side w i + μ w)
def IsShort (t : ι → ℝ) (Y : Matrix ι ι F) : Prop := ∀ a, B.Fits (·.arch * t a) (Y.col a)
include B in
theorem one_le : 1 ≤ Λ := (one_le_logDegreeRootDiscr F).trans B.field_le
include B in
theorem bound_nonneg : 0 ≤ Λ := zero_le_one.trans B.one_le
theorem hasFiniteSupport_side (i : ι) : (B.side · i).HasFiniteSupport := by
  obtain ⟨T, finite, -, outside : ∀ v ∉ T, B.side (.finite v) = 0⟩ := B.primes_le
  rw [Place.hasFiniteSupport_iff_comp_finite]
  exact finite.subset (support_subset_iff'.2 fun v hv ↦ by simp [outside v hv])
theorem logSize_nonneg : 0 ≤ logSize B.side :=
  Finset.sum_nonneg fun i _ ↦ placeAverage_nonneg (B.side_nonneg · i)
theorem abs_frame_le (w : Place F) (c i l) : w.abs (B.frame c i l) ≤ exp (w.arch * Λ) :=
  abs_le_of_mem_logHouseBall (B.A_mem c i l) w
theorem det_frame_ne_zero (c : φ) : (B.frame c).det ≠ 0 := B.det_ne c
theorem abs_det_submatrix_le {κ : Type} [Fintype κ] [DecidableEq κ] (le : Fintype.card κ ≤ (Fintype.card ι))
    (w : Place F) (c : φ) (r s : κ → ι) :
    w.abs ((B.frame c).submatrix r s).det ≤ exp (w.arch * (((Fintype.card ι) + 1) ^ 2 * Λ)) :=
  calc _ ≤ exp (w.arch * (Fintype.card κ * Λ + log (Fintype.card κ).factorial)) := by
        simpa [mul_add, mul_left_comm] using
          w.abs.det_le_exp (a := fun _ ↦ w.arch * Λ) (b := 0) (by simp [B.abs_frame_le])
    _ ≤ _ := by grw [mul_add_log_factorial_le le B.one_le]
variable [Fintype φ]
def error (_ : AdelicBox F ι φ Λ) : ℝ := ((Fintype.card φ) + 2) * ((Fintype.card ι) + 1) ^ 2 * Λ
theorem two_mul_le_error : 2 * ((Fintype.card ι) + 1) ^ 2 * Λ ≤ (error B) := by
  grw [error, ← ((Fintype.card φ)).cast_nonneg, zero_add]
  exact B.bound_nonneg
theorem add_log_le_error : Λ + log (Fintype.card ι) ≤ (error B) := by
  grw [log_le_self ((Fintype.card ι)).cast_nonneg, ← B.two_mul_le_error]
  nlinarith [mul_le_mul_of_nonneg_left B.one_le ((Fintype.card ι)).cast_nonneg, sq_nonneg ((Fintype.card ι) : ℝ), B.one_le]
theorem le_error : Λ ≤ (error B) := le_mul_of_one_le_left (by positivity [B.one_le]) (by bound)
theorem error_pos : 0 < (error B) := by linarith [B.one_le, B.le_error]
variable (Y t) in
structure IsMinkowskiBasis : Prop where
  det_ne : Y.det ≠ 0
  short : B.IsShort t Y
  sum_le : logSize B.side + ∑ i, t i ≤ (error B)
theorem exists_abs_cramer_le : ∃ δ : Place F → ℝ, δ.HasFiniteSupport ∧ (∀ w, 0 ≤ δ w) ∧
    placeAverage δ + (Fintype.card ι) * Λ ≤ (error B) ∧ ∀ {Y t μ x}, B.IsShort t Y → B.Fits μ x → ∀ (w : Place F) i,
      w.abs (cramer Y x i) ≤ exp (∑ k, B.side w k + w.arch * (∑ a, t a - t i) + μ w + δ w) := by
  let D (c : φ) := (B.frame c).det⁻¹
  have one_le := B.one_le
  have df := (Place.hasFiniteSupport_log_iSup_abs D).posLog
  have archfin := Place.hasFiniteSupport_arch (K := F)
  refine ⟨fun w ↦ log⁺ (⨆ c, w.abs (D c)) + w.arch * log ((Fintype.card ι)).factorial, by fun_prop,
    fun w ↦ add_nonneg posLog_nonneg (by positivity), ?mean, fun {Y t μ x} short fits w i ↦ ?bound⟩
  case mean =>
    have D_le (c) : absLogHeight₁ (D c) ≤ ((Fintype.card ι) + 1) ^ 2 * Λ :=
      calc _ = absLogHeight₁ (B.frame c).det := absLogHeight₁_inv _
        _ ≤ _ := (absLogHeight₁_le_placeAverage (fun w ↦ by positivity)
          (B.abs_det_submatrix_le le_rfl · c id id)).trans_eq (placeAverage_arch_mul _)
    calc _ = affineAbsLogHeight D + ((Fintype.card ι) * Λ + log ((Fintype.card ι)).factorial) := by
          rw [placeAverage_add, placeAverage_arch_mul, affineAbsLogHeight_eq_placeAverage]
          ring
      _ ≤ (Fintype.card φ) * (((Fintype.card ι) + 1) ^ 2 * Λ) + ((Fintype.card ι) + 1) ^ 2 * Λ := by
          grw [affineAbsLogHeight_le_mul le_rfl D_le, mul_add_log_factorial_le le_rfl one_le]
      _ ≤ ((Fintype.card φ) + 2) * ((Fintype.card ι) + 1) ^ 2 * Λ := by nlinarith
  case bound =>
    let A := B.frame (B.chart w)
    have entry_le (k a) : w.abs ((A * Y.updateCol i x) k a) ≤
        exp (B.side w k + update (w.arch * t ·) i (μ w) a) := by
      obtain rfl | ne := eq_or_ne a i
      · simpa [Matrix.mul_apply] using! fits w k
      · simpa [Matrix.mul_apply, ne] using! short a w k
    calc _ = w.abs (A * Y.updateCol i x).det * w.abs (D (B.chart w)) := by
          rw [← map_mul, det_mul, mul_comm A.det, mul_inv_cancel_right₀ (B.det_frame_ne_zero _)]
          rfl
      _ ≤ exp (∑ k, B.side w k + ∑ a, update (w.arch * t ·) i (μ w) a +
            w.arch * log ((Fintype.card ι)).factorial) * exp (log⁺ (⨆ c, w.abs (D c))) := by
          grw [w.abs.det_le_exp entry_le, w.abs_le_exp_posLog_iSup D]
      _ = _ := by
          simp [← exp_add, Finset.sum_update_of_mem, ← Finset.mul_sum]
          ring
variable {B}
theorem cramer_eq_zero (short : B.IsShort t Y) (fits : B.Fits μ x) (finite : μ.HasFiniteSupport)
    {i : ι} (lt : placeAverage μ + (logSize B.side + ∑ a, t a + (error B)) < t i) : cramer Y x i = 0 := by
  obtain ⟨δ, δ_finite, -, mean_le, cramer_le⟩ := B.exists_abs_cramer_le
  by_contra ne
  have bfin := B.hasFiniteSupport_side
  have archfin := Place.hasFiniteSupport_arch (K := F)
  have nonneg := placeAverage_nonneg_of_abs_le ne (cramer_le short fits · i)
  rw [placeAverage_add, placeAverage_add, placeAverage_add, placeAverage_sum,
    placeAverage_arch_mul] at nonneg
  linarith [show 0 ≤ (Fintype.card ι) * Λ by positivity [B.one_le]]
theorem IsShort.nonneg [Nonempty ι] (short : B.IsShort t Y) (hY : Y.det ≠ 0) :
    0 ≤ logSize B.side + ∑ a, t a + (error B) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  by_contra! neg
  have archfin := Place.hasFiniteSupport_arch (K := F)
  apply hY
  calc Y.det = cramer Y (Y.col i) i := congrArg det (Y.updateCol_eq_self i).symm
    _ = 0 := cramer_eq_zero short (short i) (by fun_prop) (by simpa using neg)
theorem height_le (fits : B.Fits (·.arch * s) y) :
    (y ≠ 0 → absLogHeight y ≤ logSize B.side + (error B) + s) ∧
      (0 ≤ s → affineAbsLogHeight y ≤ logSize B.side + (error B) + s) := by
  have bfin := B.hasFiniteSupport_side
  have archfin := Place.hasFiniteSupport_arch (K := F)
  obtain ⟨δ, δ_finite, δ_nonneg, mean_le, cramer_le⟩ := B.exists_abs_cramer_le
  have one_le := B.one_le
  have units : B.IsShort (fun _ ↦ Λ) 1 := fun a w i ↦ by
    grw [← B.side_nonneg]
    simpa [← Matrix.mul_apply, mulVec, dotProduct] using B.abs_frame_le w _ i a
  let β (w : Place F) := ∑ i, B.side w i + w.arch * ((Fintype.card ι) * Λ) + w.arch * s + δ w
  have local_le (w : Place F) (l) : w.abs (y l) ≤ exp (β w) := by
    have le := cramer_le units fits w l
    grw [sub_le_self _ (by positivity)] at le
    simpa using le
  have average_le : placeAverage β ≤ logSize B.side + (error B) + s := by
    rw [placeAverage_add, placeAverage_add, placeAverage_add, placeAverage_sum,
      placeAverage_arch_mul, placeAverage_arch_mul]
    linarith
  refine ⟨fun ne ↦ (absLogHeight_le_placeAverage ne local_le).trans average_le, fun nonneg ↦ ?_⟩
  have β_nonneg (w) : 0 ≤ β w := by positivity [δ_nonneg w, Finset.sum_nonneg (s := Finset.univ) (fun i _ => B.side_nonneg w i)]
  grw [affineAbsLogHeight_le_placeAverage β_nonneg local_le, average_le]
theorem exists_isMinkowskiBasis (side_mem : ∀ w i, B.side w i ∈ w.valueGroup) :
    ∃ Y t, B.IsMinkowskiBasis Y t := by
  let N : AdelicNorm F (ι → F) ι :=
    { forms w := (B.frame (B.chart w)).toLin'
      side := B.side
      injective _ := mulVec_injective_of_det_ne_zero (B.det_frame_ne_zero _)
      finite_range := (Set.finite_range _).subset <|
        Set.range_comp_subset_range B.chart fun c ↦ (B.frame c).toLin'
      hasFiniteSupport_side := .pi B.hasFiniteSupport_side
      side_mem }
  have archfin := Place.hasFiniteSupport_arch (K := F)
  have bfin := B.hasFiniteSupport_side
  have one_le := B.one_le
  obtain ⟨y, t, short, minkowski : ∑ a, t a ≤ N.height ⊤ + ((Fintype.card ι) + 1) ^ 2 * logDegreeRootDiscr F⟩ :=
    N.exists_basis_isShort_sum_le_height (ι := ι) (by simp)
  have finite := hasFiniteSupport_log_abs_apply (fun c ↦ (B.frame c).det) B.chart
  have log_le (w : Place F) : log (w.abs (B.frame (B.chart w)).det) ≤ w.arch * (((Fintype.card ι) + 1) ^ 2 * Λ) :=
    (log_le_iff_le_exp (w.abs.pos (B.det_ne _))).2 (B.abs_det_submatrix_le le_rfl w _ id id)
  have volume := calc N.height ⊤
    _ = placeAverage fun w ↦ log (w.abs (B.frame (B.chart w)).det) - ∑ i, B.side w i := by
        simp [AdelicNorm.height_top_eq, N]
    _ ≤ ((Fintype.card ι) + 1) ^ 2 * Λ - logSize B.side := by
        grw [placeAverage_sub, placeAverage_sum, placeAverage_mono log_le, placeAverage_arch_mul]
  refine ⟨(Pi.basisFun F ι).toMatrix y, t, ((Pi.basisFun F ι).isUnit_det y).ne_zero,
    fun a ↦ N.isShort_iff.1 (short a), ?_⟩
  calc logSize B.side + ∑ a, t a ≤ 2 * ((Fintype.card ι) + 1) ^ 2 * Λ := by
        grw [minkowski, volume, B.field_le]
        linarith
    _ ≤ (error B) := B.two_mul_le_error
end AdelicBox
variable (F ι φ) in
structure FormSystem where
  frame : φ → Matrix ι ι F
  independent : ∀ c, LinearIndependent F (frame c)
  places : Finset (Place F)
  chart : Place F → φ
namespace FormSystem
variable (S : FormSystem F ι φ) (x : ι → F)
noncomputable abbrev value (w : Place F) (i : ι) : F := S.frame (S.chart w) i ⬝ᵥ x
open Classical in
noncomputable def proximity (w : Place F) (i : ι) : ℝ :=
  if w ∈ S.places then (log (⨆ l, w.abs (x l)) - log (w.abs (S.value x w i)))⁺ else 0
omit [DecidableEq ι] in
theorem le_proximity {w : Place F} (hw : w ∈ S.places) (i : ι) :
    log (⨆ l, w.abs (x l)) - log (w.abs (S.value x w i)) ≤ S.proximity x w i :=
  (le_posPart _).trans_eq (if_pos hw).symm
omit [DecidableEq ι] in
theorem hasFiniteSupport_proximity (i : ι) : (S.proximity x · i).HasFiniteSupport :=
  S.places.finite_toSet.subset fun _ ↦ not_imp_comm.1 fun off ↦ if_neg off
variable (height_le : ∀ c i, affineAbsLogHeight (S.frame c i) ≤ η)
  (data_le : η + logDegreeRootDiscr F ≤ Λ)
include height_le data_le
omit [DecidableEq ι] in
theorem exists_integral_form (f i) : ∃ c ∈ logHouseBall (F := F) ⊤ Λ, (c : F) ≠ 0 ∧
    ∃ a : ι → 𝓞 F, (∀ l, a l ∈ logHouseBall ⊤ Λ) ∧ ∀ l, (a l : F) = c * S.frame f i l := by
  obtain ⟨c, c_ne, mem⟩ :=
    exists_mul_mem_logHouseBall ((add_le_add_left (height_le f i) _).trans data_le)
  obtain ⟨c, c_mem, rfl⟩ := mul_one c ▸ mem none
  choose a a_mem a_eq using fun l ↦ mem (some l)
  exact ⟨c, c_mem, c_ne, a, a_mem, a_eq⟩
theorem exists_box [Fintype φ] (hη : 0 ≤ η)
    (primes_le : truncatedCount {v | .finite v ∈ S.places} ≤ Λ) :
    ∃ (B : AdelicBox F ι φ Λ) (μ : Place F → ℝ), (∀ f i, absLogHeight (B.frame f i) ≤ η) ∧
      (∀ w i, B.side w i ∈ w.valueGroup) ∧
      logSize B.side = ((Fintype.card ι) - 1) * logSize (S.proximity x) ∧ B.Fits μ x ∧ μ.HasFiniteSupport ∧
      placeAverage μ ≤ absLogHeight x - logSize (S.proximity x) + B.error := by
  choose c c_mem c_ne A A_mem A_eq using S.exists_integral_form height_le data_le
  have frame_eq (f) : (of (A f)).map (algebraMap _ F) = of fun i l ↦ c f i * S.frame f i l :=
    Matrix.ext (A_eq f)
  let P (w : Place F) := ∑ i, S.proximity x w i
  have nonneg (w i) : 0 ≤ S.proximity x w i := by simp [proximity, ite_nonneg]
  let B : AdelicBox F ι φ Λ :=
    { A f := of (A f)
      chart := S.chart
      side w i := P w - S.proximity x w i
      det_ne f := by
        rw [frame_eq, det_mul_column]
        exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ ↦ c_ne f i) <| IsUnit.ne_zero <|
          (isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (S.independent f))
      A_mem
      side_nonneg w i := sub_nonneg.2 (Finset.single_le_sum (fun i _ ↦ nonneg w i) (by simp))
      field_le := (le_add_of_nonneg_left (by positivity)).trans data_le
      primes_le := ⟨_, S.places.finite_toSet.preimage fun _ _ _ _ ↦ Place.finite.inj, primes_le,
        by simp +contextual [P, proximity, funext_iff]⟩ }
  have proxfin := S.hasFiniteSupport_proximity x
  have supfin := Place.hasFiniteSupport_log_iSup_abs x
  have archfin := Place.hasFiniteSupport_arch (K := F)
  refine ⟨B, fun w ↦ log (⨆ l, w.abs (x l)) - P w + w.arch * (Λ + log (Fintype.card ι)),
    fun f i ↦ ?frames, fun w i ↦ ?mem, ?volume, fun w i ↦ ?fits, by fun_prop, ?mean⟩
  case frames =>
    rw [AdelicBox.frame, frame_eq]
    calc _ = absLogHeight (S.frame f i) := absLogHeight_const_mul _ (c_ne f i)
      _ ≤ η := (absLogHeight_le_affineAbsLogHeight _).trans (height_le f i)
  case mem =>
    have mem (i) : S.proximity x w i ∈ w.valueGroup := by
      simp [proximity, posPart_def, max_def, ite_mem, sub_mem, w.log_iSup_abs_mem, w.log_abs_mem]
    exact sub_mem (sum_mem fun i _ ↦ mem i) (mem i)
  case volume =>
    have mean_eq (i) : placeAverage (B.side · i) =
        logSize (S.proximity x) - placeAverage (S.proximity x · i) := by
      rw [placeAverage_sub, placeAverage_sum]
    simp [logSize, mean_eq, sub_mul]
  case fits =>
    change w.abs ((B.frame (S.chart w) *ᵥ x) i) ≤ exp (P w - S.proximity x w i + _)
    obtain eq | eq : S.proximity x w i = 0 ∨
        S.proximity x w i = log (⨆ l, w.abs (x l)) - log (w.abs (S.value x w i)) := by
      grind [proximity, posPart_def]
    ·
      calc _ ≤ exp (w.arch * Λ + log (⨆ l, w.abs (x l)) + w.arch * log (Fintype.card ι)) :=
            w.abs_dotProduct_le fun l ↦ by grw [B.abs_frame_le, w.abs_le_exp_log_iSup x l, exp_add]
        _ = _ := by rw [eq]; ring_nf
    ·
      calc _ = w.abs (c (S.chart w) i) * w.abs (S.value x w i) := by
            rw [← map_mul, AdelicBox.frame, frame_eq]
            exact congrArg _ (smul_dotProduct (c _ i : F) (S.frame _ i) x)
        _ ≤ exp (w.arch * (Λ + log (Fintype.card ι))) * exp (log (w.abs (S.value x w i))) := by
            grw [abs_le_of_mem_logHouseBall (c_mem ..), ← le_exp_log,
              ← log_natCast_nonneg, add_zero]
        _ = _ := by rw [eq, ← exp_add]; ring_nf
  case mean =>
    grw [placeAverage_add, placeAverage_sub, placeAverage_sum, placeAverage_arch_mul,
      absLogHeight_eq_placeAverage, B.add_log_le_error]
end FormSystem
end Subspace
end

-- 74-Lib.Combinatorics.CardBound
section
namespace Set
variable {α β : Type*} {s t : Set α} {x y : ℝ}
theorem Finite.exists_range_eq (finite : s.Finite) (nonempty : s.Nonempty) {n : ℕ}
    (le : s.ncard ≤ n) : ∃ t : Fin n → α, range t = s := by
  have := finite.fintype
  obtain ⟨t, onto⟩ : ∃ t : Fin n → s, t.Surjective := Function.exists_surjective_iff.2
    ⟨⟨fun _ ↦ nonempty.to_subtype.some⟩, Function.Embedding.nonempty_of_card_le (by simpa)⟩
  exact ⟨(↑) ∘ t, by simp [onto.range_comp]⟩
end Set
theorem Monotone.exists_gap {ι α : Type*} [Fintype ι] [Preorder α] {u : ℕ → α} (mono : Monotone u)
    (a : ι → α) : ∃ j ≤ Fintype.card ι, ∀ i, a i ≤ u (j + 1) → a i ≤ u j := by
  by_contra! crowded
  choose f new old using fun j : Fin (Fintype.card ι + 1) ↦ crowded j j.is_le
  have injective : f.Injective :=
    .of_lt_imp_ne fun j k lt eq ↦ old k (by grw [← eq, new j, mono lt])
  simpa using Fintype.card_le_of_injective f injective
end

-- 75-Lib.Approximation.Compound
section
open Set Real Matrix Module exteriorPower NumberField
variable {F ι : Type} [Field F] [LinearOrder ι] {p : ℕ}
namespace Set.powersetCard
noncomputable abbrev members (I : powersetCard ι p) : Fin p → ι := ofFinEmbEquiv.symm I
theorem sum_members (I : powersetCard ι p) (f : ι → ℝ) :
    ∑ a, f (members I a) = ∑ i ∈ I.val, f i := by
  rw [← Finset.map_orderEmbOfFin_univ I.val I.prop, Finset.sum_map]
  rfl
def face (S : Fin (p + 1) ↪o ι) (a : Fin (p + 1)) : powersetCard ι p :=
  ofFinEmbEquiv (a.succAboveOrderEmb.trans S)
variable [Fintype ι]
theorem exists_face_eq (J : powersetCard ι p) (lt : p < (Fintype.card ι)) : ∃ S a, face S a = J := by
  obtain ⟨l, -, notMem⟩ := Finset.exists_mem_notMem_of_card_lt_card (J.prop.trans_lt lt)
  let S : Fin (p + 1) ↪o ι := (insert l J.val).orderEmbOfFin (by simp [notMem])
  obtain ⟨a, ha⟩ : l ∈ range S := by simp [S]
  have mem (b) : S (a.succAbove b) ∈ J.val :=
    Finset.mem_of_mem_insert_of_ne (Finset.orderEmbOfFin_mem ..) (by simp [← ha])
  exact ⟨S, a, ofFinEmbEquiv.eq_symm_apply.1 (Finset.orderEmbOfFin_unique' J.prop mem)⟩
omit [LinearOrder ι] in
theorem card_le_two_pow : Fintype.card (powersetCard ι p) ≤ 2 ^ (Fintype.card ι) :=
  (Fintype.card_le_of_injective _ Subtype.val_injective).trans_eq Fintype.card_finset
theorem sum_sum_le {f : ι → ℝ} {c : ℝ} (le : ∑ i, f i ≤ c) (hc : 0 ≤ c) :
    ∑ I : powersetCard ι p, ∑ i ∈ I.val, f i ≤ Fintype.card (powersetCard ι p) * c := by
  let sets := (Finset.univ : Finset ι).powersetCard p
  have card_eq : sets.card = Fintype.card (powersetCard ι p) :=
    (Fintype.card_of_subtype sets (by simp [sets])).symm
  let C := sets.card - ((Fintype.card ι) - 1).choose p
  have C_le : C ≤ Fintype.card (powersetCard ι p) := card_eq ▸ Nat.sub_le ..
  have avoid (i) : {s ∈ sets | i ∉ s} = (Finset.univ.erase i).powersetCard p := by grind
  have count (i) : {s ∈ sets | i ∈ s}.card = C := by
    simp [C, ← sets.card_filter_add_card_filter_not (i ∈ ·), avoid]
  calc _ = ∑ s ∈ sets, ∑ i ∈ s, f i := (sets.sum_subtype (by simp [sets]) (∑ i ∈ ·, f i)).symm
    _ = ∑ i, ∑ s ∈ sets with i ∈ s, f i := Finset.sum_comm' (by simp)
    _ = C * ∑ i, f i := by simp [count, Finset.mul_sum]
    _ ≤ _ := by grw [le, C_le]
theorem sum_add_le_sum {t : ι → ℝ} {μ γ : ℝ} (hγ : 0 ≤ γ) {I K : powersetCard ι p}
    (low : ∀ i ∈ K, t i ≤ μ) (high : ∀ i ∉ K, μ + γ ≤ t i) (ne : I ≠ K) :
    ∑ i ∈ K.val, t i + γ ≤ ∑ i ∈ I.val, t i := by
  obtain ⟨b, mem, notMem⟩ := (exists_mem_notMem_iff_ne I K).1 ne
  let term (i) := (if i ∈ I.val then t i - μ else 0) - if i ∈ K.val then t i - μ else 0
  have le_sub := calc γ ≤ term b := by grind [mem_coe_iff]
    _ ≤ ∑ i, term i := Finset.single_le_sum (by grind [mem_coe_iff]) (Finset.mem_univ b)
    _ = ∑ i ∈ I.val, t i - ∑ i ∈ K.val, t i := by simp [term, card_eq]
  linarith
theorem exists_gap (t : ι → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (s : ℝ) :
    ∃ (p : ℕ) (K : powersetCard ι p), (∀ i ∈ K, t i ≤ s + (Fintype.card ι) * γ) ∧ (∀ i ∉ K, s + γ ≤ t i) ∧
      ∀ I ≠ K, ∑ i ∈ K.val, t i + γ ≤ ∑ i ∈ I.val, t i := by
  obtain ⟨k, hk, gap⟩ : ∃ k ≤ (Fintype.card ι), ∀ i, t i ≤ s + (k + 1 : ℕ) * γ → t i ≤ s + k * γ :=
    ((Nat.mono_cast.mul_const hγ).const_add s).exists_gap t
  let K := ofCard (s := {i | t i ≤ s + k * γ}) rfl
  have mem_iff {i} : i ∈ K ↔ t i ≤ s + k * γ := Finset.mem_filter_univ i
  have high (i) (hi : i ∉ K) : s + k * γ + γ ≤ t i := by grind
  refine ⟨_, K, fun i hi ↦ ?_, fun i hi ↦ ?_, fun I ↦ sum_add_le_sum hγ (fun _ ↦ mem_iff.1) high⟩
  · grw [mem_iff.1 hi, hk]
  · linarith [high i hi, mul_nonneg k.cast_nonneg hγ]
end Set.powersetCard
open Set.powersetCard
namespace Matrix
variable {R : Type} [CommRing R] {A Y : Matrix ι ι F}
variable (p) in
noncomputable def compound (A : Matrix ι ι R) : Matrix (powersetCard ι p) (powersetCard ι p) R :=
  of fun I J ↦ (A.submatrix (members I) (members J)).det
theorem map_compound (f : R →+* F) (A : Matrix ι ι R) :
    (A.compound p).map f = (A.map f).compound p :=
  ext fun _ _ ↦ f.map_det _
theorem sum_compound_face_mul (S : Fin (p + 1) ↪o ι) {K : powersetCard ι p} {k : ι} (mem : k ∈ K) :
    ∑ a, (-1) ^ a.val * Y.compound p (face S a) K * Y (S a) k = 0 := by
  obtain ⟨b, hb⟩ : k ∈ range (members K) := (mem_range_ofFinEmbEquiv_symm_iff_mem K k).2 mem
  calc _ = (Y.submatrix S (Fin.cons k (members K))).det := by
        rw [det_succ_column_zero]
        simp [compound, face, members, mul_right_comm _ (det _)]
        rfl
    _ = 0 := det_zero_of_column_eq b.succ_ne_zero (by simp [hb])
variable [Fintype ι]
theorem compound_eq_toMatrix : A.compound p =
    (exteriorPower.map p A.toLin').toMatrix (((Pi.basisFun F ι)).exteriorPower p) (((Pi.basisFun F ι)).exteriorPower p) := by
  ext I J
  calc _ = (of fun a b ↦ A (members I b) (members J a)).det := (det_transpose _).symm
    _ = _ := by simp [LinearMap.toMatrix_apply, basis_repr_apply, ιMulti_family]
theorem compound_mul : (A * Y).compound p = A.compound p * Y.compound p := by
  simp [compound_eq_toMatrix, map_comp, LinearMap.toMatrix_comp _ (((Pi.basisFun F ι)).exteriorPower p)]
theorem det_compound_ne_zero (hA : A.det ≠ 0) : (A.compound p).det ≠ 0 :=
  det_ne_zero_of_right_inverse <| calc A.compound p * A⁻¹.compound p
    _ = compound p 1 := by rw [← compound_mul, A.mul_nonsing_inv hA.isUnit]
    _ = 1 := by simp [compound_eq_toMatrix, -coe_basis]
variable [NumberField F]
theorem absLogHeight_compound_le {η : ℝ} (one_le : 1 ≤ η) (le : ∀ i, absLogHeight (A i) ≤ η)
    (I : powersetCard ι p) : absLogHeight (A.compound p I) ≤ ((Fintype.card ι) + 1) ^ 2 * η :=
  have hp : p ≤ (Fintype.card ι) := I.prop.symm.trans_le (Finset.card_le_univ _)
  calc _ ≤ p * (η + log p) := by
        simpa using! absLogHeight_det_le fun a ↦
          (absLogHeight_le_of_range_subset (by simp)).trans (le (members I a))
    _ ≤ p * (η + p * 1) := by grw [log_le_self p.cast_nonneg, mul_one]
    _ ≤ (Fintype.card ι) * (η + (Fintype.card ι) * η) := by gcongr
    _ ≤ _ := by nlinarith [((Fintype.card ι)).cast_nonneg (α := ℝ)]
theorem exists_dotProduct_col_eq_zero (hY : Y.det ≠ 0) (K : powersetCard ι p) (lt : p < (Fintype.card ι)) :
    ∃ z ≠ 0, (∀ k ∈ K, z ⬝ᵥ Y.col k = 0) ∧
      absLogHeight z ≤ absLogHeight ((Y.compound p).col K) := by
  obtain ⟨J, ne⟩ : ∃ J, Y.compound p J K ≠ 0 :=
    not_forall.1 (mt (det_eq_zero_of_column_eq_zero K) (det_compound_ne_zero hY))
  obtain ⟨S, a₀, rfl⟩ := exists_face_eq J lt
  let minor (a : Fin (p + 1)) := (-1) ^ a.val * Y.compound p (face S a) K
  let z : ι → F := ∑ a, Pi.single (S a) (minor a)
  have z_eq (a) : z (S a) = minor a := by simp [z, Pi.single_apply]
  refine ⟨z, Function.ne_iff.2 ⟨S a₀, by simpa [z_eq, minor]⟩, fun k mem ↦ ?orthogonal, ?height⟩
  case orthogonal => simpa [z, sum_dotProduct] using sum_compound_face_mul S mem
  case height =>
    suffices absLogHeight (fun i ↦ z i ^ 2) ≤ absLogHeight fun I ↦ Y.compound p I K ^ 2 by
      simpa [absLogHeight_pow] using! this
    refine absLogHeight_le_of_range_subset fun i ↦ ?_
    by_cases! mem : ∃ a, i = S a
    · obtain ⟨a, rfl⟩ := mem
      exact .inr ⟨face S a, by simp [z_eq, minor, mul_pow, pow_right_comm _ _ 2]⟩
    · exact .inl (by simp [z, mem])
end Matrix
namespace Subspace.AdelicBox
variable {φ : Type} [NumberField F] [Fintype ι] {Λ : ℝ} (B : AdelicBox F ι φ Λ)
include B in
theorem le_sq_mul : Λ ≤ ((Fintype.card ι) + 1) ^ 2 * Λ :=
  le_mul_of_one_le_left B.bound_nonneg (one_le_pow₀ (by simp))
variable (p) in
noncomputable def compound : AdelicBox F (powersetCard ι p) φ (((Fintype.card ι) + 1) ^ 2 * Λ) where
  A c := (B.A c).compound p
  chart := B.chart
  side w I := ∑ i ∈ I.val, B.side w i
  det_ne c := by
    rw [map_compound]
    exact det_compound_ne_zero (B.det_ne c)
  A_mem c I J := ⟨trivial, And.right <| isIntegral_and_house_le_iff.2 fun w ↦
    (congrArg w.abs (RingHom.map_det ..)).trans_le <|
      B.abs_det_submatrix_le (by simpa using I.prop.symm.trans_le (Finset.card_le_univ _)) w c ..⟩
  side_nonneg w _ := Finset.sum_nonneg fun i _ ↦ B.side_nonneg w i
  field_le := B.field_le.trans B.le_sq_mul
  primes_le :=
    have ⟨T, finite, count_le, outside⟩ := B.primes_le
    ⟨T, finite, count_le.trans B.le_sq_mul, by simp +contextual [outside, funext_iff]⟩
theorem frame_compound (c : φ) : (B.compound p).frame c = (B.frame c).compound p :=
  map_compound ..
theorem logSize_compound : logSize (B.compound p).side =
    ∑ I : powersetCard ι p, ∑ i ∈ I.val, placeAverage (B.side · i) :=
  Finset.sum_congr rfl fun _ _ ↦ placeAverage_sum (fun i _ => B.hasFiniteSupport_side i)
variable {B} in
theorem IsShort.compound {Y : Matrix ι ι F} {t : ι → ℝ} (short : B.IsShort t Y) :
    (B.compound p).IsShort (fun K ↦ ∑ i ∈ K.val, t i + log p.factorial) (Y.compound p) := by
  intro K w I
  let A := B.frame (B.chart w)
  calc _ = w.abs ((A.compound p * Y.compound p) I K) := by
        rw [← frame_compound]
        rfl
    _ ≤ exp (∑ i, B.side w (members I i) + ∑ a, w.arch * t (members K a) +
          w.arch * log p.factorial) := by
        rw [← compound_mul]
        simpa using! w.abs.det_le_exp fun i a ↦ short (members K a) w (members I i)
    _ = exp (∑ i ∈ I.val, B.side w i + w.arch * (∑ a ∈ K.val, t a + log p.factorial)) := by
        simp [← sum_members, Finset.mul_sum, mul_add, add_assoc]
end Subspace.AdelicBox
end

-- 76-Lib.Approximation.ShortestVector
section
open Set Real Matrix Module Function NumberField
variable {F ι φ σ : Type} [Field F] [NumberField F]
theorem NumberField.absLogHeight_inv_le [Fintype σ] (y : σ → F) :
    absLogHeight (fun s ↦ (y s)⁻¹) ≤ Fintype.card σ * absLogHeight y := by
  obtain rfl | hy := eq_or_ne y 0
  · simp [← Pi.zero_def]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  grw [← absLogHeight_const_mul (fun s ↦ (y s)⁻¹) hj, absLogHeight_le_affineAbsLogHeight]
  simpa [div_eq_mul_inv] using
    affineAbsLogHeight_le_mul le_rfl (absLogHeight₁_div_le_absLogHeight y j) (absLogHeight_nonneg y)
namespace Subspace.AdelicBox
variable [Fintype ι] [DecidableEq ι] [Fintype φ] {Λ η : ℝ} {B : AdelicBox F ι φ Λ}
theorem exists_fits_of_vanishes {s : ℝ} {ω c : ι → F} (fits : B.Fits (·.arch * s) ω)
    (vanishes : ∀ f i, (B.frame f *ᵥ ω) i = 0 → (B.frame f *ᵥ c) i = 0) :
    ∃ μ : Place F → ℝ, B.Fits μ c ∧ μ.HasFiniteSupport ∧
      placeAverage μ ≤ s + (absLogHeight c + (error B) + (Fintype.card φ) * (Fintype.card ι) * (absLogHeight ω + (error B))) := by
  let A : Matrix (φ × ι) ι F := of fun (f, i) ↦ B.frame f i
  have one_le := B.one_le
  have af := Place.hasFiniteSupport_arch (K := F)
  have A_le : affineAbsLogHeight (fun (k, l) ↦ A k l) ≤ Λ :=
    (affineAbsLogHeight_le_placeAverage (fun w ↦ by positivity)
      fun w ((f, i), l) ↦ B.abs_frame_le w f i l).trans_eq (placeAverage_arch_mul Λ)
  have value_le (v) : absLogHeight (A *ᵥ v) ≤ absLogHeight v + (error B) := by
    grw [absLogHeight_mulVec_le, absLogHeight_le_affineAbsLogHeight, A_le]
    linarith [B.add_log_le_error]
  let ratio (k) := (A *ᵥ c) k * ((A *ᵥ ω) k)⁻¹
  have ratio_le : absLogHeight ratio ≤ absLogHeight c + (error B) + (Fintype.card φ) * (Fintype.card ι) * (absLogHeight ω + (error B)) := by
    grw [absLogHeight_mul_le, absLogHeight_inv_le, value_le, value_le]
    simp
  have ratiofin := Place.hasFiniteSupport_log_iSup_abs ratio
  have archfin := Place.hasFiniteSupport_arch (K := F)
  refine ⟨fun w ↦ w.arch * s + log (⨆ k, w.abs (ratio k)), fun w i ↦ ?_, by fun_prop, ?_⟩
  · calc _ = w.abs (ratio (B.chart w, i)) * w.abs ((B.frame (B.chart w) *ᵥ ω) i) := by
          rw [← map_mul, ← div_mul_cancel_of_imp (vanishes _ i), div_eq_mul_inv]
          rfl
      _ ≤ _ := by grw [w.abs_le_exp_log_iSup ratio, fits w i, ← exp_add, add_comm, add_assoc]
  · grw [placeAverage_add, placeAverage_arch_mul, ← absLogHeight_eq_placeAverage, ratio_le]
theorem absLogHeight_le_of_lt (one_le : 1 ≤ η)
    (forms_le : ∀ f i, absLogHeight (B.frame f i) ≤ η) {Y : Matrix ι ι F} {t : ι → ℝ}
    (basis : B.IsMinkowskiBasis Y t) {j : ι}
    (gap : ∀ i ≠ j, t j + (2 * (error B) + ((Fintype.card φ) + 1) * (Fintype.card ι) * (absLogHeight (Y.col j) + (error B))) < t i) :
    absLogHeight (Y.col j) ≤ (Fintype.card ι) ^ 2 * η := by
  obtain ⟨hY, short, sum_le⟩ := basis
  set ω := Y.col j
  have ω_ne : ω ≠ 0 := fun zero ↦ hY (det_eq_zero_of_column_eq_zero j (congrFun zero))
  let rows := of fun k : {k : φ × ι // (B.frame k.1 *ᵥ ω) k.2 = 0} ↦ B.frame k.1.1 k.1.2
  obtain ⟨c, c_ne, kernel, cramer_le⟩ : ∃ c ≠ 0, rows *ᵥ c = 0 ∧ absLogHeight c ≤ (Fintype.card ι) * (η + log (Fintype.card ι)) :=
    rows.exists_ne_zero_mulVec_eq_zero_absLogHeight_le (by positivity) (fun _ ↦ forms_le ..) ω_ne
      (funext (·.2))
  have card_pos : (1 : ℝ) ≤ (Fintype.card ι) := mod_cast Fintype.card_pos_iff.2 ⟨j⟩
  have c_le : absLogHeight c ≤ (Fintype.card ι) ^ 2 * η := by
    grw [cramer_le, log_le_sub_one_of_pos (by positivity), sq, mul_assoc]
    gcongr
    nlinarith
  obtain le | c_small := le_total (absLogHeight ω) (absLogHeight c)
  · exact le.trans c_le
  have add_le : absLogHeight ω + (error B) ≤ (Fintype.card ι) * (absLogHeight ω + (error B)) :=
    le_mul_of_one_le_left (add_nonneg (absLogHeight_nonneg ω) B.error_pos.le) card_pos
  obtain ⟨μ, fits, finite, mean_le⟩ := exists_fits_of_vanishes (short j)
    fun f i zero ↦ congrFun kernel ⟨(f, i), zero⟩
  have zero (i) (ne : i ≠ j) : cramer Y c i = 0 :=
    cramer_eq_zero short fits finite (by linarith [gap i ne])
  have multiple : cramer Y c j • ω = Y.det • c := by
    rw [← mulVec_cramer, mulVec_eq_sum, Fintype.sum_eq_single j (by simp +contextual [zero])]
    simp [ω, col]
  have coeff_ne : cramer Y c j ≠ 0 := left_ne_zero_of_smul (multiple ▸ smul_ne_zero hY c_ne)
  calc _ = absLogHeight (cramer Y c j • ω) := (absLogHeight_const_mul ω coeff_ne).symm
    _ = absLogHeight c := multiple ▸ absLogHeight_const_mul c hY
    _ ≤ _ := c_le
end Subspace.AdelicBox
end


end

section
section
namespace Subspace
abbrev widthBound (N f : ℕ) : ℕ := 5 * (f + 1) * N ^ 2
def heightThreshold (N q X f : ℕ) : ℕ :=
  2 ^ (2 ^ 48 * widthBound N f * X ^ 4 * (max ((q + 1) * N) X).size ^ 3)
theorem heightThreshold_mono {N M q r X f : ℕ} (le : N ≤ M) (hq : q ≤ r) :
    heightThreshold N q X f ≤ heightThreshold M r X f := by
  unfold heightThreshold widthBound
  grw [Nat.size_le_size (max_le_max_right X (by grw [le, hq])), le] <;> norm_num
structure AuxiliaryParameters (N q X : ℕ) where
  lastCoord : ℕ
  eight_le : 8 ≤ X
  lt_exp : 2 * ((q + 1) * N) < Real.exp ((lastCoord + 1) / (5 * X ^ 2))
namespace AuxiliaryParameters
variable {N q X : ℕ} (par : AuxiliaryParameters N q X)
def degreeUnit : ℕ := 64 * ((X + 1) * (q + 1) * (N + 1) * (par.lastCoord + 1))
def clearingExponent : ℕ := (par.degreeUnit + par.lastCoord) * par.degreeUnit
def chartSize : ℕ := par.degreeUnit ^ (par.lastCoord + 4)
abbrev chartDegree : ℕ := par.chartSize ^ 2
theorem degreeUnit_pos : 0 < par.degreeUnit := by unfold degreeUnit; positivity



theorem pow_le_chartSize {i : ℕ} (hi : i ≤ 3) : par.degreeUnit ^ i ≤ par.chartSize :=
  Nat.pow_le_pow_right par.degreeUnit_pos (by omega)
theorem degreeUnit_le_chartSize : par.degreeUnit ≤ par.chartSize :=
  Nat.le_self_pow (by omega) _
theorem exists_chartSize_pow_le (two_le : 2 ≤ N) (eight_le : 8 ≤ X) (q f : ℕ) :
    ∃ par : AuxiliaryParameters N q X,
      par.chartSize ^ (2 ^ 40 * widthBound N f * (par.lastCoord + 1)) ≤
        heightThreshold N q X f := by
  unfold heightThreshold
  set z := (max ((q + 1) * N) X).size
  obtain ⟨lt_two_pow, X_lt⟩ : (q + 1) * N < 2 ^ z ∧ X < 2 ^ z := max_lt_iff.1 (Nat.lt_size_self _)
  have three_le : 3 ≤ z := (Nat.pow_le_pow_iff_right one_lt_two).1 (eight_le.trans X_lt.le)
  obtain ⟨m, hm⟩ : ∃ m, 5 * X ^ 2 * z = m + 1 := Nat.exists_eq_add_one.2 (by positivity)
  let par : AuxiliaryParameters N q X :=
    { lastCoord := m, eight_le
      lt_exp := calc
        (2 * ((q + 1) * N) : ℝ) < 2 ^ (z + 1) := mod_cast by lia
        _ ≤ Real.exp z := Real.le_exp_of_log_le <| by
            grw [Real.log_pow, Real.log_two_lt_d9, Nat.cast_succ]
            linarith [show (3 : ℝ) ≤ z from mod_cast three_le]
        _ = Real.exp ((m + 1) / (5 * X ^ 2)) :=
            congrArg _ (eq_div_of_mul_eq (by positivity) (mod_cast by lia)) }
  have B_le : par.degreeUnit ≤ (2 ^ z) ^ 9 := by
    have z_lt := z.lt_two_pow_self
    set Z := 2 ^ z
    calc par.degreeUnit = 8 * 8 * 5 * z * (q + 1) * (N + 1) * X * X * (X + 1) := by
          rw [degreeUnit, ← hm]
          ring
      _ ≤ Z * Z * Z * Z * Z * Z * Z * Z * Z := by gcongr <;> nlinarith
      _ = Z ^ 9 := by ring
  have le_depth : 9 * (m + 4) ≤ 10 * (m + 1) := by nlinarith [Nat.pow_le_pow_left eight_le 2]
  have Y_le : par.chartSize ≤ 2 ^ (z * (10 * (m + 1))) := by
    grw [chartSize, B_le, ← pow_mul, ← pow_mul, ← le_depth]; norm_num
  refine ⟨par, ?_⟩
  set a := widthBound N f
  calc _ ≤ 2 ^ (z * (10 * (m + 1)) * (2 ^ 40 * a * (m + 1))) := by grw [Y_le, ← pow_mul]
    _ = 2 ^ (250 * 2 ^ 40 * a * X ^ 4 * z ^ 3) := by
        rw [← hm]
        exact congrArg _ (by ring)
    _ ≤ 2 ^ (2 ^ 48 * a * X ^ 4 * z ^ 3) := by grw [show 250 * 2 ^ 40 ≤ 2 ^ 48 by norm_num]; norm_num
end AuxiliaryParameters
theorem mul_le_heightThreshold {N X : ℕ} (two_le : 2 ≤ N) (eight_le : 8 ≤ X) (q f : ℕ) :
    q * X * (64 * (N + q)) ≤ heightThreshold N q X f := by
  obtain ⟨par, le⟩ := AuxiliaryParameters.exists_chartSize_pow_le two_le eight_le q f
  let B := 64 * ((X + 1) * (q + 1) * (N + 1) * (par.lastCoord + 1))
  calc _ ≤ B * B := Nat.mul_le_mul (by lia) (by lia)
    _ = par.degreeUnit ^ 2 := (sq B).symm
    _ ≤ par.chartSize := par.pow_le_chartSize (by omega)
    _ ≤ par.chartSize ^ _ := Nat.le_self_pow (by positivity) _
    _ ≤ _ := le
end Subspace
end
section
open NumberField Module Matrix Real Set Size
namespace Subspace
class HasGap (F : Type) [Field F] [NumberField F] : Prop where
  bound : ∀ {ι φ : Type} [Fintype ι] [DecidableEq ι] [Fintype φ] [Nontrivial ι]
    {Λ J : ℝ} {X : ℕ} (B : AdelicBox F ι φ Λ) (Y : Matrix ι ι F)
    (t : ι → ℝ) (j : ι) (γ : ℝ),
    Y.det ≠ 0 → (∀ l a, absLogHeight₁ (Y l a) ≤ 8 * J) → B.IsShort t Y →
    8 ≤ X → (∀ a, |t a| ≤ J) → 0 ≤ γ → (∀ b ≠ j, t j + γ ≤ t b) →
    heightThreshold (Fintype.card ι) ((Fintype.card φ) + (finrank ℚ F)) X (Fintype.card φ) * Λ ≤ J → logSize B.side ≤ 2 * J →
    (2 * (Fintype.card ι) + 1 / 8) * J ≤ (X + 1) * (γ - logSize B.side - ∑ a, t a) →
    ((Fintype.card φ) + (finrank ℚ F) : ℕ) * X * absLogHeight (Y.col j) ≤ J
variable {F ι φ : Type} [Field F] [NumberField F] [Fintype ι] [Fintype φ] {X : ℕ} {Λ η V γ : ℝ}
theorem add_mul_le_div {N : ℕ} {ε : ℝ} (two_le : 2 ≤ N) (eight_le : 8 ≤ X) (hε : 0 ≤ ε)
    (large : heightThreshold N ((Fintype.card φ) + (finrank ℚ F)) X (Fintype.card φ) * ε ≤ V) : ε + (Fintype.card φ) * ε ≤ V / X := by
  have threshold : ((Fintype.card φ) + 1) * X ≤ heightThreshold N ((Fintype.card φ) + (finrank ℚ F)) X (Fintype.card φ) :=
    calc _ ≤ ((Fintype.card φ) + (finrank ℚ F)) * X * (64 * (N + ((Fintype.card φ) + (finrank ℚ F)))) := by
          grw [← Nat.le_mul_of_pos_right _ (by positivity), ← Nat.succ_le_of_lt finrank_pos]
      _ ≤ _ := mul_le_heightThreshold two_le eight_le ..
  rw [le_div_iff₀ (by positivity)]
  calc _ = (((Fintype.card φ) + 1) * X : ℕ) * ε := by push_cast; ring
    _ ≤ V := by grw [threshold, large]
namespace AdelicBox
section Shortest
variable [DecidableEq ι] {B : AdelicBox F ι φ Λ} {Y : Matrix ι ι F} {t : ι → ℝ}
variable (volume_le : logSize B.side ≤ V) (basis : B.IsMinkowskiBasis Y t)
include volume_le basis
theorem abs_logLength_le (le_V : (error B) ≤ V) (a : ι) : |t a| ≤ 2 * (Fintype.card ι) * V := by
  have lower (b) : -(2 * V) ≤ t b := by
    have height : absLogHeight (Y.col b) ≤ logSize B.side + (error B) + t b :=
      (height_le (basis.short b)).1
        fun eq ↦ basis.det_ne (det_eq_zero_of_column_eq_zero b (congrFun eq))
    linarith [absLogHeight_nonneg (Y.col b)]
  have le_sum : t a + 2 * V ≤ ∑ b, t b + (Fintype.card ι) * (2 * V) :=
    Finset.add_le_sum_add_card_mul (fun b _ ↦ lower b) (Finset.mem_univ a)
  have one_le : (1 : ℝ) ≤ (Fintype.card ι) := mod_cast Fintype.card_pos_iff.2 ⟨a⟩
  exact abs_le.2 ⟨by nlinarith [lower a, B.error_pos],
    by linarith [basis.sum_le, B.error_pos, B.logSize_nonneg]⟩
variable [HasGap F] {j : ι} (eight_le : 8 ≤ X)
  (large : heightThreshold (Fintype.card ι) (Fintype.card φ + finrank ℚ F) X
    (Fintype.card φ) * B.error ≤ V)
  (gap : ∀ i ≠ j, t j + 10 * Fintype.card ι ^ 2 * (V / X) ≤ t i)
include eight_le large gap
theorem mul_absLogHeight_le_of_gap [Nontrivial ι] (ε_le : (error B) ≤ V / X) :
    ((Fintype.card φ) + 1) * absLogHeight (Y.col j) ≤ 2 * (Fintype.card ι) * (V / X) := by
  have two_le : (2 : ℝ) ≤ (Fintype.card ι) := mod_cast Fintype.one_lt_card
  have V_nonneg : 0 ≤ V := B.logSize_nonneg.trans volume_le
  have le_V : (error B) ≤ V := ε_le.trans (div_le_self V_nonneg (mod_cast by lia))
  set J := 2 * (Fintype.card ι) * V with hJ
  have le_J : V ≤ J := le_mul_of_one_le_left V_nonneg (by linarith)
  have t_le (a) : |t a| ≤ J := abs_logLength_le volume_le basis le_V a
  have Y_le (l a) : absLogHeight₁ (Y l a) ≤ 8 * J :=
    have fits : B.Fits (·.arch * J) (Y.col a) := fun w i ↦
      (basis.short a w i).trans (by bound [le_of_abs_le (t_le a)])
    calc _ ≤ affineAbsLogHeight (Y.col a) := absLogHeight₁_le_affineAbsLogHeight (Y.col a) l
      _ ≤ logSize B.side + (error B) + J := (height_le fits).2 (by positivity)
      _ ≤ 8 * J := by linarith
  have threshold : heightThreshold (Fintype.card ι) ((Fintype.card φ) + (finrank ℚ F)) X (Fintype.card φ) * Λ ≤ J := by grw [B.le_error, large, le_J]
  have le_sq : V / X ≤ (Fintype.card ι) ^ 2 * (V / X) := le_mul_of_one_le_left (by positivity) (by nlinarith)
  have volume := calc (2 * (Fintype.card ι) + 1 / 8) * J
    _ ≤ 9 / 2 * (Fintype.card ι) * J := by gcongr; linarith
    _ = X * (9 * (Fintype.card ι) ^ 2 * (V / X)) := by rw [hJ]; field
    _ ≤ (X + 1) * (10 * (Fintype.card ι) ^ 2 * (V / X) - logSize B.side - ∑ a, t a) := by
        gcongr <;> linarith [basis.sum_le]
  have key : ((Fintype.card φ) + (finrank ℚ F) : ℕ) * X * absLogHeight (Y.col j) ≤ J :=
    HasGap.bound B Y t j (10 * (Fintype.card ι) ^ 2 * (V / X)) basis.det_ne Y_le basis.short
      eight_le t_le (by positivity) gap threshold (by linarith) volume
  calc _ ≤ ((Fintype.card φ) + (finrank ℚ F) : ℕ) * absLogHeight (Y.col j) := by
        grw [← Nat.succ_le_of_lt finrank_pos, Nat.cast_succ]
        exact absLogHeight_nonneg _
    _ ≤ J / X := (le_div_iff₀ (by positivity)).2 (by linarith)
    _ = 2 * (Fintype.card ι) * (V / X) := mul_div_assoc ..
theorem absLogHeight_le_of_gap (hη : 1 ≤ η)
    (forms_le : ∀ f i, absLogHeight (B.frame f i) ≤ η) : absLogHeight (Y.col j) ≤ (Fintype.card ι) ^ 2 * η := by
  refine absLogHeight_le_of_lt hη forms_le basis fun i ne ↦ ?_
  have : Nontrivial ι := ⟨i, j, ne⟩
  have two_le : (2 : ℝ) ≤ (Fintype.card ι) := mod_cast Fintype.one_lt_card
  have ε_pos := B.error_pos
  have add_le : (error B) + (Fintype.card φ) * (error B) ≤ V / X := add_mul_le_div Fintype.one_lt_card eight_le ε_pos.le large
  have ε_le : (error B) ≤ V / X := le_of_add_le_of_nonneg_left add_le (by positivity)
  have small : ((Fintype.card φ) + 1) * absLogHeight (Y.col j) ≤ 2 * (Fintype.card ι) * (V / X) :=
    mul_absLogHeight_le_of_gap volume_le basis eight_le large gap ε_le
  have coeff_lt : (2 + (Fintype.card ι) + 2 * (Fintype.card ι) ^ 2 : ℝ) < 10 * (Fintype.card ι) ^ 2 := by nlinarith only [two_le]
  calc _ = t j + (2 * (error B) + (Fintype.card ι) * ((error B) + (Fintype.card φ) * (error B) + ((Fintype.card φ) + 1) * absLogHeight (Y.col j))) := by ring
    _ ≤ t j + (2 * (V / X) + (Fintype.card ι) * (V / X + 2 * (Fintype.card ι) * (V / X))) := by
        grw [small, add_le, ε_le]
    _ = t j + (2 + (Fintype.card ι) + 2 * (Fintype.card ι) ^ 2) * (V / X) := by ring
    _ < t j + 10 * (Fintype.card ι) ^ 2 * (V / X) := by gcongr; exact ε_pos.trans_le ε_le
    _ ≤ t i := gap i ne
end Shortest
variable [LinearOrder ι] {B : AdelicBox F ι φ Λ} {Y : Matrix ι ι F} {t : ι → ℝ} {p : ℕ}
theorem error_compound : (B.compound p).error = ((Fintype.card (powersetCard ι p)) + 1) ^ 2 * (error B) := by
  unfold error
  ring
omit [Fintype φ] in
theorem logSize_compound_le : logSize (B.compound p).side ≤ 2 ^ (Fintype.card ι) * logSize B.side := by
  have nonneg := B.logSize_nonneg
  grw [B.logSize_compound, powersetCard.sum_sum_le le_rfl nonneg, powersetCard.card_le_two_pow,
    Nat.cast_pow, Nat.cast_two]
theorem IsMinkowskiBasis.compound (basis : B.IsMinkowskiBasis Y t) (hp : p ≤ (Fintype.card ι)) :
    (B.compound p).IsMinkowskiBasis (Y.compound p)
      fun I ↦ ∑ i ∈ I.val, t i + log p.factorial := by
  have one_le := B.one_le
  have ε_pos := B.error_pos
  have sum_le : ∑ i, (placeAverage (B.side · i) + t i) ≤ (error B) :=
    Finset.sum_add_distrib.trans_le basis.sum_le
  have factorial_le : log p.factorial ≤ (error B) := by
    grw [log_factorial_le_sq, hp, ← B.two_mul_le_error, ← one_le]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  refine ⟨det_compound_ne_zero basis.det_ne, basis.short.compound, ?_⟩
  calc _ = ∑ I : powersetCard ι p, ∑ i ∈ I.val, (placeAverage (B.side · i) + t i) +
        (Fintype.card (powersetCard ι p)) * log p.factorial := by simp [B.logSize_compound, Finset.sum_add_distrib, add_assoc]
    _ ≤ (Fintype.card (powersetCard ι p)) * (error B) + (Fintype.card (powersetCard ι p)) * (error B) := by grw [powersetCard.sum_sum_le sum_le ε_pos.le, factorial_le]
    _ ≤ ((Fintype.card (powersetCard ι p)) + 1) ^ 2 * (error B) := by linarith [show 0 ≤ ((Fintype.card (powersetCard ι p)) ^ 2 + 1) * (error B) by positivity]
    _ = _ := error_compound.symm
variable [HasGap F] (hη : 1 ≤ η)
  (forms_le : ∀ f i, absLogHeight (B.frame f i) ≤ η) (volume_le : logSize B.side ≤ V)
  (basis : B.IsMinkowskiBasis Y t) (eight_le : 8 ≤ X)
  (large : heightThreshold (2 ^ Fintype.card ι) (Fintype.card φ + finrank ℚ F) X
    (Fintype.card φ) * ((2 ^ Fintype.card ι + 1) ^ 2 * B.error) ≤ V)
  (hγ : 10 * (2 ^ Fintype.card ι) ^ 3 * (V / X) ≤ γ)
include hη forms_le volume_le basis eight_le large hγ
theorem absLogHeight_compound_le_of_gap {K : powersetCard ι p}
    (gap : ∀ I ≠ K, ∑ i ∈ K.val, t i + γ ≤ ∑ i ∈ I.val, t i) :
    absLogHeight ((Y.compound p).col K) ≤ 4 ^ (Fintype.card ι) * ((Fintype.card ι) + 1) ^ 2 * η := by
  have wedges := basis.compound (K.prop.symm.trans_le (Finset.card_le_univ _))
  have ε_pos := B.error_pos
  have V_nonneg := B.logSize_nonneg.trans volume_le
  have compound_volume_le : logSize (B.compound p).side ≤ 2 ^ (Fintype.card ι) * V := by
    grw [logSize_compound_le, volume_le]
  have minors_le (f I) : absLogHeight ((B.compound p).frame f I) ≤ ((Fintype.card ι) + 1) ^ 2 * η := by
    rw [frame_compound]
    exact absLogHeight_compound_le hη (forms_le f) I
  have one_le : 1 ≤ ((Fintype.card ι) + 1) ^ 2 * η := one_le_mul_of_one_le_of_one_le (by bound) hη
  have N_le : (Fintype.card (powersetCard ι p)) ≤ 2 ^ (Fintype.card ι) := powersetCard.card_le_two_pow
  have large' : heightThreshold (Fintype.card (powersetCard ι p)) ((Fintype.card φ) + (finrank ℚ F)) X (Fintype.card φ) * (B.compound p).error ≤ 2 ^ (Fintype.card ι) * V := by
    grw [error_compound, heightThreshold_mono N_le le_rfl, N_le, Nat.cast_pow, Nat.cast_two, large,
      ← one_le_pow₀ one_le_two, one_mul]
  have gap_le : 10 * (Fintype.card (powersetCard ι p)) ^ 2 * (2 ^ (Fintype.card ι) * V / X) ≤ γ := by
    grw [N_le, ← hγ]
    exact le_of_eq (by push_cast; ring)
  calc _ ≤ (Fintype.card (powersetCard ι p)) ^ 2 * (((Fintype.card ι) + 1) ^ 2 * η) :=
        absLogHeight_le_of_gap compound_volume_le wedges eight_le large'
          (fun I ne ↦ by linarith [gap I ne]) one_le minors_le
    _ ≤ (2 ^ (Fintype.card ι) : ℕ) ^ 2 * (((Fintype.card ι) + 1) ^ 2 * η) := by gcongr
    _ = _ := by norm_num [pow_right_comm _ (Fintype.card ι), mul_assoc]
theorem exists_hyperplane [Nonempty ι] {x : ι → F} {μ : Place F → ℝ} {s : ℝ} (fits : B.Fits μ x)
    (finite : μ.HasFiniteSupport) (mean_le : placeAverage μ ≤ s + (error B))
    (room : (Fintype.card ι) * (s + (Fintype.card ι) * γ) + γ ≤ -logSize B.side) :
    ∃ z ≠ 0, z ⬝ᵥ x = 0 ∧ absLogHeight z ≤ 4 ^ (Fintype.card ι) * ((Fintype.card ι) + 1) ^ 2 * η := by
  have ε_pos := B.error_pos
  have ⟨hY, short, sum_le⟩ := basis
  have error_le : 10 * (error B) ≤ γ := by
    have one_le : (1 : ℝ) ≤ 2 ^ (Fintype.card ι) := one_le_pow₀ one_le_two
    have le_div :=
      add_mul_le_div (Nat.le_self_pow Fintype.card_ne_zero 2) eight_le (by positivity) large
    grw [← hγ, ← le_div, ← Nat.cast_nonneg (Fintype.card φ), ← one_le, ← one_le]
    linarith
  obtain ⟨p, K, low, high, gap⟩ := powersetCard.exists_gap t (show 0 ≤ γ by linarith) s
  obtain ⟨i, -, long⟩ : ∃ i ∈ Finset.univ, s + (Fintype.card ι) * γ < t i := by
    refine Finset.exists_lt_of_sum_lt ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [short.nonneg hY]
  have lt : p < (Fintype.card ι) := K.prop.ge.trans_lt (Finset.card_lt_univ_of_notMem (mt (low i) long.not_ge))
  obtain ⟨z, z_ne, orthogonal, z_le⟩ := exists_dotProduct_col_eq_zero hY K lt
  have wedge_le :=
    absLogHeight_compound_le_of_gap hη forms_le volume_le basis eight_le large hγ gap
  refine ⟨z, z_ne, ?_, z_le.trans wedge_le⟩
  have vanish (i) : z ⬝ᵥ Y.col i * cramer Y x i = 0 := by
    by_cases mem : i ∈ K
    · rw [orthogonal i mem, zero_mul]
    · rw [cramer_eq_zero short fits finite (by linarith [high i mem]), mul_zero]
  have eq_zero : z ᵥ* Y ⬝ᵥ cramer Y x = 0 := Finset.sum_eq_zero fun i _ ↦ vanish i
  simpa [← dotProduct_mulVec, mulVec_cramer, hY] using eq_zero
end Subspace.AdelicBox
end
end
section
open NumberField Module Matrix Real
namespace Subspace
def subspaceThreshold (n R d t : ℕ) : ℕ :=
  2 ^ ((16 * (n + R + 1)) ^ (3 * n + 37) * (t + 1) ^ 4 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 3)
namespace FormSystem
private theorem lt_two_pow_of_le_pow_mul {m W k M : ℕ} (pos : 0 < W) (hk : k ≤ W)
    (le : m ≤ W ^ k * M) : m < 2 ^ (2 * W ^ 2 * (Nat.log 2 M + 1)) := by
  set l := Nat.log 2 M + 1
  have length_le : W * W + l ≤ 2 * W ^ 2 * l := by
    nlinarith only [pow_pos pos 2, show 0 < l by omega]
  calc m ≤ (2 ^ W) ^ W * M := by grw [le, ← W.lt_two_pow_self, hk]; omega
    _ < (2 ^ W) ^ W * 2 ^ l := by
        gcongr
        exact Nat.lt_pow_succ_log_self one_lt_two M
    _ ≤ _ := by grw [← pow_mul, ← pow_add, length_le]; norm_num
section Constant
variable {n R d t q X : ℕ} (one_le : 1 ≤ n)
  (hX : X = 10 * (2 ^ n) ^ 3 * n * (n ^ 2 + 1) * (n * (t + 1) + 1))
include one_le hX
private theorem eight_le_invMargin : 8 ≤ X := by
  grw [hX, ← Nat.one_le_two_pow, ← t.zero_le, ← one_le]
  norm_num
private theorem errorRatio_le : (2 ^ n + 1) ^ 2 * ((q + 2) * (n + 1) ^ 2 * (8 * d)) ≤
    heightThreshold (2 ^ n) (q + d) X q := by
  have two_le : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
  calc _ ≤ (2 * 2 ^ n) ^ 2 * ((2 ^ n + (q + d)) * (2 * (n ^ 2 + 1)) * (8 * (q + d))) := by
        gcongr ?_ ^ 2 * (?_ * ?_ * ?_) <;> nlinarith
    _ = (q + d) * (1 * (2 ^ n) ^ 2 * 1 * (n ^ 2 + 1) * 1) * (64 * (2 ^ n + (q + d))) := by ring
    _ ≤ (q + d) * X * (64 * (2 ^ n + (q + d))) := by
        rw [hX]
        gcongr <;> omega
    _ ≤ _ := mul_le_heightThreshold two_le (eight_le_invMargin one_le hX) ..
private theorem heightThreshold_sq_le (hq : q ≤ R ^ n) :
    heightThreshold (2 ^ n) (q + d) X q ^ 2 ≤ subspaceThreshold n R d t := by
  obtain ⟨W, hW⟩ : ∃ W, W = 16 * (n + R + 1) := ⟨_, rfl⟩
  rw [subspaceThreshold, ← hW, heightThreshold, ← pow_mul]
  refine Nat.pow_le_pow_right two_pos ?_
  set l := Nat.log 2 ((d + 1) * (t + 1)) + 1
  set z := (max ((q + d + 1) * 2 ^ n) X).size
  show 2 ^ 48 * (5 * (q + 1) * (2 ^ n) ^ 2) * X ^ 4 * z ^ 3 * 2 ≤
    W ^ (3 * n + 37) * (t + 1) ^ 4 * l ^ 3
  obtain ⟨_, _, _⟩ : 32 ≤ W ∧ 3 * n + 5 ≤ W ∧ 16 * (R + 1) ≤ W := by omega
  clear hW
  have q_lt : q + 1 ≤ (R + 1) ^ n := hq.trans_lt (Nat.pow_lt_pow_left R.lt_add_one (by omega))
  have X_le : X ≤ (2 ^ n) ^ 3 * W ^ 5 * (t + 1) :=
    calc X ≤ W * (2 ^ n) ^ 3 * W * W ^ 2 * (W * (t + 1)) := by
          rw [hX]
          gcongr <;> nlinarith
      _ = _ := by ring
  have frames_lt : (q + d + 1) * 2 ^ n < 2 ^ (2 * W ^ 2 * l) :=
    lt_two_pow_of_le_pow_mul (pos := by omega) (hk := by omega) <|
      calc _ ≤ (q + 1) * (d + 1) * 2 ^ n := by gcongr; nlinarith
        _ ≤ W ^ n * ((d + 1) * (t + 1)) * W ^ n := by
            grw [q_lt, ← t.zero_le]
            gcongr <;> omega
        _ = W ^ (2 * n) * ((d + 1) * (t + 1)) := by ring
  have X_lt : X < 2 ^ (2 * W ^ 2 * l) :=
    lt_two_pow_of_le_pow_mul (k := 3 * n + 5) (pos := by omega) (hk := by omega) <|
      calc X ≤ (W ^ n) ^ 3 * W ^ 5 * ((d + 1) * (t + 1)) := by
            grw [X_le, ← d.zero_le]
            gcongr <;> omega
        _ = _ := by ring
  have z_le : z ≤ 2 * W ^ 2 * l := Nat.size_le.2 (max_lt frames_lt X_lt)
  have powers_le : (q + 1) * (2 ^ n) ^ 14 ≤ W ^ (3 * n) :=
    calc _ ≤ (R + 1) ^ n * (2 ^ 14) ^ n := by grw [q_lt, pow_right_comm]
      _ = (16 * (R + 1) * 32 * 32) ^ n := by rw [← mul_pow]; ring_nf
      _ ≤ (W * W * W) ^ n := by gcongr
      _ = W ^ (3 * n) := by ring
  calc _ ≤ 2 ^ 48 * (5 * (q + 1) * (2 ^ n) ^ 2) * ((2 ^ n) ^ 3 * W ^ 5 * (t + 1)) ^ 4 *
          (2 * W ^ 2 * l) ^ 3 * 2 := by grw [z_le, X_le]
    _ = (q + 1) * (2 ^ n) ^ 14 * (5 * 2 ^ 52 * W ^ 26) * ((t + 1) ^ 4 * l ^ 3) := by ring
    _ ≤ W ^ (3 * n) * (W ^ 11 * W ^ 26) * ((t + 1) ^ 4 * l ^ 3) := by
        grw [powers_le, show 5 * 2 ^ 52 ≤ 32 ^ 11 by norm_num]
        gcongr
    _ = _ := by ring
end Constant
variable {K ι φ : Type} [Field K] [NumberField K] [HasGap K] [Fintype ι]
  [Nonempty ι] [Fintype φ] (S : FormSystem K ι φ) {R : ℕ} {η : ℝ} {x : ι → K}
set_option maxHeartbeats 1200000 in
theorem exists_hyperplane (t : ℕ) (card_le : (Fintype.card φ) ≤ R ^ (Fintype.card ι))
    (height_le : ∀ c i, affineAbsLogHeight (S.frame c i) ≤ η)
    (large : subspaceThreshold (Fintype.card ι) R (finrank ℚ K) t *
      (1 + η + log |(discr K : ℝ)| + truncatedCount {v | .finite v ∈ S.places}) ≤
        logSize (S.proximity x))
    (near : ((Fintype.card ι) + 1 / (t + 1)) * absLogHeight x ≤ logSize (S.proximity x)) :
    ∃ y ≠ 0, y ⬝ᵥ x = 0 ∧ absLogHeight y ≤ 4 ^ (Fintype.card ι) * ((Fintype.card ι) + 1) ^ 2 * (1 + η) := by
  let : LinearOrder ι := .lift' _ (Fintype.equivFin ι).injective
  have hη : 0 ≤ η := (affineAbsLogHeight_nonneg _).trans <|
    height_le (S.chart (.infinite (Classical.arbitrary _))) (Classical.arbitrary _)
  have one_le : (1 : ℝ) ≤ (Fintype.card ι) := mod_cast Fintype.card_pos
  have d_pos : 0 < (finrank ℚ K) := finrank_pos
  have discr_nonneg := log_abs_discr_nonneg K
  have places_nonneg := truncatedCount_nonneg (S := {v | .finite v ∈ S.places})
  set E := 1 + η + log |(discr K : ℝ)| + truncatedCount {v | .finite v ∈ S.places} with hE
  set Λ := 8 * (finrank ℚ K) * E with hΛ
  have E_le : E ≤ Λ := le_mul_of_one_le_left (by linarith) (mod_cast by omega)
  have data_le : η + logDegreeRootDiscr K ≤ Λ := by
    grw [logDegreeRootDiscr_le_mul, hΛ, hE, ← places_nonneg]
    nlinarith [show (1 : ℝ) ≤ (finrank ℚ K) from mod_cast d_pos]
  obtain ⟨B, μ, forms_le, side_mem, volume_eq, fits, finite, mean_le⟩ :=
    S.exists_box x height_le data_le hη (by linarith)
  set V := logSize (S.proximity x)
  have V_nonneg : 0 ≤ V := le_trans (mul_nonneg (Nat.cast_nonneg _) (show 0 ≤ E by linarith)) large
  have volume_le : logSize B.side ≤ (Fintype.card ι) * V := by linarith [volume_eq]
  have rows_le (f i) : absLogHeight (B.frame f i) ≤ 1 + η := by linarith [forms_le f i]
  have one_le_add : 1 ≤ 1 + η := by linarith
  obtain ⟨Y, length, basis⟩ := B.exists_isMinkowskiBasis side_mem
  set γ := V / (((Fintype.card ι) ^ 2 + 1) * ((Fintype.card ι) * (t + 1) + 1)) with hγ
  have room : (Fintype.card ι) * (absLogHeight x - V + (Fintype.card ι) * γ) + γ ≤ -logSize B.side :=
    calc _ ≤ (Fintype.card ι) * (V / ((Fintype.card ι) + 1 / (t + 1)) - V + (Fintype.card ι) * γ) + γ := by
          grw [← (le_div_iff₀' (by positivity)).2 near]
      _ = -(((Fintype.card ι) - 1) * V) := by rw [hγ]; field
      _ = -logSize B.side := by rw [volume_eq]
  set X := 10 * (2 ^ (Fintype.card ι)) ^ 3 * (Fintype.card ι) * ((Fintype.card ι) ^ 2 + 1) * ((Fintype.card ι) * (t + 1) + 1) with hX
  have gap_eq : 10 * (2 ^ (Fintype.card ι)) ^ 3 * ((Fintype.card ι) * V / X) = γ := by
    rw [hγ, hX]
    push_cast
    field
  set T := heightThreshold (2 ^ (Fintype.card ι)) ((Fintype.card φ) + (finrank ℚ K)) X (Fintype.card φ) with hT
  have threshold : T * ((2 ^ (Fintype.card ι) + 1) ^ 2 * B.error) ≤ (Fintype.card ι) * V :=
    have ratio_le : (2 ^ (Fintype.card ι) + 1) ^ 2 * B.error ≤ T * E := by
      grw [hT, ← errorRatio_le Fintype.card_pos hX]
      simp [AdelicBox.error, hΛ, mul_assoc]
    calc _ ≤ (T ^ 2 : ℕ) * E := by grw [ratio_le, sq, Nat.cast_mul, mul_assoc]
      _ ≤ subspaceThreshold (Fintype.card ι) R (finrank ℚ K) t * E := by
          grw [heightThreshold_sq_le Fintype.card_pos hX card_le]
      _ ≤ (Fintype.card ι) * V := by grw [large, ← one_le, one_mul]
  have eight_le : 8 ≤ X := eight_le_invMargin Fintype.card_pos hX
  exact B.exists_hyperplane (s := absLogHeight x - V) one_le_add rows_le volume_le basis eight_le
    (large := threshold) (hγ := gap_eq.le) fits finite mean_le room
end FormSystem
end Subspace
end
section
open NumberField Module Real Height
namespace Subspace
open FormSystem
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {forms : Finset (Fin n → K)}
  {S : Finset (FinitePlace K)} {L : InfinitePlace K → Fin n → Fin n → K}
  {M : FinitePlace K → Fin n → Fin n → K}
variable (forms S L M) in
private structure IsChoice : Prop where
  infinite_mem : ∀ (w : InfinitePlace K) (i : Fin n), L w i ∈ forms
  finite_mem : ∀ v ∈ S, ∀ i, M v i ∈ forms
  infinite_independent : ∀ w : InfinitePlace K, LinearIndependent K (L w)
  finite_independent : ∀ v ∈ S, LinearIndependent K (M v)
namespace IsChoice
variable (choice : IsChoice forms S L M)
open Classical in
private noncomputable def formSystem :
    FormSystem K (Fin n) {f : Fin n → forms // LinearIndependent K fun i ↦ (f i).1} :=
  let atInfinity (w : InfinitePlace K) :=
    Subtype.mk (fun i ↦ ⟨L w i, choice.infinite_mem w i⟩) (choice.infinite_independent w)
  { frame f i := f.1 i
    independent f := f.2
    places := Finset.univ.image .infinite ∪ S.image fun v ↦ .finite v.maximalIdeal
    chart
      | .infinite w => atInfinity w
      | .finite v =>
        if hv : .mk v ∈ S then
          ⟨fun i ↦ ⟨M (.mk v) i, choice.finite_mem _ hv i⟩, choice.finite_independent _ hv⟩
        else atInfinity (Classical.arbitrary _) }
private theorem prod_places (f : Place K → ℝ) :
    ∏ w ∈ choice.formSystem.places, f w =
      (∏ w, f (.infinite w)) * ∏ v ∈ S, f (.finite v.maximalIdeal) := by
  classical
  rw [formSystem, Finset.prod_union (by simp [Finset.disjoint_left]),
    Finset.prod_image (by simp [Set.InjOn]),
    Finset.prod_image (by simp [Set.InjOn, FinitePlace.maximalIdeal_inj])]
private theorem exp_neg_le_prod [NeZero n] {x : Fin n → K} (hx : x ≠ 0)
    (ne_zero : ∀ c i, choice.formSystem.frame c i ⬝ᵥ x ≠ 0) :
    exp (-(finrank ℚ K * logSize (choice.formSystem.proximity x))) ≤
      (∏ w : InfinitePlace K, ∏ i, (w (L w i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
        ∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ x) / ⨆ j, v (x j) := by
  set F := choice.formSystem
  let ρ (w : Place K) (i) := w.abs (F.value x w i) / ⨆ l, w.abs (x l)
  have factor_le (w) (hw : w ∈ F.places) (i) : exp (-F.proximity x w i) ≤ ρ w i := by
    grw [← F.le_proximity x hw, neg_sub, exp_sub, exp_log (w.abs.iSup_apply_pos hx),
      exp_log (w.abs.pos (ne_zero _ i))]
  have mean : finrank ℚ K * logSize (F.proximity x) =
      ∑ w ∈ F.places, w.localDegree * ∑ i, F.proximity x w i := by
    have fp := F.hasFiniteSupport_proximity x
    rw [logSize, ← placeAverage_sum,
      placeAverage_eq_sum (T := F.places) (by simp +contextual [proximity]),
      mul_div_cancel₀ _ (mod_cast finrank_pos.ne')]
  have at_prime (v) (hv : v ∈ S) (i) : ρ (.finite v.maximalIdeal) i ^
      (Place.finite v.maximalIdeal).localDegree = v (M v i ⬝ᵥ x) / ⨆ j, v (x j) := by
    simp [ρ, F, hv, div_pow, Real.iSup_pow, Place.abs_finite_pow_localDegree, value, formSystem,
      FinitePlace.mk_maximalIdeal, dotProduct]
  calc _ = ∏ w ∈ F.places, (∏ i, exp (-F.proximity x w i)) ^ w.localDegree := by
        simp [mean, ← exp_sum, ← exp_nat_mul]
    _ ≤ ∏ w ∈ F.places, (∏ i, ρ w i) ^ w.localDegree := by
        gcongr with w hw i
        exact factor_le w hw i
    _ = _ := by
        simp only [F, prod_places, ← Finset.prod_pow]
        exact congrArg₂ _ rfl (Finset.prod_congr rfl fun v hv ↦ by simp [at_prime v hv])
private theorem truncatedCount_eq : truncatedCount {v | .finite v ∈ choice.formSystem.places} =
    (∑ v ∈ S, log (Ideal.absNorm v.maximalIdeal.asIdeal)) / finrank ℚ K := by
  let primes := S.map ⟨_, FinitePlace.maximalIdeal_injective⟩
  have eq : {v | .finite v ∈ choice.formSystem.places} = primes := by
    simp [formSystem, primes, Set.image]
  rw [eq, truncatedCount_coe, Finset.sum_map]
  rfl
end IsChoice
theorem exists_hyperplane_of_prod_le [HasGap K]
    (infinite_mem : ∀ (w : InfinitePlace K) (i : Fin n), L w i ∈ forms)
    (finite_mem : ∀ v ∈ S, ∀ i, M v i ∈ forms)
    (infinite_independent : ∀ w : InfinitePlace K, LinearIndependent K (L w))
    (finite_independent : ∀ v ∈ S, LinearIndependent K (M v)) {η : ℝ}
    (height_le : ∀ l ∈ forms, affineAbsLogHeight l ≤ η) (t : ℕ) {x : Fin n → K} (hx : x ≠ 0)
    {H : ℝ} (le_H : mulHeight x ≤ H)
    (small : (∏ w : InfinitePlace K, ∏ i, (w (L w i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
      ∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ x) / ⨆ j, v (x j) ≤ H ^ (-(n + 1 / (t + 1)) : ℝ))
    (large : subspaceThreshold n forms.card (finrank ℚ K) t * (1 + η + log |(discr K : ℝ)| +
      (∑ v ∈ S, log (Ideal.absNorm v.maximalIdeal.asIdeal)) / finrank ℚ K) ≤
        log H / finrank ℚ K) :
    ∃ y ≠ 0, y ⬝ᵥ x = 0 ∧ absLogHeight y ≤ 4 ^ n * (n + 1) ^ 2 * (1 + η) := by
  have : NeZero n := ⟨by rintro rfl; exact hx (Subsingleton.elim ..)⟩
  classical
  have choice : IsChoice forms S L M :=
    { infinite_mem, finite_mem, infinite_independent, finite_independent }
  let F := choice.formSystem
  have frame_le (c i) : affineAbsLogHeight (F.frame c i) ≤ η := height_le _ (c.1 i).2
  by_cases! vanishing : ∃ c i, F.frame c i ⬝ᵥ x = 0
  · obtain ⟨c, i, orthogonal⟩ := vanishing
    have one_le : (1 : ℝ) ≤ 4 ^ n * (n + 1) ^ 2 := by bound
    refine ⟨F.frame c i, (F.independent c).ne_zero i, orthogonal,
      (absLogHeight_le_affineAbsLogHeight _).trans ?_⟩
    nlinarith [frame_le c i, affineAbsLogHeight_nonneg (F.frame c i)]
  have d_pos : (0 : ℝ) < finrank ℚ K := mod_cast finrank_pos
  have le_h : absLogHeight x ≤ log H / finrank ℚ K := by
    grw [absLogHeight_eq_logHeight_div_finrank, logHeight_eq_log_mulHeight, le_H]
  rw [rpow_def_of_pos ((mulHeight_pos x).trans_le le_H), ← mul_div_cancel₀ (log H) d_pos.ne']
    at small
  set h := log H / finrank ℚ K
  have near : (n + 1 / (t + 1)) * h ≤ logSize (F.proximity x) :=
    le_of_mul_le_mul_left
      (by linarith [exp_le_exp.1 ((choice.exp_neg_le_prod hx vanishing).trans small)]) d_pos
  have high := calc subspaceThreshold n forms.card (finrank ℚ K) t *
        (1 + η + log |(discr K : ℝ)| + truncatedCount {v | .finite v ∈ F.places})
    _ ≤ h := by rwa [choice.truncatedCount_eq]
    _ ≤ (n + 1 / (t + 1)) * h := le_mul_of_one_le_left ((absLogHeight_nonneg x).trans le_h)
      (le_add_of_le_of_nonneg (mod_cast NeZero.pos n) (by positivity))
    _ ≤ logSize (F.proximity x) := near
  have card_le : Fintype.card {f : Fin n → forms // LinearIndependent K fun i ↦ (f i).1} ≤
      forms.card ^ n := (Fintype.card_subtype_le _).trans (by simp)
  have subspace := F.exists_hyperplane (R := forms.card) (η := η) (x := x) t
  rw [Fintype.card_fin] at subspace
  exact subspace card_le frame_le high (by grw [le_h, near])
end Subspace
end
section
open Height NumberField Module
namespace Theorems
theorem schmidt_subspace_effective {K : Type} [Field K] [NumberField K] [Subspace.HasGap K] {d n R : ℕ}
    (degree : finrank ℚ K = d) (forms : Finset (Fin n → K)) (card : forms.card = R) {η : ℝ}
    (height_le : ∀ l ∈ forms, logHeight (Fin.cons 1 l : Fin (n + 1) → K) / d ≤ η)
    (S : Finset (FinitePlace K))
    (L : InfinitePlace K → Fin n → Fin n → K) (M : FinitePlace K → Fin n → Fin n → K)
    (infinite_mem : ∀ (w : InfinitePlace K) (i : Fin n), L w i ∈ forms)
    (finite_mem : ∀ v ∈ S, ∀ i, M v i ∈ forms)
    (infinite_independent : ∀ w : InfinitePlace K, LinearIndependent K (L w))
    (finite_independent : ∀ v ∈ S, LinearIndependent K (M v))
    (t : ℕ) {x : Fin n → K} (hx : x ≠ 0) {H : ℝ} (le_H : mulHeight x ≤ H)
    (small : (∏ w : InfinitePlace K, ∏ i, (w (L w i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
      ∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ x) / ⨆ j, v (x j) ≤ H ^ (-(n + 1 / (t + 1)) : ℝ))
    (large :
      2 ^ ((16 * (n + R + 1)) ^ (3 * n + 37) * (t + 1) ^ 4 *
          (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 3) *
        (1 + η + Real.log |(discr K : ℝ)| +
          (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) / d) ≤ Real.log H / d) :
    ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ logHeight y / d ≤ 4 ^ n * (n + 1) ^ 2 * (1 + η) := by
  subst degree card
  simp only [← absLogHeight_eq_logHeight_div_finrank,
    ← affineAbsLogHeight_eq_absLogHeight_cons] at height_le ⊢
  refine Subspace.exists_hyperplane_of_prod_le infinite_mem finite_mem infinite_independent
    finite_independent height_le t hx le_H small ?_
  rwa [Subspace.subspaceThreshold, Nat.cast_pow, Nat.cast_ofNat]
end Theorems
end

end

section
open NumberField Height Module Real Matrix Subspace IsDedekindDomain
set_option maxHeartbeats 900000 in
theorem liftGap (base : ColumnGap) : EffectiveSchmidt := by
  intro K fk nk d n R hd F hF
  subst d
  have gap := @base K fk nk
  let : HasGap K := by
    constructor
    intro ι φ fi di ff ni L J X B Y t j g det Yle short eight tle ng sep large Vle room
    classical
    obtain ⟨T, ft, cost, outside⟩ := B.primes_le
    let S := ft.toFinset.map (FinitePlace.equivHeightOneSpectrum (K := K)).symm.toEmbedding
    have same : S.map ⟨_, FinitePlace.maximalIdeal_injective⟩ = ft.toFinset := by
      ext u
      simp [S, FinitePlace.equivHeightOneSpectrum]
      exact ⟨fun ⟨v, hv, he⟩ => he ▸ hv, fun h => ⟨FinitePlace.mk u, by simpa [FinitePlace.maximalIdeal_mk], FinitePlace.maximalIdeal_mk u⟩⟩
    have total : (∑ u ∈ S, log (Ideal.absNorm u.maximalIdeal.asIdeal)) / finrank ℚ K ≤ L := by
      have eq : (S.map ⟨_, FinitePlace.maximalIdeal_injective⟩ : Set _) = T := by simp [same]
      rw [← eq, truncatedCount_coe, Finset.sum_map] at cost
      exact cost
    let a (u : InfinitePlace K) := B.side (.infinite u)
    let b (v : FinitePlace K) (i : ι) := (Place.finite v.maximalIdeal).localDegree *
      B.side (.finite v.maximalIdeal) i
    have bo (v : FinitePlace K) (hv : v ∉ S) : b v = 0 := by
      have hout : v.maximalIdeal ∉ T := by
        intro hu
        apply hv
        exact Finset.mem_map.mpr ⟨v.maximalIdeal, ft.mem_toFinset.mpr hu, FinitePlace.mk_maximalIdeal v⟩
      funext i
      simp [b, outside _ hout]
    have vol : (∑ i, ((∑ u : InfinitePlace K, u.mult * a u i) + ∑ᶠ u, b u i) / finrank ℚ K) =
        logSize B.side := by
      apply Finset.sum_congr rfl
      intro i _
      rw [div_eq_iff (by exact_mod_cast (finrank_pos (R := ℚ) (M := K)).ne'), mul_comm,
        FinitePlace.finrank_mul_placeAverage (B.hasFiniteSupport_side i)]
    have arch (u : InfinitePlace K) (i l : ι) :
        u ((B.frame (B.chart (.infinite u)) *ᵥ Y.col l) i) ≤ exp (a u i + t l) := by
      simpa only [Place.arch_infinite, Nat.cast_one, one_mul] using! short l (.infinite u) i
    have fin (u : FinitePlace K) (i l : ι) :
        u ((B.frame (B.chart (.finite u.maximalIdeal)) *ᵥ Y.col l) i) ≤ exp (b u i) := by
      unfold b
      rw [u.apply_eq_abs_pow, exp_nat_mul]
      apply pow_le_pow_left₀ (by positivity)
      simpa only [Place.arch_finite, Nat.cast_zero, zero_mul, add_zero] using short l (.finite u.maximalIdeal) i
    rw [absLogHeight_eq_logHeight_div_finrank]
    refine gap L J g X B.A Y t j (fun u ↦ B.chart (.infinite u))
      (fun u ↦ B.chart (.finite u.maximalIdeal)) a b S B.det_ne (fun c i l ↦ (B.A_mem c i l).2)
      B.field_le total bo (fun u i ↦ B.side_nonneg _ _) (fun u i ↦ mul_nonneg (Nat.cast_nonneg _) (B.side_nonneg _ _))
      det Yle arch fin eight tle ng sep ?_ (vol.trans_le Vle) ?_
    · convert large using 1
      rw [heightThreshold, Nat.cast_pow, Nat.cast_ofNat]
    · rwa [vol]
  intro η
  exact Theorems.schmidt_subspace_effective rfl F hF

end
/- 线性形式的选取改编自 abc-lean 的 New/Corollaries/PowerSum/LowerBound.lean。
Copyright 2026 Anthropic, PBC. Apache-2.0. -/
noncomputable section
open NumberField Height Real Finset Module
namespace UnitDescent
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι]

theorem restricted {x : K} {S : Finset (FinitePlace K)} (h : ∀ v ∉ S, v x = 1) :
    ∏ᶠ v : FinitePlace K, max (v x) 1 = ∏ v ∈ S, max (v x) 1 :=
  finprod_eq_prod_of_mulSupport_subset _ (Function.mulSupport_subset_iff'.mpr fun v hv => by
    rw [h v hv, max_self])

theorem heightSum (x : ι → K) : logHeight x ≤ ∑ i, logHeight₁ (x i) := by
  classical
  let y (i) : Fin 2 → K := ![x i, 1]
  have nz (i) : y i ≠ 0 := fun h => by simpa [y] using congrFun h 1
  let u (i j : ι) : Fin 2 := if j = i then 0 else 1
  have eq : (fun I : ι → Fin 2 => ∏ i, y i (I i)) ∘ u = x := by
    funext i
    simp [Function.comp_apply, Fintype.prod_eq_single i (f := fun j => y j (u i j))
      (by intro j ne; simp [u,y,ne]), y, u]
  have h := logHeight_comp_le u (fun I : ι → Fin 2 => ∏ i, y i (I i))
  rw [eq, logHeight_fun_prod_eq nz] at h
  simpa only [logHeight₁_eq_logHeight] using h
end UnitDescent
end

noncomputable section
open NumberField Height Real Finset Module
namespace UnitDescent
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]
def frame (k : ι) (x c : ι → K) (w : K → ℝ) : Matrix ι ι K :=
  if 1 < w (x k) then Matrix.updateRow 1 k c else 1

theorem frame_ind {k : ι} {x c : ι → K} (ck : c k ≠ 0) (w : K → ℝ) :
    LinearIndependent K (frame k x c w) := by
  apply Matrix.linearIndependent_rows_of_det_ne_zero
  unfold frame
  split <;> simp [← Matrix.cramer_transpose_apply, ck]

omit [NumberField K] [Fintype ι] in
theorem frame_spec (k : ι) (x c : ι → K) (w : K → ℝ) (i : ι) :
    frame k x c w i = if 1 < w (x k) ∧ i = k then c else Pi.single i 1 := by
  ext j
  unfold frame
  split <;> simp_all [Matrix.updateRow_apply, Matrix.one_eq_pi_single, ite_apply]

omit [NumberField K] in
theorem frame_mem (k : ι) (x c : ι → K) (w : K → ℝ) (i : ι) [DecidableEq (ι → K)] :
    frame k x c w i ∈ insert c (univ.image fun j : ι => Pi.single j 1) := by
  rw [frame_spec]
  split
  · exact mem_insert_self ..
  · exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))

omit [NumberField K] in
theorem frame_small (k : ι) (x c : ι → K) (w : K → ℝ) (ne : w (-1) = 1)
    (eq : c ⬝ᵥ x = -1) :
    (∏ i, w (frame k x c w i ⬝ᵥ x)) * max (w (x k)) 1 = ∏ i, w (x i) := by
  rw [← mul_prod_erase _ _ (mem_univ k), ← mul_prod_erase univ (fun i => w (x i)) (mem_univ k),
    mul_right_comm]
  congr 1
  · rw [frame_spec]
    by_cases h : 1 < w (x k)
    · simp [h,eq,ne,max_eq_left h.le]
    · simp [h,max_eq_right (not_lt.mp h)]
  · exact prod_congr rfl fun i hi => by simp [frame_spec, (mem_erase.mp hi).1]

theorem oneHeight (i : ι) : logHeight (fun o : Option ι => o.elim (1 : K) (Pi.single i 1)) = 0 := by
  have le := logHeight_comp_le (fun o : Option ι => if o = some i ∨ o = none then (1:Fin 2) else 0)
    ![(0:K),1]
  have eq : ![(0:K),1] ∘ (fun o : Option ι => if o = some i ∨ o = none then (1:Fin 2) else 0) =
      (fun o : Option ι => o.elim (1 : K) (Pi.single i 1)) := by
    funext o
    cases o with
    | none => simp
    | some j => by_cases hj : j = i <;> simp [hj]
  rw [eq, ← logHeight₁_eq_logHeight, logHeight₁_zero] at le
  exact le.antisymm (logHeight_nonneg _)
end UnitDescent
end

noncomputable section
open Finset Real Module Height NumberField
namespace UnitDescent
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι]

theorem normalized (x : ι → K) (S : Finset (FinitePlace K))
    (L : InfinitePlace K → ι → ι → K) (M : FinitePlace K → ι → ι → K)
    (hx : x ≠ 0) (unit : ∀ v ∉ S, ∀ i, v (x i) = 1) :
    (∏ w : InfinitePlace K, ∏ i, (w (L w i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
      (∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ x) / ⨆ j, v (x j)) =
    (∏ w : InfinitePlace K, (∏ i, w (L w i ⬝ᵥ x)) ^ w.mult) *
      (∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ x)) / mulHeight x ^ Fintype.card ι := by
  have : Nonempty ι := ⟨(Function.ne_iff.mp hx).choose⟩
  have part : (∏ᶠ v : FinitePlace K, ⨆ j, v (x j)) = ∏ v ∈ S, ⨆ j, v (x j) :=
    finprod_eq_prod_of_mulSupport_subset _ (Function.mulSupport_subset_iff'.mpr fun v hv => by
      simp [unit v hv])
  rw [NumberField.mulHeight_eq hx, part]
  simp only [div_pow, prod_div_distrib, prod_const, card_univ, prod_pow, div_mul_div_comm,
    mul_pow]

theorem largeReal {n d h u s A B P X : ℝ} (np : 0 ≤ n) (dp : 0 < d) (hn : 0 ≤ h)
    (un : 0 ≤ u) (sn : 0 ≤ s) (AB : A ≤ B)
    (big : (n+1)*B*(d+h+d*u+s) ≤ P) :
    A*(1+h/d+u+s/d) ≤ log (exp (max X (P/(n+1)))) / d := by
  rw [log_exp, le_div_iff₀ dp]
  apply le_trans _ (le_max_right ..)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = (n+1)*A*(d+h+d*u+s) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left AB (by positivity))
      (by positivity)).trans big

theorem smallReal {n : ℕ} {P V T : ℝ} (t : 1 ≤ T) (le : log T ≤ (n+1)*P)
    (price : V * exp P ≤ 1) :
    V / T ^ n ≤ exp (max (log T) (P/(n+1))) ^ (-((n:ℝ)+1/(n+1)) : ℝ) := by
  have tp := zero_lt_one.trans_le t
  have tn := log_nonneg t
  have pp : 0 ≤ P := nonneg_of_mul_nonneg_right (tn.trans le) (by positivity)
  have share : max (log T) (P/(n+1)) * ((n:ℝ) + 1/(n+1)) ≤ P + n * log T := by
    rcases max_choice (log T) (P/((n:ℝ)+1)) with he | he
    · rw [he, mul_add, ← mul_div_assoc, mul_one]
      have tmp : log T / (n+1) ≤ P := (div_le_iff₀' (by positivity)).mpr le
      linarith
    · rw [he, div_mul_eq_mul_div]
      apply le_trans _ (le_add_of_nonneg_right (by positivity))
      rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (add_le_add_right (div_le_self zero_le_one
        (le_add_of_nonneg_left (Nat.cast_nonneg n))) _) pp
  rw [← Real.exp_mul, mul_neg]
  have vp : V ≤ exp (-P) := by
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
    exact price
  calc
    _ ≤ exp (-P) / T ^ n := div_le_div_of_nonneg_right vp (by positivity)
    _ = exp (-(P+n*log T)) := by rw [neg_add, exp_add, exp_neg (↑n * log T), ← log_pow, exp_log (by positivity), div_eq_mul_inv]
    _ ≤ _ := exp_le_exp.mpr (neg_le_neg share)
end UnitDescent
end

noncomputable section
namespace UnitDescent
open Height NumberField Real Finset Module

theorem costMono {r s d : ℕ} (le : s ≤ r + 1) :
    (2:ℝ)^((16*(r+s+1))^(3*r+37)*(r+1)^4*(Nat.log 2 ((d+1)*(r+1))+1)^3) ≤
    (2:ℝ)^((16*(r+(r+1)+1))^(3*r+37)*(r+1)^4*(Nat.log 2 ((d+1)*(r+1))+1)^3) := by
  gcongr
  all_goals norm_num

theorem effective (schmidt : EffectiveSchmidt) :
    ∀ (K : Type) [Field K] [NumberField K] {n : ℕ}
    (x : Fin n → K) (S : Finset (FinitePlace K)) (F : Finset (Fin n → K))
    (L : InfinitePlace K → Fin n → Fin n → K) (M : FinitePlace K → Fin n → Fin n → K) (h P : ℝ),
    let r := n
    let d := finrank ℚ K
    let A : ℕ := (r+1)*2^((16*(r+(r+1)+1))^(3*r+37)*(r+1)^4*(Nat.log 2 ((d+1)*(r+1))+1)^3)
    0 ≤ h → x ≠ 0 → (∀ v ∉ S, ∀ i, v (x i) = 1) → F.card ≤ r+1 →
    (∀ a ∈ F, logHeight (fun o : Option (Fin n) => o.elim 1 a) ≤ h) →
    (∀ w, LinearIndependent K (L w) ∧ ∀ i, L w i ∈ F) →
    (∀ v ∈ S, LinearIndependent K (M v) ∧ ∀ i, M v i ∈ F) →
    logHeight x ≤ (r+1)*P →
    (∏ w : InfinitePlace K, (∏ i, w (L w i ⬝ᵥ x)) ^ w.mult) * (∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ x)) * Real.exp P ≤ 1 →
    A*(d+h+d*Real.log |(discr K : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) ≤ P →
    ∃ z : Fin n → K, z ≠ 0 ∧ z ⬝ᵥ x = 0 ∧ logHeight z ≤ 4^r*(r+1)^2*(d+h) := by
  intro K _ _ n x S F L M h P r d A h0 hx unit card small li mi le price large
  have dp : (0:ℝ) < d := Nat.cast_pos.mpr finrank_pos
  have hforms (a) (ha : a ∈ F) : logHeight (Fin.cons 1 a : Fin (n+1) → K) / d ≤ h / d := by
    let f (o : Option (Fin n)) := o.elim 1 a
    have eq : (Fin.cons 1 a : Fin (n+1) → K) = f ∘ finSuccEquiv n := by
      funext i
      cases i using Fin.cases <;> simp [f]
    rw [eq, logHeight_comp_equiv]
    exact div_le_div_of_nonneg_right (small a ha) dp.le
  let H := exp (max (logHeight x) (P / (r+1)))
  have hH : mulHeight x ≤ H := by
    rw [← exp_log (mulHeight_pos x)]
    exact exp_le_exp.mpr (le_max_left ..)
  have hc : (∏ w : InfinitePlace K, ∏ i, (w (L w i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
      ∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ x) / ⨆ j, v (x j) ≤ H ^ (-(r + 1 / (r+1)) : ℝ) := by
    rw [normalized x S L M hx unit, Fintype.card_fin]
    exact smallReal (one_le_mulHeight x) le price
  have un : 0 ≤ log |(discr K : ℝ)| := log_nonneg (by
    exact_mod_cast (Int.one_le_abs (discr_ne_zero K)))
  have sn : 0 ≤ ∑ v ∈ S, log (v.maximalIdeal.asIdeal.absNorm) := by
    apply sum_nonneg
    intro v _
    exact log_natCast_nonneg _
  unfold A at large
  push_cast at large
  have pay := largeReal (X := logHeight x) (Nat.cast_nonneg r) dp h0 un sn
    (costMono (d := d) card) large
  obtain ⟨z,ne,rel,bound⟩ := schmidt (K := K) (d := d) rfl F rfl hforms S L M (fun w => (li w).2)
    (fun v hv => (mi v hv).2) (fun w => (li w).1) (fun v hv => (mi v hv).1) r hx hH hc pay
  refine ⟨z,ne,rel,(div_le_iff₀ dp).mp bound |>.trans_eq ?_⟩
  field_simp; rfl
end UnitDescent
end

noncomputable section
open Finset Real Module Height NumberField
namespace UnitDescent
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

theorem combine {x c : ι → K} (k : ι) {S : Finset (FinitePlace K)}
    (unit : ∀ v ∉ S, ∀ i, v (x i) = 1) (nz : ∀ i, x i ≠ 0) (eq : c ⬝ᵥ x = -1) :
    (∏ w : InfinitePlace K, (∏ i, w (frame k x c w i ⬝ᵥ x)) ^ w.mult) *
      (∏ v ∈ S, ∏ i, v (frame k x c v i ⬝ᵥ x)) * mulHeight₁ (x k) = 1 := by
  have prod (i) : (∏ w : InfinitePlace K, w (x i) ^ w.mult) * ∏ v ∈ S, v (x i) = 1 := by
    have h := prod_abs_eq_one (nz i)
    rwa [finprod_eq_prod_of_mulSupport_subset _
      (Function.mulSupport_subset_iff'.mpr (fun v hv => unit v hv i))] at h
  rw [NumberField.mulHeight₁_eq, restricted (fun v hv => unit v hv k), mul_mul_mul_comm,
    ← prod_mul_distrib, ← prod_mul_distrib]
  have a (w : InfinitePlace K) := frame_small k x c w (by change w.val (-1) = 1; simp) eq
  have b (v : FinitePlace K) := frame_small k x c v (by change v.val (-1) = 1; simp) eq
  simp only [← mul_pow, a, b]
  simp only [← prod_pow]
  rw [prod_comm, prod_comm (s := S), ← prod_mul_distrib]
  exact prod_eq_one fun i _ => prod i

end UnitDescent
end

noncomputable section
open Finset Real Module Height NumberField
namespace UnitDescent
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

theorem onFin {n : ℕ} {b c : Fin n → K} {k : Fin n}
    (schmidt : EffectiveSchmidt)
    (S : Finset (FinitePlace K)) (unit : ∀ v ∉ S, ∀ i, v (b i) = 1)
    (nz : ∀ i, b i ≠ 0) (ck : c k ≠ 0) (mx : ∀ i, logHeight₁ (b i) ≤ logHeight₁ (b k))
    (rel : ∑ i, c i * b i = -1)
    (fee : ((n+1)*2^((16*(n+(n+1)+1))^(3*n+37)*
      (n+1)^4*(Nat.log 2 ((finrank ℚ K+1)*(n+1))+1)^3) : ℕ) *
      ((finrank ℚ K : ℝ) + logHeight (fun o : Option (Fin n) => o.elim 1 c) +
        finrank ℚ K * log |(discr K : ℝ)| + ∑ v ∈ S, log (Ideal.absNorm v.maximalIdeal.asIdeal)) ≤ logHeight₁ (b k)) :
    ∃ z : Fin n → K, z ≠ 0 ∧ ∑ i, z i * b i = 0 ∧
      logHeight z ≤ 4 ^ n * ((n:ℝ) + 1) ^ 2 *
        (finrank ℚ K + logHeight (fun o : Option (Fin n) => o.elim 1 c)) := by
  classical
  let x (i : Fin n) := b i
  have xn (i) : x i ≠ 0 := nz i
  have hx : x ≠ 0 := fun h => xn k (congrFun h k)
  have ux (v : FinitePlace K) (hv : v ∉ S) (i) : v (x i) = 1 := by simp [x,unit v hv i]
  let F : Finset (Fin n → K) := insert c (univ.image (fun j => Pi.single j 1))
  refine effective schmidt K x S F (fun w => frame k x c w) (fun v => frame k x c v)
    (logHeight (fun o : Option (Fin n) => o.elim 1 c)) (logHeight₁ (x k)) (logHeight_nonneg _) hx ux ?_ ?_
    (fun w => ⟨frame_ind ck w, fun i => frame_mem k x c w i⟩) (fun v _ => ⟨frame_ind ck v, fun i => frame_mem k x c v i⟩)
    ?_ ?_ ?_
  · exact (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans ((card_univ.trans (Fintype.card_fin n)).le)) _)
  · intro a ha
    rcases mem_insert.mp ha with rfl|h
    · exact le_rfl
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    rw [oneHeight]
    exact logHeight_nonneg _
  · have le (i) : logHeight₁ (x i) ≤ logHeight₁ (x k) := by
      exact mx i
    apply (heightSum x).trans
    apply (sum_le_sum (s := univ) fun i _ => le i).trans
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (zero_le_logHeight₁ _)
  · rw [logHeight₁_eq_log_mulHeight₁,exp_log (zero_lt_one.trans_le (one_le_mulHeight₁ _))]
    exact (combine k ux xn rel).le
  · exact fee

omit [DecidableEq ι] in
theorem reduce {b c : ι → K} {k : ι}
    (schmidt : EffectiveSchmidt)
    (S : Finset (FinitePlace K)) (unit : ∀ v ∉ S, ∀ i, v (b i) = 1)
    (nz : ∀ i, b i ≠ 0) (ck : c k ≠ 0) (mx : ∀ i, logHeight₁ (b i) ≤ logHeight₁ (b k))
    (rel : ∑ i, c i * b i = -1)
    (fee : ((Fintype.card ι+1)*2^((16*(Fintype.card ι+(Fintype.card ι+1)+1))^(3*Fintype.card ι+37)*
      (Fintype.card ι+1)^4*(Nat.log 2 ((finrank ℚ K+1)*(Fintype.card ι+1))+1)^3) : ℕ) *
      ((finrank ℚ K : ℝ) + logHeight (fun o : Option ι => o.elim 1 c) +
        finrank ℚ K * log |(discr K : ℝ)| + ∑ v ∈ S, log (Ideal.absNorm v.maximalIdeal.asIdeal)) ≤ logHeight₁ (b k)) :
    ∃ z : ι → K, z ≠ 0 ∧ ∑ i, z i * b i = 0 ∧
      logHeight z ≤ 4 ^ Fintype.card ι * ((Fintype.card ι:ℝ) + 1) ^ 2 *
        (finrank ℚ K + logHeight (fun o : Option ι => o.elim 1 c)) := by
  classical
  let e := (Fintype.equivFin ι).symm
  have oh : logHeight (fun o : Option (Fin (Fintype.card ι)) => o.elim 1 (c ∘ e)) =
      logHeight (fun o : Option ι => o.elim 1 c) := by
    rw [← logHeight_comp_equiv e.optionCongr (fun o : Option ι => o.elim 1 c)]
    congr 1
    funext o
    cases o <;> rfl
  have econ : (c ∘ e) (e.symm k) ≠ 0 := by simpa using ck
  have biggest (i) : logHeight₁ ((b ∘ e) i) ≤ logHeight₁ ((b ∘ e) (e.symm k)) := by
    simpa using mx (e i)
  have eq : ∑ i, (c ∘ e) i * (b ∘ e) i = -1 :=
    (e.sum_comp (fun j => c j * b j)).trans rel
  obtain ⟨z,hz,zero,sz⟩ := onFin schmidt S (fun v hv i => unit v hv (e i)) (fun i => nz (e i)) econ biggest eq (by
    rw [oh]
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using fee)
  refine ⟨z ∘ e.symm, fun h => hz ?_, ?_, ?_⟩
  · funext i
    simpa using congrFun h (e i)
  · rw [← e.sum_comp (fun i => (z ∘ e.symm) i * b i)]
    simpa using zero
  · rw [logHeight_comp_equiv]
    rwa [oh] at sz
end UnitDescent
end

namespace UnitDescent
open NumberField Module Height Real Finset
variable {K ι : Type} [Field K] [NumberField K]

def fee (n d : ℕ) : ℕ :=
  (n+1)*2^((16*(n+(n+1)+1))^(3*n+37)*(n+1)^4*(Nat.log 2 ((d+1)*(n+1))+1)^3)

def budget (C N : ℕ) : ℕ :=
  (N+1)*2^((16*(N+(N+1)+1))^(3*N+37)*(N+1)^4*((C+1)*(N+1)+1)^3)

def scale (C N : ℕ) : ℕ :=
  1 + (budget C N + 4^N*(N+1)^2) * (1+(N+1)*2)

def step (C N : ℕ) : ℕ := 3 + 3 * scale C N ^ N

def bound (C N : ℕ) : ℕ := step C (N+1) ^ (N+1) * (C+C+1)

theorem comp_bound {D : ℕ → ℕ} (hD : Computable D) :
    Computable fun n => bound (D n) n := by
  have pow : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).to_comp
  have add := Primrec.nat_add.to_comp
  have mul := Primrec.nat_mul.to_comp
  have t : Computable (fun n : ℕ => n+1) := add.comp .id (.const 1)
  have a : Computable (fun n : ℕ => n+1+1) := add.comp t (.const 1)
  have b : Computable (fun n => budget (D n) (n+1)) :=
    mul.comp a (pow.comp (.const 2) (mul.comp
      (mul.comp (pow.comp (mul.comp (.const 16) (add.comp (add.comp t a) (.const 1)))
        (add.comp (mul.comp (.const 3) t) (.const 37))) (pow.comp a (.const 4)))
      (pow.comp (add.comp (mul.comp (add.comp hD (.const 1)) a) (.const 1)) (.const 3))))
  have s : Computable (fun n => scale (D n) (n+1)) :=
    add.comp (.const 1) (mul.comp (add.comp b (mul.comp (pow.comp (.const 4) t)
      (pow.comp a (.const 2)))) (add.comp (.const 1) (mul.comp a (.const 2))))
  exact mul.comp (pow.comp (add.comp (.const 3) (mul.comp (.const 3) (pow.comp s t))) t)
    (add.comp (add.comp hD hD) (.const 1))

theorem scale_ge (C N : ℕ) : (1:ℝ) ≤ scale C N := by
  exact_mod_cast Nat.le_add_right 1 _

theorem fee_le {C N d n : ℕ} (hd : d ≤ C) (hn : n ≤ N) : fee n d ≤ budget C N := by
  have hl : Nat.log 2 ((d+1)*(n+1)) ≤ (C+1)*(N+1) :=
    (Nat.log_le_self _ _).trans (by gcongr)
  unfold fee budget
  gcongr <;> omega

noncomputable def charge (S : Finset (FinitePlace K)) : ℝ :=
  finrank ℚ K + (finrank ℚ K : ℝ) * log |(discr K : ℝ)| +
    ∑ v ∈ S, log (Ideal.absNorm v.maximalIdeal.asIdeal)

theorem charge_ge (S : Finset (FinitePlace K)) : (finrank ℚ K : ℝ) ≤ charge S := by
  have h : 0 ≤ log |(discr K : ℝ)| := log_nonneg (by
    exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  have hS : 0 ≤ ∑ v ∈ S, log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
    sum_nonneg fun _ _ => log_natCast_nonneg _
  unfold charge
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) hS

theorem div_le (a b : K) : logHeight₁ (a / b) ≤ logHeight₁ a + logHeight₁ b := by
  rw [div_eq_mul_inv]
  exact (logHeight₁_mul_le _ _).trans_eq (by rw [logHeight₁_inv])

theorem ratio_le [Fintype ι] (x : ι → K) (i j : ι) :
    logHeight₁ (x i / x j) ≤ logHeight x := by
  rw [logHeight₁_div_eq_logHeight]
  have h : ![x i,x j] = x ∘ ![i,j] := by ext k; fin_cases k <;> rfl
  rw [h]
  exact logHeight_comp_le _ _

set_option maxHeartbeats 650000 in
theorem shrink [Fintype ι] (schmidt : EffectiveSchmidt) {C N : ℕ}
    (hc : finrank ℚ K ≤ C) (hn : Fintype.card ι ≤ N)
    (S : Finset (FinitePlace K)) {W : ℝ} (hw : charge S ≤ W)
    (b c : ι → K) (unit : ∀ v ∉ S, ∀ i, v (b i) = 1)
    (nz : ∀ i, b i ≠ 0) (cn : ∀ i, c i ≠ 0) (sm : ∀ i, logHeight₁ (c i) ≤ W+W)
    (rel : ∑ i, c i * b i = -1)
    (big : ∀ i, scale C N * W < logHeight₁ (b i)) :
    ∃ z : ι → K, z ≠ 0 ∧ ∑ i, z i * b i = 0 ∧ ∀ i, logHeight₁ (z i) ≤ scale C N * W := by
  classical
  have ne : (univ : Finset ι).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at rel
    exact (neg_ne_zero.mpr one_ne_zero) rel.symm
  obtain ⟨k,_,mx⟩ := exists_max_image univ (fun i => logHeight₁ (b i)) ne
  let x := fun o : Option ι => o.elim 1 c
  have dw := (charge_ge S).trans hw
  have wp : 0 ≤ W := (Nat.cast_nonneg _).trans dw
  have xh : logHeight x ≤ ((N:ℝ)+1)*2*W := by
    apply (heightSum x).trans
    apply le_trans (sum_le_sum (s := univ) (g := fun _ => W+W) fun i _ => by
      cases i with
      | none => simpa [x] using add_nonneg wp wp
      | some i => exact sm i)
    rw [sum_const, card_univ,Fintype.card_option,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    calc _ ≤ ((N:ℝ)+1)*(W+W) := by gcongr
         _ = _ := by ring
  let B : ℝ := ↑(budget C N + 4^N*(N+1)^2 : ℕ)
  have basic {A T : ℝ} (ha : 0 ≤ A) (le : A ≤ B) (ht : T ≤ W) :
      A * (T + logHeight x) ≤ scale C N * W := by
    have hx : T + logHeight x ≤ (1+((N:ℝ)+1)*2)*W := by linarith
    apply (mul_le_mul_of_nonneg_left hx ha).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ wp
    apply (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ 1+((N:ℝ)+1)*2)).trans
    unfold B scale
    push_cast
    exact le_add_of_nonneg_left zero_le_one
  have pay := basic (Nat.cast_nonneg (fee (Fintype.card ι) (finrank ℚ K)))
    (Nat.cast_le.mpr ((fee_le hc hn).trans (Nat.le_add_right _ _))) hw
  unfold charge at pay
  rw [show ∀ a b c d : ℝ, a + b + c + d = a + d + b + c by intros; ring] at pay
  obtain ⟨z,ne,ez,hz⟩ := reduce (k := k) (c := c) schmidt S unit nz (cn k)
    (fun i => mx i (mem_univ i)) rel (pay.trans (big k).le)
  have zb : logHeight z ≤ scale C N * W := by
    apply hz.trans
    refine basic (by positivity) ?_ dw
    unfold B
    push_cast
    apply le_add_of_nonneg_of_le (Nat.cast_nonneg _)
    gcongr <;> norm_num
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  change z j ≠ 0 at hj
  refine ⟨fun i => z i / z j, fun h => ?_, ?_, fun i => (ratio_le z i j).trans zb⟩
  · simpa [hj] using congrFun h j
  · simp only [div_mul_eq_mul_div,← sum_div,ez,zero_div]
end UnitDescent

namespace UnitDescent
open NumberField Height Real Finset Module
variable {K I : Type} [Field K] [NumberField K]

/-- 用一项归一化。若没有小比值，子空间定理会消去这一项。 -/
theorem onePair (schmidt : EffectiveSchmidt) {C N : ℕ} (hc : finrank ℚ K ≤ C)
    (S : Finset (FinitePlace K)) (y : I → K) (m : ℕ) (hm : m ≤ N)
    (s : Finset I) (hs : s.card ≤ m) (ne : s.Nonempty)
    (nz : ∀ i ∈ s, y i ≠ 0) (unit : ∀ v ∉ S, ∀ i ∈ s, v (y i) = 1)
    (W : ℝ) (hw : charge S ≤ W) (c : I → K) (cn : ∀ i ∈ s, c i ≠ 0)
    (sm : ∀ i ∈ s, logHeight₁ (c i) ≤ W) (rel : ∑ i ∈ s, c i * y i = 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ logHeight₁ (y i / y j) ≤ (scale C N : ℝ)^m * W := by
  classical
  induction m generalizing s W c with
  | zero => exact absurd (card_pos.mpr ne) (not_lt.mpr hs)
  | succ m ih =>
    by_contra! bad
    obtain ⟨j,hj⟩ := ne
    let t := s.erase j
    have ht : t.card ≤ m := by unfold t; rw [card_erase_of_mem hj]; omega
    have sub : t ⊆ s := erase_subset _ _
    let b (i : t) := y i / y j
    let a (i : t) := c i / c j
    have up : ∀ v ∉ S, ∀ i, v (b i) = 1 := by
      intro v hv i
      simp [b,unit v hv i (sub i.property),unit v hv j hj]
    have bn (i : t) : b i ≠ 0 := div_ne_zero (nz _ (sub i.property)) (nz j hj)
    have an (i : t) : a i ≠ 0 := div_ne_zero (cn _ (sub i.property)) (cn j hj)
    have sa (i : t) : logHeight₁ (a i) ≤ W+W :=
      (div_le _ _).trans (add_le_add (sm _ (sub i.property)) (sm _ hj))
    have eq : ∑ i, a i * b i = -1 := by
      have e : ∑ i ∈ t, c i * y i = -(c j * y j) :=
        eq_neg_of_add_eq_zero_left ((sum_erase_add _ _ hj).trans rel)
      simp only [a,b,div_mul_div_comm,← sum_div]
      rw [sum_coe_sort t (fun i => c i * y i), e,neg_div,div_self (mul_ne_zero (cn j hj) (nz j hj))]
    have wp := (Nat.cast_nonneg _).trans ((charge_ge S).trans hw)
    have big (i : t) : scale C N * W < logHeight₁ (b i) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_self_pow₀ (scale_ge C N) (by omega : m+1 ≠ 0)) wp)
        (bad i (sub i.property) j hj (mem_erase.mp i.property).1)
    obtain ⟨z,zn,ze,sz⟩ := shrink schmidt hc (by simpa using ht.trans (by omega : m ≤ N))
      S hw b a up bn an sa eq big
    let f (i : I) := if h : i ∈ t then z ⟨i,h⟩ else 0
    have ef (i : t) : f i = z i := dif_pos i.property
    let u := t.filter fun i => f i ≠ 0
    have us : u ⊆ s := (filter_subset _ _).trans sub
    obtain ⟨l,hl⟩ := Function.ne_iff.mp zn
    have une : u.Nonempty := ⟨l,mem_filter.mpr ⟨l.property,by rw [ef]; exact hl⟩⟩
    have ue : ∑ i ∈ u, f i * y i = 0 := by
      have e : ∑ i : t, f i * y i / y j = 0 := by
        simp only [ef,mul_div_assoc]
        exact ze
      rw [← sum_div,sum_coe_sort t (fun i => f i * y i)] at e
      have zt := (div_eq_zero_iff.mp e).resolve_right (nz j hj)
      rw [← zt]
      apply sum_subset (filter_subset _ _)
      intro i hi ho
      have z0 : f i = 0 := by_contra fun h => ho (mem_filter.mpr ⟨hi,h⟩)
      rw [z0,zero_mul]
    have sw : charge S ≤ scale C N * W :=
      hw.trans (le_mul_of_one_le_left wp (scale_ge C N))
    obtain ⟨i,hi,l',hl',il,short⟩ := ih (by omega) u ((card_filter_le _ _).trans ht) une
      (fun i h => nz i (us h)) (fun v hv i h => unit v hv i (us h)) _ sw f
      (fun i h => (mem_filter.mp h).2)
      (fun i h => by rw [show f i = z ⟨i,(mem_filter.mp h).1⟩ from ef ⟨i,(mem_filter.mp h).1⟩]; exact sz _) ue
    rw [← mul_assoc,← pow_succ] at short
    exact (bad i (us hi) l' (us hl') il).not_ge short

end UnitDescent

namespace UnitDescent
open NumberField Height Real Finset Module
variable {K I : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem merged [DecidableEq I] (s : Finset I) (y c : I → K)
    (rel : ∑ i ∈ s, c i * y i = 0)
    (minimal : ∀ t : Finset I, t ⊂ s → t.Nonempty → ∑ i ∈ t, c i * y i ≠ 0)
    (a b : I) (ha : a ∈ s) (hb : b ∈ s) (ab : a ≠ b) (bn : y b ≠ 0) :
    let d := fun i => c i + if i = b then c a * (y a / y b) else 0
    (∑ i ∈ s.erase a, d i * y i = 0) ∧
      ∀ t : Finset I, t ⊂ s.erase a → t.Nonempty → ∑ i ∈ t, d i * y i ≠ 0 := by
  intro d
  have formula (t : Finset I) :
      ∑ i ∈ t, d i * y i = (∑ i ∈ t, c i * y i) + if b ∈ t then c a * y a else 0 := by
    simp only [d,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',mul_assoc,
      div_mul_cancel₀ _ bn]
  constructor
  · rw [formula,if_pos (mem_erase.mpr ⟨ab.symm,hb⟩),sum_erase_add _ _ ha,rel]
  intro t sub ne ht
  rw [formula] at ht
  have ts : t ⊆ s := sub.1.trans (erase_subset _ _)
  have an : a ∉ t := fun h => notMem_erase _ _ (sub.1 h)
  split at ht
  · apply minimal (insert a t) ⟨insert_subset ha ts,?_⟩ (insert_nonempty _ _)
    · rw [sum_insert an,add_comm,ht]
    · intro h
      apply sub.2
      intro i hi
      exact (mem_insert.mp (h (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
  · rw [add_zero] at ht
    exact minimal t ⟨ts,fun h => an (h ha)⟩ ne ht

set_option maxHeartbeats 600000 in
theorem allPairs (schmidt : EffectiveSchmidt) {C N : ℕ} (hc : finrank ℚ K ≤ C)
    (S : Finset (FinitePlace K)) (y : I → K) (m : ℕ) (hm : m ≤ N+1)
    (s : Finset I) (hs : s.card ≤ m) (nz : ∀ i ∈ s, y i ≠ 0)
    (unit : ∀ v ∉ S, ∀ i ∈ s, v (y i) = 1)
    (W : ℝ) (hw : charge S ≤ W) (c : I → K) (sm : ∀ i ∈ s, logHeight₁ (c i) ≤ W)
    (rel : ∑ i ∈ s, c i * y i = 0)
    (minimal : ∀ t : Finset I, t ⊂ s → t.Nonempty → ∑ i ∈ t, c i * y i ≠ 0)
    (i j : I) (hi : i ∈ s) (hj : j ∈ s) :
    logHeight₁ (y i / y j) ≤ (step C (N+1) : ℝ)^m * W := by
  classical
  induction m generalizing s W c i j with
  | zero => exact absurd (card_pos.mpr ⟨i,hi⟩) (not_lt.mpr hs)
  | succ m ih =>
    have dw := (charge_ge S).trans hw
    have wp : 0 ≤ W := (Nat.cast_nonneg _).trans dw
    by_cases he : i = j
    · rw [he,div_self (nz j hj),logHeight₁_one]; positivity
    have cn (l) (hl : l ∈ s) : c l ≠ 0 := by
      intro h
      have sub : ({l} : Finset I) ⊂ s :=
        ssubset_iff_of_subset (singleton_subset_iff.mpr hl)
          |>.mpr (by by_cases e : l = i
                     · exact ⟨j,hj,by simp [e,Ne.symm he]⟩
                     · exact ⟨i,hi,by simp [Ne.symm e]⟩)
      exact minimal _ sub (by simp) (by simp [h])
    obtain ⟨a,ha,b,hb,ab,small⟩ := onePair schmidt hc S y (N+1) le_rfl s (hs.trans hm)
      ⟨i,hi⟩ nz unit W hw c cn sm rel
    let L := (scale C (N+1) : ℝ)^(N+1)
    let d := fun l => c l + if l = b then c a * (y a / y b) else 0
    let W' := (3 + L) * W
    have lp : 0 ≤ L := by unfold L; positivity
    have Wle : W ≤ W' := le_mul_of_one_le_left wp (by linarith)
    have sm' (l : I) (hl : l ∈ s.erase a) : logHeight₁ (d l) ≤ W' := by
      have lc := sm l (mem_erase.mp hl).2
      by_cases e : l = b
      · rw [show d l = c l + c a * (y a / y b) by simp [d,e]]
        apply (logHeight₁_add_le _ _).trans
        rw [totalWeight_eq_finrank]
        have ht : (finrank ℚ K : ℝ) * log 2 ≤ W :=
          (mul_le_of_le_one_right (Nat.cast_nonneg _)
            (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])).trans dw
        have hq : logHeight₁ (c a * (y a / y b)) ≤ W + L*W :=
          (logHeight₁_mul_le _ _).trans (add_le_add (sm a ha) small)
        unfold W'
        linarith
      · simpa [d,e] using lc.trans Wle
    obtain ⟨rel',min'⟩ := merged s y c rel minimal a b ha hb ab (nz b hb)
    let f (l : I) := if l = a then b else l
    have fp (l : I) (hl : l ∈ s) : f l ∈ s.erase a := by
      by_cases e : l = a
      · rw [show f l = b by simp [f,e]]; exact mem_erase.mpr ⟨ab.symm,hb⟩
      · simp [f,e,hl]
    have fl (l : I) (hl : l ∈ s) : logHeight₁ (y l / y (f l)) ≤ L*W := by
      by_cases e : l = a
      · simpa [f,e] using small
      · simp only [f,if_neg e,div_self (nz l hl),logHeight₁_one]
        positivity
    have eq := ih (by omega) (s.erase a) (by rw [card_erase_of_mem ha]; omega)
      (fun l h => nz l (mem_erase.mp h).2) (fun v hv l h => unit v hv l (mem_erase.mp h).2)
      W' (hw.trans Wle) d sm' rel' min' (f i) (f j) (fp i hi) (fp j hj)
    have key : y i / y j = (y i / y (f i)) * (y (f i) / y (f j)) / (y j / y (f j)) := by
      have ni := nz _ (mem_erase.mp (fp i hi)).2
      have nj := nz _ (mem_erase.mp (fp j hj)).2
      have n := nz _ hj
      field_simp
    rw [key]
    apply (div_le _ _).trans
    apply (add_le_add ((logHeight₁_mul_le _ _).trans (add_le_add (fl i hi) eq)) (fl j hj)).trans
    have step_eq : (step C (N+1):ℝ) = 3 + 3*L := by
      unfold step L
      push_cast
      rfl
    have step_ge : 1 ≤ (step C (N+1):ℝ) := by rw [step_eq]; linarith
    have pay := le_mul_of_one_le_left (mul_nonneg lp wp) (one_le_pow₀ step_ge (n := m))
    rw [pow_succ]
    change L * W + _ * ((3+L) * W) + L * W ≤ _ * (step C (N+1):ℝ) * W
    generalize (step C (N+1):ℝ) ^ m = P at pay ⊢
    rw [step_eq]
    linarith only [pay]
end UnitDescent

namespace UnitDescent
open NumberField Height Real Finset Module IsDedekindDomain
variable {K I : Type} [Field K] [NumberField K]

theorem sunit (schmidt : EffectiveSchmidt) {C N : ℕ} (hc : finrank ℚ K ≤ C)
    (s : Finset I) (hs : s.card ≤ N+1) (y : I → K) (nz : ∀ i ∈ s, y i ≠ 0)
    (rel : ∑ i ∈ s, y i = 0)
    (minimal : ∀ t : Finset I, t ⊂ s → t.Nonempty → ∑ i ∈ t, y i ≠ 0)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (unit : ∀ v ∉ S, ∀ i ∈ s, v.valuation K (y i) = 1)
    (u : ℝ) (hu : 1 ≤ u) (hcost : log |(discr K : ℝ)| +
      (∑ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ)) ≤ u)
    (i j : I) (hi : i ∈ s) (hj : j ∈ s) :
    logHeight₁ (y i / y j) ≤ bound C N * u := by
  classical
  let e : HeightOneSpectrum (𝓞 K) ≃ FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm
  let T := S.map e.toEmbedding
  have out (v : FinitePlace K) (hv : v ∉ T) (l) (hl : l ∈ s) : v (y l) = 1 := by
    obtain ⟨w,rfl⟩ := e.surjective v
    have hw : w ∉ S := fun h => hv (mem_map.mpr ⟨w,h,rfl⟩)
    rw [show e w (y l) = ‖FinitePlace.embedding w (y l)‖ from rfl, FinitePlace.norm_embedding',
      NNReal.coe_eq_one]
    exact (WithZeroMulInt.toNNReal_eq_one_iff _ _
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w).ne').mpr (unit w hw l hl)
  let W := ((C:ℝ)+C+1)*u
  have hw : charge T ≤ W := by
    unfold charge T
    rw [sum_map]
    simp only [Equiv.toEmbedding_apply, show ∀ w, (e w).maximalIdeal = w from
      fun w => e.symm_apply_apply w]
    have dh : 0 ≤ log |(discr K : ℝ)| := log_nonneg (by
      exact_mod_cast Int.one_le_abs (discr_ne_zero K))
    have sh : 0 ≤ ∑ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ) :=
      sum_nonneg fun v _ => log_natCast_nonneg _
    have dc : (finrank ℚ K : ℝ) ≤ C := by exact_mod_cast hc
    have t := mul_le_mul dc (show log |(discr K : ℝ)| ≤ u by linarith) dh (Nat.cast_nonneg _)
    have q := le_mul_of_one_le_right (Nat.cast_nonneg C : (0:ℝ) ≤ C) hu
    unfold W
    linarith
  have wp := (Nat.cast_nonneg _).trans ((charge_ge T).trans hw)
  have h := allPairs schmidt hc T y (N+1) le_rfl s hs nz out W hw (fun _ => 1)
    (fun _ _ => by rw [logHeight₁_one]; exact wp) (by simpa using rel)
    (by simpa using minimal) i j hi hj
  unfold bound
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_add,Nat.cast_one,mul_assoc]
  exact h
end UnitDescent

namespace ZeroSearch
open OMA.S_mo_81906 MvPolynomial Encodable

abbrev W := List ℕ
abbrev P := List (ℤ × W)
abbrev A := MvPolynomial ℕ ℚ

def raw {k} (p : PolyCode k) : P := p.map fun t => (t.1, t.2.map Fin.val)

def val {R : Type} [CommRing R] (p : P) (x : ℕ → R) : R :=
  (p.map fun t => (t.1 : R) * (t.2.map x).prod).sum

theorem raw_val {k} {R : Type} [CommRing R] (p : PolyCode k) (x : ℕ → R) :
    val (raw p) x = evalCode p (fun i => x i) := by
  simp [val, raw, evalCode, List.map_map, Function.comp_def]

theorem map_val {R S : Type} [CommRing R] [CommRing S] (p : P) (x : ℕ → R) (f : R →+* S) :
    f (val p x) = val p (f ∘ x) := by
  simp [val, map_list_sum, map_list_prod, Function.comp_def]

theorem val_add {R : Type} [CommRing R] (p q : P) (x : ℕ → R) :
    val (p ++ q) x = val p x + val q x := by simp [val]

def times (p q : P) : P :=
  p.flatMap fun t => q.map fun u => (t.1 * u.1, t.2 ++ u.2)

theorem times_val {R : Type} [CommRing R] (p q : P) (x : ℕ → R) :
    val (times p q) x = val p x * val q x := by
  induction p with
  | nil => simp [times, val]
  | cons t p ih =>
    rw [show times (t :: p) q = (q.map fun u => (t.1 * u.1, t.2 ++ u.2)) ++ times p q by
      simp only [times, List.flatMap_cons]]
    rw [val_add, ih]
    simp only [val, List.map_cons, List.sum_cons, add_mul, add_left_inj, List.map_map,
      Function.comp_def, List.map_append, List.prod_append, Int.cast_mul]
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro u _
    ring

def co (n : ℤ) : P := [(n, [])]

theorem co_val {R : Type} [CommRing R] (n : ℤ) (x : ℕ → R) :
    val (co n) x = (n : R) := by simp [co, val]

def expand (p : P) (w : List W) : P :=
  p.map fun t => (t.1, t.2.flatMap fun i => w.getD i [])

theorem expand_val {R : Type} [CommRing R] (p : P) (w : List W) (x : ℕ → R) :
    val (expand p w) x = val p (fun i => ((w.getD i []).map x).prod) := by
  have aux (l : W) : ((l.flatMap fun i => w.getD i []).map x).prod =
      (l.map fun i => ((w.getD i []).map x).prod).prod := by
    induction l with
    | nil => rfl
    | cons j l ih => simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
      List.prod_cons, ih]
  simp only [expand, val, List.map_map, Function.comp_def, aux]

noncomputable def deg (w : W) : ℕ →₀ ℕ := (w : Multiset ℕ).toFinsupp

theorem dcount (w : W) (i : ℕ) : deg w i = w.count i := by simp [deg]

theorem dprod (w : W) : (w.map (X : ℕ → A)).prod = monomial (deg w) 1 := by
  induction w with
  | nil => simp [deg, Multiset.toFinsupp_zero, ← one_def]
  | cons i w h =>
    have he : deg (i :: w) = Finsupp.single i 1 + deg w := by
      change Multiset.toFinsupp ({i} + (w : Multiset ℕ)) = _
      rw [map_add, Multiset.toFinsupp_singleton]
      rfl
    rw [List.map_cons, List.prod_cons, h, he, monomial_single_add, pow_one]

def same (a b : W) : Bool := (a ++ b).all fun i => a.count i == b.count i

theorem same_spec (a b : W) : same a b = true ↔ deg a = deg b := by
  simp only [same, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h
    ext i
    rw [dcount, dcount]
    by_cases hi : i ∈ a ++ b
    · exact h i hi
    simp at hi
    simp [List.count_eq_zero_of_not_mem, hi]
  · intro h i _
    rw [← dcount, ← dcount, h]

def getCoeff (p : P) (w : W) : ℤ :=
  p.foldr (fun t z => if same t.2 w then t.1 + z else z) 0

theorem getCoeff_spec (p : P) (w : W) :
    coeff (deg w) (val p X : A) = (getCoeff p w : ℚ) := by
  induction p with
  | nil => simp [val, getCoeff]
  | cons t p ih =>
    change coeff _ ((t.1 : A) * (t.2.map X).prod + val p X) = _
    rw [coeff_add, ih, dprod, ← map_intCast (C : ℚ →+* A), C_mul_monomial, coeff_monomial]
    change _ = ((if same t.2 w then t.1 + getCoeff p w else getCoeff p w : ℤ) : ℚ)
    simp only [same_spec]
    split <;> simp_all

def isZero (p : P) : Bool := p.all fun t => getCoeff p t.2 == 0

theorem zero_spec (p : P) : isZero p = true ↔ (val p X : A) = 0 := by
  simp only [isZero, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h
    apply MvPolynomial.ext
    intro d
    rw [coeff_zero]
    by_cases ht : ∃ t ∈ p, deg t.2 = d
    · obtain ⟨t, ht, rfl⟩ := ht
      rw [getCoeff_spec, h t ht, Int.cast_zero]
    clear h
    push Not at ht
    induction p with
    | nil => simp [val]
    | cons t p ih =>
      change coeff _ ((t.1 : A) * (t.2.map X).prod + val p X) = _
      rw [coeff_add, ih (fun u hu => ht u (List.mem_cons_of_mem _ hu)), dprod,
        ← map_intCast (C : ℚ →+* A), C_mul_monomial, coeff_monomial,
        if_neg (ht t List.mem_cons_self), add_zero]
  · intro h t _
    have he := getCoeff_spec p t.2
    rw [h, coeff_zero] at he
    exact_mod_cast he.symm

local instance intPrim : Primcodable ℤ := Primcodable.ofEquiv ℕ Equiv.intEquivNat

open Primrec

theorem posPrim : Primrec (fun z : ℤ => z.toNat) := by
  have h : Primrec (fun z : ℤ => encode z) := Primrec.encode
  refine (Primrec.ite (Primrec.eq.comp (nat_mod.comp h (const 2)) (const 0))
    (nat_div.comp h (const 2)) (const 0)).of_eq ?_
  rintro (n|n)
  · change (if 2*n % 2 = 0 then 2*n / 2 else 0) = n
    split <;> omega
  · change (if (2*n+1) % 2 = 0 then (2*n+1) / 2 else 0) = 0
    split <;> omega

theorem negPrim : Primrec (fun z : ℤ => (-z).toNat) := by
  have h : Primrec (fun z : ℤ => encode z) := Primrec.encode
  refine (Primrec.ite (Primrec.eq.comp (nat_mod.comp h (const 2)) (const 0))
    (const 0) (nat_add.comp (nat_div.comp h (const 2)) (const 1))).of_eq ?_
  rintro (n|n)
  · change (if 2*n % 2 = 0 then 0 else 2*n / 2 + 1) = (-(n : ℤ)).toNat
    split <;> omega
  · change (if (2*n+1) % 2 = 0 then 0 else (2*n+1) / 2 + 1) = (-Int.negSucc n).toNat
    split <;> omega

theorem diffPrim : Primrec₂ (fun n m : ℕ => (n : ℤ) - m) := by
  apply Primrec₂.encode_iff.mp
  have h (z : ℤ) : encode z =
      if 0 ≤ z then 2*z.toNat else 2*(-z).toNat - 1 := by
    cases z with
    | ofNat n =>
      change (2*n : ℕ) = if 0 ≤ (n : ℤ) then 2*(n : ℤ).toNat else 2*(-(n : ℤ)).toNat - 1
      split <;> omega
    | negSucc n => change (2*n+1 : ℕ) = _; split <;> omega
  refine (Primrec.ite (nat_le.comp (snd : Primrec (@Prod.snd ℕ ℕ)) fst)
    (nat_mul.comp (const 2) (nat_sub.comp fst snd))
    (nat_sub.comp (nat_mul.comp (const 2) (nat_sub.comp snd fst)) (const 1))).of_eq ?_
  rintro ⟨n,m⟩
  dsimp
  rw [h]
  split <;> split <;> omega

theorem addPrim : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  refine (diffPrim.comp (nat_add.comp (posPrim.comp fst) (posPrim.comp snd))
    (nat_add.comp (negPrim.comp fst) (negPrim.comp snd))).of_eq ?_
  rintro ⟨a,b⟩
  dsimp
  omega

theorem mulPrim : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  refine (diffPrim.comp (nat_add.comp (nat_mul.comp (posPrim.comp fst) (posPrim.comp snd))
    (nat_mul.comp (negPrim.comp fst) (negPrim.comp snd)))
    (nat_add.comp (nat_mul.comp (posPrim.comp fst) (negPrim.comp snd))
    (nat_mul.comp (negPrim.comp fst) (posPrim.comp snd)))).of_eq ?_
  rintro ⟨a,b⟩
  dsimp
  have h (z : ℤ) : (z.toNat : ℤ) = z + (-z).toNat := by omega
  rw [h a, h b]
  ring

theorem allPrim {α β : Type} [Primcodable α] [Primcodable β] {l : α → List β}
    {g : α → β → Bool} (hl : Primrec l) (hg : Primrec₂ g) :
    Primrec fun a => (l a).all (g a) := by
  refine (list_foldr (h := fun a t => g a t.1 && t.2) hl (const true)
    (Primrec.and.comp (hg.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq ?_
  intro a
  induction l a <;> simp [*]

theorem countPrim : Primrec₂ (fun l : W => fun i => l.count i) := by
  refine (list_foldr (h := fun a : W × ℕ => fun t : ℕ × ℕ =>
    if t.1 = a.2 then t.2 + 1 else t.2) fst (const 0)
    (Primrec.ite (Primrec.eq.comp (fst.comp snd) (snd.comp fst))
      (nat_add.comp (snd.comp snd) (const 1)) (snd.comp snd)).to₂).of_eq ?_
  rintro ⟨l,i⟩
  dsimp
  induction l with
  | nil => simp
  | cons j l ih =>
    by_cases hj : j = i <;> simp [hj, ih]

theorem samePrim : Primrec₂ same :=
  allPrim (list_append.comp fst snd)
    (Primrec.beq.comp (countPrim.comp (fst.comp fst) snd)
      (countPrim.comp (snd.comp fst) snd)).to₂

theorem coeffPrim : Primrec₂ getCoeff :=
  list_foldr fst (const 0)
    (Primrec.ite (Primrec.eq.comp
      (samePrim.comp (snd.comp (fst.comp snd)) (snd.comp fst)) (const true))
      (addPrim.comp (fst.comp (fst.comp snd)) (snd.comp snd)) (snd.comp snd)).to₂

theorem zeroPrim : Primrec isZero :=
  allPrim Primrec.id (Primrec.beq.comp (coeffPrim.comp fst (snd.comp snd)) (const 0)).to₂

theorem timesPrim : Primrec₂ times :=
  list_flatMap fst (list_map (snd.comp fst)
    ((mulPrim.comp (fst.comp (snd.comp fst)) (fst.comp snd)).pair
      (list_append.comp (snd.comp (snd.comp fst)) (snd.comp snd))).to₂).to₂

theorem expandPrim : Primrec₂ expand :=
  list_map fst ((fst.comp snd).pair (list_flatMap (snd.comp snd)
    ((list_getD []).comp (snd.comp (fst.comp fst)) snd).to₂)).to₂

abbrev Cert := List (P × ℕ)

def lin (l : List P) (c : Cert) : P := c.flatMap fun t => times t.1 (l.getD t.2 [])

theorem lin_cons (l : List P) (q : P) (i : ℕ) (c : Cert) :
    val (lin l ((q,i) :: c)) (X : ℕ → A) =
      val q X * val (l.getD i []) X + val (lin l c) X := by
  simp only [lin, List.flatMap_cons, val_add, times_val]

theorem lin_scale (l : List P) (p : P) (c : Cert) :
    val (lin l (c.map fun t => (times p t.1, t.2))) (X : ℕ → A) =
      val p X * val (lin l c) X := by
  induction c with
  | nil => simp [lin, val]
  | cons t c ih =>
    rcases t with ⟨q,i⟩
    rw [List.map_cons, lin_cons, lin_cons, ih, times_val, mul_add, mul_assoc]

theorem clearDen (p : A) :
    ∃ d : ℕ, 0 < d ∧ ∃ q : P, val q X = (d : A) * p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨r.den, r.den_pos, co r.num, ?_⟩
    have h : (r.num : ℚ) = (r.den : ℚ) * r := by
      rw [mul_comm]
      exact (div_eq_iff (by exact_mod_cast r.den_ne_zero : (r.den : ℚ) ≠ 0)).mp r.num_div_den
    simpa only [co_val, map_mul, map_natCast, map_intCast] using
      congrArg (C : ℚ →+* A) h
  | add p q hp hq =>
    obtain ⟨d,hd,a,ha⟩ := hp
    obtain ⟨e,he,b,hb⟩ := hq
    refine ⟨d*e, Nat.mul_pos hd he, times (co e) a ++ times (co d) b, ?_⟩
    rw [val_add, times_val, times_val, co_val, co_val, ha, hb]
    push_cast
    ring
  | mul_X p i hp =>
    obtain ⟨d,hd,a,ha⟩ := hp
    refine ⟨d, hd, times a [(1,[i])], ?_⟩
    rw [times_val, ha]
    simp [val, mul_assoc]

theorem span_cert {n} (l : List (PolyCode n)) (p : MvPolynomial (Fin n) ℚ)
    (h : p ∈ Ideal.span {q | q ∈ l.map (fun t => (evalCode t X : MvPolynomial (Fin n) ℚ))}) :
    ∃ d : ℕ, 0 < d ∧ ∃ c : Cert, val (lin (l.map raw) c) X = (d : A) * rename Fin.val p := by
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    obtain ⟨i,hi,hit⟩ := List.mem_iff_getElem.mp ht
    refine ⟨1, Nat.one_pos, [(co 1,i)], ?_⟩
    rw [lin_cons, co_val, List.getD_eq_getElem _ _ (by simpa using hi),
      List.getElem_map, hit, raw_val]
    simp [lin, val, evalCode, map_list_sum, map_list_prod, Function.comp_def]
  | zero => exact ⟨1, Nat.one_pos, [], by simp [lin, val]⟩
  | add p q _ _ hp hq =>
    obtain ⟨d,hd,a,ha⟩ := hp
    obtain ⟨e,he,b,hb⟩ := hq
    refine ⟨d*e, Nat.mul_pos hd he,
      (a.map fun t => (times (co e) t.1, t.2)) ++
      (b.map fun t => (times (co d) t.1, t.2)), ?_⟩
    rw [show ∀ x y, lin (l.map raw) (x ++ y) = lin (l.map raw) x ++ lin (l.map raw) y by
          intros; simp [lin], val_add, lin_scale, lin_scale, ha, hb, co_val, co_val, map_add]
    push_cast
    ring
  | smul r p _ hp =>
    obtain ⟨d,hd,a,ha⟩ := hp
    obtain ⟨e,he,b,hb⟩ := clearDen (rename Fin.val r)
    refine ⟨d*e, Nat.mul_pos hd he, a.map fun t => (times b t.1, t.2), ?_⟩
    rw [lin_scale, hb, ha, smul_eq_mul, map_mul, Nat.cast_mul]
    ring

section
variable {r k : ℕ} (g : Fin r → ℂˣ)

def coords : Fin (r+r) → ℂ :=
  Fin.addCases (fun i => (g i : ℂ)) (fun i => (↑(g i)⁻¹ : ℂ))

theorem word_of_mem {x : ℂˣ} (h : x ∈ Subgroup.closure (Set.range g)) :
    ∃ w : List (Fin (r+r)), (w.map (coords g)).prod = (x : ℂ) := by
  let M (z : ℂˣ) := ∃ w : List (Fin (r+r)), (w.map (coords g)).prod = (z : ℂ)
  have mul {u v} (hu : M u) (hv : M v) : M (u*v) := by
    obtain ⟨a,ha⟩ := hu
    obtain ⟨b,hb⟩ := hv
    exact ⟨a ++ b, by simp [ha,hb]⟩
  suffices M x ∧ M x⁻¹ from this.1
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨⟨[Fin.castAdd r i], by simp [coords]⟩, ⟨[Fin.natAdd r i], by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, coords, Fin.addCases_right]⟩⟩
  | one => exact ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩
  | mul x y _ _ a b => exact ⟨mul a.1 b.1, by rw [mul_inv_rev]; exact mul b.2 a.2⟩
  | inv x _ a => exact ⟨a.2, by rw [inv_inv]; exact a.1⟩

def extCoord (i : ℕ) : ℂ := if h : i < r+r then coords g ⟨i,h⟩ else 1

theorem ext_at (i : Fin (r+r)) : extCoord g i = coords g i := by
  simp [extCoord, i.isLt]

theorem realize (w : W) :
    ∃ x ∈ Subgroup.closure (Set.range g), (x : ℂ) = (w.map (extCoord g)).prod := by
  induction w with
  | nil => exact ⟨1, one_mem _, by simp⟩
  | cons j w ih =>
    obtain ⟨x,hx,ex⟩ := ih
    have : ∃ y ∈ Subgroup.closure (Set.range g), (y : ℂ) = extCoord g j := by
      by_cases hj : j < r+r
      · rw [show extCoord g j = coords g ⟨j,hj⟩ from ext_at g ⟨j,hj⟩]
        generalize (⟨j,hj⟩ : Fin (r+r)) = i
        refine Fin.addCases ?_ ?_ i
        · intro a
          exact ⟨g a, Subgroup.subset_closure ⟨a,rfl⟩, by simp [coords]⟩
        · intro a
          exact ⟨(g a)⁻¹, inv_mem (Subgroup.subset_closure ⟨a,rfl⟩), by simp only [coords, Fin.addCases_right]⟩
      · exact ⟨1, one_mem _, by simp [extCoord,hj]⟩
    obtain ⟨y,hy,ey⟩ := this
    exact ⟨y*x, mul_mem hy hx, by simp [ex,ey]⟩
end

-- 证书依次记录代入的单词、非零整数和关系式的多项式线性组合。
abbrev Witness := List W × ℤ × Cert

def verify (l : List P) (p : P) (s : Witness) : Bool :=
  !(s.2.1 == 0) && isZero (lin l s.2.2 ++ times (co s.2.1) (expand p s.1))

theorem verify_iff (l : List P) (p : P) (w : List W) (d : ℤ) (c : Cert) :
    verify l p (w,d,c) = true ↔ d ≠ 0 ∧
      val (lin l c) X + (d : A) * val (expand p w) X = 0 := by
  simp [verify, zero_spec, val_add, times_val, co_val]

theorem verifyPrim : Primrec₂ (fun t : List P × P => verify t.1 t.2) := by
  have hl : Primrec₂ lin := list_flatMap snd
    (timesPrim.comp (fst.comp snd) ((list_getD []).comp (fst.comp fst) (snd.comp snd))).to₂
  have hc : Primrec co := list_cons.comp (Primrec.id.pair (const [])) (const [])
  exact Primrec.and.comp
    (Primrec.not.comp (Primrec.beq.comp (fst.comp (snd.comp snd)) (const 0)))
    (zeroPrim.comp (list_append.comp
      (hl.comp (fst.comp fst) (snd.comp (snd.comp snd)))
      (timesPrim.comp (hc.comp (fst.comp (snd.comp snd)))
        (expandPrim.comp (snd.comp fst) (fst.comp snd)))))

section
variable {r k : ℕ} {l : List (PolyCode (r+r))} {g : Fin r → ℂˣ}

theorem relation_zero (h : Presents l g) {t : PolyCode (r+r)} (ht : t ∈ l) :
    val (raw t) (extCoord g) = 0 := by
  have he : (evalCode t X : MvPolynomial (Fin (r+r)) ℚ) ∈
      RingHom.ker (eval₂Hom (algebraMap ℚ ℂ) (coords g)) := by
    rw [← show _ = RingHom.ker (eval₂Hom (algebraMap ℚ ℂ) (coords g)) from h]
    exact Ideal.subset_span (List.mem_map.mpr ⟨t, ht, rfl⟩)
  rw [RingHom.mem_ker] at he
  rw [raw_val]
  simpa only [evalCode, map_list_sum, map_list_prod, List.map_map, map_mul, map_intCast, eval₂Hom_X', Function.comp_def, ext_at] using he

theorem lin_zero (h : Presents l g) (c : Cert) : val (lin (l.map raw) c) (extCoord g) = 0 := by
  induction c with
  | nil => simp [lin,val]
  | cons t c ih =>
    have ht : val ((l.map raw).getD t.2 []) (extCoord g) = 0 := by
      by_cases hi : t.2 < (l.map raw).length
      · rw [List.getD_eq_getElem _ _ hi, List.getElem_map]
        exact relation_zero h (List.getElem_mem _)
      · rw [List.getD_eq_default _ _ (le_of_not_gt hi)]
        simp [val]
    simp only [lin, List.flatMap_cons, val_add, times_val, ht, mul_zero, zero_add]
    exact ih

theorem verify_sound (h : Presents l g) (p : PolyCode k) {s : Witness}
    (hv : verify (l.map raw) (raw p) s = true) : HasZero g p := by
  obtain ⟨w,d,c⟩ := s
  obtain ⟨hd,he⟩ := (verify_iff ..).mp hv
  have hz := congrArg (eval₂Hom (algebraMap ℚ ℂ) (extCoord g)) he
  simp only [map_add, map_mul, map_intCast, map_zero, map_val, Function.comp_def,
    eval₂Hom_X', lin_zero h, zero_add] at hz
  have hp := (mul_eq_zero.mp hz).resolve_left (Int.cast_ne_zero.mpr hd)
  rw [expand_val, raw_val] at hp
  choose x hx ex using fun i : Fin k => realize g (w.getD i [])
  exact ⟨x,hx, by simpa only [ex] using hp⟩

theorem verify_complete (h : Presents l g) (p : PolyCode k) (hp : HasZero g p) :
    ∃ s, verify (l.map raw) (raw p) s = true := by
  obtain ⟨x,hx,hz⟩ := hp
  choose w hw using fun i => word_of_mem g (hx i)
  let y : Fin k → MvPolynomial (Fin (r+r)) ℚ := fun i => ((w i).map X).prod
  have he : evalCode p y ∈ RingHom.ker (eval₂Hom (algebraMap ℚ ℂ) (coords g)) := by
    rw [RingHom.mem_ker]
    simpa only [evalCode, y, map_list_sum, map_list_prod, List.map_map, map_mul, map_intCast, eval₂Hom_X', Function.comp_def, hw] using hz
  have H : Ideal.span {q | q ∈ l.map (fun t => (evalCode t X : MvPolynomial (Fin (r+r)) ℚ))} =
      RingHom.ker (eval₂Hom (algebraMap ℚ ℂ) (coords g)) := h
  rw [← H] at he
  obtain ⟨d,hd,c,hc⟩ := span_cert l _ he
  let u := List.ofFn (fun i => (w i).map Fin.val)
  have hu (i : Fin k) : u.getD i [] = (w i).map Fin.val := by
    rw [List.getD_eq_getElem _ _ (by simp [u])]
    simp [u]
  refine ⟨(u,-(d : ℤ),c), (verify_iff ..).mpr ⟨by omega, ?_⟩⟩
  rw [hc, expand_val, raw_val]
  simp only [hu, evalCode, y, map_list_sum, map_list_prod, List.map_map, Function.comp_def,
    map_mul, map_intCast, rename_X, Int.cast_neg, Int.cast_natCast, neg_mul, add_neg_cancel]
end

abbrev Input := ℕ × ℕ × List P × P

theorem map_encode {α β : Type} [Encodable α] [Encodable β] (l : List α)
    (f : α → β) (hf : ∀ a, encode (f a) = encode a) : encode (l.map f) = encode l := by
  induction l <;> simp [*]

theorem raw_encode {k} (p : PolyCode k) : encode (raw p) = encode p := by
  apply map_encode
  intro t
  rw [encode_prod_val, encode_prod_val, map_encode t.2 Fin.val (fun _ => rfl)]

theorem input_eq {r k} (l : List (PolyCode (r+r))) (p : PolyCode k) :
    inputCode l p = encode (r,k,l.map raw,raw p) := by
  simp only [inputCode, encode_prod_val, raw_encode, map_encode l raw raw_encode]

def readInput (n : ℕ) : Input := (decode n).getD default

def test (n m : ℕ) : Bool :=
  verify (readInput n).2.2.1 (readInput n).2.2.2 ((decode m).getD default)

theorem testPrim : Primrec₂ test := by
  have h : Primrec readInput := option_getD_default.comp Primrec.decode
  exact verifyPrim.comp ((snd.comp (snd.comp h)).comp fst)
    (option_getD_default.comp (Primrec.decode.comp snd))

theorem search_spec {r k} {l : List (PolyCode (r+r))} (p : PolyCode k)
    {g : Fin r → ℂˣ} (h : Presents l g) :
    (∃ m, test (inputCode l p) m = true) ↔ HasZero g p := by
  have hi : readInput (inputCode l p) = (r,k,l.map raw,raw p) := by
    rw [input_eq, readInput, encodek]
    rfl
  simp only [test, hi]
  constructor
  · rintro ⟨m,hm⟩
    exact verify_sound h p hm
  · intro hz
    obtain ⟨s,hs⟩ := verify_complete h p hz
    exact ⟨encode s, by simpa only [encodek, Option.getD_some] using hs⟩

open Nat.Partrec (Code)

def Rejects : Prop :=
  ∃ c : Code, ∀ (r k : ℕ) (l : List (PolyCode (r+r))) (p : PolyCode k)
    (g : Fin r → ℂˣ), Presents l g → (0 ∈ c.eval (inputCode l p) ↔ ¬HasZero g p)

abbrev QB := AlgebraicClosure ℚ
abbrev Words (r k : ℕ) := Fin k → List (Fin (r+r))

noncomputable def wordPoly {r k} (p : PolyCode k) (w : Words r k) :
    MvPolynomial (Fin (r+r)) ℚ :=
  evalCode p (fun i => ((w i).map X).prod)

noncomputable def idealOf {n} (l : List (PolyCode n)) : Ideal (MvPolynomial (Fin n) ℚ) :=
  Ideal.span {q | q ∈ l.map (fun t => (evalCode t X : MvPolynomial (Fin n) ℚ))}

theorem words_spec {r k} {l : List (PolyCode (r+r))} {g : Fin r → ℂˣ}
    (h : Presents l g) (p : PolyCode k) :
    HasZero g p ↔ ∃ w : Words r k, wordPoly p w ∈ idealOf l := by
  have H : idealOf l = RingHom.ker (eval₂Hom (algebraMap ℚ ℂ) (coords g)) := h
  simp only [H, RingHom.mem_ker, wordPoly, evalCode, map_list_sum, map_list_prod,
    List.map_map, Function.comp_def, map_mul, map_intCast, eval₂Hom_X']
  constructor
  · rintro ⟨x,hx,hz⟩
    choose w hw using fun i => word_of_mem g (hx i)
    exact ⟨w, by simpa only [hw, evalCode] using hz⟩
  · rintro ⟨w,hw⟩
    choose x hx ex using fun i => realize g ((w i).map Fin.val)
    have hx' (i) : (x i : ℂ) = ((w i).map (coords g)).prod := by
      rw [ex]
      simp only [List.map_map, Function.comp_def, ext_at]
    exact ⟨x,hx,by simpa only [evalCode, hx'] using hw⟩

theorem prime_of_presents {r} {l : List (PolyCode (r+r))} {g : Fin r → ℂˣ}
    (h : Presents l g) : (idealOf l).IsPrime := by
  rw [show idealOf l = RingHom.ker (eval₂Hom (algebraMap ℚ ℂ) (coords g)) from h]
  exact RingHom.ker_isPrime _

theorem algebraic_test {r k} {l : List (PolyCode (r+r))} {g : Fin r → ℂˣ}
    (h : Presents l g) (p : PolyCode k) :
    HasZero g p ↔ ∃ w : Words r k, ∀ y ∈ zeroLocus QB (idealOf l),
      aeval y (wordPoly p w) = 0 := by
  have := prime_of_presents h
  rw [words_spec h p]
  simp only [← mem_vanishingIdeal_iff, IsPrime.vanishingIdeal_zeroLocus]

theorem finite_avoidance {r k} {l : List (PolyCode (r+r))} {g : Fin r → ℂˣ}
    (h : Presents l g) (p : PolyCode k) :
    ¬HasZero g p ↔ ∀ S : Finset (Words r k), ∃ y ∈ zeroLocus QB (idealOf l),
      ∀ w ∈ S, aeval y (wordPoly p w) ≠ 0 := by
  classical
  have := prime_of_presents h
  constructor
  · intro hn S
    by_contra! hz
    have hm : (∏ w ∈ S, wordPoly p w) ∈ vanishingIdeal ℚ (zeroLocus QB (idealOf l)) := by
      rw [mem_vanishingIdeal_iff]
      intro y hy
      rw [map_prod, Finset.prod_eq_zero_iff]
      exact hz y hy
    rw [IsPrime.vanishingIdeal_zeroLocus] at hm
    have H : idealOf l = RingHom.ker (eval₂Hom (algebraMap ℚ ℂ) (coords g)) := h
    rw [H, RingHom.mem_ker, map_prod, Finset.prod_eq_zero_iff] at hm
    obtain ⟨w,_,hw⟩ := hm
    exact hn ((words_spec h p).mpr ⟨w, by rwa [H, RingHom.mem_ker]⟩)
  · intro hf hzero
    obtain ⟨w,hw⟩ := (algebraic_test h p).mp hzero
    obtain ⟨y,hy,he⟩ := hf {w}
    exact he w (Finset.mem_singleton_self w) (hw y hy)


open MvPolynomial Module Filter
open scoped BigOperators

/-- 在次数有界的数域中，所有单位根的阶有公共倍数。 -/
theorem bounded_torsion (d : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ d → ∀ x : K, IsOfFinOrder x → x ^ N = 1 := by
  classical
  let C := (d+1) ^ (d+1)
  refine ⟨(d * C).factorial, Nat.factorial_pos _, ?_⟩
  intro K _ _ hK x hx
  let n := orderOf x
  have hn : 0 < n := hx.orderOf_pos
  have : NeZero n := ⟨hn.ne'⟩
  have hφ : n.totient ≤ d := by
    have e := (IsPrimitiveRoot.orderOf x).minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat hn)
    rw [← Polynomial.natDegree_cyclotomic n ℚ, e]
    exact (minpoly.natDegree_le x).trans hK
  have bound (p : ℕ) (hp : p ∈ n.primeFactors) : p ≤ d+1 := by
    obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hp
    have h := Nat.le_of_dvd (Nat.totient_pos.mpr hn) (Nat.totient_dvd_of_dvd dvd)
    rw [Nat.totient_prime prime] at h
    omega
  have hc : n.primeFactors.card ≤ d+1 := by
    have e : n.primeFactors ⊆ Finset.Icc 1 (d+1) :=
      fun p hp => Finset.mem_Icc.mpr ⟨(Nat.mem_primeFactors.mp hp).1.pos, bound _ hp⟩
    simpa using Finset.card_le_card e
  have prod : (∏ p ∈ n.primeFactors, p) ≤ C := by
    refine (Finset.prod_le_prod' bound).trans ?_
    rw [Finset.prod_const]
    exact Nat.pow_le_pow_right (by omega) hc
  have nd : n ≤ d*C := by
    refine le_trans ?_ (Nat.mul_le_mul hφ prod)
    rw [Nat.totient_mul_prod_primeFactors]
    exact Nat.le_mul_of_pos_right _ (Finset.prod_pos (fun p hp =>
      Nat.sub_pos_of_lt (Nat.mem_primeFactors.mp hp).1.one_lt))
  exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_factorial hn nd)

/-- 有限生成的有理整域由次数一致有界的数域特化分离。 -/
theorem bounded_points (R : Type) [CommRing R] [IsDomain R] [Algebra ℚ R]
    [Algebra.FiniteType ℚ R] :
    ∃ d : ℕ, ∀ a : R, a ≠ 0 → ∃ (K : Type) (_ : Field K) (_ : NumberField K)
      (φ : R →ₐ[ℚ] K), finrank ℚ K ≤ d ∧ φ a ≠ 0 := by
  classical
  obtain ⟨n,g,inj,fin⟩ := exists_finite_inj_algHom_of_fg ℚ R
  let A := MvPolynomial (Fin n) ℚ
  let : Algebra A R := g.toRingHom.toAlgebra
  have : Module.Finite A R := fin
  obtain ⟨s,hs⟩ := (Module.Finite.fg_top (R := A) (M := R))
  refine ⟨s.card, fun a ha => ?_⟩
  obtain ⟨p,hp,b,hb⟩ := (Algebra.IsIntegral.isIntegral (R := A) a).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero ha)
  obtain ⟨x,hx⟩ : ∃ x : Fin n → ℚ, eval x p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun x => by rw [h, map_zero])
  have : (RingHom.ker (eval x)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (fun z => ⟨C z, eval_C z⟩)
  obtain ⟨I,hI,hc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := R) (RingHom.ker (eval x)) (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp (show Function.Injective (algebraMap A R) from inj)]
      exact bot_le)
  let K := R ⧸ I
  let : Field K := Ideal.Quotient.field I
  let f : R →ₐ[ℚ] K := Ideal.Quotient.mkₐ ℚ I
  have reduce (q : A) : f (algebraMap A R q) = algebraMap ℚ K (eval x q) := by
    have mem : q - C (eval x q) ∈ RingHom.ker (eval x) := by
      rw [RingHom.mem_ker, map_sub, eval_C, sub_self]
    rw [← hc, Ideal.mem_comap, map_sub] at mem
    have eq : f (algebraMap A R q) = f (g (algebraMap ℚ A (eval x q))) :=
      Ideal.Quotient.eq.mpr mem
    rw [eq,g.commutes,f.commutes]
  let t := s.image f
  have span : Submodule.span ℚ (t : Set K) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro z
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℚ I z
    have hu : u ∈ Submodule.span A (s : Set R) := by rw [hs]; trivial
    change f u ∈ _
    induction hu using Submodule.span_induction with
    | mem u hu => exact Submodule.subset_span (Finset.mem_image.mpr ⟨u,hu,rfl⟩)
    | zero => simp
    | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | smul q u _ hu =>
      rw [Algebra.smul_def, map_mul, reduce, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hu
  have : Module.Finite ℚ K := ⟨⟨t,span⟩⟩
  have lift (L : Type) [Field L] [CharZero L] (m : Module ℚ L)
      (hm : @Module.Finite ℚ L _ _ m) (h : @finrank ℚ L _ _ m ≤ s.card)
      (u : R →+* L) (hu : u a ≠ 0) :
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (φ : R →ₐ[ℚ] L),
        finrank ℚ L ≤ s.card ∧ φ a ≠ 0 := by
    revert m
    let std : Module ℚ L := inferInstance
    intro m hm h
    have e : m = std := Subsingleton.elim _ _
    subst m
    let φ : R →ₐ[ℚ] L := { u with commutes' := fun q => by simp }
    exact ⟨L, inferInstance, ⟨⟩, φ, h, hu⟩
  refine @lift K _ (charZero_of_injective_algebraMap (algebraMap ℚ K).injective) (inferInstance : Module ℚ K) inferInstance ?_ f.toRingHom ?_
  · have h := finrank_span_le_card (R := ℚ) (t : Set K)
    rw [span, finrank_top] at h
    exact (show finrank ℚ K ≤ t.card by simpa using h).trans Finset.card_image_le
  · intro h
    change f a = 0 at h
    have eq := reduce p
    rw [hb,map_mul,h,zero_mul] at eq
    exact hx ((algebraMap ℚ K).injective (by rw [map_zero,eq]))

open scoped nonZeroDivisors

theorem mul_into {G : Type} [AddCommGroup G] [Module.Finite ℤ G]
    (L M : Submodule ℤ G) (le : L ≤ M) (rank : finrank ℤ M ≤ finrank ℤ L)
    {x : G} (hx : x ∈ M) : ∃ z : ℤ, z ≠ 0 ∧ z • x ∈ L := by
  let U := L.comap M.subtype
  have e : finrank ℤ U = finrank ℤ L := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_eq_right.mpr le]
  have h := U.finrank_quotient_add_finrank
  have zero : finrank ℤ (M ⧸ U) = 0 := by omega
  obtain ⟨z,hz⟩ := Module.finrank_eq_zero_iff_isTorsion.mp zero (x := U.mkQ ⟨x,hx⟩)
  change z.val • U.mkQ ⟨x,hx⟩ = 0 at hz
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
  exact ⟨z.val, nonZeroDivisors.ne_zero z.property, hz⟩

abbrev Vec (n : ℕ) := Fin n → ℤ

noncomputable def diffSpan {W : Type} {n : ℕ} (a : W → Vec n) (s : Set W) :=
  Submodule.span ℤ {v | ∃ w ∈ s, ∃ u ∈ s, v = a w - a u}

/-- 把针对各个特化的“几乎处处相等”同时提升到同一个集合上。 -/
theorem uniform_fiber {W : Type} {n : ℕ} (U : Ultrafilter W)
    (a : W → Vec n) (N : ℕ) (hN : 0 < N) :
    ∀ᶠ w in U, ∀ (M : Type) [AddCommGroup M],
      (∀ y : M, ∀ z : ℤ, z ≠ 0 → z • y = 0 → N • y = 0) →
      ∀ (f : Vec n →ₗ[ℤ] M) (b : M), (∀ᶠ u in U, f (a u) = b) → f (a w) = b := by
  classical
  let q (w : W) (i : Fin n) := a w i / (N : ℤ)
  let r (w : W) (i : Fin n) : Fin N :=
    ⟨(a w i % (N : ℤ)).toNat, by
      have := Int.emod_lt_of_pos (a w i) (show 0 < (N : ℤ) by omega)
      omega⟩
  have dec (w : W) : a w = (fun i => ((r w i).val : ℤ)) + N • q w := by
    ext i
    rw [Pi.add_apply, Pi.smul_apply]
    simp only [r, q, nsmul_eq_mul]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_add_mul_ediv]
  obtain ⟨c,hc⟩ := (Ultrafilter.eventually_exists_iff (f := U)
    (P := fun c w => r w = c)).mp (Eventually.of_forall fun w => ⟨_,rfl⟩)
  obtain ⟨s,hs,minimal⟩ := exists_minimalFor_of_wellFoundedLT
    (fun s : Set W => s ∈ U) (fun s => finrank ℤ (diffSpan q s)) ⟨Set.univ,univ_mem⟩
  filter_upwards [show ∀ᶠ w in U, w ∈ s from hs,hc] with w hw hr
  intro M _ kill f b hb
  let t := {u | u ∈ s ∧ r u = c ∧ f (a u) = b}
  have ht : ∀ᶠ u in U, u ∈ t := (show ∀ᶠ u in U, u ∈ s from hs).and (hc.and hb)
  obtain ⟨u,hu⟩ := ht.exists
  have le : diffSpan q t ≤ diffSpan q s := by
    apply Submodule.span_mono
    rintro x ⟨j,hj,k,hk,e⟩
    exact ⟨j,hj.1,k,hk.1,e⟩
  have rank := minimal (show t ∈ U from ht) (Submodule.finrank_mono le)
  obtain ⟨z,hz,hzx⟩ := mul_into _ _ le rank (Submodule.subset_span
    (show q w - q u ∈ {v | ∃ j ∈ s, ∃ k ∈ s, v = q j - q k} from ⟨w,hw,u,hu.1,rfl⟩))
  have diff (j k : W) (e : r j = r k) : a j - a k = N • (q j - q k) := by
    rw [dec j,dec k,e,add_sub_add_left_eq_sub,smul_sub]
  have zero : diffSpan q t ≤ LinearMap.ker ((N : ℤ) • f) := by
    apply Submodule.span_le.mpr
    rintro x ⟨j,hj,k,hk,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.smul_apply,natCast_zsmul,← map_nsmul,
      ← diff j k (hj.2.1.trans hk.2.1.symm),map_sub,hj.2.2,hk.2.2,sub_self]
  have h := LinearMap.mem_ker.mp (zero hzx)
  rw [LinearMap.smul_apply,map_smul,← mul_smul] at h
  rw [← hu.2.2,← sub_eq_zero,← map_sub,diff w u (hr.trans hu.2.1.symm),map_nsmul]
  exact kill _ _ (mul_ne_zero (Int.ofNat_ne_zero.mpr hN.ne') hz) h

def term {n : ℕ} {K I : Type} [Field K] (f : Vec n →ₗ[ℤ] Additive Kˣ)
    (a : I → ℤ) (x : I → Vec n) (i : I) : K := a i * (f (x i)).toMul.val

/-- 数域上的齐次单位方程仅需定性有限性。 -/
def FiniteRatios : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (f : Vec n →ₗ[ℤ] Additive Kˣ)
    (I : Type) [Fintype I] (a : I → ℤ) (s : Finset I) (i j : I), i ∈ s → j ∈ s →
    Set.Finite {b | ∃ x : I → Vec n, (∑ k ∈ s, term f a x k) = 0 ∧
      (∀ t : Finset I, t ⊂ s → t.Nonempty → ∑ k ∈ t, term f a x k ≠ 0) ∧
      f (x i - x j) = b}

theorem transfer_sum (ratios : FiniteRatios)
    {W I K : Type} [Fintype I] [Field K] [NumberField K] {n : ℕ}
    (U : Ultrafilter W) (x : W → I → Vec n) (w : W)
    (f : Vec n →ₗ[ℤ] Additive Kˣ) (a : I → ℤ)
    (hw : ∀ i j b, (∀ᶠ u in U, f (x u i - x u j) = b) → f (x w i - x w j) = b)
    (s : Finset I) (h : ∀ᶠ u in U, ∑ i ∈ s, term f a (x u) i = 0) :
    ∑ i ∈ s, term f a (x w) i = 0 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    swap
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
    by_cases sub : ∃ t : Finset I, t ⊂ s ∧ t.Nonempty ∧
        ∀ᶠ u in U, ∑ i ∈ t, term f a (x u) i = 0
    · obtain ⟨t,ht,ne,hz⟩ := sub
      have le : s \ t ⊂ s := by
        refine ⟨Finset.sdiff_subset,fun he => ?_⟩
        obtain ⟨i,hi⟩ := ne
        exact (Finset.mem_sdiff.mp (he (ht.1 hi))).2 hi
      have hd : ∀ᶠ u in U, ∑ i ∈ s \ t, term f a (x u) i = 0 := by
        filter_upwards [h,hz] with u hu hv
        rwa [← Finset.sum_sdiff ht.1, hv, add_zero] at hu
      rw [← Finset.sum_sdiff ht.1, ih t ht hz, ih _ le hd, add_zero]
    have minimal : ∀ᶠ u in U, ∀ t : Finset I, t ⊂ s → t.Nonempty →
        ∑ i ∈ t, term f a (x u) i ≠ 0 := by
      apply eventually_all.mpr
      intro t
      by_cases he : t ⊂ s ∧ t.Nonempty
      · have non : ∀ᶠ u in U, ¬ ∑ i ∈ t, term f a (x u) i = 0 :=
          U.eventually_not.mpr (fun hz => sub ⟨t,he.1,he.2,hz⟩)
        exact non.mono fun _ hh _ _ => hh
      exact Eventually.of_forall fun _ ht hn => (he ⟨ht,hn⟩).elim
    obtain ⟨j,hj⟩ := hs
    have he : ∀ᶠ u in U, ∀ i ∈ s, f (x u i - x u j) = f (x w i - x w j) := by
      apply (eventually_all_finset _).mpr
      intro i hi
      have fin := ratios K n f I a s i j hi hj
      obtain ⟨b,_,hb⟩ := (U.eventually_exists_mem_iff (P := fun b u => f (x u i - x u j) = b)
        fin).mp ((h.and minimal).mono (fun u hu => ⟨_,⟨x u,hu.1,hu.2,rfl⟩,rfl⟩))
      rwa [hw i j b hb]
    obtain ⟨u,hu,eq⟩ := (h.and he).exists
    apply mul_right_cancel₀ (f (x u j)).toMul.ne_zero
    rw [zero_mul, ← zero_mul ((f (x w j)).toMul.val), ← hu, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have e := eq i hi
    rw [map_sub,map_sub] at e
    have v := congrArg (fun z : Additive Kˣ => z.toMul.val) e
    simp only [toMul_sub,Units.val_div_eq_div_val] at v
    rw [div_eq_div_iff (f (x u j)).toMul.ne_zero (f (x w j)).toMul.ne_zero] at v
    rw [term,term,mul_assoc,mul_assoc,v]

theorem compact_sums (ratios : FiniteRatios) {W I R : Type} [Fintype I]
    [CommRing R] [IsDomain R] [Algebra ℚ R] [Algebra.FiniteType ℚ R]
    {n : ℕ} (a : I → ℤ) (x : W → I → Vec n) (P : W → R)
    (represent : ∀ (K : Type) [Field K] [NumberField K] (φ : R →ₐ[ℚ] K),
      ∃ f : Vec n →ₗ[ℤ] Additive Kˣ, ∀ w, φ (P w) = ∑ i, term f a (x w) i) :
    ∃ T : Finset (R →ₐ[ℚ] AlgebraicClosure ℚ), ∀ w, (∀ φ ∈ T, φ (P w) = 0) → P w = 0 := by
  classical
  obtain ⟨d,points⟩ := bounded_points R
  obtain ⟨N,hN,tors⟩ := bounded_torsion d
  by_contra! bad
  choose v hv ne using bad
  let U := Ultrafilter.of (atTop : Filter (Finset (R →ₐ[ℚ] AlgebraicClosure ℚ)))
  have common : ∀ᶠ T in U, ∀ i j : I, ∀ (M : Type) [AddCommGroup M],
      (∀ y : M, ∀ z : ℤ, z ≠ 0 → z • y = 0 → N • y = 0) →
      ∀ (f : Vec n →ₗ[ℤ] M) (b : M),
        (∀ᶠ S in U, f (x (v S) i - x (v S) j) = b) →
          f (x (v T) i - x (v T) j) = b := by
    exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
      uniform_fiber U (fun S => x (v S) i - x (v S) j) N hN
  obtain ⟨T,hT⟩ := common.exists
  obtain ⟨K,inst,num,φ,hK,hφ⟩ := points _ (ne T)
  obtain ⟨f,hf⟩ := represent K φ
  let ψ := IsAlgClosed.lift (R := ℚ) (S := K) (M := AlgebraicClosure ℚ)
  have ev : ∀ᶠ S in U, φ (P (v S)) = 0 := by
    have ht : ∀ᶠ S in U, ({ψ.comp φ} : Finset _) ≤ S :=
      (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
    filter_upwards [ht] with S hS
    apply ψ.injective
    rw [map_zero]
    exact hv S _ (hS (Finset.mem_singleton_self _))
  have kill (y : Additive Kˣ) (z : ℤ) (hz : z ≠ 0) (hzy : z • y = 0) : N • y = 0 := by
    have hy : IsOfFinOrder y.toMul := isOfFinOrder_iff_zpow_eq_one.mpr ⟨z,hz,
      congrArg Additive.toMul hzy⟩
    obtain ⟨m,hm,em⟩ := isOfFinOrder_iff_pow_eq_one.mp hy
    have e := tors K hK y.toMul.val (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨m,hm,by rw [← Units.val_pow_eq_pow_val,em,Units.val_one]⟩)
    exact Additive.toMul.injective (Units.ext (by simpa using e))
  apply hφ
  rw [hf]
  exact transfer_sum ratios U (fun S => x (v S)) T f a
    (fun i j => hT i j _ kill f) Finset.univ (by simpa only [hf] using ev)

open OMA.S_mo_81906

theorem point_unit {r} {l : List (PolyCode (r+r))} {g : Fin r → ℂˣ}
    (h : Presents l g) {K : Type} [Field K] [Algebra ℚ K]
    (φ : MvPolynomial (Fin (r+r)) ℚ →ₐ[ℚ] K)
    (zero : ∀ q ∈ idealOf l, φ q = 0) (i : Fin (r+r)) : φ (X i) ≠ 0 := by
  have H : idealOf l = RingHom.ker (eval₂Hom (algebraMap ℚ ℂ) (coords g)) := h
  have inv (j : Fin r) :
      φ (X (Fin.castAdd r j)) * φ (X (Fin.natAdd r j)) = 1 := by
    rw [← map_mul, ← sub_eq_zero, ← map_one φ, ← map_sub]
    apply zero
    rw [H,RingHom.mem_ker,map_sub,map_one,map_mul,eval₂Hom_X',eval₂Hom_X']
    simp only [coords,Fin.addCases_left,Fin.addCases_right,Units.mul_inv,sub_self]
  refine Fin.addCases ?_ ?_ i
  · intro j he
    have t := inv j
    rw [he,zero_mul] at t
    exact zero_ne_one t
  · intro j he
    have t := inv j
    rw [he,mul_zero] at t
    exact zero_ne_one t

noncomputable def exponents {r k : ℕ} (p : PolyCode k) (w : Words r k)
    (i : Fin p.length) : Vec (r+r) :=
  (((p.get i).2.flatMap w).map (Pi.basisFun ℤ (Fin (r+r)))).sum

theorem exponents_spec {r k} (p : PolyCode k) {K : Type} [Field K] [Algebra ℚ K]
    (φ : MvPolynomial (Fin (r+r)) ℚ →ₐ[ℚ] K)
    (nz : ∀ i, φ (X i) ≠ 0) :
    ∃ f : Vec (r+r) →ₗ[ℤ] Additive Kˣ, ∀ w : Words r k,
      φ (wordPoly p w) = ∑ i, term f (fun j => (p.get j).1) (exponents p w) i := by
  let u := fun i => Additive.ofMul (Units.mk0 (φ (X i)) (nz i))
  let e := Pi.basisFun ℤ (Fin (r+r))
  let f : Vec (r+r) →ₗ[ℤ] Additive Kˣ := e.constr ℤ u
  have ev (w : Words r k) (v : List (Fin k)) :
      φ (v.map (fun i => ((w i).map X).prod)).prod =
        (f (((v.flatMap w).map e).sum)).toMul.val := by
    have letter (z : List (Fin (r+r))) :
        φ (z.map X).prod = (f (z.map e).sum).toMul.val := by
      induction z with
      | nil => simp
      | cons i z ih =>
        have ef : f (e i) = u i := Basis.constr_basis _ _ _ _
        simp only [List.map_cons, List.prod_cons, map_mul, List.sum_cons, map_add,
          toMul_add, Units.val_mul, ih, ef]
        rfl
    induction v with
    | nil => simp
    | cons i v ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, List.flatMap_cons, List.map_append,
        List.sum_append, map_add, toMul_add, Units.val_mul, ih, letter]
  refine ⟨f, fun w => ?_⟩
  unfold wordPoly evalCode
  rw [map_list_sum, List.map_map, ← List.sum_ofFn]
  conv_lhs => arg 1; arg 2; rw [← List.ofFn_get p]
  rw [List.map_ofFn]
  simp only [Function.comp_def,map_mul,map_intCast,ev]
  rfl

/-- 同时检验有限个代数点，对所有候选字都与在原群上检验等价。 -/
theorem finite_points (ratios : FiniteRatios)
    {r k} {l : List (PolyCode (r+r))} {g : Fin r → ℂˣ}
    (h : Presents l g) (p : PolyCode k) :
    ∃ T : Finset (Fin (r+r) → QB), (∀ y ∈ T, y ∈ zeroLocus QB (idealOf l)) ∧
      ∀ w : Words r k, wordPoly p w ∈ idealOf l ↔
        ∀ y ∈ T, aeval y (wordPoly p w) = 0 := by
  classical
  have := prime_of_presents h
  let R := MvPolynomial (Fin (r+r)) ℚ ⧸ idealOf l
  let π : MvPolynomial (Fin (r+r)) ℚ →ₐ[ℚ] R := Ideal.Quotient.mkₐ ℚ _
  let P := fun w : Words r k => π (wordPoly p w)
  have ker (q) : π q = 0 ↔ q ∈ idealOf l := Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨S,hS⟩ := compact_sums ratios (fun j => (p.get j).1) (exponents p) P
    (fun K _ _ φ => exponents_spec p (φ.comp π)
      (point_unit h _ (fun q hq => by rw [AlgHom.comp_apply,(ker _).mpr hq,map_zero])))
  let y : (R →ₐ[ℚ] QB) → Fin (r+r) → QB := fun φ i => φ (π (X i))
  have he (φ : R →ₐ[ℚ] QB) : aeval (R := ℚ) (y φ) = φ.comp π := by
    ext i
    simp [y]
  refine ⟨S.image y,?_,fun w => ⟨?_,?_⟩⟩
  · intro z hz q hq
    obtain ⟨φ,_,rfl⟩ := Finset.mem_image.mp hz
    rw [he,AlgHom.comp_apply,(ker _).mpr hq,map_zero]
  · intro hw z hz
    obtain ⟨φ,_,rfl⟩ := Finset.mem_image.mp hz
    rw [he,AlgHom.comp_apply,(ker _).mpr hw,map_zero]
  · intro hw
    refine (ker _).mp (hS w fun φ hφ => ?_)
    have t := hw _ (Finset.mem_image.mpr ⟨φ,hφ,rfl⟩)
    rw [he] at t
    exact t

end ZeroSearch
namespace ZeroSearch
open OMA.S_mo_81906 MvPolynomial Filter Primrec
open Nat.Partrec (Code)

def box (N : ℕ) : Set QB :=
  {x | ∃ q : Polynomial ℤ, q.natDegree ≤ N ∧
    (∀ i, (q.coeff i).natAbs ≤ N) ∧ x ∈ q.rootSet QB}

theorem box_finite (N : ℕ) : (box N).Finite := by
  classical
  refine (Polynomial.bUnion_roots_finite (algebraMap ℤ QB) N
    (Set.finite_Icc (-(N : ℤ)) N)).subset ?_
  rintro x ⟨q,hq,hc,hx⟩
  refine Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨⟨hq,fun i => ?_⟩,?_⟩⟩
  · have := hc i
    rw [Set.mem_Icc]
    omega
  · simpa only [Polynomial.rootSet_def,Polynomial.aroots_def] using hx

theorem box_mono {n m : ℕ} (hle : n ≤ m) : box n ⊆ box m := by
  rintro x ⟨q,hq,hc,hx⟩
  exact ⟨q,hq.trans hle,fun i => (hc i).trans hle,hx⟩

theorem box_eventually (x : QB) : ∀ᶠ n in atTop, x ∈ box n := by
  have alg : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ QB).mpr
    ((AlgebraicClosure.isAlgebraic ℚ).1 x)
  obtain ⟨q,hq,e⟩ := alg
  filter_upwards [eventually_ge_atTop q.natDegree,
    eventually_ge_atTop (q.support.sup fun i => (q.coeff i).natAbs)] with n h₁ h₂
  refine ⟨q,h₁,fun i => ?_,Polynomial.mem_rootSet.mpr ⟨hq,e⟩⟩
  by_cases hi : i ∈ q.support
  · exact (Finset.le_sup (f := fun i => (q.coeff i).natAbs) hi).trans h₂
  · simp [Polynomial.notMem_support_iff.mp hi]

def Common {r k : ℕ} (l : List (PolyCode (r+r))) (p : PolyCode k) (N : ℕ) : Prop :=
  ∃ w : Words r k, ∀ y ∈ zeroLocus QB (idealOf l), (∀ i, y i ∈ box N) →
    aeval y (wordPoly p w) = 0

theorem common_iff (ratios : FiniteRatios) {r k} {l : List (PolyCode (r+r))} {g : Fin r → ℂˣ}
    (h : Presents l g) (p : PolyCode k) : HasZero g p ↔ ∀ N, Common l p N := by
  constructor
  · intro hp N
    obtain ⟨w,hw⟩ := (algebraic_test h p).mp hp
    exact ⟨w,fun y hy _ => hw y hy⟩
  intro hr
  obtain ⟨T,ht,cert⟩ := finite_points ratios h p
  obtain ⟨N,hN⟩ := (show ∀ᶠ N in atTop, ∀ y ∈ T, ∀ i, y i ∈ box N from
    (eventually_all_finset _).mpr fun y _ => eventually_all.mpr fun i => box_eventually _).exists
  obtain ⟨w,hw⟩ := hr N
  exact (words_spec h p).mpr ⟨w,(cert w).mpr fun y hy => hw y (ht y hy) (hN y hy)⟩

/-- 有限个代数点上的同步零点问题。程序仅在不存在公共字时报告 0。 -/
def BoxSearch : Prop :=
  ∃ c : Code, ∀ (r k : ℕ) (l : List (PolyCode (r+r))) (p : PolyCode k)
    (N : ℕ), (∀ y ∈ zeroLocus QB (idealOf l), ∀ i, y i ≠ 0) →
      (0 ∈ c.eval (Nat.pair (inputCode l p) N) ↔ ¬ Common l p N)

theorem dovetail (c : Code) :
    ∃ q : Code, ∀ n : ℕ, 0 ∈ q.eval n ↔ ∃ i : ℕ, 0 ∈ c.eval (Nat.pair n i) := by
  let step (n m : ℕ) : Option ℕ :=
    if Code.evaln m.unpair.2 c (Nat.pair n m.unpair.1) = some 0 then some 0 else none
  have hs : Primrec₂ step :=
    Primrec.ite (Primrec.eq.comp
      (Code.primrec_evaln.comp
        (((snd.comp (Primrec.unpair.comp snd)).pair (const c)).pair
          (Primrec₂.natPair.comp fst (fst.comp (Primrec.unpair.comp snd))))) (const (some 0)))
      (const (some 0)) (const none)
  obtain ⟨q,hq⟩ := Code.exists_code.mp (Partrec.nat_iff.mp (Partrec.rfindOpt hs.to_comp))
  refine ⟨q,fun n => ?_⟩
  rw [hq]
  constructor
  · intro h
    obtain ⟨m,hm⟩ := Nat.rfindOpt_spec h
    simp [step,Option.mem_def] at hm
    exact ⟨_,Code.evaln_sound hm⟩
  · rintro ⟨i,hi⟩
    obtain ⟨k,hk⟩ := Code.evaln_complete.mp hi
    have d : (Nat.rfindOpt (step n)).Dom := by
      rw [Nat.rfindOpt_dom]
      exact ⟨Nat.pair i k,0,by simp [step, Option.mem_def] at hk ⊢; exact hk⟩
    obtain ⟨m,hm⟩ := Part.dom_iff_mem.mp d
    obtain ⟨j,hj⟩ := Nat.rfindOpt_spec hm
    change step n j = some m at hj
    unfold step at hj
    split at hj
    · exact (Option.some.inj hj).symm ▸ hm
    · contradiction

theorem decision (ratios : FiniteRatios) (search : BoxSearch) :
    Rejects := by
  obtain ⟨c,hc⟩ := search
  obtain ⟨q,hq⟩ := dovetail c
  refine ⟨q,fun r k l p g h => ?_⟩
  have nz (y : Fin (r+r) → QB) (hy : y ∈ zeroLocus QB (idealOf l)) (i) : y i ≠ 0 := by
    simpa using point_unit h (aeval y) (fun q hq => hy q hq) i
  rw [hq,common_iff ratios h p,not_forall]
  exact exists_congr (fun N => hc r k l p N nz)
end ZeroSearch
open NumberField IsDedekindDomain Module Real

namespace UnitEstimates

open NumberField IsDedekindDomain Height
open scoped Real
variable {K : Type} [Field K] [NumberField K]

private theorem log_support (x : K) (hx : x ≠ 0) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v, v ∉ S → v.valuation K x = 1) ∧
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ 2 * logHeight₁ x := by
  classical
  let e : HeightOneSpectrum (𝓞 K) ≃ FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm
  have fin : {v : HeightOneSpectrum (𝓞 K) | e v x ≠ 1}.Finite :=
    (FinitePlace.hasFiniteMulSupport hx).preimage e.injective.injOn
  let S := fin.toFinset
  have he (v : HeightOneSpectrum (𝓞 K)) :
      e v x = 1 ↔ v.valuation K x = 1 := by
    rw [show e v x = ‖FinitePlace.embedding v x‖ from rfl, FinitePlace.norm_embedding',
      NNReal.coe_eq_one]
    exact WithZeroMulInt.toNNReal_eq_one_iff _ _
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v).ne'
  have out (v) (hv : v ∉ S) : e v x = 1 :=
    by_contra fun hn => hv (fin.mem_toFinset.mpr hn)
  refine ⟨S, fun v hv => (he v).mp (out v hv), ?_⟩
  have bd (y : K) (hy : ∀ v, v ∉ S → e v y = 1) :
      ∑ v ∈ S, log⁺ (e v y) ≤ logHeight₁ y := by
    rw [NumberField.logHeight₁_eq, ← finsum_comp_equiv e,
      finsum_eq_sum_of_support_subset _ (s := S)]
    · exact le_add_of_nonneg_left (Finset.sum_nonneg fun v _ =>
        mul_nonneg (by positivity) Real.posLog_nonneg)
    · intro v hv
      by_contra h
      exact hv (by simp [hy v h])
  have bd' := bd x⁻¹ fun v hv => by rw [map_inv₀, out v hv, inv_one]
  rw [logHeight₁_inv] at bd'
  rw [two_mul]
  refine le_trans ?_ (add_le_add (bd x out) bd')
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v hv
  have ne : v.valuation K x ≠ 1 := (he v).not.mp (fin.mem_toFinset.mp hv)
  have vn := (v.valuation K).ne_zero_iff.mpr hx
  let m : ℤ := (WithZero.unzero vn).toAdd
  have mn : m ≠ 0 := by
    intro hm
    apply ne
    rw [← WithZero.coe_unzero vn, show WithZero.unzero vn = 1 from by exact congrArg Multiplicative.ofAdd hm,
      WithZero.coe_one]
  have val : e v x = (Ideal.absNorm v.asIdeal : ℝ) ^ m := by
    rw [show e v x = ‖FinitePlace.embedding v x‖ from rfl, FinitePlace.norm_embedding',
      WithZeroMulInt.toNNReal_neg_apply _ vn]
    push_cast
    rfl
  rw [map_inv₀, val, Real.posLog_apply, Real.posLog_apply, Real.log_inv, Real.log_zpow]
  have hn := Real.log_nonneg
    (show 1 ≤ (Ideal.absNorm v.asIdeal : ℝ) by
      exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le)
  rcases lt_or_gt_of_ne mn with neg|pos
  · have h : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    exact le_trans (by nlinarith : _ ≤ -((m:ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)))
      (le_add_of_nonneg_of_le (le_sup_left) le_sup_right)
  · have h : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    exact le_trans (le_mul_of_one_le_left hn h)
      (le_add_of_le_of_nonneg le_sup_right le_sup_left)

private theorem log_support_family {I : Type} (t : Finset I) (x : I → K)
    (hx : ∀ i ∈ t, x i ≠ 0) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v, v ∉ S → ∀ i ∈ t, v.valuation K (x i) = 1) ∧
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ ∑ i ∈ t, 2 * logHeight₁ (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert a t ha ih =>
    obtain ⟨S,hS,bS⟩ := ih (fun i hi => hx _ (Finset.mem_insert_of_mem hi))
    obtain ⟨U,hU,bU⟩ := log_support _ (hx a (Finset.mem_insert_self _ _))
    refine ⟨U ∪ S,?_,?_⟩
    · intro v hv i hi
      simp only [Finset.mem_union, not_or] at hv
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact hU v hv.1
      · exact hS v hv.2 i hi
    rw [Finset.sum_insert ha]
    refine le_trans ?_ (add_le_add bU bS)
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun v _ => Real.log_nonneg
      (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le))

end UnitEstimates
namespace UnitEstimates

open NumberField IsDedekindDomain Height ZeroSearch
variable {K : Type} [Field K] [NumberField K]
private theorem group_places {n} (f : Vec n →ₗ[ℤ] Additive Kˣ) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      ∀ v, v ∉ S → ∀ x, v.valuation K (f x).toMul.val = 1 := by
  let e := Pi.basisFun ℤ (Fin n)
  obtain ⟨S,hS,_⟩ := log_support_family Finset.univ (fun i => (f (e i)).toMul.val)
    (fun i _ => (f (e i)).toMul.ne_zero)
  refine ⟨S,fun v hv x => ?_⟩
  rw [← e.sum_repr x,map_sum,toMul_sum,Units.coe_prod,map_prod]
  refine Finset.prod_eq_one fun i hi => ?_
  rw [map_smul, toMul_zsmul, Units.val_zpow_eq_zpow_val,map_zpow₀,hS v hv i hi,one_zpow]

theorem ratios_of_height (schmidt : EffectiveSchmidt) : FiniteRatios := by
  classical
  intro K _ _ n f I _ a s i j hi hj
  by_cases he : i = j
  · subst j
    apply (Set.finite_singleton (0 : Additive Kˣ)).subset
    rintro b ⟨x,_,_,rfl⟩
    simp
  by_cases nonzero : ∀ k ∈ s, (a k : K) ≠ 0
  swap
  · apply Set.finite_empty.subset
    rintro b ⟨x,_,hn,_⟩
    apply False.elim
    apply nonzero
    intro k hk hk0
    have sub : ({k} : Finset I) ⊂ s :=
      Finset.ssubset_iff_of_subset (Finset.singleton_subset_iff.mpr hk)
        |>.mpr (by by_cases e : k = i
                   · exact ⟨j,hj,by simp [e, Ne.symm he]⟩
                   · exact ⟨i,hi,by simp [Ne.symm e]⟩)
    exact hn _ sub (by simp) (by simp [term,hk0])
  obtain ⟨S,hS⟩ := group_places f
  obtain ⟨U,hU,_⟩ := log_support_family s (fun k => (a k : K)) nonzero
  let D := max 1 (Real.log |(discr K : ℝ)| +
    ∑ v ∈ S ∪ U, Real.log (Ideal.absNorm v.asIdeal : ℝ))
  let C : ℝ := UnitDescent.bound (finrank ℚ K) s.card * D + logHeight₁ (a j : K) + logHeight₁ (a i : K)
  have inj : Function.Injective (fun y : Additive Kˣ => y.toMul.val) :=
    fun _ _ h => Additive.toMul.injective (Units.ext h)
  refine ((NumberField.finite_setOfPred_logHeight₁_le K C).preimage inj.injOn).subset ?_
  rintro b ⟨x,hz,hn,rfl⟩
  let z := term f a x

  have places (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S ∪ U) (k : I) (hk : k ∈ s) :
      v.valuation K (z k) = 1 := by
    simp only [Finset.mem_union,not_or] at hv
    unfold z term
    rw [map_mul,hS v hv.1,hU v hv.2 _ hk,mul_one]
  have hh := UnitDescent.sunit schmidt le_rfl s (Nat.le_succ _) z
    (fun k hk => mul_ne_zero (nonzero k hk) (f (x k)).toMul.ne_zero)
    hz hn (S ∪ U) places D (le_max_left _ _) (le_max_right _ _) i j hi hj
  have key : (f (x i - x j)).toMul.val = z i / z j * (a j : K) * (a i : K)⁻¹ := by
    have hj' := nonzero j hj
    have hi' := nonzero i hi
    have nx := (f (x j)).toMul.ne_zero
    rw [map_sub,toMul_sub,Units.val_div_eq_div_val]
    unfold z term
    field_simp
  change logHeight₁ (f (x i - x j)).toMul.val ≤ C
  rw [key]
  apply (logHeight₁_mul_le _ _).trans
  rw [logHeight₁_inv]
  refine (add_le_add (logHeight₁_mul_le _ _) le_rfl).trans ?_
  unfold C
  exact add_le_add (add_le_add hh le_rfl) le_rfl

end UnitEstimates

namespace Short
open OMA.S_mo_81906 MvPolynomial
abbrev Q := AlgebraicClosure ℚ
abbrev Grid (k n : ℕ) := Fin k → Fin n → ℕ
def cut {k n} (x : Grid k n) (d t : ℕ) : Grid k n := fun i j => t * x i j / d

noncomputable def mon {k n} (p : PolyCode k) (y : Fin n → Q) (x : Grid k n) (i : Fin p.length) :=
  ((p.get i).2.map fun v => ∏ j, y j ^ x v j).prod

noncomputable def entry {k n} (p : PolyCode k) (y : Fin n → Q) (x : Grid k n) (i : Fin p.length) :=
  ((p.get i).1 : Q) * mon p y x i

def atom {k n} (p : PolyCode k) (y : Fin n → Q) (x : Grid k n) (s : Finset (Fin p.length)) :=
  (∑ i ∈ s, entry p y x i) = 0 ∧
  ∀ t : Finset (Fin p.length), t ⊂ s → t.Nonempty → (∑ i ∈ t, entry p y x i) ≠ 0

theorem monotone_cut {k n} (x : Grid k n) (d : ℕ) {a b : ℕ} (h : a ≤ b) :
    cut x d a ≤ cut x d b := fun _ _ => Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

theorem cut_le {k n} (x : Grid k n) {d b : ℕ} (hd : 0 < d) (hb : b ≤ d) :
    cut x d b ≤ x := by
  intro i j
  apply (monotone_cut x d hb i j).trans
  simp [cut,Nat.mul_div_cancel_left _ hd]

theorem shorten {k n} (x : Grid k n) {d : ℕ} (hd : 0 < d) (bd : ∀ i j, x i j ≤ d)
    {a b : ℕ} (ab : a < b) (hb : b ≤ d) :
    ∃ z : Grid k n, (∀ i j, z i j < d) ∧ z + cut x d b = x + cut x d a := by
  let z := x + cut x d a - cut x d b
  have le := cut_le x hd hb
  refine ⟨z,fun i j => ?_, tsub_add_cancel_of_le (le.trans le_self_add)⟩
  have eq (t : ℕ) : x i j = d → cut x d t i j = t := by
    intro e
    simp [cut,e,Nat.mul_div_cancel _ hd]
  have less := monotone_cut x d ab.le i j
  have hi := bd i j
  simp only [z, Pi.sub_apply, Pi.add_apply]
  by_cases e : x i j = d
  · rw [eq a e,eq b e]; omega
  exact lt_of_le_of_lt (Nat.sub_le_iff_le_add.mpr (Nat.add_le_add_left less _)) (lt_of_le_of_ne hi e)

theorem mon_ne {k n} (p : PolyCode k) (y : Fin n → Q) (hy : ∀ j, y j ≠ 0) (x : Grid k n)
    (i : Fin p.length) : mon p y x i ≠ 0 := by
  unfold mon
  refine List.prod_ne_zero ?_
  simp only [List.mem_map, not_exists,not_and]
  exact fun v _ => Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hy j)

theorem mon_add {k n} (p : PolyCode k) (y : Fin n → Q) (x z : Grid k n)
    (i : Fin p.length) : mon p y (x + z) i = mon p y x i * mon p y z i := by
  unfold mon
  simp only [Pi.add_apply, pow_add,Finset.prod_mul_distrib]
  rw [List.prod_map_mul]

theorem preserve {k n} (p : PolyCode k) (y : Fin n → Q) (hy : ∀ j, y j ≠ 0)
    (x z u v : Grid k n) (eq : z + v = x + u)
    (rat : ∀ s, atom p y x s → ∀ i ∈ s, ∀ j ∈ s,
      mon p y u i / mon p y u j = mon p y v i / mon p y v j)
    (s : Finset (Fin p.length)) (hs : ∑ i ∈ s, entry p y x i = 0) :
    ∑ i ∈ s, entry p y z i = 0 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne : s.Nonempty
    swap
    · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
    by_cases dec : ∃ t : Finset (Fin p.length), t ⊂ s ∧ t.Nonempty ∧ ∑ i ∈ t, entry p y x i = 0
    · obtain ⟨t,ht,nt,h⟩ := dec
      have le : s \ t ⊂ s := by
        obtain ⟨i,hi⟩ := nt
        exact ⟨Finset.sdiff_subset,fun he => (Finset.mem_sdiff.mp (he (ht.1 hi))).2 hi⟩
      rw [← Finset.sum_sdiff ht.1,h,add_zero] at hs
      rw [← Finset.sum_sdiff ht.1,ih _ le hs,ih t ht h,add_zero]
    obtain ⟨j,hj⟩ := ne
    have hn := mon_ne p y hy
    have minimal : atom p y x s := ⟨hs, fun t ht nt h => dec ⟨t,ht,nt,h⟩⟩
    apply mul_right_cancel₀ (hn v j)
    rw [zero_mul,← zero_mul (mon p y u j),← hs,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have e := (div_eq_div_iff (hn u j) (hn v j)).mp (rat s minimal i hi j hj)
    have h : mon p y z i * mon p y v i = mon p y x i * mon p y u i := by
      rw [← mon_add,eq,mon_add]
    apply mul_right_cancel₀ (hn v i)
    unfold entry
    calc
      _ = ((p.get i).1 : Q) * (mon p y z i * mon p y v i) * mon p y v j := by ring
      _ = _ := by rw [h]; linear_combination ((p.get i).1 : Q) * mon p y x i * e

/-- 若每个最小零和中各项的比值沿取整线段只取有限多个值，就能同时压缩所有字。 -/
theorem compress {k n} (p : PolyCode k) (Y : Set (Fin n → Q)) (hy : ∀ y ∈ Y, ∀ j, y j ≠ 0)
    [Fintype Y] (Z : Finset Q)
    (arc : ∀ y ∈ Y, ∀ x : Grid k n, ∀ s, atom p y x s → ∀ d : ℕ, 0 < d →
      ∀ t ≤ d, ∀ i ∈ s, ∀ j ∈ s, mon p y (cut x d t) i / mon p y (cut x d t) j ∈ Z)
    (sol : ∃ x : Grid k n, ∀ y ∈ Y, ∑ i, entry p y x i = 0) :
    ∃ x : Grid k n, (∀ y ∈ Y, ∑ i, entry p y x i = 0) ∧
      ∀ i j, x i j ≤ Z.card ^ (Fintype.card Y * (p.length * p.length)) := by
  classical
  let cost (x : Grid k n) := Finset.univ.sup fun i => Finset.univ.sup (x i)
  obtain ⟨x,valid,mini⟩ := exists_minimalFor_of_wellFoundedLT
    (fun x : Grid k n => ∀ y ∈ Y, ∑ i, entry p y x i = 0) cost sol
  let d := cost x
  have bd (i j) : x i j ≤ d :=
    (Finset.le_sup (f := x i) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun i => Finset.univ.sup (x i)) (Finset.mem_univ i))
  refine ⟨x,valid,fun i j => (bd i j).trans ?_⟩
  by_contra! big
  have hd := Nat.zero_lt_of_lt big
  let E := Y × Fin p.length × Fin p.length
  let A := {e : E // ∃ s, atom p e.1.val x s ∧ e.2.1 ∈ s ∧ e.2.2 ∈ s}
  let profile (t : Fin (d+1)) (e : A) : Z :=
    ⟨mon p e.val.1.val (cut x d t) e.val.2.1 / mon p e.val.1.val (cut x d t) e.val.2.2, by
      obtain ⟨s,h,hi,hj⟩ := e.property
      exact arc _ e.val.1.property x s h d hd t (Nat.le_of_lt_succ t.isLt) _ hi _ hj⟩
  have bound : Fintype.card A ≤ Fintype.card Y * (p.length * p.length) := by
    simpa [E] using (Fintype.card_le_of_injective (Subtype.val : A → E) Subtype.val_injective)
  have card : Fintype.card (A → Z) < Fintype.card (Fin (d+1)) := by
    rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]
    by_cases h0 : Z.card = 0
    · rw [h0]
      exact lt_of_le_of_lt (Nat.pow_le_pow_left (show 0 ≤ 1 by omega) _)
        (by rw [one_pow];omega)
    exact (Nat.pow_le_pow_right (by omega) bound).trans_lt (by omega)
  obtain ⟨a,b,ne,hp⟩ := Fintype.exists_ne_map_eq_of_card_lt profile card
  obtain ⟨a,b,ab,he⟩ : ∃ a b : Fin (d+1), a.val < b.val ∧ profile a = profile b := by
    rcases lt_or_gt_of_ne ne with hab|hba
    · exact ⟨a,b,hab,hp⟩
    exact ⟨b,a,hba,hp.symm⟩
  obtain ⟨z,hz,eq⟩ := shorten x hd bd ab (Nat.le_of_lt_succ b.isLt)
  have newsol (y) (h : y ∈ Y) : ∑ i, entry p y z i = 0 := by
    apply preserve p y (hy y h) x z _ _ eq _ _ (valid y h)
    intro s hs i hi j hj
    exact congrArg Subtype.val (congrFun he ⟨(⟨y,h⟩,i,j),s,hs,hi,hj⟩)
  have lt : cost z < cost x :=
    (Finset.sup_lt_iff hd).mpr fun i _ => (Finset.sup_lt_iff hd).mpr fun j _ => hz i j
  exact lt.not_ge (mini newsol lt.le)

end Short

namespace Short
open OMA.S_mo_81906 MvPolynomial
abbrev Words (r k : ℕ) := Fin k → List (Fin (r+r))
noncomputable def wordPoly {r k} (p : PolyCode k) (w : Words r k) :
    MvPolynomial (Fin (r+r)) ℚ :=
  evalCode p (fun i => ((w i).map X).prod)

noncomputable def idealOf {n} (l : List (PolyCode n)) : Ideal (MvPolynomial (Fin n) ℚ) :=
  Ideal.span {q | q ∈ l.map (fun t => (evalCode t X : MvPolynomial (Fin n) ℚ))}

def box (N : ℕ) : Set Q :=
  {x | ∃ q : Polynomial ℤ, q.natDegree ≤ N ∧
    (∀ i, (q.coeff i).natAbs ≤ N) ∧ x ∈ q.rootSet Q}

def Common {r k : ℕ} (l : List (PolyCode (r+r))) (p : PolyCode k) (N : ℕ) : Prop :=
  ∃ w : Words r k, ∀ y ∈ zeroLocus Q (idealOf l), (∀ i, y i ∈ box N) →
    aeval y (wordPoly p w) = 0

def Counts {r k} (w : Words r k) : Grid k (r+r) := fun i j => (w i).count j

theorem eval_sum {r k} (p : PolyCode k) (w : Words r k) (y : Fin (r+r) → Q)
    (x : Grid k (r+r)) (hx : ∀ i, ((w i).map y).prod = ∏ j, y j ^ x i j) :
    aeval y (wordPoly p w) = ∑ i, entry p y x i := by
  unfold wordPoly evalCode
  rw [map_list_sum,List.map_map,← List.sum_ofFn]
  conv_lhs => arg 1; arg 2; rw [← List.ofFn_get p]
  rw [List.map_ofFn]
  simp only [Function.comp_def,map_mul,map_intCast,map_list_prod,List.map_map,aeval_X,hx]
  rfl

theorem counts_spec {r k} (w : Words r k) (y : Fin (r+r) → Q) (i : Fin k) :
    ((w i).map y).prod = ∏ j, y j ^ Counts w i j := by
  rw [Finset.prod_list_map_count]
  refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
  simp only [List.mem_toFinset] at hj
  rw [List.count_eq_zero_of_not_mem hj, pow_zero]

def writeVec {n} (v : Fin n → ℕ) := (List.finRange n).flatMap fun i => List.replicate (v i) i

theorem writeVec_spec {n} (v : Fin n → ℕ) (y : Fin n → Q) :
    ((writeVec v).map y).prod = ∏ j, y j ^ v j := by
  rw [Fin.prod_univ_def]
  unfold writeVec
  induction List.finRange n with
  | nil => simp
  | cons i l ih => simp [List.map_replicate, ih]

theorem writeVec_len {n b} (v : Fin n → ℕ) (h : ∀ i, v i ≤ b) :
    (writeVec v).length ≤ n * b := by
  have e (l : List (Fin n)) :
      (l.flatMap fun i => List.replicate (v i) i).length ≤ l.length * b := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_replicate,List.length_cons,
        Nat.succ_mul,add_comm]
      exact Nat.add_le_add ih (h i)
  simpa [writeVec] using e (List.finRange n)

def ArcBound : Prop :=
  ∃ B : ℕ → ℕ, Computable B ∧ ∀ (r k : ℕ) (l : List (PolyCode (r+r))) (p : PolyCode k)
    (N : ℕ), ∃ (Y : Finset (Fin (r+r) → Q)) (Z : Finset Q),
    (∀ y, y ∈ Y ↔ y ∈ zeroLocus Q (idealOf l) ∧ ∀ i, y i ∈ box N) ∧
    (r+r) * Z.card ^ (Y.card * (p.length * p.length)) ≤ B (Nat.pair (inputCode l p) N) ∧
    ∀ y ∈ Y, (∀ j, y j ≠ 0) → ∀ x : Grid k (r+r), ∀ s, atom p y x s →
      ∀ d : ℕ, 0 < d → ∀ t ≤ d, ∀ i ∈ s, ∀ j ∈ s,
        mon p y (cut x d t) i / mon p y (cut x d t) j ∈ Z

def WordBound : Prop :=
  ∃ B : ℕ → ℕ, Computable B ∧ ∀ (r k : ℕ) (l : List (PolyCode (r+r))) (p : PolyCode k)
    (N : ℕ), (∀ y ∈ zeroLocus Q (idealOf l), ∀ i, y i ≠ 0) → Common l p N →
    ∃ w : Words r k, (∀ i, (w i).length ≤ B (Nat.pair (inputCode l p) N)) ∧
      ∀ y ∈ zeroLocus Q (idealOf l), (∀ i, y i ∈ box N) →
        aeval y (wordPoly p w) = 0

theorem bound_of_arc (a : ArcBound) : WordBound := by
  classical
  obtain ⟨B,pr,hB⟩ := a
  refine ⟨B,pr,fun r k l p N nz sol => ?_⟩
  obtain ⟨Y,Z,mem,bd,arc⟩ := hB r k l p N
  obtain ⟨w,hw⟩ := sol
  have ne (y) (hy : y ∈ Y) := nz y ((mem y).mp hy).1
  have ev (y) (hy : y ∈ Y) : ∑ i, entry p y (Counts w) i = 0 := by
    rw [← eval_sum p w y _ (counts_spec w y)]
    exact hw y ((mem y).mp hy).1 ((mem y).mp hy).2
  obtain ⟨x,hx,sm⟩ := compress p (Y : Set _) ne Z (fun y hy => arc y hy (ne y hy))
    ⟨Counts w,ev⟩
  refine ⟨fun i => writeVec (x i),fun i => ?_,fun y hy h => ?_⟩
  · apply (writeVec_len _ (sm i)).trans
    simpa using bd
  · rw [eval_sum p _ _ x (fun i => writeVec_spec (x i) y)]
    exact hx y ((mem y).mpr ⟨hy,h⟩)
end Short
namespace Short
open OMA.S_mo_81906 MvPolynomial Primrec Encodable Filter
open Nat.Partrec (Code)
section
variable {A : Type}
def words (L : List A) (n : ℕ) : List (List A) :=
  (fun t : List (List A) => [] :: L.flatMap fun a => t.map (a :: ·))^[n] [[]]

theorem pr_words [Primcodable A] : Primrec₂ (@words A) := by
  exact nat_iterate (h := fun (p : List A × ℕ) (t : List (List A)) =>
    [] :: p.1.flatMap fun a => t.map (a :: ·)) snd (.const _)
    (list_cons.comp (.const _) (list_flatMap (fst.comp fst)
      (list_map (snd.comp fst) (list_cons.comp (snd.comp fst) snd))))

theorem mem_words (l L : List A) (n : ℕ) :
    l ∈ words L n ↔ l.length ≤ n ∧ ∀ a ∈ l, a ∈ L := by
  induction n generalizing l with
  | zero => cases l <;> simp [words]
  | succ n ih =>
    rw [words, Function.iterate_succ_apply']
    change l ∈ [] :: L.flatMap (fun a => (words L n).map (a :: ·)) ↔ _
    cases l <;> simp [ih, and_comm, and_left_comm, and_assoc]

theorem mem_tuples {k : ℕ} (f : Fin k → A) (L : List A) (hf : ∀ i, f i ∈ L) :
    List.ofFn f ∈ words L k := by
  rw [mem_words]
  simp [hf]
end

abbrev Tuple := List (List ℕ)

/-- 单个给定字失败的代数见证。 -/
def Counter : Prop :=
  ∃ c : Code, ∀ (r k : ℕ) (l : List (PolyCode (r+r))) (p : PolyCode k) (N : ℕ)
    (w : Words r k) (u : Tuple), (∀ i : Fin k, u.getD i.val [] = (w i).map Fin.val) →
    (0 ∈ c.eval (Nat.pair (Nat.pair (inputCode l p) N) (encode u)) ↔
      ∃ y ∈ zeroLocus Q (idealOf l), (∀ i, y i ∈ box N) ∧ aeval y (wordPoly p w) ≠ 0)

def candidates (m b : ℕ) : List Tuple :=
  words (words (List.range (m.unpair.1.unpair.1 + m.unpair.1.unpair.1)) b)
    m.unpair.1.unpair.2.unpair.1

theorem candidatesPrim : Primrec₂ candidates := by
  have hr : Primrec (fun m : ℕ => m.unpair.1.unpair.1) :=
    fst.comp (Primrec.unpair.comp (fst.comp Primrec.unpair))
  have hk : Primrec (fun m : ℕ => m.unpair.1.unpair.2.unpair.1) :=
    fst.comp (Primrec.unpair.comp (snd.comp (Primrec.unpair.comp (fst.comp Primrec.unpair))))
  exact pr_words.comp (pr_words.comp (list_range.comp (nat_add.comp (hr.comp fst) (hr.comp fst)))
    snd) (hk.comp fst)

theorem candidates_pair {r k : ℕ} (l : List (PolyCode (r+r))) (p : PolyCode k) (N b : ℕ) :
    candidates (Nat.pair (inputCode l p) N) b =
    words (words (List.range (r+r)) b) k := by
  simp [candidates,inputCode,encode_prod_val]

theorem simultaneous (c : Code) {B : ℕ → ℕ} (pb : Computable B) :
    ∃ q : Code, ∀ n, 0 ∈ q.eval n ↔
      ∀ u ∈ candidates n (B n), 0 ∈ c.eval (Nat.pair n (encode u)) := by
  classical
  let ok (w : Tuple) (z : ℕ × ℕ) := Code.evaln z.2 c (Nat.pair z.1 (encode w)) = some 0
  have po : PrimrecRel ok := Primrec.eq.comp (Code.primrec_evaln.comp
    (((snd.comp snd).pair (const c)).pair
      (Primrec₂.natPair.comp (fst.comp snd) (Primrec.encode.comp fst)))) (const _)
  let step (z : List Tuple × ℕ × ℕ) : Option ℕ :=
    if ∀ w ∈ z.1, ok w z.2 then some 0 else none
  have ps : Primrec step := Primrec.ite (po.forall_mem_list.comp fst snd) (const _) (const _)
  let go (n t : ℕ) := step (candidates n (B n),n,t)
  have pg : Computable₂ go := ps.to_comp.comp
    ((candidatesPrim.to_comp.comp .fst (pb.comp .fst)).pair .id)
  obtain ⟨q,hq⟩ := Code.exists_code.mp (Partrec.nat_iff.mp (Partrec.rfindOpt pg))
  refine ⟨q,fun n => ?_⟩
  rw [hq]
  constructor
  · intro hh u hu
    obtain ⟨t,ht⟩ := Nat.rfindOpt_spec hh
    simp only [go,step,Option.mem_def,ite_eq_left_iff,reduceCtorEq,imp_false,not_not] at ht
    exact Code.evaln_sound (ht u hu)
  · intro h
    have all : ∀ᶠ t in atTop, ∀ w ∈ candidates n (B n), ok w (n,t) := by
      apply (eventually_all_finite (candidates n (B n)).finite_toSet).mpr
      intro w hw
      obtain ⟨s,hs⟩ := Code.evaln_complete.mp (h _ hw)
      exact (eventually_ge_atTop s).mono fun _ ht => Code.evaln_mono ht hs
    obtain ⟨t,ht⟩ := all.exists
    have dom : (Nat.rfindOpt (go n)).Dom :=
      Nat.rfindOpt_dom.mpr ⟨t,0,by simp only [go,step,if_pos ht,Option.mem_def]⟩
    obtain ⟨a,ha⟩ := Part.dom_iff_mem.mp dom
    obtain ⟨s,hs⟩ := Nat.rfindOpt_spec ha
    change go n s = some a at hs
    unfold go step at hs
    split at hs
    · exact (Option.some.inj hs).symm ▸ ha
    · contradiction

theorem get_word {n k b : ℕ} {u : Tuple} (hu : u ∈ words (words (List.range n) b) k) :
    ∃ w : Fin k → List (Fin n), ∀ i : Fin k, u.getD i.val [] = (w i).map Fin.val := by
  have letters (i : Fin k) : ∀ a ∈ u.getD i.val [], a < n := by
    rw [List.getD_eq_getElem?_getD]
    cases e : u[i.val]? with
    | none => simp
    | some w =>
      have h := ((mem_words _ _ _).mp (((mem_words _ _ _).mp hu).2 _ (List.mem_of_getElem? e))).2
      simpa using h
  refine ⟨fun i => (u.getD i.val []).attach.map (fun t => ⟨t.val,letters i t.val t.property⟩), ?_⟩
  intro i
  simp [List.map_map,Function.comp_def]

theorem refute (hb : WordBound) (counter : Counter) :
  ∃ c : Code, ∀ (r k : ℕ) (l : List (PolyCode (r+r))) (p : PolyCode k)
    (N : ℕ), (∀ y ∈ zeroLocus Q (idealOf l), ∀ i, y i ≠ 0) →
      (0 ∈ c.eval (Nat.pair (inputCode l p) N) ↔ ¬ Common l p N) := by
  obtain ⟨B,pb,bound⟩ := hb
  obtain ⟨c,hc⟩ := counter
  obtain ⟨q,hq⟩ := simultaneous c pb
  refine ⟨q,fun r k l p N nz => ?_⟩
  rw [hq,candidates_pair]
  constructor
  · intro all yes
    obtain ⟨w,hw,e⟩ := bound r k l p N nz yes
    let u : Tuple := List.ofFn fun i => (w i).map Fin.val
    have mem : u ∈ words (words (List.range (r+r)) (B (Nat.pair (inputCode l p) N))) k := by
      apply mem_tuples
      intro i
      rw [mem_words]
      exact ⟨by simpa using hw i,by simp⟩
    have rep (i : Fin k) : u.getD i.val [] = (w i).map Fin.val := by
      rw [List.getD_eq_getElem _ _ (by simp [u])]
      simp [u]
    obtain ⟨y,hy,by',ne⟩ := (hc r k l p N w u rep).mp (all u mem)
    exact ne (e y hy by')
  · intro no u hu
    obtain ⟨w,hw⟩ := get_word hu
    rw [hc r k l p N w u hw]
    by_contra! h
    exact no ⟨w, h⟩
end Short


namespace AlgebraCert
open ZeroSearch Short OMA.S_mo_81906 Polynomial Primrec Encodable
open Nat.Partrec (Code)

local instance : Primcodable ℤ := Primcodable.ofEquiv ℕ Equiv.intEquivNat

abbrev U := P × ℕ
def cn (z : ℤ) : U := (co z,0)
def xx : U := ([(1,[0])],0)
def den (u : U) := u.2 + 1
def plus (u v : U) : U :=
  (times u.1 (co (den v)) ++ times v.1 (co (den u)), den u * den v - 1)
def mul (u v : U) : U := (times u.1 v.1, den u * den v - 1)
noncomputable def pol (u : U) : ℚ[X] :=
  val u.1 (fun _ => X) * C (den u : ℚ)⁻¹

theorem den_pos (u : U) : 0 < den u := Nat.succ_pos _
theorem pol_den (u : U) : pol u * (den u : ℚ[X]) = val u.1 (fun _ => X) := by
  have hn : (den u : ℚ) ≠ 0 := by exact_mod_cast (den_pos u).ne'
  rw [pol,mul_assoc,← map_natCast (C : ℚ →+* ℚ[X]), ← map_mul, inv_mul_cancel₀ hn,map_one,mul_one]

theorem pol_plus (u v : U) : pol (plus u v) = pol u + pol v := by
  have he : den (plus u v) = den u * den v := Nat.sub_add_cancel (Nat.mul_pos (den_pos _) (den_pos _))
  apply mul_right_cancel₀ (show (den (plus u v) : ℚ[X]) ≠ 0 by exact_mod_cast (den_pos _).ne')
  rw [pol_den,he,Nat.cast_mul]
  change val (_ ++ _) _ = _
  rw [val_add,times_val,times_val,co_val,co_val,Int.cast_natCast,Int.cast_natCast,
    ← pol_den u,← pol_den v]
  ring

theorem pol_mul (u v : U) : pol (mul u v) = pol u * pol v := by
  have he : den (mul u v) = den u * den v := Nat.sub_add_cancel (Nat.mul_pos (den_pos _) (den_pos _))
  apply mul_right_cancel₀ (show (den (mul u v) : ℚ[X]) ≠ 0 by exact_mod_cast (den_pos _).ne')
  rw [pol_den,he,Nat.cast_mul]
  change val (times _ _) _ = _
  rw [times_val, ← pol_den u, ← pol_den v]
  ring

theorem pol_cn (z : ℤ) : pol (cn z) = z := by simp [pol,cn,den,co_val]
theorem pol_xx : pol xx = X := by simp [pol,xx,den,val]

def rat (b : ℤ × ℕ) : U := (co b.1,b.2)
theorem pol_rat (b : ℤ × ℕ) : pol (rat b) = C ((b.1 : ℚ) / (b.2 + 1 : ℚ)) := by
  simp [pol,rat,den,co_val,div_eq_mul_inv]

theorem onto_C (a : ℚ) : ∃ b, pol (rat b) = C a := by
  refine ⟨(a.num, a.den-1), ?_⟩
  rw [pol_rat]
  simp only [← Nat.cast_add_one, Nat.sub_add_cancel a.den_pos, Rat.num_div_den]

theorem onto (p : ℚ[X]) : ∃ u, pol u = p := by
  induction p using Polynomial.induction_on with
  | C a => obtain ⟨b,h⟩ := onto_C a; exact ⟨rat b,h⟩
  | add p q hp hq =>
    obtain ⟨u,rfl⟩ := hp
    obtain ⟨v,rfl⟩ := hq
    exact ⟨plus u v,pol_plus ..⟩
  | monomial n a ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨mul u xx,by rw [pol_mul, hu, pol_xx, pow_succ, mul_assoc]⟩

def flattenVars (p : P) : P := p.map fun t => (t.1,t.2.map fun _ => 0)
def zero (u : U) := isZero (flattenVars u.1)
theorem zero_iff (u : U) : zero u = true ↔ pol u = 0 := by
  have hz : val (flattenVars u.1) (MvPolynomial.X : ℕ → A) =
      val u.1 (fun _ => MvPolynomial.X 0) := by simp [flattenVars,val,Function.comp_def]
  rw [zero,zero_spec,hz]
  constructor
  · intro he
    have h := congrArg (MvPolynomial.aeval (R := ℚ) (fun _ : ℕ => (X : ℚ[X]))).toRingHom he
    rw [map_val,map_zero] at h
    simp only [Function.comp_def,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      MvPolynomial.aeval_X] at h
    rw [pol,h,zero_mul]
  · intro he
    have eq := (pol_den u).symm
    rw [he,zero_mul] at eq
    have h := congrArg (aeval (R := ℚ) (MvPolynomial.X 0 : A)).toRingHom eq
    rw [map_val,map_zero] at h
    simpa [Function.comp_def] using h

theorem pr_co : Primrec co := list_cons.comp (Primrec.id.pair (const [])) (const [])
theorem pr_cn : Primrec cn := pr_co.pair (const 0)
theorem pr_den : Primrec den := succ.comp snd
theorem pr_denInt : Primrec fun u => (den u : ℤ) :=
  (diffPrim.comp pr_den (const 0)).of_eq (by simp)
theorem pr_plus : Primrec₂ plus :=
  (list_append.comp (timesPrim.comp (fst.comp fst) (pr_co.comp (pr_denInt.comp snd)))
    (timesPrim.comp (fst.comp snd) (pr_co.comp (pr_denInt.comp fst)))).pair
      (nat_sub.comp (nat_mul.comp (pr_den.comp fst) (pr_den.comp snd)) (const 1))
theorem pr_mul : Primrec₂ mul :=
  (timesPrim.comp (fst.comp fst) (fst.comp snd)).pair
    (nat_sub.comp (nat_mul.comp (pr_den.comp fst) (pr_den.comp snd)) (const 1))
theorem pr_zero : Primrec zero :=
  zeroPrim.comp (list_map fst ((fst.comp snd).pair (list_map (snd.comp snd) (.const 0))).to₂)

def modulus (b : U × ℤ × ℕ) := plus (mul xx b.1) (rat b.2)
theorem pr_mod : Primrec modulus :=
  pr_plus.comp (pr_mul.comp (const xx) fst) ((pr_co.comp (fst.comp snd)).pair (snd.comp snd))

theorem root {b : U × ℤ × ℕ} (hb : zero b.1 ≠ true) :
    ∃ a : Q, aeval a (pol (modulus b)) = 0 := by
  apply IsAlgClosed.exists_eval₂_eq_zero (algebraMap ℚ Q)
  intro h
  have e := eq_C_of_degree_le_zero h.le
  rw [modulus,pol_plus,pol_mul,pol_xx,pol_rat] at e
  simp only [coeff_add,coeff_X_mul_zero,coeff_C_zero,zero_add] at e
  exact hb ((zero_iff _).mpr ((mul_eq_zero.mp (add_eq_right.mp e)).resolve_left X_ne_zero))

theorem modulus_min (a : Q) : ∃ b, zero b.1 ≠ true ∧ pol (modulus b) = minpoly ℚ a := by
  obtain ⟨p,hp⟩ := X_dvd_sub_C (p := minpoly ℚ a)
  obtain ⟨u,hu⟩ := onto p
  obtain ⟨c,hc⟩ := onto_C ((minpoly ℚ a).coeff 0)
  refine ⟨(u,c),?_,?_⟩
  · intro h
    have ep : p = 0 := hu.symm.trans ((zero_iff u).mp h)
    rw [ep,mul_zero,sub_eq_zero] at hp
    have ht := minpoly.natDegree_pos ((AlgebraicClosure.isAlgebraic ℚ).1 a).isIntegral
    have ht' : 0 < (minpoly ℚ a).natDegree := ht
    rw [hp,natDegree_C] at ht'
    omega
  · simp only [modulus, pol_plus,pol_mul,pol_xx,hu,hc,← hp,sub_add_cancel]

noncomputable def atPt (a : Q) (u : U) : Q := aeval a (pol u)
theorem at_add (a : Q) (u v : U) : atPt a (plus u v) = atPt a u + atPt a v := by
  simp [atPt,pol_plus]
theorem at_mul (a : Q) (u v : U) : atPt a (mul u v) = atPt a u * atPt a v := by
  simp [atPt,pol_mul]
theorem at_cn (a : Q) (z : ℤ) : atPt a (cn z) = z := by simp [atPt,pol_cn]

def horner (x : U) (l : List ℤ) := l.foldr (fun z y => plus (cn z) (mul x y)) (cn 0)
noncomputable def integerPoly (l : List ℤ) : ℤ[X] :=
  l.foldr (fun z y => C z + X * y) 0
theorem pr_horner : Primrec₂ horner :=
  list_foldr snd (const (cn 0))
    (pr_plus.comp (pr_cn.comp (fst.comp snd)) (pr_mul.comp (fst.comp fst) (snd.comp snd))).to₂

theorem at_horner (a : Q) (x : U) (l : List ℤ) :
    atPt a (horner x l) = aeval (atPt a x) (integerPoly l) := by
  induction l with
  | nil => simp [horner,integerPoly,at_cn]
  | cons z l ih =>
    change atPt a (plus (cn z) (mul x (horner x l))) =
      aeval (atPt a x) (C z + X * integerPoly l)
    simp [at_add,at_mul,at_cn,ih]

theorem iCoeff (l : List ℤ) (i : ℕ) : (integerPoly l).coeff i = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp [integerPoly,List.getD]
  | cons z l ih =>
    change (C z + X * integerPoly l).coeff i = _
    cases i <;> rw [coeff_add,coeff_C] <;> simp [coeff_X_mul,ih,List.getD]

def nice (N : ℕ) (l : List ℤ) : Bool :=
  decide (l.length ≤ N+1) && l.all (fun z => decide (z.natAbs ≤ N)) && !(l.all (· == 0))

theorem pr_nice : Primrec₂ nice := by
  have pn : Primrec (fun z : ℤ => z.natAbs) :=
    (nat_add.comp posPrim negPrim).of_eq (by intro z; omega)
  exact Primrec.and.comp (Primrec.and.comp
    ((nat_le.comp (list_length.comp snd) (succ.comp fst)).decide)
    (allPrim snd (nat_le.comp (pn.comp snd) (fst.comp fst)).decide.to₂))
    (Primrec.not.comp (allPrim snd (Primrec.beq.comp snd (const 0)).to₂))

theorem nice_spec (N : ℕ) (l : List ℤ) :
    nice N l = true ↔ l.length ≤ N+1 ∧ (∀ i, (l.getD i 0).natAbs ≤ N) ∧ integerPoly l ≠ 0 := by
  have aux (p : ℤ → Prop) (h0 : p 0) :
      (∀ z ∈ l, p z) ↔ ∀ i, p (l.getD i 0) := by
    constructor
    · intro h i
      by_cases hi : i < l.length
      · simpa [List.getD,hi] using h _ (List.getElem_mem hi)
      · simpa [List.getD,List.getElem?_eq_none (by omega : l.length ≤ i)] using h0
    · intro h z hz
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
      simpa [List.getD,hi] using h i
  have h : (∀ z ∈ l, z = (0:ℤ)) ↔ integerPoly l = 0 := by
    rw [aux (· = 0) rfl,Polynomial.ext_iff]
    simp only [iCoeff,coeff_zero]
  simp only [nice,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    Bool.eq_false_iff,List.all_eq_true,beq_iff_eq,h,aux (fun z => z.natAbs ≤ N) (by simp),
    and_assoc,ne_eq]

theorem nice_box (N : ℕ) (x : Q) :
    x ∈ Short.box N ↔ ∃ l, nice N l = true ∧ aeval x (integerPoly l) = 0 := by
  constructor
  · rintro ⟨q,hd,hc,hx⟩
    let l := List.ofFn fun i : Fin (N+1) => q.coeff i
    have eq : integerPoly l = q := by
      ext i
      rw [iCoeff]
      by_cases hi : i < N+1
      · rw [List.getD_eq_getElem _ _ (by simpa only [l,List.length_ofFn] using hi)]
        exact List.getElem_ofFn ..
      · rw [natDegree_le_iff_coeff_eq_zero.mp hd i (by omega)]
        exact List.getD_eq_default _ _ (by simp only [l,List.length_ofFn]; omega)
    obtain ⟨hne,he⟩ := mem_rootSet.mp hx
    exact ⟨l,(nice_spec ..).mpr ⟨by simp [l],fun i => by rw [← iCoeff,eq]; exact hc i,
      eq ▸ hne⟩,by rwa [eq]⟩
  · rintro ⟨l,hl,hx⟩
    obtain ⟨hlen,hc,hne⟩ := (nice_spec ..).mp hl
    refine ⟨integerPoly l,natDegree_le_iff_coeff_eq_zero.mpr ?_,fun i => ?_,
      mem_rootSet.mpr ⟨hne,hx⟩⟩
    · intro i hi
      rw [iCoeff]
      simp [List.getD,List.getElem?_eq_none (by omega : l.length ≤ i)]
    · rw [iCoeff]; exact hc i

abbrev Entry := U × List ℤ
abbrev XS := List Entry
def getX (x : XS) (i : ℕ) := (x.getD i (cn 0,[])).1
def word (x : XS) (l : W) := l.foldr (fun i v => mul (getX x i) v) (cn 1)
def substP (x : XS) (p : P) :=
  p.foldr (fun t v => plus (mul (cn t.1) (word x t.2)) v) (cn 0)

theorem pr_getX : Primrec₂ getX := fst.comp (list_getD (cn 0,[]))
theorem pr_word : Primrec₂ word :=
  list_foldr snd (const (cn 1))
    (pr_mul.comp (pr_getX.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd)).to₂
theorem pr_subst : Primrec₂ substP :=
  list_foldr snd (const (cn 0))
    (pr_plus.comp (pr_mul.comp (pr_cn.comp (fst.comp (fst.comp snd)))
      (pr_word.comp (fst.comp fst) (snd.comp (fst.comp snd)))) (snd.comp snd)).to₂

theorem at_word (a : Q) (x : XS) (l : W) :
    atPt a (word x l) = (l.map (atPt a ∘ getX x)).prod := by
  induction l with
  | nil => simp [word, at_cn]
  | cons i l ih =>
    change atPt a (mul (getX x i) (word x l)) = _
    rw [at_mul,ih,List.map_cons,List.prod_cons]; rfl

theorem at_subst (a : Q) (x : XS) (p : P) :
    atPt a (substP x p) = val p (atPt a ∘ getX x) := by
  induction p with
  | nil => simp [val,substP,at_cn]
  | cons t p ih =>
    change atPt a (plus (mul (cn t.1) (word x t.2)) (substP x p)) = _
    rw [at_add,at_mul,at_word,at_cn,ih]; rfl

def divides (f : U) (fs : List U) (e : U) : Bool :=
  !(fs.all fun h => !(zero (plus e (mul (cn (-1)) (mul f h)))))

theorem div_iff (f : U) (fs : List U) (e : U) :
    divides f fs e = true ↔ ∃ h ∈ fs, pol e = pol f * pol h := by
  simp [divides,zero_iff,pol_plus,pol_mul,pol_cn,← sub_eq_add_neg,sub_eq_zero]

theorem factors {a : Q} (L : List U) (hL : ∀ e ∈ L, atPt a e = 0)
    {f : U} (hf : pol f = minpoly ℚ a) : ∃ fs, ∀ e ∈ L, divides f fs e = true := by
  induction L with
  | nil => exact ⟨[],by simp⟩
  | cons e L ih =>
    obtain ⟨fs,hfs⟩ := ih (fun t ht => hL t (List.mem_cons_of_mem _ ht))
    obtain ⟨g,hg⟩ := minpoly.dvd ℚ a (show aeval a (pol e) = 0 from hL e List.mem_cons_self)
    obtain ⟨u,hu⟩ := onto g
    refine ⟨u :: fs,fun t ht => (div_iff ..).mpr ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨u,List.mem_cons_self,by rw [hf,hu]; exact hg⟩
    obtain ⟨v,hv,h⟩ := (div_iff ..).mp (hfs t ht)
    exact ⟨v,List.mem_cons_of_mem _ hv,h⟩

theorem at_div {a : Q} {f : U} (hf : aeval a (pol f) = 0) {fs : List U} {e : U}
    (he : divides f fs e = true) : atPt a e = 0 := by
  obtain ⟨v,_,h⟩ := (div_iff ..).mp he
  rw [atPt,h,map_mul,hf,zero_mul]

theorem generate {n : ℕ} (y : Fin n → Q) (z : Q) :
    ∃ a : Q, (∃ u, atPt a u = z) ∧ ∀ i, ∃ u, atPt a u = y i := by
  let S := insert z (Set.range y)
  have fin : S.Finite := (Set.finite_range y).insert z
  have : Finite S := fin
  let K := IntermediateField.adjoin ℚ S
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
    (fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).1 x).isIntegral)
  let b := Field.powerBasisOfFiniteOfSeparable ℚ K
  let a := K.val b.gen
  have h (x : Q) (hx : x ∈ S) : ∃ u, atPt a u = x := by
    let t : K := ⟨x,IntermediateField.subset_adjoin ℚ S hx⟩
    obtain ⟨p,hp⟩ := b.exists_eq_aeval' t
    obtain ⟨u,hu⟩ := onto p
    exact ⟨u,by rw [atPt,hu,show a = K.val b.gen from rfl,aeval_algHom_apply,← hp]; rfl⟩
  exact ⟨a,h z (Set.mem_insert _ _),fun i => h _ (Set.mem_insert_of_mem _ ⟨i,rfl⟩)⟩

abbrev Job := (ℕ × ℕ) × List P × P
abbrev Witness := (U × ℤ × ℕ) × XS × U × List U
def equations (j : Job) (x : XS) (v : U) : List U :=
  plus (mul v (substP x j.2.2)) (cn (-1)) ::
    (j.2.1.map (substP x) ++ x.map (fun t => horner t.1 t.2))
def check (j : Job) (w : Witness) :=
  (!zero w.1.1) && (w.2.1.length == j.1.1) &&
    w.2.1.all (fun t => nice j.1.2 t.2) &&
    (equations j w.2.1 w.2.2.1).all (divides (modulus w.1) w.2.2.2)

theorem pr_div : Primrec (fun p : (U × List U) × U => divides p.1.1 p.1.2 p.2) :=
  Primrec.not.comp (allPrim (snd.comp fst) (Primrec.not.comp (pr_zero.comp
    (pr_plus.comp (snd.comp fst) (pr_mul.comp (const _) (pr_mul.comp
      (fst.comp (fst.comp fst)) snd))))).to₂)

theorem pr_check : Primrec₂ check := by
  have x : Primrec (fun p : Job × Witness => p.2.2.1) := fst.comp (snd.comp snd)
  have v : Primrec (fun p : Job × Witness => p.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have eqs : Primrec (fun p : Job × Witness => equations p.1 p.2.2.1 p.2.2.2.1) :=
    list_cons.comp (pr_plus.comp (pr_mul.comp v (pr_subst.comp x (snd.comp (snd.comp fst)))) (const _))
      (list_append.comp (list_map (fst.comp (snd.comp fst))
        (pr_subst.comp (x.comp fst) snd).to₂)
        (list_map x (pr_horner.comp (fst.comp snd) (snd.comp snd)).to₂))
  have df := (pr_mod.comp (fst.comp (snd : Primrec (@Prod.snd Job Witness)))).pair
    (snd.comp (snd.comp (snd.comp snd)))
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.not.comp (pr_zero.comp (fst.comp (fst.comp snd))))
    (Primrec.beq.comp (list_length.comp x) (fst.comp (fst.comp fst))))
    (allPrim x (pr_nice.comp (snd.comp (fst.comp (fst.comp fst))) (snd.comp snd)).to₂))
    (allPrim eqs (pr_div.comp ((df.comp fst).pair snd)).to₂)

theorem check_spec (j : Job) (w : Witness) : check j w = true ↔
    zero w.1.1 ≠ true ∧ w.2.1.length = j.1.1 ∧
    (∀ t ∈ w.2.1, nice j.1.2 t.2 = true) ∧
    ∀ e ∈ equations j w.2.1 w.2.2.1, divides (modulus w.1) w.2.2.2 e = true := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,beq_iff_eq,
    List.all_eq_true,and_assoc,ne_eq]

theorem eq_spec (j : Job) (x : XS) (v : U) (a : Q) :
    (∀ e ∈ equations j x v, atPt a e = 0) ↔
      atPt a v * val j.2.2 (atPt a ∘ getX x) = 1 ∧
      (∀ p ∈ j.2.1, val p (atPt a ∘ getX x) = 0) ∧
      ∀ t ∈ x, aeval (atPt a t.1) (integerPoly t.2) = 0 := by
  simp only [equations,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_map,
    at_add,at_mul,at_subst,at_cn,at_horner, Int.cast_neg,Int.cast_one,← sub_eq_add_neg,sub_eq_zero]

theorem val_locus {n} (l : List (PolyCode n)) (z : ℕ → Q) (y : Fin n → Q)
    (h : ∀ i : Fin n, z i = y i) :
    (∀ p ∈ l.map raw, val p z = 0) ↔ y ∈ MvPolynomial.zeroLocus Q (Short.idealOf l) := by
  rw [Short.idealOf,MvPolynomial.zeroLocus_span]
  simp only [Set.mem_ofPred_eq,List.forall_mem_map,raw_val,h,evalCode,map_list_sum,
    List.map_map,Function.comp_def,map_mul,map_intCast,map_list_prod,MvPolynomial.aeval_X]

theorem val_word {r k} (p : PolyCode k) (w : Short.Words r k) (u : Tuple)
    (hu : ∀ i : Fin k, u.getD i.val [] = (w i).map Fin.val)
    (z : ℕ → Q) (y : Fin (r+r) → Q) (h : ∀ i : Fin (r+r), z i = y i) :
    val (expand (raw p) u) z = MvPolynomial.aeval y (Short.wordPoly p w) := by
  rw [expand_val,raw_val,Short.wordPoly]
  simp only [hu,evalCode,map_list_sum,List.map_map,Function.comp_def,h,
    map_mul,map_intCast,map_list_prod,MvPolynomial.aeval_X]

def job {r k} (l : List (PolyCode (r+r))) (p : PolyCode k) (N : ℕ) (u : Tuple) : Job :=
  ((r+r,N),l.map raw, expand (raw p) u)

theorem correct {r k} (l : List (PolyCode (r+r))) (p : PolyCode k) (N : ℕ)
    (w : Short.Words r k) (u : Tuple) (hu : ∀ i : Fin k, u.getD i.val [] = (w i).map Fin.val) :
    (∃ c, check (job l p N u) c = true) ↔
      ∃ y ∈ MvPolynomial.zeroLocus Q (Short.idealOf l), (∀ i, y i ∈ Short.box N) ∧
        MvPolynomial.aeval y (Short.wordPoly p w) ≠ 0 := by
  constructor
  · rintro ⟨⟨b,x,v,fs⟩,hc⟩
    obtain ⟨hb,hlen,hn,hd⟩ := (check_spec ..).mp hc
    obtain ⟨a,ha⟩ := root (b := b) hb
    have he := (eq_spec (job l p N u) x v a).mp (fun e he => at_div ha (hd e he))
    let y : Fin (r+r) → Q := fun i => atPt a (getX x i)
    refine ⟨y,(val_locus l (atPt a ∘ getX x) y (fun _ => rfl)).mp he.2.1,fun i => ?_,?_⟩
    · have hi : (i : ℕ) < x.length := by rw [show x.length = r+r from hlen]; exact i.isLt
      have hm : x.getD i (cn 0,[]) ∈ x := by
        rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
      exact (nice_box N _).mpr ⟨(x.getD i (cn 0,[])).2,hn _ hm,he.2.2 _ hm⟩
    · rw [← val_word p w u hu (atPt a ∘ getX x) y (fun _ => rfl)]
      exact right_ne_zero_of_mul_eq_one he.1
  · rintro ⟨y,hy,hn,hne⟩
    let z := MvPolynomial.aeval y (Short.wordPoly p w)
    obtain ⟨a,⟨v,hv⟩,hrep⟩ := generate y z⁻¹
    choose xs hxs using hrep
    choose qs hqs hq using fun i => (nice_box N (y i)).mp (hn i)
    let x : XS := List.ofFn fun i => (xs i,qs i)
    have hx (i : Fin (r+r)) : (atPt a ∘ getX x) i = y i := by
      simp only [Function.comp_apply,getX,List.getD_eq_getElem _ _ (by simp [x] : i.val < x.length),
        x,List.getElem_ofFn,Fin.eta,hxs]
    obtain ⟨b,hb,hf⟩ := modulus_min a
    have he : ∀ e ∈ equations (job l p N u) x v, atPt a e = 0 := by
      apply (eq_spec ..).mpr
      refine ⟨?_,(val_locus l _ _ hx).mpr hy,?_⟩
      · change atPt a v * val (expand (raw p) u) _ = 1
        rw [hv,val_word p w u hu _ y hx]
        exact inv_mul_cancel₀ hne
      · simp only [x,List.forall_mem_ofFn_iff,hxs,hq,implies_true]
    obtain ⟨fs,hfs⟩ := factors _ he hf
    refine ⟨(b,x,v,fs),(check_spec ..).mpr ⟨hb,by simp [x,job],?_,hfs⟩⟩
    simp only [x,job,List.forall_mem_ofFn_iff,hqs,implies_true]

def unpack (n : ℕ) : Job :=
  let i := readInput n.unpair.1.unpair.1
  ((i.1 + i.1,n.unpair.1.unpair.2),i.2.2.1,
    expand i.2.2.2 ((decode n.unpair.2).getD default))
theorem pr_unpack : Primrec unpack := by
  have d : Primrec readInput := option_getD_default.comp Primrec.decode
  have p := Primrec.unpair.comp (fst.comp Primrec.unpair)
  have i := d.comp (fst.comp p)
  exact ((nat_add.comp (fst.comp i) (fst.comp i)).pair (snd.comp p)).pair
    ((fst.comp (snd.comp (snd.comp i))).pair (expandPrim.comp (snd.comp (snd.comp (snd.comp i)))
      (option_getD_default.comp (Primrec.decode.comp (snd.comp Primrec.unpair)))))

theorem unpack_spec {r k} (l : List (PolyCode (r+r))) (p : PolyCode k) (N : ℕ) (u : Tuple) :
    unpack (Nat.pair (Nat.pair (inputCode l p) N) (encode u)) = job l p N u := by
  simp only [unpack,Nat.unpair_pair,readInput,input_eq,encodek,Option.getD_some,job]

theorem counter : Short.Counter := by
  let step (n m : ℕ) : Option ℕ :=
    if check (unpack n) ((decode m).getD default) then some 0 else none
  have ps : Primrec₂ step := Primrec.ite (Primrec.eq.comp
    (pr_check.comp (pr_unpack.comp fst) (option_getD_default.comp (Primrec.decode.comp snd)))
    (const true)) (const _) (const _)
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp (Partrec.rfindOpt ps.to_comp))
  have eq (n : ℕ) : 0 ∈ c.eval n ↔ ∃ w, check (unpack n) w = true := by
    rw [hc]
    constructor
    · intro h
      obtain ⟨m,hm⟩ := Nat.rfindOpt_spec h
      exact ⟨((decode m).getD default),by simpa [step,Option.mem_def] using hm⟩
    · rintro ⟨w,hw⟩
      have dom : (Nat.rfindOpt (step n)).Dom :=
        Nat.rfindOpt_dom.mpr ⟨encode w,0,by simp only [step,encodek,Option.getD_some,if_pos hw,Option.mem_def]⟩
      obtain ⟨b,hb⟩ := Part.dom_iff_mem.mp dom
      obtain ⟨m,hm⟩ := Nat.rfindOpt_spec hb
      change step n m = some b at hm
      unfold step at hm
      split at hm
      · exact (Option.some.inj hm).symm ▸ hb
      · contradiction
  refine ⟨c, fun r k l p N w u hu => ?_⟩
  rw [eq,unpack_spec,correct l p N w u hu]

end AlgebraCert

namespace UnitEstimates
open Height
variable {K : Type} [Field K] [NumberField K]
private theorem len_le {α : Type} [Encodable α] (l : List α) :
    l.length ≤ Encodable.encode l := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [List.length_cons, Encodable.encode_list_cons]
    exact Nat.succ_le_succ (ih.trans (Nat.right_le_pair _ _))

private theorem entry_le {α : Type} [Encodable α] (a : α) (l : List α) (ha : a ∈ l) :
    Encodable.encode a ≤ Encodable.encode l := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [Encodable.encode_list_cons]
    apply Nat.le_succ_of_le
    rcases List.mem_cons.mp ha with rfl|ha
    · exact Nat.left_le_pair _ _
    · exact (ih ha).trans (Nat.right_le_pair _ _)

private theorem abs_encode (z : ℤ) : z.natAbs ≤ Encodable.encode z := by
  cases z with
  | ofNat n =>
    change n ≤ Nat.bit false n
    simp [Nat.bit]; omega
  | negSucc n =>
    change n+1 ≤ Nat.bit true n
    simp [Nat.bit]; omega

private theorem coeff_bound (K : Type) [Field K] [NumberField K] (a : ℤ) :
    logHeight₁ (a : K) ≤ (a.natAbs : ℝ) * totalWeight K := by
  have h (n : ℕ) : logHeight₁ (n : K) ≤ (n:ℝ) * totalWeight K := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,Nat.cast_succ,add_mul,one_mul]
      have e : (totalWeight K:ℝ) * Real.log 2 ≤ (totalWeight K:ℝ) :=
        mul_le_of_le_one_right (by positivity) (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
      apply (logHeight₁_add_le _ _).trans
      rw [logHeight₁_one]
      linarith
  have hn := h a.natAbs
  rw [← Int.cast_natCast,Int.natCast_natAbs] at hn
  rcases le_total 0 a with ha|ha
  · rwa [abs_of_nonneg ha] at hn
  · rwa [abs_of_nonpos ha,Int.cast_neg,logHeight₁_neg] at hn

open Short OMA.S_mo_81906

variable {n k : ℕ}

noncomputable def monK (p : PolyCode k) (y : Fin n → K) (x : Grid k n) (i : Fin p.length) : K :=
  ((p.get i).2.map fun v => ∏ j, y j ^ x v j).prod

omit [NumberField K] in
private theorem nz_mon (p : PolyCode k) (y : Fin n → K) (hy : ∀ j, y j ≠ 0) (x : Grid k n)
    (i : Fin p.length) : monK p y x i ≠ 0 := by
  unfold monK
  refine List.prod_ne_zero ?_
  simp only [List.mem_map,not_exists,not_and]
  exact fun v _ => Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hy j)

omit [NumberField K] in
private theorem mon_mul (p : PolyCode k) (y : Fin n → K) (x : Grid k n)
    (d t : ℕ) (i : Fin p.length) :
    monK p y (cut x d t) i ^ d * monK p y (fun a b => t*x a b % d) i =
      monK p y x i ^ t := by
  unfold monK
  induction (p.get i).2 with
  | nil => simp
  | cons v l ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,List.prod_cons,
      mul_pow,mul_pow,mul_mul_mul_comm,ih,← Finset.prod_pow,← Finset.prod_mul_distrib,
      ← Finset.prod_pow]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [← pow_mul,← pow_add,← pow_mul,mul_comm _ t,cut,mul_comm _ d,Nat.div_add_mod]

private theorem mon_small (p : PolyCode k) (y : Fin n → K) {M T d : ℕ}
    (hn : n ≤ M) (hy : ∀ j, logHeight₁ (y j) ≤ T) (z : Grid k n)
    (hz : ∀ a b, z a b ≤ d) (i : Fin p.length) (hi : (p.get i).2.length ≤ M) :
    logHeight₁ (monK p y z i) ≤ d * ((M : ℝ) * (M * T)) := by
  have eh (v : Fin k) : logHeight₁ (∏ j, y j ^ z v j) ≤ M * ((d : ℝ) * T) := by
    refine (logHeight₁_prod_le _ _).trans ?_
    have e := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      (f := fun j => logHeight₁ (y j ^ z v j)) (g := fun _ => (d : ℝ) * T) fun j _ => by
        rw [logHeight₁_pow]
        exact (mul_le_mul_of_nonneg_left (hy j) (by positivity)).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hz v j) (by positivity))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at e
    exact e.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity))
  have h (l : List (Fin k)) :
      logHeight₁ ((l.map fun v => ∏ j, y j ^ z v j).prod) ≤
        l.length * ((M : ℝ) * (d * (T : ℝ))) := by
    induction l with
    | nil => simp
    | cons v l ih =>
      rw [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_add_one,add_mul,one_mul,add_comm]
      exact (logHeight₁_mul_le _ _).trans (add_le_add (eh v) ih)
  apply (h (p.get i).2).trans
  rw [show (d : ℝ) * (M * (M * (T : ℝ))) = M * (M * (d * (T : ℝ))) by ring]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)

private theorem div_le (a b : K) : logHeight₁ (a / b) ≤ logHeight₁ a + logHeight₁ b := by
  rw [div_eq_mul_inv]
  exact (logHeight₁_mul_le _ _).trans_eq (by rw [logHeight₁_inv])

private theorem along_cut (p : PolyCode k) (y : Fin n → K) (hy : ∀ j, y j ≠ 0)
    {M T A : ℕ} (hn : n ≤ M) (ht : ∀ j, logHeight₁ (y j) ≤ T)
    (x : Grid k n) (i j : Fin p.length) (hi : (p.get i).2.length ≤ M)
    (hj : (p.get j).2.length ≤ M) (h : logHeight₁ (monK p y x i / monK p y x j) ≤ A)
    (d : ℕ) (hd : 0 < d) (t : ℕ) (hdt : t ≤ d) :
    logHeight₁ (monK p y (cut x d t) i / monK p y (cut x d t) j) ≤
      (A : ℝ) + M * (M * (T : ℝ)) + M * (M * (T : ℝ)) := by
  let r : Grid k n := fun a b => t*x a b % d
  have hr (a b) : r a b ≤ d := (Nat.mod_lt _ hd).le
  have e : (monK p y (cut x d t) i / monK p y (cut x d t) j)^d =
      (monK p y x i / monK p y x j)^t * (monK p y r j / monK p y r i) := by
    have h₁ := mon_mul p y x d t i
    have h₂ := mon_mul p y x d t j
    rw [div_pow, div_pow, ← h₁, ← h₂]
    change _ = (monK p y (cut x d t) i ^ d * monK p y r i /
      (monK p y (cut x d t) j ^ d * monK p y r j)) * _
    have nri := nz_mon p y hy r i
    have nrj := nz_mon p y hy r j
    have nj := nz_mon p y hy (cut x d t) j
    field_simp
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hd : (0 : ℝ) < d)
  rw [← logHeight₁_pow,e]
  apply (logHeight₁_mul_le _ _).trans
  rw [logHeight₁_pow,mul_add,mul_add,add_assoc]
  apply add_le_add (mul_le_mul_of_nonneg_left h (by positivity) |>.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hdt) (by positivity)))
  exact (div_le _ _).trans (add_le_add (mon_small p y hn ht r hr _ hj)
    (mon_small p y hn ht r hr _ hi))

private def costBound (C M T : ℕ) := 1+C+M*(2*T)+M*(2*T)
private def endBound (C M T : ℕ) := UnitDescent.bound C M * costBound C M T + T + T

private theorem support_cost {I : Type} (s : Finset I) (f : I → K)
    {M T : ℕ} (hs : s.card ≤ M) (hf : ∀ i ∈ s, f i ≠ 0)
    (ht : ∀ i, logHeight₁ (f i) ≤ T) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v, v ∉ S → ∀ i ∈ s, v.valuation K (f i) = 1) ∧
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ M * (2*(T : ℝ)) := by
  obtain ⟨S,hS,b⟩ := log_support_family s f hf
  refine ⟨S,hS,b.trans ?_⟩
  apply le_trans (Finset.sum_le_sum (s := s) (g := fun _ => 2*(T : ℝ))
    (fun i _ => mul_le_mul_of_nonneg_left (ht i) (by norm_num)))
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)

private theorem endpoint (schmidt : EffectiveSchmidt) {C M T : ℕ}
    (hc : finrank ℚ K ≤ C) (hd : Real.log |(discr K : ℝ)| ≤ C)
    (p : PolyCode k) (hp : p.length ≤ M) (hn : n ≤ M)
    (y : Fin n → K) (hy : ∀ j, y j ≠ 0) (ht : ∀ j, logHeight₁ (y j) ≤ T)
    (x : Grid k n) (a : Fin p.length → K) (ha : ∀ i, logHeight₁ (a i) ≤ T)
    (s : Finset (Fin p.length))
    (hz : ∑ i ∈ s, a i * monK p y x i = 0)
    (hw : ∀ J : Finset (Fin p.length), J ⊂ s → J.Nonempty → ∑ i ∈ J, a i * monK p y x i ≠ 0)
    (i : Fin p.length) (hi : i ∈ s) (j : Fin p.length) (hj : j ∈ s) :
    logHeight₁ (monK p y x i / monK p y x j) ≤ endBound C M T := by
  classical
  by_cases he : i = j
  · rw [he,div_self (nz_mon p y hy _ _),logHeight₁_one]; positivity
  have nz (l) (hl : l ∈ s) : a l ≠ 0 := by
    intro hl0
    have sub : ({l} : Finset (Fin p.length)) ⊂ s :=
      Finset.ssubset_iff_of_subset (Finset.singleton_subset_iff.mpr hl)
        |>.mpr (by by_cases e : l = i
                   · exact ⟨j,hj,by simp [e,Ne.symm he]⟩
                   · exact ⟨i,hi,by simp [Ne.symm e]⟩)
    exact hw _ sub (by simp) (by simp [hl0])
  have hs : s.card ≤ M := (Finset.card_le_univ s).trans (by simpa using hp)
  obtain ⟨S,hS,bS⟩ := support_cost (M := M) Finset.univ y (by simpa using hn) (fun i _ => hy i) ht
  obtain ⟨U,hU,bU⟩ := support_cost s a hs nz ha
  let z := fun l => a l * monK p y x l
  have places (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S ∪ U) (l : Fin p.length) (hl : l ∈ s) :
      v.valuation K (z l) = 1 := by
    simp only [Finset.mem_union,not_or] at hv
    have ev (j) := hS v hv.1 j (Finset.mem_univ _)
    simp [z,monK,map_list_prod,map_prod,hU v hv.2 _ hl,ev,Function.comp_def]
  have total : Real.log |(discr K : ℝ)| +
      ∑ v ∈ S ∪ U, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ costBound C M T := by
    have union_le : (∑ v ∈ S ∪ U, Real.log (Ideal.absNorm v.asIdeal : ℝ)) ≤
        M * (2*(T : ℝ)) + M * (2*(T : ℝ)) := by
      apply le_trans _ (add_le_add bS bU)
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun v _ => Real.log_nonneg
        (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le))
    unfold costBound
    push_cast
    linarith only [hd,union_le]
  have hh := UnitDescent.sunit schmidt hc s (hs.trans (Nat.le_succ M)) z
    (fun l hl => mul_ne_zero (nz l hl) (nz_mon p y hy x l)) hz hw (S ∪ U) places _
    (by exact_mod_cast (show 1 ≤ costBound C M T by unfold costBound; omega)) total i j hi hj
  have key : monK p y x i / monK p y x j = z i / z j * a j * (a i)⁻¹ := by
    have hj' := nz j hj
    have hi' := nz i hi
    have nx := nz_mon p y hy x j
    unfold z
    field_simp
  rw [key]
  apply (logHeight₁_mul_le _ _).trans
  rw [logHeight₁_inv]
  apply (add_le_add (logHeight₁_mul_le _ _) le_rfl).trans
  unfold endBound
  push_cast
  exact add_le_add (add_le_add hh (ha j)) (ha i)


def ArithmeticData : Prop :=
  ∃ D : ℕ → ℕ, Computable D ∧ ∀ M N : ℕ, N ≤ M →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →ₐ[ℚ] Q),
      finrank ℚ K ≤ D M ∧ Real.log |(discr K : ℝ)| ≤ D M ∧
      (∀ z ∈ Short.box N, ∃ y, φ y = z ∧ logHeight₁ y ≤ D M) ∧
      ∀ L : ℕ, ∃ Z : Finset K, Z.card ≤ D (M+L) ∧ ∀ x, logHeight₁ x ≤ L → x ∈ Z

private def arcCost (C M : ℕ) :=
  let T := M*C+C
  endBound C M T + M*(M*T) + M*(M*T) + T
private def arcCard (D : ℕ → ℕ) (m : ℕ) :=
  let M := m+m
  let h := D (M + arcCost (D M) M) + 1
  M * h ^ (h ^ M * (M*M))

private theorem comp_cost {D : ℕ → ℕ} (pD : Computable D) : Computable (arcCard D) := by
  have pow : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).to_comp
  have add := Primrec.nat_add.to_comp
  have mul := Primrec.nat_mul.to_comp
  have c := UnitDescent.comp_bound pD
  have t := add.comp (mul.comp .id pD) pD
  have mt := mul.comp .id (mul.comp (.const 2) t)
  have mmt := mul.comp .id (mul.comp .id t)
  have a := mul.comp c (add.comp (add.comp (add.comp (.const 1) pD) mt) mt)
  have e : Computable (fun n => arcCost (D n) n) :=
    add.comp (add.comp (add.comp (add.comp (add.comp a t) t) mmt) mmt) t
  have z := add.comp (pD.comp (add.comp .id e)) (.const 1)
  exact (mul.comp .id (pow.comp z (mul.comp (pow.comp z .id) (mul.comp .id .id)))).comp
    (add.comp .id .id)

private theorem sizes {r k} (l : List (PolyCode (r+r))) (p : PolyCode k)
    (N : ℕ) (m : ℕ) (hm : m = Nat.pair (inputCode l p) N) :
    N ≤ m+m ∧ r+r ≤ m+m ∧ p.length ≤ m+m ∧
      ∀ j : Fin p.length, (p.get j).1.natAbs ≤ m+m ∧ (p.get j).2.length ≤ m+m := by
  have hN : N ≤ m := hm ▸ Nat.right_le_pair _ _
  have hI : inputCode l p ≤ m := hm ▸ Nat.left_le_pair _ _
  simp only [inputCode,Encodable.encode_prod_val,Encodable.encode_nat] at hI
  have hr := (Nat.left_le_pair _ _).trans hI
  have h : Encodable.encode p ≤ m+m :=
    ((Nat.right_le_pair _ _).trans ((Nat.right_le_pair _ _).trans
      ((Nat.right_le_pair _ _).trans hI))).trans (by omega)
  refine ⟨by omega,by omega,(len_le p).trans h, fun j => ?_⟩
  have ht := (entry_le _ p (List.get_mem p j)).trans h
  rw [show p.get j = ((p.get j).1,(p.get j).2) by rfl,Encodable.encode_prod_val] at ht
  exact ⟨(abs_encode _).trans ((Nat.left_le_pair _ _).trans ht),
    (len_le _).trans ((Nat.right_le_pair _ _).trans ht)⟩

private theorem transfer (schmidt : EffectiveSchmidt) {C M : ℕ} (hc : finrank ℚ K ≤ C)
    (hd : Real.log |(discr K : ℝ)| ≤ C) (φ : K →ₐ[ℚ] Q) (p : PolyCode k)
    (hp : p.length ≤ M) (hn : n ≤ M)
    (hs : ∀ j : Fin p.length, (p.get j).1.natAbs ≤ M ∧ (p.get j).2.length ≤ M)
    (y : Fin n → Q) (hy : ∀ j, y j ≠ 0)
    (lift : ∀ i, ∃ z, φ z = y i ∧ logHeight₁ z ≤ C)
    (x : Grid k n) (s : Finset (Fin p.length)) (h : atom p y x s)
    (d : ℕ) (hd' : 0 < d) (t : ℕ) (ht : t ≤ d)
    (i : Fin p.length) (hi : i ∈ s) (j : Fin p.length) (hj : j ∈ s) :
    ∃ z, φ z = mon p y (cut x d t) i / mon p y (cut x d t) j ∧
      logHeight₁ z ≤ arcCost C M := by
  choose z hz bt using lift
  have nz (l) : z l ≠ 0 := fun he => hy l (by rw [← hz,he,map_zero])
  have he (v : Grid k n) (a) : φ (monK p z v a) = mon p y v a := by
    simp only [monK,mon,map_list_prod,List.map_map,Function.comp_def,map_prod,map_pow,hz]
  let T := M*C+C
  have b (l) : logHeight₁ (z l) ≤ T :=
    (bt l).trans (by exact_mod_cast (show C ≤ T by unfold T; omega))
  let a := fun j : Fin p.length => ((p.get j).1 : K)
  have ba (l) : logHeight₁ (a l) ≤ T := by
    apply (coeff_bound K _).trans
    rw [totalWeight_eq_finrank]
    exact_mod_cast (Nat.mul_le_mul (hs l).1 hc).trans (Nat.le_add_right _ _)
  have eq (S : Finset (Fin p.length)) : (∑ i ∈ S, a i * monK p z x i) = 0 ↔
      (∑ i ∈ S, entry p y x i) = 0 := by
    rw [← φ.injective.eq_iff]
    simp only [a,map_sum,map_mul,map_intCast,he,map_zero,entry,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
  have e := endpoint schmidt hc hd p hp hn z nz b x a ba s ((eq s).mpr h.1)
    (fun J hJ nJ h0 => h.2 J hJ nJ ((eq J).mp h0)) i hi j hj
  refine ⟨monK p z (cut x d t) i / monK p z (cut x d t) j,by rw [map_div₀,he,he],?_⟩
  apply (along_cut p z nz hn b x i j (hs i).2 (hs j).2 e d hd' t ht).trans
  change _ ≤ ((endBound C M T + M*(M*T) + M*(M*T) + T : ℕ) : ℝ)
  push_cast
  exact le_add_of_nonneg_right (by positivity)
theorem arcs (schmidt : EffectiveSchmidt) (data : ArithmeticData) : ArcBound := by
  classical
  obtain ⟨D,pD,d⟩ := data
  refine ⟨arcCard D,comp_cost pD,fun r k l p N => ?_⟩
  let m := Nat.pair (inputCode l p) N
  let M := m+m
  obtain ⟨hN,hr,hp,hs⟩ := sizes l p N m rfl
  obtain ⟨K,_,_,φ,hc,hd,lift,num⟩ := d M N hN
  let L := arcCost (D M) M
  let H := D (M+L) + 1
  obtain ⟨F,hF,mem⟩ := num L
  let Z := F.image φ
  have hz (x : Q) (hx : x ∈ Short.box N) : x ∈ Z := by
    obtain ⟨z,rfl,hz⟩ := lift _ hx
    refine Finset.mem_image.mpr ⟨z,mem _ (hz.trans ?_),rfl⟩
    exact_mod_cast (show D M ≤ L by unfold L arcCost; dsimp; omega)
  let W := Fintype.piFinset (fun _ : Fin (r+r) => Z)
  let Y := W.filter fun y =>
    y ∈ MvPolynomial.zeroLocus Q (idealOf l) ∧ ∀ i, y i ∈ Short.box N
  have iffY (y) : y ∈ Y ↔ y ∈ MvPolynomial.zeroLocus Q (idealOf l) ∧
      ∀ i, y i ∈ Short.box N := by
    rw [Finset.mem_filter,and_iff_right_of_imp]
    exact fun h => Fintype.mem_piFinset.mpr fun i => hz _ (h.2 i)
  refine ⟨Y,Z,iffY,?_,?_⟩
  · have hZ : Z.card ≤ H := Finset.card_image_le.trans (hF.trans (Nat.le_succ _))
    have hH : 0 < H := Nat.succ_pos _
    have hY : Y.card ≤ H ^ M := by
      apply (Finset.card_filter_le _ _).trans
      rw [show W.card = Z.card ^ (r+r) from Fintype.card_piFinset_const _ _]
      exact (Nat.pow_le_pow_left hZ _).trans (Nat.pow_le_pow_right hH hr)
    exact Nat.mul_le_mul hr ((Nat.pow_le_pow_left hZ _).trans
      (Nat.pow_le_pow_right hH (Nat.mul_le_mul hY (Nat.mul_le_mul hp hp))))
  · intro y hy ny x s h d hd' t ht i hi j hj
    obtain ⟨z,hz',bz⟩ := transfer schmidt hc hd φ p hp hr hs y ny
      (fun a => lift _ (((iffY _).mp hy).2 a)) x s h d hd' t ht i hi j hj
    exact Finset.mem_image.mpr ⟨z,mem _ bz,hz'⟩
end UnitEstimates


namespace Arithmetic
open NumberField Height Module
open scoped Real NNReal

variable {K : Type} [Field K] [NumberField K]
private theorem embed_le (v : InfinitePlace K) (x : K) {B : ℕ} (hb : logHeight₁ x ≤ B) :
    ‖v.embedding x‖ ≤ (3:ℝ)^B := by
  rw [v.norm_embedding_eq]
  have h : Real.log (v x) ≤ B := by
    apply le_trans _ hb
    rw [NumberField.logHeight₁_eq]
    apply le_add_of_le_of_nonneg _ (finsum_nonneg fun _ => Real.posLog_nonneg)
    apply le_trans _ (Finset.single_le_sum
      (f := fun w : InfinitePlace K => (w.mult : ℝ) * log⁺ (w x))
      (fun w _ => mul_nonneg (by positivity) Real.posLog_nonneg) (Finset.mem_univ v))
    apply (le_max_right 0 (Real.log (v x))).trans
    exact le_mul_of_one_le_left Real.posLog_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr v.mult_ne_zero)
  by_cases hx : x = 0
  · rw [hx,map_zero]; positivity
  rw [← Real.exp_log (show 0 < v x from InfinitePlace.pos_iff.mpr hx)]
  apply (Real.exp_le_exp.mpr h).trans
  have e := Real.exp_nat_mul 1 B
  rw [mul_one] at e
  rw [e]
  exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _

private noncomputable def bucket (R : ℕ) (x : ℝ) : ℤ := ⌊2*(R:ℝ)*x⌋
private theorem bucket_mem (R : ℕ) (x : ℝ) (hx : |x| ≤ R) :
    bucket R x ∈ Finset.Icc (-((2*R*R:ℕ):ℤ)) ((2*R*R:ℕ):ℤ) := by
  obtain ⟨lo,hi⟩ := abs_le.mp hx
  rw [Finset.mem_Icc,bucket]
  constructor
  · apply Int.le_floor.mpr
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α := ℝ) R)]
  · apply (Int.cast_le (R := ℝ)).mp
    apply (Int.floor_le _).trans
    push_cast
    exact mul_le_mul_of_nonneg_left hi (by positivity)

private theorem bucket_close {R : ℕ} {x y : ℝ} (h : bucket R x = bucket R y) :
    2*(R:ℝ)*|x-y| < 1 := by
  have aux (x : ℝ) : (bucket R x : ℝ) ≤ 2*(R:ℝ)*x ∧
      2*(R:ℝ)*x < bucket R x + (1:ℝ) := ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
  have hx := aux x
  rw [h] at hx
  rw [← abs_of_nonneg (by positivity : 0 ≤ 2*(R:ℝ)),← abs_mul,abs_lt]
  constructor <;> linarith [aux y]

private theorem pack {R : ℕ} (F : Finset K) (v : InfinitePlace K)
    (small : ∀ x ∈ F, ‖v.embedding x‖ ≤ (R:ℝ))
    (sep : ∀ x ∈ F, ∀ y ∈ F, ‖v.embedding (x-y)⁻¹‖ ≤ (R:ℝ)) :
    F.card ≤ (2*R*R+1+2*R*R)^2 := by
  classical
  let I := Finset.Icc (-((2*R*R:ℕ):ℤ)) ((2*R*R:ℕ):ℤ)
  let f := fun x => (bucket R (v.embedding x).re, bucket R (v.embedding x).im)
  have bd : F.card ≤ (I ×ˢ I).card := by
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      exact Finset.mem_product.mpr ⟨bucket_mem _ _ ((Complex.abs_re_le_norm _).trans (small x hx)),
        bucket_mem _ _ ((Complex.abs_im_le_norm _).trans (small x hx))⟩
    · intro x hx y hy h
      by_contra ne
      have r := bucket_close (x := (v.embedding x).re) (y := (v.embedding y).re) (R := R) (congrArg Prod.fst h)
      have i := bucket_close (x := (v.embedding x).im) (y := (v.embedding y).im) (R := R) (congrArg Prod.snd h)
      have b := sep x hx y hy
      rw [map_inv₀,norm_inv] at b
      have pn : 0 < ‖v.embedding (x-y)‖ :=
        norm_pos_iff.mpr ((map_ne_zero_iff _ v.embedding.injective).mpr (sub_ne_zero.mpr ne))
      have m := (inv_le_iff_one_le_mul₀ pn).mp b
      rw [map_sub] at m
      have t := Complex.norm_le_abs_re_add_abs_im (v.embedding x - v.embedding y)
      rw [Complex.sub_re,Complex.sub_im] at t
      nlinarith [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α := ℝ) R)]
  rw [Finset.card_product] at bd
  rw [pow_two]
  have ci : I.card = 2*R*R+1+2*R*R := by
    unfold I
    rw [Int.card_Icc]
    omega
  rwa [ci] at bd

private def ball (c L : ℕ) :=
  let R := 3^(c+L+L)
  (2*R*R+1+2*R*R)^2

theorem packing (K : Type) [Field K] [NumberField K] {c : ℕ} (hc : finrank ℚ K ≤ c) (L : ℕ) :
    ∃ Z : Finset K, Z.card ≤ ball c L ∧ ∀ x, logHeight₁ x ≤ L → x ∈ Z := by
  classical
  let fin := NumberField.finite_setOfPred_logHeight₁_le K (L : ℝ)
  let v : InfinitePlace K := Classical.ofNonempty
  refine ⟨fin.toFinset,pack (R := 3^(c+L+L)) _ v ?_ ?_,fun x hx => fin.mem_toFinset.mpr hx⟩
  · intro x hx
    push_cast
    exact embed_le v _ (B := c+L+L) ((show logHeight₁ x ≤ L from fin.mem_toFinset.mp hx).trans
      (by exact_mod_cast (show L ≤ c+L+L by omega)))
  intro x hx y hy
  rw [Nat.cast_pow,Nat.cast_ofNat]
  apply embed_le
  rw [logHeight₁_inv]
  apply (logHeight₁_sub_le _ _).trans
  rw [totalWeight_eq_finrank,Nat.cast_add,Nat.cast_add]
  apply add_le_add (add_le_add _ (fin.mem_toFinset.mp hx)) (fin.mem_toFinset.mp hy)
  have h : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (mul_le_of_le_one_right (by positivity) h).trans
  exact_mod_cast hc
open Polynomial
abbrev Q := AlgebraicClosure ℚ
def box (N : ℕ) : Set Q :=
  {x | ∃ q : Polynomial ℤ, q.natDegree ≤ N ∧
    (∀ i, (q.coeff i).natAbs ≤ N) ∧ x ∈ q.rootSet Q}

private theorem int_height {x : K} (h : IsIntegral ℤ x) {B : ℕ}
    (hb : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ B) :
    logHeight₁ x ≤ (finrank ℚ K : ℝ) * B := by
  have e (v : FinitePlace K) : log⁺ (v x) = 0 := by
    rw [Real.posLog_eq_zero_iff,abs_of_nonneg (apply_nonneg _ _)]
    obtain ⟨w,rfl⟩ := FinitePlace.equivHeightOneSpectrum.symm.surjective v
    exact FinitePlace.norm_le_one K w (⟨x,h⟩ : 𝓞 K)
  rw [NumberField.logHeight₁_eq]
  simp only [e,finsum_zero,add_zero,← totalWeight_eq_finrank,totalWeight_eq_sum_mult,
    Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro v _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.posLog_apply,← v.norm_embedding_eq]
  exact max_le (by positivity) ((Real.log_le_self (norm_nonneg _)).trans (hb _))

private theorem mapped {E F : Type} [Field E] [Field F] (σ : E →+* F) (x : E)
    (p : ℤ[X]) : aeval (σ x) p = σ (aeval x p) := by
  exact aeval_algHom_apply (σ.toIntAlgHom) x p

private theorem root_norm {q : ℤ[X]} {N : ℕ} (hn : q ≠ 0)
    (hc : ∀ j, (q.coeff j).natAbs ≤ N) (z : ℂ) (hz : aeval z q = 0) :
    ‖z‖ ≤ N + (1:ℝ) := by
  let f := algebraMap ℤ ℂ
  let p := q.map f
  have inj : Function.Injective f := Int.cast_injective
  have h : p ≠ 0 := (Polynomial.map_ne_zero_iff inj).mpr hn
  have r : IsRoot p z := by
    unfold p; rw [IsRoot,eval_map]; exact hz
  have lead : 1 ≤ ‖p.leadingCoeff‖₊ := by
    have c : 1 ≤ q.leadingCoeff.natAbs := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hn)
    apply NNReal.coe_le_coe.mp
    unfold p; rw [leadingCoeff_map_of_injective inj]
    simp only [NNReal.coe_one,coe_nnnorm,f,algebraMap_int_eq,eq_intCast,Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast c
  have b : cauchyBound p ≤ (N:ℝ≥0)+1 := by
    unfold cauchyBound
    apply add_le_add_left
    apply (div_le_self (by positivity) lead).trans
    apply Finset.sup_le
    intro j _
    apply NNReal.coe_le_coe.mp
    unfold p; rw [coeff_map]
    simp only [NNReal.coe_natCast,coe_nnnorm,f,algebraMap_int_eq,eq_intCast,Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast hc j
  exact_mod_cast (IsRoot.norm_lt_cauchyBound h r).le.trans b

private def polyCount (N : ℕ) := (N+1+N)^(N+1)
private def size (N : ℕ) := polyCount N * N + 1
private def rank (N : ℕ) := size N ^ size N

theorem box_bound (N : ℕ) : ∃ S : Finset Q, (↑S : Set Q) = box N ∧ S.card ≤ size N := by
  classical
  let I := Finset.Icc (-(N:ℤ)) (N:ℤ)
  let P := {q : ℤ[X] | q.natDegree ≤ N ∧ ∀ i, (q.coeff i).natAbs ≤ N}
  let f := fun q : ℤ[X] => fun i : Fin (N+1) => q.coeff i
  let T := Fintype.piFinset (fun _ : Fin (N+1) => I)
  have h : Set.MapsTo f P (↑T : Set _) := by
    intro q hq
    refine Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr ?_)
    have := hq.2 i
    dsimp [f]
    omega
  have i : Set.InjOn f P := by
    intro a ha b hb e
    ext j
    by_cases hj : j < N+1
    · exact congrFun e ⟨j,hj⟩
    rw [natDegree_le_iff_coeff_eq_zero.mp ha.1 _ (by omega),
      natDegree_le_iff_coeff_eq_zero.mp hb.1 _ (by omega)]
  have fin := T.finite_toSet.of_injOn h i
  have bd : fin.toFinset.card ≤ polyCount N := by
    have hT : T.card = polyCount N := by
      rw [Fintype.card_piFinset_const]
      congr 1
      unfold I
      rw [Int.card_Icc]
      omega
    rw [← hT]
    apply Finset.card_le_card_of_injOn f
    · exact fun q hq => h (fin.mem_toFinset.mp hq)
    · exact fun q hq t ht => i (fin.mem_toFinset.mp hq) (fin.mem_toFinset.mp ht)
  let U := fin.toFinset.biUnion fun q => (q.aroots Q).toFinset
  refine ⟨U,?_,?_⟩
  · ext x
    simp only [U,Finset.mem_coe,Finset.mem_biUnion,fin.mem_toFinset,
      Multiset.mem_toFinset,box,Set.mem_ofPred_eq,P,rootSet_def]
    grind
  apply (Finset.card_biUnion_le).trans
  have aux (q) (hq : q ∈ fin.toFinset) : (q.aroots Q).toFinset.card ≤ N :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (natDegree_map_le.trans (fin.mem_toFinset.mp hq).1))
  apply (Finset.sum_le_sum aux).trans
  rw [Finset.sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ bd).trans (Nat.le_succ _)

abbrev Emb (K : Type) [Field K] [Algebra ℚ K] := K →ₐ[ℚ] ℂ
private def sepCost (d B : ℕ) := d * (d * B)
private theorem separate {d B : ℕ} (φ : Emb K)
    (gen : ∀ ψ : Emb K, φ ≠ ψ →
      ∃ u : K, IsIntegral ℤ u ∧ (∀ τ : Emb K, ‖τ u‖ ≤ B) ∧ φ u ≠ ψ u)
    (s : Finset (Emb K)) (hs : s.card ≤ d) :
    ∃ a : K, IsIntegral ℤ a ∧ (∀ τ : Emb K, ‖τ a‖ ≤ (s.card:ℝ)*(d*(B:ℝ))) ∧
      ∀ ψ ∈ s, φ a = ψ a → φ = ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,isIntegral_zero,by simp⟩
  | @insert ψ s hψ ih =>
    rw [Finset.card_insert_of_notMem hψ] at hs
    obtain ⟨a,ha,ba,sa⟩ := ih (by omega)
    by_cases e : φ = ψ ∨ φ a ≠ ψ a
    · refine ⟨a,ha,fun τ => (ba τ).trans ?_,?_⟩
      · rw [Finset.card_insert_of_notMem hψ]; gcongr; omega
      intro τ hτ hh
      rcases Finset.mem_insert.mp hτ with rfl|h
      · tauto
      exact sa _ h hh
    push Not at e
    obtain ⟨b,hb,bb,sb⟩ := gen ψ e.1
    let bad := (insert ψ s).image fun τ => (τ a - φ a) / (φ b - τ b)
    let good := (Finset.range (d+1)).image fun m : ℕ => (m:ℂ)
    have lt : bad.card < good.card := by
      have hg : good.card = d+1 := by
        unfold good
        rw [Finset.card_image_of_injective _ (Nat.cast_injective (R := ℂ)),Finset.card_range]
      rw [hg]
      apply Nat.lt_succ_of_le
      apply Finset.card_image_le.trans
      rwa [Finset.card_insert_of_notMem hψ]
    obtain ⟨c,hc,notin⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hc
    have hm' := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have im : IsIntegral ℤ (m : K) := by
      simpa using (isIntegral_algebraMap (A := K) (x := (m:ℤ)))
    refine ⟨a + (m:K)*b,ha.add (im.mul hb),?_,?_⟩
    · intro τ
      rw [map_add,map_mul,map_natCast,Finset.card_insert_of_notMem hψ,Nat.cast_add_one,
        add_mul,one_mul]
      apply (norm_add_le _ _).trans
      rw [norm_mul,Complex.norm_natCast]
      exact add_le_add (ba τ) (mul_le_mul (by exact_mod_cast hm') (bb τ)
        (norm_nonneg _) (by positivity))
    · intro τ hτ he
      simp only [map_add,map_mul,map_natCast] at he
      by_cases eq : φ b = τ b
      · rw [eq] at he
        rcases Finset.mem_insert.mp hτ with rfl|h
        · exact (sb eq).elim
        exact sa _ h (add_right_cancel he)
      exfalso
      exact notin (Finset.mem_image.mpr ⟨τ,hτ,(div_eq_iff (sub_ne_zero.mpr eq)).mpr (by linear_combination -he)⟩)

private theorem discr_le {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K)
    (h : ∀ i, IsIntegral ℤ (b i)) :
    |(discr K : ℝ)| ≤ ‖algebraMap ℚ ℂ (Algebra.discr ℚ b)‖ := by
  classical
  let e := b.indexEquiv (integralBasis K)
  let c := b.reindex e
  let P := (integralBasis K).toMatrix c
  have hint : IsIntegral ℤ P.det := by
    apply IsIntegral.det
    intro i j
    let x : 𝓞 K := ⟨b (e.symm j),h _⟩
    unfold P c
    rw [Basis.toMatrix_apply,Basis.reindex_apply]
    change IsIntegral ℤ ((integralBasis K).repr (algebraMap (𝓞 K) K x) i)
    rw [integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have eq : Algebra.discr ℚ b = (z:ℚ)^2 * (discr K:ℚ) := by
    rw [coe_discr, show (z:ℚ) = P.det from hz, ← Algebra.discr_of_matrix_vecMul]
    unfold P
    rw [Basis.toMatrix_map_vecMul]
    unfold c
    rw [Basis.coe_reindex]
    exact (Algebra.discr_reindex ℚ b e).symm
  have nz : z ≠ 0 := by
    intro h0
    exact Algebra.discr_not_zero_of_basis ℚ b (by rw [eq,h0]; simp)
  rw [eq,map_mul,map_pow,map_intCast,map_intCast,norm_mul,norm_pow,
    Complex.norm_intCast,Complex.norm_intCast]
  apply le_mul_of_one_le_left (abs_nonneg _)
  apply one_le_pow₀
  exact_mod_cast (show (1:ℤ) ≤ |z| by have := abs_pos.mpr nz; omega)

private def disc (d B : ℕ) :=
  let R := sepCost d B
  (((R + R + 1)^2)^d)^d

private theorem discr_bound {B d : ℕ} (hd : finrank ℚ K ≤ d)
    (gen : ∀ φ ψ : Emb K, φ ≠ ψ →
      ∃ u : K, IsIntegral ℤ u ∧ (∀ τ : Emb K, ‖τ u‖ ≤ B) ∧ φ u ≠ ψ u) :
    Real.log |(discr K : ℝ)| ≤ disc d B := by
  classical
  let φ : Emb K := IsAlgClosed.lift
  have card : Fintype.card (Emb K) = finrank ℚ K := AlgHom.card ℚ K ℂ
  obtain ⟨a,ha,ba,sa⟩ := separate (d := d) φ (gen φ) Finset.univ (by simpa only
    [Finset.card_univ,card] using hd)
  have top : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤ :=
    (Field.primitive_element_iff_algHom_eq_of_eval ℚ ℂ (fun _ => IsAlgClosed.splits _) a φ).mpr
      fun ψ => sa ψ (Finset.mem_univ ψ)
  let pb := (IntermediateField.adjoin.powerBasis (IsIntegral.of_finite ℚ a)).map
    ((IntermediateField.equivOfEq top).trans IntermediateField.topEquiv)
  have gen_eq : pb.gen = a := rfl
  have dim : pb.dim = finrank ℚ K := pb.finrank.symm
  let e : Fin pb.dim ≃ Emb K := Fintype.equivOfCardEq (by rw [Fintype.card_fin,dim,card])
  let R := sepCost d B
  let b : ℝ := (R+R+1:ℕ)
  have bn : 1 ≤ b := by unfold b; norm_cast; omega
  have small (i) : ‖e i pb.gen‖ ≤ R := by
    rw [gen_eq]
    apply (ba (e i)).trans
    unfold R sepCost
    rw [Finset.card_univ,card]
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)
  apply (Real.log_le_self (abs_nonneg _)).trans
  apply (discr_le pb.basis (fun i => by rw [pb.basis_eq_pow,gen_eq]; exact ha.pow _)).trans
  rw [Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e,norm_prod]
  have aux (i : Fin pb.dim) : ‖∏ j ∈ Finset.Ioi i, (e j pb.gen - e i pb.gen)^2‖ ≤
      (b^2)^d := by
    rw [norm_prod]
    apply le_trans (b := ∏ _ ∈ Finset.Ioi i, b^2)
    · apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro j _
      rw [norm_pow]
      apply pow_le_pow_left₀ (norm_nonneg _)
      apply (norm_sub_le _ _).trans
      exact (add_le_add (small j) (small i)).trans (by unfold b; push_cast; linarith)
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ (one_le_pow₀ bn) ((Finset.card_le_univ _).trans
      (by rw [Fintype.card_fin,dim]; exact hd))
  apply le_trans (b := ∏ _ : Fin pb.dim, (b^2)^d) (Finset.prod_le_prod
    (fun _ _ => norm_nonneg _) (fun i _ => aux i))
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,dim]
  apply (pow_le_pow_right₀ (one_le_pow₀ (one_le_pow₀ bn)) hd).trans
  unfold b R disc
  simp
private def rootBound (M : ℕ) := M*(M+1)
private def liftCost (M : ℕ) := rank M * rootBound M + rank M * M

private theorem scaling {M : ℕ} {y : K} (φ : K →ₐ[ℚ] Q) (h : φ y ∈ box M) :
    ∃ c : ℤ, c ≠ 0 ∧ c.natAbs ≤ M ∧ IsIntegral ℤ ((c:K)*y) ∧
      ∀ σ : K →+* ℂ, ‖σ ((c:K)*y)‖ ≤ rootBound M := by
  obtain ⟨q,_,hc,hq⟩ := h
  obtain ⟨hn,hz⟩ := mem_rootSet.mp hq
  have hy : aeval y q = 0 := by
    apply φ.injective
    rw [map_zero]
    exact (mapped φ.toRingHom y q).symm.trans hz
  let c := q.leadingCoeff
  have cb : c.natAbs ≤ M := hc q.natDegree
  refine ⟨c,leadingCoeff_ne_zero.mpr hn,cb,?_,?_⟩
  · simpa only [zsmul_eq_mul] using isIntegral_leadingCoeff_smul q y hy
  intro σ
  have bound := root_norm hn hc (σ y) ((mapped σ y q).trans (by rw [hy,map_zero]))
  rw [map_mul,map_intCast,norm_mul,Complex.norm_intCast]
  unfold rootBound
  push_cast
  refine mul_le_mul ?_ bound (norm_nonneg _) (by positivity)
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact_mod_cast cb

private theorem small_height {M : ℕ} (hd : finrank ℚ K ≤ rank M) (φ : K →ₐ[ℚ] Q)
    {y : K} (h : φ y ∈ box M) : logHeight₁ y ≤ liftCost M := by
  obtain ⟨c,hn,hc,hint,he⟩ := scaling φ h
  have h1 := int_height hint he
  have h2 : logHeight₁ (c:K) ≤ (finrank ℚ K : ℝ)*M := by
    apply int_height (by simpa using (isIntegral_algebraMap (A := K) (x := c)))
    intro σ
    rw [map_intCast,Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast hc
  have e : y = (c:K)*y * (c:K)⁻¹ := by
    have ne : (c:K) ≠ 0 := by exact_mod_cast hn
    field_simp
  rw [e]
  apply (logHeight₁_mul_le _ _).trans
  rw [logHeight₁_inv]
  apply (add_le_add h1 h2).trans
  unfold liftCost
  push_cast
  gcongr

private theorem number_field (M : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →ₐ[ℚ] Q),
      finrank ℚ K ≤ rank M ∧ Real.log |(discr K : ℝ)| ≤ disc (rank M) (rootBound M) ∧
        ∀ z ∈ box M, ∃ y, φ y = z ∧ logHeight₁ y ≤ liftCost M := by
  classical
  obtain ⟨S,hS,bs⟩ := box_bound M
  let K := IntermediateField.adjoin ℚ (S : Set Q)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
    (fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).1 x).isIntegral)
  have : NumberField K := ⟨⟩
  let φ := K.val
  let valS : S → K := fun z => ⟨z,IntermediateField.subset_adjoin ℚ (S : Set Q) z.property⟩
  have mem (z : S) : φ (valS z) ∈ box M := hS ▸ (show z.val ∈ (S : Set Q) from z.property)
  have perm (ψ : K →ₐ[ℚ] Q) (z : S) : ψ (valS z) ∈ (S : Set Q) := by
    rw [hS]
    obtain ⟨q,hd,hc,hq⟩ := mem z
    obtain ⟨hne,he⟩ := mem_rootSet.mp hq
    have hz : aeval (valS z) q = 0 := by
      apply φ.injective
      rw [map_zero]
      exact (mapped φ.toRingHom _ _).symm.trans he
    exact ⟨q,hd,hc,mem_rootSet.mpr ⟨hne,(mapped ψ.toRingHom _ _).trans ((congrArg ψ.toRingHom hz).trans (map_zero _))⟩⟩
  have hd : finrank ℚ K ≤ rank M := by
    let f : (K →ₐ[ℚ] Q) → S → S := fun ψ z => ⟨ψ (valS z),perm ψ z⟩
    have inj : Function.Injective f := by
      intro u v e
      exact IntermediateField.adjoin_algHom_ext ℚ fun z hz =>
        congrArg Subtype.val (congrFun e ⟨z,hz⟩)
    have le := Fintype.card_le_of_injective f inj
    rw [AlgHom.card,Fintype.card_fun,Fintype.card_coe] at le
    apply le.trans
    exact (Nat.pow_le_pow_left bs _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) bs)
  refine ⟨K,inferInstance,inferInstance,φ,hd,discr_bound hd ?_,?_⟩
  · intro u v ne
    obtain ⟨z,hz⟩ : ∃ z : S, u (valS z) ≠ v (valS z) := by
      by_contra! h
      exact ne (IntermediateField.adjoin_algHom_ext ℚ fun z hz => h ⟨z,hz⟩)
    obtain ⟨c,hn,_,hi,hb⟩ := scaling φ (mem z)
    refine ⟨_,hi,fun τ => hb τ.toRingHom,?_⟩
    rw [map_mul,map_mul,map_intCast,map_intCast]
    exact fun e => hz (mul_left_cancel₀ (by exact_mod_cast hn : (c:ℂ) ≠ 0) e)
  · intro z hz
    have hs : z ∈ (S : Set Q) := by rwa [hS]
    exact ⟨valS ⟨z,hs⟩,rfl,small_height hd φ (mem ⟨z,hs⟩)⟩

private def limit (M : ℕ) :=
  rank M + disc (rank M) (rootBound M) + liftCost M + ball (rank M) M

private theorem comp_limit : Computable limit := by
  have pow : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).to_comp
  have add := Primrec.nat_add.to_comp
  have mul := Primrec.nat_mul.to_comp
  have inc := add.comp (Computable.id (α := ℕ)) (.const 1)
  have s : Computable size :=
    add.comp (mul.comp (pow.comp (add.comp inc .id) inc) .id) (.const 1)
  have r : Computable rank := pow.comp s s
  have b : Computable rootBound := mul.comp .id inc
  have t := mul.comp r (mul.comp r b)
  have g := pow.comp (pow.comp (pow.comp (add.comp (add.comp t t) (.const 1)) (.const 2)) r) r
  have a := pow.comp (.const 3) (add.comp (add.comp r .id) .id)
  have e := mul.comp (mul.comp (.const 2) a) a
  exact add.comp (add.comp (add.comp r g) (add.comp (mul.comp r b) (mul.comp r .id)))
    (pow.comp (add.comp (add.comp e (.const 1)) e) (.const 2))

private theorem mono_rank : Monotone rank := by
  intro a b h
  have hs : size a ≤ size b := by
    unfold size polyCount
    gcongr <;> omega
  exact (Nat.pow_le_pow_left hs _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hs)

theorem data :
  ∃ D : ℕ → ℕ, Computable D ∧ ∀ M N : ℕ, N ≤ M →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →ₐ[ℚ] Q),
      finrank ℚ K ≤ D M ∧ Real.log |(discr K : ℝ)| ≤ D M ∧
      (∀ z ∈ box N, ∃ y, φ y = z ∧ logHeight₁ y ≤ D M) ∧
      ∀ L : ℕ, ∃ Z : Finset K, Z.card ≤ D (M+L) ∧ ∀ x, logHeight₁ x ≤ L → x ∈ Z := by
  refine ⟨limit,comp_limit,fun M N h => ?_⟩
  obtain ⟨K,_,_,φ,hr,hd,hl⟩ := number_field M
  refine ⟨K,inferInstance,inferInstance,φ,hr.trans (by unfold limit; omega),
    hd.trans (by exact_mod_cast (show disc (rank M) (rootBound M) ≤ limit M by unfold limit; omega)),
    ?_,?_⟩
  · rintro z ⟨q,hq,hc,hz⟩
    obtain ⟨y,hy,ly⟩ := hl z ⟨q,hq.trans h,fun i => (hc i).trans h,hz⟩
    exact ⟨y,hy,ly.trans (by exact_mod_cast (show liftCost M ≤ limit M by unfold limit; omega))⟩
  intro L
  obtain ⟨F,hF,m⟩ := packing K (hr.trans (mono_rank (Nat.le_add_right M L))) (M+L)
  exact ⟨F,hF.trans (by unfold limit; omega),fun x hx => m x (hx.trans
    (by exact_mod_cast (show L ≤ M+L by omega)))⟩

end Arithmetic

theorem OMA.solution : OMA.R_mo_81906_R1.H4 := by
  intro gap
  have schmidt : EffectiveSchmidt := liftGap gap
  exact ⟨ZeroSearch.decision (UnitEstimates.ratios_of_height schmidt)
    (Short.refute (Short.bound_of_arc (UnitEstimates.arcs schmidt Arithmetic.data))
      AlgebraCert.counter),
    ZeroSearch.test,ZeroSearch.testPrim,fun _ _ _ p _ h => ZeroSearch.search_spec p h⟩
