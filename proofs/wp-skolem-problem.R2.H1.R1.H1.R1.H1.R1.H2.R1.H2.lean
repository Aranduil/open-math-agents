import OMAReductions.R_wp_skolem_problem_R2_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
基于 Luke Sernau 整理的 abc-lean，按 Mathlib 4.33.1 调整。
https://github.com/lsernau/abc-lean/tree/main/src
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0.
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

section
abbrev ValuationSubring.IsOver {K : Type*} [Field K] (O : ValuationSubring K) (k : Type*)
    [CommSemiring k] [Algebra k K] : Prop :=
  ∀ a : k, algebraMap k K a ∈ O
namespace FunctionField
variable {k K : Type*} [Field k] [Field K] [Algebra k K] {n m : ℕ}
end FunctionField
end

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

section
open Filter Topology
namespace ValuationSubring
variable {K ι : Type*} [Field K] {O : ValuationSubring K}
theorem valuation_le_iff_div_mem (O : ValuationSubring K) {a b : K} (hb : b ≠ 0) :
    O.valuation a ≤ O.valuation b ↔ a / b ∈ O := by
  rw [← valuation_le_one_iff, map_div₀, div_le_one₀ (O.valuation.pos_iff.mpr hb)]
end ValuationSubring
end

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

section
open IntermediateField Module
namespace Curve
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
instance [CharZero k] (n : ℕ) : NeZero (n.factorial : k) := ⟨mod_cast n.factorial_ne_zero⟩
end Curve
end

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
open Filter IntermediateField
theorem OnePoint.eventually_map_pow_factorial_eq_self {p : ℕ} [Fact p.Prime] (s : OnePoint (AlgebraicClosure (ZMod p))) :
    ∀ᶠ n : ℕ in atTop, s.map (· ^ p ^ n.factorial) = s := by
  obtain _ | s := s
  · exact .of_forall fun _ => rfl
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ZMod p) s)
  have : Finite (ZMod p)⟮s⟯ := Module.finite_of_finite (ZMod p)
  obtain ⟨f, pos, periodic⟩ :=
    (frobenius (ZMod p)⟮s⟯ p).injective.mem_periodicPts (AdjoinSimple.gen (ZMod p) s)
  filter_upwards [eventually_ge_atTop f] with n le
  have fixed := (periodic.trans_dvd (Nat.dvd_factorial pos le)).eq
  rw [iterate_frobenius] at fixed
  exact congr(OnePoint.some $(fixed).1)
end

section
open Finset Matrix
theorem IsPrecomplete.exists_limit_of_succ_sub_mem_pow {A : Type*} [CommRing A] {I : Ideal A}
    [IsPrecomplete I A] {z : ℕ → A} (hz : ∀ n : ℕ, z (n + 1) - z n ∈ I ^ (n + 1)) :
    ∃ l, ∀ n : ℕ, l - z n ∈ I ^ (n + 1) := by
  have smodEq_iff {x y : A} {n : ℕ} : x ≡ y [SMOD I ^ n • (⊤ : Ideal A)] ↔ y - x ∈ I ^ n := by
    rw [SModEq.comm, SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  obtain ⟨l, limit⟩ := IsPrecomplete.prec' z <| (AdicCompletion.isAdicCauchy_iff I A z).2
    fun n ↦ smodEq_iff.2 (Ideal.pow_le_pow_right n.le_succ (hz n))
  simp only [smodEq_iff] at limit
  exact ⟨l, fun n ↦ by simpa using add_mem (limit (n + 1)) (hz n)⟩
theorem IsAdicComplete.exists_isFixedPt_ideal {R ι : Type*} [CommRing R] {I : Ideal R}
    [IsAdicComplete I R] {T : (ι → I) → ι → I}
    (contracts : ∀ x x' (m : ℕ), (∀ i, (x' i - x i).1 ∈ I ^ m) →
      ∀ i, (T x' i - T x i).1 ∈ I ^ (m + 1)) : ∃ x, T x = x := by
  let x (m : ℕ) : ι → I := m.rec 0 fun _ ↦ T
  have cauchy (m : ℕ) : ∀ i, (x (m + 1) i - x m i).1 ∈ I ^ (m + 1) :=
    m.rec (by simp [x]) fun _ ↦ contracts _ _ _
  choose l limit using fun i ↦
    IsPrecomplete.exists_limit_of_succ_sub_mem_pow (z := fun m : ℕ ↦ (x m i).1) (cauchy · i)
  lift l to ι → I using fun i ↦ by simpa [x] using limit i 0
  have close (m : ℕ) (i) : (T l i - l i).1 ∈ I ^ (m + 2) := by
    simpa [x] using sub_mem (contracts (x m) l _ (limit · m) i) (limit i (m + 1))
  exact ⟨l, Subtype.val_injective.comp_left <| IsHausdorff.StrictMono.funext' I
    (strictMono_id.add_const 2) fun m i ↦ Ideal.Quotient.eq.2 (close m i)⟩
theorem IsAdicComplete.exists_isFixedPt {R ι : Type*} [CommRing R] (I : Ideal R)
    [IsAdicComplete I R] {T : (ι → R) → ι → R} (contracts : ∀ x x' (m : ℕ),
      (∀ i, x' i - x i ∈ I ^ m) → ∀ i, T x' i - T x i ∈ I ^ (m + 1)) : ∃ x, T x = x := by
  let S (x : ι → I) (i) : I :=
    ⟨T (T 0 + (↑) ∘ x) i - T 0 i, by simpa using contracts _ _ 0 (by simp) i⟩
  obtain ⟨x, fixed⟩ : ∃ x, S x = x := exists_isFixedPt_ideal fun _ _ m near i ↦ by
    simpa [S] using contracts _ _ m (by simpa using near) i
  exact ⟨T 0 + (↑) ∘ x, funext fun i ↦ eq_add_of_sub_eq' congr(($fixed i).1)⟩
variable {R S : Type} [CommRing R] [CommRing S] {I : Ideal R} {n : ℕ}
  {M N : Matrix (Fin n) (Fin n) R}
namespace Matrix
end Matrix
end

section
namespace Polynomial
variable {A k : Type*} [CommRing A] [Field k] {f : A[X]}
theorem exists_isRoot_add (I : Ideal A) [IsAdicComplete I A] {a c d : A} (small : c ∈ I)
    (dvd : f.derivative.eval a ∣ d) (value : f.eval a = d ^ 2 * c) : ∃ ε ∈ I, f.IsRoot (a + ε) := by
  set b := f.derivative.eval a
  obtain ⟨e, rfl⟩ := dvd
  obtain ⟨h, taylor⟩ : ∃ h : A[X], ∀ s,
      f.eval (a + b * c * s) = b ^ 2 * c * (e ^ 2 + s + c * h.eval s) := by
    obtain ⟨z, taylor⟩ := (f.map C).binomExpansion (C a) (C (b * c) * X)
    refine ⟨z * X ^ 2, fun s ↦ ?_⟩
    let y := b * c * s
    calc f.eval (a + y) = f.eval a + b * y + z.eval s * y ^ 2 := by
          simpa [eval_map, ← comp.eq_1] using congr(eval s $taylor)
      _ = _ := by simp [value, y]; ring
  let T (s : Unit → A) (i : Unit) := -e ^ 2 - c * h.eval (s i)
  have contracts (s s') (m : ℕ) (close : ∀ i, s' i - s i ∈ I ^ m) (i) :
      T s' i - T s i ∈ I ^ (m + 1) := by
    simpa [T, mul_sub, pow_succ'] using neg_mem <|
      Ideal.mul_mem_mul small (Ideal.mem_of_dvd _ (sub_dvd_eval_sub _ _ h) (close i))
  obtain ⟨s, fixed⟩ := IsAdicComplete.exists_isFixedPt I contracts
  exact ⟨_, I.mul_mem_right _ (I.mul_mem_left b small),
    (taylor (s ())).trans (by linear_combination -b ^ 2 * c * congr($fixed ()))⟩
theorem exists_isRoot_lift {π : A →+* k} [IsAdicComplete (RingHom.ker π) A]
    (surjective : Function.Surjective π) {b : k} (root : (f.map π).IsRoot b)
    (simple : (f.map π).derivative.eval b ≠ 0) : ∃ α, f.IsRoot α ∧ π α = b := by
  have : IsLocalHom π := by
    refine ⟨fun x hx ↦ ?_⟩
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hx
    obtain ⟨y, rfl⟩ := surjective y
    rw [← map_one π, ← sub_eq_zero, ← map_mul, ← map_sub, ← RingHom.mem_ker] at hy
    exact isUnit_of_mul_isUnit_left <| Ideal.isUnit_of_sub_one_mem_jacobson_bot _ <|
      IsAdicComplete.le_jacobson_bot (RingHom.ker π) hy
  obtain ⟨a, rfl⟩ := surjective b
  obtain ⟨ε, small, zero⟩ := f.exists_isRoot_add (RingHom.ker π) (a := a) (d := 1)
    (by simpa using root) (IsUnit.of_map π _ (by simpa using simple)).dvd (by simp)
  exact ⟨_, zero, by simpa using small⟩
theorem exists_padic_root {p : ℕ} [Fact p.Prime] {f : ℤ[X]} {r : ℤ} (dvd : ↑p ∣ f.eval r)
    (simple : ¬ ↑p ∣ f.derivative.eval r) : ∃ z : ℚ_[p], aeval z f = 0 := by
  have lt_iff (g : ℤ[X]) : ‖aeval (r : ℤ_[p]) g‖ < 1 ↔ ↑p ∣ g.eval r := by
    rw [← PadicInt.norm_int_lt_one_iff_dvd, ← eval_map_algebraMap, eval_intCast_map, eq_intCast,
      Int.cast_id]
  obtain ⟨z, root, -⟩ := hensels_lemma (F := f) (a := (r : ℤ_[p])) <| by
    rwa [(PadicInt.norm_le_one _).eq_of_not_lt ((lt_iff _).not.2 simple), one_pow, lt_iff]
  exact ⟨algebraMap ℤ_[p] _ z, by rw [aeval_algebraMap_apply, root, map_zero]⟩
end Polynomial
end

section
open Real
open scoped NNReal
namespace Valuation
variable (K : Type*) {S : Type*} [CommRing K] [CommRing S] [Algebra K S] (v : Valuation S ℝ≥0)
  [v.IsTrivialOn K]
noncomputable def ball (c : ℝ) : Submodule K S where
  __ := v.leAddSubgroup ⟨exp c, exp_nonneg c⟩
  smul_mem' a y hy := by
    change v (a • y) ≤ exp c
    rw [Algebra.smul_def, map_mul, NNReal.coe_mul]
    exact (mul_le_of_le_one_left (v y).2 (IsTrivialOn.valuation_algebraMap_le_one v a)).trans hy
variable {K v} {c c' : ℝ} {a y : S}
theorem mem_ball : y ∈ v.ball K c ↔ v y ≤ exp c := Iff.rfl
theorem ball_mono : Monotone (v.ball K) := fun _ _ le _ hy ↦ hy.trans (exp_le_exp.2 le)
instance : SetLike.GradedMonoid (v.ball K) where
  one_mem := by simp [mem_ball]
  mul_mem c c' x y hx hy := by
    rw [mem_ball, map_mul, NNReal.coe_mul, exp_add]
    exact mul_le_mul hx hy (v y).2 (exp_nonneg c)
theorem mul_mem_ball (ha : a ∈ v.ball K c) (hy : y ∈ v.ball K c') : a * y ∈ v.ball K (c + c') :=
  SetLike.mul_mem_graded ha hy
theorem pow_mem_ball (hy : y ∈ v.ball K c) (m : ℕ) : y ^ m ∈ v.ball K (m * c) :=
  nsmul_eq_mul m c ▸ SetLike.pow_mem_graded m hy
theorem mem_ball_log (y : S) : y ∈ v.ball K (log (v y)) := le_exp_log _
theorem log_le_of_mem_ball (ha : v a ≠ 0) (mem : a ∈ v.ball K c) : log (v a) ≤ c :=
  (log_le_iff_le_exp (by positivity)).2 mem
theorem mul_mem_ball_iff : a * y ∈ v.ball K c ↔ (v a ≠ 0 → y ∈ v.ball K (c - log (v a))) := by
  obtain zero | ne := eq_or_ne (v a) 0
  · simp [mem_ball, zero, exp_nonneg]
  · rw [imp_iff_right ne, mem_ball, mem_ball, exp_sub, exp_log (by positivity),
      le_div_iff₀' (by positivity), ← NNReal.coe_mul, ← map_mul]
theorem pow_mem_ball_iff {m : ℕ} (hm : m ≠ 0) : y ^ m ∈ v.ball K (m * c) ↔ y ∈ v.ball K c := by
  rw [mem_ball, mem_ball, map_pow, NNReal.coe_pow, exp_nat_mul,
    pow_le_pow_iff_left₀ (NNReal.coe_nonneg _) (exp_nonneg c) hm]
theorem nonneg_of_mem_ball (ha : 1 ≤ v a) (mem : a ∈ v.ball K c) : 0 ≤ c :=
  one_le_exp_iff.1 (le_trans (mod_cast ha) mem)
theorem mem_ball_div_of_pow_mul_mem {m : ℕ} (hm : m ≠ 0) (ha : 1 ≤ v a)
    (mem : y ^ m * a ∈ v.ball K c) : y ∈ v.ball K (c / m) := by
  have le : v (y ^ m) ≤ v (y ^ m * a) := by simpa using le_mul_of_one_le_right' ha
  refine (pow_mem_ball_iff hm).1 ?_
  rw [mul_div_cancel₀ _ (mod_cast hm)]
  exact le_trans (mod_cast le) mem
theorem sum_pow_mul_mem_ball {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → S} {m : ℕ}
    (mem : ∀ i, a i ^ m * y ∈ v.ball K c) : (∑ i, a i) ^ m * y ∈ v.ball K c := by
  obtain ⟨i, largest⟩ := Finite.exists_max (v <| a ·)
  simp only [mem_ball, map_mul, map_pow] at mem ⊢
  grw [v.map_sum_le fun j _ ↦ largest j, mem]
open MvPolynomial in
theorem le_one_of_aeval_mem_ball {K : Type*} [Field K] [Algebra K S] [v.IsTrivialOn K]
    {σ : Type*} [Unique σ] {h : MvPolynomial σ K} (ne_zero : h ≠ 0) {u : S} (hu : u ∈ v.ball K c)
    (small : aeval (fun _ ↦ u) h ∈ v.ball K (-c)) : v u ≤ 1 := by
  by_contra! pole
  let P := uniqueAlgEquiv K σ h
  have value : v (P.aeval u) = v u ^ P.natDegree :=
    Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X u pole
      (EmbeddingLike.map_ne_zero_iff.2 ne_zero)
  rw [Polynomial.aeval_def, eval₂_const_uniqueAlgEquiv, ← aeval_def] at value
  have product : aeval (fun _ ↦ u) h * u ∈ v.ball K (-c + c) := mul_mem_ball small hu
  rw [mem_ball, map_mul, value, ← pow_succ, neg_add_cancel, exp_zero] at product
  exact (one_lt_pow₀ pole P.natDegree.succ_ne_zero).not_ge product
end Valuation
end

section
open Finset MvPolynomial
noncomputable section
abbrev WittJet.valueAt {ι : Type*} {p : ℕ} [Fact p.Prime] {K S : Type*} [CommRing K] [CommRing S]
    [Algebra K S] (z : ι → WittVector p S) : MvPolynomial ι (WittVector p K) → WittVector p S :=
  eval₂ (WittVector.map (algebraMap K S)) z
namespace WittVector
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
variable (p) in
def coeffSubring (n : ℕ) (R : Subring A) : Subring (WittVector p A) :=
  ((truncate n).comp (map R.subtype)).range.comap (truncate n)
theorem mem_coeffSubring {n : ℕ} {R : Subring A} {x : WittVector p A} :
    x ∈ coeffSubring p n R ↔ ∀ j < n, x.coeff j ∈ R := by
  suffices (∃ y : WittVector p R, ∀ j < n, y.coeff j = x.coeff j) ↔ ∀ j < n, x.coeff j ∈ R by
    simpa [coeffSubring, TruncatedWittVector.ext_iff, Fin.forall_iff]
  refine ⟨fun ⟨y, hy⟩ j hj => hy j hj ▸ (y.coeff j).2, fun h => ?_⟩
  exact ⟨mk p fun j => if hj : j < n then ⟨_, h j hj⟩ else 0, fun j hj => by simp [hj]⟩
theorem coeff_teichmuller_mul (s : A) (x : WittVector p A) (j : ℕ) :
    (teichmuller p s * x).coeff j = s ^ p ^ j * x.coeff j := by
  have first : IsPoly p fun _ _ a ↦ teichmuller p (a.coeff 0) :=
    ⟨fun (i : ℕ) ↦ if i = 0 then X 0 else 0, fun _ _ a ↦ funext fun (i : ℕ) ↦ by
      cases i <;> simp [teichmuller_coeff_pos]⟩
  have left : IsPoly₂ p fun _ _ a x ↦ teichmuller p (a.coeff 0) * x := mulIsPoly₂.comp
  have right : IsPoly₂ p fun _ _ a x ↦ mk p fun (i : ℕ) ↦ a.coeff 0 ^ p ^ i * x.coeff i :=
    ⟨fun (i : ℕ) ↦ X (0, 0) ^ p ^ i * X (1, i), by simp [peval]⟩
  suffices teichmuller p s * x = mk p fun (i : ℕ) ↦ s ^ p ^ i * x.coeff i from congr(coeff $this j)
  refine left.ext right (fun R _ a x n ↦ ?_) A (teichmuller p s) x
  rw [map_mul, ghostComponent_teichmuller]
  simp only [ghostComponent_apply, aeval_wittPolynomial, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [coeff_mk, mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' (mem_range_succ_iff.mp hi)]
  ring
variable [CharP A p]
theorem ker_constantCoeff_pow_le (n : ℕ) :
    RingHom.ker constantCoeff ^ n ≤ RingHom.ker (truncate (p := p) (R := A) n) := by
  induction n with
  | zero => exact fun _ _ ↦ (mem_ker_truncate ..).2 (by simp)
  | succ n ih =>
    refine Ideal.mul_le.2 fun x hx y hy ↦ (mem_ker_truncate ..).2 fun _ ↦ ?_
    have x_zero : ∀ i < n, x.coeff i = 0 := (mem_ker_truncate ..).1 (ih hx)
    have y_zero : ∀ i < 1, y.coeff i = 0 := by simpa using hy
    rw [eq_iterate_verschiebung x_zero, eq_iterate_verschiebung y_zero, iterate_verschiebung_mul]
    exact iterate_verschiebung_coeff_eq_zero _
theorem ghostComponent_eq_pow (m : ℕ) (x : WittVector p A) :
    ghostComponent m x = x.coeff 0 ^ p ^ m := by
  simp [ghostComponent_apply, aeval_wittPolynomial, sum_range_succ']
theorem natCast_dvd_iff_coeff_zero_eq_zero [PerfectRing A p] {x : WittVector p A} :
    (p : WittVector p A) ∣ x ↔ x.coeff 0 = 0 := by
  rw [← Ideal.mem_span_singleton, mem_span_p_iff_coeff_zero_eq_zero]
theorem natCast_dvd_sub_iff [PerfectRing A p] {x y : WittVector p A} :
    (p : WittVector p A) ∣ x - y ↔ x.coeff 0 = y.coeff 0 := by
  rw [natCast_dvd_iff_coeff_zero_eq_zero, ← constantCoeff_apply, map_sub, sub_eq_zero]
  rfl
instance [PerfectRing A p] :
    IsAdicComplete (RingHom.ker (constantCoeff (p := p) (R := A))) (WittVector p A) := by
  rw [ker_constantCoeff]
  infer_instance
variable (p A) in
def ofPadicInt : ℤ_[p] →+* WittVector p A :=
  (map (ZMod.castHom dvd_rfl A)).comp (equiv p).symm.toRingHom
end WittVector
end
end

section
open MvPolynomial
namespace WittVector
variable {p : ℕ} [Fact p.Prime] {K A M : Type*} [CommRing K] [CommRing A] [Algebra K A]
  [AddCommMonoid M]
def IsIsobaricBelow (𝒜 : M → Submodule K A) (n : ℕ) (c : M) (x : WittVector p A) : Prop :=
  ∀ j < n, x.coeff j ∈ 𝒜 (p ^ j • c)
variable {n : ℕ} {𝒜 : M → Submodule K A} {c c' : M} {x y : WittVector p A}
theorem IsIsobaricBelow.zero : IsIsobaricBelow 𝒜 n c (0 : WittVector p A) := fun j _ => by simp
theorem IsIsobaricBelow.of_truncate_eq (hx : IsIsobaricBelow 𝒜 n c x)
    (eq : truncate n y = truncate n x) : IsIsobaricBelow 𝒜 n c y := fun j hj ↦ by
  simpa only [← coeff_truncate _ ⟨j, hj⟩, eq] using hx j hj
theorem IsIsobaricBelow.teichmuller {a : A} (ha : a ∈ 𝒜 c) :
    IsIsobaricBelow 𝒜 n c (teichmuller p a) := by
  rintro (_ | j) _
  · simpa using ha
  · simp [teichmuller_coeff_pos]
omit [Fact p.Prime] in
theorem IsIsobaricBelow.coeff_zero_mem (hn : 0 < n) (hx : IsIsobaricBelow 𝒜 n c x) :
    x.coeff 0 ∈ 𝒜 c := by
  simpa using hx 0 hn
omit [Fact p.Prime] in
theorem IsIsobaricBelow.mono [PartialOrder M] [IsOrderedAddMonoid M] (mono : Monotone 𝒜)
    (hx : IsIsobaricBelow 𝒜 n c x) (hc : c ≤ c') : IsIsobaricBelow 𝒜 n c' x :=
  fun j hj => mono (nsmul_le_nsmul_right hc _) (hx j hj)
variable [SetLike.GradedMonoid 𝒜]
theorem isIsobaricBelow_iff_mem_reesRing :
    IsIsobaricBelow 𝒜 n c x ↔
      teichmuller p (.single c 1) * map AddMonoidAlgebra.singleZeroRingHom x ∈
        coeffSubring p n (SetLike.reesRing 𝒜).toSubring := by
  simp [IsIsobaricBelow, mem_coeffSubring, coeff_teichmuller_mul, SetLike.single_mem_reesRing]
theorem IsIsobaricBelow.ghostComponent_mem [CharP A p] (hn : 0 < n) (hx : IsIsobaricBelow 𝒜 n c x)
    (m : ℕ) : ghostComponent m x ∈ 𝒜 (p ^ m • c) :=
  ghostComponent_eq_pow m x ▸ SetLike.pow_mem_graded (p ^ m) (hx.coeff_zero_mem hn)
variable (p n 𝒜) in
noncomputable def isobaricBelow (c : M) : AddSubgroup (WittVector p A) :=
  .ofSub {x | IsIsobaricBelow 𝒜 n c x} ⟨0, .zero⟩ fun x hx y hy => by
    rw [Set.mem_ofPred_eq, isIsobaricBelow_iff_mem_reesRing] at hx hy ⊢
    simpa only [← sub_eq_add_neg, map_sub, mul_sub] using sub_mem hx hy
namespace IsIsobaricBelow
theorem add (hx : IsIsobaricBelow 𝒜 n c x) (hy : IsIsobaricBelow 𝒜 n c y) :
    IsIsobaricBelow 𝒜 n c (x + y) :=
  (isobaricBelow p n 𝒜 c).add_mem hx hy
theorem sub (hx : IsIsobaricBelow 𝒜 n c x) (hy : IsIsobaricBelow 𝒜 n c y) :
    IsIsobaricBelow 𝒜 n c (x - y) :=
  (isobaricBelow p n 𝒜 c).sub_mem hx hy
theorem sum {α : Type*} {s : Finset α} {f : α → WittVector p A}
    (hf : ∀ a ∈ s, IsIsobaricBelow 𝒜 n c (f a)) : IsIsobaricBelow 𝒜 n c (∑ a ∈ s, f a) :=
  (isobaricBelow p n 𝒜 c).sum_mem hf
theorem const (a : WittVector p K) : IsIsobaricBelow 𝒜 n 0 (map (algebraMap K A) a) :=
  fun j _ => by simpa using SetLike.algebraMap_mem_graded 𝒜 (a.coeff j)
theorem one : IsIsobaricBelow 𝒜 n 0 (1 : WittVector p A) := by
  simpa using const (𝒜 := 𝒜) (1 : WittVector p K)
theorem mul (hx : IsIsobaricBelow 𝒜 n c x) (hy : IsIsobaricBelow 𝒜 n c' y) :
    IsIsobaricBelow 𝒜 n (c + c') (x * y) := by
  rw [isIsobaricBelow_iff_mem_reesRing] at hx hy ⊢
  rw [← mul_one (1 : A), ← AddMonoidAlgebra.single_mul_single, map_mul, map_mul, mul_mul_mul_comm]
  exact mul_mem hx hy
instance _root_.WittVector.gradedMonoid_isobaricBelow :
    SetLike.GradedMonoid (isobaricBelow p n 𝒜) where
  one_mem := one
  mul_mem _ _ _ _ := mul
theorem pow (hx : IsIsobaricBelow 𝒜 n c x) (e : ℕ) : IsIsobaricBelow 𝒜 n (e • c) (x ^ e) :=
  SetLike.pow_mem_graded (A := isobaricBelow p n 𝒜) e hx
theorem teichmuller_pow_mul [CharP A p] {m e : ℕ} {u : WittVector p A} (hn : n ≤ m + 1)
    (hu : IsIsobaricBelow 𝒜 n c u) (hx : IsIsobaricBelow 𝒜 n c' (u ^ e * x)) :
    IsIsobaricBelow 𝒜 n (m • c + c') (WittVector.teichmuller p (u.coeff 0 ^ (e + m)) * x) := by
  let y := WittVector.teichmuller p (u.coeff 0) - u
  have hy : IsIsobaricBelow 𝒜 n c y :=
    .sub (fun j hj ↦ teichmuller (hu.coeff_zero_mem hj.pos) j hj) hu
  have term {i k} (sum_eq : i + k = e + m) :
      IsIsobaricBelow 𝒜 n (m • c + c') (y ^ i * (u ^ k * x)) := by
    obtain lt | ⟨l, rfl⟩ := (lt_or_ge m i).imp_right exists_add_of_le
    ·
      have y_mem : y ∈ RingHom.ker constantCoeff := (RingHom.sub_mem_ker_iff _).2 rfl
      have power_eq : truncate n y ^ n = 0 := by
        simpa using ker_constantCoeff_pow_le n (Ideal.pow_mem_pow y_mem n)
      exact zero.of_truncate_eq (by simp [pow_eq_zero_of_le (hn.trans lt) power_eq])
    ·
      obtain rfl : k = l + e := by omega
      simpa only [pow_add, add_nsmul, mul_assoc] using ((hy.pow i).mul (hu.pow l)).mul hx
  rw [map_pow, ← sub_add_cancel (WittVector.teichmuller p _) u, (Commute.all y u).add_pow',
    Finset.sum_mul]
  refine sum fun ⟨i, k⟩ mem ↦ ?_
  rw [smul_mul_assoc, mul_assoc]
  exact (isobaricBelow p n 𝒜 _).nsmul_mem (term (by simpa using mem)) _
end IsIsobaricBelow
theorem _root_.WittJet.isIsobaricBelow_eval₂ [PartialOrder M] [IsOrderedAddMonoid M]
    (mono : Monotone 𝒜) {ι : Type*} {ω : ι → M} {z : ι → WittVector p A}
    (hz : ∀ i, IsIsobaricBelow 𝒜 n (ω i) (z i)) {f} (hf : f ∈ weightLE (WittVector p K) ω c) :
    IsIsobaricBelow 𝒜 n c (WittJet.valueAt z f) :=
  eval₂_mem_of_mem_weightLE (isobaricBelow p n 𝒜)
    (fun _ _ le _ => (IsIsobaricBelow.mono mono · le)) IsIsobaricBelow.const hz hf
end WittVector
end

section
open MvPolynomial WittVector
noncomputable section
namespace WittJet
variable {ι κ : Type*}
abbrev WittIndex (ι : Type*) (n : ℕ) : Type _ := Σ _ : ι, Fin n
abbrev JetRing (K : Type*) [CommSemiring K] (ι : Type*) (n : ℕ) : Type _ :=
  MvPolynomial (WittIndex ι n) K
def coordWeight {M : Type*} [AddCommMonoid M] (p : ℕ) (n : ℕ) (ω : ι → M) :
    WittIndex ι n → M :=
  fun v => p ^ (v.2 : ℕ) • ω v.1
abbrev totalWeightLE (p : ℕ) (K : Type*) [CommSemiring K] (n : ℕ) (d : ℕ) :
    Submodule K (JetRing K ι n) :=
  weightLE K (coordWeight p n (1 : ι → ℕ)) d
section Weight
variable {p : ℕ} {n : ℕ} {K M M' : Type*} [CommSemiring K] [AddCommMonoid M]
  [AddCommMonoid M'] {P : JetRing K ι n}
theorem weight_coordWeight_map (φ : M →+ M') (ω : ι → M) (α : WittIndex ι n →₀ ℕ) :
    Finsupp.weight (coordWeight p n fun i => φ (ω i)) α =
      φ (Finsupp.weight (coordWeight p n ω) α) := by
  simp only [Finsupp.weight_apply, map_finsuppSum, coordWeight, map_nsmul]
theorem coordWeight_prod (ω : ι → M) (ω' : ι → M') (α : WittIndex ι n →₀ ℕ) :
    Finsupp.weight (coordWeight p n fun i => (ω i, ω' i)) α =
      (Finsupp.weight (coordWeight p n ω) α, Finsupp.weight (coordWeight p n ω') α) :=
  Prod.ext (weight_coordWeight_map (.fst M M') _ α).symm
    (weight_coordWeight_map (.snd M M') _ α).symm
theorem weight_coordWeight_add (ω ω' : ι → M) (α : WittIndex ι n →₀ ℕ) :
    Finsupp.weight (coordWeight p n fun i => ω i + ω' i) α =
      Finsupp.weight (coordWeight p n ω) α + Finsupp.weight (coordWeight p n ω') α := by
  simp [Finsupp.weight_apply, coordWeight]
variable (p) in
abbrev monomialWeight : (WittIndex ι n →₀ ℕ) →+ ℕ := Finsupp.weight (coordWeight p n (1 : ι → ℕ))
theorem weight_coordWeight_const (c : M) (α : WittIndex ι n →₀ ℕ) :
    Finsupp.weight (coordWeight p n fun _ => c) α = monomialWeight p α • c := by
  simpa using weight_coordWeight_map (p := p) (multiplesHom M c) 1 α
theorem mem_weightLE_const_of_mem_totalWeightLE [PartialOrder M] [IsOrderedAddMonoid M] {k : ℕ}
    {c : M} (hc : 0 ≤ c) (hP : P ∈ totalWeightLE p K n k) :
    P ∈ weightLE K (coordWeight p n fun _ => c) (k • c) :=
  weightLE_le_weightLE_nsmul hc (by simp [coordWeight]) hP
theorem coordWeight_one_ne_zero [NeZero p] (v : WittIndex ι n) :
    coordWeight p n (1 : ι → ℕ) v ≠ 0 := by
  simp [coordWeight, NeZero.ne p]
theorem totalDegree_le_of_mem_totalWeightLE [NeZero p] {d : ℕ} (hP : P ∈ totalWeightLE p K n d) :
    P.totalDegree ≤ d := by
  simpa using mem_weightLE_one_iff_totalDegree_le.1 <| weightLE_le_weightLE_nsmul zero_le_one
    (by simp [Nat.one_le_iff_ne_zero, coordWeight_one_ne_zero]) hP
theorem monomialWeight_pos [NeZero p] {I : WittIndex ι n →₀ ℕ} (hI : I ≠ 0) :
    0 < monomialWeight p I :=
  have ⟨v, hv⟩ := Finsupp.ne_iff.1 hI
  (Nat.pos_of_ne_zero hv).trans_le (Finsupp.le_weight _ (coordWeight_one_ne_zero v) I)
variable (p) in
def multidegree (I : WittIndex ι n →₀ ℕ) : ι →₀ ℕ :=
  Finsupp.weight (coordWeight p n fun l => Finsupp.single l 1) I
theorem weight_multidegree (ω : ι → M) (I : WittIndex ι n →₀ ℕ) :
    Finsupp.weight ω (multidegree p I) = Finsupp.weight (coordWeight p n ω) I := by
  simp only [multidegree, ← weight_coordWeight_map, Finsupp.weight_single, one_smul]
variable [Fintype ι]
theorem multidegree_apply (I : WittIndex ι n →₀ ℕ) (l : ι) :
    multidegree p I l = ∑ j : Fin n, p ^ (j : ℕ) * I ⟨l, j⟩ := by
  classical
  simp [multidegree, Finsupp.weight_eq_sum, Fintype.sum_sigma, coordWeight, Finsupp.single_apply,
    mul_comm]
theorem weight_eq_sum_multidegree_smul (ω : ι → M) (I : WittIndex ι n →₀ ℕ) :
    Finsupp.weight (coordWeight p n ω) I = ∑ l, multidegree p I l • ω l := by
  rw [← weight_multidegree, Finsupp.weight_eq_sum]
variable {e : ℕ} (hP : ∀ α ∈ P.support, ∀ l, multidegree p α l ≤ e)
include hP
theorem mem_weightLE_smul_sum_of_multidegree_le [PartialOrder M] [IsOrderedAddMonoid M] {ω : ι → M}
    (hω : 0 ≤ ω) : P ∈ weightLE K (coordWeight p n ω) (e • ∑ l, ω l) :=
  mem_weightLE.2 fun α hα ↦ by
    rw [weight_eq_sum_multidegree_smul, Finset.smul_sum]
    exact Finset.sum_le_sum fun l _ ↦ nsmul_le_nsmul_left (hω l) (hP α hα l)
theorem mem_totalWeightLE_of_multidegree_le : P ∈ totalWeightLE p K n (Fintype.card ι * e) := by
  simpa [mul_comm] using mem_weightLE_smul_sum_of_multidegree_le hP (ω := (1 : ι → ℕ)) bot_le
end Weight
variable (p : ℕ) (K : Type*) [CommRing K] (n : ℕ)
def genericWittPoint : ι → WittVector p (JetRing K ι n) := fun l =>
  WittVector.mk p fun j => if h : j < n then X ⟨l, j, h⟩ else 0
variable {p} in
def eval {S : Type*} [CommRing S] [Algebra K S] (z : ι → WittVector p S) :
    JetRing K ι n →ₐ[K] S :=
  aeval fun v => (z v.1).coeff v.2
variable {p K n} {S S' : Type*} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
theorem coeff_genericWittPoint (v : WittIndex ι n) :
    (genericWittPoint p K n v.1).coeff v.2 = X v := by
  simp [genericWittPoint]
@[simp]
theorem eval_X (z : ι → WittVector p S) (v : WittIndex ι n) :
    eval K n z (X v) = (z v.1).coeff v.2 :=
  aeval_X _ v
theorem eval_genericWittPoint (F : JetRing K ι n) :
    eval K n (genericWittPoint p S n) F = map (algebraMap K S) F := by
  simp only [eval, coeff_genericWittPoint, map_eq_eval₂Hom_C_comp]
  rfl
section Isobaric
variable {M : Type*} [AddCommMonoid M] {𝒜 : M → Submodule K S} [SetLike.GradedMonoid 𝒜]
  {ω : ι → M} {z : ι → WittVector p S} {P : JetRing K ι n} {c : M}
theorem isIsobaricBelow_genericWittPoint {ℬ : M → Submodule K (JetRing S ι n)} {l : ι}
    (h : ∀ j : Fin n, X ⟨l, j⟩ ∈ ℬ (p ^ (j : ℕ) • c)) :
    IsIsobaricBelow ℬ n c (genericWittPoint p S n l) :=
  fun j hj ↦ by simpa [genericWittPoint, hj] using h ⟨j, hj⟩
variable [PartialOrder M]
theorem eval_mem_of_isIsobaricBelow (mono : Monotone 𝒜)
    (hz : ∀ l, IsIsobaricBelow 𝒜 n (ω l) (z l))
    (hP : P ∈ weightLE K (coordWeight p n ω) c) :
    eval K n z P ∈ 𝒜 c :=
  aeval_mem_of_mem_weightLE 𝒜 mono (fun v : WittIndex ι n => hz v.1 v.2 v.2.isLt) hP
variable [IsOrderedAddMonoid M]
theorem eval_mem_nsmul_of_mem_totalWeightLE (mono : Monotone 𝒜) (hc : 0 ≤ c)
    (hz : ∀ l, IsIsobaricBelow 𝒜 n c (z l)) {k : ℕ}
    (hP : P ∈ totalWeightLE p K n k) : eval K n z P ∈ 𝒜 (k • c) :=
  eval_mem_of_isIsobaricBelow mono hz (mem_weightLE_const_of_mem_totalWeightLE hc hP)
end Isobaric
variable [Fact p.Prime]
theorem eval_zero (F : JetRing K ι n) :
    eval K n (0 : ι → WittVector p K) F = MvPolynomial.constantCoeff F := by
  simp [eval]
theorem exists_eval_eq (f : JetRing K ι n →ₐ[K] S) : ∃ z : ι → WittVector p S, eval K n z = f :=
  ⟨map f.toRingHom ∘ genericWittPoint p K n, by ext; simp [coeff_genericWittPoint]⟩
theorem eval_injective {K : Type*} [Field K] [Infinite K] :
    Function.Injective fun (P : JetRing K ι n) (ξ : ι → WittVector p K) => eval K n ξ P := by
  refine fun P Q h => MvPolynomial.funext fun a => ?_
  obtain ⟨ξ, hξ⟩ := exists_eval_eq (p := p) (K := K) (aeval a)
  simpa [hξ] using congrFun h ξ
theorem exists_eval_ne_zero {K : Type*} [Field K] [Infinite K] {P : JetRing K ι n} (ne : P ≠ 0) :
    ∃ ξ : ι → WittVector p K, eval K n ξ P ≠ 0 := by
  simpa [_root_.funext_iff] using (eval_injective (p := p)).ne ne
theorem eval_eq_of_truncate_eq {z z' : ι → WittVector p S}
    (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l)) :
    eval K n z = eval K n z' := by
  ext ⟨l, j⟩
  simpa using congrArg (TruncatedWittVector.coeff j) (h l)
theorem apply_eval_of_truncate_eq (f : S →ₐ[K] S') {z : ι → WittVector p S}
    {z' : ι → WittVector p S'}
    (h : ∀ l, truncate n (WittVector.map (f : S →+* S') (z l)) = truncate n (z' l))
    (F : JetRing K ι n) : f (eval K n z F) = eval K n z' F :=
  eval_eq_of_truncate_eq (K := K) h ▸ comp_aeval_apply ..
end WittJet
end
end

section
open MvPolynomial WittVector
noncomputable section
namespace WittJet
variable {ι κ : Type*} {p : ℕ} [Fact p.Prime] {K S T : Type*} [CommRing K] [CommRing S]
  [CommRing T] [Algebra K S]
def pullback (n : ℕ) (Ξ : κ → MvPolynomial ι (WittVector p S)) :
    JetRing K κ n →ₐ[K] JetRing S ι n :=
  eval K n fun c => valueAt (genericWittPoint p S n) (Ξ c)
variable {n : ℕ} {Ξ : κ → MvPolynomial ι (WittVector p S)}
section Eval
variable [Algebra S T] [Algebra K T] [IsScalarTower K S T]
theorem eval_pullback (z : ι → WittVector p T) (P : JetRing K κ n) :
    eval S n z (pullback n Ξ P) = eval K n (fun c => valueAt z (Ξ c)) P := by
  refine apply_eval_of_truncate_eq ((eval S n z).restrictScalars K) (fun c => ?_) P
  simp only [eval₂_comp_left]
  congr 1
  · ext a j
    simp
  · ext l j
    simp [genericWittPoint]
end Eval
section Weight
variable {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M] {ω : ι → M}
  {ω' : κ → M} {c : M} {P : JetRing K κ n}
theorem pullback_mem_weightLE (hΞ : ∀ c, Ξ c ∈ weightLE _ ω (ω' c))
    (hP : P ∈ weightLE K (coordWeight p n ω') c) :
    pullback n Ξ P ∈ weightLE S (coordWeight p n ω) c := by
  let 𝒜 := weightLE S (coordWeight p n ω)
  have mono : Monotone 𝒜 := weightLE_mono
  have value (i) : (valueAt (genericWittPoint p S n) (Ξ i)).IsIsobaricBelow 𝒜 n (ω' i) :=
    isIsobaricBelow_eval₂ mono (fun l ↦ isIsobaricBelow_genericWittPoint fun j ↦
      X_mem_weightLE (w := coordWeight p n ω) ⟨l, j⟩) (hΞ i)
  have const (a : K) : C (algebraMap K S a) ∈ 𝒜 0 := SetLike.algebraMap_mem_graded 𝒜 _
  exact eval₂_mem_of_mem_weightLE 𝒜 mono const (fun v ↦ value v.1 v.2 v.2.isLt) hP
theorem pullback_mem_totalWeightLE {k d : ℕ} (hΞ : ∀ c, (Ξ c).totalDegree ≤ k)
    (hP : P ∈ totalWeightLE p K n d) : pullback n Ξ P ∈ totalWeightLE p S n (d * k) :=
  pullback_mem_weightLE (fun c ↦ mem_weightLE_one_iff_totalDegree_le.2 (hΞ c))
    (mem_weightLE_const_of_mem_totalWeightLE k.zero_le hP)
theorem pullback_mem_weightGE (hΞ : ∀ c, Ξ c ∈ weightGE _ ω (ω' c))
    (hP : P ∈ weightGE K (coordWeight p n ω') c) :
    pullback n Ξ P ∈ weightGE S (coordWeight p n ω) c :=
  pullback_mem_weightLE (M := Mᵒᵈ) hΞ hP
end Weight
end WittJet
end
end

section
open MvPolynomial Finsupp
noncomputable section
namespace WittJet
variable {ι : Type*} (p : ℕ) [Fact p.Prime] (K : Type*) [CommRing K] (n : ℕ)
variable {p K} in
def translate {S : Type*} [CommRing S] [Algebra K S] (y : ι → WittVector p S) :
    JetRing K ι n →ₐ[K] JetRing S ι n :=
  pullback n fun l => C (y l) + X l
variable {n} in
def hasseDeriv (I : WittIndex ι n →₀ ℕ) : Module.End K (JetRing K ι n) :=
  (lcoeff (JetRing K ι n) I).restrictScalars K ∘ₗ
    (translate n (genericWittPoint p K n)).toLinearMap
variable {p K n} {S : Type*} [CommRing S] [Algebra K S] {F G : JetRing K ι n}
  {I J a : WittIndex ι n →₀ ℕ}
theorem hasseDeriv_eq_coeff_taylor (I : WittIndex ι n →₀ ℕ) (F : JetRing K ι n) :
    hasseDeriv p K I F = (translate n (genericWittPoint p K n) F).coeff I := rfl
section Translate
theorem translate_eq_eval (y : ι → WittVector p S) : translate n y =
    eval K n fun l => WittVector.map C (y l) + genericWittPoint p S n l := by
  simp [translate, pullback]
theorem eval_translate {S' : Type*} [CommRing S'] [Algebra K S'] [Algebra S S']
    [IsScalarTower K S S']
    (z : ι → WittVector p S') (y : ι → WittVector p S) (F : JetRing K ι n) :
    eval S n z (translate n y F) =
      eval K n (fun l => WittVector.map (algebraMap S S') (y l) + z l) F := by
  simp [translate, eval_pullback]
theorem eval_translate_eq_eval_add (z y : ι → WittVector p S) (F : JetRing K ι n) :
    eval S n z (translate n y F) = eval K n (y + z) F := by
  simp [eval_translate, WittVector.map_id, Pi.add_def]
@[simp] theorem translate_zero (F : JetRing K ι n) :
    translate n (0 : ι → WittVector p K) F = F := by
  simp [translate_eq_eval, eval_genericWittPoint, map_id]
theorem translate_translate (y y' : ι → WittVector p K) (F : JetRing K ι n) :
    translate n y (translate n y' F) = translate n (y + y') F := by
  simp [translate_eq_eval y, eval_translate, translate_eq_eval (y + y'), add_left_comm, add_assoc]
theorem coeff_translate (y : ι → WittVector p S) (I : WittIndex ι n →₀ ℕ) (F : JetRing K ι n) :
    (translate n y F).coeff I = eval K n y (hasseDeriv p K I F) := by
  have specialize :
      mapAlgHom (eval K n y) (translate n (genericWittPoint p K n) F) = translate n y F := by
    rw [translate_eq_eval, translate_eq_eval]
    refine apply_eval_of_truncate_eq _ (fun l => ?_) F
    simp only [map_add]
    congr 1 <;> ext j <;> simp [genericWittPoint]
  rw [← specialize, mapAlgHom_apply, coeff_map]
  rfl
theorem translate_hasseDeriv (y : ι → WittVector p S) (I : WittIndex ι n →₀ ℕ) (F : JetRing K ι n) :
    translate n y (hasseDeriv p K I F) = hasseDeriv p S I (translate n y F) := by
  conv_lhs => rw [translate_eq_eval, ← coeff_translate, translate_eq_eval]
  conv_rhs => rw [hasseDeriv_eq_coeff_taylor, translate_eq_eval (genericWittPoint p S n),
    eval_translate]
  simp only [map_add, add_assoc]
  rfl
theorem translate_mem_weightLE {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {ω : ι → M} {c : M} (hω : 0 ≤ ω) (y : ι → WittVector p S)
    (hF : F ∈ weightLE K (coordWeight p n ω) c) :
    translate n y F ∈ weightLE S (coordWeight p n ω) c :=
  pullback_mem_weightLE
    (fun l ↦ add_mem (weightLE_mono (hω l) (monomial_mem_weightLE 0 _)) (X_mem_weightLE l)) hF
end Translate
section Rules
@[simp]
theorem hasseDeriv_zero (F : JetRing K ι n) : hasseDeriv p K 0 F = F := by
  rw [hasseDeriv_eq_coeff_taylor, ← constantCoeff_eq, ← eval_zero (p := p)]
  simp [eval_translate, eval_genericWittPoint, map_id, WittVector.map_id]
theorem translate_sub_mem {N : Submodule K (JetRing K ι n)} (y : ι → WittVector p K)
    (mem : ∀ I ≠ 0, hasseDeriv p K I F ∈ N) : translate n y F - F ∈ N := by
  let G := translate n (genericWittPoint p K n) F - C F
  have coeff_mem (I) : G.coeff I ∈ N := by
    obtain rfl | ne := eq_or_ne I 0
    · simp [G, ← hasseDeriv_eq_coeff_taylor]
    · simpa [G, coeff_C_of_ne_zero ne] using! mem I ne
  have taylor := calc translate n y F - F
    _ = eval _ n (WittVector.map C ∘ y) G := by
      simp [G, eval_translate_eq_eval_add, translate_eq_eval y, Pi.add_def, add_comm]
    _ = ∑ I ∈ G.support, (∏ v ∈ I.support, (y v.1).coeff v.2 ^ I v) • G.coeff I := by
      simp [eval, eval_eq, smul_eq_C_mul, mul_comm]
  exact taylor ▸ sum_mem fun I _ ↦ N.smul_mem _ (coeff_mem I)
theorem hasseDeriv_mul_of_forall_eq_zero (F : JetRing K ι n) {H : JetRing K ι n}
    (zero : ∀ J ≤ I, J ≠ 0 → hasseDeriv p K J H = 0) :
    hasseDeriv p K I (F * H) = hasseDeriv p K I F * H := by
  classical
  rw [hasseDeriv_eq_coeff_taylor, map_mul, coeff_mul, Finset.sum_eq_single_of_mem (I, 0) (by simp)]
  · simp only [← hasseDeriv_eq_coeff_taylor, hasseDeriv_zero]
  · rintro ⟨L, J⟩ mem ne
    obtain rfl : L + J = I := by simpa using mem
    exact mul_eq_zero_of_right _ (zero J le_add_self (by rintro rfl; simp at ne))
theorem hasseDeriv_mul_pow_char_pow_of_lt [CharP K p] {m : ℕ} (hI : ∀ v, I v < p ^ m)
    (F H : JetRing K ι n) :
    hasseDeriv p K I (F * H ^ p ^ m) = hasseDeriv p K I F * H ^ p ^ m := by
  refine hasseDeriv_mul_of_forall_eq_zero F fun J le ne ↦ ?_
  obtain ⟨v, hv⟩ := Finsupp.ne_iff.1 ne
  have not_dvd : ¬p ^ m ∣ J v :=
    Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hv) ((le v).trans_lt (hI v))
  rw [hasseDeriv_eq_coeff_taylor, map_pow, ← map_iterateFrobenius_expand, coeff_map,
    coeff_expand_of_not_dvd _ not_dvd, map_zero]
end Rules
section Support
variable {S : Set (WittIndex ι n)}
theorem eval_add_mem_of_mem_supported {T : Type*} [CommRing T] [Algebra K T] {A : Subalgebra K T}
    (hS : IsLowerSet S) (hF : F ∈ supported K S) {x z : ι → WittVector p T}
    (hx : ∀ v ∈ S, (x v.1).coeff v.2 ∈ A) (hz : ∀ v ∈ S, (z v.1).coeff v.2 ∈ A) :
    eval K n (fun l ↦ x l + z l) F ∈ A := by
  refine Algebra.adjoin_le (S := A.comap (eval K n fun l ↦ x l + z l)) ?_ hF
  rintro _ ⟨⟨l, j⟩, hj, rfl⟩
  have mem {x : ι → WittVector p T} (hx : ∀ v ∈ S, (x v.1).coeff v.2 ∈ A) :
      x l ∈ WittVector.coeffSubring p (j + 1) A.toSubring :=
    WittVector.mem_coeffSubring.2 fun i hi ↦
      hx ⟨l, i, hi.trans_le j.2⟩ (hS (Sigma.mk_le_mk_iff.2 (Nat.le_of_lt_succ hi)) hj)
  simpa using WittVector.mem_coeffSubring.1 (add_mem (mem hx) (mem hz)) j j.val.lt_succ_self
set_option maxHeartbeats 900000 in
theorem translate_mem_supported {T : Type*} [CommRing T] [Algebra K T] (hS : IsLowerSet S)
    (hF : F ∈ supported K S) (y : ι → WittVector p T) : translate n y F ∈ supported T S := by
  rw [translate_eq_eval]
  exact eval_add_mem_of_mem_supported (A := (supported T S).restrictScalars K) hS hF
    (fun v _ ↦ (supported T S).algebraMap_mem _)
    fun v hv ↦ Algebra.subset_adjoin ⟨v, hv, (coeff_genericWittPoint v).symm⟩
theorem hasseDeriv_mem_supported (hS : IsLowerSet S) (hF : F ∈ supported K S)
    (I : WittIndex ι n →₀ ℕ) : hasseDeriv p K I F ∈ supported K S := by
  obtain ⟨G, hG⟩ :
      translate n (genericWittPoint p K n) F ∈ (mapAlgHom (supported K S).val).range := by
    rw [translate_eq_eval]
    refine eval_add_mem_of_mem_supported (T := JetRing (JetRing K ι n) ι n) hS hF
      (fun v hv => ?_) fun v _ => ?_
    · exact ⟨C ⟨X v, Algebra.subset_adjoin ⟨v, hv, rfl⟩⟩, by simp [coeff_genericWittPoint]⟩
    · exact ⟨X v, by simp [coeff_genericWittPoint]⟩
  simp [hasseDeriv_eq_coeff_taylor, ← hG, coeff_map]
theorem hasseDeriv_mul_of_mem_supported (hS : IsLowerSet S) (hG : G ∈ supported K S)
    (hI : ∀ v ∈ S, I v = 0) (F : JetRing K ι n) :
    hasseDeriv p K I (G * F) = G * hasseDeriv p K I F := by
  rw [mul_comm, mul_comm G]
  refine hasseDeriv_mul_of_forall_eq_zero F fun J le ne ↦ by_contra fun hJ ↦ ?_
  obtain ⟨v, hv⟩ := Finsupp.ne_iff.1 ne
  have v_mem : v ∈ S := MvPolynomial.mem_supported.1 (translate_mem_supported hS hG _)
    (support_subset_vars_of_mem_support (MvPolynomial.mem_support_iff.2 hJ) (by simpa using hv))
  exact hv (by simpa [hI v v_mem] using le v)
end Support
end WittJet
end
end

section
open MvPolynomial
noncomputable section
namespace WittJet
variable {ι : Type*} (p : ℕ) (K : Type*) [CommRing K] (n : ℕ)
variable {n} in
abbrev normalizedWeight (ω : ι → ℝ) : WittIndex ι n → ℝ :=
  coordWeight p n (ω / (p : ι → ℝ) ^ (n - 1))
variable {n} in
theorem weight_normalizedWeight (a : WittIndex ι n →₀ ℕ) :
    a.weight (normalizedWeight p 1) = monomialWeight p a / p ^ (n - 1) :=
  (weight_coordWeight_const (1 / p ^ (n - 1) : ℝ) a).trans (by ring)
theorem weightLE_normalizedWeight_one [NeZero p] (k : ℕ) :
    weightLE K (normalizedWeight p (1 : ι → ℝ)) k = totalWeightLE p K n (k * p ^ (n - 1)) := by
  ext F
  have pos : (0 : ℝ) < p ^ (n - 1) := mod_cast Nat.pos_of_neZero _
  simp_rw [mem_weightLE, weight_normalizedWeight, div_le_iff₀ pos]
  norm_cast
variable {p K n} {ω : ι → ℝ} {c : ℝ}
theorem translate_mem_weightLE_normalizedWeight [Fact p.Prime] (hω : 0 ≤ ω) (y : ι → WittVector p K)
    {F : JetRing K ι n} (hF : F ∈ weightLE K (normalizedWeight p ω) c) :
    translate n y F ∈ weightLE K (normalizedWeight p ω) c :=
  translate_mem_weightLE (fun l => div_nonneg (hω l) (by simp)) y hF
theorem pow_prime_pow_mem_graded [NeZero p] {S : Type*} [CommRing S] [Algebra K S]
    {𝒜 : ℝ → Submodule K S} [SetLike.GradedMonoid 𝒜] {y : S} {n j : ℕ} (hj : j < n)
    (hy : y ∈ 𝒜 (p ^ j • (c / p ^ (n - 1)))) :
    y ^ p ^ (n - 1 - j) ∈ 𝒜 c := by
  have power := SetLike.pow_mem_graded (p ^ (n - 1 - j)) hy
  rw [smul_smul, pow_sub_mul_pow p (Nat.le_sub_one_of_lt hj)] at power
  simpa [mul_div_cancel₀, NeZero.ne p] using power
end WittJet
end
end

section
open MvPolynomial WittJet WittVector Real
open scoped NNReal
namespace Valuation
section Jet
variable {p : ℕ} [Fact p.Prime] (K : Type*) {S ι : Type*} [CommRing K] [CommRing S] [Algebra K S]
  (v : Valuation S ℝ≥0) [v.IsTrivialOn K]
abbrev WittSizeLE (n : ℕ) (c : ℝ) (x : WittVector p S) : Prop := x.IsIsobaricBelow (v.ball K) n c
variable {K v} {m n e : ℕ} {c c' t s γ d : ℝ} {x u : WittVector p S}
    {z : ι → WittVector p S} {τ : ι → ℝ}
theorem wittSizeLE_iff_coeff_pow_mem_ball :
    v.WittSizeLE K n c x ↔ ∀ j < n, x.coeff j ^ p ^ (n - 1 - j) ∈ v.ball K (c * p ^ (n - 1)) := by
  refine forall₂_congr fun j hj ↦ ?_
  have weight_eq : c * p ^ (n - 1) = (p ^ (n - 1 - j) : ℕ) * p ^ j • c := by
    simp [← mul_assoc, pow_sub_mul_pow _ (Nat.le_sub_one_of_lt hj), mul_comm c]
  exact weight_eq ▸ (pow_mem_ball_iff (NeZero.ne _)).symm
namespace WittSizeLE
omit [Fact p.Prime] in
theorem mono (hx : v.WittSizeLE K n c x) (le : c ≤ c') : v.WittSizeLE K n c' x :=
  IsIsobaricBelow.mono ball_mono hx le
theorem ghostComponent_mem_ball [CharP S p] (hn : 0 < n) (hx : v.WittSizeLE K n c x) :
    ghostComponent (n - 1) x ∈ v.ball K (c * p ^ (n - 1)) := by
  simpa [mul_comm c] using hx.ghostComponent_mem hn (n - 1)
theorem exp_neg_le_of_mul_eq_one (hx : v.WittSizeLE K (m + 1) c x) (inverse : u * x = 1) :
    exp (-c) ≤ v (u.coeff 0) := by
  have inverse_le : v (x.coeff 0) ≤ exp c := hx.coeff_zero_mem m.succ_pos
  grw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _), ← inverse_le]
  simp [← NNReal.coe_mul, ← map_mul, ← mul_coeff_zero, inverse]
theorem of_pow_mul [CharP S p] (hn : n ≤ m + 1) (hu : v.WittSizeLE K n c u) (ne : v (u.coeff 0) ≠ 0)
    (hx : v.WittSizeLE K n c' (u ^ e * x)) :
    v.WittSizeLE K n (c' + m * c - (e + m) * log (v (u.coeff 0))) x := fun j hj ↦ by
  have cleared : (u.coeff 0 ^ (e + m)) ^ p ^ j * x.coeff j ∈ v.ball K (p ^ j • (m • c + c')) :=
    coeff_teichmuller_mul _ x j ▸ hu.teichmuller_pow_mul hn hx j hj
  have log_factor : log (v ((u.coeff 0 ^ (e + m)) ^ p ^ j)) =
      p ^ j * ((e + m) * log (v (u.coeff 0))) := by simp
  refine ball_mono (le_of_eq ?_) (mul_mem_ball_iff.1 cleared (by simp [ne]))
  rw [log_factor]
  ring
theorem mem_ball_of_clear_denominator [CharP S p] (hn : 0 < n) (he : 0 < e)
    (hu : v.WittSizeLE K n c u) {w : ι → ℕ}
    (hz : ∀ l, v.WittSizeLE K n (τ l + w l * c) (u ^ w l * z l)) {a : S}
    (ha : ∀ s ≥ 0, (∀ l, v.WittSizeLE K n (τ l + (w l + n) * s) (z l)) →
      a ∈ v.ball K ((γ + e * s) * p ^ (n - 1))) :
    ghostComponent (n - 1) u ^ e * a ∈ v.ball K ((γ + e * c) * p ^ (n - 1)) := by
  refine mul_mem_ball_iff.2 fun ne_pow ↦ ?_
  have ne : v (u.coeff 0) ≠ 0 := by simpa [ghostComponent_eq_pow, he.ne', NeZero.ne p] using ne_pow
  set size := log (v (u.coeff 0))
  have size_le : size ≤ c := log_le_of_mem_ball ne (hu.coeff_zero_mem hn)
  have a_mem : a ∈ v.ball K ((γ + e * (c - size)) * p ^ (n - 1)) :=
    ha _ (sub_nonneg.2 size_le) fun l ↦
      (hu.of_pow_mul n.le_succ ne (hz l)).mono (le_of_eq (by ring))
  refine ball_mono (le_of_eq ?_) a_mem
  simp [ghostComponent_eq_pow, size]
  ring
theorem mem_ball_of_common_denominator [CharP S p] (hn : 0 < n) (he : 0 < e) {k : ℕ}
    (le : k * (1 + n) ≤ e) (hu : v.WittSizeLE K n c u)
    (hz : ∀ l, v.WittSizeLE K n (τ l + c) (u * z l)) {a : S}
    (ha : ∀ r ≥ 0, (∀ l, v.WittSizeLE K n (τ l + r) (z l)) →
      a ∈ v.ball K ((γ + k * r) * p ^ (n - 1))) :
    ghostComponent (n - 1) u ^ e * a ∈ v.ball K ((γ + e * c) * p ^ (n - 1)) := by
  refine hu.mem_ball_of_clear_denominator (w := 1) hn he (by simpa using hz) fun s hs z_le ↦ ?_
  have mem : a ∈ v.ball K ((γ + k * ((1 + n) * s)) * p ^ (n - 1)) :=
    ha _ (by positivity) (by simpa using z_le)
  refine ball_mono ?_ mem
  grw [← le, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc (k : ℝ)]
end WittSizeLE
end Jet
section Polydisc
variable {K S T σ : Type*} [CommRing K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
  (v : Valuation S ℝ≥0) (p n : ℕ) (w : σ → ℝ)
noncomputable def polydiscNorm : Valuation (JetRing S σ n) ℝ≥0 :=
  v.monoidGauss ⟨fun I ↦ (exp (I.weight (coordWeight p n w))).toNNReal, by simp,
    by simp [exp_add, toNNReal_mul, exp_nonneg]⟩
variable {v p n w}
@[simp] theorem polydiscNorm_C (a : S) : v.polydiscNorm p n w (C a) = v a :=
  (v.supTerms_single ..).trans (by simp)
@[simp] theorem coe_polydiscNorm_X (s) :
    v.polydiscNorm p n w (X s) = exp (coordWeight p n w s) :=
  (congrArg _ (v.supTerms_single ..)).trans (by simp [Finsupp.weight_single, exp_nonneg])
variable [v.IsTrivialOn K] {v' : Valuation T ℝ≥0} [v'.IsTrivialOn K] {c : ℝ}
  {F : JetRing S σ n}
instance : (v.polydiscNorm p n w).IsTrivialOn K :=
  ⟨fun a ha ↦ (polydiscNorm_C _).trans (IsTrivialOn.eq_one a ha)⟩
theorem mem_ball_polydiscNorm : F ∈ (v.polydiscNorm p n w).ball K c ↔
    ∀ I : WittIndex σ n →₀ ℕ, F.coeff I ∈ v.ball K (c - I.weight (coordWeight p n w)) := by
  rw [mem_ball, ← le_toNNReal_iff_coe_le (exp_nonneg c)]
  refine (v.supTerms_le_iff _).trans ?_
  simp [mem_ball, ← NNReal.coe_le_coe, exp_nonneg, exp_sub, le_div_iff₀, exp_pos]
  rfl
theorem eval_mem_ball_of_mem_ball_polydiscNorm [Algebra S T]
    (extends_eq : ∀ a, v' (algebraMap S T a) = v a) {z : σ → WittVector p T}
    (hz : ∀ l, v'.WittSizeLE K n (w l) (z l)) (hF : F ∈ (v.polydiscNorm p n w).ball K c) :
    WittJet.eval S n z F ∈ v'.ball K c := by
  rw [WittJet.eval, aeval_def, eval₂_eq]
  refine sum_mem fun I _ ↦ ?_
  have coeff_mem : algebraMap S T (F.coeff I) ∈ v'.ball K (c - I.weight (coordWeight p n w)) := by
    simpa only [mem_ball, extends_eq] using mem_ball_polydiscNorm.1 hF I
  have monomial_mem :
      ∏ i ∈ I.support, (z i.1).coeff i.2 ^ I i ∈ v'.ball K (I.weight (coordWeight p n w)) :=
    SetLike.prod_pow_mem_graded _ _ _ _ fun ⟨l, j, hj⟩ _ ↦ hz l j hj
  simpa using mul_mem_ball coeff_mem monomial_mem
theorem wittSizeLE_genericWittPoint (l : σ) :
    (v.polydiscNorm p n w).WittSizeLE K n (w l) (genericWittPoint p S n l) :=
  isIsobaricBelow_genericWittPoint fun j ↦ by simp [mem_ball, coordWeight]
variable {M : Type*} [AddCommMonoid M] {ω ω' ω₀ : σ → M} {A A' : Set M}
variable (v K p ω A) in
def HasSmallTerms (c : ℝ) (F : JetRing S σ n) : Prop :=
  ∀ I : WittIndex σ n →₀ ℕ, I.weight (coordWeight p n ω) ∈ A → F.coeff I ∈ v.ball K c
theorem HasSmallTerms.mono {s : ℝ} (small : v.HasSmallTerms K p ω A c F) (le : c ≤ s) :
    v.HasSmallTerms K p ω A s F :=
  fun I mem ↦ ball_mono le (small I mem)
theorem HasSmallTerms.of_mem_weightLE [PartialOrder M] [IsOrderedAddMonoid M] {b : M}
    (small : v.HasSmallTerms K p ω₀ A c F) (lower : IsLowerSet A) (eq : ∀ l, ω₀ l = ω l + ω' l)
    (hF : F ∈ weightLE S (coordWeight p n ω') b) (hA : ∀ a ∈ A', a + b ∈ A) :
    v.HasSmallTerms K p ω A' c F := fun I mem ↦ by
  by_cases! occurs : I ∉ F.support
  · simp [notMem_support_iff.1 occurs]
  refine small I (lower ?_ (hA _ mem))
  grw [funext eq, weight_coordWeight_add, mem_weightLE.1 hF I occurs]
variable [Fact p.Prime] {f : S →+* T} (extends_eq : ∀ a, v' (f a) = v a)
include extends_eq
theorem WittSizeLE.map {y : WittVector p S} (hy : v.WittSizeLE K n c y) :
    v'.WittSizeLE K n c (y.map f) :=
  fun j hj ↦ by simpa [mem_ball, extends_eq] using hy j hj
theorem wittSizeLE_dotProduct [Fintype σ] {z : σ → WittVector p T}
    (hz : ∀ l, v'.WittSizeLE K n (w l) (z l)) {a : σ → WittVector p S}
    (ha : ∀ l, v.WittSizeLE K n (c - w l) (a l)) :
    v'.WittSizeLE K n c (WittVector.map f ∘ a ⬝ᵥ z) :=
  .sum fun l _ ↦ by simpa using ((ha l).map extends_eq).mul (hz l)
end Polydisc
section Trivial
variable {K S σ : Type*} [Field K] [CommRing S] [IsDomain S] [Algebra K S]
    [DecidablePred fun a : S ↦ a = 0]
instance : (1 : Valuation S ℝ≥0).IsTrivialOn K := ⟨fun a ha ↦ by simp [one_apply_def, ha]⟩
theorem mem_ball_one {a : S} {c : ℝ} : a ∈ (1 : Valuation S ℝ≥0).ball K c ↔ (a ≠ 0 → 0 ≤ c) := by
  by_cases zero : a = 0 <;> simp [zero, mem_ball, one_apply_def]
end Trivial
end Valuation
variable {K S : Type*} [Field K] [IsAlgClosed K] [CommRing S] [Algebra K S] {v : Valuation S ℝ≥0}
  [v.IsTrivialOn K]
open Polynomial in
theorem Valuation.exists_isRoot_one_le_aeval {f : K[X]} (degree_ne : f.degree ≠ 0)
    (separable : f.Separable) (b : S) :
    ∃ a, f.IsRoot a ∧ ∀ g, f = (.X - .C a) * g → 1 ≤ v (g.aeval b) := by
  let l (a : K) := b - algebraMap K S a
  obtain ⟨a, root, nearest⟩ := Set.exists_min_image _ (v <| l ·)
    (finite_setOfPred_isRoot separable.ne_zero) (IsAlgClosed.exists_root _ degree_ne)
  refine ⟨a, root, ?_⟩
  rintro g rfl
  have not_root : ¬g.IsRoot a := by simpa using separable.aeval_derivative_ne_zero root
  have far (a') (ha' : a' ∈ g.roots) := calc
    1 = v (algebraMap K S (a' - a)) :=
      (IsTrivialOn.eq_one _ (sub_ne_zero.2 (ne_of_mem_of_not_mem ha' (by simp_all)))).symm
    _ = v (l a - l a') := by simp [l]
    _ ≤ v (l a') := v.map_sub_le (nearest a' (by simp_all)) le_rfl
  have lead : v (algebraMap K S g.leadingCoeff) = 1 := IsTrivialOn.eq_one _ fun _ ↦ by simp_all
  rw [(IsAlgClosed.splits g).eq_prod_roots]
  simpa [map_multiset_prod, lead, l] using
    Multiset.one_le_prod_of_one_le (Multiset.forall_mem_map_iff.2 far)
open Valuation Polynomial in
theorem WittJet.exists_root_wittSizeLE_sub_mul {p m d : ℕ} [Fact p.Prime] [CharP K p] [CharP S p]
    {f : (WittVector p K)[X]} (degree_le : f.natDegree ≤ d)
    (degree_ne : (f.map WittVector.constantCoeff).degree ≠ 0)
    (separable : (f.map WittVector.constantCoeff).Separable) {s : ℝ} (hs : 0 ≤ s)
    {β : WittVector p S} (hβ : v.WittSizeLE K (m + 1) s β) :
    ∃ α : f.rootSet (WittVector p K), ∀ r y,
      v.WittSizeLE K (m + 1) r (f.eval₂ (WittVector.map (algebraMap K S)) β * y) →
        v.WittSizeLE K (m + 1) (r + m * (d * s)) ((β - map (algebraMap K S) α.1) * y) := by
  obtain ⟨a, root, nearest⟩ := v.exists_isRoot_one_le_aeval degree_ne separable (β.coeff 0)
  obtain ⟨α, lift, rfl⟩ := exists_isRoot_lift (constantCoeff_surjective p) root
    (separable.aeval_derivative_ne_zero root)
  have ne_zero : f ≠ 0 := ne_zero_of_map (f := mapRingHom _) separable.ne_zero
  refine ⟨⟨α, (mem_rootSet_of_ne ne_zero).2 lift⟩, fun r y small ↦ ?_⟩
  obtain ⟨g, rfl⟩ := dvd_iff_isRoot.2 lift
  let U := g.eval₂ (WittVector.map (algebraMap K S)) β
  have coeff_eq : (g.map WittVector.constantCoeff).aeval (β.coeff 0) = U.coeff 0 :=
    (g.eval₂_map ..).trans (g.hom_eval₂ (WittVector.map _) WittVector.constantCoeff β).symm
  have one_le : 1 ≤ v (U.coeff 0) := coeff_eq ▸ nearest _ (by simp)
  have g_le : g.natDegree ≤ d := (natDegree_le_of_dvd (dvd_mul_left ..) ne_zero).trans degree_le
  have hU : v.WittSizeLE K (m + 1) (d * s) U := by
    unfold U
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine IsIsobaricBelow.sum fun i hi ↦ ?_
    refine WittSizeLE.mono ((IsIsobaricBelow.const (g.coeff i)).mul (hβ.pow i)) ?_
    grw [zero_add, nsmul_eq_mul, le_natDegree_of_mem_supp i hi, g_le]
  have quotient_le : v.WittSizeLE K (m + 1) (r + m * (d * s) - ((1 : ℕ) + m) * log (v (U.coeff 0)))
      ((β - map (algebraMap K S) α) * y) := hU.of_pow_mul le_rfl (one_pos.trans_le one_le).ne'
    (by simpa [U, mul_left_comm, mul_assoc] using small)
  exact quotient_le.mono (sub_le_self _ (mul_nonneg (by positivity) (log_nonneg one_le)))
end
end

section
section
open MvPolynomial WittJet Valuation
open scoped NNReal
noncomputable section
namespace WittVanishing
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra (AlgebraicClosure (ZMod p)) S]
  {η η' : Type} (n k : ℕ)
variable (S) in
abbrev baseChange {A : Type} [CommRing A] (σ : A →+* WittVector p (AlgebraicClosure (ZMod p))) :
    A →+* WittVector p S :=
  (WittVector.map (algebraMap (AlgebraicClosure (ZMod p)) S)).comp σ
def valuesWeightLE (x : η → WittVector p S) (k : ℕ) : Submodule (AlgebraicClosure (ZMod p)) S :=
  (totalWeightLE p (AlgebraicClosure (ZMod p)) n k).map (eval (AlgebraicClosure (ZMod p)) _ x).toLinearMap
abbrev valuesDegreeLE (x : η → WittVector p S) : Submodule (AlgebraicClosure (ZMod p)) S :=
  valuesWeightLE n x (k * p ^ (n - 1))
variable {n k} {k' : ℕ} {x : η → WittVector p S} {G : S}
instance : SetLike.GradedMonoid (valuesWeightLE n x) := .map _
theorem valuesWeightLE_mono : Monotone (valuesWeightLE n x) :=
  fun _ _ le ↦ Submodule.map_mono (weightLE_mono le)
variable (n x) in
theorem isIsobaricBelow_valuesWeightLE (l) : (x l).IsIsobaricBelow (valuesWeightLE n x) n 1 :=
  fun j hj ↦ ⟨_, X_mem_weightLE (σ := WittIndex _ n) ⟨l, j, hj⟩, WittJet.eval_X ..⟩
theorem valuesWeightLE_le {M : Type} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    {𝒜 : M → Submodule (AlgebraicClosure (ZMod p)) S} [SetLike.GradedMonoid 𝒜] (mono : Monotone 𝒜) {c : M} (hc : 0 ≤ c)
    (hx : ∀ l, (x l).IsIsobaricBelow 𝒜 n c) : valuesWeightLE n x k ≤ 𝒜 (k • c) :=
  Submodule.map_le_iff_le_comap.2 fun _ ↦ eval_mem_nsmul_of_mem_totalWeightLE mono hc hx
theorem pow_mul_mem_of_mem_valuesWeightLE {𝒜 : ℝ → Submodule (AlgebraicClosure (ZMod p)) S} [SetLike.GradedMonoid 𝒜]
    {s : S} {c} (hs : s ∈ 𝒜 c) (hx : ∀ l, (.teichmuller p s * x l).IsIsobaricBelow 𝒜 n c)
    (hG : G ∈ valuesWeightLE n x k) : s ^ k * G ∈ 𝒜 (k * c) := by
  let ℬ (i : ℕ) := (𝒜 (i * c)).comap (LinearMap.mulLeft (AlgebraicClosure (ZMod p)) (s ^ i))
  have : SetLike.GradedMonoid ℬ :=
    { one_mem := by simp [ℬ, SetLike.one_mem_graded]
      mul_mem _ _ _ _ ha hb := by
        simpa [ℬ, pow_add, add_mul, mul_assoc, mul_left_comm] using
          SetLike.mul_mem_graded (A := 𝒜) ha hb }
  have mono : Monotone ℬ := monotone_nat_of_le_succ fun i a ha ↦ by
    simpa [ℬ, pow_succ', add_mul, add_comm, mul_assoc] using SetLike.mul_mem_graded hs ha
  have isobaric (l) : (x l).IsIsobaricBelow ℬ n 1 := fun j hj ↦ by
    simpa [ℬ, WittVector.coeff_teichmuller_mul] using hx l j hj
  simpa [ℬ] using valuesWeightLE_le mono zero_le_one isobaric hG
theorem valuesDegreeLE_mono (hk : k ≤ k') : valuesDegreeLE n k x ≤ valuesDegreeLE n k' x :=
  valuesWeightLE_mono (by gcongr)
theorem valuesWeightLE_comp_le (f : η' → η) :
    valuesWeightLE n (x ∘ f) k ≤ valuesWeightLE n x k := by
  simpa using! valuesWeightLE_le valuesWeightLE_mono zero_le_one
    fun l ↦ isIsobaricBelow_valuesWeightLE n x (f l)
theorem one_mem_valuesDegreeLE : 1 ∈ valuesDegreeLE n k x :=
  valuesWeightLE_mono bot_le (SetLike.one_mem_graded _)
theorem mul_mem_valuesDegreeLE {G' : S} (hG : G ∈ valuesDegreeLE n k x)
    (hG' : G' ∈ valuesDegreeLE n k' x) : G * G' ∈ valuesDegreeLE n (k + k') x := by
  simpa only [← add_mul] using SetLike.mul_mem_graded (A := valuesWeightLE n x) hG hG'
theorem ghostComponent_mem_valuesDegreeLE [CharP S p] (hn : 0 < n) (l) :
    WittVector.ghostComponent (n - 1) (x l) ∈ valuesDegreeLE n 1 x := by
  simpa [valuesDegreeLE] using (isIsobaricBelow_valuesWeightLE n x l).ghostComponent_mem hn (n - 1)
instance (v : Valuation S ℝ≥0) : v.IsTrivialOn (AlgebraicClosure (ZMod p)) where
  eq_one a ha := by_contra fun ne ↦
    (v.comap (algebraMap (AlgebraicClosure (ZMod p)) S)).transcendental_of_ne_one (ZMod p) a ha ne
      (Algebra.IsAlgebraic.isAlgebraic a)
variable (n) in
structure BoundedValuation (x : η → WittVector p S) where
  v : Valuation S ℝ≥0
  bound : ℝ≥0
  le : ∀ l, v.WittSizeLE (AlgebraicClosure (ZMod p)) n bound (x l)
namespace BoundedValuation
variable (V : BoundedValuation n x)
abbrev decayGE (k : ℕ) : Submodule (AlgebraicClosure (ZMod p)) S := V.v.ball (AlgebraicClosure (ZMod p)) (-(k * V.bound) * p ^ (n - 1))
theorem mem_ball {w : ℕ} (hG : G ∈ valuesWeightLE n x w) :
    G ∈ V.v.ball (AlgebraicClosure (ZMod p)) (w * V.bound) := by
  simpa using valuesWeightLE_le ball_mono V.bound.coe_nonneg V.le hG
end BoundedValuation
end WittVanishing
end
end

section
namespace Ideal
theorem sup_pow_add_le_pow_sup_pow_succ {R : Type*} [CommSemiring R] {I J : Ideal R} {i m : ℕ} :
    (I ⊔ J) ^ (i + m) ≤ I ^ i ⊔ J ^ (m + 1) := by
  rw [← add_eq_sup, add_pow, sum_eq_sup]
  refine Finset.sup_le fun j _ ↦ mul_le_left.trans ?_
  obtain le | lt := le_or_gt i j
  · exact mul_le_left.trans ((pow_le_pow_right le).trans le_sup_left)
  · exact mul_le_right.trans ((pow_le_pow_right (by omega)).trans le_sup_right)
theorem comap_pow_le_map_sup_ker_pow {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (ε : B →ₐ[A] A) (I : Ideal A) (i m : ℕ) :
    I.comap ε ^ (i + m) ≤ (I ^ i).map (algebraMap A B) ⊔ RingHom.ker ε ^ (m + 1) := by
  have le : I.comap ε ≤ I.map (algebraMap A B) ⊔ RingHom.ker ε := fun b hb ↦
    Submodule.mem_sup.2 ⟨_, mem_map_of_mem _ hb, b - algebraMap A B (ε b), by simp, by simp⟩
  grw [le, sup_pow_add_le_pow_sup_pow_succ, Ideal.map_pow]
end Ideal
open Ideal in
theorem Subring.mem_of_forall_exists_mul_mem {A B : Type*} [CommRing A] [CommRing B]
    {ε : B →+* A} {S : Subring B} (onto : Function.Surjective (ε.comp S.subtype)) {n : ℕ}
    (ker_le : ∀ c ∈ RingHom.ker ε ^ n, c ∈ S) {b : B}
    (locally : ∀ 𝔭 : Ideal A, 𝔭.IsMaximal → ∃ s ∈ S, ε s ∉ 𝔭 ∧ s * b ∈ S) : b ∈ S := by
  let 𝔠 : Ideal S := (1 : Submodule S B).colon {b}
  have mem_iff (s : S) : s ∈ 𝔠 ↔ s * b ∈ S := by
    simp [𝔠, Submodule.mem_one, Subring.smul_def, Algebra.algebraMap_ofSubring]
  by_contra notMem
  obtain ⟨𝔪, maximal, le⟩ := 𝔠.exists_le_maximal (by simpa [eq_top_iff_one, mem_iff])
  have kernel : RingHom.ker (ε.comp S.subtype) ≤ 𝔪 := fun c hc ↦
    maximal.isPrime.mem_of_pow_mem n <| le <| (mem_iff _).2 <|
      ker_le _ (mul_mem_right b _ (pow_mem_pow (x := c.1) hc n))
  obtain ⟨s, hs, off, mem⟩ := locally _ (IsMaximal.map_of_surjective_of_ker_le onto kernel)
  exact off <| mem_map_of_mem _ <| le ((mem_iff ⟨s, hs⟩).2 mem)
end

section
open NumberField Module Finset MvPolynomial Pointwise
noncomputable section
namespace WittVanishing
theorem pow_add_pow_le_pow {Y : ℝ} (hY : 2 ≤ Y) {j k l : ℕ} (lt : max j k < l) :
    Y ^ j + Y ^ k ≤ Y ^ l :=
  have one_le : 1 ≤ Y := by linarith
  calc _ ≤ Y ^ max j k + Y ^ max j k := by gcongr <;> simp
    _ ≤ Y ^ (max j k + 1) := by grw [← mul_two, pow_succ, hY]
    _ ≤ _ := pow_le_pow_right₀ one_le lt
variable {F : Type} [Field F] [NumberField F]
variable (F) in
structure BoundsDegreeDiscr (X : ℝ) : Prop where
  field_le : Real.exp (logDegreeRootDiscr F) ≤ X
namespace BoundsDegreeDiscr
variable {X : ℝ} (h : BoundsDegreeDiscr F X)
include h
theorem mono {Y : ℝ} (le : X ≤ Y) : BoundsDegreeDiscr F Y := ⟨h.field_le.trans le⟩
theorem hundred_mul_le : 100 * finrank ℚ F ≤ X := (hundred_mul_finrank_le_exp F).trans h.field_le
theorem hundred_le : 100 ≤ X := by
  grw [← h.hundred_mul_le, ← Nat.one_le_cast.2 finrank_pos, mul_one]
theorem two_le : 2 ≤ X := by linarith [h.hundred_le]
theorem one_le : 1 ≤ X := by linarith [h.hundred_le]
theorem two_mul_finrank_le : 2 * finrank ℚ F ≤ X := by linarith [h.hundred_mul_le, h.one_le]
theorem finrank_le : finrank ℚ F ≤ X := by linarith [h.two_mul_finrank_le, h.one_le]
theorem add_one_le_pow (j : ℕ) : j + 1 ≤ X ^ j := by
  grw [← h.two_le]
  exact_mod_cast j.lt_two_pow_self
end BoundsDegreeDiscr
variable (F) in
abbrev IntegerVarPolynomial : Type := MvPolynomial (𝓞 F) F
instance : Algebra (𝓞 F) (IntegerVarPolynomial F) := AddMonoidAlgebra.algebra
namespace IntegerVarPolynomial
variable {A : Type} [CommRing A] [Algebra A F] {S S' : Finset (𝓞 F)} {Y Y' : ℝ} {j k k' : ℕ}
  {P Q : IntegerVarPolynomial F} {m : 𝓞 F →₀ ℕ} {x : 𝓞 F}
section
omit [NumberField F]
section
variable {B : Type} [CommRing B] [Algebra (𝓞 F) B]
def value : MvPolynomial (𝓞 F) B →ₐ[B] B := aeval (algebraMap (𝓞 F) B)
@[simp] theorem value_X (x : 𝓞 F) : value (X x : MvPolynomial (𝓞 F) B) = algebraMap _ B x :=
  aeval_X ..
abbrev vanishingIdealAt : Ideal (MvPolynomial (𝓞 F) B) := RingHom.ker value
end
def conjValue (σ τ : F →+* ℂ) : IntegerVarPolynomial F →+* ℂ := eval₂Hom τ fun x => σ x
theorem conjValue_self (σ : F →+* ℂ) (P : IntegerVarPolynomial F) : conjValue σ σ P = σ (value P) :=
  (eval₂_comp σ _ P).symm
theorem smul_def (x : 𝓞 F) (P : IntegerVarPolynomial F) :
    x • P = C (x : F) * P := Algebra.smul_def x P
open Classical in
def exponents (S : Finset (𝓞 F)) (k : ℕ) : Finset (𝓞 F →₀ ℕ) :=
  k • insert 0 (S.image (Finsupp.single · 1))
theorem exponents_induction {p : ℕ → (𝓞 F →₀ ℕ) → Prop} (hm : m ∈ exponents S k) (one : p 0 0)
    (succ : ∀ k m, p k m → p (k + 1) m)
    (mul_X : ∀ k, ∀ m ∈ exponents S k, ∀ x ∈ S, p k m → p (k + 1) (m + .single x 1)) : p k m := by
  classical
  induction k generalizing m with
  | zero => rwa [Finset.mem_zero.1 hm]
  | succ k ih =>
    obtain ⟨m, lower, e, he, rfl⟩ := Finset.mem_add.1 hm
    obtain rfl | ⟨x, hx, rfl⟩ : e = 0 ∨ ∃ x ∈ S, .single x 1 = e := by simpa using he
    · simpa using succ k m (ih lower)
    · exact mul_X k m lower x hx (ih lower)
variable (A) in
def ofDegreeLE (S : Finset (𝓞 F)) (k : ℕ) : Submodule A (IntegerVarPolynomial F) :=
  .span A ((monomial · 1) '' exponents S k)
theorem monomial_mem_ofDegreeLE (hm : m ∈ exponents S k) : monomial m 1 ∈ ofDegreeLE A S k :=
  Submodule.subset_span ⟨m, hm, rfl⟩
theorem mem_ofDegreeLE : P ∈ ofDegreeLE A S k ↔
    P.support ⊆ exponents S k ∧ ∀ m, ∃ z : A, algebraMap A F z = P.coeff m := by
  refine ⟨fun hP => ?_, fun ⟨subset, coeff_mem⟩ => ?_⟩
  ·
    have support : P ∈ restrictSupport F (exponents S k) := by
      rw [restrictSupport_eq_span]
      exact Submodule.span_subset_span A F _ hP
    have coeffs : ofDegreeLE A S k ≤ coeffsIn _ 1 := Submodule.span_le.2 <|
      Set.image_subset_iff.2 fun _ _ => monomial_mem_coeffsIn.2 (Submodule.one_le.1 le_rfl)
    exact ⟨support, fun m => Submodule.mem_one.1 (coeffs hP m)⟩
  · choose z hz using coeff_mem
    rw [P.as_sum]
    refine sum_mem fun m hm => ?_
    rw [← hz, Algebra.algebraMap_eq_smul_one, ← smul_monomial]
    exact Submodule.smul_mem _ (z m) (monomial_mem_ofDegreeLE (subset hm))
theorem ofDegreeLE_mono (hP : P ∈ ofDegreeLE A S k) (hk : k ≤ k' := by omega)
    (hS : S ⊆ S' := by rfl) : P ∈ ofDegreeLE A S' k' := by
  classical
  exact Submodule.span_mono (Set.image_mono <|
    coe_subset.2 (nsmul_subset_nsmul (by gcongr) (mem_insert_self 0 _) hk)) hP
theorem mem_ofDegreeLE_of_tower (B : Type) [CommRing B] [Algebra A B] [Algebra B F]
    [IsScalarTower A B F] (hP : P ∈ ofDegreeLE A S k) : P ∈ ofDegreeLE B S k :=
  Submodule.span_subset_span A B _ hP
theorem ofDegreeLE_add : ofDegreeLE A S (j + k) = ofDegreeLE A S j * ofDegreeLE A S k := by
  classical
  simp only [ofDegreeLE, Submodule.span_mul_span, exponents, add_nsmul, Finset.coe_add]
  exact congrArg _ (Set.image_image2_distrib (by simp))
instance : SetLike.GradedMonoid (ofDegreeLE A S) where
  one_mem := monomial_mem_ofDegreeLE Finset.zero_mem_zero
  mul_mem _ _ _ _ hP hQ := ofDegreeLE_add.ge (Submodule.mul_mem_mul hP hQ)
theorem C_mem_ofDegreeLE (z : A) : C (algebraMap A F z) ∈ ofDegreeLE A S k :=
  ofDegreeLE_mono (SetLike.algebraMap_mem_graded _ z)
theorem X_mem_ofDegreeLE (hx : x ∈ S) : X x ∈ ofDegreeLE A S 1 := by
  classical
  exact monomial_mem_ofDegreeLE (by simpa [exponents] using ⟨x, hx, rfl⟩)
theorem map_mem_of_mem_ofDegreeLE {B : Type} [CommRing B] [Algebra A B]
    (φ : IntegerVarPolynomial F →ₐ[A] B) {N : ℕ → Submodule A B} [SetLike.GradedMonoid N]
    (mono : Monotone N) (hφ : ∀ x ∈ S, φ (X x) ∈ N 1) (hP : P ∈ ofDegreeLE A S k) : φ P ∈ N k := by
  suffices ∀ m ∈ exponents S k, φ (monomial m 1) ∈ N k from
    (φ.toLinearMap.map_span_le _ _).2 (Set.forall_mem_image.2 this) (Submodule.mem_map_of_mem hP)
  refine fun m hm => exponents_induction (p := fun k m ↦ φ (monomial m 1) ∈ N k) hm ?one (fun k m => ?succ) fun k m _ x hx ih => ?mul_X
  case one => simpa using SetLike.one_mem_graded N
  case succ => apply mono k.le_succ
  case mul_X => simpa [monomial_add_single] using SetLike.mul_mem_graded ih (hφ x hx)
theorem value_mem (hP : P ∈ ofDegreeLE A S k) {R : Subalgebra A F} (hS : ∀ x ∈ S, ↑x ∈ R) :
    value P ∈ R :=
  have : SetLike.GradedMonoid fun _ : ℕ => R.toSubmodule :=
    { one_mem := R.one_mem, mul_mem _ _ _ _ := R.mul_mem }
  map_mem_of_mem_ofDegreeLE (value.restrictScalars A) (N := fun _ => R.toSubmodule) monotone_const
    (by simpa) hP
theorem exists_coe_eq_value [Algebra A (𝓞 F)] [IsScalarTower A (𝓞 F) F]
    (hP : P ∈ ofDegreeLE A S k) : ∃ x : 𝓞 F, x = value P :=
  value_mem hP (R := (IsScalarTower.toAlgHom A (𝓞 F) F).range) (by simp)
end
instance : Module.Finite ℚ (ofDegreeLE ℚ S k) := .span_of_finite _ (Set.toFinite _)
theorem finrank_ofDegreeLE_le : finrank ℚ (ofDegreeLE ℚ S k) ≤ (#S + 1) ^ k := by
  classical
  grw [ofDegreeLE, ← coe_image, ← Set.finrank, finrank_span_finset_le_card, card_image_le,
    exponents, card_nsmul_le, card_insert_le, card_image_le]
def houseNorm : RingSeminorm (IntegerVarPolynomial F) :=
  let _ := SeminormedCommRing.induced F _ (canonicalEmbedding F)
  majorant F fun x : 𝓞 F ↦ ‖(x : F)‖₊
theorem houseNorm_sum_le {α : Type*} (s : Finset α) (f : α → IntegerVarPolynomial F) :
    houseNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, houseNorm (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [sum_cons, sum_cons]
    exact (map_add_le_add _ _ _).trans (add_le_add le_rfl ih)
theorem houseNorm_apply (P : IntegerVarPolynomial F) :
    houseNorm P = ∑ m ∈ P.support, house (P.coeff m) * m.prod fun x (e : ℕ) ↦ house (x : F) ^ e :=
  let _ := SeminormedCommRing.induced F _ (canonicalEmbedding F)
  majorant_apply ..
theorem houseNorm_monomial (m : 𝓞 F →₀ ℕ) (z : F) :
    houseNorm (monomial m z) = house z * m.prod fun x (e : ℕ) ↦ house (x : F) ^ e :=
  let _ := SeminormedCommRing.induced F _ (canonicalEmbedding F)
  majorant_monomial ..
theorem houseNorm_C (z : F) : houseNorm (C z) = house z := by
  simpa using houseNorm_monomial 0 z
theorem houseNorm_smul_le (z : A) (P : IntegerVarPolynomial F) :
    houseNorm (z • P) ≤ house (algebraMap A F z) * houseNorm P := by
  grw [Algebra.smul_def, map_mul_le_mul, MvPolynomial.algebraMap_apply, houseNorm_C]
theorem norm_conjValue_le (σ τ : F →+* ℂ) (P : IntegerVarPolynomial F) :
    ‖conjValue σ τ P‖ ≤ houseNorm P := by
  rw [conjValue, coe_eval₂Hom, eval₂_eq, houseNorm_apply]
  refine norm_sum_le_of_le _ fun m _ => norm_mul_le_of_le (norm_embedding_le_house ..) ?_
  simp only [norm_prod, norm_pow, Finsupp.prod]
  gcongr
  exact norm_embedding_le_house ..
variable (A) in
structure IsShort (S : Finset (𝓞 F)) (Y : ℝ) (k : ℕ) (P : IntegerVarPolynomial F) : Prop where
  mem : P ∈ ofDegreeLE A S k
  norm_le : houseNorm P ≤ Y ^ k
theorem isShort_C {z : A} (hz : house (algebraMap A F z) ≤ Y ^ k) :
    IsShort A S Y k (C (algebraMap A F z)) :=
  ⟨C_mem_ofDegreeLE z, (houseNorm_C _).trans_le hz⟩
theorem isShort_one : IsShort A S Y 0 1 := by
  simpa using isShort_C (F := F) (z := (1 : A)) (k := 0) (by simp [house])
theorem isShort_X (hx : x ∈ S) (house_le : house (x : F) ≤ Y) : IsShort A S Y 1 (X x) :=
  ⟨X_mem_ofDegreeLE hx, by simpa [X, houseNorm_monomial, house] using house_le⟩
namespace IsShort
theorem mono (h : IsShort A S Y k P) (hY : 1 ≤ Y) (hk : k ≤ k' := by omega) (hS : S ⊆ S' := by rfl)
    (le : Y ≤ Y' := by rfl) : IsShort A S' Y' k' P :=
  ⟨ofDegreeLE_mono h.mem hk hS, by grw [h.norm_le, pow_le_pow_right₀ hY hk, le]⟩
theorem pow_nonneg (h : IsShort A S Y k P) : 0 ≤ Y ^ k := (apply_nonneg ..).trans h.norm_le
theorem mul (h : IsShort A S Y k P) (h' : IsShort A S Y k' Q) : IsShort A S Y (k + k') (P * Q) :=
  have := h.pow_nonneg
  ⟨SetLike.mul_mem_graded h.mem h'.mem, by grw [map_mul_le_mul, h.norm_le, h'.norm_le, pow_add]⟩
theorem smul (h : IsShort A S Y k P) {z : A} (hz : house (algebraMap A F z) ≤ Y ^ j) :
    IsShort A S Y (j + k) (z • P) := by
  simpa [Algebra.smul_def] using (isShort_C hz).mul h
theorem sum {α : Type*} {I : Finset α} {p : α → IntegerVarPolynomial F} (hY : 1 ≤ Y)
    (card_le : #I ≤ Y ^ j)
    (h : ∀ i ∈ I, IsShort A S Y k (p i)) : IsShort A S Y (j + k) (∑ i ∈ I, p i) where
  mem := ofDegreeLE_mono (sum_mem fun i hi => (h i hi).mem)
  norm_le := by
    grw [houseNorm_sum_le, sum_le_card_nsmul _ _ _ fun i hi => (h i hi).norm_le, nsmul_eq_mul,
      card_le, pow_add]
theorem sub (hY : 2 ≤ Y) (h : IsShort A S Y j P) (h' : IsShort A S Y k Q)
    (lt : max j k < k' := by omega) : IsShort A S Y k' (P - Q) :=
  ⟨sub_mem (ofDegreeLE_mono h.mem) (ofDegreeLE_mono h'.mem),
    by grw [map_sub_le_add, h.norm_le, h'.norm_le, pow_add_pow_le_pow hY lt]⟩
theorem prod {α : Type*} {I : Finset α} {p : α → IntegerVarPolynomial F}
    (h : ∀ i ∈ I, IsShort A S Y k (p i)) :
    IsShort A S Y (#I * k) (∏ i ∈ I, p i) := by
  induction I using Finset.cons_induction with
  | empty => simpa using isShort_one
  | cons i I hi ih =>
    rw [forall_mem_cons] at h
    simpa [add_mul, add_comm] using h.1.mul (ih h.2)
theorem pow (h : IsShort A S Y k P) (j : ℕ) : IsShort A S Y (j * k) (P ^ j) := by
  simpa using prod (I := range j) fun _ _ => h
theorem house_value_le (h : IsShort A S Y k P) : house (value P) ≤ Y ^ k :=
  house_le_iff_forall_embedding.2 fun σ => by grw [← conjValue_self, norm_conjValue_le, h.norm_le]
end IsShort
theorem isShort_map_monomial (hY : 1 ≤ Y) {φ : IntegerVarPolynomial F →ₐ[F] IntegerVarPolynomial F}
    (hφ : ∀ x ∈ S, IsShort A S Y j (φ (X x))) (hm : m ∈ exponents S k) :
    IsShort A S Y (k * j) (φ (monomial m 1)) := by
  refine exponents_induction (p := fun k m ↦ IsShort A S Y (k * j) (φ (monomial m 1))) hm ?one (fun k m ih => ?succ) fun k m _ x hx ih => ?mul_X
  case one => simpa using isShort_one
  case succ => exact ih.mono hY (by grind)
  case mul_X => simpa [monomial_add_single, add_one_mul] using ih.mul (hφ x hx)
theorem isShort_monomial (hY : 1 ≤ Y) (hS : ∀ x ∈ S, house (x : F) ≤ Y) (hm : m ∈ exponents S k) :
    IsShort A S Y k (monomial m 1) := by
  simpa using isShort_map_monomial hY (φ := .id F _) (fun x hx => isShort_X hx (hS x hx)) hm
theorem isShort_sum_zsmul (h : BoundsDegreeDiscr F Y)
    {p : Fin (2 * finrank ℚ F) → IntegerVarPolynomial F}
    (hp : ∀ i, IsShort A S Y k (p i)) {c : _ → ℤ} (hc : ∀ i, |(c i : ℝ)| ≤ Y ^ j) :
    IsShort A S Y (1 + (j + k)) (∑ i, c i • p i) :=
  .sum h.one_le (by simpa using h.two_mul_finrank_le) fun i _ =>
    Int.cast_smul_eq_zsmul A (c i) (p i) ▸ (hp i).smul (by simpa using hc i)
theorem exists_value_sum_zsmul_eq_zero (h : BoundsDegreeDiscr F Y)
    {p : Fin (2 * finrank ℚ F) → IntegerVarPolynomial F} (hp : ∀ i, IsShort ℤ S Y k (p i)) :
    ∃ c : _ → ℤ, c ≠ 0 ∧ (∀ i, |(c i : ℝ)| ≤ Y ^ (k + 3)) ∧ value (∑ i, c i • p i) = 0 := by
  obtain ⟨b, hb⟩ := exists_basis_house_le F
  choose a ha using fun i => exists_coe_eq_value (hp i).mem
  let A (j i) := Algebra.trace ℤ (𝓞 F) (a i * ⟨b j, (hb j).1⟩)
  have cast_A (j i) : A j i = Algebra.trace ℚ F (value (p i) * b j) :=
    ha i ▸ Algebra.coe_trace_int _
  have one_le := h.one_le
  have A_le (j i) : |(A j i : ℝ)| ≤ Y ^ (k + 2) := by
    have nonneg := house_nonneg (b j)
    grw [← Rat.cast_intCast, cast_A, abs_trace_le_finrank_mul_house, house_mul_le,
      (hp i).house_value_le, (hb j).2, h.field_le, h.finrank_le, ← pow_succ, ← pow_succ']
  have := Fin.pos_iff_nonempty.1 (mul_pos two_pos (finrank_pos (R := ℚ) (M := F)))
  obtain ⟨c, ne, zero, c_le⟩ := Int.exists_dotProduct_eq_zero_norm_le (by simp) (one_le_pow₀ one_le)
    fun j => (pi_norm_le_iff_of_nonempty (A j)).2 (A_le j)
  refine ⟨c, ne, fun i => (norm_le_pi_norm c i).trans ?_, b.traceDual.ext_elem fun j => ?_⟩
  · grw [c_le, pow_succ' Y (k + 2), ← h.two_mul_finrank_le]
    simp
  · simpa [dotProduct, cast_A, mul_comm, -zsmul_eq_mul, zsmul_eq_mul (_ : ℚ)] using
      congr(($(zero j) : ℚ))
end IntegerVarPolynomial
end WittVanishing
end
end

section
namespace MvPolynomial
variable {σ R S : Type*} [CommRing R] [CommRing S] {P : MvPolynomial σ R} {x : σ → R} {t : ℕ}
noncomputable def taylor (x : σ → R) : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  .ofAlgHom (aeval fun i ↦ X i + C (x i)) (aeval fun i ↦ X i - C (x i))
    (algHom_ext (by simp)) (algHom_ext (by simp))
@[simp] theorem taylor_X (i) : taylor x (X i) = X i + C (x i) := aeval_X ..
@[simp] theorem taylor_symm_X (i) : (taylor x).symm (X i) = X i - C (x i) := aeval_X ..
@[simp] theorem taylor_C (r) : taylor x (C r) = C r := (taylor x).commutes r
theorem constantCoeff_taylor : constantCoeff (taylor x P) = eval x P := by
  induction P using induction_on <;> simp_all
theorem mem_ker_eval_pow_iff :
    P ∈ RingHom.ker (eval x) ^ t ↔ ∀ α, α.degree < t → (taylor x P).coeff α = 0 := by
  have eq : (idealOfVars σ R).comap (taylor x).toRingEquiv = RingHom.ker (eval x) := by
    ext P
    rw [Ideal.mem_comap, ← pow_one (idealOfVars ..), mem_pow_idealOfVars_iff']
    simp [Finsupp.degree_eq_zero_iff, ← constantCoeff_taylor, constantCoeff_eq]
  rw [← mem_pow_idealOfVars_iff', ← eq, ← Ideal.map_symm, ← Ideal.map_pow, Ideal.map_symm]
  rfl
theorem map_mem_ker_eval_pow_iff {f : R →+* S} (hf : Function.Injective f) :
    map f P ∈ RingHom.ker (eval (f ∘ x)) ^ t ↔ P ∈ RingHom.ker (eval x) ^ t := by
  have commutes : taylor (f ∘ x) (map f P) = map f (taylor x P) := by
    induction P using induction_on <;> simp_all
  simp only [mem_ker_eval_pow_iff, commutes, coeff_map, map_eq_zero_iff f hf]
variable (t x P) in
def Interpolates (y : R) : Prop := P - C y ∈ RingHom.ker (eval x) ^ t
theorem Interpolates.mono {y s} (h : Interpolates P x t y) (le : s ≤ t) : Interpolates P x s y :=
  Ideal.pow_le_pow_right le h
theorem Interpolates.comp {y} (h : Interpolates P x t y) {τ : Type*} {z : τ → R}
    {φ : σ → MvPolynomial τ R} (value_eq : ∀ i, eval z (φ i) = x i) :
    Interpolates (aeval φ P) z t y := by
  have comp_eq : (aeval z).comp (aeval φ) = aeval (R := R) x := algHom_ext (by simpa)
  have comap_eq : (RingHom.ker (eval z)).comap (aeval φ) = RingHom.ker (eval x) :=
    congr(RingHom.ker $comp_eq)
  rw [Interpolates, ← comap_eq] at h
  simpa [Interpolates] using Ideal.le_comap_pow _ t h
end MvPolynomial
namespace MvPowerSeries
variable {σ A : Type*} [CommRing A] (y : σ → A)
end MvPowerSeries
end

section
open NumberField Module Finset MvPolynomial
noncomputable section
variable {F : Type} [Field F] [NumberField F]
namespace WittVanishing.IntegerVarPolynomial
variable {A : Type} [CommRing A] [Algebra A F] {S : Finset (𝓞 F)} {Y : ℝ} {j k n : ℕ}
  {P E : IntegerVarPolynomial F} (L : F →+ F)
omit [NumberField F] in
theorem map_mem_ofDegreeLE {B : Type} [CommRing B] [Algebra B F] (hP : P ∈ ofDegreeLE A S k)
    (mem : ∀ z : A, ∃ c, algebraMap B F c = L (algebraMap A F z)) :
    AddMonoidAlgebra.map L P ∈ ofDegreeLE B S k :=
  have ⟨subset, coeffs⟩ := mem_ofDegreeLE.1 hP
  mem_ofDegreeLE.2 ⟨(Finsupp.support_mapRange (hf := L.map_zero)).trans subset,
    fun m => (coeffs m).elim fun z hz => by simpa [← hz] using mem z⟩
theorem houseNorm_map_le {c : ℝ} (le : ∀ z, house (L z) ≤ c * house z)
    (P : IntegerVarPolynomial F) : houseNorm (AddMonoidAlgebra.map L P) ≤ c * houseNorm P := by
  have terms : AddMonoidAlgebra.map L P = ∑ m ∈ P.support, monomial m (L (P.coeff m)) := by
    classical
    ext
    simp +contextual [coeff_monomial, coeff_sum]
  grw [terms, houseNorm_sum_le, houseNorm_apply P, mul_sum]
  simp only [houseNorm_monomial, ← mul_assoc, Finsupp.prod]
  gcongr
  · exact prod_nonneg fun x _ => pow_nonneg (house_nonneg _) _
  · apply le
def trace : IntegerVarPolynomial F →ₗ[ℚ] IntegerVarPolynomial F := AddMonoidHom.toRatLinearMap <|
  .mk' (AddMonoidAlgebra.map (Algebra.linearMap ℚ F ∘ₗ Algebra.trace ℚ F).toAddMonoidHom)
    (AddMonoidAlgebra.map_add _)
@[simp] theorem coeff_trace (P : IntegerVarPolynomial F) (m) :
    (trace P).coeff m = Algebra.trace ℚ F (P.coeff m) := rfl
theorem trace_mem (hP : P ∈ ofDegreeLE A S k) : trace P ∈ ofDegreeLE ℚ S k :=
  map_mem_ofDegreeLE _ hP fun _ => ⟨_, rfl⟩
theorem trace_mem_ofDegreeLE_int (hP : P ∈ ofDegreeLE (𝓞 F) S k) : trace P ∈ ofDegreeLE ℤ S k :=
  map_mem_ofDegreeLE _ hP fun z => ⟨Algebra.trace ℤ _ z, by simp [← Algebra.coe_trace_int]⟩
theorem houseNorm_trace_le (P : IntegerVarPolynomial F) :
    houseNorm (trace P) ≤ finrank ℚ F * houseNorm P :=
  houseNorm_map_le _ (fun z => house_le_iff_forall_embedding.2 fun _ => by
    simpa using abs_trace_le_finrank_mul_house z) P
theorem IsShort.trace (h : IsShort (𝓞 F) S Y k P) (large : BoundsDegreeDiscr F Y) :
    IsShort ℤ S Y (k + 1) (trace P) :=
  have := large.one_le
  ⟨ofDegreeLE_mono (trace_mem_ofDegreeLE_int h.mem),
    by grw [houseNorm_trace_le, large.finrank_le, h.norm_le, pow_succ']⟩
theorem trace_mul (hP : P ∈ ofDegreeLE ℚ S k) (Q : IntegerVarPolynomial F) :
    trace (P * Q) = P * trace Q := by
  classical
  choose q hq using (mem_ofDegreeLE.1 hP).2
  ext m
  simp [coeff_mul, ← hq, ← Rat.smul_def]
def SeparatesConjugates (E : IntegerVarPolynomial F) : Prop :=
  Pairwise fun σ τ => conjValue σ τ E = 0
theorem SeparatesConjugates.trace_sub_mem_of_pow_dvd (h : SeparatesConjugates E)
    (dvd : E ^ n ∣ P) : trace P - P ∈ vanishingIdealAt ^ n := by
  classical
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have others : map σ (trace P - P) = ∑ τ ∈ univ.erase σ, map τ P := by
    ext
    simp [coeff_map, coeff_sum, ratCast_trace_eq_sum]
  refine (map_mem_ker_eval_pow_iff σ.injective).1 ?_
  rw [others]
  refine sum_mem fun τ hτ => Ideal.mem_of_dvd _ (map_dvd (map τ) dvd) ?_
  rw [map_pow]
  exact Ideal.pow_mem_pow ((eval_map ..).trans (h (ne_of_mem_erase hτ).symm)) n
theorem SeparatesConjugates.value_trace_smul_pow (h : SeparatesConjugates E) (hn : 0 < n)
    (q : 𝓞 F) : value (trace (q • E ^ n)) = value (E ^ n) * q := by
  simpa [smul_def, sub_eq_zero, mul_comm] using
    Ideal.pow_le_self hn.ne' (h.trace_sub_mem_of_pow_dvd (dvd_smul_of_dvd q dvd_rfl))
theorem SeparatesConjugates.trace_hermite_interpolation (h : SeparatesConjugates E)
    (value_eq : value E = 1) {i : ℕ} (hP : P ∈ vanishingIdealAt ^ i) (hn : n = i + j) :
    trace (P * (1 - (1 - E ^ n) ^ j)) - P ∈ vanishingIdealAt ^ n := by
  set R := P * (1 - (1 - E ^ n) ^ j)
  have factor : E ^ n ∣ R := by
    simpa using (one_sub_dvd_one_sub_pow (1 - E ^ n) j).mul_left P
  have trace_error : trace R - R ∈ vanishingIdealAt ^ n := h.trace_sub_mem_of_pow_dvd factor
  have zero : 1 - E ^ n ∈ vanishingIdealAt := by simp [value_eq]
  have product_error : P - R ∈ vanishingIdealAt ^ n := by
    simpa [R, mul_sub, hn, pow_add] using Ideal.mul_mem_mul hP (Ideal.pow_mem_pow zero j)
  simpa using sub_mem trace_error product_error
open Classical in
theorem separatesConjugates_of_eq_ite (unit : ∀ σ τ, conjValue σ τ E = if σ = τ then 1 else 0) :
    SeparatesConjugates E ∧ value E = 1 := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  exact ⟨fun σ τ ne => by simp [unit, ne], σ.injective (by simp [← conjValue_self, unit])⟩
variable (F) in
theorem exists_separatesConjugates_mem_coeffsIn_inverseDifferent :
    ∃ E ∈ coeffsIn (𝓞 F) (inverseDifferent ℚ F), SeparatesConjugates E ∧ value E = 1 := by
  classical
  obtain ⟨β, mem, dual⟩ := exists_mem_inverseDifferent_sum_mul_eq_ite F ℂ
  let E : IntegerVarPolynomial F := ∑ i, C (β i) * X (RingOfIntegers.basis F i)
  have diagonal (σ τ : F →+* ℂ) : conjValue σ τ E = if σ = τ then 1 else 0 := by
    simpa [E, conjValue, mul_comm] using dual σ τ
  exact ⟨E, sum_mem fun i _ => by simp [mem], separatesConjugates_of_eq_ite diagonal⟩
end WittVanishing.IntegerVarPolynomial
end
end

section
open NumberField MvPolynomial IsDedekindDomain
noncomputable section
namespace WittVanishing
open IntegerVarPolynomial
variable {F : Type} [Field F] {S : Finset (𝓞 F)} {k m n : ℕ} {x : 𝓞 F}
  {P : MvPolynomial (𝓞 F) (𝓞 F)}
variable (F n) in
def intCoeffsToOrder : Subring (MvPolynomial (𝓞 F) (𝓞 F)) :=
  ((Ideal.Quotient.mk (vanishingIdealAt ^ n)).comp (map (algebraMap ℤ F))).range.comap
    ((Ideal.Quotient.mk _).comp (map (algebraMap _ F)))
theorem mem_intCoeffsToOrder : P ∈ intCoeffsToOrder F n ↔
    ∃ c, map (algebraMap ℤ F) c - map (algebraMap _ F) P ∈ vanishingIdealAt ^ n := by
  simp [intCoeffsToOrder, Ideal.Quotient.eq]
theorem X_mem_intCoeffsToOrder : X x ∈ intCoeffsToOrder F n := mem_intCoeffsToOrder.2 ⟨X x, by simp⟩
def IsCriticalValue (n : ℕ) (x : 𝓞 F) : Prop := C x ∈ intCoeffsToOrder F n
section
variable (presented : ∀ a : 𝓞 F, ∃ c ∈ ofDegreeLE ℤ S k, value c = a)
include presented
theorem ofDegreeLE_add_le_sup_pow (n : ℕ) : ofDegreeLE ℤ S (2 * n * k + k) ≤
    ofDegreeLE ℤ S (2 * n * k) ⊔ (vanishingIdealAt ^ n).restrictScalars ℤ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) * k + k = 2 * k + (2 * n * k + k) by ring, ofDegreeLE_add]
    refine Submodule.mul_le.2 fun u hu v hv => ?_
    obtain ⟨a, ha⟩ := exists_coe_eq_value hu
    obtain ⟨u', hu', value_eq⟩ := presented a
    obtain ⟨v', hv', w, hw, eq⟩ := Submodule.mem_sup.1 (ih hv)
    have difference : u - u' ∈ ofDegreeLE ℤ S (2 * k) :=
      sub_mem hu (ofDegreeLE_mono hu')
    have low : u' * v + (u - u') * v' ∈ ofDegreeLE ℤ S (2 * (n + 1) * k) :=
      add_mem (ofDegreeLE_mono (SetLike.mul_mem_graded hu' hv) (by linarith))
        (ofDegreeLE_mono (SetLike.mul_mem_graded difference hv') (by linarith))
    have high : w * (u - u') ∈ vanishingIdealAt ^ (n + 1) :=
      Ideal.mul_mem_mul hw (by simp [value_eq, ha])
    exact Submodule.mem_sup.2 ⟨_, low, _, high, by linear_combination (u - u') * eq⟩
theorem IsCriticalValue.exists_mem_ofDegreeLE (hx : IsCriticalValue n x) :
    ∃ c ∈ ofDegreeLE ℤ S (2 * n * k), c.Interpolates (↑) n x := by
  have lower := ofDegreeLE_add_le_sup_pow presented n
  choose T hT value_T using presented
  obtain ⟨c, hc⟩ := mem_intCoeffsToOrder.1 hx
  have interpolates : (map (algebraMap ℤ F) c).Interpolates (↑) n x := by simpa using! hc
  have near : (aeval T c).Interpolates (↑) n x :=
    aeval_map_algebraMap F T c ▸ interpolates.comp value_T
  have reduced (P : MvPolynomial (𝓞 F) ℤ) :
      aeval T P ∈ ofDegreeLE ℤ S (2 * n * k) ⊔ (vanishingIdealAt ^ n).restrictScalars ℤ := by
    induction P using MvPolynomial.induction_on with
    | C z => exact Submodule.mem_sup_left (aeval_C T z ▸ C_mem_ofDegreeLE z)
    | add P P' hP hP' => simpa using add_mem hP hP'
    | mul_X P b hP =>
      obtain ⟨u, hu, w, hw, eq⟩ := Submodule.mem_sup.1 hP
      rw [map_mul, aeval_X, ← eq, add_mul]
      exact add_mem (lower (SetLike.mul_mem_graded hu (hT b)))
        (Submodule.mem_sup_right (Ideal.mul_mem_right _ _ hw))
  obtain ⟨u, hu, w, hw, eq⟩ := Submodule.mem_sup.1 (reduced c)
  exact ⟨u, hu, by simpa [Interpolates, ← eq, sub_right_comm] using! sub_mem near hw⟩
end
theorem map_mem_vanishingIdealAt_pow (hP : P ∈ vanishingIdealAt ^ n) :
    map (algebraMap _ F) P ∈ vanishingIdealAt ^ n :=
  (map_mem_ker_eval_pow_iff (x := id) RingOfIntegers.coe_injective).2 hP
theorem C_mem_comap_pow {I : Ideal (𝓞 F)} (hx : x ∈ I ^ n) :
    C x ∈ I.comap (value (F := F)) ^ n :=
  Ideal.le_comap_pow C n (Ideal.pow_right_mono (fun a => by simp) n hx)
theorem mem_intCoeffsToOrder_of_mem_vanishingIdealAt_pow (hP : P ∈ vanishingIdealAt ^ n) :
    P ∈ intCoeffsToOrder F n :=
  mem_intCoeffsToOrder.2 ⟨0, by simpa using map_mem_vanishingIdealAt_pow hP⟩
variable [NumberField F]
theorem mem_intCoeffsToOrder_of_mem_map_different_pow_sup {i : ℕ} (hi : (m + 1) * m ≤ i + 1)
    (hP : P ∈ (differentIdeal (𝓞 ℚ) (𝓞 F) ^ i).map C ⊔ vanishingIdealAt ^ (m + 1))
    (zero : value P = 0) : P ∈ intCoeffsToOrder F (m + 1) := by
  obtain ⟨P, coeff_mem, ν, hν, rfl⟩ := Submodule.mem_sup.1 hP
  refine add_mem ?_ (mem_intCoeffsToOrder_of_mem_vanishingIdealAt_pow hν)
  replace zero : value P = 0 := by simpa using sub_mem zero (Ideal.pow_le_self m.succ_ne_zero hν)
  obtain ⟨E, E_mem, hE, value_eq⟩ := exists_separatesConjugates_mem_coeffsIn_inverseDifferent F
  set I := inverseDifferent ℚ F
  let Q := map (algebraMap _ F) P
  let R := 1 - (1 - E ^ (m + 1)) ^ m
  have near : trace (Q * R) - Q ∈ vanishingIdealAt ^ (m + 1) :=
    hE.trace_hermite_interpolation value_eq (map_mem_vanishingIdealAt_pow (by simpa)) (add_comm m 1)
  let M := coeffsIn (𝓞 F) I
  have one_le : 1 ≤ M := by simpa [M] using Submodule.one_le_traceDual_one
  have one_mem (j : ℕ) : 1 ∈ M ^ j := Submodule.one_le.1 (one_le_pow_of_one_le' one_le j)
  have power : (1 - E ^ (m + 1)) ^ m ∈ M ^ ((m + 1) * m) :=
    pow_mul M .. ▸ Submodule.pow_mem_pow _ (sub_mem (one_mem _) (M.pow_mem_pow E_mem _)) m
  have R_mem : R ∈ M ^ (i + 1) := pow_le_pow_right' one_le hi (sub_mem (one_mem _) power)
  have Q_mem : Q ∈ coeffsIn (𝓞 F) ((1 / I) ^ i) := fun a => by
    rw [coeff_map, ← coeSubmodule_differentIdeal (𝓞 ℚ) ℚ]
    exact (Submodule.map_pow _ (Algebra.ofId _ F) _).le
      (Submodule.mem_map_of_mem (mem_map_C_iff.1 coeff_mem a))
  have cleared : (1 / I) ^ i * I ^ (i + 1) ≤ I := by
    grw [pow_succ, ← mul_assoc, ← mul_pow, mul_comm (1 / I), Submodule.mul_one_div_le_one, one_pow,
      one_mul]
  have product : Q * R ∈ coeffsIn (𝓞 F) ((1 / I) ^ i * I ^ (i + 1)) :=
    (coeffsIn_mul ..).ge (Submodule.mul_mem_mul Q_mem (le_coeffsIn_pow R_mem))
  obtain ⟨c, hc⟩ : trace (Q * R) ∈ Set.range (map (algebraMap ℤ F)) :=
    mem_range_map_iff_coeffs_subset.2 fun z hz => by
      obtain ⟨a, -, rfl⟩ := mem_coeffs_iff.1 hz
      exact (mem_inverseDifferent.1 (cleared (product a)) 1).imp fun c hc => by simp_all
  exact mem_intCoeffsToOrder.2 ⟨c, by rwa [hc]⟩
variable (n) in
def criticalValueExponent (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  if v.differentExponent ℚ = 0 then 0 else v.differentExponent ℚ * (n * (n - 1) - 1) + (n - 1)
theorem criticalValueExponent_le (v : HeightOneSpectrum (𝓞 F)) :
    criticalValueExponent n v ≤ n ^ 2 * v.differentExponent ℚ := by
  rw [criticalValueExponent]
  set δ := v.differentExponent ℚ
  split_ifs with unramified
  · simp
  have le_mul : n ≤ δ * n := Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero unramified)
  calc δ * (n * (n - 1) - 1) + (n - 1)
    _ ≤ δ * (n * (n - 1)) + δ * n := by gcongr <;> omega
    _ = n ^ 2 * δ := by cases n <;> grind
theorem exists_mul_mem_intCoeffsToOrder (v : HeightOneSpectrum (𝓞 F))
    (hP : P ∈ v.asIdeal.comap value ^ criticalValueExponent (m + 1) v)
    (zero : value P = 0) : ∃ s ∈ intCoeffsToOrder F (m + 1),
      value s ∉ v.asIdeal ∧ s * P ∈ intCoeffsToOrder F (m + 1) := by
  set δ := v.differentExponent ℚ
  obtain ⟨J, split, not_dvd⟩ : ∃ J, differentIdeal (𝓞 ℚ) (𝓞 F) = v.asIdeal ^ δ * J ∧
      ¬ v.asIdeal ∣ J :=
    (FiniteMultiplicity.of_prime_left v.prime differentIdeal_ne_bot).exists_eq_pow_mul_and_not_dvd
  obtain ⟨z, hz, notMem⟩ := Set.not_subset.mp (mt Ideal.dvd_iff_le.2 not_dvd)
  let i := (m + 1) * m - 1
  refine ⟨X z ^ (i + m), pow_mem X_mem_intCoeffsToOrder _,
    by simpa using mt (v.isPrime.mem_of_pow_mem _) notMem, ?_⟩
  let W (I : Ideal (𝓞 F)) := I.map C ⊔ vanishingIdealAt (F := F) ^ (m + 1)
  have taylor (I : Ideal (𝓞 F)) (j) : I.comap (value (F := F)) ^ (j + m) ≤ W (I ^ j) :=
    Ideal.comap_pow_le_map_sup_ker_pow value I j m
  have s_mem : X z ^ (i + m) ∈ W (J ^ i) := taylor J i (Ideal.pow_mem_pow (by simpa) _)
  have P_mem : P ∈ W (v.asIdeal ^ (δ * i)) := by
    by_cases unramified : δ = 0
    · simp [W, unramified, Ideal.map_top]
    · exact taylor _ _ ((if_neg unramified : criticalValueExponent (m + 1) v = _) ▸ hP)
  have product : W (v.asIdeal ^ (δ * i)) * W (J ^ i) ≤ W (differentIdeal (𝓞 ℚ) (𝓞 F) ^ i) := by
    rw [split, mul_pow, ← pow_mul]
    simp only [W, Ideal.map_mul, Ideal.sup_mul, Ideal.mul_sup, sup_assoc]
    gcongr
    simp [Ideal.mul_le_left, Ideal.mul_le_right]
  exact mem_intCoeffsToOrder_of_mem_map_different_pow_sup (by omega)
    (product (Ideal.mul_mem_mul_rev P_mem s_mem)) (by simp [zero])
theorem isCriticalValue_of_locally_intCoeffsToOrder
    (near : ∀ v : HeightOneSpectrum (𝓞 F), ∃ Q ∈ intCoeffsToOrder F n, C x - Q ∈
      v.asIdeal.comap value ^ criticalValueExponent n v) :
    IsCriticalValue n x := by
  obtain _ | m := n
  · simp [IsCriticalValue, mem_intCoeffsToOrder]
  set R := intCoeffsToOrder F (m + 1)
  let π := value.toRingHom.comp R.subtype
  have onto : Function.Surjective π := fun a => ⟨⟨_, X_mem_intCoeffsToOrder⟩, value_X a⟩
  refine Subring.mem_of_forall_exists_mul_mem onto
    (fun _ => mem_intCoeffsToOrder_of_mem_vanishingIdealAt_pow) fun 𝔭 maximal => ?_
  let v : HeightOneSpectrum (𝓞 F) := ⟨𝔭, maximal.isPrime, NeZero.ne 𝔭⟩
  obtain ⟨Q, hQ, close⟩ := near v
  set e := criticalValueExponent (m + 1) v
  obtain ⟨c, hc, value_eq⟩ : ∃ c ∈ 𝔭.comap π ^ e, π c = value (C x - Q) := by
    rw [← Ideal.mem_map_iff_of_surjective π onto, Ideal.map_pow, 𝔭.map_comap_of_surjective π onto]
    exact Ideal.le_comap_pow _ e close
  have error : C x - Q - c.1 ∈ 𝔭.comap value ^ e :=
    sub_mem close (Ideal.le_comap_pow R.subtype (K := 𝔭.comap value) e hc)
  obtain ⟨s, hs, unit, mem⟩ :=
    exists_mul_mem_intCoeffsToOrder v error (by rw [map_sub, ← value_eq]; simp [π])
  exact ⟨s, hs, unit, by simpa [← mul_add, sub_sub] using add_mem mem (mul_mem hs (add_mem hQ c.2))⟩
theorem isCriticalValue_of_forall_sub_mem
    (near : ∀ v : HeightOneSpectrum (𝓞 F), ∃ y, IsCriticalValue n y ∧
    x - y ∈ v.asIdeal ^ criticalValueExponent n v) :
    IsCriticalValue n x :=
  isCriticalValue_of_locally_intCoeffsToOrder fun v =>
    have ⟨y, hy, close⟩ := near v
    ⟨C y, hy, by simpa using C_mem_comap_pow close⟩
structure FewSmallIntegers (S : Finset (𝓞 F)) (k : ℕ) (Y : ℝ) : Prop where
  card_le : S.card ≤ k
  house_le : ∀ x ∈ S, house (x : F) ≤ Y
namespace FewSmallIntegers
variable {S' : Finset (𝓞 F)} {k' : ℕ} {Y Y' : ℝ} (h : FewSmallIntegers S k Y)
include h
theorem mono (hk : k ≤ k') (hY : Y ≤ Y') : FewSmallIntegers S k' Y' :=
  ⟨h.card_le.trans hk, fun x hx => (h.house_le x hx).trans hY⟩
theorem union [DecidableEq (𝓞 F)] (h' : FewSmallIntegers S' k' Y) :
    FewSmallIntegers (S ∪ S') (k + k') Y :=
  ⟨by grw [Finset.card_union_le, h.card_le, h'.card_le],
    Finset.forall_mem_union.2 ⟨h.house_le, h'.house_le⟩⟩
end FewSmallIntegers
def HasInterpolantIn (S : Finset (𝓞 F)) (n k : ℕ) (x : F) (B : ℝ) : Prop :=
  ∃ c ∈ ofDegreeLE ℤ S k, c.Interpolates (↑) n x ∧ houseNorm c ≤ B
end WittVanishing
end
end

section
open NumberField IsDedekindDomain Function Real
noncomputable section
namespace WittVanishing
variable (F : Type) [Field F] [NumberField F]
structure OrderWithModulus extends Subring (𝓞 F) where
  exponent : HeightOneSpectrum (𝓞 F) → ℕ
  finite : HasFiniteSupport exponent
  mem_of_forall : ∀ z, (∀ v, ∃ y ∈ toSubring, z - y ∈ v.asIdeal ^ exponent v) → z ∈ toSubring
  exists_sub_mem : ∀ β : HeightOneSpectrum (𝓞 F) → 𝓞 F,
    ∃ y ∈ toSubring, ∀ v, exponent v ≠ 0 → y - β v ∈ v.asIdeal
variable {F}
namespace OrderWithModulus
variable (R : OrderWithModulus F)
def modulusSize : Place F → ℝ := Place.divisorSize (R.exponent ·)
theorem modulusSize_nonneg : ∀ v, 0 ≤ R.modulusSize v := Place.divisorSize_nonneg (by simp)
theorem modulusSize_mem : ∀ v, R.modulusSize v ∈ v.valueGroup :=
  Place.divisorSize_mem (R.exponent ·)
theorem hasFiniteSupport_modulusSize : HasFiniteSupport R.modulusSize :=
  Place.hasFiniteSupport_divisorSize (R.finite.subset (by simp))
def minkowskiThreshold : ℝ := logDegreeRootDiscr F + placeAverage R.modulusSize
theorem logDegreeRootDiscr_le_minkowskiThreshold : logDegreeRootDiscr F ≤ R.minkowskiThreshold :=
  le_add_of_nonneg_right (placeAverage_nonneg R.modulusSize_nonneg)
section Radii
variable {r : Place F → ℝ} (finite : r.HasFiniteSupport) (mem : ∀ v, r v ∈ v.valueGroup)
  (volume : R.minkowskiThreshold ≤ placeAverage r)
include finite mem volume
theorem exists_ne_zero_abs_le :
    ∃ c ≠ 0, ∀ v, v.abs c ≤ exp (r v - R.modulusSize v) := by
  have mf := R.hasFiniteSupport_modulusSize
  refine exists_ne_zero_abs_le_exp
    (by fun_prop) (fun v ↦ sub_mem (mem v) (R.modulusSize_mem v)) ?_
  rwa [placeAverage_sub, le_sub_iff_add_le]
theorem strong_approximation (S : Set (Place F)) (q : F) :
    ∃ c, ∀ v, v.abs (c - S.indicator (fun _ ↦ q) v) ≤ exp (r v - R.modulusSize v) := by
  have mf := R.hasFiniteSupport_modulusSize
  refine exists_abs_sub_le_exp (by fun_prop) (fun v ↦ sub_mem (mem v) (R.modulusSize_mem v)) ?_ ?_
  · rwa [placeAverage_sub, le_sub_iff_add_le]
  ·
    filter_upwards [HeightOneSpectrum.eventually_mem_valuationRing q] with v integral
    by_cases hv : .finite v ∈ S <;> simp [hv, integral]
end Radii
def IsNear (τ : ℝ) (z : F) : Place F → Prop
  | .infinite w => w z ≤ exp τ
  | .finite v =>
    ∃ y ∈ R.toSubring, (Place.finite v).abs (z - y) ≤ exp (-R.modulusSize (.finite v))
variable {R} {τ : ℝ} {z : F}
theorem IsNear.of_abs_le :
    ∀ {v : Place F}, v.abs z ≤ exp (v.arch * τ - R.modulusSize v) → R.IsNear τ z v
  | .infinite _, le => by simpa [IsNear, modulusSize, Place.divisorSize] using! le
  | .finite _, le => ⟨0, zero_mem _, by simpa using le⟩
variable (R) in
theorem isNear_one : ∀ v, R.IsNear 0 1 v
  | .infinite _ => by simp [IsNear]
  | .finite _ => ⟨1, one_mem _, by simp [exp_nonneg]⟩
theorem IsNear.abs_le : ∀ {v : Place F}, R.IsNear τ z v → v.abs z ≤ exp (v.arch * τ)
  | .infinite _, le => by simpa using! le
  | .finite v, ⟨y, _, close⟩ => by
    grw [← sub_add_cancel z y, Place.isNonarchimedean_abs_finite v _ _, close,
      Place.abs_finite_le_one_of_isIntegral v y.isIntegral_coe, ← R.modulusSize_nonneg]
    simp
theorem abs_le_iff_mem {v : HeightOneSpectrum (𝓞 F)} {y : 𝓞 F} :
    (Place.finite v).abs y ≤ exp (-R.modulusSize (.finite v)) ↔ y ∈ v.asIdeal ^ R.exponent v := by
  rw [← v.intValuation_le_pow_iff_mem, ← v.valuation_of_algebraMap (K := F),
    ← Place.abs_finite_le_exp_mul_valueGroupStep_iff, Int.cast_neg, neg_mul]
  rfl
theorem exists_mem_logHouseBall_of_forall_isNear (near : ∀ v, R.IsNear τ z v) :
    ∃ y ∈ R.logHouseBall τ, (y : F) = z := by
  obtain ⟨integral, house_le⟩ := isIntegral_and_house_le_iff.2 fun v ↦ (near v).abs_le
  obtain ⟨c, rfl⟩ : ∃ c : 𝓞 F, c = z := ⟨⟨z, integral⟩, rfl⟩
  have mem : c ∈ R.toSubring := R.mem_of_forall c fun v ↦
    (near (.finite v)).imp fun y ↦ .imp_right fun close ↦ abs_le_iff_mem.1 close
  exact ⟨c, ⟨mem, house_le⟩, rfl⟩
variable (R) in
theorem exists_ne_zero_mul_mem :
    ∃ m ≠ (0 : 𝓞 F), house (m : F) ≤ exp R.minkowskiThreshold ∧ ∀ x, m * x ∈ R.toSubring := by
  set φ := R.minkowskiThreshold
  have af := Place.hasFiniteSupport_arch (K := F)
  obtain ⟨c, ne, small⟩ : ∃ c ≠ 0, ∀ v : Place F, v.abs c ≤ exp (v.arch * φ - R.modulusSize v) :=
    R.exists_ne_zero_abs_le (by fun_prop) (by simp) (placeAverage_arch_mul φ).ge
  obtain ⟨m, ⟨-, size_le⟩, rfl⟩ : ∃ m ∈ R.logHouseBall φ, m = c :=
    exists_mem_logHouseBall_of_forall_isNear fun v ↦ .of_abs_le (small v)
  have mem (v : HeightOneSpectrum (𝓞 F)) : m ∈ v.asIdeal ^ R.exponent v :=
    abs_le_iff_mem.1 (by simpa using small (.finite v))
  refine ⟨m, by simpa using ne, size_le, fun x ↦ R.mem_of_forall _ fun v ↦ ⟨0, zero_mem _, ?_⟩⟩
  exact sub_mem (Ideal.mul_mem_right x _ (mem v)) (zero_mem _)
variable (F)
def top : OrderWithModulus F :=
  ⟨⊤, 0, hasFiniteSupport_zero, fun _ _ => trivial, fun _ ↦ ⟨0, trivial, by simp⟩⟩
theorem modulusSize_top : (top F).modulusSize = fun _ ↦ 0 := by
  ext (_ | _) <;> simp [modulusSize, top, Place.divisorSize]
variable {F} in
theorem isNear_top {v : Place F} (le : v.abs z ≤ exp (v.arch * τ)) : (top F).IsNear τ z v :=
  .of_abs_le (by simpa [modulusSize_top])
theorem minkowskiThreshold_top : (top F).minkowskiThreshold = logDegreeRootDiscr F := by
  simp [minkowskiThreshold, modulusSize_top]
variable {F} in
theorem hasFiniteSupport_criticalValueExponent (n : ℕ) :
    HasFiniteSupport (criticalValueExponent (F := F) n) :=
  (HeightOneSpectrum.hasFiniteSupport_differentExponent ℚ F).subset
    fun v ↦ by simp +contextual [criticalValueExponent]
open MvPolynomial in
variable {F} in
theorem exists_isCriticalValue_sub_mem (n : ℕ) (β : HeightOneSpectrum (𝓞 F) → 𝓞 F) :
    ∃ y, IsCriticalValue n y ∧ ∀ v, criticalValueExponent n v ≠ 0 → y - β v ∈ v.asIdeal := by
  let e := criticalValueExponent (F := F) n
  let q (v : HeightOneSpectrum (𝓞 F)) := Ideal.absNorm v.asIdeal ^ e v
  obtain ⟨y, near⟩ : ∃ y, ∀ v, y - β v ^ q v ∈ v.asIdeal ^ e v :=
    HeightOneSpectrum.exists_forall_sub_mem_pow (hasFiniteSupport_criticalValueExponent n) _
  refine ⟨y, isCriticalValue_of_locally_intCoeffsToOrder fun v ↦ ?_, fun v ne ↦ ?_⟩
  ·
    let I := v.asIdeal.comap (MvPolynomial.eval id)
    have congruent : C (β v) ≡ X (β v) [SMOD I] := SModEq.sub_mem.2 (by simp [I])
    have powers : C (β v) ^ q v ≡ X (β v) ^ q v [SMOD I ^ (e v + 1)] :=
      congruent.pow_pow_add_one (by simp [I, Ideal.absNorm_mem]) _
    have constant : C (y - β v ^ q v) ∈ I ^ e v := C_mem_comap_pow (near v)
    have close : C y - X (β v) ^ q v ∈ I ^ e v := by
      simpa using add_mem constant (Ideal.pow_le_pow_right (by omega) (SModEq.sub_mem.1 powers))
    exact ⟨_, pow_mem X_mem_intCoeffsToOrder _, close⟩
  · simpa [q] using add_mem (Ideal.pow_le_self ne (near v)) (v.pow_absNorm_pow_sub_mem (β v) (e v))
def criticalValues (n : ℕ) : OrderWithModulus F where
  toSubring := (intCoeffsToOrder F n).comap MvPolynomial.C
  exponent := criticalValueExponent n
  finite := hasFiniteSupport_criticalValueExponent n
  mem_of_forall _ := isCriticalValue_of_forall_sub_mem
  exists_sub_mem := exists_isCriticalValue_sub_mem n
theorem placeAverage_modulusSize_criticalValues_le (n : ℕ) :
    placeAverage (criticalValues F n).modulusSize ≤ n ^ 2 * log (rootDiscr F) := by
  rw [modulusSize, placeAverage_divisorSize, log_rootDiscr_eq_primeAverage,
    ← primeAverage_const_mul]
  have df := HeightOneSpectrum.hasFiniteSupport_differentExponent ℚ F
  exact primeAverage_mono (fun v ↦ mod_cast criticalValueExponent_le v)
    ((hasFiniteSupport_criticalValueExponent n).subset (by simp [criticalValues]))
end OrderWithModulus
end WittVanishing
end
end

section
open MvPolynomial WittJet NumberField Size
open WittVector (ghostComponent)
noncomputable section
namespace WittVanishing
structure ChartFamily (A : Type) [CommRing A] (η : Type) where
  (ChartIndex CoordIndex : Type)
  [fintypeChartIndex : Fintype ChartIndex]
  [fintypeCoordIndex : Fintype CoordIndex]
  coord : ChartIndex → CoordIndex → MvPolynomial η A
  coordWeight : CoordIndex → ℝ
  multiplier : ChartIndex → MvPolynomial η A
  γ : ℝ
structure Atlas (A : Type) [CommRing A] (ι δ : Type) where
  J : Type
  [fintypeFamilyIndex : Fintype J]
  den : δ → MvPolynomial ι A
  chartFamily : J → ChartFamily A (ι ⊕ δ)
variable {A : Type} [CommRing A] {η ι δ : Type} {F : Type} [Field F] [NumberField F]
  {R : OrderWithModulus F} {n s k Y : ℕ} {H H' g g' : ℝ}
instance (c : ChartFamily A η) : Fintype c.ChartIndex := c.fintypeChartIndex
instance (c : ChartFamily A η) : Fintype c.CoordIndex := c.fintypeCoordIndex
instance (c : Atlas A ι δ) : Fintype c.J := c.fintypeFamilyIndex
namespace ChartFamily
variable (ρ : ChartFamily A η) {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
  [Algebra (AlgebraicClosure (ZMod p)) S] (σ : A →+* WittVector p (AlgebraicClosure (ZMod p))) (x : η → WittVector p S)
  (v : Valuation S NNReal) (G : S)
variable (n k) in
def ClearsPoles : Prop :=
  ∀ chart : ρ.ChartIndex, ∀ α ≥ (0 : ℝ), ∀ r ≥ (0 : ℝ),
    (∀ i, v.WittSizeLE (AlgebraicClosure (ZMod p)) n (α * ρ.coordWeight i + r)
      (eval₂ (baseChange S σ) x (ρ.coord chart i))) →
      ghostComponent (n - 1) (eval₂ (baseChange S σ) x (ρ.multiplier chart)) * G ∈
        v.ball (AlgebraicClosure (ZMod p)) ((α * ρ.γ + k * r) * p ^ (n - 1))
end ChartFamily
namespace Atlas
variable (𝒜 : Atlas A ι δ)
def IsPoint {B : Type*} [CommRing B] (σ : A →+* B) (x : ι ⊕ δ → B) : Prop :=
  ∀ j, eval₂ σ (x ∘ Sum.inl) (𝒜.den j) * x (Sum.inr j) = 1
variable (n s k) in
structure VanishingChain where
  p : ℕ
  [prime : Fact p.Prime]
  S : Type
  [commRing : CommRing S]
  [algebra : Algebra (AlgebraicClosure (ZMod p)) S]
  σ : A →+* WittVector p (AlgebraicClosure (ZMod p))
  x : ι ⊕ δ → WittVector p S
  isPoint : 𝒜.IsPoint (baseChange S σ) x
  T : ℕ → Set (BoundedValuation n x)
  π : S →ₐ[(AlgebraicClosure (ZMod p))] (AlgebraicClosure (ZMod p))
  cleared : ∀ j a, ∀ G ∈ valuesDegreeLE n k x,
    (∀ V ∈ T a, (𝒜.chartFamily j).ClearsPoles n k σ x V.v G) →
      (∀ V ∈ T (a + 1), G ∈ V.decayGE k) ∧ (a < s → π G = 0)
instance (c : 𝒜.VanishingChain n s k) : Fact c.p.Prime := c.prime
instance (c : 𝒜.VanishingChain n s k) : CommRing c.S := c.commRing
instance (c : 𝒜.VanishingChain n s k) : Algebra (AlgebraicClosure (ZMod c.p)) c.S := c.algebra
instance (𝒯 : 𝒜.VanishingChain n s k) : CharP 𝒯.S 𝒯.p :=
  charP_of_injective_algebraMap (Function.LeftInverse.injective 𝒯.π.commutes) 𝒯.p
variable {𝒜} in
abbrev VanishingChain.value (𝒯 : 𝒜.VanishingChain n s k) :
    MvPolynomial (ι ⊕ δ) A → WittVector 𝒯.p 𝒯.S :=
  eval₂ (baseChange 𝒯.S 𝒯.σ) 𝒯.x
variable {𝒜} in
def VanishingChain.pullback {ι' δ' : Type} {𝒜' : Atlas A ι' δ'} {k' : ℕ}
    (𝒯 : 𝒜'.VanishingChain n s k') {f : ι → ι'} {g : δ → δ'}
    (den_eq : ∀ j, 𝒜'.den (g j) = rename f (𝒜.den j))
    (cleared : ∀ j a, ∀ G ∈ valuesDegreeLE n k 𝒯.x,
      (∀ V ∈ 𝒯.T a, (𝒜.chartFamily j).ClearsPoles n k 𝒯.σ (𝒯.x ∘ Sum.map f g) V.v G) →
        (∀ V ∈ 𝒯.T (a + 1), G ∈ V.decayGE k) ∧ (a < s → 𝒯.π G = 0)) : 𝒜.VanishingChain n s k :=
  { 𝒯 with
    x := 𝒯.x ∘ Sum.map f g
    isPoint j := by simpa [den_eq, eval₂_rename] using! 𝒯.isPoint (g j)
    T a := (𝒯.T a).image fun V ↦ { V with le _ := V.le _ }
    cleared j a G hG := by
      simpa only [Set.forall_mem_image] using cleared j a G (valuesWeightLE_comp_le _ hG) }
open Fintype in
def width [Fintype ι] [Fintype δ] : ℕ :=
  card δ + card ι + card 𝒜.J + 2 +
    ∑ j, card (𝒜.chartFamily j).ChartIndex * (card (𝒜.chartFamily j).CoordIndex + 2)
variable (Y) in
structure SizeLE (C : Set A) : Prop where
  den : ∀ j, 𝒜.den j ∈ smallPolysOver Y C ι
  coord : ∀ j f i, (𝒜.chartFamily j).coord f i ∈ smallPolysOver Y C (ι ⊕ δ)
  mult : ∀ j f, (𝒜.chartFamily j).multiplier f ∈ smallPolysOver Y C (ι ⊕ δ)
variable (R H g) in
structure HasLargeMultipliers (𝒜 : Atlas (𝓞 F) ι δ) (x : ι ⊕ δ → F) : Prop where
  isPoint : 𝒜.IsPoint (algebraMap (𝓞 F) F) x
  height_le : ∀ l, absLogHeight₁ (x (.inl l)) ≤ H
  abs_coordWeight_le : ∀ j i, |(𝒜.chartFamily j).coordWeight i| ≤ H
  abs_γ_le : ∀ j, |(𝒜.chartFamily j).γ| ≤ H
  exists_chart : ∀ j, let ρ := 𝒜.chartFamily j
    ∃ chart : Place F → ρ.ChartIndex,
      (∀ v i, R.IsNear (ρ.coordWeight i) (aeval x (ρ.coord (chart v) i)) v) ∧
      (∀ v, aeval x (ρ.multiplier (chart v)) ≠ 0) ∧
      ρ.γ + g ≤ placeAverage fun v ↦ Real.log (v.abs (aeval x (ρ.multiplier (chart v))))
theorem HasLargeMultipliers.mono {𝒜 : Atlas (𝓞 F) ι δ} {x : ι ⊕ δ → F}
    (large : 𝒜.HasLargeMultipliers R H g x) (hH : H ≤ H')
    (hg : g' ≤ g) : 𝒜.HasLargeMultipliers R H' g' x where
  isPoint := large.isPoint
  height_le l := (large.height_le l).trans hH
  abs_coordWeight_le j i := (large.abs_coordWeight_le j i).trans hH
  abs_γ_le j := (large.abs_γ_le j).trans hH
  exists_chart j := (large.exists_chart j).imp fun _ ⟨near, ne_zero, le_mean⟩ ↦
    ⟨near, ne_zero, le_mean.trans' (by gcongr)⟩
end Atlas
theorem eval₂_det_X {B μ : Type} [CommRing B] [Fintype μ] [DecidableEq μ] (φ : A →+* B) (x : ι → B)
    (e : μ → μ → ι) :
    eval₂ φ x (Matrix.of fun a b ↦ X (e a b)).det = (Matrix.of fun a b ↦ x (e a b)).det :=
  ((eval₂Hom φ x).map_det _).trans (congrArg Matrix.det (Matrix.ext fun _ _ ↦ eval₂_X ..))
variable (i : ι) (j : δ) (b : Bool) (e : ℤ)
variable {i j}
end WittVanishing
end
end

section
open NumberField Real Function
namespace WittVanishing
variable {F : Type} [Field F] [NumberField F] {η : Type} [Fintype η] {B : ℝ}
namespace OrderWithModulus
variable (R : OrderWithModulus F)
theorem exists_projective_coordinates (x : η → F)
    (le : affineAbsLogHeight x + R.minkowskiThreshold ≤ B) :
    ∃ y : Option η → 𝓞 F,
      y none ≠ 0 ∧ (∀ l, y (some l) = x l * y none) ∧ ∀ o, y o ∈ R.logHouseBall B := by
  let X (o : Option η) := o.elim 1 x
  let H (v : Place F) := log (⨆ o, v.abs (X o))
  have af := Place.hasFiniteSupport_arch (K := F)
  have hf : HasFiniteSupport H := Place.hasFiniteSupport_log_iSup_abs X
  have volume : R.minkowskiThreshold ≤ placeAverage fun v ↦ v.arch * B - H v := by
    rw [placeAverage_sub, placeAverage_arch_mul, ← absLogHeight_eq_placeAverage]
    exact le_sub_iff_add_le'.2 le
  obtain ⟨Γ, ne, Γ_le⟩ :
      ∃ Γ ≠ 0, ∀ v : Place F, v.abs Γ ≤ exp (v.arch * B - H v - R.modulusSize v) :=
    R.exists_ne_zero_abs_le (by fun_prop) (by simp [H, sub_mem]) volume
  have small (o) (v : Place F) : v.abs (X o * Γ) ≤ exp (v.arch * B - R.modulusSize v) := by
    grw [map_mul, Γ_le, v.abs_le_exp_log_iSup X o, ← exp_add]
    exact le_of_eq (congrArg exp (by ring))
  have integral (o) : ∃ y ∈ R.logHouseBall B, y = X o * Γ :=
    exists_mem_logHouseBall_of_forall_isNear fun v ↦ .of_abs_le (small o v)
  choose y mem y_eq using integral
  refine ⟨y, ?_, by simp [y_eq, X], mem⟩
  simpa [← RingOfIntegers.coe_eq_zero_iff, y_eq, X] using ne
section
variable {R} {τ : ℝ} {z z' : F}
theorem IsNear.add : ∀ {v : Place F}, R.IsNear τ z v → R.IsNear τ z' v → R.IsNear (τ + 1) (z + z') v
  | .infinite w, (near : w z ≤ exp τ), (near' : w z' ≤ exp τ) =>
    calc w (z + z') ≤ w z + w z' := w.1.add_le z z'
      _ ≤ exp (τ + 1) := by grw [near, near', ← mul_two, exp_one_gt_two, exp_add]
  | .finite v, ⟨y, hy, near⟩, ⟨y', hy', near'⟩ => ⟨y + y', add_mem hy hy', by
    push_cast
    grw [add_sub_add_comm, Place.isNonarchimedean_abs_finite v _ _, near, near', max_self]⟩
theorem IsNear.mul_left {W : 𝓞 F} (hW : W ∈ R.logHouseBall B) :
    ∀ {v : Place F}, R.IsNear τ z v → R.IsNear (B + τ) (W * z) v
  | .infinite w, (near : w z ≤ exp τ) => by
    grw [IsNear, map_mul, house_le_iff_forall_infinitePlace.1 hW.2 w, near, exp_add]
  | .finite v, ⟨y, hy, near⟩ => ⟨W * y, mul_mem hW.1 hy, by
    push_cast
    grw [← mul_sub, map_mul, near, Place.abs_finite_le_one_of_isIntegral v W.isIntegral_coe,
      one_mul]⟩
end
theorem exists_sum_eq_abs_sub_le {r : Place F → ℝ} (finite : r.HasFiniteSupport)
    (mem : ∀ v, r v ∈ v.valueGroup) (volume : R.minkowskiThreshold ≤ placeAverage r) {Φ : Type}
    [Fintype Φ] (chart : Place F → Φ) (q : F) :
    ∃ N : Φ → F, ∑ f, N f = q ∧ (∀ f ∉ Set.range chart, N f = 0) ∧ ∀ f v,
      v.abs (N f - {v | chart v = f}.indicator (fun _ ↦ q) v) ≤
        exp (v.arch * Fintype.card Φ + (r v - R.modulusSize v)) := by
  classical
  let b (f) := {v | chart v = f}.indicator fun _ ↦ q
  have approx (f) : ∃ a, (f ∉ Set.range chart → a = 0) ∧
      ∀ v, v.abs (a - b f v) ≤ exp (r v - R.modulusSize v) := by
    by_cases chosen : f ∈ Set.range chart
    · simpa only [chosen, not_true, false_implies, true_and] using
        R.strong_approximation finite mem volume ..
    · exact ⟨0, fun _ ↦ rfl, fun v ↦ by simp [b, show chart v ≠ f by grind, exp_nonneg]⟩
  choose a zero near using approx
  let f₀ := chart (.infinite (Classical.arbitrary _))
  let others := Finset.univ.erase f₀
  refine ⟨update a f₀ (q - ∑ f ∈ others, a f), ?_, by grind, fun f v ↦ ?_⟩
  · simp [Finset.sum_update_of_mem, Finset.sdiff_singleton_eq_erase, others]
  rw [exp_add]
  obtain rfl | ne := eq_or_ne f f₀
  ·
    have centres : ∑ f, b f v = q := by simp [b, Set.indicator_apply]
    have error_eq : q - ∑ f ∈ others, a f - b f₀ v = -∑ f ∈ others, (a f - b f v) := by
      simp [others, centres, sub_right_comm]
    grw [update_self, error_eq, v.abs.map_neg,
      v.abs.sum_le_card_pow_arch_mul (exp_nonneg _) fun f _ ↦ near f v, Finset.card_le_univ,
      v.natCast_pow_arch_le, mul_comm _ (v.arch : ℝ)]
  · grw [update_of_ne ne, near, ← one_le_exp (x := _ * _) (by positivity), one_mul]
theorem exists_partition_of_unity {Φ : Type} [Fintype Φ]
    (chart : Place F → Φ) {z : Φ → η → F} {τ : η → ℝ}
    (near : ∀ v l, R.IsNear (τ l) (z (chart v) l) v) {W : 𝓞 F} (hW : W ∈ R.logHouseBall B)
    (large : ∀ l,
      Fintype.card Φ + R.minkowskiThreshold + absLogHeight (uncurry z) ≤ B + τ l) :
    ∃ N : Φ → F, ∑ f, N f = W ∧ (∀ f ∉ Set.range chart, N f = 0) ∧
      ∀ f l, ∃ y ∈ R.logHouseBall (B + τ l + 1), y = N f * z f l := by
  let H (v : Place F) := log (⨆ p, v.abs (uncurry z p))
  let c := R.minkowskiThreshold + absLogHeight (uncurry z)
  have af := Place.hasFiniteSupport_arch (K := F)
  have hf : HasFiniteSupport H := Place.hasFiniteSupport_log_iSup_abs (uncurry z)
  have volume : R.minkowskiThreshold ≤ placeAverage fun v ↦ v.arch * c - H v := by
    rw [placeAverage_sub, placeAverage_arch_mul, ← absLogHeight_eq_placeAverage,
      add_sub_cancel_right]
  obtain ⟨N, sum_eq, unused, close⟩ :=
    R.exists_sum_eq_abs_sub_le (by fun_prop) (by simp [H, sub_mem]) volume chart W
  refine ⟨N, sum_eq, unused, fun f l ↦ R.exists_mem_logHouseBall_of_forall_isNear fun v ↦ ?_⟩
  let b := {v | chart v = f}.indicator (fun _ ↦ (W : F)) v
  have error_near : R.IsNear (B + τ l) ((N f - b) * z f l) v := .of_abs_le <| by
    have z_le : v.abs (z f l) ≤ exp (H v) := v.abs_le_exp_log_iSup (uncurry z) (f, l)
    grw [map_mul, close, z_le, ← large l, ← exp_add]
    exact le_of_eq (congrArg exp (by ring))
  have target_near : R.IsNear (B + τ l) (b * z f l) v := by
    obtain rfl | ne := eq_or_ne (chart v) f
    · simpa [b] using (near v l).mul_left hW
    · exact .of_abs_le (by simp [b, ne, exp_nonneg])
  simpa [sub_mul] using error_near.add target_near
end OrderWithModulus
end WittVanishing
end
end

section
section
open Real
open scoped BigOperators
namespace Finset
variable {Ω Ω' α β : Type*} (s : Finset Ω)
open Classical in
noncomputable def fibre (X : Ω → α) (ω : Ω) : Finset Ω := {ω' ∈ s | X ω' = X ω}
open Classical in
noncomputable def prob (E : Ω → Prop) : ℝ := #{ω ∈ s | E ω} / #s
variable {s} {X : Ω → α} {Y : Ω → β} {E F : Ω → Prop}
@[simp] theorem mem_fibre {ω ω' : Ω} : ω' ∈ s.fibre X ω ↔ ω' ∈ s ∧ X ω' = X ω := by
  simp [fibre]
theorem fibre_nonempty {ω : Ω} (hω : ω ∈ s) : (s.fibre X ω).Nonempty := ⟨ω, by simp [hω]⟩
theorem fibre_congr {ω ω' : Ω} (h : X ω = X ω') : s.fibre X ω = s.fibre X ω' := by
  rw [fibre, fibre, h]
theorem fibre_prod (ω : Ω) : s.fibre (fun ω ↦ (X ω, Y ω)) ω = (s.fibre X ω).fibre Y ω := by
  ext
  simp [and_assoc]
theorem prob_nonneg : 0 ≤ s.prob E := by
  unfold prob
  positivity
theorem prob_eq_expect [DecidablePred E] : s.prob E = 𝔼 ω ∈ s, if E ω then (1 : ℝ) else 0 := by
  rw [prob, expect_eq_sum_div_card, sum_boole]
  congr!
theorem expect_comp_eq_sum {t : Finset α} (maps : ∀ ω ∈ s, X ω ∈ t) (f : α → ℝ) :
    𝔼 ω ∈ s, f (X ω) = ∑ a ∈ t, s.prob (X · = a) * f a := by
  classical
  simp only [prob_eq_expect, expect_mul, ← expect_sum_comm]
  exact expect_congr rfl (by simp +contextual [maps])
theorem expect_expect_fibre_self (Y : Ω → β) (f : Finset Ω → Ω → ℝ) :
    𝔼 ω ∈ s, 𝔼 ω' ∈ s.fibre Y ω, f (s.fibre Y ω) ω' = 𝔼 ω ∈ s, f (s.fibre Y ω) ω := by
  set t := s.fibre Y
  simp only [expect_eq_sum_div_card, sum_div (t _)]
  congr 1
  calc _ = ∑ ω' ∈ s, ∑ ω ∈ t ω', f (t ω) ω' / #(t ω) := sum_comm' (by grind [mem_fibre])
    _ = ∑ ω' ∈ s, ∑ ω ∈ t ω', f (t ω') ω' / #(t ω') := by
        congr! 2 with _ _ _ mem
        rw [show t _ = t _ from fibre_congr (mem_fibre.1 mem).2]
    _ = _ := sum_congr rfl fun _ mem ↦ by simp [t, mul_div_cancel₀, (fibre_nonempty mem).ne_empty]
theorem expect_expect_fibre (Y : Ω → β) (f : Ω → ℝ) :
    𝔼 ω ∈ s, 𝔼 ω' ∈ s.fibre Y ω, f ω' = 𝔼 ω ∈ s, f ω :=
  expect_expect_fibre_self Y fun _ ↦ f
theorem prob_mono (h : ∀ ω ∈ s, E ω → F ω) : s.prob E ≤ s.prob F := by
  classical
  simp only [prob_eq_expect]
  exact expect_le_expect (by grind)
theorem prob_eq_zero_iff : s.prob E = 0 ↔ ∀ ω ∈ s, ¬ E ω := by
  simp +contextual [prob, eq_empty_iff_forall_notMem]
theorem prob_pos {ω : Ω} (hω : ω ∈ s) (hE : E ω) : 0 < s.prob E :=
  prob_nonneg.lt_of_ne' fun zero ↦ prob_eq_zero_iff.1 zero ω hω hE
end Finset
end

section
open Real
open scoped BigOperators
namespace Finset
variable {Ω α β : Type*} (s : Finset Ω)
noncomputable def surprisal (X : Ω → α) (a : α) : ℝ := -log (s.prob (X · = a))
protected noncomputable def entropy (X : Ω → α) : ℝ := 𝔼 ω ∈ s, s.surprisal X (X ω)
noncomputable abbrev condSurprisal (X : Ω → α) (Y : Ω → β) (ω : Ω) : ℝ :=
  (s.fibre Y ω).surprisal X (X ω)
noncomputable def condEntropy (X : Ω → α) (Y : Ω → β) : ℝ := 𝔼 ω ∈ s, s.condSurprisal X Y ω
variable {s} {X : Ω → α} {Y : Ω → β} {E : Ω → Prop} {ω : Ω}
@[simp] theorem surprisal_const (a : α) : s.surprisal (fun _ ↦ a) a = 0 := by simp [surprisal, prob]
theorem surprisal_eq_log_sub (hω : ω ∈ s) : s.surprisal X (X ω) = log #s - log #(s.fibre X ω) := by
  rw [surprisal, prob, ← fibre, log_div, neg_sub]
  · exact mod_cast (fibre_nonempty hω).card_ne_zero
  · exact mod_cast card_ne_zero_of_mem hω
theorem surprisal_le_surprisal (hω : ω ∈ s) (h : ∀ χ ∈ s, X χ = X ω → Y χ = Y ω) :
    s.surprisal Y (Y ω) ≤ s.surprisal X (X ω) :=
  neg_le_neg (log_le_log (prob_pos hω rfl) (prob_mono h))
theorem entropy_le_of_factorsThrough (h : Y.FactorsThrough X) : s.entropy Y ≤ s.entropy X :=
  expect_le_expect fun _ hω ↦ surprisal_le_surprisal hω fun _ _ ↦ (h ·)
theorem sum_prob_eq_one (hs : s.Nonempty) {t : Finset α} (ht : ∀ ω ∈ s, X ω ∈ t) :
    ∑ a ∈ t, s.prob (X · = a) = 1 := by
  simpa [hs] using (expect_comp_eq_sum ht 1).symm
theorem gibbs_inequality (hs : s.Nonempty) {t : Finset α} (ht : ∀ ω ∈ s, X ω ∈ t) (ℓ : α → ℝ) :
    s.entropy X ≤ 𝔼 ω ∈ s, ℓ (X ω) + log (∑ a ∈ t, exp (-ℓ a)) := by
  let p (a : α) := s.prob (X · = a)
  have exp_le := calc exp (s.entropy X - 𝔼 ω ∈ s, ℓ (X ω))
    _ = exp (∑ a ∈ t, p a * (s.surprisal X a - ℓ a)) := by
        rw [← expect_comp_eq_sum ht, expect_sub_distrib, Finset.entropy]
    _ ≤ ∑ a ∈ t, p a * exp (s.surprisal X a - ℓ a) :=
        convexOn_exp.map_sum_le (fun _ _ ↦ prob_nonneg) (sum_prob_eq_one hs ht) (by simp)
    _ ≤ ∑ a ∈ t, exp (-ℓ a) := sum_le_sum fun a _ ↦ by
        grw [le_exp_log (p a), ← exp_add]
        grind [surprisal]
  rwa [← sub_le_iff_le_add', le_log_iff_exp_le ((exp_pos _).trans_le exp_le)]
theorem entropy_le_log_card (hs : s.Nonempty) {t : Finset α} (ht : ∀ ω ∈ s, X ω ∈ t) :
    s.entropy X ≤ log #t := by
  simpa using gibbs_inequality hs ht 0
theorem condEntropy_le_expect {t : β → Finset α} (ht : ∀ ω ∈ s, X ω ∈ t (Y ω)) (ℓ : β → α → ℝ) :
    s.condEntropy X Y ≤ 𝔼 ω ∈ s, (ℓ (Y ω) (X ω) + log (∑ a ∈ t (Y ω), exp (-ℓ (Y ω) a))) :=
  calc s.condEntropy X Y = 𝔼 ω ∈ s, (s.fibre Y ω).entropy X :=
        (expect_expect_fibre_self Y fun t χ ↦ t.surprisal X (X χ)).symm
    _ ≤ 𝔼 ω ∈ s, (𝔼 χ ∈ s.fibre Y ω, ℓ (Y ω) (X χ) + log (∑ a ∈ t (Y ω), exp (-ℓ (Y ω) a))) :=
        expect_le_expect fun ω hω ↦ gibbs_inequality (fibre_nonempty hω) (by grind [mem_fibre]) _
    _ = _ := by
        rw [expect_add_distrib, expect_add_distrib, ← expect_expect_fibre Y fun ω ↦ ℓ (Y ω) (X ω)]
        congr! 4 with ω _ χ hχ
        exact (mem_fibre.1 hχ).2.symm
theorem entropy_prod_eq : s.entropy (fun ω ↦ (X ω, Y ω)) = s.entropy X + s.condEntropy Y X := by
  refine (expect_congr rfl fun ω hω ↦ ?_).trans (expect_add_distrib ..)
  calc _ = log #s - log #((s.fibre X ω).fibre Y ω) := by
        rw [← fibre_prod, ← surprisal_eq_log_sub hω]
    _ = s.surprisal X (X ω) + s.condSurprisal Y X ω := by simp [surprisal_eq_log_sub, hω]
theorem condEntropy_le_entropy : s.condEntropy X Y ≤ s.entropy X := by
  classical
  have weight : ∀ a ∈ s.image X, exp (-s.surprisal X a) = s.prob (X · = a) :=
    forall_mem_image.2 fun ω hω ↦ by rw [surprisal, neg_neg, exp_log (prob_pos hω (by rfl))]
  grw [condEntropy_le_expect (t := fun _ ↦ s.image X) (fun _ ↦ mem_image_of_mem X)
    fun _ ↦ s.surprisal X, sum_congr rfl weight]
  exact expect_le_expect fun ω hω ↦ by simp [sum_prob_eq_one ⟨ω, hω⟩ fun _ ↦ mem_image_of_mem X]
end Finset
end

section
open Function Filter
namespace Discrete
abbrev Site : Type := ℕ+ × ℕ
abbrev Symbol (n : Site) : Type := ZMod n.1
abbrev SampleSpace : Type := ∀ n : Site, Symbol n
abbrev Pattern (I : Finset Site) : Type := ∀ n : I, Symbol n
def pattern (I : Finset Site) (ω : SampleSpace) : Pattern I := fun n => ω n
variable {α β : Type*}
def DependsOnFinite (X : SampleSpace → α) : Prop := ∃ I, X.FactorsThrough (pattern I)
abbrev pair {Ω : Type*} (X : Ω → α) (Y : Ω → β) : Ω → α × β := fun ω => (X ω, Y ω)
variable {X X' : SampleSpace → α} {Y : SampleSpace → β} {I J : Finset Site}
theorem pattern_updateFinset (ω : SampleSpace) (w : Pattern I) :
    pattern I (updateFinset ω I w) = w :=
  restrict_updateFinset ω w
theorem pattern_surjective (I : Finset Site) : Surjective (pattern I) :=
  fun w => ⟨updateFinset 0 I w, pattern_updateFinset 0 w⟩
theorem _root_.Function.FactorsThrough.pattern_mono (hX : X.FactorsThrough (pattern I))
    (le : I ⊆ J) : X.FactorsThrough (pattern J) :=
  fun _ _ agree => hX (funext fun n => congrFun agree ⟨n, le n.2⟩)
def ofPattern (I : Finset Site) : Pattern I → SampleSpace := updateFinset (0 : SampleSpace) I
theorem comp_ofPattern_comp_pattern (hX : X.FactorsThrough (pattern I)) :
    (X ∘ ofPattern I) ∘ pattern I = X :=
  funext fun _ => hX (pattern_updateFinset ..)
theorem DependsOnFinite.eventually_factorsThrough (hX : DependsOnFinite X) :
    ∀ᶠ I in atTop, X.FactorsThrough (pattern I) :=
  hX.elim fun I hI => (eventually_ge_atTop I).mono fun _ => hI.pattern_mono
protected theorem DependsOnFinite.exists_eq_comp_pattern (hX : DependsOnFinite X) :
    ∃ I f, X = f ∘ pattern I :=
  hX.imp fun _ h => ⟨_, (comp_ofPattern_comp_pattern h).symm⟩
theorem DependsOnFinite.eventually_comp_pattern (hX : DependsOnFinite X) :
    ∀ᶠ I in atTop, (X ∘ ofPattern I) ∘ pattern I = X :=
  hX.eventually_factorsThrough.mono fun _ => comp_ofPattern_comp_pattern
theorem dependsOnFinite_pattern (I : Finset Site) : DependsOnFinite (pattern I) := ⟨I, .rfl⟩
theorem dependsOnFinite_apply (n : Site) : DependsOnFinite (· n) :=
  ⟨{n}, fun _ _ agree => congrFun agree ⟨n, by simp⟩⟩
theorem DependsOnFinite.const (a : α) : DependsOnFinite fun _ => a := ⟨∅, fun _ _ _ => rfl⟩
theorem DependsOnFinite.of_factorsThrough (hX : DependsOnFinite X) (h : Y.FactorsThrough X) :
    DependsOnFinite Y := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun _ _ agree => h (hI agree)⟩
theorem DependsOnFinite.comp (hX : DependsOnFinite X) (f : α → β) : DependsOnFinite (f ∘ X) :=
  hX.of_factorsThrough fun _ _ => congrArg f
theorem DependsOnFinite.exists_eq_comp_pattern_and (hX : DependsOnFinite X)
    (hY : DependsOnFinite Y) :
    ∃ I f g, X = f ∘ pattern I ∧ Y = g ∘ pattern I :=
  have ⟨I, left, right⟩ := (hX.eventually_comp_pattern.and hY.eventually_comp_pattern).exists
  ⟨I, _, _, left.symm, right.symm⟩
theorem DependsOnFinite.prodMk (hX : DependsOnFinite X) (hY : DependsOnFinite Y) :
    DependsOnFinite (pair X Y) := by
  obtain ⟨I, f, g, rfl, rfl⟩ := hX.exists_eq_comp_pattern_and hY
  exact (dependsOnFinite_pattern I).comp (pair f g)
theorem DependsOnFinite.add [Add α] (hX : DependsOnFinite X) (hX' : DependsOnFinite X') :
    DependsOnFinite (X + X') :=
  (hX.prodMk hX').comp fun p => p.1 + p.2
theorem DependsOnFinite.finite_range (hX : DependsOnFinite X) : (Set.range X).Finite := by
  obtain ⟨I, f, rfl⟩ := hX.exists_eq_comp_pattern
  exact (Set.finite_range f).subset (Set.range_comp_subset_range _ f)
def extendPerm (I : Finset Site) : Equiv.Perm (Pattern I) →* Equiv.Perm SampleSpace :=
  (Equiv.piEquivPiSubtypeProd (· ∈ I) Symbol).symm.permCongrHom.toMonoidHom.comp <|
    .mk' (·.prodCongr 1) fun _ _ => rfl
theorem extendPerm_apply (e ω) : extendPerm I e ω = updateFinset ω I (e (pattern I ω)) := rfl
theorem pattern_extendPerm (e ω) : pattern I (extendPerm I e ω) = e (pattern I ω) :=
  pattern_updateFinset ..
def localPermsOn (I : Finset Site) : Subgroup (Equiv.Perm SampleSpace) := (extendPerm I).range
theorem apply_eq_of_mem_localPermsOn {g} (hg : g ∈ localPermsOn I) (ω) : ∀ n ∉ I, g ω n = ω n := by
  obtain ⟨e, rfl⟩ := hg
  simp +contextual [extendPerm_apply, updateFinset]
theorem exists_pattern_apply {g} (hg : g ∈ localPermsOn I) :
    ∃ e : Equiv.Perm (Pattern I), ∀ ω, pattern I (g ω) = e (pattern I ω) := by
  obtain ⟨e, rfl⟩ := hg
  exact ⟨e, pattern_extendPerm e⟩
def localPerms : Subgroup (Equiv.Perm SampleSpace) where
  carrier := {g | ∀ᶠ I in atTop, g ∈ localPermsOn I}
  one_mem' := .of_forall fun _ => one_mem _
  mul_mem' hg hk := hg.mp (hk.mono fun _ hk hg => mul_mem hg hk)
  inv_mem' hg := hg.mono fun _ => inv_mem
theorem mem_localPerms {g : Equiv.Perm SampleSpace} (outside : ∀ ω, ∀ n ∉ I, g ω n = ω n)
    (inside : ∀ n ∈ I, DependsOnFinite (g · n)) : g ∈ localPerms := by
  filter_upwards [eventually_ge_atTop I,
    (eventually_all_finset I).2 (inside · · |>.eventually_factorsThrough)] with J le known
  obtain ⟨e, he⟩ : ∃ e, pattern J ∘ g = e ∘ pattern J :=
    (factorsThrough_iff _).1 fun ω ω' agree => funext fun n => by
      by_cases hn : n.1 ∈ I
      · exact known n hn agree
      · simpa [pattern, outside _ n hn] using congrFun agree n
  have onto : Surjective (e ∘ pattern J) := he ▸ (pattern_surjective J).comp g.surjective
  have bijective : Bijective e := onto.of_comp.bijective_of_finite
  refine ⟨.ofBijective e bijective, Equiv.ext fun ω => funext fun n => ?_⟩
  have moved : e (pattern J ω) = pattern J (g ω) := (congrFun he ω).symm
  by_cases hn : n ∈ J
  · simp [extendPerm_apply, moved, updateFinset, pattern, hn]
  · simp [extendPerm_apply, updateFinset, hn, outside ω n (mt (le ·) hn)]
abbrev LocalPerm : Type := localPerms
theorem LocalPerm.eventually_mem_localPermsOn (g : LocalPerm) :
    ∀ᶠ I in atTop, g.1 ∈ localPermsOn I := g.2
theorem exists_localPerm_pattern_eq (e : Equiv.Perm (Pattern I)) :
    ∃ g : LocalPerm, ∀ ω, pattern I (g.1 ω) = e (pattern I ω) :=
  have mem : extendPerm I e ∈ localPerms := mem_localPerms (apply_eq_of_mem_localPermsOn ⟨e, rfl⟩)
    fun n hn => ⟨I, fun _ _ agree => by simp [extendPerm_apply, updateFinset, hn, agree]⟩
  ⟨⟨_, mem⟩, pattern_extendPerm e⟩
instance (I : Finset Site) : Finite ((localPermsOn I).subgroupOf localPerms) :=
  show (Subtype.val ⁻¹' Set.range (extendPerm I) : Set LocalPerm).Finite from
    (Set.finite_range (extendPerm I)).preimage Subtype.val_injective.injOn
variable {g : LocalPerm}
instance : MulAction LocalPerm (SampleSpace → α) := arrowAction
theorem smul_eq_self_of_factorsThrough (h : Y.FactorsThrough X) (hg : g • X = X) : g • Y = Y :=
  funext fun ω => h (congrFun hg ω)
theorem smul_eq_self_of_disjoint (hX : X.FactorsThrough (pattern J)) (hIJ : Disjoint I J)
    (hg : g.1 ∈ localPermsOn I) : g • X = X :=
  funext fun ω => hX <| funext fun n =>
    apply_eq_of_mem_localPermsOn (inv_mem hg) ω n (Finset.disjoint_right.1 hIJ n.2)
theorem factorsThrough_smul (hg : g.1 ∈ localPermsOn I) (hX : X.FactorsThrough (pattern I)) :
    (g • X).FactorsThrough (pattern I) := by
  obtain ⟨e, he⟩ := exists_pattern_apply (inv_mem hg)
  intro ω ω' agree
  have same : pattern I (g.1⁻¹ ω) = pattern I (g.1⁻¹ ω') := by rw [he, he, agree]
  exact hX same
theorem DependsOnFinite.smul (hX : DependsOnFinite X) (g : LocalPerm) :
    DependsOnFinite (g • X) := by
  obtain ⟨I, hI, hg⟩ := (hX.eventually_factorsThrough.and g.eventually_mem_localPermsOn).exists
  exact ⟨I, factorsThrough_smul hg hI⟩
end Discrete
end

section
open Function
namespace Discrete
variable {α β γ δ : Type} {f f' : α → β}
def IsBalanced (f : α → β) : Prop := ∃ (γ : Type) (r : α → γ), Bijective fun a => (f a, r a)
theorem isBalanced_fst : IsBalanced (Prod.fst : α × β → α) := ⟨_, Prod.snd, bijective_id⟩
theorem isBalanced_snd : IsBalanced (Prod.snd : α × β → β) := ⟨_, Prod.fst, Prod.swap_bijective⟩
namespace IsBalanced
theorem of_bijective (hf : Bijective f) : IsBalanced f :=
  ⟨Unit, fun _ => (), (Equiv.prodPUnit β).symm.bijective.comp hf⟩
theorem comp {g : β → γ} : IsBalanced g → IsBalanced f → IsBalanced (g ∘ f) :=
  fun ⟨_, _, hg⟩
    ⟨_, _, hf⟩ => ⟨_, _, (Equiv.prodAssoc ..).bijective.comp ((hg.prodMap bijective_id).comp hf)⟩
theorem prodMap {g : γ → δ} : IsBalanced f → IsBalanced g → IsBalanced (Prod.map f g) :=
  fun ⟨_, _, hf⟩ ⟨_, _, hg⟩ => ⟨_, _, (Equiv.prodProdProdComm ..).bijective.comp (hf.prodMap hg)⟩
theorem piMap {σ : Type} {α β : σ → Type} {f : ∀ i, α i → β i} (hf : ∀ i, IsBalanced (f i)) :
    IsBalanced (Pi.map f) := by
  choose γ r bijective using hf
  exact ⟨_, _, (Equiv.arrowProdEquivProdArrow ..).bijective.comp (.piMap bijective)⟩
theorem surjective [Nonempty α] : IsBalanced f → Surjective f := fun ⟨_, r, hf⟩ =>
  have := Nonempty.map r ‹_›
  Prod.fst_surjective.comp hf.2
theorem of_fibre_equiv (e : ∀ b, {a // f a = b} ≃ γ) : IsBalanced f :=
  ⟨_, _, ((Equiv.sigmaFiberEquiv f).symm.trans (.sigmaEquivProdOfEquiv e)).bijective⟩
theorem of_surjective_addMonoidHom [AddGroup α] [AddGroup β] (f : α →+ β) (hf : Surjective f) :
    IsBalanced f :=
  of_fibre_equiv (f.fiberEquivKerOfSurjective hf)
variable [Finite α] [Nonempty α]
theorem card_preimage (hf : IsBalanced f) (p : β → Prop) :
    Nat.card {a // p (f a)} = Nat.card {b // p b} * (Nat.card α / Nat.card β) := by
  have := Finite.of_surjective f hf.surjective
  have := Nonempty.map f ‹_›
  obtain ⟨γ, r, bijective⟩ := hf
  let e := Equiv.ofBijective _ bijective
  have part : {a // p (f a)} ≃ {b // p b} × γ :=
    (e.subtypeEquiv fun _ => .rfl).trans Equiv.prodSubtypeFstEquivSubtypeProd
  simp [Nat.card_congr part, Nat.card_congr e, Nat.card_pos]
theorem exists_perm (hf : IsBalanced f) (hf' : IsBalanced f') : ∃ e : Equiv.Perm α, f ∘ e = f' :=
  have same (b) : Nat.card {a // f' a = b} = Nat.card {a // f a = b} :=
    (hf'.card_preimage (· = b)).trans (hf.card_preimage (· = b)).symm
  ⟨_, funext (Equiv.ofFiberEquiv_map fun b => (Finite.card_eq.1 (same b)).some)⟩
theorem of_comp {g : β → γ} (h : IsBalanced (g ∘ f)) (hf : IsBalanced f) : IsBalanced g := by
  have := Finite.of_surjective f hf.surjective
  let k := Nat.card α / Nat.card β
  have ne : k ≠ 0 := fun zero => by simpa [k, zero, Nat.card_pos.ne'] using hf.card_preimage ⊤
  have fibre (c) : Nat.card {b // g b = c} * k = Nat.card α / Nat.card γ := by
    simpa [k, ← hf.card_preimage] using h.card_preimage (· = c)
  exact of_fibre_equiv fun c => Finite.equivFinOfCardEq (Nat.eq_div_of_mul_eq_left ne (fibre c))
end IsBalanced
theorem isBalanced_id : IsBalanced (id : α → α) := .of_bijective bijective_id
theorem isBalanced_restrict {σ τ : Type} {α : σ → Type} {i : τ → σ} (hi : Injective i) :
    IsBalanced fun (a : ∀ s, α s) t => a (i t) := by
  classical
  exact (IsBalanced.of_bijective
    (Equiv.piCongrLeft (fun s : Set.range i => α s) (.ofInjective i hi)).symm.bijective).comp
    ⟨_, _, (Equiv.piEquivPiSubtypeProd (· ∈ Set.range i) α).bijective⟩
theorem isBalanced_eval {σ : Type} {α : σ → Type} (s : σ) : IsBalanced fun a : ∀ s, α s => a s := by
  classical exact ⟨_, _, (Equiv.piSplitAt s α).bijective⟩
theorem bijective_shear [AddGroup α] (κ : β → α) : Bijective fun q : α × β => (q.1 + κ q.2, q.2) :=
  (Equiv.prodCongrLeft fun b => .addRight (κ b)).bijective
end Discrete
end

section
open Function Filter
namespace Discrete
variable {α β γ δ σ τ : Type} {I J : Finset Site}
theorem factorsThrough_pair_left (Z : SampleSpace → α) (Z' : SampleSpace → β) :
    Z.FactorsThrough (pair Z Z') := fun _ _ h => congrArg Prod.fst h
theorem factorsThrough_pair_right (Z : SampleSpace → α) (Z' : SampleSpace → β) :
    Z'.FactorsThrough (pair Z Z') := fun _ _ h => congrArg Prod.snd h
def Uniform (E : SampleSpace → α) : Prop := ∃ I π, IsBalanced π ∧ E = π ∘ pattern I
variable {E E₁ E₂ : SampleSpace → α} {E' : SampleSpace → β}
theorem uniform_pattern (I : Finset Site) : Uniform (pattern I) := ⟨I, id, isBalanced_id, rfl⟩
namespace Uniform
theorem nonempty (_ : Uniform E) : Nonempty α := ⟨E 0⟩
section
variable (h : Uniform E)
include h
theorem comp {f : α → β} (hf : IsBalanced f) : Uniform (f ∘ E) :=
  have ⟨I, _, hπ, eq⟩ := h
  ⟨I, _, hf.comp hπ, congrArg (f ∘ ·) eq⟩
theorem comp_equiv {F : Type} [EquivLike F α β] (e : F) : Uniform (e ∘ E) :=
  h.comp (.of_bijective (EquivLike.bijective e))
theorem dependsOnFinite : DependsOnFinite E :=
  h.elim fun I ⟨π, _, eq⟩ => eq ▸ (dependsOnFinite_pattern I).comp π
theorem surjective : Surjective E :=
  h.elim fun I ⟨_, hπ, eq⟩ => eq ▸ hπ.surjective.comp (pattern_surjective I)
theorem finite : Finite α := h.elim fun _ ⟨π, hπ, _⟩ => Finite.of_surjective π hπ.surjective
theorem eventually_exists_eq_comp_pattern :
    ∀ᶠ J in atTop, ∃ π, IsBalanced π ∧ E = π ∘ pattern J := by
  obtain ⟨I, π, hπ, rfl⟩ := h
  filter_upwards [eventually_ge_atTop I] with J le
  exact ⟨_, hπ.comp
    (isBalanced_restrict (α := fun n : J => Symbol n) (Set.inclusion_injective le)), rfl⟩
theorem isBalanced_of_comp {f : α → β} (hf : Uniform (f ∘ E)) : IsBalanced f := by
  obtain ⟨I, ⟨π, hπ, rfl⟩, π', hπ', eq⟩ :=
    (h.eventually_exists_eq_comp_pattern.and hf.eventually_exists_eq_comp_pattern).exists
  obtain rfl : f ∘ π = π' := (pattern_surjective I).injective_comp_right eq
  exact hπ'.of_comp hπ
theorem smul (g : LocalPerm) : Uniform (g • E) := by
  obtain ⟨I, hg, π, hπ, rfl⟩ :=
    (g⁻¹.eventually_mem_localPermsOn.and h.eventually_exists_eq_comp_pattern).exists
  obtain ⟨e, he⟩ := exists_pattern_apply hg
  exact ⟨I, π ∘ e, hπ.comp (.of_bijective e.bijective), funext fun ω => congrArg π (he ω)⟩
end
theorem exists_smul_eq (h₁ : Uniform E₁) (h₂ : Uniform E₂) : ∃ g : LocalPerm, g • E₁ = E₂ := by
  obtain ⟨I, ⟨π₁, hπ₁, rfl⟩, π₂, hπ₂, rfl⟩ :=
    (h₁.eventually_exists_eq_comp_pattern.and h₂.eventually_exists_eq_comp_pattern).exists
  obtain ⟨e, rfl⟩ := hπ₁.exists_perm hπ₂
  obtain ⟨g, acts⟩ := exists_localPerm_pattern_eq e
  exact ⟨g⁻¹, funext fun ω => congrArg π₁ (acts ω)⟩
theorem exists_smul_eq_and {D' : SampleSpace → β} (h₁ : Uniform (pair E₁ E'))
    (h₂ : Uniform (pair E₂ D')) : ∃ g : LocalPerm, g • E₁ = E₂ ∧ g • E' = D' :=
  (h₁.exists_smul_eq h₂).imp fun _ eq => ⟨congrArg (Prod.fst ∘ ·) eq, congrArg (Prod.snd ∘ ·) eq⟩
theorem fst (h : Uniform (pair E E')) : Uniform E := h.comp isBalanced_fst
theorem snd (h : Uniform (pair E E')) : Uniform E' := h.comp isBalanced_snd
theorem swap (h : Uniform (pair E E')) : Uniform (pair E' E) :=
  h.comp (.of_bijective Prod.swap_bijective)
theorem shear [AddGroup α] (h : Uniform (pair E E')) (κ : β → α) : Uniform (pair (E + κ ∘ E') E') :=
  h.comp (.of_bijective (bijective_shear κ))
variable {α : σ → Type} {E : SampleSpace → ∀ i, α i} (h : Uniform E)
include h
theorem subfamily {i : τ → σ} (hi : Injective i) : Uniform fun ω t => E ω (i t) :=
  h.comp (isBalanced_restrict hi)
theorem apply (i : σ) : Uniform (E · i) := h.comp (isBalanced_eval i)
theorem splitAt (i : σ) : Uniform (pair (E · i) fun ω (j : {j // j ≠ i}) => E ω j) := by
  classical exact h.comp_equiv (Equiv.piSplitAt i α)
end Uniform
variable (α) in
theorem exists_uniform_ker_eq_ker_pattern [Finite α] [Nonempty α] (I : Finset Site) :
    ∃ J, Disjoint J I ∧ ∃ E : SampleSpace → α, Uniform E ∧ Setoid.ker E = .ker (pattern J) := by
  obtain ⟨l, hl⟩ := (I.image Prod.snd).exists_notMem
  let J : Finset Site := {(⟨Nat.card α, Nat.card_pos⟩, l)}
  obtain ⟨e⟩ : Nonempty (Pattern J ≃ α) := Finite.card_eq.1 (by simp [J])
  exact ⟨J, by grind [Finset.disjoint_left], _, (uniform_pattern J).comp_equiv e,
    Setoid.ext fun _ _ => e.injective.eq_iff⟩
theorem Uniform.exists_ker_eq_ker_smul (h : Uniform E) :
    ∃ (g : LocalPerm) (I : Finset Site), Setoid.ker E = Setoid.ker (g • pattern I) := by
  obtain ⟨_, _⟩ := And.intro h.finite h.nonempty
  obtain ⟨I, -, W, hW, reads⟩ := exists_uniform_ker_eq_ker_pattern α ∅
  obtain ⟨g, rfl⟩ := hW.exists_smul_eq h
  exact ⟨g, I, Setoid.ext fun _ _ => Setoid.ext_iff.1 reads _ _⟩
variable {Z : SampleSpace → α} {Z' : SampleSpace → β} {Y : SampleSpace → γ} {Y' : SampleSpace → δ}
def Independent (Z : SampleSpace → α) (Z' : SampleSpace → β) : Prop :=
  ∃ (γ δ : Type) (E : SampleSpace → γ) (E' : SampleSpace → δ) (f : γ → α) (f' : δ → β),
    Uniform (pair E E') ∧ Z = f ∘ E ∧ Z' = f' ∘ E'
theorem Uniform.independent (h : Uniform (pair E E')) : Independent E E' :=
  ⟨_, _, E, E', id, id, h, rfl, rfl⟩
theorem Independent.uniform_pair (h : Independent E E') (hE : Uniform E) (hE' : Uniform E') :
    Uniform (pair E E') := by
  obtain ⟨_, _, A, A', f, f', both, rfl, rfl⟩ := h
  exact both.comp ((both.fst.isBalanced_of_comp hE).prodMap (both.snd.isBalanced_of_comp hE'))
theorem Independent.comp (h : Independent Z Z') (g : α → γ) (g' : β → δ) :
    Independent (g ∘ Z) (g' ∘ Z') := by
  obtain ⟨_, _, E, E', f, f', both, rfl, rfl⟩ := h
  exact ⟨_, _, E, E', g ∘ f, g' ∘ f', both, rfl, rfl⟩
theorem Independent.mono (h : Independent Z Z') (hY : Y.FactorsThrough Z)
    (hY' : Y'.FactorsThrough Z') : Independent Y Y' := by
  rw [← hY.extend_comp fun _ => Y 0, ← hY'.extend_comp fun _ => Y' 0]
  exact h.comp _ _
theorem independent_pattern (disjoint : Disjoint I J) : Independent (pattern I) (pattern J) :=
  Uniform.independent <| (uniform_pattern _).comp_equiv (Equiv.piFinsetUnion Symbol disjoint).symm
theorem DependsOnFinite.independent_unit (hZ : DependsOnFinite Z) : Independent Z fun _ => () :=
  hZ.elim fun I hI =>
    (independent_pattern (Finset.disjoint_empty_right I)).mono hI fun _ _ _ => rfl
variable (α) in
theorem DependsOnFinite.exists_uniform_independent [Finite α] [Nonempty α]
    (hY : DependsOnFinite Y) :
    ∃ E : SampleSpace → α, Uniform E ∧ Independent E Y :=
  have ⟨I, hI⟩ := hY
  have ⟨_, fresh, E, hE, reads⟩ := exists_uniform_ker_eq_ker_pattern α I
  ⟨E, hE, (independent_pattern fresh).mono reads.ge hI⟩
variable (α) in
theorem Uniform.exists_uniform_pair [Finite α] [Nonempty α] (h : Uniform E') :
    ∃ E : SampleSpace → α, Uniform (pair E E') :=
  have ⟨E, hE, fresh⟩ := h.dependsOnFinite.exists_uniform_independent α
  ⟨E, fresh.uniform_pair hE h⟩
namespace Independent
theorem symm : Independent Z Z' → Independent Z' Z :=
  fun ⟨_, _, _, _, _, _, both, left, right⟩ => ⟨_, _, _, _, _, _, both.swap, right, left⟩
theorem left : Independent Z Z' → DependsOnFinite Z :=
  fun ⟨_, _, _, _, f, _, both, left, _⟩ => left ▸ both.fst.dependsOnFinite.comp f
theorem right (h : Independent Z Z') : DependsOnFinite Z' := h.symm.left
theorem comp_left (h : Independent Z Z') (f : α → γ) : Independent (f ∘ Z) Z' := h.comp f id
theorem of_pair_left (h : Independent Z (pair Y Y')) : Independent Z Y := h.comp id Prod.fst
theorem of_pair_right (h : Independent Z (pair Y Y')) : Independent Z Y' := h.comp id Prod.snd
theorem exists_fixing_factorsThrough (h : Independent Z Z') (I : Finset Site) :
    ∃ g : LocalPerm, g • Z = Z ∧
      ∃ J, Disjoint I J ∧ (g • Z').FactorsThrough (pattern J) := by
  obtain ⟨_, γ, E, E', f, f', both, rfl, rfl⟩ := h
  obtain ⟨K, hK⟩ := both.fst.dependsOnFinite
  obtain ⟨_, _⟩ := And.intro both.snd.finite both.snd.nonempty
  obtain ⟨J, fresh, W, hW, reads⟩ := exists_uniform_ker_eq_ker_pattern γ (I ∪ K)
  obtain ⟨hJI, hJK⟩ : Disjoint J I ∧ Disjoint J K := Finset.disjoint_union_right.1 fresh
  have target : Uniform (pair E W) :=
    ((independent_pattern hJK.symm).mono hK reads.ge).uniform_pair both.fst hW
  obtain ⟨g, fixes, rfl⟩ := both.exists_smul_eq_and target
  exact ⟨g, congrArg (f ∘ ·) fixes, J, hJI.symm, fun _ _ agree => congrArg f' (reads.ge agree)⟩
end Independent
namespace Uniform
theorem exists_eq_comp_of_independent (h : Uniform E) (hY : Independent E Y) :
    ∃ (δ : Type) (T : SampleSpace → δ) (f : δ → γ), Uniform (pair E T) ∧ Y = f ∘ T := by
  obtain ⟨_, δ, _, T, _, f, both, rfl, eq⟩ := hY
  exact ⟨δ, T, f, (both.independent.comp_left _).uniform_pair h both.snd, eq⟩
theorem add_comp_and_independent [AddGroup α] (h : Uniform E) (hY : Independent E Y) (κ : γ → α) :
    Uniform (E + κ ∘ Y) ∧ Independent (E + κ ∘ Y) Y := by
  obtain ⟨_, T, f, joint, rfl⟩ := h.exists_eq_comp_of_independent hY
  have sheared : Uniform (pair (E + κ ∘ f ∘ T) T) := joint.shear (κ ∘ f)
  exact ⟨sheared.fst, sheared.independent.comp id f⟩
theorem independent_pair (h : Uniform (pair E E')) (hY : Independent (pair E E') Y) :
    Independent E (pair Y E') := by
  obtain ⟨_, T, f, joint, rfl⟩ := h.exists_eq_comp_of_independent hY
  have regrouped : Uniform (pair E (pair E' T)) := joint.comp_equiv (Equiv.prodAssoc ..)
  exact regrouped.independent.comp id fun p => (f p.2, p.1)
section Tuple
variable {α : σ → Type} {E : SampleSpace → ∀ i, α i} (h : Uniform E)
include h
theorem independent_of_notMem {s : Finset σ} {i : σ} (hi : i ∉ s) :
    Independent (E · i) fun ω (j : s) => E ω j :=
  (h.splitAt i).independent.comp id fun x (j : s) => x ⟨j, ne_of_mem_of_not_mem j.2 hi⟩
end Tuple
open QuotientAddGroup
variable [AddCommGroup α]
theorem add_of_uniform_mk {H : AddSubgroup α} {U : SampleSpace → H} {T : SampleSpace → α}
    (h : Uniform U) (hT : Independent U T) (low : Uniform (mk' H ∘ T)) :
    Uniform (T + Subtype.val ∘ U) := by
  let high (a : α) : H := ⟨-(a : α ⧸ H).out + a, QuotientAddGroup.eq.1 (out_eq' _)⟩
  have digits : Bijective fun p : H × α ⧸ H => p.2.out + p.1 :=
    bijective_iff_has_inverse.2
      ⟨fun a => (high a, a), fun p => by simp [high], fun a => by simp [high]⟩
  obtain ⟨uniform, indep⟩ := h.add_comp_and_independent hT high
  have joint : Uniform (pair (U + high ∘ T) (mk' H ∘ T)) :=
    (indep.comp id _).uniform_pair uniform low
  convert joint.comp (.of_bijective digits) using 1
  funext ω
  simp [high]
  abel
theorem exists_mk_eq {Λ Λ' : AddSubgroup α} (h : Uniform (mk' (Λ ⊓ Λ') ∘ Z)) :
    ∃ (τ : Type) (U : SampleSpace → τ), Uniform (pair U (mk' Λ' ∘ Z)) ∧
      Setoid.ker (pair (mk' (Λ ⊔ Λ') ∘ Z) U) = Setoid.ker (mk' Λ ∘ Z) := by
  let p := map Λ (Λ ⊔ Λ') (.id α) le_sup_left
  obtain ⟨τ, r, bijective⟩ : ∃ (τ : Type) (r : α ⧸ Λ → τ), Bijective fun c => (p c, r c) :=
    IsBalanced.of_surjective_addMonoidHom p (.of_comp (g := mk) mk_surjective)
  have eq_iff (x y : α) : (x : α ⧸ Λ) = y ↔ (x : α ⧸ Λ ⊔ Λ') = y ∧ r x = r y :=
    bijective.1.eq_iff.symm.trans Prod.ext_iff
  let ψ (c : α ⧸ Λ ⊓ Λ') := (r (map _ Λ (.id α) inf_le_left c), map _ Λ' (.id α) inf_le_right c)
  have ψ_eq (x : α) : ψ x = (r x, ↑x) := rfl
  have injective : Injective ψ := mk_surjective.forall₂.2 fun x y same => by
    rw [ψ_eq, ψ_eq, Prod.mk.injEq, QuotientAddGroup.eq] at same
    obtain ⟨same_r, mem : -x + y ∈ Λ'⟩ := same
    have left : (x : α ⧸ Λ) = y :=
      (eq_iff x y).2 ⟨QuotientAddGroup.eq.2 (AddSubgroup.mem_sup_right mem), same_r⟩
    exact QuotientAddGroup.eq.2 ⟨QuotientAddGroup.eq.1 left, mem⟩
  have onto : Surjective ψ := fun (u, y) => by
    obtain ⟨y, rfl⟩ := mk_surjective y
    obtain ⟨x, hx⟩ := bijective.2.comp mk_surjective (y, u)
    obtain ⟨agree : (x : α ⧸ Λ ⊔ Λ') = y, rfl⟩ := Prod.mk.inj hx
    obtain ⟨v, hv, v', hv', sum : v + v' = -x + y⟩ :=
      AddSubgroup.mem_sup.1 (QuotientAddGroup.eq.1 agree)
    have right : (↑(x + v) : α ⧸ Λ') = y :=
      QuotientAddGroup.eq.2 (by simpa [add_assoc, ← sum] using hv')
    exact ⟨↑(x + v), by rw [ψ_eq, mk_add_of_mem x hv, right]⟩
  refine ⟨τ, r ∘ mk' Λ ∘ Z, h.comp (.of_bijective ⟨injective, onto⟩), Setoid.ext fun _ _ => ?_⟩
  exact Prod.ext_iff.trans (eq_iff ..).symm
end Uniform
end Discrete
end

section
open Function Filter Real Finset
open scoped BigOperators
namespace Discrete
variable {Γ Δ α β : Type} [Fintype Γ] [Fintype Δ]
theorem IsBalanced.expect_comp [Nonempty Γ] {f : Γ → Δ} (hf : IsBalanced f) (φ : Δ → ℝ) :
    𝔼 x, φ (f x) = 𝔼 y, φ y := by
  obtain ⟨γ, r, bijective⟩ := hf
  have : Nonempty Δ := .map f ‹_›
  have : Nonempty γ := .map r ‹_›
  have := Finite.of_surjective r (Prod.snd_surjective.comp bijective.2)
  have := Fintype.ofFinite γ
  calc 𝔼 x, φ (f x) = 𝔼 p : Δ × γ, φ p.1 := Fintype.expect_bijective _ bijective _ _ fun _ ↦ rfl
    _ = 𝔼 y, φ y := by simp [← univ_product_univ, expect_product]
theorem IsBalanced.prob_comp [Nonempty Γ] {f : Γ → Δ} (hf : IsBalanced f) (p : Δ → Prop) :
    univ.prob (p <| f ·) = univ.prob p := by
  classical simpa only [prob_eq_expect] using hf.expect_comp (if p · then 1 else 0)
theorem IsBalanced.entropy_comp [Nonempty Γ] {f : Γ → Δ} (hf : IsBalanced f) (κ : Δ → α) :
    univ.entropy (κ ∘ f) = univ.entropy κ := by
  simp only [Finset.entropy, surprisal, ← hf.expect_comp, ← hf.prob_comp, comp_apply]
theorem entropy_le_of_expect_abs_le [Nonempty Γ] {κ : Γ → Δ → ℤ} {b s : ℝ} (pos : 0 < s)
    (le : ∀ i, 𝔼 x, |(κ x i : ℝ)| ≤ b) :
    univ.entropy κ ≤ Fintype.card Δ * (log (1 + 2 / s) + s * b) := by
  classical
  let ℓ (z : ℤ) := s * |(z : ℝ)|
  let t := insert 0 (univ.image (uncurry κ))
  have total : ∑ z ∈ t, exp (-ℓ z) ≤ 1 + 2 / s := by
    simpa [ℓ, ← exp_nat_mul, mul_comm] using sum_exp_neg_pow_natAbs_le pos t
  calc univ.entropy κ ≤ 𝔼 x, ∑ i, ℓ (κ x i) + log (∏ _ : Δ, ∑ z ∈ t, exp (-ℓ z)) := by
        grw [gibbs_inequality univ_nonempty (t := Fintype.piFinset fun _ => t)
          (by simp [t]) fun a => ∑ i, ℓ (a i)]
        simp only [← sum_neg_distrib, exp_sum, prod_univ_sum, le_rfl]
    _ = ∑ i, (log (∑ z ∈ t, exp (-ℓ z)) + s * 𝔼 x, |(κ x i : ℝ)|) := by
        simp [ℓ, expect_sum_comm, mul_expect, sum_add_distrib, add_comm]
    _ ≤ _ := by grw [le, total, sum_const, card_univ, nsmul_eq_mul]
noncomputable def entropy (X : SampleSpace → α) : ℝ :=
  limUnder atTop fun I => univ.entropy (X ∘ ofPattern I)
variable {X : SampleSpace → α} {Y : SampleSpace → β} {T : SampleSpace → Γ}
theorem Uniform.entropy_comp (hT : Uniform T) (κ : Γ → α) : entropy (κ ∘ T) = univ.entropy κ := by
  refine (tendsto_const_nhds.congr' (hT.eventually_exists_eq_comp_pattern.mono ?_)).limUnder_eq
  rintro I ⟨f, hf, rfl⟩
  simp only [← hf.entropy_comp κ, comp_def, ofPattern, pattern_updateFinset]
theorem entropy_pair_le (hX : DependsOnFinite X) (hY : DependsOnFinite Y) :
    entropy (pair X Y) ≤ entropy X + entropy Y := by
  obtain ⟨I, f, g, rfl, rfl⟩ := hX.exists_eq_comp_pattern_and hY
  calc _ = univ.entropy fun w => (f w, g w) := (uniform_pattern I).entropy_comp fun w => (f w, g w)
    _ ≤ univ.entropy f + univ.entropy g := by grw [entropy_prod_eq, condEntropy_le_entropy]
    _ = _ := by simp only [(uniform_pattern I).entropy_comp]
end Discrete
end

section
open Function Discrete Module Filter
noncomputable section
namespace LatticeBox
variable {Λ δ α β : Type} [AddCommGroup Λ] [Fintype δ] (ω : Basis δ ℤ Λ)
def coordMod (q : ℕ) : Λ →+ δ → ZMod q :=
  ((Int.castAddHom _).compLeft δ).comp ω.equivFun.toAddMonoidHom
def boxRep {q : ℕ} (y : δ → ZMod q) : Λ := ω.equivFun.symm fun i => (y i).cast
def boxDiv (q : ℕ) (x : Λ) : Λ := ω.equivFun.symm fun i => ω.repr x i / q
structure UniformMod (m : ℕ) (V : SampleSpace → Λ) (Z : SampleSpace → β := by exact fun _ => ()) :
    Prop where
  dependsOnFinite : DependsOnFinite V
  uniform_comp {G : Type} [AddCommGroup G] (π : Λ →+ G) (onto : Surjective π)
    (kills : ∀ x, π (m • x) = 0) : Uniform (π ∘ V) ∧ Independent (π ∘ V) Z
section Arithmetic
variable (q : ℕ) (x y : Λ)
@[simp] theorem repr_boxRep (y : δ → ZMod q) (i : δ) : ω.repr (boxRep ω y) i = (y i).cast :=
  ω.coord_equivFun_symm i _
@[simp] theorem repr_boxDiv (i : δ) : ω.repr (boxDiv ω q x) i = ω.repr x i / q :=
  ω.coord_equivFun_symm i _
theorem boxRep_add_smul_boxDiv : boxRep ω (coordMod ω q x) + q • boxDiv ω q x = x :=
  ω.ext_elem fun i => by simp [coordMod, ZMod.coe_intCast, Int.emod_add_mul_ediv]
theorem boxRep_add_smul_boxDiv_comp (V : α → Λ) :
    boxRep ω ∘ coordMod ω q ∘ V + q • (boxDiv ω q ∘ V) = V :=
  funext fun o => boxRep_add_smul_boxDiv ω q (V o)
@[simp] theorem coordMod_boxRep (y : δ → ZMod q) : coordMod ω q (boxRep ω y) = y :=
  funext fun i => by simp [coordMod]
theorem coordMod_surjective : Surjective (coordMod ω q) :=
  RightInverse.surjective (coordMod_boxRep ω q)
theorem coordMod_smul_self : coordMod ω q (q • x) = 0 := funext fun i => by simp [coordMod]
variable {q}
theorem repr_boxRep_mem [NeZero q] (y : δ → ZMod q) (i : δ) :
    ω.repr (boxRep ω y) i ∈ Set.Ico (0 : ℤ) q := by
  simpa [← ZMod.natCast_val] using (y i).val_lt
variable {ω x} in
theorem coordMod_eq_zero_iff : coordMod ω q x = 0 ↔ ∃ y, x = q • y :=
  ⟨fun zero => ⟨_, by simpa [zero, boxRep] using (boxRep_add_smul_boxDiv ω q x).symm⟩,
    fun ⟨_, eq⟩ => eq ▸ coordMod_smul_self ..⟩
end Arithmetic
variable {ω} {m q q' : ℕ} {U V T : SampleSpace → Λ} {Z : SampleSpace → β} {Z' : SampleSpace → α}
namespace UniformMod
variable {Λ' G : Type} [AddCommGroup Λ'] [AddCommGroup G]
section
variable (h : UniformMod m V Z)
include h
theorem uniform : Uniform (coordMod ω m ∘ V) :=
  (h.uniform_comp _ (coordMod_surjective ω m) (coordMod_smul_self ω m)).1
theorem independent : Independent (coordMod ω m ∘ V) Z :=
  (h.uniform_comp _ (coordMod_surjective ω m) (coordMod_smul_self ω m)).2
theorem dependsOnFinite_right : DependsOnFinite Z :=
  (h.uniform_comp (G := Unit) 0 (surjective_to_subsingleton _) fun _ => rfl).2.right
theorem of_independent (indep : Independent V Z') : UniformMod m V Z' :=
  ⟨h.dependsOnFinite, fun π onto kills => ⟨(h.uniform_comp π onto kills).1, indep.comp_left π⟩⟩
theorem unconditional : UniformMod m V := h.of_independent h.dependsOnFinite.independent_unit
theorem uniform_comp_pair {U : SampleSpace → Λ'} (hU : UniformMod q U V) {π : Λ × Λ' →+ G}
    (onto : Surjective π) (left : ∀ x, ∃ y, (m • x, y) ∈ π.ker) (right : ∀ y, (0, q • y) ∈ π.ker) :
    Uniform (π ∘ pair V U) := by
  obtain ⟨f, g, rfl⟩ : ∃ f g, π = .coprod f g := ⟨_, _, π.coprod_unique.symm⟩
  let φ := QuotientAddGroup.mk' g.range
  have same (x y) : φ (f x) = φ (f.coprod g (x, y)) := by simp [φ]
  obtain ⟨second, indep⟩ : Uniform (g.rangeRestrict ∘ U) ∧ Independent (g.rangeRestrict ∘ U) V :=
    hU.uniform_comp _ g.rangeRestrict_surjective fun y => Subtype.ext (by simpa using right y)
  have covers : Surjective (φ.comp f) :=
    ((QuotientAddGroup.mk'_surjective _).comp onto).forall.2 fun x => ⟨x.1, same ..⟩
  have kills (x) : φ (f (m • x)) = 0 := by
    obtain ⟨y, mem⟩ := left x
    rw [same _ y, AddMonoidHom.mem_ker.1 mem, map_zero]
  have first : Uniform (φ ∘ f ∘ V) := (h.uniform_comp _ covers kills).1
  exact second.add_of_uniform_mk (indep.comp id f) first
theorem mono (hq : q ∣ m) : UniformMod q V Z := by
  obtain ⟨k, rfl⟩ := hq
  exact ⟨h.dependsOnFinite, fun π onto kills =>
    h.uniform_comp π onto fun x => by simp [mul_smul, kills]⟩
theorem add (hT : T.FactorsThrough Z) : UniformMod m (V + T) Z := by
  obtain ⟨t, rfl⟩ := (factorsThrough_iff T).1 hT
  refine ⟨h.dependsOnFinite.add (h.dependsOnFinite_right.comp t), fun π onto kills => ?_⟩
  obtain ⟨uniform, indep⟩ := h.uniform_comp π onto kills
  simpa only [map_comp_add] using! uniform.add_comp_and_independent indep (π ∘ t)
end
variable {U : SampleSpace → Λ'} (h : UniformMod m (pair V U) Z)
include h
end UniformMod
variable (ω) in
theorem uniformMod_boxRep {E : SampleSpace → δ → ZMod q} (hE : Uniform E)
    (indep : Independent E Z) : UniformMod q (boxRep ω ∘ E) Z := by
  refine ⟨hE.dependsOnFinite.comp _, fun π onto kills => ⟨?_, indep.comp_left (π ∘ boxRep ω)⟩⟩
  have ker : (coordMod ω q).ker ≤ π.ker := fun _ zero =>
    have ⟨y, eq⟩ := coordMod_eq_zero_iff.1 zero
    eq ▸ kills y
  obtain ⟨φ, rfl⟩ : ∃ φ : _ →+ _, φ.comp (coordMod ω q) = π :=
    ⟨(coordMod ω q).liftOfSurjective (coordMod_surjective ω q) ⟨π, ker⟩, by simp⟩
  simpa [comp_def] using
    hE.comp (.of_surjective_addMonoidHom φ (.of_comp (g := coordMod ω q) onto))
variable (m) in
theorem _root_.Discrete.DependsOnFinite.exists_uniformMod [NeZero m] (hZ : DependsOnFinite Z)
    (ω : Basis δ ℤ Λ) :
    ∃ U : SampleSpace → Λ, UniformMod m U Z ∧ Independent U Z :=
  have ⟨_, hE, fresh⟩ := hZ.exists_uniform_independent (δ → ZMod m)
  ⟨_, uniformMod_boxRep ω hE fresh, fresh.comp_left _⟩
section Norm
variable (ω) in
def CoordLE (V : α → Λ) (B : ℕ) : Prop := ∀ o i, |ω.repr (V o) i| ≤ B
variable {D : α → Λ} {B B' : ℕ}
omit [Fintype δ] in
theorem CoordLE.mono (h : CoordLE ω D B) (le : B ≤ B') : CoordLE ω D B' :=
  fun o i => by grw [h o i, le]
omit [Fintype δ] in
theorem CoordLE.nsmul (h : CoordLE ω D B) (q : ℕ) : CoordLE ω (q • D) (q * B) :=
  fun o i => by simpa [abs_mul] using mul_le_mul_of_nonneg_left (h o i) q.cast_nonneg
variable (ω)
theorem exists_coordLE (finite : (Set.range D).Finite) : ∃ B, CoordLE ω D B := by
  obtain ⟨B, le⟩ := (finite.image2 (fun x i => (ω.repr x i).natAbs) Set.finite_univ).bddAbove
  exact ⟨B, fun o i => by simpa [← Int.ofNat_le] using le ⟨_, ⟨o, rfl⟩, i, trivial, rfl⟩⟩
theorem exists_coordLE_comp (f : Λ →+ Λ) :
    ∃ C, ∀ {D : α → Λ} {B}, CoordLE ω D B → CoordLE ω (f ∘ D) (C * B) := by
  obtain ⟨C, bounded⟩ := exists_coordLE ω (Set.finite_range (f <| ω ·))
  refine ⟨Fintype.card δ * C, fun {D B} h o i => ?_⟩
  calc |ω.repr (f (D o)) i| = |∑ j, ω.repr (D o) j * ω.repr (f (ω j)) i| := by
        conv_lhs => rw [← ω.sum_repr (D o)]
        simp [-Basis.sum_repr]
    _ ≤ ∑ _ : δ, (B * C : ℤ) := by grw [Finset.abs_sum_le_sum_abs, (abs_mul ..).le, bounded _, h o]
    _ = _ := by simp [mul_assoc, mul_comm (B : ℤ)]
structure FillsBox (q B : ℕ) (V : SampleSpace → Λ) : Prop extends UniformMod q V where
  near : ∀ o i, ω.repr (V o) i ∈ Set.Ico (-B : ℤ) (q + B)
theorem fillsBox_boxRep [NeZero q] {E : SampleSpace → δ → ZMod q} (hE : Uniform E) :
    FillsBox ω q 0 (boxRep ω ∘ E) where
  toUniformMod := uniformMod_boxRep ω hE hE.dependsOnFinite.independent_unit
  near o := by simpa using repr_boxRep_mem ω (E o)
variable {ω}
section
omit [Fintype δ]
theorem FillsBox.add (h : FillsBox ω q B V) (indep : Independent V T) (short : CoordLE ω T B') :
    FillsBox ω q (B' + B) (V + T) where
  toUniformMod := ((h.of_independent indep).add .rfl).unconditional
  near o i := by simpa using by grind [h.near o i, short o i]
theorem FillsBox.mono (h : FillsBox ω q B V) (le : B ≤ B') : FillsBox ω q B' V :=
  { h with near o i := by grind [h.near o i] }
theorem FillsBox.coordLE (h : FillsBox ω q B V) : CoordLE ω V (q + B) :=
  fun o i => by grind [h.near o i]
end
open Finset in
open scoped BigOperators in
theorem expect_abs_ediv_le [NeZero q] [Fintype α] [Nonempty α] {s : α → ℤ}
    (balanced : IsBalanced fun w => (s w : ZMod q)) (near : ∀ w, s w ∈ Set.Ico (-B : ℤ) (q + B))
    (le : B ≤ q) : 𝔼 w, |((s w / q : ℤ) : ℝ)| ≤ 2 * B / q := by
  let edge : Finset (ZMod q) := (Ico (-B : ℤ) B).image Int.cast
  have values (w) : |s w / q| ≤ if (s w : ZMod q) ∈ edge then 1 else 0 := by
    have pos : (0 : ℤ) < q := mod_cast NeZero.pos _
    have lower : s w ∈ Ico (-B : ℤ) B → (s w : ZMod q) ∈ edge := mem_image_of_mem _
    have upper : s w - q ∈ Ico (-B : ℤ) B → (s w : ZMod q) ∈ edge :=
      fun mem => mem_image.2 ⟨_, mem, by simp⟩
    rw [abs_le, Int.le_ediv_iff_mul_le pos, Int.ediv_le_iff_le_mul pos]
    grind [near w]
  calc _ ≤ univ.prob (· ∈ edge) := by
        rw [← balanced.prob_comp, prob_eq_expect]
        exact expect_le_expect fun w _ => mod_cast values w
    _ = #edge / q := by simp [prob]
    _ ≤ 2 * B / q := by
        grw [card_image_le, show #(Ico (-B : ℤ) B) = 2 * B by grind [Int.card_Ico], Nat.cast_mul]
        rfl
open Real in
open scoped BigOperators in
theorem FillsBox.sqrt_entropy_sub_boxRep_le [NeZero q] (h : FillsBox ω q B V) {K : ℝ} (hK : 1 ≤ K)
    (le : K ^ 4 * B ≤ q) :
    √(entropy (V - boxRep ω ∘ coordMod ω q ∘ V)) ≤ 2 * √(Fintype.card δ) / K := by
  obtain ⟨I, v, rfl⟩ := h.dependsOnFinite.exists_eq_comp_pattern
  let c (w i) : ℤ := ω.repr (v w) i / q
  have B_le : B ≤ q := mod_cast (le_mul_of_one_le_left B.cast_nonneg (one_le_pow₀ hK)).trans le
  have rare (i) : 𝔼 w, |(c w i : ℝ)| ≤ 2 / K ^ 4 := by
    have balanced : IsBalanced fun w => (ω.repr (v w) i : ZMod q) :=
      (uniform_pattern I).isBalanced_of_comp (h.uniform.apply i)
    grw [expect_abs_ediv_le balanced ((pattern_surjective I).forall.2 (h.near · i)) B_le]
    rw [div_le_div_iff₀ (mod_cast NeZero.pos q) (by positivity)]
    linarith
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc _ = entropy ((q • boxDiv ω q ∘ v) ∘ pattern I) :=
        congrArg _ (sub_eq_of_eq_add' (boxRep_add_smul_boxDiv_comp ..).symm)
    _ = Finset.univ.entropy (q • boxDiv ω q ∘ v) := (uniform_pattern I).entropy_comp _
    _ ≤ Finset.univ.entropy c :=
        Finset.entropy_le_of_factorsThrough fun _ _ => congrArg (q • ω.equivFun.symm ·)
    _ ≤ Fintype.card δ * (log (1 + 2 / K ^ 2) + K ^ 2 * (2 / K ^ 4)) :=
        entropy_le_of_expect_abs_le (by positivity) rare
    _ ≤ _ := by
        grw [log_le_sub_one_of_pos (by positivity), div_pow, mul_pow, sq_sqrt (by positivity)]
        exact le_of_eq (by field)
end Norm
end LatticeBox
end
end

section
open MeasureTheory Set NNReal Filter Topology
namespace Real
variable {a b : ℝ}
noncomputable def mulHaar : Measure ℝ := volume.map exp
deriving SFinite
theorem mulHaar_apply (U : Set ℝ) : mulHaar U = volume (exp ⁻¹' U) :=
  isOpenEmbedding_exp.measurableEmbedding.map_apply ..
theorem mulHaar_absolutelyContinuous : mulHaar ≪ volume := fun U null => by
  have subset : exp ⁻¹' U ⊆ log '' (U \ {0}) :=
    fun x mem => ⟨exp x, ⟨mem, exp_ne_zero x⟩, log_exp x⟩
  rw [mulHaar_apply]
  exact measure_mono_null subset <| addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
    (differentiableOn_log.mono (sdiff_subset_compl ..)) (measure_mono_null sdiff_subset null)
theorem integral_comp_exp (g : ℝ → ℝ) :
    ∫ x, exp x • g (exp x) = ∫ y in Ioi 0, g y := by
  symm
  rw [← range_exp, ← image_univ]
  simpa using integral_image_eq_integral_abs_deriv_smul .univ
    (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn g
theorem integral_mulHaar (f : ℝ → ℝ) : ∫ μ, f μ ∂mulHaar = ∫ μ in Ioi 0, f μ / μ := by
  rw [mulHaar, isOpenEmbedding_exp.measurableEmbedding.integral_map, ← integral_comp_exp]
  simp [mul_div_cancel₀]
theorem mulHaar_Ioc (ha : 0 < a) (hb : 0 < b) : mulHaar (Ioc a b) = .ofReal (log (b / a)) := by
  have preimage : exp ⁻¹' Ioc a b = Ioc (log a) (log b) := by
    simp [Set.ext_iff, log_lt_iff_lt_exp ha, le_log_iff_exp_le hb]
  rw [mulHaar_apply, preimage, volume_Ioc, log_div hb.ne' ha.ne']
theorem isFiniteMeasure_mulHaar_restrict_Ioc (pos : 0 < a) (b : ℝ) :
    IsFiniteMeasure (mulHaar.restrict (Ioc a b)) := by
  rw [isFiniteMeasure_restrict]
  obtain le | le := le_total a b
  · simp [mulHaar_Ioc pos (pos.trans_le le)]
  · simp [le]
theorem measurePreserving_rpow_div (one_lt : 1 < a) (pos : 0 < b) :
    MeasurePreserving (a ^ · / b) (ENNReal.ofReal (log a) • volume.restrict (Icc (0 : ℝ) 1))
      (mulHaar.restrict (Ioc (1 / b) (a / b))) := by
  have slope := log_pos one_lt
  have affine : (a ^ · / b) = exp ∘ (· + -log b) ∘ (log a * ·) := funext fun u => by
    simp [← sub_eq_add_neg, exp_sub, exp_log pos, rpow_def_of_pos (one_pos.trans one_lt)]
  have scale : MeasurePreserving (log a * ·) (ENNReal.ofReal |log a| • volume) volume :=
    ⟨by fun_prop, by rw [Measure.map_smul, smul_map_volume_mul_left slope.ne']⟩
  have whole : MeasurePreserving (a ^ · / b : ℝ → ℝ) (ENNReal.ofReal |log a| • volume) mulHaar :=
    affine ▸ .comp ⟨measurable_exp, rfl⟩ ((measurePreserving_add_right ..).comp scale)
  have mono := (strictMono_rpow_of_base_gt_one one_lt).div_const pos
  have interval : (a ^ · / b) ⁻¹' Ioc (1 / b) (a / b) = Ioc (0 : ℝ) 1 := by
    simpa [preimage] using (OrderEmbedding.ofStrictMono _ mono).preimage_Ioc 0 1
  rw [← restrict_Ioc_eq_restrict_Icc, ← interval, ← Measure.restrict_smul, ← abs_of_pos slope]
  exact whole.restrict_preimage measurableSet_Ioc
end Real
namespace MeasureTheory
def profiles : Subalgebra ℝ≥0 (ℝ → ℝ≥0) where
  carrier := {f | Measurable f ∧ BddAbove (range f)}
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.range_add hg.2⟩
  mul_mem' hf hg := ⟨hf.1.mul hg.1, hf.2.range_mul hg.2⟩
  algebraMap_mem' c := ⟨measurable_const, c, forall_mem_range.2 fun _ => le_rfl⟩
def Profile : Type := profiles
deriving CommSemiring, Algebra ℝ≥0
namespace Profile
instance : FunLike Profile ℝ ℝ≥0 := ⟨Subtype.val, Subtype.val_injective⟩
theorem ext {γ δ : Profile} (h : ∀ μ, γ μ = δ μ) : γ = δ := DFunLike.ext _ _ h
theorem measurable (γ : Profile) : Measurable γ := γ.2.1
theorem exists_upper_bound (γ : Profile) : ∃ C : ℝ≥0, ∀ μ, γ μ ≤ C :=
  γ.2.2.imp fun _ hC μ => hC (mem_range_self μ)
theorem exists_uniform_bound_of_finite {σ : Type*} [Finite σ] (γ : σ → Profile) :
    ∃ C : ℝ≥0, ∀ s μ, γ s μ ≤ C := by
  choose C le using fun s => (γ s).exists_upper_bound
  exact (Finite.exists_le C).imp fun _ bound s μ => (le s μ).trans (bound s)
def ofLE (f : ℝ → ℝ≥0) (hf : Measurable f) (γ : Profile) (h : ∀ μ, f μ ≤ γ μ) : Profile :=
  ⟨f, hf, .range_mono γ h γ.2.2⟩
noncomputable instance : Sub Profile :=
  ⟨fun γ δ => ofLE (fun μ => γ μ - δ μ) (γ.measurable.sub δ.measurable) γ fun _ => tsub_le_self⟩
noncomputable instance : Min Profile :=
  ⟨fun γ δ => ofLE (fun μ => min (γ μ) (δ μ)) (γ.measurable.min δ.measurable) γ
    fun _ => min_le_left ..⟩
instance : PartialOrder Profile := .lift (fun γ => (γ : ℝ → ℝ≥0)) DFunLike.coe_injective
@[simp] theorem zero_apply (x : ℝ) : (0 : Profile) x = 0 := rfl
@[simp] theorem one_apply (x : ℝ) : (1 : Profile) x = 1 := rfl
@[simp] theorem add_apply (f g : Profile) (x : ℝ) : (f+g) x = f x+g x := rfl
@[simp] theorem mul_apply (f g : Profile) (x : ℝ) : (f*g) x = f x*g x := rfl
@[simp] theorem smul_apply (c : ℝ≥0) (f : Profile) (x : ℝ) : (c • f) x = c * f x := rfl
@[simp] theorem sub_apply (f g : Profile) (x : ℝ) : (f-g) x = f x-g x := rfl
@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → Profile) (x : ℝ) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => simp [ih]

noncomputable def indicator (γ : Profile) (S : Set ℝ) (hS : MeasurableSet S := by measurability) :
    Profile :=
  ofLE (S.indicator γ) (γ.measurable.indicator hS) γ (indicator_le_self S γ ·)
@[simp] theorem coe_indicator (γ : Profile) (S : Set ℝ) (hS : MeasurableSet S) :
    ⇑(γ.indicator S hS) = S.indicator γ := rfl
noncomputable def ramp (t : ℝ≥0) : Profile :=
  ofLE (fun μ => min μ.toNNReal t) (by fun_prop) (t • 1) fun _ =>
    (min_le_right ..).trans (by simp)
variable (m : Measure ℝ) [IsFiniteMeasure m]
theorem integrable (γ : Profile) : Integrable (fun μ => (γ μ : ℝ)) m :=
  have ⟨C, le⟩ := γ.exists_upper_bound
  .of_bound (γ.measurable.coe_nnreal_real.aestronglyMeasurable) C (.of_forall (by simpa))
theorem integrable_mul (γ δ : Profile) : Integrable (fun μ => (γ μ * δ μ : ℝ)) m :=
  (γ * δ).integrable m
def superlevel (γ : Profile) (θ : ℝ≥0) : {U : Set ℝ // MeasurableSet U} :=
  ⟨{μ | θ ≤ γ μ}, measurableSet_le measurable_const γ.measurable⟩
theorem superlevel_mono {γ δ : Profile} {θ θ' : ℝ≥0} (le : γ ≤ δ) (ge : θ' ≤ θ) :
    γ.superlevel θ ≤ δ.superlevel θ' :=
  fun μ mem => ge.trans (le_trans mem (le μ))
theorem superlevel_eq_top {γ : Profile} {θ : ℝ≥0} (le : ∀ μ, θ ≤ γ μ) : γ.superlevel θ = ⊤ :=
  top_unique fun μ _ => le μ
theorem superlevel_eq_bot {γ : Profile} {θ : ℝ≥0} (lt : ∀ μ, γ μ < θ) : γ.superlevel θ = ⊥ :=
  bot_unique fun μ => (lt μ).not_ge
theorem tendsto_measureReal_superlevel (γ : Profile) (θ : ℝ≥0) :
    Tendsto (fun s => m.real (γ.superlevel s)) (𝓝[<] θ) (𝓝 (m.real (γ.superlevel θ))) := by
  refine (ENNReal.tendsto_toReal (by finiteness)).comp <|
    tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure _ m
      (fun s => (γ.superlevel s).2) fun μ => ?_
  obtain le | lt := le_or_gt θ (γ μ)
  · exact eventually_nhdsWithin_of_forall fun s below => iff_of_true (le_trans below.le le) le
  · filter_upwards [Ioo_mem_nhdsLT lt] with s mem using iff_of_false mem.1.not_ge lt.not_ge
theorem integral_sum_measureReal_superlevel {ι : Type} (s : Finset ι) (γ : ι → Profile)
    (m : ι → Measure ℝ) [∀ i, IsFiniteMeasure (m i)] :
    ∫ t in Ioi (0 : ℝ), ∑ i ∈ s, (m i).real ((γ i).superlevel t.toNNReal) =
      ∑ i ∈ s, ∫ μ, (γ i μ : ℝ) ∂m i := by
  have nonneg (i) : 0 ≤ᵐ[m i] fun μ => (γ i μ : ℝ) := .of_forall fun μ => coe_nonneg _
  have integrableOn (i) : IntegrableOn (fun t : ℝ => (m i).real {μ | t ≤ γ i μ}) (Ioi 0) := by
    refine integrable_toReal_of_lintegral_ne_top
      (Antitone.measurable fun _ _ le => by gcongr).aemeasurable ?_
    rw [← lintegral_eq_lintegral_meas_le _ (nonneg i) ((γ i).measurable.coe_nnreal_real.aemeasurable)]
    exact (integrable _ _).lintegral_lt_top.ne
  simp only [superlevel, Real.toNNReal_le_iff_le_coe,
    integral_finsetSum s fun i _ => integrableOn i,
    (integrable _ _).integral_eq_integral_meas_le (nonneg _)]
theorem integral_integral_sum_superlevel {ι : Type} (s : Finset ι) (γ δ : ι → Profile) :
    ∫ t in Ioi (0 : ℝ), ∫ t' in Ioi (0 : ℝ),
      ∑ i ∈ s, m.real ((γ i).superlevel t.toNNReal ∩ (δ i).superlevel t'.toNNReal) =
      ∑ i ∈ s, ∫ μ, (γ i μ * δ i μ : ℝ) ∂m := by
  let weighted (i) := m.withDensity fun μ => δ i μ
  have finite (i) : IsFiniteMeasure (weighted i) := by
    simpa using isFiniteMeasure_withDensity_ofReal ((δ i).integrable m).2
  have weighted_apply (i U) : (weighted i).real U = ∫ μ in U, (δ i μ : ℝ) ∂m := by
    simp [weighted, Measure.real, withDensity_apply', lintegral_coe_eq_integral _ (integrable _ _),
      integral_nonneg, Pi.le_def]
  calc _ = ∫ t in Ioi (0 : ℝ), ∑ i ∈ s, (weighted i).real ((γ i).superlevel t.toNNReal) := by
        simp [weighted_apply, ← integral_sum_measureReal_superlevel,
          measureReal_restrict_apply (superlevel _ _).2, inter_comm]
    _ = ∑ i ∈ s, ∫ μ, (γ i μ : ℝ) ∂weighted i := integral_sum_measureReal_superlevel s γ weighted
    _ = _ := by
        simp [weighted, integral_withDensity_eq_integral_smul (measurable _), NNReal.smul_def,
          mul_comm]
end Profile
end MeasureTheory
end

section
open Asymptotics Filter
theorem le_apply_zero {α : Type*} [TopologicalSpace α] [Preorder α] [ClosedIciTopology α] {a : α}
    {f : ℝ → α} (le : ∀ ε > 0, a ≤ f ε) (hf : Continuous f := by fun_prop) : a ≤ f 0 :=
  ge_of_tendsto hf.continuousWithinAt (eventually_nhdsWithin_of_forall (s := .Ioi 0) le)
section
variable {ι : Type*} {l : Filter ι} {r e : ι → ℝ} {a b c : ℝ} (hr : Tendsto r l atTop)
include hr
theorem le_of_frequently_mul_le_add_of_isLittleO (he : e =o[l] r)
    (h : ∃ᶠ i in l, r i * a ≤ r i * b + e i) : a ≤ b := by
  have divided : ∃ᶠ i in l, a - b ≤ e i / r i :=
    h.mp ((hr.eventually_gt_atTop 0).mono fun i pos le => (le_div_iff₀ pos).2 (by linarith))
  exact sub_nonpos.1 (ge_of_tendsto_of_frequently he.tendsto_div_nhds_zero divided)
theorem le_of_frequently_mul_le_add (h : ∃ᶠ i in l, r i * a ≤ r i * b + c) : a ≤ b :=
  le_of_frequently_mul_le_add_of_isLittleO hr ((isLittleO_const_id_atTop c).comp_tendsto hr) h
end
theorem le_of_forall_nat_mul_le_add {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b :=
  le_of_frequently_mul_le_add tendsto_natCast_atTop_atTop (.of_forall h)
theorem le_of_frequently_nat_mul_le_add_log {a b c d : ℝ}
    (h : ∃ᶠ n : ℕ in atTop, n * a ≤ n * b + c + d * Real.log (n + 1)) : a ≤ b := by
  have shift : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have error : (fun x => a - b + c + d * Real.log x) =o[atTop] id :=
    (isLittleO_const_id_atTop _).add (Real.isLittleO_log_id_atTop.const_mul_left d)
  refine le_of_frequently_mul_le_add_of_isLittleO shift (error.comp_tendsto shift)
    (h.mono fun n le => ?_)
  simp only [Function.comp]
  linarith
theorem mul_log_eq_mul_log_of_pow_le_pow {a b : ℝ} {M N : ℕ} (hM : 0 < M) (hN : 1 < N)
    (le : ∀ k j : ℕ, M ^ k ≤ N ^ j → k * a ≤ j * b)
    (ge : ∀ j k : ℕ, N ^ j ≤ M ^ k → j * b ≤ k * a) :
    a * Real.log N = b * Real.log M := by
  have nonneg : 0 ≤ b := by simpa using le 0 1 (by simpa using hN.le)
  choose j lower upper using fun k => exists_nat_pow_near (Nat.one_le_pow k M hM) hN
  have log_ge (k : ℕ) : j k * Real.log N ≤ k * Real.log M := by
    simpa using Real.log_le_log (by positivity) (Nat.cast_le.2 (lower k))
  have log_le (k : ℕ) : k * Real.log M ≤ (j k + 1) * Real.log N := by
    simpa using Real.log_le_log (by positivity) (Nat.cast_le.2 (upper k).le)
  have value_le (k : ℕ) : k * a ≤ (j k + 1) * b := mod_cast le k _ (upper k).le
  apply le_antisymm <;> refine le_of_forall_nat_mul_le_add (c := b * Real.log N) fun k => ?_
  · linear_combination Real.log N * value_le k + b * log_ge k
  · linear_combination Real.log N * ge _ k (lower k) + b * log_le k
open NNReal in
theorem Real.eq_mul_of_superadditive {g : ℝ≥0 → ℝ} (nonneg : ∀ v, 0 ≤ g v)
    (le : ∀ s t, g s + g t ≤ g (s + t))
    (scaling : ∃ᶠ r in atTop, ∀ v, g (r * v) ≤ r * g v) (v : ℝ≥0) : g v = v * g 1 := by
  have multiples (d u : ℝ≥0) (n : ℕ) : n * g d ≤ g (n * d + u) := by
    induction n with
    | zero => simp [nonneg]
    | succ n ih =>
      simp only [n.cast_succ, add_one_mul, add_right_comm _ d]
      grw [← le, ← ih]
  have compare (a d : ℝ≥0) : a * g d ≤ g (a * d) := by
    refine le_of_frequently_mul_le_add (c := g d) (tendsto_coe_atTop.2 tendsto_id)
      (scaling.mono fun r scale => show r * (a * g d) ≤ r * g (a * d) + g d from ?_)
    let n := ⌊r * a⌋₊
    obtain ⟨u, eq⟩ : ∃ u, r * a = n + u := exists_add_of_le (Nat.floor_le zero_le)
    have lt : (r * a : ℝ) < n + 1 := mod_cast Nat.lt_floor_add_one (r * a)
    have fits : n * g d ≤ r * g (a * d) := by grw [← scale, ← mul_assoc, eq, add_mul, ← multiples]
    have near : r * a * g d ≤ (n + 1) * g d := mul_le_mul_of_nonneg_right lt.le (nonneg d)
    linear_combination near + fits
  refine le_antisymm ?_ (by simpa using compare v 1)
  obtain rfl | pos := eq_zero_or_pos v
  · simpa using le 0 0
  · simpa [pos.ne', inv_mul_le_iff₀, pos] using compare v⁻¹ v
theorem le_of_forall_pow_le_pow_mul_exp {x y c d : ℝ} (hy : 0 ≤ y)
    (h : ∀ n : ℕ, 0 < n → x ^ n ≤ y ^ n * Real.exp (c + d * Real.log (n + 1))) : x ≤ y := by
  obtain hx | hx := le_or_gt x 0
  · exact hx.trans hy
  have y_pos : 0 < y := hy.lt_of_ne fun zero => hx.not_ge (by simpa [← zero] using h 1)
  rw [← Real.log_le_log_iff hx y_pos]
  refine le_of_frequently_nat_mul_le_add_log (c := c) (d := d)
    ((eventually_gt_atTop 0).frequently.mono fun n pos => ?_)
  simpa [Real.log_mul, y_pos.ne', add_assoc] using Real.log_le_log (by positivity) (h n pos)
theorem Real.le_of_forall_lt_exp {a b : ℝ} (hb : 0 ≤ b) (h : ∀ x, b < exp x → a ≤ exp x) : a ≤ b :=
  le_of_forall_gt_imp_ge_of_dense fun y lt => by
    simpa only [exp_log (hb.trans_lt lt), lt, forall_const] using h (log y)
theorem Real.le_mul_exp_of_forall_lt_exp {a b c : ℝ} (hb : 0 ≤ b)
    (h : ∀ x, b < exp x → a ≤ exp (c + x)) : a ≤ b * exp c :=
  (div_le_iff₀ (exp_pos c)).1 <| le_of_forall_lt_exp hb fun x lt => by
    simpa [div_le_iff₀' (exp_pos c), exp_add] using h x lt
end

section
open MeasureTheory Set NNReal Filter Topology Metric
namespace MeasureTheory.Profile
theorem le_mul_of_superlevel {p : Profile → ℝ} (add : ∀ γ δ, p (γ + δ) ≤ p γ + p δ)
    (smul : ∀ (c : ℝ≥0) γ, p (c • γ) = c * p γ) {K : ℝ} (bounded : ∀ δ ≤ 1, p δ ≤ K)
    {γ : Profile} {C : ℕ} (le : ∀ μ, γ μ ≤ C) {x : ℝ}
    (level : ∀ t : ℝ≥0, p (indicator 1 {μ | t < γ μ} (measurableSet_lt measurable_const γ.measurable)) ≤ x) : p γ ≤ C * x := by
  have zero : p 0 = 0 := by simpa using smul 0 0
  refine le_of_frequently_mul_le_add (c := K) tendsto_natCast_atTop_atTop
    ((eventually_gt_atTop 0).frequently.mono fun N pos => ?_)
  let s := ∑ i ∈ .range (C * N), indicator 1 {μ | ((i + 1) / N : ℝ≥0) < γ μ} (measurableSet_lt measurable_const γ.measurable)
  have value (μ) : s μ = ⌈N * γ μ⌉₊ - 1 := by
    set y := ⌈N * γ μ⌉₊
    have few : y ≤ C * N := Nat.ceil_le.2 (by grw [le, Nat.cast_mul, mul_comm])
    have count : {i ∈ Finset.range (C * N) | i + 1 < y} = .range (y - 1) := by grind
    simpa [s, y, indicator_apply, div_lt_iff₀', pos, Nat.lt_ceil] using
      congr((Finset.card $count : ℝ≥0))
  let r := (N : ℝ≥0) • γ - s
  have split : (N : ℝ≥0) • γ = s + r := ext fun μ => .symm <| add_tsub_cancel_of_le <| by
    change s μ ≤ (N : ℝ≥0) * γ μ
    rw [value]
    exact tsub_le_iff_right.mpr (Nat.ceil_lt_add_one (show (0 : ℝ≥0) ≤ N * γ μ from zero_le)).le
  have rest : r ≤ 1 := fun μ => by
    simpa [r, value] using (Nat.le_ceil ((N:ℝ≥0) * γ μ)).trans le_add_tsub
  calc N * p γ ≤ p s + p r := by grw [← add, ← split, smul, NNReal.coe_natCast]
    _ ≤ N * (C * x) + K := by
        grw [bounded r rest, Finset.le_sum_of_subadditive p zero.le add, level]
        simp [mul_comm C, mul_assoc]
theorem induction_on_Ioc {κ : Type} [Fintype κ] [DecidableEq κ] {P : (κ → Profile) → Prop}
    (zero : P 0) (interval : ∀ k s t, P (Pi.single k (indicator 1 (Ioc s t))))
    (add : ∀ γ δ, P γ → P δ → P (γ + δ)) (smul : ∀ (c : ℝ≥0) γ, P γ → P (c • γ))
    (limit : ∀ {γ} {δ : ℕ → κ → Profile} {C : ℝ≥0}, (∀ n, P (δ n)) →
      (∀ n, δ n ≤ C • 1) → γ ≤ C • 1 →
      (∀ᵐ μ, ∀ k, Tendsto (δ · k μ) atTop (𝓝 (γ k μ))) → P γ)
    (γ : κ → Profile) : P γ := by
  obtain ⟨C, le⟩ := exists_uniform_bound_of_finite γ
  obtain ⟨r, -, pos, fine⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0 : ℝ)
  let mean (k n) (z : ℤ) := min C (⨍ x in closedBall (z * r n) (r n), (γ k x : ℝ)).toNNReal
  let index (n) (μ : ℝ) := ⌈μ / r n⌉
  let cells (n : ℕ) := Finset.Icc (index n (-n)) (index n n)
  let δ (n) : κ → Profile :=
    ∑ k, ∑ z ∈ cells n, mean k n z • Pi.single k (indicator 1 (Ioc ((z - 1) * r n) (z * r n)))
  have cell {n μ} (z : ℤ) : μ ∈ Ioc ((z - 1) * r n) (z * r n) ↔ index n μ = z := by
    rw [Int.ceil_eq_iff, lt_div_iff₀ (pos n), div_le_iff₀ (pos n), mem_Ioc]
  have value (n k μ) : δ n k μ = if index n μ ∈ cells n then mean k n (index n μ) else 0 := by
    simp [δ, Pi.single_apply, indicator_apply, cell, -mem_Ioc]
  have steps (n) : P (δ n) := Finset.sum_induction _ P add zero fun k _ =>
    Finset.sum_induction _ P add zero fun z _ => smul _ _ (interval ..)
  refine limit (C := C) steps (fun n k μ => by simp [value, apply_ite (· ≤ C), mean])
    (fun k μ => by simp [le]) (ae_all_iff.2 fun k => ?_)
  have integrable : LocallyIntegrable (γ k · : ℝ → ℝ) :=
    (memLp_top_of_bound ((γ k).measurable.coe_nnreal_real.aestronglyMeasurable) C (.of_forall (by simp [le]))).locallyIntegrable le_top
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume integrable 1] with μ lebesgue
  have near (n) : μ ∈ closedBall (index n μ * r n) (1 * r n) := by
    grind [Real.closedBall_eq_Icc, (cell (index n μ)).2 rfl]
  have means : Tendsto (fun n => mean k n (index n μ)) atTop (𝓝 (γ k μ)) := by
    simpa [le] using tendsto_const_nhds (x := C).min
      (tendsto_real_toNNReal (lebesgue _ r fine (.of_forall near)))
  refine means.congr' ((eventually_ge_atTop ⌈|μ|⌉₊).mono fun n large => ?_)
  obtain ⟨lower, upper⟩ : -(n : ℝ) ≤ μ ∧ μ ≤ n := abs_le.1 (Nat.ceil_le.1 large)
  have mono : Monotone (index n) := Int.ceil_mono.comp (monotone_id.div_const (pos n).le)
  have mem : index n μ ∈ cells n := Finset.mem_Icc.2 ⟨mono lower, mono upper⟩
  simp [value, mem]
end MeasureTheory.Profile
end

section
namespace AddChar
def laurentMonomial {ι K : Type*} [Fintype ι] [Field K] (x : ι → K) [∀ i, NeZero (x i)] :
    AddChar (ι → ℤ) K where
  toFun e := ∏ i, x i ^ e i
  map_zero_eq_one' := by simp
  map_add_eq_mul' e e' := by simp [zpow_add₀ (NeZero.ne (x _)), Finset.prod_mul_distrib]
end AddChar
end

section
open Finset AddChar
structure Magnitudes {k : ℕ} (K : Fin k → ℕ+) where
  var : Fin k → ℝ
  le_var : ∀ i, (K i : ℝ) ≤ var i
namespace Magnitudes
variable {k : ℕ} {K : Fin k → ℕ+} (𝓜 : Magnitudes K)
theorem var_pos (i : Fin k) : 0 < 𝓜.var i := (Nat.cast_pos.2 (K i).pos).trans_le (𝓜.le_var i)
instance (i : Fin k) : NeZero (𝓜.var i) := ⟨(𝓜.var_pos i).ne'⟩
def monomialBound (K : Fin k → ℕ+) (e : Fin k → ℤ) : ℚ :=
  ∏ i, (K i : ℚ) ^ max (e i) (-99)
variable {c c' : ℚ} {e e' : Fin k → ℤ} {x y : ℝ}
theorem monomial_pos (e : Fin k → ℤ) : 0 < laurentMonomial 𝓜.var e :=
  prod_pos (s := univ) fun i _ => zpow_pos (𝓜.var_pos i) _
theorem monomial_le_monomialBound (nonpos : e ≤ 0) :
    laurentMonomial 𝓜.var e ≤ monomialBound K e := by
  push_cast [laurentMonomial, monomialBound, coe_mk]
  refine prod_le_prod (fun i _ => (zpow_pos (𝓜.var_pos i) _).le) fun i _ => ?_
  calc 𝓜.var i ^ e i ≤ (K i : ℝ) ^ e i := mod_cast
        Real.rpow_le_rpow_of_nonpos (z := e i) (by positivity) (𝓜.le_var i) (mod_cast nonpos i)
    _ ≤ (K i : ℝ) ^ max (e i) (-99) := zpow_le_zpow_right₀ (mod_cast (K i).pos) (le_max_left ..)
class IsMonomial (x : ℝ) (c : outParam ℚ) (e : outParam (Fin k → ℤ)) : Prop where
  eq : x = c * laurentMonomial 𝓜.var e
class IsBoundedBy (x : ℝ) (c : outParam ℚ) (e : outParam (Fin k → ℤ)) : Prop where
  abs_le : |x| ≤ c * laurentMonomial 𝓜.var e
section IsMonomial
instance : 𝓜.IsMonomial 1 1 0 := ⟨by simp⟩
instance (n : ℕ) [n.AtLeastTwo] : 𝓜.IsMonomial ofNat(n) n 0 := ⟨by simp; rfl⟩
variable [hx : 𝓜.IsMonomial x c e] [hy : 𝓜.IsMonomial y c' e']
instance : 𝓜.IsMonomial (x * y) (c * c') (e + e') :=
  ⟨by rw [hx.eq, hy.eq, Rat.cast_mul, map_add_eq_mul, mul_mul_mul_comm]⟩
instance : 𝓜.IsMonomial x⁻¹ c⁻¹ (-e) := ⟨by rw [hx.eq, Rat.cast_inv, map_neg_eq_inv, mul_inv]⟩
instance : 𝓜.IsMonomial (x / y) (c * c'⁻¹) (e + -e') := div_eq_mul_inv x y ▸ inferInstance
instance (n : ℕ) : 𝓜.IsMonomial (x ^ n) (c ^ n) (n • e) :=
  ⟨by rw [hx.eq, Rat.cast_pow, map_nsmul_eq_pow, mul_pow]⟩
instance (priority := low) : 𝓜.IsBoundedBy x |c| e :=
  ⟨by rw [hx.eq, Rat.cast_abs, abs_mul, abs_of_pos (𝓜.monomial_pos e)]⟩
end IsMonomial
theorem pos_of_isMonomial [hx : 𝓜.IsMonomial x c e] (coeff_pos : 0 < c := by decide +kernel) :
    0 < x :=
  hx.eq ▸ mul_pos (mod_cast coeff_pos) (𝓜.monomial_pos e)
theorem isMonomial_var (i : Fin k) : 𝓜.IsMonomial (𝓜.var i) 1 (Pi.single i 1) :=
  ⟨by simp [laurentMonomial, Pi.single_apply]⟩
theorem isMonomial_of_var_eq (i : Fin k) (x : ℝ) [hx : 𝓜.IsMonomial x c e]
    (eq : 𝓜.var i = y / x := by rfl)
    (expands : c = c' ∧ e + Pi.single i 1 = e' := by decide +kernel) : 𝓜.IsMonomial y c' e' := by
  obtain ⟨rfl, rfl⟩ := expands
  have ne : x ≠ 0 := (div_ne_zero_iff.1 (eq ▸ (𝓜.var_pos i).ne')).2
  have := 𝓜.isMonomial_var i
  have product : 𝓜.IsMonomial (x * 𝓜.var i) (c * 1) (e + Pi.single i 1) := inferInstance
  rwa [eq, mul_div_cancel₀ _ ne, mul_one] at product
section IsBounded
variable [hx : 𝓜.IsBoundedBy x c e]
theorem abs_le_of_exponent_le (x : ℝ) [hx : 𝓜.IsBoundedBy x c e] (le : e ≤ e') :
    |x| ≤ c * monomialBound K (e - e') * laurentMonomial 𝓜.var e' := by
  have nonneg : (0 : ℝ) ≤ c :=
    nonneg_of_mul_nonneg_left ((abs_nonneg x).trans hx.abs_le) (𝓜.monomial_pos e)
  have pos := 𝓜.monomial_pos e'
  calc |x| ≤ c * laurentMonomial 𝓜.var e := hx.abs_le
    _ = c * laurentMonomial 𝓜.var (e - e') * laurentMonomial 𝓜.var e' := by
      rw [mul_assoc, ← map_add_eq_mul, sub_add_cancel]
    _ ≤ _ := by grw [𝓜.monomial_le_monomialBound (sub_nonpos.2 le)]
instance : 𝓜.IsBoundedBy |x| c e := ⟨(abs_abs x).trans_le hx.abs_le⟩
instance (n : ℕ) : 𝓜.IsBoundedBy (x ^ n) (c ^ n) (n • e) :=
  ⟨by grw [abs_pow, hx.abs_le, Rat.cast_pow, map_nsmul_eq_pow, mul_pow]⟩
instance [hy : 𝓜.IsBoundedBy y c' e'] : 𝓜.IsBoundedBy (x * y) (c * c') (e + e') :=
  ⟨by
    rw [abs_mul, Rat.cast_mul, map_add_eq_mul, mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg hx.abs_le hy.abs_le (abs_nonneg x) ((abs_nonneg y).trans hy.abs_le)⟩
instance [𝓜.IsBoundedBy y⁻¹ c' e'] : 𝓜.IsBoundedBy (x / y) (c * c') (e + e') :=
  div_eq_mul_inv x y ▸ inferInstance
instance [hy : 𝓜.IsBoundedBy y c' e'] : 𝓜.IsBoundedBy (x + y)
    (c * monomialBound K (e - e ⊔ e') + c' * monomialBound K (e' - e ⊔ e')) (e ⊔ e') :=
  ⟨by
    grw [abs_add_le, 𝓜.abs_le_of_exponent_le x (le_sup_left (b := e')),
      𝓜.abs_le_of_exponent_le y (le_sup_right (a := e))]
    simp [add_mul]⟩
theorem boundedBy_of_nonneg_of_le (le : y ≤ x)
    (nonneg : 0 ≤ y := by positivity) : 𝓜.IsBoundedBy y c e :=
  ⟨((abs_of_nonneg nonneg).trans_le le).trans ((le_abs_self x).trans hx.abs_le)⟩
theorem le_monomial [hy : 𝓜.IsMonomial y c' e']
    (le : (∀ i, e i ≤ e' i) ∧ c * monomialBound K (e - e') ≤ c' := by decide +kernel) :
    x ≤ y := by
  grw [le_abs_self x, 𝓜.abs_le_of_exponent_le x le.1, hy.eq]
  exact mul_le_mul_of_nonneg_right (mod_cast le.2) (𝓜.monomial_pos e').le
end IsBounded
end Magnitudes
end
end

section
section
open Submodule SetLike
noncomputable section
open scoped Pointwise in
theorem Submodule.pow_subset_graded {K B : Type*} [CommRing K] [CommRing B] [Algebra K B]
    (ℬ : ℝ → Submodule K B) [SetLike.GradedMonoid ℬ] {s : Set B} {e} (hs : s ⊆ ℬ e) (m : ℕ) :
    s ^ m ⊆ ℬ (m • e) :=
  (Set.pow_subset_pow_left hs).trans ((pow_subset_pow _).trans (graded_pow_le ℬ e m))
namespace GradedAlgebra
variable {K B : Type*} [CommRing K] [CommRing B] [Algebra K B]
  (𝒜 : ℝ → Submodule K B) [GradedAlgebra 𝒜] {C C' : Submodule K B} {f : B} {d e : ℝ}
def coreIdeal (d : ℝ) (C : Submodule K B) : Ideal B where
  carrier := {f | ∀ g, proj 𝒜 d (g * f) ∈ C}
  add_mem' hf hf' g := by simpa only [mul_add, map_add] using add_mem (hf g) (hf' g)
  zero_mem' g := by simp
  smul_mem' a f hf g := by simpa only [smul_eq_mul, mul_assoc] using hf (g * a)
variable {𝒜}
theorem coreIdeal_inf : coreIdeal 𝒜 d (C ⊓ C') = coreIdeal 𝒜 d C ⊓ coreIdeal 𝒜 d C' :=
  Ideal.ext fun _ ↦ forall_and
theorem mem_of_mem_coreIdeal (form : f ∈ 𝒜 d) (mem : f ∈ coreIdeal 𝒜 d C) : f ∈ C := by
  simpa [DirectSum.decompose_of_mem_same 𝒜 form] using mem 1
theorem coreIdeal_mono (le : 𝒜 d ⊓ C ≤ C') : coreIdeal 𝒜 d C ≤ coreIdeal 𝒜 d C' :=
  fun _ mem g ↦ le ⟨Subtype.prop _, mem g⟩
theorem mem_coreIdeal (form : f ∈ 𝒜 e) (mul_mem : ∀ g ∈ 𝒜 (d - e), g * f ∈ C) :
    f ∈ coreIdeal 𝒜 d C := fun g ↦ by
  rw [← sub_add_cancel d e, proj_apply, DirectSum.coe_decompose_mul_add_of_right_mem 𝒜 form]
  exact mul_mem _ (Subtype.prop _)
theorem mem_coreIdeal_of_mem {ℬ : ℝ → Submodule K B} [SetLike.GradedMonoid ℬ] (top : ∀ g, g ∈ ℬ 0)
    {r} (form : f ∈ 𝒜 e) (mem : f ∈ ℬ r) : f ∈ coreIdeal 𝒜 d (ℬ r) :=
  mem_coreIdeal form fun g _ ↦ by simpa using mul_mem_graded (top g) mem
theorem span_pow_le_coreIdeal {ℬ : ℝ → Submodule K B} [SetLike.GradedMonoid ℬ] (top : ∀ g, g ∈ ℬ 0)
    {s : Set B} (form : s ⊆ 𝒜 e) (mem : s ⊆ ℬ 1) (r : ℕ) : .span s ^ r ≤ coreIdeal 𝒜 d (ℬ r) :=
  (span_pow ..).trans_le <| Ideal.span_le.2 fun _ hf ↦ mem_coreIdeal_of_mem top
    (pow_subset_graded 𝒜 form r hf) (by simpa using pow_subset_graded ℬ mem r hf)
end GradedAlgebra
end
end

section
open MvPolynomial
open WittVector (ofPadicInt)
noncomputable section
namespace MvPolynomial
variable {κ R : Type*} [CommRing R] {c : ℝ}
theorem mem_weightGE_zero {w : κ → ℝ} (hw : 0 ≤ w) (f : MvPolynomial κ R) : f ∈ weightGE R w 0 :=
  mem_weightGE.2 fun _ _ ↦ Finset.sum_nonneg fun v _ ↦ nsmul_nonneg (hw v) _
theorem eval₂_sub_eval₂_mem {A τ : Type*} [CommRing A] [SetLike τ A] [AddSubmonoidClass τ A]
    {𝒜 : ℝ → τ} [SetLike.GradedMonoid 𝒜] (top : ∀ a, a ∈ 𝒜 0) (φ : R →+* A)
    {x y : κ → A} (congruent : ∀ l, x l - y l ∈ 𝒜 c) (f) : eval₂ φ x f - eval₂ φ y f ∈ 𝒜 c := by
  let I : Ideal A :=
    ⟨.ofClass (𝒜 c), fun a _ mem ↦ by simpa using! SetLike.mul_mem_graded (top a) mem⟩
  refine (Ideal.Quotient.eq (I := I)).1 ?_
  rw [eval₂_comp_left, eval₂_comp_left]
  exact congr(eval₂ _ $(_root_.funext fun l ↦ Ideal.Quotient.eq.2 (congruent l)) f)
end MvPolynomial
namespace WittJet
variable {ι κ : Type*} {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] {n : ℕ}
  (y : ι → WittVector p K) (w : WittIndex ι n → ℝ) {θ θ' : ℝ}
def vanishingOrderGE (θ : ℝ) : Submodule K (JetRing K ι n) :=
  (weightGE K w θ).comap (translate n y).toLinearMap
instance : SetLike.GradedMonoid (vanishingOrderGE y w) where
  one_mem := by simpa [vanishingOrderGE] using SetLike.one_mem_graded _
  mul_mem θ θ' F G hF hG := by
    simpa [vanishingOrderGE] using SetLike.mul_mem_graded (A := weightGE K w) hF hG
variable {y w}
theorem mem_vanishingOrderGE {F} :
    F ∈ vanishingOrderGE y w θ ↔ translate n y F ∈ weightGE K w θ := Iff.rfl
theorem vanishingOrderGE_anti (h : θ ≤ θ') : vanishingOrderGE y w θ' ≤ vanishingOrderGE y w θ :=
  Submodule.comap_mono (weightLE_mono (M := ℝᵒᵈ) h)
theorem mem_vanishingOrderGE_origin_iff {w' : WittIndex ι n → ℝ} (neg : w' = -w) {F} :
    F ∈ vanishingOrderGE (0 : ι → WittVector p K) w' (-θ) ↔ F ∈ weightLE K w θ := by
  simp [neg, mem_vanishingOrderGE, mem_weightGE, mem_weightLE, Finsupp.weight_apply]
theorem mem_vanishingOrderGE_zero (hw : 0 ≤ w) {F} : F ∈ vanishingOrderGE y w 0 :=
  mem_weightGE_zero hw _
variable (y w) in
theorem coeff_sub_mem_vanishingOrderGE (v : WittIndex ι n) :
    (genericWittPoint p K n v.1 - (y v.1).map C).coeff v.2 ∈ vanishingOrderGE y w (w v) := by
  have eq : (genericWittPoint p K n v.1 - (y v.1).map C).coeff v.2 =
      translate n (-y) (X v : JetRing K ι n) := by
    simp [translate, pullback, sub_eq_neg_add]
  rw [mem_vanishingOrderGE, eq, translate_translate, add_neg_cancel, translate_zero]
  exact X_mem_weightGE v
theorem pullback_mem_vanishingOrderGE {Φ : κ → MvPolynomial ι (WittVector p K)} {F : JetRing K _ n}
    (hF : F ∈ vanishingOrderGE (fun c ↦ (Φ c).eval y) (normalizedWeight p 1) θ) :
    pullback n Φ F ∈ vanishingOrderGE y (normalizedWeight p 1) θ := by
  let t : ℝ := 1 / p ^ (n - 1)
  let Ψ (c) := eval₂ C (fun l ↦ C (y l) + X l) (Φ c) - C ((Φ c).eval y)
  have order (c) : Ψ c ∈ weightGE _ (fun _ ↦ t) t := by
    unfold Ψ
    rw [eval₂_comp]
    exact eval₂_sub_eval₂_mem (mem_weightGE_zero fun _ ↦ by positivity) _
      (fun l ↦ by simpa using X_mem_weightGE l) _
  have expansion : translate n y (pullback n Φ F) =
      pullback n Ψ (translate n (fun c ↦ (Φ c).eval y) F) := by
    rw [translate_eq_eval, eval_pullback, pullback, eval_translate]
    simp [Ψ, valueAt, ← eval₂_assoc]
  rw [mem_vanishingOrderGE, expansion]
  exact pullback_mem_weightGE order hF
variable (K n) in
def padicEval [CharP K p] (z : ι → ℤ_[p]) : JetRing K ι n →ₐ[K] K := eval K n (ofPadicInt p K ∘ z)
end WittJet
end
end

section
open Finset in
theorem Finsupp.card_le_pow_mul_card_weight_le {σ : Type*} [Finite σ] {w : σ → ℕ} {e L : ℕ}
    (he : 0 < e) {S : Set σ} {s : Finset (σ →₀ ℕ)}
    (mem : ∀ β, β ∈ s ↔ weight w β ≤ e * L ∧ ∀ v ∈ S, β v = 0) :
    #s ≤ e ^ Sᶜ.ncard * #{β ∈ s | weight w β ≤ L} := by
  classical
  let remainders := Sᶜ.toFinite.toFinset.finsupp fun _ ↦ range e
  have subset : s ⊆ image₂ (· + e • ·) remainders {β ∈ s | weight w β ≤ L} := fun β hβ ↦ by
    obtain ⟨le, zero⟩ := (mem β).1 hβ
    let ρ : σ →₀ ℕ := β.mapRange (· % e) e.zero_mod
    have divide : ρ + e • (β ⌊/⌋ e) = β := Finsupp.ext fun _ ↦ Nat.mod_add_div ..
    have small : weight w (β ⌊/⌋ e) ≤ L := by
      rw [← divide, map_add, map_nsmul] at le
      exact Nat.le_of_mul_le_mul_left (le_of_add_le_right le) he
    refine mem_image₂.2 ⟨ρ, ?_, _, ?_, divide⟩
    · simp +contextual [remainders, ρ, mem_finsupp_iff, subset_iff, not_imp_not, zero,
        Nat.mod_lt _ he]
    · simp +contextual [mem, small, small.trans (Nat.le_mul_of_pos_left L he), zero]
  simpa [remainders, Set.ncard_eq_toFinset_card _ Sᶜ.toFinite] using
    (card_le_card subset).trans (card_image₂_le ..)
end
end

section
section
open MvPolynomial WittJet
open scoped NNReal
noncomputable section
namespace Valuation
variable {ι K S : Type*} {p : ℕ} [Fact p.Prime] [CommRing K] [CommRing S]
    [Algebra K S] {n : ℕ}
  {v : Valuation S ℝ≥0} {x : ι → WittVector p S} {c s t ρ : ℝ} {F : JetRing K ι n}
variable (v x ρ) in
def wittDiscNorm : Valuation (JetRing K ι n) ℝ≥0 :=
  (v.polydiscNorm p n fun _ ↦ ρ).comap (translate (K := K) n x : JetRing K ι n →+* JetRing S ι n)
variable [v.IsTrivialOn K]
instance : (v.wittDiscNorm x ρ : Valuation (JetRing K ι n) _).IsTrivialOn K where
  eq_one a ha := by
    rw [wittDiscNorm, comap_apply, RingHom.coe_coe, AlgHom.commutes, IsTrivialOn.eq_one a ha]
theorem mem_ball_wittDiscNorm_iff_translate : F ∈ (v.wittDiscNorm x ρ).ball K c ↔
    translate n x F ∈ (v.polydiscNorm p n fun _ ↦ ρ).ball K c := Iff.rfl
theorem mem_ball_wittDiscNorm : F ∈ (v.wittDiscNorm x ρ).ball K c ↔
    ∀ I, (translate n x F).coeff I ∈ v.ball K (c - monomialWeight p I * ρ) := by
  simp only [mem_ball_wittDiscNorm_iff_translate, mem_ball_polydiscNorm, weight_coordWeight_const,
    nsmul_eq_mul]
theorem hasseDeriv_mem_ball_wittDiscNorm (hF : F ∈ (v.wittDiscNorm x ρ).ball K c) (I) :
    hasseDeriv p K I F ∈ (v.wittDiscNorm x ρ).ball K (c - monomialWeight p I * ρ) := by
  let gauss := v.polydiscNorm p n fun _ : ι ↦ ρ
  have taylor : translate n (genericWittPoint p S n) (translate n x F) ∈
      (gauss.polydiscNorm p n fun _ ↦ ρ).ball K c := by
    rw [translate_eq_eval (genericWittPoint p S n)]
    exact eval_mem_ball_of_mem_ball_polydiscNorm (by simp [gauss]) (fun l ↦
      ((wittSizeLE_genericWittPoint l).map polydiscNorm_C).add (wittSizeLE_genericWittPoint l)) hF
  have cauchy := mem_ball_polydiscNorm.1 taylor I
  rwa [← hasseDeriv_eq_coeff_taylor, ← translate_hasseDeriv, weight_coordWeight_const, nsmul_eq_mul]
    at cauchy
theorem mem_ball_wittDiscNorm_of_mem_totalWeightLE {k : ℕ} (hs : 0 ≤ s)
    (hx : ∀ l, v.WittSizeLE K n s (x l)) (hρ : ρ ≤ s) (hF : F ∈ totalWeightLE p K n k) :
    F ∈ (v.wittDiscNorm x ρ).ball K (k * s) := by
  rw [mem_ball_wittDiscNorm_iff_translate, translate_eq_eval, ← nsmul_eq_mul]
  exact eval_mem_nsmul_of_mem_totalWeightLE ball_mono hs
    (fun l ↦ ((hx l).map polydiscNorm_C).add ((wittSizeLE_genericWittPoint l).mono hρ)) hF
variable (v x) in
abbrev HasOrderAt (t : ℕ) (c : ℝ) (F : JetRing K ι n) : Prop :=
  v.HasSmallTerms K p (1 : ι → ℕ) (.Iio t) c (translate n x F)
theorem HasOrderAt.mem_ball {t : ℕ} (order : v.HasOrderAt x t (c - t * ρ) F) (hρ : 0 ≤ ρ)
    (on_unit_disc : F ∈ (v.wittDiscNorm x 0).ball K c) :
    F ∈ (v.wittDiscNorm x (-ρ)).ball K (c - t * ρ) := by
  rw [mem_ball_wittDiscNorm] at on_unit_disc ⊢
  intro I
  obtain low | high := lt_or_ge (monomialWeight p I : ℝ) t
  · exact ball_mono (by simpa using by positivity) (order I (Nat.cast_lt.1 low))
  · exact ball_mono (by nlinarith) (on_unit_disc I)
end Valuation
namespace WittJet
open Valuation
variable {p : ℕ} [Fact p.Prime] {K ι : Type*} [Field K] {n d : ℕ} {F : JetRing K ι n} {y : ℝ}
open Classical in
variable (p K ι n) in
abbrev weightValuation : Valuation (JetRing K ι n) ℝ≥0 :=
  wittDiscNorm (1 : Valuation K ℝ≥0) (0 : ι → WittVector p K) 1
theorem mem_ball_weightValuation_natCast :
    F ∈ (weightValuation p K ι n).ball K d ↔ F ∈ totalWeightLE p K n d := by
  simp [mem_ball_wittDiscNorm, mem_ball_one, mem_weightLE]
theorem one_le_weightValuation (ne : F ≠ 0) : 1 ≤ weightValuation p K ι n F := by
  obtain ⟨a, ha⟩ := support_nonempty.2 ne
  refine le_trans ?_ (le_supTerms _ _ (translate n 0 F) a)
  simp [one_apply_def, weight_coordWeight_const]
  split_ifs with hz
  · exact (mem_support_iff.1 ha hz).elim
  · simp [Real.one_le_toNNReal]
theorem hasseDeriv_mem_ball_weightValuation (hF : F ∈ (weightValuation p K ι n).ball K y) (I) :
    hasseDeriv p K I F ∈ (weightValuation p K ι n).ball K (y - monomialWeight p I) := by
  simpa using hasseDeriv_mem_ball_wittDiscNorm hF I
theorem hasseDeriv_mem_totalWeightLE {I e} (hF : F ∈ totalWeightLE p K n d)
    (le : d ≤ e + monomialWeight p I) : hasseDeriv p K I F ∈ totalWeightLE p K n e := by
  rw [← mem_ball_weightValuation_natCast] at hF ⊢
  exact ball_mono (sub_le_iff_le_add.2 (mod_cast le)) (hasseDeriv_mem_ball_weightValuation hF I)
theorem hasseDeriv_eq_C_of_le_monomialWeight {I} (hF : F ∈ totalWeightLE p K n d)
    (hI : d ≤ monomialWeight p I) : hasseDeriv p K I F = C (F.coeff I) := by
  have weight_zero : hasseDeriv p K I F ∈ totalWeightLE p K n 0 :=
    hasseDeriv_mem_totalWeightLE hF (by simpa)
  conv_rhs => rw [← translate_zero (p := p) F, coeff_translate, eval_zero]
  exact totalDegree_eq_zero_iff_eq_C.1
    (Nat.le_zero.1 (totalDegree_le_of_mem_totalWeightLE weight_zero))
end WittJet
end
end

section
open MvPolynomial Valuation
open scoped NNReal
noncomputable section
namespace WittJet
variable {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] {n : ℕ} {F : JetRing K ι n}
  {y y' η η' : ℝ}
variable (p ι K n) in
structure Disc where
  {S : Type}
  [commRing : CommRing S]
  [algebra : Algebra K S]
  v : Valuation S ℝ≥0
  [isTrivialOn : v.IsTrivialOn K]
  x : ι → WittVector p S
  σ : ℝ≥0
  ρ : ℝ≥0
  size_le l : v.WittSizeLE K n σ (x l)
instance (D : Disc p ι K n) : CommRing D.S := D.commRing
instance (D : Disc p ι K n) : Algebra K D.S := D.algebra
instance (D : Disc p ι K n) : D.v.IsTrivialOn K := D.isTrivialOn
abbrev Disc.ofType (D : Disc p ι K n) (c : ℝ × ℝ) : Submodule K (JetRing K ι n) :=
  (D.v.wittDiscNorm D.x (-D.ρ)).ball K (c.1 * D.σ - c.2 * D.ρ)
variable (p F) in
abbrev discsOfType (c : ℝ × ℝ) : Set (Disc p ι K n) := {D | F ∈ D.ofType c}
variable {𝒟 : Set (Disc p ι K n)} {c : ℝ × ℝ}
variable (𝒟 c) in
def smallOn : Submodule K (JetRing K ι n) where
  carrier := {F | F ∈ (weightValuation p K ι n).ball K c.1 ∧ ∀ D ∈ 𝒟, F ∈ D.ofType c}
  zero_mem' := by simp
  add_mem' := by simp +contextual [add_mem]
  smul_mem' := by simp +contextual [Submodule.smul_mem]
theorem mem_smallOn_of_weight_le {d : ℕ} (hF : F ∈ totalWeightLE p K n d) :
    F ∈ smallOn 𝒟 (d, 0) := by
  refine ⟨mem_ball_weightValuation_natCast.2 hF, fun D _ ↦ ?_⟩
  simpa [Disc.ofType] using
    mem_ball_wittDiscNorm_of_mem_totalWeightLE D.σ.2 D.size_le ((neg_nonpos.2 D.ρ.2).trans D.σ.2) hF
instance : SetLike.GradedMonoid (smallOn 𝒟) where
  one_mem := ⟨by simp [mem_ball], by simp [mem_ball]⟩
  mul_mem _ _ _ _ hF hG := by
    refine ⟨mul_mem_ball hF.1 hG.1, fun D hD ↦ ?_⟩
    simpa [Disc.ofType, add_mul, sub_add_sub_comm] using mul_mem_ball (hF.2 D hD) (hG.2 D hD)
theorem mem_smallOn_of_pow_mem {m : ℕ} (hm : m ≠ 0)
    (hF : F ^ m ∈ smallOn 𝒟 (m • c)) :
    F ∈ smallOn 𝒟 c := by
  refine ⟨(pow_mem_ball_iff hm).1 (by simpa using hF.1), fun D hD ↦ ?_⟩
  have on_disc : F ^ m ∈ D.ofType (m • c) := hF.2 D hD
  exact (pow_mem_ball_iff hm).1 (by simpa [Disc.ofType, mul_sub, mul_assoc] using on_disc)
theorem smallOn_mono (hy : y ≤ y') (hη : η' ≤ η) :
    smallOn 𝒟 (y, η) ≤ smallOn 𝒟 (y', η') := by
  refine fun _ hF ↦ ⟨ball_mono hy hF.1, fun D hD ↦ ball_mono ?_ (hF.2 D hD)⟩
  dsimp only
  gcongr
theorem hasseDeriv_mem_smallOn (hF : F ∈ smallOn 𝒟 (y, η)) {I} (hy : y ≤ y')
    (hI : η' ≤ η - monomialWeight p I) : hasseDeriv p K I F ∈ smallOn 𝒟 (y', η') := by
  refine smallOn_mono hy hI ⟨ball_mono (sub_le_self _ (by positivity))
    (hasseDeriv_mem_ball_weightValuation hF.1 I), fun D hD ↦ ?_⟩
  simpa [Disc.ofType, sub_mul, sub_add] using hasseDeriv_mem_ball_wittDiscNorm (hF.2 D hD) I
variable (𝒟) in
def HasEliminant (S : Set (WittIndex ι n)) (C : ℝ) : Prop :=
  ∃ η > 0, ∃ R ∈ supported K S, R ≠ 0 ∧ R ∈ smallOn 𝒟 (C * η, η)
def eliminationDegree (b N : ℕ) : ℕ := (b * N + 2) ^ (b + 2)
theorem le_eliminationDegree {b : ℕ} (hb : 0 < b) (N : ℕ) : N ≤ eliminationDegree b N :=
  calc N ≤ b * N + 2 := by nlinarith
    _ ≤ eliminationDegree b N := Nat.le_self_pow (by omega) _
end WittJet
end
end

section
open MvPolynomial
noncomputable section
namespace WittJet
variable {p : ℕ} {ι K : Type} [Field K] {n : ℕ} {S : Set (WittIndex ι n)}
  {F : JetRing K ι n} {γ c d : ℕ}
variable [Fact p.Prime]
section Wronskian
variable {s : Finset (WittIndex ι n →₀ ℕ)}
variable (p K s) in
def taylorRow (α : WittIndex ι n →₀ ℕ) : JetRing K ι n →ₗ[K] s → JetRing K ι n :=
  .pi fun β ↦ (lcoeff _ β.1).restrictScalars K ∘ₗ .mulRight K (monomial α 1) ∘ₗ ((translate (K := K) n (genericWittPoint p K n))).toLinearMap
theorem taylorRow_apply (α) (u : JetRing K ι n) (β : s) :
    taylorRow p K s α u β = if α ≤ β then hasseDeriv p K (β.1 - α) u else 0 := by
  simp [taylorRow, coeff_mul_monomial', hasseDeriv_eq_coeff_taylor]
theorem taylorRow_mul (α) (u g : JetRing K ι n) : taylorRow p K s α (u * g) =
    ∑ β ∈ ((translate (K := K) n (genericWittPoint p K n)) g).support, ((translate (K := K) n (genericWittPoint p K n)) g).coeff β • taylorRow p K s (β + α) u := by
  have expand : (translate (K := K) n (genericWittPoint p K n)) g * monomial α 1 = ∑ β ∈ ((translate (K := K) n (genericWittPoint p K n)) g).support, ((translate (K := K) n (genericWittPoint p K n)) g).coeff β • monomial (β + α) 1 := by
    conv_lhs => rw [((translate (K := K) n (genericWittPoint p K n)) g).as_sum, Finset.sum_mul]
    simp [smul_monomial, monomial_mul]
  ext δ : 1
  simp [taylorRow, mul_assoc, expand, Finset.mul_sum]
variable {u : JetRing K ι n} {α : WittIndex ι n →₀ ℕ}
  {M : Submodule (JetRing K ι n) (s → JetRing K ι n)}
theorem taylorRow_mul_mem {U : Submodule K _} (hF : F ∈ U * (totalWeightLE (ι := ι) p K n) c)
    (products : ∀ v ∈ U, ∀ β, monomialWeight p β ≤ c → taylorRow p K s (β + α) (v * u) ∈ M) :
    taylorRow p K s α (F * u) ∈ M := by
  refine Submodule.mul_induction_on hF (fun v hv g hg ↦ ?_) (by simp +contextual [add_mul, add_mem])
  rw [mul_right_comm, taylorRow_mul]
  refine sum_mem fun β hβ ↦ M.smul_mem _ (products v hv β ?_)
  exact mem_weightLE.1 (translate_mem_weightLE bot_le _ hg) β hβ
variable [DecidableEq ι]
theorem coeff_taylor_monomial {α β} (le : monomialWeight p α ≤ monomialWeight p β) :
    ((translate (K := K) n (genericWittPoint p K n)) (monomial α 1) : JetRing _ ι n).coeff β = if α = β then 1 else 0 := by
  simp [← hasseDeriv_eq_coeff_taylor, coeff_monomial, apply_ite C,
    hasseDeriv_eq_C_of_le_monomialWeight (monomial_mem_weightLE α (1 : K)) le]
theorem taylorRow_mul_monomial_sub_mem
    (lighter : ∀ β, monomialWeight p β < monomialWeight p α → taylorRow p K s β u ∈ M) :
    taylorRow p K s 0 (u * monomial α 1) - taylorRow p K s α u ∈ M := by
  let G := (translate (K := K) n (genericWittPoint p K n)) (monomial α 1)
  have leading : G.coeff α = 1 := by simp [G, coeff_taylor_monomial]
  have expand : taylorRow p K s 0 (u * monomial α 1) - taylorRow p K s α u =
      ∑ β ∈ G.support.erase α, G.coeff β • taylorRow p K s β u := by
    simp [Finset.sum_erase_eq_sub, leading, taylorRow_mul, G]
  refine expand ▸ sum_mem fun β hβ ↦ M.smul_mem _ (lighter β ?_)
  by_contra! le
  simp +contextual [G, coeff_taylor_monomial le, eq_comm] at hβ
variable (p) in
def wronskian (u : s → JetRing K ι n) : JetRing K ι n :=
  (Matrix.of fun k ↦ taylorRow p K s 0 (u k)).det
end Wronskian
variable [Finite ι]
variable (p S d) in
def exponentsOutside : Finset (WittIndex ι n →₀ ℕ) :=
  Set.Finite.toFinset (s := {β | monomialWeight p β ≤ d ∧ ∀ v ∈ S, β v = 0}) <|
    (Finsupp.finite_of_nat_weight_le _ coordWeight_one_ne_zero d).subset fun _ ↦ And.left
@[simp]
theorem mem_exponentsOutside {β} : β ∈ (exponentsOutside p S d) ↔ monomialWeight p β ≤ d ∧ ∀ v ∈ S, β v = 0 :=
  Set.Finite.mem_toFinset _
theorem mem_span_supported_monomial (hF : F ∈ (totalWeightLE (ι := ι) p K n) d) :
    F ∈ Submodule.span (supported K S) ((monomial · 1) '' (exponentsOutside p S d)) := by
  classical
  rw [F.as_sum]
  refine sum_mem fun a ha ↦ ?_
  let inner : supported K S := ⟨monomial (a.filter (· ∈ S)) (F.coeff a), by
    simp [mem_supported, vars_monomial (mem_support_iff.1 ha), Set.subset_def]⟩
  have split : monomial a (F.coeff a) = inner • monomial (a.filter (· ∉ S)) 1 := by
    simp [inner, Subalgebra.smul_def, monomial_mul]
  have weight_le := mem_weightLE.1 hF a ha
  rw [← a.filter_add_filter_not (· ∈ S), map_add] at weight_le
  exact split ▸ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, by simp +contextual [le_of_add_le_right weight_le], rfl⟩)
theorem taylorRow_smul (hS : IsLowerSet S) (hFS : F ∈ supported K S) (α) (u : JetRing K ι n) :
    taylorRow p K (exponentsOutside p S d) α (F * u) = F • taylorRow p K (exponentsOutside p S d) α u := by
  ext β : 1
  have outside : ∀ v ∈ S, β.1 v = 0 := (mem_exponentsOutside.1 β.2).2
  simp [taylorRow_apply,
    hasseDeriv_mul_of_mem_supported hS hFS (I := β.1 - α) (by simp +contextual [outside])]
theorem wronskian_mem_supported [DecidableEq ι] {u : (exponentsOutside p S d) → JetRing K ι n} (hS : IsLowerSet S)
    (hu : ∀ k, u k ∈ (totalWeightLE (ι := ι) p K n) d) : wronskian p u ∈ supported K S := by
  choose a ha using fun k ↦ (Submodule.mem_span_image_finset_iff_exists_fun _).1
    (mem_span_supported_monomial (hu k))
  let M := Matrix.of fun k : (exponentsOutside p S d) ↦ taylorRow p K (exponentsOutside p S d) 0 (monomial k.1 1)
  have factors : wronskian p u = ((supported K S).val.mapMatrix (.of a) * M).det := by
    refine congrArg Matrix.det (Matrix.ext fun k β ↦ ?_)
    simp [M, ← ha, Subalgebra.smul_def, Matrix.mul_apply, taylorRow_smul hS]
  have unitriangular : M.det = Matrix.det (1 : Matrix (exponentsOutside p S d) (exponentsOutside p S d) _) :=
    Matrix.blockTriangular_one.det_congr (b := fun β : (exponentsOutside p S d) ↦ OrderDual.toDual (monomialWeight p β.1))
      fun k β le ↦ by simp [M, taylorRow, coeff_taylor_monomial le, Matrix.one_apply]
  rw [factors, Matrix.det_mul, unitriangular, Matrix.det_one, mul_one, ← AlgHom.map_det]
  exact Subtype.prop _
variable {u : JetRing K ι n} {𝒟 : Set (Disc p ι K n)} {N L y : ℕ} {s : Finset (WittIndex ι n →₀ ℕ)}
structure AllowedRow (𝒟 : Set (Disc p ι K n)) (N d : ℕ) where
  y : ℕ
  u : JetRing K ι n
  α : WittIndex ι n →₀ ℕ
  mem : u ∈ smallOn 𝒟 (y, y / N)
  le : y + monomialWeight p α ≤ d
theorem exists_det_heavy_rows [DecidableEq ι] (hγ : 0 < γ) (hS : IsLowerSet S)
    (hFS : F ∈ supported K S) (hF₀ : F ≠ 0) (hF : F ∈ (smallOn 𝒟 ((γ : ℝ), (γ / N : ℝ))) * (totalWeightLE (ι := ι) p K n) c) :
    ∃ W : Matrix (exponentsOutside p S d) (exponentsOutside p S d) (JetRing K ι n), W.det ≠ 0 ∧ W.det ∈ supported K S ∧
      ∀ k, ∃ x : AllowedRow 𝒟 N d,
        W k = taylorRow p K (exponentsOutside p S d) x.α x.u ∧ d ≤ x.y + monomialWeight p x.α + (γ + c) := by
  let rows : Matrix (AllowedRow 𝒟 N d) (exponentsOutside p S d) _ := .of fun x ↦ taylorRow p K (exponentsOutside p S d) x.α x.u
  let cost (x : AllowedRow 𝒟 N d) : ℕ ×ₗ ℕ := toLex (d - x.y, monomialWeight p x.α)
  let start (β : (exponentsOutside p S d)) : AllowedRow 𝒟 N d :=
    { y := 0, u := 1, α := β
      mem := by simpa using! SetLike.one_mem_graded (smallOn 𝒟)
      le := by simpa using (mem_exponentsOutside.1 β.2).1 }
  have identity : rows.submatrix start id = 1 :=
    Matrix.ext fun k β ↦ by simp [rows, start, taylorRow, coeff_monomial, Matrix.one_apply]
  obtain ⟨r, best⟩ : ∃ r, MinimalFor (fun r ↦ (rows.submatrix r id).det ≠ 0) (cost ∘ ·) r :=
    exists_minimalFor_of_wellFoundedLT _ _ ⟨start, by simp [identity]⟩
  refine ⟨rows.submatrix r id, best.prop, ?_, fun j ↦ ⟨r j, rfl, ?_⟩⟩
  ·
    let P (k) := (r k).u * monomial (r k).α 1
    have eq : wronskian p P = (rows.submatrix r id).det := by
      refine Matrix.det_eq_of_sub_mem_span_cheaper best fun k ↦
        taylorRow_mul_monomial_sub_mem fun β lighter ↦ ?_
      let x : AllowedRow 𝒟 N d := { r k with α := β, le := by grw [lighter, (r k).le] }
      have cheaper : cost x < cost (r k) := Prod.Lex.right _ lighter
      exact Submodule.subset_span ⟨x, cheaper, rfl⟩
    have weight_le (k) : P k ∈ (totalWeightLE (ι := ι) p K n) d := weightLE_mono (r k).le <| SetLike.mul_mem_graded
      (mem_ball_weightValuation_natCast.1 (r k).mem.1) (monomial_mem_weightLE ..)
    exact eq ▸ wronskian_mem_supported hS weight_le
  ·
    by_contra! room
    have dependent : F • taylorRow p K (exponentsOutside p S d) (r j).α (r j).u ∈
        Submodule.span (JetRing K ι n) (rows '' {x | cost x < cost (r j)}) := by
      rw [← taylorRow_smul hS hFS]
      refine taylorRow_mul_mem hF fun v hv β light ↦ ?_
      let x : AllowedRow 𝒟 N d :=
        { y := γ + (r j).y, u := v * (r j).u, α := β + (r j).α
          mem := by simpa [add_div] using SetLike.mul_mem_graded hv (r j).mem
          le := by grind }
      have cheaper : cost x < cost (r j) := Prod.Lex.left _ _ (by lia)
      exact Submodule.subset_span ⟨x, cheaper, rfl⟩
    exact Matrix.smul_notMem_span_cheaper best hF₀ j dependent
omit [Finite ι] in
theorem taylorRow_mem_smallOn {α} (hN : 0 < N) (hu : u ∈ (smallOn 𝒟 ((y : ℝ), (y / N : ℝ)))) (hy : y ≤ d)
    (heavy : (N + 1) * L ≤ y + monomialWeight p α) (β : s) : taylorRow p K s α u β ∈
      smallOn 𝒟 (d, if monomialWeight p β.1 ≤ L then L / N else 0) := by
  rw [taylorRow_apply]
  refine ite_mem.2 ⟨fun α_le ↦ ?_, fun _ ↦ zero_mem _⟩
  obtain ⟨β, eq⟩ := exists_add_of_le α_le
  rw [eq, add_tsub_cancel_left, map_add]
  split_ifs with low
  ·
    have order_le : L + N * monomialWeight p β ≤ y := by
      linarith [Nat.mul_le_mul_left N low, Nat.le_mul_of_pos_left (monomialWeight p α) hN]
    refine hasseDeriv_mem_smallOn hu (mod_cast hy) ?_
    grw [← order_le]
    exact le_of_eq (by push_cast; field)
  · exact mem_smallOn_of_weight_le
      (hasseDeriv_mem_totalWeightLE (mem_ball_weightValuation_natCast.1 hu.1) (le_add_right hy))
set_option maxHeartbeats 540000 in
theorem exists_eliminant (hN : 0 < N) (hγ : 0 < γ) (hS : IsLowerSet S) {t : ℕ}
    (ht : Sᶜ.ncard = t) (hFS : F ∈ supported K S) (hF₀ : F ≠ 0) (hF : F ∈ Ideal.span ((smallOn 𝒟 ((γ : ℝ), (γ / N : ℝ))))) :
    HasEliminant 𝒟 S ((N + 2) ^ (t + 2)) := by
  classical
  obtain ⟨c, hF⟩ : ∃ c, F ∈ (smallOn 𝒟 ((γ : ℝ), (γ / N : ℝ))) * (totalWeightLE (ι := ι) p K n) c := by
    obtain ⟨_, b, g, eq⟩ := Submodule.mem_span_set'.1 hF
    choose y hy using fun k ↦ exists_mem_weightLE (coordWeight p n (1 : ι → ℕ)) (b k)
    obtain ⟨c, le⟩ := Finite.exists_le y
    rw [← eq]
    exact ⟨c, sum_mem fun k _ ↦ Submodule.mul_mem_mul_rev (g k).2 (weightLE_mono (le k) (hy k))⟩
  let L := γ + c
  let d := (N + 2) * L
  let s := exponentsOutside p S d
  obtain ⟨W, ne, mem, rows⟩ := exists_det_heavy_rows (d := d) hγ hS hFS hF₀ hF
  let low := {β ∈ s | monomialWeight p β ≤ L}
  let η (β : WittIndex ι n →₀ ℕ) : ℝ := if monomialWeight p β ≤ L then L / N else 0
  have entry (k β : s) : W k β ∈ smallOn 𝒟 (d, η β) := by
    obtain ⟨x, row_eq, no_room⟩ := rows k
    have heavy : (N + 1) * L ≤ x.y + monomialWeight p x.α := by lia
    exact row_eq ▸ taylorRow_mem_smallOn hN x.mem (le_of_add_le_left x.le) heavy β
  have small : W.det ∈ smallOn 𝒟 (s.card * d, ∑ β : s, η β) := by
    simpa [← prod_mk_sum] using! Matrix.det_mem_graded_sum_add_sum (smallOn 𝒟)
      (r := 0) (c := fun β : s ↦ (d, η β)) (by simpa using entry)
  have sum_eq : ∑ β : s, η β = low.card * (L / N) := by
    simp [s.sum_attach η, η, Finset.sum_ite, low]
  have share : s.card ≤ (N + 2) ^ t * low.card :=
    ht ▸ Finsupp.card_le_pow_mul_card_weight_le (N + 1).succ_pos fun _ ↦ mem_exponentsOutside
  have low_pos : 0 < low.card := Finset.card_pos.2 ⟨0, by simp [low, s]⟩
  refine ⟨low.card * (L / N), by positivity, W.det, mem, ne, smallOn_mono ?_ sum_eq.ge small⟩
  calc (s.card * d : ℝ)
    _ ≤ (N + 2) ^ t * low.card * ((N + 2) * L) := mod_cast Nat.mul_le_mul_right d share
    _ = (N + 2) ^ (t + 2) * (low.card * (L / (N + 2))) := by rw [pow_add]; field_simp
    _ ≤ (N + 2) ^ (t + 2) * (low.card * (L / N)) := by gcongr; simp
end WittJet
end
end
end

section
section
open MvPolynomial Valuation Real
open scoped NNReal
namespace WittJet
section Descent
variable {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] {n : ℕ}
  {F Q : JetRing K ι n} {S : Set (WittIndex ι n)} {y : WittIndex ι n}
variable (ι n) in
abbrev firstCoords : Set (WittIndex ι n) := {v | (v.2 : ℕ) = 0}
theorem isLowerSet_firstCoords : IsLowerSet (firstCoords ι n) := by
  rintro _ _ ⟨l, i, j, hij⟩ (hj : (j : ℕ) = 0)
  show (i : ℕ) = 0
  omega
section
variable [CharP K p] {c d : ℝ} (hF : F ∈ (weightValuation p K ι n).ball K c)
  (killed : ∀ I ≠ 0, monomialWeight p I < d → hasseDeriv p K I F = 0) (lt : c < p * d)
include hF killed lt
theorem translate_nsmul_eq_self_of_lt (y : ι → WittVector p K) : translate n (p • y) F = F := by
  let τ : AddChar (ι → WittVector p K) (Module.End K (JetRing K ι n)) :=
    { toFun y := (translate n y).toLinearMap
      map_zero_eq_one' := LinearMap.ext translate_zero
      map_add_eq_mul' _ _ := LinearMap.ext fun _ ↦ (translate_translate ..).symm }
  have commute (I) : Commute (hasseDeriv p K I) (τ y - 1) :=
    .sub_right (LinearMap.ext (by simp [τ, translate_hasseDeriv])) (.one_right _)
  have lowers (k : ℕ) : ((τ y - 1) ^ k) F ∈ (weightValuation p K ι n).ball K (c - k * d) := by
    induction k with
    | zero => simpa using hF
    | succ k ih =>
      rw [pow_succ']
      refine translate_sub_mem y fun I ne ↦ ?_
      obtain low | high := lt_or_ge (monomialWeight p I : ℝ) d
      · rw [← Module.End.mul_apply, ((commute I).pow_right k).eq]
        simp [killed I ne low]
      · exact ball_mono (by push_cast; linarith) (hasseDeriv_mem_ball_weightValuation ih I)
  have zero : ((τ y - 1) ^ p) F = 0 :=
    by_contra fun ne ↦ by linarith [nonneg_of_mem_ball (one_le_weightValuation ne) (lowers p)]
  have := charP_of_injective_algebraMap (algebraMap K (Module.End K (JetRing K ι n))).injective p
  rw [sub_pow_char_of_commute _ (Commute.one_right _), one_pow, ← τ.map_nsmul_eq_pow] at zero
  exact eq_of_sub_eq_zero zero
theorem rename_eq_self_of_lt [PerfectField K] [Infinite K] :
    rename (fun v ↦ ⟨v.1, 0, v.2.pos⟩) F = F := by
  refine eval_injective (p := p) (funext fun x ↦ ?_)
  let x' (l) := WittVector.mk p fun _ ↦ (x l).coeff 0
  have dvd (l) : (p : WittVector p K) ∣ x l - x' l := WittVector.natCast_dvd_sub_iff.2 rfl
  choose y hy using dvd
  calc eval K n x (rename _ F)
    _ = eval K n x' F := by simp [eval, aeval_rename, x', Function.comp_def]
    _ = eval K n x' (translate n (p • y) F) := by rw [translate_nsmul_eq_self_of_lt hF killed lt]
    _ = eval K n x F := by simp [eval_translate_eq_eval_add, Pi.add_def, ← hy]
theorem mem_supported_firstCoords_of_lt [PerfectField K] [Infinite K] :
    F ∈ supported K (firstCoords ι n) := mem_supported.2 fun v hv ↦ by
  rw [← rename_eq_self_of_lt hF killed lt] at hv
  obtain ⟨v, -, rfl⟩ := mem_vars_rename _ _ hv
  rfl
end
theorem hasseDeriv_eq_zero_of_dvd {I} (hI : I ≠ 0) (dvd : F ∣ hasseDeriv p K I F) :
    hasseDeriv p K I F = 0 := by
  obtain ⟨H, eq⟩ := dvd
  by_contra ne
  obtain ⟨hF, hH⟩ := mul_ne_zero_iff.1 (eq.symm.trans_ne ne)
  have lighter := eq ▸ hasseDeriv_mem_ball_weightValuation (mem_ball_log F) I
  have negative : H ∈ (weightValuation p K ι n).ball K (-monomialWeight p I) := by
    simpa using mul_mem_ball_iff.1 lighter (one_pos.trans_le (one_le_weightValuation hF)).ne'
  simpa [(monomialWeight_pos hI).ne'] using nonneg_of_mem_ball (one_le_weightValuation hH) negative
variable {A : Type} [CommRing A] [IsDomain A] [Algebra K A] {x : ι → WittVector p A} {w η : ℝ}
open Classical in
variable (x) in
noncomputable abbrev orderValuation : Valuation (JetRing K ι n) ℝ≥0 := wittDiscNorm 1 x (-1)
theorem mem_ball_orderValuation : F ∈ (orderValuation x).ball K (-η) ↔
    ∀ I, monomialWeight p I < η → eval K n x (hasseDeriv p K I F) = 0 := by
  have unfolded : F ∈ (orderValuation x).ball K (-η) ↔
      ∀ I, eval K n x (hasseDeriv p K I F) ≠ 0 → η ≤ monomialWeight p I := by
    simp [mem_ball_wittDiscNorm, coeff_translate, mem_ball_one]
  simp only [unfolded, ← not_lt, not_imp_not]
variable [CharP K p] [PerfectField K] [Infinite K]
theorem mul_order_le_weight (misses : ∀ G ∈ supported K S, eval K n x G = 0 → G = 0)
    (first : firstCoords ι n ⊆ S) (hy : y ∉ S) (hS : IsLowerSet (insert y S)) (hF : F ≠ 0)
    (hFS : F ∈ supported K (insert y S)) (weight_le : F ∈ (weightValuation p K ι n).ball K w)
    (order_ge : F ∈ (orderValuation x).ball K (-η)) : p * η ≤ w := by
  classical
  by_contra! lt
  have pos : 0 < η := pos_of_mul_pos_right
    ((nonneg_of_mem_ball (one_le_weightValuation hF) weight_le).trans_lt lt) p.cast_nonneg
  have zero : eval K n x F = 0 := by simpa using mem_ball_orderValuation.1 order_ge 0 (by simpa)
  let φ := rename (R := K) (Subtype.val : ↑(insert y S) → _)
  have mem_iff {G} : G ∈ supported K (insert y S) ↔ G ∈ φ.range := by rw [supported_eq_range_rename]
  obtain ⟨F, rfl⟩ : ∃ f, φ f = F := mem_iff.1 hFS
  obtain ⟨f, prime, zero_iff⟩ : ∃ f, Prime f ∧ ∀ g, eval K n x (φ g) = 0 ↔ f ∣ g := by
    have independent := algebraicIndependent_comp_subtype.2 misses
    simp only [φ, eval, aeval_rename] at zero ⊢
    exact independent.exists_prime_forall_aeval_eq_zero_iff_dvd
      (ne_zero_of_map hF <| ·.eq_zero_of_aeval_eq_zero F zero)
      (Set.subtypeInsertEquivOption hy).symm
  obtain ⟨k, g, not_dvd, rfl⟩ := WfDvdMonoid.max_power_factor (ne_zero_of_map hF) prime.irreducible
  have g_ne : eval K n x (φ g) ≠ 0 := mt (zero_iff g).1 not_dvd
  have hk : k ≠ 0 := fun eq ↦ g_ne (by simpa [eq] using zero)
  rw [map_mul, map_pow] at weight_le order_ge
  have f_weight : φ f ∈ (weightValuation p K ι n).ball K (w / k) :=
    mem_ball_div_of_pow_mul_mem hk (one_le_weightValuation (ne_zero_of_map g_ne)) weight_le
  have order_zero : 1 ≤ orderValuation x (φ g) := by
    refine le_trans ?_ (le_supTerms _ _ (translate n x (φ g)) 0)
    simp [one_apply_def]
    split_ifs with heq
    · change MvPolynomial.coeff 0 (translate n x (φ g)) = 0 at heq
      exact (g_ne (by simpa [coeff_translate] using heq)).elim
    · exact le_rfl
  have f_order : φ f ∈ (orderValuation x).ball K (-(η / k)) :=
    neg_div _ η ▸ mem_ball_div_of_pow_mul_mem hk order_zero order_ge
  have killed (I) (hI : I ≠ 0) (light : monomialWeight p I < η / k) :
      hasseDeriv p K I (φ f) = 0 := by
    obtain ⟨h, eq⟩ : ∃ h, φ h = hasseDeriv p K I (φ f) :=
      mem_iff.1 (hasseDeriv_mem_supported hS (mem_iff.2 ⟨f, rfl⟩) I)
    have h_zero : eval K n x (φ h) = 0 := eq ▸ mem_ball_orderValuation.1 f_order I light
    exact hasseDeriv_eq_zero_of_dvd hI (eq ▸ map_dvd φ ((zero_iff h).1 h_zero))
  have mem : φ f ∈ supported K S := supported_mono first <|
    mem_supported_firstCoords_of_lt f_weight killed (by rw [← mul_div_assoc]; gcongr)
  exact hF (by simp [misses _ mem ((zero_iff f).2 dvd_rfl), hk])
theorem HasEliminant.exists_mem_supported_mem_span_hasseDeriv {γ θ C : ℝ}
    (h : HasEliminant (discsOfType p Q (γ, θ)) (insert y S) C) (lt : C < p)
    (first : firstCoords ι n ⊆ S) (hy : y ∉ S) (hS : IsLowerSet (insert y S)) :
    ∃ G ∈ supported K S, G ≠ 0 ∧
      G ∈ Ideal.span {D | ∃ I, monomialWeight p I < θ ∧ hasseDeriv p K I Q = D} := by
  classical
  by_contra! misses
  obtain ⟨𝔮, prime, le, disjoint⟩ := Ideal.exists_le_prime_disjoint _
    ((supported K S).toSubmonoid ⊓ nonZeroDivisors _)
    (Set.disjoint_left.2 fun G mem hG ↦ misses G hG.1 (nonZeroDivisors.ne_zero hG.2) mem)
  obtain ⟨x, eval_x⟩ := exists_eval_eq (p := p) (Ideal.Quotient.mkₐ K 𝔮)
  have eq_zero_iff (G) : eval K n x G = 0 ↔ G ∈ 𝔮 := by
    rw [eval_x, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  have independent (G) (hG : G ∈ supported K S) (zero : eval K n x G = 0) : G = 0 := by
    simpa [hG] using Set.disjoint_left.1 disjoint ((eq_zero_iff G).1 zero)
  have Q_mem : Q ∈ (orderValuation x).ball K (-θ) := mem_ball_orderValuation.2 fun I light ↦
    (eq_zero_iff _).2 (le (Ideal.subset_span ⟨I, light, rfl⟩))
  let D : Disc p ι K n := { v := 1, x, σ := 0, ρ := 1, size_le _ _ _ := by simp [mem_ball_one] }
  have type_eq (a e) : D.ofType (a, e) = (orderValuation x).ball K (-e) := by simp [D, Disc.ofType]
  obtain ⟨η, pos, R, hRS, hR, small⟩ := h
  have R_mem : R ∈ (orderValuation x).ball K (-η) :=
    (type_eq ..).le (small.2 D ((type_eq ..).ge Q_mem))
  have order_le : p * η ≤ C * η :=
    mul_order_le_weight independent first hy hS hR hRS small.1 R_mem
  exact order_le.not_gt (mul_lt_mul_of_pos_right lt pos)
theorem exists_eliminant_of_isLowerSet [Finite ι] {γ N t : ℕ} (hQ : Q ∈ totalWeightLE p K n γ)
    (hQ₀ : Q ≠ 0) (hN : 0 < N) (hγ : 0 < γ) (hp : (N + 2) ^ (t + 2) < p)
    (first : firstCoords ι n ⊆ S) (hS : IsLowerSet S) (ht : Sᶜ.ncard = t) :
    HasEliminant (discsOfType p Q (γ, (t + 1) * (γ / N))) S ((N + 2) ^ (t + 2)) := by
  have self (θ) : Q ∈ smallOn (discsOfType p Q (γ, θ)) (γ, θ) :=
    ⟨mem_ball_weightValuation_natCast.2 hQ, fun _ ↦ id⟩
  induction t generalizing S with
  | zero =>
    have eq_univ : S = .univ := by simpa using (Set.ncard_eq_zero (Set.toFinite _)).1 ht
    exact exists_eliminant hN hγ hS ht (by simp [eq_univ]) hQ₀
      (Ideal.subset_span (by simpa using self _))
  | succ t ih =>
    obtain ⟨y, lowest⟩ := Sᶜ.toFinite.exists_minimal (Set.nonempty_of_ncard_ne_zero (by omega))
    have compl_eq : (insert y S)ᶜ = Sᶜ \ {y} := by grind
    have lower : IsLowerSet (insert y S) := by
      simpa [← compl_eq] using hS.compl.erase fun _ ↦ lowest.eq_of_le
    have card_eq : (insert y S)ᶜ.ncard = t := by
      rw [compl_eq, Set.ncard_sdiff_singleton_of_mem lowest.prop, ht, t.add_sub_cancel]
    replace hp : (N + 2) ^ (t + 2) < p :=
      (Nat.pow_le_pow_right (N + 1).succ_pos (by omega)).trans_lt hp
    have before :
        HasEliminant (discsOfType p Q (γ, (t + 1) * (γ / N))) (insert y S) ((N + 2) ^ (t + 2)) :=
      ih hp (first.trans (Set.subset_insert ..)) lower card_eq
    obtain ⟨G, hGS, G_ne, mem⟩ :=
      before.exists_mem_supported_mem_span_hasseDeriv (mod_cast hp) first lowest.prop lower
    refine exists_eliminant hN hγ hS ht hGS G_ne (Ideal.span_mono ?_ mem)
    rintro _ ⟨I, light, rfl⟩
    exact hasseDeriv_mem_smallOn (self _) le_rfl (by push_cast; linarith)
end Descent
section Lowering
variable {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] [CharP K p] [PerfectField K] [Finite ι]
  {n : ℕ} {F : JetRing K ι n}
theorem exists_hasseDeriv_eq_pow (hF : F ≠ 0) (first : F ∈ supported K (firstCoords ι n)) (f : ℕ) :
    ∃ H ≠ 0, ∃ I,
      monomialWeight p I ≤ Nat.card (WittIndex ι n) * p ^ f ∧ hasseDeriv p K I F = H ^ p ^ f := by
  classical
  let rem (b : WittIndex ι n →₀ ℕ) := b.mapRange (· % p ^ f) (by simp)
  let root (b) := monomial (b ⌊/⌋ p ^ f) ((iterateFrobeniusEquiv K p f).symm (F.coeff b))
  have term (b) : monomial (rem b) 1 * root b ^ p ^ f = monomial b (F.coeff b) := by
    have divide : rem b + p ^ f • (b ⌊/⌋ p ^ f) = b := Finsupp.ext fun _ ↦ Nat.mod_add_div ..
    rw [monomial_pow, monomial_mul, divide, one_mul, ← iterateFrobeniusEquiv_def,
      RingEquiv.apply_symm_apply]
  obtain ⟨a, ha, heaviest⟩ := F.support.exists_max_image (monomialWeight p <| rem ·)
    (support_nonempty.2 hF)
  set I := rem a
  have lt (v) : I v < p ^ f := Nat.mod_lt _ (NeZero.pos _)
  let H := ∑ b ∈ F.support with rem b = I, root b
  refine ⟨H, fun zero ↦ ?ne, I, ?weight, ?deriv⟩
  case deriv =>
    rw [sum_pow_char_pow, Finset.sum_filter, congrArg (hasseDeriv p K I) F.as_sum, map_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [← term, hasseDeriv_mul_pow_char_pow_of_lt lt, hasseDeriv_eq_coeff_taylor,
      coeff_taylor_monomial (heaviest b hb), boole_mul]
  case ne =>
    have terms : monomial I 1 * H ^ p ^ f =
        ∑ b ∈ F.support with rem b = I, monomial b (F.coeff b) := by
      rw [sum_pow_char_pow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b hb ↦ (Finset.mem_filter.1 hb).2 ▸ term b
    refine mem_support_iff.1 ha ?_
    simpa [zero, NeZero.ne, coeff_sum, coeff_monomial, I] using congr(($terms.symm).coeff a)
  case weight =>
    have first_of_mem (v) (hv : v ∈ I.support) : (v.2 : ℕ) = 0 :=
      mem_supported.1 first ((mem_vars_iff_mem_support v).2 ⟨a, ha, Finsupp.support_mapRange hv⟩)
    calc monomialWeight p I
      _ ≤ I.support.card * p ^ f := Finset.sum_le_card_nsmul _ _ _ fun v hv ↦ by
        simpa [coordWeight, first_of_mem v hv] using (lt v).le
      _ ≤ Nat.card (WittIndex ι n) * p ^ f := by
        grw [← Set.ncard_le_card ↑I.support, Set.ncard_coe_finset]
theorem HasEliminant.exists_mem_smallOn_order_one {𝒟 : Set (Disc p ι K n)} {κ : ℝ}
    (h : HasEliminant 𝒟 (firstCoords ι n) κ) :
    ∃ H ≠ 0, H ∈ smallOn 𝒟 ((Nat.card (WittIndex ι n) + 2) * κ, 1) := by
  obtain ⟨η, hη, F, first, hF, small⟩ := h
  set b := Nat.card (WittIndex ι n)
  obtain ⟨f, large⟩ : ∃ f : ℕ, η < p ^ f :=
    pow_unbounded_of_one_lt _ (mod_cast (Fact.out : p.Prime).one_lt)
  let i := ⌊(b + 2) * p ^ f / η⌋₊
  have upper : i * η ≤ (b + 2) * p ^ f := (le_div_iff₀ hη).1 (Nat.floor_le (by positivity))
  have lower : (b + 2) * p ^ f < (i + 1) * η := (div_lt_iff₀ hη).1 (Nat.lt_floor_add_one _)
  obtain ⟨H, ne, I, hI, deriv_eq⟩ :=
    exists_hasseDeriv_eq_pow (p := p) (pow_ne_zero i hF) (pow_mem first i) f
  have order_le : p ^ f ≤ i * η - monomialWeight p I := by
    rify at hI
    linarith
  have power : F ^ i ∈ smallOn 𝒟 (κ * (i * η), i * η) := by
    simpa [mul_left_comm] using SetLike.pow_mem_graded i small
  have hκ : 0 ≤ κ :=
    nonneg_of_mul_nonneg_left (nonneg_of_mem_ball (one_le_weightValuation hF) small.1) hη
  have deriv_mem : H ^ p ^ f ∈ smallOn 𝒟 (κ * ((b + 2) * p ^ f), p ^ f) :=
    deriv_eq ▸ hasseDeriv_mem_smallOn power (by gcongr) order_le
  exact ⟨H, ne, mem_smallOn_of_pow_mem (NeZero.ne (p ^ f))
    (by simpa [mul_comm, mul_left_comm] using deriv_mem)⟩
end Lowering
variable {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] {m : ℕ} {Q : JetRing K ι (m + 1)}
  [CharP K p] [PerfectField K] [Infinite K] [Fintype ι] [Nonempty ι] {N θ : ℕ} (hN : 0 < N)
  (hθ : 0 < θ) (hQ : Q ≠ 0) (hp : eliminationDegree (Fintype.card ι * (m + 1)) N < p)
  (degree : Q ∈ totalWeightLE p K _ (N * θ))
include hN hθ hQ hp degree
theorem exists_mem_smallOn_eliminationDegree :
    ∃ H ≠ 0, H ∈ smallOn (discsOfType p Q ((N * θ : ℕ), θ)) ((eliminationDegree (Fintype.card ι * (m + 1)) N), 1) := by
  let b := Nat.card (WittIndex ι (m + 1))
  let t := (firstCoords ι (m + 1))ᶜ.ncard
  let N' := (t + 1) * N
  have t_lt : t < b := Set.ncard_lt_card (by simp [Set.eq_univ_iff_forall])
  have order_eq : (t + 1) * ((N * θ : ℕ) / N' : ℝ) = θ := by
    push_cast [N']
    field
  have le_κ : (b + 2) * (N' + 2) ^ (t + 2) ≤ (eliminationDegree (Fintype.card ι * (m + 1)) N) :=
    calc _ ≤ (b * N + 2) * (b * N + 2) ^ (b + 1) := by
          gcongr (?_ + 2) * (?_ * N + 2) ^ ?_ <;> nlinarith
      _ = (eliminationDegree (Fintype.card ι * (m + 1)) N) := by simp [b, eliminationDegree, pow_succ' _ (_ + 1)]
  have ratio_lt : (N' + 2) ^ (t + 2) < p :=
    ((Nat.le_mul_of_pos_left _ (by omega)).trans le_κ).trans_lt hp
  have eliminant : HasEliminant (discsOfType p Q ((N * θ : ℕ), θ)) (firstCoords ι (m + 1))
      ((N' + 2) ^ (t + 2)) :=
    order_eq ▸ exists_eliminant_of_isLowerSet degree hQ (by positivity) (by positivity) ratio_lt
      le_rfl isLowerSet_firstCoords rfl
  obtain ⟨H, ne, mem⟩ := eliminant.exists_mem_smallOn_order_one
  exact ⟨H, ne, smallOn_mono (mod_cast le_κ) le_rfl mem⟩
theorem jet_elimination :
    ∃ h : MvPolynomial ι K, h ≠ 0 ∧ h.totalDegree ≤ (eliminationDegree (Fintype.card ι * (m + 1)) N) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (v : Valuation S ℝ≥0) [v.IsTrivialOn K]
        {x : ι → WittVector p S} {σ ρ : ℝ}, 0 ≤ σ → 0 ≤ ρ → (∀ l, v.WittSizeLE K (m + 1) σ (x l)) →
          v.HasOrderAt x θ (θ * (N * σ - ρ)) Q →
          aeval (fun l ↦ (x l).coeff 0) h ∈ v.ball K ((eliminationDegree (Fintype.card ι * (m + 1)) N) * σ - ρ) := by
  obtain ⟨H, ne, weight_le, small⟩ :=
    exists_mem_smallOn_eliminationDegree hN hθ hQ hp degree
  let h := rename Sigma.fst H
  have eq : rename (⟨·, 0⟩) h = H := (rename_rename ..).trans <| rename_eq_self_of_lt (d := 1)
    weight_le (fun I hI ↦ by simp [(monomialWeight_pos hI).ne']) (by simpa)
  have degree_le : h.totalDegree ≤ (eliminationDegree (Fintype.card ι * (m + 1)) N) := (totalDegree_rename_le ..).trans
    (totalDegree_le_of_mem_totalWeightLE (mem_ball_weightValuation_natCast.1 weight_le))
  refine ⟨h, ne_zero_of_map (eq.trans_ne ne), degree_le, fun S _ _ v _ x σ ρ hσ hρ hx order ↦ ?_⟩
  have value_eq : aeval (fun l ↦ (x l).coeff 0) h = eval K _ x H := by
    rw [← eq]
    simp [eval, aeval_rename, Function.comp_def]
  let D : Disc p ι K (m + 1) := { v, x, σ := .mk σ hσ, ρ := .mk ρ hρ, size_le := hx }
  have on_unit_disc : Q ∈ (v.wittDiscNorm x 0).ball K ((N * θ : ℕ) * σ) :=
    mem_ball_wittDiscNorm_of_mem_totalWeightLE hσ hx hσ degree
  have Q_mem : Q ∈ D.ofType ((N * θ : ℕ), θ) :=
    HasOrderAt.mem_ball (order.mono (le_of_eq (by simp [D]; ring))) hρ on_unit_disc
  have on_disc : H ∈ D.ofType ((eliminationDegree (Fintype.card ι * (m + 1)) N), 1) := small D Q_mem
  simpa [D, value_eq, coeff_translate] using mem_ball_wittDiscNorm.1 on_disc 0
end WittJet
end

section
open MvPolynomial WittJet Valuation
namespace WittVanishing
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectField K] [Infinite K]
  {n : ℕ} (hn : 0 < n)
include hn
theorem eq_zero_of_forall_mem_vanishingOrderGE {N δ : ℕ} (hN : 0 < N) (hδ : 0 < δ)
    (hp : eliminationDegree n N < p) {Q : JetRing K Unit n}
    (degree : Q ∈ weightLE K (normalizedWeight p 1) (N * δ : ℕ))
    (order : ∀ a ≤ eliminationDegree n N,
      Q ∈ vanishingOrderGE (fun _ ↦ (a : WittVector p K)) (normalizedWeight p 1) δ) :
    Q = 0 := by
  classical
  by_contra hQ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  rw [weightLE_normalizedWeight_one, mul_assoc] at degree
  obtain ⟨h, ne_zero, degree_le, small⟩ :=
    jet_elimination hN (by positivity [NeZero.pos p]) hQ (by simpa using hp) degree
  rw [Fintype.card_unit, one_mul] at degree_le
  obtain ⟨a, a_le, ne⟩ := exists_eval_add_natCast_ne_zero ne_zero degree_le
    ((CharP.natCast_injOn_Iio K p).mono (Set.Iic_subset_Iio.2 hp)) 0
  let x (l : Unit) : WittVector p K := a l
  have low_zero (I) (low : WittJet.monomialWeight p I < δ * p ^ m) :
      (translate _ x Q).coeff I = 0 := notMem_support_iff.1 fun mem ↦ low.not_ge <| by
    have le : δ ≤ (WittJet.monomialWeight p I / p ^ m : ℝ) :=
      (mem_weightGE.1 (order (a ()) (a_le ())) I mem).trans_eq (weight_normalizedWeight ..)
    exact mod_cast (le_div_iff₀ (by positivity [NeZero.pos p])).1 le
  let v : Valuation K NNReal := 1
  have value : MvPolynomial.eval (fun l ↦ (a l : K)) h ∈ v.ball K (-1) := by
    simpa [x, ← WittVector.constantCoeff_apply] using
      small K v (x := x) le_rfl zero_le_one (fun _ ↦ .const _) fun I low ↦ by simp [low_zero I low]
  have nonneg : (0 : ℝ) ≤ -1 := mem_ball_one.1 value (by simpa using ne)
  exact nonneg.not_gt neg_one_lt_zero
theorem eval_eq_zero_of_vanishingOrderGE_on_line {ι κ : Type} [DecidableEq ι] {d e δ : ℕ}
    (pos : 0 < d * e) (hδ : 0 < δ) (hp : eliminationDegree n (d * e) < p)
    {Ξ : κ → MvPolynomial ι (WittVector p K)} (degree_le : ∀ c, (Ξ c).totalDegree ≤ d)
    {P : JetRing K κ n} (degree : P ∈ weightLE K (normalizedWeight p 1) (e * δ : ℕ))
    {x : ι → WittVector p K} {l : ι} (order : ∀ a ≤ eliminationDegree n (d * e),
      P ∈ vanishingOrderGE (fun c ↦ (Ξ c).eval (Function.update x l a)) (normalizedWeight p 1) δ) :
    eval K _ (fun c ↦ (Ξ c).eval x) P = 0 := by
  let y := Function.update (C ∘ x) l (X ())
  have y_degree (i) : (y i).totalDegree ≤ 1 := by by_cases i = l <;> simp [y, *]
  have value (a) : (fun i ↦ (y i).eval fun _ ↦ a) = Function.update x l a :=
    funext fun i ↦ by by_cases i = l <;> simp [y, *]
  let Q := pullback n y (pullback n Ξ P)
  have Q_degree : Q ∈ weightLE K (normalizedWeight p 1) (d * e * δ : ℕ) := by
    rw [weightLE_normalizedWeight_one] at degree ⊢
    exact weightLE_mono (le_of_eq (by ring))
      (pullback_mem_totalWeightLE y_degree (pullback_mem_totalWeightLE degree_le degree))
  have zero : Q = 0 := eq_zero_of_forall_mem_vanishingOrderGE hn pos hδ hp Q_degree fun a ha ↦
    pullback_mem_vanishingOrderGE (value a ▸ pullback_mem_vanishingOrderGE (order a ha))
  simpa [Q, value, eval_pullback, valueAt, WittVector.map_id] using
    congr(eval K _ (fun _ ↦ x l) $zero)
end WittVanishing
end
end

section
section
open MvPolynomial WittJet NumberField Size
noncomputable section
namespace WittVanishing
section
variable {A B η δ : Type} [CommRing A] [CommRing B] {m : ℕ} {den : δ → MvPolynomial η A}
  {I : Finset δ}
variable (m den) in
def homogenizedDen (o : Option η) (I : Finset δ) : MvPolynomial (Option η) A :=
  X o * homogenize none some m (∏ i ∈ I, den i)
variable {C : Set A} (mem : ∏ i ∈ I, den i ∈ smallPolysOver m C η)
include mem
theorem homogenizedDen_mem (o) : homogenizedDen m den o I ∈ smallPolysOver (1 + 2 * m) C _ :=
  mul_mem_smallPolyValues_add (X_mem_smallPolysOver o) (homogenize_mem_smallPolysOver mem _ _)
theorem eval₂_homogenizedDen (σ : A →+* B) {Γ : Option η → B} {x : η → B}
    (hΓ : ∀ l, Γ (some l) = x l * Γ none) (o) :
    eval₂ σ Γ (homogenizedDen m den o I) = Γ o * (Γ none ^ m * ∏ i ∈ I, eval₂ σ x (den i)) := by
  rw [homogenizedDen, eval₂_mul, eval₂_X, ← eval₂_prod,
    eval₂_homogenize (totalDegree_le_of_mem_smallPolysOver mem) σ hΓ]
end
variable {F ι : Type} [Field F]
variable (F ι) in
structure PolynomialSystem (n s k : ℕ) where
  denomExponent : ι → ℕ
  u : ι
  (PointIndex DenIndex : Type)
  [fintypeDenIndex : Fintype DenIndex]
  proj : Option PointIndex → ι
  den : DenIndex → MvPolynomial PointIndex (𝓞 F)
  denDegree : ℕ
  relation : ι → MvPolynomial ((ι ⊕ PointIndex) ⊕ DenIndex) (𝓞 F)
  denomExponent_pos : ∀ l, 0 < denomExponent l
  denomExponent_u : denomExponent u = 1
  denomExponent_proj : ∀ o, denomExponent (proj o) = denomExponent (proj none)
  add_le : ∀ l, denomExponent l + (1 + denDegree) * denomExponent (proj none) ≤ k
namespace PolynomialSystem
variable {n s k : ℕ} (D : PolynomialSystem F ι n s k)
instance : Fintype D.DenIndex := D.fintypeDenIndex
abbrev Entry : Type := (ι ⊕ D.PointIndex) ⊕ D.DenIndex
abbrev denWeight : ℕ := (1 + D.denDegree) * D.denomExponent (D.proj none)
theorem denWeight_lt : D.denWeight < k := by have := D.add_le D.u; rw [D.denomExponent_u] at this; unfold denWeight; omega
include D in
theorem k_pos : 0 < k := D.denWeight_lt.pos
variable [NumberField F] [Fintype ι]
abbrev atlas : Atlas (𝓞 F) (ι ⊕ D.PointIndex) D.DenIndex where
  J := Unit
  den i := rename .inr (D.den i)
  chartFamily _ :=
    { ChartIndex := Unit
      CoordIndex := ι
      coord _ l := X (.inl (.inl l))
      coordWeight l := D.denomExponent l + n
      multiplier _ := X (.inl (.inl D.u)) ^ k
      γ := k - 1 }
def HasVanishingChain (N : ℕ) : Prop :=
  ∃ 𝒯 : D.atlas.VanishingChain n s k, N < 𝒯.p ∧ ∀ l i, ∀ V ∈ 𝒯.T i,
    V.v.WittSizeLE (AlgebraicClosure (ZMod 𝒯.p)) n (-(k * V.bound)) (𝒯.value (D.relation l))
structure IsSolution (R : Subring (𝓞 F)) (t : ℕ) (Λ : ℝ) (M : 𝓞 F) (y : ι → 𝓞 F)
    (z : D.Entry → F) : Prop where
  den_mem : ∀ I, ∏ i ∈ I, D.den i ∈ smallPolysOver D.denDegree (R.logHouseBall Λ) _
  relation_mem : ∀ l, D.relation l ∈ smallPolysOver k (R.logHouseBall Λ) _
  mem : ∀ l, y l ∈ R.logHouseBall (D.denomExponent l * Real.log t + 1)
  isPoint : D.atlas.IsPoint (algebraMap _ F) z
  apply_inl : ∀ l, z (.inl (.inl l)) = y l
  apply_proj : ∀ l, y (D.proj (some l)) = z (.inl (.inr l)) * y (D.proj none)
  eval_den : eval (y ∘ D.proj) (homogenizedDen D.denDegree D.den none .univ) = M
  aeval_relation : ∀ l, aeval z (D.relation l) = 0
  apply_u : y D.u = t
theorem IsSolution.mono {D : PolynomialSystem F ι n s k} {R t Λ Λ' M y z}
    (h : D.IsSolution R t Λ M y z) (le : Λ ≤ Λ') : D.IsSolution R t Λ' M y z :=
  { h with
    den_mem I := smallPolysOver_mono le_rfl (R.logHouseBall_mono le) (h.den_mem I)
    relation_mem l := smallPolysOver_mono le_rfl (R.logHouseBall_mono le) (h.relation_mem l) }
end PolynomialSystem
variable [NumberField F] (R : Subring (𝓞 F)) (a s n k : ℕ) (Λ : ℝ)
def HasVanishing (M : 𝓞 F) (t : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (D : PolynomialSystem F ι n s k), Fintype.card ι ≤ a →
    ∀ y z, D.IsSolution R t Λ M y z → ∀ N, D.HasVanishingChain N
end WittVanishing
end
end
end

section
open NumberField Module Real MvPolynomial Size
open scoped NNReal
namespace WittVanishing
open OMA.R_wp_skolem_problem_R2_H1_R1_H1_R1_H1_R1_H2_R1
class TopVanishing (F : Type) [Field F] [NumberField F] : Prop where
  witness : (polynomialVanishing F).choose
variable {F : Type} [Field F] [NumberField F]
theorem small_as_predicate {A : Type} [CommRing A] {S : Set A} {g d : ℕ} {f : A}
    (h : IsSignedMonomialSum S g d f) (P : ℕ → ℕ → A → Prop)
    (base : ∀ {N d} (z : ℤ), z.natAbs ≤ N → P N d z)
    (plus : ∀ {N M d a b}, P N d a → P M d b → P (N+M) d (a+b))
    (mul : ∀ {N d x a}, x ∈ S → P N d a → P N (d+1) (x*a)) : P g d f := by
  induction h with
  | intCast z le => exact base z le
  | add _ _ a b => exact plus a b
  | mul_left h _ a => exact mul h a
set_option maxHeartbeats 600000 in
theorem vanishing_back [TopVanishing F] {a s n Y : ℕ} {Λ H : ℝ}
    (hn : 0 < n) (hy : 256*n ≤ Y) (ha : a ∈ Set.Ioc s Y) (hl : 0 ≤ Λ)
    (large : (Y : ℝ) ^ (2 ^ 35 * ((s + 3) ^ 2 * a * n)) *
        (1 + log (finrank ℚ F)) ^ (2 ^ 21 * n) ≤ H)
    (small : (Y : ℝ) ^ (2 ^ 13 * ((s + 3) ^ 2 * a * n)) * (Λ + logDegreeRootDiscr F) ≤ H)
    {M : 𝓞 F} (hm : M ∈ (⊤ : Subring (𝓞 F)).logHouseBall (Y ^ 12 * H - 1)) (ne : M ≠ 0) :
    ∃ t : ℕ, log t ∈ Set.Icc (H / Y ^ 8) (2 * (H / Y ^ 8)) ∧
        HasVanishing ⊤ a s n (Y ^ 20) Λ M t := by
  obtain ⟨t, ht, vanish⟩ := (polynomialVanishing F).choose_spec.mp TopVanishing.witness
    a s n Y Λ H hn hy ha hl large small M hm ne
  refine ⟨t, ht, ?_⟩
  intro ι fi D card y z sol N
  obtain ⟨p, big, hp, S, rS, alg, σ, x, T, projK, pt, bound, clear, tiny⟩ :=
    vanish ι D.denomExponent D.u D.PointIndex D.DenIndex D.proj D.den D.denDegree D.relation
      D.denomExponent_pos D.denomExponent_u D.denomExponent_proj D.add_le card y z
      (fun I => small_as_predicate (sol.den_mem I)) (fun i => small_as_predicate (sol.relation_mem i))
      sol.mem sol.isPoint sol.apply_inl sol.apply_proj sol.eval_den sol.aeval_relation sol.apply_u N
  letI := hp
  letI := rS
  letI := alg
  let Q (a : ℕ) : Set (BoundedValuation n x) := {V | (V.v, V.bound) ∈ T a}
  have lift (a : ℕ) (G : S) (hG : G ∈ valuesDegreeLE n (Y ^ 20) x)
      (works : ∀ V ∈ Q a, (D.atlas.chartFamily ()).ClearsPoles n (Y ^ 20) σ x V.v G) :
      (∀ V ∈ Q (a + 1), G ∈ V.decayGE (Y ^ 20)) ∧ (a < s → projK G = 0) := by
    have step := clear a G hG fun V hv =>
      works ⟨V.1, V.2, bound a V hv⟩ hv ()
    exact ⟨fun V hv => step.1 (V.v,V.bound) hv, step.2⟩
  exact ⟨⟨p, S, σ, x, pt, Q, projK, fun _ => lift⟩, big,
    fun i a V hv => tiny i a (V.v, V.bound) hv⟩
end WittVanishing
end

section
section
open NumberField Module Real
namespace WittVanishing
open OrderWithModulus
variable (F : Type) [Field F] [NumberField F]
variable {F} {a s n Y : ℕ} {Λ H : ℝ}
structure InVanishingRange (R : OrderWithModulus F) (a s n Y : ℕ) (Λ H : ℝ) : Prop where
  exists_hasVanishing : ∀ {M : 𝓞 F}, M ∈ R.logHouseBall (Y ^ 12 * H - 1) →
    M ≠ 0 → ∃ t : ℕ, log t ∈ Set.Icc (H / Y ^ 8) (2 * (H / Y ^ 8)) ∧
      HasVanishing R.toSubring a s n (Y ^ 20) Λ M t
  depth_pos : 0 < n
  mul_depth_le : 256 * n ≤ Y
  width_mem : a ∈ Set.Ioc s Y
  coeffSize_nonneg : 0 ≤ Λ
  degree_le : Y ^ (2 ^ 35 * ((s + 3) ^ 2 * a * n)) * (1 + log (finrank ℚ F)) ^ (2 ^ 21 * n) ≤ H
  exists_threshold : ∃ E, 1 ≤ E ∧
    Y ^ (2 ^ 13 * ((s + 3) ^ 2 * a * n)) * (Λ + E) ≤ H
  minkowskiThreshold_le : R.minkowskiThreshold ≤ H / Y ^ 2 / 2
namespace InVanishingRange
variable {R : OrderWithModulus F} (range : InVanishingRange R a s n Y Λ H)
include range
theorem size_pos : 0 < Y := by linarith [range.mul_depth_le, range.depth_pos]
theorem add_one_le : Λ + 1 ≤ H := by
  obtain ⟨E, hE, small⟩ := range.exists_threshold
  have nonneg := range.coeffSize_nonneg
  grw [hE, ← small]
  exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ (mod_cast range.size_pos))
def magnitudes : Magnitudes ![256, 1] where
  var := ![Y, H]
  le_var
    | 0 => show (256 : ℝ) ≤ Y from mod_cast by linarith [range.mul_depth_le, range.depth_pos]
    | 1 => by simpa using (show (1 : ℝ) ≤ H by linarith [range.add_one_le, range.coeffSize_nonneg])
instance : range.magnitudes.IsMonomial Y 1 (Pi.single 0 1) := range.magnitudes.isMonomial_var 0
instance : range.magnitudes.IsBoundedBy n |1| (Pi.single 0 1) :=
  have le : n ≤ Y := by linarith [range.mul_depth_le]
  range.magnitudes.boundedBy_of_nonneg_of_le (x := Y) (mod_cast le)
instance : range.magnitudes.IsMonomial H 1 (Pi.single 1 1) := range.magnitudes.isMonomial_var 1
theorem height_pos : 0 < H := range.magnitudes.pos_of_isMonomial
end InVanishingRange
variable [TopVanishing F]
theorem inVanishingRange_top (hn : 0 < n) (hY : 256 * n ≤ Y) (ha : a ∈ Set.Ioc s Y)
    (hΛ : 0 ≤ Λ) (large : Y ^ (2 ^ 35 * ((s + 3) ^ 2 * a * n)) *
      (1 + log (finrank ℚ F)) ^ (2 ^ 21 * n) ≤ H)
    (small : Y ^ (2 ^ 13 * ((s + 3) ^ 2 * a * n)) * (Λ + logDegreeRootDiscr F) ≤ H) :
    InVanishingRange (.top F) a s n Y Λ H where
  exists_hasVanishing := vanishing_back hn hY ha hΛ large small
  depth_pos := hn
  mul_depth_le := hY
  width_mem := ha
  coeffSize_nonneg := hΛ
  degree_le := large
  exists_threshold := ⟨_, one_le_logDegreeRootDiscr F, small⟩
  minkowskiThreshold_le := by
    have two_le : (2 : ℝ) ≤ Y := mod_cast by omega
    have pos : 0 < (s + 3) ^ 2 * a * n := by positivity [ha.1.pos]
    have le : (Y : ℝ) ^ 2 * 2 ≤ Y ^ (2 ^ 13 * ((s + 3) ^ 2 * a * n)) := by
      grw [two_le, ← pow_succ]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    have one_le := one_le_logDegreeRootDiscr F
    grw [minkowskiThreshold_top, div_div, le_div_iff₀' (by positivity), le, ← small, ← hΛ, zero_add]
end WittVanishing
end
end

section
section
open MvPolynomial NumberField Real Size Fintype
noncomputable section
namespace WittVanishing
variable {F : Type} [Field F] [NumberField F] {ι δ : Type} [Fintype ι] [Fintype δ]
  (𝒜 : Atlas (𝓞 F) ι δ) (R : OrderWithModulus F) (a s n Y : ℕ) (Λ H : ℝ) (x : ι ⊕ δ → F)
structure Gluing : Prop extends InVanishingRange R a s n Y Λ H where
  width_le : 𝒜.width ≤ a
  size : 𝒜.SizeLE Y (R.logHouseBall Λ)
  hasLargeMultipliers : 𝒜.HasLargeMultipliers R H (H / Y ^ 2) x
namespace Gluing
def extendedDen : δ ⊕ 𝒜.J → MvPolynomial (ι ⊕ 𝒜.J) (𝓞 F) :=
  Sum.elim (fun i ↦ rename .inl (𝒜.den i)) fun j ↦ X (.inr j)
variable {𝒜} {j : 𝒜.J}
def logQuotientBound : Option (Option (𝒜.chartFamily j).CoordIndex) → ℝ
  | none => -((𝒜.chartFamily j).γ + H / Y ^ 2 / 2)
  | some o => o.elim 0 (𝒜.chartFamily j).coordWeight
variable {R a s n Y Λ H x} (𝒢 : Gluing 𝒜 R a s n Y Λ H x)
include 𝒢
theorem card_le : card δ + card ι + card 𝒜.J ≤ Y := by
  grind [𝒢.width_le, 𝒢.width_mem.2, Atlas.width]
variable (j) in
theorem card_prod_le :
    card ((𝒜.chartFamily j).ChartIndex × Option (Option (𝒜.chartFamily j).CoordIndex)) ≤ Y := by
  grw [card_prod, card_option, card_option, ← 𝒢.width_mem.2, ← 𝒢.width_le, Atlas.width,
    ← Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ j), ← le_add_self]
variable (j) in
theorem card_chartIndex_le : card (𝒜.chartFamily j).ChartIndex ≤ Y :=
  (Fintype.card_le_of_surjective _ Prod.fst_surjective).trans (𝒢.card_prod_le j)
theorem coord_mem_smallPolysOver (f : (𝒜.chartFamily j).ChartIndex) :
    ∀ o : Option _, o.elim 1 ((𝒜.chartFamily j).coord f) ∈ smallPolysOver Y (R.logHouseBall Λ) _
  | none => one_mem_smallPolyValues
  | some i => 𝒢.size.coord j f i
omit 𝒢 in
variable (x) in
def chartValue (ϑ : F) (f : (𝒜.chartFamily j).ChartIndex) :
    Option (Option (𝒜.chartFamily j).CoordIndex) → F
  | none => ϑ / (aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) f))
  | some o => aeval x (o.elim 1 ((𝒜.chartFamily j).coord f))
variable (j) in
theorem exists_ne_zero_isNear_chartValue : ∃ ϑ ≠ 0, ∀ v : Place F, ∃ f, (aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) f)) ≠ 0 ∧
    ∀ o, R.IsNear (logQuotientBound Y H o) (chartValue x ϑ f o) v := by
  obtain ⟨chart, near, multiplier_ne, le_mean⟩ := 𝒢.hasLargeMultipliers.exists_chart j
  let r (v : Place F) := log (v.abs (aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) (chart v)))) + v.arch * logQuotientBound Y H (j := j) none
  have finite := hasFiniteSupport_log_abs_apply (fun f => aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) f)) chart
  have archFin := Place.hasFiniteSupport_arch (K := F)
  have volume : R.minkowskiThreshold ≤ placeAverage r := by
    rw [placeAverage_add, placeAverage_arch_mul, logQuotientBound]
    linarith [le_mean, 𝒢.minkowskiThreshold_le]
  obtain ⟨ϑ, ne_zero, ϑ_le⟩ : ∃ ϑ ≠ 0, ∀ v : Place F, v.abs ϑ ≤ exp (r v - R.modulusSize v) :=
    R.exists_ne_zero_abs_le (by fun_prop) (by simp [r, add_mem]) volume
  refine ⟨ϑ, ne_zero, fun v ↦ ⟨chart v, multiplier_ne v, fun
    | none => .of_abs_le ?_
    | some none => ?_
    | some (some i) => near v i⟩⟩
  ·
    have pos := v.abs.pos (multiplier_ne v)
    grw [chartValue, map_div₀, div_le_iff₀' pos, ϑ_le, add_sub_assoc, exp_add, exp_log pos]
  · simpa [chartValue] using! R.isNear_one v
variable (j) in
def commonMultiple : F := (𝒢.exists_ne_zero_isNear_chartValue j).choose
theorem commonMultiple_ne_zero : (commonMultiple j 𝒢) ≠ 0 :=
  (𝒢.exists_ne_zero_isNear_chartValue j).choose_spec.1
variable (j) in
theorem exists_isNear_chartValue (v : Place F) : ∃ f, (aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) f)) ≠ 0 ∧
    ∀ o, R.IsNear (logQuotientBound Y H o) (chartValue x (commonMultiple j 𝒢) f o) v :=
  (𝒢.exists_ne_zero_isNear_chartValue j).choose_spec.2 v
def extendedPoint : ι ⊕ 𝒜.J → F := Sum.elim (x ∘ .inl) (𝒢.commonMultiple ·)
theorem extendedDen_mul_inv : ∀ i, aeval 𝒢.extendedPoint (extendedDen 𝒜 i) *
    Sum.elim (x ∘ .inr) (𝒢.commonMultiple ·)⁻¹ i = 1
  | .inl i => by simpa [extendedDen, aeval_rename] using! 𝒢.hasLargeMultipliers.isPoint i
  | .inr j => by simp [extendedDen, extendedPoint, 𝒢.commonMultiple_ne_zero]
theorem abs_logQuotientBound_le :
    ∀ o : Option (Option (𝒜.chartFamily j).CoordIndex), |logQuotientBound Y H o| ≤ 2 * H
  | none => by
    grw [logQuotientBound, abs_neg, abs_add_le, 𝒢.hasLargeMultipliers.abs_γ_le]
    exact 𝒢.magnitudes.le_monomial
  | some none => abs_zero.trans_le 𝒢.magnitudes.pos_of_isMonomial.le
  | some (some i) => (𝒢.hasLargeMultipliers.abs_coordWeight_le j i).trans 𝒢.magnitudes.le_monomial
theorem affineAbsLogHeight_point_le : affineAbsLogHeight x ≤ Y * (2 * Y ^ 2 * H) := by
  have card_le := 𝒢.card_le
  have pos := 𝒢.height_pos
  have coords_le : affineAbsLogHeight (fun l ↦ x (.inl l)) ≤ Y * H :=
    affineAbsLogHeight_le_mul (by grind [card_sum]) 𝒢.hasLargeMultipliers.height_le
  have entry_le : ∀ l, absLogHeight₁ (x l) ≤ 2 * Y ^ 2 * H
    | .inl l => (𝒢.hasLargeMultipliers.height_le l).trans 𝒢.magnitudes.le_monomial
    | .inr i => calc absLogHeight₁ (x (.inr i))
      _ = absLogHeight₁ (aeval (fun l ↦ x (.inl l)) (𝒜.den i)) := by
          rw [eq_inv_of_mul_eq_one_right (𝒢.hasLargeMultipliers.isPoint i), absLogHeight₁_inv]
          rfl
      _ ≤ Y * (affineAbsLogHeight (fun l ↦ x (.inl l)) + (Λ + 1)) :=
          absLogHeight₁_aeval_le_of_mem_smallPolysOver 𝒢.coeffSize_nonneg (𝒢.size.den i) _
      _ ≤ Y * (Y * H + H) := by grw [coords_le, 𝒢.add_one_le]
      _ ≤ _ := 𝒢.magnitudes.le_monomial
  exact affineAbsLogHeight_le_mul (by grind [card_sum]) entry_le
theorem absLogHeight₁_aeval_le {P : MvPolynomial (ι ⊕ δ) (𝓞 F)}
    (hP : P ∈ smallPolysOver Y (R.logHouseBall Λ) _) :
    absLogHeight₁ (aeval x P) ≤ 3 * Y ^ 4 * H := by
  grw [absLogHeight₁_aeval_le_of_mem_smallPolysOver 𝒢.coeffSize_nonneg hP,
    𝒢.affineAbsLogHeight_point_le, 𝒢.add_one_le]
  exact 𝒢.magnitudes.le_monomial
variable (j) in
theorem absLogHeight₁_commonMultiple_le : absLogHeight₁ (commonMultiple j 𝒢) ≤ 4 * Y ^ 5 * H := by
  have pos := 𝒢.height_pos
  have local_le (v : Place F) : v.abs (commonMultiple j 𝒢) ≤ exp (v.arch * (2 * H) + log⁺ (⨆ f, v.abs (aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) f)))) := by
    obtain ⟨f, ne, near⟩ := 𝒢.exists_isNear_chartValue j v
    have quotient_le : v.abs ((commonMultiple j 𝒢) / (aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) f))) ≤ exp (v.arch * (2 * H)) := by
      grw [← le_of_abs_le (𝒢.abs_logQuotientBound_le none)]
      exact (near none).abs_le
    grw [← div_mul_cancel₀ (commonMultiple j 𝒢) ne, map_mul, quotient_le, v.abs_le_exp_posLog_iSup (fun f => aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) f)), exp_add]
  have multipliers_le : affineAbsLogHeight (fun f => aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) f)) ≤ Y * (3 * Y ^ 4 * H) :=
    affineAbsLogHeight_le_mul (𝒢.card_chartIndex_le j) fun f ↦
      𝒢.absLogHeight₁_aeval_le (𝒢.size.mult j f)
  have archFin := Place.hasFiniteSupport_arch (K := F)
  have logFin := (Place.hasFiniteSupport_log_iSup_abs
    (fun f => aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) f))).posLog
  grw [absLogHeight₁_le_placeAverage
      (fun _ ↦ add_nonneg (by positivity) posLog_nonneg) local_le, placeAverage_add,
    placeAverage_arch_mul, ← affineAbsLogHeight_eq_placeAverage, multipliers_le]
  exact 𝒢.magnitudes.le_monomial
theorem absLogHeight₁_chartValue_le (f : (𝒜.chartFamily j).ChartIndex) :
    ∀ o, absLogHeight₁ (chartValue x (commonMultiple j 𝒢) f o) ≤ 7 * Y ^ 5 * H
  | none => by
    grw [chartValue, absLogHeight₁_div_le, 𝒢.absLogHeight₁_commonMultiple_le,
      𝒢.absLogHeight₁_aeval_le (𝒢.size.mult j f)]
    exact 𝒢.magnitudes.le_monomial
  | some o =>
    (𝒢.absLogHeight₁_aeval_le (𝒢.coord_mem_smallPolysOver f o)).trans 𝒢.magnitudes.le_monomial
theorem exists_projectiveCoord : ∃ y : Option (ι ⊕ 𝒜.J) → 𝓞 F, y none ≠ 0 ∧
    (∀ l, y (some l) = 𝒢.extendedPoint l * y none) ∧
    ∀ o, y o ∈ R.logHouseBall (5 * Y ^ 6 * H) := by
  have pos := 𝒢.height_pos
  have height_le : affineAbsLogHeight 𝒢.extendedPoint ≤ Y * (4 * Y ^ 5 * H) :=
    affineAbsLogHeight_le_mul (by grind [𝒢.card_le, card_sum]) fun
      | .inl l => (𝒢.hasLargeMultipliers.height_le l).trans 𝒢.magnitudes.le_monomial
      | .inr j => 𝒢.absLogHeight₁_commonMultiple_le j
  refine R.exists_projective_coordinates _ ?_
  grw [height_le, 𝒢.minkowskiThreshold_le]
  exact 𝒢.magnitudes.le_monomial
def projectiveCoord : Option (ι ⊕ 𝒜.J) → 𝓞 F := 𝒢.exists_projectiveCoord.choose
theorem projectiveCoord_none_ne_zero : 𝒢.projectiveCoord none ≠ 0 :=
  𝒢.exists_projectiveCoord.choose_spec.1
theorem projectiveCoord_some (l) :
    𝒢.projectiveCoord (some l) = 𝒢.extendedPoint l * 𝒢.projectiveCoord none :=
  𝒢.exists_projectiveCoord.choose_spec.2.1 l
theorem projectiveCoord_mem (o) : 𝒢.projectiveCoord o ∈ R.logHouseBall (5 * Y ^ 6 * H) :=
  𝒢.exists_projectiveCoord.choose_spec.2.2 o
theorem prod_extendedDen_mem (I : Finset (δ ⊕ 𝒜.J)) :
    ∏ i ∈ I, extendedDen 𝒜 i ∈ smallPolysOver (Y ^ 2) (R.logHouseBall Λ) _ :=
  have den_mem : ∀ i, extendedDen 𝒜 i ∈ smallPolysOver Y (R.logHouseBall Λ) _
    | .inl i => rename_mem_smallPolysOver (𝒢.size.den i) _
    | .inr _ => smallPolysOver_mono 𝒢.size_pos subset_rfl (X_mem_smallPolysOver _)
  have card_le : card (δ ⊕ 𝒜.J) ≤ Y := by grind [𝒢.card_le, card_sum]
  smallPolysOver_mono (by grw [I.card_le_univ, card_le, sq]) subset_rfl
    (prod_mem_smallPolyValues_mul fun i _ ↦ den_mem i)
def integralDenProduct : 𝓞 F :=
  eval 𝒢.projectiveCoord (homogenizedDen (Y ^ 2) (extendedDen 𝒜) none .univ)
theorem integralDenProduct_ne_zero : 𝒢.integralDenProduct ≠ 0 := by
  have Γ_ne : (𝒢.projectiveCoord none : F) ≠ 0 := mod_cast 𝒢.projectiveCoord_none_ne_zero
  rw [← RingOfIntegers.coe_ne_zero_iff, integralDenProduct, eval₂_comp,
    eval₂_homogenizedDen (𝒢.prod_extendedDen_mem _) _ 𝒢.projectiveCoord_some]
  exact mul_ne_zero Γ_ne <| mul_ne_zero (pow_ne_zero _ Γ_ne) <|
    Finset.prod_ne_zero_iff.2 fun i _ ↦ left_ne_zero_of_mul_eq_one (𝒢.extendedDen_mul_inv i)
theorem integralDenProduct_mem_logHouseBall :
    𝒢.integralDenProduct ∈ R.logHouseBall (Y ^ 12 * H - 1) := by
  let B := 5 * Y ^ 6 * H
  have le : Λ ≤ B := (lt_add_one Λ).le.trans (𝒢.add_one_le.trans 𝒢.magnitudes.le_monomial)
  have value_mem : 𝒢.integralDenProduct ∈ R.logHouseBall ((1 + 2 * Y ^ 2 : ℕ) * (B + 1)) :=
    R.eval_mem_logHouseBall (homogenizedDen_mem (𝒢.prod_extendedDen_mem _) _)
      (𝒢.coeffSize_nonneg.trans le) le 𝒢.projectiveCoord_mem
  refine R.logHouseBall_mono ?_ value_mem
  push_cast
  exact le_sub_iff_add_le.2 𝒢.magnitudes.le_monomial
def denomBase : ℕ :=
  (𝒢.exists_hasVanishing 𝒢.integralDenProduct_mem_logHouseBall 𝒢.integralDenProduct_ne_zero).choose
theorem hasVanishing :
    HasVanishing R.toSubring a s n (Y ^ 20) Λ 𝒢.integralDenProduct (denomBase 𝒢) :=
  (𝒢.exists_hasVanishing 𝒢.integralDenProduct_mem_logHouseBall
    𝒢.integralDenProduct_ne_zero).choose_spec.2
theorem log_mem : log (denomBase 𝒢) ∈ Set.Icc (H / Y ^ 8) (2 * (H / Y ^ 8)) :=
  (𝒢.exists_hasVanishing 𝒢.integralDenProduct_mem_logHouseBall
    𝒢.integralDenProduct_ne_zero).choose_spec.1
theorem log_pos : 0 < log (denomBase 𝒢) := 𝒢.magnitudes.pos_of_isMonomial.trans_le 𝒢.log_mem.1
theorem mul_log_le_surplus : ((n + 1) * Y ^ 4 + 1) * log (denomBase 𝒢) ≤ H / Y ^ 2 / 2 := by
  grw [𝒢.log_mem.2]
  exact 𝒢.magnitudes.le_monomial
theorem le_mul_log : Y ^ 8 * H ≤ Y ^ 16 * log (denomBase 𝒢) := by
  grw [← 𝒢.log_mem.1]
  exact 𝒢.magnitudes.le_monomial
variable (j) in
structure Partition where
  term : (𝒜.chartFamily j).ChartIndex → Option (Option (𝒜.chartFamily j).CoordIndex) → 𝓞 F
  sum_eq : ∑ f, (term f (some none) : F) = (denomBase 𝒢) ^ Y ^ 16
  mul_eq (f o) : term f none * ((commonMultiple j 𝒢)⁻¹ * ((aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) f)) * chartValue x (commonMultiple j 𝒢) f (some o))) = term f (some o)
  mem (f o) : term f o ∈ R.logHouseBall (Y ^ 16 * log (denomBase 𝒢) + logQuotientBound Y H o + 1)
variable (j) in
theorem nonempty_partition : Nonempty (𝒢.Partition j) := by
  have pos := 𝒢.height_pos
  let Φ := (𝒜.chartFamily j).ChartIndex
  let η := Option (Option (𝒜.chartFamily j).CoordIndex)
  let z (i : Φ × η) := chartValue x (commonMultiple j 𝒢) i.1 i.2
  have height_le : affineAbsLogHeight z ≤ Y * (7 * Y ^ 5 * H) :=
    affineAbsLogHeight_le_mul (𝒢.card_prod_le j) fun i ↦ 𝒢.absLogHeight₁_chartValue_le i.1 i.2
  let W : 𝓞 F := (denomBase 𝒢) ^ Y ^ 16
  let B := Y ^ 16 * log (denomBase 𝒢)
  have W_mem : W ∈ R.logHouseBall B := by
    unfold B
    rw [← Nat.cast_pow]
    exact R.pow_mem_logHouseBall (R.natCast_mem_logHouseBall (le_exp_log _)) _
  have large (o : η) :
      card Φ + R.minkowskiThreshold + absLogHeight z ≤ B + logQuotientBound Y H o :=
    calc _ ≤ Y + H / Y ^ 2 / 2 + Y * (7 * Y ^ 5 * H) := by
          grw [𝒢.card_chartIndex_le, 𝒢.minkowskiThreshold_le, absLogHeight_le_affineAbsLogHeight,
            height_le]
      _ ≤ Y ^ 8 * H - 2 * H := le_sub_iff_add_le.2 𝒢.magnitudes.le_monomial
      _ ≤ B + logQuotientBound Y H o :=
          add_le_add 𝒢.le_mul_log (neg_le_of_abs_le (𝒢.abs_logQuotientBound_le o))
  choose chart ne near using 𝒢.exists_isNear_chartValue j
  obtain ⟨N, sum_eq, unused, integral⟩ : ∃ N : Φ → F, ∑ f, N f = W ∧
      (∀ f ∉ Set.range chart, N f = 0) ∧ ∀ f o,
        ∃ y ∈ R.logHouseBall (B + logQuotientBound Y H o + 1), y = N f * chartValue x (commonMultiple j 𝒢) f o :=
    R.exists_partition_of_unity chart near W_mem large
  choose term mem term_eq using integral
  have cancel (f) : N f * ((commonMultiple j 𝒢) / (aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) f))) * ((commonMultiple j 𝒢)⁻¹ * (aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) f))) = N f := by
    obtain zero | ne_zero := eq_or_ne (aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) f)) 0
    ·
      have unchosen : f ∉ Set.range chart := fun ⟨v, hv⟩ ↦ ne v (by rwa [hv])
      simp [unused f unchosen]
    · field_simp [𝒢.commonMultiple_ne_zero]
  exact ⟨{
    term, mem
    sum_eq := by simpa [term_eq, chartValue, W] using sum_eq
    mul_eq f o := by
      rw [term_eq, term_eq, chartValue]
      linear_combination chartValue x (commonMultiple j 𝒢) f (some o) * cancel f }⟩
variable (j) in
def partition : 𝒢.Partition j := (𝒢.nonempty_partition j).some
end Gluing
end WittVanishing
end
end

section
open MvPolynomial NumberField Real Size Fintype
noncomputable section
namespace WittVanishing.Gluing
variable {F : Type} [Field F] [NumberField F] {ι δ : Type} [Fintype ι] [Fintype δ]
  (𝒜 : Atlas (𝓞 F) ι δ) {R : OrderWithModulus F} {a s n : ℕ} (Y : ℕ) {Λ H : ℝ} {x : ι ⊕ δ → F}
inductive Coord : Type
  | base
  | clearedCoord (o : Option (ι ⊕ 𝒜.J))
  | partitionTerm (j : 𝒜.J) (f : (𝒜.chartFamily j).ChartIndex)
    (o : Option (Option (𝒜.chartFamily j).CoordIndex))
instance : Fintype (Coord 𝒜) := .ofEquiv _ (proxy_equiv% (Coord 𝒜))
open Coord
abbrev Entry : Type := (Coord 𝒜 ⊕ ι ⊕ 𝒜.J) ⊕ δ ⊕ 𝒜.J
abbrev ofAtlas : ι ⊕ δ → Entry 𝒜 := Sum.map (.inr ∘ .inl) .inl
variable {𝒜 Y} (𝒢 : Gluing 𝒜 R a s n Y Λ H x)
include 𝒢
def denomExponent : Coord 𝒜 → ℕ
  | base => 1
  | clearedCoord _ => Y ^ 16
  | partitionTerm _ _ o => ⌈Y ^ 16 + logQuotientBound Y H o / log (denomBase 𝒢)⌉₊
theorem denomExponent_mem : ∀ l, 𝒢.denomExponent l ∈ Set.Ioc 0 (2 * Y ^ 16)
  | base => ⟨one_pos, mod_cast (𝒢.magnitudes.le_monomial : (1 : ℝ) ≤ 2 * Y ^ 16)⟩
  | clearedCoord _ => ⟨pow_pos 𝒢.size_pos _, Nat.le_mul_of_pos_left _ two_pos⟩
  | partitionTerm _ _ o => by
    let b := logQuotientBound Y H o
    have small : |b / log (denomBase 𝒢)| ≤ Y ^ 16 / 2 := by
      rw [abs_div, abs_of_pos 𝒢.log_pos, div_le_iff₀ 𝒢.log_pos]
      calc |b| ≤ 2 * H := 𝒢.abs_logQuotientBound_le o
        _ ≤ Y ^ 8 * H / 2 := 𝒢.magnitudes.le_monomial
        _ ≤ Y ^ 16 / 2 * log (denomBase 𝒢) := by linarith [𝒢.le_mul_log]
    have pos : (0 : ℝ) < Y ^ 16 := 𝒢.magnitudes.pos_of_isMonomial
    rw [Set.mem_Ioc, denomExponent, Nat.ceil_pos, Nat.ceil_le]
    push_cast
    constructor <;> linarith [abs_le.1 small]
theorem denomExponent_partitionTerm_le {j} (f : (𝒜.chartFamily j).ChartIndex) (o) :
    𝒢.denomExponent (partitionTerm j f o) ≤ Y ^ 16 + logQuotientBound Y H o / log (denomBase 𝒢) + 1 :=
  (Nat.ceil_lt_add_one (Nat.ceil_pos.1 (𝒢.denomExponent_mem (partitionTerm j f o)).1).le).le
omit 𝒢 in
def chartProduct {j : 𝒜.J} (f : (𝒜.chartFamily j).ChartIndex)
    (o : Option (Option (𝒜.chartFamily j).CoordIndex)) : MvPolynomial (Entry 𝒜) (𝓞 F) :=
  X (.inl (.inl (partitionTerm j f none))) *
    match o with
    | none => 1
    | some o => X (.inr (.inr j)) *
        rename (ofAtlas 𝒜) ((𝒜.chartFamily j).multiplier f * o.elim 1 ((𝒜.chartFamily j).coord f))
omit 𝒢 in
variable (Y) in
def relation : Coord 𝒜 → MvPolynomial (Entry 𝒜) (𝓞 F)
  | clearedCoord (some (.inr j)) =>
      X (.inl (.inl base)) ^ Y ^ 16 - ∑ f : (𝒜.chartFamily j).ChartIndex, chartProduct f (some none)
  | partitionTerm j f o => X (.inl (.inl (partitionTerm j f o))) - chartProduct f o
  | _ => 0
abbrev gluedSystem : PolynomialSystem F (Coord 𝒜) n s (Y ^ 20) where
  denomExponent := 𝒢.denomExponent
  u := base
  PointIndex := ι ⊕ 𝒜.J
  DenIndex := δ ⊕ 𝒜.J
  proj := clearedCoord
  den := extendedDen 𝒜
  denDegree := Y ^ 2
  relation := relation Y
  denomExponent_pos l := (𝒢.denomExponent_mem l).1
  denomExponent_u := rfl
  denomExponent_proj _ := rfl
  add_le l := by
    grw [(𝒢.denomExponent_mem l).2, denomExponent]
    rify
    exact 𝒢.magnitudes.le_monomial
omit [NumberField F] 𝒢 in
theorem card_coord_le : card (Coord 𝒜) ≤ 𝒜.width := by
  rw [← card_congr (proxy_equiv% (Coord 𝒜))]
  simp +arith [Atlas.width]
theorem chartProduct_mem_smallPolysOver {j} (f : (𝒜.chartFamily j).ChartIndex) (o) :
    chartProduct f o ∈ smallPolysOver (1 + (1 + (Y + Y))) (R.logHouseBall Λ) _ := by
  refine mul_mem_smallPolyValues_add (X_mem_smallPolysOver _) ?_
  match o with
  | none => exact one_mem_smallPolyValues
  | some o =>
    let ρ := 𝒜.chartFamily j
    have product_mem :
        ρ.multiplier f * o.elim 1 (ρ.coord f) ∈ smallPolysOver (Y + Y) (R.logHouseBall Λ) _ :=
      mul_mem_smallPolyValues_add (𝒢.size.mult j f) (𝒢.coord_mem_smallPolysOver f o)
    exact mul_mem_smallPolyValues_add (X_mem_smallPolysOver _)
      (rename_mem_smallPolysOver product_mem _)
theorem relation_mem_smallPolysOver (l : Coord 𝒜) :
    relation Y l ∈ smallPolysOver (Y ^ 20) (R.logHouseBall Λ) _ := by
  have size_le : Y ^ 16 + 3 * Y + 3 ≤ Y ^ 20 := by
    rify
    exact 𝒢.magnitudes.le_monomial
  fun_cases relation Y l with
  | case1 j =>
    let Φ := (𝒜.chartFamily j).ChartIndex
    have sum_mem : ∑ f : Φ, chartProduct f (some none) ∈
        smallPolysOver (1 + (1 + (Y + Y)) + card Φ) (R.logHouseBall Λ) _ :=
      sum_mem_smallPolyValues_add_card fun f _ ↦ 𝒢.chartProduct_mem_smallPolysOver f _
    exact sub_mem_smallPolyValues_of_lt (X_pow_mem_smallPolysOver ..) sum_mem
      (by have := 𝒢.card_chartIndex_le j; lia)
  | case2 j f o =>
    exact sub_mem_smallPolyValues_of_lt (X_mem_smallPolysOver _)
      (𝒢.chartProduct_mem_smallPolysOver f o) (by lia)
  | case3 => exact zero_mem_smallPolyValues
def value : Coord 𝒜 → 𝓞 F
  | base => (denomBase 𝒢)
  | clearedCoord o => 𝒢.projectiveCoord o
  | partitionTerm j f o => (𝒢.partition j).term f o
theorem value_mem : ∀ l, 𝒢.value l ∈ R.logHouseBall (𝒢.denomExponent l * log (denomBase 𝒢) + 1)
  | base => R.natCast_mem_logHouseBall ((le_exp_log (denomBase 𝒢)).trans (by simp [denomExponent]))
  | clearedCoord o => by
    refine R.logHouseBall_mono ?_ (𝒢.projectiveCoord_mem o)
    calc 5 * Y ^ 6 * H ≤ Y ^ 8 * H := 𝒢.magnitudes.le_monomial
      _ ≤ Y ^ 16 * log (denomBase 𝒢) := 𝒢.le_mul_log
      _ ≤ _ := by simp [denomExponent]
  | partitionTerm j f o => by
    let b := logQuotientBound Y H o
    refine R.logHouseBall_mono ?_ ((𝒢.partition j).mem f o)
    calc Y ^ 16 * log (denomBase 𝒢) + b + 1 = (Y ^ 16 + b / log (denomBase 𝒢)) * log (denomBase 𝒢) + 1 := by field [𝒢.log_pos.ne']
      _ ≤ ⌈Y ^ 16 + b / log (denomBase 𝒢)⌉₊ * log (denomBase 𝒢) + 1 := by grw [← Nat.le_ceil]
def point : Entry 𝒜 → F :=
  Sum.elim (Sum.elim (𝒢.value ·) 𝒢.extendedPoint) (Sum.elim (x ∘ .inr) (𝒢.commonMultiple ·)⁻¹)
theorem aeval_relation_eq_zero (l) : aeval 𝒢.point (relation Y l) = 0 := by
  have atlas_eq : 𝒢.point ∘ ofAtlas 𝒜 = x := by ext (_ | _) <;> rfl
  have product_eq {j} (f : (𝒜.chartFamily j).ChartIndex) (o) :
      aeval 𝒢.point (chartProduct f o) = (𝒢.partition j).term f o := by
    cases o with
    | none => simp [chartProduct, point, value]
    | some o =>
      simpa only [chartProduct, map_mul, aeval_rename, atlas_eq, aeval_X] using!
        (𝒢.partition j).mul_eq f o
  fun_cases relation Y l with
  | case1 j =>
    simp only [map_sub, map_sum, product_eq]
    simp [point, value, Partition.sum_eq]
  | case2 j f o =>
    rw [map_sub, product_eq]
    simp [point, value]
  | case3 => exact map_zero _
theorem isSolution_gluedSystem :
    𝒢.gluedSystem.IsSolution R.toSubring (denomBase 𝒢) Λ 𝒢.integralDenProduct 𝒢.value 𝒢.point where
  den_mem := 𝒢.prod_extendedDen_mem
  relation_mem := 𝒢.relation_mem_smallPolysOver
  mem := 𝒢.value_mem
  isPoint i := by simpa only [eval₂_rename] using! 𝒢.extendedDen_mul_inv i
  apply_inl _ := rfl
  apply_proj := 𝒢.projectiveCoord_some
  eval_den := rfl
  aeval_relation := 𝒢.aeval_relation_eq_zero
  apply_u := rfl
theorem hasVanishingChain : ∀ N, 𝒢.gluedSystem.HasVanishingChain N :=
  𝒢.hasVanishing (Coord 𝒜) 𝒢.gluedSystem (by grw [card_coord_le, 𝒢.width_le]) _ _
    𝒢.isSolution_gluedSystem
end WittVanishing.Gluing
end
end
end

section
section
open MvPolynomial NumberField WittJet WittVector Valuation Real Size
noncomputable section
namespace WittVanishing
variable {F : Type} [Field F] [NumberField F] {ι δ : Type} [Fintype ι] [Fintype δ]
  {𝒜 : Atlas (𝓞 F) ι δ} {R : OrderWithModulus F} {a s n Y : ℕ} {Λ H : ℝ} {x : ι ⊕ δ → F}
namespace Gluing
open Coord
variable {𝒢 : Gluing 𝒜 R a s n Y Λ H x} (𝒯 : 𝒢.gluedSystem.atlas.VanishingChain n s (Y ^ 20))
abbrev commonMultipleInv (j : 𝒜.J) : WittVector 𝒯.p 𝒯.S := 𝒯.x (.inr (.inr j))
variable {𝒯} {j : 𝒜.J} {G : 𝒯.S} {V : BoundedValuation n 𝒯.x}
variable (rel_le : ∀ l,
  V.v.WittSizeLE (AlgebraicClosure (ZMod 𝒯.p)) n (-((Y ^ 20 : ℕ) * V.bound)) (𝒯.value (relation Y l)))
include rel_le
theorem ghostComponent_base_pow_mul_mem_ball (hG : G ∈ valuesDegreeLE n (Y ^ 20) 𝒯.x)
    {r : ℝ} (hr : 0 ≤ r) (summand_mem : ∀ f, (ghostComponent (n - 1)) (Atlas.VanishingChain.value 𝒯 (chartProduct (j := j) f (some none))) ^ ((Y ^ 4 : ℕ)) * G ∈ V.v.ball (AlgebraicClosure (ZMod 𝒯.p)) r) :
    (ghostComponent (n - 1)) (𝒯.x (.inl (.inl base))) ^ Y ^ 20 * G ∈ V.v.ball (AlgebraicClosure (ZMod 𝒯.p)) r := by
  let l : Coord 𝒜 := clearedCoord (some (.inr j))
  let error := (ghostComponent (n - 1)) (𝒯.value (relation Y l))
  let term (o : Option _) := o.elim error (fun f => (ghostComponent (n - 1)) (Atlas.VanishingChain.value 𝒯 (chartProduct (j := j) f (some none))))
  have total_eq : (ghostComponent (n - 1)) (𝒯.x (.inl (.inl base))) ^ Y ^ 16 = ∑ o, term o := by
    simp [term, error, l, relation]
  have error_mem : error ^ ((Y ^ 4 : ℕ)) * G ∈ V.v.ball (AlgebraicClosure (ZMod 𝒯.p)) r := by
    have small : error ∈ V.decayGE (Y ^ 20) := (rel_le l).ghostComponent_mem_ball 𝒢.depth_pos
    refine ball_mono ?_ (mul_mem_ball (pow_mem_ball small ((Y ^ 4 : ℕ))) (V.mem_ball hG))
    have one_le : (1 : ℝ) ≤ Y ^ 4 := 𝒢.magnitudes.le_monomial
    have nonneg : 0 ≤ Y ^ 20 * V.bound * ((Atlas.VanishingChain.p 𝒯 : ℝ) ^ (n - 1)) := by positivity
    push_cast
    linarith [le_mul_of_one_le_left nonneg one_le]
  have term_mem : ∀ o, term o ^ ((Y ^ 4 : ℕ)) * G ∈ V.v.ball (AlgebraicClosure (ZMod 𝒯.p)) r := Option.rec error_mem summand_mem
  simpa only [← total_eq, ← pow_mul, ← pow_add] using sum_pow_mul_mem_ball term_mem
variable (cleared : (𝒜.chartFamily j).ClearsPoles n (Y ^ 2) 𝒯.σ (𝒯.x ∘ ofAtlas 𝒜) V.v
  (ghostComponent (n - 1) (commonMultipleInv 𝒯 j) * G))
include cleared
omit rel_le in
theorem ghostComponent_summand_pow_mul_mem_ball {α ν : ℝ} (hα : 0 ≤ α)
    {f : (𝒜.chartFamily j).ChartIndex} (product_le : ∀ o, V.v.WittSizeLE (AlgebraicClosure (ZMod 𝒯.p)) n
      (α * logQuotientBound Y H o + ν) (𝒯.value (chartProduct f o))) :
    (ghostComponent (n - 1)) (Atlas.VanishingChain.value 𝒯 (chartProduct (j := j) f (some none))) ^ ((Y ^ 4 : ℕ)) * G ∈ V.v.ball (AlgebraicClosure (ZMod 𝒯.p)) ((((Y ^ 4 : ℕ)) * ν - α * (H / Y ^ 2 / 2)) * ((Atlas.VanishingChain.p 𝒯 : ℝ) ^ (n - 1))) := by
  have lt : Y ^ 2 * (1 + n) < (Y ^ 4 : ℕ) :=
    mod_cast (𝒢.magnitudes.le_monomial : (Y ^ 2 * (1 + n) + 1 : ℝ) ≤ Y ^ 4)
  obtain ⟨m, E_eq⟩ := Nat.exists_eq_add_one.2 lt.pos
  have le : Y ^ 2 * (1 + n) ≤ m := by omega
  let ρ := 𝒜.chartFamily j
  let z (i) := eval₂ (baseChange 𝒯.S 𝒯.σ) (𝒯.x ∘ ofAtlas 𝒜) (ρ.coord f i)
  have N_le : V.v.WittSizeLE (AlgebraicClosure (ZMod 𝒯.p)) n ν (Atlas.VanishingChain.value 𝒯 (chartProduct (j := j) f (some none))) := by
    simpa [logQuotientBound] using product_le (some none)
  have N_mul_z_le (i) : V.v.WittSizeLE (AlgebraicClosure (ZMod 𝒯.p)) n (α * ρ.coordWeight i + ν) ((Atlas.VanishingChain.value 𝒯 (chartProduct (j := j) f (some none))) * z i) := by
    simpa [logQuotientBound, z, chartProduct, eval₂_rename, mul_assoc] using!
      product_le (some (some i))
  let μ := eval₂ (baseChange 𝒯.S 𝒯.σ) (𝒯.x ∘ ofAtlas 𝒜) (ρ.multiplier f)
  let a := (ghostComponent (n - 1)) μ * ((ghostComponent (n - 1)) (commonMultipleInv 𝒯 j) * G)
  have pow_mul_mem : (ghostComponent (n - 1)) (Atlas.VanishingChain.value 𝒯 (chartProduct (j := j) f (some none))) ^ m * a ∈ V.v.ball (AlgebraicClosure (ZMod 𝒯.p)) ((α * ρ.γ + m * ν) * ((Atlas.VanishingChain.p 𝒯 : ℝ) ^ (n - 1))) :=
    N_le.mem_ball_of_common_denominator 𝒢.depth_pos (le.trans_lt' (by positivity [𝒢.size_pos])) le
      N_mul_z_le (cleared f α hα)
  let K := 𝒯.value (chartProduct f none)
  have N_eq : (Atlas.VanishingChain.value 𝒯 (chartProduct (j := j) f (some none))) = K * (μ * commonMultipleInv 𝒯 j) := by
    simp [K, μ, ρ, chartProduct, eval₂_rename, mul_comm μ]
  have product_eq : (ghostComponent (n - 1)) (Atlas.VanishingChain.value 𝒯 (chartProduct (j := j) f (some none))) ^ (m + 1) * G = (ghostComponent (n - 1)) K * ((ghostComponent (n - 1)) (Atlas.VanishingChain.value 𝒯 (chartProduct (j := j) f (some none))) ^ m * a) := by
    simp only [N_eq, a, map_mul]
    ring
  have K_mem : (ghostComponent (n - 1)) K ∈ V.v.ball (AlgebraicClosure (ZMod 𝒯.p)) ((α * -(ρ.γ + H / Y ^ 2 / 2) + ν) * ((Atlas.VanishingChain.p 𝒯 : ℝ) ^ (n - 1))) :=
    (product_le none).ghostComponent_mem_ball 𝒢.depth_pos
  rw [E_eq, product_eq]
  exact ball_mono (le_of_eq (by push_cast; ring)) (mul_mem_ball K_mem pow_mul_mem)
theorem clearsPoles_gluedSystem_of_clearsPoles (hG : G ∈ valuesDegreeLE n (Y ^ 20) 𝒯.x) :
    (𝒢.gluedSystem.atlas.chartFamily ()).ClearsPoles n (Y ^ 20) 𝒯.σ 𝒯.x V.v G := by
  suffices ∀ β ≥ 0, ∀ r ≥ 0,
      (∀ l, V.v.WittSizeLE (AlgebraicClosure (ZMod 𝒯.p)) n (β * (𝒢.denomExponent l + n) + r) (𝒯.x (.inl (.inl l)))) →
        (ghostComponent (n - 1)) (𝒯.x (.inl (.inl base))) ^ Y ^ 20 * G ∈
          V.v.ball (AlgebraicClosure (ZMod 𝒯.p)) ((β * (Y ^ 20 - 1) + Y ^ 20 * r) * ((Atlas.VanishingChain.p 𝒯 : ℝ) ^ (n - 1))) by
    simpa [ChartFamily.ClearsPoles]
  intro β hβ r hr variable_le
  let α := β / log (denomBase 𝒢)
  let ν := β * (Y ^ 16 + n + 1) + r
  have product_le (f : (𝒜.chartFamily j).ChartIndex) (o) : V.v.WittSizeLE (AlgebraicClosure (ZMod 𝒯.p)) n
      (α * logQuotientBound Y H o + ν) (𝒯.value (chartProduct f o)) := by
    let l := partitionTerm j f o
    have product_eq :
        𝒯.value (chartProduct f o) = 𝒯.x (.inl (.inl l)) - 𝒯.value (relation Y l) := by
      simp [l, relation]
    rw [product_eq]
    refine .mono ((variable_le l).sub ((rel_le l).mono ?decay)) ?exponent
    case decay => exact (neg_nonpos.2 (by positivity)).trans (by positivity)
    case exponent =>
      grw [𝒢.denomExponent_partitionTerm_le]
      exact le_of_eq (by ring)
  have budget : ((Y ^ 4 : ℕ)) * ν - α * (H / Y ^ 2 / 2) ≤ β * (Y ^ 20 - 1) + Y ^ 20 * r := by
    have surplus : (n + 1) * Y ^ 4 + 1 ≤ H / Y ^ 2 / 2 / log (denomBase 𝒢) :=
      (le_div_iff₀ 𝒢.log_pos).2 𝒢.mul_log_le_surplus
    have E_le : (Y ^ 4 : ℝ) ≤ Y ^ 20 := 𝒢.magnitudes.le_monomial
    push_cast
    linear_combination β * surplus + r * E_le
  have nonneg : (0 : ℝ) ≤ Y ^ 20 - 1 := sub_nonneg.2 𝒢.magnitudes.le_monomial
  refine ghostComponent_base_pow_mul_mem_ball (j := j) rel_le hG (by positivity) fun f ↦ ?_
  exact ball_mono (by grw [budget])
    (ghostComponent_summand_pow_mul_mem_ball cleared (div_nonneg hβ 𝒢.log_pos.le) (product_le f))
end Gluing
end WittVanishing
end
end

section
open NumberField MvPolynomial WittVector
namespace WittVanishing
variable {F : Type} [Field F] [NumberField F] {ι δ κ : Type} [Fintype ι] [Fintype δ]
  {𝒜 : Atlas (𝓞 F) ι δ} {R : OrderWithModulus F} {x : ι ⊕ δ → F} {a s n Y : ℕ} {Λ H : ℝ}
open Gluing in
theorem Atlas.exists_vanishingChain (range : InVanishingRange R a s n Y Λ H)
    (width_le : 𝒜.width ≤ a) (size : 𝒜.SizeLE Y (R.logHouseBall Λ))
    (large_multipliers : 𝒜.HasLargeMultipliers R H (H / Y ^ 2) x)
    (N : ℕ) : ∃ 𝒯 : 𝒜.VanishingChain n s (Y ^ 2), N < 𝒯.p := by
  have 𝒢 : Gluing 𝒜 R a s n Y Λ H x := ⟨range, width_le, size, large_multipliers⟩
  obtain ⟨𝒯, N_lt, rel_tiny⟩ := 𝒢.hasVanishingChain N
  have den_eq (i) : 𝒢.gluedSystem.atlas.den (.inl i) = rename (.inr ∘ .inl) (𝒜.den i) :=
    rename_rename ..
  refine ⟨𝒯.pullback den_eq fun j i G hG clears ↦ ?_, N_lt⟩
  let ϑ := ghostComponent (n - 1) (𝒯.x (.inl (.inr (.inr j))))
  let ω := ghostComponent (n - 1) (commonMultipleInv 𝒯 j)
  have inverse : ϑ * ω = 1 := by
    simpa [extendedDen] using congrArg (ghostComponent (n - 1)) (𝒯.isPoint (.inr j))
  have entry_mem (l) : ghostComponent (n - 1) (𝒯.x l) ∈ valuesDegreeLE n 1 𝒯.x :=
    ghostComponent_mem_valuesDegreeLE range.depth_pos l
  have budget : 1 + Y ^ 2 ≤ Y ^ 20 := mod_cast (𝒢.magnitudes.le_monomial : (1 + Y ^ 2 : ℝ) ≤ Y ^ 20)
  obtain ⟨G, rfl, mem⟩ : ∃ G', ω * G' = G ∧ G' ∈ valuesDegreeLE n (Y ^ 20) 𝒯.x :=
    ⟨ϑ * G, by linear_combination G * inverse,
      valuesDegreeLE_mono budget (mul_mem_valuesDegreeLE (entry_mem _) hG)⟩
  obtain ⟨decays, vanishes⟩ : (∀ V ∈ 𝒯.T (i + 1), G ∈ V.decayGE (Y ^ 20)) ∧ (i < s → 𝒯.π G = 0) :=
    𝒯.cleared () i G mem fun V hV ↦
      clearsPoles_gluedSystem_of_clearsPoles (rel_tiny · i V hV) (clears V hV) mem
  refine ⟨fun V hV ↦ ?_, fun lt ↦ by rw [map_mul, vanishes lt, mul_zero]⟩
  refine Valuation.ball_mono ?_ (Valuation.mul_mem_ball (V.mem_ball (entry_mem _)) (decays V hV))
  grw [← budget]
  exact le_of_eq (by push_cast; ring)
theorem _root_.NumberField.exists_absLogHeight_eq_placeAverage [Finite κ] (y : κ → F)
    (ne_zero : ∃ c, y c ≠ 0) : ∃ c : Place F → κ,
      (∀ v, y (c v) ≠ 0) ∧ absLogHeight y = placeAverage fun v ↦ Real.log (v.abs (y (c v))) := by
  have := ne_zero.nonempty
  choose c largest using fun v : Place F ↦ exists_eq_ciSup_of_finite (f := fun c ↦ v.abs (y c))
  have pos (v : Place F) : 0 < v.abs (y (c v)) :=
    largest v ▸ v.abs.iSup_apply_pos (Function.ne_iff.2 ne_zero)
  exact ⟨c, fun v ↦ v.abs.pos_iff.1 (pos v),
    by simp only [largest, absLogHeight_eq_placeAverage]⟩
theorem Atlas.affineAbsLogHeight_lt [Fintype κ] {N : ℕ}
    (range : InVanishingRange R a (s + 1) n Y Λ H)
    (size : 𝒜.SizeLE Y (R.logHouseBall Λ)) (room : 𝒜.width + 2 * Fintype.card κ + 3 ≤ a)
    (large : 𝒜.HasLargeMultipliers R H (H / Y ^ 2) x) {μ : κ → MvPolynomial (ι ⊕ δ) (𝓞 F)}
    (μ_mem : ∀ c, μ c ∈ Size.smallPolysOver Y (R.logHouseBall Λ) _)
    (integral : ∀ 𝒯 : 𝒜.VanishingChain n (s + 1) (Y ^ 2), N < 𝒯.p →
      ∀ V ∈ 𝒯.T s, ∀ c, V.v ((𝒯.value (μ c)).coeff 0) ≤ 1) :
    affineAbsLogHeight (fun c ↦ aeval x (μ c)) < H / Y ^ 2 := by
  by_contra! high
  let ρ : ChartFamily (𝓞 F) (ι ⊕ δ) :=
    { ChartIndex := Option κ, CoordIndex := Empty, coord _ := nofun, coordWeight := 0, γ := 0
      multiplier := (·.elim 1 μ) }
  let ℬ : Atlas (𝓞 F) ι δ :=
    { J := Option 𝒜.J, den := 𝒜.den, chartFamily := Option.rec ρ 𝒜.chartFamily }
  have width_le : ℬ.width ≤ a := room.trans' (by simp +arith [width, ℬ, ρ])
  have size' : ℬ.SizeLE Y (R.logHouseBall Λ) :=
    { size with
      coord := Option.rec nofun size.coord
      mult := Option.rec (Option.rec Size.one_mem_smallPolyValues μ_mem) size.mult }
  have le_height : 0 + H / Y ^ 2 ≤ absLogHeight fun c ↦ aeval x (ρ.multiplier c) := by
    simpa [ρ, ← Option.elim_comp (aeval x)] using! high
  have large' : ℬ.HasLargeMultipliers R H (H / Y ^ 2) x :=
    { large with
      abs_coordWeight_le := Option.rec nofun large.abs_coordWeight_le
      abs_γ_le
        | some j => large.abs_γ_le j
        | none => abs_zero.trans_le range.height_pos.le
      exists_chart
        | some j => large.exists_chart j
        | none => (exists_absLogHeight_eq_placeAverage _ ⟨none, by simp [ρ]⟩).imp
            fun _ ⟨ne, mean⟩ ↦ ⟨nofun, ne, le_height.trans_eq mean⟩ }
  obtain ⟨𝒯, lt⟩ := exists_vanishingChain range width_le size' large' N
  have clears (V) (hV : V ∈ 𝒯.T s) : ρ.ClearsPoles n (Y ^ 2) 𝒯.σ 𝒯.x V.v 1 := by
    rintro c α hα r hr -
    have le_one : V.v ((𝒯.value (ρ.multiplier c)).coeff 0) ≤ 1 :=
      match c with
      | none => by simp [ρ]
      | some c => integral { 𝒯 with cleared j := 𝒯.cleared (some j) } lt V hV c
    grw [mul_one, Valuation.mem_ball, WittVector.ghostComponent_eq_pow, map_pow, pow_le_one' le_one]
    exact Real.one_le_exp (by positivity)
  have zero : 𝒯.π 1 = 0 := (𝒯.cleared none s 1 one_mem_valuesDegreeLE clears).2 s.lt_succ_self
  simp at zero
end WittVanishing
end
end

section
open Matrix in
theorem Matrix.col_mul_eq_mulVec_col {l m n R : Type*} [NonUnitalNonAssocSemiring R] [Fintype m]
    {M : Matrix l m R} {N : Matrix m n R} {i : n} :
    (M * N).col i = M *ᵥ N.col i := rfl
section
open MvPolynomial WittVector Matrix Valuation
noncomputable section
namespace WittJet
variable {p : ℕ} [Fact p.Prime] {K S T ι κ μ : Type} [Field K] [CommRing S] [CommRing T] [Fintype κ]
  {n : ℕ} (x : ι → WittVector p S) (ν : Matrix ι κ (WittVector p S))
section Algebra
variable {R : Type} [CommRing R] [Algebra R S] {Q : JetRing R ι n}
def frameExpansion : JetRing R ι n →ₐ[R] JetRing S κ n :=
  pullback _ fun l ↦ C (x l) + ∑ k, C (ν l k) * X k
theorem frameExpansion_eq_eval (Q : JetRing R ι n) : frameExpansion x ν Q =
    eval R _ (WittVector.map C ∘ x + ν.map (WittVector.map C) *ᵥ genericWittPoint p S _) Q := by
  simp [frameExpansion, pullback, Pi.add_def, mulVec, dotProduct]
theorem frameExpansion_one [Fintype ι] [DecidableEq ι] :
    frameExpansion x 1 Q = translate _ x Q := by
  simp [frameExpansion, translate, Matrix.one_apply, apply_ite C]
variable [Algebra R T] [Algebra S T] [IsScalarTower R S T]
theorem eval_frameExpansion (z : κ → WittVector p T) :
    eval S _ z (frameExpansion x ν Q) = eval R _ ((WittVector.map (algebraMap S T)) ∘ x + ν.map (WittVector.map (algebraMap S T)) *ᵥ z) Q := by
  simp [frameExpansion, eval_pullback, Pi.add_def, mulVec, dotProduct]
theorem frameExpansion_frameExpansion [Fintype μ] (y : κ → WittVector p T)
    (ξ : Matrix κ μ (WittVector p T)) :
    frameExpansion y ξ (frameExpansion x ν Q) = frameExpansion ((WittVector.map (algebraMap S T)) ∘ x + ν.map (WittVector.map (algebraMap S T)) *ᵥ y)
    (ν.map (WittVector.map (algebraMap S T)) * ξ) Q := by
  rw [frameExpansion_eq_eval, eval_frameExpansion, frameExpansion_eq_eval]
  congr! 2
  ext1 l
  simp [mulVec_add, Matrix.map_mul, RingHom.map_mulVec, add_assoc]
  rfl
theorem map_frameExpansion (Q : JetRing R ι n) :
    map (algebraMap S T) (frameExpansion x ν Q) = frameExpansion ((WittVector.map (algebraMap S T)) ∘ x) (ν.map (WittVector.map (algebraMap S T))) Q := by
  rw [← eval_genericWittPoint (p := p), eval_frameExpansion, frameExpansion_eq_eval]
  rfl
variable {x ν}
theorem frameExpansion_mem_weightLE {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {ω : ι → M} {ω' : κ → M} {c : M} (hx : ∀ l, x l ≠ 0 → 0 ≤ ω l)
    (hν : ∀ l k, ν l k ≠ 0 → ω' k ≤ ω l) (hQ : Q ∈ weightLE R (coordWeight p _ ω) c) :
    frameExpansion x ν Q ∈ weightLE S (coordWeight p _ ω') c := by
  have term {l a α} (le : a ≠ 0 → α.weight ω' ≤ ω l) :
      monomial α a ∈ weightLE (WittVector p S) ω' (ω l) :=
    (monomial_mem_restrictSupport _).2 (or_iff_not_imp_right.2 le)
  refine pullback_mem_weightLE (fun l ↦ add_mem (term (hx l)) (sum_mem fun k _ ↦ ?_)) hQ
  rw [C_mul_X_eq_monomial]
  exact term (by simpa [Finsupp.weight_single] using hν l k)
theorem frameExpansion_mem_totalWeightLE {e : ℕ} (hQ : Q ∈ totalWeightLE p R _ e) :
    frameExpansion x ν Q ∈ totalWeightLE p S _ e :=
  frameExpansion_mem_weightLE (by simp) (by simp) hQ
end Algebra
variable {x ν} [Algebra K S] {v : Valuation S NNReal} [v.IsTrivialOn K] {e : ι → ℝ} {w' : κ → ℝ}
  {c : ℝ} {F : JetRing S ι n}
theorem coeff_frameExpansion_mem_ball {Q : JetRing K ι n}
    (hQ : Q ∈ weightLE K (coordWeight p _ e) c)
    (hν : ∀ l k, v.WittSizeLE K n (e l + w' k) (ν l k)) (I) :
    (frameExpansion 0 ν Q).coeff I ∈ v.ball K (c + I.weight (coordWeight p _ w')) := by
  suffices norm_le : frameExpansion 0 ν Q ∈ (v.polydiscNorm p n (-w')).ball K c by
    simpa [Finsupp.weight_apply, Finsupp.sum, coordWeight] using mem_ball_polydiscNorm.1 norm_le I
  rw [frameExpansion_eq_eval]
  refine eval_mem_of_isIsobaricBelow ball_mono (fun l ↦ ?_) hQ
  simpa using!
    wittSizeLE_dotProduct polydiscNorm_C wittSizeLE_genericWittPoint (by simpa using hν l)
theorem coeff_frameExpansion_mem {M : Type} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {𝒜 : M → Submodule K S} [SetLike.GradedMonoid 𝒜] (mono : Monotone 𝒜)
    {c : M} (hc : 0 ≤ c) {Q : JetRing K ι n} {k : ℕ} (hQ : Q ∈ totalWeightLE p K _ k)
    (hx : ∀ l, (x l).IsIsobaricBelow 𝒜 n c) (hν : ∀ l k, (ν l k).IsIsobaricBelow 𝒜 n c) (I) :
    (frameExpansion x ν Q).coeff I ∈ 𝒜 (k • c) := by
  classical
  let ℬ (c) := coeffsIn (WittIndex κ n) (𝒜 c)
  have : SetLike.GradedMonoid ℬ :=
    { one_mem := one_coeffsIn.2 (SetLike.one_mem_graded 𝒜)
      mul_mem _ _ f g hf hg I :=
        coeff_mul f g I ▸ sum_mem fun _ _ ↦ SetLike.mul_mem_graded (hf _) (hg _) }
  have const {a : WittVector p S} (ha : a.IsIsobaricBelow 𝒜 n c) :
      (a.map C).IsIsobaricBelow ℬ n c := fun j hj ↦ C_mem_coeffsIn.2 (ha j hj)
  have generic (k) : (genericWittPoint p S _ k).IsIsobaricBelow ℬ n 0 :=
    isIsobaricBelow_genericWittPoint (by simp [ℬ, X, SetLike.one_mem_graded])
  rw [frameExpansion_eq_eval]
  exact eval_mem_nsmul_of_mem_totalWeightLE (𝒜 := ℬ) (fun _ _ le _ hf I ↦ mono le (hf I)) hc
    (fun l ↦ (const (hx l)).add (.sum fun k _ ↦ by simpa using (const (hν l k)).mul (generic k)))
    hQ I
theorem hasSmallTerms_frameExpansion {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {ω : ι → M} {ω' : κ → M} {A : Set M} {r : ℝ} {k : ℕ}
    (small : v.HasSmallTerms K p ω A r F) (lower : IsLowerSet A) (hF : F ∈ totalWeightLE p S _ k)
    (hc : 0 ≤ c) (hx : ∀ l, v.WittSizeLE K n c (x l)) (hν : ∀ l a, v.WittSizeLE K n c (ν l a))
    (hx' : ∀ l, x l ≠ 0 → ω l ≤ 0) (hν' : ∀ l a, ν l a ≠ 0 → ω l ≤ ω' a) :
    v.HasSmallTerms K p ω' A (r + k * c) (frameExpansion x ν F) := fun I mem ↦ by
  rw [F.as_sum, map_sum, coeff_sum]
  refine sum_mem fun J hJ ↦ ?_
  let E := frameExpansion x ν (monomial J (1 : K))
  have term : frameExpansion x ν (monomial J (F.coeff J)) = C (F.coeff J) * E := by
    simp [E, frameExpansion_eq_eval, eval, aeval_monomial, -aeval_eq_bind₁]
  rw [term, coeff_C_mul]
  by_cases! occurs : I ∉ E.support
  · simp [notMem_support_iff.1 occurs]
  have cofactor_mem : E.coeff I ∈ v.ball K (k • c) := coeff_frameExpansion_mem ball_mono hc
    (weightLE_mono (hF hJ) (monomial_mem_weightLE J _)) hx hν I
  have lighter : J.weight (coordWeight p _ ω) ≤ I.weight (coordWeight p _ ω') :=
    frameExpansion_mem_weightLE (M := Mᵒᵈ) hx' hν' (monomial_mem_weightLE J _) occurs
  exact nsmul_eq_mul k c ▸ mul_mem_ball (small J (lower lighter mem)) cofactor_mem
end WittJet
end
end

section
open MvPolynomial WittJet WittVector SetLike
noncomputable section
namespace Valuation
variable {p : ℕ} [Fact p.Prime] {K S κ : Type} [CommRing K] [CommRing S] [Algebra K S] {n : ℕ}
  {v : Valuation S NNReal} [v.IsTrivialOn K] {ℓ : κ → ℝ} {c : ℝ}
namespace IsLinearApprox
open Finset
variable {τ c' : ℝ} {y dy y' z dz z' : WittVector p S}
variable (hτ : τ ≤ 0)
include hτ
end IsLinearApprox
variable (K p v) in
theorem exists_extends_fractionRing [CharP S p] :
    let T := FractionRing (S ⧸ v.supp)
    ∃ (v' : Valuation T NNReal) (_ : v'.IsTrivialOn K) (_ : CharP T p),
      ∀ a, v' (algebraMap S T a) = v a := by
  intro T
  obtain ⟨v', comap_eq⟩ := exists_comap_eq_of_isFractionRing T (v.onQuot le_rfl) v.supp_quot_supp
  have extends_eq (a) : v' (algebraMap S T a) = v a :=
    DFunLike.congr_fun comap_eq (Ideal.Quotient.mk _ a)
  refine ⟨v', ⟨fun a ha ↦ ?_⟩, (CharP.charP_iff_prime_eq_zero Fact.out).2 ?_, extends_eq⟩
  · rw [IsScalarTower.algebraMap_apply K S, extends_eq, IsTrivialOn.eq_one a ha]
  · simp [← map_natCast (algebraMap S T)]
end Valuation
end
end

section
open MvPolynomial WittJet WittVector Matrix Valuation Finset Real
namespace LogTangent
variable {p : ℕ} [Fact p.Prime] {K S ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {m e t : ℕ}
  {c r : ℝ} (hc : 0 ≤ c) {Q : JetRing K ι (m + 1)}
  (hQ : ∀ α ∈ Q.support, ∀ l, multidegree p α l ≤ e)
  [CommRing S] [Algebra K S] {v : Valuation S NNReal} [v.IsTrivialOn K]
  {x : ι → WittVector p S} {G : Matrix ι ι (WittVector p S)} {ρ : ι → ℝ}
variable (v x G ρ) in
abbrev HasSmallLightTerms (e t : ℕ) (r : ℝ) (Q : JetRing K ι (m + 1)) : Prop :=
  v.HasSmallTerms K p (fun a ↦ (1, ρ a)) (.Iio t ×ˢ .Iic (e • ∑ a, ρ a)) r (frameExpansion x G Q)
omit [DecidableEq ι] in
theorem hasSmallLightTerms_iff : HasSmallLightTerms v x G ρ e t r Q ↔
    ∀ I, monomialWeight p I < t → I.weight (coordWeight p _ ρ) ≤ e • ∑ a, ρ a →
      (frameExpansion x G Q).coeff I ∈ v.ball K r := by
  simp [HasSmallTerms, coordWeight_prod, monomialWeight, Pi.one_def]
omit [Fintype ι] in
include hc in
theorem wittSizeLE_one_apply (i j : ι) :
    v.WittSizeLE K (m + 1) c ((1 : Matrix ι ι (WittVector p S)) i j) :=
  iteInduction (fun _ ↦ .mono .one hc) fun _ ↦ .zero
section Field
variable {S : Type} [Field S] [Algebra K S] [CharP S p] {v : Valuation S NNReal} [v.IsTrivialOn K]
  {x : ι → WittVector p S} {G G' : Matrix ι ι (WittVector p S)}
  (hG : ∀ i j, v.WittSizeLE K (m + 1) c (G i j))
  (hG' : ∀ i j, v.WittSizeLE K (m + 1) c (G' i j))
include hG
omit [Fact p.Prime] [Fintype ι] [CharP S p] in
include hG' in
theorem wittSizeLE_updateCol (a b i j : ι) :
    v.WittSizeLE K (m + 1) c (G.updateCol a (G'.col b) i j) :=
  updateCol_apply (M := G) ▸ iteInduction (fun _ ↦ hG' i b) fun _ ↦ hG i j
omit [CharP S p] in
theorem wittSizeLE_det : v.WittSizeLE K (m + 1) ((Fintype.card ι) * c) G.det := by
  simpa using! det_mem_graded_sum_add_sum (isobaricBelow p (m + 1) (v.ball K))
    (r := fun _ ↦ c) (c := 0) (by simpa using! hG)
omit [CharP S p] in
theorem exists_le_det_updateCol (a : ι) :
    ∃ l : ι, v (G.det.coeff 0) ≤ exp c * v ((G.updateCol a (col 1 l)).det.coeff 0) := by
  have laplace : ∑ l, G l a * (G.updateCol a (col 1 l)).det = G.det := by
    simp [G.det_eq_sum_mul_adjugate_col a, ← cramer_apply, cramer_eq_adjugate_mulVec,
      ← col_mul_eq_mulVec_col]
  obtain ⟨l, -, largest⟩ := IsNonarchimedean.finset_image_add_of_nonempty (v.comap constantCoeff).map_add
    (fun l ↦ G l a * (G.updateCol a (col 1 l)).det) ⟨a, mem_univ a⟩
  simp only [laplace, map_mul, Valuation.comap_apply, constantCoeff_apply] at largest
  have entry_le : v ((G l a).coeff 0) ≤ exp c := (hG l a).coeff_zero_mem m.succ_pos
  exact ⟨l, by grw [largest, NNReal.coe_mul, entry_le]⟩
include hc hQ
include hG' in
theorem hasSmallLightTerms_of_exchange
    (large : exp (-(((Fintype.card ι) + 1) * c)) ≤ v (G.det.coeff 0))
    (kept : ∀ a b, ρ a < ρ b → G'.col a = G.col a)
    (small : HasSmallLightTerms v x G ρ e t r Q) :
    HasSmallLightTerms v x G' ρ e t (r + ((Fintype.card ι) * e : ℕ) * (((m + 1) * ((2 * (Fintype.card ι) + 1) * c) : ℝ))) Q := by
  have pos : (0 : ℝ) < v (G.det.coeff 0) := (exp_pos _).trans_le large
  have unit : IsUnit G.det := isUnit_of_coeff_zero_ne_zero _ fun zero ↦ by simp [zero] at pos
  let ξ := G⁻¹ * G'
  have size (a b) : v.WittSizeLE K (m + 1) (((m + 1) * ((2 * (Fintype.card ι) + 1) * c) : ℝ)) (ξ a b) := by
    have cramer : G.det ^ 1 * ξ a b = (G.updateCol a (G'.col b)).det := by
      simp [ξ, ← cramer_apply, ← det_smul_inv_mulVec_eq_cramer _ _ unit, ← col_mul_eq_mulVec_col]
    have numerator := wittSizeLE_det (wittSizeLE_updateCol hG hG' a b)
    rw [← cramer] at numerator
    refine ((wittSizeLE_det hG).of_pow_mul le_rfl (mod_cast pos.ne') numerator).mono ?_
    grw [← (le_log_iff_exp_le pos).2 large]
    exact le_of_eq (by push_cast; ring)
  have lighter (b a) (ne : ξ b a ≠ 0) : ρ b ≤ ρ a := by
    by_contra! lt
    have column : ξ.col a = col 1 a := by
      rw [col_mul_eq_mulVec_col, kept a b lt, ← col_mul_eq_mulVec_col, nonsing_inv_mul _ unit]
    exact ne ((congrFun column b).trans (one_apply_ne (ne_of_apply_ne ρ lt.ne')))
  have expand : frameExpansion x G' Q = frameExpansion 0 ξ (frameExpansion x G Q) := by
    simp [ξ, frameExpansion_frameExpansion, WittVector.map_id, unit]
  rw [HasSmallLightTerms, expand]
  exact hasSmallTerms_frameExpansion small (.prod (isLowerSet_Iio _) (isLowerSet_Iic _))
    (frameExpansion_mem_totalWeightLE (mem_totalWeightLE_of_multidegree_le hQ)) (by positivity)
    (fun _ ↦ .zero) size (by simp) (by simpa)
omit [CharP S p] hG hc in
theorem HasSmallLightTerms.of_add_single {a l : ι} {w : ℝ} (hw : 0 ≤ w)
    (small : HasSmallLightTerms v x (G.updateCol a (col 1 l)) (ρ + Pi.single a w) e t r Q) :
    HasSmallLightTerms v x (G.updateCol a (col 1 l)) ρ e t r Q := by
  let ω (i : ι) : ι → ℕ × ℝ := Pi.single i (0, w)
  have nonneg : 0 ≤ ω l := Pi.single_nonneg.2 ⟨le_rfl, hw⟩
  have weight_le : Q ∈ weightLE K (coordWeight p _ (ω l)) (e • (0, w)) := by
    simpa [ω] using mem_weightLE_smul_sum_of_multidegree_le hQ nonneg
  have enters (i j) (ne : G.updateCol a (col 1 l) i j ≠ 0) : ω a j ≤ ω l i := by
    obtain rfl | ne' := eq_or_ne j a
    ·
      obtain rfl : i = l := by simpa [Matrix.one_apply] using ne
      simp [ω]
    · simpa [ω, ne'] using nonneg i
  have weight_eq (i) : (1, (ρ + Pi.single a w : ι → ℝ) i) = (1, ρ i) + ω a i := by
    obtain rfl | ne := eq_or_ne i a <;> simp [ω, *]
  refine small.of_mem_weightLE (.prod (isLowerSet_Iio _) (isLowerSet_Iic _)) weight_eq
    (frameExpansion_mem_weightLE (fun i _ ↦ nonneg i) enters weight_le) ?_
  simp +contextual [sum_add_distrib]
theorem hasOrderAt_of_light_of_field (nonneg : ∀ a, 0 ≤ ρ a) (s : Finset ι)
    (large : exp (-(((Fintype.card ι) + 1 - #s) * c)) ≤ v (G.det.coeff 0))
    (small : HasSmallLightTerms v x G (s.piecewise ρ 0) e t r Q) :
    v.HasOrderAt x t (r + (#s + 1) * (((Fintype.card ι) * e : ℕ) * (((m + 1) * ((2 * (Fintype.card ι) + 1) * c) : ℝ)))) Q := by
  induction s using Finset.induction_on_max_value ρ generalizing G r with
  | empty =>
    have exchanged := hasSmallLightTerms_of_exchange hc hQ hG (wittSizeLE_one_apply hc)
      (by simpa using large) (by simp) small
    intro I low
    simpa [frameExpansion_one] using
      hasSmallLightTerms_iff.1 exchanged I low (by simp [weight_eq_sum_multidegree_smul])
  | insert a s notMem longest ih =>
    rw [card_insert_of_notMem notMem] at large ⊢
    obtain ⟨l, pivot⟩ := exists_le_det_updateCol hG a
    let G' := G.updateCol a (col 1 l)
    have hG' := wittSizeLE_updateCol hG (wittSizeLE_one_apply hc) a l
    have large' : exp (-(((Fintype.card ι) + 1 - #s) * c)) ≤ v (G'.det.coeff 0) := by
      refine le_of_mul_le_mul_left (.trans (le_of_eq ?_) (large.trans pivot)) (exp_pos c)
      rw [← exp_add]
      push_cast
      ring_nf
    set ρ' := (insert a s).piecewise ρ 0
    have kept (j i) (lt : ρ' j < ρ' i) : G'.col j = G.col j := by
      have ne : j ≠ a := by
        simp only [ρ', piecewise, Pi.zero_apply] at lt
        grind
      exact funext fun i ↦ by simp [G', ne]
    have exchanged : HasSmallLightTerms v x G' ρ' e t (r + ((Fintype.card ι) * e : ℕ) * (((m + 1) * ((2 * (Fintype.card ι) + 1) * c) : ℝ))) Q :=
      hasSmallLightTerms_of_exchange hc hQ hG hG' (large.trans' (by gcongr; bound)) kept small
    have weight_eq : ρ' = s.piecewise ρ 0 + Pi.single a (ρ a) := funext fun i ↦ by
      obtain rfl | ne := eq_or_ne i a <;> simp [ρ', piecewise, *]
    have dropped : HasSmallLightTerms v x G' (s.piecewise ρ 0) e t (r + ((Fintype.card ι) * e : ℕ) * (((m + 1) * ((2 * (Fintype.card ι) + 1) * c) : ℝ))) Q :=
      .of_add_single hQ (nonneg a) (by rwa [← weight_eq])
    exact (ih hG' large' dropped).mono (le_of_eq (by push_cast; ring))
end Field
include hc hQ in
theorem hasOrderAt_of_light [CharP S p] (hG : ∀ i j, v.WittSizeLE K (m + 1) c (G i j))
    (nonneg : ∀ a, 0 ≤ ρ a) (small : HasSmallLightTerms v x G ρ e t r Q)
    (large : exp (-c) ≤ v (G.det.coeff 0)) :
    v.HasOrderAt x t (r + ((Fintype.card ι) + 1) * (((Fintype.card ι) * e : ℕ) * (((m + 1) * ((2 * (Fintype.card ι) + 1) * c) : ℝ)))) Q := by
  let T := FractionRing (S ⧸ v.supp)
  obtain ⟨v', _, _, extends_eq : ∀ a, v' (algebraMap S T a) = v a⟩ :=
    v.exists_extends_fractionRing p K
  let φ := WittVector.map (p := p) (algebraMap S T)
  have mem_iff (G : Matrix ι ι _) (J s) :
      (frameExpansion (φ ∘ x) (G.map φ) Q).coeff J ∈ v'.ball K s ↔
        (frameExpansion x G Q).coeff J ∈ v.ball K s := by
    simp [φ, ← map_frameExpansion, coeff_map, mem_ball, extends_eq]
  have size' (i j) : v'.WittSizeLE K (m + 1) c (G.map φ i j) := (hG i j).map extends_eq
  have large' : exp (-c) ≤ v' ((G.map φ).det.coeff 0) := by
    simpa [← RingHom.mapMatrix_apply, ← RingHom.map_det, φ, extends_eq] using large
  have small' : HasSmallLightTerms v' (φ ∘ x) (G.map φ) ρ e t r Q :=
    fun J light ↦ (mem_iff G J r).2 (small J light)
  intro I low
  rw [← frameExpansion_one, ← mem_iff]
  simpa [frameExpansion_one] using
    hasOrderAt_of_light_of_field hc hQ size' nonneg univ (by simpa) (by simpa) I low
end LogTangent
end
end

section
section
open MvPolynomial WittJet Fintype WittVector Matrix Valuation
namespace LogTangent
variable {p : ℕ} [Fact p.Prime] {K S ι σ : Type} [Field K] [CharP K p] [IsAlgClosed K] [CommRing S]
  [Algebra K S] [Fintype ι] [Fintype σ] [Nonempty σ] {m d κ : ℕ}
  {Q : JetRing K ι (m + 1)}
theorem exists_aeval_mem_ball_of_eval_ne_zero {y : ι → WittVector p K}
    (ne_zero : WittJet.eval K _ y Q ≠ 0) (i : σ ↪ ι)
    (hQ : ∀ α ∈ Q.support, ∀ l, multidegree p α l ≤ d * p ^ m)
    (hκ : κ = eliminationDegree (card σ * (m + 1)) (card ι * d + 1)) (hp : κ < p) :
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.totalDegree ≤ κ ∧
      ∀ (v : Valuation S NNReal) [v.IsTrivialOn K] {c : ℝ} {x} (T : Finset ι), 0 ≤ c →
        (∀ l, v.WittSizeLE K (m + 1) c (x l)) → (∀ l ∉ T, l ∉ Set.range i → x l = (WittVector.map (algebraMap K S)) (y l)) →
        v.HasOrderAt x ((T.card * d + 1) * p ^ m) (-((κ + 1) * c) * p ^ m) Q →
        aeval (fun s ↦ (x (i s)).coeff 0) h ∈ v.ball K (-c) := by
  classical
  let A := (1 : Matrix ι ι (WittVector p K)).submatrix id i
  let s := y ∘ i
  let f := frameExpansion (y - A *ᵥ s) A Q
  have value : WittJet.eval K _ s f = WittJet.eval K _ y Q := by
    simp [f, eval_frameExpansion, WittVector.map_id]
  have f_ne : f ≠ 0 := ne_zero_of_map (value.trans_ne ne_zero)
  set D := card ι * d + 1
  have Q_mem : Q ∈ totalWeightLE p K _ (D * p ^ m) :=
    weightLE_mono (by simp [D, add_mul, mul_assoc]) (mem_totalWeightLE_of_multidegree_le hQ)
  obtain ⟨h, h_ne, h_degree, h_mem⟩ :=
    jet_elimination (Nat.succ_pos _) (NeZero.pos _) f_ne (hκ ▸ hp)
      (frameExpansion_mem_totalWeightLE Q_mem)
  rw [← hκ] at h_degree h_mem
  refine ⟨h, h_ne, h_degree, fun v _ c x T hc hx agree order ↦ ?_⟩
  let t := x ∘ i
  let ρ := (κ + 1) * c
  suffices small : v.HasOrderAt t (p ^ m) ((p ^ m : ℕ) * (D * c - ρ)) f from
    ball_mono (le_of_eq (by ring)) (h_mem S v hc (by positivity) (fun a ↦ hx (i a)) small)
  let F := translate _ x Q
  let ξ (l) := if l ∈ Set.range i then 0 else (WittVector.map (algebraMap K S)) (y l) - x l
  have centre : x + ξ = (WittVector.map (algebraMap K S)) ∘ (y - A *ᵥ s) + A.map (WittVector.map (algebraMap K S)) *ᵥ t := by
    ext1 l
    obtain ⟨a, rfl⟩ | notMem := em (l ∈ Set.range i)
    · simp [ξ, A, s, t, mulVec, dotProduct, Matrix.one_apply, apply_ite (WittVector.map (algebraMap K S))]
    · have row_eq (a) : A l a = 0 := Matrix.one_apply_ne' (notMem ⟨a, ·⟩)
      simp [ξ, mulVec, dotProduct, row_eq, notMem, -Set.mem_range]
  have expand : translate _ t f = frameExpansion ξ (A.map (WittVector.map (algebraMap K S))) F := by
    simp [f, F, ← frameExpansion_one, frameExpansion_frameExpansion, WittVector.map_id, centre]
  let ω (l) : ℕ := if l ∈ T then 1 else 0
  let ω' (l) : ℕ := if l ∈ T then 0 else 1
  have split (l) : 1 = ω' l + ω l := by grind
  have moves (l) (ne : ξ l ≠ 0) : ω' l ≤ 0 := by grind
  have F_mem : F ∈ weightLE S (coordWeight p _ ω) (T.card * d * p ^ m) := by
    simpa [ω, mul_rotate T.card] using
      translate_mem_weightLE bot_le x (mem_weightLE_smul_sum_of_multidegree_le hQ (ω := ω) bot_le)
  have outside : v.HasSmallTerms K p ω' (.Iio (p ^ m)) (-ρ * p ^ m) F :=
    order.of_mem_weightLE (isLowerSet_Iio _) split F_mem (by simp [add_mul, add_comm])
  have const (a : WittVector p K) : v.WittSizeLE K (m + 1) c ((WittVector.map (algebraMap K S)) a) := .mono (.const a) hc
  have ξ_le (l) : v.WittSizeLE K (m + 1) c (ξ l) :=
    iteInduction (fun _ ↦ .zero) fun _ ↦ (const _).sub (hx l)
  have moved : v.HasSmallTerms K p (1 : σ → ℕ) (.Iio (p ^ m)) (-ρ * p ^ m + (D * p ^ m : ℕ) * c)
      (frameExpansion ξ (A.map (WittVector.map (algebraMap K S))) F) :=
    hasSmallTerms_frameExpansion outside (isLowerSet_Iio _) (translate_mem_weightLE bot_le x Q_mem) hc ξ_le
      (fun _ _ ↦ const _) moves fun l _ _ ↦ le_self_add.trans (split l).ge
  rw [HasOrderAt, expand]
  exact moved.mono (le_of_eq (by push_cast; ring))
end LogTangent
end

section
open WittJet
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
theorem degreeUnit_pos : 0 < par.degreeUnit := by unfold degreeUnit; lia
theorem le_div : 64 * (par.lastCoord + 1) ≤ (par.degreeUnit / (X + 1) : ℝ) := by
  rw [le_div_iff₀' (by positivity)]
  exact mod_cast by unfold degreeUnit; lia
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
    grw [chartSize, B_le, ← pow_mul, ← pow_mul, ← le_depth] <;> norm_num
  refine ⟨par, ?_⟩
  set a := widthBound N f
  calc _ ≤ 2 ^ (z * (10 * (m + 1)) * (2 ^ 40 * a * (m + 1))) := by grw [Y_le, ← pow_mul] <;> norm_num
    _ = 2 ^ (250 * 2 ^ 40 * a * X ^ 4 * z ^ 3) := by
        rw [← hm]
        exact congrArg _ (by ring)
    _ ≤ 2 ^ (2 ^ 48 * a * X ^ 4 * z ^ 3) := by grw [show 250 * 2 ^ 40 ≤ 2 ^ 48 by norm_num] <;> norm_num
theorem eliminationDegree_add_mul_le :
    2 * (eliminationDegree (par.lastCoord + 1) (N * par.degreeUnit + 1) + 1) +
      N * par.degreeUnit * (1 + (N + 1) * ((par.lastCoord + 1) * (2 * N + 1))) ≤
        par.chartDegree := by
  set κ := eliminationDegree (par.lastCoord + 1) (N * par.degreeUnit + 1)
  set m := par.lastCoord
  set B := par.degreeUnit
  have lt_κ : N * B < κ := le_eliminationDegree m.succ_pos _
  have le_B : 64 * ((N + 1) * (m + 1)) ≤ B := by unfold B degreeUnit; lia
  have base_le : (m + 1) * (N * B + 1) + 2 ≤ B ^ 2 := by have := Nat.mul_le_mul_right B le_B; lia
  have κ_le : κ ≤ (B ^ 2) ^ (m + 3) := Nat.pow_le_pow_left base_le _
  set r := 1 + (N + 1) * ((m + 1) * (2 * N + 1))
  have r_le : 4 + r ≤ B ^ 2 := by have := Nat.pow_le_pow_left le_B 2; lia
  calc 2 * (κ + 1) + N * B * r ≤ κ * (4 + r) := by
        grw [lt_κ]
        lia
    _ ≤ (B ^ 2) ^ (m + 3) * B ^ 2 := by grw [κ_le, r_le]
    _ = (B ^ (m + 4)) ^ 2 := by ring
theorem mul_clearingExponent_le : N * par.clearingExponent ≤ par.chartSize :=
  let B := par.degreeUnit
  calc N * ((B + par.lastCoord) * B) ≤ N * ((B + B) * B) := by
        gcongr
        unfold B degreeUnit; lia
    _ = 2 * N * B ^ 2 := by ring
    _ ≤ B * B ^ 2 := Nat.mul_le_mul_right _ (by unfold B degreeUnit; lia)
    _ ≤ par.chartSize := (pow_succ' ..).ge.trans (par.pow_le_chartSize le_rfl)
noncomputable def lightCutoff (L γ J : ℝ) : ℝ :=
  let B : ℝ := par.degreeUnit
  let δ : ℝ := 1 / (X + 1)
  B * (L - γ) + γ + 2 * δ * N * B * J
theorem add_lightCutoff_le {V L γ J : ℝ} (hJ : 0 ≤ J) (V_le : V ≤ 2 * J) (γ_le : γ ≤ 2 * J)
    (volume : (2 * N + 1 / 8) * J ≤ (X + 1) * (γ - V - L)) :
    (par.degreeUnit + par.lastCoord) * V + par.lightCutoff L γ J ≤ -4 * J := by
  let m := par.lastCoord
  let D : ℝ := par.degreeUnit / (X + 1)
  have le_D : 64 * (m + 1) ≤ D := par.le_div
  calc _ = D * (2 * N * J - (X + 1) * (γ - V - L)) + m * V + γ := by
        unfold D lightCutoff
        field
    _ ≤ D * (2 * N * J - (2 * N + 1 / 8) * J) + m * (2 * J) + 2 * J := by gcongr
    _ = (2 * m + 2 - D / 8) * J := by ring
    _ ≤ -4 * J := by nlinarith only [le_D, hJ, m.cast_nonneg (α := ℝ)]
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
end

section
section
open scoped ENNReal
theorem MeasureTheory.lintegral_fin_prod {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] {n : ℕ} {f : Fin n → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂.pi (fun _ ↦ μ) = ∏ i, ∫⁻ a, f i a ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (measurePreserving_piFinSuccAbove _ 0).symm.lintegral_comp (by fun_prop),
      Fin.prod_univ_succ, ← ih (hf ·.succ),
      ← lintegral_prod_mul (hf 0).aemeasurable (Measurable.aemeasurable (by fun_prop))]
    simp [Fin.prod_univ_succ]
open MeasureTheory in
theorem ENNReal.tsum_pi_prod {ι α : Type*} [Fintype ι] [Countable α] (g : ι → α → ℝ≥0∞) :
    ∑' b : ι → α, ∏ l, g l (b l) = ∏ l, ∑' a, g l a := by
  let e := (Fintype.equivFin ι).symm
  let _ : MeasurableSpace α := ⊤
  rw [← (e.arrowCongr (.refl α)).tsum_eq]
  simpa [lintegral_countable', ← e.prod_comp] using
    lintegral_fin_prod .count (f := fun i ↦ g (e i)) fun _ ↦ .of_discrete
open Real
open ENNReal (ofReal)
theorem Real.one_sub_exp_neg_div_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (1 - exp (-a)) / (1 - exp (-b)) ≤ a / b * exp (max (b - a) 0) := by
  have slope {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (le : x ≤ y) :
      (exp x - 1) / x ≤ (exp y - 1) / y := by
    simpa using convexOn_exp.secant_mono (a := 0) trivial trivial trivial hx hy le
  rw [div_le_iff₀ (by simpa)]
  obtain le | le := le_total a b
  · simpa [le, exp_neg, exp_sub, field, sub_mul, mul_comm b] using slope ha.ne' hb.ne' le
  · have reflected := slope (x := -a) (y := -b) (by grind) (by grind) (neg_le_neg le)
    simp [le, field] at reflected ⊢
    linarith
noncomputable def geometricProb (t : ℝ) (n : ℕ) : ℝ≥0∞ :=
  (1 - ofReal (exp (-t))) * ofReal (exp (-t)) ^ n
section One
variable {t k : ℝ} (ht : 0 < t)
include ht
theorem tsum_ite_geometricProb_eq (n : ℕ) :
    ∑' s, (if n ≤ s then geometricProb t s else 0) = ofReal (exp (-t)) ^ n := by
  have ratio_lt : ofReal (exp (-t)) < 1 := by simpa
  rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := n), Finset.sum_eq_zero (by grind)]
  simp [geometricProb, pow_add, ← mul_assoc, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
    ENNReal.mul_inv_cancel (tsub_pos_of_lt ratio_lt).ne']
theorem tsum_geometricProb_mul_exp_le (hk : 0 < t + k) :
    ∑' n, geometricProb t n * ofReal (exp (-(k * n))) ≤ ofReal (t / (t + k) * exp (max k 0)) := by
  let z := exp (-(t + k))
  have term_eq (n : ℕ) :
      geometricProb t n * ofReal (exp (-(k * n))) = (1 - ofReal (exp (-t))) * ofReal z ^ n := by
    simp [geometricProb, z, ← ENNReal.ofReal_pow, exp_nonneg, ← exp_nat_mul, mul_assoc,
      ← ENNReal.ofReal_mul, ← exp_add, mul_add, mul_comm k, add_comm]
  calc _ = ofReal ((1 - exp (-t)) / (1 - z)) := by
        rw [ENNReal.ofReal_div_of_pos (by simpa [z] using by linarith)]
        simp [term_eq, ENNReal.tsum_mul_left, ENNReal.ofReal_sub, z, exp_nonneg, div_eq_mul_inv]
    _ ≤ _ := by grw [one_sub_exp_neg_div_le ht hk, add_sub_cancel_left]
end One
variable {σ : Type*} [Fintype σ]
theorem tsum_prod_le_exp {q : σ → ℕ → ℝ≥0∞} {k g : σ → ℝ}
    (mean_le : ∀ v, ∑' n, q v n * ofReal (exp (-(k v * n))) ≤ ofReal (exp (g v))) {x : ℝ}
    {T : Set (σ →₀ ℕ)} (le : ∀ a ∈ T, ∑ v, k v * a v ≤ x) :
    ∑' a : T, ∏ v, q v (a.1 v) ≤ ofReal (exp (x + ∑ v, g v)) := by
  have exp_eq (y : σ → ℝ) :
      ofReal (exp (x + ∑ v, y v)) = ofReal (exp x) * ∏ v, ofReal (exp (y v)) := by
    simp [exp_add, exp_sum, ENNReal.ofReal_mul, ENNReal.ofReal_prod_of_nonneg, exp_nonneg]
  let f (a : σ → ℕ) := (∏ v, q v (a v)) * ofReal (exp (x + ∑ v, -(k v * a v)))
  calc _ ≤ ∑' a : T, f a.1 :=
        ENNReal.tsum_le_tsum fun a ↦ le_mul_of_one_le_right' (by simpa using le a a.2)
    _ ≤ ∑' a, f a :=
        ENNReal.tsum_comp_le_tsum_of_injective (DFunLike.coe_injective.comp Subtype.val_injective) f
    _ = ofReal (exp x) * ∏ v, ∑' n, q v n * ofReal (exp (-(k v * n))) := by
        simp only [f, exp_eq, ← ENNReal.tsum_pi_prod, ← ENNReal.tsum_mul_left,
          Finset.prod_mul_distrib, mul_left_comm]
    _ ≤ _ := by grw [mean_le, exp_eq]
end

section
open Real Function
open ENNReal (ofReal)
open scoped ENNReal
noncomputable section
namespace JetCount
section Law
variable {σ : Type*} [Fintype σ] {ω : σ → ℕ} {β : ℝ}
variable (ω β) in
def gibbsProb (a : σ → ℕ) : ℝ≥0∞ := ∏ v with ω v ≠ 0, geometricProb (ω v * β) (a v)
theorem gibbsProb_eq (a : σ →₀ ℕ) :
    gibbsProb ω β a = gibbsProb ω β 0 * ofReal (exp (-β)) ^ a.weight ω := by
  have ratio_eq (v) : ofReal (exp (-(ω v * β))) = ofReal (exp (-β)) ^ ω v := by
    rw [← ENNReal.ofReal_pow (exp_nonneg _), ← exp_nat_mul, mul_neg]
  have weight_eq : ∑ v with ω v ≠ 0, a v * ω v = a.weight ω := by
    simp +contextual [Finset.sum_filter_of_ne, Finsupp.weight_eq_sum]
  simp only [gibbsProb, geometricProb, ratio_eq, Finset.prod_mul_distrib, ← pow_mul',
    Finset.prod_pow_eq_pow_sum, weight_eq, Pi.zero_apply, pow_zero, mul_one]
theorem tsum_gibbsProb (hω : ∀ v, ω v ≠ 0) (hβ : 0 < β) : ∑' a, gibbsProb ω β a = 1 := by
  have total (v) : ∑' n, geometricProb (ω v * β) n = 1 := by
    simpa using tsum_ite_geometricProb_eq (by positivity [hω v]) 0
  simp [gibbsProb, hω, ENNReal.tsum_pi_prod fun v ↦ geometricProb (ω v * β), total]
end Law
variable (p : ℕ) {m : ℕ} (β : ℝ)
variable {p β} {f g : ℕ → ℝ≥0∞}
variable [NeZero p] (hβ : 0 < β)
include hβ
end JetCount
end
end

section
open MvPolynomial WittJet
open ENNReal (ofReal)
open scoped ENNReal
noncomputable section
variable {σ : Type} {K : Type*} [Field K] {ω : σ → ℕ} {β : ℝ}
namespace JetCount
variable [Fintype σ]
variable (ω β) in
def expectedCard (B : Set (σ →₀ ℕ)) : ℝ≥0∞ := ∑' a : B, gibbsProb ω β a.1
variable {Q Q' : MvPolynomial σ K → Prop} {c c' : ℝ≥0∞}
variable (ω β) in
def CostLE (Q : MvPolynomial σ K → Prop) (c : ℝ≥0∞) : Prop :=
  ∃ (κ : Type) (L : κ → Module.End K (MvPolynomial σ K)) (a : κ → σ →₀ ℕ),
    (∀ k s, Set.MapsTo (L k) (weightLE K ω s) (weightLE K ω s)) ∧ ∑' k, gibbsProb ω β (a k) ≤ c ∧
    ∀ P, (∀ k, a k ∉ (L k P).support) → Q P
theorem costLE_notMem (B : Set (σ →₀ ℕ)) :
    CostLE ω β (fun P : MvPolynomial σ K ↦ ∀ a ∈ P.support, a ∉ B) (expectedCard ω β B) :=
  ⟨B, fun _ ↦ .id, (·.1), fun _ _ ↦ Set.mapsTo_id _, le_rfl,
    fun _ absent a ha mem ↦ absent ⟨a, mem⟩ ha⟩
namespace CostLE
theorem mono (h : CostLE ω β Q c) (imp : ∀ P, Q P → Q' P) (le : c ≤ c') : CostLE ω β Q' c' :=
  have ⟨κ, L, a, keeps, cost, ensures⟩ := h
  ⟨κ, L, a, keeps, cost.trans le, fun P hP ↦ imp P (ensures P hP)⟩
theorem comp (h : CostLE ω β Q c) {Φ : Module.End K (MvPolynomial σ K)}
    (hΦ : ∀ s, Set.MapsTo Φ (weightLE K ω s) (weightLE K ω s)) :
    CostLE ω β (fun P ↦ Q (Φ P)) c :=
  have ⟨κ, L, a, keeps, cost, ensures⟩ := h
  ⟨κ, fun k ↦ L k ∘ₗ Φ, a, fun k s ↦ (keeps k s).comp (hΦ s), cost, fun P ↦ ensures (Φ P)⟩
protected theorem «forall» {κ : Type} {Q : κ → MvPolynomial σ K → Prop} {c : κ → ℝ≥0∞}
    (h : ∀ k, CostLE ω β (Q k) (c k)) : CostLE ω β (fun P ↦ ∀ k, Q k P) (∑' k, c k) := by
  choose κ' L a keeps cost ensures using h
  exact ⟨Σ k, κ' k, fun k ↦ L k.1 k.2, fun k ↦ a k.1 k.2, fun k ↦ keeps k.1 k.2,
    (ENNReal.tsum_sigma' _).trans_le (ENNReal.tsum_le_tsum cost),
    fun P hP k ↦ ensures k P fun k' ↦ hP ⟨k, k'⟩⟩
protected theorem and (h : CostLE ω β Q c) (h' : CostLE ω β Q' c') :
    CostLE ω β (fun P ↦ Q P ∧ Q' P) (c + c') :=
  (CostLE.forall (Q := ![Q, Q']) (c := ![c, c']) (Fin.forall_fin_two.2 ⟨h, h'⟩)).mono
    (fun _ ↦ Fin.forall_fin_two.1) (by simp)
end CostLE
theorem tsum_ite_eq_mul_encard {A : Type*} (R : A → Prop) [DecidablePred R] (c : ℝ≥0∞) :
    ∑' a, (if R a then c else 0) = c * {a | R a}.encard := by
  rw [mul_comm, ← ENNReal.tsum_set_const, tsum_subtype _ fun _ ↦ c]
  simp [Set.indicator_apply]
theorem tsum_pow_eq_tsum_mul_encard {A : Type*} (hβ : 0 < β) (f : A → ℕ) :
    ∑' a, ofReal (Real.exp (-β)) ^ f a = ∑' s, geometricProb β s * {a | f a ≤ s}.encard := by
  simp only [← tsum_ite_geometricProb_eq hβ, ← tsum_ite_eq_mul_encard]
  exact ENNReal.tsum_comm
theorem CostLE.exists_ne_zero_of_lt_expectedCard (h : CostLE ω β Q c) (hβ : 0 < β)
    {S : Set (σ →₀ ℕ)} (lt : c < expectedCard ω β S) : ∃ P ∈ restrictSupport K S, P ≠ 0 ∧ Q P := by
  obtain ⟨κ, L, a, keeps, cost, ensures⟩ := h
  obtain ⟨t, fewer⟩ :
      ∃ t, {k | (a k).weight ω ≤ t}.encard < {b : S | b.1.weight ω ≤ t}.encard := by
    contrapose! lt with encard_le
    refine cost.trans' ?_
    simp only [expectedCard, gibbsProb_eq, ENNReal.tsum_mul_left, tsum_pow_eq_tsum_mul_encard hβ]
    gcongr with t
    exact encard_le t
  obtain ⟨P, mem, ne_zero, solves⟩ := exists_ne_zero_forall_eq_zero_of_card_lt
    (fun k ↦ lcoeff K (a k.1) ∘ₗ L k.1) (fewer.trans_eq (Subtype.val_injective.encard_image _).symm)
  have low : P ∈ weightLE K ω t := restrictSupport_mono K (by simp) mem
  refine ⟨P, restrictSupport_mono K (by simp) mem, ne_zero, ensures P fun k occurs ↦ ?_⟩
  have level_le : (a k).weight ω ≤ t := keeps k t low occurs
  exact mem_support_iff.1 occurs (solves ⟨k, level_le⟩)
variable {p m : ℕ} [NeZero p] {ι : Type} [Fintype ι]
end JetCount
end
end
end

section
section
open MvPolynomial Real WittJet JetCount
open Fintype (card)
open ENNReal (ofReal)
theorem tsum_geometricProb_mul_exp_le_exp {t τ δ : ℝ} (ht : 0 < t) (hτ : t ≤ τ)
    (hδ : -(1 / 16) ≤ δ) : ∑' n, geometricProb t n * ofReal (exp (-(δ * t * n))) ≤
      ofReal (exp (16 / 15 * δ ^ 2 - δ + |δ| * τ)) := by
  have inv_le : (1 + δ)⁻¹ ≤ exp (16 / 15 * δ ^ 2 - δ) := by
    grw [← add_one_le_exp, inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.2 hδ)]
  have rounding_le : max (δ * t) 0 ≤ |δ| * τ := by bound [le_abs_self δ]
  calc _ ≤ ofReal ((1 + δ)⁻¹ * exp (max (δ * t) 0)) := by
        grw [tsum_geometricProb_mul_exp_le ht (by nlinarith), ← one_add_mul,
          div_mul_cancel_right₀ ht.ne']
    _ ≤ _ := by grw [exp_add, inv_le, rounding_le]
namespace Subspace
variable {p : ℕ} {K ι : Type} [Field K] {m : ℕ}
variable [Fact p.Prime] [Fintype ι]
theorem expectedCard_far_from_mean_le {X D s : ℝ} (hX : 8 ≤ X) (hD : 15 * (m + 1) * p ^ m ≤ D)
    (hs : |s| = 1) (i : ι) :
    expectedCard (coordWeight p (m + 1) (1 : ι → ℕ)) ((m + 1) / (X * D))
      {a | D < s * (multidegree p a i - X * D)} ≤ ofReal (exp (-((m + 1) / (5 * X ^ 2)))) := by
  classical
  have p_pos := (Fact.out : p.Prime).pos
  have D_pos : 0 < D := hD.trans_lt' (by positivity)
  let β := (m + 1) / (X * D)
  let w (v : WittIndex ι (m + 1)) := p ^ (v.2 : ℕ) * β
  let τ := 1 / (15 * X)
  have w_le (v) : w v ≤ τ := by
    unfold w β τ
    grw [pow_le_pow_right₀ (mod_cast p_pos) v.2.is_le, ← hD]
    exact le_of_eq (by field)
  set T := {a : WittIndex ι (m + 1) →₀ ℕ | D < s * (multidegree p a i - X * D)}
  let δ := -s / (2 * X)
  let c (v : WittIndex ι (m + 1)) := if v.1 = i then δ else 0
  have abs_eq : |δ| = 1 / (2 * X) := by simp [δ, abs_div, hs, show 0 ≤ X by positivity]
  have le_c (v) : -(1 / 16) ≤ c v := by
    unfold c
    split_ifs
    · exact neg_le_of_abs_le (by grw [abs_eq, ← hX]; norm_num)
    · norm_num
  have mean_le (v) := tsum_geometricProb_mul_exp_le_exp (by positivity) (w_le v) (le_c v)
  have sum_le (a) (far : a ∈ T) : ∑ v, c v * w v * a v ≤ (m + 1) * δ - β / (2 * X) * D :=
    calc _ = δ * β * multidegree p a i := by
          simp [multidegree_apply, Fintype.sum_sigma, c, w, Finset.mul_sum, mul_comm,
            mul_left_comm, mul_assoc]
      _ = (m + 1) * δ - β / (2 * X) * (s * (multidegree p a i - X * D)) := by
          simp only [δ, β]
          field
      _ ≤ _ := by grw [← far.out]
  have sum_eq : ∑ v, (16 / 15 * c v ^ 2 - c v + |c v| * τ) =
      (m + 1) * (16 / 15 * δ ^ 2 - δ + |δ| * τ) := by
    rw [Fintype.sum_sigma, Finset.sum_comm]
    simp [c, mul_sub, mul_add, apply_ite abs, Finset.sum_add_distrib]
  calc _ = ∑' a : T, ∏ v, geometricProb (w v) (a.1 v) := by
        simp [expectedCard, gibbsProb, coordWeight, p_pos.ne', w, β]
    _ ≤ ofReal (exp ((m + 1) * δ - β / (2 * X) * D + (m + 1) * (16 / 15 * δ ^ 2 - δ + |δ| * τ))) :=
        sum_eq ▸ tsum_prod_le_exp mean_le sum_le
    _ = _ := by
        simp only [β, τ, ← sq_abs δ, abs_eq]
        congr 2
        field
variable {q X : ℕ} (par : AuxiliaryParameters (card ι) q X)
variable (p) in
def AuxiliaryParameters.IsBalanced (Q : JetRing K ι (par.lastCoord + 1)) : Prop :=
  ∀ α ∈ Q.support, ∀ i, (multidegree p α i : ℝ) ∈ Set.Icc
    ((1 - 2 / (X + 1)) * (par.degreeUnit * p ^ par.lastCoord) : ℝ)
    (par.degreeUnit * p ^ par.lastCoord)
theorem AuxiliaryParameters.exists_isBalanced {φ : Type} [Fintype φ] (hq : card φ ≤ q + 1)
    (A : φ → Matrix ι ι (WittVector p K)) :
    ∃ Q : JetRing K ι (par.lastCoord + 1), Q ≠ 0 ∧
      ∀ f, par.IsBalanced p (frameExpansion 0 (A f) Q) := by
  have p_pos := (Fact.out : p.Prime).pos
  have B_pos := par.degreeUnit_pos
  have hX := par.eight_le
  set B := par.degreeUnit
  set m := par.lastCoord
  let z : ℝ := (m + 1) / (5 * X ^ 2)
  let D : ℝ := B / (X + 1) * p ^ m
  let β := (m + 1) / (X * D)
  let ω := coordWeight p (m + 1) (1 : ι → ℕ)
  have le_D : 15 * (m + 1) * p ^ m ≤ D := by
    unfold D
    grw [← par.le_div]
    gcongr
    norm_num
  have side (i : ι) (s) (hs : |s| = 1) : CostLE ω β (fun Q : JetRing K _ _ ↦
      ∀ a ∈ Q.support, s * (multidegree p a i - X * D) ≤ D) (ofReal (exp (-z))) :=
    (costLE_notMem _).mono (by simp) (expectedCard_far_from_mean_le (mod_cast hX) le_D hs i)
  have tail (i : ι) : CostLE ω β (fun Q : JetRing K _ _ ↦
      ∀ a ∈ Q.support, |(multidegree p a i : ℝ) - X * D| ≤ D) (2 * ofReal (exp (-z))) :=
    ((side i 1 abs_one).and (side i (-1) (by simp))).mono (by grind) (two_mul _).ge
  have cost : CostLE ω β (fun Q ↦ ∀ f i, ∀ a ∈ (frameExpansion 0 (A f) Q).support,
      |(multidegree p a i : ℝ) - X * D| ≤ D) (∑' _ : φ, ∑' _ : ι, 2 * ofReal (exp (-z))) :=
    .forall fun f ↦ (CostLE.forall tail).comp (Φ := (frameExpansion 0 (A f)).toLinearMap)
      fun _ _ ↦ frameExpansion_mem_totalWeightLE
  have total : expectedCard ω β .univ = 1 := by
    have ne_zero (v) : ω v ≠ 0 := by simp [ω, coordWeight, p_pos.ne']
    rw [← tsum_gibbsProb ne_zero (β := β) (by positivity), ← Finsupp.equivFunOnFinite.tsum_eq,
      ← tsum_univ]
    rfl
  have lt : ∑' _ : φ, ∑' _ : ι, 2 * ofReal (exp (-z)) < 1 :=
    calc _ = ofReal (2 * (card φ * card ι) * exp (-z)) := by
          simp [ENNReal.ofReal_mul, mul_assoc, mul_left_comm]
      _ < 1 := by
          grw [ENNReal.ofReal_lt_one, exp_neg, mul_inv_lt_iff₀ (exp_pos _), one_mul, hq]
          simpa using par.lt_exp
  obtain ⟨Q, -, ne_zero, near⟩ :=
    cost.exists_ne_zero_of_lt_expectedCard (by positivity) (lt.trans_eq total.symm)
  refine ⟨Q, ne_zero, fun f a ha i ↦ ?_⟩
  have lower : (1 - 2 / (X + 1)) * (B * p ^ m) = X * D - D := by field
  have upper : B * p ^ m = X * D + D := by field
  rw [lower, upper]
  exact Set.mem_Icc_iff_abs_le.1 ((abs_sub_comm ..).trans_le (near f i a ha))
end Subspace
end
end

section
section
open MvPolynomial WittJet WittVector Matrix WittVanishing LogTangent Valuation
namespace Subspace
variable {p : ℕ} [Fact p.Prime] {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype ι]
  [DecidableEq ι] {v : Valuation S NNReal} [v.IsTrivialOn K]
section Line
variable {q X : ℕ} {par : AuxiliaryParameters (Fintype.card ι) q X}
  {Q : JetRing K ι (par.lastCoord + 1)} (balanced : par.IsBalanced p Q)
include balanced
omit [DecidableEq ι] [Fact p.Prime] in
theorem AuxiliaryParameters.IsBalanced.le :
    ∀ α ∈ Q.support, ∀ i, multidegree p α i ≤ (AuxiliaryParameters.degreeUnit par) * p ^ par.lastCoord :=
  fun α hα i ↦ mod_cast (balanced α hα i).2
omit [DecidableEq ι] [Fact p.Prime] in
theorem AuxiliaryParameters.IsBalanced.mem_weightLE {ρ J : ℝ} (hρ : |ρ| ≤ J) :
    Q ∈ weightLE K (coordWeight p _ fun _ ↦ ρ) ((Fintype.card ι) * ((AuxiliaryParameters.degreeUnit par) * (ρ + 2 / (X + 1) * J) * p ^ (AuxiliaryParameters.lastCoord par))) := by
  refine MvPolynomial.mem_weightLE.2 fun α hα ↦ ?_
  have term_le (i) : multidegree p α i • ρ ≤ (AuxiliaryParameters.degreeUnit par) * (ρ + 2 / (X + 1) * J) * p ^ par.lastCoord := by
    rw [nsmul_eq_mul]
    nlinarith [abs_le.1 hρ, Set.mem_Icc.1 (balanced α hα i)]
  grw [weight_eq_sum_multidegree_smul, term_le]
  simp
variable {j : ι} {t : ι → ℝ} {γ J : ℝ} (hγ : 0 ≤ γ) (t_le : |t j| ≤ J)
  (gap : ∀ b ≠ j, t j + γ ≤ t b) {V : Matrix ι ι (WittVector p S)}
  {h : ℝ} (nonneg : 0 ≤ h) (hV : ∀ l a, v.WittSizeLE K (par.lastCoord + 1) h (V l a))
  (det_large : Real.exp (-h) ≤ v (V.det.coeff 0))
  (tiny : v.HasSmallTerms K p t (.Iic (par.lightCutoff (∑ a, t a) γ J * p ^ par.lastCoord))
    (-(par.chartDegree * h) * p ^ par.lastCoord) (frameExpansion 0 V Q))
include hγ t_le gap nonneg hV det_large tiny
theorem hasOrderAt_smul_col [CharP S p] (two_le : 2 ≤ (Fintype.card ι)) {ζ : WittVector p S}
    (hζ : v.WittSizeLE K ((AuxiliaryParameters.lastCoord par) + 1) h ζ) :
    v.HasOrderAt (ζ • V.col j) (((((Fintype.card ι) - 2) * (AuxiliaryParameters.degreeUnit par) + 1 : ℕ)) * p ^ (AuxiliaryParameters.lastCoord par)) (-(((eliminationDegree ((AuxiliaryParameters.lastCoord par) + 1) ((Fintype.card ι) * (AuxiliaryParameters.degreeUnit par) + 1)) + 1) * (h + h)) * p ^ (AuxiliaryParameters.lastCoord par)) Q := by
  let F := frameExpansion 0 V Q
  let shift := (Fintype.card ι) * ((AuxiliaryParameters.degreeUnit par) * (t j + 2 / (X + 1) * J) * p ^ (AuxiliaryParameters.lastCoord par))
  set P := par.lightCutoff (∑ a, t a) γ J * p ^ (AuxiliaryParameters.lastCoord par)
  have shift_le : F ∈ weightLE S (coordWeight p _ fun _ ↦ t j) shift :=
    frameExpansion_mem_weightLE (by simp) (by simp) (balanced.mem_weightLE t_le)
  have shifted : v.HasSmallTerms K p (t · - t j) (.Iic (P - shift))
      (-(par.chartDegree * h) * p ^ (AuxiliaryParameters.lastCoord par)) F :=
    tiny.of_mem_weightLE (isLowerSet_Iic _) (by simp) shift_le (by simp [le_sub_iff_add_le])
  let ξ : ι → WittVector p S := Pi.single j ζ
  let ρ (a) := t a - t j + (if a = j then γ else 0) - γ
  have hξ (l) : v.WittSizeLE K ((AuxiliaryParameters.lastCoord par) + 1) h (ξ l) := by
    obtain rfl | ne := eq_or_ne l j <;> simp [ξ, IsIsobaricBelow.zero, *]
  have weightless (l) (ne : ξ l ≠ 0) : t l - t j ≤ 0 := by grind
  have ρ_nonneg (a) : 0 ≤ ρ a := by
    obtain rfl | ne := eq_or_ne a j <;> simp [ρ, le_sub_iff_add_le', *]
  have raised (l a) (ne : (1 : Matrix ι ι (WittVector p S)) l a ≠ 0) : t l - t j ≤ ρ a + γ := by
    obtain rfl : l = a := by_contra fun h ↦ ne (Matrix.one_apply_ne h)
    simp [ρ, ite_nonneg, hγ]
  have expand : frameExpansion (ζ • V.col j) V Q = frameExpansion ξ 1 F := by
    simp [F, ξ, frameExpansion_frameExpansion, WittVector.map_id]
  let r := -(par.chartDegree * h) * p ^ (AuxiliaryParameters.lastCoord par) + ((Fintype.card ι) * ((AuxiliaryParameters.degreeUnit par) * p ^ (AuxiliaryParameters.lastCoord par)) : ℕ) * h
  have small : v.HasSmallTerms K p (ρ · + γ) (.Iic (P - shift)) r
      (frameExpansion (ζ • V.col j) V Q) := by
    have degree : F ∈ totalWeightLE p S _ ((Fintype.card ι) * ((AuxiliaryParameters.degreeUnit par) * p ^ (AuxiliaryParameters.lastCoord par))) :=
      frameExpansion_mem_totalWeightLE (mem_totalWeightLE_of_multidegree_le balanced.le)
    rw [expand]
    exact hasSmallTerms_frameExpansion shifted (isLowerSet_Iic _) degree nonneg hξ
      (wittSizeLE_one_apply nonneg) weightless raised
  have sum_ρ : ∑ a, ρ a = ∑ a, t a - (Fintype.card ι) * (t j + γ) + γ := by
    simp [ρ, Finset.sum_add_distrib]
    ring
  have bound_eq : ((AuxiliaryParameters.degreeUnit par) * p ^ (AuxiliaryParameters.lastCoord par)) • ∑ a, ρ a + (((((Fintype.card ι) - 2) * (AuxiliaryParameters.degreeUnit par) + 1 : ℕ)) * p ^ (AuxiliaryParameters.lastCoord par) : ℕ) * γ = P - shift := by
    simp [sum_ρ, P, shift, AuxiliaryParameters.lightCutoff, two_le]
    ring
  have light_small : HasSmallLightTerms v (ζ • V.col j) V ρ ((AuxiliaryParameters.degreeUnit par) * p ^ (AuxiliaryParameters.lastCoord par)) (((((Fintype.card ι) - 2) * (AuxiliaryParameters.degreeUnit par) + 1 : ℕ)) * p ^ (AuxiliaryParameters.lastCoord par)) r Q := by
    refine hasSmallLightTerms_iff.2 fun I low light ↦ small I ?_
    calc I.weight (coordWeight p _ (ρ · + γ))
      _ = I.weight (coordWeight p _ ρ) + monomialWeight p I * γ := by
        rw [weight_coordWeight_add, weight_coordWeight_const, nsmul_eq_mul]
      _ ≤ P - shift := by grw [light, low, bound_eq]
  have loss_le : r + ((Fintype.card ι) + 1) * (((Fintype.card ι) * ((AuxiliaryParameters.degreeUnit par) * p ^ (AuxiliaryParameters.lastCoord par)) : ℕ) * (((AuxiliaryParameters.lastCoord par) + 1) * ((2 * (Fintype.card ι) + 1) * h))) ≤
      -(((eliminationDegree ((AuxiliaryParameters.lastCoord par) + 1) ((Fintype.card ι) * (AuxiliaryParameters.degreeUnit par) + 1)) + 1) * (h + h)) * p ^ par.lastCoord := by
    have room : 2 * ((eliminationDegree ((AuxiliaryParameters.lastCoord par) + 1) ((Fintype.card ι) * (AuxiliaryParameters.degreeUnit par) + 1)) + 1) + (Fintype.card ι) * (AuxiliaryParameters.degreeUnit par) * (1 + ((Fintype.card ι) + 1) * (((AuxiliaryParameters.lastCoord par) + 1) * (2 * (Fintype.card ι) + 1))) ≤ par.chartDegree :=
      par.eliminationDegree_add_mul_le
    unfold r
    grw [← room]
    exact le_of_eq (by push_cast; ring)
  exact (hasOrderAt_of_light nonneg balanced.le hV ρ_nonneg light_small det_large).mono loss_le
theorem slope_le_one [CharP K p] [CharP S p] [IsAlgClosed K] (hp : par.chartDegree < p)
    (ne_zero : Q ≠ 0) {o : ι} {u : WittVector p S} (inverse : V o j * u = 1)
    (hu : v.WittSizeLE K ((AuxiliaryParameters.lastCoord par) + 1) h u) (i : ι) : v ((V i j * u).coeff 0) ≤ 1 := by
  obtain rfl | ne := eq_or_ne o i
  · simp [inverse]
  obtain ⟨y, hy, unit⟩ :
      ∃ y : ι → WittVector p K, WittJet.eval K _ y Q ≠ 0 ∧ (y o).coeff 0 ≠ 0 := by
    simpa using exists_eval_ne_zero (p := p) (mul_ne_zero ne_zero (X_ne_zero ⟨o, 0⟩))
  let ζ := u * WittVector.map (algebraMap K S) (y o)
  let z := ζ • V.col j
  have hζ : v.WittSizeLE K ((AuxiliaryParameters.lastCoord par) + 1) h ζ := by simpa using hu.mul (.const (y o))
  have hz (l) : v.WittSizeLE K ((AuxiliaryParameters.lastCoord par) + 1) (h + h) (z l) := hζ.mul (hV l j)
  let T : Finset ι := {o, i}ᶜ
  have on_axis (l) (hl : l ∉ T) (off : l ∉ Set.range (Function.Embedding.punit i)) :
      z l = WittVector.map (algebraMap K S) (y l) := by
    obtain rfl : l = o := by simpa [T, show l ≠ i from (off ⟨(), ·.symm⟩)] using hl
    simp [z, ζ, mul_rotate u, mul_assoc, inverse]
  have order : v.HasOrderAt z ((T.card * (AuxiliaryParameters.degreeUnit par) + 1) * p ^ (AuxiliaryParameters.lastCoord par)) (-(((eliminationDegree ((AuxiliaryParameters.lastCoord par) + 1) ((Fintype.card ι) * (AuxiliaryParameters.degreeUnit par) + 1)) + 1) * (h + h)) * p ^ (AuxiliaryParameters.lastCoord par)) Q := by
    rw [Finset.card_compl, Finset.card_pair ne]
    exact hasOrderAt_smul_col balanced hγ t_le gap nonneg hV det_large tiny
      (Fintype.one_lt_card_iff.2 ⟨o, i, ne⟩) hζ
  have e_lt : (eliminationDegree ((AuxiliaryParameters.lastCoord par) + 1) ((Fintype.card ι) * (AuxiliaryParameters.degreeUnit par) + 1)) < p := (par.eliminationDegree_add_mul_le.trans_lt hp).trans_le' (by lia)
  obtain ⟨g, g_ne, -, eliminates⟩ :=
    exists_aeval_mem_ball_of_eval_ne_zero (S := S) hy (.punit i) balanced.le (by simp) e_lt
  have value_mem : aeval (fun _ ↦ (z i).coeff 0) g ∈ v.ball K (-(h + h)) :=
    eliminates v T (by positivity) hz on_axis order
  have integral : v ((z i).coeff 0) ≤ 1 :=
    le_one_of_aeval_mem_ball g_ne ((hz i).coeff_zero_mem ((AuxiliaryParameters.lastCoord par)).succ_pos) value_mem
  simpa [z, ζ, mul_coeff_zero, IsTrivialOn.eq_one _ unit, mul_comm] using integral
end Line
omit [DecidableEq ι] in
theorem ghostComponent_mul_coeff_frameExpansion_mem [CharP S p] {m r : ℕ} (ne : r ≠ 0)
    {Q : JetRing K ι (m + 1)} (degree_le : ∀ α ∈ Q.support, ∀ i, multidegree p α i ≤ r * p ^ m)
    {u : ι → WittVector p S} {G : Matrix ι ι (WittVector p S)} {θ b : ι → ℝ}
    (hu : ∀ i, v.WittSizeLE K (m + 1) (θ i) (u i))
    (hG : ∀ i a, v.WittSizeLE K (m + 1) (r * θ i + b a) (u i ^ r * G i a)) (I) :
    ghostComponent m (∏ i, u i ^ ((r + m) * r)) * (frameExpansion 0 G Q).coeff I ∈
      v.ball K (((r + m) * r : ℕ) * (∑ i, θ i) * p ^ m + Finsupp.weight (coordWeight p _ b) I) := by
  simp only [map_prod, map_pow]
  refine mul_mem_ball_iff.2 fun ne_prod ↦ ?_
  have ne_zero : ∀ i, v ((u i).coeff 0) ≠ 0 := by
    simpa [ghostComponent_eq_pow, Finset.prod_eq_zero_iff, ne, NeZero.ne p] using ne_prod
  let size (i) := Real.log (v ((u i).coeff 0))
  let c (i) := (r + m) * (θ i - size i)
  have nonneg (i) : 0 ≤ c i := mul_nonneg (by positivity) <| sub_nonneg.2 <|
    log_le_of_mem_ball (ne_zero i) ((hu i).coeff_zero_mem m.succ_pos)
  have divided (i a) : v.WittSizeLE K (m + 1) (c i + b a) (G i a) :=
    ((hu i).of_pow_mul le_rfl (ne_zero i) (hG i a)).mono (le_of_eq (by ring))
  have coeff_mem : (frameExpansion 0 G Q).coeff I ∈
      v.ball K ((r * p ^ m) • ∑ i, c i + Finsupp.weight (coordWeight p _ b) I) :=
    coeff_frameExpansion_mem_ball (mem_weightLE_smul_sum_of_multidegree_le degree_le nonneg)
      divided I
  refine ball_mono (le_of_eq ?_) coeff_mem
  simp [c, size, ghostComponent_eq_pow, Real.log_prod, ne_zero, ← Finset.mul_sum]
  ring
end Subspace
end
end

section
section
open MvPolynomial WittJet NumberField WittVanishing Module Size LogTangent
open WittVector (ghostComponent)
open Subring (logHouseBall)
noncomputable section
namespace Subspace
theorem AuxiliaryParameters.exists_inVanishingRange {F : Type} [Field F] [NumberField F]
    [TopVanishing F] {N q X f : ℕ} (two_le : 2 ≤ N) (eight_le : 8 ≤ X)
    (hd : finrank ℚ F ≤ q) (hf : f ≤ q) {Λ J : ℝ} (field_le : logDegreeRootDiscr F ≤ Λ)
    (large : heightThreshold N q X f * Λ ≤ J) :
    ∃ par : AuxiliaryParameters N q X, par.chartSize * Λ ≤ J ∧
      InVanishingRange (.top F) (widthBound N f) 2 (par.lastCoord + 1) par.chartSize Λ (8 * J) := by
  obtain ⟨par, le_threshold⟩ := exists_chartSize_pow_le two_le eight_le q f
  have one_le : 1 ≤ Λ := (one_le_logDegreeRootDiscr F).trans field_le
  have q_pos : 0 < q := finrank_pos.trans_le hd
  have le_B : 64 * ((N + q + 1) * (par.lastCoord + 1)) ≤ par.degreeUnit := by
    unfold degreeUnit; lia
  have B_le : par.degreeUnit ≤ par.chartSize := par.degreeUnit_le_chartSize
  have depth_le : 256 * (par.lastCoord + 1) ≤ par.chartSize := by
    nlinarith only [le_B, B_le, two_le, q_pos]
  have width_le : widthBound N f ≤ par.chartSize :=
    calc 5 * (f + 1) * N ^ 2
      _ ≤ par.degreeUnit * par.degreeUnit ^ 2 := by gcongr <;> lia
      _ ≤ par.chartSize := by grw [← pow_succ', par.pow_le_chartSize le_rfl]
  have two_lt : 2 < widthBound N f := by nlinarith only [two_le]
  set a := widthBound N f
  set n := par.lastCoord + 1
  let Y : ℝ := par.chartSize
  let d := finrank ℚ F
  have d_le_Y : d ≤ Y := Nat.cast_le.2 (by lia)
  have one_le_Y : 1 ≤ Y := d_le_Y.trans' (mod_cast finrank_pos)
  have mul_le {k} (le : k ≤ 2 ^ 40 * a * n) : Y ^ k * Λ ≤ J := by
    grw [← large, ← le_threshold, pow_le_pow_right₀ one_le_Y le, Nat.cast_pow]
  have Λ_le : Y * Λ ≤ J := by simpa using mul_le (k := 1) (by lia)
  have J_nonneg : 0 ≤ J := Λ_le.trans' (by positivity)
  let M := (2 + 3) ^ 2 * a * n
  have exponent_le : 2 ^ 35 * M + 2 ^ 21 * n ≤ 2 ^ 40 * a * n := by
    have le_mul : n ≤ a * n := Nat.le_mul_of_pos_left n two_lt.pos
    lia
  have degree_le := calc Y ^ (2 ^ 35 * M) * (1 + Real.log d) ^ (2 ^ 21 * n)
    _ ≤ Y ^ (2 ^ 35 * M) * Y ^ (2 ^ 21 * n) := by grw [one_add_log_finrank_le, d_le_Y]
    _ ≤ Y ^ (2 ^ 35 * M + 2 ^ 21 * n) * Λ := by grw [← one_le, pow_add, mul_one]
    _ ≤ J := mul_le exponent_le
    _ ≤ 8 * J := by linarith
  have error_le := calc Y ^ (2 ^ 13 * M) * (Λ + logDegreeRootDiscr F)
    _ ≤ 2 * (Y ^ (2 ^ 13 * M) * Λ) := by grw [field_le, mul_add, two_mul]
    _ ≤ 2 * J := by grw [mul_le (exponent_le.trans' (by lia))]
    _ ≤ 8 * J := by linarith
  exact ⟨par, Λ_le, inVanishingRange_top par.lastCoord.succ_pos depth_le ⟨two_lt, width_le⟩
    (hΛ := by linarith) degree_le error_le⟩
structure ApproximateRootBox (F ι φ : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    (Λ : ℝ) extends AdelicBox F ι φ Λ where
  E : φ → Matrix ι ι (𝓞 F)
  g : Polynomial (𝓞 F)
  β : φ → F
  irreducible : Irreducible (g.map (algebraMap _ F))
  det_eq : ∀ c {R : Type} [CommRing R] (σ : 𝓞 F →+* R) (α : R),
    ((A c).map σ + α • (E c).map σ).det = σ (A c).det
  E_mem : ∀ c i l, E c i l ∈ logHouseBall ⊤ Λ
  coeff_mem : ∀ n, g.coeff n ∈ logHouseBall ⊤ Λ
  abs_le : ∀ w : Place F, w.abs (β (chart w)) ≤ Real.exp (w.arch * Λ)
namespace ApproximateRootBox
variable {F ι φ : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {Λ : ℝ}
  (𝓑 : ApproximateRootBox F ι φ Λ) {R R' : Type} [CommRing R] [CommRing R']
def forms (σ : 𝓞 F →+* R) (c : φ) (β : R) : Bool → Matrix ι ι R
  | false => (𝓑.A c).map σ + β • (𝓑.E c).map σ
  | true => 𝓑.g.eval₂ σ β • (𝓑.E c).map σ
def IsShort (t : ι → ℝ) (Y : Matrix ι ι F) : Prop :=
  ∀ (w : Place F) b i a,
    w.abs ((𝓑.forms (algebraMap _ F) (𝓑.chart w) (𝓑.β (𝓑.chart w)) b * Y) i a) ≤
    Real.exp (𝓑.side w i + w.arch * t a)
structure HasGoodReduction {K : Type} [Field K] (ψ : 𝓞 F →+* K) : Prop where
  degree_pos : 0 < (𝓑.g.map ψ).degree
  separable : (𝓑.g.map ψ).Separable
  det_ne : ∀ c, ψ (𝓑.A c).det ≠ 0
theorem map_forms (f : R →+* R') (σ : 𝓞 F →+* R) (c : φ) (β : R) (b : Bool) :
    (𝓑.forms σ c β b).map f = 𝓑.forms (f.comp σ) c (f β) b := by
  ext
  cases b <;> simp [forms, Polynomial.hom_eval₂]
theorem degree_pos : 0 < 𝓑.g.degree :=
  (Polynomial.degree_pos_of_irreducible 𝓑.irreducible).trans_le Polynomial.degree_map_le
def clearingLogSize (r : ℕ) (i : ι) : ℝ := (r : ℝ)⁻¹ * placeAverage (𝓑.side · i) + 2 * Λ
open Real in
theorem exists_pow_clearing_side (r : ℕ) (i : ι) : ∃ u : F, u ≠ 0 ∧
    ∀ w : Place F, w.abs u ≤ exp (w.arch * 𝓑.clearingLogSize r i - (r : ℝ)⁻¹ * 𝓑.side w i) := by
  have archFin := Place.hasFiniteSupport_arch (K := F)
  have sideFin := 𝓑.hasFiniteSupport_side i
  obtain ⟨T, finite, primes_le, outside⟩ := 𝓑.primes_le
  refine exists_ne_zero_abs_le_of_truncatedCount_le finite (by simp +contextual [outside]) ?_
  calc truncatedCount T + logDegreeRootDiscr F ≤ 2 * Λ := by grw [primes_le, 𝓑.field_le, two_mul]
    _ = placeAverage _ := by
      rw [placeAverage_sub, placeAverage_arch_mul, placeAverage_const_mul, clearingLogSize,
        add_sub_cancel_left]
variable [Fintype φ]
variable (ι φ) in
private inductive Coord
  | clearing (i : ι)
  | near (c : φ)
  | entry (l a : ι)
private instance : Fintype (Coord ι φ) := .ofEquiv _ (proxy_equiv% (Coord ι φ))
open Coord AuxiliaryParameters
variable {q invMargin : ℕ} (par : AuxiliaryParameters (Fintype.card ι) q invMargin)
  (hq : Fintype.card φ * 𝓑.g.natDegree ≤ q)
  (j o : ι) (t : ι → ℝ) (γ J : ℝ)
include hq in
private theorem natDegree_le : 𝓑.g.natDegree ≤ q :=
  have : Nonempty φ := ⟨𝓑.chart (.infinite (Classical.arbitrary _))⟩
  (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans hq
private abbrev basis (x : Coord ι φ → R) : Matrix ι ι R := .of fun l a ↦ x (entry l a)
private abbrev boxChartFamily : ChartFamily (𝓞 F) (Coord ι φ ⊕ Fin 2) where
  ChartIndex := φ
  CoordIndex := Option ι ⊕ Bool × ι × ι
  coord c
    | .inl none => X (.inl (near c))
    | .inl (some i) => X (.inl (clearing i))
    | .inr (b, i, a) => X (.inl (clearing i)) ^ par.degreeUnit *
        (𝓑.forms C c (X (.inl (near c))) b * basis (X ∘ .inl) : Matrix ι ι _) i a
  coordWeight
    | .inl none => Λ
    | .inl (some i) => 𝓑.clearingLogSize par.degreeUnit i
    | .inr (_, i, a) => par.degreeUnit * 𝓑.clearingLogSize par.degreeUnit i + t a
  multiplier _ := ∏ i, X (.inl (clearing i)) ^ par.clearingExponent
  γ := -J
private abbrev atlas : Atlas (𝓞 F) (Coord ι φ) (Fin 2) where
  J := Unit
  den := ![(basis X).det, X (entry o j)]
  chartFamily _ := 𝓑.boxChartFamily par t J
variable (F φ) in
private abbrev slope (l : ι) : MvPolynomial (Coord ι φ ⊕ Fin 2) (𝓞 F) :=
  X (.inl (entry l j)) * X (.inr 1)
section Eval
variable (σ : 𝓞 F →+* R) (x : Coord ι φ ⊕ Fin 2 → R)
private theorem isPoint_atlas_iff : (atlas 𝓑 par j o t J).IsPoint σ x ↔
    (basis (x ∘ .inl)).det * x (.inr 0) = 1 ∧ x (.inl (entry o j)) * x (.inr 1) = 1 := by
  simp [Atlas.IsPoint, basis, eval₂_det_X]
private theorem eval₂_coord_inr (c : φ) (b : Bool) (i a : ι) :
    eval₂ σ x ((𝓑.boxChartFamily par t J).coord c (.inr (b, i, a))) =
      x (.inl (clearing i)) ^ par.degreeUnit *
        (𝓑.forms σ c (x (.inl (near c))) b * basis (x ∘ .inl)) i a := by
  simp only [← coe_eval₂Hom, map_mul, ← Matrix.map_apply (f := eval₂Hom σ x), Matrix.map_mul,
    map_forms]
  simp [basis, Matrix.map, -coe_eval₂Hom]
end Eval
omit [Fintype φ] in
private theorem clearingExponent_mul_sum_le :
    par.clearingExponent * ∑ i, (𝓑.clearingLogSize par.degreeUnit i + Λ) ≤
      (par.degreeUnit + par.lastCoord) * logSize 𝓑.side + 3 * (par.chartSize * Λ) := by
  have Λ_nonneg := 𝓑.bound_nonneg
  calc _ = (par.degreeUnit + par.lastCoord) * logSize 𝓑.side +
          3 * ((Fintype.card ι * par.clearingExponent : ℕ) * Λ) := by
        simp [clearingLogSize, clearingExponent, Finset.sum_add_distrib, ← Finset.mul_sum]
        field [par.degreeUnit_pos.ne']
    _ ≤ _ := by grw [par.mul_clearingExponent_le]
section Point
variable {𝓑 j o t J} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra (AlgebraicClosure (ZMod p)) S]
  {x : Coord ι φ ⊕ Fin 2 → WittVector p S} {Q : JetRing (AlgebraicClosure (ZMod p)) ι (par.lastCoord + 1)}
variable (𝓑) in
private theorem eventually_hasGoodReduction : ∀ᶠ p in Filter.atTop,
    ∀ (K : Type) [Field K] [CharP K p] (ψ : 𝓞 F →+* K), 𝓑.HasGoodReduction ψ := by
  obtain ⟨δ, δ_ne, u, v, bezout⟩ :
      ∃ δ ≠ 0, ∃ u v, u * 𝓑.g + v * 𝓑.g.derivative = Polynomial.C δ :=
    𝓑.g.exists_mul_add_mul_eq_C_of_isCoprime
      (by simpa [Polynomial.Separable] using 𝓑.irreducible.separable)
  have pos := 𝓑.degree_pos
  have lead_ne : 𝓑.g.leadingCoeff ≠ 0 := by simpa using Polynomial.ne_zero_of_degree_gt pos
  have det_ne (c) : (𝓑.A c).det ≠ 0 :=
    ne_zero_of_map ((RingHom.map_det ..).trans_ne (𝓑.det_ne c))
  filter_upwards [eventually_map_ne_zero lead_ne, eventually_map_ne_zero δ_ne,
    Filter.eventually_all.2 fun c ↦ eventually_map_ne_zero (det_ne c)]
    with p lead_ne δ_ne det_ne K _ _ ψ
  have bezout_map : u.map ψ * 𝓑.g.map ψ + v.map ψ * 𝓑.g.derivative.map ψ = .C (ψ δ) := by
    simpa using congrArg (Polynomial.map ψ) bezout
  exact
    { degree_pos := pos.trans_eq (𝓑.g.degree_map_eq_of_leadingCoeff_ne_zero ψ (lead_ne K ψ)).symm
      separable := ⟨(ψ δ)⁻¹ • u.map ψ, (ψ δ)⁻¹ • v.map ψ, by
        simp [← smul_add, bezout_map, Polynomial.smul_C, δ_ne K ψ]⟩
      det_ne c := det_ne c K ψ }
variable [CharP S p] {σ : 𝓞 F →+* WittVector p (AlgebraicClosure (ZMod p))}
  (good : 𝓑.HasGoodReduction (WittVector.constantCoeff.comp σ))
include good
omit [Fintype φ] in
private theorem exists_wittSizeLE {v : Valuation S NNReal}
    (c : φ) {m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {β : WittVector p S} (hβ : v.WittSizeLE ((AlgebraicClosure (ZMod p))) (m + 1) s β) (Y : Matrix ι ι (WittVector p S)) :
    ∃ α : (𝓑.g.map σ).rootSet (WittVector p ((AlgebraicClosure (ZMod p)))), ∀ ⦃r u i a⦄,
      (∀ b, v.WittSizeLE ((AlgebraicClosure (ZMod p))) (m + 1) r (u * (𝓑.forms (baseChange S σ) c β b * Y) i a)) →
      v.WittSizeLE ((AlgebraicClosure (ZMod p))) (m + 1) (r + m * (𝓑.g.natDegree * s))
        (u * ((𝓑.forms σ c α false).map (WittVector.map (algebraMap ((AlgebraicClosure (ZMod p))) S)) * Y) i a) := by
  obtain ⟨α, nearest⟩ := exists_root_wittSizeLE_sub_mul (f := 𝓑.g.map σ)
    Polynomial.natDegree_map_le (by simpa only [Polynomial.map_map] using good.degree_pos.ne')
    (by simpa only [Polynomial.map_map] using good.separable) hs hβ
  refine ⟨α, fun r u i a le ↦ ?_⟩
  let z := u * ((𝓑.E c).map (baseChange S σ) * Y) i a
  have error_le : v.WittSizeLE ((AlgebraicClosure (ZMod p))) (m + 1) (r + m * (𝓑.g.natDegree * s))
      ((β - WittVector.map (algebraMap ((AlgebraicClosure (ZMod p))) S) α.1) * z) :=
    nearest r z (by simpa [forms, z, Polynomial.eval₂_map, mul_left_comm u] using le true)
  have entry_eq : u * ((𝓑.forms σ c α false).map (WittVector.map (algebraMap ((AlgebraicClosure (ZMod p))) S)) * Y) i a =
      u * (𝓑.forms (baseChange S σ) c β false * Y) i a -
        (β - WittVector.map (algebraMap ((AlgebraicClosure (ZMod p))) S) α.1) * z := by
    rw [map_forms]
    simp [forms, z, add_mul]
    ring
  rw [entry_eq]
  exact ((le false).mono (le_add_of_nonneg_right (by positivity))).sub error_le
include hq in
private theorem clearsPoles_coeff_frameExpansion {P : ℝ}
    (gain : (par.degreeUnit + par.lastCoord) * logSize 𝓑.side + 3 * (par.chartSize * Λ) + P ≤ -J)
    (balanced : ∀ c (α : (𝓑.g.map σ).rootSet (WittVector p ((AlgebraicClosure (ZMod p))))),
      par.IsBalanced p (frameExpansion 0 (𝓑.forms σ c α false)⁻¹ Q))
    {I : _ →₀ ℕ} (light : I.weight (coordWeight p _ t) ≤ P * p ^ par.lastCoord)
    (w : Valuation S NNReal) :
    (𝓑.boxChartFamily par t J).ClearsPoles (par.lastCoord + 1) par.chartDegree σ x w
      ((frameExpansion 0 (basis (x ∘ .inl)) Q).coeff I) := by
  intro c τ hτ s hs sizes
  let B := par.degreeUnit
  let m := par.lastCoord
  let e := par.clearingExponent
  let θ := 𝓑.clearingLogSize B
  let d := 𝓑.g.natDegree
  let Y := basis (x ∘ .inl)
  let u (i : ι) := x (.inl (clearing i))
  let β := x (.inl (near c))
  suffices ghostComponent m (∏ i, u i ^ e) * (frameExpansion 0 Y Q).coeff I ∈
      w.ball ((AlgebraicClosure (ZMod p))) ((τ * -J + par.chartDegree * s) * p ^ m) by simpa
  have near_le : w.WittSizeLE ((AlgebraicClosure (ZMod p))) (m + 1) (τ * Λ + s) β := by simpa using sizes (.inl none)
  have form_le (b i a) : w.WittSizeLE ((AlgebraicClosure (ZMod p))) (m + 1) (τ * (B * θ i + t a) + s)
      (u i ^ B * (𝓑.forms (baseChange S σ) c β b * Y) i a) :=
    𝓑.eval₂_coord_inr par t J _ x c b i a ▸ sizes (.inr (b, i, a))
  have clearing_le (i) : w.WittSizeLE ((AlgebraicClosure (ZMod p))) (m + 1) (τ * (θ i + Λ) + s) (u i) :=
    .mono (by simpa using sizes (.inl i)) (by grw [← 𝓑.bound_nonneg, add_zero])
  have nonneg : 0 ≤ τ * Λ + s := by positivity [𝓑.bound_nonneg]
  obtain ⟨α, nearest⟩ := exists_wittSizeLE good c nonneg near_le Y
  let M := 𝓑.forms σ c α false
  let G := M.map (WittVector.map (algebraMap ((AlgebraicClosure (ZMod p))) S)) * Y
  have degree_le : m * d + 1 ≤ B := by
    grw [show d ≤ q from 𝓑.natDegree_le hq]
    unfold B AuxiliaryParameters.degreeUnit; lia
  have loss_le : m * (d * (τ * Λ + s)) + s ≤ B * (τ * Λ + s) :=
    calc _ ≤ (m * d + 1 : ℕ) * (τ * Λ + s) := by
          push_cast
          linarith [mul_nonneg hτ 𝓑.bound_nonneg]
      _ ≤ B * (τ * Λ + s) := by grw [degree_le]
  have value_le (i a) : w.WittSizeLE ((AlgebraicClosure (ZMod p))) (m + 1) (B * (τ * (θ i + Λ) + s) + τ * t a)
      (u i ^ B * G i a) :=
    (nearest (form_le · i a)).mono (by linarith only [loss_le])
  have unit : IsUnit M.det := WittVector.isUnit_of_coeff_zero_ne_zero _ <| by
    simpa only [M, forms, 𝓑.det_eq] using! good.det_ne c
  have expansion_eq : frameExpansion 0 Y Q = frameExpansion 0 G (frameExpansion 0 M⁻¹ Q) := by
    simp [G, frameExpansion_frameExpansion, ← Matrix.mul_assoc, ← Matrix.map_mul,
      M.nonsing_inv_mul unit]
  let multiplierSize := e * ∑ i, (τ * (θ i + Λ) + s)
  let cost := I.weight (coordWeight p _ fun a ↦ τ * t a)
  have cleared : ghostComponent m (∏ i, u i ^ e) * (frameExpansion 0 Y Q).coeff I ∈
      w.ball ((AlgebraicClosure (ZMod p))) (multiplierSize * p ^ m + cost) := by
    rw [expansion_eq]
    exact ghostComponent_mul_coeff_frameExpansion_mem par.degreeUnit_pos.ne' (balanced c α).le
      clearing_le value_le I
  have multiplier_le : multiplierSize ≤
      τ * ((B + m) * logSize 𝓑.side + 3 * (par.chartSize * Λ)) + par.chartDegree * s :=
    calc multiplierSize = τ * (e * ∑ i, (θ i + Λ)) + (Fintype.card ι * e : ℕ) * s := by
          simp [multiplierSize, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
      _ ≤ _ := by
          grw [par.mul_clearingExponent_le, Nat.le_self_pow two_ne_zero par.chartSize,
            𝓑.clearingExponent_mul_sum_le]
  have cost_le : cost ≤ τ * (P * p ^ m) :=
    (weight_coordWeight_map (.mulLeft τ) t I).trans_le (mul_le_mul_of_nonneg_left light hτ)
  have size_le : multiplierSize * p ^ m + cost ≤ (τ * -J + par.chartDegree * s) * p ^ m := by
    linear_combination (p : ℝ) ^ m * multiplier_le + cost_le + (p : ℝ) ^ m * τ * gain
  exact Valuation.ball_mono size_le cleared
end Point
include hq in
variable {j o t γ J} in
private theorem exists_forall_slope_le_one (hγ : 0 ≤ γ) (t_le : |t j| ≤ J)
    (gap : ∀ b ≠ j, t j + γ ≤ t b)
    (gain : (par.degreeUnit + par.lastCoord) * logSize 𝓑.side + 3 * (par.chartSize * Λ) +
      par.lightCutoff (∑ a, t a) γ J ≤ -J) :
    ∃ p₀, ∀ 𝒯 : (atlas 𝓑 par j o t J).VanishingChain (par.lastCoord + 1) 2 par.chartDegree,
      p₀ < 𝒯.p → ∀ w ∈ 𝒯.T 1, ∀ l,
        w.v ((𝒯.value (slope F φ j l)).coeff 0) ≤ 1 := by
  obtain ⟨p₀, reduction⟩ := 𝓑.eventually_hasGoodReduction.exists_forall_of_atTop
  refine ⟨max p₀ par.chartDegree, fun 𝒯 large w hw l ↦ ?_⟩
  obtain ⟨p₀_lt, hp⟩ := max_lt_iff.1 large
  have good : 𝓑.HasGoodReduction (WittVector.constantCoeff.comp 𝒯.σ) :=
    reduction _ p₀_lt.le _ _
  let roots := (𝓑.g.map 𝒯.σ).rootSet (WittVector 𝒯.p (AlgebraicClosure (ZMod 𝒯.p)))
  have card_le : Fintype.card φ * roots.ncard ≤ q := by
    grw [Polynomial.ncard_rootSet_le, Polynomial.natDegree_map_le, hq]
  let frameInv : Option (φ × roots) → Matrix ι ι (WittVector 𝒯.p (AlgebraicClosure (ZMod 𝒯.p)))
    | none => 1
    | some (c, α) => (𝓑.forms 𝒯.σ c α false)⁻¹
  obtain ⟨Q, ne_zero, in_frames⟩ := par.exists_isBalanced (by simpa) frameInv
  have balanced : par.IsBalanced 𝒯.p Q := by
    simpa [frameInv, frameExpansion_one] using in_frames none
  let Y := basis (𝒯.x ∘ .inl)
  let QY := frameExpansion 0 Y Q
  have linear (i a) : (Y i a).IsIsobaricBelow (valuesWeightLE (par.lastCoord + 1) 𝒯.x) _ 1 :=
    isIsobaricBelow_valuesWeightLE _ 𝒯.x _
  let k := Fintype.card ι * (par.degreeUnit * 𝒯.p ^ par.lastCoord)
  have total : Q ∈ totalWeightLE 𝒯.p _ _ k := mem_totalWeightLE_of_multidegree_le balanced.le
  have k_le : k • 1 ≤ par.chartDegree * 𝒯.p ^ par.lastCoord := by
    grw [← par.eliminationDegree_add_mul_le]
    lia
  have bounded (I) : QY.coeff I ∈ valuesDegreeLE (par.lastCoord + 1) par.chartDegree 𝒯.x :=
    valuesWeightLE_mono k_le <|
      coeff_frameExpansion_mem valuesWeightLE_mono zero_le_one total (fun _ ↦ .zero) linear I
  have tiny (I) (light : I.weight (coordWeight 𝒯.p _ t) ≤
        par.lightCutoff (∑ a, t a) γ J * 𝒯.p ^ par.lastCoord) :
      QY.coeff I ∈ w.decayGE par.chartDegree :=
    (𝒯.cleared () 0 _ (bounded I) fun w' _ ↦ clearsPoles_coeff_frameExpansion par hq good gain
      (fun c α ↦ in_frames (some (c, α))) light w'.v).1 w hw
  let u := 𝒯.x (.inr 1)
  obtain ⟨det_inverse, entry_inverse⟩ : Y.det * 𝒯.x (.inr 0) = 1 ∧ Y o j * u = 1 :=
    (isPoint_atlas_iff ..).1 𝒯.isPoint
  have det_large : Real.exp (-w.bound) ≤ w.v (Y.det.coeff 0) :=
    (w.le _).exp_neg_le_of_mul_eq_one det_inverse
  have integral : w.v ((Y l j * u).coeff 0) ≤ 1 :=
    slope_le_one balanced hγ t_le gap w.bound.coe_nonneg (hV := fun _ _ ↦ w.le _) det_large tiny hp
      ne_zero entry_inverse (hu := w.le _) l
  simpa only [eval₂_mul, eval₂_X] using! integral
omit [Fintype φ] in
private theorem forms_mem {σ : Type} (c : φ) (β : σ) (b : Bool) (i l : ι) :
    𝓑.forms C c (X β) b i l ∈ smallPolysOver (1 + 2 * 𝓑.g.natDegree + 2) (logHouseBall ⊤ Λ) σ := by
  have const {a} (ha : a ∈ logHouseBall (⊤ : Subring (𝓞 F)) Λ) (s) :
      C a ∈ smallPolysOver (s + 1) (logHouseBall ⊤ Λ) σ :=
    C_mem_smallPolyValues (mem_smallPolyValues_self s.succ_pos ha)
  cases b with
  | false =>
    have term_mem : X β * C (𝓑.E c i l) ∈ smallPolysOver 2 (logHouseBall ⊤ Λ) σ :=
      mul_mem_smallPolyValues_add (X_mem_smallPolysOver β) (const (𝓑.E_mem ..) 0)
    exact add_mem_smallPolyValues_of_lt (const (𝓑.A_mem ..) 0) term_mem (by omega)
  | true =>
    have value_mem :
        𝓑.g.eval₂ C (X β) ∈ smallPolysOver (1 + 2 * 𝓑.g.natDegree) (logHouseBall ⊤ Λ) σ :=
      map_mem_smallPolyValues (Polynomial.eval₂RingHom C (X β)) (by simp +contextual [Set.MapsTo])
        (polynomial_mem_smallPolyValues_of_coeff le_rfl
          fun n => mem_smallPolyValues_self le_rfl (𝓑.coeff_mem n))
    exact mul_mem_smallPolyValues_add value_mem (const (𝓑.E_mem ..) 1)
private theorem width_atlas_add_le [Nontrivial ι] :
    (atlas 𝓑 par j o t J).width + 2 * Fintype.card ι + 3 ≤
      widthBound (Fintype.card ι) (Fintype.card φ) := by
  let N := Fintype.card ι
  let f := Fintype.card φ
  have two_le : 2 ≤ N := Fintype.one_lt_card
  calc _ = N ^ 2 + 3 * N + 8 + f * (2 * N ^ 2 + N + 4) := by
        simp [Atlas.width, ← Fintype.card_congr (proxy_equiv% (Coord ι φ))]
        ring
    _ ≤ 5 * N ^ 2 + f * (5 * N ^ 2) := by gcongr <;> nlinarith
    _ = 5 * (f + 1) * N ^ 2 := by ring
include hq in
private theorem sizeLE_atlas :
    (atlas 𝓑 par j o t J).SizeLE par.chartSize (logHouseBall ⊤ Λ) := by
  let B := par.degreeUnit
  let N := Fintype.card ι
  let d := 𝓑.g.natDegree
  let e := par.clearingExponent
  let coeffs := (⊤ : Subring (𝓞 F)).logHouseBall Λ
  have det_mem : (atlas 𝓑 par j o t J).den 0 ∈
      smallPolysOver (N * (1 + N)) coeffs (Coord ι φ) :=
    det_mem_smallPolyValues_of_le (fun _ _ ↦ X_mem_smallPolysOver _) le_rfl
  have value_mem (c b i a) : (𝓑.boxChartFamily par t J).coord c (.inr (b, i, a)) ∈
      smallPolysOver (B + (1 + 2 * d + 2 + 1 + N)) coeffs (Coord ι φ ⊕ Fin 2) :=
    mul_mem_smallPolyValues_add (X_pow_mem_smallPolysOver _ B)
      (mul_apply_mem_smallPolyValues_add (𝓑.forms_mem c _ b)
        (fun _ _ ↦ X_mem_smallPolysOver _) i a)
  have mult_mem : ∏ i, X (.inl (clearing i)) ^ e ∈
      smallPolysOver (N * e) coeffs (Coord ι φ ⊕ Fin 2) :=
    prod_mem_smallPolyValues_mul fun _ _ ↦ X_pow_mem_smallPolysOver _ e
  have le_B : 64 * (N + d + 1) ≤ B := by unfold B AuxiliaryParameters.degreeUnit; have := 𝓑.natDegree_le hq; lia
  have mem_of_le {σ : Type} {s f} (hf : f ∈ smallPolysOver s coeffs σ)
      (hs : s ≤ B ^ 2 := by nlinarith only [le_B]) :
      f ∈ smallPolysOver par.chartSize coeffs σ :=
    smallPolysOver_mono (hs.trans (par.pow_le_chartSize (by omega))) subset_rfl hf
  exact
    { den
        | 0 => mem_of_le det_mem
        | 1 => mem_of_le (X_mem_smallPolysOver _)
      coord
        | _, _, .inl none | _, _, .inl (some _) => mem_of_le (X_mem_smallPolysOver _)
        | _, c, .inr (b, i, a) => mem_of_le (value_mem c b i a)
      mult _ _ := smallPolysOver_mono par.mul_clearingExponent_le subset_rfl mult_mem }
variable {𝓑 t J} in
private theorem abs_coordWeight_le (t_le : ∀ a, |t a| ≤ J) (Λ_le : par.degreeUnit * Λ ≤ J)
    (side_le : logSize 𝓑.side ≤ 2 * J) (l) :
    |(𝓑.boxChartFamily par t J).coordWeight l| ≤ 8 * J := by
  let B : ℝ := par.degreeUnit
  let θ := 𝓑.clearingLogSize par.degreeUnit
  have one_le : 1 ≤ B := Nat.one_le_cast.2 par.degreeUnit_pos
  have Λ_nonneg := 𝓑.bound_nonneg
  have mean_nonneg (i) : 0 ≤ placeAverage (𝓑.side · i) := placeAverage_nonneg (𝓑.side_nonneg · i)
  have θ_nonneg (i) : 0 ≤ θ i := by
    unfold θ clearingLogSize
    positivity [mean_nonneg i]
  have θ_le (i) : B * θ i ≤ 4 * J :=
    calc _ = placeAverage (𝓑.side · i) + 2 * (B * Λ) := by
          unfold θ clearingLogSize B at *
          field
      _ ≤ _ := by linarith [Finset.single_le_sum (fun i _ ↦ mean_nonneg i) (Finset.mem_univ i)]
  have le_mul (i) : θ i ≤ B * θ i := le_mul_of_one_le_left (θ_nonneg i) one_le
  exact match l with
    | .inl none => show |Λ| ≤ 8 * J by grind [le_mul_of_one_le_left Λ_nonneg one_le]
    | .inl (some i) => show |θ i| ≤ 8 * J by grind [le_mul i, θ_le i]
    | .inr (_, i, a) => show |B * θ i + t a| ≤ 8 * J by grind [le_mul i, θ_le i, t_le a]
open Matrix
variable {𝓑 j o t γ J} {Y : Matrix ι ι F} (hY : Y.det ≠ 0)
    (β_le : ∀ c, absLogHeight₁ (𝓑.β c) ≤ 8 * J)
  (Y_le : ∀ l a, absLogHeight₁ (Y l a) ≤ 8 * J) (short : 𝓑.IsShort t Y)
include hY β_le Y_le short
private theorem exists_hasLargeMultipliers_atlas (ho : Y o j ≠ 0)
    (t_le : ∀ a, |t a| ≤ J) (Λ_le : par.degreeUnit * Λ ≤ J)
    (side_le : logSize 𝓑.side ≤ 2 * J) :
    ∃ x, basis (x ∘ .inl) = Y ∧ (atlas 𝓑 par j o t J).HasLargeMultipliers (.top F) (8 * J) J x := by
  choose u hu u_le using 𝓑.exists_pow_clearing_side par.degreeUnit
  let θ := 𝓑.clearingLogSize par.degreeUnit
  let x : Coord ι φ ⊕ Fin 2 → F
    | .inl (clearing i) => u i
    | .inl (near c) => 𝓑.β c
    | .inl (entry l a) => Y l a
    | .inr i => ![Y.det, Y o j]⁻¹ i
  have weight_le := abs_coordWeight_le par t_le Λ_le side_le
  have integral (i) (w : Place F) : w.abs (u i) ≤ Real.exp (w.arch * θ i) := by
    grw [u_le, ← 𝓑.side_nonneg, mul_zero, sub_zero]
  have height_le : ∀ c, absLogHeight₁ (x (.inl c)) ≤ 8 * J
    | clearing i => (absLogHeight₁_le_abs_of_abs_le (integral i)).trans (weight_le (.inl i))
    | near c => β_le c
    | entry l a => Y_le l a
  have coord_le (w : Place F) :
      ∀ l, w.abs (aeval x ((𝓑.boxChartFamily par t J).coord (𝓑.chart w) l)) ≤
        Real.exp (w.arch * (𝓑.boxChartFamily par t J).coordWeight l)
    | .inl none => by simpa using 𝓑.abs_le w
    | .inl (some i) => by simpa using integral i w
    | .inr (b, i, a) => by
      rw [aeval_def, eval₂_coord_inr, map_mul, map_pow]
      calc _ ≤ Real.exp (w.arch * θ i - (par.degreeUnit : ℝ)⁻¹ * 𝓑.side w i) ^ par.degreeUnit *
            Real.exp (𝓑.side w i + w.arch * t a) := by
            gcongr
            · exact u_le i w
            · exact short w b i a
        _ = _ := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            exact congrArg _ (by field [par.degreeUnit_pos.ne'])
  let μ (w) := aeval x ((𝓑.boxChartFamily par t J).multiplier (𝓑.chart w))
  have ne_zero (w) : μ w ≠ 0 := by simp [μ, x, Finset.prod_eq_zero_iff, hu]
  have le_mean : -J + J ≤ placeAverage fun w ↦ Real.log (w.abs (μ w)) := by
    dsimp only [μ]
    rw [placeAverage_log_abs, neg_add_cancel]
  exact ⟨x, rfl,
    { isPoint := (isPoint_atlas_iff ..).2 ⟨mul_inv_cancel₀ hY, mul_inv_cancel₀ ho⟩
      height_le
      abs_coordWeight_le _ := weight_le
      abs_γ_le _ := show |-J| ≤ 8 * J by grind [t_le j]
      exists_chart _ :=
        ⟨𝓑.chart, fun w l ↦ OrderWithModulus.isNear_top (coord_le w l), ne_zero, le_mean⟩ }⟩
include hq in
theorem height_col_le_of_gap [TopVanishing F] [Nontrivial ι] (hd : finrank ℚ F ≤ q)
    (eight_le : 8 ≤ invMargin)
    (t_le : ∀ a, |t a| ≤ J) (hγ : 0 ≤ γ) (gap : ∀ b ≠ j, t j + γ ≤ t b)
    (large : heightThreshold (Fintype.card ι) q invMargin (Fintype.card φ) * Λ ≤ J)
    (V_le : logSize 𝓑.side ≤ 2 * J)
    (volume : (2 * Fintype.card ι + 1 / 8) * J ≤
      (invMargin + 1) * (γ - logSize 𝓑.side - ∑ a, t a)) :
    q * invMargin * absLogHeight (Y.col j) ≤ J := by
  have Λ_nonneg := 𝓑.bound_nonneg
  have frames_le : Fintype.card φ ≤ q :=
    hq.trans' (Nat.le_mul_of_pos_right _ (𝓑.g.natDegree_pos_iff_degree_pos.2 𝓑.degree_pos))
  obtain ⟨par, Λ_le : par.chartSize * Λ ≤ J, range⟩ :=
    exists_inVanishingRange Fintype.one_lt_card eight_le hd frames_le 𝓑.field_le large
  obtain ⟨b, ne⟩ := exists_ne j
  have γ_le : γ ≤ 2 * J := by grind [gap b ne, t_le j, t_le b]
  have J_nonneg : 0 ≤ J := by linarith
  let multiplierSize := (par.degreeUnit + par.lastCoord) * logSize 𝓑.side
  let cutoff := par.lightCutoff (∑ a, t a) γ J
  have comparison : multiplierSize + cutoff ≤ -4 * J :=
    par.add_lightCutoff_le J_nonneg V_le γ_le volume
  have gain : multiplierSize + 3 * (par.chartSize * Λ) + cutoff ≤ -J := by linarith
  obtain ⟨o, ho⟩ : ∃ o, Y o j ≠ 0 := not_forall.1 (mt (det_eq_zero_of_column_eq_zero j) hY)
  obtain ⟨p₀, integral⟩ := 𝓑.exists_forall_slope_le_one par hq (o := o) hγ (t_le j) gap gain
  obtain ⟨x, rfl, gains : (atlas 𝓑 par j o t J).HasLargeMultipliers _ (8 * J) J x⟩ :=
    exists_hasLargeMultipliers_atlas par hY β_le Y_le short ho t_le
      (Λ_le := by grw [par.degreeUnit_le_chartSize, Λ_le]) V_le
  let g := 8 * J / par.chartSize ^ 2
  have add_le : q * invMargin * g + g ≤ J := by
    have le_sq : 8 * (q * invMargin + 1) ≤ par.chartSize ^ 2 := by
      grw [← Nat.le_self_pow two_ne_zero, ← par.degreeUnit_le_chartSize]
      unfold degreeUnit; lia
    unfold g
    grw [← Nat.cast_pow, ← le_sq]
    exact le_of_eq (by push_cast; field)
  have surplus_le : g ≤ J := le_of_add_le_of_nonneg_right add_le (by positivity)
  have slope_mem (l) : slope F φ j l ∈ smallPolysOver par.chartSize (logHouseBall ⊤ Λ) _ :=
    smallPolysOver_mono (show 1 + 1 ≤ _ by linarith [range.mul_depth_le]) subset_rfl
      (mul_mem_smallPolyValues_add (X_mem_smallPolysOver _) (X_mem_smallPolysOver _))
  have slopes_lt : affineAbsLogHeight (fun l ↦ aeval x (slope F φ j l)) < g :=
    Atlas.affineAbsLogHeight_lt range (sizeLE_atlas 𝓑 par hq j o t J) (width_atlas_add_le ..)
      (gains.mono le_rfl surplus_le) slope_mem integral
  have ne_zero : x (.inr 1) ≠ 0 := right_ne_zero_of_mul_eq_one (gains.isPoint 1)
  have col_eq : absLogHeight ((basis (x ∘ .inl)).col j) =
      absLogHeight fun l ↦ aeval x (slope F φ j l) := by
    rw [← absLogHeight_const_mul _ ne_zero]
    simp [mul_comm]
  calc _ ≤ q * invMargin * g := by grw [col_eq, absLogHeight_le_affineAbsLogHeight, slopes_lt]
    _ ≤ J := le_of_add_le_of_nonneg_left add_le (by positivity)
end ApproximateRootBox
end Subspace
end
end
end

section
open NumberField Height Module Real Matrix Subspace IsDedekindDomain WittVanishing
namespace Subspace
variable {F ι φ : Type} [Field F] [NumberField F] [Fintype ι] [Fintype φ] {Λ : ℝ}
namespace AdelicBox
section Shortest
variable [DecidableEq ι] {B : AdelicBox F ι φ Λ} {Y : Matrix ι ι F} {t : ι → ℝ}
variable (B) in
noncomputable abbrev toApproximateRootBox : ApproximateRootBox F ι φ Λ where
  toAdelicBox := B
  E := 0
  g := .X
  β := 0
  irreducible := by simpa using Polynomial.irreducible_X
  det_eq _ _ _ σ _ := by simp [σ.map_det]
  E_mem _ _ _ := Subring.zero_mem_logHouseBall _
  coeff_mem _ := by
    simp [Polynomial.coeff_X, ite_mem, Subring.zero_mem_logHouseBall,
      Subring.one_mem_logHouseBall _ B.bound_nonneg]
  abs_le _ := by simp [exp_nonneg]
omit [Fintype φ] in
theorem IsShort.toApproximateRootBox (short : B.IsShort t Y) :
    B.toApproximateRootBox.IsShort t Y := by
  intro w error i a
  cases error with
  | false =>
    simpa [ApproximateRootBox.forms] using! short a w i
  | true =>
    simp [ApproximateRootBox.forms, exp_nonneg]
end Shortest
end AdelicBox
end Subspace

set_option maxHeartbeats 1100000 in
theorem OMA.solution : OMA.R_wp_skolem_problem_R2_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro K fk nk vanish d ι φ fi di ff ni L J g X A Y t j w v a b S n q r V M
    det mem field cost outside ha hb hY Yle arch fin eight tle ng sep large Vle room
  letI : TopVanishing K := ⟨vanish⟩
  let chart : Place K → φ
    | .infinite u => w u
    | .finite u => v (FinitePlace.mk u)
  let side : Place K → ι → ℝ
    | .infinite u => a u
    | .finite u => fun i => b (FinitePlace.mk u) i / (Place.finite u).localDegree
  let B : AdelicBox K ι φ L := {
    A, chart, side, det_ne := det
    A_mem := fun c i l => ⟨trivial, mem c i l⟩
    field_le := field
    side_nonneg := by
      rintro (u | u) i
      · exact ha u i
      · exact div_nonneg (hb _ _) (Nat.cast_nonneg _)
    primes_le := by
      let T := S.map ⟨_, FinitePlace.maximalIdeal_injective⟩
      refine ⟨T, T.finite_toSet, ?_, ?_⟩
      · rw [truncatedCount_coe, Finset.sum_map]
        exact cost
      intro u hu
      have out : FinitePlace.mk u ∉ S := fun h =>
        hu (Finset.mem_map.mpr ⟨_, h, FinitePlace.maximalIdeal_mk _⟩)
      funext i
      simp [side, outside _ out] }
  have vol : logSize B.side = V := by
    apply Finset.sum_congr rfl
    intro i _
    rw [eq_div_iff (by exact_mod_cast (finrank_pos (R := ℚ) (M := K)).ne'), mul_comm,
      FinitePlace.finrank_mul_placeAverage (B.hasFiniteSupport_side i)]
    congr 1
    apply congrArg finsum
    funext u
    have pos := (Place.finite u.maximalIdeal).localDegree_pos
    change ((Place.finite u.maximalIdeal).localDegree : ℝ) * side (.finite u.maximalIdeal) i = b u i
    simp [side, FinitePlace.mk_maximalIdeal, mul_div_cancel₀ _ (show ((Place.finite u.maximalIdeal).localDegree : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr pos.ne')]
  have short : B.IsShort t Y := by
    rintro l (u | u) i
    · simpa only [Place.arch_infinite, Nat.cast_one, one_mul] using! arch u i l
    · have pos := (Place.finite u).localDegree_pos
      have aux := fin (FinitePlace.mk u) i l
      rw [FinitePlace.apply_eq_abs_pow, FinitePlace.maximalIdeal_mk] at aux
      have small : (Place.finite u).abs ((M (v (FinitePlace.mk u)) *ᵥ Y.col l) i) ≤
          exp (b (FinitePlace.mk u) i / (Place.finite u).localDegree) := by
        apply le_of_pow_le_pow_left₀ pos.ne' (by positivity)
        rw [← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr pos.ne')]
        exact aux
      simpa only [Place.arch_finite, Nat.cast_zero, zero_mul, add_zero] using! small
  have frames : Fintype.card φ * B.toApproximateRootBox.g.natDegree ≤ r := by
    simp [r, q, AdelicBox.toApproximateRootBox]
  have zero : 0 ≤ J := (abs_nonneg _).trans (tle j)
  have βle (c) : absLogHeight₁ (B.toApproximateRootBox.β c) ≤ 8 * J := by
    simpa [AdelicBox.toApproximateRootBox] using (show (0 : ℝ) ≤ 8 * J by positivity)
  rw [← absLogHeight_eq_logHeight_div_finrank]
  refine B.toApproximateRootBox.height_col_le_of_gap frames hY βle Yle
    short.toApproximateRootBox (hd := Nat.le_add_left _ _) eight tle ng sep ?_ (vol.trans_le Vle) ?_
  · convert large using 1
    rw [heightThreshold, Nat.cast_pow, Nat.cast_ofNat]
  · rwa [vol]
end
