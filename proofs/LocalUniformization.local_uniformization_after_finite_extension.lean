import FormalConjectures.Wikipedia.LocalUniformization
import Mathlib

/-!
# 有限扩张上的局部一致化

先把赋值延拓到代数闭包，选取代表剩余域的代数闭子域。
对相对超越次数归纳，构造含指定有限集的子代数，用至多相对超越次数个参数生成赋值中心。
对秩一赋值，值独立时用单项式参数和稠密子域，直接扩张时用曲线参数。
用 Taylor 展开把稠密逼近转化为生成中心的有限关系。
最后对合成赋值清除分母，并用素理想链的有限见证将正则性降回原底域。

赋值论、格引理和高度计算的部分引理改编自 tamnd/singularity-lean (a054824)。
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache License 2.0. 本文件调整了依赖、名称和 Lean 版本。
来源与致谢见 https://github.com/tamnd/singularity-lean/blob/a054824/NOTICE.md 。
-/

section
-- Singularity.Valuation.MonomialValuationConstruction
section
namespace Singularity
open MvPolynomial Finsupp Pointwise
variable {σ : Type*} {k : Type*} [CommRing k]
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
noncomputable def monomialWeight (γ : σ → Γ) (f : MvPolynomial σ k) : WithTop Γ :=
  f.support.inf fun a => ((weight γ a : Γ) : WithTop Γ)
theorem monomialWeight_zero (γ : σ → Γ) : monomialWeight γ (0 : MvPolynomial σ k) = ⊤ := by
  simp [monomialWeight]
theorem monomialWeight_le {γ : σ → Γ} {f : MvPolynomial σ k} {a : σ →₀ ℕ}
    (ha : f.coeff a ≠ 0) : monomialWeight γ f ≤ (weight γ a : WithTop Γ) :=
  Finset.inf_le (MvPolynomial.mem_support_iff.mpr ha)
theorem exists_monomialWeight_eq {γ : σ → Γ} {f : MvPolynomial σ k} (hf : f ≠ 0) :
    ∃ a, f.coeff a ≠ 0 ∧ monomialWeight γ f = (weight γ a : WithTop Γ) := by
  have hs : f.support.Nonempty := support_nonempty.mpr hf
  obtain ⟨a, ha, h⟩ := Finset.exists_mem_eq_inf f.support hs
    (fun a => ((weight γ a : Γ) : WithTop Γ))
  exact ⟨a, MvPolynomial.mem_support_iff.mp ha, h⟩
variable [IsOrderedAddMonoid Γ]
end Singularity
end

-- Singularity.Valuation.ValueCosets
section
namespace Singularity
section Sum
variable {R Γ₀ ι : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ₀]
theorem valuation_sum_eq_sup' (v : Valuation R Γ₀) {s : Finset ι} (hs : s.Nonempty)
    {f : ι → R} (hf : ∀ i ∈ s, ∀ j ∈ s, v (f i) = v (f j) → v (f i) ≠ 0 → i = j) :
    v (∑ i ∈ s, f i) = s.sup' hs fun i => v (f i) := by
  classical
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image s (fun i => v (f i)) hs
  have hsup : (s.sup' hs fun i => v (f i)) = v (f c) :=
    le_antisymm (Finset.sup'_le _ _ hmax) (Finset.le_sup' (fun i => v (f i)) hc)
  rw [hsup, ← Finset.add_sum_erase s f hc]
  rcases eq_or_ne (v (f c)) 0 with h0 | h0
  · refine le_antisymm ?_ (by rw [h0]; simp)
    exact v.map_add_le le_rfl (v.map_sum_le fun i hi => hmax i (Finset.mem_of_mem_erase hi))
  refine v.map_add_eq_of_lt_left (v.map_sum_lt h0 fun i hi => ?_)
  refine lt_of_le_of_ne (hmax i (Finset.mem_of_mem_erase hi)) fun h => ?_
  exact Finset.ne_of_mem_erase hi (hf i (Finset.mem_of_mem_erase hi) c hc h (h ▸ h0))
end Sum
end Singularity
end

-- Singularity.Valuation.GradedPBasis
section
open Finset
namespace Singularity
section Structures
variable {K L Γ₀ ι : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀]
structure GradedPBasis [Fintype ι] (v : Valuation K Γ₀) (p : ℕ) (x : ι → K) : Prop where
  ne_zero : ∀ i, x i ≠ 0
  exists_eq_one : ∃ i, x i = 1
  exists_sum_eq : ∀ c : K, ∃ b : ι → K, ∑ i, b i ^ p * x i = c
  valuation_mul_pow_ne : ∀ i j, i ≠ j → ∀ a b : K, a ≠ 0 → b ≠ 0 →
    v (x i) * v a ^ p ≠ v (x j) * v b ^ p
structure ImmediateOver (v : Valuation K Γ₀) (w : Valuation L Γ₀) : Prop where
  valuation_algebraMap : ∀ c : K, w (algebraMap K L c) = v c
  exists_valuation_eq : ∀ y : L, y ≠ 0 → ∃ c : K, w y = v c
  exists_valuation_sub_lt_one : ∀ y : L, w y = 1 → ∃ c : K, w (y - algebraMap K L c) < 1
theorem ImmediateOver.refl (v : Valuation K Γ₀) : ImmediateOver v v where
  valuation_algebraMap _ := by rw [Algebra.algebraMap_self, RingHom.id_apply]
  exists_valuation_eq y _ := ⟨y, rfl⟩
  exists_valuation_sub_lt_one y _ := ⟨y, by
    rw [Algebra.algebraMap_self, RingHom.id_apply, sub_self, map_zero]
    exact zero_lt_one⟩
theorem ImmediateOver.exists_ne_zero {v : Valuation K Γ₀} {w : Valuation L Γ₀}
    (hL : ImmediateOver v w) {y : L} (hy : y ≠ 0) : ∃ c : K, c ≠ 0 ∧ w y = v c := by
  obtain ⟨c, hc⟩ := hL.exists_valuation_eq y hy
  refine ⟨c, fun h => ?_, hc⟩
  rw [h, map_zero, Valuation.zero_iff] at hc
  exact hy hc
end Structures
section Graded
variable {K L Γ₀ ι : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀] [Fintype ι] {v : Valuation K Γ₀} {w : Valuation L Γ₀}
  {p : ℕ} {x : ι → K}
theorem GradedPBasis.univ_nonempty (hB : GradedPBasis v p x) : (univ : Finset ι).Nonempty :=
  let ⟨i, _⟩ := hB.exists_eq_one
  ⟨i, mem_univ i⟩
variable [Fact p.Prime]
theorem GradedPBasis.valuation_sum_eq_sup' (hB : GradedPBasis v p x) (hL : ImmediateOver v w)
    (d : ι → L) :
    w (∑ i, d i ^ p * algebraMap K L (x i)) =
      univ.sup' hB.univ_nonempty fun i => w (d i ^ p * algebraMap K L (x i)) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine _root_.Singularity.valuation_sum_eq_sup' w hB.univ_nonempty fun i _ j _ h h0 => ?_
  by_contra hij
  have hdi : d i ≠ 0 := by
    rintro hd
    simp [hd, zero_pow hp] at h0
  have hdj : d j ≠ 0 := by
    rintro hd
    rw [h] at h0
    simp [hd, zero_pow hp] at h0
  obtain ⟨a, ha0, ha⟩ := hL.exists_ne_zero hdi
  obtain ⟨b, hb0, hb⟩ := hL.exists_ne_zero hdj
  apply hB.valuation_mul_pow_ne i j hij a b ha0 hb0
  simp only [map_mul, map_pow, hL.valuation_algebraMap, ha, hb] at h
  rw [mul_comm, h, mul_comm]
theorem GradedPBasis.valuation_le_valuation_sum (hB : GradedPBasis v p x)
    (hL : ImmediateOver v w) (d : ι → L) (j : ι) :
    w (d j ^ p * algebraMap K L (x j)) ≤ w (∑ i, d i ^ p * algebraMap K L (x i)) := by
  rw [hB.valuation_sum_eq_sup' hL d]
  exact le_sup' (fun i => w (d i ^ p * algebraMap K L (x i))) (mem_univ j)
theorem GradedPBasis.exists_valuation_sub_pow_le [CharP L p] (hB : GradedPBasis v p x)
    (hL : ImmediateOver v w) (y : L) (c : K) :
    ∃ a : K, w (y - algebraMap K L a) ^ p ≤ w (y ^ p - algebraMap K L c) := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨i₀, hi₀⟩ := hB.exists_eq_one
  obtain ⟨b, hb⟩ := hB.exists_sum_eq c
  refine ⟨b i₀, ?_⟩
  let d : ι → L := fun i => (Pi.single i₀ y : ι → L) i - algebraMap K L (b i)
  have hd : ∀ i, d i ^ p * algebraMap K L (x i) =
      (Pi.single i₀ (y ^ p) : ι → L) i - algebraMap K L (b i ^ p * x i) := by
    intro i
    change ((Pi.single i₀ y : ι → L) i - algebraMap K L (b i)) ^ p * algebraMap K L (x i) = _
    rw [sub_pow_char, map_mul, map_pow, sub_mul]
    congr 1
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [Pi.single_eq_same, Pi.single_eq_same, hi₀, map_one, mul_one]
    · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, zero_pow hp, zero_mul]
  have hsum : ∑ i, d i ^ p * algebraMap K L (x i) = y ^ p - algebraMap K L c := by
    rw [sum_congr rfl fun i _ => hd i, sum_sub_distrib, ← map_sum, hb, sum_pi_single']
    simp only [mem_univ, ↓reduceIte]
  have hle := hB.valuation_le_valuation_sum hL d i₀
  rw [hsum] at hle
  refine le_trans (le_of_eq ?_) hle
  change w (y - algebraMap K L (b i₀)) ^ p =
    w (((Pi.single i₀ y : ι → L) i₀ - algebraMap K L (b i₀)) ^ p * algebraMap K L (x i₀))
  rw [Pi.single_eq_same, hi₀, map_one, mul_one, map_pow]
end Graded
end Singularity
end

-- Singularity.Valuation.T1TieAdditive
section
open Polynomial
namespace Singularity
section Hensel
theorem exists_pow_sub_self_eq_of_mem_maximalIdeal {R : Type*} [CommRing R]
    [HenselianLocalRing R] {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0) {E : R}
    (hE : E ∈ IsLocalRing.maximalIdeal R) : ∃ y : R, y ^ p - y = E := by
  have hmon : (X ^ p - (X + C E) : R[X]).Monic := by
    refine monic_X_pow_sub ?_
    refine (degree_add_le _ _).trans_lt ?_
    refine max_lt (degree_X_le.trans_lt ?_) (degree_C_le.trans_lt ?_)
    · exact_mod_cast hp.one_lt
    · exact_mod_cast hp.pos
  have h1 : (X ^ p - (X + C E) : R[X]).eval 0 ∈ IsLocalRing.maximalIdeal R := by
    rw [eval_sub, eval_pow, eval_X, eval_add, eval_X, eval_C, zero_pow hp.ne_zero, zero_add,
      zero_sub]
    exact (Ideal.neg_mem_iff _).2 hE
  have h2 : IsUnit ((derivative (X ^ p - (X + C E) : R[X])).eval 0) := by
    rw [derivative_sub, derivative_X_pow, derivative_add, derivative_X, derivative_C, add_zero,
      hp0, C_0, zero_mul, zero_sub, eval_neg, eval_one]
    exact isUnit_one.neg
  obtain ⟨a, ha, -⟩ := HenselianLocalRing.is_henselian _ hmon 0 h1 h2
  refine ⟨a, ?_⟩
  rw [IsRoot, eval_sub, eval_pow, eval_X, eval_add, eval_X, eval_C] at ha
  rw [← sub_eq_zero, ← ha]
  ring
theorem exists_pow_sub_self_eq_of_valuation_lt_one {N Γ₀ : Type*} [Field N]
    [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation N Γ₀)
    [HenselianLocalRing w.valuationSubring] {p : ℕ} [Fact p.Prime] [CharP N p] {E : N}
    (hE : w E < 1) : ∃ y : N, y ^ p - y = E := by
  set A := w.valuationSubring
  have hEq := Valuation.isEquiv_valuation_valuationSubring w
  have hlt : A.valuation E < 1 := by
    have h := (hEq 1 E).not
    rw [map_one, map_one, not_le, not_le] at h
    exact h.1 hE
  have hmem : E ∈ A := (A.valuation_le_one_iff E).1 hlt.le
  have hmax : (⟨E, hmem⟩ : A) ∈ IsLocalRing.maximalIdeal A :=
    (ValuationSubring.valuation_lt_one_iff A _).2 hlt
  have hp0 : (p : A) = 0 := by
    apply Subtype.ext
    simp
  obtain ⟨y, hy⟩ :=
    exists_pow_sub_self_eq_of_mem_maximalIdeal (Fact.out : p.Prime) hp0 hmax
  refine ⟨y, ?_⟩
  have h := congrArg (fun a : A => (a : N)) hy
  simpa using h
end Hensel
end Singularity
end

-- Singularity.Valuation.T1TieObstruction
section
open Finset Polynomial
namespace Singularity
section Hahn
variable {k K L Γ Γ₀ : Type*} [Field k] [Field K] [Field L] [Algebra K L] [AddCommGroup Γ]
  [LinearOrderedCommGroupWithZero Γ₀]
structure HahnRepresentative (v : Valuation K Γ₀) (w : Valuation L Γ₀) (φ : k →+* K)
    (x : AddChar Γ K) (p : ℕ) (D : Subalgebra K L) where
  coeff : L → Γ → k
  coeff_one_zero : coeff 1 0 = 1
  coeff_one_of_ne : ∀ η : Γ, η ≠ 0 → coeff 1 η = 0
  coeff_add : ∀ y ∈ D, ∀ z ∈ D, ∀ η : Γ, coeff (y + z) η = coeff y η + coeff z η
  coeff_monomial_mul : ∀ (a : k) (γ : Γ), ∀ y ∈ D, ∀ η : Γ,
    coeff (algebraMap K L (φ a * x γ) * y) η = a * coeff y (η - γ)
  coeff_pow : ∀ y ∈ D, ∀ η : Γ, coeff (y ^ p) η ≠ 0 → ∃ γ : Γ, p • γ = η
  valuation_le : ∀ y ∈ D, ∀ η : Γ, coeff y η ≠ 0 → v (x η) ≤ w y
  exists_valuation_eq : ∀ y ∈ D, y ≠ 0 → ∃ η : Γ, coeff y η ≠ 0 ∧ w y = v (x η)
  finite_coeff : ∀ (b : K) (r : Γ₀), 0 < r →
    {η : Γ | coeff (algebraMap K L b) η ≠ 0 ∧ r ≤ v (x η)}.Finite
theorem addChar_ne_zero (x : AddChar Γ K) (γ : Γ) : x γ ≠ 0 :=
  left_ne_zero_of_mul_eq_one (by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one] : x γ * x (-γ) = 1)
namespace HahnRepresentative
variable {v : Valuation K Γ₀} {w : Valuation L Γ₀} {φ : k →+* K} {x : AddChar Γ K} {p : ℕ}
  {D : Subalgebra K L} (H : HahnRepresentative v w φ x p D)
theorem coeff_zero (η : Γ) : H.coeff 0 η = 0 := by
  simpa using H.coeff_monomial_mul 0 0 1 D.one_mem η
theorem coeff_neg {y : L} (hy : y ∈ D) (η : Γ) : H.coeff (-y) η = -H.coeff y η := by
  simpa using H.coeff_monomial_mul (-1) 0 y hy η
theorem coeff_sub {y z : L} (hy : y ∈ D) (hz : z ∈ D) (η : Γ) :
    H.coeff (y - z) η = H.coeff y η - H.coeff z η := by
  rw [sub_eq_add_neg, H.coeff_add y hy (-z) (neg_mem hz), H.coeff_neg hz, ← sub_eq_add_neg]
theorem coeff_monomial [DecidableEq Γ] (a : k) (γ η : Γ) :
    H.coeff (algebraMap K L (φ a * x γ)) η = if η = γ then a else 0 := by
  have h := H.coeff_monomial_mul a γ 1 D.one_mem η
  rw [mul_one] at h
  rw [h]
  split_ifs with hη
  · rw [hη, sub_self, H.coeff_one_zero, mul_one]
  · rw [H.coeff_one_of_ne _ (sub_ne_zero.2 hη), mul_zero]
end HahnRepresentative
end Hahn
end Singularity
end

-- Singularity.Valuation.T1HahnRepresentative
section
open Finset Polynomial
open scoped Pointwise
namespace Singularity
section Frobenius
variable {Γ' k : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [Field k]
theorem hahn_support_pow_subset (f : HahnSeries Γ' k) (n : ℕ) :
    (f ^ n).support ⊆ n • f.support := by
  induction n with
  | zero =>
    intro g hg
    rw [pow_zero] at hg
    by_contra h
    apply hg
    have hg0 : g ≠ 0 := fun h0 => h (by rw [h0]; exact Set.zero_mem_zero)
    simp [HahnSeries.coeff_one, hg0]
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact HahnSeries.support_mul_subset.trans (Set.add_subset_add ih le_rfl)
omit [IsOrderedAddMonoid Γ'] in
theorem hahn_coeff_order_ne_zero {f : HahnSeries Γ' k} (hf : f ≠ 0) : f.coeff f.order ≠ 0 := by
  rw [← HahnSeries.leadingCoeff_eq]
  exact HahnSeries.leadingCoeff_ne_zero.2 hf
end Frobenius
section Value
variable {K Γ Γ' Γ₀ k : Type*} [Field K] [AddCommGroup Γ] [AddCommGroup Γ'] [LinearOrder Γ']
  [IsOrderedAddMonoid Γ'] [LinearOrderedCommGroupWithZero Γ₀] [Field k]
def IsValueOrder (v : Valuation K Γ₀) (x : AddChar Γ K) (ε : Γ ≃+ Γ') : Prop :=
  ∀ η η' : Γ, ε η ≤ ε η' ↔ v (x η') ≤ v (x η)
open scoped Classical in
noncomputable def hahnValue (v : Valuation K Γ₀) (x : AddChar Γ K) (ε : Γ ≃+ Γ')
    (f : HahnSeries Γ' k) : Γ₀ :=
  if f = 0 then 0 else v (x (ε.symm f.order))
variable {v : Valuation K Γ₀} {x : AddChar Γ K} {ε : Γ ≃+ Γ'}
omit [IsOrderedAddMonoid Γ'] in
@[simp]
theorem hahnValue_zero : hahnValue v x ε (0 : HahnSeries Γ' k) = 0 := by
  simp [hahnValue]
omit [IsOrderedAddMonoid Γ'] in
theorem hahnValue_of_ne {f : HahnSeries Γ' k} (hf : f ≠ 0) :
    hahnValue v x ε f = v (x (ε.symm f.order)) := by
  simp [hahnValue, hf]
omit [IsOrderedAddMonoid Γ'] in
theorem IsValueOrder.antitone (hε : IsValueOrder v x ε) {g g' : Γ'} (h : g ≤ g') :
    v (x (ε.symm g')) ≤ v (x (ε.symm g)) :=
  (hε _ _).1 (by simpa using h)
end Value
section LocallyFinite
variable {Γ' k : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [Field k]
def SetLocallyFinite (s : Set Γ') : Prop :=
  ∀ C : Γ', (s ∩ Set.Iic C).Finite
omit [AddCommGroup Γ'] [IsOrderedAddMonoid Γ'] in
theorem SetLocallyFinite.mono {s t : Set Γ'} (ht : SetLocallyFinite t) (h : s ⊆ t) :
    SetLocallyFinite s :=
  fun C => (ht C).subset (Set.inter_subset_inter_left _ h)
omit [AddCommGroup Γ'] [IsOrderedAddMonoid Γ'] in
theorem SetLocallyFinite.union {s t : Set Γ'} (hs : SetLocallyFinite s)
    (ht : SetLocallyFinite t) : SetLocallyFinite (s ∪ t) := fun C => by
  rw [Set.union_inter_distrib_right]
  exact (hs C).union (ht C)
omit [AddCommGroup Γ'] [IsOrderedAddMonoid Γ'] in
theorem setLocallyFinite_of_finite {s : Set Γ'} (hs : s.Finite) : SetLocallyFinite s :=
  fun _ => hs.subset Set.inter_subset_left
theorem SetLocallyFinite.add {s t : Set Γ'} (hs : SetLocallyFinite s) (ht : SetLocallyFinite t)
    {a b : Γ'} (ha : ∀ y ∈ s, a ≤ y) (hb : ∀ z ∈ t, b ≤ z) : SetLocallyFinite (s + t) := by
  intro C
  refine (Set.Finite.image2 (· + ·) (hs (C - b)) (ht (C - a))).subset ?_
  rintro _ ⟨⟨y, hy, z, hz, rfl⟩, hC⟩
  rw [Set.mem_Iic] at hC
  refine ⟨y, ⟨hy, ?_⟩, z, ⟨hz, ?_⟩, rfl⟩
  · rw [Set.mem_Iic, le_sub_iff_add_le]
    exact (add_le_add le_rfl (hb z hz)).trans hC
  · rw [Set.mem_Iic, le_sub_iff_add_le, add_comm]
    exact (add_le_add (ha y hy) le_rfl).trans hC
theorem SetLocallyFinite.iUnion_nsmul [Archimedean Γ'] {s : Set Γ'} (hs : SetLocallyFinite s)
    (hpos : ∀ a ∈ s, 0 < a) : SetLocallyFinite (⋃ n : ℕ, n • s) := by
  intro C
  have hnn : ∀ n : ℕ, ∀ y ∈ n • s, 0 ≤ y := by
    intro n
    induction n with
    | zero =>
      intro y hy
      rw [zero_nsmul, Set.mem_zero] at hy
      exact hy.ge
    | succ n ih =>
      rintro _ hy
      rw [succ_nsmul] at hy
      obtain ⟨y, hy, z, hz, rfl⟩ := hy
      exact add_nonneg (ih y hy) (hpos z hz).le
  have hsub : ∀ n : ℕ, n • s ∩ Set.Iic C ⊆ n • (s ∩ Set.Iic C) := by
    intro n
    induction n with
    | zero =>
      intro y hy
      rw [zero_nsmul] at hy ⊢
      exact hy.1
    | succ n ih =>
      rintro _ ⟨hy, hC⟩
      rw [succ_nsmul] at hy ⊢
      obtain ⟨y, hy, z, hz, rfl⟩ := hy
      rw [Set.mem_Iic] at hC
      exact ⟨y, ih ⟨hy, (le_add_of_nonneg_right (hpos z hz).le).trans hC⟩, z,
        ⟨hz, (le_add_of_nonneg_left (hnn n y hy)).trans hC⟩, rfl⟩
  have hfin : ∀ n : ℕ, (n • (s ∩ Set.Iic C)).Finite := by
    intro n
    induction n with
    | zero =>
      rw [zero_nsmul]
      exact Set.finite_zero
    | succ n ih =>
      rw [succ_nsmul]
      exact ih.add (hs C)
  rcases (s ∩ Set.Iic C).eq_empty_or_nonempty with he | hne
  · refine (hfin 0).subset ?_
    rintro y ⟨hy, hC⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
    have h1 := hsub n ⟨hn, hC⟩
    cases n with
    | zero => exact h1
    | succ n =>
      rw [he, succ_nsmul, Set.add_empty] at h1
      exact h1.elim
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image _ id (hs C) hne
  have hm0 : 0 < m := hpos m hm.1
  have hlow : ∀ n : ℕ, ∀ y ∈ n • (s ∩ Set.Iic C), n • m ≤ y := by
    intro n
    induction n with
    | zero =>
      intro y hy
      rw [zero_nsmul, Set.mem_zero] at hy
      rw [hy, zero_nsmul]
    | succ n ih =>
      rintro _ hy
      rw [succ_nsmul] at hy
      obtain ⟨y, hy, z, hz, rfl⟩ := hy
      rw [succ_nsmul]
      exact add_le_add (ih y hy) (hmin z hz)
  obtain ⟨N, hN⟩ := Archimedean.arch C hm0
  refine ((Set.finite_le_nat N).biUnion fun n _ => hfin n).subset ?_
  rintro y ⟨hy, hC⟩
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
  have h1 := hsub n ⟨hn, hC⟩
  refine Set.mem_iUnion₂.2 ⟨n, ?_, h1⟩
  by_contra hnN
  have hNn : N + 1 ≤ n := Nat.lt_iff_add_one_le.1 (not_le.1 hnN)
  have h2 : C < (N + 1) • m := by
    rw [succ_nsmul]
    exact lt_of_le_of_lt hN (lt_add_of_pos_right _ hm0)
  exact absurd (h2.trans_le ((nsmul_le_nsmul_left hm0.le hNn).trans (hlow n y h1)))
    (not_lt.2 hC)
def HahnLocallyFinite (f : HahnSeries Γ' k) : Prop :=
  SetLocallyFinite f.support
omit [AddCommGroup Γ'] [IsOrderedAddMonoid Γ'] in
theorem hahnLocallyFinite_of_finite {f : HahnSeries Γ' k} (hf : f.support.Finite) :
    HahnLocallyFinite f :=
  setLocallyFinite_of_finite hf
omit [AddCommGroup Γ'] [IsOrderedAddMonoid Γ'] in
theorem hahnLocallyFinite_single (a : Γ') (r : k) : HahnLocallyFinite (HahnSeries.single a r) :=
  hahnLocallyFinite_of_finite ((Set.finite_singleton a).subset HahnSeries.support_single_subset)
omit [AddCommGroup Γ'] [IsOrderedAddMonoid Γ'] in
theorem HahnLocallyFinite.add {f g : HahnSeries Γ' k} (hf : HahnLocallyFinite f)
    (hg : HahnLocallyFinite g) : HahnLocallyFinite (f + g) :=
  (SetLocallyFinite.union hf hg).mono (HahnSeries.support_add_subset f g)
omit [AddCommGroup Γ'] [IsOrderedAddMonoid Γ'] in
theorem HahnLocallyFinite.neg {f : HahnSeries Γ' k} (hf : HahnLocallyFinite f) :
    HahnLocallyFinite (-f) := by
  unfold HahnLocallyFinite
  rw [HahnSeries.support_neg]
  exact hf
omit [AddCommGroup Γ'] [IsOrderedAddMonoid Γ'] in
theorem HahnLocallyFinite.sub {f g : HahnSeries Γ' k} (hf : HahnLocallyFinite f)
    (hg : HahnLocallyFinite g) : HahnLocallyFinite (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg
theorem HahnLocallyFinite.mul {f g : HahnSeries Γ' k} (hf : HahnLocallyFinite f)
    (hg : HahnLocallyFinite g) : HahnLocallyFinite (f * g) :=
  (SetLocallyFinite.add hf hg (a := f.order) (b := g.order)
    (fun _ hy => HahnSeries.order_le_of_coeff_ne_zero hy)
    (fun _ hz => HahnSeries.order_le_of_coeff_ne_zero hz)).mono HahnSeries.support_mul_subset
theorem HahnLocallyFinite.inv [Archimedean Γ'] {f : HahnSeries Γ' k} (hf : HahnLocallyFinite f) :
    HahnLocallyFinite f⁻¹ := by
  rcases eq_or_ne f 0 with rfl | hf0
  · rw [inv_zero]
    exact hahnLocallyFinite_of_finite (by simp)
  have hlc : f.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.2 hf0
  obtain ⟨s, hs⟩ : ∃ s : HahnSeries Γ' k, s = HahnSeries.single (-f.order) f.leadingCoeff⁻¹ :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : HahnSeries Γ' k, q = 1 - s * f := ⟨_, rfl⟩
  have hsf : ∀ g, (s * f).coeff g = f.leadingCoeff⁻¹ * f.coeff (g + f.order) := fun g => by
    have := HahnSeries.coeff_single_mul_add (r := f.leadingCoeff⁻¹) (x := f) (a := g + f.order)
      (b := -f.order)
    rwa [add_neg_cancel_right, ← hs] at this
  have hqpos : ∀ g ∈ q.support, 0 < g := by
    intro g hg
    have hg' : q.coeff g ≠ 0 := hg
    by_contra hle
    rw [not_lt] at hle
    rcases hle.lt_or_eq with hlt | rfl
    · apply hg'
      rw [hq, HahnSeries.coeff_sub, HahnSeries.coeff_one, hsf,
        HahnSeries.coeff_eq_zero_of_lt_order (by simpa using hlt)]
      simp [hlt.ne]
    · apply hg'
      rw [hq, HahnSeries.coeff_sub, HahnSeries.coeff_one, hsf, zero_add,
        ← HahnSeries.leadingCoeff_eq, inv_mul_cancel₀ hlc]
      simp
  have hqtop : 0 < q.orderTop := by
    rcases eq_or_ne q 0 with h | h
    · rw [h, HahnSeries.orderTop_zero]
      exact WithTop.coe_lt_top 0
    · rw [← HahnSeries.order_eq_orderTop_of_ne_zero h, ← WithTop.coe_zero, WithTop.coe_lt_coe]
      exact hqpos _ (hahn_coeff_order_ne_zero h)
  have hinv : f⁻¹ = s * (HahnSeries.SummableFamily.powers q).hsum := by
    apply inv_eq_of_mul_eq_one_right
    have h1 := HahnSeries.SummableFamily.one_sub_self_mul_hsum_powers hqtop
    rw [hq, sub_sub_cancel] at h1
    rw [← mul_assoc, mul_comm f s, hq]
    exact h1
  have hsl : HahnLocallyFinite s := by
    rw [hs]
    exact hahnLocallyFinite_single _ _
  have hql : HahnLocallyFinite q := by
    rw [hq, ← HahnSeries.single_zero_one]
    exact (hahnLocallyFinite_single _ _).sub (hsl.mul hf)
  rw [hinv]
  refine hsl.mul ((SetLocallyFinite.iUnion_nsmul hql hqpos).mono ?_)
  refine HahnSeries.SummableFamily.support_hsum_subset.trans fun g hg => ?_
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hg
  rw [HahnSeries.SummableFamily.powers_of_orderTop_pos hqtop] at hn
  exact Set.mem_iUnion.2 ⟨n, hahn_support_pow_subset q n hn⟩
end LocallyFinite
section Rational
variable {σ k Γ' : Type*} [Field k] [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ']
theorem prod_hahnSingle_one (s : Finset σ) (g : σ → Γ') :
    ∏ i ∈ s, HahnSeries.single (g i) (1 : k) = HahnSeries.single (∑ i ∈ s, g i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, ih, HahnSeries.single_mul_single, mul_one]
noncomputable def monomialHahn (e : σ → Γ') : MvPolynomial σ k →+* HahnSeries Γ' k :=
  MvPolynomial.eval₂Hom HahnSeries.C fun i => HahnSeries.single (e i) 1
theorem monomialHahn_monomial (e : σ → Γ') (d : σ →₀ ℕ) (c : k) :
    monomialHahn e (MvPolynomial.monomial d c) = HahnSeries.single (Finsupp.weight e d) c := by
  rw [monomialHahn, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, Finsupp.prod]
  simp_rw [HahnSeries.single_pow, one_pow]
  rw [prod_hahnSingle_one, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one,
    Finsupp.weight_apply, Finsupp.sum]
theorem monomialHahn_eq_sum (e : σ → Γ') (f : MvPolynomial σ k) :
    monomialHahn e f =
      ∑ d ∈ f.support, HahnSeries.single (Finsupp.weight e d) (f.coeff d) := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  simp_rw [monomialHahn_monomial]
theorem support_monomialHahn_subset (e : σ → Γ') (f : MvPolynomial σ k) :
    (monomialHahn e f).support ⊆ Finsupp.weight e '' (f.support : Set (σ →₀ ℕ)) := by
  intro g hg
  have hg' : (monomialHahn e f).coeff g ≠ 0 := hg
  rw [monomialHahn_eq_sum, HahnSeries.coeff_sum] at hg'
  obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg'
  refine ⟨d, hd, ?_⟩
  by_contra h
  exact hne (HahnSeries.coeff_single_of_ne (Ne.symm h))
theorem coeff_monomialHahn (e : σ → Γ') (he : Function.Injective (Finsupp.weight (R := ℕ) e))
    (f : MvPolynomial σ k) (d : σ →₀ ℕ) :
    (monomialHahn e f).coeff (Finsupp.weight e d) = f.coeff d := by
  classical
  rw [monomialHahn_eq_sum, HahnSeries.coeff_sum]
  simp_rw [HahnSeries.coeff_single, he.eq_iff]
  rw [Finset.sum_eq_single d (fun b _ hb => by simp [Ne.symm hb]) (fun h => by
    rw [MvPolynomial.mem_support_iff, not_not] at h
    simp [h])]
  simp
theorem monomialHahn_injective (e : σ → Γ') (he : Function.Injective (Finsupp.weight (R := ℕ) e)) :
    Function.Injective (monomialHahn (k := k) e) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  ext d
  rw [← coeff_monomialHahn e he, hf, HahnSeries.coeff_zero]
  rfl
theorem hahnLocallyFinite_monomialHahn (e : σ → Γ') (f : MvPolynomial σ k) :
    HahnLocallyFinite (monomialHahn e f) :=
  hahnLocallyFinite_of_finite ((f.support.finite_toSet.image _).subset
    (support_monomialHahn_subset e f))
theorem addVal_monomialHahn (e : σ → Γ') (he : Function.Injective (Finsupp.weight (R := ℕ) e))
    (f : MvPolynomial σ k) :
    HahnSeries.addVal Γ' k (monomialHahn e f) = monomialWeight e f := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [map_zero, AddValuation.map_zero, monomialWeight_zero]
  have hf' : monomialHahn e f ≠ 0 := (map_ne_zero_iff _ (monomialHahn_injective e he)).2 hf
  rw [HahnSeries.addVal_apply_of_ne hf']
  obtain ⟨d₀, hd₀, hw⟩ := exists_monomialWeight_eq (γ := e) hf
  rw [hw, WithTop.coe_eq_coe]
  apply le_antisymm
  · exact HahnSeries.order_le_of_coeff_ne_zero (by rwa [coeff_monomialHahn e he])
  · obtain ⟨d, hd, hdo⟩ := support_monomialHahn_subset e f (hahn_coeff_order_ne_zero hf')
    rw [← hdo]
    have := monomialWeight_le (γ := e) (MvPolynomial.mem_support_iff.1 hd)
    rw [hw] at this
    exact WithTop.coe_le_coe.1 this
noncomputable def rationalHahn (e : σ → Γ') (he : Function.Injective (Finsupp.weight (R := ℕ) e)) :
    FractionRing (MvPolynomial σ k) →+* HahnSeries Γ' k :=
  IsFractionRing.lift (monomialHahn_injective e he)
theorem rationalHahn_algebraMap (e : σ → Γ') (he : Function.Injective (Finsupp.weight (R := ℕ) e))
    (f : MvPolynomial σ k) :
    rationalHahn e he (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) f) = monomialHahn e f :=
  IsFractionRing.lift_algebraMap _ _
theorem rationalHahn_X (e : σ → Γ') (he : Function.Injective (Finsupp.weight (R := ℕ) e)) (i : σ) :
    rationalHahn e he (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (MvPolynomial.X i)) =
      HahnSeries.single (e i) 1 := by
  rw [rationalHahn_algebraMap, monomialHahn, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
theorem rationalHahn_C (e : σ → Γ') (he : Function.Injective (Finsupp.weight (R := ℕ) e)) (c : k) :
    rationalHahn e he (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (MvPolynomial.C c)) =
      HahnSeries.C c := by
  rw [rationalHahn_algebraMap, monomialHahn, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
theorem rationalHahn_mk' (e : σ → Γ') (he : Function.Injective (Finsupp.weight (R := ℕ) e))
    (f : MvPolynomial σ k) (g : nonZeroDivisors (MvPolynomial σ k)) :
    rationalHahn e he (IsLocalization.mk' (FractionRing (MvPolynomial σ k)) f g) =
      monomialHahn e f / monomialHahn e g :=
  IsFractionRing.lift_mk' _ _ _
theorem hahnLocallyFinite_rationalHahn [Archimedean Γ'] (e : σ → Γ')
    (he : Function.Injective (Finsupp.weight (R := ℕ) e)) (y : FractionRing (MvPolynomial σ k)) :
    HahnLocallyFinite (rationalHahn e he y) := by
  obtain ⟨⟨f, g⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial σ k)) y
  rw [rationalHahn_mk', div_eq_mul_inv]
  exact (hahnLocallyFinite_monomialHahn e f).mul (hahnLocallyFinite_monomialHahn e _).inv
end Rational
end Singularity
end

-- Singularity.Valuation.KaplanskyAlgebraic
section
open Finset Polynomial
open scoped IntermediateField
namespace Singularity
section Definition
variable {K Ω Γ₁ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₁]
def IsImmediateIn (u : Valuation Ω Γ₁) (E : IntermediateField K Ω) : Prop :=
  (∀ y ∈ E, y ≠ 0 → ∃ c : K, u y = u (algebraMap K Ω c)) ∧
    ∀ y ∈ E, u y = 1 → ∃ c : K, u (y - algebraMap K Ω c) < 1
variable (K) in
def IsAlgebraicallyMaximalIn (u : Valuation Ω Γ₁) : Prop :=
  ∀ E : IntermediateField K Ω, Algebra.IsAlgebraic K E → IsImmediateIn u E → E = ⊥
end Definition
end Singularity
end

-- Singularity.Valuation.HenselianUnitRoots
section
open Polynomial IsLocalRing
namespace Singularity
section LocalRing
variable {R : Type*} [CommRing R] [IsLocalRing R]
theorem ne_zero_of_isUnit_natCast {d : ℕ} (hd : IsUnit (d : R)) : d ≠ 0 := by
  rintro rfl
  rw [Nat.cast_zero] at hd
  exact not_isUnit_zero hd
omit [IsLocalRing R] in
theorem isUnit_derivative_X_pow_sub_C_eval {d : ℕ} (hd : IsUnit (d : R)) (a : R) {c : R}
    (hc : IsUnit c) : IsUnit ((X ^ d - C a).derivative.eval c) := by
  rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C, eval_pow,
    eval_X]
  exact hd.mul (hc.pow _)
end LocalRing
section Henselian
variable {R : Type*} [CommRing R] [HenselianLocalRing R]
theorem exists_pow_eq_of_pow_sub_mem {d : ℕ} (hd : IsUnit (d : R)) {a c : R} (hc : IsUnit c)
    (h : c ^ d - a ∈ maximalIdeal R) : ∃ b : R, b ^ d = a ∧ b - c ∈ maximalIdeal R := by
  obtain ⟨b, hb, hbc⟩ := HenselianLocalRing.is_henselian (X ^ d - C a)
    (monic_X_pow_sub_C a (ne_zero_of_isUnit_natCast hd)) c
    (by rw [eval_sub, eval_pow, eval_X, eval_C]; exact h)
    (isUnit_derivative_X_pow_sub_C_eval hd a hc)
  refine ⟨b, ?_, hbc⟩
  have hb' := hb.eq_zero
  rwa [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hb'
theorem exists_pow_eq_of_sub_one_mem {d : ℕ} (hd : IsUnit (d : R)) {a : R}
    (ha : a - 1 ∈ maximalIdeal R) : ∃ b : R, b ^ d = a ∧ b - 1 ∈ maximalIdeal R :=
  exists_pow_eq_of_pow_sub_mem hd isUnit_one (by
    rw [one_pow, ← neg_sub]
    exact neg_mem ha)
end Henselian
end Singularity
end

-- Singularity.Statements.FunctionField
section
open IsLocalRing
universe u
namespace Singularity
section Model
variable (k K : Type*) [Field k] [Field K] [Algebra k K]
def IsFunctionField : Prop :=
  (⊤ : IntermediateField k K).FG
variable {k K}
end Model
end Singularity
end

-- Singularity.Valuation.LocalUniformizationMonomial
section
open MvPolynomial IsLocalRing Matrix
open scoped NNReal
namespace Singularity
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
def laurentMonomial (x : ι → K) (a : ι → ℤ) : K :=
  ∏ i, x i ^ a i
section LaurentMonomial
variable {x : ι → K}
theorem laurentMonomial_eq_units (hx : ∀ i, x i ≠ 0) (a : ι → ℤ) :
    laurentMonomial x a = ((∏ i, Units.mk0 (x i) (hx i) ^ a i : Kˣ) : K) := by
  simp [laurentMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val]
theorem laurentMonomial_ne_zero (hx : ∀ i, x i ≠ 0) (a : ι → ℤ) : laurentMonomial x a ≠ 0 := by
  rw [laurentMonomial_eq_units hx]
  exact Units.ne_zero _
theorem laurentMonomial_zero (x : ι → K) : laurentMonomial x 0 = 1 := by
  simp [laurentMonomial]
theorem laurentMonomial_add (hx : ∀ i, x i ≠ 0) (a b : ι → ℤ) :
    laurentMonomial x (a + b) = laurentMonomial x a * laurentMonomial x b := by
  simp only [laurentMonomial_eq_units hx, ← Units.val_mul, Pi.add_apply, _root_.zpow_add,
    Finset.prod_mul_distrib]
theorem laurentMonomial_sub (hx : ∀ i, x i ≠ 0) (a b : ι → ℤ) :
    laurentMonomial x (a - b) = laurentMonomial x a / laurentMonomial x b := by
  rw [eq_div_iff (laurentMonomial_ne_zero hx b), ← laurentMonomial_add hx, sub_add_cancel]
theorem laurentMonomial_natCast (x : ι → K) (β : ι →₀ ℕ) :
    laurentMonomial x (fun i => (β i : ℤ)) = ∏ i, x i ^ β i := by
  simp [laurentMonomial, zpow_natCast]
end LaurentMonomial
variable {k : Type*} [Field k] [Algebra k K]
variable (k) in
structure IsMonomialValuation (V : ValuationSubring K) (x : ι → K) : Prop where
  ne_zero : ∀ i, x i ≠ 0
  adjoin_eq_top : IntermediateField.adjoin k (Set.range x) = ⊤
  independent : ∀ a : ι → ℤ, V.valuation (laurentMonomial x a) = 1 → a = 0
namespace MonomialValuation
variable {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
theorem valuation_algebraMap_le_one (c : k) : V.valuation (algebraMap k K c) ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply k V K]
  exact V.valuation_le_one _
theorem valuation_algebraMap_eq_one {c : k} (hc : c ≠ 0) : V.valuation (algebraMap k K c) = 1 := by
  rw [IsScalarTower.algebraMap_apply k V K]
  exact (V.valuation_eq_one_iff _).mp ((IsUnit.mk0 c hc).map (algebraMap k V))
theorem exists_leadingTerm {y : ι → K} (hy : ∀ i, y i ≠ 0)
    (hind : ∀ a : ι → ℤ, V.valuation (laurentMonomial y a) = 1 → a = 0)
    {f : MvPolynomial ι k} (hf : f ≠ 0) :
    ∃ (c : k) (α : ι → ℤ) (D : Finset (ι → ℤ)) (F : K), c ≠ 0 ∧
      aeval y f = algebraMap k K c * laurentMonomial y α * (1 + F) ∧
      (∀ a ∈ D, V.valuation (laurentMonomial y a) < 1) ∧
      (∀ S : Subalgebra k K, (∀ a ∈ D, laurentMonomial y a ∈ S) → F ∈ S) ∧
      V.valuation F < 1 := by
  classical
  set v := V.valuation
  let e : (ι →₀ ℕ) → (ι → ℤ) := fun β i => (β i : ℤ)
  have he : Function.Injective e := fun β β' h => Finsupp.ext fun i => by
    have := congrFun h i
    simpa [e] using this
  obtain ⟨α, hα, hmax⟩ := f.support.exists_max_image (fun β => v (laurentMonomial y (e β)))
    (MvPolynomial.support_nonempty.mpr hf)
  set c := f.coeff α with hcdef
  have hc : c ≠ 0 := MvPolynomial.mem_support_iff.mp hα
  have hsplit : ∀ β, laurentMonomial y (e β) = laurentMonomial y (e β - e α) *
      laurentMonomial y (e α) := fun β => by
    rw [← laurentMonomial_add hy, sub_add_cancel]
  have hlt : ∀ β ∈ f.support.erase α, v (laurentMonomial y (e β - e α)) < 1 := by
    intro β hβ
    obtain ⟨hne, hβs⟩ := Finset.mem_erase.mp hβ
    have hle := hmax β hβs
    have h0 : v (laurentMonomial y (e α)) ≠ 0 :=
      (Valuation.ne_zero_iff v).mpr (laurentMonomial_ne_zero hy _)
    by_contra hge
    push Not at hge
    have h2 : v (laurentMonomial y (e α)) ≤ v (laurentMonomial y (e β)) := by
      rw [hsplit β, map_mul]
      calc v (laurentMonomial y (e α)) = 1 * v (laurentMonomial y (e α)) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_left hge _
    have h3 : v (laurentMonomial y (e β)) = v (laurentMonomial y (e α)) := le_antisymm hle h2
    rw [hsplit β, map_mul] at h3
    have h4 : v (laurentMonomial y (e β - e α)) = 1 := by
      calc v (laurentMonomial y (e β - e α))
          = v (laurentMonomial y (e β - e α)) * v (laurentMonomial y (e α)) /
            v (laurentMonomial y (e α)) := (mul_div_cancel_right₀ _ h0).symm
        _ = 1 := by rw [h3, div_self h0]
    exact hne (he (sub_eq_zero.mp (hind _ h4)))
  set D := (f.support.erase α).image fun β => e β - e α
  set F : K := ∑ β ∈ f.support.erase α,
    algebraMap k K (f.coeff β / c) * laurentMonomial y (e β - e α) with hF
  have hterm : ∀ β ∈ f.support.erase α,
      v (algebraMap k K (f.coeff β / c) * laurentMonomial y (e β - e α)) < 1 := by
    intro β hβ
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_algebraMap_le_one _)) (hlt β hβ)
  refine ⟨c, e α, D, F, hc, ?_, ?_, ?_, ?_⟩
  · have hsum : aeval y f = ∑ β ∈ f.support, algebraMap k K (f.coeff β) *
        laurentMonomial y (e β) := by
      conv_lhs => rw [f.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), laurentMonomial_natCast]
    rw [hsum, ← Finset.add_sum_erase _ _ hα, mul_add, mul_one, hF, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    have hc' : algebraMap k K c ≠ 0 := (map_ne_zero _).mpr hc
    rw [hsplit β, map_div₀]
    field_simp
  · intro a ha
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp ha
    exact hlt β hβ
  · intro S hS
    refine Subalgebra.sum_mem _ fun β hβ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
    exact hS _ (Finset.mem_image_of_mem _ hβ)
  · exact Valuation.map_sum_lt v one_ne_zero hterm
end MonomialValuation
open MonomialValuation
variable {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
end Singularity
end

-- Singularity.Valuation.Uniformization.MonomialGroundField
section
open IsLocalRing MvPolynomial
namespace Singularity
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
open MonomialValuation
namespace MonomialValuation
variable {ι : Type*} [Fintype ι] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
theorem exists_eq_mul_one_add_of_mem {x : ι → K} (hx0 : ∀ i, x i ≠ 0)
    (hind : ∀ a : ι → ℤ, V.valuation (laurentMonomial x a) = 1 → a = 0) {z : K}
    (hzK : z ∈ IntermediateField.adjoin k (Set.range x)) (hz0 : z ≠ 0) :
    ∃ (c : k) (a : ι → ℤ) (F G : K), c ≠ 0 ∧ V.valuation F < 1 ∧ V.valuation G < 1 ∧
      z * (1 + G) = algebraMap k K c * laurentMonomial x a * (1 + F) := by
  obtain ⟨f₀, hf₀, g₀, hg₀, hfg⟩ := IntermediateField.mem_adjoin_iff_div.mp hzK
  rw [Algebra.adjoin_range_eq_range_aeval] at hf₀ hg₀
  obtain ⟨P, rfl⟩ := hf₀
  obtain ⟨Q, rfl⟩ := hg₀
  replace hfg : z = aeval x P / aeval x Q := hfg
  have hP : P ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hfg
    exact hz0 hfg
  have hQ : Q ≠ 0 := by
    rintro rfl
    rw [map_zero, div_zero] at hfg
    exact hz0 hfg
  obtain ⟨c, α, -, F, hc, hPe, -, -, hF⟩ := exists_leadingTerm hx0 hind hP
  obtain ⟨d, β, -, G, hd, hQe, -, -, hG⟩ := exists_leadingTerm hx0 hind hQ
  have hG1 : V.valuation (1 + G) = 1 := Valuation.map_one_add_of_lt _ hG
  have hG0 : 1 + G ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hG1
    exact zero_ne_one hG1
  have hxβ : laurentMonomial x β ≠ 0 := laurentMonomial_ne_zero hx0 β
  have hd' : algebraMap k K d ≠ 0 := (map_ne_zero _).mpr hd
  refine ⟨c / d, α - β, F, G, div_ne_zero hc hd, hF, hG, ?_⟩
  rw [hfg, hPe, hQe, laurentMonomial_sub hx0, map_div₀]
  field_simp
theorem exists_eq_mul_one_add {x : ι → K} (hV : IsMonomialValuation k V x) {z : K} (hz0 : z ≠ 0) :
    ∃ (c : k) (a : ι → ℤ) (F G : K), c ≠ 0 ∧ V.valuation F < 1 ∧ V.valuation G < 1 ∧
      z * (1 + G) = algebraMap k K c * laurentMonomial x a * (1 + F) :=
  exists_eq_mul_one_add_of_mem hV.ne_zero hV.independent
    (by rw [hV.adjoin_eq_top]; exact IntermediateField.mem_top) hz0
theorem exists_valuation_eq {x : ι → K} (hV : IsMonomialValuation k V x) {z : K} (hz0 : z ≠ 0) :
    ∃ a : ι → ℤ, V.valuation z = V.valuation (laurentMonomial x a) := by
  obtain ⟨c, a, F, G, hc, hF, hG, h⟩ := exists_eq_mul_one_add hV hz0
  refine ⟨a, ?_⟩
  have h2 := congrArg V.valuation h
  rwa [map_mul, map_mul, map_mul, Valuation.map_one_add_of_lt _ hF,
    Valuation.map_one_add_of_lt _ hG, mul_one, mul_one, valuation_algebraMap_eq_one hc,
    one_mul] at h2
end MonomialValuation
variable {ι : Type*} [Fintype ι] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
end Singularity
end

-- Singularity.Valuation.EtaleGenerator
section
open Polynomial IsLocalRing
namespace Singularity
section Kronecker
variable {R L : Type*} [CommRing R] [CommRing L] [Algebra R L]
theorem aeval_divX_iterate_succ (f : R[X]) (β : L) (m : ℕ) :
    aeval β (divX^[m] f) = aeval β (divX^[m + 1] f) * β + algebraMap R L (f.coeff m) := by
  have hc : (divX^[m] f).coeff 0 = f.coeff m := by
    induction m generalizing f with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply, ih, coeff_divX]
  have h := divX_mul_X_add (divX^[m] f)
  conv_lhs => rw [← h]
  rw [map_add, map_mul, aeval_X, aeval_C, hc, Function.iterate_succ_apply']
theorem aeval_eq_pow_mul_aeval_divX_iterate_add (f : R[X]) (β : L) (m : ℕ) :
    aeval β f = β ^ m * aeval β (divX^[m] f) +
      ∑ i ∈ Finset.range m, algebraMap R L (f.coeff i) * β ^ i := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [ih, aeval_divX_iterate_succ f β n, Finset.sum_range_succ]
    ring
theorem divX_iterate_eq_zero (f : R[X]) {n : ℕ} (hn : f.natDegree < n) : divX^[n] f = 0 := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
    · rw [divX_eq_zero_iff.mpr (eq_C_of_natDegree_eq_zero h0)]
      clear ih hn h0
      induction n with
      | zero => rfl
      | succ n ihn => rw [Function.iterate_succ_apply, divX_zero, ihn]
    · exact ih _ (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)
theorem isIntegral_aeval_divX_iterate {f : R[X]} {β : L} (hf : aeval β f = 0) (m : ℕ) :
    IsIntegral R (aeval β (divX^[m] f)) := by
  set N := f.natDegree + 1
  have hN : divX^[N] f = 0 := divX_iterate_eq_zero f (Nat.lt_succ_self _)
  rcases le_or_gt N m with hm | hm
  · rw [divX_iterate_eq_zero f (by omega), map_zero]
    exact isIntegral_zero
  suffices key : ∀ d j, j + d = N → IsIntegral R (aeval β (divX^[j] f)) from
    key (N - m) m (by omega)
  intro d
  induction d with
  | zero =>
    intro j hj
    rw [show j = N by omega, hN, map_zero]
    exact isIntegral_zero
  | succ d ihd =>
    intro j hjd
    have hj := ihd (j + 1) (by omega)
    set e := aeval β (divX^[j + 1] f)
    rw [aeval_divX_iterate_succ f β j]
    refine IsIntegral.add ?_ isIntegral_algebraMap
    let R' := integralClosure R L
    let e' : R' := ⟨e, hj⟩
    let g : R'[X] := C e' * X ^ (j + 1) +
      ∑ i ∈ Finset.range (j + 1), C (algebraMap R R' (f.coeff i)) * X ^ i
    have hg : aeval β g = 0 := by
      have h := aeval_eq_pow_mul_aeval_divX_iterate_add f β (j + 1)
      rw [hf] at h
      have he'' : algebraMap R' L e' = e := rfl
      simp only [g, map_add, map_mul, aeval_C, map_pow, aeval_X, map_sum, he'',
        ← IsScalarTower.algebraMap_apply R R' L]
      linear_combination -h
    by_cases he : e = 0
    · have he0 : aeval β (divX^[j + 1] f) = 0 := he
      rw [he0, zero_mul]
      exact isIntegral_zero
    have hdeg : (∑ i ∈ Finset.range (j + 1), C (algebraMap R R' (f.coeff i)) * X ^ i).degree <
        (C e' * X ^ (j + 1)).degree := by
      have he' : e' ≠ 0 := fun h => he (congrArg Subtype.val h)
      rw [degree_C_mul_X_pow _ he']
      refine lt_of_le_of_lt (degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro i hi
      refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
      exact_mod_cast Finset.mem_range.mp hi
    have hlc : g.leadingCoeff = e' := by
      simp only [g]
      rw [leadingCoeff_add_of_degree_lt' hdeg, leadingCoeff_C_mul_X_pow]
    have h1 : IsIntegral R' (g.leadingCoeff • β) := isIntegral_leadingCoeff_smul g β hg
    rw [hlc] at h1
    exact isIntegral_trans (e' • β) h1
end Kronecker
section Values
variable {K : Type*} [Field K] (V : ValuationSubring K)
theorem valuation_aeval_divX_iterate_lt_one {R : Type*} [CommRing R] [Algebra R K] (f : R[X])
    {β : K} (hβ : β ∈ V) (m : ℕ)
    (hf : ∀ i, m ≤ i → V.valuation (algebraMap R K (f.coeff i)) < 1) :
    V.valuation (aeval β (divX^[m] f)) < 1 := by
  set N := f.natDegree + 1
  rcases le_or_gt N m with hm | hm
  · rw [divX_iterate_eq_zero f (by omega), map_zero, map_zero]
    exact zero_lt_one
  suffices key : ∀ d j, j + d = N → m ≤ j → V.valuation (aeval β (divX^[j] f)) < 1 from
    key (N - m) m (by omega) le_rfl
  intro d
  induction d with
  | zero =>
    intro j hj _
    rw [divX_iterate_eq_zero f (show f.natDegree < j by omega), map_zero, map_zero]
    exact zero_lt_one
  | succ d ihd =>
    intro j hjd hmj
    rw [aeval_divX_iterate_succ f β j]
    refine Valuation.map_add_lt _ ?_ (hf j hmj)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff β).mpr hβ))
      (ihd (j + 1) (by omega) (by omega))
end Values
section EtaleGenerator
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
structure IsEtaleGenerator (K₀ : IntermediateField k K) (V : ValuationSubring K) (z : K) :
    Prop where
  mem : z ∈ V
  adjoin_eq_top : IntermediateField.adjoin K₀ {z} = ⊤
  coeff_mem : ∀ i, ((minpoly K₀ z).coeff i : K) ∈ V
  valuation_derivative : V.valuation (aeval z (derivative (minpoly K₀ z))) = 1
variable {K₀ : IntermediateField k K} {V : ValuationSubring K} {z : K}
namespace IsEtaleGenerator
theorem aeval_derivative_ne_zero (hz : IsEtaleGenerator K₀ V z) :
    aeval z (derivative (minpoly K₀ z)) ≠ 0 := fun h0 => by
  have h := hz.valuation_derivative
  rw [h0, map_zero] at h
  exact zero_ne_one h
theorem isIntegral (hz : IsEtaleGenerator K₀ V z) : IsIntegral K₀ z := by
  by_contra h
  apply hz.aeval_derivative_ne_zero
  rw [minpoly.eq_zero h, derivative_zero, map_zero]
theorem separable (hz : IsEtaleGenerator K₀ V z) : (minpoly K₀ z).Separable :=
  (separable_iff_derivative_ne_zero (minpoly.irreducible hz.isIntegral)).mpr fun h0 =>
    hz.aeval_derivative_ne_zero (by rw [h0, map_zero])
theorem isSeparable (hz : IsEtaleGenerator K₀ V z) : Algebra.IsSeparable K₀ K := by
  have h := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K₀ K).mpr hz.separable
  rw [hz.adjoin_eq_top] at h
  exact Algebra.IsSeparable.of_algHom K₀ _
    (IntermediateField.topEquiv (F := K₀) (E := K)).symm.toAlgHom
end IsEtaleGenerator
end EtaleGenerator
end Singularity
end

-- Singularity.Valuation.LocalUniformizationCells
section
open IsLocalRing TensorProduct
universe u
namespace Singularity
section Invariants
variable {K : Type*} [Field K]
noncomputable def rationalRank (V : ValuationSubring K) : Cardinal :=
  Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ)
variable {k : Type*} [Field k]
end Invariants
end Singularity
end

-- Singularity.Valuation.T2UnionLevels
section
open IsLocalRing Module Polynomial
namespace Singularity
namespace UnionLevels
section ValueGroup
variable {Ω : Type*} [Field Ω] (V : ValuationSubring Ω)
def valueGroup (S : Subfield Ω) : AddSubgroup (Additive V.ValueGroupˣ) where
  carrier := {a | ∃ x ∈ S, V.valuation x = ((Additive.toMul a : V.ValueGroupˣ) : V.ValueGroup)}
  zero_mem' := ⟨1, S.one_mem, by simp⟩
  add_mem' := by
    rintro a b ⟨x, hx, hxa⟩ ⟨y, hy, hyb⟩
    exact ⟨x * y, S.mul_mem hx hy, by rw [map_mul, hxa, hyb, toMul_add, Units.val_mul]⟩
  neg_mem' := by
    rintro a ⟨x, hx, hxa⟩
    exact ⟨x⁻¹, S.inv_mem hx, by rw [map_inv₀, hxa, toMul_neg, Units.val_inv_eq_inv_val]⟩
variable {V}
theorem valueGroup_mono {S T : Subfield Ω} (h : S ≤ T) : valueGroup V S ≤ valueGroup V T := by
  rintro a ⟨x, hx, hxa⟩
  exact ⟨x, h hx, hxa⟩
theorem ofMul_mem_valueGroup {S : Subfield Ω} {x : Ω} (hx : x ∈ S) (hx0 : V.valuation x ≠ 0) :
    Additive.ofMul (Units.mk0 _ hx0) ∈ valueGroup V S :=
  ⟨x, hx, by simp⟩
variable (V)
noncomputable def residueSubfield (S : Subfield Ω) : Subfield (ResidueField V) :=
  Subfield.closure (residue V '' {x : V | (x : Ω) ∈ S})
def ResidueOver (K L : Subfield Ω) : Prop :=
  ∀ y ∈ L, V.valuation y = 1 → ∃ c ∈ K, V.valuation (y - c) < 1
variable {V}
theorem residueSubfield_le_of_residueOver {K L : Subfield Ω} (h : ResidueOver V K L) :
    residueSubfield V L ≤ residueSubfield V K := by
  refine Subfield.closure_le.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx1 : V.valuation (x : Ω) ≤ 1 := (V.valuation_le_one_iff _).mpr x.2
  rcases hx1.lt_or_eq with hlt | heq
  · have h0 : residue V x = 0 := (residue_eq_zero_iff x).mpr ((V.valuation_lt_one_iff x).mpr hlt)
    rw [h0]
    exact Subfield.zero_mem _
  · obtain ⟨c, hc, hlt⟩ := h x hx heq
    have hcV : V.valuation c ≤ 1 := by
      have : c = (x : Ω) - ((x : Ω) - c) := by ring
      rw [this]
      exact (Valuation.map_sub _ _ _).trans (max_le hx1 hlt.le)
    let c' : V := ⟨c, (V.valuation_le_one_iff _).mp hcV⟩
    have hres : residue V x = residue V c' := by
      rw [← sub_eq_zero, ← map_sub]
      exact (residue_eq_zero_iff _).mpr ((V.valuation_lt_one_iff _).mpr hlt)
    rw [hres]
    exact Subfield.subset_closure ⟨c', hc, rfl⟩
variable (V)
def IsDefectlessIn (B : Subfield Ω) : Prop :=
  ∀ E : Subfield Ω, B ≤ E → B.relfinrank E ≠ 0 →
    B.relfinrank E = (valueGroup V B).relIndex (valueGroup V E) *
      (residueSubfield V B).relfinrank (residueSubfield V E)
variable {V}
theorem relfinrank_ne_zero_iff {B E : Subfield Ω} (h : B ≤ E) :
    B.relfinrank E ≠ 0 ↔ FiniteDimensional B (Subfield.extendScalars h) := by
  rw [Subfield.relfinrank_eq_finrank_of_le h]
  exact ⟨fun h0 => Module.finite_of_finrank_pos (Nat.pos_of_ne_zero h0),
    fun _ => Module.finrank_pos.ne'⟩
end ValueGroup
section Fundamental
variable {Ω : Type*} [Field Ω] {V : ValuationSubring Ω}
theorem valuation_mul_ne {B : Subfield Ω} {a a' : Additive V.ValueGroupˣ} {x x' : Ω}
    (hx : V.valuation x = ((Additive.toMul a : V.ValueGroupˣ) : V.ValueGroup))
    (hx' : V.valuation x' = ((Additive.toMul a' : V.ValueGroupˣ) : V.ValueGroup))
    (haa' : -a + a' ∉ valueGroup V B) {c c' : Ω} (hc : c ∈ B) (hc' : c' ∈ B) (hc0 : c ≠ 0)
    (hc0' : c' ≠ 0) : V.valuation (c * x) ≠ V.valuation (c' * x') := by
  intro heq
  have hv0 : V.valuation c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hv0' : V.valuation c' ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0'
  have hb := ofMul_mem_valueGroup hc hv0
  have hb' := ofMul_mem_valueGroup hc' hv0'
  apply haa'
  have hu : Units.mk0 _ hv0 * Additive.toMul a = Units.mk0 _ hv0' * Additive.toMul a' := by
    ext
    simp only [Units.val_mul, Units.val_mk0, ← hx, ← hx', ← map_mul]
    exact heq
  have hu' : Additive.ofMul (Units.mk0 _ hv0) + a = Additive.ofMul (Units.mk0 _ hv0') + a' := hu
  have : -a + a' = Additive.ofMul (Units.mk0 _ hv0) - Additive.ofMul (Units.mk0 _ hv0') := by
    rw [eq_sub_iff_add_eq]
    calc -a + a' + Additive.ofMul (Units.mk0 _ hv0') =
        -a + (Additive.ofMul (Units.mk0 _ hv0') + a') := by abel
      _ = -a + (Additive.ofMul (Units.mk0 _ hv0) + a) := by rw [hu']
      _ = Additive.ofMul (Units.mk0 _ hv0) := by abel
  rw [this]
  exact sub_mem hb hb'
theorem card_le_relfinrank {B E : Subfield Ω} (hBE : B ≤ E) (hfin : B.relfinrank E ≠ 0)
    (s : Finset (valueGroup V E ⧸ (valueGroup V B).addSubgroupOf (valueGroup V E))) :
    s.card ≤ B.relfinrank E := by
  classical
  have := (relfinrank_ne_zero_iff hBE).mp hfin
  have hrep : ∀ q : s, ∃ x ∈ E, V.valuation x =
      ((Additive.toMul ((q : valueGroup V E ⧸ (valueGroup V B).addSubgroupOf (valueGroup V E)).out : Additive V.ValueGroupˣ) : V.ValueGroupˣ) :
        V.ValueGroup) := fun q => (q : valueGroup V E ⧸ (valueGroup V B).addSubgroupOf (valueGroup V E)).out.2
  choose x hxE hxv using hrep
  let y : s → Subfield.extendScalars hBE := fun q => ⟨x q, hxE q⟩
  have hli : LinearIndependent B y := by
    rw [Fintype.linearIndependent_iff]
    intro g hg q
    by_contra hq
    have hg' : ∑ i, (g i : Ω) * x i = 0 := by
      have := congrArg (fun z : Subfield.extendScalars hBE => (z : Ω)) hg
      have h2 : ∑ i, algebraMap B Ω (g i) * x i = 0 := by
        simpa [y, Algebra.smul_def] using this
      exact h2
    let T := Finset.univ.filter fun i => g i ≠ 0
    have hqT : q ∈ T := by simp [T, hq]
    obtain ⟨q0, hq0T, hq0max⟩ := T.exists_max_image (fun i => V.valuation ((g i : Ω) * x i))
      ⟨q, hqT⟩
    have hsum : ∑ i ∈ T, (g i : Ω) * x i = 0 := by
      rw [← hg']
      refine (Finset.sum_subset (Finset.subset_univ T) fun i _ hi => ?_)
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      simp [hi]
    have hne : ∀ i ∈ T, i ≠ q0 →
        V.valuation ((g i : Ω) * x i) ≠ V.valuation ((g q0 : Ω) * x q0) := by
      intro i hi hiq
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi hq0T
      refine valuation_mul_ne (hxv i) (hxv q0) ?_ (g i).2 (g q0).2
        (by exact_mod_cast hi) (by exact_mod_cast hq0T)
      intro hmem
      apply hiq
      apply Subtype.ext
      have h1 : ((i : valueGroup V E ⧸ (valueGroup V B).addSubgroupOf (valueGroup V E)).out : valueGroup V E ⧸ (valueGroup V B).addSubgroupOf (valueGroup V E)) =
          ((q0 : valueGroup V E ⧸ (valueGroup V B).addSubgroupOf (valueGroup V E)).out : valueGroup V E ⧸ (valueGroup V B).addSubgroupOf (valueGroup V E)) :=
        QuotientAddGroup.eq.mpr (AddSubgroup.mem_addSubgroupOf.mpr hmem)
      rwa [QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at h1
    have hval := V.valuation.map_sum_eq_of_lt hq0T fun i hi => by
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      exact lt_of_le_of_ne (hq0max i hi.1) (hne i hi.1 hi.2)
    rw [hsum, map_zero, map_mul, hxv q0] at hval
    have hg0 : (g q0 : Ω) ≠ 0 := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hq0T
      exact_mod_cast hq0T
    exact (mul_ne_zero ((Valuation.ne_zero_iff _).mpr hg0) (Units.ne_zero _)) hval.symm
  have h := hli.fintype_card_le_finrank
  rw [Fintype.card_coe] at h
  rwa [Subfield.relfinrank_eq_finrank_of_le hBE]
theorem relIndex_le_relfinrank {B E : Subfield Ω} (hBE : B ≤ E) (hfin : B.relfinrank E ≠ 0) :
    (valueGroup V B).relIndex (valueGroup V E) ≤ B.relfinrank E ∧
      (valueGroup V B).relIndex (valueGroup V E) ≠ 0 := by
  classical
  set Q := valueGroup V E ⧸ (valueGroup V B).addSubgroupOf (valueGroup V E)
  have hQ : Finite Q := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq Q (B.relfinrank E + 1)
    have := card_le_relfinrank hBE hfin s
    omega
  have := Fintype.ofFinite Q
  have hcard : (valueGroup V B).relIndex (valueGroup V E) = Fintype.card Q := by
    rw [AddSubgroup.relIndex, AddSubgroup.index, Nat.card_eq_fintype_card]
  refine ⟨?_, ?_⟩
  · rw [hcard, ← Finset.card_univ]
    exact card_le_relfinrank hBE hfin _
  · rw [hcard]
    exact Fintype.card_ne_zero
end Fundamental
end UnionLevels
end Singularity
end

-- Singularity.Valuation.DegreePSteps
section
open Polynomial IntermediateField Module
namespace Singularity
section ArtinSchreier
variable {K L : Type*} [Field K] [Field L] [Algebra K L] (p : ℕ) [hp : Fact p.Prime] [CharP K p]
theorem algEquiv_toLinearMap_pow_apply (σ : L ≃ₐ[K] L) (n : ℕ) (x : L) :
    ((σ.toLinearMap : L →ₗ[K] L) ^ n) x = (σ ^ n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [pow_succ, Module.End.mul_apply, ih, pow_succ, AlgEquiv.mul_apply]; rfl
theorem exists_artinSchreier_generator [FiniteDimensional K L] [IsGalois K L]
    (hd : finrank K L = p) :
    ∃ θ : L, θ ^ p - θ ∈ (⊥ : IntermediateField K L) ∧ K⟮θ⟯ = ⊤ ∧
      ∃ σ : L ≃ₐ[K] L, σ θ = θ + 1 := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hcard : Nat.card (L ≃ₐ[K] L) = p := by rw [IsGalois.card_aut_eq_finrank, hd]
  have : Finite (L ≃ₐ[K] L) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hp.out.ne_zero)
  obtain ⟨σ, hσ⟩ : ∃ σ : L ≃ₐ[K] L, σ ≠ 1 := by
    by_contra! h
    have : Nat.card (L ≃ₐ[K] L) = 1 := Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b ↦ by
      rw [h a, h b]⟩, ⟨1⟩⟩
    exact hp.out.one_lt.ne' (hcard ▸ this)
  have hfix : ∀ x : L, σ x = x → x ∈ (⊥ : IntermediateField K L) := by
    intro x hx
    rw [IsGalois.mem_bot_iff_fixed]
    intro τ
    have hτ : τ ∈ Subgroup.zpowers σ := mem_zpowers_of_prime_card hcard hσ
    have hsub : Subgroup.zpowers σ ≤ MulAction.stabilizer (L ≃ₐ[K] L) x := by
      rw [Subgroup.zpowers_le]
      exact hx
    exact hsub hτ
  set N : Module.End K L := σ.toLinearMap - 1 with hN
  have hNapply : ∀ x, N x = σ x - x := fun x ↦ rfl
  have : CharP (Module.End K L) p := charP_of_injective_algebraMap'  K p
  have hNp : N ^ p = 0 := by
    rw [hN, sub_pow_char_of_commute (p := p) (h := Commute.one_right _), one_pow]
    ext x
    rw [LinearMap.sub_apply, algEquiv_toLinearMap_pow_apply, ← hcard, pow_card_eq_one']
    simp
  have hN0 : N ≠ 0 := by
    intro h
    apply hσ
    ext x
    have := congrArg (fun f : Module.End K L ↦ f x) h
    simp only [hNapply, LinearMap.zero_apply, sub_eq_zero] at this
    exact this
  have hex : ∃ k, N ^ k = 0 := ⟨p, hNp⟩
  set k := Nat.find hex with hk
  have hk0 : N ^ k = 0 := Nat.find_spec hex
  have hk2 : 2 ≤ k := by
    by_contra! h
    interval_cases hkv : k
    · rw [pow_zero] at hk0
      exact one_ne_zero hk0
    · rw [pow_one] at hk0
      exact hN0 hk0
  have hj : N ^ (k - 1) ≠ 0 := Nat.find_min hex (by omega)
  obtain ⟨w, hw⟩ : ∃ w, (N ^ (k - 1)) w ≠ 0 := by
    by_contra! h
    exact hj (LinearMap.ext h)
  set z := (N ^ (k - 2)) w
  set c := N z
  have hc : c = (N ^ (k - 1)) w := by
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ', Module.End.mul_apply]
  have hc0 : c ≠ 0 := hc ▸ hw
  have hNc : N c = 0 := by
    rw [hc, ← Module.End.mul_apply, ← pow_succ', show k - 1 + 1 = k by omega, hk0]
    rfl
  have hσc : σ c = c := by
    have := hNapply c
    rw [hNc] at this
    exact (sub_eq_zero.1 this.symm)
  have hσz : σ z = z + c := by
    have := hNapply z
    rw [eq_sub_iff_add_eq] at this
    rw [← this, add_comm]
  set θ := z / c
  have hσθ : σ θ = θ + 1 := by
    rw [map_div₀, hσz, hσc, add_div, div_self hc0]
  have hθK : θ ^ p - θ ∈ (⊥ : IntermediateField K L) := by
    apply hfix
    rw [map_sub, map_pow, hσθ, add_pow_char, one_pow]
    ring
  have hθ : θ ∉ (⊥ : IntermediateField K L) := by
    rw [IntermediateField.mem_bot]
    rintro ⟨a, ha⟩
    have h1 : σ θ = θ := by rw [← ha, AlgEquiv.commutes]
    rw [hσθ] at h1
    exact one_ne_zero (add_eq_left.1 h1)
  refine ⟨θ, hθK, ?_, σ, hσθ⟩
  have hdvd : finrank K K⟮θ⟯ ∣ p := by
    rw [← hd]
    exact (IntermediateField.finrank_dvd_of_le_right (le_top : K⟮θ⟯ ≤ ⊤)).trans
      (dvd_of_eq IntermediateField.finrank_top')
  rcases (Nat.dvd_prime hp.out).1 hdvd with h | h
  · rw [IntermediateField.finrank_eq_one_iff] at h
    exact absurd (h ▸ IntermediateField.mem_adjoin_simple_self K θ) hθ
  · exact IntermediateField.eq_of_le_of_finrank_eq le_top (by rw [h, IntermediateField.finrank_top', hd])
end ArtinSchreier
end Singularity
end

-- Singularity.Valuation.DegreePTowers
section
open IntermediateField Module
universe u v
namespace Singularity
section Transport
variable {k K K' : Type*} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K']
theorem valuation_eq_one_iff_mem (V : ValuationSubring K) (x : K) :
    V.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ V ∧ x⁻¹ ∈ V := by
  rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_inv₀]
  constructor
  · intro h
    refine ⟨fun h0 => ?_, h.le, by rw [h, inv_one]⟩
    rw [h0, map_zero] at h
    exact zero_ne_one h
  · rintro ⟨h0, h1, h2⟩
    have hpos : 0 < V.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0)
    exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)
theorem valuation_comap_eq_one_iff (V : ValuationSubring K') (f : K →+* K') (x : K) :
    (V.comap f).valuation x = 1 ↔ V.valuation (f x) = 1 := by
  rw [valuation_eq_one_iff_mem, valuation_eq_one_iff_mem, ValuationSubring.mem_comap,
    ValuationSubring.mem_comap, map_inv₀, map_ne_zero]
end Transport
end Singularity
end

-- Singularity.Valuation.InertiaField
section
open IntermediateField IsLocalRing Module
namespace Singularity
section Extension
variable {K M L : Type*} [Field K] [Field M] [Field L] [Algebra K M] [Algebra M L] [Algebra K L]
  [IsScalarTower K M L] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)
omit [Algebra K L] in
theorem valuationSubring_comap_valuation (W : ValuationSubring L) (f : K →+* L) :
    (W.valuation.comap f).valuationSubring = W.comap f := by
  ext x
  rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply,
    ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap]
end Extension
section Inertia
variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
theorem valuation_apply_lt_one_iff {W : ValuationSubring L} {σ : L ≃ₐ[K] L}
    (hσ : ∀ x, σ x ∈ W ↔ x ∈ W) (x : L) :
    W.valuation (σ x) < 1 ↔ W.valuation x < 1 := by
  have key : ∀ y : L, W.valuation y < 1 ↔ y = 0 ∨ y⁻¹ ∉ W := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · rw [← W.valuation_le_one_iff, map_inv₀,
        inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)), not_le]
      simp [hy]
  rw [key, key, ← map_inv₀, hσ, map_eq_zero_iff _ σ.injective]
end Inertia
end Singularity
end

-- Singularity.Valuation.DecompositionField
section
open IntermediateField IsLocalRing Polynomial
open scoped Pointwise
namespace Singularity
section Values
variable {K L : Type*} [Field K] [Field L]
theorem valuation_lt_one_iff_eq_zero_or_inv_notMem (W : ValuationSubring L) (x : L) :
    W.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ W := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
theorem valuation_comap_lt_one_iff (W : ValuationSubring L) (f : K →+* L) (x : K) :
    (W.comap f).valuation x < 1 ↔ W.valuation (f x) < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem, valuation_lt_one_iff_eq_zero_or_inv_notMem,
    ValuationSubring.mem_comap, map_inv₀, map_eq_zero_iff f f.injective]
theorem valuation_prod_sub_one_lt_one {ι : Type*} (W : ValuationSubring L) (s : Finset ι)
    (f : ι → L) (hf : ∀ i ∈ s, W.valuation (f i - 1) < 1) :
    W.valuation (∏ i ∈ s, f i - 1) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfa : W.valuation (f a) ≤ 1 := by
      have : f a = (f a - 1) + 1 := by ring
      rw [this]
      exact (Valuation.map_add _ _ _).trans (max_le h1.le (by simp))
    have : f a * ∏ i ∈ s, f i - 1 = f a * (∏ i ∈ s, f i - 1) + (f a - 1) := by ring
    rw [this]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ h1)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hfa) h2
variable [Algebra K L]
theorem valuation_inv_smul_lt_one_iff (σ : L ≃ₐ[K] L) (W : ValuationSubring L) (x : L) :
    (σ⁻¹ • W).valuation x < 1 ↔ W.valuation (σ x) < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem, valuation_lt_one_iff_eq_zero_or_inv_notMem,
    ValuationSubring.mem_inv_pointwise_smul_iff, AlgEquiv.smul_def, map_inv₀,
    map_eq_zero_iff σ σ.injective]
theorem comap_pointwise_smul (σ : L ≃ₐ[K] L) (W : ValuationSubring L) :
    (σ • W).comap (algebraMap K L) = W.comap (algebraMap K L) := by
  ext x
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, AlgEquiv.commutes]
theorem apply_mem_iff_of_mem_decompositionSubgroup {W : ValuationSubring L} {δ : L ≃ₐ[K] L}
    (hδ : δ ∈ W.decompositionSubgroup K) (x : L) : δ x ∈ W ↔ x ∈ W := by
  have h : δ⁻¹ • W = W := MulAction.mem_stabilizer_iff.1 (inv_mem hδ)
  have := ValuationSubring.mem_inv_pointwise_smul_iff (g := δ) (S := W) (x := x)
  rw [h] at this
  exact this.symm
end Values
section Integral
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {A : ValuationSubring K} [Algebra A L]
  [IsScalarTower A K L]
theorem mem_of_isIntegral {W : ValuationSubring L} (hW : W.comap (algebraMap K L) = A) {x : L}
    (hx : IsIntegral A x) : x ∈ W := by
  have hAW : ∀ a : A, algebraMap A L a ∈ W := fun a => by
    rw [IsScalarTower.algebraMap_apply A K L, ← ValuationSubring.mem_comap, hW]
    exact a.2
  let φ : A →+* W := (algebraMap A L).codRestrict W hAW
  have hφ : (algebraMap W L).comp φ = (RingHom.id L).comp (algebraMap A L) := by
    ext a
    rfl
  have hxW : IsIntegral W x := IsIntegral.map_of_comp_eq φ (RingHom.id L) hφ hx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hxW
  rw [← hy]
  exact y.2
theorem mem_maximalIdeal_iff_of_comap_eq {W : ValuationSubring L}
    (hW : W.comap (algebraMap K L) = A) (a : A) :
    a ∈ maximalIdeal A ↔ W.valuation (algebraMap K L a) < 1 := by
  subst hW
  rw [ValuationSubring.valuation_lt_one_iff, valuation_comap_lt_one_iff]
variable [FiniteDimensional K L]
theorem exists_isIntegral_mul_eq_one {W : ValuationSubring L}
    (hW : W.comap (algebraMap K L) = A) {x : L} (hx : x ∈ W) :
    ∃ u : L, IsIntegral A u ∧ IsIntegral A (u * x) ∧ W.valuation u = 1 := by
  classical
  have hA : ∀ c : K, c ∈ A ↔ algebraMap K L c ∈ W := fun c => by
    rw [← hW]
    rfl
  have hxi : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  set f := minpoly K x with hf
  have hf0 : f ≠ 0 := minpoly.ne_zero hxi
  obtain ⟨t, ht, htmax⟩ := Finset.exists_max_image f.support
    (fun i => W.valuation (algebraMap K L (f.coeff i))) (support_nonempty.mpr hf0)
  set a := f.coeff t
  have ha0 : a ≠ 0 := mem_support_iff.mp ht
  have ha0' : algebraMap K L a ≠ 0 := (_root_.map_ne_zero _).2 ha0
  have hva : ∀ i, W.valuation (algebraMap K L (f.coeff i)) ≤ W.valuation (algebraMap K L a) := by
    intro i
    by_cases hi : i ∈ f.support
    · exact htmax i hi
    · rw [notMem_support_iff.mp hi]
      simp
  set g := C a⁻¹ * f with hg
  have hgc : ∀ i, algebraMap K L (g.coeff i) =
      (algebraMap K L a)⁻¹ * algebraMap K L (f.coeff i) := by
    intro i
    rw [hg, coeff_C_mul, map_mul, map_inv₀]
  have hvg : ∀ i, W.valuation (algebraMap K L (g.coeff i)) ≤ 1 := by
    intro i
    rw [hgc, map_mul]
    calc W.valuation (algebraMap K L a)⁻¹ * W.valuation (algebraMap K L (f.coeff i))
        ≤ W.valuation (algebraMap K L a)⁻¹ * W.valuation (algebraMap K L a) := by
          gcongr
          exact hva i
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ ha0', map_one]
  have hgt : W.valuation (algebraMap K L (g.coeff t)) = 1 := by
    rw [hgc, inv_mul_cancel₀ ha0', map_one]
  set J := g.support.filter (fun i => W.valuation (algebraMap K L (g.coeff i)) = 1) with hJ
  have htJ : t ∈ J := by
    refine Finset.mem_filter.mpr ⟨mem_support_iff.mpr fun h0 => ?_, hgt⟩
    rw [h0] at hgt
    simp at hgt
  set j := J.max' ⟨t, htJ⟩
  have hj1 : W.valuation (algebraMap K L (g.coeff j)) = 1 :=
    (Finset.mem_filter.mp (J.max'_mem _)).2
  have hjgt : ∀ i, j < i → W.valuation (algebraMap K L (g.coeff i)) < 1 := by
    intro i hi
    refine lt_of_le_of_ne (hvg i) fun h1 => ?_
    have hiJ : i ∈ J := by
      refine Finset.mem_filter.mpr ⟨mem_support_iff.mpr fun h0 => ?_, h1⟩
      rw [h0] at h1
      simp at h1
    exact absurd (J.le_max' i hiJ) (not_le.mpr hi)
  obtain ⟨G, hG⟩ := (mem_lifts g).mp ((lifts_iff_coeff_lifts (f := algebraMap A K) g).mpr
    fun n => ⟨⟨_, (hA _).mpr ((W.valuation_le_one_iff _).mp (hvg n))⟩, rfl⟩)
  have hGc : ∀ i, algebraMap A L (G.coeff i) = algebraMap K L (g.coeff i) := by
    intro i
    rw [← hG, coeff_map, IsScalarTower.algebraMap_apply A K L]
  have hGx : aeval x G = 0 := by
    rw [← aeval_map_algebraMap K, hG, hg, map_mul, hf, minpoly.aeval, mul_zero]
  have hej : W.valuation (aeval x (divX^[j] G)) = 1 := by
    have hsmall : W.valuation (aeval x (divX^[j + 1] G) * x) <
        W.valuation (algebraMap A L (G.coeff j)) := by
      rw [hGc, hj1, map_mul]
      refine lt_of_le_of_lt (mul_le_of_le_one_right' ((W.valuation_le_one_iff x).mpr hx)) ?_
      exact valuation_aeval_divX_iterate_lt_one W G hx (j + 1) fun i hi => by
        rw [hGc]
        exact hjgt i (by omega)
    rw [aeval_divX_iterate_succ G x j, Valuation.map_add_eq_of_lt_right _ hsmall, hGc, hj1]
  have hj0 : j ≠ 0 := by
    intro h0
    rw [h0, Function.iterate_zero_apply, hGx, map_zero] at hej
    exact zero_ne_one hej
  refine ⟨aeval x (divX^[j] G), isIntegral_aeval_divX_iterate hGx j, ?_, hej⟩
  have h1 := aeval_divX_iterate_succ G x (j - 1)
  rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)] at h1
  have h2 : aeval x (divX^[j] G) * x =
      aeval x (divX^[j - 1] G) - algebraMap A L (G.coeff (j - 1)) := by
    rw [h1]
    ring
  rw [h2]
  exact (isIntegral_aeval_divX_iterate hGx (j - 1)).sub isIntegral_algebraMap
theorem exists_isIntegral_sub_one_of_ne {W₁ W₂ : ValuationSubring L}
    (h₁ : W₁.comap (algebraMap K L) = A) (h₂ : W₂.comap (algebraMap K L) = A) (hne : W₁ ≠ W₂) :
    ∃ a : L, IsIntegral A a ∧ W₁.valuation (a - 1) < 1 ∧ W₂.valuation a < 1 := by
  classical
  set B := integralClosure A L
  have hBW : ∀ {V : ValuationSubring L}, V.comap (algebraMap K L) = A → ∀ b : B, (b : L) ∈ V :=
    fun hV b => mem_of_isIntegral hV b.2
  let φ : ∀ V : ValuationSubring L, V.comap (algebraMap K L) = A → B →+* V := fun V hV =>
    (B.val : B →+* L).codRestrict V (hBW hV)
  let M : ∀ V : ValuationSubring L, V.comap (algebraMap K L) = A → Ideal B := fun V hV =>
    (maximalIdeal V).comap (φ V hV)
  have hM : ∀ V hV (b : B), b ∈ M V hV ↔ V.valuation (b : L) < 1 := fun V hV b =>
    (ValuationSubring.valuation_lt_one_iff V (φ V hV b)).trans Iff.rfl
  have hMmax : ∀ V hV, (M V hV).IsMaximal := by
    intro V hV
    have : (M V hV).IsPrime := Ideal.comap_isPrime _ _
    refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A) (M V hV) ?_
    have : (M V hV).under A = maximalIdeal A := by
      ext a
      rw [Ideal.under, Ideal.mem_comap, hM V hV, mem_maximalIdeal_iff_of_comap_eq hV]
      have e : ((algebraMap A B a : B) : L) = algebraMap K L (a : K) := by
        exact IsScalarTower.algebraMap_apply A K L a
      rw [e]
    change ((M V hV).under A).IsMaximal
    rw [this]
    exact maximalIdeal.isMaximal A
  have key : ∀ (V V' : ValuationSubring L) (hV : V.comap (algebraMap K L) = A)
      (hV' : V'.comap (algebraMap K L) = A), M V hV = M V' hV' → V ≤ V' := by
    intro V V' hV hV' hMM x hx
    obtain ⟨u, hu, hux, hu1⟩ := exists_isIntegral_mul_eq_one hV hx
    have hu' : ¬ V'.valuation u < 1 := by
      intro hlt
      have : (⟨u, hu⟩ : B) ∈ M V' hV' := (hM V' hV' _).2 hlt
      rw [← hMM, hM V hV] at this
      exact lt_irrefl _ (hu1 ▸ this)
    have hu'' : V'.valuation u = 1 :=
      le_antisymm ((V'.valuation_le_one_iff _).2 (mem_of_isIntegral hV' hu)) (not_lt.1 hu')
    have hux' : V'.valuation (u * x) ≤ 1 :=
      (V'.valuation_le_one_iff _).2 (mem_of_isIntegral hV' hux)
    rw [map_mul, hu'', one_mul] at hux'
    exact (V'.valuation_le_one_iff _).1 hux'
  have hle : ¬ M W₁ h₁ ≤ M W₂ h₂ := by
    intro hle
    have heq := (hMmax W₁ h₁).eq_of_le (hMmax W₂ h₂).ne_top hle
    exact hne (le_antisymm (key _ _ h₁ h₂ heq) (key _ _ h₂ h₁ heq.symm))
  obtain ⟨c, hc₁, hc₂⟩ := SetLike.not_le_iff_exists.mp hle
  obtain ⟨d, i, hi, hdi⟩ := (hMmax W₂ h₂).exists_inv hc₂
  refine ⟨i, i.2, ?_, (hM W₂ h₂ i).1 hi⟩
  have hdi' : (d : L) * c + i = 1 := by
    have := congrArg (fun b : B => (b : L)) hdi
    simpa using this
  have hsub : (i : L) - 1 = -((d : L) * c) := by
    linear_combination hdi'
  rw [hsub, Valuation.map_neg, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((W₁.valuation_le_one_iff _).2 (hBW h₁ d)))
    ((hM W₁ h₁ c).1 hc₁)
end Integral
section Galois
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
theorem exists_mem_fixedField_decompositionSubgroup (W : ValuationSubring L) :
    ∃ z : L, z ∈ fixedField (W.decompositionSubgroup K) ∧
      (∀ i, algebraMap K L ((minpoly K z).coeff i) ∈ W) ∧ W.valuation (z - 1) < 1 ∧
      ∀ σ : L ≃ₐ[K] L, σ ∉ W.decompositionSubgroup K → W.valuation (σ z) < 1 := by
  classical
  set D := W.decompositionSubgroup K with hD
  set A := W.comap (algebraMap K L) with hA
  letI : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  haveI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hcomap : ∀ σ : L ≃ₐ[K] L, (σ • W).comap (algebraMap K L) = A := fun σ =>
    comap_pointwise_smul σ W
  have ha : ∀ σ : L ≃ₐ[K] L, ∃ a : L, IsIntegral A a ∧ W.valuation (a - 1) < 1 ∧
      (σ • W ≠ W → (σ • W).valuation a < 1) := by
    intro σ
    by_cases hσ : σ • W = W
    · exact ⟨1, isIntegral_one, by simp, fun h => absurd hσ h⟩
    · obtain ⟨a, ha, ha1, ha2⟩ := exists_isIntegral_sub_one_of_ne rfl (hcomap σ) (Ne.symm hσ)
      exact ⟨a, ha, ha1, fun _ => ha2⟩
  choose a ha ha1 ha2 using ha
  set y := ∏ σ, a σ with hy
  have hyi : IsIntegral A y := IsIntegral.prod _ fun σ _ => ha σ
  have hy1 : W.valuation (y - 1) < 1 := valuation_prod_sub_one_lt_one W _ _ fun σ _ => ha1 σ
  have hy2 : ∀ σ : L ≃ₐ[K] L, σ • W ≠ W → (σ • W).valuation y < 1 := by
    intro σ hσ
    rw [hy, ← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ σ), map_mul]
    have hrest : ∏ τ ∈ Finset.univ.erase σ, a τ ∈ σ • W :=
      prod_mem fun τ _ => mem_of_isIntegral (hcomap σ) (ha τ)
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (((σ • W).valuation_le_one_iff _).2 hrest))
      (ha2 σ hσ)
  have hδi : ∀ δ : L ≃ₐ[K] L, IsIntegral A (δ y) := fun δ =>
    hyi.map ((δ : L →ₐ[K] L).restrictScalars A)
  set z := ∏ δ : D, (δ : L ≃ₐ[K] L) y with hz
  have hzD : z ∈ fixedField D := by
    rw [mem_fixedField_iff]
    intro σ hσ
    rw [hz, map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft ⟨σ, hσ⟩) _ _ fun _ => rfl
  have hzi : IsIntegral A z := IsIntegral.prod _ fun δ _ => hδi δ
  refine ⟨z, hzD, fun i => ?_, ?_, fun σ hσ => ?_⟩
  · rw [minpoly.isIntegrallyClosed_eq_field_fractions' K hzi, coeff_map]
    exact ((minpoly A z).coeff i).2
  · refine valuation_prod_sub_one_lt_one W _ _ fun δ _ => ?_
    have h := (valuation_apply_lt_one_iff K (apply_mem_iff_of_mem_decompositionSubgroup δ.2)
      (y - 1)).2 hy1
    rwa [map_sub, map_one] at h
  · have hσ' : σ⁻¹ • W ≠ W := fun h => hσ (by
      have : σ⁻¹ ∈ D := MulAction.mem_stabilizer_iff.2 h
      simpa using inv_mem this)
    rw [← valuation_inv_smul_lt_one_iff, hz,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : D)), map_mul]
    have hrest : ∏ δ ∈ Finset.univ.erase (1 : D), (δ : L ≃ₐ[K] L) y ∈ σ⁻¹ • W :=
      prod_mem fun δ _ => mem_of_isIntegral (hcomap σ⁻¹) (hδi δ)
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (((σ⁻¹ • W).valuation_le_one_iff _).2 hrest))
      (hy2 σ⁻¹ hσ')
theorem isEtaleGenerator_decompositionField {W : ValuationSubring L} {z : L}
    (hzD : z ∈ fixedField (W.decompositionSubgroup K))
    (hz1 : W.valuation (z - 1) < 1)
    (hzσ : ∀ σ : L ≃ₐ[K] L, σ ∉ W.decompositionSubgroup K → W.valuation (σ z) < 1) :
    z ∈ W ∧ K⟮z⟯ = fixedField (W.decompositionSubgroup K) ∧
      W.valuation (aeval z (derivative (minpoly K z))) = 1 := by
  classical
  set D := W.decompositionSubgroup K with hD
  have hzv : W.valuation z = 1 := by
    have : z = (z - 1) + 1 := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ (by rwa [map_one]), map_one]
  have hne : ∀ σ : L ≃ₐ[K] L, σ ∉ D → σ z ≠ z := fun σ hσ h => by
    have := hzσ σ hσ
    rw [h, hzv] at this
    exact lt_irrefl _ this
  have hdiff : ∀ σ : L ≃ₐ[K] L, σ ∉ D → W.valuation (z - σ z) = 1 := by
    intro σ hσ
    have hsmall : W.valuation (z - 1 - σ z) < W.valuation (1 : L) := by
      rw [map_one]
      exact (Valuation.map_sub _ _ _).trans_lt (max_lt hz1 (hzσ σ hσ))
    have : z - σ z = (z - 1 - σ z) + 1 := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ hsmall, map_one]
  refine ⟨(W.valuation_le_one_iff z).1 hzv.le, ?_, ?_⟩
  · refine le_antisymm (adjoin_simple_le_iff.2 hzD) ?_
    rw [← IsGalois.fixedField_fixingSubgroup K⟮z⟯]
    refine IntermediateField.fixedField_le fun σ hσ => ?_
    by_contra hσD
    exact hne σ hσD (hσ ⟨z, mem_adjoin_simple_self K z⟩)
  · have hzint : IsIntegral K z := Algebra.IsIntegral.isIntegral z
    set Q := (minpoly K z).map (algebraMap K L) with hQ
    have hQs : Q.Splits := Normal.splits inferInstance z
    have hQm : Q.Monic := (minpoly.monic hzint).map _
    have hQ0 : Q ≠ 0 := hQm.ne_zero
    have hzQ : z ∈ Q.roots := by
      rw [mem_roots hQ0, IsRoot, hQ, eval_map_algebraMap, minpoly.aeval]
    have hnd : Q.roots.Nodup :=
      (nodup_aroots_iff_of_splits (minpoly.ne_zero hzint) hQs).2
        (Algebra.IsSeparable.isSeparable K z)
    have hder : aeval z (derivative (minpoly K z)) = eval z (derivative Q) := by
      rw [hQ, derivative_map, eval_map_algebraMap]
    rw [hder, hQs.eval_root_derivative hQm hzQ, map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun x hx => ?_
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨hbz, hbQ⟩ := hnd.mem_erase_iff.1 hb
    have hb0 : aeval b (minpoly K z) = 0 := by
      rw [mem_roots hQ0, IsRoot, hQ, eval_map_algebraMap] at hbQ
      exact hbQ
    obtain ⟨σ, hσ⟩ := (isConjRoot_of_aeval_eq_zero hzint hb0).symm.exists_algEquiv
    have hσD : σ ∉ D := fun h => hbz (by rw [← hσ]; exact (mem_fixedField_iff _ _).1 hzD σ h)
    rw [Function.comp_apply, ← hσ]
    exact hdiff σ hσD
end Galois
end Singularity
end

-- Singularity.Valuation.T1HenselInvariance
section
namespace Singularity
open Polynomial IsLocalRing IntermediateField
section Values
variable {K L : Type*} [Field K] [Field L]
theorem valuation_eval_sub_eval_le_of_coeff_mem (W : ValuationSubring L) (g : L[X])
    (hg : ∀ i, g.coeff i ∈ W) {x y : L} (hx : x ∈ W) (hy : y ∈ W) :
    W.valuation (g.eval x - g.eval y) ≤ W.valuation (x - y) := by
  obtain ⟨q, hq⟩ : g ∈ lifts (algebraMap W L) :=
    (lifts_iff_coeff_lifts g).2 fun n => ⟨⟨_, hg n⟩, rfl⟩
  have ev : ∀ z : W, g.eval (z : L) = ((q.eval z : W) : L) := fun z => by
    rw [← hq, coe_mapRingHom, eval_map]
    exact eval₂_at_apply (algebraMap W L) z
  obtain ⟨s, hs⟩ := evalSubFactor q ⟨x, hx⟩ ⟨y, hy⟩
  have key : g.eval x - g.eval y = (s : L) * (x - y) := by
    have h : ((q.eval ⟨x, hx⟩ - q.eval ⟨y, hy⟩ : W) : L) =
        ((s * (⟨x, hx⟩ - ⟨y, hy⟩) : W) : L) := congrArg Subtype.val hs
    push_cast at h
    rw [show x = ((⟨x, hx⟩ : W) : L) from rfl, show y = ((⟨y, hy⟩ : W) : L) from rfl, ev, ev]
    exact h
  rw [key, map_mul]
  exact mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 s.2)
end Values
section Galois
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
theorem decompositionSubgroup_eq_top_of_henselian (W : ValuationSubring L)
    [hH : HenselianLocalRing (W.comap (algebraMap K L))] : W.decompositionSubgroup K = ⊤ := by
  classical
  set A := W.comap (algebraMap K L) with hA
  by_contra hne
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ, σ ∉ W.decompositionSubgroup K := by
    by_contra h
    push Not at h
    exact hne (eq_top_iff.2 fun σ _ => h σ)
  obtain ⟨z, hzD, hc, hz1, hzσ⟩ := exists_mem_fixedField_decompositionSubgroup (K := K) W
  obtain ⟨hzW, -, hd⟩ := isEtaleGenerator_decompositionField hzD hz1 hzσ
  have hzi : IsIntegral K z := Algebra.IsIntegral.isIntegral z
  set P := minpoly K z with hP
  obtain ⟨Q, hQmap, -, hQmon⟩ := lifts_and_degree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := algebraMap A K) P).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) (minpoly.monic hzi)
  have hQev : ∀ (R : A[X]) (b : A), ((R.eval b : A) : K) = (R.map (algebraMap A K)).eval (b : K) :=
    fun R b => (eval₂_at_apply (algebraMap A K) b).symm.trans (by rw [eval_map]; rfl)
  set PL := P.map (algebraMap K L) with hPL
  have hPLc : ∀ i, PL.coeff i ∈ W := fun i => by rw [hPL, coeff_map]; exact hc i
  have hdPLc : ∀ i, (derivative PL).coeff i ∈ W := fun i => by
    rw [coeff_derivative]
    exact mul_mem (hPLc _) (add_mem (natCast_mem W i) (one_mem W))
  have hmapK : ∀ (R : K[X]) (b : K), algebraMap K L (R.eval b) =
      (R.map (algebraMap K L)).eval (algebraMap K L b) := fun R b => by
    rw [eval_map, eval₂_at_apply]
  have h1W : (1 : L) ∈ W := one_mem W
  have hz1' : W.valuation (1 - z) < 1 := by rwa [Valuation.map_sub_swap]
  have hPz : PL.eval z = 0 := by rw [hPL, eval_map_algebraMap, minpoly.aeval]
  have h1 : Q.eval 1 ∈ maximalIdeal A := by
    rw [ValuationSubring.valuation_lt_one_iff, valuation_comap_lt_one_iff, hQev, hQmap,
      Subring.coe_one, hmapK, map_one, ← sub_zero (PL.eval 1), ← hPz]
    exact (valuation_eval_sub_eval_le_of_coeff_mem W PL hPLc h1W hzW).trans_lt hz1'
  have hu : IsUnit (Q.derivative.eval 1) := by
    rw [ValuationSubring.valuation_eq_one_iff, valuation_comap_eq_one_iff, hQev, ← derivative_map,
      hQmap, Subring.coe_one, hmapK, map_one, ← derivative_map]
    have hdz : W.valuation ((derivative PL).eval z) = 1 := by
      rw [hPL, derivative_map, eval_map_algebraMap]
      exact hd
    have hsmall : W.valuation ((derivative PL).eval 1 - (derivative PL).eval z) <
        W.valuation ((derivative PL).eval z) := by
      rw [hdz]
      exact (valuation_eval_sub_eval_le_of_coeff_mem W _ hdPLc h1W hzW).trans_lt hz1'
    have e : (derivative PL).eval 1 =
        (derivative PL).eval z + ((derivative PL).eval 1 - (derivative PL).eval z) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ hsmall, hdz]
  obtain ⟨a, ha, -⟩ := hH.is_henselian Q hQmon 1 h1 hu
  have hPa : P.IsRoot (a : K) := by
    rw [IsRoot, ← hQmap, ← hQev, ha.eq_zero]
    rfl
  have hdeg : P.natDegree = 1 :=
    natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root (minpoly.irreducible hzi) hPa)
  obtain ⟨b, rfl⟩ := minpoly.natDegree_eq_one_iff.1 hdeg
  have hzv : W.valuation (algebraMap K L b) = 1 := by
    have e : algebraMap K L b = 1 + (algebraMap K L b - 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have := hzσ σ₀ hσ₀
  rw [AlgEquiv.commutes, hzv] at this
  exact lt_irrefl _ this
variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
theorem valuation_apply_eq_of_henselian (v : Valuation L Γ₀)
    [HenselianLocalRing (v.valuationSubring.comap (algebraMap K L))] (σ : L ≃ₐ[K] L) (x : L) :
    v (σ x) = v x := by
  have hσ : σ ∈ v.valuationSubring.decompositionSubgroup K := by
    rw [decompositionSubgroup_eq_top_of_henselian]
    exact Subgroup.mem_top σ
  have hmem : ∀ y, v (σ y) ≤ 1 ↔ v y ≤ 1 := fun y =>
    apply_mem_iff_of_mem_decompositionSubgroup hσ y
  have hle : ∀ a b : L, v (σ a) ≤ v (σ b) ↔ v a ≤ v b := by
    intro a b
    by_cases hb : b = 0
    · subst hb
      simp only [map_zero, le_zero_iff, Valuation.zero_iff, EmbeddingLike.map_eq_zero_iff]
    · have hσb : σ b ≠ 0 := (map_ne_zero_iff σ σ.injective).2 hb
      have h1 : 0 < v (σ b) := zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 hσb)
      have h2 : 0 < v b := zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 hb)
      rw [← div_le_one₀ h1, ← div_le_one₀ h2, ← map_div₀ v, ← map_div₀ v, ← map_div₀ σ, hmem]
  have hlt : ∀ a b : L, v (σ a) < v (σ b) ↔ v a < v b := fun a b => by
    simp only [← not_le, hle]
  obtain ⟨n, hn, hpow⟩ := (isOfFinOrder_of_finite σ).exists_pow_eq_one
  have hstep : ∀ k : ℕ, (σ ^ (k + 1)) x = σ ((σ ^ k) x) := fun k => by
    rw [pow_succ', AlgEquiv.mul_apply]
  have hfix : (σ ^ n) x = x := by rw [hpow, AlgEquiv.one_apply]
  rcases lt_trichotomy (v (σ x)) (v x) with h | h | h
  · have hanti : StrictAnti fun k : ℕ => v ((σ ^ k) x) := by
      refine strictAnti_nat_of_succ_lt fun k => ?_
      induction k with
      | zero => simpa using h
      | succ k ih =>
        simp only [hstep] at ih ⊢
        exact (hlt _ _).2 ih
    have := hanti hn
    simp only [hfix, pow_zero, AlgEquiv.one_apply] at this
    exact absurd this (lt_irrefl _)
  · exact h
  · have hmono : StrictMono fun k : ℕ => v ((σ ^ k) x) := by
      refine strictMono_nat_of_lt_succ fun k => ?_
      induction k with
      | zero => simpa using h
      | succ k ih =>
        simp only [hstep] at ih ⊢
        exact (hlt _ _).2 ih
    have := hmono hn
    simp only [hfix, pow_zero, AlgEquiv.one_apply] at this
    exact absurd this (lt_irrefl _)
end Galois
section Conjugates
variable {E Ω Γ₀ : Type*} [Field E] [Field Ω] [Algebra E Ω] [LinearOrderedCommGroupWithZero Γ₀]
theorem valuation_aeval_eq_of_isConjRoot (w : Valuation Ω Γ₀)
    [HenselianLocalRing (w.valuationSubring.comap (algebraMap E Ω))] {x x' : Ω}
    (hx : IsSeparable E x) (hsp : ((minpoly E x).map (algebraMap E Ω)).Splits)
    (h : IsConjRoot E x x') (p : E[X]) : w (aeval x' p) = w (aeval x p) := by
  classical
  set q := minpoly E x
  set M := adjoin E (q.rootSet Ω) with hM
  have : q.IsSplittingField E M := adjoin_rootSet_isSplittingField hsp
  have : FiniteDimensional E M := IsSplittingField.finiteDimensional M q
  have : IsGalois E M := IsGalois.of_separable_splitting_field (p := q) hx
  have hq0 : q ≠ 0 := minpoly.ne_zero hx.isIntegral
  have hxM : x ∈ M := subset_adjoin E _ ((mem_rootSet_of_ne hq0).2 (minpoly.aeval E x))
  have hx'M : x' ∈ M := subset_adjoin E _ ((mem_rootSet_of_ne hq0).2 h.aeval_eq_zero)
  set xM : M := ⟨x, hxM⟩
  set x'M : M := ⟨x', hx'M⟩
  have hconj : IsConjRoot E xM x'M :=
    (isConjRoot_algHom_iff_of_injective (f := M.val) M.val.injective).1 h
  obtain ⟨σ, hσ⟩ := hconj.exists_algEquiv
  set vM : Valuation M Γ₀ := w.comap (algebraMap M Ω)
  have : HenselianLocalRing (vM.valuationSubring.comap (algebraMap E M)) := by
    have e : vM.valuationSubring.comap (algebraMap E M) =
        w.valuationSubring.comap (algebraMap E Ω) := by
      ext c
      simp only [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff, vM,
        Valuation.comap_apply, ← IsScalarTower.algebraMap_apply]
    rw [e]
    infer_instance
  have key := valuation_apply_eq_of_henselian vM σ (aeval x'M p)
  rw [← aeval_algHom_apply, hσ] at key
  simp only [vM, Valuation.comap_apply, ← aeval_algebraMap_apply] at key
  exact key.symm
end Conjugates
end Singularity
end

-- Singularity.Valuation.T1SwapHensel
section
namespace Singularity
open Polynomial IntermediateField Finset
section Swap
variable {E Ω Γ₀ : Type*} [Field E] [Field Ω] [Algebra E Ω] [LinearOrderedCommGroupWithZero Γ₀]
theorem isSeparable_of_aeval_eq_algebraMap (g : E[X]) {t : Ω} {c : E}
    (hc : aeval t g = algebraMap E Ω c) (hB : aeval t (derivative g) ≠ 0) : IsSeparable E t := by
  set G := g - C c with hG
  have hGt : aeval t G = 0 := by rw [hG, map_sub, aeval_C, hc, sub_self]
  have hdG : derivative G = derivative g := by rw [hG, derivative_sub, derivative_C, sub_zero]
  have hG0 : G ≠ 0 := by
    intro h0
    apply hB
    rw [← hdG, h0, derivative_zero, map_zero]
  have hint : IsIntegral E t := (isAlgebraic_iff_isIntegral).1 ⟨G, hG0, hGt⟩
  obtain ⟨q, hq⟩ := minpoly.dvd E t hGt
  have hd : aeval t (derivative (minpoly E t)) ≠ 0 := by
    intro h0
    apply hB
    rw [← hdG, hq, derivative_mul, map_add, map_mul, map_mul, h0, minpoly.aeval, zero_mul,
      zero_mul, add_zero]
  exact (separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 fun h0 =>
    hd (by rw [h0, map_zero])
end Swap
section Henselization
variable {K Ω Γ₀ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₀]
def IsHenselianIn (w : Valuation Ω Γ₀) (E : IntermediateField K Ω) : Prop :=
  HenselianLocalRing (w.valuationSubring.comap (algebraMap E Ω))
structure IsHenselizationIn (w : Valuation Ω Γ₀) (F H : IntermediateField K Ω) : Prop where
  le : F ≤ H
  isHenselianIn : IsHenselianIn w H
  le_of_isHenselianIn : ∀ E : IntermediateField K Ω, IsHenselianIn w E → F ≤ E → H ≤ E
variable [IsAlgClosed Ω]
end Henselization
end Singularity
end

-- Singularity.Valuation.T1HenselExtension
section
namespace Singularity
open Polynomial IntermediateField IsLocalRing
section Conjugates
variable {E Ω : Type*} [Field E] [Field Ω] [Algebra E Ω]
theorem valuation_eq_of_isConjRoot_of_henselian [IsAlgClosed Ω] (W : ValuationSubring Ω)
    [HenselianLocalRing (W.comap (algebraMap E Ω))] {x x' : Ω} (hx : IsIntegral E x)
    (h : IsConjRoot E x x') : W.valuation x' = W.valuation x := by
  obtain ⟨q, hq⟩ := ExpChar.exists E
  obtain ⟨g, hgs, n, hgn⟩ := (minpoly.irreducible hx).hasSeparableContraction q
  set y := x ^ q ^ n with hy
  set y' := x' ^ q ^ n with hy'
  have hgy : aeval y g = 0 := by rw [← expand_aeval, hgn, minpoly.aeval]
  have hyi : IsIntegral E y := isAlgebraic_iff_isIntegral.1 ⟨g, hgs.ne_zero, hgy⟩
  have hys : IsSeparable E y := hgs.of_dvd (minpoly.dvd E y hgy)
  have hconj : IsConjRoot E y y' := by
    refine isConjRoot_of_aeval_eq_zero hyi ?_
    have h0 : aeval x (expand E (q ^ n) (minpoly E y)) = 0 := by
      rw [expand_aeval, minpoly.aeval]
    obtain ⟨r, hr⟩ := minpoly.dvd E x h0
    rw [hy', ← expand_aeval, hr, map_mul, h.aeval_eq_zero, zero_mul]
  have : HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap E Ω)) := by
    rw [ValuationSubring.valuationSubring_valuation]
    infer_instance
  have key := valuation_aeval_eq_of_isConjRoot W.valuation hys (IsAlgClosed.splits _) hconj X
  simp only [aeval_X, hy, hy', map_pow] at key
  exact pow_left_injective (expChar_pow_pos E q n).ne' key
end Conjugates
section Hensel
variable {E Ω : Type*} [Field E] [Field Ω] [Algebra E Ω]
theorem henselianLocalRing_of_valuation_lt_one [IsAlgClosed Ω] (W : ValuationSubring Ω)
    (h : ∀ x x' : Ω, IsSeparable E x → IsConjRoot E x x' → ∀ c : E,
      W.valuation (x - algebraMap E Ω c) < 1 → W.valuation (x' - algebraMap E Ω c) < 1) :
    HenselianLocalRing (W.comap (algebraMap E Ω)) :=
  { (inferInstance : IsLocalRing (W.comap (algebraMap E Ω))) with
    is_henselian := by
      intro g hg a₀ h₁ h₂
      set φ : W.comap (algebraMap E Ω) →+* Ω :=
        (algebraMap E Ω).comp (algebraMap (W.comap (algebraMap E Ω)) E) with hφ
      have hφW : ∀ a : W.comap (algebraMap E Ω), φ a ∈ W := fun a => a.2
      have hlt : ∀ a : W.comap (algebraMap E Ω),
          a ∈ maximalIdeal (W.comap (algebraMap E Ω)) ↔ W.valuation (φ a) < 1 := fun a => by
        rw [ValuationSubring.valuation_lt_one_iff, valuation_comap_lt_one_iff]
        rfl
      have heq : ∀ a : W.comap (algebraMap E Ω), IsUnit a ↔ W.valuation (φ a) = 1 := fun a => by
        rw [ValuationSubring.valuation_eq_one_iff, valuation_comap_eq_one_iff]
        rfl
      set G := g.map φ with hG
      have hGev : ∀ (P : (W.comap (algebraMap E Ω))[X]) (a : W.comap (algebraMap E Ω)),
          (P.map φ).eval (φ a) = φ (P.eval a) := fun P a => by
        rw [eval_map, eval₂_at_apply]
      have hGc : ∀ i, G.coeff i ∈ W := fun i => by rw [hG, coeff_map]; exact hφW _
      have hdGc : ∀ i, (derivative G).coeff i ∈ W := fun i => by
        rw [coeff_derivative]
        exact mul_mem (hGc _) (add_mem (natCast_mem W i) (one_mem W))
      have hGm : G.Monic := hg.map φ
      obtain ⟨α, hαr, hαlt⟩ : ∃ α ∈ G.roots, W.valuation (φ a₀ - α) < 1 := by
        by_contra hcon
        push Not at hcon
        have h1 : 1 ≤ W.valuation (G.eval (φ a₀)) := by
          rw [(IsAlgClosed.splits G).eval_eq_prod_roots_of_monic hGm, map_multiset_prod]
          refine Multiset.one_le_prod_of_one_le fun x hx => ?_
          obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
          obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hy
          exact hcon β hβ
        rw [hG, hGev] at h1
        exact absurd h1 (not_le.2 ((hlt _).1 h₁))
      have hα0 : G.eval α = 0 := (isRoot_of_mem_roots hαr)
      have hαW : α ∈ W := by
        have e : α = φ a₀ - (φ a₀ - α) := by ring
        rw [e]
        exact sub_mem (hφW a₀) ((W.valuation_le_one_iff _).1 hαlt.le)
      have hd₀ : W.valuation ((derivative G).eval (φ a₀)) = 1 := by
        rw [hG, derivative_map, hGev, ← heq]
        exact h₂
      have hdα : W.valuation ((derivative G).eval α) = 1 := by
        have hsmall : W.valuation ((derivative G).eval α - (derivative G).eval (φ a₀)) <
            W.valuation ((derivative G).eval (φ a₀)) := by
          rw [hd₀]
          refine (valuation_eval_sub_eval_le_of_coeff_mem W _ hdGc hαW (hφW a₀)).trans_lt ?_
          rwa [Valuation.map_sub_swap]
        have e : (derivative G).eval α =
            (derivative G).eval (φ a₀) + ((derivative G).eval α - (derivative G).eval (φ a₀)) := by
          ring
        rw [e, Valuation.map_add_eq_of_lt_left _ hsmall, hd₀]
      set gE := g.map (algebraMap (W.comap (algebraMap E Ω)) E) with hgE
      have hgEv : ∀ x : Ω, aeval x gE = G.eval x := fun x => by
        rw [aeval_def, hgE, eval₂_map, hG, eval_map]
      have hgEd : ∀ x : Ω, aeval x (derivative gE) = (derivative G).eval x := fun x => by
        rw [aeval_def, hgE, derivative_map, eval₂_map, hG, derivative_map, eval_map]
      have hsep : IsSeparable E α := by
        refine isSeparable_of_aeval_eq_algebraMap gE (c := 0) (by rw [hgEv, map_zero, hα0]) ?_
        rw [hgEd]
        intro h0
        rw [h0, map_zero] at hdα
        exact zero_ne_one hdα
      have hαE : α ∈ Set.range (algebraMap E Ω) := by
        by_contra hnot
        have hbot : α ∉ (⊥ : Subalgebra E Ω) := fun hmem => hnot (Algebra.mem_bot.1 hmem)
        obtain ⟨α', hne, hconj⟩ :=
          (notMem_iff_exists_ne_and_isConjRoot hsep (IsAlgClosed.splits _)).1 hbot
        have hα'lt : W.valuation (α' - φ a₀) < 1 :=
          h α α' hsep hconj (a₀ : E) (by rw [Valuation.map_sub_swap]; exact hαlt)
        have hα'0 : G.eval α' = 0 := by
          obtain ⟨r, hr⟩ := minpoly.dvd E α (by rw [hgEv]; exact hα0)
          rw [← hgEv, hr, map_mul, hconj.aeval_eq_zero, zero_mul]
        set z := α' - α with hz
        have hzlt : W.valuation z < 1 := by
          have e : z = (α' - φ a₀) - (α - φ a₀) := by rw [hz]; ring
          rw [e]
          refine (Valuation.map_sub _ _ _).trans_lt (max_lt hα'lt ?_)
          rwa [Valuation.map_sub_swap]
        have hzW : z ∈ W := (W.valuation_le_one_iff _).1 hzlt.le
        have hz0 : z ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
        obtain ⟨GW, hGW⟩ := (mem_lifts (f := algebraMap W Ω) G).1
          ((lifts_iff_coeff_lifts G).2 fun n => ⟨⟨_, hGc n⟩, rfl⟩)
        have ev : ∀ (P : W[X]) (c : W),
            algebraMap W Ω (P.eval c) = (P.map (algebraMap W Ω)).eval (algebraMap W Ω c) :=
          fun P c => by rw [eval_map, eval₂_at_apply]
        obtain ⟨k, hk⟩ := binomExpansion GW ⟨α, hαW⟩ ⟨z, hzW⟩
        have hk' := congrArg (algebraMap W Ω) hk
        simp only [map_add, map_mul, map_pow, ev] at hk'
        rw [← derivative_map, hGW] at hk'
        have hα1 : algebraMap W Ω ⟨α, hαW⟩ = α := rfl
        have hz1 : algebraMap W Ω ⟨z, hzW⟩ = z := rfl
        rw [hα1, hz1] at hk'
        have hα' : α + z = α' := by rw [hz]; ring
        rw [hα', hα'0, hα0, zero_add] at hk'
        have hkz : (derivative G).eval α = -(algebraMap W Ω k * z) := by
          apply mul_right_cancel₀ hz0
          linear_combination -hk'
        have hle : W.valuation ((derivative G).eval α) < 1 := by
          rw [hkz, Valuation.map_neg, map_mul]
          exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 k.2)).trans_lt hzlt
        rw [hdα] at hle
        exact lt_irrefl _ hle
      obtain ⟨e, he⟩ := hαE
      have heA : e ∈ (W.comap (algebraMap E Ω)) := by
        rw [ValuationSubring.mem_comap, he]
        exact hαW
      refine ⟨⟨e, heA⟩, ?_, ?_⟩
      · have h0 : φ (g.eval ⟨e, heA⟩) = 0 := by
          rw [← hGev, ← hG]
          change G.eval (algebraMap E Ω e) = 0
          rw [he, hα0]
        have h0' : ((g.eval ⟨e, heA⟩ : W.comap (algebraMap E Ω)) : E) = 0 :=
          (map_eq_zero_iff _ (algebraMap E Ω).injective).1 h0
        exact Subtype.ext h0'
      · rw [hlt, map_sub]
        change W.valuation (algebraMap E Ω e - φ a₀) < 1
        rw [he, Valuation.map_sub_swap]
        exact hαlt }
end Hensel
section Extension
variable {E F Ω : Type*} [Field E] [Field F] [Field Ω] [Algebra E F] [Algebra F Ω] [Algebra E Ω]
  [IsScalarTower E F Ω]
theorem henselianLocalRing_of_isAlgebraic [IsAlgClosed Ω] (W : ValuationSubring Ω)
    [Algebra.IsAlgebraic E F] [HenselianLocalRing (W.comap (algebraMap E Ω))] :
    HenselianLocalRing (W.comap (algebraMap F Ω)) := by
  refine henselianLocalRing_of_valuation_lt_one W fun x x' hx h c hc => ?_
  have hxE : IsIntegral E x := isIntegral_trans x hx.isIntegral
  have hcE : IsIntegral E (algebraMap F Ω c) := (Algebra.IsIntegral.isIntegral c).algebraMap
  have hi : IsIntegral E (x - algebraMap F Ω c) := hxE.sub hcE
  have h' : IsConjRoot E (x - algebraMap F Ω c) (x' - algebraMap F Ω c) :=
    (h.sub_algebraMap c).of_isScalarTower hi
  rwa [valuation_eq_of_isConjRoot_of_henselian W hi h']
end Extension
end Singularity
end

-- Singularity.Valuation.DefectlessOfAlgMaxFinite
section
open Polynomial Module IntermediateField
namespace Singularity
namespace DefectlessOfAlgMaxFinite
open UnionLevels
section Degree
variable {Ω : Type*} [Field Ω]
theorem le_toSubfield {A : Subfield Ω} (M : IntermediateField A Ω) : A ≤ M.toSubfield :=
  fun x hx => M.algebraMap_mem ⟨x, hx⟩
theorem relfinrank_toSubfield {A : Subfield Ω} (M : IntermediateField A Ω) :
    A.relfinrank M.toSubfield = finrank A M := by
  rw [Subfield.relfinrank_eq_finrank_of_le (le_toSubfield M)]
  have h : Subfield.extendScalars (le_toSubfield M) = M :=
    IntermediateField.toSubfield_injective (Subfield.extendScalars_toSubfield _)
  rw [h]
structure DegreeBound (e : Subfield Ω → Subfield Ω → ℕ) : Prop where
  mul : ∀ {A B C : Subfield Ω}, A ≤ B → B ≤ C → e A C = e A B * e B C
  le : ∀ {A B : Subfield Ω}, A ≤ B → A.relfinrank B ≠ 0 → e A B ≤ A.relfinrank B
  ne_zero : ∀ {A B : Subfield Ω}, A ≤ B → A.relfinrank B ≠ 0 → e A B ≠ 0
variable {e : Subfield Ω → Subfield Ω → ℕ}
theorem DegreeBound.eq_one (hd : DegreeBound e) (A : Subfield Ω) : e A A = 1 := by
  have h1 := hd.le (le_refl A) (by rw [Subfield.relfinrank_self]; exact one_ne_zero)
  have h2 := hd.ne_zero (le_refl A) (by rw [Subfield.relfinrank_self]; exact one_ne_zero)
  rw [Subfield.relfinrank_self] at h1
  omega
theorem DegreeBound.eq_trans (hd : DegreeBound e) {A B C : Subfield Ω} (hAB : A ≤ B) (hBC : B ≤ C)
    (h1 : e A B = A.relfinrank B) (h2 : e B C = B.relfinrank C) : e A C = A.relfinrank C := by
  rw [hd.mul hAB hBC, h1, h2, Subfield.relfinrank_mul_relfinrank hAB hBC]
theorem DegreeBound.eq_of_le (hd : DegreeBound e) {A B C : Subfield Ω} (hAB : A ≤ B) (hBC : B ≤ C)
    (hfin : A.relfinrank C ≠ 0) (h : e A C = A.relfinrank C) :
    e A B = A.relfinrank B ∧ e B C = B.relfinrank C := by
  have htow := Subfield.relfinrank_mul_relfinrank hAB hBC
  have hn1 : A.relfinrank B ≠ 0 := fun h0 => hfin (by rw [← htow, h0, zero_mul])
  have hn2 : B.relfinrank C ≠ 0 := fun h0 => hfin (by rw [← htow, h0, mul_zero])
  have he1 := hd.le hAB hn1
  have he2 := hd.le hBC hn2
  have hz1 := hd.ne_zero hAB hn1
  have hz2 := hd.ne_zero hBC hn2
  rw [hd.mul hAB hBC, ← htow] at h
  constructor
  · by_contra hne
    have hlt : e A B < A.relfinrank B := lt_of_le_of_ne he1 hne
    have : e A B * e B C < A.relfinrank B * B.relfinrank C :=
      Nat.mul_lt_mul_of_lt_of_le hlt he2 (Nat.pos_of_ne_zero hn2)
    omega
  · by_contra hne
    have hlt : e B C < B.relfinrank C := lt_of_le_of_ne he2 hne
    have : e A B * e B C < A.relfinrank B * B.relfinrank C :=
      Nat.mul_lt_mul_of_le_of_lt he1 hlt (Nat.pos_of_ne_zero hn1)
    omega
variable (e) in
structure PrimeStep (P : Subfield Ω → Prop) : Prop where
  closed : ∀ {A B : Subfield Ω}, P A → A ≤ B → A.relfinrank B ≠ 0 → P B
  prime : ∀ {A B : Subfield Ω}, P A → A ≤ B → (A.relfinrank B).Prime → e A B = A.relfinrank B
variable {P : Subfield Ω → Prop}
section Galois
variable {A : Subfield Ω} (M : IntermediateField A Ω)
noncomputable def fixSub (H : Subgroup (M ≃ₐ[A] M)) : Subfield Ω :=
  ((fixedField H).map M.val).toSubfield
theorem le_fixSub (H : Subgroup (M ≃ₐ[A] M)) : A ≤ fixSub M H :=
  le_toSubfield _
theorem fixSub_le (H : Subgroup (M ≃ₐ[A] M)) : fixSub M H ≤ M.toSubfield := by
  rintro _ ⟨y, -, rfl⟩
  exact y.2
theorem fixSub_anti {H H' : Subgroup (M ≃ₐ[A] M)} (h : H ≤ H') : fixSub M H' ≤ fixSub M H := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, fixedField_le h hy, rfl⟩
theorem relfinrank_fixSub [FiniteDimensional A M] (H : Subgroup (M ≃ₐ[A] M)) :
    (fixSub M H).relfinrank M.toSubfield = Nat.card H := by
  have h1 : (fixSub M H).relfinrank M.toSubfield =
      IntermediateField.relfinrank ((fixedField H).map M.val) ((⊤ : IntermediateField A M).map
        M.val) := by
    rw [IntermediateField.relfinrank]
    congr 1
    rw [← IntermediateField.lift, IntermediateField.lift_top]
  rw [h1, IntermediateField.relfinrank_map_map, IntermediateField.relfinrank_top_right,
    finrank_fixedField_eq_card]
theorem fixSub_bot : fixSub M ⊥ = M.toSubfield := by
  rw [fixSub, fixedField_bot, ← IntermediateField.lift, IntermediateField.lift_top]
theorem exists_subgroup_eq_pow (hd : DegreeBound e) (hP : PrimeStep e P) (hA : P A)
    [FiniteDimensional A M] (q : ℕ) [hq : Fact q.Prime] (j : ℕ)
    (hj : q ^ j ∣ Nat.card (M ≃ₐ[A] M)) :
    ∃ H : Subgroup (M ≃ₐ[A] M), Nat.card H = q ^ j ∧ e (fixSub M H) M.toSubfield = q ^ j := by
  have hAM : A.relfinrank M.toSubfield ≠ 0 := by
    rw [relfinrank_toSubfield]
    exact Module.finrank_pos.ne'
  induction j with
  | zero =>
    refine ⟨⊥, by simp, ?_⟩
    rw [fixSub_bot, hd.eq_one, pow_zero]
  | succ j ih =>
    obtain ⟨H, hH, he⟩ := ih ((pow_dvd_pow q (Nat.le_succ j)).trans hj)
    obtain ⟨K, hK, hHK⟩ := Sylow.exists_subgroup_card_pow_succ hj hH
    have hKH := fixSub_anti M hHK
    have hHM := fixSub_le M H
    have htow := Subfield.relfinrank_mul_relfinrank hKH hHM
    rw [relfinrank_fixSub, relfinrank_fixSub, hK, hH, pow_succ] at htow
    have hstep : (fixSub M K).relfinrank (fixSub M H) = q := by
      have hpos : 0 < q ^ j := pow_pos hq.out.pos j
      have := htow.symm
      rw [mul_comm (q ^ j) q] at this
      exact Nat.eq_of_mul_eq_mul_right hpos this.symm
    have hPK : P (fixSub M K) := by
      refine hP.closed hA (le_fixSub M K) ?_
      intro h0
      apply hAM
      rw [← Subfield.relfinrank_mul_relfinrank (le_fixSub M K) (fixSub_le M K), h0, zero_mul]
    have heK := hP.prime hPK hKH (by rw [hstep]; exact hq.out)
    refine ⟨K, hK, ?_⟩
    rw [hd.mul hKH hHM, heK, hstep, he, pow_succ, mul_comm]
theorem eq_relfinrank_of_isGalois (hd : DegreeBound e) (hP : PrimeStep e P) (hA : P A)
    [FiniteDimensional A M] [IsGalois A M] :
    e A M.toSubfield = A.relfinrank M.toSubfield := by
  have hn : A.relfinrank M.toSubfield = Nat.card (M ≃ₐ[A] M) := by
    rw [relfinrank_toSubfield, IsGalois.card_aut_eq_finrank]
  have hn0 : A.relfinrank M.toSubfield ≠ 0 := by
    rw [relfinrank_toSubfield]
    exact Module.finrank_pos.ne'
  have hle := hd.le (le_toSubfield M) hn0
  have he0 := hd.ne_zero (le_toSubfield M) hn0
  have hdvd : A.relfinrank M.toSubfield ∣ e A M.toSubfield := by
    refine (Nat.factorization_prime_le_iff_dvd hn0 he0).1 fun q hq => ?_
    have : Fact q.Prime := ⟨hq⟩
    set a := (A.relfinrank M.toSubfield).factorization q
    have hqa : q ^ a ∣ Nat.card (M ≃ₐ[A] M) := hn ▸ Nat.ordProj_dvd _ q
    obtain ⟨H, -, he⟩ := exists_subgroup_eq_pow M hd hP hA q a hqa
    rw [← hq.pow_dvd_iff_le_factorization he0, hd.mul (le_fixSub M H) (fixSub_le M H), he]
    exact Dvd.intro_left _ rfl
  exact le_antisymm hle (Nat.le_of_dvd (Nat.pos_of_ne_zero he0) hdvd)
end Galois
section Inseparable
theorem eq_relfinrank_of_pow_mem (hd : DegreeBound e) (hP : PrimeStep e P) (q : ℕ)
    [ExpChar Ω q] (n : ℕ) :
    ∀ {A B : Subfield Ω}, P A → A ≤ B → A.relfinrank B = n → n ≠ 0 →
      (∀ x ∈ B, ∃ k : ℕ, x ^ q ^ k ∈ A) → e A B = A.relfinrank B := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B hA hAB hn hn0 hpow
  by_cases hBA : B ≤ A
  · have hAB' : A = B := le_antisymm hAB hBA
    subst hAB'
    rw [hd.eq_one, Subfield.relfinrank_self]
  obtain ⟨y, hyB, hyA⟩ := Set.not_subset.1 hBA
  have hex : ∃ k : ℕ, y ^ q ^ k ∈ A := hpow y hyB
  set k₀ := Nat.find hex with hk₀
  have hk₀0 : k₀ ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [← hk₀, h0, pow_zero, pow_one] at this
    exact hyA this
  set x := y ^ q ^ (k₀ - 1) with hx
  have hxA : x ∉ A := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk₀0) one_pos)
  have hxq : x ^ q ∈ A := by
    have := Nat.find_spec hex
    rw [← hk₀] at this
    rw [hx, ← pow_mul, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk₀0)]
    exact this
  have hxB : x ∈ B := B.pow_mem hyB _
  have hq1 : q ≠ 1 := by
    rintro rfl
    rw [pow_one] at hxq
    exact hxA hxq
  have hqp : q.Prime := (expChar_is_prime_or_one Ω q).resolve_right hq1
  set a : A := ⟨x ^ q, hxq⟩
  have hirr : Irreducible (X ^ q - C a : A[X]) := by
    refine X_pow_sub_C_irreducible_of_prime hqp fun b hb => hxA ?_
    have hb' : (b : Ω) ^ q = x ^ q := by
      have := congrArg (fun c : A => (c : Ω)) hb
      simpa [a] using this
    have : (b : Ω) = x := frobenius_inj Ω q hb'
    rw [← this]
    exact b.2
  have hmin : minpoly A x = X ^ q - C a := by
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_ (monic_X_pow_sub_C a hqp.ne_zero)).symm
    simp [a, Subfield.algebraMap_ofSubfield]
  have hxint : IsIntegral A x := by
    by_contra hni
    rw [minpoly.eq_zero hni] at hmin
    have := congrArg natDegree hmin
    rw [natDegree_zero, natDegree_X_pow_sub_C] at this
    exact hqp.ne_zero this.symm
  set A₁ := (A⟮x⟯).toSubfield with hA₁
  have hAA₁ : A ≤ A₁ := le_toSubfield _
  have hdeg : A.relfinrank A₁ = q := by
    rw [hA₁, relfinrank_toSubfield, IntermediateField.adjoin.finrank hxint, hmin,
      natDegree_X_pow_sub_C]
  have hA₁B : A₁ ≤ B := by
    have : A⟮x⟯ ≤ Subfield.extendScalars hAB :=
      IntermediateField.adjoin_simple_le_iff.2 hxB
    intro z hz
    exact this hz
  have htow := Subfield.relfinrank_mul_relfinrank hAA₁ hA₁B
  rw [hdeg, hn] at htow
  have hn1 : A₁.relfinrank B ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at htow
    exact hn0 htow.symm
  have hlt : A₁.relfinrank B < n := by
    rw [← htow]
    exact lt_mul_left (Nat.pos_of_ne_zero hn1) hqp.one_lt
  have hPA₁ : P A₁ := hP.closed hA hAA₁ (by rw [hdeg]; exact hqp.ne_zero)
  have h1 : e A A₁ = A.relfinrank A₁ := hP.prime hA hAA₁ (by rw [hdeg]; exact hqp)
  have h2 : e A₁ B = A₁.relfinrank B := by
    refine ih _ hlt hPA₁ hA₁B rfl hn1 fun z hz => ?_
    obtain ⟨k, hk⟩ := hpow z hz
    exact ⟨k, hAA₁ hk⟩
  exact hd.eq_trans hAA₁ hA₁B h1 h2
end Inseparable
section Finite
variable [IsAlgClosed Ω]
theorem eq_relfinrank_of_finite (hd : DegreeBound e) (hP : PrimeStep e P) {A E : Subfield Ω}
    (hA : P A) (hAE : A ≤ E) (hfin : A.relfinrank E ≠ 0) : e A E = A.relfinrank E := by
  classical
  set E' := Subfield.extendScalars hAE with hE'
  have : FiniteDimensional A E' := (relfinrank_ne_zero_iff hAE).1 hfin
  set S := separableClosure A E' with hS
  set S' : IntermediateField A Ω := S.map E'.val with hS'
  have : Algebra.IsSeparable A S' :=
    Algebra.IsSeparable.of_algHom A S (IntermediateField.equivMap S E'.val).symm.toAlgHom
  have : FiniteDimensional A S' :=
    LinearEquiv.finiteDimensional (IntermediateField.equivMap S E'.val).toLinearEquiv
  set M := normalClosure A S' Ω with hM
  have hsplit : ∀ x : S', ((minpoly A x).map (algebraMap A Ω)).Splits := fun x =>
    IsAlgClosed.splits _
  have hnc : IsNormalClosure A S' M :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure hsplit
  have : Normal A M := hnc.normal
  have : Algebra.IsSeparable A M := by
    have hsep : ∀ f : S' →ₐ[A] Ω, Algebra.IsSeparable A f.fieldRange := fun f =>
      Algebra.IsSeparable.of_algHom A S' (AlgEquiv.ofInjectiveField f).symm.toAlgHom
    exact IntermediateField.isSeparable_iSup (t := fun f : S' →ₐ[A] Ω => f.fieldRange)
  have : IsGalois A M := ⟨⟩
  have hMgal := eq_relfinrank_of_isGalois M hd hP hA
  have hSM : S'.toSubfield ≤ M.toSubfield := le_normalClosure S'
  have hAS : A ≤ S'.toSubfield := le_toSubfield S'
  have hMfin : A.relfinrank M.toSubfield ≠ 0 := by
    rw [relfinrank_toSubfield]
    exact Module.finrank_pos.ne'
  have hSgood := (hd.eq_of_le hAS hSM hMfin hMgal).1
  have hSE : S'.toSubfield ≤ E := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have htow := Subfield.relfinrank_mul_relfinrank hAS hSE
  have hSE0 : S'.toSubfield.relfinrank E ≠ 0 := fun h0 => hfin (by rw [← htow, h0, mul_zero])
  obtain ⟨q, hq⟩ := ExpChar.exists A
  have : ExpChar Ω q := expChar_of_injective_algebraMap (algebraMap A Ω).injective q
  have : ExpChar S q := expChar_of_injective_algebraMap (algebraMap A S).injective q
  have : IsPurelyInseparable S E' := separableClosure.isPurelyInseparable A E'
  have hEgood : e S'.toSubfield E = S'.toSubfield.relfinrank E := by
    refine eq_relfinrank_of_pow_mem hd hP q _ (hP.closed hA hAS ?_) hSE rfl hSE0 fun x hx => ?_
    · intro h0
      rw [h0, zero_mul] at htow
      exact hfin htow.symm
    · obtain ⟨k, s, hs⟩ := IsPurelyInseparable.pow_mem S q (⟨x, hx⟩ : E')
      refine ⟨k, ⟨(s : E'), s.2, ?_⟩⟩
      have := congrArg (fun z : E' => (z : Ω)) hs
      simpa using this
  exact hd.eq_trans hAS hSE hSgood hEgood
end Finite
end Degree
section Valuation
variable {Ω : Type*} [Field Ω] (V : ValuationSubring Ω)
theorem degreeBound_relIndex :
    DegreeBound fun B E : Subfield Ω => (valueGroup V B).relIndex (valueGroup V E) where
  mul hAB hBC := (AddSubgroup.relIndex_mul_relIndex _ _ _ (valueGroup_mono hAB)
    (valueGroup_mono hBC)).symm
  le hAB hfin := (relIndex_le_relfinrank hAB hfin).1
  ne_zero hAB hfin := (relIndex_le_relfinrank hAB hfin).2
variable [IsAlgClosed Ω]
theorem henselianLocalRing_of_le {N F : Subfield Ω} [HenselianLocalRing (V.comap (algebraMap N Ω))]
    (hNF : N ≤ F) (hfin : N.relfinrank F ≠ 0) : HenselianLocalRing (V.comap (algebraMap F Ω)) := by
  let _ : Algebra N F := (Subfield.inclusion hNF).toAlgebra
  have : IsScalarTower N F Ω := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional N (Subfield.extendScalars hNF) := (relfinrank_ne_zero_iff hNF).1 hfin
  have : Algebra.IsAlgebraic N F := by
    refine ⟨fun y => ?_⟩
    have hy : IsIntegral N ((⟨y, y.2⟩ : Subfield.extendScalars hNF) : Ω) :=
      (IsIntegral.of_finite N (⟨y, y.2⟩ : Subfield.extendScalars hNF)).map
        (Subfield.extendScalars hNF).val
    have h' : IsIntegral N y :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom N F Ω) (algebraMap F Ω).injective).1 hy
    exact h'.isAlgebraic
  exact henselianLocalRing_of_isAlgebraic (E := N) (F := F) V
theorem exists_valuation_eq_pow {F F' : Subfield Ω} [HenselianLocalRing (V.comap (algebraMap F Ω))]
    (hFF' : F ≤ F') (hfin : F.relfinrank F' ≠ 0) {x : Ω} (hx : x ∈ F') :
    ∃ c ∈ F, V.valuation c = V.valuation x ^ F.relfinrank F' := by
  classical
  have : FiniteDimensional F (Subfield.extendScalars hFF') := (relfinrank_ne_zero_iff hFF').1 hfin
  have hint : IsIntegral F x :=
    (IsIntegral.of_finite F (⟨x, hx⟩ : Subfield.extendScalars hFF')).map
      (Subfield.extendScalars hFF').val
  set g := minpoly F x with hg
  set d := g.natDegree with hd
  have hle : (F⟮x⟯).toSubfield ≤ F' := by
    have : F⟮x⟯ ≤ Subfield.extendScalars hFF' := IntermediateField.adjoin_simple_le_iff.2 hx
    intro z hz
    exact this hz
  have hdvd : d ∣ F.relfinrank F' := by
    rw [← Subfield.relfinrank_mul_relfinrank (le_toSubfield F⟮x⟯) hle, relfinrank_toSubfield,
      IntermediateField.adjoin.finrank hint]
    exact Dvd.intro _ rfl
  have hsplit : (g.map (algebraMap F Ω)).Splits := IsAlgClosed.splits _
  have hmon : (g.map (algebraMap F Ω)).Monic := (minpoly.monic hint).map _
  have hcoeff := hsplit.coeff_zero_eq_prod_roots_of_monic hmon
  have hroots : ∀ r ∈ (g.map (algebraMap F Ω)).roots, V.valuation r = V.valuation x := by
    intro r hr
    have hr' : r ∈ g.aroots Ω := hr
    rw [mem_aroots] at hr'
    exact valuation_eq_of_isConjRoot_of_henselian V hint (isConjRoot_of_aeval_eq_zero hint hr'.2)
  have hcard : (g.map (algebraMap F Ω)).roots.card = d := by
    rw [← hsplit.natDegree_eq_card_roots, natDegree_map]
  have hmap : (g.map (algebraMap F Ω)).roots.map V.valuation =
      Multiset.replicate d (V.valuation x) := by
    rw [Multiset.eq_replicate, Multiset.card_map, hcard]
    refine ⟨rfl, fun b hb => ?_⟩
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hb
    exact hroots r hr
  have hval : V.valuation (algebraMap F Ω (g.coeff 0)) = V.valuation x ^ d := by
    rw [← coeff_map, hcoeff, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul,
      map_multiset_prod, hmap, Multiset.prod_replicate]
  obtain ⟨m, hm⟩ := hdvd
  refine ⟨algebraMap F Ω (g.coeff 0 ^ m), (g.coeff 0 ^ m).2, ?_⟩
  rw [map_pow, map_pow, hval, hm, pow_mul]
theorem relIndex_eq_of_not_le {F F' : Subfield Ω} [HenselianLocalRing (V.comap (algebraMap F Ω))]
    (hFF' : F ≤ F') (hq : (F.relfinrank F').Prime)
    (hnot : ¬ valueGroup V F' ≤ valueGroup V F) :
    (valueGroup V F).relIndex (valueGroup V F') = F.relfinrank F' := by
  classical
  set q := F.relfinrank F' with hqdef
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨a, haF', haF⟩ := Set.not_subset.1 hnot
  set Q := valueGroup V F' ⧸ (valueGroup V F).addSubgroupOf (valueGroup V F')
  set g : Q := QuotientAddGroup.mk ⟨a, haF'⟩
  have hg0 : g ≠ 0 := by
    intro h0
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    exact haF h0
  have hqg : q • g = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    obtain ⟨x, hx, hxa⟩ := haF'
    obtain ⟨c, hc, hcv⟩ := exists_valuation_eq_pow V hFF' hq.ne_zero hx
    refine ⟨c, hc, ?_⟩
    rw [hcv, AddSubgroup.coe_nsmul, toMul_nsmul, Units.val_pow_eq_pow_val, ← hxa]
  have hord : addOrderOf g = q := addOrderOf_eq_prime hqg hg0
  have hdvd : q ∣ (valueGroup V F).relIndex (valueGroup V F') := by
    rw [← hord]
    exact addOrderOf_dvd_natCard g
  obtain ⟨hle, hne⟩ := relIndex_le_relfinrank (V := V) hFF' hq.ne_zero
  exact le_antisymm hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd)
theorem relIndex_eq_of_prime {F F' : Subfield Ω} [HenselianLocalRing (V.comap (algebraMap F Ω))]
    (hmax : IsAlgebraicallyMaximalIn F V.valuation)
    (hres : ∀ y : Ω, V.valuation y = 1 → ∃ c ∈ F, V.valuation (y - c) < 1)
    (hFF' : F ≤ F') (hq : (F.relfinrank F').Prime) :
    (valueGroup V F).relIndex (valueGroup V F') = F.relfinrank F' := by
  by_cases hle : valueGroup V F' ≤ valueGroup V F
  · exfalso
    set E := Subfield.extendScalars hFF' with hE
    have : FiniteDimensional F E := (relfinrank_ne_zero_iff hFF').1 hq.ne_zero
    have himm : IsImmediateIn V.valuation E := by
      refine ⟨fun y hy hy0 => ?_, fun y _ hy1 => ?_⟩
      · have hv0 : V.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
        obtain ⟨c, hc, hcv⟩ := hle (ofMul_mem_valueGroup (V := V) hy hv0)
        refine ⟨⟨c, hc⟩, ?_⟩
        rw [Subfield.algebraMap_ofSubfield]
        simpa using hcv.symm
      · obtain ⟨c, hc, hcv⟩ := hres y hy1
        exact ⟨⟨c, hc⟩, by simpa [Subfield.algebraMap_ofSubfield] using hcv⟩
    have hbot := hmax E (Algebra.IsAlgebraic.of_finite F E) himm
    have h1 : F.relfinrank F' = 1 := by
      rw [Subfield.relfinrank_eq_one_iff]
      intro y hy
      have hyE : y ∈ E := hy
      rw [hbot, IntermediateField.mem_bot] at hyE
      obtain ⟨c, rfl⟩ := hyE
      exact c.2
    rw [h1] at hq
    exact Nat.not_prime_one hq
  · exact relIndex_eq_of_not_le V hFF' hq hle
omit [IsAlgClosed Ω] in
theorem residueSubfield_eq {N E : Subfield Ω} (hNE : N ≤ E)
    (hres : ∀ y : Ω, V.valuation y = 1 → ∃ c ∈ N, V.valuation (y - c) < 1) :
    residueSubfield V E = residueSubfield V N := by
  refine le_antisymm (residueSubfield_le_of_residueOver fun y _ hy => hres y hy) ?_
  refine Subfield.closure_mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hNE hx, rfl⟩
theorem isDefectlessIn_of_isAlgebraicallyMaximalIn {N : Subfield Ω}
    [HenselianLocalRing (V.comap (algebraMap N Ω))]
    (hres : ∀ y : Ω, V.valuation y = 1 → ∃ c ∈ N, V.valuation (y - c) < 1)
    (hmax : ∀ F : Subfield Ω, N ≤ F → N.relfinrank F ≠ 0 →
      IsAlgebraicallyMaximalIn F V.valuation) :
    IsDefectlessIn V N := by
  set P : Subfield Ω → Prop := fun F => N ≤ F ∧ N.relfinrank F ≠ 0 with hPdef
  have hP : PrimeStep (fun B E : Subfield Ω => (valueGroup V B).relIndex (valueGroup V E)) P :=
    { closed := fun {A B} hA hAB hfin => by
        refine ⟨hA.1.trans hAB, ?_⟩
        rw [← Subfield.relfinrank_mul_relfinrank hA.1 hAB]
        exact mul_ne_zero hA.2 hfin
      prime := fun {A B} hA hAB hq => by
        have := henselianLocalRing_of_le V hA.1 hA.2
        exact relIndex_eq_of_prime V (hmax A hA.1 hA.2)
          (fun y hy => (hres y hy).imp fun c hc => ⟨hA.1 hc.1, hc.2⟩) hAB hq }
  intro E hNE hfin
  have h := eq_relfinrank_of_finite (degreeBound_relIndex V) hP
    ⟨le_refl N, by rw [Subfield.relfinrank_self]; exact one_ne_zero⟩ hNE hfin
  rw [residueSubfield_eq V hNE hres, Subfield.relfinrank_self, mul_one]
  exact h.symm
end Valuation
end DefectlessOfAlgMaxFinite
end Singularity
end

-- Singularity.Valuation.Chevalley
section
namespace Singularity
variable {K : Type*} [Field K]
theorem ValuationSubring.exists_comap_eq {L : Type*} [Field L] [Algebra K L]
    (A : ValuationSubring K) : ∃ B : ValuationSubring L, B.comap (algebraMap K L) = A := by
  obtain ⟨B, hle, hloc⟩ := (A.toLocalSubring.map (algebraMap K L)).exists_le_valuationSubring
  refine ⟨B, le_antisymm ?_ ?_⟩
  · intro x hx
    by_contra hxA
    have hinv : x⁻¹ ∈ A := (A.mem_or_inv_mem x).resolve_left hxA
    have hx0 : x ≠ 0 := fun h => hxA (h ▸ A.zero_mem)
    have hxB : algebraMap K L x ∈ B := hx
    let y : (A.toLocalSubring.map (algebraMap K L)).toSubring :=
      ⟨algebraMap K L x⁻¹, Subring.mem_map.mpr ⟨_, hinv, rfl⟩⟩
    have hu : IsUnit (Subring.inclusion hle y) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap K L x, hxB⟩, Subtype.ext ?_⟩
      show algebraMap K L x⁻¹ * algebraMap K L x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp (hloc.map_nonunit y hu)
    obtain ⟨a, ha, haz⟩ := Subring.mem_map.mp z.2
    have hz' : algebraMap K L x⁻¹ * algebraMap K L a = 1 := by
      rw [haz]
      exact congrArg Subtype.val hz
    rw [← map_mul, ← map_one (algebraMap K L)] at hz'
    have hxa := (algebraMap K L).injective hz'
    rw [inv_mul_eq_one₀ hx0] at hxa
    exact hxA (by rw [hxa]; exact ha)
  · intro x hx
    exact hle (Subring.mem_map.mpr ⟨x, hx, rfl⟩)
end Singularity
end

-- Singularity.Valuation.Extension.DecompositionFieldImmediate
section
open IntermediateField Polynomial
open scoped Pointwise
namespace Singularity
section Transitive
variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
theorem exists_mem_smul_eq_of_comap_fixedField_eq (H : Subgroup (L ≃ₐ[F] L))
    {W W' : ValuationSubring L}
    (h : W'.comap (algebraMap (fixedField H) L) = W.comap (algebraMap (fixedField H) L)) :
    ∃ σ ∈ H, σ • W = W' := by
  classical
  set A := W.comap (algebraMap F L) with hA
  letI : Algebra A L := ((algebraMap F L).comp (algebraMap A F)).toAlgebra
  haveI : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hW'A : W'.comap (algebraMap F L) = A := by
    rw [hA, IsScalarTower.algebraMap_eq F (fixedField H) L, ← ValuationSubring.comap_comap,
      ← ValuationSubring.comap_comap, h]
  have hWA : W.comap (algebraMap F L) = A := rfl
  have hcomap : ∀ σ : L ≃ₐ[F] L, (σ • W).comap (algebraMap F L) = A := fun σ =>
    comap_pointwise_smul σ W
  by_contra hne
  push Not at hne
  have hb : ∀ σ : H, ∃ b : L, IsIntegral A b ∧ ((σ : L ≃ₐ[F] L) • W).valuation b < 1 ∧
      W'.valuation (b - 1) < 1 := by
    intro σ
    obtain ⟨a, ha, ha1, ha2⟩ :=
      exists_isIntegral_sub_one_of_ne (hcomap σ) hW'A (hne σ σ.2)
    refine ⟨1 - a, isIntegral_one.sub ha, ?_, ?_⟩
    · have e : (1 : L) - a = -(a - 1) := by ring
      rw [e, Valuation.map_neg]
      exact ha1
    · have e : (1 : L) - a - 1 = -a := by ring
      rw [e, Valuation.map_neg]
      exact ha2
  choose b hbi hb1 hb2 using hb
  set y := 1 - ∏ σ, b σ with hy
  have hyi : IsIntegral A y := isIntegral_one.sub (IsIntegral.prod _ fun σ _ => hbi σ)
  have hyW' : W'.valuation y < 1 := by
    have h1 := valuation_prod_sub_one_lt_one W' Finset.univ b fun σ _ => hb2 σ
    have e : y = -(∏ σ, b σ - 1) := by rw [hy]; ring
    rw [e, Valuation.map_neg]
    exact h1
  have hyσ : ∀ σ : H, ((σ : L ≃ₐ[F] L) • W).valuation y = 1 := by
    intro σ
    have hlt : ((σ : L ≃ₐ[F] L) • W).valuation (-∏ τ, b τ) < 1 := by
      rw [Valuation.map_neg, ← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ σ), map_mul]
      have hrest : ∏ τ ∈ Finset.univ.erase σ, b τ ∈ (σ : L ≃ₐ[F] L) • W :=
        prod_mem fun τ _ => mem_of_isIntegral (hcomap σ) (hbi τ)
      exact lt_of_le_of_lt (mul_le_of_le_one_right'
        ((((σ : L ≃ₐ[F] L) • W).valuation_le_one_iff _).2 hrest)) (hb1 σ)
    have e : y = 1 + -∏ τ, b τ := by rw [hy]; ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have hτi : ∀ τ : L ≃ₐ[F] L, IsIntegral A (τ y) := fun τ =>
    hyi.map ((τ : L →ₐ[F] L).restrictScalars A)
  set N := ∏ τ : H, (τ : L ≃ₐ[F] L) y with hN
  have hNH : N ∈ fixedField H := by
    rw [mem_fixedField_iff]
    intro σ hσ
    rw [hN, map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft ⟨σ, hσ⟩) _ _ fun _ => rfl
  have hNW' : W'.valuation N < 1 := by
    rw [hN, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : H)), map_mul]
    have hrest : ∏ τ ∈ Finset.univ.erase (1 : H), (τ : L ≃ₐ[F] L) y ∈ W' :=
      prod_mem fun τ _ => mem_of_isIntegral hW'A (hτi τ)
    have e1 : ((1 : H) : L ≃ₐ[F] L) y = y := rfl
    rw [e1]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((W'.valuation_le_one_iff _).2 hrest)) hyW'
  have hNW : W.valuation N = 1 := by
    rw [hN, map_prod]
    refine Finset.prod_eq_one fun τ _ => ?_
    refine le_antisymm ((W.valuation_le_one_iff _).2 (mem_of_isIntegral hWA (hτi τ))) ?_
    refine not_lt.1 fun hlt => ?_
    rw [← valuation_inv_smul_lt_one_iff] at hlt
    have h1 := hyσ τ⁻¹
    rw [Subgroup.coe_inv] at h1
    rw [h1] at hlt
    exact lt_irrefl _ hlt
  have e1 := valuation_comap_lt_one_iff W' (algebraMap (fixedField H) L) ⟨N, hNH⟩
  rw [h, valuation_comap_lt_one_iff] at e1
  have e2 : algebraMap (fixedField H) L ⟨N, hNH⟩ = N := rfl
  rw [e2, hNW] at e1
  exact lt_irrefl _ (e1.2 hNW')
end Transitive
section Newton
variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀]
theorem valuation_sum_powersetCard_prod_eq (v : Valuation L Γ₀) {S T : Finset L} (hTS : T ⊆ S)
    (hlt : ∀ t ∈ T, ∀ s ∈ S, s ∉ T → v s < v t) :
    v (∑ U ∈ S.powersetCard T.card, ∏ i ∈ U, i) = v (∏ i ∈ T, i) := by
  classical
  refine Valuation.map_sum_eq_of_lt v (Finset.mem_powersetCard.2 ⟨hTS, rfl⟩) fun U hU => ?_
  show v (∏ i ∈ U, i) < v (∏ i ∈ T, i)
  obtain ⟨hU, hUT⟩ := Finset.mem_sdiff.1 hU
  obtain ⟨hUS, hUc⟩ := Finset.mem_powersetCard.1 hU
  have hne : U ≠ T := fun h => hUT (Finset.mem_singleton.2 h)
  have hUT' : ¬ U ⊆ T := fun h => hne (Finset.eq_of_subset_of_card_le h hUc.symm.le)
  obtain ⟨s₀, hs₀⟩ := Finset.sdiff_nonempty.2 hUT'
  obtain ⟨hs₀U, hs₀T⟩ := Finset.mem_sdiff.1 hs₀
  have hcard : (U \ T).card = (T \ U).card := by
    have h1 := Finset.card_sdiff_add_card_inter U T
    have h2 := Finset.card_sdiff_add_card_inter T U
    rw [Finset.inter_comm] at h2
    omega
  have hTU : (T \ U).Nonempty := by
    rw [← Finset.card_pos, ← hcard, Finset.card_pos]
    exact ⟨s₀, hs₀⟩
  obtain ⟨t₀, ht₀, hmin⟩ := (T \ U).exists_min_image (fun i => v i) hTU
  have ht₀T : t₀ ∈ T := (Finset.mem_sdiff.1 ht₀).1
  have hpos : ∀ t ∈ T, 0 < v t := fun t ht =>
    lt_of_le_of_lt zero_le (hlt t ht s₀ (hUS hs₀U) hs₀T)
  have hsmall : v (∏ i ∈ U \ T, i) < v t₀ ^ (U \ T).card := by
    rw [map_prod, ← Finset.prod_erase_mul _ _ hs₀, ← Finset.card_erase_add_one hs₀, pow_succ]
    have hrest : ∏ i ∈ (U \ T).erase s₀, v i ≤ v t₀ ^ ((U \ T).erase s₀).card := by
      refine Finset.prod_le_pow_card _ _ _ fun i hi => ?_
      obtain ⟨hiU, hiT⟩ := Finset.mem_sdiff.1 (Finset.mem_of_mem_erase hi)
      exact (hlt t₀ ht₀T i (hUS hiU) hiT).le
    calc (∏ i ∈ (U \ T).erase s₀, v i) * v s₀
        ≤ v t₀ ^ ((U \ T).erase s₀).card * v s₀ := by gcongr
      _ < v t₀ ^ ((U \ T).erase s₀).card * v t₀ :=
        mul_lt_mul_of_pos_left (hlt t₀ ht₀T s₀ (hUS hs₀U) hs₀T) (pow_pos (hpos t₀ ht₀T) _)
  have hbig : v t₀ ^ (T \ U).card ≤ v (∏ i ∈ T \ U, i) := by
    rw [map_prod]
    exact Finset.pow_card_le_prod _ _ _ fun i hi => hmin i hi
  have hinter : 0 < v (∏ i ∈ U ∩ T, i) := by
    rw [map_prod]
    refine lt_of_le_of_ne zero_le (Ne.symm ?_)
    rw [Finset.prod_ne_zero_iff]
    exact fun i hi => (hpos i (Finset.mem_inter.1 hi).2).ne'
  have e1 : ∏ i ∈ U, i = (∏ i ∈ U ∩ T, i) * ∏ i ∈ U \ T, i :=
    (Finset.prod_inter_mul_prod_sdiff U T _).symm
  have e2 : ∏ i ∈ T, i = (∏ i ∈ U ∩ T, i) * ∏ i ∈ T \ U, i := by
    rw [Finset.inter_comm]
    exact (Finset.prod_inter_mul_prod_sdiff T U _).symm
  rw [e1, e2, map_mul, map_mul]
  refine mul_lt_mul_of_pos_left ?_ hinter
  calc v (∏ i ∈ U \ T, i) < v t₀ ^ (U \ T).card := hsmall
    _ = v t₀ ^ (T \ U).card := by rw [hcard]
    _ ≤ v (∏ i ∈ T \ U, i) := hbig
end Newton
section Residue
variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
theorem exists_valuation_algebraMap_eq_of_mem_decompositionField {W : ValuationSubring L}
    {x : L} (hxD : x ∈ fixedField (W.decompositionSubgroup F)) :
    ∃ c : F, W.valuation (algebraMap F L c) = W.valuation x := by
  classical
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, by simp⟩
  obtain ⟨z, hzD, -, hz1, hzσ⟩ := exists_mem_fixedField_decompositionSubgroup (K := F) W
  have hzv : W.valuation z = 1 := by
    have : z = (z - 1) + 1 := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ (by rwa [map_one]), map_one]
  have hz0 : ∀ σ : L ≃ₐ[F] L, W.valuation (σ z) ≠ 0 := by
    intro σ h0
    rw [Valuation.zero_iff, map_eq_zero_iff σ σ.injective] at h0
    rw [h0, map_zero] at hzv
    exact zero_ne_one hzv
  have hx0' : ∀ σ : L ≃ₐ[F] L, W.valuation (σ x) ≠ 0 := fun σ h0 => hx0 (by
    rwa [Valuation.zero_iff, map_eq_zero_iff σ σ.injective] at h0)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ σ : L ≃ₐ[F] L, σ ∉ W.decompositionSubgroup F →
      W.valuation (σ x) * W.valuation (σ z) ^ k ≠ W.valuation x := by
    by_contra hcon
    push Not at hcon
    choose g hgD hg using fun i : Fin (Fintype.card (L ≃ₐ[F] L) + 1) => hcon i
    have hinj : Function.Injective g := by
      intro i j hij
      have h1 := hg i
      have h2 := hg j
      rw [hij, ← h2] at h1
      have h3 := mul_left_cancel₀ (hx0' (g j)) h1
      exact Fin.ext ((pow_right_strictAnti₀ (lt_of_le_of_ne zero_le (hz0 (g j)).symm)
        (hzσ (g j) (hgD j))).injective h3)
    have := Fintype.card_le_of_injective g hinj
    rw [Fintype.card_fin] at this
    omega
  set y := x * z ^ k with hy
  have hyD : y ∈ fixedField (W.decompositionSubgroup F) := mul_mem hxD (pow_mem hzD k)
  have hyv : W.valuation y = W.valuation x := by
    rw [hy, map_mul, map_pow, hzv, one_pow, mul_one]
  have hσy : ∀ σ : L ≃ₐ[F] L, σ ∉ W.decompositionSubgroup F →
      W.valuation (σ y) ≠ W.valuation y := by
    intro σ hσ
    rw [hyv, hy, map_mul, map_pow, map_mul, map_pow]
    exact hk σ hσ
  have hyint : IsIntegral F y := Algebra.IsIntegral.isIntegral y
  set Q := (minpoly F y).map (algebraMap F L) with hQ
  have hQs : Q.Splits := Normal.splits inferInstance y
  have hQm : Q.Monic := (minpoly.monic hyint).map _
  have hQ0 : Q ≠ 0 := hQm.ne_zero
  have hnd : Q.roots.Nodup :=
    (nodup_aroots_iff_of_splits (minpoly.ne_zero hyint) hQs).2
      (Algebra.IsSeparable.isSeparable F y)
  have hroot : ∀ r ∈ Q.roots, r ≠ y → W.valuation r ≠ W.valuation y := by
    intro r hr hry
    have hr0 : aeval r (minpoly F y) = 0 := by
      rw [mem_roots hQ0, IsRoot, hQ, eval_map_algebraMap] at hr
      exact hr
    obtain ⟨σ, hσr⟩ := (isConjRoot_of_aeval_eq_zero hyint hr0).symm.exists_algEquiv
    have hσD : σ ∉ W.decompositionSubgroup F := fun hD =>
      hry (by rw [← hσr]; exact (mem_fixedField_iff _ _).1 hyD σ hD)
    rw [← hσr]
    exact hσy σ hσD
  set S := Q.roots.toFinset with hS
  have hSval : S.val = Q.roots := by
    rw [hS, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
  have hyS : y ∈ S := Multiset.mem_toFinset.2 (by
    rw [mem_roots hQ0, IsRoot, hQ, eval_map_algebraMap, minpoly.aeval])
  set T := S.filter (fun r => W.valuation y < W.valuation r) with hT
  have hyT : y ∉ T := fun h => lt_irrefl _ (Finset.mem_filter.1 h).2
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have hT'S : insert y T ⊆ S := Finset.insert_subset hyS hTS
  have hN1 := valuation_sum_powersetCard_prod_eq W.valuation hTS fun t ht s hs hsT => by
    have h2 : ¬ W.valuation y < W.valuation s := fun h => hsT (Finset.mem_filter.2 ⟨hs, h⟩)
    exact lt_of_le_of_lt (not_lt.1 h2) (Finset.mem_filter.1 ht).2
  have hN2 := valuation_sum_powersetCard_prod_eq W.valuation hT'S fun t ht s hs hsT => by
    have hsy : s ≠ y := fun h => hsT (by rw [h]; exact Finset.mem_insert_self y T)
    have h2 : ¬ W.valuation y < W.valuation s := fun h =>
      hsT (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hs, h⟩))
    have h3 : W.valuation s < W.valuation y :=
      lt_of_le_of_ne (not_lt.1 h2) (hroot s (Multiset.mem_toFinset.1 hs) hsy)
    rcases Finset.mem_insert.1 ht with h | h
    · rw [h]
      exact h3
    · exact h3.trans (Finset.mem_filter.1 h).2
  rw [Finset.card_insert_of_notMem hyT] at hN2
  have hcoeff : ∀ m ≤ S.card,
      Q.coeff (S.card - m) = (-1) ^ m * ∑ U ∈ S.powersetCard m, ∏ i ∈ U, i := by
    intro m hm
    have hcardS : Multiset.card Q.roots = S.card := by
      show Multiset.card Q.roots = Multiset.card S.val
      rw [hSval]
    have h := Multiset.prod_X_sub_C_coeff Q.roots (k := S.card - m) (by rw [hcardS]; omega)
    rw [← hQs.eq_prod_roots_of_monic hQm, hcardS, Nat.sub_sub_self hm] at h
    have he := Finset.esymm_map_val (fun i : L => i) S m
    rw [Multiset.map_id'] at he
    rw [h, ← hSval, he]
  have hv : ∀ m ≤ S.card, W.valuation (algebraMap F L ((minpoly F y).coeff (S.card - m))) =
      W.valuation (∑ U ∈ S.powersetCard m, ∏ i ∈ U, i) := by
    intro m hm
    rw [← coeff_map, ← hQ, hcoeff m hm, map_mul, map_pow, Valuation.map_neg, map_one, one_pow,
      one_mul]
  have hTc : T.card + 1 ≤ S.card := by
    have := Finset.card_le_card hT'S
    rwa [Finset.card_insert_of_notMem hyT] at this
  have hPT : W.valuation (∏ i ∈ T, i) ≠ 0 := by
    rw [map_prod, Finset.prod_ne_zero_iff]
    exact fun i hi => (lt_of_le_of_lt zero_le (Finset.mem_filter.1 hi).2).ne'
  refine ⟨(minpoly F y).coeff (S.card - (T.card + 1)) / (minpoly F y).coeff (S.card - T.card), ?_⟩
  rw [map_div₀, map_div₀, hv _ hTc, hv T.card (by omega), hN1, hN2, Finset.prod_insert hyT,
    map_mul, mul_div_cancel_right₀ _ hPT, hyv]
end Residue
end Singularity
end

-- Singularity.Valuation.T1Henselization
section
namespace Singularity
open Polynomial IntermediateField IsLocalRing
open scoped Pointwise
section Decomposition
variable {F L : Type*} [Field F] [Field L] [Algebra F L]
theorem mem_decompositionSubgroup_iff (V : ValuationSubring L) (σ : L ≃ₐ[F] L) :
    σ ∈ V.decompositionSubgroup F ↔ ∀ y, σ y ∈ V ↔ y ∈ V := by
  refine ⟨fun h => apply_mem_iff_of_mem_decompositionSubgroup h, fun h => ?_⟩
  refine MulAction.mem_stabilizer_iff.2 ?_
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← h, AlgEquiv.smul_def,
    ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
theorem mem_decompositionSubgroup_of_valuation_eq (V : ValuationSubring L) (σ : L ≃ₐ[F] L)
    (h : ∀ y, V.valuation (σ y) = V.valuation y) : σ ∈ V.decompositionSubgroup F := by
  rw [mem_decompositionSubgroup_iff]
  intro y
  rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, h]
theorem isClosed_decompositionSubgroup [Algebra.IsIntegral F L] (V : ValuationSubring L) :
    IsClosed (V.decompositionSubgroup F : Set (L ≃ₐ[F] L)) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro σ hσ
  have hσ' : σ ∉ V.decompositionSubgroup F := hσ
  rw [mem_decompositionSubgroup_iff] at hσ'
  obtain ⟨y, hy⟩ := not_forall.1 hσ'
  refine ⟨(fun ρ => σ⁻¹ * ρ) ⁻¹' (MulAction.stabilizer (L ≃ₐ[F] L) y : Set (L ≃ₐ[F] L)),
    fun ρ hρ hρD => ?_,
    (stabilizer_isOpen_of_isIntegral y).preimage (continuous_const.mul continuous_id), ?_⟩
  · have h1 : (σ⁻¹ * ρ) • y = y := MulAction.mem_stabilizer_iff.1 hρ
    rw [mul_smul, inv_smul_eq_iff, AlgEquiv.smul_def, AlgEquiv.smul_def] at h1
    exact hy (by rw [← h1]; exact apply_mem_iff_of_mem_decompositionSubgroup hρD y)
  · change σ⁻¹ * σ ∈ MulAction.stabilizer (L ≃ₐ[F] L) y
    rw [inv_mul_cancel]
    exact one_mem _
end Decomposition
section Over
variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
noncomputable def sepDecompositionSubgroup (W : ValuationSubring Ω) :
    Subgroup (separableClosure F Ω ≃ₐ[F] separableClosure F Ω) :=
  (W.comap (algebraMap (separableClosure F Ω) Ω)).decompositionSubgroup F
noncomputable def henselizationOver (W : ValuationSubring Ω) : IntermediateField F Ω :=
  (fixedField (sepDecompositionSubgroup (F := F) W)).map (separableClosure F Ω).val
theorem henselizationOver_le_separableClosure (W : ValuationSubring Ω) :
    henselizationOver (F := F) W ≤ separableClosure F Ω := by
  rintro _ ⟨y, -, rfl⟩
  exact y.2
theorem valuation_derivative_eval_eq_one (W : ValuationSubring Ω) (G : Polynomial Ω)
    (hG : ∀ i, G.coeff i ∈ W) {x y : Ω} (hx : x ∈ W) (hy : y ∈ W)
    (hxy : W.valuation (x - y) < 1) (hd : W.valuation ((derivative G).eval y) = 1) :
    W.valuation ((derivative G).eval x) = 1 := by
  have hdG : ∀ i, (derivative G).coeff i ∈ W := fun i => by
    rw [coeff_derivative]
    exact mul_mem (hG _) (add_mem (natCast_mem W i) (one_mem W))
  have hsmall : W.valuation ((derivative G).eval x - (derivative G).eval y) <
      W.valuation ((derivative G).eval y) := by
    rw [hd]
    exact (valuation_eval_sub_eval_le_of_coeff_mem W _ hdG hx hy).trans_lt hxy
  have e : (derivative G).eval x =
      (derivative G).eval y + ((derivative G).eval x - (derivative G).eval y) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ hsmall, hd]
variable [IsAlgClosed Ω]
theorem henselianLocalRing_henselizationOver (W : ValuationSubring Ω) :
    HenselianLocalRing (W.comap (algebraMap (henselizationOver (F := F) W) Ω)) := by
  classical
  set S := separableClosure F Ω with hS
  set H := henselizationOver (F := F) W with hH
  set D := sepDecompositionSubgroup (F := F) W with hD
  have hHS : H ≤ S := henselizationOver_le_separableClosure W
  let : Algebra H S := (inclusion hHS).toRingHom.toAlgebra
  have : IsScalarTower H S Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F H S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsSeparable F H :=
    ⟨fun h => IsSeparable.of_algHom (f := H.val) (h := mem_separableClosure_iff.1 (hHS h.2))⟩
  have : Normal H S := Normal.tower_top_of_normal F H S
  refine henselianLocalRing_of_valuation_lt_one W fun z z' hz hconj c hc => ?_
  have hzF : IsSeparable F z := IsSeparable.of_algebra_isSeparable_of_isSeparable F hz
  have hconjF : IsConjRoot F z z' := hconj.of_isScalarTower hzF.isIntegral
  have hz'F : IsSeparable F z' := by
    unfold IsSeparable
    rw [← hconjF]
    exact hzF
  set zS : S := ⟨z, mem_separableClosure_iff.2 hzF⟩
  set z'S : S := ⟨z', mem_separableClosure_iff.2 hz'F⟩
  have hconjS : IsConjRoot H zS z'S :=
    (isConjRoot_algHom_iff_of_injective (f := IsScalarTower.toAlgHom H S Ω)
      (algebraMap S Ω).injective).1 hconj
  obtain ⟨τ', hτ'⟩ := hconjS.symm.exists_algEquiv
  set τ := τ'.restrictScalars F with hτ
  have hτfix : τ ∈ (fixedField D).fixingSubgroup := by
    rintro ⟨y, hy⟩
    have hyH : (y : Ω) ∈ H := ⟨y, hy, rfl⟩
    have e : y = algebraMap H S ⟨y, hyH⟩ := rfl
    change τ' y = y
    rw [e, AlgEquiv.commutes]
  have hτD : τ ∈ D := by
    have hc : IsClosed (D : Set (S ≃ₐ[F] S)) := isClosed_decompositionSubgroup _
    rwa [InfiniteGalois.fixingSubgroup_fixedField ⟨D, hc⟩] at hτfix
  have key : τ (zS - algebraMap H S c) = z'S - algebraMap H S c := by
    rw [map_sub, hτ, AlgEquiv.restrictScalars_apply, AlgEquiv.restrictScalars_apply, hτ',
      AlgEquiv.commutes]
  have hV : ∀ s : S, (W.comap (algebraMap S Ω)).valuation s < 1 ↔ W.valuation (s : Ω) < 1 :=
    fun s => valuation_comap_lt_one_iff _ _ _
  have h1 := (valuation_apply_lt_one_iff (hσ := apply_mem_iff_of_mem_decompositionSubgroup hτD)
    (x := zS - algebraMap H S c)).2 ((hV _).2 hc)
  rw [key, hV] at h1
  exact h1
omit [IsAlgClosed Ω] in
theorem henselianLocalRing_comap_comap (W : ValuationSubring Ω) (S : IntermediateField F Ω)
    (hS : ∀ x : Ω, IsSeparable S x → x ∈ S) (E : IntermediateField F Ω)
    [hE : HenselianLocalRing (W.comap (algebraMap E Ω))] :
    HenselianLocalRing ((W.comap (algebraMap S Ω)).comap (algebraMap (E.comap S.val) S)) :=
  { (inferInstance : IsLocalRing ((W.comap (algebraMap S Ω)).comap
      (algebraMap (E.comap S.val) S))) with
    is_henselian := by
      intro g hg a₀ h₁ h₂
      let f' : (W.comap (algebraMap S Ω)).comap (algebraMap (E.comap S.val) S) →+* Ω :=
        (algebraMap S Ω).comp ((algebraMap (E.comap S.val) S).comp (algebraMap _ _))
      have hmem : ∀ a, f' a ∈ W := fun a => a.2
      have hmemE : ∀ a, f' a ∈ E := fun a => (a : E.comap S.val).2
      let κ : (W.comap (algebraMap S Ω)).comap (algebraMap (E.comap S.val) S) →+*
          W.comap (algebraMap E Ω) :=
        { toFun := fun a => ⟨⟨f' a, hmemE a⟩, hmem a⟩
          map_one' := Subtype.ext (Subtype.ext (map_one f'))
          map_mul' := fun a b => Subtype.ext (Subtype.ext (map_mul f' a b))
          map_zero' := Subtype.ext (Subtype.ext (map_zero f'))
          map_add' := fun a b => Subtype.ext (Subtype.ext (map_add f' a b)) }
      let j : W.comap (algebraMap E Ω) →+* Ω := (algebraMap E Ω).comp (algebraMap _ E)
      have hjκ : j.comp κ = f' := RingHom.ext fun _ => rfl
      have hltA' : ∀ a, a ∈ maximalIdeal ((W.comap (algebraMap S Ω)).comap
          (algebraMap (E.comap S.val) S)) ↔ W.valuation (f' a) < 1 := fun a => by
        rw [ValuationSubring.valuation_lt_one_iff, valuation_comap_lt_one_iff,
          valuation_comap_lt_one_iff]
        rfl
      have hltE : ∀ a, a ∈ maximalIdeal (W.comap (algebraMap E Ω)) ↔
          W.valuation (j a) < 1 := fun a => by
        rw [ValuationSubring.valuation_lt_one_iff, valuation_comap_lt_one_iff]
        rfl
      have heqA' : ∀ a : (W.comap (algebraMap S Ω)).comap (algebraMap (E.comap S.val) S),
          IsUnit a ↔ W.valuation (f' a) = 1 := fun a => by
        rw [ValuationSubring.valuation_eq_one_iff, valuation_comap_eq_one_iff,
          valuation_comap_eq_one_iff]
        rfl
      have heqE : ∀ a : W.comap (algebraMap E Ω), IsUnit a ↔ W.valuation (j a) = 1 := fun a => by
        rw [ValuationSubring.valuation_eq_one_iff, valuation_comap_eq_one_iff]
        rfl
      have hjev : ∀ (P : Polynomial ((W.comap (algebraMap S Ω)).comap
          (algebraMap (E.comap S.val) S))) a, j ((P.map κ).eval (κ a)) = f' (P.eval a) := by
        intro P a
        rw [eval_map, eval₂_at_apply, ← RingHom.comp_apply, hjκ]
      obtain ⟨b, hb, hbm⟩ := hE.is_henselian (g.map κ) (hg.map κ) (κ a₀)
        (by rw [hltE, hjev]; exact (hltA' _).1 h₁)
        (by rw [heqE, derivative_map, hjev]; exact (heqA' _).1 h₂)
      have hβW : j b ∈ W := b.2
      have hβE : j b ∈ E := (b : E).2
      have hβlt : W.valuation (j b - f' a₀) < 1 := by
        have := (hltE _).1 hbm
        rwa [map_sub] at this
      have hGc : ∀ i, (g.map f').coeff i ∈ W := fun i => by rw [coeff_map]; exact hmem _
      have hGev : ∀ a, (g.map f').eval (f' a) = f' (g.eval a) := fun a => by
        rw [eval_map, eval₂_at_apply]
      have hGβ : (g.map f').eval (j b) = 0 := by
        have h0 : j ((g.map κ).eval b) = 0 := by rw [hb.eq_zero, map_zero]
        rw [eval_map, hom_eval₂, hjκ] at h0
        rw [eval_map]
        exact h0
      have hd₀ : W.valuation ((derivative (g.map f')).eval (f' a₀)) = 1 := by
        rw [derivative_map, eval_map, eval₂_at_apply, ← heqA']
        exact h₂
      have hdβ : W.valuation ((derivative (g.map f')).eval (j b)) = 1 :=
        valuation_derivative_eval_eq_one W _ hGc hβW (hmem a₀) hβlt hd₀
      have hgSv : ∀ x : Ω,
          aeval x (g.map ((algebraMap (E.comap S.val) S).comp (algebraMap _ _))) =
            (g.map f').eval x := fun x => by
        rw [aeval_def, eval₂_map, eval_map]
      have hgSd : ∀ x : Ω,
          aeval x (derivative (g.map ((algebraMap (E.comap S.val) S).comp (algebraMap _ _)))) =
            (derivative (g.map f')).eval x := fun x => by
        rw [aeval_def, derivative_map, eval₂_map, derivative_map, eval_map]
      have hsepS : IsSeparable S (j b) := by
        refine isSeparable_of_aeval_eq_algebraMap _ (c := 0) (by rw [hgSv, map_zero, hGβ]) ?_
        rw [hgSd]
        intro h0
        rw [h0, map_zero] at hdβ
        exact zero_ne_one hdβ
      have hβS : j b ∈ S := hS _ hsepS
      have hβE' : (⟨j b, hβS⟩ : S) ∈ E.comap S.val := hβE
      refine ⟨⟨⟨⟨j b, hβS⟩, hβE'⟩, hβW⟩, ?_, ?_⟩
      · have hinj : Function.Injective f' := (algebraMap S Ω).injective.comp
          ((algebraMap (E.comap S.val) S).injective.comp Subtype.val_injective)
        have h0 : f' (g.eval ⟨⟨⟨j b, hβS⟩, hβE'⟩, hβW⟩) = 0 := by
          rw [← hGev]
          exact hGβ
        exact (map_eq_zero_iff f' hinj).1 h0
      · rw [hltA', map_sub]
        exact hβlt }
theorem henselizationOver_le (W : ValuationSubring Ω) (E : IntermediateField F Ω)
    [HenselianLocalRing (W.comap (algebraMap E Ω))] : henselizationOver (F := F) W ≤ E := by
  classical
  have : IsSepClosed (separableClosure F Ω) := IsSepClosure.sep_closed F
  set D := sepDecompositionSubgroup (F := F) W with hD
  set V := W.comap (algebraMap (separableClosure F Ω) Ω) with hV
  set E' : IntermediateField F (separableClosure F Ω) :=
    E.comap (separableClosure F Ω).val with hE'
  have hE'h : HenselianLocalRing (V.comap (algebraMap E' (separableClosure F Ω))) :=
    henselianLocalRing_comap_comap W (separableClosure F Ω) (fun x hx => mem_separableClosure_iff.2
      (IsSeparable.of_algebra_isSeparable_of_isSeparable F hx)) E
  have : HenselianLocalRing
      (V.valuation.valuationSubring.comap (algebraMap E' (separableClosure F Ω))) := by
    rw [ValuationSubring.valuationSubring_valuation]
    exact hE'h
  have : Normal E' (separableClosure F Ω) :=
    Normal.tower_top_of_normal F E' (separableClosure F Ω)
  rintro _ ⟨x, hx, rfl⟩
  by_contra hxE
  have hbot : x ∉ (⊥ : Subalgebra E' (separableClosure F Ω)) := by
    intro hmem
    obtain ⟨e, rfl⟩ := Algebra.mem_bot.1 hmem
    exact hxE e.2
  have hsep : IsSeparable E' x := (Algebra.IsSeparable.isSeparable F x).tower_top E'
  obtain ⟨x', hne, hconj⟩ :=
    (notMem_iff_exists_ne_and_isConjRoot hsep (IsSepClosed.splits_codomain _ hsep)).1 hbot
  obtain ⟨τ', hτ'⟩ := hconj.symm.exists_algEquiv
  have hτD : τ'.restrictScalars F ∈ D := by
    refine mem_decompositionSubgroup_of_valuation_eq V _ fun y => ?_
    have hy : IsSeparable E' y := (Algebra.IsSeparable.isSeparable F y).tower_top E'
    have h1 := valuation_aeval_eq_of_isConjRoot V.valuation hy
      (IsSepClosed.splits_codomain _ hy) (isConjRoot_of_algEquiv y τ') X
    rw [aeval_X, aeval_X] at h1
    exact h1
  have hfix := (mem_fixedField_iff _ _).1 hx _ hτD
  rw [AlgEquiv.restrictScalars_apply, hτ'] at hfix
  exact hne hfix.symm
end Over
section Henselization
variable {K Ω Γ₀ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₀]
noncomputable def henselization (w : Valuation Ω Γ₀) (F : IntermediateField K Ω) :
    IntermediateField K Ω :=
  (henselizationOver (F := F) w.valuationSubring).restrictScalars K
variable [IsAlgClosed Ω]
theorem isHenselizationIn_henselization (w : Valuation Ω Γ₀) (F : IntermediateField K Ω) :
    IsHenselizationIn w F (henselization w F) where
  le x hx := (henselizationOver (F := F) w.valuationSubring).algebraMap_mem ⟨x, hx⟩
  isHenselianIn := henselianLocalRing_henselizationOver (F := F) w.valuationSubring
  le_of_isHenselianIn E hE hFE := by
    have : HenselianLocalRing (w.valuationSubring.comap (algebraMap (extendScalars hFE) Ω)) :=
      hE
    exact fun x hx => henselizationOver_le (F := F) w.valuationSubring (extendScalars hFE) hx
end Henselization
end Singularity
end

-- Singularity.Valuation.Extension.HenselizationImmediate
section
open IntermediateField Polynomial
open scoped Pointwise
namespace Singularity
section Comap
variable {K L : Type*} [Field K] [Field L]
theorem valuation_comap_eq_iff (W : ValuationSubring L) (f : K →+* L) (a b : K) :
    (W.comap f).valuation a = (W.comap f).valuation b ↔
      W.valuation (f a) = W.valuation (f b) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [map_zero, Valuation.zero_iff, map_eq_zero_iff f f.injective]
  · have hb1 : (W.comap f).valuation b ≠ 0 := ((W.comap f).valuation.ne_zero_iff).2 hb
    have hb2 : W.valuation (f b) ≠ 0 :=
      (W.valuation.ne_zero_iff).2 ((map_ne_zero f).2 hb)
    have h1 := valuation_comap_eq_one_iff W f (a / b)
    simp only [map_div₀] at h1
    rwa [div_eq_one_iff_eq hb1, div_eq_one_iff_eq hb2] at h1
end Comap
section Krull
variable {F S : Type*} [Field F] [Field S] [Algebra F S]
theorem isOpen_setOf_apply [Algebra.IsIntegral F S] (y : S) (P : S → Prop) :
    IsOpen {τ : S ≃ₐ[F] S | P (τ y)} := by
  rw [isOpen_iff_forall_mem_open]
  intro τ hτ
  refine ⟨(fun ρ => τ⁻¹ * ρ) ⁻¹' (MulAction.stabilizer (S ≃ₐ[F] S) y : Set (S ≃ₐ[F] S)),
    fun ρ hρ => ?_,
    (stabilizer_isOpen_of_isIntegral y).preimage (continuous_const.mul continuous_id), ?_⟩
  · have h1 : (τ⁻¹ * ρ) • y = y := MulAction.mem_stabilizer_iff.1 hρ
    rw [mul_smul, inv_smul_eq_iff, AlgEquiv.smul_def, AlgEquiv.smul_def] at h1
    change P (ρ y)
    rw [h1]
    exact hτ
  · change τ⁻¹ * τ ∈ MulAction.stabilizer (S ≃ₐ[F] S) y
    rw [inv_mul_cancel]
    exact one_mem _
theorem exists_algEquiv_forall_mem_apply_mem_iff [Normal F S] (L : IntermediateField F S)
    [FiniteDimensional F L] [IsGalois F L] {W₁ W₂ : ValuationSubring S}
    (h : W₁.comap (algebraMap F S) = W₂.comap (algebraMap F S)) :
    ∃ τ : S ≃ₐ[F] S, ∀ y ∈ L, τ y ∈ W₂ ↔ y ∈ W₁ := by
  have hU : (W₂.comap (algebraMap L S)).comap
      (algebraMap (fixedField (⊤ : Subgroup (L ≃ₐ[F] L))) L) =
      (W₁.comap (algebraMap L S)).comap
        (algebraMap (fixedField (⊤ : Subgroup (L ≃ₐ[F] L))) L) := by
    ext z
    have hz : (z : L) ∈ (⊥ : IntermediateField F L) :=
      (IsGalois.mem_bot_iff_fixed (z : L)).2 fun f =>
        (mem_fixedField_iff _ _).1 z.2 f (Subgroup.mem_top f)
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hz
    have e : ∀ W : ValuationSubring S, z ∈ (W.comap (algebraMap L S)).comap
        (algebraMap (fixedField (⊤ : Subgroup (L ≃ₐ[F] L))) L) ↔
          c ∈ W.comap (algebraMap F S) := by
      intro W
      change algebraMap L S (z : L) ∈ W ↔ algebraMap F S c ∈ W
      rw [IsScalarTower.algebraMap_apply F L S c, hc]
    rw [e, e, h]
  obtain ⟨σ, -, hσ⟩ := exists_mem_smul_eq_of_comap_fixedField_eq (⊤ : Subgroup (L ≃ₐ[F] L)) hU
  refine ⟨σ.liftNormal S, fun y hy => ?_⟩
  have h1 : σ ⟨y, hy⟩ ∈ W₂.comap (algebraMap L S) ↔
      (⟨y, hy⟩ : L) ∈ W₁.comap (algebraMap L S) := by
    rw [← hσ, ← AlgEquiv.smul_def, ValuationSubring.smul_mem_pointwise_smul_iff]
  have h2 : σ.liftNormal S y = algebraMap L S (σ ⟨y, hy⟩) :=
    AlgEquiv.liftNormal_commutes σ S ⟨y, hy⟩
  rw [h2]
  exact h1
theorem exists_algEquiv_apply_mem_iff_of_comap_eq [IsGalois F S] {W₁ W₂ : ValuationSubring S}
    (h : W₁.comap (algebraMap F S) = W₂.comap (algebraMap F S)) :
    ∃ τ : S ≃ₐ[F] S, ∀ y, τ y ∈ W₂ ↔ y ∈ W₁ := by
  classical
  have hclosed : ∀ y : S, IsClosed {τ : S ≃ₐ[F] S | τ y ∈ W₂ ↔ y ∈ W₁} := by
    intro y
    rw [← isOpen_compl_iff, Set.compl_setOf]
    exact isOpen_setOf_apply y fun z => ¬(z ∈ W₂ ↔ y ∈ W₁)
  have hfin : ∀ u : Finset S,
      (Set.univ ∩ ⋂ y ∈ u, {τ : S ≃ₐ[F] S | τ y ∈ W₂ ↔ y ∈ W₁}).Nonempty := by
    intro u
    haveI : Finite (u : Set S) := u.finite_toSet.to_subtype
    obtain ⟨τ, hτ⟩ := exists_algEquiv_forall_mem_apply_mem_iff
      (FiniteGaloisIntermediateField.adjoin F (u : Set S)).toIntermediateField h
    refine ⟨τ, Set.mem_univ _, Set.mem_iInter₂.2 fun y hy => hτ y ?_⟩
    exact FiniteGaloisIntermediateField.subset_adjoin F (u : Set S) (Finset.mem_coe.2 hy)
  obtain ⟨τ, -, hτ⟩ := isCompact_univ.inter_iInter_nonempty
    (fun y : S => {τ : S ≃ₐ[F] S | τ y ∈ W₂ ↔ y ∈ W₁}) hclosed hfin
  exact ⟨τ, fun y => Set.mem_iInter.1 hτ y⟩
end Krull
section Lift
variable {F M S : Type*} [Field F] [Field M] [Field S] [Algebra F M] [Algebra F S] [Algebra M S]
  [IsScalarTower F M S] [IsGalois F S]
theorem exists_mem_decompositionSubgroup_algebraMap_eq (V : ValuationSubring S)
    {σ : M ≃ₐ[F] M} (hσ : σ ∈ (V.comap (algebraMap M S)).decompositionSubgroup F) :
    ∃ τ ∈ V.decompositionSubgroup F, ∀ m, τ (algebraMap M S m) = algebraMap M S (σ m) := by
  have : IsGalois M S := IsGalois.tower_top_of_isGalois F M S
  have hcomap : (σ.liftNormal S • V).comap (algebraMap M S) = V.comap (algebraMap M S) := by
    ext m
    obtain ⟨m', rfl⟩ := σ.surjective m
    rw [apply_mem_iff_of_mem_decompositionSubgroup hσ m', ValuationSubring.mem_comap,
      ValuationSubring.mem_comap, ← AlgEquiv.liftNormal_commutes σ S, ← AlgEquiv.smul_def,
      ValuationSubring.smul_mem_pointwise_smul_iff]
  obtain ⟨ρ, hρ⟩ := exists_algEquiv_apply_mem_iff_of_comap_eq hcomap
  refine ⟨ρ.restrictScalars F * σ.liftNormal S,
    (mem_decompositionSubgroup_iff V _).2 fun y => ?_, fun m => ?_⟩
  · rw [AlgEquiv.mul_apply, AlgEquiv.restrictScalars_apply, hρ, ← AlgEquiv.smul_def,
      ValuationSubring.smul_mem_pointwise_smul_iff]
  · rw [AlgEquiv.mul_apply, AlgEquiv.restrictScalars_apply, AlgEquiv.liftNormal_commutes,
      AlgEquiv.commutes]
theorem algebraMap_mem_fixedField_decompositionSubgroup_iff [Normal F M] (V : ValuationSubring S)
    (m : M) : algebraMap M S m ∈ fixedField (V.decompositionSubgroup F) ↔
      m ∈ fixedField ((V.comap (algebraMap M S)).decompositionSubgroup F) := by
  constructor
  · intro h
    rw [mem_fixedField_iff]
    intro σ hσ
    obtain ⟨τ, hτ, hτm⟩ := exists_mem_decompositionSubgroup_algebraMap_eq V hσ
    have h1 := (mem_fixedField_iff _ _).1 h τ hτ
    rw [hτm] at h1
    exact (algebraMap M S).injective h1
  · intro h
    rw [mem_fixedField_iff]
    intro τ hτ
    have hres : τ.restrictNormal M ∈ (V.comap (algebraMap M S)).decompositionSubgroup F := by
      rw [mem_decompositionSubgroup_iff]
      intro m'
      rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap,
        AlgEquiv.restrictNormal_commutes]
      exact apply_mem_iff_of_mem_decompositionSubgroup hτ _
    have h1 := (mem_fixedField_iff _ _).1 h _ hres
    have h2 := AlgEquiv.restrictNormal_commutes τ M m
    rw [h1] at h2
    exact h2.symm
end Lift
section Immediate
variable {F S : Type*} [Field F] [Field S] [Algebra F S] [IsGalois F S]
theorem exists_valuation_algebraMap_eq_of_mem_fixedField_decompositionSubgroup
    {V : ValuationSubring S} {y : S} (hy : y ∈ fixedField (V.decompositionSubgroup F)) :
    ∃ c : F, V.valuation (algebraMap F S c) = V.valuation y := by
  obtain ⟨M, hM⟩ : ∃ M : FiniteGaloisIntermediateField F S, y ∈ M.toIntermediateField :=
    ⟨FiniteGaloisIntermediateField.adjoin F ({y} : Set S),
      FiniteGaloisIntermediateField.subset_adjoin F ({y} : Set S) (Set.mem_singleton y)⟩
  have hyD := (algebraMap_mem_fixedField_decompositionSubgroup_iff
    (M := M.toIntermediateField) V ⟨y, hM⟩).1 hy
  obtain ⟨c, hc⟩ := exists_valuation_algebraMap_eq_of_mem_decompositionField hyD
  refine ⟨c, ?_⟩
  rw [valuation_comap_eq_iff, ← IsScalarTower.algebraMap_apply] at hc
  exact hc
end Immediate
section Henselization
variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsSepClosed Ω]
theorem exists_valuation_algebraMap_eq_of_mem_henselizationOver (W : ValuationSubring Ω)
    {x : Ω} (hx : x ∈ henselizationOver (F := F) W) :
    ∃ c : F, W.valuation (algebraMap F Ω c) = W.valuation x := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨c, hc⟩ := exists_valuation_algebraMap_eq_of_mem_fixedField_decompositionSubgroup
    (F := F) (V := W.comap (algebraMap (separableClosure F Ω) Ω)) hy
  refine ⟨c, ?_⟩
  rw [valuation_comap_eq_iff, ← IsScalarTower.algebraMap_apply] at hc
  exact hc
end Henselization
end Singularity
end

-- Singularity.Valuation.T1DescentAssembly
section
open Polynomial IntermediateField IsLocalRing
open scoped algebraAdjoinAdjoin
namespace Singularity
namespace T1DescentAssembly
universe u
section Comap
variable {K L : Type*} [Field K] [Field L]
theorem valuation_le_iff_of_comap_eq {A : ValuationSubring L} {B : ValuationSubring K}
    {f : K →+* L} (h : A.comap f = B) (a b : K) :
    B.valuation a ≤ B.valuation b ↔ A.valuation (f a) ≤ A.valuation (f b) := by
  subst h
  exact Valuation.isEquiv_of_val_le_one (v := (A.comap f).valuation) (v' := A.valuation.comap f)
    (fun x => by
      rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff,
        ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap]) a b
theorem valuation_lt_iff_of_comap_eq {A : ValuationSubring L} {B : ValuationSubring K}
    {f : K →+* L} (h : A.comap f = B) (a b : K) :
    B.valuation a < B.valuation b ↔ A.valuation (f a) < A.valuation (f b) := by
  rw [← not_le, ← not_le, valuation_le_iff_of_comap_eq h]
theorem valuation_eq_iff_of_comap_eq {A : ValuationSubring L} {B : ValuationSubring K}
    {f : K →+* L} (h : A.comap f = B) (a b : K) :
    B.valuation a = B.valuation b ↔ A.valuation (f a) = A.valuation (f b) := by
  rw [le_antisymm_iff, le_antisymm_iff, valuation_le_iff_of_comap_eq h,
    valuation_le_iff_of_comap_eq h]
theorem valuation_eq_one_iff_of_comap_eq {A : ValuationSubring L} {B : ValuationSubring K}
    {f : K →+* L} (h : A.comap f = B) (a : K) :
    B.valuation a = 1 ↔ A.valuation (f a) = 1 := by
  have := valuation_eq_iff_of_comap_eq h a 1
  rwa [map_one, map_one, map_one] at this
end Comap
section Defs
variable {Ω : Type*} [Field Ω]
def HasFreeValues (W : ValuationSubring Ω) {n : ℕ} (z : Fin n → Ω) : Prop :=
  ∀ a : Fin n → ℤ, W.valuation (laurentMonomial z a) = 1 → a = 0
variable [IsAlgClosed Ω] {k : Type*} [Field k] [Algebra k Ω] {W : ValuationSubring Ω} {n : ℕ}
  {z : Fin n → Ω} {L : IntermediateField k Ω} {θ : Ω}
end Defs
end T1DescentAssembly
end Singularity
end

-- Singularity.Algebra.PBasis
section
namespace Singularity.Algebra
variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K] (p : ℕ)
def pSubring : Subring K :=
  Subring.closure (Set.range (algebraMap k K) ∪ Set.range fun a : K => a ^ p)
variable {k p}
def pMonomial (B : Finset K) (α : B → Fin p) : K :=
  ∏ b : B, (b : K) ^ (α b : ℕ)
def IsPBasis (k : Type*) [Field k] [Algebra k K] (p : ℕ) (B : Finset K) : Prop :=
  LinearIndependent (pSubring (K := K) k p) (pMonomial (p := p) B) ∧
    ⊤ ≤ Submodule.span (pSubring (K := K) k p) (Set.range (pMonomial (p := p) B))
theorem finrank_pSubring_eq {B : Finset K} (hB : IsPBasis k p B) :
    Module.finrank (pSubring (K := K) k p) K = p ^ B.card := by
  classical
  have : Nontrivial (pSubring (K := K) k p) :=
    ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hB.1 hB.2), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe]
end Singularity.Algebra
end

-- Singularity.Algebra.PBasisDifferentials
section
namespace Singularity.Algebra
variable {k K M : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ}
  [AddCommGroup M] [Module K M] [Module k M]
theorem derivation_map_pSubring [CharP K p] (D : Derivation k K M) {x : K}
    (hx : x ∈ pSubring (K := K) k p) : D x = 0 := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨r, rfl⟩ | ⟨a, rfl⟩
    · exact D.map_algebraMap r
    · rw [D.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul]
  | zero => exact D.map_zero
  | one => exact D.map_one_eq_zero
  | add x y _ _ hx hy => rw [D.map_add, hx, hy, add_zero]
  | neg x _ hx => rw [D.map_neg, hx, neg_zero]
  | mul x y _ _ hx hy => rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
theorem derivation_map_pSubring_mul [CharP K p] (D : Derivation k K M)
    (c : pSubring (K := K) k p) (x : K) : D ((c : K) * x) = (c : K) • D x := by
  rw [D.leibniz, derivation_map_pSubring D c.2, smul_zero, add_zero]
theorem derivation_pMonomial_mem_span (D : Derivation k K M) (B : Finset K) (α : B → Fin p) :
    D (pMonomial B α) ∈ Submodule.span K (Set.range fun b : B => D (b : K)) := by
  classical
  unfold pMonomial
  induction (Finset.univ : Finset B) using Finset.induction_on with
  | empty => rw [Finset.prod_empty, D.map_one_eq_zero]; exact zero_mem _
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, D.leibniz, D.leibniz_pow]
    refine add_mem (Submodule.smul_mem _ _ ih) (Submodule.smul_mem _ _ ?_)
    rw [← Nat.cast_smul_eq_nsmul K]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩))
theorem derivation_mem_span_pBasis [CharP K p] {B : Finset K} (hB : IsPBasis k p B)
    (D : Derivation k K M) (x : K) :
    D x ∈ Submodule.span K (Set.range fun b : B => D (b : K)) := by
  have hx := hB.2 (Submodule.mem_top (x := x))
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨α, rfl⟩ := hy
    exact derivation_pMonomial_mem_span D B α
  | zero => rw [D.map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [D.map_add]; exact add_mem hy hz
  | smul c y _ hy =>
    rw [Subring.smul_def, smul_eq_mul, derivation_map_pSubring_mul D c y]
    exact Submodule.smul_mem _ _ hy
theorem span_D_pBasis [CharP K p] {B : Finset K} (hB : IsPBasis k p B) :
    Submodule.span K (Set.range fun b : B => KaehlerDifferential.D k K b) = ⊤ := by
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact derivation_mem_span_pBasis hB (KaehlerDifferential.D k K) x
end Singularity.Algebra
end

-- Singularity.Algebra.PBasisExistence
section
namespace Singularity.Algebra
open MvPolynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ}
section Construction
variable (k p) (B : Finset K)
noncomputable def pEval : MvPolynomial B (pSubring (K := K) k p) →ₐ[pSubring (K := K) k p] K :=
  aeval fun b : B => (b : K)
noncomputable def pMonomialPoly (α : B → Fin p) : MvPolynomial B (pSubring (K := K) k p) :=
  ∏ b : B, X b ^ (α b : ℕ)
noncomputable def pPolyDer (f : B → K) (P : MvPolynomial B (pSubring (K := K) k p)) : K :=
  ∑ b : B, f b * pEval k p B (pderiv b P)
variable {k p B}
theorem pEval_pMonomialPoly (α : B → Fin p) :
    pEval k p B (pMonomialPoly k p B α) = pMonomial B α := by
  simp [pEval, pMonomialPoly, pMonomial, map_prod]
theorem pPolyDer_mul (f : B → K) (P Q : MvPolynomial B (pSubring (K := K) k p)) :
    pPolyDer k p B f (P * Q) =
      pEval k p B P * pPolyDer k p B f Q + pEval k p B Q * pPolyDer k p B f P := by
  simp only [pPolyDer, Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun b _ => by ring
theorem pPolyDer_smul (f : B → K) (a : pSubring (K := K) k p)
    (P : MvPolynomial B (pSubring (K := K) k p)) :
    pPolyDer k p B f (a • P) = (a : K) * pPolyDer k p B f P := by
  rw [pPolyDer, pPolyDer, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [(pderiv b).map_smul, map_smul, Algebra.smul_def]
  change f b * ((a : K) * _) = _
  ring
theorem pPolyDer_pow_char [CharP K p] (f : B → K) (Q : MvPolynomial B (pSubring (K := K) k p)) :
    pPolyDer k p B f (Q ^ p) = 0 := by
  simp [pPolyDer, Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero]
theorem pPolyDer_X (f : B → K) (b : B) : pPolyDer k p B f (X b) = f b := by
  classical
  rw [pPolyDer, Finset.sum_eq_single b]
  · simp
  · intro c _ hc
    simp [pderiv_X, Ne.symm hc]
  · simp
end Construction
variable {B : Finset K}
noncomputable def pBasisDerLinear (hB : IsPBasis k p B) (f : B → K) :
    K →ₗ[pSubring (K := K) k p] K :=
  (Module.Basis.mk hB.1 hB.2).constr (pSubring (K := K) k p)
    fun α => pPolyDer k p B f (pMonomialPoly k p B α)
theorem pBasisDerLinear_pMonomial (hB : IsPBasis k p B) (f : B → K) (α : B → Fin p) :
    pBasisDerLinear hB f (pMonomial B α) = pPolyDer k p B f (pMonomialPoly k p B α) := by
  have := (Module.Basis.mk hB.1 hB.2).constr_basis (pSubring (K := K) k p)
    (fun α => pPolyDer k p B f (pMonomialPoly k p B α)) α
  rwa [Module.Basis.mk_apply] at this
theorem pBasisDerLinear_pEval [CharP K p] [NeZero p] (hB : IsPBasis k p B) (f : B → K)
    (P : MvPolynomial B (pSubring (K := K) k p)) :
    pBasisDerLinear hB f (pEval k p B P) = pPolyDer k p B f P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    have hu : monomial u a = a • ∏ b : B, (X b : MvPolynomial B (pSubring (K := K) k p)) ^ u b := by
      rw [monomial_eq, C_mul', Finsupp.prod_fintype]
      intro b; rw [pow_zero]
    rw [hu, map_smul, map_smul, pPolyDer_smul]
    congr 1
    obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial B (pSubring (K := K) k p), Q = ∏ b : B, X b ^ (u b / p) :=
      ⟨_, rfl⟩
    obtain ⟨α, hα⟩ : ∃ α : B → Fin p, ∀ b, (α b : ℕ) = u b % p :=
      ⟨fun b => ⟨u b % p, Nat.mod_lt _ (NeZero.pos p)⟩, fun _ => rfl⟩
    have hd : ∏ b : B, (X b : MvPolynomial B (pSubring (K := K) k p)) ^ u b =
        Q ^ p * pMonomialPoly k p B α := by
      rw [hQ, pMonomialPoly, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [hα, ← pow_mul, ← pow_add, Nat.div_add_mod']
    have hc : pEval k p B Q ^ p ∈ pSubring (K := K) k p :=
      Subring.subset_closure (Or.inr ⟨_, rfl⟩)
    rw [hd, pPolyDer_mul, pPolyDer_pow_char, mul_zero, add_zero, map_mul, map_pow,
      pEval_pMonomialPoly]
    have : pEval k p B Q ^ p * pMonomial B α =
        (⟨pEval k p B Q ^ p, hc⟩ : pSubring (K := K) k p) • pMonomial B α := rfl
    rw [this, map_smul, pBasisDerLinear_pMonomial]
    rfl
  | add P Q hP hQ =>
    rw [map_add, map_add, hP, hQ, pPolyDer, pPolyDer, pPolyDer, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_add, map_add, mul_add]
theorem pEval_surjective (hB : IsPBasis k p B) (x : K) :
    ∃ P, pEval k p B P = x := by
  classical
  refine ⟨∑ α, (Module.Basis.mk hB.1 hB.2).repr x α • pMonomialPoly k p B α, ?_⟩
  rw [map_sum]
  conv_rhs => rw [← (Module.Basis.mk hB.1 hB.2).sum_repr x]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, pEval_pMonomialPoly, Module.Basis.mk_apply]
noncomputable def pBasisDerivation [CharP K p] [NeZero p] (hB : IsPBasis k p B) (f : B → K) :
    Derivation k K K :=
  Derivation.mk'
    { toFun := pBasisDerLinear hB f
      map_add' := map_add _
      map_smul' := fun c x => by
        have hc : algebraMap k K c ∈ pSubring (K := K) k p :=
          Subring.subset_closure (Or.inl ⟨c, rfl⟩)
        have : c • x = (⟨algebraMap k K c, hc⟩ : pSubring (K := K) k p) • x := by
          rw [Algebra.smul_def]; rfl
        rw [this, map_smul, RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
        rfl }
    fun x y => by
      obtain ⟨P, rfl⟩ := pEval_surjective hB x
      obtain ⟨Q, rfl⟩ := pEval_surjective hB y
      change pBasisDerLinear hB f _ = _ • pBasisDerLinear hB f _ + _ • pBasisDerLinear hB f _
      rw [← map_mul, pBasisDerLinear_pEval, pBasisDerLinear_pEval, pBasisDerLinear_pEval,
        pPolyDer_mul, smul_eq_mul, smul_eq_mul]
theorem pBasisDerivation_apply [CharP K p] [NeZero p] (hB : IsPBasis k p B) (f : B → K) (b : B) :
    pBasisDerivation hB f b = f b := by
  change pBasisDerLinear hB f (b : K) = f b
  have : (b : K) = pEval k p B (X b) := by simp [pEval]
  rw [this, pBasisDerLinear_pEval, pPolyDer_X]
theorem linearIndependent_D_pBasis [CharP K p] [NeZero p] (hB : IsPBasis k p B) :
    LinearIndependent K fun b : B => KaehlerDifferential.D k K b := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  let D := pBasisDerivation hB fun b => if b = i then (1 : K) else 0
  have := congrArg D.liftKaehlerDifferential hg
  rw [map_sum, map_zero, Finset.sum_eq_single i] at this
  · simpa [Derivation.liftKaehlerDifferential_comp_D, D, pBasisDerivation_apply] using this
  · intro j _ hj
    simp [Derivation.liftKaehlerDifferential_comp_D, D, pBasisDerivation_apply, hj]
  · intro h; exact absurd hi h
theorem finrank_kaehler_eq_card [CharP K p] [NeZero p] (hB : IsPBasis k p B) :
    Module.finrank K (Ω[K⁄k]) = B.card := by
  have := finrank_span_eq_card (linearIndependent_D_pBasis hB)
  rwa [span_D_pBasis hB, finrank_top, Fintype.card_coe] at this
end Singularity.Algebra
end

-- Singularity.Algebra.PIndependence
section
namespace Singularity.Algebra
open Polynomial Module
variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ}
theorem pow_mem_pSubring (a : K) : a ^ p ∈ pSubring (K := K) k p :=
  Subring.subset_closure (Or.inr ⟨a, rfl⟩)
theorem isField_pSubring (hp : p ≠ 0) : IsField (pSubring (K := K) k p) where
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
  mul_comm a b := mul_comm a b
  mul_inv_cancel {a} ha := by
    have ha' : (a : K) ≠ 0 := fun h => ha (Subtype.ext h)
    refine ⟨⟨(a : K) ^ (p - 1) * ((a : K)⁻¹) ^ p,
      Subring.mul_mem _ (Subring.pow_mem _ a.2 _) (pow_mem_pSubring _)⟩, Subtype.ext ?_⟩
    show (a : K) * ((a : K) ^ (p - 1) * ((a : K)⁻¹) ^ p) = 1
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hp), ← mul_pow,
      mul_inv_cancel₀ ha', one_pow]
noncomputable instance instFieldPSubring [hp : Fact p.Prime] : Field (pSubring (K := K) k p) :=
  (isField_pSubring hp.out.ne_zero).toField
def IsPIndependent (k : Type*) [Field k] [Algebra k K] (p : ℕ) (B : Finset K) : Prop :=
  LinearIndependent (pSubring (K := K) k p) (pMonomial (p := p) B)
theorem pMonomial_mem_adjoin {R : Subring K} (S : Finset K) (α : S → Fin p) :
    pMonomial S α ∈ Algebra.adjoin R (S : Set K) :=
  prod_mem fun b _ => Subalgebra.pow_mem _ (Algebra.subset_adjoin b.2) _
private theorem pMonomial_update [DecidableEq K] (S : Finset K) (α : S → Fin p) (b : S)
    (i : Fin p) : pMonomial S (Function.update α b i) =
      (b : K) ^ (i : ℕ) * ∏ c ∈ Finset.univ.erase b, (c : K) ^ (α c : ℕ) := by
  rw [pMonomial, ← Finset.mul_prod_erase _ _ (Finset.mem_univ b), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun c hc => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
theorem adjoin_le_span_pMonomial_of_pow_mem (hp : 0 < p) (R : Subring K) (S : Finset K)
    (hS : ∀ b ∈ S, b ^ p ∈ R) :
    Subalgebra.toSubmodule (Algebra.adjoin R (S : Set K)) ≤
      Submodule.span R (Set.range (pMonomial (p := p) S)) := by
  classical
  set M := Submodule.span R (Set.range (pMonomial (p := p) S))
  have h1 : (1 : K) ∈ M := by
    have : pMonomial S (fun _ => (⟨0, hp⟩ : Fin p)) = 1 := by simp [pMonomial]
    exact this ▸ Submodule.subset_span ⟨_, rfl⟩
  have hmono : ∀ b ∈ S, ∀ α : S → Fin p, b * pMonomial S α ∈ M := by
    intro b hb α
    set b' : S := ⟨b, hb⟩
    have hα : pMonomial S α = b ^ (α b' : ℕ) * ∏ c ∈ Finset.univ.erase b', (c : K) ^ (α c : ℕ) := by
      rw [← pMonomial_update S α b' (α b'), Function.update_eq_self]
    by_cases hlt : (α b' : ℕ) + 1 < p
    · have := pMonomial_update S α b' ⟨(α b' : ℕ) + 1, hlt⟩
      rw [hα, ← mul_assoc, ← pow_succ']
      rw [← this]
      exact Submodule.subset_span ⟨_, rfl⟩
    · have heq : (α b' : ℕ) + 1 = p := by have := (α b').2; omega
      have := pMonomial_update S α b' ⟨0, hp⟩
      rw [pow_zero, one_mul] at this
      rw [hα, ← mul_assoc, ← pow_succ', heq, ← this]
      exact M.smul_mem (⟨b ^ p, hS b hb⟩ : R) (Submodule.subset_span ⟨_, rfl⟩)
  have hmul : ∀ b ∈ S, ∀ z ∈ M, b * z ∈ M := by
    intro b hb z hz
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨α, rfl⟩ := hz; exact hmono b hb α
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact M.smul_mem r hx
  have key : ∀ x ∈ Algebra.adjoin R (S : Set K), ∀ z ∈ M, x * z ∈ M := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hmul x hx
    | algebraMap r =>
      intro z hz
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact M.smul_mem r hz
    | add x y _ _ hx hy => intro z hz; rw [add_mul]; exact add_mem (hx z hz) (hy z hz)
    | mul x y _ _ hx hy => intro z hz; rw [mul_assoc]; exact hx _ (hy z hz)
  intro x hx
  have := key x hx 1 h1
  rwa [mul_one] at this
theorem adjoin_le_span_pMonomial [Fact p.Prime] (S : Finset K) :
    Subalgebra.toSubmodule (Algebra.adjoin (pSubring (K := K) k p) (S : Set K)) ≤
      Submodule.span (pSubring (K := K) k p) (Set.range (pMonomial (p := p) S)) :=
  adjoin_le_span_pMonomial_of_pow_mem (Fact.out : p.Prime).pos _ S fun b _ => pow_mem_pSubring b
theorem span_pMonomial_eq [Fact p.Prime] (S : Finset K) :
    Submodule.span (pSubring (K := K) k p) (Set.range (pMonomial (p := p) S)) =
      Subalgebra.toSubmodule (Algebra.adjoin (pSubring (K := K) k p) (S : Set K)) :=
  le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨α, rfl⟩; exact pMonomial_mem_adjoin S α))
    (adjoin_le_span_pMonomial S)
theorem isIntegral_pSubring [hp : Fact p.Prime] (x : K) :
    IsIntegral (pSubring (K := K) k p) x := by
  refine ⟨X ^ p - C ⟨x ^ p, pow_mem_pSubring x⟩, monic_X_pow_sub_C _ hp.out.ne_zero, ?_⟩
  rw [eval₂_sub, eval₂_X_pow, eval₂_C]
  exact sub_eq_zero.mpr rfl
theorem adjoin_toSubalgebra_pSubring [Fact p.Prime] (S : Set K) :
    (IntermediateField.adjoin (pSubring (K := K) k p) S).toSubalgebra =
      Algebra.adjoin (pSubring (K := K) k p) S :=
  IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x _ => (isIntegral_pSubring x).isAlgebraic
theorem finrank_adjoin_eq [Fact p.Prime] (S : Finset K) :
    finrank (pSubring (K := K) k p) (IntermediateField.adjoin (pSubring (K := K) k p) (S : Set K)) =
      (Set.range (pMonomial (p := p) S)).finrank (pSubring (K := K) k p) := by
  rw [Set.finrank, span_pMonomial_eq, ← adjoin_toSubalgebra_pSubring, Subalgebra.finrank_toSubmodule,
    IntermediateField.finrank_eq_finrank_subalgebra]
theorem isPIndependent_iff_finrank [Fact p.Prime] (B : Finset K) :
    IsPIndependent k p B ↔
      finrank (pSubring (K := K) k p) (IntermediateField.adjoin (pSubring (K := K) k p) (B : Set K)) =
        p ^ B.card := by
  classical
  rw [IsPIndependent, linearIndependent_iff_card_eq_finrank_span, finrank_adjoin_eq]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  exact eq_comm
theorem finrank_adjoin_insert [hp : Fact p.Prime] [CharP K p] [DecidableEq K] {S : Finset K} {b : K}
    (hb : b ∉ IntermediateField.adjoin (pSubring (K := K) k p) (S : Set K)) :
    finrank (pSubring (K := K) k p)
        (IntermediateField.adjoin (pSubring (K := K) k p) ((insert b S : Finset K) : Set K)) =
      p * finrank (pSubring (K := K) k p)
        (IntermediateField.adjoin (pSubring (K := K) k p) (S : Set K)) := by
  set E := IntermediateField.adjoin (pSubring (K := K) k p) (S : Set K) with hE
  have hle : E ≤ IntermediateField.adjoin (pSubring (K := K) k p) ((insert b S : Finset K) : Set K) :=
    IntermediateField.adjoin.mono _ _ _ (by rw [Finset.coe_insert]; exact Set.subset_insert _ _)
  rw [← IntermediateField.relfinrank_bot_left, ← IntermediateField.relfinrank_bot_left,
    ← IntermediateField.relfinrank_mul_relfinrank bot_le hle, mul_comm]
  congr 1
  rw [IntermediateField.relfinrank_eq_finrank_of_le hle]
  have heq : IntermediateField.extendScalars hle = IntermediateField.adjoin E {b} := by
    apply IntermediateField.restrictScalars_injective (pSubring (K := K) k p)
    rw [IntermediateField.extendScalars_restrictScalars, hE, IntermediateField.adjoin_adjoin_left,
      Finset.coe_insert, Set.union_singleton]
  rw [heq]
  have hbp : b ^ p ∈ E := E.algebraMap_mem (⟨b ^ p, pow_mem_pSubring b⟩ : pSubring (K := K) k p)
  have hirr : Irreducible (X ^ p - C (⟨b ^ p, hbp⟩ : E)) := by
    refine X_pow_sub_C_irreducible_of_prime hp.out fun c hc => hb ?_
    have h1 : (c : K) ^ p = b ^ p := by simpa using congrArg Subtype.val hc
    have h2 : ((c : K) - b) ^ p = 0 := by rw [sub_pow_char, h1, sub_self]
    have h3 : (c : K) = b := sub_eq_zero.mp ((pow_eq_zero_iff hp.out.ne_zero).mp h2)
    exact h3 ▸ c.2
  have hmin : X ^ p - C (⟨b ^ p, hbp⟩ : E) = minpoly E b :=
    minpoly.eq_of_irreducible_of_monic hirr (by simp [IntermediateField.algebraMap_apply])
      (monic_X_pow_sub_C _ hp.out.ne_zero)
  rw [IntermediateField.adjoin.finrank ((isIntegral_pSubring (k := k) (p := p) b).tower_top (A := E)), ← hmin,
    natDegree_X_pow_sub_C]
theorem finrank_adjoin_le_finrank [Fact p.Prime] [FiniteDimensional (pSubring (K := K) k p) K]
    (S : Finset K) :
    finrank (pSubring (K := K) k p) (IntermediateField.adjoin (pSubring (K := K) k p) (S : Set K)) ≤
      finrank (pSubring (K := K) k p) K := by
  rw [finrank_adjoin_eq]
  exact Submodule.finrank_le _
theorem IsPIndependent.exists_isPBasis_superset [hp : Fact p.Prime] [CharP K p]
    [FiniteDimensional (pSubring (K := K) k p) K] {B : Finset K} (hB : IsPIndependent k p B) :
    ∃ B' : Finset K, B ⊆ B' ∧ IsPBasis k p B' := by
  classical
  suffices H : ∀ n, ∀ B : Finset K, finrank (pSubring (K := K) k p) K -
      finrank (pSubring (K := K) k p) (IntermediateField.adjoin (pSubring (K := K) k p) (B : Set K)) = n →
      IsPIndependent k p B → ∃ B' : Finset K, B ⊆ B' ∧ IsPBasis k p B' from H _ B rfl hB
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hn hB
  by_cases htop : ∀ x : K, x ∈ IntermediateField.adjoin (pSubring (K := K) k p) (B : Set K)
  · refine ⟨B, subset_rfl, hB, ?_⟩
    rw [span_pMonomial_eq, ← adjoin_toSubalgebra_pSubring]
    intro x _
    exact htop x
  · push Not at htop
    obtain ⟨x, hx⟩ := htop
    have hxB : x ∉ B := fun h => hx (IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr h))
    have hB1 : IsPIndependent k p (insert x B) := by
      rw [isPIndependent_iff_finrank] at hB ⊢
      rw [finrank_adjoin_insert hx, hB, Finset.card_insert_of_notMem hxB, pow_succ']
    have hlt : finrank (pSubring (K := K) k p) K - finrank (pSubring (K := K) k p)
        (IntermediateField.adjoin (pSubring (K := K) k p) ((insert x B : Finset K) : Set K)) < n := by
      have h1 := finrank_adjoin_le_finrank (k := k) (p := p) (insert x B)
      rw [finrank_adjoin_insert hx] at h1 ⊢
      have h0 : 0 < finrank (pSubring (K := K) k p)
          (IntermediateField.adjoin (pSubring (K := K) k p) (B : Set K)) := by
        rw [(isPIndependent_iff_finrank B).mp hB]; exact pow_pos hp.out.pos _
      have h2 : finrank (pSubring (K := K) k p)
          (IntermediateField.adjoin (pSubring (K := K) k p) (B : Set K)) <
          p * finrank (pSubring (K := K) k p)
            (IntermediateField.adjoin (pSubring (K := K) k p) (B : Set K)) := by
        have := hp.out.two_le; nlinarith
      rw [← hn]
      generalize p * finrank (pSubring (K := K) k p)
        (IntermediateField.adjoin (pSubring (K := K) k p) (B : Set K)) = m at *
      omega
    obtain ⟨B', hB', h'⟩ := ih _ hlt (insert x B) rfl hB1
    exact ⟨B', (Finset.subset_insert x B).trans hB', h'⟩
theorem exists_isPBasis [Fact p.Prime] [CharP K p] [FiniteDimensional (pSubring (K := K) k p) K] :
    ∃ B : Finset K, IsPBasis k p B := by
  have h0 : IsPIndependent k p (∅ : Finset K) := by
    rw [isPIndependent_iff_finrank]
    simp [IntermediateField.adjoin_empty]
  obtain ⟨B, -, hB⟩ := h0.exists_isPBasis_superset
  exact ⟨B, hB⟩
end Singularity.Algebra
end

-- Singularity.Algebra.PBasisSeparable
section
namespace Singularity.Algebra
open MvPolynomial Module
variable {p : ℕ}
section Separable
variable (M L : Type*) [Field M] [Field L] [Algebra M L]
theorem pSubring_eq_top_of_isSeparable [hp : Fact p.Prime] [CharP L p] [Algebra.IsSeparable M L] :
    pSubring (K := L) M p = ⊤ := by
  have : CharP M p := (Algebra.charP_iff M L p).mpr inferInstance
  have h := Field.span_map_pow_expChar_pow_eq_top_of_isSeparable p 1 (F := M)
    (v := fun x : L => x) (by rw [Set.range_id', Submodule.span_univ])
  suffices key : ∀ x : L, x ∈ pSubring (K := L) M p from eq_top_iff.mpr fun x _ => key x
  intro x
  have hx : x ∈ Submodule.span M (Set.range fun y : L => y ^ p ^ 1) := h ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, rfl⟩ := hy
    change z ^ p ^ 1 ∈ _
    rw [pow_one]
    exact pow_mem_pSubring z
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul c y _ hy =>
    rw [Algebra.smul_def]
    exact mul_mem (Subring.subset_closure (Or.inl ⟨c, rfl⟩)) hy
end Separable
section Etale
theorem finrank_kaehler_eq_of_formallyEtale (k A L : Type*) [CommRing k] [CommRing A] [Nontrivial A]
    [Field L] [Algebra k A] [Algebra k L] [Algebra A L] [IsScalarTower k A L]
    [Algebra.FormallyEtale A L] [Module.Free A (Ω[A⁄k])] :
    finrank L (Ω[L⁄k]) = finrank A (Ω[A⁄k]) := by
  rw [← (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A L).finrank_eq,
    Module.finrank_baseChange]
end Etale
section Criterion
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
theorem isPBasis_of_adjoin_eq_top [hp : Fact p.Prime] [CharP K p] {B : Finset K}
    (htop : IntermediateField.adjoin (pSubring (K := K) k p) (B : Set K) = ⊤)
    (hdim : finrank K (Ω[K⁄k]) = B.card) : IsPBasis k p B := by
  classical
  have hspan : ⊤ ≤ Submodule.span (pSubring (K := K) k p) (Set.range (pMonomial (p := p) B)) := by
    rw [span_pMonomial_eq, ← adjoin_toSubalgebra_pSubring, htop]
    intro x _
    trivial
  have : Module.Finite (pSubring (K := K) k p) K := by
    refine ⟨?_⟩
    rw [← top_le_iff.mp hspan]
    exact Submodule.fg_span (Set.finite_range _)
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨C, hC⟩ := exists_isPBasis (k := k) (p := p) (K := K)
  refine ⟨linearIndependent_of_top_le_span_of_card_eq_finrank hspan ?_, hspan⟩
  rw [finrank_pSubring_eq hC, ← finrank_kaehler_eq_card hC, hdim, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe]
end Criterion
section Transfer
variable {k M L : Type*} [Field k] [Field M] [Field L] [Algebra k M] [Algebra k L] [Algebra M L]
  [IsScalarTower k M L]
theorem algebraMap_mem_pSubring {x : M} (hx : x ∈ pSubring (K := M) k p) :
    algebraMap M L x ∈ pSubring (K := L) k p := by
  refine (Subring.closure_le (t := (pSubring (K := L) k p).comap (algebraMap M L))).mpr ?_ hx
  rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩)
  · change algebraMap M L (algebraMap k M c) ∈ pSubring (K := L) k p
    rw [← IsScalarTower.algebraMap_apply]
    exact Subring.subset_closure (Or.inl ⟨c, rfl⟩)
  · change algebraMap M L (a ^ p) ∈ pSubring (K := L) k p
    rw [map_pow]
    exact pow_mem_pSubring _
theorem IsPBasis.image_of_isSeparable [hp : Fact p.Prime] [CharP L p] [Algebra.IsSeparable M L]
    [DecidableEq L] {B : Finset M} (hB : IsPBasis k p B) :
    IsPBasis k p (B.image (algebraMap M L)) := by
  have : CharP M p := (Algebra.charP_iff M L p).mpr inferInstance
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Algebra.FormallyEtale M L := Algebra.FormallyEtale.of_isSeparable M L
  refine isPBasis_of_adjoin_eq_top ?_ ?_
  · set F := IntermediateField.adjoin (pSubring (K := L) k p)
      ((B.image (algebraMap M L) : Finset L) : Set L)
    have hM : ∀ m : M, algebraMap M L m ∈ F := by
      intro m
      have hm := hB.2 (Submodule.mem_top (x := m))
      induction hm using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨α, rfl⟩ := hy
        rw [pMonomial, map_prod]
        refine prod_mem fun b _ => ?_
        rw [map_pow]
        exact pow_mem (IntermediateField.subset_adjoin _ _
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ b.2))) _
      | zero => rw [map_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul c y _ hy =>
        rw [Subring.smul_def, smul_eq_mul, map_mul]
        exact mul_mem (F.algebraMap_mem ⟨_, algebraMap_mem_pSubring c.2⟩) hy
    refine eq_top_iff.mpr fun x _ => ?_
    have hx : x ∈ pSubring (K := L) M p := by
      rw [pSubring_eq_top_of_isSeparable M L]
      exact Subring.mem_top x
    refine (Subring.closure_le (t := F.toSubalgebra.toSubring)).mpr ?_ hx
    rintro _ (⟨m, rfl⟩ | ⟨a, rfl⟩)
    · exact hM m
    · exact F.algebraMap_mem ⟨a ^ p, pow_mem_pSubring a⟩
  · rw [finrank_kaehler_eq_of_formallyEtale k M L, finrank_kaehler_eq_card hB,
      Finset.card_image_of_injective _ (algebraMap M L).injective]
end Transfer
section RationalFunctions
variable (k σ E : Type*) [Field k] [Fintype σ] [Field E] [Algebra (MvPolynomial σ k) E]
  [IsFractionRing (MvPolynomial σ k) E] [Algebra k E] [IsScalarTower k (MvPolynomial σ k) E]
omit [Fintype σ] [Algebra k E] [IsScalarTower k (MvPolynomial σ k) E] in
theorem injective_algebraMap_X :
    Function.Injective fun i : σ => algebraMap (MvPolynomial σ k) E (X i) :=
  (IsFractionRing.injective (MvPolynomial σ k) E).comp MvPolynomial.X_injective
theorem isPBasis_image_X [hp : Fact p.Prime] [CharP E p] [DecidableEq E] :
    IsPBasis k p (Finset.univ.image fun i : σ => algebraMap (MvPolynomial σ k) E (X i)) := by
  refine isPBasis_of_adjoin_eq_top ?_ ?_
  · set F := IntermediateField.adjoin (pSubring (K := E) k p)
      ((Finset.univ.image fun i : σ => algebraMap (MvPolynomial σ k) E (X i) : Finset E) : Set E)
    have hA : ∀ a : MvPolynomial σ k, algebraMap (MvPolynomial σ k) E a ∈ F := by
      intro a
      induction a using MvPolynomial.induction_on with
      | C c =>
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
        exact F.algebraMap_mem ⟨_, Subring.subset_closure (Or.inl ⟨c, rfl⟩)⟩
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | mul_X a i ha =>
        rw [map_mul]
        exact mul_mem ha (IntermediateField.subset_adjoin _ _
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial σ k) x
    exact div_mem (hA a) (hA b)
  · have : Algebra.FormallyEtale (MvPolynomial σ k) E :=
      Algebra.FormallyEtale.of_isLocalization (Rₘ := E) (nonZeroDivisors (MvPolynomial σ k))
    have : Module.Free (MvPolynomial σ k) (Ω[MvPolynomial σ k⁄k]) :=
      Module.Free.of_basis (KaehlerDifferential.mvPolynomialBasis k σ)
    rw [finrank_kaehler_eq_of_formallyEtale k (MvPolynomial σ k) E,
      finrank_eq_card_basis (KaehlerDifferential.mvPolynomialBasis k σ),
      Finset.card_image_of_injective _ (injective_algebraMap_X k σ E), Finset.card_univ]
variable {K : Type*} [Field K] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
theorem isPBasis_of_isSeparable_fractionRing [hp : Fact p.Prime] [CharP K p]
    [Algebra.IsSeparable E K] [DecidableEq K] :
    IsPBasis k p
      (Finset.univ.image fun i : σ => algebraMap E K (algebraMap (MvPolynomial σ k) E (X i))) := by
  classical
  have : CharP E p := (Algebra.charP_iff E K p).mpr inferInstance
  have h := (isPBasis_image_X k σ E (p := p)).image_of_isSeparable (L := K)
  rwa [Finset.image_image] at h
end RationalFunctions
section AlgebraicIndependent
variable {k K σ : Type*} [Field k] [Field K] [Algebra k K] [Fintype σ] {t : σ → K}
omit [Fintype σ] in
theorem exists_isFractionRing_adjoin (ht : AlgebraicIndependent k t) :
    ∃ _ : Algebra (MvPolynomial σ k) (IntermediateField.adjoin k (Set.range t)),
      ∃ _ : IsFractionRing (MvPolynomial σ k) (IntermediateField.adjoin k (Set.range t)),
      ∃ _ : IsScalarTower k (MvPolynomial σ k) (IntermediateField.adjoin k (Set.range t)),
      ∀ i, ((algebraMap (MvPolynomial σ k) (IntermediateField.adjoin k (Set.range t)) (X i) :
        IntermediateField.adjoin k (Set.range t)) : K) = t i := by
  set E := IntermediateField.adjoin k (Set.range t)
  set e := ht.aevalEquivField
  let inst : Algebra (MvPolynomial σ k) E :=
    (e.toRingHom.comp (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)))).toAlgebra
  let e' : FractionRing (MvPolynomial σ k) ≃ₐ[MvPolynomial σ k] E :=
    { e.toRingEquiv with commutes' := fun _ => rfl }
  refine ⟨inst, IsFractionRing.of_algEquiv e', ?_, fun i => ?_⟩
  · refine IsScalarTower.of_algebraMap_eq fun c => ?_
    change algebraMap k E c =
      e (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (algebraMap k _ c))
    rw [← IsScalarTower.algebraMap_apply, e.commutes]
  · change ((e (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (X i)) : E) : K) =
      t i
    rw [ht.aevalEquivField_algebraMap_apply_coe, aeval_X]
theorem isPBasis_of_algebraicIndependent [hp : Fact p.Prime] [CharP K p]
    [DecidableEq K] (ht : AlgebraicIndependent k t)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K] :
    IsPBasis k p (Finset.univ.image t) := by
  obtain ⟨_, _, _, hX⟩ := exists_isFractionRing_adjoin ht
  have h := isPBasis_of_isSeparable_fractionRing (p := p) k σ
    (IntermediateField.adjoin k (Set.range t)) (K := K)
  have heq : (fun i : σ => algebraMap (IntermediateField.adjoin k (Set.range t)) K
      (algebraMap (MvPolynomial σ k) (IntermediateField.adjoin k (Set.range t)) (X i))) = t :=
    funext hX
  rwa [heq] at h
end AlgebraicIndependent
section Perfect
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
theorem pSubring_eq_frobenius_range [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP K p] :
    pSubring (K := K) k p = (frobenius K p).range := by
  refine le_antisymm (Subring.closure_le.mpr ?_) ?_
  · rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨c', hc'⟩ := surjective_frobenius k p c
      refine RingHom.mem_range.mpr ⟨algebraMap k K c', ?_⟩
      rw [frobenius_def, ← map_pow, ← hc', frobenius_def]
    · exact RingHom.mem_range.mpr ⟨a, rfl⟩
  · rintro _ ⟨a, rfl⟩
    exact pow_mem_pSubring a
end Perfect
end Singularity.Algebra
end

-- Singularity.Valuation.MonomialPBasisValues
section
namespace Singularity
section ValueGroup
variable {Γ₀ ι : Type*} [LinearOrderedCommGroupWithZero Γ₀] [Fintype ι]
theorem prod_zpow_add_of_ne_zero {g : ι → Γ₀} (hg : ∀ i, g i ≠ 0) (n n' : ι → ℤ) :
    ∏ i, g i ^ (n i + n' i) = (∏ i, g i ^ n i) * ∏ i, g i ^ n' i := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hg i) (n i) (n' i)
theorem prod_zpow_pow_eq_prod_zpow_mul (g : ι → Γ₀) (n : ι → ℤ) (k : ℕ) :
    (∏ i, g i ^ n i) ^ k = ∏ i, g i ^ (n i * k) := by
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => by rw [zpow_mul, zpow_natCast]
theorem prod_pow_mul_prod_zpow_pow (g : ι → Γ₀) (hg : ∀ i, g i ≠ 0) (c : ι → ℕ) (d : ι → ℤ)
    (k : ℕ) : (∏ i, g i ^ c i) * (∏ i, g i ^ d i) ^ k = ∏ i, g i ^ ((c i : ℤ) + d i * k) := by
  have h1 : ∏ i, g i ^ ((c i : ℤ) + d i * k) = (∏ i, g i ^ (c i : ℤ)) * ∏ i, g i ^ (d i * k) :=
    prod_zpow_add_of_ne_zero hg (fun i => (c i : ℤ)) (fun i => d i * k)
  have h2 : (∏ i, g i ^ d i) ^ k = ∏ i, g i ^ (d i * k) := prod_zpow_pow_eq_prod_zpow_mul g d k
  have h3 : ∏ i, g i ^ (c i : ℤ) = ∏ i, g i ^ c i :=
    Finset.prod_congr rfl fun i _ => zpow_natCast (g i) (c i)
  rw [h1, h2, h3]
theorem prod_zpow_mul_pow_ne {p : ℕ} (g : ι → Γ₀) (hg : ∀ i, g i ≠ 0)
    (hinj : ∀ n n' : ι → ℤ, ∏ i, g i ^ n i = ∏ i, g i ^ n' i → n = n')
    {e e' : ι → ℕ} (he : ∀ i, e i < p) (he' : ∀ i, e' i < p) (hne : e ≠ e') (a b : ι → ℤ) :
    (∏ i, g i ^ e i) * (∏ i, g i ^ a i) ^ p ≠ (∏ i, g i ^ e' i) * (∏ i, g i ^ b i) ^ p := by
  intro h
  rw [prod_pow_mul_prod_zpow_pow g hg e a p, prod_pow_mul_prod_zpow_pow g hg e' b p] at h
  apply hne
  funext i
  have hi : (e i : ℤ) + a i * p = (e' i : ℤ) + b i * p := congrFun (hinj _ _ h) i
  have h1 := he i
  have h2 := he' i
  have r1 : (e i : ℤ) % p = e i := Int.emod_eq_of_lt (by omega) (by omega)
  have r2 : (e' i : ℤ) % p = e' i := Int.emod_eq_of_lt (by omega) (by omega)
  have hmod : ((e i : ℤ) + a i * p) % (p : ℤ) = ((e' i : ℤ) + b i * p) % (p : ℤ) := by
    rw [hi]
  rw [Int.add_mul_emod_self_right, Int.add_mul_emod_self_right, r1, r2] at hmod
  omega
end ValueGroup
section Valuation
variable {F Γ₀ ι : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
theorem valuation_prod_pow [Fintype ι] (u : ι → F) (c : ι → ℕ) :
    v (∏ i, u i ^ c i) = ∏ i, v (u i) ^ c i := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => map_pow v (u i) (c i)
theorem valuation_monomial_mul_pow_ne [Fintype ι] {p : ℕ} (u : ι → F)
    (hu : ∀ i, u i ≠ 0)
    (hgen : ∀ x : F, x ≠ 0 → ∃ n : ι → ℤ, v x = ∏ i, v (u i) ^ n i)
    (hinj : ∀ n n' : ι → ℤ, ∏ i, v (u i) ^ n i = ∏ i, v (u i) ^ n' i → n = n') :
    ∀ e e' : ι → Fin p, e ≠ e' → ∀ x y : F, x ≠ 0 → y ≠ 0 →
      v (∏ i, u i ^ (e i : ℕ)) * v x ^ p ≠ v (∏ i, u i ^ (e' i : ℕ)) * v y ^ p := by
  intro e e' hne x y hx hy
  have hg : ∀ i, v (u i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).mpr (hu i)
  obtain ⟨a, ha⟩ := hgen x hx
  obtain ⟨b, hb⟩ := hgen y hy
  have h1 : v (∏ i, u i ^ (e i : ℕ)) = ∏ i, v (u i) ^ (e i : ℕ) := valuation_prod_pow v u _
  have h2 : v (∏ i, u i ^ (e' i : ℕ)) = ∏ i, v (u i) ^ (e' i : ℕ) := valuation_prod_pow v u _
  rw [h1, h2, ha, hb]
  exact prod_zpow_mul_pow_ne (fun i => v (u i)) hg hinj (e := fun i => (e i : ℕ))
    (e' := fun i => (e' i : ℕ)) (fun i => (e i).isLt) (fun i => (e' i).isLt)
    (fun h => hne (funext fun i => Fin.ext (congrFun h i))) a b
end Valuation
end Singularity
end

-- Singularity.Valuation.T1MonomialPBasis
section
open Finset MvPolynomial
namespace Singularity
section PowSum
variable {R ι : Type*} [CommRing R] [Fintype ι] {p : ℕ} {x : ι → R}
def IsPowSum (p : ℕ) (x : ι → R) (z : R) : Prop :=
  ∃ b : ι → R, ∑ i, b i ^ p * x i = z
theorem IsPowSum.pow_mul (c : R) {z : R} (h : IsPowSum p x z) : IsPowSum p x (c ^ p * z) := by
  obtain ⟨b, rfl⟩ := h
  refine ⟨fun i => c * b i, ?_⟩
  simp only [mul_pow, mul_sum, mul_assoc]
end PowSum
section Bridge
open Singularity.Algebra
variable {k K σ : Type*} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {p : ℕ}
theorem existsUnique_sum_pow_mul_prod_of_isPBasis [Fact p.Prime] [CharP k p] [PerfectRing k p]
    [CharP K p] [DecidableEq K] {t : σ → K} (ht : Function.Injective t)
    (hB : IsPBasis k p (univ.image t)) (z : K) :
    ∃! b : (σ → Fin p) → K, ∑ a, b a ^ p * ∏ i, t i ^ (a i : ℕ) = z := by
  have hp := (Fact.out : p.Prime).ne_zero
  set B := univ.image t
  let e : σ ≃ B := Equiv.ofBijective (fun i => ⟨t i, mem_image_of_mem t (mem_univ i)⟩)
    ⟨fun i j h => ht (congrArg Subtype.val h), fun b => by
      obtain ⟨i, -, hi⟩ := mem_image.mp b.2
      exact ⟨i, Subtype.ext hi⟩⟩
  let E : (σ → Fin p) ≃ (B → Fin p) := e.arrowCongr (Equiv.refl _)
  have hmono : (fun a : σ → Fin p => ∏ i, t i ^ (a i : ℕ)) = pMonomial (p := p) B ∘ E := by
    funext a
    simp only [Function.comp_apply, pMonomial]
    refine Fintype.prod_equiv e _ _ fun i => ?_
    simp [E, Equiv.arrowCongr_apply]
    rfl
  have hli : LinearIndependent (pSubring (K := K) k p)
      (fun a : σ → Fin p => ∏ i, t i ^ (a i : ℕ)) := by
    rw [hmono]
    exact hB.1.comp E E.injective
  have hspan : ⊤ ≤ Submodule.span (pSubring (K := K) k p)
      (Set.range fun a : σ → Fin p => ∏ i, t i ^ (a i : ℕ)) := by
    rw [hmono, EquivLike.range_comp]
    exact hB.2
  have hroot : ∀ y : K, y ∈ pSubring (K := K) k p → ∃ β : K, β ^ p = y := by
    intro y hy
    rw [pSubring_eq_frobenius_range (k := k)] at hy
    obtain ⟨β, hβ⟩ := hy
    exact ⟨β, by rw [← hβ, frobenius_def]⟩
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun _).mp (hspan (Submodule.mem_top (x := z)))
  choose β hβ using fun a => hroot _ (c a).2
  have hsum : ∑ a, β a ^ p * ∏ i, t i ^ (a i : ℕ) = z := by
    rw [← hc]
    refine sum_congr rfl fun a _ => ?_
    rw [hβ a, Subring.smul_def, smul_eq_mul]
  refine ⟨β, hsum, fun b hb => ?_⟩
  have h0 : ∑ a, (⟨(b a - β a) ^ p, pow_mem_pSubring (k := k) _⟩ : pSubring (K := K) k p) •
      ∏ i, t i ^ (a i : ℕ) = 0 := by
    simp only [Subring.smul_def, smul_eq_mul, sub_pow_char, sub_mul, sum_sub_distrib, hb, hsum,
      sub_self]
  funext a
  have h1 := Fintype.linearIndependent_iff.mp hli _ h0 a
  have h2 : (b a - β a) ^ p = 0 := congrArg Subtype.val h1
  exact sub_eq_zero.mp (pow_eq_zero_iff hp |>.mp h2)
theorem existsUnique_sum_pow_mul_monomial_of_algebraicIndependent [Fact p.Prime] [CharP k p]
    [PerfectRing k p] [CharP K p] {t : σ → K} (ht : AlgebraicIndependent k t)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K] (z : K) :
    ∃! b : (σ → Fin p) → K, ∑ a, b a ^ p * ∏ i, t i ^ (a i : ℕ) = z := by
  classical
  exact existsUnique_sum_pow_mul_prod_of_isPBasis ht.injective
    (isPBasis_of_algebraicIndependent ht) z
variable (k σ) (E : Type*) [Field E] [Algebra (MvPolynomial σ k) E]
  [IsFractionRing (MvPolynomial σ k) E] [Algebra k E] [IsScalarTower k (MvPolynomial σ k) E]
end Bridge
section Graded
variable {K Γ₀ σ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Fintype σ] [DecidableEq σ]
  {p : ℕ}
theorem gradedPBasis_monomial [Fact p.Prime] (v : Valuation K Γ₀) {t : σ → K}
    (ht : ∀ i, t i ≠ 0)
    (hspan : ∀ z : K, ∃ b : (σ → Fin p) → K, ∑ a, b a ^ p * ∏ i, t i ^ (a i : ℕ) = z)
    (hgen : ∀ y : K, y ≠ 0 → ∃ n : σ → ℤ, v y = ∏ i, v (t i) ^ n i)
    (hinj : ∀ n n' : σ → ℤ, ∏ i, v (t i) ^ n i = ∏ i, v (t i) ^ n' i → n = n') :
    GradedPBasis v p fun a : σ → Fin p => ∏ i, t i ^ (a i : ℕ) where
  ne_zero a := prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ht i)
  exists_eq_one := ⟨fun _ => ⟨0, (Fact.out : p.Prime).pos⟩, by simp⟩
  exists_sum_eq := hspan
  valuation_mul_pow_ne := valuation_monomial_mul_pow_ne v t ht hgen hinj
theorem gradedPBasis_of_algebraicIndependent {k : Type*} [Field k] [Algebra k K] [Fact p.Prime]
    [CharP k p] [PerfectRing k p] [CharP K p] (v : Valuation K Γ₀) {t : σ → K}
    (ht : AlgebraicIndependent k t)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K]
    (hgen : ∀ y : K, y ≠ 0 → ∃ n : σ → ℤ, v y = ∏ i, v (t i) ^ n i)
    (hinj : ∀ n n' : σ → ℤ, ∏ i, v (t i) ^ n i = ∏ i, v (t i) ^ n' i → n = n') :
    GradedPBasis v p fun a : σ → Fin p => ∏ i, t i ^ (a i : ℕ) :=
  gradedPBasis_monomial v ht.ne_zero
    (fun z => (existsUnique_sum_pow_mul_monomial_of_algebraicIndependent ht z).exists) hgen hinj
end Graded
end Singularity
end

-- Singularity.Valuation.T1HahnBase
section
open Finset Polynomial IsLocalRing
namespace Singularity
section WellFounded
variable {Γ' : Type*} [LinearOrder Γ']
theorem SetLocallyFinite.isWF {s : Set Γ'} (hs : SetLocallyFinite s) : s.IsWF := by
  rw [Set.isWF_iff_no_descending_seq]
  intro f hf hmem
  apply Set.infinite_range_of_injective hf.injective
  refine (hs (f 0)).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨hmem n, Set.mem_Iic.2 (hf.antitone (Nat.zero_le n))⟩
theorem SetLocallyFinite.isPWO {s : Set Γ'} (hs : SetLocallyFinite s) : s.IsPWO :=
  Set.isPWO_iff_isWF.2 hs.isWF
end WellFounded
section HahnOrder
variable {Γ' k : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [Field k]
theorem hahn_order_inv {f : HahnSeries Γ' k} (hf : f ≠ 0) : f⁻¹.order = -f.order := by
  have h := HahnSeries.order_mul (inv_ne_zero hf) hf
  rw [inv_mul_cancel₀ hf, HahnSeries.order_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm
theorem hahn_orderTop_inv_nonneg {f : HahnSeries Γ' k} (hf : f.orderTop ≤ 0) :
    0 ≤ f⁻¹.orderTop := by
  rcases eq_or_ne f 0 with rfl | h0
  · rw [inv_zero, HahnSeries.orderTop_zero]
    exact le_top
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0, ← WithTop.coe_zero, WithTop.coe_le_coe] at hf
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero (inv_ne_zero h0), hahn_order_inv h0,
    ← WithTop.coe_zero, WithTop.coe_le_coe]
  exact neg_nonneg.2 hf
theorem hahn_orderTop_pow {f : HahnSeries Γ' k} {δ : Γ'} (hf : f.orderTop = δ) (n : ℕ) :
    (f ^ n).orderTop = ((n • δ : Γ') : WithTop Γ') := by
  induction n with
  | zero => rw [pow_zero, HahnSeries.orderTop_one, zero_nsmul, WithTop.coe_zero]
  | succ n ih => rw [pow_succ, HahnSeries.orderTop_mul, ih, hf, succ_nsmul, WithTop.coe_add]
end HahnOrder
section LocallyFiniteField
variable {Γ' k : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [Archimedean Γ']
  [Field k]
theorem hahn_exists_lt_nsmul {δ : Γ'} (hδ : 0 < δ) (j : Γ') : ∃ n : ℕ, j < n • δ := by
  obtain ⟨n, hn⟩ := Archimedean.arch j hδ
  exact ⟨n + 1, hn.trans_lt (by rw [succ_nsmul]; exact lt_add_of_pos_right _ hδ)⟩
variable (Γ' k) in
def locallyFiniteSubfield : Subfield (HahnSeries Γ' k) where
  carrier := {f | HahnLocallyFinite f}
  mul_mem' := HahnLocallyFinite.mul
  one_mem' := by
    show HahnLocallyFinite 1
    rw [← HahnSeries.single_zero_one]
    exact hahnLocallyFinite_single _ _
  add_mem' := HahnLocallyFinite.add
  zero_mem' := hahnLocallyFinite_of_finite (by simp)
  neg_mem' := HahnLocallyFinite.neg
  inv_mem' _ hf := HahnLocallyFinite.inv hf
theorem hahnLocallyFinite_coe (a : locallyFiniteSubfield Γ' k) :
    HahnLocallyFinite (a : HahnSeries Γ' k) :=
  a.2
variable (Γ' k) in
def locallyFiniteValuationSubring : ValuationSubring (locallyFiniteSubfield Γ' k) where
  carrier := {f | 0 ≤ (f : HahnSeries Γ' k).orderTop}
  mul_mem' {a b} ha hb := by
    show 0 ≤ ((a : HahnSeries Γ' k) * (b : HahnSeries Γ' k)).orderTop
    rw [HahnSeries.orderTop_mul]
    exact add_nonneg ha hb
  one_mem' := (HahnSeries.orderTop_one (R := k) (Γ := Γ')).ge
  add_mem' {a b} ha hb := by
    show 0 ≤ ((a : HahnSeries Γ' k) + (b : HahnSeries Γ' k)).orderTop
    exact (le_min ha hb).trans HahnSeries.min_orderTop_le_orderTop_add
  zero_mem' := by
    show 0 ≤ (0 : HahnSeries Γ' k).orderTop
    rw [HahnSeries.orderTop_zero]
    exact le_top
  neg_mem' {a} ha := by
    show 0 ≤ (-(a : HahnSeries Γ' k)).orderTop
    rw [HahnSeries.orderTop_neg]
    exact ha
  mem_or_inv_mem' a := by
    rcases le_total 0 (a : HahnSeries Γ' k).orderTop with h | h
    · exact Or.inl h
    · exact Or.inr (hahn_orderTop_inv_nonneg h)
theorem mem_locallyFiniteValuationSubring {a : locallyFiniteSubfield Γ' k} :
    a ∈ locallyFiniteValuationSubring Γ' k ↔ 0 ≤ (a : HahnSeries Γ' k).orderTop :=
  Iff.rfl
noncomputable def lfHahn : locallyFiniteValuationSubring Γ' k →+* HahnSeries Γ' k :=
  (locallyFiniteSubfield Γ' k).subtype.comp (locallyFiniteValuationSubring Γ' k).subtype
theorem lfHahn_apply (a : locallyFiniteValuationSubring Γ' k) :
    lfHahn a = ((a : locallyFiniteSubfield Γ' k) : HahnSeries Γ' k) :=
  rfl
theorem lfHahn_injective : Function.Injective (lfHahn (Γ' := Γ') (k := k)) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)
theorem orderTop_lfHahn_nonneg (a : locallyFiniteValuationSubring Γ' k) :
    0 ≤ (lfHahn a).orderTop :=
  a.2
theorem hahnLocallyFinite_lfHahn (a : locallyFiniteValuationSubring Γ' k) :
    HahnLocallyFinite (lfHahn a) :=
  hahnLocallyFinite_coe (a : locallyFiniteSubfield Γ' k)
theorem orderTop_pos_of_mem_maximalIdeal {c : locallyFiniteValuationSubring Γ' k}
    (hc : c ∈ maximalIdeal (locallyFiniteValuationSubring Γ' k)) : 0 < (lfHahn c).orderTop := by
  refine lt_of_le_of_ne (orderTop_lfHahn_nonneg c) fun h => ?_
  rw [mem_maximalIdeal, mem_nonunits_iff] at hc
  apply hc
  have hne : lfHahn c ≠ 0 := fun h0 => by
    rw [h0, HahnSeries.orderTop_zero] at h
    exact absurd h (by simp)
  have hc0 : (c : locallyFiniteSubfield Γ' k) ≠ 0 := fun h0 => hne (by simp [lfHahn_apply, h0])
  have hinv : (c : locallyFiniteSubfield Γ' k)⁻¹ ∈ locallyFiniteValuationSubring Γ' k := by
    show 0 ≤ (((c : locallyFiniteSubfield Γ' k) : HahnSeries Γ' k)⁻¹).orderTop
    exact hahn_orderTop_inv_nonneg h.symm.le
  exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hc0))
theorem ideal_smul_top_eq {R : Type*} [CommRing R] (I : Ideal R) :
    (I • ⊤ : Submodule R R) = I := by
  rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one]
theorem mem_span_singleton_pow_iff {c : locallyFiniteValuationSubring Γ' k} {δ : Γ'}
    (hc : (lfHahn c).orderTop = δ) (n : ℕ) (y : locallyFiniteValuationSubring Γ' k) :
    y ∈ Ideal.span {c} ^ n ↔ ((n • δ : Γ') : WithTop Γ') ≤ (lfHahn y).orderTop := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  have hpow : (lfHahn (c ^ n)).orderTop = ((n • δ : Γ') : WithTop Γ') := by
    rw [map_pow]
    exact hahn_orderTop_pow hc n
  constructor
  · rintro ⟨a, rfl⟩
    rw [map_mul, HahnSeries.orderTop_mul, hpow]
    exact le_add_of_nonneg_left (orderTop_lfHahn_nonneg a)
  · intro h
    set z : locallyFiniteSubfield Γ' k := ((c ^ n : locallyFiniteValuationSubring Γ' k) :
      locallyFiniteSubfield Γ' k) with hz
    have hz0 : z ≠ 0 := by
      intro h0
      have h1 : lfHahn (c ^ n) = 0 := by simp [lfHahn_apply, ← hz, h0]
      rw [h1, HahnSeries.orderTop_zero] at hpow
      exact WithTop.top_ne_coe hpow
    have hq : lfHahn y = (((y : locallyFiniteSubfield Γ' k) * z⁻¹ : locallyFiniteSubfield Γ' k) :
        HahnSeries Γ' k) * lfHahn (c ^ n) := by
      rw [lfHahn_apply, lfHahn_apply, ← hz, ← Subfield.coe_mul, inv_mul_cancel_right₀ hz0]
    refine ⟨⟨(y : locallyFiniteSubfield Γ' k) * z⁻¹, ?_⟩, Subtype.ext (inv_mul_cancel_right₀ hz0 _)⟩
    rw [hq, HahnSeries.orderTop_mul, hpow] at h
    have h' : 0 + ((n • δ : Γ') : WithTop Γ') ≤
        ((((y : locallyFiniteSubfield Γ' k) * z⁻¹ : locallyFiniteSubfield Γ' k) :
          HahnSeries Γ' k)).orderTop + ((n • δ : Γ') : WithTop Γ') := by
      rwa [zero_add]
    exact (WithTop.add_le_add_iff_right WithTop.coe_ne_top).1 h'
theorem isHausdorff_span_singleton {c : locallyFiniteValuationSubring Γ' k} {δ : Γ'}
    (hδ : 0 < δ) (hc : (lfHahn c).orderTop = δ) :
    IsHausdorff (Ideal.span {c}) (locallyFiniteValuationSubring Γ' k) where
  haus' y hy := by
    apply lfHahn_injective
    rw [map_zero]
    refine HahnSeries.ext (funext fun j => ?_)
    obtain ⟨n, hn⟩ := hahn_exists_lt_nsmul hδ j
    have h := hy n
    rw [SModEq.sub_mem, sub_zero, ideal_smul_top_eq, mem_span_singleton_pow_iff hc] at h
    rw [HahnSeries.coeff_zero]
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.2 hn).trans_le h)
theorem isPrecomplete_span_singleton {c : locallyFiniteValuationSubring Γ' k} {δ : Γ'}
    (hδ : 0 < δ) (hc : (lfHahn c).orderTop = δ) :
    IsPrecomplete (Ideal.span {c}) (locallyFiniteValuationSubring Γ' k) where
  prec' f hf := by
    classical
    have hagree : ∀ {m n : ℕ}, m ≤ n → ∀ j : Γ', j < m • δ →
        (lfHahn (f n)).coeff j = (lfHahn (f m)).coeff j := by
      intro m n hmn j hj
      have h := hf hmn
      rw [SModEq.sub_mem, ideal_smul_top_eq, mem_span_singleton_pow_iff hc] at h
      have h0 := HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.2 hj).trans_le h)
      rw [map_sub, HahnSeries.coeff_sub, sub_eq_zero] at h0
      exact h0.symm
    have hex := hahn_exists_lt_nsmul hδ
    let g : Γ' → k := fun j => (lfHahn (f (Nat.find (hex j)))).coeff j
    have hg : ∀ (n : ℕ) (j : Γ'), j < n • δ → g j = (lfHahn (f n)).coeff j := fun n j hj =>
      (hagree (Nat.find_min' (hex j) hj) j (Nat.find_spec (hex j))).symm
    have hlf : SetLocallyFinite (Function.support g) := by
      intro C
      obtain ⟨n, hn⟩ := hex C
      refine (hahnLocallyFinite_lfHahn (f n) C).subset ?_
      rintro j ⟨hj, hjC⟩
      refine ⟨?_, hjC⟩
      have hne : (lfHahn (f n)).coeff j ≠ 0 := by
        rw [← hg n j (lt_of_le_of_lt (Set.mem_Iic.1 hjC) hn)]
        exact hj
      exact hne
    let L : HahnSeries Γ' k := { coeff := g, isPWO_support' := hlf.isPWO }
    have hLO : 0 ≤ L.orderTop := by
      refine HahnSeries.le_orderTop_iff_forall.2 fun j hj => ?_
      have hj0 : j < (0 : ℕ) • δ := by
        rw [zero_nsmul]
        exact_mod_cast hj
      show g j = 0
      rw [hg 0 j hj0]
      exact HahnSeries.coeff_eq_zero_of_lt_orderTop (hj.trans_le (orderTop_lfHahn_nonneg (f 0)))
    have hLlf : HahnLocallyFinite L := hlf
    refine ⟨⟨⟨L, hLlf⟩, hLO⟩, fun n => ?_⟩
    rw [SModEq.sub_mem, ideal_smul_top_eq, mem_span_singleton_pow_iff hc]
    refine HahnSeries.le_orderTop_iff_forall.2 fun j hj => ?_
    rw [map_sub, HahnSeries.coeff_sub, sub_eq_zero]
    exact (hg n j (WithTop.coe_lt_coe.1 hj)).symm
instance henselianLocalRing_locallyFiniteValuationSubring :
    HenselianLocalRing (locallyFiniteValuationSubring Γ' k) :=
  { (inferInstance : IsLocalRing (locallyFiniteValuationSubring Γ' k)) with
    is_henselian := by
      intro f hf a₀ h₁ h₂
      by_cases h0 : f.eval a₀ = 0
      · exact ⟨a₀, h0, by rw [sub_self]; exact Ideal.zero_mem _⟩
      have hpos := orderTop_pos_of_mem_maximalIdeal h₁
      have hne : lfHahn (f.eval a₀) ≠ 0 := (map_ne_zero_iff _ lfHahn_injective).2 h0
      have hδ := HahnSeries.order_eq_orderTop_of_ne_zero hne
      rw [← hδ] at hpos
      have : IsAdicComplete (Ideal.span {f.eval a₀}) (locallyFiniteValuationSubring Γ' k) :=
        { toIsHausdorff := isHausdorff_span_singleton (WithTop.coe_pos.1 hpos) hδ.symm
          toIsPrecomplete := isPrecomplete_span_singleton (WithTop.coe_pos.1 hpos) hδ.symm }
      obtain ⟨a, ha, hsub⟩ := (IsAdicComplete.henselianRing _ (Ideal.span {f.eval a₀})).is_henselian
        f hf a₀ (Ideal.mem_span_singleton_self _) (h₂.map _)
      exact ⟨a, ha, (Ideal.span_singleton_le_iff_mem _).2 h₁ hsub⟩ }
end LocallyFiniteField
section Transfer
theorem henselianLocalRing_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    [HenselianLocalRing R] : HenselianLocalRing S := by
  have : Nontrivial S := e.symm.toEquiv.nontrivial
  have : IsLocalRing S := IsLocalRing.of_surjective' (e : R →+* S) e.surjective
  refine { (inferInstance : IsLocalRing S) with is_henselian := ?_ }
  intro f hf a₀ h₁ h₂
  let φ : S →+* R := e.symm
  have hφe : ∀ r, φ (e r) = r := e.symm_apply_apply
  have hunit : ∀ s, IsUnit (φ s) ↔ IsUnit s := isUnit_map_iff e.symm
  have hmax : ∀ s, s ∈ maximalIdeal S ↔ φ s ∈ maximalIdeal R := fun s => by
    rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, hunit]
  have heval : ∀ b, (f.map φ).eval (φ b) = φ (f.eval b) := fun b => by
    rw [eval_map, eval₂_at_apply]
  have hderiv : ∀ b, (derivative (f.map φ)).eval (φ b) = φ ((derivative f).eval b) := fun b => by
    rw [derivative_map, eval_map, eval₂_at_apply]
  obtain ⟨a, ha, has⟩ := HenselianLocalRing.is_henselian (f.map φ) (hf.map φ) (φ a₀)
    (by rw [heval, ← hmax]; exact h₁) (by rw [hderiv, hunit]; exact h₂)
  refine ⟨e a, ?_, ?_⟩
  · have h := ha
    rw [IsRoot, ← hφe a, heval] at h
    exact (map_eq_zero_iff φ e.symm.injective).1 h
  · rw [hmax, map_sub, hφe]
    exact has
def comapRingEquiv {A B Ω : Type*} [Field A] [Field B] [Field Ω] (W : ValuationSubring Ω)
    (j : A →+* Ω) (j' : B →+* Ω) (e : A ≃+* B) (h : ∀ a, j' (e a) = j a) :
    W.comap j ≃+* W.comap j' where
  toFun a := ⟨e a.1, by rw [ValuationSubring.mem_comap, h]; exact a.2⟩
  invFun b := ⟨e.symm b.1, by rw [ValuationSubring.mem_comap, ← h, e.apply_symm_apply]; exact b.2⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.1)
  right_inv b := Subtype.ext (e.apply_symm_apply b.1)
  map_mul' a b := Subtype.ext (map_mul e a.1 b.1)
  map_add' a b := Subtype.ext (map_add e a.1 b.1)
end Transfer
section Closure
variable {Γ' k : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [Archimedean Γ']
  [Field k]
variable (Γ' k) in
abbrev HahnClosure : Type _ :=
  AlgebraicClosure (locallyFiniteSubfield Γ' k)
variable (Γ' k) in
noncomputable def hahnClosureValuationSubring : ValuationSubring (HahnClosure Γ' k) :=
  Classical.choose (ValuationSubring.exists_comap_eq (L := HahnClosure Γ' k)
    (locallyFiniteValuationSubring Γ' k))
theorem comap_hahnClosureValuationSubring :
    (hahnClosureValuationSubring Γ' k).comap
        (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)) =
      locallyFiniteValuationSubring Γ' k :=
  Classical.choose_spec (ValuationSubring.exists_comap_eq (L := HahnClosure Γ' k)
    (locallyFiniteValuationSubring Γ' k))
theorem mem_hahnClosureValuationSubring_iff (a : locallyFiniteSubfield Γ' k) :
    algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) a ∈ hahnClosureValuationSubring Γ' k ↔
      0 ≤ (a : HahnSeries Γ' k).orderTop := by
  rw [← ValuationSubring.mem_comap, comap_hahnClosureValuationSubring,
    mem_locallyFiniteValuationSubring]
instance henselianLocalRing_comap_hahnClosureValuationSubring :
    HenselianLocalRing ((hahnClosureValuationSubring Γ' k).comap
      (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k))) := by
  rw [comap_hahnClosureValuationSubring]
  infer_instance
end Closure
section Henselization
variable {Γ' k : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [Archimedean Γ']
  [Field k] {F : Type*} [Field F] (ψ0 : F →+* locallyFiniteSubfield Γ' k)
noncomputable abbrev hahnAlgebra : Algebra F (HahnClosure Γ' k) :=
  ((algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)).comp ψ0).toAlgebra
noncomputable def hahnHenselization : Subfield (HahnClosure Γ' k) :=
  letI := hahnAlgebra ψ0
  (henselizationOver (F := F) (hahnClosureValuationSubring Γ' k)).toSubfield
theorem algebraMap_mem_hahnHenselization (b : F) :
    algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) (ψ0 b) ∈ hahnHenselization ψ0 := by
  let _ := hahnAlgebra ψ0
  exact (henselizationOver (F := F) (hahnClosureValuationSubring Γ' k)).algebraMap_mem b
theorem henselianLocalRing_hahnHenselization :
    HenselianLocalRing ((hahnClosureValuationSubring Γ' k).comap (hahnHenselization ψ0).subtype) := by
  let _ := hahnAlgebra ψ0
  exact henselianLocalRing_henselizationOver (F := F) (hahnClosureValuationSubring Γ' k)
theorem hahnHenselization_le_fieldRange :
    hahnHenselization ψ0 ≤ (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)).fieldRange := by
  let _ := hahnAlgebra ψ0
  let j := algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)
  let E : IntermediateField F (HahnClosure Γ' k) :=
    j.fieldRange.toIntermediateField fun b => RingHom.mem_fieldRange.2 ⟨ψ0 b, rfl⟩
  let e : locallyFiniteSubfield Γ' k ≃+* E :=
    RingEquiv.ofBijective (j.codRestrict E fun a => RingHom.mem_fieldRange.2 ⟨a, rfl⟩)
      ⟨fun a b hab => j.injective (congrArg Subtype.val hab), fun y => by
        obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.1 (show (y : HahnClosure Γ' k) ∈ j.fieldRange from y.2)
        exact ⟨a, Subtype.ext ha⟩⟩
  have : HenselianLocalRing ((hahnClosureValuationSubring Γ' k).comap (algebraMap E (HahnClosure Γ' k))) :=
    henselianLocalRing_of_ringEquiv
      (comapRingEquiv (hahnClosureValuationSubring Γ' k) j (algebraMap E (HahnClosure Γ' k)) e
        fun _ => rfl)
  have hle := henselizationOver_le (F := F) (hahnClosureValuationSubring Γ' k) E
  exact fun y hy => hle hy
noncomputable def hahnHenselizationOf : F →+* hahnHenselization ψ0 :=
  ((algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)).comp ψ0).codRestrict _
    (algebraMap_mem_hahnHenselization ψ0)
theorem coe_hahnHenselizationOf (b : F) :
    (hahnHenselizationOf ψ0 b : HahnClosure Γ' k) =
      algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) (ψ0 b) :=
  rfl
noncomputable def hahnHenselizationToLF : hahnHenselization ψ0 →+* locallyFiniteSubfield Γ' k :=
  ((algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)).rangeRestrictFieldEquiv.symm :
      _ →+* locallyFiniteSubfield Γ' k).comp
    (Subfield.inclusion (hahnHenselization_le_fieldRange ψ0))
theorem algebraMap_hahnHenselizationToLF (y : hahnHenselization ψ0) :
    algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) (hahnHenselizationToLF ψ0 y) = y :=
  RingHom.rangeRestrictFieldEquiv_apply_symm_apply _ _
theorem hahnHenselizationToLF_of (b : F) :
    hahnHenselizationToLF ψ0 (hahnHenselizationOf ψ0 b) = ψ0 b :=
  (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)).injective
    ((algebraMap_hahnHenselizationToLF ψ0 _).trans (coe_hahnHenselizationOf ψ0 b))
noncomputable def hahnHenselizationEmbedding : hahnHenselization ψ0 →+* HahnSeries Γ' k :=
  (locallyFiniteSubfield Γ' k).subtype.comp (hahnHenselizationToLF ψ0)
theorem hahnHenselizationEmbedding_apply (y : hahnHenselization ψ0) :
    hahnHenselizationEmbedding ψ0 y = (hahnHenselizationToLF ψ0 y : HahnSeries Γ' k) :=
  rfl
theorem hahnHenselizationEmbedding_of (b : F) :
    hahnHenselizationEmbedding ψ0 (hahnHenselizationOf ψ0 b) = (ψ0 b : HahnSeries Γ' k) := by
  rw [hahnHenselizationEmbedding_apply, hahnHenselizationToLF_of]
theorem hahnLocallyFinite_hahnHenselizationEmbedding (y : hahnHenselization ψ0) :
    HahnLocallyFinite (hahnHenselizationEmbedding ψ0 y) :=
  hahnLocallyFinite_coe _
theorem mem_hahnClosureValuationSubring_iff_orderTop (y : hahnHenselization ψ0) :
    (y : HahnClosure Γ' k) ∈ hahnClosureValuationSubring Γ' k ↔
      0 ≤ (hahnHenselizationEmbedding ψ0 y).orderTop := by
  rw [← algebraMap_hahnHenselizationToLF ψ0 y]
  exact mem_hahnClosureValuationSubring_iff _
end Henselization
section CharValuation
variable {Γ' k Γ₀ : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [Field k]
  [LinearOrderedCommGroupWithZero Γ₀]
open scoped Classical in
noncomputable def charValue (χ : AddChar Γ' Γ₀) (f : HahnSeries Γ' k) : Γ₀ :=
  if f = 0 then 0 else χ f.order
omit [IsOrderedAddMonoid Γ'] in
@[simp]
theorem charValue_zero (χ : AddChar Γ' Γ₀) : charValue χ (0 : HahnSeries Γ' k) = 0 := by
  simp [charValue]
omit [IsOrderedAddMonoid Γ'] in
theorem charValue_of_ne (χ : AddChar Γ' Γ₀) {f : HahnSeries Γ' k} (hf : f ≠ 0) :
    charValue χ f = χ f.order := by
  simp [charValue, hf]
noncomputable def charValuation (χ : AddChar Γ' Γ₀) (hχ : ∀ g g' : Γ', g ≤ g' ↔ χ g' ≤ χ g) :
    Valuation (HahnSeries Γ' k) Γ₀ where
  toFun := charValue χ
  map_zero' := charValue_zero χ
  map_one' := by
    rw [charValue_of_ne χ one_ne_zero, HahnSeries.order_one, AddChar.map_zero_eq_one]
  map_mul' f g := by
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    rw [charValue_of_ne χ (mul_ne_zero hf hg), charValue_of_ne χ hf, charValue_of_ne χ hg,
      HahnSeries.order_mul hf hg, AddChar.map_add_eq_mul]
  map_add_le_max' f g := by
    rcases eq_or_ne (f + g) 0 with hfg | hfg
    · rw [hfg, charValue_zero]
      exact zero_le
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    rw [charValue_of_ne χ hfg, charValue_of_ne χ hf, charValue_of_ne χ hg]
    have hmin := HahnSeries.min_order_le_order_add hfg
    rcases le_total f.order g.order with h | h
    · rw [min_eq_left h] at hmin
      exact ((hχ _ _).1 hmin).trans (le_max_left _ _)
    · rw [min_eq_right h] at hmin
      exact ((hχ _ _).1 hmin).trans (le_max_right _ _)
theorem charValuation_apply (χ : AddChar Γ' Γ₀) (hχ : ∀ g g' : Γ', g ≤ g' ↔ χ g' ≤ χ g)
    (f : HahnSeries Γ' k) : charValuation χ hχ f = charValue χ f :=
  rfl
theorem charValuation_le_one_iff (χ : AddChar Γ' Γ₀) (hχ : ∀ g g' : Γ', g ≤ g' ↔ χ g' ≤ χ g)
    (f : HahnSeries Γ' k) : charValuation χ hχ f ≤ 1 ↔ 0 ≤ f.orderTop := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rw [charValuation_apply, charValue_of_ne χ hf, ← HahnSeries.order_eq_orderTop_of_ne_zero hf,
    ← WithTop.coe_zero, WithTop.coe_le_coe, ← AddChar.map_zero_eq_one χ, ← hχ 0 f.order]
end CharValuation
section HenselizationValuation
variable {Γ' k Γ₀ : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [Archimedean Γ']
  [Field k] [LinearOrderedCommGroupWithZero Γ₀] {F : Type*} [Field F]
  (ψ0 : F →+* locallyFiniteSubfield Γ' k) (χ : AddChar Γ' Γ₀)
  (hχ : ∀ g g' : Γ', g ≤ g' ↔ χ g' ≤ χ g)
noncomputable def hahnHenselizationValuation : Valuation (hahnHenselization ψ0) Γ₀ :=
  (charValuation χ hχ).comap (hahnHenselizationEmbedding ψ0)
theorem valuationSubring_hahnHenselizationValuation :
    (hahnHenselizationValuation ψ0 χ hχ).valuationSubring =
      (hahnClosureValuationSubring Γ' k).comap (hahnHenselization ψ0).subtype := by
  ext y
  exact (charValuation_le_one_iff χ hχ _).trans (mem_hahnClosureValuationSubring_iff_orderTop ψ0 y).symm
theorem henselianLocalRing_hahnHenselizationValuation :
    HenselianLocalRing (hahnHenselizationValuation ψ0 χ hχ).valuationSubring := by
  rw [valuationSubring_hahnHenselizationValuation]
  exact henselianLocalRing_hahnHenselization ψ0
end HenselizationValuation
section T1
variable {σ k Γ' Γ₀ : Type*} [Field k] [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ']
  [LinearOrderedCommGroupWithZero Γ₀]
def monomialExponent [DecidableEq σ] (ε : (σ → ℤ) ≃+ Γ') (i : σ) : Γ' :=
  ε (Pi.single i 1)
omit [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] in
theorem weight_monomialExponent [DecidableEq σ] (ε : (σ → ℤ) ≃+ Γ') (d : σ →₀ ℕ) :
    Finsupp.weight (monomialExponent ε) d = ε (fun i => (d i : ℤ)) := by
  have h : (fun i => (d i : ℤ)) = ∑ i ∈ d.support, (d i : ℤ) • (Pi.single i 1 : σ → ℤ) := by
    funext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hj
    · rfl
    · rw [Finsupp.mem_support_iff, not_not] at hj
      rw [hj, Nat.cast_zero]
  rw [h, map_sum, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, natCast_zsmul]
  rfl
omit [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] in
theorem weight_monomialExponent_injective [DecidableEq σ] (ε : (σ → ℤ) ≃+ Γ') :
    Function.Injective (Finsupp.weight (R := ℕ) (monomialExponent ε)) := by
  intro d d' h
  rw [weight_monomialExponent, weight_monomialExponent] at h
  have h' := congrFun (ε.injective h)
  ext i
  exact_mod_cast h' i
theorem hahnSingle_one_zpow (a : Γ') (n : ℤ) :
    (HahnSeries.single a (1 : k)) ^ n = HahnSeries.single (n • a) 1 := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast, HahnSeries.single_pow, one_pow, natCast_zsmul]
  · rw [zpow_neg, zpow_natCast, HahnSeries.single_pow, one_pow, neg_zsmul, natCast_zsmul]
    apply inv_eq_of_mul_eq_one_right
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one]
variable [Fintype σ] [DecidableEq σ]
variable (σ k) in
noncomputable def rationalLaurentMonomial : AddChar (σ → ℤ) (FractionRing (MvPolynomial σ k)) where
  toFun γ := ∏ i, algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (MvPolynomial.X i) ^ γ i
  map_zero_eq_one' := by simp
  map_add_eq_mul' γ δ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hX : algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (MvPolynomial.X i) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero i)
    rw [Pi.add_apply, zpow_add₀ hX]
omit [IsOrderedAddMonoid Γ'] [DecidableEq σ] in
theorem rationalLaurentMonomial_apply (γ : σ → ℤ) :
    rationalLaurentMonomial σ k γ =
      ∏ i, algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (MvPolynomial.X i) ^ γ i :=
  rfl
theorem rationalHahn_rationalLaurentMonomial (ε : (σ → ℤ) ≃+ Γ') (γ : σ → ℤ) :
    rationalHahn (monomialExponent ε) (weight_monomialExponent_injective ε) (rationalLaurentMonomial σ k γ) =
      HahnSeries.single (ε γ) 1 := by
  rw [rationalLaurentMonomial_apply, map_prod]
  simp_rw [map_zpow₀, rationalHahn_X, hahnSingle_one_zpow]
  have hγ : ∑ i, γ i • (Pi.single i 1 : σ → ℤ) = γ := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hsum : ∑ i, γ i • monomialExponent ε i = ε γ := by
    conv_rhs => rw [← hγ]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_zsmul ε (γ i) _).symm
  rw [prod_hahnSingle_one, hsum]
variable [Archimedean Γ']
variable (k) in
noncomputable def rationalHahnLF (ε : (σ → ℤ) ≃+ Γ') :
    FractionRing (MvPolynomial σ k) →+* locallyFiniteSubfield Γ' k :=
  (rationalHahn (monomialExponent ε) (weight_monomialExponent_injective ε)).codRestrict _
    (hahnLocallyFinite_rationalHahn _ _)
variable (k) in
noncomputable abbrev t1Base (ε : (σ → ℤ) ≃+ Γ') : Subfield (HahnClosure Γ' k) :=
  hahnHenselization (rationalHahnLF k ε)
variable (k) in
noncomputable def t1Of (ε : (σ → ℤ) ≃+ Γ') : FractionRing (MvPolynomial σ k) →+* t1Base k ε :=
  hahnHenselizationOf (rationalHahnLF k ε)
variable (k) in
noncomputable def t1Coeff (ε : (σ → ℤ) ≃+ Γ') : k →+* t1Base k ε :=
  (t1Of k ε).comp ((algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))).comp
    MvPolynomial.C)
variable (k) in
noncomputable def t1Monomial (ε : (σ → ℤ) ≃+ Γ') : AddChar (σ → ℤ) (t1Base k ε) :=
  (t1Of k ε : FractionRing (MvPolynomial σ k) →* t1Base k ε).compAddChar (rationalLaurentMonomial σ k)
variable (k) in
noncomputable def t1Valuation (ε : (σ → ℤ) ≃+ Γ') (χ : AddChar Γ' Γ₀)
    (hχ : ∀ g g' : Γ', g ≤ g' ↔ χ g' ≤ χ g) : Valuation (t1Base k ε) Γ₀ :=
  hahnHenselizationValuation (rationalHahnLF k ε) χ hχ
variable (ε : (σ → ℤ) ≃+ Γ') (χ : AddChar Γ' Γ₀) (hχ : ∀ g g' : Γ', g ≤ g' ↔ χ g' ≤ χ g)
omit [Fintype σ] in
theorem hahnHenselizationEmbedding_t1Of (b : FractionRing (MvPolynomial σ k)) :
    hahnHenselizationEmbedding (rationalHahnLF k ε) (t1Of k ε b) =
      rationalHahn (monomialExponent ε) (weight_monomialExponent_injective ε) b :=
  hahnHenselizationEmbedding_of _ b
theorem hahnHenselizationEmbedding_t1_monomial (a : k) (γ : σ → ℤ) :
    hahnHenselizationEmbedding (rationalHahnLF k ε) (t1Coeff k ε a * t1Monomial k ε γ) =
      HahnSeries.single (ε γ) a := by
  rw [map_mul]
  have h1 : hahnHenselizationEmbedding (rationalHahnLF k ε) (t1Coeff k ε a) = HahnSeries.C a :=
    (hahnHenselizationEmbedding_t1Of ε _).trans (rationalHahn_C _ _ a)
  have h2 : hahnHenselizationEmbedding (rationalHahnLF k ε) (t1Monomial k ε γ) =
      HahnSeries.single (ε γ) 1 :=
    (hahnHenselizationEmbedding_t1Of ε _).trans (rationalHahn_rationalLaurentMonomial ε γ)
  rw [h1, h2, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
theorem t1Valuation_t1Monomial (γ : σ → ℤ) : t1Valuation k ε χ hχ (t1Monomial k ε γ) = χ (ε γ) := by
  have h2 : hahnHenselizationEmbedding (rationalHahnLF k ε) (t1Monomial k ε γ) =
      HahnSeries.single (ε γ) 1 :=
    (hahnHenselizationEmbedding_t1Of ε _).trans (rationalHahn_rationalLaurentMonomial ε γ)
  show charValue χ (hahnHenselizationEmbedding (rationalHahnLF k ε) (t1Monomial k ε γ)) = _
  rw [h2, charValue_of_ne χ (HahnSeries.single_ne_zero one_ne_zero), HahnSeries.order_single one_ne_zero]
theorem t1Valuation_eq_hahnValue (y : t1Base k ε) :
    t1Valuation k ε χ hχ y = hahnValue (t1Valuation k ε χ hχ) (t1Monomial k ε) ε
      (hahnHenselizationEmbedding (rationalHahnLF k ε) y) := by
  rcases eq_or_ne (hahnHenselizationEmbedding (rationalHahnLF k ε) y) 0 with h | h
  · rw [h, hahnValue_zero]
    show charValue χ (hahnHenselizationEmbedding (rationalHahnLF k ε) y) = 0
    rw [h, charValue_zero]
  · rw [hahnValue_of_ne h, t1Valuation_t1Monomial, AddEquiv.apply_symm_apply]
    exact charValue_of_ne χ h
omit [Fintype σ] in
theorem valuationSubring_t1Valuation :
    (t1Valuation k ε χ hχ).valuationSubring =
      (hahnClosureValuationSubring Γ' k).comap (t1Base k ε).subtype :=
  valuationSubring_hahnHenselizationValuation _ χ hχ
omit [Fintype σ] in
theorem henselianLocalRing_t1Valuation :
    HenselianLocalRing (t1Valuation k ε χ hχ).valuationSubring :=
  henselianLocalRing_hahnHenselizationValuation _ χ hχ
theorem exists_t1Valuation_eq {y : t1Base k ε} (hy : y ≠ 0) :
    ∃ γ : σ → ℤ, t1Valuation k ε χ hχ y = t1Valuation k ε χ hχ (t1Monomial k ε γ) := by
  have h : hahnHenselizationEmbedding (rationalHahnLF k ε) y ≠ 0 :=
    (map_ne_zero_iff _ (hahnHenselizationEmbedding (rationalHahnLF k ε)).injective).2 hy
  refine ⟨ε.symm (hahnHenselizationEmbedding (rationalHahnLF k ε) y).order, ?_⟩
  rw [t1Valuation_eq_hahnValue, hahnValue_of_ne h]
theorem t1Valuation_t1Monomial_injective {γ δ : σ → ℤ}
    (h : t1Valuation k ε χ hχ (t1Monomial k ε γ) = t1Valuation k ε χ hχ (t1Monomial k ε δ)) : γ = δ := by
  rw [t1Valuation_t1Monomial, t1Valuation_t1Monomial] at h
  exact ε.injective (le_antisymm ((hχ _ _).2 h.ge) ((hχ _ _).2 h.le))
omit [Fintype σ] in
theorem charP_t1Base (p : ℕ) [CharP k p] : CharP (t1Base k ε) p :=
  charP_of_injective_ringHom (t1Coeff k ε).injective p
end T1
end Singularity
end

-- Singularity.Valuation.T1TranscendentalType
section
open Polynomial
namespace Singularity
section PBasis
variable {K L Γ₀ ι : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ₀]
  [Fintype ι] {v : Valuation K Γ₀} {w : Valuation L Γ₀} {p : ℕ} [Fact p.Prime] {x : ι → K}
theorem GradedPBasis.mem_range_of_pow_eq [CharP L p] (hB : GradedPBasis v p x)
    (hL : ImmediateOver v w) {y : L} {c : K} (hc : y ^ p = algebraMap K L c) :
    ∃ a : K, algebraMap K L a = y := by
  obtain ⟨a, ha⟩ := hB.exists_valuation_sub_pow_le hL y c
  rw [hc, sub_self, map_zero] at ha
  have h0 : w (y - algebraMap K L a) = 0 :=
    (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero).1 (le_antisymm ha zero_le)
  exact ⟨a, (sub_eq_zero.1 ((Valuation.zero_iff _).1 h0)).symm⟩
end PBasis
section Character
variable {Γ' Γ₀ : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [LinearOrderedCommGroupWithZero Γ₀]
theorem addChar_injective_of_le_iff (χ : AddChar Γ' Γ₀) (hχ : ∀ g g' : Γ', g ≤ g' ↔ χ g' ≤ χ g) :
    Function.Injective χ := fun g g' h =>
  le_antisymm ((hχ g g').2 h.ge) ((hχ g' g).2 h.le)
end Character
section T1
variable {σ k Γ' Γ₀ : Type*} [Field k] [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ']
  [LinearOrderedCommGroupWithZero Γ₀] [Fintype σ] [DecidableEq σ] [Archimedean Γ']
variable (ε : (σ → ℤ) ≃+ Γ') (χ : AddChar Γ' Γ₀) (hχ : ∀ g g' : Γ', g ≤ g' ↔ χ g' ≤ χ g)
omit [Fintype σ] in
theorem t1Valuation_eq_order {y : t1Base k ε} (hy : y ≠ 0) :
    t1Valuation k ε χ hχ y = χ (hahnHenselizationEmbedding (rationalHahnLF k ε) y).order := by
  show charValue χ (hahnHenselizationEmbedding (rationalHahnLF k ε) y) = _
  exact charValue_of_ne χ
    ((map_ne_zero_iff _ (hahnHenselizationEmbedding (rationalHahnLF k ε)).injective).2 hy)
omit [Fintype σ] in
theorem hahnHenselizationEmbedding_t1Coeff (c : k) :
    hahnHenselizationEmbedding (rationalHahnLF k ε) (t1Coeff k ε c) = HahnSeries.single 0 c := by
  rw [← HahnSeries.C_apply]
  exact (hahnHenselizationEmbedding_t1Of ε _).trans (rationalHahn_C _ _ c)
variable {p : ℕ} [hp : Fact p.Prime] [CharP k p] [IsAlgClosed k]
include hp in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem t1_exists_artinSchreier_normalForm (a : t1Base k ε) :
    ∃ c a' : t1Base k ε, a = c ^ p - c + a' ∧
      (t1Valuation k ε χ hχ a' ≤ 1 ∨
        ∀ b : t1Base k ε, t1Valuation k ε χ hχ a' ≠ t1Valuation k ε χ hχ b ^ p) := by
  classical
  have := charP_t1Base (k := k) ε p
  have hfin : ∀ y : t1Base k ε,
      {s : Γ' | s < 0 ∧ (hahnHenselizationEmbedding (rationalHahnLF k ε) y).coeff s ≠ 0}.Finite :=
    fun y => (hahnLocallyFinite_hahnHenselizationEmbedding _ y 0).subset fun s hs =>
      ⟨hs.2, Set.mem_Iic.2 hs.1.le⟩
  let N : Γ' → ℕ := fun s => ∑ i, ((ε.symm s) i).natAbs
  let μ : t1Base k ε → ℕ := fun y => ∑ s ∈ (hfin y).toFinset, N s
  have hNpos : ∀ s : Γ', s ≠ 0 → 0 < N s := by
    intro s hs
    have hs' : ε.symm s ≠ 0 := fun h => hs (by rw [← ε.apply_symm_apply s, h, map_zero])
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hs'
    exact (Int.natAbs_pos.2 hi).trans_le
      (Finset.single_le_sum (f := fun j => ((ε.symm s) j).natAbs) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i))
  have hNsmul : ∀ s : Γ', N (p • s) = p * N s := by
    intro s
    simp only [N, map_nsmul, Pi.smul_apply, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast,
      Finset.mul_sum]
  suffices H : ∀ n, ∀ a : t1Base k ε, μ a = n → ∃ c a' : t1Base k ε, a = c ^ p - c + a' ∧
      (t1Valuation k ε χ hχ a' ≤ 1 ∨
        ∀ b : t1Base k ε, t1Valuation k ε χ hχ a' ≠ t1Valuation k ε χ hχ b ^ p) from H _ a rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a ha
  by_cases hstop : t1Valuation k ε χ hχ a ≤ 1 ∨
      ∀ b : t1Base k ε, t1Valuation k ε χ hχ a ≠ t1Valuation k ε χ hχ b ^ p
  · exact ⟨0, a, by rw [zero_pow hp.out.ne_zero, sub_zero, zero_add], hstop⟩
  push Not at hstop
  obtain ⟨hv1, b, hb⟩ := hstop
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at hv1
    exact not_lt_of_ge (zero_le : (0 : Γ₀) ≤ 1) hv1
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow hp.out.ne_zero] at hb
    exact ha0 ((Valuation.zero_iff _).1 hb)
  have hψa : hahnHenselizationEmbedding (rationalHahnLF k ε) a ≠ 0 :=
    (map_ne_zero_iff _ (hahnHenselizationEmbedding (rationalHahnLF k ε)).injective).2 ha0
  set g := (hahnHenselizationEmbedding (rationalHahnLF k ε) a).order with hg_def
  set t := (hahnHenselizationEmbedding (rationalHahnLF k ε) b).order with ht_def
  have hgt : g = p • t := by
    apply addChar_injective_of_le_iff χ hχ
    rw [AddChar.map_nsmul_eq_pow, ← t1Valuation_eq_order ε χ hχ hb0,
      ← t1Valuation_eq_order ε χ hχ ha0, hb]
  have hg0 : g < 0 := by
    rw [← not_le, hχ 0 g, AddChar.map_zero_eq_one, ← t1Valuation_eq_order ε χ hχ ha0, not_le]
    exact hv1
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, smul_zero] at hgt
    exact hg0.ne hgt
  have hNlt : N t < N g := by
    rw [hgt, hNsmul]
    have h1 := hNpos t ht0
    have h2 := hp.out.two_le
    nlinarith
  have htg : t ≠ g := by
    intro h
    rw [h] at hNlt
    exact lt_irrefl _ hNlt
  set e := (hahnHenselizationEmbedding (rationalHahnLF k ε) a).coeff g with he_def
  have he : e ≠ 0 := fun h => hψa (HahnSeries.coeff_order_eq_zero.1 h)
  obtain ⟨e', he'⟩ := IsAlgClosed.exists_pow_nat_eq e hp.out.pos
  set c₁ := t1Coeff k ε e' * t1Monomial k ε (ε.symm t) with hc₁
  have hψc : hahnHenselizationEmbedding (rationalHahnLF k ε) c₁ = HahnSeries.single t e' := by
    rw [hc₁, hahnHenselizationEmbedding_t1_monomial, AddEquiv.apply_symm_apply]
  have hψcp : hahnHenselizationEmbedding (rationalHahnLF k ε) (c₁ ^ p) = HahnSeries.single g e := by
    have hc : c₁ ^ p = t1Coeff k ε e * t1Monomial k ε (p • ε.symm t) := by
      rw [hc₁, mul_pow, ← map_pow, he', AddChar.map_nsmul_eq_pow]
    rw [hc, hahnHenselizationEmbedding_t1_monomial, map_nsmul, AddEquiv.apply_symm_apply, ← hgt]
  set a₁ := a - (c₁ ^ p - c₁) with ha₁
  have hψa₁ : hahnHenselizationEmbedding (rationalHahnLF k ε) a₁ =
      hahnHenselizationEmbedding (rationalHahnLF k ε) a - HahnSeries.single g e +
        HahnSeries.single t e' := by
    rw [ha₁, map_sub, map_sub, hψcp, hψc]
    abel
  have hsub : (hfin a₁).toFinset ⊆ insert t ((hfin a).toFinset.erase g) := by
    intro s hs
    rw [Set.Finite.mem_toFinset] at hs
    obtain ⟨hs0, hsc⟩ := hs
    rw [Finset.mem_insert, Finset.mem_erase, Set.Finite.mem_toFinset]
    by_cases hst : s = t
    · exact Or.inl hst
    right
    rw [hψa₁, HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne hst,
      add_zero] at hsc
    by_cases hsg : s = g
    · rw [hsg, HahnSeries.coeff_single_same] at hsc
      exact (hsc (sub_self _)).elim
    · rw [HahnSeries.coeff_single_of_ne hsg, sub_zero] at hsc
      exact ⟨hsg, hs0, hsc⟩
  have hgmem : g ∈ (hfin a).toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨hg0, he⟩
  have hμ : μ a₁ < μ a := by
    calc μ a₁ ≤ ∑ s ∈ insert t ((hfin a).toFinset.erase g), N s := Finset.sum_le_sum_of_subset hsub
      _ ≤ N t + ∑ s ∈ (hfin a).toFinset.erase g, N s := by
        by_cases h : t ∈ (hfin a).toFinset.erase g
        · rw [Finset.insert_eq_of_mem h]
          exact Nat.le_add_left _ _
        · rw [Finset.sum_insert h]
      _ < N g + ∑ s ∈ (hfin a).toFinset.erase g, N s := Nat.add_lt_add_right hNlt _
      _ = μ a := Finset.add_sum_erase _ _ hgmem
  obtain ⟨c₂, a', h₂, hnf⟩ := ih (μ a₁) (hμ.trans_eq ha) a₁ rfl
  refine ⟨c₁ + c₂, a', ?_, hnf⟩
  rw [add_pow_char]
  rw [ha₁] at h₂
  linear_combination h₂
omit [Fintype σ] in
include hp in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem t1_exists_artinSchreier_root {a : t1Base k ε} (ha : t1Valuation k ε χ hχ a ≤ 1) :
    ∃ r : t1Base k ε, r ^ p - r = a := by
  have := charP_t1Base (k := k) ε p
  have := henselianLocalRing_t1Valuation (k := k) ε χ hχ
  set e := (hahnHenselizationEmbedding (rationalHahnLF k ε) a).coeff 0 with he
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : k, r₀ ^ p - r₀ = e := by
    have hdeg : (X ^ p - (X + C e) : k[X]).degree = p := by
      rw [degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
      rw [degree_X_add_C]
      exact_mod_cast hp.out.one_lt
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ (by rw [hdeg]; exact_mod_cast hp.out.ne_zero)
    refine ⟨r, ?_⟩
    simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_add, eval_C] at hr
    linear_combination hr
  have hF : hahnHenselizationEmbedding (rationalHahnLF k ε) (a - t1Coeff k ε e) =
      hahnHenselizationEmbedding (rationalHahnLF k ε) a - HahnSeries.single 0 e := by
    rw [map_sub, hahnHenselizationEmbedding_t1Coeff]
  have hle : 0 ≤ (hahnHenselizationEmbedding (rationalHahnLF k ε) a).orderTop :=
    (charValuation_le_one_iff χ hχ _).1 ha
  have hz : ∀ s : Γ', s ≤ 0 →
      (hahnHenselizationEmbedding (rationalHahnLF k ε) (a - t1Coeff k ε e)).coeff s = 0 := by
    intro s hs
    rw [hF, HahnSeries.coeff_sub]
    rcases hs.lt_or_eq with hs | rfl
    · rw [HahnSeries.coeff_single_of_ne hs.ne, HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.2 hs).trans_le hle), sub_zero]
    · rw [HahnSeries.coeff_single_same, sub_self]
  have hm : t1Valuation k ε χ hχ (a - t1Coeff k ε e) < 1 := by
    rcases eq_or_ne (a - t1Coeff k ε e) 0 with h0 | h0
    · rw [h0, map_zero]
      exact zero_lt_one
    rw [t1Valuation_eq_order ε χ hχ h0]
    have hne : hahnHenselizationEmbedding (rationalHahnLF k ε) (a - t1Coeff k ε e) ≠ 0 :=
      (map_ne_zero_iff _ (hahnHenselizationEmbedding (rationalHahnLF k ε)).injective).2 h0
    have hpos : ¬ (hahnHenselizationEmbedding (rationalHahnLF k ε) (a - t1Coeff k ε e)).order ≤ 0 :=
      fun h => hne (HahnSeries.coeff_order_eq_zero.1 (hz _ h))
    rw [hχ, AddChar.map_zero_eq_one, not_le] at hpos
    exact hpos
  obtain ⟨y, hy⟩ := exists_pow_sub_self_eq_of_valuation_lt_one (t1Valuation k ε χ hχ) hm
  refine ⟨t1Coeff k ε r₀ + y, ?_⟩
  have hr₀' : t1Coeff k ε (r₀ ^ p) - t1Coeff k ε r₀ = t1Coeff k ε e := by
    rw [← map_sub, hr₀]
  rw [add_pow_char, ← map_pow]
  linear_combination hy + hr₀'
include hp in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem t1_artinSchreier_mem_range {L : Type*} [Field L] [Algebra (t1Base k ε) L]
    {w : Valuation L Γ₀} (hL : ImmediateOver (t1Valuation k ε χ hχ) w) {ϑ : L} {a : t1Base k ε}
    (h : ϑ ^ p - ϑ = algebraMap (t1Base k ε) L a) :
    ∃ c : t1Base k ε, algebraMap (t1Base k ε) L c = ϑ := by
  have := charP_t1Base (k := k) ε p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap (t1Base k ε) L).injective p
  obtain ⟨c, a', rfl, hnf⟩ := t1_exists_artinSchreier_normalForm (p := p) ε χ hχ a
  have h' : (ϑ - algebraMap (t1Base k ε) L c) ^ p - (ϑ - algebraMap (t1Base k ε) L c) =
      algebraMap (t1Base k ε) L a' := by
    rw [sub_pow_char, ← map_pow]
    rw [map_add, map_sub] at h
    linear_combination h
  rcases le_or_gt (t1Valuation k ε χ hχ a') 1 with hle | hgt
  · obtain ⟨r, hr⟩ := t1_exists_artinSchreier_root (p := p) ε χ hχ hle
    have hr' : algebraMap (t1Base k ε) L r ^ p - algebraMap (t1Base k ε) L r =
        algebraMap (t1Base k ε) L a' := by
      rw [← map_pow, ← map_sub, hr]
    have h0 : (ϑ - algebraMap (t1Base k ε) L c - algebraMap (t1Base k ε) L r) ^ p =
        ϑ - algebraMap (t1Base k ε) L c - algebraMap (t1Base k ε) L r := by
      rw [sub_pow_char (ϑ - algebraMap (t1Base k ε) L c)]
      linear_combination h' - hr'
    have hbot := (Subfield.mem_bot_iff_pow_eq_self L p).2 h0
    obtain ⟨i, hi⟩ := RingHom.mem_fieldRange.1
      ((bot_le : (⊥ : Subfield L) ≤ (algebraMap (t1Base k ε) L).fieldRange) hbot)
    exact ⟨c + r + i, by rw [map_add, map_add, hi]; ring⟩
  · exfalso
    have hnp := hnf.resolve_left (not_le.2 hgt)
    have hw : w (algebraMap (t1Base k ε) L a') = t1Valuation k ε χ hχ a' :=
      hL.valuation_algebraMap a'
    have hy0 : ϑ - algebraMap (t1Base k ε) L c ≠ 0 := by
      intro h0
      rw [h0, zero_pow hp.out.ne_zero, sub_zero, eq_comm, map_eq_zero] at h'
      rw [h', map_zero] at hgt
      exact not_lt_of_ge (zero_le : (0 : Γ₀) ≤ 1) hgt
    have hw1 : 1 < w (ϑ - algebraMap (t1Base k ε) L c) := by
      by_contra hle
      push Not at hle
      have hle' : w ((ϑ - algebraMap (t1Base k ε) L c) ^ p - (ϑ - algebraMap (t1Base k ε) L c)) ≤ 1 :=
        (Valuation.map_sub _ _ _).trans (max_le (by rw [map_pow]; exact pow_le_one' hle _) hle)
      rw [h', hw] at hle'
      exact not_le.2 hgt hle'
    have hlt : w (ϑ - algebraMap (t1Base k ε) L c) < w ((ϑ - algebraMap (t1Base k ε) L c) ^ p) := by
      rw [map_pow]
      exact lt_self_pow₀ hw1 hp.out.one_lt
    obtain ⟨b, hb⟩ := hL.exists_valuation_eq _ hy0
    apply hnp b
    rw [← hw, ← h', Valuation.map_sub_eq_of_lt_left _ hlt, map_pow, hb]
end T1
end Singularity
end

-- Singularity.Valuation.T1BasePBasis
section
open Finset
namespace Singularity
section T1PBasis
variable {σ k Γ' Γ₀ : Type*} [Field k] [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ']
  [Archimedean Γ'] [LinearOrderedCommGroupWithZero Γ₀] [Fintype σ] [DecidableEq σ]
variable (k) in
noncomputable def t1Var (ε : (σ → ℤ) ≃+ Γ') (i : σ) : t1Base k ε :=
  t1Of k ε (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (MvPolynomial.X i))
variable (k) in
noncomputable local instance t1Algebra (ε : (σ → ℤ) ≃+ Γ') : Algebra k (t1Base k ε) :=
  (t1Coeff k ε).toAlgebra
variable (k) in
noncomputable local instance t1OfAlgebra (ε : (σ → ℤ) ≃+ Γ') :
    Algebra (FractionRing (MvPolynomial σ k)) (t1Base k ε) :=
  (t1Of k ε).toAlgebra
variable (ε : (σ → ℤ) ≃+ Γ') (χ : AddChar Γ' Γ₀) (hχ : ∀ g g' : Γ', g ≤ g' ↔ χ g' ≤ χ g)
theorem t1Monomial_eq_prod (γ : σ → ℤ) : t1Monomial k ε γ = ∏ i, t1Var k ε i ^ γ i := by
  rw [t1Monomial, MonoidHom.compAddChar_apply, Function.comp_apply, rationalLaurentMonomial_apply]
  change t1Of k ε _ = _
  rw [map_prod]
  simp_rw [map_zpow₀]
  rfl
theorem t1Monomial_natCast_eq_prod (a : σ → ℕ) :
    t1Monomial k ε (fun i => (a i : ℤ)) = ∏ i, t1Var k ε i ^ a i := by
  rw [t1Monomial_eq_prod]
  simp_rw [zpow_natCast]
omit [Fintype σ] in
theorem aeval_t1Var (f : MvPolynomial σ k) :
    MvPolynomial.aeval (t1Var k ε) f =
      t1Of k ε (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) f) := by
  have h : (MvPolynomial.aeval (t1Var k ε) : MvPolynomial σ k →ₐ[k] t1Base k ε).toRingHom =
      (t1Of k ε).comp (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · change MvPolynomial.aeval (t1Var k ε) (MvPolynomial.C a) = _
      rw [MvPolynomial.aeval_C]
      rfl
    · change MvPolynomial.aeval (t1Var k ε) (MvPolynomial.X i) = _
      rw [MvPolynomial.aeval_X]
      rfl
  exact RingHom.congr_fun h f
omit [Fintype σ] in
theorem algebraicIndependent_t1Var : AlgebraicIndependent k (t1Var k ε) := by
  rw [algebraicIndependent_iff_injective_aeval]
  intro f g h
  rw [aeval_t1Var, aeval_t1Var] at h
  exact IsFractionRing.injective (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))
    ((t1Of k ε).injective h)
omit [Fintype σ] in
theorem t1Of_mem_adjoin (b : FractionRing (MvPolynomial σ k)) :
    t1Of k ε b ∈ IntermediateField.adjoin k (Set.range (t1Var k ε)) := by
  have hpoly : ∀ f : MvPolynomial σ k,
      t1Of k ε (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) f) ∈
        IntermediateField.adjoin k (Set.range (t1Var k ε)) := by
    intro f
    rw [← aeval_t1Var]
    refine IntermediateField.algebra_adjoin_le_adjoin (F := k) (S := Set.range (t1Var k ε)) ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨f, rfl⟩
  obtain ⟨f, g, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ k) b
  rw [map_div₀]
  exact div_mem (hpoly f) (hpoly g)
omit [Fintype σ] in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem isSeparable_t1Of (y : t1Base k ε) : IsSeparable (FractionRing (MvPolynomial σ k)) y := by
  let _ := hahnAlgebra (rationalHahnLF k ε)
  have hy : (y : HahnClosure Γ' k) ∈
      separableClosure (FractionRing (MvPolynomial σ k)) (HahnClosure Γ' k) :=
    henselizationOver_le_separableClosure (F := FractionRing (MvPolynomial σ k))
      (hahnClosureValuationSubring Γ' k) y.2
  let φ : t1Base k ε →ₐ[FractionRing (MvPolynomial σ k)] HahnClosure Γ' k :=
    { (t1Base k ε).subtype with commutes' := fun _ => rfl }
  exact IsSeparable.of_algHom (f := φ) (h := mem_separableClosure_iff.1 hy)
omit [Fintype σ] in
theorem isSeparable_adjoin_t1Var :
    Algebra.IsSeparable (IntermediateField.adjoin k (Set.range (t1Var k ε))) (t1Base k ε) := by
  set E := IntermediateField.adjoin k (Set.range (t1Var k ε))
  let _ : Algebra (FractionRing (MvPolynomial σ k)) E :=
    ((t1Of k ε).codRestrict E.toSubfield (t1Of_mem_adjoin ε)).toAlgebra
  have : IsScalarTower (FractionRing (MvPolynomial σ k)) E (t1Base k ε) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ⟨fun y => (isSeparable_t1Of ε y).tower_top E⟩
theorem t1Valuation_t1Monomial_eq_prod (γ : σ → ℤ) :
    t1Valuation k ε χ hχ (t1Monomial k ε γ) = ∏ i, t1Valuation k ε χ hχ (t1Var k ε i) ^ γ i := by
  rw [t1Monomial_eq_prod, map_prod]
  simp_rw [map_zpow₀]
theorem exists_t1Valuation_eq_prod {y : t1Base k ε} (hy : y ≠ 0) :
    ∃ n : σ → ℤ, t1Valuation k ε χ hχ y = ∏ i, t1Valuation k ε χ hχ (t1Var k ε i) ^ n i := by
  obtain ⟨γ, hγ⟩ := exists_t1Valuation_eq ε χ hχ hy
  exact ⟨γ, hγ.trans (t1Valuation_t1Monomial_eq_prod ε χ hχ γ)⟩
theorem t1Valuation_t1Var_prod_injective {n n' : σ → ℤ}
    (h : ∏ i, t1Valuation k ε χ hχ (t1Var k ε i) ^ n i =
      ∏ i, t1Valuation k ε χ hχ (t1Var k ε i) ^ n' i) : n = n' := by
  rw [← t1Valuation_t1Monomial_eq_prod, ← t1Valuation_t1Monomial_eq_prod] at h
  exact t1Valuation_t1Monomial_injective ε χ hχ h
theorem gradedPBasis_t1Var_prod {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p] :
    GradedPBasis (t1Valuation k ε χ hχ) p fun a : σ → Fin p => ∏ i, t1Var k ε i ^ (a i : ℕ) := by
  have := charP_t1Base (k := k) ε p
  have := isSeparable_adjoin_t1Var (k := k) ε
  exact gradedPBasis_of_algebraicIndependent (t1Valuation k ε χ hχ) (algebraicIndependent_t1Var ε)
    (fun _ hy => exists_t1Valuation_eq_prod ε χ hχ hy)
    (fun _ _ h => t1Valuation_t1Var_prod_injective ε χ hχ h)
theorem gradedPBasis_t1Base {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p] :
    GradedPBasis (t1Valuation k ε χ hχ) p fun a : σ → Fin p =>
      t1Monomial k ε fun i => ((a i : ℕ) : ℤ) := by
  have h : (fun a : σ → Fin p => t1Monomial k ε fun i => ((a i : ℕ) : ℤ)) =
      fun a : σ → Fin p => ∏ i, t1Var k ε i ^ (a i : ℕ) :=
    funext fun a => t1Monomial_natCast_eq_prod ε fun i => (a i : ℕ)
  rw [h]
  exact gradedPBasis_t1Var_prod ε χ hχ
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem t1_mem_range_of_pow_eq {L : Type*} [Field L] [Algebra (t1Base k ε) L] {p : ℕ}
    [Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP L p] {w : Valuation L Γ₀}
    (hL : ImmediateOver (t1Valuation k ε χ hχ) w) {y : L} {c : t1Base k ε}
    (hc : y ^ p = algebraMap (t1Base k ε) L c) : ∃ a : t1Base k ε, algebraMap (t1Base k ε) L a = y :=
  (gradedPBasis_t1Base ε χ hχ (p := p)).mem_range_of_pow_eq hL hc
end T1PBasis
end Singularity
end

-- Singularity.Valuation.T1TowerPGroup
section
open IntermediateField Module
universe u
namespace Singularity
section Subgroups
variable {G : Type*} [Group G] [Finite G] (p : ℕ) [hp : Fact p.Prime]
theorem exists_subgroup_le_card_pow {H : Subgroup G} {s j : ℕ} (hH : Nat.card H = p ^ s)
    (hsj : s ≤ j) (hj : p ^ j ∣ Nat.card G) :
    ∃ N : Subgroup G, H ≤ N ∧ Nat.card N = p ^ j := by
  induction j, hsj using Nat.le_induction with
  | base => exact ⟨H, le_rfl, hH⟩
  | succ j _ ih =>
    obtain ⟨N, hHN, hN⟩ := ih ((pow_dvd_pow p (Nat.le_succ j)).trans hj)
    obtain ⟨N', hN', hNN'⟩ := Sylow.exists_subgroup_card_pow_succ hj hN
    exact ⟨N', hHN.trans hNN', hN'⟩
end Subgroups
section Fields
variable (p : ℕ) [hp : Fact p.Prime] {K L : Type u} [Field K] [Field L] [Algebra K L]
theorem exists_isGalois_le_finrank_eq_prime [FiniteDimensional K L] [IsGalois K L] {r : ℕ}
    (hd : finrank K L = p ^ (r + 1)) (F : IntermediateField K L) (hF : F ≠ ⊥) :
    ∃ M : IntermediateField K L, M ≤ F ∧ IsGalois K M ∧ finrank K M = p ∧
      finrank M L = p ^ r := by
  have hcard : Nat.card (L ≃ₐ[K] L) = p ^ (r + 1) := by
    rw [IsGalois.card_aut_eq_finrank, hd]
  have : Finite (L ≃ₐ[K] L) := Nat.finite_of_card_ne_zero (by
    rw [hcard]
    exact pow_ne_zero _ hp.out.ne_zero)
  have hmulF := Module.finrank_mul_finrank K F L
  have hdvd : finrank F L ∣ p ^ (r + 1) := by
    rw [← hd, ← hmulF]
    exact dvd_mul_left _ _
  obtain ⟨s, hs, hsF⟩ := (Nat.dvd_prime_pow hp.out).1 hdvd
  have hsr : s ≤ r := by
    by_contra h
    have hs' : s = r + 1 := by omega
    rw [hsF, hs', hd] at hmulF
    have h1 : finrank K F = 1 :=
      Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos (r + 1)) (hmulF.trans (one_mul _).symm)
    exact hF (IntermediateField.finrank_eq_one_iff.1 h1)
  have hH : Nat.card F.fixingSubgroup = p ^ s := by
    rw [IsGalois.card_fixingSubgroup_eq_finrank, hsF]
  obtain ⟨N, hHN, hN⟩ := exists_subgroup_le_card_pow p hH hsr
    (hcard ▸ pow_dvd_pow p (Nat.le_succ r))
  have hindex : N.index = p := by
    have h := N.card_mul_index
    rw [hN, hcard, pow_succ] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos r) h
  have hminFac : (Nat.card (L ≃ₐ[K] L)).minFac = p := by
    rw [hcard]
    have hq := Nat.minFac_prime (Nat.one_lt_pow (Nat.succ_ne_zero r) hp.out.one_lt).ne'
    exact (Nat.prime_dvd_prime_iff_eq hq hp.out).1 (hq.dvd_of_dvd_pow (Nat.minFac_dvd _))
  have : N.Normal := Subgroup.normal_of_index_eq_minFac_card (hindex.trans hminFac.symm)
  have hML : finrank (IntermediateField.fixedField N) L = p ^ r := by
    rw [IntermediateField.finrank_fixedField_eq_card, hN]
  have hmul := Module.finrank_mul_finrank K (IntermediateField.fixedField N) L
  refine ⟨IntermediateField.fixedField N, ?_, inferInstance, ?_, hML⟩
  · rw [← IsGalois.fixedField_fixingSubgroup F]
    exact IntermediateField.fixedField_le hHN
  · rw [hML, hd, pow_succ] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos r) (hmul.trans (mul_comm _ _))
variable [CharP K p]
theorem exists_artinSchreier_tower_le [FiniteDimensional K L] [IsGalois K L] {r : ℕ}
    (hd : finrank K L = p ^ r) (F : IntermediateField K L) :
    ∃ (n : ℕ) (E : ℕ → IntermediateField K L) (θ : ℕ → L), E 0 = ⊥ ∧ E n = F ∧
      ∀ i < n, E (i + 1) = E i ⊔ K⟮θ i⟯ ∧ θ i ∉ E i ∧ θ i ^ p - θ i ∈ E i ∧
        (E i).relfinrank (E (i + 1)) = p := by
  induction r generalizing K with
  | zero =>
    have hbot : (⊥ : IntermediateField K L) = ⊤ := by
      rw [eq_comm, ← IntermediateField.finrank_eq_one_iff, IntermediateField.finrank_top', hd,
        pow_zero]
    refine ⟨0, fun _ => ⊥, fun _ => 0, rfl, ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    exact le_antisymm bot_le (hbot ▸ le_top)
  | succ r ih =>
    by_cases hF : F = ⊥
    · exact ⟨0, fun _ => ⊥, fun _ => 0, rfl, hF.symm,
        fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    obtain ⟨M, hMF, hMgal, hM, hML⟩ := exists_isGalois_le_finrank_eq_prime p hd F hF
    have : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
    obtain ⟨θ₀, hθ₀, hθ₀top, -⟩ :=
      exists_artinSchreier_generator (K := K) (L := M) p hM
    obtain ⟨n', E', θ', hE'0, hE'n, hstep⟩ := ih (K := M) hML (extendScalars hMF)
    have hM1 : M = K⟮(θ₀ : L)⟯ := by
      rw [← lift_adjoin_simple, hθ₀top, lift_top]
    have hle : ∀ i, M ≤ (E' i).restrictScalars K := fun i x hx =>
      (E' i).algebraMap_mem ⟨x, hx⟩
    refine ⟨n' + 1, fun i => Nat.casesOn i ⊥ fun j => (E' j).restrictScalars K,
      fun i => Nat.casesOn i (θ₀ : L) θ', rfl, ?_, ?_⟩
    · change (E' n').restrictScalars K = F
      rw [hE'n, extendScalars_restrictScalars]
    intro i hi
    cases i with
    | zero =>
      change (E' 0).restrictScalars K = ⊥ ⊔ K⟮(θ₀ : L)⟯ ∧
        (θ₀ : L) ∉ (⊥ : IntermediateField K L) ∧
        (θ₀ : L) ^ p - θ₀ ∈ (⊥ : IntermediateField K L) ∧
          (⊥ : IntermediateField K L).relfinrank ((E' 0).restrictScalars K) = p
      rw [hE'0, restrictScalars_bot_eq_self, bot_sup_eq, relfinrank_bot_left, hM]
      refine ⟨hM1, fun h => ?_, ?_, rfl⟩
      · have hbot : M = ⊥ := by rw [hM1, adjoin_simple_eq_bot_iff.2 h]
        have h1 : finrank K M = 1 := by rw [hbot, IntermediateField.finrank_bot]
        exact hp.out.one_lt.ne' (hM ▸ h1)
      · obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hθ₀
        refine IntermediateField.mem_bot.2 ⟨a, ?_⟩
        have := congrArg (fun x : M => (x : L)) ha
        simpa using this
    | succ j =>
      obtain ⟨h1, h2, h3, h4⟩ := hstep j (by omega)
      change (E' (j + 1)).restrictScalars K = (E' j).restrictScalars K ⊔ K⟮θ' j⟯ ∧
        θ' j ∉ (E' j).restrictScalars K ∧ θ' j ^ p - θ' j ∈ (E' j).restrictScalars K ∧
          ((E' j).restrictScalars K).relfinrank ((E' (j + 1)).restrictScalars K) = p
      refine ⟨?_, h2, h3, h4⟩
      rw [h1, ← restrictScalars_sup, restrictScalars_adjoin_eq_sup, ← sup_assoc,
        sup_eq_left.2 (hle j)]
omit [CharP K p] in
theorem exists_finrank_eq_pow_of_isPGroup [FiniteDimensional K L] [IsGalois K L]
    (hG : IsPGroup p (L ≃ₐ[K] L)) : ∃ r : ℕ, finrank K L = p ^ r := by
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.1 hG
  exact ⟨r, by rw [← IsGalois.card_aut_eq_finrank, hr]⟩
theorem exists_artinSchreier_tower_le_of_isPGroup [FiniteDimensional K L] [IsGalois K L]
    (hG : IsPGroup p (L ≃ₐ[K] L)) (F : IntermediateField K L) :
    ∃ (n : ℕ) (E : ℕ → IntermediateField K L) (θ : ℕ → L), E 0 = ⊥ ∧ E n = F ∧
      ∀ i < n, E (i + 1) = E i ⊔ K⟮θ i⟯ ∧ θ i ∉ E i ∧ θ i ^ p - θ i ∈ E i ∧
        (E i).relfinrank (E (i + 1)) = p := by
  obtain ⟨r, hr⟩ := exists_finrank_eq_pow_of_isPGroup p hG
  exact exists_artinSchreier_tower_le p hr F
end Fields
end Singularity
end

-- Singularity.Valuation.T1AlgebraicMaximal
section
open IntermediateField Module Polynomial
namespace Singularity
section General
variable {Ω : Type*} [Field Ω]
def IsImmediateWithin (W : ValuationSubring Ω) (F E : Set Ω) : Prop :=
  ∀ z ∈ E, z ≠ 0 → ∃ a ∈ F, W.valuation (z - a) < W.valuation z
theorem IsImmediateWithin.mono {W : ValuationSubring Ω} {F F' E E' : Set Ω} (h : IsImmediateWithin W F E)
    (hF : F ⊆ F') (hE : E' ⊆ E) : IsImmediateWithin W F' E' := fun z hz hz0 =>
  let ⟨a, ha, hlt⟩ := h z (hE hz) hz0
  ⟨a, hF ha, hlt⟩
def IsAlgebraicallyMaximalWithin (W : ValuationSubring Ω) (F : Subfield Ω) : Prop :=
  ∀ α : Ω, IsAlgebraic F α → IsImmediateWithin W F (F⟮α⟯ : Set Ω) → α ∈ F
def TameCompositumImmediate (W : ValuationSubring Ω) (K : Subfield Ω) (p : ℕ) : Prop :=
  ∀ F E : IntermediateField K Ω, FiniteDimensional K F → (finrank K F).Coprime p →
    FiniteDimensional K E → IsImmediateWithin W K E → IsImmediateWithin W F (F ⊔ E : IntermediateField K Ω)
def TameArtinSchreierClosed (W : ValuationSubring Ω) (K : Subfield Ω) (p : ℕ) : Prop :=
  ∀ F : IntermediateField K Ω, FiniteDimensional K F → (finrank K F).Coprime p →
    ∀ θ : Ω, θ ^ p - θ ∈ F → IsImmediateWithin W F (F ⊔ K⟮θ⟯ : IntermediateField K Ω) → θ ∈ F
theorem valuation_multiset_sum_le {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation Ω Γ₀) {s : Multiset Ω} {g : Γ₀} (h : ∀ x ∈ s, v x ≤ g) : v s.sum ≤ g := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact v.map_add_le (h a (Multiset.mem_cons_self _ _))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))
theorem valuation_natCast_eq_one_of_coprime {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {p : ℕ}
    [hp : Fact p.Prime] [CharP Ω p] (v : Valuation Ω Γ₀) {n : ℕ} (hn : n.Coprime p) :
    v (n : Ω) = 1 := by
  have hn0 : (n : Ω) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff Ω p]
    exact fun h => (Nat.Prime.coprime_iff_not_dvd hp.out).1 hn.symm h
  have hfrob : (n : Ω) ^ p = n := by
    have h := map_natCast (frobenius Ω p) n
    rwa [frobenius_def] at h
  have hv0 : 0 < v (n : Ω) := by
    rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]
    exact hn0
  have hvp : v (n : Ω) ^ p = v (n : Ω) := by rw [← map_pow, hfrob]
  rcases lt_trichotomy (v (n : Ω)) 1 with h | h | h
  · exact absurd hvp (pow_lt_self_of_lt_one₀ hv0 h hp.out.one_lt).ne
  · exact h
  · exact absurd hvp (lt_self_pow₀ h hp.out.one_lt).ne'
theorem mem_of_isImmediateIn_of_coprime {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]
    (W : ValuationSubring Ω) (K : Subfield Ω)
    [HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap K Ω))] {β : Ω}
    (hsep : IsSeparable K β) (hsp : ((minpoly K β).map (algebraMap K Ω)).Splits)
    (hn : (minpoly K β).natDegree.Coprime p) (hβ : IsImmediateWithin W K (K⟮β⟯ : Set Ω)) : β ∈ K := by
  have hint : IsIntegral K β := hsep.isIntegral
  set f := minpoly K β with hf
  set n := f.natDegree with hndef
  have : CharP K p := (algebraMap K Ω).charP (algebraMap K Ω).injective p
  have hmon : f.Monic := minpoly.monic hint
  have hcard : (f.map (algebraMap K Ω)).roots.card = n := by
    rw [← hsp.natDegree_eq_card_roots, natDegree_map]
  have hsum : algebraMap K Ω f.nextCoeff = -(f.map (algebraMap K Ω)).roots.sum := by
    rw [← nextCoeff_map (algebraMap K Ω).injective]
    exact hsp.nextCoeff_eq_neg_sum_roots_of_monic (hmon.map _)
  have hnK : (n : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact fun h => (Nat.Prime.coprime_iff_not_dvd hp.out).1 hn.symm h
  set b : K := -f.nextCoeff / n with hb
  have hkey : (n : Ω) * (β - algebraMap K Ω b) =
      ((f.map (algebraMap K Ω)).roots.map fun r => β - r).sum := by
    have hnΩ : (n : Ω) ≠ 0 := by
      rw [← map_natCast (algebraMap K Ω)]
      exact (_root_.map_ne_zero _).2 hnK
    have hroots : (f.map (algebraMap K Ω)).roots.sum = -algebraMap K Ω f.nextCoeff := by
      rw [hsum, neg_neg]
    rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, hcard, nsmul_eq_mul,
      Multiset.map_id', hroots, hb, map_div₀, map_neg, map_natCast, mul_sub]
    congr 1
    field_simp
  have hconj : ∀ r ∈ (f.map (algebraMap K Ω)).roots, ∀ a : K,
      W.valuation (r - algebraMap K Ω a) = W.valuation (β - algebraMap K Ω a) := by
    intro r hr a
    have hr' : aeval r f = 0 := by
      rw [mem_roots (hmon.map _).ne_zero, IsRoot, eval_map_algebraMap] at hr
      exact hr
    have h := valuation_aeval_eq_of_isConjRoot W.valuation hsep hsp
      (isConjRoot_of_aeval_eq_zero hint hr') (X - C a)
    simpa using h
  have hle : ∀ a : K, W.valuation (β - algebraMap K Ω b) ≤ W.valuation (β - algebraMap K Ω a) := by
    intro a
    have h1 : W.valuation ((n : Ω) * (β - algebraMap K Ω b)) = W.valuation (β - algebraMap K Ω b) := by
      rw [map_mul, valuation_natCast_eq_one_of_coprime W.valuation hn, one_mul]
    rw [← h1, hkey]
    refine valuation_multiset_sum_le W.valuation fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    have hsub : β - r = (β - algebraMap K Ω a) - (r - algebraMap K Ω a) := by ring
    rw [hsub]
    exact (Valuation.map_sub _ _ _).trans (by rw [hconj r hr a, max_self])
  by_contra hβK
  have hz0 : β - algebraMap K Ω b ≠ 0 := by
    intro h
    apply hβK
    rw [sub_eq_zero.1 h]
    exact b.2
  have hzmem : β - algebraMap K Ω b ∈ (K⟮β⟯ : Set Ω) :=
    sub_mem (mem_adjoin_simple_self K β) (IntermediateField.algebraMap_mem _ b)
  obtain ⟨a, ha, hlt⟩ := hβ _ hzmem hz0
  have h2 := hle (b + ⟨a, ha⟩)
  rw [map_add] at h2
  have h3 : β - (algebraMap K Ω b + algebraMap K Ω ⟨a, ha⟩) = β - algebraMap K Ω b - a := by
    rw [sub_add_eq_sub_sub]
    rfl
  rw [h3] at h2
  exact not_lt_of_ge h2 hlt
variable [IsAlgClosed Ω]
theorem mem_of_isSeparable_of_isImmediateIn {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]
    (W : ValuationSubring Ω) (K : Subfield Ω)
    [HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap K Ω))]
    (hI : TameCompositumImmediate W K p) (hA : TameArtinSchreierClosed W K p) {β : Ω}
    (hsep : IsSeparable K β) (hβ : IsImmediateWithin W K (K⟮β⟯ : Set Ω)) : β ∈ K := by
  classical
  have hint : IsIntegral K β := hsep.isIntegral
  have hsp : ((minpoly K β).map (algebraMap K Ω)).Splits := IsAlgClosed.splits _
  let N : IntermediateField K Ω := adjoin K ((minpoly K β).rootSet Ω)
  have : (minpoly K β).IsSplittingField K N := adjoin_rootSet_isSplittingField hsp
  have : FiniteDimensional K N := IsSplittingField.finiteDimensional N (minpoly K β)
  have : IsGalois K N := IsGalois.of_separable_splitting_field (p := minpoly K β) hsep
  have hβN : β ∈ N := subset_adjoin K _ (by
    rw [mem_rootSet]
    exact ⟨minpoly.ne_zero hint, minpoly.aeval K β⟩)
  let β' : N := ⟨β, hβN⟩
  obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow p (N ≃ₐ[K] N)))
  let F' : IntermediateField K N := fixedField (S : Subgroup (N ≃ₐ[K] N))
  have hdeg : finrank K F' = (S : Subgroup (N ≃ₐ[K] N)).index := by
    have h1 := Module.finrank_mul_finrank K F' N
    have h2 : finrank F' N = Nat.card (S : Subgroup (N ≃ₐ[K] N)) :=
      finrank_fixedField_eq_card (S : Subgroup (N ≃ₐ[K] N))
    rw [h2, ← IsGalois.card_aut_eq_finrank K N, ← Subgroup.index_mul_card (S : Subgroup (N ≃ₐ[K] N))] at h1
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
  have hcop : (finrank K F').Coprime p := by
    rw [hdeg]
    exact ((Nat.Prime.coprime_iff_not_dvd hp.out).2 (S.not_dvd_index)).symm
  by_cases hβF : β' ∈ F'
  ·
    let c : F' := ⟨β', hβF⟩
    have hc : minpoly K β = minpoly K c := by
      have e1 : minpoly K β = minpoly K β' :=
        minpoly.algebraMap_eq (algebraMap N Ω).injective β'
      have e2 : minpoly K β' = minpoly K c :=
        minpoly.algebraMap_eq (algebraMap F' N).injective c
      rw [e1, e2]
    have hcint : IsIntegral K c := Algebra.IsIntegral.isIntegral c
    have hdvd : (minpoly K β).natDegree ∣ finrank K F' := by
      rw [hc]
      exact minpoly.degree_dvd hcint
    exact mem_of_isImmediateIn_of_coprime W K hsep hsp (Nat.Coprime.coprime_dvd_left hdvd hcop) hβ
  ·
    exfalso
    have : FiniteDimensional F' N := Module.Finite.right K F' N
    have : CharP N p := (algebraMap N Ω).charP (algebraMap N Ω).injective p
    have : CharP F' p := (algebraMap F' N).charP (algebraMap F' N).injective p
    have hG : IsPGroup p (N ≃ₐ[F'] N) :=
      S.isPGroup'.of_equiv ((MulEquiv.subgroupCongr
        (fixingSubgroup_fixedField (S : Subgroup (N ≃ₐ[K] N))).symm).trans (fixingSubgroupEquiv F'))
    obtain ⟨n, E, θ, h0, hn, hstep⟩ :=
      exists_artinSchreier_tower_le_of_isPGroup p hG (adjoin F' {β'})
    have hn0 : n ≠ 0 := by
      rintro rfl
      apply hβF
      have hmem : β' ∈ (⊥ : IntermediateField F' N) := by
        rw [← h0, hn]
        exact mem_adjoin_simple_self F' β'
      obtain ⟨x, hx⟩ := IntermediateField.mem_bot.1 hmem
      rw [← hx]
      exact x.2
    obtain ⟨hE1, hθ0, hθp, -⟩ := hstep 0 (Nat.pos_of_ne_zero hn0)
    have hmono : ∀ j, 1 ≤ j → j ≤ n → E 1 ≤ E j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j _ ih =>
        intro hjn
        rw [(hstep j (by omega)).1]
        exact (ih (by omega)).trans le_sup_left
    have hθE : θ 0 ∈ adjoin F' {β'} := by
      rw [← hn]
      refine hmono n (Nat.one_le_iff_ne_zero.2 hn0) le_rfl ?_
      rw [hE1]
      exact (le_sup_right : F'⟮θ 0⟯ ≤ E 0 ⊔ F'⟮θ 0⟯) (mem_adjoin_simple_self F' (θ 0))
    have hθF : θ 0 ∉ F' := by
      intro h
      apply hθ0
      rw [h0]
      exact IntermediateField.mem_bot.2 ⟨⟨θ 0, h⟩, rfl⟩
    have hθpF : θ 0 ^ p - θ 0 ∈ F' := by
      rw [h0] at hθp
      obtain ⟨x, hx⟩ := IntermediateField.mem_bot.1 hθp
      rw [← hx]
      exact x.2
    let FΩ : IntermediateField K Ω := F'.map N.val
    have hFΩ : FiniteDimensional K FΩ := LinearEquiv.finiteDimensional (F'.equivMap N.val).toLinearEquiv
    have hFΩdeg : finrank K FΩ = finrank K F' := (F'.equivMap N.val).toLinearEquiv.finrank_eq.symm
    let T : IntermediateField K N := (FΩ ⊔ K⟮β⟯).comap N.val
    have hFT : F' ≤ T := fun x hx => (le_sup_left : FΩ ≤ FΩ ⊔ K⟮β⟯) ⟨x, hx, rfl⟩
    have hβT : β' ∈ T := (le_sup_right : K⟮β⟯ ≤ FΩ ⊔ K⟮β⟯) (mem_adjoin_simple_self K β)
    have hθT : θ 0 ∈ T := by
      have hle : adjoin F' {β'} ≤ extendScalars hFT := by
        rw [adjoin_simple_le_iff]
        exact hβT
      exact hle hθE
    have hθΩ : (θ 0 : Ω) ∈ FΩ ⊔ K⟮β⟯ := hθT
    have himm : IsImmediateWithin W FΩ (FΩ ⊔ K⟮β⟯ : IntermediateField K Ω) :=
      hI FΩ K⟮β⟯ hFΩ (hFΩdeg ▸ hcop) (adjoin.finiteDimensional hint) hβ
    have himm' : IsImmediateWithin W FΩ (FΩ ⊔ K⟮(θ 0 : Ω)⟯ : IntermediateField K Ω) :=
      himm.mono subset_rfl (sup_le le_sup_left (adjoin_simple_le_iff.2 hθΩ))
    have hθpΩ : (θ 0 : Ω) ^ p - θ 0 ∈ FΩ := ⟨θ 0 ^ p - θ 0, hθpF, rfl⟩
    obtain ⟨y, hy, hyθ⟩ := hA FΩ hFΩ (hFΩdeg ▸ hcop) _ hθpΩ himm'
    have : y = θ 0 := Subtype.val_injective hyθ
    exact hθF (this ▸ hy)
end General
section T1
variable {σ k Γ' : Type*} [Field k] [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ']
  [Archimedean Γ'] [Fintype σ] [DecidableEq σ]
theorem hahnHenselizationEmbedding_t1Monomial (ε : (σ → ℤ) ≃+ Γ') (γ : σ → ℤ) :
    hahnHenselizationEmbedding (rationalHahnLF k ε) (t1Monomial k ε γ) = HahnSeries.single (ε γ) 1 := by
  have h := hahnHenselizationEmbedding_t1_monomial (k := k) ε 1 γ
  rwa [map_one, one_mul] at h
variable (k) in
noncomputable def t1Char (ε : (σ → ℤ) ≃+ Γ') : AddChar Γ' (hahnClosureValuationSubring Γ' k).ValueGroup where
  toFun g := (hahnClosureValuationSubring Γ' k).valuation (t1Monomial k ε (ε.symm g) : HahnClosure Γ' k)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by simp [AddChar.map_add_eq_mul]
theorem le_iff_t1Char (ε : (σ → ℤ) ≃+ Γ') (g g' : Γ') : g ≤ g' ↔ t1Char k ε g' ≤ t1Char k ε g := by
  set W := hahnClosureValuationSubring Γ' k
  have hm : ∀ h : Γ', (t1Monomial k ε (ε.symm h) : HahnClosure Γ' k) ≠ 0 := fun h => by
    rw [Ne, ZeroMemClass.coe_eq_zero]
    exact (AddChar.val_isUnit _ _).ne_zero
  have hsplit : (t1Monomial k ε (ε.symm g') : HahnClosure Γ' k) =
      (t1Monomial k ε (ε.symm (g' - g)) : HahnClosure Γ' k) * (t1Monomial k ε (ε.symm g) : HahnClosure Γ' k) := by
    rw [← Subfield.coe_mul, ← AddChar.map_add_eq_mul, ← map_add, sub_add_cancel]
  have hpos : 0 < W.valuation (t1Monomial k ε (ε.symm g) : HahnClosure Γ' k) := by
    rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]
    exact hm g
  show g ≤ g' ↔ W.valuation (t1Monomial k ε (ε.symm g') : HahnClosure Γ' k) ≤
    W.valuation (t1Monomial k ε (ε.symm g) : HahnClosure Γ' k)
  rw [hsplit, map_mul, mul_le_iff_le_one_left hpos, ValuationSubring.valuation_le_one_iff,
    mem_hahnClosureValuationSubring_iff_orderTop, hahnHenselizationEmbedding_t1Monomial,
    AddEquiv.apply_symm_apply, HahnSeries.orderTop_single one_ne_zero, ← WithTop.coe_zero,
    WithTop.coe_le_coe, sub_nonneg]
theorem t1Valuation_t1Char (ε : (σ → ℤ) ≃+ Γ') (y : t1Base k ε) :
    t1Valuation k ε (t1Char k ε) (le_iff_t1Char ε) y =
      (hahnClosureValuationSubring Γ' k).valuation (y : HahnClosure Γ' k) := by
  set W := hahnClosureValuationSubring Γ' k
  set v := t1Valuation k ε (t1Char k ε) (le_iff_t1Char ε)
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  obtain ⟨γ, hγ⟩ := exists_t1Valuation_eq ε (t1Char k ε) (le_iff_t1Char ε) hy
  set m := t1Monomial k ε γ
  have hm0 : m ≠ 0 := (AddChar.val_isUnit _ _).ne_zero
  set u := y * m⁻¹ with hu
  have hvu : v u = 1 := by
    rw [hu, map_mul, map_inv₀, hγ, mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 hm0)]
  have hmem : ∀ z : t1Base k ε, v z = 1 → W.valuation (z : HahnClosure Γ' k) ≤ 1 := fun z hz => by
    have h : z ∈ v.valuationSubring := (Valuation.mem_valuationSubring_iff _ _).2 hz.le
    rw [valuationSubring_t1Valuation] at h
    exact (ValuationSubring.valuation_le_one_iff _ _).2 h
  have hu0 : u ≠ 0 := mul_ne_zero hy (inv_ne_zero hm0)
  have hWu : W.valuation (u : HahnClosure Γ' k) = 1 := by
    have h1 := hmem u hvu
    have h2 := hmem u⁻¹ (by rw [map_inv₀, hvu, inv_one])
    have hpos : 0 < W.valuation (u : HahnClosure Γ' k) := by
      rw [pos_iff_ne_zero, Ne, Valuation.zero_iff, ZeroMemClass.coe_eq_zero]
      exact hu0
    rw [Subfield.coe_inv, map_inv₀, inv_le_one₀ hpos] at h2
    exact le_antisymm h1 h2
  have hy' : (y : HahnClosure Γ' k) = (u : HahnClosure Γ' k) * (m : HahnClosure Γ' k) := by
    rw [← Subfield.coe_mul, hu, mul_assoc, inv_mul_cancel₀ hm0, mul_one]
  rw [hγ, t1Valuation_t1Monomial, hy', map_mul, hWu, one_mul]
  show W.valuation (t1Monomial k ε (ε.symm (ε γ)) : HahnClosure Γ' k) = _
  rw [AddEquiv.symm_apply_apply]
theorem immediateOver_of_isImmediateIn (ε : (σ → ℤ) ≃+ Γ')
    (E : IntermediateField (t1Base k ε) (HahnClosure Γ' k))
    (hE : IsImmediateWithin (hahnClosureValuationSubring Γ' k) (t1Base k ε) E) :
    ImmediateOver (t1Valuation k ε (t1Char k ε) (le_iff_t1Char ε))
      ((hahnClosureValuationSubring Γ' k).valuation.comap (algebraMap E (HahnClosure Γ' k))) where
  valuation_algebraMap c := (t1Valuation_t1Char ε c).symm
  exists_valuation_eq y hy := by
    have hy' : (y : HahnClosure Γ' k) ≠ 0 := by
      rw [Ne, ZeroMemClass.coe_eq_zero]
      exact hy
    obtain ⟨a, ha, hlt⟩ := hE y y.2 hy'
    refine ⟨⟨a, ha⟩, ?_⟩
    rw [t1Valuation_t1Char]
    show (hahnClosureValuationSubring Γ' k).valuation (y : HahnClosure Γ' k) = _
    rw [Valuation.map_sub_swap] at hlt
    exact (Valuation.map_eq_of_sub_lt _ hlt).symm
  exists_valuation_sub_lt_one y hy := by
    have hy' : (y : HahnClosure Γ' k) ≠ 0 := by
      intro h
      have h0 : y = 0 := Subtype.ext h
      rw [h0, map_zero] at hy
      exact zero_ne_one hy
    obtain ⟨a, ha, hlt⟩ := hE y y.2 hy'
    refine ⟨⟨a, ha⟩, ?_⟩
    have hy1 : (hahnClosureValuationSubring Γ' k).valuation (y : HahnClosure Γ' k) = 1 := hy
    rw [← hy1]
    exact hlt
omit [Fintype σ] in
theorem charP_hahnClosure (ε : (σ → ℤ) ≃+ Γ') (p : ℕ) [CharP k p] : CharP (HahnClosure Γ' k) p :=
  have := charP_t1Base (k := k) ε p
  charP_of_injective_algebraMap' (t1Base k ε) p
omit [Fintype σ] in
theorem henselianLocalRing_t1Base (ε : (σ → ℤ) ≃+ Γ') :
    HenselianLocalRing ((hahnClosureValuationSubring Γ' k).valuation.valuationSubring.comap
      (algebraMap (t1Base k ε) (HahnClosure Γ' k))) := by
  rw [ValuationSubring.valuationSubring_valuation]
  exact henselianLocalRing_hahnHenselization (rationalHahnLF k ε)
theorem mem_t1Base_of_pow_mem (ε : (σ → ℤ) ≃+ Γ') {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (E : IntermediateField (t1Base k ε) (HahnClosure Γ' k))
    (hE : IsImmediateWithin (hahnClosureValuationSubring Γ' k) (t1Base k ε) E) {y : HahnClosure Γ' k}
    (hy : y ∈ E) (hyp : y ^ p ∈ t1Base k ε) : y ∈ t1Base k ε := by
  have := charP_hahnClosure (k := k) ε p
  have : CharP E p := (algebraMap E (HahnClosure Γ' k)).charP (algebraMap E (HahnClosure Γ' k)).injective p
  obtain ⟨a, ha⟩ := t1_mem_range_of_pow_eq ε (t1Char k ε) (le_iff_t1Char ε)
    (immediateOver_of_isImmediateIn ε E hE) (y := ⟨y, hy⟩) (c := ⟨y ^ p, hyp⟩) rfl
  have ha' : (a : HahnClosure Γ' k) = y := congrArg Subtype.val ha
  rw [← ha']
  exact a.2
theorem artinSchreier_mem_t1Base (ε : (σ → ℤ) ≃+ Γ') {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k]
    {θ : HahnClosure Γ' k} (hθ : θ ^ p - θ ∈ t1Base k ε)
    (hE : IsImmediateWithin (hahnClosureValuationSubring Γ' k) (t1Base k ε) ((t1Base k ε)⟮θ⟯ : Set _)) :
    θ ∈ t1Base k ε := by
  obtain ⟨c, hc⟩ := t1_artinSchreier_mem_range ε (t1Char k ε) (le_iff_t1Char ε)
    (immediateOver_of_isImmediateIn ε _ hE) (ϑ := ⟨θ, mem_adjoin_simple_self _ θ⟩)
    (a := ⟨θ ^ p - θ, hθ⟩) rfl
  have hc' : (c : HahnClosure Γ' k) = θ := congrArg Subtype.val hc
  rw [← hc']
  exact c.2
theorem isAlgebraicallyMaximalIn_t1Base (ε : (σ → ℤ) ≃+ Γ') {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    [PerfectRing k p]
    (hI : TameCompositumImmediate (hahnClosureValuationSubring Γ' k) (t1Base k ε) p)
    (hA : TameArtinSchreierClosed (hahnClosureValuationSubring Γ' k) (t1Base k ε) p) :
    IsAlgebraicallyMaximalWithin (hahnClosureValuationSubring Γ' k) (t1Base k ε) := by
  intro α hα hE
  have := charP_hahnClosure (k := k) ε p
  have := charP_t1Base (k := k) ε p
  have := henselianLocalRing_t1Base (k := k) ε
  have hint : IsIntegral (t1Base k ε) α := hα.isIntegral
  obtain ⟨n, g, hgs, hge⟩ :=
    exists_separable_of_irreducible p (minpoly.irreducible hint) hp.out.ne_zero
  have hsep : IsSeparable (t1Base k ε) (α ^ p ^ n) := by
    refine hgs.of_dvd (minpoly.dvd _ _ ?_)
    rw [← expand_aeval, hge, minpoly.aeval]
  have hpow : α ^ p ^ n ∈ t1Base k ε :=
    mem_of_isSeparable_of_isImmediateIn _ _ hI hA hsep
      (hE.mono subset_rfl (fun x hx => (adjoin_simple_le_iff.2
        (pow_mem (mem_adjoin_simple_self (t1Base k ε) α) _)) hx))
  have hdown : ∀ m : ℕ, ∀ y ∈ (t1Base k ε)⟮α⟯, y ^ p ^ m ∈ t1Base k ε → y ∈ t1Base k ε := by
    intro m
    induction m with
    | zero => intro y _ h; simpa using h
    | succ m ih =>
      intro y hy h
      have hyp : y ^ p ∈ t1Base k ε := ih (y ^ p) (pow_mem hy p) (by rwa [← pow_mul, ← pow_succ'])
      exact mem_t1Base_of_pow_mem ε _ hE hy hyp
  exact hdown n α (mem_adjoin_simple_self _ α) hpow
end T1
end Singularity
end

-- Singularity.Valuation.T1ResidueField
section
open Finset Polynomial
namespace Singularity
section General
variable {k K L M Γ₀ Γ₁ : Type*} [Field k] [Field K] [Field L] [Field M]
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]
def ResidueSurjective (w : Valuation L Γ₀) (ι : k →+* L) : Prop :=
  ∀ y : L, w y ≤ 1 → ∃ e : k, w (y - ι e) < 1
theorem ResidueSurjective.comap {w : Valuation M Γ₀} {ιM : k →+* M} (h : ResidueSurjective w ιM)
    (j : L →+* M) {ι : k →+* L} (hj : ∀ e : k, j (ι e) = ιM e) :
    ResidueSurjective (w.comap j) ι := by
  intro y hy
  obtain ⟨e, he⟩ := h (j y) hy
  refine ⟨e, ?_⟩
  show w (j (y - ι e)) < 1
  rwa [map_sub, hj]
theorem ResidueSurjective.congr {w w' : Valuation L Γ₀} {ι : k →+* L}
    (h : ResidueSurjective w ι) (hw : ∀ y, w y = w' y) : ResidueSurjective w' ι := by
  intro y hy
  obtain ⟨e, he⟩ := h y (by rwa [hw])
  exact ⟨e, by rwa [← hw]⟩
variable [IsAlgClosed k] [Algebra K L]
theorem ResidueSurjective.exists_sub_lt_one_of_isAlgebraic {v : Valuation K Γ₀}
    {w : Valuation L Γ₀} (hv : ∀ a : K, w (algebraMap K L a) = v a) {ι : k →+* K}
    (hι : ∀ e : k, e ≠ 0 → v (ι e) = 1) (h : ResidueSurjective v ι) {y : L}
    (hy : IsAlgebraic K y) (hy1 : w y ≤ 1) : ∃ e : k, w (y - algebraMap K L (ι e)) < 1 := by
  classical
  obtain ⟨P, hP0, hPy⟩ := hy
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image P.support (fun i => v (P.coeff i))
    (Polynomial.support_nonempty.2 hP0)
  have hc0 : P.coeff n ≠ 0 := Polynomial.mem_support_iff.1 hn
  have hvc0 : v (P.coeff n) ≠ 0 := (Valuation.ne_zero_iff v).2 hc0
  set a : ℕ → K := fun i => (P.coeff n)⁻¹ * P.coeff i with ha
  have ha1 : ∀ i, v (a i) ≤ 1 := by
    intro i
    simp only [ha]
    rw [map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 hvc0), mul_one]
    by_cases hi : i ∈ P.support
    · exact hmax i hi
    · rw [Polynomial.notMem_support_iff.1 hi, map_zero]
      exact zero_le
  have han : a n = 1 := by
    simp only [ha]
    exact inv_mul_cancel₀ hc0
  choose e he using fun i => h (a i) (ha1 i)
  set φ : k →+* L := (algebraMap K L).comp ι with hφ
  have hsum0 : ∑ i ∈ P.support, algebraMap K L (a i) * y ^ i = 0 := by
    have h' : (aeval y) P = ∑ i ∈ P.support, algebraMap K L (P.coeff i) * y ^ i := by
      rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
    calc ∑ i ∈ P.support, algebraMap K L (a i) * y ^ i
        = algebraMap K L (P.coeff n)⁻¹ * (aeval y) P := by
          rw [h', Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [ha, map_mul]
          ring
      _ = 0 := by rw [hPy, mul_zero]
  set R : k[X] := ∑ i ∈ P.support, monomial i (e i) with hR
  have hRn : R.coeff n = e n := by
    rw [hR, finsetSum_coeff, Finset.sum_eq_single n]
    · rw [coeff_monomial, if_pos rfl]
    · intro i _ hi
      rw [coeff_monomial, if_neg hi]
    · intro hn'
      exact absurd hn hn'
  have hen : e n ≠ 0 := by
    intro h0
    have h1 := he n
    rw [h0, map_zero, sub_zero, han, map_one] at h1
    exact lt_irrefl _ h1
  have hR0 : R ≠ 0 := fun h0 => hen (by rw [← hRn, h0, coeff_zero])
  have hReval : R.eval₂ φ y = ∑ i ∈ P.support, φ (e i) * y ^ i := by
    rw [hR, eval₂_finsetSum]
    simp only [eval₂_monomial]
  have hRlt : w (R.eval₂ φ y) < 1 := by
    have hdiff : R.eval₂ φ y = -∑ i ∈ P.support, algebraMap K L (a i - ι (e i)) * y ^ i := by
      rw [hReval, ← sub_eq_zero, sub_neg_eq_add, ← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans hsum0
      rw [hφ, RingHom.comp_apply, map_sub]
      ring
    rw [hdiff, Valuation.map_neg]
    refine Valuation.map_sum_lt w one_ne_zero fun i _ => ?_
    rw [map_mul, hv, map_pow]
    calc v (a i - ι (e i)) * w y ^ i ≤ v (a i - ι (e i)) * 1 := by
          gcongr
          exact pow_le_one' hy1 i
      _ < 1 := by rw [mul_one]; exact he i
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := R))
  by_contra hne
  simp only [not_exists, not_lt] at hne
  have hge : 1 ≤ w (R.eval₂ φ y) := by
    rw [← hsplit, eval₂_mul, eval₂_C, eval₂_multiset_prod, Multiset.map_map, map_mul,
      map_multiset_prod, Multiset.map_map]
    have hlc : w (φ R.leadingCoeff) = 1 := by
      rw [hφ, RingHom.comp_apply, hv, hι _ (leadingCoeff_ne_zero.2 hR0)]
    rw [hlc, one_mul]
    refine Multiset.one_le_prod_of_one_le fun x hx => ?_
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hx
    simp only [Function.comp_apply, eval₂_sub, eval₂_X, eval₂_C]
    exact hne r
  exact absurd hRlt (not_lt.2 hge)
theorem ResidueSurjective.of_isAlgebraic [Algebra.IsAlgebraic K L] {v : Valuation K Γ₀}
    {w : Valuation L Γ₀} (hv : ∀ a : K, w (algebraMap K L a) = v a) {ι : k →+* K}
    (hι : ∀ e : k, e ≠ 0 → v (ι e) = 1) (h : ResidueSurjective v ι) :
    ResidueSurjective w ((algebraMap K L).comp ι) := fun y hy =>
  h.exists_sub_lt_one_of_isAlgebraic hv hι (Algebra.IsAlgebraic.isAlgebraic y) hy
end General
section Hahn
variable {Γ' k : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [Archimedean Γ']
  [Field k]
variable (Γ' k) in
noncomputable def lfConst : k →+* locallyFiniteSubfield Γ' k :=
  (HahnSeries.C : k →+* HahnSeries Γ' k).codRestrict _ fun a => by
    rw [HahnSeries.C_apply]
    exact hahnLocallyFinite_single 0 a
theorem coe_lfConst (a : k) : (lfConst Γ' k a : HahnSeries Γ' k) = HahnSeries.C a :=
  rfl
theorem hahnClosure_valuation_le_one_iff (a : locallyFiniteSubfield Γ' k) :
    (hahnClosureValuationSubring Γ' k).valuation (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) a) ≤ 1 ↔
      0 ≤ (a : HahnSeries Γ' k).orderTop := by
  rw [ValuationSubring.valuation_le_one_iff, mem_hahnClosureValuationSubring_iff]
theorem hahnClosure_valuation_lt_one_iff (a : locallyFiniteSubfield Γ' k) :
    (hahnClosureValuationSubring Γ' k).valuation (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) a) < 1 ↔
      0 < (a : HahnSeries Γ' k).orderTop := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [map_zero, zero_lt_one, true_iff, ZeroMemClass.coe_zero, HahnSeries.orderTop_zero]
    exact WithTop.coe_lt_top 0
  have ha' : (a : HahnSeries Γ' k) ≠ 0 := fun h => ha (Subtype.ext h)
  have hx : algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) a ≠ 0 :=
    (_root_.map_ne_zero _).2 ha
  rw [← inv_inv (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) a),
    ← Valuation.one_lt_val_iff _ (inv_ne_zero hx), ← not_le, ← map_inv₀,
    hahnClosure_valuation_le_one_iff, Subfield.coe_inv,
    ← HahnSeries.order_eq_orderTop_of_ne_zero (inv_ne_zero ha'), hahn_order_inv ha',
    ← HahnSeries.order_eq_orderTop_of_ne_zero ha', ← WithTop.coe_zero, WithTop.coe_le_coe,
    WithTop.coe_lt_coe, neg_nonneg, not_le]
theorem hahnClosure_valuation_lfConst {a : k} (ha : a ≠ 0) :
    (hahnClosureValuationSubring Γ' k).valuation (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) (lfConst Γ' k a)) = 1 := by
  have h0 : (lfConst Γ' k a : HahnSeries Γ' k).orderTop = 0 := by
    rw [coe_lfConst, HahnSeries.C_apply, HahnSeries.orderTop_single ha, WithTop.coe_zero]
  refine le_antisymm ((hahnClosure_valuation_le_one_iff _).2 h0.ge) (not_lt.1 fun h => ?_)
  rw [hahnClosure_valuation_lt_one_iff, h0] at h
  exact lt_irrefl _ h
omit [Archimedean Γ'] in
theorem hahn_orderTop_sub_C_coeff_zero_pos {f : HahnSeries Γ' k} (hf : 0 ≤ f.orderTop) :
    0 < (f - HahnSeries.C (f.coeff 0)).orderTop := by
  set g := f - HahnSeries.C (f.coeff 0) with hg
  by_contra hle
  rw [not_lt] at hle
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, HahnSeries.orderTop_zero] at hle
    exact absurd hle (not_le.2 (WithTop.coe_lt_top 0))
  have hord : g.order ≤ 0 := by
    rw [← WithTop.coe_le_coe, WithTop.coe_zero, HahnSeries.order_eq_orderTop_of_ne_zero hg0]
    exact hle
  have hcoeff := hahn_coeff_order_ne_zero hg0
  have hgc : ∀ i, g.coeff i = f.coeff i - (HahnSeries.single 0 (f.coeff 0)).coeff i := fun i => by
    rw [hg, HahnSeries.coeff_sub, HahnSeries.C_apply]
  rcases hord.lt_or_eq with hlt | heq
  · apply hcoeff
    rw [hgc, HahnSeries.coeff_single_of_ne hlt.ne, sub_zero]
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.2 hlt) hf)
  · apply hcoeff
    rw [heq, hgc, HahnSeries.coeff_single_same, sub_self]
theorem residueSurjective_locallyFinite :
    ResidueSurjective ((hahnClosureValuationSubring Γ' k).valuation.comap (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)))
      (lfConst Γ' k) := by
  intro a ha
  refine ⟨(a : HahnSeries Γ' k).coeff 0, ?_⟩
  show (hahnClosureValuationSubring Γ' k).valuation (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) _) < 1
  rw [hahnClosure_valuation_lt_one_iff, Subfield.coe_sub, coe_lfConst]
  exact hahn_orderTop_sub_C_coeff_zero_pos ((hahnClosure_valuation_le_one_iff a).1 ha)
theorem residueSurjective_hahnClosure [IsAlgClosed k] :
    ResidueSurjective (hahnClosureValuationSubring Γ' k).valuation
      ((algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)).comp (lfConst Γ' k)) :=
  ResidueSurjective.of_isAlgebraic (K := locallyFiniteSubfield Γ' k) (L := HahnClosure Γ' k)
    (v := (hahnClosureValuationSubring Γ' k).valuation.comap
      (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)))
    (fun a => (Valuation.comap_apply _ _ a).symm)
    (fun _ he => hahnClosure_valuation_lfConst he) residueSurjective_locallyFinite
end Hahn
section T1
variable {σ k Γ' Γ₀ : Type*} [Field k] [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ']
  [Archimedean Γ'] [LinearOrderedCommGroupWithZero Γ₀] [DecidableEq σ]
  (ε : (σ → ℤ) ≃+ Γ') (χ : AddChar Γ' Γ₀) (hχ : ∀ g g' : Γ', g ≤ g' ↔ χ g' ≤ χ g)
theorem coe_t1Coeff (a : k) :
    ((t1Coeff k ε a : t1Base k ε) : HahnClosure Γ' k) =
      algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) (lfConst Γ' k a) :=
  (coe_hahnHenselizationOf (rationalHahnLF k ε)
    (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (MvPolynomial.C a))).trans
    (congrArg (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k))
      (Subtype.ext (rationalHahn_C _ _ a)))
variable [Fintype σ]
end T1
end Singularity
end

-- Singularity.Valuation.T1TameExtension
section
open IntermediateField Module Polynomial
namespace Singularity
section Kummer
variable {Ω : Type*} [Field Ω] {σ : Type*}
theorem addChar_sub_mem_of_valuation_eq (W : ValuationSubring Ω) (E : Subfield Ω)
    (Y : AddChar (σ → ℤ) Ω) (hinj : ∀ h h', W.valuation (Y h) = W.valuation (Y h') → h = h')
    (hE : ∀ e ∈ E, e ≠ 0 → ∃ h, Y h ∈ E ∧ W.valuation e = W.valuation (Y h))
    {c c' : Ω} (hc : c ∈ E) (hc' : c' ∈ E) (hc0 : c ≠ 0) (hc0' : c' ≠ 0) {j j' : σ → ℤ}
    (hv : W.valuation (c * Y j) = W.valuation (c' * Y j')) : Y (j - j') ∈ E := by
  obtain ⟨h, hhE, hh⟩ := hE (c' / c) (div_mem hc' hc) (div_ne_zero hc0' hc0)
  have h1 : W.valuation c ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  have h2 : W.valuation (Y j') ≠ 0 := (Valuation.ne_zero_iff _).2 (addChar_ne_zero Y j')
  have hYj : W.valuation (Y (j - j')) = W.valuation (Y h) := by
    rw [← hh, AddChar.map_sub_eq_div, map_div₀, map_div₀, div_eq_div_iff h2 h1, mul_comm,
      ← map_mul, ← map_mul, hv]
  rw [hinj _ _ hYj]
  exact hhE
theorem exists_lead (W : ValuationSubring Ω) {ι : Type*} (s : Finset ι) (f : ι → Ω)
    (hf : ∀ i ∈ s, ∀ i' ∈ s, f i ≠ 0 → W.valuation (f i) = W.valuation (f i') → i = i')
    (hne : ∃ i ∈ s, f i ≠ 0) :
    ∃ i ∈ s, f i ≠ 0 ∧ W.valuation (∑ i ∈ s, f i) = W.valuation (f i) ∧
      W.valuation (∑ i ∈ s, f i - f i) < W.valuation (f i) := by
  classical
  set v := W.valuation
  obtain ⟨i1, hi1, hf1⟩ := hne
  obtain ⟨i0, hi0, hmax⟩ := s.exists_max_image (fun i => v (f i)) ⟨i1, hi1⟩
  have h0 : f i0 ≠ 0 := by
    intro h
    have h' : v (f i1) ≤ 0 := by simpa [h] using hmax i1 hi1
    exact hf1 ((Valuation.zero_iff _).1 (le_antisymm h' zero_le))
  have hpos : v (f i0) ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  have hlt : ∀ i ∈ s.erase i0, v (f i) < v (f i0) := by
    intro i hi
    obtain ⟨hne, his⟩ := Finset.mem_erase.1 hi
    refine lt_of_le_of_ne (hmax i his) fun heq => hne ?_
    by_cases hfi : f i = 0
    · rw [hfi, map_zero] at heq
      exact absurd heq.symm hpos
    · exact hf i his i0 hi0 hfi heq
  have hrest := v.map_sum_lt hpos hlt
  have hsum : ∑ i ∈ s, f i = f i0 + ∑ i ∈ s.erase i0, f i := (Finset.add_sum_erase s f hi0).symm
  refine ⟨i0, hi0, h0, ?_, ?_⟩
  · rw [hsum]
    exact v.map_add_eq_of_lt_left hrest
  · rw [hsum, add_sub_cancel_left]
    exact hrest
theorem exists_sum_eq_of_distinct (E : Subfield Ω) (Y : AddChar (σ → ℤ) Ω) {ι : Type*}
    (s : Finset ι) (c : ι → Ω) (j : ι → σ → ℤ) (hc : ∀ i ∈ s, c i ∈ E) :
    ∃ (s' : Finset ι) (c' : ι → Ω), s' ⊆ s ∧ (∀ i ∈ s', c' i ∈ E) ∧
      (∀ i ∈ s', ∀ i' ∈ s', Y (j i - j i') ∈ E → i = i') ∧
      ∑ i ∈ s, c i * Y (j i) = ∑ i ∈ s', c' i * Y (j i) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, -⟩
  · exact ⟨∅, c, subset_rfl, by simp, by simp, rfl⟩
  have : Nonempty ι := ⟨i₀⟩
  let L : AddSubgroup (σ → ℤ) :=
    { carrier := {h | Y h ∈ E}
      add_mem' := fun {a b} ha hb => by
        show Y (a + b) ∈ E
        rw [AddChar.map_add_eq_mul]
        exact mul_mem ha hb
      zero_mem' := by
        show Y 0 ∈ E
        rw [AddChar.map_zero_eq_one]
        exact one_mem E
      neg_mem' := fun {a} ha => by
        show Y (-a) ∈ E
        rw [AddChar.map_neg_eq_inv]
        exact inv_mem ha }
  have hL : ∀ a b : σ → ℤ, (a : (σ → ℤ) ⧸ L) = b ↔ Y (a - b) ∈ E := by
    intro a b
    rw [QuotientAddGroup.eq]
    show Y (-a + b) ∈ E ↔ Y (a - b) ∈ E
    rw [show -a + b = -(a - b) by abel, AddChar.map_neg_eq_inv, inv_mem_iff]
  let g : ι → (σ → ℤ) ⧸ L := fun i => (j i : (σ → ℤ) ⧸ L)
  let ρ : (σ → ℤ) ⧸ L → ι := Function.invFunOn g s
  have hρs : ∀ q ∈ s.image g, ρ q ∈ s := fun q hq => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
    exact Function.invFunOn_mem ⟨i, hi, rfl⟩
  have hρg : ∀ q ∈ s.image g, g (ρ q) = q := fun q hq => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
    exact Function.invFunOn_eq ⟨i, hi, rfl⟩
  let c' : ι → Ω := fun i => ∑ i' ∈ s with g i' = g i, c i' * Y (j i' - j i)
  refine ⟨(s.image g).image ρ, c', ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hi
    exact hρs q hq
  · intro i _
    refine sum_mem fun i' hi' => ?_
    obtain ⟨hi's, hg⟩ := Finset.mem_filter.1 hi'
    exact mul_mem (hc i' hi's) ((hL _ _).1 hg)
  · intro i hi i' hi' h
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hi'
    have h' : g (ρ q) = g (ρ q') := (hL _ _).2 h
    rw [hρg q hq, hρg q' hq'] at h'
    rw [h']
  · have hinj : Set.InjOn ρ (s.image g : Set ((σ → ℤ) ⧸ L)) := by
      intro q hq q' hq' h
      rw [← hρg q hq, ← hρg q' hq', h]
    rw [Finset.sum_image hinj,
      ← Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem g hi)
        (fun i => c i * Y (j i))]
    refine Finset.sum_congr rfl fun q hq => ?_
    show _ = (∑ i' ∈ s with g i' = g (ρ q), c i' * Y (j i' - j (ρ q))) * Y (j (ρ q))
    rw [Finset.sum_mul, hρg q hq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← AddChar.map_add_eq_mul, sub_add_cancel]
theorem exists_sum_of_mem_adjoin {K : Type*} [Field K] [Algebra K Ω] (Y : AddChar (σ → ℤ) Ω)
    (E F : IntermediateField K Ω) {n : ℕ} (hn : n ≠ 0) (hY : ∀ j, Y (n • j) ∈ E) {z : Ω}
    (hz : z ∈ adjoin E {x | x ∈ F ∧ ∃ j, Y j = x}) :
    ∃ (N : ℕ) (c : Fin N → Ω) (j : Fin N → σ → ℤ), (∀ i, c i ∈ E) ∧ (∀ i, Y (j i) ∈ F) ∧
      z = ∑ i, c i * Y (j i) := by
  set T : Set Ω := {x | x ∈ F ∧ ∃ j, Y j = x}
  have halg : ∀ x ∈ T, IsAlgebraic E x := by
    rintro x ⟨-, j, rfl⟩
    have h1 : IsIntegral E (Y j ^ n) := by
      rw [← AddChar.map_nsmul_eq_pow]
      exact (isIntegral_algebraMap : IsIntegral E (algebraMap E Ω ⟨_, hY j⟩))
    exact (IsIntegral.of_pow (Nat.pos_of_ne_zero hn) h1).isAlgebraic
  let M : Submonoid Ω :=
    { carrier := T
      mul_mem' := by
        rintro _ _ ⟨ha, j, rfl⟩ ⟨hb, j', rfl⟩
        exact ⟨mul_mem ha hb, j + j', AddChar.map_add_eq_mul Y j j'⟩
      one_mem' := ⟨one_mem F, 0, AddChar.map_zero_eq_one Y⟩ }
  have hz' : z ∈ Algebra.adjoin E T := by
    rw [← adjoin_toSubalgebra_of_isAlgebraic halg]
    exact hz
  have hz'' : z ∈ Subalgebra.toSubmodule (Algebra.adjoin E T) := hz'
  rw [Algebra.adjoin_eq_span] at hz''
  obtain ⟨N, f, g, hfg⟩ := Submodule.mem_span_set'.1 hz''
  have hgT : ∀ i, ((g i : Submonoid.closure T) : Ω) ∈ F ∧ ∃ j, Y j = (g i : Ω) := fun i =>
    (Submonoid.closure_le (S := M)).2 subset_rfl (g i).2
  choose hF j hj using hgT
  refine ⟨N, fun i => (f i : Ω), j, fun i => (f i).2, fun i => by rw [hj i]; exact hF i, ?_⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, hj i]
  rfl
theorem exists_pow_eq_of_valuation_sub_one_lt_one {N Γ₀ : Type*} [Field N]
    [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation N Γ₀)
    [HenselianLocalRing w.valuationSubring] {n : ℕ} (hn : w (n : N) = 1) {a : N}
    (ha : w (a - 1) < 1) : ∃ b : N, b ^ n = a := by
  set A := w.valuationSubring
  have hEq := Valuation.isEquiv_valuation_valuationSubring w
  have hlt : A.valuation (a - 1) < 1 := by
    have h := (hEq 1 (a - 1)).not
    rw [map_one, map_one, not_le, not_le] at h
    exact h.1 ha
  have hle : w a ≤ 1 := by
    have h : a = (a - 1) + 1 := by ring
    rw [h]
    exact (w.map_add _ _).trans (max_le ha.le (map_one w).le)
  have hmem : a ∈ A := (Valuation.mem_valuationSubring_iff w a).2 hle
  have hmax : (⟨a, hmem⟩ : A) - 1 ∈ IsLocalRing.maximalIdeal A :=
    (ValuationSubring.valuation_lt_one_iff A _).2 hlt
  have hunit : IsUnit (n : A) := by
    rw [ValuationSubring.valuation_eq_one_iff]
    have h1 := (hEq (n : N) 1).1 (le_of_eq (by rw [hn, map_one]))
    have h2 := (hEq 1 (n : N)).1 (le_of_eq (by rw [hn, map_one]))
    rw [map_one] at h1 h2
    simpa using le_antisymm h1 h2
  obtain ⟨b, hb, -⟩ := exists_pow_eq_of_sub_one_mem hunit hmax
  refine ⟨b, ?_⟩
  have h := congrArg (fun x : A => (x : N)) hb
  simpa using h
variable [IsAlgClosed Ω]
theorem valuation_pow_natDegree_minpoly (W : ValuationSubring Ω) {K : Type*} [Field K]
    [Algebra K Ω] [HenselianLocalRing (W.comap (algebraMap K Ω))] {z : Ω} (hz : IsIntegral K z) :
    W.valuation z ^ (minpoly K z).natDegree =
      W.valuation (algebraMap K Ω ((minpoly K z).coeff 0)) := by
  set f := minpoly K z
  have hmon : (f.map (algebraMap K Ω)).Monic := (minpoly.monic hz).map _
  have hsp : (f.map (algebraMap K Ω)).Splits := IsAlgClosed.splits _
  have hcard : (f.map (algebraMap K Ω)).roots.card = f.natDegree := by
    rw [← hsp.natDegree_eq_card_roots, natDegree_map]
  have hroots : ∀ r ∈ (f.map (algebraMap K Ω)).roots, W.valuation r = W.valuation z := by
    intro r hr
    have hr' : aeval r f = 0 := by
      rw [mem_roots hmon.ne_zero, IsRoot, eval_map_algebraMap] at hr
      exact hr
    exact valuation_eq_of_isConjRoot_of_henselian W hz (isConjRoot_of_aeval_eq_zero hz hr')
  rw [← coeff_map, hsp.coeff_zero_eq_prod_roots_of_monic hmon, map_mul, Valuation.map_pow,
    Valuation.map_neg, Valuation.map_one, one_pow, one_mul, map_multiset_prod,
    Multiset.map_congr rfl hroots, Multiset.map_const', Multiset.prod_replicate, hcard]
omit [IsAlgClosed Ω] in
theorem isSeparable_of_natDegree_coprime {L : Type*} [Field L] [Algebra L Ω] {p : ℕ}
    [hp : Fact p.Prime] [CharP L p] {β : Ω} (hint : IsIntegral L β)
    (hn : (minpoly L β).natDegree.Coprime p) : IsSeparable L β := by
  obtain ⟨m, g, hgs, hge⟩ :=
    exists_separable_of_irreducible p (minpoly.irreducible hint) hp.out.ne_zero
  rcases m with _ | m
  · rw [pow_zero, expand_one] at hge
    rw [IsSeparable, ← hge]
    exact hgs
  · exfalso
    have hdeg := congrArg natDegree hge
    rw [natDegree_expand] at hdeg
    have hdvd : p ∣ (minpoly L β).natDegree := by
      rw [← hdeg]
      exact dvd_mul_of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero m)) _
    exact (Nat.Prime.coprime_iff_not_dvd hp.out).1 hn.symm hdvd
theorem mem_of_isImmediateIn_of_coprime_of_le {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]
    (W : ValuationSubring Ω) {K : Subfield Ω} (L : IntermediateField K Ω)
    [HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap L Ω))] {β : Ω}
    (hsep : IsSeparable L β) (hn : (minpoly L β).natDegree.Coprime p)
    (hβ : IsImmediateWithin W L (adjoin L {β} : Set Ω)) : β ∈ L := by
  have hint : IsIntegral L β := hsep.isIntegral
  have hsp : ((minpoly L β).map (algebraMap L Ω)).Splits := IsAlgClosed.splits _
  set f := minpoly L β with hf
  set n := f.natDegree with hndef
  have : CharP L p := (algebraMap L Ω).charP (algebraMap L Ω).injective p
  have hmon : f.Monic := minpoly.monic hint
  have hcard : (f.map (algebraMap L Ω)).roots.card = n := by
    rw [← hsp.natDegree_eq_card_roots, natDegree_map]
  have hsum : algebraMap L Ω f.nextCoeff = -(f.map (algebraMap L Ω)).roots.sum := by
    rw [← nextCoeff_map (algebraMap L Ω).injective]
    exact hsp.nextCoeff_eq_neg_sum_roots_of_monic (hmon.map _)
  have hnL : (n : L) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff L p]
    exact fun h => (Nat.Prime.coprime_iff_not_dvd hp.out).1 hn.symm h
  set b : L := -f.nextCoeff / n with hb
  have hkey : (n : Ω) * (β - algebraMap L Ω b) =
      ((f.map (algebraMap L Ω)).roots.map fun r => β - r).sum := by
    have hnΩ : (n : Ω) ≠ 0 := by
      rw [← map_natCast (algebraMap L Ω)]
      exact (_root_.map_ne_zero _).2 hnL
    have hroots : (f.map (algebraMap L Ω)).roots.sum = -algebraMap L Ω f.nextCoeff := by
      rw [hsum, neg_neg]
    rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, hcard, nsmul_eq_mul,
      Multiset.map_id', hroots, hb, map_div₀, map_neg, map_natCast, mul_sub]
    congr 1
    field_simp
  have hconj : ∀ r ∈ (f.map (algebraMap L Ω)).roots, ∀ a : L,
      W.valuation (r - algebraMap L Ω a) = W.valuation (β - algebraMap L Ω a) := by
    intro r hr a
    have hr' : aeval r f = 0 := by
      rw [mem_roots (hmon.map _).ne_zero, IsRoot, eval_map_algebraMap] at hr
      exact hr
    have h := valuation_aeval_eq_of_isConjRoot W.valuation hsep hsp
      (isConjRoot_of_aeval_eq_zero hint hr') (X - C a)
    simpa using h
  have hle : ∀ a : L, W.valuation (β - algebraMap L Ω b) ≤ W.valuation (β - algebraMap L Ω a) := by
    intro a
    have h1 : W.valuation ((n : Ω) * (β - algebraMap L Ω b)) =
        W.valuation (β - algebraMap L Ω b) := by
      rw [map_mul, valuation_natCast_eq_one_of_coprime W.valuation hn, one_mul]
    rw [← h1, hkey]
    refine valuation_multiset_sum_le W.valuation fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    have hsub : β - r = (β - algebraMap L Ω a) - (r - algebraMap L Ω a) := by ring
    rw [hsub]
    exact (Valuation.map_sub _ _ _).trans (by rw [hconj r hr a, max_self])
  by_contra hβL
  have hz0 : β - algebraMap L Ω b ≠ 0 := by
    intro h
    apply hβL
    rw [sub_eq_zero.1 h]
    exact b.2
  have hzmem : β - algebraMap L Ω b ∈ (adjoin L {β} : Set Ω) :=
    sub_mem (mem_adjoin_simple_self L β) (IntermediateField.algebraMap_mem _ b)
  obtain ⟨a, ha, hlt⟩ := hβ _ hzmem hz0
  have h2 := hle (b + ⟨a, ha⟩)
  rw [map_add] at h2
  have h3 : β - (algebraMap L Ω b + algebraMap L Ω ⟨a, ha⟩) = β - algebraMap L Ω b - a := by
    rw [sub_add_eq_sub_sub]
    rfl
  rw [h3] at h2
  exact not_lt_of_ge h2 hlt
omit [IsAlgClosed Ω] in
theorem isIntegral_of_mem {K : Type*} [Field K] [Algebra K Ω] (F : IntermediateField K Ω)
    [FiniteDimensional K F] {x : Ω} (hx : x ∈ F) : IsIntegral K x :=
  (Algebra.IsIntegral.isIntegral (⟨x, hx⟩ : F)).map (IsScalarTower.toAlgHom K F Ω)
end Kummer
section Bridge
variable {Ω : Type*} [Field Ω]
theorem isAlgebraicallyMaximalIn_of_isAlgebraicallyMaximalWithin (W : ValuationSubring Ω)
    (F : Subfield Ω) (h : IsAlgebraicallyMaximalWithin W F) :
    IsAlgebraicallyMaximalIn F W.valuation := by
  intro E hEalg hEimm
  rw [eq_bot_iff]
  intro α hα
  have hαF : α ∈ F := by
    refine h α (IntermediateField.isAlgebraic_iff.1
      (Algebra.IsAlgebraic.isAlgebraic (⟨α, hα⟩ : E))) ?_
    intro z hz hz0
    have hzE : z ∈ E := adjoin_simple_le_iff.2 hα hz
    obtain ⟨c, hc⟩ := hEimm.1 z hzE hz0
    have hc0 : (c : Ω) ≠ 0 := by
      intro h0
      have h1 : W.valuation z = 0 := by
        rw [hc]
        exact (Valuation.zero_iff _).2 h0
      exact hz0 ((Valuation.zero_iff _).1 h1)
    have hcv : W.valuation (c : Ω) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
    have hyE : z / c ∈ E := div_mem hzE (E.algebraMap_mem c)
    have hy1 : W.valuation (z / c) = 1 := by
      rw [map_div₀, hc]
      exact div_self hcv
    obtain ⟨d, hd⟩ := hEimm.2 (z / c) hyE hy1
    refine ⟨((c * d : F) : Ω), (c * d).2, ?_⟩
    have heq : z - ((c * d : F) : Ω) = (c : Ω) * (z / c - algebraMap F Ω d) := by
      rw [Subfield.coe_mul, mul_sub, mul_div_cancel₀ _ hc0]
      rfl
    rw [heq, map_mul, hc]
    calc W.valuation (c : Ω) * W.valuation (z / c - algebraMap F Ω d)
        < W.valuation (c : Ω) * 1 := mul_lt_mul_of_pos_left hd (zero_lt_iff.2 hcv)
      _ = W.valuation (algebraMap F Ω c) := mul_one _
  exact ⟨⟨α, hαF⟩, rfl⟩
end Bridge
section Family
variable {Ω : Type*} [Field Ω] {σ : Type*}
structure KummerFamily (W : ValuationSubring Ω) (K : Subfield Ω) (p n : ℕ)
    (Y : AddChar (σ → ℤ) Ω) : Prop where
  coprime : n.Coprime p
  pow_mem : ∀ j, Y (n • j) ∈ K
  valuation_eq : ∀ c ∈ K, c ≠ 0 → ∃ g, W.valuation c = W.valuation (Y (n • g))
  injective : ∀ h h', W.valuation (Y h) = W.valuation (Y h') → h = h'
  residue : ∀ y : Ω, W.valuation y = 1 → ∃ c ∈ K, W.valuation (y - c ^ n) < 1
  root : ∃ ζ ∈ K, IsPrimitiveRoot ζ n
namespace KummerFamily
variable {W : ValuationSubring Ω} {K : Subfield Ω} {p n : ℕ} {Y : AddChar (σ → ℤ) Ω}
theorem ne_zero [hp : Fact p.Prime] (hY : KummerFamily W K p n Y) : n ≠ 0 := by
  rintro rfl
  have h := hY.coprime
  rw [Nat.coprime_zero_left] at h
  exact hp.out.one_lt.ne' h
theorem exists_valuation_eq_of_mem (hY : KummerFamily W K p n Y) {c : Ω} (hc : c ∈ K)
    (hc0 : c ≠ 0) : ∃ h, Y h ∈ K ∧ W.valuation c = W.valuation (Y h) :=
  let ⟨g, hg⟩ := hY.valuation_eq c hc hc0
  ⟨n • g, hY.pow_mem g, hg⟩
theorem exists_lead (hY : KummerFamily W K p n Y) (E : Subfield Ω)
    (hE : ∀ e ∈ E, e ≠ 0 → ∃ h, Y h ∈ E ∧ W.valuation e = W.valuation (Y h)) {ι : Type*}
    (s : Finset ι) (c : ι → Ω) (j : ι → σ → ℤ) (hc : ∀ i ∈ s, c i ∈ E)
    (hd : ∀ i ∈ s, ∀ i' ∈ s, Y (j i - j i') ∈ E → i = i') (hne : ∃ i ∈ s, c i ≠ 0) :
    ∃ i ∈ s, c i ≠ 0 ∧
      W.valuation (∑ i ∈ s, c i * Y (j i)) = W.valuation (c i * Y (j i)) ∧
      W.valuation (∑ i ∈ s, c i * Y (j i) - c i * Y (j i)) < W.valuation (c i * Y (j i)) := by
  have hf : ∀ i ∈ s, ∀ i' ∈ s, c i * Y (j i) ≠ 0 →
      W.valuation (c i * Y (j i)) = W.valuation (c i' * Y (j i')) → i = i' := by
    intro i hi i' hi' h0 hv
    have hci : c i ≠ 0 := left_ne_zero_of_mul h0
    have hci' : c i' ≠ 0 := by
      intro h
      rw [h, zero_mul, map_zero, Valuation.zero_iff] at hv
      exact h0 hv
    exact hd i hi i' hi'
      (addChar_sub_mem_of_valuation_eq W E Y hY.injective hE (hc i hi) (hc i' hi') hci hci' hv)
  obtain ⟨i1, hi1, hc1⟩ := hne
  obtain ⟨i, hi, h0, hv, hlt⟩ := Singularity.exists_lead W s (fun i => c i * Y (j i)) hf
    ⟨i1, hi1, mul_ne_zero hc1 (addChar_ne_zero Y _)⟩
  exact ⟨i, hi, left_ne_zero_of_mul h0, hv, hlt⟩
theorem mem_of_sum_mem (hY : KummerFamily W K p n Y) (G : Subfield Ω) (S : Set Ω)
    (hKG : ∀ c ∈ K, c ∈ G) (hSG : ∀ x ∈ S, x ∈ G)
    (hG : ∀ w ∈ G, w ≠ 0 → ∀ c ∈ K, c ≠ 0 → ∀ j, W.valuation w = W.valuation (c * Y j) → Y j ∈ S)
    {ι : Type*} (s : Finset ι) (c : ι → Ω) (j : ι → σ → ℤ) (hc : ∀ i ∈ s, c i ∈ K)
    (hd : ∀ i ∈ s, ∀ i' ∈ s, Y (j i - j i') ∈ K → i = i') (hs : ∑ i ∈ s, c i * Y (j i) ∈ G) :
    ∀ i ∈ s, c i ≠ 0 → Y (j i) ∈ S := by
  classical
  revert hc hd hs
  induction s using Finset.strongInduction with
  | H s ih =>
  intro hc hd hs i hi hci
  obtain ⟨i0, hi0, hc0, hv, hlt⟩ := hY.exists_lead K (fun e he he0 => hY.exists_valuation_eq_of_mem he he0)
    s c j hc hd ⟨i, hi, hci⟩
  have hsum0 : ∑ i ∈ s, c i * Y (j i) ≠ 0 := by
    intro h0
    rw [h0, map_zero, eq_comm, Valuation.zero_iff] at hv
    exact mul_ne_zero hc0 (addChar_ne_zero Y _) hv
  have hYi0 : Y (j i0) ∈ S := hG _ hs hsum0 (c i0) (hc i0 hi0) hc0 (j i0) hv
  by_cases hii : i = i0
  · rw [hii]
    exact hYi0
  refine ih (s.erase i0) (Finset.erase_ssubset hi0)
    (fun i hi => hc i (Finset.mem_of_mem_erase hi))
    (fun i hi i' hi' => hd i (Finset.mem_of_mem_erase hi) i' (Finset.mem_of_mem_erase hi')) ?_ i
    (Finset.mem_erase.2 ⟨hii, hi⟩) hci
  rw [Finset.sum_erase_eq_sub hi0]
  exact sub_mem hs (mul_mem (hKG _ (hc i0 hi0)) (hSG _ hYi0))
variable [hp : Fact p.Prime] [CharP Ω p]
theorem mem_of_valuation_eq (hY : KummerFamily W K p n Y) (F : IntermediateField K Ω)
    [HenselianLocalRing (W.comap (algebraMap F Ω))] {z : Ω} (hz : z ∈ F) (hz0 : z ≠ 0)
    {h : σ → ℤ} (hv : W.valuation (Y h) = W.valuation z) : Y h ∈ F := by
  set v := W.valuation
  have hn0 : n ≠ 0 := hY.ne_zero
  have hKF : ∀ c ∈ K, c ∈ F := fun c hc => F.algebraMap_mem (⟨c, hc⟩ : K)
  have hvz : v z ≠ 0 := (Valuation.ne_zero_iff _).2 hz0
  have hYn0 : Y (n • h) ≠ 0 := addChar_ne_zero Y _
  set u := z ^ n / Y (n • h) with hu
  have huF : u ∈ F := div_mem (_root_.pow_mem hz n) (hKF _ (hY.pow_mem h))
  have hvu : v u = 1 := by
    rw [hu, map_div₀, map_pow, AddChar.map_nsmul_eq_pow, map_pow, hv, div_self (pow_ne_zero _ hvz)]
  obtain ⟨c, hcK, hc⟩ := hY.residue u hvu
  have hvc : v (c ^ n) = 1 := by
    rw [← hvu]
    refine Valuation.map_eq_of_sub_lt _ ?_
    rwa [Valuation.map_sub_swap, hvu]
  have hc0 : c ^ n ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hvc
    exact zero_ne_one hvc
  have hc0' : c ≠ 0 := fun h0 => hc0 (by rw [h0, zero_pow hn0])
  set a := u / c ^ n with ha
  have haF : a ∈ F := div_mem huF (hKF _ (_root_.pow_mem hcK n))
  have ha1 : v (a - 1) < 1 := by
    have h1 : a - 1 = (u - c ^ n) / c ^ n := by rw [ha, sub_div, div_self hc0]
    rw [h1, map_div₀, hvc, div_one]
    exact hc
  have : HenselianLocalRing (W.valuation.comap (algebraMap F Ω)).valuationSubring := by
    rw [valuationSubring_comap_valuation]
    infer_instance
  have hnF : (W.valuation.comap (algebraMap F Ω)) (n : F) = 1 := by
    rw [Valuation.comap_apply, map_natCast]
    exact valuation_natCast_eq_one_of_coprime v hY.coprime
  obtain ⟨b, hb⟩ := exists_pow_eq_of_valuation_sub_one_lt_one
    (W.valuation.comap (algebraMap F Ω)) hnF (a := ⟨a, haF⟩) (by
      rw [Valuation.comap_apply, map_sub, map_one]
      exact ha1)
  have hb' : (b : Ω) ^ n = a := congrArg Subtype.val hb
  have hb0 : (b : Ω) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn0] at hb'
    exact div_ne_zero (div_ne_zero (pow_ne_zero _ hz0) hYn0) hc0 hb'.symm
  set q := Y h * ((b : Ω) * c) / z with hq
  have hqn : q ^ n = 1 := by
    rw [hq, div_pow, mul_pow, mul_pow, hb', ← AddChar.map_nsmul_eq_pow, ha, hu]
    field_simp
  obtain ⟨ζ, hζK, hζ⟩ := hY.root
  have : NeZero n := ⟨hn0⟩
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hqn
  have hqF : q ∈ F := hi ▸ hKF _ (_root_.pow_mem hζK i)
  have hYh : Y h = q * z / ((b : Ω) * c) := by
    rw [hq]
    field_simp
  rw [hYh]
  exact div_mem (mul_mem hqF hz) (mul_mem b.2 (hKF c hcK))
variable [IsAlgClosed Ω] [HenselianLocalRing (W.comap (algebraMap K Ω))]
theorem exists_valuation_eq (hY : KummerFamily W K p n Y) (F : IntermediateField K Ω)
    [FiniteDimensional K F] (hdeg : finrank K F ∣ n) {z : Ω} (hz : z ∈ F) (hz0 : z ≠ 0) :
    ∃ h, Y h ∈ F ∧ W.valuation z = W.valuation (Y h) := by
  have : Algebra.IsAlgebraic K F := Algebra.IsAlgebraic.of_finite K F
  have : HenselianLocalRing (W.comap (algebraMap F Ω)) :=
    henselianLocalRing_of_isAlgebraic (E := K) (F := F) W
  let z' : F := ⟨z, hz⟩
  have hint' : IsIntegral K z' := Algebra.IsIntegral.isIntegral z'
  have hint : IsIntegral K z := isIntegral_of_mem F hz
  have hmin : minpoly K z = minpoly K z' := minpoly.algebraMap_eq (algebraMap F Ω).injective z'
  obtain ⟨m, hm⟩ := (hmin ▸ minpoly.degree_dvd hint' : (minpoly K z).natDegree ∣ finrank K F).trans
    hdeg
  have hd0 : (minpoly K z).natDegree ≠ 0 := (minpoly.natDegree_pos hint).ne'
  have hc0 : (minpoly K z).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hz0
  obtain ⟨g, hg⟩ := hY.valuation_eq _ ((minpoly K z).coeff 0).2
    ((_root_.map_ne_zero (algebraMap K Ω)).2 hc0)
  have hpow : Y (n • g) = Y (m • g) ^ (minpoly K z).natDegree := by
    rw [← AddChar.map_nsmul_eq_pow, smul_smul, hm]
  have hvz : W.valuation z = W.valuation (Y (m • g)) := by
    have h := valuation_pow_natDegree_minpoly W hint
    rw [show algebraMap K Ω ((minpoly K z).coeff 0) = ((minpoly K z).coeff 0 : Ω) from rfl, hg,
      hpow, map_pow] at h
    exact (pow_left_inj₀ zero_le zero_le hd0).1 h
  exact ⟨m • g, hY.mem_of_valuation_eq F hz hz0 hvz.symm, hvz⟩
theorem le_adjoin (hY : KummerFamily W K p n Y) (F : IntermediateField K Ω)
    [FiniteDimensional K F] (hdeg : finrank K F ∣ n) :
    F ≤ adjoin K {x | x ∈ F ∧ ∃ j, Y j = x} := by
  set T : Set Ω := {x | x ∈ F ∧ ∃ j, Y j = x}
  set F0 := adjoin K T with hF0
  have hF0F : F0 ≤ F := adjoin_le_iff.2 fun x hx => hx.1
  have : Algebra.IsAlgebraic K F0 :=
    ⟨fun x => ((isIntegral_algebraMap_iff (algebraMap F0 Ω).injective).1
      (isIntegral_of_mem F (hF0F x.2))).isAlgebraic⟩
  have : HenselianLocalRing (W.comap (algebraMap F0 Ω)) :=
    henselianLocalRing_of_isAlgebraic (E := K) (F := F0) W
  have : HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap F0 Ω)) := by
    rw [ValuationSubring.valuationSubring_valuation]
    infer_instance
  have : CharP F0 p := (algebraMap F0 Ω).charP (algebraMap F0 Ω).injective p
  have hcop : (finrank K F).Coprime p := Nat.Coprime.coprime_dvd_left hdeg hY.coprime
  have himm : IsImmediateWithin W F0 F := by
    intro z hz hz0
    obtain ⟨h, hhF, hvh⟩ := hY.exists_valuation_eq F hdeg hz hz0
    have hvY : W.valuation (Y h) ≠ 0 := (Valuation.ne_zero_iff _).2 (addChar_ne_zero Y h)
    obtain ⟨c, hcK, hc⟩ := hY.residue (z / Y h) (by rw [map_div₀, hvh, div_self hvY])
    refine ⟨c ^ n * Y h, mul_mem (F0.algebraMap_mem (⟨c ^ n, _root_.pow_mem hcK n⟩ : K))
      (subset_adjoin K T ⟨hhF, h, rfl⟩), ?_⟩
    have h1 : z - c ^ n * Y h = (z / Y h - c ^ n) * Y h := by
      field_simp [addChar_ne_zero Y h]
    rw [h1, map_mul, hvh]
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 hvY) hc
  intro β hβ
  have hβint : IsIntegral F0 β := (isIntegral_of_mem F hβ).tower_top
  have hF0L : F0 ≤ (adjoin F0 {β}).restrictScalars K := fun x hx =>
    (adjoin F0 {β}).algebraMap_mem (⟨x, hx⟩ : F0)
  have hLF : (adjoin F0 {β}).restrictScalars K ≤ F := by
    rw [restrictScalars_adjoin]
    exact adjoin_le_iff.2 (Set.union_subset hF0F (Set.singleton_subset_iff.2 hβ))
  have hext : extendScalars hF0L = adjoin F0 {β} := IntermediateField.ext fun _ => Iff.rfl
  have hdegL : (minpoly F0 β).natDegree ∣ finrank K F := by
    rw [← IntermediateField.adjoin.finrank hβint, ← hext, ← relfinrank_eq_finrank_of_le hF0L]
    exact dvd_trans (relfinrank_dvd_finrank_bot _ _) (finrank_dvd_of_le_right hLF)
  have hn' : (minpoly F0 β).natDegree.Coprime p := Nat.Coprime.coprime_dvd_left hdegL hcop
  exact mem_of_isImmediateIn_of_coprime_of_le W F0 (isSeparable_of_natDegree_coprime hβint hn') hn'
    (himm.mono subset_rfl fun x hx => hLF hx)
theorem isImmediateIn_sup (hY : KummerFamily W K p n Y) (F E : IntermediateField K Ω)
    [FiniteDimensional K F] (hdeg : finrank K F ∣ n) (hE : IsImmediateWithin W K E) :
    IsImmediateWithin W F (F ⊔ E : IntermediateField K Ω) := by
  classical
  set T : Set Ω := {x | x ∈ F ∧ ∃ j, Y j = x}
  have hKE : ∀ c ∈ K, c ∈ E := fun c hc => E.algebraMap_mem (⟨c, hc⟩ : K)
  have hsup : F ⊔ E ≤ (adjoin E T).restrictScalars K := by
    refine sup_le ((hY.le_adjoin F hdeg).trans (adjoin_le_iff.2 fun x hx => subset_adjoin E T hx))
      fun x hx => (adjoin E T).algebraMap_mem (⟨x, hx⟩ : E)
  have hvalE : ∀ e ∈ E.toSubfield, e ≠ 0 → ∃ h, Y h ∈ E.toSubfield ∧
      W.valuation e = W.valuation (Y h) := by
    intro e he he0
    obtain ⟨a, haK, ha⟩ := hE e he he0
    have hva : W.valuation a = W.valuation e := by
      refine Valuation.map_eq_of_sub_lt _ ?_
      rwa [Valuation.map_sub_swap]
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, map_zero, eq_comm, Valuation.zero_iff] at hva
      exact he0 hva
    obtain ⟨h, hhK, hh⟩ := hY.exists_valuation_eq_of_mem haK ha0
    exact ⟨h, hKE _ hhK, hva.symm.trans hh⟩
  intro z hz hz0
  obtain ⟨N, c, j, hcE, hjF, rfl⟩ :=
    exists_sum_of_mem_adjoin Y E F hY.ne_zero (fun j => hKE _ (hY.pow_mem j)) (hsup hz)
  obtain ⟨s', c', -, hc'E, hd, hsum⟩ :=
    exists_sum_eq_of_distinct E.toSubfield Y Finset.univ c j (fun i _ => hcE i)
  have hne : ∃ i ∈ s', c' i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hz0
    rw [hsum]
    exact Finset.sum_eq_zero fun i hi => by rw [hall i hi, zero_mul]
  obtain ⟨i0, hi0, hc0, hv, hlt⟩ := hY.exists_lead E.toSubfield hvalE s' c' j hc'E hd hne
  obtain ⟨a, haK, ha⟩ := hE (c' i0) (hc'E i0 hi0) hc0
  refine ⟨a * Y (j i0), mul_mem (F.algebraMap_mem (⟨a, haK⟩ : K)) (hjF i0), ?_⟩
  rw [hsum, hv]
  have h1 : ∑ i ∈ s', c' i * Y (j i) - a * Y (j i0) =
      (∑ i ∈ s', c' i * Y (j i) - c' i0 * Y (j i0)) + (c' i0 - a) * Y (j i0) := by ring
  rw [h1]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hlt ?_)
  rw [map_mul, map_mul]
  exact mul_lt_mul_of_pos_right ha (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (addChar_ne_zero Y _)))
theorem mem_of_isImmediateIn_sup (hY : KummerFamily W K p n Y)
    (hA : ∀ θ : Ω, θ ^ p - θ ∈ adjoin K (Set.range Y) →
      IsImmediateWithin W (adjoin K (Set.range Y))
        (adjoin K (Set.range Y) ⊔ K⟮θ⟯ : IntermediateField K Ω) → θ ∈ adjoin K (Set.range Y))
    (F : IntermediateField K Ω) [FiniteDimensional K F] (hdeg : finrank K F ∣ n) {θ : Ω}
    (hθ : θ ^ p - θ ∈ F) (himm : IsImmediateWithin W F (F ⊔ K⟮θ⟯ : IntermediateField K Ω)) :
    θ ∈ F := by
  classical
  set Kn := adjoin K (Set.range Y)
  set E := F ⊔ K⟮θ⟯ with hEdef
  set T : Set Ω := {x | x ∈ (⊤ : IntermediateField K Ω) ∧ ∃ j, Y j = x}
  have hKF : ∀ c ∈ K, c ∈ F := fun c hc => F.algebraMap_mem (⟨c, hc⟩ : K)
  have hFE : ∀ x ∈ F, x ∈ E := fun x hx => (le_sup_left : F ≤ E) hx
  have hKE : ∀ c ∈ K, c ∈ E := fun c hc => hFE c (hKF c hc)
  have hFKn : F ≤ Kn := (hY.le_adjoin F hdeg).trans (adjoin_le_iff.2 fun x hx =>
    subset_adjoin K _ (Set.mem_range.2 hx.2))
  have hYKn : ∀ j, Y j ∈ Kn := fun j => subset_adjoin K _ ⟨j, rfl⟩
  have hTY : Set.range Y ⊆ T := fun x hx => ⟨trivial, hx⟩
  have hvalE : ∀ e ∈ E, e ≠ 0 → ∃ f ∈ F, f ≠ 0 ∧ W.valuation e = W.valuation f ∧
      W.valuation (e - f) < W.valuation e := by
    intro e he he0
    obtain ⟨f, hfF, hf⟩ := himm e he he0
    have hvf : W.valuation f = W.valuation e := by
      refine Valuation.map_eq_of_sub_lt _ ?_
      rwa [Valuation.map_sub_swap]
    have hf0 : f ≠ 0 := by
      intro h0
      rw [h0, map_zero, eq_comm, Valuation.zero_iff] at hvf
      exact he0 hvf
    exact ⟨f, hfF, hf0, hvf.symm, hf⟩
  have hvalE' : ∀ e ∈ E.toSubfield, e ≠ 0 → ∃ h, Y h ∈ E.toSubfield ∧
      W.valuation e = W.valuation (Y h) := by
    intro e he he0
    obtain ⟨f, hfF, hf0, hvf, -⟩ := hvalE e he he0
    obtain ⟨h, hhF, hh⟩ := hY.exists_valuation_eq F hdeg hfF hf0
    exact ⟨h, hFE _ hhF, hvf.trans hh⟩
  have hKnimm : IsImmediateWithin W Kn (Kn ⊔ K⟮θ⟯ : IntermediateField K Ω) := by
    have hsup : Kn ⊔ K⟮θ⟯ ≤ (adjoin E T).restrictScalars K := by
      refine sup_le (adjoin_le_iff.2 fun x hx => subset_adjoin E T (hTY hx)) ?_
      refine adjoin_simple_le_iff.2 ?_
      exact (adjoin E T).algebraMap_mem (⟨θ, (le_sup_right : K⟮θ⟯ ≤ E)
        (mem_adjoin_simple_self K θ)⟩ : E)
    intro z hz hz0
    obtain ⟨N, c, j, hcE, -, rfl⟩ :=
      exists_sum_of_mem_adjoin Y E ⊤ hY.ne_zero (fun j => hKE _ (hY.pow_mem j)) (hsup hz)
    obtain ⟨s', c', -, hc'E, hd, hsum⟩ :=
      exists_sum_eq_of_distinct E.toSubfield Y Finset.univ c j (fun i _ => hcE i)
    have hne : ∃ i ∈ s', c' i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hz0
      rw [hsum]
      exact Finset.sum_eq_zero fun i hi => by rw [hall i hi, zero_mul]
    obtain ⟨i0, hi0, hc0, hv, hlt⟩ := hY.exists_lead E.toSubfield hvalE' s' c' j hc'E hd hne
    obtain ⟨f, hfF, -, -, hf⟩ := hvalE (c' i0) (hc'E i0 hi0) hc0
    refine ⟨f * Y (j i0), mul_mem (hFKn hfF) (hYKn _), ?_⟩
    rw [hsum, hv]
    have h1 : ∑ i ∈ s', c' i * Y (j i) - f * Y (j i0) =
        (∑ i ∈ s', c' i * Y (j i) - c' i0 * Y (j i0)) + (c' i0 - f) * Y (j i0) := by ring
    rw [h1]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hlt ?_)
    rw [map_mul, map_mul]
    exact mul_lt_mul_of_pos_right hf
      (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (addChar_ne_zero Y _)))
  have hθKn : θ ∈ Kn := hA θ (hFKn hθ) hKnimm
  have hKn : Kn ≤ (adjoin (⊥ : IntermediateField K Ω) T).restrictScalars K :=
    adjoin_le_iff.2 fun x hx => subset_adjoin _ T (hTY hx)
  obtain ⟨N, c, j, hcK, -, hθsum⟩ :=
    exists_sum_of_mem_adjoin Y ⊥ ⊤ hY.ne_zero (fun j => (⊥ : IntermediateField K Ω).algebraMap_mem
      (⟨_, hY.pow_mem j⟩ : K)) (hKn hθKn)
  have hcK' : ∀ i ∈ (Finset.univ : Finset (Fin N)), c i ∈ K := by
    intro i _
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 (hcK i)
    rw [← ha]
    exact a.2
  obtain ⟨s', c', -, hc'K, hd, hsum⟩ := exists_sum_eq_of_distinct K Y Finset.univ c j hcK'
  have hG : ∀ w ∈ E.toSubfield, w ≠ 0 → ∀ c ∈ K, c ≠ 0 → ∀ j,
      W.valuation w = W.valuation (c * Y j) → Y j ∈ (F : Set Ω) := by
    intro w hw hw0 c hc hc0 j hv
    obtain ⟨f, hfF, hf0, hvf, -⟩ := hvalE w hw hw0
    obtain ⟨h, hhF, hh⟩ := hY.exists_valuation_eq F hdeg hfF hf0
    have h1 : W.valuation (c * Y j) = W.valuation (1 * Y h) := by
      rw [← hv, hvf, hh, one_mul]
    have h2 := addChar_sub_mem_of_valuation_eq W K Y hY.injective
      (fun e he he0 => hY.exists_valuation_eq_of_mem he he0) hc (one_mem K) hc0 one_ne_zero h1
    have h3 : Y j = Y (j - h) * Y h := by rw [← AddChar.map_add_eq_mul, sub_add_cancel]
    rw [h3]
    exact mul_mem (hKF _ h2) hhF
  have hθE : θ ∈ E.toSubfield := (le_sup_right : K⟮θ⟯ ≤ E) (mem_adjoin_simple_self K θ)
  have hmem := hY.mem_of_sum_mem E.toSubfield (F : Set Ω) hKE hFE hG s' c' j hc'K hd
    (by rw [← hsum, ← hθsum]; exact hθE)
  rw [hθsum, hsum]
  refine sum_mem fun i hi => ?_
  by_cases hci : c' i = 0
  · rw [hci, zero_mul]
    exact zero_mem F
  · exact mul_mem (hKF _ (hc'K i hi)) (hmem i hi hci)
end KummerFamily
end Family
section Char
variable {Ω : Type*} [Field Ω] {σ : Type*} [Fintype σ]
noncomputable def kummerChar (y : σ → Ω) (hy : ∀ i, y i ≠ 0) : AddChar (σ → ℤ) Ω where
  toFun h := ∏ i, y i ^ h i
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    simp only [Pi.add_apply]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hy i) _ _
theorem kummerChar_apply (y : σ → Ω) (hy : ∀ i, y i ≠ 0) (h : σ → ℤ) :
    kummerChar y hy h = ∏ i, y i ^ h i :=
  rfl
theorem kummerChar_nsmul (y : σ → Ω) (hy : ∀ i, y i ≠ 0) {n : ℕ} {x : σ → Ω}
    (hyx : ∀ i, y i ^ n = x i) (g : σ → ℤ) : kummerChar y hy (n • g) = ∏ i, x i ^ g i := by
  rw [kummerChar_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, nsmul_eq_mul, zpow_mul, zpow_natCast, hyx]
theorem kummerChar_single [DecidableEq σ] (y : σ → Ω) (hy : ∀ i, y i ≠ 0) (i : σ) :
    kummerChar y hy (Pi.single i 1) = y i := by
  rw [kummerChar_apply, Finset.prod_eq_single i]
  · rw [Pi.single_eq_same, zpow_one]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zpow_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h
theorem adjoin_range_kummerChar [DecidableEq σ] {K : Type*} [Field K] [Algebra K Ω] (y : σ → Ω)
    (hy : ∀ i, y i ≠ 0) : adjoin K (Set.range (kummerChar y hy)) = adjoin K (Set.range y) := by
  refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin_le_iff.2 ?_)
  · rintro _ ⟨h, rfl⟩
    rw [kummerChar_apply]
    exact prod_mem fun i _ => zpow_mem (subset_adjoin K (Set.range y) ⟨i, rfl⟩) _
  · rintro _ ⟨i, rfl⟩
    exact subset_adjoin K _ ⟨Pi.single i 1, kummerChar_single y hy i⟩
end Char
section T1
variable {σ k Γ' : Type*} [Field k] [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ']
  [Archimedean Γ'] [Fintype σ] [DecidableEq σ]
theorem t1Var_eq_t1Monomial (ε : (σ → ℤ) ≃+ Γ') (i : σ) :
    t1Var k ε i = t1Monomial k ε (Pi.single i 1) := by
  rw [t1Monomial_eq_prod, Finset.prod_eq_single i]
  · rw [Pi.single_eq_same, zpow_one]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zpow_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h
theorem t1Var_ne_zero (ε : (σ → ℤ) ≃+ Γ') (i : σ) : (t1Var k ε i : HahnClosure Γ' k) ≠ 0 := by
  rw [t1Var_eq_t1Monomial, Ne, ZeroMemClass.coe_eq_zero]
  exact (AddChar.val_isUnit _ _).ne_zero
theorem coe_t1Monomial_eq_prod (ε : (σ → ℤ) ≃+ Γ') (g : σ → ℤ) :
    (t1Monomial k ε g : HahnClosure Γ' k) = ∏ i, (t1Var k ε i : HahnClosure Γ' k) ^ g i := by
  rw [t1Monomial_eq_prod]
  have h := map_prod (t1Base k ε).subtype (fun i => t1Var k ε i ^ g i) Finset.univ
  simp only [map_zpow₀] at h
  exact h
theorem kummerFamily_t1Base (ε : (σ → ℤ) ≃+ Γ') {p n : ℕ} [hp : Fact p.Prime] [CharP k p]
    [IsAlgClosed k] (hn : n.Coprime p) (y : σ → HahnClosure Γ' k)
    (hy : ∀ i, y i ^ n = (t1Var k ε i : HahnClosure Γ' k)) (hy0 : ∀ i, y i ≠ 0) :
    KummerFamily (hahnClosureValuationSubring Γ' k) (t1Base k ε) p n (kummerChar y hy0) := by
  set W := hahnClosureValuationSubring Γ' k
  have hYn : ∀ g, kummerChar y hy0 (n • g) = (t1Monomial k ε g : HahnClosure Γ' k) := fun g => by
    rw [kummerChar_nsmul y hy0 hy, coe_t1Monomial_eq_prod]
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_left] at hn
    exact hp.out.one_lt.ne' hn
  have hnk : (n : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact fun h => (Nat.Prime.coprime_iff_not_dvd hp.out).1 hn.symm h
  refine ⟨hn, fun j => ?_, fun c hc hc0 => ?_, fun h h' hv => ?_, fun z hz => ?_, ?_⟩
  · rw [hYn]
    exact (t1Monomial k ε j).2
  · have hc0' : (⟨c, hc⟩ : t1Base k ε) ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
    obtain ⟨γ, hγ⟩ := exists_t1Valuation_eq ε (t1Char k ε) (le_iff_t1Char ε) hc0'
    rw [t1Valuation_t1Char, t1Valuation_t1Char] at hγ
    exact ⟨γ, by rw [hYn]; exact hγ⟩
  · have h1 : W.valuation (kummerChar y hy0 (n • h)) = W.valuation (kummerChar y hy0 (n • h')) := by
      rw [AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow, map_pow, map_pow, hv]
    rw [hYn, hYn, ← t1Valuation_t1Char, ← t1Valuation_t1Char] at h1
    exact t1Valuation_t1Monomial_injective ε _ _ h1
  · obtain ⟨e, he⟩ := residueSurjective_hahnClosure (Γ' := Γ') (k := k) z hz.le
    obtain ⟨e', he'⟩ := IsAlgClosed.exists_pow_nat_eq e (Nat.pos_of_ne_zero hn0)
    refine ⟨(t1Coeff k ε e' : HahnClosure Γ' k), (t1Coeff k ε e').2, ?_⟩
    rw [← SubmonoidClass.coe_pow, ← map_pow, he', coe_t1Coeff]
    exact he
  · have : NeZero (n : k) := ⟨hnk⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k n
    refine ⟨((t1Base k ε).subtype.comp (t1Coeff k ε)) ζ, (t1Coeff k ε ζ).2, ?_⟩
    exact hζ.map_of_injective (RingHom.injective _)
variable (k) in
def T1KummerArtinSchreierClosed (ε : (σ → ℤ) ≃+ Γ') (p : ℕ) : Prop :=
  ∀ n : ℕ, n.Coprime p → ∀ y : σ → HahnClosure Γ' k,
    (∀ i, y i ^ n = (t1Var k ε i : HahnClosure Γ' k)) → ∀ θ : HahnClosure Γ' k,
    θ ^ p - θ ∈ adjoin (t1Base k ε) (Set.range y) →
    IsImmediateWithin (hahnClosureValuationSubring Γ' k) (adjoin (t1Base k ε) (Set.range y))
      (adjoin (t1Base k ε) (Set.range y) ⊔ (t1Base k ε)⟮θ⟯ :
        IntermediateField (t1Base k ε) (HahnClosure Γ' k)) →
    θ ∈ adjoin (t1Base k ε) (Set.range y)
theorem exists_pow_eq_t1Var (ε : (σ → ℤ) ≃+ Γ') {n : ℕ} (hn : 0 < n) :
    ∃ y : σ → HahnClosure Γ' k, (∀ i, y i ^ n = (t1Var k ε i : HahnClosure Γ' k)) ∧
      ∀ i, y i ≠ 0 := by
  choose y hy using fun i => IsAlgClosed.exists_pow_nat_eq (t1Var k ε i : HahnClosure Γ' k) hn
  refine ⟨y, hy, fun i h => t1Var_ne_zero (k := k) ε i ?_⟩
  rw [← hy i, h, zero_pow hn.ne']
theorem tameCompositumImmediate_t1Base (ε : (σ → ℤ) ≃+ Γ') {p : ℕ} [Fact p.Prime] [CharP k p]
    [IsAlgClosed k] :
    TameCompositumImmediate (hahnClosureValuationSubring Γ' k) (t1Base k ε) p := by
  intro F E _ hcop _ hE
  have := charP_hahnClosure (k := k) ε p
  have := henselianLocalRing_t1Base (k := k) ε
  rw [ValuationSubring.valuationSubring_valuation] at this
  obtain ⟨y, hy, hy0⟩ := exists_pow_eq_t1Var (k := k) ε (n := finrank (t1Base k ε) F) finrank_pos
  exact (kummerFamily_t1Base ε hcop y hy hy0).isImmediateIn_sup F E dvd_rfl hE
theorem tameArtinSchreierClosed_t1Base (ε : (σ → ℤ) ≃+ Γ') {p : ℕ} [Fact p.Prime] [CharP k p]
    [IsAlgClosed k] (hA : T1KummerArtinSchreierClosed k ε p) :
    TameArtinSchreierClosed (hahnClosureValuationSubring Γ' k) (t1Base k ε) p := by
  intro F _ hcop θ hθ himm
  have := charP_hahnClosure (k := k) ε p
  have := henselianLocalRing_t1Base (k := k) ε
  rw [ValuationSubring.valuationSubring_valuation] at this
  obtain ⟨y, hy, hy0⟩ := exists_pow_eq_t1Var (k := k) ε (n := finrank (t1Base k ε) F) finrank_pos
  have hY := kummerFamily_t1Base ε hcop y hy hy0
  refine hY.mem_of_isImmediateIn_sup ?_ F dvd_rfl hθ himm
  rw [adjoin_range_kummerChar]
  exact hA _ hcop y hy
theorem isAlgebraicallyMaximalIn_t1Base_of_kummer (ε : (σ → ℤ) ≃+ Γ') {p : ℕ} [Fact p.Prime]
    [CharP k p] [IsAlgClosed k] (hA : T1KummerArtinSchreierClosed k ε p) :
    IsAlgebraicallyMaximalWithin (hahnClosureValuationSubring Γ' k) (t1Base k ε) :=
  isAlgebraicallyMaximalIn_t1Base ε (tameCompositumImmediate_t1Base ε)
    (tameArtinSchreierClosed_t1Base ε hA)
end T1
end Singularity
end

-- Singularity.Valuation.T1KummerArtinSchreier
section
open IntermediateField Polynomial
namespace Singularity
section Scale
variable {Γ' k : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [Field k]
variable (Γ') in
def nsmulHom (n : ℕ) : Γ' →+ Γ' where
  toFun g := n • g
  map_zero' := nsmul_zero n
  map_add' a b := nsmul_add a b n
theorem nsmulHom_le_iff {n : ℕ} (hn : n ≠ 0) (g g' : Γ') :
    nsmulHom Γ' n g ≤ nsmulHom Γ' n g' ↔ g ≤ g' :=
  (nsmul_right_strictMono hn).le_iff_le
theorem nsmulHom_injective {n : ℕ} (hn : n ≠ 0) : Function.Injective (nsmulHom Γ' n) :=
  (nsmul_right_strictMono hn).injective
theorem le_max_of_nsmul_le {n : ℕ} (hn : n ≠ 0) {δ C : Γ'} (h : n • δ ≤ C) : δ ≤ max C 0 := by
  rcases le_total δ 0 with h0 | h0
  · exact h0.trans (le_max_right C 0)
  · exact (le_self_nsmul h0 hn).trans (h.trans (le_max_left C 0))
variable (Γ' k) in
noncomputable def hahnScale (n : ℕ) [NeZero n] : HahnSeries Γ' k →+* HahnSeries Γ' k :=
  HahnSeries.embDomainRingHom (nsmulHom Γ' n) (nsmulHom_injective (NeZero.ne n))
    (nsmulHom_le_iff (NeZero.ne n))
variable {n : ℕ} [NeZero n]
theorem hahnScale_apply (f : HahnSeries Γ' k) :
    hahnScale Γ' k n f = HahnSeries.embDomain
      ⟨⟨nsmulHom Γ' n, nsmulHom_injective (NeZero.ne n)⟩, nsmulHom_le_iff (NeZero.ne n) _ _⟩ f :=
  rfl
theorem hahnScale_single (g : Γ') (r : k) :
    hahnScale Γ' k n (HahnSeries.single g r) = HahnSeries.single (n • g) r := by
  rw [hahnScale_apply, HahnSeries.embDomain_single]
  rfl
theorem hahnScale_C (r : k) : hahnScale Γ' k n (HahnSeries.C r) = HahnSeries.C r :=
  HahnSeries.embDomainRingHom_C
theorem orderTop_hahnScale (f : HahnSeries Γ' k) :
    (hahnScale Γ' k n f).orderTop = WithTop.map (fun g => n • g) f.orderTop := by
  rw [hahnScale_apply, HahnSeries.orderTop_embDomain]
  rfl
theorem support_hahnScale_subset (f : HahnSeries Γ' k) :
    (hahnScale Γ' k n f).support ⊆ (fun g => n • g) '' f.support := by
  rw [hahnScale_apply]
  exact HahnSeries.support_embDomain_subset
theorem hahnLocallyFinite_hahnScale {f : HahnSeries Γ' k} (hf : HahnLocallyFinite f) :
    HahnLocallyFinite (hahnScale Γ' k n f) := by
  intro C
  refine ((hf (max C 0)).image fun g => n • g).subset ?_
  rintro _ ⟨hg, hgC⟩
  obtain ⟨δ, hδ, rfl⟩ := support_hahnScale_subset f hg
  exact ⟨δ, ⟨hδ, le_max_of_nsmul_le (NeZero.ne n) hgC⟩, rfl⟩
variable [Archimedean Γ']
variable (Γ' k n) in
noncomputable def lfScale : locallyFiniteSubfield Γ' k →+* locallyFiniteSubfield Γ' k :=
  ((hahnScale Γ' k n).comp (locallyFiniteSubfield Γ' k).subtype).codRestrict _ fun a =>
    hahnLocallyFinite_hahnScale a.2
theorem coe_lfScale (a : locallyFiniteSubfield Γ' k) :
    (lfScale Γ' k n a : HahnSeries Γ' k) = hahnScale Γ' k n a :=
  rfl
end Scale
section Values
variable {Γ' k : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [Archimedean Γ']
  [Field k]
theorem hahnClosure_valuation_eq_of_orderTop_eq {a b : locallyFiniteSubfield Γ' k} (hb : b ≠ 0)
    (h : (a : HahnSeries Γ' k).orderTop = (b : HahnSeries Γ' k).orderTop) :
    (hahnClosureValuationSubring Γ' k).valuation
        (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) a) =
      (hahnClosureValuationSubring Γ' k).valuation
        (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) b) := by
  have hb' : (b : HahnSeries Γ' k) ≠ 0 := fun h0 => hb (Subtype.ext h0)
  have hc : ((a / b : locallyFiniteSubfield Γ' k) : HahnSeries Γ' k).orderTop = 0 := by
    have hcb : ((a / b : locallyFiniteSubfield Γ' k) : HahnSeries Γ' k) * b = a := by
      rw [← Subfield.coe_mul, div_mul_cancel₀ a hb]
    have h2 := congrArg HahnSeries.orderTop hcb
    rw [HahnSeries.orderTop_mul, h, ← HahnSeries.order_eq_orderTop_of_ne_zero hb'] at h2
    have h3 : ((a / b : locallyFiniteSubfield Γ' k) : HahnSeries Γ' k).orderTop +
        ((b : HahnSeries Γ' k).order : WithTop Γ') = 0 + ((b : HahnSeries Γ' k).order : WithTop Γ') := by
      rw [zero_add]
      exact h2
    exact (WithTop.add_right_inj WithTop.coe_ne_top).1 h3
  have h1 : (hahnClosureValuationSubring Γ' k).valuation
      (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) (a / b)) = 1 :=
    le_antisymm ((hahnClosure_valuation_le_one_iff _).2 hc.ge)
      (not_lt.1 fun hlt => ((hahnClosure_valuation_lt_one_iff _).1 hlt).ne' hc)
  rw [← div_mul_cancel₀ a hb, map_mul, map_mul, h1, one_mul]
variable {n : ℕ} [NeZero n]
theorem hahnClosure_valuation_lfScale (a : locallyFiniteSubfield Γ' k) :
    (hahnClosureValuationSubring Γ' k).valuation
        (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) (lfScale Γ' k n a)) =
      (hahnClosureValuationSubring Γ' k).valuation
        (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) a) ^ n := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [map_zero, zero_pow (NeZero.ne n)]
  have ha' : (a : HahnSeries Γ' k) ≠ 0 := fun h0 => ha (Subtype.ext h0)
  have hf := (HahnSeries.order_eq_orderTop_of_ne_zero ha').symm
  rw [← map_pow, ← map_pow]
  refine hahnClosure_valuation_eq_of_orderTop_eq (pow_ne_zero n ha) ?_
  rw [coe_lfScale, orderTop_hahnScale, SubmonoidClass.coe_pow, hahn_orderTop_pow hf n, hf,
    WithTop.map_coe]
theorem comap_lfScale :
    (hahnClosureValuationSubring Γ' k).comap
        ((algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)).comp (lfScale Γ' k n)) =
      locallyFiniteValuationSubring Γ' k := by
  ext a
  rw [ValuationSubring.mem_comap, RingHom.comp_apply, mem_hahnClosureValuationSubring_iff,
    mem_locallyFiniteValuationSubring, coe_lfScale, orderTop_hahnScale]
  generalize (a : HahnSeries Γ' k).orderTop = x
  induction x using WithTop.recTopCoe with
  | top => exact Iff.rfl
  | coe g =>
    rw [WithTop.map_coe, ← WithTop.coe_zero, WithTop.coe_le_coe, WithTop.coe_le_coe]
    exact nsmul_nonneg_iff (NeZero.ne n)
end Values
section ScaleMap
variable {Γ' k : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [Archimedean Γ']
  [Field k]
variable (Γ' k) in
def ScaledHahnClosure (_n : ℕ) : Type _ :=
  HahnClosure Γ' k
noncomputable instance ScaledHahnClosure.instField (n : ℕ) : Field (ScaledHahnClosure Γ' k n) :=
  inferInstanceAs (Field (HahnClosure Γ' k))
instance ScaledHahnClosure.instIsAlgClosed (n : ℕ) : IsAlgClosed (ScaledHahnClosure Γ' k n) :=
  inferInstanceAs (IsAlgClosed (HahnClosure Γ' k))
noncomputable instance ScaledHahnClosure.instAlgebra (n : ℕ) [NeZero n] :
    Algebra (locallyFiniteSubfield Γ' k) (ScaledHahnClosure Γ' k n) :=
  RingHom.toAlgebra (S := ScaledHahnClosure Γ' k n)
    ((algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)).comp (lfScale Γ' k n))
variable (Γ' k) in
noncomputable def scaledValuationSubring (n : ℕ) : ValuationSubring (ScaledHahnClosure Γ' k n) :=
  hahnClosureValuationSubring Γ' k
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
variable (Γ' k) in
noncomputable def hahnClosureScaleAlgHom (n : ℕ) [NeZero n] :
    HahnClosure Γ' k →ₐ[locallyFiniteSubfield Γ' k] ScaledHahnClosure Γ' k n :=
  IsAlgClosed.lift
variable (Γ' k) in
noncomputable def hahnClosureScale (n : ℕ) [NeZero n] : HahnClosure Γ' k →+* HahnClosure Γ' k :=
  (hahnClosureScaleAlgHom Γ' k n).toRingHom
variable {n : ℕ} [NeZero n]
theorem hahnClosureScale_algebraMap (a : locallyFiniteSubfield Γ' k) :
    hahnClosureScale Γ' k n (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) a) =
      algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) (lfScale Γ' k n a) :=
  (hahnClosureScaleAlgHom Γ' k n).commutes a
theorem hahnClosureScale_lfConst (c : k) :
    hahnClosureScale Γ' k n
        (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) (lfConst Γ' k c)) =
      algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) (lfConst Γ' k c) := by
  rw [hahnClosureScale_algebraMap]
  exact congrArg (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k))
    (Subtype.ext (hahnScale_C c))
instance henselianLocalRing_comap_scaledHahnClosure :
    HenselianLocalRing ((scaledValuationSubring Γ' k n).comap
      (algebraMap (locallyFiniteSubfield Γ' k) (ScaledHahnClosure Γ' k n))) := by
  change HenselianLocalRing ((hahnClosureValuationSubring Γ' k).comap
    ((algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)).comp (lfScale Γ' k n)))
  rw [comap_lfScale]
  infer_instance
theorem hahnClosure_valuation_hahnClosureScale (z : HahnClosure Γ' k) :
    (hahnClosureValuationSubring Γ' k).valuation (hahnClosureScale Γ' k n z) =
      (hahnClosureValuationSubring Γ' k).valuation z ^ n := by
  have hz : IsIntegral (locallyFiniteSubfield Γ' k) z := Algebra.IsIntegral.isIntegral z
  have h1 := valuation_pow_natDegree_minpoly (hahnClosureValuationSubring Γ' k) hz
  have h2 := valuation_pow_natDegree_minpoly (scaledValuationSubring Γ' k n)
    (hz.map (hahnClosureScaleAlgHom Γ' k n))
  rw [minpoly.algHom_eq (hahnClosureScaleAlgHom Γ' k n)
    (hahnClosureScaleAlgHom Γ' k n).toRingHom.injective] at h2
  change (hahnClosureValuationSubring Γ' k).valuation (hahnClosureScale Γ' k n z) ^
      (minpoly (locallyFiniteSubfield Γ' k) z).natDegree =
    (hahnClosureValuationSubring Γ' k).valuation
      (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)
        (lfScale Γ' k n ((minpoly (locallyFiniteSubfield Γ' k) z).coeff 0))) at h2
  rw [hahnClosure_valuation_lfScale, ← h1, ← pow_mul, mul_comm, pow_mul] at h2
  exact (pow_left_inj₀ zero_le zero_le (minpoly.natDegree_pos hz).ne').1 h2
theorem comap_hahnClosureScale :
    (hahnClosureValuationSubring Γ' k).comap (hahnClosureScale Γ' k n) =
      hahnClosureValuationSubring Γ' k := by
  ext z
  rw [ValuationSubring.mem_comap, ← ValuationSubring.valuation_le_one_iff,
    ← ValuationSubring.valuation_le_one_iff, hahnClosure_valuation_hahnClosureScale,
    pow_le_one_iff (NeZero.ne n)]
end ScaleMap
section Subfield
variable {Ω : Type*} [Field Ω]
theorem isIntegral_of_algebraMap_mem {F : Type*} [Field F] [Algebra F Ω] (S : Subfield Ω)
    (hS : ∀ a, algebraMap F Ω a ∈ S) {u : Ω} (hu : IsIntegral F u) : IsIntegral S u := by
  let g : F →+* S := (algebraMap F Ω).codRestrict S hS
  refine ⟨(minpoly F u).map g, (minpoly.monic hu).map g, ?_⟩
  have hg : (algebraMap S Ω).comp g = algebraMap F Ω := RingHom.ext fun _ => rfl
  rw [eval₂_map, hg, ← aeval_def, minpoly.aeval]
theorem mem_of_isIntegral_of_isAlgClosed (R : Subfield Ω) [IsAlgClosed R] {z : Ω}
    (hz : IsIntegral R z) : z ∈ R := by
  obtain ⟨r, hr⟩ := minpoly.mem_range_of_degree_eq_one R z
    (IsAlgClosed.degree_eq_one_of_irreducible R (minpoly.irreducible hz))
  rw [← hr]
  exact r.2
theorem henselianLocalRing_comap_left_of_comap_eq (W : ValuationSubring Ω) {ψ : Ω →+* Ω}
    (hψ : W.comap ψ = W) {A B : Type*} [Field A] [Field B] (ι : A →+* Ω) (ι' : B →+* Ω)
    (e : A ≃+* B) (h : ∀ a, ι' (e a) = ψ (ι a)) [HenselianLocalRing (W.comap ι')] :
    HenselianLocalRing (W.comap ι) := by
  have : HenselianLocalRing (W.comap (ψ.comp ι)) :=
    henselianLocalRing_of_ringEquiv (comapRingEquiv W (ψ.comp ι) ι' e h).symm
  rw [← ValuationSubring.comap_comap, hψ] at this
  exact this
theorem henselianLocalRing_comap_right_of_comap_eq (W : ValuationSubring Ω) {ψ : Ω →+* Ω}
    (hψ : W.comap ψ = W) {A B : Type*} [Field A] [Field B] (ι : A →+* Ω) (ι' : B →+* Ω)
    (e : A ≃+* B) (h : ∀ a, ι' (e a) = ψ (ι a)) [HenselianLocalRing (W.comap ι)] :
    HenselianLocalRing (W.comap ι') := by
  have : HenselianLocalRing (W.comap (ψ.comp ι)) := by
    rw [← ValuationSubring.comap_comap, hψ]
    infer_instance
  exact henselianLocalRing_of_ringEquiv (comapRingEquiv W (ψ.comp ι) ι' e h)
theorem mem_of_forall_C_X {σ k : Type*} [Field k] (S : Subfield Ω)
    (h : FractionRing (MvPolynomial σ k) →+* Ω)
    (hC : ∀ c, h (algebraMap (MvPolynomial σ k) _ (MvPolynomial.C c)) ∈ S)
    (hX : ∀ i, h (algebraMap (MvPolynomial σ k) _ (MvPolynomial.X i)) ∈ S)
    (b : FractionRing (MvPolynomial σ k)) : h b ∈ S := by
  have hpoly : ∀ q : MvPolynomial σ k,
      h (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) q) ∈ S := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => exact hC c
    | add q q' hq hq' =>
      rw [map_add, map_add]
      exact add_mem hq hq'
    | mul_X q i hq =>
      rw [map_mul, map_mul]
      exact mul_mem hq (hX i)
  obtain ⟨f, g, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ k) b
  rw [map_div₀]
  exact div_mem (hpoly f) (hpoly g)
end Subfield
section T1
variable {σ k Γ' : Type*} [Field k] [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ']
  [Archimedean Γ'] [DecidableEq σ]
theorem t1Base_le_of_henselian (ε : (σ → ℤ) ≃+ Γ') (S : Subfield (HahnClosure Γ' k))
    (hC : ∀ c : k,
      algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) (lfConst Γ' k c) ∈ S)
    (hX : ∀ i, (t1Var k ε i : HahnClosure Γ' k) ∈ S)
    [HenselianLocalRing ((hahnClosureValuationSubring Γ' k).comap S.subtype)] :
    t1Base k ε ≤ S := by
  let _ := hahnAlgebra (rationalHahnLF k ε)
  have hB : ∀ b, algebraMap (FractionRing (MvPolynomial σ k)) (HahnClosure Γ' k) b ∈ S :=
    mem_of_forall_C_X S _ (fun c => by
      show ((t1Coeff k ε c : t1Base k ε) : HahnClosure Γ' k) ∈ S
      rw [coe_t1Coeff]
      exact hC c) hX
  let E : IntermediateField (FractionRing (MvPolynomial σ k)) (HahnClosure Γ' k) :=
    S.toIntermediateField hB
  let e : S ≃+* E :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have : HenselianLocalRing
      ((hahnClosureValuationSubring Γ' k).comap (algebraMap E (HahnClosure Γ' k))) :=
    henselianLocalRing_of_ringEquiv
      (comapRingEquiv _ S.subtype (algebraMap E (HahnClosure Γ' k)) e fun _ => rfl)
  have hle := henselizationOver_le (F := FractionRing (MvPolynomial σ k))
    (hahnClosureValuationSubring Γ' k) E
  exact fun y hy => hle hy
variable {n : ℕ} [NeZero n]
theorem hahnClosureScale_t1Var (ε : (σ → ℤ) ≃+ Γ') (i : σ) :
    hahnClosureScale Γ' k n (t1Var k ε i : HahnClosure Γ' k) =
      (t1Var k ε i : HahnClosure Γ' k) ^ n := by
  change hahnClosureScale Γ' k n (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)
      (rationalHahnLF k ε (algebraMap (MvPolynomial σ k) _ (MvPolynomial.X i)))) =
    (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)
      (rationalHahnLF k ε (algebraMap (MvPolynomial σ k) _ (MvPolynomial.X i)))) ^ n
  rw [hahnClosureScale_algebraMap, ← map_pow]
  congr 1
  apply Subtype.ext
  rw [coe_lfScale, SubmonoidClass.coe_pow]
  change hahnScale Γ' k n (rationalHahn (monomialExponent ε) (weight_monomialExponent_injective ε)
      (algebraMap (MvPolynomial σ k) _ (MvPolynomial.X i))) =
    rationalHahn (monomialExponent ε) (weight_monomialExponent_injective ε)
      (algebraMap (MvPolynomial σ k) _ (MvPolynomial.X i)) ^ n
  rw [rationalHahn_X, hahnScale_single, HahnSeries.single_pow, one_pow]
theorem t1Base_le_fieldRange_hahnClosureScale (ε : (σ → ℤ) ≃+ Γ') :
    t1Base k ε ≤ (hahnClosureScale Γ' k n).fieldRange := by
  have : IsAlgClosed (hahnClosureScale Γ' k n).fieldRange :=
    IsAlgClosed.of_ringEquiv (HahnClosure Γ' k) _
      (hahnClosureScale Γ' k n).rangeRestrictFieldEquiv
  have hC : ∀ c : k, algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) (lfConst Γ' k c) ∈
      (hahnClosureScale Γ' k n).fieldRange := fun c =>
    RingHom.mem_fieldRange.2 ⟨_, hahnClosureScale_lfConst c⟩
  have hX : ∀ i, (t1Var k ε i : HahnClosure Γ' k) ∈ (hahnClosureScale Γ' k n).fieldRange := by
    intro i
    refine mem_of_isIntegral_of_isAlgClosed _ ⟨X ^ n - C ⟨hahnClosureScale Γ' k n (t1Var k ε i),
      RingHom.mem_fieldRange.2 ⟨_, rfl⟩⟩, monic_X_pow_sub_C _ (NeZero.ne n), ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C]
    exact sub_eq_zero.2 (hahnClosureScale_t1Var ε i).symm
  intro z hz
  let _ := hahnAlgebra (rationalHahnLF k ε)
  have hB : ∀ b, algebraMap (FractionRing (MvPolynomial σ k)) (HahnClosure Γ' k) b ∈
      (hahnClosureScale Γ' k n).fieldRange :=
    mem_of_forall_C_X _ _ (fun c => by
      show ((t1Coeff k ε c : t1Base k ε) : HahnClosure Γ' k) ∈ _
      rw [coe_t1Coeff]
      exact hC c) hX
  have hsep := henselizationOver_le_separableClosure (F := FractionRing (MvPolynomial σ k))
    (hahnClosureValuationSubring Γ' k) hz
  exact mem_of_isIntegral_of_isAlgClosed _
    (isIntegral_of_algebraMap_mem _ hB (mem_separableClosure_iff.1 hsep).isIntegral)
theorem hahnClosureScale_mem_t1Base (ε : (σ → ℤ) ≃+ Γ') {z : HahnClosure Γ' k}
    (hz : z ∈ t1Base k ε) : hahnClosureScale Γ' k n z ∈ t1Base k ε := by
  have hle := t1Base_le_fieldRange_hahnClosureScale (k := k) (n := n) ε
  let S := (t1Base k ε).comap (hahnClosureScale Γ' k n)
  let e : S ≃+* t1Base k ε :=
    RingEquiv.ofBijective (((hahnClosureScale Γ' k n).comp S.subtype).codRestrict _ fun s => s.2)
      ⟨fun a b hab => Subtype.ext ((hahnClosureScale Γ' k n).injective
          (congrArg Subtype.val hab : hahnClosureScale Γ' k n a = hahnClosureScale Γ' k n b)),
        fun y => by
          obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 (hle y.2)
          refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
          show hahnClosureScale Γ' k n x ∈ t1Base k ε
          rw [hx]
          exact y.2⟩
  have := henselianLocalRing_hahnHenselization (rationalHahnLF k ε)
  have : HenselianLocalRing ((hahnClosureValuationSubring Γ' k).comap S.subtype) :=
    henselianLocalRing_comap_left_of_comap_eq _ (comap_hahnClosureScale (n := n)) S.subtype
      (t1Base k ε).subtype e fun _ => rfl
  refine t1Base_le_of_henselian ε S (fun c => ?_) (fun i => ?_) hz
  · show hahnClosureScale Γ' k n _ ∈ t1Base k ε
    rw [hahnClosureScale_lfConst, ← coe_t1Coeff ε c]
    exact (t1Coeff k ε c).2
  · show hahnClosureScale Γ' k n _ ∈ t1Base k ε
    rw [hahnClosureScale_t1Var]
    exact pow_mem (t1Var k ε i).2 n
omit [NeZero n] in
theorem t1KummerArtinSchreierClosed [Fintype σ] (ε : (σ → ℤ) ≃+ Γ') {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    [IsAlgClosed k] : T1KummerArtinSchreierClosed k ε p := by
  intro n hn y hy θ hθ himm
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_left] at hn
    exact hp.out.one_lt.ne' hn
  have hnk : (n : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact fun h => (Nat.Prime.coprime_iff_not_dvd hp.out).1 hn.symm h
  have : NeZero n := ⟨hn0⟩
  have : NeZero (n : k) := ⟨hnk⟩
  set Kn := adjoin (t1Base k ε) (Set.range y) with hKndef
  obtain ⟨ζk, hζk⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k n
  have hζ : IsPrimitiveRoot ((t1Coeff k ε ζk : t1Base k ε) : HahnClosure Γ' k) n :=
    hζk.map_of_injective (f := (t1Base k ε).subtype.comp (t1Coeff k ε)) (RingHom.injective _)
  set ζ : HahnClosure Γ' k := ((t1Coeff k ε ζk : t1Base k ε) : HahnClosure Γ' k) with hζdef
  have hζK : ζ ∈ t1Base k ε := (t1Coeff k ε ζk).2
  have hψζ : hahnClosureScale Γ' k n ζ = ζ := by
    rw [hζdef, coe_t1Coeff, hahnClosureScale_lfConst]
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn0
  have hm : ∀ i, ∃ m : ℕ, hahnClosureScale Γ' k n (y i) = ζ ^ m * (t1Var k ε i : HahnClosure Γ' k) :=
    fun i => by
      have hx0 := t1Var_ne_zero (k := k) ε i
      have h1 : (hahnClosureScale Γ' k n (y i) / (t1Var k ε i : HahnClosure Γ' k)) ^ n = 1 := by
        rw [div_pow, ← map_pow, hy i, hahnClosureScale_t1Var, div_self (pow_ne_zero _ hx0)]
      obtain ⟨m, -, hm⟩ := hζ.eq_pow_of_pow_eq_one h1
      exact ⟨m, by rw [hm, div_mul_cancel₀ _ hx0]⟩
  choose m hm using hm
  have hKn : ∀ w ∈ Kn, hahnClosureScale Γ' k n w ∈ t1Base k ε := by
    have hle : Kn ≤ ((t1Base k ε).comap (hahnClosureScale Γ' k n)).toIntermediateField
        fun a => hahnClosureScale_mem_t1Base ε a.2 := by
      rw [hKndef, adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show hahnClosureScale Γ' k n (y i) ∈ t1Base k ε
      rw [hm i]
      exact mul_mem (pow_mem hζK _) (t1Var k ε i).2
    exact fun w hw => hle hw
  have hKle : t1Base k ε ≤
      ((hahnClosureScale Γ' k n).comp (algebraMap Kn (HahnClosure Γ' k))).fieldRange := by
    have : Algebra.IsAlgebraic (t1Base k ε) Kn := by
      rw [hKndef]
      refine isAlgebraic_adjoin ?_
      rintro _ ⟨i, rfl⟩
      refine ⟨X ^ n - C (t1Var k ε i), monic_X_pow_sub_C _ hn0, ?_⟩
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, hy i]
      exact sub_self _
    have hK := henselianLocalRing_t1Base (k := k) ε
    rw [ValuationSubring.valuationSubring_valuation] at hK
    have : HenselianLocalRing
        ((hahnClosureValuationSubring Γ' k).comap (algebraMap Kn (HahnClosure Γ' k))) :=
      henselianLocalRing_of_isAlgebraic (E := t1Base k ε) (hahnClosureValuationSubring Γ' k)
    have : HenselianLocalRing ((hahnClosureValuationSubring Γ' k).comap
        ((hahnClosureScale Γ' k n).comp (algebraMap Kn (HahnClosure Γ' k))).fieldRange.subtype) :=
      henselianLocalRing_comap_right_of_comap_eq _ (comap_hahnClosureScale (n := n))
        (algebraMap Kn (HahnClosure Γ' k)) _
        ((hahnClosureScale Γ' k n).comp (algebraMap Kn (HahnClosure Γ' k))).rangeRestrictFieldEquiv
        fun _ => rfl
    refine t1Base_le_of_henselian ε _ (fun c => ?_) (fun i => ?_)
    · refine RingHom.mem_fieldRange.2 ⟨⟨_, Kn.algebraMap_mem (t1Coeff k ε c)⟩, ?_⟩
      show hahnClosureScale Γ' k n ((t1Coeff k ε c : t1Base k ε) : HahnClosure Γ' k) = _
      rw [coe_t1Coeff, hahnClosureScale_lfConst]
    · have hyi : y i ∈ Kn := by
        rw [hKndef]
        exact subset_adjoin _ _ ⟨i, rfl⟩
      have hζn : ζ ∈ Kn := Kn.algebraMap_mem ⟨ζ, hζK⟩
      refine RingHom.mem_fieldRange.2 ⟨⟨y i / ζ ^ m i, div_mem hyi (pow_mem hζn _)⟩, ?_⟩
      show hahnClosureScale Γ' k n (y i / ζ ^ m i) = _
      rw [map_div₀, map_pow, hψζ, hm i, mul_div_cancel_left₀ _ (pow_ne_zero _ hζ0)]
  have hθ' : hahnClosureScale Γ' k n θ ^ p - hahnClosureScale Γ' k n θ ∈ t1Base k ε := by
    rw [← map_pow, ← map_sub]
    exact hKn _ hθ
  have hE' : IsImmediateWithin (hahnClosureValuationSubring Γ' k) (t1Base k ε)
      ((t1Base k ε)⟮hahnClosureScale Γ' k n θ⟯ : Set (HahnClosure Γ' k)) := by
    let M : IntermediateField (t1Base k ε) (HahnClosure Γ' k) := Kn ⊔ (t1Base k ε)⟮θ⟯
    let T : IntermediateField (t1Base k ε) (HahnClosure Γ' k) :=
      (M.toSubfield.map (hahnClosureScale Γ' k n)).toIntermediateField fun a => by
        obtain ⟨w, hw⟩ := RingHom.mem_fieldRange.1 (hKle a.2)
        exact Subfield.mem_map.2 ⟨w.1, (le_sup_left : Kn ≤ M) w.2, hw⟩
    have hsub : (t1Base k ε)⟮hahnClosureScale Γ' k n θ⟯ ≤ T :=
      adjoin_simple_le_iff.2 (Subfield.mem_map.2
        ⟨θ, (le_sup_right : (t1Base k ε)⟮θ⟯ ≤ M) (mem_adjoin_simple_self _ θ), rfl⟩)
    intro z hz hz0
    have hz' : z ∈ M.toSubfield.map (hahnClosureScale Γ' k n) := hsub hz
    obtain ⟨w, hwM, rfl⟩ := Subfield.mem_map.1 hz'
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hz0 (map_zero _)
    obtain ⟨a, haKn, ha⟩ := himm w hwM hw0
    refine ⟨hahnClosureScale Γ' k n a, hKn a haKn, ?_⟩
    rw [← map_sub, hahnClosure_valuation_hahnClosureScale, hahnClosure_valuation_hahnClosureScale]
    exact pow_lt_pow_left₀ ha zero_le hn0
  obtain ⟨w, hw⟩ := RingHom.mem_fieldRange.1 (hKle (artinSchreier_mem_t1Base ε hθ' hE'))
  have hw' : hahnClosureScale Γ' k n (w : HahnClosure Γ' k) = hahnClosureScale Γ' k n θ := hw
  rw [← (hahnClosureScale Γ' k n).injective hw']
  exact w.2
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem isAlgebraicallyMaximalWithin_t1Base [Fintype σ] (ε : (σ → ℤ) ≃+ Γ') (p : ℕ) [Fact p.Prime]
    [CharP k p] [IsAlgClosed k] :
    IsAlgebraicallyMaximalWithin (hahnClosureValuationSubring Γ' k) (t1Base k ε) :=
  isAlgebraicallyMaximalIn_t1Base_of_kummer ε (t1KummerArtinSchreierClosed ε)
end T1
end Singularity
end

-- Singularity.Valuation.T1MonomialAlgMax
section
open Polynomial IntermediateField
open scoped Pointwise
namespace Singularity
section Values
variable {Ω : Type*} [Field Ω]
theorem valuation_lt_iff_div_notMem (W : ValuationSubring Ω) (a b : Ω) :
    W.valuation a < W.valuation b ↔ b ≠ 0 ∧ (a = 0 ∨ b / a ∉ W) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [Valuation.pos_iff]
  have hle : W.valuation b ≤ W.valuation a ↔ b / a ∈ W := by
    rw [← W.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 ha)]
  rw [← not_le, hle]
  constructor
  · intro h
    refine ⟨?_, Or.inr h⟩
    rintro rfl
    exact h (by simp)
  · rintro ⟨-, h⟩
    exact h.resolve_left ha
theorem valuation_lt_iff_of_mem_iff {Ω₁ Ω₂ A : Type*} [Field Ω₁] [Field Ω₂] [Field A]
    (W₁ : ValuationSubring Ω₁) (W₂ : ValuationSubring Ω₂) (f₁ : A →+* Ω₁) (f₂ : A →+* Ω₂)
    (h : ∀ a, f₂ a ∈ W₂ ↔ f₁ a ∈ W₁) (a b : A) :
    W₂.valuation (f₂ a) < W₂.valuation (f₂ b) ↔ W₁.valuation (f₁ a) < W₁.valuation (f₁ b) := by
  rw [valuation_lt_iff_div_notMem, valuation_lt_iff_div_notMem, ← map_div₀, ← map_div₀, h,
    map_ne_zero_iff f₂ f₂.injective, map_ne_zero_iff f₁ f₁.injective,
    map_eq_zero_iff f₂ f₂.injective, map_eq_zero_iff f₁ f₁.injective]
def comapRingEquivOfMemIff {A B Ω₁ Ω₂ : Type*} [Field A] [Field B] [Field Ω₁] [Field Ω₂]
    (W₁ : ValuationSubring Ω₁) (W₂ : ValuationSubring Ω₂) (j₁ : A →+* Ω₁) (j₂ : B →+* Ω₂)
    (e : A ≃+* B) (h : ∀ a, j₂ (e a) ∈ W₂ ↔ j₁ a ∈ W₁) : W₁.comap j₁ ≃+* W₂.comap j₂ where
  toFun a := ⟨e a.1, (h a.1).2 a.2⟩
  invFun b := ⟨e.symm b.1, (h _).1 (by rw [e.apply_symm_apply]; exact b.2)⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.1)
  right_inv b := Subtype.ext (e.apply_symm_apply b.1)
  map_mul' a b := Subtype.ext (map_mul e a.1 b.1)
  map_add' a b := Subtype.ext (map_add e a.1 b.1)
end Values
section Henselian
variable {K Ω₁ Ω₂ : Type*} [Field K] [Field Ω₁] [Field Ω₂] [Algebra K Ω₁] [Algebra K Ω₂]
  [IsAlgClosed Ω₁] [IsAlgClosed Ω₂] (W₁ : ValuationSubring Ω₁) (W₂ : ValuationSubring Ω₂)
theorem apply_mem_iff_of_henselian [HenselianLocalRing (W₁.comap (algebraMap K Ω₁))]
    [HenselianLocalRing (W₂.comap (algebraMap K Ω₂))]
    (hK : ∀ a : K, algebraMap K Ω₂ a ∈ W₂ ↔ algebraMap K Ω₁ a ∈ W₁)
    {L : IntermediateField K Ω₁} (ψ : L →ₐ[K] Ω₂) (y : L) (hy : IsIntegral K y) :
    ψ y ∈ W₂ ↔ (y : Ω₁) ∈ W₁ := by
  have h1 : IsIntegral K (y : Ω₁) := hy.map L.val
  have h2 : IsIntegral K (ψ y) := hy.map ψ
  have hm2 : minpoly K (ψ y) = minpoly K y := minpoly.algHom_eq ψ ψ.injective y
  have hm1 : minpoly K (y : Ω₁) = minpoly K y := minpoly.algHom_eq L.val L.val.injective y
  have e1 := valuation_pow_natDegree_minpoly W₁ h1
  have e2 := valuation_pow_natDegree_minpoly W₂ h2
  rw [hm1] at e1
  rw [hm2] at e2
  have hn : (minpoly K y).natDegree ≠ 0 := (minpoly.natDegree_pos hy).ne'
  rw [← W₁.valuation_le_one_iff, ← W₂.valuation_le_one_iff, ← pow_le_one_iff hn,
    ← pow_le_one_iff (x := W₁.valuation (y : Ω₁)) hn, e1, e2, W₁.valuation_le_one_iff,
    W₂.valuation_le_one_iff, hK]
end Henselian
section Transport
variable {Ω₁ Ω₂ : Type*} [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
  (W₁ : ValuationSubring Ω₁) (W₂ : ValuationSubring Ω₂)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem isAlgebraicallyMaximalWithin_of_ringEquiv (F₁ : Subfield Ω₁) (F₂ : Subfield Ω₂)
    [HenselianLocalRing (W₁.comap (algebraMap F₁ Ω₁))]
    [HenselianLocalRing (W₂.comap (algebraMap F₂ Ω₂))]
    (φ : F₁ ≃+* F₂) (hφ : ∀ a : F₁, (φ a : Ω₂) ∈ W₂ ↔ (a : Ω₁) ∈ W₁)
    (h : IsAlgebraicallyMaximalWithin W₂ F₂) : IsAlgebraicallyMaximalWithin W₁ F₁ := by
  intro α hα himm
  let _ : Algebra F₁ Ω₂ := ((algebraMap F₂ Ω₂).comp (φ : F₁ →+* F₂)).toAlgebra
  have hφ' : ∀ a : F₁, algebraMap F₁ Ω₂ a = (φ a : Ω₂) := fun _ => rfl
  have : HenselianLocalRing (W₂.comap (algebraMap F₁ Ω₂)) :=
    henselianLocalRing_of_ringEquiv (comapRingEquiv W₂ (algebraMap F₂ Ω₂) (algebraMap F₁ Ω₂)
      φ.symm fun b => by rw [hφ', RingEquiv.apply_symm_apply]; rfl)
  have hint : IsIntegral F₁ α := hα.isIntegral
  have : Algebra.IsAlgebraic F₁ F₁⟮α⟯ := isAlgebraic_adjoin_simple hint
  let ψ : F₁⟮α⟯ →ₐ[F₁] Ω₂ := IsAlgClosed.lift
  have hmem : ∀ y : F₁⟮α⟯, ψ y ∈ W₂ ↔ (y : Ω₁) ∈ W₁ := fun y =>
    apply_mem_iff_of_henselian W₁ W₂ (fun a => hφ a) ψ y (Algebra.IsIntegral.isIntegral y)
  have hlt : ∀ y z : F₁⟮α⟯, W₂.valuation (ψ y) < W₂.valuation (ψ z) ↔
      W₁.valuation (y : Ω₁) < W₁.valuation (z : Ω₁) := fun y z =>
    valuation_lt_iff_of_mem_iff W₁ W₂ (F₁⟮α⟯.val : F₁⟮α⟯ →+* Ω₁) (ψ : F₁⟮α⟯ →+* Ω₂) hmem y z
  set β := ψ (AdjoinSimple.gen F₁ α) with hβ
  have hβalg : IsAlgebraic F₂ β := by
    refine ⟨(minpoly F₁ α).map (φ : F₁ →+* F₂),
      (Polynomial.map_ne_zero_iff φ.injective).2 (minpoly.ne_zero hint), ?_⟩
    rw [aeval_def, eval₂_map]
    change eval₂ (algebraMap F₁ Ω₂) β (minpoly F₁ α) = 0
    rw [← aeval_def, hβ, aeval_algHom_apply, ← minpoly_gen, minpoly.aeval, map_zero]
  let E : IntermediateField F₂ Ω₂ := ψ.fieldRange.toSubfield.toIntermediateField fun b =>
    AlgHom.mem_fieldRange.2 ⟨algebraMap F₁ F₁⟮α⟯ (φ.symm b), by
      rw [AlgHom.commutes, hφ', RingEquiv.apply_symm_apply]; rfl⟩
  have hβE : F₂⟮β⟯ ≤ E := adjoin_simple_le_iff.2 (AlgHom.mem_fieldRange.2 ⟨_, rfl⟩)
  have himm2 : IsImmediateWithin W₂ F₂ (F₂⟮β⟯ : Set Ω₂) := by
    intro z hz hz0
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 (hβE hz)
    have hy0 : (y : Ω₁) ≠ 0 := by
      intro hy
      apply hz0
      rw [show y = 0 from Subtype.ext hy, map_zero]
    obtain ⟨a, ha, hlt1⟩ := himm (y : Ω₁) y.2 hy0
    refine ⟨φ ⟨a, ha⟩, (φ ⟨a, ha⟩).2, ?_⟩
    have := (hlt (y - algebraMap F₁ F₁⟮α⟯ ⟨a, ha⟩) y).2 hlt1
    rwa [map_sub, AlgHom.commutes, hφ'] at this
  obtain hβF := h β hβalg himm2
  set c := φ.symm ⟨β, hβF⟩
  have hc : algebraMap F₁ F₁⟮α⟯ c = AdjoinSimple.gen F₁ α := by
    apply ψ.injective
    change ψ (algebraMap F₁ F₁⟮α⟯ c) = ψ (AdjoinSimple.gen F₁ α)
    rw [AlgHom.commutes, hφ', RingEquiv.apply_symm_apply]
  have : ((algebraMap F₁ F₁⟮α⟯ c : F₁⟮α⟯) : Ω₁) = α := by rw [hc]; rfl
  rw [← this]
  exact c.2
end Transport
section Conjugate
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
theorem exists_smul_eq_of_comap_eq (U₁ U₂ : ValuationSubring L)
    (h : U₂.comap (algebraMap K L) = U₁.comap (algebraMap K L)) :
    ∃ σ : L ≃ₐ[K] L, σ • U₁ = U₂ := by
  classical
  by_contra hne
  push Not at hne
  set A := U₁.comap (algebraMap K L) with hA
  let : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have ha : ∀ σ : L ≃ₐ[K] L, ∃ a : L, IsIntegral A a ∧ (σ • U₁).valuation (a - 1) < 1 ∧
      U₂.valuation a < 1 := fun σ =>
    exists_isIntegral_sub_one_of_ne (comap_pointwise_smul σ U₁) h (hne σ)
  choose a hai ha1 ha2 using ha
  set b : L := 1 - ∏ σ, (1 - a σ) with hb
  have hint : ∀ τ : L ≃ₐ[K] L, IsIntegral A (τ b) := by
    intro τ
    have hbi : IsIntegral A b :=
      isIntegral_one.sub (IsIntegral.prod _ fun σ _ => isIntegral_one.sub (hai σ))
    exact hbi.map ((τ : L →ₐ[K] L).restrictScalars A)
  have hint' : ∀ τ σ : L ≃ₐ[K] L, IsIntegral A (1 - τ (a σ)) := fun τ σ =>
    isIntegral_one.sub ((hai σ).map ((τ : L →ₐ[K] L).restrictScalars A))
  have hb2 : U₂.valuation b < 1 := by
    have := valuation_prod_sub_one_lt_one U₂ Finset.univ (fun σ => 1 - a σ) fun σ _ => by
      rw [sub_sub_cancel_left, Valuation.map_neg]
      exact ha2 σ
    rwa [← Valuation.map_neg, neg_sub] at this
  have hb1 : ∀ τ : L ≃ₐ[K] L, U₁.valuation (τ b - 1) < 1 := by
    intro τ
    have e : τ b - 1 = -∏ σ, (1 - τ (a σ)) := by
      rw [hb, map_sub, map_one, map_prod]
      simp only [map_sub, map_one]
      ring
    rw [e, Valuation.map_neg, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ⁻¹),
      map_mul]
    have h1 : U₁.valuation (1 - τ (a τ⁻¹)) < 1 := by
      have := (valuation_inv_smul_lt_one_iff τ U₁ (a τ⁻¹ - 1)).1 (ha1 τ⁻¹)
      rwa [map_sub, map_one, ← Valuation.map_neg, neg_sub] at this
    have h2 : U₁.valuation (∏ σ ∈ Finset.univ.erase τ⁻¹, (1 - τ (a σ))) ≤ 1 := by
      rw [U₁.valuation_le_one_iff]
      exact prod_mem fun σ _ => mem_of_isIntegral (A := A) rfl (hint' τ σ)
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h2) h1
  have hN := Algebra.norm_eq_prod_automorphisms K b
  set N := Algebra.norm K b
  have hN1 : U₁.valuation (algebraMap K L N - 1) < 1 := by
    rw [hN]
    exact valuation_prod_sub_one_lt_one U₁ Finset.univ _ fun τ _ => hb1 τ
  have hNv : U₁.valuation (algebraMap K L N) = 1 := by
    have e : algebraMap K L N = 1 + (algebraMap K L N - 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have hN2 : U₂.valuation (algebraMap K L N) < 1 := by
    rw [hN, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : L ≃ₐ[K] L)), map_mul]
    have h2 : U₂.valuation (∏ τ ∈ (Finset.univ : Finset (L ≃ₐ[K] L)).erase 1, τ b) ≤ 1 := by
      rw [U₂.valuation_le_one_iff]
      exact prod_mem fun τ _ => mem_of_isIntegral (A := A) h (hint τ)
    refine lt_of_le_of_lt (mul_le_of_le_one_right' h2) ?_
    simpa using hb2
  rw [← valuation_comap_lt_one_iff, h, valuation_comap_lt_one_iff, hNv] at hN2
  exact lt_irrefl _ hN2
end Conjugate
section Extension
variable {K Ω₁ Ω₂ : Type*} [Field K] [Field Ω₁] [Field Ω₂] [Algebra K Ω₁] [Algebra K Ω₂]
  [IsAlgClosed Ω₁] [IsAlgClosed Ω₂] (W₁ : ValuationSubring Ω₁) (W₂ : ValuationSubring Ω₂)
def IsValuedLift (φ : Lifts K Ω₁ Ω₂) : Prop :=
  ∀ y : φ.carrier, φ.emb y ∈ W₂ ↔ (y : Ω₁) ∈ W₁
omit [IsAlgClosed Ω₁] [IsAlgClosed Ω₂] in
theorem isValuedLift_bot (hK : ∀ a : K, algebraMap K Ω₂ a ∈ W₂ ↔ algebraMap K Ω₁ a ∈ W₁) :
    IsValuedLift W₁ W₂ (⊥ : Lifts K Ω₁ Ω₂) := by
  intro y
  obtain ⟨a, rfl⟩ := (botEquiv K Ω₁).symm.surjective y
  change algebraMap K Ω₂ (botEquiv K Ω₁ ((botEquiv K Ω₁).symm a)) ∈ W₂ ↔ _
  rw [AlgEquiv.apply_symm_apply, hK, botEquiv_symm]
  rfl
omit [IsAlgClosed Ω₁] [IsAlgClosed Ω₂] in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem isValuedLift_union (c : Set (Lifts K Ω₁ Ω₂)) (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    (hv : ∀ φ ∈ c, IsValuedLift W₁ W₂ φ) : IsValuedLift W₁ W₂ (Lifts.union c hc) := by
  intro y
  have : Nonempty c := hne.to_subtype
  have hdir : Directed (· ≤ ·) (fun i : c => i.1.carrier) :=
    hc.directedOn.directed_val.mono_comp _ fun _ _ h => h.1
  have hy : (y : Ω₁) ∈ ((⨆ i : c, i.1.carrier : IntermediateField K Ω₁) : Set Ω₁) := by
    rw [← Lifts.carrier_union c hc]
    exact y.2
  rw [coe_iSup_of_directed hdir, Set.mem_iUnion] at hy
  obtain ⟨i, hi⟩ := hy
  have hle := Lifts.le_union c hc i.2
  have e := hle.2 ⟨y, hi⟩
  have hy' : inclusion hle.1 ⟨y, hi⟩ = y := rfl
  rw [hy'] at e
  rw [e]
  exact hv i.1 i.2 ⟨y, hi⟩
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem exists_isValuedLift_gt (φ : Lifts K Ω₁ Ω₂) (hφ : IsValuedLift W₁ W₂ φ) {α : Ω₁}
    (hα : IsSeparable K α) (hαφ : α ∉ φ.carrier) :
    ∃ φ' : Lifts K Ω₁ Ω₂, φ < φ' ∧ IsValuedLift W₁ W₂ φ' := by
  classical
  set E := φ.carrier with hE
  let _ : Algebra E Ω₂ := φ.emb.toAlgebra
  have hαE : IsSeparable E α := hα.tower_top E
  set f := minpoly E α with hf
  set L : IntermediateField E Ω₁ := adjoin E (f.rootSet Ω₁) with hL
  have hsp : (f.map (algebraMap E Ω₁)).Splits := IsAlgClosed.splits _
  have : f.IsSplittingField E L := adjoin_rootSet_isSplittingField hsp
  have : FiniteDimensional E L := IsSplittingField.finiteDimensional L f
  have : IsGalois E L := IsGalois.of_separable_splitting_field (p := f) hαE
  have hαL : α ∈ L := subset_adjoin E _
    ((mem_rootSet_of_ne (minpoly.ne_zero hαE.isIntegral)).2 (minpoly.aeval E α))
  let ψ₀ : L →ₐ[E] Ω₂ := IsAlgClosed.lift
  set U₁ := W₁.comap (algebraMap L Ω₁) with hU₁
  set U₂ := W₂.comap (ψ₀ : L →+* Ω₂) with hU₂
  have hU : U₂.comap (algebraMap E L) = U₁.comap (algebraMap E L) := by
    ext e
    simp only [hU₁, hU₂, ValuationSubring.mem_comap]
    change ψ₀ (algebraMap E L e) ∈ W₂ ↔ _
    rw [AlgHom.commutes]
    exact hφ e
  obtain ⟨σ, hσ⟩ := exists_smul_eq_of_comap_eq U₁ U₂ hU
  let ψ : L →ₐ[E] Ω₂ := ψ₀.comp σ.toAlgHom
  have hψ : ∀ y : L, ψ y ∈ W₂ ↔ (y : Ω₁) ∈ W₁ := by
    intro y
    have : σ y ∈ U₂ ↔ y ∈ U₁ := by
      rw [← hσ, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def,
        AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    exact this
  let φ' : Lifts K Ω₁ Ω₂ := ⟨L.restrictScalars K, ψ.restrictScalars K⟩
  refine ⟨φ', Lifts.lt_iff.mpr ⟨?_, AlgHom.coe_ringHom_injective ψ.comp_algebraMap⟩, fun y => hψ y⟩
  rw [SetLike.lt_iff_le_and_exists]
  exact ⟨fun z hz => L.algebraMap_mem ⟨z, hz⟩, α, hαL, hαφ⟩
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem exists_valued_separableClosure
    (hK : ∀ a : K, algebraMap K Ω₂ a ∈ W₂ ↔ algebraMap K Ω₁ a ∈ W₁) :
    ∃ ψ : separableClosure K Ω₁ →ₐ[K] Ω₂, ∀ y, ψ y ∈ W₂ ↔ (y : Ω₁) ∈ W₁ := by
  obtain ⟨φ, -, hφ⟩ := zorn_le_nonempty₀ {φ : Lifts K Ω₁ Ω₂ | IsValuedLift W₁ W₂ φ}
    (fun c hcs hc y hy => ⟨Lifts.union c hc, isValuedLift_union W₁ W₂ c hc ⟨y, hy⟩ hcs,
      fun z hz => Lifts.le_union c hc hz⟩) ⊥ (isValuedLift_bot W₁ W₂ hK)
  have hle : separableClosure K Ω₁ ≤ φ.carrier := by
    intro α hα
    by_contra hαφ
    obtain ⟨φ', hlt, hv⟩ := exists_isValuedLift_gt W₁ W₂ φ hφ.prop
      (mem_separableClosure_iff.1 hα) hαφ
    exact hφ.not_gt hv hlt
  exact ⟨φ.emb.comp (inclusion hle), fun y => hφ.prop (inclusion hle y)⟩
end Extension
section Henselization
variable {K Ω₁ Ω₂ : Type*} [Field K] [Field Ω₁] [Field Ω₂] [Algebra K Ω₁] [Algebra K Ω₂]
  [IsAlgClosed Ω₁] [IsAlgClosed Ω₂] (W₁ : ValuationSubring Ω₁) (W₂ : ValuationSubring Ω₂)
theorem exists_ringEquiv_henselizationOver
    (hK : ∀ a : K, algebraMap K Ω₂ a ∈ W₂ ↔ algebraMap K Ω₁ a ∈ W₁) :
    ∃ φ : henselizationOver (F := K) W₁ ≃+* henselizationOver (F := K) W₂,
      ∀ y, (φ y : Ω₂) ∈ W₂ ↔ (y : Ω₁) ∈ W₁ := by
  obtain ⟨ψ, hψ⟩ := exists_valued_separableClosure W₁ W₂ hK
  set H₁ := henselizationOver (F := K) W₁ with hH₁
  set H₂ := henselizationOver (F := K) W₂ with hH₂
  have : HenselianLocalRing (W₁.comap (algebraMap H₁ Ω₁)) :=
    henselianLocalRing_henselizationOver (F := K) W₁
  have : HenselianLocalRing (W₂.comap (algebraMap H₂ Ω₂)) :=
    henselianLocalRing_henselizationOver (F := K) W₂
  have hHS : H₁ ≤ separableClosure K Ω₁ := henselizationOver_le_separableClosure W₁
  let χ : H₁ →ₐ[K] Ω₂ := ψ.comp (inclusion hHS)
  have hχ : ∀ y : H₁, χ y ∈ W₂ ↔ (y : Ω₁) ∈ W₁ := fun y => hψ _
  let I : IntermediateField K Ω₂ := χ.fieldRange
  let e : H₁ ≃+* I := RingEquiv.ofBijective
    ((χ : H₁ →+* Ω₂).codRestrict I fun y => AlgHom.mem_fieldRange.2 ⟨y, rfl⟩)
    ⟨fun a b hab => χ.injective (congrArg Subtype.val hab), fun z => by
      obtain ⟨y, hy⟩ := AlgHom.mem_fieldRange.1 z.2
      exact ⟨y, Subtype.ext hy⟩⟩
  have : HenselianLocalRing (W₂.comap (algebraMap I Ω₂)) :=
    henselianLocalRing_of_ringEquiv
      (comapRingEquivOfMemIff W₁ W₂ (algebraMap H₁ Ω₁) (algebraMap I Ω₂) e fun y => hχ y)
  have h21 : H₂ ≤ I := henselizationOver_le W₂ I
  let C : IntermediateField K H₁ := H₂.comap χ
  let J : IntermediateField K Ω₁ := C.map H₁.val
  let g : C →+* H₂ := (χ.toRingHom.comp (C.val : C →+* H₁)).codRestrict H₂ fun y => y.2
  have hg : Function.Bijective g := by
    refine ⟨fun a b hab => Subtype.ext (χ.injective (congrArg Subtype.val hab)), fun z => ?_⟩
    obtain ⟨y, hy⟩ := AlgHom.mem_fieldRange.1 (h21 z.2)
    have hyC : y ∈ C := by
      change χ y ∈ H₂
      rw [hy]
      exact z.2
    exact ⟨⟨y, hyC⟩, Subtype.ext hy⟩
  let e' : J ≃+* H₂ := (equivMap C H₁.val).symm.toRingEquiv.trans (RingEquiv.ofBijective g hg)
  have he' : ∀ a : J, (e' a : Ω₂) ∈ W₂ ↔ (a : Ω₁) ∈ W₁ := by
    intro a
    obtain ⟨y, rfl⟩ := (equivMap C H₁.val).surjective a
    change χ ((equivMap C H₁.val).symm (equivMap C H₁.val y) : H₁) ∈ W₂ ↔ _
    rw [AlgEquiv.symm_apply_apply, coe_equivMap_apply]
    exact hχ y
  have : HenselianLocalRing (W₁.comap (algebraMap J Ω₁)) :=
    henselianLocalRing_of_ringEquiv
      (comapRingEquivOfMemIff W₁ W₂ (algebraMap J Ω₁) (algebraMap H₂ Ω₂) e' he').symm
  have hHJ : H₁ ≤ J := henselizationOver_le W₁ J
  have h12 : I ≤ H₂ := by
    intro z hz
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    obtain ⟨y', hy', hyy⟩ := (IntermediateField.mem_map C).1 (hHJ y.2)
    have : y' = y := Subtype.ext hyy
    rw [← this]
    exact hy'
  have hIH : I = H₂ := le_antisymm h12 h21
  exact ⟨e.trans (equivOfEq hIH).toRingEquiv, fun y => hχ y⟩
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem isAlgebraicallyMaximalWithin_henselizationOver
    (hK : ∀ a : K, algebraMap K Ω₂ a ∈ W₂ ↔ algebraMap K Ω₁ a ∈ W₁)
    (h : IsAlgebraicallyMaximalWithin W₂ (henselizationOver (F := K) W₂).toSubfield) :
    IsAlgebraicallyMaximalWithin W₁ (henselizationOver (F := K) W₁).toSubfield := by
  obtain ⟨φ, hφ⟩ := exists_ringEquiv_henselizationOver W₁ W₂ hK
  have : HenselianLocalRing
      (W₁.comap (algebraMap (henselizationOver (F := K) W₁).toSubfield Ω₁)) :=
    henselianLocalRing_henselizationOver (F := K) W₁
  have : HenselianLocalRing
      (W₂.comap (algebraMap (henselizationOver (F := K) W₂).toSubfield Ω₂)) :=
    henselianLocalRing_henselizationOver (F := K) W₂
  exact isAlgebraicallyMaximalWithin_of_ringEquiv W₁ W₂ _ _ φ hφ h
end Henselization
section SameRange
variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (W : ValuationSubring Ω)
theorem henselizationOver_toSubfield_le {F F' : Type*} [Field F] [Field F'] [Algebra F Ω]
    [Algebra F' Ω] (h : (algebraMap F Ω).fieldRange ≤ (algebraMap F' Ω).fieldRange) :
    (henselizationOver (F := F) W).toSubfield ≤ (henselizationOver (F := F') W).toSubfield := by
  set H' := henselizationOver (F := F') W with hH'
  have hF : ∀ a : F, algebraMap F Ω a ∈ H'.toSubfield := fun a => by
    obtain ⟨b, hb⟩ := RingHom.mem_fieldRange.1 (h (RingHom.mem_fieldRange.2 ⟨a, rfl⟩))
    rw [← hb]
    exact H'.algebraMap_mem b
  let E : IntermediateField F Ω := H'.toSubfield.toIntermediateField hF
  let e : H' ≃+* E :=
    { toFun := fun y => ⟨y, y.2⟩
      invFun := fun y => ⟨y, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have : HenselianLocalRing (W.comap (algebraMap H' Ω)) :=
    henselianLocalRing_henselizationOver (F := F') W
  have : HenselianLocalRing (W.comap (algebraMap E Ω)) :=
    henselianLocalRing_of_ringEquiv
      (comapRingEquivOfMemIff W W (algebraMap H' Ω) (algebraMap E Ω) e fun _ => Iff.rfl)
  exact fun z hz => henselizationOver_le W E hz
theorem henselizationOver_toSubfield_eq {F F' : Type*} [Field F] [Field F'] [Algebra F Ω]
    [Algebra F' Ω] (h : (algebraMap F Ω).fieldRange = (algebraMap F' Ω).fieldRange) :
    (henselizationOver (F := F) W).toSubfield = (henselizationOver (F := F') W).toSubfield :=
  le_antisymm (henselizationOver_toSubfield_le W h.le) (henselizationOver_toSubfield_le W h.ge)
end SameRange
section Monomials
theorem addChar_apply_ne_zero {G F : Type*} [AddGroup G] [Field F] (m : AddChar G F) (γ : G) :
    m γ ≠ 0 := by
  intro h
  have := AddChar.map_add_eq_mul m γ (-γ)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at this
  exact one_ne_zero this
theorem valuation_div_eq_of_addChar {G F Ω : Type*} [AddGroup G] [Field F] [Field Ω]
    (W : ValuationSubring Ω) (f : F →+* Ω) (m : AddChar G F) {a b : F} {γ δ : G}
    (ha : W.valuation (f a) = W.valuation (f (m γ)))
    (hb : W.valuation (f b) = W.valuation (f (m δ))) :
    W.valuation (f (a / b)) = W.valuation (f (m (γ - δ))) := by
  rw [map_div₀, map_div₀, ha, hb, ← map_div₀, ← map_div₀, sub_eq_add_neg,
    AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, div_eq_mul_inv]
theorem mem_iff_of_addChar {A F G Ω₁ Ω₂ : Type*} [CommRing A] [IsDomain A] [Field F] [Algebra A F]
    [IsFractionRing A F] [AddGroup G] [Field Ω₁] [Field Ω₂] (W₁ : ValuationSubring Ω₁)
    (W₂ : ValuationSubring Ω₂) (f₁ : F →+* Ω₁) (f₂ : F →+* Ω₂) (m : AddChar G F)
    (hm : ∀ γ, f₂ (m γ) ∈ W₂ ↔ f₁ (m γ) ∈ W₁)
    (h : ∀ P : A, P ≠ 0 → ∃ γ, W₁.valuation (f₁ (algebraMap A F P)) = W₁.valuation (f₁ (m γ)) ∧
      W₂.valuation (f₂ (algebraMap A F P)) = W₂.valuation (f₂ (m γ))) (a : F) :
    f₂ a ∈ W₂ ↔ f₁ a ∈ W₁ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [map_zero, W₁.zero_mem, W₂.zero_mem]
  obtain ⟨P, Q, hQ, rfl⟩ := IsFractionRing.div_surjective (A := A) a
  have hP : P ≠ 0 := by
    rintro rfl
    simp at ha
  obtain ⟨γ, h₁, h₂⟩ := h P hP
  obtain ⟨δ, h₁', h₂'⟩ := h Q (nonZeroDivisors.ne_zero hQ)
  rw [← W₁.valuation_le_one_iff, ← W₂.valuation_le_one_iff,
    valuation_div_eq_of_addChar W₁ f₁ m h₁ h₁', valuation_div_eq_of_addChar W₂ f₂ m h₂ h₂',
    W₁.valuation_le_one_iff, W₂.valuation_le_one_iff]
  exact hm (γ - δ)
end Monomials
section Dominant
variable {k L : Type*} [Field k] [Field L] [Algebra k L] (U : ValuationSubring L) {n : ℕ}
  {y : Fin n → L}
theorem exists_valuation_aeval_eq_dominant (hy : ∀ i, y i ≠ 0)
    (hk : ∀ c : k, c ≠ 0 → U.valuation (algebraMap k L c) = 1)
    (hind : ∀ a : Fin n → ℤ, U.valuation (laurentMonomial y a) = 1 → a = 0)
    {f : MvPolynomial (Fin n) k} (hf : f ≠ 0) :
    ∃ d ∈ f.support, (∀ d' ∈ f.support,
        U.valuation (laurentMonomial y fun i => (d' i : ℤ)) ≤
          U.valuation (laurentMonomial y fun i => (d i : ℤ))) ∧
      U.valuation (MvPolynomial.aeval y f) = U.valuation (laurentMonomial y fun i => (d i : ℤ)) := by
  classical
  have hinj : ∀ d d' : Fin n →₀ ℕ, U.valuation (laurentMonomial y fun i => (d i : ℤ)) =
      U.valuation (laurentMonomial y fun i => (d' i : ℤ)) → d = d' := by
    intro d d' h
    have h0 : U.valuation (laurentMonomial y fun i => (d' i : ℤ)) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (laurentMonomial_ne_zero hy _)
    have h1 : U.valuation (laurentMonomial y ((fun i => (d i : ℤ)) - fun i => (d' i : ℤ))) = 1 := by
      rw [laurentMonomial_sub hy, map_div₀]
      exact (div_eq_one_iff_eq h0).2 h
    have h2 := hind _ h1
    ext i
    have h3 := congrFun h2 i
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h3
    exact_mod_cast h3
  have hne : f.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hf)
  obtain ⟨d, hd, hmax⟩ := f.support.exists_max_image
    (fun d => U.valuation (laurentMonomial y fun i => (d i : ℤ))) hne
  refine ⟨d, hd, hmax, ?_⟩
  have hterm : ∀ d' ∈ f.support, U.valuation (algebraMap k L (f.coeff d') * ∏ i, y i ^ d' i) =
      U.valuation (laurentMonomial y fun i => (d' i : ℤ)) := by
    intro d' hd'
    rw [map_mul, hk _ (MvPolynomial.mem_support_iff.1 hd'), one_mul, laurentMonomial_natCast]
  have hsum := Valuation.map_sum_eq_of_lt U.valuation hd
    (f := fun d' => algebraMap k L (f.coeff d') * ∏ i, y i ^ d' i) fun d' hd' => by
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hd'
      rw [hterm d' hd'.1, hterm d hd]
      exact lt_of_le_of_ne (hmax d' hd'.1) fun h => hd'.2 (hinj _ _ h)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', hsum, hterm d hd]
theorem algebraicIndependent_of_valuation_laurentMonomial (hy : ∀ i, y i ≠ 0)
    (hk : ∀ c : k, c ≠ 0 → U.valuation (algebraMap k L c) = 1)
    (hind : ∀ a : Fin n → ℤ, U.valuation (laurentMonomial y a) = 1 → a = 0) :
    AlgebraicIndependent k y := by
  refine algebraicIndependent_iff_injective_aeval.2 ((injective_iff_map_eq_zero _).2 fun f hf => ?_)
  by_contra hf0
  obtain ⟨d, -, -, hd⟩ := exists_valuation_aeval_eq_dominant U hy hk hind hf0
  rw [hf, map_zero, eq_comm, Valuation.zero_iff] at hd
  exact laurentMonomial_ne_zero hy _ hd
end Dominant
section ValueGroup
open T1DescentAssembly
variable {K : Type*} [Field K] (V : ValuationSubring K)
variable {n : ℕ} {x : Fin n → K}
noncomputable def monomialValue (hx : ∀ i, x i ≠ 0) (a : Fin n → ℤ) : V.ValueGroupˣ :=
  Units.mk0 (V.valuation (laurentMonomial x a)) ((Valuation.ne_zero_iff _).2 (laurentMonomial_ne_zero hx a))
theorem coe_monomialValue (hx : ∀ i, x i ≠ 0) (a : Fin n → ℤ) :
    (monomialValue V hx a : V.ValueGroup) = V.valuation (laurentMonomial x a) :=
  rfl
noncomputable def monomialValueHom (hx : ∀ i, x i ≠ 0) :
    (Fin n → ℤ) →+ Additive (V.ValueGroupˣ)ᵒᵈ :=
  AddMonoidHom.mk' (fun a => Additive.ofMul (OrderDual.toDual (monomialValue V hx a))) fun a b => by
    change Additive.ofMul (OrderDual.toDual (monomialValue V hx (a + b))) =
      Additive.ofMul (OrderDual.toDual (monomialValue V hx a * monomialValue V hx b))
    congr 2
    ext
    rw [Units.val_mul, coe_monomialValue, coe_monomialValue, coe_monomialValue,
      laurentMonomial_add hx, map_mul]
local instance archimedean_addSubgroup {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    [Archimedean G] (H : AddSubgroup G) : Archimedean H :=
  ⟨fun x y hy => by
    obtain ⟨n, hn⟩ := Archimedean.arch (x : G) (show (0 : G) < y from hy)
    exact ⟨n, by rw [← Subtype.coe_le_coe, AddSubgroup.coe_nsmul]; exact hn⟩⟩
end ValueGroup
section Monomial
open T1DescentAssembly
universe u
variable {k Ω : Type*} [Field k] [IsAlgClosed k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
  {W : ValuationSubring Ω} {r : ℕ}
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem isAlgebraicallyMaximalIn_henselization_of_hasFreeValues (p : ℕ) [Fact p.Prime] [CharP k p]
    [MulArchimedean W.ValueGroupˣ] (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    {y : Fin r → Ω} (hindy : AlgebraicIndependent k y) (hind : HasFreeValues W y) :
    IsAlgebraicallyMaximalIn (henselization W.valuation (adjoin k (Set.range y))) W.valuation := by
  classical
  have hy0 : ∀ i, y i ≠ 0 := fun i => hindy.ne_zero i
  have hεinj : Function.Injective (monomialValueHom W hy0) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => hind a ?_
    have h := congrArg (fun z : Additive (W.ValueGroupˣ)ᵒᵈ =>
      ((OrderDual.ofDual (Additive.toMul z) : W.ValueGroupˣ) : W.ValueGroup)) ha
    exact h
  set ε := AddMonoidHom.ofInjective hεinj with hε
  have hle : ∀ a b, W.valuation (laurentMonomial y a) ≤ W.valuation (laurentMonomial y b) ↔
      ε b ≤ ε a := by
    intro a b
    rw [← Subtype.coe_le_coe, hε, AddMonoidHom.ofInjective_apply, AddMonoidHom.ofInjective_apply]
    exact Iff.rfl
  set e₁ := hindy.aevalEquivField with he₁
  let _ : Algebra (FractionRing (MvPolynomial (Fin r) k)) Ω :=
    ((adjoin k (Set.range y)).val.toRingHom.comp e₁.toAlgHom.toRingHom).toAlgebra
  have hf₁ : ∀ P : MvPolynomial (Fin r) k, algebraMap (FractionRing (MvPolynomial (Fin r) k)) Ω
      (algebraMap _ _ P) = MvPolynomial.aeval y P := fun P =>
    hindy.aevalEquivField_algebraMap_apply_coe P
  have hm₁ : ∀ γ, algebraMap (FractionRing (MvPolynomial (Fin r) k)) Ω
      (rationalLaurentMonomial (Fin r) k γ) = laurentMonomial y γ := by
    intro γ
    rw [rationalLaurentMonomial_apply, map_prod, laurentMonomial]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow₀, hf₁, MvPolynomial.aeval_X]
  let _ : Algebra (FractionRing (MvPolynomial (Fin r) k))
      (HahnClosure (monomialValueHom W hy0).range k) := hahnAlgebra (rationalHahnLF k ε)
  have hm₂ : ∀ γ, (rationalHahnLF k ε (rationalLaurentMonomial (Fin r) k γ) :
      HahnSeries (monomialValueHom W hy0).range k) = HahnSeries.single (ε γ) 1 := fun γ =>
    rationalHahn_rationalLaurentMonomial ε γ
  have hmem : ∀ γ, algebraMap (FractionRing (MvPolynomial (Fin r) k))
      (HahnClosure (monomialValueHom W hy0).range k) (rationalLaurentMonomial (Fin r) k γ) ∈
        hahnClosureValuationSubring (monomialValueHom W hy0).range k ↔
      algebraMap (FractionRing (MvPolynomial (Fin r) k)) Ω (rationalLaurentMonomial (Fin r) k γ) ∈
        W := by
    intro γ
    rw [hm₁, ← W.valuation_le_one_iff,
      show (1 : W.ValueGroup) = W.valuation (laurentMonomial y 0) by
        rw [laurentMonomial_zero, map_one],
      hle, map_zero]
    change algebraMap _ _ (rationalHahnLF k ε (rationalLaurentMonomial (Fin r) k γ)) ∈ _ ↔ _
    rw [mem_hahnClosureValuationSubring_iff, hm₂, HahnSeries.orderTop_single one_ne_zero,
      WithTop.coe_nonneg]
  have hpoly : ∀ P : MvPolynomial (Fin r) k, P ≠ 0 → ∃ γ,
      W.valuation (algebraMap (FractionRing (MvPolynomial (Fin r) k)) Ω (algebraMap _ _ P)) =
        W.valuation (algebraMap (FractionRing (MvPolynomial (Fin r) k)) Ω
          (rationalLaurentMonomial (Fin r) k γ)) ∧
      (hahnClosureValuationSubring (monomialValueHom W hy0).range k).valuation
          (algebraMap (FractionRing (MvPolynomial (Fin r) k))
            (HahnClosure (monomialValueHom W hy0).range k) (algebraMap _ _ P)) =
        (hahnClosureValuationSubring (monomialValueHom W hy0).range k).valuation
          (algebraMap (FractionRing (MvPolynomial (Fin r) k))
            (HahnClosure (monomialValueHom W hy0).range k)
              (rationalLaurentMonomial (Fin r) k γ)) := by
    intro P hP
    obtain ⟨d, hd, hmax, hval⟩ := exists_valuation_aeval_eq_dominant W hy0 hk hind hP
    refine ⟨fun i => (d i : ℤ), by rw [hf₁, hm₁, hval], ?_⟩
    have hb : rationalHahnLF k ε (rationalLaurentMonomial (Fin r) k fun i => (d i : ℤ)) ≠ 0 :=
      (_root_.map_ne_zero _).2 (addChar_apply_ne_zero _ _)
    refine hahnClosure_valuation_eq_of_orderTop_eq hb ?_
    rw [hm₂, HahnSeries.orderTop_single one_ne_zero]
    change (rationalHahn (monomialExponent ε) (weight_monomialExponent_injective ε)
      (algebraMap _ _ P)).orderTop = _
    rw [rationalHahn_algebraMap _ (weight_monomialExponent_injective ε), ← HahnSeries.addVal_apply,
      addVal_monomialHahn _ (weight_monomialExponent_injective ε)]
    apply le_antisymm
    · have h := monomialWeight_le (γ := monomialExponent ε) (MvPolynomial.mem_support_iff.1 hd)
      rwa [weight_monomialExponent] at h
    · rw [monomialWeight]
      refine Finset.le_inf fun d' hd' => ?_
      rw [weight_monomialExponent, WithTop.coe_le_coe]
      exact (hle _ _).1 (hmax d' hd')
  have hK := mem_iff_of_addChar W (hahnClosureValuationSubring (monomialValueHom W hy0).range k)
    (algebraMap (FractionRing (MvPolynomial (Fin r) k)) Ω)
    (algebraMap (FractionRing (MvPolynomial (Fin r) k))
      (HahnClosure (monomialValueHom W hy0).range k))
    (rationalLaurentMonomial (Fin r) k) hmem hpoly
  have hmax₀ := isAlgebraicallyMaximalWithin_henselizationOver W
    (hahnClosureValuationSubring (monomialValueHom W hy0).range k) hK
    (isAlgebraicallyMaximalWithin_t1Base ε p)
  have hrange : (algebraMap (FractionRing (MvPolynomial (Fin r) k)) Ω).fieldRange =
      (algebraMap (adjoin k (Set.range y)) Ω).fieldRange := by
    ext z
    rw [RingHom.mem_fieldRange, RingHom.mem_fieldRange]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨e₁ a, rfl⟩
    · rintro ⟨b, rfl⟩
      refine ⟨e₁.symm b, ?_⟩
      change ((e₁ (e₁.symm b) : adjoin k (Set.range y)) : Ω) = _
      rw [AlgEquiv.apply_symm_apply]
      rfl
  rw [henselizationOver_toSubfield_eq W hrange] at hmax₀
  have hfinal := isAlgebraicallyMaximalIn_of_isAlgebraicallyMaximalWithin W _ hmax₀
  show IsAlgebraicallyMaximalIn ((henselizationOver (F := adjoin k (Set.range y))
    W.valuation.valuationSubring).restrictScalars k) W.valuation
  rw [ValuationSubring.valuationSubring_valuation]
  exact hfinal
variable {K : Type*} [Field K] [Algebra k K] [Algebra K Ω] [IsScalarTower k K Ω]
  [Algebra.IsAlgebraic K Ω] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
end Monomial
end Singularity
end

-- Singularity.Valuation.T3QuotedInputs
section
open IntermediateField
namespace Singularity
namespace T3QuotedInputs
open T1DescentAssembly
universe u
def AbhyankarDefectlessRankOne : Prop :=
  ∀ (k Ω : Type u) [Field k] [IsAlgClosed k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (W : ValuationSubring Ω), MulArchimedean W.ValueGroupˣ →
    (∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1) →
    (∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1) →
    ∀ (m : ℕ) (z : Fin m → Ω), (∀ i, z i ≠ 0) → HasFreeValues W z →
      UnionLevels.IsDefectlessIn W (henselization W.valuation (adjoin k (Set.range z))).toSubfield
def KnafKuhlmannTrivialBaseRankOne : Prop :=
  ∀ (k Ω : Type u) [Field k] [IsAlgClosed k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (W : ValuationSubring Ω), MulArchimedean W.ValueGroupˣ →
    (∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1) →
    (∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1) →
    ∀ (F : IntermediateField k Ω) (ρ : ℕ), F.FG → Algebra.trdeg k F = ρ →
      (∃ z : Fin ρ → Ω, (∀ i, z i ∈ F) ∧ (∀ i, z i ≠ 0) ∧ HasFreeValues W z) →
      ∃ x : Fin ρ → Ω, (∀ i, x i ∈ F) ∧ AlgebraicIndependent k x ∧ (∀ i, x i ≠ 0) ∧
        HasFreeValues W x ∧
        ∀ a ∈ F, a ∈ henselization W.valuation (adjoin k (Set.range x))
end T3QuotedInputs
end Singularity
end

-- Singularity.Valuation.T3KnafKuhlmannFromStability
section
open IntermediateField Module
namespace Singularity
namespace T3KnafKuhlmannFromStability
open T1DescentAssembly T3QuotedInputs
universe u
section Lattice
variable {A : Type*} [AddCommGroup A] [Module.IsTorsionFree ℤ A]
theorem exists_basis_of_nsmul_mem_span {ρ n : ℕ} {g : Fin ρ → A} (hg : LinearIndependent ℤ g)
    {G : Submodule ℤ A} (hgG : ∀ i, g i ∈ G) (hn : n ≠ 0)
    (hG : ∀ a ∈ G, n • a ∈ Submodule.span ℤ (Set.range g)) :
    ∃ b : Fin ρ → A, (∀ i, b i ∈ G) ∧ LinearIndependent ℤ b ∧
      ∀ a ∈ G, a ∈ Submodule.span ℤ (Set.range b) := by
  let φ : G →ₗ[ℤ] Submodule.span ℤ (Set.range g) :=
    LinearMap.codRestrict _ ((DistribSMul.toLinearMap ℤ A n).comp G.subtype) fun a => hG a a.2
  have hφ : Function.Injective φ := by
    intro a b hab
    exact Subtype.ext (AddSubgroup.distribSMulToLinearMap_injective_of_isTorsionFree hn
      (congrArg Subtype.val hab))
  have : Module.Finite ℤ (Submodule.span ℤ (Set.range g)) :=
    Module.Finite.span_of_finite ℤ (Set.finite_range g)
  have : Module.Finite ℤ G := Module.Finite.of_injective φ hφ
  have hrank : finrank ℤ G = ρ := by
    refine le_antisymm ?_ ?_
    · calc finrank ℤ G ≤ finrank ℤ (Submodule.span ℤ (Set.range g)) :=
            LinearMap.finrank_le_finrank_of_injective hφ
        _ = ρ := by rw [finrank_span_eq_card hg, Fintype.card_fin]
    · have hg' : LinearIndependent ℤ fun i => (⟨g i, hgG i⟩ : G) :=
        LinearIndependent.of_comp G.subtype hg
      simpa using hg'.fintype_card_le_finrank
  let B := Module.finBasisOfFinrankEq ℤ G hrank
  refine ⟨fun i => B i, fun i => (B i).2, B.linearIndependent.map' G.subtype G.ker_subtype,
    fun a ha => ?_⟩
  refine (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨B.repr ⟨a, ha⟩, ?_⟩
  have h := congrArg Subtype.val (B.sum_repr ⟨a, ha⟩)
  rw [Submodule.coe_sum] at h
  simpa only [Submodule.coe_smul] using h
end Lattice
section Values
variable {Ω : Type*} [Field Ω] (W : ValuationSubring Ω)
open Classical in
noncomputable def addValue (x : Ω) : Additive W.ValueGroupˣ :=
  if hx : x = 0 then 0
  else Additive.ofMul (Units.mk0 (W.valuation x) ((Valuation.ne_zero_iff _).2 hx))
variable {W}
theorem coe_toMul_addValue {x : Ω} (hx : x ≠ 0) :
    ((Additive.toMul (addValue W x) : W.ValueGroupˣ) : W.ValueGroup) = W.valuation x := by
  rw [addValue, dif_neg hx, toMul_ofMul, Units.val_mk0]
theorem addValue_eq_iff {x y : Ω} (hx : x ≠ 0) (hy : y ≠ 0) :
    addValue W x = addValue W y ↔ W.valuation x = W.valuation y := by
  rw [← coe_toMul_addValue hx, ← coe_toMul_addValue hy]
  exact ⟨fun h => by rw [h], fun h => Additive.toMul.injective (Units.ext h)⟩
theorem addValue_one : addValue W (1 : Ω) = 0 :=
  Additive.toMul.injective (Units.ext (by
    rw [coe_toMul_addValue one_ne_zero, map_one, toMul_zero, Units.val_one]))
theorem addValue_eq_zero_iff {x : Ω} (hx : x ≠ 0) : addValue W x = 0 ↔ W.valuation x = 1 := by
  rw [← addValue_one, addValue_eq_iff hx one_ne_zero, map_one]
theorem addValue_div {x y : Ω} (hx : x ≠ 0) (hy : y ≠ 0) :
    addValue W (x / y) = addValue W x - addValue W y :=
  Additive.toMul.injective (Units.ext (by
    rw [coe_toMul_addValue (div_ne_zero hx hy), toMul_sub, Units.val_div_eq_div_val,
      coe_toMul_addValue hx, coe_toMul_addValue hy, map_div₀]))
theorem addValue_laurentMonomial {n : ℕ} {z : Fin n → Ω} (hz : ∀ i, z i ≠ 0) (a : Fin n → ℤ) :
    addValue W (laurentMonomial z a) = ∑ i, a i • addValue W (z i) := by
  refine Additive.toMul.injective (Units.ext ?_)
  rw [coe_toMul_addValue (laurentMonomial_ne_zero hz a), toMul_sum, Units.coe_prod, laurentMonomial,
    map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [toMul_zsmul, Units.val_zpow_eq_zpow_val, coe_toMul_addValue (hz i), map_zpow₀]
theorem hasFreeValues_iff {n : ℕ} {z : Fin n → Ω} (hz : ∀ i, z i ≠ 0) :
    HasFreeValues W z ↔ LinearIndependent ℤ fun i => addValue W (z i) := by
  unfold HasFreeValues
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h c hc
    have h0 := h c (by
      rw [← addValue_eq_zero_iff (laurentMonomial_ne_zero hz c), addValue_laurentMonomial hz]
      exact hc)
    exact fun i => congrFun h0 i
  · intro h a ha
    funext i
    exact h a (by
      rw [← addValue_laurentMonomial hz, addValue_eq_zero_iff (laurentMonomial_ne_zero hz a)]
      exact ha) i
theorem addValue_mem_valueGroup {S : Subfield Ω} {x : Ω} (hx : x ∈ S) :
    addValue W x ∈ UnionLevels.valueGroup W S := by
  by_cases h0 : x = 0
  · rw [addValue, dif_pos h0]
    exact zero_mem _
  · exact ⟨x, hx, (coe_toMul_addValue h0).symm⟩
theorem exists_addValue_eq {S : Subfield Ω} {a : Additive W.ValueGroupˣ}
    (ha : a ∈ UnionLevels.valueGroup W S) : ∃ x ∈ S, x ≠ 0 ∧ addValue W x = a := by
  obtain ⟨x, hx, hxa⟩ := ha
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hxa
    exact Units.ne_zero _ hxa.symm
  exact ⟨x, hx, hx0, Additive.toMul.injective (Units.ext (by rw [coe_toMul_addValue hx0, hxa]))⟩
end Values
section Fields
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}
theorem mem_span_of_mem_valueGroup_adjoin
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1) {n : ℕ} {z : Fin n → Ω}
    (hz : ∀ i, z i ≠ 0) (hfree : HasFreeValues W z) {a : Additive W.ValueGroupˣ}
    (ha : a ∈ UnionLevels.valueGroup W (adjoin k (Set.range z)).toSubfield) :
    a ∈ Submodule.span ℤ (Set.range fun i => addValue W (z i)) := by
  have hpoly : ∀ r ∈ Algebra.adjoin k (Set.range z), r ≠ 0 →
      addValue W r ∈ Submodule.span ℤ (Set.range fun i => addValue W (z i)) := by
    intro r hr hr0
    rw [Algebra.adjoin_range_eq_range_aeval] at hr
    obtain ⟨f, rfl⟩ := (AlgHom.mem_range _).1 hr
    have hf : f ≠ 0 := by
      rintro rfl
      exact hr0 (map_zero _)
    obtain ⟨d, -, -, hd⟩ := exists_valuation_aeval_eq_dominant W hz hk hfree hf
    rw [(addValue_eq_iff hr0 (laurentMonomial_ne_zero hz _)).2 hd, addValue_laurentMonomial hz]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨x, hx, hx0, rfl⟩ := exists_addValue_eq ha
  have hx' : x ∈ adjoin k (Set.range z) := hx
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.mp hx'
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hx0 (zero_div s)
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hx0 (div_zero r)
  rw [addValue_div hr0 hs0]
  exact Submodule.sub_mem _ (hpoly r hr hr0) (hpoly s hs hs0)
theorem isIntegral_of_trdeg {F : IntermediateField k Ω} {ρ : ℕ} (htr : Algebra.trdeg k F = ρ)
    {x : Fin ρ → Ω} (hxF : ∀ i, x i ∈ F) (hx : AlgebraicIndependent k x) {a : Ω} (ha : a ∈ F) :
    IsIntegral (adjoin k (Set.range x)) a := by
  refine IsAlgebraic.isIntegral (isAlgebraic_adjoin_iff.2 ?_)
  by_contra htrans
  have hopt : AlgebraicIndependent k fun o : Option (Fin ρ) => o.elim a x :=
    AlgebraicIndependent.option_iff.2 ⟨hx, htrans⟩
  let y : Option (Fin ρ) → F := fun o => ⟨o.elim a x, by
    cases o with
    | none => exact ha
    | some i => exact hxF i⟩
  have hy : AlgebraicIndependent k y := AlgebraicIndependent.of_comp F.val hopt
  have hcard := hy.lift_cardinalMk_le_trdeg
  rw [htr] at hcard
  simp at hcard
theorem isIntegral_of_le {E E' : IntermediateField k Ω} (h : E ≤ E') {x : Ω}
    (hx : IsIntegral E x) : IsIntegral E' x := by
  let : Algebra E E' := (inclusion h).toRingHom.toAlgebra
  have : IsScalarTower E E' Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hx.tower_top
theorem le_and_relfinrank_ne_zero {K : IntermediateField k Ω} {T : Finset Ω}
    (hT : ∀ s ∈ (T : Set Ω), IsIntegral K s) :
    K.toSubfield ≤ ((adjoin K (T : Set Ω)).restrictScalars k).toSubfield ∧
      K.toSubfield.relfinrank ((adjoin K (T : Set Ω)).restrictScalars k).toSubfield ≠ 0 := by
  have hle : K ≤ (adjoin K (T : Set Ω)).restrictScalars k := fun x hx =>
    (adjoin K (T : Set Ω)).algebraMap_mem ⟨x, hx⟩
  refine ⟨fun x hx => hle hx, ?_⟩
  have : FiniteDimensional K (adjoin K (T : Set Ω)) := finiteDimensional_adjoin hT
  have heq : extendScalars hle = adjoin K (T : Set Ω) := IntermediateField.ext fun _ => Iff.rfl
  change IntermediateField.relfinrank K ((adjoin K (T : Set Ω)).restrictScalars k) ≠ 0
  rw [IntermediateField.relfinrank_eq_finrank_of_le hle, heq]
  exact Module.finrank_pos.ne'
theorem exists_valueBasis (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    {F : IntermediateField k Ω} {T : Finset Ω} (hT : adjoin k (T : Set Ω) = F) {ρ : ℕ}
    (htr : Algebra.trdeg k F = ρ) {z : Fin ρ → Ω} (hzF : ∀ i, z i ∈ F) (hz0 : ∀ i, z i ≠ 0)
    (hzfree : HasFreeValues W z) :
    ∃ y : Fin ρ → Ω, (∀ i, y i ∈ F) ∧ (∀ i, y i ≠ 0) ∧ HasFreeValues W y ∧
      UnionLevels.valueGroup W F.toSubfield ≤
        UnionLevels.valueGroup W (adjoin k (Set.range y)).toSubfield := by
  have hzind := algebraicIndependent_of_valuation_laurentMonomial W hz0 hk hzfree
  have hTF : ∀ s ∈ (T : Set Ω), s ∈ F := by
    rw [← hT]
    exact fun s hs => subset_adjoin k (T : Set Ω) hs
  obtain ⟨hK0M, hfin0⟩ := le_and_relfinrank_ne_zero (K := adjoin k (Set.range z)) (T := T)
    fun s hs => isIntegral_of_trdeg htr hzF hzind (hTF s hs)
  have hFM0 : F ≤ (adjoin (adjoin k (Set.range z)) (T : Set Ω)).restrictScalars k := by
    rw [← hT, adjoin_le_iff]
    intro s hs
    exact (mem_restrictScalars k).2 (subset_adjoin (adjoin k (Set.range z)) (T : Set Ω) hs)
  obtain ⟨b, hbG, hbind, hbspan⟩ := exists_basis_of_nsmul_mem_span ((hasFreeValues_iff hz0).1 hzfree)
    (G := (UnionLevels.valueGroup W F.toSubfield).toIntSubmodule)
    (fun i => addValue_mem_valueGroup (hzF i))
    (UnionLevels.relIndex_le_relfinrank (V := W) hK0M hfin0).2
    fun a ha => mem_span_of_mem_valueGroup_adjoin hk hz0 hzfree
      (AddSubgroup.nsmul_relIndex_mem _ (UnionLevels.valueGroup_mono (fun _ h => hFM0 h) ha))
  choose y hyF hy0 hyb using fun i => exists_addValue_eq (hbG i)
  have hyb' : (fun i => addValue W (y i)) = b := funext hyb
  have hle : Submodule.span ℤ (Set.range b) ≤
      (UnionLevels.valueGroup W (adjoin k (Set.range y)).toSubfield).toIntSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [← hyb i]
    exact addValue_mem_valueGroup (subset_adjoin k (Set.range y) ⟨i, rfl⟩)
  refine ⟨y, hyF, hy0, ?_, fun a ha => hle (hbspan a ha)⟩
  rw [hasFreeValues_iff hy0, hyb']
  exact hbind
variable [IsAlgClosed Ω]
theorem le_henselization_of_isDefectlessIn
    (hres : ∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1)
    {F : IntermediateField k Ω} {T : Finset Ω} (hT : adjoin k (T : Set Ω) = F)
    {K : IntermediateField k Ω} (hKF : K ≤ F) (hint : ∀ s ∈ (T : Set Ω), IsIntegral K s)
    (hΓ : UnionLevels.valueGroup W F.toSubfield ≤ UnionLevels.valueGroup W K.toSubfield)
    (hdef : UnionLevels.IsDefectlessIn W (henselization W.valuation K).toSubfield) :
    F ≤ henselization W.valuation K := by
  have hKH := isHenselizationIn_henselization W.valuation K
  have hFh := isHenselizationIn_henselization W.valuation F
  obtain ⟨hHM, hfin⟩ := le_and_relfinrank_ne_zero (K := henselization W.valuation K) (T := T)
    fun s hs => isIntegral_of_le hKH.le (hint s hs)
  have hFM : F ≤ (adjoin (henselization W.valuation K) (T : Set Ω)).restrictScalars k := by
    rw [← hT, adjoin_le_iff]
    intro s hs
    exact (mem_restrictScalars k).2 (subset_adjoin (henselization W.valuation K) (T : Set Ω) hs)
  have hHFh : henselization W.valuation K ≤ henselization W.valuation F :=
    hKH.le_of_isHenselianIn _ hFh.isHenselianIn (hKF.trans hFh.le)
  have hMFh : (adjoin (henselization W.valuation K) (T : Set Ω)).restrictScalars k ≤
      henselization W.valuation F := by
    have h1 : adjoin (henselization W.valuation K) (T : Set Ω) ≤ extendScalars hHFh := by
      rw [adjoin_le_iff]
      intro s hs
      exact hFh.le (by rw [← hT]; exact subset_adjoin k (T : Set Ω) hs)
    exact fun x hx => h1 hx
  have hΓH : UnionLevels.valueGroup W F.toSubfield ≤
      UnionLevels.valueGroup W (henselization W.valuation K).toSubfield :=
    hΓ.trans (UnionLevels.valueGroup_mono fun _ h => hKH.le h)
  have hval : UnionLevels.valueGroup W
      ((adjoin (henselization W.valuation K) (T : Set Ω)).restrictScalars k).toSubfield ≤
      UnionLevels.valueGroup W (henselization W.valuation K).toSubfield := by
    rintro a ⟨x, hx, hxa⟩
    have hx' : x ∈ henselizationOver (F := F) W := by
      have h2 := hMFh hx
      rwa [henselization, mem_restrictScalars, ValuationSubring.valuationSubring_valuation] at h2
    obtain ⟨c, hc⟩ := exists_valuation_algebraMap_eq_of_mem_henselizationOver W hx'
    exact hΓH (show a ∈ UnionLevels.valueGroup W F.toSubfield from
      ⟨algebraMap F Ω c, c.2, hc.trans hxa⟩)
  have hresM : UnionLevels.ResidueOver W (henselization W.valuation K).toSubfield
      ((adjoin (henselization W.valuation K) (T : Set Ω)).restrictScalars k).toSubfield := by
    intro y _ hy1
    obtain ⟨c, hc⟩ := hres y ((W.valuation_le_one_iff y).1 hy1.le)
    exact ⟨algebraMap k Ω c, (henselization W.valuation K).algebraMap_mem c, hc⟩
  have hd := hdef _ hHM hfin
  rw [AddSubgroup.relIndex_eq_one.2 hval,
    Subfield.relfinrank_eq_one_iff.2 (UnionLevels.residueSubfield_le_of_residueOver hresM),
    one_mul, Subfield.relfinrank_eq_one_iff] at hd
  exact fun x hx => hd (hFM hx)
end Fields
theorem exists_free_basis_of_isDefectlessIn {k Ω : Type*} [Field k] [Field Ω] [IsAlgClosed Ω]
    [Algebra k Ω] {W : ValuationSubring Ω}
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1)
    (hdef : ∀ (m : ℕ) (z : Fin m → Ω), (∀ i, z i ≠ 0) → HasFreeValues W z →
      UnionLevels.IsDefectlessIn W (henselization W.valuation (adjoin k (Set.range z))).toSubfield)
    {F : IntermediateField k Ω} {ρ : ℕ} (hFG : F.FG) (htr : Algebra.trdeg k F = ρ)
    (hz : ∃ z : Fin ρ → Ω, (∀ i, z i ∈ F) ∧ (∀ i, z i ≠ 0) ∧ HasFreeValues W z) :
    ∃ x : Fin ρ → Ω, (∀ i, x i ∈ F) ∧ AlgebraicIndependent k x ∧ (∀ i, x i ≠ 0) ∧
      HasFreeValues W x ∧ ∀ a ∈ F, a ∈ henselization W.valuation (adjoin k (Set.range x)) := by
  obtain ⟨z, hzF, hz0, hzfree⟩ := hz
  obtain ⟨T, hT⟩ := hFG
  obtain ⟨y, hyF, hy0, hyfree, hΓ⟩ := exists_valueBasis hk hT htr hzF hz0 hzfree
  have hyind := algebraicIndependent_of_valuation_laurentMonomial W hy0 hk hyfree
  have hKF : adjoin k (Set.range y) ≤ F := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact hyF i
  have hTF : ∀ s ∈ (T : Set Ω), s ∈ F := by
    rw [← hT]
    exact fun s hs => subset_adjoin k (T : Set Ω) hs
  have hle := le_henselization_of_isDefectlessIn hres hT hKF
    (fun s hs => isIntegral_of_trdeg htr hyF hyind (hTF s hs)) hΓ (hdef ρ y hy0 hyfree)
  exact ⟨y, hyF, hyind, hy0, hyfree, fun a ha => hle ha⟩
theorem knafKuhlmannTrivialBaseRankOne_of_abhyankarDefectlessRankOne
    (hAD : AbhyankarDefectlessRankOne.{u}) : KnafKuhlmannTrivialBaseRankOne.{u} := by
  intro k Ω _ _ _ _ _ W hW hk hres F ρ hFG htr hz
  exact exists_free_basis_of_isDefectlessIn hk hres (hAD k Ω W hW hk hres) hFG htr hz
end T3KnafKuhlmannFromStability
end Singularity
end

-- Singularity.Valuation.MonomialFiniteExtAlgMax
section
open IntermediateField Module
namespace Singularity
namespace MonomialFiniteExtAlgMax
open T1DescentAssembly T3KnafKuhlmannFromStability UnionLevels
section Exchange
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
theorem isAlgebraic_adjoin_of_isAlgebraic {m : ℕ} {z w : Fin m → Ω}
    (hw : AlgebraicIndependent k w) (hwz : ∀ i, IsAlgebraic (adjoin k (Set.range z)) (w i))
    {a : Ω} (ha : IsAlgebraic (adjoin k (Set.range z)) a) :
    IsAlgebraic (adjoin k (Set.range w)) a := by
  rw [isAlgebraic_adjoin_iff]
  by_contra htrans
  have hopt : AlgebraicIndependent k fun o : Option (Fin m) => o.elim a w :=
    AlgebraicIndependent.option_iff.2 ⟨hw, htrans⟩
  set M := AlgebraicIndependent.matroid k Ω
  have hsub : Set.range (fun o : Option (Fin m) => o.elim a w) ⊆ M.closure (Set.range z) := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨o, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    cases o with
    | none => exact isAlgebraic_adjoin_iff.1 ha
    | some i => exact isAlgebraic_adjoin_iff.1 (hwz i)
  have hind : M.Indep (Set.range fun o : Option (Fin m) => o.elim a w) :=
    AlgebraicIndependent.matroid_indep_iff.2 hopt.to_subtype_range
  have h1 := hind.encard_le_eRk_of_subset hsub
  rw [Matroid.eRk_closure_eq] at h1
  have h1 := hopt.injective.encard_range.trans h1
  have h2 : (Set.range z).encard ≤ m := by
    rw [← Set.image_univ]
    calc (z '' Set.univ).encard ≤ (Set.univ : Set (Fin m)).encard := Set.encard_image_le _ _
      _ = m := by simp
  have h3 := (h1.trans (M.eRk_le_encard _)).trans h2
  simp at h3
  have h4 : ((m + 1 : ℕ) : ℕ∞) ≤ m := by exact_mod_cast h3
  exact absurd (ENat.natCast_le_natCast.1 h4) (by omega)
end Exchange
section Henselization
variable {k Ω : Type*} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {W : ValuationSubring Ω}
theorem henselianLocalRing_henselization (K : IntermediateField k Ω) :
    HenselianLocalRing (W.comap (algebraMap (henselization W.valuation K).toSubfield Ω)) := by
  have h := (isHenselizationIn_henselization W.valuation K).isHenselianIn
  unfold IsHenselianIn at h
  rw [ValuationSubring.valuationSubring_valuation] at h
  exact h
theorem valueGroup_henselization_le (K : IntermediateField k Ω) :
    valueGroup W (henselization W.valuation K).toSubfield ≤ valueGroup W K.toSubfield := by
  rintro a ⟨x, hx, hxa⟩
  have hx' : x ∈ henselizationOver (F := K) W := by
    change x ∈ henselization W.valuation K at hx
    rwa [henselization, mem_restrictScalars, ValuationSubring.valuationSubring_valuation] at hx
  obtain ⟨c, hc⟩ := exists_valuation_algebraMap_eq_of_mem_henselizationOver W hx'
  exact ⟨algebraMap K Ω c, c.2, hc.trans hxa⟩
omit [IsAlgClosed Ω] in
theorem isAlgebraic_of_le_henselization (K : IntermediateField k Ω) {F : Subfield Ω}
    (hHF : (henselization W.valuation K).toSubfield ≤ F)
    (hfin : (henselization W.valuation K).toSubfield.relfinrank F ≠ 0) {x : Ω} (hx : x ∈ F) :
    IsAlgebraic K x := by
  have : FiniteDimensional (henselization W.valuation K).toSubfield (Subfield.extendScalars hHF) :=
    (relfinrank_ne_zero_iff hHF).1 hfin
  have hint : IsIntegral (henselization W.valuation K).toSubfield x :=
    (IsIntegral.of_finite _ (⟨x, hx⟩ : Subfield.extendScalars hHF)).map
      (Subfield.extendScalars hHF).val
  have hint' : IsIntegral (henselizationOver (F := K) W.valuation.valuationSubring) x := hint
  have : Algebra.IsAlgebraic K (henselizationOver (F := K) W.valuation.valuationSubring) := by
    refine ⟨fun y => ?_⟩
    have hy := (mem_separableClosure_iff.1 (henselizationOver_le_separableClosure (F := K)
      W.valuation.valuationSubring y.2)).isIntegral.isAlgebraic
    exact (IntermediateField.isAlgebraic_iff).2 hy
  exact hint'.isAlgebraic.restrictScalars K
end Henselization
section Main
variable {k Ω : Type*} [Field k] [IsAlgClosed k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
  {W : ValuationSubring Ω}
omit [IsAlgClosed k] in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem exists_eq_henselization (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1) {m : ℕ}
    (hmaxH : ∀ y : Fin m → Ω, AlgebraicIndependent k y → HasFreeValues W y →
      IsAlgebraicallyMaximalIn (henselization W.valuation (adjoin k (Set.range y))).toSubfield
        W.valuation)
    {z : Fin m → Ω} (hz0 : ∀ i, z i ≠ 0) (hfree : HasFreeValues W z) {F : Subfield Ω}
    (hHF : (henselization W.valuation (adjoin k (Set.range z))).toSubfield ≤ F)
    (hfin : (henselization W.valuation (adjoin k (Set.range z))).toSubfield.relfinrank F ≠ 0) :
    ∃ w : Fin m → Ω, (∀ i, w i ∈ F) ∧ (∀ i, w i ≠ 0) ∧ HasFreeValues W w ∧
      F = (henselization W.valuation (adjoin k (Set.range w))).toSubfield := by
  classical
  set K0 := adjoin k (Set.range z) with hK0
  set H := henselization W.valuation K0 with hH
  have hK0H := isHenselizationIn_henselization W.valuation K0
  have : HenselianLocalRing (W.comap (algebraMap H.toSubfield Ω)) :=
    henselianLocalRing_henselization K0
  have hFhens : HenselianLocalRing (W.comap (algebraMap F Ω)) :=
    DefectlessOfAlgMaxFinite.henselianLocalRing_of_le W hHF hfin
  have hzF : ∀ i, z i ∈ F := fun i => hHF (hK0H.le (subset_adjoin k _ ⟨i, rfl⟩))
  obtain ⟨b, hbG, hbind, hbspan⟩ := exists_basis_of_nsmul_mem_span
    ((hasFreeValues_iff hz0).1 hfree) (G := (valueGroup W F).toIntSubmodule)
    (fun i => addValue_mem_valueGroup (hzF i)) (relIndex_le_relfinrank (V := W) hHF hfin).2
    fun a ha => mem_span_of_mem_valueGroup_adjoin hk hz0 hfree
      (valueGroup_henselization_le K0 (AddSubgroup.nsmul_relIndex_mem _ ha))
  choose w hwF hw0 hwb using fun i => exists_addValue_eq (hbG i)
  have hwb' : (fun i => addValue W (w i)) = b := funext hwb
  have hwfree : HasFreeValues W w := by
    rw [hasFreeValues_iff hw0, hwb']
    exact hbind
  have hwind := algebraicIndependent_of_valuation_laurentMonomial W hw0 hk hwfree
  set K1 := adjoin k (Set.range w) with hK1
  set H1 := henselization W.valuation K1 with hH1
  have hK1H1 := isHenselizationIn_henselization W.valuation K1
  have hkF : ∀ c : k, algebraMap k Ω c ∈ F := fun c => hHF (H.algebraMap_mem c)
  have hH1F : H1 ≤ F.toIntermediateField hkF := by
    refine hK1H1.le_of_isHenselianIn _ ?_ ?_
    · unfold IsHenselianIn
      rw [ValuationSubring.valuationSubring_valuation]
      exact hFhens
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact hwF i
  have hle : H1.toSubfield ≤ F := fun x hx => hH1F hx
  have halgF : ∀ x ∈ F, IsAlgebraic K0 x := fun x hx => isAlgebraic_of_le_henselization K0 hHF hfin hx
  have halg1 : ∀ x ∈ F, IsAlgebraic H1 x := fun x hx =>
    (isIntegral_of_le hK1H1.le (isAlgebraic_adjoin_of_isAlgebraic hwind
      (fun i => halgF _ (hwF i)) (halgF x hx)).isIntegral).isAlgebraic
  have hspan : Submodule.span ℤ (Set.range b) ≤ (valueGroup W K1.toSubfield).toIntSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [← hwb i]
    exact addValue_mem_valueGroup (subset_adjoin k (Set.range w) ⟨i, rfl⟩)
  have hFH1 : F ≤ H1.toSubfield := by
    set E := Subfield.extendScalars hle with hE
    have halgE : Algebra.IsAlgebraic H1.toSubfield E :=
      ⟨fun y => (IntermediateField.isAlgebraic_iff).2 (halg1 y y.2)⟩
    have himm : IsImmediateIn W.valuation E := by
      refine ⟨fun y hy hy0 => ?_, fun y _ hy1 => ?_⟩
      · obtain ⟨x, hx, hx0, hxa⟩ := exists_addValue_eq
          (hspan (hbspan _ (addValue_mem_valueGroup (S := F) hy)))
        refine ⟨⟨x, hK1H1.le hx⟩, ?_⟩
        rw [Subfield.algebraMap_ofSubfield]
        exact ((addValue_eq_iff hx0 hy0).1 hxa).symm
      · obtain ⟨c, hc⟩ := hres y ((W.valuation_le_one_iff y).1 hy1.le)
        exact ⟨⟨algebraMap k Ω c, H1.algebraMap_mem c⟩, hc⟩
    have hbot := hmaxH w hwind hwfree E halgE himm
    intro y hy
    have hyE : y ∈ E := hy
    rw [hbot, IntermediateField.mem_bot] at hyE
    obtain ⟨c, rfl⟩ := hyE
    exact c.2
  exact ⟨w, hwF, hw0, hwfree, le_antisymm hFH1 hle⟩
theorem isAlgebraicallyMaximalIn_of_le_henselization (p : ℕ) [Fact p.Prime] [CharP k p]
    [MulArchimedean W.ValueGroupˣ] (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1) {m : ℕ}
    {z : Fin m → Ω} (hz0 : ∀ i, z i ≠ 0) (hfree : HasFreeValues W z) {F : Subfield Ω}
    (hHF : (henselization W.valuation (adjoin k (Set.range z))).toSubfield ≤ F)
    (hfin : (henselization W.valuation (adjoin k (Set.range z))).toSubfield.relfinrank F ≠ 0) :
    IsAlgebraicallyMaximalIn F W.valuation := by
  have hmaxH : ∀ y : Fin m → Ω, AlgebraicIndependent k y → HasFreeValues W y →
      IsAlgebraicallyMaximalIn (henselization W.valuation (adjoin k (Set.range y))).toSubfield
        W.valuation := fun y hy hyfree =>
    isAlgebraicallyMaximalIn_henselization_of_hasFreeValues p hk hy hyfree
  obtain ⟨w, -, hw0, hwfree, rfl⟩ := exists_eq_henselization hk hres hmaxH hz0 hfree hHF hfin
  exact hmaxH w (algebraicIndependent_of_valuation_laurentMonomial W hw0 hk hwfree) hwfree
end Main
end MonomialFiniteExtAlgMax
end Singularity
end
end

section
-- Singularity.Valuation.HenselizationClosure
section
open Polynomial IntermediateField IsLocalRing
namespace Singularity
section Closure
variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
variable (F) in
def IsValuationLimit (W : ValuationSubring Ω) (z : Ω) : Prop :=
  ∀ y : Ω, y ≠ 0 → ∃ c : F, W.valuation (z - algebraMap F Ω c) < W.valuation y
theorem valuation_pos_of_ne_zero (W : ValuationSubring Ω) {y : Ω} (hy : y ≠ 0) :
    0 < W.valuation y :=
  zero_lt_iff.2 ((W.valuation.ne_zero_iff).2 hy)
theorem isValuationLimit_algebraMap (W : ValuationSubring Ω) (c : F) :
    IsValuationLimit F W (algebraMap F Ω c) :=
  fun y hy => ⟨c, by rw [sub_self, map_zero]; exact valuation_pos_of_ne_zero W hy⟩
theorem IsValuationLimit.exists_lt₂ {W : ValuationSubring Ω} {z : Ω}
    (hz : IsValuationLimit F W z) {y₁ y₂ : Ω} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    ∃ c : F, W.valuation (z - algebraMap F Ω c) < W.valuation y₁ ∧
      W.valuation (z - algebraMap F Ω c) < W.valuation y₂ := by
  rcases le_total (W.valuation y₁) (W.valuation y₂) with h | h
  · obtain ⟨c, hc⟩ := hz y₁ hy₁
    exact ⟨c, hc, hc.trans_le h⟩
  · obtain ⟨c, hc⟩ := hz y₂ hy₂
    exact ⟨c, hc.trans_le h, hc⟩
theorem valuation_algebraMap_eq_of_lt {W : ValuationSubring Ω} {z : Ω} {c : F}
    (h : W.valuation (z - algebraMap F Ω c) < W.valuation z) :
    W.valuation (algebraMap F Ω c) = W.valuation z := by
  have e : algebraMap F Ω c = z - (z - algebraMap F Ω c) := by ring
  rw [e, Valuation.map_sub_eq_of_lt_left _ h]
theorem IsValuationLimit.add {W : ValuationSubring Ω} {z₁ z₂ : Ω}
    (h₁ : IsValuationLimit F W z₁) (h₂ : IsValuationLimit F W z₂) :
    IsValuationLimit F W (z₁ + z₂) := by
  intro y hy
  obtain ⟨c₁, hc₁⟩ := h₁ y hy
  obtain ⟨c₂, hc₂⟩ := h₂ y hy
  refine ⟨c₁ + c₂, ?_⟩
  have e : z₁ + z₂ - algebraMap F Ω (c₁ + c₂) =
      (z₁ - algebraMap F Ω c₁) + (z₂ - algebraMap F Ω c₂) := by
    rw [map_add]
    ring
  rw [e]
  exact Valuation.map_add_lt _ hc₁ hc₂
theorem IsValuationLimit.mul {W : ValuationSubring Ω} {z₁ z₂ : Ω}
    (h₁ : IsValuationLimit F W z₁) (h₂ : IsValuationLimit F W z₂) :
    IsValuationLimit F W (z₁ * z₂) := by
  by_cases hz₁ : z₁ = 0
  · rw [hz₁, zero_mul, ← map_zero (algebraMap F Ω)]
    exact isValuationLimit_algebraMap W 0
  by_cases hz₂ : z₂ = 0
  · rw [hz₂, mul_zero, ← map_zero (algebraMap F Ω)]
    exact isValuationLimit_algebraMap W 0
  intro y hy
  obtain ⟨c₂, hc₂, hc₂'⟩ := h₂.exists_lt₂ hz₂ (div_ne_zero hy hz₁)
  obtain ⟨c₁, hc₁⟩ := h₁ (y / z₂) (div_ne_zero hy hz₂)
  have hvc₂ := valuation_algebraMap_eq_of_lt hc₂
  refine ⟨c₁ * c₂, ?_⟩
  have e : z₁ * z₂ - algebraMap F Ω (c₁ * c₂) =
      z₁ * (z₂ - algebraMap F Ω c₂) + algebraMap F Ω c₂ * (z₁ - algebraMap F Ω c₁) := by
    rw [map_mul]
    ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul]
    calc W.valuation z₁ * W.valuation (z₂ - algebraMap F Ω c₂)
        < W.valuation z₁ * W.valuation (y / z₁) :=
          mul_lt_mul_of_pos_left hc₂' (valuation_pos_of_ne_zero W hz₁)
      _ = W.valuation y := by
          rw [← map_mul]
          congr 1
          field_simp
  · rw [map_mul, hvc₂]
    calc W.valuation z₂ * W.valuation (z₁ - algebraMap F Ω c₁)
        < W.valuation z₂ * W.valuation (y / z₂) :=
          mul_lt_mul_of_pos_left hc₁ (valuation_pos_of_ne_zero W hz₂)
      _ = W.valuation y := by
          rw [← map_mul]
          congr 1
          field_simp
theorem IsValuationLimit.inv {W : ValuationSubring Ω} {z : Ω} (h : IsValuationLimit F W z) :
    IsValuationLimit F W z⁻¹ := by
  by_cases hz : z = 0
  · rw [hz, inv_zero, ← map_zero (algebraMap F Ω)]
    exact isValuationLimit_algebraMap W 0
  intro y hy
  obtain ⟨c, hc, hc'⟩ := h.exists_lt₂ hz (mul_ne_zero hy (mul_ne_zero hz hz))
  have hvc := valuation_algebraMap_eq_of_lt hc
  have hc0 : algebraMap F Ω c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hvc
    exact hz ((W.valuation.zero_iff).1 hvc.symm)
  refine ⟨c⁻¹, ?_⟩
  have h1 : W.valuation (z⁻¹ - algebraMap F Ω c⁻¹) * W.valuation (z * z) =
      W.valuation (z - algebraMap F Ω c) := by
    have h2 : W.valuation (z * z) = W.valuation (z * algebraMap F Ω c) := by
      rw [map_mul, map_mul, hvc]
    rw [h2, ← map_mul, ← Valuation.map_neg W.valuation (z - algebraMap F Ω c)]
    congr 1
    rw [map_inv₀]
    field_simp
    ring
  have hlt : W.valuation (z - algebraMap F Ω c) < W.valuation y * W.valuation (z * z) := by
    rw [← map_mul]
    exact hc'
  rw [← h1] at hlt
  exact lt_of_mul_lt_mul_right hlt zero_le
variable (F) in
def valuationClosure (W : ValuationSubring Ω) : IntermediateField F Ω where
  carrier := {z | IsValuationLimit F W z}
  mul_mem' h₁ h₂ := IsValuationLimit.mul h₁ h₂
  one_mem' := by
    have := isValuationLimit_algebraMap (F := F) W 1
    rwa [map_one] at this
  add_mem' h₁ h₂ := IsValuationLimit.add h₁ h₂
  zero_mem' := by
    have := isValuationLimit_algebraMap (F := F) W 0
    rwa [map_zero] at this
  algebraMap_mem' c := isValuationLimit_algebraMap W c
  inv_mem' _ h := IsValuationLimit.inv h
end Closure
section Hensel
variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω]
theorem henselianLocalRing_valuationClosure (W : ValuationSubring Ω)
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y) :
    HenselianLocalRing (W.comap (algebraMap (valuationClosure F W) Ω)) := by
  set C := valuationClosure F W with hC
  exact
  { (inferInstance : IsLocalRing (W.comap (algebraMap C Ω))) with
    is_henselian := by
      intro g hg a₀ h₁ h₂
      set φ : W.comap (algebraMap C Ω) →+* Ω :=
        (algebraMap C Ω).comp (algebraMap (W.comap (algebraMap C Ω)) C) with hφ
      have hφW : ∀ a : W.comap (algebraMap C Ω), φ a ∈ W := fun a => a.2
      have hlt : ∀ a : W.comap (algebraMap C Ω),
          a ∈ maximalIdeal (W.comap (algebraMap C Ω)) ↔ W.valuation (φ a) < 1 := fun a => by
        rw [ValuationSubring.valuation_lt_one_iff, valuation_comap_lt_one_iff]
        rfl
      have heq : ∀ a : W.comap (algebraMap C Ω), IsUnit a ↔ W.valuation (φ a) = 1 := fun a => by
        rw [ValuationSubring.valuation_eq_one_iff, valuation_comap_eq_one_iff]
        rfl
      set G := g.map φ with hG
      have hGev : ∀ (P : (W.comap (algebraMap C Ω))[X]) (a : W.comap (algebraMap C Ω)),
          (P.map φ).eval (φ a) = φ (P.eval a) := fun P a => by
        rw [eval_map, eval₂_at_apply]
      have hGc : ∀ i, G.coeff i ∈ W := fun i => by rw [hG, coeff_map]; exact hφW _
      have hdGc : ∀ i, (derivative G).coeff i ∈ W := fun i => by
        rw [coeff_derivative]
        exact mul_mem (hGc _) (add_mem (natCast_mem W i) (one_mem W))
      have hGm : G.Monic := hg.map φ
      obtain ⟨α, hαr, hαlt⟩ : ∃ α ∈ G.roots, W.valuation (φ a₀ - α) < 1 := by
        by_contra hcon
        push Not at hcon
        have h1 : 1 ≤ W.valuation (G.eval (φ a₀)) := by
          rw [(IsAlgClosed.splits G).eval_eq_prod_roots_of_monic hGm, map_multiset_prod]
          refine Multiset.one_le_prod_of_one_le fun x hx => ?_
          obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
          obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hy
          exact hcon β hβ
        rw [hG, hGev] at h1
        exact absurd h1 (not_le.2 ((hlt _).1 h₁))
      have hα0 : G.eval α = 0 := isRoot_of_mem_roots hαr
      have hαW : α ∈ W := by
        have e : α = φ a₀ - (φ a₀ - α) := by ring
        rw [e]
        exact sub_mem (hφW a₀) ((W.valuation_le_one_iff _).1 hαlt.le)
      have hd₀ : W.valuation ((derivative G).eval (φ a₀)) = 1 := by
        rw [hG, derivative_map, hGev, ← heq]
        exact h₂
      have hdα : W.valuation ((derivative G).eval α) = 1 :=
        valuation_derivative_eval_eq_one W G hGc hαW (hφW a₀) (by rwa [Valuation.map_sub_swap])
          hd₀
      obtain ⟨GW, hGW⟩ := (mem_lifts (f := algebraMap W Ω) G).1
        ((lifts_iff_coeff_lifts G).2 fun n => ⟨⟨_, hGc n⟩, rfl⟩)
      have ev : ∀ (P : W[X]) (c : W),
          algebraMap W Ω (P.eval c) = (P.map (algebraMap W Ω)).eval (algebraMap W Ω c) :=
        fun P c => by rw [eval_map, eval₂_at_apply]
      set gC := g.map (algebraMap (W.comap (algebraMap C Ω)) C) with hgC
      have hGC : ∀ x : C, G.eval (algebraMap C Ω x) = algebraMap C Ω (gC.eval x) := fun x => by
        rw [hG, hgC, hφ, ← Polynomial.map_map, eval_map, eval₂_at_apply]
      have hGC' : ∀ x : C, (derivative G).eval (algebraMap C Ω x) =
          algebraMap C Ω ((derivative gC).eval x) := fun x => by
        rw [hG, hgC, hφ, ← Polynomial.map_map, derivative_map, derivative_map, eval_map, eval₂_at_apply]
      have step : ∀ x : C, W.valuation (algebraMap C Ω x - α) < 1 →
          ∃ x' : C, W.valuation (algebraMap C Ω x' - α) ≤
            W.valuation (algebraMap C Ω x - α) ^ 2 := by
        intro x hx
        set xo := algebraMap C Ω x with hxo
        have hxW : xo ∈ W := by
          have e : xo = (xo - α) + α := by ring
          rw [e]
          exact add_mem ((W.valuation_le_one_iff _).1 hx.le) hαW
        have hdx : W.valuation ((derivative G).eval xo) = 1 :=
          valuation_derivative_eval_eq_one W G hGc hxW hαW hx hdα
        have hd0 : (derivative G).eval xo ≠ 0 := by
          intro h0
          rw [h0, map_zero] at hdx
          exact zero_ne_one hdx
        refine ⟨x - gC.eval x / (derivative gC).eval x, ?_⟩
        rw [map_sub (algebraMap C Ω), map_div₀ (algebraMap C Ω), ← hGC, ← hGC']
        have hdW : α - xo ∈ W := sub_mem hαW hxW
        obtain ⟨k, hk⟩ := binomExpansion GW ⟨xo, hxW⟩ ⟨α - xo, hdW⟩
        have hk' := congrArg (algebraMap W Ω) hk
        simp only [map_add, map_mul, map_pow, ev] at hk'
        rw [← derivative_map, hGW] at hk'
        have hx1 : algebraMap W Ω ⟨xo, hxW⟩ = xo := rfl
        have hd1 : algebraMap W Ω ⟨α - xo, hdW⟩ = α - xo := rfl
        rw [hx1, hd1, add_sub_cancel, hα0] at hk'
        have e : xo - G.eval xo / (derivative G).eval xo - α =
            algebraMap W Ω k * (α - xo) ^ 2 / (derivative G).eval xo := by
          rw [eq_div_iff hd0, sub_mul, sub_mul, div_mul_cancel₀ _ hd0]
          linear_combination hk'
        rw [e, map_div₀, hdx, div_one, map_mul, map_pow, Valuation.map_sub_swap W.valuation α xo]
        exact mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 k.2)
      set ε := W.valuation (φ a₀ - α) with hε
      have hεn : ∀ n : ℕ, ε ^ (n + 1) ≤ ε := fun n => by
        have := pow_le_pow_right_of_le_one' hαlt.le (Nat.le_add_left 1 n)
        rwa [pow_one] at this
      have iter : ∀ n : ℕ, ∃ x : C, W.valuation (algebraMap C Ω x - α) ≤ ε ^ (n + 1) := by
        intro n
        induction n with
        | zero => exact ⟨algebraMap _ C a₀, by rw [zero_add, pow_one]; rfl⟩
        | succ n ih =>
          obtain ⟨x, hx⟩ := ih
          have hx1 : W.valuation (algebraMap C Ω x - α) < 1 := ((hx.trans (hεn n)).trans_lt hαlt)
          obtain ⟨x', hx'⟩ := step x hx1
          refine ⟨x', hx'.trans ?_⟩
          rw [pow_two, pow_succ ε (n + 1)]
          exact mul_le_mul' hx (hx.trans (hεn n))
      have hαC : α ∈ C := by
        intro y hy
        obtain ⟨n, hn⟩ := harch (φ a₀ - α) y hαlt hy
        obtain ⟨x, hx⟩ := iter n
        have hxy : W.valuation (algebraMap C Ω x - α) < W.valuation y :=
          hx.trans_lt ((pow_le_pow_right_of_le_one' hαlt.le (Nat.le_succ n)).trans_lt hn)
        have hxC : IsValuationLimit F W (algebraMap C Ω x) := x.2
        obtain ⟨c, hc⟩ := hxC y hy
        refine ⟨c, ?_⟩
        have e : α - algebraMap F Ω c =
            (algebraMap C Ω x - algebraMap F Ω c) - (algebraMap C Ω x - α) := by ring
        rw [e]
        exact (Valuation.map_sub _ _ _).trans_lt (max_lt hc hxy)
      have hαA : (⟨α, hαC⟩ : C) ∈ W.comap (algebraMap C Ω) := hαW
      refine ⟨⟨⟨α, hαC⟩, hαA⟩, ?_, ?_⟩
      · have h0 : φ (g.eval ⟨⟨α, hαC⟩, hαA⟩) = 0 := by
          rw [← hGev, ← hG]
          exact hα0
        have hinj : Function.Injective φ :=
          (algebraMap C Ω).injective.comp Subtype.val_injective
        exact (map_eq_zero_iff φ hinj).1 h0
      · rw [hlt, map_sub]
        change W.valuation (α - φ a₀) < 1
        rw [Valuation.map_sub_swap]
        exact hαlt }
theorem henselizationOver_le_valuationClosure (W : ValuationSubring Ω)
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y) :
    henselizationOver (F := F) W ≤ valuationClosure F W := by
  have := henselianLocalRing_valuationClosure (F := F) W harch
  exact henselizationOver_le W (valuationClosure F W)
theorem exists_valuation_sub_lt_of_mem_henselization {k : Type*} [Field k] [Algebra k Ω]
    (W : ValuationSubring Ω)
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (F : IntermediateField k Ω) {z y : Ω} (hz : z ∈ henselization W.valuation F) (hy : y ≠ 0) :
    ∃ c ∈ F, W.valuation (z - c) < W.valuation y := by
  have hz' : z ∈ henselizationOver (F := F) W := by
    have h := hz
    rwa [henselization, IntermediateField.mem_restrictScalars,
      ValuationSubring.valuationSubring_valuation] at h
  obtain ⟨c, hc⟩ := henselizationOver_le_valuationClosure (F := F) W harch hz' y hy
  exact ⟨c, c.2, hc⟩
end Hensel
end Singularity
end

-- Singularity.Valuation.T2CharZeroMaximal
section
open IntermediateField Polynomial
namespace Singularity
section General
variable {Ω : Type*} [Field Ω]
theorem mem_of_isImmediateWithin_of_charZero [CharZero Ω] (W : ValuationSubring Ω)
    (K : Subfield Ω) [HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap K Ω))]
    (hval : ∀ n : ℕ, n ≠ 0 → W.valuation (n : Ω) = 1) {β : Ω} (hint : IsIntegral K β)
    (hsp : ((minpoly K β).map (algebraMap K Ω)).Splits)
    (hβ : IsImmediateWithin W K (K⟮β⟯ : Set Ω)) : β ∈ K := by
  have : CharZero K := (algebraMap K Ω).charZero
  have hsep : IsSeparable K β := (minpoly.irreducible hint).separable
  set f := minpoly K β with hf
  set n := f.natDegree with hndef
  have hn0 : n ≠ 0 := (minpoly.natDegree_pos hint).ne'
  have hmon : f.Monic := minpoly.monic hint
  have hcard : (f.map (algebraMap K Ω)).roots.card = n := by
    rw [← hsp.natDegree_eq_card_roots, natDegree_map]
  have hsum : algebraMap K Ω f.nextCoeff = -(f.map (algebraMap K Ω)).roots.sum := by
    rw [← nextCoeff_map (algebraMap K Ω).injective]
    exact hsp.nextCoeff_eq_neg_sum_roots_of_monic (hmon.map _)
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn0
  set b : K := -f.nextCoeff / n with hb
  have hkey : (n : Ω) * (β - algebraMap K Ω b) =
      ((f.map (algebraMap K Ω)).roots.map fun r => β - r).sum := by
    have hnΩ : (n : Ω) ≠ 0 := Nat.cast_ne_zero.2 hn0
    have hroots : (f.map (algebraMap K Ω)).roots.sum = -algebraMap K Ω f.nextCoeff := by
      rw [hsum, neg_neg]
    rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, hcard, nsmul_eq_mul,
      Multiset.map_id', hroots, hb, map_div₀, map_neg, map_natCast, mul_sub]
    congr 1
    field_simp
  have hconj : ∀ r ∈ (f.map (algebraMap K Ω)).roots, ∀ a : K,
      W.valuation (r - algebraMap K Ω a) = W.valuation (β - algebraMap K Ω a) := by
    intro r hr a
    have hr' : aeval r f = 0 := by
      rw [mem_roots (hmon.map _).ne_zero, IsRoot, eval_map_algebraMap] at hr
      exact hr
    have h := valuation_aeval_eq_of_isConjRoot W.valuation hsep hsp
      (isConjRoot_of_aeval_eq_zero hint hr') (X - C a)
    simpa using h
  have hle : ∀ a : K, W.valuation (β - algebraMap K Ω b) ≤ W.valuation (β - algebraMap K Ω a) := by
    intro a
    have h1 : W.valuation ((n : Ω) * (β - algebraMap K Ω b)) =
        W.valuation (β - algebraMap K Ω b) := by
      rw [map_mul, hval n hn0, one_mul]
    rw [← h1, hkey]
    refine valuation_multiset_sum_le W.valuation fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    have hsub : β - r = (β - algebraMap K Ω a) - (r - algebraMap K Ω a) := by ring
    rw [hsub]
    exact (Valuation.map_sub _ _ _).trans (by rw [hconj r hr a, max_self])
  by_contra hβK
  have hz0 : β - algebraMap K Ω b ≠ 0 := by
    intro h
    apply hβK
    rw [sub_eq_zero.1 h]
    exact b.2
  have hzmem : β - algebraMap K Ω b ∈ (K⟮β⟯ : Set Ω) :=
    sub_mem (mem_adjoin_simple_self K β) (IntermediateField.algebraMap_mem _ b)
  obtain ⟨a, ha, hlt⟩ := hβ _ hzmem hz0
  have h2 := hle (b + ⟨a, ha⟩)
  rw [map_add] at h2
  have h3 : β - (algebraMap K Ω b + algebraMap K Ω ⟨a, ha⟩) = β - algebraMap K Ω b - a := by
    rw [sub_add_eq_sub_sub]
    rfl
  rw [h3] at h2
  exact not_lt_of_ge h2 hlt
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem isAlgebraicallyMaximalWithin_of_charZero [IsAlgClosed Ω] [CharZero Ω]
    (W : ValuationSubring Ω) (K : Subfield Ω)
    [HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap K Ω))]
    (hval : ∀ n : ℕ, n ≠ 0 → W.valuation (n : Ω) = 1) : IsAlgebraicallyMaximalWithin W K :=
  fun _ hα himm =>
    mem_of_isImmediateWithin_of_charZero W K hval hα.isIntegral (IsAlgClosed.splits _) himm
theorem valuation_natCast_eq_one_of_charZero {k : Type*} [Field k] [CharZero k] [Algebra k Ω]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation Ω Γ₀)
    (hk : ∀ c : k, c ≠ 0 → v (algebraMap k Ω c) = 1) (n : ℕ) (hn : n ≠ 0) : v (n : Ω) = 1 := by
  rw [← map_natCast (algebraMap k Ω)]
  exact hk _ (Nat.cast_ne_zero.2 hn)
end General
end Singularity
end

-- Singularity.Valuation.T3MonomialBaseDefectless
section
open IntermediateField
namespace Singularity
namespace T3MonomialBaseDefectless
open T1DescentAssembly T3QuotedInputs UnionLevels MonomialFiniteExtAlgMax
universe u
section Defectless
variable {k Ω : Type*} [Field k] [IsAlgClosed k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
  {W : ValuationSubring Ω}
omit [IsAlgClosed k] [IsAlgClosed Ω] in
theorem exists_sub_lt_one (hres : ∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1)
    (K : IntermediateField k Ω) (y : Ω) (hy : W.valuation y = 1) :
    ∃ c ∈ (henselization W.valuation K).toSubfield, W.valuation (y - c) < 1 := by
  obtain ⟨c, hc⟩ := hres y ((W.valuation_le_one_iff y).1 hy.le)
  exact ⟨algebraMap k Ω c, (henselization W.valuation K).algebraMap_mem c, hc⟩
theorem isDefectlessIn_of_mulArchimedean (p : ℕ) [Fact p.Prime] [CharP k p]
    [MulArchimedean W.ValueGroupˣ] (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1) {m : ℕ}
    {z : Fin m → Ω} (hz0 : ∀ i, z i ≠ 0) (hfree : HasFreeValues W z) :
    IsDefectlessIn W (henselization W.valuation (adjoin k (Set.range z))).toSubfield := by
  have := henselianLocalRing_henselization (W := W) (adjoin k (Set.range z))
  exact DefectlessOfAlgMaxFinite.isDefectlessIn_of_isAlgebraicallyMaximalIn W
    (exists_sub_lt_one hres _) fun _ hHF hfin =>
      isAlgebraicallyMaximalIn_of_le_henselization p hk hres hz0 hfree hHF hfin
omit [IsAlgClosed k] in
theorem isDefectlessIn_of_charZero [CharZero k]
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1) (K : IntermediateField k Ω) :
    IsDefectlessIn W (henselization W.valuation K).toSubfield := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have := henselianLocalRing_henselization (W := W) K
  refine DefectlessOfAlgMaxFinite.isDefectlessIn_of_isAlgebraicallyMaximalIn W
    (exists_sub_lt_one hres K) fun F hHF hfin => ?_
  have : HenselianLocalRing (W.comap (algebraMap F Ω)) :=
    DefectlessOfAlgMaxFinite.henselianLocalRing_of_le W hHF hfin
  have : HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap F Ω)) := by
    rw [ValuationSubring.valuationSubring_valuation]
    infer_instance
  exact isAlgebraicallyMaximalIn_of_isAlgebraicallyMaximalWithin W F
    (isAlgebraicallyMaximalWithin_of_charZero W F (valuation_natCast_eq_one_of_charZero _ hk))
end Defectless
theorem abhyankarDefectless_of_mulArchimedean (k Ω : Type u) [Field k] [IsAlgClosed k] [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] (W : ValuationSubring Ω) [MulArchimedean W.ValueGroupˣ]
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1) (m : ℕ) (z : Fin m → Ω)
    (hz0 : ∀ i, z i ≠ 0) (hfree : HasFreeValues W z) :
    IsDefectlessIn W (henselization W.valuation (adjoin k (Set.range z))).toSubfield := by
  have hc := ringChar.charP k
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | hp
  · have : Fact (ringChar k).Prime := ⟨hp⟩
    exact isDefectlessIn_of_mulArchimedean (ringChar k) hk hres hz0 hfree
  · rw [hp] at hc
    have := CharP.charP_to_charZero k
    exact isDefectlessIn_of_charZero hk hres _
end T3MonomialBaseDefectless
end Singularity
end

-- Singularity.Valuation.T3RankOneDefectless
section
open Polynomial IntermediateField
open scoped NNReal
namespace Singularity
namespace T3RankOneDefectless
open T1DescentAssembly T3QuotedInputs
universe u
section Defectless
theorem abhyankarDefectlessRankOne_holds : AbhyankarDefectlessRankOne.{u} := by
  intro k Ω _ _ _ _ _ W hW hk hres m z hz0 hfree
  have := hW
  exact T3MonomialBaseDefectless.abhyankarDefectless_of_mulArchimedean k Ω W hk hres m z hz0
    hfree
theorem knafKuhlmannTrivialBaseRankOne_holds : KnafKuhlmannTrivialBaseRankOne.{u} :=
  T3KnafKuhlmannFromStability.knafKuhlmannTrivialBaseRankOne_of_abhyankarDefectlessRankOne
    abhyankarDefectlessRankOne_holds
end Defectless
end T3RankOneDefectless
end Singularity
end

open scoped NNReal
open IntermediateField Singularity
namespace LUFree
universe u

theorem mulArchimedean_valuationSubring {K : Type*} [Field K] (v : Valuation K ℝ≥0) :
    MulArchimedean v.valuationSubring.ValueGroupˣ := by
  have he := Valuation.isEquiv_valuation_valuationSubring v
  refine ⟨fun g h hh => ?_⟩
  obtain ⟨a, ha⟩ := v.valuationSubring.valuation_surjective (g : v.valuationSubring.ValueGroup)
  obtain ⟨b, hb⟩ := v.valuationSubring.valuation_surjective (h : v.valuationSubring.ValueGroup)
  have hb1 : v 1 < v b := by
    rw [he.lt_iff_lt, map_one, hb, ← Units.val_one, Units.val_lt_val]
    exact hh
  rw [map_one] at hb1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (v a) hb1
  have hle : v a ≤ v (b ^ n) := by
    rw [map_pow]
    exact hn.le
  rw [he.le_iff_le, map_pow, ha, hb, ← Units.val_pow_eq_pow_val, Units.val_le_val] at hle
  exact ⟨n, hle⟩
lemma dense_free (k Ω : Type u) [Field k] [IsAlgClosed k] [Field Ω] [IsAlgClosed Ω]
    [Algebra k Ω] (v : Valuation Ω ℝ≥0)
    (hk : ∀ c : k, c ≠ 0 → v (algebraMap k Ω c) = 1)
    (hr : ∀ a, v a ≤ 1 → ∃ c : k, v (a - algebraMap k Ω c) < 1)
    (F : IntermediateField k Ω) (n : ℕ) (hf : F.FG) (ht : Algebra.trdeg k F = n)
    (z : Fin n → Ω) (hz : ∀ i, z i ∈ F) (hz0 : ∀ i, z i ≠ 0)
    (hfree : ∀ a : Fin n → ℤ, v (∏ i, z i ^ a i) = 1 → a = 0) :
    ∃ x : Fin n → Ω, (∀ i, x i ≠ 0) ∧
      (∀ a : Fin n → ℤ, v (∏ i, x i ^ a i) = 1 → a = 0) ∧
      ∀ s ∈ F, ∀ y : Ω, y ≠ 0 →
        ∃ b ∈ adjoin k (Set.range x), v (s - b) < v y := by
  let W := v.valuationSubring
  have he : v.IsEquiv W.valuation := Valuation.isEquiv_valuation_valuationSubring v
  have heq {a : Ω} : v a = 1 ↔ W.valuation a = 1 := Valuation.isEquiv_iff_val_eq_one.mp he
  have hlt {a : Ω} : v a < 1 ↔ W.valuation a < 1 := Valuation.isEquiv_iff_val_lt_one.mp he
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 →
      ∃ N : ℕ, W.valuation e ^ N < W.valuation y := by
    intro e y he' hy
    obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.mpr ((v.ne_zero_iff).mpr hy))
      (hlt.mpr he')
    refine ⟨N,?_⟩
    rwa [← map_pow, ← he.lt_iff_lt, map_pow]
  obtain ⟨x,_,_,hx,hx',hd⟩ :=
    T3RankOneDefectless.knafKuhlmannTrivialBaseRankOne_holds k Ω W
      (mulArchimedean_valuationSubring v) (fun c h => heq.mp (hk c h))
      (fun a ha => (hr a ha).imp fun _ h => hlt.mp h) F n hf ht
      ⟨z,hz,hz0,fun a ha => hfree a (heq.mpr ha)⟩
  refine ⟨x,hx,fun a ha => hx' a (heq.mp ha),?_⟩
  intro s hs y hy
  obtain ⟨c,hc,h⟩ := exists_valuation_sub_lt_of_mem_henselization W harch _ (hd s hs) hy
  exact ⟨c,hc,he.lt_iff_lt.mpr h⟩
end LUFree
end

section
-- Singularity.Valuation.TaylorDominantIndex
section
open Finset Polynomial
namespace Singularity
variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)
theorem eval_eq_sum_hasseDeriv (f : L[X]) {n : ℕ} (hn : f.natDegree ≤ n) (c x : L) :
    f.eval x = ∑ k ∈ Icc 0 n, (hasseDeriv k f).eval c * (x - c) ^ k := by
  have h : (taylor c f).natDegree < n + 1 := by rw [natDegree_taylor]; omega
  rw [← taylor_eval_sub c, eval_eq_sum_range' h, range_eq_Ico, Ico_add_one_right_eq_Icc]
  simp only [taylor_coeff]
theorem eval_sub_eval_eq_sum_hasseDeriv (f : L[X]) {n : ℕ} (hn : f.natDegree ≤ n) (c x : L) :
    f.eval x - f.eval c = ∑ k ∈ Icc 1 n, (hasseDeriv k f).eval c * (x - c) ^ k := by
  rw [eval_eq_sum_hasseDeriv f hn c x, ← insert_Icc_add_one_left_eq_Icc (Nat.zero_le n),
    sum_insert (by simp)]
  simp
theorem valuation_eval_sub_eval_eq_of_dominant (f : L[X]) (c x : L) {kstar : ℕ}
    (hk : kstar ∈ Icc 1 f.natDegree)
    (hlt : ∀ k ∈ Icc 1 f.natDegree, k ≠ kstar →
      v ((hasseDeriv k f).eval c) * v (x - c) ^ k <
        v ((hasseDeriv kstar f).eval c) * v (x - c) ^ kstar) :
    v (f.eval x - f.eval c) = v ((hasseDeriv kstar f).eval c) * v (x - c) ^ kstar := by
  rw [eval_sub_eval_eq_sum_hasseDeriv f le_rfl c x, v.map_sum_eq_of_lt hk, map_mul, map_pow]
  intro k hk'
  rw [mem_sdiff, mem_singleton] at hk'
  rw [map_mul, map_pow, map_mul, map_pow]
  exact hlt k hk'.1 hk'.2
theorem valuation_natCast_le_one (n : ℕ) : v (n : L) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact v.map_add_le ih (by rw [map_one])
end Singularity
end

-- Singularity.Valuation.T3CompletionDegree
section
open scoped NNReal Topology
open Filter
namespace Singularity
namespace T3CompletionDegree
section Norm
variable {K : Type*} [Field K]
noncomputable abbrev rankLeOne (v : Valuation K ℝ≥0) : v.RankLeOne where
  hom' := MonoidWithZeroHom.ValueGroup₀.embedding
  strictMono' := MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
noncomputable abbrev rankOne (v : Valuation K ℝ≥0) [h : v.IsNontrivial] : v.RankOne :=
  { rankLeOne v, h with }
variable [Valued K ℝ≥0] [(Valued.v : Valuation K ℝ≥0).IsNontrivial]
theorem norm_eq (x : K) :
    letI := rankOne (Valued.v : Valuation K ℝ≥0)
    letI := Valued.toNormedField K ℝ≥0
    ‖x‖ = ((Valued.v x : ℝ≥0) : ℝ) := by
  show ((MonoidWithZeroHom.ValueGroup₀.embedding (Valued.v.restrict x) : ℝ≥0) : ℝ) = _
  rw [Valuation.embedding_restrict]
end Norm
end T3CompletionDegree
end Singularity
end

-- Singularity.Valuation.T3PDegreeAtMostM
section
open scoped NNReal Topology
open Module Singularity.T3CompletionDegree
namespace Singularity
namespace T3PDegreeAtMostM
section Subfield
variable {Ω : Type*} [Field Ω]
def rootSet (M : Subfield Ω) (p : ℕ) : Set Ω :=
  {x | ∃ n : ℕ, x ^ p ^ n ∈ M}
variable [Valued Ω ℝ≥0]
noncomputable def adjoinClosure (L : Subfield Ω) (u : Ω) : Subfield Ω :=
  (Subfield.closure (insert u (L : Set Ω))).topologicalClosure
theorem le_adjoinClosure (L : Subfield Ω) (u : Ω) : L ≤ adjoinClosure L u := fun _ hx =>
  Subfield.le_topologicalClosure _ (Subfield.subset_closure (Set.mem_insert_of_mem u hx))
theorem mem_adjoinClosure (L : Subfield Ω) (u : Ω) : u ∈ adjoinClosure L u :=
  Subfield.le_topologicalClosure _ (Subfield.subset_closure (Set.mem_insert u _))
theorem isClosed_adjoinClosure (L : Subfield Ω) (u : Ω) :
    IsClosed (adjoinClosure L u : Set Ω) :=
  Subfield.isClosed_topologicalClosure _
theorem adjoinClosure_le {L N : Subfield Ω} {u : Ω} (hLN : L ≤ N) (huN : u ∈ N)
    (hN : IsClosed (N : Set Ω)) : adjoinClosure L u ≤ N :=
  Subfield.topologicalClosure_minimal _ (Subfield.closure_le.mpr (Set.insert_subset huN hLN)) hN
variable [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
theorem mem_closure_iff_valuation {s : Set Ω} {x : Ω} :
    x ∈ closure s ↔ ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ s, Valued.v (x - y) < ε := by
  let := rankOne (Valued.v : Valuation Ω ℝ≥0)
  let := Valued.toNormedField Ω ℝ≥0
  refine Metric.mem_closure_iff.trans ⟨fun h ε hε => ?_, fun h ε hε => ?_⟩
  · obtain ⟨y, hy, hd⟩ := h ε (by exact_mod_cast hε)
    refine ⟨y, hy, ?_⟩
    rw [dist_eq_norm, norm_eq] at hd
    exact_mod_cast hd
  · obtain ⟨y, hy, hd⟩ := h ⟨ε, hε.le⟩ hε
    refine ⟨y, hy, ?_⟩
    rw [dist_eq_norm, norm_eq]
    exact_mod_cast hd
variable [CompleteSpace Ω] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]
end Subfield
end T3PDegreeAtMostM
end Singularity
end

-- Singularity.Valuation.T3AxSenTate
section
open scoped NNReal Polynomial
open Polynomial Singularity.T3PDegreeAtMostM
namespace Singularity
namespace T3AxSenTate
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0]
def IsHenselianIn (H : Subfield Ω) : Prop :=
  ∀ x y : Ω, IsIntegral H x → IsConjRoot H x y → Valued.v y = Valued.v x
end T3AxSenTate
end Singularity
end

-- Singularity.Valuation.T3ClosurePDegree
section
open scoped NNReal Polynomial
open Polynomial Module Singularity.T3CompletionDegree Singularity.T3PDegreeAtMostM
  Singularity.T3AxSenTate
namespace Singularity
namespace T3ClosurePDegree
section Valued
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
theorem isHenselianIn_of_isClosed [CompleteSpace Ω] {H : Subfield Ω}
    (hHc : IsClosed (H : Set Ω)) (hHv : ∃ x ∈ H, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1) :
    T3AxSenTate.IsHenselianIn H := by
  classical
  let := rankOne (Valued.v : Valuation Ω ℝ≥0)
  let := Valued.toNormedField Ω ℝ≥0
  have : IsUltrametricDist Ω :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (Valued.isNonarchimedean_norm (L := Ω) (Γ₀ := ℝ≥0))
  obtain ⟨x₀, hx₀, h0, h1⟩ := hHv
  let : NontriviallyNormedField H := NontriviallyNormedField.ofNormNeOne
    ⟨⟨x₀, hx₀⟩, fun h => h0 (by rw [show x₀ = 0 from congrArg Subtype.val h, map_zero]), by
      show ‖x₀‖ ≠ 1
      rw [norm_eq]
      exact_mod_cast h1⟩
  have : IsUltrametricDist H := IsUltrametricDist.subtype _
  have : CompleteSpace H := hHc.completeSpace_coe
  set L := algebraicClosure H Ω with hL
  let f : AbsoluteValue L ℝ :=
    ⟨⟨fun x => ‖x‖, norm_mul⟩, norm_nonneg, fun _ => norm_eq_zero, norm_add_le⟩
  have hf : ∀ c : H, f (algebraMap H L c) = ‖c‖ := fun _ => rfl
  have hmin : ∀ w : L, minpoly H w = minpoly H (w : Ω) := fun w =>
    (minpoly.algebraMap_eq (algebraMap L Ω).injective w).symm
  intro x y hx hxy
  have hy : IsIntegral H y := hxy.isIntegral hx
  have ex : f ⟨x, hx⟩ = spectralNorm H L (⟨x, hx⟩ : L) := spectralNorm_unique_field_norm_ext hf _
  have ey : f ⟨y, hy⟩ = spectralNorm H L (⟨y, hy⟩ : L) := spectralNorm_unique_field_norm_ext hf _
  have hn : ‖y‖ = ‖x‖ := by
    change f ⟨y, hy⟩ = f ⟨x, hx⟩
    rw [ex, ey]
    unfold spectralNorm
    rw [hmin, hmin]
    exact congrArg spectralValue hxy.symm
  rw [norm_eq, norm_eq] at hn
  exact_mod_cast hn
variable [IsAlgClosed Ω] [CompleteSpace Ω] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]
end Valued
end T3ClosurePDegree
end Singularity
end

-- Singularity.Valuation.T3MoveCoordinate
section
open scoped NNReal Polynomial
open Polynomial IntermediateField
namespace Singularity
namespace T3MoveCoordinate
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0]
section Estimate
variable {ρ ε : ℝ≥0}
def Near (ρ ε : ℝ≥0) (x' x : Ω) : Prop :=
  Valued.v (x' - x) * ρ ≤ ε * Valued.v x
theorem near_self (x : Ω) : Near ρ ε x x := by
  simp [Near]
theorem Near.valuation_le (hε : ε < ρ) {x' x : Ω} (h : Near ρ ε x' x) :
    Valued.v (x' - x) ≤ Valued.v x := by
  have hρ : 0 < ρ := lt_of_le_of_lt zero_le hε
  refine le_of_mul_le_mul_right ?_ hρ
  calc Valued.v (x' - x) * ρ ≤ ε * Valued.v x := h
    _ ≤ ρ * Valued.v x := mul_le_mul_of_nonneg_right hε.le zero_le
    _ = Valued.v x * ρ := mul_comm _ _
theorem Near.valuation_lt (hε : ε < ρ) {x' x : Ω} (hx : x ≠ 0) (h : Near ρ ε x' x) :
    Valued.v (x' - x) < Valued.v x := by
  have hx0 : 0 < Valued.v x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  refine lt_of_mul_lt_mul_right ?_ (show (0 : ℝ≥0) ≤ ρ from zero_le)
  calc Valued.v (x' - x) * ρ ≤ ε * Valued.v x := h
    _ < ρ * Valued.v x := mul_lt_mul_of_pos_right hε hx0
    _ = Valued.v x * ρ := mul_comm _ _
theorem Near.valuation_eq (hε : ε < ρ) {x' x : Ω} (hx : x ≠ 0) (h : Near ρ ε x' x) :
    Valued.v x' = Valued.v x := by
  have := Valuation.map_add_eq_of_lt_left (Valued.v : Valuation Ω ℝ≥0) (h.valuation_lt hε hx)
  rwa [add_sub_cancel] at this
theorem Near.mul (hε : ε < ρ) {a' a b' b : Ω} (ha : Near ρ ε a' a) (hb : Near ρ ε b' b) :
    Near ρ ε (a' * b') (a * b) := by
  have hb' : Valued.v b' ≤ Valued.v b := by
    have := Valuation.map_add (Valued.v : Valuation Ω ℝ≥0) (b' - b) b
    rw [sub_add_cancel] at this
    exact this.trans (max_le (hb.valuation_le hε) le_rfl)
  have e : a' * b' - a * b = (a' - a) * b' + a * (b' - b) := by ring
  unfold Near
  rw [e]
  refine (mul_le_mul_of_nonneg_right (Valuation.map_add _ _ _) zero_le).trans ?_
  rw [max_mul_of_nonneg _ _ zero_le]
  refine max_le ?_ ?_
  · rw [map_mul, map_mul, mul_right_comm]
    calc Valued.v (a' - a) * ρ * Valued.v b' ≤ ε * Valued.v a * Valued.v b' :=
          mul_le_mul_of_nonneg_right ha zero_le
      _ ≤ ε * Valued.v a * Valued.v b := mul_le_mul_of_nonneg_left hb' zero_le
      _ = ε * (Valued.v a * Valued.v b) := mul_assoc _ _ _
  · rw [map_mul, map_mul, mul_assoc]
    calc Valued.v a * (Valued.v (b' - b) * ρ) ≤ Valued.v a * (ε * Valued.v b) :=
          mul_le_mul_of_nonneg_left hb zero_le
      _ = ε * (Valued.v a * Valued.v b) := by ring
theorem Near.multiset_prod (hε : ε < ρ) {ι : Type*} (s : Multiset ι) (f' f : ι → Ω)
    (h : ∀ i ∈ s, Near ρ ε (f' i) (f i)) :
    Near ρ ε (s.map f').prod (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => exact near_self _
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
    exact (h a (Multiset.mem_cons_self a s)).mul hε
      (ih fun i hi => h i (Multiset.mem_cons_of_mem hi))
end Estimate
variable [IsAlgClosed Ω] {l : Subfield Ω} {T T' : Ω} {ρ : ℝ≥0}
variable [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
end T3MoveCoordinate
end Singularity
end

-- Singularity.Valuation.T3QuotedInputs
section
open IntermediateField
namespace Singularity
namespace T3QuotedInputs
universe u
section Closure
variable {Ω : Type*} [Field Ω]
def IsLimit (W : ValuationSubring Ω) (A : Set Ω) (y : Ω) : Prop :=
  ∀ z : Ω, z ≠ 0 → ∃ a ∈ A, W.valuation (y - a) < W.valuation z
def IsClosedField (W : ValuationSubring Ω) (A : Subfield Ω) : Prop :=
  ∀ y : Ω, IsLimit W A y → y ∈ A
end Closure
section TypeFour
variable {Ω : Type*} [Field Ω]
def IsAlgApprox (W : ValuationSubring Ω) (k K : Subfield Ω) : Prop :=
  ∀ x ∈ K, x ≠ 0 → ∃ α : Ω, IsAlgebraic k α ∧ W.valuation (x - α) < W.valuation x
def IsTameClosed (W : ValuationSubring Ω) (k : Subfield Ω) : Prop :=
  ∀ x : Ω, IsAlgebraic k x → x ≠ 0 → ∃ c ∈ k, W.valuation (x - c) < W.valuation x
def IsSplitOver (W : ValuationSubring Ω) (k K : Subfield Ω) : Prop :=
  ∀ T ∈ K, ∀ α : Ω, IsAlgebraic k α → ∀ z : Ω, W.valuation (T - α) < W.valuation z →
    ∃ c ∈ k, W.valuation (T - c) < W.valuation z
structure IsOneDimTypeFour (W : ValuationSubring Ω) (k K : Subfield Ω) : Prop where
  le : k ≤ K
  coord : ∃ z ∈ K, ¬ IsLimit W {x | IsAlgebraic k x} z ∧
    ∃ G : Finset Ω,
      (∀ g ∈ G, g ∈ K ∧ ∃ f : Polynomial Ω, f ≠ 0 ∧
        (∀ i, IsLimit W (Subfield.closure (insert z (k : Set Ω))) (f.coeff i)) ∧ f.eval g = 0) ∧
      ∀ y ∈ K, y ∈ Subfield.closure
        ((G : Set Ω) ∪ {x | IsLimit W (Subfield.closure (insert z (k : Set Ω))) x})
  approx : IsAlgApprox W k K
end TypeFour
end T3QuotedInputs
end Singularity
end

-- Singularity.Valuation.T3AnalyticBound
section
open scoped NNReal Polynomial
open Polynomial Singularity.T3CompletionDegree Singularity.T3AxSenTate Singularity.T3ClosurePDegree
namespace Singularity
namespace T3AnalyticBound
section Closure
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
theorem mem_closure_iff_valuation {s : Set Ω} {x : Ω} :
    x ∈ closure s ↔ ∀ ε : ℝ≥0, 0 < ε → ∃ b ∈ s, Valued.v (x - b) < ε := by
  let _ := rankOne (Valued.v : Valuation Ω ℝ≥0)
  let _ : NormedField Ω := Valued.toNormedField Ω ℝ≥0
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε hε
    obtain ⟨b, hb, hd⟩ := h ε (NNReal.coe_pos.mpr hε)
    refine ⟨b, hb, ?_⟩
    rw [dist_eq_norm, norm_eq] at hd
    exact NNReal.coe_lt_coe.mp hd
  · intro h ε hε
    obtain ⟨b, hb, hd⟩ := h ⟨ε, hε.le⟩ (NNReal.coe_pos.mp hε)
    refine ⟨b, hb, ?_⟩
    rw [dist_eq_norm, norm_eq]
    exact NNReal.coe_lt_coe.mpr hd
variable [IsAlgClosed Ω]
end Closure
end T3AnalyticBound
end Singularity
end

-- Singularity.Valuation.T3OneVariableBound
section
open scoped NNReal Polynomial
open Polynomial Singularity.T3CompletionDegree Singularity.T3AxSenTate Singularity.T3ClosurePDegree
namespace Singularity
namespace T3OneVariableBound
section Weighted
variable {Ω : Type*} [Field Ω] (w : Valuation Ω ℝ≥0) (ε : ℝ≥0)
def IsWeightedBounded (h : Polynomial Ω) : Prop :=
  ∀ l : ℕ, w (h.coeff l) * ε ^ l ≤ w (h.coeff 0)
variable {w ε}
theorem isWeightedBounded_C (c : Ω) : IsWeightedBounded w ε (C c) := by
  intro l
  rcases l with _ | l
  · simp
  · simp [coeff_C]
theorem isWeightedBounded_X_add_C {b : Ω} (hb : ε ≤ w b) : IsWeightedBounded w ε (X + C b) := by
  intro l
  rcases l with _ | _ | l
  · simp
  · simpa [coeff_X, coeff_C] using hb
  · simp [coeff_X, coeff_C]
theorem IsWeightedBounded.mul {h h' : Polynomial Ω} (hh : IsWeightedBounded w ε h)
    (hh' : IsWeightedBounded w ε h') : IsWeightedBounded w ε (h * h') := by
  intro l
  rw [mul_coeff_zero, map_mul, coeff_mul]
  rcases eq_or_ne ε 0 with rfl | hε
  · rcases l with _ | l
    · simp only [pow_zero, mul_one]
      refine Valuation.map_sum_le _ fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      obtain ⟨hx1, hx2⟩ : x.1 = 0 ∧ x.2 = 0 := by omega
      rw [map_mul, hx1, hx2]
    · simp
  have hpos : 0 < ε ^ l := pow_pos (pos_iff_ne_zero.2 hε) l
  rw [← le_div_iff₀ hpos]
  refine Valuation.map_sum_le _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [le_div_iff₀ hpos, map_mul, ← hx, pow_add, mul_mul_mul_comm]
  exact mul_le_mul' (hh x.1) (hh' x.2)
variable [IsAlgClosed Ω]
theorem isWeightedBounded_taylor {f : Polynomial Ω} {ζ : Ω} (hε : ∀ a ∈ f.roots, ε ≤ w (ζ - a)) :
    IsWeightedBounded w ε (taylor ζ f) := by
  have key : ∀ s : Multiset Ω, (∀ a ∈ s, ε ≤ w (ζ - a)) →
      IsWeightedBounded w ε (taylor ζ (s.map fun a => X - C a).prod) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro _
      rw [Multiset.map_zero, Multiset.prod_zero, taylor_one]
      exact isWeightedBounded_C 1
    | cons a s ih =>
      intro hs
      rw [Multiset.map_cons, Multiset.prod_cons, taylor_mul]
      have hX : taylor ζ (X - C a) = X + C (ζ - a) := by
        rw [map_sub, taylor_X, taylor_C, C_sub]
        ring
      rw [hX]
      exact (isWeightedBounded_X_add_C (hs a (Multiset.mem_cons_self a s))).mul
        (ih fun b hb => hs b (Multiset.mem_cons_of_mem hb))
  have hf := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := f))
  rw [← hf, taylor_mul, taylor_C]
  exact (isWeightedBounded_C _).mul (key _ hε)
theorem valuation_coeff_taylor_mul_le {f : Polynomial Ω} {ζ : Ω} (hε : ∀ a ∈ f.roots, ε ≤ w (ζ - a))
    (l : ℕ) : w ((taylor ζ f).coeff l) * ε ^ l ≤ w (f.eval ζ) := by
  rw [← taylor_coeff_zero]
  exact isWeightedBounded_taylor hε l
theorem valuation_hasseDeriv_eval_mul_le {f : Polynomial Ω} {ζ : Ω} (hε : ∀ a ∈ f.roots, ε ≤ w (ζ - a))
    (l : ℕ) : w ((hasseDeriv l f).eval ζ) * ε ^ l ≤ w (f.eval ζ) := by
  rw [← taylor_coeff]
  exact valuation_coeff_taylor_mul_le hε l
end Weighted
end T3OneVariableBound
end Singularity
end

-- Singularity.Valuation.T3DistanceBound
section
open scoped NNReal
open MvPolynomial IntermediateField Singularity.T3AxSenTate Singularity.T3ClosurePDegree
  Singularity.T3CompletionDegree
namespace Singularity
namespace T3DistanceBound
section Theorem7215
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [hv : (Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
theorem exists_ne_zero_valuation_le {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ c : Ω, c ≠ 0 ∧ Valued.v c ≤ ε := by
  obtain ⟨x, hx0, hx1⟩ := hv.exists_lt_one
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hx1
  exact ⟨x ^ n, pow_ne_zero _ hx0, by rw [map_pow]; exact hn.le⟩
variable [IsAlgClosed Ω] [CompleteSpace Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]
end Theorem7215
end T3DistanceBound
end Singularity
end

-- Singularity.Valuation.T3BaseChangeHR
section
open IntermediateField
open scoped NNReal
namespace Singularity
namespace T3BaseChangeHR
open T3QuotedInputs T3ClosurePDegree T3CompletionDegree T3AxSenTate
universe u
section Limits
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
theorem isLimit_iff_mem_closure {A : Set Ω} {y : Ω} :
    IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring A y ↔ y ∈ closure A := by
  have he := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)
  rw [T3PDegreeAtMostM.mem_closure_iff_valuation]
  constructor
  · intro h ε hε
    obtain ⟨z, hz0, hz⟩ := T3DistanceBound.exists_ne_zero_valuation_le (Ω := Ω) hε
    obtain ⟨a, haA, ha⟩ := h z hz0
    exact ⟨a, haA, lt_of_lt_of_le (he.lt_iff_lt.2 ha) hz⟩
  · intro h z hz0
    obtain ⟨a, haA, ha⟩ := h _ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz0))
    exact ⟨a, haA, he.lt_iff_lt.1 ha⟩
theorem isClosedField_iff {A : Subfield Ω} :
    IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring A ↔ IsClosed (A : Set Ω) := by
  rw [← closure_subset_iff_isClosed]
  exact ⟨fun h y hy => h y (isLimit_iff_mem_closure.2 hy),
    fun h y hy => h (isLimit_iff_mem_closure.1 hy)⟩
end Limits
end T3BaseChangeHR
end Singularity
end

-- Singularity.Valuation.T3SplitCriterion
section
open scoped NNReal Polynomial
open Polynomial IntermediateField
namespace Singularity
namespace T3SplitCriterion
open T3QuotedInputs T3AxSenTate
section Conj
variable {L : Type*} [Field L] (v : Valuation L ℝ≥0) {F : Type*} [Field F] [Algebra F L]
theorem valuation_sub_le_of_isConjRoot
    (hF : ∀ x y : L, IsIntegral F x → IsConjRoot F x y → v y = v x) {α α' : L}
    (hα : IsIntegral F α) (h : IsConjRoot F α α') (c : F) :
    v (α' - α) ≤ v (α - algebraMap F L c) := by
  have h1 : IsConjRoot F (α - algebraMap F L c) (α' - algebraMap F L c) := h.sub_algebraMap c
  have h2 : v (α' - algebraMap F L c) = v (α - algebraMap F L c) :=
    hF _ _ (hα.sub isIntegral_algebraMap) h1
  calc v (α' - α) = v ((α' - algebraMap F L c) + (algebraMap F L c - α)) := by
        rw [sub_add_sub_cancel]
    _ ≤ max (v (α' - algebraMap F L c)) (v (algebraMap F L c - α)) := Valuation.map_add _ _ _
    _ = v (α - algebraMap F L c) := by rw [h2, Valuation.map_sub_swap v _ α, max_self]
theorem exists_one_lt_mul_lt {δ ε : ℝ≥0} (h : δ < ε) : ∃ l : ℝ≥0, 1 < l ∧ l * δ < ε := by
  rcases eq_or_ne δ 0 with h0 | h0
  · exact ⟨2, one_lt_two, by simpa [h0] using h⟩
  · obtain ⟨m, hδm, hmε⟩ := exists_between h
    refine ⟨m / δ, (one_lt_div (pos_iff_ne_zero.2 h0)).2 hδm, ?_⟩
    rwa [div_mul_cancel₀ _ h0]
end Conj
end T3SplitCriterion
end Singularity
end

-- Singularity.Valuation.T3TameClosedField
section
open scoped NNReal Polynomial
open Polynomial IntermediateField Module
namespace Singularity
namespace T3TameClosedField
open T3QuotedInputs T3AxSenTate
section General
variable {Ω : Type*} [Field Ω]
theorem isAlgApprox_of_le {W : ValuationSubring Ω} {k E L : Subfield Ω} (h : IsAlgApprox W k L)
    (hEL : E ≤ L) : IsAlgApprox W k E :=
  fun x hx => h x (hEL hx)
theorem exists_mem_valuation_multiset_sum_le (v : Valuation Ω ℝ≥0) {s : Multiset Ω} (hs : s ≠ 0) :
    ∃ a ∈ s, v s.sum ≤ v a := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a s ih =>
    rw [Multiset.sum_cons]
    by_cases hs0 : s = 0
    · subst hs0
      exact ⟨a, Multiset.mem_cons_self a 0, by simp⟩
    · obtain ⟨b, hb, hbs⟩ := ih hs0
      rcases le_total (v a) (v b) with hab | hab
      · exact ⟨b, Multiset.mem_cons_of_mem hb, (v.map_add _ _).trans (max_le hab hbs)⟩
      · exact ⟨a, Multiset.mem_cons_self a s, (v.map_add _ _).trans (max_le le_rfl (hbs.trans hab))⟩
end General
section Bridge
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0]
theorem isTameClosed_iff {k : Subfield Ω} :
    IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k ↔
      ∀ x : Ω, IsAlgebraic k x → x ≠ 0 → ∃ c ∈ k, Valued.v (x - c) < Valued.v x := by
  have he := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    exists_congr fun _ => and_congr_right fun _ => he.lt_iff_lt.symm
theorem isAlgApprox_iff {k K : Subfield Ω} :
    IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring k K ↔
      ∀ x ∈ K, x ≠ 0 → ∃ α : Ω, IsAlgebraic k α ∧ Valued.v (x - α) < Valued.v x := by
  have he := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    exists_congr fun _ => and_congr_right fun _ => he.lt_iff_lt.symm
theorem exists_valuation_sub_lt_of_mem {k L : Subfield Ω}
    (hk : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k)
    (hL : IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring k L) {b : Ω} (hb : b ∈ L)
    (hb0 : b ≠ 0) : ∃ c ∈ k, Valued.v (b - c) < Valued.v b := by
  obtain ⟨α, hα, hbα⟩ := isAlgApprox_iff.1 hL b hb hb0
  have hvα : Valued.v α = Valued.v b :=
    Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [map_zero] at hvα
    exact hb0 ((Valuation.zero_iff _).1 hvα.symm)
  obtain ⟨c, hc, hαc⟩ := isTameClosed_iff.1 hk α hα hα0
  refine ⟨c, hc, ?_⟩
  have h : b - c = (b - α) + (α - c) := by ring
  rw [h]
  exact Valuation.map_add_lt _ hbα (hvα ▸ hαc)
end Bridge
section Average
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] (p : ℕ) [hp : Fact p.Prime] [CharP Ω p]
theorem valuation_natCast_eq_one {n : ℕ} (hn : ¬ p ∣ n) : Valued.v (n : Ω) = 1 := by
  have h1 : (n : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have h2 : (n : Ω) ^ (p - 1) = 1 := by
    have := congrArg (ZMod.castHom (dvd_refl p) Ω) (ZMod.pow_card_sub_one_eq_one h1)
    simpa [map_pow, map_natCast] using this
  have h3 : Valued.v (n : Ω) ^ (p - 1) = 1 := by rw [← map_pow, h2, map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (Nat.sub_ne_zero_of_lt hp.out.one_lt)).1 h3
variable [IsAlgClosed Ω]
theorem exists_isConjRoot_valuation_sub_le {K : Subfield Ω} {x : Ω} (hx : IsIntegral K x)
    (hd : ¬ p ∣ (minpoly K x).natDegree) :
    ∃ c ∈ K, ∃ y : Ω, IsConjRoot K x y ∧ Valued.v (x - c) ≤ Valued.v (x - y) := by
  classical
  set f := minpoly K x with hf
  set d := f.natDegree with hdd
  have hmon : (f.map (algebraMap K Ω)).Monic := (minpoly.monic hx).map _
  have hspl : (f.map (algebraMap K Ω)).Splits := IsAlgClosed.splits _
  set s := f.aroots Ω with hs
  have hcard : Multiset.card s = d := by
    rw [hs, aroots_def, splits_iff_card_roots.1 hspl, natDegree_map]
  have hsum : s.sum = -(algebraMap K Ω f.nextCoeff) := by
    rw [← nextCoeff_map (algebraMap K Ω).injective, hspl.nextCoeff_eq_neg_sum_roots_of_monic hmon,
      neg_neg, hs, aroots_def]
  have hd0 : (d : Ω) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff Ω p]
    exact hd
  have hpos : 0 < d := minpoly.natDegree_pos hx
  have hs0 : s ≠ 0 := Multiset.card_pos.1 (hcard ▸ hpos)
  have hc : s.sum / d ∈ K := by
    rw [hsum]
    exact div_mem (neg_mem (f.nextCoeff).2) (natCast_mem K d)
  have hxs : (s.map fun r => x - r).sum = d * x - s.sum := by
    rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, hcard, nsmul_eq_mul,
      Multiset.map_id']
  have hxc : x - s.sum / d = (s.map fun r => x - r).sum / d := by
    rw [hxs]
    field_simp
  obtain ⟨a, ha, hle⟩ := exists_mem_valuation_multiset_sum_le (Valued.v : Valuation Ω ℝ≥0)
    (s := s.map fun r => x - r) (by rwa [Ne, Multiset.map_eq_zero])
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 ha
  refine ⟨s.sum / d, hc, y, isConjRoot_of_aeval_eq_zero hx (mem_aroots.1 hy).2, ?_⟩
  rw [hxc, map_div₀, valuation_natCast_eq_one p hd, div_one]
  exact hle
variable {p}
theorem mem_of_not_dvd_natDegree {K : Subfield Ω}
    (hK : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring K) (hH : T3AxSenTate.IsHenselianIn K)
    {x : Ω} (hx : IsIntegral K x) (hd : ¬ p ∣ (minpoly K x).natDegree) : x ∈ K := by
  by_contra hxK
  obtain ⟨c, hc, y, hy, hle⟩ := exists_isConjRoot_valuation_sub_le p hx hd
  have hxc : x - c ≠ 0 := fun h => hxK (by rwa [sub_eq_zero.1 h])
  have halg : IsAlgebraic K (x - c) :=
    (hx.sub (isIntegral_algebraMap (x := (⟨c, hc⟩ : K)))).isAlgebraic
  obtain ⟨c', hc', hlt⟩ := isTameClosed_iff.1 hK _ halg hxc
  have h1 := T3SplitCriterion.valuation_sub_le_of_isConjRoot Valued.v hH hx hy
    ⟨c + c', add_mem hc hc'⟩
  rw [Valuation.map_sub_swap] at h1
  rw [sub_sub] at hlt
  exact (not_le.2 hlt) (hle.trans h1)
theorem mem_of_aeval_eq_zero_of_natDegree_lt {K : Subfield Ω}
    (hK : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring K) (hH : T3AxSenTate.IsHenselianIn K)
    {f : K[X]} (hf : f ≠ 0) (hfp : f.natDegree < p) {x : Ω} (hx : aeval x f = 0) : x ∈ K := by
  have hxi : IsIntegral K x := IsAlgebraic.isIntegral ⟨f, hf, hx⟩
  refine mem_of_not_dvd_natDegree hK hH hxi fun hdvd => ?_
  have h1 := minpoly.natDegree_pos hxi
  have h2 : (minpoly K x).natDegree ≤ f.natDegree :=
    natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K x hf hx)
  exact Nat.not_dvd_of_pos_of_lt h1 (h2.trans_lt hfp) hdvd
end Average
section Approx
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]
theorem isTameClosed_of_isAlgApprox {k L : Subfield Ω}
    (hk : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k) (hkL : k ≤ L)
    (hL : IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring k L) (hH : T3AxSenTate.IsHenselianIn L) :
    IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring L := by
  classical
  rw [isTameClosed_iff]
  intro x hxa hx0
  have hx : IsIntegral L x := hxa.isIntegral
  set g := minpoly L x with hg
  set n := g.natDegree with hn
  set r := Valued.v x with hr
  have hr0 : r ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  have hrpos : 0 < r := pos_iff_ne_zero.2 hr0
  have hgm : g.Monic := minpoly.monic hx
  set gm := g.map (algebraMap L Ω) with hgmdef
  have hgmm : gm.Monic := hgm.map _
  have hspl : gm.Splits := IsAlgClosed.splits _
  have hroot : ∀ a ∈ gm.roots, Valued.v a = r := fun a ha =>
    hH x a hx (isConjRoot_of_aeval_eq_zero hx (mem_aroots.1 ha).2)
  have hcard : Multiset.card gm.roots = n := by
    rw [splits_iff_card_roots.1 hspl, hgmdef, natDegree_map]
  have heval0 : Valued.v (gm.eval 0) = r ^ n := by
    rw [hspl.eval_eq_prod_roots_of_monic hgmm, map_multiset_prod, Multiset.map_map,
      Multiset.map_congr rfl (g := fun _ => r) fun a ha => by
        simp only [Function.comp_apply, zero_sub, Valuation.map_neg, hroot a ha],
      Multiset.map_const', Multiset.prod_replicate, hcard]
  have hcoef : ∀ l, Valued.v (algebraMap L Ω (g.coeff l)) * r ^ l ≤ r ^ n := fun l => by
    have h := T3OneVariableBound.valuation_coeff_taylor_mul_le (w := (Valued.v : Valuation Ω ℝ≥0))
      (ε := r) (f := gm) (ζ := 0)
      (fun a ha => by rw [zero_sub, Valuation.map_neg, hroot a ha]) l
    rwa [taylor_zero, heval0, coeff_map] at h
  have hchoose : ∀ l : ℕ, ∃ c : k,
      Valued.v (algebraMap k Ω c - algebraMap L Ω (g.coeff l)) * r ^ l < r ^ n := by
    intro l
    by_cases hb : algebraMap L Ω (g.coeff l) = 0
    · refine ⟨0, ?_⟩
      rw [hb, map_zero, sub_zero, map_zero, zero_mul]
      exact pow_pos hrpos n
    · obtain ⟨c, hc, hlt⟩ := exists_valuation_sub_lt_of_mem hk hL (g.coeff l).2 hb
      refine ⟨⟨c, hc⟩, ?_⟩
      calc Valued.v (algebraMap k Ω ⟨c, hc⟩ - algebraMap L Ω (g.coeff l)) * r ^ l
          = Valued.v (algebraMap L Ω (g.coeff l) - c) * r ^ l := by
            rw [Valuation.map_sub_swap]
            rfl
        _ < Valued.v (algebraMap L Ω (g.coeff l)) * r ^ l :=
            mul_lt_mul_of_pos_right hlt (pow_pos hrpos l)
        _ ≤ r ^ n := hcoef l
  choose c hc using hchoose
  set G : k[X] := X ^ n + ∑ i ∈ Finset.range n, C (c i) * X ^ i with hG
  have hGdeg : (∑ i ∈ Finset.range n, C (c i) * X ^ i).degree < (n : WithBot ℕ) := by
    have := degree_sum_fin_lt (fun i : Fin n => c i)
    rwa [Fin.sum_univ_eq_sum_range (fun i => C (c i) * X ^ i) n] at this
  have hGm : G.Monic := monic_X_pow_add hGdeg
  have hGn : G.natDegree = n := by
    rw [hG, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have hgx : x ^ n + ∑ i ∈ Finset.range n, algebraMap L Ω (g.coeff i) * x ^ i = 0 := by
    have h := minpoly.aeval L x
    rw [← hg, hgm.as_sum] at h
    simpa only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C] using h
  have hGx : aeval x G =
      ∑ i ∈ Finset.range n, (algebraMap k Ω (c i) - algebraMap L Ω (g.coeff i)) * x ^ i := by
    have h : aeval x G = x ^ n + ∑ i ∈ Finset.range n, algebraMap k Ω (c i) * x ^ i := by
      simp only [hG, map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C]
    rw [h, Finset.sum_congr rfl fun i _ => sub_mul _ _ _, Finset.sum_sub_distrib]
    linear_combination hgx
  have hlt : Valued.v (aeval x G) < r ^ n := by
    rw [hGx]
    refine Valuation.map_sum_lt _ (pow_ne_zero _ hr0) fun i _ => ?_
    rw [map_mul, map_pow]
    exact hc i
  set Gm := G.map (algebraMap k Ω) with hGmdef
  have hGmm : Gm.Monic := hGm.map _
  have hGsp : Gm.Splits := IsAlgClosed.splits _
  have hGcard : Multiset.card Gm.roots = n := by
    rw [splits_iff_card_roots.1 hGsp, hGmdef, natDegree_map, hGn]
  obtain ⟨γ, hγ, hxγ⟩ : ∃ γ ∈ Gm.roots, Valued.v (x - γ) < r := by
    by_contra! hall
    have h1 : r ^ n ≤ Valued.v (aeval x G) := by
      rw [← eval_map_algebraMap, hGsp.eval_eq_prod_roots_of_monic hGmm, map_multiset_prod,
        Multiset.map_map, ← hGcard,
        ← Multiset.card_map ((Valued.v : Valuation Ω ℝ≥0) ∘ fun γ => x - γ) Gm.roots]
      refine Multiset.pow_card_le_prod fun a ha => ?_
      obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.1 ha
      exact hall γ hγ
    exact (not_lt.2 h1) hlt
  have hγa : IsAlgebraic k γ := ⟨G, hGm.ne_zero, by
    rw [← eval_map_algebraMap]
    exact isRoot_of_mem_roots hγ⟩
  have hvγ : Valued.v γ = r :=
    Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hvγ
    exact hr0 hvγ.symm
  obtain ⟨c₀, hc₀, hγc₀⟩ := isTameClosed_iff.1 hk γ hγa hγ0
  refine ⟨c₀, hkL hc₀, ?_⟩
  have h : x - c₀ = (x - γ) + (γ - c₀) := by ring
  rw [h]
  exact Valuation.map_add_lt _ hxγ (hvγ ▸ hγc₀)
end Approx
section Steps
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω] (p : ℕ) [hp : Fact p.Prime]
  [CharP Ω p]
omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] in
theorem exists_isSeparable_pow {K : Subfield Ω} {x : Ω} (hx : IsIntegral K x) :
    ∃ n : ℕ, IsSeparable K (x ^ p ^ n) := by
  have : CharP K p := Subfield.charP K p
  have : ExpChar K p := ExpChar.prime hp.out
  obtain ⟨g, hg, n, hgn⟩ := (minpoly.irreducible hx).hasSeparableContraction p
  refine ⟨n, hg.of_dvd (minpoly.dvd K _ ?_)⟩
  rw [← expand_aeval, hgn, minpoly.aeval]
omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] in
theorem finrank_adjoin_eq_of_pow_mem {K : Subfield Ω} {y : Ω} (hyK : y ∉ K) (hyp : y ^ p ∈ K) :
    finrank K (IntermediateField.adjoin K {y}) = p := by
  set a : K := ⟨y ^ p, hyp⟩ with ha
  have hirr : Irreducible (X ^ p - C a : K[X]) := by
    refine X_pow_sub_C_irreducible_of_prime hp.out fun b hb => hyK ?_
    have h1 : (b : Ω) ^ p = y ^ p := by
      have := congrArg (fun z : K => (z : Ω)) hb
      simpa [ha] using this
    have h2 : (b : Ω) = y := frobenius_inj Ω p (by rw [frobenius_def, frobenius_def]; exact h1)
    exact h2 ▸ b.2
  have haev : aeval y (X ^ p - C a : K[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have hmon : (X ^ p - C a : K[X]).Monic := monic_X_pow_sub_C a hp.out.ne_zero
  have hmin := minpoly.eq_of_irreducible_of_monic hirr haev hmon
  have hint : IsIntegral K y := IsAlgebraic.isIntegral ⟨_, hmon.ne_zero, haev⟩
  rw [IntermediateField.adjoin.finrank hint, ← hmin, natDegree_X_pow_sub_C]
theorem exists_card_algEquiv_eq_pow {K M : Type*} [Field K] [Field M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (h : ∀ z : M, ¬ p ∣ (minpoly K z).natDegree → z ∈ (⊥ : IntermediateField K M)) :
    ∃ m : ℕ, Nat.card (M ≃ₐ[K] M) = p ^ m := by
  obtain ⟨P⟩ : Nonempty (Sylow p (M ≃ₐ[K] M)) := inferInstance
  set F : IntermediateField K M := IntermediateField.fixedField (P : Subgroup (M ≃ₐ[K] M))
  have h1 : finrank K F * finrank F M = finrank K M := Module.finrank_mul_finrank K F M
  have h2 : finrank F M = Nat.card (P : Subgroup (M ≃ₐ[K] M)) :=
    IntermediateField.finrank_fixedField_eq_card _
  have h3 : Nat.card (M ≃ₐ[K] M) = finrank K M := IsGalois.card_aut_eq_finrank K M
  have h4 := Subgroup.card_mul_index (P : Subgroup (M ≃ₐ[K] M))
  have hFidx : finrank K F = (P : Subgroup (M ≃ₐ[K] M)).index := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := (P : Subgroup (M ≃ₐ[K] M)))) ?_
    rw [← h2, h1, ← h3, ← h4, mul_comm, h2]
  have hFbot : F = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have hdvd : (minpoly K (⟨z, hz⟩ : F)).natDegree ∣ finrank K F :=
      minpoly.degree_dvd (IsIntegral.of_finite K _)
    have hmin : minpoly K z = minpoly K (⟨z, hz⟩ : F) :=
      minpoly.algHom_eq F.val Subtype.val_injective (⟨z, hz⟩ : F)
    refine h z fun hpz => P.not_dvd_index ?_
    rw [← hFidx]
    exact hpz.trans (hmin ▸ hdvd)
  have hidx : (P : Subgroup (M ≃ₐ[K] M)).index = 1 := by
    rw [← hFidx, hFbot, IntermediateField.finrank_bot]
  obtain ⟨m, hPm⟩ := IsPGroup.iff_card.1 P.isPGroup'
  exact ⟨m, by rw [← h4, hidx, mul_one, hPm]⟩
theorem exists_le_finrank_eq_of_card_eq_pow {K M : Type*} [Field K] [Field M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M] {m : ℕ} (hm : Nat.card (M ≃ₐ[K] M) = p ^ m)
    (E₀ : IntermediateField K M) (hE₀ : finrank K E₀ ≠ 1) :
    ∃ E₁ : IntermediateField K M, E₁ ≤ E₀ ∧ finrank K E₁ = p := by
  have h3 : Nat.card (M ≃ₐ[K] M) = finrank K M := IsGalois.card_aut_eq_finrank K M
  have htower : finrank K E₀ * finrank E₀ M = p ^ m := by
    rw [Module.finrank_mul_finrank K E₀ M, ← h3, hm]
  have hH₀ : Nat.card E₀.fixingSubgroup = finrank E₀ M :=
    IsGalois.card_fixingSubgroup_eq_finrank E₀
  obtain ⟨k, hkm, hk⟩ := (Nat.dvd_prime_pow hp.out).1
    (show Nat.card E₀.fixingSubgroup ∣ p ^ m from hH₀ ▸ Dvd.intro_left _ htower)
  have hkm' : k < m := by
    refine lt_of_le_of_ne hkm fun hkm => hE₀ ?_
    rw [← hH₀, hk, hkm] at htower
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos m) (htower.trans (one_mul _).symm)
  have hdvd : p ^ (m - 1) ∣ Nat.card (M ≃ₐ[K] M) := hm ▸ pow_dvd_pow p (Nat.sub_le m 1)
  obtain ⟨H', hH'card, hH₀H'⟩ :=
    Sylow.exists_subgroup_card_pow_prime_le p hdvd E₀.fixingSubgroup hk (by omega)
  refine ⟨IntermediateField.fixedField H', ?_, ?_⟩
  · exact (IntermediateField.fixedField_le hH₀H').trans_eq
      (IsGalois.fixedField_fixingSubgroup E₀)
  · have h1 : finrank K (IntermediateField.fixedField H') *
        finrank (IntermediateField.fixedField H') M = finrank K M :=
      Module.finrank_mul_finrank K _ M
    have h2 : finrank (IntermediateField.fixedField H') M = p ^ (m - 1) := by
      rw [IntermediateField.finrank_fixedField_eq_card, hH'card]
    have h5 : p ^ m = p * p ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [h2, ← h3, hm, h5] at h1
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos _) h1
variable {p}
theorem exists_finrank_eq_of_isSeparable {K : Subfield Ω}
    (hK : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring K)
    (hH : T3AxSenTate.IsHenselianIn K) {y : Ω} (hy : IsSeparable K y) (hyK : y ∉ K) :
    ∃ E : IntermediateField K Ω, E ≤ IntermediateField.adjoin K {y} ∧ finrank K E = p := by
  classical
  have hyi : IsIntegral K y := hy.isIntegral
  set M : IntermediateField K Ω := IntermediateField.adjoin K ((minpoly K y).rootSet Ω) with hM
  have : (minpoly K y).IsSplittingField K M :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional K M := Polynomial.IsSplittingField.finiteDimensional M (minpoly K y)
  have : IsGalois K M := IsGalois.of_separable_splitting_field hy
  obtain ⟨m, hm⟩ := exists_card_algEquiv_eq_pow p (K := K) (M := M) fun z hz => by
    have hmin : minpoly K (z : Ω) = minpoly K z := minpoly.algHom_eq M.val Subtype.val_injective z
    have hzK : (z : Ω) ∈ K := mem_of_not_dvd_natDegree hK hH
      ((IsIntegral.of_finite K z).map M.val) (hmin ▸ hz)
    exact IntermediateField.mem_bot.2 ⟨⟨_, hzK⟩, Subtype.ext rfl⟩
  have hyM : y ∈ M :=
    IntermediateField.subset_adjoin K _ (mem_rootSet.2 ⟨minpoly.ne_zero hyi, minpoly.aeval K y⟩)
  set E₀ : IntermediateField K M := IntermediateField.adjoin K {(⟨y, hyM⟩ : M)} with hE₀
  have hE₀1 : finrank K E₀ ≠ 1 := by
    intro h
    rw [IntermediateField.finrank_eq_one_iff, IntermediateField.adjoin_simple_eq_bot_iff,
      IntermediateField.mem_bot] at h
    obtain ⟨a, ha⟩ := h
    have : (a : Ω) = y := congrArg Subtype.val ha
    exact hyK (this ▸ a.2)
  obtain ⟨E₁, hE₁E₀, hE₁p⟩ := exists_le_finrank_eq_of_card_eq_pow p hm E₀ hE₀1
  have hmap : E₀.map M.val = IntermediateField.adjoin K {y} := by
    rw [hE₀, IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  refine ⟨E₁.map M.val, fun w hw => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := (IntermediateField.mem_map _).1 hw
    rw [← hmap]
    exact (IntermediateField.mem_map _).2 ⟨z, hE₁E₀ hz, rfl⟩
  · rw [← hE₁p]
    exact (IntermediateField.equivMap E₁ M.val).toLinearEquiv.finrank_eq.symm
theorem exists_le_adjoin_finrank_eq {K : Subfield Ω}
    (hK : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring K) (hH : T3AxSenTate.IsHenselianIn K)
    {x : Ω} (hx : IsIntegral K x) (hxK : x ∉ K) :
    ∃ E : IntermediateField K Ω, E ≤ IntermediateField.adjoin K {x} ∧ finrank K E = p := by
  classical
  have hex := exists_isSeparable_pow p hx
  have hmem : ∀ j : ℕ, x ^ p ^ j ∈ IntermediateField.adjoin K {x} := fun j =>
    pow_mem (IntermediateField.mem_adjoin_simple_self K x) _
  have hsep : IsSeparable K (x ^ p ^ Nat.find hex) := Nat.find_spec hex
  by_cases hz : x ^ p ^ Nat.find hex ∈ K
  · have hn0 : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0, pow_zero, pow_one] at hz
      exact hxK hz
    have hyp : (x ^ p ^ (Nat.find hex - 1)) ^ p = x ^ p ^ Nat.find hex := by
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)]
    have hyK : x ^ p ^ (Nat.find hex - 1) ∉ K := by
      intro hy
      have h : IsSeparable K (algebraMap K Ω ⟨_, hy⟩) := isSeparable_algebraMap _
      exact Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hn0) one_pos) h
    exact ⟨_, IntermediateField.adjoin_simple_le_iff.2 (hmem _),
      finrank_adjoin_eq_of_pow_mem p hyK (hyp ▸ hz)⟩
  · obtain ⟨E, hE, hEp⟩ := exists_finrank_eq_of_isSeparable hK hH hsep hz
    exact ⟨E, hE.trans (IntermediateField.adjoin_simple_le_iff.2 (hmem _)), hEp⟩
theorem exists_le_relfinrank_eq {K : Subfield Ω}
    (hK : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring K) (hH : T3AxSenTate.IsHenselianIn K)
    {E : Subfield Ω} (hKE : K ≤ E) (hE : ∀ x ∈ E, IsIntegral K x) (hEK : ¬ E ≤ K) :
    ∃ E₁ : Subfield Ω, K ≤ E₁ ∧ E₁ ≤ E ∧ Subfield.relfinrank K E₁ = p := by
  obtain ⟨x, hxE, hxK⟩ := SetLike.not_le_iff_exists.1 hEK
  obtain ⟨E', hE', hE'p⟩ := exists_le_adjoin_finrank_eq hK hH (hE x hxE) hxK
  have hKE' : K ≤ E'.toSubfield := fun a ha => E'.algebraMap_mem ⟨a, ha⟩
  have hxE' : IntermediateField.adjoin K {x} ≤ Subfield.extendScalars hKE :=
    IntermediateField.adjoin_simple_le_iff.2 hxE
  refine ⟨E'.toSubfield, hKE', fun z hz => hxE' (hE' hz), ?_⟩
  have h : Subfield.extendScalars hKE' = E' := IntermediateField.ext fun _ => Iff.rfl
  rw [Subfield.relfinrank_eq_finrank_of_le hKE', h]
  exact hE'p
end Steps
end T3TameClosedField
end Singularity
end

-- Singularity.Valuation.T3CriticalCoset
section
open scoped NNReal Polynomial Topology
open Polynomial Filter
namespace Singularity
namespace T3CriticalCoset
open T3QuotedInputs T3AxSenTate T3TameClosedField
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0]
def IsCriticalCoset (p : ℕ) (K : Subfield Ω) (a b : Ω) (s : ℝ≥0) : Prop :=
  (∀ c ∈ K, s < Valued.v (c ^ p - a * c + b)) ∧
    ∀ s' : ℝ≥0, s < s' → ∃ c ∈ K, Valued.v (c ^ p - a * c + b) < s'
theorem exists_gt_of_eventually {r : ℝ≥0} {P : ℝ≥0 → Prop} (h : ∀ᶠ t in 𝓝 r, P t) :
    ∃ t, r < t ∧ P t := by
  obtain ⟨t, ht, htr⟩ :=
    ((h.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Ioi r ∈ 𝓝[>] r)).exists
  exact ⟨t, htr, ht⟩
theorem exists_dist {K : Subfield Ω}
    (hK : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring K)
    (hKc : IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring K) {x : Ω}
    (hx : IsAlgebraic K x) (hxK : x ∉ K) :
    ∃ r : ℝ≥0, 0 < r ∧ (∀ c ∈ K, r < Valued.v (x - c)) ∧
      ∀ t : ℝ≥0, r < t → ∃ c ∈ K, Valued.v (x - c) < t := by
  have he := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)
  set r := ⨅ c : K, Valued.v (x - c) with hrdef
  have hle : ∀ c ∈ K, r ≤ Valued.v (x - c) := fun c hc =>
    ciInf_le' (fun c : K => Valued.v (x - c)) ⟨c, hc⟩
  have hinf : ∀ t : ℝ≥0, r < t → ∃ c ∈ K, Valued.v (x - c) < t := fun t ht => by
    obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt ht
    exact ⟨c, c.2, hc⟩
  have hr0 : 0 < r := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    refine hxK (hKc x fun z hz => ?_)
    have hz' : r < Valued.v z := by
      rw [h0]
      exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz)
    obtain ⟨c, hc, hlt⟩ := hinf _ hz'
    exact ⟨c, hc, he.lt_iff_lt.1 hlt⟩
  refine ⟨r, hr0, fun c hc => lt_of_le_of_ne (hle c hc) fun heq => ?_, hinf⟩
  have hxc : x - c ≠ 0 := fun h => hxK (by rwa [sub_eq_zero.1 h])
  have halg : IsAlgebraic K (x - c) :=
    (hx.isIntegral.sub (isIntegral_algebraMap (x := (⟨c, hc⟩ : K)))).isAlgebraic
  obtain ⟨c', hc', hlt⟩ := isTameClosed_iff.1 hK _ halg hxc
  rw [sub_sub, ← heq] at hlt
  exact (not_le.2 hlt) (hle _ (add_mem hc hc'))
theorem valuation_eval_eq_of_lt [IsAlgClosed Ω] (G : Polynomial Ω) {y z : Ω}
    (h : ∀ γ ∈ G.roots, Valued.v (y - z) < Valued.v (y - γ)) :
    Valued.v (G.eval z) = Valued.v (G.eval y) := by
  have hs := IsAlgClosed.splits G
  rw [hs.eval_eq_prod_roots, hs.eval_eq_prod_roots, map_mul, map_mul, map_multiset_prod,
    map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun γ hγ => ?_
  have h1 : z - γ = (y - γ) - (y - z) := by ring
  simp only [Function.comp_apply]
  rw [h1, Valuation.map_sub_eq_of_lt_left _ (h γ hγ)]
variable (p : ℕ) [hp : Fact p.Prime] [CharP Ω p]
theorem isCriticalCoset_of_lt {K : Subfield Ω} {a b α : Ω} {r : ℝ≥0} (hr0 : 0 < r)
    (ha : a = 0 ∨ Valued.v a = r ^ (p - 1)) (hr : ∀ c ∈ K, r < Valued.v (α - c))
    (hinf : ∀ t : ℝ≥0, r < t → ∃ c ∈ K, Valued.v (α - c) < t)
    (hg : Valued.v (α ^ p - a * α + b) < r ^ p) : IsCriticalCoset p K a b (r ^ p) := by
  have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
  have hval : ∀ c ∈ K, Valued.v (c ^ p - a * c + b) = Valued.v (α - c) ^ p := by
    intro c hc
    set d := c - α with hd
    have hvd : Valued.v d = Valued.v (α - c) := by rw [hd, Valuation.map_sub_swap]
    have hrd : r < Valued.v d := hvd ▸ hr c hc
    have hid : c ^ p - a * c + b = (d ^ p - a * d) + (α ^ p - a * α + b) := by
      rw [hd, sub_pow_char]
      ring
    have h1 : Valued.v (a * d) < Valued.v (d ^ p) := by
      rw [map_pow]
      rcases ha with rfl | ha
      · rw [zero_mul, map_zero]
        exact pow_pos (hr0.trans hrd) p
      · rw [map_mul, ha]
        have h2 : r ^ (p - 1) < Valued.v d ^ (p - 1) := pow_lt_pow_left₀ hrd zero_le hp1
        calc r ^ (p - 1) * Valued.v d < Valued.v d ^ (p - 1) * Valued.v d :=
              mul_lt_mul_of_pos_right h2 (hr0.trans hrd)
          _ = Valued.v d ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
    have h3 : Valued.v (d ^ p - a * d) = Valued.v d ^ p := by
      rw [Valuation.map_sub_eq_of_lt_left _ h1, map_pow]
    have h4 : Valued.v (α ^ p - a * α + b) < Valued.v (d ^ p - a * d) := by
      rw [h3]
      exact hg.trans (pow_lt_pow_left₀ hrd zero_le hp.out.ne_zero)
    rw [hid, Valuation.map_add_eq_of_lt_left _ h4, h3, hvd]
  refine ⟨fun c hc => ?_, fun s' hs' => ?_⟩
  · rw [hval c hc]
    exact pow_lt_pow_left₀ (hr c hc) zero_le hp.out.ne_zero
  · have hev : ∀ᶠ t in 𝓝 r, t ^ p < s' :=
      (continuous_pow p).continuousAt.eventually_lt continuousAt_const hs'
    obtain ⟨t, hrt, hts⟩ := exists_gt_of_eventually hev
    obtain ⟨c, hc, hct⟩ := hinf t hrt
    refine ⟨c, hc, ?_⟩
    rw [hval c hc]
    exact (pow_lt_pow_left₀ hct zero_le hp.out.ne_zero).trans hts
omit [Valued Ω ℝ≥0] hp [CharP Ω p] in
theorem normalize_eq {a b u : Ω} (hu0 : u ≠ 0) (hau : a * u = u ^ p) (c : Ω) :
    (u * c) ^ p - a * (u * c) + b = u ^ p * (c ^ p - 1 * c + b / u ^ p) := by
  have h : a * (u * c) = u ^ p * c := by rw [← hau]; ring
  rw [mul_add, mul_sub, mul_div_cancel₀ _ (pow_ne_zero _ hu0), mul_pow, h]
  ring
omit hp [CharP Ω p] in
theorem isCriticalCoset_normalize {K : Subfield Ω} {a b u : Ω} {s : ℝ≥0} (hu : u ∈ K)
    (hu0 : u ≠ 0) (hau : a * u = u ^ p) (h : IsCriticalCoset p K a b s) :
    IsCriticalCoset p K 1 (b / u ^ p) (s / Valued.v u ^ p) := by
  have hvu : 0 < Valued.v u ^ p :=
    pow_pos (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu0)) p
  have hval : ∀ c : Ω, Valued.v ((u * c) ^ p - a * (u * c) + b) =
      Valued.v u ^ p * Valued.v (c ^ p - 1 * c + b / u ^ p) := fun c => by
    rw [normalize_eq p hu0 hau c, map_mul, map_pow]
  refine ⟨fun c hc => ?_, fun s' hs' => ?_⟩
  · have h1 := h.1 (u * c) (mul_mem hu hc)
    rw [hval c] at h1
    rw [div_lt_iff₀ hvu, mul_comm]
    exact h1
  · have hs'' : s < s' * Valued.v u ^ p := by rwa [← div_lt_iff₀ hvu]
    obtain ⟨c₀, hc₀, hlt⟩ := h.2 _ hs''
    refine ⟨c₀ / u, div_mem hc₀ hu, ?_⟩
    have h1 := hval (c₀ / u)
    rw [mul_div_cancel₀ _ hu0] at h1
    rw [h1, mul_comm] at hlt
    exact lt_of_mul_lt_mul_right hlt zero_le
omit hp [CharP Ω p] in
theorem valuation_normalize {a b u : Ω} (hu0 : u ≠ 0) (hau : a * u = u ^ p) (α : Ω) :
    Valued.v ((α / u) ^ p - 1 * (α / u) + b / u ^ p) =
      Valued.v (α ^ p - a * α + b) / Valued.v u ^ p := by
  have hvu : Valued.v u ^ p ≠ 0 :=
    pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hu0)
  have h := normalize_eq p (b := b) hu0 hau (α / u)
  rw [mul_div_cancel₀ _ hu0] at h
  rw [h, map_mul, map_pow, mul_div_cancel_left₀ _ hvu]
variable [IsAlgClosed Ω]
omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] in
theorem hasseDeriv_derivative_eval (F : Polynomial Ω) (l : ℕ) (c : Ω) :
    (hasseDeriv l (derivative F)).eval c = ((l + 1 : ℕ) : Ω) * (hasseDeriv (l + 1) F).eval c := by
  have h := congrArg (fun φ => φ F) (hasseDeriv_comp (R := Ω) l 1)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply, hasseDeriv_one'] at h
  rw [h, Nat.choose_succ_self_right, eval_smul, nsmul_eq_mul]
variable {p}
theorem exists_truncation {K : Subfield Ω}
    (hK : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring K)
    (hH : T3AxSenTate.IsHenselianIn K) {x : Ω} (hx : IsIntegral K x)
    (hdeg : (minpoly K x).natDegree = p) {r : ℝ≥0} (hr0 : 0 < r)
    (hr : ∀ c ∈ K, r < Valued.v (x - c))
    (hinf : ∀ t : ℝ≥0, r < t → ∃ c ∈ K, Valued.v (x - c) < t) :
    ∃ a ∈ K, (a = 0 ∨ Valued.v a = r ^ (p - 1)) ∧ ∃ b ∈ K, ∃ c ∈ K,
      Valued.v ((x - c) ^ p - a * (x - c) + b) < r ^ p := by
  classical
  have hp1 : 1 < p := hp.out.one_lt
  set f := minpoly K x with hf
  set F := f.map (algebraMap K Ω) with hF
  have hFm : F.Monic := (minpoly.monic hx).map _
  have hFdeg : F.natDegree = p := by rw [hF, natDegree_map, hdeg]
  set F' := derivative F with hF'
  have hrootK : ∀ γ ∈ F'.roots, γ ∈ K := by
    intro γ hγ
    have hγ' := (mem_roots'.1 hγ)
    have hd0 : derivative f ≠ 0 := by
      intro h0
      apply hγ'.1
      rw [hF', hF, derivative_map, h0, Polynomial.map_zero]
    have hdl : (derivative f).natDegree < p := by
      rw [← hdeg]
      exact natDegree_derivative_lt (by rw [hdeg]; exact hp.out.ne_zero)
    refine mem_of_aeval_eq_zero_of_natDegree_lt hK hH hd0 hdl ?_
    have h2 := hγ'.2
    rw [IsRoot, hF', hF, derivative_map, eval_map] at h2
    rw [aeval_def]
    exact h2
  have hroot : ∀ γ ∈ F'.roots, r < Valued.v (x - γ) := fun γ hγ => hr γ (hrootK γ hγ)
  have hcoeff : ∀ c ∈ K, ∀ i, (taylor c F).coeff i ∈ K := by
    intro c hc i
    have h : taylor c F = (taylor (⟨c, hc⟩ : K) f).map (algebraMap K Ω) := by
      rw [map_taylor]
      rfl
    rw [h, coeff_map]
    exact SetLike.coe_mem _
  set A₁ := Valued.v (F'.eval x) with hA₁
  have hA₁c : ∀ c : Ω, (∀ γ ∈ F'.roots, Valued.v (x - c) < Valued.v (x - γ)) →
      Valued.v (F'.eval c) = A₁ := fun c h => valuation_eval_eq_of_lt F' h
  have hclaimA : ∀ c ∈ K, Valued.v (F'.eval c) ≤ Valued.v (x - c) ^ (p - 1) := by
    intro c hc
    set τ := Valued.v (x - c) with hτ
    have hτ0 : 0 < τ := hr0.trans (hr c hc)
    have hroots : ∀ a ∈ F.roots, Valued.v (c - a) = τ := by
      intro a ha
      have ha' : aeval a f = 0 := by
        have h2 := (mem_roots'.1 ha).2
        rw [IsRoot, hF, eval_map] at h2
        rw [aeval_def]
        exact h2
      have hconj : IsConjRoot K (x - algebraMap K Ω ⟨c, hc⟩) (a - algebraMap K Ω ⟨c, hc⟩) :=
        (isConjRoot_of_aeval_eq_zero hx ha').sub_algebraMap _
      have hint : IsIntegral K (x - algebraMap K Ω ⟨c, hc⟩) := hx.sub isIntegral_algebraMap
      have h3 := hH _ _ hint hconj
      rw [Valuation.map_sub_swap]
      exact h3
    have hbound := T3OneVariableBound.valuation_coeff_taylor_mul_le (w := Valued.v)
      (ε := τ) (f := F) (ζ := c) (fun a ha => (hroots a ha).ge) 1
    have hspl := IsAlgClosed.splits F
    have hcard : Multiset.card F.roots = p := by
      rw [← hFdeg, ← splits_iff_card_roots.1 hspl]
    have heval : Valued.v (F.eval c) = τ ^ p := by
      rw [hspl.eval_eq_prod_roots_of_monic hFm, map_multiset_prod, Multiset.map_map,
        Multiset.map_congr (f := ⇑Valued.v ∘ fun x => c - x) (g := fun _ => τ) rfl
          fun a ha => hroots a ha, Multiset.map_const', Multiset.prod_replicate,
        hcard]
    rw [taylor_coeff_one, heval, pow_one] at hbound
    rw [← Nat.sub_add_cancel hp1.le, pow_succ] at hbound
    rw [← hF'] at hbound
    exact le_of_mul_le_mul_right hbound hτ0
  have hA₁r : A₁ ≤ r ^ (p - 1) := by
    by_contra hlt
    rw [not_le] at hlt
    have hev1 : ∀ᶠ t in 𝓝 r, t ^ (p - 1) < A₁ :=
      (continuous_pow (p - 1)).continuousAt.eventually_lt continuousAt_const hlt
    have hev2 : ∀ᶠ t in 𝓝 r, ∀ γ ∈ F'.roots.toFinset, t < Valued.v (x - γ) :=
      (eventually_all_finset _).2 fun γ hγ =>
        continuousAt_id.eventually_lt continuousAt_const (hroot γ (Multiset.mem_toFinset.1 hγ))
    obtain ⟨t, hrt, ht1, ht2⟩ := exists_gt_of_eventually (hev1.and hev2)
    obtain ⟨c, hc, hct⟩ := hinf t hrt
    have h1 := hA₁c c fun γ hγ => hct.trans (ht2 γ (Multiset.mem_toFinset.2 hγ))
    have h2 := hclaimA c hc
    rw [h1] at h2
    exact (not_lt.2 (h2.trans (pow_le_pow_left₀ zero_le hct.le _))) ht1
  have hev1 : ∀ᶠ t in 𝓝 r, ∀ γ ∈ F'.roots.toFinset, t ^ 2 < r * Valued.v (x - γ) :=
    (eventually_all_finset _).2 fun γ hγ =>
      (continuous_pow 2).continuousAt.eventually_lt continuousAt_const (by
        rw [pow_two]
        exact mul_lt_mul_of_pos_left (hroot γ (Multiset.mem_toFinset.1 hγ)) hr0)
  have hev2 : ∀ᶠ t in 𝓝 r, A₁ < r ^ (p - 1) → A₁ * t < r ^ p := by
    by_cases h : A₁ < r ^ (p - 1)
    · have h' : A₁ * r < r ^ p := by
        rw [← Nat.sub_add_cancel hp1.le, pow_succ]
        exact mul_lt_mul_of_pos_right h hr0
      filter_upwards [(continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const h']
        with t ht using fun _ => ht
    · exact Eventually.of_forall fun t h' => absurd h' h
  obtain ⟨t, hrt, ht1, ht2⟩ := exists_gt_of_eventually (hev1.and hev2)
  have ht0 : 0 < t := hr0.trans hrt
  set μ := t ^ 2 / r with hμ
  have hrμ : r * μ = t ^ 2 := mul_div_cancel₀ _ hr0.ne'
  have htμ : t ≤ μ := by
    rw [hμ, le_div_iff₀ hr0, pow_two]
    exact mul_le_mul_of_nonneg_left hrt.le zero_le
  have hμγ : ∀ γ ∈ F'.roots, μ < Valued.v (x - γ) := fun γ hγ => by
    rw [hμ, div_lt_iff₀ hr0, mul_comm]
    exact ht1 γ (Multiset.mem_toFinset.2 hγ)
  have htγ : ∀ γ ∈ F'.roots, t < Valued.v (x - γ) := fun γ hγ => htμ.trans_lt (hμγ γ hγ)
  obtain ⟨c, hc, hct⟩ := hinf t hrt
  set y := x - c with hy
  set A : ℕ → Ω := fun i => (taylor c F).coeff i with hA
  have hvA₁ : Valued.v (A 1) = A₁ := by
    rw [hA]
    simp only
    rw [taylor_coeff_one, ← hF']
    exact hA₁c c fun γ hγ => hct.trans (htγ γ hγ)
  have hclaimB : ∀ l, l + 2 < p → Valued.v (A (l + 2)) * μ ^ (l + 1) ≤ A₁ := by
    intro l hl
    have hε : ∀ γ ∈ F'.roots, μ ≤ Valued.v (c - γ) := by
      intro γ hγ
      have h1 : c - γ = (x - γ) - (x - c) := by ring
      rw [h1, Valuation.map_sub_eq_of_lt_left _ (hct.trans (htγ γ hγ))]
      exact (hμγ γ hγ).le
    have hb := T3OneVariableBound.valuation_hasseDeriv_eval_mul_le
      (w := Valued.v) (ε := μ) hε (l + 1)
    rw [hF', hasseDeriv_derivative_eval, map_mul,
      T3TameClosedField.valuation_natCast_eq_one p (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega)), one_mul,
      ← hF', hA₁c c fun γ hγ => hct.trans (htγ γ hγ)] at hb
    rw [hA]
    simp only
    rw [taylor_coeff]
    exact hb
  have hvy : Valued.v y < t := hct
  have hrp0 : r ^ p ≠ 0 := pow_ne_zero _ hr0.ne'
  have hterm : ∀ l, l + 2 < p → Valued.v (A (l + 2) * y ^ (l + 2)) < r ^ p := by
    intro l hl
    rw [map_mul, map_pow]
    rcases eq_or_ne (Valued.v (A (l + 2))) 0 with h0 | h0
    · rw [h0, zero_mul]
      exact pow_pos hr0 p
    have h1 : Valued.v y ^ (l + 2) < t ^ (l + 2) := pow_lt_pow_left₀ hvy zero_le (by omega)
    have h2 : t ^ (l + 2) ≤ r * μ ^ (l + 1) := by
      rw [pow_add, mul_comm, ← hrμ, pow_succ, mul_assoc, mul_comm μ]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le htμ l) zero_le) zero_le
    calc Valued.v (A (l + 2)) * Valued.v y ^ (l + 2)
        < Valued.v (A (l + 2)) * t ^ (l + 2) := mul_lt_mul_of_pos_left h1 (zero_lt_iff.2 h0)
      _ ≤ Valued.v (A (l + 2)) * (r * μ ^ (l + 1)) := mul_le_mul_of_nonneg_left h2 zero_le
      _ = r * (Valued.v (A (l + 2)) * μ ^ (l + 1)) := by ring
      _ ≤ r * r ^ (p - 1) := mul_le_mul_of_nonneg_left ((hclaimB l hl).trans hA₁r) zero_le
      _ = r ^ p := by rw [← pow_succ', Nat.sub_add_cancel hp1.le]
  obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  set S := ∑ i ∈ Finset.range q, A (i + 2) * y ^ (i + 2) with hS
  have hSv : Valued.v S < r ^ p :=
    Valuation.map_sum_lt _ hrp0 fun i hi => hterm i (by rw [Finset.mem_range] at hi; omega)
  have hexp : y ^ p + S + A 1 * y + A 0 = 0 := by
    have h0 : (taylor c F).eval y = 0 := by
      rw [taylor_eval, hy, sub_add_cancel, hF, eval_map, ← aeval_def]
      exact minpoly.aeval K x
    have hnd : (taylor c F).natDegree < q + 2 + 1 := by
      rw [natDegree_taylor, hFdeg, hq]
      omega
    rw [eval_eq_sum_range' hnd, Finset.sum_range_succ, Finset.sum_range_succ',
      Finset.sum_range_succ'] at h0
    have hlead : (taylor c F).coeff (q + 2) = 1 := by
      rw [← hq, ← hFdeg, ← natDegree_taylor F c, coeff_natDegree, leadingCoeff_taylor,
        hFm.leadingCoeff]
    rw [hlead, one_mul, pow_zero, mul_one, pow_one] at h0
    rw [hq, hS, hA]
    simp only
    rw [← h0]
    ring
  by_cases hcase : A₁ < r ^ (p - 1)
  ·
    refine ⟨0, zero_mem K, Or.inl rfl, A 0, hcoeff c hc 0, c, hc, ?_⟩
    have h1 : Valued.v (A 1 * y) < r ^ p := by
      rw [map_mul, hvA₁]
      exact (mul_le_mul_of_nonneg_left hvy.le zero_le).trans_lt (ht2 hcase)
    have h2 : y ^ p - 0 * y + A 0 = -(S + A 1 * y) := by
      linear_combination hexp
    rw [h2, Valuation.map_neg]
    exact Valuation.map_add_lt _ hSv h1
  ·
    have heq : A₁ = r ^ (p - 1) := le_antisymm hA₁r (not_lt.1 hcase)
    refine ⟨-A 1, neg_mem (hcoeff c hc 1), Or.inr (by rw [Valuation.map_neg, hvA₁, heq]),
      A 0, hcoeff c hc 0, c, hc, ?_⟩
    have h2 : y ^ p - -A 1 * y + A 0 = -S := by
      linear_combination hexp
    rw [h2, Valuation.map_neg]
    exact hSv
theorem exists_isCriticalCoset_of_natDegree_eq {K : Subfield Ω}
    (hK : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring K)
    (hKc : IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring K)
    (hH : T3AxSenTate.IsHenselianIn K) {x : Ω} (hx : IsIntegral K x)
    (hdeg : (minpoly K x).natDegree = p) :
    ∃ a : Ω, (a = 0 ∨ a = 1) ∧ ∃ b ∈ K, ∃ s : ℝ≥0, 0 < s ∧ (a = 1 → s = 1) ∧
      IsCriticalCoset p K a b s ∧ ∃ α : Ω, (∀ L : Subfield Ω, K ≤ L → x ∈ L → α ∈ L) ∧
        Valued.v (α ^ p - a * α + b) < s := by
  have hp1 : 1 < p := hp.out.one_lt
  have hxK : x ∉ K := by
    intro hxK
    have h := (minpoly.natDegree_eq_one_iff (A := K) (B := Ω) (x := x)).2 (RingHom.mem_range.2 ⟨(⟨x, hxK⟩ : K), rfl⟩)
    rw [hdeg] at h
    exact hp1.ne' h
  obtain ⟨r, hr0, hr, hinf⟩ := exists_dist hK hKc hx.isAlgebraic hxK
  obtain ⟨a, haK, ha, b, hb, c, hc, hg⟩ := exists_truncation hK hH hx hdeg hr0 hr hinf
  have hαr : ∀ c' ∈ K, r < Valued.v (x - c - c') := fun c' hc' => by
    rw [sub_sub]
    exact hr _ (add_mem hc hc')
  have hαinf : ∀ t : ℝ≥0, r < t → ∃ c' ∈ K, Valued.v (x - c - c') < t := fun t ht => by
    obtain ⟨c'', hc'', hlt⟩ := hinf t ht
    refine ⟨c'' - c, sub_mem hc'' hc, ?_⟩
    rwa [sub_sub, add_sub_cancel]
  have hcos := isCriticalCoset_of_lt p hr0 ha hαr hαinf hg
  have hαL : ∀ L : Subfield Ω, K ≤ L → x ∈ L → x - c ∈ L := fun L hKL hxL =>
    sub_mem hxL (hKL hc)
  rcases ha with rfl | ha
  · exact ⟨0, Or.inl rfl, b, hb, r ^ p, pow_pos hr0 p, fun h => absurd h zero_ne_one, hcos,
      x - c, hαL, hg⟩
  have hp1' : 0 < p - 1 := Nat.sub_pos_of_lt hp1
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq a hp1'
  have huK : u ∈ K := by
    refine mem_of_aeval_eq_zero_of_natDegree_lt hK hH
      (X_pow_sub_C_ne_zero hp1' (⟨a, haK⟩ : K)) (by rw [natDegree_X_pow_sub_C]; omega) ?_
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    rw [hu, sub_eq_zero]
    rfl
  have hvu : Valued.v u = r := by
    have h : Valued.v u ^ (p - 1) = r ^ (p - 1) := by rw [← map_pow, hu, ha]
    exact (pow_left_inj₀ zero_le zero_le hp1'.ne').1 h
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hvu
    exact hr0.ne' hvu.symm
  have hau : a * u = u ^ p := by
    rw [← hu, ← pow_succ, Nat.sub_add_cancel hp1.le]
  have hcos' := isCriticalCoset_normalize p huK hu0 hau hcos
  have hs : r ^ p / Valued.v u ^ p = 1 := by
    rw [hvu]
    exact div_self (pow_ne_zero _ hr0.ne')
  rw [hs] at hcos'
  refine ⟨1, Or.inr rfl, b / u ^ p, div_mem hb (pow_mem huK p), 1, one_pos, fun _ => rfl, hcos',
    (x - c) / u, fun L hKL hxL => div_mem (hαL L hKL hxL) (hKL huK), ?_⟩
  rw [valuation_normalize p hu0 hau, hvu, div_lt_one (pow_pos hr0 p)]
  exact hg
theorem exists_isCriticalCoset {K L : Subfield Ω}
    (hK : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring K)
    (hKc : IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring K)
    (hH : T3AxSenTate.IsHenselianIn K) (hKL : K ≤ L) (hL : Subfield.relfinrank K L = p) :
    ∃ a : Ω, (a = 0 ∨ a = 1) ∧ ∃ b ∈ K, ∃ s : ℝ≥0, 0 < s ∧ (a = 1 → s = 1) ∧
      IsCriticalCoset p K a b s ∧ ∃ α ∈ L, Valued.v (α ^ p - a * α + b) < s := by
  have hp1 : 1 < p := hp.out.one_lt
  have hLK : ¬ L ≤ K := by
    intro h
    rw [Subfield.relfinrank_eq_one_iff.2 h] at hL
    exact hp1.ne hL
  obtain ⟨x, hxL, hxK⟩ := SetLike.not_le_iff_exists.1 hLK
  have hfin : FiniteDimensional K (Subfield.extendScalars hKL) := by
    rw [Subfield.relfinrank_eq_finrank_of_le hKL] at hL
    exact Module.finite_of_finrank_pos (by rw [hL]; exact hp.out.pos)
  have hx : IsIntegral K x :=
    (IsIntegral.of_finite K (⟨x, hxL⟩ : Subfield.extendScalars hKL)).map
      (IntermediateField.val _)
  set E := (IntermediateField.adjoin K {x}).toSubfield with hE
  have hKE : K ≤ E := fun z hz => (IntermediateField.adjoin K {x}).algebraMap_mem ⟨z, hz⟩
  have hEL : E ≤ L := fun z hz =>
    (IntermediateField.adjoin_simple_le_iff.2 (show x ∈ Subfield.extendScalars hKL from hxL)) hz
  have hEdeg : Subfield.relfinrank K E = (minpoly K x).natDegree := by
    have h : Subfield.extendScalars hKE = IntermediateField.adjoin K {x} :=
      IntermediateField.ext fun _ => Iff.rfl
    rw [Subfield.relfinrank_eq_finrank_of_le hKE, h, IntermediateField.adjoin.finrank hx]
  have hdvd : (minpoly K x).natDegree ∣ p := by
    rw [← hEdeg, ← hL, ← Subfield.relfinrank_mul_relfinrank hKE hEL]
    exact dvd_mul_right _ _
  have hdeg : (minpoly K x).natDegree = p := by
    rcases (Nat.dvd_prime hp.out).1 hdvd with h | h
    · exact absurd ((minpoly.natDegree_eq_one_iff (A := K) (B := Ω) (x := x)).1 h) fun ⟨z, hz⟩ => hxK (hz ▸ z.2)
    · exact h
  obtain ⟨a, ha, b, hb, s, hs, has, hcos, α, hαL, hα⟩ :=
    exists_isCriticalCoset_of_natDegree_eq hK hKc hH hx hdeg
  exact ⟨a, ha, b, hb, s, hs, has, hcos, α, hαL L hKL hxL, hα⟩
theorem exists_artinSchreier_root {L : Subfield Ω} (hH : T3AxSenTate.IsHenselianIn L) {b : Ω}
    (hb : b ∈ L) {α : Ω} (hα : α ∈ L) (hg : Valued.v (α ^ p - α + b) < 1) :
    ∃ β ∈ L, β ^ p - β + b = 0 ∧ Valued.v (α - β) < 1 := by
  have hp1 : 1 < p := hp.out.one_lt
  set G : Polynomial Ω := X ^ p - (X - C b) with hG
  have hdeg : (X - C b).degree < (X ^ p : Polynomial Ω).degree := by
    rw [degree_X_sub_C, degree_X_pow]
    exact_mod_cast hp1
  have hGm : G.Monic := (monic_X_pow p).sub_of_left hdeg
  have hGe : ∀ y : Ω, G.eval y = y ^ p - y + b := fun y => by
    rw [hG]
    simp only [eval_sub, eval_pow, eval_X, eval_C]
    ring
  have hspl := IsAlgClosed.splits G
  obtain ⟨β, hβ, hαβ⟩ : ∃ β ∈ G.roots, Valued.v (α - β) < 1 := by
    by_contra hcon
    push Not at hcon
    have h1 : 1 ≤ ((G.roots.map fun β => α - β).map Valued.v).prod :=
      Multiset.one_le_prod_of_one_le fun z hz => by
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
        obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hw
        exact hcon β hβ
    rw [← map_multiset_prod, ← hspl.eval_eq_prod_roots_of_monic hGm, hGe] at h1
    exact (not_le.2 hg) h1
  have hβ0 : β ^ p - β + b = 0 := by
    rw [← hGe]
    exact (mem_roots hGm.ne_zero).1 hβ
  refine ⟨β, ?_, hβ0, hαβ⟩
  by_contra hβL
  set Gl : Polynomial L := X ^ p - (X - C (⟨b, hb⟩ : L)) with hGl
  have hGlmap : Gl.map (algebraMap L Ω) = G := by
    rw [hGl, hG]
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    rfl
  have hGlm : Gl.Monic := by
    rw [← Polynomial.monic_map_iff (f := algebraMap L Ω), hGlmap]
    exact hGm
  have haeval : ∀ y : Ω, aeval y Gl = y ^ p - y + b := fun y => by
    rw [aeval_def, eval₂_eq_eval_map, hGlmap, hGe]
  have hβint : IsIntegral L β := ⟨Gl, hGlm, by rw [← aeval_def, haeval, hβ0]⟩
  have hGsep : G.Separable := by
    have hder : derivative G = -1 := by
      rw [hG]
      simp [derivative_X_pow, CharP.cast_eq_zero]
    rw [Polynomial.separable_def, hder]
    exact isCoprime_one_right.neg_right
  have hGlsep : Gl.Separable := (Polynomial.separable_map (algebraMap L Ω)).1 (hGlmap ▸ hGsep)
  have hsep : IsSeparable L β :=
    hGlsep.of_dvd (minpoly.dvd L β (by rw [haeval, hβ0]))
  have hnot : β ∉ (⊥ : Subalgebra L Ω) := by
    rw [Algebra.mem_bot]
    rintro ⟨z, hz⟩
    exact hβL (hz ▸ z.2)
  obtain ⟨β', hne, hconj⟩ :=
    (notMem_iff_exists_ne_and_isConjRoot hsep (IsAlgClosed.splits _)).1 hnot
  have hβ'0 : β' ^ p - β' + b = 0 := by
    rw [← haeval]
    exact aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd L β (by rw [haeval, hβ0]))
      hconj.aeval_eq_zero
  have hθ0 : β' - β ≠ 0 := sub_ne_zero.2 hne.symm
  have hθ : (β' - β) ^ (p - 1) = 1 := by
    have h1 : (β' - β) ^ p = β' - β := by
      rw [sub_pow_char]
      linear_combination hβ'0 - hβ0
    have h2 : (β' - β) ^ (p - 1) * (β' - β) = 1 * (β' - β) := by
      rw [← pow_succ, Nat.sub_add_cancel hp1.le, one_mul, h1]
    exact mul_right_cancel₀ hθ0 h2
  have hvθ : Valued.v (β' - β) = 1 := by
    have h : Valued.v (β' - β) ^ (p - 1) = 1 := by rw [← map_pow, hθ, map_one]
    exact (pow_eq_one_iff_of_nonneg zero_le (Nat.sub_ne_zero_of_lt hp1)).1 h
  have hle := T3SplitCriterion.valuation_sub_le_of_isConjRoot Valued.v hH hβint hconj
    (⟨α, hα⟩ : L)
  rw [hvθ, Valuation.map_sub_swap] at hle
  exact (not_le.2 hαβ) hle
theorem exists_artinSchreier_root_not_mem {K L : Subfield Ω} (hKL : K ≤ L)
    (hH : T3AxSenTate.IsHenselianIn L) {b : Ω} (hb : b ∈ K) (hcos : IsCriticalCoset p K 1 b 1)
    {α : Ω} (hα : α ∈ L) (hg : Valued.v (α ^ p - 1 * α + b) < 1) :
    ∃ β ∈ L, β ∉ K ∧ β ^ p - β + b = 0 ∧ Valued.v (α - β) < 1 := by
  rw [one_mul] at hg
  obtain ⟨β, hβL, hβ0, hαβ⟩ := exists_artinSchreier_root hH (hKL hb) hα hg
  refine ⟨β, hβL, fun hβK => ?_, hβ0, hαβ⟩
  have h := hcos.1 β hβK
  rw [one_mul, hβ0, map_zero] at h
  exact absurd h (not_lt.2 zero_le)
end T3CriticalCoset
end Singularity
end

-- Singularity.Valuation.T3SplitCoordinate
section
open scoped NNReal Polynomial Topology
open Polynomial IntermediateField Finset Filter
namespace Singularity
namespace T3SplitCoordinate
open T3MoveCoordinate (Near near_self)
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0]
section Basic
structure IsSplitAt (l : Subfield Ω) (W : Ω) (D : ℝ≥0) : Prop where
  pos : 0 < D
  far : ∀ c : Ω, IsAlgebraic l c → D < Valued.v (W - c)
  near : ∀ ε : ℝ≥0, D < ε → ∃ c ∈ l, Valued.v (W - c) < ε
def Close (W : Ω) (D : ℝ≥0) (P : Ω → Prop) : Prop :=
  ∃ g : ℝ≥0, D < g ∧ ∀ c : Ω, D < Valued.v (W - c) → Valued.v (W - c) < g → P c
variable {W : Ω} {D : ℝ≥0} {P Q : Ω → Prop}
theorem Close.and (hP : Close W D P) (hQ : Close W D Q) : Close W D fun c => P c ∧ Q c := by
  obtain ⟨g₁, h₁, hP⟩ := hP
  obtain ⟨g₂, h₂, hQ⟩ := hQ
  exact ⟨min g₁ g₂, lt_min h₁ h₂, fun c hc hc' =>
    ⟨hP c hc (hc'.trans_le (min_le_left _ _)), hQ c hc (hc'.trans_le (min_le_right _ _))⟩⟩
theorem Close.mono (hP : Close W D P) (h : ∀ c, P c → Q c) : Close W D Q := by
  obtain ⟨g, hg, hP⟩ := hP
  exact ⟨g, hg, fun c hc hc' => h c (hP c hc hc')⟩
theorem close_of_forall (h : ∀ c, P c) : Close W D P :=
  ⟨D + 1, lt_add_one D, fun c _ _ => h c⟩
theorem close_gt : Close W D fun c => D < Valued.v (W - c) :=
  ⟨D + 1, lt_add_one D, fun _ h _ => h⟩
theorem close_finset {ι : Type*} (s : Finset ι) {R : ι → Ω → Prop}
    (h : ∀ i ∈ s, Close W D (R i)) : Close W D fun c => ∀ i ∈ s, R i c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact close_of_forall fun c i hi => by simp at hi
  | insert a s _ ih =>
    refine ((h a (mem_insert_self a s)).and (ih fun i hi => h i (mem_insert_of_mem hi))).mono ?_
    intro c hc i hi
    rcases mem_insert.1 hi with rfl | hi
    · exact hc.1
    · exact hc.2 i hi
theorem close_of_eventually {R : ℝ≥0 → Prop} (h : ∀ᶠ γ in 𝓝 D, R γ) :
    Close W D fun c => R (Valued.v (W - c)) := by
  obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds h ⟨D + 1, lt_add_one D⟩
  exact ⟨u, hu, fun c h₁ h₂ => hsub ⟨h₁.le, h₂⟩⟩
omit [Valued Ω ℝ≥0] in
theorem isAlgebraic_of_mem {l : Subfield Ω} {c : Ω} (hc : c ∈ l) : IsAlgebraic l c :=
  isAlgebraic_algebraMap (⟨c, hc⟩ : l)
omit [Valued Ω ℝ≥0] in
theorem eval_map_mem {l : Subfield Ω} (f : l[X]) {c : Ω} (hc : c ∈ l) :
    (f.map (algebraMap l Ω)).eval c ∈ l := by
  show (f.map (algebraMap l Ω)).eval (algebraMap l Ω ⟨c, hc⟩) ∈ l
  rw [eval_map, eval₂_hom]
  exact (f.eval ⟨c, hc⟩).2
theorem valuation_sub_lt {x y z : Ω} {ε : ℝ≥0} (h₁ : Valued.v (x - y) < ε)
    (h₂ : Valued.v (y - z) < ε) : Valued.v (x - z) < ε := by
  have := Valuation.map_add (Valued.v : Valuation Ω ℝ≥0) (x - y) (y - z)
  rw [sub_add_sub_cancel] at this
  exact this.trans_lt (max_lt h₁ h₂)
theorem valuation_sub_eq_of_lt {x y z : Ω} (h : Valued.v (x - y) < Valued.v (y - z)) :
    Valued.v (x - z) = Valued.v (y - z) :=
  Valuation.map_eq_of_sub_lt _ (by rwa [sub_sub_sub_cancel_right])
variable {l : Subfield Ω}
theorem IsSplitAt.exists_lt (hW : IsSplitAt l W D) {g : ℝ≥0} (hg : D < g) :
    ∃ c ∈ l, D < Valued.v (W - c) ∧ Valued.v (W - c) < g := by
  obtain ⟨c, hc, hcg⟩ := hW.near g hg
  exact ⟨c, hc, hW.far c (isAlgebraic_of_mem hc), hcg⟩
theorem IsSplitAt.close_exists (hW : IsSplitAt l W D) (hP : Close W D P) : ∃ c ∈ l, P c := by
  obtain ⟨g, hg, hP⟩ := hP
  obtain ⟨c, hc, h₁, h₂⟩ := hW.exists_lt hg
  exact ⟨c, hc, hP c h₁ h₂⟩
theorem IsSplitAt.transcendental (hW : IsSplitAt l W D) : Transcendental l W := fun h => by
  have := hW.far W h
  rw [sub_self, map_zero] at this
  exact absurd this (not_lt.2 zero_le)
end Basic
section Stable
variable [IsAlgClosed Ω] {W : Ω} {D : ℝ≥0} {l : Subfield Ω}
theorem near_eval (h : Polynomial Ω) {c : Ω} {g : ℝ≥0}
    (hr : ∀ r ∈ h.roots, g ≤ Valued.v (W - r)) (hc : Valued.v (c - W) < g) :
    Near g (Valued.v (c - W)) (h.eval c) (h.eval W) := by
  by_cases h0 : h = 0
  · simp [h0, near_self]
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := h)
    IsAlgClosed.card_roots_eq_natDegree
  have hev : ∀ z : Ω, h.eval z = h.leadingCoeff * (h.roots.map fun r => z - r).prod := fun z => by
    conv_lhs => rw [← hfac]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun r _ => by simp
  rw [hev c, hev W]
  refine (near_self _).mul hc (T3MoveCoordinate.Near.multiset_prod hc _ _ _ fun r hr' => ?_)
  unfold Near
  rw [sub_sub_sub_cancel_right]
  exact mul_le_mul_of_nonneg_left (hr r hr') zero_le
theorem valuation_eval_sub_lt {h : Polynomial Ω} (h0 : h.eval W ≠ 0) {c : Ω}
    (hr : ∀ r ∈ h.roots, Valued.v (W - c) < Valued.v (W - r)) :
    Valued.v (h.eval c - h.eval W) < Valued.v (h.eval W) := by
  classical
  obtain ⟨g, hg, hgr⟩ : ∃ g : ℝ≥0, Valued.v (c - W) < g ∧
      ∀ r ∈ h.roots, g ≤ Valued.v (W - r) := by
    by_cases he : h.roots.toFinset.Nonempty
    · obtain ⟨r₀, hr₀, hmin⟩ := h.roots.toFinset.exists_min_image (fun r => Valued.v (W - r)) he
      refine ⟨Valued.v (W - r₀), ?_, fun r hr' => hmin r (Multiset.mem_toFinset.2 hr')⟩
      rw [Valuation.map_sub_swap]
      exact hr r₀ (Multiset.mem_toFinset.1 hr₀)
    · exact ⟨Valued.v (c - W) + 1, lt_add_one _, fun r hr' =>
        absurd ⟨r, Multiset.mem_toFinset.2 hr'⟩ he⟩
  exact (near_eval h hgr hg).valuation_lt hg h0
theorem IsSplitAt.close_stable (hW : IsSplitAt l W D) {f : l[X]} (hf : f ≠ 0) :
    Close W D fun c => Valued.v ((f.map (algebraMap l Ω)).eval c -
      (f.map (algebraMap l Ω)).eval W) < Valued.v ((f.map (algebraMap l Ω)).eval W) := by
  classical
  set F := f.map (algebraMap l Ω) with hFdef
  have hF0 : F ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap l Ω).injective).2 hf
  have hFW : F.eval W ≠ 0 := fun h0 =>
    hW.transcendental ⟨f, hf, by rw [aeval_def, eval₂_eq_eval_map]; exact h0⟩
  have hrt : ∀ r ∈ F.roots, D < Valued.v (W - r) := fun r hr =>
    hW.far r ⟨f, hf, by rw [aeval_def, eval₂_eq_eval_map]; exact (mem_roots hF0).1 hr⟩
  have := close_finset (W := W) (D := D) F.roots.toFinset
    (R := fun r c => Valued.v (W - c) < Valued.v (W - r))
    fun r hr => ⟨_, hrt r (Multiset.mem_toFinset.1 hr), fun c _ h => h⟩
  exact this.mono fun c hc => valuation_eval_sub_lt hFW fun r hr => hc r (Multiset.mem_toFinset.2 hr)
theorem IsSplitAt.close_valuation_eq (hW : IsSplitAt l W D) (f : l[X]) :
    Close W D fun c => Valued.v ((f.map (algebraMap l Ω)).eval c) =
      Valued.v ((f.map (algebraMap l Ω)).eval W) := by
  by_cases hf : f = 0
  · exact close_of_forall fun c => by simp [hf]
  exact (hW.close_stable hf).mono fun c hc => Valuation.map_eq_of_sub_lt _ hc
end Stable
section Taylor
variable {W : Ω} {D : ℝ≥0} {l : Subfield Ω}
noncomputable def beta (l : Subfield Ω) (W : Ω) (f : l[X]) (i : ℕ) : ℝ≥0 :=
  Valued.v ((hasseDeriv i (f.map (algebraMap l Ω))).eval W)
theorem mul_pow_lt_of_eq {a b D γ : ℝ≥0} {i J : ℕ} (hD : 0 < D) (hb : b ≠ 0) (hDγ : D < γ)
    (hiJ : i < J) (heq : a * D ^ i = b * D ^ J) : a * γ ^ i < b * γ ^ J := by
  obtain ⟨k, rfl⟩ : ∃ k, J = i + (k + 1) := ⟨J - i - 1, by omega⟩
  have hDi : 0 < D ^ i := pow_pos hD i
  have hγ : 0 < γ := hD.trans hDγ
  refine lt_of_mul_lt_mul_right ?_ hDi.le
  calc a * γ ^ i * D ^ i = a * D ^ i * γ ^ i := by ring
    _ = b * D ^ (i + (k + 1)) * γ ^ i := by rw [heq]
    _ = b * γ ^ i * D ^ i * D ^ (k + 1) := by ring
    _ < b * γ ^ i * D ^ i * γ ^ (k + 1) :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hDγ zero_le (by omega))
          (mul_pos (mul_pos (pos_iff_ne_zero.2 hb) (pow_pos hγ i)) hDi)
    _ = b * γ ^ (i + (k + 1)) * D ^ i := by ring
theorem continuousAt_mul_pow (a : ℝ≥0) (i : ℕ) (x : ℝ≥0) :
    ContinuousAt (fun γ : ℝ≥0 => a * γ ^ i) x :=
  (continuous_const.mul (continuous_pow i)).continuousAt
omit [Valued Ω ℝ≥0] in
theorem eval_hasseDeriv_natDegree (F : Polynomial Ω) (x : Ω) :
    (hasseDeriv F.natDegree F).eval x = F.leadingCoeff := by
  have h : (hasseDeriv F.natDegree F).natDegree ≤ 0 :=
    (natDegree_hasseDeriv_le F F.natDegree).trans (by omega)
  rw [eq_C_of_natDegree_le_zero h, eval_C, hasseDeriv_coeff, zero_add, Nat.choose_self,
    Nat.cast_one, one_mul]
  rfl
variable [IsAlgClosed Ω]
theorem IsSplitAt.taylor (hW : IsSplitAt l W D) (f : l[X]) (hf : 1 ≤ f.natDegree) :
    ∃ J ∈ Icc 1 f.natDegree, beta l W f J ≠ 0 ∧
      (∀ i ∈ Icc 1 f.natDegree, beta l W f i * D ^ i ≤ beta l W f J * D ^ J) ∧
      (∀ i ∈ Icc 1 f.natDegree, J < i → beta l W f i * D ^ i < beta l W f J * D ^ J) ∧
      Close W D fun c =>
        Valued.v ((f.map (algebraMap l Ω)).eval W - (f.map (algebraMap l Ω)).eval c) =
          beta l W f J * Valued.v (W - c) ^ J ∧
        ∀ i ∈ Icc 1 f.natDegree,
          Valued.v ((hasseDeriv i (f.map (algebraMap l Ω))).eval c) = beta l W f i := by
  classical
  set F := f.map (algebraMap l Ω) with hFdef
  set n := f.natDegree with hn
  have hFn : F.natDegree = n := natDegree_map _
  set S := Icc 1 n with hS
  set A : ℕ → ℝ≥0 := beta l W f with hA
  have hSne : S.Nonempty := ⟨1, mem_Icc.2 ⟨le_rfl, hf⟩⟩
  obtain ⟨i₀, hi₀, hmax⟩ := S.exists_max_image (fun i => A i * D ^ i) hSne
  set m := A i₀ * D ^ i₀ with hm
  set M := S.filter fun i => A i * D ^ i = m with hM
  have hMne : M.Nonempty := ⟨i₀, mem_filter.2 ⟨hi₀, rfl⟩⟩
  set J := M.max' hMne with hJ
  have hJM : J ∈ M := M.max'_mem hMne
  have hJS : J ∈ S := (mem_filter.1 hJM).1
  have hJm : A J * D ^ J = m := (mem_filter.1 hJM).2
  have hAn : A n ≠ 0 := by
    change Valued.v ((hasseDeriv n F).eval W) ≠ 0
    rw [← hFn, eval_hasseDeriv_natDegree, Valuation.ne_zero_iff]
    exact leadingCoeff_ne_zero.2 (fun h0 => by rw [h0, natDegree_zero] at hFn; omega)
  have hm0 : 0 < m :=
    lt_of_lt_of_le (mul_pos (pos_iff_ne_zero.2 hAn) (pow_pos hW.pos n))
      (hmax n (mem_Icc.2 ⟨hf, le_rfl⟩))
  have hAJ : A J ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hJm
    exact hm0.ne' hJm.symm
  refine ⟨J, hJS, hAJ, fun i hi => hJm ▸ hmax i hi, fun i hi hJi => ?_, ?_⟩
  · rw [hJm]
    refine lt_of_le_of_ne (hmax i hi) fun heq => ?_
    have : i ≤ J := M.le_max' i (mem_filter.2 ⟨hi, heq⟩)
    omega
  have hstab : Close W D fun c => ∀ i ∈ S, Valued.v ((hasseDeriv i F).eval c) = A i := by
    refine close_finset S fun i _ => ?_
    refine (hW.close_valuation_eq (hasseDeriv i f)).mono fun c hc => ?_
    rw [hFdef, hasseDeriv_map, hc, hA, beta, hasseDeriv_map]
  have hdom : ∀ᶠ γ in 𝓝 D, ∀ i ∈ S.erase J, D < γ → A i * γ ^ i < A J * γ ^ J := by
    refine (Filter.eventually_all_finset _).2 fun i hi => ?_
    have hiS := mem_of_mem_erase hi
    have hiJ := ne_of_mem_erase hi
    rcases lt_or_eq_of_le (hmax i hiS) with hlt | heq
    · rw [← hJm] at hlt
      exact ((continuousAt_mul_pow (A i) i D).eventually_lt (continuousAt_mul_pow (A J) J D)
        hlt).mono fun γ hγ _ => hγ
    · have hle : i ≤ J := M.le_max' i (mem_filter.2 ⟨hiS, heq⟩)
      exact Filter.Eventually.of_forall fun γ hγ =>
        mul_pow_lt_of_eq hW.pos hAJ hγ (lt_of_le_of_ne hle hiJ) (heq.trans hJm.symm)
  refine ((hstab.and (close_of_eventually (W := W) hdom)).and close_gt).mono ?_
  intro c ⟨⟨hc, hd⟩, hgt⟩
  refine ⟨?_, hc⟩
  have hJF : J ∈ Icc 1 F.natDegree := by rw [hFn]; exact hJS
  rw [valuation_eval_sub_eval_eq_of_dominant Valued.v F c W hJF fun k hk hkJ => ?_, hc J hJS]
  rw [hFn] at hk
  rw [hc k hk, hc J hJS]
  exact hd k (mem_erase.2 ⟨hkJ, hk⟩) hgt
omit [IsAlgClosed Ω] in
theorem IsSplitAt.mul_add {W : Ω} {D : ℝ≥0} {l : Subfield Ω} (hW : IsSplitAt l W D) {a b : Ω}
    (ha : a ∈ l) (ha0 : a ≠ 0) (hb : b ∈ l) : IsSplitAt l (a * W + b) (Valued.v a * D) where
  pos := mul_pos (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ha0)) hW.pos
  far c hc := by
    have hc' : IsAlgebraic l ((c - b) * a⁻¹) :=
      (hc.sub (isAlgebraic_of_mem hb)).mul (isAlgebraic_of_mem (inv_mem ha))
    have e : a * W + b - c = a * (W - (c - b) * a⁻¹) := by
      rw [mul_sub, mul_comm (c - b), ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]; ring
    rw [e, map_mul]
    exact mul_lt_mul_of_pos_left (hW.far _ hc')
      (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ha0))
  near ε hε := by
    have hva : 0 < Valued.v a := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ha0)
    obtain ⟨c, hc, hlt⟩ := hW.near (ε / Valued.v a) (by rwa [lt_div_iff₀ hva, mul_comm])
    refine ⟨a * c + b, add_mem (mul_mem ha hc) hb, ?_⟩
    have e : a * W + b - (a * c + b) = a * (W - c) := by ring
    rw [e, map_mul, mul_comm]
    exact (lt_div_iff₀ hva).1 hlt
end Taylor
section Density
variable [IsAlgClosed Ω] {W : Ω} {D : ℝ≥0} {l : Subfield Ω}
theorem IsSplitAt.exists_aeval_lt (hW : IsSplitAt l W D) {u : Ω} (hu : u ∈ l⟮W⟯) {ε : ℝ≥0}
    (hε : 0 < ε) : ∃ f : l[X], Valued.v (u - aeval W f) < ε := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff l u).1 hu
  by_cases hs : aeval W s = 0
  · exact ⟨0, by rw [hs, div_zero, map_zero, sub_zero, map_zero]; exact hε⟩
  have hs0 : s ≠ 0 := by rintro rfl; exact hs (map_zero _)
  have hsW : (s.map (algebraMap l Ω)).eval W = aeval W s := by rw [aeval_def, eval₂_eq_eval_map]
  obtain ⟨c, hc, hstab⟩ := hW.close_exists (hW.close_stable hs0)
  rw [hsW] at hstab
  set t := (s.map (algebraMap l Ω)).eval c with htdef
  have htl : t ∈ l := eval_map_mem s hc
  have hvt : Valued.v t = Valued.v (aeval W s) := Valuation.map_eq_of_sub_lt _ hstab
  have ht0 : t ≠ 0 := by
    rintro h0
    rw [h0, map_zero, eq_comm, Valuation.zero_iff] at hvt
    exact hs hvt
  set u := aeval W r / aeval W s with hu
  set e := 1 - t⁻¹ * aeval W s with he
  have hve : Valued.v e < 1 := by
    have : e = t⁻¹ * (t - aeval W s) := by rw [he, mul_sub, inv_mul_cancel₀ ht0]
    rw [this, map_mul, map_inv₀, inv_mul_lt_iff₀ (pos_iff_ne_zero.2
      ((Valuation.ne_zero_iff _).2 ht0)), mul_one, hvt]
    exact hstab
  obtain ⟨N, hN⟩ : ∃ N : ℕ, Valued.v u * Valued.v e ^ N < ε := by
    by_cases hu0 : Valued.v u = 0
    · exact ⟨0, by rw [hu0, zero_mul]; exact hε⟩
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (pos_iff_ne_zero.2 hu0)) hve
    refine ⟨N, ?_⟩
    rwa [lt_div_iff₀' (pos_iff_ne_zero.2 hu0)] at hN
  set t' : l := ⟨t⁻¹, inv_mem htl⟩ with ht'
  refine ⟨r * C t' * ∑ i ∈ range N, (1 - C t' * s) ^ i, ?_⟩
  have hrs : aeval W r = u * aeval W s := by rw [hu, div_mul_cancel₀ _ hs]
  have hgeom := mul_neg_geom_sum e N
  have hval : aeval W (r * C t' * ∑ i ∈ range N, (1 - C t' * s) ^ i) =
      aeval W r * t⁻¹ * ∑ i ∈ range N, e ^ i := by
    simp only [map_mul, map_sum, map_pow, map_sub, map_one, aeval_C]
    rfl
  rw [hval, show u - aeval W r * t⁻¹ * ∑ i ∈ range N, e ^ i = u * e ^ N by
    rw [he] at hgeom ⊢
    linear_combination (-(t⁻¹ * ∑ i ∈ range N, (1 - t⁻¹ * aeval W s) ^ i)) * hrs - u * hgeom,
    map_mul, map_pow]
  exact hN
variable [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
theorem IsSplitAt.exists_aeval_lt_of_mem_closure (hW : IsSplitAt l W D) {u : Ω}
    (hu : u ∈ closure (l⟮W⟯ : Set Ω)) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ f : l[X], Valued.v (u - aeval W f) < ε := by
  obtain ⟨y, hy, hyu⟩ := T3PDegreeAtMostM.mem_closure_iff_valuation.1 hu ε hε
  obtain ⟨f, hf⟩ := hW.exists_aeval_lt hy hε
  exact ⟨f, valuation_sub_lt hyu hf⟩
end Density
section Gauss
noncomputable def absV : AbsoluteValue Ω ℝ where
  toFun x := ((Valued.v x : ℝ≥0) : ℝ)
  map_mul' x y := by simp only [map_mul, NNReal.coe_mul]
  nonneg' x := NNReal.coe_nonneg _
  eq_zero' x := by rw [NNReal.coe_eq_zero, Valuation.zero_iff]
  add_le' x y := by
    calc ((Valued.v (x + y) : ℝ≥0) : ℝ) ≤ ((max (Valued.v x) (Valued.v y) : ℝ≥0) : ℝ) :=
          NNReal.coe_le_coe.2 (Valuation.map_add _ x y)
      _ ≤ ((Valued.v x : ℝ≥0) : ℝ) + ((Valued.v y : ℝ≥0) : ℝ) := by
          rw [NNReal.coe_max]
          exact max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
theorem absV_apply (x : Ω) : absV x = ((Valued.v x : ℝ≥0) : ℝ) := rfl
theorem isNonarchimedean_absV : IsNonarchimedean (absV : AbsoluteValue Ω ℝ) := fun x y => by
  rw [absV_apply, absV_apply, absV_apply, ← NNReal.coe_max]
  exact NNReal.coe_le_coe.2 (Valuation.map_add _ x y)
theorem absV_eval_le_gaussNorm (P : Polynomial Ω) (z : Ω) :
    absV (P.eval z) ≤ P.gaussNorm absV (absV z) := by
  have hg : 0 ≤ P.gaussNorm absV (absV z) := P.gaussNorm_nonneg absV (absV.nonneg z)
  set g : ℝ≥0 := ⟨_, hg⟩
  have h : Valued.v (P.eval z) ≤ g := by
    rw [eval_eq_sum_range]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [← NNReal.coe_le_coe, map_mul, map_pow, NNReal.coe_mul, NNReal.coe_pow]
    exact P.le_gaussNorm absV (absV.nonneg z) i
  exact NNReal.coe_le_coe.2 h
theorem gaussNorm_X_sub_C_le {c : ℝ} (hc : 0 ≤ c) (r : Ω) :
    (X - C r).gaussNorm absV c ≤ max c (absV r) := by
  have h := isNonarchimedean_gaussNorm absV isNonarchimedean_absV hc X (-C r)
  rw [← sub_eq_add_neg] at h
  refine h.trans (max_le_max (le_of_eq ?_) (le_of_eq ?_))
  · rw [← monomial_one_one_eq_X, gaussNorm_monomial, absV.map_one, one_mul, pow_one]
  · rw [← C_neg, gaussNorm_C, absV.map_neg]
theorem gaussNorm_prod_le {D : ℝ} (hD : 0 < D) {Z : Ω} (s : Multiset Ω)
    (hs : ∀ r ∈ s, max D (absV r) ≤ absV (Z - r)) :
    (s.map fun r => X - C r).prod.gaussNorm absV D ≤ absV ((s.map fun r => Z - r).prod) := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, Multiset.map_zero, Multiset.prod_zero, ← C_1,
      gaussNorm_C]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      gaussNorm_mul isNonarchimedean_absV hD, absV.map_mul]
    exact mul_le_mul ((gaussNorm_X_sub_C_le hD.le a).trans (hs a (Multiset.mem_cons_self a s)))
      (ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)) (gaussNorm_nonneg absV _ hD.le)
      (absV.nonneg _)
theorem gaussNorm_le_absV_eval [IsAlgClosed Ω] {D : ℝ} (hD : 0 < D) {Z : Ω} (P : Polynomial Ω)
    (hP : ∀ r ∈ P.roots, max D (absV r) ≤ absV (Z - r)) :
    P.gaussNorm absV D ≤ absV (P.eval Z) := by
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P)
    IsAlgClosed.card_roots_eq_natDegree
  have hev : (P.roots.map fun r => X - C r).prod.eval Z = (P.roots.map fun r => Z - r).prod := by
    rw [eval_multiset_prod, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun r _ => by simp
  rw [← hfac, gaussNorm_mul isNonarchimedean_absV hD, gaussNorm_C, eval_mul, eval_C, hev,
    absV.map_mul]
  exact mul_le_mul_of_nonneg_left (gaussNorm_prod_le hD P.roots hP) (absV.nonneg _)
end Gauss
section Radius
open T3QuotedInputs
variable [IsAlgClosed Ω] {l L : Subfield Ω} {W : Ω}
theorem valuation_sub_ne_of_isAlgApprox
    (happrox : IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring l L) (hlL : l ≤ L)
    (hW : W ∈ L) {D : ℝ≥0} (hD : 0 < D)
    (hle : ∀ c : Ω, IsAlgebraic l c → D ≤ Valued.v (W - c)) {β : Ω} (hβ : IsAlgebraic l β) :
    Valued.v (W - β) ≠ D := by
  classical
  intro hWβ
  have he := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)
  have hβi : IsIntegral l β := hβ.isIntegral
  set f := minpoly l β with hf
  have hfm : f.Monic := minpoly.monic hβi
  have hf0 : f ≠ 0 := minpoly.ne_zero hβi
  have hfd : f.natDegree ≠ 0 := (minpoly.natDegree_pos hβi).ne'
  have hxL : aeval W f ∈ L := by
    rw [aeval_def, eval₂_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (hlL (f.coeff i).2) (pow_mem hW i)
  have hx0 : aeval W f ≠ 0 := fun h0 => by
    have := hle W ⟨f, hf0, h0⟩
    rw [sub_self, map_zero] at this
    exact absurd this (not_le.2 hD)
  obtain ⟨α, hα, hxα⟩ := happrox _ hxL hx0
  have hxα' : Valued.v (aeval W f - α) < Valued.v (aeval W f) := he.lt_iff_lt.2 hxα
  set Z := W - β with hZ
  set H₀ : Polynomial Ω := (f.map (algebraMap l Ω)).comp (X + C β) with hH₀
  set H : Polynomial Ω := H₀ - C α with hH
  have hevH₀ : ∀ y : Ω, H₀.eval y = aeval (y + β) f := fun y => by
    rw [hH₀, eval_comp, eval_add, eval_X, eval_C, eval_map, aeval_def]
  have hH₀Z : H₀.eval Z = aeval W f := by rw [hevH₀, hZ, sub_add_cancel]
  have hHZ : H.eval Z = aeval W f - α := by rw [hH, eval_sub, hH₀Z, eval_C]
  have hH₀0 : H₀.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, hevH₀, zero_add, hf, minpoly.aeval]
  have hHi : ∀ i, i ≠ 0 → H.coeff i = H₀.coeff i := fun i hi => by
    rw [hH, coeff_sub, coeff_C_of_ne_zero hi, sub_zero]
  have hroot : ∀ r ∈ H.roots, IsAlgebraic l (r + β) := fun r hr => by
    have h1 : H.eval r = 0 := (mem_roots'.1 hr).2
    rw [hH, eval_sub, eval_C, sub_eq_zero, hevH₀] at h1
    refine IsAlgebraic.of_aeval f hfd ?_ (h1 ▸ hα)
    rw [hfm.leadingCoeff]
    exact one_mem _
  have hcond : ∀ r ∈ H.roots, max (D : ℝ) (absV r) ≤ absV (Z - r) := fun r hr => by
    have h1 : D ≤ Valued.v (Z - r) := by
      have := hle _ (hroot r hr)
      rwa [show W - (r + β) = Z - r by rw [hZ]; ring] at this
    have h2 : Valued.v r ≤ Valued.v (Z - r) := by
      have := Valuation.map_sub (Valued.v : Valuation Ω ℝ≥0) Z (Z - r)
      rw [sub_sub_cancel] at this
      exact this.trans (max_le (by rw [hWβ]; exact h1) le_rfl)
    rw [absV_apply, absV_apply, ← NNReal.coe_max]
    exact NNReal.coe_le_coe.2 (max_le h1 h2)
  have hDr : (0 : ℝ) < D := NNReal.coe_pos.2 hD
  have hgH : H.gaussNorm absV D ≤ absV (aeval W f - α) := by
    rw [← hHZ]
    exact gaussNorm_le_absV_eval hDr H hcond
  have hxle : absV (aeval W f) ≤ H₀.gaussNorm absV D := by
    have := absV_eval_le_gaussNorm H₀ Z
    rwa [hH₀Z, absV_apply Z, hWβ] at this
  have hH₀H : H₀.gaussNorm absV D ≤ H.gaussNorm absV D := by
    obtain ⟨i, hi⟩ := H₀.exists_eq_gaussNorm absV (D : ℝ)
    rw [hi]
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [hH₀0, absV.map_zero, zero_mul]
      exact H.gaussNorm_nonneg absV hDr.le
    · rw [← hHi i hi0]
      exact H.le_gaussNorm absV hDr.le i
  have hfin := hxle.trans (hH₀H.trans hgH)
  rw [absV_apply, absV_apply] at hfin
  exact absurd (NNReal.coe_le_coe.1 hfin) (not_le.2 hxα')
variable [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
theorem exists_radius (hT : IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring l L)
    (hW : W ∈ L) (hcoord : (L : Set Ω) ⊆ closure (l⟮W⟯ : Set Ω)) :
    ∃ D : ℝ≥0, 0 < D ∧ (∀ c : Ω, IsAlgebraic l c → D < Valued.v (W - c)) ∧
      ∀ ε : ℝ≥0, D < ε → ∃ c : Ω, IsAlgebraic l c ∧ Valued.v (W - c) < ε := by
  have : Nonempty {c : Ω // IsAlgebraic l c} := ⟨⟨0, isAlgebraic_zero⟩⟩
  set D := ⨅ c : {c : Ω // IsAlgebraic l c}, Valued.v (W - c) with hDdef
  have hle : ∀ c : Ω, IsAlgebraic l c → D ≤ Valued.v (W - c) := fun c hc =>
    ciInf_le (OrderBot.bddBelow _) (⟨c, hc⟩ : {c : Ω // IsAlgebraic l c})
  have hnear : ∀ ε : ℝ≥0, D < ε → ∃ c : Ω, IsAlgebraic l c ∧ Valued.v (W - c) < ε :=
    fun ε hε => by
      obtain ⟨⟨c, hc⟩, h⟩ := exists_lt_of_ciInf_lt hε
      exact ⟨c, hc, h⟩
  have hD : 0 < D := by
    refine pos_iff_ne_zero.2 fun hD0 => ?_
    obtain ⟨z, hzL, hz, -⟩ := hT.coord
    apply hz
    rw [T3BaseChangeHR.isLimit_iff_mem_closure]
    set A : Subfield Ω := (algebraicClosure l Ω).toSubfield with hA
    set C : Subfield Ω := A.topologicalClosure with hC
    have hWC : W ∈ C := by
      change W ∈ closure (A : Set Ω)
      rw [T3PDegreeAtMostM.mem_closure_iff_valuation]
      intro ε hε
      obtain ⟨c, hc, hcε⟩ := hnear ε (by rw [hD0]; exact hε)
      exact ⟨c, mem_algebraicClosure_iff.2 hc, hcε⟩
    have hlC : ∀ x : l, algebraMap l Ω x ∈ C := fun x =>
      Subfield.le_topologicalClosure _ ((algebraicClosure l Ω).algebraMap_mem x)
    have hWC' : l⟮W⟯ ≤ C.toIntermediateField hlC := adjoin_simple_le_iff.2 hWC
    have hsub : closure (l⟮W⟯ : Set Ω) ⊆ closure (A : Set Ω) :=
      closure_minimal (fun x hx => hWC' hx) isClosed_closure
    exact closure_mono (fun x hx => mem_algebraicClosure_iff.1 hx) (hsub (hcoord hzL))
  exact ⟨D, hD, fun c hc => lt_of_le_of_ne (hle c hc)
    (valuation_sub_ne_of_isAlgApprox hT.approx hT.le hW hD hle hc).symm, hnear⟩
theorem exists_isSplitAt (hT : IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring l L)
    (hs : IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring l L) (hW : W ∈ L)
    (hcoord : (L : Set Ω) ⊆ closure (l⟮W⟯ : Set Ω)) : ∃ D : ℝ≥0, IsSplitAt l W D := by
  have he := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)
  obtain ⟨D, hD, hfar, hnear⟩ := exists_radius hT hW hcoord
  refine ⟨D, hD, hfar, fun ε hε => ?_⟩
  obtain ⟨α₁, hα₁, h₁⟩ := hnear ε hε
  obtain ⟨α₂, hα₂, h₂⟩ := hnear _ (hfar α₁ hα₁)
  obtain ⟨c, hc, hc'⟩ := hs W hW α₂ hα₂ (W - α₁) (he.lt_iff_lt.1 h₂)
  exact ⟨c, hc, (he.lt_iff_lt.2 hc').trans h₁⟩
end Radius
end T3SplitCoordinate
end Singularity
end

-- Singularity.Valuation.T3OrthogonalPerturb
section
open scoped NNReal Polynomial Topology
open Polynomial IntermediateField Module
namespace Singularity
namespace T3OrthogonalPerturb
open T3QuotedInputs T3PDegreeAtMostM
section Near
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] {e : ℝ≥0}
theorem valuation_eq_of_near (he : e < 1) {x x' : Ω}
    (h : Valued.v (x' - x) ≤ e * Valued.v x) : Valued.v x' = Valued.v x := by
  rcases eq_or_ne (Valued.v x) 0 with h0 | h0
  · have h1 : Valued.v (x' - x) = 0 := le_antisymm (by simpa [h0] using h) zero_le
    rw [(Valuation.zero_iff _).1 h0, sub_zero] at h1
    rw [h1, h0]
  · have hlt : Valued.v (x' - x) < Valued.v x :=
      h.trans_lt (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 h0) he)
    have := Valuation.map_add_eq_of_lt_left Valued.v hlt
    simpa using this
theorem near_mul (he : e < 1) {x x' y y' : Ω} (hx : Valued.v (x' - x) ≤ e * Valued.v x)
    (hy : Valued.v (y' - y) ≤ e * Valued.v y) :
    Valued.v (x' * y' - x * y) ≤ e * Valued.v (x * y) := by
  have hx' := valuation_eq_of_near he hx
  have h : x' * y' - x * y = x' * (y' - y) + (x' - x) * y := by ring
  rw [h, map_mul]
  apply Valuation.map_add_le
  · rw [map_mul, hx']
    calc Valued.v x * Valued.v (y' - y) ≤ Valued.v x * (e * Valued.v y) := by gcongr
      _ = e * (Valued.v x * Valued.v y) := by ring
  · rw [map_mul]
    calc Valued.v (x' - x) * Valued.v y ≤ e * Valued.v x * Valued.v y := by gcongr
      _ = e * (Valued.v x * Valued.v y) := by ring
theorem near_inv (he : e < 1) {x x' : Ω} (hx : Valued.v (x' - x) ≤ e * Valued.v x) :
    Valued.v (x'⁻¹ - x⁻¹) ≤ e * Valued.v x⁻¹ := by
  have hx' := valuation_eq_of_near he hx
  rcases eq_or_ne x 0 with rfl | h0
  · have : x' = 0 := by rw [map_zero, Valuation.zero_iff] at hx'; exact hx'
    simp [this]
  · have h0' : x' ≠ 0 := by
      intro h
      rw [h, map_zero, eq_comm, Valuation.zero_iff] at hx'
      exact h0 hx'
    have h : x'⁻¹ - x⁻¹ = (x' - x) * (-(x'⁻¹ * x⁻¹)) := by field_simp; ring
    have hv : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 h0
    rw [h, map_mul, Valuation.map_neg, map_mul, map_inv₀, map_inv₀, hx']
    calc Valued.v (x' - x) * ((Valued.v x)⁻¹ * (Valued.v x)⁻¹)
        ≤ e * Valued.v x * ((Valued.v x)⁻¹ * (Valued.v x)⁻¹) := by gcongr
      _ = e * (Valued.v x)⁻¹ := by
        rw [mul_assoc, ← mul_assoc (Valued.v x), mul_inv_cancel₀ hv, one_mul]
theorem near_multiset_prod (he : e < 1) {ι : Type*} (s : Multiset ι) (f f' : ι → Ω)
    (h : ∀ i ∈ s, Valued.v (f' i - f i) ≤ e * Valued.v (f i)) :
    Valued.v ((s.map f').prod - (s.map f).prod) ≤ e * Valued.v (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact near_mul he (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
theorem exists_ne_of_near {A B : Subfield Ω} (he : e < 1)
    (hnear : ∀ a ∈ A, ∃ b ∈ B, Valued.v (b - a) ≤ e * Valued.v a)
    (hAv : ∃ a ∈ A, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1) :
    ∃ b ∈ B, Valued.v b ≠ 0 ∧ Valued.v b ≠ 1 := by
  obtain ⟨a, ha, ha0, ha1⟩ := hAv
  obtain ⟨b, hb, hba⟩ := hnear a ha
  rw [← valuation_eq_of_near he hba] at ha0 ha1
  exact ⟨b, hb, ha0, ha1⟩
variable [IsAlgClosed Ω]
theorem near_aeval (he : e < 1) {F : Subfield Ω} {z z' : Ω}
    (hz : ∀ γ : Ω, IsAlgebraic F γ → Valued.v (z' - z) ≤ e * Valued.v (z - γ)) (P : F[X]) :
    Valued.v (aeval z' P - aeval z P) ≤ e * Valued.v (aeval z P) := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  set Q := P.map (algebraMap F Ω) with hQ
  have hev : ∀ w : Ω, aeval w P = Q.leadingCoeff * (Q.roots.map (w - ·)).prod := fun w => by
    rw [aeval_def, ← eval_map, (IsAlgClosed.splits Q).eval_eq_prod_roots]
  rw [hev z, hev z']
  refine near_mul he (by simp) (near_multiset_prod he _ _ _ fun α hα => ?_)
  have halg : IsAlgebraic F α := ⟨P, hP, by
    rw [hQ, mem_roots_map_of_injective (algebraMap F Ω).injective hP] at hα
    rwa [aeval_def]⟩
  have := hz α halg
  simpa using this
end Near
section Isometry
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω] {e : ℝ≥0}
theorem transcendental_of_le_dist {F : Subfield Ω} {z : Ω} {r : ℝ≥0} (hr : 0 < r)
    (hz : ∀ γ : Ω, IsAlgebraic F γ → r ≤ Valued.v (z - γ)) : Transcendental F z := fun h => by
  have := hz z h
  rw [sub_self, map_zero] at this
  exact absurd this (not_le.2 hr)
theorem le_dist_of_near (he : e < 1) {F : Subfield Ω} {z z' : Ω} {r : ℝ≥0}
    (hz : ∀ γ : Ω, IsAlgebraic F γ → r ≤ Valued.v (z - γ))
    (hzz : Valued.v (z' - z) ≤ e * r) : ∀ γ : Ω, IsAlgebraic F γ → r ≤ Valued.v (z' - γ) := by
  intro γ hγ
  have h1 : Valued.v ((z' - γ) - (z - γ)) ≤ e * Valued.v (z - γ) := by
    rw [sub_sub_sub_cancel_right]
    exact hzz.trans (by gcongr; exact hz γ hγ)
  rw [valuation_eq_of_near he h1]
  exact hz γ hγ
theorem exists_isometry_of_lt_dist {F : Subfield Ω} {z z' : Ω} {r : ℝ≥0} (hr : 0 < r)
    (hz : ∀ γ : Ω, IsAlgebraic F γ → r ≤ Valued.v (z - γ)) (he : e < 1)
    (hzz : Valued.v (z' - z) ≤ e * r) :
    ∃ φ : F⟮z⟯ ≃ₐ[F] F⟮z'⟯, (φ (AdjoinSimple.gen F z) : Ω) = z' ∧
      ∀ x : F⟮z⟯, Valued.v (φ x : Ω) = Valued.v (x : Ω) ∧
        Valued.v ((φ x : Ω) - x) ≤ e * Valued.v (x : Ω) := by
  have hT := transcendental_of_le_dist hr hz
  have hT' := transcendental_of_le_dist hr (le_dist_of_near he hz hzz)
  have hnear : ∀ γ : Ω, IsAlgebraic F γ → Valued.v (z' - z) ≤ e * Valued.v (z - γ) :=
    fun γ hγ => hzz.trans (by gcongr; exact hz γ hγ)
  refine ⟨(RatFunc.algEquivOfTranscendental z hT).symm.trans
    (RatFunc.algEquivOfTranscendental z' hT'), by simp, fun x => ?_⟩
  set u := (RatFunc.algEquivOfTranscendental z hT).symm x with hu
  have hx : (x : Ω) = aeval z u.num / aeval z u.denom := by
    rw [← RatFunc.algEquivOfTranscendental_apply z hT u, hu, AlgEquiv.apply_symm_apply]
  have hφ : ((((RatFunc.algEquivOfTranscendental z hT).symm.trans
      (RatFunc.algEquivOfTranscendental z' hT')) x : F⟮z'⟯) : Ω) =
      aeval z' u.num / aeval z' u.denom := by
    rw [← RatFunc.algEquivOfTranscendental_apply z' hT' u]
    rfl
  have hb : Valued.v (aeval z' u.num / aeval z' u.denom - aeval z u.num / aeval z u.denom) ≤
      e * Valued.v (aeval z u.num / aeval z u.denom) := by
    simp only [div_eq_mul_inv]
    exact near_mul he (near_aeval he hnear _) (near_inv he (near_aeval he hnear _))
  rw [hφ, hx]
  exact ⟨valuation_eq_of_near he hb, hb⟩
theorem coe_adjoin_simple (F : Subfield Ω) (z : Ω) :
    ((F⟮z⟯ : IntermediateField F Ω) : Set Ω) = Subfield.closure (insert z (F : Set Ω)) := by
  rw [← IntermediateField.coe_toSubfield, adjoin_toSubfield]
  congr 2
  ext w
  simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_insert_iff,
    SetLike.mem_coe]
  constructor
  · rintro (⟨a, rfl⟩ | rfl)
    · exact Or.inr a.2
    · exact Or.inl rfl
  · rintro (rfl | h)
    · exact Or.inr rfl
    · exact Or.inl ⟨⟨w, h⟩, rfl⟩
variable [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
theorem exists_near_of_lt_dist {F : Subfield Ω} {z z' : Ω} {r : ℝ≥0} (hr : 0 < r)
    (hz : ∀ γ : Ω, IsAlgebraic F γ → r ≤ Valued.v (z - γ)) (he : e < 1)
    (hzz : Valued.v (z' - z) ≤ e * r) :
    ∀ a ∈ adjoinClosure F z, ∃ b ∈ adjoinClosure F z', Valued.v (b - a) ≤ e * Valued.v a := by
  obtain ⟨φ, -, hφ⟩ := exists_isometry_of_lt_dist hr hz he hzz
  intro a ha
  rcases eq_or_ne (e * Valued.v a) 0 with h0 | h0
  · rcases mul_eq_zero.1 h0 with he0 | ha0
    · have hzz' : z' = z := by
        rw [he0, zero_mul] at hzz
        exact sub_eq_zero.1 ((Valuation.zero_iff _).1 (le_antisymm hzz zero_le))
      subst hzz'
      exact ⟨a, ha, by simp⟩
    · exact ⟨0, zero_mem _, by simp [(Valuation.zero_iff _).1 ha0]⟩
  · have hpos : 0 < e * Valued.v a := pos_iff_ne_zero.2 h0
    have ha' : a ∈ closure (Subfield.closure (insert z (F : Set Ω)) : Set Ω) := ha
    obtain ⟨c, hc, hac⟩ := mem_closure_iff_valuation.1 ha' _ hpos
    rw [← coe_adjoin_simple] at hc
    obtain ⟨-, hn⟩ := hφ ⟨c, hc⟩
    have hmem : ((φ ⟨c, hc⟩ : F⟮z'⟯) : Ω) ∈ Subfield.closure (insert z' (F : Set Ω)) := by
      rw [← SetLike.mem_coe, ← coe_adjoin_simple]
      exact (φ ⟨c, hc⟩).2
    refine ⟨φ ⟨c, hc⟩, Subfield.le_topologicalClosure _ hmem, ?_⟩
    have hca : Valued.v (c - a) ≤ e * Valued.v a := by
      rw [Valuation.map_sub_swap]
      exact hac.le
    have hvc : Valued.v c = Valued.v a := valuation_eq_of_near he hca
    have hsplit : (φ ⟨c, hc⟩ : Ω) - a = ((φ ⟨c, hc⟩ : Ω) - c) + (c - a) := by ring
    rw [hsplit]
    exact Valuation.map_add_le _ (hn.trans (by rw [hvc])) hca
end Isometry
section Orthogonal
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
theorem mem_of_mem_span {A L : Subfield Ω} (hAL : A ≤ L) {s : Set Ω} (hs : s ⊆ L) {ω : Ω}
    (h : ω ∈ Submodule.span A s) : ω ∈ L := by
  induction h using Submodule.span_induction with
  | mem x hx => exact hs hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact mul_mem (hAL a.2) hx
theorem finiteDimensional_of_subset_span {B L : Subfield Ω} (hBL : B ≤ L) {ι : Type*} [Fintype ι]
    (y : ι → Ω) (h : ∀ ω ∈ L, ω ∈ Submodule.span B (Set.range y)) :
    FiniteDimensional B (Subfield.extendScalars hBL) ∧
      finrank B (Subfield.extendScalars hBL) ≤ Fintype.card ι := by
  set V := Submodule.span B (Set.range y)
  let f : Subfield.extendScalars hBL →ₗ[B] V :=
    { toFun := fun ω => ⟨ω, h ω ω.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := fun a b hab =>
    Subtype.ext (congrArg (fun t : V => (t : Ω)) hab)
  haveI : FiniteDimensional B V := FiniteDimensional.span_of_finite B (Set.finite_range y)
  exact ⟨FiniteDimensional.of_injective f hf,
    (LinearMap.finrank_le_finrank_of_injective hf).trans (finrank_range_le_card y)⟩
theorem exists_span_of_finiteDimensional {A : Subfield Ω} (E : IntermediateField A Ω)
    [FiniteDimensional A E] :
    ∃ x : Fin (finrank A E) → Ω, (∀ i, x i ∈ E) ∧
      ∀ ω ∈ E, ω ∈ Submodule.span A (Set.range x) := by
  let b := Module.finBasis A E
  refine ⟨fun i => (b i : Ω), fun i => (b i).2, fun ω hω => ?_⟩
  have h1 : (⟨ω, hω⟩ : E) ∈ Submodule.span A (Set.range b) := by rw [b.span_eq]; trivial
  have h2 := Submodule.mem_map_of_mem (f := E.val.toLinearMap) h1
  rw [Submodule.map_span, ← Set.range_comp] at h2
  exact h2
variable [CompleteSpace Ω]
theorem isClosed_submodule {A : Subfield Ω} (hA : IsClosed (A : Set Ω))
    (hAv : ∃ a ∈ A, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1) (V : Submodule A Ω)
    [FiniteDimensional A V] : IsClosed (V : Set Ω) := by
  let := T3CompletionDegree.rankOne (Valued.v : Valuation Ω ℝ≥0)
  let : NormedField Ω := Valued.toNormedField Ω ℝ≥0
  obtain ⟨a, ha, ha0, ha1⟩ := hAv
  let : NontriviallyNormedField A := by
    refine NontriviallyNormedField.ofNormNeOne ⟨⟨a, ha⟩, ?_, ?_⟩
    · intro h
      have h' : a = 0 := congrArg Subtype.val h
      exact ha0 (by rw [h', map_zero])
    · show ‖a‖ ≠ 1
      rw [T3CompletionDegree.norm_eq]
      exact_mod_cast ha1
  have : CompleteSpace A := hA.completeSpace_coe
  exact V.closed_of_finiteDimensional
theorem exists_orthogonal_basis {A : Subfield Ω} (hA : IsClosed (A : Set Ω))
    (hAv : ∃ a ∈ A, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1) :
    ∀ {n : ℕ} {l : ℝ≥0}, 1 < l → ∀ x : Fin n → Ω, ∃ (m : ℕ) (y : Fin m → Ω),
      Submodule.span A (Set.range y) = Submodule.span A (Set.range x) ∧
      LinearIndependent A y ∧
      ∀ (c : Fin m → A) (i : Fin m),
        Valued.v ((c i : Ω) * y i) ≤ l * Valued.v (∑ j, (c j : Ω) * y j) := by
  intro n
  induction n with
  | zero =>
    intro l _ x
    refine ⟨0, Fin.elim0, ?_, linearIndependent_empty_type, fun c i => i.elim0⟩
    simp [Set.range_eq_empty]
  | succ n ih =>
    intro l hl x
    set l₁ := NNReal.sqrt l with hl₁def
    have hl₁ : 1 < l₁ := by
      rw [hl₁def, ← NNReal.sqrt_one]
      exact NNReal.sqrt_lt_sqrt.2 hl
    have hl₁l : l₁ * l₁ = l := NNReal.mul_self_sqrt l
    have hl₁le : l₁ ≤ l := by
      calc l₁ = l₁ * 1 := (mul_one _).symm
        _ ≤ l₁ * l₁ := by gcongr
        _ = l := hl₁l
    obtain ⟨m, y', hspan, hli, horth⟩ := ih hl₁ (Fin.init x)
    set S := Submodule.span A (Set.range y') with hS
    set w := x (Fin.last n) with hw
    have hrx : Set.range x = insert w (Set.range (Fin.init x)) := by
      have := Fin.range_snoc (Fin.init x) (x (Fin.last n))
      rwa [Fin.snoc_init_self] at this
    have hspanx : Submodule.span A (Set.range x) = Submodule.span A {w} ⊔ S := by
      rw [hrx, Submodule.span_insert, hspan]
    by_cases hwS : w ∈ S
    · refine ⟨m, y', ?_, hli, fun c i => (horth c i).trans (by gcongr)⟩
      rw [hspanx, sup_eq_right.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hwS)]
    · haveI : FiniteDimensional A S := FiniteDimensional.span_of_finite A (Set.finite_range y')
      have hSc : IsClosed (S : Set Ω) := isClosed_submodule hA hAv S
      have hwc : w ∉ closure (S : Set Ω) := by rwa [hSc.closure_eq]
      rw [mem_closure_iff_valuation] at hwc
      push_neg at hwc
      obtain ⟨ε, hε, hεS⟩ := hwc
      set s := ⨅ u : S, Valued.v (w - u) with hsdef
      have hs : ε ≤ s := le_ciInf fun u => hεS u u.2
      have hspos : 0 < s := hε.trans_le hs
      obtain ⟨u, hu⟩ : ∃ u : S, Valued.v (w - u) < l₁ * s :=
        exists_lt_of_ciInf_lt (lt_mul_of_one_lt_left hspos hl₁)
      have hfar : ∀ t ∈ S, Valued.v (w - u) ≤ l₁ * Valued.v ((w - u) + t) := by
        intro t ht
        have h1 : s ≤ Valued.v (w - ((u : Ω) - t)) :=
          ciInf_le (OrderBot.bddBelow _) (⟨(u : Ω) - t, S.sub_mem u.2 ht⟩ : S)
        calc Valued.v (w - u) ≤ l₁ * s := hu.le
          _ ≤ l₁ * Valued.v (w - ((u : Ω) - t)) := by gcongr
          _ = l₁ * Valued.v ((w - u) + t) := by ring_nf
      have hwu : w - u ∉ S := fun h => hwS (by simpa using S.add_mem h u.2)
      refine ⟨m + 1, Fin.snoc y' (w - u), ?_, ?_, fun c i => ?_⟩
      · rw [Fin.range_snoc, Submodule.span_insert, hspanx]
        apply le_antisymm
        · refine sup_le ?_ le_sup_right
          rw [Submodule.span_singleton_le_iff_mem]
          exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self w))
            (Submodule.mem_sup_right u.2)
        · refine sup_le ?_ le_sup_right
          rw [Submodule.span_singleton_le_iff_mem]
          have h5 : (w - u) + (u : Ω) ∈ Submodule.span A {w - u} ⊔ S :=
            Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
              (Submodule.mem_sup_right u.2)
          rwa [sub_add_cancel] at h5
      · exact linearIndependent_finSnoc.2 ⟨hli, hwu⟩
      · set U := ∑ j : Fin m, (c (Fin.castSucc j) : Ω) * y' j with hU
        have hUS : U ∈ S := Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ (c (Fin.castSucc j)) (Submodule.subset_span ⟨j, rfl⟩)
        have hX : ∑ j, (c j : Ω) * (Fin.snoc y' (w - u) : Fin (m + 1) → Ω) j =
            U + (c (Fin.last m) : Ω) * (w - u) := by
          rw [Fin.sum_univ_castSucc]
          simp [hU]
        rw [hX]
        have hlast : Valued.v ((c (Fin.last m) : Ω) * (w - u)) ≤
            l₁ * Valued.v (U + (c (Fin.last m) : Ω) * (w - u)) := by
          rcases eq_or_ne (c (Fin.last m)) 0 with h0 | h0
          · simp [h0]
          · have hc0 : (c (Fin.last m) : Ω) ≠ 0 := fun h => h0 (Subtype.ext h)
            have hmem : (c (Fin.last m) : Ω)⁻¹ * U ∈ S :=
              Submodule.smul_mem _ (c (Fin.last m))⁻¹ hUS
            have h2 := hfar _ hmem
            have h3 : U + (c (Fin.last m) : Ω) * (w - u) =
                (c (Fin.last m) : Ω) * ((w - u) + (c (Fin.last m) : Ω)⁻¹ * U) := by
              field_simp
              ring
            rw [h3, map_mul, map_mul]
            calc Valued.v (c (Fin.last m) : Ω) * Valued.v (w - u)
                ≤ Valued.v (c (Fin.last m) : Ω) *
                    (l₁ * Valued.v ((w - u) + (c (Fin.last m) : Ω)⁻¹ * U)) := by gcongr
              _ = l₁ * (Valued.v (c (Fin.last m) : Ω) *
                    Valued.v ((w - u) + (c (Fin.last m) : Ω)⁻¹ * U)) := by ring
        have hUle : Valued.v U ≤ l₁ * Valued.v (U + (c (Fin.last m) : Ω) * (w - u)) := by
          have h4 : U = (U + (c (Fin.last m) : Ω) * (w - u)) +
              (-((c (Fin.last m) : Ω) * (w - u))) := by ring
          conv_lhs => rw [h4]
          refine Valuation.map_add_le _ ?_ (by rw [Valuation.map_neg]; exact hlast)
          exact le_mul_of_one_le_left zero_le hl₁.le
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last]
          exact hlast.trans (by gcongr)
        · simp only [Fin.snoc_castSucc]
          calc Valued.v ((c (Fin.castSucc j) : Ω) * y' j) ≤ l₁ * Valued.v U :=
                horth (fun j => c (Fin.castSucc j)) j
            _ ≤ l₁ * (l₁ * Valued.v (U + (c (Fin.last m) : Ω) * (w - u))) := by gcongr
            _ = l * Valued.v (U + (c (Fin.last m) : Ω) * (w - u)) := by
              rw [← mul_assoc, hl₁l]
theorem finrank_le_of_near {A B L : Subfield Ω} (hAL : A ≤ L) (hBL : B ≤ L)
    (hA : IsClosed (A : Set Ω)) (hB : IsClosed (B : Set Ω))
    (hAv : ∃ a ∈ A, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1)
    [FiniteDimensional A (Subfield.extendScalars hAL)] {e : ℝ≥0} (he : e < 1)
    (hnear : ∀ a ∈ A, ∃ b ∈ B, Valued.v (b - a) ≤ e * Valued.v a) :
    FiniteDimensional B (Subfield.extendScalars hBL) ∧
      finrank B (Subfield.extendScalars hBL) ≤ finrank A (Subfield.extendScalars hAL) := by
  obtain ⟨x, hxL, hx⟩ := exists_span_of_finiteDimensional (Subfield.extendScalars hAL)
  obtain ⟨l, hl, hle⟩ := T3SplitCriterion.exists_one_lt_mul_lt he
  obtain ⟨m, y, hspan, hli, horth⟩ := exists_orthogonal_basis hA hAv hl x
  have hm : m ≤ finrank A (Subfield.extendScalars hAL) := by
    have h1 := finrank_span_eq_card hli
    rw [hspan, Fintype.card_fin] at h1
    have h2 := finrank_range_le_card (R := A) x
    rw [Fintype.card_fin] at h2
    calc m = finrank A (Submodule.span A (Set.range x)) := h1.symm
      _ ≤ _ := h2
  have hyA : ∀ ω ∈ L, ω ∈ Submodule.span A (Set.range y) := fun ω hω => hspan ▸ hx ω hω
  have hyL : ∀ i, y i ∈ L := fun i => mem_of_mem_span hAL (Set.range_subset_iff.2 fun j => hxL j)
    (hspan ▸ Submodule.subset_span ⟨i, rfl⟩)
  have hBv := exists_ne_of_near he hnear hAv
  set V := Submodule.span B (Set.range y) with hV
  haveI : FiniteDimensional B V := FiniteDimensional.span_of_finite B (Set.finite_range y)
  have hVc : IsClosed (V : Set Ω) := isClosed_submodule hB hBv V
  have hstep : ∀ ω ∈ L, ∃ ω' ∈ V, ω - ω' ∈ L ∧ Valued.v (ω - ω') ≤ l * e * Valued.v ω := by
    intro ω hω
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 (hyA ω hω)
    choose b hbB hb using fun i => hnear (c i) (c i).2
    have hmemL : ∑ i, (⟨b i, hbB i⟩ : B) • y i ∈ L :=
      sum_mem fun i _ => mul_mem (hBL (hbB i)) (hyL i)
    refine ⟨∑ i, (⟨b i, hbB i⟩ : B) • y i,
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩),
      sub_mem hω hmemL, ?_⟩
    have hdiff : ω - ∑ i, (⟨b i, hbB i⟩ : B) • y i = ∑ i, ((c i : Ω) - b i) * y i := by
      rw [← hc, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      show (c i : Ω) * y i - b i * y i = ((c i : Ω) - b i) * y i
      ring
    rw [hdiff, ← hc]
    apply Valuation.map_sum_le
    intro i _
    have h1 := hb i
    rw [Valuation.map_sub_swap] at h1
    calc Valued.v (((c i : Ω) - b i) * y i) = Valued.v ((c i : Ω) - b i) * Valued.v (y i) :=
          map_mul _ _ _
      _ ≤ e * Valued.v (c i : Ω) * Valued.v (y i) := by gcongr
      _ = e * Valued.v ((c i : Ω) * y i) := by rw [map_mul, mul_assoc]
      _ ≤ e * (l * Valued.v (∑ j, (c j : Ω) * y j)) := by gcongr; exact horth c i
      _ = l * e * Valued.v (∑ j, c j • y j) := by
        show _ = l * e * Valued.v (∑ j, (c j : Ω) * y j)
        ring
  have hiter : ∀ ω ∈ L, ∀ j : ℕ, ∃ u ∈ V, ω - u ∈ L ∧
      Valued.v (ω - u) ≤ (l * e) ^ j * Valued.v ω := by
    intro ω hω j
    induction j with
    | zero => exact ⟨0, zero_mem _, by simpa using hω, by simp⟩
    | succ j ih =>
      obtain ⟨u, huV, huL, hu⟩ := ih
      obtain ⟨u', hu'V, hu'L, hu'⟩ := hstep _ huL
      refine ⟨u + u', add_mem huV hu'V, by rw [← sub_sub]; exact hu'L, ?_⟩
      rw [← sub_sub]
      calc Valued.v (ω - u - u') ≤ l * e * Valued.v (ω - u) := hu'
        _ ≤ l * e * ((l * e) ^ j * Valued.v ω) := by gcongr
        _ = (l * e) ^ (j + 1) * Valued.v ω := by ring
  have hmemV : ∀ ω ∈ L, ω ∈ V := by
    intro ω hω
    rcases eq_or_ne (Valued.v ω) 0 with h0 | h0
    · rw [(Valuation.zero_iff _).1 h0]
      exact zero_mem _
    have hω' : ω ∈ closure (V : Set Ω) := by
      rw [mem_closure_iff_valuation]
      intro ε hε
      obtain ⟨j, hj⟩ := NNReal.exists_pow_lt_of_lt_one (div_pos hε (pos_iff_ne_zero.2 h0)) hle
      obtain ⟨u, huV, -, hu⟩ := hiter ω hω j
      refine ⟨u, huV, hu.trans_lt ?_⟩
      calc (l * e) ^ j * Valued.v ω < ε / Valued.v ω * Valued.v ω :=
            mul_lt_mul_of_pos_right hj (pos_iff_ne_zero.2 h0)
        _ = ε := div_mul_cancel₀ _ h0
    rw [hVc.closure_eq] at hω'
    exact hω'
  obtain ⟨hfd, hcard⟩ := finiteDimensional_of_subset_span hBL y hmemV
  rw [Fintype.card_fin] at hcard
  exact ⟨hfd, hcard.trans hm⟩
theorem finrank_eq_of_near {A B L : Subfield Ω} (hAL : A ≤ L) (hBL : B ≤ L)
    (hA : IsClosed (A : Set Ω)) (hB : IsClosed (B : Set Ω))
    (hAv : ∃ a ∈ A, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1)
    [FiniteDimensional A (Subfield.extendScalars hAL)] {e : ℝ≥0} (he : e < 1)
    (hAB : ∀ a ∈ A, ∃ b ∈ B, Valued.v (b - a) ≤ e * Valued.v a)
    (hBA : ∀ b ∈ B, ∃ a ∈ A, Valued.v (a - b) ≤ e * Valued.v b) :
    FiniteDimensional B (Subfield.extendScalars hBL) ∧
      finrank B (Subfield.extendScalars hBL) = finrank A (Subfield.extendScalars hAL) := by
  obtain ⟨hfd, h1⟩ := finrank_le_of_near hAL hBL hA hB hAv he hAB
  haveI := hfd
  obtain ⟨-, h2⟩ := finrank_le_of_near hBL hAL hB hA (exists_ne_of_near he hAB hAv) he hBA
  exact ⟨hfd, le_antisymm h1 h2⟩
end Orthogonal
section Corollary
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [CompleteSpace Ω]
theorem finrank_adjoinClosure_eq_of_lt_dist {F L : Subfield Ω}
    (hFv : ∃ a ∈ F, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1) {z z' : Ω} {r : ℝ≥0} (hr : 0 < r)
    (hz : ∀ γ : Ω, IsAlgebraic F γ → r ≤ Valued.v (z - γ)) (hzz : Valued.v (z' - z) < r)
    (hzL : adjoinClosure F z ≤ L) (hz'L : adjoinClosure F z' ≤ L)
    [FiniteDimensional (adjoinClosure F z) (Subfield.extendScalars hzL)] :
    FiniteDimensional (adjoinClosure F z') (Subfield.extendScalars hz'L) ∧
      finrank (adjoinClosure F z') (Subfield.extendScalars hz'L) =
        finrank (adjoinClosure F z) (Subfield.extendScalars hzL) := by
  have he : Valued.v (z' - z) / r < 1 := (div_lt_one hr).2 hzz
  have hzz' : Valued.v (z' - z) ≤ Valued.v (z' - z) / r * r := (div_mul_cancel₀ _ hr.ne').ge
  have hz' := le_dist_of_near he hz hzz'
  have hzz'' : Valued.v (z - z') ≤ Valued.v (z' - z) / r * r := by
    rw [Valuation.map_sub_swap]
    exact hzz'
  obtain ⟨a, ha, ha0, ha1⟩ := hFv
  exact finrank_eq_of_near hzL hz'L (isClosed_adjoinClosure _ _) (isClosed_adjoinClosure _ _)
    ⟨a, le_adjoinClosure _ _ ha, ha0, ha1⟩ he (exists_near_of_lt_dist hr hz he hzz')
    (exists_near_of_lt_dist hr hz' he hzz'')
end Corollary
end T3OrthogonalPerturb
end Singularity
end

-- Singularity.Valuation.T3GaussPoint
section
open scoped NNReal Polynomial
open Polynomial IntermediateField
namespace Singularity
namespace T3GaussPoint
open T3QuotedInputs T3SplitCoordinate
section Gauss
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] {k : Subfield Ω} {z : Ω} {r : ℝ≥0}
omit [Valued Ω ℝ≥0] in
theorem isAlgebraic_of_mem_roots_map (f : k[X]) {a : Ω} (ha : a ∈ (f.map (algebraMap k Ω)).roots) :
    IsAlgebraic k a := by
  have hf : f ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero, roots_zero] at ha
    exact Multiset.notMem_zero a ha
  refine ⟨f, hf, ?_⟩
  rw [aeval_def, eval₂_eq_eval_map]
  exact (mem_roots'.1 ha).2.eq_zero
theorem pow_card_lt_prod {r : ℝ≥0} :
    ∀ s : Multiset ℝ≥0, s ≠ 0 → (∀ x ∈ s, r < x) → r ^ Multiset.card s < s.prod := by
  intro s
  induction s using Multiset.induction_on with
  | empty => exact fun h => absurd rfl h
  | cons a s ih =>
    intro _ h
    rw [Multiset.card_cons, Multiset.prod_cons, pow_succ, mul_comm]
    rcases eq_or_ne s 0 with rfl | hs
    · simpa using h a (Multiset.mem_cons_self a 0)
    · exact mul_lt_mul'' (h a (Multiset.mem_cons_self a s))
        (ih hs fun x hx => h x (Multiset.mem_cons_of_mem hx)) zero_le zero_le
variable [IsAlgClosed Ω]
theorem valuation_taylor_coeff_mul_le (hr : ∀ c : Ω, IsAlgebraic k c → r ≤ Valued.v (z - c))
    (f : k[X]) (i : ℕ) :
    Valued.v ((taylor z (f.map (algebraMap k Ω))).coeff i) * r ^ i ≤ Valued.v (aeval z f) := by
  rw [aeval_def, eval₂_eq_eval_map]
  exact T3OneVariableBound.valuation_coeff_taylor_mul_le
    (fun a ha => hr a (isAlgebraic_of_mem_roots_map f ha)) i
theorem valuation_hasseDeriv_mul_le (hr : ∀ c : Ω, IsAlgebraic k c → r ≤ Valued.v (z - c))
    (f : k[X]) (i : ℕ) :
    Valued.v ((hasseDeriv i (f.map (algebraMap k Ω))).eval z) * r ^ i ≤ Valued.v (aeval z f) := by
  rw [← taylor_coeff]
  exact valuation_taylor_coeff_mul_le hr f i
omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] in
theorem taylor_coeff_natDegree_map (f : k[X]) :
    (taylor z (f.map (algebraMap k Ω))).coeff f.natDegree = (f.leadingCoeff : Ω) := by
  rw [← natDegree_map (algebraMap k Ω) (p := f), ← natDegree_taylor _ z, coeff_natDegree,
    leadingCoeff_taylor, leadingCoeff_map]
  rfl
theorem leadingCoeff_mul_pow_le_valuation_aeval
    (hr : ∀ c : Ω, IsAlgebraic k c → r ≤ Valued.v (z - c)) (f : k[X]) :
    Valued.v (f.leadingCoeff : Ω) * r ^ f.natDegree ≤ Valued.v (aeval z f) := by
  have h := valuation_taylor_coeff_mul_le hr f f.natDegree
  rwa [taylor_coeff_natDegree_map] at h
theorem valuation_aeval_eq_prod (f : k[X]) :
    Valued.v (aeval z f) = Valued.v (f.leadingCoeff : Ω) *
      ((f.map (algebraMap k Ω)).roots.map fun a => Valued.v (z - a)).prod := by
  set g := f.map (algebraMap k Ω) with hg
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := g)
    IsAlgClosed.card_roots_eq_natDegree
  have hev : aeval z f = (f.leadingCoeff : Ω) * (g.roots.map fun a => z - a).prod := by
    rw [aeval_def, eval₂_eq_eval_map, ← hg]
    conv_lhs => rw [← hfac]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, hg, leadingCoeff_map]
    congr 2
    exact Multiset.map_congr rfl fun a _ => by simp
  rw [hev, map_mul, map_multiset_prod, Multiset.map_map]
  rfl
theorem leadingCoeff_mul_pow_lt_valuation_aeval
    (hr : ∀ c : Ω, IsAlgebraic k c → r < Valued.v (z - c)) (f : k[X]) (hf : f.natDegree ≠ 0) :
    Valued.v (f.leadingCoeff : Ω) * r ^ f.natDegree < Valued.v (aeval z f) := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hf natDegree_zero
  have hlc : (f.leadingCoeff : Ω) ≠ 0 := by
    intro h
    exact leadingCoeff_ne_zero.2 hf0 (Subtype.ext h)
  have hcard : Multiset.card (f.map (algebraMap k Ω)).roots = f.natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
  rw [valuation_aeval_eq_prod]
  refine mul_lt_mul_of_pos_left ?_ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hlc))
  have hs : ((f.map (algebraMap k Ω)).roots.map fun a => Valued.v (z - a)) ≠ 0 := by
    intro h
    have := congrArg Multiset.card h
    rw [Multiset.card_map, hcard, Multiset.card_zero] at this
    exact hf this
  have h := pow_card_lt_prod _ hs fun x hx => by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
    exact hr a (isAlgebraic_of_mem_roots_map f ha)
  rwa [Multiset.card_map, hcard] at h
end Gauss
section Density
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] {k : Subfield Ω} {z : Ω} {r : ℝ≥0}
theorem isLimit_polynomial (hz : IsSplitAt k z r) {y : Ω}
    (hy : IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (Subfield.closure (insert z (k : Set Ω))) y) :
    IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (Set.range fun f : k[X] => aeval z f) y := by
  rw [T3BaseChangeHR.isLimit_iff_mem_closure, ← T3OrthogonalPerturb.coe_adjoin_simple] at hy
  rw [T3BaseChangeHR.isLimit_iff_mem_closure, T3PDegreeAtMostM.mem_closure_iff_valuation]
  intro ε hε
  obtain ⟨f, hf⟩ := hz.exists_aeval_lt_of_mem_closure hy hε
  exact ⟨aeval z f, ⟨f, rfl⟩, hf⟩
end Density
section PthRoot
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω] (p : ℕ) [hp : Fact p.Prime]
  [CharP Ω p] {k : Subfield Ω} {z : Ω} {r : ℝ≥0}
omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] hp in
theorem taylor_coeff_one_pow_sub (P Q : k[X]) :
    (taylor z ((P ^ p - X * Q ^ p).map (algebraMap k Ω))).coeff 1 = -(aeval z Q) ^ p := by
  rw [taylor_coeff_one, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_pow, Polynomial.map_X, derivative_sub, derivative_mul, derivative_X,
    derivative_pow, derivative_pow, CharP.cast_eq_zero, C_0]
  simp [eval_map_algebraMap]
theorem le_valuation_pow_sub_of_mem (hr : ∀ c : Ω, IsAlgebraic k c → r ≤ Valued.v (z - c)) {x : Ω}
    (hx : x ∈ Subfield.closure (insert z (k : Set Ω))) : r ≤ Valued.v (x ^ p - z) := by
  rw [← SetLike.mem_coe, ← T3OrthogonalPerturb.coe_adjoin_simple, SetLike.mem_coe] at hx
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff k x).1 hx
  by_cases hQ : aeval z Q = 0
  · rw [hQ, div_zero, zero_pow hp.out.ne_zero, zero_sub, Valuation.map_neg]
    simpa using hr 0 isAlgebraic_zero
  have h1 := valuation_taylor_coeff_mul_le hr (P ^ p - X * Q ^ p) 1
  rw [taylor_coeff_one_pow_sub, Valuation.map_neg, pow_one] at h1
  have hev : aeval z (P ^ p - X * Q ^ p) =
      (aeval z Q) ^ p * ((aeval z P / aeval z Q) ^ p - z) := by
    rw [map_sub, map_mul, map_pow, map_pow, aeval_X, div_pow]
    field_simp
  rw [hev, map_mul] at h1
  have hpos : 0 < Valued.v (aeval z Q ^ p) :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (pow_ne_zero _ hQ))
  exact le_of_mul_le_mul_left h1 hpos
variable [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
theorem le_valuation_pow_sub (hr : ∀ c : Ω, IsAlgebraic k c → r ≤ Valued.v (z - c)) {x : Ω}
    (hx : IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (Subfield.closure (insert z (k : Set Ω))) x) : r ≤ Valued.v (x ^ p - z) := by
  by_contra hlt
  rw [not_le] at hlt
  have hr0 : 0 < r := lt_of_le_of_lt zero_le hlt
  set ε : ℝ≥0 := min 1 (r / 2) with hεdef
  have hε : 0 < ε := lt_min one_pos (half_pos hr0)
  have hεr : ε ^ p < r :=
    (pow_le_of_le_one zero_le (min_le_left _ _) hp.out.ne_zero).trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self_iff.2 hr0))
  rw [T3BaseChangeHR.isLimit_iff_mem_closure, T3PDegreeAtMostM.mem_closure_iff_valuation] at hx
  obtain ⟨y, hy, hxy⟩ := hx ε hε
  have h1 := le_valuation_pow_sub_of_mem p hr hy
  have h2 : Valued.v (y ^ p - x ^ p) < r := by
    rw [← sub_pow_char, map_pow, Valuation.map_sub_swap]
    exact (pow_le_pow_left₀ zero_le hxy.le p).trans_lt hεr
  have h3 : Valued.v (y ^ p - z) < r := by
    rw [show y ^ p - z = (y ^ p - x ^ p) + (x ^ p - z) by ring]
    exact Valuation.map_add_lt _ h2 hlt
  exact absurd h1 (not_le.2 h3)
theorem pow_ne_of_isLimit (hr0 : 0 < r) (hr : ∀ c : Ω, IsAlgebraic k c → r ≤ Valued.v (z - c))
    {x : Ω} (hx : IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (Subfield.closure (insert z (k : Set Ω))) x) : x ^ p ≠ z := fun h => by
  have := le_valuation_pow_sub p hr hx
  rw [h, sub_self, map_zero] at this
  exact absurd this (not_le.2 hr0)
end PthRoot
end T3GaussPoint
end Singularity
end

-- Singularity.Valuation.T3CosetNormalForm
section
open scoped NNReal Polynomial Topology
open Polynomial Filter
namespace Singularity
namespace T3CosetNormalForm
open T3QuotedInputs T3SplitCoordinate T3PDegreeAtMostM T3CriticalCoset
section FrobSum
variable {Ω : Type*} [Field Ω] (p : ℕ)
def frobSum (x : ℕ → Ω) : ℕ → Ω
  | 0 => x 0
  | M + 1 => frobSum x M ^ p + x (M + 1)
variable [hp : Fact p.Prime] [CharP Ω p]
theorem frobSum_add (x y : ℕ → Ω) (M : ℕ) :
    frobSum p (fun n => x n + y n) M = frobSum p x M + frobSum p y M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    simp only [frobSum]
    rw [ih, add_pow_char]
    ring
theorem frobSum_telescope (e x : ℕ → Ω) (h0 : x 0 = -e 0)
    (hs : ∀ n, x (n + 1) = e n ^ p - e (n + 1)) (M : ℕ) : frobSum p x M = -e M := by
  induction M with
  | zero => exact h0
  | succ M ih =>
    have hneg : (-e M) ^ p = -e M ^ p := by
      simpa [frobenius_def] using map_neg (frobenius Ω p) (e M)
    rw [frobSum, ih, hs, hneg]
    ring
omit hp [CharP Ω p] in
theorem frobSum_eq_pow (x : ℕ → Ω) {N : ℕ} (hx : ∀ n, N < n → x n = 0) (d : ℕ) :
    frobSum p x (N + d) = frobSum p x N ^ p ^ d := by
  induction d with
  | zero => rw [add_zero, pow_zero, pow_one]
  | succ d ih =>
    rw [← add_assoc, frobSum, ih, hx (N + d + 1) (by omega), add_zero, ← pow_mul, ← pow_succ]
variable [Valued Ω ℝ≥0]
omit [CharP Ω p] in
theorem valuation_frobSum_mul_lt {x : ℕ → Ω} {ρ s : ℝ≥0} (hs : 1 ≤ s)
    (hx : ∀ n, Valued.v (x n) * ρ ^ p ^ n < s) (M : ℕ) :
    Valued.v (frobSum p x M) * ρ ^ p ^ M < s ^ p ^ M := by
  induction M with
  | zero => simpa [frobSum] using hx 0
  | succ M ih =>
    have h1 : Valued.v (frobSum p x M ^ p) * ρ ^ p ^ (M + 1) < s ^ p ^ (M + 1) := by
      rw [map_pow, pow_succ, pow_mul, pow_mul, ← mul_pow]
      exact pow_lt_pow_left₀ ih zero_le hp.out.ne_zero
    have h2 : Valued.v (x (M + 1)) * ρ ^ p ^ (M + 1) < s ^ p ^ (M + 1) :=
      (hx (M + 1)).trans_le (le_self_pow₀ hs (pow_ne_zero _ hp.out.ne_zero))
    rw [frobSum]
    refine (mul_le_mul_of_nonneg_right (Valuation.map_add _ _ _) zero_le).trans_lt ?_
    rw [max_mul_of_nonneg _ _ zero_le]
    exact max_lt h1 h2
end FrobSum
section Coeff
variable {Ω : Type*} [Field Ω] (p : ℕ) [hp : Fact p.Prime] [CharP Ω p]
theorem coeff_pow_char_mul (Q : Polynomial Ω) (n : ℕ) : (Q ^ p).coeff (p * n) = Q.coeff n ^ p := by
  rw [← map_frobenius_expand p Q, coeff_map, coeff_expand hp.out.pos]
  simp [Nat.mul_div_cancel_left n hp.out.pos, frobenius_def]
theorem coeff_pow_char_one (Q : Polynomial Ω) : (Q ^ p).coeff 1 = 0 := by
  rw [← map_frobenius_expand p Q, coeff_map, coeff_expand hp.out.pos]
  simp [hp.out.ne_one]
omit hp [CharP Ω p] in
noncomputable def tcoeff (z : Ω) (G : Polynomial Ω) (n : ℕ) : Ω :=
  (taylor z G).coeff (p ^ n)
theorem frobSum_tcoeff_add_pow_sub (z : Ω) (G H : Polynomial Ω) (M : ℕ) :
    frobSum p (tcoeff p z (G + H ^ p - H)) M =
      frobSum p (tcoeff p z G) M - (taylor z H).coeff (p ^ M) := by
  have h : tcoeff p z (G + H ^ p - H) =
      fun n => tcoeff p z G n + (tcoeff p z (H ^ p) n - tcoeff p z H n) := by
    funext n
    simp only [tcoeff, map_sub, map_add, coeff_add, coeff_sub]
    ring
  rw [h, frobSum_add, frobSum_telescope p (fun n => (taylor z H).coeff (p ^ n))
    (fun n => tcoeff p z (H ^ p) n - tcoeff p z H n)]
  · ring
  · simp only [tcoeff, pow_zero, taylor_pow, coeff_pow_char_one, zero_sub]
  · intro n
    simp only [tcoeff, taylor_pow]
    rw [pow_succ' p n, coeff_pow_char_mul p]
end Coeff
section FrobPoly
variable {Ω : Type*} [Field Ω] (p : ℕ) {k : Subfield Ω}
noncomputable def frobPoly (B : k[X]) : ℕ → k[X]
  | 0 => hasseDeriv 1 B
  | M + 1 => frobPoly B M ^ p + hasseDeriv (p ^ (M + 1)) B
theorem aeval_frobPoly (z : Ω) (B : k[X]) (M : ℕ) :
    aeval z (frobPoly p B M) = frobSum p (tcoeff p z (B.map (algebraMap k Ω))) M := by
  have h : ∀ n, aeval z (hasseDeriv (p ^ n) B) = tcoeff p z (B.map (algebraMap k Ω)) n := fun n => by
    rw [tcoeff, taylor_coeff, hasseDeriv_map, eval_map_algebraMap]
  induction M with
  | zero => simpa [frobPoly, frobSum] using h 0
  | succ M ih => rw [frobPoly, frobSum, map_add, map_pow, ih, h]
variable [hp : Fact p.Prime] [CharP Ω p]
theorem natDegree_frobPoly (B : k[X]) (hm : ¬ p ∣ B.natDegree) (M : ℕ) :
    (frobPoly p B M).natDegree = p ^ M * (B.natDegree - 1) ∧
      (frobPoly p B M).leadingCoeff = (B.leadingCoeff * B.natDegree) ^ p ^ M := by
  have : CharP k p := Subfield.charP k p
  obtain ⟨m', hm'⟩ : ∃ m', B.natDegree = m' + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    rw [h] at hm
    exact hm (dvd_zero p)
  have hB0 : B ≠ 0 := fun h => by
    rw [h, natDegree_zero] at hm'
    omega
  have hmk : (B.natDegree : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact hm
  have hlc : B.leadingCoeff * B.natDegree ≠ 0 := mul_ne_zero (leadingCoeff_ne_zero.2 hB0) hmk
  have hm1 : B.natDegree - 1 = m' := by omega
  rw [hm1]
  induction M with
  | zero =>
    rw [frobPoly, hasseDeriv_one', pow_zero, one_mul, pow_one]
    have hcoeff : (derivative B).coeff m' = B.leadingCoeff * B.natDegree := by
      rw [coeff_derivative, leadingCoeff, hm']
      push_cast
      ring
    have hdeg : (derivative B).natDegree = m' :=
      natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_derivative_le B).trans (by omega))
        (by rw [hcoeff]; exact hlc)
    refine ⟨hdeg, ?_⟩
    show (derivative B).coeff (derivative B).natDegree = _
    rw [hdeg, hcoeff]
  | succ M ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hpow1 : (frobPoly p B M ^ p).natDegree = p ^ (M + 1) * m' := by
      rw [natDegree_pow, ih1, pow_succ]
      ring
    have hpow2 : (frobPoly p B M ^ p).leadingCoeff = (B.leadingCoeff * B.natDegree) ^ p ^ (M + 1) := by
      rw [leadingCoeff_pow, ih2, ← pow_mul, ← pow_succ]
    rw [frobPoly]
    by_cases hD : hasseDeriv (p ^ (M + 1)) B = 0
    · rw [hD, add_zero]
      exact ⟨hpow1, hpow2⟩
    have hle : p ^ (M + 1) ≤ m' + 1 := by
      by_contra h
      exact hD (hasseDeriv_eq_zero_of_lt_natDegree B _ (by omega))
    have hq : 2 ≤ p ^ (M + 1) := hp.out.two_le.trans (le_self_pow hp.out.one_lt.le (Nat.succ_ne_zero M))
    have hDdeg := natDegree_hasseDeriv_le B (p ^ (M + 1))
    rw [hm'] at hDdeg
    have hmq : m' ≤ p ^ (M + 1) * m' := Nat.le_mul_of_pos_left m' (by omega)
    have hlt : (hasseDeriv (p ^ (M + 1)) B).natDegree < (frobPoly p B M ^ p).natDegree := by
      rw [hpow1]
      omega
    refine ⟨by rw [natDegree_add_eq_left_of_natDegree_lt hlt, hpow1], ?_⟩
    rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree hlt), hpow2]
end FrobPoly
section Leading
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] (p : ℕ) [hp : Fact p.Prime] [CharP Ω p]
  {k : Subfield Ω} {z : Ω} {ρ : ℝ≥0}
omit hp [CharP Ω p] in
theorem exists_aeval_near (hz : IsSplitAt k z ρ) {c : Ω} (hc : c ∈ adjoinClosure k z) {ε : ℝ≥0}
    (hε : 0 < ε) : ∃ C : k[X], Valued.v (aeval z C - c) < ε := by
  have h := T3GaussPoint.isLimit_polynomial hz (T3BaseChangeHR.isLimit_iff_mem_closure.2 hc)
  rw [T3BaseChangeHR.isLimit_iff_mem_closure, mem_closure_iff_valuation] at h
  obtain ⟨_, ⟨C, rfl⟩, hC⟩ := h ε hε
  exact ⟨C, by rw [Valuation.map_sub_swap]; exact hC⟩
omit [IsAlgClosed Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [CharP Ω p] in
theorem valuation_pow_sub_mul_lt {a δ : Ω} (ha : a = 0 ∨ a = 1) {s : ℝ≥0} (hδ1 : Valued.v δ ≤ 1)
    (hδ : Valued.v δ < s) : Valued.v (δ ^ p - a * δ) < s := by
  have h1 : Valued.v (δ ^ p) < s := by
    rw [map_pow]
    exact (pow_le_of_le_one zero_le hδ1 hp.out.ne_zero).trans_lt hδ
  rcases ha with rfl | rfl
  · simpa using h1
  · rw [one_mul]
    exact Valuation.map_sub_lt _ h1 hδ
theorem exists_poly_lt (hz : IsSplitAt k z ρ) {a : Ω} (ha : a = 0 ∨ a = 1) {a' : k}
    (ha' : (a' : Ω) = a) {B : k[X]} {s' : ℝ≥0} (hs' : 0 < s') {c : Ω}
    (hc : c ∈ adjoinClosure k z) (hcs : Valued.v (c ^ p - a * c + aeval z B) < s') :
    ∃ C : k[X], Valued.v (aeval z (B + C ^ p - Polynomial.C a' * C)) < s' := by
  obtain ⟨C, hC⟩ := exists_aeval_near hz hc (lt_min one_pos hs')
  refine ⟨C, ?_⟩
  set δ := aeval z C - c with hδ
  have he : aeval z (B + C ^ p - Polynomial.C a' * C) =
      (c ^ p - a * c + aeval z B) + (δ ^ p - a * δ) := by
    have hCz : aeval z C = c + δ := by rw [hδ]; ring
    rw [map_sub, map_add, map_mul, map_pow, aeval_C, hCz, add_pow_char]
    change aeval z B + (c ^ p + δ ^ p) - (a' : Ω) * (c + δ) = _
    rw [ha']
    ring
  rw [he]
  exact Valuation.map_add_lt _ hcs
    (valuation_pow_sub_mul_lt p ha (hC.le.trans (min_le_left _ _)) (hC.trans_le (min_le_right _ _)))
omit [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] in
theorem valuation_leadingCoeff_frobPoly (hz : IsSplitAt k z ρ) {B : k[X]} (hm : ¬ p ∣ B.natDegree)
    (M : ℕ) :
    Valued.v (B.leadingCoeff : Ω) ^ p ^ M * ρ ^ (p ^ M * (B.natDegree - 1)) ≤
        Valued.v (aeval z (frobPoly p B M)) ∧
      (2 ≤ B.natDegree → Valued.v (B.leadingCoeff : Ω) ^ p ^ M * ρ ^ (p ^ M * (B.natDegree - 1)) <
        Valued.v (aeval z (frobPoly p B M))) := by
  obtain ⟨hdeg, hlc⟩ := natDegree_frobPoly p B hm M
  have hv : Valued.v ((frobPoly p B M).leadingCoeff : Ω) = Valued.v (B.leadingCoeff : Ω) ^ p ^ M := by
    rw [hlc]
    push_cast
    rw [map_pow, map_mul, T3TameClosedField.valuation_natCast_eq_one p hm, mul_one]
  have h1 := T3GaussPoint.leadingCoeff_mul_pow_le_valuation_aeval (fun c hc => (hz.far c hc).le)
    (frobPoly p B M)
  rw [hv, hdeg] at h1
  refine ⟨h1, fun h2 => ?_⟩
  have hne : (frobPoly p B M).natDegree ≠ 0 := by
    rw [hdeg]
    exact mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) (by omega)
  have h3 := T3GaussPoint.leadingCoeff_mul_pow_lt_valuation_aeval hz.far (frobPoly p B M) hne
  rwa [hv, hdeg] at h3
theorem valuation_aeval_derivative_mul_le (hz : IsSplitAt k z ρ) {B : k[X]} {s : ℝ≥0}
    (hinf : ∀ s' : ℝ≥0, s < s' →
      ∃ c ∈ adjoinClosure k z, Valued.v (c ^ p - 0 * c + aeval z B) < s') :
    Valued.v (aeval z (derivative B)) * ρ ≤ s := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc, hcs⟩ := hinf _ hlt
  obtain ⟨C, hC⟩ := exists_poly_lt p hz (Or.inl rfl) (a' := 0) (by simp)
    (lt_of_le_of_lt zero_le hlt) hc hcs
  rw [map_zero, zero_mul, sub_zero] at hC
  have h := T3GaussPoint.valuation_hasseDeriv_mul_le (fun c hc => (hz.far c hc).le) (B + C ^ p) 1
  rw [hasseDeriv_one', pow_one, Polynomial.map_add, Polynomial.map_pow, derivative_add,
    derivative_pow, CharP.cast_eq_zero Ω p, C_0, zero_mul, zero_mul, add_zero, derivative_map,
    eval_map_algebraMap] at h
  exact absurd (h.trans_lt hC) (lt_irrefl _)
theorem valuation_aeval_frobPoly_mul_le (hz : IsSplitAt k z ρ) {B : k[X]}
    (hinf : ∀ s' : ℝ≥0, 1 < s' →
      ∃ c ∈ adjoinClosure k z, Valued.v (c ^ p - 1 * c + aeval z B) < s') :
    Valued.v (aeval z (frobPoly p B B.natDegree)) * ρ ^ p ^ B.natDegree ≤ 1 := by
  set m := B.natDegree
  set γ := aeval z (frobPoly p B m) with hγ
  by_contra hlt
  push Not at hlt
  have hev : ∀ᶠ t in 𝓝 (1 : ℝ≥0), t ^ p ^ m < Valued.v γ * ρ ^ p ^ m :=
    (continuous_pow (p ^ m)).continuousAt.eventually_lt continuousAt_const (by simpa using hlt)
  obtain ⟨s', hs'1, hs'⟩ := exists_gt_of_eventually hev
  obtain ⟨c, hc, hcs⟩ := hinf s' hs'1
  obtain ⟨C, hC⟩ := exists_poly_lt p hz (Or.inr rfl) (a' := 1) (by simp)
    (zero_lt_one.trans hs'1) hc hcs
  rw [map_one, one_mul] at hC
  set d := C.natDegree
  have hx : ∀ n, Valued.v (tcoeff p z ((B + C ^ p - C).map (algebraMap k Ω)) n) * ρ ^ p ^ n < s' :=
    fun n => (T3GaussPoint.valuation_taylor_coeff_mul_le (fun c hc => (hz.far c hc).le)
      (B + C ^ p - C) (p ^ n)).trans_lt hC
  have h1 := valuation_frobSum_mul_lt p hs'1.le hx (m + d)
  have hB0 : ∀ n, m < n → tcoeff p z (B.map (algebraMap k Ω)) n = 0 := fun n hn => by
    rw [tcoeff]
    refine coeff_eq_zero_of_natDegree_lt ?_
    rw [natDegree_taylor, natDegree_map]
    exact hn.trans (Nat.lt_pow_self hp.out.one_lt)
  have hC0 : (taylor z (C.map (algebraMap k Ω))).coeff (p ^ (m + d)) = 0 := by
    refine coeff_eq_zero_of_natDegree_lt ?_
    rw [natDegree_taylor, natDegree_map]
    have := Nat.lt_pow_self hp.out.one_lt (n := m + d)
    omega
  have h2 : frobSum p (tcoeff p z ((B + C ^ p - C).map (algebraMap k Ω))) (m + d) = γ ^ p ^ d := by
    rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, frobSum_tcoeff_add_pow_sub,
      hC0, sub_zero, frobSum_eq_pow p _ hB0, hγ, aeval_frobPoly]
  rw [h2, map_pow, pow_add, pow_mul, pow_mul, ← mul_pow] at h1
  exact absurd (lt_of_pow_lt_pow_left₀ _ zero_le h1) (not_lt.2 hs'.le)
theorem leadingCoeff_mul_pow_le_one (hz : IsSplitAt k z ρ) {B : k[X]} (hm : ¬ p ∣ B.natDegree)
    (hinf : ∀ s' : ℝ≥0, 1 < s' →
      ∃ c ∈ adjoinClosure k z, Valued.v (c ^ p - 1 * c + aeval z B) < s') :
    Valued.v (B.leadingCoeff : Ω) * ρ ^ B.natDegree ≤ 1 ∧
      (2 ≤ B.natDegree → Valued.v (B.leadingCoeff : Ω) * ρ ^ B.natDegree < 1) := by
  obtain ⟨m', hm'⟩ : ∃ m', B.natDegree = m' + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    rw [h] at hm
    exact hm (dvd_zero p)
  have h2 := valuation_aeval_frobPoly_mul_le p hz hinf
  obtain ⟨h3, h4⟩ := valuation_leadingCoeff_frobPoly p hz hm B.natDegree
  set q := p ^ B.natDegree with hq
  have hq0 : q ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have he : (Valued.v (B.leadingCoeff : Ω) * ρ ^ B.natDegree) ^ q =
      Valued.v (B.leadingCoeff : Ω) ^ q * ρ ^ (q * (B.natDegree - 1)) * ρ ^ q := by
    rw [hm', Nat.add_sub_cancel]
    ring
  refine ⟨?_, fun hm2 => ?_⟩
  · rw [← pow_le_one_iff_of_nonneg zero_le hq0, he]
    exact (mul_le_mul_of_nonneg_right h3 zero_le).trans h2
  · rw [← pow_lt_one_iff_of_nonneg zero_le hq0, he]
    exact (mul_lt_mul_of_pos_right (h4 hm2) (pow_pos hz.pos _)).trans_le h2
theorem leadingCoeff_mul_pow_le (hz : IsSplitAt k z ρ) {a : Ω} (ha : a = 0 ∨ a = 1) {s : ℝ≥0}
    (hs1 : a = 1 → s = 1) {B : k[X]} (hm : ¬ p ∣ B.natDegree)
    (hinf : ∀ s' : ℝ≥0, s < s' →
      ∃ c ∈ adjoinClosure k z, Valued.v (c ^ p - a * c + aeval z B) < s') :
    Valued.v (B.leadingCoeff : Ω) * ρ ^ B.natDegree ≤ s ∧
      (2 ≤ B.natDegree → Valued.v (B.leadingCoeff : Ω) * ρ ^ B.natDegree < s) := by
  rcases ha with rfl | rfl
  · obtain ⟨h3, h4⟩ := valuation_leadingCoeff_frobPoly p hz hm 0
    have h2 := valuation_aeval_derivative_mul_le p hz hinf
    rw [frobPoly, hasseDeriv_one', pow_zero, pow_one, one_mul] at h3 h4
    obtain ⟨m', hm'⟩ : ∃ m', B.natDegree = m' + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
      rw [h] at hm
      exact hm (dvd_zero p)
    rw [hm', Nat.add_sub_cancel] at h3 h4
    rw [hm', pow_succ, ← mul_assoc]
    refine ⟨(mul_le_mul_of_nonneg_right h3 zero_le).trans h2, fun hm2 => ?_⟩
    exact (mul_lt_mul_of_pos_right (h4 hm2) hz.pos).trans_le h2
  · rw [hs1 rfl] at hinf ⊢
    exact leadingCoeff_mul_pow_le_one p hz hm hinf
end Leading
section NormalForm
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] (p : ℕ) [hp : Fact p.Prime] [CharP Ω p]
theorem isCriticalCoset_move {K : Subfield Ω} {a b c d : Ω} {s : ℝ≥0}
    (hcos : IsCriticalCoset p K a b s) (hc : c ∈ K) (hd : Valued.v d < s) :
    IsCriticalCoset p K a (b + (c ^ p - a * c) + d) s := by
  have he : ∀ x : Ω, x ^ p - a * x + (b + (c ^ p - a * c) + d) =
      ((x + c) ^ p - a * (x + c) + b) + d := fun x => by
    rw [add_pow_char]
    ring
  refine ⟨fun x hx => ?_, fun s' hs' => ?_⟩
  · have h1 := hcos.1 (x + c) (add_mem hx hc)
    rw [he, Valuation.map_add_eq_of_lt_left _ (hd.trans h1)]
    exact h1
  · obtain ⟨y, hy, hys⟩ := hcos.2 s' hs'
    refine ⟨y - c, sub_mem hy hc, ?_⟩
    rw [he, sub_add_cancel, Valuation.map_add_eq_of_lt_left _ (hd.trans (hcos.1 y hy))]
    exact hys
omit [Valued Ω ℝ≥0] in
theorem pow_sub_mul_add_move (a b c d x : Ω) :
    x ^ p - a * x + (b + (c ^ p - a * c) + d) = ((x + c) ^ p - a * (x + c) + b) + d := by
  rw [add_pow_char]
  ring
variable [IsAlgClosed Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] {k : Subfield Ω} {z : Ω}
  {ρ : ℝ≥0}
theorem exists_move_poly (hz : IsSplitAt k z ρ) (hkp : ∀ x ∈ k, ∃ y ∈ k, y ^ p = x) {a : Ω}
    (ha : a = 0 ∨ a = 1) {s : ℝ≥0} (hs0 : 0 < s) (hs1 : a = 1 → s = 1) (B : k[X])
    (hcos : IsCriticalCoset p (adjoinClosure k z) a (aeval z B) s) :
    ∃ c ∈ adjoinClosure k z, ∃ d : Ω, Valued.v d < s ∧
      ∃ b₀ ∈ k, ∃ b₁ ∈ k, aeval z B + (c ^ p - a * c) + d = b₀ + b₁ * z := by
  obtain ⟨a', ha'⟩ : ∃ a' : k, (a' : Ω) = a := by
    rcases ha with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have hal : ∀ x : k, algebraMap k Ω x = x := fun _ => rfl
  have hzK : z ∈ adjoinClosure k z := mem_adjoinClosure k z
  have hkK : k ≤ adjoinClosure k z := le_adjoinClosure k z
  have hp0 : p ≠ 0 := hp.out.ne_zero
  obtain ⟨N, hN⟩ : ∃ N, B.natDegree = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing B with
  | _ m ih =>
    by_cases h1 : m ≤ 1
    · refine ⟨0, zero_mem _, 0, by rwa [map_zero], B.coeff 0, (B.coeff 0).2, B.coeff 1,
        (B.coeff 1).2, ?_⟩
      have hB1 : B.natDegree ≤ 1 := by omega
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hB1]
      simp only [map_add, map_mul, aeval_C, aeval_X, hal, zero_pow hp0, mul_zero, sub_zero,
        add_zero]
      ring
    push Not at h1
    have hB0 : B ≠ 0 := fun h => by
      rw [h, natDegree_zero] at hN
      omega
    have hlc : (B.leadingCoeff : Ω) ∈ k := (B.leadingCoeff).2
    by_cases hdvd : p ∣ m
    ·
      obtain ⟨e, he, hep⟩ := hkp _ (neg_mem hlc)
      set Q : k[X] := Polynomial.C ⟨e, he⟩ * X ^ (m / p) with hQ
      set B₁ : k[X] := B + Q ^ p - Polynomial.C a' * Q with hB₁
      have hc : e * z ^ (m / p) ∈ adjoinClosure k z := mul_mem (hkK he) (pow_mem hzK _)
      have hQz : aeval z Q = e * z ^ (m / p) := by
        rw [hQ, map_mul, map_pow, aeval_C, aeval_X, hal]
      have hB₁z : aeval z B₁ = aeval z B + ((e * z ^ (m / p)) ^ p - a * (e * z ^ (m / p))) := by
        rw [hB₁, map_sub, map_add, map_mul, map_pow, aeval_C, hQz, hal, ha']
        ring
      have hQp : Q ^ p = -Polynomial.C B.leadingCoeff * X ^ m := by
        have hek : (⟨e, he⟩ : k) ^ p = -B.leadingCoeff := Subtype.ext (by simpa using hep)
        rw [hQ, mul_pow, ← C_pow, hek, ← pow_mul, Nat.div_mul_cancel hdvd, C_neg]
      have hlead : B + Q ^ p = B.eraseLead := by
        have h := eraseLead_add_monomial_natDegree_leadingCoeff B
        rw [hN, ← C_mul_X_pow_eq_monomial] at h
        rw [hQp]
        linear_combination (-1 : k[X]) * h
      have hdeg : B₁.natDegree < m := by
        have h2 : (B + Q ^ p).natDegree < m := by
          rw [hlead]
          exact (eraseLead_natDegree_le B).trans_lt (by omega)
        have h3 : (Polynomial.C a' * Q).natDegree < m := by
          rw [hQ, ← mul_assoc, ← C_mul]
          exact (natDegree_C_mul_X_pow_le _ _).trans_lt (Nat.div_lt_self (by omega) hp.out.one_lt)
        rw [hB₁]
        exact (natDegree_sub_le _ _).trans_lt (max_lt h2 h3)
      have hcos₁ := isCriticalCoset_move p hcos hc (d := 0) (by rwa [map_zero])
      rw [add_zero, ← hB₁z] at hcos₁
      obtain ⟨c₁, hc₁, d₁, hd₁, b₀, hb₀, b₁, hb₁, heq⟩ := ih _ hdeg B₁ hcos₁ rfl
      refine ⟨e * z ^ (m / p) + c₁, add_mem hc hc₁, d₁, hd₁, b₀, hb₀, b₁, hb₁, ?_⟩
      rw [← heq, hB₁z, add_pow_char]
      ring
    ·
      have hlt := (leadingCoeff_mul_pow_le p hz ha hs1 (by rwa [hN]) hcos.2).2 (by omega)
      rw [hN] at hlt
      have hev : ∀ᶠ t in 𝓝 ρ, Valued.v (B.leadingCoeff : Ω) * t ^ m < s :=
        (continuousAt_const.mul (continuous_pow m).continuousAt).eventually_lt continuousAt_const hlt
      obtain ⟨ε, hρε, hε⟩ := exists_gt_of_eventually hev
      obtain ⟨z₀, hz₀, hzz₀⟩ := hz.near ε hρε
      set d : Ω := -(B.leadingCoeff : Ω) * (z - z₀) ^ m with hd
      have hdv : Valued.v d < s := by
        rw [hd, map_mul, Valuation.map_neg, map_pow]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hzz₀.le m) zero_le).trans_lt hε
      set B₁ : k[X] := B - Polynomial.C B.leadingCoeff * (X - Polynomial.C ⟨z₀, hz₀⟩) ^ m with hB₁
      have hB₁z : aeval z B₁ = aeval z B + d := by
        simp only [hB₁, hd, map_sub, map_mul, map_pow, aeval_C, aeval_X, hal]
        ring
      have hdeg : B₁.natDegree < m := by
        have hmon : ((X - Polynomial.C (⟨z₀, hz₀⟩ : k)) ^ m).Monic := (monic_X_sub_C _).pow m
        have hlc0 : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hB0
        have hd1 : (Polynomial.C B.leadingCoeff * (X - Polynomial.C (⟨z₀, hz₀⟩ : k)) ^ m).natDegree
            = m := by
          rw [natDegree_C_mul hlc0, natDegree_pow, natDegree_X_sub_C, mul_one]
        have hd2 : (Polynomial.C B.leadingCoeff * (X - Polynomial.C (⟨z₀, hz₀⟩ : k)) ^ m).leadingCoeff
            = B.leadingCoeff := by
          rw [leadingCoeff_mul, leadingCoeff_C, hmon.leadingCoeff, mul_one]
        by_cases hB₁0 : B₁ = 0
        · rw [hB₁0, natDegree_zero]
          omega
        have hq0 : Polynomial.C B.leadingCoeff * (X - Polynomial.C (⟨z₀, hz₀⟩ : k)) ^ m ≠ 0 :=
          fun h => by
            rw [h, natDegree_zero] at hd1
            omega
        have hlt' := degree_sub_lt_left (p := B)
          (q := Polynomial.C B.leadingCoeff * (X - Polynomial.C (⟨z₀, hz₀⟩ : k)) ^ m)
          (by rw [degree_eq_natDegree hB0, degree_eq_natDegree hq0, hd1, hN]) hB0 hd2.symm
        rw [← hB₁] at hlt'
        have := natDegree_lt_natDegree hB₁0 hlt'
        rwa [hN] at this
      have hcos₁ := isCriticalCoset_move p hcos (zero_mem _) hdv
      have e1 : aeval z B + ((0 : Ω) ^ p - a * 0) + d = aeval z B₁ := by
        rw [hB₁z, zero_pow hp0]
        ring
      rw [e1] at hcos₁
      obtain ⟨c₁, hc₁, d₁, hd₁, b₀, hb₀, b₁, hb₁, heq⟩ := ih _ hdeg B₁ hcos₁ rfl
      refine ⟨c₁, hc₁, d + d₁, Valuation.map_add_lt _ hdv hd₁, b₀, hb₀, b₁, hb₁, ?_⟩
      rw [← heq, hB₁z]
      ring
theorem exists_normalForm (hz : IsSplitAt k z ρ) (hkp : ∀ x ∈ k, ∃ y ∈ k, y ^ p = x) {a : Ω}
    (ha : a = 0 ∨ a = 1) {s : ℝ≥0} (hs0 : 0 < s) (hs1 : a = 1 → s = 1) {b : Ω}
    (hb : b ∈ adjoinClosure k z) (hcos : IsCriticalCoset p (adjoinClosure k z) a b s) :
    ∃ c ∈ adjoinClosure k z, ∃ d : Ω, Valued.v d < s ∧
      ∃ b₀ ∈ k, ∃ b₁ ∈ k, b + (c ^ p - a * c) + d = b₀ + b₁ * z := by
  obtain ⟨B, hB⟩ := exists_aeval_near hz hb hs0
  have hcos₁ := isCriticalCoset_move p hcos (zero_mem _) hB
  have e1 : b + ((0 : Ω) ^ p - a * 0) + (aeval z B - b) = aeval z B := by
    rw [zero_pow hp.out.ne_zero]
    ring
  rw [e1] at hcos₁
  obtain ⟨c, hc, d, hd, b₀, hb₀, b₁, hb₁, heq⟩ := exists_move_poly p hz hkp ha hs0 hs1 B hcos₁
  exact ⟨c, hc, (aeval z B - b) + d, Valuation.map_add_lt _ hB hd, b₀, hb₀, b₁, hb₁,
    by rw [← heq]; ring⟩
end NormalForm
end T3CosetNormalForm
end Singularity
end

-- Singularity.Valuation.T3TameClosureDescent
section
open scoped NNReal Polynomial Topology
open Polynomial IntermediateField Module
namespace Singularity
namespace T3TameClosureDescent
open T3QuotedInputs T3PDegreeAtMostM T3OrthogonalPerturb
section Finite
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω] [CompleteSpace Ω]
variable [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
omit [IsAlgClosed Ω] in
theorem isClosed_of_finiteDimensional {A L : Subfield Ω} (hAL : A ≤ L)
    (hA : IsClosed (A : Set Ω)) (hAv : ∃ a ∈ A, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1)
    [FiniteDimensional A (Subfield.extendScalars hAL)] : IsClosed (L : Set Ω) := by
  obtain ⟨x, hxL, hx⟩ := exists_span_of_finiteDimensional (Subfield.extendScalars hAL)
  have hV : (L : Set Ω) = (Submodule.span A (Set.range x) : Set Ω) := by
    ext ω
    refine ⟨fun hω => hx ω hω, fun hω => mem_of_mem_span hAL ?_ hω⟩
    rintro _ ⟨i, rfl⟩
    exact hxL i
  have : FiniteDimensional A (Submodule.span A (Set.range x)) :=
    FiniteDimensional.span_of_finite A (Set.finite_range x)
  rw [hV]
  exact isClosed_submodule hA hAv _
end Finite
end T3TameClosureDescent
end Singularity
end

-- Singularity.Valuation.T3TypeFourSplit
section
open scoped NNReal Polynomial Topology
open Polynomial IntermediateField
namespace Singularity
namespace T3TypeFourSplit
open T3QuotedInputs T3PDegreeAtMostM T3SplitCriterion T3AxSenTate T3OrthogonalPerturb
  T3TameClosureDescent
universe u
section Values
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0]
theorem valuationSubring_lt_iff {x y : Ω} :
    (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation x <
        (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation y ↔
      Valued.v x < Valued.v y :=
  (Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)).lt_iff_lt.symm
variable [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
end Values
end T3TypeFourSplit
end Singularity
end

-- Singularity.Valuation.T3TypeFourTower
section
open scoped NNReal Polynomial
open Polynomial IntermediateField Module
namespace Singularity
namespace T3TypeFourTower
open T3QuotedInputs T3PDegreeAtMostM T3SplitCoordinate
universe u
def GeneratorStepStatement (p : ℕ) (Ω : Type*) [Field Ω] [Valued Ω ℝ≥0] : Prop :=
  ∀ (k E : Subfield Ω) (t : Ω) (D : ℝ≥0),
    (∀ a ∈ k, ∃ b ∈ k, b ^ p = a) →
    IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k →
    IsClosed (E : Set Ω) → k ≤ E →
    IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring k E →
    IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring k E →
    IsSplitAt k t D → adjoinClosure k t ≤ E →
    Subfield.relfinrank (adjoinClosure k t) E = p →
    ∃ T ∈ E, E ≤ adjoinClosure k T
section Closure
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
theorem isAlgApprox_topologicalClosure {k L : Subfield Ω}
    (h : IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring k L) :
    IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring k L.topologicalClosure := by
  intro x hx hx0
  have hx' : x ∈ closure (L : Set Ω) := hx
  have hv0 : 0 < Valued.v x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0)
  obtain ⟨y, hyL, hxy⟩ := mem_closure_iff_valuation.1 hx' _ hv0
  have hvy : Valued.v y = Valued.v x := Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hvy
    exact hv0.ne' hvy.symm
  obtain ⟨α, hα, hyα⟩ := h y hyL hy0
  have hyα' : Valued.v (y - α) < Valued.v y := T3TypeFourSplit.valuationSubring_lt_iff.1 hyα
  refine ⟨α, hα, T3TypeFourSplit.valuationSubring_lt_iff.2 ?_⟩
  have hsum : x - α = (x - y) + (y - α) := by ring
  rw [hsum]
  exact Valuation.map_add_lt _ hxy (hyα'.trans_eq hvy)
theorem isSplitOver_topologicalClosure {k L : Subfield Ω}
    (h : IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring k L) :
    IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring k L.topologicalClosure := by
  intro T hT α hα z hTz
  have hT' : T ∈ closure (L : Set Ω) := hT
  have hTz' : Valued.v (T - α) < Valued.v z := T3TypeFourSplit.valuationSubring_lt_iff.1 hTz
  have hz0 : 0 < Valued.v z := lt_of_le_of_lt zero_le hTz'
  obtain ⟨T', hT'L, hTT'⟩ := mem_closure_iff_valuation.1 hT' _ hz0
  have h1 : Valued.v (T' - α) < Valued.v z :=
    valuation_sub_lt (by rwa [Valuation.map_sub_swap]) hTz'
  obtain ⟨c, hc, hT'c⟩ := h T' hT'L α hα z (T3TypeFourSplit.valuationSubring_lt_iff.2 h1)
  exact ⟨c, hc, T3TypeFourSplit.valuationSubring_lt_iff.2
    (valuation_sub_lt hTT' (T3TypeFourSplit.valuationSubring_lt_iff.1 hT'c))⟩
end Closure
section StepZero
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
omit [IsAlgClosed Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] in
theorem exists_valuation_ne_of_isSplitAt {l : Subfield Ω} {T : Ω} {D : ℝ≥0}
    (hT : IsSplitAt l T D) : ∃ x ∈ l, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1 := by
  obtain ⟨c₁, hc₁, -⟩ := hT.near (D + 1) (lt_add_one D)
  have d₁ := hT.far c₁ (isAlgebraic_of_mem hc₁)
  obtain ⟨c₂, hc₂, h₂⟩ := hT.near _ d₁
  have d₂ := hT.far c₂ (isAlgebraic_of_mem hc₂)
  obtain ⟨c₃, hc₃, h₃⟩ := hT.near _ d₂
  have e₁ : Valued.v (c₂ - c₁) = Valued.v (T - c₁) := by
    have hs : Valued.v (c₂ - T) = Valued.v (T - c₂) := Valuation.map_sub_swap _ _ _
    exact T3SplitCoordinate.valuation_sub_eq_of_lt (hs.trans_lt h₂)
  have e₂ : Valued.v (c₃ - c₂) = Valued.v (T - c₂) := by
    have hs : Valued.v (c₃ - T) = Valued.v (T - c₃) := Valuation.map_sub_swap _ _ _
    exact T3SplitCoordinate.valuation_sub_eq_of_lt (hs.trans_lt h₃)
  have p₁ : Valued.v (T - c₁) ≠ 0 := (hT.pos.trans d₁).ne'
  have p₂ : Valued.v (T - c₂) ≠ 0 := (hT.pos.trans d₂).ne'
  by_cases h1 : Valued.v (T - c₁) = 1
  · refine ⟨c₃ - c₂, sub_mem hc₃ hc₂, by rw [e₂]; exact p₂, ?_⟩
    rw [e₂]
    exact (h1 ▸ h₂).ne
  · exact ⟨c₂ - c₁, sub_mem hc₂ hc₁, by rw [e₁]; exact p₁, by rw [e₁]; exact h1⟩
theorem exists_isSplitAt_of_mem_adjoinClosure {k E : Subfield Ω} (hkE : k ≤ E)
    (hEc : IsClosed (E : Set Ω))
    (happrox : IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring k E)
    (hs : IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring k E) {z T : Ω} (hTE : T ∈ E)
    (hz : ¬ IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring {x | IsAlgebraic k x} z)
    (hzT : z ∈ adjoinClosure k T) : ∃ D : ℝ≥0, IsSplitAt k T D := by
  have hTE' : adjoinClosure k T ≤ E := adjoinClosure_le hkE hTE hEc
  have hT : ¬ IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring {x | IsAlgebraic k x} T := by
    intro hlim
    apply hz
    set C : Subfield Ω := (algebraicClosure k Ω).toSubfield.topologicalClosure with hC
    have hset : {x | IsAlgebraic k x} = ((algebraicClosure k Ω).toSubfield : Set Ω) := by
      ext x
      exact mem_algebraicClosure_iff.symm
    have hkC : k ≤ C := fun x hx => Subfield.le_topologicalClosure _
      ((algebraicClosure k Ω).algebraMap_mem ⟨x, hx⟩)
    have hTC : T ∈ C := by
      rw [T3BaseChangeHR.isLimit_iff_mem_closure, hset] at hlim
      exact hlim
    have hzC : z ∈ C := adjoinClosure_le hkC hTC (Subfield.isClosed_topologicalClosure _) hzT
    rw [T3BaseChangeHR.isLimit_iff_mem_closure, hset]
    exact hzC
  have h4 : IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring k (adjoinClosure k T) :=
    ⟨le_adjoinClosure k T, ⟨T, mem_adjoinClosure k T, hT, ∅, by simp, fun y hy =>
      Subfield.subset_closure (Or.inr (T3BaseChangeHR.isLimit_iff_mem_closure.2 hy))⟩,
      T3TameClosedField.isAlgApprox_of_le happrox hTE'⟩
  have hcoord : (adjoinClosure k T : Set Ω) ⊆ closure (k⟮T⟯ : Set Ω) := by
    have hle : Subfield.closure (insert T (k : Set Ω)) ≤ (k⟮T⟯).toSubfield :=
      Subfield.closure_le.2 (Set.insert_subset (mem_adjoin_simple_self k T)
        fun x hx => (k⟮T⟯).algebraMap_mem ⟨x, hx⟩)
    exact closure_mono hle
  exact exists_isSplitAt h4 (fun x hx => hs x (hTE' hx)) (mem_adjoinClosure k T) hcoord
end StepZero
section Tower
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [CompleteSpace Ω]
omit [IsAlgClosed Ω] in
theorem finiteDimensional_topologicalClosure_of_coord {k L : Subfield Ω}
    (hkv : ∃ a ∈ k, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1) {z : Ω}
    (hzL : adjoinClosure k z ≤ L.topologicalClosure) {G : Finset Ω}
    (hG : ∀ g ∈ G, g ∈ L ∧ ∃ f : Polynomial Ω, f ≠ 0 ∧
      (∀ i, IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
        (Subfield.closure (insert z (k : Set Ω))) (f.coeff i)) ∧ f.eval g = 0)
    (hLG : ∀ y ∈ L, y ∈ Subfield.closure ((G : Set Ω) ∪
      {x | IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
        (Subfield.closure (insert z (k : Set Ω))) x})) :
    FiniteDimensional (adjoinClosure k z) (Subfield.extendScalars hzL) := by
  set Mz := adjoinClosure k z with hMz
  have hmem : ∀ x, IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (Subfield.closure (insert z (k : Set Ω))) x → x ∈ Mz := fun x hx =>
    T3BaseChangeHR.isLimit_iff_mem_closure.1 hx
  have hGint : ∀ g ∈ (G : Set Ω), IsIntegral Mz g := fun g hg => by
    obtain ⟨-, f, hf0, hfc, hfg⟩ := hG g hg
    have hlift : f ∈ Polynomial.lifts (algebraMap Mz Ω) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      exact fun n => ⟨⟨_, hmem _ (hfc n)⟩, rfl⟩
    obtain ⟨q, hq⟩ := (Polynomial.mem_lifts f).1 hlift
    refine IsAlgebraic.isIntegral ⟨q, ?_, ?_⟩
    · rintro rfl
      exact hf0 (by rw [← hq, Polynomial.map_zero])
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq, hfg]
  let E : IntermediateField Mz Ω := IntermediateField.adjoin Mz (G : Set Ω)
  have : FiniteDimensional Mz E := IntermediateField.finiteDimensional_adjoin hGint
  have hle : L ≤ E.toSubfield := fun ω hω => by
    have h2 : Subfield.closure ((G : Set Ω) ∪ {x | IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
        (Subfield.closure (insert z (k : Set Ω))) x}) ≤ E.toSubfield := by
      rw [Subfield.closure_le]
      rintro x (hx | hx)
      · exact IntermediateField.subset_adjoin Mz _ hx
      · exact E.algebraMap_mem ⟨x, hmem x hx⟩
    exact h2 (hLG ω hω)
  have hME : Mz ≤ E.toSubfield := fun a ha => E.algebraMap_mem ⟨a, ha⟩
  have hext : Subfield.extendScalars hME = E := IntermediateField.ext fun _ => Iff.rfl
  have : FiniteDimensional Mz (Subfield.extendScalars hME) := by
    rw [hext]
    infer_instance
  have hMv : ∃ a ∈ Mz, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1 := by
    obtain ⟨a, ha, h⟩ := hkv
    exact ⟨a, le_adjoinClosure k z ha, h⟩
  have hEc : IsClosed (E.toSubfield : Set Ω) :=
    T3TameClosureDescent.isClosed_of_finiteDimensional hME (isClosed_adjoinClosure k z) hMv
  have hLE : L.topologicalClosure ≤ E.toSubfield := Subfield.topologicalClosure_minimal L hle hEc
  obtain ⟨x, -, hx⟩ := T3OrthogonalPerturb.exists_span_of_finiteDimensional E
  exact (T3OrthogonalPerturb.finiteDimensional_of_subset_span hzL x fun ω hω => hx ω (hLE hω)).1
variable (p : ℕ) [Fact p.Prime] [CharP Ω p]
theorem exists_eq_adjoinClosure_of_step (hstep : GeneratorStepStatement p Ω) {k E : Subfield Ω}
    (hkp : ∀ a ∈ k, ∃ b ∈ k, b ^ p = a)
    (hkt : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k)
    (hkv : ∃ a ∈ k, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1) (hkE : k ≤ E) (hEc : IsClosed (E : Set Ω))
    (happrox : IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring k E)
    (hs : IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring k E) {z : Ω}
    (hz : ¬ IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring {x | IsAlgebraic k x} z)
    {t : Ω} (htE : t ∈ E) (hzt : z ∈ adjoinClosure k t)
    (hfin : Subfield.relfinrank (adjoinClosure k t) E ≠ 0) :
    ∃ T ∈ E, E = adjoinClosure k T := by
  obtain ⟨N, hN⟩ : ∃ N, Subfield.relfinrank (adjoinClosure k t) E = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing t with
  | _ N ih =>
    set K := adjoinClosure k t with hK
    have hKE : K ≤ E := adjoinClosure_le hkE htE hEc
    by_cases hEK : E ≤ K
    · exact ⟨t, htE, le_antisymm hEK hKE⟩
    have hint : ∀ x ∈ E, IsIntegral K x := by
      rw [Subfield.relfinrank_eq_finrank_of_le hKE] at hfin
      have : FiniteDimensional K (Subfield.extendScalars hKE) :=
        Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hfin)
      intro x hx
      exact (IsIntegral.of_finite K (⟨x, hx⟩ : Subfield.extendScalars hKE)).map
        (IntermediateField.val _)
    have hKc : IsClosed (K : Set Ω) := isClosed_adjoinClosure k t
    have hKv : ∃ a ∈ K, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1 := by
      obtain ⟨a, ha, h⟩ := hkv
      exact ⟨a, le_adjoinClosure k t ha, h⟩
    have hH := T3ClosurePDegree.isHenselianIn_of_isClosed hKc hKv
    have hKt := T3TameClosedField.isTameClosed_of_isAlgApprox hkt (le_adjoinClosure k t)
      (T3TameClosedField.isAlgApprox_of_le happrox hKE) hH
    obtain ⟨E₁, hKE₁, hE₁E, hp₁⟩ := T3TameClosedField.exists_le_relfinrank_eq (p := p) hKt hH hKE hint hEK
    have hp0 : Subfield.relfinrank K E₁ ≠ 0 := by
      rw [hp₁]
      exact (Fact.out : p.Prime).ne_zero
    have : FiniteDimensional K (Subfield.extendScalars hKE₁) := by
      rw [Subfield.relfinrank_eq_finrank_of_le hKE₁] at hp0
      exact Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hp0)
    have hE₁c : IsClosed (E₁ : Set Ω) :=
      T3TameClosureDescent.isClosed_of_finiteDimensional hKE₁ hKc hKv
    have hkE₁ : k ≤ E₁ := (le_adjoinClosure k t).trans hKE₁
    obtain ⟨D, hD⟩ := exists_isSplitAt_of_mem_adjoinClosure hkE hEc happrox hs htE hz hzt
    obtain ⟨T, hTE₁, hE₁T⟩ := hstep k E₁ t D hkp hkt hE₁c hkE₁
      (T3TameClosedField.isAlgApprox_of_le happrox hE₁E) (fun x hx => hs x (hE₁E hx)) hD hKE₁ hp₁
    have hTeq : adjoinClosure k T = E₁ := le_antisymm (adjoinClosure_le hkE₁ hTE₁ hE₁c) hE₁T
    have hmul := Subfield.relfinrank_mul_relfinrank hKE₁ hE₁E
    rw [hp₁, hN] at hmul
    have hne : Subfield.relfinrank E₁ E ≠ 0 := by
      intro h
      rw [h, mul_zero] at hmul
      exact hfin (hN.trans hmul.symm)
    have hlt : Subfield.relfinrank E₁ E < N := by
      rw [← hmul]
      exact lt_mul_left (Nat.pos_of_ne_zero hne) (Fact.out : p.Prime).one_lt
    have hzT : z ∈ adjoinClosure k T := by
      rw [hTeq]
      exact hKE₁ hzt
    have hneT : Subfield.relfinrank (adjoinClosure k T) E ≠ 0 := by
      rw [hTeq]
      exact hne
    exact ih _ hlt (hE₁E hTE₁) hzT hneT (by rw [hTeq])
theorem exists_generator_of_step (hstep : GeneratorStepStatement p Ω) (k' L : Subfield Ω)
    (hkp : ∀ a ∈ k', ∃ b ∈ k', b ^ p = a)
    (hkt : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k')
    (hT : IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' L)
    (hs : IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' L) :
    ∃ t ∈ L, ∀ y ∈ L, IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (Subfield.closure (insert t (k' : Set Ω))) y := by
  obtain ⟨z, hzL, hz, G, hG, hLG⟩ := hT.coord
  set Lc := L.topologicalClosure with hLc
  have hLcc : IsClosed (Lc : Set Ω) := Subfield.isClosed_topologicalClosure L
  have hLLc : L ≤ Lc := Subfield.le_topologicalClosure L
  have hkLc : k' ≤ Lc := hT.le.trans hLLc
  have happrox : IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' Lc :=
    isAlgApprox_topologicalClosure hT.approx
  have hsc : IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' Lc :=
    isSplitOver_topologicalClosure hs
  have hzLc : z ∈ Lc := hLLc hzL
  obtain ⟨D₀, hD₀⟩ :=
    exists_isSplitAt_of_mem_adjoinClosure hkLc hLcc happrox hsc hzLc hz (mem_adjoinClosure k' z)
  have hkv := exists_valuation_ne_of_isSplitAt hD₀
  have hzLc' : adjoinClosure k' z ≤ Lc := adjoinClosure_le hkLc hzLc hLcc
  have hfin := finiteDimensional_topologicalClosure_of_coord hkv hzLc' hG hLG
  have hfin0 : Subfield.relfinrank (adjoinClosure k' z) Lc ≠ 0 := by
    rw [Subfield.relfinrank_eq_finrank_of_le hzLc']
    exact Module.finrank_pos.ne'
  obtain ⟨T, hTLc, hLcT⟩ := exists_eq_adjoinClosure_of_step p hstep hkp hkt hkv hkLc hLcc happrox
    hsc hz hzLc (mem_adjoinClosure k' z) hfin0
  obtain ⟨D, hD⟩ :=
    exists_isSplitAt_of_mem_adjoinClosure hkLc hLcc happrox hsc hTLc hz (by rw [← hLcT]; exact hzLc)
  have hTLc' : adjoinClosure k' T ≤ Lc := hLcT.symm.le
  obtain ⟨t, htL, hTt⟩ := mem_closure_iff_valuation.1 (show T ∈ closure (L : Set Ω) from hTLc) D hD.pos
  have htT : Valued.v (t - T) < D := by rwa [Valuation.map_sub_swap]
  have htLc : adjoinClosure k' t ≤ Lc := adjoinClosure_le hkLc (hLLc htL) hLcc
  have hone : finrank (adjoinClosure k' T) (Subfield.extendScalars hTLc') = 1 := by
    rw [← Subfield.relfinrank_eq_finrank_of_le hTLc']
    exact Subfield.relfinrank_eq_one_iff.2 hLcT.le
  have : FiniteDimensional (adjoinClosure k' T) (Subfield.extendScalars hTLc') :=
    Module.finite_of_finrank_pos (by rw [hone]; exact one_pos)
  obtain ⟨-, hrank⟩ := T3OrthogonalPerturb.finrank_adjoinClosure_eq_of_lt_dist hkv hD.pos
    (fun γ hγ => (hD.far γ hγ).le) htT hTLc' htLc
  rw [hone, ← Subfield.relfinrank_eq_finrank_of_le htLc] at hrank
  have hLct : Lc ≤ adjoinClosure k' t := Subfield.relfinrank_eq_one_iff.1 hrank
  exact ⟨t, htL, fun y hy => T3BaseChangeHR.isLimit_iff_mem_closure.2 (hLct (hLLc hy))⟩
end Tower
end T3TypeFourTower
end Singularity
end

-- Singularity.Valuation.T3TypeFourGenerator
section
open scoped NNReal Polynomial
open Polynomial
namespace Singularity
namespace T3TypeFourGenerator
open T3QuotedInputs T3SplitCoordinate T3PDegreeAtMostM T3CriticalCoset
section Aux
variable {Ω : Type*} [Field Ω]
variable (p : ℕ) [hp : Fact p.Prime]
theorem le_of_relfinrank_eq_prime {K E N : Subfield Ω} (hKE : K ≤ E)
    (hdeg : Subfield.relfinrank K E = p) {β : Ω} (hβE : β ∈ E) (hβK : β ∉ K) (hKN : K ≤ N)
    (hβN : β ∈ N) : E ≤ N := by
  set E' := (IntermediateField.adjoin K {β}).toSubfield with hE'
  have hKE' : K ≤ E' := fun x hx => (IntermediateField.adjoin K {β}).algebraMap_mem ⟨x, hx⟩
  have hE'E : E' ≤ E := fun x hx =>
    (IntermediateField.adjoin_simple_le_iff.2 (show β ∈ Subfield.extendScalars hKE from hβE)) hx
  have hE'N : E' ≤ N := fun x hx =>
    (IntermediateField.adjoin_simple_le_iff.2 (show β ∈ Subfield.extendScalars hKN from hβN)) hx
  have hmul := Subfield.relfinrank_mul_relfinrank hKE' hE'E
  rw [hdeg] at hmul
  have h1 : Subfield.relfinrank K E' ≠ 1 := fun h =>
    hβK (Subfield.relfinrank_eq_one_iff.1 h (IntermediateField.mem_adjoin_simple_self K β))
  have h2 : Subfield.relfinrank E' E = 1 := by
    rcases (Nat.dvd_prime hp.out).1 (Dvd.intro _ hmul) with h | h
    · exact absurd h h1
    · rw [h] at hmul
      exact Nat.eq_of_mul_eq_mul_left hp.out.pos (hmul.trans (mul_one p).symm)
  exact (Subfield.relfinrank_eq_one_iff.1 h2).trans hE'N
end Aux
section Step
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [CompleteSpace Ω] (p : ℕ) [hp : Fact p.Prime]
  [CharP Ω p]
theorem exists_generator_step {k E : Subfield Ω} {t : Ω} {D : ℝ≥0}
    (hkp : ∀ a ∈ k, ∃ b ∈ k, b ^ p = a)
    (hkt : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k)
    (hEc : IsClosed (E : Set Ω)) (hkE : k ≤ E)
    (happrox : IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring k E)
    (hs : IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring k E)
    (ht : IsSplitAt k t D) (htE : adjoinClosure k t ≤ E)
    (hdeg : Subfield.relfinrank (adjoinClosure k t) E = p) :
    ∃ T ∈ E, E ≤ adjoinClosure k T := by
  have he := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)
  set K := adjoinClosure k t with hKdef
  obtain ⟨x₀, hx₀k, hx₀⟩ := T3TypeFourTower.exists_valuation_ne_of_isSplitAt ht
  have hkK : k ≤ K := le_adjoinClosure k t
  have hKc : IsClosed (K : Set Ω) := isClosed_adjoinClosure k t
  have hHK : T3AxSenTate.IsHenselianIn K :=
    T3ClosurePDegree.isHenselianIn_of_isClosed hKc ⟨x₀, hkK hx₀k, hx₀⟩
  have hHE : T3AxSenTate.IsHenselianIn E :=
    T3ClosurePDegree.isHenselianIn_of_isClosed hEc ⟨x₀, hkE hx₀k, hx₀⟩
  have hKt : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring K :=
    T3TameClosedField.isTameClosed_of_isAlgApprox hkt hkK
      (T3TameClosedField.isAlgApprox_of_le happrox htE) hHK
  have hKcf : IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring K :=
    T3BaseChangeHR.isClosedField_iff.2 hKc
  obtain ⟨a, ha, b, hb, s, hs0, has, hcos, α, hαE, hα⟩ :=
    exists_isCriticalCoset hKt hKcf hHK htE hdeg
  obtain ⟨c, hc, d, hd, b₀, hb₀, b₁, hb₁, heq⟩ :=
    T3CosetNormalForm.exists_normalForm p ht hkp ha hs0 has hb hcos
  have hcos' := T3CosetNormalForm.isCriticalCoset_move p hcos hc hd
  rw [heq] at hcos'
  obtain ⟨α', hα'⟩ : ∃ α' : Ω, α' = α - c := ⟨_, rfl⟩
  have hα'E : α' ∈ E := hα' ▸ sub_mem hαE (htE hc)
  have hg : Valued.v (α' ^ p - a * α' + (b₀ + b₁ * t)) < s := by
    rw [← heq, T3CosetNormalForm.pow_sub_mul_add_move p, hα', sub_add_cancel]
    exact Valuation.map_add_lt _ hα hd
  have hb₁0 : b₁ ≠ 0 := by
    rintro rfl
    rw [zero_mul, add_zero] at hcos' hg
    rcases ha with rfl | rfl
    · obtain ⟨e, hek, hep⟩ := hkp (-b₀) (neg_mem hb₀)
      have h := hcos'.1 e (hkK hek)
      rw [hep, zero_mul, sub_zero, neg_add_cancel, map_zero] at h
      exact absurd h (not_lt.2 zero_le)
    · obtain rfl := has rfl
      rw [one_mul] at hg
      obtain ⟨β, hβE, hβ0, hαβ⟩ := exists_artinSchreier_root hHE (hkE hb₀) hα'E hg
      have hβalg : IsAlgebraic k β := by
        refine ⟨X ^ p - (X - C (⟨b₀, hb₀⟩ : k)), ((monic_X_pow p).sub_of_left ?_).ne_zero, ?_⟩
        · rw [degree_X_pow, degree_X_sub_C]
          exact_mod_cast hp.out.one_lt
        · rw [map_sub, map_sub, aeval_X_pow, aeval_X, aeval_C]
          change β ^ p - (β - b₀) = 0
          linear_combination hβ0
      obtain ⟨e, hek, hev⟩ := hs α' hα'E β hβalg 1 (he.lt_iff_lt.1 (by rwa [map_one]))
      have hev' : Valued.v (e - α') < 1 := by
        rw [Valuation.map_sub_swap, ← map_one (Valued.v : Valuation Ω ℝ≥0)]
        exact he.lt_iff_lt.2 hev
      have h := hcos'.1 e (hkK hek)
      have hid : e ^ p - 1 * e + b₀ = (α' ^ p - α' + b₀) + ((e - α') ^ p - 1 * (e - α')) := by
        rw [sub_pow_char]
        ring
      rw [hid] at h
      exact absurd h (not_lt.2 (Valuation.map_add_lt _ hg
        (T3CosetNormalForm.valuation_pow_sub_mul_lt p (Or.inr rfl) hev'.le hev')).le)
  have hb'K : b₀ + b₁ * t ∈ K := add_mem (hkK hb₀) (mul_mem (hkK hb₁) (mem_adjoinClosure k t))
  have hKle : ∀ N : Subfield Ω, k ≤ N → IsClosed (N : Set Ω) → b₀ + b₁ * t ∈ N → K ≤ N :=
    fun N hkN hN hbN => by
      refine adjoinClosure_le hkN ?_ hN
      have htt : t = (b₀ + b₁ * t - b₀) / b₁ := by
        rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hb₁0]
      rw [htt]
      exact div_mem (sub_mem hbN (hkN hb₀)) (hkN hb₁)
  rcases ha with rfl | rfl
  ·
    set b' := b₀ + b₁ * t with hb'
    have hsplit : IsSplitAt k b' (Valued.v b₁ * D) := by
      have h := ht.mul_add hb₁ hb₁0 hb₀
      rw [add_comm] at h
      exact h
    have hsD : s ≤ Valued.v b₁ * D := by
      refine le_of_not_gt fun hlt => ?_
      obtain ⟨c', hc'k, hc'⟩ := hsplit.near s hlt
      obtain ⟨e, hek, hep⟩ := hkp (-c') (neg_mem hc'k)
      have h := hcos'.1 e (hkK hek)
      rw [hep, zero_mul, sub_zero, neg_add_eq_sub] at h
      exact lt_asymm h hc'
    have hb''E : -α' ^ p ∈ E := neg_mem (pow_mem hα'E p)
    have hzz : Valued.v (-α' ^ p - b') < Valued.v b₁ * D := by
      have h : -α' ^ p - b' = -(α' ^ p - 0 * α' + b') := by ring
      rw [h, Valuation.map_neg]
      exact hg.trans_le hsD
    have hb'E : adjoinClosure k b' ≤ E := adjoinClosure_le hkE (htE hb'K) hEc
    have hKeq : adjoinClosure k b' = K :=
      le_antisymm (adjoinClosure_le hkK hb'K hKc)
        (hKle _ (le_adjoinClosure k b') (isClosed_adjoinClosure k b') (mem_adjoinClosure k b'))
    have hdeg' : Subfield.relfinrank (adjoinClosure k b') E = p := by
      rw [hKeq]
      exact hdeg
    have : FiniteDimensional (adjoinClosure k b') (Subfield.extendScalars hb'E) := by
      have h := hdeg'
      rw [Subfield.relfinrank_eq_finrank_of_le hb'E] at h
      exact Module.finite_of_finrank_pos (by rw [h]; exact hp.out.pos)
    have hb''L : adjoinClosure k (-α' ^ p) ≤ E := adjoinClosure_le hkE hb''E hEc
    obtain ⟨-, hfr⟩ := T3OrthogonalPerturb.finrank_adjoinClosure_eq_of_lt_dist ⟨x₀, hx₀k, hx₀⟩
      hsplit.pos (fun γ hγ => (hsplit.far γ hγ).le) hzz hb'E hb''L
    have hdeg'' : Subfield.relfinrank (adjoinClosure k (-α' ^ p)) E = p := by
      rw [Subfield.relfinrank_eq_finrank_of_le hb''L, hfr,
        ← Subfield.relfinrank_eq_finrank_of_le hb'E, hdeg']
    have hneg : (-α') ^ p = -α' ^ p := by
      simpa [frobenius_def] using map_neg (frobenius Ω p) α'
    have hα'K : α' ∉ adjoinClosure k (-α' ^ p) := fun hmem => by
      have hlim : IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
          (Subfield.closure (insert (-α' ^ p) (k : Set Ω))) (-α') :=
        T3BaseChangeHR.isLimit_iff_mem_closure.2 (neg_mem hmem)
      refine T3GaussPoint.pow_ne_of_isLimit p hsplit.pos (fun γ hγ => ?_) hlim hneg
      rw [T3SplitCoordinate.valuation_sub_eq_of_lt (hzz.trans (hsplit.far γ hγ))]
      exact (hsplit.far γ hγ).le
    refine ⟨α', hα'E, le_of_relfinrank_eq_prime p hb''L hdeg'' hα'E hα'K
      (adjoinClosure_le (le_adjoinClosure k α')
        (neg_mem (pow_mem (mem_adjoinClosure k α') p)) (isClosed_adjoinClosure k α'))
      (mem_adjoinClosure k α')⟩
  ·
    obtain rfl := has rfl
    obtain ⟨β, hβE, hβK, hβ0, -⟩ :=
      exists_artinSchreier_root_not_mem htE hHE hb'K hcos' hα'E hg
    refine ⟨β, hβE, le_of_relfinrank_eq_prime p htE hdeg hβE hβK
      (hKle _ (le_adjoinClosure k β) (isClosed_adjoinClosure k β) ?_) (mem_adjoinClosure k β)⟩
    have hb : b₀ + b₁ * t = β - β ^ p := by linear_combination hβ0
    rw [hb]
    exact sub_mem (mem_adjoinClosure k β) (pow_mem (mem_adjoinClosure k β) p)
theorem generatorStepStatement_holds : T3TypeFourTower.GeneratorStepStatement p Ω :=
  fun _ _ _ _ hkp hkt hEc hkE happrox hs ht htE hdeg =>
    exists_generator_step p hkp hkt hEc hkE happrox hs ht htE hdeg
theorem exists_generator_of_isSplitOver (k' L : Subfield Ω)
    (hkp : ∀ a ∈ k', ∃ b ∈ k', b ^ p = a)
    (hkt : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k')
    (hT : IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' L)
    (hs : IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' L) :
    ∃ t ∈ L, ∀ y ∈ L, IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (Subfield.closure (insert t (k' : Set Ω))) y :=
  T3TypeFourTower.exists_generator_of_step p (generatorStepStatement_holds p) k' L hkp hkt hT hs
end Step
universe u
end T3TypeFourGenerator
end Singularity
end

section
open Filter Polynomial Topology
namespace Singularity
namespace T3CompletionAlgClosed
section Normed
variable {C : Type*} [NormedField C]
theorem norm_eval_le {p : C[X]} {n : ℕ} (hp : p.natDegree ≤ n) {ε : ℝ}
    (hε : ∀ i, ‖p.coeff i‖ ≤ ε) (x : C) : ‖p.eval x‖ ≤ (n + 1) * ε * max ‖x‖ 1 ^ n := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε 0)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  refine (norm_sum_le _ _).trans ?_
  have hle : ∀ i ∈ Finset.range (n + 1), ‖p.coeff i * x ^ i‖ ≤ ε * max ‖x‖ 1 ^ n := by
    intro i hi
    rw [norm_mul, norm_pow]
    refine mul_le_mul (hε i) ((pow_le_pow_left₀ (norm_nonneg x) (le_max_left _ _) i).trans
      (pow_le_pow_right₀ (le_max_right _ _) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))))
      (by positivity) hε0
  refine (Finset.sum_le_sum hle).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring
variable [CompleteSpace C] [IsUltrametricDist C]
theorem isAlgClosed_of_denseRange {K : Type*} [Field K] [IsAlgClosed K] [Algebra K C]
    (hd : DenseRange (algebraMap K C)) : IsAlgClosed C := by
  refine IsAlgClosed.of_exists_root _ fun f hfm hirr => ?_
  set n := f.natDegree with hn_def
  have hn : n ≠ 0 := hirr.natDegree_pos.ne'
  set ε : ℕ → ℝ := fun j => ((1 / 2 : ℝ) ^ j) ^ n / (n + 1) with hε_def
  have hε0 : ∀ j, 0 < ε j := fun j => by positivity
  have hεle : ∀ j, ε (j + 1) ≤ ε j := fun j => by
    have h : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2) ^ j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j)
    simp only [hε_def]
    gcongr
  choose g hgm hgdeg hgc using fun j =>
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hd hfm (half_pos (hε0 j))
  have hdeg : ∀ j, ((g j).map (algebraMap K C)).natDegree = n := fun j => by
    rw [natDegree_map, ← hgdeg j]
  have hcoeff : ∀ j i, ‖((g (j + 1)).map (algebraMap K C)).coeff i -
      ((g j).map (algebraMap K C)).coeff i‖ < ε j := by
    intro j i
    calc _ = ‖(((g (j + 1)).map (algebraMap K C)).coeff i - f.coeff i) -
          (((g j).map (algebraMap K C)).coeff i - f.coeff i)‖ := by
          rw [sub_sub_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
      _ < ε (j + 1) / 2 + ε j / 2 := add_lt_add (hgc _ i) (hgc j i)
      _ ≤ ε j := by linarith [hεle j]
  let P : ℕ → C → Prop := fun j x => ((g j).map (algebraMap K C)).eval x = 0
  have hstep : ∀ j (x : {x // P j x}), ∃ y : {y // P (j + 1) y},
      ‖(x : C) - y‖ < (1 / 2 : ℝ) ^ j * max ‖(x : C)‖ 1 := by
    rintro j ⟨x, hx⟩
    obtain ⟨y, hy, hxy⟩ := exists_roots_norm_sub_lt_of_norm_coeff_sub_lt (hε0 j) hx
      ((hgm j).map _) ((hgm (j + 1)).map _) (by rw [hdeg, hdeg]) (hcoeff j)
      ((IsAlgClosed.splits (g (j + 1))).map (algebraMap K C))
    refine ⟨⟨y, (mem_roots'.1 hy).2⟩, ?_⟩
    have hpow : ((((g j).map (algebraMap K C)).natDegree + 1) * ε j) ^
        ((((g j).map (algebraMap K C)).natDegree : ℝ))⁻¹ = (1 / 2 : ℝ) ^ j := by
      rw [hdeg]
      simp only [hε_def]
      rw [mul_div_cancel₀ _ (by positivity)]
      exact Real.pow_rpow_inv_natCast (by positivity) hn
    rwa [hpow] at hxy
  choose step hstep using hstep
  obtain ⟨b₀, hb₀⟩ := IsAlgClosed.exists_root (g 0)
    (by rw [degree_eq_natDegree (hgm 0).ne_zero, ← hgdeg]; exact_mod_cast hn)
  have hP0 : P 0 (algebraMap K C b₀) := by
    simp only [P]
    rw [eval_map, eval₂_at_apply, hb₀.eq_zero, map_zero]
  let b : ∀ j, {x // P j x} := fun j => Nat.rec ⟨_, hP0⟩ (fun j x => step j x) j
  have hb : ∀ j, b (j + 1) = step j (b j) := fun j => rfl
  set M := max ‖(b 0).1‖ 1 with hM_def
  have hM : ∀ j, max ‖(b j).1‖ 1 ≤ M := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [hb]
      have h1 := (hstep j (b j)).le
      have hq : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : ‖(step j (b j)).1‖ ≤ max ‖(b j).1‖ 1 := by
        calc ‖(step j (b j)).1‖ = ‖(b j).1 +
              ((step j (b j)).1 - (b j).1)‖ := by rw [add_sub_cancel]
          _ ≤ max ‖(b j).1‖ ‖(step j (b j)).1 - (b j).1‖ :=
              IsUltrametricDist.norm_add_le_max _ _
          _ ≤ max ‖(b j).1‖ 1 :=
              max_le (le_max_left _ _) ((norm_sub_rev _ _).trans_le
                (h1.trans (mul_le_of_le_one_left (by positivity) hq)))
      exact (max_le h2 (le_max_right _ _)).trans ih
  have hdist : ∀ j, dist (b j).1 (b (j + 1)).1 ≤ M * (1 / 2 : ℝ) ^ j := by
    intro j
    rw [dist_eq_norm, hb, mul_comm]
    exact (hstep j (b j)).le.trans (mul_le_mul_of_nonneg_left (hM j) (by positivity))
  obtain ⟨β, hβ⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2 : ℝ) M (by norm_num) hdist)
  refine ⟨β, tendsto_nhds_unique ((f.continuous.tendsto β).comp hβ) ?_⟩
  have hbound : ∀ j, ‖f.eval (b j).1‖ ≤ (n + 1) * (ε j / 2) * M ^ n := by
    intro j
    have hroot : f.eval (b j).1 =
        (f - (g j).map (algebraMap K C)).eval (b j).1 := by
      rw [eval_sub, (b j).2, sub_zero]
    rw [hroot]
    refine (norm_eval_le (n := n) ?_ (ε := ε j / 2) ?_ _).trans ?_
    · refine (natDegree_sub_le _ _).trans ?_
      rw [hdeg]
      exact max_le le_rfl le_rfl
    · intro i
      rw [coeff_sub, norm_sub_rev]
      exact (hgc j i).le
    · gcongr
      exact hM j
  refine squeeze_zero_norm hbound ?_
  have h0 : Tendsto (fun j : ℕ => ((1 / 2 : ℝ) ^ j) ^ n) atTop (𝓝 0) := by
    simpa [zero_pow hn] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).pow n
  simpa only [zero_div, mul_zero, zero_mul] using
    (((h0.div_const ((n : ℝ) + 1)).div_const 2).const_mul ((n : ℝ) + 1)).mul_const (M ^ n)
end Normed
end T3CompletionAlgClosed
end Singularity
end

section
open scoped NNReal Polynomial
open Polynomial
namespace Singularity.T3TameClosedField
variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]
theorem average_bound {K : Subfield Ω} {x : Ω} (hx : IsIntegral K x)
    (hn : ∀ n : ℕ, 0 < n → Valued.v (n : Ω) = 1) :
    ∃ c ∈ K, ∃ y : Ω, IsConjRoot K x y ∧ Valued.v (x - c) ≤ Valued.v (x - y) := by
  classical
  set f := minpoly K x with hf
  set d := f.natDegree with hdd
  have hmon : (f.map (algebraMap K Ω)).Monic := (minpoly.monic hx).map _
  have hspl : (f.map (algebraMap K Ω)).Splits := IsAlgClosed.splits _
  set s := f.aroots Ω with hs
  have hcard : Multiset.card s = d := by
    rw [hs, aroots_def, splits_iff_card_roots.1 hspl, natDegree_map]
  have hsum : s.sum = -(algebraMap K Ω f.nextCoeff) := by
    rw [← nextCoeff_map (algebraMap K Ω).injective, hspl.nextCoeff_eq_neg_sum_roots_of_monic hmon,
      neg_neg, hs, aroots_def]
  have hd0 : (d : Ω) ≠ 0 := fun h => by
    have hv := hn d (minpoly.natDegree_pos hx)
    rw [h, map_zero] at hv
    exact zero_ne_one hv
  have hpos : 0 < d := minpoly.natDegree_pos hx
  have hs0 : s ≠ 0 := Multiset.card_pos.1 (hcard ▸ hpos)
  have hc : s.sum / d ∈ K := by
    rw [hsum]
    exact div_mem (neg_mem (f.nextCoeff).2) (natCast_mem K d)
  have hxs : (s.map fun r => x - r).sum = d * x - s.sum := by
    rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, hcard, nsmul_eq_mul,
      Multiset.map_id']
  have hxc : x - s.sum / d = (s.map fun r => x - r).sum / d := by
    rw [hxs]
    field_simp
  obtain ⟨a, ha, hle⟩ := exists_mem_valuation_multiset_sum_le (Valued.v : Valuation Ω ℝ≥0)
    (s := s.map fun r => x - r) (by rwa [Ne, Multiset.map_eq_zero])
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 ha
  refine ⟨s.sum / d, hc, y, isConjRoot_of_aeval_eq_zero hx (mem_aroots.1 hy).2, ?_⟩
  rw [hxc, map_div₀, hn d hpos, div_one]
  exact hle
end Singularity.T3TameClosedField
end
end

section
open scoped NNReal Polynomial
open Singularity Singularity.T3QuotedInputs Singularity.T3PDegreeAtMostM
open Singularity.T3TameClosedField Singularity.T3BaseChangeHR Polynomial

namespace LUCurve

variable {C : Type*} [Field C]

lemma mem_of_alg {K : Subfield C} [IsAlgClosed K] {x : C} (h : IsAlgebraic K x) :
    x ∈ K := by
  have hx : x ∈ algebraicClosure K C := mem_algebraicClosure_iff.mpr h
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K C)] at hx
  obtain ⟨y, rfl⟩ := hx
  exact y.property

lemma integral_of_coeff {H : Subfield C} {x : C} {f : C[X]} (hf : f ≠ 0)
    (he : f.eval x = 0) (hc : ∀ n, f.coeff n ∈ H) : IsIntegral H x := by
  obtain ⟨g,hg⟩ := (Polynomial.lifts_iff_coeff_lifts (f := algebraMap H C) f).mpr
    (show ∀ n, f.coeff n ∈ Set.range (algebraMap H C) from fun n => ⟨⟨_,hc n⟩,rfl⟩)
  change g.map (algebraMap H C) = f at hg
  have hg0 : g ≠ 0 := by intro h; apply hf; rw [← hg, h, Polynomial.map_zero]
  have ha : IsAlgebraic H x := ⟨g,hg0,by rw [aeval_def, ← eval_map, hg, he]⟩
  exact ha.isIntegral

section
variable [Valued C ℝ≥0] [IsAlgClosed C] [(Valued.v : Valuation C ℝ≥0).IsNontrivial]
  [CompleteSpace C]

set_option maxHeartbeats 800000 in
lemma complete_curve (K L : Subfield C) [IsAlgClosed K] (hKL : K ≤ L)
    (hn : ∀ n : ℕ, (n : C) ≠ 0 → Valued.v (n : C) = 1)
    (ha : ∀ x ∈ L, x ≠ 0 → ∃ c ∈ K, Valued.v (x-c) < Valued.v x)
    (z : C) (hz : z ∈ L) (hzK : z ∉ closure (K : Set C))
    (S : Finset C) (hs : (S : Set C) ⊆ L)
    (hf : ∀ x ∈ S, ∃ f : C[X], f ≠ 0 ∧ f.eval x = 0 ∧
      ∀ i, f.coeff i ∈ Subfield.closure (insert z (K : Set C))) :
    ∃ t ∈ L, t ∉ K ∧ ∀ x ∈ S, x ∈ adjoinClosure K t := by
  classical
  let W := (Valued.v : Valuation C ℝ≥0).valuationSubring
  let A := Subfield.closure (insert z (K : Set C))
  let M := Subfield.closure ((S : Set C) ∪ (A : Set C))
  have hAM : A ≤ M := fun x hx => Subfield.subset_closure (Or.inr hx)
  have hML : M ≤ L :=
    Subfield.closure_le.mpr (Set.union_subset hs (show A ≤ L from
      Subfield.closure_le.mpr (Set.insert_subset hz hKL)))
  have hKM : K ≤ M := fun x hx => hAM (Subfield.subset_closure (Set.mem_insert_of_mem z hx))
  have hzM : z ∈ M := hAM (Subfield.subset_closure (Set.mem_insert _ _))
  have hSM : ∀ x ∈ S, x ∈ M := fun x hx => Subfield.subset_closure (Or.inl hx)
  have hma : IsAlgApprox W K M := isAlgApprox_iff.mpr fun x hx hx0 => by
    obtain ⟨c,hc,e⟩ := ha x (hML hx) hx0
    exact ⟨c,(isIntegral_algebraMap (x := (⟨c,hc⟩ : K))).isAlgebraic,e⟩
  have h4 : IsOneDimTypeFour W K M := by
    refine ⟨hKM, ⟨z,hzM,?_,S,?_,?_⟩,hma⟩
    · exact fun h => hzK (closure_mono (show {x : C | IsAlgebraic K x} ⊆ (K : Set C)
        from fun _ hx => mem_of_alg hx) (isLimit_iff_mem_closure.mp h))
    · intro x hx
      obtain ⟨f,h0,he,hc⟩ := hf x hx
      exact ⟨hSM x hx, f, h0, fun i => isLimit_iff_mem_closure.mpr
        (subset_closure (hc i)), he⟩
    · have h : (A : Set C) ⊆ {x | IsLimit W A x} :=
        fun x hx => isLimit_iff_mem_closure.mpr (subset_closure hx)
      exact fun x hx => Subfield.closure_mono (Set.union_subset_union_right _ h) hx
  rcases CharP.exists C with ⟨p,hp⟩
  rcases CharP.char_is_prime_or_zero C p with hp' | rfl
  · have : Fact p.Prime := ⟨hp'⟩
    have hkp : ∀ a ∈ K, ∃ b ∈ K, b ^ p = a := by
      intro a ha
      obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (⟨a,ha⟩ : K) hp'.pos
      exact ⟨b,b.property,congrArg Subtype.val hb⟩
    have ht : IsTameClosed W K := isTameClosed_iff.mpr fun x hx h0 =>
      ⟨x,mem_of_alg hx,by rw [sub_self,map_zero]; exact pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr h0)⟩
    have hsp : IsSplitOver W K M := fun _ _ a h _ hlt => ⟨a,mem_of_alg h,hlt⟩
    obtain ⟨t,htM,het⟩ := T3TypeFourGenerator.exists_generator_of_isSplitOver p K M hkp ht h4 hsp
    refine ⟨t,hML htM,fun h => hzK ?_,fun x hx => isLimit_iff_mem_closure.mp (het x (hSM x hx))⟩
    exact closure_mono (show Subfield.closure (insert t (K : Set C)) ≤ K from
      Subfield.closure_le.mpr (Set.insert_subset h Set.Subset.rfl)) (isLimit_iff_mem_closure.mp (het z hzM))
  · refine ⟨z,hz,fun h => hzK (subset_closure h),?_⟩
    let H := adjoinClosure K z
    have hKH : K ≤ H := le_adjoinClosure _ _
    have hH : H ≤ M.topologicalClosure := Subfield.topologicalClosure_minimal A (hAM.trans (Subfield.le_topologicalClosure M)) (Subfield.isClosed_topologicalClosure M)
    have hvK : ∃ x ∈ K, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1 := by
      have hz0 : z ≠ 0 := fun e => hzK (subset_closure (e.symm ▸ K.zero_mem))
      obtain ⟨a,haK,ha'⟩ := ha _ hz hz0
      have ha0 : z-a ≠ 0 := sub_ne_zero.mpr fun e => hzK (subset_closure (e.symm ▸ haK))
      obtain ⟨b,hbK,hb'⟩ := ha _ (sub_mem hz (hKL haK)) ha0
      have ea : Valued.v a = Valued.v z := by
        rw [Valuation.map_sub_swap] at ha'
        exact Valuation.map_eq_of_sub_lt _ ha'
      have eb : Valued.v b = Valued.v (z-a) := by
        rw [Valuation.map_sub_swap] at hb'
        exact Valuation.map_eq_of_sub_lt _ hb'
      by_cases h : Valued.v a = 1
      · exact ⟨b,hbK,by rw [eb]; exact (Valuation.ne_zero_iff _).mpr ha0,(eb.trans_lt (ha'.trans_eq
          (ea.symm.trans h))).ne⟩
      · exact ⟨a,haK,by rw [ea]; exact (Valuation.ne_zero_iff _).mpr hz0,h⟩
    obtain ⟨c,hc,hc0,hc1⟩ := hvK
    have hh := T3ClosurePDegree.isHenselianIn_of_isClosed (isClosed_adjoinClosure K z)
      ⟨c,hKH hc,hc0,hc1⟩
    have hmap := isAlgApprox_iff.mp (T3TypeFourTower.isAlgApprox_topologicalClosure hma)
    intro x hx
    obtain ⟨f,hf0,he,hfc⟩ := hf _ hx
    have hxH : IsIntegral H x := integral_of_coeff hf0 he
      (fun i => Subfield.le_topologicalClosure A (hfc i))
    obtain ⟨b,hb,y,hy,hle⟩ := average_bound hxH (fun n hn' =>
      hn n (fun e => hn'.ne' ((zero_dvd_iff.mp ((CharP.cast_eq_zero_iff C 0 n).mp e)))))
    by_contra hx'
    have hxb : x-b ≠ 0 := sub_ne_zero.mpr (fun e => hx' (e.symm ▸ hb))
    obtain ⟨d,hd,hlt⟩ := hmap _ (sub_mem (Subfield.le_topologicalClosure M (hSM x hx)) (hH hb)) hxb
    have hb' := T3SplitCriterion.valuation_sub_le_of_isConjRoot Valued.v hh hxH hy
      ⟨b+d,add_mem hb (hKH (mem_of_alg hd))⟩
    rw [Valuation.map_sub_swap] at hb'
    rw [sub_sub] at hlt
    exact (not_le.mpr hlt) (hle.trans hb')
end
end LUCurve

namespace LUCurve
open UniformSpace

variable {F : Type*} [Field F] [IsAlgClosed F] [Valued F ℝ≥0]
  [(Valued.v : Valuation F ℝ≥0).IsNontrivial]

set_option maxHeartbeats 1200000 in
lemma dense_parameter (K : Subfield F) [IsAlgClosed K]
    (hn : ∀ n : ℕ, (n : F) ≠ 0 → Valued.v (n : F) = 1)
    (ha : ∀ x : F, x ≠ 0 → ∃ c ∈ K, Valued.v (x-c) < Valued.v x)
    (hproper : K ≠ ⊤)
    (htr : ∀ z ∉ K, ∀ x : F, IsAlgebraic (Subfield.closure (insert z (K : Set F))) x)
    (S : Finset F) :
    ∃ t ∉ K, ∀ x ∈ S, ∀ ε : ℝ≥0, 0 < ε →
      ∃ y ∈ Subfield.closure (insert t (K : Set F)), Valued.v (x-y) < ε := by
  classical
  let C := Completion F
  let j : F →+* C := Completion.coeRingHom
  have hj (x : F) : Valued.v (j x) = Valued.v x := Valued.valuedCompletion_apply _
  have : (Valued.v : Valuation C ℝ≥0).IsNontrivial := by
    obtain ⟨x,hx⟩ := (inferInstance : (Valued.v : Valuation F ℝ≥0).IsNontrivial).exists_val_nontrivial
    exact ⟨j x,by rwa [hj]⟩
  have : IsAlgClosed C := by
    let := T3CompletionDegree.rankOne (Valued.v : Valuation C ℝ≥0)
    let := Valued.toNormedField C ℝ≥0
    let := j.toAlgebra
    exact T3CompletionAlgClosed.isAlgClosed_of_denseRange (K := F) Completion.denseRange_coe
  let B := K.map j
  have : IsAlgClosed B := by
    let f : K →+* B := (j.comp K.subtype).codRestrict B (fun a => (Subfield.map_mem_map j).mpr a.property)
    refine IsAlgClosed.of_ringEquiv K B (RingEquiv.ofBijective f ⟨f.injective,?_⟩)
    intro y
    obtain ⟨x,hx,h⟩ := Subfield.mem_map.mp (show (y : C) ∈ K.map j from y.property)
    exact ⟨⟨x,hx⟩,Subtype.ext h⟩
  have he (z : F) : (Subfield.closure (insert z (K : Set F))).map j =
      Subfield.closure (insert (j z) (B : Set C)) := by
    rw [RingHom.map_field_closure,Set.image_insert_eq]
    rfl
  have hxj (t x : F) (hx : j x ∈ adjoinClosure B (j t)) :
      ∀ ε : ℝ≥0, 0 < ε →
        ∃ y ∈ Subfield.closure (insert t (K : Set F)), Valued.v (x-y) < ε := by
    change j x ∈ closure (Subfield.closure (insert (j t) (B : Set C)) : Set C) at hx
    rw [← he,mem_closure_iff_valuation] at hx
    intro ε hε
    obtain ⟨y,hy,hd⟩ := hx ε hε
    obtain ⟨y,hy0,rfl⟩ := Subfield.mem_map.mp hy
    rw [←map_sub,hj] at hd
    exact ⟨_,hy0,hd⟩
  by_cases h : ∀ x ∈ S, j x ∈ closure (B : Set C)
  · obtain ⟨t,_,ht⟩ := SetLike.not_le_iff_exists.mp (show ¬ (⊤ : Subfield F) ≤ K from fun e => hproper (top_unique e))
    exact ⟨t,ht,fun x hx => hxj t x (closure_mono (show (B : Set C) ⊆
      Subfield.closure (insert (j t) (B : Set C)) from fun y hy =>
        Subfield.subset_closure (Set.mem_insert_of_mem _ hy)) (h _ hx))⟩
  push Not at h
  obtain ⟨z,hz,hzn⟩ := h
  have hzK : z ∉ K := fun hz' => hzn (subset_closure (Subfield.map_mem_map j |>.mpr hz'))
  have hBL : B ≤ j.fieldRange := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Subfield.mem_map.mp hx
    exact j.mem_fieldRange_self _
  have hn' (n : ℕ) (h : (n : C) ≠ 0) : Valued.v (n : C) = 1 := by
    rw [← map_natCast j,hj]
    exact hn n (fun e => h (by rw [← map_natCast j,e,map_zero]))
  have ha' : ∀ x ∈ j.fieldRange, x ≠ 0 → ∃ c ∈ B, Valued.v (x-c) < Valued.v x := by
    rintro _ ⟨x,rfl⟩ hx
    obtain ⟨c,hc,hd⟩ := ha x (by simpa using hx)
    exact ⟨j c,(Subfield.map_mem_map j).mpr hc,by rwa [←map_sub,hj,hj]⟩
  have hS : (↑(S.image j) : Set C) ⊆ j.fieldRange := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact j.mem_fieldRange_self _
  have hf : ∀ x ∈ S.image j, ∃ f : C[X], f ≠ 0 ∧ f.eval x = 0 ∧
      ∀ i, f.coeff i ∈ Subfield.closure (insert (j z) (B : Set C)) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    let A := Subfield.closure (insert z (K : Set F))
    obtain ⟨f,hf,hfx⟩ := htr z hzK x
    let g : F[X] := f.map (algebraMap A F)
    have hg : g.eval x = 0 := by unfold g; rw [eval_map]; exact hfx
    refine ⟨g.map j, (Polynomial.map_ne_zero (by
      unfold g
      exact Polynomial.map_ne_zero hf)), ?_,?_⟩
    · rw [eval_map,eval₂_at_apply,hg,map_zero]
    · intro i
      rw [←he,coeff_map,Subfield.map_mem_map]
      unfold g
      rw [coeff_map]
      exact (f.coeff i).property
  obtain ⟨t,ht,htB,hs⟩ := complete_curve B j.fieldRange hBL hn' ha' (j z)
    (j.mem_fieldRange_self z) hzn _ hS hf
  obtain ⟨t,rfl⟩ := RingHom.mem_fieldRange.mp ht
  exact ⟨t,fun h => htB ((Subfield.map_mem_map j).mpr h),fun x hx =>
    hxj _ _ (hs _ (Finset.mem_image_of_mem j hx))⟩
end LUCurve
end

section
/- # 代数闭域内的剩余域代表子域
积分闭性引理改编自 tamnd/singularity-lean (a054824) 的
Singularity.Valuation.T6Coarsening，Apache License 2.0。
-/

open Polynomial IntermediateField
namespace LUResidue

theorem mem_of_alg {k F : Type*} [Field k] [Field F] [Algebra k F]
    (O : ValuationSubring F) (hk : ∀ c : k, algebraMap k F c ∈ O) {x : F}
    (hx : IsAlgebraic k x) : x ∈ O := by
  let : Algebra k O := ((algebraMap k F).codRestrict O hk).toAlgebra
  have : IsScalarTower k O F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff F).mp (inferInstance : IsIntegrallyClosed O)
    (hx.isIntegral.tower_top (A := O))
  rw [← hy]
  exact y.2

variable {Ω : Type*} [Field Ω] (V : ValuationSubring Ω) {K : Subfield Ω}
lemma trivial (hK : (K : Set Ω) ⊆ V) {x : Ω} (hx : x ∈ K) (hn : x ≠ 0) :
    V.valuation x = 1 := by
  refine le_antisymm ((V.valuation_le_one_iff _).mpr (hK hx)) (le_of_not_gt fun h => ?_)
  exact ((V.mem_nonunits_iff_or.mp (V.mem_nonunits_iff.mpr h)).resolve_left hn) (hK (inv_mem hx))

lemma linear (hK : (K : Set Ω) ⊆ V) [IsAlgClosed K] (x : Ω) (hx : x ∈ V)
    (h : ∀ c ∈ K, ¬ V.valuation (x-c) < 1) (f : K[X]) (hf : f ≠ 0) :
    V.valuation (aeval x f) = 1 := by
  have hl (c : K) : V.valuation (x - c) = 1 :=
    le_antisymm ((V.valuation_le_one_iff _).mpr (sub_mem hx (hK c.property)))
      (le_of_not_gt (h c c.property))
  have ht : ∀ s : Multiset K, V.valuation (aeval x (s.map (fun a => X - C a)).prod) = 1 := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,map_mul,map_mul,ih,mul_one,map_sub,aeval_X,aeval_C]
      exact hl a
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := f)
      IsAlgClosed.card_roots_eq_natDegree]
  rw [map_mul,map_mul,ht,mul_one,aeval_C]
  exact trivial V hK f.leadingCoeff.property (Subtype.coe_ne_coe.mpr (leadingCoeff_ne_zero.mpr hf))

lemma enlarge (hK : (K : Set Ω) ⊆ V) [IsAlgClosed K] (x : Ω) (hx : x ∈ V)
    (h : ∀ c ∈ K, ¬ V.valuation (x-c) < 1) :
    (adjoin K {x} : Set Ω) ⊆ V := by
  intro a ha
  obtain ⟨f,g,rfl⟩ := (mem_adjoin_simple_iff (F := K) (α := x) a).mp ha
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · simp [hg]
  change aeval x f / aeval x g ∈ V
  rw [← V.valuation_le_one_iff,map_div₀,linear V hK x hx h _ hf,linear V hK x hx h _ hg]
  simp

lemma section_field [IsAlgClosed Ω] (K : Subfield Ω) (hK : (K : Set Ω) ⊆ V) :
    ∃ B : Subfield Ω, K ≤ B ∧ (B : Set Ω) ⊆ V ∧ IsAlgClosed B ∧
      ∀ a ∈ V, ∃ c ∈ B, V.valuation (a-c) < 1 := by
  classical
  obtain ⟨B,hKB,hB,hm⟩ := zorn_le_nonempty₀ {B : Subfield Ω | (B : Set Ω) ⊆ V}
    (fun c h hc y hy => ⟨sSup c,fun _ hz => by
      obtain ⟨F,hF,hz⟩ := (Subfield.mem_sSup_of_directedOn ⟨y,hy⟩ hc.directedOn).mp hz
      exact h hF hz,fun _ hz => le_sSup hz⟩) K hK
  change (B : Set Ω) ⊆ V at hB
  have : IsAlgClosed B := by
    apply (IsAlgClosed.algebraicClosure_eq_bot_iff B Ω).mp
    have he : (algebraicClosure B Ω).toSubfield ≤ B :=
      hm (show (algebraicClosure B Ω : Set Ω) ⊆ V from fun _ hx =>
        mem_of_alg V (k := B) (fun c => hB c.property) (mem_algebraicClosure_iff.mp hx))
        (fun x hx => (algebraicClosure B Ω).algebraMap_mem (⟨x,hx⟩ : B))
    exact bot_unique (fun x hx => ⟨⟨x,he hx⟩,rfl⟩)
  refine ⟨B,hKB,hB,this,?_⟩
  intro a ha
  by_contra! h
  have he : (adjoin B {a}).toSubfield ≤ B :=
    hm (enlarge V hB a ha (fun c hc => not_lt.mpr (h c hc)))
      (fun x hx => (adjoin B {a}).algebraMap_mem (⟨x,hx⟩ : B))
  simpa using h a (he (mem_adjoin_simple_self B a))

end LUResidue
end

section
/- # 赋值的秩一粗化
值群到实数的嵌入改编自 tamnd/singularity-lean (a054824)
Singularity.Monomialization.Abhyankar.RankReduction，Apache License 2.0。
-/
open scoped NNReal
open LUResidue
namespace LURank
variable {Ω : Type*} [Field Ω] {V W : ValuationSubring Ω} {B K : Subfield Ω}

lemma pow_lt (hmax : ∀ U : ValuationSubring Ω, W ≤ U → U ≠ ⊤ → U ≤ W)
    {a b : Ω} (ha : W.valuation a < 1) (hb : b ≠ 0) :
    ∃ n : ℕ, W.valuation a ^ n < W.valuation b := by
  by_cases h0 : a = 0
  · exact ⟨1,by rw [h0,map_zero,pow_one]; exact pos_iff_ne_zero.mpr ((W.valuation.ne_zero_iff).mpr hb)⟩
  let A := Algebra.adjoin W ({a⁻¹} : Set Ω)
  let U := W.ofLE A.toSubring (fun x hx => A.algebraMap_mem (⟨x,hx⟩ : W))
  have he : U = ⊤ := by
    by_contra h
    have h' : a⁻¹ ∈ W := hmax U (fun x hx => A.algebraMap_mem (⟨x,hx⟩ : W)) h
      (show a⁻¹ ∈ A from Algebra.subset_adjoin rfl)
    exact ((W.mem_nonunits_iff_or.mp (W.mem_nonunits_iff.mpr ha)).resolve_left h0) h'
  have hA (x : Ω) (h : x ∈ A) : ∃ n : ℕ, a^n * x ∈ W := by
    have ha' : a ∈ W := (W.valuation_le_one_iff _).mp ha.le
    induction h using Algebra.adjoin_induction with
    | mem y hy => obtain rfl : y = a⁻¹ := hy; exact ⟨1,by simp [h0]⟩
    | algebraMap c => exact ⟨0,by rw [pow_zero,one_mul];exact c.property⟩
    | add x y _ _ hx hy =>
      obtain ⟨m,hm⟩ := hx
      obtain ⟨n,hn⟩ := hy
      refine ⟨m+n,?_⟩
      rw [pow_add,mul_add,show a^m*a^n*x = a^n*(a^m*x) by ring,mul_assoc]
      exact add_mem (mul_mem (pow_mem ha' _) hm) (mul_mem (pow_mem ha' _) hn)
    | mul x y _ _ hx hy =>
      obtain ⟨m,hm⟩ := hx
      obtain ⟨n,hn⟩ := hy
      exact ⟨m+n,by rw [pow_add,mul_mul_mul_comm]; exact mul_mem hm hn⟩
  obtain ⟨n,hn⟩ := hA b⁻¹ (show b⁻¹ ∈ U by rw [he]; trivial)
  rw [← W.valuation_le_one_iff,map_mul,map_pow,map_inv₀,← div_eq_mul_inv,
    div_le_one₀ (pos_iff_ne_zero.mpr ((W.valuation.ne_zero_iff).mpr hb))] at hn
  refine ⟨n+1,?_⟩
  rw [pow_succ]
  exact (mul_lt_of_lt_one_right (pow_pos (pos_iff_ne_zero.mpr
    ((W.valuation.ne_zero_iff).mpr h0)) _) ha).trans_le hn

lemma real (hw : W ≠ ⊤)
    (hmax : ∀ U : ValuationSubring Ω, W ≤ U → U ≠ ⊤ → U ≤ W) :
    ∃ v : Valuation Ω ℝ≥0, v.IsNontrivial ∧ v.IsEquiv W.valuation := by
  have hA : MulArchimedean W.ValueGroup := by
    refine ⟨fun γ g hg => ?_⟩
    obtain ⟨a, rfl⟩ := W.valuation_surjective γ
    obtain ⟨b, rfl⟩ := W.valuation_surjective g
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨0, by simp⟩
    have hb' : W.valuation b⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hg
    obtain ⟨n, hn⟩ := pow_lt hmax hb' (inv_ne_zero ha)
    refine ⟨n, ?_⟩
    rw [map_inv₀, map_inv₀, inv_pow] at hn
    have ha0 : 0 < W.valuation a := zero_lt_iff.2 ((W.valuation.ne_zero_iff).2 ha)
    have hbn : 0 < W.valuation b ^ n := pow_pos (zero_lt_one.trans hg) n
    exact ((inv_lt_inv₀ hbn ha0).1 hn).le
  obtain ⟨x,_,hx⟩ := SetLike.not_le_iff_exists.mp
    (show ¬ (⊤ : ValuationSubring Ω) ≤ W from fun h => hw (top_unique h))
  have hvx : 1 < W.valuation x := lt_of_not_ge (mt (W.valuation_le_one_iff _).mp hx)
  have : W.valuation.IsNontrivial := ⟨x,(zero_lt_one.trans hvx).ne',hvx.ne'⟩
  obtain ⟨r⟩ : Nonempty W.valuation.RankOne :=
    Valuation.nonempty_rankOne_iff_mulArchimedean.2
      (MulArchimedean.comap MonoidWithZeroHom.ValueGroup₀.embedding.toMonoidHom
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono)
  let v := W.valuation.restrict.map (Valuation.RankOne.hom W.valuation)
    (Valuation.RankOne.strictMono W.valuation).monotone
  have e : v.IsEquiv W.valuation := (Valuation.isEquiv_map_self_of_strictMono _
    (Valuation.RankOne.strictMono W.valuation)).trans W.valuation.isEquiv_restrict.symm
  have hv : 1 < v x := by
    rw [← map_one v,e.lt_iff_lt,map_one]
    exact hvx
  exact ⟨v,⟨x,(zero_lt_one.trans hv).ne',hv.ne'⟩,e⟩

lemma combine (h : K ≤ B) :
    letI := (Subfield.inclusion h).toAlgebra
    Algebra.trdeg K B + Algebra.trdeg B Ω = Algebra.trdeg K Ω := by
  let := (Subfield.inclusion h).toAlgebra
  have : IsScalarTower K B Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul K B := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (algebraMap K B).injective
  exact trdeg_add_eq K B

lemma nonzero (h : K ≤ B) [IsAlgClosed K] (hne : B ≠ K) :
    letI := (Subfield.inclusion h).toAlgebra
    Algebra.trdeg K B ≠ 0 := by
  let := (Subfield.inclusion h).toAlgebra
  intro he
  have : Algebra.IsAlgebraic K B := trdeg_eq_zero_iff.mp he
  have htop := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (⊤ : IntermediateField K B)
  apply hne
  refine le_antisymm (fun x hx => ?_) h
  have hx' : (⟨x,hx⟩ : B) ∈ (⊤ : IntermediateField K B) := trivial
  rw [htop] at hx'
  obtain ⟨a,ha⟩ := hx'
  exact (show (a : Ω) = x from congrArg Subtype.val ha) ▸ a.property

lemma strict (h : K ≤ B) [IsAlgClosed K] (hne : B ≠ K) {n : ℕ}
    (hn : Algebra.trdeg K Ω = n) :
    ∃ m : ℕ, Algebra.trdeg B Ω = m ∧ m < n := by
  let := (Subfield.inclusion h).toAlgebra
  have he := (combine h).trans hn
  obtain ⟨r,hr⟩ := Cardinal.lt_aleph0.mp
    (show Algebra.trdeg K B < Cardinal.aleph0 from lt_of_le_of_lt le_self_add
      (he.trans_lt Cardinal.natCast_lt_aleph0))
  obtain ⟨m,hm⟩ := Cardinal.lt_aleph0.mp
    (show Algebra.trdeg B Ω < Cardinal.aleph0 from lt_of_le_of_lt le_add_self
      (he.trans_lt Cardinal.natCast_lt_aleph0))
  have hr' : r ≠ 0 := fun h0 => nonzero h hne (by rw [hr,h0,Nat.cast_zero])
  rw [hr,hm] at he
  have he' : r + m = n := by exact_mod_cast he
  exact ⟨m,hm,by omega⟩

lemma choose_rank [IsAlgClosed Ω] (hv : V ≠ ⊤) [IsAlgClosed K] (hk : (K : Set Ω) ⊆ V)
    {n : ℕ} (hn : Algebra.trdeg K Ω = n) :
    ∃ (W : ValuationSubring Ω) (B : Subfield Ω) (m : ℕ), V ≤ W ∧ K ≤ B ∧
      (B : Set Ω) ⊆ W ∧ IsAlgClosed B ∧ (∀ a ∈ W, ∃ c ∈ B, W.valuation (a-c) < 1) ∧
      Algebra.trdeg B Ω = m ∧ 0 < m ∧
      ∃ v : Valuation Ω ℝ≥0, v.IsNontrivial ∧ v.IsEquiv W.valuation := by
  classical
  let p (m : ℕ) := ∃ W : ValuationSubring Ω, ∃ B : Subfield Ω, V ≤ W ∧ W ≠ ⊤ ∧ K ≤ B ∧
    (B : Set Ω) ⊆ W ∧ Algebra.trdeg B Ω = m
  have hp : ∃ m, p m := ⟨n,V,K,le_rfl,hv,le_rfl,hk,hn⟩
  let m := Nat.find hp
  obtain ⟨W,B,hvw,hw,hkb,hb,hm⟩ := Nat.find_spec hp
  obtain ⟨D,hbd,hd,hcl,hr⟩ := section_field W B hb
  have hmd : Algebra.trdeg D Ω = m := by
    rcases eq_or_ne D B with rfl|hne
    · exact hm
    obtain ⟨r,he⟩ := Cardinal.lt_aleph0.mp
      (show Algebra.trdeg D Ω < Cardinal.aleph0 from lt_of_le_of_lt le_add_self
        (((combine hbd).trans hm).trans_lt Cardinal.natCast_lt_aleph0))
    have h1 : m ≤ r := Nat.find_min' hp ⟨W,D,hvw,hw,hkb.trans hbd,hd,he⟩
    have h2 : r ≤ m := by
      have hle : Algebra.trdeg D Ω ≤ (m : Cardinal) :=
        le_add_self.trans ((combine hbd).trans hm).le
      rw [he] at hle
      exact_mod_cast hle
    exact he.trans (congrArg Nat.cast (le_antisymm h2 h1))
  refine ⟨W,D,m,hvw,hkb.trans hbd,hd,hcl,hr,hmd,?_,real hw ?_⟩
  · by_contra! h
    have : Algebra.IsAlgebraic D Ω := trdeg_eq_zero_iff.mp (by rw [hmd,Nat.eq_zero_of_le_zero h,Nat.cast_zero])
    exact hw (top_unique fun x _ => mem_of_alg W (k := D) (fun a => hd a.property)
      (Algebra.IsAlgebraic.isAlgebraic x))
  intro U hu hu'
  obtain ⟨C,hc,hcu,_,hres⟩ := section_field U D (fun _ h => hu (hd h))
  have he : C = D := by
    by_contra hne
    obtain ⟨r,he,hlt⟩ := strict hc hne hmd
    exact Nat.find_min hp hlt ⟨U,C,hvw.trans hu,hu',hkb.trans (hbd.trans hc),hcu,he⟩
  intro x hx
  obtain ⟨a,ha,hxa⟩ := hres x hx
  have haW := hd (he ▸ ha)
  have hs : x-a ∈ W := by
    by_contra hn'
    have hi := hu ((W.mem_or_inv_mem (x-a)).resolve_left hn')
    rcases U.mem_nonunits_iff_or.mp (U.mem_nonunits_iff.mpr hxa) with h|h
    · exact hn' (h.symm ▸ W.zero_mem)
    · exact h hi
  simpa using add_mem hs haW
end LURank
end

section
/- # 有限系数的提取与赋值中心的生成元 -/
namespace LUSupport

lemma gather {ι α : Type*} {s : Set ι} {U : Set α}
    (hs : s.Finite) (p : ι → Set α → Prop)
    (hm : ∀ i, ∀ a b, a ⊆ b → p i a → p i b)
    (he : ∀ i ∈ s, ∃ a ⊆ U, a.Finite ∧ p i a) :
    ∃ a ⊆ U, a.Finite ∧ ∀ i ∈ s, p i a := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨∅,Set.empty_subset _,Set.finite_empty,by simp⟩
  | @insert i s hi hs ih =>
    obtain ⟨a,ha,fa,pa⟩ := he i (Set.mem_insert _ _)
    obtain ⟨b,hb,fb,pb⟩ := ih (fun j hj => he j (Set.mem_insert_of_mem _ hj))
    refine ⟨a ∪ b,Set.union_subset ha hb,fa.union fb,?_⟩
    rintro j (rfl | hj)
    · exact hm _ _ _ Set.subset_union_left pa
    · exact hm _ _ _ Set.subset_union_right (pb _ hj)

variable {Ω : Type*} [Field Ω] {k : Type*} [Field k] [Algebra k Ω]
  {X P Y T : Set Ω} {x : Ω}

lemma span_mono {R : Type*} [CommRing R] [Algebra R Ω]
    {A : Subalgebra k Ω} {B : Subalgebra R Ω}
    (h : (A : Set Ω) ⊆ B) (hp : P ⊆ T) (hx : x ∈ Submodule.span A P) :
    x ∈ Submodule.span B T := by
  induction hx using Submodule.span_induction with
  | mem _ ha => exact Submodule.subset_span (hp ha)
  | zero => exact zero_mem _
  | add _ _ _ _ ha hb => exact add_mem ha hb
  | smul a y _ hy => exact (Submodule.span B T).smul_mem (⟨a,h a.property⟩ : B) hy

lemma support (k : Type*) [Field k] [Algebra k Ω]
    (K : Subfield Ω) (hx : x ∈ Algebra.adjoin K X) :
    ∃ D ⊆ (K : Set Ω), D.Finite ∧ x ∈ Algebra.adjoin k (D ∪ X) := by
  induction hx using Algebra.adjoin_induction with
  | mem _ h => exact ⟨∅,Set.empty_subset _, Set.finite_empty,Algebra.subset_adjoin (.inr h)⟩
  | algebraMap a => exact ⟨{(a : Ω)},Set.singleton_subset_iff.mpr a.property,
      Set.finite_singleton _,Algebra.subset_adjoin (.inl rfl)⟩
  | add _ _ _ _ h g =>
    obtain ⟨a,ha,fa,pa⟩ := h
    obtain ⟨b,hb,fb,pb⟩ := g
    refine ⟨a ∪ b,Set.union_subset ha hb,fa.union fb,add_mem ?_ ?_⟩
    · exact Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_left) pa
    · exact Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_right) pb
  | mul _ _ _ _ h g =>
    obtain ⟨a,ha,fa,pa⟩ := h
    obtain ⟨b,hb,fb,pb⟩ := g
    refine ⟨a ∪ b,Set.union_subset ha hb,fa.union fb,mul_mem ?_ ?_⟩
    · exact Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_left) pa
    · exact Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_right) pb

lemma span_support (k : Type*) [Field k] [Algebra k Ω]
    (K : Subfield Ω) (hx : x ∈ Submodule.span (Algebra.adjoin K X) P) :
    ∃ D ⊆ (K : Set Ω), D.Finite ∧ x ∈ Submodule.span (Algebra.adjoin k (D ∪ X)) P := by
  induction hx using Submodule.span_induction with
  | mem _ h => exact ⟨∅,Set.empty_subset _,Set.finite_empty,Submodule.subset_span h⟩
  | zero => exact ⟨∅,Set.empty_subset _,Set.finite_empty,zero_mem _⟩
  | add _ _ _ _ h g =>
    obtain ⟨a,ha,fa,pa⟩ := h
    obtain ⟨b,hb,fb,pb⟩ := g
    refine ⟨a ∪ b,Set.union_subset ha hb,fa.union fb,add_mem ?_ ?_⟩
    · exact span_mono (Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_left))
        Set.Subset.rfl pa
    · exact span_mono (Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_right))
        Set.Subset.rfl pb
  | smul c y _ h =>
    obtain ⟨a,ha,fa,pa⟩ := h
    obtain ⟨b,hb,fb,pb⟩ := support k K c.property
    let A := Algebra.adjoin k (a ∪ b ∪ X)
    have hc : (c : Ω) ∈ A :=
      Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_right) pb
    refine ⟨a ∪ b,Set.union_subset ha hb,fa.union fb,
      (Submodule.span A P).smul_mem (⟨c,hc⟩ : A) ?_⟩
    exact span_mono (Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_left))
      Set.Subset.rfl pa

lemma of_span (A : Subalgebra k Ω) (hp : P ⊆ A) (I : Ideal A)
    (hI : ∀ p : A, (p : Ω) ∈ P → p ∈ I) (hx : x ∈ Submodule.span A P) :
    ∃ a ∈ I, (a : Ω) = x := by
  induction hx using Submodule.span_induction with
  | mem a ha => exact ⟨⟨a,hp ha⟩,hI _ ha,rfl⟩
  | zero => exact ⟨0,zero_mem _,rfl⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨a,ha,rfl⟩ := ha
    obtain ⟨b,hb,rfl⟩ := hb
    exact ⟨a+b,add_mem ha hb,rfl⟩
  | smul c y _ hy =>
    obtain ⟨a,ha,rfl⟩ := hy
    exact ⟨c*a,Ideal.mul_mem_left _ _ ha,rfl⟩

lemma mod_constant (K : Subfield Ω) (hk : ∀ a : k, algebraMap k Ω a ∈ K)
    (hY : Y ⊆ K) (A : Subalgebra k Ω) (e : A = Algebra.adjoin k (Y ∪ X))
    (I : Ideal A) (hI : ∀ a : A, (a : Ω) ∈ X → a ∈ I)
    (x : A) : ∃ c : A, (c : Ω) ∈ K ∧ x - c ∈ I := by
  have h (z : Ω) (hz : z ∈ Algebra.adjoin k (Y ∪ X)) :
      ∃ a : A, (a : Ω) = z ∧ ∃ c : A, (c : Ω) ∈ K ∧ a - c ∈ I := by
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      let a : A := ⟨z,by rw [e]; exact Algebra.subset_adjoin hz⟩
      refine ⟨a,rfl,?_⟩
      rcases hz with hz|hz
      · exact ⟨a,hY hz,by simp⟩
      · exact ⟨0,K.zero_mem,by rw [sub_zero];exact hI _ hz⟩
    | algebraMap c => exact ⟨algebraMap k A c,rfl,algebraMap k A c,hk c,by simp⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨a,rfl,c,hc,ha⟩ := ha
      obtain ⟨b,rfl,d,hd,hb⟩ := hb
      exact ⟨a+b,rfl,c+d,add_mem hc hd,by rw [add_sub_add_comm]; exact add_mem ha hb⟩
    | mul _ _ _ _ ha hb =>
      obtain ⟨a,rfl,c,hc,ha⟩ := ha
      obtain ⟨b,rfl,d,hd,hb⟩ := hb
      refine ⟨a*b,rfl,c*d,mul_mem hc hd,?_⟩
      rw [show a*b-c*d = b*(a-c)+c*(b-d) by ring]
      exact add_mem (I.mul_mem_left _ ha) (I.mul_mem_left _ hb)
  obtain ⟨a,ha,he⟩ := h x (e ▸ x.property)
  rwa [← (Subtype.ext ha : a = x)]

end LUSupport
end

section
/- # 粗化时同时消去有限多个分母 -/
open LUSupport
namespace LUScale
variable {Ω : Type*} [Field Ω] {V W : ValuationSubring Ω}
  {K B : Subfield Ω} {X P Y T : Set Ω} {x : Ω}

lemma coeff_support (k : Type*) [Field k] [Algebra k Ω]
    (U : Set Ω) (hx : x ∈ Algebra.adjoin k (U ∪ X)) :
    ∃ D ⊆ U, D.Finite ∧ x ∈ Algebra.adjoin k (D ∪ X) := by
  induction hx using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with h | h
    · exact ⟨{a},Set.singleton_subset_iff.mpr h,Set.finite_singleton _,Algebra.subset_adjoin (.inl rfl)⟩
    · exact ⟨∅,Set.empty_subset _,Set.finite_empty,Algebra.subset_adjoin (.inr h)⟩
  | algebraMap a => exact ⟨∅,Set.empty_subset _,Set.finite_empty,Subalgebra.algebraMap_mem _ a⟩
  | add _ _ _ _ h g =>
    obtain ⟨a,ha,fa,pa⟩ := h
    obtain ⟨b,hb,fb,pb⟩ := g
    refine ⟨a ∪ b,Set.union_subset ha hb,fa.union fb,add_mem ?_ ?_⟩
    · exact Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_left) pa
    · exact Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_right) pb
  | mul _ _ _ _ h g =>
    obtain ⟨a,ha,fa,pa⟩ := h
    obtain ⟨b,hb,fb,pb⟩ := g
    refine ⟨a ∪ b,Set.union_subset ha hb,fa.union fb,mul_mem ?_ ?_⟩
    · exact Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_left) pa
    · exact Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_right) pb

lemma relation_support (k : Type*) [Field k] [Algebra k Ω]
    (U : Set Ω) (hx : x ∈ Submodule.span (Algebra.adjoin k (U ∪ X)) P) :
    ∃ D ⊆ U, D.Finite ∧ x ∈ Submodule.span (Algebra.adjoin k (D ∪ X)) P := by
  induction hx using Submodule.span_induction with
  | mem _ h => exact ⟨∅,Set.empty_subset _,Set.finite_empty,Submodule.subset_span h⟩
  | zero => exact ⟨∅,Set.empty_subset _,Set.finite_empty,zero_mem _⟩
  | add _ _ _ _ h g =>
    obtain ⟨a,ha,fa,pa⟩ := h
    obtain ⟨b,hb,fb,pb⟩ := g
    refine ⟨a ∪ b,Set.union_subset ha hb,fa.union fb,add_mem ?_ ?_⟩
    · exact span_mono (Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_left))
        Set.Subset.rfl pa
    · exact span_mono (Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_right))
        Set.Subset.rfl pb
  | smul c y _ h =>
    obtain ⟨a,ha,fa,pa⟩ := h
    obtain ⟨b,hb,fb,pb⟩ := coeff_support k U c.property
    let A := Algebra.adjoin k (a ∪ b ∪ X)
    have hc : (c : Ω) ∈ A :=
      Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_right) pb
    refine ⟨a ∪ b,Set.union_subset ha hb,fa.union fb,
      (Submodule.span A P).smul_mem (⟨c,hc⟩ : A) ?_⟩
    exact span_mono (Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_left))
      Set.Subset.rfl pa

lemma bound (V : ValuationSubring Ω) (K B : Subfield Ω) {x : Ω}
    (hx : x ∈ Algebra.adjoin B X) :
    let U := (B : Set Ω) ∩ (V : Set Ω)
    ∃ d ∈ U, d ≠ 0 ∧ d*x ∈ Algebra.adjoin K (U ∪ X) := by
  let U := (B : Set Ω) ∩ (V : Set Ω)
  let A := Algebra.adjoin K (U ∪ X)
  have hu (u : Ω) (h : u ∈ U) : u ∈ A := Algebra.subset_adjoin (Or.inl h)
  have h1 : (1 : Ω) ∈ U := ⟨B.one_mem,V.one_mem⟩
  have hm {a b : Ω} (ha : a ∈ U) (hb : b ∈ U) : a*b ∈ U :=
    ⟨mul_mem ha.1 hb.1,mul_mem ha.2 hb.2⟩
  induction hx using Algebra.adjoin_induction with
  | mem a ha => exact ⟨1,h1,one_ne_zero,by rw [one_mul]; exact Algebra.subset_adjoin (.inr ha)⟩
  | algebraMap b =>
    by_cases h : (b : Ω) ∈ V
    · exact ⟨1,h1,one_ne_zero,by rw [one_mul]; exact hu _ ⟨b.property,h⟩⟩
    have hn : (b : Ω) ≠ 0 := fun he => h (he.symm ▸ zero_mem V)
    exact ⟨(b : Ω)⁻¹,⟨inv_mem b.property,(V.mem_or_inv_mem _).resolve_left h⟩,inv_ne_zero hn,
      by change (b : Ω)⁻¹ * b ∈ A; rw [inv_mul_cancel₀ hn]; exact one_mem A⟩
  | add x y _ _ ha hb =>
    obtain ⟨a,hau,ha0,hax⟩ := ha
    obtain ⟨b,hbu,hb0,hby⟩ := hb
    refine ⟨a*b,hm hau hbu,mul_ne_zero ha0 hb0,?_⟩
    rw [show a*b*(x+y)=b*(a*x)+a*(b*y) by ring]
    exact add_mem (mul_mem (hu _ hbu) hax) (mul_mem (hu _ hau) hby)
  | mul x y _ _ ha hb =>
    obtain ⟨a,hau,ha0,hax⟩ := ha
    obtain ⟨b,hbu,hb0,hby⟩ := hb
    exact ⟨a*b,hm hau hbu,mul_ne_zero ha0 hb0,by rw [mul_mul_mul_comm];exact mul_mem hax hby⟩

lemma bound_rel (V : ValuationSubring Ω) (K B : Subfield Ω) {x : Ω}
    (hx : x ∈ Submodule.span (Algebra.adjoin B X) P) :
    let U := (B : Set Ω) ∩ (V : Set Ω)
    ∃ d ∈ U, d ≠ 0 ∧ d*x ∈ Submodule.span (Algebra.adjoin K (U ∪ X)) P := by
  let U := (B : Set Ω) ∩ (V : Set Ω)
  let A := Algebra.adjoin K (U ∪ X)
  let M := Submodule.span A P
  have hu (u : Ω) (h : u ∈ U) {x : Ω} (hx : x ∈ M) : u*x ∈ M :=
    M.smul_mem (⟨u,Algebra.subset_adjoin (Or.inl h)⟩ : A) hx
  have h1 : (1 : Ω) ∈ U := ⟨B.one_mem,V.one_mem⟩
  have hm {a b : Ω} (ha : a ∈ U) (hb : b ∈ U) : a*b ∈ U :=
    ⟨mul_mem ha.1 hb.1,mul_mem ha.2 hb.2⟩
  induction hx using Submodule.span_induction with
  | mem a ha => exact ⟨1,h1,one_ne_zero,by rw [one_mul];exact Submodule.subset_span ha⟩
  | zero => exact ⟨1,h1,one_ne_zero,by rw [mul_zero];exact zero_mem _⟩
  | add x y _ _ ha hb =>
    obtain ⟨a,hau,ha0,hax⟩ := ha
    obtain ⟨b,hbu,hb0,hby⟩ := hb
    refine ⟨a*b,hm hau hbu,mul_ne_zero ha0 hb0,?_⟩
    rw [show a*b*(x+y)=b*(a*x)+a*(b*y) by ring]
    exact add_mem (hu _ hbu hax) (hu _ hau hby)
  | smul c y _ hy =>
    obtain ⟨a,hau,ha0,hax⟩ := bound V K B c.property
    obtain ⟨b,hbu,hb0,hby⟩ := hy
    refine ⟨a*b,hm hau hbu,mul_ne_zero ha0 hb0,?_⟩
    change a*b*((c : Ω)*y) ∈ M
    rw [mul_mul_mul_comm]
    exact M.smul_mem (⟨_,hax⟩ : A) hby

lemma bound_all (V : ValuationSubring Ω) (K B : Subfield Ω) (fx : X.Finite)
    (hg : ∀ x ∈ X, x ∈ Submodule.span (Algebra.adjoin B X) P) :
    let U := (B : Set Ω) ∩ (V : Set Ω)
    ∃ d ∈ U, d ≠ 0 ∧ ∀ x ∈ X, d*x ∈ Submodule.span (Algebra.adjoin K (U ∪ X)) P := by
  let U := (B : Set Ω) ∩ (V : Set Ω)
  let A := Algebra.adjoin K (U ∪ X)
  let M := Submodule.span A P
  have hu (u : Ω) (h : u ∈ U) {x : Ω} (hx : x ∈ M) : u*x ∈ M :=
    M.smul_mem (⟨u,Algebra.subset_adjoin (Or.inl h)⟩ : A) hx
  suffices ∀ s : Set Ω, s.Finite → s ⊆ X → ∃ d ∈ U, d ≠ 0 ∧ ∀ x ∈ s, d*x ∈ M from
    this X fx Set.Subset.rfl
  intro s hs
  induction s,hs using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨1,⟨B.one_mem,V.one_mem⟩,one_ne_zero,by simp⟩
  | @insert a s ha hs ih =>
    intro h
    obtain ⟨d,hd,hd0,hda⟩ := bound_rel V K B (hg a (h (Set.mem_insert _ _)))
    obtain ⟨e,he,he0,hes⟩ := ih (fun _ hx => h (Set.mem_insert_of_mem _ hx))
    refine ⟨d*e,⟨mul_mem hd.1 he.1,mul_mem hd.2 he.2⟩,mul_ne_zero hd0 he0,?_⟩
    rintro x (rfl|hx)
    · rw [mul_comm d e,mul_assoc]; exact hu _ he hda
    · rw [mul_assoc]; exact hu _ hd (hes _ hx)

lemma div_span (A : Subalgebra K Ω) {y : Ω} (hy : y ∈ Submodule.span A P)
    (d : Ω) : y/d ∈ Submodule.span A ((fun a => a/d) '' P) := by
  induction hy using Submodule.span_induction with
  | mem a ha => exact Submodule.subset_span (Set.mem_image_of_mem _ ha)
  | zero => rw [zero_div]; exact zero_mem _
  | add _ _ _ _ ha hb => rw [add_div];exact add_mem ha hb
  | smul c y _ hy =>
    change (c : Ω)*y/d ∈ _
    rw [mul_div_assoc]
    exact Submodule.smul_mem _ c hy
end LUScale
end

section
/- # 有限型代数在有理点的高度及其有限见证
多项式环的高度证明改编自 tamnd/singularity-lean (a054824) 的
Singularity.Algebra.HypersurfaceHeight，Apache License 2.0。
-/
open Ideal
namespace LUHeight
variable {k : Type*} [Field k]
set_option maxHeartbeats 800000 in
theorem le_height_isMaximal_mvPolynomial :
    ∀ (n : ℕ) (M : Ideal (MvPolynomial (Fin n) k)) [M.IsMaximal], (n : ℕ∞) ≤ M.height
  | 0, _, _ => by simp
  | n + 1, M, hM => by
    let e := (MvPolynomial.finSuccEquiv k n).toRingEquiv
    let M' : Ideal (Polynomial (MvPolynomial (Fin n) k)) := M.map e
    have : M'.IsMaximal := map_isMaximal_of_equiv e
    have hM' : M'.height = M.height := e.height_map M
    have : (M'.under (MvPolynomial (Fin n) k)).IsMaximal :=
      Polynomial.isMaximal_comap_C_of_isJacobsonRing M'
    have : M'.LiesOver (M'.under (MvPolynomial (Fin n) k)) := ⟨rfl⟩
    have h := Polynomial.height_eq_height_add_one (M'.under (MvPolynomial (Fin n) k)) M'
    have ih := le_height_isMaximal_mvPolynomial n (M'.under (MvPolynomial (Fin n) k))
    rw [← hM', h]
    push_cast
    exact add_le_add_left ih 1

set_option maxHeartbeats 1000000 in
lemma le_height_maximal (k : Type*) [Field k] (B : Type*) [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B] (Q : Ideal B) [Q.IsMaximal]
    (n : ℕ) (h : (n : Cardinal) ≤ Algebra.trdeg k B) :
    (n : ℕ∞) ≤ Q.height := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k B
  let A := MvPolynomial (Fin s) k
  let : Algebra A B := g.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun x ↦ (g.commutes x).symm
  have : Algebra.IsIntegral A B := ⟨hint⟩
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have hs : Algebra.trdeg k B = s := by
    have hh := lift_trdeg_add_eq k (MvPolynomial (Fin s) k) B
    rw [trdeg_eq_zero (R := MvPolynomial (Fin s) k) (A := B), MvPolynomial.trdeg_of_isDomain] at hh
    simpa using hh.symm
  rw [hs] at h
  have hns : n ≤ s := by exact_mod_cast h
  let P : Ideal A := Q.under A
  have : Q.LiesOver P := ⟨rfl⟩
  have : P.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A) Q
  have hle : P.height ≤ Q.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown P Q]
    exact le_self_add
  exact (Nat.cast_le.mpr hns).trans ((le_height_isMaximal_mvPolynomial s P).trans hle)

lemma height_witness {B : Type*} [CommRing B] (Q : Ideal B) [Q.IsPrime]
    (n : ℕ) (hn : (n : ℕ∞) ≤ Q.height) :
    ∃ S : Set B, S.Finite ∧ ∀ (A : Type*) [CommRing A] (f : A →+* B),
      S ⊆ Set.range f → (n : ℕ∞) ≤ (Q.comap f).height := by
  classical
  let q : PrimeSpectrum B := ⟨Q,inferInstance⟩
  obtain ⟨p,hl,hp⟩ := Order.exists_series_of_le_height q
    (n := n) (by rw [← PrimeSpectrum.height_eq_orderHeight]; exact hn)
  have hex (i : Fin p.length) :
      ∃ x ∈ (p i.succ).asIdeal, x ∉ (p i.castSucc).asIdeal :=
    SetLike.not_le_iff_exists.mp
      (not_le_of_gt (show (p i.castSucc).asIdeal < (p i.succ).asIdeal from p.step i))
  choose x hx hx' using hex
  refine ⟨Set.range x,Set.finite_range _,?_⟩
  intro A _ f hs
  let r : LTSeries (PrimeSpectrum A) := ⟨p.length,fun i => PrimeSpectrum.comap f (p i),by
    intro i
    change ((p i.castSucc).asIdeal.comap f) < ((p i.succ).asIdeal.comap f)
    refine lt_of_le_not_ge (Ideal.comap_mono (show (p i.castSucc).asIdeal ≤
      (p i.succ).asIdeal from le_of_lt (p.step i))) ?_
    obtain ⟨a,ha⟩ := hs (Set.mem_range_self i)
    exact fun h => hx' i (ha ▸ (show f a ∈ (p i.castSucc).asIdeal from h
      (show f a ∈ (p i.succ).asIdeal by rw [ha]; exact hx i)))⟩
  change (n : ℕ∞) ≤ (PrimeSpectrum.comap f q).asIdeal.height
  rw [← hp,(PrimeSpectrum.comap f q).height_eq_orderHeight]
  apply Order.length_le_height (p := r)
  change PrimeSpectrum.comap f p.last ≤ PrimeSpectrum.comap f q
  rw [hl]

lemma regular (A : Type*) [CommRing A] [IsNoetherianRing A] (p : Ideal A) [p.IsPrime]
    (T : Set A) (ht : T.Finite) (he : p = Ideal.span T) (hc : (T.ncard : ℕ∞) ≤ p.height) :
    IsRegularLocalRing (Localization.AtPrime p) := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← Localization.AtPrime.map_eq_maximalIdeal,
      IsLocalization.AtPrime.ringKrullDim_eq_height p]
  have h1 := Ideal.spanFinrank_map_le_of_fg (algebraMap A (Localization.AtPrime p))
    p.fg_of_isNoetherianRing
  have h2 : p.spanFinrank ≤ T.ncard := by
    rw [he]
    exact Submodule.spanFinrank_span_le_ncard_of_finite ht
  exact_mod_cast (show ((p.map (algebraMap A (Localization.AtPrime p))).spanFinrank : ℕ∞) ≤
    p.height from le_trans (Nat.cast_le.mpr (h1.trans h2)) hc)

end LUHeight
end

section
/- # 将带参数的有限生成代数下降到底域 -/
open ValuationSubring LUSupport LUHeight
namespace LUCover

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (V : ValuationSubring Ω) (K : Subfield Ω)

lemma center_eq_span (hk : ∀ a : k, algebraMap k Ω a ∈ K)
    (ht : ∀ a ∈ K, V.valuation a < 1 → a = 0)
    (D X P : Set Ω) (hD : D ⊆ K) (hX : ∀ x ∈ X, V.valuation x < 1)
    (hP : P ⊆ X) (A : Subalgebra k Ω) (e : A = Algebra.adjoin k (D ∪ X))
    (hA : ∀ a : A, (a : Ω) ∈ V)
    (hg : ∀ x ∈ X, x ∈ Submodule.span A P) :
    V.centerOn A hA = Ideal.span {a : A | (a : Ω) ∈ P} := by
  let I := Ideal.span {a : A | (a : Ω) ∈ P}
  let Q := V.centerOn A hA
  have hi : I ≤ Q := Ideal.span_le.mpr fun x hx => (mem_centerOn_iff _ _ _ _).mpr (hX x (hP hx))
  have hp : P ⊆ A := fun x hx => by
    rw [e]
    exact Algebra.subset_adjoin (.inr (hP hx))
  have hI (x : A) (hx : (x : Ω) ∈ X) : x ∈ I := by
    obtain ⟨y,hy,h⟩ := of_span A hp I (fun _ hp => Ideal.subset_span hp) (hg x hx)
    exact (Subtype.ext h : y = x) ▸ hy
  refine le_antisymm (fun x hx => ?_) hi
  obtain ⟨c,hc,hxc⟩ := mod_constant K hk hD A e I hI x
  have hcQ : c ∈ Q := by simpa using Q.sub_mem hx (hi hxc)
  have hc0 : c = 0 := Subtype.ext (ht _ hc ((mem_centerOn_iff _ _ _ _).mp hcQ))
  rwa [hc0,sub_zero] at hxc

lemma maximal (hr : ∀ a ∈ V, ∃ c ∈ K, V.valuation (a-c) < 1)
    (B : Subalgebra K Ω) (hB : ∀ a : B, (a : Ω) ∈ V) :
    (V.centerOn B hB).IsMaximal := by
  let Q := V.centerOn B hB
  refine Ideal.isMaximal_iff.mpr ⟨Q.ne_top_iff_one.mp (Ideal.IsPrime.ne_top (I := Q)
    inferInstance),?_⟩
  intro J x h hx hJ
  obtain ⟨c,hc,hv⟩ := hr _ (hB x)
  let b : K := ⟨c,hc⟩
  have he : x - algebraMap K B b ∈ Q := (mem_centerOn_iff _ _ _ _).mpr hv
  have hb : b ≠ 0 := by
    rintro hb
    rw [hb,map_zero,sub_zero] at he
    exact hx he
  have hj : algebraMap K B b ∈ J := by simpa using J.sub_mem hJ (h he)
  exact (J.eq_top_iff_one.mp (J.eq_top_of_isUnit_mem hj ((isUnit_iff_ne_zero.mpr hb).map _)))

set_option maxHeartbeats 1000000 in
lemma descend (hk : ∀ a : k, algebraMap k Ω a ∈ K)
    (hK : (K : Set Ω) ⊆ V)
    (ht : ∀ a ∈ K, V.valuation a < 1 → a = 0)
    (hr : ∀ a ∈ V, ∃ c ∈ K, V.valuation (a-c) < 1)
    (S X P : Set Ω) (fs : S.Finite) (fx : X.Finite)
    (hs : S ⊆ Algebra.adjoin K X) (hx : ∀ x ∈ X, V.valuation x < 1)
    (hp : P ⊆ X) (hg : ∀ x ∈ X, x ∈ Submodule.span (Algebra.adjoin K X) P)
    (hd : (P.ncard : Cardinal) ≤ Algebra.trdeg K (Algebra.adjoin K X)) :
    ∃ T : Set Ω, T.Finite ∧ S ⊆ IntermediateField.adjoin k T ∧
      ∃ h : ∀ x ∈ Algebra.adjoin k T, x ∈ V,
        IsRegularLocalRing (Localization.AtPrime
          (V.centerOn (Algebra.adjoin k T) (fun a => h _ a.property))) := by
  classical
  let B := Algebra.adjoin K X
  have hB : ∀ x ∈ B, x ∈ V := by
    intro x hx'
    induction hx' using Algebra.adjoin_induction with
    | mem z hz => exact (V.valuation_le_one_iff _).mp (hx z hz).le
    | algebraMap a => exact hK a.property
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | mul _ _ _ _ ha hb => exact mul_mem ha hb
  let Q := V.centerOn B (fun a => hB _ a.property)
  have : Q.IsMaximal := maximal V K hr _ _
  have : Algebra.FiniteType K B := .adjoin_of_finite fx
  obtain ⟨W,fw,hw⟩ := height_witness Q _ (le_height_maximal K B Q P.ncard hd)
  have hwB : (Subtype.val '' W : Set Ω) ⊆ B := by rintro _ ⟨a,_,rfl⟩; exact a.property
  obtain ⟨D,hD,fD,h1⟩ := gather (fs.union (fw.image Subtype.val))
    (fun x T => x ∈ Algebra.adjoin k (T ∪ X))
    (fun _ _ _ h hx => Algebra.adjoin_mono (Set.union_subset_union_left _ h) hx)
    (fun _ h => support k K (Set.union_subset hs hwB h))
  obtain ⟨E,hE,fE,h2⟩ := gather fx
    (fun x T => x ∈ Submodule.span (Algebra.adjoin k (T ∪ X)) P)
    (fun _ _ _ h => span_mono (Algebra.adjoin_mono (Set.union_subset_union_left _ h))
      Set.Subset.rfl)
    (fun x h => span_support k K (hg x h))
  let A := Algebra.adjoin k (D ∪ E ∪ X)
  have f : (D ∪ E ∪ X).Finite := (fD.union fE).union fx
  have : Algebra.FiniteType k A := .adjoin_of_finite f
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hAB : (A : Set Ω) ⊆ B := by
    intro x h
    induction h using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with h|h
      · exact B.algebraMap_mem (⟨z,Set.union_subset hD hE h⟩ : K)
      · exact Algebra.subset_adjoin h
    | algebraMap a => exact B.algebraMap_mem (⟨_,hk a⟩ : K)
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | mul _ _ _ _ ha hb => exact mul_mem ha hb
  have hA : ∀ a : A, (a : Ω) ∈ V := fun a => hB _ (hAB a.property)
  let j : A →+* B := A.val.toRingHom.codRestrict B (fun a => hAB a.property)
  have h3 (x : Ω) (h : x ∈ S ∪ Subtype.val '' W) : x ∈ A :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_left) (h1 x h)
  have h4 : W ⊆ Set.range j := fun w hw => ⟨⟨w,h3 _ (.inr ⟨w,hw,rfl⟩)⟩,rfl⟩
  refine ⟨D ∪ E ∪ X,f,fun x h => IntermediateField.algebra_adjoin_le_adjoin k _
    (h3 x (.inl h)),fun _ h => hB _ (hAB h),?_⟩
  let T := {a : A | (a : Ω) ∈ P}
  have ft : T.Finite := (fx.subset hp).preimage Subtype.val_injective.injOn
  have hcard : T.ncard ≤ P.ncard :=
    Set.ncard_le_ncard_of_injOn Subtype.val (fun _ h => h) Subtype.val_injective.injOn (fx.subset hp)
  have he : V.centerOn A hA = Q.comap j := by
    ext x
    rw [Ideal.mem_comap,mem_centerOn_iff,mem_centerOn_iff]
    rfl
  apply regular A (V.centerOn A hA) T ft
  · exact center_eq_span V K hk ht (D ∪ E) X P (Set.union_subset hD hE) hx hp A rfl hA
      (fun x h => span_mono (Algebra.adjoin_mono (Set.union_subset_union_left _
        Set.subset_union_right)) Set.Subset.rfl (h2 x h))
  · rw [he]
    exact le_trans (Nat.cast_le.mpr hcard) (hw A j h4)

end LUCover
end

section
/- # 带指定参数的有限子代数与扩张 -/
open LUSupport
namespace LU
variable {L : Type*} [Field L] {K D : Subfield L} {V : ValuationSubring L}
  {X P S T : Set L} {n : ℕ} {x y z : L}

def Frame (V : ValuationSubring L) (K : Subfield L) (X P : Set L) : Prop :=
  X.Finite ∧ (∀ x ∈ X, V.valuation x < 1) ∧ P ⊆ X ∧
    ∀ x ∈ X, x ∈ Submodule.span (Algebra.adjoin K X) P

def Good (V : ValuationSubring L) (K : Subfield L) (n : ℕ) (S : Set L) : Prop :=
  ∃ X P : Set L, Frame V K X P ∧ P.ncard ≤ n ∧ S ⊆ Algebra.adjoin K X

def Covers (V : ValuationSubring L) (K D : Subfield L) (n : ℕ) : Prop :=
  ∀ S : Set L, S.Finite → S ⊆ D → S ⊆ V → Good V K n S

lemma span_mul {A : Subalgebra K L} (hx : x ∈ A) (hy : y ∈ Submodule.span A P) :
    x*y ∈ Submodule.span A P := (Submodule.span A P).smul_mem (⟨x,hx⟩ : A) hy

lemma decomp (K : Subfield L) (h : x ∈ Algebra.adjoin K X) :
    ∃ c ∈ K, x-c ∈ Submodule.span (Algebra.adjoin K X) X := by
  let A := Algebra.adjoin K X
  induction h using Algebra.adjoin_induction with
  | mem a ha => exact ⟨0,K.zero_mem,by rw [sub_zero]; exact Submodule.subset_span ha⟩
  | algebraMap a => exact ⟨a,a.property,by change (a : L)-a ∈ _; rw [sub_self]; exact zero_mem _⟩
  | add a b _ _ h g =>
    obtain ⟨c,hc,ec⟩ := h
    obtain ⟨d,hd,ed⟩ := g
    exact ⟨c+d,add_mem hc hd,by rw [add_sub_add_comm]; exact add_mem ec ed⟩
  | mul a b ha _ h g =>
    obtain ⟨c,hc,ec⟩ := h
    obtain ⟨d,hd,ed⟩ := g
    refine ⟨c*d,mul_mem hc hd,?_⟩
    rw [show a*b-c*d=a*(b-d)+d*(a-c) by ring]
    exact add_mem (span_mul ha ed) (span_mul (show d ∈ A from A.algebraMap_mem (⟨d,hd⟩ : K)) ec)

lemma bounded (hk : (K : Set L) ⊆ V) (hX : ∀ x ∈ X, V.valuation x < 1)
    (h : x ∈ Algebra.adjoin K X) : x ∈ V := by
  induction h using Algebra.adjoin_induction with
  | mem a ha => exact (V.valuation_le_one_iff _).mp (hX _ ha).le
  | algebraMap a => exact hk a.property
  | add _ _ _ _ h g => exact add_mem h g
  | mul _ _ _ _ h g => exact mul_mem h g

lemma small_span (hk : (K : Set L) ⊆ V) (hX : ∀ x ∈ X, V.valuation x < 1)
    (h : x ∈ Submodule.span (Algebra.adjoin K X) X) : V.valuation x < 1 := by
  induction h using Submodule.span_induction with
  | mem _ h => exact hX _ h
  | zero => simp
  | add _ _ _ _ h g => exact (V.valuation.map_add _ _).trans_lt (max_lt h g)
  | smul c y _ h =>
    change V.valuation ((c : L)*y) < 1
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr
      (bounded hk hX c.property))).trans_lt h

lemma Frame.to_span (h : Frame V K X P)
    (hx : x ∈ Submodule.span (Algebra.adjoin K X) X) :
    x ∈ Submodule.span (Algebra.adjoin K X) P :=
  Submodule.span_le.mpr (fun _ hy => h.2.2.2 _ hy) hx

lemma Frame.small (h : Frame V K X P) (hk : (K : Set L) ⊆ V)
    (hx : x ∈ Algebra.adjoin K X) (hv : V.valuation x < 1) :
    x ∈ Submodule.span (Algebra.adjoin K X) P := by
  obtain ⟨c,hc,hd⟩ := decomp K hx
  have h' := (V.valuation.map_sub x (x-c)).trans_lt (max_lt hv (small_span hk h.2.1 hd))
  rw [sub_sub_cancel] at h'
  have hc0 := Classical.byContradiction fun hn => h'.ne (LUResidue.trivial V hk hc hn)
  rw [hc0,sub_zero] at hd
  exact h.to_span hd

def Ext (V : ValuationSubring L) (K : Subfield L) (X P : Set L) (x : L) : Prop :=
  ∃ Y : Set L, X ⊆ Y ∧ Frame V K Y P ∧ x ∈ Algebra.adjoin K Y

lemma Frame.ext_of_mem (h : Frame V K X P) (hx : x ∈ Algebra.adjoin K X) : Ext V K X P x :=
  ⟨X,Set.Subset.rfl,h,hx⟩

lemma extend_all (h : Frame V K X P) (fs : S.Finite)
    (hs : ∀ x ∈ S, Ext V K X P x) :
    ∃ Y : Set L, X ⊆ Y ∧ Frame V K Y P ∧ S ⊆ Algebra.adjoin K Y := by
  induction S,fs using Set.Finite.induction_on with
  | empty => exact ⟨X,Set.Subset.rfl,h,Set.empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨Y,hY,h1,ha⟩ := hs a (Set.mem_insert _ _)
    obtain ⟨Z,hZ,h2,hb⟩ := ih (fun x hx => hs x (Set.mem_insert_of_mem _ hx))
    refine ⟨Y ∪ Z,hY.trans Set.subset_union_left,⟨h1.1.union h2.1,?_,
      h1.2.2.1.trans Set.subset_union_left,?_⟩,Set.insert_subset
        (Algebra.adjoin_mono Set.subset_union_left ha)
        (fun _ hx => Algebra.adjoin_mono Set.subset_union_right (hb hx))⟩
    · exact fun x hx => Or.elim hx (h1.2.1 x) (h2.2.1 x)
    · rintro x (hx|hx)
      · exact span_mono (Algebra.adjoin_mono Set.subset_union_left) Set.Subset.rfl (h1.2.2.2 x hx)
      · exact span_mono (Algebra.adjoin_mono Set.subset_union_right) Set.Subset.rfl (h2.2.2.2 x hx)

lemma Frame.extend_root (h : Frame V K X P) (hz : V.valuation z < 1)
    (hy : V.valuation y < 1) (hy' : y ∈ Submodule.span (Algebra.adjoin K (insert z X)) P)
    (he : (1-y)*z ∈ Submodule.span (Algebra.adjoin K (insert z X)) P) :
    ∃ Y : Set L, X ⊆ Y ∧ Frame V K Y P ∧ z ∈ Y ∧ (1-y)⁻¹ ∈ Algebra.adjoin K Y := by
  let w := (1-y)⁻¹-1
  have hv : V.valuation (1-y) = 1 := by
    rw [sub_eq_add_neg]
    exact Valuation.map_one_add_of_lt _ (by rwa [Valuation.map_neg])
  have hn : 1-y ≠ 0 := fun h0 => zero_ne_one (by rwa [h0,map_zero] at hv)
  have hw : w = (1-y)⁻¹ * y := by unfold w; field_simp; ring
  have hwv : V.valuation w < 1 := by rw [hw,map_mul,map_inv₀,hv,inv_one,one_mul]; exact hy
  let Y := insert w (insert z X)
  let A := Algebra.adjoin K Y
  have hi : insert z X ⊆ Y := Set.subset_insert _ _
  have hi' : X ⊆ Y := (Set.subset_insert _ _).trans hi
  have hwA : (1-y)⁻¹ ∈ A := by
    simpa [w] using add_mem (show w ∈ A from Algebra.subset_adjoin (Set.mem_insert _ _)) (one_mem A)
  refine ⟨Y,hi',⟨(h.1.insert z).insert w,?_,h.2.2.1.trans hi',?_⟩,hi (Set.mem_insert _ _),hwA⟩
  · rintro a (rfl|rfl|ha)
    · exact hwv
    · exact hz
    · exact h.2.1 a ha
  · rintro a (ha|ha|ha)
    · rw [show a = w from ha,hw]
      exact span_mul hwA (span_mono (Algebra.adjoin_mono hi) Set.Subset.rfl hy')
    · rw [show a = z from ha]
      simpa only [inv_mul_cancel_left₀ hn] using
        span_mul hwA (span_mono (Algebra.adjoin_mono hi) Set.Subset.rfl he)
    · exact span_mono (Algebra.adjoin_mono hi') Set.Subset.rfl (h.2.2.2 a ha)

lemma Frame.frac (h : Frame V K X P) (hk : (K : Set L) ⊆ V)
    (hy : y ∈ Algebra.adjoin K X) (hv : V.valuation y = 1)
    (hx : x*y ∈ Algebra.adjoin K X) : Ext V K X P x := by
  let A := Algebra.adjoin K X
  obtain ⟨c,hc,hd⟩ := decomp K hy
  have hlt := small_span hk h.2.1 hd
  have hc0 : c ≠ 0 := by rintro rfl; rw [sub_zero,hv] at hlt; exact lt_irrefl _ hlt
  have hci : c⁻¹ ∈ A := A.algebraMap_mem (⟨_,inv_mem hc⟩ : K)
  let b := 1-y*c⁻¹
  have hb : b = -(c⁻¹*(y-c)) := by unfold b; field_simp; ring
  have hvb : V.valuation b < 1 := by
    rw [hb,Valuation.map_neg,map_mul,map_inv₀,LUResidue.trivial V hk hc hc0,inv_one,one_mul]
    exact hlt
  have hbs : b ∈ Submodule.span A P := by rw [hb]; exact neg_mem (span_mul hci (h.to_span hd))
  obtain ⟨Y,hY,fY,_,hi⟩ := h.extend_root (z := 0) (by simp) hvb
    (span_mono (Algebra.adjoin_mono (Set.subset_insert _ _)) Set.Subset.rfl hbs)
    (by rw [mul_zero]; exact zero_mem _)
  have hy0 : y ≠ 0 := fun hy0 => zero_ne_one (by rwa [hy0,map_zero] at hv)
  refine ⟨Y,hY,fY,?_⟩
  have hh := mul_mem (Algebra.adjoin_mono (R := K) hY (mul_mem hx hci)) hi
  unfold b at hh
  rwa [sub_sub_cancel, mul_assoc x y, mul_inv_cancel_right₀ (mul_ne_zero hy0 (inv_ne_zero hc0))] at hh

end LU
end

section
/- # 子域中的构造及纯不可分扩张 -/
namespace LU
open LUSupport
variable {L M : Type*} [Field L] [Field M] {K D : Subfield L} {V : ValuationSubring L}
  {S : Set L} {n : ℕ}

lemma Good.map (h : Good V K n S) (f : L →+* M) {W : ValuationSubring M}
    {B : Subfield M} (hb : ∀ x ∈ K, f x ∈ B)
    (hv : ∀ x, V.valuation x < 1 → W.valuation (f x) < 1) :
    Good W B n (f '' S) := by
  obtain ⟨X,P,⟨fx,hx,hp,hg⟩,hc,hs⟩ := h
  let A := Algebra.adjoin B (f '' X)
  have hm (x : L) (h : x ∈ Algebra.adjoin K X) : f x ∈ A := by
    induction h using Algebra.adjoin_induction with
    | mem a ha => exact Algebra.subset_adjoin (Set.mem_image_of_mem _ ha)
    | algebraMap a => exact A.algebraMap_mem (⟨_,hb a a.property⟩ : B)
    | add _ _ _ _ h g => rw [map_add]; exact add_mem h g
    | mul _ _ _ _ h g => rw [map_mul]; exact mul_mem h g
  refine ⟨_,f '' P,⟨fx.image f,?_,Set.image_mono hp,?_⟩,
    (Set.ncard_image_le (s := P) (f := f) (fx.subset hp)).trans hc,?_⟩
  · rintro _ ⟨x,h,rfl⟩
    exact hv x (hx x h)
  · rintro _ ⟨x,h,rfl⟩
    have h' := hg x h
    clear h
    induction h' using Submodule.span_induction with
    | mem a ha => exact Submodule.subset_span (Set.mem_image_of_mem _ ha)
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ h g => rw [map_add]; exact add_mem h g
    | smul c y _ h =>
      change f ((c : L)*y) ∈ _
      rw [map_mul]
      exact span_mul (hm _ c.property) h
  · rintro _ ⟨x,h,rfl⟩
    exact hm x (hs h)

lemma small_comap {W : ValuationSubring M} (f : L →+* M) (x : L) :
    (W.comap f).valuation x < 1 ↔ W.valuation (f x) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or,ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap,map_inv₀,map_eq_zero]

lemma Good.mono (h : Good V K n S) {T : Set L} (ht : T ⊆ S) : Good V K n T := by
  obtain ⟨X,P,f,c,s⟩ := h
  exact ⟨X,P,f,c,ht.trans s⟩

lemma Covers.perfect [IsAlgClosed L] [IsAlgClosed K] (h : Covers V K D n) :
    Covers V K (perfectClosure D L).toSubfield n := by
  classical
  intro S fs hs hv
  let p := ringExpChar L
  have : ExpChar L p := inferInstanceAs (ExpChar L (ringExpChar L))
  have : ExpChar D p := D.subtype.expChar D.subtype_injective p
  have he : ∃ i : ℕ, ∀ x ∈ S, x ^ p ^ i ∈ D := by
    clear hv
    induction S,fs using Set.Finite.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert a s _ _ ih =>
      obtain ⟨i,y,hiy⟩ := (mem_perfectClosure_iff_pow_mem (F := D) (E := L) p).mp
        (hs (Set.mem_insert _ _))
      obtain ⟨j,hj⟩ := ih (fun _ h => hs (Set.mem_insert_of_mem _ h))
      refine ⟨i+j,?_⟩
      rintro x (rfl|hx)
      · rw [pow_add,pow_mul,←hiy]; exact pow_mem y.property _
      · rw [add_comm,pow_add,pow_mul]; exact pow_mem (hj x hx) _
  obtain ⟨i,hi⟩ := he
  let f := iterateFrobeniusEquiv L p i
  have g : Good V K n (f '' S) := h _ (fs.image f) (Set.image_subset_iff.mpr hi)
    (Set.image_subset_iff.mpr fun _ hx => pow_mem (hv hx) _)
  have hb (x : L) (hx : x ∈ K) : f.symm x ∈ K := by
    have hp : 0 < p ^ i := pow_pos (expChar_pos L p) _
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (⟨x,hx⟩ : K) hp
    have e : f (y : L) = x := congrArg Subtype.val hy
    rw [← e,f.symm_apply_apply]
    exact y.property
  have hw (x : L) (hx : V.valuation x < 1) : V.valuation (f.symm x) < 1 := by
    have e : f.symm x ^ p ^ i = x := f.apply_symm_apply x
    by_contra! hn
    apply hx.not_ge
    conv_rhs => rw [← e,map_pow]
    exact one_le_pow₀ hn
  have h' := g.map f.symm.toRingHom hb (W := V) hw
  exact h'.mono (fun x hx => ⟨f x,Set.mem_image_of_mem _ hx,f.symm_apply_apply x⟩)
end LU
end

section
/- # 秩一赋值下的稠密代数扩张 -/
open scoped NNReal Topology
open Polynomial Filter LUSupport Singularity.T3CompletionDegree
namespace LU
variable {L : Type*} [Field L] {K D : Subfield L} {V : ValuationSubring L}
  {S : Set L} {n : ℕ} {x : L}

lemma expand_root (f : L[X]) (a d x : L) (hd : d ≠ 0) (hf : f.eval x = 0)
    (he : f.derivative.eval a ≠ 0) :
    let z := (x-a)/d
    let b := fun i : ℕ => -((hasseDeriv (i+2) f).eval a * d^(i+1))/f.derivative.eval a
    (1 - ∑ i ∈ Finset.range f.natDegree, z^(i+1)*b i)*z =
      -(f.eval a)/(d*f.derivative.eval a) := by
  intro z b
  have h : (taylor a f).natDegree < f.natDegree + 2 := by rw [natDegree_taylor]; omega
  have h0 := taylor_eval_sub a f x
  rw [eval_eq_sum_range' h, Finset.sum_range_succ', Finset.sum_range_succ',
    taylor_coeff_zero,taylor_coeff_one,pow_zero,pow_one,mul_one,hf] at h0
  have hxd : x-a = z*d := by unfold z; rw [div_mul_cancel₀ _ hd]
  rw [eq_div_iff (mul_ne_zero hd he),sub_mul,one_mul,sub_mul,Finset.sum_mul,Finset.sum_mul]
  have hsum : (∑ i ∈ Finset.range f.natDegree,
      z^(i+1)*b i*z*(d*f.derivative.eval a)) =
      -(∑ i ∈ Finset.range f.natDegree, (taylor a f).coeff (i+1+1)*(x-a)^(i+1+1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold b
    rw [taylor_coeff,hxd,mul_pow, pow_succ z (i+1),pow_succ d (i+1)]
    field_simp
  rw [hsum,← mul_assoc,← hxd]
  linear_combination h0

section
variable [Valued L ℝ≥0] [(Valued.v : Valuation L ℝ≥0).IsNontrivial]

set_option maxHeartbeats 1200000 in
lemma scale_root (f : L[X]) (hx : x ∈ closure (D : Set L))
    (he : f.derivative.eval x ≠ 0) (hu : ∃ u ∈ D, u ≠ 0 ∧ Valued.v u < 1)
    (hv : Valued.v x ≤ 1) :
    ∃ a ∈ D, ∃ d ∈ D, d ≠ 0 ∧ f.derivative.eval a ≠ 0 ∧ Valued.v a ≤ 1 ∧
      Valued.v d < 1 ∧ Valued.v ((x-a)/d) < 1 ∧
      ∀ i ∈ Finset.range f.natDegree,
        Valued.v (-((hasseDeriv (i+2) f).eval a * d^(i+1))/f.derivative.eval a) < 1 := by
  let := rankOne (Valued.v : Valuation L ℝ≥0)
  let := Valued.toNormedField L ℝ≥0
  obtain ⟨u,hu,hu0,hu1⟩ := hu
  have eq (y : L) : Valued.v y < 1 ↔ ‖y‖ < 1 := by rw [norm_eq]; exact_mod_cast Iff.rfl
  have lim := tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((eq u).mp hu1)
  let b (y d : L) (i : ℕ) := -((hasseDeriv (i+2) f).eval y * d^(i+1))/f.derivative.eval y
  have h₁ : ∀ᶠ d : L in 𝓝 0, ‖d‖ < 1 ∧ ∀ i ∈ Finset.range f.natDegree, ‖b x d i‖ < 1 := by
    refine (continuousAt_id.norm.eventually (gt_mem_nhds (by simp))).and
      ((eventually_all_finset _).mpr fun i _ => ?_)
    have h : ContinuousAt (fun d => b x d i) 0 := by unfold b; fun_prop
    exact h.norm.eventually (gt_mem_nhds (by simp [b]))
  obtain ⟨j,hj,hb⟩ := (lim.eventually h₁).exists
  let d := u^j
  have hd : d ≠ 0 := pow_ne_zero _ hu0
  have h₂ : ∀ᶠ a : L in 𝓝 x, f.derivative.eval a ≠ 0 ∧ ‖(x-a)/d‖ < 1 ∧
      ∀ i ∈ Finset.range f.natDegree, ‖b a d i‖ < 1 := by
    refine (f.derivative.continuousAt.eventually_ne he).and (Filter.Eventually.and ?_
      ((eventually_all_finset _).mpr fun i hi => ?_))
    · have h : ContinuousAt (fun a => (x-a)/d) x := by fun_prop
      exact h.norm.eventually (gt_mem_nhds (by simp))
    · have h : ContinuousAt (fun a => b a d i) x := by
        unfold b
        exact (((hasseDeriv (i+2) f).continuousAt.mul continuousAt_const).neg).div
          f.derivative.continuousAt he
      exact h.norm.eventually (gt_mem_nhds (hb i hi))
  obtain ⟨a,ha,hea,hza,hba⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually h₂).exists
  have hz := (eq _).mpr hza
  have hd1 : Valued.v d < 1 := (eq _).mpr hj
  refine ⟨a,ha,d,pow_mem hu _,hd,hea,?_,hd1,hz,fun i hi => (eq _).mpr (hba i hi)⟩
  have hl : Valued.v (x-a) < 1 := by
    rw [← div_mul_cancel₀ (x-a) hd,map_mul]
    exact (mul_le_of_le_one_right' hd1.le).trans_lt hz
  simpa using (Valued.v : Valuation L ℝ≥0).map_sub_le hv hl.le

set_option maxHeartbeats 1200000 in
lemma prepare_root [PerfectField D] (heq : (Valued.v : Valuation L ℝ≥0).IsEquiv V.valuation)
    (hx : x ∈ closure (D : Set L)) (hxv : x ∈ V) (ha : IsAlgebraic D x)
    (hu : ∃ u ∈ D, u ≠ 0 ∧ Valued.v u < 1) :
    ∃ T : Set L, T ⊆ (D : Set L) ∩ (V : Set L) ∧ T.Finite ∧
      ∀ (K : Subfield L) (X P : Set L), (K : Set L) ⊆ V →
        Frame V K X P → T ⊆ Algebra.adjoin K X → Ext V K X P x := by
  classical
  let g := minpoly D x
  let f := g.map (algebraMap D L)
  have hf : f.eval x = 0 := by unfold f; rw [eval_map]; exact minpoly.aeval _ _
  have he : f.derivative.eval x ≠ 0 := by
    unfold f
    rw [derivative_map,eval_map]
    exact (PerfectField.separable_of_irreducible (minpoly.irreducible ha.isIntegral)).aeval_derivative_ne_zero (minpoly.aeval D x)
  have e {y : L} : Valued.v y < 1 ↔ V.valuation y < 1 := Valuation.isEquiv_iff_val_lt_one.mp heq
  have le (y : L) : Valued.v y ≤ 1 ↔ y ∈ V := by
    rw [← V.valuation_le_one_iff,← map_one V.valuation,← heq.le_iff_le,map_one]
  obtain ⟨a,haD,d,hdD,hd0,he',hav,hdv,hz,hb⟩ := scale_root f hx he hu ((le x).mpr hxv)
  let z := (x-a)/d
  let b := fun i : ℕ => -((hasseDeriv (i+2) f).eval a * d^(i+1))/f.derivative.eval a
  let R := Finset.range f.natDegree
  let y := ∑ i ∈ R, z^(i+1)*b i
  let c := -(f.eval a)/(d*f.derivative.eval a)
  have rel : (1-y)*z = c := expand_root f a d x hd0 hf he'
  have hcoeff (i : ℕ) : (taylor a f).coeff i ∈ D := by
    change (taylor (algebraMap D L (⟨a,haD⟩ : D)) (g.map (algebraMap D L))).coeff i ∈ D
    rw [← map_taylor,coeff_map]
    exact Subtype.property _
  have hD1 : f.derivative.eval a ∈ D := by rw [← taylor_coeff_one]; exact hcoeff _
  have hcD : c ∈ D := div_mem (neg_mem (by rw [← taylor_coeff_zero]; exact hcoeff _))
    (mul_mem hdD hD1)
  have hbD (i : ℕ) : b i ∈ D := by
    unfold b
    rw [← taylor_coeff]
    exact div_mem (neg_mem (mul_mem (hcoeff _) (pow_mem hdD _))) hD1
  have hy : V.valuation y < 1 := by
    refine V.valuation.map_sum_lt one_ne_zero fun i hi => ?_
    rw [map_mul,map_pow]
    exact (mul_le_of_le_one_left' (pow_le_one₀ zero_le (e.mp hz).le)).trans_lt
      (e.mp (hb i hi))
  have hc : V.valuation c < 1 := by
    rw [← rel,map_mul]
    exact (mul_le_of_le_one_left' (V.valuation.map_sub_le (by rw [map_one]) hy.le)).trans_lt
      (e.mp hz)
  let T := insert a (insert d (insert c (b '' (R : Set ℕ))))
  refine ⟨T,?_,(((R.finite_toSet.image b).insert c).insert d).insert a,?_⟩
  · rintro u (rfl|rfl|rfl|⟨i,hi,rfl⟩)
    · exact ⟨haD,(le _).mp hav⟩
    · exact ⟨hdD,(le _).mp hdv.le⟩
    · exact ⟨hcD,(V.valuation_le_one_iff _).mp hc.le⟩
    · exact ⟨hbD i,(le _).mp (hb i hi).le⟩
  intro K X P hk h hT
  let A := Algebra.adjoin K (insert z X)
  have hinc : Algebra.adjoin K X ≤ A := Algebra.adjoin_mono (Set.subset_insert _ _)
  have hy' : y ∈ Submodule.span A P := by
    refine Submodule.sum_mem _ fun i hi => span_mul
      (pow_mem (show z ∈ A from Algebra.subset_adjoin (Set.mem_insert _ _)) _) ?_
    exact span_mono hinc Set.Subset.rfl (h.small hk
      (hT (.inr (.inr (.inr (Set.mem_image_of_mem _ hi))))) (e.mp (hb i hi)))
  have hc' : (1-y)*z ∈ Submodule.span A P := by
    rw [rel]
    exact span_mono hinc Set.Subset.rfl (h.small hk (hT (.inr (.inr (.inl rfl)))) hc)
  obtain ⟨Y,hY,h',hz',_⟩ := h.extend_root (e.mp hz) hy hy' hc'
  have ht : T ⊆ Algebra.adjoin K Y := fun _ ht => Algebra.adjoin_mono hY (hT ht)
  refine ⟨Y,hY,h',?_⟩
  have hm := add_mem (mul_mem (show z ∈ Algebra.adjoin K Y from Algebra.subset_adjoin hz')
    (ht (.inr (.inl rfl)))) (ht (.inl rfl))
  rwa [show z*d = x-a from div_mul_cancel₀ _ hd0,sub_add_cancel] at hm

lemma dense_cover [IsAlgClosed L] [IsAlgClosed K]
    (heq : (Valued.v : Valuation L ℝ≥0).IsEquiv V.valuation)
    (hk : (K : Set L) ⊆ V) (h : Covers V K D n)
    (hu : ∃ u ∈ D, u ≠ 0 ∧ Valued.v u < 1)
    (halg : Algebra.IsAlgebraic D L) (fs : S.Finite) (hs : S ⊆ V)
    (hc : S ⊆ closure (D : Set L)) : Good V K n S := by
  let B := (perfectClosure D L).toSubfield
  have hdb : D ≤ B := fun x hx => (perfectClosure D L).algebraMap_mem (⟨x,hx⟩ : D)
  have : PerfectField B := inferInstanceAs (PerfectField (perfectClosure D L))
  have hba : Algebra.IsAlgebraic B L :=
    Algebra.IsAlgebraic.ringHom_of_comp_eq (Subfield.inclusion hdb) (RingHom.id L)
      (Subfield.inclusion hdb).injective Function.surjective_id rfl
  obtain ⟨u,hu,h0,h1⟩ := hu
  obtain ⟨T,hT,ft,ht⟩ := gather (U := (B : Set L) ∩ (V : Set L)) fs
    (fun x T => ∀ (k : Subfield L) (X P : Set L), (k : Set L) ⊆ V →
      Frame V k X P → T ⊆ Algebra.adjoin k X → Ext V k X P x)
    (fun _ _ _ h h' k X P hk f hx => h' k X P hk f (h.trans hx))
    (fun x hx => prepare_root heq (closure_mono (show (D : Set L) ⊆ B from hdb) (hc hx))
      (hs hx) (hba.isAlgebraic x) ⟨u,hdb hu,h0,h1⟩)
  obtain ⟨X,P,f,hp,htX⟩ := h.perfect T ft (hT.trans Set.inter_subset_left)
    (hT.trans Set.inter_subset_right)
  obtain ⟨Y,_,f',hs'⟩ := extend_all f fs fun x hx => ht x hx K X P hk f htX
  exact ⟨Y,P,f',hp,hs'⟩
end
end LU
end

section
/- # 直接超越扩张中的有限个有理函数 -/
open LUSupport LUScale Polynomial IntermediateField
namespace LU
variable {L : Type*} [Field L] {V : ValuationSubring L} {K D : Subfield L}
  {t a d : L} {S : Set L} {n : ℕ}

def ball (V : ValuationSubring L) (D : Subfield L) (t : L) (C : Set L) (a d : L) : Prop :=
  a ∈ D ∧ d ∈ D ∧ d ≠ 0 ∧ V.valuation (t-a) < V.valuation d ∧
  ∀ c ∈ C, V.valuation d ≤ V.valuation (t-c)

lemma ball.mono {C C' : Set L} (h : ball V D t C a d) (hc : C' ⊆ C) :
    ball V D t C' a d := ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun c hh => h.2.2.2.2 c (hc hh)⟩

lemma ball_exists (ht : t ∉ D)
    (ha : ∀ x : L, x ≠ 0 → ∃ c ∈ D, V.valuation (x-c) < V.valuation x)
    {C : Set L} (hc : C ⊆ D) (fc : C.Finite) : ∃ a d, ball V D t C a d := by
  obtain ⟨c,hc',hm⟩ := Set.exists_min_image (insert 0 C) (fun y => V.valuation (t-y))
    (fc.insert _) (Set.insert_nonempty _ _)
  have hD := Set.insert_subset D.zero_mem hc hc'
  obtain ⟨b,hb,hb'⟩ := ha (t-c) (sub_ne_zero.mpr (fun e => ht (e.symm ▸ hD)))
  have he : V.valuation b = V.valuation (t-c) :=
    V.valuation.map_eq_of_sub_lt (by rwa [Valuation.map_sub_swap])
  have hb0 : b ≠ 0 := (V.valuation.ne_zero_iff).mp (ne_of_gt
    (he ▸ (show 0 < V.valuation (t-c) from zero_le.trans_lt hb') : 0 < V.valuation b))
  refine ⟨c+b,b,⟨add_mem hD hb,hb,hb0,?_,fun x hx => he.trans_le (hm x (Set.mem_insert_of_mem _ hx))⟩⟩
  rwa [← sub_sub,he]

lemma linear_factor (h : ball V D t S a d) (c : D) (hc : (c : L) ∈ S)
    (A : Subalgebra K L) (hA : (D : Set L) ∩ (V : Set L) ⊆ A)
    (hz : (t-a)/d ∈ A) :
    ∃ b ∈ D, b ≠ 0 ∧ (t-c)/b ∈ A ∧ V.valuation ((t-c)/b) = 1 := by
  have h1 := h.2.2.2.2 c hc
  have h2 := h.2.2.2.1.trans_le h1
  have he : V.valuation (a-c) = V.valuation (t-c) := by
    apply V.valuation.map_eq_of_sub_lt
    rw [sub_sub_sub_cancel_right,Valuation.map_sub_swap]
    exact h2
  have hn : 0 < V.valuation (a-c) := he.symm ▸ zero_le.trans_lt h2
  have hn' := V.valuation.ne_zero_iff.mp hn.ne'
  have hm : d/(a-c) ∈ A := by
    refine hA ⟨div_mem h.2.1 (sub_mem h.1 c.property),?_⟩
    change d/(a-c) ∈ V
    rw [← V.valuation_le_one_iff,map_div₀,div_le_one₀ hn,he]
    exact h1
  refine ⟨_,sub_mem h.1 c.property,hn',?_,?_⟩
  · have eq : (t-c)/(a-c) = 1 + (t-a)/d*(d/(a-c)) := by
      have := h.2.2.1
      field_simp
      <;> ring
    rw [eq]
    exact add_mem (one_mem _) (mul_mem hz hm)
  · rw [map_div₀,← he,div_self hn.ne']

lemma factor [IsAlgClosed D] (p : D[X]) (hp : p ≠ 0) (t : L) (V : ValuationSubring L)
    (K : Subfield L) :
    ∃ C ⊆ (D : Set L), C.Finite ∧ ∀ a d, ball V D t C a d →
      ∀ A : Subalgebra K L, (D : Set L) ∩ (V : Set L) ⊆ A → (t-a)/d ∈ A →
        ∃ b ∈ D, b ≠ 0 ∧ aeval t p / b ∈ A ∧ V.valuation (aeval t p / b) = 1 := by
  classical
  let C' := Subtype.val '' (p.roots.toFinset : Set D)
  refine ⟨C',fun _ ⟨c,_,e⟩ => e ▸ c.property,p.roots.toFinset.finite_toSet.image _,
    fun a d h A hA hz => ?_⟩
  have hm (s : Multiset D) (hs : ∀ c ∈ s, (c : L) ∈ C') :
      ∃ b ∈ D, b ≠ 0 ∧ aeval t (s.map (fun c => X-C c)).prod / b ∈ A ∧
        V.valuation (aeval t (s.map (fun c => X-C c)).prod / b) = 1 := by
    induction s using Multiset.induction_on with
    | empty => exact ⟨1,D.one_mem,one_ne_zero,by simp⟩
    | cons c s ih =>
      obtain ⟨b,hb,hb0,hba,hbv⟩ := linear_factor h c (hs c (by simp)) A hA hz
      obtain ⟨u,hu,hu0,hua,huv⟩ := ih fun c' hc => hs c' (Multiset.mem_cons_of_mem hc)
      refine ⟨b*u,mul_mem hb hu,mul_ne_zero hb0 hu0,?_⟩
      rw [Multiset.map_cons,Multiset.prod_cons,map_mul,map_sub,aeval_X,aeval_C,
        ← div_mul_div_comm]
      exact ⟨mul_mem hba hua,by rw [map_mul,huv,mul_one];exact hbv⟩
  obtain ⟨u,hu,hu0,hua,huv⟩ := hm p.roots (fun c hc => Set.mem_image_of_mem _
    (Multiset.mem_toFinset.mpr hc))
  have hl : (p.leadingCoeff : L) ≠ 0 := Subtype.coe_ne_coe.mpr (leadingCoeff_ne_zero.mpr hp)
  refine ⟨(p.leadingCoeff : L)*u,mul_mem p.leadingCoeff.property hu,mul_ne_zero hl hu0,?_⟩
  have he : aeval t p / ((p.leadingCoeff : L)*u) =
      aeval t (p.roots.map (fun c => X-C c)).prod / u := by
    conv_lhs => lhs; arg 2; rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p)
      IsAlgClosed.card_roots_eq_natDegree]
    rw [map_mul,aeval_C]
    exact mul_div_mul_left _ _ hl
  rw [he]
  exact ⟨hua,huv⟩

lemma line_one [IsAlgClosed D] (K : Subfield L) {x : L} (hx : x ∈ adjoin D {t})
    (hv : x ∈ V) :
    ∃ C ⊆ (D : Set L), C.Finite ∧ ∀ a d, ball V D t C a d →
      ∀ A : Subalgebra K L, (D : Set L) ∩ (V : Set L) ⊆ A → (t-a)/d ∈ A →
        ∃ g ∈ A, V.valuation g = 1 ∧ x*g ∈ A := by
  by_cases hx0 : x = 0
  · exact ⟨∅,Set.empty_subset _,Set.finite_empty,fun _ _ _ A _ _ => ⟨1,one_mem _,map_one _,
      by rw [hx0,zero_mul]; exact zero_mem _⟩⟩
  obtain ⟨p,q,hx'⟩ := (mem_adjoin_simple_iff (F := D) (α := t) x).mp hx
  have hp : p ≠ 0 := by rintro rfl; rw [map_zero,zero_div] at hx'; contradiction
  have hq : q ≠ 0 := by rintro rfl; rw [map_zero,div_zero] at hx'; contradiction
  obtain ⟨C,hC,fC,h1⟩ := factor p hp t V K
  obtain ⟨E,hE,fE,h2⟩ := factor q hq t V K
  refine ⟨C ∪ E,Set.union_subset hC hE,fC.union fE,fun a d h A hA hz => ?_⟩
  obtain ⟨b,hb,hb0,hm,hmv⟩ := h1 a d (h.mono Set.subset_union_left) A hA hz
  obtain ⟨u,hu,hu0,hn,hnv⟩ := h2 a d (h.mono Set.subset_union_right) A hA hz
  have he : x*(aeval t q/u) = b/u*(aeval t p/b) := by
    have h0 : aeval t q ≠ 0 := by intro h0; rw [h0,div_zero] at hx'; contradiction
    rw [hx']
    field_simp
  refine ⟨_,hn,hnv,?_⟩
  rw [he]
  refine mul_mem (hA ⟨div_mem hb hu,?_⟩) hm
  have he' := congrArg V.valuation he
  rw [map_mul,map_mul,hmv,hnv,mul_one,mul_one] at he'
  change b/u ∈ V
  rwa [← V.valuation_le_one_iff,← he',V.valuation_le_one_iff]

lemma line_cover [IsAlgClosed D] (hk : (K : Set L) ⊆ V) (h : Covers V K D n)
    (ht : t ∉ D)
    (ha : ∀ x : L, x ≠ 0 → ∃ c ∈ D, V.valuation (x-c) < V.valuation x) :
    Covers V K (adjoin D {t}).toSubfield (n+1) := by
  intro S fs hd hv
  let U := (D : Set L) ∩ (V : Set L)
  obtain ⟨C,hC,fC,hb⟩ := gather (U := (D : Set L)) fs
    (fun x C => ∀ a d, ball V D t C a d →
      ∀ A : Subalgebra K L, U ⊆ A → (t-a)/d ∈ A →
        ∃ g ∈ A, V.valuation g = 1 ∧ x*g ∈ A)
    (fun _ _ _ hi he a d b => he a d (b.mono hi))
    (fun x hx => line_one K (hd hx) (hv hx))
  obtain ⟨a,d,had⟩ := ball_exists ht ha hC fC
  let z := (t-a)/d
  have hz : V.valuation z < 1 := by
    unfold z
    rw [map_div₀,div_lt_one₀ (pos_iff_ne_zero.mpr
      ((V.valuation.ne_zero_iff).mpr had.2.2.1))]
    exact had.2.2.2.1
  obtain ⟨T,hT,fT,hg⟩ := gather (U := U) fs
    (fun x T => ∃ g ∈ Algebra.adjoin K (T ∪ {z}), V.valuation g = 1 ∧
      x*g ∈ Algebra.adjoin K (T ∪ {z}))
    (by
      rintro x A B he ⟨g,hg,hv,hx⟩
      have hm := Algebra.adjoin_mono (R := K) (Set.union_subset_union_left ({z} : Set L) he)
      exact ⟨g,hm hg,hv,hm hx⟩)
    (by
      intro x hx
      obtain ⟨g,hg,hv,hxg⟩ := hb x hx a d had (Algebra.adjoin K (U ∪ {z}))
        (fun _ hu => Algebra.subset_adjoin (.inl hu)) (Algebra.subset_adjoin (.inr rfl))
      obtain ⟨M,hM,fM,h₁⟩ := coeff_support K U hg
      obtain ⟨N,hN,fN,h₂⟩ := coeff_support K U hxg
      exact ⟨M ∪ N,Set.union_subset hM hN,fM.union fN,g,
        Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_left) h₁,hv,
        Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_right) h₂⟩)
  obtain ⟨X,P,f,hp,hX⟩ := h T fT (hT.trans Set.inter_subset_left) (hT.trans Set.inter_subset_right)
  let Y := insert z X
  have hi : X ⊆ Y := Set.subset_insert _ _
  have hm : Algebra.adjoin K X ≤ Algebra.adjoin K Y := Algebra.adjoin_mono hi
  have f' : Frame V K Y (insert z P) := by
    refine ⟨f.1.insert _,?_,Set.insert_subset_insert f.2.2.1,?_⟩
    · rintro x (rfl|hx)
      · exact hz
      · exact f.2.1 _ hx
    · rintro x (rfl|hx)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · exact span_mono hm (Set.subset_insert _ _) (f.2.2.2 _ hx)
  have hle : Algebra.adjoin K (T ∪ {z}) ≤ Algebra.adjoin K Y :=
    Algebra.adjoin_le (Set.union_subset (fun _ h => hm (hX h))
      (Set.singleton_subset_iff.mpr (Algebra.subset_adjoin (Set.mem_insert _ _))))
  obtain ⟨Z,_,fZ,hZ⟩ := extend_all f' fs (fun x hx => by
    obtain ⟨g,hg,hv,hxg⟩ := hg x hx
    exact f'.frac hk (hle hg) hv (hle hxg))
  exact ⟨Z,_,fZ,(Set.ncard_insert_le _ _).trans (Nat.succ_le_succ hp),hZ⟩
end LU
end

section
/- # 单项式参数的选取。格引理与首项分解除法改编自 tamnd/singularity-lean (a054824)，Apache 2.0。 -/
-- Singularity.Valuation.LatticeLemma
section
open Matrix
namespace Singularity
namespace LatticeLemma
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def IsGoodCone (γ : ι → ℝ) (E : Finset (ι → ℤ)) (C : Matrix ι ι ℤ) : Prop :=
  C.det ≠ 0 ∧ (∃ μ : ι → ℝ, C.map (Int.cast : ℤ → ℝ) *ᵥ μ = γ ∧ ∀ l, 0 < μ l) ∧
    ∀ a ∈ E, ∀ l, 0 ≤ (a ᵥ* C) l
omit [DecidableEq ι] in
theorem cast_vecMul (a : ι → ℤ) (C : Matrix ι ι ℤ) :
    (fun i => (a i : ℝ)) ᵥ* C.map (Int.cast : ℤ → ℝ) = fun j => ((a ᵥ* C) j : ℝ) := by
  ext j
  simp [vecMul, dotProduct]
omit [DecidableEq ι] in
theorem cast_mulVec (C : Matrix ι ι ℤ) (v : ι → ℤ) :
    C.map (Int.cast : ℤ → ℝ) *ᵥ (fun i => (v i : ℝ)) = fun j => ((C *ᵥ v) j : ℝ) := by
  ext j
  simp [mulVec, dotProduct]
theorem cast_det (C : Matrix ι ι ℤ) : ((C.det : ℤ) : ℝ) = (C.map (Int.cast : ℤ → ℝ)).det := by
  have h := (Int.castRingHom ℝ).map_det C
  simpa using h
theorem coord_ne_zero {γ : ι → ℝ} (hind : ∀ a : ι → ℤ, ∑ i, (a i : ℝ) * γ i = 0 → a = 0)
    {C : Matrix ι ι ℤ} (hC : C.det ≠ 0) {μ : ι → ℝ}
    (hμ : C.map (Int.cast : ℤ → ℝ) *ᵥ μ = γ) (l : ι) : μ l ≠ 0 := by
  intro h0
  set a : ι → ℤ := adjugate C l
  have haC : ∀ j, (a ᵥ* C) j = if l = j then C.det else 0 := by
    intro j
    have h := congrFun (congrFun (adjugate_mul C) l) j
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      mul_apply] at h
    simpa [vecMul, dotProduct, a] using h
  have hsum : ∑ i, (a i : ℝ) * γ i = (C.det : ℝ) * μ l := by
    have h1 : ∑ i, (a i : ℝ) * γ i = (fun i => (a i : ℝ)) ⬝ᵥ γ := rfl
    rw [h1, ← hμ, dotProduct_mulVec, cast_vecMul]
    simp [dotProduct, haC]
  have ha : a = 0 := hind a (by rw [hsum, h0, mul_zero])
  have := haC l
  rw [ha, zero_vecMul, if_pos rfl] at this
  exact hC this.symm
theorem exists_isGoodCone_natAbs_det_lt {γ : ι → ℝ}
    (hind : ∀ a : ι → ℤ, ∑ i, (a i : ℝ) * γ i = 0 → a = 0) {E : Finset (ι → ℤ)}
    {C : Matrix ι ι ℤ} (hC : IsGoodCone γ E C) (h1 : 1 < C.det.natAbs) :
    ∃ C' : Matrix ι ι ℤ, IsGoodCone γ E C' ∧ C'.det.natAbs < C.det.natAbs := by
  obtain ⟨hdet, ⟨μ, hμ, hμpos⟩, hE⟩ := hC
  set d := C.det with hd
  have hnd : ∃ l0 i, ¬ d ∣ adjugate C l0 i := by
    by_contra hall
    push Not at hall
    choose B hB using hall
    have hBC : Matrix.of B * C = 1 := by
      have h2 : d • (Matrix.of B * C) = d • (1 : Matrix ι ι ℤ) := by
        rw [← adjugate_mul C, ← Matrix.smul_mul]
        congr 1
        ext l i
        simp [hB l i]
      exact smul_right_injective _ hdet h2
    have h3 := congrArg det hBC
    rw [det_mul, det_one, mul_comm] at h3
    have := Int.isUnit_iff_natAbs_eq.mp (IsUnit.of_mul_eq_one _ h3)
    omega
  obtain ⟨l0, i, hl0⟩ := hnd
  have hdR : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdet
  set CR := C.map (Int.cast : ℤ → ℝ) with hCR
  set t : ι → ℝ := fun l => ((adjugate C l i : ℤ) : ℝ) / d with ht
  set t' : ι → ℝ := fun l => Int.fract (t l) with ht'
  have ht'0 : 0 < t' l0 := by
    rcases (Int.fract_nonneg (t l0)).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hl0
      refine ⟨⌊t l0⌋, ?_⟩
      have h2 : t l0 = ⌊t l0⌋ := by
        have := Int.floor_add_fract (t l0)
        rw [← h] at this
        linarith
      have h3 : ((adjugate C l0 i : ℤ) : ℝ) = d * ⌊t l0⌋ := by
        rw [← h2, ht]
        field_simp
      exact_mod_cast h3
  have hCt : CR *ᵥ t = Pi.single i 1 := by
    ext r
    have h := congrFun (congrFun (mul_adjugate C) r) i
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_apply] at h
    have h' : ∑ l, ((C r l : ℤ) : ℝ) * ((adjugate C l i : ℤ) : ℝ) =
        (d : ℝ) * (if r = i then 1 else 0) := by
      exact_mod_cast h
    simp only [mulVec, dotProduct, hCR, map_apply, ht, Pi.single_apply]
    simp_rw [mul_div_assoc']
    rw [← Finset.sum_div, h']
    field_simp
  set u : ι → ℤ := Pi.single i 1 - C *ᵥ (fun l => ⌊t l⌋) with hu
  have huR : (fun r => (u r : ℝ)) = CR *ᵥ t' := by
    have h2 : t' = t - fun l => ((⌊t l⌋ : ℤ) : ℝ) := funext fun l => rfl
    rw [h2, mulVec_sub, hCt, hCR, cast_mulVec]
    ext r
    simp [hu, Pi.single_apply]
  set S := Finset.univ.filter (fun l => 0 < t' l) with hS
  have hSne : S.Nonempty := ⟨l0, by simp [hS, ht'0]⟩
  obtain ⟨l, hlS, hlmin⟩ := S.exists_min_image (fun l => μ l / t' l) hSne
  have htl : 0 < t' l := (Finset.mem_filter.mp hlS).2
  set c := μ l / t' l with hc
  set C' := C.updateCol l u with hC'
  set N : Matrix ι ι ℝ := (1 : Matrix ι ι ℝ).updateCol l t' with hN
  have hC'R : C'.map (Int.cast : ℤ → ℝ) = CR * N := by
    rw [hN, mul_updateCol, Matrix.mul_one, hC', map_updateCol, ← huR]
    rfl
  have hdetN : N.det = t' l := by
    rw [hN, ← cramer_apply, cramer_eq_adjugate_mulVec, adjugate_one, one_mulVec]
  have hdet' : (C'.det : ℝ) = d * t' l := by
    rw [cast_det, hC'R, det_mul, hdetN, ← cast_det]
  have hdet'0 : C'.det ≠ 0 := by
    intro h0
    have : (C'.det : ℝ) = 0 := by rw [h0, Int.cast_zero]
    rw [hdet'] at this
    exact mul_ne_zero hdR htl.ne' this
  set μ' : ι → ℝ := fun k => if k = l then c else μ k - t' k * c with hμ'
  have hNμ : N *ᵥ μ' = μ := by
    ext r
    simp only [mulVec, dotProduct, hN, updateCol_apply, one_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    rw [if_pos rfl]
    have h2 : ∀ j ∈ Finset.univ.erase l, (if j = l then t' r else if r = j then (1 : ℝ) else 0) * μ' j =
        if r = j then μ' j else 0 := by
      intro j hj
      rw [if_neg (Finset.ne_of_mem_erase hj)]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq]
    by_cases hr : r = l
    · subst hr
      simp only [hμ', hc, if_true]
      field_simp
      simp
    · have hr' : r ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩
      rw [if_pos hr']
      simp [hμ', hr]
  have hμ'γ : C'.map (Int.cast : ℤ → ℝ) *ᵥ μ' = γ := by
    rw [hC'R, ← mulVec_mulVec, hNμ, hμ]
  have hcpos : 0 < c := div_pos (hμpos l) htl
  have hμ'nonneg : ∀ k, 0 ≤ μ' k := by
    intro k
    by_cases hk : k = l
    · simp [hμ', hk, hcpos.le]
    · simp only [hμ', if_neg hk]
      by_cases htk : 0 < t' k
      · have hkS : k ∈ S := by simp [hS, htk]
        have h2 : c ≤ μ k / t' k := hlmin k hkS
        rw [le_div_iff₀ htk] at h2
        linarith
      · have h0 : t' k = 0 := le_antisymm (not_lt.mp htk) (Int.fract_nonneg _)
        rw [h0, zero_mul, sub_zero]
        exact (hμpos k).le
  refine ⟨C', ⟨hdet'0, ⟨μ', hμ'γ, fun k => ?_⟩, fun a ha j => ?_⟩, ?_⟩
  · exact lt_of_le_of_ne (hμ'nonneg k) (coord_ne_zero hind hdet'0 hμ'γ k).symm
  · by_cases hj : j = l
    · subst hj
      have h2 : (a ᵥ* C') j = ∑ r, a r * u r := by
        simp [vecMul, dotProduct, hC']
      have h3 : ((∑ r, a r * u r : ℤ) : ℝ) = ∑ k, ((a ᵥ* C) k : ℝ) * t' k := by
        push_cast
        have h4 : ∑ r, (a r : ℝ) * (u r : ℝ) = (fun r => (a r : ℝ)) ⬝ᵥ (fun r => (u r : ℝ)) := rfl
        rw [h4, huR, dotProduct_mulVec, hCR, cast_vecMul]
        rfl
      have h5 : (0 : ℝ) ≤ ∑ k, ((a ᵥ* C) k : ℝ) * t' k :=
        Finset.sum_nonneg fun k _ => mul_nonneg (by exact_mod_cast hE a ha k) (Int.fract_nonneg _)
      rw [h2]
      rw [← h3] at h5
      exact_mod_cast h5
    · have h2 : (a ᵥ* C') j = (a ᵥ* C) j := by
        simp [vecMul, dotProduct, hC', hj]
      rw [h2]
      exact hE a ha j
  · have h2 : ((C'.det.natAbs : ℤ) : ℝ) = |(d : ℝ)| * t' l := by
      rw [Int.natCast_natAbs, Int.cast_abs, hdet', abs_mul, abs_of_pos htl]
    have h3 : ((d.natAbs : ℤ) : ℝ) = |(d : ℝ)| := by
      rw [Int.natCast_natAbs, Int.cast_abs]
    have h4 : |(d : ℝ)| * t' l < |(d : ℝ)| :=
      mul_lt_of_lt_one_right (abs_pos.mpr hdR) (Int.fract_lt_one _)
    have h5 : ((C'.det.natAbs : ℤ) : ℝ) < ((d.natAbs : ℤ) : ℝ) := by
      rw [h2, h3]
      exact h4
    exact_mod_cast h5
theorem exists_isGoodCone_natAbs_det_eq_one {γ : ι → ℝ}
    (hind : ∀ a : ι → ℤ, ∑ i, (a i : ℝ) * γ i = 0 → a = 0) {E : Finset (ι → ℤ)} :
    ∀ (m : ℕ) (C : Matrix ι ι ℤ), C.det.natAbs = m → IsGoodCone γ E C →
      ∃ C' : Matrix ι ι ℤ, IsGoodCone γ E C' ∧ C'.det.natAbs = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro C hm hC
    by_cases h1 : 1 < m
    · obtain ⟨C', hC', hlt⟩ := exists_isGoodCone_natAbs_det_lt hind hC (hm ▸ h1)
      exact ih _ (hm ▸ hlt) C' rfl hC'
    · have h0 : C.det.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hC.1
      exact ⟨C, hC, by omega⟩
theorem exists_basis_of_isGoodCone {γ : ι → ℝ} {E : Finset (ι → ℤ)} {C : Matrix ι ι ℤ}
    (hC : IsGoodCone γ E C) (h1 : C.det.natAbs = 1) :
    ∃ B : Matrix ι ι ℤ, B * C = 1 ∧ C * B = 1 ∧ (∀ l, 0 < ∑ i, (B l i : ℝ) * γ i) ∧
      ∀ a ∈ E, ∀ l, 0 ≤ (a ᵥ* C) l := by
  obtain ⟨-, ⟨μ, hμ, hpos⟩, hE⟩ := hC
  have hdd : C.det * C.det = 1 := by
    rcases Int.natAbs_eq_iff.mp h1 with h | h <;> rw [h] <;> norm_num
  have hBC : (C.det • adjugate C) * C = 1 := by
    rw [Matrix.smul_mul, adjugate_mul, smul_smul, hdd, one_smul]
  refine ⟨C.det • adjugate C, hBC, ?_, fun l => ?_, hE⟩
  · rw [Matrix.mul_smul, mul_adjugate, smul_smul, hdd, one_smul]
  · set B := C.det • adjugate C
    have hBCR : B.map (Int.cast : ℤ → ℝ) * C.map (Int.cast : ℤ → ℝ) = 1 := by
      have h2 := Matrix.map_mul (L := B) (M := C) (f := Int.castRingHom ℝ)
      rw [hBC, Matrix.map_one _ (map_zero _) (map_one _)] at h2
      simpa using h2.symm
    have h3 : B.map (Int.cast : ℤ → ℝ) *ᵥ γ = μ := by
      rw [← hμ, mulVec_mulVec, hBCR, one_mulVec]
    have h4 := congrFun h3 l
    simp only [mulVec, dotProduct, map_apply] at h4
    rw [h4]
    exact hpos l
theorem exists_isGoodCone {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    (hind : ∀ a : ι → ℤ, ∑ i, (a i : ℝ) * γ i = 0 → a = 0) (E : Finset (ι → ℤ))
    (hE : ∀ a ∈ E, 0 ≤ ∑ i, (a i : ℝ) * γ i) : ∃ C, IsGoodCone γ E C := by
  set Q : ℕ := Fintype.card ι + 1 with hQ
  set w : (ι → ℤ) → ℝ := fun a => ∑ i, (a i : ℝ) * γ i with hw
  set nrm : (ι → ℤ) → ℝ := fun a => ∑ i, |(a i : ℝ)| with hnrm
  obtain ⟨M, hM⟩ := exists_nat_gt (∑ a ∈ E, ((Q : ℝ) + 1) * nrm a / w a)
  set R : ι → ℤ := fun r => ⌊(M : ℝ) * γ r⌋ with hR
  set C : Matrix ι ι ℤ := Matrix.of fun r l => R r + if r = l then (Q : ℤ) else 0 with hC
  have hR0 : ∀ r, 0 ≤ R r := fun r =>
    Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (hγ r).le)
  have hCv : ∀ (v : ι → ℤ) r, (C *ᵥ v) r = R r * ∑ l, v l + Q * v r := by
    intro v r
    simp [hC, mulVec, dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum, ite_mul]
  have haC : ∀ (a : ι → ℤ) l, (a ᵥ* C) l = ∑ r, a r * R r + a l * Q := by
    intro a l
    simp [hC, vecMul, dotProduct, mul_add, Finset.sum_add_distrib, mul_ite]
  have hdet : C.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hv' : ∀ r, R r * ∑ l, v l + Q * v r = 0 := fun r => by
      rw [← hCv]; exact congrFun hv r
    have hsum : (∑ r, R r + Q) * ∑ l, v l = 0 := by
      have := Finset.sum_congr rfl (fun r (_ : r ∈ Finset.univ) => hv' r)
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const_zero] at this
      linarith
    have hpos : 0 < ∑ r, R r + Q := by
      have := Finset.sum_nonneg (fun r (_ : r ∈ Finset.univ) => hR0 r)
      omega
    have hs : ∑ l, v l = 0 := (mul_eq_zero.mp hsum).resolve_left hpos.ne'
    apply hv0
    ext r
    have := hv' r
    rw [hs, mul_zero, zero_add] at this
    have hQ0 : (Q : ℤ) ≠ 0 := by omega
    exact (mul_eq_zero.mp this).resolve_left hQ0
  set S : ℝ := ∑ i, γ i with hS
  set ρ : ℝ := ∑ r, (R r : ℝ) with hρ
  have hρ0 : 0 ≤ ρ := Finset.sum_nonneg fun r _ => by exact_mod_cast hR0 r
  have hQpos : (0 : ℝ) < Q := by positivity
  have hQρ : 0 < (Q : ℝ) + ρ := by linarith
  set s : ℝ := S / (Q + ρ) with hs
  set μ : ι → ℝ := fun l => (γ l - s * R l) / Q with hμ
  have hsum : ∑ l, μ l = s := by
    simp only [hμ]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hS, ← hρ, hs]
    field_simp
    ring
  have hCμ : C.map (Int.cast : ℤ → ℝ) *ᵥ μ = γ := by
    ext r
    have h2 : (C.map (Int.cast : ℤ → ℝ) *ᵥ μ) r = (R r : ℝ) * ∑ l, μ l + Q * μ r := by
      simp only [mulVec, dotProduct, map_apply, hC, of_apply]
      push_cast
      simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [h2, hsum, hμ]
    field_simp
    ring
  have hη : ∀ r, (R r : ℝ) = M * γ r - Int.fract ((M : ℝ) * γ r) := fun r => by
    show ((⌊(M : ℝ) * γ r⌋ : ℤ) : ℝ) = _
    rw [Int.fract]
    ring
  have hηsum : ∑ r, Int.fract ((M : ℝ) * γ r) < Q := by
    have : ∑ r, Int.fract ((M : ℝ) * γ r) ≤ ∑ _r : ι, (1 : ℝ) :=
      Finset.sum_le_sum fun r _ => (Int.fract_lt_one _).le
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
    rw [hQ]
    push_cast
    linarith
  have hμpos : ∀ l, 0 < μ l := by
    intro l
    simp only [hμ]
    apply div_pos _ hQpos
    rw [sub_pos, hs, div_mul_eq_mul_div, div_lt_iff₀ hQρ]
    have hρ' : ρ = M * S - ∑ r, Int.fract ((M : ℝ) * γ r) := by
      rw [hρ, Finset.sum_congr rfl fun r _ => hη r, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hρ', hη l]
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => (hγ i).le
    have h2 : 0 ≤ S * Int.fract ((M : ℝ) * γ l) := mul_nonneg hS0 (Int.fract_nonneg _)
    have h3 : 0 < γ l * (Q - ∑ r, Int.fract ((M : ℝ) * γ r)) := mul_pos (hγ l) (by linarith)
    nlinarith
  have hEC : ∀ a ∈ E, ∀ l, 0 ≤ (a ᵥ* C) l := by
    intro a ha l
    by_cases ha0 : a = 0
    · rw [ha0, zero_vecMul]
      rfl
    have hwa : 0 < w a := lt_of_le_of_ne (hE a ha) (fun h => ha0 (hind a h.symm))
    have hnrm0 : 0 ≤ nrm a := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hMa : ((Q : ℝ) + 1) * nrm a < M * w a := by
      have h2 : ((Q : ℝ) + 1) * nrm a / w a ≤ ∑ a ∈ E, ((Q : ℝ) + 1) * nrm a / w a :=
        Finset.single_le_sum (f := fun a => ((Q : ℝ) + 1) * nrm a / w a)
          (fun b hb => div_nonneg (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun i _ => abs_nonneg _)) (hE b hb)) ha
      have h3 := lt_of_le_of_lt h2 hM
      rwa [div_lt_iff₀ hwa] at h3
    have h2 : (((a ᵥ* C) l : ℤ) : ℝ) = ∑ r, (a r : ℝ) * R r + a l * Q := by
      rw [haC]
      push_cast
      rfl
    have h3 : ∑ r, (a r : ℝ) * R r ≥ M * w a - nrm a := by
      have h4 : ∀ r, (a r : ℝ) * R r ≥ M * ((a r : ℝ) * γ r) - |(a r : ℝ)| := by
        intro r
        rw [hη r]
        have h5 : (a r : ℝ) * Int.fract ((M : ℝ) * γ r) ≤ |(a r : ℝ)| := by
          calc (a r : ℝ) * Int.fract ((M : ℝ) * γ r) ≤ |(a r : ℝ)| * Int.fract ((M : ℝ) * γ r) :=
                mul_le_mul_of_nonneg_right (le_abs_self _) (Int.fract_nonneg _)
            _ ≤ |(a r : ℝ)| * 1 :=
                mul_le_mul_of_nonneg_left (Int.fract_lt_one _).le (abs_nonneg _)
            _ = |(a r : ℝ)| := mul_one _
        nlinarith
      have h6 := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => h4 r
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h6
      exact h6
    have h4 : (a l : ℝ) * Q ≥ -(nrm a * Q) := by
      have h5 : |(a l : ℝ)| ≤ nrm a :=
        Finset.single_le_sum (f := fun i => |(a i : ℝ)|) (fun i _ => abs_nonneg _)
          (Finset.mem_univ l)
      have h6 : -|(a l : ℝ)| ≤ (a l : ℝ) := neg_abs_le _
      nlinarith
    have h7 : (0 : ℝ) ≤ (((a ᵥ* C) l : ℤ) : ℝ) := by
      rw [h2]
      nlinarith
    exact_mod_cast h7
  exact ⟨C, hdet, ⟨μ, hCμ, hμpos⟩, hEC⟩
end LatticeLemma
open LatticeLemma
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem latticeLemma_real_of_pos (γ : ι → ℝ) (hγ : ∀ i, 0 < γ i)
    (hind : ∀ a : ι → ℤ, ∑ i, (a i : ℝ) * γ i = 0 → a = 0) (E : Finset (ι → ℤ))
    (hE : ∀ a ∈ E, 0 ≤ ∑ i, (a i : ℝ) * γ i) :
    ∃ B C : Matrix ι ι ℤ, B * C = 1 ∧ C * B = 1 ∧ (∀ l, 0 < ∑ i, (B l i : ℝ) * γ i) ∧
      ∀ a ∈ E, ∀ l, 0 ≤ (a ᵥ* C) l := by
  obtain ⟨C₀, hC₀⟩ := exists_isGoodCone hγ hind E hE
  obtain ⟨C, hC, h1⟩ := exists_isGoodCone_natAbs_det_eq_one hind _ C₀ rfl hC₀
  obtain ⟨B, hB⟩ := exists_basis_of_isGoodCone hC h1
  exact ⟨B, C, hB⟩
theorem latticeLemma_real (γ : ι → ℝ)
    (hind : ∀ a : ι → ℤ, ∑ i, (a i : ℝ) * γ i = 0 → a = 0) (E : Finset (ι → ℤ))
    (hE : ∀ a ∈ E, 0 ≤ ∑ i, (a i : ℝ) * γ i) :
    ∃ B C : Matrix ι ι ℤ, B * C = 1 ∧ C * B = 1 ∧ (∀ l, 0 < ∑ i, (B l i : ℝ) * γ i) ∧
      ∀ a ∈ E, ∀ l, 0 ≤ (a ᵥ* C) l := by
  classical
  set σ : ι → ℤ := fun i => if 0 < γ i then 1 else -1 with hσ
  have hσσ : ∀ i, σ i * σ i = 1 := fun i => by simp only [hσ]; split_ifs <;> norm_num
  set D : Matrix ι ι ℤ := diagonal σ with hD
  have hDD : D * D = 1 := by
    rw [hD, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    exact hσσ i
  have hγ0 : ∀ i, γ i ≠ 0 := by
    intro i h0
    have := hind (Pi.single i 1) (by simp [Pi.single_apply, h0])
    have h2 := congrFun this i
    simp at h2
  set γ' : ι → ℝ := fun i => σ i * γ i with hγ'
  have hγ'pos : ∀ i, 0 < γ' i := by
    intro i
    simp only [hγ', hσ]
    split_ifs with h
    · simpa using h
    · have : γ i < 0 := lt_of_le_of_ne (not_lt.mp h) (hγ0 i)
      push_cast
      linarith
  have hw : ∀ a : ι → ℤ, ∑ i, ((a ᵥ* D) i : ℝ) * γ' i = ∑ i, (a i : ℝ) * γ i := by
    intro a
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (a ᵥ* D) i = a i * σ i := by simp [hD, vecMul_diagonal]
    have h3 : ((σ i : ℤ) : ℝ) * (σ i : ℝ) = 1 := by exact_mod_cast hσσ i
    rw [h2, hγ']
    push_cast
    calc (a i : ℝ) * σ i * (σ i * γ i) = (a i : ℝ) * (σ i * σ i) * γ i := by ring
      _ = (a i : ℝ) * γ i := by rw [h3, mul_one]
  have hind' : ∀ a : ι → ℤ, ∑ i, (a i : ℝ) * γ' i = 0 → a = 0 := by
    intro a ha
    have h2 : a ᵥ* D ᵥ* D = a := by rw [vecMul_vecMul, hDD, vecMul_one]
    have h3 := hind (a ᵥ* D) (by rw [← hw, h2]; exact ha)
    rw [← h2, h3, zero_vecMul]
  obtain ⟨B, C, hBC, hCB, hpos, hE'⟩ := latticeLemma_real_of_pos γ' hγ'pos hind'
    (E.image fun a => a ᵥ* D) (by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      rw [hw]
      exact hE a ha)
  refine ⟨B * D, D * C, ?_, ?_, fun l => ?_, fun a ha l => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, hDD, Matrix.one_mul, hBC]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc C, hCB, Matrix.one_mul, hDD]
  · have h2 : ∀ i, (B * D) l i = B l i * σ i := fun i => by simp [hD, mul_diagonal]
    have h3 : ∑ i, ((B * D) l i : ℝ) * γ i = ∑ i, (B l i : ℝ) * γ' i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h2, hγ']
      push_cast
      ring
    rw [h3]
    exact hpos l
  · rw [← vecMul_vecMul]
    exact hE' _ (Finset.mem_image_of_mem _ ha) l
end Singularity
end

-- Singularity.Valuation.LocalUniformizationMonomial
section
open MvPolynomial IsLocalRing Matrix
open scoped NNReal
namespace Singularity
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
variable {x : ι → K}
theorem laurentMonomial_single [DecidableEq ι] (x : ι → K) (i : ι) :
    laurentMonomial x (Pi.single i 1) = x i := by
  rw [laurentMonomial, Finset.prod_eq_single i (fun j _ hj => by simp [hj])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp
omit [Fintype ι] in
private theorem units_zpow_sum (y : Kˣ) (s : Finset ι) (f : ι → ℤ) :
    y ^ (∑ i ∈ s, f i) = ∏ i ∈ s, y ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, _root_.zpow_add, ih]
theorem laurentMonomial_vecMul (hx : ∀ i, x i ≠ 0) (n : ι → ℤ) (B : Matrix ι ι ℤ) :
    laurentMonomial x (n ᵥ* B) = laurentMonomial (fun l => laurentMonomial x (B l)) n := by
  have hu : ∀ l, laurentMonomial x (B l) ≠ 0 := fun l => laurentMonomial_ne_zero hx _
  rw [laurentMonomial_eq_units hx, laurentMonomial_eq_units hu]
  congr 1
  have h2 : ∀ l, Units.mk0 (laurentMonomial x (B l)) (hu l) = ∏ i, Units.mk0 (x i) (hx i) ^ B l i :=
    fun l => Units.ext (by rw [Units.val_mk0, laurentMonomial_eq_units hx])
  simp only [h2, vecMul, dotProduct, units_zpow_sum, ← Finset.prod_zpow, ← _root_.zpow_mul]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun l _ => Finset.prod_congr rfl fun i _ => ?_
  rw [mul_comm]

variable {k : Type*} [Field k] [Algebra k K]
namespace MonomialValuation
variable {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
theorem exists_exponents {x : ι → K} (hx : ∀ i, x i ≠ 0)
    (hi : ∀ a, V.valuation (laurentMonomial x a) = 1 → a = 0)
    {z : K} (hzK : z ∈ IntermediateField.adjoin k (Set.range x)) (hz : z ∈ V) :
    ∃ E : Finset (ι → ℤ), (∀ a ∈ E, V.valuation (laurentMonomial x a) ≤ 1) ∧
      ∀ S : Subalgebra k K, (∀ a ∈ E, laurentMonomial x a ∈ S) →
        ∃ f g : K, f ∈ S ∧ g ∈ S ∧ V.valuation g = 1 ∧ z * g = f := by
  classical
  set v := V.valuation
  by_cases hz0 : z = 0
  · refine ⟨∅, by simp, fun S _ => ⟨0, 1, Subalgebra.zero_mem _, Subalgebra.one_mem _, map_one v,
      by rw [hz0, zero_mul]⟩⟩
  obtain ⟨f₀, hf₀, g₀, hg₀, hfg⟩ := IntermediateField.mem_adjoin_iff_div.mp hzK
  rw [Algebra.adjoin_range_eq_range_aeval] at hf₀ hg₀
  obtain ⟨P, rfl⟩ := hf₀
  obtain ⟨Q, rfl⟩ := hg₀
  replace hfg : z = aeval x P / aeval x Q := hfg
  have hP : P ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hfg
    exact hz0 hfg
  have hQ : Q ≠ 0 := by
    rintro rfl
    rw [map_zero, div_zero] at hfg
    exact hz0 hfg
  obtain ⟨c, α, D, F, hc, hPe, hD, hDS, hF⟩ := exists_leadingTerm hx hi hP
  obtain ⟨d, β, D', G, hd, hQe, hD', hDS', hG⟩ := exists_leadingTerm hx hi hQ
  have hF1 : v (1 + F) = 1 := Valuation.map_one_add_of_lt v hF
  have hG1 : v (1 + G) = 1 := Valuation.map_one_add_of_lt v hG
  have hG0 : 1 + G ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hG1
    exact zero_ne_one hG1
  have hxβ : laurentMonomial x β ≠ 0 := laurentMonomial_ne_zero hx β
  have hd' : algebraMap k K d ≠ 0 := (map_ne_zero _).mpr hd
  have hzeq : z * (1 + G) = algebraMap k K (c / d) * laurentMonomial x (α - β) * (1 + F) := by
    rw [hfg, hPe, hQe, laurentMonomial_sub hx, map_div₀]
    field_simp
  refine ⟨insert (α - β) (D ∪ D'), ?_, fun S hS => ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · have h2 := congrArg v hzeq
      rw [map_mul, map_mul, map_mul, hF1, hG1, mul_one, mul_one,
        valuation_algebraMap_eq_one (div_ne_zero hc hd), one_mul] at h2
      rw [← h2]
      exact V.valuation_le_one ⟨z, hz⟩
    · rcases Finset.mem_union.mp ha with ha | ha
      · exact (hD a ha).le
      · exact (hD' a ha).le
  · have hFS : F ∈ S := hDS S fun a ha => hS a (Finset.mem_insert_of_mem (Finset.mem_union_left _ ha))
    have hGS : G ∈ S :=
      hDS' S fun a ha => hS a (Finset.mem_insert_of_mem (Finset.mem_union_right _ ha))
    refine ⟨_, 1 + G, ?_, Subalgebra.add_mem _ (Subalgebra.one_mem _) hGS, hG1, hzeq⟩
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (hS _ (Finset.mem_insert_self _ _))) (Subalgebra.add_mem _ (Subalgebra.one_mem _) hFS)

end MonomialValuation
open MonomialValuation
theorem good_lattice [DecidableEq ι] (v : Valuation K ℝ≥0) (hx : ∀ i, x i ≠ 0)
    (hi : ∀ a, v (laurentMonomial x a) = 1 → a = 0)
    (E : Finset (ι → ℤ)) (hE : ∀ a ∈ E, v (laurentMonomial x a) ≤ 1) :
    ∃ B C : Matrix ι ι ℤ, B * C = 1 ∧ C * B = 1 ∧
      (∀ l, v (laurentMonomial x (B l)) < 1) ∧ ∀ a ∈ E, ∀ l, 0 ≤ (a ᵥ* C) l := by
  classical
  have hpos : ∀ a, (0 : ℝ) < (v (laurentMonomial x a)) := by
    intro a
    have h0 : 0 < v (laurentMonomial x a) :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (laurentMonomial_ne_zero hx a))
    exact_mod_cast h0
  set γ : ι → ℝ := fun i => -Real.log ((v (x i))) with hγ
  have hx1 : ∀ i, x i = laurentMonomial x (Pi.single i 1) := fun i =>
    (laurentMonomial_single x i).symm
  have hlog : ∀ a, Real.log ((v (laurentMonomial x a))) = -∑ i, (a i : ℝ) * γ i := by
    intro a
    have hxi : ∀ i, (0 : ℝ) < (v (x i)) := fun i => by rw [hx1 i]; exact hpos _
    rw [laurentMonomial, map_prod, NNReal.coe_prod, Real.log_prod]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zpow₀, NNReal.coe_zpow, Real.log_zpow, hγ]
      ring
    · intro i _
      rw [map_zpow₀, NNReal.coe_zpow]
      exact (zpow_pos (hxi i) _).ne'
  have hle : ∀ a, v (laurentMonomial x a) ≤ 1 ↔ 0 ≤ ∑ i, (a i : ℝ) * γ i := by
    intro a
    rw [← NNReal.coe_le_one, ← Real.log_nonpos_iff (hpos a).le, hlog]
    constructor <;> intro h <;> linarith
  have hlt : ∀ a, v (laurentMonomial x a) < 1 ↔ 0 < ∑ i, (a i : ℝ) * γ i := by
    intro a
    rw [← NNReal.coe_lt_one, ← Real.log_neg_iff (hpos a), hlog]
    constructor <;> intro h <;> linarith
  have hind : ∀ a : ι → ℤ, ∑ i, (a i : ℝ) * γ i = 0 → a = 0 := by
    intro a ha
    refine hi a (le_antisymm ((hle a).mpr ha.ge) ?_)
    by_contra h
    push Not at h
    rw [hlt a] at h
    rw [ha] at h
    exact lt_irrefl _ h
  obtain ⟨B, C, hBC, hCB, hBpos, hEC⟩ :=
    latticeLemma_real γ hind E fun a ha => (hle a).mp (hE a ha)
  exact ⟨B, C, hBC, hCB, fun l => (hlt _).mpr (hBpos l), hEC⟩

end Singularity
end
open scoped NNReal
open Singularity Singularity.MonomialValuation Matrix
namespace LU
variable {L : Type*} [Field L] {K : Subfield L} {V : ValuationSubring L} {n : ℕ}
set_option maxHeartbeats 800000 in
lemma mono_cover (v : Valuation L ℝ≥0) (he : v.IsEquiv V.valuation)
    (hk : (K : Set L) ⊆ V) (x : Fin n → L) (hx : ∀ i, x i ≠ 0)
    (hi : ∀ a, v (laurentMonomial x a) = 1 → a = 0) :
    Covers V K (IntermediateField.adjoin K (Set.range x)).toSubfield n := by
  classical
  let : Algebra K V := ((algebraMap K L).codRestrict V (fun c => hk c.property)).toAlgebra
  have : IsScalarTower K V L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hi' : ∀ a, V.valuation (laurentMonomial x a) = 1 → a = 0 :=
    fun a h => hi a ((Valuation.isEquiv_iff_val_eq_one.mp he).mpr h)
  intro s fs hd hs
  have : Fintype s := fs.fintype
  choose E hE hES using fun z : s => exists_exponents (k := K) hx hi' (hd z.2) (hs z.2)
  obtain ⟨B,C,_,hCB,hpos,hEC⟩ := good_lattice v hx hi (Finset.univ.biUnion E) (by
    intro a ha
    obtain ⟨z, -, hz⟩ := Finset.mem_biUnion.mp ha
    rw [←map_one v, he.le_iff_le,map_one]
    exact hE z a hz)
  let u := fun l => laurentMonomial x (B l)
  let X := Set.range u
  have h : Frame V K X X := by
    refine ⟨Set.finite_range _,?_,Set.Subset.rfl,fun _ h => Submodule.subset_span h⟩
    rintro _ ⟨l,rfl⟩
    exact (Valuation.isEquiv_iff_val_lt_one.mp he).mp (hpos l)
  have hh (z : L) (hz : z ∈ s) : Ext V K X X z := by
    have hmem (a : Fin n → ℤ) (ha : a ∈ E ⟨z,hz⟩) :
        laurentMonomial x a ∈ Algebra.adjoin K X := by
      have hnn := hEC a (Finset.mem_biUnion.mpr ⟨⟨z,hz⟩, Finset.mem_univ _, ha⟩)
      have h2 : a = (a ᵥ* C) ᵥ* B := by rw [vecMul_vecMul, hCB, vecMul_one]
      rw [h2, laurentMonomial_vecMul hx, laurentMonomial]
      refine prod_mem fun l _ => ?_
      rw [← Int.toNat_of_nonneg (hnn l), zpow_natCast]
      exact pow_mem (Algebra.subset_adjoin (Set.mem_range_self l)) _
    obtain ⟨a,b,ha,hb,hv,heq⟩ := hES ⟨z,hz⟩ _ hmem
    exact h.frac hk hb hv (heq.symm ▸ ha)
  obtain ⟨Y,_,hy,hs'⟩ := extend_all h fs hh
  refine ⟨Y,X,hy,?_,hs'⟩
  simpa [X] using Set.ncard_image_le (f := u) (Set.finite_univ : (Set.univ : Set (Fin n)).Finite)
end LU
end

section
/- # 把秩一问题分解为值独立情形和直接扩张情形 -/
namespace LU
open IntermediateField
open scoped NNReal
variable {L : Type*} [Field L] {K B : Subfield L} {x : L} {n : ℕ}

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 900000 in
open scoped algebraAdjoinAdjoin in
lemma adjoin_deg [IsAlgClosed K] (hx : x ∉ K) :
    1 + Algebra.trdeg (adjoin K {x}) L = Algebra.trdeg K L := by
  have hi : AlgebraicIndependent K (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr (fun h => hx (LUCurve.mem_of_alg h))
  have h1 : Algebra.trdeg K (Algebra.adjoin K ({x} : Set L)) = 1 := by
    have h := hi.aevalEquiv.trdeg_eq
    rw [MvPolynomial.trdeg_of_isDomain,Set.range_const] at h
    simpa using h.symm
  have h2 := trdeg_add_eq (Algebra.adjoin K ({x} : Set L)) (adjoin K {x}) (A := L)
  rw [trdeg_eq_zero (R := Algebra.adjoin K ({x} : Set L)) (A := adjoin K {x}),zero_add] at h2
  have : FaithfulSMul K (Algebra.adjoin K ({x} : Set L)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap K _).injective
  rw [h2,← h1,trdeg_add_eq]

lemma one_alg [IsAlgClosed K] (ht : Algebra.trdeg K L = 1) (hx : x ∉ K) :
    Algebra.IsAlgebraic (adjoin K {x}) L := by
  have he := (adjoin_deg hx).trans ht
  by_contra hn
  have h : 1 ≤ Algebra.trdeg (adjoin K {x}) L := Cardinal.one_le_iff_ne_zero.mpr
    (mt trdeg_eq_zero_iff.mp hn)
  have h' : (1 : Cardinal) + 1 ≤ 1 := (add_le_add_right h _).trans_eq he
  norm_num at h'

lemma algcl_deg (D : Type*) [Field D] [Algebra D L] :
    Algebra.trdeg (algebraicClosure D L) L = Algebra.trdeg D L := by
  have h := trdeg_add_eq D (algebraicClosure D L) (A := L)
  rwa [trdeg_eq_zero (R := D) (A := algebraicClosure D L),zero_add] at h

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
lemma grow [IsAlgClosed L] [IsAlgClosed K] (ht : Algebra.trdeg K L = ↑(n+1))
    (hx : x ∉ K) :
    ∃ B : Subfield L, K ≤ B ∧ x ∈ B ∧ IsAlgClosed B ∧ Algebra.trdeg B L = n := by
  let D := adjoin K {x}
  let C := algebraicClosure D L
  have h (y : L) (hy : y ∈ D) : y ∈ C := C.algebraMap_mem (⟨y,hy⟩ : D)
  refine ⟨C.toSubfield,fun y hy => h _ (D.algebraMap_mem (⟨y,hy⟩ : K)),
    h _ (mem_adjoin_simple_self K x),IsAlgClosure.isAlgClosed D (K := C),?_⟩
  change Algebra.trdeg C L = _
  rw [algcl_deg D]
  have he : 1 + Algebra.trdeg D L = ↑(n+1) := (adjoin_deg hx).trans ht
  obtain ⟨m,hm⟩ := Cardinal.lt_aleph0.mp (show Algebra.trdeg D L < Cardinal.aleph0 from
    le_add_self.trans_lt (he.trans_lt Cardinal.natCast_lt_aleph0))
  rw [hm] at he ⊢
  have e : 1+m = n+1 := by exact_mod_cast he
  rw [show m=n by omega]

def Full (v : Valuation L ℝ≥0) (K : Subfield L) : Prop :=
  ∀ x : L, ∃ c ∈ K, v x = v c

def Indep (v : Valuation L ℝ≥0) (K : Subfield L) (n : ℕ) : Prop :=
  ∃ z : Fin n → L, (∀ i, z i ≠ 0) ∧
    ∀ (a : Fin n → ℤ) (c : L), c ∈ K → v (∏ i, z i ^ a i) = v c → a = 0

variable {v : Valuation L ℝ≥0}

lemma zpow_value [IsAlgClosed K] (hx : ∀ c ∈ K, v x ≠ v c)
    (i : ℤ) (c : L) (hc : c ∈ K) (he : v (x^i) = v c) : i = 0 := by
  have hn (k : ℕ) (hk : 0 < k) (b : L) (hb : b ∈ K) (e : v (x^k) = v b) : False := by
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (⟨b,hb⟩ : K) hk
    apply hx r r.property
    apply (pow_left_inj₀ zero_le zero_le hk.ne').mp
    rw [← map_pow,← map_pow,show (r : L)^k = b from congrArg Subtype.val hr,e]
  cases i with
  | ofNat k =>
    by_cases h : k = 0
    · simp [h]
    rw [Int.ofNat_eq_natCast,zpow_natCast] at he
    exact (hn k (Nat.pos_of_ne_zero h) c hc he).elim
  | negSucc k =>
    rw [zpow_negSucc,map_inv₀] at he
    exact (hn (k+1) (Nat.succ_pos _) c⁻¹ (inv_mem hc) (by rw [map_inv₀,← he,inv_inv])).elim

lemma prepend [IsAlgClosed K] (hx : ∀ c ∈ K, v x ≠ v c) (hKB : K ≤ B)
    (hB : x ∈ B) (hi : Indep v B n) : Indep v K (n+1) := by
  obtain ⟨z,hz,h⟩ := hi
  have h0 : x ≠ 0 := fun e => hx 0 K.zero_mem (congrArg v e)
  refine ⟨Fin.cons x z,Fin.cases (by simpa using h0) (fun j => by simpa using hz j),?_⟩
  intro a c hc he
  rw [Fin.prod_univ_succ, Fin.cons_zero] at he
  simp only [Fin.cons_succ] at he
  have ha : (fun i : Fin n => a i.succ) = 0 := by
    refine h _ (c/x^(a 0)) (div_mem (hKB hc) (zpow_mem hB _)) ?_
    rw [map_div₀,← he,map_mul,mul_div_cancel_left₀ _ ((v.ne_zero_iff).mpr (zpow_ne_zero _ h0))]
  have ha' : ∀ i : Fin n, a i.succ = 0 := fun i => congrFun ha i
  simp only [ha',zpow_zero,Finset.prod_const_one,mul_one] at he
  exact funext (Fin.cases (zpow_value hx _ c hc he) ha')

lemma not_indep (hf : Full v K) : ¬ Indep v K (n+1) := by
  rintro ⟨z,_,h⟩
  let a : Fin (n+1) → ℤ := fun _ => 1
  obtain ⟨c,hc,e⟩ := hf (∏ i, z i ^ a i)
  exact one_ne_zero (α := ℤ) (congrFun (h a c hc e) 0)

lemma dich [IsAlgClosed L] (v : Valuation L ℝ≥0) [IsAlgClosed K]
    (ht : Algebra.trdeg K L = n) :
    Indep v K n ∨ ∃ B : Subfield L, K ≤ B ∧ IsAlgClosed B ∧ Algebra.trdeg B L = 1 ∧ Full v B := by
  induction n generalizing K with
  | zero =>
    exact Or.inl ⟨Fin.elim0,fun i => i.elim0,fun _ _ _ _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    by_cases hf : Full v K
    · cases n with
      | zero => exact Or.inr ⟨K,le_rfl,inferInstance,by simpa using ht,hf⟩
      | succ n =>
        have hn : ¬ Algebra.IsAlgebraic K L := by
          intro ha
          rw [trdeg_eq_zero] at ht
          exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _) : (↑(n+1+1) : Cardinal) ≠ 0) ht.symm
        obtain ⟨x,hx⟩ := not_forall.mp (show ¬ ∀ x : L, x ∈ K from fun h =>
          hn ⟨fun x => isAlgebraic_algebraMap (x := (⟨x,h x⟩ : K))⟩)
        obtain ⟨B,hKB,_,hB,htB⟩ := grow ht hx
        rcases ih htB with hi|⟨C,hC,h1,h2,h3⟩
        · exact (not_indep (K := B) (fun y => by
            obtain ⟨c,hc,he⟩ := hf y
            exact ⟨c,hKB hc,he⟩) hi).elim
        · exact Or.inr ⟨C,hKB.trans hC,h1,h2,h3⟩
    · unfold Full at hf
      push Not at hf
      obtain ⟨x,hx⟩ := hf
      obtain ⟨B,hKB,hxB,hB,htB⟩ := grow ht (show x ∉ K from fun h => hx x h rfl)
      rcases ih htB with hi|⟨C,hC,h1,h2,h3⟩
      · exact Or.inl (prepend hx hKB hxB hi)
      · exact Or.inr ⟨C,hKB.trans hC,h1,h2,h3⟩
end LU
end

section
/- # 合成赋值的参数拼接与分母消去 -/
open LUSupport LUScale LUResidue
namespace LU
variable {L : Type*} [Field L] {K B : Subfield L} {V W : ValuationSubring L}
  {X P S : Set L} {m n : ℕ}

lemma refine_small (hw : V ≤ W) {x : L} (hx : W.valuation x < 1) : V.valuation x < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff,ValuationSubring.mem_nonunits_iff_or] at hx ⊢
  exact hx.imp_right (fun h hv => h (hw hv))

lemma enlarge_frame (h : Frame W B X P) (hb : (B : Set L) ⊆ W)
    (hr : ∀ x ∈ W, ∃ c ∈ B, W.valuation (x-c) < 1)
    (hw : V ≤ W) (fs : S.Finite) (hs : S ⊆ V) (hm : S ⊆ Algebra.adjoin B X) :
    ∃ Y C : Set L, Frame W B Y P ∧ C.Finite ∧ C ⊆ (B : Set L) ∩ (V : Set L) ∧
      ∀ x ∈ S, ∃ c ∈ C, x-c ∈ Y := by
  classical
  have : Finite S := fs
  choose c hc hd using fun x : S => hr _ (hw (hs x.property))
  let y (x : S) := (x : L) - c x
  let Y := X ∪ Set.range y
  have hi : Algebra.adjoin B X ≤ Algebra.adjoin B Y := Algebra.adjoin_mono Set.subset_union_left
  refine ⟨Y,Set.range c,⟨h.1.union (Set.finite_range _),?_,h.2.2.1.trans Set.subset_union_left,?_⟩,
    Set.finite_range _,?_,fun x hx => ⟨c ⟨x,hx⟩,Set.mem_range_self _,.inr (Set.mem_range_self
      (f := y) (⟨x,hx⟩ : S))⟩⟩
  · rintro x (hx|⟨a,rfl⟩)
    · exact h.2.1 _ hx
    · exact hd a
  · rintro x (hx|⟨a,rfl⟩)
    · exact span_mono hi Set.Subset.rfl (h.2.2.2 x hx)
    · have hm' : c a ∈ Algebra.adjoin B X :=
        (Algebra.adjoin B X).algebraMap_mem (⟨_,hc a⟩ : B)
      exact span_mono hi Set.Subset.rfl (h.small hb (sub_mem (hm a.property) hm') (hd a))
  · rintro _ ⟨a,rfl⟩
    have h' := (V.valuation_le_one_iff _).mp (refine_small hw (hd a)).le
    exact ⟨hc a,by simpa using sub_mem (hs a.property) h'⟩

set_option maxHeartbeats 900000 in
lemma glue (hw : V ≤ W) (hb : (B : Set L) ⊆ W) (hc : Covers V K B n)
    (hr : ∀ x ∈ W, ∃ c ∈ B, W.valuation (x-c) < 1)
    (fs : S.Finite) (hs : S ⊆ V) (h : Good W B m S) : Good V K (n+m) S := by
  obtain ⟨X₀,P,f,hp,hX⟩ := h
  obtain ⟨X,C,⟨fx,hsx,hpx,hg⟩,fc,hcU,hsc⟩ := enlarge_frame f hb hr hw fs hs hX
  let U := (B : Set L) ∩ (V : Set L)
  obtain ⟨d,hd,hd0,he⟩ := bound_all V K B fx hg
  obtain ⟨D,hD,fD,hD'⟩ := gather (U := U) fx
    (fun x R => d*x ∈ Submodule.span (Algebra.adjoin K (R ∪ X)) P)
    (fun _ _ _ h => span_mono (Algebra.adjoin_mono (Set.union_subset_union_left _ h))
      Set.Subset.rfl) (fun x hx => relation_support K U (he x hx))
  obtain ⟨Y,Q,⟨fy,hy,hq,hyg⟩,hq',hm⟩ := hc (C ∪ D) (fc.union fD)
    ((Set.union_subset hcU hD).trans Set.inter_subset_left)
    ((Set.union_subset hcU hD).trans Set.inter_subset_right)
  let R := (fun x => x/d) '' P
  let Z := (Y ∪ X) ∪ R
  let A := Algebra.adjoin K Z
  have fyz : Y ⊆ Z := Set.subset_union_left.trans Set.subset_union_left
  have fxz : X ⊆ Z := Set.subset_union_right.trans Set.subset_union_left
  have hyA : Algebra.adjoin K Y ≤ A := Algebra.adjoin_mono fyz
  have hxA : Algebra.adjoin K (D ∪ X) ≤ A :=
    Algebra.adjoin_le (Set.union_subset (fun _ h => hyA (hm (.inr h)))
      (fun _ h => Algebra.subset_adjoin (fxz h)))
  have fp := fx.subset hpx
  refine ⟨Z,Q ∪ R,⟨(fy.union fx).union (fp.image _),?_,Set.union_subset (hq.trans fyz)
    Set.subset_union_right,?_⟩,(Set.ncard_union_le _ _).trans
      (Nat.add_le_add hq' ((Set.ncard_image_le fp).trans hp)),?_⟩
  · rintro x ((hx|hx)|⟨p,hp,rfl⟩)
    · exact hy x hx
    · exact refine_small hw (hsx x hx)
    · apply refine_small hw
      rw [map_div₀,trivial W hb hd.1 hd0,div_one]
      exact hsx p (hpx hp)
  · rintro x ((hx|hx)|hr)
    · exact span_mono hyA Set.subset_union_left (hyg x hx)
    · have h1 : d*x ∈ Submodule.span A P := span_mono hxA Set.Subset.rfl (hD' x hx)
      have h2 := div_span A h1 d
      rw [mul_div_cancel_left₀ _ hd0] at h2
      exact Submodule.span_mono Set.subset_union_right h2
    · exact Submodule.subset_span (.inr hr)
  · intro x hx
    obtain ⟨c,hc',hx'⟩ := hsc x hx
    have h1 : x-c ∈ A := Algebra.subset_adjoin (fxz hx')
    simpa using add_mem h1 (hyA (hm (.inl hc')))

universe u
def All (n : ℕ) : Prop :=
  ∀ (L : Type u) [Field L] [IsAlgClosed L] (V : ValuationSubring L) (K : Subfield L)
    [IsAlgClosed K], (K : Set L) ⊆ V → (∀ a ∈ V, ∃ c ∈ K, V.valuation (a-c) < 1) →
    Algebra.trdeg K L = n → ∀ S : Set L, S.Finite → S ⊆ V → Good V K n S

section
variable {F : Type u} [Field F] {O : ValuationSubring F} {E D : Subfield F}
set_option maxHeartbeats 900000 in
lemma by_subfield [IsAlgClosed E] [IsAlgClosed D] (h : E ≤ D)
    (hk : (E : Set F) ⊆ O) (hr : ∀ a ∈ O, ∃ c ∈ E, O.valuation (a-c) < 1)
    (ht : letI := (Subfield.inclusion h).toAlgebra
          Algebra.trdeg E D = n)
    (ih : All.{u} n) : Covers O E D n := by
  let f := Subfield.inclusion h
  let := f.toAlgebra
  let A := f.fieldRange
  let g : E →+* A := f.codRestrict A f.mem_fieldRange_self
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨y,he⟩ := RingHom.mem_fieldRange.mp x.property
    exact ⟨y,Subtype.ext he⟩
  have : IsAlgClosed A := IsAlgClosed.of_ringEquiv E A (RingEquiv.ofBijective g ⟨g.injective,hg⟩)
  have htA : Algebra.trdeg A D = n := by
    let := g.toAlgebra
    have : Algebra.IsAlgebraic E A := ⟨fun x => by
      obtain ⟨y,rfl⟩ := hg x
      exact (isIntegral_algebraMap (x := y)).isAlgebraic⟩
    have : IsScalarTower E A D := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : FaithfulSMul E A := (faithfulSMul_iff_algebraMap_injective _ _).mpr g.injective
    have he := trdeg_add_eq E A (A := D)
    rw [trdeg_eq_zero (R := E) (A := A),zero_add] at he
    exact he.trans ht
  let W := O.comap D.subtype
  have hE (a : D) (ha : a ∈ A) : (a : F) ∈ E := by
    obtain ⟨x,rfl⟩ := RingHom.mem_fieldRange.mp ha
    exact x.property
  have hA : (A : Set D) ⊆ W := fun _ ha => hk (hE _ ha)
  have hR (a : D) (ha : a ∈ W) : ∃ c ∈ A, W.valuation (a-c) < 1 := by
    obtain ⟨c,hc,hd⟩ := hr a ha
    exact ⟨f (⟨c,hc⟩ : E),f.mem_fieldRange_self _,(small_comap D.subtype _).mpr hd⟩
  intro S fs hs hv
  let T : Set D := D.subtype ⁻¹' S
  have ft : T.Finite := fs.preimage D.subtype.injective.injOn
  have g' := ih D W A hA hR htA T ft (fun _ h => hv h)
  apply (g'.map D.subtype hE (fun x => (small_comap (W := O) D.subtype x).mp)).mono
  exact fun x hx => ⟨⟨x,hs hx⟩,hx,rfl⟩

lemma count (h : E ≤ D) (ht : Algebra.trdeg E F = n) (ht' : Algebra.trdeg D F = m) :
    letI := (Subfield.inclusion h).toAlgebra
    ∃ k : ℕ, Algebra.trdeg E D = k ∧ k+m = n := by
  let := (Subfield.inclusion h).toAlgebra
  have he := (LURank.combine h).trans ht
  obtain ⟨k,hk⟩ := Cardinal.lt_aleph0.mp (show Algebra.trdeg E D < Cardinal.aleph0 from
    le_self_add.trans_lt (he.trans_lt Cardinal.natCast_lt_aleph0))
  rw [hk,ht'] at he
  exact ⟨k,hk,by exact_mod_cast he⟩
end
end LU
end

section
/- # 秩一赋值的构造 -/
open scoped NNReal
open IntermediateField
namespace LU
variable {L : Type*} [Field L] {V : ValuationSubring L} {K D : Subfield L}
  {n : ℕ} {S : Set L}
  [Valued L ℝ≥0] [(Valued.v : Valuation L ℝ≥0).IsNontrivial]

lemma small_exists (D : Subfield L) [Algebra.IsAlgebraic D L] :
    ∃ u ∈ D, u ≠ 0 ∧ Valued.v u < 1 := by
  let v := (Valued.v : Valuation L ℝ≥0)
  by_contra! h
  have hD (x : D) : algebraMap D L x ∈ v.valuationSubring := by
    change v (x : L) ≤ 1
    by_contra! hl
    have hn : (x : L) ≠ 0 := fun e => by rw [e,map_zero] at hl; exact not_lt_of_ge zero_le_one hl
    apply (h _ (inv_mem x.property) (inv_ne_zero hn)).not_gt
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hl
  obtain ⟨x,hx⟩ := Valuation.IsNontrivial.exists_one_lt (v := v)
  exact hx.not_ge (LUResidue.mem_of_alg v.valuationSubring (k := D) hD
    (Algebra.IsAlgebraic.isAlgebraic x))

variable [IsAlgClosed L] [IsAlgClosed K]
  (he : (Valued.v : Valuation L ℝ≥0).IsEquiv V.valuation)
  (hk : (K : Set L) ⊆ V)
  (hr : ∀ x ∈ V, ∃ c ∈ K, V.valuation (x-c) < 1)
include he hk

lemma basis_alg (ht : Algebra.trdeg K L = n) (z : Fin n → L) (hz : ∀ i, z i ≠ 0)
    (hi : ∀ a : Fin n → ℤ, Valued.v (∏ i, z i ^ a i) = 1 → a = 0) :
    Algebra.IsAlgebraic (adjoin K (Set.range z)) L := by
  have hind : AlgebraicIndependent K z :=
    Singularity.algebraicIndependent_of_valuation_laurentMonomial V hz
      (fun c h => LUResidue.trivial V hk c.property (Subtype.coe_ne_coe.mpr h))
      (fun a h => hi a ((Valuation.isEquiv_iff_val_eq_one.mp he).mpr h))
  exact (hind.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simp [ht])).isAlgebraic_field

include hr
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 900000 in
lemma free_case (ht : Algebra.trdeg K L = n) (hi : Indep (Valued.v : Valuation L ℝ≥0) K n)
    (fs : S.Finite) (hs : S ⊆ V) : Good V K n S := by
  classical
  let v := (Valued.v : Valuation L ℝ≥0)
  obtain ⟨z,hz,hiz⟩ := hi
  have hz' (a : Fin n → ℤ) (h : v (∏ i, z i ^ a i) = 1) : a = 0 :=
    hiz a 1 K.one_mem (by rwa [map_one])
  have halg := basis_alg he hk ht z hz hz'
  let E := adjoin K (S ∪ Set.range z)
  have hse : S ⊆ E := fun _ hx => subset_adjoin K _ (Or.inl hx)
  have hze : ∀ i, z i ∈ E := fun i => subset_adjoin K _ (Or.inr (Set.mem_range_self i))
  have he' : Algebra.IsAlgebraic E L := by
    let f := inclusion (show adjoin K (Set.range z) ≤ E from adjoin_le_iff.mpr
      (by rintro _ ⟨i,rfl⟩; exact hze i))
    exact Algebra.IsAlgebraic.ringHom_of_comp_eq f.toRingHom (RingHom.id L) f.injective
      Function.surjective_id rfl
  have htE : Algebra.trdeg K E = n := by
    have : FaithfulSMul K E := (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap K E).injective
    have h := trdeg_add_eq K E (A := L)
    rwa [trdeg_eq_zero (R := E) (A := L),add_zero,ht] at h
  have hkv (c : K) (h : c ≠ 0) : v (algebraMap K L c) = 1 :=
    (Valuation.isEquiv_iff_val_eq_one.mp he).mpr (LUResidue.trivial V hk c.property
      (Subtype.coe_ne_coe.mpr h))
  have hrv (a : L) (h : v a ≤ 1) : ∃ c : K, v (a-algebraMap K L c) < 1 := by
    have h' : a ∈ V := by
      rw [← V.valuation_le_one_iff,← map_one V.valuation,← he.le_iff_le,map_one]
      exact h
    obtain ⟨c,hc,hv⟩ := hr a h'
    exact ⟨⟨c,hc⟩,(Valuation.isEquiv_iff_val_lt_one.mp he).mpr hv⟩
  obtain ⟨x,hx,hix,hd⟩ := LUFree.dense_free K L v hkv hrv E n
    (fg_adjoin_of_finite (fs.union (Set.finite_range _))) htE z hze hz hz'
  let D := (adjoin K (Set.range x)).toSubfield
  have hD : Algebra.IsAlgebraic D L := basis_alg he hk ht x hx hix
  obtain ⟨u,hu,hu0,hu1⟩ := small_exists D
  apply dense_cover he hk (mono_cover v he hk x hx hix) ⟨u,hu,hu0,hu1⟩ hD fs hs
  intro a ha
  apply Singularity.T3PDegreeAtMostM.mem_closure_iff_valuation.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one hε hu1
  obtain ⟨b,hb,h⟩ := hd a (hse ha) (u^j) (pow_ne_zero j hu0)
  rw [map_pow] at h
  exact ⟨b,hb,h.trans hj⟩

lemma approximation (hKD : K ≤ D) (hfull : Full (Valued.v : Valuation L ℝ≥0) D)
    (x : L) (hx : x ≠ 0) : ∃ c ∈ D, Valued.v (x-c) < Valued.v x := by
  let v := (Valued.v : Valuation L ℝ≥0)
  obtain ⟨d,hd,h⟩ := hfull x
  have h0 : 0 < v d := h ▸ pos_iff_ne_zero.mpr ((v.ne_zero_iff).mpr hx)
  have hd0 := (v.ne_zero_iff).mp h0.ne'
  have hv : x/d ∈ V := by
    rw [← V.valuation_le_one_iff,←map_one V.valuation,← he.le_iff_le,map_one,map_div₀,h,
      div_self h0.ne']
  obtain ⟨c,hc,hc'⟩ := hr _ hv
  have h1 := (Valuation.isEquiv_iff_val_lt_one.mp he).mpr hc'
  refine ⟨c*d,mul_mem (hKD hc) hd,?_⟩
  have heq : x-c*d = (x/d-c)*d := by rw [sub_mul,div_mul_cancel₀ _ hd0]
  rw [heq,map_mul,h]
  exact mul_lt_of_lt_one_left h0 h1

set_option maxHeartbeats 1000000 in
lemma immediate_case [IsAlgClosed D] (hKD : K ≤ D) (ht : Algebra.trdeg D L = 1)
    (hfull : Full (Valued.v : Valuation L ℝ≥0) D)
    (hcov : Covers V K D n) (fs : S.Finite) (hs : S ⊆ V) : Good V K (n+1) S := by
  classical
  have ha := approximation he hk hr hKD hfull
  have hn (m : ℕ) (hm : (m : L) ≠ 0) : Valued.v (m : L) = 1 :=
    (Valuation.isEquiv_iff_val_eq_one.mp he).mpr
      (LUResidue.trivial V hk (natCast_mem K m) hm)
  have hne : D ≠ ⊤ := by
    intro e
    have : Algebra.IsAlgebraic D L :=
      ⟨fun x => (isIntegral_algebraMap (x := (⟨x,by rw [e];trivial⟩ : D))).isAlgebraic⟩
    rw [trdeg_eq_zero] at ht
    exact zero_ne_one ht
  have eq (z : L) : (adjoin D {z}).toSubfield = Subfield.closure (insert z (D : Set L)) := by
    rw [adjoin_toSubfield,Set.union_comm,Set.singleton_union]
    have e : Set.range (algebraMap D L) = (D : Set L) :=
      (show Set.range ((↑) : D → L) = (D : Set L) from Subtype.range_coe)
    rw [e]
  have htr (z : L) (hz : z ∉ D) (x : L) :
      IsAlgebraic (Subfield.closure (insert z (D : Set L))) x := by
    rw [← eq]
    exact (one_alg ht hz).isAlgebraic x
  obtain ⟨t,htD,hh⟩ := LUCurve.dense_parameter D hn ha hne htr fs.toFinset
  have halg : Algebra.IsAlgebraic (adjoin D {t}).toSubfield L := one_alg ht htD
  have ha' (x : L) (hx : x ≠ 0) : ∃ c ∈ D, V.valuation (x-c) < V.valuation x := by
    obtain ⟨c,hc,h⟩ := ha x hx
    exact ⟨c,hc,he.lt_iff_lt.mp h⟩
  apply dense_cover he hk (line_cover hk hcov htD ha') (small_exists _) halg fs hs
  rw [eq]
  exact fun x hx => Singularity.T3PDegreeAtMostM.mem_closure_iff_valuation.mpr
    (hh x (fs.mem_toFinset.mpr hx))
end LU
end

section
/- # 对超越次数归纳 -/
open scoped NNReal
namespace LU
universe u

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1200000 in
lemma all (n : ℕ) : All.{u} n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L _ _ V K _ hk hr ht S fs hs
    by_cases hv : V = ⊤
    · refine ⟨∅,∅,⟨Set.finite_empty,by simp,Set.Subset.rfl,by simp⟩,by simp,?_⟩
      intro x hx
      obtain ⟨c,hc,he⟩ := hr x (hs hx)
      rw [← ValuationSubring.mem_nonunits_iff,ValuationSubring.mem_nonunits_iff_or] at he
      have he' := he.resolve_right (fun h => h (by rw [hv];trivial))
      rw [sub_eq_zero.mp he']
      exact (Algebra.adjoin K ∅).algebraMap_mem (⟨_,hc⟩ : K)
    obtain ⟨W,B,m,hw,hkb,hb,hcl,hrb,hm,hpos,v,hv',he⟩ := LURank.choose_rank hv hk ht
    obtain ⟨k,hk',he'⟩ := count hkb ht hm
    have hc := by_subfield hkb hk hr hk' (ih k (by omega))
    have hsW : S ⊆ W := fun _ h => hw (hs h)
    suffices Good W B m S by
      have h := glue hw hb hc hrb fs hs this
      rwa [he'] at h
    let := Valued.mk' v
    have : (Valued.v : Valuation L ℝ≥0).IsNontrivial := hv'
    rcases dich v hm with hi|⟨D,hbd,hcD,htD,hfull⟩
    · exact free_case he hb hrb hm hi fs hsW
    · obtain ⟨l,hl,hle⟩ := count (m := 1) hbd hm (by simpa using htD)
      have hc' := by_subfield hbd hb hrb hl (ih l (by omega))
      have g := immediate_case he hb hrb hbd htD hfull hc' fs hsW
      rwa [hle] at g
end LU
end

section
/- # 降回给定底域及有限扩张 -/
open ValuationSubring IntermediateField

namespace LocalUniformization

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private theorem prolong (O : ValuationSubring F) (L : Type*) [Field L] [Algebra F L] :
    ∃ V : ValuationSubring L, V.comap (algebraMap F L) = O := by
  let f := (algebraMap F L).comp (algebraMap O F)
  obtain ⟨V, hf, hl⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨V, le_antisymm (nonunits_le_nonunits.mp ?_) (fun x hx => hf ⟨x,hx⟩)⟩
  intro x hx
  obtain ⟨h, hm⟩ := mem_nonunits_iff_exists_mem_maximalIdeal.mp hx
  let g : O →+* V := f.codRestrict V.toSubring hf
  have hg : g ⟨x,h⟩ ∈ IsLocalRing.maximalIdeal V := by
    exact fun hu => hm (hl.1 _ hu)
  have hv : algebraMap F L x ∈ V.nonunits :=
    (coe_mem_nonunits_iff (A := V) (a := g ⟨x,h⟩)).mpr hg
  rw [mem_nonunits_iff_or] at hv ⊢
  simpa only [mem_comap, map_inv₀, map_eq_zero] using hv

private theorem generators [Algebra.EssFiniteType k F] (O : ValuationSubring F) :
    ∃ S : Set F, S.Finite ∧ S ⊆ O ∧ IntermediateField.adjoin k S = ⊤ := by
  classical
  obtain ⟨s, hs⟩ := IntermediateField.fg_top k F
  let g : F → F := fun x => if x ∈ O then x else x⁻¹
  refine ⟨g '' (s : Set F), s.finite_toSet.image _, ?_, top_unique ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    unfold g
    split
    · assumption
    · exact (O.mem_or_inv_mem x).resolve_left ‹_›
  · rw [← hs, adjoin_le_iff]
    intro x hx
    have h := IntermediateField.subset_adjoin k (g '' (s : Set F)) (Set.mem_image_of_mem g hx)
    by_cases hxO : x ∈ O
    · simpa [g, hxO] using h
    · simpa [g, hxO] using inv_mem h

private theorem descend {L : Type*} [Field L] [Algebra F L] [Algebra k L]
    [IsScalarTower k F L] (V : ValuationSubring L) (T : Set L)
    (hV : ∀ x ∈ Algebra.adjoin k T, x ∈ V)
    (hreg : IsRegularLocalRing (Localization.AtPrime
      (V.centerOn (Algebra.adjoin k T) (fun a => hV _ a.property))))
    (hF : ∀ x : F, algebraMap F L x ∈ adjoin k T) (hT : T.Finite) :
    (V.comap (algebraMap (adjoin F T) L)).HasLocalUniformization k := by
  let E := adjoin F T
  let A := Algebra.adjoin k T
  let i : E →ₐ[k] L := E.val.restrictScalars k
  let B := A.comap i
  have hE : (E : Set L) ⊆ adjoin k T := by
    apply (adjoin_subset_adjoin_iff F).mpr
    exact ⟨Set.range_subset_iff.mpr hF, subset_adjoin k T⟩
  have hA : ∀ x ∈ A, x ∈ E := by
    have h : A ≤ (E.restrictScalars k).toSubalgebra :=
      Algebra.adjoin_le (subset_adjoin F T)
    exact fun _ hx => h hx
  let j : B →ₐ[k] A := (i.comp B.val).codRestrict A (fun x => x.property)
  have hj : Function.Bijective j := by
    constructor
    · intro x y he
      have h : (j x : L) = (j y : L) := congrArg Subtype.val he
      exact Subtype.ext (i.injective h)
    · intro a
      exact ⟨⟨⟨a.val, hA _ a.property⟩, a.property⟩, rfl⟩
  let e := AlgEquiv.ofBijective j hj
  have hft : Algebra.FiniteType k A := .adjoin_of_finite hT
  have : Algebra.FiniteType k B := hft.equiv e.symm
  have : IsFractionRing B E := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨x,hx,y,hy,he⟩ := mem_adjoin_iff_div.mp (hE z.property)
    refine ⟨⟨⟨x,hA _ hx⟩,hx⟩, ⟨⟨y,hA _ hy⟩,hy⟩, Subtype.ext he⟩
  let W := V.comap (algebraMap E L)
  have hB : ∀ x : B, (x : E) ∈ W := fun x => hV _ x.property
  let p := V.centerOn A (fun a => hV _ a.property)
  have hp : W.centerOn B hB = p.comap e.toRingEquiv := by
    ext x
    unfold p
    rw [Ideal.mem_comap, mem_centerOn_iff, mem_centerOn_iff, ← ValuationSubring.mem_nonunits_iff,
      ← ValuationSubring.mem_nonunits_iff, mem_nonunits_iff_or, mem_nonunits_iff_or]
    change ((x : E) = 0 ∨ (x : E)⁻¹ ∉ V.comap (algebraMap E L)) ↔
      (algebraMap E L (x : E) = 0 ∨ (algebraMap E L (x : E))⁻¹ ∉ V)
    simp only [mem_comap, map_inv₀, map_eq_zero]
  refine ⟨B, hB, ‹_›, ‹_›, ?_⟩
  have transfer (q : Ideal B) [q.IsPrime] (hq : q = p.comap e.toRingEquiv) :
      IsRegularLocalRing (Localization.AtPrime q) := by
    subst q
    have : IsRegularLocalRing (Localization.AtPrime p) := hreg
    exact IsRegularLocalRing.of_ringEquiv (IsLocalization.ringEquivOfRingEquiv
      (Localization.AtPrime (p.comap e.toRingEquiv)) (Localization.AtPrime p)
      e.toRingEquiv (e.toRingEquiv.map_primeCompl_comap_eq p)).symm
  exact transfer _ hp

/-- 只需在代数闭包内找到有限生成子代数，使指定元素属于其分式域且中心正则。 -/
theorem reduceToClosure [Algebra.EssFiniteType k F] (O : ValuationSubring F)
    (hk : ∀ x : k, algebraMap k F x ∈ O)
    (cover : ∀ V : ValuationSubring (AlgebraicClosure F),
      (∀ x : k, algebraMap k (AlgebraicClosure F) x ∈ V) →
      ∀ S : Set (AlgebraicClosure F), S.Finite → S ⊆ V →
      ∃ T : Set (AlgebraicClosure F), T.Finite ∧ S ⊆ adjoin k T ∧
        ∃ h : ∀ x ∈ Algebra.adjoin k T, x ∈ V,
          IsRegularLocalRing (Localization.AtPrime
            (V.centerOn (Algebra.adjoin k T) (fun a => h _ a.property)))) :
    ∃ (E : IntermediateField F (AlgebraicClosure F)) (_ : FiniteDimensional F E)
      (O' : ValuationSubring E), O'.comap (algebraMap F E) = O ∧ O'.HasLocalUniformization k := by
  let L := AlgebraicClosure F
  obtain ⟨V, hV⟩ := prolong O L
  let f := IsScalarTower.toAlgHom k F L
  have hmap (x : F) (hx : x ∈ O) : f x ∈ V := by
    change x ∈ V.comap (algebraMap F L)
    rwa [hV]
  obtain ⟨S, hs, hso, he⟩ := generators (k := k) O
  have hvk (x : k) : algebraMap k L x ∈ V := by
    rw [IsScalarTower.algebraMap_apply k F L]
    exact hmap _ (hk x)
  obtain ⟨T, ht, hst, htV, hr⟩ := cover V hvk (f '' S) (hs.image f)
    (Set.image_subset_iff.mpr fun _ h => hmap _ (hso h))
  have hf : ∀ x : F, algebraMap F L x ∈ adjoin k T := by
    have h : (adjoin k S).map f ≤ adjoin k T := by
      rw [adjoin_map, adjoin_le_iff]
      exact hst
    rw [he] at h
    exact fun x => h ⟨x, mem_top, rfl⟩
  let E := adjoin F T
  have : Finite T := ht
  have hd : FiniteDimensional F E :=
    finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  refine ⟨E, hd, V.comap (algebraMap E L), ?_, descend V T htV hr hf ht⟩
  rw [comap_comap, ← IsScalarTower.algebraMap_eq, hV]

end LocalUniformization

open IntermediateField

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1200000 in
private lemma spanning (Ω : Type*) [Field Ω] (V : ValuationSubring Ω) (K : Subfield Ω)
    [FinTrdeg K Ω] :
    ∃ S : Set Ω, S.Finite ∧ S ⊆ V ∧ ∀ X : Set Ω, S ⊆ Algebra.adjoin K X →
      Algebra.trdeg K (Algebra.adjoin K X) = Algebra.trdeg K Ω := by
  classical
  obtain ⟨s,h⟩ := exists_finset_isTranscendenceBasis K Ω
  let g (i : s) : Ω := if i.val ∈ V then i.val else i.val⁻¹
  refine ⟨Set.range g,Set.finite_range _,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    unfold g
    split
    · assumption
    · exact (V.mem_or_inv_mem _).resolve_left ‹_›
  intro X hx
  have he : adjoin K (Set.range ((↑) : s → Ω)) ≤ adjoin K X := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    have hi : g i ∈ adjoin K X := algebra_adjoin_le_adjoin K X (hx (Set.mem_range_self i))
    by_cases hv : i.val ∈ V
    · simpa [g,hv] using hi
    · simpa [g,hv] using inv_mem hi
  have ha : Algebra.IsAlgebraic (Algebra.adjoin K X) Ω := by
    apply isAlgebraic_adjoin_iff_top.mp
    let f := IntermediateField.inclusion he
    have := h.isAlgebraic_field
    exact Algebra.IsAlgebraic.ringHom_of_comp_eq f.toRingHom (RingHom.id Ω) f.injective
      Function.surjective_id rfl
  rw [← trdeg_add_eq K (Algebra.adjoin K X) (A := Ω),trdeg_eq_zero (R := Algebra.adjoin K X),add_zero]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @LocalUniformization.local_uniformization_after_finite_extension := by
  intro k F _ _ _ _ O hk
  apply LocalUniformization.reduceToClosure O hk
  intro V h S fs hs
  let Ω := AlgebraicClosure F
  have : FinTrdeg k Ω := FinTrdeg.trans k F Ω
  obtain ⟨K,hkK,hK,hcl,hr⟩ := LUResidue.section_field V (algebraMap k Ω).fieldRange
    (by rintro _ ⟨c,rfl⟩; exact h c)
  have hk' (c : k) : algebraMap k Ω c ∈ K := hkK ((algebraMap k Ω).mem_fieldRange_self c)
  have ht (a : Ω) (ha : a ∈ K) (hv : V.valuation a < 1) : a = 0 :=
    Classical.byContradiction fun hn => hv.ne (LUResidue.trivial V hK ha hn)
  have : FinTrdeg K Ω := by
    let := ((algebraMap k Ω).codRestrict K hk').toAlgebra
    have : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hf := trdeg_lt_aleph0 k Ω
    rw [← trdeg_add_eq k K (A := Ω)] at hf
    exact finTrdeg_iff_trdeg.mpr ((le_add_self).trans_lt hf)
  obtain ⟨n,hn⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 K Ω)
  obtain ⟨U,fu,hu,he⟩ := spanning Ω V K
  obtain ⟨X,P,⟨fx,hv,hp,hg⟩,hc,hx⟩ :=
    LU.all n Ω V K hK hr hn (S ∪ U) (fs.union fu) (Set.union_subset hs hu)
  refine LUCover.descend (k := k) V K hk' hK ht hr S X P fs fx
    (Set.subset_union_left.trans hx) hv hp hg ?_
  rw [he X (Set.subset_union_right.trans hx),hn]
  exact_mod_cast hc
end
