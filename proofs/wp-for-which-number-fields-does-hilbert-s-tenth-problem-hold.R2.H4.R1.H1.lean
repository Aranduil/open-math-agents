import OMAReductions.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R2_H4_R1
import Mathlib
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
此处提取并移植适用于当前 Mathlib 的引理，已修改证明和依赖。
-/

section
open QuadraticAlgebra
variable {R : Type*} [CommRing R] {a b : R}
/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
已调整为本题的 Lean 版本。
-/
theorem Algebra.leftMulMatrix_quadraticAlgebra (z : QuadraticAlgebra R a b) :
    Algebra.leftMulMatrix (basis a b) z = !![z.re, a * z.im; z.im, z.re + b * z.im] := by
  have h₀ : basis a b 0 = 1 := by ext <;> simp [basis]
  have h₁ : basis a b 1 = ⟨0,1⟩ := by ext <;> simp [basis]
  ext i j
  fin_cases i <;>
  fin_cases j <;>
  simp [Algebra.leftMulMatrix_eq_repr_mul,h₀,h₁]


@[simp]
theorem Algebra.trace_quadraticAlgebra_apply (z : QuadraticAlgebra R a b) :
    Algebra.trace R (QuadraticAlgebra R a b) z = QuadraticAlgebra.trace z := by
  rw [Algebra.trace_eq_matrix_trace (basis a b), Algebra.leftMulMatrix_quadraticAlgebra,
    Matrix.trace_fin_two_of, trace_def]
  ring

theorem Algebra.norm_quadraticAlgebra_apply (z : QuadraticAlgebra R a b) :
    Algebra.norm R z = QuadraticAlgebra.norm z := det_toLinearMap_eq_norm z
end
lemma Units.isSquare_coe_iff {M : Type*} [CommMonoid M] {x : Mˣ} :
    IsSquare (x : M) ↔ IsSquare x := by
  constructor
  · rintro ⟨a,h⟩
    have ha : IsUnit a := isUnit_mul_self_iff.mp (h ▸ x.isUnit)
    exact ⟨ha.unit,Units.ext h⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a.val,rfl⟩
-- TauCeti.GroupTheory.OrderOfElement.Basic
section
namespace IsOfFinOrder
variable {G : Type*} [Monoid G]
end IsOfFinOrder
namespace Subgroup
variable {G : Type*} [Group G] (K : Subgroup G) [K.Normal]
end Subgroup
namespace TauCeti
theorem natCast_natCard_sub_one_eq_neg_one (R : Type*) [AddGroupWithOne R] [Finite R] :
    ((Nat.card R - 1 : ℕ) : R) = -1 := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim _ _
  have := Fintype.ofFinite R
  rw [Nat.cast_sub Finite.one_lt_card.le, Nat.card_eq_fintype_card, Nat.cast_card_eq_zero,
    Nat.cast_one, zero_sub]
section Conj
variable {G : Type*} [Group G] {s t : G} {q : ℕ}
end Conj
end TauCeti
end

-- TauCeti.RingTheory.RootsOfUnity.Basic
section
section
namespace TauCeti
variable {R : Type*} [CommRing R]
theorem _root_.IsPrimitiveRoot.neg_one_of_two_ne_zero (h2 : (2 : R) ≠ 0) :
    IsPrimitiveRoot (-1 : R) 2 :=
  have : Nontrivial R := ⟨⟨2, 0, h2⟩⟩
  IsPrimitiveRoot.neg_one (ringChar R) fun h ↦
    h2 (by simpa [h] using ringChar.Nat.cast_ringChar (R := R))
theorem card_rootsOfUnity_two [IsDomain R] (h2 : (2 : R) ≠ 0) :
    Nat.card (rootsOfUnity 2 R) = 2 :=
  (IsPrimitiveRoot.neg_one_of_two_ne_zero h2).card_rootsOfUnity
end TauCeti
end
end

-- TauCeti.RingTheory.LocalRing.Basic
section
theorem IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing {R : Type*} [CommRing R] [IsLocalRing R]
    {a : R} (ha : IsIdempotentElem a) : a = 0 ∨ a = 1 := by
  
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a with hu | hu
  · exact Or.inr ((IsIdempotentElem.iff_eq_one_of_isUnit hu).mp ha)
  · exact Or.inl (sub_eq_self.mp ((IsIdempotentElem.iff_eq_one_of_isUnit hu).mp ha.one_sub))
namespace TauCeti
@[simp]
theorem IsLocalRing.sq_add_self_eq_zero_iff {R : Type*} [CommRing R] [IsLocalRing R] [CharP R 2]
    (t : R) : t ^ 2 + t = 0 ↔ t = 0 ∨ t = 1 := by
  rw [CharTwo.add_eq_zero, pow_two]
  constructor
  · exact IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing
  · rintro (rfl | rfl) <;> simp
end TauCeti
end

-- TauCeti.RingTheory.Henselian.Basic
section
open Polynomial
namespace TauCeti
open _root_.IsLocalRing
theorem HenselianRing.henselianLocalRing (R : Type*) [CommRing R] [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] : HenselianLocalRing R where
  is_henselian f hf a₀ h₁ h₂ :=
    HenselianRing.is_henselian (I := maximalIdeal R) f hf a₀ h₁ (h₂.map _)
instance IsAdicComplete.henselianLocalRing (R : Type*) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] : HenselianLocalRing R :=
  HenselianRing.henselianLocalRing R
namespace HenselianLocalRing
theorem exists_pow_eq_of_residue_pow_eq {R : Type*} [CommRing R] [HenselianLocalRing R]
    {n : ℕ} (hn : IsUnit (n : R)) {x₀ u : R} (hx₀ : IsUnit x₀)
    (h : residue R x₀ ^ n = residue R u) :
    ∃ x : R, x ^ n = u ∧ residue R x = residue R x₀ := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have heval : (X ^ n - C u).eval x₀ ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    simp [map_sub, map_pow, h]
  have hder : IsUnit ((X ^ n - C u).derivative.eval x₀) := by
    have hd : (X ^ n - C u).derivative.eval x₀ = (n : R) * x₀ ^ (n - 1) := by
      simp [derivative_X_pow]
    exact hd ▸ hn.mul (hx₀.pow _)
  obtain ⟨x, hx, hres⟩ := HenselianLocalRing.is_henselian _
    (monic_X_pow_sub_C u hn0) x₀ heval hder
  refine ⟨x, by simpa [sub_eq_zero] using hx, ?_⟩
  exact (Ideal.Quotient.eq).mpr hres
end HenselianLocalRing
end TauCeti
namespace Polynomial
private theorem eval_mul_mul_pow_eq {R : Type*} [CommRing R] (g : R[X]) {k : ℕ}
    (hk : g.natDegree = k + 1) {U V : R} (hVU : V * U = 1) :
    g.eval (g.coeff 0 * V) * U ^ (k + 1) = g.coeff 0 * (X ^ (k + 1) +
      ∑ i ∈ Finset.range (k + 1), C (g.coeff (i + 1) * g.coeff 0 ^ i) * X ^ (k - i)).eval U := by
  rw [eval_eq_sum_range, hk, Finset.sum_range_succ']
  simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, pow_zero, mul_one,
    add_mul, Finset.sum_mul, mul_add, Finset.mul_sum]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : U ^ (k + 1) = U ^ (k - i) * U ^ (i + 1) := by
    rw [← pow_add]
    congr 1
    have := Finset.mem_range.1 hi
    omega
  rw [hik]
  calc g.coeff (i + 1) * (g.coeff 0 * V) ^ (i + 1) * (U ^ (k - i) * U ^ (i + 1))
      = g.coeff 0 * (g.coeff (i + 1) * g.coeff 0 ^ i * U ^ (k - i)) * (V * U) ^ (i + 1) := by ring
    _ = g.coeff 0 * (g.coeff (i + 1) * g.coeff 0 ^ i * U ^ (k - i)) := by
      rw [hVU, one_pow, mul_one]
private theorem exists_mem_eval_eq_zero {R : Type*} [CommRing R] {J : Ideal R}
    [HenselianRing R J] (g : R[X]) (hcJ : g.coeff 0 ∈ J)
    (hu₁ : IsUnit (g.coeff 1)) : ∃ b ∈ J, g.eval b = 0 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨0, J.zero_mem, Subsingleton.elim _ _⟩
  have := _root_.isLocalHom_of_le_jacobson_bot J (HenselianRing.jac (R := R) (I := J))
  set c := g.coeff 0
  set u := g.coeff 1 with hu
  
  obtain ⟨k, hk⟩ : ∃ k, g.natDegree = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 ↦ not_isUnit_zero (M₀ := R) ?_
    rwa [hu, coeff_eq_zero_of_natDegree_lt (by omega)] at hu₁
  
  set m : R[X] :=
    X ^ (k + 1) + ∑ i ∈ Finset.range (k + 1), C (g.coeff (i + 1) * c ^ i) * X ^ (k - i) with hm
  have hmonic : m.Monic := by
    refine monic_X_pow_add ((degree_sum_le _ _).trans_lt ?_)
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i _ ↦ ?_
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast (by omega : k - i < k + 1))
  
  have hmap : m.map (Ideal.Quotient.mk J) = X ^ k * (X + C (Ideal.Quotient.mk J u)) := by
    have hc0 : Ideal.Quotient.mk J c = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hcJ
    simp [hm, Polynomial.map_sum, Finset.sum_range_succ', pow_succ, hc0, ← hu]
    ring
  obtain ⟨U, hU, hUu⟩ := HenselianRing.is_henselian (I := J) m hmonic (-u)
    (by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← eval_map_apply, hmap]
      simp)
    (by
      rw [← eval_map_apply, ← derivative_map, hmap]
      simpa [derivative_mul, derivative_X_pow] using (hu₁.neg.map (Ideal.Quotient.mk J)).pow k)
  have hUunit : IsUnit U := by
    apply isUnit_of_map_unit (Ideal.Quotient.mk J)
    rw [Ideal.Quotient.eq.mpr hUu]
    exact hu₁.neg.map _
  set V := hUunit.unit⁻¹
  have hVU : (V : R) * U = 1 := hUunit.val_inv_mul
  have hkey : g.eval (c * V) * U ^ (k + 1) = c * m.eval U := eval_mul_mul_pow_eq g hk hVU
  refine ⟨c * V, J.mul_mem_right _ hcJ, ?_⟩
  rw [hU.eq_zero, mul_zero] at hkey
  exact ((hUunit.pow (k + 1)).mul_left_eq_zero).1 hkey
theorem exists_isRoot_sub_mem {R : Type*} [CommRing R] {J : Ideal R} [HenselianRing R J]
    (f : R[X]) {a₀ : R} (h₁ : f.eval a₀ ∈ J)
    (h₂ : IsUnit (Ideal.Quotient.mk J (f.derivative.eval a₀))) :
    ∃ a : R, f.IsRoot a ∧ a - a₀ ∈ J := by
  have := _root_.isLocalHom_of_le_jacobson_bot J (HenselianRing.jac (R := R) (I := J))
  
  set g := f.comp (X + C a₀) with hg
  have hc : g.coeff 0 ∈ J := by simpa [hg, coeff_zero_eq_eval_zero] using h₁
  have hu : IsUnit (g.coeff 1) := by
    simpa only [hg, ← taylor_apply, taylor_coeff_one] using
      isUnit_of_map_unit (Ideal.Quotient.mk J) _ h₂
  obtain ⟨b, hb, hgb⟩ := exists_mem_eval_eq_zero g hc hu
  refine ⟨b + a₀, by simpa [IsRoot, hg, eval_comp] using hgb, by rwa [add_sub_cancel_right]⟩
end Polynomial
namespace TauCeti.HenselianLocalRing
open _root_.IsLocalRing
end TauCeti.HenselianLocalRing
namespace TauCeti
namespace HenselianRing
variable {R : Type*} [CommRing R]
end HenselianRing
end TauCeti
namespace TauCeti.HenselianRing
end TauCeti.HenselianRing
end

-- TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
section
section
open WithZero
namespace TauCeti
variable {R K S : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [CommSemiring S] [Algebra S R]
  {v : IsDedekindDomain.HeightOneSpectrum R}

theorem isUniformizer_adicCompletion_iff {x : v.adicCompletion K} :
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).IsUniformizer x ↔
      Valued.v x = exp (-1) := by
  rw [Valuation.IsUniformizer.iff,
    Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
      (v.valuedAdicCompletion_surjective K)]
  rfl
end TauCeti
instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (v : IsDedekindDomain.HeightOneSpectrum R) :
    IsTopologicalRing (v.adicCompletionIntegers K) :=
  inferInstanceAs (IsTopologicalRing
    (Valued.v (R := v.adicCompletion K)).valuationSubring.toSubring)
namespace IsDedekindDomain.HeightOneSpectrum
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
@[simp]
lemma under_maximalIdeal_adicCompletionIntegers (v : HeightOneSpectrum R) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).under R = v.asIdeal := by
  ext x
  rw [Ideal.under_def, Ideal.mem_comap, ← valuation_lt_one_iff_mem (K := K)]
  
  
  refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
    (WithZero (Multiplicative ℤ))))).trans ?_
  rw [algebraMap_adicCompletionIntegers_apply, valuedAdicCompletion_eq_valuation']
theorem exists_span_algebraMap_adicCompletionIntegers_eq_maximalIdeal_pow
    (v : HeightOneSpectrum R) {r : R} (hr : r ≠ 0) :
    ∃ e : ℕ, Ideal.span {algebraMap R (v.adicCompletionIntegers K) r} =
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ e := by
  refine exists_maximalIdeal_pow_eq_of_principal _ (IsPrincipalIdealRing.principal _) _ ?_
  rw [Ne, Ideal.span_singleton_eq_bot,
    map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R (v.adicCompletionIntegers K))]
  exact hr
section SingleCompletion
variable (v : HeightOneSpectrum R)
theorem valued_algebraMap_eq_exp_neg_one_of_irreducible {π : v.adicCompletionIntegers K}
    (hπ : Irreducible π) :
    Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) π) = exp (-1) := by
  
  
  have hgen : IsLocalRing.maximalIdeal (Valued.v : Valuation (v.adicCompletion K)
      ℤᵐ⁰).valuationSubring = Ideal.span {π} := hπ.maximalIdeal_eq
  have huni := Valuation.isUniformizer_of_maximalIdeal_eq_span
    (v := (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)) hgen
  exact TauCeti.isUniformizer_adicCompletion_iff.mp huni
@[simp]
theorem mem_maximalIdeal_pow_iff {x : v.adicCompletionIntegers K} {n : ℕ} :
    x ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n ↔
      Valued.v (x : v.adicCompletion K) ≤ exp (-(n : ℤ)) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  have hint := Valuation.valuationSubring.integers (v := (Valued.v : Valuation
    (v.adicCompletion K) ℤᵐ⁰))
  have hπn : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) π) ^ n =
      exp (-(n : ℤ)) := by
    rw [v.valued_algebraMap_eq_exp_neg_one_of_irreducible hπ, ← exp_nsmul]
    simp
  rw [← hπn]
  exact Set.ext_iff.mp (hint.maximalIdeal_pow_eq_setOfPred_le_v_algebraMap_pow hπ n) x
theorem exists_ne_zero_mem_maximalIdeal_valued_lt {a b : v.adicCompletionIntegers K}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    ∃ s : v.adicCompletionIntegers K,
      s ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ∧ s ≠ 0 ∧
        Valued.v (s : v.adicCompletion K) < Valued.v (a : v.adicCompletion K) ∧
        Valued.v (s : v.adicCompletion K) < Valued.v (b : v.adicCompletion K) ∧
        Valued.v (s : v.adicCompletion K) < 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  have hπv : Valued.v (π : v.adicCompletion K) = exp (-1) := by
    rw [← Algebra.algebraMap_ofSubsemiring_apply
      (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ))).valuationSubring π]
    exact v.valued_algebraMap_eq_exp_neg_one_of_irreducible hπ
  have haval0 : Valued.v (a : v.adicCompletion K) ≠ 0 := by
    simp only [ne_eq, _root_.map_eq_zero, ZeroMemClass.coe_eq_zero]
    exact ha0
  have hbval0 : Valued.v (b : v.adicCompletion K) ≠ 0 := by
    simp only [ne_eq, _root_.map_eq_zero, ZeroMemClass.coe_eq_zero]
    exact hb0
  obtain ⟨n, hna, hnb⟩ := exists_exp_neg_natCast_lt_and_lt haval0 hbval0
  let s : v.adicCompletionIntegers K := π ^ (n + 1)
  have hsv : Valued.v (s : v.adicCompletion K) = exp (-((n + 1 : ℕ) : ℤ)) := by
    simp only [s]
    push_cast
    rw [map_pow, hπv, ← exp_nsmul, nsmul_eq_mul]
    congr 1
    omega
  have hsm : s ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) := by
    have h := v.mem_maximalIdeal_pow_iff (K := K) (x := s) (n := 1)
    rw [pow_one] at h
    apply h.mpr
    rw [hsv]
    exact exp_le_exp.mpr (by omega)
  have hs0 : s ≠ 0 := pow_ne_zero _ hπ.ne_zero
  refine ⟨s, hsm, hs0, ?_, ?_, ?_⟩
  · rw [hsv]
    exact (exp_lt_exp.mpr (by omega)).trans hna
  · rw [hsv]
    exact (exp_lt_exp.mpr (by omega)).trans hnb
  · rw [hsv, ← exp_zero, exp_lt_exp]
    omega
instance isTopologicalRing_adicCompletionIntegers :
    IsTopologicalRing (v.adicCompletionIntegers K) :=
  inferInstanceAs (IsTopologicalRing
    (Valued.v (R := v.adicCompletion K)).valuationSubring.toSubring)
theorem isOpen_setOf_valued_le {γ : ℤᵐ⁰} (hγ : γ ≠ 0) :
    IsOpen {z : v.adicCompletion K | Valued.v z ≤ γ} := by
  obtain ⟨z, hz⟩ := v.valuedAdicCompletion_surjective K γ
  have hr0 : Valued.v.restrict z ≠ 0 := by
    rw [ne_eq, Valuation.restrict_eq_zero_iff, hz]
    exact hγ
  have h : {y : v.adicCompletion K | Valued.v y ≤ γ} =
      {y : v.adicCompletion K | Valued.v.restrict y ≤ Valued.v.restrict z} := by
    ext y
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Valuation.restrict_le_iff, hz]
  rw [h]
  exact Valued.isOpen_closedBall _ hr0
theorem isOpen_maximalIdeal_pow_adicCompletionIntegers (n : ℕ) :
    IsOpen ((IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n :
      Ideal (v.adicCompletionIntegers K)) : Set (v.adicCompletionIntegers K)) := by
  have h : ((IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n :
        Ideal (v.adicCompletionIntegers K)) : Set (v.adicCompletionIntegers K)) =
      (fun x : v.adicCompletionIntegers K ↦ (x : v.adicCompletion K)) ⁻¹'
        {y : v.adicCompletion K | Valued.v y ≤ exp (-(n : ℤ))} :=
    Set.ext fun x ↦ v.mem_maximalIdeal_pow_iff (K := K)
  rw [h]
  exact (v.isOpen_setOf_valued_le (K := K) exp_ne_zero).preimage continuous_subtype_val
theorem exists_maximalIdeal_pow_subset_of_mem_nhds {s : Set (v.adicCompletionIntegers K)}
    (hs : s ∈ nhds 0) : ∃ n : ℕ, ((IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n :
      Ideal (v.adicCompletionIntegers K)) : Set (v.adicCompletionIntegers K)) ⊆ s := by
  obtain ⟨t, ht, hts⟩ := mem_nhds_subtype _ _ _ |>.mp hs
  rw [ZeroMemClass.coe_zero] at ht
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp ht
  obtain ⟨m, hm⟩ : ∃ m : ℤ, exp m < MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
    refine ⟨log (MonoidWithZeroHom.ValueGroup₀.embedding γ.1) - 1, ?_⟩
    conv_rhs => rw [← exp_log (MonoidWithZeroHom.ValueGroup₀.embedding_unit_ne_zero γ)]
    exact exp_lt_exp.mpr (by lia)
  refine ⟨(-m).toNat, fun x hx ↦ hts ?_⟩
  refine Set.mem_preimage.mpr (hγ ?_)
  have h1 := v.mem_maximalIdeal_pow_iff (K := K) |>.mp hx
  refine Set.mem_ofPred.mpr ((Valuation.restrict_lt_iff_lt_embedding (v := Valued.v)).mpr
    (h1.trans_lt ?_))
  calc exp (-(((-m).toNat : ℤ))) ≤ exp m := exp_le_exp.mpr (by lia)
    _ < _ := hm
theorem isAdic_maximalIdeal_adicCompletionIntegers :
    IsAdic (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) :=
  isAdic_iff.mpr ⟨isOpen_maximalIdeal_pow_adicCompletionIntegers (K := K) v,
    fun _ hs ↦ exists_maximalIdeal_pow_subset_of_mem_nhds (K := K) v hs⟩
instance isLinearTopology_adicCompletionIntegers :
    IsLinearTopology (v.adicCompletionIntegers K) (v.adicCompletionIntegers K) :=
  v.isAdic_maximalIdeal_adicCompletionIntegers (K := K) ▸ Ideal.isLinearTopology _
instance fact_isAdic_maximalIdeal_adicCompletionIntegers :
    Fact (IsAdic (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))) :=
  ⟨v.isAdic_maximalIdeal_adicCompletionIntegers⟩
instance completeSpace_adicCompletionIntegers : CompleteSpace (v.adicCompletionIntegers K) :=
  (Valued.isClosed_valuationSubring (v.adicCompletion K)).completeSpace_coe
instance isUniformAddGroup_adicCompletionIntegers :
    IsUniformAddGroup (v.adicCompletionIntegers K) :=
  ((Valued.v (R := v.adicCompletion K)).valuationSubring.toSubring.toAddSubgroup).isUniformAddGroup
instance isAdicComplete_adicCompletionIntegers :
    IsAdicComplete (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))
      (v.adicCompletionIntegers K) :=
  
  
  (IsAdic.isAdicComplete_iff (v.isAdic_maximalIdeal_adicCompletionIntegers (K := K))).mpr
    ⟨inferInstance, inferInstance⟩
theorem exists_valued_sub_le (x : v.adicCompletionIntegers K) (n : ℕ) :
    ∃ a : R, Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a) ≤
      exp (-(n : ℤ)) := by
  
  let U : Set (v.adicCompletionIntegers K) := (· - x) ⁻¹'
    ((IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n :
      Ideal (v.adicCompletionIntegers K)) : Set (v.adicCompletionIntegers K))
  have hU : IsOpen (((↑) : v.adicCompletionIntegers K → v.adicCompletion K) '' U) :=
    (Valued.isOpen_valuationSubring _).isOpenMap_subtype_val _
      ((v.isOpen_maximalIdeal_pow_adicCompletionIntegers n).preimage (continuous_sub_right x))
  
  obtain ⟨z, y, hy, hyz⟩ := (denseRange_algebraMap (K := K) v).exists_mem_open hU
    ⟨x, x, by simp [U], rfl⟩
  have hz : v.valuation K z ≤ 1 := by
    have hy1 : Valued.v (algebraMap K (v.adicCompletion K) z) ≤ 1 :=
      hyz ▸ (mem_adicCompletionIntegers R K v).mp y.2
    rwa [algebraMap_adicCompletion, Function.comp_apply, valuedAdicCompletion_eq_valuation'] at hy1
  
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hz (Units.mk0 (exp (-(n : ℤ))) exp_ne_zero)
  refine ⟨a, ?_⟩
  have hxy : Valued.v ((x : v.adicCompletion K) - y) ≤ exp (-(n : ℤ)) := by
    have hy' := (v.mem_maximalIdeal_pow_iff (K := K)).mp hy
    rwa [AddSubgroupClass.coe_sub, Valuation.map_sub_swap] at hy'
  have hza : Valued.v ((y : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a) ≤
      exp (-(n : ℤ)) := by
    rw [hyz, IsScalarTower.algebraMap_apply R K (v.adicCompletion K), ← map_sub,
      algebraMap_adicCompletion, Function.comp_apply, valuedAdicCompletion_eq_valuation',
      Algebra.algebraMap_self, RingHom.id_apply, Valuation.map_sub_swap]
    exact ha.le
  rw [← sub_add_sub_cancel _ (y : v.adicCompletion K)]
  exact Valuation.map_add_le _ hxy hza
noncomputable def residueFieldEquivAdicCompletionIntegers :
    (R ⧸ v.asIdeal) ≃+*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := by
  refine RingEquiv.ofBijective (Ideal.quotientMap (IsLocalRing.maximalIdeal _)
    (algebraMap R (v.adicCompletionIntegers K))
    (le_of_eq (v.under_maximalIdeal_adicCompletionIntegers (K := K)).symm)) ⟨?_, ?_⟩
  · exact Ideal.quotientMap_injective'
      (le_of_eq (v.under_maximalIdeal_adicCompletionIntegers (K := K)))
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := v.exists_valued_sub_le (K := K) x 1
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk]
    refine Ideal.Quotient.eq.mpr ?_
    refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
      ℤᵐ⁰))).mpr ?_
    push_cast [IsScalarTower.algebraMap_apply R (v.adicCompletionIntegers K)
      (v.adicCompletion K)]
    rw [Valuation.map_sub_swap]
    exact ha.trans_lt (by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by norm_num))
instance finite_residueField_adicCompletionIntegers [Finite (R ⧸ v.asIdeal)] :
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
  Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
end SingleCompletion
end IsDedekindDomain.HeightOneSpectrum
namespace TauCeti

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]
end TauCeti
end
end

-- TauCeti.GroupTheory.Index.Basic
section
namespace Subgroup
universe u
section
end
end Subgroup
namespace MonoidHom
universe u v w
variable {A : Type u} {B : Type v} {C : Type w} [Group A] [Group B] [Group C]
end MonoidHom
namespace Subgroup
variable {G : Type*} [Group G] {Γ : Subgroup G} {a : G}
theorem relIndex_sup_of_le_normalizer {H N : Subgroup G} (hH : H ≤ normalizer N) :
    H.relIndex (H ⊔ N) = H.relIndex N := by
  
  have hle : N ≤ H ⊔ N := le_sup_right
  have key (x y : N) : QuotientGroup.leftRel (H.subgroupOf N) x y ↔
      QuotientGroup.leftRel (H.subgroupOf (H ⊔ N)) (inclusion hle x) (inclusion hle y) := by
    simp [QuotientGroup.leftRel_apply, mem_subgroupOf]
  refine (Nat.card_congr (Equiv.ofBijective
    (Quotient.map' (inclusion hle) fun x y ↦ (key x y).1) ⟨?_, ?_⟩)).symm
  · refine Quotient.ind' fun x ↦ Quotient.ind' fun y h ↦ ?_
    exact Quotient.sound' ((key x y).2 (Quotient.exact' h))
  · 
    rintro ⟨g, hg⟩
    rw [← SetLike.mem_coe, coe_mul_of_left_le_normalizer_right H N hH] at hg
    obtain ⟨h, hh, n, hn, rfl⟩ := hg
    refine ⟨Quotient.mk'' ⟨h * n * h⁻¹, (mem_normalizer_iff.1 (hH hh) n).1 hn⟩,
      Quotient.sound' ?_⟩
    rw [QuotientGroup.leftRel_apply, mem_subgroupOf]
    simpa [mul_assoc] using hh
end Subgroup
namespace TauCeti
end TauCeti
end

-- TauCeti.RingTheory.Valuation.Discrete.Order
section
open scoped WithZero
open MonoidWithZeroHom
namespace Valuation
section Ring
variable {F : Type*} [Ring F]
noncomputable def ord (v : _root_.Valuation F ℤᵐ⁰) (f : F) : ℤ :=
  -WithZero.log (v f)
theorem ord_def  (v : _root_.Valuation F ℤᵐ⁰) (f : F) : ord v f = -WithZero.log (v f) :=
  (rfl)
theorem ord_eq_zero_of_map_eq_zero (v : _root_.Valuation F ℤᵐ⁰) {f : F} (hf : v f = 0) :
    ord v f = 0 := by
  simp [ord_def, hf]
@[simp]
theorem ord_zero (v : _root_.Valuation F ℤᵐ⁰) : ord v 0 = 0 :=
  ord_eq_zero_of_map_eq_zero v (map_zero v)
theorem ord_surjective (v : _root_.Valuation F ℤᵐ⁰) (hv : Function.Surjective v) :
    Function.Surjective (ord v) := fun n => by
  obtain ⟨f, hf⟩ := hv (WithZero.exp (-n))
  exact ⟨f, by simp [ord_def, hf]⟩
theorem valueGroup_eq_top_of_surjective (v : _root_.Valuation F ℤᵐ⁰)
    (hv : Function.Surjective v) : v.valueGroup = ⊤ :=
  (Subgroup.eq_top_iff' _).mpr fun γ => mem_valueGroup _ (hv γ)
theorem nontrivial_valueGroup_of_surjective (v : _root_.Valuation F ℤᵐ⁰)
    (hv : Function.Surjective v) : Nontrivial v.valueGroup := by
  rw [valueGroup_eq_top_of_surjective v hv]
  exact (Subgroup.topEquiv (G := ℤᵐ⁰ˣ)).toEquiv.nontrivial
theorem valuation_eq_exp_neg_ord (v : _root_.Valuation F ℤᵐ⁰) {f : F} (hf : v f ≠ 0) :
    v f = WithZero.exp (-ord v f) := by
  rw [ord_def, neg_neg, WithZero.exp_log hf]
theorem ord_eq_iff_valuation_eq_exp_neg (v : _root_.Valuation F ℤᵐ⁰) {f : F}
    (hf : v f ≠ 0) {n : ℤ} : ord v f = n ↔ v f = WithZero.exp (-n) := by
  rw [valuation_eq_exp_neg_ord v hf, WithZero.exp_inj, neg_inj]
theorem ord_mul (v : _root_.Valuation F ℤᵐ⁰) {f g : F} (hf : v f ≠ 0) (hg : v g ≠ 0) :
    ord v (f * g) = ord v f + ord v g := by
  rw [ord_def, ord_def, ord_def, map_mul, WithZero.log_mul hf hg]
  ring
theorem IsEquiv.ord_nonneg_iff {v w : _root_.Valuation F ℤᵐ⁰} (h : v.IsEquiv w)
    (f : F) : 0 ≤ ord v f ↔ 0 ≤ ord w f := by
  rcases eq_or_ne (v f) 0 with hf | hf
  · simp [ord_def, hf, h.eq_zero.mp hf]
  have hw : w f ≠ 0 := h.eq_zero.ne.mp hf
  simp only [ord_def, neg_nonneg, WithZero.log_le_iff_le_exp hf,
    WithZero.log_le_iff_le_exp hw, WithZero.exp_zero]
  exact h.le_one_iff_le_one
theorem IsEquiv.ord_eq_zero_iff {v w : _root_.Valuation F ℤᵐ⁰} (h : v.IsEquiv w)
    (f : F) : ord v f = 0 ↔ ord w f = 0 := by
  rcases eq_or_ne (v f) 0 with hf | hf
  · simp [ord_def, hf, h.eq_zero.mp hf]
  have hw : w f ≠ 0 := h.eq_zero.ne.mp hf
  simpa only [ord_eq_iff_valuation_eq_exp_neg v hf,
    ord_eq_iff_valuation_eq_exp_neg w hw, neg_zero, WithZero.exp_zero]
    using h.eq_one_iff_eq_one
end Ring
section CommRing
variable {F : Type*} [CommRing F]
end CommRing
section DivisionRing
variable {F : Type*} [DivisionRing F]
@[simp]
theorem ord_inv (v : _root_.Valuation F ℤᵐ⁰) (f : F) : ord v f⁻¹ = -ord v f := by
  simp [ord_def, map_inv₀, WithZero.log_inv]
@[simp]
theorem ord_zpow (v : _root_.Valuation F ℤᵐ⁰) (f : F) (n : ℤ) :
    ord v (f ^ n) = n * ord v f := by
  simp [ord_def, map_zpow₀, WithZero.log_zpow, mul_neg]
theorem ord_div (v : _root_.Valuation F ℤᵐ⁰) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    ord v (f / g) = ord v f - ord v g := by
  rw [div_eq_mul_inv, ord_mul v (v.ne_zero_iff.mpr hf) (v.ne_zero_iff.mpr (inv_ne_zero hg)),
    ord_inv, sub_eq_add_neg]
theorem ord_div_zpow (v : _root_.Valuation F ℤᵐ⁰) {f t : F} (hf : f ≠ 0) (ht : t ≠ 0)
    (n : ℤ) : ord v (f / t ^ n) = ord v f - n * ord v t := by
  rw [ord_div v hf (zpow_ne_zero _ ht), ord_zpow]
theorem eq_of_isEquiv_of_surjective {v w : _root_.Valuation F ℤᵐ⁰}
    (hv : Function.Surjective v) (hw : Function.Surjective w) (h : v.IsEquiv w) : v = w := by
  have hmem := h.ord_nonneg_iff
  have hzero := h.ord_eq_zero_iff
  
  obtain ⟨t, ht⟩ := ord_surjective v hv 1
  obtain ⟨s, hs⟩ := ord_surjective w hw 1
  have ht0 : t ≠ 0 := fun h' => by simp [h'] at ht
  have hs0 : s ≠ 0 := fun h' => by simp [h'] at hs
  have htW : 1 ≤ ord w t := by
    have h₁ := (hmem t).mp (by omega)
    have h₂ := (hzero t).not.mp (by omega)
    omega
  have hsV : 1 ≤ ord v s := by
    have h₁ := (hmem s).mpr (by omega)
    have h₂ := (hzero s).not.mpr (by omega)
    omega
  
  
  have hone : ord w t = 1 := by
    have hst : ord v (s / t ^ ord v s) = 0 := by
      rw [ord_div_zpow v hs0 ht0, ht]
      ring
    have hW := (hzero _).mp hst
    rw [ord_div_zpow w hs0 ht0, hs] at hW
    nlinarith [htW, hsV]
  
  
  refine _root_.Valuation.ext fun f => ?_
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have key : ord w f = ord v f := by
    have h₀ : ord v (f / t ^ ord v f) = 0 := by
      rw [ord_div_zpow v hf ht0, ht]
      ring
    have hW := (hzero _).mp h₀
    rw [ord_div_zpow w hf ht0, hone] at hW
    omega
  rw [valuation_eq_exp_neg_ord v (v.ne_zero_iff.mpr hf),
    valuation_eq_exp_neg_ord w (w.ne_zero_iff.mpr hf), key]
end DivisionRing
section Field
variable {F : Type*} [Field F]
theorem mem_valuationSubring_iff_ord_nonneg (v : _root_.Valuation F ℤᵐ⁰) {f : F} :
    f ∈ v.valuationSubring ↔ 0 ≤ ord v f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · rw [_root_.Valuation.mem_valuationSubring_iff,
      valuation_eq_exp_neg_ord v (v.ne_zero_iff.mpr hf), ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
theorem valuationSubring_isDiscreteValuationRing_of_surjective
    (v : _root_.Valuation F ℤᵐ⁰) (hv : Function.Surjective v) :
    IsDiscreteValuationRing v.valuationSubring := by
  letI : Nontrivial (MonoidWithZeroHom.valueGroup (.ofClass v)) := nontrivial_valueGroup_of_surjective v hv
  exact _root_.Valuation.valuationSubring_isDiscreteValuationRing v
end Field
end Valuation
end

-- TauCeti.NumberTheory.LocalField.NormalizedValuation
section
section
open ValuativeRel IsNonarchimedeanLocalField
open scoped WithZero
namespace TauCeti
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable (K) in
def normalizedValuation : Kˣ →* Multiplicative ℤ :=
  invMonoidHom.comp
    ((((Units.mapEquiv (valueGroupWithZeroIsoInt K).toMulEquiv).trans
      WithZero.unitsWithZeroEquiv).toMonoidHom).comp
        (Units.map (valuation K).toMonoidWithZeroHom.toMonoidHom))
variable (K) in
def normalizedValuationWithZero : K →*₀ ℤᵐ⁰ :=
  invMonoidWithZeroHom.comp
    ((valueGroupWithZeroIsoInt K).toMonoidWithZeroHom.comp
      (valuation K).toMonoidWithZeroHom)
private noncomputable def intValuation : Valuation K ℤᵐ⁰ :=
  (valuation K).map (valueGroupWithZeroIsoInt K).toMonoidWithZeroHom (valueGroupWithZeroIsoInt K).toOrderIso.monotone
private theorem intValuation_surjective : Function.Surjective (intValuation (K := K)) := by
  intro z
  obtain ⟨x, hx⟩ := ValuativeRel.valuation_surjective ((valueGroupWithZeroIsoInt K).symm z)
  refine ⟨x, ?_⟩
  simp [intValuation, hx]
private theorem intValuation_valuationSubring :
    (intValuation (K := K)).valuationSubring.toSubring = 𝒪[K] := by
  ext x
  
  
  change valueGroupWithZeroIsoInt K (valuation K x) ≤ 1 ↔ valuation K x ≤ 1
  simpa only [map_one] using
    (OrderIsoClass.map_le_map_iff (valueGroupWithZeroIsoInt K)
      (a := valuation K x) (b := 1))
private theorem intValuation_eq_maximalIdeal_valuation :
    intValuation (K := K) = (IsDiscreteValuationRing.maximalIdeal 𝒪[K]).valuation K := by
  have hv : Function.Surjective (intValuation (K := K)) := intValuation_surjective
  have : IsDiscreteValuationRing (intValuation (K := K)).valuationSubring :=
    Valuation.valuationSubring_isDiscreteValuationRing_of_surjective _ hv
  
  
  refine Valuation.eq_of_isEquiv_of_surjective hv
    (IsDedekindDomain.HeightOneSpectrum.valuation_surjective K _)
    ((Valuation.isEquiv_iff_valuationSubring ..).mpr ?_)
  refine ValuationSubring.eq_of_le_of_ne_top
    (A := (intValuation (K := K)).valuationSubring) ?_ ?_
  · intro x hx
    have hx' : x ∈ 𝒪[K] := by rwa [← intValuation_valuationSubring]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one
      (IsDiscreteValuationRing.maximalIdeal 𝒪[K]) (K := K) (⟨x, hx'⟩ : 𝒪[K])
  · simp only [ne_eq, Valuation.valuationSubring_eq_top_iff, not_not]
    infer_instance
@[simp]
theorem normalizedValuationWithZero_coe (x : Kˣ) :
    normalizedValuationWithZero K (x : K) = (normalizedValuation K x : ℤᵐ⁰) := by
  simp [normalizedValuationWithZero, normalizedValuation, invMonoidWithZeroHom]
theorem normalizedValuationWithZero_eq_ordFrac :
    normalizedValuationWithZero K = Ring.ordFrac 𝒪[K] := by
  ext x
  rw [Ring.ordFrac_eq_valuation_inv, ← intValuation_eq_maximalIdeal_valuation]
  simp [normalizedValuationWithZero, intValuation, invMonoidWithZeroHom]
theorem toAdd_normalizedValuation_eq_neg_log (x : Kˣ) :
    (normalizedValuation K x).toAdd
      = -WithZero.log (valueGroupWithZeroIsoInt K (valuation K (x : K))) := by
  simp [normalizedValuation, ← WithZero.toAdd_unzero_eq_log]
private theorem toAdd_normalizedValuation_eq_ord (x : Kˣ) :
    (normalizedValuation K x).toAdd = Valuation.ord (intValuation (K := K)) (x : K) := by
  rw [toAdd_normalizedValuation_eq_neg_log, Valuation.ord_def]
  
  
  rfl
private theorem valueGroupWithZeroIsoInt_valuation_ne_zero (x : Kˣ) :
    valueGroupWithZeroIsoInt K (valuation K (x : K)) ≠ 0 := by
  simp
@[simp]
theorem normalizedValuation_eq_one_iff (x : Kˣ) :
    normalizedValuation K x = 1 ↔ valuation K (x : K) = 1 := by
  rw [← toAdd_eq_zero, toAdd_normalizedValuation_eq_ord,
    Valuation.ord_eq_iff_valuation_eq_exp_neg (intValuation (K := K))
      ((intValuation (K := K)).ne_zero_iff.mpr x.ne_zero)]
  simp [intValuation]
theorem normalizedValuation_eq_one_of_isOfFinOrder {x : Kˣ} (hx : IsOfFinOrder x) :
    normalizedValuation K x = 1 :=
  ((normalizedValuation K).isOfFinOrder hx).eq_one'
@[simp]
theorem normalizedValuation_neg (x : Kˣ) :
    normalizedValuation K (-x) = normalizedValuation K x := by
  rw [← neg_one_mul, map_mul, normalizedValuation_eq_one_of_isOfFinOrder
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by simp⟩), one_mul]
theorem even_toAdd_normalizedValuation_of_isSquare {a : Kˣ} (ha : IsSquare a) :
    Even (normalizedValuation K a).toAdd :=
  even_toAdd_iff.mpr (ha.map (normalizedValuation K))
theorem toAdd_normalizedValuation_le_iff_valuation_le (x y : Kˣ) :
    (normalizedValuation K x).toAdd ≤ (normalizedValuation K y).toAdd
      ↔ valuation K (y : K) ≤ valuation K (x : K) := by
  rw [toAdd_normalizedValuation_eq_neg_log, toAdd_normalizedValuation_eq_neg_log,
    neg_le_neg_iff,
    WithZero.log_le_log (valueGroupWithZeroIsoInt_valuation_ne_zero y)
      (valueGroupWithZeroIsoInt_valuation_ne_zero x),
    OrderIsoClass.map_le_map_iff]
theorem toAdd_normalizedValuation_eq_iff_valuation_eq (x y : Kˣ) :
    (normalizedValuation K x).toAdd = (normalizedValuation K y).toAdd
      ↔ valuation K (x : K) = valuation K (y : K) := by
  rw [le_antisymm_iff, le_antisymm_iff (a := valuation K (x : K)),
    toAdd_normalizedValuation_le_iff_valuation_le,
    toAdd_normalizedValuation_le_iff_valuation_le, and_comm]
theorem normalizedValuation_zpow_of_eq_ofAdd_one {ϖ : Kˣ}
    (hϖ : normalizedValuation K ϖ = .ofAdd 1) (n : ℤ) :
    normalizedValuation K (ϖ ^ n) = .ofAdd n := by
  rw [map_zpow, hϖ, ← ofAdd_zsmul, smul_eq_mul, mul_one]
theorem le_toAdd_normalizedValuation_iff_valuation_le_zpow {ϖ : Kˣ}
    (hϖ : normalizedValuation K ϖ = .ofAdd 1) (n : ℤ) (x : Kˣ) :
    n ≤ (normalizedValuation K x).toAdd ↔ valuation K (x : K) ≤ valuation K (ϖ : K) ^ n :=
  calc n ≤ (normalizedValuation K x).toAdd
      ↔ (normalizedValuation K (ϖ ^ n)).toAdd ≤ (normalizedValuation K x).toAdd := by
        rw [normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd]
    _ ↔ valuation K (x : K) ≤ valuation K ((ϖ ^ n : Kˣ) : K) :=
        toAdd_normalizedValuation_le_iff_valuation_le _ _
    _ ↔ valuation K (x : K) ≤ valuation K (ϖ : K) ^ n := by
        rw [Units.val_zpow_eq_zpow_val, map_zpow₀]
theorem toAdd_normalizedValuation_le_iff_valuation_zpow_le {ϖ : Kˣ}
    (hϖ : normalizedValuation K ϖ = .ofAdd 1) (n : ℤ) (x : Kˣ) :
    (normalizedValuation K x).toAdd ≤ n ↔ valuation K (ϖ : K) ^ n ≤ valuation K (x : K) :=
  calc (normalizedValuation K x).toAdd ≤ n
      ↔ (normalizedValuation K x).toAdd ≤ (normalizedValuation K (ϖ ^ n)).toAdd := by
        rw [normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd]
    _ ↔ valuation K ((ϖ ^ n : Kˣ) : K) ≤ valuation K (x : K) :=
        toAdd_normalizedValuation_le_iff_valuation_le _ _
    _ ↔ valuation K (ϖ : K) ^ n ≤ valuation K (x : K) := by
        rw [Units.val_zpow_eq_zpow_val, map_zpow₀]
theorem toAdd_normalizedValuation_eq_iff_valuation_eq_zpow {ϖ : Kˣ}
    (hϖ : normalizedValuation K ϖ = .ofAdd 1) (n : ℤ) (x : Kˣ) :
    (normalizedValuation K x).toAdd = n ↔ valuation K (x : K) = valuation K (ϖ : K) ^ n := by
  rw [le_antisymm_iff, le_antisymm_iff (a := valuation K (x : K)),
    toAdd_normalizedValuation_le_iff_valuation_zpow_le hϖ,
    le_toAdd_normalizedValuation_iff_valuation_le_zpow hϖ, and_comm]
theorem mem_integer_iff_toAdd_normalizedValuation_nonneg (x : Kˣ) :
    (x : K) ∈ 𝒪[K] ↔ 0 ≤ (normalizedValuation K x).toAdd := by
  rw [Valuation.mem_integer_iff, toAdd_normalizedValuation_eq_ord]
  
  
  rw [show valuation K (x : K) ≤ 1 ↔
      valueGroupWithZeroIsoInt K (valuation K (x : K)) ≤ valueGroupWithZeroIsoInt K 1 from
    (OrderIsoClass.map_le_map_iff (valueGroupWithZeroIsoInt K) :
      valueGroupWithZeroIsoInt K (valuation K (x : K)) ≤ valueGroupWithZeroIsoInt K 1 ↔
        valuation K (x : K) ≤ 1).symm]
  simp only [map_one]
  
  
  change intValuation (K := K) (x : K) ≤ 1 ↔
    0 ≤ Valuation.ord (intValuation (K := K)) (x : K)
  exact Valuation.mem_valuationSubring_iff_ord_nonneg (intValuation (K := K))
theorem normalizedValuation_surjective : Function.Surjective (normalizedValuation K) := by
  intro n
  obtain ⟨x, hx⟩ := Valuation.ord_surjective (intValuation (K := K))
    intValuation_surjective n.toAdd
  rcases eq_or_ne x 0 with rfl | hx0
  · have hn : n = 1 := by
      apply Multiplicative.toAdd.injective
      simpa using hx.symm
    exact ⟨1, by simp [hn]⟩
  · refine ⟨Units.mk0 x hx0, ?_⟩
    apply Multiplicative.toAdd.injective
    simpa [toAdd_normalizedValuation_eq_ord] using hx
variable (K) in
def normalizedValuationMod (n : ℕ) : Additive Kˣ →+ ZMod n :=
  (Int.castAddHom (ZMod n)).comp (normalizedValuation K).toAdditiveLeft
@[simp]
theorem normalizedValuationMod_ofMul (n : ℕ) (a : Kˣ) :
    normalizedValuationMod K n (Additive.ofMul a) =
      ((normalizedValuation K a).toAdd : ZMod n) := by
  simp [normalizedValuationMod]
theorem normalizedValuationMod_surjective (n : ℕ) :
    Function.Surjective (normalizedValuationMod K n) := by
  intro m
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective m
  obtain ⟨a, ha⟩ := normalizedValuation_surjective (K := K) (Multiplicative.ofAdd k)
  exact ⟨Additive.ofMul a, by rw [normalizedValuationMod_ofMul, ha, toAdd_ofAdd]⟩
theorem isUnit_iff_normalizedValuationWithZero_eq_one {u : 𝒪[K]} :
    IsUnit u ↔ normalizedValuationWithZero K (u : K) = 1 := by
  rw [normalizedValuationWithZero_eq_ordFrac]
  exact Ring.isUnit_iff_ordFrac_one_of_isDiscreteValuationRing (K := K)
@[simp]
theorem normalizedValuation_irreducible {π : 𝒪[K]} (hπ : Irreducible π) :
    normalizedValuation K
      (Units.mk0 (π : K) (fun h => hπ.ne_zero (Subtype.ext h))) = Multiplicative.ofAdd 1 := by
  have h : normalizedValuationWithZero K (π : K) = WithZero.exp 1 := by
    rw [normalizedValuationWithZero_eq_ordFrac]
    exact Ring.ordFrac_irreducible (K := K) hπ
  
  
  rw [show (π : K) = ((Units.mk0 (π : K) (fun h => hπ.ne_zero (Subtype.ext h)) : Kˣ) : K) from rfl,
    normalizedValuationWithZero_coe, WithZero.exp_eq_coe_ofAdd] at h
  exact_mod_cast h
section NormalizedAbsoluteValue
open scoped NNRat
end NormalizedAbsoluteValue
end TauCeti
end
end

-- TauCeti.NumberTheory.LocalField.Uniformizer
section
section
open Set
open scoped WithZero Pointwise
open ValuativeRel IsNonarchimedeanLocalField
namespace TauCeti
variable {K : Type*} [Field K] [ValuativeRel K]
theorem irreducible_of_valuation_eq {ϖ c : 𝒪[K]} (hϖ : Irreducible ϖ)
    (h : valuation K (c : K) = valuation K (ϖ : K)) : Irreducible c :=
  have hv := Valuation.integer.integers (valuation K)
  (associated_of_dvd_dvd (hv.dvd_iff_le.2 h.le) (hv.dvd_iff_le.2 h.ge)).irreducible hϖ
section LocalField
variable [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (K) in
def IsUniformizer (π : Kˣ) : Prop :=
  normalizedValuation K π = Multiplicative.ofAdd 1
@[simp]
theorem isUniformizer_def (π : Kˣ) :
    IsUniformizer (K := K) π ↔ normalizedValuation K π = Multiplicative.ofAdd 1 := by
  rfl
variable (K) in
theorem isUniformizer_iff_exists_irreducible (π : Kˣ) :
    IsUniformizer (K := K) π ↔ ∃ ϖ : 𝒪[K], Irreducible ϖ ∧ (ϖ : K) = (π : K) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (𝒪[K])
  have hϖval : Ring.ordFrac 𝒪[K] (ϖ : K) = WithZero.exp 1 := by
    exact Ring.ordFrac_irreducible hϖ
  constructor
  · intro hπ
    have hπval : Ring.ordFrac 𝒪[K] (π : K) = WithZero.exp 1 := by
      rw [← normalizedValuationWithZero_eq_ordFrac, normalizedValuationWithZero_coe, hπ]
      simp only [WithZero.exp_eq_coe_ofAdd]
    obtain ⟨u, hu⟩ := Ring.associated_of_ordFrac_eq (R := 𝒪[K]) (π : K) (ϖ : K)
      (hπval.trans hϖval.symm)
    let ϖ' : 𝒪[K] := (↑(u⁻¹) : 𝒪[K]) * ϖ
    have hϖ' : Irreducible ϖ' := by
      have huassoc : Associated ϖ ϖ' := ⟨u⁻¹, by simp [ϖ', mul_comm]⟩
      exact huassoc.irreducible hϖ
    refine ⟨ϖ', hϖ', ?_⟩
    have hu_cancel :
        ((↑(u⁻¹) : 𝒪[K]) : K) * ((u : K) * (π : K)) = (π : K) := by
      rw [← mul_assoc]
      have hu_inv :
        ((↑(u⁻¹) : 𝒪[K]) : K) * ((u : 𝒪[K]) : K) = 1 := by
        have hu_inv' := congrArg (fun x : 𝒪[K] => (x : K)) (Units.inv_mul u)
        simpa only [Subring.coe_mul, Subring.coe_one] using hu_inv'
      rw [hu_inv, one_mul]
    dsimp only [ϖ']
    rw [Subring.coe_mul, ← hu, Units.smul_def]
    have hu_coe : algebraMap 𝒪[K] K (u : 𝒪[K]) = (u : K) := by rfl
    simpa only [Algebra.smul_def, hu_coe] using hu_cancel
  · rintro ⟨ϖ, hϖ, hϖπ⟩
    have hπϖ : π = Units.mk0 (ϖ : K) (fun h => hϖ.ne_zero (Subtype.ext h)) := by
      apply Units.ext
      exact hϖπ.symm
    rw [isUniformizer_def, hπϖ, normalizedValuation_irreducible hϖ]
variable (K) in
theorem exists_isUniformizer : ∃ π : Kˣ, IsUniformizer (K := K) π := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (𝒪[K])
  refine ⟨Units.mk0 (ϖ : K) (fun h => hϖ.ne_zero (Subtype.ext h)), ?_⟩
  exact (isUniformizer_iff_exists_irreducible K _).2 ⟨ϖ, hϖ, rfl⟩
end LocalField
section DiscreteValuationRing
variable [IsDiscreteValuationRing 𝒪[K]]
end DiscreteValuationRing
end TauCeti
end
end

-- TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
section
section
open Filter Topology ValuativeRel IsLocalRing IsNonarchimedeanLocalField
namespace TauCeti
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable (K) in
def unitFiltration (i : ℕ) : Subgroup Kˣ :=
  ((Units.map (Ideal.Quotient.mk (𝓂[K] ^ i)).toMonoidHom).ker).map
    (Units.map (Subring.subtype 𝒪[K]).toMonoidHom)
theorem mem_unitFiltration_iff_exists {i : ℕ} {x : Kˣ} :
    x ∈ unitFiltration K i ↔
      ∃ u : 𝒪[K]ˣ, (u : 𝒪[K]) - 1 ∈ 𝓂[K] ^ i ∧ ((u : 𝒪[K]) : K) = (x : K) := by
  simp only [unitFiltration, Subgroup.mem_map, MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, Units.val_one]
  refine exists_congr fun u => and_congr ?_ Iff.rfl
  change Ideal.Quotient.mk (𝓂[K] ^ i) (u : 𝒪[K]) = 1 ↔ _
  rw [← (Ideal.Quotient.mk (𝓂[K] ^ i)).map_one, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
theorem mem_unitFiltration_succ_congr (i : ℕ) (u : 𝒪[K]ˣ) :
    Units.map (Subring.subtype 𝒪[K]).toMonoidHom u ∈ unitFiltration K (i + 1) ↔
      (u : 𝒪[K]) - 1 ∈ 𝓂[K] ^ (i + 1) := by
  rw [mem_unitFiltration_iff_exists]
  refine ⟨?_, fun h ↦ ⟨u, h, rfl⟩⟩
  rintro ⟨w, hw, hwu⟩
  rwa [Units.ext (Subtype.coe_injective hwu : (w : 𝒪[K]) = (u : 𝒪[K]))] at hw
theorem mem_unitFiltration_zero (x : Kˣ) :
    x ∈ unitFiltration K 0 ↔ valuation K (x : K) = 1 := by
  rw [mem_unitFiltration_iff_exists]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨u, -, hu⟩
    rw [← hu]
    exact (Valuation.integer.integers (valuation K)).valuation_unit u
  · have hx' : (x : K) ∈ 𝒪[K] := (Valuation.mem_integer_iff (valuation K) (x : K)).mpr hx.le
    have hu : IsUnit (⟨(x : K), hx'⟩ : 𝒪[K]) :=
      (Valuation.integer.integers (valuation K)).isUnit_of_one' hx
    exact ⟨hu.unit, by simp, by rw [hu.unit_spec]⟩
@[simp]
theorem unitFiltration_zero :
    unitFiltration K 0 = (valuation K).valuationSubring.unitGroup :=
  Subgroup.ext fun x ↦ (mem_unitFiltration_zero x).trans
    (Valuation.mem_unitGroup_iff (v := valuation K) (x := x)).symm
theorem mem_unitFiltration_iff_valuation_le {i : ℕ} {x : Kˣ} {π : 𝒪[K]} (hπ : Irreducible π) :
    x ∈ unitFiltration K i ↔
      valuation K (x : K) = 1 ∧ valuation K ((x : K) - 1) ≤ valuation K (π : K) ^ i := by
  have hmem : ∀ y : 𝒪[K], y ∈ 𝓂[K] ^ i ↔ valuation K (y : K) ≤ valuation K (π : K) ^ i :=
    fun y ↦ Set.ext_iff.mp (hπ.maximalIdeal_pow_eq_setOfPred_le_v_coe_pow (valuation K) i) y
  rw [mem_unitFiltration_iff_exists]
  constructor
  · rintro ⟨u, hu, hux⟩
    rw [← hux]
    exact ⟨(Valuation.integer.integers (valuation K)).valuation_unit u,
      by simpa using (hmem _).mp hu⟩
  · rintro ⟨hx, hx1⟩
    have hx' : (x : K) ∈ 𝒪[K] := (Valuation.mem_integer_iff (valuation K) (x : K)).mpr hx.le
    have hu : IsUnit (⟨(x : K), hx'⟩ : 𝒪[K]) :=
      (Valuation.integer.integers (valuation K)).isUnit_of_one' hx
    refine ⟨hu.unit, (hmem _).mpr ?_, by rw [hu.unit_spec]⟩
    simpa [hu.unit_spec] using hx1
theorem mem_unitFiltration_succ_valuation (i : ℕ) (x : Kˣ) (π : 𝒪[K]) (hπ : Irreducible π) :
    x ∈ unitFiltration K (i + 1) ↔
      valuation K ((x : K) - 1) ≤ valuation K ((π : K) ^ (i + 1)) := by
  have hπ1 : valuation K (π : K) ^ (i + 1) < 1 :=
    pow_lt_one₀ zero_le (Valuation.integer.v_irreducible_lt_one (v := valuation K) hπ)
      i.succ_ne_zero
  rw [mem_unitFiltration_iff_valuation_le hπ, map_pow, and_iff_right_iff_imp]
  intro hx1
  have h : valuation K ((x : K) - 1 + 1) = 1 := by
    rw [add_comm]
    exact (valuation K).map_one_add_of_lt (hx1.trans_lt hπ1)
  simpa using h
theorem mem_unitFiltration_iff_valuation_sub_one_le {i : ℕ} (hi : i ≠ 0) {π : 𝒪[K]}
    (hπ : Irreducible π) {x : Kˣ} :
    x ∈ unitFiltration K i ↔ valuation K ((x : K) - 1) ≤ valuation K (π : K) ^ i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  rw [mem_unitFiltration_succ_valuation j x π hπ, map_pow]
@[simp]
theorem unitFiltration_one :
    unitFiltration K 1 = (valuation K).valuationSubring.principalUnitGroup := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[K])
  
  
  have hdvd : ∀ y : K, valuation K y ≤ valuation K (π : K) ↔ valuation K y < 1 := by
    refine fun y ↦ ⟨fun h ↦
      h.trans_lt (Valuation.integer.v_irreducible_lt_one (v := valuation K) hπ), fun h ↦ ?_⟩
    have hy : y ∈ 𝒪[K] := (Valuation.mem_integer_iff (valuation K) y).mpr h.le
    have hmem : (⟨y, hy⟩ : 𝒪[K]) ∈ 𝓂[K] := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr h
    have hset := Set.ext_iff.mp (hπ.maximalIdeal_eq_setOfPred_le_v_coe (valuation K)) ⟨y, hy⟩
    simpa using hset.mp hmem
  refine Subgroup.ext fun x ↦ ?_
  rw [mem_unitFiltration_succ_valuation 0 x π hπ, ValuationSubring.mem_principalUnitGroup_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring (valuation K)).lt_one_iff_lt_one, zero_add,
    pow_one]
  exact hdvd _
abbrev UnitFiltrationGraded (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (i : ℕ) :=
  unitFiltration K i ⧸ (unitFiltration K (i + 1)).subgroupOf (unitFiltration K i)
noncomputable def unitFiltrationGradedZeroEquivResidueFieldUnits :
    UnitFiltrationGraded K 0 ≃* (𝓀[K])ˣ :=
  (QuotientGroup.equivQuotientSubgroupOfOfEq
      (unitFiltration_one (K := K)) (unitFiltration_zero (K := K))).trans
    (valuation K).valuationSubring.unitsModPrincipalUnitsEquivResidueFieldUnits
@[simp]
theorem unitFiltrationGradedZeroEquivResidueFieldUnits_mk (x : unitFiltration K 0) :
    unitFiltrationGradedZeroEquivResidueFieldUnits (K := K) (QuotientGroup.mk x) =
      (valuation K).valuationSubring.unitGroupToResidueFieldUnits
        ⟨(x : Kˣ), (unitFiltration_zero (K := K)).le x.prop⟩ := by
  have htransport :
      QuotientGroup.equivQuotientSubgroupOfOfEq
          (unitFiltration_one (K := K)) (unitFiltration_zero (K := K))
          (QuotientGroup.mk x) =
        QuotientGroup.mk
          (⟨(x : Kˣ), (unitFiltration_zero (K := K)).le x.prop⟩ :
            (valuation K).valuationSubring.unitGroup) := by
    exact QuotientGroup.quotientMapSubgroupOfOfLe_mk
      (unitFiltration_one (K := K)).le (unitFiltration_zero (K := K)).le x
  
  
  
  change
    (valuation K).valuationSubring.unitsModPrincipalUnitsEquivResidueFieldUnits
        (QuotientGroup.equivQuotientSubgroupOfOfEq
          (unitFiltration_one (K := K)) (unitFiltration_zero (K := K))
          (QuotientGroup.mk x)) =
      (valuation K).valuationSubring.unitGroupToResidueFieldUnits
        ⟨(x : Kˣ), (unitFiltration_zero (K := K)).le x.prop⟩
  rw [htransport]
  exact
    ValuationSubring.unitsModPrincipalUnitsEquivResidueFieldUnits_comp_quotientGroup_mk_apply
      (A := (valuation K).valuationSubring)
      ⟨(x : Kˣ), (unitFiltration_zero (K := K)).le x.prop⟩
theorem unitFiltration_antitone : Antitone (unitFiltration K) := by
  intro i j hij x hx
  rw [mem_unitFiltration_iff_exists] at hx ⊢
  obtain ⟨u, hu, hux⟩ := hx
  exact ⟨u, Ideal.pow_le_pow_right hij hu, hux⟩
theorem iInf_unitFiltration : ⨅ i, unitFiltration K i = ⊥ := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[K])
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  simp only [Subgroup.mem_iInf] at hx
  rw [Subgroup.mem_bot, ← Units.val_eq_one, ← sub_eq_zero]
  by_contra h
  obtain ⟨i, hi⟩ := exists_pow_lt₀ (Valuation.integer.v_irreducible_lt_one (v := valuation K) hπ)
      (Units.mk0 (valuation K ((x : K) - 1)) (by simpa using h))
  exact absurd ((mem_unitFiltration_iff_valuation_le hπ).mp (hx i)).2 hi.not_ge
def unitFiltrationZeroEquivIntegerUnits : unitFiltration K 0 ≃* 𝒪[K]ˣ :=
  (MulEquiv.subgroupCongr unitFiltration_zero).trans
    (valuation K).valuationSubring.unitGroupMulEquiv
def unitFiltrationToIntegerUnits (i : ℕ) : unitFiltration K i →* 𝒪[K]ˣ :=
  unitFiltrationZeroEquivIntegerUnits.toMonoidHom.comp
    (Subgroup.inclusion (unitFiltration_antitone (Nat.zero_le i)))
@[simp]
theorem coe_unitFiltrationToIntegerUnits (i : ℕ) (x : unitFiltration K i) :
    (((unitFiltrationToIntegerUnits i x : 𝒪[K]ˣ) : 𝒪[K]) : K) = ((x : Kˣ) : K) := (rfl)
@[simp]
theorem unitsMap_subtype_unitFiltrationToIntegerUnits (i : ℕ) (x : unitFiltration K i) :
    Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) (unitFiltrationToIntegerUnits i x) =
      (x : Kˣ) := Units.ext (rfl)
section Topology
theorem unitFiltration_mem_nhds_one (i : ℕ) :
    (unitFiltration K i : Set Kˣ) ∈ 𝓝 (1 : Kˣ) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[K])
  have hπ0 : valuation K (π : K) ≠ 0 := by
    simpa using (Valuation.integer.v_irreducible_pos (v := valuation K) hπ).ne'
  have hball : {y : K | valuation K (y - 1) < valuation K (π : K) ^ (i + 1)} ∈ 𝓝 (1 : K) := by
    simpa using (IsValuativeTopology.hasBasis_nhds (1 : K)).mem_of_mem
      (i := (Units.mk0 _ hπ0) ^ (i + 1)) trivial
  
  have hpre : (Units.val ⁻¹' {y : K | valuation K (y - 1) < valuation K (π : K) ^ (i + 1)})
      ∈ 𝓝 (1 : Kˣ) :=
    Units.continuous_val.continuousAt (by simpa using hball)
  refine mem_of_superset hpre fun x hx ↦ ?_
  exact unitFiltration_antitone i.le_succ
    ((mem_unitFiltration_succ_valuation i x π hπ).mpr (by simpa using hx.le))
theorem isOpen_unitFiltration (i : ℕ) : IsOpen (unitFiltration K i : Set Kˣ) :=
  (unitFiltration K i).isOpen_of_mem_nhds (unitFiltration_mem_nhds_one i)
instance : T2Space Kˣ := IsTopologicalGroup.t2Space_iff_one_closed.mpr <| by
  rw [← Subgroup.coe_bot, ← iInf_unitFiltration, Subgroup.coe_iInf]
  exact isClosed_iInter fun i ↦ (unitFiltration K i).isClosed_of_isOpen (isOpen_unitFiltration i)
private theorem image_unitFiltration_zero :
    Units.val '' (unitFiltration K 0 : Set Kˣ) = {y : K | valuation K y = 1} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_unitFiltration_zero x).mp hx
  · intro hy
    have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hy
    exact ⟨Units.mk0 y hy0, (mem_unitFiltration_zero _).mpr (by simpa using hy), rfl⟩
theorem isCompact_unitFiltration (i : ℕ) : IsCompact (unitFiltration K i : Set Kˣ) := by
  have hzero : IsCompact (unitFiltration K 0 : Set Kˣ) := by
    rw [Units.isEmbedding_val₀.isCompact_iff]
    have hdiff : {y : K | valuation K y = 1}
        = {y : K | valuation K y ≤ 1} \ {y : K | valuation K y < 1} := by
      ext y; simp [le_antisymm_iff, and_comm]
    have hset : {y : K | valuation K y < 1}
        = ((Valuation.ltAddSubgroup (valuation K) 1 : AddSubgroup K) : Set K) := by
      ext y; simp
    have hopen : IsOpen {y : K | valuation K y < 1} := by
      rw [hset]
      refine (Valuation.ltAddSubgroup (valuation K) 1).isOpen_of_mem_nhds (g := 0) ?_
      rw [← hset]
      simpa using (IsValuativeTopology.hasBasis_nhds_zero K).mem_of_mem (i := 1) trivial
    rw [image_unitFiltration_zero, hdiff]
    exact (isCompact_closedBall K 1).diff hopen
  exact hzero.of_isClosed_subset
    ((unitFiltration K i).isClosed_of_isOpen (isOpen_unitFiltration i))
    (unitFiltration_antitone (Nat.zero_le i))
theorem hasBasis_nhds_one_unitFiltration :
    (𝓝 (1 : Kˣ)).HasBasis (fun _ : ℕ ↦ True) fun i ↦ (unitFiltration K i : Set Kˣ) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[K])
  refine ⟨fun s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩
  · rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap, Filter.mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    obtain ⟨γ, -, hγ⟩ := (IsValuativeTopology.hasBasis_nhds (1 : K)).mem_iff.mp
      (by simpa using ht)
    obtain ⟨i, hi⟩ :=
      exists_pow_lt₀ (Valuation.integer.v_irreducible_lt_one (v := valuation K) hπ) γ
    refine ⟨i, trivial, fun x hx ↦ hts ?_⟩
    exact hγ (((mem_unitFiltration_iff_valuation_le hπ).mp hx).2.trans_lt hi)
  · rintro ⟨i, -, hi⟩
    exact mem_of_superset (unitFiltration_mem_nhds_one i) hi
open scoped Pointwise in
theorem unitFiltration_le_of_isClosed_of_le_sup {S : Subgroup Kˣ} {i : ℕ}
    (hS : IsClosed (S : Set Kˣ))
    (hstep : ∀ n, i ≤ n → unitFiltration K n ≤ S ⊔ unitFiltration K (n + 1)) :
    unitFiltration K i ≤ S := by
  have happrox (n : ℕ) : unitFiltration K i ≤ S ⊔ unitFiltration K (i + n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      exact ih.trans <| sup_le le_sup_left (by simpa [Nat.add_assoc] using hstep (i + n) (by omega))
  intro x hx
  rw [← SetLike.mem_coe, ← hS.closure_eq, mem_closure_iff]
  intro V hV hv
  have ht : Continuous (fun u : Kˣ => x * u⁻¹) := by fun_prop
  have hmem : (fun u : Kˣ => x * u⁻¹) ⁻¹' V ∈ 𝓝 1 :=
    ht.continuousAt.preimage_mem_nhds (hV.mem_nhds (by simpa using hv))
  obtain ⟨n,_,hn⟩ := hasBasis_nhds_one_unitFiltration.mem_iff.mp hmem
  have hx' : x ∈ (S : Set Kˣ) * (unitFiltration K n : Set Kˣ) := by
    rw [← Subgroup.mul_normal]
    exact (sup_le_sup_left (unitFiltration_antitone (Nat.le_add_left n i)) S) (happrox n hx)
  obtain ⟨s,hs,u,hu,rfl⟩ := hx'
  have : s * u * u⁻¹ ∈ V := hn hu
  exact ⟨s, by simpa using this, hs⟩
end Topology
end TauCeti
end
end

-- TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
section
section
open ValuativeRel Valued.integer
open scoped WithZero
namespace IsDedekindDomain.HeightOneSpectrum
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)
noncomputable instance instValuativeRelAdicCompletion : ValuativeRel (v.adicCompletion K) :=
  .ofValuation Valued.v
instance instCompatibleValuedAdicCompletion :
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).Compatible :=
  .ofValuation _
instance isValuativeTopologyAdicCompletion : IsValuativeTopology (v.adicCompletion K) := by
  apply IsValuativeTopology.of_mem_nhds_zero_iff_vle
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
  intro s
  exact Valued.is_topological_valuation s
instance isNontrivialAdicCompletion : ValuativeRel.IsNontrivial (v.adicCompletion K) :=
  ValuativeRel.isNontrivial_iff_isNontrivial
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) |>.mpr inferInstance
instance isNonarchimedeanLocalField_adicCompletion [Finite (R ⧸ v.asIdeal)] :
    IsNonarchimedeanLocalField (v.adicCompletion K) := by
  
  
  let _ : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (by norm_num : (1 : NNReal) < 2)
  let _ : NormedField (v.adicCompletion K) :=
    Valued.toNormedField (v.adicCompletion K) ℤᵐ⁰
  
  let _ : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
  
  
  
  let _ : ProperSpace (v.adicCompletion K) :=
    (@properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField
      (v.adicCompletion K) ℤᵐ⁰ _ _
      (inferInstance : Valued (v.adicCompletion K) ℤᵐ⁰) inferInstance).mpr
      ⟨inferInstance,
        inferInstanceAs (IsDiscreteValuationRing (v.adicCompletionIntegers K)),
        inferInstanceAs (Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)))⟩
  exact ⟨⟩
end IsDedekindDomain.HeightOneSpectrum
namespace TauCeti
end TauCeti
end
end

-- TauCeti.Algebra.CharP.LocalRing
section
namespace IsLocalRing
@[simp]
theorem isUnit_natCast_iff_not_dvd {R : Type*} [CommRing R] [IsLocalRing R]
    {n : ℕ} :
    IsUnit (n : R) ↔ ¬ ringChar (IsLocalRing.ResidueField R) ∣ n := by
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast, ne_eq, ← ringChar.spec]
end IsLocalRing
end

-- TauCeti.RingTheory.Valuation.ValuativeRel.Basic
section
namespace TauCeti.ValuativeRel
theorem not_vle_zero_of_isUnit {A : Type*} [Semiring A] [ValuativeRel A] {f : A}
    (hf : IsUnit f) : ¬ f ≤ᵥ (0 : A) := by
  obtain ⟨u, rfl⟩ := hf
  intro h
  simpa [Units.inv_mul, ValuativeRel.not_vle.mpr ValuativeRel.zero_vlt_one] using
    ValuativeRel.mul_vle_mul_right h ↑u⁻¹
end TauCeti.ValuativeRel
open ValuativeRel
namespace TauCeti
instance valuativeExtension_self (K : Type*) [CommSemiring K] [ValuativeRel K] :
    ValuativeExtension K K := ⟨by intro a b; simp⟩
variable {K : Type*} [Ring K] [ValuativeRel K]
theorem natCast_ne_zero_of_isUnit {n : ℕ}
    (hn : IsUnit (n : (valuation K).integer)) : (n : K) ≠ 0 := by
  have hunit : IsUnit (n : K) := by
    simpa only [map_natCast] using hn.map (Subring.subtype ((valuation K).integer))
  intro h
  exact ValuativeRel.not_vle_zero_of_isUnit hunit (by simp [h])
theorem two_ne_zero_of_isUnit_two (h2 : IsUnit (2 : (valuation K).integer)) : (2 : K) ≠ 0 := by
  exact_mod_cast natCast_ne_zero_of_isUnit (K := K) (n := 2) (by exact_mod_cast h2)
theorem valuation_le_one_of_sub_sq_le_one {u ξ : K} (hu : valuation K u ≤ 1)
    (hξ : valuation K (u - ξ ^ 2) ≤ 1) : valuation K ξ ≤ 1 := by
  rw [← pow_le_one_iff two_ne_zero, ← map_pow]
  simpa using (valuation K).map_sub_le hu hξ
end TauCeti
end

-- TauCeti.RingTheory.DiscreteValuationRing.Basic
section
open _root_.IsLocalRing
namespace TauCeti.IsDiscreteValuationRing
variable {S : Type*} [CommRing S] [IsDomain S] [_root_.IsDiscreteValuationRing S]
theorem natCard_quotient_maximalIdeal_pow (n : ℕ) :
    Nat.card (S ⧸ maximalIdeal S ^ n) = Nat.card (ResidueField S) ^ n := by
  rw [← Submodule.cardQuot_apply, cardQuot_pow_of_prime
    (_root_.IsDiscreteValuationRing.not_a_field S), Submodule.cardQuot_apply]
  
  rfl
instance hasFiniteQuotients [Finite (ResidueField S)] : Ring.HasFiniteQuotients S where
  finiteQuotient {I} hI := by
    obtain ⟨ϖ, hϖ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible S
    obtain ⟨n, hn⟩ := _root_.IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hϖ
    rw [hn, ← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq]
    apply Nat.finite_of_card_ne_zero
    rw [natCard_quotient_maximalIdeal_pow]
    exact pow_ne_zero _ Nat.card_pos.ne'
theorem relIndex_maximalIdeal_pow_add (k e : ℕ) :
    (maximalIdeal S ^ (k + e)).toAddSubgroup.relIndex (maximalIdeal S ^ k).toAddSubgroup =
      Nat.card (ResidueField S) ^ e := by
  obtain ⟨ϖ, hϖ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible S
  have hpow (j : ℕ) : maximalIdeal S ^ j = Ideal.span {ϖ ^ j} := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  let μ : S →+ S := AddMonoidHom.mulLeft (ϖ ^ k)
  have hrange : μ.range = (maximalIdeal S ^ k).toAddSubgroup := by
    ext x
    simp [μ, hpow, Ideal.mem_span_singleton, dvd_def, eq_comm]
  have hcomap : (maximalIdeal S ^ (k + e)).toAddSubgroup.comap μ =
      (maximalIdeal S ^ e).toAddSubgroup := by
    ext x
    simp [μ, hpow, Ideal.mem_span_singleton, pow_add,
      mul_dvd_mul_iff_left (pow_ne_zero k hϖ.ne_zero)]
  rw [← hrange, ← AddSubgroup.index_comap, hcomap, ← natCard_quotient_maximalIdeal_pow,
    ← Submodule.cardQuot_apply, Submodule.cardQuot]
theorem _root_.Irreducible.residue_eq_zero_iff_dvd {ϖ : S} (hϖ : Irreducible ϖ) (x : S) :
    residue S x = 0 ↔ ϖ ∣ x := by
  rw [residue_eq_zero_iff, hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
section Map
variable {T F : Type*} [FunLike F S T] {x : S}
end Map
end TauCeti.IsDiscreteValuationRing
end

-- TauCeti.RingTheory.Valuation.ValuativeRel.Extension
section
open ValuativeRel
namespace ValuativeExtension
variable {A B : Type*} [CommRing A] [Ring B] [ValuativeRel A] [ValuativeRel B]
  [Algebra A B] [ValuativeExtension A B]
instance valuationHasExtension :
    Valuation.HasExtension (valuation A) (valuation B) where
  val_isEquiv_comap :=
    (ValuativeRel.isEquiv ((valuation B).comap (algebraMap A B)) (valuation A)).symm
end ValuativeExtension
namespace TauCeti
variable {K L : Type*} [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
  [Algebra K L] [ValuativeExtension K L]
end TauCeti
variable {K L : Type*} [Field K] [Field L] [ValuativeRel L] [Algebra K L]
namespace AlgHom
variable {K L M : Type*} [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
  [ValuativeExtension K L] [Field M] [ValuativeRel M] [Algebra K M] [ValuativeExtension K M]
end AlgHom
section ResidueAndAlgEquiv
open TauCeti
variable {K L : Type*} [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
  [Algebra K L] [ValuativeExtension K L]
namespace AlgEquiv
end AlgEquiv
end ResidueAndAlgEquiv
end

-- TauCeti.NumberTheory.LocalField.NatCastValuation
section
section
open ValuativeRel IsNonarchimedeanLocalField
open scoped NNRat WithZero
namespace TauCeti
variable {K : Type*} [Field K] [ValuativeRel K]
variable [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (K) in
def natCastValuation (n : ℕ) (hn : (n : K) ≠ 0) : ℕ :=
  (Multiplicative.toAdd (normalizedValuation K (Units.mk0 (n : K) hn))).toNat
variable (K) in
@[simp]
theorem normalizedValuation_natCast (n : ℕ) (hn : (n : K) ≠ 0) :
    normalizedValuation K (Units.mk0 (n : K) hn)
      = Multiplicative.ofAdd (natCastValuation K n hn : ℤ) := by
  have h : (0 : ℤ) ≤ Multiplicative.toAdd (normalizedValuation K (Units.mk0 (n : K) hn)) :=
    (mem_integer_iff_toAdd_normalizedValuation_nonneg (Units.mk0 (n : K) hn)).mp
      (by simp)
  rw [natCastValuation, Int.toNat_of_nonneg h, ofAdd_toAdd]
variable (K) in
theorem toAdd_normalizedValuation_natCast (n : ℕ) (hn : (n : K) ≠ 0) :
    (normalizedValuation K (Units.mk0 (n : K) hn)).toAdd =
      (natCastValuation K n hn : ℤ) := by
  rw [← toAdd_ofAdd (natCastValuation K n hn : ℤ)]
  exact congrArg Multiplicative.toAdd (normalizedValuation_natCast K n hn)
variable (K) in
@[simp]
theorem normalizedValuationWithZero_natCast (n : ℕ) (hn : (n : K) ≠ 0) :
    normalizedValuationWithZero K (n : K) = WithZero.exp (natCastValuation K n hn : ℤ) := by
  have h := normalizedValuationWithZero_coe (Units.mk0 (n : K) hn)
  rwa [Units.val_mk0, normalizedValuation_natCast K n hn,
    ← WithZero.exp_eq_coe_ofAdd] at h
variable (K) in
@[simp]
theorem natCastValuation_eq_zero_iff (n : ℕ) (hn : (n : K) ≠ 0) :
    natCastValuation K n hn = 0 ↔ IsUnit (n : 𝒪[K]) := by
  rw [isUnit_iff_normalizedValuationWithZero_eq_one, Subring.coe_natCast,
    normalizedValuationWithZero_natCast K n hn, ← WithZero.exp_zero, WithZero.exp_inj,
    Nat.cast_eq_zero]
variable (K) in
theorem natCastValuation_eq_zero_of_isUnit {n : ℕ} (hn : (n : K) ≠ 0)
    (hn' : IsUnit (n : 𝒪[K])) : natCastValuation K n hn = 0 :=
  (natCastValuation_eq_zero_iff K n hn).mpr hn'
variable (K) in
theorem natCastValuation_eq_zero_iff_not_dvd (n : ℕ) (hn : (n : K) ≠ 0) :
    natCastValuation K n hn = 0 ↔ ¬ ringChar 𝓀[K] ∣ n := by
  rw [natCastValuation_eq_zero_iff, IsLocalRing.isUnit_natCast_iff_not_dvd]
variable (K) in
theorem natCastValuation_ne_zero_iff_ringChar_eq {p : ℕ} (hp : p.Prime) (hn : (p : K) ≠ 0) :
    natCastValuation K p hn ≠ 0 ↔ ringChar 𝓀[K] = p := by
  rw [ne_eq, natCastValuation_eq_zero_iff_not_dvd, not_not]
  refine ⟨fun h ↦ (hp.eq_one_or_self_of_dvd _ h).resolve_left ?_, fun h ↦ h ▸ dvd_rfl⟩
  exact CharP.char_ne_one 𝓀[K] _
variable (K) in
@[simp]
theorem natCastValuation_one :
    natCastValuation K 1 (by simpa only [Nat.cast_one] using (one_ne_zero : (1 : K) ≠ 0)) = 0 := by
  have h1 : ((1 : ℕ) : K) ≠ 0 := by
    simpa only [Nat.cast_one] using (one_ne_zero : (1 : K) ≠ 0)
  exact (natCastValuation_eq_zero_iff K 1 h1).mpr (by simp)
variable (K) in
@[simp]
theorem natCastValuation_mul {m n : ℕ} (hm : (m : K) ≠ 0) (hn : (n : K) ≠ 0) :
    natCastValuation K (m * n) (by simpa only [Nat.cast_mul] using mul_ne_zero hm hn) =
      natCastValuation K m hm + natCastValuation K n hn := by
  have hmn : ((m * n : ℕ) : K) ≠ 0 := by
    simpa only [Nat.cast_mul] using mul_ne_zero hm hn
  have h : normalizedValuationWithZero K ((m * n : ℕ) : K)
      = normalizedValuationWithZero K (m : K) * normalizedValuationWithZero K (n : K) := by
    push_cast
    exact map_mul _ _ _
  rw [normalizedValuationWithZero_natCast K _ hmn, normalizedValuationWithZero_natCast K m hm,
    normalizedValuationWithZero_natCast K n hn, ← WithZero.exp_add, WithZero.exp_inj] at h
  exact_mod_cast h
variable (K) in
theorem natCastValuation_le_of_dvd {m n : ℕ} (hm : (m : K) ≠ 0) (hn : (n : K) ≠ 0) (h : m ∣ n) :
    natCastValuation K m hm ≤ natCastValuation K n hn := by
  obtain ⟨k, rfl⟩ := h
  have hk : (k : K) ≠ 0 := right_ne_zero_of_mul (by simpa only [Nat.cast_mul] using hn)
  rw [natCastValuation_mul K hm hk]
  exact Nat.le_add_right _ _
theorem natCastValuation_lt_sub_one_mul_of_lt_of_dvd {n i : ℕ} (hn : (n : K) ≠ 0)
    (hi : natCastValuation K n hn < i) {p : ℕ} (hp : p.Prime) (hpK : (p : K) ≠ 0) (hpn : p ∣ n) :
    natCastValuation K p hpK < (p - 1) * i :=
  (natCastValuation_le_of_dvd K hpK hn hpn).trans_lt <|
    hi.trans_le (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hp.one_lt))
variable (K) in
theorem span_natCast_eq_maximalIdeal_pow (n : ℕ) (hn : (n : K) ≠ 0) :
    Ideal.span {(n : 𝒪[K])} = 𝓂[K] ^ natCastValuation K n hn := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[K])
  have hv : Ring.ordFrac 𝒪[K] ((π : K) ^ natCastValuation K n hn) =
      Ring.ordFrac 𝒪[K] (n : K) := by
    have hπv : Ring.ordFrac 𝒪[K] (π : K) = WithZero.exp 1 :=
      Ring.ordFrac_irreducible (K := K) hπ
    rw [map_pow, hπv, ← normalizedValuationWithZero_eq_ordFrac,
      normalizedValuationWithZero_natCast K n hn]
    simp [← WithZero.exp_nsmul]
  obtain ⟨u, hu⟩ := Ring.associated_of_ordFrac_eq _ _ hv
  have hu' : (u : 𝒪[K]) * π ^ natCastValuation K n hn = (n : 𝒪[K]) := by
    apply Subtype.ext
    simpa only [Units.smul_def, Algebra.smul_def, Algebra.algebraMap_ofSubsemiring_apply,
      Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast] using hu
  rw [← hu', Ideal.span_singleton_mul_left_unit u.isUnit, hπ.maximalIdeal_eq,
    Ideal.span_singleton_pow]
namespace IsDiscreteValuationRing
end IsDiscreteValuationRing
theorem valuation_natCast_eq_pow {π : 𝒪[K]} (hπ : Irreducible π) (n : ℕ)
    (hn : (n : K) ≠ 0) :
    valuation K (n : K) = valuation K (π : K) ^ natCastValuation K n hn := by
  have h := (toAdd_normalizedValuation_eq_iff_valuation_eq_zpow
    (normalizedValuation_irreducible hπ) ((natCastValuation K n hn : ℕ) : ℤ)
    (Units.mk0 (n : K) hn)).mp (by simp)
  simpa only [Units.val_mk0, zpow_natCast] using h
end TauCeti
end
end

-- TauCeti.RingTheory.Valuation.RootMonic
section
section
namespace Valuation
open Polynomial
variable {L Γ : Type*} [Ring L] [LinearOrderedCommMonoidWithZero Γ] (ν : Valuation L Γ)
  {t a b : L}
lemma map_eval_eq_leadingCoeff_mul_pow {p : L[X]}
    (hp : ∀ i < p.natDegree, ν (p.coeff i) * ν t ^ i < ν p.leadingCoeff * ν t ^ p.natDegree) :
    ν (p.eval t) = ν p.leadingCoeff * ν t ^ p.natDegree := by
  set n := p.natDegree with hn
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · simp [eval_eq_sum_range, ← hn, h0, leadingCoeff]
  have heval : p.eval t = (∑ i ∈ Finset.range n, p.coeff i * t ^ i) + p.leadingCoeff * t ^ n := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, leadingCoeff]
  have hlt : ν (∑ i ∈ Finset.range n, p.coeff i * t ^ i) < ν (p.leadingCoeff * t ^ n) := by
    rw [map_mul, map_pow]
    refine ν.map_sum_lt (zero_le.trans_lt (hp 0 h0)).ne' fun i hi ↦ ?_
    rw [map_mul, map_pow]
    exact hp i (Finset.mem_range.mp hi)
  rw [heval, ν.map_add_eq_of_lt_right hlt, map_mul, map_pow]
lemma map_eval_eq_of_one_lt {p : L[X]} (hp : p.Monic)
    (hcoeff : ∀ i < p.natDegree, ν (p.coeff i) ≤ 1) (ht : 1 < ν t) :
    ν (p.eval t) = ν t ^ p.natDegree := by
  have h := ν.map_eval_eq_leadingCoeff_mul_pow (p := p) (t := t) fun i hi ↦ by
    rw [hp.leadingCoeff, ν.map_one, one_mul]
    calc ν (p.coeff i) * ν t ^ i ≤ 1 * ν t ^ i := by gcongr; exact hcoeff i hi
      _ = ν t ^ i := one_mul _
      _ < ν t ^ p.natDegree := pow_lt_pow_right₀ ht hi
  rwa [hp.leadingCoeff, ν.map_one, one_mul] at h
section Group
variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
end Group
section Quadratic
variable {c : L}
lemma map_quadratic_eq_of_one_lt (ha : ν a ≤ 1) (hc : ν c ≤ 1) (ht : 1 < ν t) :
    ν (t ^ 2 + a * t + c) = ν t ^ 2 := by
  nontriviality Γ
  have := domain_nontrivial ν ν.map_zero ν.map_one
  have hp : (X ^ 2 + C a * X + C c).Monic := by monicity!
  have hdeg : (X ^ 2 + C a * X + C c).natDegree = 2 := by compute_degree!
  have h := ν.map_eval_eq_of_one_lt hp (fun i hi ↦ by
    rw [hdeg] at hi
    interval_cases i <;> simp [ha, hc]) ht
  rw [hdeg] at h
  simpa [eval_X_pow] using h
end Quadratic
section Cubic
variable {c : L}
lemma map_cubic_eq_of_one_lt (ha : ν a ≤ 1) (hb : ν b ≤ 1) (hc : ν c ≤ 1) (ht : 1 < ν t) :
    ν (t ^ 3 + a * t ^ 2 + b * t + c) = ν t ^ 3 := by
  nontriviality Γ
  have := domain_nontrivial ν ν.map_zero ν.map_one
  have hp : (X ^ 3 + C a * X ^ 2 + C b * X + C c).Monic := by monicity!
  have hdeg : (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by compute_degree!
  have h := ν.map_eval_eq_of_one_lt hp (fun i hi ↦ by
    rw [hdeg] at hi
    interval_cases i <;> simp [ha, hb, hc]) ht
  rw [hdeg] at h
  simpa [eval_X_pow] using h
end Cubic
section CubicDerivative
variable {L Γ : Type*} [CommRing L] [LinearOrderedCommMonoidWithZero Γ] (ν : Valuation L Γ)
  {t a b c : L}
end CubicDerivative
end Valuation
end
end

-- TauCeti.NumberTheory.LocalField.Henselian
section
open _root_.IsLocalRing ValuativeRel
namespace TauCeti
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
instance henselianLocalRing_integer : HenselianLocalRing 𝒪[K] where
  is_henselian := by
    let _ := IsTopologicalAddGroup.rightUniformSpace K
    let _ := isUniformAddGroup_of_addCommGroup (G := K)
    exact IsAdicComplete.henselianLocalRing 𝒪[K] |>.is_henselian
end TauCeti
end

-- TauCeti.RingTheory.RootsOfUnity.Finite
section
section
namespace TauCeti
variable (F : Type*) [CommGroupWithZero F]
theorem rootsOfUnity_natCard_sub_one_eq_top : rootsOfUnity (Nat.card F - 1) F = ⊤ := by
  ext
  simp [mem_rootsOfUnity, ← Nat.card_units]
def rootsOfUnityEquivUnits : rootsOfUnity (Nat.card F - 1) F ≃* Fˣ :=
  (MulEquiv.subgroupCongr (rootsOfUnity_natCard_sub_one_eq_top F)).trans Subgroup.topEquiv
@[simp]
theorem rootsOfUnityEquivUnits_apply (ζ : rootsOfUnity (Nat.card F - 1) F) :
    rootsOfUnityEquivUnits F ζ = (ζ : Fˣ) := by
  simp [rootsOfUnityEquivUnits]
end TauCeti
end
end

-- TauCeti.RingTheory.RootsOfUnity.LocalRing
section
section
open _root_.IsLocalRing Polynomial
namespace TauCeti
variable {R : Type*} [CommRing R] [IsLocalRing R]
def rootsOfUnityResidue (n : ℕ) :
    rootsOfUnity n R →* rootsOfUnity n (ResidueField R) :=
  restrictRootsOfUnity (residue R) n
@[simp]
theorem coe_rootsOfUnityResidue (n : ℕ) (ζ : rootsOfUnity n R) :
    ((rootsOfUnityResidue n ζ : (ResidueField R)ˣ) : ResidueField R) =
      residue R ((ζ : Rˣ) : R) := by
  rw [rootsOfUnityResidue, restrictRootsOfUnity_coe_apply]
theorem rootsOfUnityResidue_injective {n : ℕ} (hn : IsUnit (n : R)) :
    Function.Injective (rootsOfUnityResidue (R := R) n) := by
  refine (injective_iff_map_eq_one _).mpr fun ζ hζ ↦ ?_
  have hval : residue R ((ζ : Rˣ) : R) = 1 := by
    have h := congrArg
      (fun x : rootsOfUnity n (ResidueField R) ↦ ((x : (ResidueField R)ˣ) : ResidueField R)) hζ
    simpa using h
  have hpow : ((ζ : Rˣ) : R) ^ n = 1 := (mem_rootsOfUnity' n _).mp ζ.2
  let s := ∑ i ∈ Finset.range n, ((ζ : Rˣ) : R) ^ i
  have hs : IsUnit s := by
    rw [← residue_ne_zero_iff_isUnit]
    have hres : residue R s = residue R (n : R) := by
      simp [s, map_pow, hval]
    rw [hres, residue_ne_zero_iff_isUnit]
    exact hn
  have hgeom : s * (((ζ : Rˣ) : R) - 1) = 0 := by
    simpa [s, hpow] using geom_sum_mul ((ζ : Rˣ) : R) n
  ext
  exact sub_eq_zero.mp (hs.mul_right_eq_zero.mp hgeom)
end TauCeti
namespace IsPrimitiveRoot
variable {R : Type*} [CommRing R] [IsLocalRing R]
end IsPrimitiveRoot
end
end

-- TauCeti.RingTheory.RootsOfUnity.Henselian
section
section
open _root_.IsLocalRing Polynomial
namespace TauCeti
variable {R : Type*} [CommRing R] [HenselianLocalRing R]
theorem rootsOfUnityResidue_surjective {n : ℕ} :
    Function.Surjective (rootsOfUnityResidue (R := R) n) := by
  rintro ⟨α, hα⟩
  obtain ⟨a₀, ha₀⟩ := surjective_units_map_of_local_ringHom (residue R) residue_surjective
    inferInstance α
  have ha₀' : residue R ((a₀ : Rˣ) : R) = (α : ResidueField R) := congrArg Units.val ha₀
  have hαpow : ((α : ResidueField R)) ^ n = 1 := (mem_rootsOfUnity' n _).mp hα
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨⟨a₀, (mem_rootsOfUnity 0 a₀).mpr (pow_zero _)⟩, by ext; simpa using ha₀'⟩
  · obtain ⟨p, hp⟩ : ∃ p, ExpChar (ResidueField R) p := ⟨_, ringExpChar.expChar _⟩
    obtain ⟨k, m, rfl, hm⟩ : ∃ k m, n = p ^ k * m ∧ IsUnit (m : R) := by
      cases hp with
      | zero =>
        refine ⟨0, n, by simp, ?_⟩
        rw [← residue_ne_zero_iff_isUnit, map_natCast]
        exact Nat.cast_ne_zero.mpr hn0
      | prime hpp =>
        obtain ⟨k, m, hpm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 p hpp.ne_one
        refine ⟨k, m, hnm, ?_⟩
        rw [← residue_ne_zero_iff_isUnit, map_natCast]
        exact fun h ↦ hpm ((CharP.cast_eq_zero_iff _ p m).mp h)
    obtain ⟨a, ha, hres⟩ := HenselianLocalRing.exists_pow_eq_of_residue_pow_eq hm a₀.isUnit
      (u := 1) (by
        rw [ha₀', map_one]
        exact (ExpChar.pow_prime_pow_mul_eq_one_iff p k m _).mp hαpow)
    have : NeZero (p ^ k * m) := ⟨hn0⟩
    refine ⟨rootsOfUnity.mkOfPowEq a (by rw [pow_mul', ha, one_pow]), ?_⟩
    ext
    simpa [hres] using ha₀'
theorem rootsOfUnityResidue_bijective {n : ℕ}
    (hn : IsUnit (n : R)) : Function.Bijective (rootsOfUnityResidue (R := R) n) :=
  ⟨rootsOfUnityResidue_injective hn, rootsOfUnityResidue_surjective⟩
def rootsOfUnityEquivResidueField {n : ℕ}
    (hn : IsUnit (n : R)) : rootsOfUnity n R ≃* rootsOfUnity n (ResidueField R) :=
  MulEquiv.ofBijective _ (rootsOfUnityResidue_bijective hn)
@[simp]
theorem coe_rootsOfUnityEquivResidueField {n : ℕ}
    (hn : IsUnit (n : R)) (ζ : rootsOfUnity n R) :
    ((rootsOfUnityEquivResidueField hn ζ : (ResidueField R)ˣ) : ResidueField R) =
      residue R ((ζ : Rˣ) : R) :=
  coe_rootsOfUnityResidue n ζ
end TauCeti
end
end

-- TauCeti.RingTheory.RootsOfUnity.IntegrallyClosed
section
namespace TauCeti
variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] [IsIntegrallyClosedIn R A]
variable (n : ℕ) [NeZero n]
theorem restrictRootsOfUnity_bijective :
    Function.Bijective (restrictRootsOfUnity (algebraMap R A) n) := by
  have hinj : Function.Injective (algebraMap R A) := IsIntegralClosure.algebraMap_injective R R A
  refine ⟨fun x y h => Subtype.ext (Units.map_injective hinj (congrArg Subtype.val h)), fun ξ => ?_⟩
  have hξ : ((ξ : Aˣ) : A) ^ n = 1 := (mem_rootsOfUnity' n _).1 ξ.2
  obtain ⟨y, hy⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow
    (R := R) (A := A) (NeZero.pos n) (hξ ▸ isIntegral_one)
  have hyn : y ^ n = 1 := hinj (by rw [map_pow, hy, hξ, map_one])
  exact ⟨rootsOfUnity.mkOfPowEq y hyn, by ext; simpa using hy⟩
noncomputable def rootsOfUnityMulEquiv : rootsOfUnity n R ≃* rootsOfUnity n A :=
  MulEquiv.ofBijective (restrictRootsOfUnity (algebraMap R A) n)
    (restrictRootsOfUnity_bijective R A n)
@[simp] theorem coe_rootsOfUnityMulEquiv (x : rootsOfUnity n R) :
    ((rootsOfUnityMulEquiv R A n x : Aˣ) : A) = algebraMap R A ((x : Rˣ) : R) := by
  simp [rootsOfUnityMulEquiv]
end TauCeti
end

-- TauCeti.RingTheory.Henselian.Teichmuller
section
section
namespace TauCeti
open _root_.IsLocalRing
variable (R : Type*) [CommRing R] [HenselianLocalRing R] [Finite (ResidueField R)]
theorem card_residueField_sub_one_ne_zero : Nat.card (ResidueField R) - 1 ≠ 0 :=
  Nat.sub_ne_zero_of_lt Finite.one_lt_card
private theorem isUnit_card_residueField_sub_one :
    IsUnit ((Nat.card (ResidueField R) - 1 : ℕ) : R) := by
  rw [← residue_ne_zero_iff_isUnit, map_natCast,
    TauCeti.natCast_natCard_sub_one_eq_neg_one, neg_ne_zero]
  exact one_ne_zero
noncomputable def rootsOfUnityMulEquivUnitsResidueField :
    rootsOfUnity (Nat.card (ResidueField R) - 1) R ≃* (ResidueField R)ˣ :=
  (rootsOfUnityEquivResidueField (isUnit_card_residueField_sub_one R)).trans
    (rootsOfUnityEquivUnits (ResidueField R))
@[simp] theorem coe_rootsOfUnityMulEquivUnitsResidueField
    (u : rootsOfUnity (Nat.card (ResidueField R) - 1) R) :
    (rootsOfUnityMulEquivUnitsResidueField R u : ResidueField R) = residue R (u : Rˣ) := by
  rw [rootsOfUnityMulEquivUnitsResidueField, MulEquiv.trans_apply, rootsOfUnityEquivUnits_apply]
  exact coe_rootsOfUnityEquivResidueField _ u
noncomputable def teichmuller : (ResidueField R)ˣ →* Rˣ :=
  (rootsOfUnity (Nat.card (ResidueField R) - 1) R).subtype.comp
    (rootsOfUnityMulEquivUnitsResidueField R).symm.toMonoidHom
@[simp] theorem rootsOfUnityMulEquivUnitsResidueField_symm_apply (x : (ResidueField R)ˣ) :
    ((rootsOfUnityMulEquivUnitsResidueField R).symm x : Rˣ) = teichmuller R x := by
  rw [teichmuller, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.subtype_apply]
@[simp] theorem residue_teichmuller (x : (ResidueField R)ˣ) :
    residue R (teichmuller R x : R) = x := by
  rw [← rootsOfUnityMulEquivUnitsResidueField_symm_apply,
    ← coe_rootsOfUnityMulEquivUnitsResidueField, MulEquiv.apply_symm_apply]
section Naturality
variable {R} {S : Type*} [CommRing S] [HenselianLocalRing S] [Finite (ResidueField S)]
end Naturality
section Splitting
end Splitting
section IsIntegrallyClosedIn
variable (A : Type*) [CommRing A] [Algebra R A] [IsIntegrallyClosedIn R A]
noncomputable def rootsOfUnityAlgebraMulEquivUnitsResidueField :
    rootsOfUnity (Nat.card (ResidueField R) - 1) A ≃* (ResidueField R)ˣ :=
  haveI : NeZero (Nat.card (ResidueField R) - 1) := ⟨card_residueField_sub_one_ne_zero R⟩
  (rootsOfUnityMulEquiv R A _).symm.trans (rootsOfUnityMulEquivUnitsResidueField R)
@[simp] theorem rootsOfUnityAlgebraMulEquivUnitsResidueField_symm_apply
    (x : (ResidueField R)ˣ) :
    (((rootsOfUnityAlgebraMulEquivUnitsResidueField R A).symm x : Aˣ) : A) =
      algebraMap R A (teichmuller R x : R) := by
  have : NeZero (Nat.card (ResidueField R) - 1) := ⟨card_residueField_sub_one_ne_zero R⟩
  simp [rootsOfUnityAlgebraMulEquivUnitsResidueField]
end IsIntegrallyClosedIn
end TauCeti
end
end

-- TauCeti.NumberTheory.LocalField.UnitsDecomposition
section
section
open _root_.IsLocalRing ValuativeRel Filter Topology
namespace TauCeti
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
section NormalizedValuation
theorem ker_normalizedValuation : (normalizedValuation K).ker = unitFiltration K 0 :=
  Subgroup.ext fun x ↦ by
    rw [MonoidHom.mem_ker, normalizedValuation_eq_one_iff, mem_unitFiltration_zero]
theorem continuous_normalizedValuation : Continuous (normalizedValuation K) :=
  continuous_of_continuousAt_one _ <| continuousAt_const.congr <|
    mem_of_superset (unitFiltration_mem_nhds_one 0) fun x hx ↦
      (((ker_normalizedValuation K).ge hx : x ∈ (normalizedValuation K).ker).trans
        (normalizedValuation K).map_one.symm).symm
@[simp]
theorem normalizedValuation_coe_unitFiltration_zero (u : unitFiltration K 0) :
    normalizedValuation K u = 1 :=
  ((ker_normalizedValuation K).ge u.2 : _)
end NormalizedValuation
section Uniformizer
variable {K} {ϖ : Kˣ}
theorem mul_zpow_neg_mem_unitFiltration_zero (hϖ : normalizedValuation K ϖ = .ofAdd 1)
    (x : Kˣ) :
    x * ϖ ^ (-(normalizedValuation K x).toAdd) ∈ unitFiltration K 0 := by
  rw [← ker_normalizedValuation, MonoidHom.mem_ker, map_mul,
    normalizedValuation_zpow_of_eq_ofAdd_one hϖ, ofAdd_neg, ofAdd_toAdd, mul_inv_cancel]
variable (K) in
def unitsEquivIntProd (ϖ : Kˣ) (hϖ : normalizedValuation K ϖ = .ofAdd 1) :
    Kˣ ≃ₜ* Multiplicative ℤ × unitFiltration K 0 where
  toFun x := (normalizedValuation K x,
    ⟨x * ϖ ^ (-(normalizedValuation K x).toAdd), mul_zpow_neg_mem_unitFiltration_zero hϖ x⟩)
  invFun p := ϖ ^ p.1.toAdd * p.2
  left_inv x := by simp
  right_inv p := by
    refine Prod.ext (by simp [normalizedValuation_zpow_of_eq_ofAdd_one hϖ]) (Subtype.ext ?_)
    simp only [map_mul, normalizedValuation_zpow_of_eq_ofAdd_one hϖ,
      normalizedValuation_coe_unitFiltration_zero, mul_one, toAdd_ofAdd]
    rw [mul_right_comm, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
  map_mul' x y := by
    refine Prod.ext (map_mul _ x y) (Subtype.ext ?_)
    simp only [Prod.snd_mul, Subgroup.coe_mul, map_mul, toAdd_mul]
    rw [neg_add, zpow_add, mul_mul_mul_comm]
  continuous_toFun :=
    (continuous_normalizedValuation K).prodMk <| Continuous.subtype_mk
      (continuous_id.mul ((continuous_of_discreteTopology (f := fun n : Multiplicative ℤ ↦
        ϖ ^ (-n.toAdd))).comp (continuous_normalizedValuation K))) _
  continuous_invFun :=
    (continuous_of_discreteTopology.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
end Uniformizer
section Teichmuller
private def unitFiltrationZeroReduction : unitFiltration K 0 →* 𝓀[K]ˣ :=
  unitFiltrationGradedZeroEquivResidueFieldUnits.toMonoidHom.comp (QuotientGroup.mk' _)
private theorem ker_unitFiltrationZeroReduction :
    (unitFiltrationZeroReduction K).ker =
      (unitFiltration K 1).subgroupOf (unitFiltration K 0) := by
  rw [unitFiltrationZeroReduction, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.ker_mulEquiv_comp, QuotientGroup.ker_mk']
private theorem coe_unitFiltrationZeroReduction (x : unitFiltration K 0) (y : 𝒪[K])
    (hy : (y : K) = ((x : Kˣ) : K)) :
    (unitFiltrationZeroReduction K x : 𝓀[K]) = residue 𝒪[K] y := by
  simp only [unitFiltrationZeroReduction, MonoidHom.coe_comp, Function.comp_apply,
    QuotientGroup.mk'_apply, MulEquiv.coe_toMonoidHom,
    unitFiltrationGradedZeroEquivResidueFieldUnits_mk,
    ValuationSubring.coe_unitGroupToResidueFieldUnits_apply]
  exact congrArg (Ideal.Quotient.mk _) (Subtype.ext hy.symm)
theorem rootsOfUnity_le_unitFiltration_zero {n : ℕ} (hn : n ≠ 0) :
    rootsOfUnity n K ≤ unitFiltration K 0 := fun ζ hζ ↦ by
  rw [← ker_normalizedValuation]
  exact normalizedValuation_eq_one_of_isOfFinOrder
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, hζ⟩)
private theorem rootsOfUnity_residue_le :
    rootsOfUnity (Nat.card 𝓀[K] - 1) K ≤ unitFiltration K 0 :=
  rootsOfUnity_le_unitFiltration_zero K (Nat.sub_ne_zero_of_lt Finite.one_lt_card)
private theorem unitFiltrationZeroReduction_inclusion_symm (α : 𝓀[K]ˣ) :
    unitFiltrationZeroReduction K (Subgroup.inclusion
      (rootsOfUnity_residue_le K)
      ((rootsOfUnityAlgebraMulEquivUnitsResidueField
        𝒪[K] K).symm α)) = α :=
  Units.ext <| (coe_unitFiltrationZeroReduction K _ _
    (rootsOfUnityAlgebraMulEquivUnitsResidueField_symm_apply
      𝒪[K] K α).symm).trans
      (residue_teichmuller 𝒪[K] α)
private theorem unitFiltrationZeroReduction_comp_inclusion :
    (unitFiltrationZeroReduction K).comp
        (Subgroup.inclusion (rootsOfUnity_residue_le K)) =
      (rootsOfUnityAlgebraMulEquivUnitsResidueField
        𝒪[K] K).toMonoidHom := by
  ext1 ζ
  obtain ⟨α, rfl⟩ :=
    (rootsOfUnityAlgebraMulEquivUnitsResidueField
      𝒪[K] K).symm.surjective ζ
  simp [unitFiltrationZeroReduction_inclusion_symm]
private def teichmullerProjection :
    unitFiltration K 0 →* rootsOfUnity (Nat.card 𝓀[K] - 1) K :=
  (rootsOfUnityAlgebraMulEquivUnitsResidueField
    𝒪[K] K).symm.toMonoidHom.comp (unitFiltrationZeroReduction K)
private theorem teichmullerProjection_inclusion (ζ : rootsOfUnity (Nat.card 𝓀[K] - 1) K) :
    teichmullerProjection K (Subgroup.inclusion (rootsOfUnity_residue_le K) ζ) =
      ζ := by
  have h := DFunLike.congr_fun (unitFiltrationZeroReduction_comp_inclusion K) ζ
  simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom] at h
  simp [teichmullerProjection, h]
private theorem mul_inv_teichmullerProjection_mem (u : unitFiltration K 0) :
    (u : Kˣ) * ((teichmullerProjection K u : rootsOfUnity _ K) : Kˣ)⁻¹ ∈ unitFiltration K 1 := by
  have hmem : u * (Subgroup.inclusion (rootsOfUnity_residue_le K)
      (teichmullerProjection K u))⁻¹ ∈ (unitFiltrationZeroReduction K).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, teichmullerProjection,
      MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      unitFiltrationZeroReduction_inclusion_symm, mul_inv_cancel]
  rw [ker_unitFiltrationZeroReduction, Subgroup.mem_subgroupOf] at hmem
  simpa using hmem
private theorem teichmullerProjection_eq_one (u : unitFiltration K 0)
    (hu : (u : Kˣ) ∈ unitFiltration K 1) : teichmullerProjection K u = 1 := by
  have : u ∈ (unitFiltrationZeroReduction K).ker := by
    rw [ker_unitFiltrationZeroReduction, Subgroup.mem_subgroupOf]
    exact hu
  simp [teichmullerProjection, MonoidHom.mem_ker.mp this]
private theorem continuous_teichmullerProjection : Continuous (teichmullerProjection K) :=
  continuous_of_continuousAt_one _ <| continuousAt_const.congr <|
    mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (unitFiltration_mem_nhds_one (K := K) 1)) fun u hu ↦
        ((teichmullerProjection_eq_one K u hu).trans
          (map_one (teichmullerProjection K)).symm).symm
def unitFiltrationZeroEquivProd :
    unitFiltration K 0 ≃ₜ* rootsOfUnity (Nat.card 𝓀[K] - 1) K × unitFiltration K 1 where
  toFun u := (teichmullerProjection K u,
    ⟨u * (teichmullerProjection K u : Kˣ)⁻¹, mul_inv_teichmullerProjection_mem K u⟩)
  invFun p := ⟨p.1 * p.2, mul_mem (rootsOfUnity_residue_le K p.1.2)
    (unitFiltration_antitone (Nat.zero_le 1) p.2.2)⟩
  left_inv u := by ext; simp
  right_inv p := by
    have h : teichmullerProjection K ⟨p.1 * p.2, mul_mem
        (rootsOfUnity_residue_le K p.1.2)
        (unitFiltration_antitone (Nat.zero_le 1) p.2.2)⟩ = p.1 := by
      have := map_mul (teichmullerProjection K)
        (Subgroup.inclusion (rootsOfUnity_residue_le K) p.1)
        (Subgroup.inclusion (unitFiltration_antitone (Nat.zero_le 1)) p.2)
      rw [teichmullerProjection_inclusion,
        teichmullerProjection_eq_one K (Subgroup.inclusion _ p.2) p.2.2, mul_one] at this
      exact this
    refine Prod.ext h (Subtype.ext ?_)
    simp only [h]
    rw [mul_inv_cancel_comm]
  map_mul' u v := by
    refine Prod.ext (map_mul _ u v) (Subtype.ext ?_)
    simp only [Prod.snd_mul, Subgroup.coe_mul, map_mul, mul_inv]
    rw [mul_mul_mul_comm]
  continuous_toFun := by
    refine (continuous_teichmullerProjection K).prodMk (Continuous.subtype_mk ?_ _)
    exact continuous_subtype_val.mul
      (continuous_subtype_val.comp (continuous_teichmullerProjection K)).inv
  continuous_invFun := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)) _
end Teichmuller
end TauCeti
end
end

-- TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
section
section
open ValuativeRel IsNonarchimedeanLocalField
namespace TauCeti
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
abbrev MaximalIdealGraded (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℕ) :=
  (𝓂[K] ^ n : Ideal 𝒪[K]) ⧸
    (𝓂[K] • ⊤ : Submodule 𝒪[K] (𝓂[K] ^ n : Ideal 𝒪[K]))
noncomputable def unitFiltrationDifference (n : ℕ)
    (x : unitFiltration K (n + 1)) : (𝓂[K] ^ (n + 1) : Ideal 𝒪[K]) :=
  ⟨unitFiltrationToIntegerUnits (n + 1) x - 1, by
    
    
    apply (mem_unitFiltration_succ_congr n (unitFiltrationToIntegerUnits (n + 1) x)).mp
    rw [RingHom.toMonoidHom_eq_coe, unitsMap_subtype_unitFiltrationToIntegerUnits]
    exact x.prop⟩
private theorem coe_unitFiltrationDifference (n : ℕ) (x : unitFiltration K (n + 1)) :
    (unitFiltrationDifference n x : 𝒪[K]) =
      (unitFiltrationToIntegerUnits (n + 1) x : 𝒪[K]) - 1 :=
  rfl
noncomputable def unitFiltrationToMaximalIdealGraded (n : ℕ) :
    unitFiltration K (n + 1) →* Multiplicative (MaximalIdealGraded K (n + 1)) where
  toFun x := Multiplicative.ofAdd (Submodule.Quotient.mk (unitFiltrationDifference n x))
  map_one' := by
    have hzero :
        (Submodule.Quotient.mk
          (unitFiltrationDifference (K := K) n (1 : unitFiltration K (n + 1))) :
          MaximalIdealGraded K (n + 1)) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero]
      have hdiff :
          unitFiltrationDifference (K := K) n (1 : unitFiltration K (n + 1)) = 0 := by
        apply Subtype.ext
        rw [coe_unitFiltrationDifference (K := K), map_one]
        simp
      rw [hdiff]
      exact Submodule.zero_mem _
    rw [hzero, ofAdd_zero]
  map_mul' x y := by
    have hquot :
        (Submodule.Quotient.mk (unitFiltrationDifference n (x * y)) :
          MaximalIdealGraded K (n + 1)) =
          Submodule.Quotient.mk
            (unitFiltrationDifference n x + unitFiltrationDifference n y) := by
      rw [Submodule.Quotient.eq,
        Submodule.mem_smul_top_iff (I := 𝓂[K])
          (𝓂[K] ^ (n + 1) : Submodule 𝒪[K] 𝒪[K])]
      
      
      change
        (unitFiltrationDifference n (x * y) : 𝒪[K]) -
            ((unitFiltrationDifference n x : 𝒪[K]) +
              (unitFiltrationDifference n y : 𝒪[K])) ∈
          𝓂[K] • (𝓂[K] ^ (n + 1) : Submodule 𝒪[K] 𝒪[K])
      rw [smul_eq_mul, coe_unitFiltrationDifference, coe_unitFiltrationDifference,
        coe_unitFiltrationDifference, map_mul]
      have hx := (unitFiltrationDifference n x).prop
      have hy := (unitFiltrationDifference n y).prop
      have hx' : (unitFiltrationToIntegerUnits (n + 1) x : 𝒪[K]) - 1 ∈
          𝓂[K] ^ (n + 1) := by
        simpa only [coe_unitFiltrationDifference] using hx
      have hy' : (unitFiltrationToIntegerUnits (n + 1) y : 𝒪[K]) - 1 ∈
          𝓂[K] ^ (n + 1) := by
        simpa only [coe_unitFiltrationDifference] using hy
      have hxy :
          ((unitFiltrationToIntegerUnits (n + 1) x : 𝒪[K]) - 1) *
              ((unitFiltrationToIntegerUnits (n + 1) y : 𝒪[K]) - 1) ∈ 𝓂[K] ^ (n + 2) := by
        have hn : n + 2 ≤ (n + 1) + (n + 1) := by omega
        apply Ideal.pow_le_pow_right hn
        simpa only [← pow_add] using Ideal.mul_mem_mul hx' hy'
      rw [pow_succ'] at hxy
      convert hxy using 1
      simp only [Units.val_mul]
      ring
    have hmul :=
      congrArg (fun z : MaximalIdealGraded K (n + 1) ↦ Multiplicative.ofAdd z) hquot
    rw [Submodule.Quotient.mk_add, ofAdd_add] at hmul
    exact hmul
@[simp]
theorem unitFiltrationToMaximalIdealGraded_apply (n : ℕ)
    (x : unitFiltration K (n + 1)) :
    unitFiltrationToMaximalIdealGraded n x =
      Multiplicative.ofAdd (Submodule.Quotient.mk (unitFiltrationDifference n x)) :=
  (rfl)
theorem ker_unitFiltrationToMaximalIdealGraded (n : ℕ) :
    (unitFiltrationToMaximalIdealGraded (K := K) n).ker =
      (unitFiltration K (n + 2)).subgroupOf (unitFiltration K (n + 1)) := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  rw [unitFiltrationToMaximalIdealGraded_apply, ofAdd_eq_one,
    Submodule.Quotient.mk_eq_zero]
  
  have hxmap : Units.map (Subring.subtype 𝒪[K]).toMonoidHom
      (unitFiltrationToIntegerUnits (n + 1) x) = (x : Kˣ) :=
    unitsMap_subtype_unitFiltrationToIntegerUnits (n + 1) x
  constructor
  · intro h
    rw [← hxmap, mem_unitFiltration_succ_congr]
    have h' := (Submodule.mem_smul_top_iff 𝓂[K]
      (𝓂[K] ^ (n + 1) : Submodule 𝒪[K] 𝒪[K]) (unitFiltrationDifference n x)).mp h
    simpa only [coe_unitFiltrationDifference, smul_eq_mul, pow_succ'] using h'
  · intro h
    rw [← hxmap, mem_unitFiltration_succ_congr] at h
    apply (Submodule.mem_smul_top_iff 𝓂[K]
      (𝓂[K] ^ (n + 1) : Submodule 𝒪[K] 𝒪[K]) (unitFiltrationDifference n x)).mpr
    simpa only [coe_unitFiltrationDifference, smul_eq_mul, pow_succ'] using h
theorem unitFiltrationToMaximalIdealGraded_surjective (n : ℕ) :
    Function.Surjective (unitFiltrationToMaximalIdealGraded (K := K) n) := by
  intro z
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z.toAdd
  have ha : (a : 𝒪[K]) ∈ 𝓂[K] :=
    Ideal.pow_le_self (Nat.succ_ne_zero n) a.prop
  have hu : IsUnit (1 + (a : 𝒪[K])) := by
    simpa only [sub_neg_eq_add] using
      IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
        ((IsLocalRing.mem_maximalIdeal _).mp (neg_mem ha))
  let u : 𝒪[K]ˣ := hu.unit
  have hu_spec : (u : 𝒪[K]) = 1 + (a : 𝒪[K]) := hu.unit_spec
  let x : unitFiltration K (n + 1) :=
    ⟨Units.map (Subring.subtype 𝒪[K]).toMonoidHom u,
      (mem_unitFiltration_succ_congr n u).mpr (by
        rw [hu_spec, add_sub_cancel_left]
        exact a.prop)⟩
  have hinter : unitFiltrationToIntegerUnits (n + 1) x = u := by
    apply Units.ext
    apply Subtype.ext
    simp only [coe_unitFiltrationToIntegerUnits, x, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, Subring.coe_subtype]
    try rfl
  refine ⟨x, ?_⟩
  
  change Submodule.Quotient.mk (unitFiltrationDifference n x) = Submodule.Quotient.mk a
  rw [Submodule.Quotient.eq]
  have hdiff : unitFiltrationDifference n x = a := by
    apply Subtype.ext
    simp only [coe_unitFiltrationDifference, hinter, hu_spec]
    ring
  rw [hdiff, sub_self]
  exact Submodule.zero_mem _
noncomputable def unitFiltrationGradedSuccEquivMaximalIdealGraded (n : ℕ) :
    UnitFiltrationGraded K (n + 1) ≃* Multiplicative (MaximalIdealGraded K (n + 1)) :=
  QuotientGroup.liftEquiv
    ((unitFiltration K (n + 2)).subgroupOf (unitFiltration K (n + 1)))
    (unitFiltrationToMaximalIdealGraded_surjective (K := K) n)
    (ker_unitFiltrationToMaximalIdealGraded (K := K) n).symm
noncomputable def unitFiltrationGradedSuccEquivResidueField (n : ℕ) :
    Additive (UnitFiltrationGraded K (n + 1)) ≃+ 𝓀[K] :=
  (unitFiltrationGradedSuccEquivMaximalIdealGraded (K := K) n).toAdditive.trans <|
    (AddEquiv.additiveMultiplicative (MaximalIdealGraded K (n + 1))).trans <|
      (Ideal.quotEquivPowQuotPowSucc
        (I := 𝓂[K]) (IsPrincipalIdealRing.principal 𝓂[K])
        (IsDiscreteValuationRing.not_a_field 𝒪[K]) (n + 1)).toAddEquiv.symm
theorem natCard_unitFiltrationGraded_succ (n : ℕ) :
    Nat.card (UnitFiltrationGraded K (n + 1)) = Nat.card 𝓀[K] :=
  Nat.card_congr (unitFiltrationGradedSuccEquivResidueField (K := K) n).toEquiv
theorem relIndex_unitFiltration_succ_succ (n : ℕ) :
    (unitFiltration K (n + 2)).relIndex (unitFiltration K (n + 1)) = Nat.card 𝓀[K] := by
  rw [Subgroup.relIndex, Subgroup.index]
  simpa only [UnitFiltrationGraded] using natCard_unitFiltrationGraded_succ (K := K) n
theorem relIndex_unitFiltration_add_succ_succ (m n : ℕ) :
    (unitFiltration K (m + n + 1)).relIndex (unitFiltration K (m + 1)) =
      (Nat.card 𝓀[K]) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.add_succ]
      calc
        (unitFiltration K (m + n + 2)).relIndex (unitFiltration K (m + 1)) =
            (unitFiltration K (m + n + 2)).relIndex (unitFiltration K (m + n + 1)) *
              (unitFiltration K (m + n + 1)).relIndex (unitFiltration K (m + 1)) :=
          (Subgroup.relIndex_mul_relIndex _ _ _
            (unitFiltration_antitone (K := K) (by omega : m + n + 1 ≤ m + n + 2))
            (unitFiltration_antitone (K := K) (by omega : m + 1 ≤ m + n + 1))).symm
        _ = (Nat.card 𝓀[K]) ^ (n + 1) := by
          rw [relIndex_unitFiltration_succ_succ, ih, pow_succ']
noncomputable instance unitFiltration_isFiniteRelIndex_succ (m n : ℕ) :
    (unitFiltration K m).IsFiniteRelIndex (unitFiltration K (n + 1)) := by
  rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero]
  rcases le_or_gt m (n + 1) with h | h
  · rw [Subgroup.relIndex_eq_one.mpr (unitFiltration_antitone h)]
    exact one_ne_zero
  · obtain ⟨k, rfl⟩ : ∃ k, m = n + k + 1 := ⟨m - n - 1, by omega⟩
    rw [relIndex_unitFiltration_add_succ_succ]
    exact pow_ne_zero k Nat.card_pos.ne'
end TauCeti
end
end

-- TauCeti.NumberTheory.LocalField.MultiplicativeGroup
section
section
open _root_.IsLocalRing ValuativeRel IsNonarchimedeanLocalField
namespace TauCeti
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
@[simp]
theorem normalizedValuation_integerUnits (u : 𝒪[K]ˣ) :
    normalizedValuation K (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u) = 1 := by
  rw [← MonoidHom.mem_ker, ker_normalizedValuation]
  exact mem_unitFiltration_iff_exists.mpr ⟨u, by simp, rfl⟩
section Uniformizer
variable {π : 𝒪[K]}
end Uniformizer
section Teichmuller
end Teichmuller
end TauCeti
end
end

-- TauCeti.NumberTheory.LocalField.UnitFiltration.Pow.Basic
section
open Filter Topology ValuativeRel IsNonarchimedeanLocalField
namespace TauCeti
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
private theorem valuation_one_add_pow_sub_sub_le {p : ℕ} (hp : p.Prime) (hpK : (p : K) ≠ 0)
    {π : 𝒪[K]} (hπ : Irreducible π) {i : ℕ} (hi : natCastValuation K p hpK < (p - 1) * i)
    {x : K} (hx : valuation K x ≤ valuation K (π : K) ^ i) :
    valuation K ((1 + x) ^ p - 1 - p * x) ≤ valuation K (p * x) * valuation K (π : K) := by
  set γ := valuation K (π : K)
  set e := natCastValuation K p hpK
  have hγ1 : γ < 1 := Valuation.integer.v_irreducible_lt_one hπ
  have hγ0 : 0 < γ := Valuation.integer.v_irreducible_pos hπ
  have hi0 : i ≠ 0 := by rintro rfl; simp at hi
  have hvp : valuation K (p : K) = γ ^ e := valuation_natCast_eq_pow hπ p hpK
  have hxγ : valuation K x ≤ γ :=
    hx.trans (pow_le_of_le_one hγ0.le hγ1.le hi0)
  have hx1 : valuation K x ≤ 1 := hxγ.trans hγ1.le
  
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have hexp : (1 + x) ^ (m + 2) - 1 - ((m + 2 : ℕ) : K) * x =
      ∑ k ∈ Finset.range (m + 1), x ^ (k + 2) * ((m + 2).choose (k + 2) : K) := by
    rw [add_comm (1 : K) x, add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, zero_add,
      pow_one, Nat.choose_one_right]
    ring
  rw [hexp]
  refine (valuation K).map_sum_le fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [map_mul, map_pow, map_mul, hvp]
  rcases Nat.lt_or_ge (k + 2) (m + 2) with hkp | hkp
  · 
    obtain ⟨c, hc⟩ := hp.dvd_choose_self (k := k + 2) (by omega) hkp
    have hc1 : valuation K (c : K) ≤ 1 :=
      (Valuation.mem_integer_iff _ _).mp (natCast_mem 𝒪[K] c)
    have hchoose : valuation K ((m + 2).choose (k + 2) : K) ≤ γ ^ e := by
      rw [hc, Nat.cast_mul, map_mul, hvp]
      exact mul_le_of_le_one_right' hc1
    calc valuation K x ^ (k + 2) * valuation K ((m + 2).choose (k + 2) : K)
        ≤ valuation K x * γ * γ ^ e := by
          rw [pow_add, pow_two]
          refine mul_le_mul' ?_ hchoose
          calc valuation K x ^ k * (valuation K x * valuation K x)
              ≤ 1 * (valuation K x * γ) :=
                mul_le_mul' (pow_le_one₀ zero_le hx1) (mul_le_mul_right hxγ _)
            _ = valuation K x * γ := one_mul _
      _ = γ ^ e * valuation K x * γ := by ac_rfl
  · 
    obtain rfl : k = m := by omega
    calc valuation K x ^ (k + 2) * valuation K ((k + 2).choose (k + 2) : K)
        = valuation K x * valuation K x ^ (k + 1) := by
          rw [Nat.choose_self, Nat.cast_one, map_one, mul_one, pow_succ']
      _ ≤ valuation K x * (γ ^ i) ^ (k + 1) :=
          mul_le_mul_right (pow_le_pow_left₀ zero_le hx _) _
      _ ≤ valuation K x * γ ^ (e + 1) := by
          rw [← pow_mul]
          refine mul_le_mul_right (pow_le_pow_of_le_one hγ0.le hγ1.le ?_) _
          have : e < (k + 1) * i := by simpa [e] using hi
          nlinarith
      _ = γ ^ e * valuation K x * γ := by rw [pow_succ]; ac_rfl
private theorem map_powMonoidHom_unitFiltration_le_of_prime {p : ℕ} (hp : p.Prime)
    (hpK : (p : K) ≠ 0) {i : ℕ} (hi : natCastValuation K p hpK < (p - 1) * i) :
    (unitFiltration K i).map (powMonoidHom p) ≤
      unitFiltration K (i + natCastValuation K p hpK) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  set γ := valuation K (π : K)
  set e := natCastValuation K p hpK
  have hγ1 : γ < 1 := Valuation.integer.v_irreducible_lt_one hπ
  have hi0 : i ≠ 0 := by
    rintro rfl
    simp at hi
  rintro _ ⟨u, hu, rfl⟩
  rw [SetLike.mem_coe, mem_unitFiltration_iff_valuation_sub_one_le hi0 hπ] at hu
  rw [powMonoidHom_apply, mem_unitFiltration_iff_valuation_sub_one_le (by omega) hπ]
  have hr := valuation_one_add_pow_sub_sub_le hp hpK hπ hi hu
  have hpx : valuation K (p * ((u : K) - 1)) ≤ γ ^ (i + e) := by
    rw [map_mul, valuation_natCast_eq_pow hπ p hpK, pow_add, mul_comm]
    exact mul_le_mul_left hu _
  have hsplit : ((u ^ p : Kˣ) : K) - 1 =
      p * ((u : K) - 1) + ((1 + ((u : K) - 1)) ^ p - 1 - p * ((u : K) - 1)) := by
    push_cast
    ring
  rw [hsplit]
  exact (valuation K).map_add_le hpx
    (hr.trans ((mul_le_of_le_one_right' hγ1.le).trans hpx))
private theorem unitFiltration_le_map_powMonoidHom_sup_of_prime {p : ℕ} (hp : p.Prime)
    (hpK : (p : K) ≠ 0) {j : ℕ} (hj : natCastValuation K p hpK < (p - 1) * j) :
    unitFiltration K (j + natCastValuation K p hpK) ≤
      (unitFiltration K j).map (powMonoidHom p) ⊔
        unitFiltration K (j + natCastValuation K p hpK + 1) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  set γ := valuation K (π : K)
  set e := natCastValuation K p hpK
  have hγ1 : γ < 1 := Valuation.integer.v_irreducible_lt_one hπ
  have hγ0 : 0 < γ := Valuation.integer.v_irreducible_pos hπ
  have hj0 : j ≠ 0 := by
    rintro rfl
    simp at hj
  have hvp : valuation K (p : K) = γ ^ e := valuation_natCast_eq_pow hπ p hpK
  have hvp0 : 0 < valuation K (p : K) := by
    rw [hvp]
    exact pow_pos hγ0 e
  intro w hw
  rw [mem_unitFiltration_iff_valuation_sub_one_le (by omega) hπ] at hw
  
  set x : K := ((w : K) - 1) / p with hx_def
  have hx : valuation K x ≤ γ ^ j := by
    rw [hx_def, map_div₀, div_le_iff₀ hvp0, hvp, ← pow_add]
    exact hw
  have hxγ : valuation K x < 1 :=
    hx.trans_lt (pow_lt_one₀ hγ0.le hγ1 hj0)
  have hu1 : valuation K (1 + x) = 1 := (valuation K).map_one_add_of_lt hxγ
  have hu0 : (1 + x : K) ≠ 0 := by
    intro h
    simp [h] at hu1
  set u : Kˣ := Units.mk0 (1 + x) hu0
  have hu : u ∈ unitFiltration K j := by
    rw [mem_unitFiltration_iff_valuation_sub_one_le hj0 hπ]
    simpa [u] using hx
  have hr := valuation_one_add_pow_sub_sub_le hp hpK hπ hj hx
  have hpx : (p : K) * x = (w : K) - 1 := by
    rw [hx_def]
    field_simp
  refine Subgroup.mem_sup.mpr ⟨u ^ p, ⟨u, hu, rfl⟩, (u ^ p)⁻¹ * w, ?_, by group⟩
  rw [mem_unitFiltration_iff_valuation_sub_one_le (by omega) hπ]
  
  have hup : valuation K ((u : K) ^ p) = 1 := by
    rw [map_pow]
    simp [u, hu1]
  have hdiff : (((u ^ p)⁻¹ * w : Kˣ) : K) - 1 =
      -((1 + x) ^ p - 1 - p * x) * ((u : K) ^ p)⁻¹ := by
    have hw' : (w : K) = p * x + 1 := by rw [hpx]; ring
    have h0 : (1 + x) ^ p ≠ 0 := pow_ne_zero _ hu0
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, u,
      Units.val_mk0, hw']
    field_simp
    ring
  rw [hdiff, map_mul, map_inv₀, hup, inv_one, mul_one, Valuation.map_neg, pow_succ]
  refine hr.trans (mul_le_mul_left ?_ _)
  rw [hpx]
  exact hw
theorem map_powMonoidHom_unitFiltration_of_prime {p : ℕ} (hp : p.Prime) (hpK : (p : K) ≠ 0)
    {i : ℕ} (hi : natCastValuation K p hpK < (p - 1) * i) :
    (unitFiltration K i).map (powMonoidHom p) =
      unitFiltration K (i + natCastValuation K p hpK) := by
  set e := natCastValuation K p hpK
  set P := (unitFiltration K i).map (powMonoidHom p)
  have hP : IsClosed (P : Set Kˣ) := by
    simpa [P, Subgroup.coe_map] using
      ((isCompact_unitFiltration i).image (continuous_pow p)).isClosed
  refine le_antisymm (map_powMonoidHom_unitFiltration_le_of_prime hp hpK hi)
    (unitFiltration_le_of_isClosed_of_le_sup hP ?_)
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hstep := unitFiltration_le_map_powMonoidHom_sup_of_prime hp hpK (j := i + k)
    (hi.trans_le (Nat.mul_le_mul_left _ (Nat.le_add_right i k)))
  have hmono : (unitFiltration K (i + k)).map (powMonoidHom p) ≤ P :=
    Subgroup.map_mono (unitFiltration_antitone (Nat.le_add_right i k))
  
  rw [Nat.add_right_comm i k e] at hstep
  exact hstep.trans (sup_le_sup_right hmono _)
theorem disjoint_rootsOfUnity_unitFiltration_of_prime {p : ℕ} (hp : p.Prime) (hpK : (p : K) ≠ 0)
    {i : ℕ} (hi : natCastValuation K p hpK < (p - 1) * i) :
    Disjoint (rootsOfUnity p K) (unitFiltration K i) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hγ1 : valuation K (π : K) < 1 := Valuation.integer.v_irreducible_lt_one hπ
  have hi0 : i ≠ 0 := by
    rintro rfl
    simp at hi
  refine Subgroup.disjoint_def.mpr fun {u} hup hu ↦ ?_
  rw [mem_unitFiltration_iff_valuation_sub_one_le hi0 hπ] at hu
  have hr := valuation_one_add_pow_sub_sub_le hp hpK hπ hi hu
  have hpow : (u : K) ^ p = 1 := by
    simpa using congrArg Units.val ((mem_rootsOfUnity p u).mp hup)
  
  have hrem : (1 + ((u : K) - 1)) ^ p - 1 - p * ((u : K) - 1) = -(p * ((u : K) - 1)) := by
    rw [add_sub_cancel, hpow]
    ring
  rw [hrem, Valuation.map_neg] at hr
  have h0 : valuation K (p * ((u : K) - 1)) = 0 := by
    by_contra h
    exact (mul_lt_of_lt_one_right (zero_lt_iff.mpr h) hγ1).not_ge hr
  rw [Valuation.zero_iff, mul_eq_zero, sub_eq_zero] at h0
  exact Units.ext (h0.resolve_left hpK)
theorem map_powMonoidHom_unitFiltration {n : ℕ} (hn : (n : K) ≠ 0) {i : ℕ}
    (hi : ∀ p : ℕ, p.Prime → ∀ hpK : (p : K) ≠ 0, p ∣ n →
      natCastValuation K p hpK < (p - 1) * i) :
    (unitFiltration K i).map (powMonoidHom n) = unitFiltration K (i + natCastValuation K n hn) := by
  induction n using Nat.recOnMul generalizing i with
  | zero => simp at hn
  | one =>
    rw [natCastValuation_one, add_zero]
    ext x
    simp
  | prime p hp => exact map_powMonoidHom_unitFiltration_of_prime hp hn (hi p hp hn dvd_rfl)
  | mul a b iha ihb =>
    have ha : (a : K) ≠ 0 := left_ne_zero_of_mul (by simpa using hn)
    have hb : (b : K) ≠ 0 := right_ne_zero_of_mul (by simpa using hn)
    rw [natCastValuation_mul K ha hb]
    have hcomp : (powMonoidHom (a * b) : Kˣ →* Kˣ) = (powMonoidHom b).comp (powMonoidHom a) := by
      ext
      simp [pow_mul]
    
    rw [hcomp, ← Subgroup.map_map,
      iha ha fun p hp hpK hpa ↦ hi p hp hpK (hpa.mul_right b),
      ihb hb fun p hp hpK hpb ↦ (hi p hp hpK (hpb.mul_left a)).trans_le
        (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)), add_assoc]
theorem unitFiltration_le_range_powMonoidHom {n : ℕ} (hn : (n : K) ≠ 0) {i : ℕ}
    (hi : ∀ p : ℕ, p.Prime → ∀ hpK : (p : K) ≠ 0, p ∣ n →
      natCastValuation K p hpK < (p - 1) * i) :
    unitFiltration K (i + natCastValuation K n hn) ≤ (powMonoidHom n : Kˣ →* Kˣ).range :=
  (map_powMonoidHom_unitFiltration hn hi).symm.le.trans (Subgroup.map_le_range _ _)
theorem disjoint_rootsOfUnity_unitFiltration {n : ℕ} (hn : (n : K) ≠ 0) {i : ℕ}
    (hi : ∀ p : ℕ, p.Prime → ∀ hpK : (p : K) ≠ 0, p ∣ n →
      natCastValuation K p hpK < (p - 1) * i) :
    Disjoint (rootsOfUnity n K) (unitFiltration K i) := by
  induction n using Nat.recOnMul generalizing i with
  | zero => simp at hn
  | one => simp
  | prime p hp => exact disjoint_rootsOfUnity_unitFiltration_of_prime hp hn (hi p hp hn dvd_rfl)
  | mul a b iha ihb =>
    have ha : (a : K) ≠ 0 := left_ne_zero_of_mul (by simpa using hn)
    have hb : (b : K) ≠ 0 := right_ne_zero_of_mul (by simpa using hn)
    have hia : ∀ p : ℕ, p.Prime → ∀ hpK : (p : K) ≠ 0, p ∣ a →
        natCastValuation K p hpK < (p - 1) * i :=
      fun p hp hpK hpa ↦ hi p hp hpK (hpa.mul_right b)
    refine Subgroup.disjoint_def.mpr fun {u} hu hui ↦ ?_
    
    have hua : u ^ a ∈ unitFiltration K (i + natCastValuation K a ha) :=
      (map_powMonoidHom_unitFiltration ha hia).le ⟨u, hui, rfl⟩
    have hub : u ^ a ∈ rootsOfUnity b K := by
      rw [mem_rootsOfUnity, ← pow_mul]
      exact (mem_rootsOfUnity _ u).mp hu
    have h1 : u ^ a = 1 := Subgroup.disjoint_def.mp (ihb hb fun p hp hpK hpb ↦
      (hi p hp hpK (hpb.mul_left a)).trans_le (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
      hub hua
    exact Subgroup.disjoint_def.mp (iha ha hia) ((mem_rootsOfUnity a u).mpr h1) hui
end TauCeti
end

-- TauCeti.GroupTheory.Index.Two
section
namespace TauCeti
variable {G : Type*} [Group G] {N : Subgroup G}
end TauCeti
namespace Subgroup
section MulMem
variable {G : Type*} [Group G] {H : Subgroup G}
end MulMem
variable {G : Type*} [Group G] (N : Subgroup G)
variable {N}
end Subgroup
end

-- TauCeti.RingTheory.Norm.CharpolyRev
section
open Polynomial
namespace TauCeti
variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
theorem Algebra.eval_charpolyRev_leftMulMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R S) (w : S) (t : R) :
    (Algebra.leftMulMatrix b w).charpolyRev.eval t = Algebra.norm R (1 - t • w) := by
  simp [Matrix.charpolyRev, eval_det, ← Matrix.smul_eq_mul_diagonal,
    Algebra.norm_eq_matrix_det b]
end TauCeti
end

-- TauCeti.RingTheory.Norm.Henselian
section
open _root_.IsLocalRing Polynomial
namespace TauCeti
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Free R S] [Module.Finite R S]
theorem Algebra.exists_norm_eq_of_norm_sub_mem {I : Ideal R} [HenselianRing R I] {w : S}
    (hw : IsUnit w) (htr : IsUnit (Algebra.trace R S w)) {a : S} {v : R} (hv : IsUnit v)
    (hav : Algebra.norm R a - v ∈ I) :
    ∃ y : S, Algebra.norm R y = v ∧ y - a ∈ I.map (algebraMap R S) := by
  
  
  
  
  
  
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨a, Subsingleton.elim _ _, by simp⟩
  classical
  let b := Module.Free.chooseBasis R S
  let n := Fintype.card (Module.Free.ChooseBasisIndex R S)
  
  
  let M := Algebra.leftMulMatrix b w
  have hM : IsUnit M := hw.map (Algebra.leftMulMatrix b)
  have htrM : Algebra.trace R S w = M.trace := Algebra.trace_eq_matrix_trace b w
  
  
  obtain ⟨κ, hκ⟩ : IsUnit ((-1) ^ n * Ring.inverse M.det) :=
    (isUnit_neg_one.pow n).mul (isUnit_ringInverse.2 ((Matrix.isUnit_iff_isUnit_det M).1 hM))
  set Q := M⁻¹.charpoly with hQ
  have hQP : Q = C (κ : R) * M.charpolyRev := by
    rw [hQ, Matrix.charpoly_inv M hM, hκ]
    simp [n]
  have hQ0 : Q.eval 0 = κ := by rw [hQP, eval_mul, eval_C, Matrix.eval_charpolyRev, mul_one]
  have hQ1 : Q.coeff 1 = κ * -M.trace := by
    rw [hQP, coeff_C_mul, Matrix.coeff_charpolyRev_eq_neg_trace]
  
  
  let := isLocalHom_of_le_jacobson_bot I (HenselianRing.jac (I := I))
  obtain ⟨ν, hν⟩ : IsUnit (Algebra.norm R a) :=
    (isUnit_map_iff (Ideal.Quotient.mk I) _).mp (by rw [Ideal.Quotient.eq.mpr hav]; exact hv.map _)
  
  let f := Q - C (κ * (v * (ν⁻¹ : Rˣ)))
  have hf : f.Monic := (Matrix.charpoly_monic _).sub_of_left <| degree_C_le.trans_lt <| by
    rw [Matrix.charpoly_degree_eq_dim]
    refine WithBot.coe_pos.2 (Fintype.card_pos_iff.2 ?_)
    
    rcases isEmpty_or_nonempty (Module.Free.ChooseBasisIndex R S) with h | h
    · simp [htrM, Matrix.trace] at htr
    · exact h
  obtain ⟨t, ht, htI⟩ := HenselianRing.is_henselian f hf 0
    (by
      have : f.eval 0 = κ * (ν⁻¹ : Rˣ) * (Algebra.norm R a - v) := by
        simp only [f, eval_sub, eval_C, hQ0, ← hν]
        linear_combination (-(κ : R)) * ν.inv_mul
      rw [this]
      exact Ideal.mul_mem_left _ _ hav)
    (by
      simp only [f, derivative_sub, derivative_C, sub_zero, ← coeff_zero_eq_eval_zero,
        coeff_derivative, zero_add, Nat.cast_zero, mul_one, hQ1]
      exact (κ.isUnit.mul (htrM ▸ htr).neg).map (Ideal.Quotient.mk I))
  refine ⟨a * (1 - t • w), ?_, ?_⟩
  · have hroot : κ * Algebra.norm R (1 - t • w) = κ * (v * (ν⁻¹ : Rˣ)) := by
      rw [← Algebra.eval_charpolyRev_leftMulMatrix b, ← eval_C_mul (a := (κ : R)), ← hQP]
      simpa [f, sub_eq_zero] using ht
    rw [map_mul, κ.mul_right_inj.1 hroot, ← hν, mul_comm, Units.inv_mul_cancel_right]
  · have ht' : t ∈ I := by simpa using htI
    rw [mul_sub, mul_one, sub_sub_cancel_left, Algebra.smul_def]
    exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ht')))
end TauCeti
end

-- TauCeti.Algebra.Group.PowMonoidHom
section
namespace TauCeti
theorem square_eq_range_powMonoidHom {G : Type*} [CommGroup G] :
    Subgroup.square G = (powMonoidHom 2 : G →* G).range := by
  ext g
  rw [Subgroup.mem_square, MonoidHom.mem_range]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h, by rw [powMonoidHom_apply, sq]⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h, by rw [powMonoidHom_apply, sq]⟩
end TauCeti
end

-- TauCeti.GroupTheory.Index.Map
section
open scoped Pointwise
namespace Subgroup
variable {G G' : Type*} [Group G] [Group G']
end Subgroup
namespace MonoidHom
variable {G G' : Type*} [Group G] [Group G']
theorem _root_.Subgroup.relIndex_mul_card {G : Type*} [Group G] {H K : Subgroup G} :
    H.relIndex K * Nat.card ↥(H ⊓ K) = Nat.card K := by
  rw [← Subgroup.inf_relIndex_right, Subgroup.relIndex,
    ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show H ⊓ K ≤ K from inf_le_right)).toEquiv]
  exact Subgroup.index_mul_card _

theorem index_range_mul_index_mul_card_inf_ker (f : G →* G') (H : Subgroup G) :
    f.range.index * H.index * Nat.card ↥(H ⊓ f.ker) = (H.map f).index * Nat.card f.ker := by
  
  rw [H.index_map f, ← Subgroup.relIndex_mul_index (le_sup_left : H ≤ H ⊔ f.ker),
    Subgroup.relIndex_sup_of_le_normalizer Subgroup.le_normalizer_of_normal,
    ← Subgroup.relIndex_mul_card (H := H) (K := f.ker)]
  ac_rfl
end MonoidHom
end

-- TauCeti.GroupTheory.Index.NSmul
section
section
open Module
namespace Subgroup
variable {G : Type*} [CommGroup G]
theorem subgroupOf_ker_powMonoidHom (U : Subgroup G) (n : ℕ) :
    (powMonoidHom (α := G) n).ker.subgroupOf U = (powMonoidHom (α := U) n).ker := by
  ext
  simp [mem_subgroupOf, Subtype.ext_iff]
theorem index_range_pow_mul_card_ker (U : Subgroup G) [U.FiniteIndex] (n : ℕ) :
    (powMonoidHom (α := G) n).range.index * Nat.card (powMonoidHom (α := U) n).ker =
      Nat.card (powMonoidHom (α := G) n).ker * (powMonoidHom (α := U) n).range.index := by
  set φG := powMonoidHom (α := G) n
  set φU := powMonoidHom (α := U) n
  
  have hBU : U.map φG ≤ U := by
    rintro _ ⟨u, hu, rfl⟩
    exact U.pow_mem hu n
  have hmap : (U.map φG).index = φU.range.index * U.index := by
    rw [← relIndex_mul_index hBU, relIndex, subgroupOf_map_powMonoidHom_eq_range]
  
  have hker : Nat.card ↥(U ⊓ φG.ker) = Nat.card φU.ker := by
    rw [inf_comm, ← subgroupOf_map_subtype, card_map_of_injective U.subtype_injective,
      subgroupOf_ker_powMonoidHom]
  
  have h := φG.index_range_mul_index_mul_card_inf_ker U
  rw [hmap, hker] at h
  refine mul_right_cancel₀ (FiniteIndex.index_ne_zero (H := U)) ?_
  calc φG.range.index * Nat.card φU.ker * U.index
      = φG.range.index * U.index * Nat.card φU.ker := by ac_rfl
    _ = φU.range.index * U.index * Nat.card φG.ker := h
    _ = Nat.card φG.ker * φU.range.index * U.index := by ac_rfl
end Subgroup
namespace MulEquiv
variable {G H : Type*} [CommGroup G] [CommGroup H]
lemma map_ker_powMonoidHom (e : G ≃* H) (n : ℕ) :
    ((powMonoidHom n : G →* G).ker).map e.toMonoidHom = (powMonoidHom n : H →* H).ker := by
  ext x
  rw [Subgroup.mem_map_equiv]
  simp only [MonoidHom.mem_ker, powMonoidHom_apply]
  rw [← map_pow, EmbeddingLike.map_eq_one_iff]
theorem card_ker_powMonoidHom (e : G ≃* H) (n : ℕ) :
    Nat.card (powMonoidHom n : G →* G).ker = Nat.card (powMonoidHom n : H →* H).ker := by
  rw [← e.map_ker_powMonoidHom n]
  exact Nat.card_congr (Subgroup.equivMapOfInjective _ e.toMonoidHom e.injective).toEquiv
theorem index_range_powMonoidHom (e : G ≃* H) (n : ℕ) :
    (powMonoidHom n : G →* G).range.index = (powMonoidHom n : H →* H).range.index := by
  rw [← e.map_range_powMonoidHom n, Subgroup.index_map_equiv]
end MulEquiv
namespace AddEquiv
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
lemma map_ker_nsmulAddMonoidHom (e : G ≃+ H) (n : ℕ) :
    ((nsmulAddMonoidHom n : G →+ G).ker).map e.toAddMonoidHom = (nsmulAddMonoidHom n : H →+ H).ker := by
  ext x
  rw [AddSubgroup.mem_map_equiv]
  simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
  rw [← map_nsmul, EmbeddingLike.map_eq_zero_iff]
theorem card_ker_nsmulAddMonoidHom (e : G ≃+ H) (n : ℕ) :
    Nat.card (nsmulAddMonoidHom n : G →+ G).ker = Nat.card (nsmulAddMonoidHom n : H →+ H).ker := by
  rw [← e.map_ker_nsmulAddMonoidHom n]
  exact Nat.card_congr (AddSubgroup.equivMapOfInjective _ e.toAddMonoidHom e.injective).toEquiv
theorem index_range_nsmulAddMonoidHom (e : G ≃+ H) (n : ℕ) :
    (nsmulAddMonoidHom n : G →+ G).range.index = (nsmulAddMonoidHom n : H →+ H).range.index := by
  rw [← e.map_range_nsmulAddMonoidHom n, AddSubgroup.index_map_equiv]
end AddEquiv

namespace AddSubgroup
open Module in
private theorem index_range_zero_nsmul (G : Type*) [AddCommGroup G] :
    (nsmulAddMonoidHom (α := G) 0).range.index =
      0 ^ finrank ℤ G * Nat.card (nsmulAddMonoidHom (α := G) 0).ker := by
  have h0 : nsmulAddMonoidHom (α := G) 0 = 0 := by ext; simp
  rw [h0, AddMonoidHom.range_zero, AddMonoidHom.ker_zero, AddSubgroup.index_bot,
    Nat.card_congr AddSubgroup.topEquiv.toEquiv]
  rcases finite_or_infinite G with hG | hG
  · simp [Module.IsTorsion.finrank_eq_zero
    (isAddTorsion_iff_isTorsion_int.mp (is_add_torsion_of_finite (G := G)))]
  · simp [Nat.card_eq_zero_of_infinite]
open scoped DirectSum in
theorem index_range_nsmul_of_fg (G : Type*) [AddCommGroup G] [AddGroup.FG G] (n : ℕ) :
    (nsmulAddMonoidHom (α := G) n).range.index =
      n ^ finrank ℤ G * Nat.card (nsmulAddMonoidHom (α := G) n).ker := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact index_range_zero_nsmul G
  obtain ⟨r, ι, fι, p, hp, e, ⟨eqv⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  have hne (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).pos.ne'⟩
  have hTfin : Finite (⨁ i, ZMod (p i ^ e i)) := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  have hidx : (nsmulAddMonoidHom (α := G) n).range.index
      = (nsmulAddMonoidHom (α := (Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) n).range.index :=
    AddEquiv.index_range_nsmulAddMonoidHom eqv n
  have hker : Nat.card (nsmulAddMonoidHom (α := G) n).ker
      = Nat.card (nsmulAddMonoidHom (α := (Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) n).ker :=
    eqv.card_ker_nsmulAddMonoidHom n
  have hrk : finrank ℤ G = r := by
    have h1 : Module.rank ℤ ((Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) = r := by
      set π := LinearMap.fst ℤ (Fin r →₀ ℤ) (⨁ i, ZMod (p i ^ e i))
      have h0 : Module.rank ℤ (LinearMap.ker π) = 0 := by
        rw [LinearMap.ker_fst, rank_range_of_injective _ LinearMap.inr_injective]
        exact Module.IsTorsion.rank_eq_zero
          (isAddTorsion_iff_isTorsion_int.mp is_add_torsion_of_finite)
      rw [← π.rank_range_add_rank_ker, LinearMap.range_eq_top.mpr Prod.fst_surjective, rank_top,
        rank_finsupp_self', Cardinal.mk_fin, h0, add_zero]
    rw [eqv.toIntLinearEquiv.finrank_eq]
    exact finrank_eq_of_rank_eq h1
  have hkerF : (nsmulAddMonoidHom (α := Fin r →₀ ℤ) n).ker = ⊥ :=
    (AddMonoidHom.ker_eq_bot_iff _).mpr
      (AddSubgroup.nsmulAddMonoidHom_injective_of_isTorsionFree hn)
  
  have hprod : nsmulAddMonoidHom (α := (Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) n =
      (nsmulAddMonoidHom (α := Fin r →₀ ℤ) n).prodMap
        (nsmulAddMonoidHom (α := ⨁ i, ZMod (p i ^ e i)) n) := by
    ext x <;> simp
  rw [hidx, hker, hrk, hprod, AddMonoidHom.range_prodMap, AddSubgroup.index_prod,
    AddSubgroup.index_range_nsmul, AddSubgroup.index_range,
    AddMonoidHom.ker_prodMap, Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv,
    Nat.card_prod, hkerF]
  simp
end AddSubgroup
namespace Subgroup
theorem index_range_powMonoidHom_of_fg (G : Type*) [CommGroup G] [Group.FG G] (n : ℕ) :
    (powMonoidHom (α := G) n).range.index =
      n ^ finrank ℤ (Additive G) * Nat.card (powMonoidHom (α := G) n).ker := by
  have h : (powMonoidHom (α := G) n).toAdditive = nsmulAddMonoidHom n := by
    ext x
    simp
  have := AddSubgroup.index_range_nsmul_of_fg (Additive G) n
  rwa [← h, MonoidHom.coe_toAdditive_range, MonoidHom.coe_toAdditive_ker,
    index_toAddSubgroup] at this
@[simp]
theorem index_range_powMonoidHom_prod {A B : Type*} [CommGroup A] [CommGroup B] (n : ℕ) :
    (powMonoidHom n : A × B →* A × B).range.index =
      (powMonoidHom n : A →* A).range.index * (powMonoidHom n : B →* B).range.index := by
  have : (powMonoidHom n : A × B →* A × B) = (powMonoidHom n).prodMap (powMonoidHom n) := by
    ext x <;> simp
  rw [this, MonoidHom.range_prodMap, index_prod]
theorem card_ker_powMonoidHom_prod {A B : Type*} [CommGroup A] [CommGroup B] (n : ℕ) :
    Nat.card (powMonoidHom n : A × B →* A × B).ker =
      Nat.card (powMonoidHom n : A →* A).ker * Nat.card (powMonoidHom n : B →* B).ker := by
  have : (powMonoidHom n : A × B →* A × B) = (powMonoidHom n).prodMap (powMonoidHom n) := by
    ext x <;> simp
  rw [this, MonoidHom.ker_prodMap, Nat.card_congr (prodEquiv _ _).toEquiv, Nat.card_prod]
end Subgroup
end
end

-- TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
section
open ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open scoped NNRat
namespace TauCeti
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
theorem card_powerClasses_eq_of_index_unitFiltration_one {n c : ℕ} (hn : n ≠ 0)
    (hV : (powMonoidHom n : unitFiltration K 1 →* unitFiltration K 1).range.index =
      Nat.card (powMonoidHom n : unitFiltration K 1 →* unitFiltration K 1).ker * c) :
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n * Nat.card (rootsOfUnity n K) * c := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  set μ := rootsOfUnity (Nat.card 𝓀[K] - 1) K
  set V := unitFiltration K 1
  have : Finite μ := .of_equiv _
    (TauCeti.rootsOfUnityAlgebraMulEquivUnitsResidueField
      𝒪[K] K).symm.toEquiv
  
  let e : Kˣ ≃* Multiplicative ℤ × μ × V :=
    (unitsEquivIntProd K ϖ hϖ).toMulEquiv.trans
      (MulEquiv.prodCongr (.refl _) (unitFiltrationZeroEquivProd K).toMulEquiv)
  
  have hZ : (powMonoidHom n : Multiplicative ℤ →* _).range.index = n := by
    have hker : (powMonoidHom n : Multiplicative ℤ →* _).ker = ⊥ := by
      ext
      simp [hn]
    simpa [hker, (AddEquiv.additiveMultiplicative ℤ).toIntLinearEquiv.finrank_eq] using
      Subgroup.index_range_powMonoidHom_of_fg (Multiplicative ℤ) n
  have hZker : Nat.card (powMonoidHom n : Multiplicative ℤ →* _).ker = 1 := by
    have : (powMonoidHom n : Multiplicative ℤ →* _).ker = ⊥ := by
      ext
      simp [hn]
    rw [this]
    simp
  
  have hμ : (powMonoidHom n : μ →* μ).range.index = Nat.card (powMonoidHom n : μ →* μ).ker :=
    Subgroup.index_range
  calc
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
        (powMonoidHom n : Kˣ →* Kˣ).range.index := (Subgroup.index_eq_card _).symm
    _ = n * (Nat.card (powMonoidHom n : μ →* μ).ker *
        Nat.card (powMonoidHom n : V →* V).ker) * c := by
      rw [e.index_range_powMonoidHom n, Subgroup.index_range_powMonoidHom_prod,
        Subgroup.index_range_powMonoidHom_prod, hZ, hμ, hV]
      ring
    _ = n * Nat.card (rootsOfUnity n K) * c := by
      rw [rootsOfUnity_eq_ker, e.card_ker_powMonoidHom n, Subgroup.card_ker_powMonoidHom_prod,
        Subgroup.card_ker_powMonoidHom_prod, hZker, one_mul]
theorem card_powerClasses {n : ℕ} (hn : (n : K) ≠ 0) :
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n * Nat.card (rootsOfUnity n K) * Nat.card 𝓀[K] ^ natCastValuation K n hn := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  set v := natCastValuation K n hn
  set G := unitFiltration K 1
  
  set U := (unitFiltration K (v + 1)).subgroupOf G
  
  have : (unitFiltration K (v + 1)).IsFiniteRelIndex G :=
    unitFiltration_isFiniteRelIndex_succ (v + 1) 0
  
  have hdepth : ∀ p : ℕ, p.Prime → ∀ hpK : (p : K) ≠ 0, p ∣ n →
      natCastValuation K p hpK < (p - 1) * (v + 1) := fun p hp hpK hpn ↦
    natCastValuation_lt_sub_one_mul_of_lt_of_dvd hn (Nat.lt_succ_self v) hp hpK hpn
  
  have hkerU : Nat.card (powMonoidHom n : U →* U).ker = 1 := by
    rw [Subgroup.card_eq_one, eq_bot_iff]
    intro x hx
    have h1 : ((x : G) : Kˣ) = 1 := Subgroup.disjoint_def.mp
      (disjoint_rootsOfUnity_unitFiltration hn hdepth)
      ((mem_rootsOfUnity n _).mpr
        (by simpa using congrArg (fun y : U ↦ ((y : G) : Kˣ)) (MonoidHom.mem_ker.mp hx)))
      x.2
    exact Subgroup.mem_bot.mpr (Subtype.ext (Subtype.ext h1))
  have hidxU : (powMonoidHom n : U →* U).range.index = Nat.card 𝓀[K] ^ v := by
    let f : U ≃* unitFiltration K (v + 1) :=
      Subgroup.subgroupOfEquivOfLe (unitFiltration_antitone (Nat.le_add_left 1 v))
    have hrel := relIndex_unitFiltration_add_succ_succ (K := K) v v
    rw [Subgroup.relIndex] at hrel
    
    have hdepth_eq : v + 1 + v = v + v + 1 := by omega
    rw [← Subgroup.index_map_equiv _ f, f.map_range_powMonoidHom n,
      ← Subgroup.subgroupOf_map_powMonoidHom_eq_range,
      map_powMonoidHom_unitFiltration hn hdepth, hdepth_eq, hrel]
  
  
  apply card_powerClasses_eq_of_index_unitFiltration_one hn0
  have h := Subgroup.index_range_pow_mul_card_ker U n
  rw [hkerU, mul_one, hidxU] at h
  exact h
theorem card_powerClasses_of_isUnit {n : ℕ} (hn : IsUnit (n : 𝒪[K])) :
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) = n * Nat.card (rootsOfUnity n K) := by
  have hnK := natCast_ne_zero_of_isUnit hn
  rw [card_powerClasses hnK, natCastValuation_eq_zero_of_isUnit K hnK hn, pow_zero, mul_one]
theorem card_squareClasses_of_isUnit (h2 : IsUnit (2 : 𝒪[K])) :
    Nat.card (Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) = 4 := by
  rw [card_powerClasses_of_isUnit (by exact_mod_cast h2),
    card_rootsOfUnity_two (two_ne_zero_of_isUnit_two h2)]
@[simp]
theorem card_squareClasses (h2 : (2 : K) ≠ 0) :
    Nat.card (Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) =
      4 * Nat.card 𝓀[K] ^ natCastValuation K 2 h2 := by
  rw [card_powerClasses h2, card_rootsOfUnity_two h2]
end TauCeti
end

-- TauCeti.Algebra.Quaternion.NormForm
section
section
open QuadraticMap
open scoped Quaternion
namespace QuaternionAlgebra
variable {R : Type*} [CommRing R] (c₁ c₂ c₃ : R)
def normForm : QuadraticForm R ℍ[R,c₁,c₂,c₃] :=
  ofPolar (fun x => (x * star x).re)
    (fun _ _ => by simp [re_mul]; ring)
    (fun _ _ _ => by simp [polar, re_mul]; ring)
    (fun _ _ _ => by simp [polar, re_mul]; ring)
theorem normForm_apply (x : ℍ[R,c₁,c₂,c₃]) : normForm c₁ c₂ c₃ x = (x * star x).re := (rfl)
theorem normForm_apply_coordinates (x : ℍ[R,c₁,c₂,c₃]) :
    normForm c₁ c₂ c₃ x = x.re ^ 2 + c₂ * x.re * x.imI - c₁ * x.imI ^ 2 - c₃ * x.imJ ^ 2
      - c₂ * c₃ * x.imJ * x.imK + c₁ * c₃ * x.imK ^ 2 := by
  simp [normForm_apply, re_mul]; ring
theorem self_mul_star (x : ℍ[R,c₁,c₂,c₃]) :
    x * star x = (normForm c₁ c₂ c₃ x : ℍ[R,c₁,c₂,c₃]) := by
  rw [normForm_apply]; exact mul_star_eq_coe x
theorem star_mul_self (x : ℍ[R,c₁,c₂,c₃]) :
    star x * x = (normForm c₁ c₂ c₃ x : ℍ[R,c₁,c₂,c₃]) := by
  rw [star_comm_self', self_mul_star]
@[simp]
theorem normForm_coe (r : R) : normForm c₁ c₂ c₃ (r : ℍ[R,c₁,c₂,c₃]) = r ^ 2 := by
  simp [normForm_apply, _root_.sq]
@[simp]
theorem normForm_mul (x y : ℍ[R,c₁,c₂,c₃]) :
    normForm c₁ c₂ c₃ (x * y) = normForm c₁ c₂ c₃ x * normForm c₁ c₂ c₃ y := by
  simp only [normForm_apply_coordinates, re_mul, imI_mul, imJ_mul, imK_mul]
  ring
theorem isUnit_iff_normForm_isUnit (x : ℍ[R,c₁,c₂,c₃]) :
    IsUnit x ↔ IsUnit (normForm c₁ c₂ c₃ x) := by
  refine ⟨fun ⟨u, hu⟩ => ?_, fun ⟨n, hn⟩ => ?_⟩
  · refine IsUnit.of_mul_eq_one (normForm c₁ c₂ c₃ ↑u⁻¹) ?_
    rw [← hu, ← normForm_mul, Units.mul_inv, ← coe_one, normForm_coe, one_pow]
  · refine ⟨⟨x, star x * ((n⁻¹ : Rˣ) : R), ?_, ?_⟩, rfl⟩
    · rw [← mul_assoc, self_mul_star, ← hn, ← coe_mul, Units.mul_inv, coe_one]
    · rw [mul_assoc, coe_commutes, ← mul_assoc, star_mul_self, ← hn, ← coe_mul, Units.mul_inv,
        coe_one]
theorem anisotropic_normForm_iff {K : Type*} [Field K] (c₁ c₂ c₃ : K) :
    (normForm c₁ c₂ c₃).Anisotropic ↔ ∀ x : ℍ[K,c₁,c₂,c₃], x ≠ 0 → IsUnit x := by
  simp only [Anisotropic, isUnit_iff_normForm_isUnit, isUnit_iff_ne_zero, ne_eq, not_imp_not]
section Diagonal
variable (a b : R)
end Diagonal
end QuaternionAlgebra
namespace Quaternion
variable {R : Type*} [CommRing R]
end Quaternion
end
end

-- TauCeti.Algebra.Quaternion.SquareSplit
section
open scoped Matrix Quaternion
namespace TauCeti
namespace QuaternionAlgebra
variable {R : Type*} [CommRing R]
private def secondSquareMatrixBasis (a b : R) :
    _root_.QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) R) a 0 (b ^ 2) where
  i := !![0, a; 1, 0]
  j := !![b, 0; 0, -b]
  k := !![0, -(a * b); b, 0]
  i_mul_i := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  j_mul_j := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  i_mul_j := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  j_mul_i := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
private theorem secondSquareMatrixBasis_liftHom_apply (a b : R) (q : ℍ[R,a,b ^ 2]) :
    (secondSquareMatrixBasis a b).liftHom q =
      !![q.re + b * q.imJ, a * q.imI - a * b * q.imK;
        q.imI + b * q.imK, q.re - b * q.imJ] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [secondSquareMatrixBasis, _root_.QuaternionAlgebra.Basis.lift,
      Algebra.algebraMap_eq_smul_one] <;> ring
variable [Invertible (2 : R)]
noncomputable def secondSquareEquivMatrix (a b : Rˣ) :
    ℍ[R,(a : R),(b : R) ^ 2] ≃ₐ[R] Matrix (Fin 2) (Fin 2) R where
  __ := (secondSquareMatrixBasis (a : R) (b : R)).liftHom
  invFun M :=
    ⟨⅟(2 : R) * (M 0 0 + M 1 1),
      ⅟(2 : R) * (((a⁻¹ : Rˣ) : R) * M 0 1 + M 1 0),
      ⅟(2 : R) * (((b⁻¹ : Rˣ) : R) * (M 0 0 - M 1 1)),
      ⅟(2 : R) * (((b⁻¹ : Rˣ) : R) * (M 1 0 - ((a⁻¹ : Rˣ) : R) * M 0 1))⟩
  left_inv q := by
    rw [AlgHom.toFun_eq_coe, secondSquareMatrixBasis_liftHom_apply]
    ext <;> simp <;> grind [invOf_mul_self, Units.inv_mul]
  right_inv M := by
    rw [AlgHom.toFun_eq_coe, secondSquareMatrixBasis_liftHom_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> grind [invOf_mul_self, Units.inv_mul]
noncomputable def firstSquareEquivMatrix (a b : Rˣ) :
    ℍ[R,(a : R) ^ 2,(b : R)] ≃ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  (_root_.QuaternionAlgebra.swapEquiv ((a : R) ^ 2) (b : R)).trans (secondSquareEquivMatrix b a)
end QuaternionAlgebra
end TauCeti
end

-- TauCeti.Algebra.Quaternion.Split
section
open scoped Matrix Quaternion
namespace TauCeti
namespace QuaternionAlgebra
variable {R : Type*} [CommRing R]
section One
variable [Invertible (2 : R)]
noncomputable def oneEquivMatrix (b : Rˣ) : ℍ[R,1,(b : R)] ≃ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  (AlgEquiv.cast (A := fun t => ℍ[R,t,(b : R)]) (by simp : (1 : R) = ((1 : Rˣ) : R) ^ 2)).trans
    (firstSquareEquivMatrix 1 b)
end One
section ANegA
variable [Invertible (2 : R)]
end ANegA
end QuaternionAlgebra
end TauCeti
end

-- TauCeti.Algebra.Quaternion.SymbolEquiv
section
open scoped Quaternion
namespace TauCeti
variable {R : Type*} [CommRing R]
section CompleteSquare
variable [Invertible (2 : R)]
end CompleteSquare
section Norm
private def normMulBasis (a b c d : R) (w : QuadraticAlgebra R a b) (h : w.norm * c = d) :
    QuaternionAlgebra.Basis ℍ[R,a,b,c] a b d where
  i := ⟨0, 1, 0, 0⟩
  j := ⟨0, 0, w.re, w.im⟩
  k := ⟨0, 0, a * w.im, w.re + b * w.im⟩
  i_mul_i := by ext <;> simp
  j_mul_j := by
    subst h
    ext <;> simp [QuadraticAlgebra.norm_def] <;> ring
  i_mul_j := by ext <;> simp
  j_mul_i := by ext <;> simp
private theorem normMulBasis_liftHom_apply {a b c d : R} {w : QuadraticAlgebra R a b}
    (h : w.norm * c = d) (x : ℍ[R,a,b,d]) :
    (normMulBasis a b c d w h).liftHom x =
      ⟨x.re, x.imI, x.imJ * w.re + x.imK * (a * w.im),
        x.imJ * w.im + x.imK * (w.re + b * w.im)⟩ := by
  ext <;> simp [normMulBasis, QuaternionAlgebra.Basis.lift]
private theorem normMulBasis_liftHom_comp_liftHom {a b c d : R} {w w' : QuadraticAlgebra R a b}
    (h : w.norm * c = d) (h' : w'.norm * d = c) (hw : w' * w = 1) :
    (normMulBasis a b c d w h).liftHom.comp (normMulBasis a b d c w' h').liftHom =
      AlgHom.id R _ := by
  have hre := congrArg QuadraticAlgebra.re hw
  have him := congrArg QuadraticAlgebra.im hw
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_one,
    QuadraticAlgebra.im_one] at hre him
  ext <;> simp only [AlgHom.comp_apply, AlgHom.id_apply, normMulBasis_liftHom_apply,
      QuaternionAlgebra.Basis.i_self, QuaternionAlgebra.Basis.j_self] <;>
    first | ring1 | linear_combination hre | linear_combination him
private def normMulEquivOfEq (a b c d : R) (z : (QuadraticAlgebra R a b)ˣ)
    (h : (z : QuadraticAlgebra R a b).norm * c = d) : ℍ[R,a,b,d] ≃ₐ[R] ℍ[R,a,b,c] :=
  AlgEquiv.ofAlgHom (normMulBasis a b c d z h).liftHom
    (normMulBasis a b d c (↑z⁻¹ : QuadraticAlgebra R a b)
      (by rw [← h, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul])).liftHom
    (normMulBasis_liftHom_comp_liftHom _ _ z.inv_mul)
    (normMulBasis_liftHom_comp_liftHom _ _ z.mul_inv)
variable (a b c : R) (z : (QuadraticAlgebra R a b)ˣ)
def QuaternionAlgebra.normMulEquiv :
    ℍ[R,a,b,(z : QuadraticAlgebra R a b).norm * c] ≃ₐ[R] ℍ[R,a,b,c] :=
  normMulEquivOfEq a b c _ z rfl
end Norm
section Rescale
end Rescale
end TauCeti
end

-- TauCeti.Algebra.Quaternion.SplittingCriterion
section
open QuadraticMap
open scoped Quaternion
namespace TauCeti
section Universal
variable {R : Type*} [CommRing R] [Invertible (2 : R)]
theorem exists_eq_sq_sub_mul_sq_of_isSquare {a : R} (ha : IsSquare a) (ha' : IsUnit a) (b : R) :
    ∃ x y : R, b = x ^ 2 - a * y ^ 2 := by
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨s, rfl⟩ := isUnit_mul_self_iff.mp ha'
  refine ⟨⅟(2 : R) * (b + 1), ⅟(2 : R) * (b - 1) * ((s⁻¹ : Rˣ) : R), ?_⟩
  linear_combination (-b * (2 * ⅟(2 : R) + 1)) * invOf_mul_self (2 : R) +
    (⅟(2 : R) ^ 2 * (b - 1) ^ 2 * (s * (s⁻¹ : Rˣ) + 1)) * s.mul_inv
end Universal
section Field
variable {K : Type*} [Field K]
theorem sq_sub_mul_sq_eq_zero_iff {a : K} (ha : ¬IsSquare a) {p q : K} :
    p ^ 2 - a * q ^ 2 = 0 ↔ p = 0 ∧ q = 0 := by
  refine ⟨fun h => ?_, fun ⟨hp, hq⟩ => by simp [hp, hq]⟩
  by_cases hq : q = 0
  · subst hq
    exact ⟨by simpa using h, rfl⟩
  · exact (ha ⟨p / q, by field_simp; linear_combination -h⟩).elim
variable [Invertible (2 : K)]
theorem exists_eq_sq_sub_mul_sq_of_not_anisotropic {a b : K} (ha : a ≠ 0)
    (h : ¬(weightedSumSquares K ![1, -a, -b]).Anisotropic) :
    ∃ x y : K, b = x ^ 2 - a * y ^ 2 := by
  by_cases hsq : IsSquare a
  · exact exists_eq_sq_sub_mul_sq_of_isSquare hsq ha.isUnit b
  simp only [Anisotropic, not_forall] at h
  obtain ⟨v, hv, hv0⟩ := h
  simp only [weightedSumSquares_apply, smul_eq_mul, Fin.sum_univ_three, Matrix.cons_val_zero,
    one_mul, Matrix.cons_val_one, neg_mul, Matrix.cons_val] at hv
  by_cases h2 : v 2 = 0
  · obtain ⟨h0, h1⟩ := (sq_sub_mul_sq_eq_zero_iff hsq (p := v 0) (q := v 1)).mp
      (by rw [h2] at hv; linear_combination hv)
    exact (hv0 (by ext i; fin_cases i <;> simp [h0, h1, h2])).elim
  · refine ⟨v 0 / v 2, v 1 / v 2, ?_⟩
    field_simp
    linear_combination -hv
end Field
namespace QuaternionAlgebra
variable {K : Type*} [Field K] [Invertible (2 : K)]
private theorem exists_eq_sq_sub_mul_sq_of_not_anisotropic_normForm {a b : K} (ha : a ≠ 0)
    (h : ¬(_root_.QuaternionAlgebra.normForm a 0 b).Anisotropic) :
    ∃ x y : K, b = x ^ 2 - a * y ^ 2 := by
  by_cases hsq : IsSquare a
  · exact exists_eq_sq_sub_mul_sq_of_isSquare hsq ha.isUnit b
  simp only [Anisotropic, not_forall] at h
  obtain ⟨q, hq, hq0⟩ := h
  rw [_root_.QuaternionAlgebra.normForm_apply_coordinates] at hq
  
  have hn : q.imJ ^ 2 - a * q.imK ^ 2 ≠ 0 := by
    intro hn
    obtain ⟨hv, hw⟩ := (sq_sub_mul_sq_eq_zero_iff hsq).mp hn
    obtain ⟨ht, hu⟩ := (sq_sub_mul_sq_eq_zero_iff hsq (p := q.re) (q := q.imI)).mp
      (by rw [hv, hw] at hq; linear_combination hq)
    exact hq0 (_root_.QuaternionAlgebra.ext ht hu hv hw)
  refine ⟨(q.re * q.imJ - a * q.imI * q.imK) / (q.imJ ^ 2 - a * q.imK ^ 2),
    (q.imI * q.imJ - q.re * q.imK) / (q.imJ ^ 2 - a * q.imK ^ 2), ?_⟩
  field_simp
  linear_combination (-(q.imJ ^ 2 - a * q.imK ^ 2)) * hq
variable (a b : Kˣ)
theorem nonempty_algEquiv_matrix_tfae :
    [Nonempty (ℍ[K,(a : K),(b : K)] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K),
      ∃ z : QuadraticAlgebra K (a : K) 0, z.norm = b,
      ∃ x y : K, (b : K) = x ^ 2 - a * y ^ 2,
      ¬(weightedSumSquares K ![1, -(a : K), -(b : K)]).Anisotropic,
      ¬(_root_.QuaternionAlgebra.normForm (a : K) 0 (b : K)).Anisotropic].TFAE := by
  tfae_have 1 → 5 := by
    rintro ⟨f⟩ h
    rw [_root_.QuaternionAlgebra.anisotropic_normForm_iff] at h
    have hs : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : K) ≠ 0 := fun h => by
      simpa using congrFun₂ h 0 0
    have hx := (h (f.symm (Matrix.single 0 0 1)) (by simpa using hs)).map f
    simp [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two] at hx
  tfae_have 5 → 3 := exists_eq_sq_sub_mul_sq_of_not_anisotropic_normForm a.ne_zero
  tfae_have 3 → 2 := fun ⟨x, y, h⟩ => ⟨⟨x, y⟩, by
    rw [QuadraticAlgebra.norm_def, h]; ring⟩
  tfae_have 2 → 1 := by
    rintro ⟨z, hz⟩
    have hu : IsUnit z := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (hz ▸ b.isUnit)
    have hb : (b : K) = (hu.unit : QuadraticAlgebra K (a : K) 0).norm * (1 : Kˣ) := by
      simp [hz]
    rw [hb]
    exact ⟨((normMulEquiv _ _ _ hu.unit).trans
      (_root_.QuaternionAlgebra.swapEquiv (a : K) ((1 : Kˣ) : K))).trans (oneEquivMatrix a)⟩
  tfae_have 3 → 4 := by
    rintro ⟨x, y, h⟩ hQ
    have := hQ ![x, y, 1] (by
      simp [weightedSumSquares_apply, Fin.sum_univ_three, h]
      ring)
    simpa using congrFun this 2
  tfae_have 4 → 3 := exists_eq_sq_sub_mul_sq_of_not_anisotropic a.ne_zero
  tfae_finish
theorem nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq :
    Nonempty (ℍ[K,(a : K),(b : K)] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) ↔
      ∃ x y : K, (b : K) = x ^ 2 - a * y ^ 2 :=
  (nonempty_algEquiv_matrix_tfae a b).out 0 2
end QuaternionAlgebra
end TauCeti
end

-- TauCeti.FieldTheory.SquareClassGroup.Basic
section
namespace TauCeti
variable {K : Type*} [Field K]
abbrev SquareClassGroup (K : Type*) [Field K] : Type _ :=
  Additive Kˣ ⧸ (Subgroup.square Kˣ).toAddSubgroup
instance : Module (ZMod 2) (SquareClassGroup K) :=
  QuotientAddGroup.zmodModule fun x => by
    rw [Additive.mem_toAddSubgroup, Subgroup.mem_square, toMul_nsmul]
    exact ⟨Additive.toMul x, pow_two _⟩
def squareClass (u : Kˣ) : SquareClassGroup K :=
  QuotientAddGroup.mk (Additive.ofMul u)
theorem squareClass_def (u : Kˣ) :
    squareClass u = QuotientAddGroup.mk (Additive.ofMul u) :=
  (rfl)
@[simp] theorem squareClass_eq_zero_iff (u : Kˣ) : squareClass u = 0 ↔ IsSquare u := by
  rw [squareClass, QuotientAddGroup.eq_zero_iff, Additive.mem_toAddSubgroup, Subgroup.mem_square]
  simp
@[simp]
theorem squareClass_mul (u v : Kˣ) : squareClass (u * v) = squareClass u + squareClass v := by
  simp only [squareClass_def, ofMul_mul, QuotientAddGroup.mk_add]
theorem squareClass_eq_iff_isSquare_mul (u v : Kˣ) :
    squareClass u = squareClass v ↔ IsSquare (u * v) := by
  rw [← squareClass_eq_zero_iff, squareClass_mul, add_eq_zero_iff_eq_neg,
    ← neg_one_smul (ZMod 2) (squareClass v), show (-1 : ZMod 2) = 1 by decide, one_smul]
end TauCeti
end

-- TauCeti.NumberTheory.HilbertSymbol.Basic
section
section
open scoped Quaternion
namespace TauCeti
variable {K : Type*} [Field K]
open Classical in
def hilbertSymbol (a b : Kˣ) : ℤˣ :=
  if ∃ x y : K, (b : K) = x ^ 2 - a * y ^ 2 then 1 else -1
open Classical in
theorem hilbertSymbol_def (a b : Kˣ) :
    hilbertSymbol a b = if ∃ x y : K, (b : K) = x ^ 2 - a * y ^ 2 then 1 else -1 :=
  (rfl)
theorem hilbertSymbol_eq_one_iff (a b : Kˣ) :
    hilbertSymbol a b = 1 ↔ ∃ x y : K, (b : K) = x ^ 2 - a * y ^ 2 := by
  classical
  simp [hilbertSymbol_def]
theorem hilbertSymbol_eq_one_iff_exists_norm_eq (a b : Kˣ) :
    hilbertSymbol a b = 1 ↔ ∃ z : QuadraticAlgebra K (a : K) 0, z.norm = b := by
  rw [hilbertSymbol_eq_one_iff]
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨⟨x, y⟩, by simpa [QuadraticAlgebra.norm_def, pow_two, mul_assoc] using h.symm⟩
  · rintro ⟨z, h⟩
    exact ⟨z.re, z.im, by simpa [QuadraticAlgebra.norm_def, pow_two, mul_assoc] using h.symm⟩
theorem hilbertSymbol_eq_one_iff_exists_unit_norm_eq (a b : Kˣ) :
    hilbertSymbol a b = 1 ↔
      ∃ z : (QuadraticAlgebra K (a : K) 0)ˣ, (z : QuadraticAlgebra K (a : K) 0).norm = b := by
  rw [hilbertSymbol_eq_one_iff_exists_norm_eq]
  constructor
  · rintro ⟨z, h⟩
    have hz := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (h ▸ b.isUnit)
    exact ⟨hz.unit, by simpa using h⟩
  · rintro ⟨z, h⟩
    exact ⟨z, h⟩
theorem hilbertSymbol_eq_one_of_isSquare_right (a : Kˣ) {b : Kˣ} (hb : IsSquare b) :
    hilbertSymbol a b = 1 := by
  obtain ⟨c, rfl⟩ := hb
  exact (hilbertSymbol_eq_one_iff _ _).mpr ⟨c, 0, by simp [pow_two]⟩
@[simp] theorem hilbertSymbol_mul_sq_right (a b c : Kˣ) :
    hilbertSymbol a (b * c ^ 2) = hilbertSymbol a b := by
  classical
  have he : (∃ x y : K, ((b * c ^ 2 : Kˣ) : K) = x ^ 2 - a * y ^ 2) ↔
      ∃ x y : K, (b : K) = x ^ 2 - a * y ^ 2 := by
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    constructor
    · rintro ⟨x, y, h⟩
      refine ⟨x / c, y / c, ?_⟩
      field_simp
      linear_combination h
    · rintro ⟨x, y, h⟩
      refine ⟨x * c, y * c, ?_⟩
      rw [h]
      ring
  simp only [hilbertSymbol_def, he]
@[simp] theorem hilbertSymbol_mul_sq_left (a b c : Kˣ) :
    hilbertSymbol (a * c ^ 2) b = hilbertSymbol a b := by
  classical
  have he : (∃ x y : K, (b : K) = x ^ 2 - (a * c ^ 2 : Kˣ) * y ^ 2) ↔
      ∃ x y : K, (b : K) = x ^ 2 - a * y ^ 2 := by
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    constructor
    · rintro ⟨x, y, h⟩
      refine ⟨x, c * y, ?_⟩
      rw [h]
      ring
    · rintro ⟨x, y, h⟩
      refine ⟨x, y / c, ?_⟩
      rw [h]
      field_simp
  simp only [hilbertSymbol_def, he]
theorem hilbertSymbol_congr_sq (a a' b b' : Kˣ)
    (ha : IsSquare (a * a')) (hb : IsSquare (b * b')) :
    hilbertSymbol a b = hilbertSymbol a' b' := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨d, hd⟩ := hb
  have ha' : a = a' * (c / a') ^ 2 := by
    rw [div_pow, pow_two c, ← hc]
    simp [pow_two, div_eq_mul_inv, mul_assoc, mul_left_comm]
  have hb' : b = b' * (d / b') ^ 2 := by
    rw [div_pow, pow_two d, ← hd]
    simp [pow_two, div_eq_mul_inv, mul_assoc, mul_left_comm]
  rw [ha', hb', hilbertSymbol_mul_sq_left, hilbertSymbol_mul_sq_right]
variable [Invertible (2 : K)]
theorem hilbertSymbol_eq_of_nonempty_algEquiv {a b c d : Kˣ}
    (h : Nonempty (ℍ[K,(a : K),(b : K)] ≃ₐ[K] ℍ[K,(c : K),(d : K)])) :
    hilbertSymbol a b = hilbertSymbol c d := by
  classical
  obtain ⟨e⟩ := h
  have he : (∃ x y : K, (b : K) = x ^ 2 - a * y ^ 2) ↔
      ∃ x y : K, (d : K) = x ^ 2 - c * y ^ 2 := by
    rw [← QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq,
      ← QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq]
    exact ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩
  simp only [hilbertSymbol_def, he]
theorem hilbertSymbol_comm (a b : Kˣ) : hilbertSymbol a b = hilbertSymbol b a :=
  hilbertSymbol_eq_of_nonempty_algEquiv ⟨_root_.QuaternionAlgebra.swapEquiv _ _⟩
theorem hilbertSymbol_eq_one_of_isSquare_left {a : Kˣ} (ha : IsSquare a) (b : Kˣ) :
    hilbertSymbol a b = 1 := by
  rw [hilbertSymbol_comm]
  exact hilbertSymbol_eq_one_of_isSquare_right b ha
end TauCeti
end
end

-- TauCeti.FieldTheory.SquareClassGroup.Multiplicative
section
namespace TauCeti
variable {K : Type*} [Field K]
abbrev MultiplicativeSquareClassGroup (K : Type*) [Field K] : Type _ :=
  Kˣ ⧸ Subgroup.square Kˣ
def squareClassHom : Kˣ →* Kˣ ⧸ Subgroup.square Kˣ :=
  QuotientGroup.mk' (Subgroup.square Kˣ)
theorem squareClassHom_apply (u : Kˣ) :
    squareClassHom u = (QuotientGroup.mk u : Kˣ ⧸ Subgroup.square Kˣ) := by
  rw [squareClassHom, QuotientGroup.mk'_apply]
@[simp]
theorem squareClassHom_eq_one_iff (u : Kˣ) : squareClassHom u = 1 ↔ IsSquare u := by
  rw [squareClassHom_apply, QuotientGroup.eq_one_iff, Subgroup.mem_square]
theorem squareClassHom_sq (u : Kˣ) : squareClassHom (u ^ 2) = 1 :=
  (squareClassHom_eq_one_iff _).mpr ⟨u, sq u⟩
theorem squareClassHom_sq_mul (u x : Kˣ) : squareClassHom (u ^ 2 * x) = squareClassHom x := by
  rw [map_mul, squareClassHom_sq, one_mul]
private theorem additiveSquareClassQuotient_surjective :
    Function.Surjective
      ((QuotientAddGroup.mk' (Subgroup.square Kˣ).toAddSubgroup).toMultiplicativeRight :
        Kˣ →* Multiplicative (SquareClassGroup K)) := by
  rw [AddMonoidHom.coe_toMultiplicativeRight]
  exact Multiplicative.ofAdd.surjective.comp
    ((QuotientAddGroup.mk'_surjective _).comp Additive.ofMul.surjective)
noncomputable def multiplicativeSquareClassEquiv :
    MultiplicativeSquareClassGroup K ≃* Multiplicative (SquareClassGroup K) :=
  QuotientGroup.liftEquiv (G := Kˣ) (H := Multiplicative (SquareClassGroup K))
    (Subgroup.square Kˣ)
    (additiveSquareClassQuotient_surjective (K := K))
    (by
      ext u
      simp [MonoidHom.mem_ker, AddMonoidHom.toMultiplicativeRight_apply_apply,
        ofAdd_eq_one, QuotientAddGroup.eq_zero_iff])
theorem natCard_multiplicativeSquareClassGroup :
    Nat.card (MultiplicativeSquareClassGroup K) = Nat.card (SquareClassGroup K) :=
  Nat.card_congr (multiplicativeSquareClassEquiv (K := K)).toEquiv
end TauCeti
namespace RingHom
open TauCeti
variable {K L F : Type*} [Field K] [Field L] [Field F]
end RingHom
end

-- TauCeti.NumberTheory.HilbertSymbol.NormSubgroup
section
section
namespace TauCeti
section CommRing
variable {R : Type*} [CommRing R]
noncomputable def quadraticNormHom (a : R) :
    (QuadraticAlgebra R a 0)ˣ →* Rˣ :=
  Units.map (QuadraticAlgebra.norm (R := R) (a := a) (b := 0))
@[simp]
theorem quadraticNormHom_apply (a : R) (z : (QuadraticAlgebra R a 0)ˣ) :
    ((quadraticNormHom a z : Rˣ) : R) =
      (z : QuadraticAlgebra R a 0).norm :=
  by simp [quadraticNormHom]
noncomputable def quadraticNormSubgroup (a : R) : Subgroup Rˣ :=
  (quadraticNormHom a).range
@[simp]
theorem mem_quadraticNormSubgroup_iff (a : R) (b : Rˣ) :
    b ∈ quadraticNormSubgroup a ↔
      ∃ z : (QuadraticAlgebra R a 0)ˣ,
        (z : QuadraticAlgebra R a 0).norm = b := by
  rw [quadraticNormSubgroup, MonoidHom.mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, (quadraticNormHom_apply a z).symm⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, Units.ext ?_⟩
    exact (quadraticNormHom_apply a z).trans hz
theorem mem_quadraticNormSubgroup_iff_exists_norm_eq (a : R) (b : Rˣ) :
    b ∈ quadraticNormSubgroup a ↔ ∃ z : QuadraticAlgebra R a 0, z.norm = b := by
  rw [mem_quadraticNormSubgroup_iff]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    have hz' : IsUnit z := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (hz ▸ b.isUnit)
    exact ⟨hz'.unit, by simpa using hz⟩
theorem square_le_quadraticNormSubgroup (a : R) :
    Subgroup.square Rˣ ≤ quadraticNormSubgroup a := by
  intro b hb
  obtain ⟨c, rfl⟩ := Subgroup.mem_square.mp hb
  refine (mem_quadraticNormSubgroup_iff_exists_norm_eq _ _).mpr
    ⟨algebraMap R (QuadraticAlgebra R a 0) (c : R), ?_⟩
  rw [QuadraticAlgebra.norm_algebraMap, pow_two]
  exact (Units.val_mul c c).symm
theorem sq_sub_mem_quadraticNormSubgroup (a ξ : R) {x : Rˣ}
    (hx : (x : R) = ξ ^ 2 - a) : x ∈ quadraticNormSubgroup a := by
  refine (mem_quadraticNormSubgroup_iff_exists_norm_eq _ _).mpr ⟨⟨ξ, 1⟩, ?_⟩
  simp only [QuadraticAlgebra.norm_def, mul_one]
  rw [hx]
  ring
@[simp]
theorem quadraticNormSubgroup_mul_sq (a : R) (c : Rˣ) :
    quadraticNormSubgroup (a * (c : R) ^ 2) = quadraticNormSubgroup a := by
  have key : ∀ (x : R) (y : Rˣ),
      quadraticNormSubgroup (x * (y : R) ^ 2) ≤ quadraticNormSubgroup x := by
    intro x y b hb
    obtain ⟨z, hz⟩ := (mem_quadraticNormSubgroup_iff_exists_norm_eq _ _).mp hb
    refine (mem_quadraticNormSubgroup_iff_exists_norm_eq _ _).mpr ⟨⟨z.re,y*z.im⟩, ?_⟩
    rw [← hz,QuadraticAlgebra.norm_def,QuadraticAlgebra.norm_def]
    dsimp
    ring
  refine le_antisymm (key a c) ?_
  have h := key (a * (c : R) ^ 2) c⁻¹
  simpa [mul_assoc, ← mul_pow, ← Units.val_mul] using h
end CommRing
section Field
variable {K : Type*} [Field K]
@[simp]
theorem hilbertSymbol_eq_one_iff_mem_quadraticNormSubgroup (a b : Kˣ) :
    hilbertSymbol a b = 1 ↔ b ∈ quadraticNormSubgroup (a : K) := by
  rw [mem_quadraticNormSubgroup_iff, hilbertSymbol_eq_one_iff_exists_unit_norm_eq]
end Field
end TauCeti
end
end

-- TauCeti.RingTheory.Finite.ArtinSchreier
section
namespace TauCeti
theorem exists_not_mem_range_sq_add_self (R : Type*) [Ring R] [Finite R] [Nontrivial R] :
    ∃ a : R, a ∉ Set.range (fun t : R => t ^ 2 + t) := by
  by_contra! h
  have hsurj : Function.Surjective (fun t : R => t ^ 2 + t) := fun a => h a
  have hinj := Finite.injective_iff_surjective.mpr hsurj
  exact one_ne_zero (neg_eq_zero.mp (hinj (a₁ := (-1 : R)) (a₂ := 0) (by simp [pow_two])))
theorem index_range_frobenius_two_add_id (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [CharP R 2] :
    ((frobenius R 2).toAddMonoidHom + AddMonoidHom.id R).range.index = 2 := by
  rw [AddSubgroup.index_range]
  have hker : (((frobenius R 2).toAddMonoidHom + AddMonoidHom.id R).ker : Set R) =
      {0, 1} := by
    ext t
    simp [frobenius_def]
  rw [← SetLike.coe_sort_coe, hker, Nat.card_coe_set_eq, Set.ncard_pair zero_ne_one]
theorem add_mem_range_sq_add_self {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    [CharP R 2] {a b : R} (ha : a ∉ Set.range (fun t : R => t ^ 2 + t))
    (hb : b ∉ Set.range (fun t : R => t ^ 2 + t)) :
    a + b ∈ Set.range (fun t : R => t ^ 2 + t) := by
  have h := AddSubgroup.add_mem_iff_of_index_two (index_range_frobenius_two_add_id R)
    (a := a) (b := b)
  simpa [AddMonoidHom.mem_range, frobenius_def, ← Set.mem_range, ha, hb] using h
end TauCeti
end

-- TauCeti.NumberTheory.LocalField.Squares
section
open ValuativeRel IsNonarchimedeanLocalField IsLocalRing
namespace TauCeti
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
noncomputable def dyadicLevel (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (h2 : (2 : K) ≠ 0) : ℕ :=
  natCastValuation K 2 h2
@[simp]
theorem dyadicLevel_def (h2 : (2 : K) ≠ 0) :
    dyadicLevel K h2 = natCastValuation K 2 h2 :=
  by simp only [dyadicLevel]
theorem valuation_four_eq_pow (h2 : (2 : K) ≠ 0) {π : 𝒪[K]} (hπ : Irreducible π) :
    valuation K (4 : K) = valuation K (π : K) ^ (2 * natCastValuation K 2 h2) := by
  have h := valuation_natCast_eq_pow hπ 2 h2
  rw [Nat.cast_ofNat] at h
  rw [show (4 : K) = 2 * 2 by norm_num, map_mul, pow_mul', sq, h]
theorem unitFiltration_le_range_powMonoidHom_two (h2 : (2 : K) ≠ 0) :
    unitFiltration K (2 * natCastValuation K 2 h2 + 1) ≤
      (powMonoidHom 2 : Kˣ →* Kˣ).range := by
  
  have hdepth : 2 * natCastValuation K 2 h2 + 1 =
      natCastValuation K 2 h2 + 1 + natCastValuation K 2 h2 := by omega
  rw [hdepth]
  exact unitFiltration_le_range_powMonoidHom h2 fun p hp hpK hpn ↦
    natCastValuation_lt_sub_one_mul_of_lt_of_dvd h2 (Nat.lt_succ_self _) hp hpK hpn
theorem isSquare_of_eq_one_add_four_mul {w : Kˣ} {m : 𝒪[K]}
    (hw : (w : K) = 1 + 4 * m) (hwv : valuation K (w : K) = 1)
    (hm : residue 𝒪[K] m ∈ Set.range (fun t : 𝓀[K] => t ^ 2 + t)) : IsSquare w := by
  by_cases h2 : (2 : K) = 0
  · 
    have h4 : (4 : K) = 0 := by rw [show (4 : K) = 2 * 2 by norm_num, h2, zero_mul]
    have : w = 1 := Units.ext (by rw [hw, h4, zero_mul, add_zero, Units.val_one])
    exact ⟨1, by rw [this, mul_one]⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[K])
  have hπ1 : valuation K (π : K) < 1 :=
    Valuation.integer.v_irreducible_lt_one (v := valuation K) hπ
  obtain ⟨t, ht⟩ := hm
  obtain ⟨s, rfl⟩ := residue_surjective t
  simp only at ht
  
  have hμ : m - (s ^ 2 + s) ∈ 𝓂[K] := by
    rw [← residue_eq_zero_iff, map_sub, map_add, map_pow, ht, sub_self]
  set μ : K := ((m - (s ^ 2 + s) : 𝒪[K]) : K) with hμdef
  have hμv : valuation K μ ≤ valuation K (π : K) := by
    have h := (Set.ext_iff.mp (hπ.maximalIdeal_eq_setOfPred_le_v_coe (valuation K)) _).mp hμ
    simpa [hμdef] using h
  have h4 := valuation_four_eq_pow h2 hπ
  have h4μ : valuation K (4 * μ) ≤ valuation K (π : K) ^ (2 * natCastValuation K 2 h2 + 1) := by
    rw [map_mul, h4, pow_succ]
    exact mul_le_mul' le_rfl hμv
  have h4μlt : valuation K (4 * μ) < 1 :=
    h4μ.trans_lt (pow_lt_one₀ zero_le hπ1 (Nat.succ_ne_zero _))
  have hid : (w : K) = (1 + 2 * (s : K)) ^ 2 + 4 * μ := by
    rw [hw, hμdef]
    push_cast
    ring
  
  have hsv : valuation K ((1 + 2 * (s : K)) ^ 2) = 1 := by
    rw [show (1 + 2 * (s : K)) ^ 2 = (w : K) - 4 * μ by rw [hid]; ring,
      Valuation.map_sub_eq_of_lt_left _ (hwv ▸ h4μlt), hwv]
  have hs0 : 1 + 2 * (s : K) ≠ 0 := by
    rintro h
    simp [h] at hsv
  set σ : Kˣ := Units.mk0 _ hs0 with hσ
  
  have hmem : w * (σ ^ 2)⁻¹ ∈ unitFiltration K (2 * natCastValuation K 2 h2 + 1) := by
    rw [mem_unitFiltration_succ_valuation _ _ π hπ]
    have hsub : ((w * (σ ^ 2)⁻¹ : Kˣ) : K) - 1 = 4 * μ / (1 + 2 * (s : K)) ^ 2 := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, hσ, Units.val_mk0,
        hid]
      field_simp
      ring
    rw [hsub, map_div₀, hsv, div_one, map_pow]
    exact h4μ
  obtain ⟨z, hz⟩ := unitFiltration_le_range_powMonoidHom_two h2 hmem
  rw [powMonoidHom_apply] at hz
  refine ⟨z * σ, ?_⟩
  rw [← sq, mul_pow, hz]
  group
@[simp]
theorem valuation_one_add_four_mul (h2 : (2 : K) ≠ 0) (he : 0 < natCastValuation K 2 h2)
    (n : 𝒪[K]) : valuation K (1 + 4 * (n : K)) = 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[K])
  refine (valuation K).map_one_add_of_lt ?_
  rw [map_mul, valuation_four_eq_pow h2 hπ]
  calc valuation K (π : K) ^ (2 * natCastValuation K 2 h2) * valuation K (n : K)
      ≤ valuation K (π : K) ^ (2 * natCastValuation K 2 h2) * 1 :=
        mul_le_mul' le_rfl ((Valuation.mem_integer_iff _ _).mp n.2)
    _ < 1 := by
        rw [mul_one]
        exact pow_lt_one₀ zero_le (Valuation.integer.v_irreducible_lt_one hπ) (by omega)
theorem not_mem_range_of_eq_sq_mul_one_add_four_mul (h2 : (2 : K) ≠ 0)
    (he : 0 < natCastValuation K 2 h2) {a ζ : Kˣ} {n : 𝒪[K]} (ha : ¬IsSquare a)
    (hn : (a : K) = (ζ : K) ^ 2 * (1 + 4 * n)) :
    residue 𝒪[K] n ∉ Set.range (fun t : 𝓀[K] => t ^ 2 + t) := by
  intro hmem
  have hval : ((a * (ζ ^ 2)⁻¹ : Kˣ) : K) = 1 + 4 * n := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, hn]
    field_simp
  have h := isSquare_of_eq_one_add_four_mul hval
    (hval ▸ valuation_one_add_four_mul h2 he n) hmem
  exact ha (by simpa using h.mul (IsSquare.sq ζ))
theorem unitFiltration_le_square (h2 : (2 : K) ≠ 0) :
    unitFiltration K (2 * dyadicLevel K h2 + 1) ≤ Subgroup.square Kˣ := by
  rw [square_eq_range_powMonoidHom]
  simpa only [dyadicLevel_def] using unitFiltration_le_range_powMonoidHom_two h2
private theorem toAdd_normalizedValuation_eq_of_valuation_sub_eq_two (h2 : (2 : K) ≠ 0)
    (a b : Kˣ) (hab : valuation K ((b : K) - a) = valuation K (2 : K))
    (ha : (normalizedValuation K a).toAdd < natCastValuation K 2 h2) :
    (normalizedValuation K a).toAdd = (normalizedValuation K b).toAdd := by
  have htwo : (normalizedValuation K (Units.mk0 (2 : K) h2)).toAdd =
      (natCastValuation K 2 h2 : ℤ) := toAdd_normalizedValuation_natCast K 2 h2
  have hnle : ¬(normalizedValuation K (Units.mk0 (2 : K) h2)).toAdd ≤
      (normalizedValuation K a).toAdd := by
    rw [htwo]
    exact not_le.mpr ha
  rw [toAdd_normalizedValuation_le_iff_valuation_le] at hnle
  have hvab : valuation K (b : K) = valuation K (a : K) := by
    rw [show (b : K) = a + (b - a) by ring]
    exact (valuation K).map_add_eq_of_lt_left (by
      rw [hab]
      simpa using lt_of_not_ge hnle)
  exact (toAdd_normalizedValuation_eq_iff_valuation_eq a b).mpr hvab.symm
theorem valuation_sq_sub_one_ne_pow_odd (h2 : (2 : K) ≠ 0) {π : 𝒪[K]}
    (hπ : Irreducible π) {k : ℕ} (hk : k < natCastValuation K 2 h2) (ξ : K) :
    valuation K (ξ ^ 2 - 1) ≠ valuation K (π : K) ^ (2 * k + 1) := by
  intro hξ
  have hπ0 : (π : K) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
  have hπv : valuation K (π : K) ≠ 0 := by simpa using hπ0
  have hz0 : ξ ^ 2 - 1 ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hξ
    exact (pow_ne_zero _ hπv) hξ.symm
  have hx0 : ξ - 1 ≠ 0 := by
    intro hx
    apply hz0
    rw [sub_eq_zero.mp hx]
    simp
  have hy0 : ξ + 1 ≠ 0 := by
    intro hy
    apply hz0
    have hξneg : ξ = -1 := eq_neg_of_add_eq_zero_left hy
    rw [hξneg]
    norm_num
  let x : Kˣ := Units.mk0 (ξ - 1) hx0
  let y : Kˣ := Units.mk0 (ξ + 1) hy0
  let z : Kˣ := Units.mk0 (ξ ^ 2 - 1) hz0
  have hz : z = x * y := by
    apply Units.ext
    simp only [z, x, y, Units.val_mk0, Units.val_mul]
    ring
  have hzadd : (normalizedValuation K z).toAdd = ((2 * k + 1 : ℕ) : ℤ) :=
    (toAdd_normalizedValuation_eq_iff_valuation_eq_zpow
      (normalizedValuation_irreducible hπ) _ z).mpr
        (by simpa only [z, Units.val_mk0, zpow_natCast] using hξ)
  rw [hz, map_mul, toAdd_mul] at hzadd
  have hsmall : (normalizedValuation K x).toAdd < natCastValuation K 2 h2 ∨
      (normalizedValuation K y).toAdd < natCastValuation K 2 h2 := by
    omega
  rcases hsmall with hxsmall | hysmall
  · have hxyadd := toAdd_normalizedValuation_eq_of_valuation_sub_eq_two h2 x y (by
      simp only [x, y, Units.val_mk0]
      rw [show ξ + 1 - (ξ - 1) = 2 by ring]) hxsmall
    omega
  · have hxyadd := toAdd_normalizedValuation_eq_of_valuation_sub_eq_two h2 y x (by
      simp only [x, y, Units.val_mk0]
      rw [show ξ - 1 - (ξ + 1) = -2 by ring, Valuation.map_neg]) hysmall
    omega
theorem isSquare_zpow_mul_iff {π w : Kˣ} (hπ : IsUniformizer K π)
    (hw : Even (normalizedValuation K w).toAdd) (m : ℤ) :
    IsSquare (π ^ m * w) ↔ Even m ∧ IsSquare w := by
  have hπ' := (isUniformizer_def π).mp hπ
  refine ⟨fun hsq ↦ ?_, ?_⟩
  · 
    have hm : Even m := by
      have hev := even_toAdd_normalizedValuation_of_isSquare hsq
      rw [map_mul, toAdd_mul, normalizedValuation_zpow_of_eq_ofAdd_one hπ', toAdd_ofAdd] at hev
      exact (Int.even_add.mp hev).mpr hw
    refine ⟨hm, ?_⟩
    have h := hsq.mul ((even_neg.mpr hm).isSquare_zpow π)
    rwa [mul_right_comm, ← zpow_add, add_neg_cancel, zpow_zero, one_mul] at h
  · rintro ⟨hm, hw'⟩
    exact (hm.isSquare_zpow π).mul hw'
theorem not_isSquare_mul_of_isUniformizer_of_even_toAdd_normalizedValuation {π w : Kˣ}
    (hπ : IsUniformizer K π)
    (hw : Even (normalizedValuation K w).toAdd) : ¬IsSquare (π * w) := fun h ↦
  Int.not_even_one ((isSquare_zpow_mul_iff hπ hw 1).mp (by simpa using h)).1
theorem not_isSquare_of_isUniformizer {π : Kˣ} (hπ : IsUniformizer K π) : ¬IsSquare π := by
  simpa using not_isSquare_mul_of_isUniformizer_of_even_toAdd_normalizedValuation
    hπ (w := 1) (by simp)
end TauCeti
end

-- TauCeti.NumberTheory.LocalField.QuadraticForm.Defect.Basic
section
section
open ValuativeRel IsNonarchimedeanLocalField
namespace TauCeti
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
private theorem isClosed_approx (a y : K) :
    IsClosed {ξ : K | valuation K (ξ ^ 2) ≤ valuation K a ∧
      valuation K (a - ξ ^ 2) ≤ valuation K y} := by
  have hclosed : ∀ f : K → K, Continuous f → ∀ z : K,
      IsClosed {ξ : K | valuation K (f ξ) ≤ valuation K z} := fun f hf z => by
    have h := Valuation.isClosed_closedBall (v := valuation K) ((valuation K).restrict z)
    simp_rw [Valuation.restrict_le_iff] at h
    exact h.preimage hf
  exact (hclosed _ (by fun_prop) a).inter (hclosed _ (by fun_prop) y)
private theorem isCompact_approx (a y : K) :
    IsCompact {ξ : K | valuation K (ξ ^ 2) ≤ valuation K a ∧
      valuation K (a - ξ ^ 2) ≤ valuation K y} := by
  refine (isCompact_closedBall K (max 1 (valuation K a))).of_isClosed_subset
    (isClosed_approx a y) ?_
  rintro ξ ⟨hξ, -⟩
  rw [Set.mem_ofPred_eq, le_max_iff, or_iff_not_imp_left, not_le]
  intro h1
  rw [map_pow] at hξ
  exact le_trans (by simpa using pow_le_pow_right₀ h1.le one_le_two) hξ
private theorem exists_forall_valuation_le_valuation_sub_sq {a : K} (ha : ¬IsSquare a) :
    ∃ y : Kˣ, ∀ ξ : K, valuation K (y : K) ≤ valuation K (a - ξ ^ 2) := by
  have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by simp⟩
  by_contra! H
  
  let t : Kˣ → Set K := fun y => {ξ : K | valuation K (ξ ^ 2) ≤ valuation K a ∧
      valuation K (a - ξ ^ 2) ≤ valuation K (y : K)}
  have hmono : ∀ y z : Kˣ, valuation K (y : K) ≤ valuation K (z : K) → t y ⊆ t z :=
    fun y z hyz ξ hξ => ⟨hξ.1, hξ.2.trans hyz⟩
  have hdir : Directed (· ⊇ ·) t := fun y z => by
    rcases le_total (valuation K (y : K)) (valuation K (z : K)) with h | h
    · exact ⟨y, subset_rfl, hmono y z h⟩
    · exact ⟨z, hmono z y h, subset_rfl⟩
  have hne : ∀ y, (t y).Nonempty := fun y => by
    
    obtain ⟨z, hz⟩ : ∃ z : Kˣ, valuation K (z : K) ≤ valuation K (y : K) ∧
        valuation K (z : K) ≤ valuation K a := by
      rcases le_total (valuation K (y : K)) (valuation K a) with h | h
      · exact ⟨y, le_rfl, h⟩
      · exact ⟨Units.mk0 a ha0, h, le_rfl⟩
    obtain ⟨ξ, hξ⟩ := H z
    refine ⟨ξ, ?_, hξ.le.trans hz.1⟩
    calc valuation K (ξ ^ 2) = valuation K (a - (a - ξ ^ 2)) := by rw [sub_sub_cancel]
      _ ≤ max (valuation K a) (valuation K (a - ξ ^ 2)) := (valuation K).map_sub _ _
      _ = valuation K a := max_eq_left (hξ.le.trans hz.2)
  obtain ⟨ξ, hξ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hdir hne
    (fun y => isCompact_approx a y) (fun y => isClosed_approx a y)
  rw [Set.mem_iInter] at hξ
  
  apply ha
  refine ⟨ξ, ?_⟩
  by_contra hsub
  rw [← sq] at hsub
  replace hsub := sub_ne_zero.mpr hsub
  obtain ⟨r, hr0, hr1⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation K)
  have hr0' : r ≠ 0 := by simpa using hr0
  have h := (hξ (Units.mk0 _ (mul_ne_zero hsub hr0'))).2
  rw [Units.val_mk0, map_mul] at h
  exact (mul_lt_of_lt_one_right ((valuation K).pos_iff.mpr hsub) hr1).not_ge h
private def approxOrders (a : Kˣ) : Set ℤ :=
  {n | ∃ ξ : K, ∃ x : Kˣ, (x : K) = a - ξ ^ 2 ∧ (normalizedValuation K x).toAdd = n}
private theorem approxOrders_nonempty (a : Kˣ) : (approxOrders a).Nonempty :=
  ⟨_, 0, a, by simp, rfl⟩
private theorem bddAbove_approxOrders {a : Kˣ} (ha : ¬IsSquare a) :
    BddAbove (approxOrders a) := by
  rw [← Units.isSquare_coe_iff] at ha
  obtain ⟨y, hy⟩ := exists_forall_valuation_le_valuation_sub_sq ha
  refine ⟨(normalizedValuation K y).toAdd, ?_⟩
  rintro _ ⟨ξ, x, hx, rfl⟩
  rw [toAdd_normalizedValuation_le_iff_valuation_le, hx]
  exact hy ξ
open Classical in
def defectExponent (a : Kˣ) : WithTop ℤ :=
  if IsSquare a then ⊤ else ((sSup (approxOrders a) : ℤ) : WithTop ℤ)
@[simp]
theorem defectExponent_eq_top_iff {a : Kˣ} : defectExponent a = ⊤ ↔ IsSquare a := by
  unfold defectExponent
  split_ifs with h <;> simp [h]
theorem exists_defectExponent_eq_coe {a : Kˣ} (ha : ¬IsSquare a) :
    ∃ d : ℤ, defectExponent a = d :=
  (WithTop.ne_top_iff_exists.mp (mt defectExponent_eq_top_iff.mp ha)).imp fun _ h ↦ h.symm
theorem not_isSquare_of_defectExponent_eq {a : Kˣ} {d : ℤ}
    (hd : defectExponent a = d) : ¬IsSquare a := by
  intro hsq
  have htop := defectExponent_eq_top_iff.mpr hsq
  rw [hd] at htop
  exact WithTop.coe_ne_top htop
theorem le_defectExponent (a : Kˣ) (ξ : K) (x : Kˣ) (hx : (x : K) = a - ξ ^ 2) :
    ((normalizedValuation K x).toAdd : WithTop ℤ) ≤ defectExponent a := by
  unfold defectExponent
  split_ifs with h
  · exact le_top
  · exact WithTop.coe_le_coe.mpr (le_csSup (bddAbove_approxOrders h) ⟨ξ, x, hx, rfl⟩)
theorem exists_defectExponent_eq {a : Kˣ} (ha : ¬IsSquare a) :
    ∃ ξ : K, ∃ x : Kˣ, (x : K) = a - ξ ^ 2 ∧
      ((normalizedValuation K x).toAdd : WithTop ℤ) = defectExponent a := by
  obtain ⟨ξ, x, hx, hn⟩ := Int.csSup_mem (approxOrders_nonempty a) (bddAbove_approxOrders ha)
  refine ⟨ξ, x, hx, ?_⟩
  rw [defectExponent, if_neg ha, hn]
theorem toAdd_normalizedValuation_le_defectExponent (a : Kˣ) :
    ((normalizedValuation K a).toAdd : WithTop ℤ) ≤ defectExponent a :=
  le_defectExponent a 0 a (by simp)
private theorem valuation_le_valuation_sub_sq_of_eq {a : Kˣ} (ha : ¬IsSquare a) {x : Kˣ}
    (hx : ((normalizedValuation K x).toAdd : WithTop ℤ) = defectExponent a) (η : K) :
    valuation K (x : K) ≤ valuation K ((a : K) - η ^ 2) := by
  have hne : (a : K) - η ^ 2 ≠ 0 := fun h =>
    ha (Units.isSquare_coe_iff.mp ⟨η, by rw [← sq]; exact sub_eq_zero.mp h⟩)
  have h := le_defectExponent a η (Units.mk0 _ hne) rfl
  rw [← hx, WithTop.coe_le_coe, toAdd_normalizedValuation_le_iff_valuation_le] at h
  simpa using h
theorem defectExponent_mul_sq (a c : Kˣ) :
    defectExponent (a * c ^ 2) =
      defectExponent a + (2 * (normalizedValuation K c).toAdd : ℤ) := by
  have hsq : IsSquare (a * c ^ 2) ↔ IsSquare a :=
    ⟨fun h => by simpa [mul_assoc, ← mul_pow] using h.mul (IsSquare.sq c⁻¹),
      fun h => h.mul (IsSquare.sq c)⟩
  by_cases ha : IsSquare a
  · rw [defectExponent_eq_top_iff.mpr (hsq.mpr ha), defectExponent_eq_top_iff.mpr ha,
      WithTop.top_add]
  have hv : ∀ z d : Kˣ, (normalizedValuation K (z * d ^ 2)).toAdd =
      (normalizedValuation K z).toAdd + 2 * (normalizedValuation K d).toAdd := fun z d => by
    rw [map_mul, map_pow, toAdd_mul, toAdd_pow]
    ring
  have hc : (c : K) ≠ 0 := c.ne_zero
  obtain ⟨ξ, x, hx, hxd⟩ := exists_defectExponent_eq ha
  obtain ⟨η, y, hy, hyd⟩ := exists_defectExponent_eq (mt hsq.mp ha)
  
  have h1 := le_defectExponent (a * c ^ 2) (c * ξ) (x * c ^ 2) (by push_cast; rw [hx]; ring)
  have h2 := le_defectExponent a (η / c) (y * c⁻¹ ^ 2)
    (by push_cast at hy ⊢; rw [hy]; field_simp)
  rw [hv, ← hyd] at h1
  rw [hv, ← hxd, map_inv, toAdd_inv] at h2
  rw [← hxd, ← hyd]
  norm_cast at h1 h2 ⊢
  omega
theorem exists_defectExponent_mul_sq_eq_sub_of_even_valuation {a : Kˣ} {d : ℤ}
    (hd : defectExponent a = d) (ha : Even (normalizedValuation K a).toAdd) :
    ∃ c : Kˣ, valuation K ((a * c ^ 2 : Kˣ) : K) = 1 ∧
      defectExponent (a * c ^ 2) = ((d - (normalizedValuation K a).toAdd : ℤ) : WithTop ℤ) := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨c, hc⟩ := normalizedValuation_surjective (K := K) (Multiplicative.ofAdd (-k))
  have hv : (normalizedValuation K (a * c ^ 2)).toAdd = 0 := by
    simp only [map_mul, map_pow, toAdd_mul, toAdd_pow, hc, toAdd_ofAdd, nsmul_eq_mul]
    omega
  refine ⟨c, (normalizedValuation_eq_one_iff _).mp (toAdd_eq_zero.mp hv), ?_⟩
  rw [defectExponent_mul_sq, hd, hc, toAdd_ofAdd, ← WithTop.coe_add]
  congr 1
  omega
private theorem valuation_le_valuation_sub_sq {a : Kˣ}
    (ha : ¬Even (normalizedValuation K a).toAdd) (ξ : K) :
    valuation K (a : K) ≤ valuation K ((a : K) - ξ ^ 2) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  have hne : valuation K (ξ ^ 2) ≠ valuation K (a : K) := fun h => ha <| by
    have e : (normalizedValuation K (Units.mk0 ξ hξ ^ 2)).toAdd =
        (normalizedValuation K a).toAdd :=
      (toAdd_normalizedValuation_eq_iff_valuation_eq _ _).mpr (by simpa using h)
    rw [← e, map_pow, toAdd_pow]
    exact ⟨_, two_nsmul _⟩
  rcases hne.lt_or_gt with h | h
  · exact (Valuation.map_sub_eq_of_lt_left _ h).ge
  · exact (Valuation.map_sub_eq_of_lt_right _ h).symm ▸ h.le
theorem defectExponent_of_odd {a : Kˣ} (ha : Odd (normalizedValuation K a).toAdd) :
    defectExponent a = (normalizedValuation K a).toAdd := by
  have ha' : ¬Even (normalizedValuation K a).toAdd := Int.not_even_iff_odd.mpr ha
  have hsq : ¬IsSquare a := fun ha => ha' (even_toAdd_normalizedValuation_of_isSquare ha)
  refine le_antisymm ?_ (toAdd_normalizedValuation_le_defectExponent a)
  obtain ⟨ξ, x, hx, hxd⟩ := exists_defectExponent_eq hsq
  rw [← hxd, WithTop.coe_le_coe, toAdd_normalizedValuation_le_iff_valuation_le, hx]
  exact valuation_le_valuation_sub_sq ha' ξ
section UnitDefect
variable {π : 𝒪[K]}
theorem exists_valuation_sub_sq_le_of_lt_natCastValuation (h2 : (2 : K) ≠ 0)
    (hπ : Irreducible π) {u : K} (hu : valuation K u ≤ 1) {ξ : K} {k : ℕ}
    (hk : k < natCastValuation K 2 h2)
    (hξ : valuation K (u - ξ ^ 2) ≤ valuation K (π : K) ^ (2 * k)) :
    ∃ η : K, valuation K (u - η ^ 2) ≤ valuation K (π : K) ^ (2 * k + 1) := by
  have hπ0 : (π : K) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  have hπ1 : valuation K (π : K) < 1 :=
    Valuation.integer.v_irreducible_lt_one (v := valuation K) hπ
  
  have hchar : ringChar 𝓀[K] = 2 :=
    (natCastValuation_ne_zero_iff_ringChar_eq K Nat.prime_two h2).mp (by omega)
  
  set c : K := (u - ξ ^ 2) / (π : K) ^ (2 * k) with hc
  have hcO : c ∈ 𝒪[K] := by
    rw [Valuation.mem_integer_iff, hc, map_div₀, map_pow]
    exact div_le_one_of_le₀ hξ zero_le
  obtain ⟨t, ht⟩ := FiniteField.isSquare_of_char_two hchar
    (IsLocalRing.residue 𝒪[K] ⟨c, hcO⟩)
  obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective t
  have hsmem : (⟨c, hcO⟩ : 𝒪[K]) - s ^ 2 ∈ 𝓂[K] := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    simp [sq, ht]
  have hsv : valuation K (c - (s : K) ^ 2) ≤ valuation K (π : K) := by
    have h := (Set.ext_iff.mp
      (hπ.maximalIdeal_eq_setOfPred_le_v_coe (valuation K))
      ((⟨c, hcO⟩ : 𝒪[K]) - s ^ 2)).mp hsmem
    simpa only [AddSubgroupClass.coe_sub,Subring.coe_pow] using! h
  
  refine ⟨ξ + (π : K) ^ k * (s : K), ?_⟩
  have hcmul : ((π : K) ^ k) ^ 2 * c = u - ξ ^ 2 := by
    rw [hc, ← pow_mul, mul_comm k 2, mul_div_cancel₀ _ (pow_ne_zero _ hπ0)]
  have hid : u - (ξ + (π : K) ^ k * (s : K)) ^ 2
      = ((π : K) ^ k) ^ 2 * (c - (s : K) ^ 2) - 2 * ξ * ((π : K) ^ k * (s : K)) := by
    linear_combination -hcmul
  
  have hb1 : valuation K (((π : K) ^ k) ^ 2 * (c - (s : K) ^ 2))
      ≤ valuation K (π : K) ^ (2 * k + 1) := by
    rw [map_mul, map_pow, map_pow, ← pow_mul, mul_comm k 2,
      pow_succ (valuation K (π : K)) (2 * k)]
    exact mul_le_mul' le_rfl hsv
  have hb2 : valuation K (2 * ξ * ((π : K) ^ k * (s : K)))
      ≤ valuation K (π : K) ^ (2 * k + 1) := by
    have hv2 : valuation K (2 : K) ≤ valuation K (π : K) ^ natCastValuation K 2 h2 :=
      (valuation_natCast_eq_pow hπ 2 h2).le
    have hξ1 : valuation K ξ ≤ 1 :=
      valuation_le_one_of_sub_sq_le_one hu
        (hξ.trans (pow_le_one₀ zero_le hπ1.le))
    have hs1 : valuation K (s : K) ≤ 1 := (Valuation.mem_integer_iff _ _).mp s.2
    calc valuation K (2 * ξ * ((π : K) ^ k * (s : K)))
        = valuation K (2 : K) * valuation K ξ *
            (valuation K (π : K) ^ k * valuation K (s : K)) := by
          rw [map_mul, map_mul, map_mul, map_pow]
      _ ≤ valuation K (π : K) ^ natCastValuation K 2 h2 * 1 * (valuation K (π : K) ^ k * 1) := by
          gcongr
      _ = valuation K (π : K) ^ (natCastValuation K 2 h2 + k) := by
          rw [pow_add, mul_one, mul_one]
      _ ≤ valuation K (π : K) ^ (2 * k + 1) :=
          pow_le_pow_right_of_le_one' hπ1.le (by omega)
  rw [hid]
  exact le_trans ((valuation K).map_sub _ _) (max_le hb1 hb2)
theorem defectExponent_le_two_mul_natCastValuation (h2 : (2 : K) ≠ 0) {u : Kˣ}
    (hu : valuation K (u : K) = 1) (hsq : ¬IsSquare u) :
    defectExponent u ≤ ((2 * natCastValuation K 2 h2 : ℕ) : ℤ) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[K])
  obtain ⟨ξ, x, hx, hxd⟩ := exists_defectExponent_eq hsq
  rw [← hxd, WithTop.coe_le_coe]
  by_contra hcon
  rw [not_le] at hcon
  have hπ1 : valuation K (π : K) < 1 :=
    Valuation.integer.v_irreducible_lt_one (v := valuation K) hπ
  
  have hxv : valuation K (x : K)
      ≤ valuation K (π : K) ^ (2 * natCastValuation K 2 h2 + 1) := by
    have h := (le_toAdd_normalizedValuation_iff_valuation_le_zpow
      (normalizedValuation_irreducible hπ)
      ((2 * natCastValuation K 2 h2 + 1 : ℕ) : ℤ) x).mp (by push_cast; omega)
    simpa only [zpow_natCast, Units.val_mk0] using h
  have hxlt : valuation K (x : K) < 1 :=
    hxv.trans_lt (pow_lt_one₀ zero_le hπ1 (Nat.succ_ne_zero _))
  
  have hξv : valuation K (ξ ^ 2) = 1 := by
    have hsub : (ξ : K) ^ 2 = (u : K) - (x : K) := by rw [hx]; ring
    rw [hsub, Valuation.map_sub_eq_of_lt_left _ (hu ▸ hxlt), hu]
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξv
  set ξu : Kˣ := Units.mk0 ξ hξ0 with hξu
  
  set w : Kˣ := u * (ξu ^ 2)⁻¹ with hw
  have hwval : (w : K) = (u : K) * (ξ ^ 2)⁻¹ := by simp [hw, hξu]
  have hw1 : (w : K) - 1 = (x : K) / ξ ^ 2 := by
    rw [hwval, hx]
    field_simp
  have hwmem : w ∈ unitFiltration K (2 * natCastValuation K 2 h2 + 1) := by
    rw [mem_unitFiltration_succ_valuation _ _ π hπ, hw1, map_div₀, hξv, div_one, map_pow]
    exact hxv
  obtain ⟨z, hz⟩ := unitFiltration_le_range_powMonoidHom_two h2 hwmem
  rw [powMonoidHom_apply] at hz
  refine hsq ⟨z * ξu, ?_⟩
  rw [← sq, mul_pow, hz, hw]
  group
theorem defectExponent_eq_two_mul_natCastValuation_or_odd (h2 : (2 : K) ≠ 0) {u : Kˣ}
    (hu : valuation K (u : K) = 1) (hsq : ¬IsSquare u) :
    defectExponent u = ((2 * natCastValuation K 2 h2 : ℕ) : ℤ) ∨
      ∃ k < natCastValuation K 2 h2, defectExponent u = ((2 * k + 1 : ℕ) : ℤ) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[K])
  obtain ⟨ξ, x, hx, hxd⟩ := exists_defectExponent_eq hsq
  set e := natCastValuation K 2 h2
  set d := (normalizedValuation K x).toAdd
  
  have hd0 : 0 ≤ d := by
    have h := toAdd_normalizedValuation_le_defectExponent u
    rw [← hxd, (normalizedValuation_eq_one_iff u).mpr hu, toAdd_one, WithTop.coe_le_coe] at h
    exact h
  have hdle : d ≤ 2 * e := by
    have h := defectExponent_le_two_mul_natCastValuation h2 hu hsq
    rw [← hxd, WithTop.coe_le_coe] at h
    exact_mod_cast h
  
  have hodd : d < 2 * e → Odd d := by
    intro hlt
    rw [← Int.not_even_iff_odd]
    rintro ⟨m, hm⟩
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = m := ⟨m.toNat, Int.toNat_of_nonneg (by omega)⟩
    have hξv : valuation K ((u : K) - ξ ^ 2) = valuation K (π : K) ^ (2 * k) := by
      have h := (toAdd_normalizedValuation_eq_iff_valuation_eq_zpow
        (normalizedValuation_irreducible hπ) ((2 * k : ℕ) : ℤ) x).mp (by push_cast; omega)
      rw [hx] at h
      simpa only [zpow_natCast, Units.val_mk0] using h
    obtain ⟨η, hη⟩ := exists_valuation_sub_sq_le_of_lt_natCastValuation h2 hπ hu.le
      (k := k) (by omega) hξv.le
    have hle := (valuation_le_valuation_sub_sq_of_eq hsq hxd η).trans hη
    have h := (le_toAdd_normalizedValuation_iff_valuation_le_zpow
      (normalizedValuation_irreducible hπ) ((2 * k + 1 : ℕ) : ℤ) x).mpr
      (by simpa only [zpow_natCast, Units.val_mk0] using hle)
    push_cast at h
    omega
  rcases eq_or_lt_of_le hdle with heq | hlt
  · left
    rw [← hxd]
    exact_mod_cast heq
  · obtain ⟨m, hm⟩ := hodd hlt
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = m := ⟨m.toNat, Int.toNat_of_nonneg (by omega)⟩
    have hd_eq : d = ((2 * k + 1 : ℕ) : ℤ) := by
      push_cast
      omega
    exact Or.inr ⟨k, by omega, by rw [← hxd, hd_eq]⟩
theorem exists_eisenstein_coefficients_of_defectExponent_eq_odd {π : 𝒪[K]} (hπ : Irreducible π)
    {u : Kˣ} (hu : valuation K (u : K) = 1) {k : ℕ}
    (hd : defectExponent u = ((2 * k + 1 : ℕ) : ℤ)) :
    ∃ (b : K) (t c : 𝒪[K]),
      valuation K ((u : K) - b ^ 2) = valuation K (π : K) ^ (2 * k + 1) ∧
      t ∈ 𝓂[K] ∧ Irreducible c ∧
      (t : K) = 2 * b / (π : K) ^ k ∧
      (c : K) = (b ^ 2 - (u : K)) / (π : K) ^ (2 * k) := by
  have hsq := not_isSquare_of_defectExponent_eq hd
  have hπ1 : valuation K (π : K) < 1 := Valuation.integer.v_irreducible_lt_one hπ
  have hπpos : 0 < valuation K (π : K) := Valuation.integer.v_irreducible_pos hπ
  obtain ⟨b, y, hy, hyd⟩ := exists_defectExponent_eq hsq
  rw [hd, WithTop.coe_inj] at hyd
  have hyv : valuation K (y : K) = valuation K (π : K) ^ (2 * k + 1) := by
    simpa only [Units.val_mk0, zpow_natCast] using
      (toAdd_normalizedValuation_eq_iff_valuation_eq_zpow
        (normalizedValuation_irreducible hπ) _ y).mp hyd
  have hcv : valuation K ((b ^ 2 - (u : K)) / (π : K) ^ (2 * k)) = valuation K (π : K) := by
    rw [map_div₀, ← neg_sub, Valuation.map_neg, ← hy, hyv, map_pow, pow_succ,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hπpos.ne')]
  have htv : valuation K (2 * b / (π : K) ^ k) < 1 := by
    by_cases h2 : (2 : K) = 0
    · simp [h2]
    · have hb : valuation K b ≤ 1 := valuation_le_one_of_sub_sq_le_one hu.le
        (hy ▸ hyv ▸ pow_le_one₀ zero_le hπ1.le)
      have hk : k < natCastValuation K 2 h2 := by
        have h := defectExponent_le_two_mul_natCastValuation h2 hu hsq
        rw [hd, WithTop.coe_le_coe, Nat.cast_le] at h; omega
      rw [map_div₀, map_mul, show valuation K (2 : K) = _ from valuation_natCast_eq_pow hπ 2 h2,
        map_pow, div_lt_one₀ (pow_pos hπpos k)]
      exact (mul_le_mul' le_rfl hb).trans_lt
        (by simpa only [mul_one] using pow_lt_pow_right_of_lt_one₀ hπpos hπ1 hk)
  exact ⟨b, ⟨_, htv.le⟩, ⟨_, hcv.trans_le hπ1.le⟩, hy ▸ hyv,
    (valuation K).mem_maximalIdeal_iff.mpr htv, irreducible_of_valuation_eq hπ hcv, rfl, rfl⟩
end UnitDefect
end TauCeti
end
end

-- TauCeti.Algebra.Group.ElementaryTwoQuotient.KleinFour
section
namespace TauCeti
theorem isAddKleinFour_of_natCard_eq_four {A : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    (hcard : Nat.card A = 4) : IsAddKleinFour A := by
  let _ : Finite A := Nat.finite_of_card_ne_zero (by omega)
  let _ : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact ⟨hcard, (AddMonoid.exponent_eq_prime_iff Nat.prime_two).mpr fun a ha ↦
    addOrderOf_eq_prime (ZModModule.char_nsmul_eq_zero 2 a) ha⟩
variable {G : Type*} [CommGroup G]
end TauCeti
end

-- TauCeti.NumberTheory.LocalField.SquareClass
section
open ValuativeRel IsLocalRing IsNonarchimedeanLocalField
namespace TauCeti
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
@[simp]
theorem card_squareClass (h2 : (2 : K) ≠ 0) :
    Nat.card (MultiplicativeSquareClassGroup K) =
      4 * Nat.card 𝓀[K] ^ natCastValuation K 2 h2 :=
  (Nat.card_congr (QuotientGroup.quotientMulEquivOfEq
    (square_eq_range_powMonoidHom (G := Kˣ))).toEquiv).trans (card_squareClasses h2)
@[simp]
theorem card_squareClass_of_odd (h2 : IsUnit (2 : 𝒪[K])) :
    Nat.card (MultiplicativeSquareClassGroup K) = 4 :=
  (Nat.card_congr (QuotientGroup.quotientMulEquivOfEq
    (square_eq_range_powMonoidHom (G := Kˣ))).toEquiv).trans
      (card_squareClasses_of_isUnit h2)
@[simp]
theorem natCard_squareClassGroup_of_isUnit_two (h2 : IsUnit (2 : 𝒪[K])) :
    Nat.card (SquareClassGroup K) = 4 := by
  rw [← natCard_multiplicativeSquareClassGroup]
  exact card_squareClass_of_odd h2
theorem isAddKleinFour_squareClassGroup_of_isUnit_two (h2 : IsUnit (2 : 𝒪[K])) :
    IsAddKleinFour (SquareClassGroup K) :=
  isAddKleinFour_of_natCard_eq_four (natCard_squareClassGroup_of_isUnit_two h2)
theorem squareClass_ne_zero_and_ne_of_isUniformizer_of_even_of_not_isSquare
    {u π : Kˣ} (hπ : IsUniformizer K π)
    (hu : Even (normalizedValuation K u).toAdd) (hu' : ¬IsSquare u) :
    squareClass u ≠ 0 ∧ squareClass π ≠ 0 ∧ squareClass (u * π) ≠ 0 ∧
      squareClass u ≠ squareClass π ∧ squareClass u ≠ squareClass (u * π) ∧
      squareClass π ≠ squareClass (u * π) := by
  let _ : AddCommGroup (SquareClassGroup K) :=
    QuotientAddGroup.Quotient.addCommGroup (Subgroup.square Kˣ).toAddSubgroup
  have h0u : squareClass u ≠ 0 := (squareClass_eq_zero_iff u).not.mpr hu'
  have h0π : squareClass π ≠ 0 :=
    (squareClass_eq_zero_iff π).not.mpr (not_isSquare_of_isUniformizer hπ)
  have hne : ¬IsSquare (u * π) := by
    simpa [mul_comm] using
      not_isSquare_mul_of_isUniformizer_of_even_toAdd_normalizedValuation hπ hu
  have huπ : squareClass u ≠ squareClass π :=
    (squareClass_eq_iff_isSquare_mul u π).not.mpr hne
  have h0uπ : squareClass (u * π) ≠ 0 :=
    (squareClass_eq_zero_iff (u * π)).not.mpr hne
  have hu_uπ : squareClass u ≠ squareClass (u * π) := by
    rw [squareClass_mul]
    exact left_ne_add.mpr h0π
  have hπ_uπ : squareClass π ≠ squareClass (u * π) := by
    rw [squareClass_mul]
    exact right_ne_add.mpr h0u
  exact ⟨h0u, h0π, h0uπ, huπ, hu_uπ, hπ_uπ⟩
theorem eq_zero_or_eq_squareClass_of_isUnit_two (h2 : IsUnit (2 : 𝒪[K])) {π u : Kˣ}
    (hπ : IsUniformizer K π) (hu : Even (normalizedValuation K u).toAdd) (hu' : ¬IsSquare u) :
    ∀ x : SquareClassGroup K,
      x = 0 ∨ x = squareClass u ∨ x = squareClass π ∨ x = squareClass (u * π) := by
  let _ : IsAddKleinFour (SquareClassGroup K) :=
    isAddKleinFour_squareClassGroup_of_isUnit_two h2
  obtain ⟨h0u, h0π, _, huπ, _, _⟩ :=
    squareClass_ne_zero_and_ne_of_isUniformizer_of_even_of_not_isSquare hπ hu hu'
  intro x
  by_cases hx : x = 0
  · exact Or.inl hx
  by_cases hxu : x = squareClass u
  · exact Or.inr (Or.inl hxu)
  by_cases hxπ : x = squareClass π
  · exact Or.inr (Or.inr (Or.inl hxπ))
  · exact Or.inr (Or.inr (Or.inr <| by
      rw [squareClass_mul]
      exact IsAddKleinFour.eq_add_of_ne_all h0u h0π huπ hx hxu hxπ))
theorem exists_isSquare_mul_of_isUnit_two (h2 : IsUnit (2 : 𝒪[K])) {π u : Kˣ}
    (hπ : IsUniformizer K π) (hu : Even (normalizedValuation K u).toAdd) (hu' : ¬IsSquare u)
    (a : Kˣ) :
    ∃ r ∈ ({1, u, π, u * π} : Set Kˣ), IsSquare (a * r) := by
  classical
  rcases eq_zero_or_eq_squareClass_of_isUnit_two h2 hπ hu hu' (squareClass a) with
    h | h | h | h
  · exact ⟨1, by simp, by simpa using (squareClass_eq_zero_iff a).mp h⟩
  · exact ⟨u, by simp, (squareClass_eq_iff_isSquare_mul a u).mp h⟩
  · exact ⟨π, by simp, (squareClass_eq_iff_isSquare_mul a π).mp h⟩
  · exact ⟨u * π, by simp, (squareClass_eq_iff_isSquare_mul a (u * π)).mp h⟩
theorem isSquare_or_isSquare_mul_of_isUnit_two (h2 : IsUnit (2 : 𝒪[K])) {u w : Kˣ}
    (hu : Even (normalizedValuation K u).toAdd) (hu' : ¬IsSquare u)
    (hw : Even (normalizedValuation K w).toAdd) : IsSquare w ∨ IsSquare (w * u) := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer K
  obtain ⟨r, hr, hsq⟩ := exists_isSquare_mul_of_isUnit_two h2 hπ hu hu' w
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl (by simpa using hsq)
  · exact Or.inr hsq
  · exact absurd (by simpa [mul_comm] using hsq)
      (not_isSquare_mul_of_isUniformizer_of_even_toAdd_normalizedValuation hπ hw (w := w))
  · exact absurd (by simpa [mul_assoc, mul_comm, mul_left_comm] using hsq)
      (not_isSquare_mul_of_isUniformizer_of_even_toAdd_normalizedValuation hπ
        (by rw [map_mul, toAdd_mul]; exact hw.add hu) (w := w * u))
end TauCeti
end

-- TauCeti.NumberTheory.LocalField.UnitSquareClasses
section
section
open ValuativeRel IsNonarchimedeanLocalField
namespace TauCeti
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
def unitSquareClasses : Subgroup (Kˣ ⧸ Subgroup.square Kˣ) :=
  ((QuotientGroup.mk' (Subgroup.square Kˣ)).comp
    (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K))).range
omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem mem_unitSquareClasses_iff (c : Kˣ ⧸ Subgroup.square Kˣ) :
    c ∈ unitSquareClasses K ↔ ∃ u : 𝒪[K]ˣ,
      QuotientGroup.mk' (Subgroup.square Kˣ)
        (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u) = c := Iff.rfl
def squareClassValuation :
    (Kˣ ⧸ Subgroup.square Kˣ) →* Multiplicative (ZMod 2) :=
  QuotientGroup.lift (Subgroup.square Kˣ)
    (normalizedValuationMod K 2).toMultiplicativeRight (by
      intro a ha
      rw [MonoidHom.mem_ker]
      apply Multiplicative.toAdd.injective
      simpa only [AddMonoidHom.coe_toMultiplicativeRight, Function.comp_apply,
        normalizedValuationMod_ofMul, toAdd_ofAdd, toAdd_one] using
        (even_toAdd_normalizedValuation_of_isSquare
        (Subgroup.mem_square.mp ha)).intCast_zmod_two)
@[simp]
theorem squareClassValuation_mk (a : Kˣ) :
    squareClassValuation K (a : Kˣ ⧸ Subgroup.square Kˣ) =
      Multiplicative.ofAdd ((normalizedValuation K a).toAdd : ZMod 2) := by
  exact congrArg Multiplicative.ofAdd (normalizedValuationMod_ofMul (K := K) 2 a)
theorem squareClassValuation_surjective : Function.Surjective (squareClassValuation K) := by
  apply QuotientGroup.lift_surjective_of_surjective
  exact Multiplicative.ofAdd.surjective.comp
    ((normalizedValuationMod_surjective (K := K) 2).comp Additive.ofMul.surjective)
@[simp]
theorem mk_mem_unitSquareClasses_iff (a : Kˣ) :
    (a : Kˣ ⧸ Subgroup.square Kˣ) ∈ unitSquareClasses K ↔
      Even (normalizedValuation K a).toAdd := by
  constructor
  · rintro ⟨u, hu⟩
    have h := congrArg (squareClassValuation K) hu
    simp only [MonoidHom.coe_comp, Function.comp_apply, QuotientGroup.mk'_apply,
      squareClassValuation_mk, normalizedValuation_integerUnits, toAdd_one, Int.cast_zero] at h
    exact ZMod.intCast_eq_zero_iff_even.mp (Multiplicative.ofAdd.injective h.symm)
  · intro ha
    obtain ⟨π, hπ⟩ := exists_isUniformizer K
    have hv := (isUniformizer_def π).mp hπ
    let b := a * π ^ (-(normalizedValuation K a).toAdd)
    obtain ⟨u, -, hu⟩ := mem_unitFiltration_iff_exists.mp
      (mul_zpow_neg_mem_unitFiltration_zero hv a)
    have hub : Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u = b := Units.ext hu
    refine (mem_unitSquareClasses_iff K _).mpr ⟨u, ?_⟩
    rw [hub]
    have hs : QuotientGroup.mk' (Subgroup.square Kˣ)
        (π ^ (-(normalizedValuation K a).toAdd)) = 1 := by
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_square]
      exact ha.neg.isSquare_zpow π
    dsimp only [b]
    rw [map_mul, hs, mul_one, QuotientGroup.mk'_apply]
theorem unitSquareClasses_eq_ker_squareClassValuation :
    unitSquareClasses K = (squareClassValuation K).ker := by
  ext c
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.square Kˣ) c
  simp [MonoidHom.mem_ker, ofAdd_eq_one, ZMod.intCast_eq_zero_iff_even]
@[simp]
theorem unitSquareClasses_index : (unitSquareClasses K).index = 2 := by
  rw [unitSquareClasses_eq_ker_squareClassValuation, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (squareClassValuation_surjective K), Subgroup.card_top]
  exact Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod 2) ≃ ZMod 2)
    |>.trans (by simp)
theorem card_unitSquareClasses (h2 : (2 : K) ≠ 0) :
    Nat.card (unitSquareClasses K) = 2 * Nat.card 𝓀[K] ^ natCastValuation K 2 h2 := by
  have h := (unitSquareClasses K).card_mul_index
  rw [unitSquareClasses_index, card_squareClass h2] at h
  omega
section Padic
variable (p : ℕ) [Fact p.Prime]
end Padic
end TauCeti
end
end

-- TauCeti.NumberTheory.LocalField.QuadraticForm.Norm.SquareClasses
section
section
open ValuativeRel IsNonarchimedeanLocalField
namespace TauCeti
section ValuedField
variable {K : Type*} [Field K] [ValuativeRel K]
def unitQuadraticNormSquareClasses (a : K) : Subgroup (Kˣ ⧸ Subgroup.square Kˣ) :=
  (quadraticNormSubgroup a ⊓ (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K)).range).map
    squareClassHom
theorem unitQuadraticNormSquareClasses_def (a : K) :
    unitQuadraticNormSquareClasses a =
      (quadraticNormSubgroup a ⊓ (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K)).range).map
        squareClassHom :=
  (rfl)
theorem mem_unitQuadraticNormSquareClasses_iff (a : K) (q : Kˣ ⧸ Subgroup.square Kˣ) :
    q ∈ unitQuadraticNormSquareClasses a ↔
      ∃ b : Kˣ, b ∈ quadraticNormSubgroup a ∧ valuation K (b : K) = 1 ∧ squareClassHom b = q := by
  simp only [unitQuadraticNormSquareClasses, Subgroup.mem_map, Subgroup.mem_inf,
    MonoidHom.mem_range]
  refine ⟨fun ⟨b, ⟨hb, u, hub⟩, hbq⟩ ↦ ⟨b, hb, ?_, hbq⟩,
    fun ⟨b, hb, hbv, hbq⟩ ↦ ⟨b, ⟨hb, ((Valuation.integer.integers (valuation K)).isUnit_of_one'
      (x := ⟨(b : K), hbv.le⟩) hbv).unit, by ext; simp⟩, hbq⟩⟩
  rw [← congrArg Units.val hub]
  exact (Valuation.integer.integers (valuation K)).valuation_unit u
theorem unitQuadraticNormSquareClasses_le_unitSquareClasses (a : K) :
    unitQuadraticNormSquareClasses a ≤ unitSquareClasses K := by
  rintro _ ⟨_, ⟨_, u, rfl⟩, rfl⟩
  exact (mem_unitSquareClasses_iff K _).mpr ⟨u, (squareClassHom_apply _).symm⟩
@[simp]
theorem unitQuadraticNormSquareClasses_mul_sq (a : K) (c : Kˣ) :
    unitQuadraticNormSquareClasses (a * (c : K) ^ 2) = unitQuadraticNormSquareClasses a := by
  simp only [unitQuadraticNormSquareClasses_def, quadraticNormSubgroup_mul_sq]
end ValuedField
section LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
theorem relIndex_unitQuadraticNormSquareClasses (a : K) :
    (unitQuadraticNormSquareClasses a).relIndex (unitSquareClasses K) =
      ((quadraticNormSubgroup a).subgroupOf (unitFiltration K 0)).index := by
  let φ : unitFiltration K 0 →* unitSquareClasses K :=
    (squareClassHom.comp (unitFiltration K 0).subtype).codRestrict (unitSquareClasses K) fun u ↦ by
      obtain ⟨w, -, hwu⟩ := mem_unitFiltration_iff_exists.mp u.2
      exact (mem_unitSquareClasses_iff K _).mpr ⟨w, by
        rw [MonoidHom.comp_apply, Subgroup.coe_subtype, squareClassHom_apply,
          QuotientGroup.mk'_apply]; congr 1; exact Units.ext hwu⟩
  have hφ_surj : Function.Surjective φ := fun ⟨q, hq⟩ ↦ by
    obtain ⟨w, rfl⟩ := (mem_unitSquareClasses_iff K q).mp hq
    refine ⟨⟨Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) w, (mem_unitFiltration_zero _).mpr
      ((Valuation.integer.integers (valuation K)).valuation_unit w)⟩, ?_⟩
    ext; simp [φ, squareClassHom_apply]
  let H := (unitQuadraticNormSquareClasses a).subgroupOf (unitSquareClasses K)
  have hcomap : H.comap φ = (quadraticNormSubgroup a).subgroupOf (unitFiltration K 0) := by
    ext u
    simp only [H, φ, Subgroup.mem_comap, Subgroup.mem_subgroupOf, MonoidHom.codRestrict_apply,
      MonoidHom.comp_apply, Subgroup.coe_subtype, mem_unitQuadraticNormSquareClasses_iff]
    refine ⟨fun ⟨b, hb, _, hbu⟩ ↦ ?_, fun hu ↦ ⟨u, hu, (mem_unitFiltration_zero _).mp u.2, rfl⟩⟩
    have hsq : b⁻¹ * (u : Kˣ) ∈ Subgroup.square Kˣ := by
      rwa [← QuotientGroup.eq, ← squareClassHom_apply, ← squareClassHom_apply]
    simpa only [mul_inv_cancel_left] using
      (quadraticNormSubgroup a).mul_mem hb (square_le_quadraticNormSubgroup a hsq)
  rw [Subgroup.relIndex, ← hcomap, Subgroup.index_comap_of_surjective H hφ_surj]
end LocalField
end TauCeti
end
end

-- TauCeti.RingTheory.LocalRing.MaximalIdeal.Basic
section
namespace Irreducible
variable {R : Type*} [CommSemiring R] [IsLocalRing R]
theorem mem_maximalIdeal {c : R} (hc : Irreducible c) : c ∈ IsLocalRing.maximalIdeal R :=
  (IsLocalRing.mem_maximalIdeal c).mpr hc.not_isUnit
theorem ne_mul_of_mem_maximalIdeal {c x y : R} (hc : Irreducible c)
    (hx : x ∈ IsLocalRing.maximalIdeal R) (hy : y ∈ IsLocalRing.maximalIdeal R) :
    c ≠ x * y := fun h ↦
  (hc.isUnit_or_isUnit h).elim ((IsLocalRing.mem_maximalIdeal x).mp hx)
    ((IsLocalRing.mem_maximalIdeal y).mp hy)
end Irreducible
end

-- TauCeti.RingTheory.Valuation.Irreducible
section
namespace TauCeti
variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀}
theorem valuation_lt_one_mul_ne_irreducible {c : v.integer} (hc : Irreducible c) {x y : K}
    (hx : v x < 1) (hy : v y < 1) : x * y ≠ (c : K) := fun h ↦
  hc.ne_mul_of_mem_maximalIdeal (x := ⟨x, hx.le⟩) (y := ⟨y, hy.le⟩)
    (v.mem_maximalIdeal_iff.mpr hx) (v.mem_maximalIdeal_iff.mpr hy) (Subtype.ext h.symm)
theorem valuation_le_of_mem_maximalIdeal {c m : v.integer} (hc : Irreducible c)
    (hm : m ∈ IsLocalRing.maximalIdeal v.integer) : v (m : K) ≤ v (c : K) := by
  by_contra! hlt
  obtain ⟨-, d, hdu, hcd⟩ := (Valuation.integer.integers v).dvdNotUnit_iff_lt.mpr hlt
  exact (hc.isUnit_or_isUnit hcd).elim ((IsLocalRing.mem_maximalIdeal m).mp hm) hdu
theorem valuation_le_mul_of_div_lt_one {c : v.integer} (hc : Irreducible c) {x y : K}
    (hy0 : 0 < v y) (hxy1 : v (x / y) < 1) :
    v x ≤ v (c : K) * v y := by
  simpa only [map_div₀, div_le_iff₀ hy0] using valuation_le_of_mem_maximalIdeal
    (m := ⟨x / y, hxy1.le⟩) hc (v.mem_maximalIdeal_iff.mpr hxy1)
theorem valuation_sq_ne_valuation_mul_sq {c : v.integer} (hc : Irreducible c) {x y : K}
    (hy : y ≠ 0) : v (x ^ 2) ≠ v ((c : K) * y ^ 2) := fun h ↦ by
  have hy0 : v y ≠ 0 := ((Valuation.pos_iff v).mpr hy).ne'
  rcases eq_or_ne x 0 with rfl | hx
  · exact (mul_ne_zero (Valuation.integer.v_irreducible_pos hc).ne' (pow_ne_zero 2 hy0))
      (by simpa using h.symm)
  have hx0 : v x ≠ 0 := ((Valuation.pos_iff v).mpr hx).ne'
  have hdiv : v (x / y) ^ 2 = v (c : K) := by
    rw [← map_pow, div_pow, map_div₀, h, map_mul, map_pow,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 hy0)]
  have hu1 : v (x / y) < 1 := not_le.mp fun hge ↦
    (hdiv ▸ Valuation.integer.v_irreducible_lt_one hc).not_ge (one_le_pow₀ hge)
  have hw1 : v ((c : K) * y / x) < 1 := by
    rwa [map_div₀, map_mul, ← hdiv, sq, map_div₀, mul_div_assoc, mul_assoc,
      div_mul_div_cancel₀ hy0, div_self hx0, mul_one, ← map_div₀]
  exact valuation_lt_one_mul_ne_irreducible hc hu1 hw1 (by field_simp)
theorem exists_valuation_eq_pow_irreducible (v : Valuation K Γ₀) [IsDiscreteValuationRing v.integer]
    {c x : v.integer} (hx : x ≠ 0) (hc : Irreducible c) :
    ∃ n : ℕ, v (x : K) = v (c : K) ^ n := by
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hc
  have hu : v ((u : v.integer) : K) = 1 := (Valuation.integer.integers v).valuation_unit u
  exact ⟨n, by simp [hu]⟩
end TauCeti
end

-- TauCeti.NumberTheory.LocalField.QuadraticForm.Norm.Eisenstein.Basic
section
section
open ValuativeRel IsLocalRing IsNonarchimedeanLocalField
namespace TauCeti
section ValuedField
variable {K : Type*} [Field K] [ValuativeRel K]
theorem valuation_sq_sub_mul_add_mul_sq {t c : 𝒪[K]} (ht : t ∈ 𝓂[K]) (hc : Irreducible c)
    (x y : K) :
    valuation K (x ^ 2 - (t : K) * x * y + (c : K) * y ^ 2) =
      max (valuation K (x ^ 2)) (valuation K ((c : K) * y ^ 2)) := by
  rcases eq_or_ne y 0 with rfl | hy; · simp
  rcases eq_or_ne x 0 with rfl | hx; · simp
  have hc1 : valuation K (c : K) < 1 := Valuation.integer.v_irreducible_lt_one hc
  have hc0 : 0 < valuation K (c : K) := Valuation.integer.v_irreducible_pos hc
  have htc : valuation K (t : K) ≤ valuation K (c : K) := valuation_le_of_mem_maximalIdeal hc ht
  have hx0 : 0 < valuation K x := (Valuation.pos_iff _).mpr hx
  have hy0 : 0 < valuation K y := (Valuation.pos_iff _).mpr hy
  rcases (valuation_sq_ne_valuation_mul_sq hc hy).lt_or_gt with hlt | hgt
  · have hxy1 : valuation K (x / y) < 1 := not_le.mp fun hge ↦
      (hlt.trans (by rw [map_mul, map_pow]; exact mul_lt_of_lt_one_left (pow_pos hy0 2) hc1)).not_ge
        (by rw [map_pow, ← one_le_div₀ (pow_pos hy0 2), ← div_pow, ← map_div₀]
            exact one_le_pow₀ hge)
    have hmid : valuation K ((t : K) * x * y) < valuation K ((c : K) * y ^ 2) := by
      rw [map_mul, map_mul, map_mul, map_pow, sq]
      exact (mul_le_mul' (mul_le_mul' htc (valuation_le_mul_of_div_lt_one hc hy0 hxy1))
        le_rfl).trans_lt (by simpa only [one_mul, mul_assoc, mul_left_comm] using
          mul_lt_mul_of_pos_right hc1 (mul_pos hc0 (mul_pos hy0 hy0)))
    rw [(valuation K).map_add_eq_of_lt_right
      (((valuation K).map_sub _ _).trans_lt (max_lt hlt hmid)), max_eq_right hlt.le]
  · have hyx : valuation K y ≤ valuation K x := not_lt.mp fun hlt' ↦ hgt.not_ge <| by
      rw [map_pow, sq, map_mul, map_pow, sq]
      exact (mul_le_mul' (valuation_le_mul_of_div_lt_one hc hy0
        (by rwa [map_div₀, div_lt_one₀ hy0])) hlt'.le).trans_eq (by ac_rfl)
    have hsub : valuation K (x ^ 2 - (t : K) * x * y) = valuation K (x ^ 2) :=
      (valuation K).map_sub_eq_of_lt_left <| by
        rw [map_mul, map_mul, map_pow, sq, mul_assoc]
        exact (mul_le_mul' htc (mul_le_mul' le_rfl hyx)).trans_lt
          (by simpa only [one_mul] using mul_lt_mul_of_pos_right hc1 (mul_pos hx0 hx0))
    rw [(valuation K).map_add_eq_of_lt_left (hsub.symm ▸ hgt), hsub, max_eq_left hgt.le]
theorem valuation_sq_sub_mul_add_mul_sq_eq_one_iff {t c : 𝒪[K]} (ht : t ∈ 𝓂[K])
    (hc : Irreducible c) (x y : K) :
    valuation K (x ^ 2 - (t : K) * x * y + (c : K) * y ^ 2) = 1 ↔
      valuation K x = 1 ∧ valuation K y ≤ 1 := by
  have hc1 : valuation K (c : K) < 1 := Valuation.integer.v_irreducible_lt_one hc
  have hc0 : 0 < valuation K (c : K) := Valuation.integer.v_irreducible_pos hc
  rw [valuation_sq_sub_mul_add_mul_sq ht hc]
  constructor
  · intro h
    have hcy_le : valuation K ((c : K) * y ^ 2) ≤ 1 := (le_max_right _ _).trans_eq h
    have hy1 : valuation K y ≤ 1 := not_lt.mp fun hygt ↦ by
      have hy0 : y ≠ 0 := by rintro rfl; simp at hygt
      have hcy1 : valuation K ((c : K) * y) < 1 := by
        refine (?_ : _ < valuation K ((c : K) * y ^ 2)).trans_le hcy_le
        rw [map_mul, map_mul, map_pow, sq, ← mul_assoc]
        simpa only [mul_one] using
          mul_lt_mul_of_pos_left hygt (mul_pos hc0 (zero_le.trans_lt hygt))
      exact valuation_lt_one_mul_ne_irreducible (y := 1 / y) hc hcy1
        (by rwa [map_div₀, map_one, div_lt_one₀ (zero_le.trans_lt hygt)]) (by field_simp)
    have hcy_lt : valuation K ((c : K) * y ^ 2) < 1 := by
      rw [map_mul, map_pow]
      exact (mul_le_mul' le_rfl (pow_le_one₀ zero_le hy1)).trans_lt (by simpa using hc1)
    have hx2 : valuation K (x ^ 2) = 1 :=
      ((max_eq_iff.mp h).resolve_right fun h' ↦ hcy_lt.ne h'.1).1
    exact ⟨by simpa only [map_pow, pow_eq_one_iff_left (by decide : 2 ≠ 0)] using hx2, hy1⟩
  · rintro ⟨hx, hy⟩
    rw [map_pow, hx, one_pow]
    refine max_eq_left ?_
    rw [map_mul, map_pow]
    exact (mul_le_mul' hc1.le (pow_le_one₀ zero_le hy)).trans (by simp)
theorem valuation_one_sub_mul_add_mul_sq {t c : 𝒪[K]} (ht : t ∈ 𝓂[K]) (hc : c ∈ 𝓂[K])
    (v : 𝒪[K]) :
    valuation K (1 - (t : K) * (v : K) + (c : K) * (v : K) ^ 2) = 1 := by
  have hlt : valuation K (((-(t * v) + c * v ^ 2 : 𝒪[K]) : K)) < 1 :=
    (valuation K).mem_maximalIdeal_iff.mp
      (by rw [mul_comm t, mul_comm c]; exact add_mem (neg_mem (Ideal.mul_mem_left _ v ht)) (Ideal.mul_mem_left _ (v ^ 2) hc))
  rw [show 1 - (t : K) * (v : K) + (c : K) * (v : K) ^ 2 =
    1 + ((-(t * v) + c * v ^ 2 : 𝒪[K]) : K) by push_cast; ring,
    (valuation K).map_one_add_of_lt hlt]
theorem one_sub_mul_add_mul_sq_ne_zero {t c : 𝒪[K]} (ht : t ∈ 𝓂[K]) (hc : c ∈ 𝓂[K]) (v : 𝒪[K]) :
    1 - (t : K) * (v : K) + (c : K) * (v : K) ^ 2 ≠ 0 := fun h ↦ by
  simpa [h] using valuation_one_sub_mul_add_mul_sq ht hc v
theorem isUnit_one_sub_mul_add_mul_mul {t c : 𝒪[K]} (ht : t ∈ 𝓂[K]) (hc : c ∈ 𝓂[K])
    (v s : 𝒪[K]) : IsUnit (1 - t * s + c * v * s) := by
  rw [show 1 - t * s + c * v * s = 1 - (t * s - c * v * s) by ring]
  exact IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ ((IsLocalRing.mem_maximalIdeal _).mp
    (sub_mem (Ideal.mul_mem_right s _ ht) (mul_assoc c v s ▸ Ideal.mul_mem_right (v * s) _ hc)))
theorem isUnit_one_sub_mul_mul {c : 𝒪[K]} (hc : c ∈ 𝓂[K]) (s r : 𝒪[K]) :
    IsUnit (1 - c * s * r) :=
  IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
    ((IsLocalRing.mem_maximalIdeal _).mp (mul_assoc c s r ▸ Ideal.mul_mem_right (s * r) _ hc))
def eisensteinNormCompose {t c : 𝒪[K]} (ht : t ∈ 𝓂[K]) (hc : c ∈ 𝓂[K]) (v s : 𝒪[K]) : 𝒪[K] :=
  (v - s) * ↑(isUnit_one_sub_mul_add_mul_mul ht hc v s).unit⁻¹
@[simp]
theorem eisensteinNormCompose_mul {t c : 𝒪[K]} (ht : t ∈ 𝓂[K]) (hc : c ∈ 𝓂[K]) (v s : 𝒪[K]) :
    eisensteinNormCompose ht hc v s * (1 - t * s + c * v * s) = v - s := by
  rw [eisensteinNormCompose, mul_assoc,
    IsUnit.val_inv_mul (isUnit_one_sub_mul_add_mul_mul ht hc v s), mul_one]
@[simp]
theorem eisensteinNormCompose_self {t c : 𝒪[K]} (ht : t ∈ 𝓂[K]) (hc : c ∈ 𝓂[K]) (s : 𝒪[K]) :
    eisensteinNormCompose ht hc s s = 0 := by simp [eisensteinNormCompose]
def eisensteinNormComposeEquiv {t c : 𝒪[K]} (ht : t ∈ 𝓂[K]) (hc : c ∈ 𝓂[K]) (s : 𝒪[K]) :
    𝒪[K] ≃ 𝒪[K] where
  toFun v := eisensteinNormCompose ht hc v s
  invFun r := (s + r * (1 - t * s)) * ↑(isUnit_one_sub_mul_mul hc s r).unit⁻¹
  left_inv v := by
    have hr := eisensteinNormCompose_mul ht hc v s
    have h1 : s + eisensteinNormCompose ht hc v s * (1 - t * s) =
        v * (1 - c * s * eisensteinNormCompose ht hc v s) :=
      (isUnit_one_sub_mul_add_mul_mul ht hc v s).mul_left_cancel
        (by linear_combination (1 - t * s + c * v * s) * hr)
    dsimp only; rw [h1, mul_assoc, (isUnit_one_sub_mul_mul hc s _).mul_val_inv, mul_one]
  right_inv r := by
    have huy := isUnit_one_sub_mul_mul hc s r
    set v := (s + r * (1 - t * s)) * (↑huy.unit⁻¹ : 𝒪[K])
    have hv : v * (1 - c * s * r) = s + r * (1 - t * s) := by
      dsimp only [v]; rw [mul_assoc, huy.val_inv_mul, mul_one]
    have h1 : v - s = r * (1 - t * s + c * v * s) :=
      huy.mul_left_cancel (by linear_combination (1 - c * s * r) * hv)
    dsimp only [eisensteinNormCompose]
    rw [h1, mul_assoc, (isUnit_one_sub_mul_add_mul_mul ht hc v s).mul_val_inv, mul_one]
@[simp]
theorem eisensteinNormComposeEquiv_apply {t c : 𝒪[K]} (ht : t ∈ 𝓂[K]) (hc : c ∈ 𝓂[K])
    (s v : 𝒪[K]) :
    eisensteinNormComposeEquiv ht hc s v = eisensteinNormCompose ht hc v s := by
  simp only [eisensteinNormComposeEquiv, Equiv.coe_fn_mk]
theorem eisensteinNormCompose_sub_mem_iff {t c : 𝒪[K]} (ht : t ∈ 𝓂[K]) (hc : c ∈ 𝓂[K])
    (I : Ideal 𝒪[K]) (v₁ v₂ s : 𝒪[K]) :
    eisensteinNormCompose ht hc v₁ s - eisensteinNormCompose ht hc v₂ s ∈ I ↔ v₁ - v₂ ∈ I := by
  have h1 := eisensteinNormCompose_mul ht hc v₁ s
  have h2 := eisensteinNormCompose_mul ht hc v₂ s
  rw [← I.mul_unit_mem_iff_mem (isUnit_one_sub_mul_add_mul_mul ht hc v₁ s),
    ← I.mul_unit_mem_iff_mem (isUnit_one_sub_mul_add_mul_mul ht hc v₂ s),
    show (eisensteinNormCompose ht hc v₁ s - eisensteinNormCompose ht hc v₂ s) *
      (1 - t * s + c * v₁ * s) * (1 - t * s + c * v₂ * s) = (v₁ - v₂) * (1 - t * s + c * s * s) by
      linear_combination (1 - t * s + c * v₂ * s) * h1 - (1 - t * s + c * v₁ * s) * h2,
    I.mul_unit_mem_iff_mem (isUnit_one_sub_mul_add_mul_mul ht hc s s)]
def eisensteinNormComposeQuotientEquiv {t c : 𝒪[K]} (ht : t ∈ 𝓂[K]) (hc : c ∈ 𝓂[K])
    (I : Ideal 𝒪[K]) (s : 𝒪[K]) : (𝒪[K] ⧸ I) ≃ (𝒪[K] ⧸ I) :=
  Quotient.congr (eisensteinNormComposeEquiv ht hc s) fun v₁ v₂ ↦ by
    simp only [Submodule.quotientRel_def, eisensteinNormComposeEquiv_apply]
    exact (eisensteinNormCompose_sub_mem_iff ht hc I v₁ v₂ s).symm
@[simp]
theorem eisensteinNormComposeQuotientEquiv_mk {t c : 𝒪[K]} (ht : t ∈ 𝓂[K]) (hc : c ∈ 𝓂[K])
    (I : Ideal 𝒪[K]) (v s : 𝒪[K]) :
    eisensteinNormComposeQuotientEquiv ht hc I s (Ideal.Quotient.mk I v) =
      Ideal.Quotient.mk I (eisensteinNormCompose ht hc v s) := by
  rw [eisensteinNormComposeQuotientEquiv]; rfl
def eisensteinNormUnit (K : Type*) [Field K] [ValuativeRel K] {t c : 𝒪[K]}
    (ht : t ∈ 𝓂[K]) (hc : c ∈ 𝓂[K]) (v : 𝒪[K]) : Kˣ :=
  Units.mk0 (1 - (t : K) * (v : K) + (c : K) * (v : K) ^ 2)
    (one_sub_mul_add_mul_sq_ne_zero ht hc v)
@[simp]
theorem coe_eisensteinNormUnit {t c : 𝒪[K]} (ht : t ∈ 𝓂[K]) (hc : c ∈ 𝓂[K]) (v : 𝒪[K]) :
    (eisensteinNormUnit K ht hc v : K) = 1 - (t : K) * (v : K) + (c : K) * (v : K) ^ 2 := by
  simp only [eisensteinNormUnit, Units.val_mk0]
@[simp]
theorem eisensteinNormUnit_zero {t c : 𝒪[K]} (ht : t ∈ 𝓂[K]) (hc : c ∈ 𝓂[K]) :
    eisensteinNormUnit K ht hc 0 = 1 := by ext; simp
theorem valuation_eisensteinNormUnit {t c : 𝒪[K]} (ht : t ∈ 𝓂[K]) (hc : c ∈ 𝓂[K])
    (v : 𝒪[K]) : valuation K (eisensteinNormUnit K ht hc v : K) = 1 :=
  valuation_one_sub_mul_add_mul_sq ht hc v
def eisensteinNormSquareClass (K : Type*) [Field K] [ValuativeRel K] {t c : 𝒪[K]}
    (ht : t ∈ 𝓂[K]) (hc : c ∈ 𝓂[K]) (v : 𝒪[K]) : Kˣ ⧸ Subgroup.square Kˣ :=
  squareClassHom (eisensteinNormUnit K ht hc v)
theorem eisensteinNormSquareClass_def {t c : 𝒪[K]} (ht : t ∈ 𝓂[K]) (hc : c ∈ 𝓂[K])
    (v : 𝒪[K]) :
    eisensteinNormSquareClass K ht hc v = squareClassHom (eisensteinNormUnit K ht hc v) := by
  rw [eisensteinNormSquareClass]
theorem squareClassHom_eq_eisensteinNormSquareClass_of_eq {t c : 𝒪[K]} (ht : t ∈ 𝓂[K])
    (hc : c ∈ 𝓂[K]) {b : Kˣ} {u : 𝒪[K]ˣ} {v : 𝒪[K]}
    (h : (b : K) = (u : K) ^ 2 * (1 - (t : K) * (v : K) + (c : K) * (v : K) ^ 2)) :
    squareClassHom b = eisensteinNormSquareClass K ht hc v := by
  have hbu : b = (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u) ^ 2 *
      eisensteinNormUnit K ht hc v := Units.ext (by simpa [coe_eisensteinNormUnit] using h)
  rw [hbu, squareClassHom_sq_mul, eisensteinNormSquareClass_def]
@[simp]
theorem eisensteinNormSquareClass_zero {t c : 𝒪[K]} (ht : t ∈ 𝓂[K]) (hc : c ∈ 𝓂[K]) :
    eisensteinNormSquareClass K ht hc 0 = 1 := by simp [eisensteinNormSquareClass_def]
theorem eisensteinNormSquareClass_eq_one_iff {t c : 𝒪[K]} (ht : t ∈ 𝓂[K]) (hc : c ∈ 𝓂[K])
    (v : 𝒪[K]) :
    eisensteinNormSquareClass K ht hc v = 1 ↔
      IsSquare (1 - (t : K) * (v : K) + (c : K) * (v : K) ^ 2) := by
  rw [eisensteinNormSquareClass_def, squareClassHom_eq_one_iff, ← Units.isSquare_coe_iff,
    coe_eisensteinNormUnit]
theorem eisensteinNormSquareClass_mul {t c : 𝒪[K]} (ht : t ∈ 𝓂[K]) (hc : c ∈ 𝓂[K])
    (v s : 𝒪[K]) :
    eisensteinNormSquareClass K ht hc v * eisensteinNormSquareClass K ht hc s =
      eisensteinNormSquareClass K ht hc (eisensteinNormCompose ht hc v s) := by
  set r := eisensteinNormCompose ht hc v s
  set u₀ : 𝒪[K]ˣ := (isUnit_one_sub_mul_add_mul_mul ht hc v s).unit
  have hr : r * (u₀ : 𝒪[K]) = v - s := by
    rw [IsUnit.unit_spec]; exact eisensteinNormCompose_mul ht hc v s
  have hid : (1 - t * v + c * v ^ 2) * (1 - t * s + c * s ^ 2) =
      (u₀ : 𝒪[K]) ^ 2 * (1 - t * r + c * r ^ 2) := by
    calc (1 - t * v + c * v ^ 2) * (1 - t * s + c * s ^ 2)
        = (u₀ : 𝒪[K]) ^ 2 - t * (u₀ : 𝒪[K]) * (v - s) + c * (v - s) ^ 2 := by
          rw [show (u₀ : 𝒪[K]) = 1 - t * s + c * v * s from IsUnit.unit_spec _]; ring
      _ = (u₀ : 𝒪[K]) ^ 2 * (1 - t * r + c * r ^ 2) := by rw [← hr]; ring
  rw [eisensteinNormSquareClass_def, eisensteinNormSquareClass_def, ← map_mul]
  exact squareClassHom_eq_eisensteinNormSquareClass_of_eq ht hc (u := u₀)
    (by simpa [coe_eisensteinNormUnit] using congrArg ((↑) : 𝒪[K] → K) hid)
theorem eisensteinNormSquareClass_eq_iff {t c : 𝒪[K]} (ht : t ∈ 𝓂[K]) (hc : c ∈ 𝓂[K])
    (v s : 𝒪[K]) :
    eisensteinNormSquareClass K ht hc v = eisensteinNormSquareClass K ht hc s ↔
      IsSquare (1 - (t : K) * (eisensteinNormCompose ht hc v s : K) +
        (c : K) * (eisensteinNormCompose ht hc v s : K) ^ 2) := by
  have hsq : ∀ u : 𝒪[K], eisensteinNormSquareClass K ht hc u *
      eisensteinNormSquareClass K ht hc u = 1 := fun u ↦ by
    rw [eisensteinNormSquareClass_mul, eisensteinNormCompose_self, eisensteinNormSquareClass_zero]
  rw [show eisensteinNormSquareClass K ht hc v = eisensteinNormSquareClass K ht hc s ↔
      eisensteinNormSquareClass K ht hc v * eisensteinNormSquareClass K ht hc s = 1 from
    ⟨fun h ↦ h ▸ hsq s, fun h ↦ by
      simpa only [mul_assoc, hsq, mul_one, one_mul] using
        congrArg (· * eisensteinNormSquareClass K ht hc s) h⟩,
    eisensteinNormSquareClass_mul, eisensteinNormSquareClass_eq_one_iff]
def eisensteinNormSquareSubgroup (K : Type*) [Field K] [ValuativeRel K] {t c : 𝒪[K]}
    (ht : t ∈ 𝓂[K]) (hc : c ∈ 𝓂[K]) : Subgroup (Kˣ ⧸ Subgroup.square Kˣ) where
  carrier := Set.range (eisensteinNormSquareClass K ht hc)
  one_mem' := ⟨0, eisensteinNormSquareClass_zero ht hc⟩
  mul_mem' := by
    rintro _ _ ⟨v, rfl⟩ ⟨s, rfl⟩
    exact ⟨_, (eisensteinNormSquareClass_mul ht hc v s).symm⟩
  inv_mem' := by
    rintro _ ⟨v, rfl⟩
    refine ⟨v, (inv_eq_of_mul_eq_one_right ?_).symm⟩
    rw [eisensteinNormSquareClass_mul, eisensteinNormCompose_self, eisensteinNormSquareClass_zero]
@[simp]
theorem coe_eisensteinNormSquareSubgroup {t c : 𝒪[K]} (ht : t ∈ 𝓂[K]) (hc : c ∈ 𝓂[K]) :
    (eisensteinNormSquareSubgroup K ht hc : Set (Kˣ ⧸ Subgroup.square Kˣ)) =
      Set.range (eisensteinNormSquareClass K ht hc) := by
  rw [eisensteinNormSquareSubgroup]; rfl
@[simp]
theorem mem_eisensteinNormSquareSubgroup_iff {t c : 𝒪[K]} (ht : t ∈ 𝓂[K]) (hc : c ∈ 𝓂[K])
    (q : Kˣ ⧸ Subgroup.square Kˣ) :
    q ∈ eisensteinNormSquareSubgroup K ht hc ↔
      ∃ v : 𝒪[K], eisensteinNormSquareClass K ht hc v = q := by
  rw [← SetLike.mem_coe, coe_eisensteinNormSquareSubgroup, Set.mem_range]
theorem mem_eisensteinNormSquareSubgroup_iff_of_forall {t c : 𝒪[K]} (ht : t ∈ 𝓂[K])
    (hc : c ∈ 𝓂[K]) {P : Kˣ → Prop}
    (hP : ∀ b : Kˣ, valuation K (b : K) = 1 →
      (P b ↔ ∃ (u : 𝒪[K]ˣ) (v : 𝒪[K]),
        (b : K) = (u : K) ^ 2 * (1 - (t : K) * (v : K) + (c : K) * (v : K) ^ 2)))
    (q : Kˣ ⧸ Subgroup.square Kˣ) :
    q ∈ eisensteinNormSquareSubgroup K ht hc ↔
      ∃ b : Kˣ, valuation K (b : K) = 1 ∧ P b ∧ squareClassHom b = q := by
  rw [mem_eisensteinNormSquareSubgroup_iff]
  refine ⟨fun ⟨v, hv⟩ ↦ hv ▸ ⟨eisensteinNormUnit K ht hc v, valuation_eisensteinNormUnit ht hc v,
    (hP _ (valuation_eisensteinNormUnit ht hc v)).mpr ⟨1, v, by simp [coe_eisensteinNormUnit]⟩,
    (eisensteinNormSquareClass_def ht hc v).symm⟩, fun ⟨b, hbv, hbP, hbq⟩ ↦ ?_⟩
  obtain ⟨u, v, hbuv⟩ := (hP b hbv).mp hbP
  exact ⟨v, hbq ▸ (squareClassHom_eq_eisensteinNormSquareClass_of_eq ht hc hbuv).symm⟩
end ValuedField
section EisensteinExtension
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [Algebra.IsQuadraticExtension K L]
end EisensteinExtension
end TauCeti
end
end

-- TauCeti.NumberTheory.LocalField.IntegerRing.Quotient
section
section
open ValuativeRel IsLocalRing
namespace TauCeti
variable {K : Type*} [Field K] [ValuativeRel K] [IsDiscreteValuationRing 𝒪[K]]
theorem mem_maximalIdeal_pow_iff_valuation_le {c x : 𝒪[K]} (hc : Irreducible c) (n : ℕ) :
    x ∈ 𝓂[K] ^ n ↔ valuation K (x : K) ≤ valuation K (c : K) ^ n := by
  rw [← SetLike.mem_coe, hc.maximalIdeal_pow_eq_setOfPred_le_v_coe_pow (valuation K) n,
    Set.mem_ofPred_eq]
theorem mul_sub_mem_maximalIdeal_pow_iff {c r₀ : 𝒪[K]} (hc : Irreducible c) {d M N : ℕ}
    (hvr₀ : valuation K (r₀ : K) = valuation K (c : K) ^ d) (hN : N = d + M) (s₁ s₂ : 𝒪[K]) :
    r₀ * s₁ - r₀ * s₂ ∈ 𝓂[K] ^ N ↔ s₁ - s₂ ∈ 𝓂[K] ^ M := by
  rw [mem_maximalIdeal_pow_iff_valuation_le hc N, mem_maximalIdeal_pow_iff_valuation_le hc M,
    show r₀ * s₁ - r₀ * s₂ = r₀ * (s₁ - s₂) by ring, Subring.coe_mul, map_mul, hvr₀, hN, pow_add]
  exact ⟨fun h ↦ le_of_mul_le_mul_left h (pow_pos (Valuation.integer.v_irreducible_pos hc) d),
    fun h ↦ mul_le_mul' le_rfl h⟩
def mulLeftMaximalIdealPowQuotient {c r₀ : 𝒪[K]} (hc : Irreducible c) {d M N : ℕ}
    (hvr₀ : valuation K (r₀ : K) = valuation K (c : K) ^ d) (hN : N = d + M) :
    (𝒪[K] ⧸ 𝓂[K] ^ M) →ₗ[𝒪[K]] (𝒪[K] ⧸ 𝓂[K] ^ N) :=
  (𝓂[K] ^ M).mapQ (𝓂[K] ^ N) (LinearMap.mulLeft 𝒪[K] r₀) fun s hs ↦ by
    simpa only [Submodule.mem_comap, LinearMap.mulLeft_apply, sub_zero, mul_zero] using
      (mul_sub_mem_maximalIdeal_pow_iff hc hvr₀ hN s 0).mpr (by simpa only [sub_zero] using hs)
@[simp]
theorem mulLeftMaximalIdealPowQuotient_mk {c r₀ : 𝒪[K]} (hc : Irreducible c) {d M N : ℕ}
    (hvr₀ : valuation K (r₀ : K) = valuation K (c : K) ^ d) (hN : N = d + M) (s : 𝒪[K]) :
    mulLeftMaximalIdealPowQuotient hc hvr₀ hN (Ideal.Quotient.mk (𝓂[K] ^ M) s) =
      Ideal.Quotient.mk (𝓂[K] ^ N) (r₀ * s) := by
  rw [mulLeftMaximalIdealPowQuotient, ← Ideal.Quotient.mk_eq_mk, Submodule.mapQ_apply,
    Ideal.Quotient.mk_eq_mk, LinearMap.mulLeft_apply]
theorem mulLeftMaximalIdealPowQuotient_injective {c r₀ : 𝒪[K]} (hc : Irreducible c) {d M N : ℕ}
    (hvr₀ : valuation K (r₀ : K) = valuation K (c : K) ^ d) (hN : N = d + M) :
    Function.Injective (mulLeftMaximalIdealPowQuotient hc hvr₀ hN) := fun y₁ y₂ h ↦ by
  obtain ⟨s₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
  obtain ⟨s₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
  rw [mulLeftMaximalIdealPowQuotient_mk, mulLeftMaximalIdealPowQuotient_mk, Ideal.Quotient.eq] at h
  exact Ideal.Quotient.eq.mpr ((mul_sub_mem_maximalIdeal_pow_iff hc hvr₀ hN s₁ s₂).mp h)
private theorem exists_mem_maximalIdeal_sq_sub_sub_mem_pow {b : 𝒪[K]} (hb : b ∈ 𝓂[K]) :
    ∀ m : ℕ, ∃ s ∈ 𝓂[K], s ^ 2 - s - b ∈ 𝓂[K] ^ (m + 1)
  | 0 => ⟨0, zero_mem _, by
      simpa only [zero_add, pow_one, zero_pow two_ne_zero, sub_zero, zero_sub] using neg_mem hb⟩
  | m + 1 => by
    obtain ⟨s, hs, hδ⟩ := exists_mem_maximalIdeal_sq_sub_sub_mem_pow hb m
    obtain ⟨u, hu⟩ := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (2 * s)
      ((IsLocalRing.mem_maximalIdeal _).mp (Ideal.mul_mem_left _ 2 hs))
    let h : 𝒪[K] := (s ^ 2 - s - b) * ↑u⁻¹
    have hh : h ∈ 𝓂[K] ^ (m + 1) := Ideal.mul_mem_right _ _ hδ
    have hhm : h ∈ 𝓂[K] := Ideal.pow_le_self (Nat.succ_ne_zero m) hh
    refine ⟨s + h, add_mem hs hhm, ?_⟩
    have hu' : (1 - 2 * s) * h = s ^ 2 - s - b := by
      dsimp only [h]; rw [← hu, mul_left_comm, Units.mul_inv, mul_one]
    rw [show (s + h) ^ 2 - (s + h) - b = (s ^ 2 - s - b) - (1 - 2 * s) * h + h * h by ring,
      hu', sub_self, zero_add, pow_succ]
    exact Ideal.mul_mem_mul hh hhm
def artinSchreierMaximalIdealQuotientEquiv (K : Type*) [Field K] [ValuativeRel K]
    [IsDiscreteValuationRing 𝒪[K]] (m : ℕ) :
    {y : 𝒪[K] ⧸ 𝓂[K] ^ (m + 1) //
      Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero m)) y = 0} ≃
    {y : 𝒪[K] ⧸ 𝓂[K] ^ (m + 1) //
      Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero m)) y = 0} :=
  Equiv.ofBijective
    (fun x ↦ ⟨x.1 ^ 2 - x.1, by rw [map_sub, map_pow, x.2, zero_pow two_ne_zero, sub_self]⟩)
    (show Function.Bijective _ from ⟨fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ h ↦ by
      obtain ⟨s₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
      obtain ⟨s₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
      have hmem : (s₁ - s₂) * (s₁ + s₂ - 1) ∈ 𝓂[K] ^ (m + 1) := by
        simpa only [show (s₁ - s₂) * (s₁ + s₂ - 1) = (s₁ ^ 2 - s₁) - (s₂ ^ 2 - s₂) by ring] using
          Ideal.Quotient.eq.mp (by simpa [← map_pow, ← map_sub] using congrArg Subtype.val h)
      have hw : IsUnit (s₁ + s₂ - 1) := by
        simpa only [neg_sub] using (IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (s₁ + s₂)
          ((IsLocalRing.mem_maximalIdeal _).mp (add_mem
            (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hy₁))
            (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hy₂))))).neg
      exact Subtype.ext
        (Ideal.Quotient.eq.mpr (((𝓂[K] ^ (m + 1)).mul_unit_mem_iff_mem hw).mp hmem)),
    fun ⟨y, hy⟩ ↦ by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hb : b ∈ 𝓂[K] := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hy)
      obtain ⟨s, hs, hmem⟩ := exists_mem_maximalIdeal_sq_sub_sub_mem_pow hb m
      refine ⟨⟨Ideal.Quotient.mk _ s, ?_⟩, Subtype.ext ?_⟩
      · rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hs
      · simpa only [← map_pow, ← map_sub] using Ideal.Quotient.eq.mpr hmem⟩)
@[simp]
theorem coe_artinSchreierMaximalIdealQuotientEquiv_apply (m : ℕ)
    (x : {y : 𝒪[K] ⧸ 𝓂[K] ^ (m + 1) //
      Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero m)) y = 0}) :
    (artinSchreierMaximalIdealQuotientEquiv K m x : 𝒪[K] ⧸ 𝓂[K] ^ (m + 1)) = x.1 ^ 2 - x.1 := by
  rw [artinSchreierMaximalIdealQuotientEquiv, Equiv.coe_ofBijective]
end TauCeti
end
end

-- TauCeti.NumberTheory.LocalField.QuadraticForm.Norm.Valuation
section
open ValuativeRel IsNonarchimedeanLocalField
namespace TauCeti
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
theorem exists_mem_quadraticNormSubgroup_toAdd_normalizedValuation_eq_defectExponent
    {a : Kˣ} {d : ℤ}
    (hd : defectExponent a = d) :
    ∃ b : Kˣ, b ∈ quadraticNormSubgroup (a : K) ∧
      (normalizedValuation K b).toAdd = d := by
  have ha : ¬IsSquare a := not_isSquare_of_defectExponent_eq hd
  obtain ⟨ξ, x, hx, hxd⟩ := exists_defectExponent_eq ha
  refine ⟨-x, ?_, ?_⟩
  · apply sq_sub_mem_quadraticNormSubgroup (a : K) ξ
    rw [Units.val_neg, hx]
    ring
  · rw [hd] at hxd
    simpa only [normalizedValuation_neg] using (WithTop.coe_inj.mp hxd)
theorem mem_quadraticNormSubgroup_iff_exists_zpow_mul_unit {a : K} {w : Kˣ}
    (hw : w ∈ quadraticNormSubgroup a) (hwv : (normalizedValuation K w).toAdd = 1) (b : Kˣ) :
    b ∈ quadraticNormSubgroup a ↔
      ∃ (n : ℤ) (c : Kˣ), c ∈ quadraticNormSubgroup a ∧ valuation K (c : K) = 1 ∧
        b = w ^ n * c := by
  constructor
  · intro hb
    let n : ℤ := (normalizedValuation K b).toAdd
    let c : Kˣ := b * w ^ (-n)
    have hc : c ∈ quadraticNormSubgroup a :=
      (quadraticNormSubgroup a).mul_mem hb ((quadraticNormSubgroup a).zpow_mem hw (-n))
    have hcv : valuation K (c : K) = 1 := by
      apply (normalizedValuation_eq_one_iff c).mp
      apply Multiplicative.toAdd.injective
      simp [c, n, map_zpow, hwv]
    exact ⟨n, c, hc, hcv, by simp [c, zpow_neg, mul_left_comm]⟩
  · rintro ⟨n, c, hc, -, rfl⟩
    exact (quadraticNormSubgroup a).mul_mem ((quadraticNormSubgroup a).zpow_mem hw n) hc
end TauCeti
end

-- TauCeti.NumberTheory.LocalField.QuadraticForm.Norm.Uniformizer
section
open ValuativeRel IsNonarchimedeanLocalField
namespace TauCeti
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
theorem valuation_sq_sub_mul_sq_eq_one_iff {a : Kˣ} (ha : IsUniformizer K a) (x y : K) :
    valuation K (x ^ 2 - (a : K) * y ^ 2) = 1 ↔
      valuation K x = 1 ∧ valuation K y ≤ 1 := by
  obtain ⟨π, hπ, hπa⟩ := (isUniformizer_iff_exists_irreducible K a).mp ha
  have h := valuation_sq_sub_mul_add_mul_sq_eq_one_iff (zero_mem 𝓂[K])
    (irreducible_of_valuation_eq (c := -π) hπ (by simp)) x y
  rwa [show x ^ 2 - ((0 : 𝒪[K]) : K) * x * y + ((-π : 𝒪[K]) : K) * y ^ 2 =
    x ^ 2 - (a : K) * y ^ 2 by rw [← hπa]; push_cast; ring] at h
theorem mem_quadraticNormSubgroup_iff_of_isUniformizer {a b : Kˣ}
    (ha : IsUniformizer K a) (hb : valuation K (b : K) = 1) :
    b ∈ quadraticNormSubgroup (a : K) ↔
      ∃ (u : 𝒪[K]ˣ) (t : 𝒪[K]), (b : K) = (u : K) ^ 2 * (1 - (a : K) * (t : K) ^ 2) := by
  rw [mem_quadraticNormSubgroup_iff_exists_norm_eq]
  constructor
  · rintro ⟨z, hz⟩
    have hz' : z.re ^ 2 - (a : K) * z.im ^ 2 = b := by
      simpa [QuadraticAlgebra.norm_def, sq, mul_assoc] using hz
    obtain ⟨hx, hy⟩ := (valuation_sq_sub_mul_sq_eq_one_iff ha z.re z.im).mp (hz' ▸ hb)
    let x : 𝒪[K] := ⟨z.re, (Valuation.mem_integer_iff _ _).mpr hx.le⟩
    have hxu : IsUnit x := (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (valuation K))).mpr hx
    have hx0 : z.re ≠ 0 := by intro h; simp [h] at hx
    let t : 𝒪[K] := ⟨z.im / z.re, (Valuation.mem_integer_iff _ _).mpr
      (by simpa [map_div₀, hx] using hy)⟩
    refine ⟨hxu.unit, t, ?_⟩
    simp only [IsUnit.unit_spec, x, t]
    rw [← hz']
    field_simp
  · rintro ⟨u, t, hb⟩
    refine ⟨⟨(u : K), (u : K) * (t : K)⟩, ?_⟩
    simp only [QuadraticAlgebra.norm_def, hb]
    ring
end TauCeti
end

-- TauCeti.NumberTheory.LocalField.QuadraticForm.Norm.SquareClass
section
open ValuativeRel IsLocalRing
namespace TauCeti
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem valuation_one_sub_uniformizer_mul_sq {π : 𝒪[K]} (hπ : Irreducible π)
    (t : 𝒪[K]) : valuation K (1 - (π : K) * (t : K) ^ 2) = 1 := by
  apply (valuation K).map_one_sub_of_lt
  rw [map_mul, map_pow]
  exact (mul_le_mul' le_rfl (pow_le_one₀ zero_le t.2)).trans_lt
    (by simpa using Valuation.integer.v_irreducible_lt_one (v := valuation K) hπ)
omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem one_sub_uniformizer_mul_sq_ne_zero {π : 𝒪[K]} (hπ : Irreducible π) (t : 𝒪[K]) :
    1 - (π : K) * (t : K) ^ 2 ≠ 0 := by
  intro h
  have hv := valuation_one_sub_uniformizer_mul_sq hπ t
  rw [h, map_zero] at hv
  exact zero_ne_one hv
omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem valuation_normFamily_div_sub_one {π : 𝒪[K]} (hπ : Irreducible π)
    (s t : 𝒪[K]) :
    valuation K ((1 - (π : K) * (t : K) ^ 2) / (1 - (π : K) * (s : K) ^ 2) - 1) =
      valuation K (π : K) * valuation K ((t : K) - s) * valuation K ((t : K) + s) := by
  have hid : (1 - (π : K) * (t : K) ^ 2) / (1 - (π : K) * (s : K) ^ 2) - 1 =
      -(π : K) * ((t : K) - s) * ((t : K) + s) /
        (1 - (π : K) * (s : K) ^ 2) := by
    rw [div_sub_one (one_sub_uniformizer_mul_sq_ne_zero hπ s)]
    congr 1
    ring
  rw [hid, map_div₀, map_mul, map_mul, Valuation.map_neg,
    valuation_one_sub_uniformizer_mul_sq hπ s, div_one]
private theorem valuation_sub_le_two_of_isSquare_div (h2 : (2 : K) ≠ 0)
    {π : 𝒪[K]} (hπ : Irreducible π) (s t : 𝒪[K])
    (hv2 : valuation K (2 : K) = valuation K (π : K) ^ natCastValuation K 2 h2)
    (htwo : valuation K (2 * (s : K)) ≤ valuation K (2 : K)) :
    IsSquare ((1 - (π : K) * (t : K) ^ 2) / (1 - (π : K) * (s : K) ^ 2)) →
      valuation K ((t : K) - s) ≤ valuation K (2 : K) := by
  have hπlt := Valuation.integer.v_irreducible_lt_one (v := valuation K) hπ
  have hid : (t : K) + s = ((t : K) - s) + 2 * s := by ring
  intro hsq
  by_contra hle
  have hlt : valuation K (2 : K) < valuation K ((t : K) - s) := lt_of_not_ge hle
  have hdiff0 : (t : K) - s ≠ 0 := by
    intro h
    simp [h] at hlt
  
  obtain ⟨k, u, hu⟩ := _root_.IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := t - s)
    (sub_ne_zero.mpr (fun h => hdiff0 (by rw [h, sub_self]))) hπ
  have hxv : valuation K ((t : K) - s) = valuation K (π : K) ^ k := by
    have hvu := (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (valuation K))).mp u.isUnit
    simp only [Algebra.algebraMap_ofSubsemiring_apply] at hvu
    rw [← AddSubgroupClass.coe_sub, hu, Subring.coe_mul, Subring.coe_pow, map_mul, hvu, one_mul,
      map_pow]
  have hk : k < natCastValuation K 2 h2 := by
    rw [hv2, hxv] at hlt
    exact (pow_lt_pow_iff_right_of_lt_one₀
      (Valuation.pos_iff _ |>.mpr (fun h => hπ.ne_zero (Subtype.ext h))) hπlt).mp hlt
  have hvsum : valuation K ((t : K) + s) = valuation K ((t : K) - s) := by
    rw [hid]
    exact (valuation K).map_add_eq_of_lt_left (htwo.trans_lt hlt)
  obtain ⟨ξ, hξ⟩ := hsq
  apply valuation_sq_sub_one_ne_pow_odd h2 hπ hk ξ
  have hξsq : ξ ^ 2 = (1 - (π : K) * (t : K) ^ 2) /
      (1 - (π : K) * (s : K) ^ 2) := by simpa only [sq] using hξ.symm
  rw [hξsq, valuation_normFamily_div_sub_one hπ, hvsum, hxv]
  rw [pow_succ, mul_comm 2 k, pow_mul, sq]
  ac_rfl
private theorem isSquare_div_of_valuation_sub_le_two (h2 : (2 : K) ≠ 0)
    {π : 𝒪[K]} (hπ : Irreducible π) (s t : 𝒪[K])
    (hv2 : valuation K (2 : K) = valuation K (π : K) ^ natCastValuation K 2 h2)
    (htwo : valuation K (2 * (s : K)) ≤ valuation K (2 : K)) :
    valuation K ((t : K) - s) ≤ valuation K (2 : K) →
      IsSquare ((1 - (π : K) * (t : K) ^ 2) / (1 - (π : K) * (s : K) ^ 2)) := by
  have hid : (t : K) + s = ((t : K) - s) + 2 * s := by ring
  intro hdiff
  have hsum : valuation K ((t : K) + s) ≤ valuation K (2 : K) := by
    rw [hid]
    exact ((valuation K).map_add _ _).trans (max_le hdiff htwo)
  let b : Kˣ := Units.mk0
    ((1 - (π : K) * (t : K) ^ 2) / (1 - (π : K) * (s : K) ^ 2))
    (div_ne_zero (one_sub_uniformizer_mul_sq_ne_zero hπ t)
      (one_sub_uniformizer_mul_sq_ne_zero hπ s))
  have hb : b ∈ unitFiltration K (2 * natCastValuation K 2 h2 + 1) := by
    apply (mem_unitFiltration_succ_valuation _ b π hπ).mpr
    rw [Units.val_mk0, valuation_normFamily_div_sub_one hπ, map_pow]
    calc
      valuation K (π : K) * valuation K ((t : K) - s) * valuation K ((t : K) + s) ≤
          valuation K (π : K) * valuation K (2 : K) * valuation K (2 : K) :=
        mul_le_mul' (mul_le_mul_right hdiff _) hsum
      _ = valuation K (π : K) ^ (2 * natCastValuation K 2 h2 + 1) := by
        rw [hv2, pow_succ, mul_comm 2 (natCastValuation K 2 h2), pow_mul, sq]
        ac_rfl
  obtain ⟨c, hc⟩ := unitFiltration_le_range_powMonoidHom_two h2 hb
  have hbsq : IsSquare b := ⟨c, by simpa only [powMonoidHom_apply, sq] using hc.symm⟩
  exact Units.isSquare_coe_iff.mpr hbsq
theorem isSquare_div_one_sub_uniformizer_mul_sq_iff (h2 : (2 : K) ≠ 0)
    {π : 𝒪[K]} (hπ : Irreducible π) (s t : 𝒪[K]) :
    IsSquare ((1 - (π : K) * (t : K) ^ 2) / (1 - (π : K) * (s : K) ^ 2)) ↔
      valuation K ((t : K) - s) ≤ valuation K (2 : K) := by
  have hv2 : valuation K (2 : K) = valuation K (π : K) ^ natCastValuation K 2 h2 := by
    simpa only [Nat.cast_ofNat] using valuation_natCast_eq_pow hπ 2 h2
  have htwo : valuation K (2 * (s : K)) ≤ valuation K (2 : K) := by
    simpa only [map_mul, mul_one] using
      mul_le_mul_right ((Valuation.mem_integer_iff _ _).mp s.2) (valuation K (2 : K))
  exact ⟨valuation_sub_le_two_of_isSquare_div h2 hπ s t hv2 htwo,
    isSquare_div_of_valuation_sub_le_two h2 hπ s t hv2 htwo⟩
theorem isSquare_div_one_sub_uniformizer_mul_sq_iff_sub_mem (h2 : (2 : K) ≠ 0)
    {π : 𝒪[K]} (hπ : Irreducible π) (s t : 𝒪[K]) :
    IsSquare ((1 - (π : K) * (t : K) ^ 2) / (1 - (π : K) * (s : K) ^ 2)) ↔
      t - s ∈ 𝓂[K] ^ natCastValuation K 2 h2 := by
  rw [isSquare_div_one_sub_uniformizer_mul_sq_iff h2 hπ]
  have hmem := Set.ext_iff.mp
    (hπ.maximalIdeal_pow_eq_setOfPred_le_v_coe_pow (valuation K)
      (natCastValuation K 2 h2)) (t - s)
  simpa only [Set.mem_ofPred_eq, SetLike.mem_coe, ← valuation_natCast_eq_pow hπ 2 h2,
    Nat.cast_ofNat, AddSubgroupClass.coe_sub] using hmem.symm
noncomputable def uniformizerNormSquareClass (K : Type*) [Field K] [ValuativeRel K]
    {π : 𝒪[K]} (hπ : Irreducible π) (t : 𝒪[K]) : MultiplicativeSquareClassGroup K :=
  squareClassHom (Units.mk0 (1 - (π : K) * (t : K) ^ 2)
    (one_sub_uniformizer_mul_sq_ne_zero hπ t))
omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem uniformizerNormSquareClass_def {π : 𝒪[K]} (hπ : Irreducible π) (t : 𝒪[K]) :
    uniformizerNormSquareClass K hπ t = squareClassHom
      (Units.mk0 (1 - (π : K) * (t : K) ^ 2)
        (one_sub_uniformizer_mul_sq_ne_zero hπ t)) := (rfl)
@[simp]
theorem uniformizerNormSquareClass_eq_iff (h2 : (2 : K) ≠ 0)
    {π : 𝒪[K]} (hπ : Irreducible π) (s t : 𝒪[K]) :
    uniformizerNormSquareClass K hπ t = uniformizerNormSquareClass K hπ s ↔
      t - s ∈ 𝓂[K] ^ natCastValuation K 2 h2 := by
  rw [uniformizerNormSquareClass_def, uniformizerNormSquareClass_def,
    squareClassHom_apply, squareClassHom_apply, QuotientGroup.eq_iff_div_mem,
    Subgroup.mem_square, ← Units.isSquare_coe_iff]
  simpa only [Units.val_div_eq_div_val, Units.val_mk0] using
    isSquare_div_one_sub_uniformizer_mul_sq_iff_sub_mem h2 hπ s t
theorem mem_range_uniformizerNormSquareClass_iff {π : 𝒪[K]} (hπ : Irreducible π)
    (c : MultiplicativeSquareClassGroup K) :
    c ∈ Set.range (uniformizerNormSquareClass K hπ) ↔
      ∃ b : Kˣ, valuation K (b : K) = 1 ∧
        b ∈ quadraticNormSubgroup (π : K) ∧ squareClassHom b = c := by
  let a := Units.mk0 (π : K) (fun h => hπ.ne_zero (Subtype.ext h))
  have ha : IsUniformizer K a :=
    (isUniformizer_def a).mpr (normalizedValuation_irreducible hπ)
  constructor
  · rintro ⟨t, rfl⟩
    let b := Units.mk0 (1 - (π : K) * (t : K) ^ 2)
      (one_sub_uniformizer_mul_sq_ne_zero hπ t)
    have hbv : valuation K (b : K) = 1 := valuation_one_sub_uniformizer_mul_sq hπ t
    refine ⟨b, hbv, ?_, (uniformizerNormSquareClass_def hπ t).symm⟩
    exact (mem_quadraticNormSubgroup_iff_of_isUniformizer ha hbv).mpr
      ⟨1, t, by simp only [b, a, Units.val_one, Subring.coe_one, one_pow, one_mul,
        Units.val_mk0]⟩
  · rintro ⟨b, hbv, hbn, rfl⟩
    obtain ⟨u, t, hbt⟩ := (mem_quadraticNormSubgroup_iff_of_isUniformizer ha hbv).mp hbn
    let v := Units.map (algebraMap 𝒪[K] K).toMonoidHom u
    let n := Units.mk0 (1 - (π : K) * (t : K) ^ 2)
      (one_sub_uniformizer_mul_sq_ne_zero hπ t)
    have hb : b = v ^ 2 * n := by
      apply Units.ext
      simpa only [v, n, a, RingHom.toMonoidHom_eq_coe, Units.val_mul, Units.val_pow_eq_pow_val,
        Units.coe_map, Algebra.algebraMap_ofSubsemiring_apply,
        Units.val_mk0] using! hbt
    have hv : squareClassHom (v ^ 2) = 1 :=
      (squareClassHom_eq_one_iff _).mpr ⟨v, pow_two v⟩
    refine ⟨t, ?_⟩
    rw [uniformizerNormSquareClass_def, hb, map_mul, hv, one_mul]
theorem ncard_range_uniformizerNormSquareClass (h2 : (2 : K) ≠ 0)
    {π : 𝒪[K]} (hπ : Irreducible π) :
    (Set.range (uniformizerNormSquareClass K hπ)).ncard =
      Nat.card 𝓀[K] ^ natCastValuation K 2 h2 := by
  classical
  let I := 𝓂[K] ^ natCastValuation K 2 h2
  let q := Ideal.Quotient.mk I
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  let r := Function.surjInv hq
  have hqr (x : 𝒪[K] ⧸ I) : q (r x) = x := Function.surjInv_eq hq x
  let f := uniformizerNormSquareClass K hπ
  have hf (s t : 𝒪[K]) : f t = f s ↔ q t = q s :=
    (uniformizerNormSquareClass_eq_iff h2 hπ s t).trans
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem t s).symm
  have hinj : Function.Injective (f ∘ r) := by
    intro x y h
    have heq := (hf (r y) (r x)).mp h
    simpa only [hqr] using heq
  have hrange : Set.range (f ∘ r) = Set.range f := by
    apply Set.Subset.antisymm (Set.range_comp_subset_range r f)
    rintro _ ⟨t, rfl⟩
    exact ⟨q t, (hf t (r (q t))).mpr (hqr (q t))⟩
  rw [← hrange, Set.ncard_range_of_injective hinj]
  exact IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow _
theorem coe_unitQuadraticNormSquareClasses_irreducible {π : 𝒪[K]} (hπ : Irreducible π) :
    (unitQuadraticNormSquareClasses (π : K) : Set (MultiplicativeSquareClassGroup K)) =
      Set.range (uniformizerNormSquareClass K hπ) := by
  ext c
  rw [SetLike.mem_coe, mem_unitQuadraticNormSquareClasses_iff,
    mem_range_uniformizerNormSquareClass_iff]
  exact ⟨fun ⟨b, hb, hv, hc⟩ ↦ ⟨b, hv, hb, hc⟩, fun ⟨b, hv, hb, hc⟩ ↦ ⟨b, hb, hv, hc⟩⟩
end TauCeti
end

-- TauCeti.NumberTheory.LocalField.UnitFiltration.Pow.Square
section
section
open ValuativeRel IsNonarchimedeanLocalField
namespace TauCeti
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem coe_neg_one_sub_one : ((-1 : Kˣ) : K) - 1 = -(2 : K) := by push_cast; ring
theorem sq_mem_unitFiltration_two_mul (h2 : (2 : K) ≠ 0) {i : ℕ}
    (hi : i ≤ natCastValuation K 2 h2) {z : Kˣ} (hz : z ∈ unitFiltration K i) :
    z ^ 2 ∈ unitFiltration K (2 * i) := by
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [Nat.mul_zero]; rw [mem_unitFiltration_zero] at hz ⊢
    rw [Units.val_pow_eq_pow_val, map_pow, hz, one_pow]
  · obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    have hπ1 : valuation K (π : K) < 1 := Valuation.integer.v_irreducible_lt_one hπ
    rw [mem_unitFiltration_iff_valuation_sub_one_le hi0 hπ] at hz
    rw [mem_unitFiltration_iff_valuation_sub_one_le (by omega) hπ,
      show ((z ^ 2 : Kˣ) : K) - 1 = 2 * ((z : K) - 1) + ((z : K) - 1) ^ 2 by push_cast; ring]
    refine ((valuation K).map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul, show valuation K (2 : K) = _ from valuation_natCast_eq_pow hπ 2 h2]
      exact (mul_le_mul' le_rfl hz).trans <| (pow_add _ _ _).symm.trans_le <|
        pow_le_pow_right_of_le_one' hπ1.le (by omega)
    · rw [map_pow, show 2 * i = i * 2 by ring, pow_mul]
      exact pow_le_pow_left₀ zero_le hz 2
theorem mem_unitFiltration_of_sq_mem_two_mul (h2 : (2 : K) ≠ 0) {i : ℕ}
    (hi : i ≤ natCastValuation K 2 h2) {z : Kˣ} (hz2 : z ^ 2 ∈ unitFiltration K (2 * i)) :
    z ∈ unitFiltration K i := by
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [Nat.mul_zero, mem_unitFiltration_zero, Units.val_pow_eq_pow_val, map_pow,
      pow_eq_one_iff_left (by decide : 2 ≠ 0)] at hz2
    exact (mem_unitFiltration_zero z).mpr hz2
  · obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    rw [mem_unitFiltration_iff_valuation_sub_one_le (by omega) hπ] at hz2
    rw [mem_unitFiltration_iff_valuation_sub_one_le hi0 hπ]
    by_contra! hgt
    have hlt2 : valuation K (2 : K) < valuation K ((z : K) - 1) := by
      rw [show valuation K (2 : K) = _ from valuation_natCast_eq_pow hπ 2 h2]
      exact (pow_le_pow_right_of_le_one' (Valuation.integer.v_irreducible_lt_one hπ).le hi).trans_lt
        hgt
    have hplus : valuation K ((z : K) + 1) = valuation K ((z : K) - 1) := by
      rw [show (z : K) + 1 = ((z : K) - 1) + 2 by ring, (valuation K).map_add_eq_of_lt_left hlt2]
    rw [show ((z ^ 2 : Kˣ) : K) - 1 = ((z : K) - 1) * ((z : K) + 1) by push_cast; ring,
      map_mul, hplus, ← sq, show 2 * i = i * 2 by ring, pow_mul] at hz2
    exact hz2.not_gt (pow_lt_pow_left₀ hgt zero_le (by decide))
theorem mem_or_neg_mem_unitFiltration_succ_of_sq_mem (h2 : (2 : K) ≠ 0) {w : Kˣ}
    (hw : w ^ 2 ∈ unitFiltration K (2 * natCastValuation K 2 h2 + 1)) :
    w ∈ unitFiltration K (natCastValuation K 2 h2 + 1) ∨
      -w ∈ unitFiltration K (natCastValuation K 2 h2 + 1) := by
  set e := natCastValuation K 2 h2
  refine or_iff_not_imp_left.mpr fun hw_in ↦ ?_
  have hw0 : w ∈ unitFiltration K 0 := unitFiltration_antitone (Nat.zero_le _)
    (mem_unitFiltration_of_sq_mem_two_mul h2 le_rfl
      (unitFiltration_antitone (Nat.le_succ (2 * e)) hw))
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hπ1 : valuation K (π : K) < 1 := Valuation.integer.v_irreducible_lt_one hπ
  rw [mem_unitFiltration_iff_valuation_sub_one_le (by omega) hπ] at hw ⊢
  have hwnot : ¬ valuation K ((w : K) - 1) ≤ valuation K (π : K) ^ (e + 1) := fun hle ↦
    hw_in ((mem_unitFiltration_iff_valuation_sub_one_le (by omega) hπ).mpr hle)
  let δ : 𝒪[K] := ⟨(w : K) - 1,
    sub_mem ((Valuation.mem_integer_iff _ _).mpr ((mem_unitFiltration_zero w).mp hw0).le)
      (one_mem _)⟩
  have hδ0 : δ ≠ 0 := fun h0 ↦ hwnot (by simp [show (w : K) - 1 = 0 from congrArg Subtype.val h0])
  obtain ⟨ρ, hδv⟩ := exists_valuation_eq_pow_irreducible (valuation K) hδ0 hπ
  dsimp only [δ] at hδv
  have hρle : ρ ≤ e := not_lt.mp fun hρgt ↦ hwnot (hδv ▸ pow_le_pow_right_of_le_one' hπ1.le hρgt)
  have hw_ge_e : valuation K (π : K) ^ e ≤ valuation K ((w : K) - 1) :=
    hδv ▸ pow_le_pow_right_of_le_one' hπ1.le hρle
  rw [show ((w ^ 2 : Kˣ) : K) - 1 = ((w : K) - 1) * ((w : K) + 1) by push_cast; ring, map_mul]
    at hw
  rw [show ((-w : Kˣ) : K) - 1 = -((w : K) + 1) by push_cast; ring, Valuation.map_neg]
  refine le_of_mul_le_mul_left ?_ (pow_pos (Valuation.integer.v_irreducible_pos hπ) e)
  exact (mul_le_mul' hw_ge_e le_rfl).trans (hw.trans_eq (by rw [← pow_add]; congr 1; omega))
def unitFiltrationSquareCosetHom (h2 : (2 : K) ≠ 0) (k : ℕ) :
    unitFiltration K (natCastValuation K 2 h2 - k) →*
      unitFiltration K (2 * natCastValuation K 2 h2 - 2 * k) ⧸
        (unitFiltration K (2 * natCastValuation K 2 h2 + 1)).subgroupOf
          (unitFiltration K (2 * natCastValuation K 2 h2 - 2 * k)) :=
  (QuotientGroup.mk' _).comp
    { toFun := fun z ↦ ⟨(z : Kˣ) ^ 2,
        Nat.mul_sub 2 _ k ▸ sq_mem_unitFiltration_two_mul h2 (Nat.sub_le _ _) z.2⟩
      map_one' := by ext; simp
      map_mul' := fun x y ↦ by ext; simp [mul_pow] }
@[simp]
theorem unitFiltrationSquareCosetHom_apply (h2 : (2 : K) ≠ 0) (k : ℕ)
    (z : unitFiltration K (natCastValuation K 2 h2 - k)) :
    unitFiltrationSquareCosetHom h2 k z =
      QuotientGroup.mk ⟨(z : Kˣ) ^ 2,
        Nat.mul_sub 2 _ k ▸ sq_mem_unitFiltration_two_mul h2 (Nat.sub_le _ _) z.2⟩ := by
  rw [unitFiltrationSquareCosetHom, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    MonoidHom.coe_mk, OneHom.coe_mk]
theorem range_unitFiltrationSquareCosetHom (h2 : (2 : K) ≠ 0) (k : ℕ) :
    ((unitFiltrationSquareCosetHom h2 k).range :
        Set (unitFiltration K (2 * natCastValuation K 2 h2 - 2 * k) ⧸
          (unitFiltration K (2 * natCastValuation K 2 h2 + 1)).subgroupOf
            (unitFiltration K (2 * natCastValuation K 2 h2 - 2 * k)))) =
      {q | ∃ u : unitFiltration K (2 * natCastValuation K 2 h2 - 2 * k),
        QuotientGroup.mk u = q ∧ IsSquare (u : Kˣ)} := by
  ext q
  refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ ⟨_, (unitFiltrationSquareCosetHom_apply h2 k z).symm, ⟨z.1, sq z.1⟩⟩,
    ?_⟩
  rintro ⟨u, rfl, ⟨z, hz⟩⟩
  have hz2 : z ^ 2 = u.1 := by simpa only [sq] using hz.symm
  refine ⟨⟨z, mem_unitFiltration_of_sq_mem_two_mul h2 (Nat.sub_le _ _)
    (by rw [Nat.mul_sub, hz2]; exact u.2)⟩, ?_⟩
  rw [unitFiltrationSquareCosetHom_apply]
  exact congrArg QuotientGroup.mk (Subtype.ext hz2)
theorem unitFiltration_succ_le_ker_unitFiltrationSquareCosetHom (h2 : (2 : K) ≠ 0) (k : ℕ) :
    (unitFiltration K (natCastValuation K 2 h2 + 1)).subgroupOf
        (unitFiltration K (natCastValuation K 2 h2 - k)) ≤
      (unitFiltrationSquareCosetHom h2 k).ker := by
  set e := natCastValuation K 2 h2
  intro z hz
  have hz2 : (z : Kˣ) ^ 2 ∈ unitFiltration K (e + 1 + e) := by
    rw [← map_powMonoidHom_unitFiltration_of_prime Nat.prime_two h2 (i := e + 1) (by omega)]
    exact ⟨(z : Kˣ), Subgroup.mem_subgroupOf.mp hz, rfl⟩
  rw [MonoidHom.mem_ker, unitFiltrationSquareCosetHom_apply, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf]
  rwa [show 2 * natCastValuation K 2 h2 + 1 = e + 1 + e by omega]
theorem relIndex_unitFiltration_ker_unitFiltrationSquareCosetHom (h2 : (2 : K) ≠ 0) {k : ℕ}
    (hk : k < natCastValuation K 2 h2) :
    ((unitFiltration K (natCastValuation K 2 h2 + 1)).subgroupOf
        (unitFiltration K (natCastValuation K 2 h2 - k))).relIndex
      (unitFiltrationSquareCosetHom h2 k).ker = 2 := by
  set e := natCastValuation K 2 h2
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hπ1 : valuation K (π : K) < 1 := Valuation.integer.v_irreducible_lt_one hπ
  have hv2 : valuation K (2 : K) = valuation K (π : K) ^ e := valuation_natCast_eq_pow hπ 2 h2
  have hneg1_mem : (-1 : Kˣ) ∈ unitFiltration K (e - k) := by
    rw [mem_unitFiltration_iff_valuation_sub_one_le (by omega) hπ, coe_neg_one_sub_one,
      Valuation.map_neg, hv2]
    exact pow_le_pow_right_of_le_one' hπ1.le (Nat.sub_le e k)
  let negOne : (unitFiltrationSquareCosetHom h2 k).ker := ⟨⟨-1, hneg1_mem⟩, by
    simp [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]⟩
  rw [Subgroup.relIndex, Subgroup.index_eq_two_iff_exists_notMem_and]
  refine ⟨negOne, fun hmem ↦ ?_, fun w ↦ ?_⟩
  · have h1 := Subgroup.mem_subgroupOf.mp (Subgroup.mem_subgroupOf.mp hmem)
    rw [mem_unitFiltration_iff_valuation_sub_one_le (by omega) hπ, coe_neg_one_sub_one,
      Valuation.map_neg, hv2] at h1
    exact (pow_lt_pow_right_of_lt_one₀ (Valuation.integer.v_irreducible_pos hπ) hπ1
      (Nat.lt_succ_self e)).not_ge h1
  · have hw2 : (w.1.1 : Kˣ) ^ 2 ∈ unitFiltration K (2 * e + 1) := by
      have hw_ker := MonoidHom.mem_ker.mp w.2
      rwa [unitFiltrationSquareCosetHom_apply, QuotientGroup.eq_one_iff,
        Subgroup.mem_subgroupOf] at hw_ker
    refine (mem_or_neg_mem_unitFiltration_succ_of_sq_mem h2 hw2).symm.imp
      (fun hw_neg ↦ ?_) id
    simpa only [Subgroup.mem_subgroupOf, negOne, Subgroup.coe_mul, mul_neg, mul_one] using hw_neg
theorem two_mul_natCard_squareCosets_unitFiltration (h2 : (2 : K) ≠ 0) {k : ℕ}
    (hk : k < natCastValuation K 2 h2) :
    2 * Nat.card {q : unitFiltration K (2 * natCastValuation K 2 h2 - 2 * k) ⧸
        (unitFiltration K (2 * natCastValuation K 2 h2 + 1)).subgroupOf
          (unitFiltration K (2 * natCastValuation K 2 h2 - 2 * k)) //
        ∃ u : unitFiltration K (2 * natCastValuation K 2 h2 - 2 * k),
          QuotientGroup.mk u = q ∧ IsSquare (u : Kˣ)} =
      Nat.card 𝓀[K] ^ (k + 1) := by
  set e := natCastValuation K 2 h2
  have hmul_idx := Subgroup.relIndex_mul_index
    (unitFiltration_succ_le_ker_unitFiltrationSquareCosetHom h2 k)
  have hindex_H : ((unitFiltration K (e + 1)).subgroupOf (unitFiltration K (e - k))).index =
      Nat.card 𝓀[K] ^ (k + 1) := by
    rw [← Subgroup.relIndex]
    simpa only [show (e - k - 1) + (k + 1) + 1 = e + 1 by omega,
      show (e - k - 1) + 1 = e - k by omega] using
      relIndex_unitFiltration_add_succ_succ (K := K) (e - k - 1) (k + 1)
  have hcard : Nat.card (unitFiltrationSquareCosetHom h2 k).range = _ :=
    Nat.card_congr (Equiv.subtypeEquivRight fun q ↦ by
      simpa only [SetLike.mem_coe, Set.mem_ofPred_eq] using
        Set.ext_iff.mp (range_unitFiltrationSquareCosetHom h2 k) q)
  rw [relIndex_unitFiltration_ker_unitFiltrationSquareCosetHom h2 hk, Subgroup.index_ker,
    hindex_H, hcard] at hmul_idx
  exact hmul_idx
end TauCeti
end
end

-- TauCeti.NumberTheory.LocalField.UnitFiltration.Quotient
section
section
open ValuativeRel IsNonarchimedeanLocalField IsLocalRing
namespace TauCeti
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
def mkScaledUnit {c β : 𝒪[K]} (hc : Irreducible c) {n n₁ : ℕ}
    (hvβ : valuation K (β : K) = valuation K (c : K) ^ n) (hn₁ : n₁ = n + 1)
    {s : 𝒪[K]} (hs : s ∈ 𝓂[K]) : unitFiltration K n₁ :=
  have hle : valuation K ((β : K) * (s : K)) ≤ valuation K (c : K) ^ (n + 1) := by
    rw [map_mul, hvβ, pow_succ]
    exact mul_le_mul' le_rfl
      ((Set.ext_iff.mp (hc.maximalIdeal_eq_setOfPred_le_v_coe (valuation K)) s).mp hs)
  ⟨Units.mk0 (1 + (β : K) * (s : K)) fun h0 ↦ by
      have hlt := hle.trans_lt
        (pow_lt_one₀ zero_le (Valuation.integer.v_irreducible_lt_one hc) (by omega))
      simpa [h0] using (valuation K).map_one_add_of_lt hlt,
    (mem_unitFiltration_iff_valuation_sub_one_le (by omega) hc).mpr
      (by simpa only [Units.val_mk0, add_sub_cancel_left, hn₁] using hle)⟩
@[simp]
theorem coe_mkScaledUnit {c β : 𝒪[K]} (hc : Irreducible c) {n n₁ : ℕ}
    (hvβ : valuation K (β : K) = valuation K (c : K) ^ n) (hn₁ : n₁ = n + 1)
    {s : 𝒪[K]} (hs : s ∈ 𝓂[K]) :
    (((mkScaledUnit hc hvβ hn₁ hs : unitFiltration K n₁) : Kˣ) : K) = 1 + (β : K) * (s : K) := by
  simp only [mkScaledUnit, Units.val_mk0]
private def scaledElemOfUnit {c β : 𝒪[K]} (hc : Irreducible c) {n n₁ : ℕ}
    (hvβ : valuation K (β : K) = valuation K (c : K) ^ n) (hn₁ : n₁ = n + 1)
    (u : unitFiltration K n₁) : 𝒪[K] :=
  ⟨(((u : Kˣ) : K) - 1) / (β : K), by
    have hu := (mem_unitFiltration_iff_valuation_sub_one_le (by omega) hc).mp u.2
    rw [Valuation.mem_integer_iff, map_div₀, hvβ]
    refine ((div_le_iff₀ (pow_pos (Valuation.integer.v_irreducible_pos hc) n)).mpr ?_).trans
      (Valuation.integer.v_irreducible_lt_one hc).le
    rwa [mul_comm, ← pow_succ, ← hn₁]⟩
private theorem coe_scaledElemOfUnit {c β : 𝒪[K]} (hc : Irreducible c) {n n₁ : ℕ}
    (hvβ : valuation K (β : K) = valuation K (c : K) ^ n) (hn₁ : n₁ = n + 1)
    (u : unitFiltration K n₁) :
    (scaledElemOfUnit hc hvβ hn₁ u : K) = (((u : Kˣ) : K) - 1) / (β : K) := by
  simp only [scaledElemOfUnit]
private theorem scaledElemOfUnit_mem_maximalIdeal {c β : 𝒪[K]} (hc : Irreducible c) {n n₁ : ℕ}
    (hvβ : valuation K (β : K) = valuation K (c : K) ^ n) (hn₁ : n₁ = n + 1)
    (u : unitFiltration K n₁) : scaledElemOfUnit hc hvβ hn₁ u ∈ 𝓂[K] := by
  rw [← SetLike.mem_coe, hc.maximalIdeal_eq_setOfPred_le_v_coe (valuation K), Set.mem_ofPred_eq,
    coe_scaledElemOfUnit, map_div₀, hvβ,
    div_le_iff₀ (pow_pos (Valuation.integer.v_irreducible_pos hc) n), mul_comm, ← pow_succ, ← hn₁]
  exact (mem_unitFiltration_iff_valuation_sub_one_le (by omega) hc).mp u.2
private theorem scaledElemOfUnit_mkScaledUnit {c β : 𝒪[K]} (hc : Irreducible c) {n n₁ : ℕ}
    (hvβ : valuation K (β : K) = valuation K (c : K) ^ n) (hn₁ : n₁ = n + 1)
    {s : 𝒪[K]} (hs : s ∈ 𝓂[K]) :
    scaledElemOfUnit hc hvβ hn₁ (mkScaledUnit hc hvβ hn₁ hs) = s := by
  have hβ0 : (β : K) ≠ 0 := (Valuation.pos_iff _).mp
    (hvβ ▸ pow_pos (Valuation.integer.v_irreducible_pos hc) n)
  ext
  rw [coe_scaledElemOfUnit, coe_mkScaledUnit, add_sub_cancel_left, mul_div_cancel_left₀ _ hβ0]
private theorem scaledElemOfUnit_sub_mem_iff {c β : 𝒪[K]} (hc : Irreducible c) {n n₁ n₂ m : ℕ}
    (hvβ : valuation K (β : K) = valuation K (c : K) ^ n) (hn₁ : n₁ = n + 1)
    (hn₂ : n₂ = n + m + 1) (u₁ u₂ : unitFiltration K n₁) :
    scaledElemOfUnit hc hvβ hn₁ u₁ - scaledElemOfUnit hc hvβ hn₁ u₂ ∈ 𝓂[K] ^ (m + 1) ↔
      u₁⁻¹ * u₂ ∈ (unitFiltration K n₂).subgroupOf (unitFiltration K n₁) := by
  have hu₁ : valuation K ((u₁ : Kˣ) : K) = 1 :=
    (mem_unitFiltration_zero _).mp (unitFiltration_antitone (Nat.zero_le _) u₁.2)
  rw [← SetLike.mem_coe,
    Set.ext_iff.mp (hc.maximalIdeal_pow_eq_setOfPred_le_v_coe_pow (valuation K) (m + 1)) _,
    Set.mem_ofPred_eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv,
    mem_unitFiltration_iff_valuation_sub_one_le (by omega) hc]
  have hid : ((scaledElemOfUnit hc hvβ hn₁ u₁ - scaledElemOfUnit hc hvβ hn₁ u₂ : 𝒪[K]) : K) =
      -((u₁ : Kˣ) : K) * ((((u₁ : Kˣ)⁻¹ * (u₂ : Kˣ) : Kˣ) : K) - 1) / (β : K) := by
    have : ((u₁ : Kˣ) : K) ≠ 0 := (u₁ : Kˣ).ne_zero
    push_cast; rw [coe_scaledElemOfUnit, coe_scaledElemOfUnit]; field_simp; ring
  rw [hid, map_div₀, map_mul, Valuation.map_neg, hu₁, one_mul, hvβ,
    div_le_iff₀ (pow_pos (Valuation.integer.v_irreducible_pos hc) n), ← pow_add,
    show m + 1 + n = n₂ by omega]
def maximalIdealQuotientEquivUnitFiltrationQuotient {c β : 𝒪[K]} (hc : Irreducible c)
    {n n₁ n₂ : ℕ} (hvβ : valuation K (β : K) = valuation K (c : K) ^ n) (m : ℕ)
    (hn₁ : n₁ = n + 1) (hn₂ : n₂ = n + m + 1) :
    {y : 𝒪[K] ⧸ 𝓂[K] ^ (m + 1) //
      Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero m)) y = 0} ≃
    unitFiltration K n₁ ⧸ (unitFiltration K n₂).subgroupOf (unitFiltration K n₁) := by
  let invMap : unitFiltration K n₁ ⧸ (unitFiltration K n₂).subgroupOf (unitFiltration K n₁) →
      {y : 𝒪[K] ⧸ 𝓂[K] ^ (m + 1) //
        Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero m)) y = 0} :=
    Quotient.lift
      (fun u ↦ ⟨Ideal.Quotient.mk _ (scaledElemOfUnit hc hvβ hn₁ u), by
        rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact scaledElemOfUnit_mem_maximalIdeal hc hvβ hn₁ u⟩)
      fun u₁ u₂ h ↦ Subtype.ext <| Ideal.Quotient.eq.mpr <|
        (scaledElemOfUnit_sub_mem_iff hc hvβ hn₁ hn₂ u₁ u₂).mpr (QuotientGroup.leftRel_apply.mp h)
  refine (Equiv.ofBijective invMap ⟨fun q₁ q₂ h ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩).symm
  · obtain ⟨u₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨u₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    exact QuotientGroup.eq.mpr ((scaledElemOfUnit_sub_mem_iff hc hvβ hn₁ hn₂ u₁ u₂).mp
      (Ideal.Quotient.eq.mp (congrArg Subtype.val h)))
  · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hs : s ∈ 𝓂[K] := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hy)
    exact ⟨QuotientGroup.mk (mkScaledUnit hc hvβ hn₁ hs),
      Subtype.ext (congrArg (Ideal.Quotient.mk _) (scaledElemOfUnit_mkScaledUnit hc hvβ hn₁ hs))⟩
theorem maximalIdealQuotientEquivUnitFiltrationQuotient_mk {c β : 𝒪[K]} (hc : Irreducible c)
    {n n₁ n₂ : ℕ} (hvβ : valuation K (β : K) = valuation K (c : K) ^ n) (m : ℕ)
    (hn₁ : n₁ = n + 1) (hn₂ : n₂ = n + m + 1) {s : 𝒪[K]} (hs : s ∈ 𝓂[K])
    (hs0 : Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero m))
      (Ideal.Quotient.mk (𝓂[K] ^ (m + 1)) s) = 0) :
    maximalIdealQuotientEquivUnitFiltrationQuotient hc hvβ m hn₁ hn₂
        ⟨Ideal.Quotient.mk (𝓂[K] ^ (m + 1)) s, hs0⟩ =
      QuotientGroup.mk (mkScaledUnit hc hvβ hn₁ hs) := by
  unfold maximalIdealQuotientEquivUnitFiltrationQuotient
  rw [Equiv.symm_apply_eq]
  exact Subtype.ext
    (congrArg (Ideal.Quotient.mk _) (scaledElemOfUnit_mkScaledUnit hc hvβ hn₁ hs).symm)
end TauCeti
end
end

-- TauCeti.NumberTheory.LocalField.QuadraticForm.Norm.Eisenstein.Count
section
section
open ValuativeRel IsLocalRing IsNonarchimedeanLocalField
namespace TauCeti
section ValuedField
variable {K : Type*} [Field K] [ValuativeRel K]
def eisensteinNormSquareClassQuotient {t c : 𝒪[K]} (ht : t ∈ 𝓂[K]) (hc : c ∈ 𝓂[K])
    (I : Ideal 𝒪[K]) (hI : ∀ r ∈ I, eisensteinNormSquareClass K ht hc r = 1) :
    (𝒪[K] ⧸ I) → Kˣ ⧸ Subgroup.square Kˣ :=
  Quotient.lift (eisensteinNormSquareClass K ht hc) fun v s hvs ↦ by
    rw [eisensteinNormSquareClass_eq_iff, ← eisensteinNormSquareClass_eq_one_iff ht hc]
    have hsub := eisensteinNormCompose_sub_mem_iff ht hc I v s s
    rw [eisensteinNormCompose_self, sub_zero] at hsub
    exact hI _ (hsub.mpr ((Submodule.quotientRel_def I).mp hvs))
@[simp]
theorem eisensteinNormSquareClassQuotient_mk {t c : 𝒪[K]} (ht : t ∈ 𝓂[K]) (hc : c ∈ 𝓂[K])
    (I : Ideal 𝒪[K]) (hI : ∀ r ∈ I, eisensteinNormSquareClass K ht hc r = 1) (v : 𝒪[K]) :
    eisensteinNormSquareClassQuotient ht hc I hI (Ideal.Quotient.mk I v) =
      eisensteinNormSquareClass K ht hc v := by rw [eisensteinNormSquareClassQuotient]; rfl
theorem natCard_quotient_eq_mul_natCard_eisenstein_fiber {t c : 𝒪[K]} (ht : t ∈ 𝓂[K])
    (hc : c ∈ 𝓂[K]) (I : Ideal 𝒪[K]) (hI : ∀ r ∈ I, eisensteinNormSquareClass K ht hc r = 1) :
    Nat.card (𝒪[K] ⧸ I) = Nat.card (eisensteinNormSquareSubgroup K ht hc) *
      Nat.card {x : 𝒪[K] ⧸ I // eisensteinNormSquareClassQuotient ht hc I hI x = 1} := by
  let F := eisensteinNormSquareClassQuotient ht hc I hI
  have hrange : Set.range F =
      (eisensteinNormSquareSubgroup K ht hc : Set (Kˣ ⧸ Subgroup.square Kˣ)) := by
    ext q; simp only [Set.mem_range, SetLike.mem_coe, mem_eisensteinNormSquareSubgroup_iff]
    exact ⟨fun ⟨x, hx⟩ ↦ by
        obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact ⟨v, by simpa only [F, eisensteinNormSquareClassQuotient_mk] using hx⟩,
      fun ⟨v, hv⟩ ↦ ⟨Ideal.Quotient.mk I v, by simpa only [F, eisensteinNormSquareClassQuotient_mk]
        using hv⟩⟩
  have hfiber : ∀ y : 𝒪[K] ⧸ I,
      Nonempty ({x : 𝒪[K] ⧸ I // F x = F y} ≃ {x : 𝒪[K] ⧸ I // F x = 1}) := fun y ↦ by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨Equiv.subtypeEquiv (eisensteinNormComposeQuotientEquiv ht hc I s) fun x ↦ ?_⟩
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [F, eisensteinNormComposeQuotientEquiv_mk, eisensteinNormSquareClassQuotient_mk,
      eisensteinNormSquareClass_eq_iff, eisensteinNormSquareClass_eq_one_iff]
  have heq : (𝒪[K] ⧸ I) ≃ Set.range F × {x : 𝒪[K] ⧸ I // F x = 1} :=
    (Equiv.sigmaFiberEquiv (Set.rangeFactorization F)).symm.trans <|
      (Equiv.sigmaCongrRight fun z ↦ (Equiv.subtypeEquivRight fun x ↦ by
          simp [Set.rangeFactorization, Subtype.ext_iff, z.2.choose_spec]).trans
        (hfiber z.2.choose).some).trans (Equiv.sigmaEquivProd _ _)
  rw [Nat.card_congr heq, Nat.card_prod,
    Nat.card_congr (Equiv.subtypeEquivRight fun q ↦ by rw [hrange, SetLike.mem_coe])]
private theorem eisensteinNormSquareSubgroup_le_of_eq {t₁ c₁ t₂ c₂ μ : 𝒪[K]}
    (ht₁ : t₁ ∈ 𝓂[K]) (hc₁ : c₁ ∈ 𝓂[K]) (ht₂ : t₂ ∈ 𝓂[K]) (hc₂ : c₂ ∈ 𝓂[K]) (hμ : μ ∈ 𝓂[K])
    (ht : t₁ = t₂ + 2 * μ) (hc : c₁ = c₂ + t₂ * μ + μ ^ 2) :
    eisensteinNormSquareSubgroup K ht₁ hc₁ ≤ eisensteinNormSquareSubgroup K ht₂ hc₂ := by
  intro q hq
  obtain ⟨v, rfl⟩ := (mem_eisensteinNormSquareSubgroup_iff ht₁ hc₁ q).mp hq
  obtain ⟨u₀, hu₀⟩ := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
    ((IsLocalRing.mem_maximalIdeal _).mp (Ideal.mul_mem_right v _ hμ))
  let w : 𝒪[K] := v * (↑u₀⁻¹ : 𝒪[K])
  have hw : w * (u₀ : 𝒪[K]) = v := by dsimp only [w]; rw [mul_assoc, Units.inv_mul, mul_one]
  have hid : 1 - t₁ * v + c₁ * v ^ 2 = (u₀ : 𝒪[K]) ^ 2 * (1 - t₂ * w + c₂ * w ^ 2) := by
    calc 1 - t₁ * v + c₁ * v ^ 2
        = (1 - μ * v) ^ 2 - t₂ * (1 - μ * v) * v + c₂ * v ^ 2 := by rw [ht, hc]; ring
      _ = (u₀ : 𝒪[K]) ^ 2 * (1 - t₂ * w + c₂ * w ^ 2) := by rw [← hu₀, ← hw]; ring
  exact (mem_eisensteinNormSquareSubgroup_iff ht₂ hc₂ _).mpr ⟨w,
    ((eisensteinNormSquareClass_def ht₁ hc₁ v).trans <|
      squareClassHom_eq_eisensteinNormSquareClass_of_eq ht₂ hc₂ (u := u₀)
        (by simpa [coe_eisensteinNormUnit] using congrArg ((↑) : 𝒪[K] → K) hid)).symm⟩
end ValuedField
section LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
theorem mem_maximalIdeal_or_one_sub_mem_of_isSquare_one_add_mul_sq_sub (h2 : (2 : K) ≠ 0)
    {c β : 𝒪[K]} (hc : Irreducible c) {k : ℕ} (hk : k < natCastValuation K 2 h2)
    (hvβ : valuation K (β : K) = valuation K (c : K) ^ (2 * natCastValuation K 2 h2 - 2 * k - 1))
    {s : 𝒪[K]} (hs : IsSquare (1 + (β : K) * ((s : K) ^ 2 - (s : K)))) :
    s ∈ 𝓂[K] ∨ 1 - s ∈ 𝓂[K] := by
  by_contra! hnot
  obtain ⟨ξ, hξ⟩ := hs
  have hsv : valuation K (s : K) = 1 := le_antisymm ((Valuation.mem_integer_iff _ _).mp s.2)
    (not_lt.mp (mt (valuation K).mem_maximalIdeal_iff.mpr hnot.1))
  have h1sv : valuation K ((s : K) - 1) = 1 := by
    rw [show (s : K) - 1 = -((1 - s : 𝒪[K]) : K) by push_cast; ring, Valuation.map_neg]
    exact le_antisymm ((Valuation.mem_integer_iff _ _).mp (1 - s).2)
      (not_lt.mp (mt (valuation K).mem_maximalIdeal_iff.mpr hnot.2))
  apply valuation_sq_sub_one_ne_pow_odd h2 hc (by omega : natCastValuation K 2 h2 - k - 1 < _) ξ
  rw [show ξ ^ 2 - 1 = (β : K) * (s : K) * ((s : K) - 1) by rw [← sq] at hξ; linear_combination -hξ,
    map_mul, map_mul, hvβ, hsv, h1sv, mul_one, mul_one]
  congr 1; omega
private theorem natCard_subtype_eq_two_mul_of_symm (m : ℕ)
    {P : (𝒪[K] ⧸ 𝓂[K] ^ (m + 1)) → Prop} (hsym : ∀ y, P (1 - y) ↔ P y)
    (hdich : ∀ y, P y →
      Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero m)) y = 0 ∨
        Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero m)) (1 - y) = 0) :
    Nat.card {y : 𝒪[K] ⧸ 𝓂[K] ^ (m + 1) // P y} =
      2 * Nat.card {x : {y : 𝒪[K] ⧸ 𝓂[K] ^ (m + 1) //
        Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero m)) y = 0} // P x.1} := by
  let fac := Ideal.Quotient.factor (Ideal.pow_le_self (I := 𝓂[K]) (Nat.succ_ne_zero m))
  have : Nontrivial (𝒪[K] ⧸ 𝓂[K]) :=
    Ideal.Quotient.nontrivial_iff.mpr (IsLocalRing.maximalIdeal.isMaximal 𝒪[K]).ne_top
  have hnot_both : ∀ y, ¬ (fac y = 0 ∧ fac (1 - y) = 0) := fun y ⟨hy, h1y⟩ ↦ by
    rw [map_sub, map_one, hy, sub_zero] at h1y; exact one_ne_zero h1y
  let splitFn : Bool × {x : {y // fac y = 0} // P x.1} → {y // P y} :=
    fun ⟨b, x⟩ ↦ if b then ⟨x.1.1, x.2⟩ else ⟨1 - x.1.1, (hsym x.1.1).mpr x.2⟩
  refine (Nat.card_congr (Equiv.ofBijective splitFn ⟨?_, fun ⟨y, hyP⟩ ↦ ?_⟩).symm).trans
    (by rw [Nat.card_prod]; simp [fac])
  · rintro ⟨b₁, ⟨⟨y₁, hy₁⟩, _⟩⟩ ⟨b₂, ⟨⟨y₂, hy₂⟩, _⟩⟩ heq
    cases b₁ <;> cases b₂ <;>
      simp only [splitFn, Bool.false_eq_true, ↓reduceIte, Subtype.mk.injEq] at heq
    · cases (by linear_combination -heq : y₁ = y₂); rfl
    · exact (hnot_both y₁ ⟨hy₁, heq ▸ hy₂⟩).elim
    · exact (hnot_both y₂ ⟨hy₂, heq.symm ▸ hy₁⟩).elim
    · subst heq; rfl
  · rcases hdich y hyP with hy0 | h1y0
    · exact ⟨⟨true, ⟨⟨y, hy0⟩, hyP⟩⟩, rfl⟩
    · exact ⟨⟨false, ⟨⟨1 - y, h1y0⟩, (hsym y).mpr hyP⟩⟩, by ext; simp [splitFn]⟩
private theorem isSquare_one_add_mul_sq_sub_congr (h2 : (2 : K) ≠ 0) {c β : 𝒪[K]}
    (hc : Irreducible c) {k : ℕ} (hk : k < natCastValuation K 2 h2)
    (hvβ : valuation K (β : K) = valuation K (c : K) ^ (2 * natCastValuation K 2 h2 - 2 * k - 1))
    {s₁ s₂ : 𝒪[K]} (h : s₁ - s₂ ∈ 𝓂[K] ^ (2 * k + 2)) :
    IsSquare (1 + (β : K) * ((s₁ : K) ^ 2 - (s₁ : K))) ↔
      IsSquare (1 + (β : K) * ((s₂ : K) ^ 2 - (s₂ : K))) := by
  have hc1 : valuation K (c : K) < 1 := Valuation.integer.v_irreducible_lt_one hc
  have hlt : ∀ s : 𝒪[K], valuation K ((β : K) * ((s : K) ^ 2 - (s : K))) < 1 := fun s ↦ by
    rw [map_mul, hvβ]
    exact (mul_le_mul' le_rfl ((Valuation.mem_integer_iff _ _).mp
      (sub_mem (pow_mem s.2 2) s.2))).trans_lt (by simpa using pow_lt_one₀ zero_le hc1 (by omega))
  let u : 𝒪[K] → Kˣ := fun s ↦ Units.mk0 (1 + (β : K) * ((s : K) ^ 2 - (s : K))) fun h0 ↦ by
    simpa [h0] using (valuation K).map_one_add_of_lt (hlt s)
  have hdiff : (u s₁)⁻¹ * u s₂ ∈ unitFiltration K (2 * dyadicLevel K h2 + 1) := by
    rw [dyadicLevel_def, mem_unitFiltration_iff_valuation_sub_one_le (by omega) hc]
    have hd0 : 1 + (β : K) * ((s₁ : K) ^ 2 - (s₁ : K)) ≠ 0 := (u s₁).ne_zero
    have hid : (((u s₁)⁻¹ * u s₂ : Kˣ) : K) - 1 =
        (β : K) * (((s₂ ^ 2 - s₂) - (s₁ ^ 2 - s₁) : 𝒪[K]) : K) /
          (1 + (β : K) * ((s₁ : K) ^ 2 - (s₁ : K))) := by
      simp only [u, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
      rw [eq_div_iff hd0, sub_mul, inv_mul_eq_div, div_mul_cancel₀ _ hd0, one_mul]; push_cast; ring
    have hmem : (s₂ ^ 2 - s₂) - (s₁ ^ 2 - s₁) ∈ 𝓂[K] ^ (2 * k + 2) := by
      rw [show (s₂ ^ 2 - s₂) - (s₁ ^ 2 - s₁) = -(s₁ - s₂) * (s₁ + s₂ - 1) by ring]
      exact Ideal.mul_mem_right _ _ (neg_mem h)
    rw [hid, map_div₀, (valuation K).map_one_add_of_lt (hlt s₁), div_one, map_mul, hvβ]
    refine (mul_le_mul' le_rfl ((mem_maximalIdeal_pow_iff_valuation_le hc _).mp hmem)).trans_eq ?_
    rw [← pow_add]; congr 1; omega
  have hu (s : 𝒪[K]) : ((u s : Kˣ) : K) = 1 + (β : K) * ((s : K) ^ 2 - (s : K)) := Units.val_mk0 _
  have hsq := Subgroup.mem_square.mp (unitFiltration_le_square h2 hdiff)
  rw [← hu s₁, ← hu s₂, Units.isSquare_coe_iff, Units.isSquare_coe_iff]
  exact ⟨fun h1 ↦ by simpa only [mul_inv_cancel_left] using h1.mul hsq,
    fun h2' ↦ by simpa only [mul_inv_rev, inv_inv, mul_inv_cancel_left] using h2'.mul hsq.inv⟩
private theorem exists_mk_isSquare_one_add_mul_sq_sub_iff (h2 : (2 : K) ≠ 0) {c β : 𝒪[K]}
    (hc : Irreducible c) {k : ℕ} (hk : k < natCastValuation K 2 h2)
    (hvβ : valuation K (β : K) = valuation K (c : K) ^ (2 * natCastValuation K 2 h2 - 2 * k - 1))
    (s : 𝒪[K]) :
    (∃ s' : 𝒪[K], Ideal.Quotient.mk (𝓂[K] ^ (2 * k + 2)) s' =
        Ideal.Quotient.mk (𝓂[K] ^ (2 * k + 2)) s ∧
      IsSquare (1 + (β : K) * ((s' : K) ^ 2 - (s' : K)))) ↔
      IsSquare (1 + (β : K) * ((s : K) ^ 2 - (s : K))) :=
  ⟨fun ⟨_, hs', hsq⟩ ↦ (isSquare_one_add_mul_sq_sub_congr h2 hc hk hvβ
    (Ideal.Quotient.eq.mp hs')).mp hsq, fun hsq ↦ ⟨s, rfl, hsq⟩⟩
private def artinSchreierMaximalIdealSquareEquiv (h2 : (2 : K) ≠ 0) {c β : 𝒪[K]}
    (hc : Irreducible c) {k : ℕ} (hk : k < natCastValuation K 2 h2)
    (hvβ : valuation K (β : K) = valuation K (c : K) ^ (2 * natCastValuation K 2 h2 - 2 * k - 1)) :
    {x : {y : 𝒪[K] ⧸ 𝓂[K] ^ (2 * k + 2) //
        Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero (2 * k + 1))) y = 0} //
      ∃ s : 𝒪[K], Ideal.Quotient.mk (𝓂[K] ^ (2 * k + 2)) s = x.1 ∧
        IsSquare (1 + (β : K) * ((s : K) ^ 2 - (s : K)))} ≃
    {q : unitFiltration K (2 * natCastValuation K 2 h2 - 2 * k) ⧸
        (unitFiltration K (2 * natCastValuation K 2 h2 + 1)).subgroupOf
          (unitFiltration K (2 * natCastValuation K 2 h2 - 2 * k)) //
      ∃ u : unitFiltration K (2 * natCastValuation K 2 h2 - 2 * k),
        QuotientGroup.mk u = q ∧ IsSquare (u : Kˣ)} := by
  let e := natCastValuation K 2 h2
  let E := (artinSchreierMaximalIdealQuotientEquiv K (2 * k + 1)).trans
    (maximalIdealQuotientEquivUnitFiltrationQuotient hc hvβ (2 * k + 1)
      (n₁ := 2 * e - 2 * k) (n₂ := 2 * e + 1) (by omega) (by omega))
  refine Equiv.subtypeEquiv E fun ⟨y, hy⟩ ↦ ?_
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hs : s ∈ 𝓂[K] := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hy)
  have hsm : s ^ 2 - s ∈ 𝓂[K] := by
    rw [show s ^ 2 - s = s * (s - 1) by ring]; exact Ideal.mul_mem_right _ _ hs
  have hsm0 : Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero (2 * k + 1)))
      (Ideal.Quotient.mk (𝓂[K] ^ (2 * k + 2)) (s ^ 2 - s)) = 0 := by
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hsm
  let u_s : unitFiltration K (2 * e - 2 * k) := mkScaledUnit hc hvβ (by omega) hsm
  have hE_eq : E ⟨Ideal.Quotient.mk _ s, hy⟩ = QuotientGroup.mk u_s := by
    dsimp only [E, Equiv.trans_apply]
    rw [show artinSchreierMaximalIdealQuotientEquiv K (2 * k + 1) ⟨Ideal.Quotient.mk _ s, hy⟩ =
        ⟨Ideal.Quotient.mk _ (s ^ 2 - s), hsm0⟩ by ext; simp [map_sub, map_pow],
      maximalIdealQuotientEquivUnitFiltrationQuotient_mk hc hvβ (2 * k + 1) (by omega) (by omega)
        hsm hsm0]
  rw [hE_eq, exists_mk_isSquare_one_add_mul_sq_sub_iff h2 hc hk hvβ s]
  refine ⟨fun hsq ↦ ⟨u_s, rfl,
    Units.isSquare_coe_iff.mp (by simpa [u_s, coe_mkScaledUnit] using hsq)⟩, ?_⟩
  rintro ⟨u, hu_eq, hsq_u⟩
  have hdiff : (u : Kˣ)⁻¹ * (u_s : Kˣ) ∈ unitFiltration K (2 * dyadicLevel K h2 + 1) := by
    rw [dyadicLevel_def]; simpa only [e, Subgroup.coe_mul, Subgroup.coe_inv] using
      Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hu_eq)
  have hsq_mk : IsSquare ((u_s : Kˣ) : K) := Units.isSquare_coe_iff.mpr <| by
    simpa only [mul_inv_cancel_left] using
      hsq_u.mul (Subgroup.mem_square.mp (unitFiltration_le_square h2 hdiff))
  simpa [u_s, coe_mkScaledUnit] using hsq_mk
theorem natCard_artinSchreier_square_maximalIdeal_quotient (h2 : (2 : K) ≠ 0) {c β : 𝒪[K]}
    (hc : Irreducible c) {k : ℕ} (hk : k < natCastValuation K 2 h2)
    (hvβ : valuation K (β : K) = valuation K (c : K) ^ (2 * natCastValuation K 2 h2 - 2 * k - 1)) :
    Nat.card {y : 𝒪[K] ⧸ 𝓂[K] ^ (2 * k + 2) //
      ∃ s : 𝒪[K], Ideal.Quotient.mk (𝓂[K] ^ (2 * k + 2)) s = y ∧
        IsSquare (1 + (β : K) * ((s : K) ^ 2 - (s : K)))} = Nat.card 𝓀[K] ^ (k + 1) := by
  let P (y : 𝒪[K] ⧸ 𝓂[K] ^ (2 * k + 2)) : Prop := ∃ s : 𝒪[K],
    Ideal.Quotient.mk (𝓂[K] ^ (2 * k + 2)) s = y ∧ IsSquare (1 + (β : K) * ((s : K) ^ 2 - (s : K)))
  have hP_mk : ∀ s : 𝒪[K], P (Ideal.Quotient.mk (𝓂[K] ^ (2 * k + 2)) s) ↔
      IsSquare (1 + (β : K) * ((s : K) ^ 2 - (s : K))) :=
    exists_mk_isSquare_one_add_mul_sq_sub_iff h2 hc hk hvβ
  have hsplit := natCard_subtype_eq_two_mul_of_symm (2 * k + 1) (P := P)
    (fun y ↦ by
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← map_one (Ideal.Quotient.mk _), ← map_sub, hP_mk, hP_mk, show
        ((1 - s : 𝒪[K]) : K) ^ 2 - ((1 - s : 𝒪[K]) : K) = (s : K) ^ 2 - (s : K) by push_cast; ring])
    (fun y hy ↦ by
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      simpa only [← map_one (Ideal.Quotient.mk _), ← map_sub, Ideal.Quotient.factor_mk,
        Ideal.Quotient.eq_zero_iff_mem] using
        mem_maximalIdeal_or_one_sub_mem_of_isSquare_one_add_mul_sq_sub h2 hc hk hvβ
          ((hP_mk s).mp hy))
  rw [hsplit, Nat.card_congr (artinSchreierMaximalIdealSquareEquiv h2 hc hk hvβ)]
  exact two_mul_natCard_squareCosets_unitFiltration h2 hk
private theorem natCard_eisensteinNormSquareSubgroup_zero (h2 : (2 : K) ≠ 0) {c : 𝒪[K]}
    (hc : Irreducible c) :
    Nat.card (eisensteinNormSquareSubgroup K (zero_mem 𝓂[K]) hc.mem_maximalIdeal) =
      Nat.card 𝓀[K] ^ natCastValuation K 2 h2 := by
  have hc' : Irreducible (-c) := irreducible_of_valuation_eq hc (by simp)
  have hfun : eisensteinNormSquareClass K (zero_mem 𝓂[K]) hc.mem_maximalIdeal =
      uniformizerNormSquareClass K hc' := funext fun r ↦ by
    rw [eisensteinNormSquareClass_def, uniformizerNormSquareClass_def]
    exact congrArg squareClassHom (Units.ext (by simp [coe_eisensteinNormUnit]))
  have hrange : (eisensteinNormSquareSubgroup K (zero_mem 𝓂[K]) hc.mem_maximalIdeal :
      Set (Kˣ ⧸ Subgroup.square Kˣ)) = Set.range (uniformizerNormSquareClass K hc') := by
    rw [coe_eisensteinNormSquareSubgroup, hfun]
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun q ↦ by rw [← SetLike.mem_coe, hrange]),
    Nat.card_coe_set_eq]
  exact ncard_range_uniformizerNormSquareClass h2 hc'
private theorem exists_irreducible_sub_sq_of_lt (h2 : (2 : K) ≠ 0) {t c : 𝒪[K]}
    (hc : Irreducible c) (hlt : valuation K (t : K) < valuation K (2 : K)) :
    ∃ μ c' : 𝒪[K], μ ∈ 𝓂[K] ∧ Irreducible c' ∧ t = 2 * μ ∧ c' = c - μ ^ 2 := by
  have hμlt : valuation K ((t : K) / 2) < 1 := by
    rwa [map_div₀, div_lt_one₀ ((Valuation.pos_iff _).mpr h2)]
  let μ : 𝒪[K] := ⟨(t : K) / 2, hμlt.le⟩
  have hμm : μ ∈ 𝓂[K] := (valuation K).mem_maximalIdeal_iff.mpr hμlt
  have hμ2lt : valuation K ((μ : K) ^ 2) < valuation K (c : K) := by
    rw [map_pow]
    refine (pow_le_pow_left₀ zero_le (valuation_le_of_mem_maximalIdeal hc hμm) 2).trans_lt ?_
    simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ (Valuation.integer.v_irreducible_pos hc)
      (Valuation.integer.v_irreducible_lt_one hc) one_lt_two
  have hc'v : valuation K ((c - μ ^ 2 : 𝒪[K]) : K) = valuation K (c : K) := by
    push_cast; exact (valuation K).map_sub_eq_of_lt_left hμ2lt
  exact ⟨μ, c - μ ^ 2, hμm, irreducible_of_valuation_eq hc hc'v,
    Subtype.ext (by push_cast; exact (mul_div_cancel₀ (t : K) h2).symm), rfl⟩
private theorem eisensteinNormSquareSubgroup_eq_zero_of_lt (h2 : (2 : K) ≠ 0) {t c : 𝒪[K]}
    (ht : t ∈ 𝓂[K]) (hc : Irreducible c) (hlt : valuation K (t : K) < valuation K (2 : K)) :
    ∃ (c' : 𝒪[K]) (hc' : Irreducible c'),
      eisensteinNormSquareSubgroup K ht hc.mem_maximalIdeal =
        eisensteinNormSquareSubgroup K (zero_mem 𝓂[K]) hc'.mem_maximalIdeal := by
  obtain ⟨μ, c', hμm, hc', htμ, hc'eq⟩ := exists_irreducible_sub_sq_of_lt h2 hc hlt
  exact ⟨c', hc', le_antisymm
    (eisensteinNormSquareSubgroup_le_of_eq ht hc.mem_maximalIdeal (zero_mem 𝓂[K])
      hc'.mem_maximalIdeal hμm (by rw [htμ]; ring) (by rw [hc'eq]; ring))
    (eisensteinNormSquareSubgroup_le_of_eq (zero_mem 𝓂[K]) hc'.mem_maximalIdeal ht
      hc.mem_maximalIdeal (neg_mem hμm) (by rw [htμ]; ring) (by rw [hc'eq, htμ]; ring))⟩
private theorem natCard_eisensteinNormSquareSubgroup_of_lt (h2 : (2 : K) ≠ 0) {t c : 𝒪[K]}
    (ht : t ∈ 𝓂[K]) (hc : Irreducible c) (hlt : valuation K (t : K) < valuation K (2 : K)) :
    Nat.card (eisensteinNormSquareSubgroup K ht hc.mem_maximalIdeal) =
      Nat.card 𝓀[K] ^ natCastValuation K 2 h2 := by
  obtain ⟨c', hc', heq⟩ := eisensteinNormSquareSubgroup_eq_zero_of_lt h2 ht hc hlt
  rw [heq]; exact natCard_eisensteinNormSquareSubgroup_zero h2 hc'
private theorem dvd_of_eisensteinNormSquareClass_eq_one (h2 : (2 : K) ≠ 0)
    {t c r₀ : 𝒪[K]} (ht : t ∈ 𝓂[K]) (hc : Irreducible c) (hcr₀ : c * r₀ = t)
    {k : ℕ} (hk : k < natCastValuation K 2 h2)
    (hvr₀ : valuation K (r₀ : K) = valuation K (c : K) ^ (natCastValuation K 2 h2 - k - 1))
    {r : 𝒪[K]} (hr : eisensteinNormSquareClass K ht hc.mem_maximalIdeal r = 1) :
    ∃ s : 𝒪[K], r = r₀ * s := by
  set e := natCastValuation K 2 h2
  obtain ⟨ξ, hξ⟩ := (eisensteinNormSquareClass_eq_one_iff ht hc.mem_maximalIdeal r).mp hr
  have hξ' : 1 - (c : K) * (r₀ : K) * (r : K) + (c : K) * (r : K) ^ 2 = ξ ^ 2 := by
    simpa only [← hcr₀, Subring.coe_mul, sq] using hξ
  refine (Valuation.integer.integers (valuation K)).dvd_iff_le.mpr
    (not_lt.mp fun (hlt : valuation K (r₀ : K) < valuation K (r : K)) ↦ ?_)
  have hr0 : r ≠ 0 := fun h0 ↦ by simp [h0] at hlt
  obtain ⟨ρ, hrv⟩ := exists_valuation_eq_pow_irreducible (valuation K) hr0 hc
  have hρlt : ρ < e - k - 1 := not_le.mp fun hge ↦ (hrv ▸ hvr₀ ▸ hlt).not_ge
    (pow_le_pow_right_of_le_one' (Valuation.integer.v_irreducible_lt_one hc).le hge)
  apply valuation_sq_sub_one_ne_pow_odd h2 hc (by omega : ρ < e) ξ
  rw [show ξ ^ 2 - 1 = (c : K) * (r : K) * ((r : K) - (r₀ : K)) by linear_combination -hξ',
    map_mul, map_mul, (valuation K).map_sub_eq_of_lt_left hlt, hrv, ← pow_succ', ← pow_add]
  congr 1; omega
private theorem exists_factor_of_valuation_two_le (h2 : (2 : K) ≠ 0) {t c : 𝒪[K]}
    (ht : t ∈ 𝓂[K]) (hc : Irreducible c) (hle : valuation K (2 : K) ≤ valuation K (t : K)) :
    ∃ (k : ℕ) (r₀ : 𝒪[K]), k < natCastValuation K 2 h2 ∧ c * r₀ = t ∧
      valuation K (r₀ : K) = valuation K (c : K) ^ (natCastValuation K 2 h2 - k - 1) := by
  set e := natCastValuation K 2 h2
  have hc1 : valuation K (c : K) < 1 := Valuation.integer.v_irreducible_lt_one hc
  have hc0 : valuation K (c : K) ≠ 0 := (Valuation.integer.v_irreducible_pos hc).ne'
  have ht0 : t ≠ 0 := fun h0 ↦ h2 (by simpa [h0] using hle)
  obtain ⟨r₀, hcr₀⟩ : c ∣ t := Ideal.mem_span_singleton.mp (hc.maximalIdeal_eq ▸ ht)
  obtain ⟨m, hvt⟩ := exists_valuation_eq_pow_irreducible (valuation K) ht0 hc
  have hm1 : 1 ≤ m := not_lt.mp fun hm0 ↦ ((valuation K).mem_maximalIdeal_iff.mp ht).ne
    (by simp [hvt, Nat.lt_one_iff.mp hm0])
  have hme : m ≤ e := not_lt.mp fun hgt ↦ (valuation_natCast_eq_pow hc 2 h2 ▸ hvt ▸ hle).not_gt
    (pow_lt_pow_right_of_lt_one₀ (Valuation.integer.v_irreducible_pos hc) hc1 hgt)
  refine ⟨e - m, r₀, by omega, hcr₀.symm, mul_left_cancel₀ hc0 ?_⟩
  rw [← map_mul, ← Subring.coe_mul, ← hcr₀, hvt, ← pow_succ',
    show e - (e - m) - 1 + 1 = m by omega]
private theorem eisensteinNormSquareClass_eq_one_of_mem_pow (h2 : (2 : K) ≠ 0) {t c r₀ : 𝒪[K]}
    (ht : t ∈ 𝓂[K]) (hc : Irreducible c) (hcr₀ : c * r₀ = t) {k : ℕ}
    (hk : k < natCastValuation K 2 h2)
    (hvr₀ : valuation K (r₀ : K) = valuation K (c : K) ^ (natCastValuation K 2 h2 - k - 1)) :
    ∀ r ∈ 𝓂[K] ^ (natCastValuation K 2 h2 + k + 1),
      eisensteinNormSquareClass K ht hc.mem_maximalIdeal r = 1 := by
  set e := natCastValuation K 2 h2
  set N := e + k + 1
  have hvt : valuation K (t : K) = valuation K (c : K) ^ (e - k) := by
    rw [← hcr₀, Subring.coe_mul, map_mul, hvr₀, ← pow_succ', show e - k - 1 + 1 = e - k by omega]
  intro r hr
  have hrv := (mem_maximalIdeal_pow_iff_valuation_le hc N).mp hr
  refine (eisensteinNormSquareClass_def ht hc.mem_maximalIdeal r).trans <|
    (squareClassHom_eq_one_iff _).mpr (Subgroup.mem_square.mp (unitFiltration_le_square h2 ?_))
  rw [dyadicLevel_def, mem_unitFiltration_succ_valuation (2 * e) _ c hc, map_pow,
    show (eisensteinNormUnit K ht hc.mem_maximalIdeal r : K) - 1 =
      -(t : K) * (r : K) + (c : K) * (r : K) ^ 2 by rw [coe_eisensteinNormUnit]; ring]
  refine ((valuation K).map_add _ _).trans (max_le ?_ ?_)
  · rw [map_mul, Valuation.map_neg, hvt]
    exact (mul_le_mul' le_rfl hrv).trans_eq (by rw [← pow_add]; congr 1; omega)
  · rw [map_mul, map_pow]
    refine (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hrv 2)).trans ?_
    rw [← pow_mul, ← pow_succ']
    exact pow_le_pow_right_of_le_one' (Valuation.integer.v_irreducible_lt_one hc).le (by omega)
private theorem natCard_eisenstein_fiber_of_factor (h2 : (2 : K) ≠ 0) {t c r₀ : 𝒪[K]}
    (ht : t ∈ 𝓂[K]) (hc : Irreducible c) (hcr₀ : c * r₀ = t) {k : ℕ}
    (hk : k < natCastValuation K 2 h2)
    (hvr₀ : valuation K (r₀ : K) = valuation K (c : K) ^ (natCastValuation K 2 h2 - k - 1))
    (hIN : ∀ r ∈ 𝓂[K] ^ (natCastValuation K 2 h2 + k + 1),
      eisensteinNormSquareClass K ht hc.mem_maximalIdeal r = 1) :
    Nat.card {x : 𝒪[K] ⧸ 𝓂[K] ^ (natCastValuation K 2 h2 + k + 1) //
      eisensteinNormSquareClassQuotient ht hc.mem_maximalIdeal _ hIN x = 1} =
      Nat.card 𝓀[K] ^ (k + 1) := by
  set e := natCastValuation K 2 h2
  set N := e + k + 1
  let M := 2 * k + 2
  let β : 𝒪[K] := c * r₀ ^ 2
  let F := eisensteinNormSquareClassQuotient ht hc.mem_maximalIdeal (𝓂[K] ^ N) hIN
  have hNM : N = (e - k - 1) + M := by omega
  let ι := mulLeftMaximalIdealPowQuotient hc hvr₀ hNM
  have hvβ : valuation K (β : K) = valuation K (c : K) ^ (2 * e - 2 * k - 1) := by
    simp only [β, Subring.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow, hvr₀,
      ← pow_mul, ← pow_succ']; congr 1; omega
  
  have hF_mk : ∀ s : 𝒪[K], F (ι (Ideal.Quotient.mk (𝓂[K] ^ M) s)) = 1 ↔
      IsSquare (1 + (β : K) * ((s : K) ^ 2 - (s : K))) := fun s ↦ by
    dsimp only [F, ι]
    rw [mulLeftMaximalIdealPowQuotient_mk, eisensteinNormSquareClassQuotient_mk,
      eisensteinNormSquareClass_eq_one_iff,
      show 1 - (t : K) * ((r₀ * s : 𝒪[K]) : K) + (c : K) * ((r₀ * s : 𝒪[K]) : K) ^ 2 =
        1 + (β : K) * ((s : K) ^ 2 - (s : K)) by
        simp only [← hcr₀, β, Subring.coe_mul, SubmonoidClass.coe_pow]; ring]
  
  
  let ιFiber : {y : 𝒪[K] ⧸ 𝓂[K] ^ M // ∃ s : 𝒪[K], Ideal.Quotient.mk (𝓂[K] ^ M) s = y ∧
      IsSquare (1 + (β : K) * ((s : K) ^ 2 - (s : K)))} → {x : 𝒪[K] ⧸ 𝓂[K] ^ N // F x = 1} :=
    fun ⟨y, hy⟩ ↦ ⟨ι y, by obtain ⟨s, rfl, hsq⟩ := hy; exact (hF_mk s).mpr hsq⟩
  refine (Nat.card_congr (Equiv.ofBijective ιFiber ⟨fun _ _ h ↦
      Subtype.ext (mulLeftMaximalIdealPowQuotient_injective hc hvr₀ hNM (congrArg Subtype.val h)),
    fun ⟨x, hx⟩ ↦ ?_⟩).symm).trans
    (natCard_artinSchreier_square_maximalIdeal_quotient h2 hc hk hvβ)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hxr : eisensteinNormSquareClass K ht hc.mem_maximalIdeal r = 1 := by
    simpa only [F, eisensteinNormSquareClassQuotient_mk] using hx
  obtain ⟨s, rfl⟩ := dvd_of_eisensteinNormSquareClass_eq_one h2 ht hc hcr₀ hk hvr₀ hxr
  have hxs : F (ι (Ideal.Quotient.mk (𝓂[K] ^ M) s)) = 1 := by
    dsimp only [ι]; rwa [mulLeftMaximalIdealPowQuotient_mk]
  exact ⟨⟨Ideal.Quotient.mk _ s, s, rfl, (hF_mk s).mp hxs⟩,
    Subtype.ext (mulLeftMaximalIdealPowQuotient_mk hc hvr₀ hNM s)⟩
private theorem natCard_eisensteinNormSquareSubgroup_of_le (h2 : (2 : K) ≠ 0) {t c : 𝒪[K]}
    (ht : t ∈ 𝓂[K]) (hc : Irreducible c) (hle : valuation K (2 : K) ≤ valuation K (t : K)) :
    Nat.card (eisensteinNormSquareSubgroup K ht hc.mem_maximalIdeal) =
      Nat.card 𝓀[K] ^ natCastValuation K 2 h2 := by
  obtain ⟨k, r₀, hk, hcr₀, hvr₀⟩ := exists_factor_of_valuation_two_le h2 ht hc hle
  have hIN := eisensteinNormSquareClass_eq_one_of_mem_pow h2 ht hc hcr₀ hk hvr₀
  have hprod := natCard_quotient_eq_mul_natCard_eisenstein_fiber ht hc.mem_maximalIdeal
    (𝓂[K] ^ (natCastValuation K 2 h2 + k + 1)) hIN
  rw [TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow,
    natCard_eisenstein_fiber_of_factor h2 ht hc hcr₀ hk hvr₀ hIN, Nat.add_assoc, pow_add] at hprod
  exact (Nat.eq_of_mul_eq_mul_right (pow_pos Finite.card_pos (k + 1)) hprod).symm
theorem natCard_eisensteinNormSquareSubgroup (h2 : (2 : K) ≠ 0) {t c : 𝒪[K]}
    (ht : t ∈ 𝓂[K]) (hc : Irreducible c) :
    Nat.card (eisensteinNormSquareSubgroup K ht hc.mem_maximalIdeal) =
      Nat.card 𝓀[K] ^ natCastValuation K 2 h2 := by
  rcases lt_or_ge (valuation K (t : K)) (valuation K (2 : K)) with hlt | hge
  · exact natCard_eisensteinNormSquareSubgroup_of_lt h2 ht hc hlt
  · exact natCard_eisensteinNormSquareSubgroup_of_le h2 ht hc hge
end LocalField
end TauCeti
end
end

-- TauCeti.NumberTheory.LocalField.QuadraticForm.Norm.Eisenstein.OddDefect
section
section
open ValuativeRel IsLocalRing IsNonarchimedeanLocalField
namespace TauCeti
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
private theorem mem_quadraticNormSubgroup_unit_iff_of_eisenstein_eq {π t c : 𝒪[K]}
    (hπ : Irreducible π) {a ξ : K} (ht : t ∈ 𝓂[K]) (hc : Irreducible c) {k : ℕ}
    (ht_eq : (t : K) = 2 * ξ / (π : K) ^ k) (hc_eq : (c : K) = (ξ ^ 2 - a) / (π : K) ^ (2 * k))
    {b : Kˣ} (hb : valuation K (b : K) = 1) :
    b ∈ quadraticNormSubgroup a ↔
      ∃ (u : 𝒪[K]ˣ) (v : 𝒪[K]),
        (b : K) = (u : K) ^ 2 * (1 - (t : K) * (v : K) + (c : K) * (v : K) ^ 2) := by
  have hπ0 : (π : K) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
  have ht_mul : (t : K) * (π : K) ^ k = 2 * ξ := ht_eq ▸ div_mul_cancel₀ _ (pow_ne_zero k hπ0)
  have hc_mul : (c : K) * (π : K) ^ (2 * k) = ξ ^ 2 - a :=
    hc_eq ▸ div_mul_cancel₀ _ (pow_ne_zero (2 * k) hπ0)
  have hpow2k : ((π : K) ^ k) ^ 2 = (π : K) ^ (2 * k) := by rw [← pow_mul, mul_comm]
  have hnorm : ∀ p q : K, (⟨p, q⟩ : QuadraticAlgebra K a 0).norm = p ^ 2 - a * q ^ 2 := fun p q ↦ by
    simp only [QuadraticAlgebra.norm_def, zero_mul, add_zero]; ring
  rw [mem_quadraticNormSubgroup_iff_exists_norm_eq]
  constructor
  · rintro ⟨z, hz⟩
    let X : K := z.re + ξ * z.im
    let Y : K := (π : K) ^ k * z.im
    have hXY : X ^ 2 - (t : K) * X * Y + (c : K) * Y ^ 2 = (b : K) := by
      dsimp only [X, Y]
      rw [← hz, hnorm, mul_pow, hpow2k]
      linear_combination -z.im * (z.re + ξ * z.im) * ht_mul + z.im ^ 2 * hc_mul
    obtain ⟨hXv, hYv⟩ := (valuation_sq_sub_mul_add_mul_sq_eq_one_iff ht hc X Y).mp (hXY ▸ hb)
    have hX0 : X ≠ 0 := fun h0 ↦ by simp [h0] at hXv
    have hxu : IsUnit (⟨X, hXv.le⟩ : 𝒪[K]) :=
      (Valuation.integer.integers (valuation K)).isUnit_of_one' hXv
    refine ⟨hxu.unit, ⟨Y / X, (Valuation.mem_integer_iff _ _).mpr
      (by simpa only [map_div₀, hXv, div_one] using hYv)⟩, ?_⟩
    rw [show ((hxu.unit : 𝒪[K]) : K) = X from congrArg ((↑) : 𝒪[K] → K) hxu.unit_spec, ← hXY]
    field_simp
  · rintro ⟨u, v, hbuv⟩
    let β : K := (u : K) * (v : K) / (π : K) ^ k
    refine ⟨⟨(u : K) - ξ * β, β⟩, ?_⟩
    rw [hnorm, hbuv]; dsimp only [β]
    calc ((u : K) - ξ * ((u : K) * (v : K) / (π : K) ^ k)) ^ 2 -
          a * ((u : K) * (v : K) / (π : K) ^ k) ^ 2
        = (u : K) ^ 2 - (2 * ξ) * (u : K) ^ 2 * (v : K) / (π : K) ^ k +
            (ξ ^ 2 - a) * (u : K) ^ 2 * (v : K) ^ 2 / ((π : K) ^ k) ^ 2 := by field_simp; ring
      _ = (u : K) ^ 2 * (1 - (t : K) * (v : K) + (c : K) * (v : K) ^ 2) := by
          rw [← ht_mul, ← hc_mul, hpow2k]; field_simp
private theorem mem_quadraticNormSubgroup_iff_of_eisenstein_eq {π t c : 𝒪[K]}
    (hπ : Irreducible π) {a ξ : K} (ht : t ∈ 𝓂[K]) (hc : Irreducible c) {k : ℕ}
    (ht_eq : (t : K) = 2 * ξ / (π : K) ^ k) (hc_eq : (c : K) = (ξ ^ 2 - a) / (π : K) ^ (2 * k))
    (b : Kˣ) :
    b ∈ quadraticNormSubgroup a ↔
      ∃ (n : ℤ) (u : 𝒪[K]ˣ) (v : 𝒪[K]),
        (b : K) = (c : K) ^ n * (u : K) ^ 2 * (1 - (t : K) * (v : K) + (c : K) * (v : K) ^ 2) := by
  have hπ0 : (π : K) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
  have hc0 : (c : K) ≠ 0 := fun h0 ↦ hc.ne_zero (Subtype.ext h0)
  let cUnit : Kˣ := Units.mk0 (c : K) hc0
  have hc_mem : cUnit ∈ quadraticNormSubgroup a := by
    rw [mem_quadraticNormSubgroup_iff_exists_norm_eq]
    refine ⟨⟨ξ / (π : K) ^ k, 1 / (π : K) ^ k⟩, ?_⟩
    simp only [QuadraticAlgebra.norm_def, zero_mul, add_zero, cUnit, Units.val_mk0, hc_eq,
      show (π : K) ^ (2 * k) = ((π : K) ^ k) ^ 2 by rw [← pow_mul, mul_comm]]
    field_simp
  have hc_val : (normalizedValuation K cUnit).toAdd = 1 := by
    dsimp only [cUnit]; rw [normalizedValuation_irreducible hc, toAdd_ofAdd]
  rw [mem_quadraticNormSubgroup_iff_exists_zpow_mul_unit hc_mem hc_val]
  constructor
  · rintro ⟨n, b₀, hb₀, hb₀v, rfl⟩
    obtain ⟨u, v, hbuv⟩ :=
      (mem_quadraticNormSubgroup_unit_iff_of_eisenstein_eq hπ ht hc ht_eq hc_eq hb₀v).mp hb₀
    exact ⟨n, u, v, by rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0, hbuv]; ring⟩
  · rintro ⟨n, u, v, hbuv⟩
    let b₀ : Kˣ := b * cUnit ^ (-n)
    have hb₀_eq : (b₀ : K) = (u : K) ^ 2 * (1 - (t : K) * (v : K) + (c : K) * (v : K) ^ 2) := by
      dsimp only [b₀]
      rw [zpow_neg, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
        Units.val_mk0, hbuv, mul_assoc ((c : K) ^ n), mul_comm ((c : K) ^ n),
        mul_inv_cancel_right₀ (zpow_ne_zero n hc0)]
    have hu1 : valuation K ((u : 𝒪[K]) : K) = 1 :=
      (Valuation.integer.integers (valuation K)).valuation_unit u
    have hb₀v : valuation K (b₀ : K) = 1 := by
      rw [hb₀_eq, map_mul, map_pow, hu1, one_pow, one_mul]
      exact valuation_one_sub_mul_add_mul_sq ht hc.mem_maximalIdeal v
    exact ⟨n, b₀, (mem_quadraticNormSubgroup_unit_iff_of_eisenstein_eq hπ ht hc ht_eq hc_eq
      hb₀v).mpr ⟨u, v, hb₀_eq⟩, hb₀v, by simp [b₀, zpow_neg, mul_left_comm]⟩
theorem exists_eisenstein_mem_quadraticNormSubgroup_iff_of_defectExponent_eq_odd
    {a : Kˣ} (ha : valuation K (a : K) = 1) {d : ℤ}
    (hd : defectExponent a = d) (hodd : Odd d) :
    ∃ (t c : 𝒪[K]) (ht : t ∈ 𝓂[K]) (hc : Irreducible c),
      (∀ b : Kˣ, valuation K (b : K) = 1 →
        (b ∈ quadraticNormSubgroup (a : K) ↔
          ∃ (u : 𝒪[K]ˣ) (v : 𝒪[K]),
            (b : K) = (u : K) ^ 2 * (1 - (t : K) * (v : K) + (c : K) * (v : K) ^ 2))) ∧
      (∀ b : Kˣ,
        b ∈ quadraticNormSubgroup (a : K) ↔
          ∃ (n : ℤ) (u : 𝒪[K]ˣ) (v : 𝒪[K]),
            (b : K) =
              (c : K) ^ n * (u : K) ^ 2 * (1 - (t : K) * (v : K) + (c : K) * (v : K) ^ 2)) ∧
      unitQuadraticNormSquareClasses (a : K) =
        eisensteinNormSquareSubgroup K ht hc.mem_maximalIdeal := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[K])
  have hd0 : 0 ≤ d := by
    have h := toAdd_normalizedValuation_le_defectExponent a
    rwa [hd, (normalizedValuation_eq_one_iff a).mpr ha, toAdd_one, WithTop.coe_le_coe] at h
  obtain ⟨m, hm⟩ := hodd
  have hd_eq : defectExponent a = ((2 * m.toNat + 1 : ℕ) : ℤ) := by
    have := Int.toNat_of_nonneg (a := m) (by omega)
    rw [hd]; congr 1; push_cast; omega
  obtain ⟨ξ, t, c, -, ht, hc, ht_eq, hc_eq⟩ :=
    exists_eisenstein_coefficients_of_defectExponent_eq_odd hπ ha hd_eq
  have hunit_iff := fun (b : Kˣ) (hb : valuation K (b : K) = 1) ↦
    mem_quadraticNormSubgroup_unit_iff_of_eisenstein_eq hπ ht hc ht_eq hc_eq hb
  refine ⟨t, c, ht, hc, hunit_iff,
    mem_quadraticNormSubgroup_iff_of_eisenstein_eq hπ ht hc ht_eq hc_eq, Subgroup.ext fun q ↦ ?_⟩
  rw [mem_unitQuadraticNormSquareClasses_iff,
    mem_eisensteinNormSquareSubgroup_iff_of_forall ht hc.mem_maximalIdeal hunit_iff]
  exact ⟨fun ⟨b, hb, hv, hq⟩ ↦ ⟨b, hv, hb, hq⟩, fun ⟨b, hv, hb, hq⟩ ↦ ⟨b, hb, hv, hq⟩⟩
end TauCeti
end
end

-- TauCeti.NumberTheory.LocalField.QuadraticForm.UnramifiedClass
section
open ValuativeRel IsLocalRing
namespace TauCeti
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
section NormForm
variable {c : 𝒪[K]}
private theorem fact_residue (hc : ∀ t : 𝓀[K], t ^ 2 + t ≠ residue 𝒪[K] c) :
    Fact (∀ r : 𝓀[K], r ^ 2 ≠ residue 𝒪[K] c + 1 * r) :=
  ⟨fun r hr ↦ hc (-r) (by linear_combination hr)⟩
private theorem isUnit_sq_add_mul_sub_mul_sq (hc : ∀ t : 𝓀[K], t ^ 2 + t ≠ residue 𝒪[K] c)
    {s t : 𝒪[K]} (hst : s ∉ 𝓂[K] ∨ t ∉ 𝓂[K]) : IsUnit (s ^ 2 + s * t - c * t ^ 2) := by
  have := fact_residue hc
  rw [← residue_ne_zero_iff_isUnit]
  intro h
  have h0 : (⟨residue 𝒪[K] s, residue 𝒪[K] t⟩ : QuadraticAlgebra 𝓀[K] (residue 𝒪[K] c) 1) = 0 := by
    rw [← QuadraticAlgebra.norm_eq_zero_iff_eq_zero, QuadraticAlgebra.norm_def]
    simp only [map_add, map_sub, map_mul, map_pow] at h
    linear_combination h
  rcases hst with hs | ht
  · exact hs ((residue_eq_zero_iff s).mp (congrArg QuadraticAlgebra.re h0))
  · exact ht ((residue_eq_zero_iff t).mp (congrArg QuadraticAlgebra.im h0))
private theorem even_of_eq_sq_add_mul_sub_mul_sq (hc : ∀ t : 𝓀[K], t ^ 2 + t ≠ residue 𝒪[K] c)
    {b : Kˣ} {x y : K} (hb : (b : K) = x ^ 2 + x * y - c * y ^ 2) :
    Even (normalizedValuation K b).toAdd := by
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    exact b.ne_zero (by simp [hb, h.1, h.2])
  
  
  obtain ⟨p, w, hpw⟩ : ∃ (p : Kˣ) (w : 𝒪[K]ˣ), (b : K) = (p : K) ^ 2 * ((w : 𝒪[K]) : K) := by
    rcases le_total (valuation K y) (valuation K x) with h | h
    · have hx : x ≠ 0 := by
        rintro rfl
        exact hxy.resolve_left (not_not.mpr rfl) ((valuation K).zero_iff.mp (by simpa using h))
      have ht : y / x ∈ 𝒪[K] := by
        rw [Valuation.mem_integer_iff, map_div₀]
        exact div_le_one_of_le₀ h zero_le
      have hu := isUnit_sq_add_mul_sub_mul_sq hc (s := 1) (t := ⟨y / x, ht⟩) (Or.inl (by simp))
      refine ⟨Units.mk0 x hx, hu.unit, ?_⟩
      rw [IsUnit.unit_spec, Units.val_mk0, hb]
      push_cast
      field_simp
    · have hy : y ≠ 0 := by
        rintro rfl
        exact hxy.resolve_right (not_not.mpr rfl) ((valuation K).zero_iff.mp (by simpa using h))
      have hs : x / y ∈ 𝒪[K] := by
        rw [Valuation.mem_integer_iff, map_div₀]
        exact div_le_one_of_le₀ h zero_le
      have hu := isUnit_sq_add_mul_sub_mul_sq hc (s := ⟨x / y, hs⟩) (t := 1) (Or.inr (by simp))
      refine ⟨Units.mk0 y hy, hu.unit, ?_⟩
      rw [IsUnit.unit_spec, Units.val_mk0, hb]
      push_cast
      field_simp
  have hbpw : b = p ^ 2 * Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) w :=
    Units.ext (by simpa using hpw)
  rw [hbpw, map_mul, normalizedValuation_integerUnits, mul_one]
  exact even_toAdd_normalizedValuation_of_isSquare (IsSquare.sq p)
private theorem exists_sq_add_mul_sub_mul_sq_eq (hc : ∀ t : 𝓀[K], t ^ 2 + t ≠ residue 𝒪[K] c)
    (u : 𝒪[K]ˣ) : ∃ s t : 𝒪[K], s ^ 2 + s * t - c * t ^ 2 = u := by
  have := fact_residue hc
  have : Finite (QuadraticAlgebra 𝓀[K] (residue 𝒪[K] c) 1) := Module.finite_of_finite 𝓀[K]
  
  
  
  obtain ⟨z, hz⟩ := @FiniteField.norm_surjective 𝓀[K]
    (QuadraticAlgebra 𝓀[K] (residue 𝒪[K] c) 1) _ _ QuadraticAlgebra.instAlgebra _
    (residue 𝒪[K] u)
  replace hz : z.norm = residue 𝒪[K] u := (Algebra.norm_quadraticAlgebra_apply z).symm.trans hz
  obtain ⟨s, hs⟩ := residue_surjective z.re
  obtain ⟨t, ht⟩ := residue_surjective z.im
  
  have hc0 : IsUnit c := by
    rw [← residue_ne_zero_iff_isUnit]
    exact fun h ↦ hc 0 (by simp [h])
  have hw : IsUnit (QuadraticAlgebra.omega : QuadraticAlgebra 𝒪[K] c 1) := by
    rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, QuadraticAlgebra.norm_def]
    simpa using hc0.neg
  have htr : IsUnit (Algebra.trace 𝒪[K] (QuadraticAlgebra 𝒪[K] c 1) QuadraticAlgebra.omega) := by
    rw [Algebra.trace_quadraticAlgebra_apply, QuadraticAlgebra.trace_omega]
    exact isUnit_one
  obtain ⟨y, hy, -⟩ := Algebra.exists_norm_eq_of_norm_sub_mem hw htr
    (a := (⟨s, t⟩ : QuadraticAlgebra 𝒪[K] c 1)) u.isUnit (by
      rw [Algebra.norm_quadraticAlgebra_apply, ← residue_eq_zero_iff, map_sub, ← hz,
        QuadraticAlgebra.norm_def, QuadraticAlgebra.norm_def]
      simp [hs, ht])
  refine ⟨y.re, y.im, ?_⟩
  rw [Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def] at hy
  linear_combination hy
theorem exists_eq_sq_sub_one_add_four_mul_mul_sq_iff_even (h2 : (2 : K) ≠ 0) {c : 𝒪[K]}
    (hc : ∀ t : 𝓀[K], t ^ 2 + t ≠ residue 𝒪[K] c) (b : Kˣ) :
    (∃ x y : K, (b : K) = x ^ 2 - (1 + 4 * (c : K)) * y ^ 2) ↔
      Even (normalizedValuation K b).toAdd := by
  constructor
  · rintro ⟨x, y, hb⟩
    exact even_of_eq_sq_add_mul_sub_mul_sq hc (x := x - y) (y := 2 * y) (by rw [hb]; ring)
  · rintro ⟨k, hk⟩
    
    obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
    rw [isUniformizer_def] at hϖ
    have hmem := mul_zpow_neg_mem_unitFiltration_zero hϖ b
    obtain ⟨u, -, hu⟩ := mem_unitFiltration_iff_exists.mp hmem
    obtain ⟨s, t, hst⟩ := exists_sq_add_mul_sub_mul_sq_eq hc u
    have hbu : (b : K) = ((ϖ : K) ^ k) ^ 2 * ((u : 𝒪[K]) : K) := by
      have : b = (ϖ ^ k) ^ 2 * (b * ϖ ^ (-(normalizedValuation K b).toAdd)) := by
        rw [hk, mul_left_comm]
        group
      rw [hu]
      exact_mod_cast congrArg Units.val this
    refine ⟨(ϖ : K) ^ k * ((s : K) + (t : K) / 2), (ϖ : K) ^ k * ((t : K) / 2), ?_⟩
    rw [hbu, ← hst]
    push_cast
    field_simp
    ring
end NormForm
theorem exists_unramified_class (h2 : (2 : K) ≠ 0) :
    ∃ Δ : Kˣ, ¬IsSquare Δ ∧ (normalizedValuation K Δ).toAdd = 0 ∧
      valuation K ((Δ : K) - 1) ≤ valuation K 4 ∧
      ∀ b : Kˣ, (∃ x y : K, (b : K) = x ^ 2 - Δ * y ^ 2) ↔
        Even (normalizedValuation K b).toAdd := by
  obtain ⟨a, ha_range⟩ := exists_not_mem_range_sq_add_self (𝓀[K])
  have ha : ∀ t : 𝓀[K], t ^ 2 + t ≠ a := fun t ht => ha_range ⟨t, ht⟩
  obtain ⟨c, rfl⟩ := residue_surjective a
  
  have hΔ : IsUnit (1 + 4 * c) := by
    have := (isUnit_sq_add_mul_sub_mul_sq ha (s := 1) (t := -2) (Or.inl (by simp))).neg
    convert this using 1
    ring
  let Δ : Kˣ := Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) hΔ.unit
  have hcrit := exists_eq_sq_sub_one_add_four_mul_mul_sq_iff_even h2 ha
  have h4 : ((4 : 𝒪[K]) : K) = 4 := map_ofNat 𝒪[K].subtype 4
  have hΔK : (Δ : K) = 1 + 4 * (c : K) := by simp [Δ, h4]
  simp only [← hΔK] at hcrit
  have hΔ1 : valuation K ((Δ : K) - 1) ≤ valuation K 4 := by
    rw [hΔK, add_sub_cancel_left, map_mul]
    simpa using mul_le_mul' (le_refl (valuation K (4 : K)))
      ((Valuation.mem_integer_iff _ _).mp c.2)
  refine ⟨Δ, fun hsq ↦ ?_, by simp [Δ, normalizedValuation_integerUnits], hΔ1, hcrit⟩
  
  have : Invertible (2 : K) := invertibleOfNonzero h2
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
  have := (hcrit ϖ).mp ((hilbertSymbol_eq_one_iff Δ ϖ).mp
    (hilbertSymbol_eq_one_of_isSquare_left hsq ϖ))
  rw [(isUniformizer_def ϖ).mp hϖ, toAdd_ofAdd] at this
  exact Int.not_even_one this
theorem unramified_class_of_isSquare_mul {a Δ : Kˣ} (h : IsSquare (a * Δ))
    (hΔ : ∀ b : Kˣ, (∃ x y : K, (b : K) = x ^ 2 - Δ * y ^ 2) ↔
      Even (normalizedValuation K b).toAdd) (b : Kˣ) :
    (∃ x y : K, (b : K) = x ^ 2 - a * y ^ 2) ↔ Even (normalizedValuation K b).toAdd := by
  rw [← hilbertSymbol_eq_one_iff, hilbertSymbol_congr_sq a Δ b b h ⟨b, rfl⟩,
    hilbertSymbol_eq_one_iff]
  exact hΔ b
end TauCeti
end

-- TauCeti.NumberTheory.LocalField.QuadraticForm.Norm.Index
section
namespace TauCeti
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
theorem mem_quadraticNormSubgroup_iff_even_of_unramified_class {Δ : Kˣ}
    (hΔ : ∀ b : Kˣ, (∃ x y : K, (b : K) = x ^ 2 - Δ * y ^ 2) ↔
      Even (normalizedValuation K b).toAdd) (b : Kˣ) :
    b ∈ quadraticNormSubgroup (Δ : K) ↔ Even (normalizedValuation K b).toAdd := by
  rw [← hilbertSymbol_eq_one_iff_mem_quadraticNormSubgroup Δ b,
    hilbertSymbol_eq_one_iff]
  exact hΔ b
theorem quadraticNormSubgroup_index_eq_two_of_unramified_class {Δ : Kˣ}
    (hΔ : ∀ b : Kˣ, (∃ x y : K, (b : K) = x ^ 2 - Δ * y ^ 2) ↔
      Even (normalizedValuation K b).toAdd) :
    (quadraticNormSubgroup (Δ : K)).index = 2 := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer K
  have hmem (b : Kˣ) : b ∈ quadraticNormSubgroup (Δ : K) ↔
      Even (normalizedValuation K b).toAdd :=
    mem_quadraticNormSubgroup_iff_even_of_unramified_class hΔ b
  apply Subgroup.index_eq_two_iff_exists_notMem_and.mpr
  refine ⟨π, ?_, fun b ↦ ?_⟩
  · rw [hmem, (isUniformizer_def π).mp hπ, toAdd_ofAdd]
    exact Int.not_even_one
  · rw [hmem, hmem, map_mul, toAdd_mul, (isUniformizer_def π).mp hπ, toAdd_ofAdd]
    by_cases hb : Even (normalizedValuation K b).toAdd
    · exact Or.inr hb
    · exact Or.inl (Int.even_add_one.mpr hb)
end TauCeti
end

-- TauCeti.NumberTheory.LocalField.QuadraticForm.Ramification.Dictionary
section
open ValuativeRel IsLocalRing
namespace TauCeti
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
private theorem exists_eq_sq_mul_one_add_four_mul (h2 : (2 : K) ≠ 0)
    (he : 0 < natCastValuation K 2 h2) {u : Kˣ} (hu : valuation K (u : K) = 1)
    (hδ : defectExponent u = ((2 * natCastValuation K 2 h2 : ℕ) : ℤ)) :
    ∃ (ξ : Kˣ) (m : 𝒪[K]), (u : K) = (ξ : K) ^ 2 * (1 + 4 * m) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[K])
  have hπ1 : valuation K (π : K) < 1 :=
    Valuation.integer.v_irreducible_lt_one (v := valuation K) hπ
  have hsq : ¬IsSquare u := by
    rw [← defectExponent_eq_top_iff, hδ]
    exact WithTop.coe_ne_top
  obtain ⟨ξ, x, hx, hxd⟩ := exists_defectExponent_eq hsq
  rw [hδ, WithTop.coe_inj] at hxd
  have hxv : valuation K (x : K) = valuation K (π : K) ^ (2 * natCastValuation K 2 h2) := by
    have h := (toAdd_normalizedValuation_eq_iff_valuation_eq_zpow
      (normalizedValuation_irreducible hπ) ((2 * natCastValuation K 2 h2 : ℕ) : ℤ) x).mp hxd
    simpa only [zpow_natCast, Units.val_mk0] using h
  have hxlt : valuation K (x : K) < 1 := hxv ▸ pow_lt_one₀ zero_le hπ1 (by omega)
  have hξv : valuation K (ξ ^ 2) = 1 := by
    rw [show ξ ^ 2 = (u : K) - (x : K) by rw [hx]; ring,
      Valuation.map_sub_eq_of_lt_left _ (hu ▸ hxlt), hu]
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    simp at hξv
  have h40 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have h4 := valuation_four_eq_pow h2 hπ
  have hmem : (x : K) / (4 * ξ ^ 2) ∈ 𝒪[K] := by
    rw [Valuation.mem_integer_iff, map_div₀, map_mul, hξv, mul_one, hxv, h4, div_self]
    exact pow_ne_zero _ (by simpa using hπ.ne_zero)
  obtain ⟨m, hm⟩ : ∃ m : 𝒪[K], (m : K) = (x : K) / (4 * ξ ^ 2) := ⟨⟨_, hmem⟩, rfl⟩
  refine ⟨Units.mk0 ξ hξ0, m, ?_⟩
  rw [Units.val_mk0, hm, hx]
  field_simp
  ring
theorem isSquare_mul_of_defectExponent_eq_two_mul (h2 : (2 : K) ≠ 0) {u w : Kˣ}
    (hu : valuation K (u : K) = 1) (hw : valuation K (w : K) = 1)
    (hδu : defectExponent u = ((2 * natCastValuation K 2 h2 : ℕ) : ℤ))
    (hδw : defectExponent w = ((2 * natCastValuation K 2 h2 : ℕ) : ℤ)) :
    IsSquare (u * w) := by
  have hsq : ∀ {a : Kˣ}, defectExponent a = ((2 * natCastValuation K 2 h2 : ℕ) : ℤ) →
      ¬IsSquare a := fun h => by
    rw [← defectExponent_eq_top_iff, h]
    exact WithTop.coe_ne_top
  rcases Nat.eq_zero_or_pos (natCastValuation K 2 h2) with he | he
  · 
    have h2' : IsUnit (2 : 𝒪[K]) := by
      simpa using (natCastValuation_eq_zero_iff K 2 h2).mp he
    have hev : ∀ a : Kˣ, valuation K (a : K) = 1 → Even (normalizedValuation K a).toAdd :=
      fun a ha => by simp [(normalizedValuation_eq_one_iff a).mpr ha]
    rcases isSquare_or_isSquare_mul_of_isUnit_two h2' (hev u hu) (hsq hδu) (hev w hw) with h | h
    · exact absurd h (hsq hδw)
    · rwa [mul_comm]
  · 
    have : CharP 𝓀[K] 2 := by
      rw [← ringChar.eq_iff]
      exact (natCastValuation_ne_zero_iff_ringChar_eq K Nat.prime_two h2).mp he.ne'
    obtain ⟨ξ, m, hm⟩ := exists_eq_sq_mul_one_add_four_mul h2 he hu hδu
    obtain ⟨η, m', hm'⟩ := exists_eq_sq_mul_one_add_four_mul h2 he hw hδw
    
    have hsum := add_mem_range_sq_add_self
      (not_mem_range_of_eq_sq_mul_one_add_four_mul h2 he (hsq hδu) hm)
      (not_mem_range_of_eq_sq_mul_one_add_four_mul h2 he (hsq hδw) hm')
    have h4 : residue 𝒪[K] (4 : 𝒪[K]) = 0 := by
      rw [map_ofNat, show (4 : 𝓀[K]) = 2 * 2 by norm_num, CharTwo.two_eq_zero, zero_mul]
    have hprod : ((u * w * ((ξ * η) ^ 2)⁻¹ : Kˣ) : K) =
        1 + 4 * ((m + m' + 4 * m * m' : 𝒪[K]) : K) := by
      have h4K : ((4 : 𝒪[K]) : K) = 4 := map_ofNat 𝒪[K].subtype 4
      rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
        Units.val_mul, hm, hm']
      push_cast [h4K]
      field_simp
      ring
    have h := isSquare_of_eq_one_add_four_mul hprod
      (hprod ▸ valuation_one_add_four_mul h2 he _)
      (by rw [map_add, map_add, map_mul, map_mul, h4]; simpa using hsum)
    simpa using h.mul (IsSquare.sq (ξ * η))
theorem exists_defectExponent_mul_sq_eq_two_mul_natCastValuation (h2 : (2 : K) ≠ 0) {a : Kˣ}
    {d : ℤ} (hd : defectExponent a = d) (hev : Even d) :
    ∃ c : Kˣ, valuation K ((a * c ^ 2 : Kˣ) : K) = 1 ∧
      defectExponent (a * c ^ 2) = ((2 * natCastValuation K 2 h2 : ℕ) : ℤ) := by
  have hsq : ¬IsSquare a := by
    rw [← defectExponent_eq_top_iff, hd]
    exact WithTop.coe_ne_top
  
  have ha : Even (normalizedValuation K a).toAdd := by
    by_contra h
    rw [Int.not_even_iff_odd] at h
    rw [defectExponent_of_odd h, WithTop.coe_inj] at hd
    exact (Int.not_even_iff_odd.mpr h) (hd ▸ hev)
  obtain ⟨c, hv, hδ⟩ := exists_defectExponent_mul_sq_eq_sub_of_even_valuation hd ha
  have hnsq : ¬IsSquare (a * c ^ 2) := fun h => hsq <| by
    simpa using h.mul (IsSquare.sq c⁻¹)
  refine ⟨c, hv, ?_⟩
  
  rcases defectExponent_eq_two_mul_natCastValuation_or_odd h2 hv hnsq with h | ⟨j, -, hj⟩
  · exact h
  · rw [hδ, WithTop.coe_inj] at hj
    obtain ⟨k, hk⟩ := ha
    obtain ⟨r, hr⟩ := hev
    omega
theorem isSquare_mul_of_even_defectExponent (h2 : (2 : K) ≠ 0) {a a' : Kˣ} {d d' : ℤ}
    (hd : defectExponent a = d) (hd' : defectExponent a' = d') (hev : Even d) (hev' : Even d') :
    IsSquare (a * a') := by
  obtain ⟨c, hc, hδ⟩ := exists_defectExponent_mul_sq_eq_two_mul_natCastValuation h2 hd hev
  obtain ⟨c', hc', hδ'⟩ := exists_defectExponent_mul_sq_eq_two_mul_natCastValuation h2 hd' hev'
  have h := (isSquare_mul_of_defectExponent_eq_two_mul h2 hc hc' hδ hδ').mul
    (IsSquare.sq (c * c')⁻¹)
  have heq : a * a' = a * c ^ 2 * (a' * c' ^ 2) * ((c * c')⁻¹) ^ 2 := by
    ext
    push_cast
    field_simp
  rwa [heq]
private theorem even_of_defectExponent_eq {a : Kˣ} {d : ℤ} (hd : defectExponent a = d)
    (h : ∀ b : Kˣ, (∃ x y : K, (b : K) = x ^ 2 - a * y ^ 2) →
      Even (normalizedValuation K b).toAdd) :
    Even d := by
  obtain ⟨b, hb, hbval⟩ :=
    exists_mem_quadraticNormSubgroup_toAdd_normalizedValuation_eq_defectExponent hd
  exact hbval ▸ h b ((hilbertSymbol_eq_one_iff a b).mp
    ((hilbertSymbol_eq_one_iff_mem_quadraticNormSubgroup a b).mpr hb))
theorem unramified_class_iff_even_defectExponent (h2 : (2 : K) ≠ 0) {a : Kˣ} {d : ℤ}
    (hd : defectExponent a = d) :
    (∀ b : Kˣ, (∃ x y : K, (b : K) = x ^ 2 - a * y ^ 2) ↔
      Even (normalizedValuation K b).toAdd) ↔ Even d := by
  refine ⟨fun h => even_of_defectExponent_eq hd fun b hb => (h b).mp hb, fun hev => ?_⟩
  obtain ⟨Δ, hΔsq, -, -, hΔ⟩ := exists_unramified_class h2
  obtain ⟨dΔ, hdΔ⟩ := exists_defectExponent_eq_coe hΔsq
  exact unramified_class_of_isSquare_mul (isSquare_mul_of_even_defectExponent h2 hd hdΔ hev
    (even_of_defectExponent_eq hdΔ fun b hb => (hΔ b).mp hb)) hΔ
end TauCeti
end

-- TauCeti.NumberTheory.LocalField.QuadraticForm.Norm.DirectIndex
section
section
open ValuativeRel
namespace TauCeti
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
private theorem natCard_unitQuadraticNormSquareClasses_of_odd (h2 : (2 : K) ≠ 0)
    {a : Kˣ} (ha : Odd (normalizedValuation K a).toAdd) :
    Nat.card (unitQuadraticNormSquareClasses (a : K)) =
      Nat.card 𝓀[K] ^ natCastValuation K 2 h2 := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨c, hc⟩ := normalizedValuation_surjective (K := K) (Multiplicative.ofAdd (-k))
  have hb : IsUniformizer K (a * c ^ 2) := by
    apply (isUniformizer_def _).mpr
    apply Multiplicative.toAdd.injective
    simp only [map_mul, map_pow, toAdd_mul, toAdd_pow, nsmul_eq_mul, hc, toAdd_ofAdd]
    omega
  obtain ⟨π, hπ, hπa⟩ := (isUniformizer_iff_exists_irreducible K (a * c ^ 2)).mp hb
  have hcard : Nat.card (unitQuadraticNormSquareClasses (π : K)) =
      Nat.card 𝓀[K] ^ natCastValuation K 2 h2 := by
    calc
      Nat.card (unitQuadraticNormSquareClasses (π : K)) =
          (unitQuadraticNormSquareClasses (π : K) :
            Set (MultiplicativeSquareClassGroup K)).ncard :=
        Nat.card_coe_set_eq _
      _ = _ := by
        rw [coe_unitQuadraticNormSquareClasses_irreducible hπ]
        exact ncard_range_uniformizerNormSquareClass h2 hπ
  rwa [hπa, Units.val_mul, Units.val_pow_eq_pow_val,
    unitQuadraticNormSquareClasses_mul_sq] at hcard
theorem natCard_unitQuadraticNormSquareClasses_of_odd_defectExponent (h2 : (2 : K) ≠ 0)
    {a : Kˣ} {d : ℤ} (hd : defectExponent a = d) (hodd : Odd d) :
    Nat.card (unitQuadraticNormSquareClasses (a : K)) =
      Nat.card 𝓀[K] ^ natCastValuation K 2 h2 := by
  rcases Int.even_or_odd (normalizedValuation K a).toAdd with hev | hv
  · obtain ⟨c, hc, hcd⟩ := exists_defectExponent_mul_sq_eq_sub_of_even_valuation hd hev
    obtain ⟨t, c', ht, hc', -, -, heq⟩ :=
      exists_eisenstein_mem_quadraticNormSubgroup_iff_of_defectExponent_eq_odd hc hcd
        (hodd.sub_even hev)
    have hcard : Nat.card (unitQuadraticNormSquareClasses ((a * c ^ 2 : Kˣ) : K)) =
        Nat.card 𝓀[K] ^ natCastValuation K 2 h2 := by
      rw [heq, natCard_eisensteinNormSquareSubgroup h2 ht hc']
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val,
      unitQuadraticNormSquareClasses_mul_sq] using hcard
  · exact natCard_unitQuadraticNormSquareClasses_of_odd h2 hv
theorem relIndex_unitQuadraticNormSquareClasses_of_odd_defectExponent (h2 : (2 : K) ≠ 0)
    {a : Kˣ} {d : ℤ} (hd : defectExponent a = d) (hodd : Odd d) :
    (unitQuadraticNormSquareClasses (a : K)).relIndex (unitSquareClasses K) = 2 := by
  have hmul := (unitQuadraticNormSquareClasses (a : K)).relIndex_mul_card (K := unitSquareClasses K)
  rw [inf_of_le_left (unitQuadraticNormSquareClasses_le_unitSquareClasses _),
    natCard_unitQuadraticNormSquareClasses_of_odd_defectExponent h2 hd hodd,
    card_unitSquareClasses K h2] at hmul
  have hq : 0 < Nat.card 𝓀[K] := Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul
end TauCeti
end
end

-- TauCeti.NumberTheory.LocalField.QuadraticForm.Norm.OddDefect
section
namespace TauCeti
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
private theorem exists_norm_valuation_one_of_odd_defectExponent
    {a : Kˣ} {d : ℤ}
    (hd : defectExponent a = d) (hodd : Odd d) :
    ∃ b : Kˣ, b ∈ quadraticNormSubgroup (a : K) ∧
      (normalizedValuation K b).toAdd = 1 := by
  obtain ⟨b, hb, hbval⟩ :=
    exists_mem_quadraticNormSubgroup_toAdd_normalizedValuation_eq_defectExponent hd
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨c, hc⟩ := normalizedValuation_surjective (K := K) (Multiplicative.ofAdd (-k))
  refine ⟨b * c ^ 2, (quadraticNormSubgroup _).mul_mem hb
    (square_le_quadraticNormSubgroup _ (Subgroup.mem_square.mpr ⟨c, pow_two c⟩)), ?_⟩
  simp only [map_mul, map_pow, toAdd_mul, toAdd_pow, nsmul_eq_mul, hc, toAdd_ofAdd,
    hbval]
  omega
theorem exists_mem_quadraticNormSubgroup_toAdd_normalizedValuation_eq_of_odd_defectExponent
    {a : Kˣ} {d : ℤ}
    (hd : defectExponent a = d) (hodd : Odd d) (n : ℤ) :
    ∃ b : Kˣ, b ∈ quadraticNormSubgroup (a : K) ∧
      (normalizedValuation K b).toAdd = n := by
  obtain ⟨b, hb, hbval⟩ :=
    exists_norm_valuation_one_of_odd_defectExponent hd hodd
  refine ⟨b ^ n, (quadraticNormSubgroup _).zpow_mem hb n, ?_⟩
  simp [map_zpow, toAdd_zpow, hbval]
end TauCeti
end

-- TauCeti.NumberTheory.LocalField.QuadraticForm.Norm.UnitQuotient
section
namespace TauCeti
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
noncomputable def unitNormQuotientMap (a : Kˣ) :
    unitFiltration K 0 →* Kˣ ⧸ quadraticNormSubgroup (a : K) :=
  (QuotientGroup.mk' (quadraticNormSubgroup (a : K))).comp (unitFiltration K 0).subtype
@[simp]
theorem unitNormQuotientMap_apply (a : Kˣ) (u : unitFiltration K 0) :
    unitNormQuotientMap a u = (u : Kˣ) :=
  by simp [unitNormQuotientMap]
theorem ker_unitNormQuotientMap (a : Kˣ) :
    (unitNormQuotientMap a).ker =
      (quadraticNormSubgroup (a : K)).subgroupOf (unitFiltration K 0) := by
  ext u
  rw [MonoidHom.mem_ker, unitNormQuotientMap_apply, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf]
theorem unitNormQuotientMap_surjective_of_odd_defectExponent {a : Kˣ} {d : ℤ}
    (hd : defectExponent a = d) (hodd : Odd d) :
    Function.Surjective (unitNormQuotientMap a) := by
  intro q
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (quadraticNormSubgroup (a : K)) q
  obtain ⟨c, hc, hcval⟩ :=
    exists_mem_quadraticNormSubgroup_toAdd_normalizedValuation_eq_of_odd_defectExponent
      hd hodd (normalizedValuation K b).toAdd
  have hunit : b * c⁻¹ ∈ unitFiltration K 0 := by
    rw [← ker_normalizedValuation, MonoidHom.mem_ker]
    apply Multiplicative.toAdd.injective
    simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, hcval]
    exact sub_self _
  refine ⟨⟨b * c⁻¹, hunit⟩, ?_⟩
  rw [unitNormQuotientMap_apply]
  apply (QuotientGroup.mk'_eq_mk' (N := quadraticNormSubgroup (a : K))).2
  exact ⟨c, hc, by simp⟩
noncomputable def unitNormQuotientEquivOfOddDefectExponent {a : Kˣ} {d : ℤ}
    (hd : defectExponent a = d) (hodd : Odd d) :
    (unitFiltration K 0) ⧸
        (quadraticNormSubgroup (a : K)).subgroupOf (unitFiltration K 0) ≃*
      Kˣ ⧸ quadraticNormSubgroup (a : K) :=
  let f := unitNormQuotientMap a
  let hf := unitNormQuotientMap_surjective_of_odd_defectExponent hd hodd
  (QuotientGroup.quotientMulEquivOfEq (ker_unitNormQuotientMap a).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)
theorem index_subgroupOf_unitFiltration_eq_quadraticNormSubgroup_index_of_odd_defectExponent
    {a : Kˣ} {d : ℤ} (hd : defectExponent a = d) (hodd : Odd d) :
    ((quadraticNormSubgroup (a : K)).subgroupOf (unitFiltration K 0)).index =
      (quadraticNormSubgroup (a : K)).index :=
  Nat.card_congr (unitNormQuotientEquivOfOddDefectExponent hd hodd).toEquiv
end TauCeti
end

-- TauCeti.NumberTheory.LocalField.QuadraticForm.Bimultiplicativity
section
open ValuativeRel
namespace TauCeti
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
theorem quadraticNormSubgroup_index_eq_two_of_not_isSquare (h2 : (2 : K) ≠ 0) {a : Kˣ}
    (ha : ¬IsSquare a) : (quadraticNormSubgroup (a : K)).index = 2 := by
  obtain ⟨d, hd⟩ := exists_defectExponent_eq_coe ha
  rcases Int.even_or_odd d with hev | hodd
  · exact quadraticNormSubgroup_index_eq_two_of_unramified_class
      ((unramified_class_iff_even_defectExponent h2 hd).mpr hev)
  · rw [← index_subgroupOf_unitFiltration_eq_quadraticNormSubgroup_index_of_odd_defectExponent
        hd hodd,
      ← relIndex_unitQuadraticNormSquareClasses]
    exact relIndex_unitQuadraticNormSquareClasses_of_odd_defectExponent h2 hd hodd
end TauCeti
end

-- TauCeti.Algebra.QuadraticDiscriminant
section
namespace TauCeti
variable {R : Type*} [CommRing R]
theorem not_dvd_two_mul_mul_add_of_not_dvd_discrim {p a b c x : R}
    (hd : ¬ p ∣ discrim a b c) (hx : p ∣ a * (x * x) + b * x + c) : ¬ p ∣ 2 * a * x + b :=
  fun h ↦ hd <| by
    rw [show discrim a b c = (2 * a * x + b) ^ 2 - 4 * a * (a * (x * x) + b * x + c) by
      rw [discrim]; ring]
    exact dvd_sub (dvd_pow h two_ne_zero) (hx.mul_left _)
theorem not_dvd_two_mul_add_of_not_dvd_sq_add_four_mul {p b c x : R} (hd : ¬ p ∣ b ^ 2 + 4 * c)
    (hx : p ∣ x ^ 2 + b * x - c) : ¬ p ∣ 2 * x + b := by
  simpa using not_dvd_two_mul_mul_add_of_not_dvd_discrim (a := 1) (c := -c)
    (by rwa [discrim, mul_neg, sub_neg_eq_add, mul_one]) (by rwa [one_mul, ← sq, ← sub_eq_add_neg])
end TauCeti
end

-- TauCeti.Algebra.Polynomial.QuadraticDiscriminant
section
section
namespace Polynomial
theorem derivative_quadratic {R : Type*} [CommSemiring R] (a b c : R) :
    derivative (C a * X ^ 2 + C b * X + C c) = 2 * C a * X + C b := by
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, derivative_X,
    zero_mul, zero_add, mul_one, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one, map_ofNat]
  ring
theorem sq_derivative_quadratic_sub_mul_eq_C_discrim {R : Type*} [CommRing R] (a b c : R) :
    derivative (C a * X ^ 2 + C b * X + C c) ^ 2
      - 4 * C a * (C a * X ^ 2 + C b * X + C c) = C (discrim a b c) := by
  rw [derivative_quadratic, discrim]
  simp only [map_sub, map_mul, map_pow, map_ofNat]
  ring
theorem separable_quadratic_of_isUnit_discrim {R : Type*} [CommRing R] {a b c : R}
    (h : IsUnit (discrim a b c)) : (C a * X ^ 2 + C b * X + C c).Separable := by
  set P := C a * X ^ 2 + C b * X + C c
  have hid : derivative P ^ 2 - 4 * C a * P = C (discrim a b c) :=
    sq_derivative_quadratic_sub_mul_eq_C_discrim a b c
  have hinv : C ((h.unit⁻¹ : Rˣ) : R) * C (discrim a b c) = 1 := by
    rw [← C_mul, h.val_inv_mul, C_1]
  rw [separable_def]
  exact ⟨-(C ((h.unit⁻¹ : Rˣ) : R) * 4 * C a), C ((h.unit⁻¹ : Rˣ) : R) * derivative P,
    by linear_combination C ((h.unit⁻¹ : Rˣ) : R) * hid + hinv⟩
theorem separable_quadratic_iff_discrim_ne_zero {k : Type*} [Field k] {a b c : k} (ha : a ≠ 0) :
    (C a * X ^ 2 + C b * X + C c).Separable ↔ discrim a b c ≠ 0 := by
  set P := C a * X ^ 2 + C b * X + C c with hP
  have hid : derivative P ^ 2 - 4 * C a * P = C (discrim a b c) :=
    sq_derivative_quadratic_sub_mul_eq_C_discrim a b c
  constructor
  · intro hsep hdisc
    rw [hdisc, map_zero] at hid
    have hdvd : P ∣ derivative P ^ 2 := ⟨4 * C a, by linear_combination hid⟩
    exact not_isUnit_of_natDegree_pos P (by rw [hP, natDegree_quadratic ha]; norm_num)
      (((separable_def P).mp hsep).pow_right.isUnit_of_dvd' dvd_rfl hdvd)
  · exact fun hdisc ↦ separable_quadratic_of_isUnit_discrim (isUnit_iff_ne_zero.mpr hdisc)
theorem splits_quadratic_iff_exists_root {k : Type*} [Field k] {a b c : k} (ha : a ≠ 0) :
    (C a * X ^ 2 + C b * X + C c).Splits ↔ ∃ x, a * x ^ 2 + b * x + c = 0 := by
  set p := C a * X ^ 2 + C b * X + C c with hp
  have hdeg : p.natDegree = 2 := natDegree_quadratic ha
  constructor
  · intro hs
    obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero (degree_ne_of_natDegree_ne (by rw [hdeg]; norm_num))
    refine ⟨x, ?_⟩
    simp only [hp, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hx
    linear_combination hx
  · rintro ⟨x, hx⟩
    refine Splits.of_natDegree_eq_two hdeg (x := x) ?_
    simp only [hp, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    linear_combination hx
theorem splits_quadratic_of_discrim_eq_zero {k : Type*} [Field k] [PerfectField k] {a b c : k}
    (hd : discrim a b c = 0) : (C a * X ^ 2 + C b * X + C c).Splits := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using Splits.of_degree_le_one (degree_linear_le (a := b) (b := c))
  set p := C a * X ^ 2 + C b * X + C c
  have hdeg : p.natDegree = 2 := natDegree_quadratic ha
  have hsep : ¬ p.Separable := by
    rw [separable_quadratic_iff_discrim_ne_zero ha, not_not]
    exact hd
  have hroots : p.roots ≠ 0 := fun h0 ↦ hsep (PerfectField.separable_of_irreducible
    ((irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).2 h0))
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hroots
  exact Splits.of_natDegree_eq_two hdeg (mem_roots'.1 hx).2
theorem exists_quadratic_eq_zero_and_two_mul_add_eq_zero_of_discrim_eq_zero {k : Type*} [Field k]
    [PerfectField k] {a b c : k} (ha : a ≠ 0) (hd : discrim a b c = 0) :
    ∃ x, a * x ^ 2 + b * x + c = 0 ∧ 2 * a * x + b = 0 := by
  obtain ⟨x, hx⟩ := (splits_quadratic_iff_exists_root ha).1
    (splits_quadratic_of_discrim_eq_zero hd)
  refine ⟨x, hx, pow_eq_zero_iff two_ne_zero |>.1 ?_⟩
  rw [← discrim_eq_sq_of_quadratic_eq_zero (a := a) (b := b) (c := c) (by linear_combination hx),
    hd]
end Polynomial
namespace TauCeti
open _root_.Polynomial
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
end TauCeti
end
end

-- TauCeti.RingTheory.MvPowerSeries.Substitution
section
namespace MvPowerSeries
open WithPiTopology
variable {σ τ : Type*}
variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalSemiring R]
variable {S : Type*} [CommRing S] [UniformSpace S] [Algebra R S]
variable {T : Type*} [CommRing T] [UniformSpace T] [IsUniformAddGroup T]
    [IsTopologicalRing T] [IsLinearTopology T T] [T2Space T] [CompleteSpace T]
    [Algebra R T] [ContinuousSMul R T]
theorem aeval_subst {a : σ → MvPowerSeries τ S} {ε : MvPowerSeries τ S →ₐ[R] T} (ha : HasSubst a)
    (hε : Continuous ε) (hb : HasEval (fun s ↦ ε (a s))) (f : MvPowerSeries σ R) :
    ε (subst a f) = aeval hb f := by
  
  
  have h2 : Continuous (aeval hb) := continuous_aeval (R := R) hb
  have hx : ∀ s, aeval hb (X s) = ε (a s) := fun s ↦ by
    rw [coe_aeval (R := R) hb, eval₂_X]
  
  have hRle : @instTopologicalSpace σ R (⊥ : UniformSpace R).toTopologicalSpace ≤
      @instTopologicalSpace σ R inferInstance :=
    instTopologicalSpace_mono σ (by rw [UniformSpace.toTopologicalSpace_bot]; exact bot_le)
  have hSle : @instTopologicalSpace τ S (⊥ : UniformSpace S).toTopologicalSpace ≤
      @instTopologicalSpace τ S inferInstance :=
    instTopologicalSpace_mono τ (by rw [UniformSpace.toTopologicalSpace_bot]; exact bot_le)
  
  let uR : UniformSpace R := ⊥
  let uS : UniformSpace S := ⊥
  have dR : DiscreteUniformity R := ⟨rfl⟩
  have dS : DiscreteUniformity S := ⟨rfl⟩
  have csm : ContinuousSMul R T := DiscreteTopology.instContinuousSMul R T
  
  have h1 : Continuous (⇑(ε.comp (substAlgHom ha)) : MvPowerSeries σ R → T) := by
    simpa only [AlgHom.coe_comp, coe_substAlgHom] using
      (continuous_le_dom hSle hε).comp (continuous_subst ha)
  have h2' := continuous_le_dom hRle h2
  
  
  have mid : (aeval (HasEval.X.map h1) : MvPowerSeries σ R →ₐ[R] T) =
      aeval (HasEval.X.map h2') := by
    apply DFunLike.ext'
    rw [coe_aeval, coe_aeval]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.coe_comp, Function.comp_apply,
      substAlgHom_X, hx]
  simpa only [AlgHom.coe_comp, Function.comp_apply, substAlgHom_apply] using DFunLike.congr_fun
    ((aeval_unique h1).symm.trans (mid.trans (aeval_unique h2'))) f
section HasSubstPair
variable {O : Type*} [CommRing O] {q₁ q₂ : MvPowerSeries σ O}
abbrev pairSubstitution (q₁ q₂ : MvPowerSeries σ O) : Unit ⊕ Unit → MvPowerSeries σ O :=
  Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)
theorem hasSubst_pair (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    HasSubst (pairSubstitution q₁ q₂) :=
  hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simpa)
end HasSubstPair
section CoordSpecialize
variable {O : Type*} [CommRing O] {σ' : Type*}
noncomputable def coordSpecialize (i : σ') : σ' → MvPowerSeries Unit O :=
  
  
  letI := Classical.decEq σ'
  fun j ↦ if j = i then PowerSeries.X else 0
theorem hasSubst_coordSpecialize (i : σ') : HasSubst (coordSpecialize (O := O) i) where
  const_coeff j := by
    have h : constantCoeff (coordSpecialize (O := O) i j) = 0 := by
      unfold coordSpecialize
      split
      · exact PowerSeries.constantCoeff_X
      · exact map_zero _
    rw [h]
    exact IsNilpotent.zero
  
  
  coeff_zero d := Set.Finite.subset (Set.finite_singleton i) fun j hj ↦ by
    simp only [Set.mem_singleton_iff]
    by_contra hne
    exact hj (by simp [coordSpecialize, hne])
@[simp]
theorem subst_coordSpecialize_X_self (i : σ') :
    subst (coordSpecialize (O := O) i) (X i : MvPowerSeries σ' O) = PowerSeries.X := by
  simp [subst_X (hasSubst_coordSpecialize i), coordSpecialize]
@[simp]
theorem subst_coordSpecialize_X_of_ne {i j : σ'} (h : j ≠ i) :
    subst (coordSpecialize (O := O) i) (X j : MvPowerSeries σ' O) = 0 := by
  simp [subst_X (hasSubst_coordSpecialize i), coordSpecialize, h]
end CoordSpecialize
theorem ne_of_subst_eq_X_of_subst_eq_zero {O : Type*} [CommRing O] [Nontrivial O] {σ' : Type*}
    {g : σ' → MvPowerSeries Unit O} {a b : MvPowerSeries σ' O}
    (ha : subst g a = PowerSeries.X) (hb : subst g b = 0) : a ≠ b := fun hab ↦
  PowerSeries.X_ne_zero (by rw [← ha, hab]; exact hb)
theorem constantCoeff_subst_of_constantCoeff_zero {O O' : Type*} [CommRing O] [CommRing O']
    [Algebra O O'] {σ' τ' : Type*} {a : σ' → MvPowerSeries τ' O'} (ha : HasSubst a)
    (ha' : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ' O) :
    constantCoeff (subst a f) = algebraMap O O' (constantCoeff f) := by
  rw [constantCoeff_subst ha, finsum_eq_single _ 0]
  · simp [Algebra.algebraMap_eq_smul_one, coeff_zero_eq_constantCoeff_apply]
  · intro d hd
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra! hc
      exact hd <| Finsupp.ext hc
    
    have : constantCoeff (d.prod fun s e ↦ a s ^ e) = 0 := by
      rw [Finsupp.prod, map_prod]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (by
        rw [map_pow, ha', zero_pow hi])
    rw [this, smul_zero]
section FinTwo
variable {O : Type*} [CommRing O]
end FinTwo
section FinThree
open Finsupp
variable {O : Type*} [CommRing O]
end FinThree
section CoeffMem
variable {O : Type*} [CommRing O]
end CoeffMem
section EvalFinTwo
variable {O : Type*} [CommRing O] [UniformSpace O] [DiscreteUniformity O]
variable {T : Type*} [CommRing T] [Algebra O T] [UniformSpace T] [IsUniformAddGroup T]
    [IsTopologicalRing T] [IsLinearTopology T T] [T2Space T] [CompleteSpace T]
end EvalFinTwo
end MvPowerSeries
namespace PowerSeries
open MvPowerSeries.WithPiTopology
variable {τ : Type*}
variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalSemiring R]
variable {S : Type*} [CommRing S] [UniformSpace S] [Algebra R S]
variable {T : Type*} [CommRing T] [UniformSpace T] [IsUniformAddGroup T]
    [IsTopologicalRing T] [IsLinearTopology T T] [T2Space T] [CompleteSpace T]
    [Algebra R T] [ContinuousSMul R T]
theorem aeval_subst {a : MvPowerSeries τ S} {ε : MvPowerSeries τ S →ₐ[R] T} (ha : HasSubst a)
    (hε : Continuous ε) (hb : HasEval (ε a)) (f : PowerSeries R) :
    ε (subst a f) = aeval hb f :=
  MvPowerSeries.aeval_subst ha.const hε (hasEval hb) f
@[simp]
theorem eval₂_toMvPowerSeries {σ : Type*} {a : σ → T} (ha : MvPowerSeries.HasEval a) (i : σ)
    (f : PowerSeries R) :
    MvPowerSeries.eval₂ (algebraMap R T) a (toMvPowerSeries i f) =
      eval₂ (algebraMap R T) (a i) f := by
  have hX : MvPowerSeries.aeval ha (MvPowerSeries.X i) = a i :=
    (congrFun (MvPowerSeries.coe_aeval (R := R) ha) (MvPowerSeries.X i)).trans
      (MvPowerSeries.eval₂_X (algebraMap R T) a i)
  have h := aeval_subst (HasSubst.X i) (MvPowerSeries.continuous_aeval ha) (hX ▸ ha.hpow i) f
  rw [← toMvPowerSeries_eq_subst] at h
  rw [← congrFun (MvPowerSeries.coe_aeval (R := R) ha) (toMvPowerSeries i f), h,
    congrFun (coe_aeval (hX ▸ ha.hpow i)) f, hX]
section SelfEval
variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
  [IsLinearTopology R R] [T2Space R] [CompleteSpace R]
@[simp]
theorem eval₂_id_toMvPowerSeries {σ : Type*} {a : σ → R} (ha : MvPowerSeries.HasEval a) (i : σ)
    (f : PowerSeries R) :
    MvPowerSeries.eval₂ (RingHom.id R) a (toMvPowerSeries i f) =
      eval₂ (RingHom.id R) (a i) f := by
  simpa using eval₂_toMvPowerSeries (R := R) (T := R) ha i f
end SelfEval
end PowerSeries
end

-- TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
section
namespace IsAdic
variable {R : Type*} [CommRing R] [TopologicalSpace R] {I : Ideal R}
theorem isOpen_pow (hI : IsAdic I) (n : ℕ) : IsOpen ((I ^ n : Ideal R) : Set R) :=
  letI := I.adicTopology
  hI ▸ (I.openAddSubgroup n).isOpen
theorem isClosed_pow (hI : IsAdic I) (n : ℕ) : IsClosed ((I ^ n : Ideal R) : Set R) :=
  have : NonarchimedeanRing R := hI ▸ I.nonarchimedean
  AddSubgroup.isClosed_of_isOpen (I ^ n).toAddSubgroup (hI.isOpen_pow n)
open Filter Topology in
theorem tendsto_zero_of_mem_pow (hI : IsAdic I) {γ : Type*} {l : Filter γ} {g : γ → R} {e : γ → ℕ}
    (hg : ∀ᶠ i in l, g i ∈ I ^ e i) (he : Tendsto e l atTop) : Tendsto g l (𝓝 0) :=
  hI.hasBasis_nhds_zero.tendsto_right_iff.2 fun k _ ↦ by
    filter_upwards [hg, he.eventually_ge_atTop k] with i hi hik
    exact Ideal.pow_le_pow_right hik hi
theorem isTopologicallyNilpotent_of_mem (hI : IsAdic I) {a : R} (ha : a ∈ I) :
    IsTopologicallyNilpotent a :=
  hI.tendsto_zero_of_mem_pow (.of_forall (Ideal.pow_mem_pow ha)) Filter.tendsto_id
theorem isLinearTopology (hI : IsAdic I) : IsLinearTopology R R :=
  hI ▸ I.isLinearTopology
end IsAdic
section InitialTopology
open Filter Topology
namespace Ideal
variable {R : Type*} [CommRing R]
end Ideal
namespace IsAdic
variable {R : Type*} [CommRing R] [TopologicalSpace R] {I : Ideal R}
end IsAdic
end InitialTopology
end

-- TauCeti.Data.Finsupp.Weight
section
namespace Finsupp
theorem prod_pow_eq_pow_degree {σ M : Type*} [CommMonoid M] (t : σ →₀ ℕ) (a : M) :
    (t.prod fun _ n ↦ a ^ n) = a ^ t.degree := by
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, degree_apply]
end Finsupp
namespace Finsupp
variable {σ M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M]
end Finsupp
namespace Finsupp
variable {σ M : Type*}
end Finsupp
namespace Finsupp
end Finsupp
namespace Finsupp
end Finsupp
namespace Finsupp
end Finsupp
namespace Finsupp
end Finsupp
namespace Finsupp
end Finsupp
namespace Finsupp
end Finsupp
end

-- TauCeti.RingTheory.MvPowerSeries.Evaluation
section
namespace MvPowerSeries
open scoped WithPiTopology
@[simp]
theorem eval₂_zero {σ R S : Type*} [CommRing R] [UniformSpace R] [CommRing S] [UniformSpace S]
    (φ : R →+* S) (a : σ → S) : eval₂ φ a (0 : MvPowerSeries σ R) = 0 := by
  simpa using eval₂_coe φ a 0
section Eval
variable {σ : Type*}
variable {R : Type*} [CommRing R] [UniformSpace R] [IsTopologicalSemiring R] [IsUniformAddGroup R]
variable {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [CompleteSpace S]
    [T2Space S]
section LinearTopology
variable [IsTopologicalRing S] [IsLinearTopology S S] {φ : R →+* S} {a : σ → S} {I : Ideal S}
end LinearTopology
section AdicBounds
variable {φ : R →+* S} {a : σ → S} {I : Ideal S}
theorem eval₂_mem_pow (hφ : Continuous φ) (ha : HasEval a) (hI : IsAdic I) {k : ℕ}
    (hmem : ∀ i, a i ∈ I ^ k) (f : MvPowerSeries σ R)
    (hcc : φ (constantCoeff f) ∈ I ^ k) :
    eval₂ φ a f ∈ I ^ k := by
  classical
  have : IsTopologicalRing S := hI ▸ I.nonarchimedean.toIsTopologicalRing
  have := hI.isLinearTopology
  have htot := hasSum_eval₂ hφ ha f
  have hval : ∀ d : σ →₀ ℕ, φ (coeff d f) * d.prod (fun s e ↦ a s ^ e) ∈ I ^ k := by
    intro d
    rcases eq_or_ne d 0 with rfl | hd
    · simpa using hcc
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd
      rw [Finsupp.prod, ← Finset.prod_erase_mul _ _ hi]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
        (Ideal.pow_mem_of_mem _ (hmem i) _
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))))
  have hsum := tsum_mem (hI.isClosed_pow k) hval
  rwa [htot.tsum_eq] at hsum
theorem eval₂_mem_pow_add_mul (hφ : Continuous φ) (ha : HasEval a) (hI : IsAdic I) {j c k : ℕ}
    (hmem : ∀ i, a i ∈ I ^ j) (f : MvPowerSeries σ R)
    (hcoeff : ∀ d : σ →₀ ℕ, φ (coeff d f) ∈ I ^ k)
    (hlow : ∀ d : σ →₀ ℕ, d.degree < c → φ (coeff d f) = 0) :
    eval₂ φ a f ∈ I ^ (k + c * j) := by
  classical
  have : IsTopologicalRing S := hI ▸ I.nonarchimedean.toIsTopologicalRing
  have := hI.isLinearTopology
  have htot := hasSum_eval₂ hφ ha f
  have hval : ∀ d : σ →₀ ℕ, φ (coeff d f) * d.prod (fun s e ↦ a s ^ e) ∈ I ^ (k + c * j) := by
    intro d
    rcases lt_or_ge d.degree c with hlt | hge
    · rw [hlow d hlt, zero_mul]
      exact zero_mem _
    · rw [pow_add]
      apply Ideal.mul_mem_mul (hcoeff d)
      apply Ideal.pow_le_pow_right (Nat.mul_le_mul_right j hge)
      have h : d.prod (fun s e ↦ a s ^ e) ∈ (I ^ j) ^ d.degree := by
        rw [← Finsupp.prod_pow_eq_pow_degree]
        exact Ideal.prod_mem_prod fun s _ ↦ Ideal.pow_mem_pow (hmem s) (d s)
      rwa [← pow_mul, Nat.mul_comm] at h
  have hsum := tsum_mem (hI.isClosed_pow (k + c * j)) hval
  rwa [htot.tsum_eq] at hsum
theorem eval₂_mem_pow_mul (hφ : Continuous φ) (ha : HasEval a) (hI : IsAdic I) {j c : ℕ}
    (hmem : ∀ i, a i ∈ I ^ j) (f : MvPowerSeries σ R)
    (hcoeff : ∀ d : σ →₀ ℕ, d.degree < c → φ (coeff d f) = 0) :
    eval₂ φ a f ∈ I ^ (c * j) := by
  simpa using eval₂_mem_pow_add_mul (k := 0) hφ ha hI hmem f (fun _ ↦ by simp) hcoeff
end AdicBounds
variable [IsTopologicalRing S] [IsLinearTopology S S] {φ : R →+* S} {a : σ → S}
end Eval
section HasEval
variable {σ : Type*} {S : Type*} [CommRing S] [TopologicalSpace S] {a : σ → S} {I : Ideal S}
theorem hasEval_of_finite_of_isTopologicallyNilpotent [Finite σ]
    (h : ∀ i, IsTopologicallyNilpotent (a i)) : HasEval a where
  hpow := h
  tendsto_zero := by simp [Filter.cofinite_eq_bot]
theorem hasEval_of_mem [Finite σ] (hI : IsAdic I) (hmem : ∀ i, a i ∈ I) : HasEval a :=
  hasEval_of_finite_of_isTopologicallyNilpotent fun s ↦ hI.isTopologicallyNilpotent_of_mem (hmem s)
end HasEval
section Surjective
variable {σ : Type*}
variable {R : Type*} [CommRing R] [UniformSpace R] [IsTopologicalSemiring R] [IsUniformAddGroup R]
variable {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [CompleteSpace S]
    [T2Space S]
variable {φ : R →+* S} {a : σ → S} {I : Ideal S}
end Surjective
end MvPowerSeries
end

-- TauCeti.RingTheory.PowerSeries.Evaluation
section
namespace PowerSeries
section AlgHom
variable {A B : Type*} [CommSemiring A] [Semiring B] [Algebra A B]
end AlgHom
section Aeval
variable {R S : Type*} [CommRing R] [CommRing S] [UniformSpace R] [UniformSpace S]
  [IsUniformAddGroup R] [IsTopologicalSemiring R] [IsUniformAddGroup S] [T2Space S]
  [CompleteSpace S] [IsTopologicalRing S] [IsLinearTopology S S] [Algebra R S]
  [ContinuousSMul R S] {a : S}
@[simp]
theorem aeval_X (ha : HasEval a) : aeval ha (X : R⟦X⟧) = a := by
  rw [← Polynomial.coe_X, aeval_coe, Polynomial.aeval_X]
@[simp]
theorem aeval_C (ha : HasEval a) (r : R) : aeval ha (C r) = algebraMap R S r := by
  rw [← Polynomial.coe_C, aeval_coe, Polynomial.aeval_C]
theorem exists_aeval_eq_mul_of_constantCoeff_eq_zero (ha : HasEval a) {f : R⟦X⟧}
    (hf : constantCoeff f = 0) : ∃ c : S, aeval ha f = a * c := by
  obtain ⟨g, rfl⟩ := X_dvd_iff.2 hf
  exact ⟨_, by rw [map_mul, aeval_X]⟩
theorem aeval_mem_of_constantCoeff_eq_zero (ha : HasEval a) {f : R⟦X⟧}
    (hf : constantCoeff f = 0) {I : Ideal S} (haI : a ∈ I) : aeval ha f ∈ I := by
  obtain ⟨c, hc⟩ := exists_aeval_eq_mul_of_constantCoeff_eq_zero ha hf
  exact hc ▸ I.mul_mem_right c haI
theorem isTopologicallyNilpotent_aeval_of_constantCoeff_eq_zero (ha : HasEval a) {f : R⟦X⟧}
    (hf : constantCoeff f = 0) : IsTopologicallyNilpotent (aeval ha f) := by
  obtain ⟨c, hc⟩ := exists_aeval_eq_mul_of_constantCoeff_eq_zero ha hf
  exact hc ▸ IsTopologicallyNilpotent.mul_right ha c
theorem aeval_rescale (ha : HasEval a) (r : R) (hra : HasEval (r • a)) (f : R⟦X⟧) :
    aeval ha (rescale r f) = aeval hra f := by
  refine (hasSum_aeval ha (rescale r f)).unique ?_
  convert hasSum_aeval hra f using 2 with d
  rw [coeff_rescale, smul_pow, smul_smul, mul_comm]
end Aeval
section LinearFactor
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [T2Space A] [CompleteSpace A] [IsLinearTopology A A] {c : A}
end LinearFactor
end PowerSeries
end

-- TauCeti.RingTheory.PowerSeries.SelfConvolution
section
open Finset
namespace PowerSeries
section Convolution
variable {R : Type*} [AddCommMonoid R] [Mul R]
def selfConvTwo (f : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ range (n + 1), f i * f (n - i)
theorem selfConvTwo_def (f : ℕ → R) (n : ℕ) :
    selfConvTwo f n = ∑ i ∈ range (n + 1), f i * f (n - i) := (rfl)
def selfConvThree (f : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ range (n + 1), ∑ j ∈ range (n - i + 1), f i * f j * f (n - i - j)
theorem selfConvThree_def (f : ℕ → R) (n : ℕ) :
    selfConvThree f n = ∑ i ∈ range (n + 1), ∑ j ∈ range (n - i + 1), f i * f j * f (n - i - j) :=
  (rfl)
theorem selfConvTwo_congr_le {f g : ℕ → R} {m : ℕ} (h : ∀ k, k ≤ m → f k = g k) :
    selfConvTwo f m = selfConvTwo g m := by
  rw [selfConvTwo_def, selfConvTwo_def]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [h i (by omega), h _ (by omega)]
theorem selfConvTwo_truncate_of_lt (f : ℕ → R) {k n : ℕ} (h : k < n) :
    selfConvTwo (fun m => if m < n then f m else 0) k = selfConvTwo f k :=
  selfConvTwo_congr_le fun j hj => by simp [show j < n by omega]
end Convolution
section ConvolutionZero
variable {R : Type*} [NonUnitalNonAssocSemiring R]
theorem selfConvTwo_congr {f g : ℕ → R} (hf : f 0 = 0) (hg : g 0 = 0) {n : ℕ}
    (h : ∀ m, m < n → f m = g m) : selfConvTwo f n = selfConvTwo g n := by
  rw [selfConvTwo_def, selfConvTwo_def]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  obtain rfl | rfl | ⟨hi0, hin⟩ : i = 0 ∨ i = n ∨ 0 < i ∧ i < n := by omega
  · simp [hf, hg]
  · simp [hf, hg]
  · rw [h i hin, h _ (by omega)]
theorem selfConvThree_congr {f g : ℕ → R} (hf : f 0 = 0) (hg : g 0 = 0) {n : ℕ}
    (h : ∀ m, m < n → f m = g m) : selfConvThree f n = selfConvThree g n := by
  rw [selfConvThree_def, selfConvThree_def]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  simp only [mem_range] at hi hj
  obtain rfl | rfl | ⟨hi0, hin⟩ : i = 0 ∨ i = n ∨ 0 < i ∧ i < n := by omega
  · simp [hf, hg]
  · simp [hf, hg]
  · rw [h i hin, h j (by omega), h _ (by omega)]
theorem selfConvTwo_truncate (f : ℕ → R) (hf : f 0 = 0) (n : ℕ) :
    selfConvTwo (fun m => if m < n then f m else 0) n = selfConvTwo f n :=
  selfConvTwo_congr (by simp [hf]) hf fun m hm => by simp [hm]
theorem selfConvThree_truncate (f : ℕ → R) (hf : f 0 = 0) (n : ℕ) :
    selfConvThree (fun m => if m < n then f m else 0) n = selfConvThree f n :=
  selfConvThree_congr (by simp [hf]) hf fun m hm => by simp [hm]
theorem selfConvTwo_eq_zero {f : ℕ → R} {d : ℕ} (hf : ∀ k, k < d → f k = 0) {n : ℕ}
    (hn : n < 2 * d) : selfConvTwo f n = 0 := by
  rw [selfConvTwo_def]
  refine sum_eq_zero fun i hi => ?_
  rw [mem_range] at hi
  obtain h | h : i < d ∨ n - i < d := by omega
  · simp [hf i h]
  · simp [hf _ h]
theorem selfConvThree_eq_zero {f : ℕ → R} {d : ℕ} (hf : ∀ k, k < d → f k = 0) {n : ℕ}
    (hn : n < 3 * d) : selfConvThree f n = 0 := by
  rw [selfConvThree_def]
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  simp only [mem_range] at hi hj
  obtain h | h | h : i < d ∨ j < d ∨ n - i - j < d := by omega
  · simp [hf i h]
  · simp [hf j h]
  · simp [hf _ h]
end ConvolutionZero
section Coeff
variable {R : Type*} [Semiring R]
theorem coeff_mul_congr {q v v' : PowerSeries R} (hq : constantCoeff q = 0) {n : ℕ}
    (h : ∀ m, m < n → coeff m v = coeff m v') : coeff n (q * v) = coeff n (q * v') := by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rcases Nat.eq_zero_or_pos p.1 with h1 | h1
  · simp [h1, hq]
  · rw [h p.2 (by omega)]
theorem coeff_pow_two_eq_selfConvTwo (w : PowerSeries R) (n : ℕ) :
    coeff n (w ^ 2) = selfConvTwo (fun k => coeff k w) n := by
  rw [sq, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, selfConvTwo_def]
theorem coeff_pow_three_eq_selfConvThree (w : PowerSeries R) (n : ℕ) :
    coeff n (w ^ 3) = selfConvThree (fun k => coeff k w) n := by
  rw [pow_succ', coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, selfConvThree_def]
  simp [coeff_pow_two_eq_selfConvTwo, selfConvTwo_def, mul_sum, mul_assoc]
end Coeff
end PowerSeries
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.WExpansion
section
namespace WeierstrassCurve
variable {R : Type*} [CommSemiring R]
private def formalWStep (W : WeierstrassCurve R) (n : ℕ) (ih : ∀ m, m < n → R) : R :=
  if n < 3 then 0 else if n = 3 then 1 else
  let w : ℕ → R := fun m => if h : m < n then ih m h else 0
  W.a₁ * w (n - 1) + W.a₂ * w (n - 2) + W.a₃ * PowerSeries.selfConvTwo w n +
    W.a₄ * PowerSeries.selfConvTwo w (n - 1) + W.a₆ * PowerSeries.selfConvThree w n
noncomputable def formalWCoeff (W : WeierstrassCurve R) : ℕ → R :=
  WellFoundedRelation.wf.fix (formalWStep W)
noncomputable def formalW (W : WeierstrassCurve R) : PowerSeries R :=
  PowerSeries.mk (formalWCoeff W)
noncomputable def formalUCoeff (W : WeierstrassCurve R) : ℕ → R :=
  fun n => formalWCoeff W (n + 3)
noncomputable def formalU (W : WeierstrassCurve R) : PowerSeries R :=
  PowerSeries.mk (formalUCoeff W)
variable (W : WeierstrassCurve R)
private theorem formalWCoeff_eq_step (n : ℕ) :
    formalWCoeff W n = formalWStep W n fun m _ => formalWCoeff W m := by
  unfold formalWCoeff
  rw [WellFoundedRelation.wf.fix_eq]
  rfl
@[simp]
theorem formalWCoeff_zero : formalWCoeff W 0 = 0 := by
  rw [formalWCoeff_eq_step]; rfl
@[simp]
theorem formalWCoeff_one : formalWCoeff W 1 = 0 := by
  rw [formalWCoeff_eq_step]; rfl
@[simp]
theorem formalWCoeff_two : formalWCoeff W 2 = 0 := by
  rw [formalWCoeff_eq_step]; rfl
@[simp]
theorem formalWCoeff_three : formalWCoeff W 3 = 1 := by
  rw [formalWCoeff_eq_step]; rfl
theorem formalWCoeff_eq_zero_of_lt {n : ℕ} (hn : n < 3) : formalWCoeff W n = 0 := by
  interval_cases n
  exacts [formalWCoeff_zero W, formalWCoeff_one W, formalWCoeff_two W]
theorem formalWCoeff_recurrence {n : ℕ} (hn : 3 < n) :
    formalWCoeff W n =
      W.a₁ * formalWCoeff W (n - 1) + W.a₂ * formalWCoeff W (n - 2) +
        W.a₃ * PowerSeries.selfConvTwo (formalWCoeff W) n +
        W.a₄ * PowerSeries.selfConvTwo (formalWCoeff W) (n - 1) +
        W.a₆ * PowerSeries.selfConvThree (formalWCoeff W) n := by
  have h1 : ¬ n < 3 := by omega
  have h2 : ¬ n = 3 := by omega
  have h5 : n - 1 < n := by omega
  have h6 : n - 2 < n := by omega
  rw [formalWCoeff_eq_step]
  unfold formalWStep
  dsimp only
  simp only [h1, h2, h5, h6, ite_true, ite_false, dite_eq_ite]
  rw [PowerSeries.selfConvTwo_truncate _ (formalWCoeff_zero W) n,
    PowerSeries.selfConvTwo_truncate_of_lt _ h5,
    PowerSeries.selfConvThree_truncate _ (formalWCoeff_zero W) n]
@[simp]
theorem formalUCoeff_apply (n : ℕ) : formalUCoeff W n = formalWCoeff W (n + 3) := (rfl)
@[simp]
theorem coeff_formalW (n : ℕ) : PowerSeries.coeff n (formalW W) = formalWCoeff W n :=
  PowerSeries.coeff_mk n _
@[simp]
theorem coeff_formalU (n : ℕ) : PowerSeries.coeff n (formalU W) = formalUCoeff W n :=
  PowerSeries.coeff_mk n _
@[simp]
theorem constantCoeff_formalW : PowerSeries.constantCoeff (formalW W) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalW, formalWCoeff_zero]
@[simp]
theorem constantCoeff_formalU : PowerSeries.constantCoeff (formalU W) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalU]
  exact formalWCoeff_three W
theorem formalW_eq_X_pow_mul_formalU : formalW W = PowerSeries.X ^ 3 * formalU W := by
  ext n
  rw [coeff_formalW, PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_formalU, formalUCoeff_apply, Nat.sub_add_cancel h]
  · exact formalWCoeff_eq_zero_of_lt W (by omega)
noncomputable def wEquationRHS {A : Type*} [CommSemiring A] [Algebra R A]
    (W : WeierstrassCurve R) (q v : A) : A :=
  q ^ 3 + algebraMap R A W.a₁ * q * v + algebraMap R A W.a₂ * q ^ 2 * v +
    algebraMap R A W.a₃ * v ^ 2 + algebraMap R A W.a₄ * q * v ^ 2 + algebraMap R A W.a₆ * v ^ 3
theorem wEquationRHS_def {A : Type*} [CommSemiring A] [Algebra R A] (W : WeierstrassCurve R)
    (q v : A) :
    wEquationRHS W q v =
      q ^ 3 + algebraMap R A W.a₁ * q * v + algebraMap R A W.a₂ * q ^ 2 * v +
        algebraMap R A W.a₃ * v ^ 2 + algebraMap R A W.a₄ * q * v ^ 2 +
        algebraMap R A W.a₆ * v ^ 3 :=
  (rfl)
@[simp]
theorem _root_.AlgHom.map_wEquationRHS {A B : Type*} [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (W : WeierstrassCurve R) (q v : A) :
    f (wEquationRHS W q v) = wEquationRHS W (f q) (f v) := by
  simp only [wEquationRHS_def, map_add, map_mul, map_pow, AlgHom.commutes]
@[simp]
theorem algebraMap_wEquationRHS {A B : Type*} [CommSemiring A] [CommSemiring B] [Algebra R A]
    [Algebra R B] [Algebra A B] [IsScalarTower R A B] (q v : A) :
    algebraMap A B (wEquationRHS W q v) =
      wEquationRHS W (algebraMap A B q) (algebraMap A B v) :=
  AlgHom.map_wEquationRHS (IsScalarTower.toAlgHom R A B) W q v
section Equation
variable {O : Type*} [CommRing O] {K : Type*} [Field K] [Algebra O K]
theorem wEquation_of_equation (W : WeierstrassCurve O) {x y : K}
    (hxy : (W.baseChange K).toAffine.Equation x y) :
    -y⁻¹ = wEquationRHS W (-(x / y)) (-y⁻¹) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [wEquationRHS_def]
  rw [WeierstrassCurve.Affine.equation_iff] at hxy
  simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at hxy
  rw [wEquationRHS_def]
  field_simp
  linear_combination -hxy
end Equation
theorem wEquationRHS_powerSeries (W : WeierstrassCurve R) (q v : PowerSeries R) :
    wEquationRHS W q v =
      q ^ 3 + PowerSeries.C W.a₁ * q * v + PowerSeries.C W.a₂ * q ^ 2 * v +
        PowerSeries.C W.a₃ * v ^ 2 + PowerSeries.C W.a₄ * q * v ^ 2 +
        PowerSeries.C W.a₆ * v ^ 3 :=
  (rfl)
private theorem coeff_wEquationRHS (w : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (wEquationRHS W PowerSeries.X w) =
      (if n = 3 then 1 else 0) +
        W.a₁ * (if 1 ≤ n then PowerSeries.coeff (n - 1) w else 0) +
        W.a₂ * (if 2 ≤ n then PowerSeries.coeff (n - 2) w else 0) +
        W.a₃ * PowerSeries.selfConvTwo (fun k => PowerSeries.coeff k w) n +
        W.a₄ * (if 1 ≤ n then
            PowerSeries.selfConvTwo (fun k => PowerSeries.coeff k w) (n - 1)
          else 0) +
        W.a₆ * PowerSeries.selfConvThree (fun k => PowerSeries.coeff k w) n := by
  rw [wEquationRHS_powerSeries]
  
  
  
  have hX1 : ∀ (a : R) (f : PowerSeries R),
      PowerSeries.C a * PowerSeries.X * f = PowerSeries.C a * (PowerSeries.X ^ 1 * f) := by
    intro a f
    rw [pow_one, mul_assoc]
  have hX2 : ∀ (a : R) (f : PowerSeries R),
      PowerSeries.C a * PowerSeries.X ^ 2 * f = PowerSeries.C a * (PowerSeries.X ^ 2 * f) :=
    fun a f => mul_assoc _ _ _
  rw [hX1 W.a₁ w, hX2 W.a₂ w, hX1 W.a₄ (w ^ 2)]
  
  
  
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow]
  simp only [PowerSeries.coeff_pow_two_eq_selfConvTwo,
    PowerSeries.coeff_pow_three_eq_selfConvThree]
theorem formalW_wEquation :
    formalW W =
      wEquationRHS W PowerSeries.X (formalW W) := by
  have hlow : ∀ k, k < 3 → formalWCoeff W k = 0 := fun _ hk => formalWCoeff_eq_zero_of_lt W hk
  have hc2 : ∀ m, m < 6 → PowerSeries.selfConvTwo (formalWCoeff W) m = 0 :=
    fun _ hm => PowerSeries.selfConvTwo_eq_zero hlow hm
  have hc3 : ∀ m, m < 9 → PowerSeries.selfConvThree (formalWCoeff W) m = 0 :=
    fun _ hm => PowerSeries.selfConvThree_eq_zero hlow hm
  ext n
  rw [coeff_wEquationRHS]
  simp only [coeff_formalW]
  rcases lt_trichotomy n 3 with h | h | h
  · interval_cases n <;> simp [hc2, hc3]
  · subst h
    simp [hc2, hc3]
  · have h2 : ¬ n = 3 := by omega
    have h3 : 1 ≤ n := by omega
    have h4 : 2 ≤ n := by omega
    rw [formalWCoeff_recurrence W h]
    simp only [h2, h3, h4, ite_true, ite_false]
    ring
private theorem coeff_wEquationRHS_congr {q v v' : PowerSeries R}
    (hq : PowerSeries.constantCoeff q = 0) (hv : PowerSeries.constantCoeff v = 0)
    (hv' : PowerSeries.constantCoeff v' = 0) {n : ℕ}
    (h : ∀ m, m < n → PowerSeries.coeff m v = PowerSeries.coeff m v') :
    PowerSeries.coeff n (wEquationRHS W q v) = PowerSeries.coeff n (wEquationRHS W q v') := by
  have hv0 : (fun k => PowerSeries.coeff k v) 0 = 0 := by
    simpa using hv
  have hv'0 : (fun k => PowerSeries.coeff k v') 0 = 0 := by
    simpa using hv'
  have hsq : ∀ m, m ≤ n → PowerSeries.coeff m (v ^ 2) = PowerSeries.coeff m (v' ^ 2) := by
    intro m hm
    rw [PowerSeries.coeff_pow_two_eq_selfConvTwo, PowerSeries.coeff_pow_two_eq_selfConvTwo]
    exact PowerSeries.selfConvTwo_congr hv0 hv'0 fun k hk => h k (by omega)
  have hcb : PowerSeries.coeff n (v ^ 3) = PowerSeries.coeff n (v' ^ 3) := by
    rw [PowerSeries.coeff_pow_three_eq_selfConvThree,
      PowerSeries.coeff_pow_three_eq_selfConvThree]
    exact PowerSeries.selfConvThree_congr hv0 hv'0 h
  have hq2 : PowerSeries.constantCoeff (q ^ 2) = 0 := by
    rw [map_pow, hq]
    simp
  rw [wEquationRHS_powerSeries, wEquationRHS_powerSeries]
  simp only [map_add, mul_assoc, PowerSeries.coeff_C_mul]
  rw [PowerSeries.coeff_mul_congr hq h, PowerSeries.coeff_mul_congr hq2 h, hsq n le_rfl,
    PowerSeries.coeff_mul_congr hq fun m hm => hsq m hm.le, hcb]
theorem eq_of_wEquation {q v v' : PowerSeries R} (hq : PowerSeries.constantCoeff q = 0)
    (hv : PowerSeries.constantCoeff v = 0) (hv' : PowerSeries.constantCoeff v' = 0)
    (h : v = wEquationRHS W q v) (h' : v' = wEquationRHS W q v') : v = v' := by
  ext n
  
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hL := congrArg (PowerSeries.coeff n) h
    have hR := congrArg (PowerSeries.coeff n) h'
    rw [hL, hR]
    exact coeff_wEquationRHS_congr W hq hv hv' ih
theorem eq_formalW_of_wEquation (w : PowerSeries R)
    (h0 : PowerSeries.constantCoeff w = 0)
    (hw : w = wEquationRHS W PowerSeries.X w) :
    w = formalW W :=
  eq_of_wEquation W (by simp) h0 (by simp) hw (formalW_wEquation W)
theorem eq_of_wEquation_mvPowerSeries {σ S : Type*} [CommRing S] [Algebra R S]
    {q v v' : MvPowerSeries σ S} (hv : MvPowerSeries.constantCoeff v = 0)
    (hv' : MvPowerSeries.constantCoeff v' = 0) (h : v = wEquationRHS W q v)
    (h' : v' = wEquationRHS W q v') : v = v' := by
  
  have hq : IsNilpotent (MvPowerSeries.constantCoeff q) := by
    refine ⟨3, ?_⟩
    have := congrArg MvPowerSeries.constantCoeff h
    simpa [wEquationRHS_def, hv] using this.symm
  
  set M : MvPowerSeries σ S :=
    algebraMap R (MvPowerSeries σ S) W.a₁ * q + algebraMap R (MvPowerSeries σ S) W.a₂ * (q * q) +
      algebraMap R (MvPowerSeries σ S) W.a₃ * (v + v') +
      algebraMap R (MvPowerSeries σ S) W.a₄ * (q * (v + v')) +
      algebraMap R (MvPowerSeries σ S) W.a₆ * (v * v + v * v' + v' * v') with hM
  have hdiff : (1 - M) * (v - v') = 0 := by
    have := congrArg₂ (· - ·) h h'
    rw [wEquationRHS_def, wEquationRHS_def] at this
    rw [hM]
    linear_combination this
  have hMnil : IsNilpotent (MvPowerSeries.constantCoeff M) := by
    have : MvPowerSeries.constantCoeff M =
        algebraMap R S W.a₁ * MvPowerSeries.constantCoeff q +
          algebraMap R S W.a₂ *
            (MvPowerSeries.constantCoeff q * MvPowerSeries.constantCoeff q) := by
      simp [hM, hv, hv', MvPowerSeries.algebraMap_apply]
    rw [this]
    exact (Commute.all _ _).isNilpotent_add ((Commute.all _ _).isNilpotent_mul_left hq)
      ((Commute.all _ _).isNilpotent_mul_left ((Commute.all _ _).isNilpotent_mul_left hq))
  have hunit : IsUnit (1 - M) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, map_one]
    exact hMnil.isUnit_one_sub
  exact sub_eq_zero.mp (hunit.mul_right_eq_zero.mp hdiff)
section CommRing
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
theorem subst_wEquationRHS {τ S : Type*} [CommRing S] [Algebra R S] {a : MvPowerSeries τ S}
    (ha : PowerSeries.HasSubst a) (q v : PowerSeries R) :
    PowerSeries.subst a (wEquationRHS W q v) =
      wEquationRHS W (PowerSeries.subst a q) (PowerSeries.subst a v) := by
  rw [wEquationRHS_def, wEquationRHS_def, ← PowerSeries.coe_substAlgHom ha]
  simp only [map_add, map_mul, map_pow, AlgHom.commutes]
theorem subst_formalW_wEquation {τ S : Type*} [CommRing S] [Algebra R S] {a : MvPowerSeries τ S}
    (ha : PowerSeries.HasSubst a) :
    PowerSeries.subst a (formalW W) = wEquationRHS W a (PowerSeries.subst a (formalW W)) := by
  conv_lhs => rw [formalW_wEquation W]
  rw [subst_wEquationRHS W ha, PowerSeries.subst_X ha]
theorem eq_subst_formalW_of_wEquation {q v : PowerSeries R}
    (hq : PowerSeries.constantCoeff q = 0) (hv : PowerSeries.constantCoeff v = 0)
    (h : v = wEquationRHS W q v) : v = PowerSeries.subst q (formalW W) := by
  have ha : PowerSeries.HasSubst q := PowerSeries.HasSubst.of_constantCoeff_zero' hq
  refine eq_of_wEquation W hq hv ?_ h (subst_formalW_wEquation W ha)
  exact PowerSeries.constantCoeff_subst_eq_zero hq (formalW W) (constantCoeff_formalW W)
section BaseChange
variable {S : Type*} [CommRing S] (φ : R →+* S)
@[simp]
theorem map_wEquationRHS (q v : PowerSeries R) :
    wEquationRHS (W.map φ) (PowerSeries.map φ q) (PowerSeries.map φ v) =
      PowerSeries.map φ (wEquationRHS W q v) := by
  simp only [wEquationRHS_powerSeries, map_add, map_mul, map_pow, PowerSeries.map_C,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]
@[simp]
theorem map_formalW : formalW (W.map φ) = PowerSeries.map φ (formalW W) := by
  refine (eq_formalW_of_wEquation (W.map φ) _ ?_ ?_).symm
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_formalW, map_zero]
  · conv_lhs => rw [formalW_wEquation W]
    rw [← map_wEquationRHS W φ, PowerSeries.map_X]
end BaseChange
end CommRing
end WeierstrassCurve
end

-- TauCeti.RingTheory.MvPowerSeries.Equiv
section
namespace PowerSeries
variable {σ R : Type*} [CommSemiring R] [DecidableEq σ]
@[simp]
theorem coeff_toMvPowerSeries (i : σ) (w : PowerSeries R) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (w.toMvPowerSeries i) =
      if d = Finsupp.single i (d i) then coeff (d i) w else 0 := by
  rw [toMvPowerSeries_apply]
  split_ifs with h
  · have hd : d = Finsupp.embDomain (⟨fun _ => i, fun _ _ _ => rfl⟩ : Unit ↪ σ)
        (Finsupp.single () (d i)) := by
      rw [Finsupp.embDomain_single]
      exact h
    have h1 := MvPowerSeries.coeff_embDomain_rename
      (⟨fun _ => i, fun _ _ _ => rfl⟩ : Unit ↪ σ) w (Finsupp.single () (d i))
    rw [← hd] at h1
    exact h1
  · refine MvPowerSeries.coeff_rename_eq_zero _ _ fun ⟨y, hy⟩ => h ?_
    rw [← hy, Finsupp.unique_single y, Finsupp.mapDomain_single]
    simp
omit [DecidableEq σ] in
@[simp]
theorem map_toMvPowerSeries {S : Type*} [CommSemiring S] (φ : R →+* S) (i : σ) (w : PowerSeries R) :
    MvPowerSeries.map φ (w.toMvPowerSeries i) = (PowerSeries.map φ w).toMvPowerSeries i := by
  simp only [toMvPowerSeries_apply, PowerSeries.map, ← MvPowerSeries.rename_map]
end PowerSeries
namespace MvPowerSeries
open Finset
section Semiring
variable (R σ τ : Type*) [Semiring R]
variable {R σ τ}
end Semiring
variable {R σ τ : Type*} [CommSemiring R]
end MvPowerSeries
end

-- TauCeti.RingTheory.MvPowerSeries.Inverse
section
variable {σ τ R S : Type*} [Ring R] [Ring S]
namespace MvPowerSeries
theorem map_invOfUnit {F : Type*} [FunLike F (MvPowerSeries σ R) (MvPowerSeries τ S)]
    [MonoidHomClass F (MvPowerSeries σ R) (MvPowerSeries τ S)] (φ : F) {D : MvPowerSeries σ R}
    {u : Rˣ} {v : Sˣ} (hD : constantCoeff D = u) (hD' : constantCoeff (φ D) = v) :
    φ (invOfUnit D u) = invOfUnit (φ D) v :=
  left_inv_eq_right_inv
    (map_mul_eq_one φ (invOfUnit_mul D u hD))
    (mul_invOfUnit (φ D) v hD')
end MvPowerSeries
namespace PowerSeries
theorem map_invOfUnit {F : Type*} [FunLike F (PowerSeries R) (PowerSeries S)]
    [MonoidHomClass F (PowerSeries R) (PowerSeries S)] (φ : F) {D : PowerSeries R}
    {u : Rˣ} {v : Sˣ} (hD : constantCoeff D = u) (hD' : constantCoeff (φ D) = v) :
    φ (invOfUnit D u) = invOfUnit (φ D) v :=
  MvPowerSeries.map_invOfUnit φ hD hD'
end PowerSeries
end

-- TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors
section
namespace MvPowerSeries
open Finsupp nonZeroDivisors
variable {σ R : Type*}
instance [Ring R] [IsDomain R] : IsDomain (MvPowerSeries σ R) :=
  NoZeroDivisors.to_isDomain _
variable (σ) in
theorem isDomain_of_isDomain [Semiring R] [IsDomain (MvPowerSeries σ R)] : IsDomain R :=
  Function.Injective.isDomain (C (σ := σ) (R := R)) C_injective
variable [CommRing R]
theorem X_sub_X_mem_nonZeroDivisors {i j : σ} (hij : i ≠ j) :
    X i - X j ∈ (MvPowerSeries σ R)⁰ := by
  classical
  have main : ∀ f : MvPowerSeries σ R, f * (X i - X j) = 0 → f = 0 := by
    intro f hf
    suffices H : ∀ n (d : σ →₀ ℕ), d j = n → coeff d f = 0 by
      ext d
      simpa using H (d j) d rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro d hd
      have hji : single j 1 ≤ d + single i 1 ↔ d j ≠ 0 := by
        simp [Finsupp.single_le_iff, Finsupp.single_eq_of_ne (Ne.symm hij), Nat.one_le_iff_ne_zero]
      have key := congr(coeff (d + single i 1) $hf)
      rw [mul_sub, map_sub, X, X, coeff_mul_monomial, coeff_mul_monomial, map_zero] at key
      simp only [le_add_self, ite_true, add_tsub_cancel_right, mul_one] at key
      rcases Nat.eq_zero_or_pos n with hn | hn
      · have hcond : ¬ single j 1 ≤ d + single i 1 := by simp [hji, hd, hn]
        simpa [hcond] using key
      · have hcond : single j 1 ≤ d + single i 1 := hji.mpr (by omega)
        simp only [hcond, ite_true, sub_eq_zero] at key
        refine key.trans (ih (n - 1) (by omega) _ ?_)
        simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hij), hd]
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun x hx ↦ main x (by rwa [mul_comm]), main⟩
end MvPowerSeries
end

-- TauCeti.RingTheory.MvPowerSeries.Derivative
section
namespace MvPowerSeries
open Finsupp
variable {σ R : Type*}
variable [CommSemiring R] [IsAddTorsionFree R]
end MvPowerSeries
namespace MvPowerSeries
open Finsupp
variable {σ R : Type*} [CommRing R] [IsAddTorsionFree R]
end MvPowerSeries
namespace MvPowerSeries
variable {σ τ R : Type*}
namespace WithPiTopology
theorem continuous_pderiv [CommSemiring R] [TopologicalSpace R] [SeparatelyContinuousMul R]
    (i : σ) : Continuous (pderiv (R := R) i : MvPowerSeries σ R → MvPowerSeries σ R) :=
  
  continuous_pi fun n ↦ by
    simpa only [← coeff_apply, coeff_pderiv] using (continuous_coeff R _).mul_const _
end WithPiTopology
open WithPiTopology in
theorem pderiv_subst [CommRing R] [Fintype σ] {a : σ → MvPowerSeries τ R} (ha : HasSubst a)
    (f : MvPowerSeries σ R) (i : τ) :
    pderiv R i (subst a f) = ∑ j, subst a (pderiv R j f) * pderiv R i (a j) := by
  classical
  let : UniformSpace R := ⊥
  have : DiscreteUniformity R := ⟨rfl⟩
  revert f
  rw [← funext_iff]
  
  refine Continuous.ext_on denseRange_toMvPowerSeries
    ((continuous_pderiv i).comp (continuous_subst ha))
    (continuous_finsetSum _ fun j _ ↦
      ((continuous_subst ha).comp (continuous_pderiv j)).mul continuous_const) ?_
  have h0 : subst a (0 : MvPowerSeries σ R) = 0 := by rw [← coe_substAlgHom ha, map_zero]
  have h1 : subst a (1 : MvPowerSeries σ R) = 1 := by rw [← coe_substAlgHom ha, map_one]
  rintro _ ⟨p, rfl⟩
  induction p using MvPolynomial.induction_on with
  | C r => simp [h0]
  | add p q hp hq =>
    simp only [MvPolynomial.coe_add, map_add, subst_add ha] at hp hq ⊢
    simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X, subst_mul ha, subst_X ha,
      Derivation.leibniz, smul_eq_mul, subst_add ha] at hp ⊢
    simp [hp, pderiv_X, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
      Pi.single_apply, apply_ite (subst a), h0, h1]
end MvPowerSeries
namespace PowerSeries
end PowerSeries
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Chord
section
namespace WeierstrassCurve
open MvPowerSeries
section CommSemiring
variable {R : Type*} [CommSemiring R] (W : WeierstrassCurve R)
noncomputable def formalSlope : MvPowerSeries (Unit ⊕ Unit) R :=
  fun d => PowerSeries.coeff (d (Sum.inl ()) + d (Sum.inr ()) + 1) (formalW W)
@[simp]
theorem coeff_formalSlope (d : Unit ⊕ Unit →₀ ℕ) :
    coeff d (formalSlope W) =
      PowerSeries.coeff (d (Sum.inl ()) + d (Sum.inr ()) + 1) (formalW W) :=
  (rfl)
@[simp]
theorem constantCoeff_formalSlope : constantCoeff (formalSlope W) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_formalSlope]
  simp
theorem rename_swap_formalSlope : rename Sum.swap (formalSlope W) = formalSlope W := by
  ext d
  obtain ⟨d, rfl⟩ := (Finsupp.equivCongrLeft (Equiv.sumComm Unit Unit)).surjective d
  rw [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_eq_mapDomain,
    ← Equiv.coe_toEmbedding, ← Finsupp.embDomain_eq_mapDomain]
  calc
    _ = coeff d (formalSlope W) := by
      simpa only [Equiv.coe_toEmbedding, Equiv.sumComm_apply] using
        coeff_embDomain_rename (Equiv.sumComm Unit Unit).toEmbedding (formalSlope W) d
    _ = _ := by
      rw [coeff_formalSlope, coeff_formalSlope, Finsupp.embDomain_eq_mapDomain,
        Equiv.coe_toEmbedding, Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply]
      simp [add_comm]
theorem formalSlope_mul_X_add :
    formalSlope W * X (Sum.inr ()) + (formalW W).toMvPowerSeries (Sum.inl ()) =
      formalSlope W * X (Sum.inl ()) + (formalW W).toMvPowerSeries (Sum.inr ()) := by
  ext d
  simp only [map_add, X_def, coeff_mul_monomial, PowerSeries.coeff_toMvPowerSeries,
    mul_one, Finsupp.single_le_iff, coeff_formalSlope]
  simp only [Finsupp.ext_iff, Sum.forall, Unique.forall_iff,
    Finsupp.tsub_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte, and_true, true_and]
  split_ifs <;> simp_all
  congr 1
  omega
@[simp]
theorem constantCoeff_formalThirdRootDenom :
    constantCoeff (1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 +
      C W.a₆ * formalSlope W ^ 3) = 1 := by
  simp
end CommSemiring
section CommRing
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
noncomputable def formalIntercept : MvPowerSeries (Unit ⊕ Unit) R :=
  (formalW W).toMvPowerSeries (Sum.inl ()) - formalSlope W * X (Sum.inl ())
theorem formalIntercept_def :
    formalIntercept W =
      (formalW W).toMvPowerSeries (Sum.inl ()) - formalSlope W * X (Sum.inl ()) :=
  (rfl)
theorem formalIntercept_eq_inr :
    formalIntercept W =
      (formalW W).toMvPowerSeries (Sum.inr ()) - formalSlope W * X (Sum.inr ()) := by
  have h := formalSlope_mul_X_add W
  rw [formalIntercept_def]
  linear_combination h
@[simp]
theorem constantCoeff_formalIntercept : constantCoeff (formalIntercept W) = 0 := by
  
  
  have hW : constantCoeff (formalW W) = 0 := constantCoeff_formalW W
  rw [formalIntercept_def]
  simp [PowerSeries.toMvPowerSeries_apply, constantCoeff_rename, hW]
theorem rename_swap_formalIntercept :
    rename Sum.swap (formalIntercept W) = formalIntercept W := by
  rw [formalIntercept_def, map_sub, map_mul, rename_swap_formalSlope,
    MvPowerSeries.rename_toMvPowerSeries, rename_X]
  exact (formalIntercept_eq_inr W).symm
noncomputable def formalThirdRoot : MvPowerSeries (Unit ⊕ Unit) R :=
  -X (Sum.inl ()) - X (Sum.inr ()) -
    (C W.a₁ * formalSlope W + C W.a₂ * formalIntercept W + C W.a₃ * formalSlope W ^ 2 +
        2 * C W.a₄ * formalSlope W * formalIntercept W +
        3 * C W.a₆ * formalSlope W ^ 2 * formalIntercept W) *
      invOfUnit (1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 +
        C W.a₆ * formalSlope W ^ 3) 1
theorem formalThirdRoot_def :
    formalThirdRoot W =
      -X (Sum.inl ()) - X (Sum.inr ()) -
        (C W.a₁ * formalSlope W + C W.a₂ * formalIntercept W + C W.a₃ * formalSlope W ^ 2 +
            2 * C W.a₄ * formalSlope W * formalIntercept W +
            3 * C W.a₆ * formalSlope W ^ 2 * formalIntercept W) *
          invOfUnit (1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 +
            C W.a₆ * formalSlope W ^ 3) 1 :=
  (rfl)
@[simp]
theorem constantCoeff_formalThirdRoot : constantCoeff (formalThirdRoot W) = 0 := by
  rw [formalThirdRoot_def]
  simp
theorem rename_swap_formalThirdRoot :
    rename Sum.swap (formalThirdRoot W) = formalThirdRoot W := by
  have hD := constantCoeff_formalThirdRootDenom W
  have hD' : constantCoeff (rename Sum.swap (1 + C W.a₂ * formalSlope W +
      C W.a₄ * formalSlope W ^ 2 + C W.a₆ * formalSlope W ^ 3)) = 1 := by
    rw [constantCoeff_rename]; exact hD
  rw [formalThirdRoot_def]
  simp only [map_sub, map_neg, map_add, map_mul, map_pow, map_one, map_ofNat, rename_X,
    rename_C, rename_swap_formalSlope, rename_swap_formalIntercept,
    MvPowerSeries.map_invOfUnit (u := 1) (v := 1) (rename Sum.swap) hD hD']
  simp only [show Sum.swap (Sum.inl () : Unit ⊕ Unit) = Sum.inr () from rfl,
    show Sum.swap (Sum.inr () : Unit ⊕ Unit) = Sum.inl () from rfl]
  ring
theorem hasSubst_formalThirdRoot :
    HasSubst (fun _ : Unit ↦ formalThirdRoot W) :=
  hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_formalThirdRoot W
private theorem line_at_thirdRoot :
    formalSlope W * formalThirdRoot W + formalIntercept W =
      wEquationRHS W (formalThirdRoot W)
        (formalSlope W * formalThirdRoot W + formalIntercept W) := by
  
  
  have hline : ∀ i : Unit ⊕ Unit,
      (formalW W).toMvPowerSeries i =
        wEquationRHS W (X i) ((formalW W).toMvPowerSeries i) := by
    intro i
    rw [PowerSeries.toMvPowerSeries_eq_subst]
    exact subst_formalW_wEquation W (PowerSeries.HasSubst.X i)
  
  
  
  
  have hchord : ∀ i : Unit ⊕ Unit,
      formalSlope W * X i + formalIntercept W = (formalW W).toMvPowerSeries i := by
    rintro (⟨⟩ | ⟨⟩)
    · rw [formalIntercept_def]; ring
    · rw [formalIntercept_eq_inr]; ring
  have hC : ∀ i : Unit ⊕ Unit, formalSlope W * X i + formalIntercept W =
      wEquationRHS W (X i) (formalSlope W * X i + formalIntercept W) := fun i =>
    (hchord i).trans ((hline i).trans (by rw [hchord i]))
  have hC1 := hC (Sum.inl ())
  have hC2 := hC (Sum.inr ())
  have hAd : (1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 +
      C W.a₆ * formalSlope W ^ 3) *
      invOfUnit (1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 +
        C W.a₆ * formalSlope W ^ 3) 1 = 1 :=
    mul_invOfUnit _ 1 (by simp)
  simp only [wEquationRHS_def, ← c_eq_algebraMap] at hC1 hC2 ⊢
  rw [formalThirdRoot_def]
  set Λ := formalSlope W
  set N := formalIntercept W
  set t₁ := (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit) R) with ht₁
  set t₂ := (X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) R) with ht₂
  set d := invOfUnit (1 + C W.a₂ * Λ + C W.a₄ * Λ ^ 2 + C W.a₆ * Λ ^ 3) 1
  
  
  have hsub : (t₁ - t₂) * (-(1 + C W.a₂ * Λ + C W.a₄ * Λ ^ 2 + C W.a₆ * Λ ^ 3) *
      (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) -
      (C W.a₁ * Λ + C W.a₂ * N + C W.a₃ * Λ ^ 2 + 2 * C W.a₄ * Λ * N +
        3 * C W.a₆ * Λ ^ 2 * N) * (t₁ + t₂) +
      (Λ - (C W.a₁ * N + 2 * C W.a₃ * Λ * N + C W.a₄ * N ^ 2 +
        3 * C W.a₆ * Λ * N ^ 2))) = 0 := by
    linear_combination hC1 - hC2
  have hreg : ∀ x : MvPowerSeries (Unit ⊕ Unit) R, (t₁ - t₂) * x = 0 → x = 0 := by
    rw [ht₁, ht₂]
    exact (X_sub_X_mem_nonZeroDivisors (by simp)).1
  have hE1 := hreg _ hsub
  clear_value Λ N t₁ t₂ d
  set B := C W.a₁ * Λ + C W.a₂ * N + C W.a₃ * Λ ^ 2 + 2 * C W.a₄ * Λ * N +
    3 * C W.a₆ * Λ ^ 2 * N with hB
  set T := -t₁ - t₂ - B * d with hT
  clear_value B T
  linear_combination hC1 + (T - t₁) * hE1 + ((T - t₁) * (T - t₂) * B) * hAd -
    ((T - t₁) * (T - t₂) * (1 + C W.a₂ * Λ + C W.a₄ * Λ ^ 2 + C W.a₆ * Λ ^ 3)) * hT +
    (T ^ 2 - t₁ ^ 2) * hB
@[simp]
theorem subst_formalThirdRoot_formalW :
    subst (fun _ : Unit ↦ formalThirdRoot W) (formalW W) =
      formalSlope W * formalThirdRoot W + formalIntercept W := by
  refine eq_of_wEquation_mvPowerSeries W ?_ ?_ ?_ (line_at_thirdRoot W)
  · exact constantCoeff_subst_eq_zero (hasSubst_formalThirdRoot W)
      (fun _ ↦ constantCoeff_formalThirdRoot W) (constantCoeff_formalW W)
  · simp
  · exact subst_formalW_wEquation W (PowerSeries.HasSubst.of_constantCoeff_zero
      (constantCoeff_formalThirdRoot W))
section BaseChange
variable {S : Type*} [CommRing S] (φ : R →+* S)
@[simp]
theorem map_formalSlope :
    formalSlope (W.map φ) = MvPowerSeries.map φ (formalSlope W) := by
  ext d
  rw [MvPowerSeries.coeff_map, coeff_formalSlope, coeff_formalSlope, map_formalW W φ,
    PowerSeries.coeff_map]
@[simp]
theorem map_formalIntercept :
    formalIntercept (W.map φ) = MvPowerSeries.map φ (formalIntercept W) := by
  rw [formalIntercept_def, formalIntercept_def, map_sub, map_mul, MvPowerSeries.map_X,
    map_formalSlope W φ, map_formalW W φ, PowerSeries.map_toMvPowerSeries]
@[simp]
theorem map_formalThirdRoot :
    formalThirdRoot (W.map φ) = MvPowerSeries.map φ (formalThirdRoot W) := by
  have hinv := MvPowerSeries.map_invOfUnit (σ := Unit ⊕ Unit) (τ := Unit ⊕ Unit)
    (MvPowerSeries.map φ)
    (D := 1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 + C W.a₆ * formalSlope W ^ 3)
    (u := 1) (v := 1) (constantCoeff_formalThirdRootDenom W)
    (by rw [MvPowerSeries.constantCoeff_map, constantCoeff_formalThirdRootDenom]; simp)
  rw [formalThirdRoot_def, formalThirdRoot_def]
  simp only [map_sub, map_neg, map_add, map_one, map_mul, map_pow, map_ofNat,
    MvPowerSeries.map_X, MvPowerSeries.map_C, map_formalSlope W φ, map_formalIntercept W φ,
    hinv, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]
end BaseChange
end CommRing
end WeierstrassCurve
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Inverse
section
namespace WeierstrassCurve
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
noncomputable def formalInverseDenom : PowerSeries R :=
  1 - PowerSeries.C W.a₁ * PowerSeries.X - PowerSeries.C W.a₃ * formalW W
theorem formalInverseDenom_def :
    formalInverseDenom W =
      1 - PowerSeries.C W.a₁ * PowerSeries.X - PowerSeries.C W.a₃ * formalW W :=
  (rfl)
@[simp]
theorem constantCoeff_formalInverseDenom :
    PowerSeries.constantCoeff (formalInverseDenom W) = 1 := by
  rw [formalInverseDenom_def]
  simp
theorem mul_invOfUnit_formalInverseDenom :
    formalInverseDenom W * PowerSeries.invOfUnit (formalInverseDenom W) 1 = 1 :=
  PowerSeries.mul_invOfUnit _ _ (by simp)
theorem isUnit_formalInverseDenom : IsUnit (formalInverseDenom W) :=
  IsUnit.of_mul_eq_one _ (mul_invOfUnit_formalInverseDenom W)
noncomputable def formalInverse : PowerSeries R :=
  -(PowerSeries.X * PowerSeries.invOfUnit (formalInverseDenom W) 1)
theorem formalInverse_def :
    formalInverse W = -(PowerSeries.X * PowerSeries.invOfUnit (formalInverseDenom W) 1) :=
  (rfl)
@[simp]
theorem constantCoeff_formalInverse : PowerSeries.constantCoeff (formalInverse W) = 0 := by
  rw [formalInverse_def]
  simp
theorem hasSubst_formalInverse : PowerSeries.HasSubst (formalInverse W) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_formalInverse W)
theorem subst_formalInverse_formalW :
    PowerSeries.subst (formalInverse W) (formalW W) =
      -(formalW W * PowerSeries.invOfUnit (formalInverseDenom W) 1) := by
  have hu := mul_invOfUnit_formalInverseDenom W
  have hw := formalW_wEquation W
  refine (eq_subst_formalW_of_wEquation W (constantCoeff_formalInverse W) ?_ ?_).symm
  · simp
  · refine ((isUnit_formalInverseDenom W).pow 3).mul_left_cancel ?_
    rw [wEquationRHS_powerSeries, formalInverse_def, formalInverseDenom_def] at *
    grind
theorem subst_formalInverse_formalInverseDenom :
    PowerSeries.subst (formalInverse W) (formalInverseDenom W) =
      PowerSeries.invOfUnit (formalInverseDenom W) 1 := by
  have hu := mul_invOfUnit_formalInverseDenom W
  refine (isUnit_formalInverseDenom W).mul_left_cancel ?_
  rw [mul_invOfUnit_formalInverseDenom W, formalInverseDenom_def,
    ← PowerSeries.coe_substAlgHom (hasSubst_formalInverse W)]
  
  
  simp only [map_sub, map_mul, map_one, PowerSeries.coe_substAlgHom,
    PowerSeries.substAlgHom_X, PowerSeries.subst_C, ← PowerSeries.C_apply,
    subst_formalInverse_formalW W]
  rw [formalInverse_def, formalInverseDenom_def] at *
  grind
theorem subst_formalInverse_self :
    PowerSeries.subst (formalInverse W) (formalInverse W) = PowerSeries.X := by
  have hu := mul_invOfUnit_formalInverseDenom W
  have hinv := PowerSeries.map_invOfUnit
    (PowerSeries.substAlgHom (hasSubst_formalInverse W)) (D := formalInverseDenom W)
    (u := 1) (v := 1) (constantCoeff_formalInverseDenom W)
    (by rw [PowerSeries.coe_substAlgHom, subst_formalInverse_formalInverseDenom W]
        exact PowerSeries.constantCoeff_invOfUnit _ _)
  rw [PowerSeries.coe_substAlgHom] at hinv
  have hdouble : PowerSeries.invOfUnit (PowerSeries.invOfUnit (formalInverseDenom W) 1) 1 =
      formalInverseDenom W := by
    exact (left_inv_eq_right_inv hu
      (PowerSeries.mul_invOfUnit _ 1 (by simp))).symm
  have hexp : PowerSeries.subst (formalInverse W) (formalInverse W) =
      -(formalInverse W * PowerSeries.subst (formalInverse W)
        (PowerSeries.invOfUnit (formalInverseDenom W) 1)) := by
    have h : PowerSeries.subst (formalInverse W) (formalInverse W) =
        PowerSeries.subst (formalInverse W)
          (-(PowerSeries.X * PowerSeries.invOfUnit (formalInverseDenom W) 1)) := by
      rw [← formalInverse_def]
    rw [h, ← PowerSeries.coe_substAlgHom (hasSubst_formalInverse W), map_neg, map_mul,
      PowerSeries.substAlgHom_X (hasSubst_formalInverse W)]
  rw [hexp, hinv, subst_formalInverse_formalInverseDenom W, hdouble, formalInverse_def]
  linear_combination (PowerSeries.X : PowerSeries R) * hu
section BaseChange
variable {S : Type*} [CommRing S] (φ : R →+* S)
@[simp]
theorem map_formalInverseDenom :
    formalInverseDenom (W.map φ) = PowerSeries.map φ (formalInverseDenom W) := by
  simp only [formalInverseDenom_def, map_sub, map_one, map_mul, PowerSeries.map_C,
    PowerSeries.map_X, map_formalW W φ, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]
@[simp]
theorem map_formalInverse :
    formalInverse (W.map φ) = PowerSeries.map φ (formalInverse W) := by
  have hinv := PowerSeries.map_invOfUnit (PowerSeries.map φ) (D := formalInverseDenom W)
    (u := 1) (v := 1) (constantCoeff_formalInverseDenom W)
    (by rw [show (PowerSeries.map φ (formalInverseDenom W) : PowerSeries S) =
          formalInverseDenom (W.map φ) from (map_formalInverseDenom W φ).symm]
        exact constantCoeff_formalInverseDenom (W.map φ))
  rw [formalInverse_def, formalInverse_def, map_neg, map_mul, PowerSeries.map_X, hinv,
    map_formalInverseDenom W φ]
end BaseChange
end WeierstrassCurve
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Series
section
namespace WeierstrassCurve
open MvPowerSeries
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
noncomputable def formalAdd : MvPowerSeries (Unit ⊕ Unit) R :=
  subst (fun _ : Unit ↦ formalThirdRoot W) (formalInverse W)
theorem formalAdd_def :
    formalAdd W = subst (fun _ : Unit ↦ formalThirdRoot W) (formalInverse W) :=
  (rfl)
@[simp]
theorem constantCoeff_formalAdd : constantCoeff (formalAdd W) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_formalThirdRoot W)
    (fun _ ↦ constantCoeff_formalThirdRoot W) (constantCoeff_formalInverse W)
@[simp]
theorem rename_swap_formalAdd : rename Sum.swap (formalAdd W) = formalAdd W := by
  rw [formalAdd_def, rename_eq_subst,
    subst_comp_subst_apply (hasSubst_formalThirdRoot W) (HasSubst.X_comp _)]
  congr 1
  funext u
  rw [← rename_eq_subst, rename_swap_formalThirdRoot W]
section BaseChange
variable {S : Type*} [CommRing S] (φ : R →+* S)
@[simp]
theorem map_formalAdd :
    formalAdd (W.map φ) = MvPowerSeries.map φ (formalAdd W) := by
  rw [formalAdd_def, formalAdd_def, MvPowerSeries.map_subst (hasSubst_formalThirdRoot W)]
  congr 1
  · funext _
    exact map_formalThirdRoot W φ
  · exact map_formalInverse W φ
end BaseChange
end WeierstrassCurve
end

-- TauCeti.Data.Fin.Sum
section
namespace Function.Embedding
end Function.Embedding
namespace TauCeti
def unitSumUnitEquivFinTwo : (Unit ⊕ Unit) ≃ Fin 2 :=
  (Equiv.sumCongr finOneEquiv.symm finOneEquiv.symm).trans finSumFinEquiv
@[simp]
theorem unitSumUnitEquivFinTwo_inl : unitSumUnitEquivFinTwo (Sum.inl ()) = 0 := by decide
@[simp]
theorem unitSumUnitEquivFinTwo_inr : unitSumUnitEquivFinTwo (Sum.inr ()) = 1 := by decide
def unitSumUnitSumUnitEquivFinThree : (Unit ⊕ Unit ⊕ Unit) ≃ Fin 3 :=
  (Equiv.sumCongr finOneEquiv.symm unitSumUnitEquivFinTwo).trans finSumFinEquiv
@[simp]
theorem unitSumUnitSumUnitEquivFinThree_inl :
    unitSumUnitSumUnitEquivFinThree (Sum.inl ()) = 0 := by decide
@[simp]
theorem unitSumUnitSumUnitEquivFinThree_inr_inl :
    unitSumUnitSumUnitEquivFinThree (Sum.inr (Sum.inl ())) = 1 := by decide
@[simp]
theorem unitSumUnitSumUnitEquivFinThree_inr_inr :
    unitSumUnitSumUnitEquivFinThree (Sum.inr (Sum.inr ())) = 2 := by decide
end TauCeti
end

-- TauCeti.RingTheory.MvPowerSeries.Rename
section
namespace MvPowerSeries
open Filter Finsupp TauCeti
variable {σ τ υ R : Type*}
section CommSemiring
variable [CommSemiring R]
@[simp]
theorem coeff_single_rename (e : σ ↪ τ) (p : MvPowerSeries σ R) (i : σ) (n : ℕ) :
    coeff (single (e i) n) (rename e p) = coeff (single i n) p := by
  rw [← embDomain_single, coeff_embDomain_rename]
section Disjoint
variable {σ₁ σ₂ : Type*} {e₁ : σ₁ ↪ τ} {e₂ : σ₂ ↪ τ} {a : MvPowerSeries σ₁ R}
  {b : MvPowerSeries σ₂ R}
end Disjoint
end CommSemiring
section CommRing
variable [CommRing R]
private theorem rename_unitSumUnitEquivFinTwo_assoc_left_family
    (p : MvPowerSeries (Unit ⊕ Unit) R) :
    (![subst (![X 0, X 1] ∘ unitSumUnitEquivFinTwo) p, X 2] ∘
        unitSumUnitEquivFinTwo) =
      (fun s ↦ subst (X (R := R) ∘ unitSumUnitSumUnitEquivFinThree)
        (pairSubstitution (subst
            (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R)
              (X (Sum.inr (Sum.inl ())))) p) (X (Sum.inr (Sum.inr ()))) s)) := by
  have h₀₁ : HasSubst
      (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R)
        (X (Sum.inr (Sum.inl ())))) := hasSubst_pair (by simp) (by simp)
  have hrename : HasSubst
      (X (R := R) ∘ unitSumUnitSumUnitEquivFinThree) := HasSubst.X_comp _
  funext s
  rcases s with u | u <;> cases u
  · simp only [Function.comp_apply, unitSumUnitEquivFinTwo_inl, Matrix.cons_val_zero,
      Sum.elim_inl]
    rw [subst_comp_subst_apply h₀₁ hrename]
    congr 1
    funext t
    rcases t with v | v <;> cases v
    · simp [subst_X hrename]
    · simp [subst_X hrename]
  · simp [subst_X hrename]
private theorem rename_unitSumUnitEquivFinTwo_assoc_right_family
    (p : MvPowerSeries (Unit ⊕ Unit) R) :
    (![X 0, subst (![X 1, X 2] ∘ unitSumUnitEquivFinTwo) p] ∘
        unitSumUnitEquivFinTwo) =
      (fun s ↦ subst (X (R := R) ∘ unitSumUnitSumUnitEquivFinThree)
        (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) (subst
            (pairSubstitution (X (Sum.inr (Sum.inl ()))) (X (Sum.inr (Sum.inr ())))) p) s)) := by
  have h₁₂ : HasSubst
      (pairSubstitution (X (Sum.inr (Sum.inl ())) :
        MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) (X (Sum.inr (Sum.inr ())))) :=
    hasSubst_pair (by simp) (by simp)
  have hrename : HasSubst
      (X (R := R) ∘ unitSumUnitSumUnitEquivFinThree) := HasSubst.X_comp _
  funext s
  rcases s with u | u <;> cases u
  · simp [subst_X hrename]
  · simp only [Function.comp_apply, unitSumUnitEquivFinTwo_inr, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Sum.elim_inr]
    rw [subst_comp_subst_apply h₁₂ hrename]
    congr 1
    funext t
    rcases t with v | v <;> cases v
    · simp [subst_X hrename]
    · simp [subst_X hrename]
theorem subst_rename (e : σ → τ) [TendstoCofinite e] (p : MvPowerSeries σ R)
    {g : τ → MvPowerSeries υ R} (hg : HasSubst g) :
    (rename e p).subst g = p.subst (g ∘ e) := by
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hg]
  simp [subst_X hg, Function.comp_def]
theorem rename_unitSumUnitEquivFinTwo_assoc (p : MvPowerSeries (Unit ⊕ Unit) R)
    (hp : constantCoeff p = 0)
    (hassoc :
      subst (pairSubstitution
          (subst (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R)
            (X (Sum.inr (Sum.inl ())))) p)
          (X (Sum.inr (Sum.inr ())))) p =
        subst (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R)
          (subst (pairSubstitution (X (Sum.inr (Sum.inl ())))
            (X (Sum.inr (Sum.inr ())))) p)) p) :
    subst ![subst ![(X 0 : MvPowerSeries (Fin 3) R), X 1]
        (rename unitSumUnitEquivFinTwo p), X 2]
        (rename unitSumUnitEquivFinTwo p) =
      subst ![(X 0 : MvPowerSeries (Fin 3) R),
        subst ![X 1, X 2] (rename unitSumUnitEquivFinTwo p)]
        (rename unitSumUnitEquivFinTwo p) := by
  have hzero : constantCoeff (rename unitSumUnitEquivFinTwo p) = 0 := by simp [hp]
  obtain hleft := HasSubst.cons_subst_zero_left (0 : Fin 3) 1 2 hzero
  obtain hright := HasSubst.cons_subst_zero_right (0 : Fin 3) 1 2 hzero
  rw [subst_rename unitSumUnitEquivFinTwo _ hleft,
    subst_rename unitSumUnitEquivFinTwo _ hright]
  rw [subst_rename unitSumUnitEquivFinTwo _ HasSubst.X_X,
    subst_rename unitSumUnitEquivFinTwo _ HasSubst.X_X]
  have h₀₁ : HasSubst
      (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R)
        (X (Sum.inr (Sum.inl ())))) := hasSubst_pair (by simp) (by simp)
  have h₁₂ : HasSubst
      (pairSubstitution (X (Sum.inr (Sum.inl ())) :
        MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) (X (Sum.inr (Sum.inr ())))) :=
    hasSubst_pair (by simp) (by simp)
  have hz₀₁ : constantCoeff (subst
      (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R)
        (X (Sum.inr (Sum.inl ())))) p) = 0 :=
    constantCoeff_subst_eq_zero h₀₁ (by rintro (u | u) <;> simp) hp
  have hz₁₂ : constantCoeff (subst
      (pairSubstitution (X (Sum.inr (Sum.inl ())) :
        MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) (X (Sum.inr (Sum.inr ())))) p) = 0 :=
    constantCoeff_subst_eq_zero h₁₂ (by rintro (u | u) <;> simp) hp
  have hsourceLeft : HasSubst
      (pairSubstitution (subst
          (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R)
            (X (Sum.inr (Sum.inl ())))) p) (X (Sum.inr (Sum.inr ())))) :=
              hasSubst_pair hz₀₁ (by simp)
  have hsourceRight : HasSubst
      (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) (subst
          (pairSubstitution (X (Sum.inr (Sum.inl ()))) (X (Sum.inr (Sum.inr ())))) p)) :=
            hasSubst_pair (by simp) hz₁₂
  have hrename : HasSubst
      (X (R := R) ∘ unitSumUnitSumUnitEquivFinThree) := HasSubst.X_comp _
  have h := congrArg (rename unitSumUnitSumUnitEquivFinThree) hassoc
  simp only [rename_eq_subst] at h
  rw [subst_comp_subst_apply hsourceLeft hrename,
    subst_comp_subst_apply hsourceRight hrename] at h
  rw [rename_unitSumUnitEquivFinTwo_assoc_left_family p,
    rename_unitSumUnitEquivFinTwo_assoc_right_family p]
  exact h
end CommRing
section Eval
open WithPiTopology
variable [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalSemiring R]
variable {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
  [IsLinearTopology S S] [T2Space S] [CompleteSpace S] [Algebra R S] [ContinuousSMul R S]
theorem aeval_rename (e : σ → τ) [TendstoCofinite e] {a : τ → S} {b : σ → S} (ha : HasEval a)
    (hab : ∀ s, b s = a (e s)) (p : MvPowerSeries σ R) :
    aeval ha (rename e p) = eval₂ (algebraMap R S) b p := by
  have hb : HasEval b := by
    rw [show b = a ∘ e from funext hab]
    exact ⟨fun s ↦ ha.hpow (e s), ha.tendsto_zero.comp (TendstoCofinite.tendsto_cofinite e)⟩
  have hfam : (fun s ↦ (aeval ha) ((X ∘ e) s : MvPowerSeries τ R)) = b := by
    funext s
    rw [coe_aeval, Function.comp_apply, eval₂_X, hab]
  have hb' : HasEval fun s ↦ (aeval ha) ((X ∘ e) s : MvPowerSeries τ R) := by
    rw [hfam]; exact hb
  rw [rename_eq_subst, aeval_subst (HasSubst.X_comp e) (continuous_aeval ha) hb' p]
  calc (aeval hb') p
      = eval₂ (algebraMap R S) (fun s ↦ (aeval ha) ((X ∘ e) s : MvPowerSeries τ R)) p :=
        congrFun (coe_aeval hb') p
    _ = eval₂ (algebraMap R S) b p := by rw [hfam]
end Eval
end MvPowerSeries
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Unit
section
namespace WeierstrassCurve
open MvPowerSeries
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
private theorem hasSubst_unitR :
    HasSubst (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R) :=
  hasSubst_of_constantCoeff_zero (by rintro (_ | _) <;> simp)
private theorem subst_unitR_toMvPowerSeries_inl :
    subst (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R)
      ((formalW W).toMvPowerSeries (Sum.inl ())) = formalW W := by
  rw [PowerSeries.subst_toMvPowerSeries hasSubst_unitR, Sum.elim_inl]
  
  
  exact PowerSeries.X_subst (formalW W)
private theorem subst_unitR_toMvPowerSeries_inr :
    subst (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R)
      ((formalW W).toMvPowerSeries (Sum.inr ())) = 0 := by
  rw [PowerSeries.subst_toMvPowerSeries hasSubst_unitR, Sum.elim_inr]
  
  
  exact PowerSeries.subst_zero_of_constantCoeff_zero (constantCoeff_formalW W)
private theorem X_mul_subst_unitR_formalSlope :
    (PowerSeries.X : PowerSeries R) *
      subst (Sum.elim X (fun _ ↦ 0)) (formalSlope W) = formalW W := by
  have h := congrArg (subst
    (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R)) (formalSlope_mul_X_add W)
  rw [← coe_substAlgHom hasSubst_unitR] at h
  simp only [map_mul, map_add] at h
  simp only [coe_substAlgHom hasSubst_unitR, subst_unitR_toMvPowerSeries_inl,
    subst_unitR_toMvPowerSeries_inr, subst_X hasSubst_unitR] at h
  have h1 : (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R) (Sum.inr ()) = 0 := rfl
  have h2 : (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R) (Sum.inl ()) =
      PowerSeries.X := rfl
  rw [h1, h2] at h
  linear_combination -h
private theorem subst_unitR_formalIntercept :
    subst (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R)
      (formalIntercept W) = 0 := by
  rw [formalIntercept_def, ← coe_substAlgHom hasSubst_unitR, map_sub, map_mul]
  simp only [coe_substAlgHom hasSubst_unitR, subst_unitR_toMvPowerSeries_inl,
    subst_X hasSubst_unitR]
  have h2 : (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R) (Sum.inl ()) =
      PowerSeries.X := rfl
  rw [h2]
  linear_combination -X_mul_subst_unitR_formalSlope W
private theorem wEquation_of_X_mul {L : PowerSeries R}
    (hXL : PowerSeries.X * L = formalW W) :
    L = PowerSeries.X ^ 2 + PowerSeries.C W.a₁ * PowerSeries.X * L +
      PowerSeries.C W.a₂ * PowerSeries.X ^ 2 * L + PowerSeries.C W.a₃ * PowerSeries.X * L ^ 2 +
      PowerSeries.C W.a₄ * PowerSeries.X ^ 2 * L ^ 2 +
      PowerSeries.C W.a₆ * PowerSeries.X ^ 2 * L ^ 3 := by
  refine PowerSeries.X_mul_cancel ?_
  rw [hXL]
  conv_lhs => rw [formalW_wEquation W, wEquationRHS_powerSeries]
  rw [← hXL]
  ring
private theorem subst_unitR_formalThirdRoot_eq {L : PowerSeries R}
    (hL : subst (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R)
      (formalSlope W) = L)
    (hL0 : PowerSeries.constantCoeff L = 0) :
    subst (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R) (formalThirdRoot W) =
      -PowerSeries.X - (PowerSeries.C W.a₁ * L + PowerSeries.C W.a₃ * L ^ 2) *
        invOfUnit (1 + PowerSeries.C W.a₂ * L + PowerSeries.C W.a₄ * L ^ 2 +
          PowerSeries.C W.a₆ * L ^ 3) 1 := by
  set D : MvPowerSeries (Unit ⊕ Unit) R := 1 + C W.a₂ * formalSlope W +
    C W.a₄ * formalSlope W ^ 2 + C W.a₆ * formalSlope W ^ 3 with hD
  have hDsub : subst (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R) D =
      1 + PowerSeries.C W.a₂ * L + PowerSeries.C W.a₄ * L ^ 2 + PowerSeries.C W.a₆ * L ^ 3 := by
    rw [hD, ← coe_substAlgHom hasSubst_unitR]
    simp only [map_add, map_mul, map_pow, map_one]
    rw [coe_substAlgHom hasSubst_unitR]
    simp only [subst_C, ← PowerSeries.C_apply, hL]
  have hD1 : constantCoeff D = 1 := by simp [hD]
  have hD1' : PowerSeries.constantCoeff
      (1 + PowerSeries.C W.a₂ * L + PowerSeries.C W.a₄ * L ^ 2 +
        PowerSeries.C W.a₆ * L ^ 3) = 1 := by
    simp [hL0]
  have hInv : subst (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R) (invOfUnit D 1) =
      invOfUnit (1 + PowerSeries.C W.a₂ * L + PowerSeries.C W.a₄ * L ^ 2 +
        PowerSeries.C W.a₆ * L ^ 3) 1 := by
    have h := MvPowerSeries.map_invOfUnit (S := R) (u := 1) (v := 1)
      (substAlgHom hasSubst_unitR) hD1
      (by rw [coe_substAlgHom, hDsub]; exact hD1')
    rwa [coe_substAlgHom, hDsub] at h
  rw [formalThirdRoot_def, ← hD, ← coe_substAlgHom hasSubst_unitR]
  simp only [map_sub, map_neg, map_add, map_mul, map_pow, map_ofNat]
  rw [coe_substAlgHom hasSubst_unitR]
  simp only [subst_C, subst_X hasSubst_unitR, hInv, subst_unitR_formalIntercept, hL,
    ← PowerSeries.C_apply]
  have h1 : ((Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R)) (Sum.inr ()) = 0 := rfl
  have h2 : ((Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R))
      (Sum.inl ()) = PowerSeries.X := rfl
  rw [h1, h2]
  ring
@[simp]
theorem subst_unitR_formalThirdRoot :
    subst (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R)
      (formalThirdRoot W) = formalInverse W := by
  have hXL : PowerSeries.X *
      subst (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R)
        (formalSlope W) = formalW W :=
    X_mul_subst_unitR_formalSlope W
  have hLfix := wEquation_of_X_mul W hXL
  have hL0 : PowerSeries.constantCoeff
      (subst (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R)
        (formalSlope W)) = 0 := by
    have := congrArg PowerSeries.constantCoeff hLfix
    simpa [pow_two] using this
  rw [subst_unitR_formalThirdRoot_eq W rfl hL0]
  
  set L : PowerSeries R :=
    subst (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R)
      (formalSlope W) with hLset
  have hden : PowerSeries.constantCoeff (1 + PowerSeries.C W.a₂ * L +
      PowerSeries.C W.a₄ * L ^ 2 + PowerSeries.C W.a₆ * L ^ 3) = 1 := by simp [hL0]
  set d : PowerSeries R := invOfUnit (1 + PowerSeries.C W.a₂ * L +
    PowerSeries.C W.a₄ * L ^ 2 + PowerSeries.C W.a₆ * L ^ 3) 1 with hd
  have hUnit2 : (1 + PowerSeries.C W.a₂ * L + PowerSeries.C W.a₄ * L ^ 2 +
      PowerSeries.C W.a₆ * L ^ 3) * d = 1 := mul_invOfUnit _ 1 (by exact_mod_cast hden)
  have hUnit1 := mul_invOfUnit_formalInverseDenom W
  clear_value L d
  refine (isUnit_formalInverseDenom W |>.mul (IsUnit.of_mul_eq_one _ hUnit2)).mul_left_cancel ?_
  rw [formalInverse_def]
  simp only [formalInverseDenom_def] at hUnit1 ⊢
  rw [← hXL] at hUnit1 ⊢
  linear_combination ((1 + PowerSeries.C W.a₂ * L + PowerSeries.C W.a₄ * L ^ 2 +
      PowerSeries.C W.a₆ * L ^ 3) * PowerSeries.X) * hUnit1 -
    ((1 - PowerSeries.C W.a₁ * PowerSeries.X - PowerSeries.C W.a₃ * (PowerSeries.X * L)) *
      (PowerSeries.C W.a₁ * L + PowerSeries.C W.a₃ * L ^ 2)) * hUnit2 -
    (PowerSeries.C W.a₁ + PowerSeries.C W.a₃ * L) * hLfix
@[simp]
theorem subst_unitR_formalAdd :
    subst (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R)
      (formalAdd W) = PowerSeries.X := by
  rw [formalAdd_def, subst_comp_subst_apply (hasSubst_formalThirdRoot W) hasSubst_unitR]
  have h : (fun _ : Unit ↦ subst
      (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R) (formalThirdRoot W)) =
      fun _ : Unit ↦ (formalInverse W : MvPowerSeries Unit R) := by
    funext _
    exact subst_unitR_formalThirdRoot W
  rw [h]
  exact subst_formalInverse_self W
private theorem hasSubst_unitL :
    HasSubst (Sum.elim (fun _ ↦ 0) X : Unit ⊕ Unit → MvPowerSeries Unit R) :=
  hasSubst_of_constantCoeff_zero (by rintro (_ | _) <;> simp)
@[simp]
theorem subst_unitL_formalAdd :
    subst (Sum.elim (fun _ ↦ 0) X : Unit ⊕ Unit → MvPowerSeries Unit R)
      (formalAdd W) = PowerSeries.X := by
  conv_lhs => rw [← rename_swap_formalAdd W]
  rw [subst_rename Sum.swap (formalAdd W) hasSubst_unitL]
  have h : (Sum.elim (fun _ ↦ 0) X : Unit ⊕ Unit → MvPowerSeries Unit R) ∘ Sum.swap =
      (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R) := by
    funext s
    match s with
    | .inl () => rfl
    | .inr () => rfl
  rw [h]
  exact subst_unitR_formalAdd W
private theorem coeff_single_eq_one_of_subst_eq_X {f : MvPowerSeries (Unit ⊕ Unit) R}
    {s₀ : Unit ⊕ Unit} {fam : Unit ⊕ Unit → MvPowerSeries Unit R}
    (hfam₀ : fam s₀ = X ()) (hfam : ∀ s ≠ s₀, fam s = 0)
    (hsubst : subst fam f = PowerSeries.X) :
    coeff (Finsupp.single s₀ 1) f = 1 := by
  have hS : HasSubst fam := by
    refine hasSubst_of_constantCoeff_zero fun s ↦ ?_
    rcases eq_or_ne s s₀ with rfl | h
    · rw [hfam₀]
      exact constantCoeff_X ()
    · rw [hfam s h, map_zero]
  have h := congrArg (coeff (Finsupp.single () 1)) hsubst
  rw [coeff_subst hS, PowerSeries.X_apply, coeff_X, if_pos rfl] at h
  rw [finsum_eq_single _ (Finsupp.single s₀ 1) (fun d hd ↦ ?_)] at h
  · rwa [Finsupp.prod_single_index (h := fun s e ↦ fam s ^ e) (pow_zero _), hfam₀, pow_one,
      coeff_X, if_pos rfl, smul_eq_mul, mul_one] at h
  · rcases Classical.em (∃ s ≠ s₀, d s ≠ 0) with ⟨s, hs, hds⟩ | hd0
    · rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hds)
        (by rw [hfam s hs, zero_pow hds]), map_zero, smul_zero]
    · push Not at hd0
      have hd' : d = Finsupp.single s₀ (d s₀) := Finsupp.ext fun u ↦ by
        rcases eq_or_ne u s₀ with rfl | hu
        · rw [Finsupp.single_eq_same]
        · simp [hd0 u hu, Ne.symm hu]
      have hne1 : d s₀ ≠ 1 := fun h1 ↦ hd (by rw [hd', h1])
      rw [hd', Finsupp.prod_single_index (h := fun s e ↦ fam s ^ e) (pow_zero _), hfam₀,
        X_pow_eq () (d s₀), coeff_monomial,
        if_neg (by simpa using fun h ↦ absurd h.symm hne1), smul_zero]
@[simp]
theorem coeff_single_inl_formalAdd :
    coeff (Finsupp.single (Sum.inl ()) 1) (formalAdd W) = 1 :=
  coeff_single_eq_one_of_subst_eq_X rfl
    (fun s h ↦ by
      rcases s with u | u
      · exact absurd rfl h
      · rfl)
    (subst_unitR_formalAdd W)
@[simp]
theorem coeff_single_inr_formalAdd :
    coeff (Finsupp.single (Sum.inr ()) 1) (formalAdd W) = 1 :=
  coeff_single_eq_one_of_subst_eq_X rfl
    (fun s h ↦ by
      rcases s with u | u
      · rfl
      · exact absurd rfl h)
    (subst_unitL_formalAdd W)
private theorem degree_two_var (d : Unit ⊕ Unit →₀ ℕ) :
    d.degree = d (Sum.inl ()) + d (Sum.inr ()) := by
  rw [Finsupp.degree_eq_sum]
  simp [Fintype.sum_sum_type]
theorem coeff_formalAdd_sub_eq_zero_of_degree_lt {d : Unit ⊕ Unit →₀ ℕ} (hd : d.degree < 2) :
    coeff d (formalAdd W - X (Sum.inl ()) - X (Sum.inr ())) = 0 := by
  rw [degree_two_var] at hd
  simp only [map_sub, coeff_X]
  have hcase : d (Sum.inl ()) = 0 ∧ d (Sum.inr ()) = 0 ∨
      d (Sum.inl ()) = 1 ∧ d (Sum.inr ()) = 0 ∨
      d (Sum.inl ()) = 0 ∧ d (Sum.inr ()) = 1 := by omega
  have hext : ∀ a b, d (Sum.inl ()) = a → d (Sum.inr ()) = b →
      d = Finsupp.single (Sum.inl ()) a + Finsupp.single (Sum.inr ()) b := fun a b ha hb ↦
    Finsupp.ext fun s ↦ by rcases s with u | u <;> simp [← ha, ← hb]
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [hext _ _ h1 h2] <;>
    simp [coeff_zero_eq_constantCoeff_apply,
      constantCoeff_formalAdd W, coeff_single_inl_formalAdd W, coeff_single_inr_formalAdd W,
      Finsupp.single_eq_single_iff,
      (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero) :
        (0 : Unit ⊕ Unit →₀ ℕ) ≠ Finsupp.single (Sum.inl ()) 1),
      (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero) :
        (0 : Unit ⊕ Unit →₀ ℕ) ≠ Finsupp.single (Sum.inr ()) 1)]
end WeierstrassCurve
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Fin2
section
namespace WeierstrassCurve
open MvPowerSeries Filter Finsupp TauCeti
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
@[simp]
theorem coeff_single_zero_rename_unitSumUnitEquivFinTwo_formalAdd :
    coeff (single (0 : Fin 2) 1)
      (rename unitSumUnitEquivFinTwo (formalAdd W)) = 1 := by
  have h := coeff_single_rename unitSumUnitEquivFinTwo.toEmbedding (formalAdd W) (Sum.inl ()) 1
  simpa using h.trans (coeff_single_inl_formalAdd W)
@[simp]
theorem coeff_single_one_rename_unitSumUnitEquivFinTwo_formalAdd :
    coeff (single (1 : Fin 2) 1)
      (rename unitSumUnitEquivFinTwo (formalAdd W)) = 1 := by
  have h := coeff_single_rename unitSumUnitEquivFinTwo.toEmbedding (formalAdd W) (Sum.inr ()) 1
  simpa using h.trans (coeff_single_inr_formalAdd W)
end WeierstrassCurve
end

-- TauCeti.RingTheory.FormalGroup.AddInv
section
open MvPowerSeries
namespace FormalGroup
variable {R S : Type*} [CommRing R] [CommRing S] (F : FormalGroup R)
noncomputable def tautologicalPoint : F.Point Unit :=
  ⟨PowerSeries.X, PowerSeries.HasSubst.X'⟩
@[simp]
theorem val_tautologicalPoint : F.tautologicalPoint.val = PowerSeries.X := (rfl)
variable {σ : Type*}
end FormalGroup
end

-- TauCeti.RingTheory.FormalGroup.NSMul.Basic
section
open MvPowerSeries
namespace FormalGroup
variable {R : Type*} [CommRing R] (F : FormalGroup R)
noncomputable def nsmulSeries (n : ℕ) : PowerSeries R :=
  (n • F.tautologicalPoint).val
@[simp]
theorem nsmulSeries_zero : F.nsmulSeries 0 = 0 := by
  rw [nsmulSeries, zero_nsmul, zero_apply]
theorem nsmulSeries_succ (n : ℕ) :
    F.nsmulSeries (n + 1) = subst ![F.nsmulSeries n, PowerSeries.X] F.toPowerSeries := by
  rw [nsmulSeries, nsmulSeries, succ_nsmul, add_apply, val_tautologicalPoint]
@[simp]
theorem constantCoeff_nsmulSeries (n : ℕ) :
    PowerSeries.constantCoeff (F.nsmulSeries n) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha : ∀ s, constantCoeff ((![F.nsmulSeries n, PowerSeries.X] :
        Fin 2 → PowerSeries R) s) = 0 := fun s ↦ by
      fin_cases s
      · exact ih
      · exact PowerSeries.constantCoeff_X
    rw [nsmulSeries_succ]
    exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero ha) ha F.zero_constantCoeff
theorem hasSubst_nsmulSeries_X (n : ℕ) : HasSubst ![F.nsmulSeries n, PowerSeries.X] :=
  hasSubst_of_constantCoeff_zero fun s ↦ by
    fin_cases s
    · exact F.constantCoeff_nsmulSeries n
    · exact PowerSeries.constantCoeff_X
private theorem derivative_nsmulSeries_succ (n : ℕ) :
    PowerSeries.derivative R (F.nsmulSeries (n + 1)) =
      subst ![F.nsmulSeries n, PowerSeries.X] (pderiv R 0 F.toPowerSeries) *
          PowerSeries.derivative R (F.nsmulSeries n) +
        subst ![F.nsmulSeries n, PowerSeries.X] (pderiv R 1 F.toPowerSeries) := by
  have ha := F.hasSubst_nsmulSeries_X n
  rw [nsmulSeries_succ]
  
  change pderiv R () (subst _ F.toPowerSeries) = _
  rw [pderiv_subst ha, Fin.sum_univ_two]
  simp [PowerSeries.derivative, PowerSeries.X]
@[simp]
theorem coeff_one_nsmulSeries (n : ℕ) :
    PowerSeries.coeff 1 (F.nsmulSeries n) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha' : ∀ s, PowerSeries.constantCoeff
        ((![F.nsmulSeries n, PowerSeries.X] : Fin 2 → PowerSeries R) s) = 0 := fun s ↦ by
      fin_cases s
      · exact F.constantCoeff_nsmulSeries n
      · exact PowerSeries.constantCoeff_X
    have ha := F.hasSubst_nsmulSeries_X n
    have hc (G : MvPowerSeries (Fin 2) R) :
        PowerSeries.constantCoeff (subst ![F.nsmulSeries n, PowerSeries.X] G) = constantCoeff G :=
      constantCoeff_subst_of_constantCoeff_zero ha ha' G
    
    have h := congrArg PowerSeries.constantCoeff (F.derivative_nsmulSeries_succ n)
    rw [map_add, map_mul, hc, hc, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, coeff_pderiv,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative,
      PowerSeries.coeff_derivative, ih] at h
    simpa [F.lin_coeff_X, F.lin_coeff_Y] using h
end FormalGroup
namespace TauCeti.FormalGroupHom
variable {R : Type*} [CommRing R] {F G : FormalGroup R}
end TauCeti.FormalGroupHom
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.PairSubst
section
namespace WeierstrassCurve
open MvPowerSeries
variable {O : Type*} [CommRing O] (W : WeierstrassCurve O)
variable {σ : Type*} {q₁ q₂ : MvPowerSeries σ O}
@[simp]
theorem subst_pair_toMvPowerSeries_inl (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    subst (pairSubstitution q₁ q₂)
      ((formalW W).toMvPowerSeries (Sum.inl ())) = PowerSeries.subst q₁ (formalW W) := by
  rw [PowerSeries.subst_toMvPowerSeries (hasSubst_pair h₁ h₂), pairSubstitution, Sum.elim_inl]
@[simp]
theorem subst_pair_toMvPowerSeries_inr (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    subst (pairSubstitution q₁ q₂)
      ((formalW W).toMvPowerSeries (Sum.inr ())) = PowerSeries.subst q₂ (formalW W) := by
  rw [PowerSeries.subst_toMvPowerSeries (hasSubst_pair h₁ h₂), pairSubstitution, Sum.elim_inr]
theorem subst_pair_formalSlope_mul (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    subst (pairSubstitution q₁ q₂)
        (formalSlope W) * (q₂ - q₁) =
      PowerSeries.subst q₂ (formalW W) - PowerSeries.subst q₁ (formalW W) := by
  have h := congrArg (subst (pairSubstitution q₁ q₂)) (formalSlope_mul_X_add W)
  rw [← coe_substAlgHom (hasSubst_pair h₁ h₂)] at h
  simp only [map_mul, map_add] at h
  simp only [coe_substAlgHom (hasSubst_pair h₁ h₂), subst_pair_toMvPowerSeries_inl W h₁ h₂,
    subst_pair_toMvPowerSeries_inr W h₁ h₂, subst_X (hasSubst_pair h₁ h₂)] at h
  simp only [pairSubstitution, Sum.elim_inl, Sum.elim_inr] at h
  linear_combination h
theorem subst_pair_formalThirdRoot_formalW (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W)) (formalW W) =
      subst (pairSubstitution q₁ q₂)
          (formalSlope W) *
        subst (pairSubstitution q₁ q₂)
          (formalThirdRoot W) +
        subst (pairSubstitution q₁ q₂)
          (formalIntercept W) := by
  have h := congrArg (substAlgHom (hasSubst_pair h₁ h₂)) (subst_formalThirdRoot_formalW W)
  simp only [map_add, map_mul] at h
  simp only [coe_substAlgHom (hasSubst_pair h₁ h₂)] at h
  rwa [subst_comp_subst_apply (hasSubst_formalThirdRoot W) (hasSubst_pair h₁ h₂)] at h
theorem subst_pair_thirdRootDenom_mul (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    (1 + C W.a₂ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) +
        C W.a₄ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 2 +
        C W.a₆ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 3) *
      subst (pairSubstitution q₁ q₂)
        (invOfUnit (1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 +
      C W.a₆ * formalSlope W ^ 3) 1) = 1 := by
  have h := congrArg (substAlgHom (hasSubst_pair h₁ h₂))
    (mul_invOfUnit (1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 +
      C W.a₆ * formalSlope W ^ 3) 1 (constantCoeff_formalThirdRootDenom W))
  simp only [map_mul, map_add, map_one, map_pow] at h
  simp only [coe_substAlgHom (hasSubst_pair h₁ h₂), subst_C] at h
  exact h
theorem subst_pair_thirdRootDenom_ne_zero [Nontrivial O] (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    (1 + C W.a₂ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) +
        C W.a₄ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 2 +
        C W.a₆ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 3) ≠ 0 := by
  intro h
  have hmul := subst_pair_thirdRootDenom_mul W h₁ h₂
  rw [h, zero_mul] at hmul
  exact zero_ne_one hmul
theorem subst_pair_formalThirdRoot_relation (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    (1 + C W.a₂ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) +
        C W.a₄ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 2 +
        C W.a₆ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 3) *
      (subst (pairSubstitution q₁ q₂)
          (formalThirdRoot W) + q₁ + q₂) =
      -(C W.a₁ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) +
        C W.a₂ *
        subst (pairSubstitution q₁ q₂)
          (formalIntercept W) +
        C W.a₃ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 2 +
        2 * C W.a₄ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) *
          subst (pairSubstitution q₁ q₂)
            (formalIntercept W) +
        3 * C W.a₆ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 2 *
          subst (pairSubstitution q₁ q₂)
            (formalIntercept W)) := by
  have hexp := congrArg (substAlgHom (hasSubst_pair h₁ h₂)) (formalThirdRoot_def W)
  simp only [map_sub, map_neg, map_mul, map_add, map_pow, map_ofNat] at hexp
  simp only [coe_substAlgHom (hasSubst_pair h₁ h₂), subst_X (hasSubst_pair h₁ h₂),
    subst_C] at hexp
  simp only [pairSubstitution, Sum.elim_inl, Sum.elim_inr] at hexp
  have hAd := subst_pair_thirdRootDenom_mul W h₁ h₂
  set Lp :=
    subst (pairSubstitution q₁ q₂)
      (formalSlope W)
  set Np :=
    subst (pairSubstitution q₁ q₂)
      (formalIntercept W)
  set Tp :=
    subst (pairSubstitution q₁ q₂)
      (formalThirdRoot W)
  set dp :=
    subst (pairSubstitution q₁ q₂)
      (invOfUnit (1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 +
      C W.a₆ * formalSlope W ^ 3) 1)
  clear_value Lp Np Tp dp
  linear_combination (1 + C W.a₂ * Lp + C W.a₄ * Lp ^ 2 + C W.a₆ * Lp ^ 3) * hexp -
    (C W.a₁ * Lp + C W.a₂ * Np + C W.a₃ * Lp ^ 2 + 2 * C W.a₄ * Lp * Np +
      3 * C W.a₆ * Lp ^ 2 * Np) * hAd
@[simp]
theorem constantCoeff_subst_pair_formalThirdRoot (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    constantCoeff (subst (pairSubstitution q₁ q₂)
      (formalThirdRoot W)) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_pair h₁ h₂) (by rintro (j | j) <;> simpa)
    (constantCoeff_formalThirdRoot W)
@[simp]
theorem constantCoeff_subst_pair_formalAdd (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    constantCoeff (subst (pairSubstitution q₁ q₂)
      (formalAdd W)) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_pair h₁ h₂) (by rintro (j | j) <;> simpa)
    (constantCoeff_formalAdd W)
theorem subst_pair_formalAdd (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    subst (pairSubstitution q₁ q₂) (formalAdd W) =
      subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
          (formalInverse W) := by
  rw [formalAdd_def, subst_comp_subst_apply (hasSubst_formalThirdRoot W) (hasSubst_pair h₁ h₂)]
theorem subst_pair_formalW_formalAdd (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalAdd W)) (formalW W) =
      -(subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W)) (formalW W) *
        subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
          (PowerSeries.invOfUnit (formalInverseDenom W) 1)) := by
  have hT : HasSubst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_subst_pair_formalThirdRoot W h₁ h₂
  have hfam : (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalAdd W)) =
      fun _ : Unit ↦ subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
          (formalInverse W) :=
    funext fun _ ↦ subst_pair_formalAdd W h₁ h₂
  
  
  
  rw [hfam, ← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero
    fun _ ↦ constantCoeff_formalInverse W) hT,
    show subst (fun _ : Unit ↦ formalInverse W) (formalW W) =
      PowerSeries.subst (formalInverse W) (formalW W) from rfl,
    subst_formalInverse_formalW, ← coe_substAlgHom hT]
  simp only [map_neg, map_mul]
theorem subst_pair_formalInverseDenom_mul (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
        (formalInverseDenom W) *
        subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
          (PowerSeries.invOfUnit (formalInverseDenom W) 1) = 1 := by
  have hT : HasSubst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_subst_pair_formalThirdRoot W h₁ h₂
  have h := congrArg (substAlgHom hT) (mul_invOfUnit_formalInverseDenom W)
  simp only [map_mul, map_one] at h
  simpa only [coe_substAlgHom hT] using h
theorem subst_pair_formalInverseDenom_eq (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
        (formalInverseDenom W) =
      1 - C W.a₁ * subst (pairSubstitution q₁ q₂) (formalThirdRoot W) -
        C W.a₃ * subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
            (formalW W) := by
  have hT : HasSubst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_subst_pair_formalThirdRoot W h₁ h₂
  rw [formalInverseDenom_def, ← coe_substAlgHom hT]
  simp only [map_sub, map_one, map_mul]
  rw [coe_substAlgHom hT]
  
  
  
  
  simp only [show (PowerSeries.C : O →+* PowerSeries O) = MvPowerSeries.C from rfl,
    show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl, subst_C, subst_X hT]
theorem subst_pair_formalAdd_eq (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    subst (pairSubstitution q₁ q₂) (formalAdd W) =
      -(subst (pairSubstitution q₁ q₂)
          (formalThirdRoot W) *
        subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
          (PowerSeries.invOfUnit (formalInverseDenom W) 1)) := by
  have hT : HasSubst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_subst_pair_formalThirdRoot W h₁ h₂
  rw [subst_pair_formalAdd W h₁ h₂, formalInverse_def, ← coe_substAlgHom hT]
  simp only [map_neg, map_mul]
  
  
  rw [coe_substAlgHom hT,
    show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl, subst_X hT]
theorem subst_pair_formalIntercept_eq_inl (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    subst (pairSubstitution q₁ q₂)
        (formalIntercept W) = PowerSeries.subst q₁ (formalW W) -
      subst (pairSubstitution q₁ q₂)
        (formalSlope W) * q₁ := by
  simp [formalIntercept_def, subst_sub (hasSubst_pair h₁ h₂), subst_mul (hasSubst_pair h₁ h₂),
    subst_pair_toMvPowerSeries_inl W h₁ h₂, subst_X (hasSubst_pair h₁ h₂)]
theorem subst_pair_formalIntercept_eq_inr (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    subst (pairSubstitution q₁ q₂)
        (formalIntercept W) = PowerSeries.subst q₂ (formalW W) -
      subst (pairSubstitution q₁ q₂)
        (formalSlope W) * q₂ := by
  linear_combination subst_pair_formalIntercept_eq_inl W h₁ h₂ + subst_pair_formalSlope_mul W h₁ h₂
theorem subst_pair_formalIntercept_mul_sub (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    q₁ * PowerSeries.subst q₂ (formalW W) - q₂ * PowerSeries.subst q₁ (formalW W) =
      subst (pairSubstitution q₁ q₂)
        (formalIntercept W) * (q₁ - q₂) := by
  
  linear_combination q₂ * subst_pair_formalIntercept_eq_inl W h₁ h₂ -
    q₁ * subst_pair_formalIntercept_eq_inr W h₁ h₂
theorem subst_pair_formalThirdRoot_ne_zero (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hN : subst (pairSubstitution q₁ q₂)
      (formalIntercept W) ≠ 0) :
    subst (pairSubstitution q₁ q₂)
      (formalThirdRoot W) ≠ 0 := by
  intro h
  refine hN ?_
  have honline := subst_pair_formalThirdRoot_formalW W h₁ h₂
  
  
  
  rw [h, show (fun _ : Unit ↦ (0 : MvPowerSeries σ O)) = 0 from rfl,
    subst_zero_of_constantCoeff_zero (constantCoeff_formalW W)] at honline
  linear_combination -honline
end WeierstrassCurve
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass
section
section
namespace WeierstrassCurve
section Invariants
variable {R : Type*} [CommRing R]
theorem Δ_eq_of_a₃_eq_zero_of_a₄_eq_zero {W : WeierstrassCurve R} (h₃ : W.a₃ = 0)
    (h₄ : W.a₄ = 0) : W.Δ = -W.a₆ * (W.b₂ ^ 3 + 432 * W.a₆) := by
  simp only [Δ, b₂, b₄, b₆, b₈, h₃, h₄]
  ring
variable (E : WeierstrassCurve R)
theorem a₁_ne_zero_or_a₃_ne_zero_of_Δ_ne_zero_of_two_eq_zero (hΔ : E.Δ ≠ 0) (h2 : (2 : R) = 0) :
    E.a₁ ≠ 0 ∨ E.a₃ ≠ 0 := by
  by_contra! h
  exact hΔ (by rw [Δ, b₈, b₆, b₄, b₂, h.1, h.2]; grobner)
section
variable [E.IsElliptic]
end
section BaseChange
variable {A : Type*} [CommRing A] [Algebra R A]
end BaseChange
end Invariants
variable (R : Type*)
section Zero
variable [Zero R]
end Zero
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Universal
section
section
open scoped Polynomial.Bivariate
namespace WeierstrassCurve
inductive Coeff : Type | A₁ : Coeff | A₂ : Coeff | A₃ : Coeff | A₄ : Coeff | A₆ : Coeff
namespace Universal
open Coeff
open MvPolynomial (X) in
def curve : Affine (MvPolynomial Coeff ℤ) :=
  { a₁ := X A₁, a₂ := X A₂, a₃ := X A₃, a₄ := X A₄, a₆ := X A₆ }
open MvPolynomial (X) in
@[simp] lemma curve_a₁ : curve.a₁ = X A₁ := (rfl)
open MvPolynomial (X) in
@[simp] lemma curve_a₂ : curve.a₂ = X A₂ := (rfl)
open MvPolynomial (X) in
@[simp] lemma curve_a₃ : curve.a₃ = X A₃ := (rfl)
open MvPolynomial (X) in
@[simp] lemma curve_a₄ : curve.a₄ = X A₄ := (rfl)
open MvPolynomial (X) in
@[simp] lemma curve_a₆ : curve.a₆ = X A₆ := (rfl)
lemma curve_Δ_ne_zero : curve.Δ ≠ 0 :=
  
  ne_of_apply_ne (MvPolynomial.eval (Coeff.rec 0 0 0 0 1)) <| by simp [Δ, b₂, b₄, b₆, b₈, curve]
open Polynomial (CC)
end Universal
open Universal
variable {R} [CommRing R] (W : WeierstrassCurve R)
def specialize : MvPolynomial Coeff ℤ →+* R :=
  (MvPolynomial.aeval <| Coeff.rec W.a₁ W.a₂ W.a₃ W.a₄ W.a₆).toRingHom
open MvPolynomial (X) in
@[simp]
lemma specialize_X (i : Coeff) :
    W.specialize (X i) = Coeff.rec W.a₁ W.a₂ W.a₃ W.a₄ W.a₆ i := by
  simp [specialize]
@[simp]
lemma map_specialize : Universal.curve.map W.specialize = W := by ext <;> simp
namespace Universal
variable (x y : R)
variable {W x y} (eqn : Affine.Equation W x y)
end Universal
namespace Universal
end Universal
section SpecializeElliptic
variable [W.IsElliptic]
end SpecializeElliptic
section Universe
universe u
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (C : VariableChange R)
end Universe
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.ThirdPoint
section
namespace WeierstrassCurve
variable {F : Type*} [Field F] (W : WeierstrassCurve F)
lemma chord_point_nonsingular {q w : F}
    (hw : w = q ^ 3 + W.a₁ * q * w + W.a₂ * q ^ 2 * w + W.a₃ * w ^ 2 +
      W.a₄ * q * w ^ 2 + W.a₆ * w ^ 3)
    (hw0 : w ≠ 0) (hΔ : W.Δ ≠ 0) :
    W.toAffine.Nonsingular (q / w) (-1 / w) := by
  refine (W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp ?_
  rw [Affine.equation_iff]
  field_simp
  linear_combination hw
private def chordCubic (AA Λ N q : F) : F :=
  -N + AA * q ^ 3 + W.a₃ * N ^ 2 + W.a₆ * N ^ 3 - Λ * q + Λ * W.a₁ * q ^ 2 +
    N * W.a₁ * q + N * W.a₂ * q ^ 2 + W.a₃ * Λ ^ 2 * q ^ 2 + W.a₄ * q * N ^ 2 +
    2 * Λ * N * W.a₃ * q + 2 * Λ * N * W.a₄ * q ^ 2 + 3 * Λ * W.a₆ * q * N ^ 2 +
    3 * N * W.a₆ * Λ ^ 2 * q ^ 2
private lemma chordCubic_eq_zero {AA Λ N q w : F}
    (hAA2 : AA = 1 + W.a₂ * Λ + W.a₄ * Λ ^ 2 + W.a₆ * Λ ^ 3)
    (hw : w = q ^ 3 + W.a₁ * q * w + W.a₂ * q ^ 2 * w + W.a₃ * w ^ 2 +
      W.a₄ * q * w ^ 2 + W.a₆ * w ^ 3)
    (hline : w = Λ * q + N) :
    W.chordCubic AA Λ N q = 0 := by
  simp only [chordCubic]
  linear_combination -hw + (1 + w*(-W.a₃ - N*W.a₆ - W.a₄*q - Λ*W.a₆*q) - N*W.a₃
    - W.a₁*q - W.a₂*q^2 - W.a₆*N^2 - W.a₆*w^2 - Λ*W.a₃*q - Λ*W.a₄*q^2 - N*W.a₄*q
    - W.a₆*Λ^2*q^2 - 2*Λ*N*W.a₆*q) * hline + (q^3) * hAA2
private lemma chord_addX {AA Λ N q₁ q₂ w₁ w₂ T₃ wT : F}
    (hAA2 : AA = 1 + W.a₂ * Λ + W.a₄ * Λ ^ 2 + W.a₆ * Λ ^ 3)
    (hline₁ : w₁ = Λ * q₁ + N) (hline₂ : w₂ = Λ * q₂ + N)
    (hCub₁ : W.chordCubic AA Λ N q₁ = 0) (hCub₂ : W.chordCubic AA Λ N q₂ = 0)
    (hT₃ : AA * (T₃ + q₁ + q₂) =
      -(W.a₁ * Λ + W.a₂ * N + W.a₃ * Λ ^ 2 + 2 * W.a₄ * Λ * N + 3 * W.a₆ * Λ ^ 2 * N))
    (hwT : wT = Λ * T₃ + N) (hA : AA ≠ 0) (hq12 : q₁ - q₂ ≠ 0) (hN0 : N ≠ 0)
    (hw₁0 : w₁ ≠ 0) (hw₂0 : w₂ ≠ 0) (hwT0 : wT ≠ 0) :
    T₃ / wT = W.toAffine.addX (q₁ / w₁) (q₂ / w₂) (Λ / N) := by
  simp only [chordCubic] at hCub₁ hCub₂
  rw [Affine.addX]
  field_simp
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hA) hq12) ?_
  linear_combination (AA^3*(w₂*N^2*q₁^2 - w₁*N^2*q₂^2 + q₁*q₂*w₁*N^2 + q₂*w₁*w₂*Λ^2
    - q₁*q₂*w₂*N^2 - q₁*w₁*w₂*Λ^2 + W.a₂*q₁*w₁*w₂*N^2 - W.a₂*q₂*w₁*w₂*N^2
    + Λ*N*W.a₁*q₂*w₁*w₂ - Λ*N*W.a₁*q₁*w₁*w₂)) * hwT +
  (AA^3*(-N^3*q₂^2 + q₁*q₂*N^3 + N*q₂*w₂*Λ^2 + T₃*q₁*w₂*N^2 + T₃*q₂*w₂*Λ^3 + W.a₂*q₁*w₂*N^3
    - Λ*T₃*N^2*q₂^2 - N*q₁*w₂*Λ^2 - T₃*q₁*w₂*Λ^3 - T₃*q₂*w₂*N^2 - W.a₂*q₂*w₂*N^3
    + Λ*T₃*q₁*q₂*N^2 + Λ*W.a₁*q₂*w₂*N^2 - Λ*W.a₁*q₁*w₂*N^2 + Λ*T₃*W.a₂*q₁*w₂*N^2
    + N*T₃*W.a₁*q₂*w₂*Λ^2 - Λ*T₃*W.a₂*q₂*w₂*N^2 - N*T₃*W.a₁*q₁*w₂*Λ^2)) * hline₁ +
  (AA^3*(N^3*q₁^2 + T₃*q₁*N^3 + W.a₂*q₁*N^4 + q₂*Λ^2*N^2 - N*Λ^3*q₁^2 - T₃*q₂*N^3
    - T₃*Λ^4*q₁^2 - W.a₂*q₂*N^4 - q₁*q₂*N^3 - q₁*Λ^2*N^2 + Λ*W.a₁*q₂*N^3 + Λ*W.a₂*N^3*q₁^2
    + N*T₃*q₂*Λ^3 + N*q₁*q₂*Λ^3 + T₃*q₁*q₂*Λ^4 - Λ*W.a₁*q₁*N^3 - N*T₃*q₁*Λ^3
    - W.a₁*Λ^2*N^2*q₁^2 + 2*Λ*T₃*N^2*q₁^2 + Λ*T₃*W.a₂*q₁*N^3 + T₃*W.a₁*q₂*Λ^2*N^2
    + T₃*W.a₂*Λ^2*N^2*q₁^2 + W.a₁*q₁*q₂*Λ^2*N^2 - Λ*T₃*W.a₂*q₂*N^3 - Λ*W.a₂*q₁*q₂*N^3
    - N*T₃*W.a₁*Λ^3*q₁^2 - T₃*W.a₁*q₁*Λ^2*N^2 - 2*Λ*T₃*q₁*q₂*N^2 + N*T₃*W.a₁*q₁*q₂*Λ^3
    - T₃*W.a₂*q₁*q₂*Λ^2*N^2)) * hline₂ +
  (AA^2*(q₁*N^4 - q₂*N^4 + N*Λ^4*q₂^2 + q₁*Λ^5*q₂^2 + q₂*Λ^3*N^2 - N*Λ^4*q₁^2 - q₁*Λ^3*N^2
    - q₂*Λ^5*q₁^2 - 2*Λ*N^3*q₂^2 + 2*Λ*N^3*q₁^2 + Λ*W.a₂*q₁*N^4 + W.a₁*q₂*Λ^2*N^3
    + W.a₁*Λ^3*N^2*q₂^2 + W.a₂*Λ^2*N^3*q₁^2 - Λ*W.a₂*q₂*N^4 - W.a₁*q₁*Λ^2*N^3
    - W.a₁*Λ^3*N^2*q₁^2 - W.a₂*Λ^2*N^3*q₂^2 - 3*q₁*Λ^2*N^2*q₂^2 + 3*q₂*Λ^2*N^2*q₁^2
    + N*W.a₁*q₁*Λ^4*q₂^2 + W.a₂*q₂*Λ^3*N^2*q₁^2 - N*W.a₁*q₂*Λ^4*q₁^2
    - W.a₂*q₁*Λ^3*N^2*q₂^2)) * hT₃ +
  (AA*(AA*N*Λ^4 + AA*q₂*Λ^5 - 2*AA*Λ*N^3 + AA*W.a₁*Λ^3*N^2 - AA*W.a₂*Λ^2*N^3
    - 3*AA*q₂*Λ^2*N^2 + AA*N*W.a₁*q₂*Λ^4 - AA*W.a₂*q₂*Λ^3*N^2)) * hCub₁ +
  (-N*AA^2*Λ^4 - q₁*AA^2*Λ^5 + 2*Λ*AA^2*N^3 + W.a₂*AA^2*Λ^2*N^3 - W.a₁*AA^2*Λ^3*N^2
    + 3*q₁*AA^2*Λ^2*N^2 + W.a₂*q₁*AA^2*Λ^3*N^2 - N*W.a₁*q₁*AA^2*Λ^4) * hCub₂ +
  (AA^2*(W.a₂*q₁*N^5 + q₂*Λ^2*N^3 - W.a₂*q₂*N^5 - q₁*Λ^2*N^3 + Λ*W.a₁*q₂*N^4
    - Λ*W.a₁*q₁*N^4)) * hAA2
private lemma chord_addY {AA Λ N q₁ q₂ w₁ w₂ T₃ wT : F}
    (hAA2 : AA = 1 + W.a₂ * Λ + W.a₄ * Λ ^ 2 + W.a₆ * Λ ^ 3)
    (hline₁ : w₁ = Λ * q₁ + N) (hline₂ : w₂ = Λ * q₂ + N)
    (hCub₁ : W.chordCubic AA Λ N q₁ = 0) (hCub₂ : W.chordCubic AA Λ N q₂ = 0)
    (hT₃ : AA * (T₃ + q₁ + q₂) =
      -(W.a₁ * Λ + W.a₂ * N + W.a₃ * Λ ^ 2 + 2 * W.a₄ * Λ * N + 3 * W.a₆ * Λ ^ 2 * N))
    (hwT : wT = Λ * T₃ + N) (hA : AA ≠ 0) (hq12 : q₁ - q₂ ≠ 0) (hN0 : N ≠ 0)
    (hw₁0 : w₁ ≠ 0) (hw₂0 : w₂ ≠ 0) (hwT0 : wT ≠ 0) :
    (1 - W.a₁ * T₃ - W.a₃ * wT) / wT =
      W.toAffine.addY (q₁ / w₁) (q₂ / w₂) (-1 / w₁) (Λ / N) := by
  have hx := chord_addX W hAA2 hline₁ hline₂ hCub₁ hCub₂ hT₃ hwT hA hq12 hN0 hw₁0 hw₂0 hwT0
  rw [Affine.addY, Affine.negAddY, Affine.negY, ← hx]
  field_simp
  subst hwT hline₁
  ring
variable [DecidableEq F]
lemma chord_point_add {q₁ q₂ w₁ w₂ Λ N T₃ wT : F}
    (hw₁ : w₁ = q₁ ^ 3 + W.a₁ * q₁ * w₁ + W.a₂ * q₁ ^ 2 * w₁ + W.a₃ * w₁ ^ 2 +
      W.a₄ * q₁ * w₁ ^ 2 + W.a₆ * w₁ ^ 3)
    (hw₂ : w₂ = q₂ ^ 3 + W.a₁ * q₂ * w₂ + W.a₂ * q₂ ^ 2 * w₂ + W.a₃ * w₂ ^ 2 +
      W.a₄ * q₂ * w₂ ^ 2 + W.a₆ * w₂ ^ 3)
    (hslope : Λ * (q₂ - q₁) = w₂ - w₁)
    (hN : N = w₁ - Λ * q₁)
    (hT₃ : (1 + W.a₂ * Λ + W.a₄ * Λ ^ 2 + W.a₆ * Λ ^ 3) * (T₃ + q₁ + q₂) =
      -(W.a₁ * Λ + W.a₂ * N + W.a₃ * Λ ^ 2 + 2 * W.a₄ * Λ * N + 3 * W.a₆ * Λ ^ 2 * N))
    (hwT : wT = Λ * T₃ + N)
    (hA : (1 + W.a₂ * Λ + W.a₄ * Λ ^ 2 + W.a₆ * Λ ^ 3) ≠ 0)
    (hwT0 : wT ≠ 0)
    (hx : q₁ * w₂ - q₂ * w₁ ≠ 0)
    (h₁ : W.toAffine.Nonsingular (q₁ / w₁) (-1 / w₁))
    (h₂ : W.toAffine.Nonsingular (q₂ / w₂) (-1 / w₂)) :
    ∃ h₃ : W.toAffine.Nonsingular (T₃ / wT) ((1 - W.a₁ * T₃ - W.a₃ * wT) / wT),
      Affine.Point.some _ _ h₁ + Affine.Point.some _ _ h₂ = Affine.Point.some _ _ h₃ := by
  
  have hw₁0 : w₁ ≠ 0 := by
    rintro rfl
    have : q₁ = 0 := by simpa using hw₁.symm
    exact hx (by simp [this])
  have hw₂0 : w₂ ≠ 0 := by
    rintro rfl
    have : q₂ = 0 := by simpa using hw₂.symm
    exact hx (by simp [this])
  have hxq : q₁ / w₁ ≠ q₂ / w₂ := by rwa [Ne, div_eq_div_iff hw₁0 hw₂0, ← sub_eq_zero]
  have hline₁ : w₁ = Λ * q₁ + N := by linear_combination -hN
  have hline₂ : w₂ = Λ * q₂ + N := by linear_combination -hN - hslope
  have hqw : q₁ * w₂ - q₂ * w₁ = N * (q₁ - q₂) := by
    linear_combination q₁ * hline₂ - q₂ * hline₁
  have hN0 : N ≠ 0 := fun h ↦ hx (by rw [hqw, h, zero_mul])
  have hq12 : q₁ - q₂ ≠ 0 := fun h ↦ hx (by rw [hqw, h, mul_zero])
  
  have hℓ : W.toAffine.slope (q₁ / w₁) (q₂ / w₂) (-1 / w₁) (-1 / w₂) = Λ / N := by
    rw [Affine.slope_of_X_ne hxq, div_eq_div_iff (sub_ne_zero.mpr hxq) hN0]
    field_simp
    linear_combination w₂ * hline₁ - w₁ * hline₂
  have hCub₁ := chordCubic_eq_zero W rfl hw₁ hline₁
  have hCub₂ := chordCubic_eq_zero W rfl hw₂ hline₂
  have hX := chord_addX W rfl hline₁ hline₂ hCub₁ hCub₂ hT₃ hwT hA hq12 hN0 hw₁0 hw₂0 hwT0
  have hY := chord_addY W rfl hline₁ hline₂ hCub₁ hCub₂ hT₃ hwT hA hq12 hN0 hw₁0 hw₂0 hwT0
  rw [← hℓ] at hX hY
  refine ⟨hX ▸ hY ▸ Affine.nonsingular_add h₁ h₂ fun h ↦ hxq h.1, ?_⟩
  rw [Affine.Point.add_of_X_ne hxq, Affine.Point.some.injEq]
  exact ⟨hX.symm, hY.symm⟩
end WeierstrassCurve
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Assoc
section
section
namespace WeierstrassCurve
open MvPowerSeries
variable {O : Type*} [CommRing O]
noncomputable def fracCurve (W : WeierstrassCurve O) (σ : Type*) (KK : Type*)
    [CommRing KK] [Algebra (MvPowerSeries σ O) KK] : WeierstrassCurve KK :=
  W.map <| (algebraMap (MvPowerSeries σ O) KK).comp (algebraMap O (MvPowerSeries σ O))
theorem fracCurve_def (W : WeierstrassCurve O) (σ : Type*) (KK : Type*) [CommRing KK]
    [Algebra (MvPowerSeries σ O) KK] : fracCurve W σ KK =
      W.map ((algebraMap (MvPowerSeries σ O) KK).comp (algebraMap O (MvPowerSeries σ O))) :=
  (rfl)
variable (W : WeierstrassCurve O) {σ : Type*} {KK : Type*} [Field KK]
  [Algebra (MvPowerSeries σ O) KK]
private theorem algebraMap_subst_formalW_wEquation {q : MvPowerSeries σ O}
    (hq : PowerSeries.HasSubst q) :
    algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst q (formalW W)) = wEquationRHS
      (fracCurve W σ KK) (algebraMap (MvPowerSeries σ O) KK q)
      (algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst q (formalW W))) := by
  conv_lhs => rw [subst_formalW_wEquation W hq]
  simp [fracCurve_def, wEquationRHS_def]
private theorem subst_formalInverseDenom_mul {q : MvPowerSeries σ O}
    (hq : PowerSeries.HasSubst q) :
    PowerSeries.subst q (formalInverseDenom W) *
        PowerSeries.subst q (PowerSeries.invOfUnit (formalInverseDenom W) 1) = 1 := by
  have h := congrArg (PowerSeries.substAlgHom hq) (mul_invOfUnit_formalInverseDenom W)
  simp only [map_mul, map_one] at h
  simpa only [PowerSeries.coe_substAlgHom hq] using h
private theorem subst_formalInverse_eq {q : MvPowerSeries σ O} (hq : PowerSeries.HasSubst q) :
    PowerSeries.subst q (formalInverse W) =
      -(q * PowerSeries.subst q (PowerSeries.invOfUnit (formalInverseDenom W) 1)) := by
  rw [formalInverse_def, ← PowerSeries.coe_substAlgHom hq]
  simp only [map_neg, map_mul]
  rw [PowerSeries.coe_substAlgHom hq, PowerSeries.subst_X hq]
private theorem subst_formalInverseDenom_eq {q : MvPowerSeries σ O}
    (hq : PowerSeries.HasSubst q) :
    PowerSeries.subst q (formalInverseDenom W) =
      1 - C W.a₁ * q - C W.a₃ * PowerSeries.subst q (formalW W) := by
  rw [formalInverseDenom_def, ← PowerSeries.coe_substAlgHom hq]
  simp only [map_sub, map_one, map_mul, PowerSeries.substAlgHom_X,
    PowerSeries.coe_substAlgHom, PowerSeries.subst_C]
private theorem subst_formalW_subst_formalInverse {q : MvPowerSeries σ O}
    (hq : PowerSeries.HasSubst q) :
    PowerSeries.subst (PowerSeries.subst q (formalInverse W)) (formalW W) =
      -(PowerSeries.subst q (formalW W) *
        PowerSeries.subst q (PowerSeries.invOfUnit (formalInverseDenom W) 1)) := by
  rw [← PowerSeries.subst_comp_subst_apply (hasSubst_formalInverse W) hq,
    subst_formalInverse_formalW, ← PowerSeries.coe_substAlgHom hq]
  simp only [map_neg, map_mul]
private theorem map_subst_pair_X_formalAdd {σ' S : Type*} [CommRing S] (φ : O →+* S)
    (s₁ s₂ : σ') :
    MvPowerSeries.map φ (subst (pairSubstitution (X s₁ : MvPowerSeries σ' O) (X s₂))
        (formalAdd W)) =
      subst (pairSubstitution (X s₁ : MvPowerSeries σ' S) (X s₂)) (formalAdd (W.map φ)) := by
  rw [MvPowerSeries.map_subst (hasSubst_pair (constantCoeff_X _) (constantCoeff_X _)),
    map_formalAdd]
  congr 1
  funext i
  rcases i with u | u <;> simp
private theorem subst_subst_pair_formalAdd_eq_X {σ' : Type*}
    {g : σ' → MvPowerSeries Unit O} (hg : HasSubst g) {a b : MvPowerSeries σ' O}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0)
    (hga : subst g a = PowerSeries.X) (hgb : subst g b = 0) :
    subst g (subst (pairSubstitution a b)
      (formalAdd W)) = PowerSeries.X := by
  
  
  
  rw [subst_comp_subst_apply (hasSubst_pair ha hb) hg,
    show (fun s : Unit ⊕ Unit ↦ subst g (Sum.elim (fun _ ↦ a) (fun _ ↦ b) s)) =
      (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit O) from
      funext fun s ↦ by rcases s with _ | _; exacts [hga, hgb]]
  exact subst_unitR_formalAdd W
private theorem subst_subst_pair_formalAdd_eq_zero {σ' : Type*}
    {g : σ' → MvPowerSeries Unit O} (hg : HasSubst g) {a b : MvPowerSeries σ' O}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0)
    (hga : subst g a = 0) (hgb : subst g b = 0) :
    subst g (subst (pairSubstitution a b)
      (formalAdd W)) = 0 := by
  
  
  rw [subst_comp_subst_apply (hasSubst_pair ha hb) hg,
    show (fun s : Unit ⊕ Unit ↦ subst g (Sum.elim (fun _ ↦ a) (fun _ ↦ b) s)) =
      (0 : Unit ⊕ Unit → MvPowerSeries Unit O) from
      funext fun s ↦ by rcases s with _ | _; exacts [hga, hgb]]
  exact subst_zero_of_constantCoeff_zero (constantCoeff_formalAdd W)
theorem subst_pair_formalAdd_ne_zero [Nontrivial O] {σ' : Type*}
    {g : σ' → MvPowerSeries Unit O} (hg : HasSubst g) {a b : MvPowerSeries σ' O}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0)
    (hga : subst g a = PowerSeries.X) (hgb : subst g b = 0) :
    subst (pairSubstitution a b) (formalAdd W) ≠ 0 :=
  ne_of_subst_eq_X_of_subst_eq_zero (subst_subst_pair_formalAdd_eq_X W hg ha hb hga hgb)
    (by rw [← coe_substAlgHom hg, map_zero])
private theorem subst_subst_formalInverse_eq_zero {σ' : Type*}
    {g : σ' → MvPowerSeries Unit O} (hg : HasSubst g) {a : MvPowerSeries σ' O}
    (ha : constantCoeff a = 0) (hga : subst g a = 0) :
    subst g (subst (fun _ : Unit ↦ a) (formalInverse W)) = 0 := by
  
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun _ ↦ ha) hg,
    show (fun _ : Unit ↦ subst g a) = (0 : Unit → MvPowerSeries Unit O) from
      funext fun _ ↦ hga]
  exact subst_zero_of_constantCoeff_zero (constantCoeff_formalInverse W)
variable [IsDomain O] in
private theorem subst_formalW_ne_zero {q : MvPowerSeries σ O} (hq : constantCoeff q = 0)
    (hq0 : q ≠ 0) : PowerSeries.subst q (formalW W) ≠ 0 := by
  have hs : PowerSeries.HasSubst q := PowerSeries.HasSubst.of_constantCoeff_zero hq
  have hexp : PowerSeries.subst q (formalW W) = q ^ 3 * PowerSeries.subst q (formalU W) := by
    conv_lhs => rw [formalW_eq_X_pow_mul_formalU]
    rw [← PowerSeries.coe_substAlgHom hs, map_mul, map_pow, PowerSeries.coe_substAlgHom hs,
      PowerSeries.subst_X hs]
  rw [hexp]
  refine mul_ne_zero (pow_ne_zero 3 hq0) fun h ↦ ?_
  have hc := congrArg constantCoeff h
  rw [map_zero, PowerSeries.constantCoeff_subst hs] at hc
  rw [finsum_eq_single _ 0 fun d hd ↦ ?_] at hc
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_formalU, pow_zero, map_one,
      smul_eq_mul, mul_one] at hc
    exact one_ne_zero hc
  · rw [map_pow, hq, zero_pow hd, smul_zero]
variable [FaithfulSMul (MvPowerSeries σ O) KK] in
theorem algebraMap_subst_formalW_ne_zero {q : MvPowerSeries σ O}
    (hq : constantCoeff q = 0) (hq0 : q ≠ 0) :
    algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst q (formalW W)) ≠ 0 := fun h ↦ by
  have := IsDomain.of_faithfulSMul (MvPowerSeries σ O) KK
  have := MvPowerSeries.isDomain_of_isDomain (σ := σ) (R := O)
  exact W.subst_formalW_ne_zero hq hq0
    (FaithfulSMul.algebraMap_injective (MvPowerSeries σ O) KK (by rw [h, map_zero]))
variable [IsFractionRing (MvPowerSeries σ O) KK]
noncomputable def thetaPoint (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q : MvPowerSeries σ O} (hq : constantCoeff q = 0) (hq0 : q ≠ 0) :
    (fracCurve W σ KK).toAffine.Point :=
  Affine.Point.some _ _ (chord_point_nonsingular (fracCurve W σ KK)
    (by
      simpa [wEquationRHS_def] using
        W.algebraMap_subst_formalW_wEquation (KK := KK)
          (PowerSeries.HasSubst.of_constantCoeff_zero hq))
    (W.algebraMap_subst_formalW_ne_zero hq hq0)
    hΔ)
theorem thetaPoint_eq_some (hΔ : (fracCurve W σ KK).Δ ≠ 0) {q : MvPowerSeries σ O}
    (hq : constantCoeff q = 0) (hq0 : q ≠ 0)
    (h : (fracCurve W σ KK).toAffine.Nonsingular
      (algebraMap (MvPowerSeries σ O) KK q /
        algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst q (formalW W)))
      (-1 / algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst q (formalW W)))) :
    W.thetaPoint hΔ hq hq0 = .some _ _ h :=
  (rfl)
variable [DecidableEq KK] in
private theorem thetaPoint_add_eq_some (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ O} (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0)
    (hN : subst (pairSubstitution q₁ q₂)
      (formalIntercept W) ≠ 0)
    (hx : q₁ * PowerSeries.subst q₂ (formalW W) - q₂ * PowerSeries.subst q₁ (formalW W) ≠ 0)
    {Tp : MvPowerSeries σ O} (hTp : Tp = subst (pairSubstitution q₁ q₂) (formalThirdRoot W)) :
    ∃ h₃ : (fracCurve W σ KK).toAffine.Nonsingular
      (algebraMap (MvPowerSeries σ O) KK Tp /
        algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst Tp (formalW W)))
      ((1 - (fracCurve W σ KK).a₁ * algebraMap (MvPowerSeries σ O) KK Tp -
        (fracCurve W σ KK).a₃ *
          algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst Tp (formalW W))) /
        algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst Tp (formalW W))),
      W.thetaPoint hΔ h₁ hq₁0 + W.thetaPoint hΔ h₂ hq₂0 = Affine.Point.some _ _ h₃ := by
  have := IsDomain.of_faithfulSMul (MvPowerSeries σ O) KK
  have := MvPowerSeries.isDomain_of_isDomain (σ := σ) (R := O)
  classical
  set ρ := algebraMap (MvPowerSeries σ O) KK
  have hinj : Function.Injective ρ := IsFractionRing.injective (MvPowerSeries σ O) KK
  set Λp := subst (pairSubstitution q₁ q₂) (formalSlope W)
  set Np := subst (pairSubstitution q₁ q₂) (formalIntercept W)
  subst hTp
  set Tp := subst (pairSubstitution q₁ q₂) (formalThirdRoot W)
  set w₁ := PowerSeries.subst q₁ (formalW W)
  set w₂ := PowerSeries.subst q₂ (formalW W)
  set wT := PowerSeries.subst Tp (formalW W)
  
  have hslope : ρ Λp * (ρ q₂ - ρ q₁) = ρ w₂ - ρ w₁ := by
    rw [← map_sub, ← map_sub, ← map_mul]
    exact congrArg ρ (subst_pair_formalSlope_mul W h₁ h₂)
  have hNint : ρ Np = ρ w₁ - ρ Λp * ρ q₁ := by
    rw [← map_mul, ← map_sub]
    exact congrArg ρ (subst_pair_formalIntercept_eq_inl W h₁ h₂)
  have hwTeq : ρ wT = ρ Λp * ρ Tp + ρ Np := by
    have h := congrArg ρ (subst_pair_formalThirdRoot_formalW W h₁ h₂)
    simp only [map_add, map_mul] at h
    exact h
  have hT₃ : (1 + (fracCurve W σ KK).a₂ * ρ Λp + (fracCurve W σ KK).a₄ * ρ Λp ^ 2 +
      (fracCurve W σ KK).a₆ * ρ Λp ^ 3) * (ρ Tp + ρ q₁ + ρ q₂) =
      -((fracCurve W σ KK).a₁ * ρ Λp + (fracCurve W σ KK).a₂ * ρ Np +
        (fracCurve W σ KK).a₃ * ρ Λp ^ 2 + 2 * (fracCurve W σ KK).a₄ * ρ Λp * ρ Np +
        3 * (fracCurve W σ KK).a₆ * ρ Λp ^ 2 * ρ Np) := by
    have h := congrArg ρ (subst_pair_formalThirdRoot_relation W h₁ h₂)
    simp only [map_add, map_mul, map_neg, map_pow, map_one, map_ofNat] at h
    simpa [fracCurve, MvPowerSeries.c_eq_algebraMap] using h
  
  have hA : (1 + (fracCurve W σ KK).a₂ * ρ Λp + (fracCurve W σ KK).a₄ * ρ Λp ^ 2 +
      (fracCurve W σ KK).a₆ * ρ Λp ^ 3) ≠ 0 := by
    intro h
    refine subst_pair_thirdRootDenom_ne_zero W h₁ h₂ (hinj ?_)
    simpa [fracCurve, MvPowerSeries.c_eq_algebraMap, map_zero] using h
  have hTp0 : Tp ≠ 0 := subst_pair_formalThirdRoot_ne_zero W h₁ h₂ hN
  have hw₁0 : ρ w₁ ≠ 0 := W.algebraMap_subst_formalW_ne_zero h₁ hq₁0
  have hw₂0 : ρ w₂ ≠ 0 := W.algebraMap_subst_formalW_ne_zero h₂ hq₂0
  have hTc : constantCoeff Tp = 0 := constantCoeff_subst_pair_formalThirdRoot W h₁ h₂
  have hwT0 : ρ wT ≠ 0 := W.algebraMap_subst_formalW_ne_zero hTc hTp0
  have hxρ : ρ q₁ * ρ w₂ - ρ q₂ * ρ w₁ ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_sub]
    exact fun h ↦ hx (hinj (by rw [h, map_zero]))
  
  have hwq₁ := by
    simpa [wEquationRHS_def] using
      W.algebraMap_subst_formalW_wEquation (KK := KK)
        (PowerSeries.HasSubst.of_constantCoeff_zero h₁)
  have hwq₂ := by
    simpa [wEquationRHS_def] using
      W.algebraMap_subst_formalW_wEquation (KK := KK)
        (PowerSeries.HasSubst.of_constantCoeff_zero h₂)
  
  have hns₁ := chord_point_nonsingular (fracCurve W σ KK) hwq₁ hw₁0 hΔ
  have hns₂ := chord_point_nonsingular (fracCurve W σ KK) hwq₂ hw₂0 hΔ
  obtain ⟨h₃, hadd⟩ := chord_point_add (fracCurve W σ KK) hwq₁ hwq₂ hslope hNint hT₃ hwTeq hA
    hwT0 hxρ hns₁ hns₂
  rw [W.thetaPoint_eq_some hΔ h₁ hq₁0 hns₁, W.thetaPoint_eq_some hΔ h₂ hq₂0 hns₂]
  exact ⟨h₃, hadd⟩
private theorem some_eq_thetaPoint_formalAdd (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ O} (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hN : subst (pairSubstitution q₁ q₂)
      (formalIntercept W) ≠ 0)
    (hF : constantCoeff (subst (pairSubstitution q₁ q₂) (formalAdd W)) = 0)
    (hF0 : subst (pairSubstitution q₁ q₂)
      (formalAdd W) ≠ 0)
    {Tp : MvPowerSeries σ O} (hTp : Tp = subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
    (h₃ : (fracCurve W σ KK).toAffine.Nonsingular
      (algebraMap (MvPowerSeries σ O) KK Tp /
        algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst Tp (formalW W)))
      ((1 - (fracCurve W σ KK).a₁ * algebraMap (MvPowerSeries σ O) KK Tp -
        (fracCurve W σ KK).a₃ *
          algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst Tp (formalW W))) /
        algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst Tp (formalW W)))) :
    Affine.Point.some _ _ h₃ = W.thetaPoint hΔ hF hF0 := by
  classical
  subst hTp
  
  revert h₃
  set ρ := algebraMap (MvPowerSeries σ O) KK
  set Tp := subst (pairSubstitution q₁ q₂) (formalThirdRoot W)
  set wT := PowerSeries.subst Tp (formalW W)
  intro h₃
  have hTp0 : Tp ≠ 0 := subst_pair_formalThirdRoot_ne_zero W h₁ h₂ hN
  have hTc : constantCoeff Tp = 0 := constantCoeff_subst_pair_formalThirdRoot W h₁ h₂
  have hwT0 : ρ wT ≠ 0 := W.algebraMap_subst_formalW_ne_zero hTc hTp0
  
  set sp := PowerSeries.subst Tp (PowerSeries.invOfUnit (formalInverseDenom W) 1)
  have hu : ρ (PowerSeries.subst Tp (formalInverseDenom W)) * ρ sp = 1 := by
    rw [← map_mul, ← map_one ρ]
    exact congrArg ρ (subst_pair_formalInverseDenom_mul W h₁ h₂)
  have hsp0 := right_ne_zero_of_mul_eq_one hu
  have hueq : ρ (PowerSeries.subst Tp (formalInverseDenom W)) =
      1 - (fracCurve W σ KK).a₁ * ρ Tp - (fracCurve W σ KK).a₃ * ρ wT := by
    have h := congrArg ρ (subst_pair_formalInverseDenom_eq W h₁ h₂)
    simp only [map_sub, map_mul, map_one, MvPowerSeries.c_eq_algebraMap] at h
    exact h
  have hFeq : ρ (subst (pairSubstitution q₁ q₂) (formalAdd W)) = -(ρ Tp * ρ sp) := by
    have h := congrArg ρ (subst_pair_formalAdd_eq W h₁ h₂)
    simp only [map_neg, map_mul] at h
    exact h
  have hwFeq : ρ (PowerSeries.subst (subst (pairSubstitution q₁ q₂) (formalAdd W)) (formalW W))
      = -(ρ wT * ρ sp) := by
    have h := congrArg ρ (subst_pair_formalW_formalAdd W h₁ h₂)
    simp only [map_neg, map_mul] at h
    exact h
  rw [thetaPoint]
  simp only [Affine.Point.some.injEq]
  constructor
  · rw [hFeq, hwFeq]
    field_simp
  · rw [hwFeq, div_eq_div_iff hwT0 (neg_ne_zero.mpr (mul_ne_zero hwT0 hsp0))]
    linear_combination (-(ρ wT)) * hu + (ρ wT * ρ sp) * hueq
variable [DecidableEq KK] in
private theorem thetaPoint_add (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ O} (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0)
    (hN : subst (pairSubstitution q₁ q₂)
      (formalIntercept W) ≠ 0)
    (hx : q₁ * PowerSeries.subst q₂ (formalW W) - q₂ * PowerSeries.subst q₁ (formalW W) ≠ 0)
    (hF : constantCoeff (subst (pairSubstitution q₁ q₂) (formalAdd W)) = 0)
    (hF0 : subst (pairSubstitution q₁ q₂)
      (formalAdd W) ≠ 0) :
    W.thetaPoint hΔ h₁ hq₁0 + W.thetaPoint hΔ h₂ hq₂0 = W.thetaPoint hΔ hF hF0 := by
  classical
  obtain ⟨h₃, hadd⟩ := thetaPoint_add_eq_some W hΔ h₁ h₂ hq₁0 hq₂0 hN hx rfl
  exact hadd.trans (some_eq_thetaPoint_formalAdd W hΔ h₁ h₂ hN hF hF0 rfl h₃)
private theorem thetaPoint_neg (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q : MvPowerSeries σ O} (hq : constantCoeff q = 0) (hq0 : q ≠ 0)
    (hi : constantCoeff (PowerSeries.subst q (formalInverse W)) = 0)
    (hi0 : PowerSeries.subst q (formalInverse W) ≠ 0) :
    W.thetaPoint hΔ hi hi0 = -W.thetaPoint hΔ hq hq0 := by
  classical
  set ρ := algebraMap (MvPowerSeries σ O) KK with hρ
  have hs : PowerSeries.HasSubst q := PowerSeries.HasSubst.of_constantCoeff_zero hq
  
  have hu := congrArg ρ (W.subst_formalInverseDenom_mul hs)
  have hIeq := congrArg ρ (W.subst_formalInverse_eq hs)
  have hwIeq := congrArg ρ (W.subst_formalW_subst_formalInverse hs)
  simp only [map_neg, map_mul, map_one] at hu hIeq hwIeq
  have hsp0 := right_ne_zero_of_mul_eq_one hu
  have hueq : ρ (PowerSeries.subst q (formalInverseDenom W)) =
      1 - (fracCurve W σ KK).a₁ * ρ q -
        (fracCurve W σ KK).a₃ * ρ (PowerSeries.subst q (formalW W)) := by
    have h := congrArg ρ (W.subst_formalInverseDenom_eq hs)
    simp only [map_sub, map_mul, map_one, MvPowerSeries.c_eq_algebraMap] at h
    exact h
  have hw0 : ρ (PowerSeries.subst q (formalW W)) ≠ 0 :=
    W.algebraMap_subst_formalW_ne_zero hq hq0
  simp only [thetaPoint, Affine.Point.neg_some, Affine.Point.some.injEq]
  simp only [← hρ]
  constructor
  · rw [hIeq, hwIeq]
    field_simp
  · rw [hwIeq, Affine.negY]
    field_simp
    linear_combination
      ρ (PowerSeries.subst q (PowerSeries.invOfUnit (formalInverseDenom W) 1)) * hueq - hu
private theorem thetaPoint_inj (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ O} (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0)
    (h : W.thetaPoint hΔ h₁ hq₁0 = W.thetaPoint hΔ h₂ hq₂0) : q₁ = q₂ := by
  classical
  set ρ := algebraMap (MvPowerSeries σ O) KK with hρ
  have hinj : Function.Injective ρ := IsFractionRing.injective (MvPowerSeries σ O) KK
  simp only [thetaPoint, Affine.Point.some.injEq] at h
  simp only [← hρ] at h
  have hw₁0 : ρ (PowerSeries.subst q₁ (formalW W)) ≠ 0 :=
    W.algebraMap_subst_formalW_ne_zero h₁ hq₁0
  have hw₂0 : ρ (PowerSeries.subst q₂ (formalW W)) ≠ 0 :=
    W.algebraMap_subst_formalW_ne_zero h₂ hq₂0
  have hw : ρ (PowerSeries.subst q₁ (formalW W)) = ρ (PowerSeries.subst q₂ (formalW W)) := by
    have h2 := h.2
    field_simp at h2
    linear_combination h2
  refine hinj ?_
  have h1 := h.1
  rw [div_eq_div_iff hw₁0 hw₂0, hw] at h1
  exact mul_right_cancel₀ hw₂0 h1
private theorem pair_intercept_ne_zero_of_ne (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ O} (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0) (hne₁ : q₁ ≠ q₂)
    (hne₂ : q₁ ≠ PowerSeries.subst q₂ (formalInverse W)) :
    subst (pairSubstitution q₁ q₂)
      (formalIntercept W) ≠ 0 := by
  have := IsDomain.of_faithfulSMul (MvPowerSeries σ O) KK
  have := MvPowerSeries.isDomain_of_isDomain (σ := σ) (R := O)
  classical
  intro h0
  set ρ := algebraMap (MvPowerSeries σ O) KK
  have hs₂ : PowerSeries.HasSubst q₂ := PowerSeries.HasSubst.of_constantCoeff_zero h₂
  
  have hqw : q₁ * PowerSeries.subst q₂ (formalW W) -
      q₂ * PowerSeries.subst q₁ (formalW W) = 0 := by
    rw [subst_pair_formalIntercept_mul_sub W h₁ h₂, h0, zero_mul]
  have hw₁0 : ρ (PowerSeries.subst q₁ (formalW W)) ≠ 0 :=
    W.algebraMap_subst_formalW_ne_zero h₁ hq₁0
  have hw₂0 : ρ (PowerSeries.subst q₂ (formalW W)) ≠ 0 :=
    W.algebraMap_subst_formalW_ne_zero h₂ hq₂0
  have hx : ρ q₁ / ρ (PowerSeries.subst q₁ (formalW W)) =
      ρ q₂ / ρ (PowerSeries.subst q₂ (formalW W)) := by
    rw [div_eq_div_iff hw₁0 hw₂0, ← map_mul, ← map_mul]
    exact congrArg ρ (by linear_combination hqw)
  
  have hxr : (W.thetaPoint hΔ h₁ hq₁0).xRep = (W.thetaPoint hΔ h₂ hq₂0).xRep := by
    simp only [thetaPoint, Affine.Point.xRep_some, Matrix.vecCons_inj, and_true]
    exact hx
  have hcase := Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxr
  
  have hs0 := right_ne_zero_of_mul_eq_one (W.subst_formalInverseDenom_mul hs₂)
  have hi : constantCoeff (PowerSeries.subst q₂ (formalInverse W)) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero h₂ (formalInverse W) (constantCoeff_formalInverse W)
  have hi0 : PowerSeries.subst q₂ (formalInverse W) ≠ 0 := by
    rw [W.subst_formalInverse_eq hs₂]
    exact neg_ne_zero.mpr (mul_ne_zero hq₂0 hs0)
  rcases hcase with hc | hc
  · exact hne₁ (W.thetaPoint_inj hΔ h₁ h₂ hq₁0 hq₂0 hc)
  · rw [← W.thetaPoint_neg hΔ h₂ hq₂0 hi hi0] at hc
    exact hne₂ (W.thetaPoint_inj hΔ h₁ hi hq₁0 hi0 hc)
variable [DecidableEq KK] in
private theorem thetaPoint_add_of_ne (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ O} (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0) (hne₁ : q₁ ≠ q₂)
    (hne₂ : q₁ ≠ PowerSeries.subst q₂ (formalInverse W))
    (hF : constantCoeff (subst (pairSubstitution q₁ q₂) (formalAdd W)) = 0)
    (hF0 : subst (pairSubstitution q₁ q₂)
      (formalAdd W) ≠ 0) :
    W.thetaPoint hΔ h₁ hq₁0 + W.thetaPoint hΔ h₂ hq₂0 = W.thetaPoint hΔ hF hF0 := by
  have := IsDomain.of_faithfulSMul (MvPowerSeries σ O) KK
  have := MvPowerSeries.isDomain_of_isDomain (σ := σ) (R := O)
  have hN := W.pair_intercept_ne_zero_of_ne hΔ h₁ h₂ hq₁0 hq₂0 hne₁ hne₂
  refine W.thetaPoint_add hΔ h₁ h₂ hq₁0 hq₂0 hN ?_ hF hF0
  rw [subst_pair_formalIntercept_mul_sub W h₁ h₂]
  exact mul_ne_zero hN (sub_ne_zero.mpr hne₁)
variable [DecidableEq KK] in
theorem thetaPoint_add_of_subst_separates (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {g : σ → MvPowerSeries Unit O} (hg : HasSubst g)
    {q₁ q₂ : MvPowerSeries σ O} (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0)
    (hg₁ : subst g q₁ = PowerSeries.X) (hg₂ : subst g q₂ = 0)
    (hF : constantCoeff (subst (pairSubstitution q₁ q₂) (formalAdd W)) = 0)
    (hF0 : subst (pairSubstitution q₁ q₂)
      (formalAdd W) ≠ 0) :
    W.thetaPoint hΔ h₁ hq₁0 + W.thetaPoint hΔ h₂ hq₂0 = W.thetaPoint hΔ hF hF0 := by
  have := IsDomain.of_faithfulSMul (MvPowerSeries σ O) KK
  have := MvPowerSeries.isDomain_of_isDomain (σ := σ) (R := O)
  exact W.thetaPoint_add_of_ne hΔ h₁ h₂ hq₁0 hq₂0 (ne_of_subst_eq_X_of_subst_eq_zero hg₁ hg₂)
    (ne_of_subst_eq_X_of_subst_eq_zero hg₁ (subst_subst_formalInverse_eq_zero W hg h₂ hg₂)) hF hF0
theorem fracCurve_Δ_ne_zero (hΔ : W.Δ ≠ 0) : (fracCurve W σ KK).Δ ≠ 0 := by
  rw [fracCurve_def, map_Δ, RingHom.comp_apply,
    map_ne_zero_iff _ (IsFractionRing.injective (MvPowerSeries σ O) KK), ← c_eq_algebraMap,
    map_ne_zero_iff _ C_injective]
  exact hΔ
private theorem subst_formalAdd_assoc_of_subst_separates (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {g g' : σ → MvPowerSeries Unit O} (hg : HasSubst g) (hg' : HasSubst g')
    {q₁ q₂ q₃ : MvPowerSeries σ O} (hc₁ : constantCoeff q₁ = 0) (hc₂ : constantCoeff q₂ = 0)
    (hc₃ : constantCoeff q₃ = 0) (h10 : q₁ ≠ 0) (h20 : q₂ ≠ 0) (h30 : q₃ ≠ 0)
    (hg1 : subst g q₁ = PowerSeries.X) (hg2 : subst g q₂ = 0) (hg3 : subst g q₃ = 0)
    (hg'2 : subst g' q₂ = PowerSeries.X) (hg'3 : subst g' q₃ = 0) :
    subst (pairSubstitution (subst (pairSubstitution q₁ q₂) (formalAdd W)) q₃) (formalAdd W) =
      subst (pairSubstitution q₁ (subst (pairSubstitution q₂ q₃) (formalAdd W))) (formalAdd W) := by
  have := IsDomain.of_faithfulSMul (MvPowerSeries σ O) KK
  have := MvPowerSeries.isDomain_of_isDomain (σ := σ) (R := O)
  classical
  
  set F₁₂ := subst (pairSubstitution q₁ q₂) (formalAdd W)
  set F₂₃ := subst (pairSubstitution q₂ q₃) (formalAdd W)
  have hF₁₂c : constantCoeff F₁₂ = 0 := constantCoeff_subst_pair_formalAdd W hc₁ hc₂
  have hF₂₃c : constantCoeff F₂₃ = 0 := constantCoeff_subst_pair_formalAdd W hc₂ hc₃
  have hgF₁₂ : subst g F₁₂ = PowerSeries.X := subst_subst_pair_formalAdd_eq_X W hg hc₁ hc₂ hg1 hg2
  have hgF₂₃ : subst g F₂₃ = 0 := subst_subst_pair_formalAdd_eq_zero W hg hc₂ hc₃ hg2 hg3
  
  have hF₁₂0 : F₁₂ ≠ 0 := subst_pair_formalAdd_ne_zero W hg hc₁ hc₂ hg1 hg2
  have hF₂₃0 : F₂₃ ≠ 0 := subst_pair_formalAdd_ne_zero W hg' hc₂ hc₃ hg'2 hg'3
  
  have hLc := constantCoeff_subst_eq_zero (hasSubst_pair hF₁₂c hc₃)
    (by rintro (j | j) <;> simp [hF₁₂c, hc₃]) (constantCoeff_formalAdd W)
  have hRc := constantCoeff_subst_eq_zero (hasSubst_pair hc₁ hF₂₃c)
    (by rintro (j | j) <;> simp [hF₂₃c, hc₁]) (constantCoeff_formalAdd W)
  have hL0 := subst_pair_formalAdd_ne_zero W hg hF₁₂c hc₃ hgF₁₂ hg3
  have hR0 := subst_pair_formalAdd_ne_zero W hg hc₁ hF₂₃c hg1 hgF₂₃
  
  
  have e₁₂ := thetaPoint_add_of_subst_separates W hΔ hg hc₁ hc₂ h10 h20 hg1 hg2 hF₁₂c hF₁₂0
  have e₂₃ := thetaPoint_add_of_subst_separates W hΔ hg' hc₂ hc₃ h20 h30 hg'2 hg'3 hF₂₃c hF₂₃0
  have eL := thetaPoint_add_of_subst_separates W hΔ hg hF₁₂c hc₃ hF₁₂0 h30 hgF₁₂ hg3 hLc hL0
  have eR := thetaPoint_add_of_subst_separates W hΔ hg hc₁ hF₂₃c h10 hF₂₃0 hg1 hgF₂₃ hRc hR0
  have hpts : W.thetaPoint hΔ hLc hL0 = W.thetaPoint hΔ hRc hR0 := by
    rw [← eL, ← e₁₂, ← eR, ← e₂₃, add_assoc]
  exact thetaPoint_inj W hΔ hLc hRc hL0 hR0 hpts
private theorem assoc_formalAdd_universal :
    subst (pairSubstitution
        (subst (pairSubstitution (X (Sum.inl ()) :
            MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial Coeff ℤ))
          (X (Sum.inr (Sum.inl ())))) (formalAdd Universal.curve))
        (X (Sum.inr (Sum.inr ()))))
      (formalAdd Universal.curve) =
    subst (pairSubstitution (X (Sum.inl ()) :
        MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial Coeff ℤ))
        (subst (pairSubstitution (X (Sum.inr (Sum.inl ()))) (X (Sum.inr (Sum.inr ()))))
          (formalAdd Universal.curve)))
      (formalAdd Universal.curve) := by
  classical
  set R := MvPolynomial Coeff ℤ
  set KK := FractionRing (MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R)
  have hΔ := fracCurve_Δ_ne_zero Universal.curve (σ := Unit ⊕ Unit ⊕ Unit) (KK := KK)
    Universal.curve_Δ_ne_zero
  have h10 : (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) ≠ 0 :=
    nonZeroDivisors.ne_zero X_mem_nonzeroDivisors
  have h20 : (X (Sum.inr (Sum.inl ())) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) ≠ 0 :=
    nonZeroDivisors.ne_zero X_mem_nonzeroDivisors
  have h30 : (X (Sum.inr (Sum.inr ())) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) ≠ 0 :=
    nonZeroDivisors.ne_zero X_mem_nonzeroDivisors
  
  have hχ1 := subst_coordSpecialize_X_self (O := R) (Sum.inl () : Unit ⊕ Unit ⊕ Unit)
  have hχ2 := subst_coordSpecialize_X_of_ne (O := R)
    (i := (Sum.inl () : Unit ⊕ Unit ⊕ Unit)) (j := Sum.inr (Sum.inl ())) (by simp)
  have hχ3 := subst_coordSpecialize_X_of_ne (O := R)
    (i := (Sum.inl () : Unit ⊕ Unit ⊕ Unit)) (j := Sum.inr (Sum.inr ())) (by simp)
  
  have hχ'2 := subst_coordSpecialize_X_self (O := R) (Sum.inr (Sum.inl ()) : Unit ⊕ Unit ⊕ Unit)
  have hχ'3 := subst_coordSpecialize_X_of_ne (O := R)
    (i := (Sum.inr (Sum.inl ()) : Unit ⊕ Unit ⊕ Unit)) (j := Sum.inr (Sum.inr ())) (by simp)
  exact subst_formalAdd_assoc_of_subst_separates Universal.curve hΔ (hasSubst_coordSpecialize _)
    (hasSubst_coordSpecialize _) (constantCoeff_X _) (constantCoeff_X _) (constantCoeff_X _)
    h10 h20 h30 hχ1 hχ2 hχ3 hχ'2 hχ'3
theorem formalAdd_assoc :
    subst (pairSubstitution
        (subst (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) O)
          (X (Sum.inr (Sum.inl ())))) (formalAdd W))
        (X (Sum.inr (Sum.inr ()))))
      (formalAdd W) =
    subst (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) O)
        (subst (pairSubstitution (X (Sum.inr (Sum.inl ()))) (X (Sum.inr (Sum.inr ()))))
          (formalAdd W)))
      (formalAdd W) := by
  have h := congrArg (MvPowerSeries.map W.specialize) assoc_formalAdd_universal
  rw [MvPowerSeries.map_subst (hasSubst_pair
      (constantCoeff_subst_pair_formalAdd Universal.curve (constantCoeff_X _)
        (constantCoeff_X _)) (constantCoeff_X _)),
    MvPowerSeries.map_subst (hasSubst_pair (constantCoeff_X _)
      (constantCoeff_subst_pair_formalAdd Universal.curve (constantCoeff_X _)
        (constantCoeff_X _))),
    ← map_formalAdd] at h
  refine .trans ?_ (.trans h ?_)
  all_goals
    congr 1
    · funext i
      rcases i with u | u <;> simp [map_subst_pair_X_formalAdd, map_specialize]
    · simp [map_specialize]
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Inverse
section
namespace WeierstrassCurve
open MvPowerSeries
variable {O : Type*} [CommRing O] (W : WeierstrassCurve O)
theorem hasSubst_invPair :
    HasSubst (Sum.elim X (fun _ ↦ formalInverse W) : Unit ⊕ Unit → MvPowerSeries Unit O) :=
  hasSubst_pair (constantCoeff_X ()) (constantCoeff_formalInverse W)
private theorem invPair_eq :
    (Sum.elim X (fun _ ↦ formalInverse W) : Unit ⊕ Unit → MvPowerSeries Unit O) =
      pairSubstitution (X () : MvPowerSeries Unit O) (formalInverse W) :=
  funext fun j ↦ by rcases j with j | j <;> rfl
private theorem constantCoeff_subst_invPair_formalThirdRoot :
    constantCoeff (subst (Sum.elim X (fun _ ↦ formalInverse W) :
      Unit ⊕ Unit → MvPowerSeries Unit O) (formalThirdRoot W)) = 0 := by
  rw [invPair_eq]
  exact constantCoeff_subst_pair_formalThirdRoot W (constantCoeff_X ())
    (constantCoeff_formalInverse W)
private theorem subst_invPair_formalIntercept_mul :
    subst (Sum.elim X (fun _ ↦ formalInverse W) : Unit ⊕ Unit → MvPowerSeries Unit O)
        (formalIntercept W) * (formalInverse W - X ()) = 0 := by
  
  
  have hi₁ := subst_pair_formalIntercept_eq_inl W (constantCoeff_X ())
    (constantCoeff_formalInverse W)
  have hi₂ := subst_pair_formalIntercept_eq_inr W (constantCoeff_X ())
    (constantCoeff_formalInverse W)
  rw [← invPair_eq,
    show PowerSeries.subst (X () : MvPowerSeries Unit O) (formalW W) = formalW W from
      PowerSeries.X_subst (formalW W)] at hi₁
  rw [← invPair_eq, subst_formalInverse_formalW W] at hi₂
  
  
  have hd : formalInverse W = -(X () * PowerSeries.invOfUnit (formalInverseDenom W) 1) :=
    formalInverse_def W
  linear_combination formalInverse W * hi₁ - X () * hi₂ + formalW W * hd
private theorem formalInverse_ne_X (h2 : (2 : O) ≠ 0) : formalInverse W ≠ X () := by
  intro h
  
  
  have h1 : PowerSeries.coeff 1 (formalInverse W) = PowerSeries.coeff 1 PowerSeries.X :=
    congrArg (PowerSeries.coeff 1) h
  rw [formalInverse_def, map_neg, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_invOfUnit,
    PowerSeries.coeff_one_X] at h1
  simp only [inv_one, Units.val_one] at h1
  exact h2 (by linear_combination -h1)
section Domain
variable [IsDomain O]
private theorem subst_invPair_formalIntercept (hne : formalInverse W ≠ X ()) :
    subst (Sum.elim X (fun _ ↦ formalInverse W) : Unit ⊕ Unit → MvPowerSeries Unit O)
      (formalIntercept W) = 0 :=
  (mul_eq_zero.mp (subst_invPair_formalIntercept_mul W)).resolve_right (sub_ne_zero.mpr hne)
omit [IsDomain O] in
private theorem invPair_vieta_cofactor_absurd (h2 : (2 : O) ≠ 0)
    {Lp Tp : MvPowerSeries Unit O} (hTc : constantCoeff Tp = 0)
    (hslope : Lp * (formalInverse W - X ()) =
      -(formalW W * PowerSeries.invOfUnit (formalInverseDenom W) 1) - formalW W)
    (hrel : (1 + C W.a₂ * Lp + C W.a₄ * Lp ^ 2 + C W.a₆ * Lp ^ 3) *
        (Tp + X () + formalInverse W) =
      -(C W.a₁ * Lp + C W.a₂ * 0 + C W.a₃ * Lp ^ 2 + 2 * C W.a₄ * Lp * 0 +
        3 * C W.a₆ * Lp ^ 2 * 0))
    (hbranch : Lp - Tp ^ 2 - C W.a₁ * Lp * Tp - C W.a₂ * Lp * Tp ^ 2 - C W.a₃ * Lp ^ 2 * Tp -
      C W.a₄ * Lp ^ 2 * Tp ^ 2 - C W.a₆ * Lp ^ 3 * Tp ^ 2 = 0) : False := by
  set d := PowerSeries.invOfUnit (formalInverseDenom W) 1 with hddef
  have hd : formalInverse W = -(X () * d) := formalInverse_def W
  have hcontr : formalW W * (d + 1) =
      (1 + C W.a₂ * Lp + C W.a₄ * Lp ^ 2 + C W.a₆ * Lp ^ 3) * Tp *
        (X () + formalInverse W) * (formalInverse W - X ()) := by
    linear_combination hslope - (formalInverse W - X ()) * hbranch -
      (formalInverse W - X ()) * Tp * hrel
  have hdvd : (X () : MvPowerSeries Unit O) ^ 4 ∣
      (1 + C W.a₂ * Lp + C W.a₄ * Lp ^ 2 + C W.a₆ * Lp ^ 3) * Tp *
        (X () + formalInverse W) * (formalInverse W - X ()) := by
    have d1 : (X () : MvPowerSeries Unit O) ∣ Tp := PowerSeries.X_dvd_iff.mpr hTc
    have d2 : (X () : MvPowerSeries Unit O) ^ 2 ∣ X () + formalInverse W := by
      have h1d : (X () : MvPowerSeries Unit O) ∣ 1 - d :=
        PowerSeries.X_dvd_iff.mpr (by simp [hddef])
      obtain ⟨c, hc⟩ := h1d
      exact ⟨c, by rw [hd]; linear_combination X () * hc⟩
    have d3 : (X () : MvPowerSeries Unit O) ∣ formalInverse W - X () := ⟨-d - 1, by rw [hd]; ring⟩
    
    have hsplit : (X () : MvPowerSeries Unit O) ^ 4 = X () * X () ^ 2 * X () := by ring
    rw [hsplit]
    exact mul_dvd_mul (mul_dvd_mul (Dvd.dvd.mul_left d1 _) d2) d3
  have h3 := congrArg (PowerSeries.coeff 3) hcontr
  rw [PowerSeries.X_pow_dvd_iff.mp hdvd 3 (by lia), formalW_eq_X_pow_mul_formalU,
    mul_assoc, PowerSeries.coeff_X_pow_mul'] at h3
  simp only [le_refl, ↓reduceIte, Nat.sub_self] at h3
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_formalU,
    map_add, map_one, one_mul, hddef, PowerSeries.constantCoeff_invOfUnit] at h3
  simp only [inv_one, Units.val_one] at h3
  exact h2 (by linear_combination h3)
private theorem subst_invPair_formalThirdRoot_of_isDomain (h2 : (2 : O) ≠ 0) :
    subst (Sum.elim X (fun _ ↦ formalInverse W) : Unit ⊕ Unit → MvPowerSeries Unit O)
      (formalThirdRoot W) = 0 := by
  have hNp := subst_invPair_formalIntercept W (formalInverse_ne_X W h2)
  
  
  have hOL := subst_pair_formalThirdRoot_formalW W (constantCoeff_X ())
    (constantCoeff_formalInverse W)
  have hrel := subst_pair_formalThirdRoot_relation W (constantCoeff_X ())
    (constantCoeff_formalInverse W)
  have hslope := subst_pair_formalSlope_mul W (constantCoeff_X ())
    (constantCoeff_formalInverse W)
  rw [← invPair_eq] at hOL hrel
  rw [← invPair_eq, subst_formalInverse_formalW W,
    show PowerSeries.subst (X () : MvPowerSeries Unit O) (formalW W) = formalW W from
      PowerSeries.X_subst (formalW W)] at hslope
  have hTc := constantCoeff_subst_invPair_formalThirdRoot W
  have hfix := subst_formalW_wEquation W (PowerSeries.HasSubst.of_constantCoeff_zero hTc)
  rw [hNp, add_zero] at hOL
  rw [hNp] at hrel
  
  
  have hC : ∀ a : O, algebraMap O (MvPowerSeries Unit O) a = C a := fun _ ↦ rfl
  rw [wEquationRHS_def] at hfix
  simp only [hC] at hfix
  set Lp := subst (Sum.elim X (fun _ ↦ formalInverse W) :
    Unit ⊕ Unit → MvPowerSeries Unit O) (formalSlope W)
  set Tp := subst (Sum.elim X (fun _ ↦ formalInverse W) :
    Unit ⊕ Unit → MvPowerSeries Unit O) (formalThirdRoot W)
  
  
  rw [show subst (fun _ : Unit ↦ Tp) (formalW W) = PowerSeries.subst Tp (formalW W) from rfl] at hOL
  set wT := PowerSeries.subst Tp (formalW W)
  have hTP : Tp * (Lp - Tp ^ 2 - C W.a₁ * Lp * Tp - C W.a₂ * Lp * Tp ^ 2 -
      C W.a₃ * Lp ^ 2 * Tp - C W.a₄ * Lp ^ 2 * Tp ^ 2 - C W.a₆ * Lp ^ 3 * Tp ^ 2) = 0 := by
    linear_combination hfix - (1 - C W.a₁ * Tp - C W.a₂ * Tp ^ 2 - C W.a₃ * (Lp * Tp + wT) -
      C W.a₄ * Tp * (Lp * Tp + wT) - C W.a₆ * (Lp ^ 2 * Tp ^ 2 + Lp * Tp * wT + wT ^ 2)) * hOL
  exact (mul_eq_zero.mp hTP).resolve_right
    fun hbranch ↦ invPair_vieta_cofactor_absurd W h2 hTc hslope hrel hbranch
end Domain
@[simp]
theorem subst_invPair_formalThirdRoot :
    subst (Sum.elim X (fun _ ↦ formalInverse W) : Unit ⊕ Unit → MvPowerSeries Unit O)
      (formalThirdRoot W) = 0 := by
  conv_lhs => rw [← W.map_specialize]
  rw [map_formalThirdRoot, map_formalInverse]
  have hfam : (Sum.elim X (fun _ ↦ PowerSeries.map W.specialize (formalInverse Universal.curve)) :
        Unit ⊕ Unit → MvPowerSeries Unit O) =
      fun i ↦ MvPowerSeries.map W.specialize
        (Sum.elim X (fun _ ↦ formalInverse Universal.curve) i) := by
    funext i
    
    
    cases i <;> simp [PowerSeries.map]
  rw [hfam, ← MvPowerSeries.map_subst (hasSubst_invPair Universal.curve),
    subst_invPair_formalThirdRoot_of_isDomain Universal.curve two_ne_zero, map_zero]
@[simp]
theorem subst_invPair_formalAdd :
    subst (Sum.elim X (fun _ ↦ formalInverse W) : Unit ⊕ Unit → MvPowerSeries Unit O)
      (formalAdd W) = 0 := by
  rw [formalAdd_def, subst_comp_subst_apply (hasSubst_formalThirdRoot W) (hasSubst_invPair W)]
  
  have hT : (fun _ : Unit ↦ subst (Sum.elim X (fun _ ↦ formalInverse W) :
        Unit ⊕ Unit → MvPowerSeries Unit O) (formalThirdRoot W)) =
      fun _ : Unit ↦ (0 : MvPowerSeries Unit O) :=
    funext fun _ ↦ subst_invPair_formalThirdRoot W
  rw [hT]
  exact PowerSeries.subst_zero_of_constantCoeff_zero (constantCoeff_formalInverse W)
end WeierstrassCurve
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Basic
section
namespace WeierstrassCurve
open MvPowerSeries TauCeti
variable {R : Type*} [CommRing R]
noncomputable def formalGroup (W : WeierstrassCurve R) : FormalGroup R where
  toPowerSeries := rename unitSumUnitEquivFinTwo (formalAdd W)
  zero_constantCoeff := by simp
  lin_coeff_X := coeff_single_zero_rename_unitSumUnitEquivFinTwo_formalAdd W
  lin_coeff_Y := coeff_single_one_rename_unitSumUnitEquivFinTwo_formalAdd W
  assoc := rename_unitSumUnitEquivFinTwo_assoc (formalAdd W) (constantCoeff_formalAdd W)
    (formalAdd_assoc W)
@[simp]
theorem formalGroup_toPowerSeries (W : WeierstrassCurve R) :
    (formalGroup W).toPowerSeries = rename unitSumUnitEquivFinTwo (formalAdd W) :=
  by simp [formalGroup]
end WeierstrassCurve
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.TwoTorsion
section
namespace WeierstrassCurve.Affine
variable {R : Type*} [CommRing R]
theorem sub_negY (W : Affine R) (x y : R) : y - W.negY x y = W.polynomialY.evalEval x y := by
  rw [evalEval_polynomialY, negY]
  ring
variable {W : Affine R} {e t x y : R}
theorem evalEval_polynomialY_eq_zero_iff : W.polynomialY.evalEval x y = 0 ↔ y = W.negY x y := by
  rw [← W.sub_negY, sub_eq_zero]
end WeierstrassCurve.Affine
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.VariableChange
section
section
namespace WeierstrassCurve.Affine
section CommRing
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (C : VariableChange R)
private lemma u_mul_variableChange_a₁ : (C.u : R) * (C • W).a₁ = W.a₁ + 2 * C.s := by
  simp only [variableChange_a₁, Units.mul_inv_cancel_left]
private lemma u_pow_mul_variableChange_a₂ :
    (C.u : R) ^ 2 * (C • W).a₂ = W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2 := by
  simp only [variableChange_a₂, ← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv_cancel_left]
private lemma u_pow_mul_variableChange_a₃ :
    (C.u : R) ^ 3 * (C • W).a₃ = W.a₃ + C.r * W.a₁ + 2 * C.t := by
  simp only [variableChange_a₃, ← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv_cancel_left]
private lemma u_pow_mul_variableChange_a₄ :
    (C.u : R) ^ 4 * (C • W).a₄ = W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂
      - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t := by
  simp only [variableChange_a₄, ← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv_cancel_left]
private lemma u_pow_mul_variableChange_a₆ :
    (C.u : R) ^ 6 * (C • W).a₆ = W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3
      - C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁ := by
  simp only [variableChange_a₆, ← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv_cancel_left]
lemma variableChange_negY (x y : R) :
    W.toAffine.negY ((C.u : R) ^ 2 * x + C.r)
        ((C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x + C.t)
      = (C.u : R) ^ 3 * (C • W).toAffine.negY x y + (C.u : R) ^ 2 * C.s * x + C.t := by
  simp only [negY]
  linear_combination (C.u : R) ^ 2 * x * u_mul_variableChange_a₁ W C
    + u_pow_mul_variableChange_a₃ W C
lemma variableChange_addX (x₁ x₂ ℓ : R) :
    W.toAffine.addX ((C.u : R) ^ 2 * x₁ + C.r) ((C.u : R) ^ 2 * x₂ + C.r) ((C.u : R) * ℓ + C.s)
      = (C.u : R) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
  simp only [addX]
  linear_combination (-(C.u : R) * ℓ) * u_mul_variableChange_a₁ W C
    + u_pow_mul_variableChange_a₂ W C
lemma variableChange_negAddY (x₁ x₂ y₁ ℓ : R) :
    W.toAffine.negAddY ((C.u : R) ^ 2 * x₁ + C.r) ((C.u : R) ^ 2 * x₂ + C.r)
        ((C.u : R) ^ 3 * y₁ + (C.u : R) ^ 2 * C.s * x₁ + C.t) ((C.u : R) * ℓ + C.s)
      = (C.u : R) ^ 3 * (C • W).toAffine.negAddY x₁ x₂ y₁ ℓ
        + (C.u : R) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp only [negAddY, variableChange_addX]
  ring
lemma variableChange_addY (x₁ x₂ y₁ ℓ : R) :
    W.toAffine.addY ((C.u : R) ^ 2 * x₁ + C.r) ((C.u : R) ^ 2 * x₂ + C.r)
        ((C.u : R) ^ 3 * y₁ + (C.u : R) ^ 2 * C.s * x₁ + C.t) ((C.u : R) * ℓ + C.s)
      = (C.u : R) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ
        + (C.u : R) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp only [addY, variableChange_negAddY, variableChange_addX, variableChange_negY]
@[simp] lemma variableChange_equation (x y : R) :
    W.toAffine.Equation ((C.u : R) ^ 2 * x + C.r)
        ((C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x + C.t)
      ↔ (C • W).toAffine.Equation x y := by
  rw [equation_iff', equation_iff']
  refine (Eq.congr_left ?_).trans (C.u.isUnit.pow 6).mul_right_eq_zero
  linear_combination -(C.u : R) ^ 5 * x * y * u_mul_variableChange_a₁ W C
    + (C.u : R) ^ 4 * x ^ 2 * u_pow_mul_variableChange_a₂ W C
    - (C.u : R) ^ 3 * y * u_pow_mul_variableChange_a₃ W C
    + (C.u : R) ^ 2 * x * u_pow_mul_variableChange_a₄ W C + u_pow_mul_variableChange_a₆ W C
lemma variableChange_evalEval_polynomialY (x y : R) :
    W.toAffine.polynomialY.evalEval ((C.u : R) ^ 2 * x + C.r)
        ((C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x + C.t)
      = (C.u : R) ^ 3 * (C • W).toAffine.polynomialY.evalEval x y := by
  simp only [evalEval_polynomialY]
  linear_combination (-(C.u : R) ^ 2 * x) * u_mul_variableChange_a₁ W C
    - u_pow_mul_variableChange_a₃ W C
lemma variableChange_evalEval_polynomialX (x y : R) :
    W.toAffine.polynomialX.evalEval ((C.u : R) ^ 2 * x + C.r)
        ((C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x + C.t)
      = (C.u : R) ^ 4 * (C • W).toAffine.polynomialX.evalEval x y
        - C.s * ((C.u : R) ^ 3 * (C • W).toAffine.polynomialY.evalEval x y) := by
  simp only [evalEval_polynomialX, evalEval_polynomialY]
  linear_combination (-(C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x) * u_mul_variableChange_a₁ W C
    + (2 * (C.u : R) ^ 2 * x) * u_pow_mul_variableChange_a₂ W C
    + C.s * u_pow_mul_variableChange_a₃ W C + u_pow_mul_variableChange_a₄ W C
@[simp] lemma variableChange_nonsingular (x y : R) :
    W.toAffine.Nonsingular ((C.u : R) ^ 2 * x + C.r)
        ((C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x + C.t)
      ↔ (C • W).toAffine.Nonsingular x y := by
  rw [Nonsingular, Nonsingular, variableChange_equation, variableChange_evalEval_polynomialX,
    variableChange_evalEval_polynomialY, ← not_and_or, ← not_and_or,
    (C.u.isUnit.pow 3).mul_right_eq_zero]
  refine and_congr_right fun _ ↦ not_congr (and_congr_left fun hY ↦ ?_)
  rw [hY, mul_zero, mul_zero, sub_zero, (C.u.isUnit.pow 4).mul_right_eq_zero]
end CommRing
section Field
variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F)
private lemma variableChange_slope_of_Y_ne [DecidableEq F] {x y : F}
    (hy : y ≠ (C • W).toAffine.negY x y) :
    W.toAffine.slope ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      = (C.u : F) * (C • W).toAffine.slope x x y y + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hΦy : (C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t
      ≠ W.toAffine.negY ((C.u : F) ^ 2 * x + C.r)
          ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) := by
    rw [variableChange_negY]
    exact fun h ↦ hy (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination h))
  have hY : (C • W).toAffine.polynomialY.evalEval x y ≠ 0 :=
    mt evalEval_polynomialY_eq_zero_iff.1 hy
  rw [slope_of_Y_ne_eq_evalEval rfl hΦy, slope_of_Y_ne_eq_evalEval rfl hy,
    variableChange_evalEval_polynomialX, variableChange_evalEval_polynomialY]
  field
private lemma variableChange_slope_of_X_ne [DecidableEq F] {x₁ x₂ y₁ y₂ : F} (hx : x₁ ≠ x₂) :
    W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
        ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
      = (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hΦx : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
    simpa [mul_right_inj' (pow_ne_zero 2 hu)] using hx
  rw [W.toAffine.slope_of_X_ne hΦx, (C • W).toAffine.slope_of_X_ne hx]
  have h1 := sub_ne_zero.mpr hΦx
  have h2 := sub_ne_zero.mpr hx
  field
lemma variableChange_slope [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
        ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
      = (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  rcases eq_or_ne x₁ x₂ with rfl | hx
  · have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
    obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
    exact variableChange_slope_of_Y_ne W C hy
  · exact variableChange_slope_of_X_ne W C hx
end Field
end WeierstrassCurve.Affine
namespace WeierstrassCurve
variable {R : Type*} [CommRing R]
section Translate
variable (W : WeierstrassCurve R) (x y : R)
theorem variableChange_translate_a₃ :
    (VariableChange.mk 1 x 0 y • W).a₃ = W.toAffine.polynomialY.evalEval x y := by
  simp only [variableChange_a₃, inv_one, Units.val_one, one_pow, one_mul,
    Affine.evalEval_polynomialY]
  ring
theorem variableChange_translate_a₄ :
    (VariableChange.mk 1 x 0 y • W).a₄ = -W.toAffine.polynomialX.evalEval x y := by
  simp only [variableChange_a₄, inv_one, Units.val_one, one_pow, one_mul,
    Affine.evalEval_polynomialX]
  ring
theorem variableChange_translate_a₆ :
    (VariableChange.mk 1 x 0 y • W).a₆ = -W.toAffine.polynomial.evalEval x y := by
  simp only [variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul,
    Affine.evalEval_polynomial]
  ring
end Translate
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Basic
section
section
namespace WeierstrassCurve
variable {R : Type*} [CommRing R] (E : WeierstrassCurve R)
namespace VariableChange
variable {A : Type*} [CommRing A]
end VariableChange
variable (C : VariableChange R)
section Translate
variable (W : WeierstrassCurve R) (x y : R)
@[simp]
theorem variableChange_translate_Δ : (VariableChange.mk 1 x 0 y • W).Δ = W.Δ := by
  simp [variableChange_Δ]
end Translate
section BaseChange
variable (L : Type*) [CommRing L] [Algebra R L]
end BaseChange
end WeierstrassCurve
end
end

-- TauCeti.RingTheory.LocalRing.QuadraticDoubleRoot
section
namespace TauCeti.IsLocalRing
open _root_.IsLocalRing Polynomial
variable {R : Type*} [CommRing R] [IsLocalRing R]
theorem isUnit_two_mul_add_of_isUnit_sq_add_four_mul {a b t : R} (hd : IsUnit (a ^ 2 + 4 * b))
    (ht : t ^ 2 + a * t - b ∈ maximalIdeal R) : IsUnit (2 * t + a) := by
  by_contra h
  rw [← mem_nonunits_iff, ← mem_maximalIdeal] at h
  refine (mem_maximalIdeal _).1 ?_ hd
  rw [show a ^ 2 + 4 * b = (2 * t + a) ^ 2 - 4 * (t ^ 2 + a * t - b) by ring]
  exact sub_mem (Ideal.pow_mem_of_mem _ h 2 two_pos) (Ideal.mul_mem_left _ 4 ht)
variable [PerfectField (ResidueField R)]
theorem exists_add_two_mul_mem_maximalIdeal_and_sub_mul_sub_sq_mem_maximalIdeal {a b : R}
    (h : a ^ 2 + 4 * b ∈ maximalIdeal R) :
    ∃ s : R, a + 2 * s ∈ maximalIdeal R ∧ b - s * a - s ^ 2 ∈ maximalIdeal R := by
  have hd : discrim 1 (residue R a) (-residue R b) = 0 := by
    rw [discrim, ← (residue_eq_zero_iff _).2 h]
    simp only [map_add, map_pow, map_mul, map_ofNat]
    ring
  obtain ⟨x, hx, hx'⟩ :=
    exists_quadratic_eq_zero_and_two_mul_add_eq_zero_of_discrim_eq_zero one_ne_zero hd
  obtain ⟨s, rfl⟩ := residue_surjective x
  refine ⟨s, (residue_eq_zero_iff _).1 ?_, (residue_eq_zero_iff _).1 ?_⟩
  · simp only [map_add, map_mul, map_ofNat]
    linear_combination hx'
  · simp only [map_sub, map_mul, map_pow]
    linear_combination -hx
end TauCeti.IsLocalRing
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Henselian
section
section
open _root_.IsLocalRing Polynomial
namespace WeierstrassCurve.Affine
variable {R : Type*} [CommRing R] [HenselianLocalRing R] {W : Affine R}
theorem exists_nonsingular_residue_eq {x₀ y₀ : R}
    (h : (W.map (residue R)).Nonsingular (residue R x₀) (residue R y₀)) :
    ∃ x y : R, W.Nonsingular x y ∧ residue R x = residue R x₀ ∧ residue R y = residue R y₀ := by
  
  
  have hns {x y : R} (he : W.Equation x y) (hx : residue R x = residue R x₀)
      (hy : residue R y = residue R y₀) : W.Nonsingular x y := by
    rw [← hx, ← hy] at h
    simp only [Nonsingular, map_polynomialX, map_polynomialY, map_mapRingHom_evalEval] at h
    exact ⟨he, h.2.imp (fun hr h0 ↦ hr (by rw [h0, map_zero]))
      (fun hr h0 ↦ hr (by rw [h0, map_zero]))⟩
  rw [nonsingular_iff'] at h
  obtain ⟨he, hX | hY⟩ := h
  · 
    rw [equation_iff'] at he
    set g : R[X] := X ^ 3 + C W.a₂ * X ^ 2 + C (W.a₄ - W.a₁ * y₀) * X +
      C (W.a₆ - y₀ ^ 2 - W.a₃ * y₀) with hg
    have hgm : g.Monic := by rw [hg]; monicity!
    obtain ⟨x, hx, hxx₀⟩ := HenselianLocalRing.is_henselian g hgm x₀
      (by
        rw [← residue_eq_zero_iff, ← neg_eq_zero, ← he]
        simp [hg]
        ring)
      (by
        rw [← residue_ne_zero_iff_isUnit, ← neg_ne_zero]
        convert hX using 1
        simp [hg, derivative_pow, map_ofNat]
        ring)
    have hres : residue R x = residue R x₀ := by
      rwa [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    refine ⟨x, y₀, hns ?_ hres rfl, hres, rfl⟩
    rw [equation_iff', ← neg_eq_zero, ← hx.eq_zero]
    simp [hg]
    ring
  · 
    rw [equation_iff'] at he
    set f : R[X] := X ^ 2 + C (W.a₁ * x₀ + W.a₃) * X -
      C (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) with hf
    have hfm : f.Monic := by rw [hf]; monicity!
    obtain ⟨y, hy, hyy₀⟩ := HenselianLocalRing.is_henselian f hfm y₀
      (by
        rw [← residue_eq_zero_iff, ← he]
        simp [hf]
        ring)
      (by
        rw [← residue_ne_zero_iff_isUnit]
        convert hY using 1
        simp [hf, derivative_pow, map_ofNat]
        ring)
    have hres : residue R y = residue R y₀ := by
      rwa [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    refine ⟨x₀, y, hns ?_ rfl hres, rfl, hres⟩
    rw [equation_iff', ← hy.eq_zero]
    simp [hf]
    ring
end WeierstrassCurve.Affine
namespace WeierstrassCurve
theorem exists_translate_a₃_eq_zero_and_a₄_eq_zero {R : Type*} [CommRing R]
    [HenselianLocalRing R] (W : WeierstrassCurve R) (h₃ : W.a₃ ∈ maximalIdeal R)
    (h₄ : W.a₄ ∈ maximalIdeal R) (hb₂ : IsUnit W.b₂) :
    ∃ r t : R, r ∈ maximalIdeal R ∧ t ∈ maximalIdeal R ∧
      (VariableChange.mk 1 r 0 t • W).a₃ = 0 ∧ (VariableChange.mk 1 r 0 t • W).a₄ = 0 := by
  have h0 {a : R} (ha : a ∈ maximalIdeal R) : residue R a = 0 := (residue_eq_zero_iff _).2 ha
  simp only [variableChange_a₃, variableChange_a₄, inv_one, Units.val_one, one_pow, one_mul]
  
  have hb₄ : W.b₄ ∈ maximalIdeal R := (residue_eq_zero_iff _).1 (by simp [b₄, h0 h₃, h0 h₄])
  obtain ⟨r, hr, hr𝔪⟩ := Polynomial.exists_isRoot_sub_mem (J := maximalIdeal R)
    (C 6 * X ^ 2 + C W.b₂ * X + C W.b₄) (a₀ := 0) (by simpa using hb₄)
    (by simpa using hb₂.map (Ideal.Quotient.mk (maximalIdeal R)))
  have hr' : 6 * r ^ 2 + W.b₂ * r + W.b₄ = 0 := by simpa using hr.eq_zero
  rw [b₂, b₄] at hr'
  rw [sub_zero] at hr𝔪
  by_cases h2 : IsUnit (2 : R)
  · 
    obtain ⟨i, hi⟩ := h2.exists_right_inv
    have e₃ : W.a₃ + W.a₁ * r + 2 * (-(W.a₃ + W.a₁ * r) * i) = 0 := by
      linear_combination (-(W.a₃ + W.a₁ * r)) * hi
    refine ⟨r, -(W.a₃ + W.a₁ * r) * i, hr𝔪,
      (residue_eq_zero_iff _).1 (by simp [h0 h₃, h0 hr𝔪]), by linear_combination e₃, ?_⟩
    refine h2.mul_right_eq_zero.1 ?_
    linear_combination hr' - W.a₁ * e₃
  · 
    have h2𝔪 : (2 : R) ∈ maximalIdeal R := (mem_maximalIdeal _).2 h2
    have ha₁ : IsUnit W.a₁ := by
      have hsq : W.a₁ ^ 2 = W.b₂ - 2 * (2 * W.a₂) := by rw [b₂]; ring
      rw [← residue_ne_zero_iff_isUnit] at hb₂ ⊢
      refine fun ha0 ↦ hb₂ ?_
      have := congrArg (residue R) hsq
      rw [map_pow, ha0, map_sub, h0 ((maximalIdeal R).mul_mem_right _ h2𝔪)] at this
      simpa using this.symm
    obtain ⟨j, hj⟩ := ha₁.exists_right_inv
    have e₄ : W.a₄ + 2 * W.a₂ * r - W.a₁ * ((W.a₄ + 2 * W.a₂ * r + 3 * r ^ 2) * j) +
        3 * r ^ 2 = 0 := by
      linear_combination (-(W.a₄ + 2 * W.a₂ * r + 3 * r ^ 2)) * hj
    refine ⟨r, (W.a₄ + 2 * W.a₂ * r + 3 * r ^ 2) * j, hr𝔪,
      (residue_eq_zero_iff _).1 (by simp [h0 h₄, h0 hr𝔪]), ?_, by linear_combination e₄⟩
    refine ha₁.mul_right_eq_zero.1 ?_
    linear_combination hr' - 2 * e₄
theorem exists_tangentQuadratic_eq_zero {R : Type*} [CommRing R] [HenselianLocalRing R]
    (W : WeierstrassCurve R) (hb₂ : IsUnit W.b₂) {t₀ : R}
    (ht₀ : t₀ ^ 2 + W.a₁ * t₀ - W.a₂ ∈ maximalIdeal R) :
    ∃ α : R, α ^ 2 + W.a₁ * α - W.a₂ = 0 ∧ α - t₀ ∈ maximalIdeal R := by
  have h0 := (residue_eq_zero_iff _).2 ht₀
  simp only [map_sub, map_add, map_mul, map_pow] at h0
  obtain ⟨α, hα, hαt⟩ := HenselianLocalRing.is_henselian (X ^ 2 + C W.a₁ * X - C W.a₂)
    (by monicity!) t₀
    (by
      rw [← residue_eq_zero_iff]
      simpa using h0)
    (by
      
      have hd : (derivative (X ^ 2 + C W.a₁ * X - C W.a₂)).eval t₀ = 2 * t₀ + W.a₁ := by
        simp [one_add_one_eq_two]
      have hb := (residue_ne_zero_iff_isUnit _).2 hb₂
      simp only [b₂, map_add, map_mul, map_pow, map_ofNat] at hb
      rw [hd, ← residue_ne_zero_iff_isUnit]
      intro h1
      simp only [map_add, map_mul, map_ofNat] at h1
      apply hb
      linear_combination (2 * residue R t₀ + residue R W.a₁) * h1 - 4 * h0)
  exact ⟨α, by simpa using hα.eq_zero, hαt⟩
theorem associated_a₆_Δ_of_a₃_eq_zero_of_a₄_eq_zero {R : Type*} [CommRing R] [IsLocalRing R]
    {W : WeierstrassCurve R} (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 0) (h₆ : W.a₆ ∈ maximalIdeal R)
    (hb₂ : IsUnit W.b₂) : Associated W.a₆ W.Δ := by
  have hw : IsUnit (W.b₂ ^ 3 + 432 * W.a₆) := by
    rw [← residue_ne_zero_iff_isUnit]
    simpa [(residue_eq_zero_iff _).2 h₆] using (residue_ne_zero_iff_isUnit _).2 hb₂
  refine ⟨-hw.unit, ?_⟩
  rw [Δ_eq_of_a₃_eq_zero_of_a₄_eq_zero h₃ h₄, Units.val_neg, IsUnit.unit_spec]
  ring
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
section
namespace WeierstrassCurve.Affine.Point
variable {F : Type*} [CommRing F] {E : WeierstrassCurve F}
theorem exists_eq_some_of_ne_zero {P : Affine.Point E.toAffine} (hP : P ≠ 0) :
    ∃ x y, ∃ hns : E.toAffine.Nonsingular x y, P = .some _ _ hns := by
  rcases P with _ | ⟨_, _, hns⟩
  · exact absurd rfl hP
  · exact ⟨_, _, hns, rfl⟩
open WeierstrassCurve
variable {R : Type*} [CommRing R] {W : _root_.WeierstrassCurve.Affine R}
def xCoord : W.Point → R
  | 0 => 0
  | .some x _ _ => x
def yCoord : W.Point → R
  | 0 => 0
  | .some _ y _ => y
@[simp]
theorem xCoord_zero : xCoord (0 : W.Point) = 0 := (rfl)
@[simp]
theorem yCoord_zero : yCoord (0 : W.Point) = 0 := (rfl)
@[simp]
theorem xCoord_some {x y : R} (h : W.Nonsingular x y) : xCoord (.some x y h) = x := (rfl)
@[simp]
theorem yCoord_some {x y : R} (h : W.Nonsingular x y) : yCoord (.some x y h) = y := (rfl)
theorem nonsingular_coords {P : W.Point} (hP : P ≠ 0) : W.Nonsingular (xCoord P) (yCoord P) := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => exact h
theorem some_coords {P : W.Point} (hP : P ≠ 0) :
    _root_.WeierstrassCurve.Affine.Point.some (xCoord P) (yCoord P)
      (nonsingular_coords hP) = P := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => (rfl)
theorem eq_of_coords {P Q : W.Point} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : xCoord P = xCoord Q) (hy : yCoord P = yCoord Q) : P = Q := by
  rw [← some_coords hP, ← some_coords hQ]
  simp only [hx, hy]
@[simp]
theorem xCoord_neg (P : W.Point) : xCoord (-P) = xCoord P := by
  cases P <;> (rfl)
variable {S F K : Type*} [CommRing S] [Field F] [Field K] [Algebra R S] [Algebra R F]
  [Algebra S F] [IsScalarTower R S F] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
  [DecidableEq F] [DecidableEq K]
section Cast
variable {R : Type*} [CommRing R]
lemma cast_zero {V V' : WeierstrassCurve R} (h : V = V') :
    cast (congrArg (fun V : WeierstrassCurve R ↦ V.toAffine.Point) h) 0 = 0 := by
  subst h; rfl
lemma cast_some {V V' : WeierstrassCurve R} (h : V = V') {x y : R}
    (hns : V.toAffine.Nonsingular x y) :
    cast (congrArg (fun V : WeierstrassCurve R ↦ V.toAffine.Point) h) (some x y hns)
      = some x y (h ▸ hns) := by
  subst h; rfl
end Cast
end WeierstrassCurve.Affine.Point
end

-- TauCeti.RingTheory.Polynomial.IsIntegral
section
section
open Polynomial
theorem IsIntegral.of_sq_add_mul_add_eq_zero {R : Type*} [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] {b c y : A} (hb : IsIntegral R b) (hc : IsIntegral R c)
    (h : y ^ 2 + b * y + c = 0) : IsIntegral R y := by
  
  
  nontriviality A
  have hdeg : (X ^ 2 + (C b * X + C c) : A[X]).natDegree = 2 := by compute_degree!
  refine IsIntegral.of_aeval_monic_of_isIntegral_coeff (p := X ^ 2 + (C b * X + C c))
    (monic_X_pow_add (by compute_degree!)) (by omega) ?_ ?_
  · have : Polynomial.eval y (X ^ 2 + (C b * X + C c) : A[X]) = 0 := by
      simpa only [eval_add, eval_pow, eval_X, eval_mul, eval_C, add_assoc] using h
    rw [this]
    exact isIntegral_zero
  · intro i
    match i with
    | 0 => simpa using hc
    | 1 => simpa using hb
    | 2 => simpa using (isIntegral_one : IsIntegral R (1 : A))
    | (n + 3) => simpa using (isIntegral_zero : IsIntegral R (0 : A))
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Integrality
section
open Polynomial IsFractionRing
namespace TauCeti
section
variable {R : Type*} [CommRing R] (W : _root_.WeierstrassCurve R)
theorem _root_.WeierstrassCurve.isIntegral_y_of_equation_of_isIntegral_x
    {A : Type*} [CommRing A] [Algebra R A] {x y : A}
    (h : (W.baseChange A).toAffine.Equation x y) (hx : IsIntegral R x) : IsIntegral R y := by
  rw [_root_.WeierstrassCurve.Affine.equation_iff] at h
  simp only [_root_.WeierstrassCurve.baseChange, _root_.WeierstrassCurve.map_a₁,
    _root_.WeierstrassCurve.map_a₂, _root_.WeierstrassCurve.map_a₃,
    _root_.WeierstrassCurve.map_a₄, _root_.WeierstrassCurve.map_a₆] at h
  refine IsIntegral.of_sq_add_mul_add_eq_zero
    (b := algebraMap R A W.a₁ * x + algebraMap R A W.a₃)
    (c := -(x ^ 3 + algebraMap R A W.a₂ * x ^ 2 + algebraMap R A W.a₄ * x + algebraMap R A W.a₆))
    ((isIntegral_algebraMap.mul hx).add isIntegral_algebraMap)
    ((((hx.pow 3).add (isIntegral_algebraMap.mul (hx.pow 2))).add
      (isIntegral_algebraMap.mul hx)).add isIntegral_algebraMap).neg ?_
  linear_combination h
section FractionField
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {x y : K}
section UniqueFactorization
variable [UniqueFactorizationMonoid R]
end UniqueFactorization
end FractionField
section IntegrallyClosedIn
variable {K : Type*} [CommRing K] [Algebra R K] [IsIntegrallyClosedIn R K] {x y : K}
end IntegrallyClosedIn
end
end TauCeti
namespace WeierstrassCurve
variable {R : Type*} [CommRing R] {K : Type*} [CommRing K] [Algebra R K]
variable (W : WeierstrassCurve R) {x y : K}
end WeierstrassCurve
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.ValuationIntegrality
section
open WithZero
namespace WeierstrassCurve.Affine
variable {F : Type*} [Field F]
section TrivialBase
variable {F : Type*} [CommRing F]
variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Algebra F K]
  (v : Valuation K Γ₀) [v.IsTrivialOn F]
end TrivialBase
section Equation
variable {F Γ₀ : Type*} [CommRing F] [LinearOrderedCommMonoidWithZero Γ₀]
  (v : Valuation F Γ₀) {W : Affine F}
private lemma valuation_lhs_eq_rhs {x y : F} (hxy : W.Equation x y) :
    v (y ^ 2 + (W.a₁ * x * y + W.a₃ * y)) = v (x ^ 3 + (W.a₂ * x ^ 2 + (W.a₄ * x + W.a₆))) :=
  congrArg v (by simpa only [add_assoc] using (W.equation_iff x y).mp hxy)
end Equation
section Coefficients
variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) {W : Affine F}
section Integral
variable [WeierstrassCurve.IsIntegral v.valuationSubring W]
@[simp]
theorem coe_integralModel_a₁ : ((integralModel v.valuationSubring W).a₁ : F) = W.a₁ := by
  simpa using integralModel_a₁_eq v.valuationSubring W
@[simp]
theorem coe_integralModel_a₂ : ((integralModel v.valuationSubring W).a₂ : F) = W.a₂ := by
  simpa using integralModel_a₂_eq v.valuationSubring W
@[simp]
theorem coe_integralModel_a₃ : ((integralModel v.valuationSubring W).a₃ : F) = W.a₃ := by
  simpa using integralModel_a₃_eq v.valuationSubring W
@[simp]
theorem coe_integralModel_a₄ : ((integralModel v.valuationSubring W).a₄ : F) = W.a₄ := by
  simpa using integralModel_a₄_eq v.valuationSubring W
@[simp]
theorem coe_integralModel_a₆ : ((integralModel v.valuationSubring W).a₆ : F) = W.a₆ := by
  simpa using integralModel_a₆_eq v.valuationSubring W
theorem valuation_a₁_le_one : v W.a₁ ≤ 1 := by
  rw [← coe_integralModel_a₁ v]; exact (integralModel v.valuationSubring W).a₁.2
theorem valuation_a₂_le_one : v W.a₂ ≤ 1 := by
  rw [← coe_integralModel_a₂ v]; exact (integralModel v.valuationSubring W).a₂.2
theorem valuation_a₃_le_one : v W.a₃ ≤ 1 := by
  rw [← coe_integralModel_a₃ v]; exact (integralModel v.valuationSubring W).a₃.2
theorem valuation_a₄_le_one : v W.a₄ ≤ 1 := by
  rw [← coe_integralModel_a₄ v]; exact (integralModel v.valuationSubring W).a₄.2
theorem valuation_a₆_le_one : v W.a₆ ≤ 1 := by
  rw [← coe_integralModel_a₆ v]; exact (integralModel v.valuationSubring W).a₆.2
private lemma valuation_rhs_eq {x : F} (hA1 : 1 < v x) :
    v (x ^ 3 + (W.a₂ * x ^ 2 + (W.a₄ * x + W.a₆))) = v x ^ 3 := by
  convert v.map_cubic_eq_of_one_lt (valuation_a₂_le_one (W := W) v)
    (valuation_a₄_le_one (W := W) v) (valuation_a₆_le_one (W := W) v) hA1 using 2
  ring
private lemma valuation_lhs_eq {x y : F} (hAB : v x < v y) (hB1 : 1 < v y) :
    v (y ^ 2 + (W.a₁ * x * y + W.a₃ * y)) = v y ^ 2 := by
  set B := v y
  have h2 : v (W.a₁ * x * y) < B ^ 2 := by
    rw [map_mul, map_mul]
    calc v W.a₁ * v x * B ≤ 1 * v x * B :=
        mul_le_mul' (mul_le_mul' (valuation_a₁_le_one v) le_rfl) le_rfl
      _ = v x * B := by rw [one_mul]
      _ < B * B := mul_lt_mul_of_pos_right hAB (zero_lt_one.trans hB1)
      _ = B ^ 2 := (sq B).symm
  have h3 : v (W.a₃ * y) < B ^ 2 := by
    rw [map_mul]
    calc v W.a₃ * B ≤ 1 * B := mul_le_mul' (valuation_a₃_le_one v) le_rfl
      _ = B ^ 1 := by rw [one_mul, pow_one]
      _ < B ^ 2 := pow_lt_pow_right₀ hB1 (by lia)
  rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_pow]; exact v.map_add_lt h2 h3), map_pow]
private lemma valuation_lhs_le {x y : F} {C : Γ₀} (hxC : v x ≤ C) (hyC : v y ≤ C) (h1C : 1 ≤ C) :
    v (y ^ 2 + (W.a₁ * x * y + W.a₃ * y)) ≤ C ^ 2 := by
  refine v.map_add_le ?_ (v.map_add_le ?_ ?_)
  · rw [map_pow]
    exact pow_le_pow_left' hyC 2
  · rw [map_mul, map_mul]
    calc v W.a₁ * v x * v y ≤ 1 * C * C :=
        mul_le_mul' (mul_le_mul' (valuation_a₁_le_one v) hxC) hyC
      _ = C ^ 2 := by rw [one_mul, sq]
  · rw [map_mul]
    calc v W.a₃ * v y ≤ 1 * C := mul_le_mul' (valuation_a₃_le_one v) hyC
      _ = C := one_mul C
      _ ≤ C ^ 2 := le_self_pow h1C (by lia)
theorem valuation_x_lt_valuation_y {x y : F} (hxy : W.Equation x y) (hx : 1 < v x) :
    v x < v y := by
  by_contra hle
  rw [not_lt] at hle
  
  
  have hbound := valuation_lhs_le (W := W) v le_rfl hle hx.le
  rw [valuation_lhs_eq_rhs v hxy, valuation_rhs_eq (W := W) v hx] at hbound
  exact absurd hbound (not_le.2 (pow_lt_pow_right₀ hx (by lia)))
theorem valuation_y_sq_eq_valuation_x_cube {x y : F} (hxy : W.Equation x y) (hx : 1 < v x) :
    v y ^ 2 = v x ^ 3 := by
  have hlt := valuation_x_lt_valuation_y v hxy hx
  rw [← valuation_lhs_eq (W := W) v hlt (hx.trans hlt), valuation_lhs_eq_rhs v hxy,
    valuation_rhs_eq (W := W) v hx]
@[simp]
theorem equation_integralModel_iff {x y : v.valuationSubring} :
    (integralModel v.valuationSubring W).toAffine.Equation x y ↔ W.Equation x y := by
  have h : ((integralModel v.valuationSubring W).baseChange F).toAffine.Equation x y ↔
      W.Equation x y := by
    rw [baseChange_integralModel_eq]
  exact (map_equation _ Subtype.val_injective x y).symm.trans h
theorem coe_negY_integralModel (x y : v.valuationSubring) :
    (((integralModel v.valuationSubring W).toAffine.negY x y : v.valuationSubring) : F) =
      W.negY x y := by
  conv_rhs => rw [← baseChange_integralModel_eq v.valuationSubring W]
  exact (map_negY (algebraMap v.valuationSubring F) x y).symm
theorem coe_addX_integralModel (x₁ x₂ ℓ : v.valuationSubring) :
    (((integralModel v.valuationSubring W).toAffine.addX x₁ x₂ ℓ : v.valuationSubring) : F) =
      W.addX x₁ x₂ ℓ := by
  conv_rhs => rw [← baseChange_integralModel_eq v.valuationSubring W]
  exact (map_addX (algebraMap v.valuationSubring F) x₁ x₂ ℓ).symm
@[simp]
theorem coe_addY_integralModel (x₁ x₂ y₁ ℓ : v.valuationSubring) :
    (((integralModel v.valuationSubring W).toAffine.addY x₁ x₂ y₁ ℓ : v.valuationSubring) : F) =
      W.addY x₁ x₂ y₁ ℓ := by
  conv_rhs => rw [← baseChange_integralModel_eq v.valuationSubring W]
  exact (map_addY (algebraMap v.valuationSubring F) x₁ y₁ x₂ ℓ).symm
theorem valuation_le_one_of_valuation_addX_le_one {x₁ x₂ ℓ : F} (h₁ : v x₁ ≤ 1)
    (h₂ : v x₂ ≤ 1) (h₃ : v (W.addX x₁ x₂ ℓ) ≤ 1) : v ℓ ≤ 1 := by
  by_contra! hℓ
  have hsum : ℓ * (ℓ + W.a₁) = W.addX x₁ x₂ ℓ + W.a₂ + x₁ + x₂ := by
    rw [addX]
    ring
  have hle : v (ℓ * (ℓ + W.a₁)) ≤ 1 := by
    rw [hsum]
    exact v.map_add_le (v.map_add_le (v.map_add_le h₃ (valuation_a₂_le_one v)) h₁) h₂
  rw [map_mul, v.map_add_eq_of_lt_left ((valuation_a₁_le_one v).trans_lt hℓ)] at hle
  exact hle.not_gt (one_lt_mul_self_iff.mpr hℓ)
theorem valuation_y_le_one_of_valuation_x_le_one {x y : F} (hxy : W.Equation x y)
    (hx : v x ≤ 1) : v y ≤ 1 := by
  have hxy' : ((integralModel v.valuationSubring W).baseChange F).toAffine.Equation x y := by
    rw [baseChange_integralModel_eq]; exact hxy
  have hy : _root_.IsIntegral v.valuationSubring y :=
    _root_.WeierstrassCurve.isIntegral_y_of_equation_of_isIntegral_x _ hxy'
      (isIntegral_algebraMap
        (x := (⟨x, (Valuation.mem_valuationSubring_iff v x).mpr hx⟩ : v.valuationSubring)))
  exact (Valuation.valuationSubring.integers v).isIntegral_iff_v_le_one.mp hy
end Integral
end Coefficients
section Discrete
variable (v : Valuation F ℤᵐ⁰) {W : Affine F}
section Integral
variable [WeierstrassCurve.IsIntegral v.valuationSubring W]
end Integral
end Discrete
end WeierstrassCurve.Affine
end

-- TauCeti.LinearAlgebra.Unimodular
section
open scoped TensorProduct
namespace Module
section
variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
def IsUnimodular (R : Type*) [Semiring R] [Module R M] (v : M) : Prop := ∃ f : M →ₗ[R] R, f v = 1
variable {v : M}
theorem isUnimodular_iff : IsUnimodular R v ↔ ∃ f : M →ₗ[R] R, f v = 1 := Iff.rfl
theorem isUnimodular_of_apply_eq_one {f : M →ₗ[R] R} (hf : f v = 1) : IsUnimodular R v := ⟨f, hf⟩
end
end Module
namespace Module.IsUnimodular
end Module.IsUnimodular
section Semiring
variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
theorem IsUnit.isUnimodular_pi {ι : Type*} {v : ι → R} {i : ι} (hi : IsUnit (v i)) :
    Module.IsUnimodular R v :=
  Module.isUnimodular_of_apply_eq_one
    (f := (LinearMap.mulRight R (↑hi.unit⁻¹ : R)).comp (LinearMap.proj i)) (by simp)
end Semiring
namespace TauCeti.Module
theorem isUnimodular_iff_exists_isUnit {R ι : Type*} [Semiring R] [IsLocalRing R]
    [IsDedekindFiniteMonoid R] [Finite ι]
    {v : ι → R} : Module.IsUnimodular R v ↔ ∃ i, IsUnit (v i) := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ hi.isUnimodular_pi⟩
  obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp h
  classical
  have := Fintype.ofFinite ι
  
  rw [LinearMap.pi_apply_eq_sum_univ] at hf
  obtain ⟨i, -, hi⟩ := IsLocalRing.exists_of_isUnit_sum (hf ▸ isUnit_one)
  exact ⟨i, isUnit_of_mul_isUnit_left hi⟩
end TauCeti.Module
namespace TauCeti
variable {R ι : Type*} [CommSemiring R]
end TauCeti
namespace Module.IsUnimodular
variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
end Module.IsUnimodular
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
section
section
open _root_.IsLocalRing
namespace WeierstrassCurve.Affine.Point
variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
  {W : Affine F} [WeierstrassCurve.IsIntegral v.valuationSubring W]
noncomputable def reduction : W.Point → Projective.PointClass (ResidueField v.valuationSubring)
  | 0 => ⟦![0, 1, 0]⟧
  | some x y h =>
    if hx : v x ≤ 1 then
      ⟦![residue _ ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩,
        residue _ ⟨y, (v.mem_valuationSubring_iff y).mpr
          (valuation_y_le_one_of_valuation_x_le_one v h.left hx)⟩, 1]⟧
    else ⟦![0, 1, 0]⟧
@[simp]
theorem reduction_zero : reduction v (0 : W.Point) = ⟦![0, 1, 0]⟧ := (rfl)
@[simp]
theorem reduction_some_of_valuation_le_one {x y : F} (h : W.Nonsingular x y) (hx : v x ≤ 1) :
    reduction v (some x y h) = ⟦![residue _ ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩,
      residue _ ⟨y, (v.mem_valuationSubring_iff y).mpr
        (valuation_y_le_one_of_valuation_x_le_one v h.left hx)⟩, 1]⟧ := by
  simp [reduction, hx]
@[simp]
theorem reduction_some_of_one_lt {x y : F} (h : W.Nonsingular x y) (hx : 1 < v x) :
    reduction v (some x y h) = ⟦![0, 1, 0]⟧ := by
  simp [reduction, hx.not_ge]
private lemma reduction_some_eq_mk_of_valuation_le_one {x y : F} (h : W.Nonsingular x y)
    {X Y Z : v.valuationSubring} (hX : (X : F) = x * Z) (hY : (Y : F) = y * Z)
    (hu : IsUnit X ∨ IsUnit Y ∨ IsUnit Z) (hx : v x ≤ 1) :
    reduction v (some x y h) = ⟦![residue _ X, residue _ Y, residue _ Z]⟧ := by
  have hy := valuation_y_le_one_of_valuation_x_le_one v h.left hx
  set a : v.valuationSubring := ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩
  set b : v.valuationSubring := ⟨y, (v.mem_valuationSubring_iff y).mpr hy⟩
  have hXa : X = a * Z := Subtype.ext hX
  have hYb : Y = b * Z := Subtype.ext hY
  have hZ : IsUnit Z := by
    rcases hu with hX' | hY' | hZ'
    · exact isUnit_of_mul_isUnit_right (hXa ▸ hX')
    · exact isUnit_of_mul_isUnit_right (hYb ▸ hY')
    · exact hZ'
  rw [reduction_some_of_valuation_le_one v h hx, hXa, hYb, map_mul, map_mul,
    ← Projective.smul_eq _ (hZ.map (residue v.valuationSubring))]
  congr 1
  ext i
  fin_cases i <;> simp [mul_comm, a, b]
private lemma reduction_some_eq_mk_of_one_lt {x y : F} (h : W.Nonsingular x y)
    {X Y Z : v.valuationSubring} (hX : (X : F) = x * Z) (hY : (Y : F) = y * Z)
    (hu : IsUnit X ∨ IsUnit Y ∨ IsUnit Z) (hx : 1 < v x) :
    reduction v (some x y h) = ⟦![residue _ X, residue _ Y, residue _ Z]⟧ := by
  have hint := Valuation.valuationSubring.integers v
  have hle := hint.map_le_one
  rw [reduction_some_of_one_lt v h hx]
  have hxy := valuation_x_lt_valuation_y v h.left hx
  have hY1 : v (Y : F) ≤ 1 := hle Y
  have hZ1 : v (Z : F) < 1 := by
    by_contra hZ
    rw [not_lt] at hZ
    rw [hY, map_mul] at hY1
    exact absurd hY1 (not_le.mpr (lt_of_lt_of_le (hx.trans hxy) (le_mul_of_one_le_right' hZ)))
  have hX1 : v (X : F) < 1 := by
    rw [hX, map_mul]
    rcases eq_or_ne (v (Z : F)) 0 with h0 | h0
    · rw [h0, mul_zero]; exact zero_lt_one
    · refine lt_of_lt_of_le ?_ hY1
      rw [hY, map_mul]
      exact mul_lt_mul_of_pos_right hxy (zero_lt_iff.mpr h0)
  have hYu : IsUnit Y := by
    rcases hu with hX' | hY' | hZ'
    · exact absurd (hint.isUnit_iff_valuation_eq_one.mp hX') hX1.ne
    · exact hY'
    · exact absurd (hint.isUnit_iff_valuation_eq_one.mp hZ') hZ1.ne
  rw [(residue_eq_zero_iff _).mpr ((Valuation.mem_maximalIdeal_iff (v := v)).mpr hX1),
    (residue_eq_zero_iff _).mpr ((Valuation.mem_maximalIdeal_iff (v := v)).mpr hZ1),
    ← Projective.smul_eq _ (hYu.map (residue v.valuationSubring))]
  congr 1
  ext i
  fin_cases i <;> simp
theorem reduction_some_eq_mk {x y : F} (h : W.Nonsingular x y) {X Y Z : v.valuationSubring}
    (hX : (X : F) = x * Z) (hY : (Y : F) = y * Z) (hu : IsUnit X ∨ IsUnit Y ∨ IsUnit Z) :
    reduction v (some x y h) = ⟦![residue _ X, residue _ Y, residue _ Z]⟧ := by
  rcases le_or_gt (v x) 1 with hx | hx
  · exact reduction_some_eq_mk_of_valuation_le_one v h hX hY hu hx
  · exact reduction_some_eq_mk_of_one_lt v h hX hY hu hx
theorem exists_isUnimodular_toProjective_point_eq (P : W.Point) :
    ∃ X : Fin 3 → v.valuationSubring,
      (integralModel v.valuationSubring W).toProjective.Equation X ∧
        Module.IsUnimodular v.valuationSubring X ∧
          P.toProjective.point = ⟦algebraMap v.valuationSubring F ∘ X⟧ := by
  
  have heq (X : Fin 3 → v.valuationSubring) :
      (integralModel v.valuationSubring W).toProjective.Equation X ↔
        W.toProjective.Equation (algebraMap v.valuationSubring F ∘ X) := by
    rw [← (integralModel v.valuationSubring W).toProjective.map_equation
      (IsFractionRing.injective v.valuationSubring F)]
    exact Iff.of_eq (congrArg (fun W' : WeierstrassCurve F ↦ W'.toProjective.Equation _)
      (baseChange_integralModel_eq v.valuationSubring W))
  rcases P with _ | ⟨x, y, h⟩
  · refine ⟨![0, 1, 0], Projective.equation_zero, IsUnit.isUnimodular_pi (i := 1) (by simp), ?_⟩
    simp [toProjective, ← zero_def, Projective.Point.fromAffine_zero, Projective.Point.zero_point,
      Projective.comp_fin3]
  rcases le_or_gt (v x) 1 with hx | hx
  · 
    have hy := valuation_y_le_one_of_valuation_x_le_one v h.left hx
    set X : Fin 3 → v.valuationSubring := ![⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩,
      ⟨y, (v.mem_valuationSubring_iff y).mpr hy⟩, 1]
    have hι : algebraMap v.valuationSubring F ∘ X = ![x, y, 1] := by
      simp [X, Projective.comp_fin3]
    refine ⟨X, (heq X).mpr ?_, IsUnit.isUnimodular_pi (i := 2) (by simp [X]), ?_⟩
    · rw [hι, Projective.equation_some]
      exact h.left
    · simp only [hι, toProjective, Projective.Point.fromAffine_some, Projective.Point.mk_point]
  · 
    have hxy := valuation_x_lt_valuation_y v h.left hx
    have hy : y ≠ 0 := by
      rintro rfl
      exact absurd (v.map_zero ▸ hxy) (not_lt_of_ge zero_le)
    have hxy' : v (x / y) ≤ 1 := by
      rw [map_div₀]
      exact div_le_one_of_le₀ hxy.le zero_le
    have hy' : v (1 / y) ≤ 1 := by
      rw [map_div₀, map_one]
      exact div_le_one_of_le₀ (hx.trans hxy).le zero_le
    set X : Fin 3 → v.valuationSubring := ![⟨x / y, (v.mem_valuationSubring_iff _).mpr hxy'⟩, 1,
      ⟨1 / y, (v.mem_valuationSubring_iff _).mpr hy'⟩]
    have hι : algebraMap v.valuationSubring F ∘ X = y⁻¹ • ![x, y, 1] := by
      ext i
      fin_cases i <;> simp [X, div_eq_inv_mul, hy]
    have hu : IsUnit y⁻¹ := isUnit_iff_ne_zero.mpr (inv_ne_zero hy)
    refine ⟨X, (heq X).mpr ?_, IsUnit.isUnimodular_pi (i := 1) (by simp [X]), ?_⟩
    · rw [hι, Projective.equation_smul _ hu, Projective.equation_some]
      exact h.left
    · simp only [hι, Projective.smul_eq _ hu, toProjective, Projective.Point.fromAffine_some,
        Projective.Point.mk_point]
theorem reduction_eq_mk {P : W.Point} {X : Fin 3 → v.valuationSubring}
    (hX : Module.IsUnimodular v.valuationSubring X)
    (hP : P.toProjective.point = ⟦algebraMap v.valuationSubring F ∘ X⟧) :
    reduction v P = ⟦residue v.valuationSubring ∘ X⟧ := by
  obtain ⟨i, hi⟩ := TauCeti.Module.isUnimodular_iff_exists_isUnit.mp hX
  rcases P with _ | ⟨x, y, h⟩
  · 
    simp only [toProjective, ← zero_def, Projective.Point.fromAffine_zero,
      Projective.Point.zero_point] at hP
    obtain ⟨u, hu⟩ := Quotient.exact hP.symm
    have hX₀ : X 0 = 0 := Subtype.ext (by simpa using (congrFun hu 0).symm)
    have hX₂ : X 2 = 0 := Subtype.ext (by simpa using (congrFun hu 2).symm)
    have hX₁ : IsUnit (X 1) := by
      fin_cases i
      · exact absurd (hX₀ ▸ hi) not_isUnit_zero
      · exact hi
      · exact absurd (hX₂ ▸ hi) not_isUnit_zero
    have hres : residue v.valuationSubring ∘ X = residue v.valuationSubring (X 1) • ![0, 1, 0] := by
      ext j
      fin_cases j <;> simp [hX₀, hX₂]
    rw [← zero_def, reduction_zero, hres, Projective.smul_eq _ (hX₁.map _)]
  · 
    obtain ⟨u, hu⟩ := Quotient.exact hP.symm
    have hXj (j : Fin 3) : (X j : F) = u * ![x, y, 1] j := by
      simpa [Units.smul_def] using (congrFun hu j).symm
    rw [reduction_some_eq_mk v h (X := X 0) (Y := X 1) (Z := X 2)
      (by rw [hXj, hXj]; simp [mul_comm]) (by rw [hXj, hXj]; simp [mul_comm])
      (by fin_cases i <;> simp_all)]
    congr 1
    ext j
    fin_cases j <;> rfl
theorem reduction_eq_zero_iff (P : W.Point) :
    reduction v P = ⟦![0, 1, 0]⟧ ↔ P = 0 ∨ 1 < v P.xCoord := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [← zero_def]
  · rcases le_or_gt (v x) 1 with hx | hx
    · simp only [reduction_some_of_valuation_le_one v h hx, xCoord_some, hx.not_gt, or_false]
      exact ⟨fun h0 ↦ (Projective.not_equiv_of_Z_eq_zero_right one_ne_zero rfl
        (Quotient.exact h0)).elim, fun h0 ↦ nomatch h0⟩
    · simp [reduction_some_of_one_lt v h hx, hx]
@[simp]
theorem reduction_neg (P : W.Point) :
    reduction v (-P) =
      ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toProjective.negMap
        (reduction v P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← zero_def, neg_zero, reduction_zero,
      Projective.negMap_of_Z_eq_zero Projective.nonsingular_zero rfl]
  · rw [neg_some]
    rcases le_or_gt (v x) 1 with hx | hx
    · set M := integralModel v.valuationSubring W
      
      set c : v.valuationSubring := -⟨y, (v.mem_valuationSubring_iff y).mpr
        (valuation_y_le_one_of_valuation_x_le_one v h.left hx)⟩ -
          M.a₁ * ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩ - M.a₃
      have hc : ((c : v.valuationSubring) : F) = W.negY x y * 1 := by
        simp [c, Affine.negY, M]
      rw [reduction_some_eq_mk v _ (X := ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩) (Y := c)
        (Z := 1) (by simp) hc (Or.inr (Or.inr isUnit_one)),
        reduction_some_of_valuation_le_one v h hx, Projective.negMap_eq]
      congr 1
      ext i
      fin_cases i <;> simp [Projective.neg, Projective.negY, c, M]
    · rw [reduction_some_of_one_lt v _ hx, reduction_some_of_one_lt v h hx,
        Projective.negMap_of_Z_eq_zero Projective.nonsingular_zero rfl]
end WeierstrassCurve.Affine.Point
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
section
section
namespace WeierstrassCurve.Affine
section CommRing
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (C : VariableChange R)
private lemma variableChange_negY_ne {x₁ x₂ y₁ y₂ : R}
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    ¬((C.u : R) ^ 2 * x₁ + C.r = (C.u : R) ^ 2 * x₂ + C.r ∧
      (C.u : R) ^ 3 * y₁ + (C.u : R) ^ 2 * C.s * x₁ + C.t = W.toAffine.negY
        ((C.u : R) ^ 2 * x₂ + C.r) ((C.u : R) ^ 3 * y₂ + (C.u : R) ^ 2 * C.s * x₂ + C.t)) := by
  rintro ⟨hX, hY⟩
  have hx : x₁ = x₂ := (C.u.isUnit.pow 2).mul_left_cancel (by linear_combination hX)
  subst hx
  rw [variableChange_negY] at hY
  exact hxy ⟨rfl, (C.u.isUnit.pow 3).mul_left_cancel (by linear_combination hY)⟩
namespace Point
private def mapVariableChangeFun : (C • W).toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some ((C.u : R) ^ 2 * x + C.r)
      ((C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x + C.t)
      ((variableChange_nonsingular W C x y).mpr h)
@[simp] private lemma mapVariableChangeFun_zero : mapVariableChangeFun W C 0 = 0 := rfl
private lemma mapVariableChangeFun_some {x y : R} (h : (C • W).toAffine.Nonsingular x y) :
    mapVariableChangeFun W C (.some x y h)
      = .some ((C.u : R) ^ 2 * x + C.r) ((C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x + C.t)
          ((variableChange_nonsingular W C x y).mpr h) := rfl
private lemma mapVariableChangeFun_injective :
    Function.Injective (mapVariableChangeFun W C) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [mapVariableChangeFun] at h
  · simp [mapVariableChangeFun] at h
  · rw [mapVariableChangeFun_some, mapVariableChangeFun_some] at h
    injection h with hX hY
    have hx : x₁ = x₂ := (C.u.isUnit.pow 2).mul_left_cancel (by linear_combination hX)
    simp only [some.injEq]
    exact ⟨hx,
      (C.u.isUnit.pow 3).mul_left_cancel (by linear_combination hY - (C.u : R) ^ 2 * C.s * hx)⟩
private def mapVariableChangeInvFun (P : W.toAffine.Point) : (C • W).toAffine.Point :=
  mapVariableChangeFun (C • W) C⁻¹
    (Equiv.cast (congrArg (fun V : WeierstrassCurve R ↦ V.toAffine.Point)
      (inv_smul_smul C W).symm) P)
private lemma mapVariableChangeInvFun_some {x y : R} (h : W.toAffine.Nonsingular x y) :
    mapVariableChangeInvFun W C (.some x y h)
      = .some (((C⁻¹).u : R) ^ 2 * x + (C⁻¹).r)
          (((C⁻¹).u : R) ^ 3 * y + ((C⁻¹).u : R) ^ 2 * (C⁻¹).s * x + (C⁻¹).t)
          ((variableChange_nonsingular (C • W) C⁻¹ x y).mpr
            ((inv_smul_smul C W).symm ▸ h)) := by
  rw [mapVariableChangeInvFun, Equiv.cast_apply, cast_some (inv_smul_smul C W).symm,
    mapVariableChangeFun_some]
private lemma mapVariableChangeFun_mapVariableChangeInvFun (P : W.toAffine.Point) :
    mapVariableChangeFun W C (mapVariableChangeInvFun W C P) = P := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [mapVariableChangeInvFun, ← zero_def, Equiv.cast_apply,
      cast_zero (inv_smul_smul C W).symm, mapVariableChangeFun_zero, mapVariableChangeFun_zero]
  · have hu : (C.u : R) * ((C.u⁻¹ : Rˣ) : R) = 1 := C.u.mul_inv
    rw [mapVariableChangeInvFun_some, mapVariableChangeFun_some]
    simp only [some.injEq, VariableChange.inv_def]
    set a := (C.u : R) * ((C.u⁻¹ : Rˣ) : R)
    exact ⟨by linear_combination (a + 1) * (x - C.r) * hu,
      by linear_combination ((a ^ 2 + a + 1) * (y - C.s * x + C.r * C.s - C.t)
        + (a + 1) * (C.s * x - C.s * C.r)) * hu⟩
def equivVariableChange : (C • W).toAffine.Point ≃ W.toAffine.Point where
  toFun := mapVariableChangeFun W C
  invFun := mapVariableChangeInvFun W C
  left_inv := Function.RightInverse.leftInverse_of_injective
    (mapVariableChangeFun_mapVariableChangeInvFun W C) (mapVariableChangeFun_injective W C)
  right_inv := mapVariableChangeFun_mapVariableChangeInvFun W C
@[simp] lemma equivVariableChange_some {x y : R} (h : (C • W).toAffine.Nonsingular x y) :
    equivVariableChange W C (.some x y h)
      = .some ((C.u : R) ^ 2 * x + C.r) ((C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x + C.t)
          ((variableChange_nonsingular W C x y).mpr h) :=
  mapVariableChangeFun_some W C h
@[simp] lemma equivVariableChange_zero : equivVariableChange W C 0 = 0 :=
  mapVariableChangeFun_zero W C
end Point
end CommRing
namespace Point
variable {F : Type*} [Field F] [DecidableEq F]
  (W : WeierstrassCurve F) (C : VariableChange F)
def addEquivVariableChange : (C • W).toAffine.Point ≃+ W.toAffine.Point where
  __ := equivVariableChange W C
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    simp only [Equiv.toFun_as_coe, equivVariableChange_some]
    by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
    · rw [add_of_Y_eq hxy.1 hxy.2]
      refine (add_of_Y_eq ?_ ?_).symm
      · rw [hxy.1]
      · rw [variableChange_negY, hxy.2, hxy.1]
    · rw [add_some hxy, equivVariableChange_some, add_some (variableChange_negY_ne W C hxy)]
      simp only [variableChange_slope W C h₁.1 h₂.1 hxy, variableChange_addX, variableChange_addY]
private lemma addEquivVariableChange_apply (P : (C • W).toAffine.Point) :
    addEquivVariableChange W C P = equivVariableChange W C P := rfl
@[simp] lemma coe_addEquivVariableChange :
    ⇑(addEquivVariableChange W C) = equivVariableChange W C :=
  funext (addEquivVariableChange_apply W C)
end Point
end WeierstrassCurve.Affine
namespace WeierstrassCurve
section BaseChange
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (L : Type*) [Field L] [DecidableEq L]
  [Algebra R L] (C : VariableChange R)
end BaseChange
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
section
section
namespace WeierstrassCurve
namespace VariableChange
variable (R : Type*) [CommRing R] {K : Type*} [Field K] [Algebra R K]
section Descent
variable [IsIntegrallyClosedIn R K]
end Descent
end VariableChange
private theorem baseChange_smul_integralModel (R : Type*) [CommRing R] {K : Type*} [Field K]
    [Algebra R K] (W : WeierstrassCurve K) [IsIntegral R W] (C : VariableChange R) :
    (C • W.integralModel R)⁄K = C.baseChange K • W := by
  conv_rhs => rw [← baseChange_integralModel_eq R W]
  rw [baseChange, baseChange, VariableChange.baseChange, map_variableChange]
instance isIntegral_baseChange_smul (R : Type*) [CommRing R] {K : Type*} [Field K]
    [Algebra R K] (W : WeierstrassCurve K) [IsIntegral R W] (C : VariableChange R) :
    IsIntegral R (C.baseChange K • W) :=
  ⟨⟨C • W.integralModel R, (baseChange_smul_integralModel R W C).symm⟩⟩
theorem integralModel_baseChange_smul (R : Type*) [CommRing R] {K : Type*} [Field K]
    [Algebra R K] [FaithfulSMul R K] (W : WeierstrassCurve K) [IsIntegral R W]
    (C : VariableChange R) : (C.baseChange K • W).integralModel R = C • W.integralModel R :=
  map_injective (FaithfulSMul.algebraMap_injective R K) <|
    (baseChange_integralModel_eq R _).trans (baseChange_smul_integralModel R W C).symm
section BaseChange
variable {R S K L : Type*} [CommRing R] [CommRing S] [Field K] [Algebra R K] [Algebra R S]
end BaseChange
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Nonsingular
section
namespace WeierstrassCurve.Projective
variable {R : Type*} [CommRing R]
section IsDomain
variable [IsDomain R] {W : Projective R}
theorem equation_iff_nonsingular_of_Δ_ne_zero_of_ne_zero (hΔ : W.Δ ≠ 0) {P : Fin 3 → R}
    (hP : P ≠ 0) : W.Equation P ↔ W.Nonsingular P := by
  refine ⟨fun h ↦ ?_, And.left⟩
  by_cases hz : P 2 = 0
  · 
    have hx : P 0 = 0 := X_eq_zero_of_Z_eq_zero h hz
    have hy : P 1 ≠ 0 := fun hy ↦ hP (funext fun k ↦ by fin_cases k <;> assumption)
    rw [nonsingular_of_Z_eq_zero hz]
    exact ⟨h, Or.inr (by simpa [hx] using hy)⟩
  · 
    have hf := IsFractionRing.injective R (FractionRing R)
    rw [← W.map_equation hf, equation_of_Z_ne_zero (by simpa using hz)] at h
    rw [← W.map_nonsingular hf, nonsingular_of_Z_ne_zero (by simpa using hz)]
    exact (Affine.equation_iff_nonsingular_of_Δ_ne_zero (by simpa [map_Δ] using hΔ)).mp h
end IsDomain
theorem ne_zero_of_nonsingular {W' : Projective R} {P : Fin 3 → R} (hP : W'.Nonsingular P) :
    P ≠ 0 :=
  fun h ↦ by simp [h, nonsingular_iff] at hP
section LocalRing
open _root_.IsLocalRing
variable [IsLocalRing R] {W' : Projective R}
theorem nonsingular_map_of_nonsingular_map_residue {P : Fin 3 → R} (hP : W'.Equation P)
    (h : (W'.map (residue R)).Nonsingular (residue R ∘ P)) {S : Type*} [CommRing S]
    [Nontrivial S] (f : R →+* S) : (W'.map f).Nonsingular (f ∘ P) := by
  
  have key (p : MvPolynomial (Fin 3) R)
      (hp : MvPolynomial.eval (residue R ∘ P) (p.map (residue R)) ≠ 0) :
      MvPolynomial.eval (f ∘ P) (p.map f) ≠ 0 := by
    rw [MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp] at hp ⊢
    exact (((residue_ne_zero_iff_isUnit _).mp hp).map f).ne_zero
  refine ⟨hP.map f, ?_⟩
  have h := h.right
  simp only [map_polynomialX, map_polynomialY, map_polynomialZ] at h ⊢
  exact h.imp (key _) (Or.imp (key _) (key _))
end LocalRing
end WeierstrassCurve.Projective
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Projective.AdditionLaw.Basic
section
namespace WeierstrassCurve.Projective
variable {R : Type*} [CommRing R] {W' : Projective R}
variable (W') in
def dblAddX (P Q : Fin 3 → R) : R :=
  P (0 : Fin 3) ^ 2 * (-W'.a₁ * W'.a₂ * Q (0 : Fin 3) ^ 2 - W'.a₂ * Q (0 : Fin 3) * Q (1 : Fin 3) - W'.a₁ ^ 2 * W'.a₃ * Q (0 : Fin 3) * Q (2 : Fin 3)
      - 2 * W'.a₁ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) - W'.a₁ * W'.a₃ * Q (1 : Fin 3) * Q (2 : Fin 3) - W'.a₄ * Q (1 : Fin 3) * Q (2 : Fin 3)
      - W'.a₁ * W'.a₃ ^ 2 * Q (2 : Fin 3) ^ 2 - 3 * W'.a₁ * W'.a₆ * Q (2 : Fin 3) ^ 2)
    + P (0 : Fin 3) * P (1 : Fin 3) * (W'.a₁ ^ 2 * Q (0 : Fin 3) ^ 2 - W'.a₂ * Q (0 : Fin 3) ^ 2 + 2 * W'.a₁ * Q (0 : Fin 3) * Q (1 : Fin 3)
      - 2 * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) + Q (1 : Fin 3) ^ 2 - W'.a₃ ^ 2 * Q (2 : Fin 3) ^ 2 - 3 * W'.a₆ * Q (2 : Fin 3) ^ 2)
    + P (0 : Fin 3) * P (2 : Fin 3) * (-W'.a₁ * W'.a₄ * Q (0 : Fin 3) ^ 2 - W'.a₂ * W'.a₃ * Q (0 : Fin 3) ^ 2 - 2 * W'.a₄ * Q (0 : Fin 3) * Q (1 : Fin 3)
      - 2 * W'.a₁ * W'.a₃ ^ 2 * Q (0 : Fin 3) * Q (2 : Fin 3) - 6 * W'.a₁ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3)
      - 2 * W'.a₃ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) - 2 * W'.a₃ ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3) - 6 * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3)
      - W'.a₁ ^ 3 * W'.a₆ * Q (2 : Fin 3) ^ 2 + W'.a₁ ^ 2 * W'.a₃ * W'.a₄ * Q (2 : Fin 3) ^ 2
      - W'.a₁ * W'.a₂ * W'.a₃ ^ 2 * Q (2 : Fin 3) ^ 2 - 4 * W'.a₁ * W'.a₂ * W'.a₆ * Q (2 : Fin 3) ^ 2
      + W'.a₁ * W'.a₄ ^ 2 * Q (2 : Fin 3) ^ 2 - W'.a₃ ^ 3 * Q (2 : Fin 3) ^ 2 - 3 * W'.a₃ * W'.a₆ * Q (2 : Fin 3) ^ 2)
    + P (1 : Fin 3) ^ 2 * (W'.a₁ * Q (0 : Fin 3) ^ 2 + Q (0 : Fin 3) * Q (1 : Fin 3) + W'.a₃ * Q (0 : Fin 3) * Q (2 : Fin 3))
    + P (1 : Fin 3) * P (2 : Fin 3) * (W'.a₁ * W'.a₃ * Q (0 : Fin 3) ^ 2 - W'.a₄ * Q (0 : Fin 3) ^ 2 + 2 * W'.a₃ * Q (0 : Fin 3) * Q (1 : Fin 3)
      - 6 * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) - W'.a₁ ^ 2 * W'.a₆ * Q (2 : Fin 3) ^ 2 + W'.a₁ * W'.a₃ * W'.a₄ * Q (2 : Fin 3) ^ 2
      - W'.a₂ * W'.a₃ ^ 2 * Q (2 : Fin 3) ^ 2 - 4 * W'.a₂ * W'.a₆ * Q (2 : Fin 3) ^ 2 + W'.a₄ ^ 2 * Q (2 : Fin 3) ^ 2)
    + P (2 : Fin 3) ^ 2 * (-W'.a₃ * W'.a₄ * Q (0 : Fin 3) ^ 2 - 3 * W'.a₆ * Q (0 : Fin 3) * Q (1 : Fin 3) - W'.a₃ ^ 3 * Q (0 : Fin 3) * Q (2 : Fin 3)
      - 6 * W'.a₃ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) - W'.a₁ ^ 2 * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3)
      + W'.a₁ * W'.a₃ * W'.a₄ * Q (1 : Fin 3) * Q (2 : Fin 3) - W'.a₂ * W'.a₃ ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3)
      - 4 * W'.a₂ * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3) + W'.a₄ ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3) - W'.a₁ ^ 2 * W'.a₃ * W'.a₆ * Q (2 : Fin 3) ^ 2
      + W'.a₁ * W'.a₃ ^ 2 * W'.a₄ * Q (2 : Fin 3) ^ 2 - W'.a₂ * W'.a₃ ^ 3 * Q (2 : Fin 3) ^ 2
      - 4 * W'.a₂ * W'.a₃ * W'.a₆ * Q (2 : Fin 3) ^ 2 + W'.a₃ * W'.a₄ ^ 2 * Q (2 : Fin 3) ^ 2)
variable (W') in
def dblAddY (P Q : Fin 3 → R) : R :=
  P (0 : Fin 3) ^ 2 * (-W'.a₂ ^ 2 * Q (0 : Fin 3) ^ 2 + 3 * W'.a₄ * Q (0 : Fin 3) ^ 2 + W'.a₁ ^ 2 * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3)
      - 2 * W'.a₁ * W'.a₂ * W'.a₃ * Q (0 : Fin 3) * Q (2 : Fin 3) - W'.a₂ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3)
      + 3 * W'.a₃ ^ 2 * Q (0 : Fin 3) * Q (2 : Fin 3) + 9 * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) + 3 * W'.a₁ ^ 2 * W'.a₆ * Q (2 : Fin 3) ^ 2
      - 2 * W'.a₁ * W'.a₃ * W'.a₄ * Q (2 : Fin 3) ^ 2 + W'.a₂ * W'.a₃ ^ 2 * Q (2 : Fin 3) ^ 2
      + 3 * W'.a₂ * W'.a₆ * Q (2 : Fin 3) ^ 2 - W'.a₄ ^ 2 * Q (2 : Fin 3) ^ 2)
    + P (0 : Fin 3) * P (1 : Fin 3) * (W'.a₁ * W'.a₂ * Q (0 : Fin 3) ^ 2 - 3 * W'.a₃ * Q (0 : Fin 3) ^ 2 + 2 * W'.a₁ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3)
      - 2 * W'.a₂ * W'.a₃ * Q (0 : Fin 3) * Q (2 : Fin 3) + 3 * W'.a₁ * W'.a₆ * Q (2 : Fin 3) ^ 2 - W'.a₃ * W'.a₄ * Q (2 : Fin 3) ^ 2)
    + P (0 : Fin 3) * P (2 : Fin 3) * (-W'.a₂ * W'.a₄ * Q (0 : Fin 3) ^ 2 + 9 * W'.a₆ * Q (0 : Fin 3) ^ 2
      + 6 * W'.a₁ ^ 2 * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) - 4 * W'.a₁ * W'.a₃ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3)
      + 2 * W'.a₂ * W'.a₃ ^ 2 * Q (0 : Fin 3) * Q (2 : Fin 3) + 12 * W'.a₂ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3)
      - 4 * W'.a₄ ^ 2 * Q (0 : Fin 3) * Q (2 : Fin 3) + W'.a₁ ^ 4 * W'.a₆ * Q (2 : Fin 3) ^ 2
      - W'.a₁ ^ 3 * W'.a₃ * W'.a₄ * Q (2 : Fin 3) ^ 2 + W'.a₁ ^ 2 * W'.a₂ * W'.a₃ ^ 2 * Q (2 : Fin 3) ^ 2
      + 5 * W'.a₁ ^ 2 * W'.a₂ * W'.a₆ * Q (2 : Fin 3) ^ 2 - W'.a₁ ^ 2 * W'.a₄ ^ 2 * Q (2 : Fin 3) ^ 2
      - W'.a₁ * W'.a₂ * W'.a₃ * W'.a₄ * Q (2 : Fin 3) ^ 2 - W'.a₁ * W'.a₃ ^ 3 * Q (2 : Fin 3) ^ 2
      - 3 * W'.a₁ * W'.a₃ * W'.a₆ * Q (2 : Fin 3) ^ 2 + W'.a₂ ^ 2 * W'.a₃ ^ 2 * Q (2 : Fin 3) ^ 2
      + 4 * W'.a₂ ^ 2 * W'.a₆ * Q (2 : Fin 3) ^ 2 - W'.a₂ * W'.a₄ ^ 2 * Q (2 : Fin 3) ^ 2 - W'.a₃ ^ 2 * W'.a₄ * Q (2 : Fin 3) ^ 2
      - 3 * W'.a₄ * W'.a₆ * Q (2 : Fin 3) ^ 2)
    + P (1 : Fin 3) ^ 2 * (W'.a₁ * Q (0 : Fin 3) * Q (1 : Fin 3) + Q (1 : Fin 3) ^ 2 + W'.a₃ * Q (1 : Fin 3) * Q (2 : Fin 3))
    + P (1 : Fin 3) * P (2 : Fin 3) * (W'.a₁ * W'.a₄ * Q (0 : Fin 3) ^ 2 - W'.a₂ * W'.a₃ * Q (0 : Fin 3) ^ 2 + 6 * W'.a₁ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3)
      - 2 * W'.a₃ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) + W'.a₁ ^ 3 * W'.a₆ * Q (2 : Fin 3) ^ 2
      - W'.a₁ ^ 2 * W'.a₃ * W'.a₄ * Q (2 : Fin 3) ^ 2 + W'.a₁ * W'.a₂ * W'.a₃ ^ 2 * Q (2 : Fin 3) ^ 2
      + 4 * W'.a₁ * W'.a₂ * W'.a₆ * Q (2 : Fin 3) ^ 2 - W'.a₁ * W'.a₄ ^ 2 * Q (2 : Fin 3) ^ 2 - W'.a₃ ^ 3 * Q (2 : Fin 3) ^ 2
      - 3 * W'.a₃ * W'.a₆ * Q (2 : Fin 3) ^ 2)
    + P (2 : Fin 3) ^ 2 * (3 * W'.a₂ * W'.a₆ * Q (0 : Fin 3) ^ 2 - W'.a₄ ^ 2 * Q (0 : Fin 3) ^ 2
      + W'.a₁ ^ 2 * W'.a₂ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) - W'.a₁ * W'.a₂ * W'.a₃ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3)
      + 3 * W'.a₁ * W'.a₃ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) + W'.a₂ ^ 2 * W'.a₃ ^ 2 * Q (0 : Fin 3) * Q (2 : Fin 3)
      + 4 * W'.a₂ ^ 2 * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) - W'.a₂ * W'.a₄ ^ 2 * Q (0 : Fin 3) * Q (2 : Fin 3)
      - 2 * W'.a₃ ^ 2 * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) - 3 * W'.a₄ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3)
      + W'.a₁ ^ 3 * W'.a₃ * W'.a₆ * Q (2 : Fin 3) ^ 2 - W'.a₁ ^ 2 * W'.a₃ ^ 2 * W'.a₄ * Q (2 : Fin 3) ^ 2
      + W'.a₁ ^ 2 * W'.a₄ * W'.a₆ * Q (2 : Fin 3) ^ 2 + W'.a₁ * W'.a₂ * W'.a₃ ^ 3 * Q (2 : Fin 3) ^ 2
      + 4 * W'.a₁ * W'.a₂ * W'.a₃ * W'.a₆ * Q (2 : Fin 3) ^ 2 - 2 * W'.a₁ * W'.a₃ * W'.a₄ ^ 2 * Q (2 : Fin 3) ^ 2
      + W'.a₂ * W'.a₃ ^ 2 * W'.a₄ * Q (2 : Fin 3) ^ 2 + 4 * W'.a₂ * W'.a₄ * W'.a₆ * Q (2 : Fin 3) ^ 2
      - W'.a₃ ^ 4 * Q (2 : Fin 3) ^ 2 - 6 * W'.a₃ ^ 2 * W'.a₆ * Q (2 : Fin 3) ^ 2 - W'.a₄ ^ 3 * Q (2 : Fin 3) ^ 2
      - 9 * W'.a₆ ^ 2 * Q (2 : Fin 3) ^ 2)
variable (W') in
def dblAddZ (P Q : Fin 3 → R) : R :=
  P (0 : Fin 3) ^ 2 * (3 * W'.a₁ * Q (0 : Fin 3) ^ 2 + 3 * Q (0 : Fin 3) * Q (1 : Fin 3) + W'.a₁ ^ 3 * Q (0 : Fin 3) * Q (2 : Fin 3)
      + 2 * W'.a₁ * W'.a₂ * Q (0 : Fin 3) * Q (2 : Fin 3) + W'.a₁ ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3) + W'.a₂ * Q (1 : Fin 3) * Q (2 : Fin 3)
      + W'.a₁ ^ 2 * W'.a₃ * Q (2 : Fin 3) ^ 2 + W'.a₁ * W'.a₄ * Q (2 : Fin 3) ^ 2)
    + P (0 : Fin 3) * P (1 : Fin 3) * (3 * Q (0 : Fin 3) ^ 2 + 2 * W'.a₁ ^ 2 * Q (0 : Fin 3) * Q (2 : Fin 3) + 2 * W'.a₂ * Q (0 : Fin 3) * Q (2 : Fin 3)
      + 2 * W'.a₁ * Q (1 : Fin 3) * Q (2 : Fin 3) + 2 * W'.a₁ * W'.a₃ * Q (2 : Fin 3) ^ 2 + W'.a₄ * Q (2 : Fin 3) ^ 2)
    + P (0 : Fin 3) * P (2 : Fin 3) * (W'.a₁ * W'.a₂ * Q (0 : Fin 3) ^ 2 + 3 * W'.a₃ * Q (0 : Fin 3) ^ 2 + 2 * W'.a₂ * Q (0 : Fin 3) * Q (1 : Fin 3)
      + 2 * W'.a₁ ^ 2 * W'.a₃ * Q (0 : Fin 3) * Q (2 : Fin 3) + 2 * W'.a₁ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3)
      + 2 * W'.a₂ * W'.a₃ * Q (0 : Fin 3) * Q (2 : Fin 3) + 2 * W'.a₁ * W'.a₃ * Q (1 : Fin 3) * Q (2 : Fin 3) + 2 * W'.a₄ * Q (1 : Fin 3) * Q (2 : Fin 3)
      + 2 * W'.a₁ * W'.a₃ ^ 2 * Q (2 : Fin 3) ^ 2 + 3 * W'.a₁ * W'.a₆ * Q (2 : Fin 3) ^ 2 + W'.a₃ * W'.a₄ * Q (2 : Fin 3) ^ 2)
    + P (1 : Fin 3) ^ 2 * (W'.a₁ * Q (0 : Fin 3) * Q (2 : Fin 3) + Q (1 : Fin 3) * Q (2 : Fin 3) + W'.a₃ * Q (2 : Fin 3) ^ 2)
    + P (1 : Fin 3) * P (2 : Fin 3) * (W'.a₂ * Q (0 : Fin 3) ^ 2 + 2 * W'.a₁ * W'.a₃ * Q (0 : Fin 3) * Q (2 : Fin 3) + 2 * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) + Q (1 : Fin 3) ^ 2
      + 2 * W'.a₃ * Q (1 : Fin 3) * Q (2 : Fin 3) + 2 * W'.a₃ ^ 2 * Q (2 : Fin 3) ^ 2 + 3 * W'.a₆ * Q (2 : Fin 3) ^ 2)
    + P (2 : Fin 3) ^ 2 * (W'.a₂ * W'.a₃ * Q (0 : Fin 3) ^ 2 + W'.a₄ * Q (0 : Fin 3) * Q (1 : Fin 3) + W'.a₁ * W'.a₃ ^ 2 * Q (0 : Fin 3) * Q (2 : Fin 3)
      + 2 * W'.a₃ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) + W'.a₃ ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3) + 3 * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3)
      + W'.a₃ ^ 3 * Q (2 : Fin 3) ^ 2 + 3 * W'.a₃ * W'.a₆ * Q (2 : Fin 3) ^ 2)
variable (W') in
def dblAddXYZ (P Q : Fin 3 → R) : Fin 3 → R :=
  ![W'.dblAddX P Q, W'.dblAddY P Q, W'.dblAddZ P Q]
theorem dblAddX_smul (P Q : Fin 3 → R) (u v : R) :
    W'.dblAddX (u • P) (v • Q) = (u * v) ^ 2 * W'.dblAddX P Q := by
  simp only [dblAddX, smul_fin3_ext]
  ring1
theorem dblAddY_smul (P Q : Fin 3 → R) (u v : R) :
    W'.dblAddY (u • P) (v • Q) = (u * v) ^ 2 * W'.dblAddY P Q := by
  simp only [dblAddY, smul_fin3_ext]
  ring1
theorem dblAddZ_smul (P Q : Fin 3 → R) (u v : R) :
    W'.dblAddZ (u • P) (v • Q) = (u * v) ^ 2 * W'.dblAddZ P Q := by
  simp only [dblAddZ, smul_fin3_ext]
  ring1
theorem dblAddXYZ_smul (P Q : Fin 3 → R) (u v : R) :
    W'.dblAddXYZ (u • P) (v • Q) = (u * v) ^ 2 • W'.dblAddXYZ P Q := by
  simp [dblAddXYZ, dblAddX_smul, dblAddY_smul, dblAddZ_smul]
theorem dblAddX_self {P : Fin 3 → R} (hP : W'.Equation P) : W'.dblAddX P P = W'.dblX P := by
  linear_combination (norm := (rw [dblAddX, dblX]; ring1))
    (W'.a₁ ^ 3 * P (0 : Fin 3) + 4 * W'.a₁ * W'.a₂ * P (0 : Fin 3) + 9 * W'.a₃ * P (0 : Fin 3) + 2 * W'.a₁ ^ 2 * P (1 : Fin 3)
      + 8 * W'.a₂ * P (1 : Fin 3) + W'.a₁ ^ 2 * W'.a₃ * P (2 : Fin 3) + 4 * W'.a₂ * W'.a₃ * P (2 : Fin 3))
      * (equation_iff _).mp hP
theorem dblAddY_self {P : Fin 3 → R} (hP : W'.Equation P) : W'.dblAddY P P = W'.dblY P := by
  linear_combination (norm := (rw [dblAddY, dblY, negY_eq, negDblY, dblX, dblZ, negY]; ring1))
    (-W'.a₁ ^ 4 * P (0 : Fin 3) - 6 * W'.a₁ ^ 2 * W'.a₂ * P (0 : Fin 3) - 8 * W'.a₂ ^ 2 * P (0 : Fin 3) - 3 * W'.a₄ * P (0 : Fin 3)
      - W'.a₁ ^ 3 * P (1 : Fin 3) - 4 * W'.a₁ * W'.a₂ * P (1 : Fin 3) + 12 * W'.a₃ * P (1 : Fin 3) - W'.a₁ ^ 3 * W'.a₃ * P (2 : Fin 3)
      - W'.a₁ ^ 2 * W'.a₄ * P (2 : Fin 3) - 4 * W'.a₁ * W'.a₂ * W'.a₃ * P (2 : Fin 3) - 4 * W'.a₂ * W'.a₄ * P (2 : Fin 3)
      + 6 * W'.a₃ ^ 2 * P (2 : Fin 3) + 9 * W'.a₆ * P (2 : Fin 3)) * (equation_iff _).mp hP
theorem dblAddZ_self {P : Fin 3 → R} (hP : W'.Equation P) : W'.dblAddZ P P = W'.dblZ P := by
  linear_combination (norm := (rw [dblAddZ, dblZ, negY]; ring1))
    (-3 * W'.a₁ * P (0 : Fin 3) - 6 * P (1 : Fin 3) - 3 * W'.a₃ * P (2 : Fin 3)) * (equation_iff _).mp hP
theorem dblAddXYZ_self {P : Fin 3 → R} (hP : W'.Equation P) : W'.dblAddXYZ P P = W'.dblXYZ P := by
  rw [dblAddXYZ, dblAddX_self hP, dblAddY_self hP, dblAddZ_self hP, dblXYZ]
set_option maxHeartbeats 2500000 in
private theorem addX_mul_dblAddZ_sub_addZ_mul_dblAddX (P Q : Fin 3 → R) :
    W'.addX P Q * W'.dblAddZ P Q - W'.addZ P Q * W'.dblAddX P Q =
      MvPolynomial.eval P W'.polynomial * (P (0 : Fin 3) * (3 * Q (0 : Fin 3) ^ 3 * Q (1 : Fin 3) + W'.a₁ ^ 3 * Q (0 : Fin 3) ^ 3 * Q (2 : Fin 3)
          + W'.a₁ * W'.a₂ * Q (0 : Fin 3) ^ 3 * Q (2 : Fin 3) + 6 * W'.a₃ * Q (0 : Fin 3) ^ 3 * Q (2 : Fin 3)
          + 3 * W'.a₁ ^ 2 * Q (0 : Fin 3) ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3) + 3 * W'.a₂ * Q (0 : Fin 3) ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3)
          + 3 * W'.a₁ ^ 2 * W'.a₃ * Q (0 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2 + 3 * W'.a₁ * W'.a₄ * Q (0 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2
          + 6 * W'.a₂ * W'.a₃ * Q (0 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2 - 3 * W'.a₁ * W'.a₃ * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 2
          + 3 * W'.a₄ * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 2 + 3 * W'.a₁ * W'.a₃ ^ 2 * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3
          + 9 * W'.a₁ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3 + 6 * W'.a₃ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3
          - 3 * Q (1 : Fin 3) ^ 3 * Q (2 : Fin 3) - 9 * W'.a₃ * Q (1 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2 - 6 * W'.a₃ ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 3
          + 3 * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 3 + W'.a₁ ^ 3 * W'.a₆ * Q (2 : Fin 3) ^ 4
          - W'.a₁ ^ 2 * W'.a₃ * W'.a₄ * Q (2 : Fin 3) ^ 4 + W'.a₁ * W'.a₂ * W'.a₃ ^ 2 * Q (2 : Fin 3) ^ 4
          + 4 * W'.a₁ * W'.a₂ * W'.a₆ * Q (2 : Fin 3) ^ 4 - W'.a₁ * W'.a₄ ^ 2 * Q (2 : Fin 3) ^ 4
          + 6 * W'.a₃ * W'.a₆ * Q (2 : Fin 3) ^ 4)
        + P (1 : Fin 3) * (W'.a₁ ^ 2 * Q (0 : Fin 3) ^ 3 * Q (2 : Fin 3) + W'.a₂ * Q (0 : Fin 3) ^ 3 * Q (2 : Fin 3) + 3 * W'.a₁ * Q (0 : Fin 3) ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3)
          + 3 * W'.a₁ * W'.a₃ * Q (0 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2 + 3 * W'.a₄ * Q (0 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2
          + 3 * Q (0 : Fin 3) * Q (1 : Fin 3) ^ 2 * Q (2 : Fin 3) + 3 * W'.a₃ * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 2
          + 3 * W'.a₃ ^ 2 * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3 + 9 * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3 + W'.a₁ ^ 2 * W'.a₆ * Q (2 : Fin 3) ^ 4
          - W'.a₁ * W'.a₃ * W'.a₄ * Q (2 : Fin 3) ^ 4 + W'.a₂ * W'.a₃ ^ 2 * Q (2 : Fin 3) ^ 4
          + 4 * W'.a₂ * W'.a₆ * Q (2 : Fin 3) ^ 4 - W'.a₄ ^ 2 * Q (2 : Fin 3) ^ 4)
        + P (2 : Fin 3) * (W'.a₁ ^ 2 * Q (0 : Fin 3) ^ 3 * Q (1 : Fin 3) + W'.a₂ * Q (0 : Fin 3) ^ 3 * Q (1 : Fin 3)
          + W'.a₁ ^ 2 * W'.a₃ * Q (0 : Fin 3) ^ 3 * Q (2 : Fin 3) + W'.a₂ * W'.a₃ * Q (0 : Fin 3) ^ 3 * Q (2 : Fin 3)
          + 3 * W'.a₁ * Q (0 : Fin 3) ^ 2 * Q (1 : Fin 3) ^ 2 + 6 * W'.a₁ * W'.a₃ * Q (0 : Fin 3) ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3)
          + 3 * W'.a₄ * Q (0 : Fin 3) ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3) + 3 * W'.a₁ * W'.a₃ ^ 2 * Q (0 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2
          + 3 * W'.a₃ * W'.a₄ * Q (0 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2 + 3 * Q (0 : Fin 3) * Q (1 : Fin 3) ^ 3
          + 6 * W'.a₃ * Q (0 : Fin 3) * Q (1 : Fin 3) ^ 2 * Q (2 : Fin 3) + 6 * W'.a₃ ^ 2 * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 2
          + 9 * W'.a₆ * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 2 + 3 * W'.a₃ ^ 3 * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3
          + 9 * W'.a₃ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3 + W'.a₁ ^ 2 * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 3
          - W'.a₁ * W'.a₃ * W'.a₄ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 3 + W'.a₂ * W'.a₃ ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 3
          + 4 * W'.a₂ * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 3 - W'.a₄ ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 3
          + W'.a₁ ^ 2 * W'.a₃ * W'.a₆ * Q (2 : Fin 3) ^ 4 - W'.a₁ * W'.a₃ ^ 2 * W'.a₄ * Q (2 : Fin 3) ^ 4
          + W'.a₂ * W'.a₃ ^ 3 * Q (2 : Fin 3) ^ 4 + 4 * W'.a₂ * W'.a₃ * W'.a₆ * Q (2 : Fin 3) ^ 4
          - W'.a₃ * W'.a₄ ^ 2 * Q (2 : Fin 3) ^ 4))
      + MvPolynomial.eval Q W'.polynomial * (Q (1 : Fin 3) * (-3 * P (0 : Fin 3) ^ 4 - W'.a₁ ^ 2 * P (0 : Fin 3) ^ 3 * P (2 : Fin 3)
          - 4 * W'.a₂ * P (0 : Fin 3) ^ 3 * P (2 : Fin 3) - 3 * W'.a₁ * W'.a₃ * P (0 : Fin 3) ^ 2 * P (2 : Fin 3) ^ 2
          - 6 * W'.a₄ * P (0 : Fin 3) ^ 2 * P (2 : Fin 3) ^ 2 - 3 * W'.a₃ ^ 2 * P (0 : Fin 3) * P (2 : Fin 3) ^ 3
          - 12 * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ 3 - W'.a₁ ^ 2 * W'.a₆ * P (2 : Fin 3) ^ 4
          + W'.a₁ * W'.a₃ * W'.a₄ * P (2 : Fin 3) ^ 4 - W'.a₂ * W'.a₃ ^ 2 * P (2 : Fin 3) ^ 4
          - 4 * W'.a₂ * W'.a₆ * P (2 : Fin 3) ^ 4 + W'.a₄ ^ 2 * P (2 : Fin 3) ^ 4)
        + Q (2 : Fin 3) * (-W'.a₁ ^ 3 * P (0 : Fin 3) ^ 4 - W'.a₁ * W'.a₂ * P (0 : Fin 3) ^ 4 - 6 * W'.a₃ * P (0 : Fin 3) ^ 4
          - 4 * W'.a₁ ^ 2 * P (0 : Fin 3) ^ 3 * P (1 : Fin 3) - W'.a₂ * P (0 : Fin 3) ^ 3 * P (1 : Fin 3)
          - 4 * W'.a₁ ^ 2 * W'.a₃ * P (0 : Fin 3) ^ 3 * P (2 : Fin 3) - 3 * W'.a₁ * W'.a₄ * P (0 : Fin 3) ^ 3 * P (2 : Fin 3)
          - 7 * W'.a₂ * W'.a₃ * P (0 : Fin 3) ^ 3 * P (2 : Fin 3) - 6 * W'.a₁ * P (0 : Fin 3) ^ 2 * P (1 : Fin 3) ^ 2
          - 3 * W'.a₁ * W'.a₃ * P (0 : Fin 3) ^ 2 * P (1 : Fin 3) * P (2 : Fin 3) - 3 * W'.a₄ * P (0 : Fin 3) ^ 2 * P (1 : Fin 3) * P (2 : Fin 3)
          - 6 * W'.a₁ * W'.a₃ ^ 2 * P (0 : Fin 3) ^ 2 * P (2 : Fin 3) ^ 2 - 9 * W'.a₁ * W'.a₆ * P (0 : Fin 3) ^ 2 * P (2 : Fin 3) ^ 2
          - 9 * W'.a₃ * W'.a₄ * P (0 : Fin 3) ^ 2 * P (2 : Fin 3) ^ 2 - 3 * P (0 : Fin 3) * P (1 : Fin 3) ^ 3
          - 9 * W'.a₆ * P (0 : Fin 3) * P (1 : Fin 3) * P (2 : Fin 3) ^ 2 - W'.a₁ ^ 3 * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ 3
          + W'.a₁ ^ 2 * W'.a₃ * W'.a₄ * P (0 : Fin 3) * P (2 : Fin 3) ^ 3 - W'.a₁ * W'.a₂ * W'.a₃ ^ 2 * P (0 : Fin 3) * P (2 : Fin 3) ^ 3
          - 4 * W'.a₁ * W'.a₂ * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ 3 + W'.a₁ * W'.a₄ ^ 2 * P (0 : Fin 3) * P (2 : Fin 3) ^ 3
          - 3 * W'.a₃ ^ 3 * P (0 : Fin 3) * P (2 : Fin 3) ^ 3 - 15 * W'.a₃ * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ 3
          - W'.a₁ ^ 2 * W'.a₆ * P (1 : Fin 3) * P (2 : Fin 3) ^ 3 + W'.a₁ * W'.a₃ * W'.a₄ * P (1 : Fin 3) * P (2 : Fin 3) ^ 3
          - W'.a₂ * W'.a₃ ^ 2 * P (1 : Fin 3) * P (2 : Fin 3) ^ 3 - 4 * W'.a₂ * W'.a₆ * P (1 : Fin 3) * P (2 : Fin 3) ^ 3
          + W'.a₄ ^ 2 * P (1 : Fin 3) * P (2 : Fin 3) ^ 3 - W'.a₁ ^ 2 * W'.a₃ * W'.a₆ * P (2 : Fin 3) ^ 4
          + W'.a₁ * W'.a₃ ^ 2 * W'.a₄ * P (2 : Fin 3) ^ 4 - W'.a₂ * W'.a₃ ^ 3 * P (2 : Fin 3) ^ 4
          - 4 * W'.a₂ * W'.a₃ * W'.a₆ * P (2 : Fin 3) ^ 4 + W'.a₃ * W'.a₄ ^ 2 * P (2 : Fin 3) ^ 4)) := by
  rw [eval_polynomial, eval_polynomial]
  simp only [addX, addZ, dblAddX, dblAddZ]
  ring1
theorem addX_mul_dblAddZ {P Q : Fin 3 → R} (hP : W'.Equation P) (hQ : W'.Equation Q) :
    W'.addX P Q * W'.dblAddZ P Q = W'.addZ P Q * W'.dblAddX P Q := by
  rw [← sub_eq_zero, addX_mul_dblAddZ_sub_addZ_mul_dblAddX, hP, hQ, zero_mul, zero_mul, add_zero]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4700000 in
private theorem addX_mul_negY_dblAddXYZ_sub_negAddY_mul_dblAddX (P Q : Fin 3 → R) :
    W'.addX P Q * W'.negY (W'.dblAddXYZ P Q) - W'.negAddY P Q * W'.dblAddX P Q =
      MvPolynomial.eval P W'.polynomial * (P (0 : Fin 3) * (W'.a₁ ^ 2 * W'.a₂ * Q (0 : Fin 3) ^ 4
          - 3 * W'.a₁ * W'.a₃ * Q (0 : Fin 3) ^ 4 + W'.a₂ ^ 2 * Q (0 : Fin 3) ^ 4 + 3 * W'.a₄ * Q (0 : Fin 3) ^ 4
          + 3 * W'.a₁ * W'.a₂ * Q (0 : Fin 3) ^ 3 * Q (1 : Fin 3) - 6 * W'.a₃ * Q (0 : Fin 3) ^ 3 * Q (1 : Fin 3)
          + W'.a₁ ^ 2 * W'.a₄ * Q (0 : Fin 3) ^ 3 * Q (2 : Fin 3) + 7 * W'.a₂ * W'.a₄ * Q (0 : Fin 3) ^ 3 * Q (2 : Fin 3)
          - 3 * W'.a₃ ^ 2 * Q (0 : Fin 3) ^ 3 * Q (2 : Fin 3) + 9 * W'.a₆ * Q (0 : Fin 3) ^ 3 * Q (2 : Fin 3)
          + 3 * W'.a₂ * Q (0 : Fin 3) ^ 2 * Q (1 : Fin 3) ^ 2 + 3 * W'.a₁ ^ 2 * W'.a₃ * Q (0 : Fin 3) ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3)
          - 3 * W'.a₂ * W'.a₃ * Q (0 : Fin 3) ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3) + 18 * W'.a₂ * W'.a₆ * Q (0 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2
          + 6 * W'.a₄ ^ 2 * Q (0 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2 + 9 * W'.a₁ * W'.a₃ * Q (0 : Fin 3) * Q (1 : Fin 3) ^ 2 * Q (2 : Fin 3)
          + 6 * W'.a₁ * W'.a₃ ^ 2 * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 2 - 9 * W'.a₁ * W'.a₆ * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 2
          - 6 * W'.a₃ * W'.a₄ * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 2 + W'.a₁ ^ 2 * W'.a₂ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3
          - W'.a₁ * W'.a₂ * W'.a₃ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3
          - 3 * W'.a₁ * W'.a₃ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3 + W'.a₂ ^ 2 * W'.a₃ ^ 2 * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3
          + 4 * W'.a₂ ^ 2 * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3 - W'.a₂ * W'.a₄ ^ 2 * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3
          + 21 * W'.a₄ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3 + 6 * W'.a₃ * Q (1 : Fin 3) ^ 3 * Q (2 : Fin 3)
          + 9 * W'.a₃ ^ 2 * Q (1 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2 - 9 * W'.a₆ * Q (1 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2
          + 3 * W'.a₃ ^ 3 * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 3 - 15 * W'.a₃ * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 3
          + W'.a₁ ^ 2 * W'.a₄ * W'.a₆ * Q (2 : Fin 3) ^ 4 - W'.a₁ * W'.a₃ * W'.a₄ ^ 2 * Q (2 : Fin 3) ^ 4
          + W'.a₂ * W'.a₃ ^ 2 * W'.a₄ * Q (2 : Fin 3) ^ 4 + 4 * W'.a₂ * W'.a₄ * W'.a₆ * Q (2 : Fin 3) ^ 4
          - 3 * W'.a₃ ^ 2 * W'.a₆ * Q (2 : Fin 3) ^ 4 - W'.a₄ ^ 3 * Q (2 : Fin 3) ^ 4 + 9 * W'.a₆ ^ 2 * Q (2 : Fin 3) ^ 4)
          + P (1 : Fin 3) * (-W'.a₁ ^ 3 * Q (0 : Fin 3) ^ 4 - W'.a₁ * W'.a₂ * Q (0 : Fin 3) ^ 4 - 4 * W'.a₁ ^ 2 * Q (0 : Fin 3) ^ 3 * Q (1 : Fin 3)
          - W'.a₂ * Q (0 : Fin 3) ^ 3 * Q (1 : Fin 3) - 4 * W'.a₁ ^ 2 * W'.a₃ * Q (0 : Fin 3) ^ 3 * Q (2 : Fin 3)
          - 3 * W'.a₁ * W'.a₄ * Q (0 : Fin 3) ^ 3 * Q (2 : Fin 3) - W'.a₂ * W'.a₃ * Q (0 : Fin 3) ^ 3 * Q (2 : Fin 3)
          - 6 * W'.a₁ * Q (0 : Fin 3) ^ 2 * Q (1 : Fin 3) ^ 2 - 9 * W'.a₁ * W'.a₃ * Q (0 : Fin 3) ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3)
          - 3 * W'.a₄ * Q (0 : Fin 3) ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3) - 6 * W'.a₁ * W'.a₃ ^ 2 * Q (0 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2
          - 9 * W'.a₁ * W'.a₆ * Q (0 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2 - 3 * W'.a₃ * W'.a₄ * Q (0 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2
          - 3 * Q (0 : Fin 3) * Q (1 : Fin 3) ^ 3 - 6 * W'.a₃ * Q (0 : Fin 3) * Q (1 : Fin 3) ^ 2 * Q (2 : Fin 3)
          - 6 * W'.a₃ ^ 2 * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 2 - 9 * W'.a₆ * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 2
          - W'.a₁ ^ 3 * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3 + W'.a₁ ^ 2 * W'.a₃ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3
          - W'.a₁ * W'.a₂ * W'.a₃ ^ 2 * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3 - 4 * W'.a₁ * W'.a₂ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3
          + W'.a₁ * W'.a₄ ^ 2 * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3 - 3 * W'.a₃ ^ 3 * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3
          - 9 * W'.a₃ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3 - W'.a₁ ^ 2 * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 3
          + W'.a₁ * W'.a₃ * W'.a₄ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 3 - W'.a₂ * W'.a₃ ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 3
          - 4 * W'.a₂ * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 3 + W'.a₄ ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 3
          - W'.a₁ ^ 2 * W'.a₃ * W'.a₆ * Q (2 : Fin 3) ^ 4 + W'.a₁ * W'.a₃ ^ 2 * W'.a₄ * Q (2 : Fin 3) ^ 4
          - W'.a₂ * W'.a₃ ^ 3 * Q (2 : Fin 3) ^ 4 - 4 * W'.a₂ * W'.a₃ * W'.a₆ * Q (2 : Fin 3) ^ 4
          + W'.a₃ * W'.a₄ ^ 2 * Q (2 : Fin 3) ^ 4) + P (2 : Fin 3) * (W'.a₁ ^ 2 * W'.a₄ * Q (0 : Fin 3) ^ 4
          + W'.a₂ * W'.a₄ * Q (0 : Fin 3) ^ 4 - W'.a₁ ^ 2 * W'.a₃ * Q (0 : Fin 3) ^ 3 * Q (1 : Fin 3)
          + 3 * W'.a₁ * W'.a₄ * Q (0 : Fin 3) ^ 3 * Q (1 : Fin 3) - W'.a₂ * W'.a₃ * Q (0 : Fin 3) ^ 3 * Q (1 : Fin 3)
          + 3 * W'.a₁ ^ 2 * W'.a₆ * Q (0 : Fin 3) ^ 3 * Q (2 : Fin 3) + 3 * W'.a₁ * W'.a₃ * W'.a₄ * Q (0 : Fin 3) ^ 3 * Q (2 : Fin 3)
          + 3 * W'.a₂ * W'.a₆ * Q (0 : Fin 3) ^ 3 * Q (2 : Fin 3) + 3 * W'.a₄ ^ 2 * Q (0 : Fin 3) ^ 3 * Q (2 : Fin 3)
          - 3 * W'.a₁ * W'.a₃ * Q (0 : Fin 3) ^ 2 * Q (1 : Fin 3) ^ 2 + 3 * W'.a₄ * Q (0 : Fin 3) ^ 2 * Q (1 : Fin 3) ^ 2
          - 3 * W'.a₁ * W'.a₃ ^ 2 * Q (0 : Fin 3) ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3) + 9 * W'.a₁ * W'.a₆ * Q (0 : Fin 3) ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3)
          + 9 * W'.a₁ * W'.a₃ * W'.a₆ * Q (0 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2
          + 3 * W'.a₃ ^ 2 * W'.a₄ * Q (0 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2 + 18 * W'.a₄ * W'.a₆ * Q (0 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2
          - 3 * W'.a₃ * Q (0 : Fin 3) * Q (1 : Fin 3) ^ 3 - 3 * W'.a₃ ^ 2 * Q (0 : Fin 3) * Q (1 : Fin 3) ^ 2 * Q (2 : Fin 3)
          + 9 * W'.a₆ * Q (0 : Fin 3) * Q (1 : Fin 3) ^ 2 * Q (2 : Fin 3) - 3 * W'.a₃ ^ 3 * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 2
          + W'.a₁ ^ 2 * W'.a₄ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3 - W'.a₁ * W'.a₃ * W'.a₄ ^ 2 * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3
          + W'.a₂ * W'.a₃ ^ 2 * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3 + 4 * W'.a₂ * W'.a₄ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3
          + 9 * W'.a₃ ^ 2 * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3 - W'.a₄ ^ 3 * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3
          + 27 * W'.a₆ ^ 2 * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3 - W'.a₁ ^ 2 * W'.a₃ * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 3
          + W'.a₁ * W'.a₃ ^ 2 * W'.a₄ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 3 - W'.a₂ * W'.a₃ ^ 3 * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 3
          - 4 * W'.a₂ * W'.a₃ * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 3 + W'.a₃ * W'.a₄ ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 3
          + 3 * W'.a₁ ^ 2 * W'.a₆ ^ 2 * Q (2 : Fin 3) ^ 4 - 3 * W'.a₁ * W'.a₃ * W'.a₄ * W'.a₆ * Q (2 : Fin 3) ^ 4
          + 3 * W'.a₂ * W'.a₃ ^ 2 * W'.a₆ * Q (2 : Fin 3) ^ 4 + 12 * W'.a₂ * W'.a₆ ^ 2 * Q (2 : Fin 3) ^ 4
          - 3 * W'.a₄ ^ 2 * W'.a₆ * Q (2 : Fin 3) ^ 4))
      + MvPolynomial.eval Q W'.polynomial * (Q (0 : Fin 3) * (-W'.a₁ ^ 2 * W'.a₂ * P (0 : Fin 3) ^ 4
          + 3 * W'.a₁ * W'.a₃ * P (0 : Fin 3) ^ 4 - W'.a₂ ^ 2 * P (0 : Fin 3) ^ 4 - 3 * W'.a₄ * P (0 : Fin 3) ^ 4
          + W'.a₁ ^ 3 * P (0 : Fin 3) ^ 3 * P (1 : Fin 3) - 2 * W'.a₁ * W'.a₂ * P (0 : Fin 3) ^ 3 * P (1 : Fin 3)
          - W'.a₁ ^ 2 * W'.a₄ * P (0 : Fin 3) ^ 3 * P (2 : Fin 3) - 7 * W'.a₂ * W'.a₄ * P (0 : Fin 3) ^ 3 * P (2 : Fin 3)
          + 3 * W'.a₁ ^ 2 * P (0 : Fin 3) ^ 2 * P (1 : Fin 3) ^ 2 - 3 * W'.a₂ * P (0 : Fin 3) ^ 2 * P (1 : Fin 3) ^ 2
          + 3 * W'.a₁ * W'.a₄ * P (0 : Fin 3) ^ 2 * P (1 : Fin 3) * P (2 : Fin 3) - 3 * W'.a₂ * W'.a₃ * P (0 : Fin 3) ^ 2 * P (1 : Fin 3) * P (2 : Fin 3)
          - 3 * W'.a₂ * W'.a₃ ^ 2 * P (0 : Fin 3) ^ 2 * P (2 : Fin 3) ^ 2 - 9 * W'.a₂ * W'.a₆ * P (0 : Fin 3) ^ 2 * P (2 : Fin 3) ^ 2
          - 6 * W'.a₄ ^ 2 * P (0 : Fin 3) ^ 2 * P (2 : Fin 3) ^ 2 + 3 * W'.a₁ * P (0 : Fin 3) * P (1 : Fin 3) ^ 3
          + 9 * W'.a₁ * W'.a₆ * P (0 : Fin 3) * P (1 : Fin 3) * P (2 : Fin 3) ^ 2 - W'.a₁ ^ 2 * W'.a₂ * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ 3
          + W'.a₁ * W'.a₂ * W'.a₃ * W'.a₄ * P (0 : Fin 3) * P (2 : Fin 3) ^ 3
          + 3 * W'.a₁ * W'.a₃ * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ 3 - W'.a₂ ^ 2 * W'.a₃ ^ 2 * P (0 : Fin 3) * P (2 : Fin 3) ^ 3
          - 4 * W'.a₂ ^ 2 * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ 3 + W'.a₂ * W'.a₄ ^ 2 * P (0 : Fin 3) * P (2 : Fin 3) ^ 3
          - 3 * W'.a₃ ^ 2 * W'.a₄ * P (0 : Fin 3) * P (2 : Fin 3) ^ 3 - 12 * W'.a₄ * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ 3
          + W'.a₁ ^ 3 * W'.a₆ * P (1 : Fin 3) * P (2 : Fin 3) ^ 3 - W'.a₁ ^ 2 * W'.a₃ * W'.a₄ * P (1 : Fin 3) * P (2 : Fin 3) ^ 3
          + W'.a₁ * W'.a₂ * W'.a₃ ^ 2 * P (1 : Fin 3) * P (2 : Fin 3) ^ 3 + 4 * W'.a₁ * W'.a₂ * W'.a₆ * P (1 : Fin 3) * P (2 : Fin 3) ^ 3
          - W'.a₁ * W'.a₄ ^ 2 * P (1 : Fin 3) * P (2 : Fin 3) ^ 3 - W'.a₁ ^ 2 * W'.a₄ * W'.a₆ * P (2 : Fin 3) ^ 4
          + W'.a₁ * W'.a₃ * W'.a₄ ^ 2 * P (2 : Fin 3) ^ 4 - W'.a₂ * W'.a₃ ^ 2 * W'.a₄ * P (2 : Fin 3) ^ 4
          - 4 * W'.a₂ * W'.a₄ * W'.a₆ * P (2 : Fin 3) ^ 4 + W'.a₄ ^ 3 * P (2 : Fin 3) ^ 4) + Q (1 : Fin 3) * (6 * W'.a₃ * P (0 : Fin 3) ^ 4
          + W'.a₁ ^ 2 * P (0 : Fin 3) ^ 3 * P (1 : Fin 3) + W'.a₂ * P (0 : Fin 3) ^ 3 * P (1 : Fin 3) + W'.a₁ ^ 2 * W'.a₃ * P (0 : Fin 3) ^ 3 * P (2 : Fin 3)
          + 7 * W'.a₂ * W'.a₃ * P (0 : Fin 3) ^ 3 * P (2 : Fin 3) + 3 * W'.a₁ * P (0 : Fin 3) ^ 2 * P (1 : Fin 3) ^ 2
          + 3 * W'.a₄ * P (0 : Fin 3) ^ 2 * P (1 : Fin 3) * P (2 : Fin 3) + 3 * W'.a₁ * W'.a₃ ^ 2 * P (0 : Fin 3) ^ 2 * P (2 : Fin 3) ^ 2
          + 9 * W'.a₃ * W'.a₄ * P (0 : Fin 3) ^ 2 * P (2 : Fin 3) ^ 2 + 3 * P (0 : Fin 3) * P (1 : Fin 3) ^ 3
          + 9 * W'.a₆ * P (0 : Fin 3) * P (1 : Fin 3) * P (2 : Fin 3) ^ 2 + 3 * W'.a₃ ^ 3 * P (0 : Fin 3) * P (2 : Fin 3) ^ 3
          + 15 * W'.a₃ * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ 3 + W'.a₁ ^ 2 * W'.a₆ * P (1 : Fin 3) * P (2 : Fin 3) ^ 3
          - W'.a₁ * W'.a₃ * W'.a₄ * P (1 : Fin 3) * P (2 : Fin 3) ^ 3 + W'.a₂ * W'.a₃ ^ 2 * P (1 : Fin 3) * P (2 : Fin 3) ^ 3
          + 4 * W'.a₂ * W'.a₆ * P (1 : Fin 3) * P (2 : Fin 3) ^ 3 - W'.a₄ ^ 2 * P (1 : Fin 3) * P (2 : Fin 3) ^ 3
          + W'.a₁ ^ 2 * W'.a₃ * W'.a₆ * P (2 : Fin 3) ^ 4 - W'.a₁ * W'.a₃ ^ 2 * W'.a₄ * P (2 : Fin 3) ^ 4
          + W'.a₂ * W'.a₃ ^ 3 * P (2 : Fin 3) ^ 4 + 4 * W'.a₂ * W'.a₃ * W'.a₆ * P (2 : Fin 3) ^ 4
          - W'.a₃ * W'.a₄ ^ 2 * P (2 : Fin 3) ^ 4) + Q (2 : Fin 3) * (-W'.a₁ ^ 2 * W'.a₄ * P (0 : Fin 3) ^ 4
          - W'.a₂ * W'.a₄ * P (0 : Fin 3) ^ 4 + 3 * W'.a₃ ^ 2 * P (0 : Fin 3) ^ 4 - 9 * W'.a₆ * P (0 : Fin 3) ^ 4
          + W'.a₁ ^ 2 * W'.a₃ * P (0 : Fin 3) ^ 3 * P (1 : Fin 3) - 3 * W'.a₁ * W'.a₄ * P (0 : Fin 3) ^ 3 * P (1 : Fin 3)
          + W'.a₂ * W'.a₃ * P (0 : Fin 3) ^ 3 * P (1 : Fin 3) - 3 * W'.a₁ ^ 2 * W'.a₆ * P (0 : Fin 3) ^ 3 * P (2 : Fin 3)
          - 3 * W'.a₁ * W'.a₃ * W'.a₄ * P (0 : Fin 3) ^ 3 * P (2 : Fin 3) + 3 * W'.a₂ * W'.a₃ ^ 2 * P (0 : Fin 3) ^ 3 * P (2 : Fin 3)
          - 12 * W'.a₂ * W'.a₆ * P (0 : Fin 3) ^ 3 * P (2 : Fin 3) - 3 * W'.a₄ ^ 2 * P (0 : Fin 3) ^ 3 * P (2 : Fin 3)
          + 3 * W'.a₁ * W'.a₃ * P (0 : Fin 3) ^ 2 * P (1 : Fin 3) ^ 2 - 3 * W'.a₄ * P (0 : Fin 3) ^ 2 * P (1 : Fin 3) ^ 2
          - 9 * W'.a₁ * W'.a₃ * W'.a₆ * P (0 : Fin 3) ^ 2 * P (2 : Fin 3) ^ 2 - 27 * W'.a₄ * W'.a₆ * P (0 : Fin 3) ^ 2 * P (2 : Fin 3) ^ 2
          + 3 * W'.a₃ * P (0 : Fin 3) * P (1 : Fin 3) ^ 3 + 9 * W'.a₃ * W'.a₆ * P (0 : Fin 3) * P (1 : Fin 3) * P (2 : Fin 3) ^ 2
          - W'.a₁ ^ 2 * W'.a₄ * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ 3 + W'.a₁ * W'.a₃ * W'.a₄ ^ 2 * P (0 : Fin 3) * P (2 : Fin 3) ^ 3
          - W'.a₂ * W'.a₃ ^ 2 * W'.a₄ * P (0 : Fin 3) * P (2 : Fin 3) ^ 3 - 4 * W'.a₂ * W'.a₄ * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ 3
          - 6 * W'.a₃ ^ 2 * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ 3 + W'.a₄ ^ 3 * P (0 : Fin 3) * P (2 : Fin 3) ^ 3
          - 36 * W'.a₆ ^ 2 * P (0 : Fin 3) * P (2 : Fin 3) ^ 3 + W'.a₁ ^ 2 * W'.a₃ * W'.a₆ * P (1 : Fin 3) * P (2 : Fin 3) ^ 3
          - W'.a₁ * W'.a₃ ^ 2 * W'.a₄ * P (1 : Fin 3) * P (2 : Fin 3) ^ 3 + W'.a₂ * W'.a₃ ^ 3 * P (1 : Fin 3) * P (2 : Fin 3) ^ 3
          + 4 * W'.a₂ * W'.a₃ * W'.a₆ * P (1 : Fin 3) * P (2 : Fin 3) ^ 3 - W'.a₃ * W'.a₄ ^ 2 * P (1 : Fin 3) * P (2 : Fin 3) ^ 3
          - 3 * W'.a₁ ^ 2 * W'.a₆ ^ 2 * P (2 : Fin 3) ^ 4 + 3 * W'.a₁ * W'.a₃ * W'.a₄ * W'.a₆ * P (2 : Fin 3) ^ 4
          - 3 * W'.a₂ * W'.a₃ ^ 2 * W'.a₆ * P (2 : Fin 3) ^ 4 - 12 * W'.a₂ * W'.a₆ ^ 2 * P (2 : Fin 3) ^ 4
          + 3 * W'.a₄ ^ 2 * W'.a₆ * P (2 : Fin 3) ^ 4)) := by
  rw [dblAddXYZ, negY_eq, eval_polynomial, eval_polynomial]
  simp only [addX, negAddY, dblAddX, dblAddY, dblAddZ]
  ring1
theorem addX_mul_dblAddY {P Q : Fin 3 → R} (hP : W'.Equation P) (hQ : W'.Equation Q) :
    W'.addX P Q * W'.dblAddY P Q = W'.addY P Q * W'.dblAddX P Q := by
  have h := addX_mul_negY_dblAddXYZ_sub_negAddY_mul_dblAddX (W' := W') P Q
  rw [hP, hQ, zero_mul, zero_mul, add_zero, dblAddXYZ, negY_eq] at h
  rw [addY, negY_eq]
  linear_combination -h - W'.a₃ * addX_mul_dblAddZ hP hQ
set_option maxHeartbeats 3200000 in
private theorem negAddY_mul_dblAddZ_sub_addZ_mul_negY_dblAddXYZ (P Q : Fin 3 → R) :
    W'.negAddY P Q * W'.dblAddZ P Q - W'.addZ P Q * W'.negY (W'.dblAddXYZ P Q) =
      MvPolynomial.eval P W'.polynomial * (P (0 : Fin 3) * (3 * W'.a₁ ^ 2 * Q (0 : Fin 3) ^ 4 + 6 * W'.a₂ * Q (0 : Fin 3) ^ 4
          + 6 * W'.a₁ * Q (0 : Fin 3) ^ 3 * Q (1 : Fin 3) + W'.a₁ ^ 2 * W'.a₂ * Q (0 : Fin 3) ^ 3 * Q (2 : Fin 3)
          + 9 * W'.a₁ * W'.a₃ * Q (0 : Fin 3) ^ 3 * Q (2 : Fin 3) + 4 * W'.a₂ ^ 2 * Q (0 : Fin 3) ^ 3 * Q (2 : Fin 3)
          + 12 * W'.a₄ * Q (0 : Fin 3) ^ 3 * Q (2 : Fin 3) + 9 * Q (0 : Fin 3) ^ 2 * Q (1 : Fin 3) ^ 2
          - 3 * W'.a₁ * W'.a₂ * Q (0 : Fin 3) ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3) + 9 * W'.a₃ * Q (0 : Fin 3) ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3)
          + 3 * W'.a₁ * W'.a₂ * W'.a₃ * Q (0 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2 + 9 * W'.a₂ * W'.a₄ * Q (0 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2
          + 9 * W'.a₃ ^ 2 * Q (0 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2 + 27 * W'.a₆ * Q (0 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2
          + 3 * W'.a₁ ^ 2 * Q (0 : Fin 3) * Q (1 : Fin 3) ^ 2 * Q (2 : Fin 3) - 6 * W'.a₁ * W'.a₄ * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 2
          + 3 * W'.a₁ ^ 2 * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3 - 3 * W'.a₁ * W'.a₃ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3
          + 6 * W'.a₂ * W'.a₃ ^ 2 * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3 + 24 * W'.a₂ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3
          + 3 * W'.a₁ * Q (1 : Fin 3) ^ 3 * Q (2 : Fin 3) + 3 * W'.a₁ * W'.a₃ * Q (1 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2
          - 3 * W'.a₄ * Q (1 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2 - 3 * W'.a₁ * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 3
          - 3 * W'.a₃ * W'.a₄ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 3 + W'.a₁ ^ 2 * W'.a₂ * W'.a₆ * Q (2 : Fin 3) ^ 4
          - W'.a₁ * W'.a₂ * W'.a₃ * W'.a₄ * Q (2 : Fin 3) ^ 4 + W'.a₂ ^ 2 * W'.a₃ ^ 2 * Q (2 : Fin 3) ^ 4
          + 4 * W'.a₂ ^ 2 * W'.a₆ * Q (2 : Fin 3) ^ 4 - W'.a₂ * W'.a₄ ^ 2 * Q (2 : Fin 3) ^ 4
          + 3 * W'.a₄ * W'.a₆ * Q (2 : Fin 3) ^ 4) + P (2 : Fin 3) * (W'.a₁ ^ 2 * W'.a₂ * Q (0 : Fin 3) ^ 4 + W'.a₂ ^ 2 * Q (0 : Fin 3) ^ 4
          - W'.a₁ ^ 3 * Q (0 : Fin 3) ^ 3 * Q (1 : Fin 3) + 2 * W'.a₁ * W'.a₂ * Q (0 : Fin 3) ^ 3 * Q (1 : Fin 3)
          + W'.a₁ ^ 2 * W'.a₄ * Q (0 : Fin 3) ^ 3 * Q (2 : Fin 3) + 3 * W'.a₁ * W'.a₂ * W'.a₃ * Q (0 : Fin 3) ^ 3 * Q (2 : Fin 3)
          + 4 * W'.a₂ * W'.a₄ * Q (0 : Fin 3) ^ 3 * Q (2 : Fin 3) - 3 * W'.a₁ ^ 2 * Q (0 : Fin 3) ^ 2 * Q (1 : Fin 3) ^ 2
          + 3 * W'.a₂ * Q (0 : Fin 3) ^ 2 * Q (1 : Fin 3) ^ 2 - 3 * W'.a₁ ^ 2 * W'.a₃ * Q (0 : Fin 3) ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3)
          + 3 * W'.a₂ * W'.a₃ * Q (0 : Fin 3) ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3) + 3 * W'.a₁ * W'.a₃ * W'.a₄ * Q (0 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2
          + 3 * W'.a₂ * W'.a₃ ^ 2 * Q (0 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2 + 9 * W'.a₂ * W'.a₆ * Q (0 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2
          + 3 * W'.a₄ ^ 2 * Q (0 : Fin 3) ^ 2 * Q (2 : Fin 3) ^ 2 - 3 * W'.a₁ * Q (0 : Fin 3) * Q (1 : Fin 3) ^ 3
          - 3 * W'.a₁ * W'.a₃ * Q (0 : Fin 3) * Q (1 : Fin 3) ^ 2 * Q (2 : Fin 3) + 3 * W'.a₄ * Q (0 : Fin 3) * Q (1 : Fin 3) ^ 2 * Q (2 : Fin 3)
          - 3 * W'.a₁ * W'.a₃ ^ 2 * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 2 - 9 * W'.a₁ * W'.a₆ * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 2
          + 3 * W'.a₃ * W'.a₄ * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 2 + W'.a₁ ^ 2 * W'.a₂ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3
          - W'.a₁ * W'.a₂ * W'.a₃ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3 + W'.a₂ ^ 2 * W'.a₃ ^ 2 * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3
          + 4 * W'.a₂ ^ 2 * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3 - W'.a₂ * W'.a₄ ^ 2 * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3
          + 3 * W'.a₃ ^ 2 * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3 + 9 * W'.a₄ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ 3
          - W'.a₁ ^ 3 * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 3 + W'.a₁ ^ 2 * W'.a₃ * W'.a₄ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 3
          - W'.a₁ * W'.a₂ * W'.a₃ ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 3 - 4 * W'.a₁ * W'.a₂ * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 3
          + W'.a₁ * W'.a₄ ^ 2 * Q (1 : Fin 3) * Q (2 : Fin 3) ^ 3 + W'.a₁ ^ 2 * W'.a₄ * W'.a₆ * Q (2 : Fin 3) ^ 4
          - W'.a₁ * W'.a₃ * W'.a₄ ^ 2 * Q (2 : Fin 3) ^ 4 + W'.a₂ * W'.a₃ ^ 2 * W'.a₄ * Q (2 : Fin 3) ^ 4
          + 4 * W'.a₂ * W'.a₄ * W'.a₆ * Q (2 : Fin 3) ^ 4 - W'.a₄ ^ 3 * Q (2 : Fin 3) ^ 4))
      + MvPolynomial.eval Q W'.polynomial * (Q (0 : Fin 3) * (-3 * W'.a₁ ^ 2 * P (0 : Fin 3) ^ 4 - 6 * W'.a₂ * P (0 : Fin 3) ^ 4
          - 9 * W'.a₁ * P (0 : Fin 3) ^ 3 * P (1 : Fin 3) - W'.a₁ ^ 2 * W'.a₂ * P (0 : Fin 3) ^ 3 * P (2 : Fin 3)
          - 9 * W'.a₁ * W'.a₃ * P (0 : Fin 3) ^ 3 * P (2 : Fin 3) - 4 * W'.a₂ ^ 2 * P (0 : Fin 3) ^ 3 * P (2 : Fin 3)
          - 9 * W'.a₄ * P (0 : Fin 3) ^ 3 * P (2 : Fin 3) - 9 * P (0 : Fin 3) ^ 2 * P (1 : Fin 3) ^ 2 - 9 * W'.a₃ * P (0 : Fin 3) ^ 2 * P (1 : Fin 3) * P (2 : Fin 3)
          - 3 * W'.a₁ * W'.a₂ * W'.a₃ * P (0 : Fin 3) ^ 2 * P (2 : Fin 3) ^ 2 - 6 * W'.a₂ * W'.a₄ * P (0 : Fin 3) ^ 2 * P (2 : Fin 3) ^ 2
          - 9 * W'.a₃ ^ 2 * P (0 : Fin 3) ^ 2 * P (2 : Fin 3) ^ 2 - 27 * W'.a₆ * P (0 : Fin 3) ^ 2 * P (2 : Fin 3) ^ 2
          - 3 * W'.a₁ ^ 2 * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ 3 + 3 * W'.a₁ * W'.a₃ * W'.a₄ * P (0 : Fin 3) * P (2 : Fin 3) ^ 3
          - 6 * W'.a₂ * W'.a₃ ^ 2 * P (0 : Fin 3) * P (2 : Fin 3) ^ 3 - 24 * W'.a₂ * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ 3
          + 3 * W'.a₄ ^ 2 * P (0 : Fin 3) * P (2 : Fin 3) ^ 3 - W'.a₁ ^ 2 * W'.a₂ * W'.a₆ * P (2 : Fin 3) ^ 4
          + W'.a₁ * W'.a₂ * W'.a₃ * W'.a₄ * P (2 : Fin 3) ^ 4 - W'.a₂ ^ 2 * W'.a₃ ^ 2 * P (2 : Fin 3) ^ 4
          - 4 * W'.a₂ ^ 2 * W'.a₆ * P (2 : Fin 3) ^ 4 + W'.a₂ * W'.a₄ ^ 2 * P (2 : Fin 3) ^ 4)
          + Q (1 : Fin 3) * (3 * W'.a₁ * P (0 : Fin 3) ^ 4 + W'.a₁ ^ 3 * P (0 : Fin 3) ^ 3 * P (2 : Fin 3)
          + 4 * W'.a₁ * W'.a₂ * P (0 : Fin 3) ^ 3 * P (2 : Fin 3) + 3 * W'.a₁ ^ 2 * W'.a₃ * P (0 : Fin 3) ^ 2 * P (2 : Fin 3) ^ 2
          + 6 * W'.a₁ * W'.a₄ * P (0 : Fin 3) ^ 2 * P (2 : Fin 3) ^ 2 + 3 * W'.a₁ * W'.a₃ ^ 2 * P (0 : Fin 3) * P (2 : Fin 3) ^ 3
          + 12 * W'.a₁ * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ 3 + W'.a₁ ^ 3 * W'.a₆ * P (2 : Fin 3) ^ 4
          - W'.a₁ ^ 2 * W'.a₃ * W'.a₄ * P (2 : Fin 3) ^ 4 + W'.a₁ * W'.a₂ * W'.a₃ ^ 2 * P (2 : Fin 3) ^ 4
          + 4 * W'.a₁ * W'.a₂ * W'.a₆ * P (2 : Fin 3) ^ 4 - W'.a₁ * W'.a₄ ^ 2 * P (2 : Fin 3) ^ 4)
          + Q (2 : Fin 3) * (-W'.a₁ ^ 2 * W'.a₂ * P (0 : Fin 3) ^ 4 - W'.a₂ ^ 2 * P (0 : Fin 3) ^ 4 - 3 * W'.a₄ * P (0 : Fin 3) ^ 4
          - 3 * W'.a₁ * W'.a₂ * P (0 : Fin 3) ^ 3 * P (1 : Fin 3) - W'.a₁ ^ 2 * W'.a₄ * P (0 : Fin 3) ^ 3 * P (2 : Fin 3)
          - 3 * W'.a₁ * W'.a₂ * W'.a₃ * P (0 : Fin 3) ^ 3 * P (2 : Fin 3) - 7 * W'.a₂ * W'.a₄ * P (0 : Fin 3) ^ 3 * P (2 : Fin 3)
          - 3 * W'.a₂ * P (0 : Fin 3) ^ 2 * P (1 : Fin 3) ^ 2 - 3 * W'.a₂ * W'.a₃ * P (0 : Fin 3) ^ 2 * P (1 : Fin 3) * P (2 : Fin 3)
          - 3 * W'.a₁ * W'.a₃ * W'.a₄ * P (0 : Fin 3) ^ 2 * P (2 : Fin 3) ^ 2
          - 3 * W'.a₂ * W'.a₃ ^ 2 * P (0 : Fin 3) ^ 2 * P (2 : Fin 3) ^ 2 - 9 * W'.a₂ * W'.a₆ * P (0 : Fin 3) ^ 2 * P (2 : Fin 3) ^ 2
          - 6 * W'.a₄ ^ 2 * P (0 : Fin 3) ^ 2 * P (2 : Fin 3) ^ 2 - W'.a₁ ^ 2 * W'.a₂ * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ 3
          + W'.a₁ * W'.a₂ * W'.a₃ * W'.a₄ * P (0 : Fin 3) * P (2 : Fin 3) ^ 3 - W'.a₂ ^ 2 * W'.a₃ ^ 2 * P (0 : Fin 3) * P (2 : Fin 3) ^ 3
          - 4 * W'.a₂ ^ 2 * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ 3 + W'.a₂ * W'.a₄ ^ 2 * P (0 : Fin 3) * P (2 : Fin 3) ^ 3
          - 3 * W'.a₃ ^ 2 * W'.a₄ * P (0 : Fin 3) * P (2 : Fin 3) ^ 3 - 12 * W'.a₄ * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ 3
          - W'.a₁ ^ 2 * W'.a₄ * W'.a₆ * P (2 : Fin 3) ^ 4 + W'.a₁ * W'.a₃ * W'.a₄ ^ 2 * P (2 : Fin 3) ^ 4
          - W'.a₂ * W'.a₃ ^ 2 * W'.a₄ * P (2 : Fin 3) ^ 4 - 4 * W'.a₂ * W'.a₄ * W'.a₆ * P (2 : Fin 3) ^ 4
          + W'.a₄ ^ 3 * P (2 : Fin 3) ^ 4)) := by
  rw [dblAddXYZ, negY_eq, eval_polynomial, eval_polynomial]
  simp only [negAddY, addZ, dblAddX, dblAddY, dblAddZ]
  ring1
theorem addY_mul_dblAddZ {P Q : Fin 3 → R} (hP : W'.Equation P) (hQ : W'.Equation Q) :
    W'.addY P Q * W'.dblAddZ P Q = W'.addZ P Q * W'.dblAddY P Q := by
  have h := negAddY_mul_dblAddZ_sub_addZ_mul_negY_dblAddXYZ (W' := W') P Q
  rw [hP, hQ, zero_mul, zero_mul, add_zero, dblAddXYZ, negY_eq] at h
  rw [addY, negY_eq]
  linear_combination -h - W'.a₁ * addX_mul_dblAddZ hP hQ
open Matrix in
theorem addXYZ_cross_dblAddXYZ {P Q : Fin 3 → R} (hP : W'.Equation P) (hQ : W'.Equation Q) :
    W'.addXYZ P Q ⨯₃ W'.dblAddXYZ P Q = 0 := by
  rw [cross_apply, addXYZ, dblAddXYZ]
  simp [addY_mul_dblAddZ hP hQ, addX_mul_dblAddZ hP hQ, addX_mul_dblAddY hP hQ]
private theorem dblAddXYZ_units_smul_self {P : Fin 3 → R} (hP : W'.Equation P) (u : Rˣ) :
    W'.dblAddXYZ (u • P) P = (u : R) ^ 2 • W'.dblXYZ P := by
  simpa [Units.smul_def, dblAddXYZ_self hP] using W'.dblAddXYZ_smul P P u 1
theorem add_of_addXYZ_ne_zero {P Q : Fin 3 → R} (h : W'.addXYZ P Q ≠ 0) :
    W'.add P Q = W'.addXYZ P Q := by
  
  refine add_of_not_equiv fun ⟨u, hu⟩ ↦ h ?_
  simpa [← hu, Units.smul_def, addXYZ_self, funext_iff, Fin.forall_fin_succ] using
    W'.addXYZ_smul Q Q u 1
section Field
variable {F : Type*} [Field F] {W : Projective F}
theorem dblAddXYZ_equiv_add {P Q : Fin 3 → F} (hP : W.Nonsingular P) (hQ : W.Nonsingular Q)
    (hd : W.dblAddXYZ P Q ≠ 0) : W.dblAddXYZ P Q ≈ W.add P Q := by
  by_cases hPQ : P ≈ Q
  · 
    obtain ⟨u, rfl⟩ : ∃ u : Fˣ, u • Q = P := hPQ
    rw [dblAddXYZ_units_smul_self hQ.left, Units.smul_def, add_of_equiv (smul_equiv Q u.isUnit),
      dblXYZ_smul, smul_equiv_smul _ _ (u.isUnit.pow 2) (u.isUnit.pow 4)]
  
  
  rw [add_of_not_equiv hPQ]
  exact Setoid.symm <| (Projectivization.mk_eq_mk_iff F _ _
      (ne_zero_of_nonsingular <| add_of_not_equiv hPQ ▸ nonsingular_add hP hQ) hd).mp <|
    (Projectivization.mk_eq_mk_iff_crossProduct_eq_zero _ _).mpr <|
      addXYZ_cross_dblAddXYZ hP.left hQ.left
theorem equation_dblAddXYZ_of_nonsingular {P Q : Fin 3 → F} (hP : W.Nonsingular P)
    (hQ : W.Nonsingular Q) : W.Equation (W.dblAddXYZ P Q) := by
  by_cases hd : W.dblAddXYZ P Q = 0
  · simp [hd, equation_iff]
  exact (equation_of_equiv (dblAddXYZ_equiv_add hP hQ hd)).mpr (nonsingular_add hP hQ).left
theorem addXYZ_ne_zero_or_dblAddXYZ_ne_zero {P Q : Fin 3 → F} (hP : W.Nonsingular P)
    (hQ : W.Nonsingular Q) : W.addXYZ P Q ≠ 0 ∨ W.dblAddXYZ P Q ≠ 0 := by
  by_cases hPQ : P ≈ Q
  · 
    obtain ⟨u, rfl⟩ := hPQ
    rw [dblAddXYZ_units_smul_self hQ.left]
    exact .inr <| smul_ne_zero (pow_ne_zero 2 u.ne_zero) <|
      ne_zero_of_nonsingular <| add_self Q ▸ nonsingular_add hQ hQ
  
  exact .inl <| ne_zero_of_nonsingular <| add_of_not_equiv hPQ ▸ nonsingular_add hP hQ
end Field
section Map
variable {S : Type*} [CommRing S] (f : R →+* S) (P Q : Fin 3 → R)
@[simp]
theorem map_dblAddX : (W'.map f).dblAddX (f ∘ P) (f ∘ Q) = f (W'.dblAddX P Q) := by
  simp only [dblAddX, map_ofNat, map_neg, map_add, map_sub, map_mul, map_pow, WeierstrassCurve.map,
    Function.comp_apply]
@[simp]
theorem map_dblAddY : (W'.map f).dblAddY (f ∘ P) (f ∘ Q) = f (W'.dblAddY P Q) := by
  simp only [dblAddY, map_ofNat, map_neg, map_add, map_sub, map_mul, map_pow, WeierstrassCurve.map,
    Function.comp_apply]
@[simp]
theorem map_dblAddZ : (W'.map f).dblAddZ (f ∘ P) (f ∘ Q) = f (W'.dblAddZ P Q) := by
  simp only [dblAddZ, map_ofNat, map_add, map_mul, map_pow, WeierstrassCurve.map,
    Function.comp_apply]
@[simp]
theorem map_dblAddXYZ : (W'.map f).dblAddXYZ (f ∘ P) (f ∘ Q) = f ∘ W'.dblAddXYZ P Q := by
  simp only [dblAddXYZ, map_dblAddX, map_dblAddY, map_dblAddZ, comp_fin3]
end Map
end WeierstrassCurve.Projective
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Projective.CoordinateRing
section
namespace WeierstrassCurve.Projective
open MvPolynomial
variable {R : Type*} [CommRing R] (W' : Projective R)
abbrev CoordinateRing : Type _ :=
  MvPolynomial (Fin 3) R ⧸ Ideal.span {W'.polynomial}
noncomputable def evalZero : W'.CoordinateRing →ₐ[R] R :=
  Ideal.Quotient.liftₐ _ (aeval ![0, 1, 0]) fun p hp => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    have h : eval ![0, 1, 0] W'.polynomial = 0 := W'.equation_zero
    simp [h]
@[simp]
theorem evalZero_mk (p : MvPolynomial (Fin 3) R) :
    W'.evalZero (Ideal.Quotient.mk _ p) = eval ![0, 1, 0] p := by
  simp [evalZero]
instance : FaithfulSMul R W'.CoordinateRing :=
  
  (faithfulSMul_iff_algebraMap_injective R _).mpr <|
    Function.LeftInverse.injective W'.evalZero.commutes
noncomputable abbrev coord (i : Fin 3) : W'.CoordinateRing :=
  Ideal.Quotient.mk _ (X i)
section Eval
variable {S : Type*} [CommRing S] (g : R →+* S) {P : Fin 3 → S} (hP : (W'.map g).Equation P)
noncomputable def evalHom : W'.CoordinateRing →+* S :=
  Ideal.Quotient.lift _ (eval₂Hom g P) <| (RingHom.ker _).span_singleton_le_iff_mem.mpr <| by
    simpa [Equation] using hP
@[simp]
theorem evalHom_mk (p : MvPolynomial (Fin 3) R) :
    W'.evalHom g hP (Ideal.Quotient.mk _ p) = eval₂ g P p :=
  Ideal.Quotient.lift_mk _ _ _
@[simp]
theorem evalHom_comp_algebraMap : (W'.evalHom g hP).comp (algebraMap R W'.CoordinateRing) = g :=
  
  RingHom.ext fun r ↦ (W'.evalHom_mk g hP (C r)).trans (eval₂_C g P r)
set_option maxHeartbeats 1800000 in
theorem evalHom_comp_coord : W'.evalHom g hP ∘ W'.coord = P := by
  funext i
  rw [Function.comp_apply, coord, evalHom_mk, eval₂_X]
@[simp]
theorem map_evalHom :
    (W'.map (algebraMap R W'.CoordinateRing)).map (W'.evalHom g hP) = W'.map g :=
  (W'.map_map _ _).trans (congrArg W'.map (W'.evalHom_comp_algebraMap g hP))
end Eval
theorem equation_coord : (W'.map (algebraMap R W'.CoordinateRing)).Equation W'.coord := by
  rw [Equation, map_polynomial, eval_map, ← mk_eq_eval₂, RingHom.toFun_eq_coe,
    Ideal.Quotient.mk_singleton_self]
theorem coord_ne_zero [Nontrivial R] : W'.coord ≠ 0 :=
  fun h ↦ by simpa using congrArg W'.evalZero (congrFun h 1)
end WeierstrassCurve.Projective
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Prime
section
open MvPolynomial
open scoped Polynomial
namespace WeierstrassCurve.Projective
variable {R : Type*} [CommRing R] (W' : Projective R)
private noncomputable def cubic : (MvPolynomial (Fin 2) R)[X] :=
  Cubic.toPoly ⟨1, X 1 * C W'.a₂, X 1 * (C W'.a₄ * X 1 - C W'.a₁ * X 0),
    X 1 * (C W'.a₆ * X 1 ^ 2 - C W'.a₃ * X 0 * X 1 - X 0 ^ 2)⟩
private theorem finSuccEquiv_polynomial : finSuccEquiv R 2 W'.polynomial = -W'.cubic := by
  have hX1 : finSuccEquiv R 2 (X 1) = Polynomial.C (X 0) := finSuccEquiv_X_succ (j := 0)
  have hX2 : finSuccEquiv R 2 (X 2) = Polynomial.C (X 1) := finSuccEquiv_X_succ (j := 1)
  have hC (a : R) : finSuccEquiv R 2 (C a) = Polynomial.C (C a) := (finSuccEquiv R 2).commutes a
  simp only [polynomial, cubic, Cubic.toPoly, map_add, map_sub, map_mul, map_pow, map_one,
    one_mul, finSuccEquiv_X_zero, hX1, hX2, hC]
  ring
private theorem monic_cubic : W'.cubic.Monic := Cubic.monic_of_a_eq_one'
private theorem map_cubic {S : Type*} [CommRing S] (f : R →+* S) :
    (W'.map f).cubic = W'.cubic.map (MvPolynomial.map f) := by
  simp [cubic, ← Cubic.map_toPoly, Cubic.map]
private theorem irreducible_cubic [IsDomain R] : Irreducible W'.cubic := by
  
  have hP : (Ideal.span {(X 1 : MvPolynomial (Fin 2) R)}).IsPrime :=
    Ideal.isPrime_span_singleton_of_prime MvPolynomial.X_prime
  have hdeg : W'.cubic.natDegree = 3 := Cubic.natDegree_of_a_ne_zero' one_ne_zero
  refine (W'.monic_cubic.isEisensteinAt_of_mem_of_notMem hP.ne_top (fun {n} hn ↦ ?_) ?_).irreducible
    hP W'.monic_cubic.isPrimitive (by lia)
  · rw [hdeg] at hn
    interval_cases n <;> simp [cubic, Ideal.mem_span_singleton]
  · 
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_two, cubic, Cubic.coeff_eq_d,
      isRegular_X.left.dvd_cancel_left,
      dvd_sub_right (Dvd.intro (C W'.a₆ * X 1 - C W'.a₃ * X 0) (by ring))]
    simp [X_pow_eq_monomial]
private theorem prime_cubic [IsDomain R] : Prime W'.cubic := by
  
  
  have hK := (irreducible_cubic (W'.map (algebraMap R (FractionRing R)))).prime
  rw [map_cubic] at hK
  
  refine ⟨W'.monic_cubic.ne_zero, fun hu ↦ hK.not_isUnit (hu.map (Polynomial.mapRingHom _)),
    fun a b h ↦ ?_⟩
  simp only [← Polynomial.map_dvd_map _ (MvPolynomial.map_injective (algebraMap R (FractionRing R))
    (IsFractionRing.injective R (FractionRing R))) W'.monic_cubic, Polynomial.map_mul] at h ⊢
  exact hK.dvd_or_dvd h
theorem prime_polynomial [IsDomain R] : Prime W'.polynomial := by
  rw [← MulEquiv.prime_iff (finSuccEquiv R 2), finSuccEquiv_polynomial]
  exact W'.prime_cubic.neg
instance [IsDomain R] : IsDomain W'.CoordinateRing :=
  have := Ideal.isPrime_span_singleton_of_prime W'.prime_polynomial
  inferInstance
end WeierstrassCurve.Projective
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Projective.AdditionLaw.Equation
section
section
namespace WeierstrassCurve.Projective
open MvPolynomial
variable {R S : Type*} [CommRing R] [CommRing S]
private theorem equation_addXYZ_of_nonsingular {F : Type*} [Field F] {W : Projective F}
    {P Q : Fin 3 → F} (hP : W.Nonsingular P) (hQ : W.Nonsingular Q) :
    W.Equation (W.addXYZ P Q) := by
  by_cases h : W.addXYZ P Q = 0
  · simp [h, equation_iff]
  exact (add_of_addXYZ_ne_zero h ▸ nonsingular_add hP hQ).left
private abbrev curve₀ : Projective (MvPolynomial Coeff ℤ) := Universal.curve.toProjective
private abbrev Ring₁ : Type := curve₀.CoordinateRing
private abbrev curve₁ : Projective Ring₁ := curve₀.map (algebraMap _ Ring₁)
private abbrev Ring₂ : Type := curve₁.CoordinateRing
private abbrev curve₂ : Projective Ring₂ := curve₁.map (algebraMap _ Ring₂)
private abbrev point₁ : Fin 3 → Ring₂ := algebraMap Ring₁ Ring₂ ∘ curve₀.coord
private abbrev point₂ : Fin 3 → Ring₂ := curve₁.coord
private theorem nonsingular_fractionRing_of_ne_zero {P : Fin 3 → Ring₂} (hP : curve₂.Equation P)
    (hP₀ : P ≠ 0) : (curve₂.map (algebraMap Ring₂ (FractionRing Ring₂))).Nonsingular
      (algebraMap Ring₂ (FractionRing Ring₂) ∘ P) := by
  refine (equation_iff_nonsingular_of_Δ_ne_zero_of_ne_zero ?_
    ((Function.comp_ne_zero_iff _ (IsFractionRing.injective _ _) (map_zero _)).mpr hP₀)).mp
    (hP.map _)
  simpa [map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)] using Universal.curve_Δ_ne_zero
private theorem nonsingular_point₁_point₂ :
    (curve₂.map (algebraMap Ring₂ (FractionRing Ring₂))).Nonsingular
        (algebraMap Ring₂ (FractionRing Ring₂) ∘ point₁) ∧
      (curve₂.map (algebraMap Ring₂ (FractionRing Ring₂))).Nonsingular
        (algebraMap Ring₂ (FractionRing Ring₂) ∘ point₂) :=
  ⟨nonsingular_fractionRing_of_ne_zero ((equation_coord curve₀).map _)
      ((Function.comp_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _) (map_zero _)).mpr
        (coord_ne_zero _)),
    nonsingular_fractionRing_of_ne_zero (equation_coord curve₁) (coord_ne_zero _)⟩
private theorem exists_specialization {W' : Projective R} {P Q : Fin 3 → R} (hP : W'.Equation P)
    (hQ : W'.Equation Q) :
    ∃ f : Ring₂ →+* R, curve₂.map f = W' ∧ f ∘ point₁ = P ∧ f ∘ point₂ = Q := by
  
  obtain ⟨g, rfl⟩ : ∃ g, curve₀.map g = W' := ⟨_, map_specialize W'⟩
  refine ⟨curve₁.evalHom (curve₀.evalHom g hP) (by rwa [map_evalHom]),
    by rw [map_evalHom, map_evalHom], ?_, evalHom_comp_coord ..⟩
  rw [← Function.comp_assoc, ← RingHom.coe_comp, evalHom_comp_algebraMap, evalHom_comp_coord]
variable {W' : Projective R} {P Q : Fin 3 → R}
theorem Equation.addXYZ (hP : W'.Equation P) (hQ : W'.Equation Q) :
    W'.Equation (W'.addXYZ P Q) := by
  obtain ⟨f, rfl, rfl, rfl⟩ := exists_specialization hP hQ
  have h := equation_addXYZ_of_nonsingular nonsingular_point₁_point₂.1 nonsingular_point₁_point₂.2
  rw [map_addXYZ, map_equation _ (IsFractionRing.injective _ _)] at h
  simpa using h.map f
theorem Equation.dblAddXYZ (hP : W'.Equation P) (hQ : W'.Equation Q) :
    W'.Equation (W'.dblAddXYZ P Q) := by
  obtain ⟨f, rfl, rfl, rfl⟩ := exists_specialization hP hQ
  have h :=
    equation_dblAddXYZ_of_nonsingular nonsingular_point₁_point₂.1 nonsingular_point₁_point₂.2
  rw [map_dblAddXYZ, map_equation _ (IsFractionRing.injective _ _)] at h
  simpa using h.map f
end WeierstrassCurve.Projective
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Projective.AdditionLaw.LocalRing
section
universe u v
open _root_.IsLocalRing
namespace WeierstrassCurve.Projective
variable {R : Type u} [CommRing R] [IsLocalRing R] {W' : Projective R}
theorem exists_isUnimodular_map_equiv_add {P Q : Fin 3 → R} (hP : W'.Equation P)
    (hQ : W'.Equation Q) (hP₀ : (W'.map (residue R)).Nonsingular (residue R ∘ P))
    (hQ₀ : (W'.map (residue R)).Nonsingular (residue R ∘ Q)) :
    ∃ S : Fin 3 → R, W'.Equation S ∧ Module.IsUnimodular R S ∧
      ∀ {K : Type v} [Field K] (f : R →+* K), f ∘ S ≈ (W'.map f).add (f ∘ P) (f ∘ Q) := by
  
  obtain ⟨a, ha, hu⟩ : ∃ a ∈ Set.range (W'.addXYZ P Q) ∪ Set.range (W'.dblAddXYZ P Q),
      IsUnit a := by
    by_contra! h
    have h₀ {T : Fin 3 → R} (hT : ∀ i, ¬IsUnit (T i)) : residue R ∘ T = 0 :=
      funext fun i ↦ not_not.mp (mt (residue_ne_zero_iff_isUnit _).mp (hT i))
    rcases addXYZ_ne_zero_or_dblAddXYZ_ne_zero hP₀ hQ₀ with h' | h'
    · exact h' (by rw [map_addXYZ]; exact h₀ fun i ↦ h _ (.inl ⟨i, rfl⟩))
    · exact h' (by rw [map_dblAddXYZ]; exact h₀ fun i ↦ h _ (.inr ⟨i, rfl⟩))
  rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · refine ⟨_, Equation.addXYZ hP hQ, hu.isUnimodular_pi, fun f ↦ ?_⟩
    
    have hne : (W'.map f).addXYZ (f ∘ P) (f ∘ Q) ≠ 0 :=
      Function.ne_iff.mpr ⟨i, by rw [map_addXYZ]; exact (hu.map f).ne_zero⟩
    rw [add_of_addXYZ_ne_zero hne, map_addXYZ]
  · refine ⟨_, Equation.dblAddXYZ hP hQ, hu.isUnimodular_pi, fun f ↦ ?_⟩
    
    rw [← map_dblAddXYZ]
    refine dblAddXYZ_equiv_add (nonsingular_map_of_nonsingular_map_residue hP hP₀ f)
      (nonsingular_map_of_nonsingular_map_residue hQ hQ₀ f) (Function.ne_iff.mpr ⟨i, ?_⟩)
    rw [map_dblAddXYZ]
    exact (hu.map f).ne_zero
end WeierstrassCurve.Projective
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.NonsingularReduction
section
section
open _root_.IsLocalRing Polynomial
namespace WeierstrassCurve.Affine
variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
  {W : Affine F} [IsIntegral v.valuationSubring W] [DecidableEq F]
namespace Point
theorem reduction_add_of_nonsingularLift {P Q : W.Point}
    (hP : ((integralModel v.valuationSubring W).map
      (residue v.valuationSubring)).toProjective.NonsingularLift (reduction v P))
    (hQ : ((integralModel v.valuationSubring W).map
      (residue v.valuationSubring)).toProjective.NonsingularLift (reduction v Q)) :
    reduction v (P + Q) =
      ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toProjective.addMap
        (reduction v P) (reduction v Q) := by
  
  
  
  
  
  obtain ⟨X, hX, hX₁, hPX⟩ := exists_isUnimodular_toProjective_point_eq v P
  obtain ⟨Y, hY, hY₁, hQY⟩ := exists_isUnimodular_toProjective_point_eq v Q
  rw [reduction_eq_mk v hX₁ hPX, Projective.nonsingularLift_iff] at hP
  rw [reduction_eq_mk v hY₁ hQY, Projective.nonsingularLift_iff] at hQ
  obtain ⟨S, -, hS₁, hS⟩ := Projective.exists_isUnimodular_map_equiv_add hX hY hP hQ
  
  have hW : (integralModel v.valuationSubring W).toProjective.map
      (algebraMap v.valuationSubring F) = W.toProjective :=
    baseChange_integralModel_eq v.valuationSubring W
  have hPQ : (P + Q).toProjective.point = ⟦algebraMap v.valuationSubring F ∘ S⟧ := by
    have hadd : (P + Q).toProjective = P.toProjective + Q.toProjective := by
      simpa only [Projective.Point.toAffineAddEquiv_symm_apply] using
        _root_.map_add (Projective.Point.toAffineAddEquiv W.toProjective).symm P Q
    have hSF := hS (algebraMap v.valuationSubring F)
    rw [hW] at hSF
    rw [hadd, Projective.Point.add_point, hPX, hQY, Projective.addMap_eq]
    exact (Quotient.sound hSF).symm
  rw [reduction_eq_mk v hS₁ hPQ, reduction_eq_mk v hX₁ hPX, reduction_eq_mk v hY₁ hQY,
    Projective.addMap_eq]
  exact Quotient.sound (hS (residue v.valuationSubring))
end Point
variable (W) in
noncomputable def nonsingularReduction : AddSubgroup W.Point where
  carrier := {P | ((integralModel v.valuationSubring W).map
    (residue v.valuationSubring)).toProjective.NonsingularLift (Point.reduction v P)}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, Point.reduction_zero, Projective.nonsingularLift_iff]
    exact Projective.nonsingular_zero
  add_mem' {P Q} hP hQ := by
    rw [Set.mem_ofPred_eq, Point.reduction_add_of_nonsingularLift v hP hQ]
    exact Projective.nonsingularLift_addMap hP hQ
  neg_mem' {P} hP := by
    rw [Set.mem_ofPred_eq, Point.reduction_neg]
    exact Projective.nonsingularLift_negMap hP
@[simp]
theorem mem_nonsingularReduction_iff {P : W.Point} :
    P ∈ W.nonsingularReduction v ↔ ((integralModel v.valuationSubring W).map
      (residue v.valuationSubring)).toProjective.NonsingularLift (Point.reduction v P) :=
  Iff.rfl
theorem some_mem_nonsingularReduction_iff {x y : F} (h : W.Nonsingular x y) (hx : v x ≤ 1) :
    Point.some x y h ∈ W.nonsingularReduction v ↔
      ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine.Nonsingular
        (residue _ ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩)
        (residue _ ⟨y, (v.mem_valuationSubring_iff y).mpr
          (valuation_y_le_one_of_valuation_x_le_one v h.left hx)⟩) := by
  rw [mem_nonsingularReduction_iff, Point.reduction_some_of_valuation_le_one v h hx,
    Projective.nonsingularLift_some]
theorem mem_nonsingularReduction_of_one_lt {P : W.Point} (hP : 1 < v P.xCoord) :
    P ∈ W.nonsingularReduction v := by
  rw [mem_nonsingularReduction_iff, (Point.reduction_eq_zero_iff v P).mpr (.inr hP),
    Projective.nonsingularLift_iff]
  exact Projective.nonsingular_zero
section VariableChange
variable (C : VariableChange v.valuationSubring)
theorem equivVariableChange_mem_nonsingularReduction_iff {P : (C.baseChange F • W).toAffine.Point} :
    Point.equivVariableChange W (C.baseChange F) P ∈ W.nonsingularReduction v ↔
      P ∈ (C.baseChange F • W).toAffine.nonsingularReduction v := by
  rcases P with _ | ⟨x, y, h⟩
  · simp only [← Point.zero_def, Point.equivVariableChange_zero, zero_mem]
  rw [Point.equivVariableChange_some]
  
  have hu : ((C.baseChange F).u : F) = (C.u : v.valuationSubring) := by
    simp [VariableChange.baseChange]
  have hr : (C.baseChange F).r = C.r := by simp [VariableChange.baseChange]
  have hs : (C.baseChange F).s = C.s := by simp [VariableChange.baseChange]
  have ht : (C.baseChange F).t = C.t := by simp [VariableChange.baseChange]
  have hv : v ((C.u : v.valuationSubring) : F) = 1 :=
    (Valuation.valuationSubring.integers v).one_of_isUnit C.u.isUnit
  by_cases hx : v x ≤ 1
  · 
    
    have hx' : v (((C.baseChange F).u : F) ^ 2 * x + (C.baseChange F).r) ≤ 1 := by
      rw [hu, hr]
      exact v.map_add_le (by rw [map_mul, map_pow, hv, one_pow, one_mul]; exact hx) C.r.2
    rw [some_mem_nonsingularReduction_iff v _ hx', some_mem_nonsingularReduction_iff v _ hx,
      integralModel_baseChange_smul, ← map_variableChange]
    convert variableChange_nonsingular ((integralModel v.valuationSubring W).map
      (residue v.valuationSubring)) (C.map (residue v.valuationSubring))
      (residue _ ⟨x, (v.mem_valuationSubring_iff x).2 hx⟩) (residue _ ⟨y,
        (v.mem_valuationSubring_iff y).2 (valuation_y_le_one_of_valuation_x_le_one v h.left hx)⟩)
      using 2
    · simp only [VariableChange.map_u, Units.coe_map, VariableChange.map_r,
        ← map_pow, ← map_mul, ← map_add]
      exact congrArg _ (Subtype.ext (by simp [hu, hr]))
    · simp only [VariableChange.map_u, Units.coe_map, VariableChange.map_s,
        VariableChange.map_t, ← map_pow, ← map_mul, ← map_add]
      exact congrArg _ (Subtype.ext (by simp [hu, hs, ht]))
  · 
    rw [not_le] at hx
    have hx' : 1 < v (((C.baseChange F).u : F) ^ 2 * x + (C.baseChange F).r) := by
      have hux : v (((C.baseChange F).u : F) ^ 2 * x) = v x := by
        rw [map_mul, map_pow, hu, hv, one_pow, one_mul]
      rwa [Valuation.map_add_eq_of_lt_left _ (by rw [hux, hr]; exact C.r.2.trans_lt hx), hux]
    exact iff_of_true (mem_nonsingularReduction_of_one_lt v (by rwa [Point.xCoord_some]))
      (mem_nonsingularReduction_of_one_lt v (by rwa [Point.xCoord_some]))
theorem nonsingularReduction_baseChange_smul :
    (C.baseChange F • W).toAffine.nonsingularReduction v = (W.nonsingularReduction v).comap
      (Point.addEquivVariableChange W (C.baseChange F)).toAddMonoidHom :=
  AddSubgroup.ext fun _ ↦ by
    simp only [AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom,
      Point.coe_addEquivVariableChange, equivVariableChange_mem_nonsingularReduction_iff]
theorem index_nonsingularReduction_baseChange_smul :
    ((C.baseChange F • W).toAffine.nonsingularReduction v).index =
      (W.nonsingularReduction v).index := by
  rw [nonsingularReduction_baseChange_smul,
    AddSubgroup.index_comap_of_surjective _ (AddEquiv.surjective _)]
end VariableChange
variable [DecidableEq (ResidueField v.valuationSubring)]
variable (W) in
noncomputable def nonsingularReductionHom :
    W.nonsingularReduction v →+
      ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine.Point where
  toFun P := (⟨P.2⟩ : Projective.Point _).toAffineLift
  map_zero' := by
    have h0 : ({point := Point.reduction v (0 : W.Point), nonsingular := (0 : W.nonsingularReduction v).2} :
        Projective.Point ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toProjective) = 0 :=
      Projective.Point.ext ((Point.reduction_zero (W := W) v).trans Projective.Point.zero_point.symm)
    exact (congrArg Projective.Point.toAffineLift h0).trans Projective.Point.toAffineLift_zero
  map_add' P Q := by
    have hadd : (⟨(P + Q).2⟩ : Projective.Point _) = ⟨P.2⟩ + ⟨Q.2⟩ :=
      Projective.Point.ext ((Point.reduction_add_of_nonsingularLift v P.2 Q.2).trans
        (Projective.Point.add_point ⟨P.2⟩ ⟨Q.2⟩).symm)
    exact hadd ▸ Projective.Point.toAffineLift_add _ _
@[simp]
theorem nonsingularReductionHom_toProjective_point (P : W.nonsingularReduction v) :
    (W.nonsingularReductionHom v P).toProjective.point = Point.reduction v (P : W.Point) :=
  
  congrArg Projective.Point.point ((Projective.Point.toAffineAddEquiv _).symm_apply_apply ⟨P.2⟩)
theorem nonsingularReductionHom_some_of_valuation_le_one {x y : F} (h : W.Nonsingular x y)
    (hx : v x ≤ 1)
    (h' : ((integralModel v.valuationSubring W).map
      (residue v.valuationSubring)).toAffine.Nonsingular
        (residue _ ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩)
        (residue _ ⟨y, (v.mem_valuationSubring_iff y).mpr
          (valuation_y_le_one_of_valuation_x_le_one v h.left hx)⟩)) :
    W.nonsingularReductionHom v
        ⟨Point.some x y h, (some_mem_nonsingularReduction_iff v h hx).mpr h'⟩ =
      Point.some _ _ h' := by
  apply (Projective.Point.toAffineAddEquiv _).symm.injective
  rw [Projective.Point.toAffineAddEquiv_symm_apply, Projective.Point.toAffineAddEquiv_symm_apply,
    Projective.Point.fromAffine_some]
  exact Projective.Point.ext ((nonsingularReductionHom_toProjective_point v _).trans
    (Point.reduction_some_of_valuation_le_one v h hx))
@[simp]
theorem nonsingularReductionHom_eq_zero_iff (P : W.nonsingularReduction v) :
    W.nonsingularReductionHom v P = 0 ↔ (P : W.Point) = 0 ∨ 1 < v (P : W.Point).xCoord := by
  rw [← Point.reduction_eq_zero_iff, ← nonsingularReductionHom_toProjective_point,
    ← (Projective.Point.toAffineAddEquiv _).symm.injective.eq_iff, _root_.map_zero,
    Projective.Point.toAffineAddEquiv_symm_apply, Projective.Point.ext_iff,
    Projective.Point.zero_point]
theorem mem_ker_nonsingularReductionHom_iff (P : W.nonsingularReduction v) :
    P ∈ (W.nonsingularReductionHom v).ker ↔ (P : W.Point) = 0 ∨ 1 < v (P : W.Point).xCoord := by
  rw [AddMonoidHom.mem_ker, nonsingularReductionHom_eq_zero_iff]
theorem nonsingularReductionHom_surjective [HenselianLocalRing v.valuationSubring] :
    Function.Surjective (W.nonsingularReductionHom v) := by
  rintro (_ | ⟨a, b, hab⟩)
  · exact ⟨0, _root_.map_zero _⟩
  obtain ⟨x₀, rfl⟩ := residue_surjective a
  obtain ⟨y₀, rfl⟩ := residue_surjective b
  obtain ⟨x, y, hxy, hx, hy⟩ := exists_nonsingular_residue_eq hab
  
  have hF : W.Nonsingular (x : F) (y : F) := by
    have := ((integralModel v.valuationSubring W).toAffine.map_nonsingular
      (IsFractionRing.injective v.valuationSubring F) x y).mpr hxy
    rwa [← baseChange_integralModel_eq v.valuationSubring W]
  have hxv : v (x : F) ≤ 1 := (v.mem_valuationSubring_iff _).mp x.2
  refine ⟨⟨Point.some _ _ hF, (some_mem_nonsingularReduction_iff v hF hxv).mpr
    (hx ▸ hy ▸ hab)⟩, ?_⟩
  rw [nonsingularReductionHom_some_of_valuation_le_one v hF hxv (hx ▸ hy ▸ hab)]
  simp only [hx, hy]
end WeierstrassCurve.Affine
end
end

-- TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology
section
open Topology
namespace IsLinearTopology
theorem nonarchimedeanAddGroup (R : Type*) {M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [IsLinearTopology R M] :
    NonarchimedeanAddGroup M where
  is_nonarchimedean U hU := by
    obtain ⟨N, hN, hNU⟩ := (hasBasis_open_submodule R).mem_iff.1 hU
    exact ⟨⟨N.toAddSubgroup, hN⟩, hNU⟩
end IsLinearTopology
end

-- TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic
section
section
open Filter Topology
variable {R : Type*} [MonoidWithZero R] [HasDistribNeg R] [TopologicalSpace R] [ContinuousNeg R]
theorem IsTopologicallyNilpotent.neg {a : R} (ha : IsTopologicallyNilpotent a) :
    IsTopologicallyNilpotent (-a) := by
  
  
  have ht : Tendsto (fun n : ℕ ↦ a ^ n) atTop (𝓝 0) := ha
  have hneg : Tendsto (fun n : ℕ ↦ -(a ^ n)) atTop (𝓝 0) := by simpa using ht.neg
  unfold IsTopologicallyNilpotent
  rw [tendsto_def] at ht hneg ⊢
  intro U hU
  filter_upwards [ht U hU, hneg U hU] with n h1 h2
  rcases Nat.even_or_odd n with he | ho
  · simpa [he.neg_pow] using h1
  · simpa [ho.neg_pow] using h2
section Pow
variable {M : Type*} [MonoidWithZero M] [TopologicalSpace M]
end Pow
section Absorb
variable {A : Type*} [Ring A] [TopologicalSpace A] [SeparatelyContinuousMul A]
end Absorb
section Pow
variable {M : Type*} [MonoidWithZero M] [TopologicalSpace M] [SeparatelyContinuousMul M]
end Pow
section Prod
variable {M N : Type*} [MonoidWithZero M] [MonoidWithZero N] [TopologicalSpace M]
  [TopologicalSpace N]
end Prod
section Jacobson
variable {R : Type*} [CommRing R] [TopologicalSpace R]
end Jacobson
section MultisetProd
variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsLinearTopology S S]
end MultisetProd
end
end

-- TauCeti.Topology.Algebra.Nonarchimedean.GeometricSeries
section
section
open Filter Topology
variable {A : Type*} [Ring A] [UniformSpace A] [T2Space A] [CompleteSpace A]
  [IsTopologicalRing A] [IsUniformAddGroup A] [NonarchimedeanAddGroup A]
omit [T2Space A] [IsTopologicalRing A] in
theorem IsTopologicallyNilpotent.summable_pow {a : A} (ha : IsTopologicallyNilpotent a) :
    Summable (a ^ · : ℕ → A) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  exact ha
theorem IsTopologicallyNilpotent.isUnit_one_sub {a : A} (ha : IsTopologicallyNilpotent a) :
    IsUnit (1 - a) :=
  ⟨⟨1 - a, ∑' i : ℕ, a ^ i, ha.summable_pow.one_sub_mul_tsum_pow,
    ha.summable_pow.tsum_pow_mul_one_sub⟩, rfl⟩
theorem IsTopologicallyNilpotent.isUnit_one_add {a : A} (ha : IsTopologicallyNilpotent a) :
    IsUnit (1 + a) := by
  rw [← sub_neg_eq_add]
  exact ha.neg.isUnit_one_sub
section NeumannSeries
variable {G F : Type*} [AddCommGroup G] [FunLike F G G] [AddMonoidHomClass F G G]
end NeumannSeries
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Eval
section
open PowerSeries
variable {O : Type*} [CommRing O] [UniformSpace O] [IsUniformAddGroup O] [CompleteSpace O]
  [T2Space O] [IsTopologicalRing O] [IsLinearTopology O O]
private noncomputable def evalAt {t : O} (ht : PowerSeries.HasEval t) : PowerSeries O →+* O :=
  PowerSeries.eval₂Hom (φ := RingHom.id O) (by simpa using continuous_id) ht
private theorem coe_evalAt {t : O} (ht : PowerSeries.HasEval t) :
    ⇑(evalAt ht) = eval₂ (RingHom.id O) t :=
  PowerSeries.coe_eval₂Hom (φ := RingHom.id O) _ ht
namespace WeierstrassCurve
variable (W : WeierstrassCurve O)
noncomputable def formalWEval (t : O) : O := eval₂ (RingHom.id O) t W.formalW
omit [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
  [IsLinearTopology O O] in
theorem formalWEval_def (t : O) : W.formalWEval t = eval₂ (RingHom.id O) t W.formalW := (rfl)
noncomputable def formalUEval (t : O) : O := eval₂ (RingHom.id O) t W.formalU
omit [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
  [IsLinearTopology O O] in
theorem formalUEval_def (t : O) : W.formalUEval t = eval₂ (RingHom.id O) t W.formalU := (rfl)
theorem formalWEval_eq_pow_mul_formalUEval {t : O} (ht : PowerSeries.HasEval t) :
    W.formalWEval t = t ^ 3 * W.formalUEval t := by
  have h := congrArg (evalAt ht) W.formalW_eq_X_pow_mul_formalU
  rw [map_mul, map_pow] at h
  simpa [formalWEval, formalUEval, coe_evalAt, PowerSeries.eval₂_X] using h
@[simp]
theorem formalWEval_zero : W.formalWEval 0 = 0 := by
  simp [W.formalWEval_eq_pow_mul_formalUEval PowerSeries.HasEval.zero]
theorem formalWEval_mem {I : Ideal O} {k : ℕ} {t : O} (ht : PowerSeries.HasEval t)
    (htk : t ∈ I ^ k) : W.formalWEval t ∈ I ^ k := by
  rw [W.formalWEval_eq_pow_mul_formalUEval ht]
  exact Ideal.mul_mem_right _ _ (by rw [pow_succ]; exact Ideal.mul_mem_left _ _ htk)
theorem isUnit_formalUEval {t : O} (ht : PowerSeries.HasEval t) :
    IsUnit (W.formalUEval t) := by
  have hU : IsUnit W.formalU := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    simp [W.constantCoeff_formalU])
  simpa only [coe_evalAt, ← W.formalUEval_def] using hU.map (evalAt ht)
theorem isUnit_thirdRootDenom {l : O}
    (hl : IsTopologicallyNilpotent l) :
    IsUnit (1 + W.a₂ * l + W.a₄ * l ^ 2 + W.a₆ * l ^ 3) := by
  
  
  have := IsLinearTopology.nonarchimedeanAddGroup O (M := O)
  have hfac : W.a₂ * l + W.a₄ * l ^ 2 + W.a₆ * l ^ 3 =
      l * (W.a₂ + W.a₄ * l + W.a₆ * l ^ 2) := by ring
  have h := (hl.mul_right (W.a₂ + W.a₄ * l + W.a₆ * l ^ 2)).isUnit_one_add
  rw [← hfac] at h
  simpa [add_assoc] using h
noncomputable def formalInverseDenomEval (t : O) : O :=
  eval₂ (RingHom.id O) t W.formalInverseDenom
noncomputable def formalInverseDenomInvEval (t : O) : O :=
  eval₂ (RingHom.id O) t (PowerSeries.invOfUnit W.formalInverseDenom 1)
noncomputable def formalInverseEval (t : O) : O := eval₂ (RingHom.id O) t W.formalInverse
omit [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
  [IsLinearTopology O O] in
theorem formalInverseEval_def (t : O) :
    W.formalInverseEval t = eval₂ (RingHom.id O) t W.formalInverse := (rfl)
theorem formalInverseDenomEval_mul_inv {t : O} (ht : PowerSeries.HasEval t) :
    W.formalInverseDenomEval t * W.formalInverseDenomInvEval t = 1 := by
  have h := congrArg (evalAt ht) W.mul_invOfUnit_formalInverseDenom
  rw [map_mul, map_one] at h
  simpa [formalInverseDenomEval, formalInverseDenomInvEval, coe_evalAt] using h
theorem isUnit_formalInverseDenomInvEval {t : O} (ht : PowerSeries.HasEval t) :
    IsUnit (W.formalInverseDenomInvEval t) :=
  IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact W.formalInverseDenomEval_mul_inv ht)
theorem formalInverseDenomEval_eq {t : O} (ht : PowerSeries.HasEval t) :
    W.formalInverseDenomEval t = 1 - W.a₁ * t - W.a₃ * W.formalWEval t := by
  have h := congrArg (evalAt ht) W.formalInverseDenom_def
  rw [map_sub, map_sub, map_one, map_mul, map_mul] at h
  simpa [formalInverseDenomEval, formalWEval, coe_evalAt, PowerSeries.eval₂_C,
    PowerSeries.eval₂_X] using h
theorem formalInverseEval_eq {t : O} (ht : PowerSeries.HasEval t) :
    W.formalInverseEval t = -(t * W.formalInverseDenomInvEval t) := by
  have h := congrArg (evalAt ht) W.formalInverse_def
  rw [map_neg, map_mul] at h
  simpa [formalInverseEval, formalInverseDenomInvEval, coe_evalAt, PowerSeries.eval₂_X] using h
theorem formalInverseEval_mul_formalInverseDenomEval {t : O} (ht : PowerSeries.HasEval t) :
    W.formalInverseEval t * W.formalInverseDenomEval t = -t := by
  rw [W.formalInverseEval_eq ht, neg_mul, mul_assoc, mul_comm (W.formalInverseDenomInvEval t),
    W.formalInverseDenomEval_mul_inv ht, mul_one]
theorem formalInverseEval_mem {I : Ideal O} {k : ℕ} {t : O} (ht : PowerSeries.HasEval t)
    (htk : t ∈ I ^ k) : W.formalInverseEval t ∈ I ^ k := by
  rw [W.formalInverseEval_eq ht]
  exact neg_mem (Ideal.mul_mem_right _ _ htk)
theorem formalWEval_wEquation {t : O} (ht : PowerSeries.HasEval t) :
    W.formalWEval t = wEquationRHS W t (W.formalWEval t) := by
  have h := congrArg (evalAt ht) W.formalW_wEquation
  rw [wEquationRHS_powerSeries] at h
  simp only [map_add, map_mul, map_pow] at h
  simpa [formalWEval, wEquationRHS_def, coe_evalAt, PowerSeries.eval₂_C,
    PowerSeries.eval₂_X] using h
theorem eq_formalWEval_of_wEquation {I : Ideal O} (hI : IsAdic I) {t s : O} (ht : t ∈ I)
    (hs : s ∈ I) (h : s = wEquationRHS W t s) : s = W.formalWEval t := by
  
  
  
  
  have : NonarchimedeanRing O := hI ▸ I.nonarchimedean
  have hE : PowerSeries.HasEval t := hI.isTopologicallyNilpotent_of_mem ht
  set w := W.formalWEval t with hw_def
  have hw : w = wEquationRHS W t w := W.formalWEval_wEquation hE
  have hwI : w ∈ I := by simpa using W.formalWEval_mem (k := 1) hE (by simpa using ht)
  
  set c := W.a₁ * t + W.a₂ * t ^ 2 + W.a₃ * (s + w) + W.a₄ * (t * (s + w)) +
    W.a₆ * (s ^ 2 + s * w + w ^ 2) with hc_def
  have hsw : s + w ∈ I := add_mem hs hwI
  have hcI : c ∈ I := by
    refine add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_left _ _ ht)
      (Ideal.mul_mem_left _ _ ?_)) (Ideal.mul_mem_left _ _ hsw))
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hsw))) (Ideal.mul_mem_left _ _ ?_)
    · rw [sq]; exact Ideal.mul_mem_left _ _ ht
    · exact add_mem (add_mem (by rw [sq]; exact Ideal.mul_mem_left _ _ hs)
        (Ideal.mul_mem_left _ _ hwI)) (by rw [sq]; exact Ideal.mul_mem_left _ _ hwI)
  have hzero : (1 - c) * (s - w) = 0 := by
    rw [wEquationRHS_def] at h hw
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h hw
    rw [hc_def]
    linear_combination h - hw
  exact sub_eq_zero.mp
    (((hI.isTopologicallyNilpotent_of_mem hcI).isUnit_one_sub.mul_right_eq_zero).mp hzero)
theorem algebraMap_formalWEval_ne_zero {S : Type*} [Semiring S] [NoZeroDivisors S]
    [Algebra O S] {t : O} (ht : PowerSeries.HasEval t)
    (ht0 : algebraMap O S t ≠ 0) : algebraMap O S (W.formalWEval t) ≠ 0 := by
  rw [W.formalWEval_eq_pow_mul_formalUEval ht, map_mul, map_pow]
  exact fun h ↦ pow_ne_zero 3 ht0
    (((W.isUnit_formalUEval ht).map (algebraMap O S)).mul_left_eq_zero.mp h)
theorem formalInverseEval_ne_zero {t : O} (ht : PowerSeries.HasEval t) (ht0 : t ≠ 0) :
    W.formalInverseEval t ≠ 0 := by
  rw [W.formalInverseEval_eq ht, neg_ne_zero]
  exact fun h ↦ ht0 ((W.isUnit_formalInverseDenomInvEval ht).mul_left_eq_zero.mp h)
theorem hasEval_formalInverseEval {t : O} (ht : PowerSeries.HasEval t) :
    PowerSeries.HasEval (W.formalInverseEval t) := by
  rw [W.formalInverseEval_eq ht, ← mul_neg]
  exact ht.mul_right _
private theorem aeval_formalInverse {t : O} (hE : PowerSeries.HasEval t) :
    PowerSeries.aeval hE W.formalInverse = W.formalInverseEval t := by
  
  
  have hcoe : ∀ f : PowerSeries O, PowerSeries.aeval hE f = eval₂ (RingHom.id O) t f :=
    congrFun (PowerSeries.coe_aeval hE)
  rw [hcoe, ← W.formalInverseEval_def]
theorem formalWEval_formalInverseEval {t : O} (hE : PowerSeries.HasEval t) :
    W.formalWEval (W.formalInverseEval t) =
      -(W.formalWEval t * W.formalInverseDenomInvEval t) := by
  have hcoe : ∀ f : PowerSeries O, PowerSeries.aeval hE f = eval₂ (RingHom.id O) t f :=
    congrFun (PowerSeries.coe_aeval hE)
  have hV' : PowerSeries.HasEval (PowerSeries.aeval hE W.formalInverse) :=
    W.aeval_formalInverse hE ▸ W.hasEval_formalInverseEval hE
  have h := PowerSeries.aeval_subst W.hasSubst_formalInverse
    (PowerSeries.continuous_aeval hE) hV' W.formalW
  rw [W.subst_formalInverse_formalW, map_neg, map_mul,
    congrFun (PowerSeries.coe_aeval hV') W.formalW, W.aeval_formalInverse hE] at h
  simpa [hcoe, formalWEval, formalInverseEval, formalInverseDenomInvEval] using h.symm
theorem algebraMap_formalInverseEval_div_algebraMap_formalWEval_formalInverseEval
    {K : Type*} [Field K] [Algebra O K] {t : O} (hE : PowerSeries.HasEval t) :
    algebraMap O K (W.formalInverseEval t) /
        algebraMap O K (W.formalWEval (W.formalInverseEval t)) =
      algebraMap O K t / algebraMap O K (W.formalWEval t) := by
  have hiota := congrArg (algebraMap O K) (W.formalInverseEval_eq hE)
  have hwiota := congrArg (algebraMap O K) (W.formalWEval_formalInverseEval hE)
  simp only [map_neg, map_mul] at hiota hwiota
  by_cases hWt : algebraMap O K (W.formalWEval t) = 0
  · simp [hwiota, hWt]
  have hU0 : algebraMap O K (W.formalInverseDenomInvEval t) ≠ 0 :=
    ((W.isUnit_formalInverseDenomInvEval hE).map (algebraMap O K)).ne_zero
  rw [hiota, hwiota]
  field_simp
theorem neg_one_div_algebraMap_formalWEval_formalInverseEval {K : Type*} [Field K] [Algebra O K]
    {t : O} (hE : PowerSeries.HasEval t) :
    -1 / algebraMap O K (W.formalWEval (W.formalInverseEval t)) =
      (1 - (W.baseChange K).a₁ * algebraMap O K t -
          (W.baseChange K).a₃ * algebraMap O K (W.formalWEval t)) /
        algebraMap O K (W.formalWEval t) := by
  have hwiota := congrArg (algebraMap O K) (W.formalWEval_formalInverseEval hE)
  simp only [map_neg, map_mul] at hwiota
  by_cases hWt : algebraMap O K (W.formalWEval t) = 0
  · simp [hwiota, hWt]
  have hU0 : algebraMap O K (W.formalInverseDenomInvEval t) ≠ 0 :=
    ((W.isUnit_formalInverseDenomInvEval hE).map (algebraMap O K)).ne_zero
  have hDU := congrArg (algebraMap O K) (W.formalInverseDenomEval_mul_inv hE)
  have hD := congrArg (algebraMap O K) (W.formalInverseDenomEval_eq hE)
  simp only [map_mul, map_sub, map_one] at hDU hD
  
  have hUD : algebraMap O K (W.formalInverseDenomInvEval t) *
      (1 - algebraMap O K W.a₁ * algebraMap O K t -
        algebraMap O K W.a₃ * algebraMap O K (W.formalWEval t)) = 1 := by
    rw [← hD, mul_comm]; exact hDU
  simp only [baseChange, map_a₁, map_a₃]
  rw [hwiota, div_neg, neg_div, neg_neg, div_eq_div_iff (mul_ne_zero hWt hU0) hWt]
  linear_combination -algebraMap O K (W.formalWEval t) * hUD
end WeierstrassCurve
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.PairEval
section
open PowerSeries MvPowerSeries
namespace WeierstrassCurve
variable {O : Type*} [CommRing O] [UniformSpace O] [IsUniformAddGroup O] [CompleteSpace O]
  [T2Space O] [IsTopologicalRing O] [IsLinearTopology O O] (W : WeierstrassCurve O)
omit [UniformSpace O] [IsUniformAddGroup O] [CompleteSpace O] [T2Space O]
  [IsTopologicalRing O] [IsLinearTopology O O] in
private theorem pair_mem {I : Ideal O} {k : ℕ} {t₁ t₂ : O} (hk₁ : t₁ ∈ I ^ k) (hk₂ : t₂ ∈ I ^ k) :
    ∀ i, (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂ : Unit ⊕ Unit → O) i ∈ I ^ k := by
  rintro (_ | _) <;> [exact hk₁; exact hk₂]
omit [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
  [IsLinearTopology O O] in
private theorem continuous_ringHomId : Continuous (RingHom.id O) := by simpa using continuous_id
omit [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
  [IsLinearTopology O O] in
private theorem hasEval_pair {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    MvPowerSeries.HasEval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂ : Unit ⊕ Unit → O) :=
  MvPowerSeries.hasEval_of_finite_of_isTopologicallyNilpotent <| by rintro (_ | _) <;> assumption
omit [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
  [IsLinearTopology O O] in
private theorem hasEval_of_mem_pow {I : Ideal O} (hI : IsAdic I) {k : ℕ} (hk : k ≠ 0) {t : O}
    (ht : t ∈ I ^ k) : PowerSeries.HasEval t :=
  hI.isTopologicallyNilpotent_of_mem (Ideal.pow_le_self hk ht)
private noncomputable def evalPair {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) : MvPowerSeries (Unit ⊕ Unit) O →+* O :=
  MvPowerSeries.eval₂Hom (φ := RingHom.id O) continuous_ringHomId (hasEval_pair h₁ h₂)
private theorem coe_evalPair {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    ⇑(evalPair h₁ h₂) = MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) :=
  MvPowerSeries.coe_eval₂Hom (φ := RingHom.id O) _ (hasEval_pair h₁ h₂)
noncomputable def formalSlopeEval (t₁ t₂ : O) : O :=
  MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) W.formalSlope
omit [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
  [IsLinearTopology O O] in
theorem formalSlopeEval_def (t₁ t₂ : O) :
    W.formalSlopeEval t₁ t₂ =
      MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂)
        W.formalSlope := (rfl)
noncomputable def formalInterceptEval (t₁ t₂ : O) : O :=
  MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) W.formalIntercept
omit [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
  [IsLinearTopology O O] in
theorem formalInterceptEval_def (t₁ t₂ : O) :
    W.formalInterceptEval t₁ t₂ =
      MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂)
        W.formalIntercept := (rfl)
noncomputable def formalThirdRootEval (t₁ t₂ : O) : O :=
  MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) W.formalThirdRoot
omit [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
  [IsLinearTopology O O] in
theorem formalThirdRootEval_def (t₁ t₂ : O) :
    W.formalThirdRootEval t₁ t₂ =
      MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂)
        W.formalThirdRoot := (rfl)
noncomputable def formalAddEval (t₁ t₂ : O) : O :=
  MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) W.formalAdd
omit [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
  [IsLinearTopology O O] in
theorem formalAddEval_def (t₁ t₂ : O) :
    W.formalAddEval t₁ t₂ =
      MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂)
        W.formalAdd := (rfl)
open MvPowerSeries.WithPiTopology in
theorem hasEval_formalAddEval {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) : PowerSeries.HasEval (W.formalAddEval t₁ t₂) := by
  
  
  have hnil := isTopologicallyNilpotent_of_constantCoeff_zero (constantCoeff_formalAdd W)
  have h := IsTopologicallyNilpotent.map (φ := MvPowerSeries.aeval (hasEval_pair h₁ h₂))
    (MvPowerSeries.continuous_aeval (hasEval_pair h₁ h₂)) hnil
  simpa [formalAddEval, MvPowerSeries.coe_aeval, Algebra.algebraMap_self] using h
theorem formalSlopeEval_mul_sub {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    W.formalSlopeEval t₁ t₂ * (t₂ - t₁) = W.formalWEval t₂ - W.formalWEval t₁ := by
  have h := congrArg (evalPair h₁ h₂) W.formalSlope_mul_X_add
  simp only [map_mul, map_add] at h
  have h' : W.formalSlopeEval t₁ t₂ * t₂ + W.formalWEval t₁ =
      W.formalSlopeEval t₁ t₂ * t₁ + W.formalWEval t₂ := by
    simpa [formalSlopeEval, W.formalWEval_def, coe_evalPair, Sum.elim_inl, Sum.elim_inr,
      PowerSeries.eval₂_id_toMvPowerSeries (hasEval_pair h₁ h₂),
      MvPowerSeries.eval₂_X] using h
  linear_combination h'
theorem formalInterceptEval_eq {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    W.formalInterceptEval t₁ t₂ = W.formalWEval t₁ - W.formalSlopeEval t₁ t₂ * t₁ := by
  have h := congrArg (evalPair h₁ h₂) W.formalIntercept_def
  rw [map_sub, map_mul] at h
  simpa [formalInterceptEval, formalSlopeEval, W.formalWEval_def, coe_evalPair, Sum.elim_inl,
    Sum.elim_inr, PowerSeries.eval₂_id_toMvPowerSeries (hasEval_pair h₁ h₂),
    MvPowerSeries.eval₂_X] using h
theorem formalInterceptEval_eq_inr {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    W.formalInterceptEval t₁ t₂ = W.formalWEval t₂ - W.formalSlopeEval t₁ t₂ * t₂ := by
  have h := congrArg (evalPair h₁ h₂) W.formalIntercept_eq_inr
  rw [map_sub, map_mul] at h
  simpa [formalInterceptEval, formalSlopeEval, W.formalWEval_def, coe_evalPair, Sum.elim_inl,
    Sum.elim_inr, PowerSeries.eval₂_id_toMvPowerSeries (hasEval_pair h₁ h₂),
    MvPowerSeries.eval₂_X] using h
omit [IsTopologicalRing O] [IsLinearTopology O O] in
theorem formalSlopeEval_mem {I : Ideal O} (hI : IsAdic I) {k : ℕ} {t₁ t₂ : O}
    (hk₁ : t₁ ∈ I ^ k) (hk₂ : t₂ ∈ I ^ k) : W.formalSlopeEval t₁ t₂ ∈ I ^ k := by
  have : IsTopologicalRing O := hI ▸ I.nonarchimedean.toIsTopologicalRing
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · exact MvPowerSeries.eval₂_mem_pow (φ := RingHom.id O) continuous_ringHomId
      (hasEval_pair (hasEval_of_mem_pow hI hk hk₁) (hasEval_of_mem_pow hI hk hk₂)) hI
      (pair_mem hk₁ hk₂) W.formalSlope (by simp)
theorem formalThirdRootEval_relation {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    (1 + W.a₂ * W.formalSlopeEval t₁ t₂ + W.a₄ * W.formalSlopeEval t₁ t₂ ^ 2 +
        W.a₆ * W.formalSlopeEval t₁ t₂ ^ 3) *
      (W.formalThirdRootEval t₁ t₂ + t₁ + t₂) =
      -(W.a₁ * W.formalSlopeEval t₁ t₂ + W.a₂ * W.formalInterceptEval t₁ t₂ +
        W.a₃ * W.formalSlopeEval t₁ t₂ ^ 2 +
        2 * W.a₄ * W.formalSlopeEval t₁ t₂ * W.formalInterceptEval t₁ t₂ +
        3 * W.a₆ * W.formalSlopeEval t₁ t₂ ^ 2 * W.formalInterceptEval t₁ t₂) := by
  have hT := congrArg (evalPair h₁ h₂) W.formalThirdRoot_def
  have hD := congrArg (evalPair h₁ h₂) (MvPowerSeries.mul_invOfUnit
    (1 + MvPowerSeries.C W.a₂ * W.formalSlope + MvPowerSeries.C W.a₄ * W.formalSlope ^ 2 +
      MvPowerSeries.C W.a₆ * W.formalSlope ^ 3) 1 (by simp))
  simp only [map_sub, map_neg, map_add, map_mul, map_pow, map_one, map_ofNat, coe_evalPair,
    MvPowerSeries.eval₂_X, MvPowerSeries.eval₂_C, RingHom.id_apply, Sum.elim_inl,
    Sum.elim_inr] at hT hD
  simp only [← W.formalSlopeEval_def, ← W.formalInterceptEval_def,
    ← W.formalThirdRootEval_def] at hT hD
  set L := W.formalSlopeEval t₁ t₂
  set N := W.formalInterceptEval t₁ t₂
  set T := W.formalThirdRootEval t₁ t₂
  set d := MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂)
    (MvPowerSeries.invOfUnit (1 + MvPowerSeries.C W.a₂ * W.formalSlope +
      MvPowerSeries.C W.a₄ * W.formalSlope ^ 2 + MvPowerSeries.C W.a₆ * W.formalSlope ^ 3) 1)
  clear_value L N T d
  linear_combination (1 + W.a₂ * L + W.a₄ * L ^ 2 + W.a₆ * L ^ 3) * hT -
    (W.a₁ * L + W.a₂ * N + W.a₃ * L ^ 2 + 2 * W.a₄ * L * N + 3 * W.a₆ * L ^ 2 * N) * hD
open MvPowerSeries.WithPiTopology in
theorem hasEval_formalThirdRootEval {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) : PowerSeries.HasEval (W.formalThirdRootEval t₁ t₂) := by
  
  
  have hnil := isTopologicallyNilpotent_of_constantCoeff_zero (constantCoeff_formalThirdRoot W)
  have h := IsTopologicallyNilpotent.map (φ := MvPowerSeries.aeval (hasEval_pair h₁ h₂))
    (MvPowerSeries.continuous_aeval (hasEval_pair h₁ h₂)) hnil
  simpa [formalThirdRootEval, MvPowerSeries.coe_aeval, Algebra.algebraMap_self] using h
private theorem hasEval_aeval_formalThirdRoot {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    PowerSeries.HasEval (MvPowerSeries.aeval (hasEval_pair h₁ h₂) W.formalThirdRoot) := by
  
  
  simpa [formalThirdRootEval, MvPowerSeries.coe_aeval, Algebra.algebraMap_self] using
    W.hasEval_formalThirdRootEval h₁ h₂
theorem formalWEval_formalThirdRootEval {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    W.formalWEval (W.formalThirdRootEval t₁ t₂) =
      W.formalSlopeEval t₁ t₂ * W.formalThirdRootEval t₁ t₂ + W.formalInterceptEval t₁ t₂ := by
  have h := MvPowerSeries.aeval_subst W.hasSubst_formalThirdRoot
    (MvPowerSeries.continuous_aeval (hasEval_pair h₁ h₂))
    (PowerSeries.hasEval (W.hasEval_aeval_formalThirdRoot h₁ h₂)) W.formalW
  
  
  rw [W.subst_formalThirdRoot_formalW, map_add, map_mul] at h
  simpa [W.formalWEval_def, formalSlopeEval, formalInterceptEval, ← W.formalThirdRootEval_def,
    MvPowerSeries.coe_aeval, PowerSeries.eval₂] using h.symm
theorem formalThirdRootEval_ne_zero {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂)
    (hx : t₁ * W.formalWEval t₂ ≠ t₂ * W.formalWEval t₁) :
    W.formalThirdRootEval t₁ t₂ ≠ 0 := by
  intro h
  have hT := W.hasEval_formalThirdRootEval h₁ h₂
  have honl := W.formalWEval_formalThirdRootEval h₁ h₂
  rw [h, mul_zero, zero_add, W.formalWEval_eq_pow_mul_formalUEval (h ▸ hT)] at honl
  
  rw [zero_pow (by norm_num), zero_mul] at honl
  refine hx ?_
  
  have hnu : W.formalInterceptEval t₁ t₂ * (t₂ - t₁) =
      t₂ * W.formalWEval t₁ - t₁ * W.formalWEval t₂ := by
    linear_combination t₂ * W.formalInterceptEval_eq h₁ h₂ -
      t₁ * W.formalInterceptEval_eq_inr h₁ h₂
  rw [← honl, zero_mul] at hnu
  linear_combination hnu
theorem formalAddEval_eq {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    W.formalAddEval t₁ t₂ = W.formalInverseEval (W.formalThirdRootEval t₁ t₂) := by
  have h := MvPowerSeries.aeval_subst W.hasSubst_formalThirdRoot
    (MvPowerSeries.continuous_aeval (hasEval_pair h₁ h₂))
    (PowerSeries.hasEval (W.hasEval_aeval_formalThirdRoot h₁ h₂)) W.formalInverse
  rw [← W.formalAdd_def] at h
  simpa [formalAddEval, W.formalInverseEval_def, MvPowerSeries.coe_aeval, PowerSeries.eval₂,
    ← W.formalThirdRootEval_def] using h
@[simp]
theorem formalAddEval_formalInverseEval {t : O} (ht : PowerSeries.HasEval t) :
    W.formalAddEval t (W.formalInverseEval t) = 0 := by
  have hid : (algebraMap O O) = RingHom.id O := rfl
  
  have hfam : (fun s : Unit ⊕ Unit ↦ MvPowerSeries.eval₂ (RingHom.id O) (fun _ : Unit ↦ t)
        (Sum.elim MvPowerSeries.X (fun _ ↦ formalInverse W) s)) =
      Sum.elim (fun _ ↦ t) fun _ ↦ W.formalInverseEval t := by
    funext s
    rcases s with _ | _ <;> simp [W.formalInverseEval_def, PowerSeries.eval₂]
  have hpair : MvPowerSeries.HasEval
      (fun s : Unit ⊕ Unit ↦ MvPowerSeries.aeval (PowerSeries.hasEval ht)
        (Sum.elim MvPowerSeries.X (fun _ ↦ formalInverse W) s)) := by
    simp only [MvPowerSeries.coe_aeval, hid, hfam]
    exact hasEval_pair ht (W.hasEval_formalInverseEval ht)
  have h := MvPowerSeries.aeval_subst W.hasSubst_invPair
    (MvPowerSeries.continuous_aeval (PowerSeries.hasEval ht)) hpair W.formalAdd
  rw [W.subst_invPair_formalAdd] at h
  simpa [formalAddEval, MvPowerSeries.coe_aeval, hid, hfam, map_zero] using h.symm
theorem formalAddEval_sub_add_mem {I : Ideal O} (hI : IsAdic I) {k : ℕ} {t₁ t₂ : O}
    (hk₁ : t₁ ∈ I ^ k) (hk₂ : t₂ ∈ I ^ k) :
    W.formalAddEval t₁ t₂ - (t₁ + t₂) ∈ I ^ (2 * k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have h₁ : PowerSeries.HasEval t₁ := hasEval_of_mem_pow hI hk hk₁
  have h₂ : PowerSeries.HasEval t₂ := hasEval_of_mem_pow hI hk hk₂
  have heval : MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂)
      (W.formalAdd - MvPowerSeries.X (Sum.inl ()) - MvPowerSeries.X (Sum.inr ())) =
      W.formalAddEval t₁ t₂ - (t₁ + t₂) := by
    rw [← coe_evalPair h₁ h₂, map_sub, map_sub]
    simp [coe_evalPair, formalAddEval, MvPowerSeries.eval₂_X, Sum.elim_inl, Sum.elim_inr, sub_sub]
  rw [← heval]
  exact MvPowerSeries.eval₂_mem_pow_mul (φ := RingHom.id O) continuous_ringHomId
    (hasEval_pair h₁ h₂) hI (pair_mem hk₁ hk₂) _
    (fun d hd ↦ W.coeff_formalAdd_sub_eq_zero_of_degree_lt hd)
theorem formalAddEval_mem {I : Ideal O} (hI : IsAdic I) {k : ℕ} {t₁ t₂ : O}
    (hk₁ : t₁ ∈ I ^ k) (hk₂ : t₂ ∈ I ^ k) : W.formalAddEval t₁ t₂ ∈ I ^ k := by
  have hle : I ^ (2 * k) ≤ I ^ k := Ideal.pow_le_pow_right (by omega)
  have := Ideal.add_mem _ (hle (W.formalAddEval_sub_add_mem hI hk₁ hk₂))
    (Ideal.add_mem _ hk₁ hk₂)
  simpa using this
theorem formalAddEval_comm {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) : W.formalAddEval t₁ t₂ = W.formalAddEval t₂ t₁ := by
  have h := congrArg (MvPowerSeries.aeval (hasEval_pair h₁ h₂)) (rename_swap_formalAdd W)
  rw [MvPowerSeries.aeval_rename Sum.swap
    (b := Sum.elim (fun _ ↦ t₂) (fun _ ↦ t₁)) (hasEval_pair h₁ h₂)
    (by rintro (_ | _) <;> rfl)] at h
  simpa [formalAddEval, MvPowerSeries.coe_aeval, Algebra.algebraMap_self] using h.symm
theorem formalAddEval_assoc {t₁ t₂ t₃ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) (h₃ : PowerSeries.HasEval t₃) :
    W.formalAddEval (W.formalAddEval t₁ t₂) t₃ =
      W.formalAddEval t₁ (W.formalAddEval t₂ t₃) := by
  have h₁₂ := W.hasEval_formalAddEval h₁ h₂
  have h₂₃ := W.hasEval_formalAddEval h₂ h₃
  have ht : MvPowerSeries.HasEval (Sum.elim (fun _ ↦ t₁) (Sum.elim (fun _ ↦ t₂) fun _ ↦ t₃) :
      Unit ⊕ Unit ⊕ Unit → O) :=
    MvPowerSeries.hasEval_of_finite_of_isTopologicallyNilpotent <| by
      rintro (_ | _ | _) <;> assumption
  set T := (Sum.elim (fun _ ↦ t₁) (Sum.elim (fun _ ↦ t₂) fun _ ↦ t₃) :
    Unit ⊕ Unit ⊕ Unit → O) with hT
  
  have hstep {q₁ q₂ : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) O} {u v : O}
      (hq₁ : MvPowerSeries.constantCoeff q₁ = 0)
      (hq₂ : MvPowerSeries.constantCoeff q₂ = 0)
      (hu : MvPowerSeries.eval₂ (RingHom.id O) T q₁ = u)
      (hv : MvPowerSeries.eval₂ (RingHom.id O) T q₂ = v)
      (hu' : PowerSeries.HasEval u) (hv' : PowerSeries.HasEval v) :
      MvPowerSeries.eval₂ (RingHom.id O) T (MvPowerSeries.subst
        (pairSubstitution q₁ q₂) W.formalAdd) =
        W.formalAddEval u v := by
    have hfam : (fun s : Unit ⊕ Unit ↦ MvPowerSeries.eval₂ (RingHom.id O) T
          ((pairSubstitution q₁ q₂) s)) =
        Sum.elim (fun _ ↦ u) fun _ ↦ v := by
      funext s
      rcases s with _ | _ <;> simp [hu, hv]
    have hev : MvPowerSeries.HasEval fun s : Unit ⊕ Unit ↦ MvPowerSeries.aeval ht
        ((pairSubstitution q₁ q₂) s) := by
      simp only [MvPowerSeries.coe_aeval, Algebra.algebraMap_self, hfam]
      exact hasEval_pair hu' hv'
    have h := MvPowerSeries.aeval_subst (MvPowerSeries.hasSubst_pair hq₁ hq₂)
      (MvPowerSeries.continuous_aeval ht) hev W.formalAdd
    simpa [formalAddEval, MvPowerSeries.coe_aeval, Algebra.algebraMap_self, hfam] using h
  have hX (s : Unit ⊕ Unit ⊕ Unit) :
      MvPowerSeries.constantCoeff (MvPowerSeries.X s : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) O) = 0 :=
    MvPowerSeries.constantCoeff_X _
  have hL := hstep (q₁ := MvPowerSeries.subst (Sum.elim
      (fun _ ↦ (MvPowerSeries.X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) O))
      (fun _ ↦ MvPowerSeries.X (Sum.inr (Sum.inl ()))) :
        Unit ⊕ Unit → MvPowerSeries (Unit ⊕ Unit ⊕ Unit) O) W.formalAdd)
    (q₂ := MvPowerSeries.X (Sum.inr (Sum.inr ())))
    (constantCoeff_subst_pair_formalAdd W (hX _) (hX _)) (hX _)
    (hstep (hX _) (hX _) (by simp [hT]) (by simp [hT]) h₁ h₂) (by simp [hT]) h₁₂ h₃
  have hR := hstep (q₁ := MvPowerSeries.X (Sum.inl ()))
    (q₂ := MvPowerSeries.subst (Sum.elim
      (fun _ ↦ (MvPowerSeries.X (Sum.inr (Sum.inl ())) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) O))
      (fun _ ↦ MvPowerSeries.X (Sum.inr (Sum.inr ()))) :
        Unit ⊕ Unit → MvPowerSeries (Unit ⊕ Unit ⊕ Unit) O) W.formalAdd)
    (hX _) (constantCoeff_subst_pair_formalAdd W (hX _) (hX _))
    (by simp [hT]) (hstep (hX _) (hX _) (by simp [hT]) (by simp [hT]) h₂ h₃) h₁ h₂₃
  rw [← hL, ← hR]
  exact congrArg _ (formalAdd_assoc W)
@[simp]
theorem formalAddEval_zero_right {t : O} (ht : PowerSeries.HasEval t) :
    W.formalAddEval t 0 = t := by
  have hfam : (fun s : Unit ⊕ Unit ↦ MvPowerSeries.eval₂ (RingHom.id O) (fun _ : Unit ↦ t)
        ((Sum.elim MvPowerSeries.X (fun _ ↦ 0) :
          Unit ⊕ Unit → MvPowerSeries Unit O) s)) =
      Sum.elim (fun _ ↦ t) fun _ ↦ (0 : O) := by
    funext s
    rcases s with _ | _
    · simp
    · simp
  have hev : MvPowerSeries.HasEval fun s : Unit ⊕ Unit ↦
      MvPowerSeries.aeval (PowerSeries.hasEval ht)
        ((Sum.elim MvPowerSeries.X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit O) s) := by
    simp only [MvPowerSeries.coe_aeval, Algebra.algebraMap_self, hfam]
    exact hasEval_pair ht IsTopologicallyNilpotent.zero
  have h := MvPowerSeries.aeval_subst
    (MvPowerSeries.hasSubst_pair (q₁ := MvPowerSeries.X ()) (q₂ := 0) (by simp) (by simp))
    (MvPowerSeries.continuous_aeval (PowerSeries.hasEval ht)) hev W.formalAdd
  rw [W.subst_unitR_formalAdd] at h
  simpa [formalAddEval, MvPowerSeries.coe_aeval, Algebra.algebraMap_self, hfam,
    PowerSeries.X, MvPowerSeries.eval₂_X] using h.symm
@[simp]
theorem formalAddEval_zero_left {t : O} (ht : PowerSeries.HasEval t) :
    W.formalAddEval 0 t = t := by
  have hfam : (fun s : Unit ⊕ Unit ↦ MvPowerSeries.eval₂ (RingHom.id O) (fun _ : Unit ↦ t)
        ((Sum.elim (fun _ ↦ 0) MvPowerSeries.X :
          Unit ⊕ Unit → MvPowerSeries Unit O) s)) =
      Sum.elim (fun _ ↦ (0 : O)) fun _ ↦ t := by
    funext s
    rcases s with _ | _
    · simp
    · simp
  have hev : MvPowerSeries.HasEval fun s : Unit ⊕ Unit ↦
      MvPowerSeries.aeval (PowerSeries.hasEval ht)
        ((Sum.elim (fun _ ↦ 0) MvPowerSeries.X : Unit ⊕ Unit → MvPowerSeries Unit O) s) := by
    simp only [MvPowerSeries.coe_aeval, Algebra.algebraMap_self, hfam]
    exact hasEval_pair IsTopologicallyNilpotent.zero ht
  have h := MvPowerSeries.aeval_subst
    (MvPowerSeries.hasSubst_pair (q₁ := 0) (q₂ := MvPowerSeries.X ()) (by simp) (by simp))
    (MvPowerSeries.continuous_aeval (PowerSeries.hasEval ht)) hev W.formalAdd
  rw [W.subst_unitL_formalAdd] at h
  simpa [formalAddEval, MvPowerSeries.coe_aeval, Algebra.algebraMap_self, hfam,
    PowerSeries.X, MvPowerSeries.eval₂_X] using h.symm
end WeierstrassCurve
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.AdicPoint
section
open PowerSeries
namespace WeierstrassCurve
variable {O : Type*} [CommRing O] [UniformSpace O] [IsUniformAddGroup O] [CompleteSpace O]
  [T2Space O] [IsTopologicalRing O] [IsLinearTopology O O]
structure FormalGroupPoint (W : WeierstrassCurve O) (I : Ideal O) where
  
  val : O
  
  property : val ∈ I
namespace FormalGroupPoint
variable {W : WeierstrassCurve O} {I : Ideal O}
instance : CoeOut (FormalGroupPoint W I) O := ⟨val⟩
theorem ext {P Q : FormalGroupPoint W I} (h : P.val = Q.val) : P = Q := by
  cases P
  cases Q
  congr

omit [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
  [IsLinearTopology O O] in
theorem hasEval [Fact (IsAdic I)] (P : FormalGroupPoint W I) : PowerSeries.HasEval (P : O) :=
  (Fact.out : IsAdic I).isTopologicallyNilpotent_of_mem P.property
instance : Zero (FormalGroupPoint W I) := ⟨⟨0, I.zero_mem⟩⟩
@[simp]
theorem coe_zero : ((0 : FormalGroupPoint W I) : O) = 0 := rfl
noncomputable instance [Fact (IsAdic I)] : Add (FormalGroupPoint W I) :=
  ⟨fun P Q ↦ ⟨W.formalAddEval P Q, by
    simpa using W.formalAddEval_mem (I := I) (Fact.out : IsAdic I) (k := 1)
      (by simpa using P.property) (by simpa using Q.property)⟩⟩
@[simp]
theorem coe_add [Fact (IsAdic I)] (P Q : FormalGroupPoint W I) :
    ((P + Q : FormalGroupPoint W I) : O) = W.formalAddEval P Q := (rfl)
noncomputable instance [Fact (IsAdic I)] : Neg (FormalGroupPoint W I) :=
  ⟨fun P ↦ ⟨W.formalInverseEval P, by
    simpa using W.formalInverseEval_mem (I := I) (k := 1) P.hasEval
      (by simpa using P.property)⟩⟩
@[simp]
theorem coe_neg [Fact (IsAdic I)] (P : FormalGroupPoint W I) :
    ((-P : FormalGroupPoint W I) : O) = W.formalInverseEval P := (rfl)
noncomputable instance instAddCommGroup [Fact (IsAdic I)] :
    AddCommGroup (FormalGroupPoint W I) :=
  { AddGroup.ofLeftAxioms (fun P Q S ↦ by
        apply FormalGroupPoint.ext
        simpa only [coe_add] using W.formalAddEval_assoc P.hasEval Q.hasEval S.hasEval)
      (fun P ↦ by
        apply FormalGroupPoint.ext
        simpa only [coe_add, coe_zero] using W.formalAddEval_zero_left P.hasEval)
      (fun P ↦ by
        apply FormalGroupPoint.ext
        simp only [coe_add, coe_neg, coe_zero]
        exact (W.formalAddEval_comm (-P).hasEval P.hasEval).trans
          (W.formalAddEval_formalInverseEval P.hasEval)) with
    add_comm := fun P Q ↦ by
      apply FormalGroupPoint.ext
      simpa only [coe_add] using W.formalAddEval_comm P.hasEval Q.hasEval }
end FormalGroupPoint
end WeierstrassCurve
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Basic
section
open PowerSeries
namespace WeierstrassCurve
variable {O : Type*} [CommRing O] [UniformSpace O] [IsUniformAddGroup O] [CompleteSpace O]
  [T2Space O] [IsTopologicalRing O] [IsLinearTopology O O]
  {K : Type*} [Field K] [Algebra O K]
variable (W : WeierstrassCurve O)
theorem equation_formalPoint {t : O} (ht : PowerSeries.HasEval t)
    (hw : algebraMap O K (W.formalWEval t) ≠ 0) : (W.baseChange K).toAffine.Equation
      (algebraMap O K t / algebraMap O K (W.formalWEval t))
      (-(algebraMap O K (W.formalWEval t))⁻¹) := by
  have hkey := congrArg (algebraMap O K) (W.formalWEval_wEquation ht)
  rw [wEquationRHS_def] at hkey
  simp only [map_add, map_mul, map_pow, ← IsScalarTower.algebraMap_apply] at hkey
  rw [WeierstrassCurve.Affine.equation_iff']
  simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  field_simp
  linear_combination hkey
variable [(W.baseChange K).IsElliptic]
variable [FaithfulSMul O K]
open scoped Classical in
noncomputable def formalPoint {I : Ideal O} (hI : IsAdic I) {t : O} (ht : t ∈ I) :
    (W.baseChange K).toAffine.Point :=
  if h0 : t = 0 then 0
  else
    have hT : algebraMap O K t ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective O K)).mpr h0
    .mk (W.equation_formalPoint (K := K) (hI.isTopologicallyNilpotent_of_mem ht)
      (W.algebraMap_formalWEval_ne_zero (hI.isTopologicallyNilpotent_of_mem ht) hT))
open scoped Classical in
@[simp]
theorem formalPoint_of_param_eq_zero {I : Ideal O} (hI : IsAdic I) {t : O} (ht : t ∈ I)
    (h0 : t = 0) :
    W.formalPoint (K := K) hI ht = 0 := by
  simp [formalPoint, h0]
open scoped Classical in
theorem formalPoint_of_param_ne_zero {I : Ideal O} (hI : IsAdic I) {t : O} (ht : t ∈ I)
    (h0 : t ≠ 0) :
    W.formalPoint (K := K) hI ht =
      .mk (W.equation_formalPoint (K := K) (hI.isTopologicallyNilpotent_of_mem ht)
        (W.algebraMap_formalWEval_ne_zero (hI.isTopologicallyNilpotent_of_mem ht)
          ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective O K)).mpr h0))) := by
  simp [formalPoint, h0]
open scoped Classical in
@[simp]
theorem xCoord_formalPoint {I : Ideal O} (hI : IsAdic I) {t : O} (ht : t ∈ I) (h0 : t ≠ 0) :
    (W.formalPoint (K := K) hI ht).xCoord =
      algebraMap O K t / algebraMap O K (W.formalWEval t) := by
  rw [W.formalPoint_of_param_ne_zero hI ht h0]
  exact Affine.Point.xCoord_some _
open scoped Classical in
@[simp]
theorem yCoord_formalPoint {I : Ideal O} (hI : IsAdic I) {t : O} (ht : t ∈ I) (h0 : t ≠ 0) :
    (W.formalPoint (K := K) hI ht).yCoord = -(algebraMap O K (W.formalWEval t))⁻¹ := by
  rw [W.formalPoint_of_param_ne_zero hI ht h0]
  exact Affine.Point.yCoord_some _
theorem xCoord_formalPoint_mul_eq_one {I : Ideal O} (hI : IsAdic I) {t : O} (ht : t ∈ I)
    (ht0 : t ≠ 0) :
    (W.formalPoint (K := K) hI ht).xCoord * algebraMap O K (t ^ 2 * W.formalUEval t) = 1 := by
  rw [W.xCoord_formalPoint hI ht ht0]
  have hinj := FaithfulSMul.algebraMap_injective O K
  have hT : algebraMap O K t ≠ 0 := (map_ne_zero_iff _ hinj).mpr ht0
  have hU : algebraMap O K (W.formalUEval t) ≠ 0 :=
    ((W.isUnit_formalUEval (hI.isTopologicallyNilpotent_of_mem ht)).map (algebraMap O K)).ne_zero
  rw [W.formalWEval_eq_pow_mul_formalUEval (hI.isTopologicallyNilpotent_of_mem ht)]
  push_cast [map_mul, map_pow]
  field_simp
open scoped Classical in
@[simp]
theorem neg_xCoord_div_yCoord_formalPoint {I : Ideal O} (hI : IsAdic I) {t : O} (ht : t ∈ I) :
    -(W.formalPoint (K := K) hI ht).xCoord / (W.formalPoint (K := K) hI ht).yCoord =
      algebraMap O K t := by
  rcases eq_or_ne t 0 with rfl | h0
  · simp
  · rw [W.xCoord_formalPoint hI ht h0, W.yCoord_formalPoint hI ht h0]
    have hw := W.algebraMap_formalWEval_ne_zero (S := K) (hI.isTopologicallyNilpotent_of_mem ht)
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective O K)).mpr h0)
    field_simp
open scoped Classical in
@[simp]
theorem formalPoint_eq_zero_iff {I : Ideal O} (hI : IsAdic I) {t : O} (ht : t ∈ I) :
    W.formalPoint (K := K) hI ht = 0 ↔ t = 0 := by
  refine ⟨fun h ↦ ?_, W.formalPoint_of_param_eq_zero hI ht⟩
  have hrec := W.neg_xCoord_div_yCoord_formalPoint (K := K) hI ht
  rw [h] at hrec
  simp at hrec
  exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective O K)).mp hrec.symm
open scoped Classical in
theorem formalPoint_injective {I : Ideal O} (hI : IsAdic I) :
    Function.Injective fun t : I ↦ W.formalPoint (K := K) hI t.property := by
  intro t₁ t₂ h
  refine Subtype.ext (FaithfulSMul.algebraMap_injective O K ?_)
  rw [← W.neg_xCoord_div_yCoord_formalPoint (K := K) hI t₁.property,
    ← W.neg_xCoord_div_yCoord_formalPoint (K := K) hI t₂.property]
  exact congrArg (fun P ↦ -P.xCoord / P.yCoord) h
open scoped Classical in
theorem formalPoint_eq_some {I : Ideal O} (hI : IsAdic I) {t s : O} (ht : t ∈ I) (hs : s ∈ I)
    {x y : K} (hns : (W.baseChange K).toAffine.Nonsingular x y)
    (hxt : algebraMap O K t * y = -x) (hys : algebraMap O K s * y = -1) :
    W.formalPoint (K := K) hI ht = .some x y hns := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at hys
  have hT : algebraMap O K t = -(x / y) := by field_simp; linear_combination hxt
  have hS : algebraMap O K s = -y⁻¹ := by field_simp; linear_combination hys
  have hkey : s = W.formalWEval t := by
    refine W.eq_formalWEval_of_wEquation hI ht hs (FaithfulSMul.algebraMap_injective O K ?_)
    rw [W.algebraMap_wEquationRHS (B := K) t s, hT, hS]
    exact W.wEquation_of_equation hns.left
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [W.formalWEval_zero] at hkey
    rw [hkey] at hys
    simp at hys
  refine Affine.Point.eq_of_coords (fun h ↦ ht0 ((W.formalPoint_eq_zero_iff hI ht).mp h))
    (by simp) ?_ ?_
  · rw [W.xCoord_formalPoint hI ht ht0, ← hkey, hS, hT, Affine.Point.xCoord_some]
    field_simp
  · rw [W.yCoord_formalPoint hI ht ht0, ← hkey, hS, Affine.Point.yCoord_some]
    field_simp
open scoped Classical in
@[simp]
theorem formalPoint_formalInverseEval {I : Ideal O} (hI : IsAdic I) {t : O} (ht : t ∈ I) :
    W.formalPoint (K := K) hI (pow_one I ▸ W.formalInverseEval_mem
        (hI.isTopologicallyNilpotent_of_mem ht) (k := 1) ((pow_one I).symm ▸ ht)) =
      -W.formalPoint (K := K) hI ht := by
  have hE : PowerSeries.HasEval t := hI.isTopologicallyNilpotent_of_mem ht
  by_cases h0 : t = 0
  · subst h0
    rw [W.formalPoint_of_param_eq_zero hI ht rfl, neg_zero,
      W.formalPoint_of_param_eq_zero hI _ (by simp [W.formalInverseEval_eq hE])]
  have hV0 : W.formalInverseEval t ≠ 0 := W.formalInverseEval_ne_zero hE h0
  have hVmem : W.formalInverseEval t ∈ I := by
    simpa using W.formalInverseEval_mem (I := I) (k := 1) hE (by simpa using ht)
  have hWt : algebraMap O K (W.formalWEval t) ≠ 0 := W.algebraMap_formalWEval_ne_zero hE
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective O K)).mpr h0)
  rw [W.formalPoint_of_param_ne_zero hI hVmem hV0,
    W.formalPoint_of_param_ne_zero hI ht h0]
  
  
  simp only [Affine.Point.mk, Affine.Point.neg_some, Affine.Point.some.injEq, Affine.negY]
  refine ⟨W.algebraMap_formalInverseEval_div_algebraMap_formalWEval_formalInverseEval hE, ?_⟩
  have hy := W.neg_one_div_algebraMap_formalWEval_formalInverseEval (K := K) hE
  rw [neg_div, one_div] at hy
  rw [hy]
  field_simp
@[simp]
theorem xRep_formalPoint_eq_iff (K : Type*) [Field K] [Algebra O K]
    [(W.baseChange K).IsElliptic] [FaithfulSMul O K] {I : Ideal O} (hI : IsAdic I) {t₁ t₂ : O}
    (h₁ : t₁ ∈ I) (h₂ : t₂ ∈ I) :
    (W.formalPoint (K := K) hI h₂).xRep = (W.formalPoint (K := K) hI h₁).xRep ↔
      t₂ = t₁ ∨ t₂ = W.formalInverseEval t₁ := by
  have hιmem : W.formalInverseEval t₁ ∈ I := by
    simpa using W.formalInverseEval_mem (I := I) (k := 1)
      (hI.isTopologicallyNilpotent_of_mem h₁) (by simpa using h₁)
  rw [Affine.Point.xRep_eq_xRep_iff]
  refine ⟨fun hc ↦ ?_, ?_⟩
  · rcases hc with hc | hc
    · exact Or.inl (congrArg Subtype.val
        (W.formalPoint_injective (K := K) hI (a₁ := ⟨t₂, h₂⟩) (a₂ := ⟨t₁, h₁⟩) hc))
    · rw [← W.formalPoint_formalInverseEval hI h₁] at hc
      exact Or.inr (congrArg Subtype.val (W.formalPoint_injective (K := K) hI
        (a₁ := ⟨t₂, h₂⟩) (a₂ := ⟨W.formalInverseEval t₁, hιmem⟩) hc))
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (W.formalPoint_formalInverseEval hI h₁)
theorem mul_formalWEval_eq_mul_formalWEval_iff (K : Type*) [Field K] [Algebra O K]
    [(W.baseChange K).IsElliptic] [FaithfulSMul O K] {I : Ideal O} (hI : IsAdic I) {t₁ t₂ : O}
    (h₁ : t₁ ∈ I) (h₂ : t₂ ∈ I) :
    t₁ * W.formalWEval t₂ = t₂ * W.formalWEval t₁ ↔
      t₁ = 0 ∨ t₂ = 0 ∨ t₂ = t₁ ∨ t₂ = W.formalInverseEval t₁ := by
  rcases eq_or_ne t₁ 0 with rfl | h₁0
  · simp [W.formalWEval_zero]
  rcases eq_or_ne t₂ 0 with rfl | h₂0
  · simp [W.formalWEval_zero]
  have hred : (t₁ = 0 ∨ t₂ = 0 ∨ t₂ = t₁ ∨ t₂ = W.formalInverseEval t₁) ↔
      (t₂ = t₁ ∨ t₂ = W.formalInverseEval t₁) := by simp [h₁0, h₂0]
  have hnz : ∀ {s : O}, s ≠ 0 → algebraMap O K s ≠ 0 := fun hs0 ↦ by simpa using hs0
  have hw₁ : algebraMap O K (W.formalWEval t₁) ≠ 0 :=
    W.algebraMap_formalWEval_ne_zero (hI.isTopologicallyNilpotent_of_mem h₁) (hnz h₁0)
  have hw₂ : algebraMap O K (W.formalWEval t₂) ≠ 0 :=
    W.algebraMap_formalWEval_ne_zero (hI.isTopologicallyNilpotent_of_mem h₂) (hnz h₂0)
  rw [hred, ← W.xRep_formalPoint_eq_iff K hI h₁ h₂,
    W.formalPoint_of_param_ne_zero hI h₂ h₂0, W.formalPoint_of_param_ne_zero hI h₁ h₁0]
  simp only [Affine.Point.mk, Affine.Point.xRep_some, Matrix.vecCons_inj, and_true]
  rw [div_eq_div_iff hw₂ hw₁, ← map_mul, ← map_mul,
    (FaithfulSMul.algebraMap_injective O K).eq_iff, eq_comm]
end WeierstrassCurve
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Add
section
open Polynomial
namespace WeierstrassCurve
variable {O : Type*} [CommRing O] [UniformSpace O] [IsUniformAddGroup O] [CompleteSpace O]
  [T2Space O] [IsTopologicalRing O] [IsLinearTopology O O] (W : WeierstrassCurve O)
variable {K : Type*} [Field K] [Algebra O K]
variable [(W.baseChange K).IsElliptic] [FaithfulSMul O K]
omit [FaithfulSMul O K] [(W.baseChange K).IsElliptic] in
private theorem some_formalThirdRootEval_eq_some_formalAddEval {I : Ideal O} (hI : IsAdic I)
    {t₁ t₂ : O} (h₁ : t₁ ∈ I) (h₂ : t₂ ∈ I)
    (h₃ : (W.baseChange K).toAffine.Nonsingular
      (algebraMap O K (W.formalThirdRootEval t₁ t₂) /
        algebraMap O K (W.formalWEval (W.formalThirdRootEval t₁ t₂)))
      ((1 - (W.baseChange K).a₁ * algebraMap O K (W.formalThirdRootEval t₁ t₂) -
          (W.baseChange K).a₃ * algebraMap O K (W.formalWEval (W.formalThirdRootEval t₁ t₂))) /
        algebraMap O K (W.formalWEval (W.formalThirdRootEval t₁ t₂))))
    (hnF : (W.baseChange K).toAffine.Nonsingular
      (algebraMap O K (W.formalAddEval t₁ t₂) /
        algebraMap O K (W.formalWEval (W.formalAddEval t₁ t₂)))
      (-1 / algebraMap O K (W.formalWEval (W.formalAddEval t₁ t₂)))) :
    Affine.Point.some _ _ h₃ = Affine.Point.some _ _ hnF := by
  have hE₁ : PowerSeries.HasEval t₁ := hI.isTopologicallyNilpotent_of_mem h₁
  have hE₂ : PowerSeries.HasEval t₂ := hI.isTopologicallyNilpotent_of_mem h₂
  have hET : PowerSeries.HasEval (W.formalThirdRootEval t₁ t₂) :=
    W.hasEval_formalThirdRootEval hE₁ hE₂
  
  
  rw [Affine.Point.some.injEq, W.formalAddEval_eq hE₁ hE₂]
  exact ⟨(W.algebraMap_formalInverseEval_div_algebraMap_formalWEval_formalInverseEval hET).symm,
    (W.neg_one_div_algebraMap_formalWEval_formalInverseEval hET).symm⟩
omit [(W.baseChange K).IsElliptic] in
open scoped Classical in
private theorem some_add_some_formalAddEval_of_X_ne {I : Ideal O} (hI : IsAdic I) {t₁ t₂ : O}
    (h₁ : t₁ ∈ I) (h₂ : t₂ ∈ I)
    (hx : t₁ * W.formalWEval t₂ ≠ t₂ * W.formalWEval t₁)
    (hn₁ : (W.baseChange K).toAffine.Nonsingular
      (algebraMap O K t₁ / algebraMap O K (W.formalWEval t₁))
      (-1 / algebraMap O K (W.formalWEval t₁)))
    (hn₂ : (W.baseChange K).toAffine.Nonsingular
      (algebraMap O K t₂ / algebraMap O K (W.formalWEval t₂))
      (-1 / algebraMap O K (W.formalWEval t₂)))
    (hnF : (W.baseChange K).toAffine.Nonsingular
      (algebraMap O K (W.formalAddEval t₁ t₂) /
        algebraMap O K (W.formalWEval (W.formalAddEval t₁ t₂)))
      (-1 / algebraMap O K (W.formalWEval (W.formalAddEval t₁ t₂)))) :
    Affine.Point.some _ _ hn₁ + Affine.Point.some _ _ hn₂ = Affine.Point.some _ _ hnF := by
  have hE₁ : PowerSeries.HasEval t₁ := hI.isTopologicallyNilpotent_of_mem h₁
  have hE₂ : PowerSeries.HasEval t₂ := hI.isTopologicallyNilpotent_of_mem h₂
  have hne : ∀ {s : O}, s ≠ 0 → algebraMap O K s ≠ 0 := fun hs0 ↦ by simpa using hs0
  have hwT0 := W.algebraMap_formalWEval_ne_zero (S := K)
    (W.hasEval_formalThirdRootEval hE₁ hE₂)
    (hne (W.formalThirdRootEval_ne_zero hE₁ hE₂ hx))
  
  
  
  have hq₁ := congrArg (algebraMap O K) (W.formalWEval_wEquation hE₁)
  have hq₂ := congrArg (algebraMap O K) (W.formalWEval_wEquation hE₂)
  have hslope := congrArg (algebraMap O K) (W.formalSlopeEval_mul_sub hE₁ hE₂)
  have hint := congrArg (algebraMap O K) (W.formalInterceptEval_eq hE₁ hE₂)
  have hrel := congrArg (algebraMap O K) (W.formalThirdRootEval_relation hE₁ hE₂)
  have hwT := congrArg (algebraMap O K) (W.formalWEval_formalThirdRootEval hE₁ hE₂)
  rw [wEquationRHS_def] at hq₁ hq₂
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one,
    map_ofNat] at hq₁ hq₂ hslope hint hrel hwT
  
  
  have hA := ((W.isUnit_thirdRootDenom (hI.isTopologicallyNilpotent_of_mem (by
    simpa using W.formalSlopeEval_mem hI (k := 1) (by simpa using h₁)
      (by simpa using h₂)))).map (algebraMap O K)).ne_zero
  rw [map_add, map_add, map_add, map_mul, map_mul, map_mul, map_pow, map_pow, map_one] at hA
  
  have hxK := hne (sub_ne_zero.2 hx)
  rw [map_sub, map_mul, map_mul] at hxK
  obtain ⟨h₃, hadd⟩ := chord_point_add (W.baseChange K) hq₁ hq₂ hslope hint hrel hwT hA
    hwT0 hxK hn₁ hn₂
  exact hadd.trans (W.some_formalThirdRootEval_eq_some_formalAddEval hI h₁ h₂ h₃ hnF)
open scoped Classical in
@[simp]
theorem add_eq_formalPoint_formalAddEval_of_X_ne {I : Ideal O} (hI : IsAdic I) {t₁ t₂ : O}
    (h₁ : t₁ ∈ I) (h₂ : t₂ ∈ I) (hx : t₁ * W.formalWEval t₂ ≠ t₂ * W.formalWEval t₁) :
    W.formalPoint (K := K) hI h₁ + W.formalPoint (K := K) hI h₂ =
      W.formalPoint (K := K) hI (pow_one I ▸ W.formalAddEval_mem hI (k := 1)
        ((pow_one I).symm ▸ h₁) ((pow_one I).symm ▸ h₂)) := by
  
  have h₁0 : t₁ ≠ 0 := by rintro rfl; simp at hx
  have h₂0 : t₂ ≠ 0 := by rintro rfl; simp at hx
  have hE₁ : PowerSeries.HasEval t₁ := hI.isTopologicallyNilpotent_of_mem h₁
  have hE₂ : PowerSeries.HasEval t₂ := hI.isTopologicallyNilpotent_of_mem h₂
  
  have hF0 : W.formalAddEval t₁ t₂ ≠ 0 :=
    (W.formalAddEval_eq hE₁ hE₂).trans_ne <| W.formalInverseEval_ne_zero
      (W.hasEval_formalThirdRootEval hE₁ hE₂) (W.formalThirdRootEval_ne_zero hE₁ hE₂ hx)
  have hF : W.formalAddEval t₁ t₂ ∈ I :=
    pow_one I ▸ W.formalAddEval_mem hI (k := 1) ((pow_one I).symm ▸ h₁) ((pow_one I).symm ▸ h₂)
  have hne : ∀ {s : O}, s ≠ 0 → algebraMap O K s ≠ 0 := fun hs0 ↦ by simpa using hs0
  
  
  have hn : ∀ {s : O} (hs : s ∈ I), s ≠ 0 → (W.baseChange K).toAffine.Nonsingular
      (algebraMap O K s / algebraMap O K (W.formalWEval s))
      (-1 / algebraMap O K (W.formalWEval s)) := fun hs hs0 ↦ by
    simpa only [neg_div, one_div] using Affine.equation_iff_nonsingular.mp
      (W.equation_formalPoint (hI.isTopologicallyNilpotent_of_mem hs)
        (W.algebraMap_formalWEval_ne_zero (hI.isTopologicallyNilpotent_of_mem hs) (hne hs0)))
  rw [W.formalPoint_of_param_ne_zero hI h₁ h₁0, W.formalPoint_of_param_ne_zero hI h₂ h₂0,
    W.formalPoint_of_param_ne_zero hI _ hF0]
  
  simpa only [Affine.Point.mk, neg_div, one_div] using
    W.some_add_some_formalAddEval_of_X_ne hI h₁ h₂ hx (hn h₁ h₁0) (hn h₂ h₂0) (hn hF hF0)
open scoped Classical in
@[simp]
theorem add_eq_formalPoint_formalAddEval_of_ne_of_ne_formalInverseEval {I : Ideal O}
    (hI : IsAdic I) {t₁ t₂ : O} (h₁ : t₁ ∈ I) (h₂ : t₂ ∈ I)
    (hne : t₁ ≠ 0 → t₂ ≠ 0 → t₂ ≠ t₁)
    (hnι : t₁ ≠ 0 → t₂ ≠ 0 → t₂ ≠ W.formalInverseEval t₁) :
    W.formalPoint (K := K) hI h₁ + W.formalPoint (K := K) hI h₂ =
      W.formalPoint (K := K) hI (pow_one I ▸ W.formalAddEval_mem hI (k := 1)
        ((pow_one I).symm ▸ h₁) ((pow_one I).symm ▸ h₂)) := by
  rcases eq_or_ne t₁ 0 with rfl | h₁0
  · rw [W.formalPoint_of_param_eq_zero hI h₁ rfl, zero_add]
    congr 1
    exact (W.formalAddEval_zero_left (hI.isTopologicallyNilpotent_of_mem h₂)).symm
  rcases eq_or_ne t₂ 0 with rfl | h₂0
  · rw [W.formalPoint_of_param_eq_zero hI h₂ rfl, add_zero]
    congr 1
    exact (W.formalAddEval_zero_right (hI.isTopologicallyNilpotent_of_mem h₁)).symm
  exact W.add_eq_formalPoint_formalAddEval_of_X_ne hI h₁ h₂ fun hx ↦
    ((((W.mul_formalWEval_eq_mul_formalWEval_iff K hI h₁ h₂).mp hx).resolve_left h₁0).resolve_left
      h₂0).elim (hne h₁0 h₂0) (hnι h₁0 h₂0)
end WeierstrassCurve
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Hom
section
section
namespace WeierstrassCurve
section PointMap
variable {O : Type*} [CommRing O] [UniformSpace O] [IsUniformAddGroup O] [CompleteSpace O]
  [T2Space O] [IsTopologicalRing O] [IsLinearTopology O O]
  {S : Type*} [Field S] [Algebra O S] [FaithfulSMul O S]
  (I : Ideal O) [Fact (IsAdic I)] (E : WeierstrassCurve O) [(E.baseChange S).IsElliptic]
private noncomputable def formalPointMap (P : FormalGroupPoint E I) :
    (E.baseChange S).toAffine.Point :=
  E.formalPoint (K := S) (Fact.out : IsAdic I) P.property
private theorem formalPointMap_injective :
    Function.Injective (formalPointMap (S := S) I E) := by
  intro P Q hPQ
  have hPQ' : E.formalPoint (K := S) (Fact.out : IsAdic I) P.property =
      E.formalPoint (K := S) (Fact.out : IsAdic I) Q.property := by
    simpa only [formalPointMap] using hPQ
  have hinj := E.formalPoint_injective (K := S) (Fact.out : IsAdic I)
  have heq := hinj (a₁ := (⟨P.val, P.property⟩ : I))
    (a₂ := (⟨Q.val, Q.property⟩ : I)) hPQ'
  exact FormalGroupPoint.ext (congrArg Subtype.val heq)
private theorem formalPointMap_neg (P : FormalGroupPoint E I) :
    formalPointMap (S := S) I E (-P) = -formalPointMap (S := S) I E P := by
  simp only [formalPointMap, FormalGroupPoint.coe_neg]
  exact E.formalPoint_formalInverseEval (Fact.out : IsAdic I) P.property
open Classical in
private theorem formalPointMap_add_of_ne (P Q : FormalGroupPoint E I)
    (hne : Q ≠ P) (hnneg : Q ≠ -P) :
    formalPointMap (S := S) I E (P + Q) =
      formalPointMap (S := S) I E P + formalPointMap (S := S) I E Q := by
  exact (E.add_eq_formalPoint_formalAddEval_of_ne_of_ne_formalInverseEval
    (K := S) (Fact.out : IsAdic I) P.property Q.property
    (fun _ _ h ↦ hne (FormalGroupPoint.ext h))
    (fun _ _ h ↦ hnneg (FormalGroupPoint.ext (by simpa using h)))).symm
open Classical in
private theorem formalPointMap_add_self (P : FormalGroupPoint E I) (hself : P ≠ -P)
    (haux : ∃ U : FormalGroupPoint E I, U ≠ P ∧ U ≠ -P ∧ U ≠ -U) :
    formalPointMap (S := S) I E (P + P) =
      formalPointMap (S := S) I E P + formalPointMap (S := S) I E P := by
  obtain ⟨U, hUP, hUnP, hUnegn⟩ := haux
  have hnUP : -U ≠ P := fun h ↦ hUnP (by simpa using congrArg Neg.neg h)
  have hnUnP : -U ≠ -P := fun h ↦ hUP (neg_injective h)
  have c1 := formalPointMap_add_of_ne (S := S) I E P U hUP hUnP
  have c2 := formalPointMap_add_of_ne (S := S) I E P (-U) hnUP hnUnP
  have hne : P + -U ≠ P + U := by
    intro h
    have h' := congrArg (formalPointMap (S := S) I E) h
    rw [c1, c2] at h'
    exact hUnegn (formalPointMap_injective (S := S) I E (add_left_cancel h').symm)
  have hnneg : P + -U ≠ -(P + U) := by
    intro h
    have h' := congrArg (formalPointMap (S := S) I E) h
    rw [c2, formalPointMap_neg (S := S) I E, formalPointMap_neg (S := S) I E,
      c1, neg_add] at h'
    have h'' := add_right_cancel h'
    rw [← formalPointMap_neg (S := S) I E] at h''
    exact hself (formalPointMap_injective (S := S) I E h'')
  have c3 := formalPointMap_add_of_ne (S := S) I E (P + U) (P + -U) hne hnneg
  have hkey : (P + U) + (P + -U) = P + P := by abel
  rw [← hkey, c3, c1, c2, formalPointMap_neg (S := S) I E]
  abel
open Classical in
theorem formalPoint_add
    (haux : ∀ P : FormalGroupPoint E I, P ≠ -P →
      ∃ U : FormalGroupPoint E I, U ≠ P ∧ U ≠ -P ∧ U ≠ -U)
    (P Q : FormalGroupPoint E I) :
    E.formalPoint (K := S) (Fact.out : IsAdic I) (P + Q).property =
      E.formalPoint (K := S) (Fact.out : IsAdic I) P.property +
        E.formalPoint (K := S) (Fact.out : IsAdic I) Q.property := by
  suffices h : formalPointMap (S := S) I E (P + Q) =
      formalPointMap (S := S) I E P + formalPointMap (S := S) I E Q by
    simpa only [formalPointMap] using h
  rcases eq_or_ne P 0 with rfl | _
  · simp [formalPointMap]
  rcases eq_or_ne Q 0 with rfl | hQ0
  · simp [formalPointMap]
  rcases eq_or_ne Q (-P) with rfl | hQneg
  · rw [add_neg_cancel, formalPointMap_neg (S := S) I E]
    simp [formalPointMap]
  rcases eq_or_ne Q P with hQP | hQP
  · subst Q
    exact formalPointMap_add_self (S := S) I E P hQneg (haux P hQneg)
  · exact formalPointMap_add_of_ne (S := S) I E P Q hQP hQneg
open Classical in
noncomputable def formalPointHom
    (haux : ∀ P : FormalGroupPoint E I, P ≠ -P →
      ∃ U : FormalGroupPoint E I, U ≠ P ∧ U ≠ -P ∧ U ≠ -U) :
    FormalGroupPoint E I →+ (E.baseChange S).toAffine.Point where
  toFun := formalPointMap (S := S) I E
  map_zero' := by simp [formalPointMap]
  map_add' := formalPoint_add I E haux
open Classical in
@[simp]
theorem formalPointHom_apply
    (haux : ∀ P : FormalGroupPoint E I, P ≠ -P →
      ∃ U : FormalGroupPoint E I, U ≠ P ∧ U ≠ -P ∧ U ≠ -U)
    (P : FormalGroupPoint E I) :
    E.formalPointHom I haux P =
      E.formalPoint (K := S) (Fact.out : IsAdic I) P.property :=
  (rfl)
open Classical in
theorem formalPointHom_injective
    (haux : ∀ P : FormalGroupPoint E I, P ≠ -P →
      ∃ U : FormalGroupPoint E I, U ≠ P ∧ U ≠ -P ∧ U ≠ -U) :
    Function.Injective (E.formalPointHom (S := S) I haux) :=
  formalPointMap_injective (S := S) I E
end PointMap
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.AdicCompletion
section
section
open IsDedekindDomain WithZero
namespace WeierstrassCurve
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (v : HeightOneSpectrum R)
variable (W : WeierstrassCurve (v.adicCompletionIntegers K))
instance isIntegral_baseChange_adicCompletion :
    WeierstrassCurve.IsIntegral
      (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ))).valuationSubring
        (W.baseChange (v.adicCompletion K)) :=
  ⟨W, rfl⟩
private theorem valued_coe_isUnit {a : (v.adicCompletionIntegers K)} (ha : IsUnit a) :
    Valued.v (a : (v.adicCompletion K)) = 1 :=
  (Valuation.integer.integers
    (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ)))).isUnit_iff_valuation_eq_one.mp ha
private theorem valued_formalInverseEval {t : (v.adicCompletionIntegers K)} (ht : t ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))) :
    Valued.v (W.formalInverseEval t : (v.adicCompletion K)) = Valued.v (t : (v.adicCompletion K)) := by
  have hE : PowerSeries.HasEval t :=
    (v.isAdic_maximalIdeal_adicCompletionIntegers (K := K)).isTopologicallyNilpotent_of_mem ht
  rw [WeierstrassCurve.formalInverseEval_eq W hE]
  push_cast
  rw [Valuation.map_neg, map_mul, valued_coe_isUnit v
      (WeierstrassCurve.isUnit_formalInverseDenomInvEval W hE), mul_one]
private theorem valued_formalWEval {t : (v.adicCompletionIntegers K)} (ht : t ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))) :
    Valued.v (W.formalWEval t : (v.adicCompletion K)) = Valued.v (t : (v.adicCompletion K)) ^ 3 := by
  have hE : PowerSeries.HasEval t :=
    (v.isAdic_maximalIdeal_adicCompletionIntegers (K := K)).isTopologicallyNilpotent_of_mem ht
  rw [WeierstrassCurve.formalWEval_eq_pow_mul_formalUEval W hE]
  push_cast
  rw [map_mul, map_pow, valued_coe_isUnit v
      (WeierstrassCurve.isUnit_formalUEval W hE), mul_one]
private theorem ne_of_valued_lt {a b : (v.adicCompletionIntegers K)}
    (h : Valued.v (a : (v.adicCompletion K)) < Valued.v (b : (v.adicCompletion K))) : a ≠ b :=
  fun hab ↦ h.ne (by rw [hab])
private theorem eq_two_of_formalInverseEval_self {t : (v.adicCompletionIntegers K)} (ht : t ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))) (ht0 : t ≠ 0)
    (hfix : t = W.formalInverseEval t) :
    2 = W.a₁ * t + W.a₃ * W.formalWEval t := by
  have hE : PowerSeries.HasEval t :=
    (v.isAdic_maximalIdeal_adicCompletionIntegers (K := K)).isTopologicallyNilpotent_of_mem ht
  have h := WeierstrassCurve.formalInverseEval_mul_formalInverseDenomEval W hE
  rw [← hfix, WeierstrassCurve.formalInverseDenomEval_eq W hE] at h
  apply mul_left_cancel₀ ht0
  linear_combination h
private theorem ne_formalInverseEval_self {t : (v.adicCompletionIntegers K)} (ht : t ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))) (ht0 : t ≠ 0)
    (h2 : Valued.v (t : (v.adicCompletion K)) < Valued.v ((2 : (v.adicCompletionIntegers K)) : (v.adicCompletion K))) :
    t ≠ W.formalInverseEval t := by
  intro hfix
  have hw_le : Valued.v (W.formalWEval t : (v.adicCompletion K)) ≤ Valued.v (t : (v.adicCompletion K)) := by
    rw [valued_formalWEval v W ht]
    calc
      Valued.v (t : (v.adicCompletion K)) ^ 3 = Valued.v (t : (v.adicCompletion K)) * Valued.v (t : (v.adicCompletion K)) ^ 2 :=
        pow_succ' _ 2
      _ ≤ Valued.v (t : (v.adicCompletion K)) * 1 :=
        mul_le_mul' le_rfl (pow_le_one' t.property 2)
      _ = Valued.v (t : (v.adicCompletion K)) := mul_one _
  have hcoe := congrArg (fun a : (v.adicCompletionIntegers K) ↦ (a : (v.adicCompletion K)))
    (eq_two_of_formalInverseEval_self v W ht ht0 hfix)
  push_cast at hcoe
  have hval : Valued.v ((2 : (v.adicCompletionIntegers K)) : (v.adicCompletion K)) ≤ Valued.v (t : (v.adicCompletion K)) := by
    rw [hcoe]
    refine (Valued.v.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_mul' W.a₁.property le_rfl).trans_eq (one_mul _)
    · rw [map_mul]
      exact (mul_le_mul' W.a₃.property hw_le).trans_eq (one_mul _)
  exact (not_le_of_gt h2) hval
private theorem exists_aux_param_of_a₁_ne_zero {t : (v.adicCompletionIntegers K)} (ht : t ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))) (ht0 : t ≠ 0)
    (htwo' : ((2 : (v.adicCompletionIntegers K)) : (v.adicCompletion K)) = 0) (ha₁ : (W.a₁ : (v.adicCompletion K)) ≠ 0) :
    ∃ s : (v.adicCompletionIntegers K), s ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) ∧ s ≠ 0 ∧ s ≠ t ∧ s ≠ W.formalInverseEval t ∧
      s ≠ W.formalInverseEval s := by
  have ha₁O : W.a₁ ≠ 0 := fun h ↦ ha₁ (by simp [h])
  obtain ⟨s, hsm, hs0, hst, hsa₁, hsone⟩ :=
    v.exists_ne_zero_mem_maximalIdeal_valued_lt ht0 ha₁O
  refine ⟨s, hsm, hs0, ne_of_valued_lt v hst,
    ne_of_valued_lt v (valued_formalInverseEval v W ht ▸ hst), ?_⟩
  intro hfix
  have hcoe := congrArg (fun a : (v.adicCompletionIntegers K) ↦ (a : (v.adicCompletion K)))
    (eq_two_of_formalInverseEval_self v W hsm hs0 hfix)
  push_cast at hcoe
  rw [htwo'] at hcoe
  have hsval0 : Valued.v (s : (v.adicCompletion K)) ≠ 0 := by
    exact (_root_.map_eq_zero (Valued.v :
      Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ)))).not.mpr
        (fun h ↦ hs0 (ZeroMemClass.coe_eq_zero.mp h))
  have hsq : Valued.v (s : (v.adicCompletion K)) ^ 2 < Valued.v (W.a₁ : (v.adicCompletion K)) :=
    (pow_lt_self_of_lt_one₀ (pos_iff_ne_zero.mpr hsval0) hsone one_lt_two).trans hsa₁
  have hw_le : Valued.v (W.a₃ * W.formalWEval s : (v.adicCompletion K)) ≤
      Valued.v (s : (v.adicCompletion K)) ^ 3 := by
    rw [map_mul, valued_formalWEval v W hsm]
    exact (mul_le_mul' W.a₃.property le_rfl).trans_eq (one_mul _)
  have hval : Valued.v (W.a₃ * W.formalWEval s : (v.adicCompletion K)) <
      Valued.v (W.a₁ * s : (v.adicCompletion K)) := hw_le.trans_lt (by
    rw [map_mul, pow_succ]
    exact mul_lt_mul_of_pos_right hsq (pos_iff_ne_zero.mpr hsval0))
  have heq : (W.a₁ * s : (v.adicCompletion K)) = -(W.a₃ * W.formalWEval s : (v.adicCompletion K)) :=
    eq_neg_of_add_eq_zero_left hcoe.symm
  exact hval.ne (by rw [heq, Valuation.map_neg])
private theorem exists_aux_param [(W.baseChange (v.adicCompletion K)).IsElliptic] {t : (v.adicCompletionIntegers K)}
    (ht : t ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))) (ht0 : t ≠ 0) :
    ∃ s : (v.adicCompletionIntegers K), s ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) ∧ s ≠ 0 ∧ s ≠ t ∧ s ≠ W.formalInverseEval t ∧
      s ≠ W.formalInverseEval s := by
  by_cases htwo : (2 : (v.adicCompletion K)) = 0
  
  
  · 
    
    have htwo' : ((2 : (v.adicCompletionIntegers K)) : (v.adicCompletion K)) = 0 := htwo
    have ha₁a₃ : (W.a₁ : (v.adicCompletion K)) ≠ 0 ∨ (W.a₃ : (v.adicCompletion K)) ≠ 0 := by
      
      
      simpa only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃,
        Algebra.algebraMap_ofSubsemiring_apply]
        using (W.baseChange (v.adicCompletion K)).a₁_ne_zero_or_a₃_ne_zero_of_Δ_ne_zero_of_two_eq_zero
          (W.baseChange (v.adicCompletion K)).isUnit_Δ.ne_zero htwo
    by_cases ha₁ : (W.a₁ : (v.adicCompletion K)) = 0
    · have ha₃ := ha₁a₃.resolve_left (fun h ↦ h ha₁)
      have ha₃O : W.a₃ ≠ 0 := fun h ↦ ha₃ (by simp [h])
      obtain ⟨s, hsm, hs0, hst, _, _⟩ :=
        v.exists_ne_zero_mem_maximalIdeal_valued_lt ht0 ha₃O
      refine ⟨s, hsm, hs0, ne_of_valued_lt v hst,
        ne_of_valued_lt v (valued_formalInverseEval v W ht ▸ hst), ?_⟩
      intro hfix
      have hcoe := congrArg (fun a : (v.adicCompletionIntegers K) ↦ (a : (v.adicCompletion K)))
        (eq_two_of_formalInverseEval_self v W hsm hs0 hfix)
      push_cast at hcoe
      rw [htwo', ha₁, zero_mul, zero_add] at hcoe
      have hw0 : (W.formalWEval s : (v.adicCompletion K)) ≠ 0 :=
        W.algebraMap_formalWEval_ne_zero
          ((Fact.out : IsAdic (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))).isTopologicallyNilpotent_of_mem hsm)
          ((FaithfulSMul.algebraMap_injective (v.adicCompletionIntegers K) (v.adicCompletion K)).ne hs0)
      exact (mul_ne_zero ha₃ hw0) hcoe.symm
    · exact exists_aux_param_of_a₁_ne_zero v W ht ht0 htwo' ha₁
  · 
    have htwoO : (2 : (v.adicCompletionIntegers K)) ≠ 0 := fun h ↦ htwo (congrArg (fun a : (v.adicCompletionIntegers K) ↦ (a : (v.adicCompletion K))) h)
    obtain ⟨s, hsm, hs0, hst, hs2, _⟩ :=
      v.exists_ne_zero_mem_maximalIdeal_valued_lt ht0 htwoO
    refine ⟨s, hsm, hs0, ne_of_valued_lt v hst,
      ne_of_valued_lt v (valued_formalInverseEval v W ht ▸ hst),
      ne_formalInverseEval_self v W hsm hs0 hs2⟩
private theorem exists_aux_point [(W.baseChange (v.adicCompletion K)).IsElliptic]
    {P : FormalGroupPoint W (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))} (hP0 : P ≠ 0) :
    ∃ U : FormalGroupPoint W (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)), U ≠ 0 ∧ U ≠ P ∧ U ≠ -P ∧ -U ≠ P ∧
      -U ≠ -P ∧ U ≠ -U := by
  have hPval0 : P.val ≠ 0 := fun h ↦ hP0 (FormalGroupPoint.ext (by simpa using h))
  obtain ⟨u, hu, hu0, huP, huInvP, huInv⟩ := exists_aux_param v W P.property hPval0
  let U : FormalGroupPoint W (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := ⟨u, hu⟩
  refine ⟨U, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h ↦ hu0 (congrArg FormalGroupPoint.val h)
  · exact fun h ↦ huP (congrArg FormalGroupPoint.val h)
  · exact fun h ↦ huInvP (by simpa [U] using congrArg FormalGroupPoint.val h)
  · intro h
    apply huInvP
    simpa [U] using congrArg FormalGroupPoint.val (congrArg Neg.neg h)
  · intro h
    apply huP
    simpa [U] using congrArg FormalGroupPoint.val (neg_injective h)
  · exact fun h ↦ huInv (by simpa [U] using congrArg FormalGroupPoint.val h)
section AdicCompletion
variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
  (u : HeightOneSpectrum A)
variable (C : WeierstrassCurve (u.adicCompletionIntegers F))
  [(C.baseChange (u.adicCompletion F)).IsElliptic]
private theorem exists_aux_point_simple
    {P : FormalGroupPoint C (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F))}
    (hPneg : P ≠ -P) :
    ∃ U : FormalGroupPoint C (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F)),
      U ≠ P ∧ U ≠ -P ∧ U ≠ -U := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact hPneg (by simp)
  obtain ⟨U, _, hUP, hUnP, _, _, hUnegn⟩ := exists_aux_point u C hP0
  exact ⟨U, hUP, hUnP, hUnegn⟩
open Classical in
noncomputable def formalPointHomAdicCompletion :
    FormalGroupPoint C (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F)) →+
      (C.baseChange (u.adicCompletion F)).toAffine.Point :=
  C.formalPointHom (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F))
    (fun P hP ↦ exists_aux_point_simple u C (P := P) hP)
open Classical in
@[simp]
theorem formalPointHomAdicCompletion_apply
    (P : FormalGroupPoint C (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F))) :
    C.formalPointHomAdicCompletion u P =
      C.formalPoint (K := u.adicCompletion F)
        (u.isAdic_maximalIdeal_adicCompletionIntegers (K := F)) P.property :=
  formalPointHom_apply (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F)) C
    (fun P hP ↦ exists_aux_point_simple u C (P := P) hP) P
open Classical in
theorem formalPointHomAdicCompletion_injective :
    Function.Injective (C.formalPointHomAdicCompletion u) :=
  formalPointHom_injective (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F)) C
    (fun P hP ↦ exists_aux_point_simple u C (P := P) hP)
end AdicCompletion
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Range
section
namespace WeierstrassCurve
section AdicCompletion
open IsDedekindDomain
variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
  (u : HeightOneSpectrum A)
variable (C : WeierstrassCurve (u.adicCompletionIntegers F))
  [(C.baseChange (u.adicCompletion F)).IsElliptic]
open scoped Classical in
theorem valuation_xCoord_formalPoint_mul_sq {t : (u.adicCompletionIntegers F)} (ht : t ∈ (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F))) (ht0 : t ≠ 0) :
    Valued.v ((C.formalPoint (K := (u.adicCompletion F))
      (u.isAdic_maximalIdeal_adicCompletionIntegers (K := F)) ht).xCoord) *
        Valued.v (t : (u.adicCompletion F)) ^ 2 = 1 := by
  have hkey := congrArg (Valued.v (R := (u.adicCompletion F))) (C.xCoord_formalPoint_mul_eq_one (K := (u.adicCompletion F))
    (u.isAdic_maximalIdeal_adicCompletionIntegers (K := F)) ht ht0)
  have hU : Valued.v ((C.formalUEval t : (u.adicCompletionIntegers F)) : (u.adicCompletion F)) = 1 :=
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp
      (C.isUnit_formalUEval
        (u.isAdic_maximalIdeal_adicCompletionIntegers.isTopologicallyNilpotent_of_mem ht))
  rw [Algebra.algebraMap_ofSubsemiring_apply] at hkey
  push_cast [map_mul, map_pow, map_one] at hkey
  rwa [hU, mul_one] at hkey
open scoped Classical in
theorem one_lt_valuation_xCoord_formalPoint {t : (u.adicCompletionIntegers F)} (ht : t ∈ (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F))) (ht0 : t ≠ 0) :
    1 < Valued.v ((C.formalPoint (K := (u.adicCompletion F))
      (u.isAdic_maximalIdeal_adicCompletionIntegers (K := F)) ht).xCoord) := by
  have hkey := C.valuation_xCoord_formalPoint_mul_sq u ht ht0
  have hsmall : Valued.v (t : (u.adicCompletion F)) ^ 2 < 1 :=
    pow_lt_one₀ zero_le ((Valuation.mem_maximalIdeal_iff _ Valued.v).mp ht) two_ne_zero
  by_contra hle
  push Not at hle
  exact (hkey ▸ mul_le_of_le_one_left' hle).not_gt hsmall
open scoped Classical in
theorem exists_formalPoint_eq_of_one_lt_valuation_xCoord
    {P : (C.baseChange (u.adicCompletion F)).toAffine.Point} (hP : 1 < Valued.v (Affine.Point.xCoord P)) :
    ∃ t : (u.adicCompletionIntegers F), ∃ ht : t ∈ (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F)), C.formalPoint (K := (u.adicCompletion F))
      (u.isAdic_maximalIdeal_adicCompletionIntegers (K := F)) ht = P := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hP
  obtain ⟨x, y, hns, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hP0
  rw [Affine.Point.xCoord_some] at hP
  
  
  
  have : WeierstrassCurve.IsIntegral (Valued.v : Valuation (u.adicCompletion F) (WithZero
    (Multiplicative ℤ))).valuationSubring (C.baseChange (u.adicCompletion F)) := ⟨C, rfl⟩
  have hlt : Valued.v x < Valued.v y := Affine.valuation_x_lt_valuation_y Valued.v hns.left hP
  have hy1 : (1 : WithZero (Multiplicative ℤ)) < Valued.v y := hP.trans hlt
  have hyv0 : (0 : WithZero (Multiplicative ℤ)) < Valued.v y := zero_lt_one.trans hy1
  have htv : Valued.v (-(x / y)) < 1 := by
    rw [Valuation.map_neg, map_div₀]
    exact (div_lt_one₀ hyv0).mpr hlt
  have hsv : Valued.v (-y⁻¹) < 1 := by
    rw [Valuation.map_neg, map_inv₀]
    exact (inv_lt_one₀ hyv0).mpr hy1
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy1
  obtain ⟨t, htm, hct⟩ : ∃ t : (u.adicCompletionIntegers F), t ∈ (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F)) ∧ algebraMap (u.adicCompletionIntegers F) (u.adicCompletion F) t = -(x / y) :=
    ⟨⟨-(x / y), (HeightOneSpectrum.mem_adicCompletionIntegers A F u).mpr htv.le⟩,
      (Valuation.mem_maximalIdeal_iff _ Valued.v).mpr htv,
      Algebra.algebraMap_ofSubsemiring_apply _ _⟩
  obtain ⟨s, hsm, hcs⟩ : ∃ s : (u.adicCompletionIntegers F), s ∈ (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F)) ∧ algebraMap (u.adicCompletionIntegers F) (u.adicCompletion F) s = -y⁻¹ :=
    ⟨⟨-y⁻¹, (HeightOneSpectrum.mem_adicCompletionIntegers A F u).mpr hsv.le⟩,
      (Valuation.mem_maximalIdeal_iff _ Valued.v).mpr hsv,
      Algebra.algebraMap_ofSubsemiring_apply _ _⟩
  refine ⟨t, htm, C.formalPoint_eq_some (K := (u.adicCompletion F)) _ htm hsm hns ?_ ?_⟩
  · rw [hct]
    field_simp
  · rw [hcs]
    field_simp
open scoped Classical in
@[simp]
theorem range_formalPointHomAdicCompletion :
    Set.range (C.formalPointHomAdicCompletion u) =
      {P | P = 0 ∨ 1 < Valued.v (Affine.Point.xCoord P)} := by
  ext P
  constructor
  · rintro ⟨Q, rfl⟩
    rw [formalPointHomAdicCompletion_apply]
    rcases eq_or_ne Q.val 0 with h | h
    · exact Or.inl (C.formalPoint_of_param_eq_zero _ Q.property h)
    · exact Or.inr (C.one_lt_valuation_xCoord_formalPoint u Q.property h)
  · rintro (rfl | hP)
    · exact ⟨0, map_zero _⟩
    · obtain ⟨t, ht, hteq⟩ := C.exists_formalPoint_eq_of_one_lt_valuation_xCoord u hP
      exact ⟨⟨t, ht⟩, by rw [formalPointHomAdicCompletion_apply]; exact hteq⟩
end AdicCompletion
end WeierstrassCurve
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.KerReduction
section
namespace WeierstrassCurve
open IsDedekindDomain IsLocalRing
variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
  (u : HeightOneSpectrum A)
private local instance : HenselianLocalRing (Valuation.valuationSubring (Valued.v : Valuation (u.adicCompletion F) (WithZero (Multiplicative ℤ)))) := inferInstanceAs (HenselianLocalRing (u.adicCompletionIntegers F))
variable (C : WeierstrassCurve (u.adicCompletionIntegers F))
variable [(C.baseChange (u.adicCompletion F)).IsElliptic]
open scoped Classical in
noncomputable def kerReduction : AddSubgroup (C.baseChange (u.adicCompletion F)).toAffine.Point :=
  (C.formalPointHomAdicCompletion u).range.copy
    {P | Affine.Point.reduction Valued.v P = ⟦![0, 1, 0]⟧} <| by
      ext P
      rw [Set.mem_ofPred_eq, Affine.Point.reduction_eq_zero_iff, AddMonoidHom.coe_range,
        range_formalPointHomAdicCompletion, Set.mem_ofPred_eq]
open scoped Classical in
@[simp]
theorem mem_kerReduction_iff {P : (C.baseChange (u.adicCompletion F)).toAffine.Point} :
    P ∈ C.kerReduction u ↔ Affine.Point.reduction Valued.v P = ⟦![0, 1, 0]⟧ :=
  Iff.rfl
open scoped Classical in
theorem range_formalPointHomAdicCompletion_eq_kerReduction :
    (C.formalPointHomAdicCompletion u).range = C.kerReduction u :=
  (AddSubgroup.copy_eq _ _ _).symm
open scoped Classical in
theorem index_kerReduction :
    (C.kerReduction u).index =
      Nat.card ((integralModel (Valuation.valuationSubring (Valued.v : Valuation (u.adicCompletion F) (WithZero (Multiplicative ℤ)))) (C.baseChange (u.adicCompletion F))).map (residue (Valuation.valuationSubring (Valued.v : Valuation (u.adicCompletion F) (WithZero (Multiplicative ℤ)))))).toAffine.Point *
        ((C.baseChange (u.adicCompletion F)).toAffine.nonsingularReduction Valued.v).index := by
  have : IsIntegral (u.adicCompletionIntegers F) (C.baseChange (u.adicCompletion F)) := ⟨C, rfl⟩
  let W := (C.baseChange (u.adicCompletion F)).toAffine
  have hle : C.kerReduction u ≤ W.nonsingularReduction Valued.v := by
    intro P hP
    rw [Affine.mem_nonsingularReduction_iff, C.mem_kerReduction_iff u |>.mp hP,
      Projective.nonsingularLift_iff]
    exact Projective.nonsingular_zero
  have hker : (C.kerReduction u).addSubgroupOf (W.nonsingularReduction Valued.v) =
      (W.nonsingularReductionHom Valued.v).ker := by
    ext P
    rw [AddSubgroup.mem_addSubgroupOf, Affine.mem_ker_nonsingularReductionHom_iff,
      C.mem_kerReduction_iff u, Affine.Point.reduction_eq_zero_iff]
  rw [← AddSubgroup.relIndex_mul_index hle, AddSubgroup.relIndex, hker,
    AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr
      (Affine.nonsingularReductionHom_surjective Valued.v), AddSubgroup.card_top]
end WeierstrassCurve
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Torsion.Free
section
namespace WeierstrassCurve
namespace FormalGroupPoint
variable {O : Type*} [CommRing O] [UniformSpace O] [IsUniformAddGroup O] [CompleteSpace O]
  [T2Space O] [IsTopologicalRing O] [IsLinearTopology O O]
  {W : WeierstrassCurve O} {I : Ideal O} [Fact (IsAdic I)]
private theorem eval₂_eq_aeval (P : FormalGroupPoint W I) :
    PowerSeries.eval₂ (RingHom.id O) (P : O) = PowerSeries.aeval (R := O) P.hasEval := by
  rw [PowerSeries.coe_aeval, Algebra.algebraMap_self]
open MvPowerSeries.WithPiTopology in
@[simp]
theorem coe_nsmul (n : ℕ) (P : FormalGroupPoint W I) :
    ((n • P : FormalGroupPoint W I) : O) =
      PowerSeries.eval₂ (RingHom.id O) (P : O) ((formalGroup W).nsmulSeries n) := by
  have hI : IsAdic I := Fact.out
  rw [eval₂_eq_aeval]
  induction n with
  | zero => simp
  | succ n ih =>
    set a : Fin 2 → PowerSeries O := ![(formalGroup W).nsmulSeries n, PowerSeries.X]
    have ha : MvPowerSeries.HasSubst a := (formalGroup W).hasSubst_nsmulSeries_X n
    
    have hval : (fun s ↦ PowerSeries.aeval P.hasEval (a s)) = ![((n • P : FormalGroupPoint W I) :
        O), (P : O)] := by
      funext s
      fin_cases s
      · exact ih.symm
      · exact PowerSeries.aeval_X P.hasEval
    have hb : MvPowerSeries.HasEval fun s ↦ PowerSeries.aeval P.hasEval (a s) := by
      rw [hval]
      exact MvPowerSeries.hasEval_of_mem hI fun s ↦ by
        fin_cases s
        · exact (n • P).property
        · exact P.property
    rw [succ_nsmul, coe_add, (formalGroup W).nsmulSeries_succ, formalGroup_toPowerSeries,
      MvPowerSeries.aeval_subst ha (PowerSeries.continuous_aeval P.hasEval) hb,
      MvPowerSeries.aeval_rename _ hb (b := Sum.elim (fun _ ↦ ((n • P : FormalGroupPoint W I) :
        O)) fun _ ↦ (P : O)) (by rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> simp [a, ih, PowerSeries.aeval_X]),
      Algebra.algebraMap_self,
      formalAddEval_def]
end FormalGroupPoint
open IsDedekindDomain
variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
  (u : HeightOneSpectrum A)
variable (C : WeierstrassCurve (u.adicCompletionIntegers F))
  [(C.baseChange (u.adicCompletion F)).IsElliptic]
end WeierstrassCurve
end

-- TauCeti.RingTheory.PowerSeries.Rescale
section
namespace PowerSeries
theorem exists_rescale_eq_C_mul {R : Type*} [CommSemiring R] {f : R⟦X⟧}
    (hf : constantCoeff f = 0) {c : R} (hc : coeff 1 f ∣ c) :
    ∃ g : R⟦X⟧, constantCoeff g = 0 ∧ coeff 1 g = 1 ∧
      rescale c f = C (coeff 1 f * c) * g := by
  obtain ⟨d, hd⟩ := hc
  refine ⟨mk fun i ↦ if i = 0 then 0 else if i = 1 then 1 else coeff i f * d * c ^ (i - 2),
    by simp [← coeff_zero_eq_constantCoeff_apply], by simp, ?_⟩
  ext i
  rw [coeff_rescale, coeff_C_mul, coeff_mk]
  rcases i with _ | _ | i
  · simp [hf]
  · simp [mul_comm]
  · simp only [show i + 1 + 1 ≠ 0 by omega, show i + 1 + 1 ≠ 1 by omega, ↓reduceIte,
      show i + 1 + 1 - 2 = i by omega, hd]
    ring
end PowerSeries
end

-- TauCeti.RingTheory.PowerSeries.InverseFunction
section
namespace PowerSeries
variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
  [CompleteSpace R] [T2Space R] [IsTopologicalRing R] [IsLinearTopology R R]
  {I : Ideal R} [Fact (IsAdic I)] {f : R⟦X⟧}
omit [IsLinearTopology R R] in
theorem bijOn_eval₂_of_isUnit (hf : constantCoeff f = 0) (ha : IsUnit (coeff 1 f)) :
    Set.BijOn (fun x ↦ eval₂ (RingHom.id R) x f) (I : Set R) I := by
  let g := f.substInvOfIsUnit ha
  have hg : constantCoeff g = 0 := constantCoeff_substInvOfIsUnit _ _
  have hI : IsAdic I := Fact.out
  have := IsLinearTopology.mk_of_hasBasis _ hI.hasBasis_nhds_zero
  have hmem {x : R} (hx : x ∈ I) {p : R⟦X⟧} (hp : constantCoeff p = 0) :
      eval₂ (RingHom.id R) x p ∈ I := by
    simpa only [coe_aeval, Algebra.algebraMap_self] using
      aeval_mem_of_constantCoeff_eq_zero (hI.isTopologicallyNilpotent_of_mem hx) hp hx
  have hinv {x : R} (hx : x ∈ I) {p q : R⟦X⟧} (hp : constantCoeff p = 0)
      (hpq : subst p q = X) :
      eval₂ (RingHom.id R) (eval₂ (RingHom.id R) x p) q = x := by
    have h := congrArg (aeval (R := R) (hI.isTopologicallyNilpotent_of_mem hx)) hpq
    rw [aeval_subst (HasSubst.of_constantCoeff_zero hp) (continuous_aeval _)
      (isTopologicallyNilpotent_aeval_of_constantCoeff_eq_zero
        (hI.isTopologicallyNilpotent_of_mem hx) hp), aeval_X] at h
    simpa only [coe_aeval, Algebra.algebraMap_self] using h
  refine ⟨fun x hx ↦ hmem hx hf, ?_, ?_⟩
  · intro x hx y hy hxy
    dsimp only at hxy
    have hx' := hinv hx hf (subst_substInvOfIsUnit_left f hf ha)
    have hy' := hinv hy hf (subst_substInvOfIsUnit_left f hf ha)
    rw [hxy] at hx'
    exact hx'.symm.trans hy'
  · intro y hy
    exact ⟨eval₂ (RingHom.id R) y g, hmem hy hg,
      hinv hy hg (subst_substInvOfIsUnit_right f hf ha)⟩
omit [IsLinearTopology R R] in
theorem bijOn_eval₂_span_singleton_mul (hf : constantCoeff f = 0)
    {c : R} (hc : coeff 1 f ∣ c) (hac : IsRegular (coeff 1 f * c)) :
    Set.BijOn (fun x ↦ eval₂ (RingHom.id R) x f)
      (↑(Ideal.span {c} * I) : Set R) (↑(Ideal.span {coeff 1 f * c} * I) : Set R) := by
  have hI : IsAdic I := Fact.out
  have := IsLinearTopology.mk_of_hasBasis _ hI.hasBasis_nhds_zero
  obtain ⟨g, hg0, hg1, hfg⟩ := exists_rescale_eq_C_mul hf hc
  have hg := bijOn_eval₂_of_isUnit (I := I) hg0 (hg1 ▸ isUnit_one)
  have heval {s : R} (hs : s ∈ I) :
      eval₂ (RingHom.id R) (c * s) f =
        (coeff 1 f * c) * eval₂ (RingHom.id R) s g := by
    have hcs := hI.isTopologicallyNilpotent_of_mem (I.mul_mem_left c hs)
    have h := aeval_rescale (hI.isTopologicallyNilpotent_of_mem hs) c hcs f
    rw [hfg, map_mul, aeval_C] at h
    simpa only [coe_aeval, Algebra.algebraMap_self, smul_eq_mul, RingHom.id_apply] using h.symm
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := Ideal.mem_span_singleton_mul.mp hx
    dsimp only
    rw [heval hs]
    exact Ideal.mem_span_singleton_mul.mpr ⟨_, hg.mapsTo hs, rfl⟩
  · intro x hx y hy hxy
    obtain ⟨s, hs, rfl⟩ := Ideal.mem_span_singleton_mul.mp hx
    obtain ⟨t, ht, rfl⟩ := Ideal.mem_span_singleton_mul.mp hy
    dsimp only at hxy
    rw [heval hs, heval ht] at hxy
    rw [hg.injOn hs ht (hac.left hxy)]
  · intro y hy
    obtain ⟨t, ht, rfl⟩ := Ideal.mem_span_singleton_mul.mp hy
    obtain ⟨s, hs, hst⟩ := hg.surjOn ht
    exact ⟨c * s, Ideal.mem_span_singleton_mul.mpr ⟨s, hs, rfl⟩,
      by simpa only [heval hs] using congrArg (fun z ↦ (coeff 1 f * c) * z) hst⟩
section DiscreteValuationRing
variable [IsDomain R] [IsDiscreteValuationRing R]
  [Fact (IsAdic (IsLocalRing.maximalIdeal R))]
omit [IsLinearTopology R R] [T2Space R] in
theorem bijOn_eval₂_maximalIdeal_pow (hf : constantCoeff f = 0) {e k : ℕ}
    (ha : Ideal.span {coeff 1 f} = IsLocalRing.maximalIdeal R ^ e) (hek : e < k) :
    Set.BijOn (fun x ↦ eval₂ (RingHom.id R) x f)
      (↑(IsLocalRing.maximalIdeal R ^ k) : Set R)
      (↑(IsLocalRing.maximalIdeal R ^ (k + e)) : Set R) := by
  have hI : IsAdic (IsLocalRing.maximalIdeal R) := Fact.out
  have := IsLinearTopology.mk_of_hasBasis _ hI.hasBasis_nhds_zero
  have := (IsAdic.isHausdorff_iff hI).mp inferInstance
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hpow (j : ℕ) : IsLocalRing.maximalIdeal R ^ j = Ideal.span {ϖ ^ j} := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hac : coeff 1 f ∣ ϖ ^ (k - 1) := by
    rw [← Ideal.span_singleton_le_span_singleton, ha, hpow]
    exact Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow ϖ (by omega))
  have hk : IsLocalRing.maximalIdeal R ^ k =
      Ideal.span {ϖ ^ (k - 1)} * IsLocalRing.maximalIdeal R := by
    rw [← hpow, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hke : IsLocalRing.maximalIdeal R ^ (k + e) =
      Ideal.span {coeff 1 f * ϖ ^ (k - 1)} * IsLocalRing.maximalIdeal R := by
    rw [← Ideal.span_singleton_mul_span_singleton, ha, ← hpow, mul_assoc, ← pow_succ,
      ← pow_add]
    congr 1
    omega
  have hne : coeff 1 f * ϖ ^ (k - 1) ≠ 0 := by
    intro h
    rw [h, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.bot_mul] at hke
    exact pow_ne_zero _
      (IsDiscreteValuationRing.not_a_field R) hke
  rw [hk, hke]
  exact bijOn_eval₂_span_singleton_mul hf hac (.of_ne_zero hne)
end DiscreteValuationRing
end PowerSeries
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Filtration
section
open _root_.IsLocalRing PowerSeries
namespace WeierstrassCurve.FormalGroupPoint
variable {O : Type*} [CommRing O] [UniformSpace O] [IsUniformAddGroup O] [CompleteSpace O]
  [T2Space O] [IsTopologicalRing O] [IsLinearTopology O O]
section Filtration
variable (W : WeierstrassCurve O) (I : Ideal O) [Fact (IsAdic I)]
def filtration (k : ℕ) : AddSubgroup (FormalGroupPoint W I) where
  carrier := {P | (P : O) ∈ I ^ k}
  zero_mem' := by simp
  add_mem' {P Q} hP hQ := by
    simpa using W.formalAddEval_mem (Fact.out : IsAdic I) hP hQ
  neg_mem' {P} hP := by
    simpa using W.formalInverseEval_mem P.hasEval hP
variable {W I}
@[simp]
theorem mem_filtration {k : ℕ} {P : FormalGroupPoint W I} :
    P ∈ filtration W I k ↔ (P : O) ∈ I ^ k := Iff.rfl
@[simp]
theorem filtration_zero : filtration W I 0 = ⊤ := by
  ext P
  simp
@[simp]
theorem filtration_one : filtration W I 1 = ⊤ := by
  ext P
  simpa using P.property
theorem filtration_antitone : Antitone (filtration W I) :=
  fun _ _ hjk _ hP ↦ Ideal.pow_le_pow_right hjk hP
private noncomputable def gradedHom {k : ℕ} (hk : k ≠ 0) :
    filtration W I k →+ (I ^ k).toAddSubgroup ⧸
      (I ^ (k + 1)).toAddSubgroup.addSubgroupOf (I ^ k).toAddSubgroup where
  toFun P := QuotientAddGroup.mk ⟨((P : FormalGroupPoint W I) : O), P.2⟩
  map_zero' := by simp [coe_zero, AddSubgroup.mem_addSubgroupOf]
  map_add' P Q := by
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    have h := W.formalAddEval_sub_add_mem (Fact.out : IsAdic I) P.2 Q.2
    have hle : I ^ (2 * k) ≤ I ^ (k + 1) := Ideal.pow_le_pow_right (by omega)
    simpa [neg_add_eq_sub] using neg_mem (hle h)
private theorem gradedHom_surjective {k : ℕ} (hk : k ≠ 0) :
    Function.Surjective (gradedHom (W := W) (I := I) hk) := by
  intro x
  obtain ⟨⟨t, ht⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨⟨⟨t, Ideal.pow_le_self hk ht⟩, ht⟩, rfl⟩
private theorem ker_gradedHom {k : ℕ} (hk : k ≠ 0) :
    (gradedHom (W := W) (I := I) hk).ker =
      (filtration W I (k + 1)).addSubgroupOf (filtration W I k) := by
  ext P
  simp [gradedHom, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
theorem relIndex_filtration_succ {k : ℕ} (hk : k ≠ 0) :
    (filtration W I (k + 1)).relIndex (filtration W I k) =
      (I ^ (k + 1)).toAddSubgroup.relIndex (I ^ k).toAddSubgroup := by
  rw [AddSubgroup.relIndex, ← ker_gradedHom (W := W) hk, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.mpr (gradedHom_surjective hk), AddSubgroup.card_top,
    AddSubgroup.relIndex, AddSubgroup.index]
theorem relIndex_filtration {j k : ℕ} (hj : j ≠ 0) (hjk : j ≤ k) :
    (filtration W I k).relIndex (filtration W I j) =
      (I ^ k).toAddSubgroup.relIndex (I ^ j).toAddSubgroup := by
  induction k, hjk using Nat.le_induction with
  | base => simp [AddSubgroup.relIndex_self]
  | succ k hjk ih =>
    rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ (filtration_antitone (Nat.le_succ k))
      (filtration_antitone hjk), relIndex_filtration_succ (by omega), ih,
      AddSubgroup.relIndex_mul_relIndex _ _ _ (Ideal.pow_le_pow_right (Nat.le_succ k))
        (Ideal.pow_le_pow_right hjk)]
end Filtration
section NSMul
variable [IsDomain O] [IsDiscreteValuationRing O] {W : WeierstrassCurve O}
  [Fact (IsAdic (maximalIdeal O))]
theorem map_nsmul_filtration {n e k : ℕ} (hn : Ideal.span {(n : O)} = maximalIdeal O ^ e)
    (hek : e < k) :
    (filtration W (maximalIdeal O) k).map (nsmulAddMonoidHom n) =
      filtration W (maximalIdeal O) (k + e) := by
  have h := bijOn_eval₂_maximalIdeal_pow ((formalGroup W).constantCoeff_nsmulSeries n)
    (by simpa using hn) hek
  ext Q
  constructor
  · rintro ⟨P, hP, rfl⟩
    simpa only [mem_filtration, nsmulAddMonoidHom_apply, coe_nsmul, SetLike.mem_coe]
      using h.mapsTo hP
  · intro hQ
    obtain ⟨t, ht, htQ⟩ := h.surjOn hQ
    let P : FormalGroupPoint W (maximalIdeal O) :=
      ⟨t, Ideal.pow_le_self (by omega) ht⟩
    exact ⟨P, ht, FormalGroupPoint.ext (by simpa only [nsmulAddMonoidHom_apply,
      coe_nsmul] using htQ)⟩
theorem nsmul_filtration_injective {n e k : ℕ} (hn : Ideal.span {(n : O)} = maximalIdeal O ^ e)
    (hek : e < k) :
    Function.Injective (fun P : filtration W (maximalIdeal O) k ↦ n • P) := by
  have h := bijOn_eval₂_maximalIdeal_pow ((formalGroup W).constantCoeff_nsmulSeries n)
    (by simpa using hn) hek
  intro P Q hPQ
  have hcoords := congrArg
    (fun T : filtration W (maximalIdeal O) k ↦ ((T : FormalGroupPoint W (maximalIdeal O)) : O)) hPQ
  simp only [AddSubgroup.coe_nsmul, coe_nsmul] at hcoords
  exact Subtype.ext (FormalGroupPoint.ext (h.injOn P.property Q.property hcoords))
end NSMul
end WeierstrassCurve.FormalGroupPoint
end

theorem AddEquiv.injective_nsmul_iff {M N : Type*} [AddMonoid M] [AddMonoid N]
    (e : M ≃+ N) (n : ℕ) :
    Function.Injective (fun x : M ↦ n • x) ↔ Function.Injective (fun y : N ↦ n • y) := by
  constructor
  · intro h x y he
    apply e.symm.injective
    apply h
    simpa using congrArg e.symm he
  · intro h x y he
    apply e.injective
    apply h
    simpa using congrArg e he

-- TauCeti.Algebra.Group.Equiv.Pow
section
section
namespace MulEquiv
end MulEquiv
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Depth
section
open IsDedekindDomain WithZero
namespace WeierstrassCurve
variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
  (u : HeightOneSpectrum A)
variable (C : WeierstrassCurve (u.adicCompletionIntegers F))
  [(C.baseChange (u.adicCompletion F)).IsElliptic]
open scoped Classical in
noncomputable def formalPointFiltration (k : ℕ) : AddSubgroup (C.baseChange (u.adicCompletion F)).toAffine.Point :=
  (FormalGroupPoint.filtration C (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F)) k).map (C.formalPointHomAdicCompletion u)
open scoped Classical in
theorem formalPointFiltration_def (k : ℕ) :
    C.formalPointFiltration u k =
      (FormalGroupPoint.filtration C (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F)) k).map (C.formalPointHomAdicCompletion u) := (rfl)
open scoped Classical in
theorem formalPointFiltration_antitone : Antitone (C.formalPointFiltration u) :=
  fun _ _ hjk ↦ AddSubgroup.map_mono (FormalGroupPoint.filtration_antitone hjk)
open scoped Classical in
@[simp]
theorem formalPointFiltration_zero : C.formalPointFiltration u 0 = C.kerReduction u := by
  rw [formalPointFiltration, FormalGroupPoint.filtration_zero, ← AddMonoidHom.range_eq_map,
    range_formalPointHomAdicCompletion_eq_kerReduction]
open scoped Classical in
@[simp]
theorem formalPointFiltration_one : C.formalPointFiltration u 1 = C.kerReduction u := by
  rw [formalPointFiltration, FormalGroupPoint.filtration_one, ← AddMonoidHom.range_eq_map,
    range_formalPointHomAdicCompletion_eq_kerReduction]
open scoped Classical in
theorem formalPointFiltration_le_kerReduction (k : ℕ) :
    C.formalPointFiltration u k ≤ C.kerReduction u := by
  rw [← C.formalPointFiltration_zero u]
  exact C.formalPointFiltration_antitone u (Nat.zero_le k)
open scoped Classical in
theorem map_nsmul_formalPointFiltration {n e k : ℕ}
    (hn : Ideal.span {(n : (u.adicCompletionIntegers F))} = (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F)) ^ e) (hek : e < k) :
    (C.formalPointFiltration u k).map (nsmulAddMonoidHom n) =
      C.formalPointFiltration u (k + e) := by
  simp only [formalPointFiltration]
  have hcomm : (nsmulAddMonoidHom n).comp (C.formalPointHomAdicCompletion u) =
      (C.formalPointHomAdicCompletion u).comp (nsmulAddMonoidHom n) :=
    AddMonoidHom.ext fun P ↦ by
      simp only [AddMonoidHom.comp_apply, nsmulAddMonoidHom_apply, map_nsmul]
  rw [AddSubgroup.map_map, hcomm, ← AddSubgroup.map_map,
    FormalGroupPoint.map_nsmul_filtration hn hek]
open scoped Classical in
theorem nsmul_formalPointFiltration_injective {n e k : ℕ}
    (hn : Ideal.span {(n : (u.adicCompletionIntegers F))} = (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F)) ^ e) (hek : e < k) :
    Function.Injective (fun P : C.formalPointFiltration u k ↦ n • P) := by
  rw [formalPointFiltration]
  exact ((AddSubgroup.equivMapOfInjective _ _
    (C.formalPointHomAdicCompletion_injective u)).injective_nsmul_iff n).mp
      (FormalGroupPoint.nsmul_filtration_injective hn hek)
end WeierstrassCurve
end

-- TauCeti.RingTheory.Polynomial.Ideal
section
namespace Ideal
open Polynomial
variable {R : Type*} [CommRing R]
theorem ne_zero_of_coeff_mk_of_not_dvd {ϖ u : R} (hu : ¬ ϖ ∣ u)
    (p : (R ⧸ span {ϖ})[X]) (n : ℕ) (h : p.coeff n = Quotient.mk _ u) : p ≠ 0 :=
  fun h0 ↦ hu ((Quotient.eq_zero_iff_dvd _ _).1 (by rw [← h, h0, coeff_zero]))
theorem exists_poly_isRoot_mk_of_pow_four_dvd_cubic [IsDomain R] {ϖ : R} (hϖ0 : ϖ ≠ 0)
    (hϖ : ¬ IsUnit ϖ) (a₂ a₄ a₆ : R) :
    ∃ p : (R ⧸ span {ϖ})[X], p ≠ 0 ∧ p.natDegree ≤ 3 ∧ ∀ t : R,
      ϖ ^ 4 ∣ (ϖ * t) ^ 3 + a₂ * (ϖ * t) ^ 2 + a₄ * (ϖ * t) + a₆ →
        p.IsRoot (Quotient.mk _ t) := by
  have : Nontrivial (R ⧸ span {ϖ}) :=
    Ideal.Quotient.nontrivial_iff.2 (by rwa [Ne, span_singleton_eq_top])
  have hm (x : R) (hx : ϖ ∣ x) : Quotient.mk (span {ϖ}) x = 0 :=
    (Quotient.eq_zero_iff_dvd _ _).2 hx
  have cancel (k n : ℕ) (x z : R) (h : ϖ ^ (k + n) ∣ z) (e : z = ϖ ^ k * x) : ϖ ^ n ∣ x := by
    rw [e, pow_add] at h
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ hϖ0)).1 h
  have step (x y z : R) (h : ϖ ∣ z) (e : z = ϖ * x + y) : ϖ ∣ y :=
    (dvd_add_right (dvd_mul_right ϖ x)).1 (e ▸ h)
  
  by_cases h6 : ϖ ∣ a₆
  swap
  · refine ⟨1, one_ne_zero, by simp, fun t h ↦ (h6 ?_).elim⟩
    exact step (ϖ ^ 2 * t ^ 3 + a₂ * ϖ * t ^ 2 + a₄ * t) a₆ _
      ((dvd_pow_self ϖ (by norm_num : 4 ≠ 0)).trans h) (by ring)
  obtain ⟨b, rfl⟩ := h6
  have hG (t : R) (h : ϖ ^ 4 ∣ (ϖ * t) ^ 3 + a₂ * (ϖ * t) ^ 2 + a₄ * (ϖ * t) + ϖ * b) :
      ϖ ∣ ϖ ^ 2 * t ^ 3 + a₂ * ϖ * t ^ 2 + a₄ * t + b :=
    (dvd_pow_self ϖ (by norm_num : 3 ≠ 0)).trans (cancel 1 3 _ _ h (by ring))
  
  by_cases h4 : ϖ ∣ a₄
  swap
  · refine ⟨C (Quotient.mk _ a₄) * X + C (Quotient.mk _ b), ?_, by compute_degree!,
      fun t h ↦ ?_⟩
    · exact ne_zero_of_coeff_mk_of_not_dvd h4 _ 1 (by simp)
    · simpa [IsRoot.def, map_add, map_mul, map_pow] using
        hm _ (step (ϖ * t ^ 3 + a₂ * t ^ 2) (a₄ * t + b) _ (hG t h) (by ring))
  obtain ⟨c, rfl⟩ := h4
  
  by_cases hb : ϖ ∣ b
  swap
  · refine ⟨1, one_ne_zero, by simp, fun t h ↦ (hb ?_).elim⟩
    exact step (ϖ * t ^ 3 + a₂ * t ^ 2 + c * t) b _ (hG t h) (by ring)
  obtain ⟨d, rfl⟩ := hb
  have hH (t : R) (h : ϖ ^ 4 ∣ (ϖ * t) ^ 3 + a₂ * (ϖ * t) ^ 2 + ϖ * c * (ϖ * t) + ϖ * (ϖ * d)) :
      ϖ ^ 2 ∣ ϖ * t ^ 3 + a₂ * t ^ 2 + c * t + d := cancel 2 2 _ _ h (by ring)
  have hH1 (t : R) (h : ϖ ^ 4 ∣ (ϖ * t) ^ 3 + a₂ * (ϖ * t) ^ 2 + ϖ * c * (ϖ * t) +
      ϖ * (ϖ * d)) : ϖ ∣ ϖ * t ^ 3 + a₂ * t ^ 2 + c * t + d :=
    (dvd_pow_self ϖ (by norm_num : 2 ≠ 0)).trans (hH t h)
  
  by_cases h2 : ϖ ∣ a₂
  swap
  · refine ⟨C (Quotient.mk _ a₂) * X ^ 2 + C (Quotient.mk _ c) * X +
      C (Quotient.mk _ d), ?_, by compute_degree!, fun t h ↦ ?_⟩
    · exact ne_zero_of_coeff_mk_of_not_dvd h2 _ 2 (by simp)
    · have := hm _ (step (t ^ 3) (a₂ * t ^ 2 + c * t + d) _ (hH1 t h) (by ring))
      rw [map_add, map_add, map_mul, map_mul, map_pow] at this
      simpa [IsRoot.def] using this
  obtain ⟨e, rfl⟩ := h2
  
  by_cases hc : ϖ ∣ c
  swap
  · refine ⟨C (Quotient.mk _ c) * X + C (Quotient.mk _ d), ?_, by compute_degree!,
      fun t h ↦ ?_⟩
    · exact ne_zero_of_coeff_mk_of_not_dvd hc _ 1 (by simp)
    · simpa [IsRoot.def, map_add, map_mul, map_pow] using
        hm _ (step (t ^ 3 + e * t ^ 2) (c * t + d) _ (hH1 t h) (by ring))
  obtain ⟨f, rfl⟩ := hc
  
  by_cases hd : ϖ ∣ d
  swap
  · refine ⟨1, one_ne_zero, by simp, fun t h ↦ (hd ?_).elim⟩
    exact step (t ^ 3 + e * t ^ 2 + f * t) d _ (hH1 t h) (by ring)
  obtain ⟨g, rfl⟩ := hd
  have hmon : (X ^ 3 + C (Quotient.mk (span {ϖ}) e) * X ^ 2 +
      C (Quotient.mk (span {ϖ}) f) * X +
      C (Quotient.mk (span {ϖ}) g)).Monic := by monicity!
  refine ⟨_, hmon.ne_zero, by compute_degree!, fun t h ↦ ?_⟩
  have h1 : ϖ ∣ t ^ 3 + e * t ^ 2 + f * t + g := by
    simpa using cancel 1 1 (t ^ 3 + e * t ^ 2 + f * t + g)
      (ϖ * t ^ 3 + ϖ * e * t ^ 2 + ϖ * f * t + ϖ * g) (hH t h) (by ring)
  simpa [IsRoot.def] using hm _ h1
end Ideal
namespace Polynomial
end Polynomial
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Singular
section
section
namespace WeierstrassCurve.Affine
open Polynomial
variable {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} {x₁ y₁ x₂ y₂ : R}
def IsSingular (W : WeierstrassCurve.Affine R) (x y : R) : Prop :=
  W.Equation x y ∧ W.polynomialX.evalEval x y = 0 ∧ W.polynomialY.evalEval x y = 0
theorem isSingular_iff' (W : WeierstrassCurve.Affine R) (x y : R) : W.IsSingular x y ↔
    W.Equation x y ∧ W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 0 ∧
      2 * y + W.a₁ * x + W.a₃ = 0 := by
  rw [IsSingular, evalEval_polynomialX, evalEval_polynomialY]
private theorem isSingular_of_twoTorsionPolynomial_eq_zero {F : Type*} [Field F]
    (W : WeierstrassCurve.Affine F) (h2 : (2 : F) ≠ 0) (x : F)
    (hD : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0)
    (hD' : 12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄ = 0) :
    W.IsSingular x (-(W.a₁ * x + W.a₃) / 2) := by
  rw [isSingular_iff', equation_iff']
  simp only [b₂, b₄, b₆] at hD hD'
  refine ⟨?_, ?_, ?_⟩
  · field_simp [h2]
    linear_combination -hD
  · have h4 : (4 : F) ≠ 0 := by
      have h4' : (4 : F) = 2 * 2 := by norm_num
      rw [h4']
      exact mul_ne_zero h2 h2
    apply (mul_eq_zero.mp ?_).resolve_left h4
    calc
      4 * (W.a₁ * (-(W.a₁ * x + W.a₃) / 2) -
          (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) =
          -(12 * x ^ 2 + 2 * (W.a₁ ^ 2 + 4 * W.a₂) * x +
            2 * (2 * W.a₄ + W.a₁ * W.a₃)) := by
        field_simp [h2]
        ring
      _ = 0 := by rw [hD']; simp
  · field_simp [h2]
    ring
@[simp]
theorem isSingular_zero (W : WeierstrassCurve.Affine R) :
    W.IsSingular 0 0 ↔ W.a₆ = 0 ∧ W.a₄ = 0 ∧ W.a₃ = 0 := by
  rw [IsSingular, equation_zero, evalEval_polynomialX_zero, evalEval_polynomialY_zero, neg_eq_zero]
theorem isSingular_iff_equation_and_not_nonsingular {W : WeierstrassCurve.Affine R} {x y : R} :
    W.IsSingular x y ↔ W.Equation x y ∧ ¬ W.Nonsingular x y := by
  rw [IsSingular, Nonsingular, not_and_or, not_or, not_ne_iff, not_ne_iff]
  exact and_congr_right fun h ↦ ⟨Or.inr, fun hd ↦ hd.resolve_left (not_not_intro h)⟩
theorem isSingular_iff_variableChange (W : WeierstrassCurve.Affine R) (x y : R) :
    W.IsSingular x y ↔ (VariableChange.mk 1 x 0 y • W).toAffine.IsSingular 0 0 := by
  rw [isSingular_iff_equation_and_not_nonsingular, isSingular_iff_equation_and_not_nonsingular,
    ← equation_iff_variableChange, ← nonsingular_iff_variableChange]
open _root_.IsLocalRing in
theorem IsSingular.evalEval_polynomialX_mem_maximalIdeal [IsLocalRing R] {W : WeierstrassCurve R}
    {x y : R} (h : (W.map (residue R)).toAffine.IsSingular (residue R x) (residue R y)) :
    W.toAffine.polynomialX.evalEval x y ∈ maximalIdeal R := by
  obtain ⟨-, hX, -⟩ := (isSingular_iff' _ _ _).mp h
  rw [← residue_eq_zero_iff, evalEval_polynomialX]
  simpa [map_ofNat] using hX
open _root_.IsLocalRing in
theorem IsSingular.evalEval_polynomialY_mem_maximalIdeal [IsLocalRing R] {W : WeierstrassCurve R}
    {x y : R} (h : (W.map (residue R)).toAffine.IsSingular (residue R x) (residue R y)) :
    W.toAffine.polynomialY.evalEval x y ∈ maximalIdeal R := by
  obtain ⟨-, -, hY⟩ := (isSingular_iff' _ _ _).mp h
  rw [← residue_eq_zero_iff, evalEval_polynomialY]
  simpa [map_ofNat] using hY
end WeierstrassCurve.Affine
namespace WeierstrassCurve
variable {R : Type*} [CommRing R]
theorem Δ_mem_sq_of_a₆_eq_zero (W : WeierstrassCurve R) {I : Ideal R} (h₆ : W.a₆ = 0)
    (h₃ : W.a₃ ∈ I) (h₄ : W.a₄ ∈ I) : W.Δ ∈ I ^ 2 := by
  have hΔ : W.Δ = (-W.b₂ ^ 2 * W.a₂ - 8 * (2 * W.a₄ + W.a₁ * W.a₃) * W.a₁ ^ 2 - 27 * W.a₃ ^ 2 +
      9 * W.b₂ * (2 * W.a₄ + W.a₁ * W.a₃)) * (W.a₃ * W.a₃) +
      (W.b₂ ^ 2 * W.a₁ - 32 * (2 * W.a₄ + W.a₁ * W.a₃) * W.a₁) * (W.a₃ * W.a₄) +
      (W.b₂ ^ 2 - 32 * (2 * W.a₄ + W.a₁ * W.a₃)) * (W.a₄ * W.a₄) := by
    simp only [Δ, b₄, b₆, b₈, h₆]
    ring
  rw [hΔ, pow_two]
  exact add_mem (add_mem (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h₃ h₃))
    (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h₃ h₄)))
    (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h₄ h₄))
theorem Affine.Δ_mem_sq_of_equation (W : Affine R) {I : Ideal R} {x y : R}
    (h : W.Equation x y) (hX : W.polynomialX.evalEval x y ∈ I)
    (hY : W.polynomialY.evalEval x y ∈ I) : W.Δ ∈ I ^ 2 := by
  have := (VariableChange.mk 1 x 0 y • W).Δ_mem_sq_of_a₆_eq_zero
    ((variableChange_translate_a₆ W x y).trans (neg_eq_zero.mpr h))
    (variableChange_translate_a₃ W x y ▸ hY) (variableChange_translate_a₄ W x y ▸ I.neg_mem hX)
  rwa [variableChange_translate_Δ] at this
end WeierstrassCurve
namespace WeierstrassCurve.Affine
open Polynomial
variable {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} {x₁ y₁ x₂ y₂ : R}
private theorem exists_isSingular_of_Δ_eq_zero_of_two_eq_zero {F : Type*} [Field F]
    [PerfectField F] (W : WeierstrassCurve.Affine F) (h2 : (2 : F) = 0) (hΔ : W.Δ = 0) :
    ∃ x y : F, W.IsSingular x y := by
  classical
  let _ : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 h2
  by_cases ha₁ : W.a₁ = 0
  · have ha₃pow : W.a₃ ^ 4 = 0 := by
      rw [W.Δ_of_char_two, ha₁] at hΔ
      simpa using hΔ
    have ha₃ : W.a₃ = 0 := (pow_eq_zero_iff (by omega)).mp ha₃pow
    let x : F := (frobeniusEquiv F 2).symm W.a₄
    have hx : x ^ 2 = W.a₄ := frobeniusEquiv_symm_pow_p F 2 W.a₄
    let y : F := (frobeniusEquiv F 2).symm
      (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
    have hy : y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
      frobeniusEquiv_symm_pow_p F 2
        (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
    refine ⟨x, y, (isSingular_iff' W x y).2 ⟨?_, ?_, ?_⟩⟩
    · rw [equation_iff', ha₁, ha₃, hy]
      ring
    · rw [ha₁, zero_mul, hx]
      linear_combination -(2 * W.a₄ + W.a₂ * x) * h2
    · rw [ha₁, ha₃]
      linear_combination y * h2
  · let x : F := W.a₃ / W.a₁
    let y : F := (x ^ 2 + W.a₄) / W.a₁
    refine ⟨x, y, (isSingular_iff' W x y).2 ⟨?_, ?_, ?_⟩⟩
    · rw [equation_iff']
      apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 6 ha₁)
      calc
        W.a₁ ^ 6 * (y ^ 2 + W.a₁ * x * y + W.a₃ * y -
            (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) = W.Δ := by
          dsimp [x, y]
          rw [W.Δ_of_char_two, W.b₈_of_char_two]
          field_simp [ha₁]
          simp only [CharTwo.sub_eq_add]
          linear_combination
            (W.a₃ * W.a₁ ^ 5 * W.a₄ + W.a₃ ^ 2 * W.a₁ ^ 2 * W.a₄ +
              W.a₃ ^ 3 * W.a₁ ^ 3) * h2
        _ = 0 := hΔ
    · dsimp [x, y]
      field_simp [ha₁]
      simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, CharTwo.sub_eq_add, Nat.cast_zero,
        Nat.cast_one]
      linear_combination (W.a₃ ^ 2 + W.a₁ ^ 2 * W.a₄) * h2
    · dsimp [x, y]
      field_simp [ha₁]
      linear_combination
        (W.a₃ * W.a₁ ^ 3 + W.a₃ ^ 2 + W.a₁ ^ 2 * W.a₄) * h2
private theorem exists_isSingular_of_Δ_eq_zero_of_c₄_eq_zero_of_three_eq_zero
    {F : Type*} [Field F] [PerfectField F] (W : WeierstrassCurve.Affine F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) = 0) (hc₄ : W.c₄ = 0) (hΔ : W.Δ = 0) :
    ∃ x y : F, W.IsSingular x y := by
  let _ : CharP F 3 := (CharP.charP_iff_prime_eq_zero Nat.prime_three).2 h3
  have h24 : (24 : F) = 0 := by linear_combination (8 : F) * h3
  have hb₂sq : W.b₂ ^ 2 = 0 := by
    rw [c₄] at hc₄
    linear_combination hc₄ + W.b₄ * h24
  have hb₂ : W.b₂ = 0 := (pow_eq_zero_iff two_ne_zero).mp hb₂sq
  have hb₄cube : W.b₄ ^ 3 = 0 := by
    rw [Δ, hb₂] at hΔ
    linear_combination hΔ + (3 * W.b₄ ^ 3 + 9 * W.b₆ ^ 2) * h3
  have hb₄ : W.b₄ = 0 := (pow_eq_zero_iff three_ne_zero).mp hb₄cube
  let x : F := (frobeniusEquiv F 3).symm (-W.b₆)
  have hx : x ^ 3 = -W.b₆ := frobeniusEquiv_symm_pow_p F 3 (-W.b₆)
  have hD : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 := by
    rw [hx, hb₂, hb₄]
    linear_combination -W.b₆ * h3
  have hD' : 12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄ = 0 := by
    rw [hb₂, hb₄]
    linear_combination (4 * x ^ 2) * h3
  exact ⟨x, -(W.a₁ * x + W.a₃) / 2,
    isSingular_of_twoTorsionPolynomial_eq_zero W h2 x hD hD'⟩
private theorem exists_isSingular_of_Δ_eq_zero_of_c₄_eq_zero_of_three_ne_zero
    {F : Type*} [Field F] (W : WeierstrassCurve.Affine F) (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) (hc₄ : W.c₄ = 0) (hc₆ : W.c₆ = 0) :
    ∃ x y : F, W.IsSingular x y := by
  let x : F := -W.b₂ / 12
  have h12 : (12 : F) ≠ 0 := by
    have h12' : (12 : F) = 2 * 2 * 3 := by norm_num
    rw [h12']
    exact mul_ne_zero (mul_ne_zero h2 h2) h3
  have h216 : (216 : F) ≠ 0 := by
    have h216' : (216 : F) = 2 ^ 3 * 3 ^ 3 := by norm_num
    rw [h216']
    exact mul_ne_zero (pow_ne_zero 3 h2) (pow_ne_zero 3 h3)
  have hD : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 := by
    calc
      4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = -W.c₆ / 216 := by
        dsimp [x]
        simp only [c₆]
        field_simp [h12, h216]
        ring
      _ = 0 := by simp [hc₆]
  have hD' : 12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄ = 0 := by
    calc
      12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄ = -W.c₄ / 12 := by
        dsimp [x]
        simp only [c₄]
        field_simp [h12]
        ring
      _ = 0 := by simp [hc₄]
  exact ⟨x, -(W.a₁ * x + W.a₃) / 2,
    isSingular_of_twoTorsionPolynomial_eq_zero W h2 x hD hD'⟩
private theorem exists_isSingular_of_Δ_eq_zero_of_c₄_ne_zero {F : Type*} [Field F]
    (W : WeierstrassCurve.Affine F) (h2 : (2 : F) ≠ 0)
    (hdisc : W.twoTorsionPolynomial.discr = 0) (hc₄ : W.c₄ ≠ 0) :
    ∃ x y : F, W.IsSingular x y := by
  let n : F := 18 * W.b₆ - W.b₂ * W.b₄
  let x : F := n / W.c₄
  have h4 : (4 : F) ≠ 0 := by
    have h4' : (4 : F) = 2 * 2 := by norm_num
    rw [h4']
    exact mul_ne_zero h2 h2
  have hD : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 := by
    have hmul : W.c₄ ^ 3 *
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) = 0 := by
      calc
        W.c₄ ^ 3 * (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) =
            -((12 * n + W.b₂ * W.c₄) / 4) * W.twoTorsionPolynomial.discr := by
          dsimp [x, n]
          field_simp [h4, hc₄]
          simp only [c₄, twoTorsionPolynomial, Cubic.discr]
          ring
        _ = 0 := by rw [hdisc, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hc₄)
  have hD' : 12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄ = 0 := by
    have hmul : W.c₄ ^ 2 * (12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄) = 0 := by
      calc
        W.c₄ ^ 2 * (12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄) =
            -9 * W.twoTorsionPolynomial.discr := by
          dsimp [x, n]
          field_simp [hc₄]
          simp only [c₄, twoTorsionPolynomial, Cubic.discr]
          ring
        _ = 0 := by rw [hdisc, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hc₄)
  exact ⟨x, -(W.a₁ * x + W.a₃) / 2,
    isSingular_of_twoTorsionPolynomial_eq_zero W h2 x hD hD'⟩
theorem exists_isSingular_of_Δ_eq_zero {F : Type*} [Field F] [PerfectField F]
    (W : WeierstrassCurve.Affine F) (hΔ : W.Δ = 0) : ∃ x y : F, W.IsSingular x y := by
  classical
  by_cases h2 : (2 : F) = 0
  · exact exists_isSingular_of_Δ_eq_zero_of_two_eq_zero W h2 hΔ
  · have hdisc : W.twoTorsionPolynomial.discr = 0 := by
      rw [W.twoTorsionPolynomial_discr, hΔ, mul_zero]
    by_cases hc₄ : W.c₄ = 0
    · have hc₆ : W.c₆ = 0 := by
        have h := W.c_relation
        rw [hΔ, hc₄] at h
        apply (pow_eq_zero_iff two_ne_zero).mp
        simpa using (congrArg Neg.neg h).symm
      by_cases h3 : (3 : F) = 0
      · exact exists_isSingular_of_Δ_eq_zero_of_c₄_eq_zero_of_three_eq_zero W h2 h3 hc₄ hΔ
      · exact exists_isSingular_of_Δ_eq_zero_of_c₄_eq_zero_of_three_ne_zero W h2 h3 hc₄ hc₆
    · exact exists_isSingular_of_Δ_eq_zero_of_c₄_ne_zero W h2 hdisc hc₄
theorem pow_sub_eq_zero_of_isSingular_of_isSingular (h₁ : W.IsSingular x₁ y₁)
    (h₂ : W.IsSingular x₂ y₂) : (x₂ - x₁) ^ 3 = 0 ∧ (y₂ - y₁) ^ 4 = 0 := by
  obtain ⟨hE₁, hX₁, hY₁⟩ := h₁
  obtain ⟨hE₂, hX₂, hY₂⟩ := h₂
  rw [evalEval_polynomialX] at hX₁ hX₂
  rw [evalEval_polynomialY] at hY₁ hY₂
  rw [equation_iff'] at hE₁ hE₂
  
  have hu3 : (x₂ - x₁) ^ 3 = 0 := by
    linear_combination (x₁ - x₂) * hX₂ + (y₁ - y₂) * hY₂ + 2 * hE₂ + (x₁ - x₂) * hX₁ +
      (y₁ - y₂) * hY₁ - 2 * hE₁
  refine ⟨hu3, ?_⟩
  
  have hv2 : (y₂ - y₁) ^ 2 =
      (W.a₂ + 3 * x₁) * (x₂ - x₁) ^ 2 - W.a₁ * (x₂ - x₁) * (y₂ - y₁) := by
    linear_combination hE₂ + hu3 + (x₁ - x₂) * hX₁ - hE₁ + (y₁ - y₂) * hY₁
  have hu4 : (x₂ - x₁) ^ 4 = 0 := pow_eq_zero_of_le (by omega) hu3
  have hu3v : (x₂ - x₁) ^ 3 * (y₂ - y₁) = 0 := by simp [hu3]
  have hu2v2 : (x₂ - x₁) ^ 2 * (y₂ - y₁) ^ 2 = 0 := by
    rw [hv2]; linear_combination (W.a₂ + 3 * x₁) * hu4 - W.a₁ * hu3v
  
  rw [show (y₂ - y₁) ^ 4 = ((y₂ - y₁) ^ 2) ^ 2 by ring, hv2]
  linear_combination (W.a₂ + 3 * x₁) ^ 2 * hu4 -
    2 * W.a₁ * (W.a₂ + 3 * x₁) * hu3v + W.a₁ ^ 2 * hu2v2
theorem isNilpotent_sub_of_isSingular_of_isSingular (h₁ : W.IsSingular x₁ y₁)
    (h₂ : W.IsSingular x₂ y₂) : IsNilpotent (x₂ - x₁) ∧ IsNilpotent (y₂ - y₁) := by
  obtain ⟨hx, hy⟩ := pow_sub_eq_zero_of_isSingular_of_isSingular h₁ h₂
  exact ⟨⟨3, hx⟩, 4, hy⟩
theorem eq_of_isSingular_of_isSingular [IsReduced R] (h₁ : W.IsSingular x₁ y₁)
    (h₂ : W.IsSingular x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  obtain ⟨hx, hy⟩ := isNilpotent_sub_of_isSingular_of_isSingular h₁ h₂
  exact ⟨(sub_eq_zero.1 hx.eq_zero).symm, (sub_eq_zero.1 hy.eq_zero).symm⟩
end WeierstrassCurve.Affine
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
section
section
namespace WeierstrassCurve
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
theorem valuation_Δ_le_of_isMinimal_smul {W₁ W₂ : WeierstrassCurve K} [hm : IsMinimal R W₁]
    [IsIntegral R W₂] (D : VariableChange K) (hD : D • W₁ = W₂) :
    valuation K (maximalIdeal R) W₂.Δ ≤ valuation K (maximalIdeal R) W₁.Δ := by
  have hint : IsIntegral R (D • W₁) := by rw [hD]; infer_instance
  have h : valuation_Δ_aux R (D • W₁) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W₁) :=
    (le_total (valuation_Δ_aux R ((1 : VariableChange K) • W₁)) (valuation_Δ_aux R (D • W₁))).elim
      (hm.val_Δ_maximal.2 hint) id
  rw [hD, one_smul] at h
  rw [← valuation_Δ_aux_eq_of_isIntegral R W₂, ← valuation_Δ_aux_eq_of_isIntegral R W₁,
    Subtype.coe_le_coe]
  exact h
theorem isMinimal_of_valuation_Δ_eq_of_isMinimal_smul {W₁ W₂ : WeierstrassCurve K}
    [IsMinimal R W₁] [IsIntegral R W₂] (D : VariableChange K) (hD : D • W₁ = W₂)
    (h : valuation K (maximalIdeal R) W₂.Δ = valuation K (maximalIdeal R) W₁.Δ) :
    IsMinimal R W₂ := by
  refine ⟨⟨by simpa using ‹IsIntegral R W₂›, fun {C} hC _ => ?_⟩⟩
  dsimp only at hC ⊢
  have hint : IsIntegral R (C • W₂) := hC
  have hCD : (C * D) • W₁ = C • W₂ := by rw [mul_smul, hD]
  rw [← Subtype.coe_le_coe, one_smul, valuation_Δ_aux_eq_of_isIntegral R (C • W₂),
    valuation_Δ_aux_eq_of_isIntegral R W₂, h]
  exact valuation_Δ_le_of_isMinimal_smul R (C * D) hCD
private theorem valuation_baseChange_u_inv (C : VariableChange R) :
    valuation K (maximalIdeal R) ↑(C.baseChange K).u⁻¹ = 1 := by
  simp [VariableChange.baseChange, VariableChange.map, valuation_of_algebraMap,
    (intValuation_eq_one_iff (v := maximalIdeal R)).2
      (IsLocalRing.notMem_maximalIdeal.2 C.u.isUnit)]
@[simp]
theorem valuation_Δ_baseChange_smul (W : WeierstrassCurve K) (C : VariableChange R) :
    valuation K (maximalIdeal R) (C.baseChange K • W).Δ = valuation K (maximalIdeal R) W.Δ := by
  rw [variableChange_Δ, map_mul, map_pow, valuation_baseChange_u_inv, one_pow, one_mul]
instance isMinimal_baseChange_smul (W : WeierstrassCurve K) [IsMinimal R W]
    (C : VariableChange R) : IsMinimal R (C.baseChange K • W) :=
  isMinimal_of_valuation_Δ_eq_of_isMinimal_smul R (C.baseChange K) rfl
    (valuation_Δ_baseChange_smul R W C)
namespace VariableChange
end VariableChange
section BaseChange
variable (S : Type*) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R S]
end BaseChange
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Basic
section
section
namespace WeierstrassCurve
open _root_.IsLocalRing Polynomial
section LocalRing
variable {R : Type*} [CommRing R] [IsLocalRing R]
theorem map_residue_isSingular_zero_iff (W : WeierstrassCurve R) :
    (W.map (residue R)).toAffine.IsSingular 0 0 ↔
      W.a₆ ∈ maximalIdeal R ∧ W.a₄ ∈ maximalIdeal R ∧ W.a₃ ∈ maximalIdeal R := by
  simp [residue_eq_zero_iff]
theorem exists_map_residue_variableChange_isSingular_zero [PerfectField (ResidueField R)]
    (W : WeierstrassCurve R) (hΔ : W.Δ ∈ maximalIdeal R) :
    ∃ r t : R, ((VariableChange.mk 1 r 0 t • W).map (residue R)).toAffine.IsSingular 0 0 := by
  obtain ⟨x, y, h⟩ := Affine.exists_isSingular_of_Δ_eq_zero (W.map (residue R)).toAffine
    (by rwa [toAffine, map_Δ, residue_eq_zero_iff])
  obtain ⟨r, rfl⟩ := residue_surjective x
  obtain ⟨t, rfl⟩ := residue_surjective y
  refine ⟨r, t, ?_⟩
  have hC : (VariableChange.mk 1 r 0 t).map (residue R) =
      VariableChange.mk 1 (residue R r) 0 (residue R t) := by
    ext <;> simp [VariableChange.map]
  rw [← map_variableChange, hC]
  exact (Affine.isSingular_iff_variableChange _ _ _).1 h
end LocalRing
section DiscreteValuationRing
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {W : WeierstrassCurve K}
variable [IsMinimal R W]
end DiscreteValuationRing
end WeierstrassCurve
namespace TauCeti
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (ϖ : R)
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.DoubleRoot
section
section
namespace WeierstrassCurve
open _root_.IsLocalRing
variable {R : Type*} [CommRing R] {ϖ : R}
def IsTateOddStage (ϖ : R) (k : ℕ) (W : WeierstrassCurve R) : Prop :=
  ϖ ∣ W.a₁ ∧ ϖ ∣ W.a₂ ∧ ¬ ϖ ^ 2 ∣ W.a₂ ∧ ϖ ^ (k + 2) ∣ W.a₃ ∧ ϖ ^ (k + 3) ∣ W.a₄ ∧
    ϖ ^ (2 * k + 4) ∣ W.a₆
def IsTateEvenStage (ϖ : R) (k : ℕ) (W : WeierstrassCurve R) : Prop :=
  ϖ ∣ W.a₁ ∧ ϖ ∣ W.a₂ ∧ ¬ ϖ ^ 2 ∣ W.a₂ ∧ ϖ ^ (k + 3) ∣ W.a₃ ∧ ϖ ^ (k + 3) ∣ W.a₄ ∧
    ϖ ^ (2 * k + 5) ∣ W.a₆
@[simp]
theorem isTateOddStage_iff {k : ℕ} {W : WeierstrassCurve R} :
    IsTateOddStage ϖ k W ↔ ϖ ∣ W.a₁ ∧ ϖ ∣ W.a₂ ∧ ¬ ϖ ^ 2 ∣ W.a₂ ∧ ϖ ^ (k + 2) ∣ W.a₃ ∧
      ϖ ^ (k + 3) ∣ W.a₄ ∧ ϖ ^ (2 * k + 4) ∣ W.a₆ :=
  Iff.rfl
@[simp]
theorem isTateEvenStage_iff {k : ℕ} {W : WeierstrassCurve R} :
    IsTateEvenStage ϖ k W ↔ ϖ ∣ W.a₁ ∧ ϖ ∣ W.a₂ ∧ ¬ ϖ ^ 2 ∣ W.a₂ ∧ ϖ ^ (k + 3) ∣ W.a₃ ∧
      ϖ ^ (k + 3) ∣ W.a₄ ∧ ϖ ^ (2 * k + 5) ∣ W.a₆ :=
  Iff.rfl
theorem IsTateOddStage.pow_dvd_Δ {k : ℕ} {W : WeierstrassCurve R}
    (hW : IsTateOddStage ϖ k W) : ϖ ^ (2 * k + 7) ∣ W.Δ := by
  obtain ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩, -, ⟨x₃, h₃⟩, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩⟩ := hW
  have hb₂ : W.b₂ = ϖ * (ϖ * x₁ ^ 2 + 4 * x₂) := by rw [b₂, h₁, h₂]; ring
  have hb₄ : W.b₄ = ϖ ^ (k + 3) * (x₁ * x₃ + 2 * x₄) := by rw [b₄, h₁, h₃, h₄]; ring
  have hb₆ : W.b₆ = ϖ ^ (2 * k + 4) * (x₃ ^ 2 + 4 * x₆) := by rw [b₆, h₃, h₆]; ring
  have hb₈ : W.b₈ = ϖ ^ (2 * k + 5) *
      (ϖ * x₁ ^ 2 * x₆ + 4 * x₂ * x₆ - ϖ * x₁ * x₃ * x₄ + x₂ * x₃ ^ 2 - ϖ * x₄ ^ 2) := by
    rw [b₈, h₁, h₂, h₃, h₄, h₆]; ring
  refine ⟨-(ϖ * x₁ ^ 2 + 4 * x₂) ^ 2 *
      (ϖ * x₁ ^ 2 * x₆ + 4 * x₂ * x₆ - ϖ * x₁ * x₃ * x₄ + x₂ * x₃ ^ 2 - ϖ * x₄ ^ 2) -
    8 * ϖ ^ (k + 2) * (x₁ * x₃ + 2 * x₄) ^ 3 - 27 * ϖ ^ (2 * k + 1) * (x₃ ^ 2 + 4 * x₆) ^ 2 +
    9 * ϖ ^ (k + 1) * (ϖ * x₁ ^ 2 + 4 * x₂) * (x₁ * x₃ + 2 * x₄) * (x₃ ^ 2 + 4 * x₆), ?_⟩
  rw [Δ, hb₂, hb₄, hb₆, hb₈]
  ring
theorem IsTateEvenStage.pow_dvd_Δ {k : ℕ} {W : WeierstrassCurve R}
    (hW : IsTateEvenStage ϖ k W) : ϖ ^ (2 * k + 8) ∣ W.Δ := by
  obtain ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩, -, ⟨x₃, h₃⟩, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩⟩ := hW
  have hb₂ : W.b₂ = ϖ * (ϖ * x₁ ^ 2 + 4 * x₂) := by rw [b₂, h₁, h₂]; ring
  have hb₄ : W.b₄ = ϖ ^ (k + 3) * (ϖ * x₁ * x₃ + 2 * x₄) := by rw [b₄, h₁, h₃, h₄]; ring
  have hb₆ : W.b₆ = ϖ ^ (2 * k + 5) * (ϖ * x₃ ^ 2 + 4 * x₆) := by rw [b₆, h₃, h₆]; ring
  have hb₈ : W.b₈ = ϖ ^ (2 * k + 6) *
      (ϖ * x₁ ^ 2 * x₆ + 4 * x₂ * x₆ - ϖ * x₁ * x₃ * x₄ + ϖ * x₂ * x₃ ^ 2 - x₄ ^ 2) := by
    rw [b₈, h₁, h₂, h₃, h₄, h₆]; ring
  refine ⟨-(ϖ * x₁ ^ 2 + 4 * x₂) ^ 2 *
      (ϖ * x₁ ^ 2 * x₆ + 4 * x₂ * x₆ - ϖ * x₁ * x₃ * x₄ + ϖ * x₂ * x₃ ^ 2 - x₄ ^ 2) -
    8 * ϖ ^ (k + 1) * (ϖ * x₁ * x₃ + 2 * x₄) ^ 3 -
    27 * ϖ ^ (2 * k + 2) * (ϖ * x₃ ^ 2 + 4 * x₆) ^ 2 +
    9 * ϖ ^ (k + 1) * (ϖ * x₁ ^ 2 + 4 * x₂) * (ϖ * x₁ * x₃ + 2 * x₄) * (ϖ * x₃ ^ 2 + 4 * x₆), ?_⟩
  rw [Δ, hb₂, hb₄, hb₆, hb₈]
  ring
variable [IsDomain R] [IsDiscreteValuationRing R]
theorem exists_variableChange_not_sq_dvd_a₂_and_pow_dvd_a₄_a₆ (hϖ : Irreducible ϖ)
    (W : WeierstrassCurve R) (h₁ : ϖ ∣ W.a₁) (h₃ : ϖ ^ 2 ∣ W.a₃) {A₂ A₄ A₆ : R}
    (hA₂ : W.a₂ = ϖ * A₂) (hA₄ : W.a₄ = ϖ ^ 2 * A₄) (hA₆ : W.a₆ = ϖ ^ 3 * A₆)
    (ρ : ResidueField R)
    (hρ : ρ ^ 3 + residue R A₂ * ρ ^ 2 + residue R A₄ * ρ + residue R A₆ = 0)
    (hρ' : 3 * ρ ^ 2 + 2 * residue R A₂ * ρ + residue R A₄ = 0)
    (hρ'' : 3 * ρ + residue R A₂ ≠ 0) :
    ∃ r : R, ϖ ∣ (VariableChange.mk 1 r 0 0 • W).a₁ ∧ ϖ ∣ (VariableChange.mk 1 r 0 0 • W).a₂ ∧
      ¬ ϖ ^ 2 ∣ (VariableChange.mk 1 r 0 0 • W).a₂ ∧
      ϖ ^ 2 ∣ (VariableChange.mk 1 r 0 0 • W).a₃ ∧ ϖ ^ 3 ∣ (VariableChange.mk 1 r 0 0 • W).a₄ ∧
      ϖ ^ 4 ∣ (VariableChange.mk 1 r 0 0 • W).a₆ := by
  have hϖ₀ : ϖ ≠ 0 := hϖ.ne_zero
  have key (x : R) : residue R x = 0 ↔ ϖ ∣ x := by
    rw [residue_eq_zero_iff, hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
  
  obtain ⟨ρ₀, rfl⟩ := residue_surjective ρ
  have e₂ : ¬ ϖ ∣ A₂ + 3 * ρ₀ := by
    rw [← key]
    simp only [map_add, map_mul, map_ofNat]
    exact fun h ↦ hρ'' (by linear_combination h)
  have e₄ : ϖ ∣ A₄ + 2 * A₂ * ρ₀ + 3 * ρ₀ ^ 2 := (key _).1 (by
    simp only [map_add, map_mul, map_pow, map_ofNat]; linear_combination hρ')
  have e₆ : ϖ ∣ A₆ + ρ₀ * A₄ + ρ₀ ^ 2 * A₂ + ρ₀ ^ 3 := (key _).1 (by
    simp only [map_add, map_mul, map_pow]; linear_combination hρ)
  have hV₂ : (VariableChange.mk 1 (ϖ * ρ₀) 0 0 • W).a₂ = ϖ * (A₂ + 3 * ρ₀) := by
    simp [variableChange_a₂, hA₂]; ring
  refine ⟨ϖ * ρ₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [variableChange_a₁] using h₁
  · rw [hV₂]
    exact dvd_mul_right _ _
  · rw [hV₂, sq, mul_dvd_mul_iff_left hϖ₀]
    exact e₂
  · have : (VariableChange.mk 1 (ϖ * ρ₀) 0 0 • W).a₃ = W.a₃ + ϖ * ρ₀ * W.a₁ := by
      simp [variableChange_a₃]
    rw [this, sq]
    exact dvd_add (sq ϖ ▸ h₃) (by rw [mul_assoc]; exact mul_dvd_mul_left ϖ (h₁.mul_left ρ₀))
  · have : (VariableChange.mk 1 (ϖ * ρ₀) 0 0 • W).a₄ =
        ϖ ^ 2 * (A₄ + 2 * A₂ * ρ₀ + 3 * ρ₀ ^ 2) := by
      simp [variableChange_a₄, hA₂, hA₄]; ring
    rw [this, pow_succ]
    exact mul_dvd_mul_left _ e₄
  · have : (VariableChange.mk 1 (ϖ * ρ₀) 0 0 • W).a₆ =
        ϖ ^ 3 * (A₆ + ρ₀ * A₄ + ρ₀ ^ 2 * A₂ + ρ₀ ^ 3) := by
      simp [variableChange_a₆, hA₂, hA₄, hA₆]; ring
    rw [this, pow_succ]
    exact mul_dvd_mul_left _ e₆
theorem exists_pow_dvd_and_variableChange_pow_dvd_a₃_a₆ [PerfectField (ResidueField R)]
    (hϖ : Irreducible ϖ) (W : WeierstrassCurve R) {m : ℕ} (h₃ : ϖ ^ m ∣ W.a₃)
    (h₆ : ϖ ^ (2 * m) ∣ W.a₆) (hb₆ : ϖ ^ (2 * m + 1) ∣ W.b₆) :
    ∃ t : R, ϖ ^ m ∣ t ∧ ϖ ^ (m + 1) ∣ (VariableChange.mk 1 0 0 t • W).a₃ ∧
      ϖ ^ (2 * m + 1) ∣ (VariableChange.mk 1 0 0 t • W).a₆ := by
  have key (x : R) : x ∈ maximalIdeal R ↔ ϖ ∣ x := by
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
  obtain ⟨α, hα⟩ := h₃
  obtain ⟨β, hβ⟩ := h₆
  
  have hαβ : ϖ ∣ α ^ 2 + 4 * β := by
    have h : ϖ ^ (2 * m) * ϖ ∣ ϖ ^ (2 * m) * (α ^ 2 + 4 * β) := by
      rw [← pow_succ]
      convert hb₆ using 1
      rw [b₆, hα, hβ]
      ring
    rwa [mul_dvd_mul_iff_left (pow_ne_zero _ hϖ.ne_zero)] at h
  obtain ⟨τ, hτ₁, hτ₂⟩ :=
    TauCeti.IsLocalRing.exists_add_two_mul_mem_maximalIdeal_and_sub_mul_sub_sq_mem_maximalIdeal
      ((key _).2 hαβ)
  rw [key] at hτ₁ hτ₂
  refine ⟨ϖ ^ m * τ, dvd_mul_right _ _, ?_, ?_⟩
  · have : (VariableChange.mk 1 0 0 (ϖ ^ m * τ) • W).a₃ = ϖ ^ m * (α + 2 * τ) := by
      simp [variableChange_a₃, hα]; ring
    rw [this, pow_succ]
    exact mul_dvd_mul_left _ hτ₁
  · have : (VariableChange.mk 1 0 0 (ϖ ^ m * τ) • W).a₆ = ϖ ^ (2 * m) * (β - τ * α - τ ^ 2) := by
      simp [variableChange_a₆, hα, hβ]; ring
    rw [this, pow_succ]
    exact mul_dvd_mul_left _ hτ₂
theorem exists_pow_dvd_and_variableChange_pow_dvd_a₄_a₆ [PerfectField (ResidueField R)]
    (hϖ : Irreducible ϖ) (W : WeierstrassCurve R) {m : ℕ} (hm : 2 ≤ m) (h₂ : ϖ ∣ W.a₂)
    (h₂' : ¬ ϖ ^ 2 ∣ W.a₂) (h₄ : ϖ ^ (m + 1) ∣ W.a₄) (h₆ : ϖ ^ (2 * m + 1) ∣ W.a₆)
    (hd : ϖ ^ (2 * m + 3) ∣ discrim W.a₂ W.a₄ W.a₆) :
    ∃ r : R, ϖ ^ m ∣ r ∧ ϖ ^ (m + 2) ∣ (VariableChange.mk 1 r 0 0 • W).a₄ ∧
      ϖ ^ (2 * m + 2) ∣ (VariableChange.mk 1 r 0 0 • W).a₆ := by
  have key (x : R) : residue R x = 0 ↔ ϖ ∣ x := by
    rw [residue_eq_zero_iff, hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨A, hA⟩ := h₂
  obtain ⟨B, hB⟩ := h₄
  obtain ⟨C, hC⟩ := h₆
  
  
  have hA' : residue R A ≠ 0 := by
    rw [ne_eq, key]
    rintro ⟨A', rfl⟩
    exact h₂' ⟨A', by rw [hA]; ring⟩
  have hd' : discrim (residue R A) (residue R B) (residue R C) = 0 := by
    have h : ϖ ^ (2 * (n + 2) + 2) * ϖ ∣ ϖ ^ (2 * (n + 2) + 2) * discrim A B C := by
      rw [← pow_succ]
      convert hd using 1
      rw [discrim, discrim, hA, hB, hC]
      ring
    rw [mul_dvd_mul_iff_left (pow_ne_zero _ hϖ.ne_zero), ← key] at h
    simpa [discrim, map_ofNat] using h
  
  obtain ⟨x, hx, hx'⟩ :=
    Polynomial.exists_quadratic_eq_zero_and_two_mul_add_eq_zero_of_discrim_eq_zero hA' hd'
  obtain ⟨ρ, rfl⟩ := residue_surjective x
  obtain ⟨u, hu⟩ : ϖ ∣ B + 2 * A * ρ := (key _).1 (by
    simp only [map_add, map_mul, map_ofNat]; linear_combination hx')
  obtain ⟨v, hv⟩ : ϖ ∣ C + ρ * B + ρ ^ 2 * A := (key _).1 (by
    simp only [map_add, map_mul, map_pow]; linear_combination hx)
  refine ⟨ϖ ^ (n + 2) * ρ, dvd_mul_right _ _, ⟨u + 3 * ϖ ^ n * ρ ^ 2, ?_⟩,
    ⟨v + ϖ ^ n * ρ ^ 3, ?_⟩⟩
  · simp only [variableChange_a₄, hA, hB]
    simp only [inv_one, Units.val_one, one_pow, one_mul, zero_mul, sub_zero, add_zero, mul_zero]
    linear_combination ϖ ^ (n + 3) * hu
  · simp only [variableChange_a₆, hA, hB, hC]
    simp only [inv_one, Units.val_one, one_pow, one_mul, zero_mul, sub_zero, mul_zero]
    linear_combination ϖ ^ (2 * n + 5) * hv
private theorem IsTateOddStage.exists_isTateEvenStage [PerfectField (ResidueField R)]
    (hϖ : Irreducible ϖ) {k : ℕ} {W : WeierstrassCurve R} (hW : IsTateOddStage ϖ k W)
    (hb₆ : ϖ ^ (2 * k + 5) ∣ W.b₆) :
    ∃ t : R, IsTateEvenStage ϖ k (VariableChange.mk 1 0 0 t • W) := by
  obtain ⟨h₁, h₂, h₂', h₃, h₄, h₆⟩ := hW
  obtain ⟨t, ht, h₃', h₆'⟩ := exists_pow_dvd_and_variableChange_pow_dvd_a₃_a₆ hϖ W (m := k + 2) h₃
    (by simpa [mul_add] using h₆) (by simpa [mul_add] using hb₆)
  refine ⟨t, by simpa [variableChange_a₁] using h₁, by simpa [variableChange_a₂] using h₂,
    by simpa [variableChange_a₂] using h₂', h₃', ?_,
    by simpa [mul_add] using h₆'⟩
  have : (VariableChange.mk 1 0 0 t • W).a₄ = W.a₄ - t * W.a₁ := by simp [variableChange_a₄]
  rw [this]
  exact dvd_sub h₄ (pow_succ ϖ (k + 2) ▸ mul_dvd_mul ht h₁)
private theorem IsTateEvenStage.exists_isTateOddStage [PerfectField (ResidueField R)]
    (hϖ : Irreducible ϖ) {k : ℕ} {W : WeierstrassCurve R} (hW : IsTateEvenStage ϖ k W)
    (hd : ϖ ^ (2 * k + 7) ∣ discrim W.a₂ W.a₄ W.a₆) :
    ∃ r : R, IsTateOddStage ϖ (k + 1) (VariableChange.mk 1 r 0 0 • W) := by
  obtain ⟨h₁, h₂, h₂', h₃, h₄, h₆⟩ := hW
  obtain ⟨r, hr, h₄', h₆'⟩ := exists_pow_dvd_and_variableChange_pow_dvd_a₄_a₆ hϖ W (m := k + 2)
    (by omega) h₂ h₂' h₄ (by simpa [mul_add] using h₆) (by simpa [mul_add] using hd)
  have h3r : ϖ ^ 2 ∣ 3 * r := ((pow_dvd_pow ϖ (by omega)).trans hr).mul_left 3
  have hV₂ : (VariableChange.mk 1 r 0 0 • W).a₂ = W.a₂ + 3 * r := by simp [variableChange_a₂]
  have hV₃ : (VariableChange.mk 1 r 0 0 • W).a₃ = W.a₃ + r * W.a₁ := by simp [variableChange_a₃]
  refine ⟨r, by simpa [variableChange_a₁] using h₁, ?_, ?_, ?_, h₄',
    by simpa [mul_add] using h₆'⟩
  · rw [hV₂]
    exact dvd_add h₂ ((dvd_pow_self ϖ two_ne_zero).trans h3r)
  · rw [hV₂]
    exact fun h ↦ h₂' ((dvd_add_left h3r).1 h)
  · rw [hV₃]
    exact dvd_add h₃ (pow_succ ϖ (k + 2) ▸ mul_dvd_mul hr h₁)
theorem exists_variableChange_not_pow_dvd_b₆_or_discrim [PerfectField (ResidueField R)]
    (hϖ : Irreducible ϖ) (W : WeierstrassCurve R) (hΔ : W.Δ ≠ 0) (h₁ : ϖ ∣ W.a₁)
    (h₂ : ϖ ∣ W.a₂) (h₂' : ¬ ϖ ^ 2 ∣ W.a₂) (h₃ : ϖ ^ 2 ∣ W.a₃) (h₄ : ϖ ^ 3 ∣ W.a₄)
    (h₆ : ϖ ^ 4 ∣ W.a₆) :
    ∃ r t : R, ∃ k : ℕ, ϖ ∣ (VariableChange.mk 1 r 0 t • W).a₁ ∧
      ϖ ∣ (VariableChange.mk 1 r 0 t • W).a₂ ∧ ¬ ϖ ^ 2 ∣ (VariableChange.mk 1 r 0 t • W).a₂ ∧
      (ϖ ^ (k + 2) ∣ (VariableChange.mk 1 r 0 t • W).a₃ ∧
          ϖ ^ (k + 3) ∣ (VariableChange.mk 1 r 0 t • W).a₄ ∧
          ϖ ^ (2 * k + 4) ∣ (VariableChange.mk 1 r 0 t • W).a₆ ∧
          ¬ ϖ ^ (2 * k + 5) ∣ (VariableChange.mk 1 r 0 t • W).b₆ ∧ ϖ ^ (2 * k + 7) ∣ W.Δ ∨
        ϖ ^ (k + 3) ∣ (VariableChange.mk 1 r 0 t • W).a₃ ∧
          ϖ ^ (k + 3) ∣ (VariableChange.mk 1 r 0 t • W).a₄ ∧
          ϖ ^ (2 * k + 5) ∣ (VariableChange.mk 1 r 0 t • W).a₆ ∧
          ¬ ϖ ^ (2 * k + 7) ∣ discrim (VariableChange.mk 1 r 0 t • W).a₂
            (VariableChange.mk 1 r 0 t • W).a₄ (VariableChange.mk 1 r 0 t • W).a₆ ∧
          ϖ ^ (2 * k + 8) ∣ W.Δ) := by
  
  have hC (r t r' t' : R) : VariableChange.mk 1 r' 0 t' • VariableChange.mk 1 r 0 t • W =
      VariableChange.mk 1 (r + r') 0 (t + t') • W := by
    rw [smul_smul]
    congr 1
    ext <;> simp [VariableChange.mul_def, add_comm]
  
  
  obtain ⟨N, hN⟩ := FiniteMultiplicity.of_not_isUnit hϖ.not_isUnit hΔ
  obtain ⟨k, r, t, hM, hW⟩ : ∃ (k : ℕ) (r t : R), ¬ ϖ ^ (2 * k + (N + 1)) ∣ W.Δ ∧
      IsTateOddStage ϖ k (VariableChange.mk 1 r 0 t • W) := by
    refine ⟨0, 0, 0, by simpa using hN, ?_⟩
    rw [← VariableChange.one_def, one_smul]
    exact ⟨h₁, h₂, h₂', h₃, h₄, h₆⟩
  clear hN
  generalize N + 1 = M at hM
  induction M generalizing k r t with
  | zero =>
    exact absurd ((pow_dvd_pow ϖ (by omega)).trans
      (variableChange_translate_Δ W r t ▸ hW.pow_dvd_Δ)) hM
  | succ M ih =>
    by_cases hb₆ : ϖ ^ (2 * k + 5) ∣ (VariableChange.mk 1 r 0 t • W).b₆
    · obtain ⟨t', hW'⟩ := hW.exists_isTateEvenStage hϖ hb₆
      simp only [hC, add_zero] at hW'
      by_cases hd : ϖ ^ (2 * k + 7) ∣ discrim (VariableChange.mk 1 r 0 (t + t') • W).a₂
          (VariableChange.mk 1 r 0 (t + t') • W).a₄ (VariableChange.mk 1 r 0 (t + t') • W).a₆
      · obtain ⟨r', hW''⟩ := hW'.exists_isTateOddStage hϖ hd
        simp only [hC, add_zero] at hW''
        exact ih (k + 1) (r + r') (t + t') hW'' (fun h ↦ hM ((pow_dvd_pow ϖ (by omega)).trans h))
      · obtain ⟨g₁, g₂, g₂', g₃, g₄, g₆⟩ := hW'
        exact ⟨r, t + t', k, g₁, g₂, g₂', Or.inr ⟨g₃, g₄, g₆, hd,
          variableChange_translate_Δ W r (t + t') ▸
            IsTateEvenStage.pow_dvd_Δ ⟨g₁, g₂, g₂', g₃, g₄, g₆⟩⟩⟩
    · obtain ⟨g₁, g₂, g₂', g₃, g₄, g₆⟩ := hW
      exact ⟨r, t, k, g₁, g₂, g₂', Or.inl ⟨g₃, g₄, g₆, hb₆,
        variableChange_translate_Δ W r t ▸ IsTateOddStage.pow_dvd_Δ ⟨g₁, g₂, g₂', g₃, g₄, g₆⟩⟩⟩
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Symbol
section
section
namespace TauCeti
inductive ReductionSymbol where
  
  | I (n : ℕ)
  
  | II
  
  | III
  
  | IV
  
  | IStar (n : ℕ)
  
  | IVStar
  
  | IIIStar
  
  | IIStar
  deriving DecidableEq, Repr
namespace ReductionSymbol
def componentCount : ReductionSymbol → ℕ
  | .I n => max 1 n
  | .II => 1
  | .III => 2
  | .IV => 3
  | .IStar n => n + 5
  | .IVStar => 7
  | .IIIStar => 8
  | .IIStar => 9
@[simp]
theorem componentCount_I (n : ℕ) : (I n).componentCount = max 1 n := (rfl)
@[simp]
theorem componentCount_II : II.componentCount = 1 := (rfl)
@[simp]
theorem componentCount_III : III.componentCount = 2 := (rfl)
@[simp]
theorem componentCount_IV : IV.componentCount = 3 := (rfl)
@[simp]
theorem componentCount_IStar (n : ℕ) : (IStar n).componentCount = n + 5 := (rfl)
@[simp]
theorem componentCount_IVStar : IVStar.componentCount = 7 := (rfl)
@[simp]
theorem componentCount_IIIStar : IIIStar.componentCount = 8 := (rfl)
@[simp]
theorem componentCount_IIStar : IIStar.componentCount = 9 := (rfl)
end ReductionSymbol
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Additive
section
section
namespace WeierstrassCurve
open _root_.IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {ϖ : R}
omit [IsDiscreteValuationRing R] in
private theorem dvd_a₄_of_dvd_b₈ (hp : Prime ϖ) (V : WeierstrassCurve R) (h₁ : ϖ ∣ V.a₁)
    (h₂ : ϖ ∣ V.a₂) (h₃ : ϖ ^ 2 ∣ V.a₃) (h₆ : ϖ ^ 3 ∣ V.a₆) (hb₈ : ϖ ^ 3 ∣ V.b₈) :
    ϖ ^ 2 ∣ V.a₄ := by
  have h₄ : ϖ ^ 2 * ϖ ∣ V.a₄ ^ 2 := by
    obtain ⟨x₁, hx₁⟩ := h₁
    obtain ⟨x₂, hx₂⟩ := h₂
    obtain ⟨x₃, hx₃⟩ := h₃
    obtain ⟨x₆, hx₆⟩ := h₆
    obtain ⟨y, hy⟩ := hb₈
    refine ⟨ϖ ^ 2 * x₁ ^ 2 * x₆ + 4 * ϖ * x₂ * x₆ - x₁ * x₃ * V.a₄ + ϖ ^ 2 * x₂ * x₃ ^ 2 - y, ?_⟩
    have hb := hy
    rw [b₈, hx₁, hx₂, hx₃, hx₆] at hb
    linear_combination -hb
  obtain ⟨c, hc⟩ := hp.dvd_of_dvd_pow (dvd_trans (dvd_mul_left ϖ _) h₄)
  rw [hc, mul_pow, mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)] at h₄
  rw [hc, sq ϖ]
  exact mul_dvd_mul_left ϖ (hp.dvd_of_dvd_pow h₄)
theorem exists_variableChange_dvd_a₁_a₂_a₃_a₄_a₆ [PerfectField (ResidueField R)]
    (hϖ : Irreducible ϖ) (W : WeierstrassCurve R) (hb₂ : ϖ ∣ W.b₂) (ha₆ : ϖ ^ 2 ∣ W.a₆)
    (hb₆ : ϖ ^ 3 ∣ W.b₆) (hb₈ : ϖ ^ 3 ∣ W.b₈) :
    ∃ s t : R, ϖ ∣ (VariableChange.mk 1 0 s t • W).a₁ ∧ ϖ ∣ (VariableChange.mk 1 0 s t • W).a₂ ∧
      ϖ ^ 2 ∣ (VariableChange.mk 1 0 s t • W).a₃ ∧ ϖ ^ 2 ∣ (VariableChange.mk 1 0 s t • W).a₄ ∧
      ϖ ^ 3 ∣ (VariableChange.mk 1 0 s t • W).a₆ := by
  have hp : Prime ϖ := hϖ.prime
  have key (x : R) : x ∈ maximalIdeal R ↔ ϖ ∣ x := by
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
  
  obtain ⟨s, hs₁, hs₂⟩ :=
    TauCeti.IsLocalRing.exists_add_two_mul_mem_maximalIdeal_and_sub_mul_sub_sq_mem_maximalIdeal
      (a := W.a₁) (b := W.a₂) ((key _).2 (by rwa [b₂] at hb₂))
  rw [key] at hs₁ hs₂
  
  obtain ⟨α, hα⟩ : ϖ ∣ W.a₃ := hp.dvd_of_dvd_pow (n := 2) <| by
    have : W.a₃ ^ 2 = W.b₆ - 4 * W.a₆ := by rw [b₆]; ring
    rw [this]
    exact dvd_sub ((dvd_pow_self ϖ three_ne_zero).trans hb₆)
      (((dvd_pow_self ϖ two_ne_zero).trans ha₆).mul_left 4)
  obtain ⟨β, hβ⟩ := ha₆
  
  have hαβ : ϖ ∣ α ^ 2 + 4 * β := by
    have h : ϖ ^ 2 * ϖ ∣ ϖ ^ 2 * (α ^ 2 + 4 * β) := by
      rw [← pow_succ]
      convert hb₆ using 1
      rw [b₆, hα, hβ]
      ring
    rwa [mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)] at h
  obtain ⟨τ, hτ₁, hτ₂⟩ :=
    TauCeti.IsLocalRing.exists_add_two_mul_mem_maximalIdeal_and_sub_mul_sub_sq_mem_maximalIdeal
      ((key _).2 hαβ)
  rw [key] at hτ₁ hτ₂
  refine ⟨s, ϖ * τ, ?_⟩
  set V := VariableChange.mk 1 0 s (ϖ * τ) • W with hV
  have hV₁ : V.a₁ = W.a₁ + 2 * s := by simp [hV, variableChange_a₁]
  have hV₂ : V.a₂ = W.a₂ - s * W.a₁ - s ^ 2 := by simp [hV, variableChange_a₂]
  have hV₃ : V.a₃ = ϖ * (α + 2 * τ) := by simp [hV, variableChange_a₃, hα]; ring
  have hV₆ : V.a₆ = ϖ ^ 2 * (β - τ * α - τ ^ 2) := by
    simp [hV, variableChange_a₆, hα, hβ]; ring
  have hV₈ : V.b₈ = W.b₈ := by simp [hV, variableChange_b₈]
  have h₁ : ϖ ∣ V.a₁ := hV₁ ▸ hs₁
  have h₂ : ϖ ∣ V.a₂ := hV₂ ▸ hs₂
  have h₃ : ϖ ^ 2 ∣ V.a₃ := by rw [hV₃, sq]; exact mul_dvd_mul_left ϖ hτ₁
  have h₆ : ϖ ^ 3 ∣ V.a₆ := by rw [hV₆, pow_succ ϖ 2]; exact mul_dvd_mul_left _ hτ₂
  refine ⟨h₁, h₂, h₃, ?_, h₆⟩
  exact dvd_a₄_of_dvd_b₈ hp V h₁ h₂ h₃ h₆ (by rw [hV₈]; exact hb₈)
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum in
theorem not_isMinimal_baseChange_of_pow_dvd (hϖ : Irreducible ϖ) (W : WeierstrassCurve R)
    (hΔ : W.Δ ≠ 0) (h₁ : ϖ ∣ W.a₁) (h₂ : ϖ ^ 2 ∣ W.a₂) (h₃ : ϖ ^ 3 ∣ W.a₃) (h₄ : ϖ ^ 4 ∣ W.a₄)
    (h₆ : ϖ ^ 6 ∣ W.a₆) : ¬ IsMinimal R (W.baseChange K) := by
  intro hmin
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  obtain ⟨c₃, hc₃⟩ := h₃
  obtain ⟨c₄, hc₄⟩ := h₄
  obtain ⟨c₆, hc₆⟩ := h₆
  have hϖ₀ : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hϖ.ne_zero
  let C : VariableChange K := ⟨Units.mk0 _ hϖ₀, 0, 0, 0⟩
  
  have hC : C • W.baseChange K = (⟨c₁, c₂, c₃, c₄, c₆⟩ : WeierstrassCurve R).baseChange K := by
    ext <;> simp [C, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, baseChange, hc₁, hc₂, hc₃, hc₄, hc₆] <;> field_simp
  have : IsIntegral R (C • W.baseChange K) := ⟨⟨_, hC⟩⟩
  have hle := valuation_Δ_le_of_isMinimal_smul R (W₁ := W.baseChange K) C rfl
  rw [variableChange_Δ, map_mul, map_pow] at hle
  have hvΔ : valuation K (maximalIdeal R) (W.baseChange K).Δ ≠ 0 := by
    rw [Valuation.ne_zero_iff, baseChange, map_Δ]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hΔ
  have hv : valuation K (maximalIdeal R) (algebraMap R K ϖ) < 1 :=
    (valuation_lt_one_iff_mem _ _).2 ((mem_maximalIdeal _).2 hϖ.not_isUnit)
  have hv' : 1 < valuation K (maximalIdeal R) ↑(C.u⁻¹) := by
    simp only [C, Units.val_inv_eq_inv_val, Units.val_mk0, map_inv₀]
    exact one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 hϖ₀, hv⟩
  have := mul_lt_mul_of_pos_right (one_lt_pow₀ hv' (by norm_num : (12 : ℕ) ≠ 0))
    (zero_lt_iff.2 hvΔ)
  rw [one_mul] at this
  exact (this.trans_le hle).false
end WeierstrassCurve
namespace TauCeti
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (ϖ : R)
end TauCeti
end
end

-- TauCeti.Algebra.Polynomial.Cubic.TripleRoot
section
open Polynomial
namespace TauCeti.Polynomial
theorem cubic_eq_X_sub_C_pow_three_iff {R : Type*} [CommRing R] {b c d ρ : R} :
    X ^ 3 + C b * X ^ 2 + C c * X + C d = (X - C ρ) ^ 3 ↔
      b = -3 * ρ ∧ c = 3 * ρ ^ 2 ∧ d = -ρ ^ 3 := by
  have hcube : (X - C ρ) ^ 3 = (⟨1, -3 * ρ, 3 * ρ ^ 2, -ρ ^ 3⟩ : Cubic R).toPoly := by
    rw [pow_succ, sq, Cubic.prod_X_sub_C_eq]
    congr 2 <;> ring
  have hP : X ^ 3 + C b * X ^ 2 + C c * X + C d = (⟨1, b, c, d⟩ : Cubic R).toPoly := by
    simp [Cubic.toPoly]
  rw [hcube, hP, Cubic.toPoly_injective]
  simp
theorem exists_cubic_eq_X_sub_C_pow_three_iff {k : Type*} [Field k] [PerfectField k]
    {b c d : k} :
    (∃ ρ, X ^ 3 + C b * X ^ 2 + C c * X + C d = (X - C ρ) ^ 3) ↔
      b ^ 2 = 3 * c ∧ c ^ 2 = 3 * b * d ∧ b * c = 9 * d := by
  simp only [cubic_eq_X_sub_C_pow_three_iff]
  constructor
  · rintro ⟨ρ, rfl, rfl, rfl⟩
    exact ⟨by ring, by ring, by ring⟩
  rintro ⟨hb, hc, hd⟩
  by_cases h3 : (3 : k) = 0
  · 
    have : CharP k 3 := (CharP.charP_iff_prime_eq_zero Nat.prime_three).2 (by exact_mod_cast h3)
    obtain ⟨ρ, hρ⟩ := surjective_frobenius k 3 (-d)
    rw [frobenius_def] at hρ
    obtain rfl : b = 0 := by simpa [h3] using hb
    obtain rfl : c = 0 := by simpa [h3] using hc
    exact ⟨ρ, by simp [h3], by simp [h3], by simp [hρ]⟩
  · 
    refine ⟨-b / 3, by field_simp, by field_simp; linear_combination -hb, ?_⟩
    field_simp
    linear_combination -b * hb - 3 * hd
end TauCeti.Polynomial
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.TripleRoot
section
section
namespace WeierstrassCurve
open _root_.IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {ϖ : R}
theorem _root_.Irreducible.exists_dvd_of_residue_cubic_eq_pow_three [PerfectField (ResidueField R)]
    (hϖ : Irreducible ϖ) {a₂ a₄ a₆ A₂ A₄ A₆ : R} (hA₂ : a₂ = ϖ * A₂) (hA₄ : a₄ = ϖ ^ 2 * A₄)
    (hA₆ : a₆ = ϖ ^ 3 * A₆) (hb : ϖ ^ 3 ∣ a₂ ^ 2 - 3 * a₄) (hc : ϖ ^ 5 ∣ a₄ ^ 2 - 3 * a₂ * a₆)
    (hd : ϖ ^ 4 ∣ a₂ * a₄ - 9 * a₆) :
    ∃ ρ : R, ϖ ∣ A₂ + 3 * ρ ∧ ϖ ∣ A₄ + 2 * ρ * A₂ + 3 * ρ ^ 2 ∧
      ϖ ∣ A₆ + ρ * A₄ + ρ ^ 2 * A₂ + ρ ^ 3 := by
  have hϖ₀ : ϖ ≠ 0 := hϖ.prime.ne_zero
  have key (x : R) : residue R x = 0 ↔ ϖ ∣ x := hϖ.residue_eq_zero_iff_dvd x
  
  have hcancel {n : ℕ} {x : R} (h : ϖ ^ n * ϖ ∣ ϖ ^ n * x) : residue R x = 0 :=
    (key x).2 ((mul_dvd_mul_iff_left (pow_ne_zero n hϖ₀)).1 h)
  have hb' : residue R A₂ ^ 2 = 3 * residue R A₄ := by
    rw [← sub_eq_zero, ← map_pow, ← map_ofNat (residue R) 3, ← map_mul, ← map_sub]
    refine hcancel (n := 2) ?_
    rw [← pow_succ]
    convert hb using 1
    rw [hA₂, hA₄]
    ring
  have hc' : residue R A₄ ^ 2 = 3 * residue R A₂ * residue R A₆ := by
    rw [← sub_eq_zero, ← map_pow, ← map_ofNat (residue R) 3, ← map_mul, ← map_mul, ← map_sub]
    refine hcancel (n := 4) ?_
    rw [← pow_succ]
    convert hc using 1
    rw [hA₂, hA₄, hA₆]
    ring
  have hd' : residue R A₂ * residue R A₄ = 9 * residue R A₆ := by
    rw [← sub_eq_zero, ← map_mul, ← map_ofNat (residue R) 9, ← map_mul, ← map_sub]
    refine hcancel (n := 3) ?_
    rw [← pow_succ]
    convert hd using 1
    rw [hA₂, hA₄, hA₆]
    ring
  obtain ⟨ρ', hρ'⟩ := TauCeti.Polynomial.exists_cubic_eq_X_sub_C_pow_three_iff.2 ⟨hb', hc', hd'⟩
  obtain ⟨ρ, rfl⟩ := residue_surjective ρ'
  obtain ⟨hρ₂, hρ₄, hρ₆⟩ := TauCeti.Polynomial.cubic_eq_X_sub_C_pow_three_iff.1 hρ'
  
  have e₂ : ϖ ∣ A₂ + 3 * ρ := (key _).1 (by
    simp only [map_add, map_mul, map_ofNat, hρ₂]; ring)
  have e₄ : ϖ ∣ A₄ + 2 * ρ * A₂ + 3 * ρ ^ 2 := (key _).1 (by
    simp only [map_add, map_mul, map_pow, map_ofNat, hρ₂, hρ₄]; ring)
  have e₆ : ϖ ∣ A₆ + ρ * A₄ + ρ ^ 2 * A₂ + ρ ^ 3 := (key _).1 (by
    simp only [map_add, map_mul, map_pow, hρ₂, hρ₄, hρ₆]; ring)
  exact ⟨ρ, e₂, e₄, e₆⟩
theorem exists_variableChange_pow_dvd_a₂_a₄_a₆ [PerfectField (ResidueField R)]
    (hϖ : Irreducible ϖ) (W : WeierstrassCurve R) (h₁ : ϖ ∣ W.a₁) (h₃ : ϖ ^ 2 ∣ W.a₃)
    (h₄ : ϖ ^ 2 ∣ W.a₄) (h₆ : ϖ ^ 3 ∣ W.a₆) (hb : ϖ ^ 3 ∣ W.a₂ ^ 2 - 3 * W.a₄)
    (hc : ϖ ^ 5 ∣ W.a₄ ^ 2 - 3 * W.a₂ * W.a₆) (hd : ϖ ^ 4 ∣ W.a₂ * W.a₄ - 9 * W.a₆) :
    ∃ r : R, ϖ ∣ (VariableChange.mk 1 r 0 0 • W).a₁ ∧ ϖ ^ 2 ∣ (VariableChange.mk 1 r 0 0 • W).a₂ ∧
      ϖ ^ 2 ∣ (VariableChange.mk 1 r 0 0 • W).a₃ ∧ ϖ ^ 3 ∣ (VariableChange.mk 1 r 0 0 • W).a₄ ∧
      ϖ ^ 4 ∣ (VariableChange.mk 1 r 0 0 • W).a₆ := by
  have hp : Prime ϖ := hϖ.prime
  
  obtain ⟨A₄, hA₄⟩ := h₄
  obtain ⟨A₆, hA₆⟩ := h₆
  obtain ⟨A₂, hA₂⟩ : ϖ ∣ W.a₂ := hp.dvd_of_dvd_pow (n := 2) <| by
    have : W.a₂ ^ 2 = (W.a₂ ^ 2 - 3 * W.a₄) + 3 * W.a₄ := by ring
    rw [this]
    exact dvd_add ((dvd_pow_self ϖ three_ne_zero).trans hb)
      (by rw [hA₄]; exact ⟨3 * ϖ * A₄, by ring⟩)
  obtain ⟨ρ, e₂, e₄, e₆⟩ :=
    hϖ.exists_dvd_of_residue_cubic_eq_pow_three hA₂ hA₄ hA₆ hb hc hd
  refine ⟨ϖ * ρ, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [variableChange_a₁] using h₁
  · have : (VariableChange.mk 1 (ϖ * ρ) 0 0 • W).a₂ = ϖ * (A₂ + 3 * ρ) := by
      simp [variableChange_a₂, hA₂]; ring
    rw [this, sq]
    exact mul_dvd_mul_left ϖ e₂
  · have : (VariableChange.mk 1 (ϖ * ρ) 0 0 • W).a₃ = W.a₃ + ϖ * ρ * W.a₁ := by
      simp [variableChange_a₃]
    rw [this, sq]
    exact dvd_add (sq ϖ ▸ h₃) (by rw [mul_assoc]; exact mul_dvd_mul_left ϖ (h₁.mul_left ρ))
  · have : (VariableChange.mk 1 (ϖ * ρ) 0 0 • W).a₄ = ϖ ^ 2 * (A₄ + 2 * ρ * A₂ + 3 * ρ ^ 2) := by
      simp [variableChange_a₄, hA₂, hA₄]; ring
    rw [this, pow_succ]
    exact mul_dvd_mul_left _ e₄
  · have : (VariableChange.mk 1 (ϖ * ρ) 0 0 • W).a₆ =
        ϖ ^ 3 * (A₆ + ρ * A₄ + ρ ^ 2 * A₂ + ρ ^ 3) := by
      simp [variableChange_a₆, hA₂, hA₄, hA₆]; ring
    rw [this, pow_succ]
    exact mul_dvd_mul_left _ e₆
theorem exists_variableChange_pow_dvd_a₃_a₆ [PerfectField (ResidueField R)]
    (hϖ : Irreducible ϖ) (W : WeierstrassCurve R) (h₁ : ϖ ∣ W.a₁) (h₂ : ϖ ^ 2 ∣ W.a₂)
    (h₄ : ϖ ^ 3 ∣ W.a₄) (h₆ : ϖ ^ 4 ∣ W.a₆) (hb₆ : ϖ ^ 5 ∣ W.b₆) :
    ∃ t : R, ϖ ∣ (VariableChange.mk 1 0 0 t • W).a₁ ∧ ϖ ^ 2 ∣ (VariableChange.mk 1 0 0 t • W).a₂ ∧
      ϖ ^ 3 ∣ (VariableChange.mk 1 0 0 t • W).a₃ ∧ ϖ ^ 3 ∣ (VariableChange.mk 1 0 0 t • W).a₄ ∧
      ϖ ^ 5 ∣ (VariableChange.mk 1 0 0 t • W).a₆ := by
  have hp : Prime ϖ := hϖ.prime
  have hϖ₀ : ϖ ^ 4 ≠ 0 := pow_ne_zero 4 hp.ne_zero
  have key (x : R) : x ∈ maximalIdeal R ↔ ϖ ∣ x := by
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
  
  obtain ⟨β, hβ⟩ := h₆
  have h₃ : ϖ ^ 4 ∣ W.a₃ ^ 2 := by
    have : W.a₃ ^ 2 = W.b₆ - 4 * W.a₆ := by rw [b₆]; ring
    rw [this]
    exact dvd_sub ((pow_dvd_pow ϖ (show 4 ≤ 5 by norm_num)).trans hb₆)
      (by rw [hβ]; exact ⟨4 * β, by ring⟩)
  obtain ⟨c, hc⟩ := hp.dvd_of_dvd_pow ((dvd_pow_self ϖ four_ne_zero).trans h₃)
  rw [hc, mul_pow, show ϖ ^ 4 = ϖ ^ 2 * ϖ ^ 2 by ring,
    mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)] at h₃
  obtain ⟨α, hα⟩ : ϖ ^ 2 ∣ W.a₃ := by
    rw [hc, sq ϖ]
    exact mul_dvd_mul_left ϖ (hp.dvd_of_dvd_pow ((dvd_pow_self ϖ two_ne_zero).trans h₃))
  
  have hαβ : ϖ ∣ α ^ 2 + 4 * β := by
    have h : ϖ ^ 4 * ϖ ∣ ϖ ^ 4 * (α ^ 2 + 4 * β) := by
      rw [← pow_succ]
      convert hb₆ using 1
      rw [b₆, hα, hβ]
      ring
    rwa [mul_dvd_mul_iff_left hϖ₀] at h
  obtain ⟨τ, hτ₁, hτ₂⟩ :=
    TauCeti.IsLocalRing.exists_add_two_mul_mem_maximalIdeal_and_sub_mul_sub_sq_mem_maximalIdeal
      ((key _).2 hαβ)
  rw [key] at hτ₁ hτ₂
  refine ⟨ϖ ^ 2 * τ, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [variableChange_a₁] using h₁
  · simpa [variableChange_a₂] using h₂
  · have : (VariableChange.mk 1 0 0 (ϖ ^ 2 * τ) • W).a₃ = ϖ ^ 2 * (α + 2 * τ) := by
      simp [variableChange_a₃, hα]; ring
    rw [this, pow_succ]
    exact mul_dvd_mul_left _ hτ₁
  · have : (VariableChange.mk 1 0 0 (ϖ ^ 2 * τ) • W).a₄ = W.a₄ - ϖ ^ 2 * τ * W.a₁ := by
      simp [variableChange_a₄]
    rw [this, pow_succ]
    exact dvd_sub (pow_succ ϖ 2 ▸ h₄) (by rw [mul_assoc]; exact mul_dvd_mul_left _ (h₁.mul_left τ))
  · have : (VariableChange.mk 1 0 0 (ϖ ^ 2 * τ) • W).a₆ = ϖ ^ 4 * (β - τ * α - τ ^ 2) := by
      simp [variableChange_a₆, hα, hβ]; ring
    rw [this, pow_succ]
    exact mul_dvd_mul_left _ hτ₂
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
theorem exists_variableChange_not_pow_dvd_b₆_or_a₄_or_a₆ [PerfectField (ResidueField R)]
    (hϖ : Irreducible ϖ) (W : WeierstrassCurve R) (hΔ : W.Δ ≠ 0)
    [IsMinimal R (W.baseChange K)] (h₁ : ϖ ∣ W.a₁) (h₃ : ϖ ^ 2 ∣ W.a₃) (h₄ : ϖ ^ 2 ∣ W.a₄)
    (h₆ : ϖ ^ 3 ∣ W.a₆) (hb : ϖ ^ 3 ∣ W.a₂ ^ 2 - 3 * W.a₄)
    (hc : ϖ ^ 5 ∣ W.a₄ ^ 2 - 3 * W.a₂ * W.a₆) (hd : ϖ ^ 4 ∣ W.a₂ * W.a₄ - 9 * W.a₆) :
    ∃ r t : R, ϖ ∣ (VariableChange.mk 1 r 0 t • W).a₁ ∧
      ϖ ^ 2 ∣ (VariableChange.mk 1 r 0 t • W).a₂ ∧ ϖ ^ 2 ∣ (VariableChange.mk 1 r 0 t • W).a₃ ∧
      ϖ ^ 3 ∣ (VariableChange.mk 1 r 0 t • W).a₄ ∧ ϖ ^ 4 ∣ (VariableChange.mk 1 r 0 t • W).a₆ ∧
      (¬ ϖ ^ 5 ∣ (VariableChange.mk 1 r 0 t • W).b₆ ∨
        ϖ ^ 3 ∣ (VariableChange.mk 1 r 0 t • W).a₃ ∧ ϖ ^ 5 ∣ (VariableChange.mk 1 r 0 t • W).a₆ ∧
          (¬ ϖ ^ 4 ∣ (VariableChange.mk 1 r 0 t • W).a₄ ∨
            ¬ ϖ ^ 6 ∣ (VariableChange.mk 1 r 0 t • W).a₆)) := by
  obtain ⟨r, g₁, g₂, g₃, g₄, g₆⟩ :=
    exists_variableChange_pow_dvd_a₂_a₄_a₆ hϖ W h₁ h₃ h₄ h₆ hb hc hd
  set V := VariableChange.mk 1 r 0 0 • W with hV
  by_cases hb₆ : ϖ ^ 5 ∣ V.b₆
  · obtain ⟨t, k₁, k₂, k₃, k₄, k₆⟩ := exists_variableChange_pow_dvd_a₃_a₆ hϖ V g₁ g₂ g₄ g₆ hb₆
    
    have hC : VariableChange.mk 1 r 0 t • W = VariableChange.mk 1 0 0 t • V := by
      rw [hV, smul_smul]
      congr 1
      ext <;> simp [VariableChange.mul_def]
    refine ⟨r, t, ?_⟩
    rw [hC]
    refine ⟨k₁, k₂, (pow_dvd_pow ϖ (by norm_num)).trans k₃, k₄,
      (pow_dvd_pow ϖ (by norm_num)).trans k₆, Or.inr ⟨k₃, k₆, ?_⟩⟩
    
    by_contra! h
    refine not_isMinimal_baseChange_of_pow_dvd (K := K) hϖ _ ?_ k₁ k₂ k₃ h.1 h.2 ?_
    · simpa [variableChange_Δ, hV] using hΔ
    · rw [← hC, baseChange, ← map_variableChange]
      exact isMinimal_baseChange_smul R (W.baseChange K) _
  · exact ⟨r, 0, g₁, g₂, g₃, g₄, g₆, Or.inl hb₆⟩
end WeierstrassCurve
end
end

-- TauCeti.Algebra.Polynomial.Cubic.RepeatedRoot
section
open Polynomial
namespace TauCeti.Polynomial
theorem cubic_eq_X_sub_C_sq_mul_X_sub_C_iff {R : Type*} [CommRing R] {b c d ρ σ : R} :
    X ^ 3 + C b * X ^ 2 + C c * X + C d = (X - C ρ) ^ 2 * (X - C σ) ↔
      b = -(ρ + ρ + σ) ∧ c = ρ * ρ + ρ * σ + ρ * σ ∧ d = -(ρ * ρ * σ) := by
  rw [sq (X - C ρ), Cubic.prod_X_sub_C_eq]
  have hP : X ^ 3 + C b * X ^ 2 + C c * X + C d = (⟨1, b, c, d⟩ : Cubic R).toPoly := by
    simp [Cubic.toPoly]
  rw [hP, Cubic.toPoly_injective]
  simp
variable {k : Type*} [Field k] [PerfectField k] {b c d : k}
theorem exists_cubic_eq_X_sub_C_pow_three_iff_discr_eq_zero_and_b_sq_eq_three_c :
    (∃ ρ : k, X ^ 3 + C b * X ^ 2 + C c * X + C d = (X - C ρ) ^ 3) ↔
      (⟨1, b, c, d⟩ : Cubic k).discr = 0 ∧ b ^ 2 = 3 * c := by
  constructor
  · rintro ⟨ρ, hρ⟩
    obtain ⟨rfl, rfl, rfl⟩ := cubic_eq_X_sub_C_pow_three_iff.1 hρ
    simp only [Cubic.discr, one_pow]
    constructor <;> ring
  · rintro ⟨hD, hb⟩
    simp only [Cubic.discr, one_pow] at hD
    have hB : b ^ 2 - 3 * c = 0 := sub_eq_zero.mpr hb
    have hS : b * c - 9 * d = 0 := by
      have hs : (b * c - 9 * d) ^ 2 = 0 := by
        linear_combination 4 * (c ^ 2 - 3 * b * d) * hB - 3 * hD
      exact (pow_eq_zero_iff two_ne_zero).1 hs
    have hC : c ^ 2 = 3 * b * d := by
      by_cases h3 : (3 : k) = 0
      · have hb : b = 0 := (pow_eq_zero_iff two_ne_zero).1 (by simpa [h3] using hB)
        have hc : c = 0 := by
          have hc3 : c ^ 3 = 0 := by
            rw [hb] at hD
            have h27 : (27 : k) = 0 := by linear_combination 9 * h3
            have h4 : (4 : k) = 1 := by linear_combination h3
            simpa [h27, h4] using hD
          exact (pow_eq_zero_iff three_ne_zero).1 hc3
        simp [hc, h3]
      · apply (mul_left_cancel₀ h3)
        linear_combination b * hS - c * hB
    exact exists_cubic_eq_X_sub_C_pow_three_iff.2 ⟨hb, hC, sub_eq_zero.mp hS⟩
theorem cubic_discr_eq_zero_iff :
    (⟨1, b, c, d⟩ : Cubic k).discr = 0 ↔
      ∃ ρ σ : k, X ^ 3 + C b * X ^ 2 + C c * X + C d = (X - C ρ) ^ 2 * (X - C σ) := by
  constructor
  · intro hD
    by_cases hB : b ^ 2 - 3 * c = 0
    · obtain ⟨ρ, hρ⟩ :=
        exists_cubic_eq_X_sub_C_pow_three_iff_discr_eq_zero_and_b_sq_eq_three_c.2
          ⟨hD, sub_eq_zero.mp hB⟩
      exact ⟨ρ, ρ, by simpa only [pow_succ] using hρ⟩
    · simp only [Cubic.discr, one_pow] at hD
      
      
      have hroot : ∃ ρ : k, 3 * ρ ^ 2 + 2 * b * ρ + c = 0 ∧
          ρ ^ 3 + b * ρ ^ 2 + c * ρ + d = 0 := by
        by_cases h2 : (2 : k) = 0
        · have : CharP k 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2
            (by exact_mod_cast h2)
          obtain ⟨ρ, hρ⟩ := surjective_frobenius k 2 c
          rw [frobenius_def] at hρ
          have hd : d = b * c := by
            have hs : (d - b * c) ^ 2 = 0 := by
              linear_combination hD +
                (2 * c ^ 3 + 2 * b ^ 3 * d + 14 * d ^ 2 - 10 * b * c * d) * h2
            exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).1 hs)
          refine ⟨ρ, ?_, ?_⟩
          · linear_combination hρ + (ρ ^ 2 + b * ρ + c) * h2
          · linear_combination (ρ + b) * hρ + hd + (b * c + ρ * c) * h2
        · refine ⟨(9 * d - b * c) / (2 * (b ^ 2 - 3 * c)), ?_, ?_⟩
          · field_simp [h2, hB]
            linear_combination -9 * hD
          · field_simp [h2, hB]
            
            have hB' : b ^ 2 - c * 3 ≠ 0 := by simpa only [mul_comm c 3] using hB
            field_simp [hB']
            linear_combination (-2 * b ^ 3 + 9 * b * c - 27 * d) * hD
      obtain ⟨ρ, hder, heval⟩ := hroot
      refine ⟨ρ, -b - 2 * ρ, cubic_eq_X_sub_C_sq_mul_X_sub_C_iff.2 ⟨by ring, ?_, ?_⟩⟩
      · linear_combination hder
      · linear_combination heval - ρ * hder
  · rintro ⟨ρ, σ, h⟩
    obtain ⟨rfl, rfl, rfl⟩ := cubic_eq_X_sub_C_sq_mul_X_sub_C_iff.1 h
    simp only [Cubic.discr, one_pow]
    ring
theorem cubic_root_trichotomy :
    (⟨1, b, c, d⟩ : Cubic k).discr ≠ 0 ∨
      (∃ ρ σ : k, ρ ≠ σ ∧
        X ^ 3 + C b * X ^ 2 + C c * X + C d = (X - C ρ) ^ 2 * (X - C σ)) ∨
      ∃ ρ : k, X ^ 3 + C b * X ^ 2 + C c * X + C d = (X - C ρ) ^ 3 := by
  by_cases hD : (⟨1, b, c, d⟩ : Cubic k).discr = 0
  · obtain ⟨ρ, σ, h⟩ := cubic_discr_eq_zero_iff.1 hD
    by_cases heq : ρ = σ
    · exact Or.inr (Or.inr ⟨ρ, by simpa only [← heq, pow_succ] using h⟩)
    · exact Or.inr (Or.inl ⟨ρ, σ, heq, h⟩)
  · exact Or.inl hD
end TauCeti.Polynomial
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Terminal
section
section
namespace WeierstrassCurve
open _root_.IsLocalRing IsDiscreteValuationRing TauCeti
section CommRing
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (ϖ : R)
def IsTateTerminal : ReductionSymbol → Prop
  | .I 0 => ¬ ϖ ∣ W.Δ
  | .I (n + 1) => ϖ ∣ W.a₃ ∧ ϖ ∣ W.a₄ ∧ ϖ ∣ W.a₆ ∧ ¬ ϖ ∣ W.b₂ ∧ ϖ ^ (n + 1) ∣ W.Δ ∧
      ¬ ϖ ^ (n + 2) ∣ W.Δ
  | .II => ϖ ∣ W.b₂ ∧ ϖ ∣ W.a₃ ∧ ϖ ∣ W.a₄ ∧ ϖ ∣ W.a₆ ∧ ¬ ϖ ^ 2 ∣ W.a₆
  | .III => ϖ ∣ W.b₂ ∧ ϖ ∣ W.a₃ ∧ ϖ ∣ W.a₄ ∧ ϖ ^ 2 ∣ W.a₆ ∧ ¬ ϖ ^ 3 ∣ W.b₈
  | .IV => ϖ ∣ W.b₂ ∧ ϖ ∣ W.a₃ ∧ ϖ ∣ W.a₄ ∧ ϖ ^ 2 ∣ W.a₆ ∧ ϖ ^ 3 ∣ W.b₈ ∧ ¬ ϖ ^ 3 ∣ W.b₆
  | .IStar 0 => ϖ ∣ W.a₁ ∧ ϖ ∣ W.a₂ ∧ ϖ ^ 2 ∣ W.a₃ ∧ ϖ ^ 2 ∣ W.a₄ ∧ ϖ ^ 3 ∣ W.a₆ ∧
      ¬ ϖ ^ 7 ∣ (Cubic.mk 1 W.a₂ W.a₄ W.a₆).discr
  | .IStar (n + 1) =>
      (∃ k, n = 2 * k ∧ IsTateOddStage ϖ k W ∧ ¬ ϖ ^ (2 * k + 5) ∣ W.b₆) ∨
        ∃ k, n = 2 * k + 1 ∧ IsTateEvenStage ϖ k W ∧ ¬ ϖ ^ (2 * k + 7) ∣ discrim W.a₂ W.a₄ W.a₆
  | .IVStar => ϖ ∣ W.a₁ ∧ ϖ ^ 2 ∣ W.a₂ ∧ ϖ ^ 2 ∣ W.a₃ ∧ ϖ ^ 3 ∣ W.a₄ ∧ ϖ ^ 4 ∣ W.a₆ ∧
      ¬ ϖ ^ 5 ∣ W.b₆
  | .IIIStar => ϖ ∣ W.a₁ ∧ ϖ ^ 2 ∣ W.a₂ ∧ ϖ ^ 3 ∣ W.a₃ ∧ ϖ ^ 3 ∣ W.a₄ ∧ ϖ ^ 5 ∣ W.a₆ ∧
      ¬ ϖ ^ 4 ∣ W.a₄
  | .IIStar => ϖ ∣ W.a₁ ∧ ϖ ^ 2 ∣ W.a₂ ∧ ϖ ^ 3 ∣ W.a₃ ∧ ϖ ^ 4 ∣ W.a₄ ∧ ϖ ^ 5 ∣ W.a₆ ∧
      ¬ ϖ ^ 6 ∣ W.a₆
variable {W ϖ}
@[simp]
theorem isTateTerminal_I_zero : W.IsTateTerminal ϖ (.I 0) ↔ ¬ ϖ ∣ W.Δ :=
  Iff.rfl
@[simp]
theorem isTateTerminal_I_add_one {n : ℕ} : W.IsTateTerminal ϖ (.I (n + 1)) ↔
    ϖ ∣ W.a₃ ∧ ϖ ∣ W.a₄ ∧ ϖ ∣ W.a₆ ∧ ¬ ϖ ∣ W.b₂ ∧ ϖ ^ (n + 1) ∣ W.Δ ∧ ¬ ϖ ^ (n + 2) ∣ W.Δ :=
  Iff.rfl
@[simp]
theorem isTateTerminal_II : W.IsTateTerminal ϖ .II ↔
    ϖ ∣ W.b₂ ∧ ϖ ∣ W.a₃ ∧ ϖ ∣ W.a₄ ∧ ϖ ∣ W.a₆ ∧ ¬ ϖ ^ 2 ∣ W.a₆ :=
  Iff.rfl
@[simp]
theorem isTateTerminal_III : W.IsTateTerminal ϖ .III ↔
    ϖ ∣ W.b₂ ∧ ϖ ∣ W.a₃ ∧ ϖ ∣ W.a₄ ∧ ϖ ^ 2 ∣ W.a₆ ∧ ¬ ϖ ^ 3 ∣ W.b₈ :=
  Iff.rfl
@[simp]
theorem isTateTerminal_IV : W.IsTateTerminal ϖ .IV ↔
    ϖ ∣ W.b₂ ∧ ϖ ∣ W.a₃ ∧ ϖ ∣ W.a₄ ∧ ϖ ^ 2 ∣ W.a₆ ∧ ϖ ^ 3 ∣ W.b₈ ∧ ¬ ϖ ^ 3 ∣ W.b₆ :=
  Iff.rfl
@[simp]
theorem isTateTerminal_IStar_zero : W.IsTateTerminal ϖ (.IStar 0) ↔
    ϖ ∣ W.a₁ ∧ ϖ ∣ W.a₂ ∧ ϖ ^ 2 ∣ W.a₃ ∧ ϖ ^ 2 ∣ W.a₄ ∧ ϖ ^ 3 ∣ W.a₆ ∧
      ¬ ϖ ^ 7 ∣ (Cubic.mk 1 W.a₂ W.a₄ W.a₆).discr :=
  Iff.rfl
@[simp]
theorem isTateTerminal_IStar_add_one {n : ℕ} : W.IsTateTerminal ϖ (.IStar (n + 1)) ↔
    (∃ k, n = 2 * k ∧ IsTateOddStage ϖ k W ∧ ¬ ϖ ^ (2 * k + 5) ∣ W.b₆) ∨
      ∃ k, n = 2 * k + 1 ∧ IsTateEvenStage ϖ k W ∧ ¬ ϖ ^ (2 * k + 7) ∣ discrim W.a₂ W.a₄ W.a₆ :=
  Iff.rfl
theorem IsTateTerminal.isTateOddStage_zero_of_IStar {n : ℕ}
    (h : W.IsTateTerminal ϖ (.IStar (n + 1))) :
    IsTateOddStage ϖ 0 W := by
  rcases isTateTerminal_IStar_add_one.1 h with ⟨k, -, hs, -⟩ | ⟨k, -, hs, -⟩
  · obtain ⟨h₁, h₂, h₂', h₃, h₄, h₆⟩ := isTateOddStage_iff.1 hs
    exact isTateOddStage_iff.2 ⟨h₁, h₂, h₂', (pow_dvd_pow ϖ (by omega)).trans h₃,
      (pow_dvd_pow ϖ (by omega)).trans h₄, (pow_dvd_pow ϖ (by omega)).trans h₆⟩
  · obtain ⟨h₁, h₂, h₂', h₃, h₄, h₆⟩ := isTateEvenStage_iff.1 hs
    exact isTateOddStage_iff.2 ⟨h₁, h₂, h₂', (pow_dvd_pow ϖ (by omega)).trans h₃,
      (pow_dvd_pow ϖ (by omega)).trans h₄, (pow_dvd_pow ϖ (by omega)).trans h₆⟩
@[simp]
theorem isTateTerminal_IVStar : W.IsTateTerminal ϖ .IVStar ↔
    ϖ ∣ W.a₁ ∧ ϖ ^ 2 ∣ W.a₂ ∧ ϖ ^ 2 ∣ W.a₃ ∧ ϖ ^ 3 ∣ W.a₄ ∧ ϖ ^ 4 ∣ W.a₆ ∧ ¬ ϖ ^ 5 ∣ W.b₆ :=
  Iff.rfl
@[simp]
theorem isTateTerminal_IIIStar : W.IsTateTerminal ϖ .IIIStar ↔
    ϖ ∣ W.a₁ ∧ ϖ ^ 2 ∣ W.a₂ ∧ ϖ ^ 3 ∣ W.a₃ ∧ ϖ ^ 3 ∣ W.a₄ ∧ ϖ ^ 5 ∣ W.a₆ ∧ ¬ ϖ ^ 4 ∣ W.a₄ :=
  Iff.rfl
@[simp]
theorem isTateTerminal_IIStar : W.IsTateTerminal ϖ .IIStar ↔
    ϖ ∣ W.a₁ ∧ ϖ ^ 2 ∣ W.a₂ ∧ ϖ ^ 3 ∣ W.a₃ ∧ ϖ ^ 4 ∣ W.a₄ ∧ ϖ ^ 5 ∣ W.a₆ ∧ ¬ ϖ ^ 6 ∣ W.a₆ :=
  Iff.rfl
theorem IsTateTerminal.dvd_b₂_and_dvd_a₃_and_dvd_a₄_and_dvd_a₆ {s : ReductionSymbol}
    (h : W.IsTateTerminal ϖ s) (hs : ∀ n, s ≠ .I n) :
    ϖ ∣ W.b₂ ∧ ϖ ∣ W.a₃ ∧ ϖ ∣ W.a₄ ∧ ϖ ∣ W.a₆ := by
  have hb₂ (h₁ : ϖ ∣ W.a₁) (h₂ : ϖ ∣ W.a₂) : ϖ ∣ W.b₂ := by
    rw [b₂]
    exact dvd_add (dvd_pow h₁ two_ne_zero) (dvd_mul_of_dvd_right h₂ 4)
  have hp {k : ℕ} {x : R} (hk : k ≠ 0) (hx : ϖ ^ k ∣ x) : ϖ ∣ x := (dvd_pow_self ϖ hk).trans hx
  match s, h with
  | .I n, _ => exact absurd rfl (hs n)
  | .II, h =>
    obtain ⟨hb₂, h₃, h₄, h₆, -⟩ := isTateTerminal_II.1 h
    exact ⟨hb₂, h₃, h₄, h₆⟩
  | .III, h =>
    obtain ⟨hb₂, h₃, h₄, h₆, -⟩ := isTateTerminal_III.1 h
    exact ⟨hb₂, h₃, h₄, hp (by omega) h₆⟩
  | .IV, h =>
    obtain ⟨hb₂, h₃, h₄, h₆, -⟩ := isTateTerminal_IV.1 h
    exact ⟨hb₂, h₃, h₄, hp (by omega) h₆⟩
  | .IStar 0, h =>
    obtain ⟨h₁, h₂, h₃, h₄, h₆, -⟩ := isTateTerminal_IStar_zero.1 h
    exact ⟨hb₂ h₁ h₂, hp (by omega) h₃, hp (by omega) h₄, hp (by omega) h₆⟩
  | .IStar (_ + 1), h =>
    rcases isTateTerminal_IStar_add_one.1 h with ⟨_, -, hW, -⟩ | ⟨_, -, hW, -⟩
    · obtain ⟨h₁, h₂, -, h₃, h₄, h₆⟩ := isTateOddStage_iff.1 hW
      exact ⟨hb₂ h₁ h₂, hp (by omega) h₃, hp (by omega) h₄, hp (by omega) h₆⟩
    · obtain ⟨h₁, h₂, -, h₃, h₄, h₆⟩ := isTateEvenStage_iff.1 hW
      exact ⟨hb₂ h₁ h₂, hp (by omega) h₃, hp (by omega) h₄, hp (by omega) h₆⟩
  | .IVStar, h =>
    obtain ⟨h₁, h₂, h₃, h₄, h₆, -⟩ := isTateTerminal_IVStar.1 h
    exact ⟨hb₂ h₁ (hp (by omega) h₂), hp (by omega) h₃, hp (by omega) h₄, hp (by omega) h₆⟩
  | .IIIStar, h =>
    obtain ⟨h₁, h₂, h₃, h₄, h₆, -⟩ := isTateTerminal_IIIStar.1 h
    exact ⟨hb₂ h₁ (hp (by omega) h₂), hp (by omega) h₃, hp (by omega) h₄, hp (by omega) h₆⟩
  | .IIStar, h =>
    obtain ⟨h₁, h₂, h₃, h₄, h₆, -⟩ := isTateTerminal_IIStar.1 h
    exact ⟨hb₂ h₁ (hp (by omega) h₂), hp (by omega) h₃, hp (by omega) h₄, hp (by omega) h₆⟩
theorem IsTateTerminal.ne_zero {s : ReductionSymbol} (h : W.IsTateTerminal ϖ s) (hs : s ≠ .I 0) :
    ϖ ≠ 0 := by
  rintro rfl
  have hz {k : ℕ} (hk : k ≠ 0) {x : R} : (0 : R) ^ k ∣ x ↔ x = 0 := by
    rw [zero_pow hk, zero_dvd_iff]
  match s, h with
  | .I 0, _ => exact hs rfl
  | .I (n + 1), h =>
    obtain ⟨-, -, -, -, hΔ, hΔ'⟩ := isTateTerminal_I_add_one.1 h
    exact hΔ' ((hz (by omega)).2 ((hz (by omega)).1 hΔ))
  | .II, h =>
    obtain ⟨-, -, -, h₆, h₆'⟩ := isTateTerminal_II.1 h
    exact h₆' ((hz two_ne_zero).2 (zero_dvd_iff.1 h₆))
  | .III, h =>
    obtain ⟨-, h₃, h₄, h₆, hb₈⟩ := isTateTerminal_III.1 h
    rw [zero_dvd_iff] at h₃ h₄
    exact hb₈ ((hz three_ne_zero).2 (by rw [b₈, h₃, h₄, (hz two_ne_zero).1 h₆]; ring))
  | .IV, h =>
    obtain ⟨-, h₃, -, h₆, -, hb₆⟩ := isTateTerminal_IV.1 h
    rw [zero_dvd_iff] at h₃
    exact hb₆ ((hz three_ne_zero).2 (by rw [b₆, h₃, (hz two_ne_zero).1 h₆]; ring))
  | .IStar 0, h =>
    obtain ⟨-, -, -, h₄, h₆, hd⟩ := isTateTerminal_IStar_zero.1 h
    exact hd ((hz (by norm_num)).2
      (by rw [Cubic.discr, (hz two_ne_zero).1 h₄, (hz three_ne_zero).1 h₆]; ring))
  | .IStar (_ + 1), h =>
    rcases isTateTerminal_IStar_add_one.1 h with ⟨_, -, hW, -⟩ | ⟨_, -, hW, -⟩
    · obtain ⟨-, h₂, h₂', -⟩ := isTateOddStage_iff.1 hW
      exact h₂' ((hz two_ne_zero).2 (zero_dvd_iff.1 h₂))
    · obtain ⟨-, h₂, h₂', -⟩ := isTateEvenStage_iff.1 hW
      exact h₂' ((hz two_ne_zero).2 (zero_dvd_iff.1 h₂))
  | .IVStar, h =>
    obtain ⟨-, -, h₃, -, h₆, hb₆⟩ := isTateTerminal_IVStar.1 h
    exact hb₆ ((hz (by norm_num)).2
      (by rw [b₆, (hz two_ne_zero).1 h₃, (hz (by norm_num)).1 h₆]; ring))
  | .IIIStar, h =>
    obtain ⟨-, -, -, h₄, -, h₄'⟩ := isTateTerminal_IIIStar.1 h
    exact h₄' ((hz (by norm_num)).2 ((hz three_ne_zero).1 h₄))
  | .IIStar, h =>
    obtain ⟨-, -, -, -, h₆, h₆'⟩ := isTateTerminal_IIStar.1 h
    exact h₆' ((hz (by norm_num)).2 ((hz (by norm_num)).1 h₆))
theorem IsTateTerminal.prime_and_not_dvd_of_IVStar (hϖ : (Ideal.span {ϖ}).IsPrime)
    (h : W.IsTateTerminal ϖ .IVStar) {A₃ A₆ : R} (h₃ : W.a₃ = ϖ ^ 2 * A₃)
    (h₆ : W.a₆ = ϖ ^ 4 * A₆) : Prime ϖ ∧ ¬ ϖ ∣ A₃ ^ 2 + 4 * A₆ := by
  obtain ⟨-, -, -, -, -, hb₆⟩ := isTateTerminal_IVStar.1 h
  have hb : W.b₆ = ϖ ^ 4 * (A₃ ^ 2 + 4 * A₆) := by
    rw [b₆, h₃, h₆]
    ring
  refine ⟨(Ideal.span_singleton_prime (h.ne_zero nofun)).1 hϖ, fun hd ↦ hb₆ ?_⟩
  rw [hb, pow_succ]
  exact mul_dvd_mul_left _ hd
end CommRing
section DiscreteValuationRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {ϖ : R}
  {W : WeierstrassCurve R}
theorem pow_seven_dvd_discr_iff (hϖ : Irreducible ϖ) {A₂ A₄ A₆ : R} (hA₂ : W.a₂ = ϖ * A₂)
    (hA₄ : W.a₄ = ϖ ^ 2 * A₄) (hA₆ : W.a₆ = ϖ ^ 3 * A₆) :
    ϖ ^ 7 ∣ (Cubic.mk 1 W.a₂ W.a₄ W.a₆).discr ↔
      (Cubic.mk 1 (residue R A₂) (residue R A₄) (residue R A₆)).discr = 0 := by
  
  have h : (Cubic.mk 1 (ϖ * A₂) (ϖ ^ 2 * A₄) (ϖ ^ 3 * A₆)).discr =
      ϖ ^ 6 * (Cubic.mk 1 A₂ A₄ A₆).discr := by
    simp only [Cubic.discr]
    ring
  rw [hA₂, hA₄, hA₆, h, pow_succ,
    mul_dvd_mul_iff_left (pow_ne_zero 6 hϖ.ne_zero), ← Ideal.mem_span_singleton,
    ← hϖ.maximalIdeal_eq, ← residue_eq_zero_iff]
  simp [Cubic.discr, map_ofNat]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable [PerfectField (ResidueField R)]
private theorem exists_isTateTerminal_of_double_root (hϖ : Irreducible ϖ)
    (W : WeierstrassCurve R) (hΔ : W.Δ ≠ 0) (h₁ : ϖ ∣ W.a₁) (h₃ : ϖ ^ 2 ∣ W.a₃) {A₂ A₄ A₆ : R}
    (hA₂ : W.a₂ = ϖ * A₂) (hA₄ : W.a₄ = ϖ ^ 2 * A₄) (hA₆ : W.a₆ = ϖ ^ 3 * A₆)
    {ρ σ : ResidueField R} (hρσ : ρ ≠ σ) (hb : residue R A₂ = -(ρ + ρ + σ))
    (hc : residue R A₄ = ρ * ρ + ρ * σ + ρ * σ) (hd : residue R A₆ = -(ρ * ρ * σ)) :
    ∃ (C : VariableChange R) (s : ReductionSymbol), (C • W).IsTateTerminal ϖ s := by
  obtain ⟨r, g₁, g₂, g₂', g₃, g₄, g₆⟩ :=
    W.exists_variableChange_not_sq_dvd_a₂_and_pow_dvd_a₄_a₆ hϖ h₁ h₃ hA₂ hA₄ hA₆ ρ
      (by rw [hb, hc, hd]; ring) (by rw [hb, hc]; ring)
      (by rw [hb]; exact fun h ↦ hρσ (by linear_combination h))
  obtain ⟨r', t', k, f₁, f₂, f₂', hodd | heven⟩ :=
    exists_variableChange_not_pow_dvd_b₆_or_discrim hϖ _ (by simpa [variableChange_Δ] using hΔ)
      g₁ g₂ g₂' g₃ g₄ g₆
  · refine ⟨VariableChange.mk 1 r' 0 t' * VariableChange.mk 1 r 0 0, .IStar (2 * k + 1), ?_⟩
    rw [mul_smul, isTateTerminal_IStar_add_one]
    exact .inl ⟨k, rfl,
      isTateOddStage_iff.2 ⟨f₁, f₂, f₂', hodd.1, hodd.2.1, hodd.2.2.1⟩, hodd.2.2.2.1⟩
  · refine ⟨VariableChange.mk 1 r' 0 t' * VariableChange.mk 1 r 0 0, .IStar (2 * k + 2), ?_⟩
    rw [mul_smul, isTateTerminal_IStar_add_one]
    exact .inr ⟨k, rfl,
      isTateEvenStage_iff.2 ⟨f₁, f₂, f₂', heven.1, heven.2.1, heven.2.2.1⟩, heven.2.2.2.1⟩
private theorem exists_isTateTerminal_of_triple_root (hϖ : Irreducible ϖ)
    (W : WeierstrassCurve R) (hΔ : W.Δ ≠ 0) [IsMinimal R (W.baseChange K)] (h₁ : ϖ ∣ W.a₁)
    (h₃ : ϖ ^ 2 ∣ W.a₃) {A₂ A₄ A₆ : R} (hA₂ : W.a₂ = ϖ * A₂) (hA₄ : W.a₄ = ϖ ^ 2 * A₄)
    (hA₆ : W.a₆ = ϖ ^ 3 * A₆) (hb : residue R A₂ ^ 2 = 3 * residue R A₄)
    (hc : residue R A₄ ^ 2 = 3 * residue R A₂ * residue R A₆)
    (hd : residue R A₂ * residue R A₄ = 9 * residue R A₆) :
    ∃ (C : VariableChange R) (s : ReductionSymbol), (C • W).IsTateTerminal ϖ s := by
  have key (x : R) : residue R x = 0 ↔ ϖ ∣ x := by
    rw [residue_eq_zero_iff, hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
  obtain ⟨x, hx⟩ := (key (A₂ ^ 2 - 3 * A₄)).1 (by simp [hb, map_ofNat])
  obtain ⟨y, hy⟩ := (key (A₄ ^ 2 - 3 * A₂ * A₆)).1 (by simp [hc, map_ofNat])
  obtain ⟨z, hz⟩ := (key (A₂ * A₄ - 9 * A₆)).1 (by simp [hd, map_ofNat])
  obtain ⟨r, t, g₁, g₂, g₃, g₄, g₆, hstop⟩ :=
    W.exists_variableChange_not_pow_dvd_b₆_or_a₄_or_a₆ (K := K) hϖ hΔ h₁ h₃ ⟨A₄, hA₄⟩ ⟨A₆, hA₆⟩
      ⟨x, by rw [hA₂, hA₄]; linear_combination ϖ ^ 2 * hx⟩
      ⟨y, by rw [hA₂, hA₄, hA₆]; linear_combination ϖ ^ 4 * hy⟩
      ⟨z, by rw [hA₂, hA₄, hA₆]; linear_combination ϖ ^ 3 * hz⟩
  rcases hstop with hb₆ | ⟨k₃, k₆, hstop⟩
  · exact ⟨_, .IVStar, g₁, g₂, g₃, g₄, g₆, hb₆⟩
  by_cases k₄ : ϖ ^ 4 ∣ (VariableChange.mk 1 r 0 t • W).a₄
  · exact ⟨_, .IIStar, g₁, g₂, k₃, k₄, k₆, hstop.resolve_left (not_not_intro k₄)⟩
  · exact ⟨_, .IIIStar, g₁, g₂, k₃, g₄, k₆, k₄⟩
private theorem exists_isTateTerminal_of_stepSix (hϖ : Irreducible ϖ) (W : WeierstrassCurve R)
    (hΔ : W.Δ ≠ 0) [IsMinimal R (W.baseChange K)] (h₁ : ϖ ∣ W.a₁) (h₂ : ϖ ∣ W.a₂)
    (h₃ : ϖ ^ 2 ∣ W.a₃) (h₄ : ϖ ^ 2 ∣ W.a₄) (h₆ : ϖ ^ 3 ∣ W.a₆) :
    ∃ (C : VariableChange R) (s : ReductionSymbol), (C • W).IsTateTerminal ϖ s := by
  obtain ⟨A₂, hA₂⟩ := h₂
  obtain ⟨A₄, hA₄⟩ := h₄
  obtain ⟨A₆, hA₆⟩ := h₆
  rcases TauCeti.Polynomial.cubic_root_trichotomy (b := residue R A₂) (c := residue R A₄)
    (d := residue R A₆) with hD | ⟨ρ, σ, hρσ, hP⟩ | hP
  · refine ⟨1, .IStar 0, ?_⟩
    rw [one_smul]
    exact ⟨h₁, ⟨A₂, hA₂⟩, h₃, ⟨A₄, hA₄⟩, ⟨A₆, hA₆⟩,
      (pow_seven_dvd_discr_iff hϖ hA₂ hA₄ hA₆).not.2 hD⟩
  · obtain ⟨hb, hc, hd⟩ := TauCeti.Polynomial.cubic_eq_X_sub_C_sq_mul_X_sub_C_iff.1 hP
    exact exists_isTateTerminal_of_double_root hϖ W hΔ h₁ h₃ hA₂ hA₄ hA₆ hρσ hb hc hd
  · obtain ⟨hb, hc, hd⟩ := TauCeti.Polynomial.exists_cubic_eq_X_sub_C_pow_three_iff.1 hP
    exact exists_isTateTerminal_of_triple_root (K := K) hϖ W hΔ h₁ h₃ hA₂ hA₄ hA₆ hb hc hd
private theorem exists_isTateTerminal_of_dvd_b₂ (hϖ : Irreducible ϖ) (W : WeierstrassCurve R)
    (hΔ : W.Δ ≠ 0) [IsMinimal R (W.baseChange K)] (hb₂ : ϖ ∣ W.b₂) (h₃ : ϖ ∣ W.a₃)
    (h₄ : ϖ ∣ W.a₄) (h₆ : ϖ ∣ W.a₆) :
    ∃ (C : VariableChange R) (s : ReductionSymbol), (C • W).IsTateTerminal ϖ s := by
  by_cases h₆' : ϖ ^ 2 ∣ W.a₆
  swap
  · exact ⟨1, .II, by rw [one_smul]; exact ⟨hb₂, h₃, h₄, h₆, h₆'⟩⟩
  by_cases hb₈ : ϖ ^ 3 ∣ W.b₈
  swap
  · exact ⟨1, .III, by rw [one_smul]; exact ⟨hb₂, h₃, h₄, h₆', hb₈⟩⟩
  by_cases hb₆ : ϖ ^ 3 ∣ W.b₆
  swap
  · exact ⟨1, .IV, by rw [one_smul]; exact ⟨hb₂, h₃, h₄, h₆', hb₈, hb₆⟩⟩
  obtain ⟨s', t', g₁, g₂, g₃, g₄, g₆⟩ :=
    W.exists_variableChange_dvd_a₁_a₂_a₃_a₄_a₆ hϖ hb₂ h₆' hb₆ hb₈
  have : IsMinimal R ((VariableChange.mk 1 0 s' t' • W).baseChange K) := by
    rw [baseChange, ← map_variableChange]
    exact isMinimal_baseChange_smul R (W.baseChange K) _
  obtain ⟨C, s, h⟩ := exists_isTateTerminal_of_stepSix (K := K) hϖ _
    (by simpa [variableChange_Δ] using hΔ) g₁ g₂ g₃ g₄ g₆
  exact ⟨C * VariableChange.mk 1 0 s' t', s, by rwa [mul_smul]⟩
theorem exists_isTateTerminal (hϖ : Irreducible ϖ) (W : WeierstrassCurve R) (hΔ : W.Δ ≠ 0)
    [IsMinimal R (W.baseChange K)] :
    ∃ (C : VariableChange R) (s : ReductionSymbol), (C • W).IsTateTerminal ϖ s := by
  have key (x : R) : x ∈ IsLocalRing.maximalIdeal R ↔ ϖ ∣ x := by
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
  
  by_cases h₀ : ϖ ∣ W.Δ
  swap
  · exact ⟨1, .I 0, by rwa [one_smul, isTateTerminal_I_zero]⟩
  
  obtain ⟨r, t, hrt⟩ := W.exists_map_residue_variableChange_isSingular_zero ((key _).2 h₀)
  set V := VariableChange.mk 1 r 0 t • W with hV
  obtain ⟨h₆, h₄, h₃⟩ := map_residue_isSingular_zero_iff V |>.1 hrt
  rw [key] at h₃ h₄ h₆
  have hVΔ : V.Δ = W.Δ := by simp [hV, variableChange_Δ]
  by_cases hb₂ : ϖ ∣ V.b₂
  · 
    have : IsMinimal R (V.baseChange K) := by
      rw [hV, baseChange, ← map_variableChange]
      exact isMinimal_baseChange_smul R (W.baseChange K) _
    obtain ⟨C, s, h⟩ := exists_isTateTerminal_of_dvd_b₂ (K := K) hϖ V (hVΔ ▸ hΔ) hb₂ h₃ h₄ h₆
    exact ⟨C * VariableChange.mk 1 r 0 t, s, by rwa [mul_smul]⟩
  · 
    obtain ⟨n, u, hu⟩ := eq_unit_mul_pow_irreducible hΔ hϖ
    cases n with
    | zero =>
      rw [pow_zero, mul_one] at hu
      exact absurd (isUnit_of_dvd_unit (hu ▸ h₀) u.isUnit) hϖ.not_isUnit
    | succ n =>
      refine ⟨VariableChange.mk 1 r 0 t, .I (n + 1), ?_⟩
      rw [isTateTerminal_I_add_one, hVΔ, hu]
      refine ⟨h₃, h₄, h₆, hb₂, Dvd.intro_left _ rfl, fun h ↦ hϖ.not_isUnit ?_⟩
      rw [pow_succ, mul_comm, mul_dvd_mul_iff_right (pow_ne_zero _ hϖ.ne_zero)] at h
      exact isUnit_of_dvd_unit h u.isUnit
end DiscreteValuationRing
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.AddPolynomial
section
namespace WeierstrassCurve.Affine
open Polynomial
variable {R : Type*} [CommRing R] {W : Affine R} {x₁ x₂ x₃ y₁ ℓ ν : R}
theorem coeffs_of_addPolynomial_eq
    (h : W.addPolynomial x₁ y₁ ℓ = -((X - C x₁) * (X - C x₂) * (X - C x₃))) :
    ℓ ^ 2 + W.a₁ * ℓ - W.a₂ = x₁ + x₂ + x₃ ∧
      2 * x₁ * ℓ ^ 2 + (W.a₁ * x₁ - 2 * y₁ - W.a₃) * ℓ + (-W.a₁ * y₁ + W.a₄) =
        x₁ * x₂ + x₁ * x₃ + x₂ * x₃ ∧
      x₁ ^ 2 * ℓ ^ 2 - (2 * x₁ * y₁ + W.a₃ * x₁) * ℓ + (y₁ ^ 2 + W.a₃ * y₁ - W.a₆) =
        x₁ * x₂ * x₃ := by
  rw [addPolynomial_eq, Cubic.prod_X_sub_C_eq, neg_inj] at h
  have h' := (Cubic.toPoly_injective _ _).1 h
  exact ⟨by linear_combination -congrArg Cubic.b h', congrArg Cubic.c h',
    by linear_combination -congrArg Cubic.d h'⟩
section Field
variable {F : Type*} [Field F] [DecidableEq F] {W : Affine F} {x₁ x₂ y₁ y₂ : F}
theorem Y_eq_slope_mul_add (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) :
    y₂ = W.slope x₁ x₂ y₁ y₂ * x₂ + (y₁ - W.slope x₁ x₂ y₁ y₂ * x₁) := by
  by_cases hx : x₁ = x₂
  · rw [← Y_eq_of_Y_ne h₁ h₂ hx fun hy ↦ hxy ⟨hx, hy⟩, hx]
    ring
  · rw [slope_of_X_ne hx]
    field_simp [sub_ne_zero.2 hx]
    ring
end Field
end WeierstrassCurve.Affine
end

-- TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator
section
namespace TauCeti.IsLocalRing
open _root_.IsLocalRing
theorem mem_maximalIdeal_iff_dvd {R : Type*} [CommSemiring R] [IsLocalRing R] {ϖ : R}
    (hϖ : maximalIdeal R = Ideal.span {ϖ}) {z : R} : z ∈ maximalIdeal R ↔ ϖ ∣ z := by
  rw [hϖ, Ideal.mem_span_singleton]
theorem isUnit_iff_not_dvd {R : Type*} [CommSemiring R] [IsLocalRing R] {ϖ : R}
    (hϖ : maximalIdeal R = Ideal.span {ϖ}) {z : R} : IsUnit z ↔ ¬ ϖ ∣ z := by
  rw [← mem_maximalIdeal_iff_dvd hϖ, mem_maximalIdeal, mem_nonunits_iff, not_not]
end TauCeti.IsLocalRing
section
open _root_.IsLocalRing
theorem TauCeti.IsLocalRing.isUnit_add_of_dvd {R : Type*} [CommRing R] [IsLocalRing R] {ϖ : R}
    (hϖ : maximalIdeal R = Ideal.span {ϖ}) {a b : R} (ha : IsUnit a) (hb : ϖ ∣ b) :
    IsUnit (a + b) := by
  rw [TauCeti.IsLocalRing.isUnit_iff_not_dvd hϖ] at ha ⊢
  exact fun hd ↦ ha (by simpa using dvd_sub hd hb)
end
section
variable {G : Type*} [AddGroup G] {H : AddSubgroup G}
theorem AddSubgroup.index_dvd_two_of_add_mem (h : ∀ a b, a ∉ H → b ∉ H → a + b ∈ H) : H.index ∣ 2 := by
  refine AddSubgroup.index_dvd_two_iff'.2 ?_
  by_cases ha : ∃ a, a ∉ H
  · obtain ⟨a, ha⟩ := ha
    exact ⟨a, fun b ↦ or_iff_not_imp_right.2 (h a b ha)⟩
  · exact ⟨0, fun b ↦ Or.inr (by_contra fun hb ↦ ha ⟨b, hb⟩)⟩
theorem AddSubgroup.index_eq_three_of_two_nsmul_notMem {g : G} (hg : 2 • g ∉ H)
    (h : ∀ a, a ∈ H ∨ -g + a ∈ H ∨ g + a ∈ H) : H.index = 3 := by
  have hg₁ : g ∉ H := fun h₁ ↦ hg (H.nsmul_mem h₁ 2)
  have hf : Function.Bijective ![((0 : G) : G ⧸ H), (g : G ⧸ H), ((-g : G) : G ⧸ H)] := by
    refine ⟨?_, QuotientAddGroup.mk_surjective.forall.2 fun a ↦ ?_⟩
    · simp [Function.Injective, Fin.forall_fin_succ, QuotientAddGroup.eq, ← two_nsmul, hg, hg₁]
    · simpa [Fin.exists_fin_succ, QuotientAddGroup.eq] using h a
  rw [AddSubgroup.index, ← Nat.card_eq_of_bijective _ hf, Nat.card_fin]
end
namespace IsLocalRing
end IsLocalRing
namespace TauCeti.IsLocalRing
open _root_.IsLocalRing Ideal
variable {R : Type*} [CommRing R] [IsLocalRing R]
end TauCeti.IsLocalRing
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.SingularReduction
section
section
open _root_.IsLocalRing Polynomial
open TauCeti.IsLocalRing (isUnit_iff_not_dvd)
namespace WeierstrassCurve
variable {R : Type*} [CommRing R] [IsLocalRing R]
theorem Δ_mem_maximalIdeal_sq_of_isSingular (W : WeierstrassCurve R) {x y : R}
    (h : W.toAffine.Equation x y)
    (hs : (W.map (residue R)).toAffine.IsSingular (residue R x) (residue R y)) :
    W.Δ ∈ maximalIdeal R ^ 2 :=
  W.toAffine.Δ_mem_sq_of_equation h hs.evalEval_polynomialX_mem_maximalIdeal
    hs.evalEval_polynomialY_mem_maximalIdeal
theorem mem_maximalIdeal_of_isSingular (W : WeierstrassCurve R)
    (h₃ : W.a₃ ∈ maximalIdeal R) (h₄ : W.a₄ ∈ maximalIdeal R) (h₆ : W.a₆ ∈ maximalIdeal R)
    {x y : R} (hs : (W.map (residue R)).toAffine.IsSingular (residue R x) (residue R y)) :
    x ∈ maximalIdeal R ∧ y ∈ maximalIdeal R := by
  have h0 : (W.map (residue R)).toAffine.IsSingular 0 0 := by
    simp [(residue_eq_zero_iff _).mpr h₃, (residue_eq_zero_iff _).mpr h₄,
      (residue_eq_zero_iff _).mpr h₆]
  obtain ⟨hx, hy⟩ := Affine.eq_of_isSingular_of_isSingular hs h0
  exact ⟨(residue_eq_zero_iff x).mp hx, (residue_eq_zero_iff y).mp hy⟩
theorem a₆_mem_maximalIdeal_sq_of_isSingular (W : WeierstrassCurve R)
    (h₃ : W.a₃ ∈ maximalIdeal R) (h₄ : W.a₄ ∈ maximalIdeal R) (h₆ : W.a₆ ∈ maximalIdeal R)
    {x y : R} (h : W.toAffine.Equation x y)
    (hs : (W.map (residue R)).toAffine.IsSingular (residue R x) (residue R y)) :
    W.a₆ ∈ maximalIdeal R ^ 2 := by
  obtain ⟨hx, hy⟩ := W.mem_maximalIdeal_of_isSingular h₃ h₄ h₆ hs
  rw [Affine.equation_iff'] at h
  have ha₆ : W.a₆ = y * y + W.a₁ * (x * y) + W.a₃ * y -
      ((x * x) * x + (W.a₂ * x) * x + W.a₄ * x) := by
    linear_combination -h
  rw [ha₆, pow_two]
  refine sub_mem (add_mem (add_mem ?_ ?_) ?_) (add_mem (add_mem ?_ ?_) ?_)
  · exact Ideal.mul_mem_mul hy hy
  · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hx hy)
  · exact Ideal.mul_mem_mul h₃ hy
  · exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ hx) hx
  · exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ hx) hx
  · exact Ideal.mul_mem_mul h₄ hx
section ValuationRing
variable {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
end ValuationRing
namespace Affine
variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
  {W : Affine F} [IsIntegral v.valuationSubring W] [DecidableEq F]
theorem nonsingularReduction_eq_top_of_forall_not_isSingular
    (h : ∀ x y : v.valuationSubring, (integralModel v.valuationSubring W).toAffine.Equation x y →
      ¬ ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine.IsSingular
        (residue _ x) (residue _ y)) :
    W.nonsingularReduction v = ⊤ := by
  refine eq_top_iff.mpr fun P _ ↦ ?_
  rcases P with _ | ⟨x, y, hxy⟩
  · exact zero_mem _
  rcases le_or_gt (v x) 1 with hx | hx
  · rw [some_mem_nonsingularReduction_iff v hxy hx]
    set x₀ : v.valuationSubring := ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩
    set y₀ : v.valuationSubring := ⟨y, (v.mem_valuationSubring_iff y).mpr
      (valuation_y_le_one_of_valuation_x_le_one v hxy.left hx)⟩
    have hE : (integralModel v.valuationSubring W).toAffine.Equation x₀ y₀ :=
      (equation_integralModel_iff v).2 hxy.left
    by_contra hn
    exact h x₀ y₀ hE (isSingular_iff_equation_and_not_nonsingular.mpr ⟨hE.map _, hn⟩)
  · exact mem_nonsingularReduction_of_one_lt v (by rwa [Point.xCoord_some])
theorem nonsingularReduction_eq_top_of_Δ_notMem
    (h : (integralModel v.valuationSubring W).Δ ∉ maximalIdeal v.valuationSubring ^ 2) :
    W.nonsingularReduction v = ⊤ :=
  nonsingularReduction_eq_top_of_forall_not_isSingular v fun _ _ hE hs ↦
    h (Δ_mem_maximalIdeal_sq_of_isSingular _ hE hs)
theorem nonsingularReduction_eq_top_of_forall_mem_maximalIdeal_not_equation
    (h₃ : (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring)
    (h₄ : (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring)
    (h₆ : (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring)
    (h : ∀ x y : v.valuationSubring, x ∈ maximalIdeal v.valuationSubring →
      y ∈ maximalIdeal v.valuationSubring →
        ¬ (integralModel v.valuationSubring W).toAffine.Equation x y) :
    W.nonsingularReduction v = ⊤ :=
  nonsingularReduction_eq_top_of_forall_not_isSingular v fun x y hE hs ↦
    have hxy := mem_maximalIdeal_of_isSingular _ h₃ h₄ h₆ hs
    h x y hxy.1 hxy.2 hE
theorem nonsingularReduction_eq_top_of_a₆_notMem
    (h₃ : (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring)
    (h₄ : (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring)
    (h₆ : (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring)
    (h : (integralModel v.valuationSubring W).a₆ ∉ maximalIdeal v.valuationSubring ^ 2) :
    W.nonsingularReduction v = ⊤ :=
  nonsingularReduction_eq_top_of_forall_not_isSingular v fun _ _ hE hs ↦
    h (a₆_mem_maximalIdeal_sq_of_isSingular _ h₃ h₄ h₆ hE hs)
theorem some_notMem_nonsingularReduction_iff
    (h₃ : (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring)
    (h₄ : (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring)
    (h₆ : (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring)
    {x y : F} (h : W.Nonsingular x y) :
    Point.some x y h ∉ W.nonsingularReduction v ↔ v x < 1 ∧ v y < 1 := by
  have h0 : ((integralModel v.valuationSubring W).map (residue _)).toAffine.IsSingular 0 0 :=
    (isSingular_zero _).2 <| by simp [(residue_eq_zero_iff _).2, h₃, h₄, h₆]
  constructor
  · intro hn
    have hx : v x ≤ 1 := not_lt.1 fun hx ↦
      hn (mem_nonsingularReduction_of_one_lt v (by rwa [Point.xCoord_some]))
    rw [some_mem_nonsingularReduction_iff v h hx] at hn
    have hy := valuation_y_le_one_of_valuation_x_le_one v h.left hx
    have hE := ((equation_integralModel_iff v (x := ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩)
      (y := ⟨y, (v.mem_valuationSubring_iff y).mpr hy⟩)).2 h.left).map (residue _)
    obtain ⟨hx0, hy0⟩ := eq_of_isSingular_of_isSingular
      (isSingular_iff_equation_and_not_nonsingular.2 ⟨hE, hn⟩) h0
    exact ⟨(Valuation.mem_maximalIdeal_iff (v := v)).1 ((residue_eq_zero_iff _).1 hx0),
      (Valuation.mem_maximalIdeal_iff (v := v)).1 ((residue_eq_zero_iff _).1 hy0)⟩
  · rintro ⟨hx, hy⟩ hm
    rw [some_mem_nonsingularReduction_iff v h hx.le,
      (residue_eq_zero_iff _).2 ((Valuation.mem_maximalIdeal_iff (v := v)).2 hx),
      (residue_eq_zero_iff _).2 ((Valuation.mem_maximalIdeal_iff (v := v)).2 hy)] at hm
    exact (isSingular_iff_equation_and_not_nonsingular.1 h0).2 hm
theorem some_coe_notMem_nonsingularReduction_iff
    (h₃ : (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring)
    (h₄ : (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring)
    (h₆ : (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring)
    {x y : v.valuationSubring} (h : W.Nonsingular (x : F) (y : F)) :
    Point.some _ _ h ∉ W.nonsingularReduction v ↔
      x ∈ maximalIdeal v.valuationSubring ∧ y ∈ maximalIdeal v.valuationSubring := by
  rw [some_notMem_nonsingularReduction_iff v h₃ h₄ h₆, Valuation.mem_maximalIdeal_iff,
    Valuation.mem_maximalIdeal_iff]
theorem exists_eq_some_of_notMem_nonsingularReduction
    (h₃ : (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring)
    (h₄ : (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring)
    (h₆ : (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring)
    {P : W.Point} (hP : P ∉ W.nonsingularReduction v) :
    ∃ (x y : v.valuationSubring) (h : W.Nonsingular x y), P = .some _ _ h ∧
      x ∈ maximalIdeal v.valuationSubring ∧ y ∈ maximalIdeal v.valuationSubring := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd (zero_mem _) hP
  obtain ⟨hx, hy⟩ := (some_notMem_nonsingularReduction_iff v h₃ h₄ h₆ h).1 hP
  exact ⟨⟨x, (v.mem_valuationSubring_iff x).2 hx.le⟩, ⟨y, (v.mem_valuationSubring_iff y).2 hy.le⟩,
    h, rfl, (Valuation.mem_maximalIdeal_iff (v := v)).2 hx,
    (Valuation.mem_maximalIdeal_iff (v := v)).2 hy⟩
theorem exists_chord_of_add_notMem_nonsingularReduction
    (h₃ : (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring)
    (h₄ : (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring)
    (h₆ : (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring)
    {x₁ y₁ x₂ y₂ : v.valuationSubring} {h₁ : W.Nonsingular x₁ y₁} {h₂ : W.Nonsingular x₂ y₂}
    (hPQ : Point.some _ _ h₁ + Point.some _ _ h₂ ∉ W.nonsingularReduction v) :
    ∃ (x₃ y₃ ℓ : v.valuationSubring) (h : W.Nonsingular x₃ y₃),
      Point.some _ _ h₁ + Point.some _ _ h₂ = .some _ _ h ∧ (ℓ : F) = W.slope x₁ x₂ y₁ y₂ ∧
      x₃ ∈ maximalIdeal v.valuationSubring ∧ y₃ ∈ maximalIdeal v.valuationSubring ∧
      ℓ ^ 2 + (integralModel v.valuationSubring W).a₁ * ℓ -
        (integralModel v.valuationSubring W).a₂ = x₁ + x₂ + x₃ ∧
      y₁ - y₂ = ℓ * (x₁ - x₂) ∧
      (integralModel v.valuationSubring W).a₄ - (integralModel v.valuationSubring W).a₃ * ℓ -
        (2 * ℓ + (integralModel v.valuationSubring W).a₁) * (y₁ - ℓ * x₁) =
          x₁ * x₂ + x₁ * x₃ + x₂ * x₃ ∧
      x₁ * x₂ * x₃ = (y₁ - ℓ * x₁) ^ 2 + (integralModel v.valuationSubring W).a₃ * (y₁ - ℓ * x₁) -
        (integralModel v.valuationSubring W).a₆ := by
  have hxy : ¬((x₁ : F) = x₂ ∧ (y₁ : F) = W.negY x₂ y₂) := by
    rintro ⟨hx, hy⟩
    exact hPQ (by rw [Point.add_of_Y_eq hx hy]; exact zero_mem _)
  rw [Point.add_some hxy] at hPQ ⊢
  obtain ⟨hx₃, hy₃⟩ := (some_notMem_nonsingularReduction_iff v h₃ h₄ h₆ _).1 hPQ
  set ℓ := W.slope (x₁ : F) x₂ y₁ y₂
  have hO {z : F} (hz : v z < 1) : z ∈ v.valuationSubring :=
    (v.mem_valuationSubring_iff z).2 hz.le
  have hint (z : v.valuationSubring) : v (z : F) ≤ 1 := (v.mem_valuationSubring_iff _).1 z.2
  have hℓ : ℓ ∈ v.valuationSubring := (v.mem_valuationSubring_iff ℓ).2
    (valuation_le_one_of_valuation_addX_le_one v (hint x₁) (hint x₂) hx₃.le)
  
  obtain ⟨-, hc, hd⟩ := coeffs_of_addPolynomial_eq (W.addPolynomial_slope h₁.left h₂.left hxy)
  
  have hL : (y₁ : F) - y₂ = ℓ * (x₁ - x₂) := by
    linear_combination -Y_eq_slope_mul_add h₁.left h₂.left hxy
  have h2 : ((2 : v.valuationSubring) : F) = 2 := by
    simpa using map_ofNat (algebraMap v.valuationSubring F) 2
  refine ⟨⟨_, hO hx₃⟩, ⟨_, hO hy₃⟩, ⟨ℓ, hℓ⟩, nonsingular_add h₁ h₂ hxy, rfl, rfl,
    (Valuation.mem_maximalIdeal_iff (v := v)).2 hx₃,
    (Valuation.mem_maximalIdeal_iff (v := v)).2 hy₃, ?_, ?_, ?_, ?_⟩ <;> apply Subtype.ext <;>
    push_cast
  · simp only [addX, ← integralModel_a₁_eq v.valuationSubring W,
      ← integralModel_a₂_eq v.valuationSubring W, ValuationSubring.algebraMap_apply]
    ring
  · exact hL
  · simp only [← integralModel_a₁_eq v.valuationSubring W,
      ← integralModel_a₃_eq v.valuationSubring W, ← integralModel_a₄_eq v.valuationSubring W,
      ValuationSubring.algebraMap_apply] at hc
    rw [h2]
    linear_combination hc
  · simp only [← integralModel_a₃_eq v.valuationSubring W,
      ← integralModel_a₆_eq v.valuationSubring W, ValuationSubring.algebraMap_apply] at hd
    linear_combination -hd
theorem two_nsmul_notMem_of_slope_mem
    (h₂ : (integralModel v.valuationSubring W).a₂ ∈ maximalIdeal v.valuationSubring)
    (h₃ : (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring)
    {x y ℓ : v.valuationSubring} {hxy : W.Nonsingular x y}
    (hx : x ∈ maximalIdeal v.valuationSubring) (hy : y ∈ maximalIdeal v.valuationSubring)
    (hℓ : ℓ ∈ maximalIdeal v.valuationSubring)
    (hne : 2 * y + (integralModel v.valuationSubring W).a₁ * x +
      (integralModel v.valuationSubring W).a₃ ≠ 0)
    (hslope : ℓ * (2 * y + (integralModel v.valuationSubring W).a₁ * x +
      (integralModel v.valuationSubring W).a₃) = 3 * x ^ 2 +
        2 * (integralModel v.valuationSubring W).a₂ * x + (integralModel v.valuationSubring W).a₄ -
          (integralModel v.valuationSubring W).a₁ * y) :
    2 • Point.some _ _ hxy ∉ W.nonsingularReduction v := by
  set Wo := integralModel v.valuationSubring W
  have h₄ : Wo.a₄ ∈ maximalIdeal v.valuationSubring := by
    have : Wo.a₄ = ℓ * (2 * y + Wo.a₁ * x + Wo.a₃) - 3 * x ^ 2 - 2 * Wo.a₂ * x + Wo.a₁ * y := by
      linear_combination -hslope
    rw [this]
    exact add_mem (sub_mem (sub_mem (Ideal.mul_mem_right _ _ hℓ)
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hx 2 two_pos)))
      (Ideal.mul_mem_left _ _ hx)) (Ideal.mul_mem_left _ _ hy)
  have h₆ : Wo.a₆ ∈ maximalIdeal v.valuationSubring := by
    have hE := (Wo.toAffine.equation_iff x y).1 ((equation_integralModel_iff v).2 hxy.left)
    have : Wo.a₆ = y ^ 2 + Wo.a₁ * x * y + Wo.a₃ * y - x ^ 3 - Wo.a₂ * x ^ 2 - Wo.a₄ * x := by
      linear_combination -hE
    rw [this]
    exact sub_mem (sub_mem (sub_mem (add_mem (add_mem (Ideal.pow_mem_of_mem _ hy 2 two_pos)
      (Ideal.mul_mem_left _ _ hy)) (Ideal.mul_mem_left _ _ hy))
      (Ideal.pow_mem_of_mem _ hx 3 three_pos))
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hx 2 two_pos)))
      (Ideal.mul_mem_left _ _ hx)
  have hy' : (y : F) ≠ W.negY x y := by
    rw [← coe_negY_integralModel, Ne, Subtype.coe_inj]
    intro h
    exact hne (by rw [negY] at h; linear_combination h)
  have h2 : ((2 : v.valuationSubring) : F) = 2 := by
    simpa using map_ofNat (algebraMap v.valuationSubring F) 2
  have h3 : ((3 : v.valuationSubring) : F) = 3 := by
    simpa using map_ofNat (algebraMap v.valuationSubring F) 3
  have hslopeF : W.slope (x : F) x y y = ℓ := by
    rw [slope_of_Y_ne rfl hy', div_eq_iff (sub_ne_zero.2 hy')]
    have := congrArg ((↑) : v.valuationSubring → F) hslope
    push_cast at this
    rw [h2, h3] at this
    simp only [negY, ← integralModel_a₁_eq v.valuationSubring W,
      ← integralModel_a₂_eq v.valuationSubring W, ← integralModel_a₃_eq v.valuationSubring W,
      ← integralModel_a₄_eq v.valuationSubring W, ValuationSubring.algebraMap_apply]
    linear_combination -this
  have hx₃ : Wo.toAffine.addX x x ℓ ∈ maximalIdeal v.valuationSubring :=
    sub_mem (sub_mem (sub_mem (add_mem (Ideal.pow_mem_of_mem _ hℓ 2 two_pos)
      (Ideal.mul_mem_left _ _ hℓ)) h₂) hx) hx
  have hy₃ : Wo.toAffine.addY x x y ℓ ∈ maximalIdeal v.valuationSubring :=
    sub_mem (sub_mem (neg_mem (add_mem (Ideal.mul_mem_right _ _ hℓ) hy))
      (Ideal.mul_mem_left _ _ hx₃)) h₃
  
  rw [two_nsmul, Point.add_self_of_Y_ne hy', some_notMem_nonsingularReduction_iff v h₃ h₄ h₆,
    hslopeF, ← coe_addX_integralModel, ← coe_addY_integralModel]
  exact ⟨(Valuation.mem_maximalIdeal_iff (v := v)).1 hx₃,
    (Valuation.mem_maximalIdeal_iff (v := v)).1 hy₃⟩
omit [IsIntegral v.valuationSubring W] in
theorem exists_slope_eq_dvd_of_not_dvd {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ}) (hϖ₀ : ϖ ≠ 0)
    {X₁ Y₁ X₂ Y₂ : v.valuationSubring} (hX₁ : ¬ ϖ ∣ X₁) :
    ∃ L : v.valuationSubring, ϖ ∣ L ∧
      ¬(((ϖ * X₁ : v.valuationSubring) : F) = ((ϖ ^ 2 * X₂ : v.valuationSubring) : F) ∧
        ((ϖ ^ 2 * Y₁ : v.valuationSubring) : F) =
          W.negY ((ϖ ^ 2 * X₂ : v.valuationSubring) : F) ((ϖ ^ 2 * Y₂ : v.valuationSubring) : F)) ∧
      W.slope ((ϖ * X₁ : v.valuationSubring) : F) ((ϖ ^ 2 * X₂ : v.valuationSubring) : F)
        ((ϖ ^ 2 * Y₁ : v.valuationSubring) : F) ((ϖ ^ 2 * Y₂ : v.valuationSubring) : F) = L := by
  
  have hu : IsUnit (X₁ - ϖ * X₂) := (isUnit_iff_not_dvd hϖ).2 fun hd ↦
    hX₁ (by simpa using dvd_add hd (dvd_mul_right ϖ X₂))
  obtain ⟨i, hi⟩ := hu.exists_right_inv
  have hi' : ((X₁ - ϖ * X₂ : v.valuationSubring) : F) * (i : F) = 1 := by
    exact_mod_cast congrArg ((↑) : v.valuationSubring → F) hi
  have hx : ((ϖ * X₁ : v.valuationSubring) : F) ≠ ((ϖ ^ 2 * X₂ : v.valuationSubring) : F) :=
    fun he ↦ mul_ne_zero hϖ₀ hu.ne_zero (Subtype.val_injective (by
      push_cast at he ⊢
      linear_combination he))
  have hxy : ¬(((ϖ * X₁ : v.valuationSubring) : F) = ((ϖ ^ 2 * X₂ : v.valuationSubring) : F) ∧
      ((ϖ ^ 2 * Y₁ : v.valuationSubring) : F) =
        W.negY ((ϖ ^ 2 * X₂ : v.valuationSubring) : F) ((ϖ ^ 2 * Y₂ : v.valuationSubring) : F)) :=
    fun hn ↦ hx hn.1
  
  refine ⟨ϖ * ((Y₁ - Y₂) * i), dvd_mul_right _ _, hxy, ?_⟩
  rw [slope_of_X_ne hx, div_eq_iff (sub_ne_zero.2 hx)]
  push_cast at hi' ⊢
  linear_combination (-(ϖ : F) ^ 2 * ((Y₁ : F) - Y₂)) * hi'
end Affine
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.StarredReduction
section
section
open _root_.IsLocalRing
open TauCeti.IsLocalRing (mem_maximalIdeal_iff_dvd)
namespace WeierstrassCurve
section Domain
variable {R : Type*} [CommRing R] [IsDomain R] (W : WeierstrassCurve R) {ϖ : R}
section IStarPointDivisibility
variable {π : R}
theorem dvd_and_dvd_add_of_equation (hπ : Prime π) (h₁ : π ∣ W.a₁) {A₂ : R}
    (h₂ : W.a₂ = π * A₂) (h₃ : π ^ 2 ∣ W.a₃) (h₄ : π ^ 3 ∣ W.a₄) (h₆ : π ^ 4 ∣ W.a₆) {X Y : R}
    (hX : ¬ π ∣ X) (h : W.toAffine.Equation (π * X) (π * Y)) : π ∣ Y ∧ π ∣ X + A₂ := by
  obtain ⟨α₁, hα₁⟩ := h₁
  obtain ⟨α₃, hα₃⟩ := h₃
  obtain ⟨α₄, hα₄⟩ := h₄
  obtain ⟨α₆, hα₆⟩ := h₆
  rw [Affine.equation_iff, hα₁, h₂, hα₃, hα₄, hα₆] at h
  
  obtain ⟨Y, rfl⟩ : π ∣ Y := hπ.dvd_of_dvd_pow (n := 2)
    ⟨X ^ 3 + A₂ * X ^ 2 + π * α₄ * X + π * α₆ - α₁ * X * Y - α₃ * Y,
      mul_left_cancel₀ (pow_ne_zero 2 hπ.ne_zero) (by linear_combination h)⟩
  
  refine ⟨dvd_mul_right π Y, (hπ.dvd_or_dvd (a := X ^ 2) ?_).resolve_left fun h' ↦
    hX (hπ.dvd_of_dvd_pow h')⟩
  exact ⟨Y ^ 2 + α₁ * X * Y + α₃ * Y - α₄ * X - α₆,
    mul_left_cancel₀ (pow_ne_zero 3 hπ.ne_zero) (by linear_combination -h)⟩
theorem dvd_of_equation_sq_mul (hπ : Prime π) (h₃ : π ^ 2 ∣ W.a₃) (h₄ : π ∣ W.a₄)
    (h₆ : π ^ 3 ∣ W.a₆) {X Y : R} (h : W.toAffine.Equation (π ^ 2 * X) (π * Y)) : π ∣ Y := by
  obtain ⟨α₃, hα₃⟩ := h₃
  obtain ⟨α₄, hα₄⟩ := h₄
  obtain ⟨α₆, hα₆⟩ := h₆
  rw [Affine.equation_iff, hα₃, hα₄, hα₆] at h
  exact hπ.dvd_of_dvd_pow (n := 2)
    ⟨π ^ 3 * X ^ 3 + π * W.a₂ * X ^ 2 + α₄ * X + α₆ - W.a₁ * X * Y - α₃ * Y,
      mul_left_cancel₀ (pow_ne_zero 2 hπ.ne_zero) (by linear_combination h)⟩
end IStarPointDivisibility
theorem sq_dvd_and_dvd_cubic_of_equation (hϖ : Prime ϖ) (h₁ : ϖ ∣ W.a₁) {A₂ A₄ A₆ : R}
    (h₂ : W.a₂ = ϖ * A₂) (h₃ : ϖ ^ 2 ∣ W.a₃) (h₄ : W.a₄ = ϖ ^ 2 * A₄) (h₆ : W.a₆ = ϖ ^ 3 * A₆)
    {X y : R} (h : W.toAffine.Equation (ϖ * X) y) :
    ϖ ^ 2 ∣ y ∧ ϖ ∣ X ^ 3 + A₂ * X ^ 2 + A₄ * X + A₆ := by
  obtain ⟨A₁, hA₁⟩ := h₁
  obtain ⟨A₃, hA₃⟩ := h₃
  rw [Affine.equation_iff, hA₁, h₂, hA₃, h₄, h₆] at h
  
  obtain ⟨Y, rfl⟩ : ϖ ∣ y := hϖ.dvd_of_dvd_pow (n := 2)
    ⟨ϖ ^ 2 * X ^ 3 + ϖ ^ 2 * A₂ * X ^ 2 + ϖ ^ 2 * A₄ * X + ϖ ^ 2 * A₆ - ϖ * A₁ * X * y -
      ϖ * A₃ * y, by linear_combination h⟩
  
  obtain ⟨Y, rfl⟩ : ϖ ∣ Y := hϖ.dvd_of_dvd_pow (n := 2) <|
    (mul_dvd_mul_iff_left (pow_ne_zero 2 hϖ.ne_zero)).mp
      ⟨X ^ 3 + A₂ * X ^ 2 + A₄ * X + A₆ - A₁ * X * Y - A₃ * Y, by linear_combination h⟩
  
  exact ⟨⟨Y, by ring⟩, (mul_dvd_mul_iff_left (pow_ne_zero 3 hϖ.ne_zero)).mp
    ⟨Y ^ 2 + A₁ * X * Y + A₃ * Y, by linear_combination -h⟩⟩
theorem dvd_quadratic_of_equation_odd (hϖ : ϖ ≠ 0) {k : ℕ} (h₁ : ϖ ∣ W.a₁) (h₂ : ϖ ∣ W.a₂)
    {A₃ A₆ : R} (h₃ : W.a₃ = ϖ ^ (k + 2) * A₃) (h₄ : ϖ ^ (k + 3) ∣ W.a₄)
    (h₆ : W.a₆ = ϖ ^ (2 * k + 4) * A₆) {X Y : R}
    (h : W.toAffine.Equation (ϖ ^ (k + 2) * X) (ϖ ^ (k + 2) * Y)) :
    ϖ ∣ Y ^ 2 + A₃ * Y - A₆ := by
  obtain ⟨α₁, hα₁⟩ := h₁
  obtain ⟨α₂, hα₂⟩ := h₂
  obtain ⟨α₄, hα₄⟩ := h₄
  rw [Affine.equation_iff, hα₁, hα₂, h₃, hα₄, h₆] at h
  
  exact ⟨ϖ ^ (k + 1) * X ^ 3 + α₂ * X ^ 2 + α₄ * X - α₁ * X * Y,
    mul_left_cancel₀ (pow_ne_zero (2 * k + 4) hϖ) (by linear_combination h)⟩
theorem exists_eq_sq_mul_of_equation (hϖ : Prime ϖ) (h₁ : ϖ ∣ W.a₁) (h₂ : ϖ ^ 2 ∣ W.a₂)
    {A₃ A₆ : R} (h₃ : W.a₃ = ϖ ^ 2 * A₃) (h₄ : ϖ ^ 3 ∣ W.a₄) (h₆ : W.a₆ = ϖ ^ 4 * A₆) {x y : R}
    (h : W.toAffine.Equation x y) (hx : ϖ ∣ x) (hy : ϖ ∣ y) :
    ∃ X Y, x = ϖ ^ 2 * X ∧ y = ϖ ^ 2 * Y ∧ ϖ ∣ Y ^ 2 + A₃ * Y - A₆ := by
  have hϖ0 := hϖ.ne_zero
  obtain ⟨X, Y, rfl, rfl⟩ : ∃ X Y, x = ϖ ^ 2 * X ∧ y = ϖ ^ 2 * Y := by
    obtain ⟨A₁, hA₁⟩ := h₁
    obtain ⟨A₂, hA₂⟩ := h₂
    obtain ⟨A₄, hA₄⟩ := h₄
    obtain ⟨X, rfl⟩ := hx
    obtain ⟨Y, rfl⟩ := hy
    rw [Affine.equation_iff, hA₁, hA₂, h₃, hA₄, h₆] at h
    
    obtain ⟨Y, rfl⟩ : ϖ ∣ Y := hϖ.dvd_of_dvd_pow (n := 2)
      ⟨X ^ 3 + ϖ * A₂ * X ^ 2 + ϖ * A₄ * X + ϖ * A₆ - A₁ * X * Y - A₃ * Y,
        mul_left_cancel₀ (pow_ne_zero 2 hϖ0) (by linear_combination h)⟩
    obtain ⟨X, rfl⟩ : ϖ ∣ X := hϖ.dvd_of_dvd_pow (n := 3)
      ⟨Y ^ 2 + A₁ * X * Y + A₃ * Y - A₂ * X ^ 2 - A₄ * X - A₆,
        mul_left_cancel₀ (pow_ne_zero 3 hϖ0) (by linear_combination -h)⟩
    exact ⟨X, Y, by ring, by ring⟩
  exact ⟨X, Y, rfl, rfl, W.dvd_quadratic_of_equation_odd hϖ0 (k := 0) h₁
    ((dvd_pow_self ϖ two_ne_zero).trans h₂) h₃ h₄ h₆ h⟩
theorem sq_dvd_and_pow_three_dvd_of_equation (hϖ : Prime ϖ) (h₁ : ϖ ∣ W.a₁)
    (h₂ : ϖ ^ 2 ∣ W.a₂) (h₃ : ϖ ^ 3 ∣ W.a₃) (h₄ : ϖ ^ 3 ∣ W.a₄) (h₆ : ϖ ^ 5 ∣ W.a₆) {x y : R}
    (h : W.toAffine.Equation x y) (hx : ϖ ∣ x) (hy : ϖ ∣ y) :
    ϖ ^ 2 ∣ x ∧ ϖ ^ 3 ∣ y := by
  obtain ⟨A₃, hA₃⟩ := h₃
  obtain ⟨A₆, hA₆⟩ := h₆
  
  obtain ⟨X, Y, rfl, rfl, hY⟩ := W.exists_eq_sq_mul_of_equation hϖ h₁ h₂
    (A₃ := ϖ * A₃) (A₆ := ϖ * A₆) (by rw [hA₃]; ring) h₄ (by rw [hA₆]; ring) h hx hy
  obtain ⟨Y, rfl⟩ : ϖ ∣ Y := hϖ.dvd_of_dvd_pow (n := 2) <| by
    rw [show Y ^ 2 = Y ^ 2 + ϖ * A₃ * Y - ϖ * A₆ - ϖ * (A₃ * Y - A₆) by ring]
    exact dvd_sub hY (dvd_mul_right _ _)
  exact ⟨dvd_mul_right _ _, ⟨Y, by ring⟩⟩
theorem pow_six_dvd_a₆_of_equation (hϖ : Prime ϖ) (h₁ : ϖ ∣ W.a₁) (h₂ : ϖ ^ 2 ∣ W.a₂)
    (h₃ : ϖ ^ 3 ∣ W.a₃) (h₄ : ϖ ^ 4 ∣ W.a₄) (h₆ : ϖ ^ 5 ∣ W.a₆) {x y : R}
    (h : W.toAffine.Equation x y) (hx : ϖ ∣ x) (hy : ϖ ∣ y) : ϖ ^ 6 ∣ W.a₆ := by
  obtain ⟨⟨X, rfl⟩, ⟨Y, rfl⟩⟩ := W.sq_dvd_and_pow_three_dvd_of_equation hϖ h₁ h₂ h₃
    ((pow_dvd_pow ϖ (by norm_num)).trans h₄) h₆ h hx hy
  obtain ⟨A₁, hA₁⟩ := h₁
  obtain ⟨A₂, hA₂⟩ := h₂
  obtain ⟨A₃, hA₃⟩ := h₃
  obtain ⟨A₄, hA₄⟩ := h₄
  obtain ⟨A₆, hA₆⟩ := h₆
  rw [Affine.equation_iff, hA₁, hA₂, hA₃, hA₄, hA₆] at h
  
  have hA : ϖ ^ 5 * ϖ ∣ ϖ ^ 5 * A₆ :=
    ⟨Y ^ 2 + A₁ * X * Y + A₃ * Y - X ^ 3 - A₂ * X ^ 2 - A₄ * X, by linear_combination -h⟩
  rw [hA₆, pow_succ]
  exact mul_dvd_mul_left _ ((mul_dvd_mul_iff_left (pow_ne_zero 5 hϖ.ne_zero)).mp hA)
end Domain
namespace Affine
variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
  {W : Affine F} [IsIntegral v.valuationSubring W] [DecidableEq F]
theorem nonsingularReduction_eq_top_of_isTateTerminal {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    {s : TauCeti.ReductionSymbol} (hs : (integralModel v.valuationSubring W).IsTateTerminal ϖ s)
    (hsI : ∀ n, s ≠ .I n)
    (h : Prime ϖ → ∀ x y : v.valuationSubring, ϖ ∣ x → ϖ ∣ y →
      ¬ (integralModel v.valuationSubring W).toAffine.Equation x y) :
    W.nonsingularReduction v = ⊤ := by
  obtain ⟨-, h₃, h₄, h₆⟩ := hs.dvd_b₂_and_dvd_a₃_and_dvd_a₄_and_dvd_a₆ hsI
  have hp : Prime ϖ := (Ideal.span_singleton_prime (hs.ne_zero (hsI 0))).mp
    (hϖ ▸ (maximalIdeal.isMaximal _).isPrime)
  exact nonsingularReduction_eq_top_of_forall_mem_maximalIdeal_not_equation v
    ((mem_maximalIdeal_iff_dvd hϖ).2 h₃) ((mem_maximalIdeal_iff_dvd hϖ).2 h₄)
    ((mem_maximalIdeal_iff_dvd hϖ).2 h₆) fun x y hx hy ↦
      h hp x y ((mem_maximalIdeal_iff_dvd hϖ).1 hx) ((mem_maximalIdeal_iff_dvd hϖ).1 hy)
theorem nonsingularReduction_eq_top_of_isTateTerminal_IIStar {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .IIStar) :
    W.nonsingularReduction v = ⊤ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆, h₆'⟩ := isTateTerminal_IIStar.1 h
  exact nonsingularReduction_eq_top_of_isTateTerminal v hϖ h (by simp)
    fun hp x y hx hy hE ↦ h₆' (pow_six_dvd_a₆_of_equation _ hp h₁ h₂ h₃ h₄ h₆ hE hx hy)
end Affine
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Two
section
section
open _root_.IsLocalRing Polynomial
open TauCeti.IsLocalRing (mem_maximalIdeal_iff_dvd)
namespace WeierstrassCurve
private theorem pow_three_dvd_b₈_of_sq_dvd_a₄_sub_a₃_mul {R : Type*} [CommRing R]
    (W : WeierstrassCurve R) {ϖ ℓ : R} (hb₂ : ϖ ∣ W.b₂) (h₃ : ϖ ∣ W.a₃) (h₄ : ϖ ∣ W.a₄)
    (h₆ : ϖ ^ 2 ∣ W.a₆) (hℓ : ϖ ∣ ℓ ^ 2 + W.a₁ * ℓ - W.a₂) (h : ϖ ^ 2 ∣ W.a₄ - W.a₃ * ℓ) :
    ϖ ^ 3 ∣ W.b₈ := by
  have hb₈ : W.b₈ = W.b₂ * W.a₆ - ((W.a₄ - W.a₃ * ℓ) * (W.a₄ + W.a₃ * ℓ + W.a₁ * W.a₃) +
      W.a₃ ^ 2 * (ℓ ^ 2 + W.a₁ * ℓ - W.a₂)) := by
    rw [b₈, b₂]
    ring
  rw [hb₈, pow_succ']
  refine dvd_sub (mul_dvd_mul hb₂ h₆) (dvd_add ?_ ?_) <;> rw [← pow_succ', pow_succ]
  · exact mul_dvd_mul h (dvd_add (dvd_add h₄ (h₃.mul_right ℓ)) (h₃.mul_left _))
  · exact mul_dvd_mul (pow_dvd_pow_of_dvd h₃ 2) hℓ
namespace Affine
variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
  {W : Affine F} [IsIntegral v.valuationSubring W]
variable [DecidableEq F]
theorem exists_slope_of_notMem_nonsingularReduction
    (h₃ : (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring)
    (h₄ : (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring)
    (h₆ : (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring)
    {x₁ y₁ x₂ y₂ : F} {h₁ : W.Nonsingular x₁ y₁} {h₂ : W.Nonsingular x₂ y₂}
    (hP : Point.some _ _ h₁ ∉ W.nonsingularReduction v)
    (hQ : Point.some _ _ h₂ ∉ W.nonsingularReduction v)
    (hPQ : Point.some _ _ h₁ + Point.some _ _ h₂ ∉ W.nonsingularReduction v) :
    ∃ ℓ ν : v.valuationSubring, (ℓ : F) = W.slope x₁ x₂ y₁ y₂ ∧
      ν ∈ maximalIdeal v.valuationSubring ∧
      ℓ ^ 2 + (integralModel v.valuationSubring W).a₁ * ℓ -
        (integralModel v.valuationSubring W).a₂ ∈ maximalIdeal v.valuationSubring ∧
      (integralModel v.valuationSubring W).a₄ - (integralModel v.valuationSubring W).a₃ * ℓ -
        (2 * ℓ + (integralModel v.valuationSubring W).a₁) * ν ∈
          maximalIdeal v.valuationSubring ^ 2 := by
  obtain ⟨X₁, Y₁, _, hP', hx₁, hy₁⟩ := exists_eq_some_of_notMem_nonsingularReduction v h₃ h₄ h₆ hP
  obtain ⟨rfl, rfl⟩ := Point.some.inj hP'
  obtain ⟨X₂, Y₂, _, hQ', hx₂, -⟩ := exists_eq_some_of_notMem_nonsingularReduction v h₃ h₄ h₆ hQ
  obtain ⟨rfl, rfl⟩ := Point.some.inj hQ'
  obtain ⟨x₃, -, ℓ, -, -, hℓ, hx₃, -, hs, -, hc, -⟩ :=
    exists_chord_of_add_notMem_nonsingularReduction v h₃ h₄ h₆ hPQ
  refine ⟨ℓ, Y₁ - ℓ * X₁, hℓ, sub_mem hy₁ ((maximalIdeal _).mul_mem_left _ hx₁), ?_, ?_⟩
  · rw [hs]
    exact add_mem (add_mem hx₁ hx₂) hx₃
  · rw [hc, pow_two]
    exact add_mem (add_mem (Ideal.mul_mem_mul hx₁ hx₂) (Ideal.mul_mem_mul hx₁ hx₃))
      (Ideal.mul_mem_mul hx₂ hx₃)
theorem add_mem_nonsingularReduction_of_tangentQuadratic_no_roots
    (h₃ : (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring)
    (h₄ : (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring)
    (h₆ : (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring)
    (hroot : ∀ t : ResidueField v.valuationSubring,
      t ^ 2 + residue _ (integralModel v.valuationSubring W).a₁ * t -
        residue _ (integralModel v.valuationSubring W).a₂ ≠ 0)
    {P Q : W.Point} (hP : P ∉ W.nonsingularReduction v) (hQ : Q ∉ W.nonsingularReduction v) :
    P + Q ∈ W.nonsingularReduction v := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd (zero_mem _) hP
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact absurd (zero_mem _) hQ
  by_contra hPQ
  obtain ⟨ℓ, _, -, -, hℓ, -⟩ := exists_slope_of_notMem_nonsingularReduction v h₃ h₄ h₆ hP hQ hPQ
  exact hroot (residue _ ℓ) (by simpa using (residue_eq_zero_iff _).2 hℓ)
theorem index_nonsingularReduction_dvd_two_of_tangentQuadratic_no_roots
    (h₃ : (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring)
    (h₄ : (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring)
    (h₆ : (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring)
    (hroot : ∀ t : ResidueField v.valuationSubring,
      t ^ 2 + residue _ (integralModel v.valuationSubring W).a₁ * t -
        residue _ (integralModel v.valuationSubring W).a₂ ≠ 0) :
    (W.nonsingularReduction v).index ∣ 2 :=
  AddSubgroup.index_dvd_two_of_add_mem fun _ _ ↦
    add_mem_nonsingularReduction_of_tangentQuadratic_no_roots v h₃ h₄ h₆ hroot
theorem add_mem_nonsingularReduction_of_isTateTerminal_III {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .III) {P Q : W.Point}
    (hP : P ∉ W.nonsingularReduction v) (hQ : Q ∉ W.nonsingularReduction v) :
    P + Q ∈ W.nonsingularReduction v := by
  set Wo := integralModel v.valuationSubring W
  obtain ⟨hb₂, h₃, h₄, h₆, hb₈⟩ := isTateTerminal_III.1 h
  have key₂ (z : v.valuationSubring) : z ∈ maximalIdeal v.valuationSubring ^ 2 ↔ ϖ ^ 2 ∣ z := by
    rw [hϖ, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd (zero_mem _) hP
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact absurd (zero_mem _) hQ
  by_contra hPQ
  obtain ⟨ℓ, ν, -, hν, hℓ, hc⟩ := exists_slope_of_notMem_nonsingularReduction v
    ((mem_maximalIdeal_iff_dvd hϖ).2 h₃) ((mem_maximalIdeal_iff_dvd hϖ).2 h₄)
    ((mem_maximalIdeal_iff_dvd hϖ).2 ((dvd_pow_self ϖ two_ne_zero).trans h₆)) hP hQ hPQ
  
  have h2 : ϖ ∣ 2 * ℓ + Wo.a₁ := by
    refine (mem_maximalIdeal_iff_dvd hϖ).1
      ((maximalIdeal.isMaximal v.valuationSubring).isPrime.mem_of_pow_mem 2 ?_)
    have hsq : (2 * ℓ + Wo.a₁) ^ 2 = 4 * (ℓ ^ 2 + Wo.a₁ * ℓ - Wo.a₂) + Wo.b₂ := by
      rw [b₂]
      ring
    rw [hsq, mem_maximalIdeal_iff_dvd hϖ]
    exact dvd_add (((mem_maximalIdeal_iff_dvd hϖ).1 hℓ).mul_left 4) hb₂
  have h42 : ϖ ^ 2 ∣ Wo.a₄ - Wo.a₃ * ℓ := by
    have hsplit : Wo.a₄ - Wo.a₃ * ℓ =
        (Wo.a₄ - Wo.a₃ * ℓ - (2 * ℓ + Wo.a₁) * ν) + (2 * ℓ + Wo.a₁) * ν := by
      ring
    rw [hsplit]
    exact dvd_add ((key₂ _).1 hc) (sq ϖ ▸ mul_dvd_mul h2 ((mem_maximalIdeal_iff_dvd hϖ).1 hν))
  exact hb₈ (Wo.pow_three_dvd_b₈_of_sq_dvd_a₄_sub_a₃_mul hb₂ h₃ h₄ h₆
    ((mem_maximalIdeal_iff_dvd hϖ).1 hℓ) h42)
theorem index_nonsingularReduction_dvd_two_of_isTateTerminal_III {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .III) :
    (W.nonsingularReduction v).index ∣ 2 :=
  AddSubgroup.index_dvd_two_of_add_mem fun _ _ ↦
    add_mem_nonsingularReduction_of_isTateTerminal_III v hϖ h
omit [DecidableEq F] in
private theorem prime_and_mem_maximalIdeal_of_isTateTerminal_IIIStar {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .IIIStar) :
    Prime ϖ ∧ (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring ∧
      (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring ∧
      (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring := by
  obtain ⟨-, -, -, h₄, -, h₄'⟩ := isTateTerminal_IIIStar.1 h
  obtain ⟨-, d₃, d₄, d₆⟩ := h.dvd_b₂_and_dvd_a₃_and_dvd_a₄_and_dvd_a₆ fun _ ↦ nofun
  
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    exact h₄' (by simpa using h₄)
  refine ⟨(Ideal.span_singleton_prime hϖ0).1 (hϖ ▸ (maximalIdeal.isMaximal _).isPrime), ?_⟩
  simp only [hϖ, Ideal.mem_span_singleton]
  exact ⟨d₃, d₄, d₆⟩
private theorem pow_four_dvd_a₄_of_chord {R : Type*} [CommRing R] {ϖ a₁ a₃ a₄ x₁ x₂ x₃ y₁ ℓ : R}
    (hc : a₄ = x₁ * x₂ + x₁ * x₃ + x₂ * x₃ + a₃ * ℓ + (2 * ℓ + a₁) * (y₁ - ℓ * x₁))
    (d₁ : ϖ ^ 2 ∣ x₁) (d₂ : ϖ ^ 2 ∣ x₂) (d₃ : ϖ ^ 2 ∣ x₃) (e₁ : ϖ ^ 3 ∣ y₁) (h₃ : ϖ ^ 3 ∣ a₃)
    (h₁ : ϖ ∣ a₁) (hℓ : ϖ ∣ ℓ) : ϖ ^ 4 ∣ a₄ := by
  rw [hc]
  have e₂ : ϖ ^ 4 = ϖ ^ 2 * ϖ ^ 2 := by ring
  have e₃ : ϖ ^ 4 = ϖ ^ 3 * ϖ := by ring
  have e₁' : ϖ ^ 3 = ϖ * ϖ ^ 2 := by ring
  refine dvd_add (dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_) ?_
  · exact e₂ ▸ mul_dvd_mul d₁ d₂
  · exact e₂ ▸ mul_dvd_mul d₁ d₃
  · exact e₂ ▸ mul_dvd_mul d₂ d₃
  · exact e₃ ▸ mul_dvd_mul h₃ hℓ
  · rw [show ϖ ^ 4 = ϖ * ϖ ^ 3 by ring]
    exact mul_dvd_mul (dvd_add (hℓ.mul_left 2) h₁) (dvd_sub e₁ (e₁' ▸ mul_dvd_mul hℓ d₁))
theorem add_mem_nonsingularReduction_of_isTateTerminal_IIIStar {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .IIIStar) {P Q : W.Point}
    (hP : P ∉ W.nonsingularReduction v) (hQ : Q ∉ W.nonsingularReduction v) :
    P + Q ∈ W.nonsingularReduction v := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆, h₄'⟩ := isTateTerminal_IIIStar.1 h
  obtain ⟨hp, m₃, m₄, m₆⟩ := prime_and_mem_maximalIdeal_of_isTateTerminal_IIIStar v hϖ h
  by_contra hPQ
  obtain ⟨x₁, y₁, h₁', rfl, hx₁, hy₁⟩ := exists_eq_some_of_notMem_nonsingularReduction v m₃ m₄ m₆ hP
  obtain ⟨x₂, y₂, h₂', rfl, hx₂, hy₂⟩ := exists_eq_some_of_notMem_nonsingularReduction v m₃ m₄ m₆ hQ
  obtain ⟨x₃, y₃, ℓ, hN₃, -, -, hx₃, hy₃, hs, -, hc, -⟩ :=
    exists_chord_of_add_notMem_nonsingularReduction v m₃ m₄ m₆ hPQ
  rw [mem_maximalIdeal_iff_dvd hϖ] at hx₁ hy₁ hx₂ hy₂ hx₃ hy₃
  
  obtain ⟨d₁, e₁⟩ := sq_dvd_and_pow_three_dvd_of_equation _ hp h₁ h₂ h₃ h₄ h₆
    ((equation_integralModel_iff v).2 h₁'.left) hx₁ hy₁
  obtain ⟨d₂, -⟩ := sq_dvd_and_pow_three_dvd_of_equation _ hp h₁ h₂ h₃ h₄ h₆
    ((equation_integralModel_iff v).2 h₂'.left) hx₂ hy₂
  obtain ⟨d₃, -⟩ := sq_dvd_and_pow_three_dvd_of_equation _ hp h₁ h₂ h₃ h₄ h₆
    ((equation_integralModel_iff v).2 hN₃.left) hx₃ hy₃
  
  have hℓ : ϖ ∣ ℓ := by
    refine hp.dvd_of_dvd_pow (n := 2) ?_
    rw [show ℓ ^ 2 = x₁ + x₂ + x₃ + (integralModel v.valuationSubring W).a₂ -
        (integralModel v.valuationSubring W).a₁ * ℓ by linear_combination hs]
    exact dvd_sub (dvd_add (dvd_add (dvd_add hx₁ hx₂) hx₃)
      ((dvd_pow_self ϖ two_ne_zero).trans h₂)) (h₁.mul_right ℓ)
  
  exact h₄' (pow_four_dvd_a₄_of_chord (by linear_combination hc) d₁ d₂ d₃ e₁ h₃ h₁ hℓ)
theorem index_nonsingularReduction_dvd_two_of_isTateTerminal_IIIStar {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .IIIStar) :
    (W.nonsingularReduction v).index ∣ 2 :=
  AddSubgroup.index_dvd_two_of_add_mem fun _ _ ↦
    add_mem_nonsingularReduction_of_isTateTerminal_IIIStar v hϖ h
end Affine
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.LocalIndex
section
section
namespace WeierstrassCurve
open _root_.IsLocalRing Polynomial TauCeti
open TauCeti.IsLocalRing (mem_maximalIdeal_iff_dvd)
section CommRing
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (ϖ : R)
def HasTateTangentRoot : Prop :=
  ∃ t : R, ϖ ∣ t ^ 2 + W.a₁ * t - W.a₂
def tateCubicRoots : Set (R ⧸ Ideal.span {ϖ}) :=
  {t | ∃ t₀ : R, Ideal.Quotient.mk _ t₀ = t ∧
    ϖ ^ 4 ∣ (ϖ * t₀) ^ 3 + W.a₂ * (ϖ * t₀) ^ 2 + W.a₄ * (ϖ * t₀) + W.a₆}
variable {W ϖ}
theorem hasTateTangentRoot_def :
    W.HasTateTangentRoot ϖ ↔ ∃ t : R, ϖ ∣ t ^ 2 + W.a₁ * t - W.a₂ :=
  Iff.rfl
end CommRing
section Domain
variable {R : Type*} [CommRing R] [IsDomain R] {W : WeierstrassCurve R} {ϖ : R}
omit [IsDomain R] in
private theorem exists_dvd_iff_exists_residue_eq_zero [IsLocalRing R]
    (hϖ : maximalIdeal R = Ideal.span {ϖ}) {f : R → R} {g : ResidueField R → ResidueField R}
    (hfg : ∀ s, residue R (f s) = g (residue R s)) : (∃ s, ϖ ∣ f s) ↔ ∃ t, g t = 0 := by
  simp_rw [← Ideal.mem_span_singleton, ← hϖ, ← residue_eq_zero_iff, hfg]
  exact (residue_surjective.exists (p := fun t ↦ g t = 0)).symm
omit [IsDomain R] in
theorem hasTateTangentRoot_iff_exists_residue_root [IsLocalRing R]
    (hϖ : maximalIdeal R = Ideal.span {ϖ}) :
    W.HasTateTangentRoot ϖ ↔
      ∃ t : ResidueField R, t ^ 2 + residue R W.a₁ * t - residue R W.a₂ = 0 :=
  exists_dvd_iff_exists_residue_eq_zero hϖ fun s ↦ by simp
theorem mk_mem_tateCubicRoots_iff (hϖ : ϖ ≠ 0) {b₂ b₄ b₆ : R} (h₂ : W.a₂ = ϖ * b₂)
    (h₄ : W.a₄ = ϖ ^ 2 * b₄) (h₆ : W.a₆ = ϖ ^ 3 * b₆) (t₀ : R) :
    Ideal.Quotient.mk _ t₀ ∈ W.tateCubicRoots ϖ ↔ ϖ ∣ t₀ ^ 3 + b₂ * t₀ ^ 2 + b₄ * t₀ + b₆ := by
  have key (s : R) : ϖ ^ 4 ∣ (ϖ * s) ^ 3 + W.a₂ * (ϖ * s) ^ 2 + W.a₄ * (ϖ * s) + W.a₆ ↔
      ϖ ∣ s ^ 3 + b₂ * s ^ 2 + b₄ * s + b₆ := by
    have hexp : (ϖ * s) ^ 3 + ϖ * b₂ * (ϖ * s) ^ 2 + ϖ ^ 2 * b₄ * (ϖ * s) + ϖ ^ 3 * b₆ =
        ϖ ^ 3 * (s ^ 3 + b₂ * s ^ 2 + b₄ * s + b₆) := by
      ring
    rw [h₂, h₄, h₆, hexp, pow_succ ϖ 3, mul_dvd_mul_iff_left (pow_ne_zero _ hϖ)]
  refine ⟨fun ⟨s, hs, h⟩ ↦ ?_, fun h ↦ ⟨t₀, rfl, (key t₀).2 h⟩⟩
  
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 hs)
  have hd : t₀ ^ 3 + b₂ * t₀ ^ 2 + b₄ * t₀ + b₆ = (s ^ 3 + b₂ * s ^ 2 + b₄ * s + b₆) -
      ϖ * c * (s ^ 2 + s * t₀ + t₀ ^ 2 + b₂ * (s + t₀) + b₄) := by
    rw [← hc]; ring
  rw [hd]
  exact dvd_sub ((key s).1 h) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
theorem natCard_tateCubicRoots_eq [IsLocalRing R] (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (hϖ0 : ϖ ≠ 0) {b₂ b₄ b₆ : R} (h₂ : W.a₂ = ϖ * b₂) (h₄ : W.a₄ = ϖ ^ 2 * b₄)
    (h₆ : W.a₆ = ϖ ^ 3 * b₆) :
    Nat.card (W.tateCubicRoots ϖ) = Nat.card {t : ResidueField R |
      t ^ 3 + residue R b₂ * t ^ 2 + residue R b₄ * t + residue R b₆ = 0} := by
  refine Nat.card_congr ((Ideal.quotEquivOfEq hϖ.symm).toEquiv.subtypeEquiv fun t ↦ ?_)
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
  rw [mk_mem_tateCubicRoots_iff hϖ0 h₂ h₄ h₆, ← mem_maximalIdeal_iff_dvd hϖ, ← residue_eq_zero_iff]
  
  simp [Ideal.quotEquivOfEq_mk, ← residue_def]
theorem natCard_tateCubicRoots_le (hϖ : Prime ϖ) : Nat.card (W.tateCubicRoots ϖ) ≤ 3 := by
  classical
  have : (Ideal.span {ϖ}).IsPrime := (Ideal.span_singleton_prime hϖ.ne_zero).2 hϖ
  obtain ⟨p, hp, hdeg, hroot⟩ := Ideal.exists_poly_isRoot_mk_of_pow_four_dvd_cubic hϖ.ne_zero
    hϖ.not_isUnit W.a₂ W.a₄ W.a₆
  have hsub : W.tateCubicRoots ϖ ⊆ ↑p.roots.toFinset := by
    rintro _ ⟨t, rfl, h⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp]
    exact hroot t h
  calc Nat.card (W.tateCubicRoots ϖ) = (W.tateCubicRoots ϖ).ncard := Nat.card_coe_set_eq _
    _ ≤ (↑p.roots.toFinset : Set _).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ ≤ 3 := by
      rw [Set.ncard_coe_finset]
      exact (Multiset.toFinset_card_le _).trans (hdeg.trans' (card_roots' p))
end Domain
section DiscreteValuationRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {W : WeierstrassCurve R} {ϖ : R}
end DiscreteValuationRing
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Four
section
section
open _root_.IsLocalRing Polynomial
open TauCeti.IsLocalRing (isUnit_add_of_dvd isUnit_iff_not_dvd mem_maximalIdeal_iff_dvd)
namespace WeierstrassCurve
variable {R : Type*} [CommRing R] [IsDomain R] (W : WeierstrassCurve R) {π : R}
namespace Affine
variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
  {W : Affine F} [IsIntegral v.valuationSubring W]
private theorem stage_data {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W)) :
    Prime ϖ ∧ (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring ∧
      (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring ∧
      (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring ∧
      ∃ A₂ : v.valuationSubring, (integralModel v.valuationSubring W).a₂ = ϖ * A₂ ∧ ¬ ϖ ∣ A₂ := by
  obtain ⟨-, ⟨A₂, hA₂⟩, h₂', h₃, h₄, h₆⟩ := isTateOddStage_iff.1 hst
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    exact h₂' (by simp [hA₂])
  refine ⟨(Ideal.span_singleton_prime hϖ0).mp (hϖ ▸ (maximalIdeal.isMaximal _).isPrime),
    (mem_maximalIdeal_iff_dvd hϖ).2 ((dvd_pow_self ϖ (by norm_num)).trans h₃),
    (mem_maximalIdeal_iff_dvd hϖ).2 ((dvd_pow_self ϖ (by norm_num)).trans h₄),
    (mem_maximalIdeal_iff_dvd hϖ).2 ((dvd_pow_self ϖ (by norm_num)).trans h₆), A₂, hA₂,
    fun hd ↦ h₂' ?_⟩
  rw [hA₂, pow_two]
  exact mul_dvd_mul_left ϖ hd
private def farPoints (ϖ : v.valuationSubring) : Set W.Point :=
  {P | ∃ (x y : v.valuationSubring) (h : W.Nonsingular (x : F) (y : F)), P = .some _ _ h ∧
    ϖ ^ 2 ∣ x ∧ ϖ ^ 2 ∣ y}
private theorem neg_mem_farPoints {ϖ : v.valuationSubring}
    (h₃ : ϖ ^ 2 ∣ (integralModel v.valuationSubring W).a₃) {P : W.Point}
    (hP : P ∈ farPoints v ϖ) : -P ∈ farPoints v ϖ := by
  obtain ⟨x, y, h, rfl, hx, hy⟩ := hP
  have hnegY : W.negY (x : F) (y : F) =
      ((-y - (integralModel v.valuationSubring W).a₁ * x -
        (integralModel v.valuationSubring W).a₃ : v.valuationSubring) : F) := by
    rw [negY, ← coe_integralModel_a₁ v, ← coe_integralModel_a₃ v]
    push_cast
    ring
  refine ⟨x, _, hnegY ▸ (nonsingular_neg ..).2 h, ?_, hx,
    dvd_sub (dvd_sub (dvd_neg.2 hy) (hx.mul_left _)) h₃⟩
  rw [Point.neg_some, Point.some.injEq]
  exact ⟨rfl, hnegY⟩
private theorem exists_eq_of_notMem_farPoints {ϖ : v.valuationSubring}
    (hp : Prime ϖ) (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W))
    {A₂ : v.valuationSubring} (hA₂ : (integralModel v.valuationSubring W).a₂ = ϖ * A₂)
    {x y : v.valuationSubring} (h : W.Nonsingular (x : F) (y : F)) (hx : ϖ ∣ x) (hy : ϖ ∣ y)
    (hF : Point.some _ _ h ∉ farPoints v ϖ) :
    ∃ X Y : v.valuationSubring, x = ϖ * X ∧ y = ϖ ^ 2 * Y ∧ ¬ ϖ ∣ X ∧ ϖ ∣ X + A₂ := by
  obtain ⟨h₁, -, -, h₃, h₄, h₆⟩ := isTateOddStage_iff.1 hst
  obtain ⟨X, rfl⟩ := hx
  obtain ⟨Y, rfl⟩ := hy
  have hE := (equation_integralModel_iff v).2 h.left
  by_cases hX : ϖ ∣ X
  · obtain ⟨X, rfl⟩ := hX
    have hY := (integralModel _ W).dvd_of_equation_sq_mul hp h₃
      ((dvd_pow_self ϖ (by norm_num)).trans h₄) ((pow_dvd_pow ϖ (by norm_num)).trans h₆)
      (X := X) (Y := Y) (by rwa [pow_two, mul_assoc])
    exact absurd ⟨_, _, h, rfl, ⟨X, by ring⟩, by rw [pow_two]; exact mul_dvd_mul_left ϖ hY⟩ hF
  obtain ⟨⟨Y, rfl⟩, hXA⟩ := (integralModel _ W).dvd_and_dvd_add_of_equation hp h₁ hA₂ h₃ h₄ h₆ hX hE
  exact ⟨X, Y, rfl, by ring, hX, hXA⟩
variable [DecidableEq F]
private theorem notMem_of_mem_farPoints {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hm₃ : (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring)
    (hm₄ : (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring)
    (hm₆ : (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring)
    {P : W.Point} (hP : P ∈ farPoints v ϖ) : P ∉ W.nonsingularReduction v := by
  obtain ⟨x, y, h, rfl, hx, hy⟩ := hP
  exact (some_coe_notMem_nonsingularReduction_iff v hm₃ hm₄ hm₆ h).2
    ⟨(mem_maximalIdeal_iff_dvd hϖ).2 ((dvd_pow_self ϖ two_ne_zero).trans hx),
      (mem_maximalIdeal_iff_dvd hϖ).2 ((dvd_pow_self ϖ two_ne_zero).trans hy)⟩
private theorem add_mem_of_notMem_farPoints {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W)) {P Q : W.Point}
    (hP : P ∉ W.nonsingularReduction v) (hQ : Q ∉ W.nonsingularReduction v)
    (hPF : P ∉ farPoints v ϖ) (hQF : Q ∉ farPoints v ϖ) : P + Q ∈ W.nonsingularReduction v := by
  obtain ⟨hp, hm₃, hm₄, hm₆, A₂, hA₂, hA₂'⟩ := stage_data v hϖ hst
  obtain ⟨⟨α₁, hα₁⟩, -, -, ⟨α₃, hα₃⟩, -, ⟨α₆, hα₆⟩⟩ := isTateOddStage_iff.1 hst
  obtain ⟨x₁, y₁, h₁, rfl, hx₁, hy₁⟩ :=
    exists_eq_some_of_notMem_nonsingularReduction v hm₃ hm₄ hm₆ hP
  obtain ⟨x₂, y₂, h₂, rfl, hx₂, hy₂⟩ :=
    exists_eq_some_of_notMem_nonsingularReduction v hm₃ hm₄ hm₆ hQ
  obtain ⟨X₁, Y₁, rfl, rfl, hX₁, ⟨c₁, hc₁⟩⟩ := exists_eq_of_notMem_farPoints v hp hst hA₂ h₁
    ((mem_maximalIdeal_iff_dvd hϖ).1 hx₁) ((mem_maximalIdeal_iff_dvd hϖ).1 hy₁) hPF
  obtain ⟨X₂, Y₂, rfl, rfl, hX₂, ⟨c₂, hc₂⟩⟩ := exists_eq_of_notMem_farPoints v hp hst hA₂ h₂
    ((mem_maximalIdeal_iff_dvd hϖ).1 hx₂) ((mem_maximalIdeal_iff_dvd hϖ).1 hy₂) hQF
  by_contra hPQ
  obtain ⟨x₃, -, L, -, -, -, hx₃, -, he₁, -, -, he₃⟩ :=
    exists_chord_of_add_notMem_nonsingularReduction v hm₃ hm₄ hm₆ hPQ
  obtain ⟨X₃, rfl⟩ := (mem_maximalIdeal_iff_dvd hϖ).1 hx₃
  
  obtain ⟨L, rfl⟩ : ϖ ∣ L := hp.dvd_of_dvd_pow (n := 2)
    ⟨X₁ + X₂ + X₃ - α₁ * L + A₂, by rw [hα₁, hA₂] at he₁; linear_combination he₁⟩
  
  have hu : IsUnit (X₁ * X₂) :=
    ((isUnit_iff_not_dvd hϖ).2 hX₁).mul ((isUnit_iff_not_dvd hϖ).2 hX₂)
  obtain ⟨X₃, rfl⟩ : ϖ ∣ X₃ := by
    refine (hu.dvd_mul_left).1 ⟨(Y₁ - L * X₁) ^ 2 + α₃ * (Y₁ - L * X₁) - α₆, ?_⟩
    refine mul_left_cancel₀ (pow_ne_zero 3 hp.ne_zero) ?_
    rw [hα₃, hα₆] at he₃
    linear_combination he₃
  
  rw [hα₁, hA₂] at he₁
  refine hA₂' ⟨c₁ + c₂ - L ^ 2 - α₁ * L + X₃, mul_left_cancel₀ hp.ne_zero ?_⟩
  linear_combination he₁ + ϖ * hc₁ + ϖ * hc₂
private theorem add_notMem_of_mem_farPoints {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W)) {P Q : W.Point}
    (hP : P ∉ W.nonsingularReduction v) (hPF : P ∉ farPoints v ϖ) (hQ : Q ∈ farPoints v ϖ) :
    P + Q ∉ W.nonsingularReduction v := by
  obtain ⟨hp, hm₃, hm₄, hm₆, A₂, hA₂, -⟩ := stage_data v hϖ hst
  obtain ⟨x₁, y₁, h₁, rfl, hx₁, hy₁⟩ :=
    exists_eq_some_of_notMem_nonsingularReduction v hm₃ hm₄ hm₆ hP
  obtain ⟨X₁, Y₁, rfl, rfl, hX₁, -⟩ := exists_eq_of_notMem_farPoints v hp hst hA₂ h₁
    ((mem_maximalIdeal_iff_dvd hϖ).1 hx₁) ((mem_maximalIdeal_iff_dvd hϖ).1 hy₁) hPF
  obtain ⟨x₂, y₂, h₂, rfl, ⟨X₂, rfl⟩, ⟨Y₂, rfl⟩⟩ := hQ
  obtain ⟨L, hLd, hxy, hℓ⟩ := exists_slope_eq_dvd_of_not_dvd (W := W) v hϖ hp.ne_zero hX₁
  rw [Point.add_some hxy, some_notMem_nonsingularReduction_iff v hm₃ hm₄ hm₆, hℓ]
  set X₃ := L ^ 2 + (integralModel v.valuationSubring W).a₁ * L -
    (integralModel v.valuationSubring W).a₂ - ϖ * X₁ - ϖ ^ 2 * X₂ with hX₃
  have hdX₃ : ϖ ∣ X₃ := by
    obtain ⟨l, hl⟩ := hLd
    rw [hX₃, hA₂, hl]
    exact ⟨ϖ * l ^ 2 + (integralModel v.valuationSubring W).a₁ * l - A₂ - X₁ - ϖ * X₂, by ring⟩
  have hx₃ : W.addX ((ϖ * X₁ : v.valuationSubring) : F) ((ϖ ^ 2 * X₂ : v.valuationSubring) : F)
      (L : F) = ((X₃ : v.valuationSubring) : F) := by
    rw [addX, ← coe_integralModel_a₁ v, ← coe_integralModel_a₂ v, hX₃]
    push_cast
    ring
  have hy₃ : W.addY ((ϖ * X₁ : v.valuationSubring) : F) ((ϖ ^ 2 * X₂ : v.valuationSubring) : F)
      ((ϖ ^ 2 * Y₁ : v.valuationSubring) : F) (L : F) =
        ((-(L * (X₃ - ϖ * X₁) + ϖ ^ 2 * Y₁) - (integralModel v.valuationSubring W).a₁ * X₃ -
          (integralModel v.valuationSubring W).a₃ : v.valuationSubring) : F) := by
    rw [addY, negAddY, hx₃, negY, ← coe_integralModel_a₁ v, ← coe_integralModel_a₃ v]
    push_cast
    ring
  rw [hx₃, hy₃, ← Valuation.mem_maximalIdeal_iff, ← Valuation.mem_maximalIdeal_iff,
    mem_maximalIdeal_iff_dvd hϖ, mem_maximalIdeal_iff_dvd hϖ]
  refine ⟨hdX₃, ?_⟩
  refine dvd_sub (dvd_sub (dvd_neg.2 (dvd_add ?_ ?_)) (hdX₃.mul_left _))
    ((mem_maximalIdeal_iff_dvd hϖ).1 hm₃)
  · exact hLd.mul_right _
  · exact (dvd_pow_self ϖ two_ne_zero).mul_right _
private theorem add_notMem_farPoints {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W)) {P Q : W.Point}
    (hP : P ∈ farPoints v ϖ) (hQ : Q ∈ farPoints v ϖ) : P + Q ∉ farPoints v ϖ := by
  intro hPQ
  obtain ⟨hp, hm₃, hm₄, hm₆, A₂, hA₂, hA₂'⟩ := stage_data v hϖ hst
  obtain ⟨⟨α₁, hα₁⟩, -⟩ := isTateOddStage_iff.1 hst
  have hPQb := notMem_of_mem_farPoints v hϖ hm₃ hm₄ hm₆ hPQ
  obtain ⟨x₁, y₁, h₁, rfl, ⟨X₁, rfl⟩, -⟩ := hP
  obtain ⟨x₂, y₂, h₂, rfl, ⟨X₂, rfl⟩, -⟩ := hQ
  obtain ⟨x₃, y₃, L, h₃, heq, -, -, -, he₁, -, -, -⟩ :=
    exists_chord_of_add_notMem_nonsingularReduction v hm₃ hm₄ hm₆ hPQb
  obtain ⟨x₃', y₃', h₃', he, ⟨X₃, rfl⟩, -⟩ := hPQ
  obtain rfl : x₃ = ϖ ^ 2 * X₃ :=
    Subtype.val_injective (Point.some.inj (heq.symm.trans he)).1
  rw [hα₁, hA₂] at he₁
  obtain ⟨L, rfl⟩ : ϖ ∣ L := hp.dvd_of_dvd_pow (n := 2)
    ⟨ϖ * X₁ + ϖ * X₂ + ϖ * X₃ - α₁ * L + A₂, by linear_combination he₁⟩
  exact hA₂' ⟨L ^ 2 + α₁ * L - X₁ - X₂ - X₃,
    mul_left_cancel₀ hp.ne_zero (by linear_combination -he₁)⟩
private def nearSubgroup {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W)) : AddSubgroup W.Point where
  carrier := (farPoints v ϖ)ᶜ
  zero_mem' hF := by
    obtain ⟨-, hm₃, hm₄, hm₆, -⟩ := stage_data v hϖ hst
    exact notMem_of_mem_farPoints v hϖ hm₃ hm₄ hm₆ hF (zero_mem _)
  add_mem' {P Q} hP hQ hF := by
    obtain ⟨-, hm₃, hm₄, hm₆, -⟩ := stage_data v hϖ hst
    have h₃ : ϖ ^ 2 ∣ (integralModel v.valuationSubring W).a₃ := (isTateOddStage_iff.1 hst).2.2.2.1
    by_cases hP0 : P ∈ W.nonsingularReduction v <;> by_cases hQ0 : Q ∈ W.nonsingularReduction v
    · exact notMem_of_mem_farPoints v hϖ hm₃ hm₄ hm₆ hF (add_mem hP0 hQ0)
    · refine add_notMem_of_mem_farPoints v hϖ hst hQ0 hQ (neg_mem_farPoints v h₃ hF) ?_
      simpa using hP0
    · refine add_notMem_of_mem_farPoints v hϖ hst hP0 hP (neg_mem_farPoints v h₃ hF) ?_
      simpa [add_neg_cancel_comm] using hQ0
    · exact notMem_of_mem_farPoints v hϖ hm₃ hm₄ hm₆ hF
        (add_mem_of_notMem_farPoints v hϖ hst hP0 hQ0 hP hQ)
  neg_mem' {P} hP hF :=
    hP (by simpa using neg_mem_farPoints v (isTateOddStage_iff.1 hst).2.2.2.1 hF)
private theorem mem_nearSubgroup {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W)) {P : W.Point} :
    P ∈ nearSubgroup v hϖ hst ↔ P ∉ farPoints v ϖ :=
  Iff.rfl
private theorem add_mem_nearSubgroup {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W)) {P Q : W.Point}
    (hP : P ∉ nearSubgroup v hϖ hst) (hQ : Q ∉ nearSubgroup v hϖ hst) :
    P + Q ∈ nearSubgroup v hϖ hst :=
  (mem_nearSubgroup v hϖ hst).2 <| add_notMem_farPoints v hϖ hst
    (not_not.1 ((mem_nearSubgroup v hϖ hst).not.1 hP))
    (not_not.1 ((mem_nearSubgroup v hϖ hst).not.1 hQ))
private theorem le_nearSubgroup {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W)) :
    W.nonsingularReduction v ≤ nearSubgroup v hϖ hst := fun _ hP ↦ by
  obtain ⟨-, hm₃, hm₄, hm₆, -⟩ := stage_data v hϖ hst
  exact (mem_nearSubgroup v hϖ hst).2 fun hF ↦ notMem_of_mem_farPoints v hϖ hm₃ hm₄ hm₆ hF hP
private theorem add_mem_addSubgroupOf_nearSubgroup {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W)) {P Q : nearSubgroup v hϖ hst}
    (hP : P ∉ (W.nonsingularReduction v).addSubgroupOf (nearSubgroup v hϖ hst))
    (hQ : Q ∉ (W.nonsingularReduction v).addSubgroupOf (nearSubgroup v hϖ hst)) :
    P + Q ∈ (W.nonsingularReduction v).addSubgroupOf (nearSubgroup v hϖ hst) := by
  rw [AddSubgroup.mem_addSubgroupOf] at hP hQ ⊢
  exact add_mem_of_notMem_farPoints v hϖ hst hP hQ ((mem_nearSubgroup v hϖ hst).1 P.2)
    ((mem_nearSubgroup v hϖ hst).1 Q.2)
private theorem relIndex_nearSubgroup_dvd_two {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W)) :
    (W.nonsingularReduction v).relIndex (nearSubgroup v hϖ hst) ∣ 2 :=
  AddSubgroup.index_dvd_two_of_add_mem fun _ _ ↦ add_mem_addSubgroupOf_nearSubgroup v hϖ hst
private theorem index_nearSubgroup_dvd_two {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W)) :
    (nearSubgroup v hϖ hst).index ∣ 2 :=
  AddSubgroup.index_dvd_two_of_add_mem fun _ _ ↦ add_mem_nearSubgroup v hϖ hst
theorem index_nonsingularReduction_dvd_four_of_isTateOddStage_zero {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W)) :
    (W.nonsingularReduction v).index ∣ 4 := by
  rw [← AddSubgroup.relIndex_mul_index (le_nearSubgroup v hϖ hst)]
  exact mul_dvd_mul (relIndex_nearSubgroup_dvd_two v hϖ hst) (index_nearSubgroup_dvd_two v hϖ hst)
theorem index_nonsingularReduction_dvd_four_of_isTateTerminal_IStar {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ}) {n : ℕ}
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar (n + 1))) :
    (W.nonsingularReduction v).index ∣ 4 :=
  index_nonsingularReduction_dvd_four_of_isTateOddStage_zero v hϖ h.isTateOddStage_zero_of_IStar
end Affine
end WeierstrassCurve
end
end

-- TauCeti.GroupTheory.Index.Three
section
namespace Subgroup
variable {G : Type*} [Group G] {H : Subgroup G}
end Subgroup
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Three
section
section
open _root_.IsLocalRing Polynomial TauCeti
open TauCeti.IsLocalRing (mem_maximalIdeal_iff_dvd)
namespace WeierstrassCurve
namespace Affine
variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
  {W : Affine F} [IsIntegral v.valuationSubring W]
private theorem prime_and_mem_maximalIdeal_of_isTateTerminal_IVStar {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .IVStar) :
    Prime ϖ ∧ (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring ∧
      (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring ∧
      (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring := by
  obtain ⟨-, -, ⟨A₃, h₃⟩, -, ⟨A₆, h₆⟩, -⟩ := isTateTerminal_IVStar.1 h
  obtain ⟨-, d₃, d₄, d₆⟩ := h.dvd_b₂_and_dvd_a₃_and_dvd_a₄_and_dvd_a₆ fun _ ↦ nofun
  refine ⟨(IsTateTerminal.prime_and_not_dvd_of_IVStar
    (hϖ ▸ (maximalIdeal.isMaximal _).isPrime) h h₃ h₆).1, ?_⟩
  simp only [hϖ, Ideal.mem_span_singleton]
  exact ⟨d₃, d₄, d₆⟩
private theorem exists_neg_eq_of_isTateTerminal_IVStar {ϖ : v.valuationSubring}
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .IVStar) {A₃ : v.valuationSubring}
    (h₃ : (integralModel v.valuationSubring W).a₃ = ϖ ^ 2 * A₃) {x y X Y : v.valuationSubring}
    {hxy : W.Nonsingular x y} (hx : x = ϖ ^ 2 * X) (hy : y = ϖ ^ 2 * Y) :
    ∃ (Y' : v.valuationSubring) (h' : W.Nonsingular x ((ϖ ^ 2 * Y' : v.valuationSubring) : F)),
      -Point.some _ _ hxy = Point.some _ _ h' ∧ ϖ ∣ Y' + Y + A₃ := by
  obtain ⟨A₁, hA₁⟩ := (isTateTerminal_IVStar.1 h).1
  have hneg : W.negY x y = ((ϖ ^ 2 * (-Y - A₃ - ϖ * A₁ * X) : v.valuationSubring) : F) := by
    rw [← coe_negY_integralModel, negY, hx, hy, hA₁, h₃]
    congr 1
    ring
  refine ⟨_, hneg ▸ (nonsingular_neg ..).2 hxy, ?_, ⟨-(A₁ * X), by ring⟩⟩
  rw [Point.neg_some, Point.some.injEq]
  exact ⟨rfl, hneg⟩
variable [DecidableEq F]
private theorem exists_eq_sq_mul_of_notMem_of_isTateTerminal_IVStar {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .IVStar) {A₃ A₆ : v.valuationSubring}
    (h₃ : (integralModel v.valuationSubring W).a₃ = ϖ ^ 2 * A₃)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ 4 * A₆) {x y : v.valuationSubring}
    {hxy : W.Nonsingular x y} (hP : Point.some _ _ hxy ∉ W.nonsingularReduction v) :
    ∃ X Y, x = ϖ ^ 2 * X ∧ y = ϖ ^ 2 * Y ∧ ϖ ∣ Y ^ 2 + A₃ * Y - A₆ := by
  obtain ⟨h₁, h₂, -, h₄, -, -⟩ := isTateTerminal_IVStar.1 h
  obtain ⟨hp, m₃, m₄, m₆⟩ := prime_and_mem_maximalIdeal_of_isTateTerminal_IVStar v hϖ h
  obtain ⟨hx, hy⟩ := (some_notMem_nonsingularReduction_iff v m₃ m₄ m₆ hxy).1 hP
  exact exists_eq_sq_mul_of_equation _ hp h₁ h₂ h₃ h₄ h₆
    ((equation_integralModel_iff v).2 hxy.left)
    ((mem_maximalIdeal_iff_dvd hϖ).1 ((Valuation.mem_maximalIdeal_iff (v := v)).2 hx))
    ((mem_maximalIdeal_iff_dvd hϖ).1 ((Valuation.mem_maximalIdeal_iff (v := v)).2 hy))
private theorem pow_three_dvd_sub_of_isTateTerminal_IVStar {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .IVStar)
    {x₁ y₁ x₂ y₂ : v.valuationSubring} {h₁ : W.Nonsingular x₁ y₁} {h₂ : W.Nonsingular x₂ y₂}
    (hP : Point.some _ _ h₁ ∉ W.nonsingularReduction v)
    (hQ : Point.some _ _ h₂ ∉ W.nonsingularReduction v)
    (hPQ : Point.some _ _ h₁ + Point.some _ _ h₂ ∉ W.nonsingularReduction v) :
    ϖ ^ 3 ∣ y₁ - y₂ := by
  obtain ⟨ha₁, ha₂, ⟨A₃, h₃⟩, -, ⟨A₆, h₆⟩, -⟩ := isTateTerminal_IVStar.1 h
  obtain ⟨hp, m₃, m₄, m₆⟩ := prime_and_mem_maximalIdeal_of_isTateTerminal_IVStar v hϖ h
  obtain ⟨X₁, -, rfl, -, -⟩ := exists_eq_sq_mul_of_notMem_of_isTateTerminal_IVStar v hϖ h h₃ h₆ hP
  obtain ⟨X₂, -, rfl, -, -⟩ := exists_eq_sq_mul_of_notMem_of_isTateTerminal_IVStar v hϖ h h₃ h₆ hQ
  obtain ⟨x₃, -, ℓ, -, -, -, hx₃, -, hs, hL, -⟩ :=
    exists_chord_of_add_notMem_nonsingularReduction v m₃ m₄ m₆ hPQ
  
  have hℓ : ϖ ∣ ℓ := by
    refine hp.dvd_of_dvd_pow (n := 2) ?_
    rw [show ℓ ^ 2 = ϖ * (ϖ * X₁) + ϖ * (ϖ * X₂) + x₃ + (integralModel v.valuationSubring W).a₂ -
        (integralModel v.valuationSubring W).a₁ * ℓ by linear_combination hs]
    exact dvd_sub (dvd_add (dvd_add (dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _))
      ((mem_maximalIdeal_iff_dvd hϖ).1 hx₃)) ((dvd_pow_self ϖ two_ne_zero).trans ha₂))
      (ha₁.mul_right ℓ)
  rw [hL, show ϖ ^ 2 * X₁ - ϖ ^ 2 * X₂ = ϖ ^ 2 * (X₁ - X₂) by ring, pow_succ']
  exact mul_dvd_mul hℓ (dvd_mul_right _ _)
private theorem two_nsmul_notMem_of_isTateTerminal_IVStar {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .IVStar) {x y : v.valuationSubring}
    {hxy : W.Nonsingular x y} (hP : Point.some _ _ hxy ∉ W.nonsingularReduction v) :
    2 • Point.some _ _ hxy ∉ W.nonsingularReduction v := by
  obtain ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩, ⟨A₃, h₃⟩, ⟨A₄, hA₄⟩, ⟨A₆, h₆⟩, -⟩ := isTateTerminal_IVStar.1 h
  obtain ⟨-, m₃, _, _⟩ := prime_and_mem_maximalIdeal_of_isTateTerminal_IVStar v hϖ h
  obtain ⟨hp, hb⟩ := IsTateTerminal.prime_and_not_dvd_of_IVStar
    (hϖ ▸ (maximalIdeal.isMaximal _).isPrime) h h₃ h₆
  obtain ⟨X, Y, rfl, rfl, hY⟩ :=
    exists_eq_sq_mul_of_notMem_of_isTateTerminal_IVStar v hϖ h h₃ h₆ hP
  
  have hDu : IsUnit (2 * Y + A₃ + ϖ * A₁ * X) := by
    by_contra hn
    refine not_dvd_two_mul_add_of_not_dvd_sq_add_four_mul (p := ϖ) hb hY ?_
    rw [show 2 * Y + A₃ = (2 * Y + A₃ + ϖ * A₁ * X) - ϖ * (A₁ * X) by ring]
    exact dvd_sub ((mem_maximalIdeal_iff_dvd hϖ).1 ((mem_maximalIdeal _).2 hn)) (dvd_mul_right _ _)
  have hden : 2 * (ϖ ^ 2 * Y) + (integralModel v.valuationSubring W).a₁ * (ϖ ^ 2 * X) +
      (integralModel v.valuationSubring W).a₃ = ϖ ^ 2 * (2 * Y + A₃ + ϖ * A₁ * X) := by
    rw [hA₁, h₃]
    ring
  
  refine two_nsmul_notMem_of_slope_mem v
    ((mem_maximalIdeal_iff_dvd hϖ).2 ⟨ϖ * A₂, by rw [hA₂]; ring⟩) m₃
    ((mem_maximalIdeal_iff_dvd hϖ).2 ⟨ϖ * X, by ring⟩)
    ((mem_maximalIdeal_iff_dvd hϖ).2 ⟨ϖ * Y, by ring⟩)
    (ℓ := ϖ * ((3 * ϖ * X ^ 2 + 2 * ϖ * A₂ * X + A₄ - A₁ * Y) * ↑hDu.unit⁻¹))
    ((mem_maximalIdeal_iff_dvd hϖ).2 (dvd_mul_right _ _)) ?_ ?_
  · rw [hden]
    exact mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hDu.ne_zero
  · rw [hden, hA₁, hA₂, hA₄]
    linear_combination (ϖ ^ 3 * (3 * ϖ * X ^ 2 + 2 * ϖ * A₂ * X + A₄ - A₁ * Y)) *
      hDu.val_inv_mul
theorem index_nonsingularReduction_eq_three_of_isTateTerminal_IVStar_of_notMem
    {ϖ : v.valuationSubring} (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .IVStar) {P : W.Point}
    (hP : P ∉ W.nonsingularReduction v) : (W.nonsingularReduction v).index = 3 := by
  obtain ⟨-, -, ⟨A₃, h₃⟩, -, ⟨A₆, h₆⟩, -⟩ := isTateTerminal_IVStar.1 h
  obtain ⟨hp, hb⟩ := IsTateTerminal.prime_and_not_dvd_of_IVStar
    (hϖ ▸ (maximalIdeal.isMaximal _).isPrime) h h₃ h₆
  obtain ⟨-, m₃, m₄, m₆⟩ := prime_and_mem_maximalIdeal_of_isTateTerminal_IVStar v hϖ h
  obtain ⟨x₀, y₀, h₀, rfl, -, -⟩ := exists_eq_some_of_notMem_nonsingularReduction v m₃ m₄ m₆ hP
  obtain ⟨X₀, Y₀, hx₀, hy₀, hY₀⟩ :=
    exists_eq_sq_mul_of_notMem_of_isTateTerminal_IVStar v hϖ h h₃ h₆ hP
  
  have hY₀' : ¬ ϖ ∣ 2 * Y₀ + A₃ := not_dvd_two_mul_add_of_not_dvd_sq_add_four_mul hb hY₀
  refine AddSubgroup.index_eq_three_of_two_nsmul_notMem
    (two_nsmul_notMem_of_isTateTerminal_IVStar v hϖ h hP) fun Q ↦ ?_
  by_cases hQ : Q ∈ W.nonsingularReduction v
  · exact Or.inl hQ
  obtain ⟨x, y, hxy, rfl, -, -⟩ := exists_eq_some_of_notMem_nonsingularReduction v m₃ m₄ m₆ hQ
  obtain ⟨X, Y, -, hy, hY⟩ := exists_eq_sq_mul_of_notMem_of_isTateTerminal_IVStar v hϖ h h₃ h₆ hQ
  
  have hcancel {z : v.valuationSubring} (hz : ϖ ^ 3 ∣ ϖ ^ 2 * z) : ϖ ∣ z :=
    (mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)).1 (by rwa [← pow_succ])
  rcases hp.dvd_or_dvd (show ϖ ∣ (Y - Y₀) * (Y + Y₀ + A₃) by
    rw [show (Y - Y₀) * (Y + Y₀ + A₃) = (Y ^ 2 + A₃ * Y - A₆) - (Y₀ ^ 2 + A₃ * Y₀ - A₆) by ring]
    exact dvd_sub hY hY₀) with hd | hd
  · 
    refine Or.inr (Or.inl (by_contra fun hn ↦ hY₀' ?_))
    
    obtain ⟨Y₀', h₀', hneg, hY₀''⟩ :=
      exists_neg_eq_of_isTateTerminal_IVStar v h h₃ hx₀ hy₀ (hxy := h₀)
    rw [hneg] at hn
    have hd' := hcancel (show ϖ ^ 3 ∣ ϖ ^ 2 * (Y₀' - Y) by
      rw [mul_sub, ← hy]
      exact pow_three_dvd_sub_of_isTateTerminal_IVStar v hϖ h (by rwa [← hneg, neg_mem_iff]) hQ hn)
    rw [show 2 * Y₀ + A₃ = (Y₀' + Y₀ + A₃) - (Y₀' - Y) - (Y - Y₀) by ring]
    exact dvd_sub (dvd_sub hY₀'' hd') hd
  · 
    refine Or.inr (Or.inr (by_contra fun hn ↦ hY₀' ?_))
    have hd' := hcancel (show ϖ ^ 3 ∣ ϖ ^ 2 * (Y₀ - Y) by
      rw [mul_sub, ← hy₀, ← hy]
      exact pow_three_dvd_sub_of_isTateTerminal_IVStar v hϖ h hP hQ hn)
    rw [show 2 * Y₀ + A₃ = (Y + Y₀ + A₃) + (Y₀ - Y) by ring]
    exact dvd_add hd hd'
theorem index_nonsingularReduction_dvd_three_of_isTateTerminal_IVStar {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .IVStar) :
    (W.nonsingularReduction v).index ∣ 3 := by
  by_cases hP : ∃ P, P ∉ W.nonsingularReduction v
  · obtain ⟨P, hP⟩ := hP
    rw [index_nonsingularReduction_eq_three_of_isTateTerminal_IVStar_of_notMem v hϖ h hP]
  · push Not at hP
    rw [AddSubgroup.index_eq_one.2 (eq_top_iff.2 fun P _ ↦ hP P)]
    exact one_dvd 3
end Affine
end WeierstrassCurve
end
end

-- TauCeti.Algebra.CubicDiscriminant
section
namespace TauCeti.Cubic
variable {R : Type*} [CommRing R] {d a₂ a₄ a₆ x : R}
theorem dvd_discr (hf : d ∣ x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆)
    (hderiv : d ∣ (3 * x ^ 2 + 2 * a₂ * x + a₄) ^ 2) :
    d ∣ (_root_.Cubic.mk 1 a₂ a₄ a₆).discr := by
  have hid : (_root_.Cubic.mk 1 a₂ a₄ a₆).discr =
      (27 * x ^ 3 + 27 * a₂ * x ^ 2 + 27 * a₄ * x - 4 * a₂ ^ 3 + 18 * a₂ * a₄ - 27 * a₆) *
          (x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆)
        - (3 * x ^ 2 + 2 * a₂ * x - a₂ ^ 2 + 4 * a₄) * (3 * x ^ 2 + 2 * a₂ * x + a₄) ^ 2 := by
    simp only [_root_.Cubic.discr]; ring
  exact hid ▸ dvd_sub (Dvd.dvd.mul_left hf _) (Dvd.dvd.mul_left hderiv _)
theorem dvd_discr_of_dvd_sub {y z : R} (h₁ : d ∣ x + y + z + a₂)
    (h₂ : d ∣ x * y + x * z + y * z - a₄) (h₃ : d ∣ x * y * z + a₆) (h : d ∣ x - y) :
    d ∣ (_root_.Cubic.mk 1 a₂ a₄ a₆).discr := by
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨w, hw⟩ := h₂
  obtain ⟨r, hr⟩ := h₃
  obtain ⟨e, he⟩ := h
  
  refine dvd_discr (x := x) ⟨u * x ^ 2 - w * x + r, ?_⟩
    (dvd_pow ⟨e * (x - z) + 2 * u * x - w, ?_⟩ two_ne_zero)
  · linear_combination x ^ 2 * hu - x * hw + hr
  · linear_combination 2 * x * hu - hw + (x - z) * he
end TauCeti.Cubic
end

-- TauCeti.RingTheory.Valuation.PrincipalMaximalIdeal
section
open _root_.IsLocalRing
namespace Valuation
variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
  {ϖ : v.valuationSubring}
theorem map_lt_one_of_maximalIdeal_eq_span_of_dvd
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ}) {z : v.valuationSubring}
    (hz : ϖ ∣ z) : v (z : F) < 1 :=
  (Valuation.mem_maximalIdeal_iff (v := v)).1
    ((TauCeti.IsLocalRing.mem_maximalIdeal_iff_dvd hϖ).2 hz)
theorem map_lt_one_of_maximalIdeal_eq_span
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ}) : v (ϖ : F) < 1 :=
  v.map_lt_one_of_maximalIdeal_eq_span_of_dvd hϖ (dvd_refl ϖ)
theorem exists_pow_eq_of_pow_lt_of_le_one
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ}) :
    ∀ (n : ℕ) {z : F}, v (ϖ : F) ^ n < v z → v z ≤ 1 → ∃ j < n, v (ϖ : F) ^ j = v z
  | 0, z, hlt, hle => absurd hle (not_le.2 (by rwa [pow_zero] at hlt))
  | n + 1, z, hlt, hle => by
    rcases hle.lt_or_eq with hz | hz
    · have hm : (⟨z, (v.mem_valuationSubring_iff z).2 hle⟩ : v.valuationSubring) ∈
          maximalIdeal v.valuationSubring := (Valuation.mem_maximalIdeal_iff (v := v)).2 hz
      rw [hϖ, Ideal.mem_span_singleton'] at hm
      obtain ⟨r, hr⟩ := hm
      have hrz : (r : F) * ϖ = z := congrArg Subtype.val hr
      obtain ⟨j, hj, hjr⟩ := exists_pow_eq_of_pow_lt_of_le_one hϖ n (z := r)
        (by
          rw [← hrz, map_mul, pow_succ] at hlt
          exact lt_of_mul_lt_mul_right' hlt)
        r.2
      exact ⟨j + 1, by lia, by rw [pow_succ, hjr, ← map_mul, hrz]⟩
    · exact ⟨0, by lia, by rw [pow_zero, hz]⟩
theorem natCard_range_inter_Ioc_pow (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hϖ0 : (ϖ : F) ≠ 0) (n : ℕ) :
    Nat.card ↥(Set.range v ∩ Set.Ioc (v (ϖ : F) ^ n) 1) = n := by
  have h0 : 0 < v (ϖ : F) := zero_lt_iff.2 ((map_ne_zero v).2 hϖ0)
  have h1 := v.map_lt_one_of_maximalIdeal_eq_span hϖ
  have hS : Set.range v ∩ Set.Ioc (v (ϖ : F) ^ n) 1 =
      (v (ϖ : F) ^ ·) '' (Finset.range n : Set ℕ) := by
    ext γ
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_Ioc, Set.mem_image, Finset.coe_range,
      Set.mem_Iio]
    constructor
    · rintro ⟨⟨z, rfl⟩, hlt, hle⟩
      exact v.exists_pow_eq_of_pow_lt_of_le_one hϖ n hlt hle
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨_, map_pow v _ j⟩, pow_lt_pow_right_of_lt_one₀ h0 h1 hj, pow_le_one₀ zero_le h1.le⟩
  rw [Nat.card_coe_set_eq, hS, Set.ncard_image_of_injective _
    (pow_right_strictAnti₀ h0 h1).injective, Set.ncard_coe_finset, Finset.card_range]
end Valuation
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Residue.Cubic
section
section
open _root_.IsLocalRing Polynomial
open TauCeti.IsLocalRing (mem_maximalIdeal_iff_dvd)
namespace WeierstrassCurve
namespace Affine
variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
  {W : Affine F} [IsIntegral v.valuationSubring W] [DecidableEq F]
omit [DecidableEq F] in
private theorem prime_and_dvd_and_not_dvd_discr_of_isTateTerminal_IStar_zero
    {ϖ : v.valuationSubring} (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar 0))
    {A₂ A₄ A₆ : v.valuationSubring} (h₂ : (integralModel v.valuationSubring W).a₂ = ϖ * A₂)
    (h₄ : (integralModel v.valuationSubring W).a₄ = ϖ ^ 2 * A₄)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ 3 * A₆) :
    Prime ϖ ∧ ϖ ∣ (integralModel v.valuationSubring W).a₁ ∧
      ϖ ^ 2 ∣ (integralModel v.valuationSubring W).a₃ ∧ ¬ ϖ ∣ (Cubic.mk 1 A₂ A₄ A₆).discr := by
  obtain ⟨h₁, -, h₃, -, -, hD⟩ := isTateTerminal_IStar_zero.1 h
  
  have hdiscr : (Cubic.mk 1 (integralModel v.valuationSubring W).a₂
      (integralModel v.valuationSubring W).a₄ (integralModel v.valuationSubring W).a₆).discr =
      ϖ ^ 6 * (Cubic.mk 1 A₂ A₄ A₆).discr := by
    simp only [h₂, h₄, h₆, Cubic.discr]
    ring
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    exact hD (by simp [hdiscr])
  refine ⟨(Ideal.span_singleton_prime hϖ0).mp (hϖ ▸ (maximalIdeal.isMaximal _).isPrime), h₁, h₃,
    fun hd ↦ hD ?_⟩
  rw [hdiscr, pow_succ]
  exact mul_dvd_mul_left _ hd
omit [DecidableEq F] in
private theorem mem_maximalIdeal_of_isTateTerminal_IStar_zero {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar 0)) :
    (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring ∧
      (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring ∧
      (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring := by
  obtain ⟨-, -, h₃, h₄, h₆, -⟩ := isTateTerminal_IStar_zero.1 h
  exact ⟨(mem_maximalIdeal_iff_dvd hϖ).2 ((dvd_pow_self ϖ two_ne_zero).trans h₃),
    (mem_maximalIdeal_iff_dvd hϖ).2 ((dvd_pow_self ϖ two_ne_zero).trans h₄),
    (mem_maximalIdeal_iff_dvd hϖ).2 ((dvd_pow_self ϖ three_ne_zero).trans h₆)⟩
private theorem exists_yCoord_eq_and_dvd_cubic {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar 0))
    {A₂ A₄ A₆ : v.valuationSubring} (h₂ : (integralModel v.valuationSubring W).a₂ = ϖ * A₂)
    (h₄ : (integralModel v.valuationSubring W).a₄ = ϖ ^ 2 * A₄)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ 3 * A₆) {P : W.Point}
    (hP : P ∉ W.nonsingularReduction v) {X : v.valuationSubring}
    (hX : P.xCoord = ((ϖ * X : v.valuationSubring) : F)) :
    ∃ Y : v.valuationSubring, P.yCoord = ((ϖ ^ 2 * Y : v.valuationSubring) : F) ∧
      ϖ ∣ X ^ 3 + A₂ * X ^ 2 + A₄ * X + A₆ := by
  obtain ⟨hp, h₁, h₃, -⟩ :=
    prime_and_dvd_and_not_dvd_discr_of_isTateTerminal_IStar_zero v hϖ h h₂ h₄ h₆
  obtain ⟨m₃, m₄, m₆⟩ := mem_maximalIdeal_of_isTateTerminal_IStar_zero v hϖ h
  obtain ⟨x, y, hxy, rfl, -, -⟩ := exists_eq_some_of_notMem_nonsingularReduction v m₃ m₄ m₆ hP
  rw [Point.xCoord_some] at hX
  obtain rfl := Subtype.val_injective hX
  obtain ⟨⟨Y, rfl⟩, hX⟩ := (integralModel v.valuationSubring W).sq_dvd_and_dvd_cubic_of_equation hp
    h₁ h₂ h₃ h₄ h₆ ((equation_integralModel_iff v).2 hxy.left)
  exact ⟨Y, Point.yCoord_some hxy, hX⟩
theorem exists_xCoord_eq_of_isTateTerminal_IStar_zero
    {ϖ : v.valuationSubring} (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar 0))
    {A₂ A₄ A₆ : v.valuationSubring} (h₂ : (integralModel v.valuationSubring W).a₂ = ϖ * A₂)
    (h₄ : (integralModel v.valuationSubring W).a₄ = ϖ ^ 2 * A₄)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ 3 * A₆) {P : W.Point}
    (hP : P ∉ W.nonsingularReduction v) :
    ∃ X : v.valuationSubring, P.xCoord = ((ϖ * X : v.valuationSubring) : F) ∧
      residue _ X ^ 3 + residue _ A₂ * residue _ X ^ 2 + residue _ A₄ * residue _ X +
        residue _ A₆ = 0 := by
  obtain ⟨m₃, m₄, m₆⟩ := mem_maximalIdeal_of_isTateTerminal_IStar_zero v hϖ h
  obtain ⟨x, y, hxy, rfl, hx, -⟩ := exists_eq_some_of_notMem_nonsingularReduction v m₃ m₄ m₆ hP
  obtain ⟨X, rfl⟩ := (mem_maximalIdeal_iff_dvd hϖ).1 hx
  obtain ⟨-, -, hc⟩ := exists_yCoord_eq_and_dvd_cubic v hϖ h h₂ h₄ h₆ hP (Point.xCoord_some hxy)
  refine ⟨X, Point.xCoord_some hxy, ?_⟩
  simpa using (residue_eq_zero_iff _).2 ((mem_maximalIdeal_iff_dvd hϖ).2 hc)
private theorem exists_dvd_of_add_notMem_nonsingularReduction {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar 0))
    {A₂ A₄ A₆ : v.valuationSubring} (h₂ : (integralModel v.valuationSubring W).a₂ = ϖ * A₂)
    (h₄ : (integralModel v.valuationSubring W).a₄ = ϖ ^ 2 * A₄)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ 3 * A₆) {P Q : W.Point}
    (hP : P ∉ W.nonsingularReduction v) (hQ : Q ∉ W.nonsingularReduction v)
    (hPQ : P + Q ∉ W.nonsingularReduction v) {X₁ X₂ : v.valuationSubring}
    (hX₁ : P.xCoord = ((ϖ * X₁ : v.valuationSubring) : F))
    (hX₂ : Q.xCoord = ((ϖ * X₂ : v.valuationSubring) : F)) :
    ∃ X₃ : v.valuationSubring, ϖ ∣ X₁ + X₂ + X₃ + A₂ ∧
      ϖ ∣ X₁ * X₂ + X₁ * X₃ + X₂ * X₃ - A₄ ∧ ϖ ∣ X₁ * X₂ * X₃ + A₆ := by
  obtain ⟨hp, ⟨A₁, hA₁⟩, ⟨A₃, hA₃⟩, -⟩ :=
    prime_and_dvd_and_not_dvd_discr_of_isTateTerminal_IStar_zero v hϖ h h₂ h₄ h₆
  obtain ⟨m₃, m₄, m₆⟩ := mem_maximalIdeal_of_isTateTerminal_IStar_zero v hϖ h
  obtain ⟨Y₁, hY₁, -⟩ := exists_yCoord_eq_and_dvd_cubic v hϖ h h₂ h₄ h₆ hP hX₁
  obtain ⟨x₁, y₁, h₁, rfl, -, -⟩ := exists_eq_some_of_notMem_nonsingularReduction v m₃ m₄ m₆ hP
  obtain ⟨x₂, y₂, h₂', rfl, -, -⟩ := exists_eq_some_of_notMem_nonsingularReduction v m₃ m₄ m₆ hQ
  
  obtain ⟨x₃, y₃, ℓ, -, -, -, hx₃, -, hb, -, hc, -⟩ :=
    exists_chord_of_add_notMem_nonsingularReduction v m₃ m₄ m₆ hPQ
  obtain ⟨X₃, rfl⟩ := (mem_maximalIdeal_iff_dvd hϖ).1 hx₃
  rw [Point.xCoord_some] at hX₁ hX₂
  rw [Point.yCoord_some] at hY₁
  obtain rfl := Subtype.val_injective hX₁
  obtain rfl := Subtype.val_injective hX₂
  obtain rfl := Subtype.val_injective hY₁
  have hE := (equation_integralModel_iff v).2 h₁.left
  rw [equation_iff, hA₁, h₂, hA₃, h₄, h₆] at hE
  rw [hA₁, h₂] at hb
  rw [hA₁, hA₃, h₄] at hc
  
  obtain ⟨L, rfl⟩ : ϖ ∣ ℓ := by
    have hprod : ϖ ∣ ℓ * (ℓ + ϖ * A₁) := ⟨X₁ + X₂ + X₃ + A₂, by linear_combination hb⟩
    rcases hp.dvd_or_dvd hprod with hℓ | hℓ
    · exact hℓ
    · simpa using (dvd_add_left (dvd_mul_right ϖ A₁)).1 hℓ
  
  
  refine ⟨X₃, ⟨L ^ 2 + A₁ * L, ?_⟩,
    ⟨2 * X₁ * L ^ 2 + (A₁ * X₁ - 2 * Y₁ - A₃) * L - A₁ * Y₁, ?_⟩,
    ⟨X₁ ^ 2 * L ^ 2 - (2 * X₁ * Y₁ + A₃ * X₁) * L + Y₁ ^ 2 + A₃ * Y₁, ?_⟩⟩
  · apply mul_left_cancel₀ hp.ne_zero
    linear_combination -hb
  · apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
    linear_combination -hc
  · apply mul_left_cancel₀ (pow_ne_zero 3 hp.ne_zero)
    linear_combination -hE + ϖ ^ 2 * X₁ ^ 2 * hb - ϖ * X₁ * hc
private theorem add_notMem_nonsingularReduction_of_not_dvd_sub {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar 0))
    {A₂ A₄ A₆ : v.valuationSubring} (h₂ : (integralModel v.valuationSubring W).a₂ = ϖ * A₂)
    (h₄ : (integralModel v.valuationSubring W).a₄ = ϖ ^ 2 * A₄)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ 3 * A₆) {P Q : W.Point}
    (hP : P ∉ W.nonsingularReduction v) (hQ : Q ∉ W.nonsingularReduction v)
    {X₁ X₂ : v.valuationSubring} (hX₁ : P.xCoord = ((ϖ * X₁ : v.valuationSubring) : F))
    (hX₂ : Q.xCoord = ((ϖ * X₂ : v.valuationSubring) : F)) (hX : ¬ ϖ ∣ X₁ - X₂) :
    P + Q ∉ W.nonsingularReduction v := by
  obtain ⟨hp, ⟨A₁, hA₁⟩, ⟨A₃, hA₃⟩, -⟩ :=
    prime_and_dvd_and_not_dvd_discr_of_isTateTerminal_IStar_zero v hϖ h h₂ h₄ h₆
  obtain ⟨m₃, m₄, m₆⟩ := mem_maximalIdeal_of_isTateTerminal_IStar_zero v hϖ h
  obtain ⟨Y₁, hY₁, -⟩ := exists_yCoord_eq_and_dvd_cubic v hϖ h h₂ h₄ h₆ hP hX₁
  obtain ⟨Y₂, hY₂, -⟩ := exists_yCoord_eq_and_dvd_cubic v hϖ h h₂ h₄ h₆ hQ hX₂
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd (zero_mem _) hP
  rcases Q with _ | ⟨x₂, y₂, h₂'⟩
  · exact absurd (zero_mem _) hQ
  rw [Point.xCoord_some] at hX₁ hX₂
  rw [Point.yCoord_some] at hY₁ hY₂
  
  have hu : IsUnit (X₁ - X₂) :=
    notMem_maximalIdeal.1 fun hm ↦ hX ((mem_maximalIdeal_iff_dvd hϖ).1 hm)
  have hx : x₁ ≠ x₂ := fun he ↦ hu.ne_zero <| sub_eq_zero.2 <|
    mul_left_cancel₀ hp.ne_zero (Subtype.val_injective (hX₁ ▸ hX₂ ▸ he))
  have hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂) := fun hxy ↦ hx hxy.1
  have ha₁ : W.a₁ = ϖ * A₁ := by
    rw [← integralModel_a₁_eq v.valuationSubring W, hA₁]; simp
  have ha₂ : W.a₂ = ϖ * A₂ := by
    rw [← integralModel_a₂_eq v.valuationSubring W, h₂]; simp
  have ha₃ : W.a₃ = ϖ ^ 2 * A₃ := by
    rw [← integralModel_a₃_eq v.valuationSubring W, hA₃]; simp
  
  set L : v.valuationSubring := (Y₁ - Y₂) * ↑hu.unit⁻¹
  have hinv : ((↑hu.unit⁻¹ : v.valuationSubring) : F) * ((X₁ : F) - X₂) = 1 := by
    have h := congrArg (fun z : v.valuationSubring ↦ (z : F)) hu.val_inv_mul
    push_cast at h
    exact h
  have hℓ : W.slope x₁ x₂ y₁ y₂ = ((ϖ * L : v.valuationSubring) : F) := by
    rw [slope_of_X_ne hx, div_eq_iff (sub_ne_zero.2 hx), hX₁, hX₂, hY₁, hY₂]
    push_cast [L]
    linear_combination (-(ϖ : F) ^ 2 * ((Y₁ : F) - Y₂)) * hinv
  
  set X₃ : v.valuationSubring := (ϖ * L) ^ 2 + ϖ * A₁ * (ϖ * L) - ϖ * A₂ - ϖ * X₁ - ϖ * X₂
  set Y₃ : v.valuationSubring := -((ϖ * L) * (X₃ - ϖ * X₁) + ϖ ^ 2 * Y₁) - ϖ * A₁ * X₃ - ϖ ^ 2 * A₃
  have hX₃ : X₃ ∈ maximalIdeal v.valuationSubring :=
    (mem_maximalIdeal_iff_dvd hϖ).2 ⟨ϖ * L ^ 2 + ϖ * A₁ * L - A₂ - X₁ - X₂, by ring⟩
  have hY₃ : Y₃ ∈ maximalIdeal v.valuationSubring :=
    (mem_maximalIdeal_iff_dvd hϖ).2 ⟨-(L * (X₃ - ϖ * X₁) + ϖ * Y₁) - A₁ * X₃ - ϖ * A₃, by ring⟩
  rw [Point.add_some hxy]
  refine (some_notMem_nonsingularReduction_iff v m₃ m₄ m₆ _).2 ⟨?_, ?_⟩
  · convert (Valuation.mem_maximalIdeal_iff (v := v)).1 hX₃ using 2
    rw [addX, hℓ, ha₁, ha₂, hX₁, hX₂]
    simp only [X₃]
    push_cast
    ring
  · convert (Valuation.mem_maximalIdeal_iff (v := v)).1 hY₃ using 2
    rw [addY, negY, negAddY, addX, hℓ, ha₁, ha₂, ha₃, hX₁, hX₂, hY₁]
    simp only [Y₃, X₃]
    push_cast
    ring
theorem add_mem_nonsingularReduction_iff_of_isTateTerminal_IStar_zero {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar 0)) {P Q : W.Point}
    (hP : P ∉ W.nonsingularReduction v) (hQ : Q ∉ W.nonsingularReduction v)
    {X₁ X₂ : v.valuationSubring} (hX₁ : P.xCoord = ((ϖ * X₁ : v.valuationSubring) : F))
    (hX₂ : Q.xCoord = ((ϖ * X₂ : v.valuationSubring) : F)) :
    P + Q ∈ W.nonsingularReduction v ↔ residue _ X₁ = residue _ X₂ := by
  obtain ⟨-, ⟨A₂, h₂⟩, -, ⟨A₄, h₄⟩, ⟨A₆, h₆⟩, -⟩ := isTateTerminal_IStar_zero.1 h
  have hres : residue _ X₁ = residue _ X₂ ↔ ϖ ∣ X₁ - X₂ := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal_iff_dvd hϖ]
  rw [hres]
  constructor
  · intro hPQ
    by_contra hX
    exact add_notMem_nonsingularReduction_of_not_dvd_sub v hϖ h h₂ h₄ h₆ hP hQ hX₁ hX₂ hX hPQ
  · intro hX
    by_contra hPQ
    obtain ⟨X₃, hs₁, hs₂, hs₃⟩ :=
      exists_dvd_of_add_notMem_nonsingularReduction v hϖ h h₂ h₄ h₆ hP hQ hPQ hX₁ hX₂
    exact (prime_and_dvd_and_not_dvd_discr_of_isTateTerminal_IStar_zero v hϖ h h₂ h₄ h₆).2.2.2
      (TauCeti.Cubic.dvd_discr_of_dvd_sub hs₁ hs₂ hs₃ hX)
theorem exists_notMem_nonsingularReduction_of_isTateTerminal_IStar_zero
    [HenselianLocalRing v.valuationSubring] {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar 0))
    {A₂ A₄ A₆ : v.valuationSubring} (h₂ : (integralModel v.valuationSubring W).a₂ = ϖ * A₂)
    (h₄ : (integralModel v.valuationSubring W).a₄ = ϖ ^ 2 * A₄)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ 3 * A₆)
    {t : ResidueField v.valuationSubring}
    (ht : t ^ 3 + residue _ A₂ * t ^ 2 + residue _ A₄ * t + residue _ A₆ = 0) :
    ∃ P : W.Point, P ∉ W.nonsingularReduction v ∧ ∃ X : v.valuationSubring,
      P.xCoord = ((ϖ * X : v.valuationSubring) : F) ∧ residue _ X = t := by
  obtain ⟨hp, -, -, hD⟩ :=
    prime_and_dvd_and_not_dvd_discr_of_isTateTerminal_IStar_zero v hϖ h h₂ h₄ h₆
  obtain ⟨m₃, m₄, m₆⟩ := mem_maximalIdeal_of_isTateTerminal_IStar_zero v hϖ h
  
  have hsimple (z : v.valuationSubring) (hz : ϖ ∣ z ^ 3 + A₂ * z ^ 2 + A₄ * z + A₆) :
      IsUnit (3 * z ^ 2 + 2 * A₂ * z + A₄) :=
    notMem_maximalIdeal.1 fun hm ↦ hD (TauCeti.Cubic.dvd_discr hz
      (dvd_pow ((mem_maximalIdeal_iff_dvd hϖ).1 hm) two_ne_zero))
  
  set p : (v.valuationSubring)[X] := (Cubic.mk 1 A₂ A₄ A₆).toPoly
  have heval (z : v.valuationSubring) : p.eval z = z ^ 3 + A₂ * z ^ 2 + A₄ * z + A₆ := by
    simp [p, Cubic.toPoly]
  have hder (z : v.valuationSubring) : p.derivative.eval z = 3 * z ^ 2 + 2 * A₂ * z + A₄ := by
    simp [p, Cubic.toPoly]
    ring
  obtain ⟨t₀, rfl⟩ := residue_surjective t
  have ht₀ : ϖ ∣ t₀ ^ 3 + A₂ * t₀ ^ 2 + A₄ * t₀ + A₆ :=
    (mem_maximalIdeal_iff_dvd hϖ).1 ((residue_eq_zero_iff _).1 (by simpa using ht))
  obtain ⟨X, hX, hXt⟩ := HenselianLocalRing.is_henselian p Cubic.monic_of_a_eq_one' t₀
    ((mem_maximalIdeal_iff_dvd hϖ).2 (heval t₀ ▸ ht₀)) (hder t₀ ▸ hsimple t₀ ht₀)
  have hX0 : X ^ 3 + A₂ * X ^ 2 + A₄ * X + A₆ = 0 := heval X ▸ hX.eq_zero
  
  have hns : (integralModel v.valuationSubring W).toAffine.Nonsingular (ϖ * X) 0 := by
    rw [nonsingular_iff']
    refine ⟨by rw [equation_iff, h₂, h₄, h₆]; linear_combination -ϖ ^ 3 * hX0, Or.inl ?_⟩
    rw [h₂, h₄]
    have hne : 3 * X ^ 2 + 2 * A₂ * X + A₄ ≠ 0 := (hsimple X (hX0 ▸ dvd_zero ϖ)).ne_zero
    have hϖ2 : ϖ ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
    intro hzero
    apply hne
    exact (mul_eq_zero.1 (by linear_combination -hzero)).resolve_left hϖ2
  have hF : W.Nonsingular ((ϖ * X : v.valuationSubring) : F) ((0 : v.valuationSubring) : F) := by
    have := ((integralModel v.valuationSubring W).toAffine.map_nonsingular
      (IsFractionRing.injective _ F) _ _).mpr hns
    rwa [← baseChange_integralModel_eq v.valuationSubring W]
  exact ⟨.some _ _ hF, (some_notMem_nonsingularReduction_iff v m₃ m₄ m₆ hF).2
    ⟨v.map_lt_one_of_maximalIdeal_eq_span_of_dvd hϖ (dvd_mul_right ϖ X),
      v.map_lt_one_of_maximalIdeal_eq_span_of_dvd hϖ (dvd_zero ϖ)⟩, X,
    Point.xCoord_some hF, by rwa [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]⟩
theorem index_nonsingularReduction_eq_of_isTateTerminal_IStar_zero
    [HenselianLocalRing v.valuationSubring] {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar 0))
    {A₂ A₄ A₆ : v.valuationSubring} (h₂ : (integralModel v.valuationSubring W).a₂ = ϖ * A₂)
    (h₄ : (integralModel v.valuationSubring W).a₄ = ϖ ^ 2 * A₄)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ 3 * A₆) :
    (W.nonsingularReduction v).index = 1 + Nat.card {t : ResidueField v.valuationSubring |
      t ^ 3 + residue _ A₂ * t ^ 2 + residue _ A₄ * t + residue _ A₆ = 0} := by
  classical
  set S := {t : ResidueField v.valuationSubring |
    t ^ 3 + residue _ A₂ * t ^ 2 + residue _ A₄ * t + residue _ A₆ = 0}
  have hϖ0 : ϖ ≠ 0 :=
    (prime_and_dvd_and_not_dvd_discr_of_isTateTerminal_IStar_zero v hϖ h h₂ h₄ h₆).1.ne_zero
  
  choose X hX hroot using fun (P : W.Point) (hP : P ∉ W.nonsingularReduction v) ↦
    exists_xCoord_eq_of_isTateTerminal_IStar_zero v hϖ h h₂ h₄ h₆ hP
  let g (P : W.Point) : Option S :=
    if hP : P ∈ W.nonsingularReduction v then none else some ⟨residue _ (X P hP), hroot P hP⟩
  
  have key (P Q : W.Point) : g P = g Q ↔ -P + Q ∈ W.nonsingularReduction v := by
    by_cases hP : P ∈ W.nonsingularReduction v <;> by_cases hQ : Q ∈ W.nonsingularReduction v
    · simp only [g, hP, hQ, dite_true, true_iff]
      exact add_mem (neg_mem hP) hQ
    · simp only [g, hP, hQ, dite_true, dite_false, reduceCtorEq, false_iff]
      exact fun hPQ ↦ hQ (by simpa using add_mem hP hPQ)
    · simp only [g, hP, hQ, dite_true, dite_false, reduceCtorEq, false_iff]
      exact fun hPQ ↦ hP (by simpa using neg_mem (sub_mem hPQ hQ))
    · simp only [g, hP, hQ, dite_false, Option.some.injEq, Subtype.mk.injEq]
      rw [add_mem_nonsingularReduction_iff_of_isTateTerminal_IStar_zero v hϖ h
        ((neg_mem_iff (H := W.nonsingularReduction v)).not.2 hP) hQ
        (by rw [Point.xCoord_neg]; exact hX P hP) (hX Q hQ)]
  
  let ĝ : W.Point ⧸ W.nonsingularReduction v → Option S :=
    Quotient.lift g fun P Q hPQ ↦ (key P Q).2 (QuotientAddGroup.leftRel_apply.1 hPQ)
  have hĝ : Function.Bijective ĝ := by
    refine ⟨fun a b hab ↦ ?_, fun s ↦ ?_⟩
    · induction a using QuotientAddGroup.induction_on
      induction b using QuotientAddGroup.induction_on
      exact QuotientAddGroup.eq.2 ((key _ _).1 hab)
    · rcases s with _ | ⟨t, ht⟩
      · refine ⟨(0 : W.Point), ?_⟩
        simp only [ĝ, g, QuotientAddGroup.mk, Quotient.lift_mk, zero_mem, dite_true]
      · obtain ⟨P, hP, Y, hY, rfl⟩ :=
          exists_notMem_nonsingularReduction_of_isTateTerminal_IStar_zero v hϖ h h₂ h₄ h₆ ht
        refine ⟨P, ?_⟩
        simp only [ĝ, g, QuotientAddGroup.mk, Quotient.lift_mk, hP, dite_false, Option.some.injEq,
          Subtype.mk.injEq]
        exact congrArg _ (mul_left_cancel₀ hϖ0 (Subtype.val_injective ((hX P hP).symm.trans hY)))
  
  have : Finite S := by
    refine Set.Finite.to_subtype ((Polynomial.finite_setOfPred_isRoot
      (Cubic.ne_zero_of_a_ne_zero (P := Cubic.mk 1 (residue _ A₂) (residue _ A₄) (residue _ A₆))
        one_ne_zero)).subset fun t ht ↦ ?_)
    simpa [S, Cubic.toPoly] using ht
  rw [AddSubgroup.index_eq_card, Nat.card_congr (Equiv.ofBijective ĝ hĝ), Finite.card_option,
    add_comm]
end Affine
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Residue.Quadratic
section
section
open _root_.IsLocalRing Polynomial
open TauCeti.IsLocalRing (isUnit_iff_not_dvd isUnit_two_mul_add_of_isUnit_sq_add_four_mul
  mem_maximalIdeal_iff_dvd)
namespace WeierstrassCurve
theorem dvd_residueQuadratic_of_equation {R : Type*} [CommRing R] [IsDomain R]
    (W : WeierstrassCurve R) {ϖ A₃ A₄ A₆ s : R} (hϖ : ϖ ≠ 0) (h₃ : W.a₃ = ϖ * A₃)
    (h₄ : W.a₄ = ϖ * A₄) (h₆ : W.a₆ = ϖ ^ 2 * A₆) (hs₁ : ϖ ∣ 2 * s + W.a₁)
    (hs₂ : ϖ ∣ s ^ 2 + W.a₁ * s - W.a₂) (hs₄ : ϖ ∣ A₄ - s * A₃) {X Y : R}
    (h : W.toAffine.Equation (ϖ * X) (ϖ * Y)) :
    ϖ ∣ (Y - s * X) ^ 2 + A₃ * (Y - s * X) - A₆ := by
  rw [Affine.equation_iff, h₃, h₄, h₆] at h
  
  have hG : Y ^ 2 + W.a₁ * X * Y + A₃ * Y - ϖ * X ^ 3 - W.a₂ * X ^ 2 - A₄ * X - A₆ = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 hϖ)
    linear_combination h
  obtain ⟨c₁, hc₁⟩ := hs₁
  obtain ⟨c₂, hc₂⟩ := hs₂
  obtain ⟨c₄, hc₄⟩ := hs₄
  exact ⟨X ^ 3 - c₁ * X * Y + (s * c₁ - c₂) * X ^ 2 + c₄ * X, by
    linear_combination hG - X * Y * hc₁ + s * X ^ 2 * hc₁ - X ^ 2 * hc₂ + X * hc₄⟩
namespace Affine
variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
  {W : Affine F} [IsIntegral v.valuationSubring W]
private theorem coe_ofNat (n : ℕ) [n.AtLeastTwo] :
    ((ofNat(n) : v.valuationSubring) : F) = ofNat(n) := by
  simpa using map_ofNat (algebraMap v.valuationSubring F) n
private theorem isTateTerminal_IV_data {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .IV)
    {A₃ A₄ A₆ : v.valuationSubring} (h₃ : (integralModel v.valuationSubring W).a₃ = ϖ * A₃)
    (h₄ : (integralModel v.valuationSubring W).a₄ = ϖ * A₄)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ 2 * A₆) :
    (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring ∧
      (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring ∧
      (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring ∧
      Prime ϖ ∧ IsUnit (A₃ ^ 2 + 4 * A₆) ∧ ∃ s : v.valuationSubring,
      ϖ ∣ 2 * s + (integralModel v.valuationSubring W).a₁ ∧
      ϖ ∣ s ^ 2 + (integralModel v.valuationSubring W).a₁ * s -
        (integralModel v.valuationSubring W).a₂ ∧ ϖ ∣ A₄ - s * A₃ := by
  set Wo := integralModel (v.valuationSubring) W
  obtain ⟨⟨d, hd⟩, -, -, -, ⟨c, hc⟩, hb₆⟩ := isTateTerminal_IV.1 h
  rw [b₂] at hd
  have hϖ0 : ϖ ≠ 0 := h.ne_zero (by simp)
  have hp : Prime ϖ :=
    (Ideal.span_singleton_prime hϖ0).mp (hϖ ▸ (maximalIdeal.isMaximal (v.valuationSubring)).isPrime)
  
  have hD : IsUnit (A₃ ^ 2 + 4 * A₆) := by
    rw [isUnit_iff_not_dvd hϖ]
    rintro ⟨e, he⟩
    exact hb₆ ⟨e, by rw [b₆, h₃, h₆]; linear_combination ϖ ^ 2 * he⟩
  
  have hE : ϖ ∣ Wo.a₁ * A₃ * A₄ - Wo.a₂ * A₃ ^ 2 + A₄ ^ 2 := by
    rw [b₈, h₃, h₄, h₆] at hc
    refine (mul_dvd_mul_iff_left (pow_ne_zero 2 hϖ0)).mp ⟨d * A₆ - c, ?_⟩
    linear_combination ϖ ^ 2 * A₆ * hd - hc
  
  obtain ⟨s, hs₂⟩ : ∃ s : (v.valuationSubring), ϖ ∣ s ^ 2 + Wo.a₁ * s - Wo.a₂ := by
    by_cases hA₃ : IsUnit A₃
    · 
      obtain ⟨i, hi⟩ := hA₃.exists_right_inv
      obtain ⟨e, he⟩ := hE
      exact ⟨A₄ * i, e * i ^ 2, by
        linear_combination i ^ 2 * he - (Wo.a₁ * A₄ * i - Wo.a₂ * (1 + A₃ * i)) * hi⟩
    · 
      rw [isUnit_iff_not_dvd hϖ, not_not] at hA₃
      have h4 : IsUnit (2 * (2 * A₆)) := by
        rw [isUnit_iff_not_dvd hϖ] at hD ⊢
        exact fun h4 ↦ hD (by
          rw [show A₃ ^ 2 + 4 * A₆ = A₃ * A₃ + 2 * (2 * A₆) by ring]
          exact dvd_add (hA₃.mul_right A₃) h4)
      obtain ⟨i, hi⟩ := (isUnit_of_mul_isUnit_left h4).exists_right_inv
      exact ⟨-Wo.a₁ * i, -d * i ^ 2, by
        linear_combination -(i ^ 2) * hd + (Wo.a₁ ^ 2 * i + Wo.a₂ * (2 * i + 1)) * hi⟩
  
  have hs₁ : ϖ ∣ 2 * s + Wo.a₁ := hp.dvd_of_dvd_pow (n := 2) <| by
    obtain ⟨e, he⟩ := hs₂
    exact ⟨4 * e + d, by linear_combination 4 * he + hd⟩
  refine ⟨(mem_maximalIdeal_iff_dvd hϖ).2 ⟨A₃, h₃⟩, (mem_maximalIdeal_iff_dvd hϖ).2 ⟨A₄, h₄⟩,
    (mem_maximalIdeal_iff_dvd hϖ).2 ⟨ϖ * A₆, by rw [h₆]; ring⟩, hp, hD, s, hs₁, hs₂,
    hp.dvd_of_dvd_pow (n := 2) ?_⟩
  
  obtain ⟨e₁, he₁⟩ := hs₁
  obtain ⟨e₂, he₂⟩ := hs₂
  obtain ⟨e, he⟩ := hE
  exact ⟨e - e₁ * A₃ * A₄ + (s * e₁ - e₂) * A₃ ^ 2, by
    linear_combination he - A₃ * A₄ * he₁ + s * A₃ ^ 2 * he₁ - A₃ ^ 2 * he₂⟩
variable [DecidableEq F]
private theorem exists_eq_some_of_notMem {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h₃ : (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring)
    (h₄ : (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring)
    (h₆ : (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring)
    {P : W.Point} (hP : P ∉ W.nonsingularReduction v) :
    ∃ (X Y : v.valuationSubring)
      (h : W.Nonsingular ((ϖ * X : v.valuationSubring) : F) ((ϖ * Y : v.valuationSubring) : F)),
      P = .some _ _ h := by
  obtain ⟨x, y, hxy, rfl, hx, hy⟩ := exists_eq_some_of_notMem_nonsingularReduction v h₃ h₄ h₆ hP
  obtain ⟨X, rfl⟩ := (mem_maximalIdeal_iff_dvd hϖ).1 hx
  obtain ⟨Y, rfl⟩ := (mem_maximalIdeal_iff_dvd hϖ).1 hy
  exact ⟨X, Y, hxy, rfl⟩
private theorem dvd_sub_of_add_notMem {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ}) (hp : Prime ϖ)
    (h₃ : (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring)
    (h₄ : (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring)
    (h₆ : (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring)
    {s : v.valuationSubring} (hs₁ : ϖ ∣ 2 * s + (integralModel v.valuationSubring W).a₁)
    (hs₂ : ϖ ∣ s ^ 2 + (integralModel v.valuationSubring W).a₁ * s -
      (integralModel v.valuationSubring W).a₂)
    {X₁ Y₁ X₂ Y₂ : v.valuationSubring}
    (h₁ : W.Nonsingular ((ϖ * X₁ : v.valuationSubring) : F) ((ϖ * Y₁ : v.valuationSubring) : F))
    (h₂ : W.Nonsingular ((ϖ * X₂ : v.valuationSubring) : F) ((ϖ * Y₂ : v.valuationSubring) : F))
    (h : Point.some _ _ h₁ + Point.some _ _ h₂ ∉ W.nonsingularReduction v) :
    ϖ ∣ (Y₁ - s * X₁) - (Y₂ - s * X₂) := by
  by_cases hX : X₁ = X₂
  · 
    subst hX
    obtain hY | hY := Y_eq_of_X_eq h₁.1 h₂.1 rfl
    · rw [mul_left_cancel₀ hp.ne_zero (Subtype.val_injective hY), sub_self]
      exact dvd_zero ϖ
    · exact absurd (by rw [Point.add_of_Y_eq rfl hY]; exact zero_mem _) h
  have hx : ((ϖ * X₁ : (v.valuationSubring)) : F) ≠ ((ϖ * X₂ : (v.valuationSubring)) : F) :=
    fun he ↦ hX (mul_left_cancel₀ hp.ne_zero (Subtype.val_injective he))
  
  have hns {X Y : (v.valuationSubring)} (hXY : W.Nonsingular ((ϖ * X : (v.valuationSubring)) : F) ((ϖ * Y : (v.valuationSubring)) : F)) :
      Point.some _ _ hXY ∉ W.nonsingularReduction v :=
    (some_coe_notMem_nonsingularReduction_iff v h₃ h₄ h₆ hXY).2
      ⟨(mem_maximalIdeal_iff_dvd hϖ).2 (dvd_mul_right ϖ X),
        (mem_maximalIdeal_iff_dvd hϖ).2 (dvd_mul_right ϖ Y)⟩
  obtain ⟨L, -, hℓ, -, hm, -⟩ :=
    exists_slope_of_notMem_nonsingularReduction v h₃ h₄ h₆ (hns h₁) (hns h₂) h
  
  have hslope : L * (X₁ - X₂) = Y₁ - Y₂ := by
    have hℓ' : (L : F) * (((ϖ * X₁ : (v.valuationSubring)) : F) - ((ϖ * X₂ : (v.valuationSubring)) : F)) =
        ((ϖ * Y₁ : (v.valuationSubring)) : F) - ((ϖ * Y₂ : (v.valuationSubring)) : F) := by
      rw [hℓ, slope_of_X_ne hx]
      exact div_mul_cancel₀ _ (sub_ne_zero.2 hx)
    refine mul_left_cancel₀ hp.ne_zero (Subtype.val_injective ?_)
    push_cast at hℓ' ⊢
    linear_combination hℓ'
  
  have hL : ϖ ∣ L - s := hp.dvd_of_dvd_pow (n := 2) <| by
    obtain ⟨c₁, hc₁⟩ := hs₁
    obtain ⟨c₂, hc₂⟩ := hs₂
    obtain ⟨c, hc⟩ := (mem_maximalIdeal_iff_dvd hϖ).1 hm
    exact ⟨c - c₂ - c₁ * (L - s), by linear_combination hc - hc₂ - (L - s) * hc₁⟩
  rw [show Y₁ - s * X₁ - (Y₂ - s * X₂) = (L - s) * (X₁ - X₂) by linear_combination -hslope]
  exact hL.mul_right _
private theorem exists_slope_self_eq {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ}) (hp : Prime ϖ)
    {A₃ A₄ A₆ : v.valuationSubring} (h₃ : (integralModel v.valuationSubring W).a₃ = ϖ * A₃)
    (h₄ : (integralModel v.valuationSubring W).a₄ = ϖ * A₄)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ 2 * A₆) (hD : IsUnit (A₃ ^ 2 + 4 * A₆))
    {s : v.valuationSubring} (hs₁ : ϖ ∣ 2 * s + (integralModel v.valuationSubring W).a₁)
    (hs₂ : ϖ ∣ s ^ 2 + (integralModel v.valuationSubring W).a₁ * s -
      (integralModel v.valuationSubring W).a₂) (hs₄ : ϖ ∣ A₄ - s * A₃)
    {X Y : v.valuationSubring}
    (h : W.Nonsingular ((ϖ * X : v.valuationSubring) : F) ((ϖ * Y : v.valuationSubring) : F)) :
    ((ϖ * Y : (v.valuationSubring)) : F) ≠ W.negY ((ϖ * X : (v.valuationSubring)) : F) ((ϖ * Y : (v.valuationSubring)) : F) ∧ ∃ L : (v.valuationSubring),
      W.slope ((ϖ * X : (v.valuationSubring)) : F) ((ϖ * X : (v.valuationSubring)) : F) ((ϖ * Y : (v.valuationSubring)) : F) ((ϖ * Y : (v.valuationSubring)) : F) = L ∧
        ϖ ∣ L - s := by
  
  have hq := (integralModel (v.valuationSubring) W).dvd_residueQuadratic_of_equation hp.ne_zero h₃ h₄ h₆ hs₁ hs₂ hs₄
    ((equation_integralModel_iff v).2 h.1)
  set u := 2 * Y + (integralModel (v.valuationSubring) W).a₁ * X + A₃ with hu_def
  have hu : IsUnit u := by
    have ht :=
      isUnit_two_mul_add_of_isUnit_sq_add_four_mul hD ((mem_maximalIdeal_iff_dvd hϖ).2 hq)
    rw [← residue_ne_zero_iff_isUnit] at ht ⊢
    have hs : (2 * s + (integralModel (v.valuationSubring) W).a₁) * X ∈ maximalIdeal (v.valuationSubring) :=
      (mem_maximalIdeal_iff_dvd hϖ).2 (hs₁.mul_right X)
    rwa [show u = 2 * (Y - s * X) + A₃ + (2 * s + (integralModel (v.valuationSubring) W).a₁) * X by
      rw [hu_def]; ring, map_add, (residue_eq_zero_iff _).2 hs, add_zero]
  
  have hden : ((ϖ * Y : (v.valuationSubring)) : F) - W.negY ((ϖ * X : (v.valuationSubring)) : F) ((ϖ * Y : (v.valuationSubring)) : F) =
      ((ϖ * u : (v.valuationSubring)) : F) := by
    rw [negY, ← coe_integralModel_a₁ v, ← coe_integralModel_a₃ v, h₃, hu_def]
    push_cast [coe_ofNat v]
    ring
  have hy : ((ϖ * Y : (v.valuationSubring)) : F) ≠ W.negY ((ϖ * X : (v.valuationSubring)) : F) ((ϖ * Y : (v.valuationSubring)) : F) := fun he ↦
    mul_ne_zero hp.ne_zero hu.ne_zero
      (Subtype.val_injective (by rw [← hden, ← he, sub_self, ZeroMemClass.coe_zero]))
  
  obtain ⟨i, hi⟩ := hu.exists_right_inv
  refine ⟨hy, (3 * ϖ * X ^ 2 + 2 * (integralModel (v.valuationSubring) W).a₂ * X + A₄ - (integralModel (v.valuationSubring) W).a₁ * Y) *
    i, ?_, ?_⟩
  · have hi' : (u : F) * (i : F) = 1 := by exact_mod_cast congrArg ((↑) : (v.valuationSubring) → F) hi
    rw [slope_of_Y_ne rfl hy, hden,
      div_eq_iff (by exact_mod_cast mul_ne_zero hp.ne_zero hu.ne_zero), ← coe_integralModel_a₁ v,
      ← coe_integralModel_a₂ v, ← coe_integralModel_a₄ v, h₄]
    push_cast [coe_ofNat v]
    linear_combination (-(ϖ : F) * (3 * ϖ * X ^ 2 + 2 * (integralModel (v.valuationSubring) W).a₂ * X + A₄ -
      (integralModel (v.valuationSubring) W).a₁ * Y)) * hi'
  · obtain ⟨c₁, hc₁⟩ := hs₁
    obtain ⟨c₂, hc₂⟩ := hs₂
    obtain ⟨c₄, hc₄⟩ := hs₄
    exact ⟨(3 * X ^ 2 + (s * c₁ - 2 * c₂) * X + c₄ - c₁ * Y) * i, by
      linear_combination s * hi + i * (s * X * hc₁ - 2 * X * hc₂ + hc₄ - Y * hc₁)⟩
private theorem add_self_notMem {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ}) (hp : Prime ϖ)
    (hm₃ : (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring)
    (hm₄ : (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring)
    (hm₆ : (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring)
    {A₃ A₄ A₆ : v.valuationSubring} (h₃ : (integralModel v.valuationSubring W).a₃ = ϖ * A₃)
    (h₄ : (integralModel v.valuationSubring W).a₄ = ϖ * A₄)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ 2 * A₆) (hD : IsUnit (A₃ ^ 2 + 4 * A₆))
    {s : v.valuationSubring} (hs₁ : ϖ ∣ 2 * s + (integralModel v.valuationSubring W).a₁)
    (hs₂ : ϖ ∣ s ^ 2 + (integralModel v.valuationSubring W).a₁ * s -
      (integralModel v.valuationSubring W).a₂) (hs₄ : ϖ ∣ A₄ - s * A₃)
    {X Y : v.valuationSubring}
    (h : W.Nonsingular ((ϖ * X : v.valuationSubring) : F) ((ϖ * Y : v.valuationSubring) : F)) :
    Point.some _ _ h + Point.some _ _ h ∉ W.nonsingularReduction v := by
  obtain ⟨hy, L, hℓ, ⟨e, he⟩⟩ :=
    exists_slope_self_eq v hϖ hp h₃ h₄ h₆ hD hs₁ hs₂ hs₄ h
  rw [Point.add_self_of_Y_ne hy, some_notMem_nonsingularReduction_iff v hm₃ hm₄ hm₆, hℓ]
  
  set X₃ := L ^ 2 + (integralModel (v.valuationSubring) W).a₁ * L - (integralModel (v.valuationSubring) W).a₂ - ϖ * X - ϖ * X with hX₃_def
  have hX₃ : ϖ ∣ X₃ := by
    obtain ⟨c₁, hc₁⟩ := hs₁
    obtain ⟨c₂, hc₂⟩ := hs₂
    exact ⟨ϖ * e ^ 2 + c₁ * L - s * c₁ + c₂ - 2 * X, by
      linear_combination (L - s + ϖ * e) * he + L * hc₁ - s * hc₁ + hc₂⟩
  have hx₃ : W.addX ((ϖ * X : (v.valuationSubring)) : F) ((ϖ * X : (v.valuationSubring)) : F) (L : F) = ((X₃ : (v.valuationSubring)) : F) := by
    rw [addX, ← coe_integralModel_a₁ v, ← coe_integralModel_a₂ v, hX₃_def]
    push_cast
    ring
  have hy₃ : W.addY ((ϖ * X : (v.valuationSubring)) : F) ((ϖ * X : (v.valuationSubring)) : F) ((ϖ * Y : (v.valuationSubring)) : F) (L : F) =
      ((-(L * (X₃ - ϖ * X) + ϖ * Y) - (integralModel (v.valuationSubring) W).a₁ * X₃ - ϖ * A₃ : (v.valuationSubring)) : F) := by
    rw [addY, negAddY, hx₃, negY, ← coe_integralModel_a₁ v, ← coe_integralModel_a₃ v, h₃]
    push_cast
    ring
  rw [hx₃, hy₃, ← Valuation.mem_maximalIdeal_iff, ← Valuation.mem_maximalIdeal_iff,
    mem_maximalIdeal_iff_dvd hϖ, mem_maximalIdeal_iff_dvd hϖ]
  refine ⟨hX₃, ?_⟩
  obtain ⟨c, hc⟩ := hX₃
  exact ⟨-(L * (c - X) + Y) - (integralModel (v.valuationSubring) W).a₁ * c - A₃, by rw [hc]; ring⟩
private theorem two_nsmul_notMem_and_cosets_of_isTateTerminal_IV {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .IV) {P : W.Point}
    (hP : P ∉ W.nonsingularReduction v) :
    2 • P ∉ W.nonsingularReduction v ∧ ∀ Q : W.Point, Q ∈ W.nonsingularReduction v ∨
      -P + Q ∈ W.nonsingularReduction v ∨ P + Q ∈ W.nonsingularReduction v := by
  obtain ⟨-, ⟨A₃, h₃⟩, ⟨A₄, h₄⟩, ⟨A₆, h₆⟩, -, -⟩ := isTateTerminal_IV.1 h
  obtain ⟨hm₃, hm₄, hm₆, hp, hD, s, hs₁, hs₂, hs₄⟩ := isTateTerminal_IV_data v hϖ h h₃ h₄ h₆
  
  have hroot {X Y : (v.valuationSubring)} (hXY : W.Nonsingular ((ϖ * X : (v.valuationSubring)) : F) ((ϖ * Y : (v.valuationSubring)) : F)) :
      ϖ ∣ (Y - s * X) ^ 2 + A₃ * (Y - s * X) - A₆ :=
    (integralModel (v.valuationSubring) W).dvd_residueQuadratic_of_equation hp.ne_zero h₃ h₄ h₆ hs₁ hs₂ hs₄
      ((equation_integralModel_iff v).2 hXY.1)
  obtain ⟨X₀, Y₀, h₀, rfl⟩ := exists_eq_some_of_notMem v hϖ hm₃ hm₄ hm₆ hP
  have hne (hd : ϖ ∣ 2 * (Y₀ - s * X₀) + A₃) : False :=
    hp.not_isUnit (isUnit_of_dvd_unit hd (isUnit_two_mul_add_of_isUnit_sq_add_four_mul hD
      ((mem_maximalIdeal_iff_dvd hϖ).2 (hroot h₀))))
  
  set Y₀' := -Y₀ - (integralModel (v.valuationSubring) W).a₁ * X₀ - A₃ with hY₀'
  have hnegY : W.negY ((ϖ * X₀ : (v.valuationSubring)) : F) ((ϖ * Y₀ : (v.valuationSubring)) : F) = ((ϖ * Y₀' : (v.valuationSubring)) : F) := by
    rw [negY, ← coe_integralModel_a₁ v, ← coe_integralModel_a₃ v, h₃, hY₀']
    push_cast
    ring
  have h₀' : W.Nonsingular ((ϖ * X₀ : (v.valuationSubring)) : F) ((ϖ * Y₀' : (v.valuationSubring)) : F) :=
    hnegY ▸ (nonsingular_neg ..).2 h₀
  have hneg : -Point.some _ _ h₀ = Point.some _ _ h₀' := by
    rw [Point.neg_some, Point.some.injEq]
    exact ⟨rfl, hnegY⟩
  refine ⟨by rw [two_nsmul]; exact add_self_notMem v hϖ hp hm₃ hm₄ hm₆ h₃ h₄ h₆ hD hs₁ hs₂ hs₄ h₀,
    fun Q ↦ ?_⟩
  
  by_cases hQ : Q ∈ W.nonsingularReduction v
  · exact .inl hQ
  obtain ⟨X, Y, hXY, rfl⟩ := exists_eq_some_of_notMem v hϖ hm₃ hm₄ hm₆ hQ
  have hprod : ϖ ∣ ((Y - s * X) - (Y₀ - s * X₀)) * ((Y - s * X) + (Y₀ - s * X₀) + A₃) := by
    convert dvd_sub (hroot hXY) (hroot h₀) using 1
    ring
  obtain ⟨c₁, hc₁⟩ := hs₁
  rcases hp.dvd_or_dvd hprod with ⟨e, he⟩ | ⟨e, he⟩
  · refine .inr (.inl (Classical.byContradiction fun hn ↦ hne ?_))
    rw [hneg, add_comm] at hn
    obtain ⟨e', he'⟩ := dvd_sub_of_add_notMem v hϖ hp hm₃ hm₄ hm₆ ⟨c₁, hc₁⟩ hs₂ hXY h₀' hn
    rw [hY₀'] at he'
    exact ⟨e' - e - c₁ * X₀, by linear_combination he' - he - X₀ * hc₁⟩
  · refine .inr (.inr (Classical.byContradiction fun hn ↦ hne ?_))
    rw [add_comm] at hn
    obtain ⟨e', he'⟩ := dvd_sub_of_add_notMem v hϖ hp hm₃ hm₄ hm₆ ⟨c₁, hc₁⟩ hs₂ hXY h₀ hn
    exact ⟨e - e', by linear_combination he - he'⟩
theorem index_nonsingularReduction_eq_three_of_isTateTerminal_IV_of_notMem
    {ϖ : v.valuationSubring} (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .IV) {P : W.Point}
    (hP : P ∉ W.nonsingularReduction v) :
    (W.nonsingularReduction v).index = 3 := by
  obtain ⟨hdbl, hcos⟩ := two_nsmul_notMem_and_cosets_of_isTateTerminal_IV v hϖ h hP
  exact AddSubgroup.index_eq_three_of_two_nsmul_notMem hdbl hcos
theorem index_nonsingularReduction_dvd_three_of_isTateTerminal_IV {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .IV) :
    (W.nonsingularReduction v).index ∣ 3 := by
  by_cases hall : ∀ P, P ∈ W.nonsingularReduction v
  · rw [(AddSubgroup.eq_top_iff' _).2 hall, AddSubgroup.index_top]
    exact one_dvd 3
  · obtain ⟨P, hP⟩ := not_forall.1 hall
    rw [index_nonsingularReduction_eq_three_of_isTateTerminal_IV_of_notMem v hϖ h hP]
end Affine
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms
section
namespace WeierstrassCurve
variable {R S : Type*} [CommRing R] [CommRing S] (W : WeierstrassCurve R)
section ShortNF
variable (C : VariableChange R) [W.IsShortNF] [(C • W).IsShortNF]
include W
end ShortNF
theorem Affine.equation_iff_mul (W : Affine R) {α β : R} (h₁ : W.a₁ = -(α + β))
    (h₂ : W.a₂ = -(α * β)) (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 0) (x y : R) :
    W.Equation x y ↔ (y - α * x) * (y - β * x) = x ^ 3 + W.a₆ := by
  rw [equation_iff, h₁, h₂, h₃, h₄]
  constructor <;> intro h <;> linear_combination h
end WeierstrassCurve
namespace TauCeti
open WeierstrassCurve
variable {k : Type*} [Field k] [Invertible (2 : k)]
end TauCeti
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.SplitReduction
section
section
open _root_.IsLocalRing Polynomial
namespace WeierstrassCurve.Affine
section Line
variable {R : Type*} [CommRing R] {A B ν x₁ x₂ x₃ : R}
private theorem line_mul_add_mul (he₁ : x₁ + x₂ + x₃ = A * B)
    (he₂ : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = -(A + B) * ν) :
    A * (B * x₁ + ν) + B * (A * x₂ + ν) = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 := by
  linear_combination -(x₁ + x₂) * he₁ + he₂
private theorem line_mul_mul (he₁ : x₁ + x₂ + x₃ = A * B)
    (he₂ : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = -(A + B) * ν) :
    (B * x₂ + ν) * (B * x₃ + ν) = (B * x₁ + ν) ^ 2 - 3 * B * x₁ * (B * x₁ + ν) +
      3 * B ^ 2 * x₁ * x₁ - B ^ 3 * (A * x₁ + ν) := by
  linear_combination B ^ 2 * he₂ + (B * ν - B ^ 2 * x₁) * he₁
end Line
section Valuation
variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
private theorem valuation_le_of_mul_eq {A B x u w : F} (hAB : v (A - B) = 1)
    (h : (A - B) * x = u - w) {g : Γ₀} (hu : v u ≤ g) (hw : v w ≤ g) : v x ≤ g := by
  have := congrArg v h
  rw [map_mul, hAB, one_mul] at this
  rw [this]
  exact v.map_sub_le hu hw
private theorem one_le_valuation_of_valuation_eq {A B ν x₁ x₂ x₃ : F} (hAB : v (A - B) = 1)
    (he₁ : x₁ + x₂ + x₃ = A * B) (he₂ : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = -(A + B) * ν)
    (hu₁ : v (A * x₁ + ν) < 1) (hu₁0 : A * x₁ + ν ≠ 0)
    (hw₁ : v (B * x₁ + ν) ≤ v (A * x₁ + ν)) (hw₂ : v (B * x₂ + ν) = v (A * x₁ + ν))
    (hu₂ : v (A * x₂ + ν) ≤ v (B * x₂ + ν)) : 1 ≤ v (A * x₃ + ν) := by
  set κ := v (A * x₁ + ν)
  have hκ0 : κ ≠ 0 := (map_ne_zero v).2 hu₁0
  have hx₁ : v x₁ ≤ κ := valuation_le_of_mul_eq v hAB (by ring) le_rfl hw₁
  have hx₂ : v x₂ ≤ κ := valuation_le_of_mul_eq v hAB (by ring) (hu₂.trans hw₂.le) hw₂.le
  
  set X := x₂ ^ 2 + x₂ * x₁ + x₁ ^ 2
  have hκκ : κ * κ < κ := by simpa using mul_lt_mul_of_pos_left hu₁ hκ0.pos
  have hXκ : v X < κ := by
    refine lt_of_le_of_lt (v.map_add_le (v.map_add_le ?_ ?_) ?_) hκκ
    · rw [map_pow, sq]; exact mul_le_mul' hx₂ hx₂
    · rw [map_mul]; exact mul_le_mul' hx₂ hx₁
    · rw [map_pow, sq]; exact mul_le_mul' hx₁ hx₁
  
  have hV : A * (B * x₂ + ν) + B * (A * x₁ + ν) = X :=
    line_mul_add_mul (x₃ := x₃) (by linear_combination he₁) (by linear_combination he₂)
  set D := B * x₂ + ν + (A * x₁ + ν)
  have hvAD : v (A * D) = κ := by
    have hAD : A * D = (A - B) * (A * x₁ + ν) + X := by linear_combination hV
    rw [hAD, v.map_add_eq_of_lt_left] <;> rw [map_mul, hAB, one_mul]
    exact hXκ
  have hvBD : v (B * D) = κ := by
    have hBD : B * D = -((A - B) * (B * x₂ + ν)) + X := by linear_combination hV
    rw [hBD, v.map_add_eq_of_lt_left] <;> rw [v.map_neg, map_mul, hAB, one_mul, hw₂]
    exact hXκ
  have hD0 : v D ≠ 0 := fun h ↦ hκ0 (by rw [← hvAD, map_mul, h, mul_zero])
  have hDκ : v D ≤ κ := v.map_add_le hw₂.le le_rfl
  have hAB' : v B = v A := (mul_left_inj' hD0).1 (by rw [← map_mul, ← map_mul, hvAD, hvBD])
  obtain ⟨σ, hσ⟩ : ∃ σ, v A = σ := ⟨_, rfl⟩
  rw [hσ] at hAB'
  have hσ1 : 1 ≤ σ := by
    by_contra h
    have h' : σ * v D < 1 * v D := mul_lt_mul_of_pos_right (not_le.1 h) hD0.pos
    rw [one_mul, ← hσ, ← map_mul, hvAD] at h'
    exact not_le.2 h' hDκ
  
  have hν : v ν ≤ σ * κ :=
    valuation_le_of_mul_eq v hAB (u := A * (B * x₁ + ν)) (w := B * (A * x₁ + ν)) (by ring)
      (by rw [map_mul, hσ]; exact mul_le_mul' le_rfl hw₁) (by rw [map_mul, hAB'])
  
  have hu₃ : A * x₃ + ν = A ^ 2 * B + (ν + ν + ν - (A * x₁ + ν) - (A * x₂ + ν)) := by
    linear_combination A * he₁
  have hσ3 : v (A ^ 2 * B) = σ ^ 3 := by rw [map_mul, map_pow, hσ, hAB', ← pow_succ]
  have hσκ : σ * κ < σ ^ 3 := by
    have h := mul_lt_mul_of_pos_left (lt_of_lt_of_le hu₁ (one_le_pow₀ (n := 2) hσ1))
      (lt_of_lt_of_le one_pos hσ1)
    rwa [← pow_succ'] at h
  have hκσ : κ ≤ σ * κ := le_mul_of_one_le_left zero_le hσ1
  have hrest : v (ν + ν + ν - (A * x₁ + ν) - (A * x₂ + ν)) < σ ^ 3 := by
    refine lt_of_le_of_lt (v.map_sub_le (v.map_sub_le ?_ hκσ) ?_) hσκ
    · exact v.map_add_le (v.map_add_le hν hν) hν
    · exact (hu₂.trans hw₂.le).trans hκσ
  rw [hu₃, v.map_add_eq_of_lt_left (by rwa [hσ3]), hσ3]
  exact one_le_pow₀ hσ1
private theorem mul_add_eq {A B ν x₁ x₂ x₃ : F} (he₁ : x₁ + x₂ + x₃ = A * B)
    (he₂ : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = -(A + B) * ν) :
    A * (B * x₁ + ν + (A * x₂ + ν)) = x₂ ^ 2 + (x₁ ^ 2 + x₁ * x₂ + (A - B) * (A * x₂ + ν)) ∧
      B * (B * x₁ + ν + (A * x₂ + ν)) = x₂ ^ 2 + (x₁ ^ 2 + x₁ * x₂ - (A - B) * (B * x₁ + ν)) := by
  have hV := line_mul_add_mul (A := A) (B := B) (ν := ν) he₁ he₂
  exact ⟨by linear_combination hV, by linear_combination hV⟩
private theorem valuation_eq_one_of_le_one {a₆ A B ν x₁ x₂ x₃ : F}
    (hAB : v (A - B) = 1) (ha₆ : v a₆ < 1)
    (he₁ : x₁ + x₂ + x₃ = A * B) (he₂ : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = -(A + B) * ν)
    (hc₂ : (A * x₂ + ν) * (B * x₂ + ν) = x₂ ^ 3 + a₆)
    (hu₁ : v (A * x₁ + ν) < 1) (hw₁ : v (B * x₁ + ν) ≤ v (A * x₁ + ν))
    (hx₂ : v x₂ ≤ 1) (hu₂ : v (A * x₂ + ν) = 1) : v A = 1 ∧ v B = 1 := by
  have hx₁ : v x₁ < 1 := (valuation_le_of_mul_eq v hAB (by ring) le_rfl hw₁).trans_lt hu₁
  have hAB1 {z : F} : v ((A - B) * z) = v z := by rw [map_mul, hAB, one_mul]
  obtain ⟨hAD, hBD⟩ := mul_add_eq he₁ he₂
  
  have hY : x₂ * (x₂ ^ 2 + (A - B) * (A * x₂ + ν)) = (A * x₂ + ν) ^ 2 - a₆ := by
    linear_combination -hc₂
  have hY1 : v ((A * x₂ + ν) ^ 2 - a₆) = 1 := by
    rw [v.map_sub_eq_of_lt_left] <;> rw [map_pow, hu₂, one_pow]
    exact ha₆
  have hZ : v (x₂ ^ 2 + (A - B) * (A * x₂ + ν)) ≤ 1 :=
    v.map_add_le (by rw [map_pow]; exact pow_le_one₀ zero_le hx₂) (by rw [hAB1, hu₂])
  have hmul : v x₂ * v (x₂ ^ 2 + (A - B) * (A * x₂ + ν)) = 1 := by rw [← map_mul, hY, hY1]
  have hx₂1 : v x₂ = 1 := le_antisymm hx₂ (hmul.symm.le.trans (mul_le_of_le_one_right' hZ))
  have hZ1 : v (x₂ ^ 2 + (A - B) * (A * x₂ + ν)) = 1 :=
    le_antisymm hZ (hmul.symm.le.trans (mul_le_of_le_one_left' hx₂))
  
  have hD : v (B * x₁ + ν + (A * x₂ + ν)) = 1 := by
    rw [v.map_add_eq_of_lt_right (by rw [hu₂]; exact hw₁.trans_lt hu₁), hu₂]
  have hsmall : v (x₁ ^ 2 + x₁ * x₂) < 1 := by
    refine v.map_add_lt ?_ ?_
    · rw [map_pow]; exact pow_lt_one₀ zero_le hx₁ two_ne_zero
    · rw [map_mul, hx₂1, mul_one]; exact hx₁
  constructor
  · have h : A * (B * x₁ + ν + (A * x₂ + ν)) =
        (x₂ ^ 2 + (A - B) * (A * x₂ + ν)) + (x₁ ^ 2 + x₁ * x₂) := by
      linear_combination hAD
    have := congrArg v h
    rwa [map_mul, hD, mul_one, v.map_add_eq_of_lt_left (by rwa [hZ1]), hZ1] at this
  · have h : B * (B * x₁ + ν + (A * x₂ + ν)) =
        x₂ ^ 2 + (x₁ ^ 2 + x₁ * x₂ - (A - B) * (B * x₁ + ν)) := hBD
    have hlt : v (x₁ ^ 2 + x₁ * x₂ - (A - B) * (B * x₁ + ν)) < v (x₂ ^ 2) := by
      rw [map_pow, hx₂1, one_pow]
      exact v.map_sub_lt hsmall (by rw [hAB1]; exact hw₁.trans_lt hu₁)
    have := congrArg v h
    rwa [map_mul, hD, mul_one, v.map_add_eq_of_lt_left hlt, map_pow, hx₂1, one_pow] at this
private theorem valuation_eq_of_one_lt {A B ν x₁ x₂ x₃ : F} (hAB : v (A - B) = 1)
    (he₁ : x₁ + x₂ + x₃ = A * B) (he₂ : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = -(A + B) * ν)
    (hu₁ : v (A * x₁ + ν) < 1) (hw₁ : v (B * x₁ + ν) ≤ v (A * x₁ + ν))
    (hx₂ : 1 < v x₂) (hs : v (A * x₂ + ν) ^ 2 = v x₂ ^ 3) :
    v B = v A ∧ 1 ≤ v A ∧ v A ^ 3 = v (A * x₂ + ν) := by
  have hx₁ : v x₁ ≤ 1 := (valuation_le_of_mul_eq v hAB (by ring) le_rfl hw₁).trans hu₁.le
  have hw₁1 : v (B * x₁ + ν) < 1 := hw₁.trans_lt hu₁
  have hAB1 {z : F} : v ((A - B) * z) = v z := by rw [map_mul, hAB, one_mul]
  obtain ⟨hAD, hBD⟩ := mul_add_eq he₁ he₂
  
  set s := v (A * x₂ + ν)
  have hx₂0 : v x₂ ≠ 0 := (zero_lt_one.trans hx₂).ne'
  have hs0 : s ≠ 0 := fun h ↦ by
    rw [h, zero_pow two_ne_zero] at hs
    exact hx₂0 (pow_eq_zero_iff three_ne_zero |>.1 hs.symm)
  have hxs : v x₂ < s := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le ?_
    rw [hs]
    exact pow_lt_pow_right₀ hx₂ (by norm_num)
  have hsx : s < v x₂ ^ 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le ?_
    rw [hs, ← pow_mul]
    exact pow_lt_pow_right₀ hx₂ (by norm_num)
  have h1s : 1 < s := hx₂.trans hxs
  
  have hD : v (B * x₁ + ν + (A * x₂ + ν)) = s := v.map_add_eq_of_lt_right (hw₁1.trans h1s)
  have hlt {z : F} (hz : v z < v x₂ ^ 2) : v (x₁ ^ 2 + x₁ * x₂ + z) < v x₂ ^ 2 := by
    have h1 : (1 : Γ₀) < v x₂ ^ 2 := one_lt_pow₀ hx₂ two_ne_zero
    refine v.map_add_lt (v.map_add_lt ?_ ?_) hz
    · rw [map_pow]; exact (pow_le_one₀ zero_le hx₁).trans_lt h1
    · rw [map_mul, pow_two]
      exact mul_lt_mul_of_pos_right (hx₁.trans_lt hx₂) (zero_lt_one.trans hx₂)
  have hvAD : v A * s = v x₂ ^ 2 := by
    rw [← hD, ← map_mul, hAD, v.map_add_eq_of_lt_left, map_pow]
    rw [map_pow]; exact hlt (by rwa [hAB1])
  have hvBD : v B * s = v x₂ ^ 2 := by
    rw [← hD, ← map_mul, hBD, v.map_add_eq_of_lt_left, map_pow]
    rw [map_pow, sub_eq_add_neg]
    exact hlt (by rw [v.map_neg, hAB1]; exact (hw₁1.trans h1s).trans hsx)
  refine ⟨(mul_left_inj' hs0).1 (hvBD.trans hvAD.symm), ?_, ?_⟩
  · by_contra h
    have h' : v A * s < 1 * s := mul_lt_mul_of_pos_right (not_le.1 h) hs0.pos
    rw [hvAD, one_mul] at h'
    exact lt_asymm h' hsx
  · have h : v A ^ 3 * s ^ 3 = s * s ^ 3 :=
      calc v A ^ 3 * s ^ 3 = (v x₂ ^ 2) ^ 3 := by rw [← mul_pow, hvAD]
        _ = (v x₂ ^ 3) ^ 2 := pow_right_comm _ _ _
        _ = s * s ^ 3 := by rw [← hs, ← pow_mul, ← pow_succ']
    exact (mul_left_inj' (pow_ne_zero 3 hs0)).1 h
private theorem exists_valuation_eq_of_nonsingular {a₆ A B ν x₁ x₂ x₃ : F}
    (hAB : v (A - B) = 1) (ha₆ : v a₆ < 1)
    (he₁ : x₁ + x₂ + x₃ = A * B) (he₂ : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = -(A + B) * ν)
    (hc₂ : (A * x₂ + ν) * (B * x₂ + ν) = x₂ ^ 3 + a₆)
    (hu₁ : v (A * x₁ + ν) < 1) (hw₁ : v (B * x₁ + ν) ≤ v (A * x₁ + ν))
    (h₂ : (v x₂ ≤ 1 ∧ v (A * x₂ + ν) = 1 ∧ v (B * x₂ + ν) = 1) ∨
      (1 < v x₂ ∧ v (A * x₂ + ν) = v (B * x₂ + ν) ∧ v (A * x₂ + ν) ^ 2 = v x₂ ^ 3)) :
    ∃ σ, 1 ≤ σ ∧ v A = σ ∧ v B = σ ∧ v (A * x₂ + ν) = σ ^ 3 ∧ v (B * x₂ + ν) = σ ^ 3 := by
  rcases h₂ with ⟨hx₂, hu₂, hw₂⟩ | ⟨hx₂, hu₂, hs⟩
  · obtain ⟨hA, hB⟩ := valuation_eq_one_of_le_one v hAB ha₆ he₁ he₂ hc₂ hu₁ hw₁ hx₂ hu₂
    exact ⟨1, le_rfl, hA, hB, by rw [hu₂, one_pow], by rw [hw₂, one_pow]⟩
  · obtain ⟨hBA, hσ1, hσ3⟩ := valuation_eq_of_one_lt v hAB he₁ he₂ hu₁ hw₁ hx₂ hs
    exact ⟨v A, hσ1, rfl, hBA, hσ3.symm, by rw [← hu₂, hσ3]⟩
private theorem valuation_eq_and_le_of_nonsingular {a₆ A B ν x₁ x₂ x₃ : F}
    (hAB : v (A - B) = 1) (ha₆ : v a₆ < 1)
    (he₁ : x₁ + x₂ + x₃ = A * B) (he₂ : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = -(A + B) * ν)
    (hc₂ : (A * x₂ + ν) * (B * x₂ + ν) = x₂ ^ 3 + a₆)
    (hu₁ : v (A * x₁ + ν) < 1) (hu₁0 : A * x₁ + ν ≠ 0) (hw₁ : v (B * x₁ + ν) ≤ v (A * x₁ + ν))
    (h₂ : (v x₂ ≤ 1 ∧ v (A * x₂ + ν) = 1 ∧ v (B * x₂ + ν) = 1) ∨
      (1 < v x₂ ∧ v (A * x₂ + ν) = v (B * x₂ + ν) ∧ v (A * x₂ + ν) ^ 2 = v x₂ ^ 3)) :
    v (B * x₃ + ν) = v (A * x₁ + ν) ∧ v (A * x₃ + ν) ≤ v (A * x₁ + ν) := by
  obtain ⟨σ, hσ1, hA, hB, hu₂, hw₂⟩ :=
    exists_valuation_eq_of_nonsingular v hAB ha₆ he₁ he₂ hc₂ hu₁ hw₁ h₂
  set κ := v (A * x₁ + ν)
  have hκ0 : κ ≠ 0 := (map_ne_zero v).2 hu₁0
  have hx₁ : v x₁ ≤ κ := valuation_le_of_mul_eq v hAB (by ring) le_rfl hw₁
  have hσ0 : σ ^ 3 ≠ 0 := pow_ne_zero 3 (zero_lt_one.trans_le hσ1).ne'
  
  
  have hσ2 : σ ≤ σ ^ 2 := le_self_pow₀ hσ1 two_ne_zero
  have hκκ : σ ^ 2 * (κ * κ) < σ ^ 3 * κ :=
    calc σ ^ 2 * (κ * κ) < σ ^ 2 * (σ * κ) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (hu₁.trans_le hσ1) hκ0.pos)
            (pow_pos (zero_lt_one.trans_le hσ1) 2)
      _ = σ ^ 3 * κ := by rw [← mul_assoc, ← pow_succ]
  have hsq {a b : F} (ha : v a ≤ κ) (hb : v b ≤ κ) : v (a * b) ≤ σ ^ 2 * (κ * κ) := by
    rw [map_mul]
    exact (mul_le_mul' ha hb).trans (le_mul_of_one_le_left zero_le (one_le_pow₀ hσ1))
  have hcoef {c a b : F} (hc : v c ≤ σ ^ 2) (ha : v a ≤ κ) (hb : v b ≤ κ) :
      v (3 * c * a * b) ≤ σ ^ 2 * (κ * κ) := by
    have h3 : 3 * c * a * b = c * (a * b) + c * (a * b) + c * (a * b) := by ring
    have h : v (c * (a * b)) ≤ σ ^ 2 * (κ * κ) := by
      rw [map_mul, map_mul]; exact mul_le_mul' hc (mul_le_mul' ha hb)
    rw [h3]
    exact v.map_add_le (v.map_add_le h h) h
  constructor
  · 
    have hW := line_mul_mul (A := A) (B := B) (ν := ν) he₁ he₂
    have hrest : v ((B * x₁ + ν) ^ 2 - 3 * B * x₁ * (B * x₁ + ν) + 3 * B ^ 2 * x₁ * x₁) <
        σ ^ 3 * κ := by
      refine lt_of_le_of_lt (v.map_add_le (v.map_sub_le ?_ ?_) ?_) hκκ
      · rw [sq]; exact hsq hw₁ hw₁
      · exact hcoef (by rw [hB]; exact hσ2) hx₁ hw₁
      · exact hcoef (by rw [map_pow, hB]) hx₁ hx₁
    have h := congrArg v hW
    rw [v.map_sub_eq_of_lt_right (by rwa [map_mul, map_pow, hB]), map_mul, map_mul, map_pow, hB,
      hw₂] at h
    exact (mul_right_inj' hσ0).1 h
  · 
    have hU := line_mul_mul (A := B) (B := A) (ν := ν) (x₁ := x₁) (x₂ := x₂) (x₃ := x₃)
      (by linear_combination he₁) (by linear_combination he₂)
    have hle : v ((A * x₁ + ν) ^ 2 - 3 * A * x₁ * (A * x₁ + ν) + 3 * A ^ 2 * x₁ * x₁ -
        A ^ 3 * (B * x₁ + ν)) ≤ σ ^ 3 * κ := by
      refine v.map_sub_le (v.map_add_le (v.map_sub_le ?_ ?_) ?_) ?_
      · rw [sq]; exact (hsq le_rfl le_rfl).trans hκκ.le
      · exact (hcoef (by rw [hA]; exact hσ2) hx₁ le_rfl).trans hκκ.le
      · exact (hcoef (by rw [map_pow, hA]) hx₁ hx₁).trans hκκ.le
      · rw [map_mul, map_pow, hA]; exact mul_le_mul' le_rfl hw₁
    rw [← hU, map_mul, hu₂] at hle
    exact le_of_mul_le_mul_left hle hσ0.pos
private theorem valuation_lt_sq_of_lt {δ a₆ x u w : F} (hδ : v δ = 1) (hx : δ * x = u - w)
    (hc : u * w = x ^ 3 + a₆) (hu : v u < 1) (hwu : v w < v u) : v a₆ < v u ^ 2 := by
  have hu0 : v u ≠ 0 := (zero_le.trans_lt hwu).ne'
  have hvx : v x = v u := by
    have := congrArg v hx
    rwa [map_mul, hδ, one_mul, v.map_sub_eq_of_lt_left hwu] at this
  by_contra h
  have h3 : v (x ^ 3) < v a₆ := by
    rw [map_pow, hvx]
    refine lt_of_lt_of_le ?_ (not_lt.1 h)
    exact pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.2 hu0) hu (by norm_num)
  have h' := congrArg v hc
  rw [map_mul, v.map_add_eq_of_lt_right h3] at h'
  
  have : v u * v u ≤ v u * v w := by rw [h', ← sq]; exact not_lt.1 h
  exact not_lt.2 (le_of_mul_le_mul_left this (zero_lt_iff.2 hu0)) hwu
private theorem valuation_sq_eq_of_eq {δ a₆ x u w : F} (hδ : v δ = 1) (hx : δ * x = u - w)
    (hc : u * w = x ^ 3 + a₆) (ha₆ : a₆ ≠ 0) (hu : v u < 1) (hwu : v w = v u) :
    v u ^ 2 = v a₆ := by
  have hvx : v x ≤ v u := by
    have := congrArg v hx
    rw [map_mul, hδ, one_mul] at this
    exact this ▸ v.map_sub_le le_rfl hwu.le
  have hu0 : v u ≠ 0 := by
    intro h0
    have hu' : u = 0 := (map_eq_zero v).1 h0
    have hw' : w = 0 := (map_eq_zero v).1 (hwu.trans h0)
    have hx' : x = 0 := (map_eq_zero v).1 (le_antisymm (hvx.trans h0.le) zero_le)
    exact ha₆ (by simpa [hu', hw', hx'] using hc.symm)
  have huw : v (u * w) = v u ^ 2 := by rw [map_mul, hwu, sq]
  have h3 : v (x ^ 3) < v u ^ 2 := by
    rw [map_pow]
    exact (pow_le_pow_left₀ zero_le hvx 3).trans_lt
      (pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.2 hu0) hu (by norm_num))
  rcases lt_trichotomy (v a₆) (v u ^ 2) with h | h | h
  · exact absurd (huw ▸ congrArg v hc ▸ v.map_add_lt h3 h) (lt_irrefl _)
  · exact h.symm
  · have := congrArg v hc
    rw [huw, v.map_add_eq_of_lt_right (h3.trans h)] at this
    exact absurd this h.ne
end Valuation
section Point
variable {F : Type*} [Field F] {W : Affine F} {α β : F}
variable [DecidableEq F]
private theorem exists_line (h₁ : W.a₁ = -(α + β)) (h₂ : W.a₂ = -(α * β)) (h₃ : W.a₃ = 0)
    (h₄ : W.a₄ = 0) {x₁ x₂ y₁ y₂ : F} (hP : W.Equation x₁ y₁) (hQ : W.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) :
    ∃ A B ν : F, A - B = β - α ∧ y₁ - α * x₁ = A * x₁ + ν ∧ y₁ - β * x₁ = B * x₁ + ν ∧
      y₂ - α * x₂ = A * x₂ + ν ∧ y₂ - β * x₂ = B * x₂ + ν ∧
      W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂) - α * W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) =
        -(B * W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) + ν) ∧
      W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂) - β * W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) =
        -(A * W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) + ν) ∧
      x₁ + x₂ + W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) = A * B ∧
      x₁ * x₂ + x₁ * W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) +
        x₂ * W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) = -(A + B) * ν := by
  set ℓ := W.slope x₁ x₂ y₁ y₂
  
  have hy₂ : y₂ = ℓ * x₂ + (y₁ - ℓ * x₁) := Y_eq_slope_mul_add hP hQ hxy
  
  have hc := (coeffs_of_addPolynomial_eq (W.addPolynomial_slope hP hQ hxy)).2.1
  refine ⟨ℓ - α, ℓ - β, y₁ - ℓ * x₁, by ring, by ring, by ring, by rw [hy₂]; ring,
    by rw [hy₂]; ring, ?_, ?_, ?_, ?_⟩
  · simp only [addY, negY, negAddY, h₁, h₃]; ring
  · simp only [addY, negY, negAddY, h₁, h₃]; ring
  · simp only [addX, h₁, h₂]; ring
  · rw [← hc, h₁, h₃, h₄]; ring
end Point
section Component
variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation F Γ₀} {W : Affine F} {α β : F}
private structure SplitNodal (v : Valuation F Γ₀) (W : Affine F) (α β : F) : Prop where
  a₁ : W.a₁ = -(α + β)
  a₂ : W.a₂ = -(α * β)
  a₃ : W.a₃ = 0
  a₄ : W.a₄ = 0
  α_le : v α ≤ 1
  β_le : v β ≤ 1
  sub : v (β - α) = 1
  a₆_lt : v W.a₆ < 1
  Δ_ne : W.Δ ≠ 0
private theorem SplitNodal.symm (hW : SplitNodal v W α β) : SplitNodal v W β α where
  a₁ := by rw [hW.a₁, add_comm]
  a₂ := by rw [hW.a₂, mul_comm]
  a₃ := hW.a₃
  a₄ := hW.a₄
  α_le := hW.β_le
  β_le := hW.α_le
  sub := by rw [← hW.sub, ← v.map_neg, neg_sub]
  a₆_lt := hW.a₆_lt
  Δ_ne := hW.Δ_ne
private theorem SplitNodal.a₆_ne (hW : SplitNodal v W α β) : W.a₆ ≠ 0 := fun h ↦ hW.Δ_ne <| by
  rw [Δ, b₂, b₄, b₆, b₈, hW.a₃, hW.a₄, h]; ring
private theorem SplitNodal.valuation_a₆_ne_zero (hW : SplitNodal v W α β) : v W.a₆ ≠ 0 :=
  (map_ne_zero v).2 hW.a₆_ne
private theorem SplitNodal.equation_iff (hW : SplitNodal v W α β) {x y : F} :
    W.Equation x y ↔ (y - α * x) * (y - β * x) = x ^ 3 + W.a₆ :=
  W.equation_iff_mul hW.a₁ hW.a₂ hW.a₃ hW.a₄ x y
private theorem sub_mul_eq (α β x y : F) : (β - α) * x = (y - α * x) - (y - β * x) := by ring
private theorem SplitNodal.negY_sub (hW : SplitNodal v W α β) (x y : F) :
    W.negY x y - α * x = -(y - β * x) := by
  rw [negY, hW.a₁, hW.a₃]; ring
private theorem SplitNodal.valuation_lt_of_le (hW : SplitNodal v W α β) {x y : F}
    (h : W.Equation x y) (hu : v (y - α * x) < 1) (hwu : v (y - β * x) ≤ v (y - α * x)) :
    v W.a₆ < v (y - α * x) ∧ v W.a₆ ≤ v (y - α * x) ^ 2 := by
  have hc := hW.equation_iff.1 h
  have hsq : v W.a₆ ≤ v (y - α * x) ^ 2 := by
    rcases hwu.lt_or_eq with hlt | heq
    · exact (valuation_lt_sq_of_lt v hW.sub (sub_mul_eq α β x y) hc hu hlt).le
    · exact (valuation_sq_eq_of_eq v hW.sub (sub_mul_eq α β x y) hc hW.a₆_ne hu heq).ge
  refine ⟨lt_of_le_of_lt hsq ?_, hsq⟩
  have h0 : v (y - α * x) ≠ 0 := fun h0 ↦ hW.valuation_a₆_ne_zero (le_antisymm
    (by simpa [h0] using hsq) zero_le)
  exact pow_lt_self_of_lt_one₀ (zero_lt_iff.2 h0) hu one_lt_two
private theorem SplitNodal.sub_ne_zero_of_le (hW : SplitNodal v W α β) {x y : F}
    (h : W.Equation x y) (hu : v (y - α * x) < 1) (hwu : v (y - β * x) ≤ v (y - α * x)) :
    y - α * x ≠ 0 :=
  (map_ne_zero v).1 (zero_le.trans_lt (hW.valuation_lt_of_le h hu hwu).1).ne'
private theorem SplitNodal.valuation_eq_one_of_eq_one (hW : SplitNodal v W α β) {x y : F}
    (h : W.Equation x y) (hu : v (y - α * x) ≤ 1) (hw : v (y - β * x) = 1) :
    v (y - α * x) = 1 := by
  refine le_antisymm hu (not_lt.1 fun hu' ↦ ?_)
  have hx1 : v x = 1 := by
    have := congrArg v (sub_mul_eq α β x y)
    rwa [map_mul, hW.sub, one_mul, v.map_sub_eq_of_lt_right (hw ▸ hu'), hw] at this
  have h' := congrArg v (hW.equation_iff.1 h)
  rw [v.map_add_eq_of_lt_left (by rw [map_pow, hx1, one_pow]; exact hW.a₆_lt), map_pow, hx1,
    one_pow, map_mul, hw, mul_one] at h'
  exact absurd h' hu'.ne
variable (v W α β) in
private noncomputable def componentValue : W.Point → Γ₀
  | .zero => 1
  | .some x y _ =>
    if v (y - α * x) < 1 ∧ v (y - β * x) < 1 then
      if v (y - β * x) ≤ v (y - α * x) then v (y - α * x) else v W.a₆ / v (y - β * x)
    else 1
private theorem componentValue_zero : componentValue v W α β 0 = 1 := rfl
private theorem componentValue_some_of_le {x y : F} (h : W.Nonsingular x y) (hu : v (y - α * x) < 1)
    (hwu : v (y - β * x) ≤ v (y - α * x)) :
    componentValue v W α β (.some x y h) = v (y - α * x) := by
  simp only [componentValue, hu, hwu.trans_lt hu, and_self, hwu, ↓reduceIte]
private theorem componentValue_some_of_ge (hW : SplitNodal v W α β) {x y : F}
    (h : W.Nonsingular x y)
    (hw : v (y - β * x) < 1) (huw : v (y - α * x) ≤ v (y - β * x)) :
    componentValue v W α β (.some x y h) = v W.a₆ / v (y - β * x) := by
  simp only [componentValue, huw.trans_lt hw, hw, and_self, ↓reduceIte]
  split_ifs with hwu
  · 
    have heq := le_antisymm huw hwu
    have hsq := valuation_sq_eq_of_eq v hW.sub (sub_mul_eq α β x y) (hW.equation_iff.1 h.left)
      hW.a₆_ne (huw.trans_lt hw) heq.symm
    have h0 : v (y - β * x) ≠ 0 := heq ▸ fun h0 ↦ hW.valuation_a₆_ne_zero (by
      rw [← hsq, h0, zero_pow two_ne_zero])
    rw [← hsq, heq, sq, mul_div_cancel_right₀ _ h0]
  · rfl
section
variable [IsIntegral v.valuationSubring W]
private theorem SplitNodal.integralModel_mem (hW : SplitNodal v W α β) :
    (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring ∧
      (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring ∧
      (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring := by
  have h₃ : ((integralModel v.valuationSubring W).a₃ : F) = W.a₃ :=
    integralModel_a₃_eq v.valuationSubring W
  have h₄ : ((integralModel v.valuationSubring W).a₄ : F) = W.a₄ :=
    integralModel_a₄_eq v.valuationSubring W
  have h₆ : ((integralModel v.valuationSubring W).a₆ : F) = W.a₆ :=
    integralModel_a₆_eq v.valuationSubring W
  simp only [Valuation.mem_maximalIdeal_iff, h₃, h₄, h₆, hW.a₃, hW.a₄, map_zero, zero_lt_one,
    hW.a₆_lt, and_self]
variable [DecidableEq F]
private theorem SplitNodal.some_notMem_iff (hW : SplitNodal v W α β) {x y : F}
    (h : W.Nonsingular x y) : Point.some x y h ∉ W.nonsingularReduction v ↔
      v (y - α * x) < 1 ∧ v (y - β * x) < 1 := by
  obtain ⟨h₃, h₄, h₆⟩ := hW.integralModel_mem
  rw [some_notMem_nonsingularReduction_iff v h₃ h₄ h₆ h]
  have hlt {a z : F} (ha : v a ≤ 1) (hz : v z < 1) : v (a * z) < 1 := by
    rw [map_mul]; exact (mul_le_of_le_one_left' ha).trans_lt hz
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨v.map_sub_lt hy (hlt hW.α_le hx), v.map_sub_lt hy (hlt hW.β_le hx)⟩
  · rintro ⟨hu, hw⟩
    have hx : v x < 1 := by
      have := congrArg v (sub_mul_eq α β x y)
      rw [map_mul, hW.sub, one_mul] at this
      exact this ▸ v.map_sub_lt hu hw
    exact ⟨hx, by simpa using v.map_add_lt hu (hlt hW.α_le hx)⟩
private theorem SplitNodal.valuation_of_mem (hW : SplitNodal v W α β) {x y : F}
    (h : W.Nonsingular x y) (hP : Point.some x y h ∈ W.nonsingularReduction v) :
    (v x ≤ 1 ∧ v (y - α * x) = 1 ∧ v (y - β * x) = 1) ∨
      (1 < v x ∧ v (y - α * x) = v (y - β * x) ∧ v (y - α * x) ^ 2 = v x ^ 3) := by
  have hn := mt (hW.some_notMem_iff h).2 (not_not.2 hP)
  rcases le_or_gt (v x) 1 with hx | hx
  · have hy := valuation_y_le_one_of_valuation_x_le_one v h.left hx
    have hle {a : F} (ha : v a ≤ 1) : v (y - a * x) ≤ 1 :=
      v.map_sub_le hy (by rw [map_mul]; exact mul_le_one' ha hx)
    
    rcases (hle hW.α_le).lt_or_eq with hu | hu
    · have hw : v (y - β * x) = 1 :=
        (hle hW.β_le).eq_of_not_lt fun hw ↦ hn ⟨hu, hw⟩
      exact absurd (hW.valuation_eq_one_of_eq_one h.left (hle hW.α_le) hw) hu.ne
    · exact .inl ⟨hx, hu, hW.symm.valuation_eq_one_of_eq_one h.left (hle hW.β_le) hu⟩
  · have hxy := valuation_x_lt_valuation_y v h.left hx
    have hbr {a : F} (ha : v a ≤ 1) : v (y - a * x) = v y := by
      refine v.map_sub_eq_of_lt_left (lt_of_le_of_lt ?_ hxy)
      rw [map_mul]; exact mul_le_of_le_one_left' ha
    refine .inr ⟨hx, by rw [hbr hW.α_le, hbr hW.β_le], ?_⟩
    rw [hbr hW.α_le]
    exact valuation_y_sq_eq_valuation_x_cube v h.left hx
private theorem componentValue_of_mem (hW : SplitNodal v W α β) {P : W.Point}
    (hP : P ∈ W.nonsingularReduction v) : componentValue v W α β P = 1 := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · simp only [componentValue, (hW.some_notMem_iff h).not.1 (not_not.2 hP), ↓reduceIte]
private theorem SplitNodal.sq_componentValue (hW : SplitNodal v W α β) {x y : F}
    (h : W.Nonsingular x y)
    (hP : Point.some x y h ∉ W.nonsingularReduction v) :
    (v (y - β * x) ≤ v (y - α * x) → v W.a₆ ≤ componentValue v W α β (.some x y h) ^ 2) ∧
      (v (y - α * x) < v (y - β * x) → componentValue v W α β (.some x y h) ^ 2 < v W.a₆) := by
  obtain ⟨hu, hw⟩ := (hW.some_notMem_iff h).1 hP
  refine ⟨fun hwu ↦ ?_, fun huw ↦ ?_⟩
  · rw [componentValue_some_of_le h hu hwu]
    exact (hW.valuation_lt_of_le h.left hu hwu).2
  · rw [componentValue_some_of_ge hW h hw huw.le]
    have hsym := hW.symm.valuation_lt_of_le h.left hw huw.le
    have hw0 : v (y - β * x) ≠ 0 := (zero_le.trans_lt hsym.1).ne'
    rw [div_pow, div_lt_iff₀ (pow_pos (zero_lt_iff.2 hw0) 2), sq (v W.a₆)]
    
    have hlt := valuation_lt_sq_of_lt v (δ := α - β) (x := x) (by rw [← v.map_neg, neg_sub,
      hW.sub]) (by ring) (by rw [mul_comm]; exact hW.equation_iff.1 h.left) hw huw
    exact mul_lt_mul_of_pos_left hlt (zero_lt_iff.2 hW.valuation_a₆_ne_zero)
private theorem SplitNodal.componentValue_mem (hW : SplitNodal v W α β) {P : W.Point}
    (hP : P ∉ W.nonsingularReduction v) :
    componentValue v W α β P ∈ Set.range v ∩ Set.Ioo (v W.a₆) 1 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd (zero_mem _) hP
  obtain ⟨hu, hw⟩ := (hW.some_notMem_iff h).1 hP
  rcases le_total (v (y - β * x)) (v (y - α * x)) with hwu | huw
  · rw [componentValue_some_of_le h hu hwu]
    exact ⟨⟨_, rfl⟩, (hW.valuation_lt_of_le h.left hu hwu).1, hu⟩
  · rw [componentValue_some_of_ge hW h hw huw]
    have hsym := (hW.symm.valuation_lt_of_le h.left hw huw).1
    have hw0 : 0 < v (y - β * x) := zero_le.trans_lt hsym
    refine ⟨⟨W.a₆ / (y - β * x), map_div₀ v _ _⟩, ?_, ?_⟩
    · rw [lt_div_iff₀ hw0]
      exact mul_lt_of_lt_one_right (zero_lt_iff.2 hW.valuation_a₆_ne_zero) hw
    · rwa [div_lt_one₀ hw0]
private theorem SplitNodal.valuation_add_of_le (hW : SplitNodal v W α β) {x₁ y₁ x₂ y₂ : F}
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (hP : Point.some x₁ y₁ h₁ ∉ W.nonsingularReduction v)
    (hT : Point.some x₂ y₂ h₂ ∈ W.nonsingularReduction v)
    (hwu : v (y₁ - β * x₁) ≤ v (y₁ - α * x₁)) (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) :
    v (W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂) - α * W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂)) =
        v (y₁ - α * x₁) ∧
      v (W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂) - β * W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂)) ≤
        v (y₁ - α * x₁) := by
  obtain ⟨hu, -⟩ := (hW.some_notMem_iff h₁).1 hP
  have hu0 := hW.sub_ne_zero_of_le h₁.left hu hwu
  have hc₂ := hW.equation_iff.1 h₂.left
  have hmem := hW.valuation_of_mem h₂ hT
  obtain ⟨A, B, ν, hAB, hu₁, hw₁, hu₂, hw₂, hu₃, hw₃, he₁, he₂⟩ :=
    exists_line hW.a₁ hW.a₂ hW.a₃ hW.a₄ h₁.left h₂.left hxy
  rw [hu₂, hw₂] at hc₂ hmem
  rw [hu₁, hw₁] at hwu
  rw [hu₁] at hu hu0 ⊢
  rw [hu₃, hw₃, v.map_neg, v.map_neg]
  exact valuation_eq_and_le_of_nonsingular v (by rw [hAB, hW.sub]) hW.a₆_lt he₁ he₂ hc₂ hu hu0 hwu
    hmem
private theorem SplitNodal.componentValue_add_of_mem (hW : SplitNodal v W α β) (P : W.Point)
    {T : W.Point} (hT : T ∈ W.nonsingularReduction v) :
    componentValue v W α β (P + T) = componentValue v W α β P := by
  by_cases hP : P ∈ W.nonsingularReduction v
  · rw [componentValue_of_mem hW hP, componentValue_of_mem hW (add_mem hP hT)]
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd (zero_mem _) hP
  rcases T with _ | ⟨x₂, y₂, h₂⟩
  · rw [← Point.zero_def, add_zero]
  have hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂) := by
    rintro ⟨rfl, rfl⟩
    exact hP (Point.neg_some h₂ ▸ neg_mem hT)
  rw [Point.add_some hxy]
  obtain ⟨hu, hw⟩ := (hW.some_notMem_iff h₁).1 hP
  rcases le_total (v (y₁ - β * x₁)) (v (y₁ - α * x₁)) with hwu | huw
  · obtain ⟨h1, h2⟩ := hW.valuation_add_of_le h₁ h₂ hP hT hwu hxy
    rw [componentValue_some_of_le h₁ hu hwu,
      componentValue_some_of_le _ (h1 ▸ hu) (h2.trans h1.ge), h1]
  · obtain ⟨h1, h2⟩ := hW.symm.valuation_add_of_le h₁ h₂ hP hT huw hxy
    rw [componentValue_some_of_ge hW h₁ hw huw,
      componentValue_some_of_ge hW _ (h1 ▸ hw) (h2.trans h1.ge), h1]
private theorem SplitNodal.add_mem_of_valuation_eq (hW : SplitNodal v W α β) {x₁ y₁ x₂ y₂ : F}
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (hP : Point.some x₁ y₁ h₁ ∉ W.nonsingularReduction v)
    (hwu : v (y₁ - β * x₁) ≤ v (y₁ - α * x₁)) (huw : v (y₂ - α * x₂) ≤ v (y₂ - β * x₂))
    (heq : v (y₂ - β * x₂) = v (y₁ - α * x₁)) :
    Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ ∈ W.nonsingularReduction v := by
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    exact zero_mem _
  rw [Point.add_some hxy]
  obtain ⟨hu, -⟩ := (hW.some_notMem_iff h₁).1 hP
  have hu0 := hW.sub_ne_zero_of_le h₁.left hu hwu
  obtain ⟨A, B, ν, hAB, hu₁, hw₁, hu₂, hw₂, -, hw₃, he₁, he₂⟩ :=
    exists_line hW.a₁ hW.a₂ hW.a₃ hW.a₄ h₁.left h₂.left hxy
  rw [hu₁, hw₁] at hwu
  rw [hu₂, hw₂] at huw
  rw [hw₂] at heq
  rw [hu₁] at hu hu0 heq
  have h1 := one_le_valuation_of_valuation_eq v (by rw [hAB, hW.sub]) he₁ he₂ hu hu0 hwu heq huw
  by_contra hn
  have hw := ((hW.some_notMem_iff _).1 hn).2
  rw [hw₃, v.map_neg] at hw
  exact not_le.2 hw h1
private theorem SplitNodal.neg_add_mem_of_componentValue_eq (hW : SplitNodal v W α β)
    {P Q : W.Point} (h : componentValue v W α β P = componentValue v W α β Q) :
    -P + Q ∈ W.nonsingularReduction v := by
  by_cases hP : P ∈ W.nonsingularReduction v
  · refine add_mem (neg_mem hP) (by_contra fun hQ ↦ ?_)
    have := (hW.componentValue_mem hQ).2.2
    rw [← h, componentValue_of_mem hW hP] at this
    exact lt_irrefl _ this
  by_cases hQ : Q ∈ W.nonsingularReduction v
  · have := (hW.componentValue_mem hP).2.2
    rw [h, componentValue_of_mem hW hQ] at this
    exact absurd this (lt_irrefl _)
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd (zero_mem _) hP
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact absurd (zero_mem _) hQ
  
  suffices hs : Point.some x₁ y₁ h₁ + -Point.some x₂ y₂ h₂ ∈ W.nonsingularReduction v by
    have := neg_mem hs
    rwa [neg_add_rev, neg_neg, add_comm] at this
  obtain ⟨hu₁, hw₁⟩ := (hW.some_notMem_iff h₁).1 hP
  obtain ⟨hu₂, hw₂⟩ := (hW.some_notMem_iff h₂).1 hQ
  have hn₁ := hW.negY_sub x₂ y₂
  have hn₂ := hW.symm.negY_sub x₂ y₂
  rw [Point.neg_some]
  rcases lt_or_ge (v (y₁ - α * x₁)) (v (y₁ - β * x₁)) with huw₁ | hwu₁ <;>
    rcases lt_or_ge (v (y₂ - α * x₂)) (v (y₂ - β * x₂)) with huw₂ | hwu₂
  · 
    rw [componentValue_some_of_ge hW h₁ hw₁ huw₁.le,
      componentValue_some_of_ge hW h₂ hw₂ huw₂.le] at h
    have heq : v (y₁ - β * x₁) = v (y₂ - β * x₂) := by
      have := congrArg (·⁻¹) h
      simpa [div_eq_mul_inv, mul_inv, hW.valuation_a₆_ne_zero] using this
    exact hW.symm.add_mem_of_valuation_eq h₁ _ hP huw₁.le
      (by rw [hn₁, hn₂, v.map_neg, v.map_neg]; exact huw₂.le)
      (by rw [hn₁, v.map_neg, ← heq])
  · exact absurd (h ▸ (hW.sq_componentValue h₁ hP).2 huw₁)
      (not_lt.2 ((hW.sq_componentValue h₂ hQ).1 hwu₂))
  · exact absurd (h ▸ (hW.sq_componentValue h₂ hQ).2 huw₂)
      (not_lt.2 ((hW.sq_componentValue h₁ hP).1 hwu₁))
  · 
    rw [componentValue_some_of_le h₁ hu₁ hwu₁, componentValue_some_of_le h₂ hu₂ hwu₂] at h
    exact hW.add_mem_of_valuation_eq h₁ _ hP hwu₁
      (by rw [hn₁, hn₂, v.map_neg, v.map_neg]; exact hwu₂)
      (by rw [hn₂, v.map_neg, h])
end
private theorem SplitNodal.exists_point [HenselianLocalRing v.valuationSubring]
    (hW : SplitNodal v W α β) {z : F} (hz : v z < 1) (hz₆ : v W.a₆ ≤ v z ^ 2) :
    ∃ x y : F, W.Nonsingular x y ∧ y - α * x = z ∧ v (y - β * x) ≤ v z := by
  have hz0 : z ≠ 0 := fun h0 ↦ hW.valuation_a₆_ne_zero <| le_antisymm
    (by simpa [h0] using hz₆) zero_le
  have hδ0 : β - α ≠ 0 := fun h0 ↦ by simpa [h0] using hW.sub
  set O := v.valuationSubring
  let e : O := ⟨z / (β - α) ^ 3, by
    rw [Valuation.mem_valuationSubring_iff, map_div₀, map_pow, hW.sub, one_pow, div_one]
    exact hz.le⟩
  let c : O := ⟨W.a₆ / z ^ 2, by
    rw [Valuation.mem_valuationSubring_iff, map_div₀, map_pow]
    exact div_le_one_of_le₀ hz₆ zero_le⟩
  have he : e ∈ maximalIdeal O := by
    have he' : (e : F) = z / (β - α) ^ 3 := rfl
    rwa [Valuation.mem_maximalIdeal_iff, he', map_div₀, map_pow, hW.sub, one_pow, div_one]
  have hev : (X - C e * (1 - X) ^ 3 - C c : O[X]).eval c = -(e * (1 - c) ^ 3) := by
    simp only [eval_sub, eval_X, eval_mul, eval_C, eval_pow, eval_one]
    ring
  obtain ⟨t, ht, -⟩ := Polynomial.exists_isRoot_sub_mem (J := maximalIdeal O)
    (X - C e * (1 - X) ^ 3 - C c) (a₀ := c)
    (by rw [hev]; exact neg_mem ((maximalIdeal O).mul_mem_right _ he))
    (by
      apply IsUnit.map (Ideal.Quotient.mk (maximalIdeal O))
      rw [← notMem_maximalIdeal]
      intro hm
      have h1 : (1 : O) ∈ maximalIdeal O := by
        have h3 : (3 : O) * e * (1 - c) ^ 2 ∈ maximalIdeal O :=
          (maximalIdeal O).mul_mem_right _ ((maximalIdeal O).mul_mem_left _ he)
        have := sub_mem hm h3
        simp only [derivative_sub, derivative_X, derivative_mul, derivative_C, zero_mul,
          zero_add, derivative_pow, derivative_sub, derivative_one, zero_sub, eval_sub, eval_one,
          eval_mul, eval_C, eval_pow, eval_X, eval_neg, sub_zero] at this
        convert this using 1
        push_cast
        ring
      exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h1))
  
  have hroot : (t : F) - z / (β - α) ^ 3 * (1 - t) ^ 3 - W.a₆ / z ^ 2 = 0 := by
    have := congrArg Subtype.val ht.eq_zero
    simpa [e, c] using this
  have hw : z + α * (z * (1 - t) / (β - α)) - β * (z * (1 - t) / (β - α)) = z * t := by
    field_simp
    ring
  refine ⟨z * (1 - t) / (β - α), z + α * (z * (1 - t) / (β - α)),
    (equation_iff_nonsingular_of_Δ_ne_zero hW.Δ_ne).1 (hW.equation_iff.2 ?_), by ring, ?_⟩
  · rw [hw, add_sub_cancel_right]
    field_simp at hroot ⊢
    linear_combination hroot
  · rw [hw, map_mul]
    exact mul_le_of_le_one_right' t.2
private theorem SplitNodal.exists_componentValue_eq [HenselianLocalRing v.valuationSubring]
    (hW : SplitNodal v W α β) {γ : Γ₀} (hγ : γ ∈ Set.range v) (h₁ : v W.a₆ < γ) (h₂ : γ < 1) :
    ∃ P : W.Point, componentValue v W α β P = γ := by
  obtain ⟨z, rfl⟩ := hγ
  rcases le_or_gt (v W.a₆) (v z ^ 2) with hz | hz
  · obtain ⟨x, y, h, hu, hw⟩ := hW.exists_point h₂ hz
    exact ⟨.some x y h, by rw [componentValue_some_of_le h (hu ▸ h₂) (hu ▸ hw), hu]⟩
  · 
    have hz0 : 0 < v z := zero_le.trans_lt h₁
    have hz' : v (W.a₆ / z) < 1 := by rwa [map_div₀, div_lt_one₀ hz0]
    have hz'₆ : v W.a₆ ≤ v (W.a₆ / z) ^ 2 := by
      rw [map_div₀, div_pow, le_div_iff₀ (pow_pos hz0 2), sq (v W.a₆)]
      exact mul_le_mul' le_rfl hz.le
    obtain ⟨x, y, h, hw, hu⟩ := hW.symm.exists_point hz' hz'₆
    refine ⟨.some x y h, ?_⟩
    rw [componentValue_some_of_ge hW h (hw ▸ hz') (hw ▸ hu), hw, map_div₀,
      div_div_cancel₀ hW.valuation_a₆_ne_zero]
end Component
section Index
variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation F Γ₀} {W : Affine F} [IsIntegral v.valuationSubring W]
private theorem valuation_le_one_of_isRoot {α : F} (hαr : α ^ 2 + W.a₁ * α - W.a₂ = 0) :
    v α ≤ 1 := not_lt.1 fun h ↦ by
  have := v.map_quadratic_eq_of_one_lt (valuation_a₁_le_one (W := W) v)
    ((v.map_neg _).trans_le (valuation_a₂_le_one (W := W) v)) h
  rw [← sub_eq_add_neg, hαr, map_zero] at this
  exact pow_ne_zero 2 (zero_lt_one.trans h).ne' this.symm
private theorem splitNodal_of_isRoot [W.IsElliptic] (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 0)
    (h₆ : v W.a₆ < 1) (hb₂ : v W.b₂ = 1) {α : F}
    (hαr : α ^ 2 + W.a₁ * α - W.a₂ = 0) : SplitNodal v W α (-W.a₁ - α) where
  a₁ := by ring
  a₂ := by linear_combination -hαr
  a₃ := h₃
  a₄ := h₄
  α_le := valuation_le_one_of_isRoot hαr
  β_le := v.map_sub_le ((v.map_neg _).trans_le (valuation_a₁_le_one v))
    (valuation_le_one_of_isRoot hαr)
  sub := by
    have hsq : (-W.a₁ - α - α) ^ 2 = W.b₂ := by rw [b₂]; linear_combination 4 * hαr
    have h := congrArg v hsq
    rw [map_pow, hb₂] at h
    exact sq_eq_one.1 h
  a₆_lt := h₆
  Δ_ne := W.isUnit_Δ.ne_zero
variable [DecidableEq F]
theorem index_nonsingularReduction_eq_natCard_of_tangentQuadratic_root
    [HenselianLocalRing v.valuationSubring]
    [W.IsElliptic] (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 0) (h₆ : v W.a₆ < 1) (hb₂ : v W.b₂ = 1) {α : F}
    (hαr : α ^ 2 + W.a₁ * α - W.a₂ = 0) :
    (W.nonsingularReduction v).index = Nat.card ↥(Set.range v ∩ Set.Ioc (v W.a₆) 1) := by
  have hW := splitNodal_of_isRoot h₃ h₄ h₆ hb₂ hαr
  set S := Set.range v ∩ Set.Ioc (v W.a₆) 1
  
  let g : W.Point → S := fun P ↦ ⟨componentValue v W α (-W.a₁ - α) P, by
    by_cases hP : P ∈ W.nonsingularReduction v
    · rw [componentValue_of_mem hW hP]
      exact ⟨⟨1, v.map_one⟩, h₆, le_rfl⟩
    · obtain ⟨hr, hl, hu⟩ := hW.componentValue_mem hP
      exact ⟨hr, hl, hu.le⟩⟩
  have hg (P Q : W.Point) (h : -P + Q ∈ W.nonsingularReduction v) : g P = g Q :=
    Subtype.ext <| by
      simp only [g]
      rw [← hW.componentValue_add_of_mem P h, add_neg_cancel_left]
  rw [AddSubgroup.index_eq_card]
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift g fun P Q h ↦
    hg P Q (QuotientAddGroup.leftRel_apply.1 h)) ⟨?_, ?_⟩)
  · intro p q hpq
    induction p using QuotientAddGroup.induction_on with | H P => ?_
    induction q using QuotientAddGroup.induction_on with | H Q => ?_
    exact QuotientAddGroup.eq.2 (hW.neg_add_mem_of_componentValue_eq (congrArg Subtype.val hpq))
  · rintro ⟨γ, hγr, hγ₁, hγ₂⟩
    rcases hγ₂.lt_or_eq with hlt | rfl
    · obtain ⟨P, hP⟩ := hW.exists_componentValue_eq hγr hγ₁ hlt
      exact ⟨(P : W.Point ⧸ W.nonsingularReduction v), Subtype.ext hP⟩
    · exact ⟨(0 : W.Point ⧸ W.nonsingularReduction v),
        Subtype.ext (componentValue_zero (v := v) (W := W) (α := α) (β := -W.a₁ - α))⟩
theorem index_nonsingularReduction_eq_of_tangentQuadratic_root
    [HenselianLocalRing v.valuationSubring] [W.IsElliptic] (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 0)
    (hb₂ : v W.b₂ = 1) {α : F} (hαr : α ^ 2 + W.a₁ * α - W.a₂ = 0)
    {ϖ : v.valuationSubring} (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ}) {n : ℕ}
    (hn : 0 < n) (h₆ : v W.a₆ = v (ϖ : F) ^ n) : (W.nonsingularReduction v).index = n := by
  have hϖ0 : (ϖ : F) ≠ 0 := by
    rintro h0
    rw [h0, map_zero, zero_pow hn.ne'] at h₆
    exact (splitNodal_of_isRoot (v := v) h₃ h₄ (by rw [h₆]; exact zero_lt_one) hb₂
      hαr).valuation_a₆_ne_zero h₆
  rw [index_nonsingularReduction_eq_natCard_of_tangentQuadratic_root h₃ h₄
      (h₆ ▸ pow_lt_one₀ zero_le (v.map_lt_one_of_maximalIdeal_eq_span hϖ) hn.ne') hb₂ hαr, h₆,
    v.natCard_range_inter_Ioc_pow hϖ hϖ0]
end Index
end WeierstrassCurve.Affine
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.TateAlgorithm
section
section
open _root_.IsLocalRing
open TauCeti.IsLocalRing (isUnit_iff_not_dvd mem_maximalIdeal_iff_dvd)
namespace WeierstrassCurve
private theorem exists_variableChange_of_isTateTerminal_I_of_hasTateTangentRoot {R : Type*}
    [CommRing R] [HenselianLocalRing R] {W : WeierstrassCurve R} {ϖ : R}
    (hϖ : maximalIdeal R = Ideal.span {ϖ}) {n : ℕ} (h : W.IsTateTerminal ϖ (.I (n + 1)))
    (hroot : W.HasTateTangentRoot ϖ) :
    ∃ C : VariableChange R, (C • W).a₃ = 0 ∧ (C • W).a₄ = 0 ∧ IsUnit (C • W).b₂ ∧
      (∃ α : R, α ^ 2 + (C • W).a₁ * α - (C • W).a₂ = 0) ∧
      ∃ w : Rˣ, (C • W).a₆ = ϖ ^ (n + 1) * w := by
  obtain ⟨h₃, h₄, h₆, hb₂, ⟨c, hc⟩, hn⟩ := isTateTerminal_I_add_one.1 h
  have hres {z : R} (hz : ϖ ∣ z) : residue R z = 0 :=
    (residue_eq_zero_iff _).2 ((mem_maximalIdeal_iff_dvd hϖ).2 hz)
  
  have hb₂' : IsUnit W.b₂ := (isUnit_iff_not_dvd hϖ).2 hb₂
  obtain ⟨r, t, hr, ht, e₃, e₄⟩ := W.exists_translate_a₃_eq_zero_and_a₄_eq_zero
    ((mem_maximalIdeal_iff_dvd hϖ).2 h₃) ((mem_maximalIdeal_iff_dvd hϖ).2 h₄) hb₂'
  set V := VariableChange.mk 1 r 0 t • W
  have hr0 : residue R r = 0 := (residue_eq_zero_iff _).2 hr
  have ht0 : residue R t = 0 := (residue_eq_zero_iff _).2 ht
  have hVb₂ : IsUnit V.b₂ := by
    rw [← residue_ne_zero_iff_isUnit]
    simpa [V, variableChange_b₂, hr0] using (residue_ne_zero_iff_isUnit _).2 hb₂'
  have hV₆ : residue R V.a₆ = 0 := by
    simp [V, variableChange_a₆, hr0, ht0, hres h₃, hres h₄, hres h₆]
  
  obtain ⟨t₀, ht₀⟩ := hasTateTangentRoot_def.1 hroot
  obtain ⟨α, hα, -⟩ := V.exists_tangentQuadratic_eq_zero hVb₂ (t₀ := t₀) <| by
    have h0 := hres ht₀
    rw [← residue_eq_zero_iff]
    simp only [map_sub, map_add, map_mul, map_pow] at h0
    simp [V, variableChange_a₁, variableChange_a₂, hr0]
    linear_combination h0
  
  have hc' : IsUnit c := (isUnit_iff_not_dvd hϖ).2 fun ⟨d, hd⟩ ↦ hn ⟨d, by rw [hc, hd]; ring⟩
  obtain ⟨u, hu⟩ := associated_a₆_Δ_of_a₃_eq_zero_of_a₄_eq_zero e₃ e₄
    ((residue_eq_zero_iff _).1 hV₆) hVb₂
  have hΔ : V.a₆ * u = ϖ ^ (n + 1) * c := hu.trans ((variableChange_translate_Δ ..).trans hc)
  refine ⟨_, e₃, e₄, hVb₂, ⟨α, hα⟩, (hc'.mul u⁻¹.isUnit).unit, ?_⟩
  rw [IsUnit.unit_spec]
  linear_combination (↑u⁻¹ : R) * hΔ - V.a₆ * u.mul_inv
namespace Affine
variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
  {W : Affine F} [IsIntegral v.valuationSubring W] [DecidableEq F]
theorem index_nonsingularReduction_eq_of_isTateTerminal_I_of_hasTateTangentRoot
    [HenselianLocalRing v.valuationSubring] {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ}) {n : ℕ}
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.I (n + 1)))
    (hroot : (integralModel v.valuationSubring W).HasTateTangentRoot ϖ) :
    (W.nonsingularReduction v).index = n + 1 := by
  obtain ⟨C, e₃, e₄, hb₂, ⟨α, hα⟩, w, e₆⟩ :=
    exists_variableChange_of_isTateTerminal_I_of_hasTateTangentRoot hϖ h hroot
  
  rw [← index_nonsingularReduction_baseChange_smul v C]
  have hW : integralModel v.valuationSubring (C.baseChange F • W) =
      C • integralModel v.valuationSubring W :=
    integralModel_baseChange_smul _ W C
  have : W.IsElliptic := ⟨by
    rw [← integralModel_Δ_eq v.valuationSubring, isUnit_iff_ne_zero, map_ne_zero_iff _
      (FaithfulSMul.algebraMap_injective _ F)]
    obtain ⟨-, -, -, -, -, hΔ⟩ := isTateTerminal_I_add_one.1 h
    exact fun h0 ↦ hΔ (h0 ▸ dvd_zero _)⟩
  refine index_nonsingularReduction_eq_of_tangentQuadratic_root (W := (C.baseChange F • W).toAffine)
    (α := α) ?_ ?_ ?_ ?_ hϖ n.succ_pos ?_
  · rw [← coe_integralModel_a₃ v, hW, e₃, ZeroMemClass.coe_zero]
  · rw [← coe_integralModel_a₄ v, hW, e₄, ZeroMemClass.coe_zero]
  · rw [← integralModel_b₂_eq v.valuationSubring, hW, ValuationSubring.algebraMap_apply]
    exact (Valuation.valuationSubring.integers v).one_of_isUnit hb₂
  · rw [← coe_integralModel_a₁ v, ← coe_integralModel_a₂ v, hW]
    simpa using congrArg Subtype.val hα
  · have hw : v ((w : v.valuationSubring) : F) = 1 :=
      (Valuation.valuationSubring.integers v).one_of_isUnit w.isUnit
    rw [← coe_integralModel_a₆ v, hW, e₆, MulMemClass.coe_mul, map_mul, hw, mul_one,
      SubmonoidClass.coe_pow, map_pow]
end Affine
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Bound
section
section
open _root_.IsLocalRing
open TauCeti.IsLocalRing (mem_maximalIdeal_iff_dvd)
namespace WeierstrassCurve.Affine
variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
section Terminal
variable {W : Affine F} [IsIntegral v.valuationSubring W] [DecidableEq F]
private theorem nonsingularReduction_eq_top_of_not_sq_dvd_Δ {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hΔ : ¬ ϖ ^ 2 ∣ (integralModel v.valuationSubring W).Δ) :
    W.nonsingularReduction v = ⊤ :=
  nonsingularReduction_eq_top_of_Δ_notMem v <| by
    rwa [hϖ, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
variable [HenselianLocalRing v.valuationSubring]
private theorem index_nonsingularReduction_bounds_of_isTateTerminal_IStar_zero
    {ϖ : v.valuationSubring} (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar 0)) :
    0 < (W.nonsingularReduction v).index ∧
      (W.nonsingularReduction v).index ≤ (TauCeti.ReductionSymbol.IStar 0).componentCount ∧
      ((∀ n, TauCeti.ReductionSymbol.IStar 0 = .I (n + 1) →
          ¬ (integralModel v.valuationSubring W).HasTateTangentRoot ϖ) →
        (W.nonsingularReduction v).index ≤ 4) := by
  classical
  obtain ⟨-, ⟨A₂, h₂⟩, -, ⟨A₄, h₄⟩, ⟨A₆, h₆⟩, -⟩ := isTateTerminal_IStar_zero.1 h
  rw [index_nonsingularReduction_eq_of_isTateTerminal_IStar_zero v hϖ h h₂ h₄ h₆]
  have hϖ0 : ϖ ≠ 0 := h.ne_zero (by simp)
  have hprime : Prime ϖ := by
    rw [← Ideal.span_singleton_prime hϖ0, ← hϖ]
    infer_instance
  have hcard := natCard_tateCubicRoots_le hprime (W := integralModel v.valuationSubring W)
  rw [natCard_tateCubicRoots_eq hϖ hϖ0 h₂ h₄ h₆] at hcard
  refine ⟨by omega, ?_, fun _ ↦ by omega⟩
  simp only [TauCeti.ReductionSymbol.componentCount_IStar]
  omega
private theorem index_nonsingularReduction_bounds {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ}) {s : TauCeti.ReductionSymbol}
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ s) :
    0 < (W.nonsingularReduction v).index ∧
      (W.nonsingularReduction v).index ≤ s.componentCount ∧
      ((∀ n, s = .I (n + 1) → ¬ (integralModel v.valuationSubring W).HasTateTangentRoot ϖ) →
        (W.nonsingularReduction v).index ≤ 4) := by
  classical
  set Wo := integralModel v.valuationSubring W
  
  have htop (hW : W.nonsingularReduction v = ⊤) (hm : 1 ≤ s.componentCount) :
      0 < (W.nonsingularReduction v).index ∧
        (W.nonsingularReduction v).index ≤ s.componentCount ∧
        ((∀ n, s = .I (n + 1) → ¬ Wo.HasTateTangentRoot ϖ) →
          (W.nonsingularReduction v).index ≤ 4) := by
    rw [hW, AddSubgroup.index_top]
    exact ⟨one_pos, hm, fun _ ↦ by norm_num⟩
  
  have hdvd {d : ℕ} (hd : (W.nonsingularReduction v).index ∣ d) (hd0 : 0 < d)
      (hm : d ≤ s.componentCount) (h4 : d ≤ 4) :
      0 < (W.nonsingularReduction v).index ∧
        (W.nonsingularReduction v).index ≤ s.componentCount ∧
        ((∀ n, s = .I (n + 1) → ¬ Wo.HasTateTangentRoot ϖ) →
          (W.nonsingularReduction v).index ≤ 4) := by
    have hle := Nat.le_of_dvd hd0 hd
    exact ⟨Nat.pos_of_dvd_of_pos hd hd0, hle.trans hm, fun _ ↦ hle.trans h4⟩
  rcases s with (_ | n) | _ | _ | _ | (_ | n) | _ | _ | _
  · 
    exact htop (nonsingularReduction_eq_top_of_not_sq_dvd_Δ v hϖ fun h2 ↦
      (isTateTerminal_I_zero.1 h) ((dvd_pow_self ϖ two_ne_zero).trans h2)) (by simp)
  · 
    obtain ⟨h₃, h₄, h₆, -, -, hn⟩ := isTateTerminal_I_add_one.1 h
    by_cases hroot : Wo.HasTateTangentRoot ϖ
    · rw [index_nonsingularReduction_eq_of_isTateTerminal_I_of_hasTateTangentRoot v hϖ h hroot]
      exact ⟨n.succ_pos, by simp, fun hs ↦ absurd hroot (hs n rfl)⟩
    · rcases n with _ | n
      · exact htop (nonsingularReduction_eq_top_of_not_sq_dvd_Δ v hϖ hn) (by simp)
      
      refine hdvd (index_nonsingularReduction_dvd_two_of_tangentQuadratic_no_roots v
        ((mem_maximalIdeal_iff_dvd hϖ).2 h₃) ((mem_maximalIdeal_iff_dvd hϖ).2 h₄)
        ((mem_maximalIdeal_iff_dvd hϖ).2 h₆) fun t ht ↦
          hroot ((hasTateTangentRoot_iff_exists_residue_root hϖ).2 ⟨t, ht⟩)) two_pos (by simp)
        (by norm_num)
  · 
    obtain ⟨-, h₃, h₄, h₆, h₆'⟩ := isTateTerminal_II.1 h
    refine htop (nonsingularReduction_eq_top_of_a₆_notMem v ((mem_maximalIdeal_iff_dvd hϖ).2 h₃)
      ((mem_maximalIdeal_iff_dvd hϖ).2 h₄) ((mem_maximalIdeal_iff_dvd hϖ).2 h₆) ?_) (by simp)
    rwa [hϖ, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  · exact hdvd (index_nonsingularReduction_dvd_two_of_isTateTerminal_III v hϖ h) two_pos
      (by simp) (by norm_num)
  · exact hdvd (index_nonsingularReduction_dvd_three_of_isTateTerminal_IV v hϖ h) three_pos
      (by simp) (by norm_num)
  · exact index_nonsingularReduction_bounds_of_isTateTerminal_IStar_zero v hϖ h
  · exact hdvd (index_nonsingularReduction_dvd_four_of_isTateTerminal_IStar v hϖ h) four_pos
      (by simp) le_rfl
  · exact hdvd (index_nonsingularReduction_dvd_three_of_isTateTerminal_IVStar v hϖ h) three_pos
      (by simp) (by norm_num)
  · exact hdvd (index_nonsingularReduction_dvd_two_of_isTateTerminal_IIIStar v hϖ h) two_pos
      (by simp) (by norm_num)
  · exact htop (nonsingularReduction_eq_top_of_isTateTerminal_IIStar v hϖ h) (by simp)
theorem finiteIndex_nonsingularReduction_of_isTateTerminal {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ}) {s : TauCeti.ReductionSymbol}
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ s) :
    (W.nonsingularReduction v).FiniteIndex :=
  ⟨(index_nonsingularReduction_bounds v hϖ h).1.ne'⟩
end Terminal
section Minimal
variable [IsDiscreteValuationRing v.valuationSubring]
  [PerfectField (ResidueField v.valuationSubring)] (E : WeierstrassCurve F) [E.IsElliptic]
  [IsMinimal v.valuationSubring E]
private theorem exists_isTateTerminal_integralModel_smul {ϖ : v.valuationSubring}
    (hϖ : Irreducible ϖ) :
    ∃ (C : VariableChange v.valuationSubring) (s : TauCeti.ReductionSymbol),
      (integralModel v.valuationSubring (C.baseChange F • E)).IsTateTerminal ϖ s := by
  set Eo := integralModel v.valuationSubring E
  have : IsMinimal v.valuationSubring (Eo.baseChange F) := by
    rw [baseChange_integralModel_eq]
    infer_instance
  have hΔ : Eo.Δ ≠ 0 := fun h0 ↦ E.isUnit_Δ.ne_zero <| by
    rw [← integralModel_Δ_eq v.valuationSubring E, h0, map_zero]
  obtain ⟨C, s, hC⟩ := exists_isTateTerminal (K := F) hϖ Eo hΔ
  exact ⟨C, s, by rwa [integralModel_baseChange_smul]⟩
variable [DecidableEq F] [HenselianLocalRing v.valuationSubring]
instance finiteIndex_nonsingularReduction : (E.toAffine.nonsingularReduction v).FiniteIndex := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible v.valuationSubring
  obtain ⟨C, s, hC⟩ := exists_isTateTerminal_integralModel_smul v E hϖ
  have := finiteIndex_nonsingularReduction_of_isTateTerminal v hϖ.maximalIdeal_eq hC
  exact ⟨by rw [← index_nonsingularReduction_baseChange_smul v C]; exact this.index_ne_zero⟩
end Minimal
end WeierstrassCurve.Affine
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FinitePoint
section
namespace WeierstrassCurve.Affine
variable {R : Type*} [CommRing R] [Finite R] (W : Affine R)
instance finite_point : Finite W.Point :=
  
  
  
  have : Finite (WithZero {xy : R × R // W.Nonsingular xy.1 xy.2}) :=
    inferInstanceAs (Finite (Option _))
  .of_equiv _ W.nonsingularPointEquiv.symm
end WeierstrassCurve.Affine
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Index
section
section
namespace WeierstrassCurve
open IsDedekindDomain IsLocalRing
variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
  (u : HeightOneSpectrum A)
private local instance : IsDiscreteValuationRing (Valuation.valuationSubring (Valued.v : Valuation (u.adicCompletion F) (WithZero (Multiplicative ℤ)))) :=
  inferInstanceAs (IsDiscreteValuationRing (u.adicCompletionIntegers F))
private local instance : HenselianLocalRing (Valuation.valuationSubring (Valued.v : Valuation (u.adicCompletion F) (WithZero (Multiplicative ℤ)))) := inferInstanceAs (HenselianLocalRing (u.adicCompletionIntegers F))
private local instance [Finite (A ⧸ u.asIdeal)] : Finite (ResidueField (Valuation.valuationSubring (Valued.v : Valuation (u.adicCompletion F) (WithZero (Multiplicative ℤ))))) :=
  inferInstanceAs (Finite (ResidueField (u.adicCompletionIntegers F)))
variable (C : WeierstrassCurve (u.adicCompletionIntegers F))
  [(C.baseChange (u.adicCompletion F)).IsElliptic]
private local instance [IsMinimal (u.adicCompletionIntegers F) (C.baseChange (u.adicCompletion F))] :
    IsMinimal (Valuation.valuationSubring (Valued.v : Valuation (u.adicCompletion F) (WithZero (Multiplicative ℤ)))) (C.baseChange (u.adicCompletion F)) :=
  inferInstanceAs (IsMinimal (u.adicCompletionIntegers F) (C.baseChange (u.adicCompletion F)))
open scoped Classical in
theorem relIndex_formalPointFiltration {j : ℕ} (hj : j ≠ 0) (k : ℕ) :
    (C.formalPointFiltration u (j + k)).relIndex (C.formalPointFiltration u j) =
      Nat.card (ResidueField (u.adicCompletionIntegers F)) ^ k := by
  rw [formalPointFiltration_def, formalPointFiltration_def,
    AddSubgroup.relIndex_map_map_of_injective _ _ (C.formalPointHomAdicCompletion_injective u),
    FormalGroupPoint.relIndex_filtration hj (Nat.le_add_right j k),
    TauCeti.IsDiscreteValuationRing.relIndex_maximalIdeal_pow_add]
open scoped Classical in
theorem index_range_nsmul_formalPointFiltration {n e k : ℕ}
    (hn : Ideal.span {(n : (u.adicCompletionIntegers F))} = maximalIdeal (u.adicCompletionIntegers F) ^ e) (hek : e < k) :
    (nsmulAddMonoidHom (α := C.formalPointFiltration u k) n).range.index =
      Nat.card (ResidueField (u.adicCompletionIntegers F)) ^ e := by
  rw [← AddSubgroup.addSubgroupOf_map_nsmulAddMonoidHom_eq_range,
    C.map_nsmul_formalPointFiltration u hn hek, ← AddSubgroup.relIndex,
    C.relIndex_formalPointFiltration u (by omega)]
open scoped Classical in
theorem index_formalPointFiltration_eq_mul_index_kerReduction (k : ℕ) :
    (C.formalPointFiltration u (k + 1)).index =
      Nat.card (ResidueField (u.adicCompletionIntegers F)) ^ k * (C.kerReduction u).index := by
  rw [← AddSubgroup.relIndex_mul_index (C.formalPointFiltration_le_kerReduction u (k + 1)),
    ← C.formalPointFiltration_one u, Nat.add_comm k 1,
    C.relIndex_formalPointFiltration u one_ne_zero k, C.formalPointFiltration_one u]
open scoped Classical in
instance finiteIndex_kerReduction [Finite (A ⧸ u.asIdeal)]
    [IsMinimal (u.adicCompletionIntegers F) (C.baseChange (u.adicCompletion F))] : (C.kerReduction u).FiniteIndex := by
  refine ⟨?_⟩
  rw [C.index_kerReduction u]
  exact mul_ne_zero Nat.card_pos.ne' AddSubgroup.FiniteIndex.index_ne_zero
open scoped Classical in
instance finiteIndex_formalPointFiltration [Finite (A ⧸ u.asIdeal)]
    [IsMinimal (u.adicCompletionIntegers F) (C.baseChange (u.adicCompletion F))] (k : ℕ) :
    (C.formalPointFiltration u k).FiniteIndex := by
  cases k with
  | zero => rw [C.formalPointFiltration_zero u]; infer_instance
  | succ k =>
    refine ⟨?_⟩
    rw [C.index_formalPointFiltration_eq_mul_index_kerReduction u]
    exact mul_ne_zero (pow_ne_zero _ Nat.card_pos.ne') AddSubgroup.FiniteIndex.index_ne_zero
end WeierstrassCurve
end
end

-- TauCeti.Algebra.Module.Torsion.Int
section
open Function
open scoped Pointwise
namespace TauCeti
theorem natCard_ker_nsmulAddMonoidHom_eq_natCard_torsionBy (M : Type*) [AddCommGroup M]
    (n : ℕ) :
    Nat.card (nsmulAddMonoidHom (α := M) n).ker =
      Nat.card (Submodule.torsionBy ℤ M n) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, Submodule.mem_torsionBy_iff,
      natCast_zsmul])
variable (n : ℕ) [NeZero n] (M : Type*) [AddCommGroup M]
end TauCeti
end

-- TauCeti.GroupTheory.Index.PrimaryComponent
section
namespace AddSubgroup
variable {G : Type*} [AddCommGroup G]
theorem finite_primaryComponent_of_injective (U : AddSubgroup G) [U.FiniteIndex] {n : ℕ}
    (hU : Function.Injective (fun x : U ↦ n • x)) :
    Finite (AddCommGroup.primaryComponent G n) := by
  refine Finite.of_injective (fun x ↦ ((x : G) : G ⧸ U)) fun x y h ↦ ?_
  obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp (sub_mem x.2 y.2)
  have : (⟨(x : G) - y, QuotientAddGroup.eq_iff_sub_mem.mp h⟩ : U) = 0 :=
    (smul_iterate (α := U) n k ▸ hU.iterate k) (Subtype.ext (by simpa using hk))
  exact Subtype.ext (sub_eq_zero.mp (congrArg Subtype.val this))
end AddSubgroup
namespace AddMonoidHom
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
end AddMonoidHom
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.NSmul
section
open IsDedekindDomain IsLocalRing
namespace WeierstrassCurve
variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
  (u : HeightOneSpectrum A) [Finite (A ⧸ u.asIdeal)]
section DividingN
open scoped Classical in
private theorem exists_finiteIndex_injective_nsmul_of_isMinimal
    {n e : ℕ} (C : WeierstrassCurve (u.adicCompletionIntegers F)) [(C.baseChange (u.adicCompletion F)).IsElliptic]
    [IsMinimal (u.adicCompletionIntegers F) (C.baseChange (u.adicCompletion F))]
    (hne : Ideal.span {(n : (u.adicCompletionIntegers F))} = (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F)) ^ e) :
    ∃ U : AddSubgroup (C.baseChange (u.adicCompletion F)).toAffine.Point, U.FiniteIndex ∧
      Function.Injective (fun P : U ↦ n • P) ∧
      (nsmulAddMonoidHom (α := U) n).range.index = Nat.card ((u.adicCompletionIntegers F) ⧸ Ideal.span {(n : (u.adicCompletionIntegers F))}) := by
  refine ⟨C.formalPointFiltration u (e + 1), inferInstance, ?_, ?_⟩
  · exact nsmul_formalPointFiltration_injective u C hne (Nat.lt_succ_self e)
  · rw [C.index_range_nsmul_formalPointFiltration u hne (Nat.lt_succ_self e), hne,
      TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]
end DividingN
variable (W : WeierstrassCurve (u.adicCompletion F)) [W.IsElliptic]
  [DecidableEq (u.adicCompletion F)] {n : ℕ}
theorem exists_finiteIndex_injective_nsmul (hn : (n : A) ≠ 0) :
    ∃ U : AddSubgroup W.toAffine.Point, U.FiniteIndex ∧ Function.Injective (fun P : U ↦ n • P) ∧
      (nsmulAddMonoidHom (α := U) n).range.index = Nat.card ((u.adicCompletionIntegers F) ⧸ Ideal.span {(n : (u.adicCompletionIntegers F))}) := by
  
  cases Subsingleton.elim ‹DecidableEq (u.adicCompletion F)› (fun a b ↦ Classical.propDecidable (a = b))
  classical
  obtain ⟨e, hne⟩ := u.exists_span_algebraMap_adicCompletionIntegers_eq_maximalIdeal_pow (K := F) hn
  rw [map_natCast] at hne
  
  have key : ∀ (W' : WeierstrassCurve (u.adicCompletion F)) [W'.IsElliptic] [IsMinimal (u.adicCompletionIntegers F) W'],
      ∃ U : AddSubgroup W'.toAffine.Point, U.FiniteIndex ∧
        Function.Injective (fun P : U ↦ n • P) ∧
        (nsmulAddMonoidHom (α := U) n).range.index =
          Nat.card ((u.adicCompletionIntegers F) ⧸ Ideal.span {(n : (u.adicCompletionIntegers F))}) := by
    intro W' _ _
    obtain ⟨C, rfl⟩ := (inferInstance : IsIntegral (u.adicCompletionIntegers F) W').integral
    exact exists_finiteIndex_injective_nsmul_of_isMinimal u C hne
  obtain ⟨V, hV⟩ := W.exists_isMinimal (u.adicCompletionIntegers F)
  obtain ⟨U, hU, hinj, hidx⟩ := key (V • W)
  
  let e := Affine.Point.addEquivVariableChange W V
  let φ := e.addSubgroupMap U
  refine ⟨U.map (e : (V • W).toAffine.Point →+ W.toAffine.Point),
    ⟨by rw [AddSubgroup.index_map_equiv]; exact hU.index_ne_zero⟩, ?_, ?_⟩
  · exact (φ.injective_nsmul_iff n).mp hinj
  · rw [← AddEquiv.index_range_nsmulAddMonoidHom φ, hidx]
theorem index_range_nsmul_eq_natCard_torsionBy_mul (hn : (n : A) ≠ 0) :
    (nsmulAddMonoidHom (α := W.toAffine.Point) n).range.index =
      Nat.card (Submodule.torsionBy ℤ W.toAffine.Point n) *
        Nat.card ((u.adicCompletionIntegers F) ⧸ Ideal.span {(n : (u.adicCompletionIntegers F))}) := by
  obtain ⟨U, _, hinj, hidx⟩ := W.exists_finiteIndex_injective_nsmul u hn
  have hkerU : (nsmulAddMonoidHom (α := U) n).ker = ⊥ :=
    (AddMonoidHom.ker_eq_bot_iff _).mpr hinj
  
  have h : (nsmulAddMonoidHom (α := W.toAffine.Point) n).range.index *
      Nat.card (nsmulAddMonoidHom (α := U) n).ker =
      Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) n).ker *
      (nsmulAddMonoidHom (α := U) n).range.index := by
    letI : (AddSubgroup.toSubgroup U).FiniteIndex := ⟨AddSubgroup.FiniteIndex.index_ne_zero (H := U)⟩
    exact Subgroup.index_range_pow_mul_card_ker (AddSubgroup.toSubgroup U) n
  rw [hkerU, AddSubgroup.card_bot, mul_one, hidx] at h
  rw [h, TauCeti.natCard_ker_nsmulAddMonoidHom_eq_natCard_torsionBy]
theorem finite_primaryComponent (hn : (n : A) ≠ 0) :
    Finite (AddCommGroup.primaryComponent W.toAffine.Point n) := by
  obtain ⟨U, _, hinj, -⟩ := W.exists_finiteIndex_injective_nsmul u hn
  exact U.finite_primaryComponent_of_injective hinj
end WeierstrassCurve
end

end
open IsDedekindDomain NumberField NumberField.InfinitePlace
open TauCeti
private theorem dyadic_field_units (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2 : (2 : F) ≠ 0) (u : Fˣ) (hn : ¬IsSquare u) :
    ∃ H : Subgroup Fˣ, H.index = 2 ∧ ∀ b : Fˣ, b ∈ H ↔ ∃ x y : F, (b : F) = x^2-(u:F)*y^2 :=
  ⟨quadraticNormSubgroup (u : F), quadraticNormSubgroup_index_eq_two_of_not_isSquare h2 hn,
   fun b => (hilbertSymbol_eq_one_iff_mem_quadraticNormSubgroup u b).symm.trans
      (hilbertSymbol_eq_one_iff u b)⟩
private theorem dyadic_field_norm (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) (hn : ¬IsSquare a) :
    ∃ H : Subgroup Fˣ, H.index = 2 ∧ ∀ b : Fˣ, b ∈ H ↔ ∃ x y : F, (b : F) = x^2-a*y^2 := by
  refine dyadic_field_units F h2 (Units.mk0 a ha) ?_
  rintro ⟨r, hr⟩
  exact hn ⟨(r : F), congrArg Units.val hr⟩
set_option maxHeartbeats 1200000 in
theorem dyadic_norm_aux : ∀ (K : Type) [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K)), (2 : 𝓞 K) ∈ p.asIdeal →
  let F := p.adicCompletion K;
  ∀ a : F, a ≠ 0 → ¬IsSquare a → ∃ H : Subgroup Fˣ, H.index = 2 ∧
    ∀ b : Fˣ, b ∈ H ↔ ∃ x y : F, (b : F) = x^2-a*y^2 := by
  intro K _ _ p hp
  haveI : Finite (𝓞 K ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  intro F a ha hn
  have h2 : (2 : F) ≠ 0 := by
    have h0 : algebraMap K F (2 : K) ≠ 0 := (map_ne_zero _).2 (by norm_num)
    simpa only [map_ofNat] using h0
  exact dyadic_field_norm F h2 a ha hn
namespace ManinKP.DischargeCasselsTau

open IsDedekindDomain NumberField 
open ValuativeRel

abbrev SqCl (F : Type*) [Field F] := Fˣ ⧸ (powMonoidHom 2 : Fˣ →* Fˣ).range
variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem natCard_adicCompletionIntegers_quot_two [Finite (𝓞 K ⧸ v.asIdeal)]
    (hn : ((2 : ℕ) : v.adicCompletion K) ≠ 0) :
    Nat.card (v.adicCompletionIntegers K ⧸
        Ideal.span {((2 : ℕ) : v.adicCompletionIntegers K)}) =
      Nat.card 𝓀[v.adicCompletion K] ^ TauCeti.natCastValuation (v.adicCompletion K) 2 hn := by
  let e : 𝒪[v.adicCompletion K] ≃+* v.adicCompletionIntegers K :=
    RingEquiv.subringCongr (show 𝒪[v.adicCompletion K] = (v.adicCompletionIntegers K).toSubring from by
      ext x
      rw [ValuationSubring.mem_toSubring, HeightOneSpectrum.mem_adicCompletionIntegers, Valuation.mem_integer_iff]
      exact (Valuation.vle_one_iff (ValuativeRel.valuation (v.adicCompletion K))).symm.trans
        (Valuation.vle_one_iff (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ)))))
  have hmap : Ideal.span {((2 : ℕ) : v.adicCompletionIntegers K)} =
      (Ideal.span {((2 : ℕ) : 𝒪[v.adicCompletion K])}).map (e : _ →+* _) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [Nat.card_congr (Ideal.quotientEquiv _ _ e hmap).toEquiv.symm,
    TauCeti.span_natCast_eq_maximalIdeal_pow (v.adicCompletion K) 2 hn,
    TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]

theorem natCard_sqCl_eq_four_mul [Finite (𝓞 K ⧸ v.asIdeal)] :
    Nat.card (SqCl (v.adicCompletion K)) =
      4 * Nat.card (v.adicCompletionIntegers K ⧸
        Ideal.span {((2 : ℕ) : v.adicCompletionIntegers K)}) := by
  have h2 : (2 : v.adicCompletion K) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap K (v.adicCompletion K))).2 (show (2:K) ≠ 0 by norm_num)
  have hn : ((2 : ℕ) : v.adicCompletion K) ≠ 0 := by exact_mod_cast h2
  rw [natCard_adicCompletionIntegers_quot_two v hn]
  rw [show Nat.card (SqCl (v.adicCompletion K)) =
      Nat.card (TauCeti.MultiplicativeSquareClassGroup (v.adicCompletion K)) from
    Nat.card_congr (QuotientGroup.quotientMulEquivOfEq
      (TauCeti.square_eq_range_powMonoidHom (G := (v.adicCompletion K)ˣ)).symm).toEquiv]
  exact TauCeti.card_squareClass h2

def TwoDivisionCount (F : Type*) [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    [W.IsElliptic] : Prop :=
  Finite (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker ∧
    4 * (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range.index =
      Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker * Nat.card (SqCl F)

theorem twoDivisionCount_adic [DecidableEq (v.adicCompletion K)]
    (W : WeierstrassCurve (v.adicCompletion K)) [W.IsElliptic] :
    TwoDivisionCount (v.adicCompletion K) W := by
  haveI : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  have hn : ((2 : ℕ) : 𝓞 K) ≠ 0 := by norm_num
  refine ⟨?_, ?_⟩
  · haveI := W.finite_primaryComponent v hn
    refine Finite.of_injective
      (fun x : (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker =>
        (⟨x.1, AddCommGroup.mem_primaryComponent.2 ⟨1, by
          have h : (2 : ℕ) • (x.1 : W.toAffine.Point) = 0 := AddMonoidHom.mem_ker.1 x.2
          simpa using h⟩⟩ :
          AddCommGroup.primaryComponent W.toAffine.Point 2)) ?_
    intro x y hxy
    exact Subtype.ext (Subtype.mk.inj hxy)
  · rw [W.index_range_nsmul_eq_natCard_torsionBy_mul v hn,
      ← TauCeti.natCard_ker_nsmulAddMonoidHom_eq_natCard_torsionBy, natCard_sqCl_eq_four_mul v]
    ring

theorem twodiv_aux : ∀ (K : Type) [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K)),
  let F := p.adicCompletion K;
  ∀ [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic],
    let g := nsmulAddMonoidHom (α := W.toAffine.Point) 2;
    Finite g.ker ∧ 4*g.range.index = Nat.card g.ker * Nat.card (Fˣ ⧸ (powMonoidHom 2 : Fˣ →* Fˣ).range) := fun _ _ _ p _ W _ => twoDivisionCount_adic p W
end ManinKP.DischargeCasselsTau

theorem OMA.solution : OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R2_H4_R1.H1 := ⟨ManinKP.DischargeCasselsTau.twodiv_aux,dyadic_norm_aux⟩
