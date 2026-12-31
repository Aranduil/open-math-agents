import OMAStatements.S_mo_306718
import Mathlib

/-!
Disproof of `OMA.S_mo_306718.main` (MathOverflow 306718):
The square-zero extension `A = R ⋉ (R³ / R·(x,y,z))` over `R = ℂ[x,y,z]` is a
finitely generated `ℂ`-algebra satisfying Serre's condition `(S₂)`, yet admits no
finitely generated `ℂ`-algebra `B` with a nonzerodivisor `b ∈ B` such that
`B / (b) ≃ₐ[ℂ] A` and `B[1/b]` is Cohen–Macaulay.

Credit: @kent234535
-/

open scoped ENat Pointwise TensorProduct

namespace MO306718Disproof

open OMA.S_mo_306718 (DepthAtLeast IsS2 IsCohenMacaulay)
open RingTheory.Sequence

/-! ## Section 1: Divisor obstruction algebra lemmas -/

section DivisorObstruction

variable {R B : Type*} [CommRing R] [CommRing B]

theorem scalar_mem (f : R →+* B) (u v w : B) (a x y z : R)
    (gen : ∀ t : B, ∃ i j k l, t = f i + f j * u + f k * v + f l * w)
    (rel : f a + f x * u + f y * v + f z * w = 0)
    (ker : ∀ i j k l, f i + f j * u + f k * v + f l * w = 0 →
      ∃ r, j = r * x) :
    a ∈ Ideal.span ({x, y, z} : Set R) := by
  obtain ⟨i, j, k, l, hu⟩ := gen (u * u)
  obtain ⟨m, n, p, q, hv⟩ := gen (v * u)
  obtain ⟨s, t, d, e, hw⟩ := gen (w * u)
  obtain ⟨r, hr⟩ := ker (x * i + y * m + z * s) (a + x * j + y * n + z * t)
    (x * k + y * p + z * d) (x * l + y * q + z * e) (by
      simp only [map_add, map_mul]
      calc
        _ = f a * u + f x * (f i + f j * u + f k * v + f l * w) +
          f y * (f m + f n * u + f p * v + f q * w) +
          f z * (f s + f t * u + f d * v + f e * w) := by ring
        _ = (f a + f x * u + f y * v + f z * w) * u := by rw [← hu, ← hv, ← hw]; ring
        _ = 0 := by rw [rel, zero_mul])
  apply Ideal.mem_span_insert.mpr
  refine ⟨r - j, -n * y + -t * z, Ideal.mem_span_pair.mpr ⟨-n, -t, rfl⟩, ?_⟩
  symm
  calc
    _ = r * x - (x * j + y * n + z * t) := by ring
    _ = a := by rw [← hr]; ring

theorem lift_presentation {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [IsNoetherian R M] [Module.Finite R N]
    (f : M →ₗ[R] N) (t : R) (ht : t ∈ Ideal.jacobson (⊥ : Ideal R))
    (reg : IsSMulRegular N t) (c : M)
    (gen : ∀ y, ∃ x z, f x + t • z = y)
    (rel : ∃ y, f c = t • y)
    (ker : ∀ x, f x = 0 → ∃ (r : R) (z : M), r • c + t • z = x) :
    Function.Surjective f ∧ ∃ w, f.ker = Submodule.span R {c - t • w} := by
  have hj : Ideal.span {t} ≤ Ideal.jacobson (⊥ : Ideal R) :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht)
  have hm : t ∈ Ideal.span ({t} : Set R) := Ideal.subset_span (by simp)
  have surj : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top hj
    intro y _
    obtain ⟨x, z, h⟩ := gen y
    exact Submodule.mem_sup.mpr ⟨f x, ⟨x, rfl⟩, t • z,
      Submodule.smul_mem_smul hm Submodule.mem_top, h⟩
  obtain ⟨y, hy⟩ := rel
  obtain ⟨w, rfl⟩ := surj y
  have hw : f (c - t • w) = 0 := by rw [map_sub, map_smul, hy, sub_self]
  refine ⟨surj, w, le_antisymm ?_
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr hw)))⟩
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (isNoetherian_def.mp ‹IsNoetherian R M› _) hj
  intro x hx
  change f x = 0 at hx
  obtain ⟨r, z, hz⟩ := ker x hx
  have he : r • (c - t • w) + t • (z + r • w) = x := by
    rw [smul_sub, smul_add, smul_comm t r w, add_comm (t • z), ← add_assoc, sub_add_cancel, hz]
  have hk : f (z + r • w) = 0 := by
    rw [← he, map_add, map_smul, hw, smul_zero, zero_add, map_smul] at hx
    exact reg (hx.trans (smul_zero t).symm)
  exact Submodule.mem_sup.mpr ⟨_, Submodule.mem_span_singleton.mpr ⟨r, rfl⟩,
    _, Submodule.smul_mem_smul hm (LinearMap.mem_ker.mpr hk), he⟩

end DivisorObstruction

/-! ## Section 2: Associated graded ring of a regular sequence & regular local ring properties -/

section RegularSeqGraded

open MvPolynomial

lemma weight_one_eq_sum {σ : Type*} (μ : σ →₀ ℕ) :
    (Finsupp.weight (1 : σ → ℕ)) μ = ∑ i ∈ μ.support, μ i := by
  simp [Finsupp.weight_apply, Finsupp.sum]

lemma coeff_rename_castSucc_eq_zero {R : Type*} [CommRing R] {d : ℕ}
    (G : MvPolynomial (Fin d) R) (ν : Fin (d + 1) →₀ ℕ) (hlast : ν (Fin.last d) ≠ 0) :
    (rename Fin.castSucc G).coeff ν = 0 := by
  rw [G.as_sum, map_sum, coeff_sum]
  apply Finset.sum_eq_zero
  intro μ _
  rw [rename_monomial, coeff_monomial, if_neg]
  intro h
  have h1 := congrArg (fun f : Fin (d + 1) →₀ ℕ => f (Fin.last d)) h
  rw [Finsupp.mapDomain_of_notMem_range] at h1
  · exact hlast h1.symm
  · rintro ⟨k, hk⟩
    exact (Fin.castSucc_lt_last k).ne hk

/-- Every element of `(span (range x)) ^ n` is the evaluation of a homogeneous polynomial of degree `n`. -/
lemma mem_pow_span_range_iff {R : Type*} [CommRing R] {d : ℕ} (x : Fin d → R) (n : ℕ) (a : R) :
    a ∈ (Ideal.span (Set.range x)) ^ n ↔
      ∃ F : MvPolynomial (Fin d) R, F.IsHomogeneous n ∧ aeval x F = a := by
  constructor
  · intro ha
    induction n generalizing a with
    | zero =>
      refine ⟨C a, isHomogeneous_C _ _, by simp⟩
    | succ n ih =>
      rw [pow_succ] at ha
      refine Submodule.mul_induction_on ha ?_ ?_
      · intro u hu v hv
        obtain ⟨F, hF, hFu⟩ := ih u hu
        rw [Ideal.mem_span_range_iff_exists_fun] at hv
        obtain ⟨c, hcv⟩ := hv
        refine ⟨F * ∑ i : Fin d, C (c i) * X i, ?_, ?_⟩
        · have h1 : (∑ i : Fin d, C (c i) * X i : MvPolynomial (Fin d) R).IsHomogeneous 1 := by
            apply IsHomogeneous.sum
            intro i _
            simpa using (isHomogeneous_C (Fin d) (c i)).mul (isHomogeneous_X R i)
          exact hF.mul h1
        · rw [map_mul, hFu, map_sum]
          simp [hcv]
      · intro u v ⟨F, hF, hFu⟩ ⟨G, hG, hGv⟩
        exact ⟨F + G, hF.add hG, by rw [map_add, hFu, hGv]⟩
  · rintro ⟨F, hF, rfl⟩
    rw [F.as_sum, map_sum]
    apply Ideal.sum_mem
    intro μ hμ
    rw [mem_support_iff] at hμ
    have hdeg : ∑ i ∈ μ.support, μ i = n := by
      rw [← weight_one_eq_sum]
      exact hF hμ
    rw [aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
    apply Ideal.mul_mem_left
    have hprod : (μ.prod fun i e => x i ^ e) ∈ (Ideal.span (Set.range x)) ^ (∑ i ∈ μ.support, μ i) := by
      rw [Finsupp.prod, ← Finset.prod_pow_eq_pow_sum]
      apply Ideal.prod_mem_prod
      intro i _
      exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) (μ i)
    rwa [hdeg] at hprod

lemma ideal_sup_pow_succ {R : Type*} [CommRing R] (I J : Ideal R) :
    ∀ n : ℕ, (I ⊔ J) ^ (n + 1) = I ^ (n + 1) ⊔ J * (I ⊔ J) ^ n
  | 0 => by simp
  | n + 1 => by
    have h1 : I ^ (n + 1) * I = I ^ (n + 2) := (pow_succ I (n + 1)).symm
    have h2 : I ^ (n + 1) * J ≤ J * (I ⊔ J) ^ (n + 1) := by
      rw [mul_comm]
      exact Ideal.mul_mono_right (Ideal.pow_right_mono le_sup_left _)
    have h3 : J * (I ⊔ J) ^ n * (I ⊔ J) = J * (I ⊔ J) ^ (n + 1) := by
      rw [mul_assoc, ← pow_succ]
    calc
      (I ⊔ J) ^ (n + 2) = (I ⊔ J) ^ (n + 1) * (I ⊔ J) := pow_succ _ _
      _ = (I ^ (n + 1) ⊔ J * (I ⊔ J) ^ n) * (I ⊔ J) := by rw [ideal_sup_pow_succ I J n]
      _ = I ^ (n + 1) * (I ⊔ J) ⊔ J * (I ⊔ J) ^ n * (I ⊔ J) := Submodule.sup_mul _ _ _
      _ = (I ^ (n + 1) * I ⊔ I ^ (n + 1) * J) ⊔ J * (I ⊔ J) ^ (n + 1) := by
        rw [Submodule.mul_sup, h3]
      _ = I ^ (n + 2) ⊔ (I ^ (n + 1) * J ⊔ J * (I ⊔ J) ^ (n + 1)) := by rw [h1, sup_assoc]
      _ = I ^ (n + 2) ⊔ J * (I ⊔ J) ^ (n + 1) := by rw [sup_eq_right.mpr h2]

lemma mem_span_singleton_mul_ideal {R : Type*} [CommRing R] {y : R} {J : Ideal R} {v : R}
    (hv : v ∈ Ideal.span {y} * J) : ∃ w ∈ J, y * w = v := by
  refine Submodule.mul_induction_on hv ?_ ?_
  · intro r hr w hw
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
    exact ⟨c * w, J.mul_mem_left c hw, by ring⟩
  · intro a b ⟨w₁, hw₁, h₁⟩ ⟨w₂, hw₂, h₂⟩
    exact ⟨w₁ + w₂, J.add_mem hw₁ hw₂, by rw [mul_add, h₁, h₂]⟩

lemma split_homog_last {R : Type*} [CommRing R] {d n : ℕ}
    (F : MvPolynomial (Fin (d + 1)) R) (hF : F.IsHomogeneous n) :
    ∃ (G : MvPolynomial (Fin d) R), G.IsHomogeneous n ∧
      (∀ μ : Fin d →₀ ℕ, G.coeff μ = F.coeff (μ.mapDomain Fin.castSucc)) ∧
      ((n = 0 ∧ F = rename Fin.castSucc G) ∨
        ∃ (m : ℕ) (H : MvPolynomial (Fin (d + 1)) R),
          n = m + 1 ∧ H.IsHomogeneous m ∧ F = rename Fin.castSucc G + X (Fin.last d) * H ∧
          ∀ ν : Fin (d + 1) →₀ ℕ,
            H.coeff ν = F.coeff (ν + Finsupp.single (Fin.last d) 1)) := by
  classical
  let s : Fin (d + 1) → MvPolynomial (Fin d) R :=
    Fin.snoc (α := fun _ => MvPolynomial (Fin d) R) (fun i : Fin d => X i) 0
  let G : MvPolynomial (Fin d) R := MvPolynomial.aeval s F
  have hs_cast : ∀ i : Fin d, s i.castSucc = X i := fun i => Fin.snoc_castSucc _ _ i
  have hs_last : s (Fin.last d) = 0 := Fin.snoc_last _ _
  have hG_coeff : ∀ μ : Fin d →₀ ℕ, G.coeff μ = F.coeff (μ.mapDomain Fin.castSucc) := by
    intro μ
    change (MvPolynomial.aeval s F).coeff μ = _
    conv_lhs => rw [F.as_sum, map_sum, coeff_sum]
    rw [Finset.sum_eq_single (μ.mapDomain Fin.castSucc)]
    · rw [aeval_monomial, algebraMap_eq]
      have hprod : (μ.mapDomain Fin.castSucc).prod (fun i e => s i ^ e) = monomial μ (1 : R) := by
        rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
        simp only [hs_cast, monomial_eq, map_one, one_mul, Finsupp.prod]
      rw [hprod, C_mul_monomial, mul_one, coeff_monomial, if_pos rfl]
    · intro ν _ hne
      rw [aeval_monomial, algebraMap_eq]
      by_cases hlast : ν (Fin.last d) = 0
      · have hprod : ν.prod (fun i e => s i ^ e) =
            monomial (Finsupp.equivFunOnFinite.symm (fun j : Fin d => ν j.castSucc)) (1 : R) := by
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_castSucc]
          simp only [hs_cast, hs_last, hlast, pow_zero, mul_one, monomial_eq,
            map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          rfl
        rw [hprod, C_mul_monomial, mul_one, coeff_monomial, if_neg]
        intro heq
        apply hne
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [hlast, Finsupp.mapDomain_of_notMem_range]
          rintro ⟨k, hk⟩
          exact (Fin.castSucc_lt_last k).ne hk
        · have := congrArg (fun f => f j) heq
          simpa [Finsupp.mapDomain_apply (Fin.castSucc_injective d)] using this
      · have h0 : ν.prod (fun i e => s i ^ e) = 0 := by
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_castSucc]
          simp [hs_last, zero_pow hlast]
        simp [h0]
    · intro hnot
      rw [mem_support_iff, not_not] at hnot
      simp [hnot]
  have hG_hom : G.IsHomogeneous n := by
    intro μ hμ
    rw [hG_coeff] at hμ
    have h1 := hF hμ
    rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp)] at h1
    simpa [Finsupp.weight_apply] using h1
  refine ⟨G, hG_hom, hG_coeff, ?_⟩
  cases n with
  | zero =>
    left
    refine ⟨rfl, ?_⟩
    ext ν
    by_cases hlast : ν (Fin.last d) = 0
    · let μ : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => ν j.castSucc)
      have hν : ν = μ.mapDomain Fin.castSucc := by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [hlast, Finsupp.mapDomain_of_notMem_range]
          rintro ⟨k, hk⟩
          exact (Fin.castSucc_lt_last k).ne hk
        · simp [μ, Finsupp.mapDomain_apply (Fin.castSucc_injective d)]
      rw [hν, coeff_rename_mapDomain _ (Fin.castSucc_injective d), hG_coeff]
    · have hF0 : F.coeff ν = 0 := by
        by_contra hne
        have hdeg := hF hne
        rw [weight_one_eq_sum] at hdeg
        have hle : ν (Fin.last d) ≤ ∑ i ∈ ν.support, ν i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hlast)
        omega
      rw [hF0, coeff_rename_castSucc_eq_zero G ν hlast]
  | succ m =>
    right
    let H : MvPolynomial (Fin (d + 1)) R :=
      ∑ ν ∈ F.support.filter (fun ν => 0 < ν (Fin.last d)),
        monomial (ν - Finsupp.single (Fin.last d) 1) (F.coeff ν)
    have hH_coeff : ∀ ν : Fin (d + 1) →₀ ℕ,
        H.coeff ν = F.coeff (ν + Finsupp.single (Fin.last d) 1) := by
      intro ν
      rw [coeff_sum]
      by_cases hmem : ν + Finsupp.single (Fin.last d) 1 ∈ F.support
      · rw [Finset.sum_eq_single (ν + Finsupp.single (Fin.last d) 1)]
        · rw [add_tsub_cancel_right, coeff_monomial, if_pos rfl]
        · intro τ hτ hne
          rw [Finset.mem_filter] at hτ
          rw [coeff_monomial, if_neg]
          intro heq
          apply hne
          rw [← heq]
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
            have := hτ.2; omega
          · simp [Fin.ne_of_lt (Fin.castSucc_lt_last j)]
        · intro hnot
          exfalso; apply hnot
          rw [Finset.mem_filter]; exact ⟨hmem, by simp⟩
      · rw [mem_support_iff, not_not] at hmem
        rw [hmem]
        apply Finset.sum_eq_zero
        intro τ hτ
        rw [Finset.mem_filter] at hτ
        rw [coeff_monomial, if_neg]
        intro heq
        have hτeq : τ = ν + Finsupp.single (Fin.last d) 1 := by
          rw [← heq]
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
            have := hτ.2; omega
          · simp [Fin.ne_of_lt (Fin.castSucc_lt_last j)]
        rw [hτeq, mem_support_iff] at hτ
        exact hτ.1 hmem
    have hH_hom : H.IsHomogeneous m := by
      intro ν hν
      rw [hH_coeff] at hν
      have hdeg := hF hν
      rw [map_add] at hdeg
      have h1 : (Finsupp.weight (1 : Fin (d + 1) → ℕ)) (Finsupp.single (Fin.last d) 1) = 1 := by
        simp [Finsupp.weight_apply]
      omega
    refine ⟨m, H, rfl, hH_hom, ?_, hH_coeff⟩
    ext ν
    rw [coeff_add, coeff_X_mul']
    by_cases hlast : ν (Fin.last d) = 0
    · let μ : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => ν j.castSucc)
      have hν : ν = μ.mapDomain Fin.castSucc := by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [hlast, Finsupp.mapDomain_of_notMem_range]
          rintro ⟨k, hk⟩; exact (Fin.castSucc_lt_last k).ne hk
        · simp [μ, Finsupp.mapDomain_apply (Fin.castSucc_injective d)]
      have hnot : Fin.last d ∉ ν.support := by
        rw [Finsupp.mem_support_iff, not_not]; exact hlast
      rw [if_neg hnot, add_zero, hν, coeff_rename_mapDomain _ (Fin.castSucc_injective d), hG_coeff]
    · have hmem : Fin.last d ∈ ν.support := Finsupp.mem_support_iff.mpr hlast
      rw [if_pos hmem, hH_coeff]
      have hadd : ν - Finsupp.single (Fin.last d) 1 + Finsupp.single (Fin.last d) 1 = ν := by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp; omega
        · simp [Fin.ne_of_lt (Fin.castSucc_lt_last j)]
      rw [hadd, coeff_rename_castSucc_eq_zero G ν hlast, zero_add]

lemma list_ofFn_succ_last {α : Type*} {d : ℕ} (x : Fin (d + 1) → α) :
    List.ofFn x = List.ofFn (x ∘ Fin.castSucc) ++ [x (Fin.last d)] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

lemma isWeaklyRegular_last_quot {R : Type*} [CommRing R] {d : ℕ} (x : Fin (d + 1) → R)
    (hreg : IsWeaklyRegular R (List.ofFn x)) :
    IsWeaklyRegular R (List.ofFn (x ∘ Fin.castSucc)) ∧
      ∀ a : R, x (Fin.last d) * a ∈ Ideal.span (Set.range (x ∘ Fin.castSucc)) →
        a ∈ Ideal.span (Set.range (x ∘ Fin.castSucc)) := by
  rw [list_ofFn_succ_last, isWeaklyRegular_append_iff] at hreg
  refine ⟨hreg.1, ?_⟩
  let I : Ideal R := Ideal.ofList (List.ofFn (x ∘ Fin.castSucc))
  have h1 : IsSMulRegular (R ⧸ (I • (⊤ : Ideal R))) (x (Fin.last d)) :=
    (isWeaklyRegular_singleton_iff _ _).mp hreg.2
  have hIT : I • (⊤ : Ideal R) = I := by simp
  have hof : I = Ideal.span (Set.range (x ∘ Fin.castSucc)) := by
    change Ideal.ofList (List.ofFn (x ∘ Fin.castSucc)) = _
    rw [Ideal.ofList]
    congr 1
    ext r
    simp [Set.mem_range]
  intro a ha
  rw [← hof] at ha ⊢
  rw [← hIT] at ha ⊢
  have hq : x (Fin.last d) • Submodule.Quotient.mk (p := I • (⊤ : Ideal R)) a = 0 := by
    change Submodule.Quotient.mk (p := I • (⊤ : Ideal R)) (x (Fin.last d) * a) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr ha
  have h0 : Submodule.Quotient.mk (p := I • (⊤ : Ideal R)) a = 0 :=
    h1 (hq.trans (smul_zero _).symm)
  exact (Submodule.Quotient.mk_eq_zero _).mp h0

/-- Core theorem: for any weakly regular sequence `x : Fin d → R` generating `I`, if a homogeneous
degree-`n` polynomial evaluates into `I^(n+1)`, then every coefficient lies in `I`. -/
theorem homog_eval_mem_pow_succ {R : Type*} [CommRing R] :
    ∀ {d : ℕ} (x : Fin d → R), IsWeaklyRegular R (List.ofFn x) →
      ∀ (n : ℕ) (F : MvPolynomial (Fin d) R), F.IsHomogeneous n →
        aeval x F ∈ (Ideal.span (Set.range x)) ^ (n + 1) →
        ∀ μ, F.coeff μ ∈ Ideal.span (Set.range x)
  | 0, x, _, n, F, hF, hmem => by
    intro μ
    have hI : Ideal.span (Set.range x) = ⊥ := by simp
    rw [hI] at hmem ⊢
    cases n with
    | zero =>
      have hμ0 : μ = 0 := by ext i; exact Fin.elim0 i
      subst hμ0
      have hFC : F = C (F.coeff 0) := by
        ext ν
        have hν0 : ν = 0 := by ext i; exact Fin.elim0 i
        subst hν0; simp
      rw [hFC, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at hmem
      simpa using hmem
    | succ m =>
      have hF0 : F.coeff μ = 0 := by
        by_contra hne
        have hdeg := hF hne
        have h0 : μ = 0 := by ext i; exact Fin.elim0 i
        subst h0
        simp [weight_one_eq_sum] at hdeg
      simp [hF0]
  | d + 1, x, hreg, n, F, hF, hmem => by
    obtain ⟨hreg', hyreg⟩ := isWeaklyRegular_last_quot x hreg
    let x' : Fin d → R := x ∘ Fin.castSucc
    let y : R := x (Fin.last d)
    let I' : Ideal R := Ideal.span (Set.range x')
    let I : Ideal R := Ideal.span (Set.range x)
    have hI_eq : I = I' ⊔ Ideal.span {y} := by
      dsimp [I, I', x', y]
      rw [← Ideal.span_union]
      congr 1
      ext r
      simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        exact Fin.lastCases (Or.inr rfl) (fun j => Or.inl ⟨j, rfl⟩) i
      · rintro (⟨j, rfl⟩ | rfl)
        · exact ⟨j.castSucc, rfl⟩
        · exact ⟨Fin.last d, rfl⟩
    have hy_pow : ∀ k : ℕ, ∀ a : R, y * a ∈ I' ^ k → a ∈ I' ^ k := by
      intro k
      induction k with
      | zero => intro a _; simp
      | succ k ih =>
        intro a ha
        have hak : a ∈ I' ^ k := ih a (Ideal.pow_le_pow_right (Nat.le_succ k) ha)
        obtain ⟨W, hW, rfl⟩ := (mem_pow_span_range_iff x' k a).mp hak
        have hyW : aeval x' (C y * W) ∈ I' ^ (k + 1) := by
          simpa [map_mul, aeval_C] using ha
        have hhom : (C y * W).IsHomogeneous k := by
          simpa using (isHomogeneous_C (Fin d) y).mul hW
        have hcoeffs := homog_eval_mem_pow_succ x' hreg' k (C y * W) hhom hyW
        have hW_mem : ∀ μ, W.coeff μ ∈ I' := fun μ =>
          hyreg (W.coeff μ) (by simpa [coeff_C_mul] using hcoeffs μ)
        rw [W.as_sum, map_sum]
        apply Ideal.sum_mem
        intro μ hμ
        rw [mem_support_iff] at hμ
        have hdeg : ∑ i ∈ μ.support, μ i = k := by
          rw [← weight_one_eq_sum]; exact hW hμ
        rw [aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply, pow_succ']
        apply Ideal.mul_mem_mul (hW_mem μ)
        have hprod : (μ.prod fun i e => x' i ^ e) ∈ I' ^ (∑ i ∈ μ.support, μ i) := by
          rw [Finsupp.prod, ← Finset.prod_pow_eq_pow_sum]
          apply Ideal.prod_mem_prod
          intro i _
          exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) (μ i)
        rwa [hdeg] at hprod
    have hy_colon : ∀ m : ℕ, ∀ z : R, y * z ∈ I ^ (m + 1) → z ∈ I ^ m := by
      intro m z hz
      rw [hI_eq, ideal_sup_pow_succ] at hz
      rw [Submodule.mem_sup] at hz
      obtain ⟨u, hu, v, hv, huv⟩ := hz
      obtain ⟨w, hw, rfl⟩ := mem_span_singleton_mul_ideal hv
      have hsub : y * (z - w) ∈ I' ^ (m + 1) := by
        have : y * (z - w) = u := by linear_combination -huv
        rw [this]; exact hu
      have hzw : z - w ∈ I' ^ (m + 1) := hy_pow (m + 1) (z - w) hsub
      have hzw' : z - w ∈ I ^ m :=
        (Ideal.pow_right_mono (hI_eq ▸ le_sup_left) m) (Ideal.pow_le_pow_right (Nat.le_succ m) hzw)
      have hw' : w ∈ I ^ m := by rwa [hI_eq]
      have : z = (z - w) + w := by ring
      rw [this]
      exact (I ^ m).add_mem hzw' hw'
    revert F
    induction n with
    | zero =>
      intro F hF hmem μ
      by_cases hμ0 : μ = 0
      · subst hμ0
        have hFC : F = C (F.coeff 0) := by
          ext ν
          by_cases hν0 : ν = 0
          · subst hν0; simp
          · rw [coeff_C, if_neg (Ne.symm hν0)]
            by_contra hne
            have hdeg := hF hne
            rw [weight_one_eq_sum] at hdeg
            obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hν0
            simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
            have hle : ν i ≤ ∑ j ∈ ν.support, ν j :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
            omega
        rw [hFC, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at hmem
        simpa using hmem
      · have hF0 : F.coeff μ = 0 := by
          by_contra hne
          have hdeg := hF hne
          rw [weight_one_eq_sum] at hdeg
          obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hμ0
          simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
          have hle : μ i ≤ ∑ j ∈ μ.support, μ j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
          omega
        simp [hF0]
    | succ m ih =>
      intro F hF hmem μ
      obtain ⟨G, hG, hG_coeff, hsplit⟩ := split_homog_last F hF
      rcases hsplit with ⟨h0, _⟩ | ⟨_, H, hm', hH, hFeq, hH_coeff⟩
      · omega
      · cases hm'
        have hFeval : aeval x F = aeval x' G + y * aeval x H := by
          rw [hFeq, map_add, map_mul, aeval_rename, aeval_X]
        have hmem' : aeval x' G + y * aeval x H ∈ I' ^ (m + 2) ⊔ Ideal.span {y} * I ^ (m + 1) := by
          rw [hFeval] at hmem
          have hEq : I ^ (m + 2) = I' ^ (m + 2) ⊔ Ideal.span {y} * I ^ (m + 1) := by
            conv_lhs => rw [hI_eq]
            rw [ideal_sup_pow_succ, ← hI_eq]
          rwa [← hEq]
        rw [Submodule.mem_sup] at hmem'
        obtain ⟨u, hu, v, hv, huv⟩ := hmem'
        obtain ⟨w, hw, rfl⟩ := mem_span_singleton_mul_ideal hv
        have hG_in : aeval x' G ∈ I' ^ (m + 1) :=
          (mem_pow_span_range_iff x' (m + 1) _).mpr ⟨G, hG, rfl⟩
        have hu_in : u ∈ I' ^ (m + 1) := Ideal.pow_le_pow_right (Nat.le_succ _) hu
        have hy_diff : y * (w - aeval x H) ∈ I' ^ (m + 1) := by
          have : y * (w - aeval x H) = aeval x' G - u := by linear_combination huv
          rw [this]
          exact (I' ^ (m + 1)).sub_mem hG_in hu_in
        have hdiff_in : w - aeval x H ∈ I' ^ (m + 1) := hy_pow (m + 1) _ hy_diff
        obtain ⟨W, hW, hWeval⟩ := (mem_pow_span_range_iff x' (m + 1) _).mp hdiff_in
        have hGW_eval : aeval x' (G - C y * W) ∈ I' ^ (m + 2) := by
          have : aeval x' (G - C y * W) = u := by
            rw [map_sub, map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, hWeval]
            linear_combination -huv
          rw [this]; exact hu
        have hGW_hom : (G - C y * W).IsHomogeneous (m + 1) := by
          apply hG.sub
          simpa using (isHomogeneous_C (Fin d) y).mul hW
        have hGW_coeffs := homog_eval_mem_pow_succ x' hreg' (m + 1) (G - C y * W) hGW_hom hGW_eval
        have hG_mem_I : ∀ ν, G.coeff ν ∈ I := by
          intro ν
          have h1 : G.coeff ν - y * W.coeff ν ∈ I' := by
            simpa [coeff_sub, coeff_C_mul] using hGW_coeffs ν
          have h1I : G.coeff ν - y * W.coeff ν ∈ I := (hI_eq ▸ le_sup_left) h1
          have h2I : y * W.coeff ν ∈ I :=
            Ideal.mul_mem_right _ I (Ideal.subset_span (Set.mem_range_self (Fin.last d)))
          have : G.coeff ν = (G.coeff ν - y * W.coeff ν) + y * W.coeff ν := by ring
          rw [this]
          exact I.add_mem h1I h2I
        have hG_pow : aeval x' G ∈ I ^ (m + 2) := by
          rw [G.as_sum, map_sum]
          apply Ideal.sum_mem
          intro ν hν
          rw [mem_support_iff] at hν
          have hdeg : ∑ i ∈ ν.support, ν i = m + 1 := by
            rw [← weight_one_eq_sum]; exact hG hν
          rw [aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply, pow_succ']
          apply Ideal.mul_mem_mul (hG_mem_I ν)
          have hprod : (ν.prod fun i e => x' i ^ e) ∈ I ^ (∑ i ∈ ν.support, ν i) := by
            rw [Finsupp.prod, ← Finset.prod_pow_eq_pow_sum]
            apply Ideal.prod_mem_prod
            intro i _
            exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i.castSucc)) (ν i)
          rwa [hdeg] at hprod
        have hyH_pow : y * aeval x H ∈ I ^ (m + 2) := by
          have : y * aeval x H = aeval x F - aeval x' G := by linear_combination -hFeval
          rw [this]
          exact (I ^ (m + 2)).sub_mem hmem hG_pow
        have hH_pow : aeval x H ∈ I ^ (m + 1) := hy_colon (m + 1) (aeval x H) hyH_pow
        have hH_mem_I : ∀ ν, H.coeff ν ∈ I := ih H hH hH_pow
        by_cases hlast : μ (Fin.last d) = 0
        · let μ' : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => μ j.castSucc)
          have hμ : μ = μ'.mapDomain Fin.castSucc := by
            ext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · rw [hlast, Finsupp.mapDomain_of_notMem_range]
              rintro ⟨k, hk⟩; exact (Fin.castSucc_lt_last k).ne hk
            · simp [μ', Finsupp.mapDomain_apply (Fin.castSucc_injective d)]
          rw [hμ, ← hG_coeff μ']
          exact hG_mem_I μ'
        · have hadd : (μ - Finsupp.single (Fin.last d) 1) + Finsupp.single (Fin.last d) 1 = μ := by
            ext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp; omega
            · simp [Fin.ne_of_lt (Fin.castSucc_lt_last j)]
          rw [← hadd, ← hH_coeff]
          exact hH_mem_I _

/- Consequences of `homog_eval_mem_pow_succ` for a Noetherian local ring whose maximal ideal is
generated by a regular sequence `x : Fin d → R`. -/
section LocalRegular

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
variable {d : ℕ} (x : Fin d → R)

private lemma exists_ord_of_ne_zero {a : R} (ha : a ≠ 0) :
    ∃ n : ℕ, a ∈ (IsLocalRing.maximalIdeal R) ^ n ∧ a ∉ (IsLocalRing.maximalIdeal R) ^ (n + 1) := by
  have hbot : ⨅ n : ℕ, (IsLocalRing.maximalIdeal R) ^ n = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal R)
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hex : ∃ n : ℕ, a ∉ (IsLocalRing.maximalIdeal R) ^ n := by
    by_contra hall
    push Not at hall
    have : a ∈ ⨅ n : ℕ, (IsLocalRing.maximalIdeal R) ^ n := Ideal.mem_iInf.mpr hall
    rw [hbot] at this
    exact ha this
  classical
  let k := Nat.find hex
  have hk_not : a ∉ (IsLocalRing.maximalIdeal R) ^ k := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero, Ideal.one_eq_top] at hk_not
    exact hk_not Submodule.mem_top
  refine ⟨k - 1, ?_, ?_⟩
  · have hlt : k - 1 < k := by omega
    exact Classical.not_not.mp (Nat.find_min hex hlt)
  · rwa [Nat.sub_add_cancel hk_pos]

omit [IsNoetherianRing R] in
private lemma map_homog_ne_zero_of_notMem
    (hm : IsLocalRing.maximalIdeal R = Ideal.span (Set.range x))
    {n : ℕ} {F : MvPolynomial (Fin d) R}
    (hF : F.IsHomogeneous n) (hnot : aeval x F ∉ (IsLocalRing.maximalIdeal R) ^ (n + 1)) :
    MvPolynomial.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)) F ≠ 0 := by
  intro h0
  apply hnot
  rw [hm]
  rw [F.as_sum, map_sum]
  apply Ideal.sum_mem
  intro μ hμ
  rw [mem_support_iff] at hμ
  have hdeg : ∑ i ∈ μ.support, μ i = n := by
    rw [← weight_one_eq_sum]; exact hF hμ
  have hcoeff : F.coeff μ ∈ Ideal.span (Set.range x) := by
    rw [← hm, ← Ideal.Quotient.eq_zero_iff_mem]
    have := congrArg (MvPolynomial.coeff μ) h0
    simpa [coeff_map] using this
  rw [aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply, pow_succ']
  apply Ideal.mul_mem_mul hcoeff
  have hprod : (μ.prod fun i e => x i ^ e) ∈ (Ideal.span (Set.range x)) ^ (∑ i ∈ μ.support, μ i) := by
    rw [Finsupp.prod, ← Finset.prod_pow_eq_pow_sum]
    apply Ideal.prod_mem_prod
    intro i _
    exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) (μ i)
  rwa [hdeg] at hprod

omit [IsNoetherianRing R] in
private lemma map_homog_eq_zero_iff
    (hm : IsLocalRing.maximalIdeal R = Ideal.span (Set.range x))
    (hreg : IsWeaklyRegular R (List.ofFn x))
    {n : ℕ} {F : MvPolynomial (Fin d) R} (hF : F.IsHomogeneous n) :
    MvPolynomial.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)) F = 0 ↔
      aeval x F ∈ (IsLocalRing.maximalIdeal R) ^ (n + 1) := by
  constructor
  · intro h0
    by_contra hnot
    exact map_homog_ne_zero_of_notMem x hm hF hnot h0
  · intro hmem
    rw [hm] at hmem
    have hc := homog_eval_mem_pow_succ x hreg n F hF hmem
    ext μ
    rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem, hm]
    exact hc μ

theorem isDomain_of_regular_maximalIdeal
    (hm : IsLocalRing.maximalIdeal R = Ideal.span (Set.range x))
    (hreg : IsWeaklyRegular R (List.ofFn x)) : IsDomain R := by
  let : Field (R ⧸ IsLocalRing.maximalIdeal R) := Ideal.Quotient.field _
  have : NoZeroDivisors R := ⟨fun {a b} hab => by
    by_contra hne
    push Not at hne
    obtain ⟨ha, hb⟩ := hne
    obtain ⟨m, ham, ham'⟩ := exists_ord_of_ne_zero ha
    obtain ⟨n, hbn, hbn'⟩ := exists_ord_of_ne_zero hb
    rw [hm] at ham hbn
    obtain ⟨F, hF, rfl⟩ := (mem_pow_span_range_iff x m a).mp ham
    obtain ⟨G, hG, rfl⟩ := (mem_pow_span_range_iff x n b).mp hbn
    have hF0 : MvPolynomial.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)) F ≠ 0 :=
      map_homog_ne_zero_of_notMem x hm hF ham'
    have hG0 : MvPolynomial.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)) G ≠ 0 :=
      map_homog_ne_zero_of_notMem x hm hG hbn'
    have hFG0 : MvPolynomial.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)) (F * G) ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero hF0 hG0
    have hFG_mem : aeval x (F * G) ∈ (IsLocalRing.maximalIdeal R) ^ (m + n + 1) := by
      rw [map_mul, hab]
      exact Ideal.zero_mem _
    exact hFG0 ((map_homog_eq_zero_iff x hm hreg (hF.mul hG)).mpr hFG_mem)⟩
  exact NoZeroDivisors.to_isDomain R

omit [IsNoetherianRing R] in
private lemma exists_homog_lift {n : ℕ} (P : MvPolynomial (Fin d) (R ⧸ IsLocalRing.maximalIdeal R))
    (hP : P.IsHomogeneous n) :
    ∃ F : MvPolynomial (Fin d) R, F.IsHomogeneous n ∧
      MvPolynomial.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)) F = P := by
  classical
  let s : (R ⧸ IsLocalRing.maximalIdeal R) → R := fun q =>
    if q = 0 then 0 else Classical.choose (Ideal.Quotient.mk_surjective q)
  have hs : ∀ q, Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (s q) = q := by
    intro q
    by_cases hq : q = 0
    · simp [s, hq]
    · simp only [s, hq, ↓reduceIte]
      exact Classical.choose_spec (Ideal.Quotient.mk_surjective q)
  let F : MvPolynomial (Fin d) R := ∑ μ ∈ P.support, monomial μ (s (P.coeff μ))
  have hF_coeff : ∀ μ, F.coeff μ = if μ ∈ P.support then s (P.coeff μ) else 0 := by
    intro μ
    rw [coeff_sum]
    by_cases hmem : μ ∈ P.support
    · rw [if_pos hmem, Finset.sum_eq_single μ]
      · simp
      · intro ν _ hne; rw [coeff_monomial, if_neg hne]
      · intro hnot; exact absurd hmem hnot
    · rw [if_neg hmem]
      apply Finset.sum_eq_zero
      intro ν hν
      rw [coeff_monomial, if_neg]
      rintro rfl; exact hmem hν
  refine ⟨F, ?_, ?_⟩
  · intro μ hμ
    rw [hF_coeff] at hμ
    by_cases hmem : μ ∈ P.support
    · exact hP (mem_support_iff.mp hmem)
    · rw [if_neg hmem] at hμ; exact absurd rfl hμ
  · ext μ
    rw [coeff_map, hF_coeff]
    by_cases hmem : μ ∈ P.support
    · rw [if_pos hmem, hs]
    · rw [if_neg hmem, map_zero]
      exact (not_not.mp (mem_support_iff.not.mp hmem)).symm

/-- Krull intersection for a quotient `R ⧸ I` in a Noetherian local ring. -/
lemma mem_ideal_of_forall_mem_sup_pow (I : Ideal R) (a : R)
    (h : ∀ k : ℕ, a ∈ I ⊔ (IsLocalRing.maximalIdeal R) ^ k) : a ∈ I := by
  have hbot : ⨅ k : ℕ, (IsLocalRing.maximalIdeal R) ^ k • (⊤ : Submodule R (R ⧸ I)) = ⊥ :=
    Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (IsLocalRing.maximalIdeal R)
      (IsLocalRing.maximalIdeal_le_jacobson ⊥)
  have hmem : Ideal.Quotient.mk I a ∈ ⨅ k : ℕ, (IsLocalRing.maximalIdeal R) ^ k • (⊤ : Submodule R (R ⧸ I)) := by
    rw [Submodule.mem_iInf]
    intro k
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (h k)
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hu, zero_add]
    have : Ideal.Quotient.mk I v = v • (1 : R ⧸ I) := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [this]
    exact Submodule.smul_mem_smul hv Submodule.mem_top
  rw [hbot, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem
  exact hmem

/-- UFD divisibility from persistent power divisibility in a UFD. -/
private lemma ufd_dvd_of_pow_dvd {U : Type*} [CommRing U] [IsDomain U] [UniqueFactorizationMonoid U]
    {D A B : U} (hD : D ≠ 0) (h : ∀ k : ℕ, B ^ k ∣ D * A ^ k) : B ∣ A := by
  by_cases hA : A = 0
  · simp [hA]
  by_cases hB : B = 0
  · have h1 := h 1
    simp only [hB, pow_one, zero_dvd_iff] at h1
    exact absurd h1 (mul_ne_zero hD hA)
  · classical
    let := UniqueFactorizationMonoid.strongNormalizationMonoid (α := U)
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hB hA,
      Multiset.le_iff_count]
    intro p
    by_contra hlt
    push Not at hlt
    let cB := Multiset.count p (UniqueFactorizationMonoid.normalizedFactors B)
    let cA := Multiset.count p (UniqueFactorizationMonoid.normalizedFactors A)
    let cD := Multiset.count p (UniqueFactorizationMonoid.normalizedFactors D)
    have hlt' : cA < cB := hlt
    let k := cD + 1
    have hk_eq : k = cD + 1 := rfl
    have hle := Multiset.le_iff_count.mp
      ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (pow_ne_zero k hB) (mul_ne_zero hD (pow_ne_zero k hA))).mp (h k)) p
    have hBpow : Multiset.count p (UniqueFactorizationMonoid.normalizedFactors (B ^ k)) = k * cB := by
      rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul]
    have hDA : Multiset.count p (UniqueFactorizationMonoid.normalizedFactors (D * A ^ k)) = cD + k * cA := by
      rw [UniqueFactorizationMonoid.normalizedFactors_mul hD (pow_ne_zero k hA),
        Multiset.count_add, UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul]
    rw [hBpow, hDA] at hle
    have : k * cB ≥ k * (cA + 1) := Nat.mul_le_mul_left k hlt'
    nlinarith

/-- If `pB` (homog deg `nB`) divides `pr` (homog deg `N`) in `MvPolynomial (Fin d) K`, then
`nB ≤ N` and `pB * pQ.homogeneousComponent (N - nB) = pr`. -/
private lemma homog_dvd_homog {K : Type*} [Field K] {nB N : ℕ}
    {pB pr : MvPolynomial (Fin d) K}
    (hpB_hom : pB.IsHomogeneous nB) (hpr_hom : pr.IsHomogeneous N)
    (hpB : pB ≠ 0) (hpr : pr ≠ 0) (hdiv : pB ∣ pr) :
    nB ≤ N ∧ ∃ pQ' : MvPolynomial (Fin d) K, pQ'.IsHomogeneous (N - nB) ∧ pB * pQ' = pr := by
  classical
  obtain ⟨pQ, hpQ⟩ := hdiv
  have hpQ0 : pQ ≠ 0 := fun h0 => hpr (by simp [hpQ, h0])
  have hdeg_le : nB ≤ N := by
    have htdB : pB.totalDegree = nB := hpB_hom.totalDegree hpB
    have htdr : pr.totalDegree = N := hpr_hom.totalDegree hpr
    have hle : pB.totalDegree ≤ (pB * pQ).totalDegree := by
      rw [MvPolynomial.totalDegree_mul_of_isDomain hpB hpQ0]
      omega
    rw [← hpQ, htdB, htdr] at hle
    exact hle
  let pQ' := pQ.homogeneousComponent (N - nB)
  have hpQ'_hom : pQ'.IsHomogeneous (N - nB) := homogeneousComponent_isHomogeneous (N - nB) pQ
  refine ⟨hdeg_le, pQ', hpQ'_hom, ?_⟩
  ext μ
  by_cases hdeg : (Finsupp.weight (1 : Fin d → ℕ)) μ = N
  · rw [hpQ, coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro ⟨a, b⟩ hab
    have hab' : a + b = μ := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    by_cases ha0 : pB.coeff a = 0
    · simp [ha0]
    · have hwa : (Finsupp.weight (1 : Fin d → ℕ)) a = nB := hpB_hom ha0
      have hwb : (Finsupp.weight (1 : Fin d → ℕ)) b = N - nB := by
        have hsum : (Finsupp.weight (1 : Fin d → ℕ)) a + (Finsupp.weight (1 : Fin d → ℕ)) b = N := by
          rw [← map_add, hab', hdeg]
        omega
      have hwb' : b.degree = N - nB := (weight_one_eq_sum b).symm.trans hwb
      congr 1
      dsimp only
      rw [coeff_homogeneousComponent, if_pos hwb']
  · have hpr0 : pr.coeff μ = 0 := by
      by_contra hne; exact hdeg (hpr_hom hne)
    have hmul_hom : (pB * pQ').IsHomogeneous N := by
      have := hpB_hom.mul hpQ'_hom
      rwa [Nat.add_sub_of_le hdeg_le] at this
    have hmul0 : (pB * pQ').coeff μ = 0 := by
      by_contra hne; exact hdeg (hmul_hom hne)
    rw [hmul0, hpr0]

/-- If `a, b ∈ R` with `b ≠ 0`, and there is nonzero `D` with `b^k ∣ D * a^k` for all `k`,
then `b ∣ a` in `R`. -/
lemma dvd_of_exists_conductor
    (hm : IsLocalRing.maximalIdeal R = Ideal.span (Set.range x))
    (hreg : IsWeaklyRegular R (List.ofFn x))
    {a b D : R} (hb : b ≠ 0) (hD : D ≠ 0)
    (h : ∀ k : ℕ, b ^ k ∣ D * a ^ k) : b ∣ a := by
  have : IsDomain R := isDomain_of_regular_maximalIdeal x hm hreg
  let : Field (R ⧸ IsLocalRing.maximalIdeal R) := Ideal.Quotient.field _
  have hmem : a ∈ Ideal.span {b} := by
    apply mem_ideal_of_forall_mem_sup_pow
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      obtain ⟨u, hu, r, hr, har⟩ := Submodule.mem_sup.mp ih
      obtain ⟨q₀, rfl⟩ := Ideal.mem_span_singleton.mp hu
      have hr_cond : ∀ k : ℕ, b ^ k ∣ D * r ^ k := by
        intro k
        have hreq : r = a - b * q₀ := by linear_combination har
        rw [hreq, sub_eq_add_neg, add_pow, Finset.mul_sum]
        apply Finset.dvd_sum
        intro j hj
        have hjle : j ≤ k := Finset.mem_range_succ_iff.mp hj
        obtain ⟨c, hc⟩ := h j
        have hdvd1 : b ^ j ∣ D * a ^ j := ⟨c, hc⟩
        have hdvd2 : b ^ (k - j) ∣ (- (b * q₀)) ^ (k - j) := by
          rw [neg_eq_neg_one_mul, mul_pow, mul_pow]
          exact ⟨(-1) ^ (k - j) * q₀ ^ (k - j), by ring⟩
        have hmul := mul_dvd_mul hdvd1 hdvd2
        rw [← pow_add, Nat.add_sub_of_le hjle] at hmul
        refine hmul.trans ⟨(k.choose j : R), by ring⟩
      by_cases hr_next : r ∈ (IsLocalRing.maximalIdeal R) ^ (N + 1)
      · exact Submodule.mem_sup.mpr ⟨b * q₀, Ideal.mem_span_singleton.mpr ⟨q₀, rfl⟩, r, hr_next, har⟩
      · have hr_ne : r ≠ 0 := fun h0 => hr_next (h0 ▸ Ideal.zero_mem _)
        obtain ⟨nB, hBn, hBn'⟩ := exists_ord_of_ne_zero hb
        obtain ⟨nD, hDn, hDn'⟩ := exists_ord_of_ne_zero hD
        rw [hm] at hr hBn hDn
        obtain ⟨Fr, hFr, hFre⟩ := (mem_pow_span_range_iff x N r).mp hr
        obtain ⟨FB, hFB, hFBe⟩ := (mem_pow_span_range_iff x nB b).mp hBn
        obtain ⟨FD, hFD, hFDe⟩ := (mem_pow_span_range_iff x nD D).mp hDn
        let π := Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)
        let pr := MvPolynomial.map π Fr
        let pB := MvPolynomial.map π FB
        let pD := MvPolynomial.map π FD
        have hpD : pD ≠ 0 := map_homog_ne_zero_of_notMem x hm hFD (hFDe ▸ hDn')
        have hpB : pB ≠ 0 := map_homog_ne_zero_of_notMem x hm hFB (hFBe ▸ hBn')
        have hpr : pr ≠ 0 := map_homog_ne_zero_of_notMem x hm hFr (hFre ▸ hr_next)
        have hpow_dvd : ∀ k : ℕ, pB ^ k ∣ pD * pr ^ k := by
          intro k
          obtain ⟨ck, hck⟩ := hr_cond k
          by_cases hck0 : ck = 0
          · exfalso
            rw [hck0, mul_zero] at hck
            exact mul_ne_zero hD (pow_ne_zero k hr_ne) hck
          · obtain ⟨nC, hCn, hCn'⟩ := exists_ord_of_ne_zero hck0
            rw [hm] at hCn
            obtain ⟨FC, hFC, hFCe⟩ := (mem_pow_span_range_iff x nC ck).mp hCn
            let pC := MvPolynomial.map π FC
            have hpC : pC ≠ 0 := map_homog_ne_zero_of_notMem x hm hFC (hFCe ▸ hCn')
            have hLHS_hom : (FD * Fr ^ k).IsHomogeneous (nD + k * N) := by
              have h1 := hFr.pow k
              simpa [Nat.mul_comm] using hFD.mul h1
            have hRHS_hom : (FB ^ k * FC).IsHomogeneous (k * nB + nC) := by
              have h1 := hFB.pow k
              simpa [Nat.mul_comm] using h1.mul hFC
            have hLHS_ne : aeval x (FD * Fr ^ k) ∉ (IsLocalRing.maximalIdeal R) ^ (nD + k * N + 1) := by
              intro hmem1
              have := (map_homog_eq_zero_iff x hm hreg hLHS_hom).mpr hmem1
              rw [map_mul, map_pow] at this
              exact mul_ne_zero hpD (pow_ne_zero k hpr) this
            have hRHS_ne : aeval x (FB ^ k * FC) ∉ (IsLocalRing.maximalIdeal R) ^ (k * nB + nC + 1) := by
              intro hmem1
              have := (map_homog_eq_zero_iff x hm hreg hRHS_hom).mpr hmem1
              rw [map_mul, map_pow] at this
              exact mul_ne_zero (pow_ne_zero k hpB) hpC this
            have heval_eq : aeval x (FD * Fr ^ k) = aeval x (FB ^ k * FC) := by
              simp only [map_mul, map_pow, hFDe, hFre, hFBe, hFCe, hck]
            have hdeg_eq : nD + k * N = k * nB + nC := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · apply hLHS_ne
                rw [heval_eq]
                exact Ideal.pow_le_pow_right hlt
                  (hm.symm ▸ (mem_pow_span_range_iff x _ _).mpr ⟨FB ^ k * FC, hRHS_hom, rfl⟩)
              · apply hRHS_ne
                rw [← heval_eq]
                exact Ideal.pow_le_pow_right hgt
                  (hm.symm ▸ (mem_pow_span_range_iff x _ _).mpr ⟨FD * Fr ^ k, hLHS_hom, rfl⟩)
            have hdiff_hom : (FD * Fr ^ k - FB ^ k * FC).IsHomogeneous (nD + k * N) :=
              hLHS_hom.sub (hdeg_eq ▸ hRHS_hom)
            have hdiff_eval : aeval x (FD * Fr ^ k - FB ^ k * FC) ∈ (IsLocalRing.maximalIdeal R) ^ (nD + k * N + 1) := by
              rw [map_sub, heval_eq, sub_self]; exact Ideal.zero_mem _
            have hmap0 := (map_homog_eq_zero_iff x hm hreg hdiff_hom).mpr hdiff_eval
            rw [map_sub, map_mul, map_mul, map_pow, map_pow, sub_eq_zero] at hmap0
            exact ⟨pC, hmap0⟩
        have hdiv : pB ∣ pr := ufd_dvd_of_pow_dvd hpD hpow_dvd
        obtain ⟨hdeg_le, pQ', hpQ'_hom, hpQ'_eq⟩ := homog_dvd_homog (hFB.map π) (hFr.map π) hpB hpr hdiv
        obtain ⟨FQ, hFQ, hFQ_map⟩ := exists_homog_lift (R := R) (d := d) pQ' hpQ'_hom
        have hdiff_hom : (Fr - FB * FQ).IsHomogeneous N := by
          have := hFB.mul hFQ
          rw [Nat.add_sub_of_le hdeg_le] at this
          exact hFr.sub this
        have hdiff_map : MvPolynomial.map π (Fr - FB * FQ) = 0 := by
          rw [map_sub, map_mul, hFQ_map, sub_eq_zero]
          exact hpQ'_eq.symm
        have hdiff_mem : aeval x (Fr - FB * FQ) ∈ (IsLocalRing.maximalIdeal R) ^ (N + 1) :=
          (map_homog_eq_zero_iff x hm hreg hdiff_hom).mp hdiff_map
        have hdiff_eq : aeval x (Fr - FB * FQ) = r - b * aeval x FQ := by
          simp [map_sub, map_mul, hFre, hFBe]
        rw [hdiff_eq] at hdiff_mem
        refine Submodule.mem_sup.mpr ⟨b * (q₀ + aeval x FQ),
          Ideal.mem_span_singleton.mpr ⟨q₀ + aeval x FQ, rfl⟩,
          r - b * aeval x FQ, hdiff_mem, ?_⟩
        linear_combination har
  exact Ideal.mem_span_singleton.mp hmem

theorem isIntegrallyClosed_of_regular_maximalIdeal
    (hm : IsLocalRing.maximalIdeal R = Ideal.span (Set.range x))
    (hreg : IsWeaklyRegular R (List.ofFn x)) :
    let : IsDomain R := isDomain_of_regular_maximalIdeal x hm hreg
    IsIntegrallyClosed R := by
  have : IsDomain R := isDomain_of_regular_maximalIdeal x hm hreg
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro z hz
  obtain ⟨a, b, hb_nzd, rfl⟩ := IsFractionRing.div_surjective (A := R) z
  have hb : b ≠ 0 := nonZeroDivisors.ne_zero hb_nzd
  obtain ⟨p, hp_monic, hp_eval⟩ := hz
  let n := p.natDegree
  have hD : (b : R) ^ n ≠ 0 := pow_ne_zero n hb
  have hcond : ∀ k : ℕ, (b : R) ^ k ∣ (b : R) ^ n * a ^ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k ≤ n
      · exact ⟨(b : R) ^ (n - k) * a ^ k, by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hk]⟩
      · push Not at hk
        have hpoly : a ^ n = - ∑ i ∈ Finset.range n, p.coeff i * a ^ i * (b : R) ^ (n - i) := by
          have h0 : Polynomial.aeval (algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b) p = 0 := hp_eval
          have hmul : (algebraMap R (FractionRing R) b) ^ n *
              Polynomial.aeval (algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b) p = 0 := by
            rw [h0, mul_zero]
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.mul_sum] at hmul
          have hterm : ∀ i ∈ Finset.range (n + 1),
              (algebraMap R (FractionRing R) b) ^ n *
                (algebraMap R (FractionRing R) (p.coeff i) *
                  (algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b) ^ i) =
              algebraMap R (FractionRing R) (p.coeff i * a ^ i * (b : R) ^ (n - i)) := by
            intro i hi
            have hile : i ≤ n := Finset.mem_range_succ_iff.mp hi
            have hbK : algebraMap R (FractionRing R) b ≠ 0 := by
              simpa using (FaithfulSMul.algebraMap_injective R (FractionRing R)).ne hb
            rw [div_pow, map_mul, map_mul, map_pow, map_pow]
            field_simp [hbK]
            rw [mul_assoc _ ((algebraMap R (FractionRing R)) b ^ i), ← pow_add,
              Nat.add_sub_cancel' hile]
            ring
          rw [Finset.sum_congr rfl hterm, ← map_sum] at hmul
          have hsum0 : ∑ i ∈ Finset.range (n + 1), p.coeff i * a ^ i * b ^ (n - i) = 0 :=
            IsFractionRing.injective R (FractionRing R) (by simpa using hmul)
          rw [Finset.sum_range_succ, hp_monic.coeff_natDegree, one_mul, Nat.sub_self, pow_zero, mul_one] at hsum0
          linear_combination hsum0
        have hstep : b ^ n * a ^ k =
            - ∑ i ∈ Finset.range n, p.coeff i * b ^ (n - i) * (b ^ n * a ^ (k - n + i)) := by
          have hk_split : a ^ k = a ^ (k - n) * a ^ n := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hk)]
          rw [hk_split, hpoly, mul_neg, mul_neg, Finset.mul_sum, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          rw [pow_add]
          ring
        rw [hstep]
        apply dvd_neg.mpr
        apply Finset.dvd_sum
        intro i hi
        have hilt : i < n := Finset.mem_range.mp hi
        have hlt_k : k - n + i < k := by omega
        obtain ⟨c, hc⟩ := ih (k - n + i) hlt_k
        have heq : (b : R) ^ (n - i) * ((b : R) ^ n * a ^ (k - n + i)) = (b : R) ^ k * c := by
          rw [hc, ← mul_assoc, ← pow_add]
          have : n - i + (k - n + i) = k := by omega
          rw [this]
        refine ⟨p.coeff i * c, ?_⟩
        calc
          p.coeff i * (b : R) ^ (n - i) * ((b : R) ^ n * a ^ (k - n + i))
            = p.coeff i * ((b : R) ^ (n - i) * ((b : R) ^ n * a ^ (k - n + i))) := by ring
          _ = p.coeff i * ((b : R) ^ k * c) := by rw [heq]
          _ = (b : R) ^ k * (p.coeff i * c) := by ring
  obtain ⟨q, hq⟩ := dvd_of_exists_conductor x hm hreg hb hD hcond
  refine ⟨q, ?_⟩
  have hbK : algebraMap R (FractionRing R) b ≠ 0 := by
    simpa using (FaithfulSMul.algebraMap_injective R (FractionRing R)).ne hb
  rw [hq, map_mul, mul_div_cancel_left₀ _ hbK]

end LocalRegular

section Shear4

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

private def shearVec (x : Fin 4 → R) (c : Fin 3 → R) : Fin 4 → R :=
  ![x 0 - c 0 * x 3, x 1 - c 1 * x 3, x 2 - c 2 * x 3, x 3]

private noncomputable def shearPoly (c : Fin 3 → R) : Fin 4 → MvPolynomial (Fin 4) R :=
  ![X 0 - C (c 0) * X 3, X 1 - C (c 1) * X 3, X 2 - C (c 2) * X 3, X 3]

private noncomputable def shearEquiv {K : Type*} [CommRing K] (c : Fin 3 → K) :
    MvPolynomial (Fin 4) K ≃ₐ[K] MvPolynomial (Fin 4) K :=
  AlgEquiv.ofAlgHom
    (aeval ![X 0 - C (c 0) * X 3, X 1 - C (c 1) * X 3, X 2 - C (c 2) * X 3, X 3])
    (aeval ![X 0 + C (c 0) * X 3, X 1 + C (c 1) * X 3, X 2 + C (c 2) * X 3, X 3])
    (by ext i; fin_cases i <;> simp)
    (by ext i; fin_cases i <;> simp)

omit [IsNoetherianRing R] [IsLocalRing R] in
private lemma shearPoly_hom (c : Fin 3 → R) (i : Fin 4) :
    (shearPoly c i).IsHomogeneous 1 := by
  fin_cases i
  · exact (isHomogeneous_X R 0).sub (by simpa using (isHomogeneous_C (Fin 4) (c 0)).mul (isHomogeneous_X R 3))
  · exact (isHomogeneous_X R 1).sub (by simpa using (isHomogeneous_C (Fin 4) (c 1)).mul (isHomogeneous_X R 3))
  · exact (isHomogeneous_X R 2).sub (by simpa using (isHomogeneous_C (Fin 4) (c 2)).mul (isHomogeneous_X R 3))
  · exact isHomogeneous_X R 3

omit [IsNoetherianRing R] [IsLocalRing R] in
private lemma shearPoly_eval (x : Fin 4 → R) (c : Fin 3 → R) (i : Fin 4) :
    aeval x (shearPoly c i) = shearVec x c i := by
  fin_cases i <;> simp [shearPoly, shearVec]

omit [IsNoetherianRing R] in
private lemma shearPoly_map (c : Fin 3 → R) (i : Fin 4) :
    MvPolynomial.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)) (shearPoly c i) =
      shearEquiv (fun j => Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (c j)) (X i) := by
  fin_cases i <;> simp [shearPoly, shearEquiv]

omit [IsNoetherianRing R] in
private lemma shear_span_eq (x : Fin 4 → R) (c : Fin 3 → R)
    (hm : IsLocalRing.maximalIdeal R = Ideal.span (Set.range x)) :
    IsLocalRing.maximalIdeal R = Ideal.span (Set.range (shearVec x c)) := by
  rw [hm]
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · have h0 : shearVec x c 0 ∈ Ideal.span (Set.range (shearVec x c)) := Ideal.subset_span (Set.mem_range_self 0)
      have h3 : shearVec x c 3 ∈ Ideal.span (Set.range (shearVec x c)) := Ideal.subset_span (Set.mem_range_self 3)
      have : x 0 = shearVec x c 0 + c 0 * shearVec x c 3 := by dsimp [shearVec]; ring
      change x 0 ∈ _; rw [this]; exact Ideal.add_mem _ h0 (Ideal.mul_mem_left _ _ h3)
    · have h1 : shearVec x c 1 ∈ Ideal.span (Set.range (shearVec x c)) := Ideal.subset_span (Set.mem_range_self 1)
      have h3 : shearVec x c 3 ∈ Ideal.span (Set.range (shearVec x c)) := Ideal.subset_span (Set.mem_range_self 3)
      have : x 1 = shearVec x c 1 + c 1 * shearVec x c 3 := by dsimp [shearVec]; ring
      change x 1 ∈ _; rw [this]; exact Ideal.add_mem _ h1 (Ideal.mul_mem_left _ _ h3)
    · have h2 : shearVec x c 2 ∈ Ideal.span (Set.range (shearVec x c)) := Ideal.subset_span (Set.mem_range_self 2)
      have h3 : shearVec x c 3 ∈ Ideal.span (Set.range (shearVec x c)) := Ideal.subset_span (Set.mem_range_self 3)
      have : x 2 = shearVec x c 2 + c 2 * shearVec x c 3 := by dsimp [shearVec]; ring
      change x 2 ∈ _; rw [this]; exact Ideal.add_mem _ h2 (Ideal.mul_mem_left _ _ h3)
    · exact Ideal.subset_span ⟨3, rfl⟩
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> dsimp only [shearVec]
    · exact Ideal.sub_mem _ (Ideal.subset_span (Set.mem_range_self 0))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self 3)))
    · exact Ideal.sub_mem _ (Ideal.subset_span (Set.mem_range_self 1))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self 3)))
    · exact Ideal.sub_mem _ (Ideal.subset_span (Set.mem_range_self 2))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self 3)))
    · exact Ideal.subset_span (Set.mem_range_self 3)

private lemma prime_X_fin4 {K : Type*} [Field K] (i : Fin 4) :
    Prime (X i : MvPolynomial (Fin 4) K) := by
  classical
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    have h0 := congrArg (MvPolynomial.eval (0 : Fin 4 → K)) hv
    simp at h0
  · have ha0 : a ≠ 0 := fun h => X_ne_zero i (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => X_ne_zero i (by rw [hab, h, mul_zero])
    have htd : a.totalDegree + b.totalDegree = 1 := by
      rw [← MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0, ← hab, totalDegree_X]
    have hunit_of_deg0 : ∀ p : MvPolynomial (Fin 4) K, p ≠ 0 → p.totalDegree = 0 → IsUnit p := by
      intro p hp0 hpd
      have hpC : p = C (p.coeff 0) := by
        ext μ
        by_cases hμ : μ = 0
        · subst hμ; simp
        · rw [coeff_C, if_neg (Ne.symm hμ)]
          by_contra hne
          have hle : ∑ j ∈ μ.support, μ j ≤ p.totalDegree :=
            Finset.le_sup (f := fun s => s.sum fun _ e => e) (mem_support_iff.mpr hne)
          obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hμ
          simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
          have hpos : 1 ≤ ∑ k ∈ μ.support, μ k := by
            have := Finset.single_le_sum (f := fun k => μ k) (fun _ _ => Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr hj)
            omega
          omega
      have hc0 : p.coeff 0 ≠ 0 := fun h => hp0 (by rw [hpC, h, map_zero])
      rw [hpC]
      exact (IsUnit.mk0 _ hc0).map C
    rcases (by omega : a.totalDegree = 0 ∨ b.totalDegree = 0) with ha | hb
    · exact Or.inl (hunit_of_deg0 a ha0 ha)
    · exact Or.inr (hunit_of_deg0 b hb0 hb)

private lemma not_dvd_X_of_ne {K : Type*} [Field K] {i j : Fin 4} (hne : i ≠ j) :
    ¬ (X i : MvPolynomial (Fin 4) K) ∣ X j := by
  rintro ⟨q, hq⟩
  have hc := congrArg (MvPolynomial.coeff (Finsupp.single j 1)) hq
  rw [coeff_X, coeff_X_mul'] at hc
  have hnot : i ∉ (Finsupp.single j 1).support := by simp [hne]
  rw [if_neg hnot] at hc
  simp at hc

omit [IsNoetherianRing R] in
private lemma lead_eq_of_eval_eq (x : Fin 4 → R)
    (hm : IsLocalRing.maximalIdeal R = Ideal.span (Set.range x))
    (hreg : IsWeaklyRegular R (List.ofFn x))
    {n₁ n₂ : ℕ} {P₁ P₂ : MvPolynomial (Fin 4) R}
    (hP₁ : P₁.IsHomogeneous n₁) (hP₂ : P₂.IsHomogeneous n₂)
    (hne₁ : MvPolynomial.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)) P₁ ≠ 0)
    (hne₂ : MvPolynomial.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)) P₂ ≠ 0)
    (heq : aeval x P₁ = aeval x P₂) :
    MvPolynomial.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)) P₁ =
      MvPolynomial.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)) P₂ := by
  have hdeq : n₁ = n₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hne₁ ((map_homog_eq_zero_iff x hm hreg hP₁).mpr
        (heq ▸ Ideal.pow_le_pow_right hlt
          (hm.symm ▸ (mem_pow_span_range_iff x _ _).mpr ⟨P₂, hP₂, rfl⟩)))
    · exact hne₂ ((map_homog_eq_zero_iff x hm hreg hP₂).mpr
        (heq.symm ▸ Ideal.pow_le_pow_right hgt
          (hm.symm ▸ (mem_pow_span_range_iff x _ _).mpr ⟨P₁, hP₁, rfl⟩)))
  subst hdeq
  have h0 := (map_homog_eq_zero_iff x hm hreg (hP₁.sub hP₂)).mpr (by
    rw [map_sub, heq, sub_self]; exact Ideal.zero_mem _)
  rw [map_sub, sub_eq_zero] at h0
  exact h0

omit [IsNoetherianRing R] in
private lemma shear_ne_zero (x : Fin 4 → R) (c : Fin 3 → R)
    (hm : IsLocalRing.maximalIdeal R = Ideal.span (Set.range x))
    (hreg : IsWeaklyRegular R (List.ofFn x)) (i : Fin 4) :
    shearVec x c i ≠ 0 := by
  let : Field (R ⧸ IsLocalRing.maximalIdeal R) := Ideal.Quotient.field _
  intro h0
  have h1 := (map_homog_eq_zero_iff x hm hreg (shearPoly_hom c i)).mpr
    (by rw [shearPoly_eval, h0]; exact Ideal.zero_mem _)
  rw [shearPoly_map] at h1
  exact X_ne_zero i ((shearEquiv _).injective (h1.trans (map_zero _).symm))

private lemma shear_reg1 (x : Fin 4 → R) (c : Fin 3 → R)
    (hm : IsLocalRing.maximalIdeal R = Ideal.span (Set.range x))
    (hreg : IsWeaklyRegular R (List.ofFn x))
    (a : R) (ha : shearVec x c 1 * a ∈ Ideal.span {shearVec x c 0}) :
    a ∈ Ideal.span {shearVec x c 0} := by
  have : IsDomain R := isDomain_of_regular_maximalIdeal x hm hreg
  let : Field (R ⧸ IsLocalRing.maximalIdeal R) := Ideal.Quotient.field _
  let π := Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)
  let eL := shearEquiv (fun j => π (c j))
  have hL0_prime : Prime (eL (X 0)) := (MulEquiv.prime_iff eL.toMulEquiv).mpr (prime_X_fin4 0)
  have hL0_ndvd : ¬ eL (X 0) ∣ eL (X 1) := fun ⟨q, hq⟩ =>
    not_dvd_X_of_ne (by decide : (0 : Fin 4) ≠ 1)
      ⟨eL.symm q, eL.injective (by simp [hq])⟩
  have hL_ne : ∀ i : Fin 4, eL (X i) ≠ 0 := fun i h0 =>
    X_ne_zero i (eL.injective (h0.trans (map_zero _).symm))
  apply mem_ideal_of_forall_mem_sup_pow
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨u, hu, z, hz, haz⟩ := Submodule.mem_sup.mp ih
    obtain ⟨q₀, rfl⟩ := Ideal.mem_span_singleton.mp hu
    have hz_mul : shearVec x c 1 * z ∈ Ideal.span {shearVec x c 0} := by
      have hzeq : z = a - shearVec x c 0 * q₀ := by linear_combination haz
      rw [hzeq, mul_sub]
      exact Ideal.sub_mem _ ha (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton.mpr ⟨q₀, rfl⟩))
    by_cases hz_next : z ∈ (IsLocalRing.maximalIdeal R) ^ (N + 1)
    · exact Submodule.mem_sup.mpr ⟨shearVec x c 0 * q₀, Ideal.mem_span_singleton.mpr ⟨q₀, rfl⟩, z, hz_next, haz⟩
    · obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hz_mul
      have hz_ne : z ≠ 0 := fun h0 => hz_next (h0 ▸ Ideal.zero_mem _)
      have hb_ne : b ≠ 0 := fun h0 =>
        mul_ne_zero (shear_ne_zero x c hm hreg 1) hz_ne (by rw [hb, h0, mul_zero])
      obtain ⟨nB, hBn, hBn'⟩ := exists_ord_of_ne_zero hb_ne
      rw [hm] at hz hBn
      obtain ⟨Fz, hFz, hFze⟩ := (mem_pow_span_range_iff x N z).mp hz
      obtain ⟨Fb, hFb, hFbe⟩ := (mem_pow_span_range_iff x nB b).mp hBn
      have hpz : MvPolynomial.map π Fz ≠ 0 := map_homog_ne_zero_of_notMem x hm hFz (hFze ▸ hz_next)
      have hpb : MvPolynomial.map π Fb ≠ 0 := map_homog_ne_zero_of_notMem x hm hFb (hFbe ▸ hBn')
      have hlead := lead_eq_of_eval_eq x hm hreg ((shearPoly_hom c 1).mul hFz) ((shearPoly_hom c 0).mul hFb)
        (by rw [map_mul, shearPoly_map]; exact mul_ne_zero (hL_ne 1) hpz)
        (by rw [map_mul, shearPoly_map]; exact mul_ne_zero (hL_ne 0) hpb)
        (by simp [map_mul, shearPoly_eval, hFze, hFbe, hb])
      rw [map_mul, map_mul, shearPoly_map, shearPoly_map] at hlead
      have hdvd : eL (X 0) ∣ MvPolynomial.map π Fz :=
        (hL0_prime.dvd_or_dvd ⟨MvPolynomial.map π Fb, hlead⟩).resolve_left hL0_ndvd
      have hL0_hom : (eL (X 0)).IsHomogeneous 1 := by
        rw [← shearPoly_map]; exact (shearPoly_hom c 0).map π
      obtain ⟨h1le, pQ', hpQ'_hom, hpQ'_eq⟩ := homog_dvd_homog hL0_hom (hFz.map π) (hL_ne 0) hpz hdvd
      obtain ⟨FQ, hFQ, hFQ_map⟩ := exists_homog_lift (R := R) (d := 4) pQ' hpQ'_hom
      have hsub_hom : (Fz - shearPoly c 0 * FQ).IsHomogeneous N := by
        have := (shearPoly_hom c 0).mul hFQ
        rw [Nat.add_sub_of_le h1le] at this
        exact hFz.sub this
      have hsub_mem : aeval x (Fz - shearPoly c 0 * FQ) ∈ (IsLocalRing.maximalIdeal R) ^ (N + 1) :=
        (map_homog_eq_zero_iff x hm hreg hsub_hom).mp (by
          rw [map_sub, map_mul, shearPoly_map, hFQ_map, hpQ'_eq, sub_self])
      have hsub_eq : aeval x (Fz - shearPoly c 0 * FQ) = z - shearVec x c 0 * aeval x FQ := by
        simp [map_sub, map_mul, hFze, shearPoly_eval]
      rw [hsub_eq] at hsub_mem
      refine Submodule.mem_sup.mpr ⟨shearVec x c 0 * (q₀ + aeval x FQ),
        Ideal.mem_span_singleton.mpr ⟨q₀ + aeval x FQ, rfl⟩,
        z - shearVec x c 0 * aeval x FQ, hsub_mem, ?_⟩
      linear_combination haz

private lemma homog_span_pair_split {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    {L₀ L₁ P A₀ A₁ : MvPolynomial (Fin 4) K}
    (hL₀ : L₀.IsHomogeneous 1) (hL₁ : L₁.IsHomogeneous 1)
    (hP : P.IsHomogeneous N) (heq : P = L₀ * A₀ + L₁ * A₁) :
    P = L₀ * A₀.homogeneousComponent (N - 1) + L₁ * A₁.homogeneousComponent (N - 1) := by
  classical
  let B₀ := A₀.homogeneousComponent (N - 1)
  let B₁ := A₁.homogeneousComponent (N - 1)
  have hB0h : B₀.IsHomogeneous (N - 1) := homogeneousComponent_isHomogeneous (N - 1) _
  have hB1h : B₁.IsHomogeneous (N - 1) := homogeneousComponent_isHomogeneous (N - 1) _
  ext μ
  by_cases hdeg : (Finsupp.weight (1 : Fin 4 → ℕ)) μ = N
  · rw [heq, coeff_add, coeff_add, coeff_mul, coeff_mul, coeff_mul, coeff_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro ⟨p₁, p₂⟩ hp
      have hp' : p₁ + p₂ = μ := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hc0 : L₀.coeff p₁ = 0
      · simp [hc0]
      · have hw1 : (Finsupp.weight (1 : Fin 4 → ℕ)) p₁ = 1 := hL₀ hc0
        have hw2 : (Finsupp.weight (1 : Fin 4 → ℕ)) p₂ = N - 1 := by
          have hsum : (Finsupp.weight (1 : Fin 4 → ℕ)) p₁ + (Finsupp.weight (1 : Fin 4 → ℕ)) p₂ = N := by
            rw [← map_add, hp', hdeg]
          omega
        have hw2' : p₂.degree = N - 1 := (weight_one_eq_sum p₂).symm.trans hw2
        congr 1; dsimp only; rw [coeff_homogeneousComponent, if_pos hw2']
    · apply Finset.sum_congr rfl
      intro ⟨p₁, p₂⟩ hp
      have hp' : p₁ + p₂ = μ := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hc1 : L₁.coeff p₁ = 0
      · simp [hc1]
      · have hw1 : (Finsupp.weight (1 : Fin 4 → ℕ)) p₁ = 1 := hL₁ hc1
        have hw2 : (Finsupp.weight (1 : Fin 4 → ℕ)) p₂ = N - 1 := by
          have hsum : (Finsupp.weight (1 : Fin 4 → ℕ)) p₁ + (Finsupp.weight (1 : Fin 4 → ℕ)) p₂ = N := by
            rw [← map_add, hp', hdeg]
          omega
        have hw2' : p₂.degree = N - 1 := (weight_one_eq_sum p₂).symm.trans hw2
        congr 1; dsimp only; rw [coeff_homogeneousComponent, if_pos hw2']
  · have h1 : P.coeff μ = 0 := by
      by_contra hne; exact hdeg (hP hne)
    have h2h : (L₀ * B₀ + L₁ * B₁).IsHomogeneous N := by
      have ha' := hL₀.mul hB0h
      have hb' := hL₁.mul hB1h
      rw [Nat.add_sub_of_le hN] at ha' hb'
      exact ha'.add hb'
    have h2 : (L₀ * B₀ + L₁ * B₁).coeff μ = 0 := by
      by_contra hne; exact hdeg (h2h hne)
    rw [h1, h2]

private lemma mem_span_X0_X1_of_X2_mul {K : Type*} [Field K]
    {Qz Q₀ Q₁ : MvPolynomial (Fin 4) K} (hQeq : X 2 * Qz = X 0 * Q₀ + X 1 * Q₁) :
    Qz ∈ Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 4) K)) := by
  classical
  rw [Qz.as_sum]
  apply Ideal.sum_mem
  intro μ hμ
  rw [mem_support_iff] at hμ
  have h01 : μ 0 ≠ 0 ∨ μ 1 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hc := congrArg (MvPolynomial.coeff (μ + Finsupp.single 2 1)) hQeq
    rw [coeff_add, coeff_X_mul', coeff_X_mul', coeff_X_mul'] at hc
    have h2m : (2 : Fin 4) ∈ (μ + Finsupp.single (2 : Fin 4) 1).support := by simp
    have h0m : (0 : Fin 4) ∉ (μ + Finsupp.single (2 : Fin 4) 1).support := by
      simp [Finsupp.mem_support_iff, hboth.1]
    have h1m : (1 : Fin 4) ∉ (μ + Finsupp.single (2 : Fin 4) 1).support := by
      simp [Finsupp.mem_support_iff, hboth.2]
    rw [if_pos h2m, if_neg h0m, if_neg h1m, add_zero, add_tsub_cancel_right] at hc
    exact hμ hc
  have hmon_factor : ∀ (i : Fin 4), μ i ≠ 0 →
      monomial μ (Qz.coeff μ) = X i * monomial (μ - Finsupp.single i 1) (Qz.coeff μ) := by
    intro i hi
    rw [X, monomial_mul, one_mul]
    congr 2
    ext j
    by_cases hji : j = i
    · subst hji; simp; omega
    · simp [hji]
  rcases h01 with h0 | h1
  · rw [hmon_factor 0 h0]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · rw [hmon_factor 1 h1]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))

private lemma shear_reg2 (x : Fin 4 → R) (c : Fin 3 → R)
    (hm : IsLocalRing.maximalIdeal R = Ideal.span (Set.range x))
    (hreg : IsWeaklyRegular R (List.ofFn x))
    (a : R) (ha : shearVec x c 2 * a ∈ Ideal.span ({shearVec x c 0, shearVec x c 1} : Set R)) :
    a ∈ Ideal.span ({shearVec x c 0, shearVec x c 1} : Set R) := by
  have : IsDomain R := isDomain_of_regular_maximalIdeal x hm hreg
  let : Field (R ⧸ IsLocalRing.maximalIdeal R) := Ideal.Quotient.field _
  let π := Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)
  let eL := shearEquiv (fun j => π (c j))
  have hL1_prime : Prime (eL (X 1)) := (MulEquiv.prime_iff eL.toMulEquiv).mpr (prime_X_fin4 1)
  have hL1_ndvd : ¬ eL (X 1) ∣ eL (X 0) := fun ⟨q, hq⟩ =>
    not_dvd_X_of_ne (by decide : (1 : Fin 4) ≠ 0)
      ⟨eL.symm q, eL.injective (by simp [hq])⟩
  have hL_ne : ∀ i : Fin 4, eL (X i) ≠ 0 := fun i h0 =>
    X_ne_zero i (eL.injective (h0.trans (map_zero _).symm))
  have hL_hom : ∀ i : Fin 4, (eL (X i)).IsHomogeneous 1 := fun i => by
    rw [← shearPoly_map]; exact (shearPoly_hom c i).map π
  let J : Ideal R := Ideal.span ({shearVec x c 0, shearVec x c 1} : Set R)
  apply mem_ideal_of_forall_mem_sup_pow
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨u, hu, z, hz, haz⟩ := Submodule.mem_sup.mp ih
    have hz_mul : shearVec x c 2 * z ∈ J := by
      have hzeq : z = a - u := by linear_combination haz
      rw [hzeq, mul_sub]
      exact J.sub_mem ha (J.mul_mem_left _ hu)
    by_cases hz_next : z ∈ (IsLocalRing.maximalIdeal R) ^ (N + 1)
    · exact Submodule.mem_sup.mpr ⟨u, hu, z, hz_next, haz⟩
    · -- Lift `(b₀, b₁)` to `m^N` by induction on `k = N - M`.
      have hlift : ∀ k M : ℕ, M + k = N →
          ∀ b₀ b₁ : R, b₀ ∈ (IsLocalRing.maximalIdeal R) ^ M → b₁ ∈ (IsLocalRing.maximalIdeal R) ^ M →
            shearVec x c 0 * b₀ + shearVec x c 1 * b₁ = shearVec x c 2 * z →
            ∃ b₀' b₁' : R, b₀' ∈ (IsLocalRing.maximalIdeal R) ^ N ∧ b₁' ∈ (IsLocalRing.maximalIdeal R) ^ N ∧
              shearVec x c 0 * b₀' + shearVec x c 1 * b₁' = shearVec x c 2 * z := by
        intro k
        induction k with
        | zero =>
          intro M hEq b₀ b₁ hb₀ hb₁ heq
          have : M = N := by omega
          subst this; exact ⟨b₀, b₁, hb₀, hb₁, heq⟩
        | succ k ihk =>
          intro M hEq b₀ b₁ hb₀ hb₁ heq
          have hsum_mem : shearVec x c 0 * b₀ + shearVec x c 1 * b₁ ∈ (IsLocalRing.maximalIdeal R) ^ (M + 2) := by
            rw [heq]
            have hr2m : shearVec x c 2 ∈ IsLocalRing.maximalIdeal R := by
              rw [shear_span_eq x c hm]; exact Ideal.subset_span (Set.mem_range_self 2)
            have hrz : shearVec x c 2 * z ∈ (IsLocalRing.maximalIdeal R) ^ (N + 1) := by
              rw [pow_succ']
              exact Ideal.mul_mem_mul hr2m hz
            exact Ideal.pow_le_pow_right (by omega) hrz
          rw [hm] at hb₀ hb₁
          obtain ⟨F₀, hF₀, hF₀e⟩ := (mem_pow_span_range_iff x M b₀).mp hb₀
          obtain ⟨F₁, hF₁, hF₁e⟩ := (mem_pow_span_range_iff x M b₁).mp hb₁
          have hhom : (shearPoly c 0 * F₀ + shearPoly c 1 * F₁).IsHomogeneous (1 + M) :=
            ((shearPoly_hom c 0).mul hF₀).add ((shearPoly_hom c 1).mul hF₁)
          have hmap0 := (map_homog_eq_zero_iff x hm hreg hhom).mpr (by
            have : aeval x (shearPoly c 0 * F₀ + shearPoly c 1 * F₁) =
                shearVec x c 0 * b₀ + shearVec x c 1 * b₁ := by
              simp [map_add, map_mul, shearPoly_eval, hF₀e, hF₁e]
            rw [this]
            have hdeg_eq : 1 + M + 1 = M + 2 := by omega
            rwa [hdeg_eq])
          rw [map_add, map_mul, map_mul, shearPoly_map, shearPoly_map] at hmap0
          let p₀ := MvPolynomial.map π F₀
          let p₁ := MvPolynomial.map π F₁
          change eL (X 0) * p₀ + eL (X 1) * p₁ = 0 at hmap0
          by_cases hp₀ : p₀ = 0
          · have hp₁ : p₁ = 0 := by
              rw [hp₀, mul_zero, zero_add] at hmap0
              exact (mul_eq_zero.mp hmap0).resolve_left (hL_ne 1)
            exact ihk (M + 1) (by omega) b₀ b₁
              (hF₀e ▸ (map_homog_eq_zero_iff x hm hreg hF₀).mp hp₀)
              (hF₁e ▸ (map_homog_eq_zero_iff x hm hreg hF₁).mp hp₁) heq
          · have hL1_dvd : eL (X 1) ∣ p₀ :=
              (hL1_prime.dvd_or_dvd ⟨-p₁, by linear_combination hmap0⟩).resolve_left hL1_ndvd
            obtain ⟨h1le, pQ', hpQ'_hom, hpQ'_eq⟩ := homog_dvd_homog (hL_hom 1) (hF₀.map π) (hL_ne 1) hp₀ hL1_dvd
            obtain ⟨FQ, hFQ, hFQ_map⟩ := exists_homog_lift (R := R) (d := 4) pQ' hpQ'_hom
            let q := aeval x FQ
            have hb₀' : b₀ - shearVec x c 1 * q ∈ (IsLocalRing.maximalIdeal R) ^ (M + 1) := by
              have hsub_hom : (F₀ - shearPoly c 1 * FQ).IsHomogeneous M := by
                have := (shearPoly_hom c 1).mul hFQ
                rw [Nat.add_sub_of_le h1le] at this
                exact hF₀.sub this
              have hsub_mem := (map_homog_eq_zero_iff x hm hreg hsub_hom).mp (by
                rw [map_sub, map_mul, shearPoly_map, hFQ_map, hpQ'_eq, sub_self])
              simpa [map_sub, map_mul, hF₀e, shearPoly_eval, q] using hsub_mem
            have hb₁' : b₁ + shearVec x c 0 * q ∈ (IsLocalRing.maximalIdeal R) ^ (M + 1) := by
              have hadd_hom : (F₁ + shearPoly c 0 * FQ).IsHomogeneous M := by
                have := (shearPoly_hom c 0).mul hFQ
                rw [Nat.add_sub_of_le h1le] at this
                exact hF₁.add this
              have hadd_map : MvPolynomial.map π (F₁ + shearPoly c 0 * FQ) = 0 := by
                apply mul_left_cancel₀ (hL_ne 1)
                rw [mul_zero, map_add, map_mul, shearPoly_map, hFQ_map]
                linear_combination hmap0 + eL (X 0) * hpQ'_eq
              have hadd_mem := (map_homog_eq_zero_iff x hm hreg hadd_hom).mp hadd_map
              simpa [map_add, map_mul, hF₁e, shearPoly_eval, q] using hadd_mem
            exact ihk (M + 1) (by omega) (b₀ - shearVec x c 1 * q) (b₁ + shearVec x c 0 * q)
              hb₀' hb₁' (by linear_combination heq)
      obtain ⟨b₀, b₁, hb⟩ := Ideal.mem_span_pair.mp hz_mul
      have h0mem : ∀ w : R, w ∈ (IsLocalRing.maximalIdeal R) ^ 0 := fun _ => by
        rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      obtain ⟨b₀', b₁', hb₀', hb₁', heq'⟩ :=
        hlift N 0 (Nat.zero_add N) b₀ b₁ (h0mem b₀) (h0mem b₁) (by linear_combination hb)
      rw [hm] at hz hb₀' hb₁'
      obtain ⟨Fz, hFz, hFze⟩ := (mem_pow_span_range_iff x N z).mp hz
      obtain ⟨F₀, hF₀, hF₀e⟩ := (mem_pow_span_range_iff x N b₀').mp hb₀'
      obtain ⟨F₁, hF₁, hF₁e⟩ := (mem_pow_span_range_iff x N b₁').mp hb₁'
      have hhom : (shearPoly c 2 * Fz - shearPoly c 0 * F₀ - shearPoly c 1 * F₁).IsHomogeneous (1 + N) :=
        (((shearPoly_hom c 2).mul hFz).sub ((shearPoly_hom c 0).mul hF₀)).sub ((shearPoly_hom c 1).mul hF₁)
      have hmap0 := (map_homog_eq_zero_iff x hm hreg hhom).mpr (by
        have : aeval x (shearPoly c 2 * Fz - shearPoly c 0 * F₀ - shearPoly c 1 * F₁) = 0 := by
          simp only [map_sub, map_mul, shearPoly_eval, hFze, hF₀e, hF₁e]
          linear_combination -heq'
        rw [this]; exact Ideal.zero_mem _)
      rw [map_sub, map_sub, map_mul, map_mul, map_mul, shearPoly_map, shearPoly_map, shearPoly_map] at hmap0
      let Qz := eL.symm (MvPolynomial.map π Fz)
      let Q₀ := eL.symm (MvPolynomial.map π F₀)
      let Q₁ := eL.symm (MvPolynomial.map π F₁)
      have hQeq : X 2 * Qz = X 0 * Q₀ + X 1 * Q₁ := by
        apply eL.injective
        simp only [map_add, map_mul, AlgEquiv.apply_symm_apply, Qz, Q₀, Q₁]
        linear_combination hmap0
      have hQz_mem : Qz ∈ Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 4) (R ⧸ IsLocalRing.maximalIdeal R))) :=
        mem_span_X0_X1_of_X2_mul hQeq
      obtain ⟨A₀, A₁, hQz_ab⟩ := Ideal.mem_span_pair.mp hQz_mem
      have hpz_ab : MvPolynomial.map π Fz = eL (X 0) * eL A₀ + eL (X 1) * eL A₁ := by
        have := congrArg eL hQz_ab
        simp only [Qz, AlgEquiv.apply_symm_apply, map_add, map_mul] at this
        linear_combination -this
      have hN_pos : 1 ≤ N := by
        by_contra h0
        have hN0 : N = 0 := by omega
        subst hN0
        have hpz_ne : MvPolynomial.map π Fz ≠ 0 :=
          map_homog_ne_zero_of_notMem x hm hFz (hFze ▸ hz_next)
        have hdeg0 : (MvPolynomial.map π Fz).IsHomogeneous 0 := hFz.map π
        have hval0 : MvPolynomial.eval (0 : Fin 4 → R ⧸ IsLocalRing.maximalIdeal R) (MvPolynomial.map π Fz) = 0 := by
          rw [hpz_ab]; simp [eL, shearEquiv]
        have hC : MvPolynomial.map π Fz = C ((MvPolynomial.map π Fz).coeff 0) := by
          ext ν
          by_cases hν : ν = 0
          · subst hν; simp
          · rw [coeff_C, if_neg (Ne.symm hν)]
            by_contra hne
            have hd := hdeg0 hne
            rw [weight_one_eq_sum] at hd
            obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hν
            simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
            have hle : ν i ≤ ∑ j ∈ ν.support, ν j :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
            omega
        rw [hC, eval_C] at hval0
        rw [hC, hval0, map_zero] at hpz_ne
        exact hpz_ne rfl
      let B₀ := (eL A₀).homogeneousComponent (N - 1)
      let B₁ := (eL A₁).homogeneousComponent (N - 1)
      have hpz_hom_ab : MvPolynomial.map π Fz = eL (X 0) * B₀ + eL (X 1) * B₁ :=
        homog_span_pair_split hN_pos (hL_hom 0) (hL_hom 1) (hFz.map π) hpz_ab
      obtain ⟨G₀, hG₀, hG₀_map⟩ := exists_homog_lift (R := R) (d := 4) B₀
        (homogeneousComponent_isHomogeneous (N - 1) _)
      obtain ⟨G₁, hG₁, hG₁_map⟩ := exists_homog_lift (R := R) (d := 4) B₁
        (homogeneousComponent_isHomogeneous (N - 1) _)
      have hsub_hom : (Fz - shearPoly c 0 * G₀ - shearPoly c 1 * G₁).IsHomogeneous N := by
        have ha' := (shearPoly_hom c 0).mul hG₀
        have hb' := (shearPoly_hom c 1).mul hG₁
        rw [Nat.add_sub_of_le hN_pos] at ha' hb'
        exact (hFz.sub ha').sub hb'
      have hsub_mem : aeval x (Fz - shearPoly c 0 * G₀ - shearPoly c 1 * G₁) ∈ (IsLocalRing.maximalIdeal R) ^ (N + 1) :=
        (map_homog_eq_zero_iff x hm hreg hsub_hom).mp (by
          rw [map_sub, map_sub, map_mul, map_mul, shearPoly_map, shearPoly_map, hG₀_map, hG₁_map, hpz_hom_ab]
          ring)
      have hsub_eq : aeval x (Fz - shearPoly c 0 * G₀ - shearPoly c 1 * G₁) =
          z - shearVec x c 0 * aeval x G₀ - shearVec x c 1 * aeval x G₁ := by
        simp [map_sub, map_mul, hFze, shearPoly_eval]
      rw [hsub_eq] at hsub_mem
      refine Submodule.mem_sup.mpr ⟨u + shearVec x c 0 * aeval x G₀ + shearVec x c 1 * aeval x G₁,
        J.add_mem (J.add_mem hu (Ideal.mul_mem_right _ J (Ideal.subset_span (by simp))))
          (Ideal.mul_mem_right _ J (Ideal.subset_span (by simp))),
        z - shearVec x c 0 * aeval x G₀ - shearVec x c 1 * aeval x G₁, hsub_mem, ?_⟩
      linear_combination haz

private lemma shear_coprime (x : Fin 4 → R) (c : Fin 3 → R)
    (hm : IsLocalRing.maximalIdeal R = Ideal.span (Set.range x))
    (hreg : IsWeaklyRegular R (List.ofFn x))
    (f g a b : R) (hf : f ≠ 0) (ha : f * a = g * shearVec x c 0) (hb : f * b = g * shearVec x c 1) :
    f ∣ g := by
  have : IsDomain R := isDomain_of_regular_maximalIdeal x hm hreg
  let : Field (R ⧸ IsLocalRing.maximalIdeal R) := Ideal.Quotient.field _
  let π := Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)
  let eL := shearEquiv (fun j => π (c j))
  have hL0_prime : Prime (eL (X 0)) := (MulEquiv.prime_iff eL.toMulEquiv).mpr (prime_X_fin4 0)
  have hL1_prime : Prime (eL (X 1)) := (MulEquiv.prime_iff eL.toMulEquiv).mpr (prime_X_fin4 1)
  have hL0_ndvd : ¬ eL (X 0) ∣ eL (X 1) := fun ⟨q, hq⟩ =>
    not_dvd_X_of_ne (by decide : (0 : Fin 4) ≠ 1)
      ⟨eL.symm q, eL.injective (by simp [hq])⟩
  have hL_ne : ∀ i : Fin 4, eL (X i) ≠ 0 := fun i h0 =>
    X_ne_zero i (eL.injective (h0.trans (map_zero _).symm))
  have hmem : g ∈ Ideal.span {f} := by
    apply mem_ideal_of_forall_mem_sup_pow
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      obtain ⟨u, hu, g', hg', hgg'⟩ := Submodule.mem_sup.mp ih
      obtain ⟨q₀, rfl⟩ := Ideal.mem_span_singleton.mp hu
      let a' := a - q₀ * shearVec x c 0
      let b' := b - q₀ * shearVec x c 1
      have ha' : f * a' = g' * shearVec x c 0 := by linear_combination ha - shearVec x c 0 * hgg'
      have hb' : f * b' = g' * shearVec x c 1 := by linear_combination hb - shearVec x c 1 * hgg'
      by_cases hg'_next : g' ∈ (IsLocalRing.maximalIdeal R) ^ (N + 1)
      · exact Submodule.mem_sup.mpr ⟨f * q₀, Ideal.mem_span_singleton.mpr ⟨q₀, rfl⟩, g', hg'_next, hgg'⟩
      · have hg'_ne : g' ≠ 0 := fun h0 => hg'_next (h0 ▸ Ideal.zero_mem _)
        have ha'_ne : a' ≠ 0 := fun h0 =>
          mul_ne_zero hg'_ne (shear_ne_zero x c hm hreg 0) (by rw [← ha', h0, mul_zero])
        have hb'_ne : b' ≠ 0 := fun h0 =>
          mul_ne_zero hg'_ne (shear_ne_zero x c hm hreg 1) (by rw [← hb', h0, mul_zero])
        obtain ⟨nf, hfn, hfn'⟩ := exists_ord_of_ne_zero hf
        obtain ⟨na, han, han'⟩ := exists_ord_of_ne_zero ha'_ne
        obtain ⟨nb, hbn, hbn'⟩ := exists_ord_of_ne_zero hb'_ne
        rw [hm] at hg' hfn han hbn
        obtain ⟨Fg, hFg, hFge⟩ := (mem_pow_span_range_iff x N g').mp hg'
        obtain ⟨Ff, hFf, hFfe⟩ := (mem_pow_span_range_iff x nf f).mp hfn
        obtain ⟨Fa, hFa, hFae⟩ := (mem_pow_span_range_iff x na a').mp han
        obtain ⟨Fb, hFb, hFbe⟩ := (mem_pow_span_range_iff x nb b').mp hbn
        let pg := MvPolynomial.map π Fg
        let pf := MvPolynomial.map π Ff
        let pa := MvPolynomial.map π Fa
        let pb := MvPolynomial.map π Fb
        have hpg : pg ≠ 0 := map_homog_ne_zero_of_notMem x hm hFg (hFge ▸ hg'_next)
        have hpf : pf ≠ 0 := map_homog_ne_zero_of_notMem x hm hFf (hFfe ▸ hfn')
        have hpa : pa ≠ 0 := map_homog_ne_zero_of_notMem x hm hFa (hFae ▸ han')
        have hpb : pb ≠ 0 := map_homog_ne_zero_of_notMem x hm hFb (hFbe ▸ hbn')
        have hlead_a : pf * pa = pg * eL (X 0) := by
          have := lead_eq_of_eval_eq x hm hreg (hFf.mul hFa) (hFg.mul (shearPoly_hom c 0))
            (by rw [map_mul]; exact mul_ne_zero hpf hpa)
            (by rw [map_mul, shearPoly_map]; exact mul_ne_zero hpg (hL_ne 0))
            (by simp [map_mul, hFfe, hFae, hFge, shearPoly_eval, ha'])
          simpa [map_mul, shearPoly_map] using this
        have hlead_b : pf * pb = pg * eL (X 1) := by
          have := lead_eq_of_eval_eq x hm hreg (hFf.mul hFb) (hFg.mul (shearPoly_hom c 1))
            (by rw [map_mul]; exact mul_ne_zero hpf hpb)
            (by rw [map_mul, shearPoly_map]; exact mul_ne_zero hpg (hL_ne 1))
            (by simp [map_mul, hFfe, hFbe, hFge, shearPoly_eval, hb'])
          simpa [map_mul, shearPoly_map] using this
        have hpf_dvd_pg : pf ∣ pg := by
          classical
          let := UniqueFactorizationMonoid.strongNormalizationMonoid
            (α := MvPolynomial (Fin 4) (R ⧸ IsLocalRing.maximalIdeal R))
          rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hpf hpg,
            Multiset.le_iff_count]
          intro p
          have hle0 := Multiset.le_iff_count.mp
            ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
              hpf (mul_ne_zero hpg (hL_ne 0))).mp ⟨pa, hlead_a.symm⟩) p
          have hle1 := Multiset.le_iff_count.mp
            ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
              hpf (mul_ne_zero hpg (hL_ne 1))).mp ⟨pb, hlead_b.symm⟩) p
          rw [UniqueFactorizationMonoid.normalizedFactors_mul hpg (hL_ne 0), Multiset.count_add] at hle0
          rw [UniqueFactorizationMonoid.normalizedFactors_mul hpg (hL_ne 1), Multiset.count_add] at hle1
          by_cases hp0 : Multiset.count p (UniqueFactorizationMonoid.normalizedFactors (eL (X 0))) = 0
          · omega
          · have hp_mem : p ∈ UniqueFactorizationMonoid.normalizedFactors (eL (X 0)) :=
              Multiset.count_pos.mp (Nat.pos_of_ne_zero hp0)
            have hp_assoc0 : Associated p (eL (X 0)) := by
              have hfac := UniqueFactorizationMonoid.normalizedFactors_irreducible hL0_prime.irreducible
              rw [hfac, Multiset.mem_singleton] at hp_mem
              exact hp_mem ▸ normalize_associated _
            have hp1 : Multiset.count p (UniqueFactorizationMonoid.normalizedFactors (eL (X 1))) = 0 := by
              rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hL1_prime.irreducible,
                Multiset.count_singleton, if_neg]
              intro heq
              have hp_assoc1 : Associated p (eL (X 1)) := heq ▸ normalize_associated _
              exact hL0_ndvd (hp_assoc0.symm.trans hp_assoc1).dvd
            omega
        obtain ⟨hdeg_le, pQ', hpQ'_hom, hpQ'_eq⟩ :=
          homog_dvd_homog (hFf.map π) (hFg.map π) hpf hpg hpf_dvd_pg
        obtain ⟨FQ, hFQ, hFQ_map⟩ := exists_homog_lift (R := R) (d := 4) pQ' hpQ'_hom
        have hsub_hom : (Fg - Ff * FQ).IsHomogeneous N := by
          have := hFf.mul hFQ
          rw [Nat.add_sub_of_le hdeg_le] at this
          exact hFg.sub this
        have hsub_mem : aeval x (Fg - Ff * FQ) ∈ (IsLocalRing.maximalIdeal R) ^ (N + 1) :=
          (map_homog_eq_zero_iff x hm hreg hsub_hom).mp (by
            rw [map_sub, map_mul, hFQ_map, hpQ'_eq, sub_self])
        have hsub_eq : aeval x (Fg - Ff * FQ) = g' - f * aeval x FQ := by
          simp [map_sub, map_mul, hFge, hFfe]
        rw [hsub_eq] at hsub_mem
        refine Submodule.mem_sup.mpr ⟨f * (q₀ + aeval x FQ),
          Ideal.mem_span_singleton.mpr ⟨q₀ + aeval x FQ, rfl⟩,
          g' - f * aeval x FQ, hsub_mem, ?_⟩
        linear_combination hgg'
  exact Ideal.mem_span_singleton.mp hmem

private lemma mem_smul_top_iff_exists_smul {S M : Type*} [CommRing S] [AddCommGroup M]
    [Module S M] (r : S) (y : M) :
    y ∈ r • (⊤ : Submodule S M) ↔ ∃ w : M, r • w = y := by
  constructor
  · intro hy
    rcases (Submodule.mem_smul_pointwise_iff_exists y r ⊤).mp hy with ⟨w, _, hw⟩
    exact ⟨w, hw⟩
  · rintro ⟨w, rfl⟩
    exact Submodule.smul_mem_pointwise_smul w r ⊤ Submodule.mem_top

theorem regular_and_coprime_of_shear
    {x : Fin 4 → R}
    (hm : IsLocalRing.maximalIdeal R = Ideal.span (Set.range x))
    (hreg : IsWeaklyRegular R (List.ofFn x))
    (c : Fin 3 → R) :
    let r : Fin 4 → R := ![x 0 - c 0 * x 3, x 1 - c 1 * x 3, x 2 - c 2 * x 3, x 3]
    IsLocalRing.maximalIdeal R = Ideal.span (Set.range r) ∧
    IsWeaklyRegular R [r 0, r 1, r 2] ∧
    (∀ f g a b : R, f ≠ 0 → f * a = g * r 0 → f * b = g * r 1 → f ∣ g) := by
  have : IsDomain R := isDomain_of_regular_maximalIdeal x hm hreg
  refine ⟨shear_span_eq x c hm, ?_, shear_coprime x c hm hreg⟩
  change IsWeaklyRegular R [shearVec x c 0, shearVec x c 1, shearVec x c 2]
  rw [isWeaklyRegular_cons_iff]
  refine ⟨IsSMulRegular.of_right_eq_zero_of_smul (fun {a} ha =>
    (mul_eq_zero.mp ha).resolve_left (shear_ne_zero x c hm hreg 0)), ?_⟩
  rw [isWeaklyRegular_cons_iff]
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ h
    obtain ⟨a₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x₁
    obtain ⟨a₂, rfl⟩ := Submodule.Quotient.mk_surjective _ x₂
    have hsub : shearVec x c 1 * (a₁ - a₂) ∈ Ideal.span {shearVec x c 0} := by
      have h0 : Submodule.Quotient.mk (p := shearVec x c 0 • (⊤ : Submodule R R))
          (shearVec x c 1 * (a₁ - a₂)) = 0 := by
        have h' : shearVec x c 1 • Submodule.Quotient.mk (p := shearVec x c 0 • (⊤ : Submodule R R)) a₁ =
            shearVec x c 1 • Submodule.Quotient.mk (p := shearVec x c 0 • (⊤ : Submodule R R)) a₂ := h
        rw [← sub_eq_zero, ← smul_sub] at h'
        exact h'
      have h1 := (Submodule.Quotient.mk_eq_zero _).mp h0
      obtain ⟨w, hw⟩ := (mem_smul_top_iff_exists_smul _ _).mp h1
      exact Ideal.mem_span_singleton.mpr ⟨w, hw.symm⟩
    have ha := shear_reg1 x c hm hreg (a₁ - a₂) hsub
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp ha
    apply (Submodule.Quotient.eq _).mpr
    exact (mem_smul_top_iff_exists_smul _ _).mpr ⟨w, hw.symm⟩
  · rw [isWeaklyRegular_singleton_iff]
    intro x₁ x₂ h
    obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x₁
    obtain ⟨y₂, rfl⟩ := Submodule.Quotient.mk_surjective _ x₂
    obtain ⟨a₁, rfl⟩ := Submodule.Quotient.mk_surjective _ y₁
    obtain ⟨a₂, rfl⟩ := Submodule.Quotient.mk_surjective _ y₂
    have h0 : Submodule.Quotient.mk (p := shearVec x c 1 • (⊤ : Submodule R (QuotSMulTop (shearVec x c 0) R)))
        (Submodule.Quotient.mk (p := shearVec x c 0 • (⊤ : Submodule R R)) (shearVec x c 2 * (a₁ - a₂))) = 0 := by
      have h' : shearVec x c 2 • Submodule.Quotient.mk (p := shearVec x c 1 • (⊤ : Submodule R (QuotSMulTop (shearVec x c 0) R)))
            (Submodule.Quotient.mk (p := shearVec x c 0 • (⊤ : Submodule R R)) a₁) =
          shearVec x c 2 • Submodule.Quotient.mk (p := shearVec x c 1 • (⊤ : Submodule R (QuotSMulTop (shearVec x c 0) R)))
            (Submodule.Quotient.mk (p := shearVec x c 0 • (⊤ : Submodule R R)) a₂) := h
      rw [← sub_eq_zero, ← smul_sub] at h'
      exact h'
    rw [Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨y, hy⟩ := (mem_smul_top_iff_exists_smul _ _).mp h0
    obtain ⟨q₁, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hdiff : shearVec x c 2 * (a₁ - a₂) - shearVec x c 1 * q₁ ∈ shearVec x c 0 • (⊤ : Submodule R R) := by
      have := (Submodule.Quotient.eq _).mp hy.symm
      simpa [sub_eq_add_neg] using this
    obtain ⟨q₀, hq₀⟩ := (mem_smul_top_iff_exists_smul _ _).mp hdiff
    have hmem2 : shearVec x c 2 * (a₁ - a₂) ∈ Ideal.span ({shearVec x c 0, shearVec x c 1} : Set R) := by
      rw [Ideal.mem_span_pair]
      refine ⟨q₀, q₁, ?_⟩
      simp only [smul_eq_mul] at hq₀
      linear_combination hq₀
    have ha := shear_reg2 x c hm hreg (a₁ - a₂) hmem2
    obtain ⟨c₀, c₁, hc⟩ := Ideal.mem_span_pair.mp ha
    apply (Submodule.Quotient.eq _).mpr
    rw [mem_smul_top_iff_exists_smul]
    refine ⟨Submodule.Quotient.mk (p := shearVec x c 0 • (⊤ : Submodule R R)) c₁, ?_⟩
    apply (Submodule.Quotient.eq _).mpr
    rw [mem_smul_top_iff_exists_smul]
    refine ⟨-c₀, ?_⟩
    simp only [smul_eq_mul]
    linear_combination -hc

end Shear4

end RegularSeqGraded

/-! ## Section 3: The counterexample `A₀ = ℂ[x,y,z] ⋉ (ℂ[x,y,z]³ / (x,y,z))` and its `(S₂)` property -/

section Counterexample

open MvPolynomial

abbrev R3 := MvPolynomial (Fin 3) ℂ

noncomputable def baseVec3 : Fin 3 → R3 := fun i => MvPolynomial.X i

noncomputable abbrev relSub3 : Submodule R3 (Fin 3 → R3) := Submodule.span R3 {baseVec3}

abbrev M3 := (Fin 3 → R3) ⧸ relSub3

abbrev A0 := TrivSqZeroExt R3 M3

noncomputable def mkM3 (v : Fin 3 → R3) : M3 := Submodule.Quotient.mk v

noncomputable def genM3 (i : Fin 3) : M3 := mkM3 (Pi.single i 1)

lemma finiteType_A0 : Algebra.FiniteType ℂ A0 := by
  let vals : Fin 6 → A0 :=
    ![TrivSqZeroExt.inl (X 0), TrivSqZeroExt.inl (X 1), TrivSqZeroExt.inl (X 2),
      TrivSqZeroExt.inr (genM3 0), TrivSqZeroExt.inr (genM3 1), TrivSqZeroExt.inr (genM3 2)]
  let Ψ : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] A0 := MvPolynomial.aeval vals
  have hmem_inl : ∀ r : R3, TrivSqZeroExt.inl r ∈ Ψ.range := by
    intro r
    refine ⟨MvPolynomial.rename (Fin.castAdd 3) r, ?_⟩
    change MvPolynomial.aeval vals (MvPolynomial.rename (Fin.castAdd 3) r) = TrivSqZeroExt.inl r
    rw [MvPolynomial.aeval_rename]
    have hcomp : vals ∘ Fin.castAdd 3 = fun i : Fin 3 => TrivSqZeroExt.inl (X i) := by
      funext i; fin_cases i <;> rfl
    rw [hcomp]
    have : MvPolynomial.aeval (fun i : Fin 3 => (TrivSqZeroExt.inl (X i) : A0)) =
        (TrivSqZeroExt.inlAlgHom ℂ R3 M3).comp (AlgHom.id ℂ R3) := by
      apply MvPolynomial.algHom_ext
      intro i; simp [TrivSqZeroExt.inlAlgHom]
    rw [this]; rfl
  have hsurj : Function.Surjective Ψ := by
    intro a
    have ha : a = TrivSqZeroExt.inl a.fst + TrivSqZeroExt.inr a.snd := by
      ext <;> simp
    rw [ha]
    obtain ⟨p, hp⟩ := hmem_inl a.fst
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective relSub3 a.snd
    have hv_eq : a.snd = ∑ i : Fin 3, v i • genM3 i := by
      rw [← hv]
      have hvec : v = ∑ i : Fin 3, v i • (Pi.single i (1 : R3)) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hvec]
      change Submodule.mkQ relSub3 _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]; rfl
    have hmem_inr : TrivSqZeroExt.inr a.snd ∈ Ψ.range := by
      rw [hv_eq]
      change TrivSqZeroExt.inrHom R3 M3 _ ∈ Ψ.range
      rw [map_sum]
      refine Subalgebra.sum_mem _ fun i _ => ?_
      have hsmul : TrivSqZeroExt.inrHom R3 M3 (v i • genM3 i) =
          TrivSqZeroExt.inl (v i) * TrivSqZeroExt.inr (genM3 i) := by
        change TrivSqZeroExt.inr (v i • genM3 i) = _
        rw [TrivSqZeroExt.inl_mul_inr]
      rw [hsmul]
      apply Subalgebra.mul_mem _ (hmem_inl (v i))
      fin_cases i
      · exact ⟨X 3, by simp [Ψ, vals]⟩
      · exact ⟨X 4, by simp [Ψ, vals]⟩
      · exact ⟨X 5, by simp [Ψ, vals]⟩
    obtain ⟨q, hq⟩ := hmem_inr
    exact ⟨p + q, by rw [map_add]; exact congrArg₂ (· + ·) hp hq⟩
  exact Algebra.FiniteType.of_surjective Ψ hsurj

private lemma prime_X_fin3 (i : Fin 3) : Prime (X i : R3) := by
  classical
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    have h0 := congrArg (MvPolynomial.eval (0 : Fin 3 → ℂ)) hv
    simp at h0
  · have ha0 : a ≠ 0 := fun h => X_ne_zero i (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => X_ne_zero i (by rw [hab, h, mul_zero])
    have htd : a.totalDegree + b.totalDegree = 1 := by
      rw [← MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0, ← hab, totalDegree_X]
    have hunit_of_deg0 : ∀ p : R3, p ≠ 0 → p.totalDegree = 0 → IsUnit p := by
      intro p hp0 hpd
      have hpC : p = C (p.coeff 0) := by
        ext μ
        by_cases hμ : μ = 0
        · subst hμ; simp
        · rw [coeff_C, if_neg (Ne.symm hμ)]
          by_contra hne
          have hle : ∑ j ∈ μ.support, μ j ≤ p.totalDegree :=
            Finset.le_sup (f := fun s => s.sum fun _ e => e) (mem_support_iff.mpr hne)
          obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hμ
          simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
          have hpos : 1 ≤ ∑ k ∈ μ.support, μ k := by
            have := Finset.single_le_sum (f := fun k => μ k) (fun _ _ => Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr hj)
            omega
          omega
      have hc0 : p.coeff 0 ≠ 0 := fun h => hp0 (by rw [hpC, h, map_zero])
      rw [hpC]
      exact (IsUnit.mk0 _ hc0).map C
    rcases (by omega : a.totalDegree = 0 ∨ b.totalDegree = 0) with ha | hb
    · exact Or.inl (hunit_of_deg0 a ha0 ha)
    · exact Or.inr (hunit_of_deg0 b hb0 hb)

private lemma not_dvd_X_fin3 {i j : Fin 3} (hne : i ≠ j) : ¬ (X i : R3) ∣ X j := by
  rintro ⟨q, hq⟩
  have hc := congrArg (MvPolynomial.coeff (Finsupp.single j 1)) hq
  rw [coeff_X, coeff_X_mul'] at hc
  have hnot : i ∉ (Finsupp.single j 1).support := by simp [hne]
  rw [if_neg hnot] at hc
  simp at hc

private lemma dvd_of_dvd_mul_X0_X1 {f h : R3} (hf : f ≠ 0)
    (h0 : f ∣ h * X 0) (h1 : f ∣ h * X 1) : f ∣ h := by
  by_cases hh : h = 0
  · simp [hh]
  classical
  let := UniqueFactorizationMonoid.strongNormalizationMonoid (α := R3)
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hf hh,
    Multiset.le_iff_count]
  intro p
  have hle0 := Multiset.le_iff_count.mp
    ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      hf (mul_ne_zero hh (X_ne_zero 0))).mp h0) p
  have hle1 := Multiset.le_iff_count.mp
    ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      hf (mul_ne_zero hh (X_ne_zero 1))).mp h1) p
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hh (X_ne_zero 0), Multiset.count_add] at hle0
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hh (X_ne_zero 1), Multiset.count_add] at hle1
  by_cases hp0 : Multiset.count p (UniqueFactorizationMonoid.normalizedFactors (X 0 : R3)) = 0
  · omega
  · have hp_mem : p ∈ UniqueFactorizationMonoid.normalizedFactors (X 0 : R3) :=
      Multiset.count_pos.mp (Nat.pos_of_ne_zero hp0)
    have hp_assoc0 : Associated p (X 0 : R3) := by
      have hfac := UniqueFactorizationMonoid.normalizedFactors_irreducible (prime_X_fin3 0).irreducible
      rw [hfac, Multiset.mem_singleton] at hp_mem
      exact hp_mem ▸ normalize_associated _
    have hp1 : Multiset.count p (UniqueFactorizationMonoid.normalizedFactors (X 1 : R3)) = 0 := by
      rw [UniqueFactorizationMonoid.normalizedFactors_irreducible (prime_X_fin3 1).irreducible,
        Multiset.count_singleton, if_neg]
      intro heq
      have hp_assoc1 : Associated p (X 1 : R3) := heq ▸ normalize_associated _
      exact not_dvd_X_fin3 (by decide : (0 : Fin 3) ≠ 1) (hp_assoc0.symm.trans hp_assoc1).dvd
    omega

private lemma smulRegular_M3 {f : R3} (hf : f ≠ 0) : IsSMulRegular M3 f := by
  intro x₁ x₂ hx
  obtain ⟨w₁, rfl⟩ := Submodule.Quotient.mk_surjective relSub3 x₁
  obtain ⟨w₂, rfl⟩ := Submodule.Quotient.mk_surjective relSub3 x₂
  have hmem : f • (w₁ - w₂) ∈ relSub3 := by
    have : Submodule.mkQ relSub3 (f • (w₁ - w₂)) = 0 := by
      rw [map_smul, map_sub, smul_sub, sub_eq_zero]; exact hx
    exact (Submodule.Quotient.mk_eq_zero relSub3).mp this
  obtain ⟨h, hh⟩ := Submodule.mem_span_singleton.mp hmem
  have h0 : f ∣ h * X 0 := ⟨w₁ 0 - w₂ 0, by
    have := congrFun hh 0; simp [baseVec3] at this; exact this⟩
  have h1 : f ∣ h * X 1 := ⟨w₁ 1 - w₂ 1, by
    have := congrFun hh 1; simp [baseVec3] at this; exact this⟩
  obtain ⟨q, hq⟩ := dvd_of_dvd_mul_X0_X1 hf h0 h1
  apply (Submodule.Quotient.eq relSub3).mpr
  rw [Submodule.mem_span_singleton]
  refine ⟨q, ?_⟩
  funext i
  apply mul_left_cancel₀ hf
  have := congrFun hh i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, baseVec3] at this ⊢
  rw [← this, hq]
  ring

private lemma smulRegular_A0_inl {f : R3} (hf : f ≠ 0) :
    IsSMulRegular A0 (TrivSqZeroExt.inl f : A0) := by
  intro x₁ x₂ hx
  have hfst : f * x₁.fst = f * x₂.fst := by
    have := congrArg TrivSqZeroExt.fst hx
    simpa [smul_eq_mul] using this
  have hsnd : f • x₁.snd = f • x₂.snd := by
    have := congrArg TrivSqZeroExt.snd hx
    simpa [smul_eq_mul] using this
  exact TrivSqZeroExt.ext (mul_left_cancel₀ hf hfst) (smulRegular_M3 hf hsnd)

private lemma inr_mem_of_isPrime {Q : Ideal A0} [Q.IsPrime] (m : M3) :
    TrivSqZeroExt.inr m ∈ Q := by
  have hsq : (TrivSqZeroExt.inr m : A0) ^ 2 = 0 := by
    rw [sq, TrivSqZeroExt.inr_mul_inr]
  exact ‹Q.IsPrime›.mem_of_pow_mem 2 (hsq ▸ Q.zero_mem)

private lemma mem_prime_A0_iff {Q : Ideal A0} [Q.IsPrime] (x : A0) :
    x ∈ Q ↔ x.fst ∈ Q.comap (TrivSqZeroExt.inlHom R3 M3) := by
  change x ∈ Q ↔ TrivSqZeroExt.inl x.fst ∈ Q
  have hx : x = TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd := by ext <;> simp
  constructor
  · intro h
    have hsub : (TrivSqZeroExt.inl x.fst : A0) = x - TrivSqZeroExt.inr x.snd :=
      eq_sub_of_add_eq hx.symm
    rw [hsub]
    exact Q.sub_mem h (inr_mem_of_isPrime x.snd)
  · intro h
    rw [hx]
    exact Q.add_mem h (inr_mem_of_isPrime x.snd)

private lemma height_le_comap_A0 (Q : Ideal A0) [Q.IsPrime] :
    Q.height ≤ (Q.comap (TrivSqZeroExt.inlHom R3 M3)).height := by
  have : (Q.comap (TrivSqZeroExt.inlHom R3 M3)).IsPrime := Ideal.comap_isPrime _ _
  change (⟨Q, inferInstance⟩ : PrimeSpectrum A0).asIdeal.height ≤
    (⟨Q.comap (TrivSqZeroExt.inlHom R3 M3), inferInstance⟩ : PrimeSpectrum R3).asIdeal.height
  rw [PrimeSpectrum.height_eq_orderHeight, PrimeSpectrum.height_eq_orderHeight, Order.height_le_iff]
  intro s hs
  have hmono : StrictMono (PrimeSpectrum.comap (TrivSqZeroExt.inlHom R3 M3)) := by
    intro P₁ P₂ hlt
    refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq => hlt.ne ?_
    ext x
    have : P₁.asIdeal.IsPrime := P₁.isPrime
    have : P₂.asIdeal.IsPrime := P₂.isPrime
    rw [mem_prime_A0_iff, mem_prime_A0_iff]
    exact (congrArg (fun I : PrimeSpectrum R3 => x.fst ∈ I.asIdeal) heq).to_iff
  let s' : LTSeries (PrimeSpectrum R3) := s.map (PrimeSpectrum.comap (TrivSqZeroExt.inlHom R3 M3)) hmono
  have hs' : s'.last ≤ ⟨Q.comap (TrivSqZeroExt.inlHom R3 M3), Ideal.comap_isPrime _ _⟩ :=
    Ideal.comap_mono hs
  exact le_trans (by simp [s']) (Order.length_le_height hs')

private lemma exists_prime_factor_mem {p : Ideal R3} [p.IsPrime] {h : R3} (hh0 : h ≠ 0) (hhp : h ∈ p) :
    ∃ f : R3, Prime f ∧ f ∈ p := by
  classical
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hh0
  have hmem_prod : (UniqueFactorizationMonoid.factors h).prod ∈ p := by
    have hEq : (UniqueFactorizationMonoid.factors h).prod = h * (u⁻¹ : R3ˣ) := by
      calc (UniqueFactorizationMonoid.factors h).prod
          = (UniqueFactorizationMonoid.factors h).prod * (u : R3) * (u⁻¹ : R3ˣ) := by
            rw [mul_assoc, Units.mul_inv, mul_one]
        _ = h * (u⁻¹ : R3ˣ) := by rw [hu]
    rw [hEq]
    exact p.mul_mem_right _ hhp
  have hmem_list : ∃ f ∈ UniqueFactorizationMonoid.factors h, f ∈ p := by
    have haux : ∀ s : Multiset R3, s.prod ∈ p → ∃ f ∈ s, f ∈ p := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        intro h1
        exfalso
        exact ‹p.IsPrime›.ne_top ((Ideal.eq_top_iff_one p).mpr (by simpa using h1))
      | cons a s ih =>
        intro hprod'
        rw [Multiset.prod_cons] at hprod'
        rcases ‹p.IsPrime›.mem_or_mem hprod' with ha | hs
        · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
        · obtain ⟨f, hf, hfp⟩ := ih hs
          exact ⟨f, Multiset.mem_cons_of_mem hf, hfp⟩
    exact haux _ hmem_prod
  obtain ⟨f, hf_mem, hfp⟩ := hmem_list
  exact ⟨f, UniqueFactorizationMonoid.prime_of_factor f hf_mem, hfp⟩

private lemma isSMulRegular_quotSMulTop_iff {R : Type*} [CommRing R] (a b : R) :
    IsSMulRegular (QuotSMulTop a R) b ↔ ∀ x y : R, b * x = a * y → ∃ q : R, a * q = x := by
  constructor
  · intro hreg x y hxy
    have h0 : b • (Submodule.Quotient.mk x : QuotSMulTop a R) = b • (0 : QuotSMulTop a R) := by
      rw [smul_zero]
      change Submodule.Quotient.mk (b * x) = (0 : QuotSMulTop a R)
      rw [hxy, Submodule.Quotient.mk_eq_zero]
      exact (mem_smul_top_iff_exists_smul a (a * y)).mpr ⟨y, rfl⟩
    have hx0 : (Submodule.Quotient.mk x : QuotSMulTop a R) = 0 := hreg h0
    exact (mem_smul_top_iff_exists_smul a x).mp ((Submodule.Quotient.mk_eq_zero _).mp hx0)
  · intro h z₁ z₂ hz
    obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ z₁
    obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ z₂
    have h0 : Submodule.Quotient.mk (p := a • (⊤ : Submodule R R)) (b * (x₁ - x₂)) = 0 := by
      rw [← smul_eq_mul, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_sub, smul_sub]
      exact sub_eq_zero.mpr hz
    obtain ⟨y, hy⟩ := (mem_smul_top_iff_exists_smul a (b * (x₁ - x₂))).mp
      ((Submodule.Quotient.mk_eq_zero _).mp h0)
    obtain ⟨q, hq⟩ := h (x₁ - x₂) y hy.symm
    exact (Submodule.Quotient.eq _).mpr ((mem_smul_top_iff_exists_smul a (x₁ - x₂)).mpr ⟨q, hq⟩)

private lemma isWeaklyRegular_X0_X1_A0 :
    IsWeaklyRegular A0 [(TrivSqZeroExt.inl (X 0 : R3) : A0), (TrivSqZeroExt.inl (X 1 : R3) : A0)] := by
  rw [isWeaklyRegular_cons_iff]
  refine ⟨smulRegular_A0_inl (X_ne_zero 0), ?_⟩
  rw [isWeaklyRegular_singleton_iff, isSMulRegular_quotSMulTop_iff]
  intro a b hab
  have hfst : X 1 * a.fst = X 0 * b.fst := by
    have := congrArg TrivSqZeroExt.fst hab
    simpa using this
  obtain ⟨qf, hqf⟩ : (X 0 : R3) ∣ a.fst :=
    ((prime_X_fin3 0).dvd_or_dvd ⟨b.fst, hfst⟩).resolve_left (not_dvd_X_fin3 (by decide : (0 : Fin 3) ≠ 1))
  have hsnd : (X 1 : R3) • a.snd = (X 0 : R3) • b.snd := by
    have := congrArg (TrivSqZeroExt.snd : A0 → M3) hab
    simpa [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl] using this
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective relSub3 a.snd
  obtain ⟨w', hw'⟩ := Submodule.Quotient.mk_surjective relSub3 b.snd
  have hrel : (X 1 : R3) • w - (X 0 : R3) • w' ∈ relSub3 := by
    have : Submodule.mkQ relSub3 ((X 1 : R3) • w - (X 0 : R3) • w') = 0 := by
      rw [map_sub, map_smul, map_smul]
      change (X 1 : R3) • Submodule.Quotient.mk w - (X 0 : R3) • Submodule.Quotient.mk w' = 0
      rw [hw, hw', hsnd, sub_self]
    exact (Submodule.Quotient.mk_eq_zero relSub3).mp this
  obtain ⟨h, hh⟩ := Submodule.mem_span_singleton.mp hrel
  -- Coordinate 0: `X 1 * w 0 - X 0 * w' 0 = h * X 0` ⇒ `X 0 ∣ X 1 * w 0` ⇒ `X 0 ∣ w 0`.
  have hdvd_w0 : (X 0 : R3) ∣ w 0 := by
    have h0' : X 1 * w 0 = X 0 * (h + w' 0) := by
      have := congrFun hh 0; simp [baseVec3] at this; linear_combination -this
    exact ((prime_X_fin3 0).dvd_or_dvd ⟨h + w' 0, h0'⟩).resolve_left (not_dvd_X_fin3 (by decide : (0 : Fin 3) ≠ 1))
  obtain ⟨q0, hq0⟩ := hdvd_w0
  -- Eliminate `h` between coords 1 and 2: `X 1 * (w 2 * X 1 - w 1 * X 2)`? No: mod `X 0`, `X 1 * w 2 ≡ h * X 2`!
  -- Specifically: `h * X 2 = X 1 * w 2 - X 0 * w' 2`! Wait: `X 1 * w 1 - X 0 * w' 1 = h * X 1`
  -- so `X 1 * (w 1 - h) = X 0 * w' 1`, hence `X 1 ∣ X 0 * w' 1` ⇒ `X 1 ∣ w' 1`, wait no, we want `X 0 ∣ w - h' • baseVec3`!
  -- Write `h' = h mod X 0`: from `X 1 * w 2 - X 0 * w' 2 = h * X 2` and `X 1 ∤ X 2`, `X 0 ∣ (X 1 * w 2 - h * X 2)`!
  -- Wait: we need `∃ q : Fin 3 → R3, ∃ c : R3, w = X 0 • q + c • baseVec3`!
  -- Coordinate 2 of `w - c • baseVec3` must be div by `X 0`, AND coord 1 must be div by `X 0`:
  -- We have `X 1 * (w 1 - h) = X 0 * w' 1` ⇒ `X 0 ∣ X 1 * (w 1 - h)` ⇒ `X 0 ∣ w 1 - h`!
  -- Wait: `w 1 - h` is ALREADY divisible by `X 0`!!
  -- Check coord 2: `X 1 * (w 2 - ...)`? Wait: `X 1 * w 2 - h * X 2 = X 0 * w' 2`!
  -- Multiply `w 2` by `X 1`: `X 1 * w 2 = h * X 2 + X 0 * w' 2`!
  -- Wait: `h` might not be divisible by `X 1`! Let `h = X 1 * c + r`? No: `X 1 * (w 1 - h) = X 0 * w' 1`,
  -- that says `X 0 ∣ w 1 - h`, NOT `X 1 ∣ h`!
  -- Instead look at `w 1 * X 2 - w 2 * X 1`:
  -- `X 1 * (w 2) - X 0 * w' 2 = h * X 2` and `X 1 * (w 1) - X 0 * w' 1 = h * X 1`.
  -- Subtract `X 2 * (eq1) - X 1 * (eq2)`: `X 0 * (X 1 * w' 2 - X 2 * w' 1) = X 1 * (X 2 * w 1 - X 1 * w 2)`!
  -- Wait: `X 0 ∣ X 1 * (X 2 * w 1 - X 1 * w 2)` ⇒ `X 0 ∣ (X 2 * w 1 - X 1 * w 2)`!
  -- Since `X 1 * (w 1 - h) = X 0 * w' 1`, `X 1` divides `X 0 * w' 1` ⇒ `X 1 ∣ w' 1`! Write `w' 1 = X 1 * u1`!
  -- Then `X 1 * (w 1 - h - X 0 * u1) = 0` ⇒ **`h = w 1 - X 0 * u1`**!!
  -- Plug `h = w 1 - X 0 * u1` into coord 2: `X 1 * w 2 - X 0 * w' 2 = (w 1 - X 0 * u1) * X 2`,
  -- so `X 1 * w 2 - w 1 * X 2 = X 0 * (w' 2 - u1 * X 2)`!!
  -- Wait: take `c : R3` such that `X 1 * c ≡ w 1 (mod X 0)`? NO! `X 1` is NOT a unit mod `X 0` —
  -- `X 1` divides `w 1 * X 2 + X 0 * (w' 2 - u1 * X 2)`? No, `w 1 * X 2 = X 1 * w 2 - X 0 * (w' 2 - u1 * X 2)`!
  -- Look at `w 1` and `w 2` mod `X 0` (in `ℂ[X 1, X 2]`): `X 1 * w̄ 2 = X 2 * w̄ 1`!
  -- Since `X 1, X 2` are coprime in `ℂ[X 1, X 2]`, `X 1 ∣ w̄ 1` and `X 2 ∣ w̄ 2` with the SAME quotient `c̄`!
  -- So `w 1 = c * X 1 + X 0 * q1` and `w 2 = c * X 2 + X 0 * q2`!!
  have hdvd_w'1 : (X 1 : R3) ∣ w' 1 := by
    have h1' : X 0 * w' 1 = X 1 * (w 1 - h) := by
      have := congrFun hh 1; simp [baseVec3] at this; linear_combination this
    exact ((prime_X_fin3 1).dvd_or_dvd ⟨w 1 - h, h1'⟩).resolve_left (not_dvd_X_fin3 (by decide : (1 : Fin 3) ≠ 0))
  obtain ⟨u1, hu1⟩ := hdvd_w'1
  have hh_eq : h = w 1 - X 0 * u1 := by
    have h1' : X 1 * (w 1 - h - X 0 * u1) = 0 := by
      have := congrFun hh 1; simp [baseVec3] at this
      rw [hu1] at this; linear_combination -this
    have := (mul_eq_zero.mp h1').resolve_left (X_ne_zero 1)
    linear_combination -this
  -- Evaluate `R3` at `X 0 = 0` via `eval0 : R3 →ₐ[ℂ] MvPolynomial (Fin 2) ℂ` sending `0 ↦ 0, 1 ↦ X 0, 2 ↦ X 1`!
  let ev0 : R3 →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval ![0, MvPolynomial.X 0, MvPolynomial.X 1]
  have hev0_ker : ∀ r : R3, ev0 r = 0 → (X 0 : R3) ∣ r := by
    intro r hr
    -- Every monomial in `r` has `μ 0 ≥ 1`!
    have hmem : r ∈ Ideal.span ({X 0} : Set R3) := by
      rw [r.as_sum]
      apply Ideal.sum_mem
      intro μ hμ
      rw [mem_support_iff] at hμ
      have h0ne : μ 0 ≠ 0 := by
        intro h0z
        let ν : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![μ 1, μ 2]
        have hc := congrArg (MvPolynomial.coeff ν) hr
        rw [r.as_sum, map_sum, coeff_sum, coeff_zero] at hc
        rw [Finset.sum_eq_single μ] at hc
        · rw [aeval_monomial, algebraMap_eq] at hc
          have hprod : (μ.prod fun i e => (![0, MvPolynomial.X 0, MvPolynomial.X 1] : Fin 3 → MvPolynomial (Fin 2) ℂ) i ^ e) =
              monomial ν (1 : ℂ) := by
            rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h0z, pow_zero, one_mul,
              monomial_eq, map_one, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
            rfl
          rw [hprod, C_mul_monomial, mul_one, coeff_monomial, if_pos rfl] at hc
          exact hμ hc
        · intro τ _ hne
          rw [aeval_monomial, algebraMap_eq]
          by_cases hτ0 : τ 0 = 0
          · let ν' : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![τ 1, τ 2]
            have hprod : (τ.prod fun i e => (![0, MvPolynomial.X 0, MvPolynomial.X 1] : Fin 3 → MvPolynomial (Fin 2) ℂ) i ^ e) =
                monomial ν' (1 : ℂ) := by
              rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hτ0, pow_zero, one_mul,
                monomial_eq, map_one, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
              rfl
            rw [hprod, C_mul_monomial, mul_one, coeff_monomial, if_neg]
            intro heq
            apply hne
            ext i; fin_cases i
            · exact hτ0.trans h0z.symm
            · exact congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
            · exact congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
          · have h0p : (τ.prod fun i e => (![0, MvPolynomial.X 0, MvPolynomial.X 1] : Fin 3 → MvPolynomial (Fin 2) ℂ) i ^ e) = 0 := by
              rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
              simp [zero_pow hτ0]
            simp [h0p]
        · intro hnot; exact absurd (mem_support_iff.mpr hμ) hnot
      have hfac : monomial μ (r.coeff μ) = X 0 * monomial (μ - Finsupp.single 0 1) (r.coeff μ) := by
        rw [X, monomial_mul, one_mul]
        congr 2; apply Finsupp.ext; intro i; fin_cases i
        · simp; omega
        · simp
        · simp
      rw [hfac]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    exact Ideal.mem_span_singleton.mp hmem
  have hev_rel : MvPolynomial.X 0 * ev0 (w 2) = ev0 (w 1) * MvPolynomial.X 1 := by
    have h2' := congrFun hh 2
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, baseVec3] at h2'
    rw [hh_eq] at h2'
    have hmap := congrArg ev0 h2'
    rw [map_mul, map_sub, map_mul, map_sub, map_mul, map_mul] at hmap
    have he0 : ev0 (X 0) = 0 := by simp [ev0]
    have he1 : ev0 (X 1) = MvPolynomial.X 0 := by simp [ev0]
    have he2 : ev0 (X 2) = MvPolynomial.X 1 := by simp [ev0]
    rw [he0, he1, he2] at hmap
    linear_combination -hmap
  -- `X 0 ∣ ev0 (w 1)` in `MvPolynomial (Fin 2) ℂ`: every monomial of `ev0 (w 1)` has `ν 0 > 0`!
  have hdvd_ev1 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ∣ ev0 (w 1) := by
    have hmem : ev0 (w 1) ∈ Ideal.span ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 2) ℂ)) := by
      rw [(ev0 (w 1)).as_sum]
      apply Ideal.sum_mem
      intro ν hν
      rw [mem_support_iff] at hν
      have h0ne : ν 0 ≠ 0 := by
        intro h0z
        have hc := congrArg (MvPolynomial.coeff (ν + Finsupp.single 1 1)) hev_rel
        rw [coeff_X_mul', mul_comm (ev0 (w 1)), coeff_X_mul'] at hc
        have h1m : (1 : Fin 2) ∈ (ν + Finsupp.single (1 : Fin 2) 1).support := by simp
        have h0m : (0 : Fin 2) ∉ (ν + Finsupp.single (1 : Fin 2) 1).support := by
          simp [Finsupp.mem_support_iff, h0z]
        rw [if_neg h0m, if_pos h1m, add_tsub_cancel_right] at hc
        exact hν hc.symm
      have hfac : monomial ν ((ev0 (w 1)).coeff ν) =
          MvPolynomial.X 0 * monomial (ν - Finsupp.single 0 1) ((ev0 (w 1)).coeff ν) := by
        rw [X, monomial_mul, one_mul]
        congr 2; apply Finsupp.ext; intro i; fin_cases i
        · simp; omega
        · simp
      rw [hfac]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    exact Ideal.mem_span_singleton.mp hmem
  obtain ⟨c2, hc2⟩ := hdvd_ev1
  let c : R3 := MvPolynomial.rename ![1, 2] c2
  have hev_c : ev0 c = c2 := by
    change MvPolynomial.aeval ![0, MvPolynomial.X 0, MvPolynomial.X 1] (MvPolynomial.rename ![1, 2] c2) = c2
    rw [MvPolynomial.aeval_rename]
    have hcomp : (![0, MvPolynomial.X 0, MvPolynomial.X 1] : Fin 3 → MvPolynomial (Fin 2) ℂ) ∘ ![1, 2] =
        MvPolynomial.X := by
      funext i; fin_cases i <;> rfl
    rw [hcomp, MvPolynomial.aeval_X_left]
    rfl
  obtain ⟨q1, hq1⟩ := hev0_ker (w 1 - c * X 1) (by
    rw [map_sub, map_mul, hev_c, show ev0 (X 1) = MvPolynomial.X 0 by simp [ev0], hc2, mul_comm, sub_self])
  obtain ⟨q2, hq2⟩ := hev0_ker (w 2 - c * X 2) (by
    apply mul_left_cancel₀ (MvPolynomial.X_ne_zero (0 : Fin 2))
    rw [mul_zero, map_sub, map_mul, hev_c, mul_sub, show ev0 (X 2) = MvPolynomial.X 1 by simp [ev0],
      hev_rel, hc2]
    ring)
  let qv : Fin 3 → R3 := ![q0 - c, q1, q2]
  have hw_eq : w = (X 0 : R3) • qv + c • baseVec3 := by
    funext i; fin_cases i
    · change w 0 = X 0 * (q0 - c) + c * X 0; linear_combination hq0
    · change w 1 = X 0 * q1 + c * X 1; linear_combination hq1
    · change w 2 = X 0 * q2 + c * X 2; linear_combination hq2
  refine ⟨(TrivSqZeroExt.inl qf : A0) + TrivSqZeroExt.inr (mkM3 qv), ?_⟩
  simp only [mul_add, TrivSqZeroExt.inl_mul_inl, TrivSqZeroExt.inl_mul_inr]
  apply TrivSqZeroExt.ext
  · simp [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, hqf]
  · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
    rw [← hw, hw_eq]
    change (Submodule.Quotient.mk ((X 0 : R3) • qv) : M3) =
      (Submodule.Quotient.mk ((X 0 : R3) • qv + c • baseVec3) : M3)
    apply (Submodule.Quotient.eq relSub3).mpr
    rw [Submodule.mem_span_singleton]
    exact ⟨-c, by funext i; simp⟩

private lemma smulRegular_A0_away_aux (i : Fin 3) {f g : R3} (hf_prime : Prime f)
    (hg_not : ¬ f ∣ g) {x' y' : A0}
    (hxy' : (TrivSqZeroExt.inl g : A0) * x' = (TrivSqZeroExt.inl f : A0) * y') :
    ∃ z : A0, (TrivSqZeroExt.inl (X i : R3) : A0) * x' = (TrivSqZeroExt.inl f : A0) * z := by
  have hfst' : g * x'.fst = f * y'.fst := by
    have := congrArg TrivSqZeroExt.fst hxy'; simpa using this
  obtain ⟨qf, hqf⟩ : f ∣ x'.fst :=
    (hf_prime.dvd_or_dvd ⟨y'.fst, hfst'⟩).resolve_left hg_not
  have hsnd' : g • x'.snd = f • y'.snd := by
    have := congrArg (TrivSqZeroExt.snd : A0 → M3) hxy'
    simpa [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl] using this
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective relSub3 x'.snd
  obtain ⟨w', hw'⟩ := Submodule.Quotient.mk_surjective relSub3 y'.snd
  have hrel' : g • w - f • w' ∈ relSub3 := by
    have : Submodule.mkQ relSub3 (g • w - f • w') = 0 := by
      rw [map_sub, map_smul, map_smul]
      change g • Submodule.Quotient.mk w - f • Submodule.Quotient.mk w' = 0
      rw [hw, hw', hsnd', sub_self]
    exact (Submodule.Quotient.mk_eq_zero relSub3).mp this
  obtain ⟨h, hh⟩ := Submodule.mem_span_singleton.mp hrel'
  have hcoord : ∀ j : Fin 3, f ∣ (X i * w j - X j * w i) := by
    intro j
    have hi_eq := congrFun hh i
    have hj_eq := congrFun hh j
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, baseVec3] at hi_eq hj_eq
    have hmul : g * (X i * w j - X j * w i) = f * (X i * w' j - X j * w' i) := by
      linear_combination -X i * hj_eq + X j * hi_eq
    exact (hf_prime.dvd_or_dvd ⟨X i * w' j - X j * w' i, hmul⟩).resolve_left hg_not
  choose qv hqv using hcoord
  have hXi_w : (X i : R3) • w = f • qv + w i • baseVec3 := by
    funext j; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, baseVec3]
    linear_combination hqv j
  refine ⟨(TrivSqZeroExt.inl (X i * qf) : A0) + TrivSqZeroExt.inr (mkM3 qv), ?_⟩
  rw [mul_add, TrivSqZeroExt.inl_mul_inl, TrivSqZeroExt.inl_mul_inr]
  apply TrivSqZeroExt.ext
  · simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, hqf]
    ring
  · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      smul_zero, add_zero, zero_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inr]
    rw [← hw]
    change (Submodule.Quotient.mk ((X i : R3) • w) : M3) = (Submodule.Quotient.mk (f • qv) : M3)
    rw [hXi_w]
    apply (Submodule.Quotient.eq relSub3).mpr
    rw [Submodule.mem_span_singleton]
    exact ⟨w i, by funext j; simp⟩

private lemma smulRegular_A0_loc_away (Q : Ideal A0) [Q.IsPrime]
    {i : Fin 3} (hi_not : (TrivSqZeroExt.inl (X i : R3) : A0) ∉ Q)
    {f g : R3} (hf_prime : Prime f) (hg_not : ¬ f ∣ g) :
    IsSMulRegular (QuotSMulTop (algebraMap A0 (Localization.AtPrime Q) (TrivSqZeroExt.inl f : A0))
      (Localization.AtPrime Q))
      (algebraMap A0 (Localization.AtPrime Q) (TrivSqZeroExt.inl g : A0)) := by
  rw [isSMulRegular_quotSMulTop_iff]
  intro xL yL hxyL
  obtain ⟨x, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl xL
  obtain ⟨y, ⟨t, ht⟩, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl yL
  have hmul_mk' : ∀ (a b : A0) (c : Q.primeCompl),
      algebraMap A0 (Localization.AtPrime Q) a * IsLocalization.mk' (Localization.AtPrime Q) b c =
        IsLocalization.mk' (Localization.AtPrime Q) (a * b) c := fun a b c => by
    rw [IsLocalization.mk'_eq_mul_mk'_one (M := Q.primeCompl) (S := Localization.AtPrime Q) b c,
      ← mul_assoc, ← map_mul, ← IsLocalization.mk'_eq_mul_mk'_one]
  have hmk : IsLocalization.mk' (Localization.AtPrime Q) ((TrivSqZeroExt.inl f : A0) * y) ⟨t, ht⟩ =
      IsLocalization.mk' (Localization.AtPrime Q) ((TrivSqZeroExt.inl g : A0) * x) ⟨s, hs⟩ := by
    rw [← hmul_mk', ← hmul_mk']
    exact hxyL.symm
  obtain ⟨⟨u, hu⟩, hux⟩ := IsLocalization.eq.mp hmk
  have hxy' : (TrivSqZeroExt.inl g : A0) * (u * t * x) =
      (TrivSqZeroExt.inl f : A0) * (u * s * y) := by
    linear_combination -hux
  obtain ⟨z, hz_eq⟩ := smulRegular_A0_away_aux i hf_prime hg_not hxy'
  have hden : (TrivSqZeroExt.inl (X i : R3) : A0) * (u * t * s) ∈ Q.primeCompl :=
    Q.primeCompl.mul_mem hi_not (Q.primeCompl.mul_mem (Q.primeCompl.mul_mem hu ht) hs)
  refine ⟨IsLocalization.mk' (Localization.AtPrime Q) z
    ⟨(TrivSqZeroExt.inl (X i : R3) : A0) * (u * t * s), hden⟩, ?_⟩
  rw [hmul_mk', ← hz_eq, IsLocalization.mk'_eq_iff_eq]
  congr 1
  ring

theorem isS2_A0 : IsS2 A0 := by
  intro Q _ n hn hdim
  let p : Ideal R3 := Q.comap (TrivSqZeroExt.inlHom R3 M3)
  have : p.IsPrime := Ideal.comap_isPrime _ _
  have hQdim : ringKrullDim (Localization.AtPrime Q) = Q.height :=
    IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q)
  have hn_ht : (n : ℕ∞) ≤ p.height := by
    have h1 : ((n : ℕ∞) : WithBot ℕ∞) ≤ (Q.height : WithBot ℕ∞) := hQdim ▸ hdim
    exact (WithBot.coe_le_coe.mp h1).trans (height_le_comap_A0 Q)
  interval_cases n
  · exact ⟨[], rfl, by simp, IsRegular.nil (R := Localization.AtPrime Q) (M := Localization.AtPrime Q)⟩
  · -- `n = 1`: `p ≠ ⊥`, pick nonzero `f ∈ p`.
    have hp_ne : p ≠ ⊥ := by
      intro hbot
      have h0 : p.height = 0 := Ideal.height_eq_zero_iff_eq_bot.mpr hbot
      rw [h0] at hn_ht; simp at hn_ht
    obtain ⟨f, hfp, hf0⟩ : ∃ f ∈ p, f ≠ 0 := by
      by_contra hall; push Not at hall
      exact hp_ne (le_antisymm (fun x hx => hall x hx) bot_le)
    have hreg : IsWeaklyRegular A0 [(TrivSqZeroExt.inl f : A0)] :=
      (isWeaklyRegular_singleton_iff A0 _).mpr (smulRegular_A0_inl hf0)
    have hmemQ : algebraMap A0 (Localization.AtPrime Q) (TrivSqZeroExt.inl f : A0) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime Q) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q _).mpr hfp
    have hloc := hreg.isRegular_of_isLocalization_of_mem (S := Localization.AtPrime Q) Q
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hfp)
    refine ⟨[algebraMap A0 (Localization.AtPrime Q) (TrivSqZeroExt.inl f : A0)], rfl, ?_, hloc⟩
    intro r hr
    simp only [List.mem_singleton] at hr; subst hr; exact hmemQ
  · -- `n = 2`
    by_cases hallX : ∀ i : Fin 3, X i ∈ p
    · have hmem0 : algebraMap A0 (Localization.AtPrime Q) (TrivSqZeroExt.inl (X 0 : R3) : A0) ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime Q) :=
        (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q _).mpr (hallX 0)
      have hmem1 : algebraMap A0 (Localization.AtPrime Q) (TrivSqZeroExt.inl (X 1 : R3) : A0) ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime Q) :=
        (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q _).mpr (hallX 1)
      have hloc := isWeaklyRegular_X0_X1_A0.isRegular_of_isLocalization_of_mem
        (S := Localization.AtPrime Q) Q (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact hallX 0
          · exact hallX 1)
      refine ⟨[algebraMap A0 (Localization.AtPrime Q) (TrivSqZeroExt.inl (X 0 : R3) : A0),
               algebraMap A0 (Localization.AtPrime Q) (TrivSqZeroExt.inl (X 1 : R3) : A0)], rfl, ?_, hloc⟩
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> assumption
    · push Not at hallX
      obtain ⟨i, hi_not⟩ := hallX
      have hp_ne : p ≠ ⊥ := by
        intro hbot
        have h0 : p.height = 0 := Ideal.height_eq_zero_iff_eq_bot.mpr hbot
        rw [h0] at hn_ht; simp at hn_ht
      obtain ⟨h₀, hh₀p, hh₀ne⟩ : ∃ h ∈ p, h ≠ 0 := by
        by_contra hall; push Not at hall
        exact hp_ne (le_antisymm (fun x hx => hall x hx) bot_le)
      obtain ⟨f, hf_prime, hfp⟩ := exists_prime_factor_mem hh₀ne hh₀p
      have hspan_prime : (Ideal.span ({f} : Set R3)).IsPrime :=
        (Ideal.span_singleton_prime hf_prime.ne_zero).mpr hf_prime
      have hspan_ht : (Ideal.span ({f} : Set R3)).height ≤ 1 := by
        have hmin : Ideal.span ({f} : Set R3) ∈ (Ideal.span ({f} : Set R3)).minimalPrimes :=
          ⟨⟨hspan_prime, le_rfl⟩, fun _ h _ => h.2⟩
        exact (Ideal.height_le_card_of_mem_minimalPrimes_span (by simp) hmin).trans (by simp)
      have hnot_le : ¬ p ≤ Ideal.span ({f} : Set R3) := by
        intro hle
        have h1 : p.height ≤ (Ideal.span ({f} : Set R3)).height := Ideal.height_mono hle
        have h2 : (2 : ℕ∞) ≤ 1 := hn_ht.trans (h1.trans hspan_ht)
        norm_num at h2
      obtain ⟨g, hgp, hg_not⟩ : ∃ g ∈ p, ¬ f ∣ g := by
        by_contra hall; push Not at hall
        exact hnot_le fun x hx => Ideal.mem_span_singleton.mpr (hall x hx)
      let af := algebraMap A0 (Localization.AtPrime Q) (TrivSqZeroExt.inl f : A0)
      let ag := algebraMap A0 (Localization.AtPrime Q) (TrivSqZeroExt.inl g : A0)
      have haf_mem : af ∈ IsLocalRing.maximalIdeal (Localization.AtPrime Q) :=
        (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q _).mpr hfp
      have hag_mem : ag ∈ IsLocalRing.maximalIdeal (Localization.AtPrime Q) :=
        (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q _).mpr hgp
      have haf_reg : IsSMulRegular (Localization.AtPrime Q) af := by
        have h1 : IsWeaklyRegular A0 [(TrivSqZeroExt.inl f : A0)] :=
          (isWeaklyRegular_singleton_iff A0 _).mpr (smulRegular_A0_inl hf_prime.ne_zero)
        exact (isWeaklyRegular_singleton_iff (Localization.AtPrime Q) af).mp
          (h1.of_isLocalization (Localization.AtPrime Q) Q.primeCompl)
      have hag_reg := smulRegular_A0_loc_away Q hi_not hf_prime hg_not
      have hreg2 : IsRegular (Localization.AtPrime Q) [af, ag] := by
        rw [IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal]
        · rw [isWeaklyRegular_cons_iff]
          exact ⟨haf_reg, (isWeaklyRegular_singleton_iff _ _).mpr hag_reg⟩
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> assumption
      refine ⟨[af, ag], rfl, ?_, hreg2⟩
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> assumption

end Counterexample

/-! ## Section 4: Étale local structure & finite presentation of `T` -/

section EtaleLocalStructure

open MvPolynomial

/-- Transfer `IsWeaklyRegular` across a ring equivalence (possibly across universes). -/
lemma isWeaklyRegular_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {rs : List R} (h : IsWeaklyRegular R rs) : IsWeaklyRegular S (rs.map e) := by
  let : RingHomInvPair e.toRingHom e.symm.toRingHom := ⟨e.symm_comp, e.comp_symm⟩
  let : RingHomInvPair e.symm.toRingHom e.toRingHom := ⟨e.comp_symm, e.symm_comp⟩
  let f : R ≃ₛₗ[e.toRingHom] S :=
    { e.toAddEquiv with map_smul' := fun r x => e.map_mul r x }
  exact (LinearEquiv.isWeaklyRegular_congr' f rs).mp h

/-- Transfer `IsRegular` across a ring equivalence (possibly across universes). -/
lemma isRegular_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {rs : List R} (h : IsRegular R rs) : IsRegular S (rs.map e) := by
  let : RingHomInvPair e.toRingHom e.symm.toRingHom := ⟨e.symm_comp, e.comp_symm⟩
  let : RingHomInvPair e.symm.toRingHom e.toRingHom := ⟨e.comp_symm, e.symm_comp⟩
  let f : R ≃ₛₗ[e.toRingHom] S :=
    { e.toAddEquiv with map_smul' := fun r x => e.map_mul r x }
  exact (LinearEquiv.isRegular_congr' f rs).mp h

lemma depthAtLeast_of_ringEquiv {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (e : R ≃+* S) {n : ℕ} (h : DepthAtLeast R n) :
    DepthAtLeast S n := by
  obtain ⟨xs, hlen, hmem, hreg⟩ := h
  refine ⟨xs.map e, by simp [hlen], ?_, isRegular_of_ringEquiv e hreg⟩
  intro y hy
  rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
  have hx' := hmem x hx
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx' ⊢
  intro hu
  apply hx'
  have := hu.map e.symm.toRingHom
  simpa using this

lemma isS2_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (hR : IsS2 R) :
    IsS2 S := by
  intro P _ n hn hdim
  let Q : Ideal R := P.comap e.toRingHom
  have : Q.IsPrime := Ideal.comap_isPrime e.toRingHom P
  have hmap : Q.primeCompl.map e.toMonoidHom = P.primeCompl := by
    ext y
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy; exact ⟨e.symm y, by change e (e.symm y) ∉ P; simpa using hy, e.apply_symm_apply y⟩
  let eLoc : Localization.AtPrime Q ≃+* Localization.AtPrime P :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime Q) (Localization.AtPrime P) e hmap
  have hdimQ : ((n : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime Q) := by
    rwa [ringKrullDim_eq_of_ringEquiv eLoc]
  exact depthAtLeast_of_ringEquiv eLoc (hR Q n hn hdimQ)

/-- Localization away from an idempotent `e` sends `e` to `1`, is surjective, and has kernel `(1 - e)`. -/
lemma algebraMap_eq_one_of_isIdempotentElem {S : Type*} [CommRing S] {e : S}
    (he : IsIdempotentElem e) :
    algebraMap S (Localization.Away e) e = 1 := by
  have hu : IsUnit (algebraMap S (Localization.Away e) e) :=
    IsLocalization.Away.algebraMap_isUnit e
  have hsq : algebraMap S (Localization.Away e) e * algebraMap S (Localization.Away e) e =
      algebraMap S (Localization.Away e) e * 1 := by
    rw [← map_mul, he.eq, mul_one]
  exact hu.mul_left_cancel hsq

lemma algebraMap_surjective_of_isIdempotentElem {S : Type*} [CommRing S] {e : S}
    (he : IsIdempotentElem e) :
    Function.Surjective (algebraMap S (Localization.Away e)) := by
  intro y
  obtain ⟨x, ⟨s, k, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers e) y
  refine ⟨x, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq]
  simp only [map_pow, algebraMap_eq_one_of_isIdempotentElem he, one_pow, mul_one]

lemma ker_algebraMap_of_isIdempotentElem {S : Type*} [CommRing S] {e : S}
    (he : IsIdempotentElem e) :
    RingHom.ker (algebraMap S (Localization.Away e)) = Ideal.span ({1 - e} : Set S) := by
  ext x
  simp only [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hx
    obtain ⟨⟨s, k, rfl⟩, hkx⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers e)
      (Localization.Away e) x).mp hx
    have hex : e * x = 0 := by
      cases k with
      | zero => simp at hkx; simp [hkx]
      | succ k =>
        have hpow : e ^ (k + 1) = e := by
          clear hkx
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, ih, he.eq]
        simpa [hpow] using hkx
    refine ⟨x, ?_⟩
    linear_combination hex
  · rintro ⟨q, rfl⟩
    rw [map_mul, map_sub, map_one, algebraMap_eq_one_of_isIdempotentElem he, sub_self, zero_mul]

/-- The coordinate variables `(X 0, ..., X (d-1))` form a weakly regular sequence in `ℂ[X₀, ..., X_{d-1}]`. -/
lemma isWeaklyRegular_X_mvPoly (d : ℕ) :
    IsWeaklyRegular (MvPolynomial (Fin d) ℂ)
      (List.ofFn (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℂ)) := by
  induction d with
  | zero =>
    change IsWeaklyRegular (MvPolynomial (Fin 0) ℂ) []
    exact IsWeaklyRegular.nil _ _
  | succ d ih =>
    rw [List.ofFn_succ, isWeaklyRegular_cons_iff']
    refine ⟨?_, ?_⟩
    · intro a b hab
      exact mul_left_cancel₀ (MvPolynomial.X_ne_zero (0 : Fin (d + 1))) hab
    · let g_ev : Fin (d + 1) → MvPolynomial (Fin d) ℂ := Fin.cons 0 MvPolynomial.X
      let ev0 : MvPolynomial (Fin (d + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin d) ℂ :=
        MvPolynomial.aeval g_ev
      have hev_rename : ∀ q : MvPolynomial (Fin d) ℂ, ev0 (MvPolynomial.rename Fin.succ q) = q := by
        intro q
        simp only [ev0, MvPolynomial.aeval_rename]
        have hcomp : g_ev ∘ Fin.succ = MvPolynomial.X := by
          funext i; simp [g_ev]
        rw [hcomp, MvPolynomial.aeval_X_left]
        rfl
      have hsurj : Function.Surjective ev0.toRingHom := fun q => ⟨MvPolynomial.rename Fin.succ q, hev_rename q⟩
      have hker : RingHom.ker ev0.toRingHom =
          Ideal.span ({(MvPolynomial.X (0 : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) ℂ)} :
            Set (MvPolynomial (Fin (d + 1)) ℂ)) := by
        ext p
        simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        constructor
        · intro hp
          rw [p.as_sum]
          apply Ideal.sum_mem
          intro μ hμ
          rw [mem_support_iff] at hμ
          have h0ne : μ 0 ≠ 0 := by
            intro h0z
            let ν : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => μ i.succ)
            have hc := congrArg (MvPolynomial.coeff ν) hp
            rw [p.as_sum, map_sum, coeff_sum, coeff_zero] at hc
            rw [Finset.sum_eq_single μ] at hc
            · rw [aeval_monomial, algebraMap_eq] at hc
              have hprod : (μ.prod fun i e => g_ev i ^ e) = monomial ν (1 : ℂ) := by
                rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ,
                  show g_ev 0 = 0 from rfl, h0z, pow_zero, one_mul, monomial_eq, map_one, one_mul,
                  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
                refine Finset.prod_congr rfl fun i _ => ?_
                simp [g_ev, ν]
              rw [hprod, C_mul_monomial, mul_one, coeff_monomial, if_pos rfl] at hc
              exact hμ hc
            · intro τ _ hne
              rw [aeval_monomial, algebraMap_eq]
              by_cases hτ0 : τ 0 = 0
              · let ν' : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => τ i.succ)
                have hprod : (τ.prod fun i e => g_ev i ^ e) = monomial ν' (1 : ℂ) := by
                  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ,
                    show g_ev 0 = 0 from rfl, hτ0, pow_zero, one_mul, monomial_eq, map_one, one_mul,
                    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
                  refine Finset.prod_congr rfl fun i _ => ?_
                  simp [g_ev, ν']
                rw [hprod, C_mul_monomial, mul_one, coeff_monomial, if_neg]
                intro heq
                apply hne
                ext i
                refine Fin.cases ?_ ?_ i
                · exact hτ0.trans h0z.symm
                · intro j
                  have := congrArg (fun f : Fin d →₀ ℕ => f j) heq
                  simpa [ν, ν'] using this
              · have h0p : (τ.prod fun i e => g_ev i ^ e) = 0 := by
                  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ,
                    show g_ev 0 = 0 from rfl, zero_pow hτ0, zero_mul]
                simp [h0p]
            · intro hnot; exact absurd (mem_support_iff.mpr hμ) hnot
          have hfac : monomial μ (p.coeff μ) =
              MvPolynomial.X 0 * monomial (μ - Finsupp.single 0 1) (p.coeff μ) := by
            rw [X, monomial_mul, one_mul]
            congr 2
            apply Finsupp.ext
            intro i
            refine Fin.cases ?_ ?_ i
            · simp; omega
            · intro j; simp [Fin.succ_ne_zero]
          rw [hfac]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
        · intro hp
          obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
          simp [ev0, g_ev]
      let I_sp : Ideal (MvPolynomial (Fin (d + 1)) ℂ) :=
        Ideal.span ({(MvPolynomial.X (0 : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) ℂ)} :
          Set (MvPolynomial (Fin (d + 1)) ℂ))
      have hsp : (MvPolynomial.X (0 : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) ℂ) •
          (⊤ : Ideal (MvPolynomial (Fin (d + 1)) ℂ)) = I_sp := by
        rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
      let eQ : (MvPolynomial (Fin (d + 1)) ℂ ⧸ I_sp) ≃+* MvPolynomial (Fin d) ℂ :=
        (Ideal.quotientEquivAlgOfEq ℂ hker.symm).toRingEquiv.trans
          (RingHom.quotientKerEquivOfSurjective hsurj)
      have hmap_eq : (List.ofFn (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℂ)).map eQ.symm =
          (List.ofFn fun i : Fin d => (MvPolynomial.X i.succ : MvPolynomial (Fin (d + 1)) ℂ)).map
            (Ideal.Quotient.mk I_sp) := by
        rw [List.map_ofFn, List.map_ofFn]
        congr 1
        funext i
        apply eQ.injective
        simp only [Function.comp_apply, eQ.apply_symm_apply]
        change MvPolynomial.X i = ev0 (MvPolynomial.X i.succ)
        simp [ev0, g_ev]
      have hreg_span : IsWeaklyRegular (MvPolynomial (Fin (d + 1)) ℂ ⧸ I_sp)
          ((List.ofFn fun i : Fin d => (MvPolynomial.X i.succ : MvPolynomial (Fin (d + 1)) ℂ)).map
            (Ideal.Quotient.mk I_sp)) := by
        rw [← hmap_eq]
        exact isWeaklyRegular_of_ringEquiv eQ.symm ih
      let eMod : (MvPolynomial (Fin (d + 1)) ℂ ⧸ I_sp) ≃ₗ[MvPolynomial (Fin (d + 1)) ℂ ⧸ I_sp]
          QuotSMulTop (MvPolynomial.X (0 : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) ℂ)
            (MvPolynomial (Fin (d + 1)) ℂ) :=
        { (Submodule.quotEquivOfEq I_sp
            ((MvPolynomial.X (0 : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) ℂ) • ⊤)
            hsp.symm).toAddEquiv with
          map_smul' := fun r x => by
            obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I_sp r
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I_sp x
            rfl }
      exact (LinearEquiv.isWeaklyRegular_congr eMod _).mp hreg_span

private abbrev R4 : Type := MvPolynomial (Fin 4) ℂ

private noncomputable def m4 : Ideal R4 := Ideal.span (Set.range (MvPolynomial.X : Fin 4 → R4))
private noncomputable def m3 : Ideal R3 := Ideal.span (Set.range (MvPolynomial.X : Fin 3 → R3))
private noncomputable def mA : Ideal A0 := m3.comap (TrivSqZeroExt.fstHom ℂ R3 M3).toRingHom

/-- Opaque wrapper around `A0` carrying its `R4`-algebra structure (via `X 3 ↦ 0`), avoiding
typeclass search loops between `TrivSqZeroExt.instModule` and `Algebra.toModule`. -/
private def A0Wrap : Type := A0

private noncomputable instance : CommRing A0Wrap := inferInstanceAs (CommRing A0)

private noncomputable def ev3_R4 : R4 →ₐ[ℂ] R3 :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]

private noncomputable instance : Algebra R4 A0Wrap :=
  ((TrivSqZeroExt.inlHom R3 M3).comp ev3_R4.toRingHom).toAlgebra

private noncomputable def toA0Wrap : A0 ≃+* A0Wrap := RingEquiv.refl A0

private lemma mvPoly_span_X_eq_ker_eval0 (d : ℕ) :
    Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℂ)) =
      RingHom.ker (MvPolynomial.eval (0 : Fin d → ℂ)) := by
  ext p
  simp only [RingHom.mem_ker]
  constructor
  · intro hp
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun r _ _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) hp
    rintro _ ⟨i, rfl⟩
    simp
  · intro hp
    rw [p.as_sum]
    apply Ideal.sum_mem
    intro μ hμ
    rw [mem_support_iff] at hμ
    by_cases hμ0 : μ = 0
    · subst hμ0
      have h0 : p.coeff 0 = 0 := by
        have := hp
        rw [MvPolynomial.eval_zero] at this
        exact this
      exact absurd h0 hμ
    · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hμ0
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
      have hfac : monomial μ (p.coeff μ) =
          MvPolynomial.X i * monomial (μ - Finsupp.single i 1) (p.coeff μ) := by
        rw [X, monomial_mul, one_mul]
        congr 2
        apply Finsupp.ext
        intro j
        by_cases hj : j = i
        · subst hj; simp; omega
        · simp [hj]
      rw [hfac]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

private instance m4_isMaximal : m4.IsMaximal := by
  rw [m4, mvPoly_span_X_eq_ker_eval0 4]
  have hsurj : Function.Surjective (MvPolynomial.eval (0 : Fin 4 → ℂ)) :=
    fun c => ⟨MvPolynomial.C c, by simp⟩
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact (RingHom.quotientKerEquivOfSurjective hsurj).toMulEquiv.isField (Field.toIsField ℂ)

private instance m3_isMaximal : m3.IsMaximal := by
  rw [m3, mvPoly_span_X_eq_ker_eval0 3]
  have hsurj : Function.Surjective (MvPolynomial.eval (0 : Fin 3 → ℂ)) :=
    fun c => ⟨MvPolynomial.C c, by simp⟩
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact (RingHom.quotientKerEquivOfSurjective hsurj).toMulEquiv.isField (Field.toIsField ℂ)

private instance mA_isMaximal : mA.IsMaximal := by
  have hker : mA = RingHom.ker ((MvPolynomial.eval (0 : Fin 3 → ℂ)).comp
      (TrivSqZeroExt.fstHom ℂ R3 M3).toRingHom) := by
    ext a
    simp [mA, m3, mvPoly_span_X_eq_ker_eval0 3]
  rw [hker]
  have hsurj : Function.Surjective ((MvPolynomial.eval (0 : Fin 3 → ℂ)).comp
      (TrivSqZeroExt.fstHom ℂ R3 M3).toRingHom) :=
    fun c => ⟨TrivSqZeroExt.inl (MvPolynomial.C c), by simp⟩
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact (RingHom.quotientKerEquivOfSurjective hsurj).toMulEquiv.isField (Field.toIsField ℂ)

/-- Helper linear map `(Fin 4 → R) →ₗ[R] T` sending `v ↦ v 0 • 1 + v 1 • u + v 2 • v + v 3 • w`. -/
def presMap {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] (u v w : T) :
    (Fin 4 → R) →ₗ[R] T where
  toFun a := a 0 • (1 : T) + a 1 • u + a 2 • v + a 3 • w
  map_add' a b := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' r a := by simp only [Pi.smul_apply, smul_assoc, smul_add, RingHom.id_apply]

/-- Bundled étale local data over a regular 4-dimensional local ring `R0` extracted from
a divisor realization `B / (b) ≃ₐ[ℂ] A0`. -/
structure EtaleData.{u} (B : Type u) [CommRing B] [Algebra ℂ B] (b : B) where
  R0 : Type
  instCommRingR0 : CommRing R0
  instNoetherianR0 : IsNoetherianRing R0
  instLocalR0 : IsLocalRing R0
  instDomainR0 : IsDomain R0
  instIC_R0 : IsIntegrallyClosed R0
  T : Type u
  instCommRingT : CommRing T
  instAlgR0T : Algebra R0 T
  instAlgBT : Algebra B T
  instFiniteR0T : Module.Finite R0 T
  instNoetherianT : IsNoetherianRing T
  instFlatBT : Module.Flat B T
  instUnramBT : Algebra.FormallyUnramified B T
  instEssFTBT : Algebra.EssFiniteType B T
  x : Fin 4 → R0
  c : Fin 3 → R0
  u' : T
  v' : T
  w' : T
  hm0 : @IsLocalRing.maximalIdeal R0 instCommRingR0.toCommSemiring instLocalR0 = Ideal.span (Set.range x)
  hx_reg : IsWeaklyRegular R0 (List.ofFn x)
  hdim_R0 : ringKrullDim R0 = 4
  ht_eq : algebraMap R0 T (x 3) = algebraMap B T b
  hf'_surj : Function.Surjective (@presMap R0 T instCommRingR0 instCommRingT instAlgR0T u' v' w')
  hf'_ker : LinearMap.ker (@presMap R0 T instCommRingR0 instCommRingT instAlgR0T u' v' w') =
      Submodule.span R0 ({![0, x 0 - c 0 * x 3, x 1 - c 1 * x 3, x 2 - c 2 * x 3]} : Set (Fin 4 → R0))

/-- Given a surjective `presMap u₀ v₀ w₀` with kernel `span {![a, r0, r1, r2]}`, shift `u₀, v₀, w₀`
by scalars `p0, p1, p2` so the kernel becomes `span {![0, r0, r1, r2]}`. -/
private lemma shift_presentation_from_ker {R0 T : Type*} [CommRing R0] [CommRing T] [Algebra R0 T]
    (u₀ v₀ w₀ : T) (a r0 r1 r2 : R0)
    (hf_surj : Function.Surjective (presMap (R := R0) u₀ v₀ w₀))
    (hf_ker : (presMap (R := R0) u₀ v₀ w₀).ker = Submodule.span R0 ({![a, r0, r1, r2]} : Set (Fin 4 → R0))) :
    ∃ u' v' w' : T,
      Function.Surjective (presMap (R := R0) u' v' w') ∧
      (presMap (R := R0) u' v' w').ker = Submodule.span R0 ({![0, r0, r1, r2]} : Set (Fin 4 → R0)) := by
  have hf_gen : ∀ y : T, ∃ i j k l : R0,
      y = algebraMap R0 T i + algebraMap R0 T j * u₀ + algebraMap R0 T k * v₀ + algebraMap R0 T l * w₀ := by
    intro y
    obtain ⟨v, rfl⟩ := hf_surj y
    refine ⟨v 0, v 1, v 2, v 3, ?_⟩
    simp [presMap, Algebra.smul_def]
  have hf_rel : algebraMap R0 T a + algebraMap R0 T r0 * u₀ +
      algebraMap R0 T r1 * v₀ + algebraMap R0 T r2 * w₀ = 0 := by
    have hmem : (![a, r0, r1, r2] : Fin 4 → R0) ∈ (presMap (R := R0) u₀ v₀ w₀).ker := by
      rw [hf_ker]; exact Submodule.subset_span rfl
    rw [LinearMap.mem_ker] at hmem
    simpa [presMap, Algebra.smul_def] using hmem
  have hf_ker_cond : ∀ i j k l : R0,
      algebraMap R0 T i + algebraMap R0 T j * u₀ + algebraMap R0 T k * v₀ + algebraMap R0 T l * w₀ = 0 →
      ∃ q : R0, j = q * r0 := by
    intro i j k l h0
    have hmem : (![i, j, k, l] : Fin 4 → R0) ∈ (presMap (R := R0) u₀ v₀ w₀).ker := by
      rw [LinearMap.mem_ker]
      simpa [presMap, Algebra.smul_def] using h0
    rw [hf_ker, Submodule.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    refine ⟨q, ?_⟩
    have := congrFun hq 1
    simpa using this.symm
  have ha_mem : a ∈ Ideal.span ({r0, r1, r2} : Set R0) :=
    scalar_mem (algebraMap R0 T) u₀ v₀ w₀ a r0 r1 r2 hf_gen hf_rel hf_ker_cond
  rw [Ideal.mem_span_insert] at ha_mem
  obtain ⟨p0, rest, hrest, ha_eq⟩ := ha_mem
  rw [Ideal.mem_span_pair] at hrest
  obtain ⟨p1, p2, rfl⟩ := hrest
  have ha' : a = p0 * r0 + p1 * r1 + p2 * r2 := by linear_combination ha_eq
  let u' : T := u₀ + algebraMap R0 T p0
  let v' : T := v₀ + algebraMap R0 T p1
  let w' : T := w₀ + algebraMap R0 T p2
  let shift : (Fin 4 → R0) ≃ₗ[R0] (Fin 4 → R0) :=
    { toFun := fun v => ![v 0 + p0 * v 1 + p1 * v 2 + p2 * v 3, v 1, v 2, v 3]
      invFun := fun v => ![v 0 - p0 * v 1 - p1 * v 2 - p2 * v 3, v 1, v 2, v 3]
      left_inv := fun v => by funext i; fin_cases i <;> (simp; try ring)
      right_inv := fun v => by funext i; fin_cases i <;> (simp; try ring)
      map_add' := fun a b => by funext i; fin_cases i <;> (simp; try ring)
      map_smul' := fun r a => by funext i; fin_cases i <;> (simp; try ring) }
  have hf'_eq : presMap (R := R0) u' v' w' = (presMap (R := R0) u₀ v₀ w₀).comp shift.toLinearMap := by
    ext v
    simp only [presMap, shift, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      u', v', w', Algebra.smul_def, map_add, map_mul]
    ring
  refine ⟨u', v', w', ?_, ?_⟩
  · rw [hf'_eq]
    exact hf_surj.comp shift.surjective
  · rw [hf'_eq, LinearMap.ker_comp, hf_ker]
    ext v
    simp only [Submodule.mem_comap, LinearEquiv.coe_coe, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have h0 : q * a = v 0 + p0 * v 1 + p1 * v 2 + p2 * v 3 := congrFun hq 0
      have h1 : q * r0 = v 1 := congrFun hq 1
      have h2 : q * r1 = v 2 := congrFun hq 2
      have h3 : q * r2 = v 3 := congrFun hq 3
      funext i; fin_cases i
      · change q * 0 = v 0
        linear_combination h0 - q * ha' - p0 * h1 - p1 * h2 - p2 * h3
      · exact h1
      · exact h2
      · exact h3
    · rintro ⟨q, rfl⟩
      refine ⟨q, ?_⟩
      funext i; fin_cases i
      · change q * a = q * 0 + p0 * (q * r0) + p1 * (q * r1) + p2 * (q * r2)
        linear_combination q * ha'
      · rfl
      · rfl
      · rfl

set_option maxHeartbeats 400000 in
/-- Helper: given `R0` local with `x : Fin 4 → R0`, `t = x 3`, `R4 → R0` sending `X i ↦ x i`,
and a surjective `π_T : T →ₐ[R0] R0 ⊗[R4] A0Wrap` with kernel `(t)` and `IsSMulRegular T t`,
produce the shifted presentation `f' : (Fin 4 → R0) →ₗ[R0] T` with `ker f' = span {![0, r 0, r 1, r 2]}`. -/
private lemma lift_and_shift_presentation
    {R0 : Type} [CommRing R0] [IsNoetherianRing R0] [IsLocalRing R0]
    {T : Type*} [CommRing T] [Algebra R0 T] [Module.Finite R0 T]
    [Algebra R4 R0]
    (x : Fin 4 → R0) (hx : ∀ i, x i = algebraMap R4 R0 (MvPolynomial.X i))
    (hm0 : IsLocalRing.maximalIdeal R0 = Ideal.span (Set.range x))
    (ht_reg : IsSMulRegular T (x 3))
    (π_T : T →ₐ[R0] R0 ⊗[R4] A0Wrap) (_hπ_surj : Function.Surjective π_T)
    (hπ_ker : RingHom.ker π_T.toRingHom = Ideal.span ({algebraMap R0 T (x 3)} : Set T))
    (u₀ v₀ w₀ : T)
    (hu₀ : π_T u₀ = (1 : R0) ⊗ₜ[R4] toA0Wrap (TrivSqZeroExt.inr (genM3 0) : A0))
    (hv₀ : π_T v₀ = (1 : R0) ⊗ₜ[R4] toA0Wrap (TrivSqZeroExt.inr (genM3 1) : A0))
    (hw₀ : π_T w₀ = (1 : R0) ⊗ₜ[R4] toA0Wrap (TrivSqZeroExt.inr (genM3 2) : A0)) :
    ∃ (c : Fin 3 → R0) (u' v' w' : T),
      Function.Surjective (presMap (R := R0) u' v' w') ∧
      (presMap (R := R0) u' v' w').ker =
        Submodule.span R0 ({![0, x 0 - c 0 * x 3, x 1 - c 1 * x 3, x 2 - c 2 * x 3]} : Set (Fin 4 → R0)) := by
  let t : R0 := x 3
  let I_t : Ideal R0 := Ideal.span ({t} : Set R0)
  let R0bar := R0 ⧸ I_t
  let mk_t : R0 →+* R0bar := Ideal.Quotient.mk I_t
  let φ3 : R3 →+* R0bar :=
    MvPolynomial.eval₂Hom (mk_t.comp ((algebraMap R4 R0).comp MvPolynomial.C))
      (fun i : Fin 3 => mk_t (x i.castSucc))
  have hφ3_eq : ∀ p : R4, φ3 (ev3_R4 p) = mk_t (algebraMap R4 R0 p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      simp [φ3, ev3_R4, MvPolynomial.algebraMap_eq]
    | add p q hp hq =>
      simp [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, map_mul, hp]
      congr 1
      fin_cases i
      · simp [φ3, ev3_R4, hx]
      · simp [φ3, ev3_R4, hx]
      · simp [φ3, ev3_R4, hx]
      · dsimp only
        rw [show ev3_R4 (MvPolynomial.X ⟨3, by omega⟩) = 0 by simp [ev3_R4], map_zero]
        symm
        change mk_t (algebraMap R4 R0 (MvPolynomial.X 3)) = 0
        rw [← hx 3]
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_singleton t))
  let xbar : Fin 3 → R0bar := fun i => mk_t (x i.castSucc)
  let relBar : Submodule R0bar (Fin 3 → R0bar) := Submodule.span R0bar ({xbar} : Set (Fin 3 → R0bar))
  let Mbar := (Fin 3 → R0bar) ⧸ relBar
  let : Module R3 Mbar := Module.compHom Mbar φ3
  let mapM3 : M3 →ₗ[R3] Mbar :=
    Submodule.liftQ relSub3
      { toFun := fun v : Fin 3 → R3 => Submodule.Quotient.mk (p := relBar) (fun i => φ3 (v i))
        map_add' := fun a b => by
          have : (fun i => φ3 ((a + b) i)) = (fun i => φ3 (a i)) + (fun i => φ3 (b i)) := by
            funext i; simp [map_add]
          rw [this, Submodule.Quotient.mk_add]
        map_smul' := fun r a => by
          have : (fun i => φ3 ((r • a) i)) = φ3 r • (fun i => φ3 (a i)) := by
            funext i; simp [map_mul]
          rw [this, RingHom.id_apply, Submodule.Quotient.mk_smul]
          rfl }
      (by
        intro v hv
        rw [LinearMap.mem_ker]
        obtain ⟨h, rfl⟩ := Submodule.mem_span_singleton.mp hv
        change Submodule.Quotient.mk (p := relBar) (fun i => φ3 ((h • baseVec3) i)) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine Submodule.mem_span_singleton.mpr ⟨φ3 h, ?_⟩
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, baseVec3, map_mul, xbar, φ3, eval₂Hom_X'])
  let : Module R0 Mbar := Module.compHom Mbar mk_t
  let : Module R0 R0bar := Module.compHom R0bar mk_t
  let : Module R4 Mbar := Module.compHom Mbar (mk_t.comp (algebraMap R4 R0))
  let : Module R4 R0bar := Module.compHom R0bar (mk_t.comp (algebraMap R4 R0))
  let mapA0 : A0Wrap →+ (R0bar × Mbar) :=
    { toFun := fun a => (φ3 (toA0Wrap.symm a).fst, mapM3 (toA0Wrap.symm a).snd)
      map_zero' := by simp
      map_add' := fun a b => by ext <;> simp [map_add] }
  have hmapA0_smul : ∀ (p : R4) (a : A0Wrap), mapA0 (p • a) = algebraMap R4 R0 p • mapA0 a := by
    intro p a
    have hp : toA0Wrap.symm (p • a) = (TrivSqZeroExt.inl (ev3_R4 p) : A0) * toA0Wrap.symm a := rfl
    apply Prod.ext
    · change φ3 (toA0Wrap.symm (p • a)).fst = mk_t (algebraMap R4 R0 p) * φ3 (toA0Wrap.symm a).fst
      rw [hp, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, map_mul, hφ3_eq p]
    · change mapM3 (toA0Wrap.symm (p • a)).snd = mk_t (algebraMap R4 R0 p) • mapM3 (toA0Wrap.symm a).snd
      rw [hp, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
        smul_zero, add_zero, mapM3.map_smul, ← hφ3_eq p]
      rfl
  let ψ_inv : R0 ⊗[R4] A0Wrap →ₗ[R4] (R0bar × Mbar) :=
    TensorProduct.lift (LinearMap.mk₂ R4 (fun (r : R0) (a : A0Wrap) => r • mapA0 a)
      (fun r₁ r₂ a => add_smul r₁ r₂ (mapA0 a))
      (fun p r a => by
        rw [Algebra.smul_def]
        apply Prod.ext
        · change mk_t (algebraMap R4 R0 p * r) * φ3 (toA0Wrap.symm a).fst =
            mk_t (algebraMap R4 R0 p) * (mk_t r * φ3 (toA0Wrap.symm a).fst)
          rw [map_mul, mul_assoc]
        · change mk_t (algebraMap R4 R0 p * r) • mapM3 (toA0Wrap.symm a).snd =
            mk_t (algebraMap R4 R0 p) • (mk_t r • mapM3 (toA0Wrap.symm a).snd)
          rw [map_mul, mul_smul])
      (fun r a b => by rw [map_add, smul_add])
      (fun p r a => by
        rw [hmapA0_smul p a]
        apply Prod.ext
        · change mk_t r * (mk_t (algebraMap R4 R0 p) * φ3 (toA0Wrap.symm a).fst) =
            mk_t (algebraMap R4 R0 p) * (mk_t r * φ3 (toA0Wrap.symm a).fst)
          ring
        · change mk_t r • (mk_t (algebraMap R4 R0 p) • mapM3 (toA0Wrap.symm a).snd) =
            mk_t (algebraMap R4 R0 p) • (mk_t r • mapM3 (toA0Wrap.symm a).snd)
          exact smul_comm _ _ _))
  -- Helper: surjectivity of `π_T ∘ presMap u₀ v₀ w₀` onto `R0 ⊗[R4] A0Wrap`.
  let f : (Fin 4 → R0) →ₗ[R0] T := presMap u₀ v₀ w₀
  have hf_bar_surj : Function.Surjective (π_T.toLinearMap.comp f) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add z₁ z₂ ih₁ ih₂ =>
      obtain ⟨v₁, hv₁⟩ := ih₁
      obtain ⟨v₂, hv₂⟩ := ih₂
      exact ⟨v₁ + v₂, by simp [map_add, hv₁, hv₂]⟩
    | tmul r aW =>
      let a : A0 := toA0Wrap.symm aW
      have haW : aW = toA0Wrap a := (toA0Wrap.apply_symm_apply aW).symm
      have ha_split : a = TrivSqZeroExt.inl a.fst + TrivSqZeroExt.inr a.snd := by ext <;> simp
      have hlift3 : ∀ q : R3, ∃ p : R4, ev3_R4 p = q := fun q =>
        ⟨MvPolynomial.rename Fin.castSucc q, by
          simp only [ev3_R4, MvPolynomial.aeval_rename]
          have hcomp : (![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0] : Fin 4 → R3) ∘
              Fin.castSucc = MvPolynomial.X := by funext i; fin_cases i <;> rfl
          rw [hcomp, MvPolynomial.aeval_X_left]; rfl⟩
      obtain ⟨p0, hp0⟩ := hlift3 a.fst
      obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective relSub3 a.snd
      have hwi : ∀ i : Fin 3, ∃ p : R4, ev3_R4 p = w i := fun i => hlift3 (w i)
      choose pw hpw using hwi
      let v : Fin 4 → R0 :=
        ![r * algebraMap R4 R0 p0, r * algebraMap R4 R0 (pw 0),
          r * algebraMap R4 R0 (pw 1), r * algebraMap R4 R0 (pw 2)]
      refine ⟨v, ?_⟩
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, f, presMap, LinearMap.coe_mk,
        AddHom.coe_mk, map_add, map_smul, map_one, hu₀, hv₀, hw₀]
      have hterm0 : v 0 • (1 : R0 ⊗[R4] A0Wrap) = r ⊗ₜ[R4] toA0Wrap (TrivSqZeroExt.inl a.fst : A0) := by
        change (r * algebraMap R4 R0 p0) • ((1 : R0) ⊗ₜ[R4] (1 : A0Wrap)) = _
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, mul_comm r, ← Algebra.smul_def,
          TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        congr 1
        change toA0Wrap (TrivSqZeroExt.inl (ev3_R4 p0) : A0) = toA0Wrap (TrivSqZeroExt.inl a.fst : A0)
        rw [hp0]
      have hterm_i : ∀ (i : Fin 3),
          (r * algebraMap R4 R0 (pw i)) • ((1 : R0) ⊗ₜ[R4] toA0Wrap (TrivSqZeroExt.inr (genM3 i) : A0)) =
            r ⊗ₜ[R4] toA0Wrap (TrivSqZeroExt.inr (w i • genM3 i) : A0) := by
        intro i
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, mul_comm r, ← Algebra.smul_def,
          TensorProduct.smul_tmul, Algebra.smul_def]
        congr 1
        change toA0Wrap ((TrivSqZeroExt.inl (ev3_R4 (pw i)) : A0) * TrivSqZeroExt.inr (genM3 i)) = _
        rw [hpw i, TrivSqZeroExt.inl_mul_inr]
      have h0 : v 0 • (1 : R0 ⊗[R4] A0Wrap) = r ⊗ₜ[R4] toA0Wrap (TrivSqZeroExt.inl a.fst : A0) := hterm0
      have h1 : v 1 • ((1 : R0) ⊗ₜ[R4] toA0Wrap (TrivSqZeroExt.inr (genM3 0) : A0)) =
          r ⊗ₜ[R4] toA0Wrap (TrivSqZeroExt.inr (w 0 • genM3 0) : A0) := hterm_i 0
      have h2 : v 2 • ((1 : R0) ⊗ₜ[R4] toA0Wrap (TrivSqZeroExt.inr (genM3 1) : A0)) =
          r ⊗ₜ[R4] toA0Wrap (TrivSqZeroExt.inr (w 1 • genM3 1) : A0) := hterm_i 1
      have h3 : v 3 • ((1 : R0) ⊗ₜ[R4] toA0Wrap (TrivSqZeroExt.inr (genM3 2) : A0)) =
          r ⊗ₜ[R4] toA0Wrap (TrivSqZeroExt.inr (w 2 • genM3 2) : A0) := hterm_i 2
      rw [h0, h1, h2, h3, ← TensorProduct.tmul_add, ← TensorProduct.tmul_add, ← TensorProduct.tmul_add, haW]
      congr 1
      rw [← map_add, ← map_add, ← map_add]
      congr 1
      rw [ha_split, ← hw]
      have hw_sum : (Submodule.Quotient.mk w : M3) =
          w 0 • genM3 0 + w 1 • genM3 1 + w 2 • genM3 2 := by
        have hvec : w = w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1 + w 2 • Pi.single 2 1 := by
          funext j; fin_cases j <;> simp
        conv_lhs => rw [hvec]
        change relSub3.mkQ _ = _
        simp only [map_add, map_smul]; rfl
      rw [hw_sum]
      ext <;> simp [add_assoc]
  -- Apply `lift_presentation` with `c_base = ![0, x 0, x 1, x 2]`!
  let c_base : Fin 4 → R0 := ![0, x 0, x 1, x 2]
  have ht_jac : t ∈ Ideal.jacobson (⊥ : Ideal R0) := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top, hm0]
    exact Ideal.subset_span ⟨3, rfl⟩
  have hgen : ∀ y : T, ∃ v z, f v + t • z = y := by
    intro y
    obtain ⟨v, hv⟩ := hf_bar_surj (π_T y)
    have hdiff : y - f v ∈ RingHom.ker π_T.toRingHom := by
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub]
      exact sub_eq_zero.mpr hv.symm
    rw [hπ_ker, Ideal.mem_span_singleton] at hdiff
    obtain ⟨z, hz⟩ := hdiff
    refine ⟨v, z, ?_⟩
    rw [Algebra.smul_def, ← hz]
    abel
  have hrel : ∃ y : T, f c_base = t • y := by
    have h0 : π_T (f c_base) = 0 := by
      simp only [f, presMap, LinearMap.coe_mk, AddHom.coe_mk, c_base, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, zero_smul, zero_add, map_add, map_smul, hu₀, hv₀, hw₀]
      have hx_term : ∀ i : Fin 3,
          x i.castSucc • ((1 : R0) ⊗ₜ[R4] toA0Wrap (TrivSqZeroExt.inr (genM3 i) : A0)) =
            (1 : R0) ⊗ₜ[R4] toA0Wrap (TrivSqZeroExt.inr ((MvPolynomial.X i : R3) • genM3 i) : A0) := by
        intro i
        rw [hx i.castSucc, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
          Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.smul_def]
        have : ev3_R4 (MvPolynomial.X i.castSucc) = MvPolynomial.X i := by
          fin_cases i <;> simp [ev3_R4]
        congr 1
        change toA0Wrap ((TrivSqZeroExt.inl (ev3_R4 (MvPolynomial.X i.castSucc)) : A0) *
          TrivSqZeroExt.inr (genM3 i)) = _
        rw [this, TrivSqZeroExt.inl_mul_inr]
      have hx0 : x 0 = x (Fin.castSucc 0) := rfl
      have hx1 : x 1 = x (Fin.castSucc 1) := rfl
      have hx2 : x 2 = x (Fin.castSucc 2) := rfl
      rw [hx0, hx1, hx2, hx_term 0, hx_term 1, hx_term 2, ← TensorProduct.tmul_add, ← TensorProduct.tmul_add]
      have hsum : (TrivSqZeroExt.inr ((MvPolynomial.X 0 : R3) • genM3 0) : A0) +
          TrivSqZeroExt.inr ((MvPolynomial.X 1 : R3) • genM3 1) +
          TrivSqZeroExt.inr ((MvPolynomial.X 2 : R3) • genM3 2) = 0 := by
        have hm0' : (MvPolynomial.X 0 : R3) • genM3 0 + (MvPolynomial.X 1 : R3) • genM3 1 +
            (MvPolynomial.X 2 : R3) • genM3 2 = 0 := by
          change relSub3.mkQ (MvPolynomial.X 0 • Pi.single 0 1 + MvPolynomial.X 1 • Pi.single 1 1 +
            MvPolynomial.X 2 • Pi.single 2 1) = 0
          have hbv : MvPolynomial.X 0 • Pi.single (0 : Fin 3) (1 : R3) +
              MvPolynomial.X 1 • Pi.single 1 1 + MvPolynomial.X 2 • Pi.single 2 1 = baseVec3 := by
            funext i; fin_cases i <;> simp [baseVec3]
          rw [hbv]
          exact (Submodule.Quotient.mk_eq_zero relSub3).mpr (Submodule.subset_span rfl)
        apply TrivSqZeroExt.ext <;> simp [hm0']
      rw [← map_add, ← map_add, hsum, map_zero, TensorProduct.tmul_zero]
    have hmem : f c_base ∈ RingHom.ker π_T.toRingHom := h0
    rw [hπ_ker, Ideal.mem_span_singleton] at hmem
    obtain ⟨y, hy⟩ := hmem
    exact ⟨y, by rw [Algebra.smul_def, hy]⟩
  have hker : ∀ v : Fin 4 → R0, f v = 0 → ∃ (r : R0) (z : Fin 4 → R0), r • c_base + t • z = v := by
    intro v hv
    have hπ0 : π_T (f v) = 0 := by rw [hv, map_zero]
    have hψ0 : ψ_inv (π_T (f v)) = 0 := by rw [hπ0, map_zero]
    have hψ_eval : ψ_inv (π_T (f v)) =
        (mk_t (v 0), Submodule.Quotient.mk (p := relBar) ![mk_t (v 1), mk_t (v 2), mk_t (v 3)]) := by
      have hterm : ∀ (r : R0) (a : A0Wrap), ψ_inv (r • ((1 : R0) ⊗ₜ[R4] a)) = r • mapA0 a := by
        intro r a
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        exact TensorProduct.lift.tmul r a
      have h1_tmul : (1 : R0 ⊗[R4] A0Wrap) = (1 : R0) ⊗ₜ[R4] (1 : A0Wrap) := rfl
      simp only [f, presMap, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, map_one,
        hu₀, hv₀, hw₀, h1_tmul, hterm]
      apply Prod.ext
      · change mk_t (v 0) * φ3 1 + mk_t (v 1) * φ3 0 + mk_t (v 2) * φ3 0 + mk_t (v 3) * φ3 0 = mk_t (v 0)
        simp
      · change mk_t (v 0) • mapM3 0 + mk_t (v 1) • mapM3 (genM3 0) +
            mk_t (v 2) • mapM3 (genM3 1) + mk_t (v 3) • mapM3 (genM3 2) =
          Submodule.Quotient.mk (p := relBar) ![mk_t (v 1), mk_t (v 2), mk_t (v 3)]
        rw [map_zero, smul_zero, zero_add]
        have hg : ∀ i : Fin 3, mapM3 (genM3 i) =
            Submodule.Quotient.mk (p := relBar) (Pi.single i (1 : R0bar)) := fun i =>
          congrArg (Submodule.Quotient.mk (p := relBar)) (funext fun j => by
            by_cases hji : j = i
            · subst hji; rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
            · rw [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hji, map_zero])
        rw [hg 0, hg 1, hg 2, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
          ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add]
        apply congrArg (Submodule.Quotient.mk (p := relBar))
        funext j
        fin_cases j
        · change mk_t (v 1) * 1 + mk_t (v 2) * 0 + mk_t (v 3) * 0 = mk_t (v 1); ring
        · change mk_t (v 1) * 0 + mk_t (v 2) * 1 + mk_t (v 3) * 0 = mk_t (v 2); ring
        · change mk_t (v 1) * 0 + mk_t (v 2) * 0 + mk_t (v 3) * 1 = mk_t (v 3); ring
    rw [hψ_eval] at hψ0
    have hv0_mem : v 0 ∈ I_t := (Ideal.Quotient.eq_zero_iff_mem).mp (congrArg Prod.fst hψ0)
    obtain ⟨z0, hz0⟩ := Ideal.mem_span_singleton.mp hv0_mem
    have hM0 : Submodule.Quotient.mk (p := relBar) ![mk_t (v 1), mk_t (v 2), mk_t (v 3)] = 0 :=
      congrArg Prod.snd hψ0
    obtain ⟨rbar, hrbar⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero relBar).mp hM0)
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective rbar
    have hdiff_mem : ∀ i : Fin 3, v i.succ - r * x i.castSucc ∈ I_t := by
      intro i
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul]
      have hi := congrFun hrbar i
      fin_cases i
      · exact sub_eq_zero.mpr (by simpa [xbar] using hi.symm)
      · exact sub_eq_zero.mpr (by simpa [xbar] using hi.symm)
      · exact sub_eq_zero.mpr (by simpa [xbar] using hi.symm)
    have hdz : ∀ i : Fin 3, ∃ zi : R0, v i.succ - r * x i.castSucc = t * zi :=
      fun i => Ideal.mem_span_singleton.mp (hdiff_mem i)
    choose z13 hz13 using hdz
    refine ⟨r, ![z0, z13 0, z13 1, z13 2], ?_⟩
    funext i; fin_cases i
    · change r * 0 + t * z0 = v 0
      linear_combination -hz0
    · change r * x 0 + t * z13 0 = v 1
      have h0' : v 1 - r * x 0 = t * z13 0 := hz13 0
      linear_combination -h0'
    · change r * x 1 + t * z13 1 = v 2
      have h1' : v 2 - r * x 1 = t * z13 1 := hz13 1
      linear_combination -h1'
    · change r * x 2 + t * z13 2 = v 3
      have h2' : v 3 - r * x 2 = t * z13 2 := hz13 2
      linear_combination -h2'
  obtain ⟨hf_surj, w_lift, hf_ker⟩ := lift_presentation f t ht_jac ht_reg c_base hgen hrel hker
  -- Let `a := -t * w_lift 0`, `c := fun i => w_lift i.succ`, `r_i := x i - c i * t`.
  let a : R0 := -(t * w_lift 0)
  let c : Fin 3 → R0 := fun i => w_lift i.succ
  let r0 : R0 := x 0 - c 0 * t
  let r1 : R0 := x 1 - c 1 * t
  let r2 : R0 := x 2 - c 2 * t
  have hgen_vec : c_base - t • w_lift = ![a, r0, r1, r2] := by
    funext i; fin_cases i
    · change 0 - t * w_lift 0 = -(t * w_lift 0); ring
    · change x 0 - t * w_lift 1 = x 0 - w_lift 1 * t; ring
    · change x 1 - t * w_lift 2 = x 1 - w_lift 2 * t; ring
    · change x 2 - t * w_lift 3 = x 2 - w_lift 3 * t; ring
  rw [hgen_vec] at hf_ker
  obtain ⟨u', v', w', hf'_surj, hf'_ker⟩ :=
    shift_presentation_from_ker u₀ v₀ w₀ a r0 r1 r2 hf_surj hf_ker
  exact ⟨c, u', v', w', hf'_surj, hf'_ker⟩

private lemma finite_R4_A0Wrap : Module.Finite R4 A0Wrap := by
  refine Module.Finite.of_surjective
    ({ toFun := fun v : Fin 4 → R4 =>
         algebraMap R4 A0Wrap (v 0) +
           algebraMap R4 A0Wrap (v 1) * toA0Wrap (TrivSqZeroExt.inr (genM3 0) : A0) +
           algebraMap R4 A0Wrap (v 2) * toA0Wrap (TrivSqZeroExt.inr (genM3 1) : A0) +
           algebraMap R4 A0Wrap (v 3) * toA0Wrap (TrivSqZeroExt.inr (genM3 2) : A0)
       map_add' := fun a b => by simp only [Pi.add_apply, map_add]; ring
       map_smul' := fun r a => by
         simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def]
         ring } : (Fin 4 → R4) →ₗ[R4] A0Wrap) ?_
  intro aW
  let a : A0 := toA0Wrap.symm aW
  have haW : aW = toA0Wrap a := (toA0Wrap.apply_symm_apply aW).symm
  have ha_split : a = TrivSqZeroExt.inl a.fst + TrivSqZeroExt.inr a.snd := by ext <;> simp
  have hlift3 : ∀ q : R3, ∃ p : R4, ev3_R4 p = q := fun q =>
    ⟨MvPolynomial.rename Fin.castSucc q, by
      simp only [ev3_R4, MvPolynomial.aeval_rename]
      have hcomp : (![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0] : Fin 4 → R3) ∘
          Fin.castSucc = MvPolynomial.X := by funext i; fin_cases i <;> rfl
      rw [hcomp, MvPolynomial.aeval_X_left]; rfl⟩
  obtain ⟨p0, hp0⟩ := hlift3 a.fst
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective relSub3 a.snd
  choose pw hpw using fun i : Fin 3 => hlift3 (w i)
  refine ⟨![p0, pw 0, pw 1, pw 2], ?_⟩
  rw [haW]
  change toA0Wrap (TrivSqZeroExt.inl (ev3_R4 p0) : A0) +
      toA0Wrap (TrivSqZeroExt.inl (ev3_R4 (pw 0)) : A0) * toA0Wrap (TrivSqZeroExt.inr (genM3 0) : A0) +
      toA0Wrap (TrivSqZeroExt.inl (ev3_R4 (pw 1)) : A0) * toA0Wrap (TrivSqZeroExt.inr (genM3 1) : A0) +
      toA0Wrap (TrivSqZeroExt.inl (ev3_R4 (pw 2)) : A0) * toA0Wrap (TrivSqZeroExt.inr (genM3 2) : A0) =
    toA0Wrap a
  rw [hp0, hpw 0, hpw 1, hpw 2, ← map_mul, ← map_mul, ← map_mul,
    ← map_add, ← map_add, ← map_add]
  congr 1
  simp only [TrivSqZeroExt.inl_mul_inr]
  rw [ha_split, ← hw]
  have hw_sum : (Submodule.Quotient.mk w : M3) =
      w 0 • genM3 0 + w 1 • genM3 1 + w 2 • genM3 2 := by
    have hvec : w = w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1 + w 2 • Pi.single 2 1 := by
      funext j; fin_cases j <;> simp
    conv_lhs => rw [hvec]
    change relSub3.mkQ _ = _
    simp only [map_add, map_smul]; rfl
  rw [hw_sum]
  ext <;> simp [add_assoc]

private lemma eq_of_split_over {R' : Type} [CommRing R'] [Algebra R4 R']
    {B : Type*} [CommRing B] [Algebra ℂ B] [Algebra R4 B] [IsScalarTower ℂ R4 B]
    (P : Ideal R') (q : Ideal B) (P'' P' : Ideal (R' ⊗[R4] B))
    (hP''_P : P''.comap (algebraMap R' (R' ⊗[R4] B)) = P)
    (hP'_P : P'.comap (algebraMap R' (R' ⊗[R4] B)) = P)
    (hP''_q : P''.comap (Algebra.TensorProduct.includeRight (R := R4) (A := R')).toRingHom = q)
    (hP'_q : P'.comap (Algebra.TensorProduct.includeRight (R := R4) (A := R')).toRingHom = q)
    (hB_split : ∀ y : B, ∃ c : ℂ, y - algebraMap ℂ B c ∈ q) :
    P'' = P' := by
  have hS'_split : ∀ z : R' ⊗[R4] B, ∃ r' : R', z - algebraMap R' (R' ⊗[R4] B) r' ∈ P'' ⊓ P' := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add a c ha hc =>
      obtain ⟨ra, hra⟩ := ha
      obtain ⟨rc, hrc⟩ := hc
      refine ⟨ra + rc, ?_⟩
      rw [map_add, ← sub_add_sub_comm]
      exact Ideal.add_mem _ hra hrc
    | tmul r' y =>
      obtain ⟨c, hc⟩ := hB_split y
      refine ⟨algebraMap R4 R' (MvPolynomial.C c) * r', ?_⟩
      have hdecomp : r' ⊗ₜ[R4] y -
            algebraMap R' (R' ⊗[R4] B) (algebraMap R4 R' (MvPolynomial.C c) * r') =
          algebraMap R' (R' ⊗[R4] B) r' *
            Algebra.TensorProduct.includeRight (R := R4) (A := R') (y - algebraMap ℂ B c) := by
        have hc_eq : algebraMap ℂ B c = algebraMap R4 B (MvPolynomial.C c) := by
          rw [IsScalarTower.algebraMap_apply ℂ R4 B, MvPolynomial.algebraMap_eq]
        have hterm : (algebraMap R4 R' (MvPolynomial.C c) * r') ⊗ₜ[R4] (1 : B) =
            r' ⊗ₜ[R4] algebraMap R4 B (MvPolynomial.C c) := by
          rw [← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        change r' ⊗ₜ[R4] y - (algebraMap R4 R' (MvPolynomial.C c) * r') ⊗ₜ[R4] (1 : B) =
          (r' ⊗ₜ[R4] (1 : B)) * ((1 : R') ⊗ₜ[R4] (y - algebraMap ℂ B c))
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.tmul_sub,
          hc_eq, hterm]
      rw [hdecomp]
      refine ⟨?_, ?_⟩
      · exact P''.mul_mem_left _ (by rw [← hP''_q] at hc; exact hc)
      · exact P'.mul_mem_left _ (by rw [← hP'_q] at hc; exact hc)
  ext z
  obtain ⟨r', hr'⟩ := hS'_split z
  have h1 : z ∈ P'' ↔ algebraMap R' (R' ⊗[R4] B) r' ∈ P'' :=
    ⟨fun hz => by have := P''.sub_mem hz hr'.1; rwa [sub_sub_cancel] at this,
     fun hr => by have := P''.add_mem hr'.1 hr; rwa [sub_add_cancel] at this⟩
  have h2 : z ∈ P' ↔ algebraMap R' (R' ⊗[R4] B) r' ∈ P' :=
    ⟨fun hz => by have := P'.sub_mem hz hr'.2; rwa [sub_sub_cancel] at this,
     fun hr => by have := P'.add_mem hr'.2 hr; rwa [sub_add_cancel] at this⟩
  rw [h1, h2]
  have hp1 : algebraMap R' (R' ⊗[R4] B) r' ∈ P'' ↔ r' ∈ P := by rw [← hP''_P]; rfl
  have hp2 : algebraMap R' (R' ⊗[R4] B) r' ∈ P' ↔ r' ∈ P := by rw [← hP'_P]; rfl
  rw [hp1, hp2]

set_option maxHeartbeats 1200000 in
/-- Main theorem of Section 4: given a finitely generated `ℂ`-algebra `B` with nonzerodivisor `b`
such that `B / (b) ≃ₐ[ℂ] A0`, extract the étale local data `EtaleData B b`. -/
theorem exists_etale_data.{u} (B : Type u) [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
    (b : B) (hb_nzd : b ∈ nonZeroDivisors B)
    (eBA : (B ⧸ Ideal.span ({b} : Set B)) ≃ₐ[ℂ] A0) :
    Nonempty (EtaleData.{u} B b) := by
  let π : B →ₐ[ℂ] A0 := eBA.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span ({b} : Set B)))
  have hπ_surj : Function.Surjective π := eBA.surjective.comp Ideal.Quotient.mk_surjective
  have hπ_ker : RingHom.ker π.toRingHom = Ideal.span ({b} : Set B) := by
    ext y
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, π, AlgHom.comp_apply,
      Ideal.Quotient.mkₐ_eq_mk]
    rw [map_eq_zero_iff eBA.toAlgHom eBA.injective, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨x₀, hx₀⟩ := hπ_surj (TrivSqZeroExt.inl (MvPolynomial.X 0 : R3) : A0)
  obtain ⟨y₀, hy₀⟩ := hπ_surj (TrivSqZeroExt.inl (MvPolynomial.X 1 : R3) : A0)
  obtain ⟨z₀, hz₀⟩ := hπ_surj (TrivSqZeroExt.inl (MvPolynomial.X 2 : R3) : A0)
  obtain ⟨u₀, hu₀⟩ := hπ_surj (TrivSqZeroExt.inr (genM3 0) : A0)
  obtain ⟨v₀, hv₀⟩ := hπ_surj (TrivSqZeroExt.inr (genM3 1) : A0)
  obtain ⟨w₀, hw₀⟩ := hπ_surj (TrivSqZeroExt.inr (genM3 2) : A0)
  let φ : R4 →ₐ[ℂ] B := MvPolynomial.aeval ![x₀, y₀, z₀, b]
  let : Algebra R4 B := φ.toAlgebra
  have : IsScalarTower ℂ R4 B := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap ℂ B c = φ (algebraMap ℂ R4 c)
    simp [φ]
  have : Algebra.FiniteType R4 B := Algebra.FiniteType.of_restrictScalars_finiteType ℂ R4 B
  have hπ_φ : ∀ p : R4, π (φ p) = TrivSqZeroExt.inl (ev3_R4 p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have h1 : φ (MvPolynomial.C c) = algebraMap ℂ B c := by simp [φ]
      have h2 : ev3_R4 (MvPolynomial.C c) = algebraMap ℂ R3 c := by simp [ev3_R4]
      rw [h1, h2, AlgHom.commutes]
      rfl
    | add p q hp hq =>
      rw [map_add, map_add, map_add, hp, hq, ← TrivSqZeroExt.inl_add]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp]
      have hXi : π (φ (MvPolynomial.X i)) = TrivSqZeroExt.inl (ev3_R4 (MvPolynomial.X i)) := by
        fin_cases i
        · rw [show φ (MvPolynomial.X ⟨0, by omega⟩) = x₀ by simp [φ],
            show ev3_R4 (MvPolynomial.X ⟨0, by omega⟩) = MvPolynomial.X 0 by simp [ev3_R4], hx₀]
        · rw [show φ (MvPolynomial.X ⟨1, by omega⟩) = y₀ by simp [φ],
            show ev3_R4 (MvPolynomial.X ⟨1, by omega⟩) = MvPolynomial.X 1 by simp [ev3_R4], hy₀]
        · rw [show φ (MvPolynomial.X ⟨2, by omega⟩) = z₀ by simp [φ],
            show ev3_R4 (MvPolynomial.X ⟨2, by omega⟩) = MvPolynomial.X 2 by simp [ev3_R4], hz₀]
        · have hπb : π b = 0 := by
            change b ∈ RingHom.ker π.toRingHom
            rw [hπ_ker]; exact Ideal.subset_span rfl
          rw [show φ (MvPolynomial.X ⟨3, by omega⟩) = b by simp [φ],
            show ev3_R4 (MvPolynomial.X ⟨3, by omega⟩) = 0 by simp [ev3_R4], hπb]
          exact (TrivSqZeroExt.inl_zero (R := R3) (M := M3)).symm
      rw [hXi, TrivSqZeroExt.inl_mul_inl]
  let π_R4 : B →ₐ[R4] A0Wrap :=
    { toA0Wrap.toRingHom.comp π.toRingHom with
      commutes' := fun p => by
        change toA0Wrap (π (φ p)) = toA0Wrap (TrivSqZeroExt.inl (ev3_R4 p))
        rw [hπ_φ p] }
  -- Define `q = mA.comap π` and prove `q.IsMaximal`, `q.LiesOver m4`, and uniqueness of `q` over `m4`.
  let q : Ideal B := mA.comap π.toRingHom
  have hq_max : q.IsMaximal := Ideal.comap_isMaximal_of_surjective π.toRingHom hπ_surj
  have : q.IsPrime := hq_max.isPrime
  have hq_over : q.comap (algebraMap R4 B) = m4 := by
    ext p
    change π (φ p) ∈ mA ↔ p ∈ m4
    rw [hπ_φ p, m4, mvPoly_span_X_eq_ker_eval0 4]
    change ev3_R4 p ∈ m3 ↔ MvPolynomial.eval (0 : Fin 4 → ℂ) p = 0
    rw [m3, mvPoly_span_X_eq_ker_eval0 3, RingHom.mem_ker]
    have hev : MvPolynomial.eval (0 : Fin 3 → ℂ) (ev3_R4 p) = MvPolynomial.eval (0 : Fin 4 → ℂ) p := by
      induction p using MvPolynomial.induction_on with
      | C c => simp [ev3_R4]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a i ha =>
        rw [map_mul, map_mul, map_mul, ha]
        congr 1; fin_cases i <;> simp [ev3_R4]
    rw [hev]
  have : q.LiesOver m4 := ⟨hq_over.symm⟩
  have hq_uniq : ∀ q' : Ideal B, q'.IsPrime → q'.comap (algebraMap R4 B) = m4 → q' = q := by
    intro q' hq' hq'_over
    have hb_mem : b ∈ q' := by
      have hX3 : (MvPolynomial.X 3 : R4) ∈ m4 := Ideal.subset_span ⟨3, rfl⟩
      rw [← hq'_over] at hX3
      simpa [RingHom.algebraMap_toAlgebra, φ] using hX3
    have hker_le : RingHom.ker π.toRingHom ≤ q' := by
      rw [hπ_ker, Ideal.span_singleton_le_iff_mem]; exact hb_mem
    let qA : Ideal A0 := q'.map π.toRingHom
    have hqA_comap : qA.comap π.toRingHom = q' :=
      (Ideal.comap_map_of_surjective π.toRingHom hπ_surj q').trans (sup_eq_left.mpr hker_le)
    have hqA_prime : qA.IsPrime := Ideal.map_isPrime_of_surjective hπ_surj hker_le
    have hm3_le : m3 ≤ qA.comap (TrivSqZeroExt.inlHom R3 M3) := by
      rw [m3, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have hXi : (MvPolynomial.X i.castSucc : R4) ∈ m4 := Ideal.subset_span ⟨i.castSucc, rfl⟩
      rw [← hq'_over] at hXi
      have hmem : π (φ (MvPolynomial.X i.castSucc)) ∈ qA := Ideal.mem_map_of_mem _ hXi
      rw [hπ_φ] at hmem
      have hev : ev3_R4 (MvPolynomial.X i.castSucc) = MvPolynomial.X i := by
        fin_cases i <;> simp [ev3_R4]
      simpa [hev] using hmem
    have hqA_ne_top : qA.comap (TrivSqZeroExt.inlHom R3 M3) ≠ ⊤ :=
      (Ideal.comap_isPrime (TrivSqZeroExt.inlHom R3 M3) qA).ne_top
    have hm3_eq : qA.comap (TrivSqZeroExt.inlHom R3 M3) = m3 :=
      (m3_isMaximal.eq_of_le hqA_ne_top hm3_le).symm
    have hqA_eq : qA = mA := by
      ext a
      rw [mem_prime_A0_iff, hm3_eq]
      rfl
    rw [← hqA_comap, hqA_eq]
  -- Deduce `Algebra.QuasiFiniteAt R4 q` because `{q}` is the entire fiber over `m4`.
  have : Algebra.QuasiFiniteAt R4 q := by
    refine Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber (R := R4) (S := B) ⟨q, inferInstance⟩ ?_
    have huniv : ({⟨⟨q, inferInstance⟩, rfl⟩} :
        Set (PrimeSpectrum.comap (algebraMap R4 B) ⁻¹' {PrimeSpectrum.comap (algebraMap R4 B) ⟨q, inferInstance⟩})) =
        Set.univ := by
      ext ⟨q', hq'⟩
      simp only [Set.mem_singleton_iff, Set.mem_univ, iff_true]
      apply Subtype.ext
      apply PrimeSpectrum.ext
      have hcomap : q'.asIdeal.comap (algebraMap R4 B) = m4 := by
        have h1 : PrimeSpectrum.comap (algebraMap R4 B) q' =
            PrimeSpectrum.comap (algebraMap R4 B) ⟨q, inferInstance⟩ := hq'
        exact (congrArg PrimeSpectrum.asIdeal h1).trans hq_over
      exact hq_uniq q'.asIdeal q'.isPrime hcomap
    rw [huniv]
    exact isOpen_univ
  -- Apply étale local structure of quasi-finite algebras!
  obtain ⟨R', _, _, _, P, _, _, e, he_idem, P', _, _, hP'q, heP', hres_bij, hfin_E, huniq_P'⟩ :=
    Algebra.exists_etale_isIdempotentElem_forall_liesOver_eq (R := R4) (S := B) m4 q
  -- Build `R0 := Localization.AtPrime P`, `E := Localization.Away e`, `T := Localization (P.primeCompl) E`.
  let R0 := Localization.AtPrime P
  let S' := R' ⊗[R4] B
  let E := Localization.Away e
  let T := Localization (Algebra.algebraMapSubmonoid E P.primeCompl)
  -- Establish `IsNoetherianRing R0`, `IsLocalRing R0`, `maximalIdeal R0 = span (range x)`, `IsRegular R0 x`.
  have : Algebra.FiniteType R4 R' := inferInstance
  have : IsNoetherianRing R' := Algebra.FiniteType.isNoetherianRing R4 R'
  have : IsNoetherianRing R0 := IsLocalization.isNoetherianRing P.primeCompl R0 inferInstance
  have : IsLocalRing R0 := inferInstance
  let : Algebra (Localization.AtPrime m4) R0 := Localization.AtPrime.algebraOfLiesOver m4 P
  have : Localization.AtPrime.IsLiesOverAlgebra m4 P := ⟨rfl⟩
  have : Algebra.FormallyUnramified R4 R0 := Algebra.FormallyUnramified.comp R4 R' R0
  have : Algebra.FormallyUnramified (Localization.AtPrime m4) R0 :=
    Algebra.FormallyUnramified.of_restrictScalars R4 _ _
  have : Algebra.EssFiniteType R4 R0 := Algebra.EssFiniteType.comp R4 R' R0
  have : Algebra.EssFiniteType (Localization.AtPrime m4) R0 :=
    Algebra.EssFiniteType.of_comp R4 _ _
  have : Module.Flat R4 R' := Algebra.Smooth.flat R4 R'
  have : Module.Flat (Localization.AtPrime m4) R0 := inferInstance
  have : IsLocalHom (algebraMap (Localization.AtPrime m4) R0) :=
    Localization.isLocalHom_localRingHom m4 P (algebraMap R4 R') (P.over_def m4)
  have : Module.FaithfullyFlat (Localization.AtPrime m4) R0 :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  let x : Fin 4 → R0 := fun i => algebraMap R4 R0 (MvPolynomial.X i)
  have hm0 : IsLocalRing.maximalIdeal R0 = Ideal.span (Set.range x) := by
    have hmap1 : (IsLocalRing.maximalIdeal (Localization.AtPrime m4)).map
        (algebraMap (Localization.AtPrime m4) R0) = IsLocalRing.maximalIdeal R0 :=
      Algebra.FormallyUnramified.map_maximalIdeal
    rw [← hmap1, ← IsLocalization.AtPrime.map_eq_maximalIdeal m4 (Localization.AtPrime m4),
      Ideal.map_map, ← IsScalarTower.algebraMap_eq R4 (Localization.AtPrime m4) R0,
      m4, Ideal.map_span, ← Set.range_comp]
    rfl
  have hx_isReg : IsRegular R0 (List.ofFn x) := by
    have hreg_m4 : IsRegular (Localization.AtPrime m4)
        ((List.ofFn (MvPolynomial.X : Fin 4 → R4)).map (algebraMap R4 (Localization.AtPrime m4))) :=
      (isWeaklyRegular_X_mvPoly 4).isRegular_of_isLocalization_of_mem
        (S := Localization.AtPrime m4) m4 (fun r hr => by
          rw [List.mem_ofFn] at hr
          obtain ⟨i, rfl⟩ := hr
          exact Ideal.subset_span ⟨i, rfl⟩)
    have hff := hreg_m4.of_faithfullyFlat (S := R0)
    rw [List.map_map, List.map_ofFn] at hff
    have hfun : (algebraMap (Localization.AtPrime m4) R0 ∘ algebraMap R4 (Localization.AtPrime m4)) ∘
        (MvPolynomial.X : Fin 4 → R4) = x := by
      funext i
      simp only [Function.comp_apply, ← IsScalarTower.algebraMap_apply, x]
    rwa [hfun] at hff
  have hx_reg : IsWeaklyRegular R0 (List.ofFn x) := hx_isReg.1
  have : IsDomain R0 := isDomain_of_regular_maximalIdeal x hm0 hx_reg
  have : IsIntegrallyClosed R0 := isIntegrallyClosed_of_regular_maximalIdeal x hm0 hx_reg
  have hdim_R0 : ringKrullDim R0 = 4 := by
    have hkr := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular (List.ofFn x) hx_isReg
    have hof : Ideal.ofList (List.ofFn x) = IsLocalRing.maximalIdeal R0 := by
      rw [hm0, Ideal.ofList]
      congr 1
      ext y
      simp only [Set.mem_ofPred_eq, List.mem_ofFn, Set.mem_range]
    have hfield : IsField (R0 ⧸ Ideal.ofList (List.ofFn x)) := by
      rw [hof]
      exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp (IsLocalRing.maximalIdeal.isMaximal R0)
    rw [ringKrullDim_eq_zero_of_isField hfield, zero_add, List.length_ofFn] at hkr
    exact hkr.symm
  -- Equip `S'` with `B`-algebra structure (then `E` and `T` inherit `Algebra B` & `IsScalarTower` automatically!).
  let : Algebra B S' := Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower R4 B S' := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap R4 S' r = (1 : R') ⊗ₜ[R4] algebraMap R4 B r
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have : Algebra.Etale B S' := by
    let eBS' : B ⊗[R4] R' ≃ₐ[B] S' :=
      { (Algebra.TensorProduct.comm R4 B R').toRingEquiv with
        commutes' := fun y => rfl }
    exact Algebra.Etale.of_equiv eBS'
  have : Algebra.Etale B E := inferInstance
  have : Module.Flat B E := Algebra.Smooth.flat B E
  have : Module.Flat E T := IsLocalization.flat T (Algebra.algebraMapSubmonoid E P.primeCompl)
  have : Module.Flat B T := Module.Flat.trans B E T
  have : Algebra.FormallyUnramified E T :=
    Algebra.FormallyUnramified.of_isLocalization (Algebra.algebraMapSubmonoid E P.primeCompl)
  have : Algebra.FormallyUnramified B T := Algebra.FormallyUnramified.comp B E T
  have : Algebra.EssFiniteType B E := inferInstance
  have : Algebra.EssFiniteType E T :=
    Algebra.EssFiniteType.of_isLocalization T (Algebra.algebraMapSubmonoid E P.primeCompl)
  have : Algebra.EssFiniteType B T := Algebra.EssFiniteType.comp B E T
  -- `Module.Finite R0 T` and `IsNoetherianRing T`:
  have : Module.Finite R' E := hfin_E
  have : Module.Finite R0 (R0 ⊗[R'] E) := inferInstance
  have : Module.Finite R0 T :=
    Module.Finite.equiv (Localization.tensorRightAlgEquiv P.primeCompl E).toLinearEquiv
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing R0 T
  -- Compatibility `algebraMap R0 T (x 3) = algebraMap B T b`:
  have hcompat_R4 : ∀ p : R4, algebraMap R0 T (algebraMap R4 R0 p) = algebraMap B T (algebraMap R4 B p) := by
    intro p
    have h1 : algebraMap R0 T (algebraMap R4 R0 p) = algebraMap E T (algebraMap S' E (algebraMap R' S' (algebraMap R4 R' p))) := by
      rw [IsScalarTower.algebraMap_apply R4 R' R0, ← IsScalarTower.algebraMap_apply R' R0 T,
        IsScalarTower.algebraMap_apply R' E T, IsScalarTower.algebraMap_apply R' S' E]
    have h2 : algebraMap B T (algebraMap R4 B p) = algebraMap E T (algebraMap S' E (algebraMap B S' (algebraMap R4 B p))) := by
      rw [IsScalarTower.algebraMap_apply B E T, IsScalarTower.algebraMap_apply B S' E]
    rw [h1, h2]
    congr 2
    change (algebraMap R4 R' p) ⊗ₜ[R4] (1 : B) = (1 : R') ⊗ₜ[R4] (algebraMap R4 B p)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have ht_eq : algebraMap R0 T (x 3) = algebraMap B T b := by
    have := hcompat_R4 (MvPolynomial.X 3)
    simpa [x, RingHom.algebraMap_toAlgebra, φ] using this
  -- Regularity of `x 3` on `T`:
  have ht_reg : IsSMulRegular T (x 3) := by
    have hb_reg_B : IsWeaklyRegular B [b] :=
      (isWeaklyRegular_singleton_iff B b).mpr (Module.Flat.isSMulRegular_of_nonZeroDivisors hb_nzd)
    have hb_reg_T : IsSMulRegular T (algebraMap B T b) :=
      (isWeaklyRegular_singleton_iff T _).mp (hb_reg_B.of_flat (S := T))
    intro a₁ a₂ h
    apply hb_reg_T
    change algebraMap B T b * a₁ = algebraMap B T b * a₂
    rw [← ht_eq]
    simpa [Algebra.smul_def] using h
  -- Construct `S0 := R0 ⊗[R4] B`, `Φ : S0 →ₐ[R0] T`, `π_S0 : S0 →ₐ[R0] R0 ⊗[R4] A0`, and factor `π_T : T →ₐ[R0] R0 ⊗[R4] A0`.
  let S0 := R0 ⊗[R4] B
  let ι_S' : S' →ₐ[R4] S0 := Algebra.TensorProduct.map (IsScalarTower.toAlgHom R4 R' R0) (AlgHom.id R4 B)
  let e0 : S0 := ι_S' e
  have he0_idem : IsIdempotentElem e0 := he_idem.map ι_S'
  let Φ : S0 →ₐ[R0] T :=
    (Localization.tensorRightAlgEquiv P.primeCompl E).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id R0 R0) (IsScalarTower.toAlgHom R' S' E)).comp
        (Algebra.TensorProduct.cancelBaseChange R4 R' R0 R0 B).symm.toAlgHom)
  have hΦ_tmul : ∀ (r : R0) (y : B), Φ (r ⊗ₜ[R4] y) = r • algebraMap B T y := by
    intro r y
    change Localization.tensorRightAlgEquiv P.primeCompl E
      (Algebra.TensorProduct.map (AlgHom.id R0 R0) (IsScalarTower.toAlgHom R' S' E)
        ((Algebra.TensorProduct.cancelBaseChange R4 R' R0 R0 B).symm (r ⊗ₜ[R4] y))) =
      r • algebraMap B T y
    rw [Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.map_tmul]
    simp only [AlgHom.id_apply, IsScalarTower.coe_toAlgHom']
    have htmul : r ⊗ₜ[R'] algebraMap S' E (1 ⊗ₜ[R4] y) =
        r • ((1 : R0) ⊗ₜ[R'] algebraMap S' E (1 ⊗ₜ[R4] y)) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [htmul, map_smul, Localization.tensorRightAlgEquiv_apply_one_tmul]
    rfl
  have hΦ_ι : ∀ y : S', Φ (ι_S' y) = algebraMap E T (algebraMap S' E y) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | tmul r' y =>
      have hι : ι_S' (r' ⊗ₜ[R4] y) = algebraMap R' R0 r' ⊗ₜ[R4] y :=
        Algebra.TensorProduct.map_tmul (IsScalarTower.toAlgHom R4 R' R0) (AlgHom.id R4 B) r' y
      rw [hι, hΦ_tmul]
      have h1 : (r' ⊗ₜ[R4] y : S') = algebraMap R' S' r' * algebraMap B S' y := by
        change r' ⊗ₜ[R4] y = (r' ⊗ₜ[R4] 1) * (1 ⊗ₜ[R4] y)
        simp
      rw [h1, map_mul, map_mul, Algebra.smul_def,
        ← IsScalarTower.algebraMap_apply R' R0 T, IsScalarTower.algebraMap_apply R' E T,
        IsScalarTower.algebraMap_apply R' S' E,
        IsScalarTower.algebraMap_apply B E T, IsScalarTower.algebraMap_apply B S' E]
  have hΦ_e0 : Φ e0 = 1 := by
    rw [hΦ_ι e, algebraMap_eq_one_of_isIdempotentElem he_idem, map_one]
  have hΦ_surj : Function.Surjective Φ := by
    intro z
    obtain ⟨w, rfl⟩ := (Localization.tensorRightAlgEquiv P.primeCompl E).surjective z
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      obtain ⟨sa, hsa⟩ := ha
      obtain ⟨sb, hsb⟩ := hb
      exact ⟨sa + sb, by simp [map_add, hsa, hsb]⟩
    | tmul r yE =>
      obtain ⟨yS', rfl⟩ := algebraMap_surjective_of_isIdempotentElem he_idem yE
      refine ⟨r • ι_S' yS', ?_⟩
      rw [map_smul, hΦ_ι yS']
      have : r ⊗ₜ[R'] algebraMap S' E yS' = r • ((1 : R0) ⊗ₜ[R'] algebraMap S' E yS') := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this, map_smul, Localization.tensorRightAlgEquiv_apply_one_tmul]
  have hΦ_ker : RingHom.ker Φ.toRingHom = Ideal.span ({1 - e0} : Set S0) := by
    ext z
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Ideal.mem_span_singleton]
    constructor
    · intro hz
      let z1 : Localization (Algebra.algebraMapSubmonoid S' P.primeCompl) :=
        Localization.tensorRightAlgEquiv P.primeCompl S'
          ((Algebra.TensorProduct.cancelBaseChange R4 R' R0 R0 B).symm z)
      obtain ⟨yS', mS', hz1⟩ :=
        IsLocalization.exists_mk'_eq (Algebra.algebraMapSubmonoid S' P.primeCompl) z1
      obtain ⟨s, hs, hmS'_eq⟩ := mS'.2
      have hclear : algebraMap R' R0 s • z = ι_S' yS' := by
        apply (Algebra.TensorProduct.cancelBaseChange R4 R' R0 R0 B).symm.injective
        apply (Localization.tensorRightAlgEquiv P.primeCompl S').injective
        rw [map_smul, map_smul]
        change algebraMap R' R0 s • z1 = _
        rw [← hz1, Algebra.smul_def, ← IsScalarTower.algebraMap_apply R' R0,
          IsScalarTower.algebraMap_apply R' S', hmS'_eq,
          IsLocalization.mul_mk'_eq_mk'_of_mul, mul_comm, IsLocalization.mk'_mul_cancel_right]
        clear hz1
        symm
        induction yS' using TensorProduct.induction_on with
        | zero => simp
        | add a c ha hc => simp [map_add, ha, hc]
        | tmul r' y =>
          have hι : ι_S' (r' ⊗ₜ[R4] y) = algebraMap R' R0 r' ⊗ₜ[R4] y :=
            Algebra.TensorProduct.map_tmul (IsScalarTower.toAlgHom R4 R' R0) (AlgHom.id R4 B) r' y
          rw [hι, Algebra.TensorProduct.cancelBaseChange_symm_tmul]
          have h1 : (algebraMap R' R0 r') ⊗ₜ[R'] ((1 : R') ⊗ₜ[R4] y) =
              (1 : R0) ⊗ₜ[R'] (r' ⊗ₜ[R4] y) := by
            rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
            congr 1
            rw [Algebra.smul_def]
            change (r' ⊗ₜ[R4] (1 : B)) * ((1 : R') ⊗ₜ[R4] y) = r' ⊗ₜ[R4] y
            simp
          rw [h1, Localization.tensorRightAlgEquiv_apply_one_tmul]
      have hET0 : algebraMap E T (algebraMap S' E yS') = 0 := by
        rw [← hΦ_ι yS', ← hclear, map_smul, hz, smul_zero]
      obtain ⟨mE, hu0⟩ :=
        (IsLocalization.map_eq_zero_iff (Algebra.algebraMapSubmonoid E P.primeCompl) T _).mp hET0
      obtain ⟨u, hu, hmE_eq⟩ := mE.2
      have hS'0 : algebraMap S' E (algebraMap R' S' u * yS') = 0 := by
        rw [map_mul, ← IsScalarTower.algebraMap_apply R' S' E, hmE_eq]
        exact hu0
      have hmem1 : algebraMap R' S' u * yS' ∈ RingHom.ker (algebraMap S' E) := hS'0
      rw [ker_algebraMap_of_isIdempotentElem he_idem, Ideal.mem_span_singleton] at hmem1
      obtain ⟨qS', hqS'⟩ := hmem1
      have he_kill : e * (algebraMap R' S' u * yS') = 0 := by
        rw [hqS']; have := he_idem.eq; linear_combination -qS' * this
      have hsmul_S0 : ∀ (r : R0) (w : S0), r • w = algebraMap R0 S0 r * w := fun r w => by
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add a c ha hc => rw [smul_add, mul_add, ha, hc]
        | tmul r1 y1 =>
          change (r * r1) ⊗ₜ[R4] y1 = (r ⊗ₜ[R4] (1 : B)) * (r1 ⊗ₜ[R4] y1)
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      have hmap_kill : e0 * (algebraMap R0 S0 (algebraMap R' R0 u) *
          (algebraMap R0 S0 (algebraMap R' R0 s) * z)) = 0 := by
        rw [← hsmul_S0 (algebraMap R' R0 s) z, hclear]
        have hu_map : ι_S' (algebraMap R' S' u * yS') =
            algebraMap R0 S0 (algebraMap R' R0 u) * ι_S' yS' := by
          rw [map_mul]
          have : ι_S' (algebraMap R' S' u) = algebraMap R0 S0 (algebraMap R' R0 u) := by
            change ι_S' (u ⊗ₜ[R4] 1) = algebraMap R' R0 u ⊗ₜ[R4] 1
            exact Algebra.TensorProduct.map_tmul (IsScalarTower.toAlgHom R4 R' R0) (AlgHom.id R4 B) u 1
          rw [this]
        rw [← hu_map, ← map_mul, he_kill, map_zero]
      have hu_unit : IsUnit (algebraMap R0 S0 (algebraMap R' R0 u)) :=
        (IsLocalization.map_units R0 ⟨u, hu⟩).map (algebraMap R0 S0)
      have hs_unit : IsUnit (algebraMap R0 S0 (algebraMap R' R0 s)) :=
        (IsLocalization.map_units R0 ⟨s, hs⟩).map (algebraMap R0 S0)
      have he0z : e0 * z = 0 := by
        have h1 : (algebraMap R0 S0 (algebraMap R' R0 u) * algebraMap R0 S0 (algebraMap R' R0 s)) *
            (e0 * z) = 0 := by linear_combination hmap_kill
        exact (hu_unit.mul hs_unit).mul_right_eq_zero.mp h1
      refine ⟨z, ?_⟩
      linear_combination he0z
    · rintro ⟨q, rfl⟩
      rw [map_mul, map_sub, map_one, hΦ_e0, sub_self, zero_mul]
  -- Define `π_S0 : S0 →ₐ[R0] R0 ⊗[R4] A0Wrap` and prove `ker π_S0 = Ideal.span {algebraMap R0 S0 (x 3)}`.
  let π_S0 : S0 →ₐ[R0] R0 ⊗[R4] A0Wrap := Algebra.TensorProduct.map (AlgHom.id R0 R0) π_R4
  have hπ_S0_surj : Function.Surjective π_S0 := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      obtain ⟨sa, hsa⟩ := ha; obtain ⟨sb, hsb⟩ := hb
      exact ⟨sa + sb, by simp [map_add, hsa, hsb]⟩
    | tmul r aW =>
      obtain ⟨yB, hyB⟩ := hπ_surj (toA0Wrap.symm aW)
      refine ⟨r ⊗ₜ[R4] yB, ?_⟩
      rw [Algebra.TensorProduct.map_tmul]
      simp [π_R4, hyB]
  have hπ_S0_ker : RingHom.ker π_S0.toRingHom = Ideal.span ({algebraMap R0 S0 (x 3)} : Set S0) := by
    let I_tS0 : Ideal S0 := Ideal.span ({algebraMap R0 S0 (x 3)} : Set S0)
    have ht_eq_b : (1 : R0) ⊗ₜ[R4] b = algebraMap R0 S0 (x 3) := by
      change (1 : R0) ⊗ₜ[R4] b = x 3 ⊗ₜ[R4] (1 : B)
      have hb_eq : b = algebraMap R4 B (MvPolynomial.X 3) := by
        simp [RingHom.algebraMap_toAlgebra, φ]
      rw [hb_eq, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
        ← Algebra.algebraMap_eq_smul_one]
    let eBA_R4 : (B ⧸ Ideal.span ({b} : Set B)) ≃ₐ[R4] A0Wrap :=
      { eBA.toRingEquiv.trans toA0Wrap with
        commutes' := fun p => by
          change toA0Wrap (eBA (Ideal.Quotient.mk _ (φ p))) = toA0Wrap (TrivSqZeroExt.inl (ev3_R4 p))
          exact congrArg toA0Wrap (hπ_φ p) }
    let mkS0 : S0 →ₐ[R0] S0 ⧸ I_tS0 := Ideal.Quotient.mkₐ R0 I_tS0
    let fB : B →ₐ[R4] S0 ⧸ I_tS0 :=
      (mkS0.restrictScalars R4).comp (Algebra.TensorProduct.includeRight (R := R4) (A := R0) (B := B))
    have hfB_ker : ∀ y ∈ Ideal.span ({b} : Set B), fB y = 0 := by
      intro y hy
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hy
      change Ideal.Quotient.mk I_tS0 ((1 : R0) ⊗ₜ[R4] (b * w)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have hmul : (1 : R0) ⊗ₜ[R4] (b * w) = algebraMap R0 S0 (x 3) * ((1 : R0) ⊗ₜ[R4] w) := by
        rw [← ht_eq_b, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [hmul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    let fA0 : A0Wrap →ₐ[R4] S0 ⧸ I_tS0 :=
      (Ideal.Quotient.liftₐ (Ideal.span ({b} : Set B)) fB hfB_ker).comp eBA_R4.symm.toAlgHom
    let inv : R0 ⊗[R4] A0Wrap →ₐ[R0] S0 ⧸ I_tS0 :=
      Algebra.TensorProduct.lift (Algebra.ofId R0 (S0 ⧸ I_tS0)) fA0 (fun a c => by
        change Algebra.ofId R0 (S0 ⧸ I_tS0) a * fA0 c = fA0 c * Algebra.ofId R0 (S0 ⧸ I_tS0) a
        exact @mul_comm (S0 ⧸ I_tS0) _ _ _)
    have hinv_comp : ∀ z : S0, inv (π_S0 z) = Ideal.Quotient.mk I_tS0 z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a c ha hc => simp [map_add, ha, hc]
      | tmul r y =>
        have hπ_tmul : π_S0 (r ⊗ₜ[R4] y) = r ⊗ₜ[R4] π_R4 y :=
          Algebra.TensorProduct.map_tmul (AlgHom.id R0 R0) π_R4 r y
        rw [hπ_tmul, Algebra.TensorProduct.lift_tmul]
        have hfA0_y : fA0 (π_R4 y) = fB y := by
          have hsymm : eBA_R4.symm (π_R4 y) = Ideal.Quotient.mk (Ideal.span ({b} : Set B)) y := by
            apply eBA_R4.injective
            rw [AlgEquiv.apply_symm_apply]
            rfl
          change Ideal.Quotient.liftₐ (Ideal.span ({b} : Set B)) fB hfB_ker (eBA_R4.symm (π_R4 y)) = fB y
          rw [hsymm]
          rfl
        rw [hfA0_y]
        change Ideal.Quotient.mk I_tS0 (r ⊗ₜ[R4] (1 : B)) *
            Ideal.Quotient.mk I_tS0 ((1 : R0) ⊗ₜ[R4] y) =
          Ideal.Quotient.mk I_tS0 (r ⊗ₜ[R4] y)
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    ext z
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    constructor
    · intro hz
      have h0 : Ideal.Quotient.mk I_tS0 z = 0 := by
        rw [← hinv_comp z, hz, map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem).mp h0
    · intro hz
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz
      rw [map_mul]
      have ht0 : π_S0 (algebraMap R0 S0 (x 3)) = 0 := by
        rw [← ht_eq_b]
        have h1 : π_S0 ((1 : R0) ⊗ₜ[R4] b) = (1 : R0) ⊗ₜ[R4] π_R4 b :=
          Algebra.TensorProduct.map_tmul (AlgHom.id R0 R0) π_R4 1 b
        have hb0 : π_R4 b = 0 := by
          have : b ∈ RingHom.ker π.toRingHom := by rw [hπ_ker]; exact Ideal.subset_span rfl
          rw [RingHom.mem_ker] at this
          change toA0Wrap (π b) = toA0Wrap 0
          exact congrArg toA0Wrap this
        rw [h1, hb0, TensorProduct.tmul_zero]
      rw [ht0, zero_mul]
  -- Prove `π_S0 e0 = 1` in `R0 ⊗[R4] A0Wrap`, hence `1 - e0 ∈ ker π_S0`!
  have hπ_S0_e0 : π_S0 e0 = 1 := by
    have hidem : IsIdempotentElem (π_S0 e0) := he0_idem.map π_S0
    suffices hu : IsUnit (π_S0 e0) by
      exact hu.mul_left_cancel (by rw [hidem.eq, mul_one])
    by_contra hnu
    have hne_top : Ideal.span ({π_S0 e0} : Set (R0 ⊗[R4] A0Wrap)) ≠ ⊤ := fun htop =>
      hnu (Ideal.span_singleton_eq_top.mp htop)
    obtain ⟨M, hM_max, hM_ge⟩ := Ideal.exists_le_maximal _ hne_top
    have : M.IsMaximal := hM_max
    have : M.IsPrime := hM_max.isPrime
    have he_in_M : π_S0 e0 ∈ M := hM_ge (Ideal.subset_span rfl)
    -- `A0Wrap` is finite over `R4`, so `R0 ⊗[R4] A0Wrap` is finite (hence integral) over `R0`!
    have : Module.Finite R4 A0Wrap := finite_R4_A0Wrap
    have : Module.Finite R0 (R0 ⊗[R4] A0Wrap) := inferInstance
    have : Algebra.IsIntegral R0 (R0 ⊗[R4] A0Wrap) := Algebra.IsIntegral.of_finite R0 (R0 ⊗[R4] A0Wrap)
    have hM_R0_eq : M.comap (algebraMap R0 (R0 ⊗[R4] A0Wrap)) = IsLocalRing.maximalIdeal R0 := by
      have : (M.comap (algebraMap R0 (R0 ⊗[R4] A0Wrap))).IsPrime := Ideal.comap_isPrime _ M
      have hle : M.comap (algebraMap R0 (R0 ⊗[R4] A0Wrap)) ≤ IsLocalRing.maximalIdeal R0 :=
        IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)
      obtain ⟨M', hM_le_M', hM'_prime, hM'_comap⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral (IsLocalRing.maximalIdeal R0) M hle
      have hM_eq_M' : M = M' := hM_max.eq_of_le hM'_prime.ne_top hM_le_M'
      rw [hM_eq_M', hM'_comap]
    -- Pull `M` back along `π_S0 ∘ ι_S'` to `P'' : Ideal S'`.
    let P'' : Ideal S' := M.comap (π_S0.toRingHom.comp ι_S'.toRingHom)
    have : P''.IsPrime := Ideal.comap_isPrime _ M
    have hP''_over_P : P''.comap (algebraMap R' S') = P := by
      rw [Ideal.comap_comap]
      have hcomp_eq : (π_S0.toRingHom.comp ι_S'.toRingHom).comp (algebraMap R' S') =
          (algebraMap R0 (R0 ⊗[R4] A0Wrap)).comp (algebraMap R' R0) := by
        ext r'
        change π_S0 (ι_S' (r' ⊗ₜ[R4] (1 : B))) = algebraMap R' R0 r' ⊗ₜ[R4] (1 : A0Wrap)
        have h1 : ι_S' (r' ⊗ₜ[R4] (1 : B)) = algebraMap R' R0 r' ⊗ₜ[R4] (1 : B) :=
          Algebra.TensorProduct.map_tmul (IsScalarTower.toAlgHom R4 R' R0) (AlgHom.id R4 B) r' 1
        rw [h1, Algebra.TensorProduct.map_tmul]
        simp
      have hcomap_R0 : (IsLocalRing.maximalIdeal R0).comap (algebraMap R' R0) = P := by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P R0]
        exact IsLocalization.under_map_of_isPrime_disjoint P.primeCompl R0 inferInstance
          (Set.disjoint_left.mpr fun a ha1 ha2 => ha1 ha2)
      rw [hcomp_eq, ← Ideal.comap_comap, hM_R0_eq, hcomap_R0]
    have : P''.LiesOver P := ⟨hP''_over_P.symm⟩
    have hP''_over_m4 : (P''.comap Algebra.TensorProduct.includeRight.toRingHom).comap (algebraMap R4 B) = m4 := by
      rw [Ideal.comap_comap]
      have hcomp_eq : (Algebra.TensorProduct.includeRight (R := R4) (A := R') (B := B)).toRingHom.comp
          (algebraMap R4 B) = (algebraMap R' S').comp (algebraMap R4 R') :=
        RingHom.ext fun p => by
          change (1 : R') ⊗ₜ[R4] algebraMap R4 B p = algebraMap R4 R' p ⊗ₜ[R4] (1 : B)
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      rw [hcomp_eq, ← Ideal.comap_comap, hP''_over_P]
      exact (P.over_def m4).symm
    have hP''_q : P''.comap Algebra.TensorProduct.includeRight.toRingHom = q :=
      hq_uniq _ (Ideal.comap_isPrime _ P'') hP''_over_m4
    have hB_split : ∀ y : B, ∃ c : ℂ, y - algebraMap ℂ B c ∈ q := by
      intro y
      let c : ℂ := MvPolynomial.eval (0 : Fin 3 → ℂ) (π y).fst
      refine ⟨c, ?_⟩
      change π (y - algebraMap ℂ B c) ∈ mA
      change (π (y - algebraMap ℂ B c)).fst ∈ m3
      have hπc : π (algebraMap ℂ B c) = TrivSqZeroExt.inl (MvPolynomial.C c) := by
        have h1 : algebraMap ℂ B c = φ (MvPolynomial.C c) := by
          rw [← MvPolynomial.algebraMap_eq, φ.commutes]
        rw [h1, hπ_φ (MvPolynomial.C c)]
        congr 1
        simp [ev3_R4]
      rw [m3, mvPoly_span_X_eq_ker_eval0 3, RingHom.mem_ker, map_sub, hπc,
        TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl, map_sub, MvPolynomial.eval_C, sub_self]
    have hP''_eq_P' : P'' = P' :=
      eq_of_split_over P q P'' P' hP''_over_P (P'.over_def P).symm hP''_q hP'q hB_split
    have he_in_P'' : e ∈ P'' := he_in_M
    rw [hP''_eq_P'] at he_in_P''
    exact heP' he_in_P''
  -- Factor `π_S0` through surjective `Φ : S0 →ₐ[R0] T` to get `π_T : T →ₐ[R0] R0 ⊗[R4] A0Wrap`!
  have hker_le : RingHom.ker Φ.toRingHom ≤ RingHom.ker π_S0.toRingHom := by
    rw [hΦ_ker, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_sub, map_one, hπ_S0_e0, sub_self]
  have hker_lift : ∀ a ∈ RingHom.ker Φ.toRingHom, π_S0.toRingHom a = 0 :=
    fun _ h => RingHom.mem_ker.mp (hker_le h)
  let π_T_ring : T →+* R0 ⊗[R4] A0Wrap :=
    (Ideal.Quotient.lift (RingHom.ker Φ.toRingHom) π_S0.toRingHom hker_lift).comp
      (RingHom.quotientKerEquivOfSurjective hΦ_surj).symm.toRingHom
  have hπ_T_Φ : ∀ z : S0, π_T_ring (Φ z) = π_S0 z := by
    intro z
    have hq : (RingHom.quotientKerEquivOfSurjective hΦ_surj).symm (Φ z) =
        Ideal.Quotient.mk (RingHom.ker Φ.toRingHom) z := by
      apply (RingHom.quotientKerEquivOfSurjective hΦ_surj).injective
      rw [RingEquiv.apply_symm_apply]
      rfl
    change Ideal.Quotient.lift (RingHom.ker Φ.toRingHom) π_S0.toRingHom hker_lift
        ((RingHom.quotientKerEquivOfSurjective hΦ_surj).symm (Φ z)) = π_S0 z
    rw [hq, Ideal.Quotient.lift_mk]
    rfl
  let π_T : T →ₐ[R0] R0 ⊗[R4] A0Wrap :=
    { π_T_ring with
      commutes' := fun r => by
        change π_T_ring (algebraMap R0 T r) = algebraMap R0 (R0 ⊗[R4] A0Wrap) r
        have hr : algebraMap R0 T r = Φ (algebraMap R0 S0 r) := (Φ.commutes r).symm
        rw [hr, hπ_T_Φ]
        exact π_S0.commutes r }
  have hπ_T_surj : Function.Surjective π_T := fun y => by
    obtain ⟨z, hz⟩ := hπ_S0_surj y
    exact ⟨Φ z, (hπ_T_Φ z).trans hz⟩
  have hπ_T_ker : RingHom.ker π_T.toRingHom = Ideal.span ({algebraMap R0 T (x 3)} : Set T) := by
    ext y
    obtain ⟨z, rfl⟩ := hΦ_surj y
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Ideal.mem_span_singleton]
    change π_T_ring (Φ z) = 0 ↔ algebraMap R0 T (x 3) ∣ Φ z
    rw [hπ_T_Φ z]
    constructor
    · intro hz
      have hmem : z ∈ RingHom.ker π_S0.toRingHom := hz
      rw [hπ_S0_ker, Ideal.mem_span_singleton] at hmem
      obtain ⟨w, rfl⟩ := hmem
      refine ⟨Φ w, ?_⟩
      rw [map_mul, Φ.commutes]
    · rintro ⟨w, hw⟩
      obtain ⟨w0, rfl⟩ := hΦ_surj w
      have hdiff : z - algebraMap R0 S0 (x 3) * w0 ∈ RingHom.ker Φ.toRingHom := by
        rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul,
          Φ.commutes, hw, sub_self]
      have h0 := hker_le hdiff
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul] at h0
      have ht0 : π_S0 (algebraMap R0 S0 (x 3)) = 0 := by
        change algebraMap R0 S0 (x 3) ∈ RingHom.ker π_S0.toRingHom
        rw [hπ_S0_ker]; exact Ideal.subset_span rfl
      rw [ht0, zero_mul, sub_zero] at h0
      exact h0
  -- Images of `u₀, v₀, w₀ ∈ B` in `T`:
  have hπ_T_B : ∀ y : B, π_T (algebraMap B T y) = (1 : R0) ⊗ₜ[R4] toA0Wrap (π y) := by
    intro y
    have h1 : algebraMap B T y = Φ ((1 : R0) ⊗ₜ[R4] y) := by rw [hΦ_tmul, one_smul]
    rw [h1]
    change π_T_ring (Φ ((1 : R0) ⊗ₜ[R4] y)) = (1 : R0) ⊗ₜ[R4] toA0Wrap (π y)
    rw [hπ_T_Φ]
    have h2 : π_S0 ((1 : R0) ⊗ₜ[R4] y) = (1 : R0) ⊗ₜ[R4] π_R4 y :=
      Algebra.TensorProduct.map_tmul (AlgHom.id R0 R0) π_R4 1 y
    exact h2
  obtain ⟨c, u', v', w', hf'_surj, hf'_ker⟩ :=
    lift_and_shift_presentation x (fun _ => rfl) hm0 ht_reg π_T hπ_T_surj hπ_T_ker
      (algebraMap B T u₀) (algebraMap B T v₀) (algebraMap B T w₀)
      (by rw [hπ_T_B, hu₀]) (by rw [hπ_T_B, hv₀]) (by rw [hπ_T_B, hw₀])
  exact ⟨{
    R0 := R0
    instCommRingR0 := inferInstance
    instNoetherianR0 := inferInstance
    instLocalR0 := inferInstance
    instDomainR0 := inferInstance
    instIC_R0 := inferInstance
    T := T
    instCommRingT := inferInstance
    instAlgR0T := inferInstance
    instAlgBT := inferInstance
    instFiniteR0T := inferInstance
    instNoetherianT := inferInstance
    instFlatBT := inferInstance
    instUnramBT := inferInstance
    instEssFTBT := inferInstance
    x := x
    c := c
    u' := u'
    v' := v'
    w' := w'
    hm0 := hm0
    hx_reg := hx_reg
    hdim_R0 := hdim_R0
    ht_eq := ht_eq
    hf'_surj := hf'_surj
    hf'_ker := hf'_ker
  }⟩

end EtaleLocalStructure

/-! ## Section 5: Height, Lying-Over, Going-Down, and Cohen–Macaulay depth transfer -/

section DepthTransfer

open CategoryTheory Abelian

/-- For a prime `qB` of `B` with `b ∉ qB`, the localization of `Localization.Away b` at
`qB · B[1/b]` is canonically ring-isomorphic to `Localization.AtPrime qB`. -/
private noncomputable def localizationAtPrimeAwayEquiv {B : Type*} [CommRing B] (b : B)
    (qB : Ideal B) [qB.IsPrime] [(qB.map (algebraMap B (Localization.Away b))).IsPrime]
    (hb : b ∉ qB) :
    Localization.AtPrime (qB.map (algebraMap B (Localization.Away b))) ≃+*
      Localization.AtPrime qB := by
  have hdisj : Disjoint (Submonoid.powers b : Set B) (qB : Set B) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime b).mpr hb
  have hcomap : (qB.map (algebraMap B (Localization.Away b))).comap
      (algebraMap B (Localization.Away b)) = qB :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers b) (Localization.Away b)
      inferInstance hdisj
  have hb_unit : IsUnit (algebraMap B (Localization.AtPrime qB) b) :=
    IsLocalization.map_units (Localization.AtPrime qB) (⟨b, hb⟩ : qB.primeCompl)
  let g1 : Localization.Away b →+* Localization.AtPrime qB := IsLocalization.Away.lift b hb_unit
  have hg1_comp : ∀ x : B, g1 (algebraMap B (Localization.Away b) x) =
      algebraMap B (Localization.AtPrime qB) x :=
    fun x => IsLocalization.Away.lift_eq b hb_unit x
  have hg1_units : ∀ s : (qB.map (algebraMap B (Localization.Away b))).primeCompl, IsUnit (g1 s) := by
    rintro ⟨s, hs⟩
    obtain ⟨x, s0, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers b) s
    obtain ⟨k, hk⟩ := s0.2
    have hx : x ∉ qB := by
      intro hxq
      apply hs
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hxq)
    have hmul : g1 (IsLocalization.mk' (Localization.Away b) x s0) *
        algebraMap B (Localization.AtPrime qB) s0.1 =
        algebraMap B (Localization.AtPrime qB) x := by
      rw [← hg1_comp s0.1, ← map_mul, mul_comm, IsLocalization.mk'_spec', hg1_comp]
    have hu_x : IsUnit (algebraMap B (Localization.AtPrime qB) x) :=
      IsLocalization.map_units (Localization.AtPrime qB) (⟨x, hx⟩ : qB.primeCompl)
    have hu_bk : IsUnit (algebraMap B (Localization.AtPrime qB) s0.1) := by
      rw [← hk, map_pow]
      exact hb_unit.pow k
    obtain ⟨u_bk, hu_bk⟩ := hu_bk
    rw [← hu_bk] at hmul
    have hval : g1 (IsLocalization.mk' (Localization.Away b) x s0) =
        algebraMap B (Localization.AtPrime qB) x * ((u_bk⁻¹ : (Localization.AtPrime qB)ˣ) : Localization.AtPrime qB) := by
      apply u_bk.isUnit.mul_right_cancel
      rw [hmul, mul_assoc, Units.inv_mul, mul_one]
    rw [hval]
    exact hu_x.mul (Units.isUnit _)
  let toFun : Localization.AtPrime (qB.map (algebraMap B (Localization.Away b))) →+*
      Localization.AtPrime qB :=
    IsLocalization.lift hg1_units
  let f2 : B →+* Localization.AtPrime (qB.map (algebraMap B (Localization.Away b))) :=
    (algebraMap (Localization.Away b) (Localization.AtPrime (qB.map (algebraMap B (Localization.Away b))))).comp
      (algebraMap B (Localization.Away b))
  have hf2_units : ∀ s : qB.primeCompl, IsUnit (f2 s) := by
    rintro ⟨s, hs⟩
    have hs' : algebraMap B (Localization.Away b) s ∈
        (qB.map (algebraMap B (Localization.Away b))).primeCompl := by
      change algebraMap B (Localization.Away b) s ∉ qB.map (algebraMap B (Localization.Away b))
      intro hmem
      have : s ∈ (qB.map (algebraMap B (Localization.Away b))).comap (algebraMap B (Localization.Away b)) := hmem
      rw [hcomap] at this
      exact hs this
    exact IsLocalization.map_units _ ⟨algebraMap B (Localization.Away b) s, hs'⟩
  let invFun : Localization.AtPrime qB →+*
      Localization.AtPrime (qB.map (algebraMap B (Localization.Away b))) :=
    IsLocalization.lift hf2_units
  have hleft : invFun.comp toFun = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (qB.map (algebraMap B (Localization.Away b))).primeCompl
    apply IsLocalization.ringHom_ext (Submonoid.powers b)
    ext x
    change invFun (toFun (algebraMap (Localization.Away b) _ (algebraMap B (Localization.Away b) x))) =
      algebraMap (Localization.Away b) _ (algebraMap B (Localization.Away b) x)
    rw [IsLocalization.lift_eq, hg1_comp, IsLocalization.lift_eq]
    rfl
  have hright : toFun.comp invFun = RingHom.id _ := by
    apply IsLocalization.ringHom_ext qB.primeCompl
    ext x
    change toFun (invFun (algebraMap B (Localization.AtPrime qB) x)) =
      algebraMap B (Localization.AtPrime qB) x
    rw [IsLocalization.lift_eq]
    change toFun (algebraMap (Localization.Away b) _ (algebraMap B (Localization.Away b) x)) =
      algebraMap B (Localization.AtPrime qB) x
    rw [IsLocalization.lift_eq, hg1_comp]
  exact { toFun with
    invFun := invFun
    left_inv := RingHom.congr_fun hleft
    right_inv := RingHom.congr_fun hright }

/-- Given a surjective presentation `f' : (Fin 4 → R0) →ₗ[R0] T` with `ker f' = span {![0, r0, r1, r2]}`
where `[r0, r1, r2]` is weakly regular on `R0` and satisfies coprimality for `r0, r1`,
`T` is `R0`-torsion-free and `[algebraMap R0 T r0, algebraMap R0 T r1]` is weakly regular on `T`. -/
private lemma torsionFree_and_reg2_T {R0 T : Type*} [CommRing R0] [IsDomain R0]
    [CommRing T] [Algebra R0 T] (r0 r1 r2 : R0) (u' v' w' : T)
    (hr_reg : IsWeaklyRegular R0 [r0, r1, r2])
    (hr_coprime : ∀ f g a b : R0, f ≠ 0 → f * a = g * r0 → f * b = g * r1 → f ∣ g)
    (hf'_surj : Function.Surjective (presMap (R := R0) u' v' w'))
    (hf'_ker : (presMap (R := R0) u' v' w').ker =
      Submodule.span R0 ({![0, r0, r1, r2]} : Set (Fin 4 → R0))) :
    (∀ f : R0, f ≠ 0 → IsSMulRegular T f) ∧
      IsWeaklyRegular T [algebraMap R0 T r0, algebraMap R0 T r1] := by
  have htf : ∀ f : R0, f ≠ 0 → IsSMulRegular T f := by
    intro f hf y₁ y₂ hy
    suffices h0 : y₁ - y₂ = 0 from sub_eq_zero.mp h0
    have hfy : f • (y₁ - y₂) = 0 := by rw [smul_sub, sub_eq_zero]; exact hy
    obtain ⟨a, ha⟩ := hf'_surj (y₁ - y₂)
    have hfa : f • a ∈ (presMap (R := R0) u' v' w').ker := by
      rw [LinearMap.mem_ker, map_smul, ha, hfy]
    rw [hf'_ker, Submodule.mem_span_singleton] at hfa
    obtain ⟨g, hg⟩ := hfa
    have h1 : f * a 1 = g * r0 := by
      have := congrFun hg 1; simpa using this.symm
    have h2 : f * a 2 = g * r1 := by
      have := congrFun hg 2; simpa using this.symm
    obtain ⟨q, hq⟩ := hr_coprime f g (a 1) (a 2) hf h1 h2
    have ha_eq : a = q • ![0, r0, r1, r2] := by
      funext i
      apply mul_left_cancel₀ hf
      have hi := congrFun hg i
      simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
      rw [← hi, hq]; ring
    rw [← ha, ha_eq]
    have hmem : q • (![0, r0, r1, r2] : Fin 4 → R0) ∈ (presMap (R := R0) u' v' w').ker := by
      rw [hf'_ker]; exact Submodule.mem_span_singleton.mpr ⟨q, rfl⟩
    exact hmem
  refine ⟨htf, ?_⟩
  -- Unpack `IsWeaklyRegular R0 [r0, r1, r2]` into its three regularity conditions.
  rw [isWeaklyRegular_cons_iff] at hr_reg
  obtain ⟨hr0_reg, hr12_reg⟩ := hr_reg
  rw [isWeaklyRegular_cons_iff] at hr12_reg
  obtain ⟨hr1_reg, hr2_reg⟩ := hr12_reg
  rw [isWeaklyRegular_singleton_iff] at hr2_reg
  have hr0_ne : r0 ≠ 0 := by
    intro h0
    have h1 : r0 * (1 : R0) = r0 * 0 := by simp [h0]
    exact one_ne_zero (hr0_reg h1)
  have hr1_dvd : ∀ z w : R0, r1 * z = r0 * w → ∃ q : R0, r0 * q = z :=
    (isSMulRegular_quotSMulTop_iff r0 r1).mp hr1_reg
  have hr2_span : ∀ g a b : R0, r2 * g = r0 * a + r1 * b → ∃ c0 c1 : R0, g = c0 * r0 + c1 * r1 := by
    intro g a b hgab
    have hmk : r2 • (Submodule.Quotient.mk (Submodule.Quotient.mk g) :
        QuotSMulTop r1 (QuotSMulTop r0 R0)) = r2 • 0 := by
      rw [smul_zero]
      change Submodule.Quotient.mk (Submodule.Quotient.mk (r2 * g)) = 0
      rw [hgab, Submodule.Quotient.mk_add, Submodule.Quotient.mk_add]
      have h0 : (Submodule.Quotient.mk (r0 * a) : QuotSMulTop r0 R0) = 0 := by
        rw [Submodule.Quotient.mk_eq_zero]
        exact (mem_smul_top_iff_exists_smul r0 _).mpr ⟨a, rfl⟩
      rw [h0, Submodule.Quotient.mk_zero, zero_add, Submodule.Quotient.mk_eq_zero]
      exact (mem_smul_top_iff_exists_smul r1 _).mpr ⟨Submodule.Quotient.mk b, rfl⟩
    have hg0 : (Submodule.Quotient.mk (Submodule.Quotient.mk g) :
        QuotSMulTop r1 (QuotSMulTop r0 R0)) = 0 := hr2_reg hmk
    obtain ⟨c1_q, hc1_q⟩ := (mem_smul_top_iff_exists_smul r1 _).mp ((Submodule.Quotient.mk_eq_zero _).mp hg0)
    obtain ⟨c1, rfl⟩ := Submodule.Quotient.mk_surjective _ c1_q
    have hdiff : (Submodule.Quotient.mk (g - c1 * r1) : QuotSMulTop r0 R0) = 0 := by
      rw [Submodule.Quotient.mk_sub, sub_eq_zero, mul_comm c1 r1, ← smul_eq_mul,
        Submodule.Quotient.mk_smul]
      exact hc1_q.symm
    obtain ⟨c0, hc0⟩ := (mem_smul_top_iff_exists_smul r0 _).mp ((Submodule.Quotient.mk_eq_zero _).mp hdiff)
    refine ⟨c0, c1, ?_⟩
    linear_combination -hc0
  rw [isWeaklyRegular_cons_iff]
  refine ⟨?_, ?_⟩
  · intro y₁ y₂ h
    exact htf r0 hr0_ne (by simpa [Algebra.smul_def] using h)
  · rw [isWeaklyRegular_singleton_iff, isSMulRegular_quotSMulTop_iff]
    intro y₁ y₂ hy
    obtain ⟨a, rfl⟩ := hf'_surj y₁
    obtain ⟨b, rfl⟩ := hf'_surj y₂
    have hker : r1 • a - r0 • b ∈ (presMap (R := R0) u' v' w').ker := by
      rw [LinearMap.mem_ker, map_sub, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def]
      exact sub_eq_zero.mpr hy
    rw [hf'_ker, Submodule.mem_span_singleton] at hker
    obtain ⟨g, hg⟩ := hker
    have hc0 : r1 * a 0 = r0 * b 0 := by
      have := congrFun hg 0; simp at this; linear_combination -this
    have hc1 : r1 * a 1 = r0 * (b 1 + g) := by
      have := congrFun hg 1; simp at this; linear_combination -this
    have hc2 : r1 * (a 2 - g) = r0 * b 2 := by
      have := congrFun hg 2; simp at this; linear_combination -this
    have hc3 : r2 * g = r0 * (-b 3) + r1 * a 3 := by
      have := congrFun hg 3; simp at this; linear_combination this
    obtain ⟨q0, hq0⟩ := hr1_dvd (a 0) (b 0) hc0
    obtain ⟨q1, hq1⟩ := hr1_dvd (a 1) (b 1 + g) hc1
    obtain ⟨q2, hq2⟩ := hr1_dvd (a 2 - g) (b 2) hc2
    obtain ⟨c0, c1, hg_eq⟩ := hr2_span g (-b 3) (a 3) hc3
    have hc3' : r1 * (a 3 - c1 * r2) = r0 * (b 3 + c0 * r2) := by
      linear_combination -hc3 + r2 * hg_eq
    obtain ⟨q3, hq3⟩ := hr1_dvd (a 3 - c1 * r2) (b 3 + c0 * r2) hc3'
    let q : Fin 4 → R0 := ![q0, q1 - c1, q2 + c0, q3]
    have ha_decomp : a = r0 • q + c1 • ![0, r0, r1, r2] := by
      funext i; fin_cases i
      · change a 0 = r0 * q0 + c1 * 0
        linear_combination -hq0
      · change a 1 = r0 * (q1 - c1) + c1 * r0
        linear_combination -hq1
      · change a 2 = r0 * (q2 + c0) + c1 * r1
        linear_combination -hq2 + hg_eq
      · change a 3 = r0 * q3 + c1 * r2
        linear_combination -hq3
    refine ⟨presMap (R := R0) u' v' w' q, ?_⟩
    have hrel0 : presMap (R := R0) u' v' w' (c1 • ![0, r0, r1, r2]) = 0 := by
      have hmem : c1 • (![0, r0, r1, r2] : Fin 4 → R0) ∈ (presMap (R := R0) u' v' w').ker := by
        rw [hf'_ker]; exact Submodule.mem_span_singleton.mpr ⟨c1, rfl⟩
      exact hmem
    rw [ha_decomp, map_add, map_smul, hrel0, add_zero, Algebra.smul_def]

/-! ## Section 6: Rees depth obstruction & final disproof -/

/-- Rees obstruction: in a Noetherian local ring `L` with maximal ideal `mL`, if `[r0, r1]` is
an `L`-regular sequence and `L ⧸ (r0, r1)` contains a nonzero element annihilated by `mL`,
then `DepthAtLeast L 3` is impossible. -/
private lemma not_depthAtLeast_three_of_socle.{u} (L : Type u) [CommRing L] [IsNoetherianRing L]
    [IsLocalRing L] (r0 r1 : L) (hreg2 : IsRegular L [r0, r1])
    (z : L ⧸ Ideal.span ({r0, r1} : Set L)) (hz_ne : z ≠ 0)
    (hz_kill : ∀ a ∈ IsLocalRing.maximalIdeal L, a • z = 0) :
    ¬ DepthAtLeast L 3 := by
  intro ⟨rs, hlen, hmem, hreg3⟩
  let mL := IsLocalRing.maximalIdeal L
  let N : ModuleCat.{u} L := ModuleCat.of L (L ⧸ mL)
  let M0 : ModuleCat.{u} L := ModuleCat.of L L
  have hsupp : Module.support L N ⊆ PrimeSpectrum.zeroLocus mL := by
    rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
  have hlt : mL • (⊤ : Submodule L M0) < ⊤ := by
    change mL • (⊤ : Ideal L) < ⊤
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact (IsLocalRing.maximalIdeal.isMaximal L).ne_top.lt_top
  have h_ext0 : ∀ i < 3, Subsingleton (Ext N M0 i) := by
    intro i hi
    exact ModuleCat.subsingleton_ext_of_exists_isRegular mL N hsupp M0 hlt rs hmem hreg3 i (hlen ▸ hi)
  rw [isRegular_cons_iff] at hreg2
  obtain ⟨hr0, hr1_list⟩ := hreg2
  rw [isRegular_cons_iff] at hr1_list
  obtain ⟨hr1, _⟩ := hr1_list
  have h_ext1 : ∀ i < 2, Subsingleton (Ext N (ModuleCat.of L (QuotSMulTop r0 L)) i) := by
    intro i hi
    have zero1 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h_ext0 i (by omega))
    have zero2 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h_ext0 (i + 1) (by omega))
    exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
      ((Ext.covariant_sequence_exact₃' N
        (IsSMulRegular.smulShortComplex_shortExact (M := M0) hr0)) i (i + 1) rfl)
      (zero1.eq_zero_of_src _) (zero2.eq_zero_of_tgt _)
  let M1 : ModuleCat.{u} L := ModuleCat.of L (QuotSMulTop r0 L)
  have h_ext2 : Subsingleton (Ext N (ModuleCat.of L (QuotSMulTop r1 M1)) 0) := by
    have zero1 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h_ext1 0 (by omega))
    have zero2 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h_ext1 1 (by omega))
    exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
      ((Ext.covariant_sequence_exact₃' N
        (IsSMulRegular.smulShortComplex_shortExact (M := M1) hr1)) 0 1 rfl)
      (zero1.eq_zero_of_src _) (zero2.eq_zero_of_tgt _)
  have : Subsingleton (N ⟶ ModuleCat.of L (QuotSMulTop r1 M1)) :=
    Ext.addEquiv₀.subsingleton_congr.mp h_ext2
  have hsub_lin : Subsingleton ((L ⧸ mL) →ₗ[L] QuotSMulTop r1 (QuotSMulTop r0 L)) :=
    (@ModuleCat.homAddEquiv L _ N (ModuleCat.of L (QuotSMulTop r1 M1))).symm.subsingleton
  -- Build an `L`-linear map `L ⧸ mL →ₗ[L] L ⧸ span {r0, r1}` sending `1 ↦ z`,
  -- and compose with the isomorphism `L ⧸ span {r0, r1} ≃ₗ[L] QuotSMulTop r1 (QuotSMulTop r0 L)`.
  let I2 : Ideal L := Ideal.span ({r0, r1} : Set L)
  let Φz : (L ⧸ mL) →ₗ[L] (L ⧸ I2) :=
    Submodule.liftQ mL (LinearMap.toSpanSingleton L (L ⧸ I2) z) (fun a ha => by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hz_kill a ha)
  let toQ : (L ⧸ I2) →ₗ[L] QuotSMulTop r1 (QuotSMulTop r0 L) :=
    Submodule.liftQ I2
      ((Submodule.mkQ (r1 • (⊤ : Submodule L (QuotSMulTop r0 L)))).comp
        (Submodule.mkQ (r0 • (⊤ : Submodule L L))))
      (by
        rw [Ideal.span_le]
        intro x hx
        change (Submodule.mkQ (r1 • (⊤ : Submodule L (QuotSMulTop r0 L))))
          ((Submodule.mkQ (r0 • (⊤ : Submodule L L))) x) = 0
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with hx | hx
        · rw [hx]
          have h0 : Submodule.mkQ (r0 • (⊤ : Submodule L L)) r0 = 0 := by
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact (mem_smul_top_iff_exists_smul r0 r0).mpr ⟨1, mul_one r0⟩
          rw [h0, map_zero]
        · rw [hx, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact (mem_smul_top_iff_exists_smul r1 _).mpr ⟨Submodule.mkQ _ 1, by
            change r1 • Submodule.Quotient.mk 1 = Submodule.Quotient.mk r1
            rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]⟩)
  let inv1 : QuotSMulTop r0 L →ₗ[L] (L ⧸ I2) :=
    Submodule.liftQ (r0 • (⊤ : Submodule L L)) (Submodule.mkQ I2) (by
      intro x hx
      rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      obtain ⟨q, rfl⟩ := (mem_smul_top_iff_exists_smul r0 x).mp hx
      exact I2.mul_mem_right q (Ideal.subset_span (by simp)))
  let inv2 : QuotSMulTop r1 (QuotSMulTop r0 L) →ₗ[L] (L ⧸ I2) :=
    Submodule.liftQ (r1 • (⊤ : Submodule L (QuotSMulTop r0 L))) inv1 (by
      intro x hx
      rw [LinearMap.mem_ker]
      obtain ⟨q, rfl⟩ := (mem_smul_top_iff_exists_smul r1 x).mp hx
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change inv1 (Submodule.Quotient.mk (r1 * a)) = 0
      change Submodule.Quotient.mk (p := I2) (r1 * a) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact I2.mul_mem_right a (Ideal.subset_span (by simp)))
  have hinv_toQ : ∀ y : L ⧸ I2, inv2 (toQ y) = y := by
    intro y
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective I2 y
    rfl
  have hcomp_eq : toQ.comp Φz = 0 := Subsingleton.elim _ _
  have hz0 : z = 0 := by
    have h1 := congrArg (fun f : (L ⧸ mL) →ₗ[L] QuotSMulTop r1 (QuotSMulTop r0 L) =>
      inv2 (f (Submodule.Quotient.mk (p := mL) 1))) hcomp_eq
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, hinv_toQ] at h1
    have hΦ1 : Φz (Submodule.Quotient.mk (p := mL) 1) = z := by
      change LinearMap.toSpanSingleton L (L ⧸ I2) z 1 = z
      rw [LinearMap.toSpanSingleton_apply, one_smul]
    rw [hΦ1] at h1
    exact h1
  exact hz_ne hz0

/-- Putting Sections 5 and 6 together: `EtaleData B b` contradicts `IsCohenMacaulay (Localization.Away b)`. -/
private lemma false_of_etale_data_and_CM.{u} (B : Type u) [CommRing B] [Algebra ℂ B]
    [Algebra.FiniteType ℂ B]
    (b : B) (D : EtaleData.{u} B b) (hCM : IsCohenMacaulay (Localization.Away b)) : False := by
  let R0 := D.R0
  let := D.instCommRingR0
  let := D.instNoetherianR0
  let := D.instLocalR0
  let := D.instDomainR0
  let := D.instIC_R0
  let T := D.T
  let := D.instCommRingT
  let := D.instAlgR0T
  let := D.instAlgBT
  let := D.instFiniteR0T
  let := D.instNoetherianT
  let := D.instFlatBT
  let := D.instUnramBT
  let := D.instEssFTBT
  let x := D.x
  let c := D.c
  let r0 : R0 := x 0 - c 0 * x 3
  let r1 : R0 := x 1 - c 1 * x 3
  let r2 : R0 := x 2 - c 2 * x 3
  let t : R0 := x 3
  obtain ⟨hr_max, hr_reg, hr_coprime⟩ := regular_and_coprime_of_shear D.hm0 D.hx_reg c
  -- Step 1: Minimal prime `Q` of `I3 = (r0, r1, r2)` in `R0` with `t ∉ Q` and `3 ≤ Q.height`.
  let I3 : Ideal R0 := Ideal.span ({r0, r1, r2} : Set R0)
  have hI3_le : I3 ≤ IsLocalRing.maximalIdeal R0 := by
    rw [hr_max, Ideal.span_le]
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact Ideal.subset_span ⟨0, rfl⟩
    · exact Ideal.subset_span ⟨1, rfl⟩
    · exact Ideal.subset_span ⟨2, rfl⟩
  obtain ⟨Q, hQ_min, hQ_le⟩ := Ideal.exists_minimalPrimes_le hI3_le
  have : Q.IsPrime := hQ_min.isPrime
  have hI3_Q : I3 ≤ Q := hQ_min.1.2
  have hr0_Q : r0 ∈ Q := hI3_Q (Ideal.subset_span (Set.mem_insert r0 _))
  have hr1_Q : r1 ∈ Q := hI3_Q (Ideal.subset_span (Set.mem_insert_of_mem r0 (Set.mem_insert r1 _)))
  have hr2_Q : r2 ∈ Q := hI3_Q (Ideal.subset_span (Set.mem_insert_of_mem r0 (Set.mem_insert_of_mem r1 (Set.mem_singleton r2))))
  have hQ_ht_le : Q.height ≤ 3 := by
    have hcard : ({r0, r1, r2} : Set R0).ncard ≤ 3 := by
      apply (Set.ncard_insert_le r0 _).trans
      apply Nat.add_le_add_right
      apply (Set.ncard_insert_le r1 _).trans
      simp
    exact (Ideal.height_le_card_of_mem_minimalPrimes_span (by simp) hQ_min).trans (by exact_mod_cast hcard)
  have ht_not_Q : t ∉ Q := by
    intro htQ
    have hm0_le : IsLocalRing.maximalIdeal R0 ≤ Q := by
      rw [hr_max, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hr0_Q
      · exact hr1_Q
      · exact hr2_Q
      · exact htQ
    have hQ_eq : Q = IsLocalRing.maximalIdeal R0 := le_antisymm hQ_le hm0_le
    have h4 : (4 : WithBot ℕ∞) = (Q.height : WithBot ℕ∞) := by
      rw [← D.hdim_R0, hQ_eq, ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    have h4' : (4 : ℕ∞) = Q.height := WithBot.coe_injective h4
    have : (4 : ℕ∞) ≤ 3 := h4'.le.trans hQ_ht_le
    norm_num at this
  have hQ_ht_ge : (3 : ℕ∞) ≤ Q.height := by
    have : IsNoetherianRing (Localization.AtPrime Q) := IsLocalization.isNoetherianRing Q.primeCompl _ inferInstance
    have hregQ : IsRegular (Localization.AtPrime Q)
        ([r0, r1, r2].map (algebraMap R0 (Localization.AtPrime Q))) :=
      hr_reg.isRegular_of_isLocalization_of_mem (S := Localization.AtPrime Q) Q (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact hr0_Q
        · exact hr1_Q
        · exact hr2_Q)
    have hkr := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular _ hregQ
    have hnt : Nontrivial (Localization.AtPrime Q ⧸
        Ideal.ofList ([r0, r1, r2].map (algebraMap R0 (Localization.AtPrime Q)))) := by
      have h1 := hregQ.quot_ofList_smul_nontrivial (⊤ : Submodule _ _)
      have h2 : Ideal.ofList ([r0, r1, r2].map (algebraMap R0 (Localization.AtPrime Q))) =
          Ideal.ofList ([r0, r1, r2].map (algebraMap R0 (Localization.AtPrime Q))) • (⊤ : Ideal _) := by
        simp
      exact (Submodule.quotEquivOfEq _ _ h2).nontrivial_congr.mpr h1
    have h0le : (0 : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime Q ⧸
        Ideal.ofList ([r0, r1, r2].map (algebraMap R0 (Localization.AtPrime Q)))) :=
      ringKrullDim_nonneg_of_nontrivial
    have hdimQ : ringKrullDim (Localization.AtPrime Q) = Q.height :=
      IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q)
    rw [List.length_map, List.length_cons, List.length_cons, List.length_singleton, hdimQ] at hkr
    have h3le : ((3 : ℕ∞) : WithBot ℕ∞) ≤ (Q.height : WithBot ℕ∞) := by
      rw [← hkr]
      calc ((3 : ℕ∞) : WithBot ℕ∞) = 0 + ((1 + 1 + 1 : ℕ) : WithBot ℕ∞) := by norm_num
        _ ≤ _ := add_le_add h0le le_rfl
    exact WithBot.coe_le_coe.mp h3le
  -- Step 2: `J = ann_T(w̄)` satisfies `J.comap (algebraMap R0 T) = I3 ≤ Q`, lift `Q` to `Q_T ≥ J`.
  let I_T2 : Ideal T := Ideal.span ({algebraMap R0 T r0, algebraMap R0 T r1} : Set T)
  let J : Ideal T := I_T2.colon (Ideal.span ({D.w'} : Set T))
  have hrel_T : algebraMap R0 T r0 * D.u' + algebraMap R0 T r1 * D.v' + algebraMap R0 T r2 * D.w' = 0 := by
    have hmem : (![0, r0, r1, r2] : Fin 4 → R0) ∈ (presMap (R := R0) D.u' D.v' D.w').ker := by
      rw [D.hf'_ker]; exact Submodule.subset_span rfl
    rw [LinearMap.mem_ker] at hmem
    simpa [presMap, Algebra.smul_def] using hmem
  have hJ_comap : J.comap (algebraMap R0 T) ≤ Q := by
    intro s hs
    have hsw : algebraMap R0 T s * D.w' ∈ I_T2 := by
      have := (Submodule.mem_colon.mp hs) D.w' (Ideal.subset_span rfl)
      simpa [smul_eq_mul, mul_comm] using this
    rw [Ideal.mem_span_pair] at hsw
    obtain ⟨z0, z1, hz⟩ := hsw
    obtain ⟨a, rfl⟩ := D.hf'_surj z0
    obtain ⟨b, rfl⟩ := D.hf'_surj z1
    have hker : r0 • a + r1 • b - ![0, 0, 0, s] ∈ (presMap (R := R0) D.u' D.v' D.w').ker := by
      rw [LinearMap.mem_ker, map_sub, map_add, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def]
      have h0s : presMap (R := R0) D.u' D.v' D.w' ![0, 0, 0, s] = algebraMap R0 T s * D.w' := by
        simp [presMap, Algebra.smul_def]; rfl
      rw [h0s]
      linear_combination hz
    rw [D.hf'_ker, Submodule.mem_span_singleton] at hker
    obtain ⟨q, hq⟩ := hker
    have h3 := congrFun hq 3
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, Matrix.cons_val] at h3
    have hs_eq : s = a 3 * r0 + b 3 * r1 - q * r2 := by linear_combination h3
    rw [hs_eq]
    exact Q.sub_mem (Q.add_mem (Q.mul_mem_left _ hr0_Q) (Q.mul_mem_left _ hr1_Q))
      (Q.mul_mem_left _ hr2_Q)
  have : Algebra.IsIntegral R0 T := Algebra.IsIntegral.of_finite R0 T
  obtain ⟨Q_T, hJ_le_QT, hQT_prime, hQT_comap⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral Q J hJ_comap
  have : Q_T.IsPrime := hQT_prime
  have : Q_T.LiesOver Q := ⟨hQT_comap.symm⟩
  -- Step 3: `T` is `R0`-torsion-free and `[r0, r1]` is weakly regular on `T`.
  obtain ⟨hT_tf, hreg2_T⟩ :=
    torsionFree_and_reg2_T r0 r1 r2 D.u' D.v' D.w' hr_reg hr_coprime D.hf'_surj D.hf'_ker
  -- Step 4: Height bound `3 ≤ Q_T.height` via minimal prime `𝔭 ≤ Q_T` + Going-Down for `R0 ↪ T ⧸ 𝔭`.
  obtain ⟨𝔭, h𝔭_min, h𝔭_le⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal T) ≤ Q_T)
  have : 𝔭.IsPrime := h𝔭_min.isPrime
  have h𝔭_comap : 𝔭.comap (algebraMap R0 T) = ⊥ := by
    ext f
    simp only [Ideal.mem_comap, Ideal.mem_bot]
    refine ⟨fun hf => ?_, fun hf => by simp [hf]⟩
    by_contra hf0
    let Lp := Localization.AtPrime 𝔭
    have hnil : algebraMap T Lp (algebraMap R0 T f) ∈ nilradical Lp := by
      rw [nilradical_eq_sInf, Submodule.mem_sInf]
      intro (P_loc : Ideal Lp) hP_prime
      have : P_loc.IsPrime := hP_prime
      have hcomap_le : P_loc.comap (algebraMap T Lp) ≤ 𝔭 := by
        intro y hy
        change algebraMap T Lp y ∈ P_loc at hy
        by_contra hy_not
        have hu : IsUnit (algebraMap T Lp y) := IsLocalization.map_units Lp (⟨y, hy_not⟩ : 𝔭.primeCompl)
        have h1_mem : (1 : Lp) ∈ P_loc := by
          have := P_loc.mul_mem_right ((hu.unit⁻¹ : Lpˣ) : Lp) hy
          simpa using this
        exact hP_prime.ne_top ((Ideal.eq_top_iff_one P_loc).mpr h1_mem)
      have hcomap_eq : P_loc.comap (algebraMap T Lp) = 𝔭 :=
        le_antisymm hcomap_le (h𝔭_min.2 ⟨Ideal.comap_isPrime _ P_loc, bot_le⟩ hcomap_le)
      have : algebraMap R0 T f ∈ P_loc.comap (algebraMap T Lp) := by rw [hcomap_eq]; exact hf
      exact this
    obtain ⟨n, hn⟩ := hnil
    rw [← map_pow] at hn
    obtain ⟨⟨s, hs⟩, hs0⟩ := (IsLocalization.map_eq_zero_iff 𝔭.primeCompl Lp _).mp hn
    have hfn_kill : (f ^ n) • s = 0 := by
      rw [Algebra.smul_def, map_pow, mul_comm]; exact hs0
    have hs_zero : s = 0 := hT_tf (f ^ n) (pow_ne_zero n hf0) (hfn_kill.trans (smul_zero _).symm)
    exact hs (hs_zero ▸ 𝔭.zero_mem)
  have hQT_ht_ge : (3 : ℕ∞) ≤ Q_T.height := by
    let T' := T ⧸ 𝔭
    have : IsDomain T' := Ideal.Quotient.isDomain 𝔭
    have hker_mk : RingHom.ker (Ideal.Quotient.mk 𝔭) = 𝔭 := Ideal.mk_ker
    have hcomap_bot : (⊥ : Ideal T').comap (Ideal.Quotient.mk 𝔭) = 𝔭 := by
      rw [← RingHom.ker_eq_comap_bot, hker_mk]
    have h_inj : Function.Injective (algebraMap R0 T') := by
      rw [RingHom.injective_iff_ker_eq_bot]
      change (⊥ : Ideal T').comap ((Ideal.Quotient.mk 𝔭).comp (algebraMap R0 T)) = ⊥
      rw [← Ideal.comap_comap, hcomap_bot]
      exact h𝔭_comap
    have : FaithfulSMul R0 T' := (faithfulSMul_iff_algebraMap_injective R0 T').mpr h_inj
    have : Algebra.IsIntegral R0 T' := Algebra.IsIntegral.trans R0
    let Q_T' : Ideal T' := Q_T.map (Ideal.Quotient.mk 𝔭)
    have hQT'_comap_mk : Q_T'.comap (Ideal.Quotient.mk 𝔭) = Q_T :=
      (Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective Q_T).trans
        (sup_eq_left.mpr (hcomap_bot.symm ▸ h𝔭_le))
    have : Q_T'.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (hker_mk.symm ▸ h𝔭_le)
    have : Q_T'.LiesOver Q := ⟨by
      rw [Ideal.under_def]
      change Q = Q_T'.comap ((Ideal.Quotient.mk 𝔭).comp (algebraMap R0 T))
      rw [← Ideal.comap_comap, hQT'_comap_mk, hQT_comap]⟩
    obtain ⟨l, hl_last, hl_len⟩ := Q.exists_ltSeries_length_eq_height
    have : Q_T'.LiesOver l.last.asIdeal := by rw [hl_last]; infer_instance
    obtain ⟨l', hl'_len, hl'_last, _⟩ := Ideal.exists_ltSeries_of_hasGoingDown l Q_T'
    let lT : LTSeries (PrimeSpectrum T) :=
      l'.map (PrimeSpectrum.comap (Ideal.Quotient.mk 𝔭))
        (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective)
    have hlT_last : lT.last = ⟨Q_T, inferInstance⟩ := by
      apply PrimeSpectrum.ext
      change l'.last.asIdeal.comap (Ideal.Quotient.mk 𝔭) = Q_T
      rw [hl'_last, hQT'_comap_mk]
    have hle_ord : (lT.length : ℕ∞) ≤ Order.height (⟨Q_T, inferInstance⟩ : PrimeSpectrum T) :=
      Order.length_le_height hlT_last.le
    rw [← PrimeSpectrum.height_eq_orderHeight] at hle_ord
    have hlen_eq : (lT.length : ℕ∞) = Q.height := by
      change (l'.length : ℕ∞) = Q.height
      rw [hl'_len, hl_len]
    exact hQ_ht_ge.trans (hlen_eq ▸ hle_ord)
  -- Step 5: `qB = Q_T.comap (algebraMap B T)` has `b ∉ qB`, `ringKrullDim B_{qB} ≥ 3`,
  -- so `hCM` transfers to `DepthAtLeast (Localization.AtPrime Q_T) 3`!
  let qB : Ideal B := Q_T.comap (algebraMap B T)
  have : qB.IsPrime := Ideal.comap_isPrime (algebraMap B T) Q_T
  have : Q_T.LiesOver qB := ⟨rfl⟩
  have hb_not_qB : b ∉ qB := by
    intro hb
    have ht_in : algebraMap R0 T t ∈ Q_T := by rw [D.ht_eq]; exact hb
    have : t ∈ Q_T.comap (algebraMap R0 T) := ht_in
    rw [hQT_comap] at this
    exact ht_not_Q this
  let L := Localization.AtPrime Q_T
  let Bq := Localization.AtPrime qB
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℂ B
  have : IsNoetherianRing Bq := IsLocalization.isNoetherianRing qB.primeCompl Bq inferInstance
  have : IsNoetherianRing L := IsLocalization.isNoetherianRing Q_T.primeCompl L inferInstance
  let : Algebra Bq L := Localization.AtPrime.algebraOfLiesOver qB Q_T
  have : Localization.AtPrime.IsLiesOverAlgebra qB Q_T := ⟨rfl⟩
  have : Module.Flat Bq L := inferInstance
  have : Algebra.FormallyUnramified B L := Algebra.FormallyUnramified.comp B T L
  have : Algebra.FormallyUnramified Bq L := Algebra.FormallyUnramified.of_restrictScalars B _ _
  have : Algebra.EssFiniteType B L := Algebra.EssFiniteType.comp B T L
  have : Algebra.EssFiniteType Bq L := Algebra.EssFiniteType.of_comp B _ _
  have : IsLocalHom (algebraMap Bq L) :=
    Localization.isLocalHom_localRingHom qB Q_T (algebraMap B T) rfl
  have : Module.FaithfullyFlat Bq L := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hmL_liesOver : (IsLocalRing.maximalIdeal L).LiesOver (IsLocalRing.maximalIdeal Bq) := by
    refine ⟨?_⟩
    rw [Ideal.under_def]
    ext a
    simp only [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
  have hht_eq : (IsLocalRing.maximalIdeal L).height = (IsLocalRing.maximalIdeal Bq).height := by
    have h1 := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
      (IsLocalRing.maximalIdeal Bq) (IsLocalRing.maximalIdeal L)
    have hmap : (IsLocalRing.maximalIdeal Bq).map (algebraMap Bq L) = IsLocalRing.maximalIdeal L :=
      Algebra.FormallyUnramified.map_maximalIdeal
    have hzero : ((IsLocalRing.maximalIdeal L).map
        (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal Bq).map (algebraMap Bq L)))).height = 0 := by
      rw [hmap, Ideal.map_quotient_self]
      have : IsField (L ⧸ IsLocalRing.maximalIdeal L) :=
        (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp (IsLocalRing.maximalIdeal.isMaximal L)
      let : Field (L ⧸ IsLocalRing.maximalIdeal L) := this.toField
      exact Ideal.height_eq_zero_iff_eq_bot.mpr rfl
    rw [hzero, add_zero] at h1
    exact h1
  have hdim_Bq : ((3 : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim Bq := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hht_eq,
      IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
      IsLocalization.AtPrime.ringKrullDim_eq_height Q_T L]
    exact WithBot.coe_le_coe.mpr hQT_ht_ge
  let qB_away : Ideal (Localization.Away b) := qB.map (algebraMap B (Localization.Away b))
  have hdisj : Disjoint (Submonoid.powers b : Set B) (qB : Set B) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime b).mpr hb_not_qB
  have : qB_away.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers b) (Localization.Away b) qB inferInstance hdisj
  let eLoc : Localization.AtPrime qB_away ≃+* Bq := localizationAtPrimeAwayEquiv b qB hb_not_qB
  have hdim_away : ((3 : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime qB_away) := by
    rw [ringKrullDim_eq_of_ringEquiv eLoc]; exact hdim_Bq
  have hdepth_Bq : DepthAtLeast Bq 3 := depthAtLeast_of_ringEquiv eLoc (hCM qB_away 3 hdim_away)
  have hdepth_L : DepthAtLeast L 3 := by
    obtain ⟨xs, hlen, hmem, hreg⟩ := hdepth_Bq
    refine ⟨xs.map (algebraMap Bq L), by simp [hlen], ?_, hreg.of_faithfullyFlat⟩
    intro y hy
    rcases List.mem_map.mp hy with ⟨a, ha, rfl⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
    exact (IsLocalRing.mem_maximalIdeal _).mp (hmem a ha)
  -- Step 6: Localize `[r0, r1]` to `L`, construct nonzero socle element `z ∈ L / (r0L, r1L)`,
  -- and apply `not_depthAtLeast_three_of_socle`!
  let r0L : L := algebraMap T L (algebraMap R0 T r0)
  let r1L : L := algebraMap T L (algebraMap R0 T r1)
  let r2L : L := algebraMap T L (algebraMap R0 T r2)
  have hr0_QT : algebraMap R0 T r0 ∈ Q_T := by
    change r0 ∈ Q_T.comap (algebraMap R0 T); rw [hQT_comap]; exact hr0_Q
  have hr1_QT : algebraMap R0 T r1 ∈ Q_T := by
    change r1 ∈ Q_T.comap (algebraMap R0 T); rw [hQT_comap]; exact hr1_Q
  have hr2_QT : algebraMap R0 T r2 ∈ Q_T := by
    change r2 ∈ Q_T.comap (algebraMap R0 T); rw [hQT_comap]; exact hr2_Q
  have hreg2_L : IsRegular L [r0L, r1L] := by
    simpa [r0L, r1L] using hreg2_T.isRegular_of_isLocalization_of_mem (S := L) Q_T (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> assumption)
  let I_L2 : Ideal L := Ideal.span ({r0L, r1L} : Set L)
  let I_L3 : Ideal L := Ideal.span ({r0L, r1L, r2L} : Set L)
  let wL : L ⧸ I_L2 := Ideal.Quotient.mk I_L2 (algebraMap T L D.w')
  have hwL_ne : wL ≠ 0 := by
    intro h0
    have hmem : algebraMap T L D.w' ∈ I_L2 := (Ideal.Quotient.eq_zero_iff_mem).mp h0
    have hmap2 : I_L2 = I_T2.map (algebraMap T L) := by
      simp only [I_L2, I_T2, Ideal.map_span, Set.image_pair, r0L, r1L]
    rw [hmap2, IsLocalization.mem_map_algebraMap_iff Q_T.primeCompl L] at hmem
    obtain ⟨⟨⟨xT, hxT⟩, ⟨s, hs⟩⟩, heq⟩ := hmem
    have heq' : algebraMap T L xT = algebraMap T L (s * D.w') := by
      rw [map_mul, mul_comm]
      exact heq.symm
    obtain ⟨⟨u, hu⟩, hueq⟩ := (IsLocalization.eq_iff_exists Q_T.primeCompl L).mp heq'
    have hprod : (u * s) * D.w' ∈ I_T2 := by
      have : (u * s) * D.w' = u * xT := by linear_combination -hueq
      rw [this]
      exact I_T2.mul_mem_left u hxT
    have hus_J : u * s ∈ J := by
      rw [Submodule.mem_colon]
      intro y hy
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hy
      have : (u * s) • (D.w' * c) = c * ((u * s) * D.w') := by simp [smul_eq_mul]; ring
      rw [this]
      exact I_T2.mul_mem_left c hprod
    exact Q_T.primeCompl.mul_mem hu hs (hJ_le_QT hus_J)
  have hI3_kill : ∀ a ∈ I_L3, a • wL = 0 := by
    intro a ha
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 => by rw [add_smul, h1, h2, add_zero])
      (fun r _ _ h1 => by rw [smul_eq_mul, mul_smul, h1, smul_zero]) ha
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    change Ideal.Quotient.mk I_L2 (y * algebraMap T L D.w') = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    rcases hy with rfl | rfl | rfl
    · exact I_L2.mul_mem_right _ (Ideal.subset_span (by simp))
    · exact I_L2.mul_mem_right _ (Ideal.subset_span (by simp))
    · have hrel_L : r0L * algebraMap T L D.u' + r1L * algebraMap T L D.v' +
          r2L * algebraMap T L D.w' = 0 := by
        have := congrArg (algebraMap T L) hrel_T
        simpa [r0L, r1L, r2L] using this
      have heq : r2L * algebraMap T L D.w' =
          -(r0L * algebraMap T L D.u' + r1L * algebraMap T L D.v') := by linear_combination hrel_L
      rw [heq]
      exact I_L2.neg_mem (I_L2.add_mem (I_L2.mul_mem_right _ (Ideal.subset_span (by simp)))
        (I_L2.mul_mem_right _ (Ideal.subset_span (by simp))))
  -- Show `IsLocalRing.maximalIdeal L ≤ I_L3.radical` using minimality of `Q` over `I3` and integral incomparability.
  have hmL_le_rad : IsLocalRing.maximalIdeal L ≤ I_L3.radical := by
    rw [Ideal.radical_eq_sInf]
    apply le_sInf
    rintro P_L ⟨hI3_PL, hPL_prime⟩
    have : P_L.IsPrime := hPL_prime
    let P_T : Ideal T := P_L.comap (algebraMap T L)
    have : P_T.IsPrime := Ideal.comap_isPrime _ P_L
    have hPT_le_QT : P_T ≤ Q_T := by
      intro y hy
      change algebraMap T L y ∈ P_L at hy
      by_contra hy_not
      have hu : IsUnit (algebraMap T L y) := IsLocalization.map_units L (⟨y, hy_not⟩ : Q_T.primeCompl)
      have h1_mem : (1 : L) ∈ P_L := by
        have := P_L.mul_mem_right ((hu.unit⁻¹ : Lˣ) : L) hy
        simpa using this
      exact hPL_prime.ne_top ((Ideal.eq_top_iff_one P_L).mpr h1_mem)
    have hI3_le_PT : I3 ≤ P_T.comap (algebraMap R0 T) := by
      rw [Ideal.span_le]
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact hI3_PL (Ideal.subset_span (by simp [r0L]))
      · exact hI3_PL (Ideal.subset_span (by simp [r1L]))
      · exact hI3_PL (Ideal.subset_span (by simp [r2L]))
    have hcomap_le_Q : P_T.comap (algebraMap R0 T) ≤ Q := by
      rw [← hQT_comap]; exact Ideal.comap_mono hPT_le_QT
    have hcomap_eq_Q : P_T.comap (algebraMap R0 T) = Q :=
      le_antisymm hcomap_le_Q (hQ_min.2 ⟨Ideal.comap_isPrime _ P_T, hI3_le_PT⟩ hcomap_le_Q)
    have hPT_eq_QT : P_T = Q_T := by
      by_contra hne
      have hlt : P_T < Q_T := lt_of_le_of_ne hPT_le_QT hne
      have hlt_comap := Ideal.IsIntegral.comap_lt_comap (R := R0) hlt
      rw [hcomap_eq_Q, hQT_comap] at hlt_comap
      exact lt_irrefl Q hlt_comap
    have hmap_eq : Q_T.map (algebraMap T L) = P_T.map (algebraMap T L) := by rw [hPT_eq_QT]
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q_T L, hmap_eq]
    exact Ideal.map_comap_le
  obtain ⟨N, hN_le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hmL_le_rad (IsNoetherian.noetherian _)
  have hN_kill : ∀ a ∈ (IsLocalRing.maximalIdeal L) ^ N, a • wL = 0 :=
    fun a ha => hI3_kill a (hN_le ha)
  classical
  let P_nat : ℕ → Prop := fun n => ∀ a ∈ (IsLocalRing.maximalIdeal L) ^ n, a • wL = 0
  have hex_P : ∃ n, P_nat n := ⟨N, hN_kill⟩
  let n := Nat.find hex_P
  have hn_spec : P_nat n := Nat.find_spec hex_P
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    have h1 : (1 : L) • wL = 0 := hn_spec 1 (by rw [hn0, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
    rw [one_smul] at h1
    exact hwL_ne h1
  have hk_not : ¬ P_nat (n - 1) := Nat.find_min hex_P (by omega)
  simp only [P_nat] at hk_not
  push Not at hk_not
  obtain ⟨y, hy_mem, hy_ne⟩ := hk_not
  let z : L ⧸ I_L2 := y • wL
  have hz_kill : ∀ a ∈ IsLocalRing.maximalIdeal L, a • z = 0 := by
    intro a ha
    have hay : a * y ∈ (IsLocalRing.maximalIdeal L) ^ n := by
      have hn_eq : n = (n - 1) + 1 := by omega
      rw [hn_eq, pow_succ']
      exact Ideal.mul_mem_mul ha hy_mem
    simpa [z, mul_smul] using hn_spec (a * y) hay
  exact not_depthAtLeast_three_of_socle L r0L r1L hreg2_L z hy_ne hz_kill hdepth_L

theorem main_false.{u} :
    ¬ (∀ (A : Type u) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A], IsS2 A →
      ∃ (B : Type u) (ringStructure : CommRing B),
        let := ringStructure
        ∃ algebraStructure : Algebra ℂ B,
          let := algebraStructure
          Algebra.FiniteType ℂ B ∧
            ∃ b : B, b ≠ 0 ∧ b ∈ nonZeroDivisors B ∧
              Nonempty ((B ⧸ Ideal.span ({b} : Set B)) ≃ₐ[ℂ] A) ∧
              IsCohenMacaulay (Localization.Away b)) := by
  intro hmain
  have : Algebra.FiniteType ℂ (ULift.{u} A0) :=
    Algebra.FiniteType.equiv finiteType_A0 (ULift.algEquiv (R := ℂ) (A := A0)).symm
  have hS2 : IsS2 (ULift.{u} A0) :=
    isS2_of_ringEquiv (ULift.algEquiv (R := ℂ) (A := A0)).symm.toRingEquiv isS2_A0
  obtain ⟨B, rB, aB, hFT_B, b, _, hb_nzd, ⟨eBA'⟩, hCM⟩ := hmain (ULift.{u} A0) hS2
  let := rB
  let := aB
  have := hFT_B
  let eBA : (B ⧸ Ideal.span ({b} : Set B)) ≃ₐ[ℂ] A0 :=
    eBA'.trans (ULift.algEquiv (R := ℂ) (A := A0))
  obtain ⟨D⟩ := exists_etale_data B b hb_nzd eBA
  exact false_of_etale_data_and_CM B b D hCM

end DepthTransfer

end MO306718Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306718.main) :=
  MO306718Disproof.main_false
