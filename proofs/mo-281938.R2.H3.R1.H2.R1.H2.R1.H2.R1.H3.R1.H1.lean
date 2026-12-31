import OMAReductions.R_mo_281938_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1

/-!
OpenAI, openai/math (Apache-2.0), lean/OAI/NumberTheory/Transcendence
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
Lean port by laurilehtinen, https://github.com/lefttosolve2/open-math-agents/pull/383012
Modified for this result. Modules are regrouped by their mathematical dependencies.
-/

-- Shared.Smooth
section
section
namespace OAI.NumberTheory.Transcendence
open Function
variable {R S : Type*} [CommRing R] [CommRing S]
section Generic
theorem formallySmooth_charZero (K L : Type*) [Field K] [Field L] [Algebra K L] [CharZero L] :
    Algebra.FormallySmooth K L := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  have := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1
theorem formallySmooth_of_isField [Algebra R S] (hR : IsField R) (hS : IsField S) [CharZero S] :
    Algebra.FormallySmooth R S := by
  let := hR.toField
  let := hS.toField
  exact formallySmooth_charZero _ _
theorem isField_localization_of_mem_minimalPrimes [IsReduced R]
    {p : Ideal R} [p.IsPrime] (hp : p ∈ minimalPrimes R) :
    IsField (Localization.AtPrime p) := by
  have := Ring.KrullDimLE.of_isLocalization p hp (Localization.AtPrime p)
  exact Ring.KrullDimLE.isField_of_isReduced
theorem isSmoothAt_of_mem_minimalPrimes [Algebra R S] [IsReduced R] [IsReduced S]
    [Algebra ℚ S] {q : Ideal S} [q.IsPrime] (hq : q ∈ minimalPrimes S)
    (hp : q.under R ∈ minimalPrimes R) : Algebra.IsSmoothAt R q := by
  let p := q.under R
  let := Localization.AtPrime.algebraOfLiesOver p q
  have : CharZero (Localization.AtPrime q) := algebraRat.charZero _
  have := formallySmooth_of_isField (isField_localization_of_mem_minimalPrimes hp)
    (isField_localization_of_mem_minimalPrimes hq)
  have : Algebra.FormallySmooth R (Localization.AtPrime p) :=
    .of_isLocalization p.primeCompl
  exact Algebra.FormallySmooth.comp R (Localization.AtPrime p) _
theorem nonempty_smoothLocus [Algebra R S] [IsReduced R] [IsReduced S]
    [Algebra ℚ S] [Nontrivial R] (h : Injective (algebraMap R S)) :
    (Algebra.smoothLocus R S).Nonempty := by
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes (R := R) bot_ne_top
  obtain ⟨q, hq, rfl⟩ := Ideal.exists_minimalPrimes_comap_eq (I := ⊥) (algebraMap R S) p
    (by rwa [Ideal.comap_bot_of_injective _ h])
  have := hq.1.1
  exact ⟨⟨q, this⟩, isSmoothAt_of_mem_minimalPrimes hq hp⟩
end Generic
theorem isSmoothAt_of_equiv {R' S' : Type*} [CommRing R'] [CommRing S']
    [Algebra R S] [Algebra R' S']
    {p : Ideal S} [p.IsPrime] {p' : Ideal S'} [p'.IsPrime]
    (e : R ≃+* R') (f : S ≃+* S')
    (hf : ∀ x, f (algebraMap R S x) = algebraMap R' S' (e x))
    (h : p = p'.comap f) (hp : Algebra.IsSmoothAt R p) :
    Algebra.IsSmoothAt R' p' := by
  let g := Localization.localRingEquiv p p' f h
  have he : algebraMap R' (Localization.AtPrime p') =
      (g : _ →+* _).comp ((algebraMap R (Localization.AtPrime p)).comp e.symm) := by
    ext x
    change _ = g (algebraMap R (Localization.AtPrime p) (e.symm x))
    rw [IsScalarTower.algebraMap_apply R' S', IsScalarTower.algebraMap_apply R S]
    change _ = Localization.localRingHom p p' f h _
    erw [Localization.localRingHom_to_map]
    change _ = algebraMap S' (Localization.AtPrime p') (f _)
    rw [hf, e.apply_symm_apply]
  apply RingHom.formallySmooth_algebraMap.mp
  rw [he]
  exact .comp (.comp (.of_bijective e.symm.bijective) (RingHom.formallySmooth_algebraMap.mpr hp))
    (.of_bijective g.bijective)
theorem smooth_of_homogeneous [Algebra R S] [IsReduced R] [IsReduced S]
    [Algebra ℚ S] [IsJacobsonRing S] [Algebra.FinitePresentation R S]
    (hi : Injective (algebraMap R S))
    (h : ∀ p q : Ideal S, p.IsMaximal → q.IsMaximal →
      ∃ (e : R ≃+* R) (f : S ≃+* S), (∀ x, f (algebraMap R S x) = algebraMap R S (e x)) ∧
        p = q.comap f) :
    Algebra.Smooth R S := by
  refine ⟨Algebra.smoothLocus_eq_univ_iff.mp ?_, inferInstance⟩
  by_contra hn
  have ho : IsOpen (Algebra.smoothLocus R S) := Algebra.isOpen_smoothLocus
  obtain ⟨q, hq, hqm⟩ := nonempty_inter_closedPoints (Set.nonempty_compl.mpr hn)
    ho.isClosed_compl.isLocallyClosed
  have : Nontrivial S := (Ideal.Quotient.mk q.asIdeal).domain_nontrivial
  have : Nontrivial R := (algebraMap R S).domain_nontrivial
  obtain ⟨p, hp, hpm⟩ := nonempty_inter_closedPoints (nonempty_smoothLocus hi) ho.isLocallyClosed
  obtain ⟨e, f, hf, hpq⟩ := h _ _ (p.isClosed_singleton_iff_isMaximal.mp hpm)
    (q.isClosed_singleton_iff_isMaximal.mp hqm)
  exact hq (isSmoothAt_of_equiv e f hf hpq hp)
section Reduced
open Polynomial TensorProduct
theorem natDegree_eq_zero_of_isIntegral [IsReduced R] {p : R[X]} (h : IsIntegral R p) :
    p.natDegree = 0 := by
  obtain ⟨q, hq, he⟩ := h
  have he' : q.comp p = 0 := he
  by_contra hp
  have h := coeff_comp_degree_mul_degree (p := q) hp
  rw [he', coeff_zero, hq.leadingCoeff, one_mul] at h
  have := IsNilpotent.eq_zero (x := p.leadingCoeff) ⟨_, h.symm⟩
  simp at this
  exact hp (by simp [this])
variable (R S) [Algebra R S]
theorem isReduced_of_smooth [Algebra.Smooth R S] [IsReduced R] : IsReduced S where
  eq_zero x := by
    rintro ⟨n, hx⟩
    have h : IsIntegral S (x ⊗ₜ[R] (X : R[X])) :=
      ⟨X ^ n, monic_X_pow _, by simp [Algebra.TensorProduct.tmul_pow, hx]⟩
    obtain ⟨y, hy⟩ := (toIntegralClosure_bijective_of_smooth (R := R)).2 ⟨_, h⟩
    let f := (TensorProduct.rid R S).toLinearMap.comp ((lcoeff R 1).lTensor S)
    have hall (z : S ⊗[R] integralClosure R R[X]) :
        f (toIntegralClosure R S R[X] z) = 0 := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add _ _ h₁ h₂ => simp [h₁, h₂]
      | tmul a p =>
        have hp : (p : R[X]).coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by
          rw [natDegree_eq_zero_of_isIntegral p.prop]
          exact Nat.zero_lt_one)
        simp [toIntegralClosure, f, hp]
    specialize hall y
    rw [hy] at hall
    simpa [f] using hall
end Reduced
end OAI.NumberTheory.Transcendence
end
end

-- Groups.Moment
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open MvPolynomial
section Degree
variable {σ : Type*} {R : Type*} [CommSemiring R]
lemma restrictTotalDegree_le_pow {S : Submodule R (MvPolynomial σ R)}
    (hX : ∀ i, X i ∈ S) (h1 : (1 : MvPolynomial σ R) ∈ S) (d : ℕ) :
    restrictTotalDegree σ R d ≤ S ^ d := by
  classical
  intro p hp
  rw [mem_restrictTotalDegree] at hp
  rw [p.as_sum]
  refine sum_mem fun i hi => ?_
  rw [monomial_eq, ← smul_eq_C_mul]
  apply Submodule.smul_mem
  apply pow_le_pow_right' (Submodule.one_le.mpr h1) ((le_totalDegree hi).trans hp)
  unfold Finsupp.prod Finsupp.sum
  induction i.support using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, pow_zero]
    exact Submodule.one_le.mp le_rfl
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, pow_add]
    exact Submodule.mul_mem_mul (S.pow_mem_pow (hX x) _) ih
lemma pow_le_restrictTotalDegree {S : Submodule R (MvPolynomial σ R)}
    (h : S ≤ restrictTotalDegree σ R 1) (d : ℕ) :
    S ^ d ≤ restrictTotalDegree σ R d := by
  induction d with
  | zero => simp [Submodule.one_le, mem_restrictTotalDegree]
  | succ d ih =>
    rw [pow_succ, Submodule.mul_le]
    intro x hx y hy
    rw [mem_restrictTotalDegree]
    exact (totalDegree_mul x y).trans (Nat.add_le_add
      ((mem_restrictTotalDegree ..).mp (ih hx)) ((mem_restrictTotalDegree ..).mp (h hy)))
lemma restrictTotalDegree_eq_span_pow (d : ℕ) :
    restrictTotalDegree σ R d =
      Submodule.span R (insert 1 (Set.range (X (σ := σ)))) ^ d := by
  refine le_antisymm (restrictTotalDegree_le_pow
    (fun i => Submodule.subset_span (Or.inr (Set.mem_range_self i)))
    (Submodule.subset_span (Set.mem_insert ..)) d)
    (pow_le_restrictTotalDegree (Submodule.span_le.mpr ?_) d)
  rintro x (rfl | ⟨i, rfl⟩)
  · exact (mem_restrictTotalDegree ..).mpr (by simp)
  · rcases subsingleton_or_nontrivial R with h | h
    · erw [Subsingleton.elim (X (R := R) i) 0]
      exact Submodule.zero_mem _
    · exact (mem_restrictTotalDegree ..).mpr (by simp)
lemma restrictTotalDegree_mul (i j : ℕ) :
    restrictTotalDegree σ R i * restrictTotalDegree σ R j =
      restrictTotalDegree σ R (i + j) := by
  rw [restrictTotalDegree_eq_span_pow, restrictTotalDegree_eq_span_pow,
    restrictTotalDegree_eq_span_pow, pow_add]
end Degree
open Matrix
public structure Moment (n : Type) [DecidableEq n] [Fintype n] where
  e : TensorExpr
  p : e.idx n → MvPolynomial (Bool × n × n) ℤ
variable {n : Type} [DecidableEq n] [Fintype n]
variable {R S : Type*} [CommRing R] [CommRing S]
namespace Moment
variable (μ ν : Moment n)
public abbrev idx := μ.e.idx n
public def value (g : GL n R) : μ.idx → R :=
  fun i => aeval (glEntries g) (μ.p i)
lemma value_map (f : R →+* S) (g : GL n R) :
    μ.value (GeneralLinearGroup.map f g) = f ∘ μ.value g :=
  funext fun i => aeval_glEntries_map_int f g (μ.p i)
public def input : μ.idx → ℤ := μ.value 1
lemma value_one : μ.value (1 : GL n R) = fun i => (μ.input i : R) := by
  have h := μ.value_map (Int.castRingHom R) 1
  rw [_root_.map_one] at h
  exact h
public def Works (g : GL n R) : Prop :=
  (μ.e.eval g).val *ᵥ μ.value 1 = μ.value g
lemma Works.input_eq {μ : Moment n} {g : GL n R} (h : μ.Works g) :
    (μ.e.eval g).val *ᵥ (fun i => (μ.input i : R)) = μ.value g := by
  rw [← value_one]
  exact h
public def poly (T : Type*) [CommRing T] : μ.idx → MvPolynomial (Bool × n × n) T :=
  fun i => MvPolynomial.map (Int.castRingHom T) (μ.p i)
lemma poly_int : μ.poly ℤ = μ.p := by
  ext1 i
  simp [poly, MvPolynomial.map_id, show Int.castRingHom ℤ = RingHom.id ℤ from Subsingleton.elim _ _]
lemma poly_map (f : R →+* S) (i) :
    MvPolynomial.map f (μ.poly R i) = μ.poly S i := by
  simp [poly, MvPolynomial.map_map, show f.comp (Int.castRingHom R) = Int.castRingHom S from Subsingleton.elim _ _]
lemma aeval_poly [Algebra R S] (g : GL n S) (i) :
    aeval (glEntries g) (μ.poly R i) = μ.value g i :=
  aeval_map_algebraMap R (glEntries g) (μ.p i)
public def one : Moment n := ⟨.one, fun _ => 1⟩
lemma value_one_moment (g : GL n R) : one.value g = fun _ => 1 :=
  funext fun _ => _root_.map_one (aeval (glEntries g))
lemma works_one (g : GL n R) : one.Works g := by
  rw [Works, value_one_moment, value_one_moment]
  exact one_mulVec _
public def plus : Moment n := ⟨μ.e.plus ν.e, Sum.elim μ.p ν.p⟩
lemma value_plus (g : GL n R) :
    (μ.plus ν).value g = Sum.elim (μ.value g) (ν.value g) :=
  funext fun i => by cases i <;> rfl
variable {μ ν} in
lemma Works.plus {g : GL n R} (hμ : μ.Works g) (hν : ν.Works g) : (μ.plus ν).Works g := by
  rw [Works, value_plus, value_plus]
  exact (fromBlocks_mulVec_sumElim_diag ..).trans (congrArg₂ Sum.elim hμ hν)
public def tens : Moment n := ⟨μ.e.tens ν.e, fun i => μ.p i.1 * ν.p i.2⟩
lemma value_tens (g : GL n R) :
    (μ.tens ν).value g = vecTensor (μ.value g) (ν.value g) :=
  funext fun _ => _root_.map_mul (aeval (glEntries g)) _ _
variable {μ ν} in
lemma Works.tens {g : GL n R} (hμ : μ.Works g) (hν : ν.Works g) : (μ.tens ν).Works g := by
  rw [Works, value_tens, value_tens]
  exact (kronecker_mulVec_vecTensor ..).trans
    (congrArg₂ (fun x y => vecTensor x y) hμ hν)
lemma poly_tens (i : μ.idx) (j : ν.idx) :
    (μ.tens ν).poly R (i,j) = μ.poly R i * ν.poly R j :=
  _root_.map_mul (MvPolynomial.map (Int.castRingHom R)) _ _
public def span (T : Type*) [CommRing T] : Submodule T (MvPolynomial (Bool × n × n) T) :=
  Submodule.span T (Set.range (μ.poly T))
open scoped Pointwise in
lemma span_tens :
    (μ.tens ν).span R = μ.span R * ν.span R := by
  unfold span
  rw [Submodule.span_mul_span]
  have h : Set.range ((μ.tens ν).poly R) =
      Set.range (μ.poly R) * Set.range (ν.poly R) := by
    ext x
    constructor
    · rintro ⟨⟨i, j⟩, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, (poly_tens ..).symm⟩
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨(i,j), poly_tens ..⟩
  rw [h]
lemma range_one_poly :
    Set.range ((one (n := n)).poly R) = {1} := by
  change Set.range (fun _ : Unit => MvPolynomial.map _ 1) = _
  simp
lemma span_one : (one (n := n)).span R = 1 := by
  rw [span, range_one_poly]
  exact Submodule.one_eq_span.symm
public def col (j : n) : Moment n := ⟨.x, fun i => X (false,i,j)⟩
public def dualCol (j : n) : Moment n := ⟨.dual .x, fun i => X (true,j,i)⟩
lemma value_col (g : GL n R) (j : n) :
    (col j).value g = g.val.col j :=
  funext fun i => aeval_X (glEntries g) (false,i,j)
lemma value_dualCol (g : GL n R) (j : n) :
    (dualCol j).value g = (glDual g).val.col j :=
  funext fun i => aeval_X (glEntries g) (true,j,i)
lemma works_col (g : GL n R) (j : n) : (col j).Works g := by
  rw [Works, value_col, value_col, Units.val_one]
  exact congrArg (fun M : Matrix n n R => M.col j) (_root_.mul_one g.val)
lemma works_dualCol (g : GL n R) (j : n) : (dualCol j).Works g := by
  rw [Works, value_dualCol, value_dualCol, _root_.map_one, Units.val_one]
  exact congrArg (fun M : Matrix n n R => M.col j) (_root_.mul_one (glDual g).val)
public def seed (l : List n) : Moment n :=
  l.foldr (fun j ν => ((col j).plus (dualCol j)).plus ν) one
lemma works_seed (g : GL n R) (l : List n) : (seed l).Works g := by
  induction l with
  | nil => exact works_one g
  | cons j l ih => exact ((works_col g j).plus (works_dualCol g j)).plus ih
open Set in
lemma range_seed_poly_aux (l : List n) :
    range ((seed l).poly R) =
      insert 1 (⋃ j ∈ l, range (fun i => X (false,i,j)) ∪ range (fun i => X (true,j,i))) := by
  induction l with
  | nil => simpa [seed] using (range_one_poly (n := n) (R := R))
  | cons j l ih =>
    have hadd (a b : Moment n) :
        range ((a.plus b).poly R) = range (a.poly R) ∪ range (b.poly R) := by
      ext x
      exact ⟨fun ⟨i, hi⟩ => by
        cases i with
        | inl i => exact .inl ⟨i, hi⟩
        | inr i => exact .inr ⟨i, hi⟩,
        fun h => by
          rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
          · exact ⟨.inl i, hi⟩
          · exact ⟨.inr i, hi⟩⟩
    change range ((((col j).plus (dualCol j)).plus (seed l)).poly R) = _
    rw [hadd, hadd, ih, union_insert]
    unfold poly
    simp [col, dualCol]
open Set in
lemma range_seed_poly {l : List n} (hl : ∀ i, i ∈ l) :
    range ((seed l).poly R) = insert 1 (range X) := by
  rw [range_seed_poly_aux]
  apply congrArg
  ext q
  simp only [mem_iUnion, mem_union, mem_range]
  constructor
  · rintro ⟨j, _, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩ <;> exact ⟨_, rfl⟩
  · rintro ⟨⟨b, i, j⟩, rfl⟩
    cases b
    · exact ⟨j, hl _, .inl ⟨i, rfl⟩⟩
    · exact ⟨i, hl _, .inr ⟨j, rfl⟩⟩
public def full (l : List n) : ℕ → Moment n
  | 0 => one
  | d+1 => (full l d).tens (seed l)
theorem works_full (g : GL n R) (l : List n) (d : ℕ) :
    (full l d).Works g := by
  induction d with
  | zero => exact works_one _
  | succ d ih => exact ih.tens (works_seed ..)
theorem span_full {l : List n} (hl : ∀ i, i ∈ l) (d : ℕ) :
    (full l d).span R = restrictTotalDegree (Bool × n × n) R d := by
  rw [restrictTotalDegree_eq_span_pow]
  induction d with
  | zero => rw [full, span_one, pow_zero]
  | succ d ih => rw [full, span_tens, ih, pow_succ, span, range_seed_poly hl]
public def expand : (μ.idx → R) →ₗ[R] MvPolynomial (Bool × n × n) R :=
  Fintype.linearCombination R (μ.poly R)
theorem expand_apply (v : μ.idx → R) :
    μ.expand v = ∑ i, v i • μ.poly R i :=
  Fintype.linearCombination_apply ..
theorem range_expand :
    (μ.expand (R := R)).range = μ.span R :=
  Fintype.range_linearCombination ..
theorem map_expand (f : R →+* S) (v : μ.idx → R) :
    MvPolynomial.map f (μ.expand v) = μ.expand (f ∘ v) := by
  simp only [expand_apply, smul_eq_C_mul, _root_.map_sum, _root_.map_mul, map_C,
    Function.comp_apply, poly_map]
theorem aeval_expand [Algebra R S] (g : GL n S) (v : μ.idx → R) :
    aeval (glEntries g) (μ.expand v) = (algebraMap R S ∘ v) ⬝ᵥ μ.value g := by
  simp only [expand_apply, smul_eq_C_mul, _root_.map_sum, _root_.map_mul, aeval_C,
    aeval_poly, dotProduct, Function.comp_apply]
theorem exists_expand_full_iff {l : List n} (hl : ∀ i, i ∈ l) (d : ℕ)
    (p : MvPolynomial (Bool × n × n) R) :
    (∃ v, (full l d).expand v = p) ↔ p.totalDegree ≤ d := by
  rw [← LinearMap.mem_range, range_expand, span_full hl, mem_restrictTotalDegree]
end Moment
theorem exists_coeff_polys (n : Type) [DecidableEq n] [Fintype n] (d : ℕ) :
    ∃ (e : TensorExpr) (u : e.idx n → ℤ),
      ∀ (K : Type*) [CommRing K] (p : MvPolynomial (Bool × n × n) K),
        p.totalDegree ≤ d → ∃ v : e.idx n → K,
          ∀ (L : Type*) [CommRing L] [Algebra K L] (g : GL n L),
            aeval (glEntries g) p =
              (algebraMap K L ∘ v) ⬝ᵥ ((e.eval g).val *ᵥ (fun i => (u i : L))) := by
  let l : List n := Finset.univ.toList
  let μ := Moment.full l d
  refine ⟨μ.e, μ.input, ?_⟩
  intro K _ p hp
  have hl : ∀ i, i ∈ l := by simp [l]
  obtain ⟨v, rfl⟩ := (Moment.exists_expand_full_iff hl d p).mpr hp
  refine ⟨v, ?_⟩
  intro L _ _ g
  rw [Moment.aeval_expand, ← (Moment.works_full g l d).input_eq]
universe u v in
theorem exists_coeff_poly {K : Type u} [CommRing K] (p : MvPolynomial (Bool × n × n) K) :
    ∃ (e : TensorExpr) (u v : e.idx n → K),
      ∀ (L : Type v) [CommRing L] [Algebra K L] (g : GL n L),
        aeval (glEntries g) p =
          (algebraMap K L ∘ v) ⬝ᵥ ((e.eval g).val *ᵥ (algebraMap K L ∘ u)) := by
  obtain ⟨e, u, h⟩ := exists_coeff_polys.{u,v} n p.totalDegree
  obtain ⟨w, hw⟩ := h K p le_rfl
  refine ⟨e, fun i => (u i : K), w, ?_⟩
  intro L _ _ g
  rw [hw L g, show algebraMap K L ∘ (fun i => (u i : K)) = (fun i => (u i : L)) from
    funext fun _ => _root_.map_intCast _ _]
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Exponential.Displacement.EquivariantDerivation
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Matrix
variable {ι ν : Type} [Fintype ι]
public def act {R : Type} [CommRing R] (a x : Coord ι ν → R) : Coord ι ν → R :=
  glueCoords (block a * block x)
    (fun j => a (.inr j) * x (.inr j))
theorem act_inl {R : Type} [CommRing R] (a x : Coord ι ν → R) (i j : ι) :
    act a x (.inl (i,j)) = ∑ k, a (.inl (i,k)) * x (.inl (k,j)) := rfl
theorem act_inr {R : Type} [CommRing R] (a x : Coord ι ν → R) (j : ν) :
    act a x (.inr j) = a (.inr j) * x (.inr j) := rfl
theorem act_equivariance {R : Type} [CommRing R] (a x : Coord ι ν → R) (g : Matrix ι ι R) :
    act a (translate x g) = translate (act a x) g := by
  apply coord_ext
  · exact (Matrix.mul_assoc _ _ _).symm
  · exact fun _ => rfl
theorem act_add {R : Type} [CommRing R] (a b x : Coord ι ν → R) :
    act (a+b) x = act a x + act b x := by
  apply coord_ext
  · exact Matrix.add_mul (block a) (block b) (block x)
  · intro j
    exact add_mul _ _ _
theorem act_smul {R : Type} [CommRing R] (t : R) (a x : Coord ι ν → R) :
    act (t • a) x = t • act a x := by
  apply coord_ext
  · exact Matrix.smul_mul t (block a) (block x)
  · intro j
    exact mul_assoc _ _ _
public def actMatrix [DecidableEq ι] [DecidableEq ν] (a : Coord ι ν → ℤ) :
    Matrix (Coord ι ν) (Coord ι ν) ℤ :=
  .of fun
    | .inl (i,j), .inl (k,l) => if j = l then a (.inl (i,k)) else 0
    | .inr j, .inr l => if j = l then a (.inr j) else 0
    | _, _ => 0
theorem actMatrix_mul [Fintype ν] [DecidableEq ι] [DecidableEq ν]
    {R : Type} [CommRing R] (a : Coord ι ν → ℤ) (x : Coord ι ν → R) :
    ((actMatrix a).map (Int.castRingHom R)).mulVec x = act (fun i => ↑(a i)) x := by
  funext i
  rcases i with (⟨i,j⟩ | i)
  · simp [act_inl, actMatrix, mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_prod_type, apply_ite, ite_mul]
  · simp [act_inr, actMatrix, mulVec, dotProduct, Fintype.sum_sum_type,
      apply_ite, ite_mul]
variable (x : Coord ι ν → ℂ)
public def good : AddSubmonoid (Derivation ℚ ℂ ℂ) where
  carrier := {D | ∃ a : Coord ι ν → ℤ, ∀ i, D (x i) = act (fun k => ↑(a k)) x i}
  zero_mem' := by
    refine ⟨0, ?_⟩
    rintro (⟨i,j⟩ | i) <;> simp [act_inl, act_inr]
  add_mem' := by
    rintro D E ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a+b, fun i => ?_⟩
    rw [Derivation.add_apply, ha, hb, ← Pi.add_apply, ← act_add]
    simp only [Pi.add_apply, Int.cast_add, Pi.add_def]
theorem act_zero {R : Type} [CommRing R] (x : Coord ι ν → R) : act 0 x = 0 := by
  funext i
  rcases i with (⟨i,j⟩ | i) <;> simp [act_inl, act_inr]
variable {x}
variable [DecidableEq ι]
theorem act_surj (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    (z : Coord ι ν → ℂ) :
    ∃ a, act a x = z := by
  refine ⟨glueCoords (block z * (hx'.unit⁻¹).val)
    (fun j => z (.inr j) / x (.inr j)), ?_⟩
  apply coord_ext
  · change block z * (hx'.unit⁻¹).val * hx'.unit.val = _
    rw [mul_assoc, Units.inv_mul, mul_one]
  · intro j
    exact div_mul_cancel₀ _ (hx.ne_zero _)
variable [Fintype ν]
open FieldDerivation in
theorem exists_good (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    {t : ℂ} (ht : t ∉ qbar) :
    ∃ D ∈ good x, D t ≠ 0 := by
  classical
  by_contra! h
  have span (a : Coord ι ν → ℂ) :
      ∃ D : Derivation ℚ ℂ ℂ, (∀ i, D (x i) = act a x i) ∧ D t = 0 := by
    induction a using Pi.single_induction with
    | zero => exact ⟨0, by simp [act_zero], rfl⟩
    | add a b ha hb =>
      obtain ⟨D, hD, hDt⟩ := ha
      obtain ⟨E, hE, hEt⟩ := hb
      exact ⟨D + E, by simp [hD, hE, act_add], by simp [hDt, hEt]⟩
    | single i m =>
      let b : Coord ι ν → ℤ := Pi.single i 1
      let c : Coord ι ν → ℂ := fun k => ↑(b k)
      obtain ⟨D, hD⟩ := derivation_of_independent hx (act c x)
      have hz := h D ⟨b, hD⟩
      rw [show Pi.single i m = m • c by
        funext j
        by_cases i = j
        · subst j; simp [c, b]
        · simp [c, b, Ne.symm ‹i ≠ j›]]
      rw [act_smul]
      exact ⟨m • D, by simp [hD], by simp [hz]⟩
  apply ht
  rw [mem_algebraicClosure_iff]
  apply isAlgebraic_iff_deriv_zero.mpr
  intro D
  obtain ⟨a, ha⟩ := act_surj hx hx' (D ∘ x)
  obtain ⟨E, hE, hEt⟩ := span a
  have hgood : D - E ∈ good x := by
    refine ⟨0, fun i => ?_⟩
    rw [Derivation.sub_apply, hE, ha]
    simp
    exact congrFun (act_zero x).symm i
  simpa [hEt] using h _ hgood
theorem exists_good_fin (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    {s : Set ℂ} (hs : s.Finite) (hs' : ∀ t ∈ s, t ∉ qbar) :
    ∃ D ∈ good x, ∀ t ∈ s, D t ≠ 0 := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | @insert t s _ hs ih =>
    obtain ⟨D, hD, hDs⟩ := ih fun z hz => hs' z (.inr hz)
    by_cases h : D t = 0
    · obtain ⟨E, hE, hEt⟩ := exists_good hx hx' (hs' t (.inl rfl))
      obtain ⟨n, hn⟩ :=
        ((hs.image (fun z => -E z / D z)).preimage Nat.cast_injective.injOn).exists_notMem
      refine ⟨n • D + E, add_mem ((good x).nsmul_mem hD n) hE, ?_⟩
      rintro z (rfl | hz)
      · simpa [h] using hEt
      · rw [Derivation.add_apply, Derivation.smul_apply, nsmul_eq_mul]
        intro he
        apply hn
        exact ⟨z, hz, (div_eq_iff (hDs z hz)).mpr (eq_neg_of_add_eq_zero_left he).symm⟩
    · exact ⟨D, hD, Set.forall_mem_insert.mpr ⟨h, hDs⟩⟩
omit [Fintype ν] [DecidableEq ι] in
theorem algEquiv_act (a : Coord ι ν → ℤ) (τ : ℂ ≃ₐ[ℚ] ℂ) :
    τ ∘ act (fun k => ↑(a k)) x = act (fun k => ↑(a k)) (τ ∘ x) := by
  funext k
  rcases k with (⟨i,j⟩ | j) <;> simp [act_inl, act_inr]
omit [Fintype ν] [DecidableEq ι] in
open FieldDerivation in
theorem good_intertwine {D : Derivation ℚ ℂ ℂ} (hD : D ∈ good x)
    {τ : ℂ ≃ₐ[ℚ] ℂ} {g : Matrix ι ι ℂ}
    (hg : ∀ i j, g i j ∈ qbar) (hτ : τ ∘ x = translate x g)
    {t : ℂ} (ht : IsAlgebraic (argField x) t) :
    τ (D t) = D (τ t) := by
  obtain ⟨a, ha⟩ := hD
  apply deriv_intertwine_of_isAlgebraic_adjoin τ ht
  rintro _ ⟨k, rfl⟩
  rw [ha, ← Function.comp_apply (f := τ), ← Function.comp_apply (f := τ),
    algEquiv_act, hτ, act_equivariance]
  have hgd (i j) := deriv_zero_of_isAlgebraic D (mem_algebraicClosure_iff.mp (hg i j))
  rcases k with (⟨i,j⟩ | j)
  · simp only [translate_inl, map_sum, D.leibniz, hgd, mul_zero, zero_add, smul_eq_mul, ha]
    simp [mul_comm]
  · rw [translate_inr, translate_inr, ha]
section
public def SameLine (a b : ℂ) : Prop :=
  ∃ c ∈ qbar, c ≠ 0 ∧ a = c * b
namespace SameLine
theorem refl (a : ℂ) : SameLine a a :=
  ⟨1, one_mem _, one_ne_zero, (one_mul _).symm⟩
variable {a b d : ℂ}
theorem symm (h : SameLine a b) : SameLine b a := by
  obtain ⟨c, hc, hc', rfl⟩ := h
  exact ⟨c⁻¹, inv_mem hc, inv_ne_zero hc', (inv_mul_cancel_left₀ hc' _).symm⟩
theorem trans (h : SameLine a b) (h' : SameLine b d) : SameLine a d := by
  obtain ⟨c, hc, hc', rfl⟩ := h
  obtain ⟨e, he, he', rfl⟩ := h'
  exact ⟨c * e, mul_mem hc he, mul_ne_zero hc' he', (mul_assoc ..).symm⟩
theorem ne (h : SameLine a b) (hb : b ≠ 0) : a ≠ 0 := by
  obtain ⟨c, _, hc, rfl⟩ := h
  exact mul_ne_zero hc hb
theorem div_mem (h : SameLine a b) : a / b ∈ qbar := by
  obtain ⟨c, hc, _, rfl⟩ := h
  by_cases hb : b = 0
  · simp [hb]
  rwa [mul_div_cancel_right₀ _ hb]
theorem of_div_mem (ha : a ≠ 0) (hb : b ≠ 0) (h : a / b ∈ qbar) : SameLine a b :=
  ⟨_, h, div_ne_zero ha hb, (div_mul_cancel₀ _ hb).symm⟩
theorem map (h : SameLine a b)
    {K : Type*} [Field K] [Algebra K ℂ] (τ : ℂ ≃ₐ[K] ℂ) :
    SameLine (τ a) (τ b) := by
  obtain ⟨c, hc, hc', rfl⟩ := h
  refine ⟨τ c, ?_, (map_ne_zero τ).mpr hc', map_mul τ c b⟩
  rw [mem_algebraicClosure_iff] at hc ⊢
  exact hc.algHom (⟨τ.toRingEquiv.toRingHom, RingHom.map_rat_algebraMap _⟩ : ℂ →ₐ[ℚ] ℂ)
theorem of_pow {n : ℕ} (hn : 0 < n) (h : SameLine (a ^ n) (b ^ n)) :
    SameLine a b := by
  by_cases hb : b = 0
  · have ha : a = 0 := by
      by_contra hne
      exact h.symm.ne (pow_ne_zero _ hne) (by rw [hb, zero_pow hn.ne'])
    rw [ha, hb]
    exact refl _
  have ha : a ≠ 0 := fun e => h.ne (pow_ne_zero _ hb) (by rw [e, zero_pow hn.ne'])
  apply of_div_mem ha hb
  rw [mem_algebraicClosure_iff]
  apply IsAlgebraic.of_pow hn
  rw [div_pow]
  exact mem_algebraicClosure_iff.mp h.div_mem
theorem mul {a' b' : ℂ} (h : SameLine a b) (h' : SameLine a' b') :
    SameLine (a * a') (b * b') := by
  obtain ⟨c, hc, hc', rfl⟩ := h
  obtain ⟨e, he, he', rfl⟩ := h'
  exact ⟨c * e, mul_mem hc he, mul_ne_zero hc' he', mul_mul_mul_comm ..⟩
theorem prod {ι : Type*} {s : Finset ι} {f g : ι → ℂ} (h : ∀ i ∈ s, SameLine (f i) (g i)) :
    SameLine (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using refl 1
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem eq_of_add_one (τ : ℂ ≃ₐ[qbar] ℂ) (h : SameLine (τ a) a)
    (h' : SameLine (τ (a+1)) (a+1)) : τ a = a := by
  obtain ⟨c, hc, _, hc'⟩ := h
  obtain ⟨e, he, _, he'⟩ := h'
  rw [map_add, map_one, hc', mul_add, mul_one] at he'
  by_cases hce : c = e
  · subst e
    rw [hc', ← add_left_cancel he', one_mul]
  have ha : a = (e-1) / (c-e) := by
    apply (eq_div_iff (sub_ne_zero.mpr hce)).mpr
    linear_combination he'
  have hqa : a ∈ qbar := ha.symm ▸ qbar.div_mem (sub_mem he (one_mem _)) (sub_mem hc he)
  exact τ.commutes ⟨a, hqa⟩
theorem pow_apply {K : Type*} [Field K] [Algebra K ℂ] {τ : ℂ ≃ₐ[K] ℂ}
    (h : SameLine (τ a) a) (n : ℕ) :
    SameLine ((τ ^ n) a) a := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact refl _
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply]
    exact (ih.map τ).trans h
theorem pow_apply_of_dvd {K : Type*} [Field K] [Algebra K ℂ] {τ : ℂ ≃ₐ[K] ℂ}
    {n m : ℕ} (h : SameLine ((τ ^ n) a) a) (hn : n ∣ m) :
    SameLine ((τ ^ m) a) a := by
  obtain ⟨k, rfl⟩ := hn
  rw [pow_mul]
  exact h.pow_apply _
theorem pow_apply_of_representatives {K : Type*} [Field K] [Algebra K ℂ]
    (τ : ℂ ≃ₐ[K] ℂ) {e : ℕ} (z : Fin e → ℂ)
    (h : ∀ i : ℕ, ∃ j, SameLine ((τ ^ i) a) (z j)) :
    SameLine ((τ ^ e.factorial) a) a := by
  have h' : ∀ i : Fin (e+1), ∃ j, SameLine ((τ ^ i.val) a) (z j) := fun i => h _
  choose f hf using h'
  obtain ⟨i, j, hij, he⟩ : ∃ i j : Fin (e+1), i.val < j.val ∧ f i = f j := by
    obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact ⟨i, j, hlt, he⟩
    · exact ⟨j, i, hlt, he.symm⟩
  have hi := hf i
  rw [he] at hi
  have hji := (hf j).trans hi.symm
  have hpow : τ ^ j.val = τ ^ i.val * τ ^ (j.val - i.val) := by
    rw [← pow_add, Nat.add_sub_of_le hij.le]
  rw [hpow, AlgEquiv.mul_apply] at hji
  have hd := hji.map (τ ^ i.val).symm
  rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at hd
  exact hd.pow_apply_of_dvd (Nat.dvd_factorial (by omega) (by omega))
end SameLine
variable {K : Type*} [Field K] [Algebra K ℂ] {y : ℂ}
theorem finite_orbit (hy : IsAlgebraic K y) :
    (Set.range fun τ : ℂ ≃ₐ[K] ℂ => τ y).Finite := by
  obtain ⟨p, hp, hp'⟩ := hy
  apply (p.rootSet_finite ℂ).subset
  rintro _ ⟨τ, rfl⟩
  rw [Polynomial.mem_rootSet, Polynomial.aeval_algHom_apply, hp', map_zero]
  exact ⟨hp, rfl⟩
theorem enum_orbit (hy : IsAlgebraic K y) :
    ∃ (e : ℕ), 0 < e ∧ ∃ z : Fin e → ℂ, Function.Injective z ∧
        Set.range z = Set.range (fun τ : ℂ ≃ₐ[K] ℂ => τ y) := by
  let s := Set.range (fun τ : ℂ ≃ₐ[K] ℂ => τ y)
  let : Fintype s := (finite_orbit hy).fintype
  have : Nonempty s := ⟨⟨y, 1, rfl⟩⟩
  let r := (Fintype.equivFin s).symm
  exact ⟨_, Fintype.card_pos, Subtype.val ∘ r, Subtype.val_injective.comp r.injective,
    show Set.range (Subtype.val ∘ r) = s by
      rw [Set.range_comp, r.surjective.range_eq, Set.image_univ, Subtype.range_val]⟩
theorem SameLine.transfer {a : ℂ} {n : ℕ} (h : SameLine a (y ^ n)) (hn : 0 < n)
    (τ : ℂ ≃ₐ[K] ℂ) (hτ : SameLine (τ a) a) : SameLine (τ y) y := by
  apply of_pow hn
  rw [← map_pow]
  exact (h.symm.map τ).trans (hτ.trans h)
theorem exists_normalized (hy : IsAlgebraic K y) :
    ∃ a : ℂ, IsAlgebraic K a ∧ (∃ n : ℕ, 0 < n ∧ SameLine a (y ^ n)) ∧
      ∀ τ σ : ℂ ≃ₐ[K] ℂ, SameLine (τ a) (σ a) → τ a = σ a := by
  let r := Set.range (fun τ : ℂ ≃ₐ[K] ℂ => τ y)
  let H : {t ∈ r | SameLine t y}.Finite :=
    (finite_orbit hy).subset (fun _ ht => ht.1)
  let s := H.toFinset
  let a := ∏ t ∈ s, t
  have mem (t : ℂ) : t ∈ s ↔ t ∈ r ∧ SameLine t y := H.mem_toFinset
  have pos : 0 < s.card := Finset.card_pos.mpr
    ⟨y, (mem y).mpr ⟨⟨1, rfl⟩, .refl _⟩⟩
  have line : SameLine a (y ^ s.card) := by
    rw [← Finset.prod_const]
    exact .prod fun t ht => ((mem t).mp ht).2
  refine ⟨a, ?_, ⟨_, pos, line⟩, ?_⟩
  · rw [← mem_algebraicClosure_iff]
    apply prod_mem
    intro t ht
    obtain ⟨τ, rfl⟩ := ((mem t).mp ht).1
    exact mem_algebraicClosure_iff.mpr (hy.algHom τ.toAlgHom)
  · have perm (ρ : ℂ ≃ₐ[K] ℂ) (h : SameLine (ρ y) y) (t : ℂ) (ht : t ∈ s) :
        ρ t ∈ s := by
      obtain ⟨⟨σ, rfl⟩, ht'⟩ := (mem t).mp ht
      exact (mem _).mpr ⟨⟨ρ * σ, rfl⟩, (ht'.map ρ).trans h⟩
    intro τ σ h
    let ρ := σ.symm * τ
    have hρ : SameLine (ρ y) y := line.transfer pos ρ <| by
      have h' := h.map σ.symm
      rw [AlgEquiv.symm_apply_apply] at h'
      exact h'
    have hρ' := hρ.symm.map ρ.symm
    rw [AlgEquiv.symm_apply_apply] at hρ'
    apply σ.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    change ρ a = a
    unfold a
    rw [map_prod]
    exact Finset.prod_bij' (fun t _ => ρ t) (fun t _ => ρ.symm t)
      (perm ρ hρ) (perm ρ.symm hρ')
      (fun _ _ => ρ.symm_apply_apply _) (fun _ _ => ρ.apply_symm_apply _) (fun _ _ => rfl)
public structure Seed (G : Subgroup (GL ι ℂ)) (x : Coord ι ν → ℂ) (y : ℂ) where
  D : Derivation ℚ ℂ ℂ
  L : Matrix (Coord ι ν) (Coord ι ν) ℤ
  D_x : D ∘ x = (L.map (Int.castRingHom ℂ)).mulVec x
  equivariance {R : Type} [CommRing R] (x' : Coord ι ν → R) (g : Matrix ι ι R) :
    (L.map (Int.castRingHom R)).mulVec (translate x' g) =
    translate ((L.map (Int.castRingHom R)).mulVec x') g
  w : ℂ
  w_eq : w = D y / y
  e : ℕ
  pos : 0 < e
  Y : Fin e → ℂ
  W : Fin e → ℂ
  injY : Function.Injective Y
  injW : Function.Injective W
  orbit : Set.range (fun i => (Y i, W i)) =
    Set.range (fun τ : ℂ ≃ₐ[argField x] ℂ => (τ y, τ w))
  moving : ∃ g ∈ G, ∃ σ : ℂ ≃ₐ[qbar] ℂ,
    σ ∘ x = translate x g.val ∧ σ w ∉ Set.range W
end
variable {G : Subgroup (GL ι ℂ)} {y : ℂ}
private theorem exists_good_log (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    {s : Set ℂ} (hs : s.Finite) (hs' : ∀ a ∈ s, a ≠ 0) :
    ∃ D ∈ good x, ∀ a ∈ s, ∀ b ∈ s, D a / a = D b / b → SameLine a b := by
  let rs := Set.image2 (· / ·) s s \ (qbar : Set ℂ)
  have hrs : rs.Finite := (hs.image2 _ hs).sdiff
  obtain ⟨D, hD, hd⟩ := exists_good_fin hx hx' hrs fun _ ht => ht.2
  refine ⟨D, hD, fun a ha b hb h => ?_⟩
  have hz : D (a / b) = 0 := by
    have hcross := (div_eq_div_iff (hs' a ha) (hs' b hb)).mp h
    rw [D.leibniz_div, smul_eq_mul b, mul_comm b, hcross,
      smul_eq_mul a, mul_comm a, sub_self, smul_zero]
  apply SameLine.of_div_mem (hs' a ha) (hs' b hb)
  exact not_not.mp fun hno => hd _ ⟨⟨a, ha, b, hb, rfl⟩, hno⟩ hz
omit [Fintype ν] in
private theorem good_intertwine_orbit {D : Derivation ℚ ℂ ℂ} (hD : D ∈ good x)
    (hy : IsAlgebraic (argField x) y) (τ : ℂ ≃ₐ[argField x] ℂ) :
    τ (D y / y) = D (τ y) / τ y := by
  rw [map_div₀]
  congr 1
  refine good_intertwine hD (τ := τ.restrictScalars ℚ) (g := 1) ?_ ?_ hy
  · intro i j; rw [Matrix.one_apply]; split <;> simp
  · rw [translate_one]
    funext k
    exact τ.commutes ⟨x k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩
private theorem seed_of_line_motion (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    (hy : IsAlgebraic (argField x) y) (hy0 : y ≠ 0)
    (hsep : ∀ τ σ : ℂ ≃ₐ[argField x] ℂ, SameLine (τ y) (σ y) → τ y = σ y)
    (g : GL ι ℂ) (hg : g ∈ G) (hg' : ∀ i j, g i j ∈ qbar)
    (σ : ℂ ≃ₐ[qbar] ℂ) (hσ : σ ∘ x = translate x g.val)
    (hmove : ∀ τ : ℂ ≃ₐ[argField x] ℂ, ¬ SameLine (σ y) (τ y)) :
    Nonempty (Seed G x y) := by
  classical
  let s := insert (σ y) (Set.range fun τ : ℂ ≃ₐ[argField x] ℂ => τ y)
  have hs0 : ∀ a ∈ s, a ≠ 0 := by
    rintro _ (rfl | ⟨τ, rfl⟩) <;> exact (map_ne_zero _).mpr hy0
  obtain ⟨D, hD, hd⟩ := exists_good_log hx hx' ((finite_orbit hy).insert _) hs0
  obtain ⟨e, he, Y, hY, horbit⟩ := enum_orbit hy
  have witness (i) : ∃ τ : ℂ ≃ₐ[argField x] ℂ, τ y = Y i :=
    horbit.subset (Set.mem_range_self i)
  obtain ⟨a, ha⟩ := hD
  have hD : D ∈ good x := ⟨a, ha⟩
  refine ⟨{
    D := D, L := actMatrix a,
    D_x := by rw [actMatrix_mul]; exact funext ha,
    equivariance := by
      intro R _ x' g'
      rw [actMatrix_mul, actMatrix_mul, act_equivariance],
    w := D y / y, w_eq := rfl, e := e, pos := he, Y := Y, W := fun i => D (Y i) / Y i,
    injY := hY, injW := ?_, orbit := ?_, moving := ⟨g, hg, σ, hσ, ?_⟩ }⟩
  · intro i j h
    apply hY
    obtain ⟨τ, ht⟩ := witness i
    obtain ⟨ρ, hr⟩ := witness j
    change D (Y i) / Y i = D (Y j) / Y j at h
    rw [← ht, ← hr] at h ⊢
    exact hsep τ ρ <| hd _ (.inr ⟨τ, rfl⟩) _ (.inr ⟨ρ, rfl⟩) h
  · apply Set.Subset.antisymm
    · rintro _ ⟨i, rfl⟩
      obtain ⟨τ, ht⟩ := witness i
      exact ⟨τ, by dsimp only; rw [good_intertwine_orbit hD hy, ht]⟩
    · rintro _ ⟨τ, rfl⟩
      obtain ⟨i, hi⟩ := show τ y ∈ Set.range Y from horbit.symm ▸ Set.mem_range_self τ
      exact ⟨i, by dsimp only; rw [good_intertwine_orbit hD hy, hi]⟩
  · rintro ⟨i, hi⟩
    obtain ⟨τ, ht⟩ := witness i
    apply hmove τ
    apply hd _ (.inl rfl) _ (.inr ⟨τ, rfl⟩)
    have hint : σ (D y) = D (σ y) :=
      good_intertwine hD (τ := σ.restrictScalars ℚ) hg' hσ hy
    dsimp only at hi ⊢
    rw [ht, hi, map_div₀, hint]
omit [Fintype ν] in
theorem pow_translate
    {g : GL ι ℂ} (hg : ∀ i j, g i j ∈ qbar)
    {σ : ℂ ≃ₐ[qbar] ℂ} (hσ : σ ∘ x = translate x g.val)
    (k : ℕ) :
    (σ ^ k) ∘ x = translate x (g ^ k).val ∧ ∀ i j, (g ^ k) i j ∈ qbar := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Units.val_one, translate_one]
    refine ⟨rfl, fun i j => ?_⟩
    change (1 : Matrix ι ι ℂ) i j ∈ qbar
    rw [Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Units.val_mul, translate_mul]
    constructor
    · change (σ ^ k) ∘ σ ∘ x = _
      have hm : g.val.map (σ ^ k) = g.val :=
        Matrix.ext fun i j => (σ ^ k).commutes ⟨_, hg i j⟩
      rw [hσ, map_translate, ih.1, hm]
    · intro i j
      exact sum_mem fun a _ => mul_mem (ih.2 i a) (hg a j)
section
theorem period_of_no_seed (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    (hy : IsAlgebraic (argField x) y)
    (h : ∀ (m : ℕ), 0 < m → ∀ a : ℂ, a ≠ 0 → SameLine a (y ^ m) → Seed G x a → False) :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : GL ι ℂ), g ∈ G → (∀ i j, g i j ∈ qbar) →
      ∀ σ : ℂ ≃ₐ[qbar] ℂ, σ ∘ x = translate x g.val → SameLine ((σ ^ n) y) y := by
  by_cases hy0 : y = 0
  · subst y
    refine ⟨1, by decide, fun _ _ _ _ _ => ?_⟩
    rw [map_zero]
    exact .refl _
  obtain ⟨a, ha, ⟨m, hm, hm'⟩, hsep⟩ := exists_normalized hy
  have ha0 := hm'.ne (pow_ne_zero _ hy0)
  obtain ⟨e, _, Y, _, hY⟩ := enum_orbit ha
  refine ⟨e.factorial, Nat.factorial_pos _, fun g hg hg' σ hσ => ?_⟩
  apply hm'.transfer hm
  apply SameLine.pow_apply_of_representatives σ Y
  intro k
  obtain ⟨hσk, hgk⟩ := pow_translate hg' hσ k
  by_contra! hk
  have hs : Nonempty (Seed G x a) := by
    apply seed_of_line_motion hx hx' ha ha0 hsep (g ^ k) (G.pow_mem hg k) hgk (σ ^ k) hσk
    intro τ
    obtain ⟨i, hi⟩ := show τ a ∈ Set.range Y from hY.symm ▸ Set.mem_range_self τ
    rw [← hi]
    exact hk i
  exact h m hm a ha0 hm' hs.some
end
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end

-- Exponential.Displacement.Interpolation
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Matrix Function
section confluent
open Polynomial
variable {e : ℕ}
private theorem double_root_vanish {p : ℂ[X]} {y : Fin e → ℂ}
    (inj : Injective y) (deg : p.degree < (↑(2 * e : ℕ) : WithBot ℕ))
    (root : ∀ i, p.IsRoot (y i) ∧ (derivative p).IsRoot (y i)) :
    p = 0 := by
  classical
  by_contra hp
  have hd : p.roots.card < 2 * e := WithBot.coe_lt_coe.mp ((card_roots hp).trans_lt deg)
  let s := Finset.univ.map (⟨y, inj⟩ : Fin e ↪ ℂ)
  apply hd.not_ge
  calc
    _ = ∑ _x ∈ s, 2 := by simp [s, Nat.mul_comm]
    _ ≤ ∑ x ∈ s, p.roots.count x := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
      rw [count_roots]
      exact (one_lt_rootMultiplicity_iff_isRoot hp).mpr (root i)
    _ ≤ ∑ x ∈ s ∪ p.roots.toFinset, p.roots.count x :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = _ := Multiset.sum_count_eq_card (fun _ h =>
      Finset.subset_union_right (Multiset.mem_toFinset.mpr h))
private theorem confluent_vanish {v : Fin (2 * e) → ℂ} {y : Fin e → ℂ}
    (inj : Injective y) (ne : ∀ i, y i ≠ 0)
    (h : ∀ i, ∑ a, v a * y i ^ a.val = 0)
    (h' : ∀ i, ∑ a, v a * (-(a.val : ℂ)) * y i ^ a.val = 0) :
    v = 0 := by
  let p := ∑ a, monomial a.val (v a)
  have hp : p = 0 := by
    apply double_root_vanish inj
    · simpa only [C_mul_X_pow_eq_monomial] using degree_sum_fin_lt v
    intro i
    unfold p Polynomial.IsRoot
    simp only [eval_finsetSum, map_sum, derivative_monomial, eval_monomial]
    refine ⟨h i, ?_⟩
    apply mul_right_cancel₀ (neg_ne_zero.mpr (ne i))
    rw [zero_mul, Finset.sum_mul, ← h' i]
    apply Finset.sum_congr rfl
    intro a _
    cases a.val with
    | zero => simp
    | succ n => simp only [Nat.succ_sub_one, pow_succ, mul_assoc, mul_neg, neg_mul]
  funext i
  have hc := congrArg (fun q => Polynomial.coeff q i.val) hp
  simpa [p, finsetSum_coeff, coeff_monomial, Fin.val_inj] using hc
private theorem frame_bijective
    {i₀ : Fin e} {c v : Matrix (Fin e) (Fin e) ℂ} {y : Fin e → ℂ}
    (inj : Injective y) (ne : ∀ i, y i ≠ 0) (hv : ∀ i, v i i₀ = 1)
    (hc : SemiconjBy v c (diagonal y)) :
    Bijective (bFrame i₀ c).mulVec := by
  suffices h : Injective (bFrame i₀ c).mulVecLin by
    refine ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp h⟩
    simp [two_mul]
  rw [injective_iff_map_eq_zero]
  intro u hu
  have eigen (i k) : y i ^ k = ∑ j, v i j * (c ^ k) j i₀ := by
    rw [← Matrix.mul_apply, (hc.pow_right k).eq, diagonal_pow, diagonal_mul, hv,
      mul_one, Pi.pow_apply]
  have reduce (z : Fin (2 * e) → ℂ)
      (hz : ∀ j, ∑ a, z a * (c ^ a.val) j i₀ = 0) (i) :
      ∑ a, z a * y i ^ a.val = 0 := by
    simp_rw [eigen, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    simp_rw [mul_left_comm _ (v i j), ← Finset.mul_sum, hz, mul_zero]
  apply confluent_vanish inj ne (reduce u ?_) (reduce _ ?_)
  · intro j
    convert! congrFun hu (.inl j) using 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro j
    convert! congrFun hu (.inr j) using 1
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc ..).trans (mul_comm ..)
end confluent
open MvPolynomial
section denominators
section
variable {R E κ : Type*} [CommRing R] [Field E] [Finite κ]
theorem clear_of_closure (f : R →+* E) {z : κ → E}
    (hz : ∀ i, z i ∈ Subfield.closure (Set.range f)) :
    ∃ d, f d ≠ 0 ∧ ∃ c : κ → R, ∀ i, f d * z i = f (c i) := by
  classical
  let := Fintype.ofFinite κ
  have hle : Subring.closure (Set.range f) ≤ f.range :=
    Subring.closure_le.mpr Set.Subset.rfl
  have one (i : κ) : ∃ d, f d ≠ 0 ∧ ∃ c, f d * z i = f c := by
    obtain ⟨x, hx, y, hy, he⟩ := Subfield.mem_closure_iff.mp (hz i)
    obtain ⟨c, rfl⟩ := hle hx
    obtain ⟨d, rfl⟩ := hle hy
    by_cases hd : f d = 0
    · exact ⟨1, by simp, 0, by simp [← he, hd]⟩
    exact ⟨d, hd, c, by rw [← he, mul_div_cancel₀ _ hd]⟩
  choose d hd c hc using one
  refine ⟨∏ i, d i, ?_, fun i => (∏ j ∈ Finset.univ.erase i, d j) * c i, fun i => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, map_mul, mul_assoc, hc]
variable {ν : Type*}
private theorem clear_of_adjoin_aux {K : Type*} [Field K] [Algebra K E] [Algebra R E]
    {x : ν → E} {z : κ → E}
    (hz : ∀ i, z i ∈ IntermediateField.adjoin K (Set.range x))
    (hk : ∀ S : Subfield E, (∀ a : R, algebraMap R E a ∈ S) →
      ∀ a, algebraMap K E a ∈ S) :
    ∃ d : MvPolynomial ν R, aeval x d ≠ 0 ∧
      ∃ c : κ → MvPolynomial ν R, ∀ i, aeval x d * z i = aeval x (c i) := by
  let f := aeval (R := R) x
  let S := Subfield.closure (Set.range f)
  have hR (a) : algebraMap R E a ∈ S :=
    Subfield.subset_closure ⟨_, f.commutes a⟩
  have le : IntermediateField.adjoin K (Set.range x) ≤ S.toIntermediateField (hk S hR) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact Subfield.subset_closure ⟨X i, aeval_X x i⟩
  exact clear_of_closure f.toRingHom (z := z) fun i => le (hz i)
theorem clear_of_adjoin {K : Type*} [Field K] [Algebra K E]
    {x : ν → E} {z : κ → E}
    (hz : ∀ i, z i ∈ IntermediateField.adjoin K (Set.range x)) :
    ∃ d : MvPolynomial ν K, aeval x d ≠ 0 ∧
      ∃ c : κ → MvPolynomial ν K, ∀ i, aeval x d * z i = aeval x (c i) :=
  clear_of_adjoin_aux hz (fun _ => id)
theorem clear_of_rat_adjoin [CharZero E]
    {x : ν → E} {z : κ → E}
    (hz : ∀ i, z i ∈ IntermediateField.adjoin ℚ (Set.range x)) :
    ∃ d : MvPolynomial ν ℤ, aeval x d ≠ 0 ∧
      ∃ c : κ → MvPolynomial ν ℤ, ∀ i, aeval x d * z i = aeval x (c i) :=
  clear_of_adjoin_aux hz (fun S _ a => SubfieldClass.ratCast_mem S a)
end
end denominators
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
  {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
namespace Seed
variable (s : Seed G x y)
private theorem to_auto (i : Fin s.e) :
    ∃ τ : ℂ ≃ₐ[(argField x)] ℂ, τ y = s.Y i ∧ τ s.w = s.W i := by
  simpa only [Set.mem_range, Prod.mk.injEq] using s.orbit.subset (Set.mem_range_self i)
private theorem from_auto (τ : ℂ ≃ₐ[(argField x)] ℂ) :
    ∃ i, s.Y i = τ y ∧ s.W i = τ s.w := by
  simpa only [Set.mem_range, Prod.mk.injEq] using s.orbit.symm.subset (Set.mem_range_self τ)
private theorem base : ∃ i, s.Y i = y ∧ s.W i = s.w := s.from_auto 1
private theorem vdet : (vandermonde s.W).det ≠ 0 :=
  det_vandermonde_ne_zero_iff.mpr s.injW
private theorem vunit : IsUnit (vandermonde s.W) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr s.vdet)
private theorem linearIndependent :
    LinearIndependent (argField x) (fun i : Fin s.e => s.w ^ i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  suffices h : (fun j => (g j : ℂ)) = 0 from Subtype.ext (congrFun h i)
  apply mulVec_injective_iff_isUnit.mpr s.vunit
  rw [mulVec_zero]
  ext k
  change ∑ j, s.W k ^ j.val * (g j : ℂ) = 0
  obtain ⟨τ, -, hk⟩ := s.to_auto k
  have h := congrArg τ hg
  simp only [map_sum, map_mul, AlgEquiv.commutes, map_pow, map_zero, hk, Algebra.smul_def] at h
  rw [← h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
private theorem interpolate
    (f : ℂ → ℂ → ℂ) (hf : ∀ a b, ∀ τ : ℂ ≃ₐ[(argField x)] ℂ, τ (f a b) = f (τ a) (τ b)) :
    ∃ v : Fin s.e → ℂ, (∀ i, v i ∈ (argField x)) ∧
      ∀ k, f (s.Y k) (s.W k) = ∑ i, v i * s.W k ^ i.val := by
  obtain ⟨v, hv⟩ := mulVec_surjective_iff_isUnit.mpr s.vunit (fun k => f (s.Y k) (s.W k))
  have hv' (k) : ∑ i, s.W k ^ i.val * v i = f (s.Y k) (s.W k) := congrFun hv k
  refine ⟨v, ?_, fun k => by rw [← hv']; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _⟩
  intro i
  apply (Fields.fixed_iff_mem (argField x) _).mp
  intro τ
  suffices τ ∘ v = v from congrFun this i
  apply mulVec_injective_iff_isUnit.mpr s.vunit
  rw [hv]
  funext k
  obtain ⟨σ, hy, hw⟩ := s.to_auto k
  obtain ⟨j, hy', hw'⟩ := s.from_auto (τ.symm * σ)
  have h := congrArg τ (hv' j)
  simp only [map_sum, map_mul, map_pow, hf, hy', hw', AlgEquiv.mul_apply,
    AlgEquiv.apply_symm_apply, hy, hw] at h
  exact h
private theorem interpolate_clear {κ : Type} [Finite κ]
    (f : κ → ℂ → ℂ → ℂ)
    (hf : ∀ j a b, ∀ τ : ℂ ≃ₐ[(argField x)] ℂ, τ (f j a b) = f j (τ a) (τ b)) :
    ∃ d : MvPolynomial (Coord ι ν) ℤ, aeval x d ≠ 0 ∧
      ∃ u : κ → Fin s.e → MvPolynomial (Coord ι ν) ℤ,
      ∀ j k, aeval x d * f j (s.Y k) (s.W k) =
        ∑ i, aeval x (u j i) * s.W k ^ i.val := by
  choose v hv hv' using fun j => s.interpolate (f j) (hf j)
  obtain ⟨d, hd, u, hu⟩ := clear_of_rat_adjoin (z := uncurry v)
    (x := x) (fun ji => hv ji.1 ji.2)
  refine ⟨d, hd, curry u, fun j k => ?_⟩
  rw [hv', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [curry_apply, ← hu, mul_assoc]
  rfl
private theorem no_extra {d : ℂ} {u : Fin s.e → ℂ}
    (hd : d ≠ 0)
    (hu : ∀ k, d * s.W k ^ s.e = ∑ i, u i * s.W k ^ i.val)
    {w : ℂ} (nw : w ∉ Set.range s.W) :
    d * w ^ s.e ≠ ∑ i, u i * w ^ i.val := by
  intro hw
  have inj := Fin.snoc_injective_iff.mpr ⟨s.injW, nw⟩
  have eq : (Fin.snoc u (-d) : Fin _ → ℂ) = 0 := by
    apply eq_zero_of_forall_index_sum_mul_pow_eq_zero inj
    intro j
    rw [Fin.sum_univ_castSucc]
    induction j using Fin.lastCases <;> simp [← hu, ← hw]
  exact hd (by simpa using congrFun eq (Fin.last _))
variable {d : MvPolynomial (Coord ι ν) ℤ}
private theorem moves
    {u : Fin s.e → MvPolynomial (Coord ι ν) ℤ}
    (hd : aeval x d ≠ 0)
    (hu : ∀ k, aeval x d * s.W k ^ s.e = ∑ i, aeval x (u i) * s.W k ^ i.val) :
    ∃ i, ∃ g ∈ G,
      aeval x (u i) * aeval (translate x g.val) d ≠
      aeval (translate x g.val) (u i) * aeval x d := by
  obtain ⟨g, hg, σ, hσ, nw⟩ := s.moving
  by_contra! h
  have hmap (p : MvPolynomial (Coord ι ν) ℤ) :
      aeval (translate x g.val) p = σ (aeval x p) := by
    rw [← hσ]
    exact (DFunLike.congr_fun (comp_aeval x (σ.restrictScalars ℤ).toAlgHom) p).symm
  apply s.no_extra (u := fun i => aeval x (u i)) hd hu nw
  obtain ⟨k, -, hk⟩ := s.base
  have eq := congrArg σ (hu k)
  simp only [hk, map_mul, map_pow, map_sum] at eq
  apply mul_left_cancel₀ ((map_ne_zero σ).mpr hd)
  rw [mul_left_comm, eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := h i g hg
  simp only [hmap] at hi
  rw [← mul_assoc, ← mul_assoc, mul_comm (aeval x d), ← hi,
    mul_comm (aeval x (u i))]
private theorem det_frame (hy : y ≠ 0)
    {c : Matrix (Fin s.e) (Fin s.e) (MvPolynomial (Coord ι ν) ℤ)}
    (hd : aeval x d ≠ 0)
    (hc : ∀ k j, aeval x d * s.Y k * s.W k ^ j.val =
      ∑ i, aeval x (c i j) * s.W k ^ i.val) :
    c.det ≠ 0 ∧ Bijective (bFrame ⟨0, s.pos⟩ (c.map (aeval x))).mulVec := by
  let f := fun k => aeval x d * s.Y k
  have ne (k) : f k ≠ 0 := by
    obtain ⟨τ, hk, -⟩ := s.to_auto k
    unfold f
    rw [← hk]
    exact mul_ne_zero hd ((map_ne_zero τ).mpr hy)
  have h : vandermonde s.W * c.map (aeval x) = diagonal f * vandermonde s.W := by
    ext k j
    rw [diagonal_mul, vandermonde_apply]
    unfold f
    rw [hc, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  constructor
  · have hdet := congrArg det h
    have hmap : aeval x c.det = (c.map (aeval x)).det := (aeval x).map_det c
    intro hz
    rw [det_mul, det_mul, ← hmap, hz, map_zero, mul_zero, det_diagonal] at hdet
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ne i) s.vdet hdet.symm
  · refine frame_bijective ?_ ne ?_ h
    · exact fun _ _ e => s.injY (mul_left_cancel₀ hd e)
    · exact fun _ => pow_zero _
include s in
theorem witness (hx : AlgebraicIndependent ℚ x) (hy : y ≠ 0) :
    Nonempty (Witness G x y) := by
  let f (j : Option (Fin s.e)) (y w : ℂ) : ℂ :=
    j.elim (w ^ s.e) fun i => y * w ^ i.val
  obtain ⟨d, hd, u, hu⟩ := s.interpolate_clear f (by
    rintro (_|i) a b τ <;> simp [f])
  let c := Matrix.of fun i j => u (some j) i
  have hc (k j) : aeval x d * s.Y k * s.W k ^ j.val =
      ∑ i, aeval x (c i j) * s.W k ^ i.val := by
    rw [mul_assoc]
    exact hu (some j) k
  obtain ⟨det_ne, frame⟩ := s.det_frame (c := c) hy hd hc
  obtain ⟨k, hyk, hwk⟩ := s.base
  exact ⟨{
    D := s.D
    L := s.L
    w := s.w
    e := s.e
    d := d
    u := u none
    c := c
    indep := hx
    y_ne := hy
    D_x := s.D_x
    equivariance := s.equivariance
    w_eq := s.w_eq
    e_pos := s.pos
    d_ne := hd
    linearIndependent := s.linearIndependent
    w_pow := by rw [← hwk]; exact hu none k
    y_mul := by
      intro j
      have h := hc k j
      rw [hyk, hwk] at h
      exact h
    moves := s.moves hd (hu none)
    det_ne := det_ne
    frame := frame
  }⟩
end Seed
section
open Groups IntermediateField
variable {K : IntermediateField ℚ ℂ}
theorem ai_qbar_iff {I : Type} {a : I → ℂ} :
    AlgebraicIndependent qbar a ↔ AlgebraicIndependent ℚ a := by
  rw [qbar, ← acl_bot, ai_acl_iff, ai_bot]
theorem translate_indep (hx : AlgebraicIndependent K x)
    {g : GL ι ℂ} (hg : ∀ i j, g i j ∈ K) :
    AlgebraicIndependent K (translate x g.val) := by
  let z := translate x g.val
  let L := K.adjoinSet (Set.range z)
  have hK : K ≤ L := le_adjoinSet ..
  have hz (c) : z c ∈ L := subset_adjoinSet _ _ (Set.mem_range_self c)
  have hg' : ∀ i j, (g⁻¹) i j ∈ K := by
    rwa [← matrixField_le_iff, matrixField_inv, matrixField_le_iff]
  have he : translate z (g⁻¹).val = x := by
    rw [show z = translate x g.val from rfl, ← translate_mul, Units.mul_inv, translate_one]
  apply hx.replace_finite
  intro c
  suffices h : x c ∈ L from mem_acl.mp (le_acl _ h)
  rw [← he]
  rcases c with (⟨i,j⟩|c)
  · rw [translate_inl]
    exact sum_mem fun _ _ => mul_mem (hz _) (hK (hg' _ _))
  · exact hz (.inr c)
theorem exists_translate_auto (hx : AlgebraicIndependent K x)
    {g : GL ι ℂ} (hg : ∀ i j, g i j ∈ K) :
    ∃ σ : ℂ ≃ₐ[K] ℂ, σ ∘ x = translate x g.val := by
  obtain ⟨σ, hσ⟩ := Fields.exists_auto_ai hx (translate_indep hx hg)
  exact ⟨σ, funext hσ⟩
theorem lift_of_no_witness (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    {s : Set ℂ} (hs : s.Finite) (hs' : ∀ y ∈ s, IsAlgebraic (argField x) y)
    (h : ∀ y ∈ s, ∀ (m : ℕ), 0 < m → ∀ a, SameLine a (y ^ m) → Witness G x a → False) :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : GL ι ℂ), g ∈ G → (∀ i j, g i j ∈ qbar) →
      ∃ σ : ℂ ≃ₐ[qbar] ℂ, σ ∘ x = translate x (g ^ n).val ∧
        ∀ y ∈ s, SameLine (σ y) y := by
  let := hs.fintype
  choose n hn hp using fun y : s =>
    period_of_no_seed (G := G) hx hx' (hs' y y.prop) (fun m hm a ha hl seed =>
      h y y.prop m hm a hl (seed.witness hx ha).some)
  refine ⟨∏ y, n y, Finset.prod_pos fun i _ => hn i, fun g hg hg' => ?_⟩
  obtain ⟨σ, hσ⟩ := exists_translate_auto (ai_qbar_iff.mpr hx) hg'
  refine ⟨_, (pow_translate hg' hσ _).1, fun y hy => ?_⟩
  exact (hp ⟨y,hy⟩ g hg hg' σ hσ).pow_apply_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
open Cardinal
theorem countable_field_adjoin (F : Type) [Field F] [Countable F] [Algebra F ℂ]
    {s : Set ℂ} (hs : s.Countable) :
    Countable (adjoin F s) :=
  mk_le_aleph0_iff.mp ((cardinalMk_adjoin_le F s).trans
    (sup_le (sup_le mk_le_aleph0 hs.le_aleph0) le_rfl))
theorem exists_indep_in (F : Type) [Field F] [Countable F] [Algebra F ℂ]
    (I : Type) [Countable I] {s : Set ℂ} (hs : ¬ s.Countable) :
    ∃ a : I → ℂ, (∀ i, a i ∈ s) ∧ AlgebraicIndependent F a := by
  obtain ⟨t, sub, ind, span⟩ := exists_basis_subset F s
  have ht : ¬ t.Countable := by
    intro ht
    have := countable_field_adjoin F ht
    exact hs ((Algebraic.countable (adjoin F t) ℂ).mono fun z hz => mem_acl.mp (span hz))
  have lt : ℵ₀ < #t := by
    rwa [← not_le, mk_le_aleph0_iff, Set.countable_coe_iff]
  obtain ⟨e⟩ : Nonempty (I ↪ t) := show #I ≤ #t from mk_le_aleph0.trans lt.le
  exact ⟨_, fun i => sub (e i).prop, ind.comp e e.injective⟩
theorem isUnit_of_indep {F : Type*} [Field F] [Algebra F ℂ] {a : Matrix ι ι ℂ}
    (ha : AlgebraicIndependent F (fun ij : ι × ι => a ij.1 ij.2)) :
    IsUnit a := by
  let m : Matrix ι ι (MvPolynomial (ι × ι) F) := .of (fun i j => X (i,j))
  have eval (b : Matrix ι ι ℂ) :
      aeval (fun ij : ι × ι => b ij.1 ij.2) m.det = b.det := by
    rw [AlgHom.map_det]
    congr 1
    exact Matrix.ext fun i j => aeval_X _ (i,j)
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h
  have hm : m.det = 0 := ha (by rw [eval, h, map_zero])
  simpa [hm] using eval 1
private abbrev entries (p : GL ι ℂ) (ij : ι × ι) : ℂ := p ij.1 ij.2
private theorem exists_pad (p : GL ι ℂ) {s : Set ℂ} (hs : ¬ s.Countable) :
    ∃ M : GL ι ℂ, (∀ i j, M i j ∈ s) ∧ AlgebraicIndependent ℚ (entries (M*p)) := by
  have : Countable (matrixField ℚ p) :=
    countable_field_adjoin ℚ (Set.countable_range _)
  obtain ⟨a, mem, ha⟩ := exists_indep_in (matrixField ℚ p) (Coord ι Empty) hs
  have u : IsUnit (block a) := isUnit_of_indep (ha.comp Sum.inl Sum.inl_injective)
  refine ⟨u.unit, fun i j => mem (.inl (i,j)), ?_⟩
  exact ai_bot.mp (((translate_indep ha (matrixField_mem ℚ p)).comp
    Sum.inl Sum.inl_injective).mono_base bot_le)
private theorem finite_basis_for
    (K : IntermediateField ℚ ℂ) (S : Set ℂ) {s : Set ℂ}
    (fin : s.Finite) (span : s ⊆ (K.adjoinSet S).acl) :
    ∃ t ⊆ S, t.Finite ∧ AlgebraicIndependent K ((↑) : t → ℂ) ∧
      s ⊆ (K.adjoinSet t).acl := by
  obtain ⟨b, sub, ind, basis⟩ := K.exists_basis_subset' S
  have e : (K.adjoinSet S).acl ≤ (K.adjoinSet b).acl :=
    acl_le_acl.mpr (adjoinSet_le_iff.mpr
      ⟨(le_adjoinSet _ _).trans (le_acl _), basis⟩)
  have h (z) (hz : z ∈ s) : z ∈ (K.adjoinSet (Set.range ((↑) : b → ℂ))).acl := by
    rw [Subtype.range_coe]
    exact e (span hz)
  choose f hf using fun z : s => mem_acl_adjoinSet_range.mp (h z z.prop)
  let t := ⋃ z, Subtype.val '' (f z : Set b)
  have ht : t ⊆ b := by
    apply Set.iUnion_subset
    rintro z _ ⟨a, -, rfl⟩
    exact a.prop
  have := fin.to_subtype
  refine ⟨t, ht.trans sub, Set.finite_iUnion (fun z => (f z).finite_toSet.image _),
    ind.mono ht, fun z hz => ?_⟩
  let i : s := ⟨z,hz⟩
  have sub' : Subtype.val '' (f i : Set b) ⊆ t :=
    Set.subset_iUnion (fun j => Subtype.val '' (f j : Set b)) i
  exact acl_mono (adjoinSet_mono (K := K) le_rfl sub') (hf i)
variable {S : IntermediateField qbar ℂ} {M p : GL ι ℂ} {s : Set ℂ}
private theorem field_le_padded (hm : ∀ i j, M i j ∈ S) :
    (S ⊔ matrixField qbar p).restrictScalars ℚ ≤
      (matrixField ℚ (M*p)).adjoinSet S := by
  rw [← restrictScalars_sup, sup_le_iff]
  refine ⟨fun _ h => subset_adjoinSet _ _ h, ?_⟩
  have hp : matrixField ℚ p ≤ (matrixField ℚ (M*p)).adjoinSet S := by
    nth_rw 1 [← inv_mul_cancel_left M p]
    refine matrixField_mul_le ?_ (le_adjoinSet _ _)
    rw [matrixField_inv]
    exact matrixField_le_iff.mpr fun i j => subset_adjoinSet _ _ (hm i j)
  refine (restrictScalars_adjoin ℚ qbar (Set.range (entries p))).le.trans (adjoin_le_iff.mpr ?_)
  exact Set.union_subset (fun a ha => subset_adjoinSet _ _ (S.algebraMap_mem ⟨a,ha⟩))
    (adjoin_le_iff.mp hp)
private theorem lift_indep_block {s : Set ℂ} (ind : AlgebraicIndependent ℚ (entries p))
    (fin : s.Finite) (alg : s ⊆ ((matrixField ℚ p).adjoinSet S).acl)
    (h : ∀ {ν : Type} [Fintype ν] (z : ν → ℂ), (∀ i, z i ∈ S) →
      ∀ y ∈ s, ∀ (m : ℕ), 0 < m → ∀ a, SameLine a (y ^ m) →
      Witness G (glueCoords p.val z) a → False) :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : GL ι ℂ), g ∈ G → (∀ i j, g i j ∈ qbar) →
      ∃ σ : ℂ ≃ₐ[qbar] ℂ, GeneralLinearGroup.map σ.toAlgHom.toRingHom p = p * g ^ n ∧
        ∀ y ∈ s, SameLine (σ y) y := by
  obtain ⟨t, sub, ft, it, span⟩ := finite_basis_for (matrixField ℚ p) S fin alg
  let := ft.fintype
  let z : t → ℂ := Subtype.val
  let x := glueCoords p.val z
  have ix : AlgebraicIndependent ℚ x :=
    ai_sum_iff.mpr ⟨ind, it⟩
  have le : (matrixField ℚ p).adjoinSet t ≤ argField x := by
    rw [adjoinSet_le_iff, matrixField_le_iff]
    exact ⟨fun i j => subset_adjoin _ _ ⟨Sum.inl (i,j), rfl⟩,
      fun a ha => subset_adjoin _ _ ⟨Sum.inr ⟨a,ha⟩, rfl⟩⟩
  obtain ⟨n, hn, lift⟩ := lift_of_no_witness (G := G) ix p.isUnit fin
    (fun _ hy => mem_acl.mp (acl_mono le (span hy))) (h z fun i => sub i.prop)
  refine ⟨n, hn, fun g hg hg' => ?_⟩
  obtain ⟨σ, hσ, lines⟩ := lift g hg hg'
  exact ⟨σ, Units.ext (congrArg block hσ), lines⟩
theorem lift_matrix_of_no_witness
    (hS : ¬ (S : Set ℂ).Countable)
    (hy : IsAlgebraic ↥(S ⊔ matrixField qbar p) y)
    (h : ∀ M : GL ι ℂ, (∀ i j, M i j ∈ S) →
      ∀ {ν : Type} [Fintype ν] (z : ν → ℂ), (∀ i, z i ∈ S) →
      ∀ c ∈ S, ∀ m : ℕ, Witness G (glueCoords (M*p).val z) (c * y ^ m) → False)
    (fin : s.Finite) (small : s ⊆ S) :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : GL ι ℂ), g ∈ G → (∀ i j, g i j ∈ qbar) →
      ∃ σ : ℂ ≃ₐ[qbar] ℂ, GeneralLinearGroup.map σ.toAlgHom.toRingHom p = p * g ^ n ∧
        SameLine (σ y) y ∧ ∀ a ∈ s, σ a = a := by
  obtain ⟨M, hm, ind⟩ := exists_pad p hS
  let t := s ∪ Set.range (entries M)
  let u := t ∪ (· + 1) '' t
  have ft := fin.union (Set.finite_range (entries M))
  have fu : (insert y u).Finite := (ft.union (ft.image _)).insert _
  have st : t ⊆ S := Set.union_subset small (Set.range_subset_iff.mpr fun i => hm i.1 i.2)
  have su : u ⊆ S := Set.union_subset st (Set.image_subset_iff.mpr
    fun _ ha => add_mem (st ha) (one_mem _))
  have alg : insert y u ⊆ ((matrixField ℚ (M*p)).adjoinSet S).acl := by
    rintro _ (rfl|ha)
    · exact acl_mono (field_le_padded hm) (mem_acl.mpr hy)
    · exact le_acl _ (subset_adjoinSet _ _ (su ha))
  obtain ⟨n, hn, lift⟩ := lift_indep_block (G := G) ind fu alg (by
    intro ν _ z hz b hb m _ a ha
    obtain ⟨c, hc, -, rfl⟩ := ha
    have cs : c ∈ S := S.algebraMap_mem ⟨c,hc⟩
    rcases hb with (rfl|hb)
    · exact h M hm z hz c cs m
    · simpa only [pow_zero, mul_one] using
        h M hm z hz _ (mul_mem cs (pow_mem (su hb) m)) 0)
  refine ⟨n, hn, fun g hg hg' => ?_⟩
  obtain ⟨σ, hp, lines⟩ := lift g hg hg'
  have fixed (a) (ha : a ∈ t) : σ a = a :=
    SameLine.eq_of_add_one σ (lines _ (.inr (.inl ha)))
      (lines _ (.inr (.inr ⟨_,ha,rfl⟩)))
  refine ⟨σ, ?_, lines _ (.inl rfl), fun a ha => fixed a (.inl ha)⟩
  have hM : GeneralLinearGroup.map σ.toAlgHom.toRingHom M = M :=
    Units.ext (Matrix.ext fun i j => fixed (M i j) (.inr ⟨(i,j), rfl⟩))
  rwa [map_mul, hM, mul_assoc, mul_right_inj] at hp
end
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end

-- Groups.Group.Coordinates
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix MvPolynomial
variable {n : Type} [DecidableEq n] [Fintype n]
theorem regular_glEntries : Regular (glEntries (R := ℂ) (n := n)) := by
  apply regular_pi
  rintro ⟨(_|_), i, j⟩
  · change Regular (fun x : GL n ℂ => x.val i j)
    exact (regular_apply j).comp ((regular_apply i).comp (regular_units_val (Y := Matrix n n ℂ)))
  · change Regular (fun x : GL n ℂ => (x⁻¹).val i j)
    exact (regular_apply j).comp ((regular_apply i).comp (regular_units_inv (Y := Matrix n n ℂ)))
theorem zInducing_glEntries : ZInducing (glEntries (R := ℂ) (n := n)) := by
  let read (x : Bool × n × n → ℂ) (b : Bool) := Matrix.of fun i j => x (b,i,j)
  have hr (b : Bool) : Regular (fun x => read x b) := by
    unfold read
    exact regular_pi fun i => regular_pi fun j => regular_apply (b, i, j)
  exact zInducing_units.of_factors regular_glEntries ((hr false).prodMk (hr true)) (fun _ => rfl)
theorem twist_glEntries (σ : GalC) (x : GL n ℂ) :
    twist σ (glEntries x) = glEntries (twist σ x) := by
  rw [twist_gl_eq_map, glEntries_map]
  rfl
theorem equivariantOver_glEntries {K : Type} [Field K] [Algebra K ℂ] :
    EquivariantOver K (glEntries (R := ℂ) (n := n)) :=
  fun σ _ x => twist_glEntries σ x
theorem regular_GL_iff {f : GL n ℂ → ℂ} :
    Regular f ↔ ∃ p : MvPolynomial (Bool × n × n) ℂ,
      ∀ x, aeval (glEntries x) p = f x :=
  zInducing_glEntries.regular_iff_polynomial
theorem regular_GL_on_iff {s : Set (GL n ℂ)} {f : s → ℂ} :
    Regular f ↔ ∃ p : MvPolynomial (Bool × n × n) ℂ,
      ∀ x : s, aeval (glEntries x.val) p = f x :=
  (zInducing_glEntries.restrict s).regular_iff_polynomial
theorem Regular.exists_coeff {f : GL n ℂ → ℂ} (hf : Regular f) :
    ∃ (e : TensorExpr) (u v : e.idx n → ℂ),
      ∀ g, f g = v ⬝ᵥ ((e.eval g).val *ᵥ u) := by
  obtain ⟨p, hp⟩ := regular_GL_iff.mp hf
  obtain ⟨e, u, v, h⟩ := exists_coeff_poly.{0,0} p
  exact ⟨e, u, v, fun g => (hp g).symm.trans (h ℂ g)⟩
theorem Regular.exists_coeff_on {s : Set (GL n ℂ)} {f : s → ℂ} (hf : Regular f) :
    ∃ (e : TensorExpr) (u v : e.idx n → ℂ),
      ∀ g : s, f g = v ⬝ᵥ ((e.eval g.val).val *ᵥ u) := by
  obtain ⟨p, hp⟩ := regular_GL_on_iff.mp hf
  obtain ⟨e, u, v, h⟩ := exists_coeff_poly.{0,0} p
  exact ⟨e, u, v, fun g => (hp g).symm.trans (h ℂ g.val)⟩
variable {ι : Type*} [Finite ι]
lemma exists_coeff_poly_family {K : Type} [CommRing K] [Algebra K ℂ]
    (p : ι → MvPolynomial (Bool × n × n) K) :
    ∃ (e : TensorExpr) (u : e.idx n → K) (v : ι → e.idx n → K),
      ∀ i (g : GL n ℂ), aeval (glEntries g) (p i) =
        (algebraMap K ℂ ∘ v i) ⬝ᵥ ((e.eval g).val *ᵥ (algebraMap K ℂ ∘ u)) := by
  obtain ⟨d, hd⟩ := (Set.finite_range fun i => (p i).totalDegree).bddAbove
  obtain ⟨e, u, h⟩ := exists_coeff_polys.{0,0} n d
  choose v hv using fun i => h K (p i) (hd ⟨i, rfl⟩)
  refine ⟨e, fun j => (u j : K), v, fun i g => ?_⟩
  rw [hv i ℂ g, show algebraMap K ℂ ∘ (fun i => (u i : K)) = (fun i => (u i : ℂ)) from
    funext fun _ => _root_.map_intCast _ _]
lemma exists_coeff_on_family {s : Set (GL n ℂ)} {f : ι → s → ℂ} (hf : ∀ i, Regular (f i)) :
    ∃ (e : TensorExpr) (u : e.idx n → ℂ) (v : ι → e.idx n → ℂ),
      ∀ i (g : s), f i g = v i ⬝ᵥ ((e.eval g.val).val *ᵥ u) := by
  choose p hp using fun i => regular_GL_on_iff.mp (hf i)
  obtain ⟨e, u, v, h⟩ := exists_coeff_poly_family p
  exact ⟨e, u, v, fun i g => (hp i g).symm.trans (h i g.val)⟩
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Exponential.Displacement.Character
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Groups Arith Matrix Set
variable {ι : Type} [Fintype ι] [DecidableEq ι]
section
public structure CharacterGroupInputs (ι : Type) [Fintype ι] [DecidableEq ι] : Prop where
  equations (K : IntermediateField qbar ℂ) (s : Set (GL ι ℂ)) (x : GL ι ℂ) :
    (∀ f ∈ GLRelations K s, MvPolynomial.aeval (glEntries x) f = 0) →
      x ∈ zClosureOver K s
  powers (G : Subgroup (GL ι ℂ)) :
    ZClosed (G : Set (GL ι ℂ)) → ZConnected (G : Set (GL ι ℂ)) →
    DefinedOver qbar (G : Set (GL ι ℂ)) →
    ∀ n : ℕ, 0 < n →
      (G : Set (GL ι ℂ)) ⊆ zClosure ((fun g => g ^ n) ''
        {g : GL ι ℂ | g ∈ G ∧ IsRationalPoint qbar g})
  closure_subgroup (H : Subgroup (GL ι ℂ × ℂˣ)) :
    ∃ H' : Subgroup (GL ι ℂ × ℂˣ), (H' : Set (GL ι ℂ × ℂˣ)) = zClosure (H : Set (GL ι ℂ × ℂˣ))
  fst_closed (H : Subgroup (GL ι ℂ × ℂˣ)) :
    ZClosed (H : Set (GL ι ℂ × ℂˣ)) → ZClosed (Prod.fst '' (H : Set (GL ι ℂ × ℂˣ)))
  descend (H : Subgroup (GL ι ℂ × ℂˣ)) (G : Subgroup (GL ι ℂ))
      (f : H →* G) (g : H →* ℂˣ) :
    ZClosed (H : Set (GL ι ℂ × ℂˣ)) → ZClosed (G : Set (GL ι ℂ)) →
    Regular f → Regular g → Function.Surjective f → f.ker ≤ g.ker →
    ∃ χ : G →* ℂˣ, Regular χ ∧ ∀ x, χ (f x) = g x
public structure CharacterInputs : Prop where
  groups (ι : Type) [Fintype ι] [DecidableEq ι] : CharacterGroupInputs ι
  uncountable (σ : Scale) : ¬ (σ.S : Set ℂ).Countable
end
namespace Character
private abbrev Pair (ι : Type) [Fintype ι] [DecidableEq ι] := GL ι ℂ × ℂˣ
variable {K S : IntermediateField qbar ℂ} {G : Subgroup (GL ι ℂ)}
    {p : GL ι ℂ} {y : ℂˣ}
private structure Test (K : IntermediateField qbar ℂ) (f : Pair ι → ℂ) : Prop where
  regular : Regular f
  support : ∃ s ⊆ (K : Set ℂ), s.Finite ∧ ∀ σ : GalC, (∀ a ∈ s, σ a = a) →
    ∀ x, σ (f x) = f (twist σ x)
private theorem Test.fixed {f : Pair ι → ℂ} (hf : Test K f) {σ : GalC} (hσ : Fixes σ K) :
    ∀ x, σ (f x) = f (twist σ x) := by
  obtain ⟨s, hs, -, h⟩ := hf.support
  exact h σ fun a ha => hσ ⟨a, hs ha⟩
private theorem Test.mul {f g : Pair ι → ℂ} (hf : Test K f) (hg : Test K g) :
    Test K (f * g) := by
  obtain ⟨s, hs, fs, h⟩ := hf.support
  obtain ⟨t, ht, ft, h'⟩ := hg.support
  refine ⟨hf.regular.mul hg.regular, s ∪ t, union_subset hs ht, fs.union ft, fun σ hσ x => ?_⟩
  simp only [Pi.mul_apply, map_mul,
    h σ (fun a ha => hσ a (.inl ha)), h' σ (fun a ha => hσ a (.inr ha))]
private theorem Test.add {f g : Pair ι → ℂ} (hf : Test K f) (hg : Test K g) :
    Test K (f + g) := by
  obtain ⟨s, hs, fs, h⟩ := hf.support
  obtain ⟨t, ht, ft, h'⟩ := hg.support
  refine ⟨hf.regular.add hg.regular, s ∪ t, union_subset hs ht, fs.union ft, fun σ hσ x => ?_⟩
  simp only [Pi.add_apply, map_add,
    h σ (fun a ha => hσ a (.inl ha)), h' σ (fun a ha => hσ a (.inr ha))]
private theorem Test.const {a : ℂ} (ha : a ∈ K) :
    Test K (fun _ : Pair ι => a) :=
  ⟨regular_const, {a}, singleton_subset_iff.mpr ha, finite_singleton _,
    fun _ h _ => h a (mem_singleton _)⟩
private def tests (K : IntermediateField qbar ℂ) : Subsemiring (Pair ι → ℂ) where
  carrier := {f | Test K f}
  add_mem' := Test.add
  mul_mem' := Test.mul
  one_mem' := Test.const (one_mem K)
  zero_mem' := Test.const (zero_mem K)
private theorem test_entry (b : Bool × ι × ι) :
    Test K (fun x : Pair ι => glEntries x.1 b) := by
  constructor
  · rcases b with ⟨(_|_), i, j⟩
    · exact regular_fst.units_val.matrix_apply i j
    · exact regular_fst.inv.units_val.matrix_apply i j
  · refine ⟨∅, empty_subset _, finite_empty, fun σ _ x => ?_⟩
    rw [twist_fst, twist_gl_eq_map, glEntries_map]
    rfl
private theorem test_entries (f : MvPolynomial (Bool × ι × ι) K) :
    Test K (fun x : Pair ι => MvPolynomial.aeval (glEntries x.1) f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact Test.const a.prop
  | add _ _ hf hg =>
    simp only [map_add]
    exact hf.add hg
  | mul_X _ i hf =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hf.mul (test_entry _)
private theorem test_value : Test K (fun x : Pair ι => (x.2 : ℂ)) :=
  ⟨regular_snd.units_val, ∅, empty_subset _, finite_empty, fun _ _ _ => rfl⟩
open IntermediateField in
set_option synthInstance.maxHeartbeats 80000 in
private theorem finite_test_of_algebraic
    (hy : IsAlgebraic ↥(K ⊔ matrixField qbar p) (y : ℂ)) :
    ∃ f, Test K f ∧ f (p, y) = 0 ∧ {z : ℂˣ | f (p, z) = 0}.Finite := by
  obtain ⟨q, ne, hy⟩ := hy
  have le : K ⊔ matrixField qbar p ≤ K.adjoinSet (Set.range (glEntries p)) :=
    sup_le (le_adjoinSet ..) (matrixField_le_iff.mpr
      fun i j => subset_adjoinSet _ _ ⟨(false, i, j), rfl⟩)
  let n := q.natDegree + 1
  obtain ⟨d, hd, a, ha⟩ := clear_of_adjoin (K := K) (x := glEntries p)
    (z := fun i : Fin n => (q.coeff i.val : ℂ)) (fun i => le (q.coeff i.val).prop)
  let f : Pair ι → ℂ :=
    ∑ i : Fin n, (fun x => MvPolynomial.aeval (glEntries x.1) (a i))
      * (fun x => (x.2 : ℂ)) ^ i.val
  have eq (z : ℂˣ) :
      f (p, z) = MvPolynomial.aeval (glEntries p) d * Polynomial.aeval (z : ℂ) q := by
    rw [Polynomial.aeval_eq_sum_range, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    simp only [f, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, ← ha, mul_assoc]
    rfl
  refine ⟨f, ?_, by rw [eq, hy, mul_zero], ?_⟩
  · change f ∈ tests K
    unfold f
    apply sum_mem
    intro i _
    apply mul_mem
    · exact test_entries _
    apply pow_mem
    exact test_value
  · apply Finite.of_injOn (f := fun z : ℂˣ => (z : ℂ)) _ _ (q.rootSet_finite ℂ)
    · intro z hz
      simp only [mem_ofPred_eq, eq, mul_eq_zero] at hz
      exact Polynomial.mem_rootSet.mpr ⟨ne, hz.resolve_left hd⟩
    · exact fun _ _ _ _ => Units.ext
private def Lifts (G : Subgroup (GL ι ℂ)) (K : IntermediateField qbar ℂ)
    (a : Pair ι) : Prop :=
  ∀ f, Test K f → f a = 0 →
    ∃ H : Subgroup (Pair ι), ZClosed (H : Set (Pair ι)) ∧
      DefinedOver qbar (H : Set (Pair ι)) ∧
      Prod.fst '' (H : Set (Pair ι)) = G ∧
      ∀ x ∈ H, f (a * x) = 0
private def rawGroup (G : Subgroup (GL ι ℂ)) (s : Set ℂ) (a : Pair ι) :
    Subgroup (Pair ι) where
  carrier := {x | x.1 ∈ G ∧ IsRationalPoint qbar x ∧
    ∃ σ : GalC, Fixes σ qbar ∧ (∀ z ∈ s, σ z = z) ∧ twist σ a = a * x}
  one_mem' :=
    ⟨G.one_mem, isRationalPoint_one, .refl _, Fixes.refl _, fun _ _ => rfl,
      by rw [twist_refl, mul_one]⟩
  mul_mem' := by
    rintro x y ⟨hx, rx, σ, hσ, sσ, ax⟩ ⟨hy, ry, τ, hτ, sτ, ay⟩
    refine ⟨G.mul_mem hx hy, rx.mul ry, τ.trans σ, hτ.trans hσ,
      fun z hz => by rw [RingEquiv.trans_apply, sτ _ hz, sσ _ hz], ?_⟩
    rw [twist_trans, ay, twist_mul, ry σ hσ, ax, mul_assoc]
  inv_mem' := by
    rintro x ⟨hx, rx, σ, hσ, sσ, ax⟩
    exact ⟨G.inv_mem hx, rx.inv, σ.symm, hσ.symm,
      fun z hz => σ.injective (by rw [RingEquiv.apply_symm_apply, sσ _ hz]),
      by rw [← rx σ.symm hσ.symm, eq_mul_inv_iff_mul_eq,
        ← twist_mul, ← ax, twist_symm_twist]⟩
private structure Setting (G : Subgroup (GL ι ℂ)) : Prop where
  facts : CharacterGroupInputs ι
  closed : ZClosed (G : Set (GL ι ℂ))
  connected : ZConnected (G : Set (GL ι ℂ))
  defined : DefinedOver qbar (G : Set (GL ι ℂ))
private theorem lifts_of_powers (hG : Setting G) {a : Pair ι}
    (lift : ∀ s ⊆ (K : Set ℂ), s.Finite →
      ∃ n : ℕ, 0 < n ∧ ∀ g ∈ G, IsRationalPoint qbar g →
        ∃ c, (g ^ n, c) ∈ rawGroup G s a) :
    Lifts G K a := by
  intro f hf hfa
  obtain ⟨s, hs, fs, supp⟩ := hf.support
  let R := rawGroup G s a
  obtain ⟨H, he⟩ := hG.facts.closure_subgroup R
  have le : (R : Set (Pair ι)) ⊆ H := he.symm ▸ subset_zClosure
  have hc : ZClosed (H : Set (Pair ι)) := he.symm ▸ zClosed_zClosure
  refine ⟨H, hc, ?_, Subset.antisymm ?_ ?_, ?_⟩
  · rw [he]
    exact (DefinedOver.of_isRationalPoint fun _ hx => hx.2.1).zClosure
  · rw [he, image_subset_iff]
    exact zClosure_minimal (fun _ hx => hx.1) (hG.closed.preimage regular_fst)
  · obtain ⟨n, hn, lift'⟩ := lift s hs fs
    refine (hG.facts.powers G hG.closed hG.connected hG.defined n hn).trans
      (zClosure_minimal ?_ (hG.facts.fst_closed H hc))
    rintro _ ⟨g, ⟨hg, rat⟩, rfl⟩
    obtain ⟨c, h⟩ := lift' g hg rat
    exact ⟨_, le h, rfl⟩
  · have reg : Regular (fun x => f (a * x)) :=
      hf.regular.comp (regular_const.mul regular_id)
    change (H : Set (Pair ι)) ⊆ {x | f (a * x) = 0}
    rw [he]
    refine zClosure_minimal ?_ reg.zClosed_eq_zero
    rintro x ⟨-, -, σ, -, sσ, ax⟩
    rw [mem_ofPred_eq, ← ax, ← supp σ sσ, hfa, map_zero]
private theorem rational_iff_mem (z : ℂ) :
    IsRationalPoint qbar z ↔ z ∈ qbar :=
  ⟨fun h => (Fields.fixed_iff_mem qbar _).mp fun σ => h _ (fixes_algEquiv σ),
    fun h _ hσ => hσ ⟨z, h⟩⟩
private theorem entries_mem (hp : IsRationalPoint qbar p) :
    ∀ i j, p i j ∈ qbar := by
  simpa only [isRationalPoint_gl_iff, isRationalPoint_matrix_iff, rational_iff_mem] using hp
private theorem lifts_of_no_witness (hG : Setting G) (hk : K ≤ S)
    (hS : ¬ (S : Set ℂ).Countable)
    (hy : IsAlgebraic ↥(K ⊔ matrixField qbar p) (y : ℂ))
    (h : ∀ M : GL ι ℂ, (∀ i j, M i j ∈ S) →
      ∀ {ν : Type} [Fintype ν] (z : ν → ℂ), (∀ i, z i ∈ S) →
      ∀ c ∈ S, ∀ m : ℕ,
        Witness G (glueCoords (M * p).val z) (c * (y : ℂ) ^ m) → False) :
    Lifts G K (p, y) := by
  apply lifts_of_powers hG
  intro s hs fin
  obtain ⟨n, hn, lift⟩ := lift_matrix_of_no_witness (G := G) (p := p)
    hS (hy.mono_base (sup_le_sup hk le_rfl)) h fin (fun _ ha => hk (hs ha))
  refine ⟨n, hn, fun g hg rat => ?_⟩
  obtain ⟨σ, pσ, ⟨c, hc, ne, yσ⟩, sσ⟩ := lift g hg (entries_mem rat)
  have rat' : IsRationalPoint qbar (g ^ n) :=
    fun τ hτ => by rw [twist_pow, rat τ hτ]
  exact ⟨Units.mk0 c ne, G.pow_mem hg _,
    isRationalPoint_prod_iff.mpr ⟨rat', isRationalPoint_units_iff.mpr
      ((rational_iff_mem _).mpr hc)⟩,
    σ.toRingEquiv, fixes_algEquiv σ, sσ, Prod.ext pσ
      (Units.ext (yσ.trans (mul_comm ..)))⟩
private theorem generic (hG : Setting G)
    (lift : Lifts G K (p, y)) (hp : p ∈ G) :
    zClosureOver K {p} = (G : Set (GL ι ℂ)) := by
  refine Subset.antisymm (zClosureOver_minimal (singleton_subset_iff.mpr hp)
    hG.closed (hG.defined.mono K)) (fun q hq => ?_)
  apply hG.facts.equations
  intro f hf
  obtain ⟨H, -, -, surj, rel⟩ := lift _ (test_entries f) (hf p (mem_singleton _))
  obtain ⟨x, hx, hx'⟩ := surj.symm.subset (G.mul_mem (G.inv_mem hp) hq)
  simpa only [Prod.fst_mul, hx', mul_inv_cancel_left] using rel x hx
variable {H : Subgroup (Pair ι)}
private theorem character_of_finite_kernel (hG : Setting G)
    (hc : ZClosed (H : Set (Pair ι))) (hd : DefinedOver qbar (H : Set (Pair ι)))
    (im : Prod.fst '' (H : Set (Pair ι)) = G)
    (fin : {c | (1, c) ∈ H}.Finite) :
    ∃ n : ℕ, 0 < n ∧ ∃ χ : G →* ℂˣ, Regular χ ∧ RationalOn qbar χ ∧
      ∀ (g : G) (c), (g.val, c) ∈ H → χ g = c ^ n := by
  let ker := H.comap (MonoidHom.inr (GL ι ℂ) ℂˣ)
  have : Finite ker := fin.to_subtype
  let n := Nat.card ker
  let φ : H →* G := ((MonoidHom.fst _ _).domRestrict H).codRestrict G
    (fun x => im.subset (mem_image_of_mem _ x.prop))
  let ψ : H →* ℂˣ := (powMonoidHom n).comp ((MonoidHom.snd _ _).domRestrict H)
  have surj : Function.Surjective φ := fun g => by
    obtain ⟨x, hx, e⟩ := im.symm.subset g.prop
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  have le : φ.ker ≤ ψ.ker := by
    rintro ⟨⟨g, c⟩, hx⟩ eq
    have : g = 1 := congrArg Subtype.val (show φ _ = _ from eq)
    subst g
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨c, hx⟩ : ker)))
  obtain ⟨χ, reg, eq⟩ := hG.facts.descend H G φ ψ hc hG.closed
    (regular_subtype_iff.mpr ((regular_subgroup_subtype H).fst))
    ((regular_subgroup_subtype H).snd.pow n) surj le
  have spec (g : G) (c) (h : (g.val, c) ∈ H) : χ g = c ^ n := eq ⟨_, h⟩
  refine ⟨n, Nat.card_pos, χ, reg, ?_, spec⟩
  intro σ hσ g hg hg'
  obtain ⟨⟨g, c⟩, hc', rfl⟩ := im.symm.subset hg
  rw [spec _ _ hc', spec _ (twist σ c) (hd σ hσ hc'), twist_pow]
private theorem character [Uncountable ℂ] (hG : Setting G) (p : G)
    (hy : IsAlgebraic ↥(K ⊔ matrixField qbar p.val) (y : ℂ))
    (lift : Lifts G K (p.val, y)) :
    ∃ n : ℕ, 0 < n ∧ ∃ χ : G →* ℂˣ, Regular χ ∧ RationalOn qbar χ ∧
      IsAlgebraic K ((y ^ n / χ p : ℂˣ) : ℂ) := by
  obtain ⟨f, test, van, fin⟩ := finite_test_of_algebraic hy
  obtain ⟨H, hc, hd, im, rel⟩ := lift f test van
  have ker : {c | (1, c) ∈ H}.Finite := by
    refine fin.of_injOn (f := (y * ·)) ?_ (fun _ _ _ _ => mul_left_cancel)
    intro c h
    have e := rel (1, c) h
    rwa [Prod.mk_mul_mk, mul_one] at e
  obtain ⟨n, hn, χ, reg, rat, spec⟩ := character_of_finite_kernel hG hc hd im ker
  refine ⟨n, hn, χ, reg, rat, Fields.isAlgebraic_of_countable_orbit _ ?_⟩
  refine (fin.image (fun z => ((z ^ n / χ p : ℂˣ) : ℂ))).countable.mono ?_
  rintro _ ⟨τ, rfl⟩
  let σ := τ.toRingEquiv
  have hσ : Fixes σ K := fixes_algEquiv τ
  have hσ' : Fixes σ qbar := hσ.of_tower _
  let g : G := p⁻¹ * ⟨_, hG.defined _ hσ'.symm p.prop⟩
  have pg : twist σ (p.val * g.val) = p.val := by
    change twist σ (p.val * (p.val⁻¹ * twist σ.symm p.val)) = _
    rw [mul_inv_cancel_left, twist_twist_symm]
  obtain ⟨⟨g', c⟩, hm, hg⟩ := im.symm.subset g.prop
  change g' = g.val at hg
  subst g'
  refine ⟨twist σ (y * c), ?_, ?_⟩
  · have eq := congrArg σ (rel (g.val, c) hm)
    rw [test.fixed hσ, Prod.mk_mul_mk, map_zero] at eq
    change f (twist σ (p.val * g.val), twist σ (y * c)) = 0 at eq
    rw [pg] at eq
    exact eq
  · have eq : twist σ (χ (p * g)) = χ p := rat.twist_eq hσ' pg
    suffices e : twist σ (y * c) ^ n / χ p = twist σ (y ^ n / χ p) from
      congrArg (fun z : ℂˣ => (z : ℂ)) e
    calc
      _ = twist σ ((y * c) ^ n / χ (p * g)) := by rw [twist_div, twist_pow, eq]
      _ = _ := by rw [mul_pow, map_mul, spec g c hm, mul_div_mul_right_eq_div]
private theorem cancel_shift (b : GL ι ℂ) (rat : IsRationalPoint qbar b)
    (h : Cancels G (b * p)) :
    Cancels G p := by
  intro σ M hm ν _ z hz β a ha x y hx hy
  let φ := GeneralLinearGroup.map (n := ι) σ.ι.toRingHom
  have ob : φ b = b :=
    Units.ext (Matrix.ext fun i j => σ.ι.commutes ⟨_, entries_mem rat i j⟩)
  apply h σ (M * b⁻¹) _ z hz β a ha x y _ hy
  · intro i j
    exact sum_mem fun k _ => mul_mem (hm i k)
      (σ.S.algebraMap_mem ⟨_, entries_mem rat.inv k j⟩)
  · change x = glueCoords ((M * b⁻¹) * φ (b * p)).val z
    rw [map_mul, ob, mul_assoc, inv_mul_cancel_left]
    exact hx
private theorem auto_map (σ : Scale) (p : GL ι ℂ) (z : ℂ) :
    ∃ τ : GalC, Fixes τ qbar ∧
      twist τ p = GeneralLinearGroup.map σ.ι.toRingHom p ∧ τ z = σ.ι z := by
  obtain ⟨τ, eq⟩ := Fields.exists_auto_eqOn σ.ι ((finite_range (glEntries p)).insert z)
  exact ⟨τ.toRingEquiv, fixes_algEquiv τ,
    Units.ext (Matrix.ext fun i j => eq (x := p i j) (.inr ⟨(false, i, j), rfl⟩)),
    eq (.inl rfl)⟩
private theorem scale_result (hG : Setting G) (p : G)
    (σ : Scale) (hS : ¬ (σ.S : Set ℂ).Countable)
    (hk : K ≤ σ.S) (h : Cancels G p.val) :
    CharObstructionAt G p σ.ι K := by
  have : Uncountable ℂ := not_countable_iff.mp (fun _ => hS (to_countable _))
  have hp : GeneralLinearGroup.map σ.ι.toRingHom p.val ∈ G := by
    obtain ⟨τ, hτ, ht, -⟩ := auto_map σ p.val 0
    rw [← ht]
    exact hG.defined τ hτ p.prop
  let q : G := ⟨_, hp⟩
  have lift (y : ℂˣ) (β : qbar) (eq : (y : ℂ) = σ.ι (Complex.exp β))
      (hy : IsAlgebraic ↥(K ⊔ matrixField qbar q.val) (y : ℂ)) :
      Lifts G K (q.val, y) := by
    apply lifts_of_no_witness hG hk hS hy
    intro M hm ν _ z hz c hc m
    apply h σ M hm z hz ((m : qbar) * β) c hc _ _ rfl
    simp [eq, Complex.exp_nat_mul]
  constructor
  · exact generic hG (lift 1 0 (by simp) isAlgebraic_one) hp
  · intro β hy
    rw [← matrixField_map] at hy
    let y := Units.mk0 (σ.ι (Complex.exp β)) ((map_ne_zero _).mpr (Complex.exp_ne_zero _))
    obtain ⟨n, hn, χ, reg, rat, alg⟩ :=
      character hG q (y := y) hy (lift y β rfl hy)
    obtain ⟨τ, hτ, ht, he⟩ := auto_map σ p.val (χ p : ℂ)
    have hc : σ.ι (χ p : ℂ) = (χ q : ℂ) :=
      he.symm.trans (congrArg (fun z : ℂˣ => (z : ℂ))
        (rat.twist_eq (x := p) (x' := q) hτ ht))
    refine ⟨n, hn, χ, reg, rat, ?_⟩
    rw [map_div₀, map_pow, hc]
    simpa [y] using alg
end Character
theorem CancelToChar.assemblyStep : CharacterInputs → CancelToChar := by
  intro input ι _ _ G P closed connected defined h p rp σ K hk
  apply Character.scale_result
    ⟨input.groups ι, closed, connected, defined⟩ p σ (input.uncountable σ) hk
  apply Character.cancel_shift _ rp
  rwa [mul_assoc, inv_mul_cancel, mul_one]
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end

-- Groups.Group.Equations
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix MvPolynomial Set
variable {n : Type} [DecidableEq n] [Fintype n]
variable {s t : Set (GL n ℂ)} {x : GL n ℂ}
variable {K : Type} [Field K] [Algebra K ℂ]
variable {R : Type*} [CommRing R] [Algebra R ℂ]
theorem regular_equivariantOver_GL_iff {f : GL n ℂ → ℂ} :
    Regular f ∧ EquivariantOver K f ↔
      ∃ p : MvPolynomial (Bool × n × n) K, ∀ x, aeval (glEntries x) p = f x :=
  zInducing_glEntries.regular_equivariantOver_iff equivariantOver_glEntries
theorem regular_rationalOn_GL_iff (hs : DefinedOver K s) {f : s → ℂ} :
    Regular f ∧ RationalOn K f ↔
      ∃ p : MvPolynomial (Bool × n × n) K, ∀ x : s, aeval (glEntries x.val) p = f x :=
  (zInducing_glEntries.restrict s).regular_rationalOn_iff (equivariantOver_glEntries.restrict s) hs
theorem DefinedOver.exists_coeff_family {ι : Type*} [Finite ι]
    (hs : DefinedOver K s) {f : ι → s → ℂ}
    (hf : ∀ i, Regular (f i)) (hr : ∀ i, RationalOn K (f i)) :
    ∃ (e : TensorExpr) (u : e.idx n → K) (v : ι → e.idx n → K),
      ∀ i (g : s), f i g =
        (algebraMap K ℂ ∘ v i) ⬝ᵥ ((e.eval g.val).val *ᵥ (algebraMap K ℂ ∘ u)) := by
  choose p hp using fun i => (regular_rationalOn_GL_iff hs).mp ⟨hf i, hr i⟩
  obtain ⟨e, u, v, h⟩ := exists_coeff_poly_family p
  exact ⟨e, u, v, fun i g => (hp i g).symm.trans (h i g.val)⟩
theorem mem_zClosureOver_iff_GLRelations :
    x ∈ zClosureOver K s ↔ ∀ p ∈ GLRelations K s, aeval (glEntries x) p = 0 :=
  zInducing_glEntries.mem_zClosureOver_iff_polynomial equivariantOver_glEntries
theorem ZClosed.mem_iff_GLRelations (hs : ZClosed s) (hr : DefinedOver K s) :
    x ∈ s ↔ ∀ p ∈ GLRelations K s, aeval (glEntries x) p = 0 := by
  rw [← mem_zClosureOver_iff_GLRelations, hs.zClosureOver_eq hr]
theorem mem_zClosure_iff_GLRelations :
    x ∈ zClosure s ↔ ∀ p ∈ GLRelations ℂ s, aeval (glEntries x) p = 0 :=
  zInducing_glEntries.mem_zClosure_iff_polynomial
theorem GLRelations_anti (h : s ⊆ t) : GLRelations R t ≤ GLRelations R s :=
  fun _ hp _ hx => hp _ (h hx)
theorem GLRelations_le_iff :
    GLRelations K s ≤ GLRelations K t ↔ t ⊆ zClosureOver K s :=
  ⟨fun h _ hx => mem_zClosureOver_iff_GLRelations.mpr (fun _ hp => h hp _ hx),
    fun h _ hp _ hx => mem_zClosureOver_iff_GLRelations.mp (h hx) _ hp⟩
theorem GLRelations_le_iff_zClosureOver :
    GLRelations K s ≤ GLRelations K t ↔ zClosureOver K t ⊆ zClosureOver K s :=
  GLRelations_le_iff.trans
    ⟨fun h => zClosureOver_minimal h zClosed_zClosureOver definedOver_zClosureOver,
      subset_zClosureOver.trans⟩
theorem GLRelations_eq_iff :
    GLRelations K s = GLRelations K t ↔ zClosureOver K s = zClosureOver K t :=
  le_antisymm_iff.trans ((and_comm.trans (and_congr
    GLRelations_le_iff_zClosureOver GLRelations_le_iff_zClosureOver)).trans le_antisymm_iff.symm)
@[simp] theorem GLRelations_zClosureOver :
    GLRelations K (zClosureOver K s) = GLRelations K s :=
  GLRelations_eq_iff.mpr zClosureOver_zClosureOver
@[simp] theorem GLRelations_zClosure :
    GLRelations R (zClosure s) = GLRelations R s :=
  le_antisymm (GLRelations_anti subset_zClosure) (fun p hp =>
    zClosure_minimal hp (regular_glEntries.mv_aeval p).zClosed_eq_zero)
section
variable {ι σ : Type*} {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
theorem exists_poly_sum_map (b : Module.Basis ι A B) (p : MvPolynomial σ B) :
    ∃ (I : Finset ι) (q : ι → MvPolynomial σ A),
      p = ∑ i ∈ I, b i • MvPolynomial.map (algebraMap A B) (q i) := by
  obtain ⟨z, rfl⟩ := (MvPolynomial.algebraTensorAlgEquiv A B).surjective p
  obtain ⟨q, rfl⟩ := TensorProduct.eq_repr_basis_left b z
  exact ⟨q.support, q, by simp [Finsupp.sum]⟩
theorem support_subset_of_eq_sum_map {c : ι → B} (hli : LinearIndependent A c)
    {p : MvPolynomial σ B} {I : Finset ι} {q : ι → MvPolynomial σ A}
    (hp : p = ∑ i ∈ I, c i • MvPolynomial.map (algebraMap A B) (q i))
    {i} (hi : i ∈ I) :
    (q i).support ⊆ p.support := by
  intro d hd
  rw [mem_support_iff] at hd ⊢
  intro h
  apply hd
  refine linearIndependent_iff'.mp hli I (fun j => coeff d (q j)) ?_ i hi
  simpa [hp, coeff_sum, coeff_map, Algebra.smul_def, mul_comm] using h
end
section
variable {L : Type} [Field L] [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ]
theorem DefinedOver.eq_zero_of_poly_sum
    {X : Type} [HasSigma X] {u : Set X} (hu : DefinedOver K u)
    {σ ι : Type} {g : u → σ → ℂ} (hg : RationalOn K g)
    {c : ι → L} (hli : LinearIndependent K c) {q : ι → MvPolynomial σ K} {I : Finset ι}
    (h : ∀ x, aeval (g x) (∑ i ∈ I, c i • MvPolynomial.map (algebraMap K L) (q i)) = 0) :
    ∀ i ∈ I, ∀ x, aeval (g x) (q i) = 0 := by
  have hl' : LinearIndependent K (algebraMap L ℂ ∘ c) :=
    hli.map' (IsScalarTower.toAlgHom K L ℂ).toLinearMap
      (LinearMap.ker_eq_bot.mpr (algebraMap L ℂ).injective)
  intro i hi x
  refine congrFun (hu.eq_zero_of_sum hl' (fun i => hg.mv_aeval (q i)) ?_ i hi) x
  intro y
  simpa only [_root_.map_sum, _root_.map_mul, AlgHom.commutes, aeval_map_algebraMap,
    Algebra.smul_def, Function.comp_apply] using h y
theorem DefinedOver.mem_GLRelations_of_sum (hs : DefinedOver K s)
    {ι : Type} {c : ι → L} (hli : LinearIndependent K c)
    {q : ι → MvPolynomial (Bool × n × n) K} {I : Finset ι}
    (h : ∑ i ∈ I, c i • MvPolynomial.map (algebraMap K L) (q i) ∈ GLRelations L s) :
    ∀ i ∈ I, q i ∈ GLRelations K s :=
  fun i hi x hx => hs.eq_zero_of_poly_sum (equivariantOver_glEntries.restrict s)
    hli (fun y => h _ y.prop) i hi ⟨x, hx⟩
variable (L)
theorem DefinedOver.map_GLRelations (hs : DefinedOver K s) :
    (GLRelations K s).map (MvPolynomial.map (algebraMap K L)) = GLRelations L s := by
  apply le_antisymm (Ideal.map_le_iff_le_comap.mpr (comap_GLRelations K L s).symm.le)
  intro p hp
  let b := Module.Free.chooseBasis K L
  obtain ⟨I, q, rfl⟩ := exists_poly_sum_map b p
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _
    (Ideal.mem_map_of_mem _ (hs.mem_GLRelations_of_sum b.linearIndependent hp i hi))
theorem map_GLRelations :
    (GLRelations K s).map (MvPolynomial.map (algebraMap K L)) =
      GLRelations L (zClosureOver K s) := by
  rw [← definedOver_zClosureOver.map_GLRelations L, GLRelations_zClosureOver]
end
theorem ZClosed.definedOver_iff_GLRelations (hs : ZClosed s) :
    DefinedOver K s ↔
      (GLRelations K s).map (MvPolynomial.map (algebraMap K ℂ)) = GLRelations ℂ s := by
  refine ⟨fun h => h.map_GLRelations ℂ, ?_⟩
  rw [map_GLRelations, GLRelations_eq_iff, zClosureOver_complex, zClosureOver_complex,
    zClosed_zClosureOver.zClosure_eq, hs.zClosure_eq]
  intro h
  rw [← h]
  exact definedOver_zClosureOver
section
variable (K)
theorem map_GLRelations_from_int :
    (GLRelations ℤ s).map (MvPolynomial.map (algebraMap ℤ K)) =
      GLRelations K (zClosureOver ℚ s) := by
  have : CharZero K := CharZero.of_module ℂ
  rw [← map_GLRelations, ← map_GLRelations_int, Ideal.map_map]
  congr 1
  ext <;> simp
theorem DefinedOver.map_GLRelations_from_int (hs : DefinedOver ℚ s) :
    (GLRelations ℤ s).map (MvPolynomial.map (algebraMap ℤ K)) = GLRelations K s := by
  rw [Groups.map_GLRelations_from_int, hs.zClosureOver_eq, GLRelations_zClosure]
end
theorem isModelPoint_iff {A : Type*} [CommRing A] [Algebra ℚ A]
    {x : GL n A} :
    IsModelPoint s x ↔ ∀ p ∈ GLRelations ℚ s, aeval (glEntries x) p = 0 := by
  change _ ↔ GLRelations ℚ s ≤ RingHom.ker (aeval (glEntries x))
  rw [← map_GLRelations_int, Ideal.map_le_iff_le_comap]
  simp only [SetLike.le_def, Ideal.mem_comap, RingHom.mem_ker, aeval_map_algebraMap]
  rfl
theorem mem_zClosureOver_rat_iff :
    x ∈ zClosureOver ℚ s ↔ IsModelPoint s x :=
  mem_zClosureOver_iff_GLRelations.trans isModelPoint_iff.symm
theorem ZClosed.mem_iff_isModelPoint (hs : ZClosed s) (hr : DefinedOver ℚ s) :
    x ∈ s ↔ IsModelPoint s x := by
  rw [← mem_zClosureOver_rat_iff, hs.zClosureOver_eq hr]
theorem GLRelations_int_le_iff :
    GLRelations ℤ s ≤ GLRelations ℤ t ↔ t ⊆ zClosureOver ℚ s :=
  ⟨fun h _ hx => mem_zClosureOver_rat_iff.mpr (fun _ hp => h hp _ hx),
    fun h _ hp _ hx => mem_zClosureOver_rat_iff.mp (h hx) _ hp⟩
theorem GLRelations_int_zClosureOver :
    GLRelations ℤ (zClosureOver ℚ s) = GLRelations ℤ s :=
  le_antisymm (GLRelations_anti subset_zClosureOver) (GLRelations_int_le_iff.mpr Subset.rfl)
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Groups.Group.Rational
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set
variable {K L : Type} [Field K] [Algebra K ℂ] [Field L] [Algebra L ℂ]
variable {X Y : Type} [Group X] [Group Y] [HasSigma X] [HasSigma Y]
variable {G H : Subgroup X} {s t : Set X}
@[simp] theorem definedOver_subgroup_top :
    DefinedOver K ((⊤ : Subgroup X) : Set X) :=
  definedOver_univ
theorem DefinedOver.map (hG : DefinedOver K (G : Set X))
    {f : X →* Y} (hf : EquivariantOver K f) :
    DefinedOver K (G.map f : Set Y) :=
  hG.image hf
theorem DefinedOver.comap (hG : DefinedOver K (G : Set X))
    {f : Y →* X} (hf : EquivariantOver K f) :
    DefinedOver K (G.comap f : Set Y) :=
  hG.preimage hf
theorem RationalOn.definedOver_range {f : G →* Y} (hf : RationalOn K f)
    (hG : DefinedOver K (G : Set X)) :
    DefinedOver K (f.range : Set Y) :=
  hG.range hf
theorem DefinedOver.map_on (hG : DefinedOver K (G : Set X))
    (h : G ≤ H) {f : H →* Y} (hf : RationalOn K f) :
    DefinedOver K ((G.subgroupOf H).map f : Set Y) := by
  intro σ hσ
  rintro _ ⟨⟨x, hx⟩, hxG, rfl⟩
  have hx' := hG σ hσ (show x ∈ G from hxG)
  exact ⟨⟨_, h hx'⟩, hx', (hf σ hσ x hx (h hx')).symm⟩
theorem DefinedOver.comap_on {H : Subgroup Y} (hH : DefinedOver K (H : Set Y))
    (hG : DefinedOver K (G : Set X)) {f : G →* Y} (hf : RationalOn K f) :
    DefinedOver K ((H.comap f).map G.subtype : Set X) :=
  hH.preimage_on hG hf
theorem DefinedOver.inf (hG : DefinedOver K (G : Set X)) (hH : DefinedOver K (H : Set X)) :
    DefinedOver K ((G ⊓ H : Subgroup X) : Set X) :=
  hG.inter hH
theorem definedOver_iInf {ι : Sort*} {G : ι → Subgroup X}
    (h : ∀ i, DefinedOver K (G i : Set X)) :
    DefinedOver K ((⨅ i, G i : Subgroup X) : Set X) := by
  rw [Subgroup.coe_iInf]
  exact definedOver_iInter h
theorem DefinedOver.prod_subgroup (hG : DefinedOver K (G : Set X)) {H : Subgroup Y}
    (hH : DefinedOver K (H : Set Y)) :
    DefinedOver K (G.prod H : Set (X × Y)) :=
  hG.prod hH
section
variable [TwistMul X]
public instance : HasSigma (Subgroup X) where
  twist σ G := G.map (twistMulEquiv σ : X ≃* X)
  twist_refl G := SetLike.coe_injective (by
    change twist (.refl _) '' (G : Set X) = _
    rw [show twist (.refl _) = (id : X → X) from funext twist_refl, image_id])
  twist_trans σ τ G := SetLike.coe_injective (by
    change twist (σ.trans τ) '' (G : Set X) = twist τ '' twist σ '' (G : Set X)
    rw [image_image, show (twist (σ.trans τ) : X → X) = _ from funext (twist_trans σ τ)])
theorem twist_subgroup (σ : GalC) (G : Subgroup X) :
    twist σ G = G.map (twistMulEquiv σ : X ≃* X) :=
  rfl
theorem coe_twist_subgroup (σ : GalC) (G : Subgroup X) :
    ((twist σ G : Subgroup X) : Set X) = twist σ '' (G : Set X) :=
  rfl
@[simp] theorem twist_mem_twist (σ : GalC) {x : X} :
    twist σ x ∈ twist σ G ↔ x ∈ G :=
  (twist_injective σ).mem_set_image
theorem mem_twist_subgroup {σ : GalC} {x : X} :
    x ∈ twist σ G ↔ twist σ.symm x ∈ G := by
  rw [← twist_mem_twist σ (G := G), twist_twist_symm]
theorem twist_subgroup_mono (σ : GalC) (h : G ≤ H) : twist σ G ≤ twist σ H :=
  image_mono h
theorem twist_subgroup_le {σ : GalC} :
    twist σ G ≤ H ↔ G ≤ twist σ.symm H :=
  ⟨fun h => by simpa using twist_subgroup_mono σ.symm h,
   fun h => by simpa using twist_subgroup_mono σ h⟩
public def twistSubgroupOrderIso (σ : GalC) : Subgroup X ≃o Subgroup X where
  toEquiv := twistEquiv σ
  map_rel_iff' := twist_subgroup_le.trans (by simp)
theorem twist_subgroup_inf (σ : GalC) (G H : Subgroup X) :
    twist σ (G ⊓ H) = twist σ G ⊓ twist σ H :=
  (twistSubgroupOrderIso σ).map_inf G H
theorem twist_subgroup_sup (σ : GalC) (G H : Subgroup X) :
    twist σ (G ⊔ H) = twist σ G ⊔ twist σ H :=
  (twistSubgroupOrderIso σ).map_sup G H
theorem twist_subgroup_closure (σ : GalC) (s : Set X) :
    twist σ (Subgroup.closure s) = Subgroup.closure (twist σ '' s) := by
  rw [twist_subgroup, MonoidHom.map_closure]
  rfl
theorem DefinedOver.twist_subgroup (hG : DefinedOver K (G : Set X))
    {σ : GalC} (h : Fixes σ K) :
    twist σ G = G :=
  SetLike.coe_injective (hG.image_twist h)
theorem definedOver_subgroup_iff :
    DefinedOver K (G : Set X) ↔ IsRationalPoint K G :=
  ⟨fun hG _ h => hG.twist_subgroup h,
    fun hG σ h _ hx => hG σ h ▸ (twist_mem_twist σ).mpr hx⟩
theorem twist_normalizer (σ : GalC) (s : Set X) :
    twist σ (Subgroup.normalizer s) = Subgroup.normalizer (twist σ '' s) := by
  ext x
  obtain ⟨x, rfl⟩ := twist_surjective σ x
  rw [twist_mem_twist]
  change (∀ y, y ∈ s ↔ x * y * x⁻¹ ∈ s) ↔
    (∀ y, y ∈ twist σ '' s ↔ twist σ x * y * (twist σ x)⁻¹ ∈ twist σ '' s)
  conv_rhs => rw [(twist_surjective σ).forall]
  simp only [← twist_inv, ← twist_mul, (twist_injective σ).mem_set_image]
theorem twist_centralizer (σ : GalC) (s : Set X) :
    twist σ (Subgroup.centralizer s) = Subgroup.centralizer (twist σ '' s) := by
  ext x
  obtain ⟨x, rfl⟩ := twist_surjective σ x
  rw [twist_mem_twist, Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  simp only [forall_mem_image, ← twist_mul, twist_inj]
theorem twist_subgroupCenter (σ : GalC) (G : Subgroup X) :
    twist σ (subgroupCenter G) = subgroupCenter (twist σ G) := by
  rw [subgroupCenter, subgroupCenter, twist_subgroup_inf, twist_centralizer, coe_twist_subgroup]
theorem twist_commutator (σ : GalC) (G H : Subgroup X) :
    twist σ ⁅G, H⁆ = ⁅twist σ G, twist σ H⁆ :=
  Subgroup.map_commutator _ _ _
@[simp] theorem definedOver_subgroup_bot :
    DefinedOver K ((⊥ : Subgroup X) : Set X) :=
  definedOver_singleton_iff.mpr isRationalPoint_one
theorem DefinedOver.subgroup_closure (hs : DefinedOver K s) :
    DefinedOver K (Subgroup.closure s : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_subgroup_closure, hs.image_twist h]
theorem DefinedOver.sup (hG : DefinedOver K (G : Set X)) (hH : DefinedOver K (H : Set X)) :
    DefinedOver K ((G ⊔ H : Subgroup X) : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_subgroup_sup, hG.twist_subgroup h, hH.twist_subgroup h]
theorem DefinedOver.commutator (hG : DefinedOver K (G : Set X)) (hH : DefinedOver K (H : Set X)) :
    DefinedOver K ((⁅G, H⁆ : Subgroup X) : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_commutator, hG.twist_subgroup h, hH.twist_subgroup h]
theorem definedOver_iSup {ι : Sort*} {G : ι → Subgroup X}
    (h : ∀ i, DefinedOver K (G i : Set X)) :
    DefinedOver K ((⨆ i, G i : Subgroup X) : Set X) :=
  definedOver_subgroup_iff.mpr fun σ hσ => ((twistSubgroupOrderIso σ).map_iSup G).trans
    (iSup_congr fun i => (h i).twist_subgroup hσ)
theorem DefinedOver.normalizer (hs : DefinedOver K s) :
    DefinedOver K (Subgroup.normalizer s : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_normalizer, hs.image_twist h]
theorem DefinedOver.centralizer (hs : DefinedOver K s) :
    DefinedOver K (Subgroup.centralizer s : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_centralizer, hs.image_twist h]
theorem DefinedOver.subgroupCenter (hG : DefinedOver K (G : Set X)) :
    DefinedOver K (subgroupCenter G : Set X) :=
  hG.inf hG.centralizer
end
variable [Preaffine X] [Preaffine Y]
omit [Group X] in
theorem ZConnected.image_twist [RationalFrame X] (hs : ZConnected s) (σ : GalC) :
    ZConnected (twist σ '' s) := by
  let := zariski X
  exact hs.isConnected.image _ (zariski_continuous_twist σ).continuousOn
section
variable [TwistMul X] [RationalFrame X]
theorem ZClosed.twist_subgroup (hG : ZClosed (G : Set X)) (σ : GalC) :
    ZClosed ((twist σ G : Subgroup X) : Set X) :=
  hG.image_twist σ
theorem ZConnected.twist_subgroup (hG : ZConnected (G : Set X)) (σ : GalC) :
    ZConnected ((twist σ G : Subgroup X) : Set X) :=
  hG.image_twist σ
theorem twist_zSubgroupClosure (σ : GalC) (s : Set X) :
    twist σ (zSubgroupClosure s) = zSubgroupClosure (twist σ '' s) := by
  apply le_antisymm _ (zSubgroupClosure_minimal (image_mono (subset_zSubgroupClosure s))
    ((zClosed_zSubgroupClosure s).twist_subgroup σ))
  rw [twist_subgroup_le, zSubgroupClosure_le_iff ((zClosed_zSubgroupClosure _).twist_subgroup _)]
  intro x hx
  rw [SetLike.mem_coe, mem_twist_subgroup]
  exact subset_zSubgroupClosure _ (mem_image_of_mem _ hx)
theorem DefinedOver.zSubgroupClosure (hs : DefinedOver K s) :
    DefinedOver K (zSubgroupClosure s : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_zSubgroupClosure, hs.image_twist h]
variable [RegularMul X] [RegularInv X]
theorem twist_zIdentityComponent (σ : GalC) (G : Subgroup X) :
    twist σ (zIdentityComponent G) = zIdentityComponent (twist σ G) := by
  have h (τ : GalC) (H : Subgroup X) :
      twist τ (zIdentityComponent H) ≤ zIdentityComponent (twist τ H) :=
    ((zConnected_zIdentityComponent H).twist_subgroup τ).le_zIdentityComponent
      (twist_subgroup_mono _ (zIdentityComponent_le H))
  apply le_antisymm (h σ G)
  simpa using twist_subgroup_mono σ (h σ.symm (twist σ G))
theorem DefinedOver.zIdentityComponent (hG : DefinedOver K (G : Set X)) :
    DefinedOver K (zIdentityComponent G : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_zIdentityComponent, hG.twist_subgroup h]
end
theorem zSubgroupClosureOver_le_iff (hc : ZClosed (G : Set X)) (hr : DefinedOver K (G : Set X)) :
    zSubgroupClosureOver K s ≤ G ↔ s ⊆ G :=
  ⟨fun h => (subset_zSubgroupClosureOver K s).trans h, fun h => zSubgroupClosureOver_minimal h hc hr⟩
theorem zSubgroupClosureOver_le_of_subset (h : s ⊆ zSubgroupClosureOver K t) :
    zSubgroupClosureOver K s ≤ zSubgroupClosureOver K t :=
  zSubgroupClosureOver_minimal h (zClosed_zSubgroupClosureOver K t) (definedOver_zSubgroupClosureOver K t)
theorem zSubgroupClosureOver_eq_of_subset (h : s ⊆ t) (h' : t ⊆ zSubgroupClosureOver K s) :
    zSubgroupClosureOver K s = zSubgroupClosureOver K t :=
  le_antisymm (zSubgroupClosureOver_mono K h) (zSubgroupClosureOver_le_of_subset h')
theorem zClosureOver_subset_zSubgroupClosureOver :
    zClosureOver K s ⊆ zSubgroupClosureOver K s :=
  zClosureOver_minimal (subset_zSubgroupClosureOver K s)
    (zClosed_zSubgroupClosureOver K s) (definedOver_zSubgroupClosureOver K s)
@[simp] theorem zSubgroupClosureOver_complex :
    zSubgroupClosureOver ℂ s = zSubgroupClosure s :=
  le_antisymm (zSubgroupClosureOver_minimal (subset_zSubgroupClosure s)
    (zClosed_zSubgroupClosure s) (definedOver_complex _)) (zSubgroupClosure_le_zSubgroupClosureOver ℂ s)
@[simp] theorem zSubgroupClosureOver_zSubgroupClosureOver :
    zSubgroupClosureOver K (zSubgroupClosureOver K s : Set X) = zSubgroupClosureOver K s :=
  (zSubgroupClosureOver_eq_of_subset (subset_zSubgroupClosureOver K s) (Subset.refl _)).symm
@[simp] theorem zSubgroupClosureOver_zClosureOver :
    zSubgroupClosureOver K (zClosureOver K s) = zSubgroupClosureOver K s :=
  (zSubgroupClosureOver_eq_of_subset subset_zClosureOver zClosureOver_subset_zSubgroupClosureOver).symm
@[simp] theorem zSubgroupClosureOver_zSubgroupClosure :
    zSubgroupClosureOver K (zSubgroupClosure s : Set X) = zSubgroupClosureOver K s :=
  (zSubgroupClosureOver_eq_of_subset (subset_zSubgroupClosure s)
    (zSubgroupClosure_le_zSubgroupClosureOver K s)).symm
@[simp] theorem zSubgroupClosureOver_closure :
    zSubgroupClosureOver K (Subgroup.closure s : Set X) = zSubgroupClosureOver K s := by
  rw [← zSubgroupClosureOver_zSubgroupClosure, zSubgroupClosure_closure, zSubgroupClosureOver_zSubgroupClosure]
@[simp] theorem zSubgroupClosureOver_zClosure :
    zSubgroupClosureOver K (zClosure s) = zSubgroupClosureOver K s := by
  rw [← zSubgroupClosureOver_zSubgroupClosure, zSubgroupClosure_zClosure, zSubgroupClosureOver_zSubgroupClosure]
public instance [Affine X] (K : Type) [Field K] [Algebra K ℂ] (s : Set X) :
    Affine (zSubgroupClosureOver K s) :=
  (zClosed_zSubgroupClosureOver K s).affine_subgroup
theorem zSubgroupClosureOver_anti_of_fixes (h : ∀ σ : GalC, Fixes σ L → Fixes σ K) :
    zSubgroupClosureOver L s ≤ zSubgroupClosureOver K s :=
  zSubgroupClosureOver_minimal (subset_zSubgroupClosureOver K s) (zClosed_zSubgroupClosureOver K s)
    (fun σ hσ => definedOver_zSubgroupClosureOver K s σ (h σ hσ))
theorem zSubgroupClosureOver_anti_range (h : range (algebraMap K ℂ) ⊆ range (algebraMap L ℂ)) :
    zSubgroupClosureOver L s ≤ zSubgroupClosureOver K s :=
  zSubgroupClosureOver_anti_of_fixes fun _ hσ => hσ.of_range_subset h
theorem zSubgroupClosureOver_anti [Algebra K L] [IsScalarTower K L ℂ] :
    zSubgroupClosureOver L s ≤ zSubgroupClosureOver K s :=
  zSubgroupClosureOver_anti_of_fixes fun _ hσ => hσ.of_tower K
section
variable [TwistMul X] [RationalFrame X]
theorem DefinedOver.zSubgroupClosureOver_eq (hs : DefinedOver K s) :
    zSubgroupClosureOver K s = Groups.zSubgroupClosure s :=
  le_antisymm (zSubgroupClosureOver_minimal (subset_zSubgroupClosure s)
    (zClosed_zSubgroupClosure s) hs.zSubgroupClosure) (zSubgroupClosure_le_zSubgroupClosureOver K s)
theorem zSubgroupClosureOver_eq :
    zSubgroupClosureOver K s = zSubgroupClosure (zClosureOver K s) := by
  rw [← definedOver_zClosureOver.zSubgroupClosureOver_eq, zSubgroupClosureOver_zClosureOver]
theorem zSubgroupClosureOver_eq_iUnion :
    zSubgroupClosureOver K s = zSubgroupClosure (⋃ σ : GalC, ⋃ (_ : Fixes σ K), twist σ '' s) := by
  rw [zSubgroupClosureOver_eq, zClosureOver, zSubgroupClosure_zClosure]
variable [RegularMul X] [RegularInv X]
theorem ZConnected.zSubgroupClosureOver (hs : ZConnected s) (h1 : 1 ∈ s) :
    ZConnected (zSubgroupClosureOver K s : Set X) :=
  zConnected_iff_le_zIdentityComponent.mpr (zSubgroupClosureOver_minimal
    (hs.subset_zIdentityComponent (subset_zSubgroupClosureOver K s) h1)
    (zClosed_zSubgroupClosureOver K s).zIdentityComponent
    (definedOver_zSubgroupClosureOver K s).zIdentityComponent)
end
theorem Regular.mapsTo_zSubgroupClosureOver {f : X →* Y} {u : Set Y}
    (hf : Regular f) (he : EquivariantOver K f) (h : MapsTo f s u) :
    MapsTo f (zSubgroupClosureOver K s) (zSubgroupClosureOver K u) :=
  (zSubgroupClosureOver_le_iff ((zClosed_zSubgroupClosureOver K u).comap hf)
    ((definedOver_zSubgroupClosureOver K u).comap he)).mpr
    (fun _ hx => subset_zSubgroupClosureOver K u (h hx))
theorem Regular.map_zSubgroupClosureOver_le {f : X →* Y}
    (hf : Regular f) (he : EquivariantOver K f) (s : Set X) :
    (zSubgroupClosureOver K s).map f ≤ zSubgroupClosureOver K (f '' s) :=
  (hf.mapsTo_zSubgroupClosureOver he (mapsTo_image _ _)).image_subset
theorem Regular.mapsTo_zSubgroupClosureOver_on {t : Set G} {u : Set Y} {f : G →* Y}
    (hf : Regular f) (he : RationalOn K f)
    (hc : ZClosed (G : Set X)) (hr : DefinedOver K (G : Set X))
    (h : MapsTo f t u) :
    MapsTo f (Subtype.val ⁻¹' (zSubgroupClosureOver K (Subtype.val '' t) : Set X))
      (zSubgroupClosureOver K u) := by
  have ht : zSubgroupClosureOver K (Subtype.val '' t) ≤
      ((zSubgroupClosureOver K u).comap f).map G.subtype :=
    zSubgroupClosureOver_minimal
      (image_subset_iff.mpr fun x hx => ⟨x, subset_zSubgroupClosureOver K u (h hx), rfl⟩)
      (hc.map_subtype ((zClosed_zSubgroupClosureOver K u).comap hf))
      ((definedOver_zSubgroupClosureOver K u).comap_on hr he)
  intro x hx
  obtain ⟨y, hy, hyx⟩ := ht hx
  have : y = x := Subtype.ext hyx
  subst y
  exact hy
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Groups.Group.Image
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set
variable {X Y : Type} [Preaffine X] [Group X] [Preaffine Y] [Group Y]
variable [Affine X] [ZFiniteType Y] [ZSeparated Y] [RegularMul Y] [RegularInv Y]
variable {G H : Subgroup X} {f : X →* Y}
theorem ZClosed.map (hG : ZClosed (G : Set X)) (hf : Regular f) :
    ZClosed (G.map f : Set Y) :=
  ZConstructible.zClosed_subgroup (hG.zConstructible.image hf)
theorem Regular.zClosed_monoidHom_range (hf : Regular f) :
    ZClosed (f.range : Set Y) :=
  ZConstructible.zClosed_subgroup hf.zConstructible_range
theorem Regular.zClosed_range_subgroup {f : G →* Y} (hf : Regular f)
    (hG : ZClosed (G : Set X)) :
    ZClosed (f.range : Set Y) :=
  have := hG.affine_subgroup
  hf.zClosed_monoidHom_range
theorem Regular.zClosure_range (hf : Regular f) :
    zClosure (range f) = range f :=
  hf.zClosed_monoidHom_range.zClosure_eq
theorem Regular.surjective_monoidHom (hf : Regular f)
    (hd : zClosure (range f) = univ) : Function.Surjective f :=
  range_eq_univ.mp (hf.zClosure_range.symm.trans hd)
open scoped Pointwise in
theorem ZClosed.sup_of_le_normalizer [RegularMul X] [RegularInv X]
    (hG : ZClosed (G : Set X)) (hH : ZClosed (H : Set X))
    (h : G ≤ Subgroup.normalizer (H : Set X)) :
    ZClosed ((G ⊔ H : Subgroup X) : Set X) := by
  apply ZConstructible.zClosed_subgroup
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ h]
  change ZConstructible (Set.image2 (· * ·) (G : Set X) (H : Set X))
  rw [← Set.image_prod]
  exact (hG.prod hH).zConstructible.image regular_mul
theorem Regular.map_zSubgroupClosure (hf : Regular f) (s : Set X) :
    (zSubgroupClosure s).map f = zSubgroupClosure (f '' s) :=
  le_antisymm (hf.map_zSubgroupClosure_le s) ((zSubgroupClosure_le_iff
    ((zClosed_zSubgroupClosure s).map hf)).mpr (image_mono (subset_zSubgroupClosure s)))
theorem Regular.image_zClosure_subgroup [RegularMul X] [RegularInv X]
    (hf : Regular f) (G : Subgroup X) :
    f '' zClosure (G : Set X) = zClosure (f '' (G : Set X)) := by
  rw [← coe_zSubgroupClosure, ← Subgroup.coe_map, hf.map_zSubgroupClosure,
    ← Subgroup.coe_map, coe_zSubgroupClosure]
theorem Regular.map_zSubgroupClosure_subgroup (hf : Regular f) (G : Subgroup X) :
    (zSubgroupClosure (G : Set X)).map f = zSubgroupClosure (G.map f : Set Y) :=
  hf.map_zSubgroupClosure _
section
variable [HasSigma X] [HasSigma Y] {K : Type} [Field K] [Algebra K ℂ]
theorem Regular.map_zSubgroupClosureOver (hf : Regular f)
    (he : EquivariantOver K f) (s : Set X) :
    (zSubgroupClosureOver K s).map f = zSubgroupClosureOver K (f '' s) :=
  le_antisymm (hf.map_zSubgroupClosureOver_le he s)
    ((zSubgroupClosureOver_le_iff ((zClosed_zSubgroupClosureOver K s).map hf)
      ((definedOver_zSubgroupClosureOver K s).map he)).mpr
        (image_mono (subset_zSubgroupClosureOver K s)))
theorem Regular.map_zSubgroupClosureOver_on {f : G →* Y}
    (hf : Regular f) (he : RationalOn K f) (hc : ZClosed (G : Set X))
    (hr : DefinedOver K (G : Set X)) (t : Set G) :
    ((zSubgroupClosureOver K (Subtype.val '' t)).subgroupOf G).map f =
      zSubgroupClosureOver K (f '' t) := by
  have := hc.affine_subgroup
  apply le_antisymm
  · exact (hf.mapsTo_zSubgroupClosureOver_on he hc hr (mapsTo_image _ _)).image_subset
  apply zSubgroupClosureOver_minimal
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, subset_zSubgroupClosureOver _ _ (mem_image_of_mem _ hx), rfl⟩
  · exact ((zClosed_zSubgroupClosureOver _ _).subgroupOf G).map hf
  · exact (definedOver_zSubgroupClosureOver _ _).map_on
      (zSubgroupClosureOver_minimal (image_subset_iff.mpr fun x _ => x.prop) hc hr) he
end
theorem Regular.map_zSubgroupClosure_on [RegularMul X] [RegularInv X] {f : G →* Y}
    (hf : Regular f) (hc : ZClosed (G : Set X)) (t : Set G) :
    ((zSubgroupClosure (Subtype.val '' t)).subgroupOf G).map f = zSubgroupClosure (f '' t) := by
  have := hc.affine_subgroup
  rw [← hf.map_zSubgroupClosure]
  congr 1
  change (zSubgroupClosure (G.subtype '' t)).subgroupOf G = zSubgroupClosure t
  rw [← (regular_subgroup_subtype G).map_zSubgroupClosure]
  exact Subgroup.comap_map_eq_self_of_injective G.subtype_injective _
variable [RegularMul X] [RegularInv X]
theorem Regular.map_zIdentityComponent (hf : Regular f) (hG : ZClosed (G : Set X)) :
    (zIdentityComponent G).map f = zIdentityComponent (G.map f) := by
  apply le_antisymm (hf.map_zIdentityComponent_le G)
  apply (hG.zIdentityComponent.map hf).zIdentityComponent_le
  rw [← Subgroup.relIndex_comap]
  exact ne_zero_of_dvd_ne_zero (zIdentityComponent_relIndex_ne_zero G)
    (Subgroup.relIndex_dvd_of_le_left _ (Subgroup.le_comap_map _ _))
theorem Regular.map_zIdentityComponent_top (hf : Regular f) :
    (zIdentityComponent ⊤).map f = zIdentityComponent f.range := by
  rw [hf.map_zIdentityComponent zClosed_subgroup_top, MonoidHom.range_eq_map]
theorem Regular.map_zIdentityComponent_range {f : G →* Y}
    (hf : Regular f) (hG : ZClosed (G : Set X)) :
    ((zIdentityComponent G).subgroupOf G).map f = zIdentityComponent f.range := by
  have := hG.affine_subgroup
  rw [← zIdentityComponent_top, hf.map_zIdentityComponent_top]
theorem Regular.zConnected_of_ker_range (hf : Regular f)
    (hk : ZConnected (f.ker : Set X)) (hr : ZConnected (f.range : Set Y)) :
    ZConnected (univ : Set X) := by
  change ZConnected ((⊤ : Subgroup X) : Set X)
  rw [zConnected_iff_zIdentityComponent,
    ← Subgroup.comap_map_eq_self (hk.le_zIdentityComponent le_top),
    hf.map_zIdentityComponent_top, hr.zIdentityComponent_eq]
  exact top_unique (fun x _ => ⟨x, rfl⟩)
theorem Regular.zConnected_subgroup_of_ker_range {f : G →* Y}
    (hf : Regular f) (hG : ZClosed (G : Set X))
    (hk : ZConnected (f.ker : Set G)) (hr : ZConnected (f.range : Set Y)) :
    ZConnected (G : Set X) :=
  have := hG.affine_subgroup
  zConnected_subgroup_iff.mp (hf.zConnected_of_ker_range hk hr)
theorem Regular.zConnected_map_iff (hf : Regular f) (hG : ZClosed (G : Set X))
    (hk : ZConnected ((f.ker ⊓ G : Subgroup X) : Set X)) :
    ZConnected (G.map f : Set Y) ↔ ZConnected (G : Set X) := by
  refine ⟨fun hr => (hf.monoidHom_restrict G).zConnected_subgroup_of_ker_range hG ?_ ?_,
    fun h => h.map hf⟩
  · simpa using hk.subgroupOf (inf_le_right (b := G))
  · simpa using hr
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Groups.Group.Descent
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set Function
variable {X Y : Type} [Preaffine X] [Preaffine Y]
noncomputable local instance _linst_8d60_ker_isPrime_1.{_su0, _su1, _su2} : ∀ {R : Type _su0} {S : Type _su1} {F : Type _su2} [inst : Semiring.{_su0} R] [inst_1 : Semiring.{_su1} S] [IsDomain.{_su1} S] [inst_3 : FunLike.{_su2 + 1, _su0 + 1, _su1 + 1} F R S] [inst_4 : RingHomClass.{_su2, _su0, _su1} F R S] (f : F), Ideal.IsPrime.{_su0} (RingHom.ker.{_su0, _su1, _su2} f) := @_root_.RingHom.ker_isPrime.{_su0, _su1, _su2}
section
variable [Affine X] [ZFiniteType Y]
private theorem coord_jacobson : IsJacobsonRing (coords X) :=
  isJacobsonRing_of_finiteType (A := ℂ)
theorem Regular.exists_zOpen_isSmoothAt [Nonempty Y] {f : X → Y} (hf : Regular f)
    (hd : zClosure (range f) = univ) :
    letI := hf.pullAlgebra
    ∃ s : Set X, ZOpen s ∧ s.Nonempty ∧ ∀ x ∈ s, Algebra.IsSmoothAt (coords Y) (RingHom.ker (point x)) := by
  let := hf.pullAlgebra
  have := coord_jacobson (X := X)
  have : Algebra.FinitePresentation (coords Y) (coords X) :=
    RingHom.finitePresentation_algebraMap.mp hf.pull_finitePresentation
  have h := nonempty_smoothLocus (R := coords Y) (S := coords X) (hf.injective_pull_iff.mpr hd)
  have ho : IsOpen (Algebra.smoothLocus (coords Y) (coords X)) := Algebra.isOpen_smoothLocus
  let := zariski X
  refine ⟨_, ho.preimage continuous_toSpec, ?_, fun x hx => hx⟩
  obtain ⟨p, hp, hm⟩ := nonempty_inter_closedPoints h ho.isLocallyClosed
  obtain ⟨x, hx⟩ := isMaximal_iff_ker_point.mp (p.isClosed_singleton_iff_isMaximal.mp hm)
  replace hx : toSpec x = p := PrimeSpectrum.ext hx
  exact ⟨x, show toSpec x ∈ _ from hx.symm ▸ hp⟩
end
section
variable [Group X] [Group Y] [RegularMul X] [RegularMul Y]
public def leftTranslation (a : X) : coords X ≃ₐ[ℂ] coords X :=
  AlgEquiv.ofAlgHom
    ((regular_const (y := a)).mul regular_id').pull
    ((regular_const (y := a⁻¹)).mul regular_id').pull
    (by
      apply AlgHom.ext; intro g
      exact Subtype.ext (funext fun x => congrArg g.val (inv_mul_cancel_left _ _)))
    (by
      apply AlgHom.ext; intro g
      exact Subtype.ext (funext fun x => congrArg g.val (mul_inv_cancel_left _ _)))
@[simp] theorem leftTranslation_apply (a : X) (g : coords X) (x : X) :
    (leftTranslation a g).val x = g.val (a * x) := rfl
theorem exists_leftTranslation_ideal [Affine X] {p q : Ideal (coords X)}
    (hp : p.IsMaximal) (hq : q.IsMaximal) :
    ∃ a, p = q.comap (leftTranslation a).toRingEquiv := by
  obtain ⟨x, rfl⟩ := isMaximal_iff_ker_point.mp hp
  obtain ⟨y, rfl⟩ := isMaximal_iff_ker_point.mp hq
  refine ⟨x * y⁻¹, Ideal.ext fun g => ?_⟩
  change g.val x = 0 ↔ g.val (x * y⁻¹ * y) = 0
  simp
variable [Affine X]
variable (X) in
theorem smooth_group : Algebra.Smooth ℂ (coords X) := by
  have := coord_jacobson (X := X)
  have : Algebra.FinitePresentation ℂ (coords X) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  apply smooth_of_homogeneous (algebraMap ℂ (coords X)).injective
  intro p q hp hq
  obtain ⟨a, ha⟩ := exists_leftTranslation_ideal hp hq
  exact ⟨RingEquiv.refl _, (leftTranslation a).toRingEquiv, (leftTranslation a).commutes, ha⟩
theorem Regular.smooth_of_dense [ZFiniteType Y] {f : X →* Y} (hf : Regular f)
    (hd : zClosure (range f) = univ) : hf.pull.toRingHom.Smooth := by
  let := hf.pullAlgebra
  have := coord_jacobson (X := X)
  have : Algebra.FinitePresentation (coords Y) (coords X) :=
    RingHom.finitePresentation_algebraMap.mp hf.pull_finitePresentation
  apply smooth_of_homogeneous (R := coords Y) (S := coords X) (hf.injective_pull_iff.mpr hd)
  intro p q hp hq
  obtain ⟨a, ha⟩ := exists_leftTranslation_ideal hp hq
  refine ⟨(leftTranslation (f a)).toRingEquiv, (leftTranslation a).toRingEquiv, fun g => ?_, ha⟩
  exact Subtype.ext (funext fun x => congrArg g.val (map_mul f a x))
theorem Regular.smooth_of_surjective [ZFiniteType Y] {f : X →* Y} (hf : Regular f)
    (hs : Surjective f) : hf.pull.toRingHom.Smooth :=
  hf.smooth_of_dense (by simp [range_eq_univ.mpr hs])
end
section
variable [Affine Y]
theorem Regular.faithfullyFlat_of_flat {f : X → Y} (hf : Regular f)
    (hs : Surjective f) (h : hf.pull.toRingHom.Flat) :
    hf.pull.toRingHom.FaithfullyFlat := by
  let := hf.pullAlgebra
  have : Module.Flat (coords Y) (coords X) := h
  change Module.FaithfullyFlat (coords Y) (coords X)
  constructor
  intro p hp
  obtain ⟨y, rfl⟩ := isMaximal_iff_ker_point.mp hp
  obtain ⟨x, rfl⟩ := hs y
  rw [Ideal.smul_top_eq_map, Ne, Submodule.restrictScalars_eq_top_iff]
  exact ne_top_of_le_ne_top (isMaximal_ker_point x).ne_top
    (Ideal.map_le_iff_le_comap.mpr (fun _ hz => hz))
variable [Affine X]
theorem Regular.faithfullyFlat_iff {f : X → Y} (hf : Regular f) :
    hf.pull.toRingHom.FaithfullyFlat ↔ Surjective f ∧ hf.pull.toRingHom.Flat := by
  refine ⟨fun h => ⟨?_, h.flat⟩, fun ⟨hs, h⟩ => hf.faithfullyFlat_of_flat hs h⟩
  rw [← range_eq_univ, hf.range_eq_preimage_toSpec,
    range_eq_univ.mpr (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp h).2, preimage_univ]
open scoped TensorProduct in
private theorem descent_aux (R S : Type) [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra R S] [IsScalarTower ℂ R S]
    [Algebra.FiniteType ℂ S] [IsReduced S] [Algebra.Smooth R S] [Module.FaithfullyFlat R S]
    (b : S)
    (h : ∀ u v : S →ₐ[ℂ] ℂ, (∀ a : R, u (algebraMap R S a) = v (algebraMap R S a)) → u b = v b) :
    b ∈ range (algebraMap R S) := by
  have : Algebra.FiniteType ℂ (S ⊗[R] S) := .trans (S := S) inferInstance inferInstance
  have := isReduced_of_smooth S (S ⊗[R] S)
  let i : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeLeft
  let j : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeRight
  apply (Algebra.IsEffective.of_faithfullyFlat R S b).mp
  apply eq_zero_of_forall_algHom ℂ ℂ
  intro φ
  change φ (i b - j b) = _
  rw [map_sub, sub_eq_zero]
  exact h (φ.comp (i.restrictScalars ℂ)) (φ.comp (j.restrictScalars ℂ)) fun a =>
    congrArg φ ((i.commutes a).trans (j.commutes a).symm)
theorem Regular.range_pull_of_smooth {f : X → Y} (hf : Regular f) (hs : Surjective f)
    (h : hf.pull.toRingHom.Smooth) (b : coords X) :
    b ∈ range hf.pull ↔ ∀ x x', f x = f x' → b.val x = b.val x' := by
  constructor
  · rintro ⟨a, rfl⟩ x x' hx
    exact congrArg a.val hx
  intro hb
  let := hf.pullAlgebra
  have := hf.pullAlgebra_tower
  have : Algebra.Smooth (coords Y) (coords X) := h
  have : Module.FaithfullyFlat (coords Y) (coords X) := hf.faithfullyFlat_of_flat hs h.flat
  apply descent_aux (coords Y) (coords X) b
  intro u v he
  obtain ⟨x, rfl⟩ := point_surjective u
  obtain ⟨x', rfl⟩ := point_surjective v
  exact hb x x' (point_injective (AlgHom.ext he))
theorem Regular.of_comp_smooth {Z : Type} [Preaffine Z] {f : X → Y} {g : Y → Z}
    (hf : Regular f) (hs : Surjective f) (h : hf.pull.toRingHom.Smooth)
    (hg : Regular (g ∘ f)) : Regular g := by
  intro b hb
  obtain ⟨a, ha⟩ := (hf.range_pull_of_smooth hs h ⟨_, hg hb⟩).mpr
    (fun _ _ hx => congrArg (b ∘ g) hx)
  have he : a.val = b ∘ g := hs.injective_comp_right (congrArg Subtype.val ha)
  rw [← he]
  exact a.prop
end
section
variable [Group X] [Group Y] [RegularMul X] [RegularMul Y] [Affine X] [Affine Y]
theorem Regular.faithfullyFlat_of_surjective {f : X →* Y} (hf : Regular f)
    (hs : Surjective f) : hf.pull.toRingHom.FaithfullyFlat :=
  hf.faithfullyFlat_of_flat hs (hf.smooth_of_surjective hs).flat
theorem Regular.of_comp_surjective {Z : Type} [Preaffine Z] {f : Y → Z}
    (q : X →* Y) (hq : Regular q) (hs : Surjective q) (hf : Regular (f ∘ q)) :
    Regular f :=
  hq.of_comp_smooth hs (hq.smooth_of_surjective hs) hf
theorem Regular.symm_mulEquiv {f : X ≃* Y} (hf : Regular f) : Regular f.symm :=
  Regular.of_comp_surjective f.toMonoidHom hf f.surjective
    (regular_id.congr fun x => (f.symm_apply_apply x).symm)
theorem Regular.range_pull_iff_of_surjective {f : X →* Y} (hf : Regular f) (hs : Surjective f)
    (b : coords X) :
    b ∈ range hf.pull ↔ ∀ x : X, ∀ k ∈ f.ker, b.val (x * k) = b.val x := by
  rw [hf.range_pull_of_smooth hs (hf.smooth_of_surjective hs)]
  refine ⟨fun h x k (hk : f k = 1) => h _ _ (by rw [map_mul, hk, mul_one]), ?_⟩
  intro h x x' he
  simpa using h x' (x'⁻¹ * x) (show f _ = 1 by simp [he])
variable {Z : Type} [Preaffine Z] [Group Z]
theorem Regular.liftOfSurjective {f : X →* Y} (hf : Regular f) (hs : Surjective f)
    {g : X →* Z} (hg : Regular g) (h : f.ker ≤ g.ker) :
    Regular (f.liftOfSurjective hs ⟨g, h⟩) :=
  Regular.of_comp_surjective f hf hs (hg.congr fun x =>
    (f.liftOfRightInverse_comp_apply _ (rightInverse_surjInv hs) ⟨g, h⟩ x).symm)
theorem Regular.exists_factor {f : X →* Y} (hf : Regular f) (hs : Surjective f)
    {g : X →* Z} (hg : Regular g) (h : f.ker ≤ g.ker) :
    ∃ k : Y →* Z, Regular k ∧ k.comp f = g :=
  ⟨_, hf.liftOfSurjective hs hg h, f.liftOfRightInverse_comp _ (rightInverse_surjInv hs) ⟨g, h⟩⟩
variable [RegularInv Y]
theorem Regular.range_pull_iff {f : X →* Y} (hf : Regular f) (b : coords X) :
    b ∈ range hf.pull ↔ ∀ x : X, ∀ k ∈ f.ker, b.val (x * k) = b.val x := by
  constructor
  · rintro ⟨a, rfl⟩ x k (hk : f k = 1)
    exact congrArg a.val (show f (x * k) = f x by rw [map_mul, hk, mul_one])
  intro h
  have := hf.zClosed_monoidHom_range.affine_subgroup
  obtain ⟨a, rfl⟩ := (hf.monoidHom_rangeRestrict.range_pull_iff_of_surjective
    f.rangeRestrict_surjective b).mpr fun x k hk => h x k (congrArg Subtype.val hk)
  obtain ⟨a, rfl⟩ := zInducing_subtype_val.surjective_pull a
  exact ⟨a, rfl⟩
theorem Regular.zInducing_of_injective {f : X →* Y} (hf : Regular f) (hi : Injective f) :
    ZInducing f := by
  refine hf.zInducing_iff.mpr fun b => (hf.range_pull_iff b).mpr ?_
  intro x k hk
  rw [show k = 1 from hi ((show f k = 1 from hk).trans (map_one f).symm), mul_one]
end
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Exponential.Displacement.CharacterInputs
section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Groups
private theorem inputs (ι : Type) [Fintype ι] [DecidableEq ι] : CharacterGroupInputs ι where
  equations _ _ _ := mem_zClosureOver_iff_GLRelations.mpr
  powers G hg hc hd n hn := by
    have reg : Regular (fun x : Matrix.GeneralLinearGroup ι ℂ => x ^ n) := regular_id.pow n
    apply (hc.subset_zClosure_image_pow hn.ne').trans
    rw [← reg.zClosure_image_zClosure (s := {x | x ∈ G ∧ IsRationalPoint qbar x})]
    exact zClosure_mono (Set.image_mono (hg.zClosure_isRationalPoint hd).ge)
  closure_subgroup H := ⟨_,coe_zSubgroupClosure H⟩
  fst_closed _ h := h.map regular_monoidHom_fst
  descend H G f g hh hG hf hg hs hk := by
    have := hh.affine_subgroup
    have := hG.affine_subgroup
    obtain ⟨k,hreg,rfl⟩ := hf.exists_factor hs hg hk
    exact ⟨k,hreg,fun _ => rfl⟩
theorem CharacterInputs.assemblyStep : CharacterInputs where
  groups := inputs
  uncountable σ := show ¬ Countable σ.S from not_countable
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end

-- Drive.Closure
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive
namespace Block
open Matrix MatrixApprox
variable {K : IntermediateField ℚ ℂ} {ι I : Type} {κ : I → Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq I] [Fintype I]
variable [∀ i, DecidableEq (κ i)] [∀ i, Fintype (κ i)]
variable {n A : ℕ}
variable (e : (Σ i, κ i) ≃ ι) (V : ∀ i, Vertex K (κ i))
    (p : ℕ) (D : ∀ i, Deck K (κ i) n)
public abbrev deck : Deck K ι n where
  H := ∀ i, (D i).H
  frame h := AGL.block e (fun i => (D i).frame (h i))
  gal :=
    { toFun := fun σ => Equiv.piCongrRight (fun i => (D i).gal σ)
      map_one' := by simp; rfl
      map_mul' := by intros; simp; rfl }
  move a := Equiv.piCongrRight (fun i => (D i).move (fun j => a (e ⟨i,j⟩)))
  threshold := Finset.univ.sup (fun i => (D i).threshold)
  tile B h := AGL.block e (fun i => (D i).tile (p*B) (h i))
lemma center (B : ℕ) (h : (deck e p D).H) :
    (deck e p D).center B h = AGL.block e (fun i => (D i).center (p*B) (h i)) := by
  unfold Deck.center
  simp only [deck, AGL.map_block]
  rw [← map_inv, ← map_mul]
  rfl
lemma widen {x : ℕ} (p : ℕ) (hx : 2 ≤ x*A) :
    x * (p*A) ≤ (x*A)^(p+1) := by
  rw [mul_left_comm]
  exact two_pow_expand p hx
lemma enlarged {p : ℕ} (hp : 1 ≤ p) (A : ℕ) : A ≤ p*A :=
  Nat.le_mul_of_pos_left _ hp
variable {V p D} {c : I → ℕ} {C : ℕ}
omit [DecidableEq I] in
lemma single_cost (h : (p+1) * (∑ i, c i) ≤ C) (i : I) :
    (p+1) * c i ≤ C := by
  apply le_trans _ h
  exact Nat.mul_le_mul_left _ (Finset.single_le_sum (f := c) (by simp) (Finset.mem_univ i))
lemma good [NeZero n] (hp : 1 ≤ p) (hA : 2 ≤ A)
    (h : ∀ i, (D i).Good (V i) (c i) (p*A))
    (hc : (p+1) * (∑ i, c i) ≤ C) :
    (deck e p D).Good (Vertex.block e V) C A where
  card := by
    have hbase := hA.trans (enlarged (NeZero.pos n) A)
    change Fintype.card (∀ i, (D i).H) ≤ _
    rw [Fintype.card_pi]
    calc
      _ ≤ ∏ i, (n*(p*A))^(c i) := Finset.prod_le_prod' (fun i _ => (h i).card)
      _ ≤ _ := by
        rw [Finset.prod_pow_eq_pow_sum]
        exact exp_expand (by omega) (widen p hbase) hc
  small := by
    intro B hB hBA k z
    change ((AGL.block e (fun i => (D i).tile (p*B) (k i))).coord z).natAbs ≤ _
    obtain hz|⟨i, y, hz⟩ := AGL.coord_block (R := ℤ) e z
    · rw [hz]; simp
    rw [hz]
    exact ((h i).small (hB.trans (enlarged hp B)) (Nat.mul_le_mul_left p hBA) _ _).trans
      (exp_expand (by omega) (two_pow_expand p hB) (single_cost hc i))
  frame_gal := by
    intro σ k
    rw [Vertex.block_galMod, ← AGL.block_linear]
    simp only [deck]
    rw [← map_mul]
    exact congrArg (AGL.block e) (funext fun i => (h i).frame_gal σ (k i))
  frame_move := by
    intro a k
    rw [AGL.shift_eq_block e]
    simp only [deck]
    rw [← map_mul]
    exact congrArg (AGL.block e)
      (funext fun i => (h i).frame_move (fun j => a (e ⟨i,j⟩)) (k i))
  move_add := by
    intro a b
    apply Equiv.ext
    intro k
    funext i
    exact DFunLike.congr_fun ((h i).move_add (fun j => a (e ⟨i,j⟩)) (fun j => b (e ⟨i,j⟩)))
      (k i)
lemma threshold_le {m : ℕ} :
    (deck e p D).threshold ≤ m ↔ ∀ i, (D i).threshold ≤ m := by
  simp [deck]
variable {J : Type} [DecidableEq J] [Fintype J] {d m : ℕ}
    {ρ : AGL ι ℂ →* Matrix J J ℂ}
variable (p D) (i : I)
public def split : (deck e p D).State m J ≃
    (D i).State m J × (∀ k : {k // k ≠ i}, (D k).H) :=
  (Equiv.prodCongr
    ((Equiv.prodCongr (Equiv.piSplitAt i (fun k => (D k).H)) (.refl _)).trans
      (prodRightComm ..)) (.refl _)).trans (prodRightComm ..)
omit [DecidableEq J] [Fintype J] in
lemma entry {R : Type*} [Zero R] (M : Matrix ((D i).State m J) ((D i).State m J) R)
    (h' : (deck e p D).H) (b' j') (h : (deck e p D).H) (b j) :
    withSpectator (split e p D i) M ((h', b'), j') ((h, b), j) =
      if ∀ k, k ≠ i → h' k = h k then M ((h' i, b'), j') ((h i, b), j) else 0 := by
  rw [withSpectator_apply]
  exact if_congr (Iff.intro
      (fun hy k hk => congrFun hy ⟨k,hk⟩)
      (fun hy => funext fun k => hy k k.property))
    rfl rfl
variable {e p D i}
omit [DecidableEq J] [Fintype J] in
lemma covariant {M : Matrix ((D i).State m J) ((D i).State m J) qbar}
    (hM : (D i).Invariant M) :
    Covariant (Deck.terminal (deck e p D) (Vertex.block e V)) (Deck.terminal (deck e p D) (Vertex.block e V)) (withSpectator (split e p D i) M) := by
  rintro σ ⟨⟨h', b'⟩, j'⟩ ⟨⟨h, b⟩, j⟩
  have aux (u v) (k) : ((deck e p D)).gal σ u k = ((deck e p D)).gal σ v k ↔ u k = v k :=
    ((D k).gal σ).injective.eq_iff
  change _ = withSpectator _ _ ((((deck e p D)).gal σ h', b'), j') ((((deck e p D)).gal σ h, b), j)
  rw [entry, entry]
  simp only [aux]
  split
  · exact hM σ (h' i) _ _ (h i) _ _
  · exact map_zero _
lemma localized {B : ℕ} {M : Matrix ((D i).State m J) ((D i).State m J) ℂ}
    (hM : (D i).Localizes (V i) (ρ.comp (AGL.onBlock e i)) (p*B) M) :
    Localized ρ (Deck.terminal (deck e p D) (Vertex.block e V)) (Deck.terminal (deck e p D) (Vertex.block e V)) B (withSpectator (split e p D i) M) := by
  rintro ⟨h', b'⟩ ⟨h, b⟩
  by_cases hs : ∀ k, k ≠ i → h' k = h k
  · obtain ⟨z, hz, hz'⟩ := hM (h' i) b' (h i) b
    refine ⟨z, fun hne => ?_, ?_⟩
    · rw [center, center]
      congr 1
      funext k
      rcases eq_or_ne k i with rfl|hki
      · exact hz hne
      · simp [hs k hki]
    · have ht : ((deck e p D)).tile B h' * (((deck e p D)).tile B h)⁻¹ =
          AGL.onBlock e i ((D i).tile (p*B) (h' i) * ((D i).tile (p*B) (h i))⁻¹) := by
        simp only [deck, AGL.onBlock_eq, ← map_inv, ← map_mul]
        congr 1
        funext k
        rcases eq_or_ne k i with rfl|hki
        · simp
        · simp [hs k hki, hki]
      rw [relative_terminal, ht, Vertex.onBlock_dR]
      ext j' j
      rw [Mobile.Layout.blk_apply, entry, if_pos hs]
      exact hz' _ _
  · refine ⟨0, by simp, ?_⟩
    ext
    rw [Mobile.Layout.blk_apply, entry, if_neg hs, zero_smul]
    rfl
lemma move_part (hm : ∀ k, (D k).move 0 = 1)
    (a : Cube ι A) (h' h : ((deck e p D)).H) :
    h' = ((deck e p D)).move (a.part e i) h ↔
      (∀ k, k ≠ i → h' k = h k) ∧ h' i = (D i).move (a.project e i).1 (h i) := by
  let g := ((deck e p D)).move (a.part e i) h
  have hg (k) : g k = (D k).move ((Pi.single i (a.project e i).1 : ∀ k, κ k → ℤ) k) (h k) := by
    change (D k).move (fun j => a.part e i (e ⟨k,j⟩)) (h k) = _
    simp only [Cube.part, AGL.vecBlock_apply]
  have hi : g i = (D i).move (a.project e i).1 (h i) := by simp [hg]
  have hk : ∀ k, k ≠ i → g k = h k := fun k hki => by simp [hg, hki, hm]
  change h' = g ↔ _
  constructor
  · rintro rfl; exact ⟨hk, hi⟩
  · rintro ⟨hs, hi'⟩
    funext k
    by_cases hki : k = i
    · rw [hki, hi, hi']
    · rw [hs k hki, hk k hki]
variable (e V p D ρ i)
lemma ideal (hm : ∀ k, (D k).move 0 = 1) (a : Cube ι A) :
    aimed ρ (Deck.terminal (deck e p D) (Vertex.block e V)) (Deck.terminal (deck e p D) (Vertex.block e V)) m (((deck e p D)).shift (a.part e i)) =
      withSpectator (split e p D i)
        ((D i).ideal (V i) (ρ.comp (AGL.onBlock e i)) m (a.project e i).1) := by
  rw [aimed_shift]
  ext ⟨⟨h', b'⟩, j'⟩ ⟨⟨h, b⟩, j⟩
  rw [entry]
  simp only [Deck.ideal, of_apply, move_part hm, and_assoc, Cube.shift_part,
    Vertex.onBlock_dR, MonoidHom.comp_apply, ite_and]
variable {e V p D ρ}
omit [DecidableEq ι] [Fintype ι] [Fintype I]
    [∀ i, DecidableEq (κ i)] [∀ i, Fintype (κ i)] in
lemma part_bound (a : Cube ι A) (x : ι) : (a.part e i x).natAbs ≤ A := by
  obtain ⟨⟨k,j⟩, rfl⟩ := e.surjective x
  rw [Cube.part, AGL.vecBlock_apply]
  rcases eq_or_ne k i with rfl|h
  · rw [Pi.single_eq_same]
    exact (a.project e k).2 j
  · simp [h]
lemma run_one {H : ℝ} {cost : ℕ} (eng : Engine (Vertex.block e V) (deck e p D) ρ p A m H)
    (hm : ∀ k, (D k).move 0 = 1)
    (hsize : ∀ a : Cube ι A, MatSmall ((m : ℝ)-1) (ρ (((Vertex.block e V)).dR (AGL.shift a.1))))
    (hcost : cost * m * Real.log ((n : ℝ) * d * ↑(p*A)) ≤ H)
    (g : Gate (V i) (D i) (ρ.comp (AGL.onBlock e i)) p cost (p*A) d m) :
    eng.Shifts 1 (fun a => a.part e i) := by
  let f (a : Cube ι A) : Cube (κ i) (p*A) :=
    ⟨(a.project e i).1, fun j => ((a.project e i).2 j).trans (enlarged eng.p_one A)⟩
  refine eng.atom (fun a => withSpectator (split e p D i) (g.mat (f a)))
    (fun _ => covariant (g.invariant _)) ?_ ?_ ?_ ?_
  · apply withSpectator_height
    exact ((matHeight_iff (A := g.mat)).mpr (g.height.trans hcost)).precomp f
  · intro a
    exact hsize ⟨_, part_bound i a⟩
  · intro a
    rw [ideal _ _ _ _ _ _ hm, withSpectator_map _ _ _ (map_zero _)]
    exact withSpectator_ref _ (g.ref (f a))
  · intro a B hB hBA ha
    have h := enlarged eng.p_one B
    obtain ⟨L, hL, hL'⟩ := g.loc (f a) (hB.trans h) (Nat.mul_le_mul_left p hBA)
      (fun j => (ha (e ⟨i,j⟩)).trans h)
    refine ⟨_, localized hL, ?_⟩
    rw [withSpectator_map _ _ _ (map_zero _)]
    apply withSpectator_loc
    simpa only [Nat.cast_mul] using hL'
lemma run_all {Q : Prop} [NeZero n]
    (s : Scale n d A C m) (hc : (p+1) * (∑ i, c i) ≤ C)
    (hsize : ∀ a : Cube ι A, MatSmall ((m : ℝ)-1) (ρ (((Vertex.block e V)).dR (AGL.shift a.1))))
    (works : ∀ i, (D i).Works (V i) Q p (c i) (p*A))
    (ht : ((deck e p D)).threshold ≤ m) (hρ : SmallRep d ρ)
    (eng : Engine (Vertex.block e V) (deck e p D) ρ p A m (budget n d A C m)) :
    eng.Shifts ((1+1) * Fintype.card I) (fun a => a.1) := by
  simp_rw [show (fun a : Cube ι A => a.1) = (fun a => ∑ i, a.part e i) from
    funext fun a => (a.sum_part e).symm]
  refine Engine.shifts_sum (u := fun i a => a.part e i) (fun i => ?_)
  have hy := widen p s.two
  have hi := single_cost hc i
  obtain ⟨g⟩ := (works i).gate s.d_ge (s.expand hy hi) ((threshold_le e).mp ht i)
    (hρ.onBlock e i)
  refine run_one i eng ?_ hsize ?_ g
  · intro k
    simpa using ((works k).move_add 0 0).symm
  · have hn := s.n_ge
    have hd := s.d_ge
    have ha := s.a_ge
    have hp := eng.p_one
    exact s.pay (by positivity) (by exact_mod_cast hy) hi
theorem ready (e : (Σ i, κ i) ≃ ι) (V : ∀ i, Vertex K (κ i)) {Q : Prop}
    (hv : ∀ i, (V i).Ready Q) :
    (Vertex.block e V).Ready Q := by
  apply ready_of_runs ((1+1) * Fintype.card I)
  intro p hp
  choose c _ hc using fun i => hv i p
  obtain ⟨f, _, hf⟩ := (Vertex.block e V).bound_shift
  obtain ⟨t, ht⟩ := exists_nat_gt f
  let C := max ((p+1) * (∑ i, c i)) (t+2)
  have hleft : (p+1) * (∑ i, c i) ≤ C := le_max_left _ _
  have hright : t+2 ≤ C := le_max_right _ _
  refine ⟨C, by omega, ?_⟩
  intro n A _ hn hA
  choose D hd using fun i => hc i hn (hA.trans (enlarged hp A))
  refine ⟨deck e p D, good e hp hA (fun i => (hd i).toGood) hleft, ?_, ?_⟩
  · intro hQ
    exact Nat.eq_zero_of_le_zero ((threshold_le e).mpr fun i => ((hd i).quant hQ).le)
  · intro J _ _ ρ d m s hm hρ eng
    exact run_all s hleft (fun a => (hf hρ a).mono (s.shift_room ht.le hright)) hd hm hρ eng
end Block
theorem assemblyStepClosure : Closure :=
  closure_of_block (fun e V => Block.ready e V)
end OAI.NumberTheory.Transcendence.Drive
end
end
end

theorem OMA.solution : OMA.R_mo_281938_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  have hClosure : OAI.NumberTheory.Transcendence.Drive.Closure :=
    @OAI.NumberTheory.Transcendence.Drive.assemblyStepClosure
  have hCharacterInputs : OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs :=
    @OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs.assemblyStep
  have hCancelToChar : OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar :=
    @OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar.assemblyStep
      hCharacterInputs
  exact ⟨hClosure, hCancelToChar⟩
