import OMAStatements.S_mo_290955

-- Reduction mo-290955.R1 of Are smooth specializations of smooth hypersurfaces again hypersurfaces
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_290955_R1

open MvPolynomial Module
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_mo_290955
open scoped DirectSum

noncomputable section

-- Geometric input on the family. The intended ring is the full section
-- ring of the limit of the hyperplane class. For the polarization see
-- Ottem and Schreieder, arXiv 1810.12711, Lemma 6.1(c). For regularity
-- one can seek divisibility by d of degrees of cycles below the middle
-- dimension, then apply this to successive intersections of degree d.
def H1 : Prop :=
  ∀ (d n : ℕ), d.Prime → 4*d+2 ≤ n →
    ∀ (F : MvPolynomial (Fin (n+1)) ℂ) (hF : F.IsHomogeneous d),
      F ≠ 0 → Smooth (hypersurfaceToSpec F hF) →
    ∀ (Y : Scheme.{0}) (f : Y ⟶ specPowerSeries), Smooth f → IsProper f →
      Nonempty (Over.mk (pullback.snd f genericPoint) ≅ Over.mk
        (pullback.snd (hypersurfaceToSpec F hF) specLaurentToSpecC)) →
      IsProjectiveOverC (pullback.snd f specialPoint) →
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra ℂ A)
      (𝒜 : ℕ → Submodule ℂ A) (_ : GradedAlgebra 𝒜),
      Algebra.FiniteType ℂ A ∧ (∀ j, FiniteDimensional ℂ (𝒜 j)) ∧
      (∀ a ∈ 𝒜 0, ∃ c, algebraMap ℂ A c = a) ∧
      Nonempty (Over.mk (pullback.snd f specialPoint) ≅ Over.mk (Proj.toSpecZero 𝒜 ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (𝒜 0))))) ∧
      (∀ j, finrank ℂ (𝒜 j) + (if d ≤ j then finrank ℂ (polyGrading n (j-d)) else 0) =
        finrank ℂ (polyGrading n j)) ∧
      (∀ w : A →ₐ[ℂ] ℂ, (∃ i > 0, ∃ a ∈ 𝒜 i, w a ≠ 0) →
        ∃ r > 0, ∃ a ∈ 𝒜 r, ∃ b ∈ 𝒜 (r+1), w a ≠ 0 ∧ w b ≠ 0 ∧
          Algebra.Smooth ℂ (Localization.Away a)) ∧
      (∀ x : Fin (n+1) → A, (∀ i, x i ∈ 𝒜 1) → LinearIndependent ℂ x →
        ∀ t : Finset (Fin (n+1)), t.card < 2*d → ∀ i ∉ t, ∀ a : A,
          x i * a ∈ Ideal.span (x '' (t : Set (Fin (n+1)))) →
            a ∈ Ideal.span (x '' (t : Set (Fin (n+1)))))

-- Geometric input on a linear system with a base locus. On the graph
-- take H pulled back from the source and M from the target, and seek
-- m i = H^(n-1-i) M^i, k the image dimension, c the base codimension.
-- The last condition describes tangent directions in adapted coordinates
-- at a point of the cone over a largest base component.
def H2 : Prop :=
  ∀ (d n : ℕ), d.Prime → 4*d+2 ≤ n →
    ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
      (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜] [∀ j, FiniteDimensional ℂ (𝒜 j)],
      (∀ a ∈ 𝒜 0, ∃ c, algebraMap ℂ A c = a) →
      (∀ j, finrank ℂ (𝒜 j) + (if d ≤ j then finrank ℂ (polyGrading n (j-d)) else 0) =
        finrank ℂ (polyGrading n j)) →
      (∀ w : A →ₐ[ℂ] ℂ, (∃ i > 0, ∃ a ∈ 𝒜 i, w a ≠ 0) →
        ∃ r > 0, ∃ a ∈ 𝒜 r, ∃ b ∈ 𝒜 (r+1), w a ≠ 0 ∧ w b ≠ 0 ∧
          Algebra.Smooth ℂ (Localization.Away a)) →
      ¬ ((HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤
        (Ideal.span (𝒜 1 : Set A)).radical) →
      ∃ x : Fin (n+1) → A, (∀ i, x i ∈ 𝒜 1) ∧ LinearIndependent ℂ x ∧
      ∃ (k c : ℕ) (m : ℕ → ℕ) (t : Finset (Fin (n+1))),
        m 0 = d ∧ n+1 ≤ m k + k ∧ k < n ∧ 0 < c ∧
        (∀ i < k, m (i+1) ≤ m i) ∧ (c ≤ k → m c < m (c-1)) ∧
        (∀ i, i+2 ≤ k → m i * m (i+2) ≤ m (i+1)^2) ∧
        t.card + c ≤ n+d ∧
        ∃ a : A, Algebra.Smooth ℂ (Localization.Away a) ∧
          ∀ v : Fin (n+1) → ℂ, (∀ i ∈ t, v i = 0) →
            ∃ g : Localization.Away a →ₐ[ℂ] PowerSeries ℂ ⧸ (Ideal.span {PowerSeries.X} ^ 2),
              ∀ i, g (algebraMap A (Localization.Away a) (x i)) =
                Ideal.Quotient.mk _ (PowerSeries.X * PowerSeries.C (v i))

variable {A : Type} [CommRing A] [Algebra ℂ A] {n d : ℕ}

-- The regular sequence and first jet argument builds on the public note
-- by @magician-blue on mo-290955.
section Evaluation
variable {ι : Type} {j : ℕ} {p : MvPolynomial ι ℂ}

lemma wt (hp : p.IsHomogeneous j) (m) (hm : m ∈ p.support) :
    ∑ i ∈ m.support, m i = j := by
  rw [← Finsupp.degree_apply, Finsupp.degree_eq_weight_one]
  exact hp (mem_support_iff.mp hm)

lemma graded_eval (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜]
    {x : ι → A} (hx : ∀ i, x i ∈ 𝒜 1)
    (hp : p.IsHomogeneous j) : aeval x p ∈ 𝒜 j := by
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  apply Submodule.smul_mem
  rw [← wt hp m hm]
  exact SetLike.prod_mem_graded 𝒜 (fun i => m i) (fun i => x i ^ m i)
    (fun i _ => by simpa using SetLike.pow_mem_graded (m i) (hx i))

lemma scale_eval (hp : p.IsHomogeneous j) (t : A) (b : ι → A) :
    aeval (fun i => t * b i) p = t ^ j * aeval b p := by
  rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, wt hp m hm]
  ring
end Evaluation

-- Lift each first jet through order j+1. The coefficient of order j
-- in a homogeneous relation is its value on that tangent direction.
section Tangent
variable {ι : Type} {j : ℕ} {p : MvPolynomial ι ℂ} {x : ι → A}

lemma jets {B : Type} [CommRing B] [Algebra ℂ B] [Algebra.FormallySmooth ℂ B]
    (hp : p.IsHomogeneous j) (he : aeval x p = 0)
    (v : ι → ℂ) (f : A →ₐ[ℂ] B)
    (g : B →ₐ[ℂ] PowerSeries ℂ ⧸ (Ideal.span {PowerSeries.X} ^ 2))
    (hv : ∀ i, g (f (x i)) = Ideal.Quotient.mk _
      (PowerSeries.X * PowerSeries.C (v i))) : eval v p = 0 := by
  let t := (PowerSeries.X : PowerSeries ℂ)
  let I := Ideal.span {t}
  let J := I ^ (j+2)
  have hIJ : J ≤ I ^ 2 := Ideal.pow_le_pow_right (by omega : 2 ≤ j+2)
  let proj := Ideal.Quotient.factorₐ ℂ hIJ
  have hs : Function.Surjective proj := Ideal.Quotient.factor_surjective hIJ
  have hn : IsNilpotent (RingHom.ker proj) := by
    refine ⟨j+2, ?_⟩
    change RingHom.ker (Ideal.Quotient.factor hIJ) ^ (j+2) = ⊥
    rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, ← pow_mul]
    apply le_bot_iff.mp
    apply le_trans _ (Ideal.map_quotient_self J).le
    exact Ideal.map_mono (Ideal.pow_le_pow_right (by omega : j+2 ≤ 2*(j+2)))
  let u := (Algebra.FormallySmooth.liftOfSurjective g proj hs hn).comp f
  let q := Ideal.Quotient.mkₐ ℂ J
  have hrep : ∀ i, ∃ b : PowerSeries ℂ,
      u (x i) = q (t * b) ∧ PowerSeries.constantCoeff b = v i := by
    intro i
    obtain ⟨a,ha⟩ := Ideal.Quotient.mkₐ_surjective ℂ J (u (x i))
    have hv' : Ideal.Quotient.mk (I^2) a =
        Ideal.Quotient.mk (I^2) (t * PowerSeries.C (v i)) := by
      change proj (q a) = _
      rw [show q a = u (x i) from ha, AlgHom.comp_apply,
        Algebra.FormallySmooth.liftOfSurjective_apply]
      exact hv i
    have hdiv := Ideal.Quotient.eq.mp hv'
    rw [show I = Ideal.span {t} from rfl, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hdiv
    obtain ⟨r,hr⟩ := hdiv
    refine ⟨PowerSeries.C (v i) + t*r, ?_, by simp [t]⟩
    rw [← ha]
    apply congrArg q
    linear_combination hr
  choose b hb hc using hrep
  have hcomp : q.comp (aeval (fun i => t * b i)) = u.comp (aeval x) := by
    ext1 i
    simp [hb]
  have hh : q (t^j * aeval b p) = 0 := by
    rw [← scale_eval hp, ← AlgHom.comp_apply, hcomp, AlgHom.comp_apply, he, map_zero]
  have hm : t^j * aeval b p ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hh
  change t^j * aeval b p ∈ Ideal.span {t} ^ (j+2) at hm
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_add,
    mul_dvd_mul_iff_left (pow_ne_zero j PowerSeries.X_ne_zero)] at hm
  have hcoeff := PowerSeries.X_dvd_iff.mp ((dvd_pow_self t (by decide : 2 ≠ 0)).trans hm)
  let c : PowerSeries ℂ →ₐ[ℂ] ℂ :=
    { PowerSeries.constantCoeff with commutes' := fun z => PowerSeries.constantCoeff_C z }
  have hc' : c.comp (aeval b) = aeval v := by
    ext1 i
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    exact hc i
  rw [← aeval_eq_eval, ← hc', AlgHom.comp_apply]
  exact hcoeff

lemma in_span (s : Finset ι)
    (h : ∀ v : ι → ℂ, (∀ i ∈ s, v i = 0) → eval v p = 0) :
    p ∈ Ideal.span (X '' (s : Set ι)) := by
  classical
  let y := fun i : ι => if i ∈ s then 0 else (X i : MvPolynomial ι ℂ)
  have hy : aeval y p = 0 := by
    apply MvPolynomial.funext
    intro v
    have h' : (aeval v).comp (aeval y) = aeval (fun i => if i ∈ s then 0 else v i) := by
      ext1 i
      by_cases hi : i ∈ s <;> simp [y, hi]
    rw [map_zero, ← aeval_eq_eval, ← AlgHom.comp_apply, h', aeval_eq_eval]
    apply h
    intro i hi
    simp [hi]
  let I : Ideal (MvPolynomial ι ℂ) := Ideal.span (X '' (s : Set ι))
  let q := Ideal.Quotient.mkₐ ℂ I
  have hq : q.comp (aeval y) = q := by
    ext1 i
    rw [AlgHom.comp_apply, aeval_X]
    by_cases hi : i ∈ s
    · simp only [y, if_pos hi, map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_image_of_mem X hi))).symm
    · simp [y, hi]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q p = 0
  rw [← DFunLike.congr_fun hq p, AlgHom.comp_apply, hy, map_zero]
end Tangent

section Span
open DirectSum
variable {ι : Type} {j : ℕ} {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜]
    {x : ι → A}

lemma expand (hx : ∀ i, x i ∈ 𝒜 1)
    (s : Finset ι) (z : A) (hz : z ∈ Ideal.span (x '' (s : Set ι))) (j : ℕ) :
    ∃ r : ι → A, (∀ i, r i ∈ 𝒜 j) ∧
      (decompose 𝒜 z (1+j) : A) = ∑ i ∈ s, x i * r i := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty =>
    simp at hz
    subst z
    exact ⟨fun _ => 0, fun _ => (𝒜 j).zero_mem, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Ideal.mem_span_insert] at hz
    obtain ⟨a, u, hu, rfl⟩ := hz
    obtain ⟨r, hr, he⟩ := ih u hu
    refine ⟨Function.update r i (decompose 𝒜 a j : A), fun k => ?_, ?_⟩
    · by_cases hk : k = i
      · subst k
        simp
      · simpa [Function.update_of_ne hk] using hr k
    · rw [mul_comm a, decompose_add, DirectSum.add_apply, Submodule.coe_add,
        coe_decompose_mul_add_of_left_mem 𝒜 (hx i), he,
        Finset.sum_insert hi, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (show k ≠ i from fun h => hi (h ▸ hk))]

lemma const_span (hx : ∀ i, x i ∈ 𝒜 1)
    (s : Finset ι) (z : A) (hz : z ∈ Ideal.span (x '' (s : Set ι))) :
    (decompose 𝒜 z 0 : A) = 0 := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty => simp at hz; simp [hz]
  | @insert i s hi ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Ideal.mem_span_insert] at hz
    obtain ⟨a, u, hu, rfl⟩ := hz
    rw [mul_comm a, decompose_add, DirectSum.add_apply, Submodule.coe_add,
      coe_decompose_mul_of_left_mem_of_not_le 𝒜 (hx i) (by decide), ih u hu, add_zero]

lemma lift_span (hx : ∀ i, x i ∈ 𝒜 1)
    (s : Finset ι) (q : MvPolynomial ι ℂ) (hq : q.IsHomogeneous j)
    (h : aeval x q ∈ Ideal.span (x '' (s : Set ι)))
    (hbij : ∀ k ≤ j, Function.Bijective
      (fun p : homogeneousSubmodule ι ℂ k => (⟨aeval x p.val,
        graded_eval 𝒜 hx (show p.val.IsHomogeneous k from p.property)⟩ : 𝒜 k))) :
    q ∈ Ideal.span (X '' (s : Set ι)) := by
  classical
  cases j with
  | zero =>
    have hzero := const_span hx s _ h
    rw [decompose_of_mem_same 𝒜 (graded_eval 𝒜 hx hq)] at hzero
    have hq0 : q = 0 := congrArg Subtype.val
      ((hbij 0 le_rfl).injective (a₁ := ⟨q, hq⟩) (a₂ := 0)
        (Subtype.ext (hzero.trans (map_zero (aeval x)).symm)))
    rw [hq0]
    exact Ideal.zero_mem _
  | succ j =>
    obtain ⟨r, hr, he⟩ := expand hx s _ h j
    rw [add_comm, decompose_of_mem_same 𝒜 (graded_eval 𝒜 hx hq)] at he
    choose b hb using fun i => (hbij j (Nat.le_succ j)).surjective ⟨r i, hr i⟩
    let p : MvPolynomial ι ℂ := ∑ i ∈ s, X i * (b i).val
    have hp : p.IsHomogeneous (j+1) := by
      rw [add_comm]
      exact IsHomogeneous.sum _ _ _ fun i _ =>
        (isHomogeneous_X ℂ i).mul (show (b i).val.IsHomogeneous j from (b i).property)
    have hq' : q = p := by
      change (⟨q, hq⟩ : homogeneousSubmodule ι ℂ (j+1)).val =
        (⟨p, hp⟩ : homogeneousSubmodule ι ℂ (j+1)).val
      apply congrArg Subtype.val
      apply (hbij _ le_rfl).injective
      apply Subtype.ext
      change aeval x q = aeval x p
      unfold p
      rw [he, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, aeval_X, show aeval x (b i).val = r i from congrArg Subtype.val (hb i)]
    rw [hq']
    exact Ideal.sum_mem _ fun i hi =>
      Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_image_of_mem X hi))
end Span

-- Eliminate one generator at a time from the ideal containing a relation.
-- Regularity lets us cancel modulo the others. Lower degree bijectivity
-- transports the resulting identity back to the polynomial ring.
section Strip
variable {ι : Type} {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜]
    {x : ι → A} {j : ℕ}

lemma eval_span (s : Finset ι) (p : MvPolynomial ι ℂ)
    (hp : p ∈ Ideal.span (X '' (s : Set ι))) :
    aeval x p ∈ Ideal.span (x '' (s : Set ι)) := by
  have h := Ideal.mem_map_of_mem (aeval x) hp
  rwa [Ideal.map_span, Set.image_image, show (fun i => aeval x (X i)) = x from
    funext (aeval_X x)] at h

lemma strip (hx : ∀ i, x i ∈ 𝒜 1) (s : Finset ι)
    (hr : ∀ t : Finset ι, t ⊆ s → ∀ i ∈ s, i ∉ t → ∀ a : A,
      x i * a ∈ Ideal.span (x '' (t : Set ι)) → a ∈ Ideal.span (x '' (t : Set ι)))
    (hbij : ∀ k ≤ j, Function.Bijective
      (fun p : homogeneousSubmodule ι ℂ k => (⟨aeval x p.val,
        graded_eval 𝒜 hx (show p.val.IsHomogeneous k from p.property)⟩ : 𝒜 k)))
    (p : MvPolynomial ι ℂ) (hp : p.IsHomogeneous (1+j)) (he : aeval x p = 0)
    (hsp : p ∈ Ideal.span (X '' (s : Set ι))) : p = 0 := by
  classical
  let : GradedAlgebra (homogeneousSubmodule ι ℂ) := MvPolynomial.gradedAlgebra
  induction s using Finset.induction_on with
  | empty => simpa using hsp
  | @insert i s hi ih =>
    apply ih (fun t ht k hk => hr t (ht.trans (Finset.subset_insert i s)) k
      (Finset.mem_insert_of_mem hk))
    have hX : ∀ u : ι, X u ∈ homogeneousSubmodule ι ℂ 1 :=
      fun u => isHomogeneous_X ℂ u
    obtain ⟨r, hq, hsum⟩ := expand hX _ p hsp j
    rw [DirectSum.decompose_of_mem_same (homogeneousSubmodule ι ℂ)
      (show p ∈ homogeneousSubmodule ι ℂ (1+j) from hp), Finset.sum_insert hi] at hsum
    have ht : (∑ k ∈ s, X k * r k) ∈ Ideal.span (X '' (s : Set ι)) :=
      Ideal.sum_mem _ fun k hk => Ideal.mul_mem_right _ _
        (Ideal.subset_span (Set.mem_image_of_mem X hk))
    have hmem := eval_span (x := x) s _ ht
    rw [hsum, map_add, map_mul, aeval_X] at he
    have hprod := (Ideal.add_mem_iff_left _ hmem).mp
      (show x i * aeval x (r i) + _ ∈ Ideal.span (x '' (s : Set ι)) by
        rw [he]; exact Ideal.zero_mem _)
    have hv := hr s (Finset.subset_insert i s) i (Finset.mem_insert_self _ _) hi _ hprod
    rw [hsum]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _
      (lift_span hx s _ (show (r i).IsHomogeneous j from hq i) hv hbij)) ht
end Strip

section Pieces
variable {ι : Type} [Finite ι] {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜]
    {x : ι → A} {j : ℕ}

lemma finitePiece (ι : Type) [Finite ι] (j : ℕ) :
    FiniteDimensional ℂ (homogeneousSubmodule ι ℂ j) := by
  apply Submodule.finiteDimensional_of_le (S₂ := restrictTotalDegree ι ℂ j)
  intro p hp
  rw [mem_restrictTotalDegree]
  by_cases h : p = 0
  · simp [h]
  · exact ((show p.IsHomogeneous j from hp).totalDegree h).le

lemma bij_piece (hx : ∀ i, x i ∈ 𝒜 1) (j : ℕ) [FiniteDimensional ℂ (𝒜 j)]
    (hdim : finrank ℂ (𝒜 j) = finrank ℂ (homogeneousSubmodule ι ℂ j))
    (hinj : ∀ p : MvPolynomial ι ℂ, p.IsHomogeneous j → aeval x p = 0 → p = 0) :
    Function.Bijective (fun p : homogeneousSubmodule ι ℂ j => (⟨aeval x p.val,
        graded_eval 𝒜 hx (show p.val.IsHomogeneous j from p.property)⟩ : 𝒜 j)) := by
  let f : homogeneousSubmodule ι ℂ j →ₗ[ℂ] 𝒜 j :=
    ((aeval x).toLinearMap.comp (homogeneousSubmodule ι ℂ j).subtype).codRestrict _
      (fun p => graded_eval 𝒜 hx (show p.val.IsHomogeneous j from p.property))
  have hf : Function.Injective f := by
    intro p q he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hinj _ (show p.val - q.val ∈ homogeneousSubmodule ι ℂ j from
      Submodule.sub_mem _ p.property q.property)
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val he
  let := finitePiece ι j
  exact ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim.symm).mp hf⟩

lemma arc_impossible [Nontrivial A] [∀ j, FiniteDimensional ℂ (𝒜 j)] (hx : ∀ i, x i ∈ 𝒜 1) (s : Finset ι)
    (hr : ∀ t : Finset ι, t ⊆ s → ∀ i ∈ s, i ∉ t → ∀ a : A,
      x i * a ∈ Ideal.span (x '' (t : Set ι)) → a ∈ Ideal.span (x '' (t : Set ι)))
    {B : Type} [CommRing B] [Algebra ℂ B] [Algebra.FormallySmooth ℂ B]
    (f : A →ₐ[ℂ] B)
    (harc : ∀ v : ι → ℂ, (∀ i ∈ s, v i = 0) →
      ∃ g : B →ₐ[ℂ] PowerSeries ℂ ⧸ (Ideal.span {PowerSeries.X} ^ 2),
        ∀ i, g (f (x i)) = Ideal.Quotient.mk _ (PowerSeries.X * PowerSeries.C (v i)))
    (heq : ∀ k < d, finrank ℂ (𝒜 k) = finrank ℂ (homogeneousSubmodule ι ℂ k))
    (j : ℕ) (hj : j ≤ d) (p : MvPolynomial ι ℂ)
    (hp : p.IsHomogeneous j) (he : aeval x p = 0) : p = 0 := by
  induction j using Nat.strong_induction_on generalizing p with
  | h j ih =>
    cases j with
    | zero =>
      by_contra hn
      have hc := totalDegree_eq_zero_iff_eq_C.mp (hp.totalDegree hn)
      rw [hc, aeval_C] at he
      exact hn (hc.trans (by rw [(map_eq_zero_iff _ (algebraMap ℂ A).injective).mp he, map_zero]))
    | succ j =>
      apply strip hx s hr (j := j) _ p (by rwa [add_comm]) he
      · apply in_span
        intro v hv
        obtain ⟨g,hg⟩ := harc v hv
        exact jets hp he v f g hg
      · exact fun k hk => bij_piece hx k (heq k (by omega)) (ih k (by omega) (by omega))

omit [Finite ι] in
lemma relation (hx : ∀ i, x i ∈ 𝒜 1) (d : ℕ) [FiniteDimensional ℂ (𝒜 d)]
    (hdim : finrank ℂ (𝒜 d) < finrank ℂ (homogeneousSubmodule ι ℂ d)) :
    ∃ p : MvPolynomial ι ℂ, p.IsHomogeneous d ∧ p ≠ 0 ∧ aeval x p = 0 := by
  by_contra! h
  let f : homogeneousSubmodule ι ℂ d →ₗ[ℂ] 𝒜 d :=
    ((aeval x).toLinearMap.comp (homogeneousSubmodule ι ℂ d).subtype).codRestrict _
      (fun p => graded_eval 𝒜 hx (show p.val.IsHomogeneous d from p.property))
  apply hdim.not_ge
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  intro p q he
  apply Subtype.ext
  by_contra hn
  apply h (p.val - q.val) (show p.val - q.val ∈ homogeneousSubmodule ι ℂ d from
    Submodule.sub_mem _ p.property q.property) (sub_ne_zero.mpr hn)
  rw [map_sub, sub_eq_zero]
  exact congrArg Subtype.val he
end Pieces

-- A strict drop persists by log concavity until the image dimension.
-- The endpoint lower bound then controls the number of missing directions.
lemma tangent_bound {c k N : ℕ} {m : ℕ → ℕ} (h0 : m 0 = d)
    (hend : n+1 ≤ m k + k) (hk : k < n) (hc : 0 < c)
    (hmon : ∀ i < k, m (i+1) ≤ m i)
    (hd : c ≤ k → m c < m (c-1))
    (hlog : ∀ i, i+2 ≤ k → m i * m (i+2) ≤ m (i+1)^2)
    (hr : N+c ≤ n+d) : N ≤ 2*d := by
  have noninc : ∀ i j, i ≤ j → j ≤ k → m j ≤ m i := by
    intro i j h
    induction j, h using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j h ih => exact fun hj => (hmon j hj).trans (ih (by omega))
  have hmax := noninc 0 k (Nat.zero_le _) le_rfl
  by_cases h : c ≤ k
  · have hc' := noninc 0 (c-1) (Nat.zero_le _) (by omega)
    have drops : ∀ i, c ≤ i → i ≤ k →
        m i < m (i-1) ∧ m i + i + 1 ≤ d + c := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact fun _ => ⟨hd h, by have := hd h; omega⟩
      | succ i hci ih =>
        intro hik
        obtain ⟨hlt,hsum⟩ := ih (by omega)
        have hnext : m (i+1) < m i := by
          by_contra! hn
          have hpos : 0 < m i := by have := noninc i k (by omega) le_rfl; omega
          have hineq := hlog (i-1) (by omega)
          rw [show i-1+2 = i+1 by omega, show i-1+1 = i by omega, sq] at hineq
          exact (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt hpos)
            (Nat.mul_le_mul_left (m (i-1)) hn)).not_ge hineq
        exact ⟨by simpa using hnext, by omega⟩
    have := (drops k h le_rfl).2
    omega
  · omega

lemma degree_relation {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜]
    [∀ j, FiniteDimensional ℂ (𝒜 j)] {x : Fin (n+1) → A} (hx : ∀ i, x i ∈ 𝒜 1)
    (hdim : ∀ j, finrank ℂ (𝒜 j) + (if d ≤ j then
      finrank ℂ (homogeneousSubmodule (Fin (n+1)) ℂ (j-d)) else 0) =
      finrank ℂ (homogeneousSubmodule (Fin (n+1)) ℂ j)) :
    ∃ p : MvPolynomial (Fin (n+1)) ℂ, p.IsHomogeneous d ∧ p ≠ 0 ∧ aeval x p = 0 := by
  apply relation hx
  have h := hdim d
  rw [if_pos le_rfl, Nat.sub_self] at h
  let V := homogeneousSubmodule (Fin (n+1)) ℂ 0
  have : FiniteDimensional ℂ V := finitePiece _ _
  have hn : Nontrivial V := ⟨⟨⟨1,isHomogeneous_one _ _⟩, 0, fun he =>
    one_ne_zero (congrArg Subtype.val he : (1 : MvPolynomial (Fin (n+1)) ℂ) = 0)⟩⟩
  exact h ▸ Nat.lt_add_of_pos_right (Module.finrank_pos_iff.mpr hn)

-- Project from a point off a nonzero equation of degree d. The remaining
-- n forms then cut out the vertex set-theoretically in the base-free case.
section Parameters
variable {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜] [∀ j, FiniteDimensional ℂ (𝒜 j)]

lemma projection_center (hd : d.Prime)
    (hdim : ∀ j, finrank ℂ (𝒜 j) + (if d ≤ j then
      finrank ℂ (homogeneousSubmodule (Fin (n+1)) ℂ (j-d)) else 0) =
      finrank ℂ (homogeneousSubmodule (Fin (n+1)) ℂ j)) :
    ∃ x : Fin (n+1) → A, (∀ i, x i ∈ 𝒜 1) ∧ LinearIndependent ℂ x ∧
      𝒜 1 ≤ (Ideal.span (Set.range (fun i : Fin n => x i.succ))).radical.restrictScalars ℂ := by
  classical
  have h1 : finrank ℂ (𝒜 1) = n+1 := by
    have := hdim 1
    rw [if_neg (not_le.mpr hd.one_lt), add_zero,
      homogeneousSubmodule_one_eq_span_X, finrank_span_eq_card (linearIndependent_X _ _),
      Fintype.card_fin] at this
    exact this
  let b := finBasisOfFinrankEq ℂ (𝒜 1) h1
  let y : Fin (n+1) → A := fun i => b i
  have hy : ∀ i, y i ∈ 𝒜 1 := fun i => (b i).property
  have hli : LinearIndependent ℂ y :=
    b.linearIndependent.map' (𝒜 1).subtype (Submodule.ker_subtype _)
  obtain ⟨p,hp,hne,he⟩ := degree_relation hy hdim
  obtain ⟨v,hv⟩ : ∃ v : Fin (n+1) → ℂ, eval v (p * X 0) ≠ 0 := by
    by_contra! h
    exact (mul_ne_zero hne (X_ne_zero 0)) (MvPolynomial.funext fun v => by rw [h, map_zero])
  rw [map_mul, eval_X, mul_ne_zero_iff] at hv
  let c : Fin (n+1) → ℂ := fun i => if i = 0 then 0 else -(v i / v 0)
  let x := y + fun i => c i • y 0
  have hc : c 0 = 0 := if_pos rfl
  refine ⟨x, fun i => (𝒜 1).add_mem (hy i) ((𝒜 1).smul_mem _ (hy _)),
    (linearIndependent_add_smul_iff hc).mpr hli, ?_⟩
  let I : Ideal A := Ideal.span (Set.range (fun i : Fin n => x i.succ))
  let q := Ideal.Quotient.mkₐ ℂ I
  let t := (v 0)⁻¹ • q (y 0)
  have hline : ∀ i, q (y i) = t * algebraMap ℂ (A ⧸ I) (v i) := by
    intro i
    rw [mul_comm, ← Algebra.smul_def, show t = (v 0)⁻¹ • q (y 0) from rfl, smul_smul]
    cases i using Fin.cases with
    | zero => rw [mul_inv_cancel₀ hv.2, one_smul]
    | succ i =>
      have h : q (x i.succ) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
      change q (y i.succ + c i.succ • y 0) = 0 at h
      simp only [map_sub, map_smul, c, if_neg (Fin.succ_ne_zero i), neg_smul,
        ← sub_eq_add_neg, sub_eq_zero, div_eq_mul_inv] at h
      exact h
  have ht : t ^ d = 0 := by
    let s := Algebra.ofId ℂ (A ⧸ I)
    have hq : q.comp (aeval y) =
        aeval (fun i => t * algebraMap ℂ (A ⧸ I) (v i)) := by
      ext1 i
      simp [hline]
    have hs : aeval (fun i => algebraMap ℂ (A ⧸ I) (v i)) = s.comp (aeval v) := by
      ext1 i
      rw [aeval_X,AlgHom.comp_apply,aeval_X]
      rfl
    have hh := DFunLike.congr_fun hq p
    rw [AlgHom.comp_apply, he, map_zero, scale_eval hp, hs, AlgHom.comp_apply, aeval_eq_eval] at hh
    exact (IsUnit.map s (isUnit_iff_ne_zero.mpr hv.1)).mul_left_eq_zero.mp hh.symm
  have hmem : ∀ i, y i ∈ I.radical := by
    intro i
    refine ⟨d,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    change q (y i ^ d) = 0
    rw [map_pow, hline, mul_pow, ht, zero_mul]
  have hspan : Submodule.span ℂ (Set.range y) = 𝒜 1 := by
    change Submodule.span ℂ (Set.range ((𝒜 1).subtype ∘ b)) = _
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  rw [← hspan]
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)
end Parameters

section FiniteProjection
open DirectSum
variable {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜] [Algebra.FiniteType ℂ A]

lemma vertex_length (h0 : ∀ a ∈ 𝒜 0, ∃ c, algebraMap ℂ A c = a) (I : Ideal A)
    (hv : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ I.radical) :
    FiniteDimensional ℂ (A ⧸ I) := by
  rw [show FiniteDimensional ℂ (A ⧸ I) = Module.Finite ℂ (A ⧸ I) from rfl,
    Algebra.finite_iff_isIntegral_and_finiteType]
  refine ⟨⟨?_⟩, inferInstance⟩
  intro b
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I b
  let q := Ideal.Quotient.mkₐ ℂ I
  let z := (decompose 𝒜 a 0 : A)
  obtain ⟨c,hc⟩ := h0 _ (decompose 𝒜 a 0).property
  have hz : a - z ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
    apply (HomogeneousIdeal.mem_irrelevant_iff 𝒜 _).mpr
    rw [map_sub, GradedRing.proj_apply, GradedRing.proj_apply, decompose_of_mem_same 𝒜
      (show z ∈ 𝒜 0 from (decompose 𝒜 a 0).property), sub_self]
  obtain ⟨r,hr⟩ := hv hz
  have hr' : q (a-z) ^ (r+1) = 0 := by
    rw [← map_pow, pow_succ]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ hr)
  have hint : IsIntegral ℂ (q (a-z)) := by
    apply IsIntegral.of_pow (n := r+1) (by omega)
    rw [hr']
    exact isIntegral_zero
  have hz' : IsIntegral ℂ (q z) := by
    rw [show z = algebraMap ℂ A c from hc.symm, q.commutes]
    exact isIntegral_algebraMap
  change IsIntegral ℂ (q a)
  simpa only [map_sub, sub_add_cancel] using hint.add hz'

lemma finite_projection (h0 : ∀ a ∈ 𝒜 0, ∃ c, algebraMap ℂ A c = a)
    (y : Fin n → A) (hy : ∀ i, y i ∈ 𝒜 1)
    (hv : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (Ideal.span (Set.range y)).radical) :
    let R := MvPolynomial (Fin n) ℂ
    let _ : Algebra R A := (aeval (R := ℂ) y).toRingHom.toAlgebra
    Module.Finite R A ∧ ∃ (m : ℕ) (x : Fin m → A), (∀ i, ∃ j, x i ∈ 𝒜 j) ∧
      Function.Surjective (Fintype.linearCombination R x) := by
  classical
  let R := MvPolynomial (Fin n) ℂ
  let φ : R →ₐ[ℂ] A := aeval y
  let : Algebra R A := φ.toRingHom.toAlgebra
  have : IsScalarTower ℂ R A := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  let I := Ideal.span (Set.range y)
  let q := Ideal.Quotient.mkₐ ℂ I
  have : FiniteDimensional ℂ (A ⧸ I) := vertex_length h0 _ hv
  let m := finrank ℂ (A ⧸ I)
  let b := finBasis ℂ (A ⧸ I)
  choose w hw using fun i : Fin m => Ideal.Quotient.mkₐ_surjective ℂ I (b i)
  let S : Set A := ⋃ i : Fin m,
    (fun j => GradedAlgebra.proj 𝒜 j (w i)) '' (decompose 𝒜 (w i)).support
  have hs : S.Finite := Set.finite_iUnion fun i => (Finset.finite_toSet _).image _
  let M := Submodule.span R S
  have hw' : ∀ i j, GradedAlgebra.proj 𝒜 j (w i) ∈ M := by
    intro i j
    by_cases hj : j ∈ (decompose 𝒜 (w i)).support
    · exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i,j,hj,rfl⟩)
    · rw [GradedAlgebra.proj_apply, DFinsupp.notMem_support_iff.mp hj]
      exact M.zero_mem
  have hmem : ∀ j a, a ∈ 𝒜 j → a ∈ M := by
    intro j
    induction j with
    | zero =>
      intro a ha
      let u := ∑ i : Fin m, (b.repr (q a)) i • w i
      have hu : a-u ∈ I := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        change q (a-u) = 0
        rw [map_sub, sub_eq_zero]
        simp only [u, map_sum, map_smul, show ∀ i, q (w i) = b i from hw]
        exact (b.sum_repr _).symm
      have hu' : a-u ∈ Ideal.span (y '' (↑(Finset.univ : Finset (Fin n)) : Set (Fin n))) := by
        simpa [I] using hu
      have hzero : GradedAlgebra.proj 𝒜 0 (a-u) = 0 := const_span hy _ _ hu'
      rw [map_sub, GradedAlgebra.proj_apply, decompose_of_mem_same 𝒜 ha, sub_eq_zero] at hzero
      rw [hzero]
      unfold u
      rw [map_sum]
      exact M.sum_mem fun i _ => by rw [map_smul]; exact M.smul_of_tower_mem _ (hw' i _)
    | succ j ih =>
      intro a ha
      let u := ∑ i : Fin m, (b.repr (q a)) i • w i
      have hu : a-u ∈ I := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        change q (a-u) = 0
        rw [map_sub, sub_eq_zero]
        simp only [u, map_sum, map_smul, show ∀ i, q (w i) = b i from hw]
        exact (b.sum_repr _).symm
      have hu' : a-u ∈ Ideal.span (y '' (↑(Finset.univ : Finset (Fin n)) : Set (Fin n))) := by
        simpa [I] using hu
      obtain ⟨r,hr,he⟩ := expand hy _ _ hu' j
      change GradedAlgebra.proj 𝒜 (1+j) (a-u) = _ at he
      rw [add_comm, map_sub, GradedAlgebra.proj_apply, decompose_of_mem_same 𝒜 ha,
        sub_eq_iff_eq_add] at he
      rw [he]
      apply M.add_mem
      · refine M.sum_mem fun i _ => ?_
        have h := M.smul_mem (X i : R) (ih (r i) (hr i))
        rw [Algebra.smul_def, show algebraMap R A (X i) = y i from aeval_X y i] at h
        exact h
      · unfold u
        rw [map_sum]
        exact M.sum_mem fun i _ => by rw [map_smul]; exact M.smul_of_tower_mem _ (hw' i _)
  have htop : M = ⊤ := by
    apply top_unique
    intro a _
    suffices ∀ z : ⨁ j, 𝒜 j, DirectSum.coeAddMonoidHom 𝒜 z ∈ M by
      have h := this (decompose 𝒜 a)
      rwa [show DirectSum.coeAddMonoidHom 𝒜 (decompose 𝒜 a) = a from DirectSum.Decomposition.left_inv a] at h
    intro z
    induction z using DirectSum.induction_on with
    | zero => simp
    | of i a => rw [DirectSum.coeAddMonoidHom_of]; exact hmem i a a.property
    | add _ _ h₁ h₂ => rw [map_add]; exact M.add_mem h₁ h₂
  have : Finite S := hs
  let e := Finite.equivFin S
  let x : Fin (Nat.card S) → A := fun i => (e.symm i).val
  have hx : Set.range x = S := by
    apply Set.ext
    intro a
    constructor
    · rintro ⟨i,rfl⟩
      exact (e.symm i).property
    · intro ha
      exact ⟨e ⟨a,ha⟩, congrArg Subtype.val (e.symm_apply_apply ⟨a,ha⟩)⟩
  refine ⟨Module.finite_def.mpr (htop ▸ (show M.FG from Submodule.fg_span hs)),
    Nat.card S, x, ?_, ?_⟩
  · intro i
    have hi : x i ∈ S := (e.symm i).property
    obtain ⟨k,j,_,h⟩ := Set.mem_iUnion.mp hi
    rw [← h]
    exact ⟨j,(decompose 𝒜 (w k) j).property⟩
  · intro a
    have ha : a ∈ Submodule.span R (Set.range x) := by
      rw [hx, show Submodule.span R S = ⊤ from htop]
      trivial
    obtain ⟨p,hp⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp ha
    exact ⟨p,hp⟩
end FiniteProjection

section Filters
variable {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜]

lemma filter_size (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜]
    [∀ j, FiniteDimensional ℂ (𝒜 j)] (j : ℕ) :
    FiniteDimensional ℂ ↥(⨆ i ≤ j, 𝒜 i) ∧
    finrank ℂ ↥(⨆ i ≤ j, 𝒜 i) = ∑ i ∈ Finset.range (j+1), finrank ℂ (𝒜 i) := by
  induction j with
  | zero =>
    have hz : (⨆ i ≤ 0, 𝒜 i) = 𝒜 0 := by simp
    rw [hz]
    exact ⟨inferInstance, by simp⟩
  | succ j ih =>
    let W := ⨆ i ≤ j, 𝒜 i
    have hW : FiniteDimensional ℂ W := ih.1
    have hx : (⨆ i ≤ j+1, 𝒜 i) = 𝒜 (j+1) ⊔ W := by
      apply le_antisymm
      · refine iSup_le fun i => iSup_le fun hi => ?_
        rcases Nat.eq_or_lt_of_le hi with h|h
        · subst i; exact le_sup_left
        · exact le_sup_of_le_right (le_iSup₂ (f := fun i _ => 𝒜 i) i (Nat.le_of_lt_succ h))
      · exact sup_le (le_iSup₂ (f := fun i (_ : i ≤ j+1) => 𝒜 i) (j+1) le_rfl) (iSup_le fun i => iSup_le fun hi =>
          le_iSup₂ (f := fun i (_ : i ≤ j+1) => 𝒜 i) i (Nat.le_succ_of_le hi))
    have hd : Disjoint (𝒜 (j+1)) W :=
      (DirectSum.Decomposition.isInternal 𝒜).submodule_iSupIndep.disjoint_biSup
        (y := Set.Iic j) (show j+1 ∉ Set.Iic j from Nat.not_succ_le_self _)
    have he := Submodule.finrank_sup_add_finrank_inf_eq (𝒜 (j+1)) W
    rw [hd.eq_bot] at he
    rw [hx, Finset.sum_range_succ, ← ih.2, add_comm _ (finrank ℂ _)]
    exact ⟨inferInstance, by simpa [W] using he⟩

lemma filter_poly (n j : ℕ) :
    restrictTotalDegree (Fin n) ℂ j = ⨆ i ≤ j, homogeneousSubmodule (Fin n) ℂ i := by
  apply le_antisymm
  · intro p hp
    rw [mem_restrictTotalDegree] at hp
    rw [← sum_homogeneousComponent p]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem
        ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hp)
        (homogeneousComponent_isHomogeneous i p))
  · refine iSup_le fun i => iSup_le fun hi => ?_
    intro p hp
    rw [mem_restrictTotalDegree]
    by_cases he : p = 0
    · simp [he]
    · exact ((show p.IsHomogeneous i from hp).totalDegree he).le.trans hi

lemma scalar_rank (n : ℕ) :
    finrank ℂ (homogeneousSubmodule (Fin n) ℂ 0) = 1 := by
  have h0 : homogeneousSubmodule (Fin n) ℂ 0 =
      Submodule.span ℂ {(1 : MvPolynomial (Fin n) ℂ)} := by
    apply le_antisymm
    · intro p hp
      apply Submodule.mem_span_singleton.mpr
      by_cases h : p = 0
      · exact ⟨0,by simp [h]⟩
      refine ⟨coeff 0 p, ?_⟩
      rw [Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq]
      exact (totalDegree_eq_zero_iff_eq_C.mp ((show p.IsHomogeneous 0 from hp).totalDegree h)).symm
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (isHomogeneous_one _ _))
  rw [h0, finrank_span_singleton one_ne_zero]

set_option maxHeartbeats 450000 in
lemma poly_slice (n j : ℕ) :
    finrank ℂ (homogeneousSubmodule (Fin (n+1)) ℂ (j+1)) =
    finrank ℂ (homogeneousSubmodule (Fin n) ℂ (j+1)) +
    finrank ℂ (homogeneousSubmodule (Fin (n+1)) ℂ j) := by
  let P := homogeneousSubmodule (Fin (n+1)) ℂ
  let Q := homogeneousSubmodule (Fin n) ℂ
  let e := MvPolynomial.finSuccEquiv ℂ n
  let r := rename (R := ℂ) (Fin.succ (n := n))
  let c : Polynomial (MvPolynomial (Fin n) ℂ) →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
    (Polynomial.aeval (0 : MvPolynomial (Fin n) ℂ)).restrictScalars ℂ
  let φ := c.comp e.toAlgHom
  have hφ (p : MvPolynomial (Fin (n+1)) ℂ) : φ p = (e p).coeff 0 := by
    change Polynomial.aeval (0 : MvPolynomial (Fin n) ℂ) (e p) = _
    rw [Polynomial.coeff_zero_eq_aeval_zero]
  have he : φ.comp r = AlgHom.id _ _ := by
    ext1 i
    simp [φ, e, c, r, MvPolynomial.finSuccEquiv_X_succ]
  let f : P (j+1) →ₗ[ℂ] Q (j+1) := (φ.toLinearMap.comp (P (j+1)).subtype).codRestrict _
    fun p => by
      change φ p.val ∈ Q (j+1)
      rw [hφ]
      exact (show p.val.IsHomogeneous (j+1) from p.property).finSuccEquiv_coeff_isHomogeneous
        0 (j+1) (zero_add _)
  have hf : Function.Surjective f := by
    intro q
    exact ⟨⟨r q.val, (show q.val.IsHomogeneous (j+1) from q.property).rename_isHomogeneous⟩,
      Subtype.ext (DFunLike.congr_fun he q.val)⟩
  let m : P j →ₗ[ℂ] P (j+1) :=
    ((LinearMap.mul ℂ _ (X 0)).comp (P j).subtype).codRestrict _ fun p =>
      by
        rw [add_comm j 1]
        exact (isHomogeneous_X ℂ 0).mul (show p.val.IsHomogeneous j from p.property)
  have hm : Function.Injective m := by
    intro p q heq
    exact Subtype.ext (mul_left_cancel₀ (X_ne_zero (R := ℂ) (0 : Fin (n+1)))
      (congrArg Subtype.val heq))
  have hfv : ∀ z, (f z).val = φ z.val := fun z => rfl
  have hmv : ∀ z, (m z).val = X 0 * z.val := fun z => rfl
  have hker : f.ker = m.range := by
    ext p
    constructor
    · intro h
      have hz : φ p.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp h)
      rw [hφ] at hz
      have hdiv : X 0 ∣ p.val := by
        have h' := map_dvd e.symm (Polynomial.X_dvd_iff.mpr hz)
        rw [← MvPolynomial.finSuccEquiv_X_zero] at h'
        simpa [e] using h'
      obtain ⟨q,hq⟩ := hdiv
      let : GradedAlgebra P := gradedAlgebra
      refine ⟨DirectSum.decompose P q j,Subtype.ext ?_⟩
      change X 0 * (DirectSum.decompose P q j : MvPolynomial (Fin (n+1)) ℂ) = p.val
      rw [← DirectSum.coe_decompose_mul_add_of_left_mem P
        (show X 0 ∈ P 1 from isHomogeneous_X _ _), ← hq, add_comm 1 j,
        DirectSum.decompose_of_mem_same P p.property]
    · rintro ⟨q,rfl⟩
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      rw [hfv,hmv, Submodule.coe_zero,map_mul, show φ (X (0 : Fin (n+1))) = 0 from by
        rw [hφ]; unfold e; rw [MvPolynomial.finSuccEquiv_X_zero]; simp, zero_mul]
  have : FiniteDimensional ℂ (P (j+1)) := finitePiece _ _
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, hker, ← (LinearEquiv.ofInjective m hm).finrank_eq] at h
  exact h.symm

lemma poly_sum (n j : ℕ) :
    finrank ℂ (homogeneousSubmodule (Fin (n+1)) ℂ j) =
      ∑ i ∈ Finset.range (j+1), finrank ℂ (homogeneousSubmodule (Fin n) ℂ i) := by
  induction j with
  | zero => simp [scalar_rank]
  | succ j ih => rw [poly_slice, ih, Finset.sum_range_succ _ (j+1), add_comm]

lemma poly_filt_size (n j : ℕ) :
    finrank ℂ (restrictTotalDegree (Fin n) ℂ j) =
      finrank ℂ (homogeneousSubmodule (Fin (n+1)) ℂ j) := by
  let : GradedAlgebra (homogeneousSubmodule (Fin n) ℂ) := MvPolynomial.gradedAlgebra
  have : ∀ j, FiniteDimensional ℂ (homogeneousSubmodule (Fin n) ℂ j) := finitePiece _
  rw [poly_sum, filter_poly]
  exact (filter_size (homogeneousSubmodule (Fin n) ℂ) j).2

lemma no_vars (j : ℕ) : finrank ℂ (restrictTotalDegree (Fin 0) ℂ j) = 1 := by
  suffices restrictTotalDegree (Fin 0) ℂ j = homogeneousSubmodule (Fin 0) ℂ 0 by
    rw [this, scalar_rank]
  apply le_antisymm
  · intro p _
    have hp : p = C (coeff 0 p) := by
      rw [← totalDegree_eq_zero_iff_eq_C]
      rw [totalDegree]
      apply le_antisymm _ (Nat.zero_le _)
      exact Finset.sup_le fun m _ => by simp [Finsupp.sum]
    rw [hp]
    exact isHomogeneous_C _ _
  · rw [filter_poly]
    exact le_iSup₂ (f := fun i (_ : i ≤ j) => homogeneousSubmodule (Fin 0) ℂ i) 0 (Nat.zero_le _)
end Filters

-- A fixed shift in the degree filtration cannot consistently increase
-- its dimension by a factor of (r+1)/r for positive r.
lemma poly_growth (n s r : ℕ) :
    ∃ i, r * finrank ℂ (restrictTotalDegree (Fin n) ℂ (i+s)) <
      (r+1) * finrank ℂ (restrictTotalDegree (Fin n) ℂ i) := by
  induction n generalizing r s with
  | zero => exact ⟨0, by simp [no_vars]⟩
  | succ n ih =>
    let b := fun i => finrank ℂ (restrictTotalDegree (Fin n) ℂ i)
    let a := fun i => finrank ℂ (restrictTotalDegree (Fin (n+1)) ℂ i)
    have hb : Monotone b := by
      intro i j hij
      apply Submodule.finrank_mono
      intro p hp
      rw [mem_restrictTotalDegree] at hp ⊢
      exact hp.trans hij
    have ha : ∀ j, a (j+1) = a j + b (j+1) := by
      intro j
      unfold a b
      simp only [poly_filt_size, poly_slice (n+1) j, add_comm]
    let u := 2*r*s+1
    obtain ⟨j,hj⟩ := ih (u+s) 1
    change 1 * b _ < (1+1) * b j at hj
    let i := j+u
    have hj' : b (i+s) < 2*b j := by
      simpa [i, add_assoc] using hj
    have hlow : ∀ k, k*b j ≤ a (j+k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Nat.succ_mul, ← Nat.add_assoc, ha]
        exact Nat.add_le_add ihk (hb (by omega))
    have hhigh : ∀ k, k ≤ s → a (i+k) ≤ a i + k*b (i+s) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        intro hks
        rw [Nat.succ_mul, ← Nat.add_assoc, ha, ← Nat.add_assoc (a i)]
        exact Nat.add_le_add (ihk (by omega)) (hb (by omega))
    have hlo : r * (s * b (i+s)) < a i := by
      have hz : 0 < b j := by omega
      calc
        _ ≤ r * (s * (2*b j)) := by gcongr
        _ = (2*r*s) * b j := by ring
        _ < u * b j := Nat.mul_lt_mul_of_pos_right (by unfold u; omega) hz
        _ ≤ a i := hlow u
    refine ⟨i,?_⟩
    change r * a (i+s) < (r+1) * a i
    rw [Nat.succ_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left r (hhigh s le_rfl))
      (by rw [Nat.mul_add]; exact Nat.add_lt_add_left hlo _)

lemma count_window (a b : ℕ → ℕ) (hb : Monotone b)
    (h : ∀ j, a j + (if d ≤ j then b (j-d) else 0) = b j) (j : ℕ) :
    (∑ i ∈ Finset.range (j+1), a i) ≤ d * b j ∧
      d * b j ≤ ∑ i ∈ Finset.range (j+d+1), a i := by
  have he : ∀ k, ∑ i ∈ Finset.range (d+k), a i =
      ∑ i ∈ Finset.range d, b (k+i) := by
    intro k
    have hshift : ∑ i ∈ Finset.range (d+k), (if d ≤ i then b (i-d) else 0) =
        ∑ i ∈ Finset.range k, b i := by
      rw [Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range d)]
      · simp
      · intro i hi
        simp [not_le.mpr (Finset.mem_range.mp hi)]
    have hp := Finset.sum_congr (s₁ := Finset.range (d+k)) rfl (fun i _ => h i)
    rw [Finset.sum_add_distrib,hshift,add_comm d k,Finset.sum_range_add b] at hp
    rw [add_comm d k]
    omega
  constructor
  · by_cases hd : d ≤ j+1
    · obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le hd
      rw [hq,he]
      have : ∑ _ ∈ Finset.range d, b j = d * b j := by simp
      rw [← this]
      exact Finset.sum_le_sum fun i hi => hb (by have := Finset.mem_range.mp hi; omega)
    · have : ∑ _ ∈ Finset.range (j+1), b j = (j+1)*b j := by simp
      refine le_trans (b := (j+1)*b j) ?_ (Nat.mul_le_mul_right _ (by omega))
      rw [← this]
      exact Finset.sum_le_sum fun i hi =>
        (Nat.le.intro (h i)).trans (hb (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  · rw [show j+d+1 = d+(j+1) by omega,he]
    have : ∑ _ ∈ Finset.range d, b j = d * b j := by simp
    rw [← this]
    exact Finset.sum_le_sum fun i _ => hb (by omega)

section Bound
variable {M : Type} [AddCommGroup M] [Module ℂ M]
  [Module (MvPolynomial (Fin n) ℂ) M] [IsScalarTower ℂ (MvPolynomial (Fin n) ℂ) M]

lemma independent_growth (F : ℕ → Submodule ℂ M) (hfin : ∀ j, FiniteDimensional ℂ (F j))
    (hbound : ∀ a : M, ∃ s, ∀ j t : ℕ, s ≤ t →
      ∀ p ∈ restrictTotalDegree (Fin n) ℂ j, p • a ∈ F (j+t)) :
    ∃ s : ℕ, ∀ j t : ℕ, s ≤ t →
      finrank (MvPolynomial (Fin n) ℂ) M * finrank ℂ (restrictTotalDegree (Fin n) ℂ j) ≤
        finrank ℂ (F (j+t)) := by
  let R := MvPolynomial (Fin n) ℂ
  let r := finrank R M
  obtain ⟨x,hx⟩ := exists_linearIndependent_of_le_finrank (show r ≤ finrank R M from le_rfl)
  choose b hb using fun i => hbound (x i)
  refine ⟨Finset.univ.sup b, ?_⟩
  intro j t ht
  let P := restrictTotalDegree (Fin n) ℂ j
  let f : (Fin r → P) →ₗ[ℂ] (Fin r → R) := LinearMap.pi fun i => P.subtype.comp (LinearMap.proj i)
  have hf : Function.Injective f := fun _ _ h => funext fun i => Subtype.ext (congrFun h i)
  let g := (Fintype.linearCombination R x).restrictScalars ℂ
  have hg : Function.Injective g := linearIndependent_iff_injective_fintypeLinearCombination.mp hx
  have hmem : ∀ v, (g.comp f) v ∈ F (j+t) := by
    intro v
    change Fintype.linearCombination R x (f v) ∈ F (j+t)
    rw [Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ => hb i j t
      ((Finset.le_sup (f := b) (Finset.mem_univ i)).trans ht) (v i).val (v i).property
  let a := (g.comp f).codRestrict (F (j+t)) hmem
  have ha : Function.Injective a := fun _ _ h => hf (hg (congrArg Subtype.val h))
  have h := LinearMap.finrank_le_finrank_of_injective ha
  rw [Module.finrank_pi_fintype] at h
  simpa [r,P,R] using h
end Bound

lemma kernel_growth {m : ℕ} [Module (MvPolynomial (Fin n) ℂ) A]
    (g : (Fin m → MvPolynomial (Fin n) ℂ) →ₗ[MvPolynomial (Fin n) ℂ] A) :
    ∃ s : ℕ, ∀ j t : ℕ, s ≤ t → ∀ f : (Fin m → restrictTotalDegree (Fin n) ℂ (j+t)) →ₗ[ℂ] A,
      (∀ u, f u = g (fun i => (u i).val)) →
      finrank (MvPolynomial (Fin n) ℂ) g.ker * finrank ℂ (restrictTotalDegree (Fin n) ℂ j) ≤
        finrank ℂ f.ker := by
  let R := MvPolynomial (Fin n) ℂ
  let k := finrank R g.ker
  obtain ⟨x,hx⟩ := exists_linearIndependent_of_le_finrank (show k ≤ finrank R g.ker from le_rfl)
  let b := fun i => Finset.univ.sup fun l => ((x i).val l).totalDegree
  refine ⟨Finset.univ.sup b,?_⟩
  intro j t ht f hf
  let P := restrictTotalDegree (Fin n) ℂ j
  let Q := restrictTotalDegree (Fin n) ℂ (j+t)
  let l : (Fin k → P) →ₗ[ℂ] (Fin k → R) := LinearMap.pi fun i => P.subtype.comp (LinearMap.proj i)
  let u : (Fin k → P) →ₗ[ℂ] (Fin m → R) :=
    ((g.ker.subtype.comp (Fintype.linearCombination R x)).restrictScalars ℂ).comp l
  have hu : Function.Injective u := by
    intro v w he
    have h : l v = l w := (linearIndependent_iff_injective_fintypeLinearCombination.mp hx)
      (Subtype.ext he)
    exact funext fun i => Subtype.ext (congrFun h i)
  have hb : ∀ i v, u v i ∈ Q := by
    intro i v
    change ((∑ r, (v r).val • x r : g.ker).val i) ∈ Q
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine Q.sum_mem fun r hr => ?_
    change (v r).val * (x r).val i ∈ restrictTotalDegree (Fin n) ℂ (j+t)
    rw [mem_restrictTotalDegree]
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ((mem_restrictTotalDegree _ _ _).mp
      (v r).property) ?_)
    exact (Finset.le_sup (f := fun z => ((x r).val z).totalDegree) (Finset.mem_univ i)).trans
      ((Finset.le_sup (f := b) hr).trans ht)
  let w : (Fin k → P) →ₗ[ℂ] (Fin m → Q) :=
    LinearMap.pi fun i => ((LinearMap.proj i).comp u).codRestrict _ (hb i)
  have hmem : ∀ v, w v ∈ f.ker := by
    intro v
    rw [LinearMap.mem_ker, hf]
    exact (Fintype.linearCombination R x (l v)).property
  have hi : Function.Injective (w.codRestrict f.ker hmem) := by
    intro v v' he
    apply hu
    exact funext fun i => congrArg Subtype.val (congrFun (congrArg Subtype.val he) i)
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi_fintype] at h
  simpa [P,k,R] using h

section FilteredModule
open DirectSum
variable {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜]
    [Algebra (MvPolynomial (Fin n) ℂ) A]

lemma product_bound
    (hgr : ∀ (p : MvPolynomial (Fin n) ℂ) j, p.IsHomogeneous j →
      algebraMap (MvPolynomial (Fin n) ℂ) A p ∈ 𝒜 j)
    (a : A) : ∃ s, ∀ j t : ℕ, s ≤ t →
      ∀ p ∈ restrictTotalDegree (Fin n) ℂ j, p • a ∈ ⨆ i ≤ j+t, 𝒜 i := by
  suffices ∀ z : ⨁ k, 𝒜 k, ∃ s, ∀ j t : ℕ, s ≤ t →
      ∀ p ∈ restrictTotalDegree (Fin n) ℂ j, p • DirectSum.coeAddMonoidHom 𝒜 z ∈ ⨆ i ≤ j+t, 𝒜 i by
    have h := this (decompose 𝒜 a)
    rwa [show DirectSum.coeAddMonoidHom 𝒜 (decompose 𝒜 a) = a from
      DirectSum.Decomposition.left_inv a] at h
  intro z
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, by simp⟩
  | of i x =>
    rw [DirectSum.coeAddMonoidHom_of]
    refine ⟨i, fun j t ht p hp => ?_⟩
    rw [mem_restrictTotalDegree] at hp
    rw [← sum_homogeneousComponent p, Finset.sum_smul]
    refine Submodule.sum_mem _ fun k hk => ?_
    rw [Algebra.smul_def]
    have hkj := (Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans hp
    exact Submodule.mem_iSup_of_mem (k+i) (Submodule.mem_iSup_of_mem (Nat.add_le_add hkj ht)
      (SetLike.mul_mem_graded (hgr _ k (homogeneousComponent_isHomogeneous k _)) x.property))
  | add u v hu hv =>
    obtain ⟨s,hs⟩ := hu
    obtain ⟨r,hr⟩ := hv
    refine ⟨max s r, fun j t h p hp => ?_⟩
    rw [map_add, smul_add]
    exact Submodule.add_mem _ (hs j t ((le_max_left _ _).trans h) p hp)
      (hr j t ((le_max_right _ _).trans h) p hp)

lemma piece_lift
    (hgr : ∀ (p : MvPolynomial (Fin n) ℂ) j, p.IsHomogeneous j →
      algebraMap (MvPolynomial (Fin n) ℂ) A p ∈ 𝒜 j)
    {a : A} {k : ℕ} (ha : a ∈ 𝒜 k) (p : MvPolynomial (Fin n) ℂ)
    {i j : ℕ} (hij : i ≤ j) :
    ∃ q ∈ restrictTotalDegree (Fin n) ℂ j, q • a = GradedAlgebra.proj 𝒜 i (p • a) := by
  let r := algebraMap (MvPolynomial (Fin n) ℂ) A
  by_cases h : k ≤ i
  · let q := homogeneousComponent (i-k) p
    have hq : q ∈ restrictTotalDegree (Fin n) ℂ j := by
      rw [filter_poly]
      exact Submodule.mem_iSup_of_mem (i-k) (Submodule.mem_iSup_of_mem
        (show i-k ≤ j by omega) (homogeneousComponent_isHomogeneous _ _))
    refine ⟨q,hq,?_⟩
    rw [Algebra.smul_def, Algebra.smul_def, GradedAlgebra.proj_apply,
      coe_decompose_mul_of_right_mem_of_le 𝒜 ha h]
    congr 1
    change r q = GradedAlgebra.proj 𝒜 (i-k) (r p)
    conv_rhs => rw [← sum_homogeneousComponent p, map_sum, map_sum]
    by_cases hb : i-k < p.totalDegree+1
    · rw [Finset.sum_eq_single_of_mem (i-k) (Finset.mem_range.mpr hb)]
      · exact (decompose_of_mem_same 𝒜 (hgr _ _ (homogeneousComponent_isHomogeneous _ p))).symm
      · intro m _ hm
        exact decompose_of_mem_ne 𝒜 (hgr _ _ (homogeneousComponent_isHomogeneous _ p)) hm
    · have he : q = 0 := by
        rw [show q = homogeneousComponent (i-k) p from rfl]
        exact homogeneousComponent_eq_zero _ _ (by omega)
      rw [he,map_zero]
      symm
      exact Finset.sum_eq_zero fun m hm =>
        decompose_of_mem_ne 𝒜 (hgr _ _ (homogeneousComponent_isHomogeneous m p))
          (by have := Finset.mem_range.mp hm; omega)
  · exact ⟨0,Submodule.zero_mem _,by rw [zero_smul,Algebra.smul_def,GradedAlgebra.proj_apply,
      coe_decompose_mul_of_right_mem_of_not_le 𝒜 ha h]⟩
end FilteredModule

section CoverDimension
variable {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜]
    [Algebra (MvPolynomial (Fin n) ℂ) A]
    [IsScalarTower ℂ (MvPolynomial (Fin n) ℂ) A]

lemma free_cover_filter {m : ℕ} (x : Fin m → A) (hx : ∀ i, ∃ j, x i ∈ 𝒜 j)
    (hgr : ∀ (p : MvPolynomial (Fin n) ℂ) j, p.IsHomogeneous j →
      algebraMap (MvPolynomial (Fin n) ℂ) A p ∈ 𝒜 j)
    (hs : Function.Surjective (Fintype.linearCombination (MvPolynomial (Fin n) ℂ) x)) (j : ℕ) :
    ∃ f : (Fin m → restrictTotalDegree (Fin n) ℂ j) →ₗ[ℂ] A,
      (∀ u, f u = Fintype.linearCombination (MvPolynomial (Fin n) ℂ) x (fun i => (u i).val)) ∧
        (⨆ i ≤ j, 𝒜 i) ≤ f.range := by
  let R := MvPolynomial (Fin n) ℂ
  let P := restrictTotalDegree (Fin n) ℂ j
  let v : (Fin m → P) →ₗ[ℂ] (Fin m → R) := LinearMap.pi fun i => P.subtype.comp (LinearMap.proj i)
  let f := ((Fintype.linearCombination R x).restrictScalars ℂ).comp v
  refine ⟨f,fun _ => rfl, iSup_le fun i => iSup_le fun hij => ?_⟩
  intro a ha
  obtain ⟨z,hz⟩ := hs a
  choose k hk using hx
  choose p hp he using fun r => piece_lift hgr (hk r) (z r) hij
  refine ⟨fun r => ⟨p r,hp r⟩, ?_⟩
  change Fintype.linearCombination R x p = a
  rw [Fintype.linearCombination_apply]
  simp_rw [he]
  rw [← map_sum, ← Fintype.linearCombination_apply, hz, GradedAlgebra.proj_apply,
    DirectSum.decompose_of_mem_same 𝒜 ha]

-- Compare independent families with the Hilbert function in a degree
-- window of width d. Apply the same argument to the kernel of a finite
-- homogeneous free cover to get the reverse bound on the rank.
lemma finite_rank {m : ℕ} (x : Fin m → A) (hx : ∀ i, ∃ j, x i ∈ 𝒜 j)
    (hgr : ∀ (p : MvPolynomial (Fin n) ℂ) j, p.IsHomogeneous j →
      algebraMap (MvPolynomial (Fin n) ℂ) A p ∈ 𝒜 j)
    (hs : Function.Surjective (Fintype.linearCombination (MvPolynomial (Fin n) ℂ) x))
    [∀ j, FiniteDimensional ℂ (𝒜 j)]
    (hdim : ∀ j, finrank ℂ (𝒜 j) + (if d ≤ j then
      finrank ℂ (homogeneousSubmodule (Fin (n+1)) ℂ (j-d)) else 0) =
      finrank ℂ (homogeneousSubmodule (Fin (n+1)) ℂ j)) :
    finrank (MvPolynomial (Fin n) ℂ) A = d := by
  let R := MvPolynomial (Fin n) ℂ
  let F := fun j : ℕ => ⨆ i ≤ j, 𝒜 i
  let b := fun i => finrank ℂ (restrictTotalDegree (Fin n) ℂ i)
  have hb : Monotone b := by
    intro i j hij
    apply Submodule.finrank_mono
    intro p hp
    rw [mem_restrictTotalDegree] at hp ⊢
    exact hp.trans hij
  have window : ∀ j, finrank ℂ (F j) ≤ d*b j ∧ d*b j ≤ finrank ℂ (F (j+d)) := by
    intro j
    rw [(filter_size 𝒜 j).2, (filter_size 𝒜 (j+d)).2]
    apply count_window (fun i => finrank ℂ (𝒜 i)) b hb
    intro i
    simpa only [b,poly_filt_size] using hdim i
  apply le_antisymm
  · obtain ⟨s,h⟩ := independent_growth F (fun j => (filter_size 𝒜 j).1) (product_bound hgr)
    obtain ⟨i,hi⟩ := poly_growth n s d
    by_contra! hlt
    exact hi.not_ge ((Nat.mul_le_mul_right _ hlt).trans
      ((h i s le_rfl).trans (window (i+s)).1))
  · let g := Fintype.linearCombination R x
    have hnull : finrank R A + finrank R g.ker = m := by
      have h := g.ker.finrank_quotient_add_finrank
      rw [(LinearMap.quotKerEquivOfSurjective g hs).finrank_eq, Module.finrank_pi,
        Fintype.card_fin] at h
      exact h
    obtain ⟨s,h⟩ := kernel_growth g
    obtain ⟨i,hi⟩ := poly_growth n (s+d) m
    obtain ⟨f,hf,hr⟩ := free_cover_filter x hx hgr hs (i+(s+d))
    have hker := h i (s+d) (by omega) f hf
    have hdimf : d*b i ≤ finrank ℂ f.range :=
      (window i).2.trans (Submodule.finrank_mono (le_trans
        (show F (i+d) ≤ F (i+(s+d)) from iSup_le fun l => iSup_le fun hl =>
          le_iSup₂ (f := fun a (_ : a ≤ i+(s+d)) => 𝒜 a) l (by omega)) hr))
    have hsize := f.finrank_range_add_finrank_ker
    rw [Module.finrank_pi_fintype] at hsize
    have hs' : finrank ℂ f.range + finrank ℂ f.ker = m * b (i+(s+d)) := by
      simpa [b] using hsize
    by_contra! hlt
    change finrank R A < d at hlt
    apply hi.not_ge
    change (m+1) * b i ≤ m * b (i+(s+d))
    rw [← hs']
    refine le_trans (Nat.mul_le_mul_right _ (show m+1 ≤ d + finrank R g.ker by omega)) ?_
    rw [Nat.add_mul]
    exact Nat.add_le_add hdimf hker
end CoverDimension

omit [Algebra ℂ A] in
lemma faithful_rank {R : Type} [CommRing R] [Algebra R A] (h : 0 < finrank R A) :
    Function.Injective (algebraMap R A) := by
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank (show 1 ≤ finrank R A from h)
  rw [injective_iff_map_eq_zero]
  intro r hr
  have hz : Fintype.linearCombination R v (fun _ => r) = Fintype.linearCombination R v 0 := by
    rw [map_zero, Fintype.linearCombination_apply]
    simp [Algebra.smul_def, hr]
  exact congrFun ((linearIndependent_iff_injective_fintypeLinearCombination.mp hv) hz) 0

lemma normalize [Algebra.FiniteType ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜] [∀ j, FiniteDimensional ℂ (𝒜 j)]
    (hd : d.Prime) (h0 : ∀ a ∈ 𝒜 0, ∃ c, algebraMap ℂ A c = a)
    (hdim : ∀ j, finrank ℂ (𝒜 j) + (if d ≤ j then
      finrank ℂ (homogeneousSubmodule (Fin (n+1)) ℂ (j-d)) else 0) =
      finrank ℂ (homogeneousSubmodule (Fin (n+1)) ℂ j))
    (hb : ((HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤
        (Ideal.span (𝒜 1 : Set A)).radical)) :
    ∃ x : Fin (n+1) → A, (∀ i, x i ∈ 𝒜 1) ∧ LinearIndependent ℂ x ∧
        (let R := MvPolynomial (Fin n) ℂ
         let _ : Algebra R A := (aeval (R := ℂ) (fun i : Fin n => x i.succ)).toRingHom.toAlgebra
         Function.Injective (algebraMap R A) ∧ Module.Finite R A ∧ finrank R A = d) := by
  obtain ⟨x,hx,hli,hr⟩ := projection_center hd hdim
  let y := fun i : Fin n => x i.succ
  have hy : ∀ i, y i ∈ 𝒜 1 := fun i => hx _
  have hv : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (Ideal.span (Set.range y)).radical := by
    have h : Ideal.span (𝒜 1 : Set A) ≤ (Ideal.span (Set.range y)).radical :=
      Ideal.span_le.mpr (fun _ hz => hr hz)
    exact hb.trans ((Ideal.radical_mono h).trans (Ideal.radical_idem _).le)
  obtain ⟨hfinite,m,z,hz,hsp⟩ := finite_projection h0 y hy hv
  let R := MvPolynomial (Fin n) ℂ
  let φ : R →ₐ[ℂ] A := aeval y
  let : Algebra R A := φ.toRingHom.toAlgebra
  have : IsScalarTower ℂ R A := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have hgr : ∀ p : R, ∀ j, p.IsHomogeneous j → algebraMap R A p ∈ 𝒜 j :=
    fun _ _ hp => graded_eval 𝒜 hy hp
  have hrk : finrank R A = d := finite_rank z hz hgr hsp hdim
  exact ⟨x,hx,hli,faithful_rank (hd.pos.trans_eq hrk.symm),hfinite,hrk⟩

-- In the extension of prime degree every element outside the base
-- field already has minimal polynomial of degree d.
section Projection
variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
lemma prime_power (h : finrank K L = d) (hd : d.Prime) (z : L)
    (hz : z ∉ Set.range (algebraMap K L)) : (minpoly K z).natDegree = d := by
  have ha := IntermediateField.adjoin.finrank (K := K) (x := z) (IsIntegral.of_finite K z)
  have hmul := Module.finrank_mul_finrank K (IntermediateField.adjoin K {z}) L
  rw [ha, h] at hmul
  rcases (Nat.dvd_prime hd).mp (dvd_of_mul_right_eq _ hmul) with h1 | h2
  · exact (hz (minpoly.natDegree_eq_one_iff.mp h1)).elim
  · exact h2

lemma projection_degree [Algebra ℂ K] [Algebra ℂ L] [IsScalarTower ℂ K L]
    (h : finrank K L = d) (hd : d.Prime) (f : A →ₐ[ℂ] L)
    (x : Fin (n+1) → A) (b : Fin n → K) (hb : AlgebraicIndependent ℂ b)
    (hx : ∀ i, algebraMap K L (b i) = f (x i.succ))
    (hz : f (x 0) ∉ Set.range (algebraMap K L))
    (p : MvPolynomial (Fin (n+1)) ℂ)
    (hn : p ≠ 0) (he : aeval x p = 0) : d ≤ degreeOf 0 p := by
  let u := (aeval b : MvPolynomial (Fin n) ℂ →ₐ[ℂ] K)
  let v := Polynomial.mapAlgHom u
  let w : Polynomial K →ₐ[ℂ] L := (Polynomial.aeval (f (x 0))).restrictScalars ℂ
  have hcomp : (w.comp v).comp (MvPolynomial.finSuccEquiv ℂ n).toAlgHom =
      f.comp (aeval x) := by
    ext i
    cases i using Fin.cases with
    | zero => simp [w, v, MvPolynomial.finSuccEquiv_X_zero]
    | succ i => simp [w, v, u, MvPolynomial.finSuccEquiv_X_succ, hx]
  have heval : Polynomial.aeval (f (x 0))
      (Polynomial.map u.toRingHom (MvPolynomial.finSuccEquiv ℂ n p)) = 0 := by
    change ((w.comp v).comp (MvPolynomial.finSuccEquiv ℂ n).toAlgHom) p = 0
    rw [hcomp, AlgHom.comp_apply, he, map_zero]
  have hn' : Polynomial.map u.toRingHom (MvPolynomial.finSuccEquiv ℂ n p) ≠ 0 := by
    intro h0
    apply hn
    apply (MvPolynomial.finSuccEquiv ℂ n).injective
    apply Polynomial.map_injective u.toRingHom (show Function.Injective u.toRingHom from hb)
    simpa using h0
  have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd K _ heval) hn'
  rw [prime_power h hd _ hz, Polynomial.natDegree_map_eq_of_injective
    (show Function.Injective u.toRingHom from hb), MvPolynomial.natDegree_finSuccEquiv] at hle
  exact hle
end Projection

section Division
lemma divides (x : Fin (n+1) → A)
    (hlow : ∀ p : MvPolynomial (Fin (n+1)) ℂ, p ≠ 0 → aeval x p = 0 → d ≤ degreeOf 0 p)
    (hd : 0 < d) {G : MvPolynomial (Fin (n+1)) ℂ}
    (hg : G.IsHomogeneous d) (hn : G ≠ 0) (he : aeval x G = 0)
    {p : MvPolynomial (Fin (n+1)) ℂ} (hp : aeval x p = 0) : G ∣ p := by
  let e := MvPolynomial.finSuccEquiv ℂ n
  have hdeg : (e G).natDegree = d := by
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact le_antisymm ((degreeOf_le_totalDegree G 0).trans_eq (hg.totalDegree hn)) (hlow G hn he)
  have hne : (e G).coeff d ≠ 0 := by
    rw [← hdeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ e.injective).mpr hn)
  let a := MvPolynomial.coeff 0 ((e G).coeff d)
  have hc : (e G).coeff d = C a :=
    totalDegree_eq_zero_iff_eq_C.mp ((hg.finSuccEquiv_coeff_isHomogeneous d 0 rfl).totalDegree hne)
  have ha : a ≠ 0 := by intro h; exact hne (by rw [hc, h, map_zero])
  let g := e G * Polynomial.C (C a⁻¹)
  have hmon : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff, hdeg, hc, ← map_mul, mul_inv_cancel₀ ha, map_one]
  have hdg : g.natDegree = d := by
    rw [Polynomial.natDegree_mul_C (show (C a⁻¹ : MvPolynomial (Fin n) ℂ) ≠ 0 by
      exact (map_ne_zero_iff _ (C_injective _ ℂ)).mpr (inv_ne_zero ha)), hdeg]
  have hg1 : g ≠ 1 := by
    intro h
    rw [h, Polynomial.natDegree_one] at hdg
    omega
  have hr : e p %ₘ g = 0 := by
    by_contra hr
    let q := e.symm (e p %ₘ g)
    have hq : aeval x q = 0 := by
      simp [q, Polynomial.modByMonic_eq_sub_mul_div, g, hp, he]
    have h := hlow q ((map_ne_zero_iff _ e.symm.injective).mpr hr) hq
    rw [← MvPolynomial.natDegree_finSuccEquiv, show MvPolynomial.finSuccEquiv ℂ n q =
      e p %ₘ g from e.apply_symm_apply _] at h
    exact (Polynomial.natDegree_modByMonic_lt (e p) hmon hg1).not_ge (hdg.le.trans h)
  have hdiv : e G ∣ e p :=
    dvd_trans (dvd_mul_right _ _) ((Polynomial.modByMonic_eq_zero_iff_dvd hmon).mp hr)
  simpa using map_dvd e.symm hdiv
end Division

section Presentation
variable {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜] [∀ j, FiniteDimensional ℂ (𝒜 j)]
    {x : Fin (n+1) → A}

lemma eval_surj (hx : ∀ i, x i ∈ 𝒜 1)
    (hdim : ∀ j, finrank ℂ (𝒜 j) + (if d ≤ j then
      finrank ℂ (homogeneousSubmodule (Fin (n+1)) ℂ (j-d)) else 0) =
      finrank ℂ (homogeneousSubmodule (Fin (n+1)) ℂ j))
    (hlow : ∀ p : MvPolynomial (Fin (n+1)) ℂ, p ≠ 0 → aeval x p = 0 → d ≤ degreeOf 0 p)
    (hd : 0 < d) {G : MvPolynomial (Fin (n+1)) ℂ}
    (hg : G.IsHomogeneous d) (hn : G ≠ 0) (he : aeval x G = 0)
    (j : ℕ) (a : A) (ha : a ∈ 𝒜 j) :
    ∃ p : MvPolynomial (Fin (n+1)) ℂ, p.IsHomogeneous j ∧ aeval x p = a := by
  let P := homogeneousSubmodule (Fin (n+1)) ℂ
  let f : P j →ₗ[ℂ] 𝒜 j := ((aeval x).toLinearMap.comp (P j).subtype).codRestrict _
    (fun p => graded_eval 𝒜 hx (show p.val.IsHomogeneous j from p.property))
  by_cases h : d ≤ j
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have : FiniteDimensional ℂ (P (d+k)) := finitePiece _ _
    let m : P k →ₗ[ℂ] P (d+k) :=
      ((LinearMap.mul ℂ _ G).comp (P k).subtype).codRestrict _ fun p =>
        hg.mul (show p.val.IsHomogeneous k from p.property)
    have hker : f.ker ≤ m.range := by
      intro p hp
      have hz : aeval x p.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hp)
      obtain ⟨q, hq⟩ := divides x hlow hd hg hn he hz
      let : GradedAlgebra P := MvPolynomial.gradedAlgebra
      refine ⟨DirectSum.decompose P q k, Subtype.ext ?_⟩
      change G * (DirectSum.decompose P q k : MvPolynomial (Fin (n+1)) ℂ) = p.val
      rw [← DirectSum.coe_decompose_mul_add_of_left_mem P (show G ∈ P d from hg),
        ← hq, DirectSum.decompose_of_mem_same P p.property]
    have : FiniteDimensional ℂ (P k) := finitePiece _ _
    have hle := (Submodule.finrank_mono hker).trans (LinearMap.finrank_range_le m)
    have hsize : finrank ℂ (𝒜 (d+k)) + finrank ℂ (P k) = finrank ℂ (P (d+k)) := by
      have h' := hdim (d+k)
      rw [if_pos h, show d+k-d = k by omega] at h'
      exact h'
    have hsurj : Function.Surjective f := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      apply le_antisymm (Submodule.finrank_le _)
      have := f.finrank_range_add_finrank_ker
      omega
    obtain ⟨p,hp⟩ := hsurj ⟨a,ha⟩
    exact ⟨p.val, p.property, congrArg Subtype.val hp⟩
  · have hi : ∀ p : MvPolynomial (Fin (n+1)) ℂ, p.IsHomogeneous j → aeval x p = 0 → p = 0 := by
      intro p hp hz
      by_contra hn'
      exact h ((hlow p hn' hz).trans ((degreeOf_le_totalDegree p 0).trans_eq (hp.totalDegree hn')))
    obtain ⟨p,hp⟩ := (bij_piece hx j (by simpa [h] using hdim j) hi).surjective ⟨a,ha⟩
    exact ⟨p.val, p.property, congrArg Subtype.val hp⟩

lemma total_surj (φ : MvPolynomial (Fin (n+1)) ℂ →ₐ[ℂ] A)
    (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜]
    (hs : ∀ j a, a ∈ 𝒜 j → ∃ p : MvPolynomial (Fin (n+1)) ℂ, p.IsHomogeneous j ∧ φ p = a) :
    Function.Surjective φ := by
  intro a
  suffices ∀ y : ⨁ i, 𝒜 i, ∃ p, φ p = DirectSum.coeAddMonoidHom 𝒜 y by
    obtain ⟨p,hp⟩ := this (DirectSum.decompose 𝒜 a)
    exact ⟨p, hp.trans (DirectSum.Decomposition.left_inv a)⟩
  intro y
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, by simp⟩
  | of i v =>
    obtain ⟨p,_,hp⟩ := hs i _ v.property
    exact ⟨p, by rwa [DirectSum.coeAddMonoidHom_of]⟩
  | add v w hv hw =>
    obtain ⟨p,hp⟩ := hv
    obtain ⟨q,hq⟩ := hw
    exact ⟨p+q, by simp [hp,hq]⟩
end Presentation

section QuotientPresentation
variable {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜] [∀ j, FiniteDimensional ℂ (𝒜 j)]
    {x : Fin (n+1) → A}

lemma presentation (hx : ∀ i, x i ∈ 𝒜 1)
    (hdim : ∀ j, finrank ℂ (𝒜 j) + (if d ≤ j then
      finrank ℂ (homogeneousSubmodule (Fin (n+1)) ℂ (j-d)) else 0) =
      finrank ℂ (homogeneousSubmodule (Fin (n+1)) ℂ j))
    (hlow : ∀ p : MvPolynomial (Fin (n+1)) ℂ, p ≠ 0 → aeval x p = 0 → d ≤ degreeOf 0 p)
    (hd : 0 < d) {G : MvPolynomial (Fin (n+1)) ℂ}
    (hg : G.IsHomogeneous d) (hn : G ≠ 0) (he : aeval x G = 0) :
    ∃ e : (MvPolynomial (Fin (n+1)) ℂ ⧸ Ideal.span {G}) ≃ₐ[ℂ] A, ∀ j y,
      y ∈ (homogeneousSubmodule (Fin (n+1)) ℂ j).map
        (Ideal.Quotient.mkₐ ℂ (Ideal.span {G})).toLinearMap ↔ e y ∈ 𝒜 j := by
  let I := Ideal.span {G}
  let q := Ideal.Quotient.mkₐ ℂ I
  have hI : ∀ p ∈ I, aeval x p = 0 := by
    intro p hp
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul, he, zero_mul]
  let f := Ideal.Quotient.liftₐ I (aeval x) hI
  have hf : ∀ p, f (q p) = aeval x p := fun p => rfl
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I y
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
      (divides x hlow hd hg hn he hy))
  have hs := eval_surj hx hdim hlow hd hg hn he
  have ht : Function.Surjective f := by
    intro a
    obtain ⟨p,hp⟩ := total_surj (aeval x) 𝒜 hs a
    exact ⟨q p, hp⟩
  refine ⟨AlgEquiv.ofBijective f ⟨hi,ht⟩, fun j y => ?_⟩
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact graded_eval 𝒜 hx (show p.IsHomogeneous j from hp)
  · intro hy
    obtain ⟨p,hp,he⟩ := hs j (f y) hy
    exact ⟨p,hp,hi ((hf p).trans he)⟩
end QuotientPresentation

open scoped nonZeroDivisors
section Rank
variable {R : Type} [CommRing R] [IsDomain R] [Algebra R A] [IsDomain A]

omit [Algebra ℂ A] in
lemma extension (hi : Function.Injective (algebraMap R A))
    (hfin : finrank R A = d) (hd : 0 < d) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra R L) (_ : Algebra (FractionRing R) L)
      (_ : IsScalarTower R (FractionRing R) L) (f : A →ₐ[R] L),
        Function.Injective f ∧ finrank (FractionRing R) L = d := by
  let K := FractionRing R
  let S := Algebra.algebraMapSubmonoid A R⁰
  let L := Localization S
  have hS : S ≤ A⁰ := by
    rintro _ ⟨r,hr,rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr ((map_ne_zero_iff _ hi).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp hr))
  let : IsDomain L := IsLocalization.isDomain_localization hS
  let v : K →+* L := IsLocalization.map L (algebraMap R A)
    (show R⁰ ≤ S.comap (algebraMap R A) from Submonoid.le_comap_map _)
  let : Algebra K L := v.toAlgebra
  have hc : IsScalarTower R K L := by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    rw [IsScalarTower.algebraMap_apply R A L]
    exact (IsLocalization.map_eq (S := K) (Q := L)
      (show R⁰ ≤ S.comap (algebraMap R A) from Submonoid.le_comap_map _) r).symm
  let f := IsScalarTower.toAlgHom R A L
  have hl : IsLocalizedModule R⁰ f.toLinearMap := isLocalizedModule_iff_isLocalization.mpr
    (by change IsLocalization S L; infer_instance)
  have hr : finrank K L = d := by
    rw [IsLocalization.finrank_eq K R⁰ le_rfl, IsLocalizedModule.finrank_eq R⁰ f.toLinearMap le_rfl]
    exact hfin
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (hd.trans_eq hr.symm)
  have hfield := (Algebra.IsIntegral.isField_iff_isField
    (algebraMap K L).injective).mp (Field.toIsField K)
  exact ⟨L, hfield.toField, inferInstanceAs (Algebra R L),
    inferInstanceAs (Algebra K L), hc, f, IsLocalization.injective L hS, hr⟩
end Rank

-- Integral closure and the degree-one grading keep the extra linear
-- form outside the fraction field of the polynomial subring.
section Normalization
open DirectSum
variable {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜] {x : Fin (n+1) → A}

lemma outside (hx : ∀ i, x i ∈ 𝒜 1) (hli : LinearIndependent ℂ x)
    (h0 : ∀ a ∈ 𝒜 0, ∃ c, algebraMap ℂ A c = a)
    (p : MvPolynomial (Fin n) ℂ) : aeval (fun i : Fin n => x i.succ) p ≠ x 0 := by
  let S := Submodule.span ℂ (x '' ({0}ᶜ : Set (Fin (n+1))))
  let y := fun i : Fin n => x i.succ
  have h : (decompose 𝒜 (aeval y p) 1 : A) ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hc : algebraMap ℂ A c ∈ 𝒜 0 := by
        simpa [Algebra.smul_def] using (𝒜 0).smul_mem c (SetLike.one_mem_graded 𝒜)
      rw [aeval_C, decompose_of_mem_ne 𝒜 hc (by decide)]
      exact S.zero_mem
    | add p q hp hq =>
      rw [map_add, decompose_add, DirectSum.add_apply, Submodule.coe_add]
      exact S.add_mem hp hq
    | mul_X p i _ =>
      rw [map_mul, aeval_X, mul_comm, show (1 : ℕ) = 1+0 from rfl,
        coe_decompose_mul_add_of_left_mem 𝒜 (show y i ∈ 𝒜 1 from hx _)]
      obtain ⟨c,hc⟩ := h0 _ (decompose 𝒜 (aeval y p) 0).property
      rw [← hc, mul_comm, ← Algebra.smul_def]
      exact S.smul_mem c (Submodule.subset_span (Set.mem_image_of_mem x
        (show i.succ ∈ ({0}ᶜ : Set (Fin (n+1))) from Fin.succ_ne_zero i)))
  intro he
  change aeval y p = x 0 at he
  rw [he, decompose_of_mem_same 𝒜 (hx _)] at h
  exact hli.notMem_span 0 h

set_option maxHeartbeats 750000 in
lemma normalized_degree [IsDomain A] (hx : ∀ i, x i ∈ 𝒜 1) (hli : LinearIndependent ℂ x)
    (h0 : ∀ a ∈ 𝒜 0, ∃ c, algebraMap ℂ A c = a) (hd : d.Prime)
    (hproj : let R := MvPolynomial (Fin n) ℂ
             let _ : Algebra R A := (aeval (R := ℂ) (fun i : Fin n => x i.succ)).toRingHom.toAlgebra
             Function.Injective (algebraMap R A) ∧ Module.Finite R A ∧ finrank R A = d)
    (p : MvPolynomial (Fin (n+1)) ℂ)
    (hn : p ≠ 0) (he : aeval x p = 0) : d ≤ degreeOf 0 p := by
  let R := MvPolynomial (Fin n) ℂ
  let φ : R →ₐ[ℂ] A := aeval (fun i : Fin n => x i.succ)
  let : Algebra R A := φ.toRingHom.toAlgebra
  have : IsScalarTower ℂ R A := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  obtain ⟨hi,hfinite,hdegree⟩ := hproj
  let K := FractionRing R
  obtain ⟨L,hL,hRL,hKL,hT,f,hf,hr⟩ := extension hi hdegree hd.pos
  let : Algebra ℂ L := ((algebraMap R L).comp (algebraMap ℂ R)).toAlgebra
  have : IsScalarTower ℂ R L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℂ K L := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    rw [IsScalarTower.algebraMap_apply ℂ R L, IsScalarTower.algebraMap_apply ℂ R K,
      IsScalarTower.algebraMap_apply R K L]
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (hd.pos.trans_eq hr.symm)
  let b : Fin n → K := fun i => algebraMap R K (X i)
  have hb : AlgebraicIndependent ℂ b := by
    have hb' : aeval b = IsScalarTower.toAlgHom ℂ R K := by
      ext i
      rw [aeval_X]
      rfl
    change Function.Injective (aeval (R := ℂ) b)
    rw [hb']
    exact IsFractionRing.injective R K
  have hx' : ∀ i, algebraMap K L (b i) = f (x i.succ) := by
    intro i
    unfold b
    rw [← IsScalarTower.algebraMap_apply R K L, ← f.commutes]
    exact congrArg f (aeval_X (fun j : Fin n => x j.succ) i)
  have hz : f (x 0) ∉ Set.range (algebraMap K L) := by
    rintro ⟨z,hz⟩
    have hint : IsIntegral R z := by
      apply (isIntegral_algebraMap_iff (R := R) (algebraMap K L).injective).mp
      rw [hz]
      exact (IsIntegral.of_finite R (x 0)).map f
    obtain ⟨q,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
    rw [← IsScalarTower.algebraMap_apply R K L, ← f.commutes] at hz
    exact outside hx hli h0 q (hf hz)
  exact projection_degree hr hd (f.restrictScalars ℂ) x b hb hx' hz p hn he
end Normalization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
-- Glue the maps induced on degree-zero localizations. The compatibility
-- with constants gives an isomorphism over the specified base field.
section Charts
variable {B : Type} [CommRing B] [Algebra ℂ B]
    {𝒜 : ℕ → Submodule ℂ A} [GradedRing 𝒜]
    {ℬ : ℕ → Submodule ℂ B} [GradedRing ℬ]

omit [GradedRing 𝒜] in
lemma cover_by (e : 𝒜 →+*ᵍ ℬ)
    (hs : ∀ i b, b ∈ ℬ i → ∃ a, a ∈ 𝒜 i ∧ e a = b)
    (y : Proj ℬ) :
    ∃ (i : {i : ℕ // 0 < i}) (x : 𝒜 i.val) (p : Spec (.of (Away ℬ (e x)))),
      Proj.awayι ℬ (e x) (e.map_mem x.property) i.property p = y := by
  let J := Σ i : {i : ℕ // 0 < i}, ↥(𝒜 i.val)
  let u : J → B := fun j => e j.2
  have hcov : ⨆ j : J, Proj.basicOpen ℬ (u j) = ⊤ := by
    apply Proj.iSup_basicOpen_eq_top
    rw [HomogeneousIdeal.irrelevant_eq_span]
    apply Ideal.span_mono
    intro b hb
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hb
    obtain ⟨hpos,hb⟩ := Set.mem_iUnion.mp hi
    obtain ⟨a,ha,rfl⟩ := hs i b hb
    exact ⟨⟨⟨i,hpos⟩,⟨a,ha⟩⟩,rfl⟩
  have hy : y ∈ (⨆ j : J, Proj.basicOpen ℬ (u j)) := by rw [hcov]; trivial
  obtain ⟨⟨i,a⟩,ha⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  refine ⟨i,a,?_⟩
  change y ∈ (Proj.awayι ℬ (e a) (e.map_mem a.property) i.property).opensRange
  rw [Proj.opensRange_awayι]
  exact ha

lemma chart_commutes (e : 𝒜 →+*ᵍ ℬ) {x y z : A} {i j : ℕ} (hx : x ∈ 𝒜 i)
    (hi : 0 < i) (hy : y ∈ 𝒜 j) (hz : z = x * y) (hz' : e z = e x * e y) :
    Spec.map (CommRingCat.ofHom (awayMap ℬ (e.map_mem hy) hz')) ≫
      Spec.map (CommRingCat.ofHom (Away.map e x)) ≫ Proj.awayι 𝒜 x hx hi =
    Spec.map (CommRingCat.ofHom (Away.map e z)) ≫
      Proj.awayι 𝒜 z (show z ∈ 𝒜 (i+j) from hz.symm ▸ SetLike.mul_mem_graded hx hy)
        (by omega) := by
  have h : (awayMap ℬ (e.map_mem hy) hz').comp (Away.map e x) =
      (Away.map e z).comp (awayMap 𝒜 hy hz) := by
    apply RingHom.ext
    intro t
    obtain ⟨n,a,ha,rfl⟩ := Away.mk_surjective 𝒜 hx t
    rw [RingHom.comp_apply, RingHom.comp_apply, Away.map_mk, awayMap_mk, awayMap_mk, Away.map_mk]
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk, Away.val_mk, map_mul, map_pow]
    rfl
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h,
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, Proj.SpecMap_awayMap_awayι]

lemma overlap (e : 𝒜 →+*ᵍ ℬ) {x y : A} {i j : ℕ} (hx : x ∈ 𝒜 i)
    (hi : 0 < i) (hy : y ∈ 𝒜 j) (hj : 0 < j) :
    pullback.fst (Proj.awayι ℬ (e x) (e.map_mem hx) hi)
        (Proj.awayι ℬ (e y) (e.map_mem hy) hj) ≫
      Spec.map (CommRingCat.ofHom (Away.map e x)) ≫ Proj.awayι 𝒜 x hx hi =
    pullback.snd (Proj.awayι ℬ (e x) (e.map_mem hx) hi)
        (Proj.awayι ℬ (e y) (e.map_mem hy) hj) ≫
      Spec.map (CommRingCat.ofHom (Away.map e y)) ≫ Proj.awayι 𝒜 y hy hj := by
  rw [← Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left ℬ (f := e x) (g := e y) (e.map_mem hx) hi
      (e.map_mem hy) hj (map_mul e x y), ← Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right ℬ (f := e x) (g := e y)
      (e.map_mem hx) hi (e.map_mem hy) hj (map_mul e x y), Category.assoc, Category.assoc,
      chart_commutes e hx hi hy rfl, chart_commutes e hy hj hx (mul_comm x y)]
  congr 3
  omega

set_option maxHeartbeats 900000 in
lemma make_map (e : 𝒜 →+*ᵍ ℬ)
    (hs : ∀ i b, b ∈ ℬ i → ∃ a, a ∈ 𝒜 i ∧ e a = b) :
    ∃ f : Proj ℬ ⟶ Proj 𝒜, ∀ (x : A) (i : ℕ) (hx : x ∈ 𝒜 i) (hi : 0 < i),
      Proj.awayι ℬ (e x) (e.map_mem hx) hi ≫ f =
        Spec.map (CommRingCat.ofHom (Away.map e x)) ≫ Proj.awayι 𝒜 x hx hi := by
  let J := Σ i : {i : ℕ // 0 < i}, ↥(𝒜 i.val)
  let U : Scheme.OpenCover (Proj ℬ) :=
    Scheme.Cover.mkOfCovers J (fun j => Spec (.of (Away ℬ (e j.2.val))))
      (fun j => Proj.awayι ℬ (e j.2.val) (e.map_mem j.2.property) j.1.property)
      (fun y => by
        obtain ⟨i,a,p,h⟩ := cover_by e hs y
        exact ⟨⟨i,a⟩,p,h⟩)
  let g := fun j : J => Spec.map (CommRingCat.ofHom (Away.map e j.2.val)) ≫
    Proj.awayι 𝒜 j.2.val j.2.property j.1.property
  have hg : ∀ i j : J, pullback.fst (U.f i) (U.f j) ≫ g i =
      pullback.snd (U.f i) (U.f j) ≫ g j :=
    fun i j => overlap e i.2.property i.1.property j.2.property j.1.property
  exact ⟨U.glueMorphisms g hg, fun x i hx hi =>
    U.ι_glueMorphisms g hg (⟨⟨i,hi⟩,⟨x,hx⟩⟩ : J)⟩

set_option maxHeartbeats 900000 in
lemma test_map {X : Scheme} (f g : Proj 𝒜 ⟶ X)
    (h : ∀ (x : A) (i : ℕ) (hx : x ∈ 𝒜 i) (hi : 0 < i),
      Proj.awayι 𝒜 x hx hi ≫ f = Proj.awayι 𝒜 x hx hi ≫ g) : f = g := by
  let J := Σ i : {i : ℕ // 0 < i}, ↥(𝒜 i.val)
  let U : Scheme.OpenCover (Proj 𝒜) :=
    Scheme.Cover.mkOfCovers J (fun j => Spec (.of (Away 𝒜 j.2.val)))
      (fun j => Proj.awayι 𝒜 j.2.val j.2.property j.1.property)
      (fun y => by
        obtain ⟨i,a,p,h⟩ := cover_by (GradedRingHom.id 𝒜) (fun _ b hb => ⟨b,hb,rfl⟩) y
        exact ⟨⟨i,a⟩,p,h⟩)
  exact U.hom_ext f g (fun j : J => h _ _ j.2.property j.1.property)

lemma charts_identity (t : 𝒜 →+*ᵍ 𝒜) (ht : t = GradedRingHom.id 𝒜)
    (h : Proj 𝒜 ⟶ Proj 𝒜)
    (hh : ∀ (x : A) (i : ℕ) (hx : x ∈ 𝒜 i) (hi : 0 < i),
      Proj.awayι 𝒜 (t x) (t.map_mem hx) hi ≫ h =
        Spec.map (CommRingCat.ofHom (Away.map t x)) ≫ Proj.awayι 𝒜 x hx hi) :
    h = 𝟙 _ := by
  subst t
  apply test_map
  intro x i hx hi
  have he : Away.map (GradedRingHom.id 𝒜) x = RingHom.id (Away 𝒜 x) := by
    apply RingHom.ext
    intro z
    obtain ⟨k,a,ha,rfl⟩ := Away.mk_surjective 𝒜 hx z
    rw [Away.map_mk]
    rfl
  have hv := hh x i hx hi
  rw [he] at hv
  change Proj.awayι 𝒜 x hx hi ≫ h =
    Spec.map (𝟙 (CommRingCat.of (Away 𝒜 x))) ≫ Proj.awayι 𝒜 x hx hi at hv
  rw [Spec.map_id, Category.id_comp] at hv
  rw [Category.comp_id]
  exact hv

lemma charts_inverse (e : 𝒜 →+*ᵍ ℬ) (u : ℬ →+*ᵍ 𝒜)
    (he : ∀ x, u (e x) = x)
    (f : Proj ℬ ⟶ Proj 𝒜) (g : Proj 𝒜 ⟶ Proj ℬ)
    (hf : ∀ (x : A) (i : ℕ) (hx : x ∈ 𝒜 i) (hi : 0 < i),
      Proj.awayι ℬ (e x) (e.map_mem hx) hi ≫ f =
        Spec.map (CommRingCat.ofHom (Away.map e x)) ≫ Proj.awayι 𝒜 x hx hi)
    (hg : ∀ (x : B) (i : ℕ) (hx : x ∈ ℬ i) (hi : 0 < i),
      Proj.awayι 𝒜 (u x) (u.map_mem hx) hi ≫ g =
        Spec.map (CommRingCat.ofHom (Away.map u x)) ≫ Proj.awayι ℬ x hx hi) :
    g ≫ f = 𝟙 _ := by
  apply charts_identity (u.comp e) (GradedRingHom.ext he)
  intro x i hx hi
  have hmaps : (Away.map u (e x)).comp (Away.map e x) = Away.map (u.comp e) x :=
    RingHom.ext (Away.map_map e u x)
  rw [← hmaps]
  change Proj.awayι 𝒜 (u (e x)) (u.map_mem (e.map_mem hx)) hi ≫ g ≫ f =
    Spec.map (CommRingCat.ofHom ((Away.map u (e x)).comp (Away.map e x))) ≫
      Proj.awayι 𝒜 x hx hi
  rw [← Category.assoc, hg (e x) i (e.map_mem hx) hi, Category.assoc, hf x i hx hi,
    ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

lemma constants (e : 𝒜 →+*ᵍ ℬ) (r : ℂ →+* 𝒜 0) (s : ℂ →+* ℬ 0)
    (he : ∀ c, e (r c) = (s c : B)) (x : A) :
    (Away.map e x).comp ((fromZeroRingHom 𝒜 (Submonoid.powers x)).comp r) =
      (fromZeroRingHom ℬ (Submonoid.powers (e x))).comp s := by
  apply RingHom.ext
  intro c
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
  change HomogeneousLocalization.map e _ (HomogeneousLocalization.mk _) =
    HomogeneousLocalization.mk _
  rw [HomogeneousLocalization.map_mk]
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
  congr 1
  · exact he c
  · exact Subtype.ext (map_one e)

set_option maxHeartbeats 750000 in
lemma projective_iso (e : A ≃ₐ[ℂ] B) (he : ∀ i x, x ∈ 𝒜 i ↔ e x ∈ ℬ i)
    (r : ℂ →+* 𝒜 0) (s : ℂ →+* ℬ 0) (h : ∀ c, e (r c) = (s c : B)) :
    Nonempty (Over.mk (Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom s)) ≅
      Over.mk (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom r))) := by
  let t : 𝒜 →+*ᵍ ℬ := ⟨e.toRingEquiv.toRingHom, fun {i x} => (he i x).mp⟩
  let u : ℬ →+*ᵍ 𝒜 := ⟨e.symm.toRingEquiv.toRingHom, fun {i x} hx =>
    (he i _).mpr (by simpa using hx)⟩
  have htu : ∀ x, t (u x) = x := e.apply_symm_apply
  have hut : ∀ x, u (t x) = x := e.symm_apply_apply
  have hs : ∀ i b, b ∈ ℬ i → ∃ a, a ∈ 𝒜 i ∧ t a = b :=
    fun _ b hb => ⟨u b, u.map_mem hb, htu b⟩
  obtain ⟨f,hf⟩ := make_map t hs
  obtain ⟨g,hg⟩ := make_map u (fun _ a ha => ⟨t a, t.map_mem ha, hut a⟩)
  let w : Proj ℬ ≅ Proj 𝒜 :=
    ⟨f,g,charts_inverse u t htu g f hg hf,charts_inverse t u hut f g hf hg⟩
  refine ⟨Over.isoMk w ?_⟩
  change f ≫ Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom r) =
    Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom s)
  apply test_map
  intro b i hb hi
  obtain ⟨a, ha, rfl⟩ := hs i b hb
  rw [← Category.assoc, hf a i ha hi, Category.assoc, ← Category.assoc (Proj.awayι 𝒜 a ha hi),
    Proj.awayι_toSpecZero, ← Category.assoc (Proj.awayι ℬ _ _ _), Proj.awayι_toSpecZero]
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, constants t r s h a]
end Charts

lemma projective_transfer {X Y : Scheme.{0}} {s : X ⟶ Spec (.of ℂ)} {t : Y ⟶ Spec (.of ℂ)}
    (e : Over.mk s ≅ Over.mk t) (h : IsProjectiveOverC t) : IsProjectiveOverC s := by
  obtain ⟨m,i,hi,he⟩ := h
  have : IsIso e.hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).mapIso e).hom)
  refine ⟨m,e.hom.left ≫ i, inferInstance, ?_⟩
  rw [Category.assoc,he]
  exact Over.w e.hom

set_option maxHeartbeats 1000000 in
lemma avoid_base (h2 : H2) (hd : d.Prime) (hn : 4*d+2 ≤ n)
    [IsDomain A] [Algebra.FiniteType ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜] [∀ j, FiniteDimensional ℂ (𝒜 j)]
    (h0 : ∀ a ∈ 𝒜 0, ∃ c, algebraMap ℂ A c = a)
    (hdim : (∀ j, finrank ℂ (𝒜 j) + (if d ≤ j then finrank ℂ (polyGrading n (j-d)) else 0) =
        finrank ℂ (polyGrading n j)))
    (hs : (∀ w : A →ₐ[ℂ] ℂ, (∃ i > 0, ∃ a ∈ 𝒜 i, w a ≠ 0) →
        ∃ r > 0, ∃ a ∈ 𝒜 r, ∃ b ∈ 𝒜 (r+1), w a ≠ 0 ∧ w b ≠ 0 ∧
          Algebra.Smooth ℂ (Localization.Away a)))
    (hr : (∀ x : Fin (n+1) → A, (∀ i, x i ∈ 𝒜 1) → LinearIndependent ℂ x →
        ∀ t : Finset (Fin (n+1)), t.card < 2*d → ∀ i ∉ t, ∀ a : A,
          x i * a ∈ Ideal.span (x '' (t : Set (Fin (n+1)))) →
            a ∈ Ideal.span (x '' (t : Set (Fin (n+1)))))) :
    ((HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤
        (Ideal.span (𝒜 1 : Set A)).radical) := by
  by_contra h
  obtain ⟨x,hx,hli,k,c,m,t,hm,hk,hkn,hc,hmon,hdp,hlog,hsz,a,ha,hjets⟩ :=
    h2 d n hd hn A 𝒜 h0 hdim hs h
  have ht : t.card ≤ 2*d := tangent_bound hm hk hkn hc hmon hdp hlog hsz
  obtain ⟨p,hp,hne,he⟩ := degree_relation hx hdim
  have hsmall : ∀ j < d, finrank ℂ (𝒜 j) =
      finrank ℂ (homogeneousSubmodule (Fin (n+1)) ℂ j) := by
    intro j hj
    simpa [not_le.mpr hj, polyGrading] using hdim j
  apply hne
  apply arc_impossible hx t _ (IsScalarTower.toAlgHom ℂ A (Localization.Away a))
    hjets hsmall d le_rfl p hp he
  intro u hu i hi hi'
  exact hr x hx hli u ((Finset.card_lt_card ⟨hu,fun h' => hi' (h' hi)⟩).trans_le ht) i hi'

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_290955.main := by
  intro h1 h2 d hd
  refine ⟨4*d+2, ?_⟩
  intro n hn F hF hne hsm X s _ hp hs
  obtain ⟨Y,f,hf,hproper,hg,⟨e₀⟩⟩ := hs
  obtain ⟨A,ca,da,aa,𝒜,ga,ft,hdj,h0,⟨e₁⟩,hdim,hpunct,hreg⟩ :=
    h1 d n hd hn F hF hne hsm Y f hf hproper hg (projective_transfer e₀ hp)
  have hbase := avoid_base h2 hd hn 𝒜 h0 hdim hpunct hreg
  obtain ⟨x,hx,hli,hproj⟩ := normalize 𝒜 hd h0 hdim hbase
  have hlow := normalized_degree hx hli h0 hd hproj
  obtain ⟨G,hG,hGn,hGe⟩ := degree_relation hx hdim
  obtain ⟨e,he⟩ := presentation hx hdim hlow hd.pos hG hGn hGe
  let : GradedRing (hypersurfaceGrading G) := hypersurfaceGradedRing hG
  obtain ⟨e₂⟩ := projective_iso (𝒜 := hypersurfaceGrading G) (ℬ := 𝒜) e he
    (complexToHypersurfaceDegZero G hG) (algebraMap ℂ (𝒜 0)) (fun c => e.commutes c)
  exact ⟨d, hd.pos, G, hG, hGn, ⟨e₀.symm ≪≫ e₁ ≪≫ e₂⟩⟩

end

end OMA.R_mo_290955_R1
