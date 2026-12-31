import OMAStatements.S_mo_412666

-- Reduction mo-412666.R1 of Unirationality of moduli of curves in char $p$
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_412666_R1

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_412666
open MvPolynomial

/-- The classical moduli input, with a birational hypersurface presentation.
Over a perfect field the expected construction after coarse moduli existence
and irreducibility is a separating transcendence basis and a primitive element. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ), 2 ≤ g →
    let k := AlgebraicClosure (ZMod p)
    let d := 3 * g - 3
    ∃ (M : Over (Spec (CommRingCat.of k))) (c : Classifying k g M),
      IsCoarseModuliSpace c ∧
      ∃ F : MvPolynomial (Fin (d+1)) k, 0 < degreeOf (Fin.last d) F ∧
        let A := MvPolynomial (Fin (d+1)) k ⧸ Ideal.span {F}
        IsDomain A ∧
        ∃ j : (Spec (.of A)).PartialMap M.left,
          IsOpenImmersion j.hom ∧ IsDominant j.hom ∧
          j.hom ≫ M.hom = j.domain.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k A))

/-- The open interpolation problem. Outside the explicit power covers, fill
a finite box with solutions y. On each coordinate line the entries of
r times (1,y) must fit univariate polynomials of degree at most D.
The first d coordinates where r is nonzero must cover a second finite box.
Only values on the input box are constrained. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ g₀ : ℕ, ∀ g : ℕ, g₀ ≤ g →
    let k := AlgebraicClosure (ZMod p)
    let d := 3 * g - 3
    ∀ (M : Over (Spec (CommRingCat.of k))) (c : Classifying k g M),
    IsCoarseModuliSpace c →
    ∀ F : MvPolynomial (Fin (d+1)) k, 0 < degreeOf (Fin.last d) F →
    let A := MvPolynomial (Fin (d+1)) k ⧸ Ideal.span {F}
    IsDomain A →
    ∀ j : (Spec (.of A)).PartialMap M.left,
    IsOpenImmersion j.hom → IsDominant j.hom →
    j.hom ≫ M.hom = j.domain.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) →
    (∃ (e : ℕ) (P Q : MvPolynomial (Fin d) k), Q ≠ 0 ∧
      F = rename Fin.castSucc Q * X (Fin.last d) ^ (p ^ e) - rename Fin.castSucc P) ∨
    ∃ (D : ℕ) (S V : Fin d → Finset k)
        (r : (Fin d → k) → k) (y : (Fin d → k) → Fin (d+1) → k),
      0 < D ∧
      (∀ i, max D ((d+1) * (F.totalDegree * D)) < (S i).card ∧
        (d * D) ^ (d - 1) < (V i).card) ∧
      (∀ x, (∀ i, x i ∈ S i) → MvPolynomial.eval (y x) F = 0) ∧
      (∀ x, (∀ i, x i ∈ S i) → ∀ i, ∀ j : Option (Fin (d+1)),
        ∃ p : Polynomial k, p.natDegree ≤ D ∧ ∀ a ∈ S i,
          let t := Function.update x i a
          p.eval a = r t * j.elim 1 (y t)) ∧
      ∀ v, (∀ i, v i ∈ V i) → ∃ x, (∀ i, x i ∈ S i) ∧ r x ≠ 0 ∧ y x ∘ Fin.castSucc = v

variable {k : Type} [Field k] {d m D : ℕ}

/-- Evaluation on a box bounds the size of any independent family of bounded degree. -/
lemma box_rank [Infinite k] {I : Type} [Fintype I]
    (u : I → MvPolynomial (Fin d) k) (hu : LinearIndependent k u)
    (b : Fin d → ℕ) (hdeg : ∀ j i, degreeOf i (u j) ≤ b i) :
    Fintype.card I ≤ ∏ i, (b i + 1) := by
  classical
  choose S hS using fun i => Infinite.exists_subset_card_eq k (b i + 1)
  let v : I → ((i : Fin d) → ↥(S i)) → k := fun j x => MvPolynomial.eval (fun i => (x i : k)) (u j)
  have hv : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    apply Fintype.linearIndependent_iff.mp hu
    apply eq_zero_of_eval_zero_at_prod_finset _ S
    · intro i
      rw [hS]
      apply Nat.lt_succ_of_le
      apply (degreeOf_sum_le _ _ _).trans
      apply Finset.sup_le
      intro j _
      rw [smul_eq_C_mul]
      exact (degreeOf_C_mul_le _ _ _).trans (hdeg j i)
    · intro x hx
      have e := congrFun hg (fun i => ⟨x i, hx i⟩)
      simpa [Finset.sum_apply, v, smul_eq_C_mul] using e
  simpa [Module.finrank_pi, Fintype.card_pi, hS] using hv.fintype_card_le_finrank

lemma independent_powers {A T : Type} [CommRing A] [CommRing T] [Algebra A T]
    {x : T} (h : Transcendental A x) (N : ℕ) :
    LinearIndependent A (fun i : Fin N => x ^ (i : ℕ)) := by
  have hu := (Polynomial.basisMonomials A).linearIndependent.map'
    (Polynomial.aeval x).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp h))
  have hv := hu.comp (fun i : Fin N => (i : ℕ)) Fin.val_injective
  simpa [Function.comp_def, Polynomial.coe_basisMonomials] using hv

/-- A coordinate transcendental over the image would let us multiply all m
columns by any number of its powers, retaining independence. In the enlarged
box only one side length grows. Its other d-1 sides give the rank threshold. -/
lemma rank_forces_algebraic [Infinite k] {T : Type} [CommRing T] [Algebra k T]
    (A : Subalgebra k T) (ι : MvPolynomial (Fin d) k →ₐ[k] T)
    (z : Fin m → A) (hz : LinearIndependent k z)
    (u : Fin m → MvPolynomial (Fin d) k) (hdeg : ∀ j i, degreeOf i (u j) ≤ D)
    (r : T) (hr : ∀ j, r * ι (u j) = z j)
    (hsize : (D + 1) ^ (d - 1) < m) (i : Fin d) :
    IsAlgebraic A (ι (X i)) := by
  by_contra ht
  let K := (D + 1) ^ (d - 1)
  let r0 := K * D
  have hi := linearIndependent_smul hz (independent_powers ht (r0 + 1))
  let v : (Fin m × Fin (r0+1)) → MvPolynomial (Fin d) k :=
    fun a => u a.1 * X i ^ (a.2 : ℕ)
  have hv : LinearIndependent k v := by
    apply LinearIndependent.of_comp ((LinearMap.mulLeft k r).comp ι.toLinearMap)
    have he : ⇑((LinearMap.mulLeft k r).comp ι.toLinearMap) ∘ v =
        fun a : Fin m × Fin (r0+1) => z a.1 • ι (X i) ^ (a.2 : ℕ) := by
      funext a
      change r * ι (u a.1 * X i ^ (a.2 : ℕ)) = (z a.1 : T) * _
      rw [map_mul, map_pow, ← mul_assoc, hr]
    rw [he]
    exact hi
  let b : Fin d → ℕ := fun j => D + if j = i then r0 else 0
  have hd : ∀ a j, degreeOf j (v a) ≤ b j := by
    intro a j
    apply (degreeOf_mul_le _ _ _).trans
    dsimp only [b]
    refine Nat.add_le_add (hdeg a.1 j) ((degreeOf_pow_le _ _ _).trans ?_)
    rw [degreeOf_X]
    split <;> simp [Nat.le_of_lt_succ a.2.isLt]
  have hb : ∏ j, (b j + 1) = K * (D + r0 + 1) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have h : ∀ j ∈ (Finset.univ.erase i), b j + 1 = D + 1 :=
      fun j hj => by simp [b, (Finset.mem_erase.mp hj).1]
    rw [Finset.prod_eq_pow_card h, Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp [b, K]
  have h := box_rank v hv b hd
  rw [hb, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  have hi' : (K + 1) * (r0 + 1) ≤ K * (D + r0 + 1) :=
    (Nat.mul_le_mul_right _ (show K + 1 ≤ m from hsize)).trans h
  unfold r0 at hi'
  nlinarith

/-- A map of domains with no drop in finite transcendence degree is injective. -/
lemma no_drop {B T : Type} [CommRing B] [IsDomain B] [Algebra k B]
    [CommRing T] [IsDomain T] [Algebra k T] (f : B →ₐ[k] T)
    (hB : Algebra.trdeg k B ≤ Cardinal.mk (Fin d))
    (hr : Cardinal.mk (Fin d) ≤ Algebra.trdeg k f.range) : Function.Injective f := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k f.range
  choose y hy using fun i : s => f.rangeRestrict_surjective i.val
  have hi : AlgebraicIndependent k (f.rangeRestrict ∘ y) := by
    rw [show (f.rangeRestrict ∘ y) = (Subtype.val : s → f.range) from funext hy]
    exact hs.1
  have hy' := AlgebraicIndependent.of_comp _ hi
  have ht : IsTranscendenceBasis k y :=
    hy'.isTranscendenceBasis_of_trdeg_le (hB.trans_lt (by simp))
      (hB.trans (by rw [hs.cardinalMk_eq_trdeg]; exact hr))
  have h0 : ∀ a : B, f.rangeRestrict a = 0 → a = 0 := by
    intro a ha
    by_contra hn
    obtain ⟨b, hb, c, hc⟩ := (ht.isAlgebraic.1 a).exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero hn)
    have hb' : (b : B) ∈ (aeval (R := k) y).range := by
      rw [aeval_range]
      exact b.property
    obtain ⟨p, hp⟩ := hb'
    change aeval y p = (b : B) at hp
    have he : aeval (f.rangeRestrict ∘ y) p = 0 := by
      change (aeval (fun i => f.rangeRestrict (y i))) p = 0
      rw [← comp_aeval, AlgHom.comp_apply, hp]
      change (b : B) = a * c at hc
      rw [hc, map_mul, ha, zero_mul]
    have e := algebraicIndependent_iff.mp hi p he
    exact hb (Subtype.ext (by simpa [e] using hp.symm))
  intro a b hab
  apply sub_eq_zero.mp
  apply h0
  rw [map_sub, sub_eq_zero]
  exact Subtype.ext hab

lemma localized_injective [Infinite k] {B T : Type} [CommRing B] [IsDomain B] [Algebra k B]
    [CommRing T] [Algebra k T] [Algebra (MvPolynomial (Fin d) k) T]
    [IsScalarTower k (MvPolynomial (Fin d) k) T]
    (q : MvPolynomial (Fin d) k) [IsLocalization.Away q T] (hq : q ≠ 0)
    (f : B →ₐ[k] T) (hB : Algebra.trdeg k B ≤ Cardinal.mk (Fin d))
    (b : Fin m → B) (u : Fin m → MvPolynomial (Fin d) k)
    (hu : LinearIndependent k u) (hdeg : ∀ j i, degreeOf i (u j) ≤ D)
    (a : T) (ha' : IsUnit a) (he : ∀ j, a * f (b j) = algebraMap _ T (u j))
    (hsize : (D + 1) ^ (d - 1) < m) : Function.Injective f := by
  let : IsDomain T := IsLocalization.Away.isDomain T hq
  let ι := IsScalarTower.toAlgHom k (MvPolynomial (Fin d) k) T
  have hj : Function.Injective ι :=
    IsLocalization.injective T (powers_le_nonZeroDivisors_of_noZeroDivisors hq)
  let z : Fin m → f.range := f.rangeRestrict ∘ b
  have hz : LinearIndependent k z := by
    apply LinearIndependent.of_comp
      ((LinearMap.mulLeft k a).comp (f.range.val.toLinearMap))
    have e : ⇑((LinearMap.mulLeft k a).comp (f.range.val.toLinearMap)) ∘ z =
        ι.toLinearMap ∘ u := funext he
    rw [e]
    exact hu.map' _ (LinearMap.ker_eq_bot.mpr hj)
  let r : T := ↑(ha'.unit⁻¹)
  have hra : r * a = 1 := ha'.unit.inv_mul
  have hr : ∀ j, r * ι (u j) = z j := by
    intro j
    change r * algebraMap _ T (u j) = f (b j)
    rw [← he, ← mul_assoc, hra, one_mul]
  have hx := rank_forces_algebraic f.range ι z hz u hdeg r hr hsize
  have ha : ∀ p, IsAlgebraic f.range (ι p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, ι.commutes, IsScalarTower.algebraMap_apply k f.range T]
      exact isAlgebraic_algebraMap _
    | add p t hp ht => rw [map_add]; exact hp.add ht
    | mul_X p i hp => rw [map_mul]; exact hp.mul (hx i)
  have : Algebra.IsAlgebraic f.range T := by
    constructor
    intro t
    obtain ⟨n, a, h⟩ := IsLocalization.Away.surj q t
    apply IsAlgebraic.of_mul ((IsLocalization.Away.algebraMap_isUnit (S := T) q).pow n).mem_nonZeroDivisors
      ((ha q).pow n)
    rw [mul_comm, h]
    exact ha a
  apply no_drop f hB
  have ht := trdeg_add_eq k f.range (A := T)
  rw [trdeg_eq_zero (R := f.range), add_zero] at ht
  rw [ht]
  exact ((algebraicIndependent_X (Fin d) k).map' hj).cardinalMk_le_trdeg

variable {L N : ℕ}

/-- Clear a common denominator in a polynomial with bounded individual degrees.
The same numerator works for evaluation at field points and in a localization. -/
lemma clear_box (q : MvPolynomial (Fin d) k) (u : Fin m → MvPolynomial (Fin d) k)
    (hq : ∀ i, degreeOf i q ≤ D) (hu : ∀ j i, degreeOf i (u j) ≤ D)
    (p : MvPolynomial (Fin m) k) (hp : ∀ j, degreeOf j p ≤ L) :
    ∃ P : MvPolynomial (Fin d) k, (∀ i, degreeOf i P ≤ m * (L * D)) ∧
      ∀ (T : Type) [CommRing T] [Algebra k T] (φ : MvPolynomial (Fin d) k →ₐ[k] T)
        (y : Fin m → T), (∀ j, φ q * y j = φ (u j)) →
        φ P = (φ q ^ L) ^ m * aeval y p := by
  classical
  let term := fun s : Fin m →₀ ℕ =>
    C (coeff s p) * ∏ j, (u j ^ s j * q ^ (L - s j))
  refine ⟨∑ s ∈ p.support, term s, ?_, ?_⟩
  · intro i
    apply (degreeOf_sum_le _ _ _).trans
    apply Finset.sup_le
    intro s hs
    refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
    have h : ∀ j, degreeOf i (u j ^ s j * q ^ (L - s j)) ≤ L * D := by
      intro j
      apply (degreeOf_mul_le _ _ _).trans
      have e := (le_degreeOf_of_mem_support j hs).trans (hp j)
      apply (Nat.add_le_add ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (hu j i)))
        ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (hq i)))).trans
      rw [← Nat.add_mul, Nat.add_sub_of_le e]
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun j _ => h j)
  · intro T _ _ φ y hy
    rw [map_sum]
    conv_rhs => arg 2; arg 2; rw [p.as_sum]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    dsimp only [term]
    rw [map_mul, map_prod, aeval_monomial, Finsupp.prod_fintype _ _ (by simp),
      ← MvPolynomial.algebraMap_eq, φ.commutes]
    have h : ∀ j, φ (u j ^ s j * q ^ (L - s j)) = φ q ^ L * y j ^ s j := by
      intro j
      have e := (le_degreeOf_of_mem_support j hs).trans (hp j)
      rw [map_mul, map_pow, map_pow, ← hy, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_of_le e]
    simp_rw [h]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring

variable {B : Type} [CommRing B] [Algebra k B]

/-- Relations that hold on the sampled points descend through the presentation. -/
lemma interpolate_chart (b : Fin m → B) (hb : Function.Surjective (aeval (R := k) b))
    (E : Finset (MvPolynomial (Fin m) k))
    (he : RingHom.ker (aeval (R := k) b).toRingHom = Ideal.span (E : Set _))
    (q : MvPolynomial (Fin d) k) (u : Fin m → MvPolynomial (Fin d) k)
    (hq : ∀ i, degreeOf i q ≤ D) (hu : ∀ j i, degreeOf i (u j) ≤ D)
    (S : Fin d → Finset k) (hs : ∀ i, m * (E.sup totalDegree * D) < (S i).card)
    (y : {x : Fin d → k // ∀ i, x i ∈ S i} → Fin m → k)
    (hy : ∀ x j, MvPolynomial.eval x.val q * y x j = MvPolynomial.eval x.val (u j))
    (hE : ∀ x, ∀ p ∈ E, MvPolynomial.eval (y x) p = 0) :
    ∃ f : B →ₐ[k] Localization.Away q, ∀ j,
      algebraMap _ _ q * f (b j) = algebraMap _ _ (u j) := by
  let T := Localization.Away q
  let ι := IsScalarTower.toAlgHom k (MvPolynomial (Fin d) k) T
  let z : Fin m → T := fun j => IsLocalization.Away.invSelf q * ι (u j)
  have hz : ∀ j, ι q * z j = ι (u j) := by
    intro j
    change algebraMap _ T q * (IsLocalization.Away.invSelf q * ι (u j)) = _
    rw [← mul_assoc, IsLocalization.Away.mul_invSelf, one_mul]
  have hker : RingHom.ker (aeval (R := k) b).toRingHom ≤
      RingHom.ker (aeval (R := k) z).toRingHom := by
    rw [he, Ideal.span_le]
    intro p hp
    change p ∈ E at hp
    change aeval z p = 0
    obtain ⟨P, hd, hP⟩ := clear_box q u hq hu p (L := E.sup totalDegree)
      (fun j => (degreeOf_le_totalDegree p j).trans (Finset.le_sup hp))
    have hv : P = 0 := by
      apply eq_zero_of_eval_zero_at_prod_finset P S (fun i => (hd i).trans_lt (hs i))
      intro t ht
      let x : {x : Fin d → k // ∀ i, x i ∈ S i} := ⟨t, ht⟩
      have h := hP k (aeval t) (y x) (hy x)
      rw [aeval_eq_eval, aeval_eq_eval, hE x p hp, mul_zero] at h
      exact h
    have heq := hP T ι z hz
    rw [hv, map_zero] at heq
    exact (((IsLocalization.Away.algebraMap_isUnit (S := T) q).pow _).pow _).mul_right_eq_zero.mp heq.symm
  refine ⟨AlgHom.liftOfSurjective _ hb _ hker, fun j => ?_⟩
  conv_lhs => arg 2; arg 2; rw [← aeval_X (R := k) b j]
  rw [AlgHom.liftOfSurjective_apply, aeval_X]
  exact hz j

/-- Enough independent sample columns force the chart map to be dominant,
even when the differential of the parametrization vanishes. -/
lemma samples_injective [Infinite k] [IsDomain B] {n : ℕ} (b : Fin m → B)
    (hB : Algebra.trdeg k B ≤ Cardinal.mk (Fin d))
    (q : MvPolynomial (Fin d) k) (u : Fin m → MvPolynomial (Fin d) k)
    (hq : ∀ i, degreeOf i q ≤ D) (hu : ∀ j i, degreeOf i (u j) ≤ D)
    (f : B →ₐ[k] Localization.Away q)
    (hf : ∀ j, algebraMap _ _ q * f (b j) = algebraMap _ _ (u j))
    (h0 : q ≠ 0)
    {G : Type} (x : G → Fin d → k) (y : G → Fin m → k)
    (hq0 : ∀ t, MvPolynomial.eval (x t) q ≠ 0)
    (hy : ∀ t j, MvPolynomial.eval (x t) q * y t j = MvPolynomial.eval (x t) (u j))
    (w : Fin n → MvPolynomial (Fin m) k) (hw : ∀ l j, degreeOf j (w l) ≤ N)
    (hi : LinearIndependent k (fun l t => MvPolynomial.eval (y t) (w l)))
    (hsize : (m * (N * D) + 1) ^ (d - 1) < n) :
    Function.Injective f := by
  classical
  choose P hd hp using fun l => clear_box q u hq hu (w l) (hw l)
  have hP : LinearIndependent k P := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply Fintype.linearIndependent_iff.mp hi
    funext t
    have he := congrArg (aeval (R := k) (x t)) hc
    rw [map_sum, map_zero] at he
    have hv : ∀ l, aeval (x t) (P l) =
        (MvPolynomial.eval (x t) q ^ N) ^ m * MvPolynomial.eval (y t) (w l) := fun l =>
      hp l k (aeval (x t)) (y t) (hy t)
    simp only [map_smul, hv, smul_eq_mul] at he
    have hne := pow_ne_zero m (pow_ne_zero N (hq0 t))
    apply mul_left_cancel₀ hne
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero,
      Finset.mul_sum]
    simpa only [mul_left_comm ((MvPolynomial.eval (x t) q ^ N) ^ m)] using he
  let T := Localization.Away q
  let ι := IsScalarTower.toAlgHom k (MvPolynomial (Fin d) k) T
  apply localized_injective q h0 f hB (fun l => aeval b (w l)) P hP hd
    ((ι q ^ N) ^ m) (((IsLocalization.Away.algebraMap_isUnit (S := T) q).pow N).pow m) _ hsize
  intro l
  have h := hp l T ι (fun j => f (b j)) hf
  rw [← comp_aeval, AlgHom.comp_apply] at h
  exact h.symm

/-- Regard a univariate polynomial as a polynomial in just one chosen coordinate. -/
lemma one_axis (i : Fin d) (p : Polynomial k) :
    ∃ P : MvPolynomial (Fin d) k,
      (∀ j, degreeOf j P ≤ if j = i then p.natDegree else 0) ∧
      ∀ x : Fin d → k, MvPolynomial.eval x P = p.eval (x i) := by
  refine ⟨∑ r ∈ Finset.range (p.natDegree + 1), C (p.coeff r) * X i ^ r, ?_, ?_⟩
  · intro j
    apply (degreeOf_sum_le _ _ _).trans
    apply Finset.sup_le
    intro r hr
    refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_pow_le _ _ _).trans ?_)
    rw [degreeOf_X]
    split <;> simp [Nat.le_of_lt_succ (Finset.mem_range.mp hr)]
  · intro x
    rw [Polynomial.eval_eq_sum_range]
    simp

/-- Assemble univariate restrictions on a box. Only the samples have to agree. -/
lemma box_extend (S : Fin d → Finset k) (hs : ∀ i, D < (S i).card)
    (f : (Fin d → k) → k)
    (hf : ∀ x, (∀ j, x j ∈ S j) → ∀ i, ∃ p : Polynomial k, p.natDegree ≤ D ∧
      ∀ a ∈ S i, p.eval a = f (Function.update x i a)) :
    ∃ P : MvPolynomial (Fin d) k, (∀ i, degreeOf i P ≤ D) ∧
      ∀ x, (∀ j, x j ∈ S j) → MvPolynomial.eval x P = f x := by
  classical
  have step : ∀ (J : Finset (Fin d)) (a : Fin d → k), (∀ j, a j ∈ S j) →
      ∃ P : MvPolynomial (Fin d) k, (∀ j, degreeOf j P ≤ if j ∈ J then D else 0) ∧
        ∀ x, (∀ j, x j ∈ S j) → MvPolynomial.eval x P = f (fun j => if j ∈ J then x j else a j) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro a _
      exact ⟨C (f a), by simp, by simp⟩
    | @insert i J hi ih =>
      intro a ha
      obtain ⟨A, hA, hc⟩ := Finset.exists_subset_card_eq (hs i)
      have aux : ∀ t ∈ A, ∀ j, Function.update a i t j ∈ S j := by
        intro t ht j
        by_cases e : j = i
        · subst j; simpa using hA ht
        · simpa [Function.update_of_ne e] using ha j
      choose! P hd hv using fun t ht => ih (Function.update a i t) (aux t ht)
      choose Q hdQ hvQ using fun t => one_axis i (Lagrange.basis A id t)
      refine ⟨∑ t ∈ A, P t * Q t, ?_, ?_⟩
      · intro j
        apply (degreeOf_sum_le _ _ _).trans
        apply Finset.sup_le
        intro t ht
        apply (degreeOf_mul_le _ _ _).trans
        apply (Nat.add_le_add (hd t ht j) (hdQ t j)).trans
        rw [Lagrange.natDegree_basis (Set.injOn_id _) ht, hc]
        by_cases e : j = i
        · subst j; simp [hi]
        · simp [e]
      · intro x hx
        let z := fun j => if j ∈ insert i J then x j else a j
        have hz : ∀ j, z j ∈ S j := by
          intro j
          dsimp only [z]
          split
          · exact hx j
          · exact ha j
        obtain ⟨p, hD, he⟩ := hf z hz i
        have hdeg : p.degree < (A.card : WithBot ℕ) :=
          Polynomial.degree_le_natDegree.trans_lt
            (WithBot.coe_lt_coe.mpr (hc ▸ Nat.lt_succ_of_le hD))
        have hp := Lagrange.eq_interpolate_of_eval_eq (s := A)
          (fun t => f (Function.update z i t)) (Set.injOn_id _) hdeg (fun t ht => he t (hA ht))
        have ez : Function.update z i (x i) = z := by
          ext j
          by_cases e : j = i <;> simp [e, z]
        have eq : p.eval (x i) = f z := (he _ (hx i)).trans (congrArg f ez)
        rw [map_sum]
        change _ = f z
        rw [← eq, hp]
        change _ = Polynomial.eval _ (∑ t ∈ A, Polynomial.C (f (Function.update z i t)) *
          Lagrange.basis A id t)
        rw [Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [map_mul, hv t ht x hx, hvQ, Polynomial.eval_mul, Polynomial.eval_C]
        have hfun : (fun j => if j ∈ J then x j else Function.update a i t j) =
            Function.update z i t := by
          ext j
          by_cases e : j = i
          · subst j; simp [hi]
          · simp [z, e]
        rw [hfun]
  choose a ha using fun i => Finset.card_pos.mp (Nat.zero_le D |>.trans_lt (hs i))
  simpa using step Finset.univ a ha

/-- A box in the projected image supplies all bounded monomials independently. -/
lemma box_columns (V : Fin d → Finset k) (hV : ∀ i, N < (V i).card) :
    ∃ w : Fin ((N + 1)^d) → MvPolynomial (Fin d) k,
      (∀ l j, degreeOf j (w l) ≤ N) ∧
      LinearIndependent k (fun l (t : {v : Fin d → k // ∀ i, v i ∈ V i}) =>
        MvPolynomial.eval t.val (w l)) := by
  classical
  let e : Fin ((N + 1)^d) ≃ (Fin d → Fin (N + 1)) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let a : Fin ((N + 1)^d) → (Fin d →₀ ℕ) :=
    fun l => Finsupp.equivFunOnFinite.symm (fun i => (e l i).val)
  have ha : Function.Injective a := by
    intro l t h
    apply e.injective
    ext i
    exact DFunLike.congr_fun h i
  let w := ⇑(MvPolynomial.basisMonomials (Fin d) k) ∘ a
  have hw : ∀ l j, degreeOf j (w l) ≤ N := by
    intro l j
    rw [degreeOf_le_iff]
    intro v hv
    simp only [w, Function.comp_apply, coe_basisMonomials] at hv
    have he : v = a l := Finset.mem_singleton.mp (support_monomial_subset hv)
    rw [he]
    exact Nat.le_of_lt_succ (e l j).isLt
  refine ⟨w, hw, ?_⟩
  have hi : LinearIndependent k w := (MvPolynomial.basisMonomials _ _).linearIndependent.comp a ha
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply Fintype.linearIndependent_iff.mp hi
  apply eq_zero_of_eval_zero_at_prod_finset _ V
  · intro j
    apply lt_of_le_of_lt _ (hV j)
    apply (degreeOf_sum_le _ _ _).trans
    apply Finset.sup_le
    intro l _
    rw [smul_eq_C_mul]
    exact (degreeOf_C_mul_le _ _ _).trans (hw l j)
  · intro x hx
    have h := congrFun hc ⟨x,hx⟩
    simpa [Finset.sum_apply, smul_eq_C_mul] using h

/-- Local tests on coordinate lines and finite coverage on the output side suffice. -/
lemma finite_test [Infinite k] [IsDomain B]
    (hB : Algebra.trdeg k B ≤ Cardinal.mk (Fin d))
    (b : Fin m → B) (hb : Function.Surjective (aeval (R := k) b))
    (E : Finset (MvPolynomial (Fin m) k))
    (he : RingHom.ker (aeval (R := k) b).toRingHom = Ideal.span (E : Set _))
    (h : ∃ (D N : ℕ) (S V : Fin d → Finset k) (ρ : Fin d → Fin m)
        (r : (Fin d → k) → k) (y : (Fin d → k) → Fin m → k),
      (d * (N * D) + 1) ^ (d - 1) < (N + 1) ^ d ∧
      (∀ i, max D (m * (E.sup totalDegree * D)) < (S i).card ∧ N < (V i).card) ∧
      (∀ x, (∀ i, x i ∈ S i) → ∀ p ∈ E, MvPolynomial.eval (y x) p = 0) ∧
      (∀ x, (∀ i, x i ∈ S i) → ∀ i, ∀ j : Option (Fin m),
        ∃ p : Polynomial k, p.natDegree ≤ D ∧ ∀ a ∈ S i,
          let t := Function.update x i a
          p.eval a = r t * j.elim 1 (y t)) ∧
      ∀ v, (∀ i, v i ∈ V i) → ∃ x, (∀ i, x i ∈ S i) ∧ r x ≠ 0 ∧ y x ∘ ρ = v) :
    ∃ (q : MvPolynomial (Fin d) k) (f : B →ₐ[k] Localization.Away q),
      q ≠ 0 ∧ Function.Injective f := by
  classical
  obtain ⟨D, N, S, V, ρ, r, y, hsize, hcard, hE, hlines, hcover⟩ := h
  have hs := fun i => (max_lt_iff.mp (hcard i).1).1
  have hs' := fun i => (max_lt_iff.mp (hcard i).1).2
  obtain ⟨q, hq, eq⟩ := box_extend S hs r (by
    intro x hx i
    simpa using hlines x hx i none)
  choose u hu eu using fun j : Fin m => box_extend S hs (fun x => r x * y x j) (by
    intro x hx i
    simpa using hlines x hx i (some j))
  have hy : ∀ x, (∀ i, x i ∈ S i) → ∀ j,
      MvPolynomial.eval x q * y x j = MvPolynomial.eval x (u j) := by
    intro x hx j
    rw [eq x hx, eu j x hx]
  obtain ⟨f, hf⟩ := interpolate_chart b hb E he q u hq hu S hs' (fun x => y x.val)
    (fun x => hy _ x.property) (fun x => hE _ x.property)
  let G := {v : Fin d → k // ∀ i, v i ∈ V i}
  choose x hx hr hv using fun t : G => hcover t.val t.property
  have hn : ∀ t, MvPolynomial.eval (x t) q ≠ 0 := by
    intro t
    rw [eq _ (hx t)]
    exact hr t
  have h0 : q ≠ 0 := by
    choose v hv' using fun i => Finset.card_pos.mp ((Nat.zero_le N).trans_lt (hcard i).2)
    intro hz
    exact hn ⟨v,hv'⟩ (by rw [hz, map_zero])
  obtain ⟨w, hw, hi⟩ := box_columns V (fun i => (hcard i).2)
  refine ⟨q, f, h0, samples_injective (b ∘ ρ) hB q (u ∘ ρ) hq
    (fun i => hu (ρ i)) f (fun i => hf (ρ i)) h0 x (fun t => t.val) hn ?_ w hw hi hsize⟩
  intro t j
  rw [← hv t]
  exact hy _ (hx t) (ρ j)

lemma rank_threshold (hd : 0 < d) (hD : 0 < D) :
    let N := (d * D) ^ (d - 1)
    (d * (N * D) + 1) ^ (d - 1) < (N + 1) ^ d := by
  intro N
  have hle : d * (N * D) + 1 ≤ (N + 1) * (d * D) := by
    rw [add_mul, one_mul, mul_left_comm]
    exact Nat.add_le_add_left (Nat.mul_pos hd hD) _
  apply (Nat.pow_le_pow_left hle (d - 1)).trans_lt
  rw [Nat.mul_pow]
  calc
    _ < (N + 1) ^ (d - 1) * (N + 1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self N) (by positivity)
    _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hd]

/-- One nonzero relation on d+1 generators bounds transcendence degree by d. -/
lemma hypersurface_bound [IsDomain B] (b : Fin (d+1) → B)
    (hb : Function.Surjective (aeval (R := k) b))
    (F : MvPolynomial (Fin (d+1)) k)
    (hF : 0 < degreeOf (Fin.last d) F) (he : aeval b F = 0) :
    Algebra.trdeg k B ≤ Cardinal.mk (Fin d) := by
  have ht : Algebra.adjoin k (Set.range b) = ⊤ := by
    rw [← aeval_range]
    exact (AlgHom.range_eq_top _).mpr hb
  have ha : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range b)) B := by
    constructor
    intro z
    have hz : z ∈ Algebra.adjoin k (Set.range b) := by rw [ht]; trivial
    exact isAlgebraic_algebraMap (A := B) (⟨z,hz⟩ : Algebra.adjoin k (Set.range b))
  have hlt : Algebra.trdeg k B < Cardinal.mk (Fin (d+1)) := by
    by_contra! h
    have htb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k b h
    have h0 := algebraicIndependent_iff.mp htb.1 F he
    rw [h0, degreeOf_zero] at hF
    exact hF.false
  rw [Cardinal.mk_fintype, Fintype.card_fin] at hlt ⊢
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (hlt.trans Cardinal.natCast_lt_aleph0)
  rw [hn] at hlt ⊢
  exact_mod_cast (Nat.le_of_lt_succ (show n < d + 1 by exact_mod_cast hlt))

/-- Applying inverse Frobenius to coefficients compensates for taking powers
of the variables. This keeps the parametrization over the given base field. -/
lemma twisted_eval (p e : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {T : Type} [CommRing T] [Algebra k T] [CharP T p]
    (ι : MvPolynomial (Fin d) k →ₐ[k] T) (a : MvPolynomial (Fin d) k) :
    aeval (fun i => ι (X i) ^ (p ^ e)) a =
      ι (MvPolynomial.map (iterateFrobeniusEquiv k p e).symm.toRingHom a) ^ (p ^ e) := by
  induction a using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, ι.commutes, ← map_pow]
    exact congrArg (algebraMap k T) ((iterateFrobeniusEquiv k p e).apply_symm_apply a).symm
  | add a b ha hb =>
    rw [map_add, map_add, map_add, add_pow_char_pow, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, aeval_X, ha, map_mul, MvPolynomial.map_X, map_mul, mul_pow]

/-- Direct solution for rational graphs and purely inseparable covers
Q(x) z^(p^e) = P(x), in every dimension. -/
lemma power_cover (p e : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (F : MvPolynomial (Fin (d+1)) k) (hF : 0 < degreeOf (Fin.last d) F)
    (P Q : MvPolynomial (Fin d) k) (hQ : Q ≠ 0)
    (h : F = rename Fin.castSucc Q * X (Fin.last d) ^ (p ^ e) - rename Fin.castSucc P) :
    let A := MvPolynomial (Fin (d+1)) k ⧸ Ideal.span {F}
    IsDomain A →
    ∃ (q : MvPolynomial (Fin d) k) (f : A →ₐ[k] Localization.Away q),
      q ≠ 0 ∧ Function.Injective f := by
  intro A hA
  let I : Ideal (MvPolynomial (Fin (d+1)) k) := Ideal.span {F}
  let π := Ideal.Quotient.mkₐ k I
  let b : Fin (d+1) → A := π ∘ X
  have hb : aeval (R := k) b = π := (aeval_unique _).symm
  have hgen : Function.Surjective (aeval (R := k) b) := by
    rw [hb]
    exact Ideal.Quotient.mkₐ_surjective k I
  have hrel : aeval b F = 0 := by
    rw [hb, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton F)
  let τ := (iterateFrobeniusEquiv k p e).symm
  let L := MvPolynomial.map (σ := Fin d) τ.toRingHom
  have hL : Function.Injective L := MvPolynomial.map_injective _ τ.injective
  let q := L Q
  have hq : q ≠ 0 := fun hz => hQ (hL (hz.trans (map_zero L).symm))
  let T := Localization.Away q
  let : IsDomain T := IsLocalization.Away.isDomain T hq
  let ι := IsScalarTower.toAlgHom k (MvPolynomial (Fin d) k) T
  have inj : Function.Injective ι :=
    IsLocalization.injective T (powers_le_nonZeroDivisors_of_noZeroDivisors hq)
  have : CharP T p := charP_of_injective_ringHom (algebraMap k T).injective p
  let z : T := IsLocalization.Away.invSelf q * ι (L P)
  let y : Fin (d+1) → T := Fin.lastCases z (fun i => ι (X i) ^ (p ^ e))
  have hx : y ∘ Fin.castSucc = fun i => ι (X i) ^ (p ^ e) := by
    funext i
    simp [y]
  have hz : ι q * z = ι (L P) := by
    change algebraMap _ T q * (IsLocalization.Away.invSelf q * ι (L P)) = _
    rw [← mul_assoc, IsLocalization.Away.mul_invSelf, one_mul]
  have hzero : aeval y F = 0 := by
    rw [h, map_sub, map_mul, map_pow, aeval_X, aeval_rename, aeval_rename, hx,
      twisted_eval p e ι, twisted_eval p e ι, show y (Fin.last d) = z from Fin.lastCases_last]
    change ι q ^ (p ^ e) * z ^ (p ^ e) - ι (L P) ^ (p ^ e) = 0
    rw [← mul_pow, hz, sub_self]
  have hk : I ≤ RingHom.ker (aeval (R := k) y) :=
    (Ideal.span_singleton_le_iff_mem _).mpr hzero
  let f : A →ₐ[k] T := Ideal.Quotient.liftₐ I (aeval y) (fun a ha => hk ha)
  refine ⟨q, f, hq, no_drop f (hypersurface_bound b hgen F hF hrel) ?_⟩
  let v : Fin d → f.range := f.rangeRestrict ∘ b ∘ Fin.castSucc
  have hv : f.range.val ∘ v = y ∘ Fin.castSucc := by
    funext i
    change (f.comp π) (X i.castSucc) = _
    rw [show f.comp π = (aeval (R := k) y) from Ideal.Quotient.liftₐ_comp _ _ _, aeval_X]
    rfl
  have hi : AlgebraicIndependent k (f.range.val ∘ v) := by
    rw [hv, hx, algebraicIndependent_iff_injective_aeval]
    intro a b hab
    rw [twisted_eval p e ι, twisted_eval p e ι] at hab
    exact hL (inj (iterateFrobenius_inj T p e hab))
  exact (AlgebraicIndependent.of_comp _ hi).cardinalMk_le_trdeg

lemma one_equation [Infinite k] (hd : 0 < d) (F : MvPolynomial (Fin (d+1)) k)
    (hF : 0 < degreeOf (Fin.last d) F)
    (h : ∃ (D : ℕ) (S V : Fin d → Finset k)
        (r : (Fin d → k) → k) (y : (Fin d → k) → Fin (d+1) → k),
      0 < D ∧
      (∀ i, max D ((d+1) * (F.totalDegree * D)) < (S i).card ∧
        (d * D) ^ (d - 1) < (V i).card) ∧
      (∀ x, (∀ i, x i ∈ S i) → MvPolynomial.eval (y x) F = 0) ∧
      (∀ x, (∀ i, x i ∈ S i) → ∀ i, ∀ j : Option (Fin (d+1)),
        ∃ p : Polynomial k, p.natDegree ≤ D ∧ ∀ a ∈ S i,
          let t := Function.update x i a
          p.eval a = r t * j.elim 1 (y t)) ∧
      ∀ v, (∀ i, v i ∈ V i) → ∃ x, (∀ i, x i ∈ S i) ∧ r x ≠ 0 ∧ y x ∘ Fin.castSucc = v) :
    let B := MvPolynomial (Fin (d+1)) k ⧸ Ideal.span {F}
    IsDomain B →
    ∃ (q : MvPolynomial (Fin d) k) (f : B →ₐ[k] Localization.Away q),
      q ≠ 0 ∧ Function.Injective f := by
  intro A inst
  let I : Ideal (MvPolynomial (Fin (d+1)) k) := Ideal.span {F}
  let b : Fin (d+1) → A := Ideal.Quotient.mkₐ k I ∘ X
  have hb : aeval (R := k) b = Ideal.Quotient.mkₐ k I := (aeval_unique _).symm
  have hgen : Function.Surjective (aeval (R := k) b) := by
    rw [hb]
    exact Ideal.Quotient.mkₐ_surjective k I
  have hrel : aeval b F = 0 := by
    rw [hb, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton F)
  apply finite_test (hypersurface_bound b hgen F hF hrel) b hgen {F}
  · rw [hb]
    rw [Finset.coe_singleton]
    exact Ideal.mk_ker (I := I)
  · obtain ⟨D, S, V, r, y, hD, hc, he, hl, hv⟩ := h
    exact ⟨D, (d * D) ^ (d - 1), S, V, Fin.castSucc, r, y, rank_threshold hd hD,
      by simpa only [Finset.sup_singleton] using hc,
      by simpa using he, hl, hv⟩

lemma spec_dense {R T : Type} [CommRing R] [CommRing T] (a : R →+* T)
    (ha : Function.Injective a) : IsDominant (Spec.map (CommRingCat.ofHom a)) := by
  rw [isDominant_iff]
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical a).mpr
  intro x hx
  have e : x = 0 := ha (by rw [map_zero]; exact hx)
  rw [e]
  exact zero_mem _

lemma partial_from_open {P U M S : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] [IsDominant j]
    (a : U ⟶ M) [IsDominant a] (p : P ⟶ S) (m : M ⟶ S) (h : a ≫ m = j ≫ p) :
    ∃ φ : P.PartialMap M, φ.hom ≫ m = φ.domain.ι ≫ p ∧ IsDominant φ.hom := by
  refine ⟨⟨j.opensRange, (isDominant_iff j).mp inferInstance, j.isoOpensRange.inv ≫ a⟩, ?_, ?_⟩
  · change (j.isoOpensRange.inv ≫ a) ≫ m = j.opensRange.ι ≫ p
    rw [Category.assoc, h, ← Scheme.Hom.isoOpensRange_hom_ι_assoc j, Iso.inv_hom_id_assoc]
  · change IsDominant (j.isoOpensRange.inv ≫ a)
    infer_instance

lemma partial_chain {P Y M S : Scheme.{0}} [PreirreducibleSpace P] [Nonempty Y]
    (p : P ⟶ S) (y : Y ⟶ S) (m : M ⟶ S)
    (f : P.PartialMap Y) (g : Y.PartialMap M) [IsDominant f.hom] [IsDominant g.hom]
    (hf : f.hom ≫ y = f.domain.ι ≫ p) (hg : g.hom ≫ m = g.domain.ι ≫ y) :
    (f.comp g).hom ≫ m = (f.comp g).domain.ι ≫ p ∧ IsDominant (f.comp g).hom := by
  dsimp only [Scheme.PartialMap.comp]
  constructor
  · rw [Category.assoc, Category.assoc, hg, morphismRestrict_ι_assoc, hf,
      Scheme.Hom.isoImage_inv_ι_assoc]
  · have : IsDominant (f.hom ∣_ g.domain) := by
      rw [isDominant_iff, DenseRange, dense_iff_inter_open]
      intro V hV hne
      obtain ⟨a, b, hb, hba⟩ := ((isDominant_iff f.hom).mp inferInstance).exists_mem_open
        (g.domain.isOpen.isOpenMap_subtype_val V hV) (hne.image _)
      have ha : a ∈ f.hom ⁻¹ᵁ g.domain :=
        f.hom.mem_preimage.mpr (hba ▸ b.property)
      refine ⟨b, hb, ⟨a,ha⟩, Subtype.ext ?_⟩
      exact (morphismRestrict_base_coe f.hom g.domain ⟨a,ha⟩).trans hba.symm
    infer_instance

lemma proj_preirr {A σ : Type} [CommRing A] [IsDomain A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (f : A) (hf : f ∈ 𝒜 1) (hne : f ≠ 0) :
    PreirreducibleSpace (Proj 𝒜) ∧ IsDominant (Proj.awayι 𝒜 f hf Nat.zero_lt_one) := by
  have hi : ¬ HomogeneousIdeal.irrelevant 𝒜 ≤ ⊥ := by
    intro h
    have ht : f ∈ (⊥ : HomogeneousIdeal 𝒜).toIdeal :=
      h (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 Nat.zero_lt_one hf)
    rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at ht
    exact hne ht
  let η : Proj 𝒜 := ⟨⊥, by rw [HomogeneousIdeal.toIdeal_bot]; exact Ideal.isPrime_bot, hi⟩
  have hem : ∀ U : Set (Proj 𝒜), IsOpen U → U.Nonempty → η ∈ U := by
    rintro U hu ⟨x,hx⟩
    obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hg, hgu⟩ :=
      TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open (Proj.isBasis_basicOpen 𝒜) hx hu
    apply hgu
    apply (Proj.mem_basicOpen 𝒜 g η).mpr
    intro h
    exact (Proj.mem_basicOpen 𝒜 g x).mp hg ((bot_le : (⊥ : HomogeneousIdeal 𝒜) ≤ x.asHomogeneousIdeal) h)
  have hp : PreirreducibleSpace (Proj 𝒜) :=
    .of_forall_nonempty_inter fun _ _ hU hV nU nV => ⟨η, hem _ hU nU, hem _ hV nV⟩
  refine ⟨hp, ?_⟩
  rw [isDominant_iff]
  change Dense ((Proj.awayι 𝒜 f hf Nat.zero_lt_one).opensRange : Set (Proj 𝒜))
  rw [Proj.opensRange_awayι]
  apply (Proj.basicOpen 𝒜 f).isOpen.dense
  refine ⟨η, (Proj.mem_basicOpen 𝒜 f η).mpr ?_⟩
  change f ∉ (⊥ : HomogeneousIdeal 𝒜).toIdeal
  rwa [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot]

/-- Map affine coordinates to X_i/X_0 on the standard patch. Setting X_0 to
one gives a left inverse, so there is no need to identify the whole ring. -/
lemma variable_ratios (k : Type) [Field k] (d : ℕ) :
    let 𝒜 := homogeneousSubmodule (Fin (d+1)) k
    letI : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
    let x : MvPolynomial (Fin (d+1)) k := X 0
    ∃ j : MvPolynomial (Fin d) k →+* HomogeneousLocalization.Away 𝒜 x,
      Function.Injective j ∧ j.comp C =
        (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers x)).comp (algebraMap k (𝒜 0)) := by
  intro 𝒜 x
  let : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
  let R := MvPolynomial (Fin (d+1)) k
  let B := HomogeneousLocalization.Away 𝒜 x
  let L := Localization.Away x
  have hx : x ∈ 𝒜 1 := isHomogeneous_X k 0
  let c : k →+* B :=
    (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers x)).comp (algebraMap k (𝒜 0))
  let v : Fin d → B := fun i =>
    HomogeneousLocalization.Away.mk 𝒜 hx 1 (X i.succ) (by
      rw [one_smul]
      exact isHomogeneous_X k _)
  let j := eval₂Hom c v
  refine ⟨j, ?_, RingHom.ext fun a => eval₂Hom_C c v a⟩
  let e : R →+* MvPolynomial (Fin d) k := eval₂Hom C (Fin.cases 1 X)
  have hex : e x = 1 := by
    dsimp only [e, x]
    rw [eval₂Hom_X']
    rfl
  let t : L →+* MvPolynomial (Fin d) k :=
    IsLocalization.Away.lift x (g := e) (by rw [hex]; exact isUnit_one)
  have ht : ∀ a : R, t (algebraMap R L a) = e a :=
    fun a => IsLocalization.Away.lift_eq x _ a
  let w := algebraMap B L
  have hcomp : (t.comp w).comp j = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply]
      change t (w (eval₂Hom c v (C a))) = _
      rw [eval₂Hom_C]
      change t (algebraMap R L (C a)) = _
      rw [ht]
      exact eval₂Hom_C _ _ _
    · intro i
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply]
      change t (w (eval₂Hom c v (X i))) = _
      rw [eval₂Hom_X']
      have hv : w (v i) * algebraMap R L x = algebraMap R L (X i.succ) := by
        change HomogeneousLocalization.val (HomogeneousLocalization.Away.mk 𝒜 hx 1 (X i.succ) _) * _ = _
        rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk']
        simpa only [pow_one] using IsLocalization.mk'_spec L (X i.succ)
          (⟨x ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers x)
      have hv' := congrArg t hv
      rw [map_mul, ht, hex, mul_one, ht] at hv'
      rw [hv']
      dsimp only [e]
      rw [eval₂Hom_X']
      rfl
  intro a b hab
  have hi := congrArg (t.comp w) hab
  change ((t.comp w).comp j) a = ((t.comp w).comp j) b at hi
  rwa [hcomp] at hi

lemma affine_patch (k : Type) [Field k] (d : ℕ) :
    PreirreducibleSpace (projectiveSpace k d).left ∧
    ∃ φ : (projectiveSpace k d).left.PartialMap (Spec (.of (MvPolynomial (Fin d) k))),
      φ.hom ≫ Spec.map (CommRingCat.ofHom (C (R := k))) = φ.domain.ι ≫ (projectiveSpace k d).hom ∧
      IsDominant φ.hom := by
  let 𝒜 := homogeneousSubmodule (Fin (d+1)) k
  let : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
  let x : MvPolynomial (Fin (d+1)) k := X 0
  have hx : x ∈ 𝒜 1 := isHomogeneous_X k 0
  obtain ⟨hirr, hd⟩ := proj_preirr 𝒜 x hx (X_ne_zero _)
  obtain ⟨j, hj, hC⟩ := variable_ratios k d
  have hd' := spec_dense j hj
  refine ⟨hirr, partial_from_open (Proj.awayι 𝒜 x hx Nat.zero_lt_one)
    (Spec.map (CommRingCat.ofHom j)) _ _ ?_⟩
  change _ = Proj.awayι 𝒜 x hx Nat.zero_lt_one ≫ Proj.toSpecZero 𝒜 ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun a => Spec.map (CommRingCat.ofHom a)) hC

lemma via_affine [IsDomain B]
    {M : Over (Spec (CommRingCat.of k))} (j : (Spec (.of B)).PartialMap M.left)
    (hj : IsDominant j.hom) (hbase : j.hom ≫ M.hom = j.domain.ι ≫
      Spec.map (CommRingCat.ofHom (algebraMap k B)))
    (q : MvPolynomial (Fin d) k) (hq : q ≠ 0)
    (f : B →ₐ[k] Localization.Away q) (hf : Function.Injective f) : IsUnirational M := by
  let R := MvPolynomial (Fin d) k
  let T := Localization.Away q
  let e := algebraMap R T
  let i := Spec.map (CommRingCat.ofHom e)
  have hi : IsOpenImmersion i := IsOpenImmersion.of_isLocalization q
  have hd : IsDominant i := spec_dense e
    (IsLocalization.injective T (powers_le_nonZeroDivisors_of_noZeroDivisors hq))
  have hf' := spec_dense f.toRingHom hf
  let a := Spec.map (CommRingCat.ofHom f.toRingHom)
  let z := Spec.map (CommRingCat.ofHom (algebraMap k B))
  let y := Spec.map (CommRingCat.ofHom (C : k →+* R))
  have hb : a ≫ z = i ≫ y := by
    dsimp only [a, i, y, z]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp]
    have h : f.toRingHom.comp (algebraMap k B) = e.comp C := by
      ext r
      change f (algebraMap k B r) = e (C r)
      rw [f.commutes, IsScalarTower.algebraMap_apply k R T]
      rfl
    rw [h]
  obtain ⟨g, hg, dg⟩ := partial_from_open i a y z hb
  obtain ⟨hp, φ, hφ, dφ⟩ := affine_patch k d
  obtain ⟨hψ, dψ⟩ := partial_chain _ y z φ g hφ hg
  exact ⟨d, (φ.comp g).comp j, partial_chain _ z _ (φ.comp g) j hψ hbase⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_412666.main := by
  intro h₁ h₂ p hp
  obtain ⟨g₀, ht⟩ := h₂ p
  refine ⟨max 2 g₀, fun g hg => ?_⟩
  obtain ⟨hg₂, hg₀⟩ := max_le_iff.mp hg
  obtain ⟨M, c, hc, F, hF, hA, j, hj, hd, hb⟩ := h₁ p g hg₂
  refine ⟨M, c, hc, ?_⟩
  rcases ht g hg₀ M c hc F hF hA j hj hd hb with ⟨e, P, Q, hQ, he⟩ | h
  · obtain ⟨q, f, hq, hf⟩ := power_cover p e F hF P Q hQ he hA
    exact via_affine (M := M) j hd hb q hq f hf
  · obtain ⟨q, f, hq, hf⟩ := one_equation (d := 3 * g - 3) (by omega) F hF h hA
    exact via_affine (M := M) j hd hb q hq f hf

end OMA.R_mo_412666_R1
