import OMAReductions.R_arxiv_2107_02037_c2_R1
import Mathlib

namespace OMA.P_arxiv_2107_02037_c2_R1_H1

open OMA.S_arxiv_2107_02037_c2 OMA.R_arxiv_2107_02037_c2_R1
open Polynomial Finset
open scoped Classical

-- Section 1: Monic polynomials, AdjoinRoot cardinality, and CRT factorization

private lemma monicOfDegree_card_le (K : Type) [Field K] [Fintype K] (m : ℕ) :
    (monicOfDegree K m).card ≤ (Fintype.card K) ^ m := by
  unfold monicOfDegree
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

private lemma mem_monicOfDegree_props {K : Type} [Field K] [Fintype K] {m : ℕ} {P : K[X]}
    (hP : P ∈ monicOfDegree K m) : P.Monic ∧ P.natDegree = m := by
  unfold monicOfDegree at hP
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hP
  set Q : K[X] := ∑ i : Fin m, C (c i) * X ^ (i : ℕ)
  have hQ_lt : Q.degree < (X ^ m : K[X]).degree := by
    rw [degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
    intro n hn
    dsimp only [Q]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (by have := i.isLt; omega)]
  constructor
  · exact (Polynomial.monic_X_pow m).add_of_left hQ_lt
  · have hdeg := Polynomial.degree_add_eq_left_of_degree_lt hQ_lt
    rw [degree_X_pow] at hdeg
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg

private lemma card_adjoinRoot {K : Type} [Field K] [Fintype K] {f : K[X]} (hf : f ≠ 0) :
    Nat.card (AdjoinRoot f) = (Fintype.card K) ^ f.natDegree := by
  let b := (AdjoinRoot.powerBasis hf).basis
  have heq : AdjoinRoot f ≃ (Fin f.natDegree → K) := b.equivFun.toEquiv
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

private lemma isUnit_adjoinRoot_mk_iff {K : Type} [Field K] {f A : K[X]} :
    IsUnit (AdjoinRoot.mk f A) ↔ IsCoprime A f := by
  constructor
  · intro hu
    obtain ⟨u, hu⟩ := isUnit_iff_dvd_one.mp hu
    obtain ⟨B, rfl⟩ := AdjoinRoot.mk_surjective u
    have hdvd : f ∣ A * B - 1 := by
      rw [← AdjoinRoot.mk_eq_zero, map_sub, map_mul, map_one, ← hu, sub_self]
    obtain ⟨C, hC⟩ := hdvd
    refine ⟨B, -C, ?_⟩
    linear_combination hC
  · rintro ⟨B, C, hBC⟩
    refine isUnit_iff_exists_inv.mpr ⟨AdjoinRoot.mk f B, ?_⟩
    rw [← map_mul, ← sub_eq_zero, ← map_one (AdjoinRoot.mk f), ← map_sub, AdjoinRoot.mk_eq_zero]
    refine ⟨-C, ?_⟩
    linear_combination hBC

private lemma eq_of_associated_monic {K : Type} [Field K] {a b : K[X]}
    (ha : a.Monic) (hb : b.Monic) (h : Associated a b) : a = b := by
  obtain ⟨u, hu⟩ := h
  have hu_mon : (u : K[X]).Monic := by
    have hlc : a.leadingCoeff * (u : K[X]).leadingCoeff = b.leadingCoeff := by
      rw [← Polynomial.leadingCoeff_mul, hu]
    rw [ha.leadingCoeff, hb.leadingCoeff, one_mul] at hlc
    exact hlc
  have hu_deg : (u : K[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
  have hu1 : (u : K[X]) = 1 := Polynomial.eq_one_of_monic_natDegree_zero hu_mon hu_deg
  rw [← hu, hu1, mul_one]

private lemma primeDivisors_props {K : Type} [Field K] {R : K[X]} (hR : R.Monic) :
    let s := primeDivisors R
    let e : K[X] → ℕ := fun P => (UniqueFactorizationMonoid.normalizedFactors R).count P
    (∀ P ∈ s, P.Monic ∧ Irreducible P ∧ 1 ≤ e P ∧ 1 ≤ P.natDegree) ∧
    R = ∏ P ∈ s, P ^ (e P) := by
  intro s e
  have hR0 : R ≠ 0 := hR.ne_zero
  have hmem : ∀ P ∈ s, P.Monic ∧ Irreducible P ∧ 1 ≤ e P ∧ 1 ≤ P.natDegree := by
    intro P hP
    have hP_nf : P ∈ UniqueFactorizationMonoid.normalizedFactors R := Multiset.mem_toFinset.mp hP
    have hirr : Irreducible P := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP_nf
    have hnorm : normalize P = P := UniqueFactorizationMonoid.normalize_normalized_factor P hP_nf
    have hmon : P.Monic := (Polynomial.normalize_eq_self_iff_monic hirr.ne_zero).mp hnorm
    have he1 : 1 ≤ e P := Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr hP_nf)
    have hdeg1 : 1 ≤ P.natDegree := by
      by_contra hlt
      have hd0 : P.natDegree = 0 := by omega
      have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hd0
      exact hirr.not_isUnit (hP1 ▸ isUnit_one)
    exact ⟨hmon, hirr, he1, hdeg1⟩
  refine ⟨hmem, ?_⟩
  have hprod_eq : (UniqueFactorizationMonoid.normalizedFactors R).prod = ∏ P ∈ s, P ^ (e P) := by
    simpa [s, e, primeDivisors] using (Finset.prod_multiset_count (UniqueFactorizationMonoid.normalizedFactors R))
  have hassoc : Associated (UniqueFactorizationMonoid.normalizedFactors R).prod R :=
    UniqueFactorizationMonoid.prod_normalizedFactors hR0
  have hmon_prod : (UniqueFactorizationMonoid.normalizedFactors R).prod.Monic := by
    rw [hprod_eq]
    exact Polynomial.monic_prod_of_monic s _ fun P hP => (hmem P hP).1.pow (e P)
  rw [← hprod_eq]
  exact (eq_of_associated_monic hmon_prod hR hassoc).symm

private lemma pairwise_coprime_primeDivisors {K : Type} [Field K] {R : K[X]} (hR : R.Monic)
    {P Q : K[X]} (hP : P ∈ primeDivisors R) (hQ : Q ∈ primeDivisors R) (hne : P ≠ Q)
    (a b : ℕ) : IsCoprime (P ^ a) (Q ^ b) := by
  have hP_props := (primeDivisors_props hR).1 P hP
  have hQ_props := (primeDivisors_props hR).1 Q hQ
  have hcop : IsCoprime P Q := by
    rw [hP_props.2.1.coprime_iff_not_dvd]
    intro hPQ
    obtain ⟨c, hc⟩ := hPQ
    have hc_u : IsUnit c := (hQ_props.2.1.isUnit_or_isUnit hc).resolve_left hP_props.2.1.not_isUnit
    exact hne (eq_of_associated_monic hP_props.1 hQ_props.1 ⟨hc_u.unit, by simpa using hc.symm⟩)
  exact (hcop.pow_left).pow_right

private lemma isCoprime_span_singleton {K : Type} [Field K] {a b : K[X]} (h : IsCoprime a b) :
    IsCoprime (Ideal.span {a} : Ideal K[X]) (Ideal.span {b}) := by
  obtain ⟨u, v, huv⟩ := h
  rw [Ideal.isCoprime_iff_exists]
  exact ⟨u * a, Ideal.mem_span_singleton.mpr (dvd_mul_left _ _),
    v * b, Ideal.mem_span_singleton.mpr (dvd_mul_left _ _), huv⟩

private lemma span_prod_eq_iInf_span {K : Type} [Field K] {ι : Type*} (s : Finset ι)
    (f : ι → K[X]) (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (f i) (f j)) :
    (Ideal.span {∏ i ∈ s, f i} : Ideal K[X]) = ⨅ i ∈ s, Ideal.span {f i} := by
  induction s using Finset.induction_on with
  | empty => simp [Ideal.span_singleton_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.iInf_insert]
    have hcop_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (f i) (f j) :=
      fun i hi j hj hij => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    rw [← ih hcop_s]
    have hcop_a : IsCoprime (f a) (∏ i ∈ s, f i) :=
      IsCoprime.prod_right fun i hi => hcop a (Finset.mem_insert_self a s) i
        (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    have hid_cop : IsCoprime (Ideal.span {f a} : Ideal K[X]) (Ideal.span {∏ i ∈ s, f i}) :=
      isCoprime_span_singleton hcop_a
    rw [← Ideal.span_singleton_mul_span_singleton, Ideal.mul_eq_inf_of_isCoprime hid_cop]

-- CRT ring isomorphism AdjoinRoot R ≃+* ((P : primeDivisors R) → AdjoinRoot (P ^ e P))
private noncomputable def crtRingEquiv {K : Type} [Field K] {R : K[X]} (hR : R.Monic) :
    let s := primeDivisors R
    let e : K[X] → ℕ := fun P => (UniqueFactorizationMonoid.normalizedFactors R).count P
    AdjoinRoot R ≃+* ((P : s) → AdjoinRoot (P.1 ^ (e P.1))) := by
  intro s e
  have hR_eq : R = ∏ P ∈ s, P ^ (e P) := (primeDivisors_props hR).2
  have hcop_id : Pairwise (fun P Q : s =>
      IsCoprime (Ideal.span {P.1 ^ (e P.1)} : Ideal K[X]) (Ideal.span {Q.1 ^ (e Q.1)})) := by
    intro P Q hne
    exact isCoprime_span_singleton
      (pairwise_coprime_primeDivisors hR P.2 Q.2 (fun h => hne (Subtype.ext h)) _ _)
  have hspan_eq : (Ideal.span {R} : Ideal K[X]) = ⨅ P : s, Ideal.span {P.1 ^ (e P.1)} := by
    rw [hR_eq, span_prod_eq_iInf_span s (fun P => P ^ (e P)) (fun P hP Q hQ hne =>
      pairwise_coprime_primeDivisors hR hP hQ hne _ _), iInf_subtype']
  exact (Ideal.quotEquivOfEq hspan_eq).trans (Ideal.quotientInfRingEquivPiQuotient _ hcop_id)

private lemma crtRingEquiv_mk {K : Type} [Field K] {R : K[X]} (hR : R.Monic)
    (A : K[X]) (P : primeDivisors R) :
    crtRingEquiv hR (AdjoinRoot.mk R A) P =
      AdjoinRoot.mk (P.1 ^ ((UniqueFactorizationMonoid.normalizedFactors R).count P.1)) A := by
  rfl

-- Multiplicative equivalence ((∏ i, G i) →* H) ≃* ∏ i, (G i →* H) for finite index type
private noncomputable def piMonoidHomEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ι → Type*) [∀ i, CommGroup (G i)] (H : Type*) [CommGroup H] :
    ((∀ i, G i) →* H) ≃* (∀ i, G i →* H) where
  toFun φ i := φ.comp (MonoidHom.mulSingle G i)
  invFun ψ :=
    { toFun := fun x => ∏ i : ι, ψ i (x i)
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib] }
  left_inv φ := by
    ext x
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.comp_apply]
    rw [← map_prod]
    congr 1
    ext j
    rw [Finset.prod_apply]
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hij; simp [hij.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  right_inv ψ := by
    ext i u
    simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  map_mul' φ₁ φ₂ := by
    ext i u
    simp [MonoidHom.comp_apply]

private noncomputable def crtCharEquiv {K : Type} [Field K] {R : K[X]} (hR : R.Monic) :
    let s := primeDivisors R
    let e : K[X] → ℕ := fun P => (UniqueFactorizationMonoid.normalizedFactors R).count P
    DirichletChar R ≃* ((P : s) → DirichletChar (P.1 ^ (e P.1))) := by
  intro s e
  let eR : (AdjoinRoot R)ˣ ≃* ((P : s) → (AdjoinRoot (P.1 ^ (e P.1)))ˣ) :=
    (Units.mapEquiv (crtRingEquiv hR).toMulEquiv).trans MulEquiv.piUnits
  let e1 : DirichletChar R ≃* ((AdjoinRoot R)ˣ →* ℂˣ) := MulChar.mulEquivToUnitHom
  let e2 : ((AdjoinRoot R)ˣ →* ℂˣ) ≃* (((P : s) → (AdjoinRoot (P.1 ^ (e P.1)))ˣ) →* ℂˣ) :=
    eR.monoidHomCongrLeft
  let e3 : (((P : s) → (AdjoinRoot (P.1 ^ (e P.1)))ˣ) →* ℂˣ) ≃*
      ((P : s) → ((AdjoinRoot (P.1 ^ (e P.1)))ˣ →* ℂˣ)) :=
    piMonoidHomEquiv (fun P : s => (AdjoinRoot (P.1 ^ (e P.1)))ˣ) ℂˣ
  let e4 : ((P : s) → ((AdjoinRoot (P.1 ^ (e P.1)))ˣ →* ℂˣ)) ≃*
      ((P : s) → DirichletChar (P.1 ^ (e P.1))) :=
    MulEquiv.piCongrRight fun _ => MulChar.mulEquivToUnitHom.symm
  exact e1.trans (e2.trans (e3.trans e4))

private lemma crtCharEquiv_eval {K : Type} [Field K] {R : K[X]} (hR : R.Monic)
    (χ : DirichletChar R) (A : K[X]) (hA : IsCoprime A R) :
    χ (AdjoinRoot.mk R A) =
      ∏ P : primeDivisors R,
        (crtCharEquiv hR χ P)
          (AdjoinRoot.mk (P.1 ^ ((UniqueFactorizationMonoid.normalizedFactors R).count P.1)) A) := by
  have hu : IsUnit (AdjoinRoot.mk R A) := isUnit_adjoinRoot_mk_iff.mpr hA
  obtain ⟨u, hu_eq⟩ := hu
  rw [← hu_eq]
  have h1 : χ (u : AdjoinRoot R) = ((MulChar.mulEquivToUnitHom χ u : ℂˣ) : ℂ) := by
    simp [MulChar.mulEquivToUnitHom]
  rw [h1]
  let s := primeDivisors R
  let e : K[X] → ℕ := fun P => (UniqueFactorizationMonoid.normalizedFactors R).count P
  let eR : (AdjoinRoot R)ˣ ≃* ((P : s) → (AdjoinRoot (P.1 ^ (e P.1)))ˣ) :=
    (Units.mapEquiv (crtRingEquiv hR).toMulEquiv).trans MulEquiv.piUnits
  have hval : ∀ P : s, ((eR u P : (AdjoinRoot (P.1 ^ (e P.1)))ˣ) : AdjoinRoot (P.1 ^ (e P.1))) =
      AdjoinRoot.mk (P.1 ^ (e P.1)) A := fun P => by
    change crtRingEquiv hR (u : AdjoinRoot R) P = _
    rw [hu_eq, crtRingEquiv_mk]
  have hprod_u : u = ∏ P : s, eR.symm (Pi.mulSingle P (eR u P)) := by
    apply eR.injective
    rw [map_prod]
    ext Q
    rw [Finset.prod_apply, Finset.prod_eq_single Q]
    · simp
    · intro P _ hPQ; simp [hPQ.symm]
    · intro h; exact absurd (Finset.mem_univ Q) h
  rw [hprod_u, map_prod]
  change (Units.coeHom ℂ) (∏ P : s, MulChar.mulEquivToUnitHom χ (eR.symm (Pi.mulSingle P (eR u P)))) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun P _ => ?_
  rw [← hval P]
  change ((MulChar.mulEquivToUnitHom χ (eR.symm (Pi.mulSingle P (eR u P))) : ℂˣ) : ℂ) =
    (crtCharEquiv hR χ P) (eR u P : AdjoinRoot (P.1 ^ (e P.1)))
  unfold crtCharEquiv
  simp only [MulEquiv.trans_apply, MulEquiv.piCongrRight_apply]
  change ((MulChar.mulEquivToUnitHom χ (eR.symm (Pi.mulSingle P (eR u P))) : ℂˣ) : ℂ) =
    (MulChar.equivToUnitHom.symm _) (eR u P : AdjoinRoot (P.1 ^ (e P.1)))
  rw [MulChar.equivToUnitHom_symm_coe]
  rfl

-- Section 2: Exact ratio bound Nat.card (DirichletChar R) ≤ exp(3 * log_2(deg R) + 3) * phiStar R

private lemma isCoprime_of_dvd_right {R : Type*} [CommRing R] {a b c : R}
    (h : IsCoprime a c) (hbc : b ∣ c) : IsCoprime a b := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨k, rfl⟩ := hbc
  exact ⟨u, v * k, by linear_combination huv⟩

private noncomputable def adjoinRootFactor {K : Type} [Field K] {f g : K[X]} (h : g ∣ f) :
    AdjoinRoot f →+* AdjoinRoot g :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr h)

private noncomputable def primSubgroup {K : Type} [Field K] (P : K[X]) (e : ℕ) :
    Subgroup (AdjoinRoot (P ^ e))ˣ :=
  if e ≤ 1 then ⊤
  else
    (Units.map (adjoinRootFactor (pow_dvd_pow P (Nat.sub_le e 1))).toMonoidHom).ker

private lemma mem_primSubgroup_iff {K : Type} [Field K] {P : K[X]} {e : ℕ} (he : 1 ≤ e)
    (u : (AdjoinRoot (P ^ e))ˣ) :
    u ∈ primSubgroup P e ↔
      ∀ A : K[X], AdjoinRoot.mk (P ^ e) A = u → P ^ (e - 1) ∣ A - 1 := by
  by_cases h1 : e ≤ 1
  · rw [primSubgroup, if_pos h1]
    have he1 : e = 1 := by omega
    subst he1
    simp only [Subgroup.mem_top, Nat.sub_self, pow_zero, one_dvd, implies_true]
  · rw [primSubgroup, if_neg h1]
    simp only [MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, Units.val_one]
    constructor
    · intro h A hA
      change adjoinRootFactor (pow_dvd_pow P (Nat.sub_le e 1)) (u : AdjoinRoot (P ^ e)) = 1 at h
      have hmap : adjoinRootFactor (pow_dvd_pow P (Nat.sub_le e 1))
          (AdjoinRoot.mk (P ^ e) A) = AdjoinRoot.mk (P ^ (e - 1)) A := rfl
      rw [hA] at hmap
      rw [← AdjoinRoot.mk_eq_zero, map_sub, map_one, ← hmap, h, sub_self]
    · intro h
      change adjoinRootFactor (pow_dvd_pow P (Nat.sub_le e 1)) (u : AdjoinRoot (P ^ e)) = 1
      obtain ⟨A, hA⟩ := AdjoinRoot.mk_surjective (u : AdjoinRoot (P ^ e))
      have hdvd := h A hA
      have hmap : adjoinRootFactor (pow_dvd_pow P (Nat.sub_le e 1))
          (AdjoinRoot.mk (P ^ e) A) = AdjoinRoot.mk (P ^ (e - 1)) A := rfl
      rw [← hA, hmap, ← sub_eq_zero, ← map_one (AdjoinRoot.mk (P ^ (e - 1))), ← map_sub,
        AdjoinRoot.mk_eq_zero]
      exact hdvd

private lemma isPrimitive_iff_crt {K : Type} [Field K] {R : K[X]} (hR : R.Monic)
    (χ : DirichletChar R) :
    let s := primeDivisors R
    let e : K[X] → ℕ := fun P => (UniqueFactorizationMonoid.normalizedFactors R).count P
    IsPrimitive χ ↔ ∀ P : s, ∃ u ∈ primSubgroup P.1 (e P.1), (crtCharEquiv hR χ P) (u : AdjoinRoot (P.1 ^ (e P.1))) ≠ 1 := by
  intro s e
  have hR_eq : R = ∏ P ∈ s, P ^ (e P) := (primeDivisors_props hR).2
  have hprops := (primeDivisors_props hR).1
  let eR : (AdjoinRoot R)ˣ ≃* ((P : s) → (AdjoinRoot (P.1 ^ (e P.1)))ˣ) :=
    (Units.mapEquiv (crtRingEquiv hR).toMulEquiv).trans MulEquiv.piUnits
  constructor
  · -- If χ is primitive, then each component χ_P is nontrivial on primSubgroup P (e P)
    intro hprim P
    by_contra hall
    push Not at hall
    -- Build strictly smaller monic divisor S = R / P = P^(e P - 1) * ∏_{Q ≠ P} Q^(e Q)
    let e' : K[X] → ℕ := fun Q => if Q = P.1 then e P.1 - 1 else e Q
    let S : K[X] := ∏ Q ∈ s, Q ^ (e' Q)
    have hS_mon : S.Monic := Polynomial.monic_prod_of_monic s _ fun Q hQ => (hprops Q hQ).1.pow _
    have hS_dvd : S ∣ R := by
      rw [hR_eq]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun Q _ => pow_dvd_pow Q ?_
      dsimp only [e']
      split_ifs with hQ
      · rw [hQ]; exact Nat.sub_le _ 1
      · exact le_rfl
    have hR_eq_PS : R = P.1 * S := by
      rw [hR_eq]
      dsimp only [S, e']
      rw [← Finset.mul_prod_erase s _ P.2, ← Finset.mul_prod_erase s _ P.2]
      have he1 : 1 ≤ e P.1 := (hprops P.1 P.2).2.2.1
      have hpow : P.1 ^ e P.1 = P.1 * P.1 ^ (e P.1 - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel he1, pow_succ']
      have herase : ∏ Q ∈ s.erase P.1, Q ^ (if Q = P.1 then e P.1 - 1 else e Q) =
          ∏ Q ∈ s.erase P.1, Q ^ e Q := by
        refine Finset.prod_congr rfl fun Q hQ => ?_
        rw [if_neg (Finset.ne_of_mem_erase hQ)]
      rw [if_pos rfl, herase, ← mul_assoc, hpow]
    have hS_deg : S.natDegree < R.natDegree := by
      rw [hR_eq_PS, Polynomial.natDegree_mul (hprops P.1 P.2).1.ne_zero hS_mon.ne_zero]
      have := (hprops P.1 P.2).2.2.2; omega
    -- Build χ₁ : DirichletChar S using the reduction map AdjoinRoot R →+* AdjoinRoot S
    let red : AdjoinRoot R →+* AdjoinRoot S :=
      Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hS_dvd)
    have hred_unit_surj : Function.Surjective (Units.map red.toMonoidHom) := by
      intro v
      obtain ⟨B, hB⟩ := AdjoinRoot.mk_surjective (v : AdjoinRoot S)
      have hB_cop_S : IsCoprime B S := isUnit_adjoinRoot_mk_iff.mp (hB ▸ v.isUnit)
      -- Use CRT to pick A ≡ B (mod S) and coprime to P.1!
      have hcop_P : ∀ Q ∈ s.erase P.1, IsCoprime (P.1 ^ e P.1) (Q ^ e Q) := fun Q hQ =>
        pairwise_coprime_primeDivisors hR P.2 (Finset.mem_of_mem_erase hQ)
          (Finset.ne_of_mem_erase hQ).symm _ _
      by_cases he1 : e P.1 = 1
      · -- S = ∏_{Q ≠ P} Q^(e Q) is coprime to P! So CRT gives A ≡ B (mod S) and A ≡ 1 (mod P)!
        have hS_eq : S = ∏ Q ∈ s.erase P.1, Q ^ e Q := by
          dsimp only [S, e']
          rw [← Finset.mul_prod_erase s _ P.2, if_pos rfl, he1, Nat.sub_self, pow_zero, one_mul]
          exact Finset.prod_congr rfl fun Q hQ => by rw [if_neg (Finset.ne_of_mem_erase hQ)]
        have hcop_PS : IsCoprime P.1 S := by
          rw [hS_eq]
          exact IsCoprime.prod_right fun Q hQ => by
            have := hcop_P Q hQ; rwa [he1, pow_one] at this
        obtain ⟨u, w, huw⟩ := hcop_PS
        let A : K[X] := B + S * (w * (1 - B))
        have hA_S : S ∣ A - B := ⟨w * (1 - B), by dsimp [A]; ring⟩
        have hA_P : P.1 ∣ A - 1 := ⟨u * (B - 1), by dsimp [A]; linear_combination -(B - 1) * huw⟩
        have hA_cop_P : IsCoprime A P.1 := by
          obtain ⟨t, ht⟩ := hA_P
          exact ⟨1, -t, by linear_combination ht⟩
        have hA_cop_S : IsCoprime A S := by
          have : AdjoinRoot.mk S A = AdjoinRoot.mk S B := by
            rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]; exact hA_S
          exact isUnit_adjoinRoot_mk_iff.mp (this ▸ hB ▸ v.isUnit)
        have hA_cop_R : IsCoprime A R := by
          rw [hR_eq_PS]; exact hA_cop_P.mul_right hA_cop_S
        let uA := (isUnit_adjoinRoot_mk_iff.mpr hA_cop_R).unit
        refine ⟨uA, Units.ext ?_⟩
        change AdjoinRoot.mk S A = (v : AdjoinRoot S)
        rw [← hB, ← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]; exact hA_S
      · -- e P.1 ≥ 2, so P.1 ∣ S, hence IsCoprime B S implies IsCoprime B P.1 and IsCoprime B R
        have hP_dvd_S : P.1 ∣ S := by
          dsimp only [S, e']
          have he1_le : 1 ≤ e P.1 := (hprops P.1 P.2).2.2.1
          refine dvd_trans (dvd_pow_self P.1 (n := e P.1 - 1) (by omega)) ?_
          rw [← Finset.mul_prod_erase s _ P.2, if_pos rfl]
          exact dvd_mul_right _ _
        have hB_cop_P : IsCoprime B P.1 := isCoprime_of_dvd_right hB_cop_S hP_dvd_S
        have hB_cop_R : IsCoprime B R := by rw [hR_eq_PS]; exact hB_cop_P.mul_right hB_cop_S
        let uB := (isUnit_adjoinRoot_mk_iff.mpr hB_cop_R).unit
        refine ⟨uB, Units.ext ?_⟩
        change AdjoinRoot.mk S B = (v : AdjoinRoot S)
        exact hB
    -- Show χ kills ker (Units.map red)
    have hker : ∀ u ∈ (Units.map red.toMonoidHom).ker, MulChar.toUnitHom χ u = 1 := by
      intro u hu
      rw [MonoidHom.mem_ker, Units.ext_iff] at hu
      simp only [Units.coe_map, Units.val_one] at hu
      change red (u : AdjoinRoot R) = 1 at hu
      obtain ⟨A, hA⟩ := AdjoinRoot.mk_surjective (u : AdjoinRoot R)
      have hS_dvd_A : S ∣ A - 1 := by
        have hmap : red (AdjoinRoot.mk R A) = AdjoinRoot.mk S A := rfl
        rw [hA] at hmap
        rw [← AdjoinRoot.mk_eq_zero, map_sub, map_one, ← hmap, hu, sub_self]
      have hA_cop_R : IsCoprime A R := isUnit_adjoinRoot_mk_iff.mp (hA ▸ u.isUnit)
      have hχ_eq := crtCharEquiv_eval hR χ A hA_cop_R
      rw [hA] at hχ_eq
      rw [Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one, hχ_eq]
      refine Finset.prod_eq_one fun Q _ => ?_
      by_cases hQP : Q = P
      · rw [hQP]
        have hPe_dvd : P.1 ^ (e P.1 - 1) ∣ A - 1 := by
          refine dvd_trans ?_ hS_dvd_A
          dsimp only [S, e']
          rw [← Finset.mul_prod_erase s _ P.2, if_pos rfl]
          exact dvd_mul_right _ _
        have hA_cop_P : IsCoprime A (P.1 ^ e P.1) := by
          refine isCoprime_of_dvd_right hA_cop_R ?_
          rw [hR_eq]; exact Finset.dvd_prod_of_mem _ P.2
        let uP := (isUnit_adjoinRoot_mk_iff.mpr hA_cop_P).unit
        have huP_mem : uP ∈ primSubgroup P.1 (e P.1) := by
          rw [mem_primSubgroup_iff (hprops P.1 P.2).2.2.1]
          intro B hB
          have hBA : P.1 ^ e P.1 ∣ B - A := by
            rw [← AdjoinRoot.mk_eq_zero, map_sub, hB]; change (uP : AdjoinRoot (P.1 ^ e P.1)) - AdjoinRoot.mk _ A = 0
            simp [uP]
          have hBA' : P.1 ^ (e P.1 - 1) ∣ B - A := (pow_dvd_pow P.1 (Nat.sub_le _ 1)).trans hBA
          have := dvd_add hBA' hPe_dvd
          rwa [sub_add_sub_cancel] at this
        have h1 := hall uP huP_mem
        simpa [uP] using h1
      · have hQe_dvd : Q.1 ^ e Q.1 ∣ A - 1 := by
          refine dvd_trans ?_ hS_dvd_A
          dsimp only [S, e']
          have hne : Q.1 ≠ P.1 := fun h => hQP (Subtype.ext h)
          have hdvd := Finset.dvd_prod_of_mem (fun X => X ^ (if X = P.1 then e P.1 - 1 else e X)) Q.2
          rwa [if_neg hne] at hdvd
        have hmk1 : AdjoinRoot.mk (Q.1 ^ e Q.1) A = 1 := by
          rw [← sub_eq_zero, ← map_one (AdjoinRoot.mk _), ← map_sub, AdjoinRoot.mk_eq_zero]
          exact hQe_dvd
        rw [hmk1, map_one]
    -- Lift MulChar.toUnitHom χ along surjective Units.map red.toMonoidHom
    let φ₁ : (AdjoinRoot S)ˣ →* ℂˣ :=
      { toFun := fun v => MulChar.toUnitHom χ (hred_unit_surj v).choose
        map_one' := by
          have hmem : (hred_unit_surj 1).choose ∈ (Units.map red.toMonoidHom).ker := by
            rw [MonoidHom.mem_ker]; exact (hred_unit_surj 1).choose_spec
          exact hker _ hmem
        map_mul' := fun v₁ v₂ => by
          have hmem : (hred_unit_surj (v₁ * v₂)).choose *
              ((hred_unit_surj v₁).choose * (hred_unit_surj v₂).choose)⁻¹ ∈
              (Units.map red.toMonoidHom).ker := by
            rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul,
              (hred_unit_surj (v₁ * v₂)).choose_spec,
              (hred_unit_surj v₁).choose_spec, (hred_unit_surj v₂).choose_spec, mul_inv_cancel]
          have h0 := hker _ hmem
          rw [map_mul, map_inv, map_mul, mul_inv_eq_one] at h0
          exact h0 }
    refine hprim ⟨S, hS_mon, hS_deg, hS_dvd, MulChar.ofUnitHom φ₁, fun A hA => ?_⟩
    let uA := (isUnit_adjoinRoot_mk_iff.mpr hA).unit
    let vA := Units.map red.toMonoidHom uA
    have hvA_val : (vA : AdjoinRoot S) = AdjoinRoot.mk S A := rfl
    rw [← hvA_val, MulChar.ofUnitHom_eq, MulChar.equivToUnitHom_symm_coe]
    change χ (uA : AdjoinRoot R) = ((MulChar.toUnitHom χ (hred_unit_surj vA).choose : ℂˣ) : ℂ)
    have hmem : uA * ((hred_unit_surj vA).choose)⁻¹ ∈ (Units.map red.toMonoidHom).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, (hred_unit_surj vA).choose_spec, mul_inv_cancel]
    have h0 := hker _ hmem
    rw [map_mul, map_inv, mul_inv_eq_one] at h0
    rw [← h0, MulChar.coe_toUnitHom]
  · -- Conversely: if every χ_P is nontrivial on primSubgroup P (e P), then χ is primitive
    intro hall ⟨S, hS_mon, hS_deg, hS_dvd, χ₁, hχ₁⟩
    -- There exists P ∈ s such that ¬ (P^(e P) ∣ S)
    have hexP : ∃ P : s, ¬ (P.1 ^ e P.1 ∣ S) := by
      by_contra h
      push Not at h
      have hRS : R ∣ S := by
        rw [hR_eq]
        exact Finset.prod_dvd_of_coprime
          (fun P hP Q hQ hne => pairwise_coprime_primeDivisors hR hP hQ hne _ _)
          (fun P hP => h ⟨P, hP⟩)
      have hle := Polynomial.natDegree_le_of_dvd hRS hS_mon.ne_zero
      omega
    obtain ⟨P, hP_ndvd⟩ := hexP
    obtain ⟨u, hu_mem, hu_ne⟩ := hall P
    -- Build element of (AdjoinRoot R)ˣ with P-coord u and Q-coord 1 for Q ≠ P
    let a : (AdjoinRoot R)ˣ := eR.symm (Pi.mulSingle P u)
    obtain ⟨A, hA⟩ := AdjoinRoot.mk_surjective (a : AdjoinRoot R)
    have hA_cop_R : IsCoprime A R := isUnit_adjoinRoot_mk_iff.mp (hA ▸ a.isUnit)
    -- Show S ∣ A - 1 by showing S divides R / P and R / P divides A - 1!
    let e' : K[X] → ℕ := fun Q => if Q = P.1 then e P.1 - 1 else e Q
    let R' : K[X] := ∏ Q ∈ s, Q ^ (e' Q)
    have hS_dvd_R' : S ∣ R' := by
      -- Since S ∣ R and ¬ P^(e P) ∣ S, S ∣ R'!
      have hR_eq_PR' : R = P.1 * R' := by
        rw [hR_eq]
        dsimp only [R', e']
        rw [← Finset.mul_prod_erase s _ P.2, ← Finset.mul_prod_erase s _ P.2]
        have he1 : 1 ≤ e P.1 := (hprops P.1 P.2).2.2.1
        have hpow : P.1 ^ e P.1 = P.1 * P.1 ^ (e P.1 - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel he1, pow_succ']
        have herase : ∏ Q ∈ s.erase P.1, Q ^ (if Q = P.1 then e P.1 - 1 else e Q) =
            ∏ Q ∈ s.erase P.1, Q ^ e Q :=
          Finset.prod_congr rfl fun Q hQ => by rw [if_neg (Finset.ne_of_mem_erase hQ)]
        rw [if_pos rfl, herase, ← mul_assoc, hpow]
      obtain ⟨T, hT⟩ := hS_dvd
      have hP_dvd_T : P.1 ∣ T := by
        by_contra hP_ndvd_T
        have hP_prime : Prime P.1 := (UniqueFactorizationMonoid.irreducible_iff_prime).mp (hprops P.1 P.2).2.1
        have hcop_PT : IsCoprime (P.1 ^ e P.1) T :=
          (hP_prime.irreducible.coprime_iff_not_dvd.mpr hP_ndvd_T).pow_left
        have hPe_dvd_R : P.1 ^ e P.1 ∣ R := by rw [hR_eq]; exact Finset.dvd_prod_of_mem _ P.2
        rw [hT] at hPe_dvd_R
        exact hP_ndvd (hcop_PT.dvd_of_dvd_mul_right hPe_dvd_R)
      obtain ⟨T', rfl⟩ := hP_dvd_T
      refine ⟨T', ?_⟩
      have hmul : P.1 * R' = P.1 * (S * T') := by rw [← hR_eq_PR', hT]; ring
      exact mul_left_cancel₀ (hprops P.1 P.2).1.ne_zero hmul
    have hR'_dvd_A : R' ∣ A - 1 := by
      refine Finset.prod_dvd_of_coprime
        (fun Q hQ Q' hQ' hne => pairwise_coprime_primeDivisors hR hQ hQ' hne _ _) ?_
      intro Q hQ
      dsimp only [e']
      by_cases hQP : Q = P.1
      · subst hQP
        rw [if_pos rfl]
        have hA_P : AdjoinRoot.mk (P.1 ^ e P.1) A = (u : AdjoinRoot (P.1 ^ e P.1)) := by
          rw [← crtRingEquiv_mk hR A P, hA]
          have h1 : crtRingEquiv hR (a : AdjoinRoot R) P = ((eR a P : (AdjoinRoot (P.1 ^ e P.1))ˣ) : AdjoinRoot (P.1 ^ e P.1)) := rfl
          rw [h1]; simp [a]
        exact (mem_primSubgroup_iff (hprops P.1 P.2).2.2.1 u).mp hu_mem A hA_P
      · rw [if_neg hQP]
        have hA_Q : AdjoinRoot.mk (Q ^ e Q) A = 1 := by
          rw [← crtRingEquiv_mk hR A ⟨Q, hQ⟩, hA]
          have h1 : crtRingEquiv hR (a : AdjoinRoot R) ⟨Q, hQ⟩ =
              ((eR a ⟨Q, hQ⟩ : (AdjoinRoot (Q ^ e Q))ˣ) : AdjoinRoot (Q ^ e Q)) := rfl
          rw [h1]
          have hne : (⟨Q, hQ⟩ : s) ≠ P := fun h => hQP (congrArg Subtype.val h)
          simp [a, hne]
        rw [← AdjoinRoot.mk_eq_zero, map_sub, map_one, hA_Q, sub_self]
    have hA_S : AdjoinRoot.mk S A = 1 := by
      rw [← sub_eq_zero, ← map_one (AdjoinRoot.mk S), ← map_sub, AdjoinRoot.mk_eq_zero]
      exact hS_dvd_R'.trans hR'_dvd_A
    have hχA_one : χ (AdjoinRoot.mk R A) = 1 := by
      rw [hχ₁ A hA_cop_R, hA_S, map_one]
    have hχA_eq := crtCharEquiv_eval hR χ A hA_cop_R
    rw [hχA_one] at hχA_eq
    have hprod_eq : ∏ Q : s, (crtCharEquiv hR χ Q) (AdjoinRoot.mk (Q.1 ^ e Q.1) A) =
        (crtCharEquiv hR χ P) (u : AdjoinRoot (P.1 ^ e P.1)) := by
      rw [Finset.prod_eq_single P]
      · have hA_P : AdjoinRoot.mk (P.1 ^ e P.1) A = (u : AdjoinRoot (P.1 ^ e P.1)) := by
          rw [← crtRingEquiv_mk hR A P, hA]
          have h1 : crtRingEquiv hR (a : AdjoinRoot R) P = ((eR a P : (AdjoinRoot (P.1 ^ e P.1))ˣ) : AdjoinRoot (P.1 ^ e P.1)) := rfl
          rw [h1]; simp [a]
        rw [hA_P]
      · intro Q _ hQP
        have hA_Q : AdjoinRoot.mk (Q.1 ^ e Q.1) A = 1 := by
          rw [← crtRingEquiv_mk hR A Q, hA]
          have h1 : crtRingEquiv hR (a : AdjoinRoot R) Q = ((eR a Q : (AdjoinRoot (Q.1 ^ e Q.1))ˣ) : AdjoinRoot (Q.1 ^ e Q.1)) := rfl
          rw [h1]; simp [a, hQP]
        rw [hA_Q, map_one]
      · intro h; exact absurd (Finset.mem_univ P) h
    exact hu_ne (hprod_eq.symm.trans hχA_eq.symm)

private lemma card_primSubgroup_ge {K : Type} [Field K] [Fintype K] {P : K[X]} {e : ℕ}
    (hP : Irreducible P) (he : 1 ≤ e) :
    (Fintype.card K) ^ P.natDegree - 1 ≤ Nat.card (primSubgroup P e) := by
  have : Module.Finite K (AdjoinRoot (P ^ e)) :=
    (AdjoinRoot.powerBasis (pow_ne_zero e hP.ne_zero)).finite
  have : Finite (AdjoinRoot (P ^ e)) := Module.finite_of_finite K
  have : Module.Finite K (AdjoinRoot P) := (AdjoinRoot.powerBasis hP.ne_zero).finite
  have : Finite (AdjoinRoot P) := Module.finite_of_finite K
  by_cases h1 : e ≤ 1
  · have he1 : e = 1 := by omega
    subst he1
    have htop : primSubgroup P 1 = ⊤ := if_pos le_rfl
    rw [htop, Subgroup.card_top, pow_one]
    let toUnit : {x : AdjoinRoot P // x ≠ 0} → (AdjoinRoot P)ˣ := fun x =>
      let A := (AdjoinRoot.mk_surjective x.1).choose
      have hA : AdjoinRoot.mk P A = x.1 := (AdjoinRoot.mk_surjective x.1).choose_spec
      have hndvd : ¬ P ∣ A := fun h => x.2 (hA ▸ AdjoinRoot.mk_eq_zero.mpr h)
      have hcop : IsCoprime A P := (hP.coprime_iff_not_dvd.mpr hndvd).symm
      (isUnit_adjoinRoot_mk_iff.mpr hcop).unit
    have hinj : Function.Injective toUnit := by
      intro x y hxy
      apply Subtype.ext
      have hx := (AdjoinRoot.mk_surjective x.1).choose_spec
      have hy := (AdjoinRoot.mk_surjective y.1).choose_spec
      have hval := congrArg Units.val hxy
      dsimp only [toUnit] at hval
      simp only [IsUnit.unit_spec] at hval
      rw [← hx, ← hy, hval]
    have hcard_le := Nat.card_le_card_of_injective toUnit hinj
    have hcard_nz : Nat.card {x : AdjoinRoot P // x ≠ 0} = Nat.card (AdjoinRoot P) - 1 := by
      classical
      let _ := Fintype.ofFinite (AdjoinRoot P)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
      have h1 : Fintype.card {x : AdjoinRoot P // x = 0} = 1 := Fintype.card_unique
      rw [h1]
    rw [hcard_nz, card_adjoinRoot hP.ne_zero] at hcard_le
    exact hcard_le
  · -- e ≥ 2: inject AdjoinRoot P into primSubgroup P e via g ↦ 1 + P^(e-1) * g
    have he2 : 2 ≤ e := by omega
    let f : AdjoinRoot P → primSubgroup P e := fun x =>
      let g := (AdjoinRoot.mk_surjective x).choose
      have hcop : IsCoprime (1 + P ^ (e - 1) * g) (P ^ e) := by
        have hcopP : IsCoprime (1 + P ^ (e - 1) * g) P := by
          refine ⟨1, -(P ^ (e - 2) * g), ?_⟩
          have hpow : P ^ (e - 1) = P ^ (e - 2) * P := by
            conv_lhs => rw [show e - 1 = (e - 2) + 1 by omega, pow_succ]
          rw [hpow]; ring
        exact hcopP.pow_right
      let u := (isUnit_adjoinRoot_mk_iff.mpr hcop).unit
      ⟨u, by
        rw [mem_primSubgroup_iff he]
        intro A hA
        have hPe_dvd : P ^ e ∣ A - (1 + P ^ (e - 1) * g) := by
          rw [← AdjoinRoot.mk_eq_zero, map_sub, hA]
          change (u : AdjoinRoot (P ^ e)) - AdjoinRoot.mk (P ^ e) (1 + P ^ (e - 1) * g) = 0
          simp [u]
        have h1 : P ^ (e - 1) ∣ A - (1 + P ^ (e - 1) * g) := (pow_dvd_pow P (Nat.sub_le e 1)).trans hPe_dvd
        have h2 : P ^ (e - 1) ∣ P ^ (e - 1) * g := dvd_mul_right _ _
        have h3 := dvd_add h1 h2
        rwa [show A - (1 + P ^ (e - 1) * g) + P ^ (e - 1) * g = A - 1 by ring] at h3⟩
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have hx := (AdjoinRoot.mk_surjective x).choose_spec
      have hy := (AdjoinRoot.mk_surjective y).choose_spec
      set gx := (AdjoinRoot.mk_surjective x).choose
      set gy := (AdjoinRoot.mk_surjective y).choose
      have hval := congrArg (fun z : primSubgroup P e => (z.1 : AdjoinRoot (P ^ e))) hxy
      dsimp only [f] at hval
      simp only [IsUnit.unit_spec] at hval
      have hdvd : P ^ e ∣ P ^ (e - 1) * (gx - gy) := by
        rw [show P ^ (e - 1) * (gx - gy) = (1 + P ^ (e - 1) * gx) - (1 + P ^ (e - 1) * gy) by ring,
          ← AdjoinRoot.mk_eq_zero, map_sub, hval, sub_self]
      have hpow : P ^ e = P ^ (e - 1) * P := by
        conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
      rw [hpow] at hdvd
      have hP_dvd : P ∣ gx - gy := (mul_dvd_mul_iff_left (pow_ne_zero (e - 1) hP.ne_zero)).mp hdvd
      rw [← hx, ← hy, ← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
      exact hP_dvd
    have hle := Nat.card_le_card_of_injective f hf_inj
    rw [card_adjoinRoot hP.ne_zero] at hle
    exact (Nat.sub_le _ 1).trans hle

private lemma card_dirichletChar_le_exp_mul_phiStar {K : Type} [Field K] [Fintype K] {R : K[X]}
    (hR : R.Monic) (hphi : 0 < phiStar R) :
    (Nat.card (DirichletChar R) : ℝ) ≤
      Real.exp (3 * (Nat.log 2 R.natDegree : ℝ) + 3) * (phiStar R : ℝ) := by
  let s := primeDivisors R
  let e : K[X] → ℕ := fun P => (UniqueFactorizationMonoid.normalizedFactors R).count P
  have hprops := (primeDivisors_props hR).1
  have : Module.Finite K (AdjoinRoot R) := hR.finite_adjoinRoot
  have : Finite (AdjoinRoot R) := Module.finite_of_finite K
  have : Finite (DirichletChar R) := MulChar.finite
  have hfinP : ∀ P : s, Finite (AdjoinRoot (P.1 ^ (e P.1))) := fun P => by
    have : Module.Finite K (AdjoinRoot (P.1 ^ (e P.1))) :=
      (AdjoinRoot.powerBasis (pow_ne_zero _ (hprops P.1 P.2).1.ne_zero)).finite
    exact Module.finite_of_finite K
  -- Primitivity splits as a product over P : s
  let GoodP : (P : s) → Type := fun P =>
    {χP : DirichletChar (P.1 ^ (e P.1)) //
      ∃ u ∈ primSubgroup P.1 (e P.1), χP (u : AdjoinRoot (P.1 ^ (e P.1))) ≠ 1}
  have heq_prim : {χ : DirichletChar R // IsPrimitive χ} ≃ ∀ P : s, GoodP P :=
    { toFun := fun ⟨χ, hχ⟩ P => ⟨crtCharEquiv hR χ P, (isPrimitive_iff_crt hR χ).mp hχ P⟩
      invFun := fun f => ⟨(crtCharEquiv hR).symm (fun P => (f P).1),
        (isPrimitive_iff_crt hR _).mpr fun P => by
          simpa [MulEquiv.apply_symm_apply] using (f P).2⟩
      left_inv := fun ⟨χ, _⟩ => by ext1; simp
      right_inv := fun f => by ext P; simp }
  have hphi_prod : phiStar R = ∏ P : s, Nat.card (GoodP P) := by
    unfold phiStar
    rw [Nat.card_congr heq_prim, Nat.card_pi]
  have htot_prod : Nat.card (DirichletChar R) = ∏ P : s, Nat.card (DirichletChar (P.1 ^ (e P.1))) := by
    rw [Nat.card_congr (crtCharEquiv hR).toEquiv, Nat.card_pi]
  -- For each P : s, compute Nat.card (GoodP P) using MulChar duality
  have hlocal_ratio : ∀ P : s,
      (Nat.card (DirichletChar (P.1 ^ (e P.1))) : ℝ) ≤
        Real.exp (3 / (Fintype.card K : ℝ) ^ P.1.natDegree) * (Nat.card (GoodP P) : ℝ) := by
    intro P
    have := hfinP P
    have : Finite (DirichletChar (P.1 ^ (e P.1))) := MulChar.finite
    let M := AdjoinRoot (P.1 ^ (e P.1))
    let H := primSubgroup P.1 (e P.1)
    let Bad := (MulChar.subgroupOrderIsoSubgroupMulChar M ℂ H).ofDual
    have hcard_tot : Nat.card (DirichletChar (P.1 ^ (e P.1))) = Nat.card Mˣ :=
      MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity M ℂ
    have hcard_bad : Nat.card Bad = Nat.card (Mˣ ⧸ H) :=
      MulChar.card_subgroupOrderIsoSubgroupMulChar
    have hgood_eq : Nat.card (GoodP P) = Nat.card (DirichletChar (P.1 ^ (e P.1))) - Nat.card Bad := by
      let _ := Fintype.ofFinite (DirichletChar (P.1 ^ (e P.1)))
      have heq_sub : GoodP P ≃ {χ : DirichletChar (P.1 ^ (e P.1)) // χ ∉ Bad} :=
        Equiv.subtypeEquivRight fun χ => by
          dsimp only [Bad]
          rw [MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff]
          push Not; rfl
      rw [Nat.card_congr heq_sub, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    have hlag : Nat.card (Mˣ ⧸ H) * Nat.card H = Nat.card Mˣ := by
      have := Subgroup.card_mul_index H
      rw [mul_comm, ← Subgroup.index_eq_card]
      exact this
    have hgood_pos : 0 < Nat.card (GoodP P) := by
      rw [hphi_prod] at hphi
      exact Nat.pos_of_ne_zero fun h0 => by
        rw [Finset.prod_eq_zero (Finset.mem_univ P) h0] at hphi; omega
    have hH_ge2 : 2 ≤ Nat.card H := by
      have hbad_lt : Nat.card Bad < Nat.card (DirichletChar (P.1 ^ (e P.1))) := by omega
      rw [hcard_bad, hcard_tot] at hbad_lt
      have hquot_pos : 0 < Nat.card (Mˣ ⧸ H) := Nat.card_pos
      nlinarith
    have hH_ge_q : (Fintype.card K) ^ P.1.natDegree - 1 ≤ Nat.card H :=
      card_primSubgroup_ge (hprops P.1 P.2).2.1 (hprops P.1 P.2).2.2.1
    -- Exact relation: card_tot * (card H - 1) = card H * card_good
    have hrel : Nat.card (DirichletChar (P.1 ^ (e P.1))) * (Nat.card H - 1) =
        Nat.card H * Nat.card (GoodP P) := by
      rw [hgood_eq, hcard_tot, hcard_bad]
      have hle : Nat.card (Mˣ ⧸ H) ≤ Nat.card Mˣ := by nlinarith
      zify [hle, (by omega : 1 ≤ Nat.card H)]
      have hlagZ : (Nat.card (Mˣ ⧸ H) : ℤ) * (Nat.card H : ℤ) = (Nat.card Mˣ : ℤ) := by exact_mod_cast hlag
      nlinarith
    have hrelR : (Nat.card (DirichletChar (P.1 ^ (e P.1))) : ℝ) * ((Nat.card H : ℝ) - 1) =
        (Nat.card H : ℝ) * (Nat.card (GoodP P) : ℝ) := by
      have h1 : ((Nat.card (DirichletChar (P.1 ^ (e P.1))) * (Nat.card H - 1) : ℕ) : ℝ) =
          ((Nat.card H * Nat.card (GoodP P) : ℕ) : ℝ) := by exact_mod_cast hrel
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Nat.card H), Nat.cast_one] at h1
      exact h1
    have hHm1_pos : (0 : ℝ) < (Nat.card H : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Nat.card H : ℝ) := by exact_mod_cast hH_ge2
      linarith
    have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) ^ P.1.natDegree := by positivity
    have hq_ge2 : (2 : ℝ) ≤ (Fintype.card K : ℝ) ^ P.1.natDegree := by
      have hK2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
      have hd1 : 1 ≤ P.1.natDegree := (hprops P.1 P.2).2.2.2
      exact_mod_cast (by calc 2 = 2 ^ 1 := by norm_num
        _ ≤ (Fintype.card K) ^ 1 := Nat.pow_le_pow_left hK2 1
        _ ≤ (Fintype.card K) ^ P.1.natDegree := Nat.pow_le_pow_right (by omega) hd1)
    -- Show (card H) / (card H - 1) ≤ 1 + 3 / q^{deg P} ≤ exp(3 / q^{deg P})
    have hfrac : (Nat.card H : ℝ) / ((Nat.card H : ℝ) - 1) ≤ 1 + 3 / (Fintype.card K : ℝ) ^ P.1.natDegree := by
      rw [div_le_iff₀ hHm1_pos]
      have h3 : (Fintype.card K : ℝ) ^ P.1.natDegree ≤ 3 * ((Nat.card H : ℝ) - 1) := by
        by_cases hH3 : 3 ≤ Nat.card H
        · have h1 : (Fintype.card K : ℝ) ^ P.1.natDegree - 1 ≤ (Nat.card H : ℝ) := by
            have hle : (Fintype.card K) ^ P.1.natDegree ≤ Nat.card H + 1 := by omega
            have hleR : ((Fintype.card K : ℝ) ^ P.1.natDegree) ≤ (Nat.card H : ℝ) + 1 := by exact_mod_cast hle
            linarith
          have hH3R : (3 : ℝ) ≤ (Nat.card H : ℝ) := by exact_mod_cast hH3
          linarith
        · have hH2 : Nat.card H = 2 := by omega
          have hq3 : (Fintype.card K) ^ P.1.natDegree ≤ 3 := by omega
          have hq3R : (Fintype.card K : ℝ) ^ P.1.natDegree ≤ 3 := by exact_mod_cast hq3
          rw [hH2]; norm_num; linarith
      have hmul := div_le_div_of_nonneg_right h3 hq_pos.le
      rw [div_self hq_pos.ne'] at hmul
      nlinarith [show 3 * ((Nat.card H : ℝ) - 1) / (Fintype.card K : ℝ) ^ P.1.natDegree =
        (3 / (Fintype.card K : ℝ) ^ P.1.natDegree) * ((Nat.card H : ℝ) - 1) by ring]
    have hexp : 1 + 3 / (Fintype.card K : ℝ) ^ P.1.natDegree ≤
        Real.exp (3 / (Fintype.card K : ℝ) ^ P.1.natDegree) := by
      linarith [Real.add_one_le_exp (3 / (Fintype.card K : ℝ) ^ P.1.natDegree)]
    have hdiv_eq : (Nat.card (DirichletChar (P.1 ^ (e P.1))) : ℝ) =
        ((Nat.card H : ℝ) / ((Nat.card H : ℝ) - 1)) * (Nat.card (GoodP P) : ℝ) := by
      field_simp [hHm1_pos.ne']; linarith
    rw [hdiv_eq]
    exact mul_le_mul_of_nonneg_right (hfrac.trans hexp) (Nat.cast_nonneg _)
  -- Multiply over all P : s and bound ∑_{P ∈ s} 3 / q^{deg P} ≤ 3 * log_2 (deg R) + 3
  have hprod_le : (Nat.card (DirichletChar R) : ℝ) ≤
      (∏ P : s, Real.exp (3 / (Fintype.card K : ℝ) ^ P.1.natDegree)) * (phiStar R : ℝ) := by
    rw [htot_prod, hphi_prod, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun P _ => hlocal_ratio P
  rw [← Real.exp_sum] at hprod_le
  refine hprod_le.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
  -- Bound ∑ P : s, 3 / q^{deg P} ≤ 3 * Nat.log 2 R.natDegree + 3
  rw [Finset.univ_eq_attach, Finset.sum_attach s (fun P => 3 / (Fintype.card K : ℝ) ^ P.natDegree)]
  let L := Nat.log 2 R.natDegree
  let s1 := s.filter (fun P => P.natDegree ≤ L)
  let s2 := s.filter (fun P => L < P.natDegree)
  have hpart : s = s1 ∪ s2 := by
    ext P; simp only [s1, s2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hP; by_cases h : P.natDegree ≤ L
      · exact Or.inl ⟨hP, h⟩
      · exact Or.inr ⟨hP, by omega⟩
    · rintro (⟨hP, _⟩ | ⟨hP, _⟩) <;> exact hP
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]; intro P h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  rw [hpart, Finset.sum_union hdisj]
  -- Part 1: deg P ≤ L
  have hs1_le : ∑ P ∈ s1, 3 / (Fintype.card K : ℝ) ^ P.natDegree ≤ 3 * (L : ℝ) := by
    have hcov : s1 ⊆ (Finset.Icc 1 L).biUnion (fun d => s1.filter (fun P => P.natDegree = d)) := by
      intro P hP
      have hP_s := (Finset.mem_filter.mp hP).1
      have hP_le := (Finset.mem_filter.mp hP).2
      exact Finset.mem_biUnion.mpr ⟨P.natDegree,
        Finset.mem_Icc.mpr ⟨(hprops P hP_s).2.2.2, hP_le⟩, Finset.mem_filter.mpr ⟨hP, rfl⟩⟩
    have hdisj_d : Set.PairwiseDisjoint (Finset.Icc 1 L : Set ℕ)
        (fun d => s1.filter (fun P => P.natDegree = d)) := by
      intro d₁ _ d₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro P h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    calc ∑ P ∈ s1, 3 / (Fintype.card K : ℝ) ^ P.natDegree
        ≤ ∑ P ∈ (Finset.Icc 1 L).biUnion (fun d => s1.filter (fun P => P.natDegree = d)),
            3 / (Fintype.card K : ℝ) ^ P.natDegree :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
      _ = ∑ d ∈ Finset.Icc 1 L, ∑ P ∈ s1.filter (fun P => P.natDegree = d),
            3 / (Fintype.card K : ℝ) ^ P.natDegree := Finset.sum_biUnion hdisj_d
      _ ≤ ∑ d ∈ Finset.Icc 1 L, (3 : ℝ) := by
          refine Finset.sum_le_sum fun d _ => ?_
          have hsub_m : s1.filter (fun P => P.natDegree = d) ⊆ monicOfDegree K d := by
            intro P hP
            have hP_s := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1
            have hdeg := (Finset.mem_filter.mp hP).2
            unfold monicOfDegree
            refine Finset.mem_image.mpr ⟨fun i : Fin d => P.coeff i, Finset.mem_univ _, ?_⟩
            ext n
            rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
            by_cases hn : n < d
            · rw [if_neg (by omega), zero_add]
              rw [Finset.sum_eq_single ⟨n, hn⟩]
              · simp
              · intro i _ hne
                rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hne (Fin.ext h.symm))]
              · intro h; exact absurd (Finset.mem_univ _) h
            · have hsum0 : ∑ i : Fin d, (C (P.coeff ↑i) * X ^ (i : ℕ)).coeff n = 0 :=
                Finset.sum_eq_zero fun i _ => by rw [Polynomial.coeff_C_mul_X_pow, if_neg (by have := i.isLt; omega)]
              rw [hsum0, add_zero]
              by_cases hnd : n = d
              · subst hnd; rw [if_pos rfl, ← hdeg]; exact (hprops P hP_s).1.leadingCoeff.symm
              · rw [if_neg hnd]; exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
          have hcard : (s1.filter (fun P => P.natDegree = d)).card ≤ (Fintype.card K) ^ d :=
            (Finset.card_le_card hsub_m).trans (monicOfDegree_card_le K d)
          have hsum_eq : ∑ P ∈ s1.filter (fun P => P.natDegree = d),
              3 / (Fintype.card K : ℝ) ^ P.natDegree =
              ((s1.filter (fun P => P.natDegree = d)).card : ℝ) * (3 / (Fintype.card K : ℝ) ^ d) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_congr rfl fun P hP => by rw [(Finset.mem_filter.mp hP).2]
          rw [hsum_eq]
          have hcardR : ((s1.filter (fun P => P.natDegree = d)).card : ℝ) ≤ (Fintype.card K : ℝ) ^ d := by
            exact_mod_cast hcard
          calc ((s1.filter (fun P => P.natDegree = d)).card : ℝ) * (3 / (Fintype.card K : ℝ) ^ d)
              ≤ (Fintype.card K : ℝ) ^ d * (3 / (Fintype.card K : ℝ) ^ d) :=
                mul_le_mul_of_nonneg_right hcardR (by positivity)
            _ = 3 := by field_simp [(by positivity : (0 : ℝ) < (Fintype.card K : ℝ) ^ d).ne']
      _ = 3 * (L : ℝ) := by simp [Nat.card_Icc]; ring
  -- Part 2: deg P > L (hence q^{deg P} ≥ 2^{L+1} > R.natDegree, and s2.card ≤ R.natDegree)
  have hs2_le : ∑ P ∈ s2, 3 / (Fintype.card K : ℝ) ^ P.natDegree ≤ 3 := by
    by_cases hR0 : R.natDegree = 0
    · have hs_empty : s = ∅ := by
        ext P; simp only [Finset.notMem_empty, iff_false]
        intro hP
        have h1 := (primeDivisors_props hR).2
        have hdvd : P ∣ R := by
          rw [h1]
          exact dvd_trans (dvd_pow_self P (by have := (hprops P hP).2.2.1; omega))
            (Finset.dvd_prod_of_mem _ hP)
        have hle := Polynomial.natDegree_le_of_dvd hdvd hR.ne_zero
        have := (hprops P hP).2.2.2; omega
      have hs2_empty : s2 = ∅ := by simp [s2, hs_empty]
      rw [hs2_empty, Finset.sum_empty]; norm_num
    · have hR_pos : 0 < R.natDegree := Nat.pos_of_ne_zero hR0
      have hs2_card : s2.card ≤ R.natDegree := by
        have hdeg_sum : R.natDegree = ∑ P ∈ s, e P * P.natDegree := by
          have h1 := (primeDivisors_props hR).2
          conv_lhs => rw [h1]
          rw [Polynomial.natDegree_prod_of_monic _ _ fun P hP => (hprops P hP).1.pow (e P)]
          exact Finset.sum_congr rfl fun P _ => Polynomial.natDegree_pow P (e P)
        calc s2.card ≤ s.card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = ∑ _P ∈ s, 1 := by simp
          _ ≤ ∑ P ∈ s, e P * P.natDegree := Finset.sum_le_sum fun P hP => by
              have h1 := (hprops P hP).2.2.1; have h2 := (hprops P hP).2.2.2; nlinarith
          _ = R.natDegree := hdeg_sum.symm
      have hterm_le : ∀ P ∈ s2, 3 / (Fintype.card K : ℝ) ^ P.natDegree ≤ 3 / (R.natDegree : ℝ) := by
        intro P hP
        have hgt : L < P.natDegree := (Finset.mem_filter.mp hP).2
        have h2pow : R.natDegree < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) R.natDegree
        have hK2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
        have hq_ge : R.natDegree ≤ (Fintype.card K) ^ P.natDegree := by
          calc R.natDegree ≤ 2 ^ (L + 1) := h2pow.le
            _ ≤ 2 ^ P.natDegree := Nat.pow_le_pow_right (by decide) hgt
            _ ≤ (Fintype.card K) ^ P.natDegree := Nat.pow_le_pow_left hK2 _
        exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hR_pos) (by exact_mod_cast hq_ge)
      calc ∑ P ∈ s2, 3 / (Fintype.card K : ℝ) ^ P.natDegree
          ≤ ∑ _P ∈ s2, 3 / (R.natDegree : ℝ) := Finset.sum_le_sum hterm_le
        _ = (s2.card : ℝ) * (3 / (R.natDegree : ℝ)) := by simp
        _ ≤ (R.natDegree : ℝ) * (3 / (R.natDegree : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hs2_card) (by positivity)
        _ = 3 := by field_simp [(by exact_mod_cast hR_pos : (0 : ℝ) < R.natDegree).ne']
  linarith

-- Section 3: Character orthogonality and exact 2m-th moment bound for S1

private lemma mulChar_sum_eq_ite {M : Type*} [CommMonoid M] [Finite M]
    [Fintype (MulChar M ℂ)] [HasEnoughRootsOfUnity ℂ (Monoid.exponent Mˣ)] (a : M) :
    ∑ χ : MulChar M ℂ, χ a = if a = 1 then (Fintype.card (MulChar M ℂ) : ℂ) else 0 := by
  split_ifs with ha
  · subst ha; simp
  · obtain ⟨ψ, hψ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity M ℂ ha
    have hshift : ψ a * ∑ χ : MulChar M ℂ, χ a = ∑ χ : MulChar M ℂ, χ a := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft ψ) _ _ fun χ => ?_
      simp [MulChar.coeToFun_mul]
    have hzero : (ψ a - 1) * ∑ χ : MulChar M ℂ, χ a = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hψ)

private lemma mulChar_conj_eq_inv {K : Type} [Field K] [Fintype K] {R : K[X]} (hR : R.Monic)
    (χ : DirichletChar R) (a : AdjoinRoot R) :
    starRingEnd ℂ (χ a) = (χ⁻¹ : DirichletChar R) a := by
  have : Module.Finite K (AdjoinRoot R) := hR.finite_adjoinRoot
  have : Finite (AdjoinRoot R) := Module.finite_of_finite K
  by_cases hu : IsUnit a
  · obtain ⟨u, rfl⟩ := hu
    have hnorm1 : ‖χ (u : AdjoinRoot R)‖ = 1 := by
      let n := Nat.card (AdjoinRoot R)ˣ
      have hn : 0 < n := Nat.card_pos
      have hpow : (χ (u : AdjoinRoot R)) ^ n = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one, map_one]
      have hnp : ‖χ (u : AdjoinRoot R)‖ ^ n = 1 := by rw [← norm_pow, hpow, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp hnp
    have hmul : χ (u : AdjoinRoot R) * starRingEnd ℂ (χ (u : AdjoinRoot R)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]; norm_num
    have hinv_eq : (χ⁻¹ : DirichletChar R) (u : AdjoinRoot R) = (χ (u : AdjoinRoot R))⁻¹ := by
      have h1 : χ (u : AdjoinRoot R) * (χ⁻¹ : DirichletChar R) (u : AdjoinRoot R) = 1 := by
        rw [← MulChar.mul_apply, mul_inv_cancel]; simp [MulChar.one_apply_coe]
      exact eq_inv_of_mul_eq_one_right h1
    rw [hinv_eq]
    exact eq_inv_of_mul_eq_one_right hmul
  · rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu, map_zero]

private lemma exists_perm_of_multiset_map_eq {α : Type*} :
    ∀ {m : ℕ} (f g : Fin m → α),
      (Finset.univ : Finset (Fin m)).val.map f = (Finset.univ : Finset (Fin m)).val.map g →
      ∃ σ : Equiv.Perm (Fin m), g = f ∘ σ := by
  intro m
  induction m with
  | zero =>
    intro f g _
    exact ⟨Equiv.refl _, funext fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro f g hmap
    have hmem : f 0 ∈ (Finset.univ : Finset (Fin (m + 1))).val.map g := by
      rw [← hmap]; exact Multiset.mem_map_of_mem f (Finset.mem_val.mpr (Finset.mem_univ (0 : Fin (m + 1))))
    obtain ⟨j, _, hgj⟩ := Multiset.mem_map.mp hmem
    let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j
    let g' : Fin (m + 1) → α := g ∘ τ
    have hg'0 : g' 0 = f 0 := by dsimp [g', τ]; simp [hgj]
    have hmap' : (Finset.univ : Finset (Fin (m + 1))).val.map f =
        (Finset.univ : Finset (Fin (m + 1))).val.map g' := by
      rw [hmap]
      have hperm : (Finset.univ : Finset (Fin (m + 1))).val.map τ = (Finset.univ : Finset (Fin (m + 1))).val := by
        change (Finset.univ.map τ.toEmbedding).val = _
        simp
      conv_rhs => rw [← Multiset.map_map, hperm]
    have huniv_split : (Finset.univ : Finset (Fin (m + 1))).val =
        0 ::ₘ (Finset.univ : Finset (Fin m)).val.map Fin.succ := by
      have h1 : (Finset.univ : Finset (Fin (m + 1))) = insert 0 (Finset.univ.map (Fin.succEmb m)) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
        exact Fin.cases (Or.inl rfl) (fun k => Or.inr ⟨k, rfl⟩) i
      rw [h1, Finset.insert_val_of_notMem (by simp)]
      rfl
    rw [huniv_split, Multiset.map_cons, Multiset.map_cons, hg'0, Multiset.cons_inj_right,
      Multiset.map_map, Multiset.map_map] at hmap'
    obtain ⟨σ₀, hσ₀⟩ := ih (f ∘ Fin.succ) (g' ∘ Fin.succ) hmap'
    let σ₁ : Equiv.Perm (Fin (m + 1)) :=
      { toFun := Fin.cases 0 (fun k => (σ₀ k).succ)
        invFun := Fin.cases 0 (fun k => (σ₀.symm k).succ)
        left_inv := fun i => Fin.cases rfl (fun k => by simp) i
        right_inv := fun i => Fin.cases rfl (fun k => by simp) i }
    refine ⟨τ.trans σ₁, funext fun i => ?_⟩
    have hg'_eq : ∀ k : Fin (m + 1), g' k = f (σ₁ k) := fun k =>
      Fin.cases hg'0 (fun r => by
        change (g' ∘ Fin.succ) r = f ((σ₀ r).succ)
        rw [hσ₀]; rfl) k
    have hτ2 : τ (τ i) = i := Equiv.swap_apply_self _ _ _
    change g i = f (σ₁ (τ i))
    rw [← hg'_eq (τ i)]
    dsimp [g']; rw [hτ2]

-- Prime sets and S1, S2 decomposition
private noncomputable def primesUpToDeg (K : Type) [Field K] [Fintype K] (x : ℕ) : Finset K[X] :=
  (Finset.Icc 1 x).biUnion fun d => (monicOfDegree K d).filter Irreducible

private noncomputable def S1 {K : Type} [Field K] [Fintype K] (x : ℕ) {R : K[X]}
    (χ : DirichletChar R) : ℂ :=
  ∑ P ∈ primesUpToDeg K x, χ (AdjoinRoot.mk R P) / (Real.sqrt (Fintype.card K) : ℂ) ^ P.natDegree

private noncomputable def S2 {K : Type} [Field K] [Fintype K] (x : ℕ) {R : K[X]}
    (χ : DirichletChar R) : ℂ :=
  ∑ d ∈ Finset.Icc 1 x, ∑ P ∈ (monicOfDegree K d).filter Irreducible,
    ∑ j ∈ Finset.Icc 2 (x / d),
      χ (AdjoinRoot.mk R P) ^ j / ((j : ℂ) * (Real.sqrt (Fintype.card K) : ℂ) ^ (j * d))

private lemma log_norm_PX_eq_re_S1_add_S2 {K : Type} [Field K] [Fintype K] (x : ℕ) {R : K[X]}
    (χ : DirichletChar R) :
    Real.log ‖PX x χ‖ = (S1 x χ + S2 x χ).re := by
  unfold PX
  rw [Complex.norm_exp, Real.log_exp]
  congr 1
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 x : Set ℕ)
      (fun d => (monicOfDegree K d).filter Irreducible) := by
    intro d₁ _ d₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro P h1 h2
    exact hne ((mem_monicOfDegree_props (Finset.mem_filter.mp h1).1).2.symm.trans
      (mem_monicOfDegree_props (Finset.mem_filter.mp h2).1).2)
  unfold S1 primesUpToDeg S2
  rw [Finset.sum_biUnion hdisj, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P hP => ?_
  have hdeg : P.natDegree = d := (mem_monicOfDegree_props (Finset.mem_filter.mp hP).1).2
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hdx : d ≤ x := (Finset.mem_Icc.mp hd).2
  have h1_le : 1 ≤ x / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hsplit : Finset.Icc 1 (x / d) = insert 1 (Finset.Icc 2 (x / d)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), hdeg]
  simp only [pow_one, Nat.cast_one, one_mul]

private lemma sum_inv_q_deg_le {K : Type} [Field K] [Fintype K] (x : ℕ) :
    ∑ P ∈ primesUpToDeg K x, (1 / (Fintype.card K : ℝ) ^ P.natDegree) ≤ (x : ℝ) := by
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 x : Set ℕ)
      (fun d => (monicOfDegree K d).filter Irreducible) := by
    intro d₁ _ d₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro P h1 h2
    exact hne ((mem_monicOfDegree_props (Finset.mem_filter.mp h1).1).2.symm.trans
      (mem_monicOfDegree_props (Finset.mem_filter.mp h2).1).2)
  unfold primesUpToDeg
  rw [Finset.sum_biUnion hdisj]
  calc ∑ d ∈ Finset.Icc 1 x, ∑ P ∈ (monicOfDegree K d).filter Irreducible,
        1 / (Fintype.card K : ℝ) ^ P.natDegree
      ≤ ∑ d ∈ Finset.Icc 1 x, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d _ => ?_
        have hconst : ∑ P ∈ (monicOfDegree K d).filter Irreducible,
            1 / (Fintype.card K : ℝ) ^ P.natDegree =
            (((monicOfDegree K d).filter Irreducible).card : ℝ) * (1 / (Fintype.card K : ℝ) ^ d) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun P hP => by
            rw [(mem_monicOfDegree_props (Finset.mem_filter.mp hP).1).2]
        rw [hconst]
        have hcard : (((monicOfDegree K d).filter Irreducible).card : ℝ) ≤ (Fintype.card K : ℝ) ^ d := by
          exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (monicOfDegree_card_le K d)
        calc (((monicOfDegree K d).filter Irreducible).card : ℝ) * (1 / (Fintype.card K : ℝ) ^ d)
            ≤ (Fintype.card K : ℝ) ^ d * (1 / (Fintype.card K : ℝ) ^ d) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 1 := by field_simp [(by positivity : (0 : ℝ) < (Fintype.card K : ℝ) ^ d).ne']
    _ = (x : ℝ) := by simp

private lemma moment_S1_bound {K : Type} [Field K] [Fintype K] {x m : ℕ} {R : K[X]}
    (hR : R.Monic) (hmx : m * x < R.natDegree) [Fintype (DirichletChar R)] :
    ∑ χ : DirichletChar R, ‖S1 x χ‖ ^ (2 * m) ≤
      (Fintype.card (DirichletChar R) : ℝ) * (m.factorial : ℝ) * (x : ℝ) ^ m := by
  have : Module.Finite K (AdjoinRoot R) := hR.finite_adjoinRoot
  have : Finite (AdjoinRoot R) := Module.finite_of_finite K
  let Pset := primesUpToDeg K x
  let c : Pset → ℝ := fun P => 1 / (Real.sqrt (Fintype.card K)) ^ P.1.natDegree
  have hc_nn : ∀ P : Pset, 0 ≤ c P := fun P => by dsimp [c]; positivity
  have hP_props : ∀ P : Pset, P.1.Monic ∧ Irreducible P.1 ∧ P.1.natDegree ≤ x := fun P => by
    obtain ⟨d, hd, hP⟩ := Finset.mem_biUnion.mp P.2
    have hm := mem_monicOfDegree_props (Finset.mem_filter.mp hP).1
    exact ⟨hm.1, (Finset.mem_filter.mp hP).2, hm.2 ▸ (Finset.mem_Icc.mp hd).2⟩
  -- Express S1 x χ ^ m as sum over f : Fin m → Pset
  have hpow_m : ∀ χ : DirichletChar R,
      (S1 x χ) ^ m =
        ∑ f : Fin m → Pset, (∏ i : Fin m, (c (f i) : ℂ)) *
          χ (AdjoinRoot.mk R (∏ i : Fin m, (f i).1)) := by
    intro χ
    have hS1 : S1 x χ = ∑ P : Pset, (c P : ℂ) * χ (AdjoinRoot.mk R P.1) := by
      unfold S1
      rw [← Finset.sum_attach Pset]
      refine Finset.sum_congr rfl fun P _ => ?_
      dsimp only [c]; push_cast; ring
    rw [hS1, Finset.sum_pow']
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib, map_prod, map_prod]
  -- Complex identity: ∑_χ ‖S1 x χ‖^(2*m) = (∑_χ S1^m * conj(S1^m)).re
  have hnorm_eq : ∀ χ : DirichletChar R,
      (‖S1 x χ‖ ^ (2 * m) : ℝ) = ((S1 x χ) ^ m * starRingEnd ℂ ((S1 x χ) ^ m)).re := by
    intro χ
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul, mul_comm]
  simp_rw [hnorm_eq]
  rw [← Complex.re_sum]
  -- Expand and swap sums
  have hexpand : ∑ χ : DirichletChar R, (S1 x χ) ^ m * starRingEnd ℂ ((S1 x χ) ^ m) =
      ∑ f : Fin m → Pset, ∑ g : Fin m → Pset,
        (((∏ i : Fin m, c (f i)) * (∏ i : Fin m, c (g i)) : ℝ) : ℂ) *
        ∑ χ : DirichletChar R,
          χ (AdjoinRoot.mk R (∏ i : Fin m, (f i).1)) *
          (χ⁻¹ : DirichletChar R) (AdjoinRoot.mk R (∏ i : Fin m, (g i).1)) := by
    have h1 : ∀ χ : DirichletChar R,
        (S1 x χ) ^ m * starRingEnd ℂ ((S1 x χ) ^ m) =
        ∑ f : Fin m → Pset, ∑ g : Fin m → Pset,
          (((∏ i : Fin m, c (f i)) * (∏ i : Fin m, c (g i)) : ℝ) : ℂ) *
          (χ (AdjoinRoot.mk R (∏ i : Fin m, (f i).1)) *
            (χ⁻¹ : DirichletChar R) (AdjoinRoot.mk R (∏ i : Fin m, (g i).1))) := by
      intro χ
      rw [hpow_m χ, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [map_mul]
      have hconj_c : (starRingEnd ℂ) (∏ i : Fin m, (c (g i) : ℂ)) = ((∏ i : Fin m, c (g i) : ℝ) : ℂ) := by
        rw [map_prod]; simp [Complex.conj_ofReal]
      have hcf : ∏ i : Fin m, (c (f i) : ℂ) = ((∏ i : Fin m, c (f i) : ℝ) : ℂ) := by simp
      rw [hconj_c, hcf, mulChar_conj_eq_inv hR χ]; push_cast; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
  rw [hexpand, Complex.re_sum]
  -- Evaluate the inner character sum for each pair (f, g)
  have hinner : ∀ f g : Fin m → Pset,
      ((((∏ i : Fin m, c (f i)) * (∏ i : Fin m, c (g i)) : ℝ) : ℂ) *
        ∑ χ : DirichletChar R,
          χ (AdjoinRoot.mk R (∏ i : Fin m, (f i).1)) *
          (χ⁻¹ : DirichletChar R) (AdjoinRoot.mk R (∏ i : Fin m, (g i).1))).re ≤
      if (∏ i : Fin m, (f i).1) = (∏ i : Fin m, (g i).1) then
        (Fintype.card (DirichletChar R) : ℝ) * ((∏ i : Fin m, c (f i)) * (∏ i : Fin m, c (g i)))
      else 0 := by
    intro f g
    set A : K[X] := ∏ i : Fin m, (f i).1
    set B : K[X] := ∏ i : Fin m, (g i).1
    by_cases hABu : IsUnit (AdjoinRoot.mk R A) ∧ IsUnit (AdjoinRoot.mk R B)
    · obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hABu
      have hsum_eq : ∑ χ : DirichletChar R, χ (AdjoinRoot.mk R A) * (χ⁻¹ : DirichletChar R) (AdjoinRoot.mk R B) =
          ∑ χ : DirichletChar R, χ ((u * v⁻¹ : (AdjoinRoot R)ˣ) : AdjoinRoot R) := by
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [← hu, ← hv, Units.val_mul, map_mul]
        congr 1
        have h1 : (χ⁻¹ : DirichletChar R) (v : AdjoinRoot R) = χ ((v⁻¹ : (AdjoinRoot R)ˣ) : AdjoinRoot R) := by
          have ha : χ (v : AdjoinRoot R) * (χ⁻¹ : DirichletChar R) (v : AdjoinRoot R) = 1 := by
            rw [← MulChar.mul_apply, mul_inv_cancel]; simp [MulChar.one_apply_coe]
          have hb : χ (v : AdjoinRoot R) * χ ((v⁻¹ : (AdjoinRoot R)ˣ) : AdjoinRoot R) = 1 := by
            rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
          exact mul_left_cancel₀ (fun h0 => by rw [h0, zero_mul] at ha; exact zero_ne_one ha) (ha.trans hb.symm)
        exact h1
      rw [hsum_eq, mulChar_sum_eq_ite]
      -- Check: (u * v⁻¹ : AdjoinRoot R) = 1 ↔ A = B (since deg A, deg B < deg R!)
      have hdegA : A.natDegree < R.natDegree := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => (hP_props (f i)).1]
        calc ∑ i : Fin m, (f i).1.natDegree ≤ ∑ _i : Fin m, x := Finset.sum_le_sum fun i _ => (hP_props (f i)).2.2
          _ = m * x := by simp
          _ < R.natDegree := hmx
      have hdegB : B.natDegree < R.natDegree := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => (hP_props (g i)).1]
        calc ∑ i : Fin m, (g i).1.natDegree ≤ ∑ _i : Fin m, x := Finset.sum_le_sum fun i _ => (hP_props (g i)).2.2
          _ = m * x := by simp
          _ < R.natDegree := hmx
      have heq_iff : ((u * v⁻¹ : (AdjoinRoot R)ˣ) : AdjoinRoot R) = 1 ↔ A = B := by
        rw [Units.val_eq_one, mul_inv_eq_one, Units.ext_iff, hu, hv]
        constructor
        · intro heq
          have hdvd : R ∣ A - B := by rw [← AdjoinRoot.mk_eq_zero, map_sub, heq, sub_self]
          by_contra hne
          have hsub_ne : A - B ≠ 0 := sub_ne_zero.mpr hne
          have hle := Polynomial.natDegree_le_of_dvd hdvd hsub_ne
          have hlt : (A - B).natDegree < R.natDegree :=
            (Polynomial.natDegree_sub_le A B).trans_lt (max_lt hdegA hdegB)
          omega
        · intro h; rw [h]
      by_cases h1 : ((u * v⁻¹ : (AdjoinRoot R)ˣ) : AdjoinRoot R) = 1
      · rw [if_pos h1, if_pos (heq_iff.mp h1)]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im]
        ring_nf; exact le_rfl
      · rw [if_neg h1, if_neg (mt heq_iff.mpr h1)]
        simp
    · have hzero : ∑ χ : DirichletChar R, χ (AdjoinRoot.mk R A) * (χ⁻¹ : DirichletChar R) (AdjoinRoot.mk R B) = 0 := by
        refine Finset.sum_eq_zero fun χ _ => ?_
        by_cases hu : IsUnit (AdjoinRoot.mk R A)
        · have hv : ¬ IsUnit (AdjoinRoot.mk R B) := fun hv => hABu ⟨hu, hv⟩
          rw [MulChar.map_nonunit _ hv, mul_zero]
        · rw [MulChar.map_nonunit _ hu, zero_mul]
      rw [hzero, mul_zero, Complex.zero_re]
      split_ifs
      · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Finset.prod_nonneg fun i _ => hc_nn (f i))
          (Finset.prod_nonneg fun i _ => hc_nn (g i)))
      · exact le_rfl
  -- Apply hinner and use unique factorization + permutation count ≤ m!
  have hstep1 : ∑ f : Fin m → Pset, (∑ g : Fin m → Pset,
        (((∏ i : Fin m, c (f i)) * (∏ i : Fin m, c (g i)) : ℝ) : ℂ) *
        ∑ χ : DirichletChar R,
          χ (AdjoinRoot.mk R (∏ i : Fin m, (f i).1)) *
          (χ⁻¹ : DirichletChar R) (AdjoinRoot.mk R (∏ i : Fin m, (g i).1))).re ≤
      ∑ f : Fin m → Pset, ∑ g : Fin m → Pset,
        if (∏ i : Fin m, (f i).1) = (∏ i : Fin m, (g i).1) then
          (Fintype.card (DirichletChar R) : ℝ) * ((∏ i : Fin m, c (f i)) * (∏ i : Fin m, c (g i)))
        else 0 := by
    refine Finset.sum_le_sum fun f _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_le_sum fun g _ => hinner f g
  refine hstep1.trans ?_
  have hper_f : ∀ f : Fin m → Pset,
      (∑ g : Fin m → Pset,
        if (∏ i : Fin m, (f i).1) = (∏ i : Fin m, (g i).1) then
          (Fintype.card (DirichletChar R) : ℝ) * ((∏ i : Fin m, c (f i)) * (∏ i : Fin m, c (g i)))
        else 0) ≤
      (Fintype.card (DirichletChar R) : ℝ) * (m.factorial : ℝ) * ∏ i : Fin m, (c (f i)) ^ 2 := by
    intro f
    let S_f := (Finset.univ : Finset (Fin m → Pset)).filter
      (fun g => (∏ i : Fin m, (f i).1) = (∏ i : Fin m, (g i).1))
    rw [← Finset.sum_filter]
    have hperm_of_mem : ∀ g ∈ S_f, ∃ σ : Equiv.Perm (Fin m), g = f ∘ σ := by
      intro g hg
      have hprod_eq : (∏ i : Fin m, (f i).1) = (∏ i : Fin m, (g i).1) := (Finset.mem_filter.mp hg).2
      have hnf : ∀ h : Fin m → Pset,
          UniqueFactorizationMonoid.normalizedFactors (∏ i : Fin m, (h i).1) =
          (Finset.univ : Finset (Fin m)).val.map (fun i => (h i).1) := by
        intro h
        have h1 : (∏ i : Fin m, (h i).1) = ((Finset.univ : Finset (Fin m)).val.map (fun i => (h i).1)).prod := by
          simp [Finset.prod_eq_multiset_prod]
        rw [h1]
        have h2 := UniqueFactorizationMonoid.normalizedFactors_prod_eq
          ((Finset.univ : Finset (Fin m)).val.map (fun i => (h i).1))
          (fun P hP => by obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hP; exact (hP_props (h i)).2.1)
        rw [h2, Multiset.map_map]
        have hnorm_id : (normalize ∘ fun i : Fin m => (h i).1) = fun i => (h i).1 := by
          funext i
          exact (Polynomial.normalize_eq_self_iff_monic (hP_props (h i)).1.ne_zero).mpr (hP_props (h i)).1
        rw [hnorm_id]
      have hmap_val : (Finset.univ : Finset (Fin m)).val.map (fun i => (f i).1) =
          (Finset.univ : Finset (Fin m)).val.map (fun i => (g i).1) := by
        rw [← hnf f, ← hnf g, hprod_eq]
      have hmap_sub : (Finset.univ : Finset (Fin m)).val.map f =
          (Finset.univ : Finset (Fin m)).val.map g := by
        have h1 : ((Finset.univ : Finset (Fin m)).val.map f).map Subtype.val =
            ((Finset.univ : Finset (Fin m)).val.map g).map Subtype.val := by
          rw [Multiset.map_map, Multiset.map_map]; exact hmap_val
        exact Multiset.map_injective Subtype.val_injective h1
      exact exists_perm_of_multiset_map_eq f g hmap_sub
    have hcard_Sf : S_f.card ≤ m.factorial := by
      have hsub : S_f ⊆ Finset.univ.image (fun σ : Equiv.Perm (Fin m) => f ∘ σ) := by
        intro g hg
        obtain ⟨σ, rfl⟩ := hperm_of_mem g hg
        exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩
      calc S_f.card ≤ (Finset.univ.image (fun σ : Equiv.Perm (Fin m) => f ∘ σ)).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin m))).card := Finset.card_image_le
        _ = m.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hconst : ∀ g ∈ S_f,
        (Fintype.card (DirichletChar R) : ℝ) * ((∏ i : Fin m, c (f i)) * (∏ i : Fin m, c (g i))) =
        (Fintype.card (DirichletChar R) : ℝ) * (∏ i : Fin m, (c (f i)) ^ 2) := by
      intro g hg
      obtain ⟨σ, rfl⟩ := hperm_of_mem g hg
      have hcg : ∏ i : Fin m, c ((f ∘ σ) i) = ∏ i : Fin m, c (f i) :=
        Fintype.prod_equiv σ _ _ fun _ => rfl
      rw [hcg, ← Finset.prod_mul_distrib]
      congr 1; exact Finset.prod_congr rfl fun i _ => (sq _).symm
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcardR : (S_f.card : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast hcard_Sf
    calc (S_f.card : ℝ) * ((Fintype.card (DirichletChar R) : ℝ) * ∏ i : Fin m, (c (f i)) ^ 2)
        ≤ (m.factorial : ℝ) * ((Fintype.card (DirichletChar R) : ℝ) * ∏ i : Fin m, (c (f i)) ^ 2) :=
          mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ = (Fintype.card (DirichletChar R) : ℝ) * (m.factorial : ℝ) * ∏ i : Fin m, (c (f i)) ^ 2 := by ring
  refine (Finset.sum_le_sum fun f _ => hper_f f).trans ?_
  have hpow_c : (∑ P : Pset, (c P) ^ 2) ^ m = ∑ f : Fin m → Pset, ∏ i : Fin m, (c (f i)) ^ 2 := by
    rw [Finset.sum_pow', Fintype.piFinset_univ]
  rw [← Finset.mul_sum, ← hpow_c]
  have hsum_c2 : ∑ P : Pset, (c P) ^ 2 ≤ (x : ℝ) := by
    have heq : ∑ P : Pset, (c P) ^ 2 = ∑ P ∈ Pset, (1 / (Fintype.card K : ℝ) ^ P.natDegree) := by
      rw [← Finset.sum_attach Pset]
      refine Finset.sum_congr rfl fun P _ => ?_
      dsimp only [c]
      rw [div_pow, one_pow, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [heq]
    exact sum_inv_q_deg_le x
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsum_c2 m)
    (by positivity)

-- Section 4: Pointwise bounds on S1, S2 and shell Markov assembly for H1

private lemma char_norm_le_one {K : Type} [Field K] [Fintype K] {R : K[X]} (hR : R.Monic)
    (χ : DirichletChar R) (A : K[X]) : ‖χ (AdjoinRoot.mk R A)‖ ≤ 1 := by
  have : Module.Finite K (AdjoinRoot R) := hR.finite_adjoinRoot
  have : Finite (AdjoinRoot R) := Module.finite_of_finite K
  by_cases h : IsUnit (AdjoinRoot.mk R A)
  · obtain ⟨u, hu⟩ := h
    rw [← hu]
    let n := Nat.card (AdjoinRoot R)ˣ
    have hn : 0 < n := Nat.card_pos
    have hpow : (χ (u : AdjoinRoot R)) ^ n = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one, map_one]
    have hnp : ‖χ (u : AdjoinRoot R)‖ ^ n = 1 := by rw [← norm_pow, hpow, norm_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp hnp).le
  · rw [MulChar.map_nonunit _ h, norm_zero]; exact zero_le_one

private lemma norm_S2_le {K : Type} [Field K] [Fintype K] {R : K[X]} (hR : R.Monic)
    (x : ℕ) (χ : DirichletChar R) : ‖S2 x χ‖ ≤ 2 * (x : ℝ) := by
  have hK2 : (2 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hsq2 : (4 / 3 : ℝ) ≤ Real.sqrt (Fintype.card K : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
  have hr_le : 1 / Real.sqrt (Fintype.card K : ℝ) ≤ 3 / 4 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  unfold S2
  refine (norm_sum_le _ _).trans ?_
  calc ∑ d ∈ Finset.Icc 1 x, ‖∑ P ∈ (monicOfDegree K d).filter Irreducible,
        ∑ j ∈ Finset.Icc 2 (x / d),
          χ (AdjoinRoot.mk R P) ^ j / ((j : ℂ) * (Real.sqrt (Fintype.card K) : ℂ) ^ (j * d))‖
      ≤ ∑ d ∈ Finset.Icc 1 x, (2 : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        refine (norm_sum_le _ _).trans ?_
        have hP_bd : ∀ P ∈ (monicOfDegree K d).filter Irreducible,
            ‖∑ j ∈ Finset.Icc 2 (x / d),
              χ (AdjoinRoot.mk R P) ^ j / ((j : ℂ) * (Real.sqrt (Fintype.card K) : ℂ) ^ (j * d))‖ ≤
            2 / (Fintype.card K : ℝ) ^ d := by
          intro P _
          refine (norm_sum_le _ _).trans ?_
          have hterm : ∀ j ∈ Finset.Icc 2 (x / d),
              ‖χ (AdjoinRoot.mk R P) ^ j / ((j : ℂ) * (Real.sqrt (Fintype.card K) : ℂ) ^ (j * d))‖ ≤
              (1 / (2 * (Fintype.card K : ℝ) ^ d)) * (3 / 4 : ℝ) ^ (j - 2) := by
            intro j hj
            have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
            rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
            have hnum : ‖χ (AdjoinRoot.mk R P)‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) (char_norm_le_one hR χ P)
            have hjR : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
            have hpow_split : (Real.sqrt (Fintype.card K : ℝ)) ^ (j * d) =
                (Fintype.card K : ℝ) ^ d * (Real.sqrt (Fintype.card K : ℝ)) ^ ((j - 2) * d) := by
              have hjd : j * d = 2 * d + (j - 2) * d := by
                have := Nat.add_sub_of_le hj2
                calc j * d = (2 + (j - 2)) * d := by rw [this]
                  _ = 2 * d + (j - 2) * d := by ring
              rw [hjd, pow_add, pow_mul, Real.sq_sqrt (by linarith)]
            have hge43 : (4 / 3 : ℝ) ^ (j - 2) ≤ (Real.sqrt (Fintype.card K : ℝ)) ^ ((j - 2) * d) := by
              calc (4 / 3 : ℝ) ^ (j - 2)
                  ≤ (Real.sqrt (Fintype.card K : ℝ)) ^ (j - 2) := pow_le_pow_left₀ (by norm_num) hsq2 _
                _ ≤ (Real.sqrt (Fintype.card K : ℝ)) ^ ((j - 2) * d) :=
                    pow_le_pow_right₀ (by linarith) (Nat.le_mul_of_pos_right _ (by omega))
            have hden : (2 * (Fintype.card K : ℝ) ^ d) * (4 / 3 : ℝ) ^ (j - 2) ≤
                (j : ℝ) * (Real.sqrt (Fintype.card K : ℝ)) ^ (j * d) := by
              rw [hpow_split]
              calc (2 * (Fintype.card K : ℝ) ^ d) * (4 / 3 : ℝ) ^ (j - 2)
                  ≤ ((j : ℝ) * (Fintype.card K : ℝ) ^ d) * (Real.sqrt (Fintype.card K : ℝ)) ^ ((j - 2) * d) :=
                    mul_le_mul (mul_le_mul_of_nonneg_right hjR (by positivity)) hge43 (by positivity) (by positivity)
                _ = (j : ℝ) * ((Fintype.card K : ℝ) ^ d * (Real.sqrt (Fintype.card K : ℝ)) ^ ((j - 2) * d)) := by ring
            calc ‖χ (AdjoinRoot.mk R P)‖ ^ j / ((j : ℝ) * (Real.sqrt (Fintype.card K : ℝ)) ^ (j * d))
                ≤ 1 / ((2 * (Fintype.card K : ℝ) ^ d) * (4 / 3 : ℝ) ^ (j - 2)) :=
                  div_le_div₀ zero_le_one hnum (by positivity) hden
              _ = (1 / (2 * (Fintype.card K : ℝ) ^ d)) * (3 / 4 : ℝ) ^ (j - 2) := by
                  rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, inv_pow]; ring
          refine (Finset.sum_le_sum hterm).trans ?_
          rw [← Finset.mul_sum]
          have hgeom : ∑ j ∈ Finset.Icc 2 (x / d), (3 / 4 : ℝ) ^ (j - 2) ≤ 4 := by
            have hbi : ∑ j ∈ Finset.Icc 2 (x / d), (3 / 4 : ℝ) ^ (j - 2) =
                ∑ m ∈ Finset.range (x / d + 1 - 2), (3 / 4 : ℝ) ^ m := by
              refine Finset.sum_bij (fun j _ => j - 2) (fun j hj => ?_) (fun a ha b hb h => by
                have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega)
                (fun m hm => ⟨m + 2, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩, by omega⟩)
                (fun _ _ => rfl)
              exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega)
            rw [hbi, geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
            rw [show ((3 / 4 : ℝ) ^ (x / d + 1 - 2) - 1) / (3 / 4 - 1) =
              4 * (1 - (3 / 4 : ℝ) ^ (x / d + 1 - 2)) by ring]
            have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (x / d + 1 - 2) := by positivity
            linarith
          calc (1 / (2 * (Fintype.card K : ℝ) ^ d)) * ∑ j ∈ Finset.Icc 2 (x / d), (3 / 4 : ℝ) ^ (j - 2)
              ≤ (1 / (2 * (Fintype.card K : ℝ) ^ d)) * 4 := mul_le_mul_of_nonneg_left hgeom (by positivity)
            _ = 2 / (Fintype.card K : ℝ) ^ d := by ring
        refine (Finset.sum_le_sum hP_bd).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (((monicOfDegree K d).filter Irreducible).card : ℝ) ≤ (Fintype.card K : ℝ) ^ d := by
          exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (monicOfDegree_card_le K d)
        calc (((monicOfDegree K d).filter Irreducible).card : ℝ) * (2 / (Fintype.card K : ℝ) ^ d)
            ≤ (Fintype.card K : ℝ) ^ d * (2 / (Fintype.card K : ℝ) ^ d) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 2 := by field_simp [(by positivity : (0 : ℝ) < (Fintype.card K : ℝ) ^ d).ne']
    _ = 2 * (x : ℝ) := by simp; ring

private lemma norm_S1_le {K : Type} [Field K] [Fintype K] {R : K[X]} (hR : R.Monic)
    {x : ℕ} (hqx : (Fintype.card K : ℝ) ^ x ≤ (R.natDegree : ℝ)) (χ : DirichletChar R) :
    ‖S1 x χ‖ ≤ 4 * Real.sqrt (R.natDegree : ℝ) := by
  have hK2 : (2 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hsq2 : (4 / 3 : ℝ) ≤ Real.sqrt (Fintype.card K : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 x : Set ℕ)
      (fun d => (monicOfDegree K d).filter Irreducible) := by
    intro d₁ _ d₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro P h1 h2
    exact hne ((mem_monicOfDegree_props (Finset.mem_filter.mp h1).1).2.symm.trans
      (mem_monicOfDegree_props (Finset.mem_filter.mp h2).1).2)
  unfold S1 primesUpToDeg
  rw [Finset.sum_biUnion hdisj]
  refine (norm_sum_le _ _).trans ?_
  have hd_bd : ∀ d ∈ Finset.Icc 1 x,
      ‖∑ P ∈ (monicOfDegree K d).filter Irreducible,
        χ (AdjoinRoot.mk R P) / (Real.sqrt (Fintype.card K) : ℂ) ^ P.natDegree‖ ≤
      (Real.sqrt (Fintype.card K : ℝ)) ^ d := by
    intro d _
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ P ∈ (monicOfDegree K d).filter Irreducible,
        ‖χ (AdjoinRoot.mk R P) / (Real.sqrt (Fintype.card K) : ℂ) ^ P.natDegree‖ ≤
        1 / (Real.sqrt (Fintype.card K : ℝ)) ^ d := by
      intro P hP
      have hdeg := (mem_monicOfDegree_props (Finset.mem_filter.mp hP).1).2
      rw [hdeg, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_div_of_nonneg_right (char_norm_le_one hR χ P) (by positivity)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (((monicOfDegree K d).filter Irreducible).card : ℝ) ≤ (Fintype.card K : ℝ) ^ d := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (monicOfDegree_card_le K d)
    calc (((monicOfDegree K d).filter Irreducible).card : ℝ) * (1 / (Real.sqrt (Fintype.card K : ℝ)) ^ d)
        ≤ (Fintype.card K : ℝ) ^ d * (1 / (Real.sqrt (Fintype.card K : ℝ)) ^ d) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (Real.sqrt (Fintype.card K : ℝ)) ^ d := by
          have hsq : (Fintype.card K : ℝ) ^ d = (Real.sqrt (Fintype.card K : ℝ)) ^ d * (Real.sqrt (Fintype.card K : ℝ)) ^ d := by
            rw [← mul_pow, Real.mul_self_sqrt (by linarith)]
          rw [hsq]; field_simp [(by positivity : (0 : ℝ) < (Real.sqrt (Fintype.card K : ℝ)) ^ d).ne']
  refine (Finset.sum_le_sum hd_bd).trans ?_
  have hgeom : ∑ d ∈ Finset.Icc 1 x, (Real.sqrt (Fintype.card K : ℝ)) ^ d ≤
      4 * (Real.sqrt (Fintype.card K : ℝ)) ^ x := by
    set r := Real.sqrt (Fintype.card K : ℝ)
    have hr1 : 1 < r := by linarith
    have hsub : Finset.Icc 1 x ⊆ Finset.range (x + 1) := by
      intro d hd; rw [Finset.mem_range]; have := (Finset.mem_Icc.mp hd).2; omega
    calc ∑ d ∈ Finset.Icc 1 x, r ^ d
        ≤ ∑ d ∈ Finset.range (x + 1), r ^ d := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (r ^ (x + 1) - 1) / (r - 1) := geom_sum_eq hr1.ne' (x + 1)
      _ ≤ r ^ (x + 1) / (r - 1) := div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ = (r / (r - 1)) * r ^ x := by rw [pow_succ]; ring
      _ ≤ 4 * r ^ x := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_iff₀ (by linarith)]; linarith
  refine hgeom.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hsq : Real.sqrt (Fintype.card K : ℝ) ^ x = Real.sqrt ((Fintype.card K : ℝ) ^ x) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
  rw [hsq]
  exact Real.sqrt_le_sqrt hqx

private lemma nat_pow_two_ge_choose_three (x : ℕ) :
    Nat.choose x 3 ≤ 2 ^ x := by
  by_cases hx : 3 ≤ x
  · have hmem : 3 ∈ Finset.range (x + 1) := Finset.mem_range.mpr (by omega)
    calc Nat.choose x 3 ≤ ∑ i ∈ Finset.range (x + 1), Nat.choose x i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      _ = 2 ^ x := Nat.sum_range_choose x
  · have : Nat.choose x 3 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [this]; exact Nat.zero_le _

private lemma two_mul_choose_two (x : ℕ) : 2 * Nat.choose x 2 = x * (x - 1) := by
  induction x with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    cases n with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring

private lemma six_mul_choose_three (x : ℕ) : 6 * Nat.choose x 3 = x * (x - 1) * (x - 2) := by
  induction x with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, mul_add, ih, show 6 * Nat.choose n 2 = 3 * (2 * Nat.choose n 2) by ring,
      two_mul_choose_two]
    cases n with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp
      | succ j =>
        simp only [show j + 1 + 1 + 1 - 1 = j + 2 by omega,
          show j + 1 + 1 + 1 - 2 = j + 1 by omega,
          show j + 1 + 1 - 1 = j + 1 by omega,
          show j + 1 + 1 - 2 = j by omega]
        ring

private lemma shell_bound_aux {K : Type} [Field K] [Fintype K] {x α L n : ℕ} {R : K[X]}
    [Fintype (DirichletChar R)]
    (hR : R.Monic) (hα8 : 8 ≤ α) (hx_ge_N : 2000 * α ^ 2 + 100 ≤ x)
    (h2x_le : 2 ^ x ≤ R.natDegree) (hx_le_L : x ≤ L) (hRdeg_ge : 1000 ≤ R.natDegree)
    (hn_ge_B2 : (L : ℝ) ^ 2 / (8 * (α : ℝ)) ≤ (n : ℝ))
    (hn_ge2 : 2 ≤ n) (hn_ub : (n : ℝ) ≤ 5 * Real.sqrt (R.natDegree : ℝ))
    (sh : Finset {χ : DirichletChar R // IsPrimitive χ})
    (hsh_bounds : ∀ χ ∈ sh, (n : ℝ) ≤ ‖S1 x χ.1‖ ∧ ‖S1 x χ.1‖ < (n : ℝ) + 1) :
    ∑ χ ∈ sh, Real.exp ((α : ℝ) * ‖S1 x χ.1‖) ≤
      (Fintype.card (DirichletChar R) : ℝ) * (1 / 2 : ℝ) ^ n := by
  let m : ℕ := 2 * α * n
  have hL_ge : 2000 * α ^ 2 + 100 ≤ L := hx_ge_N.trans hx_le_L
  -- Verify m * x < R.natDegree using 2^x ≥ choose x 3
  have hmx : m * x < R.natDegree := by
    have hch3 : Nat.choose x 3 ≤ R.natDegree := (nat_pow_two_ge_choose_three x).trans h2x_le
    have hch3_mul : x * (x - 1) * (x - 2) ≤ 6 * R.natDegree := by
      rw [← six_mul_choose_three]; omega
    have hx100 : 100 ≤ x := by omega
    have hx_cub : x ^ 3 ≤ 12 * R.natDegree := by
      have h1 : x ^ 3 ≤ 2 * (x * (x - 1) * (x - 2)) := by
        have h1Z : ((x : ℤ) ^ 3) ≤ 2 * ((x : ℤ) * ((x : ℤ) - 1) * ((x : ℤ) - 2)) := by
          have hxZ : (100 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hx100
          nlinarith [sq_nonneg ((x : ℤ) - 10)]
        exact_mod_cast (by
          push_cast
          rw [Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_sub (by omega : 2 ≤ x)]
          push_cast
          linarith : ((x ^ 3 : ℕ) : ℤ) ≤ ((2 * (x * (x - 1) * (x - 2)) : ℕ) : ℤ))
      omega
    have hmxR : ((m * x : ℕ) : ℝ) < (R.natDegree : ℝ) := by
      have h1 : ((m * x : ℕ) : ℝ) ≤ 10 * (α : ℝ) * (x : ℝ) * Real.sqrt (R.natDegree : ℝ) := by
        dsimp only [m]; push_cast
        have := mul_le_mul_of_nonneg_left hn_ub (by positivity : (0 : ℝ) ≤ 2 * (α : ℝ) * (x : ℝ))
        linarith
      have hsq : 10 * (α : ℝ) * (x : ℝ) < Real.sqrt (R.natDegree : ℝ) := by
        rw [Real.lt_sqrt (by positivity)]
        have hx_ge : (2000 * (α : ℝ) ^ 2) ≤ (x : ℝ) := by exact_mod_cast (by omega : 2000 * α ^ 2 ≤ x)
        have hcubR : (x : ℝ) ^ 3 ≤ 12 * (R.natDegree : ℝ) := by exact_mod_cast hx_cub
        have hx2 : 2000 * (α : ℝ) ^ 2 * (x : ℝ) ^ 2 ≤ (x : ℝ) ^ 3 := by
          have := mul_le_mul_of_nonneg_right hx_ge (sq_nonneg (x : ℝ))
          linarith
        have hαx_pos : (0 : ℝ) < (α : ℝ) ^ 2 * (x : ℝ) ^ 2 := by
          have : (0 : ℝ) < (α : ℝ) := by exact_mod_cast (by omega : 0 < α)
          have : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
          positivity
        linarith
      have hRpos : (0 : ℝ) < (R.natDegree : ℝ) := by exact_mod_cast (by omega : 0 < R.natDegree)
      have h2 := mul_lt_mul_of_pos_right hsq (Real.sqrt_pos.mpr hRpos)
      rw [Real.mul_self_sqrt hRpos.le] at h2
      linarith
    exact_mod_cast hmxR
  -- Apply Markov with moment 2 * m
  have hmarkov : (sh.card : ℝ) * (n : ℝ) ^ (2 * m) ≤
      (Fintype.card (DirichletChar R) : ℝ) * (m.factorial : ℝ) * (x : ℝ) ^ m := by
    calc (sh.card : ℝ) * (n : ℝ) ^ (2 * m)
        = ∑ _χ ∈ sh, (n : ℝ) ^ (2 * m) := by simp
      _ ≤ ∑ χ ∈ sh, ‖S1 x χ.1‖ ^ (2 * m) := Finset.sum_le_sum fun χ hχ =>
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hsh_bounds χ hχ).1 _
      _ ≤ ∑ χ : DirichletChar R, ‖S1 x χ‖ ^ (2 * m) := by
          have himg : ∑ χ ∈ sh, ‖S1 x χ.1‖ ^ (2 * m) =
              ∑ χ ∈ sh.image Subtype.val, ‖S1 x χ‖ ^ (2 * m) :=
            (Finset.sum_image (f := fun χ : DirichletChar R => ‖S1 x χ‖ ^ (2 * m))
              fun _ _ _ _ h => Subtype.ext h).symm
          rw [himg]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
      _ ≤ (Fintype.card (DirichletChar R) : ℝ) * (m.factorial : ℝ) * (x : ℝ) ^ m :=
          moment_S1_bound hR hmx
  -- Bound (m * x) / n^2 ≤ exp(-2)
  have hratio : ((m : ℝ) * (x : ℝ)) / (n : ℝ) ^ 2 ≤ Real.exp (-2) := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hαpos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast (by omega : 0 < α)
    have h1 : ((m : ℝ) * (x : ℝ)) / (n : ℝ) ^ 2 = (2 * (α : ℝ) * (x : ℝ)) / (n : ℝ) := by
      dsimp only [m]; push_cast; field_simp [hnpos.ne']
    rw [h1]
    have h2 : (2 * (α : ℝ) * (x : ℝ)) / (n : ℝ) ≤ (2 * (α : ℝ) * (L : ℝ)) / ((L : ℝ) ^ 2 / (8 * (α : ℝ))) := by
      refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by exact_mod_cast hx_le_L) (by positivity))
        (by positivity) hn_ge_B2
    have h3 : (2 * (α : ℝ) * (L : ℝ)) / ((L : ℝ) ^ 2 / (8 * (α : ℝ))) = 16 * (α : ℝ) ^ 2 / (L : ℝ) := by
      field_simp [hLpos.ne', hαpos.ne']; ring
    have h4 : 16 * (α : ℝ) ^ 2 / (L : ℝ) ≤ 1 / 10 := by
      rw [div_le_iff₀ hLpos]
      have : (2000 * α ^ 2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 2000 * α ^ 2 ≤ L)
      linarith
    have h5 : (1 / 10 : ℝ) ≤ Real.exp (-2) := by
      rw [Real.exp_neg]
      have he1 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
      have he2 : Real.exp 2 < 10 := by
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        nlinarith [Real.exp_pos 1]
      rw [show (1 / 10 : ℝ) = (10 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (Real.exp_pos 2) he2.le
    linarith
  have hcard_sh : (sh.card : ℝ) ≤ (Fintype.card (DirichletChar R) : ℝ) * Real.exp (-2 * (m : ℝ)) := by
    have hnpos : (0 : ℝ) < (n : ℝ) ^ (2 * m) := pow_pos (by exact_mod_cast (by omega : 0 < n)) _
    have hfac : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
    have hdiv := (le_div_iff₀ hnpos).mpr hmarkov
    refine hdiv.trans ?_
    have hrew : (Fintype.card (DirichletChar R) : ℝ) * (m.factorial : ℝ) * (x : ℝ) ^ m / (n : ℝ) ^ (2 * m) ≤
        (Fintype.card (DirichletChar R) : ℝ) * (((m : ℝ) * (x : ℝ)) / (n : ℝ) ^ 2) ^ m := by
      rw [div_pow, mul_pow, ← pow_mul, mul_comm 2 m]
      have h1 : (Fintype.card (DirichletChar R) : ℝ) * (m.factorial : ℝ) * (x : ℝ) ^ m / (n : ℝ) ^ (m * 2) ≤
          (Fintype.card (DirichletChar R) : ℝ) * (m : ℝ) ^ m * (x : ℝ) ^ m / (n : ℝ) ^ (m * 2) := by
        gcongr
      exact h1.trans (le_of_eq (by ring))
    refine hrew.trans ?_
    have hpow_le : (((m : ℝ) * (x : ℝ)) / (n : ℝ) ^ 2) ^ m ≤ Real.exp (-2 * (m : ℝ)) := by
      calc (((m : ℝ) * (x : ℝ)) / (n : ℝ) ^ 2) ^ m
          ≤ (Real.exp (-2)) ^ m := pow_le_pow_left₀ (by positivity) hratio m
        _ = Real.exp (-2 * (m : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    exact mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
  have hterm_sh : ∀ χ ∈ sh, Real.exp ((α : ℝ) * ‖S1 x χ.1‖) ≤ Real.exp ((α : ℝ) * ((n : ℝ) + 1)) :=
    fun χ hχ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsh_bounds χ hχ).2.le (by positivity))
  calc ∑ χ ∈ sh, Real.exp ((α : ℝ) * ‖S1 x χ.1‖)
      ≤ ∑ _χ ∈ sh, Real.exp ((α : ℝ) * ((n : ℝ) + 1)) := Finset.sum_le_sum hterm_sh
    _ = (sh.card : ℝ) * Real.exp ((α : ℝ) * ((n : ℝ) + 1)) := by simp
    _ ≤ ((Fintype.card (DirichletChar R) : ℝ) * Real.exp (-2 * (m : ℝ))) *
          Real.exp ((α : ℝ) * ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hcard_sh (Real.exp_pos _).le
    _ = (Fintype.card (DirichletChar R) : ℝ) * Real.exp ((α : ℝ) * ((n : ℝ) + 1) - 2 * (m : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (Fintype.card (DirichletChar R) : ℝ) * (1 / 2 : ℝ) ^ n := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hexp_half : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
          exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
        have hpow_half : Real.exp (-(n : ℝ)) ≤ (1 / 2 : ℝ) ^ n := by
          calc Real.exp (-(n : ℝ)) = (Real.exp (-1)) ^ n := by rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le hexp_half n
        refine (Real.exp_le_exp.mpr ?_).trans hpow_half
        dsimp only [m]; push_cast
        have hα8R : (8 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα8
        have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
        nlinarith

private lemma H1_proof : OMA.R_arxiv_2107_02037_c2_R1.H1 := by
  intro K _ _ k hk
  let α : ℕ := 8 * k
  have hα8 : 8 ≤ α := by dsimp [α]; omega
  -- Explicit cutoff N depending only on k
  let N : ℕ := 2000 * α ^ 2 + 100
  refine ⟨N, fun x R hR hx hqx hphi => ?_⟩
  have : Module.Finite K (AdjoinRoot R) := hR.finite_adjoinRoot
  have : Finite (AdjoinRoot R) := Module.finite_of_finite K
  have : Finite (DirichletChar R) := MulChar.finite
  let _ : Fintype (DirichletChar R) := Fintype.ofFinite _
  let I := {χ : DirichletChar R // IsPrimitive χ}
  let _ : Fintype I := Fintype.ofFinite _
  let L : ℕ := Nat.log 2 R.natDegree
  have hK2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have h2x_le : 2 ^ x ≤ R.natDegree := by
    have hq_nat : (Fintype.card K) ^ x ≤ R.natDegree := by exact_mod_cast hqx
    exact (Nat.pow_le_pow_left hK2 x).trans hq_nat
  have hx_le_L : x ≤ L := Nat.le_log_of_pow_le (by decide) h2x_le
  have hL_ge : N ≤ L := hx.trans hx_le_L
  have hL_ge_2000 : 2000 * α ^ 2 + 100 ≤ L := hL_ge
  have hRdeg_ge : 1000 ≤ R.natDegree := by
    have : 2 ^ 10 ≤ 2 ^ x := Nat.pow_le_pow_right (by decide) (by omega)
    have : 1024 ≤ 2 ^ x := by norm_num at this; exact this
    omega
  -- Rewrite finsum as Finset.sum over I
  dsimp only
  rw [finsum_eq_sum_of_fintype]
  have hcardI : ((Finset.univ : Finset I).card : ℝ) = (phiStar R : ℝ) := by
    unfold phiStar; rw [Finset.card_univ, Nat.card_eq_fintype_card]
  -- Pointwise bound: exp(4 * |t χ|) ≤ exp(2 * α * L) * exp(α * ‖S1 x χ.1‖)
  have hpt : ∀ χ : I,
      Real.exp (4 * |((2 * k : ℕ) : ℝ) * Real.log ‖PX x χ.1‖|) ≤
        Real.exp (2 * (α : ℝ) * (L : ℝ)) * Real.exp ((α : ℝ) * ‖S1 x χ.1‖) := by
    intro χ
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [log_norm_PX_eq_re_S1_add_S2, abs_mul, Nat.abs_cast]
    have hre : |(S1 x χ.1 + S2 x χ.1).re| ≤ ‖S1 x χ.1‖ + ‖S2 x χ.1‖ :=
      (Complex.abs_re_le_norm _).trans (norm_add_le _ _)
    have hS2 : ‖S2 x χ.1‖ ≤ 2 * (L : ℝ) :=
      (norm_S2_le hR x χ.1).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hx_le_L) (by norm_num))
    have hα_eq : 4 * ((2 * k : ℕ) : ℝ) = (α : ℝ) := by dsimp [α]; push_cast; ring
    have hα_nn : (0 : ℝ) ≤ (α : ℝ) := by positivity
    rw [← mul_assoc, hα_eq]
    nlinarith
  have hpull : ∑ χ : I, Real.exp (4 * |((2 * k : ℕ) : ℝ) * Real.log ‖PX x χ.1‖|) ≤
      Real.exp (2 * (α : ℝ) * (L : ℝ)) * ∑ χ : I, Real.exp ((α : ℝ) * ‖S1 x χ.1‖) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun χ _ => hpt χ
  -- Split ∑_{χ : I} exp(α * ‖S1 x χ.1‖) at threshold B := L^2 / (4 * α)
  let B : ℝ := (L : ℝ) ^ 2 / (4 * (α : ℝ))
  let I_lo := (Finset.univ : Finset I).filter (fun χ => ‖S1 x χ.1‖ ≤ B)
  let I_hi := (Finset.univ : Finset I).filter (fun χ => B < ‖S1 x χ.1‖)
  have hI_split : ∑ χ : I, Real.exp ((α : ℝ) * ‖S1 x χ.1‖) =
      (∑ χ ∈ I_lo, Real.exp ((α : ℝ) * ‖S1 x χ.1‖)) +
      (∑ χ ∈ I_hi, Real.exp ((α : ℝ) * ‖S1 x χ.1‖)) := by
    have hpart : (Finset.univ : Finset I) = I_lo ∪ I_hi := by
      ext χ; simp only [I_lo, I_hi, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact le_or_gt _ _
    have hdisj : Disjoint I_lo I_hi := by
      rw [Finset.disjoint_left]; intro χ h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; linarith
    conv_lhs => rw [hpart, Finset.sum_union hdisj]
  -- Bound low part: ≤ exp(L^2 / 4) * phiStar R
  have hlo_bd : ∑ χ ∈ I_lo, Real.exp ((α : ℝ) * ‖S1 x χ.1‖) ≤
      Real.exp ((L : ℝ) ^ 2 / 4) * (phiStar R : ℝ) := by
    have hterm : ∀ χ ∈ I_lo, Real.exp ((α : ℝ) * ‖S1 x χ.1‖) ≤ Real.exp ((L : ℝ) ^ 2 / 4) := by
      intro χ hχ
      refine Real.exp_le_exp.mpr ?_
      have hle : ‖S1 x χ.1‖ ≤ B := (Finset.mem_filter.mp hχ).2
      have h1 := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ (α : ℝ))
      have heq : (α : ℝ) * B = (L : ℝ) ^ 2 / 4 := by
        dsimp only [B]; field_simp [(by exact_mod_cast (by omega : 0 < α) : (0 : ℝ) < α).ne']
      linarith
    calc ∑ χ ∈ I_lo, Real.exp ((α : ℝ) * ‖S1 x χ.1‖)
        ≤ ∑ _χ ∈ I_lo, Real.exp ((L : ℝ) ^ 2 / 4) := Finset.sum_le_sum hterm
      _ = (I_lo.card : ℝ) * Real.exp ((L : ℝ) ^ 2 / 4) := by simp
      _ ≤ ((Finset.univ : Finset I).card : ℝ) * Real.exp ((L : ℝ) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
      _ = Real.exp ((L : ℝ) ^ 2 / 4) * (phiStar R : ℝ) := by rw [hcardI]; ring
  -- Bound high part via unit shells [n, n+1) and 2m-th moment Markov
  have hhi_bd : ∑ χ ∈ I_hi, Real.exp ((α : ℝ) * ‖S1 x χ.1‖) ≤
      (Fintype.card (DirichletChar R) : ℝ) := by
    have hB_ge : 4 ≤ B := by
      dsimp only [B]
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < 4 * α) : (0 : ℝ) < 4 * α)]
      have hL1 : (2000 * α ^ 2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 2000 * α ^ 2 ≤ L)
      have hα1 : (8 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα8
      have hLa : 16 * (α : ℝ) ≤ (L : ℝ) := by nlinarith
      nlinarith
    let n0 : ℕ := Nat.floor B
    let n1 : ℕ := Nat.ceil (4 * Real.sqrt (R.natDegree : ℝ)) + 1
    let shell : ℕ → Finset I := fun n =>
      I_hi.filter (fun χ => (n : ℝ) ≤ ‖S1 x χ.1‖ ∧ ‖S1 x χ.1‖ < (n : ℝ) + 1)
    have hcov : I_hi ⊆ (Finset.Icc n0 n1).biUnion shell := by
      intro χ hχ
      let n := Nat.floor ‖S1 x χ.1‖
      have hB_lt : B < ‖S1 x χ.1‖ := (Finset.mem_filter.mp hχ).2
      have hS1_ub := norm_S1_le hR hqx χ.1
      refine Finset.mem_biUnion.mpr ⟨n, Finset.mem_Icc.mpr ⟨Nat.floor_mono hB_lt.le, ?_⟩,
        Finset.mem_filter.mpr ⟨hχ, Nat.floor_le (norm_nonneg _), Nat.lt_floor_add_one _⟩⟩
      have h1 : n ≤ Nat.ceil (4 * Real.sqrt (R.natDegree : ℝ)) := by
        have hfl : (n : ℝ) ≤ 4 * Real.sqrt (R.natDegree : ℝ) := (Nat.floor_le (norm_nonneg _)).trans hS1_ub
        exact_mod_cast hfl.trans (Nat.le_ceil _)
      omega
    have hdisj_sh : Set.PairwiseDisjoint (Finset.Icc n0 n1 : Set ℕ) shell := by
      intro n₁ _ n₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro χ h1 h2
      obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp h2).2
      have hlt1 : n₁ < n₂ + 1 := by exact_mod_cast (show (n₁ : ℝ) < (n₂ : ℝ) + 1 by linarith)
      have hlt2 : n₂ < n₁ + 1 := by exact_mod_cast (show (n₂ : ℝ) < (n₁ : ℝ) + 1 by linarith)
      omega
    have hshell_bd : ∀ n ∈ Finset.Icc n0 n1,
        ∑ χ ∈ shell n, Real.exp ((α : ℝ) * ‖S1 x χ.1‖) ≤
          (Fintype.card (DirichletChar R) : ℝ) * (1 / 2 : ℝ) ^ n := by
      intro n hn
      have hn_lo : n0 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_hi : n ≤ n1 := (Finset.mem_Icc.mp hn).2
      have hn_ge_B2 : B / 2 ≤ (n : ℝ) := by
        have h1 : B - 1 ≤ (n0 : ℝ) := (Nat.sub_one_lt_floor B).le
        have h2 : (n0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lo
        linarith
      have hn_ge2 : 2 ≤ n := by
        have : (2 : ℝ) ≤ (n : ℝ) := by linarith
        exact_mod_cast this
      have hn_ub : (n : ℝ) ≤ 5 * Real.sqrt (R.natDegree : ℝ) := by
        have h1 : (n : ℝ) ≤ (n1 : ℝ) := by exact_mod_cast hn_hi
        have h2 : (n1 : ℝ) ≤ 4 * Real.sqrt (R.natDegree : ℝ) + 2 := by
          dsimp only [n1]; push_cast; linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * Real.sqrt (R.natDegree : ℝ))]
        have h3 : (2 : ℝ) ≤ Real.sqrt (R.natDegree : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast (by omega : 4 ≤ R.natDegree)
        linarith
      have hB2_eq : (L : ℝ) ^ 2 / (8 * (α : ℝ)) = B / 2 := by dsimp only [B]; ring
      exact shell_bound_aux hR hα8 hx h2x_le hx_le_L hRdeg_ge (hB2_eq ▸ hn_ge_B2) hn_ge2 hn_ub
        (shell n) fun χ hχ => (Finset.mem_filter.mp hχ).2
    calc ∑ χ ∈ I_hi, Real.exp ((α : ℝ) * ‖S1 x χ.1‖)
        ≤ ∑ χ ∈ (Finset.Icc n0 n1).biUnion shell, Real.exp ((α : ℝ) * ‖S1 x χ.1‖) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => (Real.exp_pos _).le
      _ = ∑ n ∈ Finset.Icc n0 n1, ∑ χ ∈ shell n, Real.exp ((α : ℝ) * ‖S1 x χ.1‖) :=
          Finset.sum_biUnion hdisj_sh
      _ ≤ ∑ n ∈ Finset.Icc n0 n1, (Fintype.card (DirichletChar R) : ℝ) * (1 / 2 : ℝ) ^ n :=
          Finset.sum_le_sum hshell_bd
      _ = (Fintype.card (DirichletChar R) : ℝ) * ∑ n ∈ Finset.Icc n0 n1, (1 / 2 : ℝ) ^ n := by
          rw [← Finset.mul_sum]
      _ ≤ (Fintype.card (DirichletChar R) : ℝ) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hn0_ge1 : 1 ≤ n0 := Nat.le_floor (by push_cast; linarith)
          have hsub : Finset.Icc n0 n1 ⊆ Finset.Icc 1 n1 := fun n hn =>
            Finset.mem_Icc.mpr ⟨hn0_ge1.trans (Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2⟩
          calc ∑ n ∈ Finset.Icc n0 n1, (1 / 2 : ℝ) ^ n
              ≤ ∑ n ∈ Finset.Icc 1 n1, (1 / 2 : ℝ) ^ n :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            _ = (1 / 2 : ℝ) * ∑ j ∈ Finset.range n1, (1 / 2 : ℝ) ^ j := by
                have hbi : ∑ j ∈ Finset.range n1, (1 / 2 : ℝ) ^ (j + 1) =
                    ∑ n ∈ Finset.Icc 1 n1, (1 / 2 : ℝ) ^ n :=
                  Finset.sum_bij (fun j _ => j + 1) (fun j hj => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
                    (fun _ _ _ _ h => by omega)
                    (fun n hn => ⟨n - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega),
                      by have := Finset.mem_Icc.mp hn; omega⟩)
                    (fun _ _ => rfl)
                rw [← hbi, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by rw [pow_succ']
            _ ≤ 1 := by
                rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
                have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n1 := by positivity
                have hval : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ n1 - 1) / (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ n1 := by ring
                linarith
      _ = (Fintype.card (DirichletChar R) : ℝ) := mul_one _
  -- Combine low and high bounds with card_dirichletChar_le_exp_mul_phiStar!
  have hcard_ratio : (Fintype.card (DirichletChar R) : ℝ) ≤
      Real.exp (3 * (L : ℝ) + 3) * (phiStar R : ℝ) := by
    rw [← Nat.card_eq_fintype_card]
    exact card_dirichletChar_le_exp_mul_phiStar hR hphi
  refine hpull.trans ?_
  rw [hI_split]
  have hsum_both : (∑ χ ∈ I_lo, Real.exp ((α : ℝ) * ‖S1 x χ.1‖)) +
      (∑ χ ∈ I_hi, Real.exp ((α : ℝ) * ‖S1 x χ.1‖)) ≤
      (Real.exp ((L : ℝ) ^ 2 / 4) + Real.exp (3 * (L : ℝ) + 3)) * (phiStar R : ℝ) := by
    linarith [hlo_bd, hhi_bd.trans hcard_ratio]
  refine (mul_le_mul_of_nonneg_left hsum_both (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  -- Final comparison: exp(2*α*L) * (exp(L^2/4) + exp(3*L + 3)) ≤ 2^(L^2 + 1)
  have h3L_le : 3 * (L : ℝ) + 3 ≤ (L : ℝ) ^ 2 / 4 := by
    have hL100 : (100 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 100 ≤ L)
    nlinarith
  have htwo_exp : Real.exp ((L : ℝ) ^ 2 / 4) + Real.exp (3 * (L : ℝ) + 3) ≤
      2 * Real.exp ((L : ℝ) ^ 2 / 4) := by
    linarith [Real.exp_le_exp.mpr h3L_le]
  calc Real.exp (2 * (α : ℝ) * (L : ℝ)) * (Real.exp ((L : ℝ) ^ 2 / 4) + Real.exp (3 * (L : ℝ) + 3))
      ≤ Real.exp (2 * (α : ℝ) * (L : ℝ)) * (2 * Real.exp ((L : ℝ) ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left htwo_exp (Real.exp_pos _).le
    _ = 2 * Real.exp (2 * (α : ℝ) * (L : ℝ) + (L : ℝ) ^ 2 / 4) := by rw [Real.exp_add]; ring
    _ ≤ 2 * (2 : ℝ) ^ (L ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have h2_eq : (2 : ℝ) ^ (L ^ 2) = Real.exp ((L ^ 2 : ℕ) * Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        rw [h2_eq, Real.exp_le_exp]
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
            have h2 := Real.exp_one_lt_d9
            have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
              rw [← Real.exp_nat_mul]; norm_num
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
          have h := Real.log_le_log (Real.exp_pos _) hexp
          rwa [Real.log_exp] at h
        have hL_big : 8 * (α : ℝ) ≤ (L : ℝ) := by
          have h1 : 8 * α ≤ L := by
            have : α ≤ α ^ 2 := Nat.le_self_pow (by decide) α
            omega
          exact_mod_cast h1
        push_cast
        nlinarith [sq_nonneg (L : ℝ)]
    _ = (2 : ℝ) ^ (L ^ 2 + 1) := by rw [pow_succ' (2 : ℝ) (L ^ 2)]

end OMA.P_arxiv_2107_02037_c2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2107_02037_c2_R1.H1 :=
  OMA.P_arxiv_2107_02037_c2_R1_H1.H1_proof
