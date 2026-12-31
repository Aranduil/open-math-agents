import OMAStatements.S_mo_329976
import Mathlib

open OMA.S_mo_329976 Polynomial Equiv Equiv.Perm

noncomputable section

private def quinticZ : ℤ[X] := X ^ 5 + (C (-4) * X + C 2)
private def quintic : ℚ[X] := quinticZ.map (algebraMap ℤ ℚ)

private lemma quinticZ_degree : quinticZ.degree = 5 := by
  unfold quinticZ
  rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
  next => rfl
  next =>
    rw [degree_X_pow]
    apply lt_of_le_of_lt (degree_add_le _ _)
    rw [degree_C_mul_X (by norm_num : (-4 : ℤ) ≠ 0), degree_C (by norm_num : (2 : ℤ) ≠ 0)]
    decide

private lemma quintic_degree : quintic.natDegree = 5 := by
  rw [quintic, natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int,
    natDegree_eq_of_degree_eq_some quinticZ_degree]

-- The quintic is Eisenstein at 2.
private lemma quintic_irreducible : Irreducible quintic := by
  have hc : ∀ i, quinticZ.coeff i =
      (if i = 5 then 1 else 0) + (if i = 1 then -4 else 0) + (if i = 0 then 2 else 0) := by
    intro i
    simp only [quinticZ, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C, add_assoc]
  have hm : quinticZ.Monic := by
    rw [Monic, leadingCoeff, natDegree_eq_of_degree_eq_some quinticZ_degree, hc]
    norm_num
  apply (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
  have hp : (Ideal.span ({(2 : ℤ)} : Set ℤ)).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr (Nat.prime_iff_prime_int.mp Nat.prime_two)
  apply irreducible_of_eisenstein_criterion hp _ _ _ _ hm.isPrimitive
  · rw [hm, Ideal.mem_span_singleton]
    decide
  · intro i hi
    rw [quinticZ_degree] at hi
    have hi' : i < 5 := WithBot.coe_lt_coe.mp hi
    rw [hc, if_neg hi'.ne, Ideal.mem_span_singleton]
    split_ifs <;> decide
  · rw [quinticZ_degree]
    decide
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, hc]
    decide

private lemma quintic_form : quintic = X ^ 5 + (-4 * X + 2) := by
  simp [quintic, quinticZ]

private lemma quintic_eval {E : Type*} [Field E] [CharZero E] (x : E) :
    aeval x quintic = x ^ 5 - 4 * x + 2 := by
  rw [quintic_form]
  simp only [map_add, map_pow, aeval_X, map_mul, map_neg, map_ofNat]
  ring

-- The second derivative has only one real root, so Rolle’s theorem bounds the root count.
private lemma quintic_real_card_le : Fintype.card (quintic.rootSet ℝ) ≤ 3 := by
  have hd : quintic.derivative.derivative = (20 : ℚ[X]) * X ^ 3 := by
    rw [quintic_form]
    simp only [derivative_add, derivative_mul, derivative_X_pow, derivative_X, derivative_neg,
      derivative_ofNat, neg_zero, zero_mul, mul_one, zero_add]
    rw [← mul_assoc, ← C_mul]
    norm_num [map_ofNat]
  have hcard : Fintype.card (quintic.derivative.derivative.rootSet ℝ) ≤ 1 := by
    apply Fintype.card_le_one_iff_subsingleton.mpr
    constructor
    intro x y
    have hz (z : quintic.derivative.derivative.rootSet ℝ) : (z : ℝ) = 0 := by
      obtain ⟨z, hz⟩ := z
      have h := (mem_rootSet.mp hz).2
      rw [hd] at h
      rw [map_mul, map_pow, aeval_X, map_ofNat] at h
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left (by norm_num))
    exact Subtype.ext ((hz x).trans (hz y).symm)
  have h := card_rootSet_le_derivative quintic
  have h' := card_rootSet_le_derivative quintic.derivative
  omega

private lemma quintic_real_root_between {a b : ℝ} (hab : a < b)
    (h : (a ^ 5 - 4 * a + 2) * (b ^ 5 - 4 * b + 2) < 0) :
    ∃ r : quintic.rootSet ℝ, a < r.1 ∧ r.1 < b := by
  let f (x : ℝ) := x ^ 5 - 4 * x + 2
  have hf : Continuous f := by fun_prop
  change f a * f b < 0 at h
  have he : 0 ∈ f '' Set.Icc a b := by
    rcases mul_neg_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact intermediate_value_Icc' hab.le hf.continuousOn ⟨hb.le, ha.le⟩
    · exact intermediate_value_Icc hab.le hf.continuousOn ⟨ha.le, hb.le⟩
  obtain ⟨r, hr, hz⟩ := he
  refine ⟨⟨r, mem_rootSet.mpr ⟨quintic_irreducible.ne_zero, (quintic_eval r).trans hz⟩⟩,
    lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩
  · rintro rfl
    simp [hz] at h
  · rintro rfl
    simp [hz] at h

private lemma quintic_real_card : Fintype.card (quintic.rootSet ℝ) = 3 := by
  apply le_antisymm quintic_real_card_le
  obtain ⟨x, _, hx⟩ := quintic_real_root_between (a := -2) (b := -1) (by norm_num) (by norm_num)
  obtain ⟨y, hy, hy'⟩ := quintic_real_root_between (a := 0) (b := 1) (by norm_num) (by norm_num)
  obtain ⟨z, hz, _⟩ := quintic_real_root_between (a := 1) (b := 2) (by norm_num) (by norm_num)
  have hxy : x ≠ y := fun h => by rw [h] at hx; linarith
  have hxz : x ≠ z := fun h => by rw [h] at hx; linarith
  have hyz : y ≠ z := fun h => by rw [h] at hy'; linarith
  classical
  calc
    3 = ({x, y, z} : Finset (quintic.rootSet ℝ)).card := by simp [hxy, hxz, hyz]
    _ ≤ _ := Finset.card_le_univ _

local instance : IsAlgClosure ℚ Qbar := algebraicClosure.isAlgClosure ℚ ℂ

local instance : IsAlgClosed Qbar := IsAlgClosure.isAlgClosed ℚ

local instance : Fact ((quintic.map (algebraMap ℚ Qbar)).Splits) :=
  ⟨IsAlgClosed.splits _⟩

private abbrev QuinticRoot := quintic.rootSet Qbar

private def rootAction : G →* Perm QuinticRoot :=
  (Gal.galActionHom quintic Qbar).comp (Gal.restrict quintic Qbar)

private lemma rootAction_apply (g : G) (x : QuinticRoot) :
    (rootAction g x : Qbar) = g (x : Qbar) :=
  Gal.galActionHom_restrict quintic Qbar g x

private lemma root_card : Fintype.card QuinticRoot = 5 :=
  (card_rootSet_eq_natDegree quintic_irreducible.separable (IsAlgClosed.splits _)).trans
    quintic_degree

private lemma conj_apply_coe (x : Qbar) :
    (complexConjugation x : ℂ) = (starRingEnd ℂ) (x : ℂ) :=
  (Complex.conjAe.restrictScalars ℚ).restrictNormal_commutes Qbar x

private lemma root_conj_apply_coe (x : QuinticRoot) :
    ((rootAction complexConjugation x : Qbar) : ℂ) = (starRingEnd ℂ) (x.val : ℂ) := by
  rw [rootAction_apply, conj_apply_coe]

private lemma quintic_aeval_ofReal (x : ℝ) :
    aeval (x : ℂ) quintic = (aeval x quintic : ℂ) :=
  aeval_algebraMap_apply ℂ x quintic

private lemma quintic_aeval_coe (x : Qbar) :
    aeval (x : ℂ) quintic = (aeval x quintic : ℂ) :=
  aeval_algebraMap_apply ℂ x quintic

private def realRootLift (r : quintic.rootSet ℝ) :
    {x : QuinticRoot // rootAction complexConjugation x = x} := by
  have hr := (mem_rootSet.mp r.2).2
  have hc : aeval (r.val : ℂ) quintic = 0 := by rw [quintic_aeval_ofReal, hr, Complex.ofReal_zero]
  let z : Qbar := ⟨(r.val : ℂ), mem_algebraicClosure_iff.mpr ⟨quintic, quintic_irreducible.ne_zero, hc⟩⟩
  have hz : aeval z quintic = 0 := by
    apply (algebraMap Qbar ℂ).injective
    rw [map_zero]
    exact (quintic_aeval_coe z).symm.trans hc
  let x : QuinticRoot := ⟨z, mem_rootSet.mpr ⟨quintic_irreducible.ne_zero, hz⟩⟩
  refine ⟨x, Subtype.ext (Subtype.ext ?_)⟩
  change ((rootAction complexConjugation x : Qbar) : ℂ) = (r.val : ℂ)
  rw [root_conj_apply_coe]
  exact Complex.conj_ofReal _

private lemma realRootLift_bijective : Function.Bijective realRootLift := by
  constructor
  · intro r s h
    apply Subtype.ext
    apply Complex.ofReal_injective
    exact congrArg (fun x => (x.val.val.val : ℂ)) h
  · rintro ⟨x, hx⟩
    have hc : (x.val.val.re : ℂ) = (x.val : ℂ) := by
      apply Complex.conj_eq_iff_re.mp
      rw [← root_conj_apply_coe, hx]
    have hr : aeval x.val.val.re quintic = 0 := by
      apply Complex.ofReal_injective
      rw [← quintic_aeval_ofReal, hc, quintic_aeval_coe, (mem_rootSet.mp x.2).2]
      change ((0 : ℝ) : ℂ) = algebraMap Qbar ℂ 0
      rw [Complex.ofReal_zero, map_zero]
    refine ⟨⟨_, mem_rootSet.mpr ⟨quintic_irreducible.ne_zero, hr⟩⟩, ?_⟩
    exact Subtype.ext (Subtype.ext (Subtype.ext hc))

private lemma rootAction_conj_isSwap : (rootAction complexConjugation).IsSwap := by
  classical
  let c := rootAction complexConjugation
  change c.IsSwap
  apply Perm.card_support_eq_two.mp
  have hfixed : Fintype.card {x : QuinticRoot // c x = x} = 3 :=
    (Fintype.card_congr (Equiv.ofBijective realRootLift realRootLift_bijective)).symm.trans
      quintic_real_card
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset QuinticRoot))
    (fun x => c x = x)
  have hfilter : ((Finset.univ : Finset QuinticRoot).filter fun x => c x = x).card = 3 :=
    (Fintype.card_of_subtype _ (fun x => Finset.mem_filter_univ x)).symm.trans hfixed
  rw [Finset.card_univ, root_card, hfilter] at hsum
  change 3 + c.support.card = 5 at hsum
  omega

-- The prime-degree action is primitive and contains complex conjugation as a transposition.
private lemma rootAction_surjective : Function.Surjective rootAction := by
  let H := rootAction.range
  have : MulAction.IsPretransitive H QuinticRoot := by
    constructor
    intro x y
    have := Gal.galAction_isPretransitive quintic Qbar quintic_irreducible
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq quintic.Gal x y
    obtain ⟨f, rfl⟩ := Gal.restrict_surjective quintic Qbar g
    exact ⟨⟨rootAction f, ⟨f, rfl⟩⟩, hg⟩
  have hp : (Nat.card QuinticRoot).Prime := by
    rw [Nat.card_eq_fintype_card, root_card]
    decide
  apply MonoidHom.range_eq_top.mp
  exact Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem
    (MulAction.IsPreprimitive.of_prime_card hp) _ rootAction_conj_isSwap ⟨_, rfl⟩

private lemma symmetric_quotient : ∃ f : G →* Perm (Fin 5), Function.Surjective f := by
  let e := Fintype.equivFinOfCardEq root_card
  exact ⟨(Equiv.permCongrHom e).toMonoidHom.comp rootAction,
    (Equiv.permCongrHom e).surjective.comp rootAction_surjective⟩

private def fixing (s : Set Qbar) : Subgroup G where
  carrier := {g | ∀ x ∈ s, g x = x}
  one_mem' := fun _ _ => rfl
  mul_mem' {a b} ha hb x hx := by
    change a (b x) = x
    rw [hb x hx, ha x hx]
  inv_mem' {a} ha x hx := by
    change a.symm x = x
    exact a.symm_apply_eq.mpr (ha x hx).symm

private lemma commutator_fixes_of_commute
    (s : Set Qbar) (H : Subgroup G)
    (hinv : ∀ (g : G) x, x ∈ s → g x ∈ s)
    (hcomm : ∀ a ∈ H, ∀ b ∈ H, ∀ x ∈ s, a (b x) = b (a x)) :
    ⁅H, H⁆ ≤ fixing s := by
  apply Subgroup.commutator_le.mpr
  intro a ha b hb x hx
  change a (b (a.symm (b.symm x))) = x
  have hy : a.symm (b.symm x) ∈ s := hinv a⁻¹ _ (hinv b⁻¹ _ hx)
  rw [hcomm a ha b hb _ hy, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

private lemma commutator_fixes_unity {g : G} (hg : g ∈ commutator G)
    {n : ℕ} (hn : 0 < n) {x : Qbar} (hx : x ^ n = 1) : g x = x := by
  have h : ⁅(⊤ : Subgroup G), ⊤⁆ ≤ fixing {y | y ^ n = 1} := by
    apply commutator_fixes_of_commute
    · intro a y hy
      change (a y) ^ n = 1
      rw [← map_pow, (show y ^ n = 1 from hy), map_one]
    · intro a _ b _ y hy
      change y ^ n = 1 at hy
      lift n to ℕ+ using hn
      obtain ⟨i, hi⟩ := map_rootsOfUnity_eq_pow_self a.toAlgHom (rootsOfUnity.mkOfPowEq y hy)
      obtain ⟨j, hj⟩ := map_rootsOfUnity_eq_pow_self b.toAlgHom (rootsOfUnity.mkOfPowEq y hy)
      change a y = y ^ i at hi
      change b y = y ^ j at hj
      rw [hj, hi, map_pow, map_pow, hi, hj, ← pow_mul, ← pow_mul, Nat.mul_comm i j]
  exact h hg x hx

-- Over the roots of unity, the action on the roots of a binomial is by multiplication.
private lemma derived_fixes_radical {g : G} (hg : g ∈ derivedSeries G 2)
    {x : Qbar} (hx : OMA.S_mo_329976.IsRadical x) : g x = x := by
  obtain ⟨n, q, hn, hx⟩ := hx
  have h : ⁅commutator G, commutator G⁆ ≤ fixing {y | y ^ n = algebraMap ℚ Qbar q} := by
    apply commutator_fixes_of_commute
    · intro a y hy
      change (a y) ^ n = algebraMap ℚ Qbar q
      rw [← map_pow, (show y ^ n = algebraMap ℚ Qbar q from hy), a.commutes]
    · intro a ha b hb y hy
      change y ^ n = algebraMap ℚ Qbar q at hy
      by_cases hzero : y = 0
      · simp [hzero]
      have hratio (c : G) : (c y / y) ^ n = 1 := by
        rw [div_pow, ← map_pow c, hy, c.commutes]
        exact div_self (by rw [← hy]; exact pow_ne_zero n hzero)
      have ha' := commutator_fixes_unity ha hn (hratio b)
      have hb' := commutator_fixes_unity hb hn (hratio a)
      calc
        a (b y) = (b y / y) * a y := by
          rw [← ha', map_div₀ a, div_mul_cancel₀ _ ((_root_.map_ne_zero a).mpr hzero)]
        _ = (a y / y) * b y := by ring
        _ = b (a y) := by
          rw [← hb', map_div₀ b, div_mul_cancel₀ _ ((_root_.map_ne_zero b).mpr hzero)]
  exact h hg x hx

-- For each sign there is a permutation whose square is the identity and one whose square is not.
private lemma same_sign_not_conj (s : Perm (Fin 5)) :
    ∃ t : Perm (Fin 5), sign t = sign s ∧ ¬ IsConj t s := by
  let a := swap (0 : Fin 5) 1
  let b := swap (1 : Fin 5) 2
  let c := swap (2 : Fin 5) 3
  have ha : sign a = -1 := sign_swap (by decide)
  have hb : sign b = -1 := sign_swap (by decide)
  have hc : sign c = -1 := sign_swap (by decide)
  have h2 : (a * b) ^ 2 ≠ 1 := by decide
  have h4 : (a * b * c) ^ 2 ≠ 1 := by decide
  have ha2 : a ^ 2 = 1 := by decide
  have different {u v : Perm (Fin 5)} (hu : u ^ 2 = 1) (hv : v ^ 2 ≠ 1) :
      ¬ IsConj u v := by
    intro huv
    exact hv (isConj_one_right.mp (hu ▸ huv.pow 2))
  rcases Int.units_eq_one_or (sign s) with hs | hs
  · by_cases hs2 : s ^ 2 = 1
    · exact ⟨a * b, by simp [hs, ha, hb], fun h => different hs2 h2 h.symm⟩
    · exact ⟨1, by simp [hs], different (one_pow _) hs2⟩
  · by_cases hs2 : s ^ 2 = 1
    · exact ⟨a * b * c, by simp [hs, ha, hb, hc], fun h => different hs2 h4 h.symm⟩
    · exact ⟨a, ha.trans hs.symm, different ha2 hs2⟩

private lemma second_derived_symmetric :
    derivedSeries (Perm (Fin 5)) 2 = alternatingGroup (Fin 5) := by
  have h : 5 ≤ Nat.card (Fin 5) := by simp
  change ⁅commutator (Perm (Fin 5)), commutator (Perm (Fin 5))⁆ = _
  rw [alternatingGroup.commutator_perm_eq h, commutator_alternatingGroup_eq_self h]

theorem OMA.solution : type_of% @OMA.S_mo_329976.main := by
  intro σ hσ
  obtain ⟨f, hf⟩ := symmetric_quotient
  obtain ⟨t, hsign, hnot⟩ := same_sign_not_conj (f σ)
  have hmem : (f σ)⁻¹ * t ∈ (derivedSeries G 2).map f := by
    rw [map_derivedSeries_eq hf, second_derived_symmetric, mem_alternatingGroup,
      map_mul, map_inv, hsign, inv_mul_cancel]
  obtain ⟨g, hg, hg'⟩ := hmem
  have hconj := f.map_isConj (hσ (σ * g) fun x hx => by
    change σ (g x) = σ x
    rw [derived_fixes_radical hg hx])
  rw [map_mul, hg', ← mul_assoc, mul_inv_cancel, one_mul] at hconj
  exact False.elim (hnot hconj)
