import OMAStatements.S_mo_428874

section
open OMA.S_mo_428874 MvPolynomial Finset

lemma oma_esymm_hom (n k : ℕ) : (esymm (Fin (n+1)) ℂ k).IsHomogeneous k := by
  classical
  unfold esymm
  apply IsHomogeneous.sum
  intro s hs
  have h := IsHomogeneous.prod s (fun i : Fin (n+1) => (X i : MvPolynomial (Fin (n+1)) ℂ))
    (fun _ => 1) (fun i _ => isHomogeneous_X ℂ i)
  simpa [Finset.mem_powersetCard_univ.mp hs] using h

lemma oma_grading (n d : ℕ) (p : MvPolynomial (Fin (n+1)) ℂ) :
    p.IsWeightedHomogeneous (fun i => i.val + 1) d ↔
    ((esymmAlgEquiv (Fin (n+1)) ℂ (Fintype.card_fin (n+1)) p).val).IsHomogeneous d := by
  classical
  let w : Fin (n+1) → ℕ := fun i => i.val + 1
  let E := esymmAlgEquiv (Fin (n+1)) ℂ (Fintype.card_fin (n+1))
  let A := (symmetricSubalgebra (Fin (n+1)) ℂ).val.comp E.toAlgHom
  have hA : A = aeval (fun i : Fin (n+1) => esymm (Fin (n+1)) ℂ (w i)) := by
    apply algHom_ext
    intro i
    rw [aeval_X]
    change (E (X i)).val = _
    have he := congrArg (fun p => (E p).val)
      (esymmAlgEquiv_symm_apply ℂ (Fintype.card_fin (n+1)) i).symm
    simpa [E, w] using he
  change p.IsWeightedHomogeneous w d ↔ (A p).IsHomogeneous d
  have hm (m : Fin (n+1) →₀ ℕ) (a : ℂ) : (A (monomial m a)).IsHomogeneous (Finsupp.weight w m) := by
    rw [hA, aeval_monomial]
    apply IsHomogeneous.C_mul
    exact IsHomogeneous.prod _ _ _ fun i _ => by
      simpa [mul_comm] using (oma_esymm_hom n (w i)).pow (m i)
  have hf (q : MvPolynomial (Fin (n+1)) ℂ) (k : ℕ) (hq : q.IsWeightedHomogeneous w k) :
      (A q).IsHomogeneous k := by
    rw [q.as_sum, map_sum]
    exact IsHomogeneous.sum _ _ _ fun m hs => hq (mem_support_iff.mp hs) ▸ hm m _
  refine ⟨hf p d, fun h => ?_⟩
  -- The substitution commutes with projection to each degree.
  have he : homogeneousComponent d (A p) = A (weightedHomogeneousComponent w d p) := by
    conv_lhs => rw [p.as_sum, map_sum, map_sum]
    rw [weightedHomogeneousComponent_apply, map_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    rw [homogeneousComponent_of_mem (hm m _)]
    by_cases heq : Finsupp.weight w m = d
    · simp [heq]
    · simp [heq, Ne.symm heq]
  have hp : p = weightedHomogeneousComponent w d p := by
    apply E.injective
    apply Subtype.ext
    change A p = A (weightedHomogeneousComponent w d p)
    rw [← he, homogeneousComponent_eq_self h]
  rw [hp]
  exact weightedHomogeneousComponent_isWeightedHomogeneous _ _

end

section
open OMA.S_mo_428874 Finset Polynomial

noncomputable def oma_rootPoly {n : ℕ} (v : Fin (n+1) → ℂ) : ℂ[X] :=
  ∏ i, (X + C (v i))

lemma oma_rootPoly_monic {n : ℕ} (v : Fin (n+1) → ℂ) : (oma_rootPoly v).Monic := by
  unfold oma_rootPoly
  exact monic_prod_of_monic _ _ fun i _ => monic_X_add_C (v i)

lemma oma_rootPoly_degree {n : ℕ} (v : Fin (n+1) → ℂ) :
    (oma_rootPoly v).natDegree = n+1 := by
  simp [oma_rootPoly, natDegree_prod_of_monic, monic_X_add_C]

lemma oma_rootPoly_coeff {n : ℕ} (v : Fin (n+1) → ℂ) (k : Fin (n+1)) :
    (oma_rootPoly v).coeff k = esymmVec v k.rev := by
  have hk : (k : ℕ) ≤ (univ.val.map v).card := by simp [k.isLt.le]
  rw [oma_rootPoly, esymmVec, MvPolynomial.aeval_esymm_eq_multiset_esymm, Finset.prod_eq_multiset_prod]
  change (Multiset.map ((fun z : ℂ => X + C z) ∘ v) univ.val).prod.coeff _ = _
  rw [← Multiset.map_map, Multiset.prod_X_add_C_coeff _ hk, Multiset.card_map, ← Finset.card_def, card_univ,
    Fintype.card_fin]
  congr 1
  simp [Fin.val_rev]
  omega

lemma oma_roots {n : ℕ} (v : Fin (n+1) → ℂ) :
    (oma_rootPoly v).roots = univ.val.map (fun i => -v i) := by
  simp only [oma_rootPoly, Finset.prod_eq_multiset_prod]
  convert roots_multiset_prod_X_sub_C (univ.val.map fun i => -v i) using 2
  simp [Function.comp_def, sub_neg_eq_add]

-- Match the ordered tuples by sorting their common multiset of roots.
lemma oma_perm {n : ℕ} {u v : Fin (n+1) → ℂ} (h : esymmVec u = esymmVec v) :
    ∃ σ : Equiv.Perm (Fin (n+1)), u = v ∘ σ := by
  have hp : oma_rootPoly u = oma_rootPoly v := by
    ext k
    by_cases hk : k < n+1
    · exact (oma_rootPoly_coeff u ⟨k,hk⟩).trans ((congrFun h _).trans (oma_rootPoly_coeff v ⟨k,hk⟩).symm)
    · rcases (not_lt.mp hk).eq_or_lt with e | e
      · rw [← e, ← oma_rootPoly_degree u, (oma_rootPoly_monic u).coeff_natDegree,
          oma_rootPoly_degree u, ← oma_rootPoly_degree v, (oma_rootPoly_monic v).coeff_natDegree]
      · rw [coeff_eq_zero_of_natDegree_lt (by simpa [oma_rootPoly_degree] using e),
            coeff_eq_zero_of_natDegree_lt (by simpa [oma_rootPoly_degree] using e)]
  have hr := congrArg roots hp
  rw [oma_roots, oma_roots] at hr
  have hh : univ.val.map u = univ.val.map v := by
    have he := congrArg (Multiset.map (fun z : ℂ => -z)) hr
    change (univ.val.map (fun i => -u i)).map (fun z => -z) =
      (univ.val.map (fun i => -v i)).map (fun z => -z) at he
    simpa only [Multiset.map_map, Function.comp_def, neg_neg] using he
  rw [Fin.univ_val_map, Fin.univ_val_map] at hh
  classical
  have hperm : (List.ofFn u).Perm (List.ofFn v) := Quotient.exact hh
  let _ : LinearOrder ℂ := linearOrderOfSTO WellOrderingRel
  have hs : u ∘ Tuple.sort u = v ∘ Tuple.sort v := List.ofFn_injective <|
    (((Tuple.sort u).ofFn_comp_perm u).trans hperm).trans ((Tuple.sort v).ofFn_comp_perm v).symm
      |>.eq_of_pairwise' (Tuple.monotone_sort u).sortedLE_ofFn.pairwise
        (Tuple.monotone_sort v).sortedLE_ofFn.pairwise
  refine ⟨(Tuple.sort u).symm.trans (Tuple.sort v), funext fun i => ?_⟩
  simpa using congrFun hs ((Tuple.sort u).symm i)

lemma oma_esymm_surj (n : ℕ) : Function.Surjective (@esymmVec n) := by
  classical
  intro v
  let p : ℂ[X] := X^(n+1) + ofFn (n+1) (fun i => v i.rev)
  have hd : p.natDegree = n+1 := by
    unfold p
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    simpa using ofFn_natDegree_lt (by omega : 1 ≤ n+1) (fun i => v i.rev)
  have hm : p.Monic := by
    unfold p
    apply Monic.add_of_left
    · exact monic_X_pow _
    · simpa using ofFn_degree_lt (fun i => v i.rev)
  have hs : p.Splits := IsAlgClosed.splits p
  have hc : p.roots.card = n+1 := (splits_iff_card_roots.mp hs).trans hd
  obtain ⟨l, hl⟩ := Quotient.exists_rep p.roots
  have hl' : l.length = n+1 := by
    rw [← hc, ← hl]
    rfl
  let u : Fin (n+1) → ℂ := fun i => -l.get (Fin.cast hl'.symm i)
  have hlist : univ.val.map (fun i => -u i) = p.roots := by
    simp only [u, neg_neg, Fin.univ_val_map]
    rw [← hl]
    congr 1
    exact List.ofFn_congr hl'.symm _ |>.trans (List.ofFn_get l)
  have he : oma_rootPoly u = p := by
    rw [hs.eq_prod_roots_of_monic hm, ← hlist, oma_rootPoly]
    simp [Finset.prod_eq_multiset_prod, Function.comp_def, sub_neg_eq_add]
  refine ⟨u, funext fun i => ?_⟩
  have hi := oma_rootPoly_coeff u i.rev
  rw [he, Fin.rev_rev] at hi
  rw [← hi]
  change (X^(n+1) + ofFn (n+1) (fun i => v i.rev) : ℂ[X]).coeff _ = _
  rw [coeff_add, coeff_X_pow, if_neg (Nat.ne_of_lt i.rev.isLt), zero_add,
    ofFn_coeff_eq_val_of_lt _ i.rev.isLt]
  change v i.rev.rev = v i
  rw [Fin.rev_rev]

lemma oma_esymm_zero (n : ℕ) : esymmVec (0 : Fin (n+1) → ℂ) = 0 := by
  classical
  ext i
  simp only [esymmVec, MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X, Pi.zero_apply]
  apply sum_eq_zero
  intro s hs
  obtain ⟨j, hj⟩ : s.Nonempty := card_pos.mp (by rw [mem_powersetCard_univ.mp hs]; omega)
  exact prod_eq_zero hj rfl

lemma oma_esymm_nonzero {n : ℕ} {v : Fin (n+1) → ℂ} (hv : v ≠ 0) : esymmVec v ≠ 0 := by
  intro h
  obtain ⟨σ, hσ⟩ := oma_perm (h.trans (oma_esymm_zero n).symm)
  exact hv hσ

lemma oma_esymm_perm {n : ℕ} (v : Fin (n+1) → ℂ) (σ : Equiv.Perm (Fin (n+1))) :
    esymmVec (v ∘ σ) = esymmVec v := by
  ext i
  simp only [esymmVec, MvPolynomial.aeval_esymm_eq_multiset_esymm]
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

lemma oma_esymm_smul {n : ℕ} (v : Fin (n+1) → ℂ) (c : ℂ) :
    esymmVec (c • v) = wsmul c (esymmVec v) := by
  classical
  funext i
  simp only [esymmVec, wsmul, MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X,
    Pi.smul_apply, smul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro s hs
  rw [prod_mul_distrib, prod_const, mem_powersetCard_univ.mp hs]

end

section
open OMA.S_mo_428874 Topology Function Set

abbrev OmaNZ (A : Type*) [Zero A] := {x : A // x ≠ 0}

noncomputable def oma_homeo {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y} {g : X → Z}
    (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (he : ∀ x y, f x = f y ↔ g x = g y) : Y ≃ₜ Z := by
  let H : Y → Z := g ∘ (surjInv hf.surjective)
  have hH (x : X) : H (f x) = g x :=
    (he _ _).mp (rightInverse_surjInv hf.surjective (f x))
  have hb : Bijective H := by
    constructor
    · intro a b hab
      obtain ⟨x,rfl⟩ := hf.surjective a
      obtain ⟨y,rfl⟩ := hf.surjective b
      rw [hH,hH] at hab
      exact (he _ _).mpr hab
    · intro z
      obtain ⟨x,rfl⟩ := hg.surjective z
      exact ⟨f x,hH x⟩
  let e := Equiv.ofBijective H hb
  have hcomp : H ∘ f = g := funext hH
  refine ⟨e, hf.continuous_iff.mpr (hcomp ▸ hg.continuous), hg.continuous_iff.mpr ?_⟩
  have hc : e.symm ∘ g = f := by
    funext x
    exact e.symm_apply_eq.mpr (hH x).symm
  change Continuous (e.symm ∘ g)
  rw [hc]
  exact hf.continuous

lemma oma_homeo_apply {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y} {g : X → Z}
    (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (he : ∀ x y, f x = f y ↔ g x = g y) (x : X) :
    oma_homeo hf hg he (f x) = g x := by
  unfold oma_homeo
  exact (he _ _).mp (rightInverse_surjInv hf.surjective (f x))

lemma oma_norm_proper {A B : Type*} [NormedAddGroup A] [NormedAddGroup B] [ProperSpace A]
    {f : A → B} (hf : Continuous f)
    (hb : ∀ R : ℝ, ∃ S : ℝ, ∀ x, ‖f x‖ ≤ R → ‖x‖ ≤ S) : IsProperMap f := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hf, fun K hK => ?_⟩
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : B)).mp hK.isBounded
  obtain ⟨S,hS⟩ := hb R
  apply (isCompact_closedBall (0 : A) S).of_isClosed_subset (hK.isClosed.preimage hf)
  intro x hx
  simpa [Metric.mem_closedBall, dist_zero_right] using hS x (by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hx)

noncomputable def oma_puncture {A B : Type*} [Zero A] [Zero B] (f : A → B)
    (hz : ∀ x, f x = 0 ↔ x = 0) : OmaNZ A → OmaNZ B :=
  fun x => ⟨f x, fun h => x.2 ((hz x).mp h)⟩

lemma oma_puncture_quotient {A B : Type*} [Zero A] [Zero B] [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : IsProperMap f) (hs : Surjective f) (hz : ∀ x, f x = 0 ↔ x = 0) :
    IsQuotientMap (oma_puncture f hz) := by
  let S : Set B := {y | y ≠ 0}
  have he : f ⁻¹' S = {x | x ≠ 0} := by
    ext x
    exact not_congr (hz x)
  have hF : IsClosedMap (oma_puncture f hz) := by
    have hh := hf.isClosedMap.restrictPreimage S
    have H : S.restrictPreimage f ∘ (Homeomorph.setCongr he).symm = oma_puncture f hz := by
      funext x
      rfl
    rw [← H]
    exact hh.comp (Homeomorph.setCongr he).symm.isClosedMap
  refine hF.isQuotientMap (hf.continuous.comp continuous_subtype_val |>.subtype_mk _) ?_
  intro y
  obtain ⟨x,hx⟩ := hs y.1
  exact ⟨⟨x,fun h => y.2 (hx ▸ (hz x).mpr h)⟩, Subtype.ext hx⟩

lemma oma_symQuotient (n : ℕ) : IsQuotientMap (@toProjSymQuot n) :=
  isQuotientMap_quotient_mk'.comp isQuotientMap_quotient_mk'

lemma oma_weightQuotient (n : ℕ) : IsQuotientMap (@toWeightedProj n) :=
  isQuotientMap_quotient_mk'

lemma oma_projQuotient (n : ℕ) :
    IsQuotientMap (Quotient.mk (projectivizationSetoid ℂ (Fin (n+1) → ℂ))) :=
  isQuotientMap_quotient_mk'

end

section
open OMA.S_mo_428874 Topology Function Set

-- A bound on the coefficients of a monic polynomial bounds each of its roots.
lemma oma_proper_esymm (n : ℕ) : IsProperMap (@esymmVec n) := by
  apply oma_norm_proper
  · apply continuous_pi
    intro i
    simpa [esymmVec, MvPolynomial.aeval_eq_eval] using
      (MvPolynomial.esymm (Fin (n+1)) ℂ (i.val+1)).continuous_eval
  · intro R
    refine ⟨R+1, fun v hv => ?_⟩
    apply (pi_norm_le_iff_of_nonneg (by linarith [norm_nonneg (esymmVec v)])).mpr
    intro i
    have hr : (oma_rootPoly v).IsRoot (-v i) := by
      simp only [oma_rootPoly, Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
      exact ⟨i,Finset.mem_univ _,by simp⟩
    have hb : (oma_rootPoly v).cauchyBound ≤ ‖esymmVec v‖₊ + 1 := by
      have hm : (oma_rootPoly v).leadingCoeff = 1 := oma_rootPoly_monic v
      simp only [Polynomial.cauchyBound, oma_rootPoly_degree, hm,
        nnnorm_one, div_one, add_le_add_iff_right]
      apply Finset.sup_le
      intro k hk
      have hek : k < n+1 := Finset.mem_range.mp hk
      rw [show k = (⟨k,hek⟩ : Fin (n+1)).val from rfl, oma_rootPoly_coeff]
      exact (pi_nnnorm_le_iff.mp le_rfl) _
    have hi := hr.norm_lt_cauchyBound (oma_rootPoly_monic v).ne_zero
    rw [nnnorm_neg] at hi
    have hi' : ‖v i‖ < ((oma_rootPoly v).cauchyBound : ℝ) := by exact_mod_cast hi
    have hb' : ((oma_rootPoly v).cauchyBound : ℝ) ≤ ‖esymmVec v‖ + 1 := by
      exact_mod_cast hb
    linarith

lemma oma_esymm_eq_zero {n : ℕ} (v : Fin (n+1) → ℂ) : esymmVec v = 0 ↔ v = 0 := by
  constructor
  · contrapose!
    exact oma_esymm_nonzero
  · rintro rfl
    exact oma_esymm_zero n

lemma oma_sym_eq {n : ℕ} (u v : OmaNZ (Fin (n+1) → ℂ)) :
    toProjSymQuot u = toProjSymQuot v ↔
      ∃ (σ : Equiv.Perm (Fin (n+1))) (c : ℂˣ), (c : ℂ) • (v.1 ∘ σ) = u.1 := by
  constructor
  · intro h
    obtain ⟨σ,hσ⟩ := Quotient.exact h
    have hx := (Quotient.exact hσ : ∃ c : ℂˣ, c • u.1 = v.1 ∘ (σ⁻¹ : Equiv.Perm _))
    obtain ⟨c,hc⟩ := hx
    refine ⟨σ⁻¹,c⁻¹,?_⟩
    change c • u.1 = v.1 ∘ ⇑σ⁻¹ at hc
    rw [← hc]
    change (c⁻¹ : ℂˣ) • (c • u.1) = u.1
    simp
  · rintro ⟨σ,c,hc⟩
    apply Quotient.sound
    refine ⟨σ⁻¹, Quotient.sound ?_⟩
    change ∃ b : ℂˣ, b • u.1 = v.1 ∘ ((σ⁻¹)⁻¹ : Equiv.Perm _)
    refine ⟨c⁻¹,?_⟩
    rw [inv_inv, ← hc]
    change (c⁻¹ : ℂˣ) • (c • (v.1 ∘ σ)) = v.1 ∘ σ
    simp

lemma oma_weight_eq {n : ℕ} (u v : OmaNZ (Fin (n+1) → ℂ)) :
    toWeightedProj u = toWeightedProj v ↔ ∃ c : ℂˣ, wsmul (c : ℂ) v.1 = u.1 :=
  Quotient.eq''

lemma oma_esymm_fibers {n : ℕ} (u v : OmaNZ (Fin (n+1) → ℂ)) :
    toProjSymQuot u = toProjSymQuot v ↔
      toWeightedProj (oma_puncture esymmVec oma_esymm_eq_zero u) =
      toWeightedProj (oma_puncture esymmVec oma_esymm_eq_zero v) := by
  rw [oma_sym_eq, oma_weight_eq]
  constructor
  · rintro ⟨σ,c,hc⟩
    refine ⟨c,?_⟩
    change wsmul (c : ℂ) (esymmVec v.1) = esymmVec u.1
    rw [← hc, oma_esymm_smul, oma_esymm_perm]
  · rintro ⟨c,hc⟩
    change wsmul (c : ℂ) (esymmVec v.1) = esymmVec u.1 at hc
    rw [← oma_esymm_smul] at hc
    obtain ⟨σ,hσ⟩ := oma_perm hc.symm
    exact ⟨σ,c,hσ.symm⟩

lemma oma_esymm_homeo (n : ℕ) :
    ∃ h : ProjSymQuot n ≃ₜ WeightedProj n,
      ∀ v : OmaNZ (Fin (n+1) → ℂ), ∃ hv : esymmVec v.1 ≠ 0,
        h (toProjSymQuot v) = toWeightedProj ⟨esymmVec v.1,hv⟩ := by
  have hq := (oma_weightQuotient n).comp
    (oma_puncture_quotient (oma_proper_esymm n) (oma_esymm_surj n) oma_esymm_eq_zero)
  exact ⟨oma_homeo (oma_symQuotient n) hq oma_esymm_fibers,
    fun v => ⟨oma_esymm_nonzero v.2, oma_homeo_apply (oma_symQuotient n) hq oma_esymm_fibers v⟩⟩

end

section
open OMA.S_mo_428874 Set Topology Function

lemma oma_wsmul_nonzero {n : ℕ} (c : ℂˣ) (v : OmaNZ (Fin (n+1) → ℂ)) :
    wsmul (c : ℂ) v.1 ≠ 0 := by
  intro h
  apply v.2
  funext i
  exact (mul_eq_zero.mp (congrFun h i)).resolve_left (pow_ne_zero _ c.ne_zero)

lemma oma_weightOpen (n : ℕ) : IsOpenQuotientMap (@toWeightedProj n) := by
  refine ⟨(oma_weightQuotient n).surjective, (oma_weightQuotient n).continuous, ?_⟩
  intro U hU
  rw [← (oma_weightQuotient n).isCoinducing.isOpen_preimage]
  let a (c : ℂˣ) (v : OmaNZ (Fin (n+1) → ℂ)) : OmaNZ (Fin (n+1) → ℂ) := ⟨wsmul (c : ℂ) v.1, oma_wsmul_nonzero c v⟩
  have he : toWeightedProj ⁻¹' (toWeightedProj '' U) = ⋃ c : ℂˣ, a c ⁻¹' U := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨c,hc⟩ := (oma_weight_eq y x).mp h
      exact ⟨c, (Subtype.ext hc : a c x = y) ▸ hy⟩
    · rintro ⟨c,hc⟩
      exact ⟨a c x,hc,(oma_weight_eq _ _).mpr ⟨c,rfl⟩⟩
  rw [he]
  apply isOpen_iUnion
  intro c
  apply hU.preimage
  apply Continuous.subtype_mk
  exact continuous_pi fun i => continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)

def oma_torusActRep (n : ℕ) (t : Fin n → ℂˣ) (v : OmaNZ (Fin (n+1) → ℂ)) :
    OmaNZ (Fin (n+1) → ℂ) :=
  ⟨Fin.cons (v.1 0) (fun i => (t i : ℂ) * v.1 i.succ), fun h => v.2 (funext fun j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact congrFun h 0
    · exact (mul_eq_zero.mp (congrFun h i.succ)).resolve_left (t i).ne_zero)⟩

lemma oma_torus_cont (n : ℕ) :
    Continuous (fun p : (Fin n → ℂˣ) × WeightedProj n => p.1 • p.2) := by
  apply (IsOpenQuotientMap.id.prodMap (oma_weightOpen n)).isQuotientMap.continuous_iff.mpr
  change Continuous (fun p : (Fin n → ℂˣ) × OmaNZ (Fin (n+1) → ℂ) =>
    toWeightedProj (oma_torusActRep n p.1 p.2))
  apply (oma_weightQuotient n).continuous.comp
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · change Continuous (fun p : (Fin n → ℂˣ) × OmaNZ (Fin (n+1) → ℂ) => p.2.1 0)
    exact (continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)
  · change Continuous (fun p : (Fin n → ℂˣ) × OmaNZ (Fin (n+1) → ℂ) => (p.1 i : ℂ) * p.2.1 i.succ)
    exact (Units.continuous_val.comp ((continuous_apply i).comp continuous_fst)).mul
      ((continuous_apply i.succ).comp (continuous_subtype_val.comp continuous_snd))

def oma_torusRep (n : ℕ) (t : Fin n → ℂˣ) : OmaNZ (Fin (n+1) → ℂ) :=
  ⟨Fin.cons 1 (fun i => (t i : ℂ)), fun h => one_ne_zero (congrFun h 0)⟩

lemma oma_torus_orbit (n : ℕ) (t : Fin n → ℂˣ) :
    t • weightedBasepoint n = toWeightedProj (oma_torusRep n t) := by
  change toWeightedProj (oma_torusActRep n t ⟨fun _ => 1,_⟩) = _
  congr 1
  apply Subtype.ext
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp [oma_torusActRep, oma_torusRep]

def oma_torusDomain (n : ℕ) : Set (OmaNZ (Fin (n+1) → ℂ)) := {v | ∀ i, v.1 i ≠ 0}

lemma oma_torus_domain_open (n : ℕ) : IsOpen (oma_torusDomain n) := by
  have he : oma_torusDomain n = ⋂ i : Fin (n+1), (fun v : OmaNZ (Fin (n+1) → ℂ) => v.1 i) ⁻¹' {0}ᶜ := by
    ext v
    simp [oma_torusDomain]
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_compl_singleton.preimage
    ((continuous_apply i).comp continuous_subtype_val)

-- On the all-nonzero chart, normalize the coordinate of weight one to 1.
noncomputable def oma_torusNorm {n : ℕ} (v : oma_torusDomain n) (i : Fin n) : ℂˣ :=
  Units.mk0 (v.1.1 i.succ / v.1.1 0 ^ (i.succ.val+1)) (div_ne_zero (v.2 _) (pow_ne_zero _ (v.2 _)))

lemma oma_torus_norm_cont (n : ℕ) : Continuous (@oma_torusNorm n) := by
  apply continuous_pi
  intro i
  apply (IsOpenUnits.isOpenEmbedding_unitsVal (M := ℂ)).isInducing.continuous_iff.mpr
  change Continuous (fun v : oma_torusDomain n => v.1.1 i.succ / v.1.1 0 ^ (i.succ.val+1))
  have hc (j : Fin (n+1)) : Continuous (fun v : oma_torusDomain n => v.1.1 j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val)
  exact (hc _).div ((hc _).pow _) fun v => pow_ne_zero _ (v.2 _)

lemma oma_torusNorm_rep {n : ℕ} (v : oma_torusDomain n) :
    toWeightedProj (oma_torusRep n (oma_torusNorm v)) = toWeightedProj v.1 := by
  apply (oma_weight_eq _ _).mpr
  refine ⟨(Units.mk0 (v.1.1 0) (v.2 0))⁻¹, funext fun j => ?_⟩
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [wsmul, oma_torusRep, Units.val_inv_eq_inv_val, v.2 0]
  · simp [wsmul, oma_torusRep, oma_torusNorm, Units.val_inv_eq_inv_val, div_eq_mul_inv, inv_pow, mul_comm]

lemma oma_torus_orbit_inj (n : ℕ) : Injective (fun t : Fin n → ℂˣ => t • weightedBasepoint n) := by
  intro t s h
  simp only [oma_torus_orbit] at h
  obtain ⟨c,hc⟩ := (oma_weight_eq _ _).mp h
  have hc' : (c : ℂ) = 1 := by simpa [wsmul, oma_torusRep] using congrFun hc 0
  funext i
  apply Units.ext
  have hi := congrFun hc i.succ
  simpa [wsmul, oma_torusRep, hc'] using hi.symm

lemma oma_torus_preimage (n : ℕ) (U : Set (Fin n → ℂˣ)) :
    toWeightedProj ⁻¹' ((fun t : Fin n → ℂˣ => t • weightedBasepoint n) '' U) =
      Subtype.val '' ((@oma_torusNorm n) ⁻¹' U) := by
  ext x
  constructor
  · rintro ⟨t,ht,h⟩
    change t • weightedBasepoint n = toWeightedProj x at h
    rw [oma_torus_orbit] at h
    obtain ⟨c,hc⟩ := (oma_weight_eq _ _).mp h.symm
    have hx : x ∈ oma_torusDomain n := by
      intro j
      rw [← congrFun hc j]
      apply mul_ne_zero (pow_ne_zero _ c.ne_zero)
      exact Fin.cases (by simp [oma_torusRep]) (fun i => (t i).ne_zero) j
    have he : oma_torusNorm ⟨x,hx⟩ = t := by
      apply oma_torus_orbit_inj n
      change oma_torusNorm ⟨x,hx⟩ • weightedBasepoint n = t • weightedBasepoint n
      rw [oma_torus_orbit, oma_torus_orbit, oma_torusNorm_rep, h]
    refine ⟨⟨x,hx⟩, ?_, rfl⟩
    change oma_torusNorm ⟨x,hx⟩ ∈ U
    rwa [he]
  · rintro ⟨v,hv,rfl⟩
    exact ⟨oma_torusNorm v,hv,(oma_torus_orbit _ _).trans (oma_torusNorm_rep v)⟩

lemma oma_torus (n : ℕ) :
    Continuous (fun p : (Fin n → ℂˣ) × WeightedProj n => p.1 • p.2) ∧
    IsOpenEmbedding (fun t : Fin n → ℂˣ => t • weightedBasepoint n) ∧
    DenseRange (fun t : Fin n → ℂˣ => t • weightedBasepoint n) := by
  refine ⟨oma_torus_cont n, ?_, ?_⟩
  · apply IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((oma_torus_cont n).comp (continuous_id.prodMk continuous_const)) (oma_torus_orbit_inj n)
    intro U hU
    change IsOpen ((fun t : Fin n → ℂˣ => t • weightedBasepoint n) '' U)
    rw [← (oma_weightQuotient n).isCoinducing.isOpen_preimage, oma_torus_preimage]
    exact (oma_torus_domain_open n).isOpenEmbedding_subtypeVal.isOpenMap _
      (hU.preimage (oma_torus_norm_cont n))
  · rw [DenseRange, ← (oma_weightOpen n).dense_preimage_iff, ← image_univ, oma_torus_preimage,
      preimage_univ, image_univ, Subtype.range_coe]
    have HD : Dense (Set.pi Set.univ (fun _ : Fin (n+1) => ({0} : Set ℂ)ᶜ)) :=
      dense_pi _ fun _ _ => dense_compl_singleton 0
    have hD : oma_torusDomain n = Subtype.val ⁻¹' Set.pi Set.univ (fun _ : Fin (n+1) => ({0} : Set ℂ)ᶜ) := by
      ext v
      simp [oma_torusDomain]
    rw [hD]
    exact HD.preimage (isOpen_compl_singleton (x := (0 : Fin (n+1) → ℂ))).isOpenEmbedding_subtypeVal.isOpenMap

end

section
open OMA.S_mo_428874 Function Topology

def oma_square (v : Fin 2 → ℂ) : Fin 2 → ℂ := ![v 0 ^ 2, v 1]

lemma oma_square_proper : IsProperMap oma_square := by
  apply oma_norm_proper
  · apply continuous_pi
    intro i
    fin_cases i
    · exact (continuous_apply 0).pow 2
    · exact continuous_apply 1
  · intro R
    refine ⟨R+1, fun v hv => ?_⟩
    apply (pi_norm_le_iff_of_nonneg (by linarith [norm_nonneg (oma_square v)])).mpr
    have h0 := (norm_le_pi_norm (oma_square v) 0).trans hv
    have h1 := (norm_le_pi_norm (oma_square v) 1).trans hv
    change ‖v 0 ^ 2‖ ≤ R at h0
    rw [norm_pow] at h0
    change ‖v 1‖ ≤ R at h1
    intro i
    fin_cases i
    · change ‖v 0‖ ≤ R+1
      nlinarith [sq_nonneg (‖v 0‖ - 1)]
    · exact h1.trans (by linarith)

lemma oma_square_eq_zero (v : Fin 2 → ℂ) : oma_square v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    change v 0 ^ 2 = 0 at h0
    change v 1 = 0 at h1
    funext i
    fin_cases i
    · exact eq_zero_of_pow_eq_zero h0
    · exact h1
  · rintro rfl
    funext i
    fin_cases i <;> simp [oma_square]

lemma oma_square_surj : Surjective oma_square := by
  intro v
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (v 0) (by decide : 0 < 2)
  refine ⟨![x,v 1], funext fun i => ?_⟩
  fin_cases i
  · exact hx
  · rfl

lemma oma_square_fibers (u v : OmaNZ (Fin 2 → ℂ)) :
    toWeightedProj u = toWeightedProj v ↔
      Quotient.mk (projectivizationSetoid ℂ (Fin 2 → ℂ))
        (oma_puncture oma_square oma_square_eq_zero u) =
      Quotient.mk (projectivizationSetoid ℂ (Fin 2 → ℂ))
        (oma_puncture oma_square oma_square_eq_zero v) := by
  rw [oma_weight_eq, Quotient.eq'']
  change (∃ c : ℂˣ, wsmul (c : ℂ) v.1 = u.1) ↔
    (∃ d : ℂˣ, (d : ℂ) • oma_square v.1 = oma_square u.1)
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c^2,funext fun i => ?_⟩
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    change (c : ℂ)^1 * v.1 0 = u.1 0 at h0
    change (c : ℂ)^2 * v.1 1 = u.1 1 at h1
    fin_cases i
    · change (↑(c^2) : ℂ) * v.1 0 ^ 2 = u.1 0 ^ 2
      rw [Units.val_pow_eq_pow_val, ← mul_pow, ← h0, pow_one]
    · exact h1
  · rintro ⟨d,hd⟩
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (d : ℂ) (by decide : 0 < 2)
    have h0 := congrFun hd 0
    have h1 := congrFun hd 1
    change (d : ℂ) * v.1 0 ^ 2 = u.1 0 ^ 2 at h0
    change (d : ℂ) * v.1 1 = u.1 1 at h1
    rw [← ha, ← mul_pow] at h0
    have ha0 : a ≠ 0 := by
      intro h
      exact d.ne_zero (by simpa [h] using ha.symm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h0 with h | h
    · refine ⟨Units.mk0 a ha0, funext fun i => ?_⟩
      fin_cases i
      · simpa [wsmul] using h
      · change a^2 * v.1 1 = u.1 1
        rw [ha, h1]
    · refine ⟨Units.mk0 (-a) (neg_ne_zero.mpr ha0), funext fun i => ?_⟩
      fin_cases i
      · simpa [wsmul, neg_mul] using congrArg (fun z : ℂ => -z) h
      · change (-a)^2 * v.1 1 = u.1 1
        rw [neg_sq, ha, h1]

lemma oma_dim_one : Nonempty (ProjSymQuot 1 ≃ₜ ProjSpace 1) := by
  obtain ⟨e,_⟩ := oma_esymm_homeo 1
  have hq := (oma_projQuotient 1).comp
    (oma_puncture_quotient oma_square_proper oma_square_surj oma_square_eq_zero)
  exact ⟨e.trans (oma_homeo (oma_weightQuotient 1) hq oma_square_fibers)⟩

end

theorem OMA.solution : type_of% @OMA.S_mo_428874.main := by
  exact ⟨oma_esymm_homeo, oma_grading, oma_torus, oma_dim_one⟩
