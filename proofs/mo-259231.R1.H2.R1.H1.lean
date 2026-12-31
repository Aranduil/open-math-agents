import OMAReductions.R_mo_259231_R1_H2_R1

namespace OMA_mo_259231_H1

open OMA.S_mo_259231 (regularInvariants)

def HasSolution (G : Type*) [Group G] [Fintype G] : Prop :=
  ∃ (e : Fin (Fintype.card G) → regularInvariants G) (φ : regularInvariants G →ₐ[ℚ] ℚ),
    (∀ j, (e j : MvPolynomial G ℚ) = MvPolynomial.esymm G ℚ (j.val + 1)) ∧
    Irreducible ((Polynomial.X : Polynomial ℚ) ^ Fintype.card G +
      ∑ j : Fin (Fintype.card G),
        Polynomial.monomial j.rev.val ((-1) ^ (j.val + 1) * φ (e j)))

lemma esymm_mem_regularInvariants (G : Type*) [Group G] [Fintype G] (k : ℕ) :
    MvPolynomial.esymm G ℚ k ∈ regularInvariants G := by
  apply Algebra.mem_iInf.mpr
  intro b
  exact MvPolynomial.esymm_isSymmetric G ℚ k (Equiv.mulLeft b)

lemma hasSolution_of_mulEquiv {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (u : G ≃* H) (hH : HasSolution H) : HasSolution G := by
  obtain ⟨eH, φH, heH, hirrH⟩ := hH
  let r : MvPolynomial G ℚ →ₐ[ℚ] MvPolynomial H ℚ := MvPolynomial.rename u.toEquiv
  have hm : ∀ f : regularInvariants G, r (f : MvPolynomial G ℚ) ∈ regularInvariants H := by
    intro f
    apply Algebra.mem_iInf.mpr
    intro b
    have hcomm : (MvPolynomial.rename (Equiv.mulLeft b)).comp r =
        r.comp (MvPolynomial.rename (Equiv.mulLeft (u.symm b))) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, r, MvPolynomial.rename_X]
      change MvPolynomial.X (b * u i) = (MvPolynomial.X (u (u.symm b * i)) : MvPolynomial H ℚ)
      rw [map_mul, u.apply_symm_apply]
    have hfix : (MvPolynomial.rename (Equiv.mulLeft (u.symm b))) (f : MvPolynomial G ℚ) = f :=
      Algebra.mem_iInf.mp f.property (u.symm b)
    change (MvPolynomial.rename (Equiv.mulLeft b)) (r (f : MvPolynomial G ℚ)) = r (f : MvPolynomial G ℚ)
    exact (DFunLike.congr_fun hcomm (f : MvPolynomial G ℚ)).trans (congrArg r hfix)
  let ρ : regularInvariants G →ₐ[ℚ] regularInvariants H :=
    (r.comp (regularInvariants G).val).codRestrict (regularInvariants H) hm
  let eG : Fin (Fintype.card G) → regularInvariants G :=
    fun j => ⟨MvPolynomial.esymm G ℚ (j.val + 1), esymm_mem_regularInvariants G (j.val + 1)⟩
  let φG : regularInvariants G →ₐ[ℚ] ℚ := φH.comp ρ
  have hcard : Fintype.card G = Fintype.card H := Fintype.card_congr u.toEquiv
  refine ⟨eG, φG, fun _ => rfl, ?_⟩
  have hcast :
      (Polynomial.X : Polynomial ℚ) ^ Fintype.card G +
        ∑ j : Fin (Fintype.card G),
          Polynomial.monomial j.rev.val ((-1) ^ (j.val + 1) * φG (eG j)) =
      (Polynomial.X : Polynomial ℚ) ^ Fintype.card H +
        ∑ j : Fin (Fintype.card H),
          Polynomial.monomial j.rev.val ((-1) ^ (j.val + 1) * φH (eH j)) := by
    congr 1
    · rw [hcard]
    · refine Finset.sum_equiv (finCongr hcard) (by simp) fun j _ => ?_
      have hrev : j.rev.val = (finCongr hcard j).rev.val := by
        simp [Fin.rev, hcard]
      have hval : j.val = (finCongr hcard j).val := rfl
      have heq : ρ (eG j) = eH (finCongr hcard j) := by
        apply Subtype.ext
        change MvPolynomial.rename u.toEquiv (MvPolynomial.esymm G ℚ (j.val + 1)) =
          (eH (finCongr hcard j) : MvPolynomial H ℚ)
        rw [MvPolynomial.rename_esymm, heH, hval]
      rw [hrev, hval]
      change Polynomial.monomial (finCongr hcard j).rev.val
          ((-1) ^ ((finCongr hcard j).val + 1) * φH (ρ (eG j))) = _
      rw [heq]
  rw [hcast]
  exact hirrH

lemma finrank_rat_eq {M : Type*} [AddCommGroup M] (m₁ m₂ : Module ℚ M) :
    @Module.finrank ℚ M _ _ m₁ = @Module.finrank ℚ M _ _ m₂ := by
  have h : m₁ = m₂ := Subsingleton.elim m₁ m₂
  cases h; rfl

noncomputable def algEquivOfAlgHom {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (f : K →ₐ[ℚ] K) : K ≃ₐ[ℚ] K :=
  have hinj : Function.Injective f.toLinearMap := f.injective
  AlgEquiv.ofBijective f ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

lemma multiset_esymm_map_eq_aeval_esymm {G : Type*} [Fintype G] {K : Type*} [CommRing K]
    [Algebra ℚ K] (x : G → K) (k : ℕ) :
    ((Finset.univ : Finset G).val.map x).esymm k =
      MvPolynomial.aeval x (MvPolynomial.esymm G ℚ k) := by
  classical
  rw [MvPolynomial.esymm_eq_sum_subtype, map_sum]
  simp only [map_prod, MvPolynomial.aeval_X]
  rw [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map]
  change (Multiset.map (fun s : Multiset G => (s.map x).prod)
      ((Finset.univ : Finset G).val.powersetCard k)).sum =
    ∑ t : {s : Finset G // s.card = k}, ∏ i ∈ t.val, x i
  have hp : (Finset.univ : Finset G).val.powersetCard k =
      ((Finset.univ : Finset G).powersetCard k).val.map Finset.val := by
    refine (Multiset.Nodup.ext
      (Multiset.Nodup.powersetCard (Finset.univ : Finset G).nodup)
      (Multiset.Nodup.map (fun a b h => Finset.val_injective h)
        ((Finset.univ : Finset G).powersetCard k).nodup)).mpr ?_
    intro s
    rw [Multiset.mem_powersetCard, Multiset.mem_map]
    constructor
    · rintro ⟨hs_le, hs_card⟩
      have hs_nd : s.Nodup := Multiset.nodup_of_le hs_le (Finset.univ : Finset G).nodup
      refine ⟨⟨s, hs_nd⟩, ?_, rfl⟩
      change ⟨s, hs_nd⟩ ∈ (Finset.univ : Finset G).powersetCard k
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hs_card⟩
    · rintro ⟨t, ht, rfl⟩
      change t ∈ (Finset.univ : Finset G).powersetCard k at ht
      rw [Finset.mem_powersetCard] at ht
      exact ⟨Finset.val_le_iff.mpr ht.1, ht.2⟩
  rw [hp, Multiset.map_map]
  change ∑ s ∈ (Finset.univ : Finset G).powersetCard k, ∏ i ∈ s, x i =
    ∑ t : {s : Finset G // s.card = k}, ∏ i ∈ t.val, x i
  exact Finset.sum_subtype ((Finset.univ : Finset G).powersetCard k)
    (p := fun s : Finset G => s.card = k)
    (fun s => by simp) (fun s => ∏ i ∈ s, x i)

lemma hasSolution_of_galois {G : Type*} [Group G] [Fintype G]
    (K : Type*) [Field K] [Algebra ℚ K]
    (hdim : Module.finrank ℚ K = Fintype.card G)
    (ρ : G →* (K ≃ₐ[ℚ] K)) (hρ : Function.Injective ρ) : HasSolution G := by
  classical
  have : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by rw [hdim]; exact Fintype.card_pos)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  let x : G → K := fun g => ρ g α
  have hx_inj : Function.Injective x := by
    intro g h hgh
    have hfix : ρ (h⁻¹ * g) α = α := by
      rw [map_mul, AlgEquiv.mul_apply, map_inv]
      exact (ρ h).injective (by simp [x] at hgh ⊢; exact hgh)
    have htop : ∀ y : K, ρ (h⁻¹ * g) y = y := by
      intro y
      have hy : y ∈ (IntermediateField.adjoin ℚ {α} : IntermediateField ℚ K) := by
        rw [hα]; trivial
      have hle : IntermediateField.adjoin ℚ {α} ≤
          IntermediateField.fixedField (Subgroup.zpowers (ρ (h⁻¹ * g))) := by
        rw [IntermediateField.adjoin_le_iff]
        intro a ha
        rw [Set.mem_singleton_iff] at ha
        subst a
        rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
        rintro f ⟨k, rfl⟩
        dsimp only
        induction k using Int.induction_on with
        | zero => simp
        | succ n ih =>
          rw [zpow_add_one, AlgEquiv.mul_apply, hfix, ih]
        | pred n ih =>
          rw [zpow_sub_one, AlgEquiv.mul_apply]
          have hinv : (ρ (h⁻¹ * g))⁻¹ α = α := by
            conv_lhs => rw [← hfix]
            rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
          rw [hinv, ih]
      have hy' := hle hy
      rw [IntermediateField.mem_fixedField_iff] at hy'
      exact hy' (ρ (h⁻¹ * g)) (Subgroup.mem_zpowers _)
    have h1 : ρ (h⁻¹ * g) = 1 := AlgEquiv.ext htop
    have h2 : h⁻¹ * g = 1 := hρ (by simpa using h1)
    exact (inv_mul_eq_one.mp h2).symm
  have hfixed_bot : IntermediateField.fixedField ρ.range = ⊥ := by
    rw [← IntermediateField.finrank_eq_one_iff]
    have hcard_range : Nat.card ρ.range = Fintype.card G := by
      have e : G ≃ ρ.range := Equiv.ofBijective (fun g => ⟨ρ g, g, rfl⟩)
        ⟨fun a b h => hρ (congrArg Subtype.val h), fun ⟨y, g, hg⟩ => ⟨g, Subtype.ext hg⟩⟩
      rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
    have hfk : Module.finrank (IntermediateField.fixedField ρ.range) K = Fintype.card G := by
      rw [IntermediateField.finrank_fixedField_eq_card, hcard_range]
    have hmul := Module.finrank_mul_finrank ℚ (IntermediateField.fixedField ρ.range) K
    rw [hfk, hdim] at hmul
    have hpos : 0 < Fintype.card G := Fintype.card_pos
    nlinarith
  let ev : MvPolynomial G ℚ →ₐ[ℚ] K := MvPolynomial.aeval x
  have hev_mem : ∀ p : regularInvariants G, ev (p : MvPolynomial G ℚ) ∈ Set.range (algebraMap ℚ K) := by
    intro p
    rw [← IntermediateField.mem_bot, ← hfixed_bot, IntermediateField.mem_fixedField_iff]
    rintro _ ⟨b, rfl⟩
    have hcomm : (ρ b).toAlgHom.comp ev = ev.comp (MvPolynomial.rename (Equiv.mulLeft b)) := by
      apply MvPolynomial.algHom_ext
      intro g
      simp [ev, x, map_mul]
    have hfix : (MvPolynomial.rename (Equiv.mulLeft b)) (p : MvPolynomial G ℚ) = p :=
      Algebra.mem_iInf.mp p.property b
    exact (DFunLike.congr_fun hcomm (p : MvPolynomial G ℚ)).trans (congrArg ev hfix)
  let φ_fn : regularInvariants G → ℚ := fun p => Classical.choose (hev_mem p)
  have hφ_spec : ∀ p : regularInvariants G, algebraMap ℚ K (φ_fn p) = ev (p : MvPolynomial G ℚ) :=
    fun p => Classical.choose_spec (hev_mem p)
  have hinj : Function.Injective (algebraMap ℚ K) := (algebraMap ℚ K).injective
  let φ : regularInvariants G →ₐ[ℚ] ℚ :=
    { toFun := φ_fn
      map_one' := hinj (by rw [hφ_spec, map_one, Subalgebra.coe_one, map_one])
      map_mul' := fun a b => hinj (by rw [hφ_spec, map_mul, hφ_spec, hφ_spec, Subalgebra.coe_mul, map_mul])
      map_zero' := hinj (by rw [hφ_spec, map_zero, Subalgebra.coe_zero, map_zero])
      map_add' := fun a b => hinj (by rw [hφ_spec, map_add, hφ_spec, hφ_spec, Subalgebra.coe_add, map_add])
      commutes' := fun r => hinj (by
        rw [hφ_spec]
        change ev (algebraMap ℚ (MvPolynomial G ℚ) r) = algebraMap ℚ K r
        exact ev.commutes r) }
  let e : Fin (Fintype.card G) → regularInvariants G :=
    fun j => ⟨MvPolynomial.esymm G ℚ (j.val + 1), esymm_mem_regularInvariants G (j.val + 1)⟩
  refine ⟨e, φ, fun _ => rfl, ?_⟩
  let Q : Polynomial ℚ := (Polynomial.X : Polynomial ℚ) ^ Fintype.card G +
    ∑ j : Fin (Fintype.card G),
      Polynomial.monomial j.rev.val ((-1) ^ (j.val + 1) * φ (e j))
  change Irreducible Q
  have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have hQ_eq : Q = minpoly ℚ α := by
    apply Polynomial.map_injective (algebraMap ℚ K) hinj
    let s : Multiset K := (Finset.univ : Finset G).val.map x
    have hs_card : s.card = Fintype.card G := by simp [s]
    have hQ_map : Q.map (algebraMap ℚ K) = (s.map (fun t => Polynomial.X - Polynomial.C t)).prod := by
      ext k
      rw [Polynomial.coeff_map]
      by_cases hkn : k ≤ Fintype.card G
      · rw [Multiset.prod_X_sub_C_coeff s (by rw [hs_card]; exact hkn)]
        rw [hs_card]
        by_cases hkeq : k = Fintype.card G
        · subst hkeq
          simp only [Q, Polynomial.coeff_add, Polynomial.coeff_X_pow_self,
            Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Nat.sub_self, pow_zero,
            map_add, map_one]
          have hsum0 : ∑ j : Fin (Fintype.card G),
              (if j.rev.val = Fintype.card G then (-1 : ℚ) ^ (j.val + 1) * φ (e j) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro j _
            rw [if_neg (ne_of_lt j.rev.isLt)]
          rw [hsum0, map_zero, add_zero]
          simp [Multiset.esymm]
        · have hklt : k < Fintype.card G := lt_of_le_of_ne hkn hkeq
          let j0 : Fin (Fintype.card G) := ⟨Fintype.card G - 1 - k, by omega⟩
          have hj0_rev : j0.rev.val = k := by simp [j0, Fin.rev]; omega
          have hj0_val : j0.val + 1 = Fintype.card G - k := by simp [j0]; omega
          simp only [Q, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg hkeq, zero_add,
            Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
          rw [Finset.sum_eq_single j0]
          · rw [if_pos hj0_rev, map_mul, map_pow, map_neg, map_one]
            change (-1 : K) ^ (j0.val + 1) * algebraMap ℚ K (φ_fn (e j0)) = _
            rw [hφ_spec, hj0_val]
            congr 1
            change ev (MvPolynomial.esymm G ℚ (j0.val + 1)) = s.esymm (Fintype.card G - k)
            rw [hj0_val]
            exact (multiset_esymm_map_eq_aeval_esymm x (Fintype.card G - k)).symm
          · intro j _ hjne
            rw [if_neg]
            intro heq
            apply hjne
            apply Fin.ext
            have := congrArg Fin.val (show j.rev = j0.rev from Fin.ext (heq.trans hj0_rev.symm))
            simp [Fin.rev] at this
            omega
          · intro hmem; exact absurd (Finset.mem_univ j0) hmem
      · have hkgt : Fintype.card G < k := lt_of_not_ge hkn
        have hdeg1 : (s.map (fun t => Polynomial.X - Polynomial.C t)).prod.natDegree = Fintype.card G := by
          rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, hs_card]
        have hrhs : (s.map (fun t => Polynomial.X - Polynomial.C t)).prod.coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg1]; exact hkgt)
        rw [hrhs]
        simp only [Q, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (ne_of_gt hkgt), zero_add,
          Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        have hsum0 : ∑ j : Fin (Fintype.card G),
            (if j.rev.val = k then (-1 : ℚ) ^ (j.val + 1) * φ (e j) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          rw [if_neg (by omega)]
        rw [hsum0, map_zero]
    have hmin_map : (minpoly ℚ α).map (algebraMap ℚ K) =
        (s.map (fun t => Polynomial.X - Polynomial.C t)).prod := by
      let P : Polynomial K := (minpoly ℚ α).map (algebraMap ℚ K)
      have hP_monic : P.Monic := (minpoly.monic hint).map (algebraMap ℚ K)
      have hP_deg : P.natDegree = Fintype.card G := by
        rw [Polynomial.natDegree_map_eq_of_injective hinj]
        have hd := IntermediateField.adjoin.finrank hint
        rw [hα] at hd
        have htop_dim : Module.finrank ℚ (⊤ : IntermediateField ℚ K) = Module.finrank ℚ K := by
          let eTop : (⊤ : IntermediateField ℚ K) ≃ₗ[ℚ] K :=
            { toFun := Subtype.val
              invFun := fun y => ⟨y, trivial⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          exact LinearEquiv.finrank_eq eTop
        rw [htop_dim, hdim] at hd
        exact hd.symm
      have hs_nodup : s.Nodup := Multiset.Nodup.map hx_inj (Finset.univ : Finset G).nodup
      have hs_sub : ∀ t ∈ s, t ∈ P.roots := by
        intro t ht
        rw [Polynomial.mem_roots hP_monic.ne_zero, Polynomial.IsRoot.def]
        obtain ⟨g, _, rfl⟩ := Multiset.mem_map.mp ht
        change Polynomial.eval (ρ g α) ((minpoly ℚ α).map (algebraMap ℚ K)) = 0
        rw [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply,
          minpoly.aeval, map_zero]
      have hs_le : s ≤ P.roots := (Multiset.le_iff_subset hs_nodup).mpr hs_sub
      have hroots_card : P.roots.card = P.natDegree := by
        have h1 : Fintype.card G ≤ P.roots.card := by
          rw [← hs_card]; exact Multiset.card_le_card hs_le
        have h2 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
        omega
      have hs_eq : s = P.roots := Multiset.eq_of_le_of_card_le hs_le (by rw [hroots_card, hP_deg, hs_card])
      rw [hs_eq]
      exact (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP_monic hroots_card).symm
    exact hQ_map.trans hmin_map.symm
  rw [hQ_eq]
  exact minpoly.irreducible hint

-- Section 2: Galois quotients and cyclotomic abelian groups

lemma hasSolution_of_galois_quotient {Γ G : Type*} [Group Γ] [Fintype Γ] [Group G] [Fintype G]
    (L : Type*) [Field L] [Algebra ℚ L]
    (hdim : Module.finrank ℚ L = Fintype.card Γ)
    (ρ : Γ →* (L ≃ₐ[ℚ] L)) (hρ : Function.Injective ρ)
    (π : Γ →* G) (hπ : Function.Surjective π) : HasSolution G := by
  classical
  have : FiniteDimensional ℚ L := Module.finite_of_finrank_pos (by rw [hdim]; exact Fintype.card_pos)
  let N : Subgroup Γ := π.ker
  let H : Subgroup (L ≃ₐ[ℚ] L) := N.map ρ
  let K : IntermediateField ℚ L := IntermediateField.fixedField H
  have hcard_H : Nat.card H = Nat.card N := by
    have e : N ≃ H := Equiv.ofBijective
      (fun n => ⟨ρ n.1, n.1, n.2, rfl⟩)
      ⟨fun a b h => Subtype.ext (hρ (congrArg Subtype.val h)),
       fun ⟨y, n, hn, hy⟩ => ⟨⟨n, hn⟩, Subtype.ext hy⟩⟩
    exact (Nat.card_congr e).symm
  have hdim_KL : Module.finrank K L = Nat.card N := by
    rw [IntermediateField.finrank_fixedField_eq_card, hcard_H]
  have hdim_K : Module.finrank ℚ K = Fintype.card G := by
    have hmul := Module.finrank_mul_finrank ℚ K L
    rw [hdim_KL, hdim] at hmul
    have hq : Γ ⧸ N ≃* G := QuotientGroup.quotientKerEquivOfSurjective π hπ
    have hlag : Fintype.card G * Nat.card N = Fintype.card Γ := by
      have h1 := Subgroup.card_mul_index N
      rw [Subgroup.index_eq_card, Nat.card_congr hq.toEquiv,
        Nat.card_eq_fintype_card (α := G), Nat.card_eq_fintype_card (α := Γ)] at h1
      linarith
    have hpos : 0 < Nat.card N := Nat.card_pos
    nlinarith
  have hdim_K' : @Module.finrank ℚ K _ _ (DivisionRing.toRatAlgebra (R := K)).toModule = Fintype.card G := by
    rw [finrank_rat_eq _ _]
    exact hdim_K
  have hfd_K : @FiniteDimensional ℚ K _ _ (DivisionRing.toRatAlgebra (R := K)).toModule := by
    have hfd_orig : FiniteDimensional ℚ K :=
      Module.finite_of_finrank_pos (by rw [hdim_K]; exact Fintype.card_pos)
    convert hfd_orig; exact Subsingleton.elim _ _
  have hpres : ∀ γ : Γ, ∀ x : K, ρ γ (x : L) ∈ K := by
    intro γ x
    rw [IntermediateField.mem_fixedField_iff]
    rintro _ ⟨n, hn, rfl⟩
    have hn' : γ⁻¹ * n * γ ∈ N := by
      change π (γ⁻¹ * n * γ) = 1
      have hpn : π n = 1 := hn
      simp [map_mul, map_inv, hpn]
    have hx := (IntermediateField.mem_fixedField_iff H (x : L)).mp x.2 (ρ (γ⁻¹ * n * γ))
      ⟨γ⁻¹ * n * γ, hn', rfl⟩
    calc (ρ n) ((ρ γ) (x : L)) = (ρ (n * γ)) (x : L) := by rw [map_mul]; rfl
      _ = (ρ (γ * (γ⁻¹ * n * γ))) (x : L) := by group
      _ = (ρ γ) ((ρ (γ⁻¹ * n * γ)) (x : L)) := by rw [map_mul]; rfl
      _ = (ρ γ) (x : L) := by rw [hx]
  let restrictHom (γ : Γ) : (K : Type _) →ₐ[ℚ] (K : Type _) :=
    { toFun := fun x => ⟨ρ γ (x : L), hpres γ x⟩
      map_one' := Subtype.ext (map_one (ρ γ))
      map_mul' := fun a b => Subtype.ext (map_mul (ρ γ) a.1 b.1)
      map_zero' := Subtype.ext (map_zero (ρ γ))
      map_add' := fun a b => Subtype.ext (map_add (ρ γ) a.1 b.1)
      commutes' := fun r => Subtype.ext (by
        change (ρ γ) (K.toSubfield.subtype (r : K)) = K.toSubfield.subtype (r : K)
        rw [map_ratCast]
        exact map_ratCast (ρ γ).toRingHom r) }
  let σ : Γ →* ((K : Type _) ≃ₐ[ℚ] (K : Type _)) :=
    { toFun := fun γ => @algEquivOfAlgHom K _ _ hfd_K (restrictHom γ)
      map_one' := by
        ext x
        simp [algEquivOfAlgHom, restrictHom]
      map_mul' := fun a b => by
        ext x
        change (ρ (a * b)) (x : L) = (ρ a) ((ρ b) (x : L))
        rw [map_mul]; rfl }
  have hσ_apply : ∀ (γ : Γ) (x : K), ((σ γ x : K) : L) = ρ γ (x : L) := fun _ _ => rfl
  have hker : σ.ker = N := by
    apply le_antisymm
    · let H' : Subgroup (L ≃ₐ[ℚ] L) := σ.ker.map ρ
      have hHle : H ≤ H' := by
        intro f hf
        obtain ⟨n, hn, rfl⟩ := hf
        refine ⟨n, ?_, rfl⟩
        change σ n = 1
        ext x
        rw [hσ_apply]
        exact (IntermediateField.mem_fixedField_iff H (x : L)).mp x.2 (ρ n) ⟨n, hn, rfl⟩
      have hKle : K ≤ IntermediateField.fixedField H' := by
        intro x hx
        rw [IntermediateField.mem_fixedField_iff]
        rintro _ ⟨γ, hγ, rfl⟩
        have h1 : σ γ ⟨x, hx⟩ = ⟨x, hx⟩ := by
          have : σ γ = 1 := hγ
          rw [this]; rfl
        simpa [hσ_apply] using congrArg Subtype.val h1
      have hdim_le : Module.finrank (IntermediateField.fixedField H') L ≤ Module.finrank K L := by
        have h1 := Module.finrank_mul_finrank ℚ K L
        have h2 := Module.finrank_mul_finrank ℚ (IntermediateField.fixedField H') L
        have h3 : Module.finrank ℚ K ≤ Module.finrank ℚ (IntermediateField.fixedField H') :=
          Submodule.finrank_mono (show K.toSubmodule ≤ (IntermediateField.fixedField H').toSubmodule from hKle)
        have hpos1 : 0 < Module.finrank ℚ K := by rw [hdim_K]; exact Fintype.card_pos
        nlinarith
      rw [IntermediateField.finrank_fixedField_eq_card, IntermediateField.finrank_fixedField_eq_card] at hdim_le
      have hHeq : H = H' := by
        apply Subgroup.eq_of_le_of_card_ge hHle
        exact hdim_le
      intro γ hγ
      have hmem : ρ γ ∈ H := by rw [hHeq]; exact ⟨γ, hγ, rfl⟩
      obtain ⟨n, hn, hne⟩ := hmem
      rwa [← hρ hne]
    · intro n hn
      change σ n = 1
      ext x
      rw [hσ_apply]
      exact (IntermediateField.mem_fixedField_iff H (x : L)).mp x.2 (ρ n) ⟨n, hn, rfl⟩
  let q : Γ ⧸ N ≃* G := QuotientGroup.quotientKerEquivOfSurjective π hπ
  let σbar : Γ ⧸ N →* ((K : Type _) ≃ₐ[ℚ] (K : Type _)) :=
    QuotientGroup.lift N σ (fun n hn => by rw [← hker] at hn; exact hn)
  have hσbar_inj : Function.Injective σbar := by
    rw [injective_iff_map_eq_one]
    intro a ha
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective a
    change σ γ = 1 at ha
    have hγN : γ ∈ N := by rw [← hker]; exact ha
    exact (QuotientGroup.eq_one_iff γ).mpr hγN
  exact hasSolution_of_galois (K : Type _) hdim_K' (σbar.comp q.symm.toMonoidHom)
    (hσbar_inj.comp q.symm.injective)

lemma hasSolution_of_surj_zmod_units (m : ℕ) [NeZero m] {G : Type*} [Group G] [Fintype G]
    (π : (ZMod m)ˣ →* G) (hπ : Function.Surjective π) : HasSolution G := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have : NeZero (m : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne m)⟩
  have : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  have hirr : Irreducible (Polynomial.cyclotomic m ℚ) := Polynomial.cyclotomic.irreducible_rat hm
  have hdim : Module.finrank ℚ (CyclotomicField m ℚ) = Fintype.card (ZMod m)ˣ := by
    rw [IsCyclotomicExtension.finrank (CyclotomicField m ℚ) hirr, ZMod.card_units_eq_totient]
  let e : (CyclotomicField m ℚ ≃ₐ[ℚ] CyclotomicField m ℚ) ≃* (ZMod m)ˣ :=
    IsCyclotomicExtension.autEquivPow (CyclotomicField m ℚ) hirr
  exact hasSolution_of_galois_quotient (CyclotomicField m ℚ) hdim e.symm.toMonoidHom e.symm.injective π hπ

lemma exists_surj_zmod_prime_to_cyclic (p d : ℕ) [Fact p.Prime] [NeZero d]
    (hd : d ∣ p - 1) :
    ∃ π : (ZMod p)ˣ →* Multiplicative (ZMod d), Function.Surjective π := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [← hcard, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hg]
  have hcard_pos : 0 < p - 1 := by have := hp.two_le; omega
  have : NeZero (p - 1) := ⟨Nat.ne_of_gt hcard_pos⟩
  let e1 : Multiplicative (ZMod (p - 1)) →* (ZMod p)ˣ :=
    { toFun := fun a => g ^ (a.toAdd.val)
      map_one' := by simp
      map_mul' := fun a b => by
        change g ^ ((a.toAdd + b.toAdd).val) = g ^ a.toAdd.val * g ^ b.toAdd.val
        rw [← pow_add, ZMod.val_add, pow_eq_pow_iff_modEq]
        rw [hord]
        exact Nat.mod_modEq _ _ }
  have he1_bij : Function.Bijective e1 := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · intro a b hab
      change g ^ a.toAdd.val = g ^ b.toAdd.val at hab
      rw [pow_eq_pow_iff_modEq, hord] at hab
      have h1 : a.toAdd.val = b.toAdd.val := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt a.toAdd.val_lt, Nat.mod_eq_of_lt b.toAdd.val_lt] at hab
        exact hab
      exact Multiplicative.toAdd.injective (ZMod.val_injective (p - 1) h1)
    · rw [Fintype.card_multiplicative, ZMod.card, hcard]
  let eq1 : (ZMod p)ˣ ≃* Multiplicative (ZMod (p - 1)) := (MulEquiv.ofBijective e1 he1_bij).symm
  let castM : Multiplicative (ZMod (p - 1)) →* Multiplicative (ZMod d) :=
    AddMonoidHom.toMultiplicative (ZMod.castHom hd (ZMod d)).toAddMonoidHom
  refine ⟨castM.comp eq1.toMonoidHom, ?_⟩
  have hsurj : Function.Surjective castM := by
    intro y
    refine ⟨Multiplicative.ofAdd (y.toAdd.val : ZMod (p - 1)), ?_⟩
    apply Multiplicative.toAdd.injective
    change (ZMod.castHom hd (ZMod d)) (y.toAdd.val : ZMod (p - 1)) = y.toAdd
    rw [map_natCast, ZMod.natCast_zmod_val]
  exact hsurj.comp eq1.surjective

lemma exists_surj_prod_of_coprime {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hcop : Nat.Coprime m₁ m₂)
    {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (h₁ : ∃ π₁ : (ZMod m₁)ˣ →* G₁, Function.Surjective π₁)
    (h₂ : ∃ π₂ : (ZMod m₂)ˣ →* G₂, Function.Surjective π₂) :
    ∃ π : (ZMod (m₁ * m₂))ˣ →* G₁ × G₂, Function.Surjective π := by
  obtain ⟨π₁, hπ₁⟩ := h₁
  obtain ⟨π₂, hπ₂⟩ := h₂
  let crt : (ZMod (m₁ * m₂))ˣ ≃* (ZMod m₁)ˣ × (ZMod m₂)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
  refine ⟨(MonoidHom.prodMap π₁ π₂).comp crt.toMonoidHom, ?_⟩
  exact (hπ₁.prodMap hπ₂).comp crt.surjective

lemma hasSolution_cyclic_of_prime_dvd (p d : ℕ) [Fact p.Prime] [NeZero d] (hd : d ∣ p - 1) :
    HasSolution (Multiplicative (ZMod d)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨π, hπ⟩ := exists_surj_zmod_prime_to_cyclic p d hd
  exact hasSolution_of_surj_zmod_units p π hπ

lemma hasSolution_C1 : HasSolution (Multiplicative (ZMod 1)) :=
  hasSolution_of_surj_zmod_units 1 (1 : (ZMod 1)ˣ →* Multiplicative (ZMod 1))
    (fun _ => ⟨1, Subsingleton.elim _ _⟩)

lemma hasSolution_C3 : HasSolution (Multiplicative (ZMod 3)) :=
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  hasSolution_cyclic_of_prime_dvd 7 3 (by decide)

lemma hasSolution_C4 : HasSolution (Multiplicative (ZMod 4)) :=
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  hasSolution_cyclic_of_prime_dvd 5 4 (by decide)

lemma hasSolution_C5 : HasSolution (Multiplicative (ZMod 5)) :=
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  hasSolution_cyclic_of_prime_dvd 11 5 (by decide)

lemma hasSolution_C6 : HasSolution (Multiplicative (ZMod 6)) :=
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  hasSolution_cyclic_of_prime_dvd 7 6 (by decide)

lemma hasSolution_C7 : HasSolution (Multiplicative (ZMod 7)) :=
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  hasSolution_cyclic_of_prime_dvd 29 7 (by decide)

lemma hasSolution_C8 : HasSolution (Multiplicative (ZMod 8)) :=
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  hasSolution_cyclic_of_prime_dvd 17 8 (by decide)

lemma hasSolution_C9 : HasSolution (Multiplicative (ZMod 9)) :=
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  hasSolution_cyclic_of_prime_dvd 19 9 (by decide)

lemma hasSolution_C10 : HasSolution (Multiplicative (ZMod 10)) :=
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  hasSolution_cyclic_of_prime_dvd 11 10 (by decide)

lemma hasSolution_C2_C2 : HasSolution (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨π, hπ⟩ := exists_surj_prod_of_coprime (m₁ := 3) (m₂ := 5) (by decide)
    (exists_surj_zmod_prime_to_cyclic 3 2 (by decide))
    (exists_surj_zmod_prime_to_cyclic 5 2 (by decide))
  exact hasSolution_of_surj_zmod_units (3 * 5) π hπ

lemma hasSolution_C4_C2 : HasSolution (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨π, hπ⟩ := exists_surj_prod_of_coprime (m₁ := 5) (m₂ := 3) (by decide)
    (exists_surj_zmod_prime_to_cyclic 5 4 (by decide))
    (exists_surj_zmod_prime_to_cyclic 3 2 (by decide))
  exact hasSolution_of_surj_zmod_units (5 * 3) π hπ

lemma hasSolution_C2_C2_C2 :
    HasSolution ((Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) × Multiplicative (ZMod 2)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h1 := exists_surj_prod_of_coprime (m₁ := 3) (m₂ := 5) (by decide)
    (exists_surj_zmod_prime_to_cyclic 3 2 (by decide))
    (exists_surj_zmod_prime_to_cyclic 5 2 (by decide))
  obtain ⟨π, hπ⟩ := exists_surj_prod_of_coprime (m₁ := 3 * 5) (m₂ := 7) (by decide) h1
    (exists_surj_zmod_prime_to_cyclic 7 2 (by decide))
  exact hasSolution_of_surj_zmod_units ((3 * 5) * 7) π hπ

lemma hasSolution_C3_C3 : HasSolution (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨π, hπ⟩ := exists_surj_prod_of_coprime (m₁ := 7) (m₂ := 13) (by decide)
    (exists_surj_zmod_prime_to_cyclic 7 3 (by decide))
    (exists_surj_zmod_prime_to_cyclic 13 3 (by decide))
  exact hasSolution_of_surj_zmod_units (7 * 13) π hπ

-- Universal group hom builders for DihedralGroup n and QuaternionGroup 2
def dihedralHom (n : ℕ) [NeZero n] {G : Type*} [Group G]
    (r s : G) (hr : r ^ n = 1) (hs : s ^ 2 = 1) (hrel : r * s = s * r⁻¹) :
    DihedralGroup n →* G := by
  have hr_pow : ∀ k : ℕ, r ^ (k % n) = r ^ k := by
    intro k
    have hdiv : k = n * (k / n) + k % n := (Nat.div_add_mod k n).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, hr, one_pow, one_mul]
  have hr_zpow : ∀ a b : ZMod n, r ^ (a + b).val = r ^ a.val * r ^ b.val := by
    intro a b
    rw [ZMod.val_add, hr_pow, pow_add]
  have hr_s : ∀ k : ℕ, r ^ k * s = s * (r⁻¹) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc r ^ (k + 1) * s = r ^ k * (r * s) := by rw [pow_succ, mul_assoc]
        _ = r ^ k * (s * r⁻¹) := by rw [hrel]
        _ = (r ^ k * s) * r⁻¹ := by rw [mul_assoc]
        _ = (s * (r⁻¹) ^ k) * r⁻¹ := by rw [ih]
        _ = s * (r⁻¹) ^ (k + 1) := by rw [pow_succ, mul_assoc]
  have hr_sub : ∀ a b : ZMod n, (r⁻¹) ^ a.val * r ^ b.val = r ^ (b - a).val := by
    intro a b
    have hba : b = a + (b - a) := by ring
    have h1 : r ^ b.val = r ^ a.val * r ^ (b - a).val := by
      conv_lhs => rw [hba]
      exact hr_zpow a (b - a)
    rw [h1, ← mul_assoc, inv_pow, inv_mul_cancel, one_mul]
  refine
    { toFun := fun g => match g with
        | DihedralGroup.r i => r ^ i.val
        | DihedralGroup.sr i => s * r ^ i.val
      map_one' := by
        change r ^ (0 : ZMod n).val = 1
        simp
      map_mul' := fun x y => by
        cases x with
        | r i =>
          cases y with
          | r j =>
            change r ^ (i + j).val = r ^ i.val * r ^ j.val
            exact hr_zpow i j
          | sr j =>
            change s * r ^ (j - i).val = r ^ i.val * (s * r ^ j.val)
            rw [← mul_assoc, hr_s, mul_assoc, hr_sub]
        | sr i =>
          cases y with
          | r j =>
            change s * r ^ (i + j).val = (s * r ^ i.val) * r ^ j.val
            rw [mul_assoc, hr_zpow]
          | sr j =>
            change r ^ (j - i).val = (s * r ^ i.val) * (s * r ^ j.val)
            rw [mul_assoc, ← mul_assoc (r ^ i.val), hr_s, ← mul_assoc s, ← mul_assoc s s,
              ← sq, hs, one_mul, hr_sub] }

lemma dihedralHom_injective_of_prime (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {G : Type*} [Group G]
    (f : DihedralGroup p →* G) (hr : f (DihedralGroup.r 1) ≠ 1) :
    Function.Injective f := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  rw [injective_iff_map_eq_one]
  intro g hg
  cases g with
  | r i =>
    by_contra hi
    have hi0 : i ≠ 0 := by intro h0; subst h0; exact hi rfl
    have hpow : ∀ k : ℕ, f (DihedralGroup.r (k * i)) = 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have : DihedralGroup.r (((k + 1 : ℕ) : ZMod p) * i) =
            DihedralGroup.r ((k : ZMod p) * i) * DihedralGroup.r i := by
          rw [DihedralGroup.r_mul_r]; congr 1; push_cast; ring
        rw [this, map_mul, ih, hg, mul_one]
    have h1 := hpow (i⁻¹ : ZMod p).val
    rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hi0] at h1
    exact hr h1
  | sr i =>
    exfalso
    have h2 : f (DihedralGroup.r 2) = 1 := by
      have hcomm : DihedralGroup.r 2 =
          DihedralGroup.r 1 * DihedralGroup.sr i * (DihedralGroup.r 1)⁻¹ * (DihedralGroup.sr i)⁻¹ := by
        have hinv1 : (DihedralGroup.r (1 : ZMod p))⁻¹ = DihedralGroup.r (-1) := rfl
        have hinv2 : (DihedralGroup.sr i)⁻¹ = DihedralGroup.sr i := by
          rw [inv_eq_iff_mul_eq_one, DihedralGroup.sr_mul_sr, sub_self]; rfl
        rw [hinv1, hinv2, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
        congr 1; ring
      rw [hcomm, map_mul, map_mul, map_mul, map_inv, map_inv, hg]
      simp
    have htwo_ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      have hge : 2 ≤ p := hp_prime.two_le
      omega
    have hpow : ∀ k : ℕ, f (DihedralGroup.r (k * 2)) = 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have : DihedralGroup.r (((k + 1 : ℕ) : ZMod p) * 2) =
            DihedralGroup.r ((k : ZMod p) * 2) * DihedralGroup.r 2 := by
          rw [DihedralGroup.r_mul_r]; congr 1; push_cast; ring
        rw [this, map_mul, ih, h2, mul_one]
    have h1 := hpow ((2 : ZMod p)⁻¹).val
    rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ htwo_ne] at h1
    exact hr h1

lemma dihedralHom_four_injective {G : Type*} [Group G]
    (f : DihedralGroup 4 →* G) (hr2 : f (DihedralGroup.r 2) ≠ 1) :
    Function.Injective f := by
  rw [injective_iff_map_eq_one]
  intro g hg
  cases g with
  | r i =>
    fin_cases i
    · rfl
    · exfalso
      change f (DihedralGroup.r 1) = 1 at hg
      have h : DihedralGroup.r (2 : ZMod 4) = DihedralGroup.r 1 * DihedralGroup.r 1 := by decide
      rw [h, map_mul, hg, mul_one] at hr2; exact hr2 rfl
    · exact absurd hg hr2
    · exfalso
      change f (DihedralGroup.r 3) = 1 at hg
      have h : DihedralGroup.r (2 : ZMod 4) = DihedralGroup.r 3 * DihedralGroup.r 3 := by decide
      rw [h, map_mul, hg, mul_one] at hr2; exact hr2 rfl
  | sr i =>
    exfalso
    have hcomm : DihedralGroup.r (2 : ZMod 4) =
        DihedralGroup.r 1 * DihedralGroup.sr i * (DihedralGroup.r 1)⁻¹ * (DihedralGroup.sr i)⁻¹ := by
      fin_cases i <;> decide
    have h2 : f (DihedralGroup.r 2) = 1 := by
      rw [hcomm, map_mul, map_mul, map_mul, map_inv, map_inv, hg]
      simp
    exact hr2 h2

def quatHom {G : Type*} [Group G]
    (σ τ : G) (hσ4 : σ ^ 4 = 1) (hτ2 : τ ^ 2 = σ ^ 2) (hrel : σ * τ = τ * σ⁻¹) :
    QuaternionGroup 2 →* G := by
  have hσ_pow : ∀ k : ℕ, σ ^ (k % 4) = σ ^ k := by
    intro k
    have hdiv : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, hσ4, one_pow, one_mul]
  have hσ_zpow : ∀ a b : ZMod 4, σ ^ (a + b).val = σ ^ a.val * σ ^ b.val := by
    intro a b
    rw [ZMod.val_add, hσ_pow, pow_add]
  have hσ_τ : ∀ k : ℕ, σ ^ k * τ = τ * (σ⁻¹) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc σ ^ (k + 1) * τ = σ ^ k * (σ * τ) := by rw [pow_succ, mul_assoc]
        _ = σ ^ k * (τ * σ⁻¹) := by rw [hrel]
        _ = (σ ^ k * τ) * σ⁻¹ := by rw [mul_assoc]
        _ = (τ * (σ⁻¹) ^ k) * σ⁻¹ := by rw [ih]
        _ = τ * (σ⁻¹) ^ (k + 1) := by rw [pow_succ, mul_assoc]
  have hσ_sub : ∀ a b : ZMod 4, (σ⁻¹) ^ a.val * σ ^ b.val = σ ^ (b - a).val := by
    intro a b
    have hba : b = a + (b - a) := by ring
    have h1 : σ ^ b.val = σ ^ a.val * σ ^ (b - a).val := by
      conv_lhs => rw [hba]
      exact hσ_zpow a (b - a)
    rw [h1, ← mul_assoc, inv_pow, inv_mul_cancel, one_mul]
  refine
    { toFun := fun g => match g with
        | QuaternionGroup.a i => σ ^ i.val
        | QuaternionGroup.xa i => τ * σ ^ i.val
      map_one' := by
        change σ ^ (0 : ZMod 4).val = 1
        simp
      map_mul' := fun x y => by
        cases x with
        | a i =>
          cases y with
          | a j =>
            change σ ^ (i + j).val = σ ^ i.val * σ ^ j.val
            exact hσ_zpow i j
          | xa j =>
            change τ * σ ^ (j - i).val = σ ^ i.val * (τ * σ ^ j.val)
            rw [← mul_assoc, hσ_τ, mul_assoc, hσ_sub]
        | xa i =>
          cases y with
          | a j =>
            change τ * σ ^ (i + j).val = (τ * σ ^ i.val) * σ ^ j.val
            rw [mul_assoc, hσ_zpow]
          | xa j =>
            change σ ^ ((2 : ZMod 4) + j - i).val = (τ * σ ^ i.val) * (τ * σ ^ j.val)
            have hstep : (τ * σ ^ i.val) * (τ * σ ^ j.val) = σ ^ 2 * σ ^ (j - i).val := by
              calc (τ * σ ^ i.val) * (τ * σ ^ j.val)
                  = τ * ((σ ^ i.val * τ) * σ ^ j.val) := by rw [mul_assoc, mul_assoc]
                _ = τ * ((τ * (σ⁻¹) ^ i.val) * σ ^ j.val) := by rw [hσ_τ]
                _ = (τ * τ) * ((σ⁻¹) ^ i.val * σ ^ j.val) := by rw [mul_assoc, mul_assoc, ← mul_assoc τ τ]
                _ = σ ^ 2 * σ ^ (j - i).val := by rw [← sq, hτ2, hσ_sub]
            rw [hstep]
            have h2 : σ ^ ((2 : ZMod 4) + (j - i)).val = σ ^ 2 * σ ^ (j - i).val :=
              hσ_zpow 2 (j - i)
            rw [← h2]
            congr 1; exact congrArg ZMod.val (add_sub_assoc 2 j i) }

lemma quatHom_injective {G : Type*} [Group G]
    (f : QuaternionGroup 2 →* G) (ha2 : f (QuaternionGroup.a 2) ≠ 1) :
    Function.Injective f := by
  rw [injective_iff_map_eq_one]
  intro g hg
  cases g with
  | a i =>
    fin_cases i
    · rfl
    · exfalso
      change f (QuaternionGroup.a 1) = 1 at hg
      have h : QuaternionGroup.a (2 : ZMod (2 * 2)) = QuaternionGroup.a 1 * QuaternionGroup.a 1 := by decide
      rw [h, map_mul, hg, mul_one] at ha2; exact ha2 rfl
    · exact absurd hg ha2
    · exfalso
      change f (QuaternionGroup.a 3) = 1 at hg
      have h : QuaternionGroup.a (2 : ZMod (2 * 2)) = QuaternionGroup.a 3 * QuaternionGroup.a 3 := by decide
      rw [h, map_mul, hg, mul_one] at ha2; exact ha2 rfl
  | xa i =>
    exfalso
    have h : QuaternionGroup.a (2 : ZMod (2 * 2)) = QuaternionGroup.xa i * QuaternionGroup.xa i := by
      fin_cases i <;> decide
    rw [h, map_mul, hg, mul_one] at ha2; exact ha2 rfl

-- Polynomial & AdjoinRoot helpers

lemma eval₂_X_pow_add_C {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : S) (n : ℕ) (a : R) :
    Polynomial.eval₂ f x (Polynomial.X ^ n + Polynomial.C a) = x ^ n + f a := by
  rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]

lemma eval₂_X_sq_sub_C {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : S) (a : R) :
    Polynomial.eval₂ f x (Polynomial.X ^ 2 - Polynomial.C a) = x ^ 2 - f a := by
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]

lemma charZero_of_ringHom {F E : Type*} [Ring F] [Ring E] [CharZero F]
    (ι : F →+* E) (hι : Function.Injective ι) : CharZero E :=
  ⟨fun a b h => Nat.cast_injective (hι (by simpa [map_natCast] using h))⟩

lemma irred_X_pow_add_C_eisenstein (n : ℕ) (hn : 0 < n) (p : ℕ) (hp : p.Prime)
    (a : ℤ) (hdvd : (p : ℤ) ∣ a) (hndvd : ¬ ((p : ℤ) ^ 2 ∣ a)) :
    Irreducible ((Polynomial.X : Polynomial ℚ) ^ n + Polynomial.C (a : ℚ)) := by
  let fZ : Polynomial ℤ := Polynomial.X ^ n + Polynomial.C a
  have hfZ_monic : fZ.Monic := Polynomial.monic_X_pow_add_C a (Nat.ne_of_gt hn)
  have hfZ_deg : fZ.natDegree = n := Polynomial.natDegree_X_pow_add_C
  have hfZ_irred : Irreducible fZ := by
    let P : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hP_prime : P.IsPrime := (Ideal.span_singleton_prime hp_int.ne_zero).mpr hp_int
    apply Polynomial.irreducible_of_eisenstein_criterion (P := P) hP_prime
    · rw [hfZ_monic.leadingCoeff]
      intro h1
      exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
    · intro k hk
      have hklt : k < n := by
        rw [Polynomial.degree_eq_natDegree hfZ_monic.ne_zero, hfZ_deg] at hk
        exact WithBot.coe_lt_coe.mp hk
      simp only [fZ, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (Nat.ne_of_lt hklt),
        zero_add, Polynomial.coeff_C]
      split_ifs with h0
      · exact Ideal.mem_span_singleton.mpr hdvd
      · exact P.zero_mem
    · rw [Polynomial.degree_eq_natDegree hfZ_monic.ne_zero, hfZ_deg]
      exact WithBot.coe_lt_coe.mpr hn
    · simp only [fZ, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (Nat.ne_of_lt hn),
        zero_add, Polynomial.coeff_C_zero]
      rw [show P ^ 2 = Ideal.span {(p : ℤ) ^ 2} by rw [sq, Ideal.span_singleton_mul_span_singleton, ← sq]]
      rw [Ideal.mem_span_singleton]
      exact hndvd
    · exact hfZ_monic.isPrimitive
  have hmap : fZ.map (Int.castRingHom ℚ) = (Polynomial.X : Polynomial ℚ) ^ n + Polynomial.C (a : ℚ) := by
    simp [fZ]
  rw [← hmap]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hfZ_monic.isPrimitive).mp hfZ_irred

lemma irred_X_sq_sub_C {F : Type*} [Field F] {c : F} (hc : ∀ x : F, x ^ 2 ≠ c) :
    Irreducible ((Polynomial.X : Polynomial F) ^ 2 - Polynomial.C c) := by
  have heq : (Polynomial.X : Polynomial F) ^ 2 - Polynomial.C c =
      (Polynomial.X : Polynomial F) ^ 2 + Polynomial.C (-c) := by
    rw [map_neg, sub_eq_add_neg]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [heq, Polynomial.natDegree_X_pow_add_C]; decide
  · intro x hx
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hx
    exact hc x hx

lemma adjoinRoot_finrank {F : Type*} [Field F] {p : Polynomial F} (hp : Irreducible p) :
    Module.finrank F (AdjoinRoot p) = p.natDegree := by
  rw [(AdjoinRoot.powerBasis hp.ne_zero).finrank, AdjoinRoot.powerBasis_dim]

noncomputable def algEquivOfRingHom {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]
    (f : K →+* K) : K ≃ₐ[ℚ] K :=
  let fa : K →ₐ[ℚ] K := f.toRatAlgHom
  have hinj : Function.Injective fa.toLinearMap := fa.injective
  AlgEquiv.ofBijective fa ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

lemma ringHom_ext_adjoinRoot {F K : Type*} [Field F] [Field K] {p : Polynomial F}
    {f g : AdjoinRoot p →+* K}
    (hof : f.comp (AdjoinRoot.of p) = g.comp (AdjoinRoot.of p))
    (hroot : f (AdjoinRoot.root p) = g (AdjoinRoot.root p)) : f = g := by
  apply RingHom.ext
  intro x
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.hom_eval₂]
  change Polynomial.eval₂ (f.comp (AdjoinRoot.of p)) (f (AdjoinRoot.root p)) q =
    Polynomial.eval₂ (g.comp (AdjoinRoot.of p)) (g (AdjoinRoot.root p)) q
  rw [hof, hroot]

lemma ringHom_ext_adjoinRoot_rat {K : Type*} [Field K] [CharZero K] {p : Polynomial ℚ}
    {f g : AdjoinRoot p →+* K}
    (hroot : f (AdjoinRoot.root p) = g (AdjoinRoot.root p)) : f = g := by
  apply ringHom_ext_adjoinRoot _ hroot
  ext r
  simp

lemma finrank_tower_rat {F E : Type*} [Field F] [Field E] [CharZero F] [CharZero E]
    [Algebra F E] [FiniteDimensional ℚ F] [FiniteDimensional F E] :
    Module.finrank ℚ E = Module.finrank ℚ F * Module.finrank F E := by
  have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq (fun r => by
    change (r : E) = algebraMap F E (r : F)
    rw [map_ratCast])
  exact (Module.finrank_mul_finrank ℚ F E).symm

-- ============================================================================
-- Non-abelian 1: S_3 = DihedralGroup 3 via K = Q[X]/(X^6 + 3)
-- ============================================================================
lemma realize_D3 : ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
    Module.finrank ℚ K = Fintype.card (DihedralGroup 3) ∧
    ∃ ρ : DihedralGroup 3 →* (K ≃ₐ[ℚ] K), Function.Injective ρ := by
  let f : Polynomial ℚ := Polynomial.X ^ 6 + Polynomial.C 3
  have hf_irred : Irreducible f :=
    irred_X_pow_add_C_eisenstein 6 (by decide) 3 (by decide) 3 (by decide) (by decide)
  have : Fact (Irreducible f) := ⟨hf_irred⟩
  let K := AdjoinRoot f
  have hdim : Module.finrank ℚ K = 6 := by
    rw [adjoinRoot_finrank hf_irred]
    exact Polynomial.natDegree_X_pow_add_C
  have : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by rw [hdim]; decide)
  let θ : K := AdjoinRoot.root f
  have hθ6 : θ ^ 6 = -3 := by
    have h0 : Polynomial.eval₂ (AdjoinRoot.of f) θ (Polynomial.X ^ 6 + Polynomial.C 3) = 0 :=
      AdjoinRoot.eval₂_root f
    rw [eval₂_X_pow_add_C, map_ofNat] at h0
    linear_combination h0
  let ω : K := (-1 + θ ^ 3) / 2
  have hω2 : ω ^ 2 = (-1 - θ ^ 3) / 2 := by
    simp only [ω]; linear_combination (1 / 4 : K) * hθ6
  have hω3 : ω ^ 3 = 1 := by
    calc ω ^ 3 = ω ^ 2 * ω := by ring
      _ = ((-1 - θ ^ 3) / 2) * ((-1 + θ ^ 3) / 2) := by rw [hω2]
      _ = 1 := by linear_combination (-1 / 4 : K) * hθ6
  let r_img : K := θ * ω
  have hr_root : Polynomial.eval₂ (algebraMap ℚ K) r_img f = 0 := by
    change Polynomial.eval₂ (algebraMap ℚ K) r_img (Polynomial.X ^ 6 + Polynomial.C 3) = 0
    rw [eval₂_X_pow_add_C, map_ofNat]
    calc r_img ^ 6 + 3 = θ ^ 6 * (ω ^ 3) ^ 2 + 3 := by simp only [r_img]; ring
      _ = (-3) * 1 ^ 2 + 3 := by rw [hθ6, hω3]
      _ = 0 := by ring
  have hs_root : Polynomial.eval₂ (algebraMap ℚ K) (-θ) f = 0 := by
    change Polynomial.eval₂ (algebraMap ℚ K) (-θ) (Polynomial.X ^ 6 + Polynomial.C 3) = 0
    rw [eval₂_X_pow_add_C, map_ofNat]
    linear_combination hθ6
  let rR : K →+* K := AdjoinRoot.lift (algebraMap ℚ K) r_img hr_root
  let sR : K →+* K := AdjoinRoot.lift (algebraMap ℚ K) (-θ) hs_root
  have hrθ : rR θ = θ * ω := AdjoinRoot.lift_root hr_root
  have hsθ : sR θ = -θ := AdjoinRoot.lift_root hs_root
  have hrω : rR ω = ω := by
    simp only [ω, map_div₀, map_add, map_neg, map_one, map_pow, map_ofNat, hrθ]
    calc (-1 + (θ * ω) ^ 3) / 2 = (-1 + θ ^ 3 * ω ^ 3) / 2 := by ring
      _ = (-1 + θ ^ 3) / 2 := by rw [hω3, mul_one]
  have hsω : sR ω = ω ^ 2 := by
    simp only [ω, map_div₀, map_add, map_neg, map_one, map_pow, map_ofNat, hsθ, hω2]
    ring
  let r : K ≃ₐ[ℚ] K := algEquivOfRingHom rR
  let s : K ≃ₐ[ℚ] K := algEquivOfRingHom sR
  have hr_app : ∀ x : K, r x = rR x := fun _ => rfl
  have hs_app : ∀ x : K, s x = sR x := fun _ => rfl
  have hr3 : r ^ 3 = 1 := by
    have h : (r ^ 3).toRingHom = (1 : K ≃ₐ[ℚ] K).toRingHom := by
      apply ringHom_ext_adjoinRoot_rat
      change r (r (r θ)) = θ
      simp only [hr_app, hrθ, map_mul, hrω]
      calc θ * ω * ω * ω = θ * ω ^ 3 := by ring
        _ = θ := by rw [hω3, mul_one]
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h x
  have hs2 : s ^ 2 = 1 := by
    have h : (s ^ 2).toRingHom = (1 : K ≃ₐ[ℚ] K).toRingHom := by
      apply ringHom_ext_adjoinRoot_rat
      change s (s θ) = θ
      simp only [hs_app, hsθ, map_neg]; ring
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h x
  have hrel : r * s = s * r⁻¹ := by
    have hrinv : r⁻¹ = r ^ 2 := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', hr3]
    rw [hrinv]
    have h : (r * s).toRingHom = (s * r ^ 2).toRingHom := by
      apply ringHom_ext_adjoinRoot_rat
      change r (s θ) = s (r (r θ))
      simp only [hr_app, hs_app, hrθ, hsθ, map_neg, map_mul, hrω, hsω]
      calc -(θ * ω) = -θ * (ω ^ 3 * ω) := by rw [hω3, one_mul]; ring
        _ = -θ * ω ^ 2 * ω ^ 2 := by ring
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h x
  let ρ : DihedralGroup 3 →* (K ≃ₐ[ℚ] K) := dihedralHom 3 r s hr3 hs2 hrel
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hρ_inj : Function.Injective ρ := by
    apply dihedralHom_injective_of_prime 3 (by decide)
    intro h1
    have hθ_eq : r θ = θ := by
      have hval1 : (1 : ZMod 3).val = 1 := rfl
      have := congrArg (fun e : K ≃ₐ[ℚ] K => e θ) h1
      simpa [ρ, dihedralHom, hval1] using this
    rw [hr_app, hrθ] at hθ_eq
    have hθ_ne : θ ≠ 0 := by intro h0; rw [h0] at hθ6; norm_num at hθ6
    have hω_eq : ω = 1 := mul_left_cancel₀ hθ_ne (by rw [mul_one]; exact hθ_eq)
    have hθ3 : θ ^ 3 = 3 := by simp only [ω] at hω_eq; linear_combination 2 * hω_eq
    have h9 : (-3 : K) = 9 := by
      calc (-3 : K) = θ ^ 6 := hθ6.symm
        _ = (θ ^ 3) ^ 2 := by ring
        _ = 3 ^ 2 := by rw [hθ3]
        _ = 9 := by norm_num
    norm_num at h9
  exact ⟨K, inferInstance, inferInstance, by rw [hdim]; decide, ρ, hρ_inj⟩

-- ============================================================================
-- Non-abelian 2: D_4 = DihedralGroup 4 via K1 = Q[X]/(X^4 - 2), K2 = K1[Y]/(Y^2 + 1)
-- ============================================================================
lemma realize_D4 : ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
    Module.finrank ℚ K = Fintype.card (DihedralGroup 4) ∧
    ∃ ρ : DihedralGroup 4 →* (K ≃ₐ[ℚ] K), Function.Injective ρ := by
  let f1 : Polynomial ℚ := Polynomial.X ^ 4 + Polynomial.C (-2 : ℚ)
  have hf1_irred : Irreducible f1 :=
    irred_X_pow_add_C_eisenstein 4 (by decide) 2 (by decide) (-2) (by decide) (by decide)
  have : Fact (Irreducible f1) := ⟨hf1_irred⟩
  let K1 := AdjoinRoot f1
  have hdim1 : Module.finrank ℚ K1 = 4 := by
    rw [adjoinRoot_finrank hf1_irred]; exact Polynomial.natDegree_X_pow_add_C
  have : FiniteDimensional ℚ K1 := Module.finite_of_finrank_pos (by rw [hdim1]; decide)
  let α1 : K1 := AdjoinRoot.root f1
  have hα1_4 : α1 ^ 4 = 2 := by
    have h0 : Polynomial.eval₂ (AdjoinRoot.of f1) α1 (Polynomial.X ^ 4 + Polynomial.C (-2 : ℚ)) = 0 :=
      AdjoinRoot.eval₂_root f1
    rw [eval₂_X_pow_add_C, map_neg, map_ofNat] at h0
    linear_combination h0
  have hreal_root : Polynomial.eval₂ (algebraMap ℚ ℝ) (Real.sqrt (Real.sqrt 2)) f1 = 0 := by
    change Polynomial.eval₂ (algebraMap ℚ ℝ) (Real.sqrt (Real.sqrt 2))
      (Polynomial.X ^ 4 + Polynomial.C (-2 : ℚ)) = 0
    rw [eval₂_X_pow_add_C, map_neg, map_ofNat]
    have h1 : Real.sqrt (Real.sqrt 2) ^ 2 = Real.sqrt 2 := Real.sq_sqrt (Real.sqrt_nonneg 2)
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc Real.sqrt (Real.sqrt 2) ^ 4 + (-2 : ℝ) = (Real.sqrt (Real.sqrt 2) ^ 2) ^ 2 - 2 := by ring
      _ = Real.sqrt 2 ^ 2 - 2 := by rw [h1]
      _ = 2 - 2 := by rw [h2]
      _ = 0 := by ring
  let emb : K1 →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) (Real.sqrt (Real.sqrt 2)) hreal_root
  have hnot_sq : ∀ x : K1, x ^ 2 ≠ (-1 : K1) := by
    intro x hx
    have h := congrArg emb hx
    rw [map_pow, map_neg, map_one] at h
    linarith [sq_nonneg (emb x)]
  let f2 : Polynomial K1 := Polynomial.X ^ 2 - Polynomial.C (-1 : K1)
  have hf2_irred : Irreducible f2 := irred_X_sq_sub_C hnot_sq
  have : Fact (Irreducible f2) := ⟨hf2_irred⟩
  let K2 := AdjoinRoot f2
  have : CharZero K2 := charZero_of_ringHom (AdjoinRoot.of f2) (AdjoinRoot.of f2).injective
  have hdim12 : Module.finrank K1 K2 = 2 := by
    rw [adjoinRoot_finrank hf2_irred]
    have heq : f2 = Polynomial.X ^ 2 + Polynomial.C (1 : K1) := by simp [f2, sub_eq_add_neg]
    rw [heq, Polynomial.natDegree_X_pow_add_C]
  have : FiniteDimensional K1 K2 := Module.finite_of_finrank_pos (by rw [hdim12]; decide)
  have hdim2 : Module.finrank ℚ K2 = 8 := by
    rw [finrank_tower_rat (F := K1), hdim1, hdim12]
  have : FiniteDimensional ℚ K2 := Module.finite_of_finrank_pos (by rw [hdim2]; decide)
  let ι : K1 →+* K2 := AdjoinRoot.of f2
  let α : K2 := ι α1
  let i : K2 := AdjoinRoot.root f2
  have hα4 : α ^ 4 = 2 := by
    calc α ^ 4 = ι (α1 ^ 4) := (map_pow ι α1 4).symm
      _ = ι 2 := by rw [hα1_4]
      _ = 2 := map_ofNat ι 2
  have hi2 : i ^ 2 = -1 := by
    have h0 : Polynomial.eval₂ (AdjoinRoot.of f2) i (Polynomial.X ^ 2 - Polynomial.C (-1 : K1)) = 0 :=
      AdjoinRoot.eval₂_root f2
    rw [eval₂_X_sq_sub_C, map_neg, map_one] at h0
    linear_combination h0
  have hr1_root : Polynomial.eval₂ (algebraMap ℚ K2) (i * α) f1 = 0 := by
    change Polynomial.eval₂ (algebraMap ℚ K2) (i * α) (Polynomial.X ^ 4 + Polynomial.C (-2 : ℚ)) = 0
    rw [eval₂_X_pow_add_C, map_neg, map_ofNat]
    calc (i * α) ^ 4 + -2 = (i ^ 2) ^ 2 * α ^ 4 - 2 := by ring
      _ = (-1) ^ 2 * 2 - 2 := by rw [hi2, hα4]
      _ = 0 := by ring
  let r1 : K1 →+* K2 := AdjoinRoot.lift (algebraMap ℚ K2) (i * α) hr1_root
  have hr2_root : Polynomial.eval₂ r1 i f2 = 0 := by
    change Polynomial.eval₂ r1 i (Polynomial.X ^ 2 - Polynomial.C (-1 : K1)) = 0
    rw [eval₂_X_sq_sub_C, map_neg, map_one]
    linear_combination hi2
  let rR : K2 →+* K2 := AdjoinRoot.lift r1 i hr2_root
  have hs2_root : Polynomial.eval₂ ι (-i) f2 = 0 := by
    change Polynomial.eval₂ ι (-i) (Polynomial.X ^ 2 - Polynomial.C (-1 : K1)) = 0
    rw [eval₂_X_sq_sub_C, map_neg, map_one]
    linear_combination hi2
  let sR : K2 →+* K2 := AdjoinRoot.lift ι (-i) hs2_root
  have hrα : rR α = i * α := by
    change rR (AdjoinRoot.of f2 α1) = i * α
    rw [AdjoinRoot.lift_of]
    exact AdjoinRoot.lift_root hr1_root
  have hri : rR i = i := AdjoinRoot.lift_root hr2_root
  have hsα : sR α = α := AdjoinRoot.lift_of hs2_root
  have hsi : sR i = -i := AdjoinRoot.lift_root hs2_root
  have extK2 : ∀ f g : K2 →+* K2, f α = g α → f i = g i → f = g := by
    intro f g hfα hfi
    apply ringHom_ext_adjoinRoot _ hfi
    apply ringHom_ext_adjoinRoot_rat
    exact hfα
  let r : K2 ≃ₐ[ℚ] K2 := algEquivOfRingHom rR
  let s : K2 ≃ₐ[ℚ] K2 := algEquivOfRingHom sR
  have hr_app : ∀ x : K2, r x = rR x := fun _ => rfl
  have hs_app : ∀ x : K2, s x = sR x := fun _ => rfl
  have hr4 : r ^ 4 = 1 := by
    have h : (r ^ 4).toRingHom = (1 : K2 ≃ₐ[ℚ] K2).toRingHom := by
      apply extK2
      · change r (r (r (r α))) = α
        simp only [hr_app, hrα, hri, map_mul]
        calc i * (i * (i * (i * α))) = (i ^ 2) ^ 2 * α := by ring
          _ = (-1) ^ 2 * α := by rw [hi2]
          _ = α := by ring
      · change r (r (r (r i))) = i
        simp only [hr_app, hri]
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h x
  have hs2 : s ^ 2 = 1 := by
    have h : (s ^ 2).toRingHom = (1 : K2 ≃ₐ[ℚ] K2).toRingHom := by
      apply extK2
      · change s (s α) = α
        simp only [hs_app, hsα]
      · change s (s i) = i
        simp only [hs_app, hsi, map_neg]; ring
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h x
  have hrel : r * s = s * r⁻¹ := by
    have hrinv : r⁻¹ = r ^ 3 := by rw [inv_eq_iff_mul_eq_one, ← pow_succ', hr4]
    rw [hrinv]
    have h : (r * s).toRingHom = (s * r ^ 3).toRingHom := by
      apply extK2
      · change r (s α) = s (r (r (r α)))
        simp only [hr_app, hs_app, hrα, hri, hsα, hsi, map_mul]
        calc i * α = -i * (i ^ 2 * α) := by rw [hi2]; ring
          _ = -i * (-i * (-i * α)) := by ring
      · change r (s i) = s (r (r (r i)))
        simp only [hr_app, hs_app, hri, hsi, map_neg]
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h x
  let ρ : DihedralGroup 4 →* (K2 ≃ₐ[ℚ] K2) := dihedralHom 4 r s hr4 hs2 hrel
  have hρ_inj : Function.Injective ρ := by
    apply dihedralHom_four_injective
    intro h1
    have hα_eq : r (r α) = α := by
      have hval2 : (2 : ZMod 4).val = 2 := rfl
      have := congrArg (fun e : K2 ≃ₐ[ℚ] K2 => e α) h1
      simpa [ρ, dihedralHom, hval2, pow_two] using this
    simp only [hr_app, hrα, hri, map_mul] at hα_eq
    have hneg : -α = α := by
      calc -α = (i ^ 2) * α := by rw [hi2]; ring
        _ = i * (i * α) := by ring
        _ = α := hα_eq
    have hα0 : α = 0 := by linear_combination -hneg / 2
    rw [hα0] at hα4; norm_num at hα4
  exact ⟨K2, inferInstance, inferInstance, by rw [hdim2]; decide, ρ, hρ_inj⟩

-- ============================================================================
-- Non-abelian 3: Q_8 = QuaternionGroup 2 via Q -> Q(√2) -> Q(√2, √3) -> Q(√((2+√2)(3+√3)))
-- ============================================================================
lemma not_mul_sq_eq_prime_mul (p c d : ℕ) (hp : p.Prime) (hc : ¬ p ∣ c) (hd : ¬ p ∣ d) (q : ℚ) :
    (c : ℚ) * q ^ 2 ≠ (p : ℚ) * (d : ℚ) := by
  intro h
  have hc0 : c ≠ 0 := fun h0 => hc (h0 ▸ dvd_zero p)
  have hd0 : d ≠ 0 := fun h0 => hd (h0 ▸ dvd_zero p)
  have hp0 : p ≠ 0 := hp.ne_zero
  have hq0 : q ≠ 0 := by
    intro hq
    rw [hq] at h
    have hzero : (p * d : ℚ) = 0 := by linarith
    have hnat0 : p * d = 0 := by exact_mod_cast hzero
    exact mul_ne_zero hp0 hd0 hnat0
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  rw [hq_eq, div_pow] at h
  have hmul : (c : ℚ) * (q.num : ℚ) ^ 2 = (p : ℚ) * (d : ℚ) * (q.den : ℚ) ^ 2 := by
    have hden2 : (q.den : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hden0
    have := congrArg (fun t : ℚ => t * (q.den : ℚ) ^ 2) h
    rw [mul_assoc, div_mul_cancel₀ _ hden2] at this
    exact this
  have hint : (c : ℤ) * q.num ^ 2 = (p : ℤ) * (d : ℤ) * (q.den : ℤ) ^ 2 := by exact_mod_cast hmul
  have hnat : c * q.num.natAbs ^ 2 = p * d * q.den ^ 2 := by
    have := congrArg Int.natAbs hint
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at this
    exact this
  have hnum0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq0)
  have hval := congrArg (fun n : ℕ => n.factorization p) hnat
  rw [Nat.factorization_mul hc0 (pow_ne_zero 2 hnum0),
      Nat.factorization_mul (mul_ne_zero hp0 hd0) (pow_ne_zero 2 q.den_nz),
      Nat.factorization_mul hp0 hd0,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
      Nat.Prime.factorization_self hp] at hval
  have hvc : c.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hc
  have hvd : d.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hd
  rw [hvc, hvd] at hval
  omega

lemma realize_Q8 : ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
    Module.finrank ℚ K = Fintype.card (QuaternionGroup 2) ∧
    ∃ ρ : QuaternionGroup 2 →* (K ≃ₐ[ℚ] K), Function.Injective ρ := by
  let f1 : Polynomial ℚ := Polynomial.X ^ 2 + Polynomial.C (-2 : ℚ)
  have hf1_irred : Irreducible f1 :=
    irred_X_pow_add_C_eisenstein 2 (by decide) 2 (by decide) (-2) (by decide) (by decide)
  have : Fact (Irreducible f1) := ⟨hf1_irred⟩
  let K1 := AdjoinRoot f1
  have hdim1 : Module.finrank ℚ K1 = 2 := by
    rw [adjoinRoot_finrank hf1_irred]; exact Polynomial.natDegree_X_pow_add_C
  have : FiniteDimensional ℚ K1 := Module.finite_of_finrank_pos (by rw [hdim1]; decide)
  let s2_1 : K1 := AdjoinRoot.root f1
  have hs2_1 : s2_1 ^ 2 = 2 := by
    have h0 : Polynomial.eval₂ (AdjoinRoot.of f1) s2_1 (Polynomial.X ^ 2 + Polynomial.C (-2 : ℚ)) = 0 :=
      AdjoinRoot.eval₂_root f1
    rw [eval₂_X_pow_add_C, map_neg, map_ofNat] at h0
    linear_combination h0
  have hK1_decomp : ∀ x : K1, ∃ a b : ℚ, x = (a : K1) + (b : K1) * s2_1 := by
    intro x
    let pb := AdjoinRoot.powerBasis hf1_irred.ne_zero
    have hdim_pb : pb.dim = 2 := by rw [AdjoinRoot.powerBasis_dim]; exact Polynomial.natDegree_X_pow_add_C
    let c := pb.basis.repr x
    refine ⟨c ⟨0, by omega⟩, c ⟨1, by omega⟩, ?_⟩
    have hsum := (pb.basis.sum_repr x).symm
    have h2 : ∑ i : Fin pb.dim, c i • pb.basis i =
        c ⟨0, by omega⟩ • pb.basis ⟨0, by omega⟩ + c ⟨1, by omega⟩ • pb.basis ⟨1, by omega⟩ := by
      have : (Finset.univ : Finset (Fin pb.dim)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext ⟨i, hi⟩; simp; omega
      rw [this, Finset.sum_pair (by intro h; have := congrArg Fin.val h; norm_num at this)]
    rw [hsum, h2]
    simp only [pb, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen, pow_zero, pow_one,
      Algebra.smul_def, eq_ratCast, mul_one]; rfl
  have hK1_li : ∀ a b : ℚ, (a : K1) + (b : K1) * s2_1 = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    by_cases hb : b = 0
    · subst hb; simp only [Rat.cast_zero, zero_mul, add_zero] at hab
      exact ⟨Rat.cast_injective (hab.trans Rat.cast_zero.symm), rfl⟩
    · exfalso
      have hs : s2_1 = ((-a / b : ℚ) : K1) := by
        have hb' : (b : K1) ≠ 0 := Rat.cast_ne_zero.mpr hb
        apply mul_left_cancel₀ hb'
        push_cast
        rw [mul_div_cancel₀ _ hb']
        linear_combination hab
      have hsq : ((-a / b : ℚ) ^ 2 : K1) = 2 := by
        calc ((-a / b : ℚ) ^ 2 : K1) = (((-a / b : ℚ) : K1)) ^ 2 := by push_cast; rfl
          _ = s2_1 ^ 2 := by rw [← hs]
          _ = 2 := hs2_1
      have hq : (1 : ℚ) * (-a / b) ^ 2 = (2 : ℚ) * (1 : ℚ) := by
        have hq' : (-a / b) ^ 2 = (2 : ℚ) := by exact_mod_cast hsq
        linarith
      exact not_mul_sq_eq_prime_mul 2 1 1 (by decide) (by decide) (by decide) (-a / b) hq
  have hK1_not_sq : ∀ d : ℕ, ¬ 3 ∣ d → ∀ x : K1, x ^ 2 ≠ (3 * d : K1) := by
    intro d hd x hx
    obtain ⟨a, b, rfl⟩ := hK1_decomp x
    have hexp : (((a ^ 2 + 2 * b ^ 2 - 3 * (d : ℚ) : ℚ) : K1)) + ((2 * a * b : ℚ) : K1) * s2_1 = 0 := by
      push_cast
      linear_combination hx - (b : K1) ^ 2 * hs2_1
    obtain ⟨h1, h2⟩ := hK1_li _ _ hexp
    have hab : a = 0 ∨ b = 0 := by
      rcases mul_eq_zero.mp h2 with h2a | hb
      · rcases mul_eq_zero.mp h2a with h20 | ha
        · norm_num at h20
        · exact Or.inl ha
      · exact Or.inr hb
    rcases hab with rfl | rfl
    · have : (2 : ℚ) * b ^ 2 = (3 : ℚ) * (d : ℚ) := by linarith
      exact not_mul_sq_eq_prime_mul 3 2 d (by decide) (by decide) hd b this
    · have : (1 : ℚ) * a ^ 2 = (3 : ℚ) * (d : ℚ) := by linarith
      exact not_mul_sq_eq_prime_mul 3 1 d (by decide) (by decide) hd a this
  have hnot_sq_3 : ∀ x : K1, x ^ 2 ≠ (3 : K1) := by
    intro x hx; exact hK1_not_sq 1 (by decide) x (by simpa using hx)
  have hnot_sq_6 : ∀ x : K1, x ^ 2 ≠ (6 : K1) := by
    intro x hx; exact hK1_not_sq 2 (by decide) x (by norm_num; exact hx)
  let f2 : Polynomial K1 := Polynomial.X ^ 2 - Polynomial.C (3 : K1)
  have hf2_irred : Irreducible f2 := irred_X_sq_sub_C hnot_sq_3
  have : Fact (Irreducible f2) := ⟨hf2_irred⟩
  let K2 := AdjoinRoot f2
  have : CharZero K2 := charZero_of_ringHom (AdjoinRoot.of f2) (AdjoinRoot.of f2).injective
  have hdim12 : Module.finrank K1 K2 = 2 := by
    rw [adjoinRoot_finrank hf2_irred]
    have heq : f2 = Polynomial.X ^ 2 + Polynomial.C (-3 : K1) := by simp [f2, sub_eq_add_neg]
    rw [heq, Polynomial.natDegree_X_pow_add_C]
  have : FiniteDimensional K1 K2 := Module.finite_of_finrank_pos (by rw [hdim12]; decide)
  have hdim2 : Module.finrank ℚ K2 = 4 := by
    rw [finrank_tower_rat (F := K1), hdim1, hdim12]
  have : FiniteDimensional ℚ K2 := Module.finite_of_finrank_pos (by rw [hdim2]; decide)
  let ι12 : K1 →+* K2 := AdjoinRoot.of f2
  let s2_2 : K2 := ι12 s2_1
  let s3_2 : K2 := AdjoinRoot.root f2
  have hs2_2 : s2_2 ^ 2 = 2 := by
    calc s2_2 ^ 2 = ι12 (s2_1 ^ 2) := (map_pow ι12 s2_1 2).symm
      _ = ι12 2 := by rw [hs2_1]
      _ = 2 := map_ofNat ι12 2
  have hs3_2 : s3_2 ^ 2 = 3 := by
    have h0 : Polynomial.eval₂ (AdjoinRoot.of f2) s3_2 (Polynomial.X ^ 2 - Polynomial.C (3 : K1)) = 0 :=
      AdjoinRoot.eval₂_root f2
    rw [eval₂_X_sq_sub_C, map_ofNat] at h0
    linear_combination h0
  have hK2_decomp : ∀ x : K2, ∃ a b : K1, x = ι12 a + ι12 b * s3_2 := by
    intro x
    let pb := AdjoinRoot.powerBasis hf2_irred.ne_zero
    have hdim_pb : pb.dim = 2 := by
      rw [AdjoinRoot.powerBasis_dim]
      have heq : f2 = Polynomial.X ^ 2 + Polynomial.C (-3 : K1) := by simp [f2, sub_eq_add_neg]
      rw [heq, Polynomial.natDegree_X_pow_add_C]
    let c := pb.basis.repr x
    refine ⟨c ⟨0, by omega⟩, c ⟨1, by omega⟩, ?_⟩
    have hsum := (pb.basis.sum_repr x).symm
    have h2 : ∑ i : Fin pb.dim, c i • pb.basis i =
        c ⟨0, by omega⟩ • pb.basis ⟨0, by omega⟩ + c ⟨1, by omega⟩ • pb.basis ⟨1, by omega⟩ := by
      have : (Finset.univ : Finset (Fin pb.dim)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext ⟨i, hi⟩; simp; omega
      rw [this, Finset.sum_pair (by intro h; have := congrArg Fin.val h; norm_num at this)]
    rw [hsum, h2]
    simp only [pb, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen, pow_zero, pow_one,
      Algebra.smul_def, mul_one]
    rfl
  have hK2_li : ∀ a b : K1, ι12 a + ι12 b * s3_2 = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    by_cases hb : b = 0
    · subst hb; simp only [map_zero, zero_mul, add_zero] at hab
      exact ⟨ι12.injective (by simpa using hab), rfl⟩
    · exfalso
      have hs : s3_2 = ι12 (-a / b) := by
        have hb' : ι12 b ≠ 0 := fun h0 => hb (ι12.injective (by simpa using h0))
        apply mul_left_cancel₀ hb'
        rw [map_div₀, map_neg, mul_div_cancel₀ _ hb']
        linear_combination hab
      have hsq : ι12 ((-a / b) ^ 2) = ι12 3 := by
        rw [map_pow, ← hs, hs3_2, map_ofNat]
      exact hnot_sq_3 (-a / b) (ι12.injective hsq)
  let u : K2 := (2 + s2_2) * (3 + s3_2)
  have hnot_sq_u : ∀ w : K2, w ^ 2 ≠ u := by
    intro w hw
    obtain ⟨x, y, rfl⟩ := hK2_decomp w
    have hexp : ι12 (x ^ 2 + 3 * y ^ 2 - 3 * (2 + s2_1)) +
        ι12 (2 * x * y - (2 + s2_1)) * s3_2 = 0 := by
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
      change (ι12 x ^ 2 + 3 * ι12 y ^ 2 - 3 * (2 + s2_2)) +
        (2 * ι12 x * ι12 y - (2 + s2_2)) * s3_2 = 0
      linear_combination hw - (ι12 y) ^ 2 * hs3_2
    obtain ⟨h1, h2⟩ := hK2_li _ _ hexp
    have h2p : 2 + s2_1 ≠ 0 := by
      intro h0
      have hs : s2_1 = -2 := by linear_combination h0
      rw [hs] at hs2_1; norm_num at hs2_1
    have hsq6 : ((x ^ 2 - 3 * y ^ 2) / (2 + s2_1)) ^ 2 = 6 := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 h2p)]
      have h1' : x ^ 2 + 3 * y ^ 2 = 3 * (2 + s2_1) := by linear_combination h1
      have h2' : 2 * x * y = 2 + s2_1 := by linear_combination h2
      linear_combination (x ^ 2 + 3 * y ^ 2 + 3 * (2 + s2_1)) * h1'
        - 3 * (2 * x * y + (2 + s2_1)) * h2'
    exact hnot_sq_6 _ hsq6
  let f3 : Polynomial K2 := Polynomial.X ^ 2 - Polynomial.C u
  have hf3_irred : Irreducible f3 := irred_X_sq_sub_C hnot_sq_u
  have : Fact (Irreducible f3) := ⟨hf3_irred⟩
  let K3 := AdjoinRoot f3
  have : CharZero K3 := charZero_of_ringHom (AdjoinRoot.of f3) (AdjoinRoot.of f3).injective
  have hdim23 : Module.finrank K2 K3 = 2 := by
    rw [adjoinRoot_finrank hf3_irred]
    have heq : f3 = Polynomial.X ^ 2 + Polynomial.C (-u) := by simp [f3, sub_eq_add_neg]
    rw [heq, Polynomial.natDegree_X_pow_add_C]
  have : FiniteDimensional K2 K3 := Module.finite_of_finrank_pos (by rw [hdim23]; decide)
  have hdim3 : Module.finrank ℚ K3 = 8 := by
    rw [finrank_tower_rat (F := K2), hdim2, hdim23]
  have : FiniteDimensional ℚ K3 := Module.finite_of_finrank_pos (by rw [hdim3]; decide)
  let ι23 : K2 →+* K3 := AdjoinRoot.of f3
  let s2 : K3 := ι23 s2_2
  let s3 : K3 := ι23 s3_2
  let α : K3 := AdjoinRoot.root f3
  have hs2 : s2 ^ 2 = 2 := by
    calc s2 ^ 2 = ι23 (s2_2 ^ 2) := (map_pow ι23 s2_2 2).symm
      _ = ι23 2 := by rw [hs2_2]
      _ = 2 := map_ofNat ι23 2
  have hs3 : s3 ^ 2 = 3 := by
    calc s3 ^ 2 = ι23 (s3_2 ^ 2) := (map_pow ι23 s3_2 2).symm
      _ = ι23 3 := by rw [hs3_2]
      _ = 3 := map_ofNat ι23 3
  have hα2 : α ^ 2 = (2 + s2) * (3 + s3) := by
    have h0 : Polynomial.eval₂ (AdjoinRoot.of f3) α (Polynomial.X ^ 2 - Polynomial.C u) = 0 :=
      AdjoinRoot.eval₂_root f3
    rw [eval₂_X_sq_sub_C] at h0
    have hu : AdjoinRoot.of f3 u = (2 + s2) * (3 + s3) := by
      simp only [u, map_mul, map_add, map_ofNat]; rfl
    rw [hu] at h0
    linear_combination h0
  have hσ1_root : Polynomial.eval₂ (algebraMap ℚ K3) (-s2) f1 = 0 := by
    change Polynomial.eval₂ (algebraMap ℚ K3) (-s2) (Polynomial.X ^ 2 + Polynomial.C (-2 : ℚ)) = 0
    rw [eval₂_X_pow_add_C, map_neg, map_ofNat]
    linear_combination hs2
  let σ1 : K1 →+* K3 := AdjoinRoot.lift (algebraMap ℚ K3) (-s2) hσ1_root
  have hσ2_root : Polynomial.eval₂ σ1 s3 f2 = 0 := by
    change Polynomial.eval₂ σ1 s3 (Polynomial.X ^ 2 - Polynomial.C (3 : K1)) = 0
    rw [eval₂_X_sq_sub_C, map_ofNat]
    linear_combination hs3
  let σ2 : K2 →+* K3 := AdjoinRoot.lift σ1 s3 hσ2_root
  have hσ2_u : σ2 u = (2 - s2) * (3 + s3) := by
    have h1 : σ2 s2_2 = -s2 := by
      change σ2 (AdjoinRoot.of f2 s2_1) = -s2
      rw [AdjoinRoot.lift_of]; exact AdjoinRoot.lift_root hσ1_root
    have h2 : σ2 s3_2 = s3 := AdjoinRoot.lift_root hσ2_root
    simp only [u, map_mul, map_add, map_ofNat, h1, h2]; ring
  have hσ3_root : Polynomial.eval₂ σ2 ((s2 - 1) * α) f3 = 0 := by
    change Polynomial.eval₂ σ2 ((s2 - 1) * α) (Polynomial.X ^ 2 - Polynomial.C u) = 0
    rw [eval₂_X_sq_sub_C, hσ2_u]
    linear_combination (s2 - 1) ^ 2 * hα2 + s2 * (3 + s3) * hs2
  let σR : K3 →+* K3 := AdjoinRoot.lift σ2 ((s2 - 1) * α) hσ3_root
  have hτ1_root : Polynomial.eval₂ (algebraMap ℚ K3) s2 f1 = 0 := by
    change Polynomial.eval₂ (algebraMap ℚ K3) s2 (Polynomial.X ^ 2 + Polynomial.C (-2 : ℚ)) = 0
    rw [eval₂_X_pow_add_C, map_neg, map_ofNat]
    linear_combination hs2
  let τ1 : K1 →+* K3 := AdjoinRoot.lift (algebraMap ℚ K3) s2 hτ1_root
  have hτ2_root : Polynomial.eval₂ τ1 (-s3) f2 = 0 := by
    change Polynomial.eval₂ τ1 (-s3) (Polynomial.X ^ 2 - Polynomial.C (3 : K1)) = 0
    rw [eval₂_X_sq_sub_C, map_ofNat]
    linear_combination hs3
  let τ2 : K2 →+* K3 := AdjoinRoot.lift τ1 (-s3) hτ2_root
  have hτ2_u : τ2 u = (2 + s2) * (3 - s3) := by
    have h1 : τ2 s2_2 = s2 := by
      change τ2 (AdjoinRoot.of f2 s2_1) = s2
      rw [AdjoinRoot.lift_of]; exact AdjoinRoot.lift_root hτ1_root
    have h2 : τ2 s3_2 = -s3 := AdjoinRoot.lift_root hτ2_root
    simp only [u, map_mul, map_add, map_ofNat, h1, h2]; ring
  have hτ3_root : Polynomial.eval₂ τ2 (((s3 - 1) * s2 / 2) * α) f3 = 0 := by
    change Polynomial.eval₂ τ2 (((s3 - 1) * s2 / 2) * α) (Polynomial.X ^ 2 - Polynomial.C u) = 0
    rw [eval₂_X_sq_sub_C, hτ2_u]
    linear_combination ((s3 - 1) * s2 / 2) ^ 2 * hα2
      + ((s3 - 1) ^ 2 / 4) * (2 + s2) * (3 + s3) * hs2
      + ((s3 + 1) / 2) * (2 + s2) * hs3
  let τR : K3 →+* K3 := AdjoinRoot.lift τ2 (((s3 - 1) * s2 / 2) * α) hτ3_root
  have hσs2 : σR s2 = -s2 := by
    change σR (AdjoinRoot.of f3 (AdjoinRoot.of f2 s2_1)) = -s2
    rw [AdjoinRoot.lift_of, AdjoinRoot.lift_of]; exact AdjoinRoot.lift_root hσ1_root
  have hσs3 : σR s3 = s3 := by
    change σR (AdjoinRoot.of f3 s3_2) = s3
    rw [AdjoinRoot.lift_of]; exact AdjoinRoot.lift_root hσ2_root
  have hσα : σR α = (s2 - 1) * α := AdjoinRoot.lift_root hσ3_root
  have hτs2 : τR s2 = s2 := by
    change τR (AdjoinRoot.of f3 (AdjoinRoot.of f2 s2_1)) = s2
    rw [AdjoinRoot.lift_of, AdjoinRoot.lift_of]; exact AdjoinRoot.lift_root hτ1_root
  have hτs3 : τR s3 = -s3 := by
    change τR (AdjoinRoot.of f3 s3_2) = -s3
    rw [AdjoinRoot.lift_of]; exact AdjoinRoot.lift_root hτ2_root
  have hτα : τR α = ((s3 - 1) * s2 / 2) * α := AdjoinRoot.lift_root hτ3_root
  have extK3 : ∀ f g : K3 →+* K3, f s2 = g s2 → f s3 = g s3 → f α = g α → f = g := by
    intro f g h2 h3 hα
    apply ringHom_ext_adjoinRoot _ hα
    apply ringHom_ext_adjoinRoot _ h3
    apply ringHom_ext_adjoinRoot_rat
    exact h2
  let σ : K3 ≃ₐ[ℚ] K3 := algEquivOfRingHom σR
  let τ : K3 ≃ₐ[ℚ] K3 := algEquivOfRingHom τR
  have hσ_app : ∀ x : K3, σ x = σR x := fun _ => rfl
  have hτ_app : ∀ x : K3, τ x = τR x := fun _ => rfl
  have hσ2_α : (σ ^ 2) α = -α := by
    change σ (σ α) = -α
    simp only [hσ_app, hσα, hσs2, map_mul, map_sub, map_one]
    linear_combination -α * hs2
  have hτ2_α : (τ ^ 2) α = -α := by
    change τ (τ α) = -α
    simp only [hτ_app, hτα, hτs2, hτs3, map_mul, map_div₀, map_sub, map_one, map_ofNat]
    linear_combination (-(s3 ^ 2 - 1) / 4) * α * hs2 - (1 / 2 : K3) * α * hs3
  have hσ4 : σ ^ 4 = 1 := by
    have h : (σ ^ 4).toRingHom = (1 : K3 ≃ₐ[ℚ] K3).toRingHom := by
      apply extK3
      · change σ (σ (σ (σ s2))) = s2
        simp only [hσ_app, hσs2, map_neg]; ring
      · change σ (σ (σ (σ s3))) = s3
        simp only [hσ_app, hσs3]
      · change (σ ^ 2) ((σ ^ 2) α) = α
        rw [hσ2_α, map_neg, hσ2_α]; ring
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h x
  have hτ2 : τ ^ 2 = σ ^ 2 := by
    have h : (τ ^ 2).toRingHom = (σ ^ 2).toRingHom := by
      apply extK3
      · change τ (τ s2) = σ (σ s2)
        simp only [hτ_app, hσ_app, hτs2, hσs2, map_neg]; ring
      · change τ (τ s3) = σ (σ s3)
        simp only [hτ_app, hσ_app, hτs3, hσs3, map_neg]; ring
      · exact hτ2_α.trans hσ2_α.symm
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h x
  have hrel : σ * τ = τ * σ⁻¹ := by
    have hσinv : σ⁻¹ = σ ^ 3 := by rw [inv_eq_iff_mul_eq_one, ← pow_succ', hσ4]
    rw [hσinv]
    have h : (σ * τ).toRingHom = (τ * σ ^ 3).toRingHom := by
      apply extK3
      · change σ (τ s2) = τ (σ (σ (σ s2)))
        simp only [hσ_app, hτ_app, hσs2, hτs2, map_neg]; ring
      · change σ (τ s3) = τ (σ (σ (σ s3)))
        simp only [hσ_app, hτ_app, hσs3, hτs3, map_neg]
      · change σ (τ α) = τ ((σ ^ 2) (σ α))
        rw [show (σ ^ 2) (σ α) = σ ((σ ^ 2) α) from by change σ (σ (σ α)) = σ (σ (σ α)); rfl]
        rw [hσ2_α, map_neg, map_neg]
        simp only [hσ_app, hτ_app, hσα, hτα, hσs2, hσs3, hτs2, map_mul, map_div₀, map_sub,
          map_one, map_ofNat]
        ring
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h x
  let ρ : QuaternionGroup 2 →* (K3 ≃ₐ[ℚ] K3) := quatHom σ τ hσ4 hτ2 hrel
  have hρ_inj : Function.Injective ρ := by
    apply quatHom_injective
    intro h1
    have hα_eq : (σ ^ 2) α = α := by
      have hval2 : (2 : ZMod 4).val = 2 := rfl
      have := congrArg (fun e : K3 ≃ₐ[ℚ] K3 => e α) h1
      simpa [ρ, quatHom, hval2] using this
    rw [hσ2_α] at hα_eq
    have hα0 : α = 0 := by linear_combination -hα_eq / 2
    rw [hα0, zero_pow (by decide)] at hα2
    have hu0 : u = 0 := ι23.injective (by
      rw [map_zero]
      have hu : ι23 u = (2 + s2) * (3 + s3) := by simp only [u, map_mul, map_add, map_ofNat]; rfl
      rw [hu]; exact hα2.symm)
    exact hnot_sq_u 0 (by simpa using hu0.symm)
  exact ⟨K3, inferInstance, inferInstance, by rw [hdim3]; decide, ρ, hρ_inj⟩

-- ============================================================================
-- Non-abelian 4: D_5 = DihedralGroup 5 via h3(x) = x^5 - 2x^4 + 2x^3 - x^2 + 1 and w^2 = -1/188
-- ============================================================================
lemma irred_h3_mod2 :
    Irreducible ((Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2))) := by
  let h : Polynomial (ZMod 2) := Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1
  have hdeg : h.natDegree = 5 := by
    change (Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2)).natDegree = 5
    compute_degree!
  have hne0 : h ≠ 0 := by intro h0; rw [h0] at hdeg; simp at hdeg
  have hnot_unit : ¬ IsUnit h := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have hmonic_of_ne0 : ∀ p : Polynomial (ZMod 2), p ≠ 0 → p.leadingCoeff = 1 := by
    intro p hp
    have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    generalize p.leadingCoeff = c at hlc ⊢
    fin_cases c
    · exact absurd rfl hlc
    · rfl
  have hno_deg1 : ∀ p : Polynomial (ZMod 2), p.natDegree = 1 → ¬ p ∣ h := by
    intro p hp ⟨q, hq⟩
    have hp0 : p ≠ 0 := by intro h0; rw [h0] at hp; simp at hp
    let c0 : ZMod 2 := p.coeff 0
    have hpeq : p = Polynomial.X + Polynomial.C c0 := by
      ext k
      match k with
      | 0 => simp [c0]
      | 1 =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, add_zero]
        have := hmonic_of_ne0 p hp0
        rwa [Polynomial.leadingCoeff, hp] at this
      | k + 2 =>
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        rw [Polynomial.coeff_add, Polynomial.coeff_X, if_neg (by omega), Polynomial.coeff_C_succ,
          add_zero]
    have hroot : Polynomial.eval c0 h = 0 := by
      rw [hq, Polynomial.eval_mul, hpeq, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      have hself : ∀ c : ZMod 2, c + c = 0 := by decide
      rw [hself c0, zero_mul]
    have hno : ∀ c : ZMod 2, Polynomial.eval c h ≠ 0 := by
      intro c
      simp only [h, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      fin_cases c <;> decide
    exact hno c0 hroot
  have hno_deg2 : ∀ p : Polynomial (ZMod 2), p.natDegree = 2 → ¬ p ∣ h := by
    intro p hp ⟨q, hq⟩
    have hp0 : p ≠ 0 := by intro h0; rw [h0] at hp; simp at hp
    have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hne0 hq
    have hqdeg : q.natDegree = 3 := by
      have := Polynomial.natDegree_mul hp0 hq0
      rw [← hq, hdeg, hp] at this; omega
    let a := p.coeff 1; let b := p.coeff 0
    let c := q.coeff 2; let d := q.coeff 1; let e := q.coeff 0
    have hpeq : p = Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b := by
      ext k
      match k with
      | 0 => simp [b]
      | 1 => simp [a]
      | 2 =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_true, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_C_succ]
        have h12 : (1 : ℕ) ≠ 2 := by decide
        simp [h12]
        have := hmonic_of_ne0 p hp0
        rwa [Polynomial.leadingCoeff, hp] at this
      | k + 3 =>
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    have hqeq : q = Polynomial.X ^ 3 + Polynomial.C c * Polynomial.X ^ 2 +
        Polynomial.C d * Polynomial.X + Polynomial.C e := by
      ext k
      match k with
      | 0 => simp [e]
      | 1 => simp [d]
      | 2 => simp [c]
      | 3 =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_true, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_C_succ]
        have := hmonic_of_ne0 q hq0
        rw [Polynomial.leadingCoeff, hqdeg] at this
        simpa using this
      | k + 4 =>
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    have hprod :
        (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b) *
          (Polynomial.X ^ 3 + Polynomial.C c * Polynomial.X ^ 2 +
            Polynomial.C d * Polynomial.X + Polynomial.C e) =
        Polynomial.X ^ 5 + Polynomial.C (c + a) * Polynomial.X ^ 4 +
          Polynomial.C (d + a * c + b) * Polynomial.X ^ 3 +
          Polynomial.C (e + a * d + b * c) * Polynomial.X ^ 2 +
          Polynomial.C (a * e + b * d) * Polynomial.X + Polynomial.C (b * e) := by
      simp only [map_add, map_mul]; ring
    rw [hpeq, hqeq, hprod] at hq
    have hc0 : (1 : ZMod 2) = b * e := by
      have := congrArg (fun f : Polynomial (ZMod 2) => f.coeff 0) hq
      simp only [h, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at this
      simpa using this
    have hc1 : (0 : ZMod 2) = a * e + b * d := by
      have := congrArg (fun f : Polynomial (ZMod 2) => f.coeff 1) hq
      simp only [h, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at this
      simpa using this
    have hc2 : (1 : ZMod 2) = e + a * d + b * c := by
      have := congrArg (fun f : Polynomial (ZMod 2) => f.coeff 2) hq
      simp only [h, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at this
      simpa using this
    have hc3 : (0 : ZMod 2) = d + a * c + b := by
      have := congrArg (fun f : Polynomial (ZMod 2) => f.coeff 3) hq
      simp only [h, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at this
      simpa using this
    have hc4 : (0 : ZMod 2) = c + a := by
      have := congrArg (fun f : Polynomial (ZMod 2) => f.coeff 4) hq
      simp only [h, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at this
      simpa using this
    have hcontra : ∀ a b c d e : ZMod 2,
        ¬ (1 = b * e ∧ 0 = a * e + b * d ∧ 1 = e + a * d + b * c ∧ 0 = d + a * c + b ∧ 0 = c + a) := by
      decide
    exact hcontra a b c d e ⟨hc0, hc1, hc2, hc3, hc4⟩
  refine ⟨hnot_unit, ?_⟩
  intro p q hq
  by_contra hnu
  push Not at hnu
  obtain ⟨hnp, hnq⟩ := hnu
  have hp0 : p ≠ 0 := by intro h0; rw [h0, zero_mul] at hq; exact hne0 hq
  have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hne0 hq
  have hp_pos : 1 ≤ p.natDegree := by
    by_contra h0
    have h0' : p.natDegree = 0 := by omega
    apply hnp
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0']
    have hc0 : p.coeff 0 ≠ 0 := by
      intro h; apply hp0; rw [Polynomial.eq_C_of_natDegree_eq_zero h0', h, map_zero]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
  have hq_pos : 1 ≤ q.natDegree := by
    by_contra h0
    have h0' : q.natDegree = 0 := by omega
    apply hnq
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0']
    have hc0 : q.coeff 0 ≠ 0 := by
      intro h; apply hq0; rw [Polynomial.eq_C_of_natDegree_eq_zero h0', h, map_zero]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
  have hsum : p.natDegree + q.natDegree = 5 := by
    rw [← Polynomial.natDegree_mul hp0 hq0, ← hq, hdeg]
  have hcases : p.natDegree = 1 ∨ p.natDegree = 2 ∨ q.natDegree = 1 ∨ q.natDegree = 2 := by omega
  rcases hcases with h1 | h2 | h3 | h4
  · exact hno_deg1 p h1 ⟨q, hq⟩
  · exact hno_deg2 p h2 ⟨q, hq⟩
  · exact hno_deg1 q h3 ⟨p, by rw [mul_comm]; exact hq⟩
  · exact hno_deg2 q h4 ⟨p, by rw [mul_comm]; exact hq⟩

lemma realize_D5 : ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
    Module.finrank ℚ K = Fintype.card (DihedralGroup 5) ∧
    ∃ ρ : DihedralGroup 5 →* (K ≃ₐ[ℚ] K), Function.Injective ρ := by
  let hZ : Polynomial ℤ :=
    Polynomial.X ^ 5 - 2 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 - Polynomial.X ^ 2 + 1
  have hhZ_monic : hZ.Monic := by
    have h1 : hZ = Polynomial.X ^ 5 +
        (-2 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 - Polynomial.X ^ 2 + 1) := by
      simp only [hZ]; ring
    rw [h1]
    apply Polynomial.monic_X_pow_add
    calc (-2 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 - Polynomial.X ^ 2 + 1 : Polynomial ℤ).degree
        ≤ 4 := by compute_degree!
      _ < 5 := by decide
  have hhZ_map2 : hZ.map (Int.castRingHom (ZMod 2)) =
      (Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2)) := by
    simp only [hZ, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
    have h20 : (2 : Polynomial (ZMod 2)) = 0 := by
      rw [← Polynomial.C_ofNat]; change Polynomial.C (2 : ZMod 2) = 0
      rw [show (2 : ZMod 2) = 0 from rfl, map_zero]
    have hneg : -(Polynomial.X ^ 2 : Polynomial (ZMod 2)) = Polynomial.X ^ 2 := by
      ext k; simp only [Polynomial.coeff_neg]
      have h : ∀ c : ZMod 2, -c = c := by decide
      exact h _
    rw [h20, zero_mul, sub_zero, zero_mul, add_zero, sub_eq_add_neg, hneg]
  have hhZ_irred : Irreducible hZ :=
    Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) hZ hhZ_monic
      (by rw [hhZ_map2]; exact irred_h3_mod2)
  let hQ : Polynomial ℚ := hZ.map (Int.castRingHom ℚ)
  have hhQ_irred : Irreducible hQ :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hhZ_monic.isPrimitive).mp hhZ_irred
  have hhQ_eq : hQ = Polynomial.X ^ 5 - 2 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 -
      Polynomial.X ^ 2 + 1 := by
    simp [hQ, hZ]
  have hhQ_deg : hQ.natDegree = 5 := by
    rw [hhQ_eq]; compute_degree!
  have : Fact (Irreducible hQ) := ⟨hhQ_irred⟩
  let K1 := AdjoinRoot hQ
  have hdim1 : Module.finrank ℚ K1 = 5 := by
    rw [adjoinRoot_finrank hhQ_irred, hhQ_deg]
  have : FiniteDimensional ℚ K1 := Module.finite_of_finrank_pos (by rw [hdim1]; decide)
  let θ1 : K1 := AdjoinRoot.root hQ
  have heval_hQ : ∀ {R : Type} [CommRing R] (f : ℚ →+* R) (x : R),
      Polynomial.eval₂ f x hQ = x ^ 5 - 2 * x ^ 4 + 2 * x ^ 3 - x ^ 2 + 1 := by
    intro R _ f x
    rw [hhQ_eq]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_one, Polynomial.eval₂_ofNat]
  have hθ1 : θ1 ^ 5 - 2 * θ1 ^ 4 + 2 * θ1 ^ 3 - θ1 ^ 2 + 1 = 0 := by
    have h0 := AdjoinRoot.eval₂_root hQ
    rw [heval_hQ (AdjoinRoot.of hQ) θ1] at h0
    exact h0
  have hreal_exists : ∃ r : ℝ, Polynomial.eval₂ (algebraMap ℚ ℝ) r hQ = 0 := by
    let g : ℝ → ℝ := fun x => x ^ 5 - 2 * x ^ 4 + 2 * x ^ 3 - x ^ 2 + 1
    have hcont : ContinuousOn g (Set.Icc (-1 : ℝ) 0) := by
      have : Continuous g := by fun_prop
      exact this.continuousOn
    have h0mem : (0 : ℝ) ∈ Set.Icc (g (-1)) (g 0) := by
      simp only [g, Set.mem_Icc]; norm_num
    obtain ⟨r, _, hr⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hcont h0mem
    refine ⟨r, ?_⟩
    rw [heval_hQ (algebraMap ℚ ℝ) r]
    exact hr
  obtain ⟨r_real, hr_real⟩ := hreal_exists
  let emb : K1 →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) r_real hr_real
  have hnot_sq : ∀ x : K1, x ^ 2 ≠ (-1 / 188 : K1) := by
    intro x hx
    have h := congrArg emb hx
    rw [map_pow, map_div₀, map_neg, map_one, map_ofNat] at h
    linarith [sq_nonneg (emb x)]
  let f2 : Polynomial K1 := Polynomial.X ^ 2 - Polynomial.C (-1 / 188 : K1)
  have hf2_irred : Irreducible f2 := irred_X_sq_sub_C hnot_sq
  have : Fact (Irreducible f2) := ⟨hf2_irred⟩
  let K2 := AdjoinRoot f2
  have : CharZero K2 := charZero_of_ringHom (AdjoinRoot.of f2) (AdjoinRoot.of f2).injective
  have hdim12 : Module.finrank K1 K2 = 2 := by
    rw [adjoinRoot_finrank hf2_irred]
    have heq : f2 = Polynomial.X ^ 2 + Polynomial.C (1 / 188 : K1) := by
      simp only [f2, sub_eq_add_neg, ← map_neg]; congr 2; ring
    rw [heq, Polynomial.natDegree_X_pow_add_C]
  have : FiniteDimensional K1 K2 := Module.finite_of_finrank_pos (by rw [hdim12]; decide)
  have hdim2 : Module.finrank ℚ K2 = 10 := by
    rw [finrank_tower_rat (F := K1), hdim1, hdim12]
  have : FiniteDimensional ℚ K2 := Module.finite_of_finrank_pos (by rw [hdim2]; decide)
  let ι : K1 →+* K2 := AdjoinRoot.of f2
  let θ : K2 := ι θ1
  let w : K2 := AdjoinRoot.root f2
  have hH : θ ^ 5 - 2 * θ ^ 4 + 2 * θ ^ 3 - θ ^ 2 + 1 = 0 := by
    have h0 : ι (θ1 ^ 5 - 2 * θ1 ^ 4 + 2 * θ1 ^ 3 - θ1 ^ 2 + 1) = 0 := by rw [hθ1, map_zero]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] at h0
    exact h0
  have hW : w ^ 2 + 1 / 188 = 0 := by
    have h0 : Polynomial.eval₂ (AdjoinRoot.of f2) w (Polynomial.X ^ 2 - Polynomial.C (-1 / 188 : K1)) = 0 :=
      AdjoinRoot.eval₂_root f2
    rw [eval₂_X_sq_sub_C, map_div₀, map_neg, map_one, map_ofNat] at h0
    linear_combination h0
  let α1 : K2 := (1 - θ + θ ^ 2 - θ ^ 3 + θ ^ 4) / 2 + (1 - 5 * θ + 11 * θ ^ 2 - 5 * θ ^ 3 - 3 * θ ^ 4) * w
  let α2 : K2 := (1 - θ ^ 2 + θ ^ 3 - θ ^ 4) / 2 + (5 - 12 * θ + 7 * θ ^ 2 + θ ^ 3 + θ ^ 4) * w
  let α3 : K2 := (1 - θ ^ 2 + θ ^ 3 - θ ^ 4) / 2 - (5 - 12 * θ + 7 * θ ^ 2 + θ ^ 3 + θ ^ 4) * w
  let α4 : K2 := (1 - θ + θ ^ 2 - θ ^ 3 + θ ^ 4) / 2 - (1 - 5 * θ + 11 * θ ^ 2 - 5 * θ ^ 3 - 3 * θ ^ 4) * w
  have ha1_2 : α1 ^ 2 = ((-1 / 2 : K2) * θ + θ ^ 2 - θ ^ 3 + (1 / 2 : K2) * θ ^ 4) +
      (-9 * θ + 26 * θ ^ 2 - 18 * θ ^ 3 + 7 * θ ^ 4) * w := by
    simp only [α1]
    linear_combination
      (((23 / 94 : K2) + (5 / 94 : K2) * θ - (12 / 47 : K2) * θ ^ 2 + (19 / 94 : K2) * θ ^ 3) +
        (1 + 3 * θ - 8 * θ ^ 2 - 3 * θ ^ 3) * w) * hH +
      (1 - 10 * θ + 47 * θ ^ 2 - 120 * θ ^ 3 + 165 * θ ^ 4 - 80 * θ ^ 5 - 41 * θ ^ 6 +
        30 * θ ^ 7 + 9 * θ ^ 8) * hW
  have ha1_3 : α1 ^ 3 = ((-1 / 2 : K2) + θ ^ 2 - (3 / 2 : K2) * θ ^ 3 + (1 / 2 : K2) * θ ^ 4) +
      (3 - 18 * θ + 26 * θ ^ 2 - 21 * θ ^ 3 + 9 * θ ^ 4) * w := by
    rw [show α1 ^ 3 = α1 ^ 2 * α1 by ring, ha1_2]
    simp only [α1]
    linear_combination
      (((1 / 2 : K2) - (19 / 94 : K2) * θ - (6 / 47 : K2) * θ ^ 2 + (17 / 47 : K2) * θ ^ 3) +
        (-3 + 13 * θ - 8 * θ ^ 2 + 2 * θ ^ 3) * w) * hH +
      (-9 * θ + 71 * θ ^ 2 - 247 * θ ^ 3 + 428 * θ ^ 4 - 336 * θ ^ 5 + 89 * θ ^ 6 +
        19 * θ ^ 7 - 21 * θ ^ 8) * hW
  have ha1_4 : α1 ^ 4 = ((-1 / 2 : K2) + θ - (1 / 2 : K2) * θ ^ 3) +
      (9 - 26 * θ + 18 * θ ^ 2 - 7 * θ ^ 3) * w := by
    rw [show α1 ^ 4 = α1 ^ 3 * α1 by ring, ha1_3]
    simp only [α1]
    linear_combination
      (((11 / 47 : K2) - (27 / 47 : K2) * θ - (29 / 94 : K2) * θ ^ 2 + (37 / 94 : K2) * θ ^ 3) +
        (-8 + 18 * θ - 7 * θ ^ 2 + 3 * θ ^ 3) * w) * hH +
      (3 - 33 * θ + 149 * θ ^ 2 - 364 * θ ^ 3 + 481 * θ ^ 4 - 352 * θ ^ 5 + 126 * θ ^ 6 +
        18 * θ ^ 7 - 27 * θ ^ 8) * hW
  have ha1_5 : α1 ^ 5 = ((-1 : K2) + (3 / 2 : K2) * θ - θ ^ 2 + θ ^ 3 - (1 / 2 : K2) * θ ^ 4) +
      (12 - 25 * θ + 10 * θ ^ 2 + 10 * θ ^ 3 - 11 * θ ^ 4) * w := by
    rw [show α1 ^ 5 = α1 ^ 4 * α1 by ring, ha1_4]
    simp only [α1]
    linear_combination
      (((33 / 47 : K2) - (35 / 94 : K2) * θ - (17 / 47 : K2) * θ ^ 2) +
        (-8 + 11 * θ - 2 * θ ^ 2) * w) * hH +
      (9 - 71 * θ + 247 * θ ^ 2 - 428 * θ ^ 3 + 336 * θ ^ 4 - 89 * θ ^ 5 - 19 * θ ^ 6 +
        21 * θ ^ 7) * hW
  have hr1_root : Polynomial.eval₂ (algebraMap ℚ K2) α1 hQ = 0 := by
    rw [heval_hQ (algebraMap ℚ K2) α1, ha1_5, ha1_4, ha1_3, ha1_2]; ring
  let r1 : K1 →+* K2 := AdjoinRoot.lift (algebraMap ℚ K2) α1 hr1_root
  have hr2_root : Polynomial.eval₂ r1 w f2 = 0 := by
    change Polynomial.eval₂ r1 w (Polynomial.X ^ 2 - Polynomial.C (-1 / 188 : K1)) = 0
    rw [eval₂_X_sq_sub_C, map_div₀, map_neg, map_one, map_ofNat]
    linear_combination hW
  let rR : K2 →+* K2 := AdjoinRoot.lift r1 w hr2_root
  have hs2_root : Polynomial.eval₂ ι (-w) f2 = 0 := by
    change Polynomial.eval₂ ι (-w) (Polynomial.X ^ 2 - Polynomial.C (-1 / 188 : K1)) = 0
    rw [eval₂_X_sq_sub_C, map_div₀, map_neg, map_one, map_ofNat]
    linear_combination hW
  let sR : K2 →+* K2 := AdjoinRoot.lift ι (-w) hs2_root
  have hrθ : rR θ = α1 := by
    change rR (AdjoinRoot.of f2 θ1) = α1
    rw [AdjoinRoot.lift_of]; exact AdjoinRoot.lift_root hr1_root
  have hrw : rR w = w := AdjoinRoot.lift_root hr2_root
  have hsθ : sR θ = θ := AdjoinRoot.lift_of hs2_root
  have hsw : sR w = -w := AdjoinRoot.lift_root hs2_root
  have hr_a1 : rR α1 = α2 := by
    simp only [α1, α2, map_add, map_sub, map_mul, map_div₀, map_pow, map_one, map_ofNat, hrθ, hrw]
    rw [ha1_4, ha1_3, ha1_2]
    linear_combination (-47 + 94 * θ + 47 * θ ^ 2 - 47 * θ ^ 3 + 47 * θ ^ 4) * hW
  have hr_a2 : rR α2 = α3 := by
    simp only [α2, α3, map_add, map_sub, map_mul, map_div₀, map_pow, map_one, map_ofNat, hrθ, hrw]
    rw [ha1_4, ha1_3, ha1_2]
    linear_combination (-47 * θ + 94 * θ ^ 2 - 94 * θ ^ 3 + 94 * θ ^ 4) * hW
  have hr_a3 : rR α3 = α4 := by
    simp only [α3, α4, map_add, map_sub, map_mul, map_div₀, map_pow, map_one, map_ofNat, hrθ, hrw]
    rw [ha1_4, ha1_3, ha1_2]
    linear_combination (47 * θ - 94 * θ ^ 2 + 94 * θ ^ 3 - 94 * θ ^ 4) * hW
  have hr_a4 : rR α4 = θ := by
    simp only [α4, map_add, map_sub, map_mul, map_div₀, map_pow, map_one, map_ofNat, hrθ, hrw]
    rw [ha1_4, ha1_3, ha1_2]
    linear_combination (47 - 94 * θ - 47 * θ ^ 2 + 47 * θ ^ 3 - 47 * θ ^ 4) * hW
  have extK2 : ∀ f g : K2 →+* K2, f θ = g θ → f w = g w → f = g := by
    intro f g hfθ hfw
    apply ringHom_ext_adjoinRoot _ hfw
    apply ringHom_ext_adjoinRoot_rat
    exact hfθ
  let r : K2 ≃ₐ[ℚ] K2 := algEquivOfRingHom rR
  let s : K2 ≃ₐ[ℚ] K2 := algEquivOfRingHom sR
  have hr_app : ∀ x : K2, r x = rR x := fun _ => rfl
  have hs_app : ∀ x : K2, s x = sR x := fun _ => rfl
  have hr5 : r ^ 5 = 1 := by
    have h : (r ^ 5).toRingHom = (1 : K2 ≃ₐ[ℚ] K2).toRingHom := by
      apply extK2
      · change r (r (r (r (r θ)))) = θ
        simp only [hr_app, hrθ, hr_a1, hr_a2, hr_a3, hr_a4]
      · change r (r (r (r (r w)))) = w
        simp only [hr_app, hrw]
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h x
  have hs2 : s ^ 2 = 1 := by
    have h : (s ^ 2).toRingHom = (1 : K2 ≃ₐ[ℚ] K2).toRingHom := by
      apply extK2
      · change s (s θ) = θ
        simp only [hs_app, hsθ]
      · change s (s w) = w
        simp only [hs_app, hsw, map_neg]; ring
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h x
  have hrel : r * s = s * r⁻¹ := by
    have hrinv : r⁻¹ = r ^ 4 := by rw [inv_eq_iff_mul_eq_one, ← pow_succ', hr5]
    rw [hrinv]
    have h : (r * s).toRingHom = (s * r ^ 4).toRingHom := by
      apply extK2
      · change r (s θ) = s (r (r (r (r θ))))
        simp only [hr_app, hs_app, hsθ, hrθ, hr_a1, hr_a2, hr_a3]
        simp only [α1, α4, map_add, map_sub, map_mul, map_div₀, map_pow, map_one, map_ofNat,
          hsθ, hsw]
        ring
      · change r (s w) = s (r (r (r (r w))))
        simp only [hr_app, hs_app, hrw, hsw, map_neg]
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h x
  let ρ : DihedralGroup 5 →* (K2 ≃ₐ[ℚ] K2) := dihedralHom 5 r s hr5 hs2 hrel
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hρ_inj : Function.Injective ρ := by
    apply dihedralHom_injective_of_prime 5 (by decide)
    intro h1
    have hθ_eq : α1 = θ := by
      have hval1 : (1 : ZMod 5).val = 1 := rfl
      have := congrArg (fun e : K2 ≃ₐ[ℚ] K2 => e θ) h1
      simpa [ρ, dihedralHom, hval1, hr_app, hrθ] using this
    have hs_eq : α4 = θ := by
      have := congrArg sR hθ_eq
      simp only [α1, map_add, map_sub, map_mul, map_div₀, map_pow, map_one, map_ofNat,
        hsθ, hsw] at this
      have h4 : α4 = (1 - θ + θ ^ 2 - θ ^ 3 + θ ^ 4) / 2 +
          (1 - 5 * θ + 11 * θ ^ 2 - 5 * θ ^ 3 - 3 * θ ^ 4) * (-w) := by simp only [α4]; ring
      rw [h4]; exact this
    have hdiff : (1 - 5 * θ + 11 * θ ^ 2 - 5 * θ ^ 3 - 3 * θ ^ 4) * w = 0 := by
      have hsub : α1 - α4 = 0 := by rw [hθ_eq, hs_eq, sub_self]
      simp only [α1, α4] at hsub
      linear_combination hsub / 2
    have hw_ne : w ≠ 0 := by intro h0; rw [h0] at hW; norm_num at hW
    have hq0 : (1 - 5 * θ + 11 * θ ^ 2 - 5 * θ ^ 3 - 3 * θ ^ 4 : K2) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_right hw_ne
    have hq1_0 : (1 - 5 * θ1 + 11 * θ1 ^ 2 - 5 * θ1 ^ 3 - 3 * θ1 ^ 4 : K1) = 0 := by
      apply ι.injective
      rw [map_zero]
      simpa only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat] using hq0
    let qP : Polynomial ℚ := 1 - 5 * Polynomial.X + 11 * Polynomial.X ^ 2 -
      5 * Polynomial.X ^ 3 - 3 * Polynomial.X ^ 4
    have hqP_mk : AdjoinRoot.mk hQ qP = 0 := by
      rw [← AdjoinRoot.aeval_eq]
      simp only [qP, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X]
      exact hq1_0
    have hdvd : hQ ∣ qP := AdjoinRoot.mk_eq_zero.mp hqP_mk
    have hqP_ne : qP ≠ 0 := by
      intro h0
      have := congrArg (fun p : Polynomial ℚ => p.coeff 0) h0
      simp [qP] at this
    have hle : hQ.natDegree ≤ qP.natDegree := Polynomial.natDegree_le_of_dvd hdvd hqP_ne
    have hqP_deg : qP.natDegree ≤ 4 := by
      simp only [qP]; compute_degree!
    omega
  exact ⟨K2, inferInstance, inferInstance, by rw [hdim2]; decide, ρ, hρ_inj⟩

-- Section 4:Classification of finite groups of order <= 10 (and != 2)
-- ============================================================================

lemma mulEquiv_cyclic_of_orderOf {G : Type*} [Group G] [Fintype G] {n : ℕ} [NeZero n]
    (hcard : Fintype.card G = n) (a : G) (ha : orderOf a = n) :
    Nonempty (G ≃* Multiplicative (ZMod n)) := by
  let f : Multiplicative (ZMod n) →* G :=
    { toFun := fun x => a ^ x.toAdd.val
      map_one' := by simp
      map_mul' := fun x y => by
        change a ^ (x.toAdd + y.toAdd).val = a ^ x.toAdd.val * a ^ y.toAdd.val
        rw [← pow_add, ZMod.val_add, pow_eq_pow_iff_modEq, ha]
        exact Nat.mod_modEq _ _ }
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · intro x y hxy
      change a ^ x.toAdd.val = a ^ y.toAdd.val at hxy
      rw [pow_eq_pow_iff_modEq, ha] at hxy
      rw [Nat.ModEq, Nat.mod_eq_of_lt x.toAdd.val_lt, Nat.mod_eq_of_lt y.toAdd.val_lt] at hxy
      exact Multiplicative.toAdd.injective (ZMod.val_injective n hxy)
    · rw [Fintype.card_multiplicative, ZMod.card, hcard]
  exact ⟨(MulEquiv.ofBijective f hbij).symm⟩

lemma mulEquiv_cyclic_of_prime {G : Type*} [Group G] [Fintype G] {p : ℕ} [Fact p.Prime]
    (hcard : Fintype.card G = p) : Nonempty (G ≃* Multiplicative (ZMod p)) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : IsCyclic G := isCyclic_of_prime_card (p := p) (by rw [Nat.card_eq_fintype_card]; exact hcard)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf g = p := by
    rw [← hcard, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hg]
  exact mulEquiv_cyclic_of_orderOf hcard g hord

lemma mulEquiv_prod_cyclic {G : Type*} [Group G] [Fintype G] {m n : ℕ} [NeZero m] [NeZero n]
    (hcard : Fintype.card G = m * n) (a b : G)
    (hcomm : a * b = b * a) (ha : orderOf a = m) (hb : b ^ n = 1)
    (hdisj : ∀ k : ℕ, 0 < k → k < n → b ^ k ∉ Subgroup.zpowers a) :
    Nonempty (G ≃* Multiplicative (ZMod m) × Multiplicative (ZMod n)) := by
  have ha_pow : ∀ k : ℕ, a ^ (k % m) = a ^ k := by
    intro k
    rw [pow_eq_pow_iff_modEq, ha]
    exact Nat.mod_modEq k m
  have hb_pow : ∀ k : ℕ, b ^ (k % n) = b ^ k := by
    intro k
    have hdiv : k = n * (k / n) + k % n := (Nat.div_add_mod k n).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, hb, one_pow, one_mul]
  have hab_pow : ∀ i j : ℕ, a ^ i * b ^ j = b ^ j * a ^ i := fun i j =>
    (Commute.pow_right (Commute.pow_left hcomm i) j).eq
  let f : Multiplicative (ZMod m) × Multiplicative (ZMod n) →* G :=
    { toFun := fun p => a ^ p.1.toAdd.val * b ^ p.2.toAdd.val
      map_one' := by simp
      map_mul' := fun x y => by
        change a ^ (x.1.toAdd + y.1.toAdd).val * b ^ (x.2.toAdd + y.2.toAdd).val =
          (a ^ x.1.toAdd.val * b ^ x.2.toAdd.val) * (a ^ y.1.toAdd.val * b ^ y.2.toAdd.val)
        rw [ZMod.val_add, ZMod.val_add, ha_pow, hb_pow, pow_add, pow_add]
        calc a ^ x.1.toAdd.val * a ^ y.1.toAdd.val * (b ^ x.2.toAdd.val * b ^ y.2.toAdd.val)
            = a ^ x.1.toAdd.val * (a ^ y.1.toAdd.val * b ^ x.2.toAdd.val) * b ^ y.2.toAdd.val := by
                rw [mul_assoc, mul_assoc, mul_assoc]
          _ = a ^ x.1.toAdd.val * (b ^ x.2.toAdd.val * a ^ y.1.toAdd.val) * b ^ y.2.toAdd.val := by
                rw [hab_pow]
          _ = (a ^ x.1.toAdd.val * b ^ x.2.toAdd.val) * (a ^ y.1.toAdd.val * b ^ y.2.toAdd.val) := by
                rw [mul_assoc, mul_assoc, mul_assoc] }
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_one]
      intro p hp
      change a ^ p.1.toAdd.val * b ^ p.2.toAdd.val = 1 at hp
      have hbp : b ^ p.2.toAdd.val ∈ Subgroup.zpowers a := by
        have h1 : b ^ p.2.toAdd.val = (a ^ p.1.toAdd.val)⁻¹ := eq_inv_of_mul_eq_one_right hp
        rw [h1]
        exact inv_mem (Subgroup.pow_mem _ (Subgroup.mem_zpowers a) _)
      have hp2 : p.2.toAdd.val = 0 := by
        by_contra h0
        exact hdisj p.2.toAdd.val (Nat.pos_of_ne_zero h0) p.2.toAdd.val_lt hbp
      have hp2' : p.2 = 1 :=
        Multiplicative.toAdd.injective (ZMod.val_injective n (hp2.trans ZMod.val_zero.symm))
      rw [hp2, pow_zero, mul_one] at hp
      have hp1 : p.1.toAdd.val = 0 := by
        have h1 : a ^ p.1.toAdd.val = a ^ 0 := by simpa using hp
        rw [pow_eq_pow_iff_modEq, ha, Nat.ModEq, Nat.mod_eq_of_lt p.1.toAdd.val_lt] at h1
        simpa using h1
      have hp1' : p.1 = 1 :=
        Multiplicative.toAdd.injective (ZMod.val_injective m (hp1.trans ZMod.val_zero.symm))
      exact Prod.ext hp1' hp2'
    · simp [hcard]
  exact ⟨(MulEquiv.ofBijective f hbij).symm⟩

lemma classify_prime_sq {G : Type*} [Group G] [Fintype G] {p : ℕ} [Fact p.Prime]
    (hcard : Fintype.card G = p ^ 2) :
    Nonempty (G ≃* Multiplicative (ZMod (p ^ 2))) ∨
      Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hcomm_inst : IsMulCommutative G :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq (by rw [Nat.card_eq_fintype_card]; exact hcard)
  by_cases hcyc : ∃ a : G, orderOf a = p ^ 2
  · obtain ⟨a, ha⟩ := hcyc
    exact Or.inl (mulEquiv_cyclic_of_orderOf hcard a ha)
  · right
    push Not at hcyc
    have hpowp : ∀ x : G, x ^ p = 1 := by
      intro x
      have hdvd : orderOf x ∣ p ^ 2 := by rw [← hcard]; exact orderOf_dvd_card
      rw [Nat.dvd_prime_pow hp] at hdvd
      obtain ⟨k, hk, heq⟩ := hdvd
      have hklt : k < 2 := by
        by_contra hge
        have : k = 2 := by omega
        subst this; exact hcyc x heq
      have hk1 : k = 0 ∨ k = 1 := by omega
      rcases hk1 with rfl | rfl
      · simp at heq; rw [heq, one_pow]
      · simp at heq; rw [← heq]; exact pow_orderOf_eq_one x
    have hcard_gt1 : 1 < Fintype.card G := by
      rw [hcard]; have := hp.two_le; nlinarith
    obtain ⟨a, ha1⟩ := Fintype.exists_ne_of_one_lt_card hcard_gt1 (1 : G)
    have ha_ord : orderOf a = p := by
      have hdvd : orderOf a ∣ p := orderOf_dvd_of_pow_eq_one (hpowp a)
      exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (fun h1 => ha1 (orderOf_eq_one_iff.mp h1))
    have hcard_za : Nat.card (Subgroup.zpowers a) = p := by
      rw [Nat.card_zpowers, ha_ord]
    have hne_top : Subgroup.zpowers a ≠ ⊤ := by
      intro htop
      have h1 : Nat.card (Subgroup.zpowers a) = Fintype.card G := by
        rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]
      rw [hcard_za, hcard] at h1
      have := hp.two_le; nlinarith
    have hex_b : ∃ b : G, b ∉ Subgroup.zpowers a := by
      by_contra hall; push Not at hall
      exact hne_top (eq_top_iff.mpr fun x _ => hall x)
    obtain ⟨b, hb⟩ := hex_b
    refine mulEquiv_prod_cyclic (m := p) (n := p) (by rw [hcard, sq]) a b
      (hcomm_inst.is_comm.comm a b) ha_ord (hpowp b) ?_
    intro k hk0 hkp hbk
    have hcop : Nat.Coprime k p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk0 hkp)).symm
    have huv := Nat.gcd_eq_gcd_ab k p
    rw [hcop.gcd_eq_one] at huv
    have hb_in : b ∈ Subgroup.zpowers a := by
      have h1 : b ^ (1 : ℤ) = (b ^ k) ^ (k.gcdA p) * (b ^ p) ^ (k.gcdB p) := by
        rw [← zpow_natCast b k, ← zpow_natCast b p, ← zpow_mul, ← zpow_mul, ← zpow_add]
        have h1' : (1 : ℤ) = (k : ℤ) * k.gcdA p + (p : ℤ) * k.gcdB p := by
          simpa using huv
        rw [h1']
      rw [zpow_one, hpowp b, one_zpow, mul_one] at h1
      rw [h1]
      exact Subgroup.zpow_mem _ hbk (k.gcdA p)
    exact hb hb_in

lemma classify_two_mul_prime {G : Type*} [Group G] [Fintype G] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hcard : Fintype.card G = 2 * p) :
    Nonempty (G ≃* Multiplicative (ZMod (2 * p))) ∨ Nonempty (G ≃* DihedralGroup p) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (2 * p) := ⟨mul_ne_zero (by decide) hp.ne_zero⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card p (by rw [hcard]; exact dvd_mul_left p 2)
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card 2 (by rw [hcard]; exact dvd_mul_right 2 p)
  have ha_pow : a ^ p = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
  have hb_pow : b ^ 2 = 1 := by rw [← hb]; exact pow_orderOf_eq_one b
  have hb_inv : b⁻¹ = b := by rw [inv_eq_iff_mul_eq_one, ← sq, hb_pow]
  let H : Subgroup G := Subgroup.zpowers a
  have hH_card : Nat.card H = p := by rw [Nat.card_zpowers, ha]
  have hH_idx : H.index = 2 := by
    have hlag := Subgroup.card_mul_index H
    rw [hH_card, Nat.card_eq_fintype_card, hcard] at hlag
    have hp0 : 0 < p := hp.pos
    nlinarith
  have hH_norm : H.Normal := Subgroup.normal_of_index_eq_two hH_idx
  have hconj : b * a * b⁻¹ ∈ H := hH_norm.conj_mem a (Subgroup.mem_zpowers a) b
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hconj
  let kz : ZMod p := (k : ZMod p)
  have ha_conj : b * a * b⁻¹ = a ^ kz.val := by
    rw [← hk]
    have hdiv : k = (p : ℤ) * (k / p) + k % p := (Int.mul_ediv_add_emod k p).symm
    have hmod_nonneg : 0 ≤ k % p := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hp.ne_zero)
    have hmod_lt : (k % p).toNat < p := by
      have := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hp.pos)
      omega
    have hval : kz.val = (k % p).toNat := by
      have h1 : kz = (((k % p).toNat : ℕ) : ZMod p) := by
        have hcast : (((k % p).toNat : ℕ) : ZMod p) = ((k % p : ℤ) : ZMod p) := by
          rw [← Int.cast_natCast, Int.ofNat_toNat, max_eq_left hmod_nonneg]
        rw [hcast]
        exact (ZMod.intCast_eq_intCast_iff k (k % p) p).mpr (by rw [Int.ModEq, Int.emod_emod])
      rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt hmod_lt]
    rw [hval]
    conv_lhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, ha_pow, one_zpow, one_mul]
    rw [← zpow_natCast, Int.ofNat_toNat, max_eq_left hmod_nonneg]
  have hconj_pow : ∀ n : ℕ, b * a ^ n * b⁻¹ = (b * a * b⁻¹) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, ← ih]
      group
  have hk2 : kz ^ 2 = 1 := by
    have hconj2 : a = a ^ (kz.val * kz.val) := by
      calc a = (b * b) * a * (b * b) := by rw [← sq, hb_pow, one_mul, mul_one]
        _ = b * (b * a * b⁻¹) * b⁻¹ := by rw [hb_inv]; group
        _ = b * a ^ kz.val * b⁻¹ := by rw [ha_conj]
        _ = (b * a * b⁻¹) ^ kz.val := hconj_pow kz.val
        _ = (a ^ kz.val) ^ kz.val := by rw [ha_conj]
        _ = a ^ (kz.val * kz.val) := by rw [← pow_mul]
    have hmod : a ^ 1 = a ^ (kz.val * kz.val) := by simpa using hconj2
    rw [pow_eq_pow_iff_modEq, ha] at hmod
    have h1 : ((1 : ℕ) : ZMod p) = ((kz.val * kz.val : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff 1 (kz.val * kz.val) p).mpr hmod
    push_cast at h1
    rw [ZMod.natCast_zmod_val] at h1
    rw [sq, ← h1]
  have hk_cases : kz = 1 ∨ kz = -1 := by
    have h0 : (kz - 1) * (kz + 1) = 0 := by linear_combination hk2
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  rcases hk_cases with hk1 | hkm1
  · left
    have hval1 : kz.val = 1 := by
      rw [hk1]
      have : (1 : ZMod p) = ((1 : ℕ) : ZMod p) := Nat.cast_one.symm
      rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt hp.one_lt]
    have hcomm : Commute a b := by
      rw [Commute, SemiconjBy]
      have h1 : b * a * b⁻¹ = a := by simpa [hval1] using ha_conj
      calc a * b = (b * a * b⁻¹) * b := by rw [h1]
        _ = b * a := by group
    have hcop : Nat.Coprime (orderOf a) (orderOf b) := by
      rw [ha, hb]
      exact (hp.coprime_iff_not_dvd.mpr fun hd =>
        hp2 (le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le))
    have hab_ord : orderOf (a * b) = 2 * p := by
      rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, ha, hb, mul_comm]
    exact mulEquiv_cyclic_of_orderOf hcard (a * b) hab_ord
  · right
    have hvalm1 : kz.val = p - 1 := by
      rw [hkm1]
      have hm1 : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
        rw [Nat.cast_sub hp.one_le, ZMod.natCast_self, zero_sub, Nat.cast_one]
      rw [hm1, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := hp.pos; omega)]
    have hrel : a * b = b * a⁻¹ := by
      have h1 : b * a * b⁻¹ = a ^ (p - 1) := by rw [← hvalm1]; exact ha_conj
      have hap1 : a ^ (p - 1) = a⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← pow_succ, Nat.sub_add_cancel hp.one_le, ha_pow]
      rw [hap1] at h1
      have h2 : b * a⁻¹ * b⁻¹ = a := by
        calc b * a⁻¹ * b⁻¹ = (b * a * b⁻¹)⁻¹ := by group
          _ = (a⁻¹)⁻¹ := by rw [h1]
          _ = a := inv_inv a
      calc a * b = (b * a⁻¹ * b⁻¹) * b := by rw [h2]
        _ = b * a⁻¹ := by group
    let f : DihedralGroup p →* G := dihedralHom p a b ha_pow hb_pow hrel
    have hfa : f (DihedralGroup.r 1) ≠ 1 := by
      have hval1 : (1 : ZMod p).val = 1 := by
        have : (1 : ZMod p) = ((1 : ℕ) : ZMod p) := Nat.cast_one.symm
        rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt hp.one_lt]
      change a ^ (1 : ZMod p).val ≠ 1
      rw [hval1, pow_one]
      intro ha1; rw [ha1, orderOf_one] at ha; have := hp.two_le; omega
    have hbij : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨dihedralHom_injective_of_prime p hp2 f hfa, ?_⟩
      rw [DihedralGroup.card, hcard]
    exact ⟨(MulEquiv.ofBijective f hbij).symm⟩

lemma classify_eight {G : Type*} [Group G] [Fintype G] (hcard : Fintype.card G = 8) :
    Nonempty (G ≃* Multiplicative (ZMod 8)) ∨
    Nonempty (G ≃* Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) ∨
    Nonempty (G ≃* (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) × Multiplicative (ZMod 2)) ∨
    Nonempty (G ≃* DihedralGroup 4) ∨
    Nonempty (G ≃* QuaternionGroup 2) := by
  classical
  by_cases h8 : ∃ a : G, orderOf a = 8
  · obtain ⟨a, ha⟩ := h8
    exact Or.inl (mulEquiv_cyclic_of_orderOf hcard a ha)
  · push Not at h8
    by_cases h4 : ∃ a : G, orderOf a = 4
    · obtain ⟨a, ha⟩ := h4
      have ha4 : a ^ 4 = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
      have ha2_ne : a ^ 2 ≠ 1 := by
        intro h2
        have hdvd := orderOf_dvd_of_pow_eq_one h2
        rw [ha] at hdvd; norm_num at hdvd
      let H : Subgroup G := Subgroup.zpowers a
      have hH_card : Nat.card H = 4 := by rw [Nat.card_zpowers, ha]
      have hH_idx : H.index = 2 := by
        have hlag := Subgroup.card_mul_index H
        rw [hH_card, Nat.card_eq_fintype_card, hcard] at hlag; omega
      have hH_norm : H.Normal := Subgroup.normal_of_index_eq_two hH_idx
      have hex_b : ∃ b : G, b ∉ H := by
        by_contra hall; push Not at hall
        have htop : H = ⊤ := eq_top_iff.mpr fun x _ => hall x
        have h1 : Nat.card H = Fintype.card G := by
          rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]
        omega
      obtain ⟨b, hb⟩ := hex_b
      have hH_mem_pow : ∀ x ∈ H, x = 1 ∨ x = a ∨ x = a ^ 2 ∨ x = a ^ 3 := by
        intro x hx
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        have hdiv : k = 4 * (k / 4) + k % 4 := (Int.mul_ediv_add_emod k 4).symm
        have hmod_ge : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
        have hmod_lt : k % 4 < 4 := Int.emod_lt_of_pos k (by decide)
        have heq : a ^ k = a ^ (k % 4).toNat := by
          conv_lhs => rw [hdiv, zpow_add, zpow_mul, show a ^ (4 : ℤ) = 1 from by exact_mod_cast ha4,
            one_zpow, one_mul]
          rw [← zpow_natCast, Int.ofNat_toNat, max_eq_left hmod_ge]
        rw [heq]
        have hm : (k % 4).toNat < 4 := by omega
        interval_cases (k % 4).toNat <;> simp
      have hb2_mem : b ^ 2 ∈ H := by
        have hq_card : Nat.card (G ⧸ H) = 2 := by rw [← Subgroup.index_eq_card, hH_idx]
        have hq2 : (QuotientGroup.mk b : G ⧸ H) ^ 2 = 1 := by
          have := pow_card_eq_one (x := (QuotientGroup.mk b : G ⧸ H))
          rwa [← Nat.card_eq_fintype_card, hq_card] at this
        rw [← QuotientGroup.mk_pow] at hq2
        exact (QuotientGroup.eq_one_iff _).mp hq2
      have hconj_mem : b * a * b⁻¹ ∈ H := hH_norm.conj_mem a (Subgroup.mem_zpowers a) b
      have hconj_ord : orderOf (b * a * b⁻¹) = 4 := by
        have : MulAut.conj b a = b * a * b⁻¹ := rfl
        rw [← this, MulEquiv.orderOf_eq, ha]
      have hconj_cases : b * a * b⁻¹ = a ∨ b * a * b⁻¹ = a ^ 3 := by
        rcases hH_mem_pow _ hconj_mem with h | h | h | h
        · rw [h, orderOf_one] at hconj_ord; omega
        · exact Or.inl h
        · exfalso
          have h2 : (b * a * b⁻¹) ^ 2 = 1 := by rw [h, ← pow_mul, ha4]
          have hd := orderOf_dvd_of_pow_eq_one h2
          rw [hconj_ord] at hd; norm_num at hd
        · exact Or.inr h
      have hb2_ne_a : b ^ 2 ≠ a := by
        intro hba
        have hb4 : b ^ 4 = a ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hba]
        have hb8 : b ^ 8 = 1 := by rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, hb4, ← pow_mul, ha4]
        have hdvd : orderOf b ∣ 8 := orderOf_dvd_of_pow_eq_one hb8
        have hne1 : orderOf b ≠ 1 := fun h1 => hb (by rw [orderOf_eq_one_iff.mp h1]; exact H.one_mem)
        have hne2 : orderOf b ≠ 2 := fun h2 => by
          have : b ^ 2 = 1 := by rw [← h2]; exact pow_orderOf_eq_one b
          rw [hba] at this; rw [this, orderOf_one] at ha; omega
        have hne4 : orderOf b ≠ 4 := fun h4' => by
          have : b ^ 4 = 1 := by rw [← h4']; exact pow_orderOf_eq_one b
          rw [hb4] at this; exact ha2_ne this
        have hne8 : orderOf b ≠ 8 := h8 b
        have : orderOf b = 1 ∨ orderOf b = 2 ∨ orderOf b = 4 ∨ orderOf b = 8 := by
          have h2p : Nat.Prime 2 := by decide
          rw [show (8 : ℕ) = 2 ^ 3 by decide, Nat.dvd_prime_pow h2p] at hdvd
          obtain ⟨k, hk, heq⟩ := hdvd
          interval_cases k <;> simp_all
        tauto
      have hb2_ne_a3 : b ^ 2 ≠ a ^ 3 := by
        intro hba3
        have hb4 : b ^ 4 = a ^ 2 := by
          calc b ^ 4 = (b ^ 2) ^ 2 := by rw [← pow_mul]
            _ = (a ^ 3) ^ 2 := by rw [hba3]
            _ = a ^ 6 := by rw [← pow_mul]
            _ = a ^ 4 * a ^ 2 := by rw [← pow_add]
            _ = a ^ 2 := by rw [ha4, one_mul]
        have hb8 : b ^ 8 = 1 := by rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, hb4, ← pow_mul, ha4]
        have hdvd : orderOf b ∣ 8 := orderOf_dvd_of_pow_eq_one hb8
        have hne1 : orderOf b ≠ 1 := fun h1 => hb (by rw [orderOf_eq_one_iff.mp h1]; exact H.one_mem)
        have hne2 : orderOf b ≠ 2 := fun h2 => by
          have h2' : b ^ 2 = 1 := by rw [← h2]; exact pow_orderOf_eq_one b
          rw [hba3] at h2'
          have ha1 : a = 1 := by
            calc a = a * a ^ 3 := by rw [h2', mul_one]
              _ = a ^ 4 := by rw [← pow_succ']
              _ = 1 := ha4
          rw [ha1, orderOf_one] at ha; omega
        have hne4 : orderOf b ≠ 4 := fun h4' => by
          have : b ^ 4 = 1 := by rw [← h4']; exact pow_orderOf_eq_one b
          rw [hb4] at this; exact ha2_ne this
        have hne8 : orderOf b ≠ 8 := h8 b
        have : orderOf b = 1 ∨ orderOf b = 2 ∨ orderOf b = 4 ∨ orderOf b = 8 := by
          have h2p : Nat.Prime 2 := by decide
          rw [show (8 : ℕ) = 2 ^ 3 by decide, Nat.dvd_prime_pow h2p] at hdvd
          obtain ⟨k, hk, heq⟩ := hdvd
          interval_cases k <;> simp_all
        tauto
      have hb2_cases : b ^ 2 = 1 ∨ b ^ 2 = a ^ 2 := by
        rcases hH_mem_pow _ hb2_mem with h | h | h | h
        · exact Or.inl h
        · exact absurd h hb2_ne_a
        · exact Or.inr h
        · exact absurd h hb2_ne_a3
      rcases hconj_cases with hcomm_eq | hinv_eq
      · right; left
        have hcomm : a * b = b * a := by
          calc a * b = (b * a * b⁻¹) * b := by rw [hcomm_eq]
            _ = b * a := by group
        rcases hb2_cases with hb2 | hb2
        · refine mulEquiv_prod_cyclic (m := 4) (n := 2) hcard a b hcomm ha hb2 ?_
          intro k hk0 hk2
          have : k = 1 := by omega
          subst this; simpa using hb
        · let b' : G := a * b
          have hb' : b' ∉ H := by
            intro hmem
            have : b ∈ H := by
              have := H.mul_mem (H.inv_mem (Subgroup.mem_zpowers a)) hmem
              simpa [b'] using this
            exact hb this
          have hcomm' : a * b' = b' * a := by
            simp only [b']; rw [mul_assoc, hcomm, ← mul_assoc]
          have hb'2 : b' ^ 2 = 1 := by
            calc (a * b) ^ 2 = a * (b * a) * b := by rw [sq]; group
              _ = a * (a * b) * b := by rw [← hcomm]
              _ = a ^ 2 * b ^ 2 := by rw [sq, sq]; group
              _ = a ^ 2 * a ^ 2 := by rw [hb2]
              _ = a ^ 4 := by rw [← pow_add]
              _ = 1 := ha4
          refine mulEquiv_prod_cyclic (m := 4) (n := 2) hcard a b' hcomm' ha hb'2 ?_
          intro k hk0 hk2
          have : k = 1 := by omega
          subst this; simpa using hb'
      · have hrel' : a * b = b * a⁻¹ := by
          have ha3_inv : a ^ 3 = a⁻¹ := by rw [eq_inv_iff_mul_eq_one, ← pow_succ, ha4]
          have h1 : b * a * b⁻¹ = a⁻¹ := hinv_eq.trans ha3_inv
          have h2 : b * a⁻¹ * b⁻¹ = a := by
            calc b * a⁻¹ * b⁻¹ = (b * a * b⁻¹)⁻¹ := by group
              _ = (a⁻¹)⁻¹ := by rw [h1]
              _ = a := inv_inv a
          calc a * b = (b * a⁻¹ * b⁻¹) * b := by rw [h2]
            _ = b * a⁻¹ := by group
        rcases hb2_cases with hb2 | hb2
        · right; right; right; left
          let f : DihedralGroup 4 →* G := dihedralHom 4 a b ha4 hb2 hrel'
          have hfa2 : f (DihedralGroup.r 2) ≠ 1 := by
            have hval2 : (2 : ZMod 4).val = 2 := rfl
            change a ^ (2 : ZMod 4).val ≠ 1
            rw [hval2]; exact ha2_ne
          have hbij : Function.Bijective f := by
            rw [Fintype.bijective_iff_injective_and_card]
            refine ⟨dihedralHom_four_injective f hfa2, ?_⟩
            rw [DihedralGroup.card, hcard]
          exact ⟨(MulEquiv.ofBijective f hbij).symm⟩
        · right; right; right; right
          let f : QuaternionGroup 2 →* G := quatHom a b ha4 hb2 hrel'
          have hfa2 : f (QuaternionGroup.a 2) ≠ 1 := by
            have hval2 : (2 : ZMod 4).val = 2 := rfl
            change a ^ (2 : ZMod 4).val ≠ 1
            rw [hval2]; exact ha2_ne
          have hbij : Function.Bijective f := by
            rw [Fintype.bijective_iff_injective_and_card]
            refine ⟨quatHom_injective f hfa2, ?_⟩
            rw [QuaternionGroup.card, hcard]
          exact ⟨(MulEquiv.ofBijective f hbij).symm⟩
    · right; right; left
      push Not at h4
      have hsq : ∀ x : G, x ^ 2 = 1 := by
        intro x
        have hdvd : orderOf x ∣ 8 := by rw [← hcard]; exact orderOf_dvd_card
        have h2p : Nat.Prime 2 := by decide
        rw [show (8 : ℕ) = 2 ^ 3 by decide, Nat.dvd_prime_pow h2p] at hdvd
        obtain ⟨k, hk, heq⟩ := hdvd
        have hklt : k < 2 := by
          by_contra hge
          have h23 : k = 2 ∨ k = 3 := by omega
          rcases h23 with rfl | rfl
          · exact h4 x heq
          · exact h8 x heq
        interval_cases k
        · simp at heq; rw [heq, one_pow]
        · simp at heq; rw [← heq]; exact pow_orderOf_eq_one x
      have hinv : ∀ x : G, x⁻¹ = x := fun x => by rw [inv_eq_iff_mul_eq_one, ← sq, hsq x]
      have hcomm : ∀ x y : G, x * y = y * x := fun x y => by
        calc x * y = (x * y)⁻¹ := (hinv (x * y)).symm
          _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
          _ = y * x := by rw [hinv y, hinv x]
      obtain ⟨a, ha1⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card G) (1 : G)
      have hex_b : ∃ b : G, b ≠ 1 ∧ b ≠ a := by
        have hcard_pair : ({1, a} : Finset G).card ≤ 2 := by
          calc ({1, a} : Finset G).card ≤ ({a} : Finset G).card + 1 := Finset.card_insert_le _ _
            _ = 2 := by simp
        have hlt : ({1, a} : Finset G).card < (Finset.univ : Finset G).card := by
          rw [Finset.card_univ, hcard]; omega
        obtain ⟨b, _, hbn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hbn
        exact ⟨b, hbn.1, hbn.2⟩
      obtain ⟨b, hb1, hba⟩ := hex_b
      have hex_c : ∃ c : G, c ∉ ({1, a, b, a * b} : Finset G) := by
        have hle : ({1, a, b, a * b} : Finset G).card ≤ 4 := by
          calc ({1, a, b, a * b} : Finset G).card
              ≤ ({a, b, a * b} : Finset G).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({b, a * b} : Finset G).card + 1 + 1 := by linarith [Finset.card_insert_le a {b, a * b}]
            _ ≤ ({a * b} : Finset G).card + 1 + 1 + 1 := by linarith [Finset.card_insert_le b {a * b}]
            _ = 4 := by simp
        have hlt : ({1, a, b, a * b} : Finset G).card < (Finset.univ : Finset G).card := by
          rw [Finset.card_univ, hcard]; omega
        obtain ⟨c, _, hcn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨c, hcn⟩
      obtain ⟨c, hc⟩ := hex_c
      have hpow2 : ∀ (x : G) (k : ℕ), x ^ (k % 2) = x ^ k := by
        intro x k
        have hdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
        conv_rhs => rw [hdiv, pow_add, pow_mul, hsq x, one_pow, one_mul]
      let f : (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) × Multiplicative (ZMod 2) →* G :=
        { toFun := fun p => a ^ p.1.1.toAdd.val * b ^ p.1.2.toAdd.val * c ^ p.2.toAdd.val
          map_one' := by simp
          map_mul' := fun x y => by
            change a ^ (x.1.1.toAdd + y.1.1.toAdd).val * b ^ (x.1.2.toAdd + y.1.2.toAdd).val *
                c ^ (x.2.toAdd + y.2.toAdd).val =
              (a ^ x.1.1.toAdd.val * b ^ x.1.2.toAdd.val * c ^ x.2.toAdd.val) *
              (a ^ y.1.1.toAdd.val * b ^ y.1.2.toAdd.val * c ^ y.2.toAdd.val)
            rw [ZMod.val_add, ZMod.val_add, ZMod.val_add, hpow2, hpow2, hpow2,
              pow_add, pow_add, pow_add]
            have hc3 : ∀ i j : ℕ, a ^ i * b ^ j = b ^ j * a ^ i := fun i j => hcomm _ _
            calc a ^ x.1.1.toAdd.val * a ^ y.1.1.toAdd.val *
                  (b ^ x.1.2.toAdd.val * b ^ y.1.2.toAdd.val) *
                  (c ^ x.2.toAdd.val * c ^ y.2.toAdd.val)
                = a ^ x.1.1.toAdd.val * (a ^ y.1.1.toAdd.val * b ^ x.1.2.toAdd.val) *
                    b ^ y.1.2.toAdd.val * (c ^ x.2.toAdd.val * c ^ y.2.toAdd.val) := by group
              _ = a ^ x.1.1.toAdd.val * (b ^ x.1.2.toAdd.val * a ^ y.1.1.toAdd.val) *
                    b ^ y.1.2.toAdd.val * (c ^ x.2.toAdd.val * c ^ y.2.toAdd.val) := by rw [hc3]
              _ = a ^ x.1.1.toAdd.val * b ^ x.1.2.toAdd.val *
                    ((a ^ y.1.1.toAdd.val * b ^ y.1.2.toAdd.val) * c ^ x.2.toAdd.val) *
                    c ^ y.2.toAdd.val := by group
              _ = a ^ x.1.1.toAdd.val * b ^ x.1.2.toAdd.val *
                    (c ^ x.2.toAdd.val * (a ^ y.1.1.toAdd.val * b ^ y.1.2.toAdd.val)) *
                    c ^ y.2.toAdd.val := by rw [hcomm (a ^ y.1.1.toAdd.val * b ^ y.1.2.toAdd.val)]
              _ = (a ^ x.1.1.toAdd.val * b ^ x.1.2.toAdd.val * c ^ x.2.toAdd.val) *
                    (a ^ y.1.1.toAdd.val * b ^ y.1.2.toAdd.val * c ^ y.2.toAdd.val) := by group }
      have hbij : Function.Bijective f := by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨?_, ?_⟩
        · rw [injective_iff_map_eq_one]
          rintro ⟨⟨i, j⟩, k⟩ hijk
          change a ^ i.toAdd.val * b ^ j.toAdd.val * c ^ k.toAdd.val = 1 at hijk
          have hi := i.toAdd.val_lt
          have hj := j.toAdd.val_lt
          have hk := k.toAdd.val_lt
          have hval : i.toAdd.val = 0 ∧ j.toAdd.val = 0 ∧ k.toAdd.val = 0 := by
            have hmem_c : ∀ x : G, x * c = 1 → c = x := fun x hx => by
              calc c = x⁻¹ := eq_inv_of_mul_eq_one_right hx
                _ = x := hinv x
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
            have h0 : i.toAdd.val = 0 ∨ i.toAdd.val = 1 := by omega
            have h1 : j.toAdd.val = 0 ∨ j.toAdd.val = 1 := by omega
            have h2 : k.toAdd.val = 0 ∨ k.toAdd.val = 1 := by omega
            rcases h0 with hi0 | hi1 <;> rcases h1 with hj0 | hj1 <;> rcases h2 with hk0 | hk1
            · exact ⟨hi0, hj0, hk0⟩
            · rw [hi0, hj0, hk1] at hijk; simp at hijk; exact absurd hijk hc.1
            · rw [hi0, hj1, hk0] at hijk; simp at hijk; exact absurd hijk hb1
            · rw [hi0, hj1, hk1] at hijk; simp at hijk; exact absurd (hmem_c b hijk) hc.2.2.1
            · rw [hi1, hj0, hk0] at hijk; simp at hijk; exact absurd hijk ha1
            · rw [hi1, hj0, hk1] at hijk; simp at hijk; exact absurd (hmem_c a hijk) hc.2.1
            · rw [hi1, hj1, hk0] at hijk; simp at hijk
              have : b = a := by calc b = a⁻¹ := eq_inv_of_mul_eq_one_right hijk
                _ = a := hinv a
              exact absurd this hba
            · rw [hi1, hj1, hk1] at hijk; simp at hijk; exact absurd (hmem_c (a * b) hijk) hc.2.2.2
          obtain ⟨hi0, hj0, hk0⟩ := hval
          exact Prod.ext
            (Prod.ext
              (Multiplicative.toAdd.injective (ZMod.val_injective 2 (hi0.trans ZMod.val_zero.symm)))
              (Multiplicative.toAdd.injective (ZMod.val_injective 2 (hj0.trans ZMod.val_zero.symm))))
            (Multiplicative.toAdd.injective (ZMod.val_injective 2 (hk0.trans ZMod.val_zero.symm)))
        · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_multiplicative, ZMod.card, hcard]
      exact ⟨(MulEquiv.ofBijective f hbij).symm⟩

lemma hasSolution_D3 : HasSolution (DihedralGroup 3) := by
  obtain ⟨K, _, _, hdim, ρ, hρ⟩ := realize_D3
  exact hasSolution_of_galois K hdim ρ hρ

lemma hasSolution_D4 : HasSolution (DihedralGroup 4) := by
  obtain ⟨K, _, _, hdim, ρ, hρ⟩ := realize_D4
  exact hasSolution_of_galois K hdim ρ hρ

lemma hasSolution_Q8 : HasSolution (QuaternionGroup 2) := by
  obtain ⟨K, _, _, hdim, ρ, hρ⟩ := realize_Q8
  exact hasSolution_of_galois K hdim ρ hρ

lemma hasSolution_D5 : HasSolution (DihedralGroup 5) := by
  obtain ⟨K, _, _, hdim, ρ, hρ⟩ := realize_D5
  exact hasSolution_of_galois K hdim ρ hρ

lemma hasSolution_of_card_le_ten (G : Type) [Group G] [Fintype G]
    (hle : Fintype.card G ≤ 10) (hne2 : Fintype.card G ≠ 2) : HasSolution G := by
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  have hcases : Fintype.card G = 1 ∨ Fintype.card G = 3 ∨ Fintype.card G = 4 ∨
      Fintype.card G = 5 ∨ Fintype.card G = 6 ∨ Fintype.card G = 7 ∨
      Fintype.card G = 8 ∨ Fintype.card G = 9 ∨ Fintype.card G = 10 := by omega
  rcases hcases with h1 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let u : G ≃* Multiplicative (ZMod 1) :=
      { toFun := fun _ => 1
        invFun := fun _ => 1
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        map_mul' := fun _ _ => (mul_one 1).symm }
    exact hasSolution_of_mulEquiv u hasSolution_C1
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨u⟩ := mulEquiv_cyclic_of_prime (p := 3) h3
    exact hasSolution_of_mulEquiv u hasSolution_C3
  · have : Fact (Nat.Prime 2) := ⟨by decide⟩
    rcases classify_prime_sq (p := 2) h4 with h | h
    · obtain ⟨u⟩ := h; exact hasSolution_of_mulEquiv u hasSolution_C4
    · obtain ⟨u⟩ := h; exact hasSolution_of_mulEquiv u hasSolution_C2_C2
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    obtain ⟨u⟩ := mulEquiv_cyclic_of_prime (p := 5) h5
    exact hasSolution_of_mulEquiv u hasSolution_C5
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    rcases classify_two_mul_prime (p := 3) (by decide) h6 with h | h
    · obtain ⟨u⟩ := h; exact hasSolution_of_mulEquiv u hasSolution_C6
    · obtain ⟨u⟩ := h; exact hasSolution_of_mulEquiv u hasSolution_D3
  · have : Fact (Nat.Prime 7) := ⟨by decide⟩
    obtain ⟨u⟩ := mulEquiv_cyclic_of_prime (p := 7) h7
    exact hasSolution_of_mulEquiv u hasSolution_C7
  · rcases classify_eight h8 with h | h | h | h | h
    · obtain ⟨u⟩ := h; exact hasSolution_of_mulEquiv u hasSolution_C8
    · obtain ⟨u⟩ := h; exact hasSolution_of_mulEquiv u hasSolution_C4_C2
    · obtain ⟨u⟩ := h; exact hasSolution_of_mulEquiv u hasSolution_C2_C2_C2
    · obtain ⟨u⟩ := h; exact hasSolution_of_mulEquiv u hasSolution_D4
    · obtain ⟨u⟩ := h; exact hasSolution_of_mulEquiv u hasSolution_Q8
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    rcases classify_prime_sq (p := 3) h9 with h | h
    · obtain ⟨u⟩ := h; exact hasSolution_of_mulEquiv u hasSolution_C9
    · obtain ⟨u⟩ := h; exact hasSolution_of_mulEquiv u hasSolution_C3_C3
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    rcases classify_two_mul_prime (p := 5) (by decide) h10 with h | h
    · obtain ⟨u⟩ := h; exact hasSolution_of_mulEquiv u hasSolution_C10
    · obtain ⟨u⟩ := h; exact hasSolution_of_mulEquiv u hasSolution_D5

end OMA_mo_259231_H1

theorem OMA.solution : OMA.R_mo_259231_R1_H2_R1.H1 := by
  intro G _ _ hle hne2
  exact OMA_mo_259231_H1.hasSolution_of_card_le_ten G hle hne2
