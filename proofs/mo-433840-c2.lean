import OMAStatements.S_mo_433840_c2

namespace OMA.P_mo_433840_c2
open OMA.S_mo_433840_c2 TensorProduct
universe u

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]

lemma exists_lift [Normal K Ω] {F : Type u} [Field F] [Algebra K F]
    (φ₀ φ : F →ₐ[K] Ω) : ∃ τ : Ω ≃ₐ[K] Ω, ∀ x, τ (φ₀ x) = φ x := by
  let := φ₀.toRingHom.toAlgebra
  have := IsScalarTower.of_algebraMap_eq' φ₀.comp_algebraMap.symm
  exact ⟨.ofBijective _ (AlgHom.normal_bijective K Ω Ω (φ.liftNormal Ω)), φ.liftNormal_commutes Ω⟩

variable (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L]

noncomputable abbrev ac (σ : Ω ≃ₐ[K] Ω) : Ω ⊗[K] L ≃ₐ[K] Ω ⊗[K] L :=
  Algebra.TensorProduct.congr σ .refl

lemma ac_mul (σ τ : Ω ≃ₐ[K] Ω) (x) : ac L (σ * τ) x = ac L σ (ac L τ x) := by
  induction x <;> simp_all

lemma lc [Algebra.IsIntegral K Ω] (x : Ω ⊗[K] L) :
    IsLocallyConstant fun σ : Ω ≃ₐ[K] Ω => ac L σ x := by
  have h : ∀ᶠ τ in nhds (1 : Ω ≃ₐ[K] Ω), ac L τ x = x := by
    induction x with
    | zero => simp
    | add y z hy hz => filter_upwards [hy, hz]; simp_all
    | tmul r l =>
      filter_upwards [(stabilizer_isOpen_of_isIntegral (K := K) r).mem_nhds (one_mem _)]
        with τ (h : τ r = r)
      simp [h]
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun σ => ?_
  rw [← map_mul_left_nhds_one σ]
  exact h.mono fun τ h => (ac_mul L σ τ x).trans (congrArg _ h)

lemma fixed [IsGalois K Ω] (x : (Ω ⊗[K] L)ˣ) (h : ∀ σ : Ω ≃ₐ[K] Ω, ac L σ x = x) :
    ∃ l : Lˣ, x.1 = 1 ⊗ₜ l.1 := by
  let b := Module.finBasis K L
  let B := Algebra.TensorProduct.basis Ω b
  have hk : ∀ i, B.repr x i ∈ Set.range (algebraMap K Ω) := fun i =>
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun σ => by
      have : ∀ y, σ (B.repr y i) = B.repr (ac L σ y) i := fun y => by
        induction y <;> simp_all [B]
      rw [this, h]
  choose k hk using hk
  have e : x.1 = 1 ⊗ₜ ∑ i, k i • b i := by
    conv_lhs => rw [← B.sum_repr x]
    simp [← hk, B, TensorProduct.tmul_sum]
  exact ⟨.mk0 (∑ i, k i • b i) fun h => x.ne_zero (by rw [e, h, tmul_zero]), e⟩

lemma norm_ac (σ : Ω ≃ₐ[K] Ω) (x : Ω ⊗[K] L) :
    Algebra.norm Ω (ac L σ x) = σ (Algebra.norm Ω x) := by
  rw [Algebra.norm_eq_of_equiv_equiv (σ : Ω ≃+* Ω) (ac L σ : Ω ⊗[K] L ≃+* Ω ⊗[K] L)
    (by ext; simp) x]
  exact (σ.apply_symm_apply _).symm

lemma norm_one_tmul (l : L) :
    Algebra.norm Ω ((1 : Ω) ⊗ₜ[K] l) = algebraMap K _ (Algebra.norm K l) := by
  rw [Algebra.norm_apply, ← Algebra.baseChange_lmul, LinearMap.det_baseChange]
  rfl

variable [Algebra.IsSeparable K L]

lemma h90 [IsSepClosed Ω] [IsGalois K Ω] (c : (Ω ≃ₐ[K] Ω) → (Ω ⊗[K] L)ˣ) (hl : IsLocallyConstant c)
    (hv : ∀ σ τ, (c (σ * τ)).1 = c σ * ac L σ (c τ)) :
    ∃ b, ∀ σ, c σ = Units.map (ac L σ : _ →* Ω ⊗[K] L) b / b := by
  classical
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff K Ω _).1 (hl.eventually_eq 1)
  have hE' : ∀ σ σ' : Ω ≃ₐ[K] Ω, (∀ x : E, σ x = σ' x) → (c σ').1 = c σ := by
    intro σ σ' h
    have h2 : c (σ⁻¹ * σ') = c 1 :=
      hE <| (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => by
        rw [AlgEquiv.mul_apply, ← h ⟨x, hx⟩]
        exact σ.symm_apply_apply x
    rw [← mul_inv_cancel_left σ σ', hv, h2, ← hv, mul_one]
  choose s hs using fun f : E →ₐ[K] Ω => exists_lift E.val f
  let b : E → Ω ⊗[K] L := fun e => ∑ f, (c (s f)).1 * (f e ⊗ₜ 1)
  have hb : ∀ τ e, c τ * ac L τ (b e) = b e := by
    intro τ e
    simp only [b, map_sum, Finset.mul_sum, map_mul]
    refine Fintype.sum_equiv (AlgEquiv.arrowCongr .refl τ) _ _ fun f => ?_
    rw [← mul_assoc, ← hv,
      hE' (τ * s f) (s (AlgEquiv.arrowCongr .refl τ f)) fun x => (congrArg τ (hs f x)).trans (hs (AlgEquiv.arrowCongr .refl τ f) x).symm]
    simp
  let φ₀ : L →ₐ[K] Ω := IsSepClosed.lift
  let P : Ω ⊗[K] L →ₐ[Ω] Ω := Algebra.TensorProduct.lift (.id _ _) φ₀ fun _ _ => .all _ _
  obtain ⟨e, he⟩ : ∃ e, P (b e) ≠ 0 := by
    by_contra! h
    exact ((c (s E.val)).isUnit.map P).ne_zero <|
      Fintype.linearIndependent_iff.1 (linearIndependent_algHom_toLinearMap K E Ω)
        (fun f => P (c (s f))) (by
          ext e
          simpa [b, P] using h e) E.val
  have := Algebra.FormallyEtale.of_isSeparable K L
  let φ := Algebra.FormallyEtale.equivPiOfIsSepClosed Ω (Ω ⊗[K] L)
  obtain ⟨u, hu⟩ : IsUnit (b e) := by
    refine (isUnit_map_iff φ _).1 (Pi.isUnit_iff.2 fun p => isUnit_iff_ne_zero.2 ?_)
    let ψ := (Pi.evalAlgHom Ω _ p).comp φ.toAlgHom
    change ψ (b e) ≠ 0
    obtain ⟨τ, hτ⟩ :=
      exists_lift φ₀ ((ψ.restrictScalars K).comp Algebra.TensorProduct.includeRight)
    have hP : (ψ.restrictScalars K).comp (ac L τ) = (τ : Ω →ₐ[K] Ω).comp (P.restrictScalars K) :=
      Algebra.TensorProduct.ext' fun r l => by
        simp [P, hτ]
        rw [← smul_eq_mul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [← hb τ e, map_mul]
    exact mul_ne_zero ((c τ).isUnit.map ψ).ne_zero
      ((DFunLike.congr_fun hP (b e)).trans_ne ((map_ne_zero τ).2 he))
  refine ⟨u⁻¹, fun σ => ?_⟩
  rw [map_inv, inv_div_inv]
  exact eq_div_of_mul_eq' (Units.ext (show (c σ).1 * ac L σ u = u by rw [hu]; exact hb σ e))

lemma norm_surj [IsSepClosed Ω] (a : Ωˣ) : ∃ x : (Ω ⊗[K] L)ˣ, Algebra.norm Ω x.1 = a := by
  classical
  have := Algebra.FormallyEtale.of_isSeparable K L
  have := IsArtinianRing.of_finite Ω (Ω ⊗[K] L)
  have := Fintype.ofFinite (PrimeSpectrum (Ω ⊗[K] L))
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed Ω (Ω ⊗[K] L)
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum (Ω ⊗[K] L)) := inferInstance
  refine ⟨Units.map (e.symm : _ →* _) (Units.map (MonoidHom.mulSingle (fun _ => Ω) p) a),
    (Algebra.norm_eq_of_algEquiv (T := Ω ⊗[K] L) e.symm _).trans ?_⟩
  exact (LinearMap.det_pi fun i => LinearMap.mulLeft Ω (Pi.mulSingle (M := fun _ => Ω) p a.1 i)).trans
    (by simp)

noncomputable abbrev ucg (Ω : Type u) [Field Ω] [Algebra K Ω] : CommGroup (Ω ⊗[K] L)ˣ :=
  inferInstance

theorem partB :
    Nonempty (H1 K (normOne K L) ≃* Kˣ ⧸ (Units.map (Algebra.norm K : L →* K)).range) := by
  let := ucg (K := K) L (SeparableClosure K)
  let N : (SeparableClosure K ⊗[K] L)ˣ →* (SeparableClosure K)ˣ := Nm K L (.of K _)
  let j : Kˣ →* (SeparableClosure K)ˣ := Units.map (algebraMap K _).toMonoidHom
  have hj : Function.Injective j :=
    Units.map_injective (algebraMap K (SeparableClosure K)).injective
  let A : Gal K → (SeparableClosure K ⊗[K] L)ˣ →* (SeparableClosure K ⊗[K] L)ˣ := act K (resGm K L)
  let PP : Subgroup ((SeparableClosure K ⊗[K] L)ˣ × Kˣ) :=
    (N.comp (.fst _ _)).eqLocus (j.comp (.snd _ _))
  have hN : ∀ (p : PP) σ, N (A σ p.1.1) = N p.1.1 := fun p σ => Units.ext <| by
    have h := congrArg Units.val p.2
    exact (norm_ac L σ p.1.1.1).trans ((congrArg σ h).trans ((σ.commutes _).trans h.symm))
  let del : PP →* Z1 K (normOne K L) :=
    { toFun := fun p => ⟨fun σ => ⟨A σ p.1.1 / p.1.1, show N _ = 1 by rw [map_div, hN, div_self']⟩,
        .desc _ Subtype.val (.div (.desc _ Units.val (lc L p.1.1.1) Units.val_injective) (.const _))
          Subtype.val_injective,
        fun σ τ => Subtype.ext (show A (σ * τ) p.1.1 / p.1.1 =
            A σ p.1.1 / p.1.1 * A σ (A τ p.1.1 / p.1.1) by
          rw [map_div]
          exact (congrArg (· / p.1.1) (Units.ext (ac_mul L σ τ _))).trans
            (div_mul_div_cancel' _ _ _).symm)⟩
      map_one' := Subtype.ext <| funext fun σ => Subtype.ext <| show A σ 1 / 1 = 1 by simp
      map_mul' := fun p q => Subtype.ext <| funext fun σ => Subtype.ext <|
        show A σ (p.1.1 * q.1.1) / (p.1.1 * q.1.1) =
            A σ p.1.1 / p.1.1 * (A σ q.1.1 / q.1.1) by
          rw [map_mul, mul_div_mul_comm] }
  let f1 : PP →* H1 K (normOne K L) := (QuotientGroup.mk' _).comp del
  let n := Units.map (Algebra.norm K : L →* K)
  let f2 : PP →* Kˣ ⧸ n.range := (QuotientGroup.mk' _).comp ((MonoidHom.snd _ _).comp PP.subtype)
  have s2 : Function.Surjective f2 := fun q => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x, hx⟩ := norm_surj (K := K) L (j a)
    exact ⟨⟨(x, a), Units.ext hx⟩, rfl⟩
  have s1 : Function.Surjective f1 := fun q => by
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨b, hb⟩ := h90 (Ω := SeparableClosure K) L (fun σ => (c.1 σ).1) (c.2.1.comp Subtype.val)
      fun σ τ => congrArg (fun y => y.1.1) (c.2.2 σ τ)
    have hb' : ∀ σ, (c.1 σ).1 = A σ b / b := hb
    obtain ⟨k, hk⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (N b).1).2 fun σ => by
      have h1 : N (c.1 σ).1 = 1 := (c.1 σ).2
      rw [hb', map_div, div_eq_one] at h1
      exact (norm_ac L σ b.1).symm.trans (congrArg Units.val h1)
    have hk0 : k ≠ 0 := fun h => (N b).ne_zero (by rw [← hk, h, map_zero])
    exact ⟨⟨(b, .mk0 k hk0), Units.ext hk.symm⟩, congrArg (QuotientGroup.mk' _)
      (Subtype.ext <| funext fun σ => Subtype.ext (hb' σ).symm)⟩
  have hk : f1.ker = f2.ker := by
    ext p
    refine (QuotientGroup.eq_one_iff _).trans (.trans ?_ (QuotientGroup.eq_one_iff _).symm)
    let m : Lˣ →* (SeparableClosure K ⊗[K] L)ˣ :=
      Units.map Algebra.TensorProduct.includeRight.toRingHom.toMonoidHom
    have hm : ∀ σ l, A σ (m l) = m l := fun σ l => Units.ext (by
      change ac L σ (1 ⊗ₜ l.1) = 1 ⊗ₜ l.1
      simp)
    have hn : ∀ l, N (m l) = j (n l) := fun l => Units.ext (norm_one_tmul L l.1)
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨l, hl⟩ := fixed L (p.1.1 / t.1) fun σ => congrArg Units.val
        (show A σ (p.1.1 / t.1) = p.1.1 / t.1 by
          rw [map_div, div_eq_div_iff_div_eq_div]; exact congrArg Subtype.val (ht σ))
      refine ⟨l, hj ?_⟩
      rw [← hn, show m l = p.1.1 / t.1 from Units.ext hl.symm, map_div,
        show N t.1 = 1 from t.2, div_one]
      exact p.2
    · rintro ⟨l, hl : n l = p.1.2⟩
      refine ⟨⟨p.1.1 / m l, show N _ = 1 by
          rw [map_div, hn, hl, show N p.1.1 = j p.1.2 from p.2, div_self']⟩,
        fun σ => Subtype.ext (show A σ p.1.1 / p.1.1 = A σ (p.1.1 / m l) / (p.1.1 / m l) by
          rw [map_div, hm, div_div_div_cancel_right])⟩
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective _ s1).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hk).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ s2))⟩

theorem partC : Nat.card (H1 ℝ (normOne ℝ ℂ)) = 2 := by
  obtain ⟨e⟩ := partB (K := ℝ) ℂ
  rw [Nat.card_congr e.toEquiv, ← Units.index_posSubgroup ℝ]
  refine congrArg Subgroup.index (SetLike.ext fun b => ⟨?_, fun h => ?_⟩)
  · rintro ⟨z, rfl⟩
    change 0 < Algebra.norm ℝ z.1
    rw [Algebra.norm_complex_apply]
    exact Complex.normSq_pos.2 z.ne_zero
  · refine ⟨.mk0 (Real.sqrt b.1 : ℝ) ?_, Units.ext ?_⟩
    · exact_mod_cast (Real.sqrt_pos.2 h).ne'
    · change Algebra.norm ℝ ((Real.sqrt b.1 : ℝ) : ℂ) = b.1
      rw [Algebra.norm_complex_apply, Complex.normSq_ofReal, Real.mul_self_sqrt h.le]

end OMA.P_mo_433840_c2

theorem OMA.solution : type_of% @OMA.S_mo_433840_c2.main :=
  ⟨fun K L _ _ _ _ _ => ⟨QuotientGroup.subsingleton_iff.2 <| eq_top_iff.2 fun c _ =>
      OMA.P_mo_433840_c2.h90 (Ω := SeparableClosure K) L c.1 c.2.1 fun σ τ =>
        congrArg Units.val (c.2.2 σ τ),
    OMA.P_mo_433840_c2.partB L⟩, OMA.P_mo_433840_c2.partC⟩
