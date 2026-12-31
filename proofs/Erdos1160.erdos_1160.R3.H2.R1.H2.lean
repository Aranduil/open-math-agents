import OMAReductions.R_Erdos1160_erdos_1160_R3_H2_R1

-- Step Erdos1160.erdos_1160.R3.H2.R1.H2: hypothesis H2 of reduction Erdos1160.erdos_1160.R3.H2.R1
-- Credit: @Stewasev

lemma monoidHom_equiv_sigma_inj (K A : Type) [Group K] [Group A] :
    Nonempty ((K →* A) ≃
      Σ N : { N : Subgroup K // N.Normal },
        letI := N.2
        { f : K ⧸ N.1 →* A // Function.Injective f }) := by
  refine ⟨{
    toFun := fun φ => ⟨⟨φ.ker, φ.normal_ker⟩, ⟨QuotientGroup.kerLift φ, QuotientGroup.kerLift_injective φ⟩⟩
    invFun := fun p =>
      letI := p.1.2
      p.2.1.comp (QuotientGroup.mk' p.1.1)
    left_inv := fun φ => by
      ext x
      rfl
    right_inv := fun ⟨⟨N, hN⟩, ⟨ψ, hψ⟩⟩ => by
      have hker : (ψ.comp (QuotientGroup.mk' N)).ker = N := by
        ext x
        simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
        constructor
        · intro hx
          have h1 : (x : K ⧸ N) = 1 := hψ (hx.trans (map_one ψ).symm)
          exact (QuotientGroup.eq_one_iff x).mp h1
        · intro hx
          have h1 : (x : K ⧸ N) = 1 := (QuotientGroup.eq_one_iff x).mpr hx
          rw [h1, map_one]
      have hsub : (⟨(ψ.comp (QuotientGroup.mk' N)).ker, (ψ.comp (QuotientGroup.mk' N)).normal_ker⟩ :
          { N : Subgroup K // N.Normal }) = ⟨N, hN⟩ := Subtype.ext hker
      refine Sigma.ext hsub ?_
      have hcast : ∀ (M : { N : Subgroup K // N.Normal })
          (_ : M = ⟨N, hN⟩)
          (f : letI := M.2; { f : K ⧸ M.1 →* A // Function.Injective f }),
          (∀ x : K, f.1 (QuotientGroup.mk x) = ψ (QuotientGroup.mk x)) →
          HEq f (⟨ψ, hψ⟩ : { f : K ⧸ N →* A // Function.Injective f }) := by
        rintro _ rfl f hf
        refine heq_of_eq (Subtype.ext ?_)
        ext x
        exact hf x
      exact hcast _ hsub _ (fun x => rfl)
  }⟩

lemma card_inj_eq_of_card_hom_eq {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    (hhom : ∀ (K : Type) [Group K] [Finite K], Nat.card (K →* G) = Nat.card (K →* H)) :
    ∀ n (K : Type) [Group K] [Finite K], Nat.card K = n →
      Nat.card { f : K →* G // Function.Injective f } =
        Nat.card { f : K →* H // Function.Injective f } := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro K _ _ hK
    classical
    have : Fintype K := Fintype.ofFinite K
    have : Fintype G := Fintype.ofFinite G
    have : Fintype H := Fintype.ofFinite H
    have : Finite (K →* G) := Finite.of_injective _ DFunLike.coe_injective
    have : Finite (K →* H) := Finite.of_injective _ DFunLike.coe_injective
    have : Fintype (K →* G) := Fintype.ofFinite _
    have : Fintype (K →* H) := Fintype.ofFinite _
    have : Fintype { N : Subgroup K // N.Normal } := Fintype.ofFinite _
    have : ∀ N : { N : Subgroup K // N.Normal },
        letI := N.2
        Fintype { f : K ⧸ N.1 →* G // Function.Injective f } := fun N => by
      have := N.2
      have : Finite (K ⧸ N.1 →* G) := Finite.of_injective _ DFunLike.coe_injective
      exact Fintype.ofFinite _
    have : ∀ N : { N : Subgroup K // N.Normal },
        letI := N.2
        Fintype { f : K ⧸ N.1 →* H // Function.Injective f } := fun N => by
      have := N.2
      have : Finite (K ⧸ N.1 →* H) := Finite.of_injective _ DFunLike.coe_injective
      exact Fintype.ofFinite _
    obtain ⟨eG⟩ := monoidHom_equiv_sigma_inj K G
    obtain ⟨eH⟩ := monoidHom_equiv_sigma_inj K H
    have hsum :
        ∑ N : { N : Subgroup K // N.Normal },
          Fintype.card (letI := N.2; { f : K ⧸ N.1 →* G // Function.Injective f }) =
        ∑ N : { N : Subgroup K // N.Normal },
          Fintype.card (letI := N.2; { f : K ⧸ N.1 →* H // Function.Injective f }) := by
      rw [← Fintype.card_sigma, ← Fintype.card_sigma,
          ← Fintype.card_congr eG, ← Fintype.card_congr eH,
          ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact hhom K
    let botN : { N : Subgroup K // N.Normal } := ⟨⊥, inferInstance⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ botN),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ botN)] at hsum
    have hrest :
        ∑ N ∈ Finset.univ.erase botN,
          Fintype.card (letI := N.2; { f : K ⧸ N.1 →* G // Function.Injective f }) =
        ∑ N ∈ Finset.univ.erase botN,
          Fintype.card (letI := N.2; { f : K ⧸ N.1 →* H // Function.Injective f }) := by
      refine Finset.sum_congr rfl fun N hN => ?_
      have := N.2
      have hne : N.1 ≠ ⊥ := by
        intro h
        exact (Finset.mem_erase.mp hN).1 (Subtype.ext h)
      have hcardN_gt : 1 < Nat.card N.1 := by
        have hpos : 0 < Nat.card N.1 := Nat.card_pos
        by_contra hle
        have heq1 : Nat.card N.1 = 1 := by omega
        have : Subsingleton N.1 := (Nat.card_eq_one_iff_unique.mp heq1).1
        apply hne
        ext x
        simp only [Subgroup.mem_bot]
        constructor
        · intro hx
          exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : N.1) 1)
        · intro hx
          rw [hx]
          exact N.1.one_mem
      have hlt : Nat.card (K ⧸ N.1) < n := by
        rw [← hK]
        have hmul : Nat.card (K ⧸ N.1) * Nat.card N.1 = Nat.card K := by
          rw [← Subgroup.index_eq_card, mul_comm]
          exact Subgroup.card_mul_index N.1
        have hposQ : 0 < Nat.card (K ⧸ N.1) := Nat.card_pos
        nlinarith
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact ih (Nat.card (K ⧸ N.1)) hlt (K ⧸ N.1) rfl
    have hbot :
        Fintype.card (letI := botN.2; { f : K ⧸ botN.1 →* G // Function.Injective f }) =
        Fintype.card (letI := botN.2; { f : K ⧸ botN.1 →* H // Function.Injective f }) := by
      omega
    have hqG : { f : K ⧸ (⊥ : Subgroup K) →* G // Function.Injective f } ≃
        { f : K →* G // Function.Injective f } := {
      toFun := fun f => ⟨f.1.comp (QuotientGroup.quotientBot.symm.toMonoidHom),
        f.2.comp QuotientGroup.quotientBot.symm.injective⟩
      invFun := fun f => ⟨f.1.comp (QuotientGroup.quotientBot.toMonoidHom),
        f.2.comp QuotientGroup.quotientBot.injective⟩
      left_inv := fun f => by
        ext q
        change f.1 (QuotientGroup.quotientBot.symm (QuotientGroup.quotientBot q)) = f.1 q
        rw [MulEquiv.symm_apply_apply]
      right_inv := fun f => by
        ext x
        change f.1 (QuotientGroup.quotientBot (QuotientGroup.quotientBot.symm x)) = f.1 x
        rw [MulEquiv.apply_symm_apply]
    }
    have hqH : { f : K ⧸ (⊥ : Subgroup K) →* H // Function.Injective f } ≃
        { f : K →* H // Function.Injective f } := {
      toFun := fun f => ⟨f.1.comp (QuotientGroup.quotientBot.symm.toMonoidHom),
        f.2.comp QuotientGroup.quotientBot.symm.injective⟩
      invFun := fun f => ⟨f.1.comp (QuotientGroup.quotientBot.toMonoidHom),
        f.2.comp QuotientGroup.quotientBot.injective⟩
      left_inv := fun f => by
        ext q
        change f.1 (QuotientGroup.quotientBot.symm (QuotientGroup.quotientBot q)) = f.1 q
        rw [MulEquiv.symm_apply_apply]
      right_inv := fun f => by
        ext x
        change f.1 (QuotientGroup.quotientBot (QuotientGroup.quotientBot.symm x)) = f.1 x
        rw [MulEquiv.apply_symm_apply]
    }
    have : Finite (K ⧸ (⊥ : Subgroup K) →* G) := Finite.of_injective _ DFunLike.coe_injective
    have : Finite (K ⧸ (⊥ : Subgroup K) →* H) := Finite.of_injective _ DFunLike.coe_injective
    have : Fintype { f : K ⧸ (⊥ : Subgroup K) →* G // Function.Injective f } := Fintype.ofFinite _
    have : Fintype { f : K ⧸ (⊥ : Subgroup K) →* H // Function.Injective f } := Fintype.ofFinite _
    rw [Nat.card_congr hqG.symm, Nat.card_congr hqH.symm,
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    convert hbot

lemma finite_group_prod_cancel {G H C : Type} [Group G] [Group H] [Group C]
    [Finite G] [Finite H] [Finite C] (e : G × C ≃* H × C) : Nonempty (G ≃* H) := by
  have hcard : Nat.card G = Nat.card H := by
    have h1 : Nat.card (G × C) = Nat.card (H × C) := Nat.card_congr e.toEquiv
    rw [Nat.card_prod, Nat.card_prod] at h1
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
  have hhom : ∀ (K : Type) [Group K] [Finite K], Nat.card (K →* G) = Nat.card (K →* H) := by
    intro K _ _
    have eProdG : (K →* G × C) ≃ (K →* G) × (K →* C) := {
      toFun := fun f => ((MonoidHom.fst G C).comp f, (MonoidHom.snd G C).comp f)
      invFun := fun p => p.1.prod p.2
      left_inv := fun f => by ext x <;> rfl
      right_inv := fun p => by ext x <;> rfl
    }
    have eProdH : (K →* H × C) ≃ (K →* H) × (K →* C) := {
      toFun := fun f => ((MonoidHom.fst H C).comp f, (MonoidHom.snd H C).comp f)
      invFun := fun p => p.1.prod p.2
      left_inv := fun f => by ext x <;> rfl
      right_inv := fun p => by ext x <;> rfl
    }
    have eHom : (K →* G × C) ≃ (K →* H × C) := {
      toFun := fun f => e.toMonoidHom.comp f
      invFun := fun f => e.symm.toMonoidHom.comp f
      left_inv := fun f => by ext x <;> simp
      right_inv := fun f => by ext x <;> simp
    }
    have h1 : Nat.card ((K →* G) × (K →* C)) = Nat.card ((K →* H) × (K →* C)) :=
      Nat.card_congr (eProdG.symm.trans (eHom.trans eProdH))
    rw [Nat.card_prod, Nat.card_prod] at h1
    have : Finite (K →* C) := Finite.of_injective _ DFunLike.coe_injective
    have : Nonempty (K →* C) := ⟨1⟩
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
  have hinj := card_inj_eq_of_card_hom_eq hhom (Nat.card G) G rfl
  have : Finite (G →* G) := Finite.of_injective _ DFunLike.coe_injective
  have : Nonempty { f : G →* G // Function.Injective f } := ⟨⟨MonoidHom.id G, Function.injective_id⟩⟩
  have hpos : 0 < Nat.card { f : G →* H // Function.Injective f } := by
    rw [← hinj]
    exact Nat.card_pos
  have : Nonempty { f : G →* H // Function.Injective f } := (Nat.card_pos_iff.mp hpos).1
  obtain ⟨f, hf⟩ := Classical.arbitrary { f : G →* H // Function.Injective f }
  have hbij : Function.Bijective f := by
    have := Fintype.ofFinite G
    have := Fintype.ofFinite H
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hf, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact hcard
  exact ⟨MulEquiv.ofBijective f hbij⟩

lemma finiteGrp_iso_of_mulEquiv {G H : FiniteGrp.{0}} (e : G ≃* H) : Nonempty (G ≅ H) :=
  ⟨{ hom := FiniteGrp.ofHom e.toMonoidHom
     inv := FiniteGrp.ofHom e.symm.toMonoidHom
     hom_inv_id := by ext x; exact e.symm_apply_apply x
     inv_hom_id := by ext x; exact e.apply_symm_apply x }⟩

lemma mulEquiv_of_finiteGrp_iso {G H : FiniteGrp.{0}} (e : G ≅ H) : Nonempty (G ≃* H) :=
  ⟨{ toFun := e.hom.hom.hom
     invFun := e.inv.hom.hom
     left_inv := fun x => congrArg (fun f : G ⟶ G => f.hom.hom x) e.hom_inv_id
     right_inv := fun x => congrArg (fun f : H ⟶ H => f.hom.hom x) e.inv_hom_id
     map_mul' := e.hom.hom.hom.map_mul }⟩


theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R3_H2_R1.H2 := by
  intro _k _hk G H _hG _hH heq
  have hiso : Nonempty (FiniteGrp.of (G × Multiplicative (ZMod 2)) ≅
      FiniteGrp.of (H × Multiplicative (ZMod 2))) := Quotient.exact heq
  obtain ⟨iso⟩ := hiso
  obtain ⟨me⟩ := mulEquiv_of_finiteGrp_iso iso
  obtain ⟨meGH⟩ := finite_group_prod_cancel me
  exact Quotient.sound (finiteGrp_iso_of_mulEquiv meGH)
