import OMAReductions.R_arxiv_2107_00735_c2_R1

open OMA.S_arxiv_2107_00735_c2 CategoryTheory

private noncomputable def subFDRep {G : Type} [Group G] (V : FDRep ℂ G)
    (S : Submodule ℂ V) (hS : ∀ g : G, ∀ x ∈ S, V.ρ g x ∈ S) : FDRep ℂ G :=
  let ρS : Representation ℂ G S :=
    { toFun := fun g =>
        { toFun := fun x => ⟨V.ρ g x.val, hS g x.val x.property⟩
          map_add' := fun a b => Subtype.ext (map_add (V.ρ g) a.val b.val)
          map_smul' := fun c a => Subtype.ext (map_smul (V.ρ g) c a.val) }
      map_one' := by ext x; simp
      map_mul' := fun g h => by ext x; simp [map_mul] }
  FDRep.of ρS

theorem OMA.solution : OMA.R_arxiv_2107_00735_c2_R1.H2 := by
  intro G _ _
  classical
  have h1mem : (1 : ℚ) ∈ codegrees G := by
    let V : FDRep ℂ G := FDRep.of (Representation.trivial ℂ G ℂ)
    have hdim : Module.finrank ℂ V = 1 := Module.finrank_self ℂ
    have hsimp : Simple V := by
      refine ⟨fun {W} f hf => ⟨fun hiso hz => ?_, fun hne => ?_⟩⟩
      · have h2 : (𝟙 V : V ⟶ V) = 0 :=
          (IsIso.inv_hom_id f).symm.trans ((congrArg (fun g => inv f ≫ g) hz).trans Limits.comp_zero)
        have h3 : (1 : ℂ) = 0 := by
          have := congrArg (fun φ : V ⟶ V => φ.hom.hom (1 : ℂ)) h2
          exact this
        exact one_ne_zero h3
      · have hinj : Function.Injective f.hom.hom := by
          rw [injective_iff_map_eq_zero]
          intro w hw
          let K : Submodule ℂ W := LinearMap.ker f.hom.hom.hom
          have hK_inv : ∀ g : G, ∀ x ∈ K, W.ρ g x ∈ K := by
            intro g x hx
            change f.hom.hom (W.ρ g x) = 0
            have hc := congrArg (fun φ : W.V ⟶ V.V => φ.hom x) (f.comm g)
            change f.hom.hom (W.ρ g x) = V.ρ g (f.hom.hom x) at hc
            rw [hc, show f.hom.hom x = 0 from hx, map_zero]
          let KW : FDRep ℂ G := subFDRep W K hK_inv
          let inc : KW ⟶ W :=
            { hom := FGModuleCat.ofHom K.subtype
              comm := fun g => by ext x; rfl }
          have hcomp : inc ≫ f = 0 ≫ f := by
            apply Action.Hom.ext
            apply FGModuleCat.hom_ext
            apply LinearMap.ext
            intro x
            rw [Limits.zero_comp]
            change f.hom.hom (inc.hom.hom x) = 0
            exact x.property
          have hinc0 : inc = 0 := hf.right_cancellation _ _ hcomp
          have hval := congrArg (fun φ : KW ⟶ W => φ.hom.hom ⟨w, hw⟩) hinc0
          change w = 0 at hval
          exact hval
        have hsurj : Function.Surjective f.hom.hom := by
          intro y
          have hex : ∃ w : W, f.hom.hom w ≠ 0 := by
            by_contra h
            push Not at h
            apply hne
            apply Action.Hom.ext
            apply FGModuleCat.hom_ext
            apply LinearMap.ext
            intro w
            exact h w
          obtain ⟨w0, hw0⟩ := hex
          have hspan : Submodule.span ℂ ({f.hom.hom w0} : Set V) = ⊤ := by
            apply Submodule.eq_top_of_finrank_eq
            rw [finrank_span_singleton hw0, hdim]
          have hym : y ∈ Submodule.span ℂ ({f.hom.hom w0} : Set V) := by
            rw [hspan]; trivial
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hym
          exact ⟨c • w0, by simpa using hc⟩
        let e : W ≃ₗ[ℂ] V := LinearEquiv.ofBijective f.hom.hom.hom ⟨hinj, hsurj⟩
        let finv : V ⟶ W :=
          { hom := FGModuleCat.ofHom e.symm.toLinearMap
            comm := fun g => by
              apply FGModuleCat.hom_ext
              apply LinearMap.ext
              intro y
              apply e.injective
              have h1 := congrArg (fun φ : W.V ⟶ V.V => φ.hom (e.symm y)) (f.comm g)
              change e (W.ρ g (e.symm y)) = V.ρ g (e (e.symm y)) at h1
              change e (e.symm (V.ρ g y)) = e (W.ρ g (e.symm y))
              rw [e.apply_symm_apply, h1, e.apply_symm_apply] }
        refine ⟨⟨finv, ?_, ?_⟩⟩
        · apply Action.Hom.ext; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro w
          exact e.symm_apply_apply w
        · apply Action.Hom.ext; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro y
          exact e.apply_symm_apply y
    refine ⟨V, hsimp, ?_⟩
    have hG_pos : (0 : ℚ) < (Nat.card G : ℚ) := by
      exact_mod_cast (Nat.card_pos : 0 < Nat.card G)
    have hker : Nat.card {g : G // V.character g = (Module.finrank ℂ V : ℂ)} = Nat.card G := by
      have hchar (g : G) : V.character g = (Module.finrank ℂ V : ℂ) := by
        change LinearMap.trace ℂ ℂ (LinearMap.id : ℂ →ₗ[ℂ] ℂ) = (Module.finrank ℂ ℂ : ℂ)
        simp
      exact Nat.card_congr (Equiv.subtypeUnivEquiv hchar)
    rw [hker, hdim]
    simp [ne_of_gt hG_pos]
  have hfin : (codegrees G).Finite := by
    let : Fintype G := Fintype.ofFinite G
    have hdim_le : ∀ V : FDRep ℂ G, Simple V → Module.finrank ℂ V ≤ Nat.card G := by
      intro V hV
      have hne0 : ∃ v : V, v ≠ 0 := by
        by_contra h
        push Not at h
        have hzero : (𝟙 V : V ⟶ V) = 0 := by
          apply Action.Hom.ext; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro v
          exact h v
        have : ¬ Limits.IsZero V := @Simple.not_isZero _ _ _ V hV
        exact this ((Limits.IsZero.iff_id_eq_zero V).mpr hzero)
      obtain ⟨v0, hv0⟩ := hne0
      let S : Submodule ℂ V := Submodule.span ℂ (Set.range fun g : G => V.ρ g v0)
      have hS_inv : ∀ g : G, ∀ x ∈ S, V.ρ g x ∈ S := by
        intro g x hx
        refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by
          rw [map_add]; exact S.add_mem ha hb) (fun c a _ ha => by
          rw [map_smul]; exact S.smul_mem c ha) hx
        rintro _ ⟨h, rfl⟩
        exact Submodule.subset_span ⟨g * h, by simp [map_mul]⟩
      let W : FDRep ℂ G := subFDRep V S hS_inv
      let inc : W ⟶ V :=
        { hom := FGModuleCat.ofHom S.subtype
          comm := fun g => by ext x; rfl }
      have hmono : Mono inc :=
        ⟨fun {Z} g1 g2 h => by
          apply Action.Hom.ext; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro z
          exact Subtype.val_injective (congrArg (fun φ : Z ⟶ V => φ.hom.hom z) h)⟩
      have hne_inc : inc ≠ 0 := by
        intro hz
        have hmem : v0 ∈ S := Submodule.subset_span ⟨1, by simp⟩
        have hv : v0 = 0 := by
          have := congrArg (fun φ : W ⟶ V => φ.hom.hom ⟨v0, hmem⟩) hz
          exact this
        exact hv0 hv
      have hiso : IsIso inc := (hV.mono_isIso_iff_nonzero inc).mpr hne_inc
      have hsurj : Function.Surjective S.subtype := by
        intro y
        refine ⟨(inv inc).hom.hom y, ?_⟩
        have hcomp := congrArg (fun φ : V ⟶ V => φ.hom.hom y) (IsIso.inv_hom_id inc)
        change ((inv inc).hom.hom y).val = y at hcomp
        exact hcomp
      have hS_top : S = ⊤ := by
        ext y
        constructor
        · intro _; trivial
        · intro _; obtain ⟨x, hx⟩ := hsurj y; exact hx ▸ x.property
      have hrange_fin : (Set.range fun g : G => V.ρ g v0).Finite := Set.finite_range _
      calc Module.finrank ℂ V = Module.finrank ℂ S := by rw [hS_top, finrank_top]
        _ ≤ hrange_fin.toFinset.card := by
            have hS_eq : S = Submodule.span ℂ (hrange_fin.toFinset : Set V) := by
              simp [S]
            rw [hS_eq]
            exact finrank_span_finset_le_card (R := ℂ) hrange_fin.toFinset
        _ ≤ Fintype.card G := by
            calc hrange_fin.toFinset.card
                ≤ (Finset.univ.image (fun g : G => V.ρ g v0)).card := by
                  apply Finset.card_le_card
                  intro x hx
                  rw [Set.Finite.mem_toFinset] at hx
                  obtain ⟨g, rfl⟩ := hx
                  exact Finset.mem_image_of_mem _ (Finset.mem_univ g)
              _ ≤ Finset.univ.card := Finset.card_image_le
              _ = Fintype.card G := Finset.card_univ
        _ = Nat.card G := (Nat.card_eq_fintype_card).symm
    let B : Finset ℚ := (Finset.Icc 0 (Nat.card G) ×ˢ Finset.Icc 0 (Nat.card G)).image
      (fun p : ℕ × ℕ => (Nat.card G : ℚ) / ((p.1 : ℚ) * (p.2 : ℚ)))
    refine (Finset.finite_toSet B).subset ?_
    rintro q ⟨V, hV, rfl⟩
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(Nat.card {g : G // V.character g = (Module.finrank ℂ V : ℂ)}, Module.finrank ℂ V), ?_, rfl⟩)
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩,
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, hdim_le V hV⟩⟩
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  exact Nat.one_le_iff_ne_zero.mpr (by
    intro hz
    have hempty := (Set.ncard_eq_zero hfin).mp hz
    exact Set.notMem_empty (1 : ℚ) (hempty ▸ h1mem))
