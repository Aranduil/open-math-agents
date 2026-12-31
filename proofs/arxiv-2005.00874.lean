import OMAStatements.S_arxiv_2005_00874

open AlgebraicGeometry CategoryTheory TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_00874.main := by
  intro X Y _ _ _ _ f U V hU hV hUne e he
  let 𝒰 : X.OpenCover := X.openCoverOfIsOpenCover U hU
  let 𝒱 : Y.OpenCover := Y.openCoverOfIsOpenCover V hV
  have hg_compat : ∀ i j : Bool,
      Limits.pullback.fst ((V i).ι) ((V j).ι) ≫ (e i).inv ≫ (U i).ι =
        Limits.pullback.snd ((V i).ι) ((V j).ι) ≫ (e j).inv ≫ (U j).ι := by
    intro i j
    let W := Limits.pullback ((V i).ι) ((V j).ι)
    let wι : W ⟶ Y := Limits.pullback.fst _ _ ≫ (V i).ι
    have : IsOpenImmersion wι := inferInstance
    have : IsReduced W := isReduced_of_isOpenImmersion wι
    have : PreirreducibleSpace W := wι.isOpenEmbedding.preirreducibleSpace
    have : Nonempty (U i ⊓ U j).toScheme :=
      (nonempty_preirreducible_inter (U i).2 (U j).2 (hUne i) (hUne j)).to_subtype
    let h : (U i ⊓ U j).toScheme ⟶ W := Limits.pullback.lift (X.homOfLE (inf_le_left : U i ⊓ U j ≤ U i) ≫ (e i).hom)
      (X.homOfLE (inf_le_right : U i ⊓ U j ≤ U j) ≫ (e j).hom) (by
        simp [← he i, ← he j])
    have : IsOpenImmersion (h ≫ Limits.pullback.fst ((V i).ι) ((V j).ι)) := by
      simp only [h, Limits.pullback.lift_fst]
      infer_instance
    have : IsOpenImmersion h := .of_comp h (Limits.pullback.fst ((V i).ι) ((V j).ι))
    have : IsDominant h := ⟨IsOpenMap.denseRange_of_isPreirreducibleSpace _ h.isOpenEmbedding.isOpenMap⟩
    refine ext_of_isDominant h ?_
    simp only [h, ← Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_snd]
    simp
  let g : Y ⟶ X := 𝒱.glueMorphisms (fun i => (e i).inv ≫ (U i).ι) hg_compat
  have hgl : ∀ i : 𝒱.I₀, (V i).ι ≫ g = (e i).inv ≫ (U i).ι := fun i => 𝒱.ι_glueMorphisms _ hg_compat i
  refine ⟨⟨g, 𝒰.hom_ext _ _ fun i => ?_, 𝒱.hom_ext _ _ fun i => ?_⟩⟩
  · change (U i).ι ≫ f ≫ g = (U i).ι ≫ 𝟙 X
    simp [reassoc_of% (he i), hgl i]
  · change (V i).ι ≫ g ≫ f = (V i).ι ≫ 𝟙 Y
    simp [reassoc_of% (hgl i), he i]
