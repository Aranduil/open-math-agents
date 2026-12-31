import OMAReductions.R_mo_450420_R1

-- Step: mo-450420.R1.H4
-- Credit: @CainMinami


namespace OMA.H4Part1
open CategoryTheory Limits AlgebraicGeometry Opposite OMA.S_mo_450420

noncomputable section

def etalePointFiberEquiv {T S : Scheme.{0}} (h : T ⟶ S)
    {Ω : Type 0} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ T) (U : S.Etale) :
    ((etaleBaseChange h ⋙ (Scheme.pointSmallEtale s).fiber).obj U) ≃
      ((Scheme.pointSmallEtale (s ≫ h)).fiber.obj U) where
  toFun α :=
    let a : Spec (.of Ω) ⟶ pullback U.hom h := α.left
    have hw : a ≫ pullback.snd U.hom h = s := Over.w α
    Over.homMk (a ≫ pullback.fst U.hom h) (by
      show (a ≫ pullback.fst U.hom h) ≫ U.hom = s ≫ h
      rw [Category.assoc, pullback.condition, ← Category.assoc, hw])
  invFun β :=
    let b : Spec (.of Ω) ⟶ U.left := β.left
    have hw : b ≫ U.hom = s ≫ h := Over.w β
    Over.homMk (pullback.lift b s hw) (by
      show pullback.lift b s hw ≫ pullback.snd U.hom h = s
      exact pullback.lift_snd _ _ _)
  left_inv α := by
    let a : Spec (.of Ω) ⟶ pullback U.hom h := α.left
    have hw : a ≫ pullback.snd U.hom h = s := Over.w α
    apply Over.OverMorphism.ext
    show pullback.lift (a ≫ pullback.fst U.hom h) s _ = a
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans hw.symm
  right_inv β := by
    let b : Spec (.of Ω) ⟶ U.left := β.left
    have hw : b ≫ U.hom = s ≫ h := Over.w β
    apply Over.OverMorphism.ext
    show pullback.lift b s hw ≫ pullback.fst U.hom h = b
    exact pullback.lift_fst _ _ _

lemma etalePointFiberEquiv_naturality {T S : Scheme.{0}} (h : T ⟶ S)
    {Ω : Type 0} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ T)
    {U V : S.Etale} (f : U ⟶ V)
    (α : (etaleBaseChange h ⋙ (Scheme.pointSmallEtale s).fiber).obj U) :
    etalePointFiberEquiv h s V ((etaleBaseChange h ⋙ (Scheme.pointSmallEtale s).fiber).map f α) =
      (Scheme.pointSmallEtale (s ≫ h)).fiber.map f (etalePointFiberEquiv h s U α) := by
  let a : Spec (.of Ω) ⟶ pullback U.hom h := α.left
  let m : pullback U.hom h ⟶ pullback V.hom h := ((etaleBaseChange h).map f).left
  have hm : m ≫ pullback.fst V.hom h = pullback.fst U.hom h ≫ f.left := pullback.lift_fst _ _ _
  apply Over.OverMorphism.ext
  show (a ≫ m) ≫ pullback.fst V.hom h = (a ≫ pullback.fst U.hom h) ≫ f.left
  rw [Category.assoc, hm, Category.assoc]

def etalePointFiberIso {T S : Scheme.{0}} (h : T ⟶ S)
    {Ω : Type 0} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ T) :
    etaleBaseChange h ⋙ (Scheme.pointSmallEtale s).fiber ≅
      (Scheme.pointSmallEtale (s ≫ h)).fiber :=
  NatIso.ofComponents (fun U => (etalePointFiberEquiv h s U).toIso) (by
    intro U V f
    ext α
    exact etalePointFiberEquiv_naturality h s f α)

def skyscraperCompPushforwardIso {T S : Scheme.{0}} (h : T ⟶ S)
    {Ω : Type 0} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ T) :
    (Scheme.pointSmallEtale s).skyscraperSheafFunctor (A := AddCommGrpCat.{0}) ⋙ pushforward h ≅
      (Scheme.pointSmallEtale (s ≫ h)).skyscraperSheafFunctor (A := AddCommGrpCat.{0}) :=
  NatIso.ofComponents (fun M =>
    (fullyFaithfulSheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{0}).preimageIso
      (Functor.isoWhiskerRight (NatIso.op (etalePointFiberIso h s)).symm
        (piFunctor.{0}.obj M))) (by
    intro M N φ
    apply Sheaf.hom_ext
    ext U : 2
    exact ((piFunctor.{0}.map φ).naturality
      ((NatIso.op (etalePointFiberIso h s)).symm.hom.app U)).symm)

def sheafFiberPullbackIso {T S : Scheme.{0}} (h : T ⟶ S)
    {Ω : Type 0} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ T) :
    (Scheme.pointSmallEtale (s ≫ h)).sheafFiber (A := AddCommGrpCat.{0}) ≅
      inverseImage h ⋙ (Scheme.pointSmallEtale s).sheafFiber (A := AddCommGrpCat.{0}) :=
  (conjugateIsoEquiv
    ((adj h).comp (Scheme.pointSmallEtale s).skyscraperSheafAdjunction)
    (Scheme.pointSmallEtale (s ≫ h)).skyscraperSheafAdjunction).symm
    (skyscraperCompPushforwardIso h s)

lemma preservesLimit_of_jointlyReflectIsomorphisms
    {C D : Type*} [Category* C] [Category* D]
    {ι : Type*} {E : ι → Type*} [∀ i, Category* (E i)]
    {J : Type*} [Category* J] (K : J ⥤ C)
    (G : C ⥤ D) (F : ∀ i, D ⥤ E i)
    (hF : JointlyReflectIsomorphisms F)
    [HasLimit (K ⋙ G)]
    [∀ i, PreservesLimit (K ⋙ G) (F i)]
    [∀ i, PreservesLimit K (G ⋙ F i)] :
    PreservesLimit K G where
  preserves {c} hc := by
    let c' := limit.cone (K ⋙ G)
    let hc' := limit.isLimit (K ⋙ G)
    let φ : G.obj c.pt ⟶ c'.pt := hc'.lift (G.mapCone c)
    have hφ : ∀ i, IsIso ((F i).map φ) := by
      intro i
      let h1 : IsLimit ((F i).mapCone c') := isLimitOfPreserves (F i) hc'
      let h2 : IsLimit ((G ⋙ F i).mapCone c) := isLimitOfPreserves (G ⋙ F i) hc
      refine ⟨h2.lift ((F i).mapCone c'), ?_, ?_⟩
      · apply h2.hom_ext
        intro j
        rw [Category.assoc, h2.fac]
        dsimp [φ]
        rw [← Functor.map_comp, hc'.fac]
        simp
      · apply h1.hom_ext
        intro j
        dsimp only [Functor.mapCone_π_app]
        rw [Category.assoc, ← Functor.map_comp]
        dsimp only [φ]
        rw [hc'.fac]
        have := h2.fac ((F i).mapCone c') j
        simpa using this
    have : IsIso φ := hF.isIso φ
    refine ⟨IsLimit.ofIsoLimit hc' (Cone.ext (c := c') (c' := G.mapCone c) (asIso φ).symm (fun j => ?_))⟩
    dsimp [c', φ]
    symm
    rw [IsIso.inv_comp_eq]
    exact (hc'.fac (G.mapCone c) j).symm

instance preservesFiniteLimits_inverseImage {T S : Scheme.{0}} (h : T ⟶ S) :
    PreservesFiniteLimits (inverseImage h) := by
  constructor
  intro J _ _
  constructor
  intro K
  have hcons :=
    (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' T).jointlyReflectIsomorphisms
      AddCommGrpCat.{0}
  have : ∀ Φ : (ObjectProperty.ofObj (fun (t : T) => Scheme.pointSmallEtale
      ((Scheme.SpecToEquivOfField (SeparableClosure (T.residueField t)) _).2
        ⟨t, CommRingCat.ofHom (algebraMap (T.residueField t) _)⟩))).FullSubcategory,
      PreservesLimit K (inverseImage h ⋙ Φ.obj.sheafFiber (A := AddCommGrpCat.{0})) := by
    rintro ⟨Φ, ⟨t⟩⟩
    exact preservesLimit_of_natIso K (sheafFiberPullbackIso h _)
  exact preservesLimit_of_jointlyReflectIsomorphisms K (inverseImage h) _ hcons

instance preservesHomology_inverseImage {T S : Scheme.{0}} (h : T ⟶ S) :
    (inverseImage h).PreservesHomology := by
  have : PreservesColimitsOfSize.{0, 0} (inverseImage h) :=
    (adj h).leftAdjoint_preservesColimits
  have : PreservesFiniteColimits (inverseImage h) := inferInstance
  exact inferInstance

lemma part1 {T S : Scheme.{0}} (h : T ⟶ S)
    (K : CochainComplex (AbSh S) ℤ) (n : ℤ) :
    Nonempty
      ((((inverseImage h).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology n ≅
        (inverseImage h).obj (K.homology n)) := by
  exact ⟨(ShortComplex.homologyFunctorIso (inverseImage h)).app (K.sc n)⟩

end
end OMA.H4Part1


namespace OMA.H4Part2
open CategoryTheory Limits AlgebraicGeometry Opposite OMA.S_mo_450420

noncomputable section

private theorem torsionEpi {X : Scheme.{0}} {A B : AbSh X} (u : A ⟶ B) [Epi u]
    (h : IsTorsionSheaf A) : IsTorsionSheaf B := by
  intro U x
  let S : Sieve U :=
    { arrows := fun _ i => ∃ m : ℕ, 0 < m ∧ m • B.obj.map i.op x = 0
      downward_closed := by
        rintro V W i ⟨m, hm, he⟩ k
        refine ⟨m, hm, ?_⟩
        rw [op_comp, B.obj.map_comp, ConcreteCategory.comp_apply,
          ← map_nsmul, he, map_zero] }
  refine ⟨S, ?_, fun _ _ hi => hi⟩
  have hloc : Sheaf.IsLocallySurjective u :=
    (Sheaf.isLocallySurjective_iff_epi' _ u).2 inferInstance
  apply X.smallEtaleTopology.transitive (hloc.imageSieve_mem x)
  rintro V i ⟨y, hy⟩
  obtain ⟨W, hW, hk⟩ := h V y
  refine X.smallEtaleTopology.superset_covering ?_ hW
  intro Z k hkw
  obtain ⟨m, hm, he⟩ := hk k hkw
  change ∃ m : ℕ, 0 < m ∧ m • B.obj.map (k ≫ i).op x = 0
  refine ⟨m, hm, ?_⟩
  rw [op_comp, B.obj.map_comp, ConcreteCategory.comp_apply, ← hy,
    ← NatTrans.naturality_apply, ← map_nsmul, he, map_zero]

private theorem groupSum (D : ℕ → AddCommGrpCat.{0}) (P : AddCommGrpCat.{0})
    (ι : ∀ i, D i ⟶ P) (hc : IsColimit (Cofan.mk P ι))
    (hd : ∀ i, (i + 1) • 𝟙 (D i) = 0) (x : P) :
    ∃ m : ℕ, 0 < m ∧ m • x = 0 := by
  let T := AddCommGroup.torsion P
  let q : P ⟶ AddCommGrpCat.of (P ⧸ T) := AddCommGrpCat.ofHom (QuotientAddGroup.mk' T)
  have hq : q = 0 := by
    apply hc.hom_ext
    rintro ⟨i⟩
    change ι i ≫ q = ι i ≫ 0
    rw [comp_zero]
    ext y
    change QuotientAddGroup.mk' T (ι i y) = 0
    apply (QuotientAddGroup.eq_zero_iff _).2
    apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    refine ⟨i + 1, Nat.succ_pos i, ?_⟩
    rw [← map_nsmul]
    have hy : (i + 1) • y = 0 := ConcreteCategory.congr_hom (hd i) y
    rw [hy, map_zero]
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mp
  change x ∈ T
  exact (QuotientAddGroup.eq_zero_iff _).1 (ConcreteCategory.congr_hom hq x)

private theorem sheafSum {X : Scheme.{0}} (D : ℕ → AbSh X) (P : AbSh X)
    (ι : ∀ i, D i ⟶ P) (hc : IsColimit (Cofan.mk P ι))
    (hd : ∀ i, (i + 1) • 𝟙 (D i) = 0) : IsTorsionSheaf P := by
  let J := X.smallEtaleTopology
  let E := fun i => (D i).obj
  let v : (∐ E) ⟶ P.obj := Sigma.desc (fun i => (ι i).hom)
  let Q := (presheafToSheaf J AddCommGrpCat.{0}).obj (∐ E)
  let u : Q ⟶ P := ⟨sheafifyLift J v P.property⟩
  have fac : toSheafify J (∐ E) ≫ u.hom = v := toSheafify_sheafifyLift J v P.property
  have : Epi u := by
    constructor
    intro Z a b hab
    apply hc.hom_ext
    rintro ⟨i⟩
    apply Sheaf.hom_ext
    change (ι i).hom ≫ a.hom = (ι i).hom ≫ b.hom
    have hi : Sigma.ι E i ≫ v = (ι i).hom := Sigma.ι_desc _ _
    have hw : u.hom ≫ a.hom = u.hom ≫ b.hom := congrArg (fun w => w.hom) hab
    rw [← hi, ← fac, Category.assoc, Category.assoc, Category.assoc, hw, Category.assoc]
  apply torsionEpi u
  intro U x
  refine ⟨_, Presheaf.imageSieve_mem J (toSheafify J (∐ E)) x, ?_⟩
  rintro V k ⟨y, hy⟩
  let ev := (evaluation X.Etaleᵒᵖ AddCommGrpCat.{0}).obj (Opposite.op V)
  have he := isColimitCofanMkObjOfIsColimit ev E _ (coproductIsCoproduct E)
  have hk : ∀ i, (i + 1) • 𝟙 (ev.obj (E i)) = 0 := by
    intro i
    let G := sheafToPresheaf J AddCommGrpCat.{0} ⋙ ev
    have h := congrArg G.map (hd i)
    rw [G.map_nsmul, G.map_id, G.map_zero] at h
    exact h
  obtain ⟨m, hm, hy'⟩ := groupSum _ _ _ he hk y
  refine ⟨m, hm, ?_⟩
  rw [← hy, ← map_nsmul, hy', map_zero]

private def torsionSubgroup {X : Scheme.{0}} (B : AbSh X) (k : ℕ) (U : X.Etaleᵒᵖ) :
    AddSubgroup (B.obj.obj U) where
  carrier := { s | (k + 1) • s = 0 }
  add_mem' := fun {a b} ha hb => by
    change (k + 1) • (a + b) = 0
    rw [smul_add, ha, hb, add_zero]
  zero_mem' := by change (k + 1) • (0 : B.obj.obj U) = 0; simp
  neg_mem' := fun {a} ha => by
    change (k + 1) • (-a) = 0
    rw [smul_neg, ha, neg_zero]

private def torsionSubsheaf {X : Scheme.{0}} (B : AbSh X) (k : ℕ) : AbSh X where
  obj :=
    { obj := fun U => AddCommGrpCat.of (torsionSubgroup B k U)
      map := fun {U V} f => AddCommGrpCat.ofHom
        { toFun := fun s => ⟨B.obj.map f s.1, by
            change (k + 1) • B.obj.map f s.1 = 0
            rw [← map_nsmul, s.2, map_zero]⟩
          map_zero' := by ext; exact map_zero _
          map_add' := fun x y => by ext; exact map_add _ _ _ }
      map_id := fun U => by ext s; exact ConcreteCategory.congr_hom (B.obj.map_id U) s.1
      map_comp := fun f g => by ext s; exact ConcreteCategory.congr_hom (B.obj.map_comp f g) s.1 }
  property := by
    intro A U S hS x hx
    let incl : ∀ V, AddCommGrpCat.of (torsionSubgroup B k V) ⟶ B.obj.obj V :=
      fun V => AddCommGrpCat.ofHom (torsionSubgroup B k V).subtype
    let x' : Presieve.FamilyOfElements (B.obj ⋙ coyoneda.obj (op A)) S.arrows :=
      fun V i hi => (x i hi : A ⟶ AddCommGrpCat.of (torsionSubgroup B k (op V))) ≫ incl (op V)
    have hx' : x'.Compatible := fun V₁ V₂ W g₁ g₂ f₁ f₂ h1 h2 hcomm => by
      have h : (x f₁ h1 : A ⟶ _) ≫ _ = (x f₂ h2 : A ⟶ _) ≫ _ := hx g₁ g₂ h1 h2 hcomm
      change ((x f₁ h1 : A ⟶ _) ≫ incl (op V₁)) ≫ B.obj.map g₁.op =
        ((x f₂ h2 : A ⟶ _) ≫ incl (op V₂)) ≫ B.obj.map g₂.op
      ext a
      exact congrArg (fun (φ : A ⟶ AddCommGrpCat.of (torsionSubgroup B k (op W))) => (φ a).1) h
    obtain ⟨t0, ht, huniq⟩ := B.property A S hS x' hx'
    let t : A ⟶ B.obj.obj (op U) := t0
    have ht0 : ∀ a : A, (k + 1) • t a = 0 := by
      intro a
      have hzero : (k + 1) • t = (0 : A ⟶ B.obj.obj (op U)) := by
        refine (B.property A S hS).isSeparatedFor.ext fun V i hi => ?_
        change ((k + 1) • t) ≫ B.obj.map i.op = (0 : A ⟶ B.obj.obj (op U)) ≫ B.obj.map i.op
        rw [Preadditive.nsmul_comp, zero_comp]
        let xi : A ⟶ AddCommGrpCat.of (torsionSubgroup B k (op V)) := x i hi
        have hti : t ≫ B.obj.map i.op = xi ≫ incl (op V) := ht i hi
        rw [hti]
        ext b
        exact (xi b).2
      exact ConcreteCategory.congr_hom hzero a
    let t' : A ⟶ AddCommGrpCat.of (torsionSubgroup B k (op U)) :=
      AddCommGrpCat.ofHom
        { toFun := fun a => ⟨t a, ht0 a⟩
          map_zero' := by ext; exact map_zero _
          map_add' := fun a b => by ext; exact map_add _ _ _ }
    refine ⟨t', ?_, ?_⟩
    · intro V i hi
      change t' ≫ _ = (x i hi : A ⟶ AddCommGrpCat.of (torsionSubgroup B k (op V)))
      ext a
      exact ConcreteCategory.congr_hom (ht i hi) a
    · intro s0 hs
      let s : A ⟶ AddCommGrpCat.of (torsionSubgroup B k (op U)) := s0
      have hseq : s ≫ incl (op U) = t := huniq (s ≫ incl (op U)) (fun V i hi => by
        change (s ≫ incl (op U)) ≫ B.obj.map i.op = (x i hi : A ⟶ _) ≫ incl (op V)
        ext a
        exact congrArg (fun (φ : A ⟶ AddCommGrpCat.of (torsionSubgroup B k (op V))) => (φ a).1)
          (hs i hi))
      change s = t'
      ext a
      exact ConcreteCategory.congr_hom hseq a

private def torsionSubsheafIncl {X : Scheme.{0}} (B : AbSh X) (k : ℕ) :
    torsionSubsheaf B k ⟶ B :=
  ⟨{ app := fun U => AddCommGrpCat.ofHom (torsionSubgroup B k U).subtype
     naturality := fun _ _ _ => by ext s; rfl }⟩

lemma part2 {T S : Scheme.{0}} (h : T ⟶ S) (B : AbSh S) (hB : IsTorsionSheaf B) :
    IsTorsionSheaf ((inverseImage h).obj B) := by
  let J := S.smallEtaleTopology
  let K : ℕ → AbSh S := fun k => torsionSubsheaf B k
  let ι : ∀ k, K k ⟶ B := fun k => torsionSubsheafIncl B k
  let E : ℕ → S.Etaleᵒᵖ ⥤ AddCommGrpCat.{0} := fun k => (K k).obj
  let Q : AbSh S := (presheafToSheaf J AddCommGrpCat.{0}).obj (∐ E)
  let inQ : ∀ k, K k ⟶ Q := fun k => ⟨Sigma.ι E k ≫ toSheafify J (∐ E)⟩
  have hcQ : IsColimit (Cofan.mk Q inQ) :=
    Cofan.IsColimit.mk _
      (fun s => ⟨sheafifyLift J (Sigma.desc (fun k => (s.inj k).hom)) s.pt.property⟩)
      (fun s k => by
        apply Sheaf.hom_ext
        change (Sigma.ι E k ≫ toSheafify J (∐ E)) ≫ sheafifyLift J _ _ = (s.inj k).hom
        rw [Category.assoc, toSheafify_sheafifyLift, Sigma.ι_desc])
      (fun s m hm => by
        apply Sheaf.hom_ext
        apply sheafify_hom_ext J _ _ s.pt.property
        rw [toSheafify_sheafifyLift]
        apply Limits.Sigma.hom_ext
        intro k
        rw [Sigma.ι_desc, ← Category.assoc]
        exact congrArg (fun w => w.hom) (hm k))
  let p : Q ⟶ B := hcQ.desc (Cofan.mk B ι)
  have hp_in : ∀ k, inQ k ≫ p = ι k := fun k => hcQ.fac (Cofan.mk B ι) ⟨k⟩
  have hK : ∀ k, (k + 1) • 𝟙 (K k) = 0 := by
    intro k
    apply Sheaf.hom_ext
    ext U s
    exact Subtype.ext s.2
  have hp : Epi p := by
    constructor
    intro Z f g hfg
    apply Sheaf.hom_ext
    ext U s
    obtain ⟨R, hR, hRs⟩ := hB U.unop s
    let zf : AddCommGrpCat.of ℤ ⟶ Z.obj.obj U :=
      AddCommGrpCat.ofHom (zmultiplesHom (Z.obj.obj U) (f.hom.app U s))
    let zg : AddCommGrpCat.of ℤ ⟶ Z.obj.obj U :=
      AddCommGrpCat.ofHom (zmultiplesHom (Z.obj.obj U) (g.hom.app U s))
    have hzeq : zf = zg := by
      refine (Z.property (AddCommGrpCat.of ℤ) R hR).isSeparatedFor.ext fun V i hi => ?_
      obtain ⟨m, hm, hms⟩ := hRs i hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
      have hcomm : ι k ≫ f = ι k ≫ g := by
        have := inQ k ≫= hfg
        simpa [← Category.assoc, hp_in k] using this
      let y : (K k).obj.obj (op V) := ⟨B.obj.map i.op s, hms⟩
      change zf ≫ Z.obj.map i.op = zg ≫ Z.obj.map i.op
      ext
      change Z.obj.map i.op ((1 : ℤ) • f.hom.app U s) = Z.obj.map i.op ((1 : ℤ) • g.hom.app U s)
      simp only [one_zsmul]
      rw [← NatTrans.naturality_apply f.hom i.op s,
          ← NatTrans.naturality_apply g.hom i.op s]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg (fun w => w.hom) hcomm) (op V)) y
    have h1 := ConcreteCategory.congr_hom hzeq (1 : ℤ)
    simpa [zf, zg] using h1
  have hpres : PreservesColimitsOfSize.{0, 0} (inverseImage h) :=
    (adj h).leftAdjoint_preservesColimits
  have hEpi : Epi ((inverseImage h).map p) := (inverseImage h).map_epi p
  have hc : IsColimit (Cofan.mk ((inverseImage h).obj Q)
      (fun k => (inverseImage h).map (inQ k))) :=
    isColimitCofanMkObjOfIsColimit (inverseImage h) K _ hcQ
  apply torsionEpi ((inverseImage h).map p)
  refine sheafSum (fun k => (inverseImage h).obj (K k)) _ _ hc ?_
  intro k
  have h1 := congrArg (inverseImage h).map (hK k)
  rw [(inverseImage h).map_nsmul, (inverseImage h).map_id, (inverseImage h).map_zero] at h1
  exact h1

end
end OMA.H4Part2


namespace OMA.H4Part3
open CategoryTheory Limits ZeroObject

noncomputable section

universe u v

lemma preservesLimit_of_jointlyReflectIsomorphisms
    {C D : Type*} [Category* C] [Category* D]
    {ι : Type*} {E : ι → Type*} [∀ i, Category* (E i)]
    {J : Type*} [Category* J] (K : J ⥤ C)
    (G : C ⥤ D) (F : ∀ i, D ⥤ E i)
    (hF : JointlyReflectIsomorphisms F)
    [HasLimit (K ⋙ G)]
    [∀ i, PreservesLimit (K ⋙ G) (F i)]
    [∀ i, PreservesLimit K (G ⋙ F i)] :
    PreservesLimit K G where
  preserves {c} hc := by
    let c' := limit.cone (K ⋙ G)
    let hc' := limit.isLimit (K ⋙ G)
    let φ : G.obj c.pt ⟶ c'.pt := hc'.lift (G.mapCone c)
    have hφ : ∀ i, IsIso ((F i).map φ) := by
      intro i
      let h1 : IsLimit ((F i).mapCone c') := isLimitOfPreserves (F i) hc'
      let h2 : IsLimit ((G ⋙ F i).mapCone c) := isLimitOfPreserves (G ⋙ F i) hc
      refine ⟨h2.lift ((F i).mapCone c'), ?_, ?_⟩
      · apply h2.hom_ext
        intro j
        rw [Category.assoc, h2.fac]
        dsimp [φ]
        rw [← Functor.map_comp, hc'.fac]
        simp
      · apply h1.hom_ext
        intro j
        dsimp only [Functor.mapCone_π_app]
        rw [Category.assoc, ← Functor.map_comp]
        dsimp only [φ]
        rw [hc'.fac]
        have := h2.fac ((F i).mapCone c') j
        simpa using this
    have : IsIso φ := hF.isIso φ
    refine ⟨IsLimit.ofIsoLimit hc' (Cone.ext (c := c') (c' := G.mapCone c) (asIso φ).symm (fun j => ?_))⟩
    dsimp [c', φ]
    symm
    rw [IsIso.inv_comp_eq]
    exact (hc'.fac (G.mapCone c) j).symm

variable {C : Type u} [Category.{v} C] [Abelian C]

-- Disk complex D^n(G)
def diskX (G : C) (n k : ℤ) : C := if k = n ∨ k = n + 1 then G else 0

lemma diskX_self (G : C) (n : ℤ) : diskX G n n = G := by
  dsimp [diskX]
  rw [if_pos (Or.inl rfl)]

lemma diskX_succ (G : C) (n : ℤ) : diskX G n (n + 1) = G := by
  dsimp [diskX]
  rw [if_pos (Or.inr rfl)]

def diskD (G : C) (n i j : ℤ) : diskX G n i ⟶ diskX G n j :=
  if h : i = n ∧ j = n + 1 then
    (eqToHom (show diskX G n i = G by rw [h.1]; exact diskX_self G n) : diskX G n i ⟶ G) ≫
      (eqToHom (show G = diskX G n j by rw [h.2]; exact (diskX_succ G n).symm) : G ⟶ diskX G n j)
  else 0

def disk (G : C) (n : ℤ) : CochainComplex C ℤ where
  X k := diskX G n k
  d i j := diskD G n i j
  shape i j hij := by
    change ¬ (i + 1 = j) at hij
    dsimp [diskD]
    rw [dif_neg]
    rintro ⟨rfl, rfl⟩
    exact hij rfl
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij
    change j + 1 = k at hjk
    dsimp [diskD]
    by_cases h1 : i = n ∧ j = n + 1
    · rw [dif_pos h1, dif_neg]
      · simp
      · rintro ⟨hj, _⟩
        have : n + 1 = n := h1.2.symm.trans hj
        omega
    · rw [dif_neg h1, zero_comp]

def diskHomF {G : C} {n : ℤ} {K : CochainComplex C ℤ} (α : G ⟶ K.X n) (k : ℤ) :
    diskX G n k ⟶ K.X k :=
  if h1 : k = n then
    (eqToHom (show diskX G n k = G by rw [h1]; exact diskX_self G n) : diskX G n k ⟶ G) ≫
      α ≫ eqToHom (by rw [h1])
  else if h2 : k = n + 1 then
    (eqToHom (show diskX G n k = G by rw [h2]; exact diskX_succ G n) : diskX G n k ⟶ G) ≫
      α ≫ K.d n (n + 1) ≫ eqToHom (by rw [h2])
  else 0

def diskHom {G : C} {n : ℤ} {K : CochainComplex C ℤ} (α : G ⟶ K.X n) :
    disk G n ⟶ K where
  f k := diskHomF α k
  comm' i j hij := by
    change i + 1 = j at hij
    change diskHomF α i ≫ K.d i j = diskD G n i j ≫ diskHomF α j
    by_cases h1 : i = n ∧ j = n + 1
    · rcases h1 with ⟨rfl, rfl⟩
      have hne : i + 1 ≠ i := by omega
      dsimp [diskHomF, diskD]
      rw [dif_pos rfl, dif_pos ⟨rfl, rfl⟩, dif_neg hne, dif_pos rfl]
      simp only [eqToHom_refl, Category.comp_id, Category.assoc, eqToHom_trans_assoc, Category.id_comp]
    · have hd : diskD G n i j = 0 := dif_neg h1
      rw [hd, zero_comp]
      dsimp [diskHomF]
      by_cases hi : i = n
      · exact False.elim (h1 ⟨hi, by omega⟩)
      · rw [dif_neg hi]
        by_cases hi2 : i = n + 1
        · subst hi2
          subst hij
          rw [dif_pos rfl]
          simp
        · rw [dif_neg hi2, zero_comp]

lemma diskHom_f_self {G : C} {n : ℤ} {K : CochainComplex C ℤ} (α : G ⟶ K.X n) :
    (eqToHom (diskX_self G n).symm : G ⟶ diskX G n n) ≫ diskHomF α n = α := by
  dsimp [diskHomF]
  rw [dif_pos rfl]
  simp only [Category.comp_id, ← Category.assoc]
  rw [eqToHom_trans, eqToHom_refl, Category.id_comp]

lemma jointlyReflectIsomorphisms_eval :
    JointlyReflectIsomorphisms (fun (n : ℤ) => HomologicalComplex.eval C (ComplexShape.up ℤ) n) where
  isIso {K L} f hf := by
    have : ∀ n, IsIso (f.f n) := fun n => hf n
    exact HomologicalComplex.Hom.isIso_of_components f

-- Part 3A: IsGrothendieckAbelian.{0} (CochainComplex C ℤ)
section GrothendieckComplex

variable [IsGrothendieckAbelian.{0} C]

instance locallySmall_cochainComplex : LocallySmall.{0} (CochainComplex C ℤ) where
  hom_small K L := by
    have hinj : Function.Injective (fun (f : K ⟶ L) (n : ℤ) => equivShrink.{0} (K.X n ⟶ L.X n) (f.f n)) := by
      intro f g hfg
      ext n
      exact (equivShrink.{0} (K.X n ⟶ L.X n)).injective (congrFun hfg n)
    exact small_of_injective hinj

lemma hasExactColimitsOfShape_cochainComplex (J : Type 0) [SmallCategory J]
    [HasExactColimitsOfShape J C] :
    HasExactColimitsOfShape J (CochainComplex C ℤ) := by
  constructor
  constructor
  intro K _ _
  constructor
  intro D
  have hcons := jointlyReflectIsomorphisms_eval (C := C)
  have hpres : ∀ n : ℤ, PreservesLimit D
      ((colim : (J ⥤ CochainComplex C ℤ) ⥤ CochainComplex C ℤ) ⋙
        HomologicalComplex.eval C (ComplexShape.up ℤ) n) := by
    intro n
    let ev := HomologicalComplex.eval C (ComplexShape.up ℤ) n
    let e : (colim : (J ⥤ CochainComplex C ℤ) ⥤ CochainComplex C ℤ) ⋙ ev ≅
        ((Functor.whiskeringRight J (CochainComplex C ℤ) C).obj ev) ⋙ (colim : (J ⥤ C) ⥤ C) :=
      NatIso.ofComponents (fun F => preservesColimitIso ev F) (by
        intro F₁ F₂ φ
        have hc := isColimitOfPreserves ev (colimit.isColimit F₁)
        apply hc.hom_ext
        intro j
        dsimp [ev]
        rw [← Functor.map_comp_assoc, ι_colimMap, Functor.map_comp, Category.assoc]
        have h1 : ev.map (colimit.ι F₂ j) ≫ (preservesColimitIso ev F₂).hom =
            colimit.ι (F₂ ⋙ ev) j :=
          IsColimit.comp_coconePointUniqueUpToIso_hom (isColimitOfPreserves ev (colimit.isColimit F₂))
            (colimit.isColimit (F₂ ⋙ ev)) j
        have h2 : ev.map (colimit.ι F₁ j) ≫ (preservesColimitIso ev F₁).hom =
            colimit.ι (F₁ ⋙ ev) j :=
          IsColimit.comp_coconePointUniqueUpToIso_hom (isColimitOfPreserves ev (colimit.isColimit F₁))
            (colimit.isColimit (F₁ ⋙ ev)) j
        dsimp [ev] at h1 h2
        rw [h1, ← Category.assoc, h2, ι_colimMap]
        rfl)
    have : PreservesLimit D
        (((Functor.whiskeringRight J (CochainComplex C ℤ) C).obj ev) ⋙ (colim : (J ⥤ C) ⥤ C)) :=
      inferInstance
    exact preservesLimit_of_natIso D e.symm
  exact preservesLimit_of_jointlyReflectIsomorphisms D colim _ hcons

instance ab5_cochainComplex : AB5OfSize.{0, 0} (CochainComplex C ℤ) where
  ofShape J _ _ := hasExactColimitsOfShape_cochainComplex J

instance hasSeparator_cochainComplex : HasSeparator (CochainComplex C ℤ) := by
  let G := separator C
  have hG : IsSeparator G := isSeparator_separator C
  refine ⟨∐ (fun n : ℤ => disk G n), ?_⟩
  rw [isSeparator_def]
  intro K L f g hfg
  ext n
  rw [isSeparator_def] at hG
  apply hG
  intro α
  let u : (∐ fun m : ℤ => disk G m) ⟶ K :=
    Sigma.desc (fun m => if hm : m = n then eqToHom (by subst hm; rfl) ≫ diskHom α else 0)
  have hu := hfg u
  have h2 : Sigma.ι (fun m : ℤ => disk G m) n ≫ u = diskHom α := by
    simp [u]
  have hfg' : diskHom α ≫ f = diskHom α ≫ g := by
    rw [← h2, Category.assoc, Category.assoc, hu]
  have h1 : (eqToHom (diskX_self G n).symm : G ⟶ diskX G n n) ≫ diskHomF α n ≫ f.f n =
      (eqToHom (diskX_self G n).symm : G ⟶ diskX G n n) ≫ diskHomF α n ≫ g.f n :=
    congrArg (fun (φ : disk G n ⟶ L) => (eqToHom (diskX_self G n).symm : G ⟶ diskX G n n) ≫ φ.f n) hfg'
  rw [← Category.assoc, ← Category.assoc, diskHom_f_self] at h1
  exact h1

instance isGrothendieckAbelian_cochainComplex :
    IsGrothendieckAbelian.{0} (CochainComplex C ℤ) where
  locallySmall := inferInstance
  hasFilteredColimitsOfSize := ⟨fun _ _ _ => inferInstance⟩
  ab5OfSize := inferInstance
  hasSeparator := inferInstance

end GrothendieckComplex

-- Part 3B: Homology preserves exact colimits and W = mono ⊓ quasiIso
section ExactColimitsAndW

def W : MorphismProperty (CochainComplex C ℤ) :=
  MorphismProperty.monomorphisms (CochainComplex C ℤ) ⊓
    HomologicalComplex.quasiIso C (ComplexShape.up ℤ)

lemma W_iff {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    W f ↔ Mono f ∧ QuasiIso f := Iff.rfl

lemma mapHomologyIso_π {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]
    (S : ShortComplex D) (G : D ⥤ E) [G.Additive] [G.PreservesHomology] :
    (S.map G).homologyπ ≫ (S.mapHomologyIso G).hom =
      (S.mapCyclesIso G).hom ≫ G.map S.homologyπ := by
  let hl := S.homologyData.left
  have h1 := ShortComplex.LeftHomologyData.mapHomologyIso_eq hl G
  have h2 := ShortComplex.LeftHomologyData.mapCyclesIso_eq hl G
  have hπ1 : (S.map G).homologyπ ≫ (hl.map G).homologyIso.hom = (hl.map G).cyclesIso.hom ≫ (hl.map G).π := by
    rw [ShortComplex.LeftHomologyData.homologyIso, Iso.trans_hom, Iso.symm_hom,
      ShortComplex.homologyπ, Category.assoc, Iso.hom_inv_id_assoc]
    exact ShortComplex.LeftHomologyData.leftHomologyπ_comp_leftHomologyIso_hom (hl.map G)
  have hπ2 : S.homologyπ ≫ hl.homologyIso.hom = hl.cyclesIso.hom ≫ hl.π := by
    rw [ShortComplex.LeftHomologyData.homologyIso, Iso.trans_hom, Iso.symm_hom,
      ShortComplex.homologyπ, Category.assoc, Iso.hom_inv_id_assoc]
    exact ShortComplex.LeftHomologyData.leftHomologyπ_comp_leftHomologyIso_hom hl
  have h1' : (S.mapHomologyIso G).hom = (hl.map G).homologyIso.hom ≫ G.map hl.homologyIso.inv :=
    congrArg Iso.hom h1
  have h2' : (S.mapCyclesIso G).hom = (hl.map G).cyclesIso.hom ≫ G.map hl.cyclesIso.inv :=
    congrArg Iso.hom h2
  have hstep1 : (S.map G).homologyπ ≫ (S.mapHomologyIso G).hom =
      ((S.map G).homologyπ ≫ (hl.map G).homologyIso.hom) ≫ G.map hl.homologyIso.inv := by
    rw [h1']
    exact (Category.assoc _ _ _).symm
  have hstep2 : ((hl.map G).cyclesIso.hom ≫ (hl.map G).π) ≫ G.map hl.homologyIso.inv =
      (hl.map G).cyclesIso.hom ≫ G.map (hl.π ≫ hl.homologyIso.inv) := by
    exact (Category.assoc _ _ _).trans (congrArg ((hl.map G).cyclesIso.hom ≫ ·) (G.map_comp _ _).symm)
  have hmid : hl.π ≫ hl.homologyIso.inv = hl.cyclesIso.inv ≫ S.homologyπ := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact hπ2.symm
  have hstep3 : (hl.map G).cyclesIso.hom ≫ G.map (hl.cyclesIso.inv ≫ S.homologyπ) =
      (S.mapCyclesIso G).hom ≫ G.map S.homologyπ := by
    rw [G.map_comp, h2']
    exact (Category.assoc _ _ _).symm
  exact hstep1.trans ((congrArg (· ≫ G.map hl.homologyIso.inv) hπ1).trans
    (hstep2.trans ((congrArg ((hl.map G).cyclesIso.hom ≫ G.map ·) hmid).trans hstep3)))

lemma mapHomologyIso_π_assoc {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]
    (S : ShortComplex D) (G : D ⥤ E) [G.Additive] [G.PreservesHomology]
    {Z : E} (f : G.obj S.homology ⟶ Z) :
    (S.map G).homologyπ ≫ (S.mapHomologyIso G).hom ≫ f =
      (S.mapCyclesIso G).hom ≫ G.map S.homologyπ ≫ f := by
  rw [← Category.assoc, mapHomologyIso_π, Category.assoc]

lemma quasiIso_of_mono_of_acyclic_cokernel {K L : CochainComplex C ℤ}
    (f : K ⟶ L) [Mono f] (hc : (cokernel f).Acyclic) : QuasiIso f := by
  let S : ShortComplex (CochainComplex C ℤ) := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk (S.exact_of_g_is_cokernel (cokernelIsCokernel f))
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h1 : Mono (HomologicalComplex.homologyMap S.f i) := by
    have hex := hS.homology_exact₁ (i - 1) i (by simp)
    have hz : IsZero (S.X₃.homology (i - 1)) := by
      rw [← HomologicalComplex.exactAt_iff_isZero_homology]
      exact hc (i - 1)
    exact hex.mono_g (hz.eq_of_src _ _)
  have h2 : Epi (HomologicalComplex.homologyMap S.f i) := by
    have hex := hS.homology_exact₂ i
    have hz : IsZero (S.X₃.homology i) := by
      rw [← HomologicalComplex.exactAt_iff_isZero_homology]
      exact hc i
    exact hex.epi_f (hz.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi (HomologicalComplex.homologyMap f i)

lemma acyclic_cokernel_of_mono_of_quasiIso {K L : CochainComplex C ℤ}
    (f : K ⟶ L) [Mono f] [QuasiIso f] : (cokernel f).Acyclic := by
  let S : ShortComplex (CochainComplex C ℤ) := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk (S.exact_of_g_is_cokernel (cokernelIsCokernel f))
  exact hS.acyclic_X₃ inferInstance

instance W_isStableUnderCobaseChange : (W (C := C)).IsStableUnderCobaseChange where
  of_isPushout {A B X Y} f g u v sq hf := by
    have hmono : Mono f := hf.1
    have hqi : QuasiIso f := hf.2
    have hu_mono : Mono u := (MorphismProperty.monomorphisms _).of_isPushout sq hmono
    refine ⟨hu_mono, ?_⟩
    have hc : (cokernel f).Acyclic := acyclic_cokernel_of_mono_of_quasiIso f
    let e : cokernel f ≅ cokernel u :=
      { hom := cokernel.desc f (v ≫ cokernel.π u) (by
          rw [← Category.assoc, ← sq.w, Category.assoc, cokernel.condition, comp_zero])
        inv := cokernel.desc u (sq.desc (0 : X ⟶ cokernel f) (cokernel.π f) (by simp)) (by
          rw [sq.inl_desc])
        hom_inv_id := by
          apply coequalizer.hom_ext
          simp
        inv_hom_id := by
          apply coequalizer.hom_ext
          dsimp
          rw [cokernel.π_desc_assoc]
          apply sq.hom_ext
          · simp
          · simp }
    have hcu : (cokernel u).Acyclic := fun i => by
      rw [HomologicalComplex.exactAt_iff_isZero_homology]
      exact ((HomologicalComplex.exactAt_iff_isZero_homology _ i).1 (hc i)).of_iso
        (HomologicalComplex.homologyMapIso e i).symm
    exact quasiIso_of_mono_of_acyclic_cokernel u hcu

instance W_isStableUnderRetracts : (W (C := C)).IsStableUnderRetracts where
  of_retract r hf := ⟨MorphismProperty.of_retract r hf.1, MorphismProperty.of_retract r hf.2⟩

-- Cone of 𝟙 E for K-injectivity
abbrev coneIdX (E : CochainComplex C ℤ) (n : ℤ) : C := E.X n ⊞ E.X (n + 1)

def coneIdD (E : CochainComplex C ℤ) (i j : ℤ) : coneIdX E i ⟶ coneIdX E j :=
  if h : i + 1 = j then
    biprod.desc
      (E.d i j ≫ biprod.inl)
      (eqToHom (by subst h; rfl) ≫ biprod.inl -
        eqToHom (by subst h; rfl) ≫ E.d j (j + 1) ≫ biprod.inr)
  else 0

lemma coneIdD_succ (E : CochainComplex C ℤ) (i : ℤ) :
    coneIdD E i (i + 1) =
      biprod.desc (E.d i (i + 1) ≫ biprod.inl)
        (biprod.inl - E.d (i + 1) (i + 1 + 1) ≫ biprod.inr) := by
  dsimp [coneIdD]
  rw [if_pos rfl]
  simp

def coneId (E : CochainComplex C ℤ) : CochainComplex C ℤ where
  X n := coneIdX E n
  d i j := coneIdD E i j
  shape i j hij := by
    change ¬ (i + 1 = j) at hij
    dsimp [coneIdD]
    rw [dif_neg hij]
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij
    change j + 1 = k at hjk
    subst hij hjk
    rw [coneIdD_succ, coneIdD_succ]
    apply biprod.hom_ext'
    · simp [E.d_comp_d_assoc]
    · simp [E.d_comp_d_assoc]

def coneInl (E : CochainComplex C ℤ) : E ⟶ coneId E where
  f n := biprod.inl
  comm' i j hij := by
    change i + 1 = j at hij
    subst hij
    change biprod.inl ≫ coneIdD E i (i + 1) = E.d i (i + 1) ≫ biprod.inl
    rw [coneIdD_succ]
    simp

instance mono_coneInl (E : CochainComplex C ℤ) : Mono (coneInl E) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  exact inferInstanceAs (Mono (biprod.inl : E.X n ⟶ E.X n ⊞ E.X (n + 1)))

def coneContractHom (E : CochainComplex C ℤ) (i j : ℤ) : coneIdX E i ⟶ coneIdX E j :=
  if h : j + 1 = i then
    biprod.fst ≫ eqToHom (by subst h; rfl) ≫ biprod.inr
  else 0

lemma coneContractHom_succ (E : CochainComplex C ℤ) (j : ℤ) :
    coneContractHom E (j + 1) j = biprod.fst ≫ biprod.inr := by
  dsimp [coneContractHom]
  rw [if_pos rfl]
  simp

def coneContract (E : CochainComplex C ℤ) : Homotopy (𝟙 (coneId E)) 0 where
  hom i j := coneContractHom E i j
  zero i j hij := by
    change ¬ (j + 1 = i) at hij
    dsimp [coneContractHom]
    rw [dif_neg hij]
    rfl
  comm i := by
    let h : ∀ a b : ℤ, (coneId E).X a ⟶ (coneId E).X b := fun a b => coneContractHom E a b
    have h1 : dNext i h = (coneId E).d i (i + 1) ≫ h (i + 1) i :=
      dNext_eq h (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl)
    have h2 : prevD i h = h i (i - 1) ≫ (coneId E).d (i - 1) i :=
      prevD_eq h
        (show (ComplexShape.up ℤ).Rel (i - 1) i from by change (i - 1) + 1 = i; omega)
    change 𝟙 ((coneId E).X i) = (dNext i h + prevD i h) + 0
    rw [h1, h2]
    change 𝟙 (coneIdX E i) =
      (coneIdD E i (i + 1) ≫ coneContractHom E (i + 1) i +
       coneContractHom E i (i - 1) ≫ coneIdD E (i - 1) i) + 0
    have hsub : (i - 1) + 1 = i := by omega
    rw [add_zero, coneIdD_succ, coneContractHom_succ]
    generalize hj : i - 1 = j at hsub ⊢
    subst hsub
    rw [coneContractHom_succ, coneIdD_succ]
    apply biprod.hom_ext'
    · simp
    · simp

lemma acyclic_coneId (E : CochainComplex C ℤ) : (coneId E).Acyclic := by
  intro i
  rw [HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  have h := (coneContract E).homologyMap_eq i
  simpa using h

lemma W_coneInl {E : CochainComplex C ℤ} (hE : E.Acyclic) : W (coneInl E) := by
  refine ⟨inferInstance, ?_⟩
  rw [HomologicalComplex.mem_quasiIso_iff, quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h1 : IsZero (E.homology i) := (HomologicalComplex.exactAt_iff_isZero_homology E i).1 (hE i)
  have h2 : IsZero ((coneId E).homology i) :=
    (HomologicalComplex.exactAt_iff_isZero_homology (coneId E) i).1 (acyclic_coneId E i)
  exact ⟨0, h1.eq_of_src _ _, h2.eq_of_src _ _⟩

lemma isKInjective_of_rlp_W {J : CochainComplex C ℤ}
    (hJ : (W (C := C)).rlp (0 : J ⟶ 0)) : J.IsKInjective where
  nonempty_homotopy_zero {E} f hE := by
    have : HasLiftingProperty (coneInl E) (0 : J ⟶ 0) := hJ (coneInl E) (W_coneInl hE)
    have sq : CommSq f (coneInl E) (0 : J ⟶ 0) 0 := ⟨by simp⟩
    let g : coneId E ⟶ J := sq.lift
    have hg : coneInl E ≫ g = f := sq.fac_left
    have h1 : Homotopy (coneInl E ≫ 𝟙 (coneId E) ≫ g) (coneInl E ≫ 0 ≫ g) :=
      ((coneContract E).compRight g).compLeft (coneInl E)
    have h0 : f = coneInl E ≫ 𝟙 (coneId E) ≫ g := by rw [Category.id_comp, hg]
    have h2 : coneInl E ≫ (0 : coneId E ⟶ coneId E) ≫ g = 0 := by simp
    exact ⟨(Homotopy.ofEq h0).trans (h1.trans (Homotopy.ofEq h2))⟩

variable [IsGrothendieckAbelian.{0} C]

instance preservesHomology_colim (J : Type 0) [SmallCategory J]
    [HasExactColimitsOfShape J C] :
    (colim : (J ⥤ C) ⥤ C).PreservesHomology := by
  have : PreservesFiniteLimits (colim : (J ⥤ C) ⥤ C) := inferInstance
  have : PreservesFiniteColimits (colim : (J ⥤ C) ⥤ C) := inferInstance
  infer_instance

abbrev diagramShortComplex {J : Type 0} [SmallCategory J]
    (F : J ⥤ CochainComplex C ℤ) (n : ℤ) : ShortComplex (J ⥤ C) where
  X₁ := F ⋙ HomologicalComplex.eval C (ComplexShape.up ℤ) (n - 1)
  X₂ := F ⋙ HomologicalComplex.eval C (ComplexShape.up ℤ) n
  X₃ := F ⋙ HomologicalComplex.eval C (ComplexShape.up ℤ) (n + 1)
  f := { app := fun j => (F.obj j).d (n - 1) n
         naturality := fun _ _ φ => (F.map φ).comm (n - 1) n }
  g := { app := fun j => (F.obj j).d n (n + 1)
         naturality := fun _ _ φ => (F.map φ).comm n (n + 1) }
  zero := by ext j; exact (F.obj j).d_comp_d (n - 1) n (n + 1)

def diagramShortComplexHomologyIso {J : Type 0} [SmallCategory J]
    (F : J ⥤ CochainComplex C ℤ) (n : ℤ) :
    (diagramShortComplex F n).homology ≅
      F ⋙ HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n :=
  NatIso.ofComponents (fun j =>
    ((diagramShortComplex F n).mapHomologyIso ((evaluation J C).obj j)).symm ≪≫
      ((HomologicalComplex.homologyFunctorIso' C (ComplexShape.up ℤ) (n - 1) n (n + 1)
        (by simp) (by simp)).app (F.obj j)).symm) (by
    intro j₁ j₂ φ
    let S := diagramShortComplex F n
    let ev₁ := (evaluation J C).obj j₁
    let ev₂ := (evaluation J C).obj j₂
    let msc : S.map ev₁ ⟶ S.map ev₂ :=
      (HomologicalComplex.shortComplexFunctor' C (ComplexShape.up ℤ) (n - 1) n (n + 1)).map (F.map φ)
    let isoSc := HomologicalComplex.homologyFunctorIso' C (ComplexShape.up ℤ) (n - 1) n (n + 1)
      (by simp) (by simp)
    have hcyc : (S.mapCyclesIso ev₁).hom ≫ S.cycles.map φ =
        ShortComplex.cyclesMap msc ≫ (S.mapCyclesIso ev₂).hom := by
      rw [← cancel_mono (S.iCycles.app j₂), Category.assoc, Category.assoc]
      have hnat : S.cycles.map φ ≫ S.iCycles.app j₂ = S.iCycles.app j₁ ≫ S.X₂.map φ :=
        S.iCycles.naturality φ
      have h1 : (S.mapCyclesIso ev₁).hom ≫ S.iCycles.app j₁ = (S.map ev₁).iCycles :=
        ShortComplex.mapCyclesIso_hom_iCycles S ev₁
      have h2 : (S.mapCyclesIso ev₂).hom ≫ S.iCycles.app j₂ = (S.map ev₂).iCycles :=
        ShortComplex.mapCyclesIso_hom_iCycles S ev₂
      rw [hnat, ← Category.assoc, h1, h2]
      exact (ShortComplex.cyclesMap_i msc).symm
    have hhom : (S.mapHomologyIso ev₁).hom ≫ S.homology.map φ =
        ShortComplex.homologyMap msc ≫ (S.mapHomologyIso ev₂).hom := by
      rw [← cancel_epi (S.map ev₁).homologyπ]
      rw [mapHomologyIso_π_assoc S ev₁]
      have hnat : S.homologyπ.app j₁ ≫ S.homology.map φ = S.cycles.map φ ≫ S.homologyπ.app j₂ :=
        (S.homologyπ.naturality φ).symm
      change (S.mapCyclesIso ev₁).hom ≫ S.homologyπ.app j₁ ≫ S.homology.map φ = _
      rw [hnat, ← Category.assoc, hcyc, Category.assoc]
      have hπ2 : (S.map ev₂).homologyπ ≫ (S.mapHomologyIso ev₂).hom =
          (S.mapCyclesIso ev₂).hom ≫ S.homologyπ.app j₂ := mapHomologyIso_π S ev₂
      rw [← hπ2, ShortComplex.homologyπ_naturality_assoc msc]
    apply (cancel_epi (S.mapHomologyIso ev₁).hom).1
    let i₁ : (S.map ev₁).homology ⟶ (F.obj j₁).homology n := (isoSc.app (F.obj j₁)).inv
    let i₂ : (S.map ev₂).homology ⟶ (F.obj j₂).homology n := (isoSc.app (F.obj j₂)).inv
    have hL : (S.mapHomologyIso ev₁).hom ≫ S.homology.map φ ≫ (S.mapHomologyIso ev₂).inv ≫ i₂ =
        ShortComplex.homologyMap msc ≫ i₂ := by
      rw [← Category.assoc, hhom, Category.assoc, Iso.hom_inv_id_assoc]
    have hR : (S.mapHomologyIso ev₁).hom ≫ ((S.mapHomologyIso ev₁).inv ≫ i₁) ≫
        HomologicalComplex.homologyMap (F.map φ) n =
        i₁ ≫ HomologicalComplex.homologyMap (F.map φ) n := by
      rw [← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    have hnat : ShortComplex.homologyMap msc ≫ i₂ =
        i₁ ≫ HomologicalComplex.homologyMap (F.map φ) n := isoSc.inv.naturality (F.map φ)
    exact hL.trans (hnat.trans hR.symm))

lemma preservesColimit_homologyFunctor {J : Type 0} [SmallCategory J]
    [HasExactColimitsOfShape J C] (F : J ⥤ CochainComplex C ℤ) (n : ℤ) :
    PreservesColimit F (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n) := by
  have : (colim : (J ⥤ C) ⥤ C).PreservesHomology := preservesHomology_colim J
  let S := diagramShortComplex F n
  let H := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n
  let eH : S.homology ≅ F ⋙ H := diagramShortComplexHomologyIso F n
  let isoScNat := HomologicalComplex.homologyFunctorIso' C (ComplexShape.up ℤ) (n - 1) n (n + 1)
    (by simp) (by simp)
  refine ⟨fun {c} hc => ?_⟩
  let isoX (k : ℤ) : colimit (F ⋙ HomologicalComplex.eval C (ComplexShape.up ℤ) k) ≅ c.pt.X k :=
    (colimit.isColimit _).coconePointUniqueUpToIso
      (isColimitOfPreserves (HomologicalComplex.eval C (ComplexShape.up ℤ) k) hc)
  have hisoX (k : ℤ) (j : J) :
      colimit.ι (F ⋙ HomologicalComplex.eval C (ComplexShape.up ℤ) k) j ≫ (isoX k).hom =
        (c.ι.app j).f k :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _)
      (isColimitOfPreserves (HomologicalComplex.eval C (ComplexShape.up ℤ) k) hc) j
  let isoSc : S.map colim ≅ c.pt.sc' (n - 1) n (n + 1) :=
    ShortComplex.isoMk (isoX (n - 1)) (isoX n) (isoX (n + 1))
      (by
        apply colimit.hom_ext
        intro j
        have hA : colimit.ι S.X₁ j ≫ (isoX (n - 1)).hom = (c.ι.app j).f (n - 1) := hisoX (n - 1) j
        have hB : colimit.ι S.X₂ j ≫ (isoX n).hom = (c.ι.app j).f n := hisoX n j
        change colimit.ι S.X₁ j ≫ (isoX (n - 1)).hom ≫ c.pt.d (n - 1) n =
          colimit.ι S.X₁ j ≫ colimMap S.f ≫ (isoX n).hom
        rw [← Category.assoc, hA, ← Category.assoc, ι_colimMap, Category.assoc, hB]
        exact (c.ι.app j).comm (n - 1) n)
      (by
        apply colimit.hom_ext
        intro j
        have hA : colimit.ι S.X₂ j ≫ (isoX n).hom = (c.ι.app j).f n := hisoX n j
        have hB : colimit.ι S.X₃ j ≫ (isoX (n + 1)).hom = (c.ι.app j).f (n + 1) := hisoX (n + 1) j
        change colimit.ι S.X₂ j ≫ (isoX n).hom ≫ c.pt.d n (n + 1) =
          colimit.ι S.X₂ j ≫ colimMap S.g ≫ (isoX (n + 1)).hom
        rw [← Category.assoc, hA, ← Category.assoc, ι_colimMap, Category.assoc, hB]
        exact (c.ι.app j).comm n (n + 1))
  let ptIso : colimit (F ⋙ H) ≅ c.pt.homology n :=
    HasColimit.isoOfNatIso eH.symm ≪≫
      (S.mapHomologyIso colim).symm ≪≫
      ShortComplex.homologyMapIso isoSc ≪≫
      (isoScNat.app c.pt).symm
  refine ⟨IsColimit.ofIsoColimit (colimit.isColimit (F ⋙ H)) (Cocone.ext ptIso (fun j => ?_))⟩
  let ev := (evaluation J C).obj j
  let msc : S.map ev ⟶ c.pt.sc' (n - 1) n (n + 1) :=
    (HomologicalComplex.shortComplexFunctor' C (ComplexShape.up ℤ) (n - 1) n (n + 1)).map (c.ι.app j)
  have hcyc : (S.mapCyclesIso ev).hom ≫ colimit.ι S.cycles j ≫ (S.mapCyclesIso colim).inv ≫
      ShortComplex.cyclesMap isoSc.hom = ShortComplex.cyclesMap msc := by
    rw [← cancel_mono (c.pt.sc' (n - 1) n (n + 1)).iCycles]
    simp only [Category.assoc, ShortComplex.cyclesMap_i]
    have h1 : (S.mapCyclesIso colim).inv ≫ (S.map colim).iCycles = colim.map S.iCycles := by
      apply (cancel_epi (S.mapCyclesIso colim).hom).1
      rw [Iso.hom_inv_id_assoc]
      exact (ShortComplex.mapCyclesIso_hom_iCycles S colim).symm
    let cj : S.X₂.obj j ⟶ c.pt.X n := (c.ι.app j).f n
    have hcj : colimit.ι S.X₂ j ≫ (isoX n).hom = cj := hisoX n j
    have h1' : (S.mapCyclesIso colim).inv ≫ (S.map colim).iCycles ≫ isoSc.hom.τ₂ =
        colimMap S.iCycles ≫ (isoX n).hom :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (isoX n).hom) h1)
    have hstep1 : colimit.ι S.cycles j ≫ (S.mapCyclesIso colim).inv ≫ (S.map colim).iCycles ≫ isoSc.hom.τ₂ =
        S.iCycles.app j ≫ cj := by
      rw [h1']
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (isoX n).hom) (ι_colimMap S.iCycles j)).trans
        ((Category.assoc _ _ _).trans (congrArg (S.iCycles.app j ≫ ·) hcj)))
    rw [hstep1]
    have h3 : (S.mapCyclesIso ev).hom ≫ S.iCycles.app j = (S.map ev).iCycles :=
      ShortComplex.mapCyclesIso_hom_iCycles S ev
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ cj) h3)
  have hhom : (S.mapHomologyIso ev).hom ≫ colimit.ι S.homology j ≫ (S.mapHomologyIso colim).inv ≫
      ShortComplex.homologyMap isoSc.hom = ShortComplex.homologyMap msc := by
    rw [← cancel_epi (S.map ev).homologyπ]
    rw [mapHomologyIso_π_assoc S ev]
    have h1 : (S.mapCyclesIso colim).hom ≫ colim.map S.homologyπ =
        (S.map colim).homologyπ ≫ (S.mapHomologyIso colim).hom := (mapHomologyIso_π S colim).symm
    have h2 : colim.map S.homologyπ ≫ (S.mapHomologyIso colim).inv =
        (S.mapCyclesIso colim).inv ≫ (S.map colim).homologyπ := by
      rw [← cancel_epi (S.mapCyclesIso colim).hom, ← Category.assoc, h1, Category.assoc,
        Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
    have h3 : S.homologyπ.app j ≫ colimit.ι S.homology j =
        colimit.ι S.cycles j ≫ colim.map S.homologyπ := (ι_colimMap S.homologyπ j).symm
    change (S.mapCyclesIso ev).hom ≫ S.homologyπ.app j ≫ colimit.ι S.homology j ≫ _ = _
    rw [← Category.assoc (S.homologyπ.app j), h3, Category.assoc,
      ← Category.assoc (colim.map S.homologyπ), h2, Category.assoc,
      ShortComplex.homologyπ_naturality isoSc.hom]
    simp only [← Category.assoc]
    have hcyc' : (((S.mapCyclesIso ev).hom ≫ colimit.ι S.cycles j) ≫ (S.mapCyclesIso colim).inv) ≫
        ShortComplex.cyclesMap isoSc.hom = ShortComplex.cyclesMap msc := by
      simpa only [Category.assoc] using hcyc
    rw [hcyc', ShortComplex.homologyπ_naturality msc]
  have hiota : colimit.ι (F ⋙ H) j ≫ (HasColimit.isoOfNatIso eH.symm).hom =
      eH.inv.app j ≫ colimit.ι S.homology j := HasColimit.isoOfNatIso_ι_hom eH.symm j
  let iJ : (F.obj j).homology n ⟶ (S.map ev).homology := (isoScNat.app (F.obj j)).hom
  let iC : (c.pt.sc' (n - 1) n (n + 1)).homology ⟶ c.pt.homology n := (isoScNat.app c.pt).inv
  have hL : colimit.ι (F ⋙ H) j ≫ ptIso.hom = iJ ≫ ShortComplex.homologyMap msc ≫ iC := by
    have h1 : colimit.ι (F ⋙ H) j ≫ ptIso.hom =
        (colimit.ι (F ⋙ H) j ≫ (HasColimit.isoOfNatIso eH.symm).hom) ≫
          (S.mapHomologyIso colim).inv ≫ ShortComplex.homologyMap isoSc.hom ≫ iC := by
      change colimit.ι (F ⋙ H) j ≫ (HasColimit.isoOfNatIso eH.symm).hom ≫
          (S.mapHomologyIso colim).inv ≫ ShortComplex.homologyMap isoSc.hom ≫ iC = _
      simp only [Category.assoc]
    have heHinv : eH.inv.app j = iJ ≫ (S.mapHomologyIso ev).hom := rfl
    have h2 : (colimit.ι (F ⋙ H) j ≫ (HasColimit.isoOfNatIso eH.symm).hom) ≫
        (S.mapHomologyIso colim).inv ≫ ShortComplex.homologyMap isoSc.hom ≫ iC =
        iJ ≫ ((S.mapHomologyIso ev).hom ≫ colimit.ι S.homology j ≫ (S.mapHomologyIso colim).inv ≫
            ShortComplex.homologyMap isoSc.hom) ≫ iC := by
      have ha0 : colimit.ι (F ⋙ H) j ≫ (HasColimit.isoOfNatIso eH.symm).hom =
          iJ ≫ (S.mapHomologyIso ev).hom ≫ colimit.ι S.homology j :=
        hiota.trans ((congrArg (· ≫ colimit.ι S.homology j) heHinv).trans (Category.assoc _ _ _))
      rw [ha0]
      exact (Category.assoc _ _ _).trans (congrArg (iJ ≫ ·) (by simp only [Category.assoc]))
    exact h1.trans (h2.trans (congrArg (iJ ≫ ·) (congrArg (· ≫ iC) hhom)))
  have hnat : ShortComplex.homologyMap msc ≫ iC =
      (isoScNat.app (F.obj j)).inv ≫ H.map (c.ι.app j) := isoScNat.inv.naturality (c.ι.app j)
  exact hL.trans ((congrArg (iJ ≫ ·) hnat).trans (Iso.hom_inv_id_assoc _ _))

-- Consequence 1: W is stable under 0-small coproducts
instance W_isStableUnderCoproducts : (W (C := C)).IsStableUnderCoproducts.{0} where
  isStableUnderCoproductsOfShape α :=
    { condition := fun X₁ X₂ c₁ c₂ h₁ h₂ τ hτ φ hcomm => by
        have hm : Mono φ :=
          MorphismProperty.IsStableUnderColimitsOfShape.condition X₁ X₂ c₁ c₂ h₁ h₂ τ
            (fun j => (hτ j).1) φ hcomm
        refine ⟨hm, ?_⟩
        rw [HomologicalComplex.mem_quasiIso_iff, quasiIso_iff]
        intro n
        rw [quasiIsoAt_iff_isIso_homologyMap]
        let H := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n
        have : PreservesColimitsOfShape (Discrete α) H :=
          ⟨fun {F} => preservesColimit_homologyFunctor F n⟩
        have hc₁ : IsColimit (H.mapCocone c₁) := isColimitOfPreserves H h₁
        have hc₂ : IsColimit (H.mapCocone c₂) := isColimitOfPreserves H h₂
        have hτiso : ∀ j, IsIso (H.map (τ.app j)) := fun j => by
          have : QuasiIso (τ.app j) := (hτ j).2
          exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap (τ.app j) n))
        let invMap : H.obj c₂.pt ⟶ H.obj c₁.pt :=
          hc₂.desc
            { pt := H.obj c₁.pt
              ι :=
                { app := fun j => @inv _ _ _ _ _ (hτiso j) ≫ H.map (c₁.ι.app j)
                  naturality := fun j₁ j₂ f => by
                    rcases j₁ with ⟨a⟩
                    rcases j₂ with ⟨b⟩
                    obtain rfl : a = b := Discrete.eq_of_hom f
                    simp } }
        change IsIso (H.map φ)
        refine ⟨invMap, ?_, ?_⟩
        · apply hc₁.hom_ext
          intro j
          have := hτiso j
          change H.map (c₁.ι.app j) ≫ H.map φ ≫ invMap = H.map (c₁.ι.app j) ≫ 𝟙 (H.obj c₁.pt)
          rw [← H.map_comp_assoc, hcomm j, H.map_comp_assoc]
          have hfac := hc₂.fac
            { pt := H.obj c₁.pt
              ι :=
                { app := fun j => @inv _ _ _ _ _ (hτiso j) ≫ H.map (c₁.ι.app j)
                  naturality := fun j₁ j₂ f => by
                    rcases j₁ with ⟨a⟩; rcases j₂ with ⟨b⟩
                    obtain rfl : a = b := Discrete.eq_of_hom f; simp } } j
          dsimp only [Functor.mapCocone_ι_app] at hfac
          change H.map (τ.app j) ≫ H.map (c₂.ι.app j) ≫ invMap = _
          rw [hfac, IsIso.hom_inv_id_assoc]
          exact (Category.comp_id _).symm
        · apply hc₂.hom_ext
          intro j
          have := hτiso j
          change H.map (c₂.ι.app j) ≫ invMap ≫ H.map φ = H.map (c₂.ι.app j) ≫ 𝟙 (H.obj c₂.pt)
          have hfac := hc₂.fac
            { pt := H.obj c₁.pt
              ι :=
                { app := fun j => @inv _ _ _ _ _ (hτiso j) ≫ H.map (c₁.ι.app j)
                  naturality := fun j₁ j₂ f => by
                    rcases j₁ with ⟨a⟩; rcases j₂ with ⟨b⟩
                    obtain rfl : a = b := Discrete.eq_of_hom f; simp } } j
          dsimp only [Functor.mapCocone_ι_app] at hfac
          rw [← Category.assoc, hfac, Category.assoc, ← H.map_comp, hcomm j, H.map_comp,
            IsIso.inv_hom_id_assoc]
          exact (Category.comp_id _).symm }

-- Consequence 2: Transfinite composition of isomorphisms is an isomorphism
omit [Abelian C] [IsGrothendieckAbelian.{0} C] in
lemma isIso_of_wellOrderContinuous_isIso
    {J : Type 0} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    (G : J ⥤ C) [G.IsWellOrderContinuous]
    (hsucc : ∀ j : J, ¬ IsMax j → IsIso (G.map (homOfLE (Order.le_succ j)))) :
    ∀ j : J, IsIso (G.map (homOfLE (bot_le : ⊥ ≤ j))) := by
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hbot : j = ⊥
    · subst hbot
      have : homOfLE (bot_le : (⊥ : J) ≤ ⊥) = 𝟙 ⊥ := rfl
      rw [this, G.map_id]
      infer_instance
    · by_cases hpred : ∃ k < j, Order.succ k = j
      · obtain ⟨k, hkj, rfl⟩ := hpred
        have hk_not_max : ¬ IsMax k := fun hm => not_le_of_gt hkj (hm (Order.le_succ k))
        have := ih k hkj
        have := hsucc k hk_not_max
        have heq : homOfLE (bot_le : ⊥ ≤ Order.succ k) =
            homOfLE (bot_le : ⊥ ≤ k) ≫ homOfLE (Order.le_succ k) := rfl
        rw [heq, G.map_comp]
        infer_instance
      · have hlim : Order.IsSuccLimit j := by
          refine ⟨fun hm => hbot (le_antisymm (hm bot_le) bot_le), fun k hcov => ?_⟩
          exact hpred ⟨k, hcov.lt, hcov.succ_eq⟩
        have hbot_lt : (⊥ : J) < j := lt_of_le_of_ne bot_le (Ne.symm hbot)
        have : Nonempty (Set.Iio j) := ⟨⟨⊥, hbot_lt⟩⟩
        have hc : IsColimit ((Set.principalSegIio j).cocone G) :=
          G.isColimitOfIsWellOrderContinuous j hlim
        have hinv : ∀ k : Set.Iio j, IsIso (G.map (homOfLE (bot_le : ⊥ ≤ k.1))) :=
          fun k => ih k.1 k.2
        let coc : Cocone ((Set.principalSegIio j).monotone.functor ⋙ G) :=
          { pt := G.obj ⊥
            ι :=
              { app := fun k => @inv _ _ _ _ _ (hinv k)
                naturality := fun k₁ k₂ f => by
                  have := hinv k₁
                  have := hinv k₂
                  dsimp
                  rw [Category.comp_id, IsIso.comp_inv_eq, IsIso.eq_inv_comp]
                  change G.map (homOfLE (bot_le : ⊥ ≤ k₁.1)) ≫ G.map (homOfLE (leOfHom f)) =
                    G.map (homOfLE (bot_le : ⊥ ≤ k₂.1))
                  rw [← G.map_comp]
                  rfl } }
        let invMap : G.obj j ⟶ G.obj ⊥ := hc.desc coc
        refine ⟨invMap, ?_, ?_⟩
        · have h1 := hc.fac coc ⟨⊥, hbot_lt⟩
          dsimp [invMap, coc] at h1 ⊢
          refine h1.trans ?_
          have := hinv ⟨⊥, hbot_lt⟩
          rw [IsIso.inv_eq_of_hom_inv_id]
          simp
        · apply hc.hom_ext
          intro k
          have := hinv k
          dsimp [invMap]
          change ((Set.principalSegIio j).cocone G).ι.app k ≫ hc.desc coc ≫ G.map (homOfLE (bot_le : ⊥ ≤ j)) =
            ((Set.principalSegIio j).cocone G).ι.app k ≫ 𝟙 (G.obj j)
          rw [hc.fac_assoc]
          change inv (G.map (homOfLE (bot_le : ⊥ ≤ k.1))) ≫ G.map (homOfLE (bot_le : ⊥ ≤ j)) =
            G.map (homOfLE k.2.le) ≫ 𝟙 (G.obj j)
          rw [Category.comp_id, IsIso.inv_comp_eq, ← G.map_comp]
          rfl

omit [Abelian C] [IsGrothendieckAbelian.{0} C] in
lemma isIso_colimit_ι_bot_of_isIso
    {J : Type 0} [LinearOrder J] [OrderBot J]
    (G : J ⥤ C) {c : Cocone G} (hc : IsColimit c)
    (hall : ∀ j : J, IsIso (G.map (homOfLE (bot_le : ⊥ ≤ j)))) :
    IsIso (c.ι.app ⊥) := by
  let coc : Cocone G :=
    { pt := G.obj ⊥
      ι :=
        { app := fun j => @inv _ _ _ _ _ (hall j)
          naturality := fun j₁ j₂ f => by
            have := hall j₁
            have := hall j₂
            dsimp
            rw [Category.comp_id, IsIso.comp_inv_eq, IsIso.eq_inv_comp, ← G.map_comp]
            rfl } }
  let invMap : c.pt ⟶ G.obj ⊥ := hc.desc coc
  refine ⟨invMap, ?_, ?_⟩
  · have h1 := hc.fac coc ⊥
    dsimp [invMap, coc] at h1 ⊢
    refine h1.trans ?_
    have := hall ⊥
    rw [IsIso.inv_eq_of_hom_inv_id]
    simp
  · apply hc.hom_ext
    intro j
    have := hall j
    dsimp [invMap]
    rw [hc.fac_assoc, Category.comp_id]
    dsimp [coc]
    rw [IsIso.inv_comp_eq]
    exact (c.w (homOfLE (bot_le : ⊥ ≤ j))).symm

instance W_isStableUnderTransfiniteComposition :
    (W (C := C)).IsStableUnderTransfiniteComposition.{0} where
  isStableUnderTransfiniteCompositionOfShape J _ _ _ _ := by
    constructor
    rintro X Y f ⟨h⟩
    refine ⟨?_, ?_⟩
    · exact MorphismProperty.IsStableUnderTransfiniteCompositionOfShape.le f
        ⟨{ toTransfiniteCompositionOfShape := h.toTransfiniteCompositionOfShape
           map_mem := fun j hj => (h.map_mem j hj).1 }⟩
    · rw [HomologicalComplex.mem_quasiIso_iff, quasiIso_iff]
      intro n
      rw [quasiIsoAt_iff_isIso_homologyMap]
      let H := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n
      have : (h.F ⋙ H).IsWellOrderContinuous := by
        constructor
        intro m hm
        have : Nonempty (Set.Iio m) := hm.nonempty_Iio.to_subtype
        have : IsFiltered (Set.Iio m) := inferInstance
        have : PreservesColimit ((Set.principalSegIio m).monotone.functor ⋙ h.F) H :=
          preservesColimit_homologyFunctor _ n
        exact ⟨isColimitOfPreserves H (h.F.isColimitOfIsWellOrderContinuous m hm)⟩
      have hall : ∀ j : J, IsIso ((h.F ⋙ H).map (homOfLE (bot_le : ⊥ ≤ j))) :=
        isIso_of_wellOrderContinuous_isIso (h.F ⋙ H) (fun j hj => by
          have : QuasiIso (h.F.map (homOfLE (Order.le_succ j))) := (h.map_mem j hj).2
          exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap _ n)))
      have : IsFiltered J := inferInstance
      have : PreservesColimit h.F H := preservesColimit_homologyFunctor h.F n
      have hcH : IsColimit (H.mapCocone (Cocone.mk Y h.incl)) :=
        isColimitOfPreserves H h.isColimit
      have hiso : IsIso (H.map (h.incl.app ⊥ : h.F.obj ⊥ ⟶ Y)) :=
        isIso_colimit_ι_bot_of_isIso (h.F ⋙ H) hcH hall
      change IsIso (H.map f)
      rw [← h.fac, H.map_comp]
      infer_instance

-- Helper for Part 3C: an ℕ-colimit where every succ map is 0 is zero
lemma isZero_colimit_of_succ_zero (F : ℕ ⥤ C)
    (hzero : ∀ k : ℕ, F.map (homOfLE (Nat.le_succ k)) = 0) :
    IsZero (colimit F) := by
  rw [IsZero.iff_id_eq_zero]
  apply colimit.hom_ext
  intro k
  rw [Category.comp_id, comp_zero]
  have hw := colimit.w F (homOfLE (Nat.le_succ k))
  rw [hzero k, zero_comp] at hw
  exact hw.symm

end ExactColimitsAndW

universe u' v'

section SmallObjectKInjective

variable {C : Type u'} [Category.{v'} C] [Abelian C] [IsGrothendieckAbelian.{0} C]

-- Helper 0: cokernel iso for equal subobjects (avoids dependent eqToHom)
def cokernelSubobjectIsoOfEq {A : Type*} [Category* A] [Abelian A]
    {X : A} {S₁ S₂ : Subobject X} (h : S₁ = S₂) :
    cokernel S₁.arrow ≅ cokernel S₂.arrow :=
  cokernel.mapIso S₁.arrow S₂.arrow (Subobject.isoOfEq S₁ S₂ h) (Iso.refl X) (by simp)

-- Helper 1: First isomorphism theorem for kernelSubobject
lemma kernelSubobjectIso_hom_comp_kernel_ι {A : Type*} [Category* A] [Abelian A]
    {X Y : A} (f : X ⟶ Y) :
    (kernelSubobjectIso f).hom ≫ kernel.ι f = (kernelSubobject f).arrow := by
  dsimp [kernelSubobjectIso, kernelSubobject]
  exact Subobject.underlyingIso_hom_comp_eq_mk (kernel.ι f)

def cokernelKernelSubobjectIsoImage {A : Type*} [Category* A] [Abelian A]
    {X Y : A} (f : X ⟶ Y) :
    cokernel (kernelSubobject f).arrow ≅ image f :=
  { hom := cokernel.desc (kernelSubobject f).arrow (factorThruImage f) (by
      rw [← cancel_mono (image.ι f), Category.assoc, image.fac, zero_comp, kernelSubobject_arrow_comp])
    inv := (Abelian.coimageIsoImage' f).inv ≫
      cokernel.desc (kernel.ι f) (cokernel.π (kernelSubobject f).arrow) (by
        have h : (kernelSubobjectIso f).hom ≫ kernel.ι f = (kernelSubobject f).arrow :=
          kernelSubobjectIso_hom_comp_kernel_ι f
        have h1 : kernel.ι f ≫ cokernel.π (kernelSubobject f).arrow =
            (kernelSubobjectIso f).inv ≫ ((kernelSubobjectIso f).hom ≫ kernel.ι f) ≫
              cokernel.π (kernelSubobject f).arrow := by
          rw [← Category.assoc, Iso.inv_hom_id_assoc]
        rw [h1, h, cokernel.condition, comp_zero])
    hom_inv_id := by
      apply coequalizer.hom_ext
      change cokernel.π (kernelSubobject f).arrow ≫ _ = cokernel.π (kernelSubobject f).arrow ≫ _
      rw [← Category.assoc, cokernel.π_desc, Category.comp_id, ← Category.assoc,
        Abelian.factorThruImage_comp_coimageIsoImage'_inv, cokernel.π_desc]
    inv_hom_id := by
      rw [← cancel_epi (Abelian.coimageIsoImage' f).hom, Category.assoc, Iso.hom_inv_id_assoc,
        Category.comp_id]
      apply coequalizer.hom_ext
      change cokernel.π (kernel.ι f) ≫ (cokernel.desc _ _ _ ≫ cokernel.desc _ _ _) =
        cokernel.π (kernel.ι f) ≫ (Abelian.coimageIsoImage' f).hom
      rw [← Category.assoc, cokernel.π_desc, cokernel.π_desc]
      rw [← cancel_mono (Abelian.coimageIsoImage' f).inv, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Abelian.factorThruImage_comp_coimageIsoImage'_inv] }

-- Helper 2: imageSubobject of Sigma.desc is iSup of imageSubobjects
lemma imageSubobject_sigmaDesc {A : Type*} [Category* A] [Abelian A] [IsGrothendieckAbelian.{0} A]
    {ι : Type 0} {X : ι → A} {Y : A} (f : ∀ i, X i ⟶ Y) :
    imageSubobject (Sigma.desc f) = ⨆ i, imageSubobject (f i) := by
  apply le_antisymm
  · refine imageSubobject_le (Sigma.desc f)
      (Sigma.desc (fun i => factorThruImageSubobject (f i) ≫
        Subobject.ofLE (imageSubobject (f i)) (⨆ j, imageSubobject (f j))
          (le_iSup (fun j => imageSubobject (f j)) i))) ?_
    apply Limits.Sigma.hom_ext
    intro i
    simp only [Sigma.ι_desc_assoc, Category.assoc, Subobject.ofLE_arrow,
      imageSubobject_arrow_comp, Sigma.ι_desc]
  · rw [iSup_le_iff]
    intro i
    refine imageSubobject_le (f i) (Sigma.ι X i ≫ factorThruImageSubobject (Sigma.desc f)) ?_
    rw [Category.assoc, imageSubobject_arrow_comp, Sigma.ι_desc]

-- Universal generator D_all and U k
abbrev D_all : CochainComplex C ℤ := ∐ (fun n : ℤ => disk (separator C) n)

lemma isSeparator_D_all : IsSeparator (D_all (C := C)) := by
  let G := separator C
  have hG : IsSeparator G := isSeparator_separator C
  rw [isSeparator_def]
  intro K L f g hfg
  ext n
  rw [isSeparator_def] at hG
  apply hG
  intro α
  let u : D_all ⟶ K :=
    Sigma.desc (fun m => if hm : m = n then eqToHom (by subst hm; rfl) ≫ diskHom α else 0)
  have hu : u ≫ f = u ≫ g := hfg u
  have h2 : Sigma.ι (fun m : ℤ => disk (separator C) m) n ≫ u = diskHom α := by
    dsimp [u]
    rw [Sigma.ι_desc]
    simp
  have hfg' : diskHom α ≫ f = diskHom α ≫ g := by
    rw [← h2, Category.assoc, Category.assoc, hu]
  have h1 : (eqToHom (diskX_self G n).symm : G ⟶ diskX G n n) ≫ diskHomF α n ≫ f.f n =
      (eqToHom (diskX_self G n).symm : G ⟶ diskX G n n) ≫ diskHomF α n ≫ g.f n :=
    congrArg (fun (φ : disk G n ⟶ L) => (eqToHom (diskX_self G n).symm : G ⟶ diskX G n n) ≫ φ.f n) hfg'
  rw [← Category.assoc, ← Category.assoc, diskHom_f_self] at h1
  exact h1

def stepIdx (X : CochainComplex C ℤ) : Type 0 :=
  Σ (S : Shrink.{0} (Subobject X)) (n : ℤ),
    Shrink.{0} (separator C ⟶ (cokernel ((equivShrink.{0} (Subobject X)).symm S).arrow).X n)

def U : ℕ → CochainComplex C ℤ
  | 0 => D_all
  | k + 1 => U k ⊞ (∐ fun _ : stepIdx (U k) => D_all)

def U_inf : CochainComplex C ℤ := ∐ (U (C := C))

abbrev genTrivCofIdx : Type 0 :=
  Σ (K : Shrink.{0} (Subobject (U_inf (C := C)))),
    { S : Shrink.{0} (Subobject (cokernel ((equivShrink.{0} _).symm K).arrow)) //
      QuasiIso ((equivShrink.{0} _).symm S).arrow }

def genTrivCof : MorphismProperty (CochainComplex C ℤ) :=
  MorphismProperty.ofHoms (fun (p : genTrivCofIdx (C := C)) =>
    ((equivShrink.{0} _).symm p.2.1).arrow)

instance isSmall_genTrivCof : MorphismProperty.IsSmall.{0} (genTrivCof (C := C)) := by
  dsimp [genTrivCof]
  infer_instance

lemma genTrivCof_le_W : genTrivCof (C := C) ≤ W (C := C) := by
  rintro _ _ _ ⟨p⟩
  exact ⟨inferInstance, p.2.2⟩

lemma isomorphisms_le_pushouts_genTrivCof :
    MorphismProperty.isomorphisms (CochainComplex C ℤ) ≤ (genTrivCof (C := C)).pushouts := by
  apply MorphismProperty.isomorphisms_le_pushouts
  intro X
  let K' : Shrink.{0} (Subobject (U_inf (C := C))) := equivShrink.{0} _ ⊤
  let S : Subobject (cokernel ((equivShrink.{0} _).symm K').arrow) := ⊤
  let S' : Shrink.{0} (Subobject (cokernel ((equivShrink.{0} _).symm K').arrow)) := equivShrink.{0} _ S
  have hS' : (equivShrink.{0} _).symm S' = S := Equiv.symm_apply_apply _ S
  have hS'iso : IsIso ((equivShrink.{0} _).symm S').arrow := by
    rw [Subobject.isIso_arrow_iff_eq_top, hS']
  have hS'q : QuasiIso ((equivShrink.{0} _).symm S').arrow := inferInstance
  let p : genTrivCofIdx (C := C) := ⟨K', ⟨S', hS'q⟩⟩
  exact ⟨_, _, ((equivShrink.{0} _).symm p.2.1).arrow, ⟨p⟩, 0, hS'iso⟩

instance hasSmallObjectArgument_genTrivCof :
    MorphismProperty.HasSmallObjectArgument.{0} (genTrivCof (C := C)) := by
  let T : Type 0 := Σ (K : Shrink.{0} (Subobject (U_inf (C := C)))),
    Shrink.{0} (Subobject (cokernel ((equivShrink.{0} _).symm K).arrow))
  obtain ⟨κ, hκ', hκ⟩ := HasCardinalLT.exists_regular_cardinal.{0} T
  have : Fact κ.IsRegular := ⟨hκ'⟩
  have : Nonempty κ.ord.ToType := by simpa using hκ'.ne_zero
  have := WellFoundedLT.toOrderBot κ.ord.ToType
  refine ⟨κ, inferInstance, inferInstance,
    { preservesColimit := fun {A B X Y} i hi f hf => by
        let hf' : (MorphismProperty.monomorphisms (CochainComplex C ℤ)).TransfiniteCompositionOfShape
            κ.ord.ToType f :=
          { toTransfiniteCompositionOfShape := hf.toTransfiniteCompositionOfShape
            map_mem := fun j hj => by
              have hcell := (hf.attachCells j hj).pushouts_coproducts
              simp only [MorphismProperty.ofHoms_homFamily] at hcell
              refine (?_ : _ ≤ MorphismProperty.monomorphisms (CochainComplex C ℤ)) _ hcell
              simp only [MorphismProperty.pushouts_le_iff, MorphismProperty.coproducts_le_iff]
              exact (genTrivCof_le_W (C := C)).trans (fun _ _ _ hw => hw.1) }
        have : ∀ (j j' : κ.ord.ToType) (φ : j ⟶ j'), Mono (hf'.F.map φ) := fun _ _ φ => hf'.mem_map φ
        apply IsGrothendieckAbelian.preservesColimit_coyoneda_obj_of_mono (Y := hf'.F) (κ := κ)
        obtain ⟨p⟩ := hi
        have hinj : Function.Injective (fun (S : Subobject (cokernel ((equivShrink.{0} _).symm p.1).arrow)) =>
            (⟨p.1, equivShrink.{0} _ S⟩ : T)) := by
          intro S₁ S₂ h
          have := (Sigma.mk.inj_iff.1 h).2
          exact (equivShrink.{0} _).injective (eq_of_heq this)
        have hcod : HasCardinalLT (Subobject (cokernel ((equivShrink.{0} _).symm p.1).arrow)) κ :=
          hκ.of_injective _ hinj
        exact Subobject.hasCardinalLT_of_mono hcod ((equivShrink.{0} _).symm p.2.1).arrow }⟩

-- Helper: pullback of Y.d (n-1) n ≫ π.f n and M.iCycles n ≫ ιM.f n has epi second projection
omit [IsGrothendieckAbelian.{0} C] in
lemma epi_pullback_snd_of_acyclic {Y E M : CochainComplex C ℤ}
    (π : Y ⟶ E) [Epi π] (hE : E.Acyclic) (ιM : M ⟶ E) (n : ℤ) :
    Epi (pullback.snd (Y.d (n - 1) n ≫ π.f n) (M.iCycles n ≫ ιM.f n)) := by
  let q : Y.X (n - 1) ⟶ E.cycles n := π.f (n - 1) ≫ E.toCycles (n - 1) n
  let m : M.cycles n ⟶ E.cycles n := HomologicalComplex.cyclesMap ιM n
  have hπepi : Epi (π.f (n - 1)) := (HomologicalComplex.eval C _ (n - 1)).map_epi π
  have htoCycEpi : Epi (E.toCycles (n - 1) n) := by
    have hex : (E.sc' (n - 1) n (n + 1)).Exact :=
      (E.exactAt_iff' (n - 1) n (n + 1) (by simp) (by simp)).1 (hE n)
    have h1 : Epi (E.sc' (n - 1) n (n + 1)).toCycles := hex.epi_toCycles
    let g1 : E.X (n - 1) ⟶ (E.sc' (n - 1) n (n + 1)).cycles := (E.sc' (n - 1) n (n + 1)).toCycles
    let g2 : (E.sc' (n - 1) n (n + 1)).cycles ⟶ E.cycles n :=
      (E.cyclesIsoSc' (n - 1) n (n + 1) (by simp) (by simp)).inv
    have hg1 : Epi g1 := h1
    have hfac : E.toCycles (n - 1) n = g1 ≫ g2 := by
      apply (cancel_mono (E.iCycles n)).1
      have hL : E.toCycles (n - 1) n ≫ E.iCycles n = E.d (n - 1) n :=
        HomologicalComplex.toCycles_i E (n - 1) n
      have hR : (g1 ≫ g2) ≫ E.iCycles n = E.d (n - 1) n := by
        rw [Category.assoc]
        have h2 : g2 ≫ E.iCycles n = (E.sc' (n - 1) n (n + 1)).iCycles :=
          E.cyclesIsoSc'_inv_iCycles (n - 1) n (n + 1) (by simp) (by simp)
        rw [h2]
        exact ShortComplex.toCycles_i _
      exact hL.trans hR.symm
    rw [hfac]
    exact epi_comp g1 g2
  have hqepi : Epi q := inferInstance
  have hq_fac : q ≫ E.iCycles n = Y.d (n - 1) n ≫ π.f n := by
    dsimp [q]
    rw [Category.assoc, HomologicalComplex.toCycles_i, π.comm]
  have hm_fac : m ≫ E.iCycles n = M.iCycles n ≫ ιM.f n :=
    HomologicalComplex.cyclesMap_i ιM n
  have hpb : IsPullback (pullback.fst (Y.d (n - 1) n ≫ π.f n) (M.iCycles n ≫ ιM.f n))
      (pullback.snd (Y.d (n - 1) n ≫ π.f n) (M.iCycles n ≫ ιM.f n)) q m := by
    refine IsPullback.of_isLimit (c := PullbackCone.mk
      (pullback.fst (Y.d (n - 1) n ≫ π.f n) (M.iCycles n ≫ ιM.f n))
      (pullback.snd (Y.d (n - 1) n ≫ π.f n) (M.iCycles n ≫ ιM.f n)) (by
        apply (cancel_mono (E.iCycles n)).1
        have h1 : (pullback.fst (Y.d (n - 1) n ≫ π.f n) (M.iCycles n ≫ ιM.f n) ≫ q) ≫ E.iCycles n =
            pullback.fst (Y.d (n - 1) n ≫ π.f n) (M.iCycles n ≫ ιM.f n) ≫ (Y.d (n - 1) n ≫ π.f n) := by
          rw [Category.assoc, hq_fac]
        have h2 : (pullback.snd (Y.d (n - 1) n ≫ π.f n) (M.iCycles n ≫ ιM.f n) ≫ m) ≫ E.iCycles n =
            pullback.snd (Y.d (n - 1) n ≫ π.f n) (M.iCycles n ≫ ιM.f n) ≫ (M.iCycles n ≫ ιM.f n) := by
          rw [Category.assoc, hm_fac]
        exact h1.trans (pullback.condition.trans h2.symm))) ?_
    refine PullbackCone.IsLimit.mk _
      (fun s => pullback.lift s.fst s.snd (by
        have h1 : s.fst ≫ Y.d (n - 1) n ≫ π.f n = (s.fst ≫ q) ≫ E.iCycles n := by
          rw [Category.assoc, hq_fac]
        have h2 : s.snd ≫ M.iCycles n ≫ ιM.f n = (s.snd ≫ m) ≫ E.iCycles n := by
          rw [Category.assoc, hm_fac]
        rw [h1, h2, s.condition]))
      (fun s => pullback.lift_fst _ _ _)
      (fun s => pullback.lift_snd _ _ _)
      (fun s l hl1 hl2 => pullback.hom_ext (by rw [hl1, pullback.lift_fst])
        (by rw [hl2, pullback.lift_snd]))
  exact (MorphismProperty.epimorphisms C).of_isPullback hpb hqepi

-- Construct the step map φ_{k+1} : U (k+1) ⟶ Y from φ_k : U k ⟶ Y
open scoped Classical in
def stepEta {Y E : CochainComplex C ℤ} (π : Y ⟶ E) (k : ℕ) (φ : U (C := C) k ⟶ Y)
    (idx : stepIdx (U (C := C) k)) : D_all (C := C) ⟶ Y :=
  let ψ : U (C := C) k ⟶ E := φ ≫ π
  let S : Subobject (U (C := C) k) := kernelSubobject ψ
  let M : CochainComplex C ℤ := image ψ
  let ιM : M ⟶ E := image.ι ψ
  let e : cokernel S.arrow ≅ M := cokernelKernelSubobjectIsoImage ψ
  if hS : (equivShrink.{0} (Subobject (U (C := C) k))).symm idx.1 = S then
    let n : ℤ := idx.2.1
    let β0 : separator C ⟶ (cokernel ((equivShrink.{0} _).symm idx.1).arrow).X n :=
      (equivShrink.{0} _).symm idx.2.2
    let β : separator C ⟶ (cokernel S.arrow).X n :=
      β0 ≫ (cokernelSubobjectIsoOfEq hS).hom.f n
    let βM : separator C ⟶ M.X n := β ≫ e.hom.f n
    let P := pullback (Y.d (n - 1) n ≫ π.f n) (M.iCycles n ≫ ιM.f n)
    if hex : ∃ α : separator C ⟶ P, α ≫ pullback.snd _ _ ≫ M.iCycles n = βM then
      let α := hex.choose
      let g : separator C ⟶ Y.X (n - 1) := α ≫ pullback.fst _ _
      Sigma.desc (fun m : ℤ => if hm : m = n - 1 then eqToHom (by subst hm; rfl) ≫ diskHom g else 0)
    else 0
  else 0

def stepPhi {Y E : CochainComplex C ℤ} (π : Y ⟶ E) (k : ℕ) (φ : U (C := C) k ⟶ Y) :
    U (C := C) (k + 1) ⟶ Y :=
  biprod.desc φ (Sigma.desc (stepEta π k φ))

lemma biprod_inl_comp_stepPhi {Y E : CochainComplex C ℤ} (π : Y ⟶ E) (k : ℕ) (φ : U (C := C) k ⟶ Y) :
    (biprod.inl : U (C := C) k ⟶ U (C := C) (k + 1)) ≫ stepPhi π k φ = φ := by
  dsimp [stepPhi, U]
  exact biprod.inl_desc _ _

-- Key lemma: the inclusion image (φ ≫ π) ⟶ image (stepPhi π k φ ≫ π) induces 0 on all homology!
lemma homologyMap_stepPhi_eq_zero {Y E : CochainComplex C ℤ} (π : Y ⟶ E) [Epi π] (hE : E.Acyclic)
    (k : ℕ) (φ : U (C := C) k ⟶ Y)
    (inc : image (φ ≫ π) ⟶ image (stepPhi π k φ ≫ π))
    (hinc : inc ≫ image.ι (stepPhi π k φ ≫ π) = image.ι (φ ≫ π))
    (n : ℤ) :
    HomologicalComplex.homologyMap inc n = 0 := by
  let ψ := φ ≫ π
  let ψ' := stepPhi π k φ ≫ π
  let S := kernelSubobject ψ
  let M := image ψ
  let M' := image ψ'
  let ιM : M ⟶ E := image.ι ψ
  let ιM' : M' ⟶ E := image.ι ψ'
  let e : cokernel S.arrow ≅ M := cokernelKernelSubobjectIsoImage ψ
  let P := pullback (Y.d (n - 1) n ≫ π.f n) (M.iCycles n ≫ ιM.f n)
  have hepi2 : Epi (pullback.snd (Y.d (n - 1) n ≫ π.f n) (M.iCycles n ≫ ιM.f n)) :=
    epi_pullback_snd_of_acyclic π hE ιM n
  rw [← cancel_epi (M.homologyπ n), comp_zero, HomologicalComplex.homologyπ_naturality inc n]
  rw [← cancel_epi (pullback.snd (Y.d (n - 1) n ≫ π.f n) (M.iCycles n ≫ ιM.f n)), comp_zero]
  have hG := isSeparator_separator C
  rw [isSeparator_def] at hG
  apply hG
  intro α
  rw [comp_zero]
  let β : separator C ⟶ (cokernel S.arrow).X n :=
    α ≫ pullback.snd _ _ ≫ M.iCycles n ≫ e.inv.f n
  let S' : Shrink.{0} (Subobject (U (C := C) k)) := equivShrink.{0} _ S
  have hS : (equivShrink.{0} _).symm S' = S := Equiv.symm_apply_apply _ S
  let β0 : separator C ⟶ (cokernel ((equivShrink.{0} _).symm S').arrow).X n :=
    β ≫ (cokernelSubobjectIsoOfEq hS).inv.f n
  let idx : stepIdx (U (C := C) k) := ⟨S', n, equivShrink.{0} _ β0⟩
  have hβM : (equivShrink.{0} _).symm idx.2.2 ≫ (cokernelSubobjectIsoOfEq hS).hom.f n ≫ e.hom.f n =
      α ≫ pullback.snd _ _ ≫ M.iCycles n := by
    have hidx : (equivShrink.{0} _).symm idx.2.2 = β0 :=
      Equiv.symm_apply_apply (equivShrink.{0} (separator C ⟶ (cokernel ((equivShrink.{0} _).symm S').arrow).X n)) β0
    rw [hidx]
    dsimp [β0, β]
    simp only [Category.assoc]
    have h1 : (cokernelSubobjectIsoOfEq hS).inv.f n ≫ (cokernelSubobjectIsoOfEq hS).hom.f n =
        𝟙 ((cokernel S.arrow).X n) := congrArg (fun f => f.f n) (cokernelSubobjectIsoOfEq hS).inv_hom_id
    have h2 : e.inv.f n ≫ e.hom.f n = 𝟙 (M.X n) := congrArg (fun f => f.f n) e.inv_hom_id
    rw [← Category.assoc ((cokernelSubobjectIsoOfEq hS).inv.f n), h1, Category.id_comp, h2,
      Category.comp_id]
  have hex : ∃ α₁ : separator C ⟶ P, α₁ ≫ pullback.snd _ _ ≫ M.iCycles n =
      ((equivShrink.{0} _).symm idx.2.2 ≫ (cokernelSubobjectIsoOfEq hS).hom.f n) ≫ e.hom.f n :=
    ⟨α, by rw [Category.assoc]; exact hβM.symm⟩
  let α' : separator C ⟶ P := hex.choose
  have hα' : α' ≫ pullback.snd _ _ ≫ M.iCycles n = α ≫ pullback.snd _ _ ≫ M.iCycles n :=
    hex.choose_spec.trans (by rw [Category.assoc]; exact hβM)
  have heta : stepEta π k φ idx =
      Sigma.desc (fun m : ℤ => if hm : m = n - 1 then
        eqToHom (by subst hm; rfl) ≫ diskHom (α' ≫ pullback.fst _ _) else 0) := by
    dsimp [stepEta]
    rw [dif_pos hS, dif_pos hex]
  have hη_disk : Sigma.ι (fun m : ℤ => disk (separator C) m) (n - 1) ≫ stepEta π k φ idx =
      diskHom (α' ≫ pullback.fst _ _) := by
    rw [heta]
    simp
  let u : disk (separator C) (n - 1) ⟶ U (C := C) (k + 1) :=
    Sigma.ι (fun m : ℤ => disk (separator C) m) (n - 1) ≫
      Sigma.ι (fun _ : stepIdx (U (C := C) k) => D_all) idx ≫ biprod.inr
  have hu_φ : u ≫ stepPhi π k φ = diskHom (α' ≫ pullback.fst _ _) := by
    change (Sigma.ι (fun m : ℤ => disk (separator C) m) (n - 1) ≫
      (Sigma.ι (fun _ : stepIdx (U (C := C) k) => D_all) idx ≫ biprod.inr)) ≫
        biprod.desc φ (Sigma.desc (stepEta π k φ)) = _
    rw [Category.assoc, Category.assoc, biprod.inr_desc, Sigma.ι_desc, hη_disk]
  let eqD : separator C ⟶ (disk (separator C) (n - 1)).X (n - 1) :=
    eqToHom (diskX_self (separator C) (n - 1)).symm
  let γ : separator C ⟶ M'.X (n - 1) :=
    eqD ≫ (u ≫ factorThruImage ψ').f (n - 1)
  have hγ_d : γ ≫ M'.d (n - 1) n =
      α ≫ pullback.snd _ _ ≫ HomologicalComplex.cyclesMap inc n ≫ M'.iCycles n := by
    have hmono : Mono (ιM'.f n) := (HomologicalComplex.eval C _ n).map_mono ιM'
    apply (cancel_mono (ιM'.f n)).1
    have h1 : M'.d (n - 1) n ≫ ιM'.f n = ιM'.f (n - 1) ≫ E.d (n - 1) n := (ιM'.comm (n - 1) n).symm
    have h2 : γ ≫ ιM'.f (n - 1) = α' ≫ pullback.fst _ _ ≫ π.f (n - 1) := by
      have hfac : (u ≫ factorThruImage ψ').f (n - 1) ≫ ιM'.f (n - 1) =
          (diskHom (α' ≫ pullback.fst _ _)).f (n - 1) ≫ π.f (n - 1) := by
        have hcomp : u ≫ factorThruImage ψ' ≫ ιM' = diskHom (α' ≫ pullback.fst _ _) ≫ π := by
          rw [image.fac, ← Category.assoc, hu_φ]
        simpa [Category.assoc] using congrArg (fun f => f.f (n - 1)) hcomp
      calc γ ≫ ιM'.f (n - 1)
          = eqD ≫ (u ≫ factorThruImage ψ').f (n - 1) ≫ ιM'.f (n - 1) := by
              dsimp [γ]; rw [Category.assoc]
        _ = eqD ≫ (diskHom (α' ≫ pullback.fst _ _)).f (n - 1) ≫ π.f (n - 1) := by rw [hfac]
        _ = (eqD ≫ (diskHom (α' ≫ pullback.fst _ _)).f (n - 1)) ≫ π.f (n - 1) := by
              rw [← Category.assoc]
        _ = (α' ≫ pullback.fst _ _) ≫ π.f (n - 1) := by
              congr 1
              exact diskHom_f_self (α' ≫ pullback.fst _ _)
        _ = α' ≫ pullback.fst _ _ ≫ π.f (n - 1) := by rw [Category.assoc]
    have hpb : pullback.fst (Y.d (n - 1) n ≫ π.f n) (M.iCycles n ≫ ιM.f n) ≫
        (Y.d (n - 1) n ≫ π.f n) =
        pullback.snd (Y.d (n - 1) n ≫ π.f n) (M.iCycles n ≫ ιM.f n) ≫ (M.iCycles n ≫ ιM.f n) :=
      pullback.condition
    have hci : HomologicalComplex.cyclesMap inc n ≫ M'.iCycles n ≫ ιM'.f n = M.iCycles n ≫ ιM.f n := by
      rw [← Category.assoc, HomologicalComplex.cyclesMap_i, Category.assoc]
      have hincn : inc.f n ≫ ιM'.f n = ιM.f n := congrArg (fun f => f.f n) hinc
      rw [hincn]
    calc (γ ≫ M'.d (n - 1) n) ≫ ιM'.f n
        = γ ≫ M'.d (n - 1) n ≫ ιM'.f n := by rw [Category.assoc]
      _ = γ ≫ ιM'.f (n - 1) ≫ E.d (n - 1) n := by rw [h1]
      _ = (γ ≫ ιM'.f (n - 1)) ≫ E.d (n - 1) n := by rw [← Category.assoc]
      _ = (α' ≫ pullback.fst _ _ ≫ π.f (n - 1)) ≫ E.d (n - 1) n := by rw [h2]
      _ = α' ≫ pullback.fst _ _ ≫ (π.f (n - 1) ≫ E.d (n - 1) n) := by simp only [Category.assoc]
      _ = α' ≫ pullback.fst _ _ ≫ (Y.d (n - 1) n ≫ π.f n) := by rw [π.comm (n - 1) n]
      _ = α' ≫ pullback.snd _ _ ≫ (M.iCycles n ≫ ιM.f n) := by rw [hpb]
      _ = (α' ≫ pullback.snd _ _ ≫ M.iCycles n) ≫ ιM.f n := by simp only [Category.assoc]
      _ = (α ≫ pullback.snd _ _ ≫ M.iCycles n) ≫ ιM.f n := by rw [hα']
      _ = α ≫ pullback.snd _ _ ≫ (M.iCycles n ≫ ιM.f n) := by simp only [Category.assoc]
      _ = α ≫ pullback.snd _ _ ≫ (HomologicalComplex.cyclesMap inc n ≫ M'.iCycles n ≫ ιM'.f n) := by
            congr 2; exact hci.symm
      _ = (α ≫ pullback.snd _ _ ≫ HomologicalComplex.cyclesMap inc n ≫ M'.iCycles n) ≫ ιM'.f n := by
            simp only [Category.assoc]
  have hcyc : α ≫ pullback.snd _ _ ≫ HomologicalComplex.cyclesMap inc n = γ ≫ M'.toCycles (n - 1) n := by
    rw [← cancel_mono (M'.iCycles n), Category.assoc, Category.assoc, Category.assoc,
      HomologicalComplex.toCycles_i]
    exact hγ_d.symm
  calc α ≫ pullback.snd _ _ ≫ HomologicalComplex.cyclesMap inc n ≫ M'.homologyπ n
      = (α ≫ pullback.snd _ _ ≫ HomologicalComplex.cyclesMap inc n) ≫ M'.homologyπ n := by
          simp only [Category.assoc]
    _ = (γ ≫ M'.toCycles (n - 1) n) ≫ M'.homologyπ n := by rw [hcyc]
    _ = γ ≫ M'.toCycles (n - 1) n ≫ M'.homologyπ n := by rw [Category.assoc]
    _ = 0 := by rw [HomologicalComplex.toCycles_comp_homologyπ, comp_zero]

lemma subobject_isoOfEq_hom_arrow {A : Type*} [Category* A] {Y : A}
    {P Q : Subobject Y} (h : P = Q) :
    (Subobject.isoOfEq P Q h).hom ≫ Q.arrow = P.arrow := by
  subst h
  simp

lemma imageSubobjectIso_hom_comp_image_ι' {A : Type*} [Category* A] [Abelian A]
    {X Y : A} (f : X ⟶ Y) :
    (imageSubobjectIso f).hom ≫ image.ι f = (imageSubobject f).arrow := by
  dsimp [imageSubobjectIso, imageSubobject]
  exact Subobject.underlyingIso_hom_comp_eq_mk (image.ι f)

lemma homologyMap_imageSubobject_stepPhi_eq_zero {Y E : CochainComplex C ℤ}
    (π : Y ⟶ E) [Epi π] (hE : E.Acyclic) (k : ℕ) (φ : U (C := C) k ⟶ Y)
    (hle : imageSubobject (φ ≫ π) ≤ imageSubobject (stepPhi π k φ ≫ π)) (n : ℤ) :
    HomologicalComplex.homologyMap (Subobject.ofLE _ _ hle) n = 0 := by
  let inc : image (φ ≫ π) ⟶ image (stepPhi π k φ ≫ π) :=
    (imageSubobjectIso (φ ≫ π)).inv ≫ Subobject.ofLE _ _ hle ≫
      (imageSubobjectIso (stepPhi π k φ ≫ π)).hom
  have hinc : inc ≫ image.ι (stepPhi π k φ ≫ π) = image.ι (φ ≫ π) := by
    dsimp [inc]
    rw [Category.assoc, Category.assoc]
    have h1 : (imageSubobjectIso (stepPhi π k φ ≫ π)).hom ≫ image.ι (stepPhi π k φ ≫ π) =
        (imageSubobject (stepPhi π k φ ≫ π)).arrow :=
      imageSubobjectIso_hom_comp_image_ι' _
    have h2 : (imageSubobjectIso (φ ≫ π)).inv ≫ (imageSubobject (φ ≫ π)).arrow =
        image.ι (φ ≫ π) := by
      rw [Iso.inv_comp_eq]
      exact (imageSubobjectIso_hom_comp_image_ι' _).symm
    rw [h1, Subobject.ofLE_arrow, h2]
  have h0 : HomologicalComplex.homologyMap inc n = 0 :=
    homologyMap_stepPhi_eq_zero π hE k φ inc hinc n
  have heq : Subobject.ofLE _ _ hle =
      (imageSubobjectIso (φ ≫ π)).hom ≫ inc ≫ (imageSubobjectIso (stepPhi π k φ ≫ π)).inv := by
    simp [inc]
  rw [heq, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp, h0,
    zero_comp, comp_zero]

-- Key lemma: exists_larger_subobject_W
set_option maxHeartbeats 800000 in
lemma exists_larger_subobject_W {Y : CochainComplex C ℤ}
    (A : Subobject Y) (hA : A ≠ ⊤) (hAq : QuasiIso A.arrow) :
    ∃ (A' : Subobject Y) (h : A < A'),
      (genTrivCof (C := C)).pushouts (Subobject.ofLE A A' h.le) := by
  let π : Y ⟶ cokernel A.arrow := cokernel.π A.arrow
  let E := cokernel A.arrow
  have hE : E.Acyclic := acyclic_cokernel_of_mono_of_quasiIso A.arrow
  -- Base step: pick φ₀ : D_all ⟶ Y not factoring through A.arrow
  have hnotiso : ¬ IsIso A.arrow := by
    simpa only [Subobject.isIso_arrow_iff_eq_top] using hA
  rw [(isSeparator_D_all (C := C)).isDetector.isIso_iff_of_mono] at hnotiso
  simp only [ObjectProperty.singleton_iff, Function.Surjective, Functor.flip_obj_map,
    forall_eq', not_forall, not_exists] at hnotiso
  obtain ⟨φ₀', hφ₀⟩ := hnotiso
  let φ₀ : D_all (C := C) ⟶ Y := φ₀'
  -- Inductive sequence φ k : U k ⟶ Y
  let φ : ∀ k : ℕ, U (C := C) k ⟶ Y := fun k => Nat.rec φ₀ (fun m φm => stepPhi π m φm) k
  let ψ : ∀ k : ℕ, U (C := C) k ⟶ E := fun k => φ k ≫ π
  let φ_inf : U_inf (C := C) ⟶ Y := Sigma.desc φ
  let ψ_inf : U_inf (C := C) ⟶ E := φ_inf ≫ π
  have hψ_inf : ψ_inf = Sigma.desc ψ := by
    apply Limits.Sigma.hom_ext
    intro k
    change Sigma.ι (U (C := C)) k ≫ (Sigma.desc φ ≫ π) = Sigma.ι (U (C := C)) k ≫ Sigma.desc ψ
    rw [← Category.assoc, Sigma.ι_desc, Sigma.ι_desc]
  -- Monotone sequence of subobjects Msub k := imageSubobject (ψ k) ≤ E
  let Msub : ℕ → Subobject E := fun k => @imageSubobject (CochainComplex C ℤ) _ _ _ (ψ k) (HasImages.has_image _)
  have hMsub_mono : Monotone Msub := by
    refine monotone_nat_of_le_succ fun k => ?_
    dsimp [Msub]
    let inl_k : U (C := C) k ⟶ U (C := C) (k + 1) := biprod.inl
    refine @imageSubobject_le (CochainComplex C ℤ) _ _ _ _ (ψ k) (HasImages.has_image _)
      (inl_k ≫ factorThruImageSubobject (ψ (k + 1))) ?_
    rw [Category.assoc, imageSubobject_arrow_comp]
    dsimp [ψ, φ]
    rw [← Category.assoc]
    exact congrArg (· ≫ π) (biprod_inl_comp_stepPhi π k (Nat.rec φ₀ (fun m φm => stepPhi π m φm) k))
  have hMsub_sup : imageSubobject ψ_inf = ⨆ k, Msub k := by
    rw [hψ_inf]
    exact imageSubobject_sigmaDesc ψ
  -- Show (imageSubobject ψ_inf : CochainComplex C ℤ) is acyclic!
  have hM_inf_acyclic : (imageSubobject ψ_inf : CochainComplex C ℤ).Acyclic := by
    let FM : ℕ ⥤ MonoOver E :=
      { obj := fun k => MonoOver.mk (Msub k).arrow
        map := fun {k₁ k₂} f => MonoOver.homMk (Subobject.ofLE (Msub k₁) (Msub k₂) (hMsub_mono (leOfHom f))) }
    let cM_over : Cocone (FM ⋙ MonoOver.forget E) :=
      { pt := Over.mk (imageSubobject ψ_inf).arrow
        ι :=
          { app := fun k => Over.homMk (Subobject.ofLE (Msub k) (imageSubobject ψ_inf)
              (by rw [hMsub_sup]; exact le_iSup Msub k))
              (by dsimp [FM, MonoOver.forget]; exact Subobject.ofLE_arrow _)
            naturality := fun {k₁ k₂} f => by
              ext1
              change Subobject.ofLE (Msub k₁) (Msub k₂) (hMsub_mono (leOfHom f)) ≫
                  Subobject.ofLE (Msub k₂) (imageSubobject ψ_inf) (by rw [hMsub_sup]; exact le_iSup Msub k₂) =
                Subobject.ofLE (Msub k₁) (imageSubobject ψ_inf) (by rw [hMsub_sup]; exact le_iSup Msub k₁) ≫ 𝟙 _
              rw [Category.comp_id, Subobject.ofLE_comp_ofLE] } }
    have hcM : IsColimit ((Over.forget E).mapCocone cM_over) := by
      have : Mono cM_over.pt.hom := by dsimp [cM_over]; infer_instance
      apply IsGrothendieckAbelian.isColimitMapCoconeOfSubobjectMkEqISup FM cM_over
      dsimp [cM_over, FM]
      simp only [Subobject.mk_arrow]
      exact hMsub_sup
    intro n
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    let H := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n
    let Fdiag : ℕ ⥤ CochainComplex C ℤ := (FM ⋙ MonoOver.forget E) ⋙ Over.forget E
    have : IsFiltered ℕ := inferInstance
    have : PreservesColimit Fdiag H := preservesColimit_homologyFunctor Fdiag n
    have hcH : IsColimit (H.mapCocone ((Over.forget E).mapCocone cM_over)) :=
      isColimitOfPreserves H hcM
    have hzero : ∀ k : ℕ, (Fdiag ⋙ H).map (homOfLE (Nat.le_succ k)) = 0 := fun k =>
      homologyMap_imageSubobject_stepPhi_eq_zero π hE k (φ k) (hMsub_mono (Nat.le_succ k)) n
    have hz := isZero_colimit_of_succ_zero (Fdiag ⋙ H) hzero
    exact hz.of_iso (hcH.coconePointUniqueUpToIso (colimit.isColimit (Fdiag ⋙ H)))
  -- Now take B := image φ_inf ⟶ Y and form pushout along pullback A.arrow (image.ι φ_inf)
  let B := image φ_inf
  let iB : B ⟶ Y := image.ι φ_inf
  let P := pullback A.arrow iB
  let p1 : P ⟶ (A : CochainComplex C ℤ) := pullback.fst A.arrow iB
  let p2 : P ⟶ B := pullback.snd A.arrow iB
  -- Show cokernel p2 ≅ imageSubobject ψ_inf, hence QuasiIso p2!
  have hq_p2 : QuasiIso p2 := by
    let qB : B ⟶ E := iB ≫ π
    have hAker : IsLimit (KernelFork.ofι A.arrow (cokernel.condition A.arrow)) :=
      Abelian.monoIsKernelOfCokernel
        (CokernelCofork.ofπ (cokernel.π A.arrow) (cokernel.condition A.arrow))
        (cokernelIsCokernel A.arrow)
    let liftFn : ∀ {Z : CochainComplex C ℤ} (t : Z ⟶ B), t ≫ qB = 0 → (Z ⟶ (A : CochainComplex C ℤ)) :=
      fun t ht => (KernelFork.IsLimit.lift' hAker (t ≫ iB) (by simpa [qB, Category.assoc] using ht)).1
    have hliftFn : ∀ {Z : CochainComplex C ℤ} (t : Z ⟶ B) (ht : t ≫ qB = 0),
        liftFn t ht ≫ A.arrow = t ≫ iB :=
      fun t ht => (KernelFork.IsLimit.lift' hAker (t ≫ iB) (by simpa [qB, Category.assoc] using ht)).2
    have hker : IsLimit (KernelFork.ofι p2 (by
        change p2 ≫ iB ≫ π = 0
        rw [← Category.assoc, ← pullback.condition, Category.assoc, cokernel.condition, comp_zero])) := by
      refine KernelFork.IsLimit.ofι _ _
        (fun {Z} t ht => pullback.lift (liftFn t ht) t (hliftFn t ht))
        (fun _ _ => pullback.lift_snd _ _ _)
        (fun t ht m hm => by
          apply pullback.hom_ext
          · rw [← cancel_mono A.arrow, Category.assoc, pullback.condition, ← Category.assoc, hm]
            rw [Category.assoc, pullback.lift_fst_assoc]
            exact (hliftFn t ht).symm
          · rw [hm, pullback.lift_snd])
    let eKer : P ≅ kernel qB := hker.conePointUniqueUpToIso (limit.isLimit _)
    have eKer_fac : eKer.hom ≫ kernel.ι qB = p2 :=
      IsLimit.conePointUniqueUpToIso_hom_comp hker (limit.isLimit _) WalkingParallelPair.zero
    have eCok1 : cokernel p2 ≅ cokernel (kernel.ι qB) :=
      { hom := cokernel.desc p2 (cokernel.π (kernel.ι qB)) (by
          rw [← eKer_fac, Category.assoc, cokernel.condition, comp_zero])
        inv := cokernel.desc (kernel.ι qB) (cokernel.π p2) (by
          have h1 : kernel.ι qB ≫ cokernel.π p2 =
              eKer.inv ≫ (eKer.hom ≫ kernel.ι qB) ≫ cokernel.π p2 := by
            rw [← Category.assoc, Iso.inv_hom_id_assoc]
          rw [h1, eKer_fac, cokernel.condition, comp_zero])
        hom_inv_id := by apply coequalizer.hom_ext; simp
        inv_hom_id := by apply coequalizer.hom_ext; simp }
    have hfac_qB : factorThruImage φ_inf ≫ qB = ψ_inf := by
      dsimp [qB, iB, ψ_inf]
      rw [← Category.assoc, image.fac]
    have himg_eq : imageSubobject qB = imageSubobject ψ_inf := by
      apply le_antisymm
      · have h0 : qB ≫ cokernel.π (imageSubobject ψ_inf).arrow = 0 := by
          rw [← cancel_epi (factorThruImage φ_inf), comp_zero, ← Category.assoc, hfac_qB]
          calc ψ_inf ≫ cokernel.π (imageSubobject ψ_inf).arrow
              = (factorThruImageSubobject ψ_inf ≫ (imageSubobject ψ_inf).arrow) ≫
                  cokernel.π (imageSubobject ψ_inf).arrow := by rw [imageSubobject_arrow_comp]
            _ = factorThruImageSubobject ψ_inf ≫
                  (imageSubobject ψ_inf).arrow ≫ cokernel.π (imageSubobject ψ_inf).arrow := by
                    rw [Category.assoc]
            _ = 0 := by rw [cokernel.condition, comp_zero]
        have hK := Abelian.monoIsKernelOfCokernel
          (CokernelCofork.ofπ (cokernel.π (imageSubobject ψ_inf).arrow)
            (cokernel.condition (imageSubobject ψ_inf).arrow))
          (cokernelIsCokernel (imageSubobject ψ_inf).arrow)
        obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hK qB h0
        exact imageSubobject_le qB l hl
      · refine imageSubobject_le ψ_inf (factorThruImage φ_inf ≫ factorThruImageSubobject qB) ?_
        rw [Category.assoc, imageSubobject_arrow_comp, hfac_qB]
    have eTotal : cokernel p2 ≅ (imageSubobject ψ_inf : CochainComplex C ℤ) :=
      eCok1 ≪≫ Abelian.coimageIsoImage' qB ≪≫ (imageSubobjectIso qB).symm ≪≫
        Subobject.isoOfEq _ _ himg_eq
    have hcok_acyc : (cokernel p2).Acyclic := fun n => by
      rw [HomologicalComplex.exactAt_iff_isZero_homology]
      exact ((HomologicalComplex.exactAt_iff_isZero_homology _ n).1 (hM_inf_acyclic n)).of_iso
        (HomologicalComplex.homologyMapIso eTotal n)
    exact quasiIso_of_mono_of_acyclic_cokernel p2 hcok_acyc
  -- Form pushout X' = A ⊔_P B ↪ Y, matching EnoughInjectives.lean:124-150!
  let X' := pushout p1 p2
  let i : (A : CochainComplex C ℤ) ⟶ X' := pushout.inl p1 p2
  let p' : X' ⟶ Y := pushout.desc A.arrow iB pullback.condition
  have hp'_mono : Mono p' :=
    (IsPushout.of_hasPushout p1 p2).mono_of_isPullback_of_mono
      (IsPullback.of_hasPullback A.arrow iB) p' (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _)
  have hi_not_iso : ¬ IsIso i := by
    intro hiso
    rw [isIso_iff_yoneda_map_bijective] at hiso
    let ι0 : D_all (C := C) ⟶ U_inf (C := C) := Sigma.ι (U (C := C)) 0
    obtain ⟨a, ha⟩ := (hiso (D_all (C := C))).2
      (ι0 ≫ factorThruImage φ_inf ≫ pushout.inr p1 p2)
    change a ≫ i = ι0 ≫ factorThruImage φ_inf ≫ pushout.inr p1 p2 at ha
    apply hφ₀ a
    change a ≫ A.arrow = φ₀
    have h1 : a ≫ A.arrow = ι0 ≫ φ_inf := by
      calc a ≫ A.arrow
          = a ≫ i ≫ p' := by rw [pushout.inl_desc]
        _ = (a ≫ i) ≫ p' := by rw [← Category.assoc]
        _ = (ι0 ≫ factorThruImage φ_inf ≫ pushout.inr p1 p2) ≫ p' := by rw [ha]
        _ = ι0 ≫ factorThruImage φ_inf ≫ (pushout.inr p1 p2 ≫ p') := by
              simp only [Category.assoc]
        _ = ι0 ≫ factorThruImage φ_inf ≫ iB := by rw [pushout.inr_desc]
        _ = ι0 ≫ φ_inf := by rw [image.fac]
    have h0 : ι0 ≫ φ_inf = φ₀ := Sigma.ι_desc φ 0
    exact h1.trans h0
  -- Identify p2 with an element of genTrivCof via B ≅ cokernel (kernelSubobject φ_inf).arrow!
  let K0 : Subobject (U_inf (C := C)) := kernelSubobject φ_inf
  let K' : Shrink.{0} (Subobject (U_inf (C := C))) := equivShrink.{0} _ K0
  have hK' : (equivShrink.{0} _).symm K' = K0 := Equiv.symm_apply_apply _ K0
  let eB : cokernel ((equivShrink.{0} _).symm K').arrow ≅ B :=
    cokernelSubobjectIsoOfEq hK' ≪≫ cokernelKernelSubobjectIsoImage φ_inf
  let p2' : P ⟶ cokernel ((equivShrink.{0} _).symm K').arrow := p2 ≫ eB.inv
  have hp2'_mono : Mono p2' := inferInstance
  let Ssub : Subobject (cokernel ((equivShrink.{0} _).symm K').arrow) := Subobject.mk p2'
  let S' : Shrink.{0} (Subobject (cokernel ((equivShrink.{0} _).symm K').arrow)) := equivShrink.{0} _ Ssub
  have hS' : (equivShrink.{0} _).symm S' = Ssub := Equiv.symm_apply_apply _ Ssub
  have hp2_src_fac : (Subobject.isoOfEq _ _ hS').hom ≫ (Subobject.underlyingIso p2').hom ≫ p2' =
      ((equivShrink.{0} _).symm S').arrow := by
    rw [Subobject.underlyingIso_hom_comp_eq_mk]
    exact subobject_isoOfEq_hom_arrow hS'
  have hp2'_qi : QuasiIso ((equivShrink.{0} _).symm S').arrow := by
    have eArr : Arrow.mk ((equivShrink.{0} _).symm S').arrow ≅ Arrow.mk p2 :=
      Arrow.isoMk ((Subobject.isoOfEq _ _ hS') ≪≫ (Subobject.underlyingIso p2')) eB (by
        have hp2_eq : p2 = p2' ≫ eB.hom := by
          dsimp [p2']; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        calc ((Subobject.isoOfEq _ _ hS').hom ≫ (Subobject.underlyingIso p2').hom) ≫ p2
            = ((Subobject.isoOfEq _ _ hS').hom ≫ (Subobject.underlyingIso p2').hom) ≫ (p2' ≫ eB.hom) := by
                rw [hp2_eq]
          _ = ((Subobject.isoOfEq _ _ hS').hom ≫ (Subobject.underlyingIso p2').hom ≫ p2') ≫ eB.hom := by
                simp only [Category.assoc]
          _ = ((equivShrink.{0} _).symm S').arrow ≫ eB.hom := by rw [hp2_src_fac])
    exact (quasiIso_iff_of_arrow_mk_iso _ _ eArr).2 hq_p2
  let idxGen : genTrivCofIdx (C := C) := ⟨K', ⟨S', hp2'_qi⟩⟩
  have hi_push : (genTrivCof (C := C)).pushouts i := by
    let eSrc : (((equivShrink.{0} _).symm idxGen.2.1 : Subobject _) : CochainComplex C ℤ) ≅ P :=
      (Subobject.isoOfEq _ _ hS') ≪≫ (Subobject.underlyingIso p2')
    refine ⟨_, _, _, eSrc.hom ≫ p1, eB.hom ≫ pushout.inr p1 p2, ⟨idxGen⟩, ?_⟩
    refine (IsPushout.of_hasPushout p1 p2).of_iso eSrc.symm (Iso.refl _) eB.symm (Iso.refl _)
      (by dsimp [Iso.symm]; simp) ?_ (by simp [i]) (by dsimp [Iso.symm]; simp)
    rw [← cancel_epi eSrc.hom]
    change ((Subobject.isoOfEq _ _ hS').hom ≫ (Subobject.underlyingIso p2').hom) ≫ p2' =
      eSrc.hom ≫ eSrc.inv ≫ ((equivShrink.{0} _).symm S').arrow
    rw [Iso.hom_inv_id_assoc, Category.assoc]
    exact hp2_src_fac
  have hfac : i ≫ p' = A.arrow := pushout.inl_desc _ _ _
  have hlt : A < Subobject.mk p' := by
    have h1 := Subobject.mk_lt_mk_of_comm i hfac hi_not_iso
    rwa [Subobject.mk_arrow] at h1
  refine ⟨Subobject.mk p', hlt, (MorphismProperty.arrow_mk_iso_iff _ ?_).2 hi_push⟩
  refine Arrow.isoMk (Iso.refl _) (Subobject.underlyingIso p') ?_
  dsimp
  rw [Category.id_comp, ← cancel_mono p', Category.assoc,
    Subobject.underlyingIso_hom_comp_eq_mk, Subobject.ofLE_arrow, hfac]

-- Transfinite iteration (mirroring EnoughInjectives.lean lines 155-360!)
section TransfiniteW

variable {Y : CochainComplex C ℤ}

open scoped Classical in
noncomputable def largerSubobjectW (A : Subobject Y) : Subobject Y :=
  if h : A ≠ ⊤ ∧ QuasiIso A.arrow then
    (exists_larger_subobject_W A h.1 h.2).choose
  else ⊤

@[simp]
lemma largerSubobjectW_top : largerSubobjectW (⊤ : Subobject Y) = ⊤ :=
  dif_neg (fun h => h.1 rfl)

lemma lt_largerSubobjectW (A : Subobject Y) (hA : A ≠ ⊤) (hq : QuasiIso A.arrow) :
    A < largerSubobjectW A := by
  dsimp only [largerSubobjectW]
  rw [dif_pos ⟨hA, hq⟩]
  exact (exists_larger_subobject_W A hA hq).choose_spec.choose

lemma le_largerSubobjectW (A : Subobject Y) : A ≤ largerSubobjectW A := by
  by_cases h : A ≠ ⊤ ∧ QuasiIso A.arrow
  · exact (lt_largerSubobjectW A h.1 h.2).le
  · dsimp only [largerSubobjectW]
    rw [dif_neg h]
    exact le_top

lemma pushouts_ofLE_le_largerSubobjectW (A : Subobject Y) (hq : QuasiIso A.arrow) :
    (genTrivCof (C := C)).pushouts (Subobject.ofLE A (largerSubobjectW A) (le_largerSubobjectW A)) := by
  by_cases hA : A = ⊤
  · subst hA
    have h1 : IsIso (⊤ : Subobject Y).arrow := (Subobject.isIso_arrow_iff_eq_top _).2 rfl
    have h2 : IsIso (largerSubobjectW (⊤ : Subobject Y)).arrow :=
      (Subobject.isIso_arrow_iff_eq_top _).2 (by simp)
    exact (MorphismProperty.arrow_mk_iso_iff _
      (Arrow.isoMk (@asIso _ _ _ _ (⊤ : Subobject Y).arrow h1)
        (@asIso _ _ _ _ (largerSubobjectW (⊤ : Subobject Y)).arrow h2) (by simp))).2
        (isomorphisms_le_pushouts_genTrivCof (𝟙 Y)
          (MorphismProperty.isomorphisms.infer_property _))
  · refine (MorphismProperty.arrow_mk_iso_iff _ ?_).1
      (exists_larger_subobject_W A hA hq).choose_spec.choose_spec
    exact Arrow.isoMk (Iso.refl _)
      (Subobject.isoOfEq _ _ (by rw [largerSubobjectW, dif_pos ⟨hA, hq⟩]))

section Iter

variable (A₀ : Subobject Y) (J : Type 0) [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]

noncomputable def functorToMonoOverW : J ⥤ MonoOver Y where
  obj j := MonoOver.mk (transfiniteIterate largerSubobjectW j A₀).arrow
  map {j j'} f := MonoOver.homMk (Subobject.ofLE _ _
    (monotone_transfiniteIterate _ _ le_largerSubobjectW (leOfHom f)))

noncomputable abbrev functorW : J ⥤ CochainComplex C ℤ :=
  functorToMonoOverW A₀ J ⋙ MonoOver.forget _ ⋙ Over.forget _

instance isWellOrderContinuous_functorW : (functorW A₀ J).IsWellOrderContinuous where
  nonempty_isColimit m hm := ⟨by
    have := hm.nonempty_Iio.to_subtype
    let c := (Set.principalSegIio m).cocone (functorToMonoOverW A₀ J ⋙ MonoOver.forget _)
    have : Mono c.pt.hom := by
      change Mono (transfiniteIterate largerSubobjectW m A₀).arrow
      infer_instance
    apply IsGrothendieckAbelian.isColimitMapCoconeOfSubobjectMkEqISup
      ((Set.principalSegIio m).monotone.functor ⋙ functorToMonoOverW A₀ J) c
    have hL : Subobject.mk c.pt.hom = transfiniteIterate largerSubobjectW m A₀ := by
      change Subobject.mk (transfiniteIterate largerSubobjectW m A₀).arrow = _
      exact Subobject.mk_arrow _
    have hR : (⨆ j : Set.Iio m,
        Subobject.mk (((Set.principalSegIio m).monotone.functor ⋙ functorToMonoOverW A₀ J).obj j).arrow) =
        ⨆ j : Set.Iio m, transfiniteIterate largerSubobjectW j.1 A₀ := by
      congr 1
      funext j
      change Subobject.mk (transfiniteIterate largerSubobjectW j.1 A₀).arrow = _
      exact Subobject.mk_arrow _
    rw [hL, hR]
    exact transfiniteIterate_limit largerSubobjectW A₀ m hm⟩

lemma quasiIso_transfiniteIterate_largerSubobjectW (hA₀ : QuasiIso A₀.arrow) :
    ∀ j : J, QuasiIso (transfiniteIterate largerSubobjectW j A₀).arrow := by
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hbot : j = ⊥
    · subst hbot
      have heq : transfiniteIterate largerSubobjectW (⊥ : J) A₀ = A₀ :=
        transfiniteIterate_bot largerSubobjectW A₀
      exact (quasiIso_iff_of_arrow_mk_iso _ _
        (Arrow.isoMk (Subobject.isoOfEq _ _ heq) (Iso.refl _) (by simp))).2 hA₀
    · by_cases hpred : ∃ k < j, Order.succ k = j
      · obtain ⟨k, hkj, rfl⟩ := hpred
        have hk_not_max : ¬ IsMax k := fun hm => not_le_of_gt hkj (hm (Order.le_succ k))
        have hqk : QuasiIso (transfiniteIterate largerSubobjectW k A₀).arrow := ih k hkj
        have hsucc_eq : transfiniteIterate largerSubobjectW (Order.succ k) A₀ =
            largerSubobjectW (transfiniteIterate largerSubobjectW k A₀) :=
          transfiniteIterate_succ largerSubobjectW A₀ k hk_not_max
        have hstep_push : (genTrivCof (C := C)).pushouts
            (Subobject.ofLE (transfiniteIterate largerSubobjectW k A₀)
              (largerSubobjectW (transfiniteIterate largerSubobjectW k A₀))
              (le_largerSubobjectW _)) :=
          pushouts_ofLE_le_largerSubobjectW _ hqk
        have hstep_W : W (Subobject.ofLE (transfiniteIterate largerSubobjectW k A₀)
            (largerSubobjectW (transfiniteIterate largerSubobjectW k A₀))
            (le_largerSubobjectW _)) := by
          refine (?_ : (genTrivCof (C := C)).pushouts ≤ W (C := C)) _ hstep_push
          rw [MorphismProperty.pushouts_le_iff]
          exact genTrivCof_le_W
        let fstep := Subobject.ofLE (transfiniteIterate largerSubobjectW k A₀)
          (transfiniteIterate largerSubobjectW (Order.succ k) A₀)
          (monotone_transfiniteIterate _ _ le_largerSubobjectW (Order.le_succ k))
        let e_step : Arrow.mk fstep ≅
            Arrow.mk (Subobject.ofLE (transfiniteIterate largerSubobjectW k A₀)
              (largerSubobjectW (transfiniteIterate largerSubobjectW k A₀))
              (le_largerSubobjectW _)) :=
          Arrow.isoMk (Iso.refl _) (Subobject.isoOfEq _ _ hsucc_eq) (by
            dsimp [fstep]; simp)
        have hstep_qi : QuasiIso fstep :=
          (quasiIso_iff_of_arrow_mk_iso _ _ e_step).2 hstep_W.2
        have hcomp_qi : QuasiIso (fstep ≫ (transfiniteIterate largerSubobjectW (Order.succ k) A₀).arrow) := by
          rw [Subobject.ofLE_arrow]
          exact hqk
        exact quasiIso_of_comp_left fstep (transfiniteIterate largerSubobjectW (Order.succ k) A₀).arrow
      · have hlim : Order.IsSuccLimit j := by
          refine ⟨fun hm => hbot (le_antisymm (hm bot_le) bot_le), fun k hcov => ?_⟩
          exact hpred ⟨k, hcov.lt, hcov.succ_eq⟩
        have hbot_lt : (⊥ : J) < j := lt_of_le_of_ne bot_le (Ne.symm hbot)
        have : Nonempty (Set.Iio j) := ⟨⟨⊥, hbot_lt⟩⟩
        have : IsFiltered (Set.Iio j) := inferInstance
        let : OrderBot (Set.Iio j) := { bot := ⟨⊥, hbot_lt⟩, bot_le := fun k => bot_le }
        have hc := (functorW A₀ J).isColimitOfIsWellOrderContinuous j hlim
        have hqi_bot : QuasiIso (transfiniteIterate largerSubobjectW ⊥ A₀).arrow :=
          ih ⊥ hbot_lt
        have hbot_to_j : QuasiIso ((functorW A₀ J).map (homOfLE (bot_le : ⊥ ≤ j))) := by
          rw [quasiIso_iff]
          intro n
          rw [quasiIsoAt_iff_isIso_homologyMap]
          let H := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n
          have : PreservesColimit ((Set.principalSegIio j).monotone.functor ⋙ functorW A₀ J) H :=
            preservesColimit_homologyFunctor _ n
          have hcH := isColimitOfPreserves H hc
          have hall : ∀ k : Set.Iio j,
              IsIso (((Set.principalSegIio j).monotone.functor ⋙ functorW A₀ J ⋙ H).map
                (homOfLE (bot_le : (⊥ : Set.Iio j) ≤ k))) := by
            intro k
            have hqk : QuasiIso (transfiniteIterate largerSubobjectW k.1 A₀).arrow := ih k.1 k.2
            let fk := Subobject.ofLE (transfiniteIterate largerSubobjectW ⊥ A₀)
              (transfiniteIterate largerSubobjectW k.1 A₀)
              (monotone_transfiniteIterate _ _ le_largerSubobjectW bot_le)
            have hcomp_k : QuasiIso (fk ≫ (transfiniteIterate largerSubobjectW k.1 A₀).arrow) := by
              rw [Subobject.ofLE_arrow]
              exact hqi_bot
            have hqi_k : QuasiIso fk :=
              quasiIso_of_comp_right fk (transfiniteIterate largerSubobjectW k.1 A₀).arrow
            exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap fk n))
          have hiso := isIso_colimit_ι_bot_of_isIso
            ((Set.principalSegIio j).monotone.functor ⋙ functorW A₀ J ⋙ H) hcH hall
          change IsIso (HomologicalComplex.homologyMap
            (Subobject.ofLE (transfiniteIterate largerSubobjectW ⊥ A₀)
              (transfiniteIterate largerSubobjectW j A₀)
              (monotone_transfiniteIterate _ _ le_largerSubobjectW bot_le)) n) at hiso ⊢
          exact hiso
        have hcomp_j : QuasiIso ((functorW A₀ J).map (homOfLE (bot_le : ⊥ ≤ j)) ≫
            (transfiniteIterate largerSubobjectW j A₀).arrow) := by
          change QuasiIso (Subobject.ofLE _ _ _ ≫ (transfiniteIterate largerSubobjectW j A₀).arrow)
          rw [Subobject.ofLE_arrow]
          exact hqi_bot
        exact quasiIso_of_comp_left ((functorW A₀ J).map (homOfLE (bot_le : ⊥ ≤ j)))
          (transfiniteIterate largerSubobjectW j A₀).arrow

variable {J} in
noncomputable def transfiniteCompositionOfShapeMapFromBotW (hA₀ : QuasiIso A₀.arrow) (j : J) :
    (genTrivCof (C := C)).pushouts.TransfiniteCompositionOfShape (Set.Iic j)
    ((functorW A₀ J).map (homOfLE bot_le : ⊥ ⟶ j)) where
  F := (Set.initialSegIic j).monotone.functor ⋙ functorW A₀ J
  isoBot := Iso.refl _
  incl :=
    { app := fun k => (functorW A₀ J).map (homOfLE k.2)
      naturality := fun _ _ _ => by
        change Subobject.ofLE _ _ _ ≫ Subobject.ofLE _ _ _ = Subobject.ofLE _ _ _ ≫ 𝟙 _
        rw [Category.comp_id, Subobject.ofLE_comp_ofLE] }
  fac := by
    change 𝟙 _ ≫ Subobject.ofLE _ _ _ = Subobject.ofLE _ _ _
    exact Category.id_comp _
  isColimit := colimitOfDiagramTerminal isTerminalTop _
  map_mem k hk := by
    have hqk := quasiIso_transfiniteIterate_largerSubobjectW A₀ J hA₀ k.1
    have hsucc_eq : transfiniteIterate largerSubobjectW (Order.succ k).1 A₀ =
        largerSubobjectW (transfiniteIterate largerSubobjectW k.1 A₀) := by
      rw [Set.Iic.succ_eq_of_not_isMax hk,
        transfiniteIterate_succ _ _ _ (Set.not_isMax_coe _ hk)]
    let a := transfiniteIterate largerSubobjectW k.1 A₀
    let b := transfiniteIterate largerSubobjectW (Order.succ k).1 A₀
    let c := largerSubobjectW a
    have hab : a ≤ b := monotone_transfiniteIterate _ _ le_largerSubobjectW (Order.le_succ k)
    let e_k : Arrow.mk (((Set.initialSegIic j).monotone.functor ⋙ functorW A₀ J).map
        (homOfLE (Order.le_succ k))) ≅
        Arrow.mk (a.ofLE c (le_largerSubobjectW a)) :=
      Arrow.isoMk (Iso.refl _) (b.isoOfEq c hsucc_eq) (by
        change 𝟙 (a : CochainComplex C ℤ) ≫ a.ofLE c (le_largerSubobjectW a) =
          a.ofLE b hab ≫ (b.isoOfEq c hsucc_eq).hom
        rw [Category.id_comp, Subobject.isoOfEq_hom, Subobject.ofLE_comp_ofLE])
    exact (MorphismProperty.arrow_mk_iso_iff _ e_k).2
      (pushouts_ofLE_le_largerSubobjectW (transfiniteIterate largerSubobjectW k.1 A₀) hqk)

end Iter

lemma top_mem_range_W (A₀ : Subobject Y) (hA₀ : QuasiIso A₀.arrow)
    {J : Type 0} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    (hJ : HasCardinalLT (Subobject Y) (Cardinal.mk J)) :
    ∃ (j : J), transfiniteIterate largerSubobjectW j A₀ = ⊤ := by
  by_contra hnot
  push Not at hnot
  have hsm : StrictMono (fun j : J => transfiniteIterate largerSubobjectW j A₀) := by
    intro j₁ j₂ h12
    have hnotmax : ¬ IsMax j₁ := fun hm => not_le_of_gt h12 (hm h12.le)
    have hlt1 : transfiniteIterate largerSubobjectW j₁ A₀ <
        transfiniteIterate largerSubobjectW (Order.succ j₁) A₀ := by
      rw [transfiniteIterate_succ _ _ _ hnotmax]
      exact lt_largerSubobjectW _ (hnot j₁)
        (quasiIso_transfiniteIterate_largerSubobjectW A₀ J hA₀ j₁)
    exact lt_of_lt_of_le hlt1
      (monotone_transfiniteIterate _ _ le_largerSubobjectW (Order.succ_le_of_lt h12))
  have hlt := hJ.of_injective _ hsm.injective
  rw [hasCardinalLT_iff_cardinal_mk_lt] at hlt
  exact lt_irrefl _ hlt

lemma exists_ordinal_W (A₀ : Subobject Y) (hA₀ : QuasiIso A₀.arrow) :
    ∃ (o : Ordinal.{0}) (j : o.ToType), transfiniteIterate largerSubobjectW j A₀ = ⊤ := by
  let κ := Order.succ (Cardinal.mk (Shrink.{0} (Subobject Y)))
  have : Nonempty κ.ord.ToType := by simp [κ]
  have := WellFoundedLT.toOrderBot κ.ord.ToType
  exact ⟨κ.ord, top_mem_range_W A₀ hA₀ (lt_of_lt_of_le (Order.lt_succ _) (by simp [κ]))⟩

lemma exists_transfiniteCompositionOfShape_W {X Y : CochainComplex C ℤ}
    (f : X ⟶ Y) (hf : W f) :
    ∃ (J : Type 0) (_ : LinearOrder J) (_ : OrderBot J) (_ : SuccOrder J)
        (_ : WellFoundedLT J),
      Nonempty ((genTrivCof (C := C)).pushouts.TransfiniteCompositionOfShape J f) := by
  have : Mono f := hf.1
  have : QuasiIso f := hf.2
  have hA₀ : QuasiIso (Subobject.mk f).arrow :=
    (quasiIso_iff_of_arrow_mk_iso _ _
      (Arrow.isoMk (Subobject.underlyingIso f) (Iso.refl _) (by simp))).2 hf.2
  obtain ⟨o, j, hj⟩ := exists_ordinal_W (Subobject.mk f) hA₀
  have : Nonempty o.ToType := ⟨j⟩
  have : OrderBot o.ToType := WellFoundedLT.toOrderBot _
  let t := transfiniteIterate largerSubobjectW j (Subobject.mk f)
  have htiso : IsIso t.arrow := (Subobject.isIso_arrow_iff_eq_top t).2 hj
  refine ⟨Set.Iic j, inferInstance, inferInstance, inferInstance, inferInstance, ⟨?_⟩⟩
  apply (transfiniteCompositionOfShapeMapFromBotW (Subobject.mk f) hA₀ j).ofArrowIso
  have hbot_eq : transfiniteIterate largerSubobjectW (⊥ : o.ToType) (Subobject.mk f) = Subobject.mk f :=
    transfiniteIterate_bot largerSubobjectW (Subobject.mk f)
  let e_bot : (functorW (Subobject.mk f) o.ToType).obj ⊥ ≅ X :=
    Subobject.isoOfEq _ _ hbot_eq ≪≫ Subobject.underlyingIso f
  let e_top : (functorW (Subobject.mk f) o.ToType).obj j ≅ Y :=
    @asIso _ _ _ _ t.arrow htiso
  refine Arrow.isoMk e_bot e_top ?_
  change ((Subobject.isoOfEq _ _ hbot_eq).hom ≫ (Subobject.underlyingIso f).hom) ≫ f =
    Subobject.ofLE _ _ _ ≫ t.arrow
  rw [Subobject.ofLE_arrow, Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk,
    subobject_isoOfEq_hom_arrow]

end TransfiniteW

lemma genTrivCof_rlp : (genTrivCof (C := C)).rlp = (W (C := C)).rlp := by
  apply le_antisymm
  · intro X Y p hp A B i hi
    obtain ⟨J, _, _, _, _, ⟨h⟩⟩ := exists_transfiniteCompositionOfShape_W i hi
    exact MorphismProperty.transfiniteCompositionsOfShape_le_llp_rlp _ _ _ h.mem _ (by simpa)
  · exact MorphismProperty.antitone_rlp genTrivCof_le_W

lemma llp_rlp_W : (W (C := C)).rlp.llp = W (C := C) := by
  refine le_antisymm ?_ (MorphismProperty.le_llp_rlp _)
  rw [← genTrivCof_rlp, MorphismProperty.llp_rlp_of_hasSmallObjectArgument]
  trans (MorphismProperty.transfiniteCompositions.{0}
      (MorphismProperty.coproducts.{0} (W (C := C))).pushouts).retracts
  · apply MorphismProperty.retracts_monotone
    apply MorphismProperty.transfiniteCompositions_monotone
    apply MorphismProperty.pushouts_monotone
    apply MorphismProperty.coproducts_monotone
    exact genTrivCof_le_W
  · simp

instance hasFunctorialFactorization_W :
    MorphismProperty.HasFunctorialFactorization (W (C := C)) (W (C := C)).rlp := by
  rw [← genTrivCof_rlp, ← llp_rlp_W, ← genTrivCof_rlp]
  infer_instance

theorem exists_kInjective_resolution (K : CochainComplex C ℤ) :
    ∃ (J : CochainComplex C ℤ) (j : K ⟶ J), QuasiIso j ∧ J.IsKInjective := by
  let fac := (MorphismProperty.functorialFactorizationData (W (C := C)) (W (C := C)).rlp).factorizationData
    (0 : K ⟶ 0)
  have hj : QuasiIso fac.i := fac.hi.2
  have hp : (W (C := C)).rlp (0 : fac.Z ⟶ 0) := by
    have heq : fac.p = 0 := (isZero_zero _).eq_of_tgt fac.p 0
    rw [← heq]
    exact fac.hp
  exact ⟨fac.Z, fac.i, hj, isKInjective_of_rlp_W hp⟩

end SmallObjectKInjective

end
end OMA.H4Part3

theorem OMA.solution : OMA.R_mo_450420_R1.H4 := by
  intro T S h
  refine ⟨fun K n => OMA.H4Part1.part1 h K n,
    fun B hB => OMA.H4Part2.part2 h B hB,
    fun K => @OMA.H4Part3.exists_kInjective_resolution (OMA.S_mo_450420.AbSh T)
      inferInstance inferInstance inferInstance
      (((OMA.S_mo_450420.inverseImage h).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)⟩
