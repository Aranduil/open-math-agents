import OMAStatements.S_mo_311170

/-
Crux. For every affine scheme S, monoid object G of Over S with affine
underlying scheme, object T of Over S, commutative rings B and D, ring
homomorphisms r : Γ(T, ⊤) → B and q : B → D with (ker q)² = 0, and maps
f g : T ⟶ G over S with q ∘ r ∘ f* = q ∘ r ∘ 1* and the same for g,
  r((f * g)*(x)) = r(f*(x)) + r(g*(x)) - r(1*(x))  for all x : Γ(G, ⊤).
Here 1 is the identity point of G over T, and a star denotes pullback on
global sections of the underlying schemes. Applied to the identity map of the
base-changed group, induction on m then shows that
r((f^m)*(x)) = m * (r(f*(x)) - r(1*(x))) + r(1*(x)).
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonObj
open CartesianMonoidalCategory
open OMA.S_mo_311170
open scoped CategoryTheory.Obj

universe u

private def addSubHom {A B : CommRingCat.{u}} (f g e : A ⟶ B)
    (h : ∀ x y, (f x - e x) * (g y - e y) = 0) : A ⟶ B :=
  CommRingCat.ofHom
    { toFun := fun x => f x + g x - e x
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun x y => by simp only [map_add]; abel
      map_mul' := fun x y => by
        simp only [map_mul]
        linear_combination -(h x y) - (h y x) }

private def overApp {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) :
    Γ(Y.left, ⊤) ⟶ Γ(X.left, ⊤) := f.left.appTop

private lemma overApp_mul_firstOrder {S : Scheme.{u}} [IsAffine S]
    {G T : Over S} [MonObj G] [IsAffine G.left]
    {B D : CommRingCat.{u}} (r : Γ(T.left, ⊤) ⟶ B) (q : B ⟶ D)
    (hq : (RingHom.ker q.hom)^2 ≤ ⊥) (f g : T ⟶ G)
    (hf : overApp f ≫ r ≫ q = overApp (1 : T ⟶ G) ≫ r ≫ q)
    (hg : overApp g ≫ r ≫ q = overApp (1 : T ⟶ G) ≫ r ≫ q) (x : Γ(G.left, ⊤)) :
    r (overApp (f * g) x) = r (overApp f x) + r (overApp g x) - r (overApp (1 : T ⟶ G) x) := by
  have hP : IsPushout G.hom.appTop G.hom.appTop (overApp (fst G G)) (overApp (snd G G)) :=
    isPushout_appTop_of_isPullback (IsPullback.of_hasPullback G.hom G.hom)
  have p₁ (s t : T ⟶ G) : overApp (fst G G) ≫ overApp (lift s t) = overApp s :=
    congrArg overApp (lift_fst s t)
  have p₂ (s t : T ⟶ G) : overApp (snd G G) ≫ overApp (lift s t) = overApp t :=
    congrArg overApp (lift_snd s t)
  let a (s t : T ⟶ G) := overApp (lift s t) ≫ r
  have key (s t s' t' : T ⟶ G) (hs : overApp s ≫ r ≫ q = overApp s' ≫ r ≫ q)
      (ht : overApp t ≫ r ≫ q = overApp t' ≫ r ≫ q) : a s t ≫ q = a s' t' ≫ q := by
    apply hP.hom_ext <;> simp only [a, Category.assoc, reassoc_of% p₁, reassoc_of% p₂] <;>
      assumption
  -- The two lifts with an identity coordinate give the two linear terms.
  have hc : a f g = addSubHom (a f 1) (a 1 g) (a 1 1) (fun x y =>
      hq (sq (RingHom.ker q.hom) ▸ Ideal.mul_mem_mul
        ((RingHom.sub_mem_ker_iff _).mpr (ConcreteCategory.congr_hom (key f 1 1 1 hf rfl) x))
        ((RingHom.sub_mem_ker_iff _).mpr (ConcreteCategory.congr_hom (key 1 g 1 1 rfl hg) y)))) := by
    apply hP.hom_ext <;> ext z <;>
      change _ = (_ ≫ a f 1) z + (_ ≫ a 1 g) z - (_ ≫ a 1 1) z <;>
      simp only [a, reassoc_of% p₁, reassoc_of% p₂, add_sub_cancel_right, add_sub_cancel_left]
  simpa only [_root_.mul_one, _root_.one_mul] using
    (show r (overApp (f * g) x) = r (overApp (f * 1) x) + r (overApp (1 * g) x) -
        r (overApp (1 * 1 : T ⟶ G) x) from
      ConcreteCategory.congr_hom hc (overApp (MonObj.mul (X := G)) x))

private abbrev grpHom {S : Scheme.{u}} {G H : CommGrp (Over S)} (f : G ⟶ H) :
    G.X ⟶ H.X := f.hom.hom.hom

variable {S V : Scheme.{u}} (v : V ⟶ S) {G H : CommGrp (Over S)} (f : G ⟶ H)

private lemma augmentation_comap : augmentationIdeal v H =
    (augmentationIdeal v G).comap (overApp ((Over.pullback v).map (grpHom f))).hom := by
  haveI := f.hom.hom.isMonHom_hom
  have h : (unitOver G).left ≫ (grpHom f).left = (unitOver H).left :=
    congrArg (·.left) (MonObj.one_comp (X := Over.mk (𝟙 S)) (grpHom f))
  have hn : baseChangeUnit v G ≫ ((Over.pullback v).map (grpHom f)).left =
      baseChangeUnit v H := by
    apply pullback.hom_ext <;>
      simp [baseChangeUnit, h, pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_snd]
  rw [augmentationIdeal, augmentationIdeal, ← hn]
  rfl

private lemma cotangent_on_rep (x : augmentationIdeal v H) :
    cotangentMap v f ((augmentationIdeal v H).toCotangent x) =
      (augmentationIdeal v G).toCotangent
        ⟨overApp ((Over.pullback v).map (grpHom f)) x.1, (augmentation_comap v f).le x.2⟩ :=
  rfl

private lemma adjacent_bijective [IsAffine V] [IsAffineHom H.X.hom]
    (m : ℕ) (hm : (m : Γ(V, ⊤)) = 0)
    (h : IsPullback (grpHom f).left G.X.hom
      (multiplication H m).left (unitOver H).left) :
    Function.Bijective (cotangentMap v f) := by
  let F := Over.pullback v
  let W := F.obj H.X
  let i := F.map (grpHom f)
  let t := F.map (multiplication H m)
  let e := F.map (unitOver H)
  let s := F.map (toUnit H.X)
  let A := Γ(W.left, ⊤)
  let I := augmentationIdeal v H
  let J := augmentationIdeal v G
  let Q := CommRingCat.of (A ⧸ I ^ 2)
  let D := CommRingCat.of (A ⧸ I)
  let r : A ⟶ Q := CommRingCat.ofHom (Ideal.Quotient.mk (I ^ 2))
  let q : Q ⟶ D := CommRingCat.ofHom (Ideal.Quotient.factor (Ideal.pow_le_self two_ne_zero))
  have hq : (RingHom.ker q.hom)^2 ≤ ⊥ := by
    rw [show RingHom.ker q.hom = _ from Ideal.Quotient.factor_ker (Ideal.pow_le_self two_ne_zero),
      ← Ideal.map_pow, Ideal.map_quotient_self]
  haveI : IsAffine W.left := by change IsAffine (pullback H.X.hom v); infer_instance
  haveI : IsAffine (F.obj (Over.mk (𝟙 S))).left := by
    change IsAffine (pullback (𝟙 S) v)
    exact IsAffine.of_isIso (pullback.snd (𝟙 S) v)
  have hV : IsPullback i.left _ t.left e.left :=
    ((IsPullback.of_map_of_faithful (Over.forget S) (g := toUnit G.X) h).map F).map (Over.forget V)
  have hP := isPushout_appTop_of_isPullback hV
  have he : e = 1 := F.map_one
  have hes : e ≫ s = 𝟙 _ := by
    rw [← F.map_comp, toUnit_unique (unitOver H ≫ toUnit _) (𝟙 _), F.map_id]
  haveI : IsClosedImmersion e.left := IsClosedImmersion.of_surjective_of_isAffine _ fun y =>
    ⟨overApp s y, congrArg (fun z => overApp z y) hes⟩
  haveI : IsClosedImmersion i.left := MorphismProperty.of_isPullback hV.flip inferInstance
  have hisurj : Function.Surjective (overApp i) :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine i.left).2
  have hI : I = RingHom.ker (overApp e).hom := by
    have h1 : e.left = pullback.snd (𝟙 S) v ≫ baseChangeUnit v H := by
      apply pullback.hom_ext <;>
        simp [e, F, baseChangeUnit, pullback.lift_fst, pullback.lift_snd, ← pullback.condition_assoc]
    change _ = RingHom.ker e.left.appTop.hom
    rw [h1]
    exact (RingHom.ker_comp_of_injective _
      (ConcreteCategory.bijective_of_isIso ((pullback.snd (𝟙 S) v).app ⊤)).1).symm
  have hred : overApp (𝟙 W) ≫ r ≫ q = overApp (1 : W ⟶ W) ≫ r ≫ q := by
    ext x
    change Ideal.Quotient.mk I x = Ideal.Quotient.mk I (overApp (1 : W ⟶ W) x)
    rw [Ideal.Quotient.eq, hI, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact congrArg (fun z => overApp z x) (show e = e ≫ (1 : W ⟶ W) by rw [he, MonObj.comp_one])
  have hmQ : (m : Q) = 0 := by
    simpa using congrArg ((pullback.snd H.X.hom v).appTop ≫ r).hom hm
  have ht : t = (𝟙 W) ^ m := by
    rw [← F.map_id]
    exact map_pow F.homMonoidHom (𝟙 H.X) m
  have hpow (n : ℕ) (x : A) : r (overApp ((𝟙 W) ^ n) x) =
      n * (r (overApp (𝟙 W) x) - r (overApp (1 : W ⟶ W) x)) + r (overApp (1 : W ⟶ W) x) := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, overApp_mul_firstOrder r q hq _ _ ?_ hred, ih, Nat.cast_succ]
      · ring
      · ext y
        have : q (r (overApp (𝟙 W) y)) = q (r (overApp (1 : W ⟶ W) y)) :=
          ConcreteCategory.congr_hom hred y
        simp [ih, this]
  have htr : overApp t ≫ r = overApp e ≫ overApp s ≫ r := by
    ext x
    change r (overApp t x) = r (overApp (s ≫ e) x)
    rw [ht, hpow, hmQ, zero_mul, zero_add, he, MonObj.comp_one]
  -- The quotient by the square of the augmentation ideal factors through the kernel.
  have hker : RingHom.ker (overApp i).hom ≤ I ^ 2 := fun x (hx : overApp i x = 0) => by
    have hd : hP.desc r (overApp s ≫ r) htr (overApp i x) = r x :=
      ConcreteCategory.congr_hom (hP.inl_desc _ _ htr) x
    rw [hx, map_zero] at hd
    exact Ideal.Quotient.eq_zero_iff_mem.mp hd.symm
  have hmap : I.map (overApp i).hom = J :=
    (congrArg (Ideal.map (overApp i).hom) (augmentation_comap v f)).trans
      (Ideal.map_comap_of_surjective _ hisurj _)
  refine ⟨fun x y hxy => ?_, fun x => ?_⟩
  · obtain ⟨a, rfl⟩ := I.toCotangent_surjective x
    obtain ⟨b, rfl⟩ := I.toCotangent_surjective y
    have hab : overApp i a.1 - overApp i b.1 ∈ J ^ 2 := J.toCotangent_eq.mp
      ((cotangent_on_rep v f a).symm.trans (hxy.trans (cotangent_on_rep v f b)))
    rw [← hmap, ← Ideal.map_pow] at hab
    rw [I.toCotangent_eq, ← sup_eq_left.mpr hker, ← Ideal.comap_map_of_surjective' _ hisurj,
      Ideal.mem_comap, map_sub]
    exact hab
  · obtain ⟨y, rfl⟩ := J.toCotangent_surjective x
    obtain ⟨z, hz⟩ := hisurj y.1
    have hzI : z ∈ I := (augmentation_comap v f).ge (show overApp i z ∈ J from hz ▸ y.2)
    exact ⟨I.toCotangent ⟨z, hzI⟩,
      (cotangent_on_rep v f _).trans (congrArg _ (Subtype.ext hz))⟩

private lemma cotangent_id_apply (x : (augmentationIdeal v G).Cotangent) :
    cotangentMap v (𝟙 G) x = x := by
  obtain ⟨y, rfl⟩ := (augmentationIdeal v G).toCotangent_surjective x
  exact (cotangent_on_rep v _ y).trans (congrArg _
    (Subtype.ext (congrArg (fun z => overApp z y.1) ((Over.pullback v).map_id _))))

private lemma cotangent_comp_apply {K : CommGrp (Over S)} (g : H ⟶ K)
    (x : (augmentationIdeal v K).Cotangent) :
    cotangentMap v (f ≫ g) x = cotangentMap v f (cotangentMap v g x) := by
  obtain ⟨y, rfl⟩ := (augmentationIdeal v K).toCotangent_surjective x
  simp only [cotangent_on_rep]
  exact congrArg _ (Subtype.ext
    (congrArg (fun z => overApp z y.1) ((Over.pullback v).map_comp (grpHom f) (grpHom g))))

theorem OMA.solution : type_of% @OMA.S_mo_311170.main := by
  intro p _hp S _hnil X U hU N hN k l hk hkl
  letI : IsAffine U.toScheme := hU
  have hm (n : ℕ) (hn : N ≤ n) : ((p ^ n : ℕ) : Γ(U, ⊤)) = 0 := by
    rw [Nat.cast_pow]
    exact pow_eq_zero_of_le hn (by simpa using congrArg U.topIso.inv.hom hN)
  induction l, hkl using Nat.le_induction with
  | base =>
      rw [show homOfLE (le_refl k) = 𝟙 k from rfl, X.levels.map_id]
      convert Function.bijective_id
      exact funext (cotangent_id_apply U.ι)
  | succ n hkn ih =>
      letI := X.finite (n + 1)
      convert ih.comp (adjacent_bijective U.ι (X.levels.map (homOfLE n.le_succ))
        (p ^ n) (hm n (hk.trans hkn)) (X.kernel n))
      ext x
      rw [Function.comp_apply, ← cotangent_comp_apply, ← X.levels.map_comp]
      rfl

end
