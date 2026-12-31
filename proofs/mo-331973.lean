import OMAStatements.S_mo_331973
import Mathlib

namespace OMA.S_mo_331973

open CategoryTheory Limits Opposite TopologicalSpace TopCat.Presheaf

variable {X : TopCat.{0}} {A : Type 1} [Category.{0} A] {FA : A → A → Type} {CA : A → Type}
  [∀ a b, FunLike (FA a b) (CA a) (CA b)] [ConcreteCategory A FA]

private def restrict (F : X.Presheaf A) {V W : Opens X} (h : V ≤ W)
    (s : ToType (F.obj (op W))) : ToType (F.obj (op V)) :=
  F.map h.hom.op s

private theorem restrict_comp (F : X.Presheaf A) {U V W : Opens X} (h : U ≤ V) (k : V ≤ W)
    (s : ToType (F.obj (op W))) : restrict F h (restrict F k s) = restrict F (h.trans k) s :=
  restrict_restrict h k s

variable [HasLimits A] [(forget A).ReflectsIsomorphisms] [PreservesLimits (forget A)]

private theorem weak_iff_gluing (F : X.Presheaf A) :
    Weak X A F ↔ ∀ ⦃ι : Type⦄ (U : ι → Opens X), iSup U = ⊤ →
      ∀ sf, IsCompatible F U sf → ∃! s, ∀ i, restrict F (le_iSup U i) s = sf i := by
  refine forall₃_congr fun ι U _ => ?_
  have := reflectsLimit_of_reflectsIsomorphisms ((Pairwise.diagram U).op ⋙ F) (forget A)
  let G : X.Presheaf Type := F ⋙ forget A
  have h : Nonempty (IsLimit (SheafConditionEqualizerProducts.fork F U)) ↔
      Nonempty (IsLimit (G.mapCone (Pairwise.cocone U).op)) :=
    ⟨fun ⟨h⟩ => ⟨isLimitOfPreserves (forget A)
        (SheafConditionPairwiseIntersections.isLimitMapConeOfIsLimitSheafConditionFork F U h)⟩,
      fun ⟨h⟩ => ⟨SheafConditionPairwiseIntersections.isLimitSheafConditionForkOfIsLimitMapCone F U
        (isLimitOfReflects (forget A) h)⟩⟩
  change _ ↔ ∀ sf, IsCompatible G U sf → ∃! s, IsGluing G U sf s
  simp_rw [h, Types.isLimit_iff, isGluing_iff_pairwise]
  refine ⟨fun h _ c => h _ c.sectionPairwise.prop, fun h s hs => ?_⟩
  have he : objPairwiseOfFamily (fun i => s (op (.single i))) = s := funext fun
    | ⟨.single i⟩ => rfl
    | ⟨.pair i j⟩ => hs (op (Pairwise.Hom.left i j))
  have := h (fun i => s (op (.single i))) fun i j =>
    (hs (op (Pairwise.Hom.left i j))).trans (hs (op (Pairwise.Hom.right i j))).symm
  rwa [he] at this

private theorem weak_separated {F : X.Presheaf A} (hF : Weak X A F) {ι : Type} {U : ι → Opens X}
    (hU : iSup U = ⊤) {V : Opens X} (hV : ∀ i, U i ≤ V) (s t : ToType (F.obj (op V)))
    (h : ∀ i, restrict F (hV i) s = restrict F (hV i) t) : s = t := by
  obtain rfl : iSup U = V := le_antisymm (iSup_le hV) (hU ▸ le_top)
  obtain ⟨_, _, uniq⟩ := (weak_iff_gluing F).1 hF U hU (fun i => restrict F (hV i) s) fun i j =>
    (restrict_comp F inf_le_left (hV i) s).trans (restrict_comp F inf_le_right (hV j) s).symm
  exact (uniq s fun _ => rfl).trans (uniq t fun i => (h i).symm).symm

private def single (i : Fin 3) : Opens Three := ⟨{i}, isOpen_discrete _⟩

private def pair (i : Fin 3) : Opens Three := ⟨{j | j ≠ i}, isOpen_discrete _⟩

private theorem iSup_single : iSup single = ⊤ :=
  top_unique fun i _ => Opens.mem_iSup.2 ⟨i, rfl⟩

private theorem iSup_pair : iSup pair = ⊤ :=
  top_unique fun i _ => Opens.mem_iSup.2 ((exists_ne i).imp fun _ => Ne.symm)

private theorem pair_ne_top (i : Fin 3) : pair i ≠ ⊤ :=
  fun h => (h ▸ trivial : i ∈ pair i) rfl

private theorem single_lt_pair {i j : Fin 3} (h : i ≠ j) : single i < pair j :=
  SetLike.lt_iff_le_and_exists.2 ⟨fun _ (hk : _ = i) => hk ▸ h,
    (by decide : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ j ∧ k ≠ i) i j h⟩

private abbrev WS := (Weak Three Type).FullSubcategory

private def repr (U : Opens Three) : WS :=
  ⟨yoneda.obj U, (weak_iff_gluing _).2 fun _ _ _ sf _ =>
    ⟨homOfLE (iSup_le fun i => (sf i).le), fun _ => rfl, fun _ _ => rfl⟩⟩

private def reprMap {U V : Opens Three} (h : U ≤ V) : repr U ⟶ repr V :=
  ObjectProperty.homMk (yoneda.map h.hom)

private def sectionAt {U : Opens Three} {F : WS} (f : repr U ⟶ F) : F.obj.obj (op U) :=
  yonedaEquiv f.hom

private theorem restrict_sectionAt {U V : Opens Three} {F : WS} (h : U ≤ V)
    (f : repr V ⟶ F) : restrict F.obj h (sectionAt f) = sectionAt (reprMap h ≫ f) :=
  yonedaEquiv_naturality _ _

private def properSieve (V : Opens Three) : Sieve V where
  arrows U _ := U < V
  downward_closed h g := g.le.trans_lt h

private def properSub (V : Opens Three) (hV : V ≠ ⊤) : WS :=
  ⟨(properSieve V).functor, (weak_iff_gluing _).2 fun _ _ hU sf _ =>
    (hV (top_unique (hU ▸ iSup_le fun i => (sf i).1.le))).elim⟩

private def properIncl (V : Opens Three) (hV : V ≠ ⊤) : properSub V hV ⟶ repr V :=
  ObjectProperty.homMk (properSieve V).functorInclusion

private instance (V : Opens Three) (hV : V ≠ ⊤) : Mono (properIncl V hV) :=
  (ObjectProperty.ι _).mono_of_mono_map (inferInstanceAs (Mono (properSieve V).functorInclusion))

private def truthSection (c : Subobject.Classifier WS) (U : Opens Three) : c.Ω.obj.obj (op U) :=
  sectionAt (c.χ₀ (repr U) ≫ c.truth)

private theorem sectionAt_truth (c : Subobject.Classifier WS) {U : Opens Three} {F : WS}
    (f : repr U ⟶ F) (g : F ⟶ c.Ω₀) : sectionAt (f ≫ g ≫ c.truth) = truthSection c U := by
  rw [← Category.assoc, truthSection, Subsingleton.elim (f ≫ g) (c.χ₀ _)]

private theorem truth_restrict (c : Subobject.Classifier WS) {U V : Opens Three} (h : U ≤ V) :
    restrict c.Ω.obj h (truthSection c V) = truthSection c U :=
  (restrict_sectionAt _ _).trans (sectionAt_truth c (reprMap h) (c.χ₀ _))

private def pairSection (c : Subobject.Classifier WS) (i : Fin 3) : c.Ω.obj.obj (op (pair i)) :=
  sectionAt (c.χ (properIncl (pair i) (pair_ne_top i)))

private theorem pair_restrict (c : Subobject.Classifier WS) {U : Opens Three} {i : Fin 3}
    (h : U < pair i) : restrict c.Ω.obj h.le (pairSection c i) = truthSection c U :=
  (restrict_sectionAt _ _).trans <| (congrArg (fun g => sectionAt
    ((ObjectProperty.homMk ((properSieve _).toFunctor h.le.hom h) :
      repr U ⟶ properSub _ (pair_ne_top i)) ≫ g))
    (c.isPullback (properIncl _ (pair_ne_top i))).w).trans (sectionAt_truth c _ _)

private theorem no_classifier : ¬ HasSubobjectClassifier WS := by
  rintro ⟨⟨c⟩⟩
  obtain ⟨s, hs, _⟩ := (weak_iff_gluing c.Ω.obj).1 c.Ω.property pair iSup_pair (pairSection c)
    fun i j => by
      obtain rfl | e := eq_or_ne i j
      · rfl
      · exact (pair_restrict c (inf_lt_left.2 fun h : pair i ≤ pair j => h e.symm rfl)).trans
          (pair_restrict c (inf_lt_right.2 fun h : pair j ≤ pair i => h e rfl)).symm
  -- The global section has the same restriction as truth on every singleton.
  have htruth : s = truthSection c (iSup pair) :=
    weak_separated c.Ω.property iSup_single (fun _ => iSup_pair ▸ le_top) _ _ fun i => by
      obtain ⟨j, hj⟩ := exists_ne i
      have h := single_lt_pair hj.symm
      rw [truth_restrict, ← restrict_comp c.Ω.obj h.le (le_iSup pair j), hs j, pair_restrict c h]
  let m := properIncl (pair 0) (pair_ne_top 0)
  have hm : c.χ m = c.χ₀ (repr (pair 0)) ≫ c.truth :=
    InducedCategory.hom_ext <| yonedaEquiv.injective <| by
      change pairSection c 0 = truthSection c (pair 0)
      rw [← hs 0, htruth, truth_restrict]
  exact lt_irrefl _ (sectionAt ((c.isPullback m).lift (𝟙 _) (c.χ₀ _) (by simpa using hm))).2

private abbrev WA := (Weak Three AddCommGrpCat.{0}).FullSubcategory

private theorem pair_eq_zero {H : WA} (d : ToType (H.obj.obj (op (pair 2))))
    (h : ∀ i (hi : i ≠ 2), restrict H.obj (single_lt_pair hi).le d = 0) : d = 0 := by
  have hb {U : Opens Three} (hU : U ≤ single 2) (k : U ≤ pair 2) : restrict H.obj k d = 0 :=
    (restrict_comp H.obj (fun _ hx => (k hx (hU hx)).elim : U ≤ single 0)
      (single_lt_pair (by decide)).le d).symm.trans ((congrArg _ (h 0 (by decide))).trans (map_zero _))
  let V : Bool → Opens Three := (cond · (pair 2) (single 2))
  have hV : iSup V = ⊤ :=
    top_unique fun i _ => Opens.mem_iSup.2 (if h : i = 2 then ⟨false, h⟩ else ⟨true, h⟩)
  -- Glue on the pair and its complement, then detect zero on the singleton cover.
  obtain ⟨s, hs, _⟩ := (weak_iff_gluing H.obj).1 H.property V hV (fun | false => 0 | true => d) (by
    rintro (_ | _) (_ | _)
    · rfl
    · exact (map_zero _).trans (hb inf_le_left inf_le_right).symm
    · exact (hb inf_le_right inf_le_left).trans (map_zero _).symm
    · rfl)
  have hz : s = 0 := weak_separated H.property iSup_single (fun _ => hV ▸ le_top) s 0 fun i => by
    refine Eq.trans ?_ (map_zero _).symm
    obtain rfl | hi := eq_or_ne i 2
    · exact hs false
    · exact (restrict_comp H.obj (single_lt_pair hi).le (le_iSup V true) s).symm.trans
        ((congrArg _ (hs true)).trans (h i hi))
  exact (hs true).symm.trans (hz ▸ map_zero _)

-- The restriction maps of a supported presheaf are subgroup inclusions.
private def supportGroup (p : Opens Three → Prop) (U : Opens Three) : AddSubgroup (ZMod 2) :=
  ⨆ _ : p U, ⊤

private theorem supportGroup_le {p q : Opens Three → Prop} {U V : Opens Three}
    (h : p U → q V) : supportGroup p U ≤ supportGroup q V :=
  iSup_mono' fun hp => ⟨h hp, le_rfl⟩

private theorem supportGroup_zero {p : Opens Three → Prop} {U : Opens Three}
    (h : ¬ p U) (x : supportGroup p U) : (x : ZMod 2) = 0 :=
  (iSup_neg h : supportGroup p U = ⊥).le x.2

private def supported (p : Opens Three → Prop) (closed : Antitone p)
    (bound : ∀ U, p U → (2 : Fin 3) ∉ U) : WA :=
  ⟨{ obj := fun U => .of (supportGroup p U.unop)
     map := fun f => AddCommGrpCat.ofHom
       (AddSubgroup.inclusion (supportGroup_le (closed f.unop.le))) },
    (weak_iff_gluing _).2 fun _ U hU sf hc => by
      obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (hU ▸ trivial : (2 : Fin 3) ∈ iSup U)
      have hz (i) : sf i = 0 := Subtype.ext <|
        (congrArg Subtype.val (hc i j)).trans (supportGroup_zero (fun h => bound _ h hj) (sf j))
      exact ⟨0, fun i => (map_zero _).trans (hz i).symm,
        fun s _ => Subtype.ext (supportGroup_zero (fun h => bound _ h (hU ▸ trivial)) s)⟩⟩

private def smallGroup : WA :=
  supported (· < pair 2) (fun _ _ => lt_of_le_of_lt) fun _ h hj => h.le hj rfl

private def largeGroup : WA :=
  supported (· ≤ pair 2) (fun _ _ => le_trans) fun _ h hj => h hj rfl

private def groupIncl : smallGroup ⟶ largeGroup :=
  ObjectProperty.homMk
    { app := fun _ => AddCommGrpCat.ofHom (AddSubgroup.inclusion (supportGroup_le le_of_lt)) }

private instance : Mono groupIncl :=
  have this (U) : Mono (groupIncl.hom.app U) :=
    (AddCommGrpCat.mono_iff_injective _).2 fun _ _ h => Subtype.ext (congrArg Subtype.val h :)
  (ObjectProperty.ι _).mono_of_mono_map (NatTrans.mono_of_mono_app groupIncl.hom)

private instance : Epi groupIncl := by
  refine Preadditive.epi_of_cancel_zero _ fun g e => ?_
  have other (U : Opens Three) (hU : U ≠ pair 2) (x : ToType (largeGroup.obj.obj (op U))) :
      g.hom.app (op U) x = 0 :=
    congr($(e).hom.app (op U) ⟨x.1, supportGroup_le (fun h => lt_of_le_of_ne h hU) x.2⟩)
  ext U x
  obtain rfl | h := eq_or_ne U (pair 2)
  · exact pair_eq_zero _ fun i hi =>
      (g.hom.naturality_apply _ _).symm.trans (other _ (single_lt_pair hi).ne _)
  · exact other U h x

private theorem balanced_of_abelian {C : Type*} [Category* C] [Abelian C] : Balanced C :=
  inferInstance

theorem main_proof : ¬ HasSubobjectClassifier WS ∧ IsEmpty (Abelian WA) := by
  refine ⟨no_classifier, ⟨fun h => ?_⟩⟩
  have := @balanced_of_abelian WA _ h
  have := isIso_of_mono_of_epi groupIncl
  obtain ⟨x, hx⟩ := (AddCommGrpCat.epi_iff_surjective (groupIncl.hom.app (op (pair 2)))).1
    inferInstance ⟨1, le_iSup (α := AddSubgroup (ZMod 2)) (fun _ => ⊤) (le_rfl : pair 2 ≤ pair 2)
      trivial⟩
  exact one_ne_zero ((congrArg Subtype.val hx).symm.trans (supportGroup_zero (lt_irrefl _) x))

end OMA.S_mo_331973

theorem OMA.solution : type_of% @OMA.S_mo_331973.main := OMA.S_mo_331973.main_proof
