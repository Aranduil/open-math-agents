import OMAStatements.S_mo_497189

-- Cosheaves have enough projectives?  A counterexample on the sequential fan.
-- Credit: @AgenticEdge-CA

noncomputable section
open CategoryTheory TopologicalSpace OMA.S_mo_497189 Filter Set Function
universe u
namespace FanExample

inductive Fan : Type u
  | tip
  | pt (i n : ℕ)

open Fan

instance : TopologicalSpace Fan where
  IsOpen s := tip ∈ s → ∀ i, ∀ᶠ n in atTop, pt i n ∈ s
  isOpen_univ _ _ := .of_forall fun _ => trivial
  isOpen_inter _ _ hs ht h i := (hs h.1 i).and (ht h.2 i)
  isOpen_sUnion _ hS := fun ⟨s, hs, h⟩ i => (hS s hs h i).mono fun _ h => ⟨s, hs, h⟩

abbrev K := ULift.{u} (ZMod 2)
abbrev O := Opens Fan.{u}
abbrev C := CosheafCat Fan.{u} K.{u}

-- The parameter none gives just the tip. The parameter some i adds the i-th spoke.
def point (a : Option ℕ) : Option ℕ → Option Fan
  | none => some tip
  | some n => a.map (pt · n)

def allowed (a : Option ℕ) (U : O) : Set (Option ℕ) := {t | ∃ y ∈ point a t, y ∈ U}

def sections (a : Option ℕ) (U : O.{u}) : Submodule K.{u} (Option ℕ → K) where
  carrier := {f | f.support ⊆ allowed a U ∧ ∀ j ∈ a, ∀ᶠ n in atTop, f (some n) = f none}
  zero_mem' := ⟨by simp, fun _ _ => by simp⟩
  add_mem' hf hg := ⟨(support_add _ _).trans (union_subset hf.1 hg.1),
    fun j h => (hf.2 j h).mp ((hg.2 j h).mono fun _ h k => congr($k + $h))⟩
  smul_mem' c _ hf := ⟨(support_const_smul_subset c _).trans hf.1,
    fun j h => (hf.2 j h).mono fun _ h => congr(c • $h)⟩

def inc {a : Option ℕ} {U V : O} (h : U ≤ V) : sections a U →ₗ[K] sections a V :=
  Submodule.inclusion fun _ hf => ⟨fun _ e => let ⟨y, k, m⟩ := hf.1 e; ⟨y, k, h m⟩, hf.2⟩

def diagram (a : Option ℕ) : O.{u} ⥤ ModuleCat.{u} K.{u} where
  obj U := .of K (sections a U)
  map f := ModuleCat.ofHom (inc f.le)

variable {ι : Type u} (a : Option ℕ) (U : ι → O.{u})

-- Assign each coordinate to a member of the cover, favoring a fixed
-- neighborhood of the tip on the tail.
lemma assign :
    ∃ p : Option ℕ → Option ι,
      (∀ t ∈ allowed a (iSup U), ∃ i, p t = some i ∧ t ∈ allowed a (U i)) ∧
      ∀ x : sections a (iSup U), ∀ᶠ n in atTop, x.1 (some n) ≠ 0 → p (some n) = p none := by
  classical
  let q t := if h : ∃ i, t ∈ allowed a (U i) then some h.choose else none
  have hq t (h : t ∈ allowed a (iSup U)) : ∃ i, q t = some i ∧ t ∈ allowed a (U i) := by
    obtain ⟨y, e, h⟩ := h
    obtain ⟨i, h⟩ := Opens.mem_iSup.1 h
    have k : ∃ i, t ∈ allowed a (U i) := ⟨i, y, e, h⟩
    exact ⟨_, dif_pos k, k.choose_spec⟩
  let p t := if ∃ i ∈ q none, t ∈ allowed a (U i) then q none else q t
  refine ⟨p, fun t h => ?_, fun x => ?_⟩
  · unfold p
    split
    · assumption
    · exact hq t h
  cases a with
  | none => exact .of_forall fun n h => let ⟨_, e, _⟩ := x.2.1 h; nomatch e
  | some j =>
    by_cases h : x.1 none = 0
    · exact (x.2.2 j rfl).mono fun _ e k => absurd (e.trans h) k
    · obtain ⟨i, hi, _, ⟨⟩, k⟩ := hq none (x.2.1 h)
      refine ((U i).2 k j).mono fun n hn _ => ?_
      simp only [p, ite_self]
      exact if_pos ⟨i, hi, _, rfl, hn⟩

lemma partition :
    ∃ D : ∀ i, sections a (iSup U) →ₗ[K] sections a (U i),
      (∀ x, {i | D i x ≠ 0}.Finite) ∧ (∀ x t, ∑ᶠ i, (D i x).1 t = x.1 t) ∧
      ∀ i x, (D i x).1.support ⊆ x.1.support := by
  classical
  obtain ⟨p, hp, htail⟩ := assign a U
  let χ i t : K := if p t = some i then 1 else 0
  have hχ i t (v : K) (h : χ i t * v ≠ 0) : p t = some i ∧ v ≠ 0 :=
    ⟨(ite_ne_right_iff.1 (left_ne_zero_of_mul h)).1, right_ne_zero_of_mul h⟩
  have hcut i (x : sections a (iSup U)) : χ i * x.1 ∈ sections a (U i) := by
    refine ⟨fun t ht => ?_, fun j h => ?_⟩
    · obtain ⟨e, ht⟩ := hχ i t _ ht
      obtain ⟨k, hk, h⟩ := hp t (x.2.1 ht)
      cases e.symm.trans hk
      exact h
    · filter_upwards [x.2.2 j h, htail x] with n e h
      by_cases k : x.1 none = 0
      · simp [e, k]
      · simp [χ, e, h (e ▸ k)]
  refine ⟨fun i => (LinearMap.mulLeft K (χ i) ∘ₗ Submodule.subtype _).codRestrict _ (hcut i),
    fun x => ?_, fun x t => ?_, fun i x t h => (hχ i t _ h).2⟩
  · obtain ⟨m, hm⟩ := eventually_atTop.1 (htail x)
    refine ((((finite_Iio m).image (p ∘ some)).insert (p none)).preimage
      (Option.some_injective _).injOn).subset fun i hi => ?_
    obtain ⟨t, ht⟩ := ne_iff.1 (Subtype.coe_ne_coe.2 hi)
    obtain ⟨e, ht⟩ := hχ i t _ ht
    rw [mem_preimage, ← e]
    rcases t with _ | n
    · exact .inl rfl
    · rcases lt_or_ge n m with h | h
      · exact .inr ⟨n, h, rfl⟩
      · exact .inl (hm n h ht)
  · change ∑ᶠ i, χ i t * x.1 t = x.1 t
    by_cases h : x.1 t = 0
    · simp [h]
    · obtain ⟨i, hi, _⟩ := hp t (x.2.1 h)
      rw [finsum_eq_single _ i fun j hj => by simp [χ, hi, hj.symm]]
      simp [χ, hi]

lemma glue (B : ModuleCat K)
    (f : ∀ i, sections a (U i) →ₗ[K] B)
    (hf : ∀ i j (z : sections a (U i ⊓ U j)), f i (inc inf_le_left z) = f j (inc inf_le_right z)) :
    ∃! g : sections a (iSup U) →ₗ[K] B, ∀ i x, g (inc (le_iSup U i) x) = f i x := by
  obtain ⟨D, fin, sum, supp⟩ := partition a U
  have small x : (support fun i => f i (D i x)).Finite :=
    (fin x).subset fun i hi h => hi (by simp [h])
  have key {W} x (v : ι → sections a W) (h : ∀ i, (v i).1 = (D i x).1) :
      v.support.Finite ∧ (∑ᶠ i, v i).1 = x.1 := by
    have hv : v.support.Finite :=
      (fin x).subset fun i hi k => hi (Subtype.ext ((h i).trans congr(Subtype.val $k)))
    refine ⟨hv, funext fun t => (map_finsum (.proj t ∘ₗ Submodule.subtype _) hv).trans ?_⟩
    simp [h, sum]
  let g : sections a (iSup U) →ₗ[K] B :=
    { toFun := fun x => ∑ᶠ i, f i (D i x)
      map_add' := fun x y => by
        simp only [map_add]
        exact finsum_add_distrib (small x) (small y)
      map_smul' := fun c x => (finsum_congr fun i => by
        erw [(D i).map_smul, (f i).map_smul]).trans (smul_finsum' c (small x)).symm }
  refine ⟨g, fun i x => ?_, fun g' hg => LinearMap.ext fun x => ?_⟩
  · have hz j : (D j (inc (le_iSup U i) x)).1 ∈ sections a (U i ⊓ U j) :=
      ⟨fun t ht => let ⟨y, e, h⟩ := x.2.1 (supp _ _ ht); let ⟨_, e', k⟩ := (D j _).2.1 ht
        ⟨y, e, h, Option.mem_unique e' e ▸ k⟩, (D j _).2.2⟩
    obtain ⟨hv, e⟩ := key _ (fun j => inc inf_le_left ⟨_, hz j⟩) fun _ => rfl
    exact (finsum_congr fun j => (hf i j ⟨_, hz j⟩).symm).trans
      ((map_finsum (f i) hv).symm.trans (congrArg _ (Subtype.ext e)))
  · obtain ⟨hv, e⟩ := key x (fun i => inc (le_iSup U i) (D i x)) fun _ => rfl
    exact (congrArg g' (Subtype.ext e).symm).trans
      ((map_finsum g' hv).trans (finsum_congr fun i => hg i _))

lemma isCosheaf (a : Option ℕ) : IsCosheaf (diagram a) := fun B =>
  (isSheaf_iff_isSheaf_of_type _ _).1 <|
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types (X := .of Fan) _).2 fun ι U s h => by
    obtain ⟨g, hg, uniq⟩ := glue a U B.unop (fun i => (s i).unop.hom)
      fun i j z => congr(Quiver.Hom.unop $(h i j) z)
    exact ⟨(ModuleCat.ofHom g).op,
      fun i => Quiver.Hom.unop_inj (ModuleCat.hom_ext (LinearMap.ext (hg i))),
      fun t ht => Quiver.Hom.unop_inj (ModuleCat.hom_ext (uniq _ fun i x =>
        congr(Quiver.Hom.unop $(ht i) x)))⟩

def sheaf (a : Option ℕ) : C := ⟨diagram a, isCosheaf a⟩

-- Projection onto the value at the tip.
def project (i : ℕ) (U : O) : sections (some i) U →ₗ[K] sections none U :=
  (LinearMap.single K (fun _ => K) none ∘ₗ .proj none ∘ₗ Submodule.subtype _).codRestrict _
    fun x => ⟨fun t e => by
      obtain rfl : t = none := by_contra fun k => e (Pi.single_eq_of_ne k _)
      exact x.2.1 e, fun _ => nofun⟩

lemma tip_ext {U : O} {x y : sections none U} (h : x.1 none = y.1 none) : x = y := by
  have z (w : sections none U) n : w.1 (some n) = 0 :=
    by_contra fun e => let ⟨_, k, _⟩ := w.2.1 e; nomatch k
  exact Subtype.ext (funext fun t => by cases t <;> simp [h, z])

lemma proj_surj (i : ℕ) (U : O) : Surjective (project i U) := fun x => by
  refine ⟨⟨(allowed (some i) U).indicator fun _ => x.1 none, support_indicator_subset,
    fun _ _ => ?_⟩, tip_ext (indicator_apply_eq_self.2 fun h => by_contra fun e => h (x.2.1 e))⟩
  by_cases h : x.1 none = 0
  · simp [h]
  · obtain ⟨_, ⟨⟩, hu⟩ := x.2.1 h
    exact (U.2 hu i).mono fun n (hn : _ ∈ U) => by simp [allowed, point, hn, hu]

def onto (i : ℕ) : sheaf (some i) ⟶ sheaf none :=
  ObjectProperty.homMk { app := fun U => ModuleCat.ofHom (project i U) }

instance (i : ℕ) : Epi (onto i) where
  left_cancellation g h e := by
    ext U x
    obtain ⟨y, rfl⟩ := proj_surj i U x
    exact congr(($e).hom.app U y)

-- Leave out one selected point on every spoke from k onwards.
def window (n : ℕ → ℕ) (k : ℕ) : O :=
  ⟨{t | ∀ i ≥ k, t ≠ pt i (n i)}, fun _ i => (eventually_gt_atTop (n i)).mono fun _ h _ _ e => by
    cases e
    exact h.false⟩

-- Images of the members of the windows generate the global module.
lemma diag {P : C} (L : ∀ i, P ⟶ sheaf (some i)) (n : ℕ → ℕ) (x : P.obj.obj ⊤) :
    ∀ᶠ i in atTop, ((L i).hom.app ⊤ x).1 (some (n i)) = 0 := by
  let g : (ℕ → K) →ₗ[K] Germ atTop K := { Germ.coeAddHom atTop with map_smul' := fun _ _ => rfl }
  let r := g ∘ₗ LinearMap.pi fun i =>
    .proj (some (n i)) ∘ₗ Submodule.subtype _ ∘ₗ ((L i).hom.app ⊤).hom
  have e : ModuleCat.ofHom r = 0 := by
    refine Quiver.Hom.op_inj <| Presheaf.IsSheaf.hom_ext_ofArrows P.2
      (fun k => homOfLE le_top : ∀ k, window n k ⟶ ⊤) (fun t _ => ?_) fun k =>
      Quiver.Hom.unop_inj <| ModuleCat.hom_ext <| LinearMap.ext fun y =>
      Germ.coe_eq.2 <| (eventually_ge_atTop k).mono fun i h => ?_
    · match t with
      | tip => exact ⟨_, _, Sieve.ofArrows_mk _ _ 0, fun _ _ => nofun⟩
      | pt i m => exact ⟨_, _, Sieve.ofArrows_mk _ _ (i + 1), fun _ _ e => by cases e; omega⟩
    · refine congr(($(NatTrans.naturality_apply (L i).hom _ y)).1 (some (n i))).trans
        (by_contra fun hz => ?_)
      obtain ⟨_, ⟨⟩, m⟩ := ((L i).hom.app _ y).2.1 hz
      exact m i h rfl
  exact Germ.coe_eq.1 congr(($e).hom x)

-- Every lift to a spoke eventually has the prescribed value. Selecting
-- one such coordinate per spoke and applying the cover forces it to be zero.
lemma no_presentation : ¬ EnoughProjectives C := by
  intro h
  obtain ⟨p⟩ := h.presentation (sheaf none)
  have e : p.f = 0 := by
    ext U x
    let j : U ⟶ ⊤ := homOfLE le_top
    let y := p.p.obj.map j x
    let L i := Projective.factorThru p.f (onto i)
    choose n hn using fun i => (((L i).hom.app ⊤ y).2.2 i rfl).exists
    obtain ⟨i, hi⟩ := (diag L n y).exists
    refine tip_ext (congr(($(NatTrans.naturality_apply p.f.hom j x)).1 none).symm.trans ?_)
    exact congr((($(Projective.factorThru_comp p.f (onto i))).hom.app ⊤ y).1 none).symm.trans
      ((hn i).symm.trans hi)
  have k : 𝟙 (sheaf none) = 0 := (cancel_epi p.f).1 (by simp [e])
  exact one_ne_zero (α := K) congr((($k).hom.app ⊤ (project 0 ⊤
    ⟨1, fun t _ => by cases t <;> exact ⟨_, rfl, trivial⟩, fun _ _ => by simp⟩)).1 none)

end FanExample
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497189.main) := by
  intro h
  exact FanExample.no_presentation (h FanExample.Fan FanExample.K)
