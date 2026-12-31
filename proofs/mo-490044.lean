import OMAStatements.S_mo_490044
import Mathlib
-- Credit: @pankajarm

namespace X114W5
open OMA.S_mo_490044

theorem castHom_heq (C : SmallCat) {X Y X' Y' : C.Obj} (hX : X = X') (hY : Y = Y')
    (f : C.Hom X Y) : HEq (C.castHom hX hY f) f := by subst hX; subst hY; rfl

theorem heq_of_cast {C : SmallCat} {X Y X' Y' : C.Obj} {hX : X = X'} {hY : Y = Y'}
    {f : C.Hom X Y} {g : C.Hom X' Y'} (h : C.castHom hX hY f = g) : HEq f g :=
  (castHom_heq C hX hY f).symm.trans (heq_of_eq h)

theorem castObj1_heq (K : StrictTwoCat) {A B A' B' : K.Obj} (hA : A = A') (hB : B = B')
    (f : (K.HomCat A B).Obj) : HEq (K.castObj1 hA hB f) f := by subst hA; subst hB; rfl

theorem comp1_heq (K : StrictTwoCat) {a a' b b' c c' : K.Obj} (ha : a = a') (hb : b = b')
    (hc : c = c') {g : (K.HomCat b c).Obj} {g' : (K.HomCat b' c').Obj}
    {f : (K.HomCat a b).Obj} {f' : (K.HomCat a' b').Obj}
    (hg : HEq g g') (hf : HEq f f') : HEq (K.comp1 g f) (K.comp1 g' f') := by
  subst ha hb hc; cases hg; cases hf; rfl

theorem id1_heq (K : StrictTwoCat) {a a' : K.Obj} (ha : a = a') : HEq (K.id1 a) (K.id1 a') := by
  subst ha; rfl

theorem wR_heq (K : StrictTwoCat) {A B C : K.Obj} {g g' g2 g2' : (K.HomCat B C).Obj}
    (h1 : g = g2) (h2 : g' = g2') {β : (K.HomCat B C).Hom g g'} {β2 : (K.HomCat B C).Hom g2 g2'}
    (hb : HEq β β2) {f f2 : (K.HomCat A B).Obj} (hf : f = f2) :
    HEq (K.whiskerRight β f) (K.whiskerRight β2 f2) := by
  subst h1 h2 hf; cases hb; rfl

theorem map2_heq {E B : StrictTwoCat} (P : StrictTwoFunctor E B) {x y : E.Obj}
    {f g f2 g2 : (E.HomCat x y).Obj} (h1 : f = f2) (h2 : g = g2)
    {α : (E.HomCat x y).Hom f g} {α2 : (E.HomCat x y).Hom f2 g2} (h : HEq α α2) :
    HEq (P.map2 α) (P.map2 α2) := by
  subst h1 h2; cases h; rfl

theorem iso_2opc {E B : StrictTwoCat} (P : StrictTwoFunctor E B) {y y' : E.Obj}
    (k : (E.HomCat y y').Obj) (l : (E.HomCat y' y).Obj) (hlk : E.comp1 l k = E.id1 y)
    (hkl : E.comp1 k l = E.id1 y') : Is2Opcartesian P k := by
  have hPkl : B.comp1 (P.map1 k) (P.map1 l) = B.id1 (P.obj y') := by
    rw [← P.map1_comp1, hkl, P.map1_id1]
  refine ⟨?_, ?_⟩
  · intro z h w hw
    refine ⟨E.comp1 h l, ⟨?_, ?_⟩, ?_⟩
    · rw [P.map1_comp1, ← hw, B.comp1_assoc, hPkl, B.comp1_id1]
    · rw [E.comp1_assoc, hlk, E.comp1_id1]
    · rintro k1 ⟨-, hk1⟩
      rw [← hk1, E.comp1_assoc, hkl, E.comp1_id1]
  · intro z k₁ k₂ β γ hβ
    have e1 : E.comp1 (E.comp1 k₁ k) l = k₁ := by rw [E.comp1_assoc, hkl, E.comp1_id1]
    have e2 : E.comp1 (E.comp1 k₂ k) l = k₂ := by rw [E.comp1_assoc, hkl, E.comp1_id1]
    refine ⟨(E.HomCat y' z).castHom e1 e2 (E.whiskerRight β l), ⟨?_, ?_⟩, ?_⟩
    · apply eq_of_heq
      refine (map2_heq P e1.symm e2.symm (castHom_heq _ e1 e2 _)).trans ?_
      refine (heq_of_cast (P.map2_whiskerRight β l)).trans ?_
      refine (wR_heq B (P.map1_comp1 k₁ k) (P.map1_comp1 k₂ k) (heq_of_cast hβ) rfl).trans ?_
      refine (heq_of_cast (B.whiskerRight_comp1 γ (P.map1 k) (P.map1 l))).trans ?_
      refine (wR_heq B rfl rfl HEq.rfl hPkl).trans ?_
      exact heq_of_cast (B.whiskerRight_id1 γ)
    · apply eq_of_heq
      refine (wR_heq E e1.symm e2.symm (castHom_heq _ e1 e2 _) rfl).trans ?_
      refine (heq_of_cast (E.whiskerRight_comp1 β l k)).trans ?_
      refine (wR_heq E rfl rfl HEq.rfl hlk).trans ?_
      exact heq_of_cast (E.whiskerRight_id1 β)
    · rintro α' ⟨-, rfl⟩
      apply eq_of_heq
      refine HEq.trans ?_ (castHom_heq _ e1 e2 _).symm
      refine HEq.trans ?_ (heq_of_cast (E.whiskerRight_comp1 α' k l)).symm
      refine HEq.trans ?_ (wR_heq E rfl rfl HEq.rfl hkl).symm
      exact (heq_of_cast (E.whiskerRight_id1 α')).symm

theorem comp_2opc {E B : StrictTwoCat} (P : StrictTwoFunctor E B) {x y y'' : E.Obj}
    (g1 : (E.HomCat x y).Obj) (g2 : (E.HomCat y y'').Obj)
    (h1 : Is2Opcartesian P g1) (h2 : Is2Opcartesian P g2) : Is2Opcartesian P (E.comp1 g2 g1) := by
  refine ⟨?_, ?_⟩
  · intro z h w hw
    obtain ⟨k1, ⟨hk1a, hk1b⟩, hk1u⟩ := h1.1 z h (B.comp1 w (P.map1 g2))
      (by rw [B.comp1_assoc, ← P.map1_comp1, hw])
    obtain ⟨k, ⟨hka, hkb⟩, hku⟩ := h2.1 z k1 w hk1a.symm
    refine ⟨k, ⟨hka, ?_⟩, ?_⟩
    · rw [← E.comp1_assoc, hkb, hk1b]
    · rintro k' ⟨hk'a, hk'b⟩
      apply hku
      refine ⟨hk'a, ?_⟩
      apply hk1u
      refine ⟨by rw [P.map1_comp1, hk'a], ?_⟩
      rw [E.comp1_assoc, hk'b]
  · intro z k₁ k₂ β γ hβ
    have a1 := E.comp1_assoc k₁ g2 g1
    have a2 := E.comp1_assoc k₂ g2 g1
    let β' := (E.HomCat x z).castHom a1.symm a2.symm β
    let γ' := (B.HomCat (P.obj y) (P.obj z)).castHom (P.map1_comp1 k₁ g2).symm
      (P.map1_comp1 k₂ g2).symm (B.whiskerRight γ (P.map1 g2))
    have hγ' : HEq γ' (B.whiskerRight γ (P.map1 g2)) := castHom_heq _ _ _ _
    have hβ' : HEq β' β := castHom_heq _ _ _ _
    have c1 : (B.HomCat (P.obj x) (P.obj z)).castHom (P.map1_comp1 (E.comp1 k₁ g2) g1)
        (P.map1_comp1 (E.comp1 k₂ g2) g1) (P.map2 β') = B.whiskerRight γ' (P.map1 g1) := by
      apply eq_of_heq
      refine (castHom_heq _ _ _ _).trans ?_
      refine (map2_heq P a1 a2 hβ').trans ?_
      refine (heq_of_cast hβ).trans ?_
      refine HEq.trans ?_ (wR_heq B (P.map1_comp1 k₁ g2).symm (P.map1_comp1 k₂ g2).symm
        hγ'.symm rfl)
      refine HEq.trans ?_ (heq_of_cast (B.whiskerRight_comp1 γ (P.map1 g2) (P.map1 g1))).symm
      exact wR_heq B rfl rfl HEq.rfl (P.map1_comp1 g2 g1)
    obtain ⟨α1, ⟨hα1a, hα1b⟩, hα1u⟩ := h1.2 z (E.comp1 k₁ g2) (E.comp1 k₂ g2) β' γ' c1
    have c2 : (B.HomCat (P.obj y) (P.obj z)).castHom (P.map1_comp1 k₁ g2)
        (P.map1_comp1 k₂ g2) (P.map2 α1) = B.whiskerRight γ (P.map1 g2) := by
      apply eq_of_heq
      refine (castHom_heq _ _ _ _).trans ?_
      rw [hα1a]; exact hγ'
    obtain ⟨α, ⟨hαa, hαb⟩, hαu⟩ := h2.2 z k₁ k₂ α1 γ c2
    refine ⟨α, ⟨hαa, ?_⟩, ?_⟩
    · apply eq_of_heq
      refine HEq.trans ?_ hβ'
      rw [← hα1b, ← hαb]
      exact (heq_of_cast (E.whiskerRight_comp1 α g2 g1)).symm
    · rintro α' ⟨hα'a, hα'b⟩
      apply hαu
      refine ⟨hα'a, ?_⟩
      apply hα1u
      refine ⟨?_, ?_⟩
      · apply eq_of_heq
        refine (heq_of_cast (P.map2_whiskerRight α' g2)).trans ?_
        rw [hα'a]; exact hγ'.symm
      · apply eq_of_heq
        refine HEq.trans ?_ hβ'.symm
        rw [← hα'b]
        exact heq_of_cast (E.whiskerRight_comp1 α' g2 g1)

/-- two 1-opcartesian lifts with the same source and same image are vertically isomorphic -/
theorem opc_iso {E B : StrictTwoCat} (P : StrictTwoFunctor E B) {x y y' : E.Obj}
    (g : (E.HomCat x y).Obj) (g' : (E.HomCat x y').Obj)
    (hg : Is1Opcartesian P g) (hg' : Is1Opcartesian P g') (hb : P.obj y = P.obj y')
    (hP : HEq (P.map1 g) (P.map1 g')) :
    ∃ (k : (E.HomCat y y').Obj) (l : (E.HomCat y' y).Obj),
      E.comp1 k g = g' ∧ E.comp1 l k = E.id1 y ∧ E.comp1 k l = E.id1 y' ∧
      HEq (P.map1 k) (B.id1 (P.obj y)) ∧ HEq (P.map1 l) (B.id1 (P.obj y')) := by
  have key : ∀ {a b b' : B.Obj} (hb : b = b') (f : (B.HomCat a b).Obj)
      (f' : (B.HomCat a b').Obj), HEq f f' →
      B.comp1 (B.castObj1 rfl hb (B.id1 b)) f = f' := by
    intro a b b' hb f f' hf; subst hb; cases hf; exact B.id1_comp1 f
  have key2 : ∀ {b b' : B.Obj} (hb : b = b'),
      B.comp1 (B.castObj1 rfl hb.symm (B.id1 b')) (B.castObj1 rfl hb (B.id1 b)) = B.id1 b := by
    intro b b' hb; subst hb; exact B.id1_comp1 _
  obtain ⟨k, ⟨hka, hkb⟩, -⟩ := hg y' g' (B.castObj1 rfl hb (B.id1 (P.obj y))) (key hb _ _ hP)
  obtain ⟨l, ⟨hla, hlb⟩, -⟩ := hg' y g (B.castObj1 rfl hb.symm (B.id1 (P.obj y')))
    (key hb.symm _ _ hP.symm)
  obtain ⟨_, -, hu⟩ := hg y g (B.id1 (P.obj y)) (B.id1_comp1 _)
  obtain ⟨_, -, hu'⟩ := hg' y' g' (B.id1 (P.obj y')) (B.id1_comp1 _)
  refine ⟨k, l, hkb, ?_, ?_, ?_, ?_⟩
  · rw [hu (E.comp1 l k) ⟨by rw [P.map1_comp1, hla, hka, key2], by rw [E.comp1_assoc, hkb, hlb]⟩,
      hu (E.id1 y) ⟨P.map1_id1 y, E.id1_comp1 g⟩]
  · rw [hu' (E.comp1 k l) ⟨by rw [P.map1_comp1, hla, hka, key2 hb.symm], by rw [E.comp1_assoc, hlb, hkb]⟩,
      hu' (E.id1 y') ⟨P.map1_id1 y', E.id1_comp1 g'⟩]
  · rw [hka]; exact castObj1_heq _ _ _ _
  · rw [hla]; exact castObj1_heq _ _ _ _

theorem cart_iso {E B : StrictTwoCat} (P : StrictTwoFunctor E B) {x y y' : E.Obj}
    (g : (E.HomCat y x).Obj) (g' : (E.HomCat y' x).Obj)
    (hg : Is1Cartesian P g) (hg' : Is1Cartesian P g') (hb : P.obj y = P.obj y')
    (hP : HEq (P.map1 g) (P.map1 g')) :
    ∃ (k : (E.HomCat y y').Obj) (l : (E.HomCat y' y).Obj),
      E.comp1 g' k = g ∧ E.comp1 l k = E.id1 y ∧ E.comp1 k l = E.id1 y' ∧
      HEq (P.map1 k) (B.id1 (P.obj y)) ∧ HEq (P.map1 l) (B.id1 (P.obj y')) := by
  have key : ∀ {a b b' : B.Obj} (hb : b = b') (f : (B.HomCat b a).Obj)
      (f' : (B.HomCat b' a).Obj), HEq f f' →
      B.comp1 f' (B.castObj1 rfl hb (B.id1 b)) = f := by
    intro a b b' hb f f' hf; subst hb; cases hf; exact B.comp1_id1 f
  have key2 : ∀ {b b' : B.Obj} (hb : b = b'),
      B.comp1 (B.castObj1 rfl hb.symm (B.id1 b')) (B.castObj1 rfl hb (B.id1 b)) = B.id1 b := by
    intro b b' hb; subst hb; exact B.id1_comp1 _
  obtain ⟨k, ⟨hka, hkb⟩, -⟩ := hg' y g (B.castObj1 rfl hb (B.id1 (P.obj y))) (key hb _ _ hP)
  obtain ⟨l, ⟨hla, hlb⟩, -⟩ := hg y' g' (B.castObj1 rfl hb.symm (B.id1 (P.obj y')))
    (key hb.symm _ _ hP.symm)
  obtain ⟨_, -, hu⟩ := hg y g (B.id1 (P.obj y)) (B.comp1_id1 _)
  obtain ⟨_, -, hu'⟩ := hg' y' g' (B.id1 (P.obj y')) (B.comp1_id1 _)
  refine ⟨k, l, hkb, ?_, ?_, ?_, ?_⟩
  · rw [hu (E.comp1 l k) ⟨by rw [P.map1_comp1, hla, hka, key2], by rw [← E.comp1_assoc, hlb, hkb]⟩,
      hu (E.id1 y) ⟨P.map1_id1 y, E.comp1_id1 g⟩]
  · rw [hu' (E.comp1 k l) ⟨by rw [P.map1_comp1, hla, hka, key2 hb.symm], by rw [← E.comp1_assoc, hkb, hlb]⟩,
      hu' (E.id1 y') ⟨P.map1_id1 y', E.comp1_id1 g'⟩]
  · rw [hka]; exact castObj1_heq _ _ _ _
  · rw [hla]; exact castObj1_heq _ _ _ _

theorem cart_postiso {E B : StrictTwoCat} (P : StrictTwoFunctor E B) {y x x' : E.Obj}
    (g : (E.HomCat y x).Obj) (i : (E.HomCat x x').Obj) (i' : (E.HomCat x' x).Obj)
    (hii : E.comp1 i' i = E.id1 x) (hii' : E.comp1 i i' = E.id1 x') (hg : Is1Cartesian P g) :
    Is1Cartesian P (E.comp1 i g) := by
  intro z h w hw
  have hPi : B.comp1 (P.map1 i') (P.map1 i) = B.id1 (P.obj x) := by
    rw [← P.map1_comp1, hii, P.map1_id1]
  obtain ⟨k, ⟨hka, hkb⟩, hku⟩ := hg z (E.comp1 i' h) w (by
    rw [P.map1_comp1, ← hw, P.map1_comp1, ← B.comp1_assoc, ← B.comp1_assoc, hPi, B.id1_comp1])
  refine ⟨k, ⟨hka, ?_⟩, ?_⟩
  · rw [E.comp1_assoc, hkb, ← E.comp1_assoc, hii', E.id1_comp1]
  · rintro k' ⟨hk'a, hk'b⟩
    apply hku
    refine ⟨hk'a, ?_⟩
    rw [← hk'b, ← E.comp1_assoc, ← E.comp1_assoc, hii, E.id1_comp1]


theorem opc1_to_2 {E B : StrictTwoCat} {P : StrictTwoFunctor E B} (C : ClovenTwoBifibration P)
    {x y : E.Obj} (g : (E.HomCat x y).Obj) (hg : Is1Opcartesian P g) : Is2Opcartesian P g := by
  have hℓ := C.opcartLift_is2Opcart x (P.map1 g)
  obtain ⟨k, l, hk, hlk, hkl, -, -⟩ := opc_iso P (C.opcartLift x (P.map1 g)) g hℓ.1 hg
    (C.opcartObj_proj x (P.map1 g))
    ((castObj1_heq _ _ _ _).symm.trans (heq_of_eq (C.opcartLift_proj x (P.map1 g))))
  rw [← hk]
  exact comp_2opc P _ k hℓ (iso_2opc P k l hlk hkl)

theorem lift1_to_2 {E B : StrictTwoCat} {P : StrictTwoFunctor E B} (C : ClovenTwoBifibration P)
    (S : CommSquare B) : Satisfies1LiftingBC P S → Satisfies2LiftingBC P S := by
  intro h eW eX eY eZ hW hX hY hZ φt ψt ψ φ h1 h2 h3 h4 h5 h6 h7 h8
  exact opc1_to_2 C φt (h eW eX eY eZ hW hX hY hZ φt ψt ψ φ h1 h2 h3 h4 h5 h6 h7 h8)

theorem lift2_to_1' {E B : StrictTwoCat} (P : StrictTwoFunctor E B) (S : CommSquare B) :
    Satisfies2LiftingBC P S → Satisfies1LiftingBC P S := by
  intro h eW eX eY eZ hW hX hY hZ φt ψt ψ φ h1 h2 h3 h4 h5 h6 h7 h8
  exact (h eW eX eY eZ hW hX hY hZ φt ψt ψ φ h1 h2 h3 h4 h5 h6 h7 h8).1

theorem lift_to_mate {E B : StrictTwoCat} {P : StrictTwoFunctor E B} (C : ClovenTwoBifibration P)
    (S : CommSquare B) (h : Satisfies2LiftingBC P S) : SatisfiesMateIsoBC C S := by
  intro eY hY q' v' eW eZ u' p' eX pX m hm1 hm2
  have hPm : HEq (P.map1 m) (B.id1 S.X) := (castObj1_heq _ _ _ _).symm.trans (heq_of_eq hm1)
  have hPl : HEq (P.map1 (C.opcartLift eW p')) S.p :=
    (castObj1_heq _ _ _ _).symm.trans ((heq_of_eq (C.opcartLift_proj eW p')).trans
      (castObj1_heq _ _ _ _))
  have hPml : HEq (P.map1 (E.comp1 m (C.opcartLift eW p'))) S.p := by
    rw [P.map1_comp1]
    refine (comp1_heq B (C.cartObj_proj eY q') (C.opcartObj_proj eW p') (C.cartObj_proj eZ u')
      hPm hPl).trans ?_
    rw [B.id1_comp1]
  have res := h eW eX eY eZ (C.cartObj_proj eY q') (C.cartObj_proj eZ u') hY
    (C.opcartObj_proj eY v') (E.comp1 m (C.opcartLift eW p')) (C.cartLift eY q')
    (C.cartLift eZ u') (C.opcartLift eY v')
    (eq_of_heq ((castObj1_heq _ _ _ _).trans hPml))
    (eq_of_heq ((castObj1_heq _ _ _ _).trans ((castObj1_heq _ _ _ _).symm.trans
      ((heq_of_eq (C.cartLift_proj eY q')).trans (castObj1_heq _ _ _ _)))))
    (eq_of_heq ((castObj1_heq _ _ _ _).trans ((castObj1_heq _ _ _ _).symm.trans
      ((heq_of_eq (C.cartLift_proj eZ u')).trans (castObj1_heq _ _ _ _)))))
    (eq_of_heq ((castObj1_heq _ _ _ _).trans ((castObj1_heq _ _ _ _).symm.trans
      ((heq_of_eq (C.opcartLift_proj eY v')).trans (castObj1_heq _ _ _ _)))))
    hm2 (C.cartLift_is2Cart eY q') (C.cartLift_is2Cart eZ u') (C.opcartLift_is2Opcart eY v')
  have hℓ := (C.opcartLift_is2Opcart eW p').1
  have hb : P.obj pX = P.obj eX := (C.opcartObj_proj eW p').trans (C.cartObj_proj eZ u').symm
  obtain ⟨k, l, hk, hlk, hkl, hPk, hPl'⟩ := opc_iso P (C.opcartLift eW p')
    (E.comp1 m (C.opcartLift eW p')) hℓ res.1 hb (hPl.trans hPml.symm)
  obtain ⟨_, -, hu⟩ := hℓ eX (E.comp1 m (C.opcartLift eW p')) (P.map1 m)
    (P.map1_comp1 m _).symm
  have hmk : m = k := by
    rw [hu m ⟨rfl, rfl⟩, hu k ⟨eq_of_heq (hPk.trans ((id1_heq B (C.opcartObj_proj eW p')).trans
      hPm.symm)), hk⟩]
  subst hmk
  refine ⟨hb, l, ?_, ?_, hlk, hkl⟩
  · exact eq_of_heq ((castObj1_heq _ _ _ _).trans (hPm.trans
      (id1_heq B (C.cartObj_proj eZ u').symm)))
  · exact eq_of_heq ((castObj1_heq _ _ _ _).trans (hPl'.trans (id1_heq B hb.symm)))


theorem mate_to_lift {E B : StrictTwoCat} {P : StrictTwoFunctor E B} (C : ClovenTwoBifibration P)
    (S : CommSquare B) (hm : SatisfiesMateIsoBC C S) : Satisfies2LiftingBC P S := by
  intro eW eX eY eZ hW hX hY hZ φt ψt ψ φ h1 h2 h3 h4 h5 h6 h7 h8
  let q' : (B.HomCat S.W (P.obj eY)).Obj := B.castObj1 rfl hY.symm S.q
  let v' : (B.HomCat (P.obj eY) S.Z).Obj := B.castObj1 hY.symm rfl S.v
  let W0 := C.cartObj eY q'
  let Z0 := C.opcartObj eY v'
  let u' : (B.HomCat S.X (P.obj Z0)).Obj := B.castObj1 rfl (C.opcartObj_proj eY v').symm S.u
  let p' : (B.HomCat (P.obj W0) S.X).Obj := B.castObj1 (C.cartObj_proj eY q').symm rfl S.p
  let X0 := C.cartObj Z0 u'
  let PX := C.opcartObj W0 p'
  have oW0 : P.obj W0 = S.W := C.cartObj_proj eY q'
  have oZ0 : P.obj Z0 = S.Z := C.opcartObj_proj eY v'
  have oX0 : P.obj X0 = S.X := C.cartObj_proj Z0 u'
  have oPX : P.obj PX = S.X := C.opcartObj_proj W0 p'
  have hψt0 : HEq (P.map1 (C.cartLift eY q')) S.q :=
    (castObj1_heq _ _ _ _).symm.trans ((heq_of_eq (C.cartLift_proj eY q')).trans
      (castObj1_heq _ _ _ _))
  have hφ0 : HEq (P.map1 (C.opcartLift eY v')) S.v :=
    (castObj1_heq _ _ _ _).symm.trans ((heq_of_eq (C.opcartLift_proj eY v')).trans
      (castObj1_heq _ _ _ _))
  have hψ0 : HEq (P.map1 (C.cartLift Z0 u')) S.u :=
    (castObj1_heq _ _ _ _).symm.trans ((heq_of_eq (C.cartLift_proj Z0 u')).trans
      (castObj1_heq _ _ _ _))
  have hℓ0 : HEq (P.map1 (C.opcartLift W0 p')) S.p :=
    (castObj1_heq _ _ _ _).symm.trans ((heq_of_eq (C.opcartLift_proj W0 p')).trans
      (castObj1_heq _ _ _ _))
  have hφt : HEq (P.map1 φt) S.p := (castObj1_heq _ _ _ _).symm.trans (heq_of_eq h1)
  have hψt : HEq (P.map1 ψt) S.q := (castObj1_heq _ _ _ _).symm.trans (heq_of_eq h2)
  have hψ : HEq (P.map1 ψ) S.u := (castObj1_heq _ _ _ _).symm.trans (heq_of_eq h3)
  have hφ : HEq (P.map1 φ) S.v := (castObj1_heq _ _ _ _).symm.trans (heq_of_eq h4)
  obtain ⟨kk, ⟨hkka, hkkb⟩, -⟩ := (C.cartLift_is2Cart Z0 u').1 W0
    (E.comp1 (C.opcartLift eY v') (C.cartLift eY q')) (B.castObj1 oW0.symm oX0.symm S.p) (by
      apply eq_of_heq
      refine (comp1_heq B oW0 oX0 oZ0 hψ0 (castObj1_heq _ _ _ _)).trans ?_
      rw [S.comm, P.map1_comp1]
      exact (comp1_heq B oW0 hY oZ0 hφ0 hψt0).symm)
  obtain ⟨m, ⟨hma, hmb⟩, -⟩ := (C.opcartLift_is2Opcart W0 p').1 X0 kk
    (B.castObj1 oPX.symm oX0.symm (B.id1 S.X)) (by
      apply eq_of_heq
      refine (comp1_heq B oW0 oPX oX0 (castObj1_heq _ _ _ _) hℓ0).trans ?_
      rw [B.id1_comp1, hkka]
      exact (castObj1_heq _ _ _ _).symm)
  have hPm : HEq (P.map1 m) (B.id1 S.X) := by rw [hma]; exact castObj1_heq _ _ _ _
  obtain ⟨-, mi, -, -, hmi1, hmi2⟩ := hm eY hY m
    (eq_of_heq ((castObj1_heq _ _ _ _).trans hPm)) (by rw [hmb, hkkb])
  obtain ⟨iZ, iZ', hiZ, hiZ1, hiZ2, hPiZ, -⟩ := opc_iso P (C.opcartLift eY v') φ
    (C.opcartLift_is2Opcart eY v').1 h8.1 (oZ0.trans hZ.symm) (hφ0.trans hφ.symm)
  obtain ⟨iW, iW', hiW, hiW1, hiW2, hPiW, -⟩ := cart_iso P ψt (C.cartLift eY q') h6.1
    (C.cartLift_is2Cart eY q').1 (hW.trans oW0.symm) (hψt.trans hψt0.symm)
  have hPiZψ0 : HEq (P.map1 (E.comp1 iZ (C.cartLift Z0 u'))) S.u := by
    rw [P.map1_comp1]
    refine (comp1_heq B oX0 oZ0 hZ (hPiZ.trans (id1_heq B oZ0)) hψ0).trans ?_
    rw [B.id1_comp1]
  obtain ⟨jX, jX', hjX, hjX1, hjX2, -, hPjX'⟩ := cart_iso P ψ (E.comp1 iZ (C.cartLift Z0 u'))
    h7.1 (cart_postiso P _ iZ iZ' hiZ1 hiZ2 (C.cartLift_is2Cart Z0 u').1)
    (hX.trans oX0.symm) (hψ.trans hPiZψ0.symm)
  have key : φt = E.comp1 jX' (E.comp1 m (E.comp1 (C.opcartLift W0 p') iW)) := by
    obtain ⟨_, -, hu⟩ := h7.1 eW (E.comp1 ψ φt) (P.map1 φt) (P.map1_comp1 ψ φt).symm
    refine (hu φt ⟨rfl, rfl⟩).trans (hu _ ⟨?_, ?_⟩).symm
    · apply eq_of_heq
      refine HEq.trans ?_ hφt.symm
      simp only [P.map1_comp1]
      have hPiW' : HEq (P.map1 iW) (B.id1 S.W) := hPiW.trans (id1_heq B hW)
      have hPjX'' : HEq (P.map1 jX') (B.id1 S.X) := hPjX'.trans (id1_heq B oX0)
      refine (comp1_heq B hW oX0 hX hPjX'' (comp1_heq B hW oPX oX0 hPm
        (comp1_heq B hW oW0 oPX hℓ0 hPiW'))).trans ?_
      rw [B.id1_comp1, B.id1_comp1, B.comp1_id1]
    · have e1 : E.comp1 ψ jX' = E.comp1 iZ (C.cartLift Z0 u') := by
        rw [← hjX, E.comp1_assoc, hjX2, E.comp1_id1]
      rw [← E.comp1_assoc ψ jX', e1, E.comp1_assoc, ← E.comp1_assoc m, hmb,
        ← E.comp1_assoc _ kk, hkkb, E.comp1_assoc, hiW, ← E.comp1_assoc, hiZ, h5]
  rw [key]
  exact comp_2opc P _ jX' (comp_2opc P _ m (comp_2opc P iW _ (iso_2opc P iW iW' hiW1 hiW2)
    (C.opcartLift_is2Opcart W0 p')) (iso_2opc P m mi hmi1 hmi2)) (iso_2opc P jX' jX hjX2 hjX1)

theorem part1 : ∀ (E B : StrictTwoCat) (P : StrictTwoFunctor E B)
        (C : ClovenTwoBifibration P) (S : CommSquare B),
      (Satisfies2LiftingBC P S ↔ Satisfies1LiftingBC P S) ∧
      (Satisfies2LiftingBC P S ↔ SatisfiesMateIsoBC C S) := fun _ _ P C S =>
  ⟨⟨lift2_to_1' P S, lift1_to_2 C S⟩, ⟨lift_to_mate C S, mate_to_lift C S⟩⟩


theorem wL_heq (K : StrictTwoCat) {A B C : K.Obj} (g : (K.HomCat B C).Obj)
    {f f' f2 f2' : (K.HomCat A B).Obj}
    (h1 : f = f2) (h2 : f' = f2') {α : (K.HomCat A B).Hom f f'} {α2 : (K.HomCat A B).Hom f2 f2'}
    (hb : HEq α α2) : HEq (K.whiskerLeft g α) (K.whiskerLeft g α2) := by
  subst h1 h2; cases hb; rfl

theorem prod_cart (B1 B2 : StrictTwoCat) {A : B1.Obj} (y : B1.Obj × B2.Obj)
    (u : (B1.HomCat A y.1).Obj) :
    Is2Cartesian (fstTwoFunctor B1 B2) (x := (A, y.2)) (y := y) (u, B2.id1 y.2) := by
  refine ⟨?_, ?_⟩
  · intro z h w hw
    refine ⟨(w, h.2), ⟨rfl, Prod.ext hw (B2.id1_comp1 _)⟩, ?_⟩
    rintro ⟨k1, k2⟩ ⟨hk1, hk2⟩
    have e2 : B2.comp1 (B2.id1 y.2) k2 = h.2 := congrArg Prod.snd hk2
    rw [B2.id1_comp1] at e2
    exact Prod.ext hk1 e2
  · intro z k₁ k₂ β γ hβ
    refine ⟨(γ, (B2.HomCat z.2 y.2).castHom (B2.id1_comp1 k₁.2) (B2.id1_comp1 k₂.2) β.2),
      ⟨rfl, Prod.ext hβ.symm ?_⟩, ?_⟩
    · apply eq_of_heq
      show HEq (B2.whiskerLeft (B2.id1 y.2) ((B2.HomCat z.2 y.2).castHom (B2.id1_comp1 k₁.2)
        (B2.id1_comp1 k₂.2) β.2)) β.2
      exact (heq_of_cast (B2.whiskerLeft_id1 _)).trans (castHom_heq _ _ _ _)
    · rintro ⟨a1, a2⟩ ⟨ha1, ha2⟩
      refine Prod.ext ha1 ?_
      apply eq_of_heq
      have e2 : B2.whiskerLeft (B2.id1 y.2) a2 = β.2 := congrArg Prod.snd ha2
      refine HEq.trans ?_ (castHom_heq _ _ _ _).symm
      rw [← e2]
      exact (heq_of_cast (B2.whiskerLeft_id1 a2)).symm

theorem prod_opcart (B1 B2 : StrictTwoCat) {C : B1.Obj} (x : B1.Obj × B2.Obj)
    (v : (B1.HomCat x.1 C).Obj) :
    Is2Opcartesian (fstTwoFunctor B1 B2) (x := x) (y := (C, x.2)) (v, B2.id1 x.2) := by
  refine ⟨?_, ?_⟩
  · intro z h w hw
    refine ⟨(w, h.2), ⟨rfl, Prod.ext hw (B2.comp1_id1 _)⟩, ?_⟩
    rintro ⟨k1, k2⟩ ⟨hk1, hk2⟩
    have e2 : B2.comp1 k2 (B2.id1 x.2) = h.2 := congrArg Prod.snd hk2
    rw [B2.comp1_id1] at e2
    exact Prod.ext hk1 e2
  · intro z k₁ k₂ β γ hβ
    refine ⟨(γ, (B2.HomCat x.2 z.2).castHom (B2.comp1_id1 k₁.2) (B2.comp1_id1 k₂.2) β.2),
      ⟨rfl, Prod.ext hβ.symm ?_⟩, ?_⟩
    · apply eq_of_heq
      show HEq (B2.whiskerRight ((B2.HomCat x.2 z.2).castHom (B2.comp1_id1 k₁.2)
        (B2.comp1_id1 k₂.2) β.2) (B2.id1 x.2)) β.2
      exact (heq_of_cast (B2.whiskerRight_id1 _)).trans (castHom_heq _ _ _ _)
    · rintro ⟨a1, a2⟩ ⟨ha1, ha2⟩
      refine Prod.ext ha1 ?_
      apply eq_of_heq
      have e2 : B2.whiskerRight a2 (B2.id1 x.2) = β.2 := congrArg Prod.snd ha2
      refine HEq.trans ?_ (castHom_heq _ _ _ _).symm
      rw [← e2]
      exact (heq_of_cast (B2.whiskerRight_id1 a2)).symm

def prodCleavage (B1 B2 : StrictTwoCat) : ClovenTwoBifibration (fstTwoFunctor B1 B2) where
  cartObj {A} y _ := (A, y.2)
  cartObj_proj _ _ := rfl
  cartLift y u := (u, B2.id1 y.2)
  cartLift_proj _ _ := rfl
  cartLift_is2Cart y u := prod_cart B1 B2 y u
  opcartObj {C} x _ := (C, x.2)
  opcartObj_proj _ _ := rfl
  opcartLift x v := (v, B2.id1 x.2)
  opcartLift_proj _ _ := rfl
  opcartLift_is2Opcart x v := prod_opcart B1 B2 x v

theorem prodMate : SatisfiesMateIsoBC (prodCleavage gridTwoCat walkingTwoCell) sq2x2 := by
  intro eY hY q' v' eW eZ u' p' eX pX m hm1 hm2
  obtain ⟨eY1, c⟩ := eY
  obtain ⟨m1, m2⟩ := m
  cases c
  · refine ⟨rfl, (m1, m2), ?_, ?_, ?_, ?_⟩ <;> rfl
  · refine ⟨rfl, (m1, m2), ?_, ?_, ?_, ?_⟩ <;> rfl


inductive NO where
  | w | x0 | x1 | y0 | y1 | z
  deriving DecidableEq

def nproj : NO → Bool × Bool
  | .w => (false, false)
  | .x0 => (true, false)
  | .x1 => (true, false)
  | .y0 => (false, true)
  | .y1 => (false, true)
  | .z => (true, true)

def nle : NO → NO → Bool
  | .w, _ => true
  | .x0, .x0 => true
  | .x0, .x1 => true
  | .x0, .z => true
  | .x1, .x1 => true
  | .x1, .z => true
  | .y0, .y0 => true
  | .y0, .y1 => true
  | .y0, .z => true
  | .y1, .y1 => true
  | .y1, .z => true
  | .z, .z => true
  | _, _ => false

theorem nle_refl (a : NO) : nle a a = true := by cases a <;> rfl

theorem nle_trans {a b c : NO} (h1 : nle a b = true) (h2 : nle b c = true) : nle a c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [nle]

theorem nle_grid {a b : NO} (h : nle a b = true) : gridLe (nproj a) (nproj b) = true := by
  cases a <;> cases b <;> simp_all [nle, nproj, gridLe]

def nHomCat (a b : NO) : SmallCat where
  Obj := PLift (nle a b = true)
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def Eneg : StrictTwoCat where
  Obj := NO
  HomCat := nHomCat
  id1 a := ⟨nle_refl a⟩
  comp1 g f := ⟨nle_trans f.down g.down⟩
  id1_comp1 _ := rfl
  comp1_id1 _ := rfl
  comp1_assoc _ _ _ := rfl
  whiskerLeft {_ _ _} _ {_ _} _ := ()
  whiskerRight _ _ := ()
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp := by intros; rfl
  whiskerRight_id _ _ := rfl
  whiskerRight_comp _ _ _ := rfl
  interchange _ _ := rfl
  whiskerRight_id1 _ := rfl
  whiskerRight_comp1 _ _ _ := rfl
  whiskerLeft_id1 _ := rfl
  whiskerLeft_comp1 := by intros; rfl
  whisker_assoc := by intros; rfl

theorem gridSub {A B : Bool × Bool} (a b : (gridHomCat A B).Obj) : a = b := by
  rcases A with ⟨_ | _, _ | _⟩ <;> rcases B with ⟨_ | _, _ | _⟩ <;>
    first | rfl | exact Empty.elim a

theorem gridLe_of {A B : Bool × Bool} (a : (gridHomCat A B).Obj) : gridLe A B = true := by
  rcases A with ⟨_ | _, _ | _⟩ <;> rcases B with ⟨_ | _, _ | _⟩ <;>
    first | rfl | exact Empty.elim a

def gHom {A B : Bool × Bool} (h : gridLe A B = true) : (gridHomCat A B).Obj := by
  show (if gridLe A B = true then Unit else Empty)
  rw [if_pos h]
  exact ()

def Pneg : StrictTwoFunctor Eneg gridTwoCat where
  obj := nproj
  map1 f := gHom (nle_grid f.down)
  map2 _ := ()
  map1_id1 _ := gridSub _ _
  map1_comp1 _ _ := gridSub _ _
  map2_id _ := rfl
  map2_comp _ _ := rfl
  map2_whiskerLeft := by intros; rfl
  map2_whiskerRight := by intros; rfl

def topOf : Bool × Bool → NO
  | (false, false) => .w
  | (true, false) => .x1
  | (false, true) => .y1
  | (true, true) => .z

def botOf : Bool × Bool → NO
  | (false, false) => .w
  | (true, false) => .x0
  | (false, true) => .y0
  | (true, true) => .z

def cartF (A : Bool × Bool) (y : NO) : NO := if A = nproj y then y else topOf A

def opcF (C : Bool × Bool) (x : NO) : NO := if C = nproj x then x else botOf C

theorem nproj_cartF (A : Bool × Bool) (y : NO) : nproj (cartF A y) = A := by
  rcases A with ⟨_ | _, _ | _⟩ <;> cases y <;> decide

theorem nproj_opcF (C : Bool × Bool) (x : NO) : nproj (opcF C x) = C := by
  rcases C with ⟨_ | _, _ | _⟩ <;> cases x <;> decide

theorem cart_le (A : Bool × Bool) (y : NO) (h : gridLe A (nproj y) = true) :
    nle (cartF A y) y = true := by
  revert h; rcases A with ⟨_ | _, _ | _⟩ <;> cases y <;> decide

theorem opc_le (C : Bool × Bool) (x : NO) (h : gridLe (nproj x) C = true) :
    nle x (opcF C x) = true := by
  revert h; rcases C with ⟨_ | _, _ | _⟩ <;> cases x <;> decide

theorem cart_univ (A : Bool × Bool) (y t : NO) (h0 : gridLe A (nproj y) = true)
    (h1 : nle t y = true) (h2 : gridLe (nproj t) (nproj (cartF A y)) = true) :
    nle t (cartF A y) = true := by
  revert h0 h1 h2; rcases A with ⟨_ | _, _ | _⟩ <;> cases y <;> cases t <;> decide

theorem opc_univ (C : Bool × Bool) (x t : NO) (h0 : gridLe (nproj x) C = true)
    (h1 : nle x t = true) (h2 : gridLe (nproj (opcF C x)) (nproj t) = true) :
    nle (opcF C x) t = true := by
  revert h0 h1 h2; rcases C with ⟨_ | _, _ | _⟩ <;> cases x <;> cases t <;> decide

theorem neg_cart {x y : NO} (f : (Eneg.HomCat x y).Obj)
    (hc : ∀ t, nle t y = true → gridLe (nproj t) (nproj x) = true → nle t x = true) :
    Is2Cartesian Pneg f := by
  refine ⟨?_, ?_⟩
  · intro t h w _
    exact ⟨⟨hc t h.down (gridLe_of w)⟩, ⟨gridSub _ _, rfl⟩, fun _ _ => rfl⟩
  · intro t k₁ k₂ β γ _
    exact ⟨(), ⟨rfl, rfl⟩, fun _ _ => rfl⟩

theorem neg_opcart {x y : NO} (f : (Eneg.HomCat x y).Obj)
    (hc : ∀ t, nle x t = true → gridLe (nproj y) (nproj t) = true → nle y t = true) :
    Is2Opcartesian Pneg f := by
  refine ⟨?_, ?_⟩
  · intro t h w _
    exact ⟨⟨hc t h.down (gridLe_of w)⟩, ⟨gridSub _ _, rfl⟩, fun _ _ => rfl⟩
  · intro t k₁ k₂ β γ _
    exact ⟨(), ⟨rfl, rfl⟩, fun _ _ => rfl⟩

def Cneg : ClovenTwoBifibration Pneg where
  cartObj {A} y _ := cartF A y
  cartObj_proj y _ := nproj_cartF _ y
  cartLift {A} y u := ⟨cart_le A y (gridLe_of u)⟩
  cartLift_proj _ _ := gridSub _ _
  cartLift_is2Cart {A} y u := neg_cart _ (fun t h1 h2 =>
    cart_univ A y t (gridLe_of u) h1 h2)
  opcartObj {C} x _ := opcF C x
  opcartObj_proj x _ := nproj_opcF _ x
  opcartLift {C} x v := ⟨opc_le C x (gridLe_of v)⟩
  opcartLift_proj _ _ := gridSub _ _
  opcartLift_is2Opcart {C} x v := neg_opcart _ (fun t h1 h2 =>
    opc_univ C x t (gridLe_of v) h1 h2)

theorem negLift : ¬ Satisfies2LiftingBC Pneg sq2x2 := by
  intro h
  have := h NO.w NO.x1 NO.y0 NO.z rfl rfl rfl rfl ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩
    (gridSub _ _) (gridSub _ _) (gridSub _ _) (gridSub _ _) rfl
    (neg_cart _ (by intro t; cases t <;> decide)) (neg_cart _ (by intro t; cases t <;> decide))
    (neg_opcart _ (by intro t; cases t <;> decide))
  obtain ⟨k, -, -⟩ := this.1 NO.x0 ⟨rfl⟩ (gHom rfl) (gridSub _ _)
  exact absurd k.down (by decide)

theorem negMate : ¬ SatisfiesMateIsoBC Cneg sq2x2 := by
  intro h
  obtain ⟨-, g, -⟩ := h NO.y0 rfl (⟨rfl⟩ : PLift (nle NO.x0 NO.x1 = true)) (gridSub _ _) rfl
  exact absurd g.down (by decide)

theorem pullback2 : IsStrict2Pullback sq2x2 := by
  refine ⟨?_, ?_⟩
  · intro T f g _
    obtain ⟨a, b⟩ := T
    cases a <;> cases b
    · exact ⟨(), ⟨rfl, rfl⟩, fun _ _ => rfl⟩
    all_goals first | exact Empty.elim f | exact Empty.elim g
  · intro T h₁ h₂ α β _
    exact ⟨(), ⟨rfl, rfl⟩, fun _ _ => rfl⟩



/-- witness of a non-identity vertical 2-cell in the product -/
theorem nondeg : ∃ (x y : (prodTwoCat gridTwoCat walkingTwoCell).Obj)
         (f g : ((prodTwoCat gridTwoCat walkingTwoCell).HomCat x y).Obj),
         Prod.fst x = Prod.fst y ∧ f ≠ g ∧
         Nonempty (((prodTwoCat gridTwoCat walkingTwoCell).HomCat x y).Hom f g) ∧
         IsEmpty (((prodTwoCat gridTwoCat walkingTwoCell).HomCat x y).Hom g f) := by
  refine ⟨((false, false), false), ((false, false), true), ((), false), ((), true), rfl, ?_, ?_, ?_⟩
  · intro h; exact Bool.noConfusion (congrArg Prod.snd h)
  · exact ⟨((), ())⟩
  · exact ⟨fun x => Empty.elim x.2⟩


end X114W5

open X114W5 OMA.S_mo_490044 in
theorem OMA.solution : type_of% @OMA.S_mo_490044.main :=
  ⟨part1, pullback2,
    ⟨prodCleavage gridTwoCat walkingTwoCell, nondeg,
      mate_to_lift (prodCleavage gridTwoCat walkingTwoCell) sq2x2 prodMate, prodMate⟩,
    ⟨Eneg, Pneg, Cneg, negLift, negMate⟩⟩
