import OMAStatements.S_mo_332717
import Mathlib
-- Credit: @pankajarm

namespace OMA.X112w3D
open OMA.S_mo_332717

theorem cc {A : Type} {M : A → A → Type} {u₁ u₂ u₃ v₁ v₂ v₃ : A}
    (h1 : u₁ = u₂) (h2 : u₂ = u₃) (k1 : v₁ = v₂) (k2 : v₂ = v₃) (m : M u₁ v₁) :
    hom2Cast h2 k2 (hom2Cast h1 k1 m) = hom2Cast (h1.trans h2) (k1.trans k2) m := by
  cases h1; cases k1; rfl

theorem natTrans_ext {C : Strict2Cat} {F G : Presheaf2 C} (η θ : NatTrans2 F G)
    (h1 : ∀ c a, η.app c a = θ.app c a)
    (h2 : ∀ c (a b : F.obj c) (φ : F.hom a b),
      hom2Cast (h1 c a) (h1 c b) (η.appHom φ) = θ.appHom φ) : η = θ := by
  obtain ⟨ap1, ah1, p1, p2, p3, p4, p5⟩ := η
  obtain ⟨ap2, ah2, q1, q2, q3, q4, q5⟩ := θ
  have e : ap1 = ap2 := funext fun c => funext fun a => h1 c a
  subst e
  have e2 : @ah1 = @ah2 := by
    funext c a b φ
    exact h2 c a b φ
  subst e2
  rfl

theorem mod_ext {C : Strict2Cat} {F G : Presheaf2 C} {η θ : NatTrans2 F G}
    (m1 m2 : Modification η θ) (h : ∀ c a, m1.mod c a = m2.mod c a) : m1 = m2 := by
  obtain ⟨d1, p1, p2⟩ := m1
  obtain ⟨d2, q1, q2⟩ := m2
  have e : d1 = d2 := funext fun c => funext fun a => h c a
  subst e
  rfl

def yonInv (C : Strict2Cat) (X : C.Obj) (F : Presheaf2 C) (a : F.obj X) :
    NatTrans2 (yoneda2Obj C X) F where
  app c f := F.map1 f a
  appHom {c f g} α := F.map2 α a
  appHom_fid {c} f := F.map2_id2 f a
  appHom_fcomp {c f g h} β α := F.map2_vcomp β α a
  nat1 {x y} f g := F.map1_comp g f a
  nat1Hom {x y} f {g h} α := F.map2_rwhisker α f a
  nat2 {x y f g} α h := F.map2_lwhisker h α a

theorem appHom_cast {C : Strict2Cat} {X : C.Obj} {F : Presheaf2 C}
    (η : NatTrans2 (yoneda2Obj C X) F) {c : C.Obj} {f f' g g' : C.Hom1 c X}
    (hf : f = f') (hg : g = g') (β : C.Hom2 f g) :
    hom2Cast (congrArg (η.app c) hf) (congrArg (η.app c) hg) (η.appHom β) =
      η.appHom (hom2Cast hf hg β) := by
  cases hf; cases hg; rfl

theorem h1y {C : Strict2Cat} {X : C.Obj} {F : Presheaf2 C}
    (η : NatTrans2 (yoneda2Obj C X) F) (c : C.Obj) (f : C.Hom1 c X) :
    F.map1 f (η.app X (C.id1 X)) = η.app c f :=
  (η.nat1 f (C.id1 X)).symm.trans (congrArg (η.app c) (C.id1_comp1 f))

theorem appHom_eq {C : Strict2Cat} {X : C.Obj} {F : Presheaf2 C}
    (η : NatTrans2 (yoneda2Obj C X) F) (c : C.Obj) (f g : C.Hom1 c X) (α : C.Hom2 f g) :
    hom2Cast (h1y η c f) (h1y η c g) (F.map2 α (η.app X (C.id1 X))) = η.appHom α := by
  rw [← η.nat2 α (C.id1 X), cc]
  have := appHom_cast η (C.id1_comp1 f) (C.id1_comp1 g) (C.lwhisker (C.id1 X) α)
  exact this.trans (congrArg η.appHom (C.lwhisker_id1 α))

def yonEquiv (C : Strict2Cat) (X : C.Obj) (F : Presheaf2 C) :
    NatTrans2 (yoneda2Obj C X) F ≃ F.obj X where
  toFun η := η.app X (C.id1 X)
  invFun a := yonInv C X F a
  left_inv η := by
    refine natTrans_ext _ _ (fun c f => h1y η c f) ?_
    intro c f g α
    exact appHom_eq η c f g α
  right_inv a := F.map1_id a


theorem fcomp_cast {C : Strict2Cat} (F : Presheaf2 C) {c : C.Obj} {a a' b b' d d' : F.obj c}
    (h1 : a = a') (h2 : b = b') (h3 : d = d') (ψ : F.hom b d) (χ : F.hom a b) :
    F.fcomp (hom2Cast h2 h3 ψ) (hom2Cast h1 h2 χ) = hom2Cast h1 h3 (F.fcomp ψ χ) := by
  cases h1; cases h2; cases h3; rfl

theorem map1Hom_cast {C : Strict2Cat} (F : Presheaf2 C) {x y : C.Obj} (f : C.Hom1 x y)
    {a a' b b' : F.obj y} (h : a = a') (k : b = b') (ψ : F.hom a b) :
    F.map1Hom f (hom2Cast h k ψ) =
      hom2Cast (congrArg (F.map1 f) h) (congrArg (F.map1 f) k) (F.map1Hom f ψ) := by
  cases h; cases k; rfl

theorem modcast {C : Strict2Cat} {F G : Presheaf2 C} {η θ : NatTrans2 F G}
    (m : Modification η θ) {c : C.Obj} {u u' : F.obj c} (e : u = u') :
    hom2Cast (congrArg (η.app c) e) (congrArg (θ.app c) e) (m.mod c u) = m.mod c u' := by
  cases e; rfl

theorem cast_symm {A : Type} {M : A → A → Type} {u₁ u₂ v₁ v₂ : A}
    (hu : u₁ = u₂) (hv : v₁ = v₂) {x : M u₁ v₁} {y : M u₂ v₂}
    (h : hom2Cast hu hv x = y) : x = hom2Cast hu.symm hv.symm y := by
  cases hu; cases hv; exact h

theorem nat1_aux (C : Strict2Cat) (X : C.Obj) (F : Presheaf2 C)
    (η θ : NatTrans2 (yoneda2Obj C X) F)
    (φ : F.hom (η.app X (C.id1 X)) (θ.app X (C.id1 X))) {x y : C.Obj} (f : C.Hom1 x y)
    (g : C.Hom1 y X) :
    hom2Cast (η.nat1 f g) (θ.nat1 f g)
      (hom2Cast (h1y η x (C.comp1 g f)) (h1y θ x (C.comp1 g f)) (F.map1Hom (C.comp1 g f) φ)) =
    F.map1Hom f (hom2Cast (h1y η y g) (h1y θ y g) (F.map1Hom g φ)) := by
  have e' := cast_symm _ _ (F.map1Hom_comp1 g f φ)
  rw [e']
  refine (cc _ _ _ _ _).trans ?_
  refine (cc _ _ _ _ _).trans ?_
  exact (map1Hom_cast F f _ _ _).symm

def modInv (C : Strict2Cat) (X : C.Obj) (F : Presheaf2 C)
    (η θ : NatTrans2 (yoneda2Obj C X) F)
    (φ : F.hom (η.app X (C.id1 X)) (θ.app X (C.id1 X))) : Modification η θ where
  mod c f := hom2Cast (h1y η c f) (h1y θ c f) (F.map1Hom f φ)
  natHom {c f g} α := by
    rw [← appHom_eq η c f g α, ← appHom_eq θ c f g α, fcomp_cast, fcomp_cast,
      F.map2_nat α φ]
  nat1 {x y} f g := nat1_aux C X F η θ φ f g

def modEquiv (C : Strict2Cat) (X : C.Obj) (F : Presheaf2 C)
    (η θ : NatTrans2 (yoneda2Obj C X) F) :
    Modification η θ ≃ F.hom (η.app X (C.id1 X)) (θ.app X (C.id1 X)) where
  toFun m := m.mod X (C.id1 X)
  invFun φ := modInv C X F η θ φ
  left_inv m := by
    apply mod_ext
    intro c f
    show hom2Cast _ _ (F.map1Hom f (m.mod X (C.id1 X))) = m.mod c f
    rw [← m.nat1 f (C.id1 X), cc]
    exact modcast m (C.id1_comp1 f)
  right_inv φ := F.map1Hom_id1 φ

theorem part1 : ∀ (C : Strict2Cat) (X : C.Obj) (F : Presheaf2 C),
      Nonempty (Equiv (NatTrans2 (yoneda2Obj C X) F) (F.obj X)) ∧
      ∀ (η θ : NatTrans2 (yoneda2Obj C X) F),
        Nonempty (Equiv (Modification η θ)
          (F.hom (η.app X (C.id1 X)) (θ.app X (C.id1 X)))) :=
  fun C X F => ⟨⟨yonEquiv C X F⟩, fun η θ => ⟨modEquiv C X F η θ⟩⟩

def castEquiv {A : Type} {M : A → A → Type} {u₁ u₂ v₁ v₂ : A}
    (hu : u₁ = u₂) (hv : v₁ = v₂) : M u₁ v₁ ≃ M u₂ v₂ where
  toFun := hom2Cast hu hv
  invFun := hom2Cast hu.symm hv.symm
  left_inv x := by cases hu; cases hv; rfl
  right_inv x := by cases hu; cases hv; rfl

theorem part2 : ∀ (C : Strict2Cat) (X Y : C.Obj),
      Nonempty (Equiv (NatTrans2 (yoneda2Obj C X) (yoneda2Obj C Y)) (C.Hom1 X Y)) ∧
      ∀ (u v : C.Hom1 X Y),
        Nonempty (Equiv (Modification (yoneda2Hom1 C u) (yoneda2Hom1 C v)) (C.Hom2 u v)) :=
  fun C X Y => ⟨⟨yonEquiv C X (yoneda2Obj C Y)⟩, fun u v =>
    ⟨(modEquiv C X (yoneda2Obj C Y) (yoneda2Hom1 C u) (yoneda2Hom1 C v)).trans
      (castEquiv (M := fun f g => C.Hom2 f g) (C.comp1_id1 u) (C.comp1_id1 v))⟩⟩


def constPsh : Presheaf2 finSetBool2Cat where
  obj _ := Bool
  hom _ _ := Unit
  fid {c} a := ()
  fcomp {c a b d} ψ φ := ()
  fid_fcomp {c a b} φ := rfl
  fcomp_fid {c a b} φ := rfl
  fcomp_assoc {c a b d e} ψ φ χ := rfl
  map1 _ a := a
  map1_id _ := rfl
  map1_comp _ _ _ := rfl
  map1Hom {x y} f {a b} φ := ()
  map1Hom_fid {x y} f a := rfl
  map1Hom_fcomp {x y} f {a b d} ψ φ := rfl
  map1Hom_id1 {x a b} φ := rfl
  map1Hom_comp1 {x y z} g f {a b} φ := rfl
  map2 {x y f g} α a := ()
  map2_nat {x y f g} α {a b} φ := rfl
  map2_id2 {x y} f a := rfl
  map2_vcomp {x y f g h} β α a := rfl
  map2_rwhisker {x y z g₁ g₂} β f a := rfl
  map2_lwhisker {x y z} g {f₁ f₂} α a := rfl

def constNT (F : Presheaf2 finSetBool2Cat) (b : Bool) : NatTrans2 F constPsh where
  app _ _ := b
  appHom {c a b} φ := ()
  appHom_fid {c} a := rfl
  appHom_fcomp {c a b d} ψ φ := rfl
  nat1 {x y} f a := rfl
  nat1Hom {x y} f {a b} φ := rfl
  nat2 {x y f g} α a := rfl

theorem part6neg : ¬ IsPSh2Colimit finSetBool2Cat
    (yoneda2Diagram finSetBool2Cat finSetBool2Cat_coprodDiag)
    (yoneda2Obj finSetBool2Cat (2 : Nat))
    (yoneda2Cocone1 finSetBool2Cat finSetBool2Cat_coprodCocone) := by
  rintro ⟨h1, _⟩
  obtain ⟨U, hU, _⟩ := h1 constPsh
    ⟨fun i => constNT _ i, fun {i j} e => Empty.elim e⟩
  have ht := congrArg (fun η => η.app (show finSetBool2Cat.Obj from (0 : Nat)) (Fin.elim0 : Fin 0 → Fin 1)) (hU true)
  have hf := congrArg (fun η => η.app (show finSetBool2Cat.Obj from (0 : Nat)) (Fin.elim0 : Fin 0 → Fin 1)) (hU false)
  simp only at ht hf
  have e : (fun k : Fin 0 => (finSetBool2Cat_coprodCocone.leg true) (Fin.elim0 k)) =
      (fun k : Fin 0 => (finSetBool2Cat_coprodCocone.leg false) (Fin.elim0 k)) :=
    funext fun k => Fin.elim0 k
  have ht' : U.app (show finSetBool2Cat.Obj from (0 : Nat)) (fun k : Fin 0 => (finSetBool2Cat_coprodCocone.leg true) (Fin.elim0 k)) =
      true := ht
  have hf' : U.app (show finSetBool2Cat.Obj from (0 : Nat)) (fun k : Fin 0 => (finSetBool2Cat_coprodCocone.leg false) (Fin.elim0 k)) =
      false := hf
  rw [e] at ht'
  rw [ht'] at hf'
  exact Bool.noConfusion hf'

end OMA.X112w3D

namespace OMA.X113w8C
open OMA.S_mo_332717
open OMA.X112w3D

theorem hc_heq {A : Type} {M : A → A → Type} {u₁ u₂ v₁ v₂ : A}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (x : M u₁ v₁) : HEq (hom2Cast hu hv x) x := by
  cases hu; cases hv; rfl

theorem hc_of_heq {A : Type} {M : A → A → Type} {u₁ u₂ v₁ v₂ : A}
    (hu : u₁ = u₂) (hv : v₁ = v₂) {x : M u₁ v₁} {y : M u₂ v₂} (h : HEq x y) :
    hom2Cast hu hv x = y := by
  cases hu; cases hv; exact eq_of_heq h

theorem heq_of_hc {A : Type} {M : A → A → Type} {u₁ u₂ v₁ v₂ : A}
    {hu : u₁ = u₂} {hv : v₁ = v₂} {x : M u₁ v₁} {y : M u₂ v₂} (h : hom2Cast hu hv x = y) :
    HEq x y := by
  cases hu; cases hv; exact heq_of_eq h

theorem appHom_heq {C : Strict2Cat} {F G : Presheaf2 C} (η : NatTrans2 F G) {c : C.Obj}
    {a a' b b' : F.obj c} (ha : a = a') (hb : b = b') {x : F.hom a b} {x' : F.hom a' b'}
    (h : HEq x x') : HEq (η.appHom x) (η.appHom x') := by
  subst ha; subst hb; cases h; rfl

theorem nt_appHom_heq {C : Strict2Cat} {F G : Presheaf2 C} {η θ : NatTrans2 F G}
    (h : η = θ) {c : C.Obj} {a b : F.obj c} (φ : F.hom a b) :
    HEq (η.appHom φ) (θ.appHom φ) := by
  subst h; rfl

theorem fid_heq {C : Strict2Cat} (G : Presheaf2 C) {c : C.Obj} {a a' : G.obj c}
    (h : a = a') : HEq (G.fid a) (G.fid a') := by
  subst h; rfl

theorem fcomp_heq {C : Strict2Cat} (G : Presheaf2 C) {c : C.Obj} {a a' b b' d d' : G.obj c}
    (ha : a = a') (hb : b = b') (hd : d = d') {ψ : G.hom b d} {ψ' : G.hom b' d'}
    {χ : G.hom a b} {χ' : G.hom a' b'} (h1 : HEq ψ ψ') (h2 : HEq χ χ') :
    HEq (G.fcomp ψ χ) (G.fcomp ψ' χ') := by
  subst ha; subst hb; subst hd; cases h1; cases h2; rfl

theorem map1Hom_heq {C : Strict2Cat} (G : Presheaf2 C) {x y : C.Obj} (f : C.Hom1 x y)
    {a a' b b' : G.obj y} (ha : a = a') (hb : b = b') {φ : G.hom a b} {φ' : G.hom a' b'}
    (h : HEq φ φ') : HEq (G.map1Hom f φ) (G.map1Hom f φ') := by
  subst ha; subst hb; cases h; rfl

theorem map2_heq {C : Strict2Cat} (G : Presheaf2 C) {x y : C.Obj} {f g : C.Hom1 x y}
    (α : C.Hom2 f g) {a a' : G.obj y} (h : a = a') : HEq (G.map2 α a) (G.map2 α a') := by
  subst h; rfl

theorem modcast_heq {C : Strict2Cat} {F G : Presheaf2 C} {η η' θ θ' : NatTrans2 F G}
    (h : η = η') (k : θ = θ') (m : Modification η θ) (c : C.Obj) (a : F.obj c) :
    HEq ((hom2Cast (H := fun u v => Modification u v) h k m).mod c a) (m.mod c a) := by
  subst h; subst k; rfl

theorem mod_heq {C : Strict2Cat} {F G : Presheaf2 C} {η η' θ θ' : NatTrans2 F G}
    (h : η = η') (k : θ = θ') (m : Modification η θ) (m' : Modification η' θ')
    (hm : ∀ c a, HEq (m.mod c a) (m'.mod c a)) : HEq m m' := by
  subst h; subst k
  exact heq_of_eq (mod_ext m m' (fun c a => eq_of_heq (hm c a)))

section Bwd
variable {Q : Quiver} {C : Strict2Cat} {D : PSh2Diagram Q C} {L : Presheaf2 C}
  {P : PSh2Cone1 D L}

theorem objUniq (hp : IsPointwise2Limit C D L P) (c : C.Obj) (a a' : L.obj c)
    (h : ∀ i, (P.leg i).app c a = (P.leg i).app c a') : a = a' := by
  have hx : ∀ {i j : Q.V} (e : Q.E i j),
      (D.map e).app c ((P.leg i).app c a') = (P.leg j).app c a' :=
    fun e => congrArg (fun η => NatTrans2.app η c a') (P.comm e)
  obtain ⟨z, _, hz⟩ := (hp c).1 (fun i => (P.leg i).app c a') hx
  exact (hz a h).trans (hz a' (fun _ => rfl)).symm

theorem homUniq (hp : IsPointwise2Limit C D L P) (c : C.Obj) (a b : L.obj c)
    (φ φ' : L.hom a b) (h : ∀ i, (P.leg i).appHom φ = (P.leg i).appHom φ') : φ = φ' := by
  obtain ⟨z, _, hz⟩ := (hp c).2 a b (fun i => (P.leg i).appHom φ')
    (fun e => hc_of_heq _ _ (nt_appHom_heq (P.comm e) φ'))
  exact (hz φ h).trans (hz φ' (fun _ => rfl)).symm

variable {F : Presheaf2 C} (Λ : PSh2Cone1 D F)

theorem lamCompat (c : C.Obj) (a : F.obj c) {i j : Q.V} (e : Q.E i j) :
    (D.map e).app c ((Λ.leg i).app c a) = (Λ.leg j).app c a :=
  congrArg (fun η => NatTrans2.app η c a) (Λ.comm e)

noncomputable def Uapp (hp : IsPointwise2Limit C D L P) (c : C.Obj) (a : F.obj c) : L.obj c :=
  Classical.choose ((hp c).1 (fun i => (Λ.leg i).app c a) (lamCompat Λ c a)).exists

theorem Uapp_spec (hp : IsPointwise2Limit C D L P) (c : C.Obj) (a : F.obj c) (i : Q.V) :
    (P.leg i).app c (Uapp Λ hp c a) = (Λ.leg i).app c a :=
  Classical.choose_spec ((hp c).1 (fun i => (Λ.leg i).app c a) (lamCompat Λ c a)).exists i

theorem homCompat (hp : IsPointwise2Limit C D L P) {c : C.Obj} {a b : F.obj c}
    (φ : F.hom a b) {i j : Q.V} (e : Q.E i j) :
    hom2Cast (congrFun (congrArg (fun η => η.app c) (P.comm e)) (Uapp Λ hp c a))
      (congrFun (congrArg (fun η => η.app c) (P.comm e)) (Uapp Λ hp c b))
      ((D.map e).appHom (hom2Cast (Uapp_spec Λ hp c a i).symm (Uapp_spec Λ hp c b i).symm
        ((Λ.leg i).appHom φ))) =
    hom2Cast (Uapp_spec Λ hp c a j).symm (Uapp_spec Λ hp c b j).symm ((Λ.leg j).appHom φ) := by
  apply hc_of_heq
  refine HEq.trans (appHom_heq (D.map e) (Uapp_spec Λ hp c a i) (Uapp_spec Λ hp c b i)
    (hc_heq _ _ _)) ?_
  refine HEq.trans (nt_appHom_heq (Λ.comm e) φ) ?_
  exact (hc_heq _ _ _).symm

noncomputable def UappHom (hp : IsPointwise2Limit C D L P) {c : C.Obj} {a b : F.obj c}
    (φ : F.hom a b) : L.hom (Uapp Λ hp c a) (Uapp Λ hp c b) :=
  Classical.choose ((hp c).2 (Uapp Λ hp c a) (Uapp Λ hp c b)
    (fun i => hom2Cast (Uapp_spec Λ hp c a i).symm (Uapp_spec Λ hp c b i).symm
      ((Λ.leg i).appHom φ)) (fun e => homCompat Λ hp φ e)).exists

theorem UappHom_spec (hp : IsPointwise2Limit C D L P) {c : C.Obj} {a b : F.obj c}
    (φ : F.hom a b) (i : Q.V) :
    HEq ((P.leg i).appHom (UappHom Λ hp φ)) ((Λ.leg i).appHom φ) := by
  have := Classical.choose_spec ((hp c).2 (Uapp Λ hp c a) (Uapp Λ hp c b)
    (fun i => hom2Cast (Uapp_spec Λ hp c a i).symm (Uapp_spec Λ hp c b i).symm
      ((Λ.leg i).appHom φ)) (fun e => homCompat Λ hp φ e)).exists i
  exact HEq.trans (heq_of_eq this) (hc_heq _ _ _)

theorem Unat1 (hp : IsPointwise2Limit C D L P) {x y : C.Obj} (f : C.Hom1 x y) (a : F.obj y) :
    Uapp Λ hp x (F.map1 f a) = L.map1 f (Uapp Λ hp y a) := by
  apply objUniq hp
  intro i
  rw [Uapp_spec, (Λ.leg i).nat1, (P.leg i).nat1, Uapp_spec]

noncomputable def Unt (hp : IsPointwise2Limit C D L P) : NatTrans2 F L where
  app := Uapp Λ hp
  appHom φ := UappHom Λ hp φ
  appHom_fid {c} a := by
    apply homUniq hp
    intro i
    apply eq_of_heq
    refine HEq.trans (UappHom_spec Λ hp _ i) ?_
    rw [(Λ.leg i).appHom_fid, (P.leg i).appHom_fid]
    exact fid_heq _ (Uapp_spec Λ hp c a i).symm
  appHom_fcomp {c} a b d ψ φ := by
    apply homUniq hp
    intro i
    apply eq_of_heq
    refine HEq.trans (UappHom_spec Λ hp _ i) ?_
    rw [(Λ.leg i).appHom_fcomp, (P.leg i).appHom_fcomp]
    exact fcomp_heq _ (Uapp_spec Λ hp c a i).symm (Uapp_spec Λ hp c b i).symm
      (Uapp_spec Λ hp c d i).symm (UappHom_spec Λ hp ψ i).symm (UappHom_spec Λ hp φ i).symm
  nat1 f a := Unat1 Λ hp f a
  nat1Hom {x y} f {a b} φ := by
    apply homUniq hp
    intro i
    apply eq_of_heq
    refine HEq.trans (appHom_heq (P.leg i) (Unat1 Λ hp f a).symm (Unat1 Λ hp f b).symm
      (hc_heq (Unat1 Λ hp f a) (Unat1 Λ hp f b) _)) ?_
    refine HEq.trans (UappHom_spec Λ hp _ i) ?_
    refine HEq.trans (heq_of_hc ((Λ.leg i).nat1Hom f φ)) ?_
    refine HEq.trans (map1Hom_heq _ f (Uapp_spec Λ hp y a i).symm (Uapp_spec Λ hp y b i).symm
      (UappHom_spec Λ hp φ i).symm) ?_
    exact (heq_of_hc ((P.leg i).nat1Hom f (UappHom Λ hp φ))).symm
  nat2 {x y f g} α a := by
    apply homUniq hp
    intro i
    apply eq_of_heq
    refine HEq.trans (appHom_heq (P.leg i) (Unat1 Λ hp f a).symm (Unat1 Λ hp g a).symm
      (hc_heq (Unat1 Λ hp f a) (Unat1 Λ hp g a) _)) ?_
    refine HEq.trans (UappHom_spec Λ hp _ i) ?_
    refine HEq.trans (heq_of_hc ((Λ.leg i).nat2 α a)) ?_
    refine HEq.trans (map2_heq _ α (Uapp_spec Λ hp y a i).symm) ?_
    exact (heq_of_hc ((P.leg i).nat2 α (Uapp Λ hp y a))).symm

theorem bwd1 (hp : IsPointwise2Limit C D L P) :
    ∃! U : NatTrans2 F L, ∀ i : Q.V, (P.leg i).comp U = Λ.leg i := by
  refine ⟨Unt Λ hp, fun i => ?_, fun U' hU' => ?_⟩
  · refine natTrans_ext _ _ (fun c a => Uapp_spec Λ hp c a i) ?_
    intro c a b φ
    exact hc_of_heq _ _ (UappHom_spec Λ hp φ i)
  · have h1 : ∀ c a, U'.app c a = Uapp Λ hp c a := fun c a => by
      apply objUniq hp
      intro i
      rw [Uapp_spec]
      exact congrArg (fun η => NatTrans2.app η c a) (hU' i)
    refine natTrans_ext _ _ h1 ?_
    intro c a b φ
    apply homUniq hp
    intro i
    apply eq_of_heq
    refine HEq.trans (appHom_heq (P.leg i) (h1 c a).symm (h1 c b).symm
      (hc_heq (h1 c a) (h1 c b) _)) ?_
    refine HEq.trans (nt_appHom_heq (hU' i) φ) ?_
    exact (UappHom_spec Λ hp φ i).symm

end Bwd

section Bwd2
variable {Q : Quiver} {C : Strict2Cat} {D : PSh2Diagram Q C} {L : Presheaf2 C}
  {P : PSh2Cone1 D L} {F : Presheaf2 C} {U₁ U₂ : NatTrans2 F L}
  (M : PSh2Cone2 (P.precomp U₁) (P.precomp U₂))

theorem modCompat (c : C.Obj) (a : F.obj c) {i j : Q.V} (e : Q.E i j) :
    hom2Cast (congrFun (congrArg (fun η => η.app c) (P.comm e)) (U₁.app c a))
      (congrFun (congrArg (fun η => η.app c) (P.comm e)) (U₂.app c a))
      ((D.map e).appHom ((M.cell i).mod c a)) = (M.cell j).mod c a := by
  apply hc_of_heq
  refine HEq.trans (modcast_heq ((P.precomp U₁).comm e) ((P.precomp U₂).comm e)
    ((M.cell i).lwhisker (D.map e)) c a).symm ?_
  exact heq_of_eq (congrArg (fun m => Modification.mod m c a) (M.comm e))

noncomputable def Gmod (hp : IsPointwise2Limit C D L P) (c : C.Obj) (a : F.obj c) :
    L.hom (U₁.app c a) (U₂.app c a) :=
  Classical.choose ((hp c).2 (U₁.app c a) (U₂.app c a) (fun i => (M.cell i).mod c a)
    (fun e => modCompat M c a e)).exists

theorem Gmod_spec (hp : IsPointwise2Limit C D L P) (c : C.Obj) (a : F.obj c) (i : Q.V) :
    (P.leg i).appHom (Gmod M hp c a) = (M.cell i).mod c a :=
  Classical.choose_spec ((hp c).2 (U₁.app c a) (U₂.app c a) (fun i => (M.cell i).mod c a)
    (fun e => modCompat M c a e)).exists i

noncomputable def Gm (hp : IsPointwise2Limit C D L P) : Modification U₁ U₂ where
  mod := Gmod M hp
  natHom {c a b} φ := by
    apply homUniq hp
    intro i
    rw [(P.leg i).appHom_fcomp, (P.leg i).appHom_fcomp, Gmod_spec, Gmod_spec]
    exact (M.cell i).natHom φ
  nat1 {x y} f a := by
    apply homUniq hp
    intro i
    apply eq_of_heq
    refine HEq.trans (appHom_heq (P.leg i) (U₁.nat1 f a).symm (U₂.nat1 f a).symm
      (hc_heq (U₁.nat1 f a) (U₂.nat1 f a) _)) ?_
    rw [Gmod_spec]
    refine HEq.trans (heq_of_hc ((M.cell i).nat1 f a)) ?_
    rw [← Gmod_spec M hp y a i]
    exact (heq_of_hc ((P.leg i).nat1Hom f (Gmod M hp y a))).symm

theorem bwd2 (hp : IsPointwise2Limit C D L P) :
    ∃! Γ : Modification U₁ U₂, ∀ i : Q.V, Γ.lwhisker (P.leg i) = M.cell i := by
  refine ⟨Gm M hp, fun i => mod_ext _ _ (fun c a => Gmod_spec M hp c a i), fun Γ' hΓ' => ?_⟩
  apply mod_ext
  intro c a
  apply homUniq hp
  intro i
  exact (congrArg (fun m => Modification.mod m c a) (hΓ' i)).trans (Gmod_spec M hp c a i).symm

end Bwd2

end OMA.X113w8C

namespace OMA.X113w8C
open OMA.S_mo_332717
open OMA.X112w3D

theorem comp_yonInv {C : Strict2Cat} {X : C.Obj} {F G : Presheaf2 C} (η : NatTrans2 F G)
    (a : F.obj X) : η.comp (yonInv C X F a) = yonInv C X G (η.app X a) := by
  apply (yonEquiv C X G).injective
  show η.app X (F.map1 (C.id1 X) a) = G.map1 (C.id1 X) (η.app X a)
  rw [F.map1_id, G.map1_id]

section Fwd
variable {Q : Quiver} {C : Strict2Cat} {D : PSh2Diagram Q C} {L : Presheaf2 C}
  {P : PSh2Cone1 D L}

theorem fwd_obj (hg : IsPSh2Limit C D L P) (c : C.Obj) (x : ∀ i : Q.V, (D.obj i).obj c)
    (hx : ∀ {i j : Q.V} (e : Q.E i j), (D.map e).app c (x i) = x j) :
    ∃! a : L.obj c, ∀ i : Q.V, (P.leg i).app c a = x i := by
  let Λ : PSh2Cone1 D (yoneda2Obj C c) :=
    ⟨fun i => yonInv C c (D.obj i) (x i),
     fun {i j} e => (comp_yonInv _ _).trans (congrArg _ (hx e))⟩
  obtain ⟨U, hU, hUu⟩ := hg.1 _ Λ
  refine ⟨U.app c (C.id1 c), fun i => ?_, fun a ha => ?_⟩
  · have h := congrArg (fun η => NatTrans2.app η c (C.id1 c)) (hU i)
    exact h.trans ((D.obj i).map1_id (x i))
  · have e1 : yonInv C c L a = U :=
      hUu _ (fun i => (comp_yonInv _ _).trans (congrArg _ (ha i)))
    rw [← e1]
    exact (L.map1_id a).symm

theorem fwd_hom (hg : IsPSh2Limit C D L P) (c : C.Obj) (a b : L.obj c)
    (m : ∀ i : Q.V, (D.obj i).hom ((P.leg i).app c a) ((P.leg i).app c b))
    (hm : ∀ {i j : Q.V} (e : Q.E i j),
      hom2Cast (congrFun (congrArg (fun η => η.app c) (P.comm e)) a)
               (congrFun (congrArg (fun η => η.app c) (P.comm e)) b)
               ((D.map e).appHom (m i)) = m j) :
    ∃! φ : L.hom a b, ∀ i : Q.V, (P.leg i).appHom φ = m i := by
  let U₁ := yonInv C c L a
  let U₂ := yonInv C c L b
  let φs : ∀ i : Q.V, (D.obj i).hom ((P.leg i).app c (L.map1 (C.id1 c) a))
      ((P.leg i).app c (L.map1 (C.id1 c) b)) := fun i =>
    hom2Cast (congrArg ((P.leg i).app c) (L.map1_id a)).symm
      (congrArg ((P.leg i).app c) (L.map1_id b)).symm (m i)
  let cell : ∀ i : Q.V, Modification ((P.precomp U₁).leg i) ((P.precomp U₂).leg i) :=
    fun i => modInv C c (D.obj i) ((P.precomp U₁).leg i) ((P.precomp U₂).leg i) (φs i)
  have hcomm : ∀ {i j : Q.V} (e : Q.E i j),
      hom2Cast ((P.precomp U₁).comm e) ((P.precomp U₂).comm e)
        ((cell i).lwhisker (D.map e)) = cell j := by
    intro i j e
    apply hc_of_heq
    refine mod_heq ((P.precomp U₁).comm e) ((P.precomp U₂).comm e) _ _ (fun c' f => ?_)
    show HEq ((D.map e).appHom (hom2Cast _ _ ((D.obj i).map1Hom f (φs i))))
      (hom2Cast _ _ ((D.obj j).map1Hom f (φs j)))
    refine HEq.trans (appHom_heq (D.map e) (h1y ((P.precomp U₁).leg i) c' f).symm
      (h1y ((P.precomp U₂).leg i) c' f).symm
      (hc_heq (h1y ((P.precomp U₁).leg i) c' f) (h1y ((P.precomp U₂).leg i) c' f) _)) ?_
    refine HEq.trans (heq_of_hc ((D.map e).nat1Hom f (φs i))) ?_
    refine HEq.trans ?_ (hc_heq (h1y ((P.precomp U₁).leg j) c' f)
      (h1y ((P.precomp U₂).leg j) c' f) _).symm
    refine map1Hom_heq (D.obj j) f
      (congrArg (fun η => NatTrans2.app η c (L.map1 (C.id1 c) a)) (P.comm e))
      (congrArg (fun η => NatTrans2.app η c (L.map1 (C.id1 c) b)) (P.comm e)) ?_
    refine HEq.trans (appHom_heq (D.map e) (congrArg ((P.leg i).app c) (L.map1_id a))
      (congrArg ((P.leg i).app c) (L.map1_id b)) (hc_heq _ _ (m i))) ?_
    refine HEq.trans (heq_of_hc (hm e)) ?_
    exact (hc_heq _ _ (m j)).symm
  let Mc : PSh2Cone2 (P.precomp U₁) (P.precomp U₂) := ⟨cell, fun e => hcomm e⟩
  obtain ⟨Γ, hΓ, hΓu⟩ := hg.2 (yoneda2Obj C c) U₁ U₂ Mc
  refine ⟨hom2Cast (L.map1_id a) (L.map1_id b) (Γ.mod c (C.id1 c)), fun i => ?_,
    fun φ' hφ' => ?_⟩
  · apply eq_of_heq
    refine HEq.trans (appHom_heq (P.leg i) (L.map1_id a).symm (L.map1_id b).symm
      (hc_heq (L.map1_id a) (L.map1_id b) _)) ?_
    have h2 := congrArg (fun m => Modification.mod m c (C.id1 c)) (hΓ i)
    refine HEq.trans (heq_of_eq h2) ?_
    show HEq (hom2Cast _ _ ((D.obj i).map1Hom (C.id1 c) (φs i))) (m i)
    refine HEq.trans (hc_heq _ _ _) ?_
    refine HEq.trans (heq_of_hc ((D.obj i).map1Hom_id1 (φs i))) ?_
    exact hc_heq _ _ _
  · let ψ : L.hom (U₁.app c (C.id1 c)) (U₂.app c (C.id1 c)) :=
      hom2Cast (L.map1_id a).symm (L.map1_id b).symm φ'
    let Γ' := modInv C c L U₁ U₂ ψ
    have hΓ' : Γ' = Γ := by
      apply hΓu
      intro i
      apply mod_ext
      intro c' f
      apply eq_of_heq
      show HEq ((P.leg i).appHom (hom2Cast _ _ (L.map1Hom f ψ)))
        (hom2Cast _ _ ((D.obj i).map1Hom f (φs i)))
      refine HEq.trans (appHom_heq (P.leg i) (h1y U₁ c' f).symm (h1y U₂ c' f).symm
        (hc_heq (h1y U₁ c' f) (h1y U₂ c' f) _)) ?_
      refine HEq.trans (heq_of_hc ((P.leg i).nat1Hom f ψ)) ?_
      refine HEq.trans ?_ (hc_heq (h1y ((P.precomp U₁).leg i) c' f)
        (h1y ((P.precomp U₂).leg i) c' f) _).symm
      refine map1Hom_heq (D.obj i) f rfl rfl ?_
      refine HEq.trans (appHom_heq (P.leg i) (L.map1_id a) (L.map1_id b)
        (hc_heq (L.map1_id a).symm (L.map1_id b).symm φ')) ?_
      rw [hφ' i]
      exact (hc_heq _ _ _).symm
    apply eq_of_heq
    refine HEq.trans (hc_heq (L.map1_id a).symm (L.map1_id b).symm φ').symm ?_
    refine HEq.trans (heq_of_hc (L.map1Hom_id1 ψ)).symm ?_
    refine HEq.trans ?_ (hc_heq _ _ _).symm
    rw [← hΓ']
    exact (hc_heq (h1y U₁ c (C.id1 c)) (h1y U₂ c (C.id1 c)) _).symm

end Fwd

theorem part3 : ∀ (C : Strict2Cat) (Q : Quiver) (D : PSh2Diagram Q C)
      (L : Presheaf2 C) (P : PSh2Cone1 D L),
      IsPSh2Limit C D L P ↔ IsPointwise2Limit C D L P := by
  intro C Q D L P
  constructor
  · intro hg c
    exact ⟨fun x hx => fwd_obj hg c x hx, fun a b m hm => fwd_hom hg c a b m hm⟩
  · intro hp
    exact ⟨fun F Λ => bwd1 Λ hp, fun F U₁ U₂ M => bwd2 M hp⟩

end OMA.X113w8C
namespace OMA.X113w8B
open OMA.S_mo_332717

def z1 : Fin 1 := 0

theorem fin1_eq (j : Fin 1) : j = z1 := Subsingleton.elim _ _

theorem plift_eq {p : Prop} (a b : PLift p) : a = b := by
  cases a; cases b; rfl

theorem part6pos : Is2ColimitCone finSetBool2Cat finSetBool2Cat_coprodDiag (2 : Nat)
    finSetBool2Cat_coprodCocone := by
  refine ⟨?_, ?_⟩
  · intro X k
    refine ⟨(![k.leg false z1, k.leg true z1] : Fin 2 → Fin X), ?_, ?_⟩
    · intro i
      funext j
      change Fin 1 at j
      rw [fin1_eq j]
      cases i <;> rfl
    · intro u hu
      funext t
      fin_cases t
      · exact congrFun (hu false) z1
      · exact congrFun (hu true) z1
  · intro X u₁ u₂ α
    have he : u₁ = u₂ := by
      funext t
      fin_cases t
      · exact congrFun (α.cell false).1.down z1
      · exact congrFun (α.cell true).1.down z1
    refine ⟨(⟨PLift.up he, ![(α.cell false).2 z1, (α.cell true).2 z1]⟩ :
      finSetBool2Cat.Hom2 u₁ u₂), ?_, ?_⟩
    · intro i
      refine Prod.ext (plift_eq _ _) ?_
      funext j
      change Fin 1 at j
      rw [fin1_eq j]
      cases i <;> rfl
    · intro γ hγ
      refine Prod.ext (plift_eq _ _) ?_
      funext t
      fin_cases t
      · exact congrFun (congrArg Prod.snd (hγ false)) z1
      · exact congrFun (congrArg Prod.snd (hγ true)) z1

theorem part5a : ∃ (x : finSetBool2CatOp.Obj) (f : finSetBool2CatOp.Hom1 x x)
        (α β : finSetBool2CatOp.Hom2 f f), α ≠ β := by
  refine ⟨(1 : Nat), id, (⟨PLift.up rfl, fun _ => false⟩ : PLift _ × (Fin 1 → Bool)),
    (⟨PLift.up rfl, fun _ => true⟩ : PLift _ × (Fin 1 → Bool)), ?_⟩
  intro h
  have := congrFun (congrArg Prod.snd h) 0
  exact Bool.noConfusion this

theorem part5b : Is2LimitCone finSetBool2CatOp finSetBool2CatOp_prodDiag (2 : Nat)
    finSetBool2CatOp_prodCone := by
  refine ⟨?_, ?_⟩
  · intro X k
    refine ⟨(![k.leg false z1, k.leg true z1] : Fin 2 → Fin X), ?_, ?_⟩
    · intro i
      funext j
      change Fin 1 at j
      rw [fin1_eq j]
      cases i <;> rfl
    · intro u hu
      funext t
      fin_cases t
      · exact congrFun (hu false) z1
      · exact congrFun (hu true) z1
  · intro X u₁ u₂ α
    have he : u₁ = u₂ := by
      funext t
      fin_cases t
      · exact congrFun (α.cell false).1.down z1
      · exact congrFun (α.cell true).1.down z1
    refine ⟨(⟨PLift.up he, ![(α.cell false).2 z1, (α.cell true).2 z1]⟩ :
      finSetBool2CatOp.Hom2 u₁ u₂), ?_, ?_⟩
    · intro i
      refine Prod.ext (plift_eq _ _) ?_
      funext j
      change Fin 1 at j
      rw [fin1_eq j]
      cases i <;> rfl
    · intro γ hγ
      refine Prod.ext (plift_eq _ _) ?_
      funext t
      fin_cases t
      · exact congrFun (congrArg Prod.snd (hγ false)) z1
      · exact congrFun (congrArg Prod.snd (hγ true)) z1

end OMA.X113w8B

namespace OMA.X113w8C
open OMA.S_mo_332717
open OMA.X112w3D

theorem part4 : ∀ (C : Strict2Cat) (Q : Quiver) (D : Diagram2 Q C)
      (L : C.Obj) (π : Cone1 D L),
      Is2LimitCone C D L π ↔
      IsPSh2Limit C (yoneda2Diagram C D) (yoneda2Obj C L) (yoneda2Cone1 C π) := by
  intro C Q D L π
  rw [part3]
  constructor
  · rintro ⟨h1, h2⟩ c
    exact ⟨fun x hx => h1 c ⟨x, hx⟩, fun a b m hm => h2 c a b ⟨m, hm⟩⟩
  · intro hp
    exact ⟨fun X k => (hp X).1 k.leg k.comm, fun X u₁ u₂ α => (hp X).2 u₁ u₂ α.cell α.comm⟩

end OMA.X113w8C

open OMA.X113w8C OMA.X113w8B OMA.X112w3D in
theorem OMA.solution : type_of% @OMA.S_mo_332717.main :=
  ⟨part1, part2, part3, part4, ⟨part5a, part5b, (part4 _ _ _ _ _).mp part5b⟩,
    ⟨part6pos, part6neg⟩⟩
