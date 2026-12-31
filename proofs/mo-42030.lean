import OMAStatements.S_mo_42030
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_42030

theorem cl1 (C : SmallCat) (P Q : StrPSh C) (α β : StrNat P Q) :
    inclNat α = inclNat β → α = β := by
  intro h
  have hc : α.comp = β.comp := congrArg PsNat.comp h
  cases α; cases β
  cases hc
  rfl

theorem cl2 (C : SmallCat) (P Q : StrPSh C) (α β : StrNat P Q) :
    Function.Bijective (inclMod (α := α) (β := β)) := by
  constructor
  · intro μ ν h
    have := congrArg PsMod.atObj h
    cases μ; cases ν
    cases this
    rfl
  · intro μ
    exact ⟨⟨μ.atObj, μ.mod_coh⟩, rfl⟩


def bz2 : Grpd where
  Obj := Unit
  Mor := fun _ _ => Bool
  id := fun _ => false
  comp := fun f g => xor f g
  id_comp := fun f => by cases f <;> rfl
  comp_id := fun f => by cases f <;> rfl
  assoc := fun f g h => by cases f <;> cases g <;> cases h <;> rfl
  inv := fun f => f
  comp_inv := fun f => by cases f <;> rfl
  inv_comp := fun f => by cases f <;> rfl

def constP : StrPSh walkArrow where
  obj := fun _ => bz2
  map := fun _ => GrpdFun.idFun bz2
  map_id_obj := fun _ _ => rfl
  map_id_mor := fun _ _ _ φ => by cases φ <;> rfl
  map_comp_obj := fun _ _ _ => rfl
  map_comp_mor := fun _ _ _ _ φ => by cases φ <;> rfl

def twistNat : PsNat (inclObj constP) (inclObj constP) where
  comp := fun _ => GrpdFun.idFun bz2
  coh := fun {c' c} _ _ => xor (show Bool from c') (show Bool from c)
  coh_nat := fun {c' c} _ _ _ φ => by
    change xor φ (xor (show Bool from c') (show Bool from c)) = xor (xor (show Bool from c') (show Bool from c)) φ
    cases φ <;> cases c' <;> cases c <;> rfl
  coh_id := fun c _ => by cases c <;> rfl
  coh_comp := fun {c'' c' c} _ _ _ => by
    cases c'' <;> cases c' <;> cases c <;> rfl

theorem cl3 : ∃ (P Q : StrPSh walkArrow) (α : PsNat (inclObj P) (inclObj Q)),
      ∀ (β : StrNat P Q), inclNat β ≠ α := by
  refine ⟨constP, constP, twistNat, fun β h => ?_⟩
  have := congrArg (fun γ : PsNat (inclObj constP) (inclObj constP) =>
    (γ.coh (c' := false) (c := true) ⟨Or.inr ⟨rfl, rfl⟩⟩ () : Bool)) h
  change false = true at this
  exact Bool.false_ne_true this



theorem g_inv_eq {G : Grpd} {x y : G.Obj} (f : G.Mor x y) (g : G.Mor y x)
    (h : G.comp f g = G.id x) : g = G.inv f := by
  have : G.comp (G.comp (G.inv f) f) g = G.comp (G.inv f) (G.comp f g) := G.assoc _ _ _
  rw [G.inv_comp, G.id_comp, h, G.comp_id] at this
  exact this

theorem gf_map_inv {G H : Grpd} (Φ : GrpdFun G H) {x y : G.Obj} (f : G.Mor x y) :
    Φ.map (G.inv f) = H.inv (Φ.map f) := by
  apply g_inv_eq
  rw [← Φ.map_comp, G.comp_inv, Φ.map_id]

theorem g_nat_inv {G : Grpd} {a b a' b' : G.Obj} (f : G.Mor a b) (g : G.Mor a' b')
    (s : G.Mor a a') (t : G.Mor b b') (h : G.comp f t = G.comp s g) :
    G.comp (G.inv f) s = G.comp t (G.inv g) := by
  have h2 : G.comp (G.inv f) (G.comp (G.comp f t) (G.inv g)) = G.comp t (G.inv g) := by
    rw [G.assoc, ← G.assoc (G.inv f), G.inv_comp, G.id_comp]
  rw [h, G.assoc, G.comp_inv, G.comp_id] at h2
  exact h2

theorem eqToMor_rfl' {G : Grpd} (x : G.Obj) : eqToMor (G := G) (rfl : x = x) = G.id x := rfl

variable {J C : SmallCat} (F : StrDiag J C)

abbrev O0 (c : C.Obj) := Σ j : J.Obj, ((F.obj j).obj c).Obj

inductive Wd (c : C.Obj) : O0 F c → O0 F c → Type
  | inner {j : J.Obj} {x y : ((F.obj j).obj c).Obj} (φ : ((F.obj j).obj c).Mor x y) :
      Wd c ⟨j, x⟩ ⟨j, y⟩
  | gen {j j' : J.Obj} (u : J.Mor j j') (x : ((F.obj j).obj c).Obj) :
      Wd c ⟨j', ((F.map u).comp c).obj x⟩ ⟨j, x⟩
  | comp {a b d : O0 F c} : Wd c a b → Wd c b d → Wd c a d
  | inv {a b : O0 F c} : Wd c a b → Wd c b a

structure Dat (c : C.Obj) (H : Grpd) where
  leg : (j : J.Obj) → GrpdFun ((F.obj j).obj c) H
  cu : {j j' : J.Obj} → (u : J.Mor j j') → (x : ((F.obj j).obj c).Obj) →
    H.Mor ((leg j').obj (((F.map u).comp c).obj x)) ((leg j).obj x)
  cu_nat : {j j' : J.Obj} → (u : J.Mor j j') → {x y : ((F.obj j).obj c).Obj} →
    (φ : ((F.obj j).obj c).Mor x y) →
    H.comp ((leg j').map (((F.map u).comp c).map φ)) (cu u y) = H.comp (cu u x) ((leg j).map φ)
  cu_id : (j : J.Obj) → (x : ((F.obj j).obj c).Obj) →
    cu (J.id j) x = eqToMor (congrArg (leg j).obj (F.map_id_obj j c x))
  cu_comp : {j j' j'' : J.Obj} → (u : J.Mor j j') → (v : J.Mor j' j'') →
    (x : ((F.obj j).obj c).Obj) →
    H.comp (eqToMor (congrArg (leg j'').obj (F.map_comp_obj u v c x)))
      (H.comp (cu v (((F.map u).comp c).obj x)) (cu u x)) = cu (J.comp u v) x

variable {F}

def Dat.interp {c : C.Obj} {H : Grpd} (D : Dat F c H) :
    {a b : O0 F c} → Wd F c a b → H.Mor ((D.leg a.1).obj a.2) ((D.leg b.1).obj b.2)
  | _, _, .inner φ => (D.leg _).map φ
  | _, _, .gen u x => D.cu u x
  | _, _, .comp w1 w2 => H.comp (D.interp w1) (D.interp w2)
  | _, _, .inv w => H.inv (D.interp w)

def Wrel {c : C.Obj} {a b : O0 F c} (w1 w2 : Wd F c a b) : Prop :=
  ∀ (H : Grpd) (D : Dat F c H), D.interp w1 = D.interp w2

variable (F)

abbrev LG (c : C.Obj) : Grpd where
  Obj := O0 F c
  Mor a b := Quot (Wrel (F := F) (c := c) (a := a) (b := b))
  id a := Quot.mk _ (Wd.inner (((F.obj a.1).obj c).id a.2))
  comp := fun f g => Quot.map₂ Wd.comp
    (fun w1 w2 w3 h H D => by simp only [Dat.interp]; rw [h H D])
    (fun w1 w2 w3 h H D => by simp only [Dat.interp]; rw [h H D]) f g
  id_comp := fun f => by
    induction f using Quot.ind
    exact Quot.sound fun H D => by simp only [Dat.interp]; rw [GrpdFun.map_id, H.id_comp]
  comp_id := fun f => by
    induction f using Quot.ind
    exact Quot.sound fun H D => by simp only [Dat.interp]; rw [GrpdFun.map_id, H.comp_id]
  assoc := fun f g h => by
    induction f using Quot.ind
    induction g using Quot.ind
    induction h using Quot.ind
    exact Quot.sound fun H D => by simp only [Dat.interp]; rw [H.assoc]
  inv := fun f => Quot.map Wd.inv (fun w1 w2 h H D => by simp only [Dat.interp]; rw [h H D]) f
  comp_inv := fun f => by
    induction f using Quot.ind
    exact Quot.sound fun H D => by simp only [Dat.interp]; rw [GrpdFun.map_id, H.comp_inv]
  inv_comp := fun f => by
    induction f using Quot.ind
    exact Quot.sound fun H D => by simp only [Dat.interp]; rw [GrpdFun.map_id, H.inv_comp]

variable {F}

abbrev liftF {c : C.Obj} {H : Grpd} (D : Dat F c H) : GrpdFun (LG F c) H where
  obj a := (D.leg a.1).obj a.2
  map f := Quot.lift D.interp (fun _ _ h => h H D) f
  map_id a := (D.leg a.1).map_id a.2
  map_comp f g := by
    induction f using Quot.ind
    induction g using Quot.ind
    rfl

theorem natOfGen {c : C.Obj} {H : Grpd} (Φ1 Φ2 : GrpdFun (LG F c) H)
    (τ : (a : O0 F c) → H.Mor (Φ1.obj a) (Φ2.obj a))
    (hin : ∀ (j : J.Obj) (x y : ((F.obj j).obj c).Obj) (φ : ((F.obj j).obj c).Mor x y),
      H.comp (Φ1.map (Quot.mk _ (Wd.inner φ))) (τ ⟨j, y⟩) =
      H.comp (τ ⟨j, x⟩) (Φ2.map (Quot.mk _ (Wd.inner φ))))
    (hgen : ∀ (j j' : J.Obj) (u : J.Mor j j') (x : ((F.obj j).obj c).Obj),
      H.comp (Φ1.map (Quot.mk _ (Wd.gen u x))) (τ ⟨j, x⟩) =
      H.comp (τ ⟨j', ((F.map u).comp c).obj x⟩) (Φ2.map (Quot.mk _ (Wd.gen u x))))
    {a b : O0 F c} (f : (LG F c).Mor a b) :
    H.comp (Φ1.map f) (τ b) = H.comp (τ a) (Φ2.map f) := by
  induction f using Quot.ind with
  | mk w =>
  induction w with
  | inner φ => exact hin _ _ _ φ
  | gen u x => exact hgen _ _ u x
  | comp w1 w2 ih1 ih2 =>
    change H.comp (Φ1.map ((LG F c).comp (Quot.mk _ w1) (Quot.mk _ w2))) _ =
      H.comp _ (Φ2.map ((LG F c).comp (Quot.mk _ w1) (Quot.mk _ w2)))
    erw [Φ1.map_comp, Φ2.map_comp]
    rw [H.assoc, ih2, ← H.assoc, ih1, H.assoc]
  | inv w ih =>
    change H.comp (Φ1.map ((LG F c).inv (Quot.mk _ w))) _ =
      H.comp _ (Φ2.map ((LG F c).inv (Quot.mk _ w)))
    erw [gf_map_inv, gf_map_inv]
    exact g_nat_inv _ _ _ _ ih


theorem eqT' {G : Grpd} {x y z w : G.Obj} (h1 : x = y) (h2 : y = z) (k : G.Mor z w) :
    G.comp (eqToMor h1) (G.comp (eqToMor h2) k) = G.comp (eqToMor (h1.trans h2)) k := by
  cases h1; cases h2; exact G.id_comp _

theorem eqSelf {G : Grpd} {x : G.Obj} (h : x = x) : eqToMor h = G.id x := rfl

theorem eqMap' {G H : Grpd} (Φ : GrpdFun G H) {x y : G.Obj} (h : x = y) :
    Φ.map (eqToMor h) = eqToMor (congrArg Φ.obj h) := by
  cases h; exact Φ.map_id _

theorem eqTr {G : Grpd} {x y z : G.Obj} (h1 : x = y) (h2 : y = z) :
    G.comp (eqToMor h1) (eqToMor h2) = eqToMor (h1.trans h2) := by
  cases h1; cases h2; exact G.id_comp _

def Dat.pull {c' c : C.Obj} (f : C.Mor c' c) {H : Grpd} (D : Dat F c' H) : Dat F c H where
  leg j := GrpdFun.compFun ((F.obj j).map f) (D.leg j)
  cu u x := H.comp ((D.leg _).map (eqToMor ((F.map u).nat_obj f x))) (D.cu u (((F.obj _).map f).obj x))
  cu_nat {j j'} u {x y} φ := by
    change H.comp ((D.leg _).map (((F.obj _).map f).map (((F.map u).comp _).map φ))) _ =
      H.comp _ ((D.leg _).map (((F.obj _).map f).map φ))
    rw [← H.assoc, ← GrpdFun.map_comp, (F.map u).nat_mor f φ, GrpdFun.map_comp, H.assoc,
      D.cu_nat, H.assoc]
  cu_id j x := by
    rw [D.cu_id, eqMap', eqTr]
  cu_comp u v x := by
    change H.comp (eqToMor _) (H.comp (H.comp ((D.leg _).map (eqToMor _)) (D.cu v _))
      (H.comp ((D.leg _).map (eqToMor _)) (D.cu u _))) = H.comp ((D.leg _).map (eqToMor _)) _
    rw [← D.cu_comp u v, H.assoc, ← H.assoc (D.cu v _), ← D.cu_nat v]
    simp only [eqMap', H.assoc, eqT']

abbrev mo {c' c : C.Obj} (f : C.Mor c' c) (a : O0 F c) : O0 F c' :=
  ⟨a.1, ((F.obj a.1).map f).obj a.2⟩

def mapW {c' c : C.Obj} (f : C.Mor c' c) : {a b : O0 F c} → Wd F c a b → Wd F c' (mo f a) (mo f b)
  | _, _, .inner φ => .inner (((F.obj _).map f).map φ)
  | _, _, .gen u x => .comp (.inner (eqToMor ((F.map u).nat_obj f x))) (.gen u _)
  | _, _, .comp w1 w2 => .comp (mapW f w1) (mapW f w2)
  | _, _, .inv w => .inv (mapW f w)

theorem interp_mapW {c' c : C.Obj} (f : C.Mor c' c) {H : Grpd} (D : Dat F c' H)
    {a b : O0 F c} (w : Wd F c a b) : D.interp (mapW f w) = (D.pull f).interp w := by
  induction w with
  | inner φ => rfl
  | gen u x => rfl
  | comp w1 w2 ih1 ih2 =>
    simp only [mapW, Dat.interp]; rw [ih1, ih2]; rfl
  | inv w ih => simp only [mapW, Dat.interp]; rw [ih]; rfl

theorem LG_eq {c : C.Obj} (j : J.Obj) {x y : ((F.obj j).obj c).Obj} (h : x = y) :
    eqToMor (G := LG F c) (congrArg (Sigma.mk j) h) = Quot.mk _ (Wd.inner (eqToMor h)) := by
  cases h; rfl

theorem LG_inn {c : C.Obj} (j : J.Obj) {x y z : ((F.obj j).obj c).Obj}
    (φ : ((F.obj j).obj c).Mor x y) (ψ : ((F.obj j).obj c).Mor y z) :
    (LG F c).comp (Quot.mk _ (Wd.inner φ)) (Quot.mk _ (Wd.inner ψ)) =
      Quot.mk _ (Wd.inner (((F.obj j).obj c).comp φ ψ)) :=
  Quot.sound fun H D => by simp only [Dat.interp]; rw [GrpdFun.map_comp]

theorem LG_gen {c : C.Obj} {j j' : J.Obj} (u : J.Mor j j') {x x' : ((F.obj j).obj c).Obj}
    (h : x = x') :
    (Quot.mk _ (Wd.gen u x) : (LG F c).Mor _ _) =
      (LG F c).comp (eqToMor (congrArg (fun y => (⟨j', ((F.map u).comp c).obj y⟩ : O0 F c)) h))
        ((LG F c).comp (Quot.mk _ (Wd.gen u x')) (eqToMor (congrArg (Sigma.mk j) h.symm))) := by
  cases h
  rw [eqSelf, eqSelf, (LG F c).id_comp, (LG F c).comp_id]

abbrev LmapF {c' c : C.Obj} (f : C.Mor c' c) : GrpdFun (LG F c) (LG F c') where
  obj := mo f
  map := Quot.map (mapW f) (fun w1 w2 h H D => by rw [interp_mapW, interp_mapW]; exact h H (D.pull f))
  map_id a := Quot.sound fun H D => by
    simp only [mapW, Dat.interp]; rw [GrpdFun.map_id, GrpdFun.map_id]
  map_comp f g := by
    induction f using Quot.ind
    induction g using Quot.ind
    rfl


theorem LmapF_gen {c' c : C.Obj} (f : C.Mor c' c) {j j' : J.Obj} (u : J.Mor j j')
    (x : ((F.obj j).obj c).Obj) :
    (LmapF f).map (Quot.mk _ (Wd.gen u x)) =
      (LG F c').comp (eqToMor (congrArg (Sigma.mk j') ((F.map u).nat_obj f x)))
        (Quot.mk _ (Wd.gen u (((F.obj j).map f).obj x))) := by
  rw [LG_eq]; rfl

theorem LmapF_inner {c' c : C.Obj} (f : C.Mor c' c) {j : J.Obj} {x y : ((F.obj j).obj c).Obj}
    (φ : ((F.obj j).obj c).Mor x y) :
    (LmapF f).map (Quot.mk _ (Wd.inner φ)) = Quot.mk _ (Wd.inner (((F.obj j).map f).map φ)) := rfl

theorem compFun_map {G H K : Grpd} (A : GrpdFun G H) (B : GrpdFun H K) {x y : G.Obj}
    (f : G.Mor x y) : (GrpdFun.compFun A B).map f = B.map (A.map f) := rfl

variable (F)

abbrev LPsh : StrPSh C where
  obj := LG F
  map := LmapF
  map_id_obj c a := congrArg (Sigma.mk a.1) ((F.obj a.1).map_id_obj c a.2)
  map_id_mor c {a b} φ := by
    refine natOfGen (LmapF (C.id c)) (GrpdFun.idFun _)
      (fun a => eqToMor (congrArg (Sigma.mk a.1) ((F.obj a.1).map_id_obj c a.2))) ?_ ?_ φ
    · intro j x y φ
      rw [LmapF_inner, LG_eq j ((F.obj j).map_id_obj c y), LG_eq j ((F.obj j).map_id_obj c x),
        LG_inn, LG_inn, (F.obj j).map_id_mor]
    · intro j j' u x
      show (LG F c).comp ((LmapF (C.id c)).map _) _ = (LG F c).comp _ (Quot.mk _ (Wd.gen u x))
      rw [LmapF_gen, LG_gen u ((F.obj j).map_id_obj c x)]
      rw [(LG F c).assoc, (LG F c).assoc, (LG F c).assoc, eqT', eqTr, eqSelf, (LG F c).comp_id]
  map_comp_obj f g a := congrArg (Sigma.mk a.1) ((F.obj a.1).map_comp_obj f g a.2)
  map_comp_mor {c'' c' c} f g {a b} φ := by
    refine natOfGen (LmapF (C.comp f g)) (GrpdFun.compFun (LmapF g) (LmapF f))
      (fun a => eqToMor (congrArg (Sigma.mk a.1) ((F.obj a.1).map_comp_obj f g a.2))) ?_ ?_ φ
    · intro j x y φ
      rw [compFun_map, LmapF_inner, LmapF_inner, LmapF_inner,
        LG_eq j ((F.obj j).map_comp_obj f g y), LG_eq j ((F.obj j).map_comp_obj f g x),
        LG_inn, LG_inn, (F.obj j).map_comp_mor]
    · intro j j' u x
      show (LG F c'').comp ((LmapF (C.comp f g)).map _) _ =
        (LG F c'').comp _ ((LmapF f).map ((LmapF g).map (Quot.mk _ (Wd.gen u x))))
      rw [LmapF_gen, LmapF_gen, GrpdFun.map_comp (LmapF (F := F) f), LmapF_gen, eqMap',
        LG_gen u ((F.obj j).map_comp_obj f g x)]
      simp -proj only [(LG F c'').assoc, eqT', eqTr, eqSelf, (LG F c'').comp_id]


abbrev lam (j : J.Obj) : StrNat (F.obj j) (LPsh F) where
  comp c :=
    { obj := fun x => ⟨j, x⟩
      map := fun φ => Quot.mk _ (Wd.inner φ)
      map_id := fun _ => rfl
      map_comp := fun φ ψ => (LG_inn j φ ψ).symm }
  nat_obj f x := rfl
  nat_mor {_ _} f {_ _} φ := ((LG F _).comp_id _).trans ((LG F _).id_comp _).symm

abbrev lamCone : StrPsCocone F (LPsh F) where
  leg := lam F
  coh u :=
    { atObj := fun c =>
        { app := fun x => Quot.mk _ (Wd.gen u x)
          nat := fun φ => Quot.sound fun H D => D.cu_nat u φ }
      mod_nat := fun f x => ((LG F _).comp_id _).trans (LmapF_gen f u x) }
  coh_id j c x := by
    show _ = eqToMor (congrArg (Sigma.mk j) (F.map_id_obj j c x))
    rw [LG_eq j (F.map_id_obj j c x)]
    exact Quot.sound fun H D => by
      simp only [Dat.interp]
      rw [D.cu_id, eqMap']
  coh_comp {j j' j''} u v c x := by
    show (LG F c).comp (eqToMor (congrArg (Sigma.mk j'') (F.map_comp_obj u v c x))) _ = _
    rw [LG_eq j'' (F.map_comp_obj u v c x)]
    exact Quot.sound fun H D => by
      simp only [Dat.interp]
      rw [eqMap', D.cu_comp]

variable {F}

abbrev coneDat {G : StrPSh C} (θ : StrPsCocone F G) (c : C.Obj) : Dat F c (G.obj c) where
  leg j := (θ.leg j).comp c
  cu u x := ((θ.coh u).atObj c).app x
  cu_nat u _ _ φ := ((θ.coh u).atObj c).nat φ
  cu_id j x := θ.coh_id j c x
  cu_comp u v x := θ.coh_comp u v c x

abbrev psDat {G : PsPSh C} (θ : PsPsCocone F G) (c : C.Obj) : Dat F c (G.obj c) where
  leg j := (θ.leg j).comp c
  cu u x := ((θ.coh u).atObj c).app x
  cu_nat u _ _ φ := ((θ.coh u).atObj c).nat φ
  cu_id j x := θ.coh_id j c x
  cu_comp u v x := θ.coh_comp u v c x

theorem liftF_inner {c : C.Obj} {H : Grpd} (D : Dat F c H) {j : J.Obj}
    {x y : ((F.obj j).obj c).Obj} (φ : ((F.obj j).obj c).Mor x y) :
    (liftF D).map (Quot.mk _ (Wd.inner φ)) = (D.leg j).map φ := rfl

theorem liftF_gen {c : C.Obj} {H : Grpd} (D : Dat F c H) {j j' : J.Obj} (u : J.Mor j j')
    (x : ((F.obj j).obj c).Obj) :
    (liftF D).map (Quot.mk _ (Wd.gen u x)) = D.cu u x := rfl

abbrev liftStr {G : StrPSh C} (θ : StrPsCocone F G) : StrNat (LPsh F) G where
  comp c := liftF (coneDat θ c)
  nat_obj f a := (θ.leg a.1).nat_obj f a.2
  nat_mor {c' c} f {a b} φ := by
    refine natOfGen (GrpdFun.compFun (liftF (coneDat θ c)) (G.map f))
      (GrpdFun.compFun (LmapF f) (liftF (coneDat θ c')))
      (fun a => eqToMor ((θ.leg a.1).nat_obj f a.2)) ?_ ?_ φ
    · intro j x y φ
      exact (θ.leg j).nat_mor f φ
    · intro j j' u x
      show (G.obj c').comp ((G.map f).map (((θ.coh u).atObj c).app x)) _ =
        (G.obj c').comp _ ((liftF (coneDat θ c')).map ((LmapF f).map (Quot.mk _ (Wd.gen u x))))
      rw [LmapF_gen, GrpdFun.map_comp, eqMap', liftF_gen, (θ.coh u).mod_nat f x, eqT']

def liftStrMod {G : StrPSh C} (θ : StrPsCocone F G) :
    StrPsCoconeMod (restrictStr (lamCone F) (liftStr θ)) θ where
  atLeg j :=
    { atObj := fun c =>
        { app := fun x => (G.obj c).id _
          nat := fun φ => by rw [(G.obj c).comp_id, (G.obj c).id_comp]; rfl }
      mod_nat := fun f x => by
        rw [GrpdFun.map_id, (G.obj _).id_comp, (G.obj _).comp_id] }
  compat u c x := by
    rw [(G.obj c).id_comp, (G.obj c).comp_id]; rfl

theorem gnat_ext {G H : Grpd} {Φ1 Φ2 : GrpdFun G H} (n1 n2 : GrpdNat Φ1 Φ2)
    (h : ∀ x, n1.app x = n2.app x) : n1 = n2 := by
  cases n1; cases n2
  have : ∀ x, _ = _ := h
  simp only at this
  congr
  funext x
  exact this x

theorem strMod_ext {P Q : StrPSh C} {α β : StrNat P Q} (μ ν : StrMod α β)
    (h : ∀ c x, (μ.atObj c).app x = (ν.atObj c).app x) : μ = ν := by
  cases μ; cases ν
  congr
  funext c
  exact gnat_ext _ _ (h c)

theorem psMod_ext {P Q : PsPSh C} {α β : PsNat P Q} (μ ν : PsMod α β)
    (h : ∀ c x, (μ.atObj c).app x = (ν.atObj c).app x) : μ = ν := by
  cases μ; cases ν
  congr
  funext c
  exact gnat_ext _ _ (h c)

theorem strCM_ext {G : StrPSh C} {θ η : StrPsCocone F G} (μ ν : StrPsCoconeMod θ η)
    (h : ∀ j c x, (((μ.atLeg j).atObj c).app x) = (((ν.atLeg j).atObj c).app x)) : μ = ν := by
  cases μ; cases ν
  congr
  funext j
  exact strMod_ext _ _ (h j)

theorem psCM_ext {G : PsPSh C} {θ η : PsPsCocone F G} (μ ν : PsPsCoconeMod θ η)
    (h : ∀ j c x, (((μ.atLeg j).atObj c).app x) = (((ν.atLeg j).atObj c).app x)) : μ = ν := by
  cases μ; cases ν
  congr
  funext j
  exact psMod_ext _ _ (h j)

theorem LPsh_str : IsWeakColimitStr F (LPsh F) (lamCone F) := by
  intro G
  refine ⟨fun θ => ⟨liftStr θ, ⟨liftStrMod θ⟩⟩, fun α β => ⟨?_, ?_⟩⟩
  · intro μ ν h
    apply strMod_ext
    rintro c ⟨j, x⟩
    exact congrArg (fun m : StrPsCoconeMod _ _ => ((m.atLeg j).atObj c).app x) h
  · intro m
    refine ⟨⟨fun c => ⟨fun a => ((m.atLeg a.1).atObj c).app a.2, ?_⟩, ?_⟩, ?_⟩
    · intro a b φ
      refine natOfGen (α.comp c) (β.comp c) (fun a => ((m.atLeg a.1).atObj c).app a.2) ?_ ?_ φ
      · intro j x y φ
        exact ((m.atLeg j).atObj c).nat φ
      · intro j j' u x
        exact (m.compat u c x).symm
    · rintro c' c f ⟨j, x⟩
      exact (m.atLeg j).mod_nat f x
    · apply strCM_ext
      intro j c x
      rfl


theorem killId {G H : Grpd} (Φ : GrpdFun G H) {a : H.Obj} {b : G.Obj} (X : H.Mor a (Φ.obj b))
    (h : b = b) : H.comp X (Φ.map (eqToMor h)) = X := by
  rw [eqSelf, Φ.map_id, H.comp_id]

abbrev liftPs {G : PsPSh C} (θ : PsPsCocone F G) : PsNat (inclObj (LPsh F)) G where
  comp c := liftF (psDat θ c)
  coh f a := (θ.leg a.1).coh f a.2
  coh_nat {c' c} f {a b} φ := by
    refine natOfGen (GrpdFun.compFun (liftF (psDat θ c)) (G.map f))
      (GrpdFun.compFun (LmapF f) (liftF (psDat θ c')))
      (fun a => (θ.leg a.1).coh f a.2) ?_ ?_ φ
    · intro j x y φ
      exact (θ.leg j).coh_nat f φ
    · intro j j' u x
      show (G.obj c').comp ((G.map f).map (((θ.coh u).atObj c).app x)) _ =
        (G.obj c').comp _ ((liftF (psDat θ c')).map ((LmapF f).map (Quot.mk _ (Wd.gen u x))))
      rw [LmapF_gen, GrpdFun.map_comp, eqMap', liftF_gen, (θ.coh u).mod_coh f x]
      show (G.obj c').comp ((G.obj c').comp _ (((θ.leg j').comp c').map (eqToMor _))) _ = _
      rw [eqMap', (G.obj c').assoc]
  coh_id c a := by
    have h := (θ.leg a.1).coh_id c a.2
    rw [eqMap'] at h ⊢
    exact h
  coh_comp f g a := by
    have h := (θ.leg a.1).coh_comp f g a.2
    rw [eqMap'] at h ⊢
    exact h

def liftPsMod {G : PsPSh C} (θ : PsPsCocone F G) :
    PsPsCoconeMod (restrictPs (inclCocone (lamCone F)) (liftPs θ)) θ where
  atLeg j :=
    { atObj := fun c =>
        { app := fun x => (G.obj c).id _
          nat := fun φ => ((G.obj c).comp_id _).trans ((G.obj c).id_comp _).symm }
      mod_coh := fun f x =>
        ((congrArg (fun z => (G.obj _).comp z _) (GrpdFun.map_id _ _)).trans
          ((G.obj _).id_comp _)).trans ((killId _ _ rfl).symm.trans ((G.obj _).comp_id _).symm) }
  compat u c x := ((G.obj c).id_comp _).trans ((G.obj c).comp_id _).symm

theorem LPsh_ps : IsWeakColimitPs F (inclObj (LPsh F)) (inclCocone (lamCone F)) := by
  intro G
  refine ⟨fun θ => ⟨liftPs θ, ⟨liftPsMod θ⟩⟩, fun α β => ⟨?_, ?_⟩⟩
  · intro μ ν h
    apply psMod_ext
    rintro c ⟨j, x⟩
    exact congrArg (fun m : PsPsCoconeMod _ _ => ((m.atLeg j).atObj c).app x) h
  · intro m
    refine ⟨⟨fun c => ⟨fun a => ((m.atLeg a.1).atObj c).app a.2, ?_⟩, ?_⟩, ?_⟩
    · intro a b φ
      refine natOfGen (α.comp c) (β.comp c) (fun a => ((m.atLeg a.1).atObj c).app a.2) ?_ ?_ φ
      · intro j x y φ
        exact ((m.atLeg j).atObj c).nat φ
      · intro j j' u x
        exact (m.compat u c x).symm
    · rintro c' c f ⟨j, x⟩
      have h := (m.atLeg j).mod_coh f x
      refine Eq.trans ?_ (h.trans ?_)
      · exact congrArg ((G.obj c').comp _) (killId _ _ rfl).symm
      · exact congrArg (fun z => (G.obj c').comp z _) (killId _ _ rfl)
    · apply psCM_ext
      intro j c x
      rfl


def unitG : Grpd where
  Obj := Unit
  Mor _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv _ := ()
  comp_inv _ := rfl
  inv_comp _ := rfl

def constU : StrPSh walkArrow where
  obj _ := unitG
  map _ := GrpdFun.idFun unitG
  map_id_obj _ _ := rfl
  map_id_mor _ _ _ _ := rfl
  map_comp_obj _ _ _ := rfl
  map_comp_mor _ _ _ _ _ := rfl

def idNatU : StrNat constU constU where
  comp _ := GrpdFun.idFun unitG
  nat_obj _ _ := rfl
  nat_mor _ _ _ _ := rfl

def F6 : StrDiag walkArrow walkArrow where
  obj _ := constU
  map _ := idNatU
  map_id_obj _ _ _ := rfl
  map_id_mor _ _ _ _ _ := rfl
  map_comp_obj _ _ _ _ := rfl
  map_comp_mor _ _ _ _ _ _ := rfl

theorem cl6 : ∃ (F : StrDiag walkArrow walkArrow) (L : StrPSh walkArrow)
      (κ : StrPsCocone F L) (x y : (L.obj false).Obj),
      IsWeakColimitStr F L κ ∧ IsWeakColimitPs F (inclObj L) (inclCocone κ) ∧
      x ≠ y ∧ Nonempty ((L.obj false).Mor x y) := by
  refine ⟨F6, LPsh F6, lamCone F6, (⟨true, ()⟩ : O0 F6 false), (⟨false, ()⟩ : O0 F6 false),
    LPsh_str, LPsh_ps, ?_, ?_⟩
  · intro h
    have := congrArg Sigma.fst h
    exact Bool.noConfusion this
  · exact ⟨Quot.mk _ (Wd.gen (F := F6) (c := false) (j := false) (j' := true) ⟨Or.inr ⟨rfl, rfl⟩⟩ ())⟩

theorem cl4 (J C : SmallCat) (F : StrDiag J C) :
    ∃ (L : StrPSh C) (κ : StrPsCocone F L),
      IsWeakColimitStr F L κ ∧ IsWeakColimitPs F (inclObj L) (inclCocone κ) :=
  ⟨LPsh F, lamCone F, LPsh_str, LPsh_ps⟩


theorem g_solve {G : Grpd} {a b c d : G.Obj} {f : G.Mor a b} {t : G.Mor b d} {s : G.Mor a c}
    {g : G.Mor c d} (h : G.comp f t = G.comp s g) : t = G.comp (G.inv f) (G.comp s g) := by
  rw [← h, ← G.assoc, G.inv_comp, G.id_comp]

theorem g_conj {G : Grpd} {w w' v v' : G.Obj}
    {P : G.Mor w w'} {P0 : G.Mor v v'} {E : G.Mor v w} {E' : G.Mor v' w'}
    {u u' z z' : G.Obj} {Q : G.Mor u u'} {Q0 : G.Mor z z'} {Fm : G.Mor z u} {Fm' : G.Mor z' u'}
    {N : G.Mor v z} {N' : G.Mor v' z'}
    (h1 : G.comp P0 E' = G.comp E P) (h2 : G.comp Q0 Fm' = G.comp Fm Q)
    (h3 : G.comp P0 N' = G.comp N Q0) :
    G.comp P (G.comp (G.inv E') (G.comp N' Fm')) = G.comp (G.comp (G.inv E) (G.comp N Fm)) Q := by
  have hP : P = G.comp (G.inv E) (G.comp P0 E') := g_solve h1.symm
  rw [hP, G.assoc, G.assoc, ← G.assoc E' (G.inv E'), G.comp_inv, G.id_comp, ← G.assoc P0, h3,
    G.assoc, h2, G.assoc, G.assoc]

abbrev idN (P : StrPSh C) : StrNat P P where
  comp _ := GrpdFun.idFun _
  nat_obj _ _ := rfl
  nat_mor {_ _} _ {_ _} _ := ((P.obj _).comp_id _).trans ((P.obj _).id_comp _).symm

theorem g_rassoc {G : Grpd} {a b c d e : G.Obj} {f : G.Mor a b} {g : G.Mor b c} {f' : G.Mor a d}
    {g' : G.Mor d c} (h : G.comp f g = G.comp f' g') (k : G.Mor c e) :
    G.comp f (G.comp g k) = G.comp f' (G.comp g' k) := by
  rw [← G.assoc, h, G.assoc]

theorem g_big {H : Grpd} {x1 x2 y1 y2 z1 z2 u1 u2 t1 t2 s1 s2 : H.Obj}
    {E1 : H.Mor x1 x2} {Ac : H.Mor x2 y2} {Ab : H.Mor x1 y1} {Aw1 : H.Mor y1 t1}
    {Aw2 : H.Mor t1 s1} {E2 : H.Mor s1 y2}
    {Fb1 : H.Mor z1 z2} {Bc : H.Mor z2 u2} {Bb : H.Mor z1 u1} {Bw1 : H.Mor u1 t2}
    {Bw2 : H.Mor t2 s2} {F2 : H.Mor s2 u2}
    {N : H.Mor x1 z1} {Nq : H.Mor t1 t2} {Np : H.Mor s1 s2}
    (H1 : H.comp E1 Ac = H.comp Ab (H.comp (H.comp Aw1 Aw2) E2))
    (H2 : H.comp Fb1 Bc = H.comp Bb (H.comp (H.comp Bw1 Bw2) F2))
    (H4 : H.comp N (H.comp Bb Bw1) = H.comp (H.comp Ab Aw1) Nq)
    (H5 : H.comp Aw2 Np = H.comp Nq Bw2) :
    H.comp (H.comp (H.inv E1) (H.comp N Fb1)) Bc =
      H.comp Ac (H.comp (H.inv E2) (H.comp Np F2)) := by
  rw [g_solve H1]
  simp only [H.assoc] at H2 H4 ⊢
  rw [H2, ← H.assoc E2 (H.inv E2), H.comp_inv, H.id_comp, g_rassoc H5]
  rw [← H.assoc Bb Bw1, ← H.assoc N, H4]
  simp only [H.assoc]

section Five
variable {W : StrPSh C} (κ : StrPsCocone F W) (a : StrNat W (LPsh F))
  (m : StrPsCoconeMod (restrictStr κ a) (lamCone F))

def nMod : StrPsCoconeMod (restrictStr κ (StrNat.compNat a (liftStr κ))) (restrictStr κ (idN W)) where
  atLeg j :=
    { atObj := fun c =>
        { app := fun x => ((liftStr κ).comp c).map (((m.atLeg j).atObj c).app x)
          nat := fun {x y} φ => by
            have h := congrArg ((liftStr κ).comp c).map (((m.atLeg j).atObj c).nat φ)
            rw [GrpdFun.map_comp, GrpdFun.map_comp] at h
            exact h }
      mod_nat := fun {c' c} f x => by
        have h1 := (liftStr κ).nat_mor f (((m.atLeg j).atObj c).app x)
        have h2 := congrArg ((liftStr κ).comp c').map ((m.atLeg j).mod_nat f x)
        rw [GrpdFun.map_comp, GrpdFun.map_comp, eqMap', eqMap', eqSelf,
          (W.obj c').comp_id] at h2
        change (W.obj c').comp ((W.map f).map (((liftStr κ).comp c).map _)) (eqToMor _) =
          (W.obj c').comp (eqToMor _) _
        rw [h1]
        change (W.obj c').comp (eqToMor _) (((liftStr κ).comp c').map ((LmapF f).map _)) = _
        rw [h2, eqT'] }
  compat u c x := by
    have h := congrArg ((liftStr κ).comp c).map (m.compat u c x)
    rw [GrpdFun.map_comp, GrpdFun.map_comp] at h
    exact h

theorem eq_aux {K H G' : Grpd} (Ψ : GrpdFun K H) (Φ : GrpdFun H G') {p : G'.Obj} {y1 : H.Obj}
    {k1 k2 : K.Obj} {z : G'.Obj} (Cm : G'.Mor p (Φ.obj y1)) (A : y1 = Ψ.obj k1) (B : k1 = k2)
    (M : G'.Mor (Φ.obj (Ψ.obj k2)) z) :
    G'.comp Cm (G'.comp (eqToMor (congrArg Φ.obj (A.trans (congrArg Ψ.obj B)))) M) =
      G'.comp (G'.comp (G'.comp Cm (Φ.map (eqToMor A))) (Φ.map (Ψ.map (eqToMor B)))) M := by
  cases B
  rw [eqSelf, Ψ.map_id, Φ.map_id, G'.comp_id, eqMap', G'.assoc]

def esMod {G : PsPSh C} (θ : PsPsCocone F G) :
    PsPsCoconeMod (restrictPs (inclCocone κ) (PsNat.compNat (inclNat a) (liftPs θ))) θ where
  atLeg j :=
    { atObj := fun c =>
        { app := fun x => ((liftPs θ).comp c).map (((m.atLeg j).atObj c).app x)
          nat := fun {x y} φ => by
            have h := congrArg ((liftPs θ).comp c).map (((m.atLeg j).atObj c).nat φ)
            rw [GrpdFun.map_comp, GrpdFun.map_comp] at h
            exact h }
      mod_coh := fun {c' c} f x => by
        have h1 := (liftPs θ).coh_nat f (((m.atLeg j).atObj c).app x)
        have h2 := congrArg ((liftPs θ).comp c').map ((m.atLeg j).mod_nat f x)
        rw [GrpdFun.map_comp, GrpdFun.map_comp, eqMap', eqMap', eqSelf,
          (G.obj c').comp_id] at h2
        refine h1.trans ?_
        change (G.obj c').comp _ (((liftPs θ).comp c').map ((LmapF f).map _)) =
          (G.obj c').comp ((G.obj c').comp ((G.obj c').comp _ (((liftPs θ).comp c').map (eqToMor _)))
            (((liftPs θ).comp c').map ((a.comp c').map (eqToMor _)))) _
        rw [h2]
        exact eq_aux (a.comp c') ((liftPs θ).comp c') _ (a.nat_obj f ((κ.leg j).comp c |>.obj x))
          ((κ.leg j).nat_obj f x) _ }
  compat u c x := by
    have h := congrArg ((liftPs θ).comp c).map (m.compat u c x)
    rw [GrpdFun.map_comp, GrpdFun.map_comp] at h
    exact h

variable {G : PsPSh C} {α β : PsNat (inclObj W) G}
  (n' : PsPsCoconeMod (restrictPs (inclCocone κ) α) (restrictPs (inclCocone κ) β))

abbrev Nf (c : C.Obj) (p : O0 F c) :
    (G.obj c).Mor ((α.comp c).obj (((liftStr κ).comp c).obj p))
      ((β.comp c).obj (((liftStr κ).comp c).obj p)) :=
  ((n'.atLeg p.1).atObj c).app p.2

theorem Nnat (c : C.Obj) {p q : O0 F c} (g : (LG F c).Mor p q) :
    (G.obj c).comp ((α.comp c).map (((liftStr κ).comp c).map g)) (Nf κ n' c q) =
      (G.obj c).comp (Nf κ n' c p) ((β.comp c).map (((liftStr κ).comp c).map g)) :=
  natOfGen (GrpdFun.compFun ((liftStr κ).comp c) (α.comp c))
    (GrpdFun.compFun ((liftStr κ).comp c) (β.comp c)) (Nf κ n' c)
    (fun j _ _ φ => ((n'.atLeg j).atObj c).nat φ) (fun _ _ u x => (n'.compat u c x).symm) g

theorem NmodCoh {c' c : C.Obj} (f : C.Mor c' c) (p : O0 F c) :
    (G.obj c').comp ((G.map f).map (Nf κ n' c p))
      ((G.obj c').comp (β.coh f (((liftStr κ).comp c).obj p))
        ((β.comp c').map (eqToMor ((liftStr κ).nat_obj f p)))) =
    (G.obj c').comp ((G.obj c').comp (α.coh f (((liftStr κ).comp c).obj p))
        ((α.comp c').map (eqToMor ((liftStr κ).nat_obj f p)))) (Nf κ n' c' (mo f p)) := by
  rcases p with ⟨j, x⟩
  exact (n'.atLeg j).mod_coh f x

variable (e : StrMod (StrNat.compNat a (liftStr κ)) (idN W))

theorem hZ {c' c : C.Obj} (f : C.Mor c' c) (w : (W.obj c).Obj) :
    (W.map f).map ((e.atObj c).app w) =
      (W.obj c').comp ((W.obj c').comp (eqToMor ((liftStr κ).nat_obj f ((a.comp c).obj w)))
        (((liftStr κ).comp c').map (eqToMor (a.nat_obj f w)))) ((e.atObj c').app ((W.map f).obj w)) := by
  have h := e.mod_nat f w
  rw [eqSelf, (W.obj c').comp_id] at h
  rw [h, eqMap', eqTr]

def muMod : PsMod α β where
  atObj c :=
    { app := fun w => (G.obj c).comp ((G.obj c).inv ((α.comp c).map ((e.atObj c).app w)))
        ((G.obj c).comp (Nf κ n' c ((a.comp c).obj w)) ((β.comp c).map ((e.atObj c).app w)))
      nat := fun {w w'} φ => by
        refine g_conj ?_ ?_ (Nnat κ n' c ((a.comp c).map φ))
        · rw [← GrpdFun.map_comp, ← GrpdFun.map_comp]
          exact congrArg (α.comp c).map ((e.atObj c).nat φ)
        · rw [← GrpdFun.map_comp, ← GrpdFun.map_comp]
          exact congrArg (β.comp c).map ((e.atObj c).nat φ) }
  mod_coh {c' c} f w := by
    rw [GrpdFun.map_comp, GrpdFun.map_comp, gf_map_inv]
    refine g_big (Aw1 := (α.comp c').map (eqToMor ((liftStr κ).nat_obj f ((a.comp c).obj w))))
      (Aw2 := (α.comp c').map (((liftStr κ).comp c').map (eqToMor (a.nat_obj f w))))
      (Bw1 := (β.comp c').map (eqToMor ((liftStr κ).nat_obj f ((a.comp c).obj w))))
      (Bw2 := (β.comp c').map (((liftStr κ).comp c').map (eqToMor (a.nat_obj f w))))
      ?_ ?_ (NmodCoh κ n' f ((a.comp c).obj w)) (Nnat κ n' c' (eqToMor (a.nat_obj f w)))
    · rw [← GrpdFun.map_comp, ← GrpdFun.map_comp, ← hZ κ a e f w]
      exact α.coh_nat f ((e.atObj c).app w)
    · rw [← GrpdFun.map_comp, ← GrpdFun.map_comp, ← hZ κ a e f w]
      exact β.coh_nat f ((e.atObj c).app w)

theorem muMod_restr
    (he : ∀ j c x, (e.atObj c).app (((κ.leg j).comp c).obj x) =
      ((liftStr κ).comp c).map (((m.atLeg j).atObj c).app x)) :
    restrictPsMod (inclCocone κ) (muMod κ a n' e) = n' := by
  apply psCM_ext
  intro j c x
  show (G.obj c).comp ((G.obj c).inv ((α.comp c).map ((e.atObj c).app (((κ.leg j).comp c).obj x))))
    ((G.obj c).comp (Nf κ n' c ((a.comp c).obj (((κ.leg j).comp c).obj x)))
      ((β.comp c).map ((e.atObj c).app (((κ.leg j).comp c).obj x)))) = Nf κ n' c ⟨j, x⟩
  rw [he, ← Nnat κ n' c (((m.atLeg j).atObj c).app x), ← (G.obj c).assoc, (G.obj c).inv_comp,
    (G.obj c).id_comp]

theorem mu_inj (a' : StrNat W (LPsh F)) (e' : StrMod (StrNat.compNat a' (liftStr κ)) (idN W))
    (μ ν : PsMod α β)
    (h : restrictPsMod (inclCocone κ) μ = restrictPsMod (inclCocone κ) ν) : μ = ν := by
  apply psMod_ext
  intro c w
  have k : ∀ μ : PsMod α β, (μ.atObj c).app w =
      (G.obj c).comp ((G.obj c).inv ((α.comp c).map ((e'.atObj c).app w)))
        ((G.obj c).comp ((μ.atObj c).app (((liftStr κ).comp c).obj ((a'.comp c).obj w)))
          ((β.comp c).map ((e'.atObj c).app w))) :=
    fun μ => g_solve ((μ.atObj c).nat ((e'.atObj c).app w))
  rw [k μ, k ν]
  have := congrArg (fun r : PsPsCoconeMod _ _ =>
    ((r.atLeg ((a'.comp c).obj w).1).atObj c).app ((a'.comp c).obj w).2) h
  exact congrArg (fun z => (G.obj c).comp _ ((G.obj c).comp z _)) this

end Five

theorem cl5 (J C : SmallCat) (F : StrDiag J C) (W : StrPSh C) (κ : StrPsCocone F W)
    (hW : IsWeakColimitStr F W κ) : IsWeakColimitPs F (inclObj W) (inclCocone κ) := by
  obtain ⟨a, ⟨m⟩⟩ := (hW (LPsh F)).1 (lamCone F)
  obtain ⟨e, he⟩ := ((hW W).2 (StrNat.compNat a (liftStr κ)) (idN W)).2 (nMod κ a m)
  have he' : ∀ j c x, (e.atObj c).app (((κ.leg j).comp c).obj x) =
      ((liftStr κ).comp c).map (((m.atLeg j).atObj c).app x) := fun j c x =>
    congrArg (fun r : StrPsCoconeMod _ _ => ((r.atLeg j).atObj c).app x) he
  intro G
  exact ⟨fun θ => ⟨_, ⟨esMod κ a m θ⟩⟩, fun α β =>
    ⟨mu_inj κ a e, fun n' => ⟨muMod κ a n' e, muMod_restr κ a m n' e he'⟩⟩⟩

end OMA.S_mo_42030

theorem OMA.solution : type_of% @OMA.S_mo_42030.main :=
  ⟨OMA.S_mo_42030.cl1, OMA.S_mo_42030.cl2, OMA.S_mo_42030.cl3, OMA.S_mo_42030.cl4,
    OMA.S_mo_42030.cl5, OMA.S_mo_42030.cl6⟩
