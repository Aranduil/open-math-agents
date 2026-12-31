import OMAStatements.S_mo_474549
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_474549

universe u

theorem hc_congr (B : Strict2Cat.{u}) {X Y Z : B.Obj}
    {g1 g1' g2 g2' : B.Hom Y Z} {f1 f1' f2 f2' : B.Hom X Y}
    (hg : g1 = g2) (hg' : g1' = g2') (hf : f1 = f2) (hf' : f1' = f2')
    {β1 : B.Cell g1 g1'} {β2 : B.Cell g2 g2'} {α1 : B.Cell f1 f1'} {α2 : B.Cell f2 f2'}
    (hb : HEq β1 β2) (ha : HEq α1 α2) : HEq (B.hcomp β1 α1) (B.hcomp β2 α2) := by
  subst hg hg' hf hf'; cases eq_of_heq hb; cases eq_of_heq ha; rfl

theorem vc_congr (B : Strict2Cat.{u}) {X Y : B.Obj}
    {f1 g1 h1 f2 g2 h2 : B.Hom X Y}
    (hf : f1 = f2) (hg : g1 = g2) (hh : h1 = h2)
    {β1 : B.Cell g1 h1} {β2 : B.Cell g2 h2} {α1 : B.Cell f1 g1} {α2 : B.Cell f2 g2}
    (hb : HEq β1 β2) (ha : HEq α1 α2) : HEq (B.vcomp β1 α1) (B.vcomp β2 α2) := by
  subst hf hg hh; cases eq_of_heq hb; cases eq_of_heq ha; rfl

theorem id2_congr (B : Strict2Cat.{u}) {X Y : B.Obj} {f g : B.Hom X Y} (h : f = g) :
    HEq (B.id2 f) (B.id2 g) := by subst h; rfl

theorem id2_comp_heq (B : Strict2Cat.{u}) {X Y Z : B.Obj} (g : B.Hom Y Z) (f : B.Hom X Y) :
    HEq (B.id2 (B.comp1 g f)) (B.hcomp (B.id2 g) (B.id2 f)) := heq_of_eq (B.hcomp_id2 g f).symm

theorem NT_ext {A B : Strict2Cat.{u}} {F G : Strict2Functor A B} {α β : Strict2NatTrans F G}
    (h : ∀ a, α.app a = β.app a) : α = β := by
  cases α; cases β; congr; funext a; exact h a

theorem Mod_ext {A B : Strict2Cat.{u}} {F G : Strict2Functor A B} {α β : Strict2NatTrans F G}
    {m n : Modification α β} (h : ∀ a, m.comp a = n.comp a) : m = n := by
  cases m; cases n; congr; funext a; exact h a

theorem Mod_hext {A B : Strict2Cat.{u}} {F G : Strict2Functor A B}
    {α β α' β' : Strict2NatTrans F G} (hα : α = α') (hβ : β = β')
    (m : Modification α β) (n : Modification α' β') (h : ∀ a, HEq (m.comp a) (n.comp a)) :
    HEq m n := by
  subst hα hβ; exact heq_of_eq (Mod_ext fun a => eq_of_heq (h a))

section IH
variable {A B : Strict2Cat.{u}}

def NTid (F : Strict2Functor A B) : Strict2NatTrans F F where
  app a := B.id1 (F.obj a)
  nat1 u := by rw [B.id1_comp1, B.comp1_id1]
  nat2 φ := (B.id1_hcomp _).trans (B.hcomp_id1 _).symm

def NTcomp {F G K : Strict2Functor A B} (β : Strict2NatTrans G K) (α : Strict2NatTrans F G) :
    Strict2NatTrans F K where
  app a := B.comp1 (β.app a) (α.app a)
  nat1 u := by rw [B.comp1_assoc, α.nat1, ← B.comp1_assoc, β.nat1, B.comp1_assoc]
  nat2 {a a' u u'} φ := by
    have e1 := hc_congr B rfl rfl rfl rfl (id2_comp_heq B (β.app a') (α.app a'))
      (HEq.refl (F.map2 φ))
    refine e1.trans ?_
    refine (B.hcomp_assoc _ _ _).trans ?_
    refine (hc_congr B rfl rfl (α.nat1 u) (α.nat1 u') HEq.rfl (α.nat2 φ)).trans ?_
    refine (B.hcomp_assoc _ _ _).symm.trans ?_
    refine (hc_congr B (β.nat1 u) (β.nat1 u') rfl rfl (β.nat2 φ) HEq.rfl).trans ?_
    refine (B.hcomp_assoc _ _ _).trans ?_
    exact hc_congr B rfl rfl rfl rfl HEq.rfl (id2_comp_heq B (β.app a) (α.app a)).symm

def Mid {F G : Strict2Functor A B} (α : Strict2NatTrans F G) : Modification α α where
  comp a := B.id2 (α.app a)
  mod_nat u := by
    rw [B.hcomp_id2, B.hcomp_id2]
    exact id2_congr B (α.nat1 u)

def Mvcomp {F G : Strict2Functor A B} {α β γ : Strict2NatTrans F G}
    (n : Modification β γ) (m : Modification α β) : Modification α γ where
  comp a := B.vcomp (n.comp a) (m.comp a)
  mod_nat {a a'} u := by
    rw [← B.id2_vcomp (B.id2 (F.map1 u)), ← B.interchange, ← B.id2_vcomp (B.id2 (G.map1 u)),
      ← B.interchange]
    exact vc_congr B (α.nat1 u) (β.nat1 u) (γ.nat1 u) (n.mod_nat u) (m.mod_nat u)

def Mhcomp {F G K : Strict2Functor A B} {β β' : Strict2NatTrans G K} {α α' : Strict2NatTrans F G}
    (n : Modification β β') (m : Modification α α') :
    Modification (NTcomp β α) (NTcomp β' α') where
  comp a := B.hcomp (n.comp a) (m.comp a)
  mod_nat {a a'} u := by
    refine (B.hcomp_assoc _ _ _).trans ?_
    refine (hc_congr B rfl rfl (α.nat1 u) (α'.nat1 u) HEq.rfl (m.mod_nat u)).trans ?_
    refine (B.hcomp_assoc _ _ _).symm.trans ?_
    refine (hc_congr B (β.nat1 u) (β'.nat1 u) rfl rfl (n.mod_nat u) HEq.rfl).trans ?_
    exact B.hcomp_assoc _ _ _

def IH (A B : Strict2Cat.{u}) : Strict2Cat.{u} where
  Obj := Strict2Functor A B
  Hom F G := Strict2NatTrans F G
  id1 := NTid
  comp1 := NTcomp
  id1_comp1 f := NT_ext fun a => B.id1_comp1 _
  comp1_id1 f := NT_ext fun a => B.comp1_id1 _
  comp1_assoc h g f := NT_ext fun a => B.comp1_assoc _ _ _
  Cell α β := Modification α β
  id2 := Mid
  vcomp := Mvcomp
  id2_vcomp α := Mod_ext fun a => B.id2_vcomp _
  vcomp_id2 α := Mod_ext fun a => B.vcomp_id2 _
  vcomp_assoc γ β α := Mod_ext fun a => B.vcomp_assoc _ _ _
  hcomp := Mhcomp
  hcomp_id2 g f := Mod_ext fun a => B.hcomp_id2 _ _
  interchange β' β α' α := Mod_ext fun a => B.interchange _ _ _ _
  id1_hcomp α := Mod_hext (NT_ext fun a => B.id1_comp1 _) (NT_ext fun a => B.id1_comp1 _) _ _
    fun a => B.id1_hcomp _
  hcomp_id1 α := Mod_hext (NT_ext fun a => B.comp1_id1 _) (NT_ext fun a => B.comp1_id1 _) _ _
    fun a => B.hcomp_id1 _
  hcomp_assoc γ β α := Mod_hext (NT_ext fun a => B.comp1_assoc _ _ _)
    (NT_ext fun a => B.comp1_assoc _ _ _) _ _ fun a => B.hcomp_assoc _ _ _

def IHspec (A B : Strict2Cat.{u}) : IsInternalHom2Cat A B (IH A B) where
  e0 := Equiv.refl _
  e1 := Equiv.refl _
  e2 := Equiv.refl _
  e1_id _ _ := rfl
  e1_comp _ _ _ := rfl
  e2_id _ _ := rfl
  e2_vcomp _ _ _ := rfl
  e2_hcomp _ _ _ := HEq.rfl

end IH


theorem map2_congr {C D : Strict2Cat.{u}} (F : Strict2Functor C D) {X Y : C.Obj}
    {f1 g1 f2 g2 : C.Hom X Y} (hf : f1 = f2) (hg : g1 = g2)
    {a1 : C.Cell f1 g1} {a2 : C.Cell f2 g2} (h : HEq a1 a2) : HEq (F.map2 a1) (F.map2 a2) := by
  subst hf hg; cases eq_of_heq h; rfl

theorem pcell_heq (C A : Strict2Cat.{u}) {X Y : (Prod2Cat C A).Obj}
    {f1 g1 f2 g2 : (Prod2Cat C A).Hom X Y} (hf : f1 = f2) (hg : g1 = g2)
    {a1 : C.Cell f1.1 g1.1} {a2 : C.Cell f2.1 g2.1} {b1 : A.Cell f1.2 g1.2} {b2 : A.Cell f2.2 g2.2}
    (ha : HEq a1 a2) (hb : HEq b1 b2) :
    HEq ((a1, b1) : (Prod2Cat C A).Cell f1 g1) ((a2, b2) : (Prod2Cat C A).Cell f2 g2) := by
  subst hf hg; cases eq_of_heq ha; cases eq_of_heq hb; rfl

theorem mod_comp_heq {A B : Strict2Cat.{u}} {F G : Strict2Functor A B}
    {α β α' β' : Strict2NatTrans F G} (hα : α = α') (hβ : β = β')
    {m : Modification α β} {n : Modification α' β'} (h : HEq m n) (a : A.Obj) :
    HEq (m.comp a) (n.comp a) := by
  subst hα hβ; cases eq_of_heq h; rfl

section Curry
variable {C A B : Strict2Cat.{u}}

def curryObj (F : Strict2Functor (Prod2Cat C A) B) (c : C.Obj) : Strict2Functor A B where
  obj a := F.obj (c, a)
  map1 {a a'} u := F.map1 (X := (c, a)) (Y := (c, a')) (C.id1 c, u)
  map1_id a := F.map1_id (c, a)
  map1_comp {a0 a1 a2} v u :=
    (congrArg (F.map1 (X := (c, a0)) (Y := (c, a2)))
      (Prod.ext (C.id1_comp1 (C.id1 c)).symm rfl :
        ((C.id1 c, A.comp1 v u) : (Prod2Cat C A).Hom (c, a0) (c, a2)) =
          (Prod2Cat C A).comp1 (X := (c, a0)) (Y := (c, a1)) (Z := (c, a2))
            (C.id1 c, v) (C.id1 c, u))).trans (F.map1_comp _ _)
  map2 {a a' u u'} φ := F.map2 (X := (c, a)) (Y := (c, a')) (f := (C.id1 c, u)) (g := (C.id1 c, u'))
    (C.id2 (C.id1 c), φ)
  map2_id {a a'} u := F.map2_id (X := (c, a)) (Y := (c, a')) (C.id1 c, u)
  map2_vcomp {a a' u v w} ψ φ := by
    refine Eq.trans ?_ (F.map2_vcomp (X := (c, a)) (Y := (c, a')) (f := (C.id1 c, u))
      (g := (C.id1 c, v)) (h := (C.id1 c, w)) (C.id2 (C.id1 c), ψ) (C.id2 (C.id1 c), φ))
    exact congrArg _ (Prod.ext (C.id2_vcomp _).symm rfl)
  map2_hcomp {a0 a1 a2 v v' u u'} ψ φ := by
    refine HEq.trans ?_ (F.map2_hcomp (X := (c, a0)) (Y := (c, a1)) (Z := (c, a2))
      (g := (C.id1 c, v)) (g' := (C.id1 c, v')) (f := (C.id1 c, u)) (f' := (C.id1 c, u'))
      (C.id2 (C.id1 c), ψ) (C.id2 (C.id1 c), φ))
    have e1 : ((C.id1 c, A.comp1 v u) : (Prod2Cat C A).Hom (c, a0) (c, a2)) =
        (C.comp1 (C.id1 c) (C.id1 c), A.comp1 v u) := Prod.ext (C.id1_comp1 _).symm rfl
    have e2 : ((C.id1 c, A.comp1 v' u') : (Prod2Cat C A).Hom (c, a0) (c, a2)) =
        (C.comp1 (C.id1 c) (C.id1 c), A.comp1 v' u') := Prod.ext (C.id1_comp1 _).symm rfl
    refine map2_congr F e1 e2 ?_
    refine pcell_heq C A e1 e2 ?_ HEq.rfl
    exact (id2_congr C (C.id1_comp1 _).symm).trans (heq_of_eq (C.hcomp_id2 _ _).symm)

def curryNT (F : Strict2Functor (Prod2Cat C A) B) {c c' : C.Obj} (f : C.Hom c c') :
    Strict2NatTrans (curryObj F c) (curryObj F c') where
  app a := F.map1 (X := (c, a)) (Y := (c', a)) (f, A.id1 a)
  nat1 {a a'} u := by
    show B.comp1 (F.map1 (X := (c, a')) (Y := (c', a')) (f, A.id1 a'))
        (F.map1 (X := (c, a)) (Y := (c, a')) (C.id1 c, u)) =
      B.comp1 (F.map1 (X := (c', a)) (Y := (c', a')) (C.id1 c', u))
        (F.map1 (X := (c, a)) (Y := (c', a)) (f, A.id1 a))
    refine (F.map1_comp (X := (c, a)) (Y := (c, a')) (Z := (c', a'))
      (f, A.id1 a') (C.id1 c, u)).symm.trans (Eq.trans ?_
      (F.map1_comp (X := (c, a)) (Y := (c', a)) (Z := (c', a')) (C.id1 c', u) (f, A.id1 a)))
    exact congrArg _ (Prod.ext ((C.comp1_id1 f).trans (C.id1_comp1 f).symm)
      ((A.id1_comp1 u).trans (A.comp1_id1 u).symm))
  nat2 {a a' u u'} φ := by
    have hL : HEq (B.hcomp (B.id2 (F.map1 (X := (c, a')) (Y := (c', a')) (f, A.id1 a')))
        (F.map2 (X := (c, a)) (Y := (c, a')) (f := (C.id1 c, u)) (g := (C.id1 c, u'))
          (C.id2 (C.id1 c), φ)))
        (F.map2 (X := (c, a)) (Y := (c', a')) (f := (f, u)) (g := (f, u')) (C.id2 f, φ)) := by
      refine (hc_congr B rfl rfl rfl rfl (heq_of_eq (F.map2_id (X := (c, a')) (Y := (c', a'))
        (f, A.id1 a')).symm) HEq.rfl).trans ?_
      refine (F.map2_hcomp (X := (c, a)) (Y := (c, a')) (Z := (c', a'))
        (g := (f, A.id1 a')) (g' := (f, A.id1 a')) (f := (C.id1 c, u)) (f' := (C.id1 c, u'))
        (C.id2 f, A.id2 (A.id1 a')) (C.id2 (C.id1 c), φ)).symm.trans ?_
      have e1 : ((C.comp1 f (C.id1 c), A.comp1 (A.id1 a') u) : (Prod2Cat C A).Hom (c, a) (c', a'))
          = (f, u) := Prod.ext (C.comp1_id1 f) (A.id1_comp1 u)
      have e2 : ((C.comp1 f (C.id1 c), A.comp1 (A.id1 a') u') : (Prod2Cat C A).Hom (c, a) (c', a'))
          = (f, u') := Prod.ext (C.comp1_id1 f) (A.id1_comp1 u')
      refine map2_congr F e1 e2 (pcell_heq C A e1 e2 ?_ ?_)
      · exact (heq_of_eq (C.hcomp_id2 _ _)).trans (id2_congr C (C.comp1_id1 f))
      · exact A.id1_hcomp φ
    have hR : HEq (B.hcomp
        (F.map2 (X := (c', a)) (Y := (c', a')) (f := (C.id1 c', u)) (g := (C.id1 c', u'))
          (C.id2 (C.id1 c'), φ))
        (B.id2 (F.map1 (X := (c, a)) (Y := (c', a)) (f, A.id1 a))))
        (F.map2 (X := (c, a)) (Y := (c', a')) (f := (f, u)) (g := (f, u')) (C.id2 f, φ)) := by
      refine (hc_congr B rfl rfl rfl rfl HEq.rfl (heq_of_eq (F.map2_id (X := (c, a)) (Y := (c', a))
        (f, A.id1 a)).symm)).trans ?_
      refine (F.map2_hcomp (X := (c, a)) (Y := (c', a)) (Z := (c', a'))
        (g := (C.id1 c', u)) (g' := (C.id1 c', u')) (f := (f, A.id1 a)) (f' := (f, A.id1 a))
        (C.id2 (C.id1 c'), φ) (C.id2 f, A.id2 (A.id1 a))).symm.trans ?_
      have e1 : ((C.comp1 (C.id1 c') f, A.comp1 u (A.id1 a)) : (Prod2Cat C A).Hom (c, a) (c', a'))
          = (f, u) := Prod.ext (C.id1_comp1 f) (A.comp1_id1 u)
      have e2 : ((C.comp1 (C.id1 c') f, A.comp1 u' (A.id1 a)) : (Prod2Cat C A).Hom (c, a) (c', a'))
          = (f, u') := Prod.ext (C.id1_comp1 f) (A.comp1_id1 u')
      refine map2_congr F e1 e2 (pcell_heq C A e1 e2 ?_ ?_)
      · exact (heq_of_eq (C.hcomp_id2 _ _)).trans (id2_congr C (C.id1_comp1 f))
      · exact A.hcomp_id1 φ
    exact hL.trans hR.symm

def curryMod (F : Strict2Functor (Prod2Cat C A) B) {c c' : C.Obj} {f f' : C.Hom c c'}
    (γ : C.Cell f f') : Modification (curryNT F f) (curryNT F f') where
  comp a := F.map2 (X := (c, a)) (Y := (c', a)) (f := (f, A.id1 a)) (g := (f', A.id1 a))
    (γ, A.id2 (A.id1 a))
  mod_nat {a a'} u := by
    have hL : HEq (B.hcomp
        (F.map2 (X := (c, a')) (Y := (c', a')) (f := (f, A.id1 a')) (g := (f', A.id1 a'))
          (γ, A.id2 (A.id1 a')))
        (B.id2 (F.map1 (X := (c, a)) (Y := (c, a')) (C.id1 c, u))))
        (F.map2 (X := (c, a)) (Y := (c', a')) (f := (f, u)) (g := (f', u)) (γ, A.id2 u)) := by
      refine (hc_congr B rfl rfl rfl rfl HEq.rfl (heq_of_eq (F.map2_id (X := (c, a)) (Y := (c, a'))
        (C.id1 c, u)).symm)).trans ?_
      refine (F.map2_hcomp (X := (c, a)) (Y := (c, a')) (Z := (c', a'))
        (g := (f, A.id1 a')) (g' := (f', A.id1 a')) (f := (C.id1 c, u)) (f' := (C.id1 c, u))
        (γ, A.id2 (A.id1 a')) (C.id2 (C.id1 c), A.id2 u)).symm.trans ?_
      have e1 : ((C.comp1 f (C.id1 c), A.comp1 (A.id1 a') u) : (Prod2Cat C A).Hom (c, a) (c', a'))
          = (f, u) := Prod.ext (C.comp1_id1 f) (A.id1_comp1 u)
      have e2 : ((C.comp1 f' (C.id1 c), A.comp1 (A.id1 a') u) : (Prod2Cat C A).Hom (c, a) (c', a'))
          = (f', u) := Prod.ext (C.comp1_id1 f') (A.id1_comp1 u)
      refine map2_congr F e1 e2 (pcell_heq C A e1 e2 ?_ ?_)
      · exact C.hcomp_id1 γ
      · exact (heq_of_eq (A.hcomp_id2 _ _)).trans (id2_congr A (A.id1_comp1 u))
    have hR : HEq (B.hcomp (B.id2 (F.map1 (X := (c', a)) (Y := (c', a')) (C.id1 c', u)))
        (F.map2 (X := (c, a)) (Y := (c', a)) (f := (f, A.id1 a)) (g := (f', A.id1 a))
          (γ, A.id2 (A.id1 a))))
        (F.map2 (X := (c, a)) (Y := (c', a')) (f := (f, u)) (g := (f', u)) (γ, A.id2 u)) := by
      refine (hc_congr B rfl rfl rfl rfl (heq_of_eq (F.map2_id (X := (c', a)) (Y := (c', a'))
        (C.id1 c', u)).symm) HEq.rfl).trans ?_
      refine (F.map2_hcomp (X := (c, a)) (Y := (c', a)) (Z := (c', a'))
        (g := (C.id1 c', u)) (g' := (C.id1 c', u)) (f := (f, A.id1 a)) (f' := (f', A.id1 a))
        (C.id2 (C.id1 c'), A.id2 u) (γ, A.id2 (A.id1 a))).symm.trans ?_
      have e1 : ((C.comp1 (C.id1 c') f, A.comp1 u (A.id1 a)) : (Prod2Cat C A).Hom (c, a) (c', a'))
          = (f, u) := Prod.ext (C.id1_comp1 f) (A.comp1_id1 u)
      have e2 : ((C.comp1 (C.id1 c') f', A.comp1 u (A.id1 a)) : (Prod2Cat C A).Hom (c, a) (c', a'))
          = (f', u) := Prod.ext (C.id1_comp1 f') (A.comp1_id1 u)
      refine map2_congr F e1 e2 (pcell_heq C A e1 e2 ?_ ?_)
      · exact C.id1_hcomp γ
      · exact (heq_of_eq (A.hcomp_id2 _ _)).trans (id2_congr A (A.comp1_id1 u))
    exact hL.trans hR.symm

def curry (F : Strict2Functor (Prod2Cat C A) B) : Strict2Functor C (IH A B) where
  obj := curryObj F
  map1 := curryNT F
  map1_id c := NT_ext fun a => F.map1_id (c, a)
  map1_comp {c0 c1 c2} g f := NT_ext fun a =>
    (congrArg (F.map1 (X := (c0, a)) (Y := (c2, a)))
      (Prod.ext rfl (A.id1_comp1 (A.id1 a)).symm :
        ((C.comp1 g f, A.id1 a) : (Prod2Cat C A).Hom (c0, a) (c2, a)) =
          (C.comp1 g f, A.comp1 (A.id1 a) (A.id1 a)))).trans
      (F.map1_comp (X := (c0, a)) (Y := (c1, a)) (Z := (c2, a)) (g, A.id1 a) (f, A.id1 a))
  map2 := curryMod F
  map2_id {c c'} f := Mod_ext fun a => F.map2_id (X := (c, a)) (Y := (c', a)) (f, A.id1 a)
  map2_vcomp {c c' f g h} β α := Mod_ext fun a => by
    refine Eq.trans ?_ (F.map2_vcomp (X := (c, a)) (Y := (c', a)) (f := (f, A.id1 a))
      (g := (g, A.id1 a)) (h := (h, A.id1 a)) (β, A.id2 (A.id1 a)) (α, A.id2 (A.id1 a)))
    exact congrArg _ (Prod.ext rfl (A.id2_vcomp _).symm)
  map2_hcomp {c0 c1 c2 g g' f f'} β α := by
    refine Mod_hext ?_ ?_ _ _ fun a => ?_
    · exact NT_ext fun a => (congrArg (F.map1 (X := (c0, a)) (Y := (c2, a)))
        (Prod.ext rfl (A.id1_comp1 (A.id1 a)).symm :
          ((C.comp1 g f, A.id1 a) : (Prod2Cat C A).Hom (c0, a) (c2, a)) =
            (C.comp1 g f, A.comp1 (A.id1 a) (A.id1 a)))).trans
        (F.map1_comp (X := (c0, a)) (Y := (c1, a)) (Z := (c2, a)) (g, A.id1 a) (f, A.id1 a))
    · exact NT_ext fun a => (congrArg (F.map1 (X := (c0, a)) (Y := (c2, a)))
        (Prod.ext rfl (A.id1_comp1 (A.id1 a)).symm :
          ((C.comp1 g' f', A.id1 a) : (Prod2Cat C A).Hom (c0, a) (c2, a)) =
            (C.comp1 g' f', A.comp1 (A.id1 a) (A.id1 a)))).trans
        (F.map1_comp (X := (c0, a)) (Y := (c1, a)) (Z := (c2, a)) (g', A.id1 a) (f', A.id1 a))
    · refine HEq.trans ?_ (F.map2_hcomp (X := (c0, a)) (Y := (c1, a)) (Z := (c2, a))
        (g := (g, A.id1 a)) (g' := (g', A.id1 a)) (f := (f, A.id1 a)) (f' := (f', A.id1 a))
        (β, A.id2 (A.id1 a)) (α, A.id2 (A.id1 a)))
      have e1 : ((C.comp1 g f, A.id1 a) : (Prod2Cat C A).Hom (c0, a) (c2, a)) =
          (C.comp1 g f, A.comp1 (A.id1 a) (A.id1 a)) := Prod.ext rfl (A.id1_comp1 _).symm
      have e2 : ((C.comp1 g' f', A.id1 a) : (Prod2Cat C A).Hom (c0, a) (c2, a)) =
          (C.comp1 g' f', A.comp1 (A.id1 a) (A.id1 a)) := Prod.ext rfl (A.id1_comp1 _).symm
      refine map2_congr F e1 e2 (pcell_heq C A e1 e2 HEq.rfl ?_)
      exact (id2_congr A (A.id1_comp1 _).symm).trans (heq_of_eq (A.hcomp_id2 _ _).symm)

end Curry

theorem keyMod {A B : Strict2Cat.{u}} {F G : Strict2Functor A B} {ν ν' : Strict2NatTrans F G}
    (m : Modification ν ν') {a a' : A.Obj} {u u' : A.Hom a a'} (φ : A.Cell u u') :
    HEq (B.hcomp (m.comp a') (F.map2 φ)) (B.hcomp (G.map2 φ) (m.comp a)) := by
  have h1 : B.hcomp (m.comp a') (F.map2 φ) =
      B.vcomp (B.hcomp (m.comp a') (B.id2 (F.map1 u'))) (B.hcomp (B.id2 (ν.app a')) (F.map2 φ)) := by
    rw [B.interchange, B.vcomp_id2, B.id2_vcomp]
  have h2 : B.hcomp (G.map2 φ) (m.comp a) =
      B.vcomp (B.hcomp (B.id2 (G.map1 u')) (m.comp a)) (B.hcomp (G.map2 φ) (B.id2 (ν.app a))) := by
    rw [B.interchange, B.vcomp_id2, B.id2_vcomp]
  rw [h1, h2]
  exact vc_congr B (ν.nat1 u) (ν.nat1 u') (ν'.nat1 u') (m.mod_nat u') (ν.nat2 φ)

section Uncurry
variable {C A B : Strict2Cat.{u}}

def uncurry (Φ : Strict2Functor C (IH A B)) : Strict2Functor (Prod2Cat C A) B where
  obj x := (Φ.obj x.1).obj x.2
  map1 {X Y} p := B.comp1 ((Φ.map1 p.1).app Y.2) ((Φ.obj X.1).map1 p.2)
  map1_id X := by
    show B.comp1 ((Φ.map1 (C.id1 X.1)).app X.2) ((Φ.obj X.1).map1 (A.id1 X.2)) = _
    rw [Φ.map1_id, (Φ.obj X.1).map1_id]
    exact B.id1_comp1 _
  map1_comp {X Y Z} g f := by
    show B.comp1 ((Φ.map1 (C.comp1 g.1 f.1)).app Z.2) ((Φ.obj X.1).map1 (A.comp1 g.2 f.2)) = _
    rw [Φ.map1_comp, (Φ.obj X.1).map1_comp]
    show B.comp1 (B.comp1 ((Φ.map1 g.1).app Z.2) ((Φ.map1 f.1).app Z.2))
      (B.comp1 ((Φ.obj X.1).map1 g.2) ((Φ.obj X.1).map1 f.2)) = _
    rw [B.comp1_assoc, ← B.comp1_assoc ((Φ.map1 f.1).app Z.2), (Φ.map1 f.1).nat1 g.2,
      B.comp1_assoc, B.comp1_assoc]
  map2 {X Y f g} γ := B.hcomp ((Φ.map2 γ.1).comp Y.2) ((Φ.obj X.1).map2 γ.2)
  map2_id {X Y} f := by
    show B.hcomp ((Φ.map2 (C.id2 f.1)).comp Y.2) ((Φ.obj X.1).map2 (A.id2 f.2)) = _
    rw [Φ.map2_id, (Φ.obj X.1).map2_id]
    exact B.hcomp_id2 _ _
  map2_vcomp {X Y f g h} β α := by
    show B.hcomp ((Φ.map2 (C.vcomp β.1 α.1)).comp Y.2) ((Φ.obj X.1).map2 (A.vcomp β.2 α.2)) = _
    rw [Φ.map2_vcomp, (Φ.obj X.1).map2_vcomp]
    exact (B.interchange _ _ _ _).symm
  map2_hcomp {X Y Z g g' f f'} β α := by
    show HEq (B.hcomp ((Φ.map2 (C.hcomp β.1 α.1)).comp Z.2)
      ((Φ.obj X.1).map2 (A.hcomp β.2 α.2))) _
    have hP := mod_comp_heq (Φ.map1_comp g.1 f.1) (Φ.map1_comp g'.1 f'.1)
      (Φ.map2_hcomp β.1 α.1) Z.2
    have hQ := (Φ.obj X.1).map2_hcomp β.2 α.2
    refine (hc_congr B ?_ ?_ ((Φ.obj X.1).map1_comp _ _) ((Φ.obj X.1).map1_comp _ _) hP hQ).trans ?_
    · exact congrArg (fun t => Strict2NatTrans.app t Z.2) (Φ.map1_comp g.1 f.1)
    · exact congrArg (fun t => Strict2NatTrans.app t Z.2) (Φ.map1_comp g'.1 f'.1)
    refine (B.hcomp_assoc _ _ _).trans ?_
    refine (hc_congr B rfl rfl (B.comp1_assoc _ _ _).symm (B.comp1_assoc _ _ _).symm HEq.rfl
      (B.hcomp_assoc _ _ _).symm).trans ?_
    refine (hc_congr B rfl rfl
      (congrArg (fun t => B.comp1 t ((Φ.obj X.1).map1 f.2)) ((Φ.map1 f.1).nat1 g.2))
      (congrArg (fun t => B.comp1 t ((Φ.obj X.1).map1 f'.2)) ((Φ.map1 f'.1).nat1 g'.2)) HEq.rfl
      (hc_congr B ((Φ.map1 f.1).nat1 g.2) ((Φ.map1 f'.1).nat1 g'.2) rfl rfl
        (keyMod (Φ.map2 α.1) β.2) HEq.rfl)).trans ?_
    refine (hc_congr B rfl rfl (B.comp1_assoc _ _ _) (B.comp1_assoc _ _ _) HEq.rfl
      (B.hcomp_assoc _ _ _)).trans ?_
    exact (B.hcomp_assoc _ _ _).symm

end Uncurry

theorem S2F_ext {C D : Strict2Cat.{u}} {F G : Strict2Functor C D} (hobj : F.obj = G.obj)
    (h1 : ∀ (X Y : C.Obj) (f : C.Hom X Y), HEq (F.map1 f) (G.map1 f))
    (h2 : ∀ (X Y : C.Obj) (f g : C.Hom X Y) (α : C.Cell f g), HEq (F.map2 α) (G.map2 α)) :
    F = G := by
  cases F with | mk o1 m1 _ _ n1 _ _ _ => cases G with | mk o2 m2 _ _ n2 _ _ _ =>
  cases hobj
  have e1 : @m1 = @m2 := by
    funext X Y f; exact eq_of_heq (h1 X Y f)
  cases e1
  have e2 : @n1 = @n2 := by
    funext X Y f g α; exact eq_of_heq (h2 X Y f g α)
  cases e2
  rfl

theorem NT_hext {A B : Strict2Cat.{u}} {F F' G G' : Strict2Functor A B} (hF : F = F') (hG : G = G')
    (α : Strict2NatTrans F G) (β : Strict2NatTrans F' G') (h : ∀ a, HEq (α.app a) (β.app a)) :
    HEq α β := by
  subst hF hG; exact heq_of_eq (NT_ext fun a => eq_of_heq (h a))

theorem Mod_hext' {A B : Strict2Cat.{u}} {F F' G G' : Strict2Functor A B} (hF : F = F') (hG : G = G')
    {α β : Strict2NatTrans F G} {α' β' : Strict2NatTrans F' G'} (hα : HEq α α') (hβ : HEq β β')
    (m : Modification α β) (n : Modification α' β') (h : ∀ a, HEq (m.comp a) (n.comp a)) :
    HEq m n := by
  subst hF hG; cases eq_of_heq hα; cases eq_of_heq hβ
  exact heq_of_eq (Mod_ext fun a => eq_of_heq (h a))

section Equiv
variable {C A B : Strict2Cat.{u}}

theorem uncurry_curry (F : Strict2Functor (Prod2Cat C A) B) : uncurry (curry F) = F := by
  refine S2F_ext rfl (fun X Y f => heq_of_eq ?_) (fun X Y f g γ => ?_)
  · show B.comp1 (F.map1 (X := (X.1, Y.2)) (Y := (Y.1, Y.2)) (f.1, A.id1 Y.2))
      (F.map1 (X := (X.1, X.2)) (Y := (X.1, Y.2)) (C.id1 X.1, f.2)) = F.map1 f
    refine (F.map1_comp (X := (X.1, X.2)) (Y := (X.1, Y.2)) (Z := (Y.1, Y.2))
      (f.1, A.id1 Y.2) (C.id1 X.1, f.2)).symm.trans ?_
    exact congrArg _ (Prod.ext (C.comp1_id1 _) (A.id1_comp1 _))
  · show HEq (B.hcomp (F.map2 (X := (X.1, Y.2)) (Y := (Y.1, Y.2)) (f := (f.1, A.id1 Y.2))
      (g := (g.1, A.id1 Y.2)) (γ.1, A.id2 (A.id1 Y.2)))
      (F.map2 (X := (X.1, X.2)) (Y := (X.1, Y.2)) (f := (C.id1 X.1, f.2)) (g := (C.id1 X.1, g.2))
        (C.id2 (C.id1 X.1), γ.2))) (F.map2 γ)
    refine (F.map2_hcomp (X := (X.1, X.2)) (Y := (X.1, Y.2)) (Z := (Y.1, Y.2))
      (g := (f.1, A.id1 Y.2)) (g' := (g.1, A.id1 Y.2)) (f := (C.id1 X.1, f.2))
      (f' := (C.id1 X.1, g.2)) _ _).symm.trans ?_
    have e1 : ((C.comp1 f.1 (C.id1 X.1), A.comp1 (A.id1 Y.2) f.2) : (Prod2Cat C A).Hom X Y) = f :=
      Prod.ext (C.comp1_id1 _) (A.id1_comp1 _)
    have e2 : ((C.comp1 g.1 (C.id1 X.1), A.comp1 (A.id1 Y.2) g.2) : (Prod2Cat C A).Hom X Y) = g :=
      Prod.ext (C.comp1_id1 _) (A.id1_comp1 _)
    exact map2_congr F e1 e2 (pcell_heq C A e1 e2 (C.hcomp_id1 γ.1) (A.id1_hcomp γ.2))

theorem curryObj_uncurry (Φ : Strict2Functor C (IH A B)) (c : C.Obj) :
    curryObj (uncurry Φ) c = Φ.obj c := by
  refine S2F_ext rfl (fun X Y f => heq_of_eq ?_) (fun X Y f g γ => ?_)
  · show B.comp1 ((Φ.map1 (C.id1 c)).app Y) ((Φ.obj c).map1 f) = _
    rw [Φ.map1_id]; exact B.id1_comp1 _
  · show HEq (B.hcomp ((Φ.map2 (C.id2 (C.id1 c))).comp Y) ((Φ.obj c).map2 γ)) _
    have h0 := heq_of_eq (congrArg
      (fun m : Modification (Φ.map1 (C.id1 c)) (Φ.map1 (C.id1 c)) => m.comp Y)
      (Φ.map2_id (C.id1 c)))
    have h1 : HEq ((Φ.map2 (C.id2 (C.id1 c))).comp Y) (B.id2 (B.id1 ((Φ.obj c).obj Y))) := by
      refine h0.trans ?_
      exact id2_congr B (congrArg (fun t => Strict2NatTrans.app t Y) (Φ.map1_id c))
    refine (hc_congr B (congrArg (fun t => Strict2NatTrans.app t Y) (Φ.map1_id c))
      (congrArg (fun t => Strict2NatTrans.app t Y) (Φ.map1_id c)) rfl rfl h1 HEq.rfl).trans ?_
    exact B.id1_hcomp _

theorem curry_uncurry (Φ : Strict2Functor C (IH A B)) : curry (uncurry Φ) = Φ := by
  have hobj : (curry (uncurry Φ)).obj = Φ.obj := funext (curryObj_uncurry Φ)
  refine S2F_ext hobj (fun X Y f => ?_) (fun X Y f g γ => ?_)
  · refine NT_hext (curryObj_uncurry Φ X) (curryObj_uncurry Φ Y) _ _ fun a => heq_of_eq ?_
    show B.comp1 ((Φ.map1 f).app a) ((Φ.obj X).map1 (A.id1 a)) = _
    rw [(Φ.obj X).map1_id]; exact B.comp1_id1 _
  · have hf : ∀ f : C.Hom X Y, HEq ((curry (uncurry Φ)).map1 f) (Φ.map1 f) := fun f =>
      NT_hext (curryObj_uncurry Φ X) (curryObj_uncurry Φ Y) _ _ fun a => heq_of_eq (by
        show B.comp1 ((Φ.map1 f).app a) ((Φ.obj X).map1 (A.id1 a)) = _
        rw [(Φ.obj X).map1_id]; exact B.comp1_id1 _)
    refine Mod_hext' (curryObj_uncurry Φ X) (curryObj_uncurry Φ Y) (hf f) (hf g) _ _ fun a => ?_
    show HEq (B.hcomp ((Φ.map2 γ).comp a) ((Φ.obj X).map2 (A.id2 (A.id1 a)))) _
    rw [(Φ.obj X).map2_id]
    refine (hc_congr B rfl rfl ((Φ.obj X).map1_id a) ((Φ.obj X).map1_id a) HEq.rfl
      (id2_congr B ((Φ.obj X).map1_id a))).trans ?_
    exact B.hcomp_id1 _

def curryEquiv (C A B : Strict2Cat.{u}) : Strict2Functor (Prod2Cat C A) B ≃ Strict2Functor C (IH A B) where
  toFun := curry
  invFun := uncurry
  left_inv := uncurry_curry
  right_inv := curry_uncurry

end Equiv

section Bil
variable {C A B : Strict2Cat.{u}}

def toBil (Φ : Strict2Functor C (IH A B)) : Bilinear2Functor C A B where
  obj c a := (Φ.obj c).obj a
  map1L a _ _ f := (Φ.map1 f).app a
  map1L_id a c := congrArg (fun t => Strict2NatTrans.app t a) (Φ.map1_id c)
  map1L_comp a _ _ _ g f := congrArg (fun t => Strict2NatTrans.app t a) (Φ.map1_comp g f)
  map2L a _ _ _ _ γ := (Φ.map2 γ).comp a
  map2L_id a _ _ f := congrArg (fun t : Modification (Φ.map1 f) (Φ.map1 f) => t.comp a) (Φ.map2_id f)
  map2L_vcomp a _ _ _ _ _ β α := congrArg (fun t => Modification.comp t a) (Φ.map2_vcomp β α)
  map2L_hcomp a _ _ _ _ _ _ _ β α :=
    mod_comp_heq (Φ.map1_comp _ _) (Φ.map1_comp _ _) (Φ.map2_hcomp β α) a
  map1R c _ _ u := (Φ.obj c).map1 u
  map1R_id c a := (Φ.obj c).map1_id a
  map1R_comp c _ _ _ v u := (Φ.obj c).map1_comp v u
  map2R c _ _ _ _ φ := (Φ.obj c).map2 φ
  map2R_id c _ _ u := (Φ.obj c).map2_id u
  map2R_vcomp c _ _ _ _ _ ψ φ := (Φ.obj c).map2_vcomp ψ φ
  map2R_hcomp c _ _ _ _ _ _ _ ψ φ := (Φ.obj c).map2_hcomp ψ φ
  interchange1 f u := (Φ.map1 f).nat1 u
  interchange12 f _ _ φ := (Φ.map1 f).nat2 φ
  interchange21 γ u := (Φ.map2 γ).mod_nat u

def bilObj (b : Bilinear2Functor C A B) (c : C.Obj) : Strict2Functor A B where
  obj a := b.obj c a
  map1 u := b.map1R c u
  map1_id a := b.map1R_id c a
  map1_comp v u := b.map1R_comp c v u
  map2 φ := b.map2R c φ
  map2_id u := b.map2R_id c u
  map2_vcomp ψ φ := b.map2R_vcomp c ψ φ
  map2_hcomp ψ φ := b.map2R_hcomp c ψ φ

def ofBil (b : Bilinear2Functor C A B) : Strict2Functor C (IH A B) where
  obj c := bilObj b c
  map1 f := { app := fun a => b.map1L a f, nat1 := fun u => b.interchange1 f u,
              nat2 := fun φ => b.interchange12 f φ }
  map1_id c := NT_ext fun a => b.map1L_id a c
  map1_comp g f := NT_ext fun a => b.map1L_comp a g f
  map2 γ := { comp := fun a => b.map2L a γ, mod_nat := fun u => b.interchange21 γ u }
  map2_id f := Mod_ext fun a => b.map2L_id a f
  map2_vcomp β α := Mod_ext fun a => b.map2L_vcomp a β α
  map2_hcomp β α := Mod_hext (NT_ext fun a => b.map1L_comp a _ _)
    (NT_ext fun a => b.map1L_comp a _ _) _ _ fun a => b.map2L_hcomp a β α

def bilEquiv (C A B : Strict2Cat.{u}) : Strict2Functor C (IH A B) ≃ Bilinear2Functor C A B where
  toFun := toBil
  invFun := ofBil
  left_inv _ := rfl
  right_inv _ := rfl

end Bil

section Gpd

theorem inv2_unique (B : Strict2Cat.{u}) {X Y : B.Obj} {f g : B.Hom X Y} (x : B.Cell f g)
    (y : B.Cell g f) (hy : B.vcomp y x = B.id2 f) (i : B.Cell g f) (hi : B.vcomp x i = B.id2 g) :
    y = i := by
  rw [← B.vcomp_id2 y, ← hi, ← B.vcomp_assoc, hy, B.id2_vcomp]

theorem inv2_congr (G : Strict2Gpd.{u}) {X Y : G.to2Cat.Obj} {f g f' g' : G.to2Cat.Hom X Y}
    (hf : f = f') (hg : g = g') {x : G.to2Cat.Cell f g} {x' : G.to2Cat.Cell f' g'} (h : HEq x x') :
    HEq (G.inv2 x) (G.inv2 x') := by
  subst hf hg; cases eq_of_heq h; rfl

theorem inv2_hc_r (G : Strict2Gpd.{u}) {X Y Z : G.to2Cat.Obj} {g g' : G.to2Cat.Hom Y Z}
    (x : G.to2Cat.Cell g g') (f : G.to2Cat.Hom X Y) :
    G.to2Cat.hcomp (G.inv2 x) (G.to2Cat.id2 f) = G.inv2 (G.to2Cat.hcomp x (G.to2Cat.id2 f)) := by
  apply inv2_unique G.to2Cat (G.to2Cat.hcomp x (G.to2Cat.id2 f))
  · rw [G.to2Cat.interchange, G.inv2_vcomp, G.to2Cat.id2_vcomp, G.to2Cat.hcomp_id2]
  · exact G.vcomp_inv2 _

theorem inv2_hc_l (G : Strict2Gpd.{u}) {X Y Z : G.to2Cat.Obj} (g : G.to2Cat.Hom Y Z)
    {f f' : G.to2Cat.Hom X Y} (x : G.to2Cat.Cell f f') :
    G.to2Cat.hcomp (G.to2Cat.id2 g) (G.inv2 x) = G.inv2 (G.to2Cat.hcomp (G.to2Cat.id2 g) x) := by
  apply inv2_unique G.to2Cat (G.to2Cat.hcomp (G.to2Cat.id2 g) x)
  · rw [G.to2Cat.interchange, G.inv2_vcomp, G.to2Cat.id2_vcomp, G.to2Cat.hcomp_id2]
  · exact G.vcomp_inv2 _

variable {A : Strict2Cat.{u}} {G : Strict2Gpd.{u}}

def NTinv {F K : Strict2Functor A G.to2Cat} (α : Strict2NatTrans F K) : Strict2NatTrans K F where
  app a := G.inv1 (α.app a)
  nat1 {a a'} u := by
    calc G.to2Cat.comp1 (G.inv1 (α.app a')) (K.map1 u)
        = G.to2Cat.comp1 (G.inv1 (α.app a')) (G.to2Cat.comp1 (K.map1 u)
            (G.to2Cat.comp1 (α.app a) (G.inv1 (α.app a)))) := by
          rw [G.comp1_inv1, G.to2Cat.comp1_id1]
      _ = G.to2Cat.comp1 (G.to2Cat.comp1 (G.inv1 (α.app a')) (G.to2Cat.comp1 (α.app a')
            (F.map1 u))) (G.inv1 (α.app a)) := by
          rw [α.nat1]; simp only [G.to2Cat.comp1_assoc]
      _ = G.to2Cat.comp1 (F.map1 u) (G.inv1 (α.app a)) := by
          rw [← G.to2Cat.comp1_assoc, G.inv1_comp1, G.to2Cat.id1_comp1]
  nat2 {a a' u u'} φ := by
    have hp := G.comp1_inv1 (α.app a)
    have hp' := G.inv1_comp1 (α.app a')
    -- step 1
    refine (hc_congr G.to2Cat rfl rfl (G.to2Cat.comp1_id1 (K.map1 u)).symm
      (G.to2Cat.comp1_id1 (K.map1 u')).symm HEq.rfl (G.to2Cat.hcomp_id1 (K.map2 φ)).symm).trans ?_
    refine (hc_congr G.to2Cat rfl rfl
      (congrArg (G.to2Cat.comp1 (K.map1 u)) hp.symm) (congrArg (G.to2Cat.comp1 (K.map1 u')) hp.symm)
      HEq.rfl (hc_congr G.to2Cat rfl rfl hp.symm hp.symm HEq.rfl
        (id2_congr G.to2Cat hp.symm))).trans ?_
    refine (hc_congr G.to2Cat rfl rfl rfl rfl HEq.rfl (hc_congr G.to2Cat rfl rfl rfl rfl HEq.rfl
        (id2_comp_heq G.to2Cat _ _))).trans ?_
    refine (hc_congr G.to2Cat rfl rfl (G.to2Cat.comp1_assoc _ _ _).symm
      (G.to2Cat.comp1_assoc _ _ _).symm HEq.rfl (G.to2Cat.hcomp_assoc _ _ _).symm).trans ?_
    refine (hc_congr G.to2Cat rfl rfl
      (congrArg (fun t => G.to2Cat.comp1 t (G.inv1 (α.app a))) (α.nat1 u).symm)
      (congrArg (fun t => G.to2Cat.comp1 t (G.inv1 (α.app a))) (α.nat1 u').symm) HEq.rfl
      (hc_congr G.to2Cat (α.nat1 u).symm (α.nat1 u').symm rfl rfl (α.nat2 φ).symm HEq.rfl)).trans ?_
    refine (hc_congr G.to2Cat rfl rfl (G.to2Cat.comp1_assoc _ _ _)
      (G.to2Cat.comp1_assoc _ _ _) HEq.rfl (G.to2Cat.hcomp_assoc _ _ _)).trans ?_
    refine (G.to2Cat.hcomp_assoc _ _ _).symm.trans ?_
    refine (hc_congr G.to2Cat hp' hp' rfl rfl
      ((id2_comp_heq G.to2Cat _ _).symm.trans (id2_congr G.to2Cat hp')) HEq.rfl).trans ?_
    exact G.to2Cat.id1_hcomp _

def Minv {F K : Strict2Functor A G.to2Cat} {α β : Strict2NatTrans F K} (m : Modification α β) :
    Modification β α where
  comp a := G.inv2 (m.comp a)
  mod_nat {a a'} u := by
    rw [inv2_hc_r, inv2_hc_l]
    exact inv2_congr G (α.nat1 u) (β.nat1 u) (m.mod_nat u)

def IHGpd (A : Strict2Cat.{u}) (G : Strict2Gpd.{u}) : Strict2Gpd.{u} where
  to2Cat := IH A G.to2Cat
  inv1 := NTinv
  inv1_comp1 f := NT_ext fun a => G.inv1_comp1 _
  comp1_inv1 f := NT_ext fun a => G.comp1_inv1 _
  inv2 := Minv
  inv2_vcomp α := Mod_ext fun a => G.inv2_vcomp _
  vcomp_inv2 α := Mod_ext fun a => G.vcomp_inv2 _

end Gpd

def W2const (b : Bool) : Strict2Functor Walking2Cell Walking2Cell where
  obj _ := b
  map1 _ := W2Hom.id b
  map1_id _ := rfl
  map1_comp _ _ := rfl
  map2 _ := W2Cell.id (W2Hom.id b)
  map2_id _ := rfl
  map2_vcomp _ _ := rfl
  map2_hcomp _ _ := HEq.rfl

def W2nt (b : Bool) : Strict2NatTrans (W2const false) (W2const true) where
  app _ := W2Hom.arr b
  nat1 _ := rfl
  nat2 _ := HEq.rfl

def W2mod : Modification (W2nt false) (W2nt true) where
  comp _ := (⟨Or.inr ⟨rfl, rfl⟩⟩ : PLift (false = true ∨ (false = false ∧ true = true)))
  mod_nat _ := HEq.rfl

theorem w4a : ∃ (H : Strict2Cat.{0}), Nonempty (IsInternalHom2Cat Walking2Cell Walking2Cell H) ∧
        (∃ x y : H.Obj, x ≠ y) ∧
        (∃ (x y : H.Obj) (p q : H.Hom x y), p ≠ q ∧ Nonempty (H.Cell p q)) := by
  refine ⟨IH Walking2Cell Walking2Cell, ⟨IHspec _ _⟩, ⟨W2const false, W2const true, ?_⟩,
    ⟨W2const false, W2const true, W2nt false, W2nt true, ?_, ⟨W2mod⟩⟩⟩
  · intro h
    have := congrArg (fun F : Strict2Functor Walking2Cell Walking2Cell => F.obj false) h
    exact Bool.noConfusion this
  · intro h
    have := congrArg (fun t : Strict2NatTrans (W2const false) (W2const true) => t.app false) h
    change W2Hom.arr false = W2Hom.arr true at this
    injection this with h1
    exact Bool.noConfusion h1

def BGid : Strict2Functor Bool2Gpd.to2Cat Bool2Gpd.to2Cat where
  obj x := x
  map1 f := f
  map1_id _ := rfl
  map1_comp _ _ := rfl
  map2 α := α
  map2_id _ := rfl
  map2_vcomp _ _ := rfl
  map2_hcomp _ _ := HEq.rfl

def BGnt : Strict2NatTrans BGid BGid where
  app _ := true
  nat1 u := by cases u <;> rfl
  nat2 {a a' u u'} φ := by
    rcases φ with ⟨⟨h⟩, b⟩
    subst h
    cases u <;> cases b <;> rfl

def BGmod : Modification BGnt BGnt where
  comp _ := (⟨rfl⟩, true)
  mod_nat u := by cases u <;> rfl

theorem w4b : ∃ (H : Strict2Gpd.{0}),
    Nonempty (IsInternalHom2Cat Bool2Gpd.to2Cat Bool2Gpd.to2Cat H.to2Cat) ∧
        (∃ (x : H.to2Cat.Obj) (p : H.to2Cat.Hom x x), p ≠ H.to2Cat.id1 x) ∧
        (∃ (x : H.to2Cat.Obj) (p : H.to2Cat.Hom x x) (ξ : H.to2Cat.Cell p p),
          ξ ≠ H.to2Cat.id2 p) := by
  refine ⟨IHGpd Bool2Gpd.to2Cat Bool2Gpd, ⟨IHspec _ _⟩, ⟨BGid, BGnt, ?_⟩, ⟨BGid, BGnt, BGmod, ?_⟩⟩
  · intro h
    have := congrArg (fun t : Strict2NatTrans BGid BGid => t.app PUnit.unit) h
    exact Bool.noConfusion this
  · intro h
    have := congrArg (fun t : Modification BGnt BGnt => (t.comp PUnit.unit).2) h
    exact Bool.noConfusion this
theorem wa_hom_down {X Y : Bool} (f : WalkingArrow.Hom X Y) : X = Y ∨ (X = false ∧ Y = true) :=
  (f : PLift (X = Y ∨ (X = false ∧ Y = true))).down

def wfMap1 (o0 o1 : SqObj) (m : SqHom o0 o1) :
    {X Y : Bool} → WalkingArrow.Hom X Y → SqHom (cond X o1 o0) (cond Y o1 o0)
  | false, false, _ => .id _
  | true, true, _ => .id _
  | false, true, _ => m
  | true, false, f => absurd (wa_hom_down f) (by simp)

theorem cellHEq {o0 o1 o2 o3 : SqObj} {a b : SqHom o0 o1} {a' b' : SqHom o2 o3}
    (h0 : o0 = o2) (h1 : o1 = o3) (ha : HEq a a') (hb : HEq b b')
    (x : NonCommSquare2Cat.Cell a b) (y : NonCommSquare2Cat.Cell a' b') : HEq x y := by
  subst h0; subst h1; cases eq_of_heq ha; cases eq_of_heq hb
  exact heq_of_eq (by rcases x with ⟨⟨_⟩⟩; rcases y with ⟨⟨_⟩⟩; rfl)

theorem wfMap1_comp (o0 o1 : SqObj) (m : SqHom o0 o1) {X Y Z : Bool}
    (g : WalkingArrow.Hom Y Z) (f : WalkingArrow.Hom X Y) :
    wfMap1 o0 o1 m (WalkingArrow.comp1 g f) = SqHom.comp (wfMap1 o0 o1 m g) (wfMap1 o0 o1 m f) := by
  cases X <;> cases Y <;> cases Z <;>
    first
    | rfl
    | (cases m <;> rfl)
    | (exfalso; have hf := wa_hom_down f; have hg := wa_hom_down g; revert hf hg; decide)

def wf (o0 o1 : SqObj) (m : SqHom o0 o1) : Strict2Functor WalkingArrow NonCommSquare2Cat where
  obj := fun b => cond b o1 o0
  map1 := wfMap1 o0 o1 m
  map1_id := fun X => by cases X <;> rfl
  map1_comp := fun g f => wfMap1_comp o0 o1 m g f
  map2 := fun {X Y f g} α => ⟨⟨by
      have : f = g := (α : ULift (PLift (f = g))).down.down
      rw [this]⟩⟩
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  map2_hcomp := fun {X Y Z g g' f f'} β α => by
    apply cellHEq rfl rfl
    · exact heq_of_eq ((wfMap1_comp o0 o1 m g f))
    · exact heq_of_eq ((wfMap1_comp o0 o1 m g' f'))

def sq : Bool → Bool → SqObj
  | false, false => .s00
  | false, true => .s01
  | true, false => .s10
  | true, true => .s11

def lArr : (a : Bool) → SqHom (sq false a) (sq true a)
  | false => .left
  | true => .right

def rArr : (c : Bool) → SqHom (sq c false) (sq c true)
  | false => .top
  | true => .bot

theorem sq_aux {o00 o01 o10 o11 : SqObj} (e00 : o00 = .s00) (e01 : o01 = .s01)
    (e10 : o10 = .s10) (e11 : o11 = .s11)
    (a : SqHom o00 o01) (b : SqHom o01 o11) (c : SqHom o00 o10) (d : SqHom o10 o11)
    (ha : HEq a SqHom.top) (hb : HEq b SqHom.right) (hc : HEq c SqHom.left) (hd : HEq d SqHom.bot)
    (h : SqHom.comp b a = SqHom.comp d c) : False := by
  subst e00 e01 e10 e11
  cases eq_of_heq ha; cases eq_of_heq hb; cases eq_of_heq hc; cases eq_of_heq hd
  cases h

theorem neg_witness :
     (∃ (left : WalkingArrow.Obj → Strict2Functor WalkingArrow NonCommSquare2Cat)
        (right : WalkingArrow.Obj → Strict2Functor WalkingArrow NonCommSquare2Cat),
        (∀ c a : WalkingArrow.Obj, (left a).obj c = (right c).obj a) ∧
        ¬ ∃ (F : Strict2Functor (Prod2Cat WalkingArrow WalkingArrow) NonCommSquare2Cat),
            (∀ c a : WalkingArrow.Obj, F.obj (c, a) = (left a).obj c) ∧
            (∀ (a c c' : WalkingArrow.Obj) (f : WalkingArrow.Hom c c'),
              HEq (F.map1 (X := (c, a)) (Y := (c', a)) (f, WalkingArrow.id1 a)) ((left a).map1 f)) ∧
            (∀ (c a a' : WalkingArrow.Obj) (u : WalkingArrow.Hom a a'),
              HEq (F.map1 (X := (c, a)) (Y := (c, a')) (WalkingArrow.id1 c, u)) ((right c).map1 u))) := by
  refine ⟨fun a => wf (sq false a) (sq true a) (lArr a),
    fun c => wf (sq c false) (sq c true) (rArr c), ?_, ?_⟩
  · intro c a; cases c <;> cases a <;> rfl
  · rintro ⟨F, hobj, hL, hR⟩
    let t : WalkingArrow.Hom false true := (⟨Or.inr ⟨rfl, rfl⟩⟩ : PLift _)
    have key : (Prod2Cat WalkingArrow WalkingArrow).comp1 (X := (false, false)) (Y := (false, true))
        (Z := (true, true)) (t, WalkingArrow.id1 true) (WalkingArrow.id1 false, t) =
        (Prod2Cat WalkingArrow WalkingArrow).comp1 (X := (false, false)) (Y := (true, false))
        (Z := (true, true)) (WalkingArrow.id1 true, t) (t, WalkingArrow.id1 false) := rfl
    have k2 := congrArg F.map1 key
    have k3 := ((F.map1_comp (X := (false, false)) (Y := (false, true)) (Z := (true, true))
        (t, WalkingArrow.id1 true) (WalkingArrow.id1 false, t)).symm.trans k2).trans
        (F.map1_comp (X := (false, false)) (Y := (true, false)) (Z := (true, true))
        (WalkingArrow.id1 true, t) (t, WalkingArrow.id1 false))
    exact sq_aux (hobj false false) (hobj false true) (hobj true false) (hobj true true)
      _ _ _ _ (hR false false true t) (hL true false true t) (hL false false true t)
      (hR true false true t) k3


section Iso
variable {X Y Z : Strict2Cat.{u}}

theorem map1_hcongr (T : Strict2Functor X Y) {a a' b b' : X.Obj} (ha : a = a') (hb : b = b')
    {f : X.Hom a b} {f' : X.Hom a' b'} (h : HEq f f') : HEq (T.map1 f) (T.map1 f') := by
  subst ha hb; cases eq_of_heq h; rfl

theorem map2_hcongr (T : Strict2Functor X Y) {a a' b b' : X.Obj} (ha : a = a') (hb : b = b')
    {f g : X.Hom a b} {f' g' : X.Hom a' b'} (hf : HEq f f') (hg : HEq g g')
    {α : X.Cell f g} {α' : X.Cell f' g'} (h : HEq α α') : HEq (T.map2 α) (T.map2 α') := by
  subst ha hb; cases eq_of_heq hf; cases eq_of_heq hg; cases eq_of_heq h; rfl

def isoSymm (I : Strict2CatIso X Y) : Strict2CatIso Y X :=
  ⟨I.invFun, I.toFun, I.right_inv_obj, I.left_inv_obj, I.right_inv_map1, I.left_inv_map1,
    I.right_inv_map2, I.left_inv_map2⟩

def isoTrans (I : Strict2CatIso X Y) (J : Strict2CatIso Y Z) : Strict2CatIso X Z where
  toFun := J.toFun.comp I.toFun
  invFun := I.invFun.comp J.invFun
  left_inv_obj x := by
    show I.invFun.obj (J.invFun.obj (J.toFun.obj (I.toFun.obj x))) = x
    rw [J.left_inv_obj, I.left_inv_obj]
  right_inv_obj z := by
    show J.toFun.obj (I.toFun.obj (I.invFun.obj (J.invFun.obj z))) = z
    rw [I.right_inv_obj, J.right_inv_obj]
  left_inv_map1 f := (map1_hcongr I.invFun (J.left_inv_obj _) (J.left_inv_obj _)
    (J.left_inv_map1 (I.toFun.map1 f))).trans (I.left_inv_map1 f)
  right_inv_map1 g := (map1_hcongr J.toFun (I.right_inv_obj _) (I.right_inv_obj _)
    (I.right_inv_map1 (J.invFun.map1 g))).trans (J.right_inv_map1 g)
  left_inv_map2 α := (map2_hcongr I.invFun (J.left_inv_obj _) (J.left_inv_obj _)
    (J.left_inv_map1 _) (J.left_inv_map1 _) (J.left_inv_map2 (I.toFun.map2 α))).trans
    (I.left_inv_map2 α)
  right_inv_map2 β := (map2_hcongr J.toFun (I.right_inv_obj _) (I.right_inv_obj _)
    (I.right_inv_map1 _) (I.right_inv_map1 _) (I.right_inv_map2 (J.invFun.map2 β))).trans
    (J.right_inv_map2 β)

theorem id1_full {y1 y2 : Y.Obj} (h : y1 = y2) : HEq (Y.id1 y1) (Y.id1 y2) := by subst h; rfl

theorem comp_full {x1 x2 y1 y2 z1 z2 : Y.Obj} (hx : x1 = x2) (hy : y1 = y2) (hz : z1 = z2)
    {g1 : Y.Hom y1 z1} {g2 : Y.Hom y2 z2} {f1 : Y.Hom x1 y1} {f2 : Y.Hom x2 y2}
    (hg : HEq g1 g2) (hf : HEq f1 f2) : HEq (Y.comp1 g1 f1) (Y.comp1 g2 f2) := by
  subst hx hy hz; cases eq_of_heq hg; cases eq_of_heq hf; rfl

theorem id2_full {x1 x2 y1 y2 : Y.Obj} (hx : x1 = x2) (hy : y1 = y2)
    {f1 : Y.Hom x1 y1} {f2 : Y.Hom x2 y2} (hf : HEq f1 f2) : HEq (Y.id2 f1) (Y.id2 f2) := by
  subst hx hy; cases eq_of_heq hf; rfl

theorem vc_full {x1 x2 y1 y2 : Y.Obj} (hx : x1 = x2) (hy : y1 = y2)
    {f1 g1 h1 : Y.Hom x1 y1} {f2 g2 h2 : Y.Hom x2 y2} (hf : HEq f1 f2) (hg : HEq g1 g2)
    (hh : HEq h1 h2) {β1 : Y.Cell g1 h1} {β2 : Y.Cell g2 h2} {α1 : Y.Cell f1 g1}
    {α2 : Y.Cell f2 g2} (hb : HEq β1 β2) (ha : HEq α1 α2) :
    HEq (Y.vcomp β1 α1) (Y.vcomp β2 α2) := by
  subst hx hy; cases eq_of_heq hf; cases eq_of_heq hg; cases eq_of_heq hh
  cases eq_of_heq hb; cases eq_of_heq ha; rfl

theorem hc_full {x1 x2 y1 y2 z1 z2 : Y.Obj} (hx : x1 = x2) (hy : y1 = y2) (hz : z1 = z2)
    {g1 g1' : Y.Hom y1 z1} {g2 g2' : Y.Hom y2 z2} {f1 f1' : Y.Hom x1 y1} {f2 f2' : Y.Hom x2 y2}
    (hg : HEq g1 g2) (hg' : HEq g1' g2') (hf : HEq f1 f2) (hf' : HEq f1' f2')
    {β1 : Y.Cell g1 g1'} {β2 : Y.Cell g2 g2'} {α1 : Y.Cell f1 f1'} {α2 : Y.Cell f2 f2'}
    (hb : HEq β1 β2) (ha : HEq α1 α2) : HEq (Y.hcomp β1 α1) (Y.hcomp β2 α2) := by
  subst hx hy hz; cases eq_of_heq hg; cases eq_of_heq hg'; cases eq_of_heq hf; cases eq_of_heq hf'
  cases eq_of_heq hb; cases eq_of_heq ha; rfl

theorem isoOfBij (T : Strict2Functor X Y) (ho : Function.Bijective T.obj)
    (h1 : ∀ a b : X.Obj, Function.Bijective (T.map1 (X := a) (Y := b)))
    (h2 : ∀ (a b : X.Obj) (f g : X.Hom a b), Function.Bijective (T.map2 (f := f) (g := g))) :
    Nonempty (Strict2CatIso X Y) := by
  obtain ⟨oi, hl, hr⟩ : ∃ oi : Y.Obj → X.Obj,
      Function.LeftInverse oi T.obj ∧ Function.RightInverse oi T.obj :=
    ⟨Function.surjInv ho.2, Function.leftInverse_surjInv ho, Function.rightInverse_surjInv ho.2⟩
  have ex1 : ∀ (y y' : Y.Obj) (g : Y.Hom y y'), ∃ f : X.Hom (oi y) (oi y'), HEq (T.map1 f) g := by
    intro y y' g
    have e1 := hr y; have e2 := hr y'
    generalize oi y = a at e1 ⊢; generalize oi y' = b at e2 ⊢
    subst e1 e2
    obtain ⟨f, hf⟩ := (h1 _ _).2 g
    exact ⟨f, heq_of_eq hf⟩
  choose m1 hm1 using ex1
  have inj1 : ∀ {a a' b b' : X.Obj} (ha : a = a') (hb : b = b') (f : X.Hom a b) (f' : X.Hom a' b'),
      HEq (T.map1 f) (T.map1 f') → HEq f f' := by
    intro a a' b b' ha hb f f' h; subst ha hb; exact heq_of_eq ((h1 _ _).1 (eq_of_heq h))
  have ex2 : ∀ (y y' : Y.Obj) (g g' : Y.Hom y y') (β : Y.Cell g g'),
      ∃ α : X.Cell (m1 y y' g) (m1 y y' g'), HEq (T.map2 α) β := by
    intro y y' g g' β
    have gen : ∀ {a b : X.Obj} (ha : T.obj a = y) (hb : T.obj b = y') {f1 f2 : X.Hom a b}
        (k1 : HEq (T.map1 f1) g) (k2 : HEq (T.map1 f2) g'), ∃ α : X.Cell f1 f2, HEq (T.map2 α) β := by
      intro a b ha hb f1 f2 k1 k2
      subst ha hb; cases eq_of_heq k1; cases eq_of_heq k2
      obtain ⟨α, hα⟩ := (h2 _ _ _ _).2 β
      exact ⟨α, heq_of_eq hα⟩
    exact gen (hr y) (hr y') (hm1 _ _ g) (hm1 _ _ g')
  choose m2 hm2 using ex2
  have inj2 : ∀ {a a' b b' : X.Obj} (ha : a = a') (hb : b = b') {f g : X.Hom a b}
      {f' g' : X.Hom a' b'} (hf : HEq f f') (hg : HEq g g') (α : X.Cell f g) (α' : X.Cell f' g'),
      HEq (T.map2 α) (T.map2 α') → HEq α α' := by
    intro a a' b b' ha hb f g f' g' hf hg α α' h
    subst ha hb; cases eq_of_heq hf; cases eq_of_heq hg
    exact heq_of_eq ((h2 _ _ _ _).1 (eq_of_heq h))
  have mc : ∀ {y0 y1 y2 : Y.Obj} (g : Y.Hom y1 y2) (f : Y.Hom y0 y1),
      m1 _ _ (Y.comp1 g f) = X.comp1 (m1 _ _ g) (m1 _ _ f) := by
    intro y0 y1 y2 g f
    refine eq_of_heq (inj1 rfl rfl _ _ ((hm1 _ _ _).trans ?_))
    rw [T.map1_comp]
    exact (comp_full (hr y0) (hr y1) (hr y2) (hm1 _ _ g) (hm1 _ _ f)).symm
  let Inv : Strict2Functor Y X :=
    { obj := oi
      map1 := fun {y y'} g => m1 y y' g
      map1_id := fun y => by
        refine eq_of_heq (inj1 rfl rfl _ _ ((hm1 _ _ _).trans ?_))
        rw [T.map1_id]; exact id1_full (hr y).symm
      map1_comp := fun g f => mc g f
      map2 := fun {y y' g g'} β => m2 y y' g g' β
      map2_id := fun {y y'} g => by
        refine eq_of_heq (inj2 rfl rfl HEq.rfl HEq.rfl _ _ ((hm2 _ _ _ _ _).trans ?_))
        rw [T.map2_id]; exact id2_full (hr y).symm (hr y').symm (hm1 _ _ g).symm
      map2_vcomp := fun {y y' g g' g''} β α => by
        refine eq_of_heq (inj2 rfl rfl HEq.rfl HEq.rfl _ _ ((hm2 _ _ _ _ _).trans ?_))
        rw [T.map2_vcomp]
        exact (vc_full (hr y) (hr y') (hm1 _ _ _) (hm1 _ _ _) (hm1 _ _ _) (hm2 _ _ _ _ _)
          (hm2 _ _ _ _ _)).symm
      map2_hcomp := fun {y0 y1 y2 g g' f f'} β α => by
        refine inj2 rfl rfl (heq_of_eq (mc g f)) (heq_of_eq (mc g' f')) _ _
          ((hm2 _ _ _ _ _).trans ?_)
        refine HEq.trans ?_ (T.map2_hcomp _ _).symm
        exact (hc_full (hr y0) (hr y1) (hr y2) (hm1 _ _ _) (hm1 _ _ _) (hm1 _ _ _) (hm1 _ _ _)
          (hm2 _ _ _ _ _) (hm2 _ _ _ _ _)).symm }
  have lm1 : ∀ {a b : X.Obj} (f : X.Hom a b), HEq (Inv.map1 (T.map1 f)) f := fun f =>
    inj1 (hl _) (hl _) _ _ (hm1 _ _ _)
  exact ⟨⟨T, Inv, hl, hr, lm1, fun g => hm1 _ _ g,
    fun α => inj2 (hl _) (hl _) (lm1 _) (lm1 _) _ _ (hm2 _ _ _ _ _), fun β => hm2 _ _ _ _ β⟩⟩

end Iso

section Spec
variable {X Y Z : Strict2Cat.{u}}

def specFun (ih : IsInternalHom2Cat X Y Z) : Strict2Functor Z (IH X Y) where
  obj := ih.e0
  map1 p := ih.e1 p
  map1_id x := NT_ext (ih.e1_id x)
  map1_comp q p := NT_ext (ih.e1_comp q p)
  map2 η := ih.e2 η
  map2_id p := Mod_ext (ih.e2_id p)
  map2_vcomp η ξ := Mod_ext (ih.e2_vcomp η ξ)
  map2_hcomp η ξ := Mod_hext (NT_ext (ih.e1_comp _ _)) (NT_ext (ih.e1_comp _ _)) _ _
    (ih.e2_hcomp η ξ)

theorem specIso (ih : IsInternalHom2Cat X Y Z) : Nonempty (Strict2CatIso Z (IH X Y)) :=
  isoOfBij (specFun ih) ih.e0.bijective (fun _ _ => ih.e1.bijective)
    (fun _ _ _ _ => ih.e2.bijective)

end Spec

section K
variable {C A B : Strict2Cat.{u}}

def innerNT {F G : Strict2Functor (Prod2Cat C A) B} (θ : Strict2NatTrans F G) (c : C.Obj) :
    Strict2NatTrans (curryObj F c) (curryObj G c) where
  app a := θ.app (c, a)
  nat1 {a a'} u := θ.nat1 (a := (c, a)) (a' := (c, a')) (C.id1 c, u)
  nat2 {a a' u u'} φ := θ.nat2 (a := (c, a)) (a' := (c, a')) (u := (C.id1 c, u))
    (u' := (C.id1 c, u')) (C.id2 (C.id1 c), φ)

def KNT {F G : Strict2Functor (Prod2Cat C A) B} (θ : Strict2NatTrans F G) :
    Strict2NatTrans (curry F) (curry G) where
  app c := innerNT θ c
  nat1 {c c'} f := NT_ext fun a => θ.nat1 (a := (c, a)) (a' := (c', a)) (f, A.id1 a)
  nat2 {c c' f f'} γ := Mod_hext (NT_ext fun a => θ.nat1 (a := (c, a)) (a' := (c', a)) (f, A.id1 a))
    (NT_ext fun a => θ.nat1 (a := (c, a)) (a' := (c', a)) (f', A.id1 a)) _ _
    fun a => θ.nat2 (a := (c, a)) (a' := (c', a)) (u := (f, A.id1 a)) (u' := (f', A.id1 a))
      (γ, A.id2 (A.id1 a))

def KMod {F G : Strict2Functor (Prod2Cat C A) B} {θ θ' : Strict2NatTrans F G}
    (m : Modification θ θ') : Modification (KNT θ) (KNT θ') where
  comp c := { comp := fun a => m.comp (c, a),
              mod_nat := fun {a a'} u => m.mod_nat (a := (c, a)) (a' := (c, a')) (C.id1 c, u) }
  mod_nat {c c'} f := Mod_hext (NT_ext fun a => θ.nat1 (a := (c, a)) (a' := (c', a)) (f, A.id1 a))
    (NT_ext fun a => θ'.nat1 (a := (c, a)) (a' := (c', a)) (f, A.id1 a)) _ _
    fun a => m.mod_nat (a := (c, a)) (a' := (c', a)) (f, A.id1 a)

def Kfun (C A B : Strict2Cat.{u}) : Strict2Functor (IH (Prod2Cat C A) B) (IH C (IH A B)) where
  obj := curry
  map1 := KNT
  map1_id _ := NT_ext fun _ => NT_ext fun _ => rfl
  map1_comp _ _ := NT_ext fun _ => NT_ext fun _ => rfl
  map2 := KMod
  map2_id _ := Mod_ext fun _ => Mod_ext fun _ => rfl
  map2_vcomp _ _ := Mod_ext fun _ => Mod_ext fun _ => rfl
  map2_hcomp _ _ := HEq.rfl

end K

section KB
variable {C A B : Strict2Cat.{u}}

theorem Fsplit (F : Strict2Functor (Prod2Cat C A) B) {c c' : C.Obj} {a a' : A.Obj}
    (f : C.Hom c c') (u : A.Hom a a') :
    F.map1 (X := (c, a)) (Y := (c', a')) (f, u) =
      B.comp1 (F.map1 (X := (c, a')) (Y := (c', a')) (f, A.id1 a'))
        (F.map1 (X := (c, a)) (Y := (c, a')) (C.id1 c, u)) :=
  (congrArg (F.map1 (X := (c, a)) (Y := (c', a')))
    (Prod.ext (C.comp1_id1 f).symm (A.id1_comp1 u).symm)).trans
    (F.map1_comp (X := (c, a)) (Y := (c, a')) (Z := (c', a')) (f, A.id1 a') (C.id1 c, u))

theorem Fsplit2 (F : Strict2Functor (Prod2Cat C A) B) {c c' : C.Obj} {a a' : A.Obj}
    {f f' : C.Hom c c'} {u u' : A.Hom a a'} (γ : C.Cell f f') (φ : A.Cell u u') :
    HEq (F.map2 (X := (c, a)) (Y := (c', a')) (f := (f, u)) (g := (f', u')) (γ, φ))
      (B.hcomp (F.map2 (X := (c, a')) (Y := (c', a')) (f := (f, A.id1 a')) (g := (f', A.id1 a'))
        (γ, A.id2 (A.id1 a')))
        (F.map2 (X := (c, a)) (Y := (c, a')) (f := (C.id1 c, u)) (g := (C.id1 c, u'))
          (C.id2 (C.id1 c), φ))) := by
  refine HEq.trans ?_ (F.map2_hcomp (X := (c, a)) (Y := (c, a')) (Z := (c', a'))
    (g := (f, A.id1 a')) (g' := (f', A.id1 a')) (f := (C.id1 c, u)) (f' := (C.id1 c, u'))
    (γ, A.id2 (A.id1 a')) (C.id2 (C.id1 c), φ))
  have e1 : ((f, u) : (Prod2Cat C A).Hom (c, a) (c', a')) =
      (C.comp1 f (C.id1 c), A.comp1 (A.id1 a') u) := Prod.ext (C.comp1_id1 f).symm (A.id1_comp1 u).symm
  have e2 : ((f', u') : (Prod2Cat C A).Hom (c, a) (c', a')) =
      (C.comp1 f' (C.id1 c), A.comp1 (A.id1 a') u') :=
    Prod.ext (C.comp1_id1 f').symm (A.id1_comp1 u').symm
  exact map2_congr F e1 e2 (pcell_heq C A e1 e2 (C.hcomp_id1 γ).symm (A.id1_hcomp φ).symm)

theorem K_map1_surj {F G : Strict2Functor (Prod2Cat C A) B}
    (Ψ : Strict2NatTrans (curry F) (curry G)) : ∃ θ : Strict2NatTrans F G, KNT θ = Ψ := by
  have o1 : ∀ {c c' : C.Obj} (f : C.Hom c c') (a : A.Obj),
      B.comp1 ((Ψ.app c').app a) (F.map1 (X := (c, a)) (Y := (c', a)) (f, A.id1 a)) =
      B.comp1 (G.map1 (X := (c, a)) (Y := (c', a)) (f, A.id1 a)) ((Ψ.app c).app a) :=
    fun f a => congrArg (fun t => Strict2NatTrans.app t a) (Ψ.nat1 f)
  refine ⟨{ app := fun x => (Ψ.app x.1).app x.2, nat1 := ?_, nat2 := ?_ }, ?_⟩
  · rintro ⟨c, a⟩ ⟨c', a'⟩ ⟨f, u⟩
    show B.comp1 ((Ψ.app c').app a') (F.map1 (X := (c, a)) (Y := (c', a')) (f, u)) =
      B.comp1 (G.map1 (X := (c, a)) (Y := (c', a')) (f, u)) ((Ψ.app c).app a)
    rw [Fsplit F, Fsplit G]
    exact (B.comp1_assoc _ _ _).symm.trans ((congrArg (fun t => B.comp1 t _) (o1 f a')).trans
      ((B.comp1_assoc _ _ _).trans ((congrArg (B.comp1 _) ((Ψ.app c).nat1 u)).trans
        (B.comp1_assoc _ _ _).symm)))
  · rintro ⟨c, a⟩ ⟨c', a'⟩ ⟨f, u⟩ ⟨f', u'⟩ ⟨γ, φ⟩
    show HEq (B.hcomp (B.id2 ((Ψ.app c').app a'))
        (F.map2 (X := (c, a)) (Y := (c', a')) (f := (f, u)) (g := (f', u')) (γ, φ)))
      (B.hcomp (G.map2 (X := (c, a)) (Y := (c', a')) (f := (f, u)) (g := (f', u')) (γ, φ))
        (B.id2 ((Ψ.app c).app a)))
    have outer := mod_comp_heq (Ψ.nat1 f) (Ψ.nat1 f') (Ψ.nat2 γ) a'
    have inner := (Ψ.app c).nat2 φ
    refine (hc_congr B rfl rfl (Fsplit F f u) (Fsplit F f' u') HEq.rfl (Fsplit2 F γ φ)).trans ?_
    refine (B.hcomp_assoc _ _ _).symm.trans ?_
    refine (hc_congr B (o1 f a') (o1 f' a') rfl rfl outer HEq.rfl).trans ?_
    refine (B.hcomp_assoc _ _ _).trans ?_
    refine (hc_congr B rfl rfl ((Ψ.app c).nat1 u) ((Ψ.app c).nat1 u') HEq.rfl inner).trans ?_
    refine (B.hcomp_assoc _ _ _).symm.trans ?_
    exact hc_congr B (Fsplit G f u).symm (Fsplit G f' u').symm rfl rfl (Fsplit2 G γ φ).symm HEq.rfl
  · exact NT_ext fun c => NT_ext fun a => rfl

theorem K_map2_surj {F G : Strict2Functor (Prod2Cat C A) B} {θ θ' : Strict2NatTrans F G}
    (M : Modification (KNT θ) (KNT θ')) : ∃ m : Modification θ θ', KMod m = M := by
  refine ⟨{ comp := fun x => (M.comp x.1).comp x.2, mod_nat := ?_ }, ?_⟩
  · rintro ⟨c, a⟩ ⟨c', a'⟩ ⟨f, u⟩
    show HEq (B.hcomp ((M.comp c').comp a')
        (B.id2 (F.map1 (X := (c, a)) (Y := (c', a')) (f, u))))
      (B.hcomp (B.id2 (G.map1 (X := (c, a)) (Y := (c', a')) (f, u))) ((M.comp c).comp a))
    have outer := mod_comp_heq ((KNT θ).nat1 f) ((KNT θ').nat1 f) (M.mod_nat f) a'
    have inner := (M.comp c).mod_nat u
    refine (hc_congr B rfl rfl (Fsplit F f u) (Fsplit F f u) HEq.rfl
      ((id2_congr B (Fsplit F f u)).trans (id2_comp_heq B _ _))).trans ?_
    refine (B.hcomp_assoc _ _ _).symm.trans ?_
    refine (hc_congr B (θ.nat1 (a := (c, a')) (a' := (c', a')) (f, A.id1 a'))
      (θ'.nat1 (a := (c, a')) (a' := (c', a')) (f, A.id1 a')) rfl rfl outer HEq.rfl).trans ?_
    refine (B.hcomp_assoc _ _ _).trans ?_
    refine (hc_congr B rfl rfl (θ.nat1 (a := (c, a)) (a' := (c, a')) (C.id1 c, u))
      (θ'.nat1 (a := (c, a)) (a' := (c, a')) (C.id1 c, u)) HEq.rfl inner).trans ?_
    refine (B.hcomp_assoc _ _ _).symm.trans ?_
    exact hc_congr B (Fsplit G f u).symm (Fsplit G f u).symm rfl rfl
      ((id2_comp_heq B _ _).symm.trans (id2_congr B (Fsplit G f u).symm)) HEq.rfl
  · exact Mod_ext fun c => Mod_ext fun a => rfl

theorem K_iso (C A B : Strict2Cat.{u}) : Nonempty (Strict2CatIso (IH (Prod2Cat C A) B) (IH C (IH A B))) := by
  refine isoOfBij (Kfun C A B) (curryEquiv C A B).bijective (fun F G => ⟨?_, ?_⟩)
    (fun F G θ θ' => ⟨?_, ?_⟩)
  · intro θ θ' h
    exact NT_ext fun x => congrArg (fun t : Strict2NatTrans (curry F) (curry G) =>
      (t.app x.1).app x.2) h
  · exact fun Ψ => K_map1_surj Ψ
  · intro m m' h
    exact Mod_ext fun x => congrArg (fun t : Modification (KNT θ) (KNT θ') =>
      (t.comp x.1).comp x.2) h
  · exact fun M => K_map2_surj M

end KB

theorem uniqIso (A B C HCA HCH : Strict2Cat.{u}) (h1 : IsInternalHom2Cat (Prod2Cat C A) B HCA)
    (h2 : IsInternalHom2Cat C (IH A B) HCH) : Nonempty (Strict2CatIso HCA HCH) := by
  obtain ⟨I1⟩ := specIso h1
  obtain ⟨I2⟩ := K_iso C A B
  obtain ⟨I3⟩ := specIso h2
  exact ⟨isoTrans (isoTrans I1 I2) (isoSymm I3)⟩

theorem fullSol : type_of% @main := by
  refine ⟨fun A B => ⟨IH A B, IHspec A B, ⟨fun C => curryEquiv C A B, fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl⟩, fun C HCA HCH h1 h2 => uniqIso A B C HCA HCH h1 h2⟩,
    fun C A B => ⟨(curryEquiv C A B).trans (bilEquiv C A B), fun _ _ _ => rfl⟩,
    fun A B => ⟨IHGpd A.to2Cat B, IHspec _ _, fun C => ⟨curryEquiv C.to2Cat A.to2Cat B.to2Cat,
      fun _ _ _ => rfl⟩⟩, w4a, w4b, neg_witness⟩

end OMA.S_mo_474549

theorem OMA.solution : type_of% @OMA.S_mo_474549.main := OMA.S_mo_474549.fullSol
