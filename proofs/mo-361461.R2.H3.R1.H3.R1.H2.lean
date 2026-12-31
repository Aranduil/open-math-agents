import OMAReductions.R_mo_361461_R2_H3_R1_H3_R1

-- Copyright OpenAI, Apache License 2.0, https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2
-- Source: lefttosolve2/open-math-agents, Irrational.algebraicIndependent_e_pi.R1.H2.R1.H3.R1
-- Credit: @laurilehtinen for the Lean 4.33 port. Regrouped and specialized to products of logarithms.

section
section
namespace OAI361461
open CategoryTheory
universe u v
structure Site where
  Obj : Type u
  [cat : Category.{0} Obj]
  pt : Type u
  ptOver : Obj → pt → Type
  map {U V : Obj} (f : U ⟶ V) (p : pt) : ptOver U p → ptOver V p
  map_id {U : Obj} (p : pt) (x : ptOver U p) : map (𝟙 U) p x = x
  map_comp {U V W : Obj} (f : U ⟶ V) (g : V ⟶ W) (p : pt) (x : ptOver U p) :
    map ((f ≫ g)) p x = map g p (map f p x)
  inhabited (p : pt) : ∃ U, Nonempty (ptOver U p)
  refine_pair {p : pt} {U V : Obj} (x : ptOver U p) (y : ptOver V p) :
    ∃ (W : Obj) (z : ptOver W p) (f : W ⟶ U) (g : W ⟶ V),
      map f p z = x ∧ map g p z = y
  refine_eq {U V : Obj} (f g : U ⟶ V) {p : pt} (x : ptOver U p) :
    map f p x = map g p x →
    ∃ (W : Obj) (z : ptOver W p) (i : W ⟶ U), map i p z = x ∧ (i ≫ f) = (i ≫ g)
noncomputable instance _inst_9602_cat_1.{_su0} : (self : OAI361461.Site.{_su0}) → CategoryTheory.Category.{0, _su0} (OAI361461.Site.Obj.{_su0} self) := @_root_.OAI361461.Site.cat.{_su0}
@[simp] theorem _simp_9602_map_id_2.{_su0} : ∀ (self : OAI361461.Site.{_su0}) {U : OAI361461.Site.Obj.{_su0} self} (p : OAI361461.Site.pt.{_su0} self) (x : OAI361461.Site.ptOver.{_su0} self U p), Eq.{1} (OAI361461.Site.map.{_su0} self (CategoryTheory.CategoryStruct.id.{0, _su0} U) p x) x := @_root_.OAI361461.Site.map_id.{_su0}
@[simp] theorem _simp_9602_map_comp_3.{_su0} : ∀ (self : OAI361461.Site.{_su0}) {U V W : OAI361461.Site.Obj.{_su0} self} (f : Quiver.Hom.{0, _su0} U V) (g : Quiver.Hom.{0, _su0} V W) (p : OAI361461.Site.pt.{_su0} self) (x : OAI361461.Site.ptOver.{_su0} self U p), Eq.{1} (OAI361461.Site.map.{_su0} self (CategoryTheory.CategoryStruct.comp.{0, _su0} f g) p x) (OAI361461.Site.map.{_su0} self g p (OAI361461.Site.map.{_su0} self f p x)) := @_root_.OAI361461.Site.map_comp.{_su0}
abbrev Site.Fam (S : Site) (A : S.pt → Type*) (U : S.Obj) :=
  ∀ p, S.ptOver U p → A p
structure Sheets {S : Site.{u}} (A : S.pt → Type v) where
  Good {U : S.Obj} (s : S.Fam A U) : Prop
  res {U V : S.Obj} (f : V ⟶ U) {s : S.Fam A U} (hs : Good s) :
    Good (fun p y => s p (S.map f p y))
  locality {U : S.Obj} {s : S.Fam A U} (h : ∀ p (x : S.ptOver U p),
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U), S.map f p y = x ∧
      Good (fun q z => s q (S.map f q z))) : Good s
  exists_good {p : S.pt} (a : A p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U), Good s ∧ s p x = a
  local_eq {U : S.Obj} {s t : S.Fam A U} (hs : Good s) (ht : Good t)
    {p : S.pt} (x : S.ptOver U p) (h : s p x = t p x) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U), S.map f p y = x ∧
      ∀ q z, s q (S.map f q z) = t q (S.map f q z)
namespace Sheets
variable {S : Site}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
def Global (a : Sheets A) (s : ∀ p, A p) : Prop :=
  ∀ U, a.Good (U := U) (fun p _ => s p)
def Map (a : Sheets A) (b : Sheets B) (f : ∀ p, A p → B p) : Prop :=
  ∀ ⦃U⦄ ⦃s : S.Fam A U⦄, a.Good s → b.Good (fun p x => f p (s p x))
def Map₂ (a : Sheets A) (b : Sheets B) (c : Sheets C) (f : ∀ p, A p → B p → C p) : Prop :=
  ∀ ⦃U⦄ ⦃s : S.Fam A U⦄ ⦃t : S.Fam B U⦄,
    a.Good s → b.Good t → c.Good (fun p x => f p (s p x) (t p x))
structure Hom (a : Sheets A) (b : Sheets B) where
  app : ∀ p, A p → B p
  map : a.Map b app
theorem _root_.OAI361461.Sheets.Hom.ext.{_su0, _su1, _su2} {S : OAI361461.Site.{_su2}} {A : OAI361461.Site.pt.{_su2} S → Type _su0} {B : OAI361461.Site.pt.{_su2} S → Type _su1} {a : OAI361461.Sheets.{_su2, _su0} A} {b : OAI361461.Sheets.{_su2, _su1} B} {x y : OAI361461.Sheets.Hom.{_su0, _su1, _su2} a b} : Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAI361461.Sheets.Hom.app.{_su0, _su1, _su2} x) (OAI361461.Sheets.Hom.app.{_su0, _su1, _su2} y) → Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} x y := by cases x; cases y; intros; simp_all
theorem _root_.OAI361461.Sheets.Hom.ext_iff.{_su0, _su1, _su2} {S : OAI361461.Site.{_su2}} {A : OAI361461.Site.pt.{_su2} S → Type _su0} {B : OAI361461.Site.pt.{_su2} S → Type _su1} {a : OAI361461.Sheets.{_su2, _su0} A} {b : OAI361461.Sheets.{_su2, _su1} B} {x y : OAI361461.Sheets.Hom.{_su0, _su1, _su2} a b} : Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} x y ↔ Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAI361461.Sheets.Hom.app.{_su0, _su1, _su2} x) (OAI361461.Sheets.Hom.app.{_su0, _su1, _su2} y) := by cases x; cases y; simp
instance {a : Sheets A} {b : Sheets B} :
    CoeFun (a.Hom b) (fun _ => ∀ p, A p → B p) :=
  ⟨Hom.app⟩
end Sheets
structure Sh (S : Site.{u}) where
  carrier : S.pt → Type v
  sheets : Sheets carrier
variable {S : Site}
instance {S : Site.{u}} : CoeFun (Sh.{u,v} S) (fun _ => S.pt → Type v) :=
  ⟨Sh.carrier⟩
abbrev Sh.Hom (A : Sh S) (B : Sh S) := A.sheets.Hom B.sheets
structure Geom (S : Site) (T : Site) where
  pt : S.pt → T.pt
  overS (U : T.Obj) : Sheets (S := S) (fun p => T.ptOver U (pt p))
  map {U V : T.Obj} (f : U ⟶ V) :
    (overS U).Map (overS V) (fun p => T.map f (pt p))
class Sheets.Additive {A : S.pt → Type*} [∀ p, AddCommGroup (A p)] (a : Sheets A) : Prop where
  zero : a.Global (fun _ => 0)
  add : a.Map₂ a a (fun _ => (· + ·))
  neg : a.Map a (fun _ => (- ·))
instance {T : Site} : CoeFun (Geom S T) (fun _ => S.pt → T.pt) :=
  ⟨Geom.pt⟩
structure AbSh (S : Site.{u}) where
  stalk : S.pt → AddCommGrpCat.{v}
  sheets : Sheets (fun p => stalk p)
  additive : sheets.Additive
noncomputable instance _inst_9602_additive_4.{_su0, _su1} : ∀ {S : OAI361461.Site.{_su0}} (self : OAI361461.AbSh.{_su0, _su1} S), OAI361461.Sheets.Additive.{_su1, _su0} (OAI361461.AbSh.sheets.{_su0, _su1} self) := @_root_.OAI361461.AbSh.additive.{_su0, _su1}
abbrev AbSh.toSh (A : AbSh S) : Sh S := ⟨_, A.sheets⟩
structure AbSh.Hom (A : AbSh S) (B : AbSh S) where
  app : ∀ p, A.stalk p →+ B.stalk p
  map : A.sheets.Map B.sheets (fun p => app p)
theorem _root_.OAI361461.AbSh.Hom.ext_iff.{_su0, _su1, _su2} {S : OAI361461.Site.{_su0}} {A : OAI361461.AbSh.{_su0, _su1} S} {B : OAI361461.AbSh.{_su0, _su2} S} {x y : OAI361461.AbSh.Hom.{_su0, _su1, _su2} A B} : Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} x y ↔ Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAI361461.AbSh.Hom.app.{_su0, _su1, _su2} x) (OAI361461.AbSh.Hom.app.{_su0, _su1, _su2} y) := by cases x; cases y; simp
theorem _root_.OAI361461.AbSh.Hom.ext.{_su0, _su1, _su2} {S : OAI361461.Site.{_su0}} {A : OAI361461.AbSh.{_su0, _su1} S} {B : OAI361461.AbSh.{_su0, _su2} S} {x y : OAI361461.AbSh.Hom.{_su0, _su1, _su2} A B} : Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAI361461.AbSh.Hom.app.{_su0, _su1, _su2} x) (OAI361461.AbSh.Hom.app.{_su0, _su1, _su2} y) → Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} x y := by cases x; cases y; intros; simp_all
end OAI361461
end
end
section
section
noncomputable section
universe u
namespace OAI361461
open CategoryTheory
variable {S : Site.{u}} {A : S.pt → Type*} {B : S.pt → Type*}
  {a : Sheets A} {b : Sheets B}
namespace Sheets
def IsLocal (a : Sheets A) : Prop :=
  ∀ x, ∃ (U : S.Obj) (_ : S.ptOver U x) (e : ∀ y, S.ptOver U y → (A x ≃ A y)),
    ∀ i, a.Good (fun y v => e y v i)
structure Lisse (a : Sheets A) : Prop where
  isLocal : a.IsLocal
  finite (x : S.pt) : Finite (A x)
theorem IsLocal.of_map (ha : a.IsLocal) (e : ∀ x, A x ≃ B x)
    (he : a.Map b (fun x => e x)) : b.IsLocal := by
  intro x
  obtain ⟨U, u, t, ht⟩ := ha x
  exact ⟨U, u, fun y v => (e x).symm.trans ((t y v).trans (e y)), fun i => he (ht _)⟩
theorem Lisse.of_map (ha : a.Lisse) (e : ∀ x, A x ≃ B x)
    (he : a.Map b (fun x => e x)) : b.Lisse where
  isLocal := ha.isLocal.of_map e he
  finite x := have := ha.finite x; Finite.of_equiv _ (e x)
structure Frame (a : Sheets A) (U : S.Obj) (I : Type*) where
  equiv (p : S.pt) (x : S.ptOver U p) : I ≃ A p
  good (i : I) : a.Good (fun p x => equiv p x i)
variable {U V : S.Obj} {I : Type*} {J : Type*}
instance : CoeFun (a.Frame U I) (fun _ => ∀ p, S.ptOver U p → (I ≃ A p)) :=
  ⟨Frame.equiv⟩
def Frame.res (e : a.Frame U I) (f : V ⟶ U) : a.Frame V I :=
  ⟨fun p y => e p (S.map f p y), fun i => a.res f (e.good i)⟩
def Frame.relabel (e : a.Frame U I) (f : J ≃ I) : a.Frame U J :=
  ⟨fun p y => f.trans (e p y), fun i => e.good (f i)⟩
theorem IsLocal.frame (ha : a.IsLocal) (p : S.pt) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (e : a.Frame U (A p)), e p x = .refl _ := by
  obtain ⟨U, x, e, he⟩ := ha p
  exact ⟨U, x, Frame.relabel ⟨e, he⟩ (e p x).symm, Equiv.symm_trans_self _⟩
theorem IsLocal.refine_frame (ha : a.IsLocal) {p : S.pt} (x : S.ptOver U p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U) (e : a.Frame V (A p)),
      S.map f p y = x ∧ e p y = .refl _ := by
  obtain ⟨W, z, d, hd⟩ := ha.frame p
  obtain ⟨V, y, f, g, hy, rfl⟩ := S.refine_pair x z
  exact ⟨V, y, f, d.res g, hy, hd⟩
theorem IsLocal.of_frames
    (h : ∀ p, ∃ (U : S.Obj) (_ : S.ptOver U p) (I : Type*), Nonempty (a.Frame U I)) :
    a.IsLocal := by
  intro p
  obtain ⟨U, x, I, ⟨e⟩⟩ := h p
  let d := e.relabel (e p x).symm
  exact ⟨U, x, d, d.good⟩
def reindex (a : Sheets A) (e : ∀ p, A p ≃ B p) : Sheets B where
  Good s := a.Good (fun p x => (e p).symm (s p x))
  res f _ h := a.res f h
  locality h := a.locality h
  exists_good {p} i := by
    obtain ⟨U, x, s, hs, eq⟩ := a.exists_good ((e p).symm i)
    exact ⟨U, x, fun q y => e q (s q y), by simpa, by simp [eq]⟩
  local_eq hs ht _ x eq := by
    obtain ⟨V, y, f, hy, h⟩ := a.local_eq hs ht x (by rw [eq])
    exact ⟨V, y, f, hy, fun q z => (e q).symm.injective (h q z)⟩
theorem map_reindex (a : Sheets A) (e : ∀ p, A p ≃ B p) :
    a.Map (a.reindex e) (fun p => e p) := by
  intro U s hs
  change a.Good (fun p x => (e p).symm (e p (s p x)))
  simpa
theorem map_reindex_symm (a : Sheets A) (e : ∀ p, A p ≃ B p) :
    (a.reindex e).Map a (fun p => (e p).symm) := fun _ _ hs => hs
theorem Lisse.reindex (ha : a.Lisse) (e : ∀ p, A p ≃ B p) : (a.reindex e).Lisse :=
  ha.of_map e (a.map_reindex e)
theorem IsLocal.reindex (ha : a.IsLocal) (e : ∀ p, A p ≃ B p) : (a.reindex e).IsLocal :=
  ha.of_map e (a.map_reindex e)
end Sheets
namespace Site
structure FTest (S : Site.{u}) where
  size : S.pt → ℕ
  sheets : Sheets (fun p => Fin (size p))
  isLocal : sheets.IsLocal
abbrev FTest.obj (T : FTest S) (p : S.pt) := Fin (T.size p)
theorem FTest.lisse (T : FTest S) : T.sheets.Lisse :=
  ⟨T.isLocal, fun _ => inferInstance⟩
structure FPath (S : Site.{u}) (x y : S.pt) where
  test (T : FTest S) : T.obj x ≃ T.obj y
  natural {T R : FTest S} (f : T.sheets.Hom R.sheets) (i : T.obj x) :
    test R (f x i) = f y (test T i)
end Site
namespace Sheets.Lisse
structure Model (a : Sheets A) where
  test : S.FTest
  equiv (p : S.pt) : A p ≃ test.obj p
  to_map : a.Map test.sheets (fun p => equiv p)
  from_map : test.sheets.Map a (fun p => (equiv p).symm)
theorem nonempty_model (ha : a.Lisse) : Nonempty (Model a) := by
  have := ha.finite
  choose n e using fun p => Finite.exists_equiv_fin (A p)
  let e' := fun p => (e p).some
  exact ⟨⟨⟨n, a.reindex e', (ha.reindex e').isLocal⟩, e', a.map_reindex _, a.map_reindex_symm _⟩⟩
def model (ha : a.Lisse) : Model a := ha.nonempty_model.some
end Sheets.Lisse
namespace Site.FPath
variable {x y z w : S.pt}
def tr (g : S.FPath x y) (ha : a.Lisse) : A x ≃ A y :=
  (ha.model.equiv x).trans ((g.test ha.model.test).trans (ha.model.equiv y).symm)
theorem tr_map (g : S.FPath x y) (ha : a.Lisse) (hb : b.Lisse)
    {f : ∀ p, A p → B p} (hf : a.Map b f) (i : A x) :
    g.tr hb (f x i) = f y (g.tr ha i) := by
  let f' : ha.model.test.sheets.Hom hb.model.test.sheets :=
    ⟨fun p j => hb.model.equiv p (f p ((ha.model.equiv p).symm j)),
      fun _ _ hs => hb.model.to_map (hf (ha.model.from_map hs))⟩
  apply (hb.model.equiv y).injective
  simpa [tr, f'] using g.natural f' (ha.model.equiv x i)
theorem tr_hom (g : S.FPath x y) (ha : a.Lisse) (hb : b.Lisse)
    (f : a.Hom b) (i : A x) : g.tr hb (f x i) = f y (g.tr ha i) :=
  g.tr_map ha hb f.map i
theorem tr_test (g : S.FPath x y) (T : FTest S) : g.tr T.lisse = g.test T := by
  ext i
  have h := g.natural (T := T) (R := T.lisse.model.test)
    ⟨fun p => T.lisse.model.equiv p, T.lisse.model.to_map⟩ i
  change g.test _ (T.lisse.model.equiv x i) = T.lisse.model.equiv y _ at h
  simp [tr, h]
theorem test_ext {g h : S.FPath x y} (H : ∀ T, g.test T = h.test T) : g = h := by
  cases g; cases h
  congr; exact funext H
theorem ext {g h : S.FPath x y}
    (H : ∀ {A : S.pt → Type} {a : Sheets A} (ha : a.Lisse), g.tr ha = h.tr ha) :
    g = h := test_ext fun T => by simpa only [tr_test] using H T.lisse
protected def refl (x : S.pt) : S.FPath x x := ⟨fun _ => .refl _, fun _ _ => rfl⟩
protected def trans (g : S.FPath x y) (h : S.FPath y z) : S.FPath x z where
  test T := (g.test T).trans (h.test T)
  natural f i := by simp [natural]
protected def symm (g : S.FPath x y) : S.FPath y x where
  test T := (g.test T).symm
  natural f i := by rw [Equiv.symm_apply_eq, natural, Equiv.apply_symm_apply]
@[simp]
theorem tr_refl (x : S.pt) (ha : a.Lisse) : (FPath.refl x).tr ha = .refl _ := by
  ext; simp [tr, FPath.refl]
@[simp]
theorem tr_trans (g : S.FPath x y) (h : S.FPath y z) (ha : a.Lisse) :
    (g.trans h).tr ha = (g.tr ha).trans (h.tr ha) := by
  ext; simp [tr, FPath.trans]
@[simp]
theorem tr_symm (g : S.FPath x y) (ha : a.Lisse) : g.symm.tr ha = (g.tr ha).symm := rfl
@[simp] theorem refl_trans (g : S.FPath x y) : (FPath.refl x).trans g = g := by apply FPath.ext; simp
@[simp] theorem trans_refl (g : S.FPath x y) : g.trans (.refl y) = g := by apply FPath.ext; simp
@[simp] theorem symm_trans (g : S.FPath x y) : g.symm.trans g = .refl y := by apply FPath.ext; simp
@[simp] theorem trans_symm (g : S.FPath x y) : g.trans g.symm = .refl x := by apply FPath.ext; simp
@[simp] theorem symm_symm (g : S.FPath x y) : g.symm.symm = g := rfl
theorem symm_trans_rev (g : S.FPath x y) (h : S.FPath y z) :
    (g.trans h).symm = h.symm.trans g.symm := rfl
theorem trans_assoc (g : S.FPath x y) (h : S.FPath y z) (k : S.FPath z w) :
    (g.trans h).trans k = g.trans (h.trans k) := rfl
instance : Group (S.FPath x x) where
  mul g h := h.trans g
  one := .refl x
  inv g := g.symm
  mul_assoc _ _ _ := rfl
  one_mul := trans_refl
  mul_one := refl_trans
  inv_mul_cancel := trans_symm
theorem mul_def (g h : S.FPath x x) : g * h = h.trans g := rfl
theorem inv_def (g : S.FPath x x) : g⁻¹ = g.symm := rfl
theorem one_def : (1 : S.FPath x x) = .refl x := rfl
protected def cast (h : x = y) : S.FPath x y := h ▸ .refl _
theorem tr_cast (ha : a.Lisse) (h : x = y) :
    (FPath.cast h).tr ha = Equiv.cast (congrArg A h) := by
  subst y; exact tr_refl x ha
end Site.FPath
namespace Site
def Clopen (S : Site) (P : S.pt → Prop) : Prop :=
  ∀ p, ∃ (U : S.Obj) (_ : S.ptOver U p), ∀ q, S.ptOver U q → (P p ↔ P q)
def Preconnected (S : Site) : Prop :=
  ∀ ⦃P⦄, S.Clopen P → ∀ p q, (P p ↔ P q)
end Site
end OAI361461
end
end
end
section
section
namespace OAI361461
open CategoryTheory
namespace Site
theorem refine_square (S : Site) {U V W : S.Obj} (f : V ⟶ U) (g : W ⟶ U)
    {p : S.pt} (x : S.ptOver V p) (y : S.ptOver W p) (h : S.map f p x = S.map g p y) :
    ∃ (Z : S.Obj) (z : S.ptOver Z p) (i : Z ⟶ V) (j : Z ⟶ W),
      S.map i p z = x ∧ S.map j p z = y ∧ (i ≫ f) = (j ≫ g) := by
  obtain ⟨Z, z, i, j, rfl, rfl⟩ := S.refine_pair x y
  obtain ⟨Z', z', k, rfl, e⟩ := S.refine_eq ((i ≫ f)) ((j ≫ g)) z (by simpa using h)
  exact ⟨Z', z', (k ≫ i), (k ≫ j), S.map_comp .., S.map_comp .., by simpa using e⟩
end Site
variable {S : Site}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {U V : S.Obj}
namespace Sheets
lemma Good.congr {s t : S.Fam A U} (hs : a.Good s)
    (h : ∀ p x, s p x = t p x) : a.Good t :=
  (show s = t from funext fun p => funext (h p)) ▸ hs
lemma Good.res {s : S.Fam A U} (hs : a.Good s) (f : V ⟶ U) :
    a.Good (fun p y => s p (S.map f p y)) :=
  a.res f hs
lemma exists_good_over (a : Sheets A) {p : S.pt} (x : S.ptOver U p) (v : A p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ s : S.Fam A V, a.Good s ∧ s p y = v := by
  obtain ⟨W, z, t, ht, rfl⟩ := a.exists_good v
  obtain ⟨V, y, i, j, rfl, rfl⟩ := S.refine_pair x z
  exact ⟨V, y, i, rfl, _, ht.res j, rfl⟩
lemma Map.id (a : Sheets A) : a.Map a (fun _ x => x) :=
  fun _ _ h => h
lemma Map.comp {f : ∀ p, A p → B p} {g : ∀ p, B p → C p}
    (hg : b.Map c g) (hf : a.Map b f) : a.Map c (fun p x => g p (f p x)) :=
  fun _ _ h => hg (hf h)
lemma Map.global {f : ∀ p, A p → B p} (hf : a.Map b f) {s : ∀ p, A p} (hs : a.Global s) :
    b.Global (fun p => f p (s p)) :=
  fun U => hf (hs U)
lemma Map.reflect {f : ∀ p, A p → B p} (hf : a.Map b f)
    (hinj : ∀ p, Function.Injective (f p)) {s : S.Fam A U}
    (h : b.Good (fun p x => f p (s p x))) : a.Good s := by
  apply a.locality
  intro p x
  obtain ⟨V, y, i, rfl, t, ht, e⟩ := a.exists_good_over x (s p x)
  obtain ⟨W, z, j, rfl, e'⟩ := b.local_eq (hf ht) (h.res i) y (congrArg (f p) e)
  refine ⟨W, z, (j ≫ i), S.map_comp .., (ht.res j).congr fun q z' => hinj q ?_⟩
  simpa using e' q z'
lemma ext {a a' : Sheets A} (h : ∀ U (s : S.Fam A U), a.Good s ↔ a'.Good s) :
    a = a' := by
  have e : @a.Good = @a'.Good := funext fun U => funext fun s => propext (h U s)
  cases a
  cases a'
  cases e
  rfl
lemma eq_of_le {a a' : Sheets A} (h : a.Map a' (fun _ x => x)) : a = a' :=
  ext fun _ _ => ⟨fun hs => h hs, fun hs => h.reflect (fun _ => Function.injective_id) hs⟩
def id (a : Sheets A) : a.Hom a := ⟨_, Map.id _⟩
def Hom.comp (g : b.Hom c) (f : a.Hom b) : a.Hom c :=
  ⟨_, g.map.comp f.map⟩
@[simp] lemma id_app (a : Sheets A) (p : S.pt) (x : A p) : a.id p x = x := rfl
@[simp] lemma Hom.comp_app (g : b.Hom c) (f : a.Hom b) (p : S.pt) (x : A p) :
    g.comp f p x = g p (f p x) := rfl
structure Basis (A : S.pt → Type*) where
  Basic {U : S.Obj} (s : S.Fam A U) : Prop
  res {U V : S.Obj} (f : V ⟶ U) {s : S.Fam A U} (hs : Basic s) :
    Basic (fun p y => s p (S.map f p y))
  exists_basic {p : S.pt} (a : A p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U), Basic s ∧ s p x = a
  local_eq {U : S.Obj} {s t : S.Fam A U} (hs : Basic s) (ht : Basic t)
    {p : S.pt} (x : S.ptOver U p) (h : s p x = t p x) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U), S.map f p y = x ∧
      ∀ q z, s q (S.map f q z) = t q (S.map f q z)
namespace Basis
variable (e : Basis A)
def Local (s : S.Fam A U) : Prop :=
  ∀ p (x : S.ptOver U p),
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U), S.map f p y = x ∧
      e.Basic (fun q z => s q (S.map f q z))
lemma local_of_basic {s : S.Fam A U} (h : e.Basic s) : e.Local s :=
  fun p x => ⟨U, x, 𝟙 U, S.map_id p x, e.res _ h⟩
lemma local_res {s : S.Fam A U} (h : e.Local s) (f : V ⟶ U) :
    e.Local (fun p y => s p (S.map f p y)) := by
  intro p x
  obtain ⟨W, y, g, he, hb⟩ := h p (S.map f p x)
  obtain ⟨Z, z, i, j, hx, _, sq⟩ := S.refine_square f g x y he.symm
  refine ⟨Z, z, i, hx, ?_⟩
  simpa only [← S.map_comp, sq] using e.res j hb
def generate : Sheets A where
  Good := e.Local
  res f _ h := e.local_res h f
  locality h p x := by
    obtain ⟨V, y, i, rfl, h'⟩ := h p x
    obtain ⟨W, z, j, rfl, hb⟩ := h' p y
    exact ⟨W, z, (j ≫ i), S.map_comp .., by simpa using hb⟩
  exists_good v := by
    obtain ⟨U, x, s, hs, h⟩ := e.exists_basic v
    exact ⟨U, x, s, e.local_of_basic hs, h⟩
  local_eq hs ht _ x h := by
    obtain ⟨V, y, i, rfl, hsb⟩ := hs _ x
    obtain ⟨W, z, j, rfl, htb⟩ := e.local_res ht i _ y
    obtain ⟨Z, z', k, rfl, he⟩ := e.local_eq (e.res j hsb) htb z h
    exact ⟨Z, z', (k ≫ j ≫ i), by simp, by simpa using he⟩
lemma good {s : S.Fam A U} (h : e.Basic s) : e.generate.Good s :=
  e.local_of_basic h
lemma map {f : ∀ p, A p → B p}
    (h : ∀ ⦃U⦄ ⦃s : S.Fam A U⦄, e.Basic s → b.Good (fun p x => f p (s p x))) :
    e.generate.Map b f := by
  intro U s hs
  apply b.locality
  intro p x
  obtain ⟨V, y, i, h', hb⟩ := hs p x
  exact ⟨V, y, i, h', h hb⟩
lemma map₂ (e' : Basis B) {f : ∀ p, A p → B p → C p}
    (h : ∀ ⦃U⦄ ⦃s : S.Fam A U⦄ ⦃t : S.Fam B U⦄, e.Basic s → e'.Basic t →
      c.Good (fun p x => f p (s p x) (t p x))) :
    e.generate.Map₂ e'.generate c f := by
  intro U s t hs ht
  apply c.locality
  intro p x
  obtain ⟨V, y, i, rfl, hs'⟩ := hs p x
  obtain ⟨W, z, j, rfl, ht'⟩ := (ht.res i) p y
  exact ⟨W, z, (j ≫ i), S.map_comp .., by simpa using h (e.res j hs') ht'⟩
end Basis
end Sheets
namespace Site
def chartBasis (S : Site) (U : S.Obj) : Sheets.Basis (S.ptOver U) where
  Basic {V} s := ∃ f : V ⟶ U, S.map f = s
  res g _ hs := by
    obtain ⟨f, rfl⟩ := hs
    exact ⟨(g ≫ f), funext fun _ => funext fun _ => S.map_comp ..⟩
  exists_basic x := ⟨U, x, S.map (𝟙 U), ⟨𝟙 U, rfl⟩, S.map_id ..⟩
  local_eq hs ht _ x h := by
    obtain ⟨f, rfl⟩ := hs
    obtain ⟨g, rfl⟩ := ht
    obtain ⟨W, y, i, e, hi⟩ := S.refine_eq f g x h
    exact ⟨W, y, i, e, fun q z => by rw [← S.map_comp, ← S.map_comp, hi]⟩
def chart (S : Site) (U : S.Obj) : Sheets (S.ptOver U) :=
  (S.chartBasis U).generate
lemma chart_good (S : Site) {U V : S.Obj} (f : V ⟶ U) : (S.chart U).Good (S.map f) :=
  (S.chartBasis U).good ⟨f, rfl⟩
lemma chart_good_id (S : Site) (U : S.Obj) :
    (S.chart U).Good (U := U) (fun _ x => x) :=
  (S.chart_good (𝟙 U)).congr fun _ _ => S.map_id ..
end Site
namespace Sheets
lemma Good.map {s : S.Fam A U} (hs : a.Good s) : (S.chart U).Map a s :=
  (S.chartBasis U).map (by rintro V _ ⟨f, rfl⟩; exact hs.res f)
lemma Map.good {s : S.Fam A U} (hs : (S.chart U).Map a s) : a.Good s :=
  hs (S.chart_good_id U)
abbrev Sec (a : Sheets A) (U : S.Obj) := (S.chart U).Hom a
def mkSec (a : Sheets A) (s : S.Fam A U) (hs : a.Good s) : a.Sec U :=
  ⟨s, hs.map⟩
@[simp] lemma mkSec_app (s : S.Fam A U) (hs : a.Good s) :
    (a.mkSec s hs).app = s := rfl
lemma Hom.good (s : a.Sec U) : a.Good s :=
  s.map.good
def Hom.res (s : a.Sec U) (i : V ⟶ U) : a.Sec V :=
  a.mkSec _ (s.good.res i)
@[simp] lemma Hom.res_app (s : a.Sec U) (i : V ⟶ U) (p : S.pt) (x : S.ptOver V p) :
    s.res i p x = s p (S.map i p x) := rfl
def constBasis (S : Site) (X : Type*) : Basis (fun _ : S.pt => X) where
  Basic s := ∃ x : X, s = fun _ _ => x
  res _ _ hs := by obtain ⟨x, rfl⟩ := hs; exact ⟨x, rfl⟩
  exists_basic {p} x := by
    obtain ⟨U, y⟩ := S.inhabited p
    exact ⟨U, y.some, fun _ _ => x, ⟨x, rfl⟩, rfl⟩
  local_eq hs ht _ x h := by
    obtain ⟨_, rfl⟩ := hs
    obtain ⟨_, rfl⟩ := ht
    exact ⟨_, x, 𝟙 _, S.map_id .., fun _ _ => h⟩
def const (S : Site) (X : Type*) : Sheets (fun _ : S.pt => X) :=
  (constBasis S X).generate
lemma global_const {X : Type*} (S : Site) (x : X) :
    (const S X).Global (fun _ => x) :=
  fun _ => (constBasis S X).good ⟨x, rfl⟩
lemma map_from_const {X : Type*} {f : ∀ p, X → A p}
    (h : ∀ x, a.Global (fun p => f p x)) : (const S X).Map a f :=
  (constBasis S X).map (by rintro U _ ⟨x, rfl⟩; exact h x U)
lemma map_const (S : Site) {X Y : Type*} (f : X → Y) :
    (const S X).Map (const S Y) (fun _ => f) :=
  map_from_const fun _ => global_const S _
lemma map₂_const (S : Site) {X Y Z : Type*} (f : X → Y → Z) :
    (const S X).Map₂ (const S Y) (const S Z) (fun _ => f) :=
  (constBasis S X).map₂ (constBasis S Y) (by
    rintro U _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact global_const S _ U)
abbrev Sections (a : Sheets A) := (const S Unit).Hom a
def mkGlobal (a : Sheets A) (s : ∀ p, A p) (hs : a.Global s) : a.Sections :=
  ⟨fun p _ => s p, map_from_const fun _ => hs⟩
@[simp] lemma mkGlobal_app (s : ∀ p, A p) (hs : a.Global s) (p : S.pt) :
    a.mkGlobal s hs p () = s p := rfl
lemma Hom.isGlobal (s : a.Sections) : a.Global (fun p => s p ()) :=
  s.map.global (global_const S ())
end Sheets
def Sh.const (S : Site) (X : Type*) : Sh S := ⟨_, Sheets.const S X⟩
def Site.yon (S : Site) (U : S.Obj) : Sh S := ⟨_, S.chart U⟩
def Site.yonMap (S : Site) {U V : S.Obj} (i : U ⟶ V) : (S.yon U).Hom (S.yon V) :=
  ⟨_, (S.chart_good i).map⟩
namespace Sheets
instance const_additive (S : Site) (X : Type*) [AddCommGroup X] :
    (const S X).Additive where
  zero := global_const S 0
  add := map₂_const S _
  neg := map_const S _
section
variable [∀ p, AddCommGroup (A p)]
lemma global_zero (a : Sheets A) [ha : a.Additive] : a.Global 0 := ha.zero
lemma good_zero (a : Sheets A) [a.Additive] (U : S.Obj) : a.Good (U := U) 0 :=
  a.global_zero U
variable [ha : a.Additive] {s t : S.Fam A U}
lemma Good.add (hs : a.Good s) (ht : a.Good t) : a.Good (s + t) := ha.add hs ht
lemma Good.neg (hs : a.Good s) : a.Good (-s) := ha.neg hs
lemma Good.sub (hs : a.Good s) (ht : a.Good t) : a.Good (s - t) := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg
lemma Good.nsmul (hs : a.Good s) (n : ℕ) : a.Good (n • s) := by
  induction n with
  | zero => rw [zero_nsmul]; exact a.good_zero U
  | succ n ih => rw [succ_nsmul]; exact ih.add hs
lemma Good.zsmul (hs : a.Good s) (z : ℤ) : a.Good (z • s) := by
  cases z with
  | ofNat n => simpa using hs.nsmul n
  | negSucc n => simpa using (hs.nsmul (n+1)).neg
end
namespace Hom
lemma app_injective : Function.Injective (fun f : a.Hom b => f.app) := by
  intro f g h
  exact Hom.ext h
variable [∀ p, AddCommGroup (B p)] [b.Additive]
instance : Zero (a.Hom b) :=
  ⟨⟨0, fun _ _ _ => b.good_zero _⟩⟩
instance : Add (a.Hom b) :=
  ⟨fun f g => ⟨f.app + g.app, fun _ _ hs => (f.map hs).add (g.map hs)⟩⟩
instance : Neg (a.Hom b) :=
  ⟨fun f => ⟨-f.app, fun _ _ hs => (f.map hs).neg⟩⟩
instance : Sub (a.Hom b) :=
  ⟨fun f g => ⟨f.app - g.app, fun _ _ hs => (f.map hs).sub (g.map hs)⟩⟩
instance : SMul ℕ (a.Hom b) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ hs => (f.map hs).nsmul n⟩⟩
instance : SMul ℤ (a.Hom b) :=
  ⟨fun z f => ⟨z • f.app, fun _ _ hs => (f.map hs).zsmul z⟩⟩
instance : AddCommGroup (a.Hom b) :=
  Function.Injective.addCommGroup app app_injective rfl (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) (by intros; rfl)
@[simp] lemma zero_app : (0 : a.Hom b).app = 0 := rfl
@[simp] lemma add_app (f g : a.Hom b) : (f + g).app = f.app + g.app := rfl
@[simp] lemma neg_app (f : a.Hom b) : (-f).app = -f.app := rfl
@[simp] lemma sub_app (f g : a.Hom b) : (f - g).app = f.app - g.app := rfl
@[simp] lemma nsmul_app (n : ℕ) (f : a.Hom b) : (n • f).app = n • f.app := rfl
@[simp] lemma zsmul_app (z : ℤ) (f : a.Hom b) : (z • f).app = z • f.app := rfl
end Hom
def evalAdd (a : Sheets A) [∀ p, AddCommGroup (B p)] (b : Sheets B) [b.Additive]
    (p : S.pt) (x : A p) : a.Hom b →+ B p where
  toFun f := f p x
  map_zero' := rfl
  map_add' _ _ := rfl
end Sheets
namespace AbSh
abbrev Sec (A : AbSh S) (U : S.Obj) := A.sheets.Sec U
abbrev Sections (A : AbSh S) := A.sheets.Sections
def const (S : Site) (X : Type*) [AddCommGroup X] : AbSh S where
  stalk _ := AddCommGrpCat.of X
  sheets := Sheets.const S X
  additive := Sheets.const_additive S X
end AbSh
end OAI361461
end
end
section
section
namespace OAI361461
open CategoryTheory
namespace Geom
variable {R : Site} {S : Site} {T : Site}
variable (f : Geom S T)
variable {A : T.pt → Type*} {B : T.pt → Type*} {C : T.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {U V : T.Obj} {D : S.Obj}
lemma lift_pair {W : T.Obj}
    (u : (f.overS U).Sec D) (v : (f.overS V).Sec D)
    {p : S.pt} (x : S.ptOver D p)
    (i : W ⟶ U) (j : W ⟶ V) (z : T.ptOver W (f p))
    (hu : u p x = T.map i _ z)
    (hv : v p x = T.map j _ z) :
    ∃ (E : S.Obj) (y : S.ptOver E p) (k : E ⟶ D) (w : (f.overS W).Sec E),
      S.map k p y = x ∧ w p y = z ∧
      (∀ q t, u q (S.map k q t) = T.map i _ (w q t)) ∧
      (∀ q t, v q (S.map k q t) = T.map j _ (w q t)) := by
  obtain ⟨D', x', k, rfl, w, hw, rfl⟩ := (f.overS W).exists_good_over x z
  obtain ⟨E, y, l, rfl, hu'⟩ := (f.overS U).local_eq (u.good.res k) (f.map i hw) x' hu
  obtain ⟨E', y', m, rfl, hv'⟩ := (f.overS V).local_eq ((v.good.res k).res l)
    ((f.map j hw).res l) y hv
  refine ⟨E', y', (m ≫ l ≫ k), (f.overS W).mkSec _ ((hw.res l).res m), by simp, rfl, ?_, ?_⟩
  · intro q t
    simpa using hu' q (S.map m q t)
  · simpa using hv'
def pullBasis (a : Sheets A) : Sheets.Basis (fun p => A (f p)) where
  Basic {D} s :=
    ∃ (U : T.Obj) (u : (f.overS U).Sec D) (t : a.Sec U),
      (fun p x => t (f p) (u p x)) = s
  res i _ hs := by
    obtain ⟨U, u, t, rfl⟩ := hs
    exact ⟨U, u.res i, t, rfl⟩
  exists_basic {p} x := by
    obtain ⟨U, y, t, ht, rfl⟩ := a.exists_good x
    obtain ⟨D, d, u, hu, rfl⟩ := (f.overS U).exists_good y
    exact ⟨D, d, _, ⟨U, Sheets.mkSec _ u hu, Sheets.mkSec _ t ht, rfl⟩, rfl⟩
  local_eq h₁ h₂ p x h := by
    obtain ⟨U, u, s, rfl⟩ := h₁
    obtain ⟨V, v, t, rfl⟩ := h₂
    obtain ⟨W, z, i, j, hu, hv⟩ := T.refine_pair (u p x) (v p x)
    obtain ⟨Z, z', k, rfl, he⟩ := a.local_eq (s.good.res i) (t.good.res j) z (by
      rw [hu, hv]; exact h)
    obtain ⟨E, y, l, w, hy, _, hu', hv'⟩ := f.lift_pair u v x ((k ≫ i)) ((k ≫ j)) z'
      (by simpa using hu.symm) (by simpa using hv.symm)
    refine ⟨E, y, l, hy, fun q t' => ?_⟩
    dsimp only
    rw [hu', hv']
    simpa using he _ (w q t')
def pullSheets (a : Sheets A) : Sheets (fun p => A (f p)) :=
  (f.pullBasis a).generate
lemma pull_good {u : S.Fam (fun p => T.ptOver U (f p)) D} (hu : (f.overS U).Good u)
    {s : T.Fam A U} (hs : a.Good s) : (f.pullSheets a).Good (fun p x => s (f p) (u p x)) :=
  (f.pullBasis a).good ⟨U, Sheets.mkSec _ _ hu, a.mkSec _ hs, rfl⟩
lemma from_pull {Z : S.pt → Type*} {z : Sheets Z} {m : ∀ p, A (f p) → Z p}
    (h : ∀ ⦃U⦄ (s : a.Sec U), (f.overS U).Map z (fun p x => m p (s (f p) x))) :
    (f.pullSheets a).Map z m :=
  (f.pullBasis a).map (by rintro D s ⟨U, u, t, rfl⟩; exact h t u.good)
lemma pull_map {m : ∀ q, A q → B q} (h : a.Map b m) :
    (f.pullSheets a).Map (f.pullSheets b) (fun p => m (f p)) :=
  f.from_pull fun _ s _ _ hu => f.pull_good hu (h s.good)
lemma pull_global {s : ∀ q, A q} (h : a.Global s) :
    (f.pullSheets a).Global (fun p => s (f p)) := by
  intro D
  apply Sheets.locality
  intro p x
  obtain ⟨U, y⟩ := T.inhabited (f p)
  obtain ⟨E, y, i, hi, u, hu, _⟩ := (f.overS U).exists_good_over x y.some
  exact ⟨E, y, i, hi, f.pull_good hu (h U)⟩
lemma from_pull₂ {Z : S.pt → Type*} {z : Sheets Z} {m : ∀ p, A (f p) → B (f p) → Z p}
    (h : ∀ ⦃U⦄ (s : a.Sec U) (t : b.Sec U),
      (f.overS U).Map z (fun p x => m p (s (f p) x) (t (f p) x))) :
    (f.pullSheets a).Map₂ (f.pullSheets b) z m := by
  apply (f.pullBasis a).map₂ (f.pullBasis b)
  rintro D _ _ ⟨U, u, s, rfl⟩ ⟨V, v, t, rfl⟩
  apply Sheets.locality
  intro p x
  obtain ⟨W, y, i, j, hu, hv⟩ := T.refine_pair (u p x) (v p x)
  obtain ⟨E, y', k, w, e, _, hu', hv'⟩ := f.lift_pair u v x i j y hu.symm hv.symm
  refine ⟨E, y', k, e, (h (s.res i) (t.res j) w.good).congr fun q y => ?_⟩
  simp [hu', hv']
lemma pull_map₂ {m : ∀ q, A q → B q → C q} (h : a.Map₂ b c m) :
    (f.pullSheets a).Map₂ (f.pullSheets b) (f.pullSheets c) (fun p => m (f p)) :=
  f.from_pull₂ fun _ s t _ _ hu => f.pull_good hu (h s.good t.good)
lemma pull_chart (U : T.Obj) : f.pullSheets (T.chart U) = f.overS U :=
  Eq.symm <| Sheets.eq_of_le fun _ _ hu => f.pull_good hu (T.chart_good_id U)
lemma pull_const (X : Type*) : f.pullSheets (Sheets.const T X) = Sheets.const S X :=
  Eq.symm <| Sheets.eq_of_le <| Sheets.map_from_const fun x => f.pull_global (Sheets.global_const T x)
instance pull_additive [∀ p, AddCommGroup (A p)] (a : Sheets A) [ha : a.Additive] :
    (f.pullSheets a).Additive where
  zero := f.pull_global ha.zero
  add := f.pull_map₂ ha.add
  neg := f.pull_map ha.neg
def pullHom (s : a.Hom b) : (f.pullSheets a).Hom (f.pullSheets b) :=
  ⟨_, f.pull_map s.map⟩
def pullSec (s : a.Sec U) : (f.overS U).Hom (f.pullSheets a) :=
  ⟨fun p => s (f p), fun _ _ hu => f.pull_good hu s.good⟩
def pullSections (s : a.Sections) : (f.pullSheets a).Sections :=
  Sheets.mkGlobal _ _ (f.pull_global s.isGlobal)
@[simp] lemma pullHom_app (s : a.Hom b) (p : S.pt) : f.pullHom s p = s (f p) := rfl
@[simp] lemma pullSec_app (s : a.Sec U) (p : S.pt) : f.pullSec s p = s (f p) := rfl
@[simp] lemma pullSections_app (s : a.Sections) (p : S.pt) :
    f.pullSections s p () = s (f p) () := rfl
def pullSh (F : Sh T) : Sh S := ⟨_, f.pullSheets F.sheets⟩
def pullAb (F : AbSh T) : AbSh S where
  stalk p := F.stalk (f p)
  sheets := f.pullSheets F.sheets
  additive := f.pull_additive F.sheets
def comp (g : Geom R S) : Geom R T where
  pt p := f (g p)
  overS U := g.pullSheets (f.overS U)
  map i := g.pull_map (f.map i)
def id (S : Site) : Geom S S where
  pt p := p
  overS := S.chart
  map i := (S.chart_good i).map
theorem ext {f g : Geom S T} (h : ∀ p, f p = g p)
    (h' : ∀ U, (f.overS U).Map (g.overS U) (fun p x => h p ▸ x)) :
    f = g := by
  rcases f with ⟨pf, of_, mf⟩
  rcases g with ⟨pg, og, mg⟩
  obtain rfl : pf = pg := funext h
  obtain rfl : of_ = og := funext fun U => Sheets.eq_of_le (h' U)
  rfl
lemma pull_comp (g : Geom R S) (a : Sheets A) :
    (f.comp g).pullSheets a = g.pullSheets (f.pullSheets a) :=
  Sheets.eq_of_le <| (f.comp g).from_pull fun _ s => g.pull_map (f.pullSec s).map
lemma pull_id (a : Sheets A) : (id T).pullSheets a = a :=
  Sheets.eq_of_le <| (id T).from_pull fun _ s => s.map
lemma comp_assoc {Q : Site} (g : Geom R S) (h : Geom Q R) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  refine ext (fun _ => rfl) fun U => ?_
  change (h.pullSheets (g.pullSheets _)).Map ((g.comp h).pullSheets _) (fun _ x => x)
  rw [pull_comp]
  exact Sheets.Map.id _
@[simp] lemma comp_id : f.comp (id S) = f := by
  refine ext (fun _ => rfl) fun U => ?_
  change ((id S).pullSheets _).Map _ (fun _ x => x)
  rw [pull_id]
  exact Sheets.Map.id _
@[simp] lemma id_comp : (id T).comp f = f := by
  refine ext (fun _ => rfl) fun U => ?_
  change (f.pullSheets (T.chart U)).Map _ (fun _ x => x)
  rw [pull_chart]
  exact Sheets.Map.id _
lemma comp_pt (g : Geom R S) (p : R.pt) : (f.comp g) p = f (g p) := rfl
lemma id_pt (p : T.pt) : id T p = p := rfl
end Geom
lemma Sheets.Map.pull_trans
    {R : Site} {S : Site} {T : Site}
    {g : Geom S T} {f : Geom R S}
    {A : T.pt → Type*} {a : Sheets A} {B : S.pt → Type*} {b : Sheets B}
    {C : R.pt → Type*} {c : Sheets C}
    {u : ∀ p, A (g p) → B p} {v : ∀ p, B (f p) → C p}
    (hu : (g.pullSheets a).Map b u) (hv : (f.pullSheets b).Map c v) :
    ((g.comp f).pullSheets a).Map c (fun p x => v p (u _ x)) := by
  rw [Geom.pull_comp]
  exact hv.comp (f.pull_map hu)
end OAI361461
end
end
section
section
namespace OAI361461
open CategoryTheory
namespace Site
theorem refine_family (S : Site) {ι : Type*} [Finite ι] {U : ι → S.Obj} {p : S.pt}
    (x : ∀ i, S.ptOver (U i) p) :
    ∃ V y, ∃ f : ∀ i, V ⟶ U i, ∀ i, S.map (f i) p y = x i := by
  classical
  cases nonempty_fintype ι
  suffices h : ∀ t : Finset ι, ∃ V y, ∀ i ∈ t, ∃ f : V ⟶ U i, S.map f p y = x i by
    obtain ⟨V, y, h⟩ := h Finset.univ
    exact ⟨V, y, Classical.skolem.mp (fun i => h i (Finset.mem_univ i))⟩
  intro t
  induction t using Finset.induction with
  | empty => simpa using S.inhabited p
  | @insert i _ _ ih =>
    obtain ⟨V, y, h⟩ := ih
    obtain ⟨W, z, g, f, hg, rfl⟩ := S.refine_pair (x i) y
    refine ⟨W, z, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨g, hg⟩
    obtain ⟨k, hk⟩ := h j hj
    exact ⟨(f ≫ k), by simpa⟩
variable {S : Site} {p : S.pt} {U V : S.Obj}
abbrev Near (x : S.ptOver U p) (P : ∀ q, S.ptOver U q → Prop) :=
  ∃ (W : S.Obj) (y : S.ptOver W p) (f : W ⟶ U), S.map f p y = x ∧
    ∀ q z, P q (S.map f q z)
namespace Near
variable {x : S.ptOver U p} {P Q : ∀ q, S.ptOver U q → Prop}
theorem of_forall (h : ∀ q z, P q z) : Near x P :=
  ⟨U, x, 𝟙 _, by simp, fun _ _ => h ..⟩
theorem self (hp : Near x P) : P p x := by
  obtain ⟨_, y, _, rfl, h⟩ := hp
  exact h p y
theorem mono (hp : Near x P) (h : ∀ q z, P q z → Q q z) : Near x Q := by
  obtain ⟨_, _, _, e, hp⟩ := hp
  exact ⟨_, _, _, e, fun q z => h _ _ (hp q z)⟩
theorem of_map (f : V ⟶ U) (y : S.ptOver V p)
    (hp : Near y fun q w => P q (S.map f q w)) : Near (S.map f p y) P := by
  obtain ⟨W, z, g, rfl, h⟩ := hp
  exact ⟨W, z, (g ≫ f), by simp, by simpa⟩
theorem map (f : V ⟶ U) (y : S.ptOver V p) (hp : Near (S.map f p y) P) :
    Near y (fun q w => P q (S.map f q w)) := by
  obtain ⟨W, z, g, e, h⟩ := hp
  obtain ⟨Z, t, i, j, -, ey, he⟩ := S.refine_square _ _ _ _ e
  exact ⟨Z, t, j, ey, fun q w => by dsimp; rw [← map_comp, ← he, map_comp]; exact h ..⟩
theorem and (hp : Near x P) (hq : Near x Q) : Near x (fun q z => P q z ∧ Q q z) := by
  obtain ⟨W, z, g, rfl, h⟩ := hp
  exact of_map g z ((hq.map g z).mono fun q w hw => ⟨h q w, hw⟩)
theorem all {ι : Type*} [Finite ι] {P : ι → ∀ q, S.ptOver U q → Prop}
    (hp : ∀ i, Near x (P i)) : Near x (fun q z => ∀ i, P i q z) := by
  classical
  cases nonempty_fintype ι
  suffices h : ∀ s : Finset ι, Near x (fun q z => ∀ i ∈ s, P i q z) by simpa using h Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => exact of_forall (by simp)
  | @insert i _ _ ih => simpa using (hp i).and ih
end Near
end Site
namespace Sheets
variable {S : Site} {U : S.Obj}
variable {A : S.pt → Type*} {B : S.pt → Type*} {a : Sheets A} {b : Sheets B}
  {C : S.pt → Type*} {c : Sheets C}
theorem Good.near_eq {p : S.pt} {x : S.ptOver U p} {s t : S.Fam A U}
    (hs : a.Good s) (ht : a.Good t) (e : s p x = t p x) :
    Site.Near x (fun q z => s q z = t q z) :=
  a.local_eq hs ht x e
def prod (a : Sheets A) (b : Sheets B) : Sheets (fun p => A p × B p) where
  Good s := a.Good (fun p x => (s p x).1) ∧ b.Good (fun p x => (s p x).2)
  res f _ h := ⟨h.1.res f, h.2.res f⟩
  locality h := by
    choose V y f e g using h
    exact ⟨a.locality (fun p x => ⟨_, _, _, e p x, (g p x).1⟩),
      b.locality (fun p x => ⟨_, _, _, e p x, (g p x).2⟩)⟩
  exists_good := by
    rintro p ⟨u, v⟩
    obtain ⟨U, x, s, hs, rfl⟩ := a.exists_good u
    obtain ⟨V, y, f, rfl, t, ht, rfl⟩ := b.exists_good_over x v
    exact ⟨V, y, fun q z => (s q (S.map f q z), t q z), ⟨hs.res f, ht⟩, rfl⟩
  local_eq hs ht _ x e :=
    Site.Near.mono ((hs.1.near_eq ht.1 (congrArg Prod.fst e)).and
      (hs.2.near_eq ht.2 (congrArg Prod.snd e))) fun _ _ h => Prod.ext h.1 h.2
theorem Good.pair {s : S.Fam A U} {t : S.Fam B U} (hs : a.Good s) (ht : b.Good t) :
    (a.prod b).Good (fun p x => (s p x, t p x)) := ⟨hs, ht⟩
theorem map_fst (a : Sheets A) (b : Sheets B) : (a.prod b).Map a (fun _ => Prod.fst) :=
  fun _ _ h => h.1
theorem map_snd (a : Sheets A) (b : Sheets B) : (a.prod b).Map b (fun _ => Prod.snd) :=
  fun _ _ h => h.2
theorem Map.pair {f : ∀ p, C p → A p} {g : ∀ p, C p → B p}
    (hf : c.Map a f) (hg : c.Map b g) :
    c.Map (a.prod b) (fun p x => (f p x, g p x)) :=
  fun _ _ h => ⟨hf h, hg h⟩
theorem Map₂.uncurry {f : ∀ p, A p → B p → C p} (hf : a.Map₂ b c f) :
    (a.prod b).Map c (fun p x => f p x.1 x.2) := fun _ _ h => hf h.1 h.2
theorem Map.curry {f : ∀ p, A p × B p → C p} (hf : (a.prod b).Map c f) :
    a.Map₂ b c (fun p x y => f p (x, y)) := fun _ _ _ hs ht => hf (hs.pair ht)
instance [∀ p, AddCommGroup (A p)] [∀ p, AddCommGroup (B p)] [a.Additive] [b.Additive] :
    (a.prod b).Additive where
  zero _ := ⟨a.good_zero _, b.good_zero _⟩
  add _ _ _ h g := ⟨h.1.add g.1, h.2.add g.2⟩
  neg _ _ h := ⟨h.1.neg, h.2.neg⟩
variable {ι : Type*} [Finite ι] {D : ι → S.pt → Type*}
def pi (d : ∀ i, Sheets (D i)) : Sheets (fun p => ∀ i, D i p) where
  Good s := ∀ i, (d i).Good (fun p x => s p x i)
  res f _ h i := (h i).res f
  locality h i := (d i).locality fun p x => by
    obtain ⟨_, _, _, e, g⟩ := h p x
    exact ⟨_, _, _, e, g i⟩
  exists_good {p} v := by
    choose U x s hs e using fun i => (d i).exists_good (v i)
    obtain ⟨V, y, f, h⟩ := S.refine_family x
    exact ⟨V, y, fun q z i => s i q (S.map (f i) q z), fun i => (hs i).res _,
      funext fun i => by simp only [h, e]⟩
  local_eq hs ht _ _ e :=
    Site.Near.mono (Site.Near.all fun i => (hs i).near_eq (ht i) (congr_fun e i))
      fun _ _ h => funext h
theorem map_eval (d : ∀ i, Sheets (D i)) (i) :
    (pi d).Map (d i) (fun _ x => x i) := fun _ _ h => h i
theorem Map.pi {d : ∀ i, Sheets (D i)} {f : ∀ i p, A p → D i p} (hf : ∀ i, a.Map (d i) (f i)) :
    a.Map (pi d) (fun p v i => f i p v) := fun _ _ h i => hf i h
instance {d : ∀ i, Sheets (D i)} [∀ i p, AddCommGroup (D i p)] [∀ i, (d i).Additive] :
    (pi d).Additive where
  zero _ i := (d i).good_zero _
  add _ _ _ h g i := (h i).add (g i)
  neg _ _ h i := (h i).neg
theorem _root_.OAI361461.Geom.pull_prod {R : Site} (f : Geom R S)
    (a : Sheets A) (b : Sheets B) :
    f.pullSheets (a.prod b) = (f.pullSheets a).prod (f.pullSheets b) :=
  eq_of_le ((f.pull_map (map_fst a b)).pair (f.pull_map (map_snd a b)))
theorem _root_.OAI361461.Geom.pull_pi {R : Site} (f : Geom R S)
    (d : ∀ i, Sheets (D i)) :
    f.pullSheets (pi d) = pi (fun i => f.pullSheets (d i)) :=
  eq_of_le (Map.pi fun i => f.pull_map (map_eval d i))
end Sheets
end OAI361461
end
end
section
section
noncomputable section
namespace OAI361461
open CategoryTheory
variable {S : Site} {U V : S.Obj}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
  {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {ι : Type*} [Finite ι] {D : ι → S.pt → Type*} {d : ∀ i, Sheets (D i)}
variable {I : Type*} {J : Type*}
variable {R : Site}
namespace Sheets
theorem isLocal_const (S : Site) (I : Type*) : (const S I).IsLocal := by
  intro p
  obtain ⟨U, x⟩ := S.inhabited p
  exact ⟨U, x.some, fun _ _ => .refl I, fun i => global_const S i U⟩
theorem lisse_const (S : Site) (I : Type*) [Finite I] : (const S I).Lisse :=
  ⟨isLocal_const _ _, fun _ => inferInstance⟩
def Frame.prod (e : a.Frame U I) (f : b.Frame U J) : (a.prod b).Frame U (I × J) where
  equiv p x := (e p x).prodCongr (f p x)
  good ij := ⟨e.good ij.1, f.good ij.2⟩
theorem IsLocal.prod (ha : a.IsLocal) (hb : b.IsLocal) : (a.prod b).IsLocal :=
  of_frames fun p => by
    obtain ⟨U, x, e, -⟩ := ha.frame p
    obtain ⟨V, y, g, f, -⟩ := hb.refine_frame x
    exact ⟨V, y, _, ⟨(e.res g).prod f⟩⟩
theorem Lisse.prod (ha : a.Lisse) (hb : b.Lisse) : (a.prod b).Lisse where
  isLocal := ha.isLocal.prod hb.isLocal
  finite p := have := ha.finite p; have := hb.finite p; inferInstance
def Frame.pi {M : ι → Type*} (e : ∀ i, (d i).Frame U (M i)) :
    (pi d).Frame U (∀ i, M i) where
  equiv p x := Equiv.piCongrRight fun i => e i p x
  good m i := (e i).good (m i)
theorem family_frame (hd : ∀ i, (d i).IsLocal) (p : S.pt) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (e : ∀ i, (d i).Frame U (D i p)),
      ∀ i, e i p x = .refl _ := by
  choose V y e he using fun i => (hd i).frame p
  obtain ⟨U, x, f, h⟩ := S.refine_family y
  exact ⟨U, x, fun i => (e i).res (f i), fun i => by simp [Frame.res, h, he]⟩
theorem IsLocal.pi (hd : ∀ i, (d i).IsLocal) : (pi d).IsLocal :=
  of_frames fun p => let ⟨_, x, e, _⟩ := family_frame hd p; ⟨_, x, _, ⟨.pi e⟩⟩
theorem Lisse.pi (hd : ∀ i, (d i).Lisse) : (pi d).Lisse where
  isLocal := IsLocal.pi fun i => (hd i).isLocal
  finite p := have := fun i => (hd i).finite p; inferInstance
def Frame.pull (e : a.Frame U I) (f : Geom R S) {V : R.Obj} (u : (f.overS U).Sec V) :
    (f.pullSheets a).Frame V I where
  equiv p x := e (f p) (u p x)
  good i := f.pull_good u.good (e.good i)
theorem IsLocal.pull (ha : a.IsLocal) (f : Geom R S) : (f.pullSheets a).IsLocal :=
  of_frames fun p => by
    obtain ⟨U, x, e, -⟩ := ha.frame (f p)
    obtain ⟨V, y, u, hu, -⟩ := (f.overS U).exists_good x
    exact ⟨V, y, _, ⟨e.pull f (mkSec _ u hu)⟩⟩
theorem Lisse.pull (ha : a.Lisse) (f : Geom R S) : (f.pullSheets a).Lisse :=
  ⟨ha.isLocal.pull f, fun p => ha.finite (f p)⟩
end Sheets
namespace Site.FPath
variable {p q : S.pt}
open Sheets
theorem tr_prod (g : S.FPath p q) (ha : a.Lisse) (hb : b.Lisse) :
    g.tr (ha.prod hb) = (g.tr ha).prodCongr (g.tr hb) := by
  ext v : 1
  exact Prod.ext (g.tr_map (ha.prod hb) ha (map_fst a b) v).symm
    (g.tr_map (ha.prod hb) hb (map_snd a b) v).symm
theorem tr_pi (g : S.FPath p q) (hd : ∀ i, (d i).Lisse) :
    g.tr (Lisse.pi hd) = Equiv.piCongrRight (fun i => g.tr (hd i)) := by
  ext v i
  exact (g.tr_map (Lisse.pi hd) (hd i) (map_eval d i) v).symm
theorem tr_map₂ (g : S.FPath p q) (ha : a.Lisse) (hb : b.Lisse) (hc : c.Lisse)
    {f : ∀ r, A r → B r → C r} (hf : a.Map₂ b c f) (v : A p) (w : B p) :
    g.tr hc (f p v w) = f q (g.tr ha v) (g.tr hb w) := by
  simpa [tr_prod _ ha hb] using g.tr_map (ha.prod hb) hc hf.uncurry (v, w)
variable [∀ p, AddCommGroup (A p)] [hadd : a.Additive] in
def trAdd (g : S.FPath p q) (ha : a.Lisse) : A p ≃+ A q :=
  ⟨g.tr ha, g.tr_map₂ ha ha ha hadd.add⟩
@[simp] theorem trAdd_toEquiv [∀ p, AddCommGroup (A p)] [a.Additive]
    (g : S.FPath p q) (ha : a.Lisse) : (g.trAdd ha).toEquiv = g.tr ha := rfl
theorem tr_congr (g : S.FPath p q) {a' : Sheets A} (e : a = a') (ha : a.Lisse) (ha' : a'.Lisse) :
    g.tr ha = g.tr ha' := by subst a'; rfl
theorem tr_global (g : S.FPath p q) (ha : a.Lisse)
    {s : ∀ r, A r} (hs : a.Global s) : g.tr ha (s p) = s q :=
  g.tr_hom (lisse_const S Unit) ha (mkGlobal a s hs) ()
@[simp]
theorem tr_const (g : S.FPath p q) (I : Type*) [Finite I] :
    g.tr (lisse_const S I) = .refl _ := by
  ext i
  exact g.tr_global _ (global_const S i)
end Site.FPath
namespace Geom
open Site.FPath
variable (f : Geom R S) {p q r : R.pt}
def sendPath (g : R.FPath p q) : S.FPath (f p) (f q) where
  test t := g.tr (t.lisse.pull f)
  natural {_ _} k v := g.tr_hom _ _ (f.pullHom k) v
@[simp]
theorem sendPath_tr (g : R.FPath p q) (ha : a.Lisse) :
    (f.sendPath g).tr ha = g.tr (ha.pull f) := by
  ext v
  apply (ha.model.equiv (f q)).injective
  simp only [Site.FPath.tr, sendPath, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact g.tr_map (ha.pull f) (ha.model.test.lisse.pull f) (f.pull_map ha.model.to_map) v
@[simp]
theorem sendPath_refl (p : R.pt) : f.sendPath (.refl p) = .refl _ := by apply Site.FPath.ext; simp
@[simp]
theorem sendPath_symm (g : R.FPath p q) :
    f.sendPath g.symm = (f.sendPath g).symm := by apply Site.FPath.ext; simp
theorem sendPath_trans (g : R.FPath p q) (h : R.FPath q r) :
    f.sendPath (g.trans h) = (f.sendPath g).trans (f.sendPath h) := by apply Site.FPath.ext; simp
theorem sendPath_comp {T : Site} (e : Geom S T) (g : R.FPath p q) :
    (e.comp f).sendPath g = e.sendPath (f.sendPath g) := by
  apply Site.FPath.ext
  intros
  erw [sendPath_tr, sendPath_tr, sendPath_tr]
  exact g.tr_congr (e.pull_comp f _) _ _
theorem sendPath_id (g : R.FPath p q) : (id R).sendPath g = g := by
  apply Site.FPath.ext
  intros
  rw [sendPath_tr]
  exact g.tr_congr (pull_id _) _ _
end Geom
end OAI361461
end
end
end
section
noncomputable section
namespace OAI361461
open CategoryTheory
universe u v
variable {S : Site.{u}} {A : S.pt → Type v}
namespace Site.G
structure Rep (A : S.pt → Type*) (p : S.pt) where
  chart : S.Obj
  family : S.Fam A chart
  pt : S.ptOver chart p
namespace Rep
variable {p : S.pt}
def Common (a b : Rep A p) : Prop :=
  ∃ (U : S.Obj) (x : S.ptOver U p) (i : U ⟶ a.chart) (j : U ⟶ b.chart),
    S.map i p x = a.pt ∧ S.map j p x = b.pt ∧
    ∀ q y, a.family q (S.map i q y) = b.family q (S.map j q y)
instance : Setoid (Rep A p) where
  r := Common
  iseqv := by
    constructor
    · intro a
      exact ⟨a.chart, a.pt, 𝟙 _, 𝟙 _, S.map_id _ _, S.map_id _ _, fun _ _ => rfl⟩
    · rintro a b ⟨U, x, i, j, hi, hj, h⟩
      exact ⟨U, x, j, i, hj, hi, fun q y => (h q y).symm⟩
    · rintro a b c ⟨U, x, i, j, hi, hj, h⟩ ⟨V, y, k, l, hk, hl, h'⟩
      obtain ⟨W, z, f, g, hf, hg⟩ := S.refine_pair x y
      have eq : S.map (f ≫ j) p z = S.map (g ≫ k) p z := by simp [hf, hg, hj, hk]
      obtain ⟨T, t, e, he, heq⟩ := S.refine_eq _ _ _ eq
      refine ⟨T, t, e ≫ f ≫ i, e ≫ g ≫ l, by simp [he, hf, hi], by simp [he, hg, hl], ?_⟩
      intro q w
      simp only [map_comp]
      rw [h, ← h']
      simp only [← map_comp, Category.assoc, heq]
end Rep
end Site.G
namespace Site
def G (A : S.pt → Type v) (p : S.pt) : Type (max u v) :=
  Quotient (α := G.Rep A p) inferInstance
namespace G
variable {p : S.pt} {U V : S.Obj}
variable {B : S.pt → Type*} {C : S.pt → Type*} {D : S.pt → Type*}
def germ (s : S.Fam A U) (x : S.ptOver U p) : G A p :=
  Quotient.mk _ ⟨U, s, x⟩
theorem inductionOn {P : G A p → Prop} (g : G A p)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (x : S.ptOver U p), P (germ s x)) : P g :=
  Quotient.inductionOn g (fun ⟨_, s, x⟩ => of_germ _ s x)
theorem germ_eq_iff (s : S.Fam A U) (x : S.ptOver U p)
    (t : S.Fam A V) (y : S.ptOver V p) :
    germ s x = germ t y ↔ ∃ (W : S.Obj) (z : S.ptOver W p) (i : W ⟶ U) (j : W ⟶ V),
      S.map i p z = x ∧ S.map j p z = y ∧ ∀ q w, s q (S.map i q w) = t q (S.map j q w) :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩
theorem germ_eq (s t : S.Fam A U) (x : S.ptOver U p) :
    germ s x = germ t x ↔ ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U),
      S.map i p y = x ∧ ∀ q w, s q (S.map i q w) = t q (S.map i q w) := by
  rw [germ_eq_iff]
  constructor
  · rintro ⟨W, z, i, j, hi, hj, h⟩
    obtain ⟨V, y, k, hk, e⟩ := S.refine_eq i j z (hi.trans hj.symm)
    refine ⟨V, y, k ≫ i, by rw [map_comp, hk, hi], ?_⟩
    intro q w
    rw [map_comp, h, ← map_comp, ← e, map_comp]
  · rintro ⟨V, y, i, hi, h⟩; exact ⟨V, y, i, i, hi, hi, h⟩
theorem germ_congr {s t : S.Fam A U} {x : S.ptOver U p}
    (h : ∀ q y, s q y = t q y) : germ s x = germ t x :=
  congrArg (germ · x) (funext fun q => funext (h q))
theorem germ_res (s : S.Fam A U) (f : V ⟶ U) (y : S.ptOver V p) :
    germ (A := A) (fun q w => s q (S.map f q w)) y = germ s (S.map f p y) :=
  (germ_eq_iff ..).2 ⟨V, y, 𝟙 _, f, S.map_id .., rfl, by simp⟩
def lift {α : Sort*} (f : ∀ {U}, S.Fam A U → S.ptOver U p → α)
    (h : ∀ {U V} (s : S.Fam A U) (i : V ⟶ U) (y : S.ptOver V p),
      f (fun q w => s q (S.map i q w)) y = f s (S.map i p y)) : G A p → α :=
  Quotient.lift (fun a => f a.family a.pt) (by
    rintro a b ⟨W, z, i, j, hi, hj, e⟩
    rw [← hi, ← hj, ← h, ← h]
    exact congrArg (f · z) (funext fun q => funext (e q)))
@[simp] theorem lift_germ {α : Sort*} (f : ∀ {U}, S.Fam A U → S.ptOver U p → α)
    (h : _) (s : S.Fam A U) (x : S.ptOver U p) :
    lift f h (germ s x) = f s x := rfl
theorem inductionOn₂ {P : G A p → G B p → Prop} (a : G A p) (b : G B p)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (t : S.Fam B U) (x : S.ptOver U p),
      P (germ s x) (germ t x)) : P a b := by
  induction a using inductionOn with | _ U s x =>
  induction b using inductionOn with | _ V t y =>
  obtain ⟨W, z, i, j, rfl, rfl⟩ := S.refine_pair x y
  rw [← germ_res s i z, ← germ_res t j z]
  exact of_germ ..
theorem inductionOn₃ {P : G A p → G B p → G C p → Prop}
    (a : G A p) (b : G B p) (c : G C p)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (t : S.Fam B U) (u : S.Fam C U)
      (x : S.ptOver U p), P (germ s x) (germ t x) (germ u x)) : P a b c := by
  induction a, b using inductionOn₂ with | _ U s t x =>
  induction c using inductionOn with | _ V u y =>
  obtain ⟨W, z, i, j, rfl, rfl⟩ := S.refine_pair x y
  rw [← germ_res s i z, ← germ_res t i z, ← germ_res u j z]
  exact of_germ ..
theorem inductionOn₄ {P : G A p → G B p → G C p → G D p → Prop}
    (a : G A p) (b : G B p) (c : G C p) (d : G D p)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (t : S.Fam B U)
      (u : S.Fam C U) (v : S.Fam D U) (x : S.ptOver U p),
      P (germ s x) (germ t x) (germ u x) (germ v x)) : P a b c d := by
  induction a, b using inductionOn₂ with | _ U s t x =>
  induction c, d using inductionOn₂ with | _ V u v y =>
  obtain ⟨W, z, i, j, rfl, rfl⟩ := S.refine_pair x y
  rw [← germ_res s i z, ← germ_res t i z, ← germ_res u j z, ← germ_res v j z]
  exact of_germ ..
def map (f : ∀ q, A q → B q) : G A p → G B p :=
  lift (fun s x => germ (fun q y => f q (s q y)) x)
    (fun s i x => germ_res (fun q y => f q (s q y)) i x)
@[simp] theorem map_germ (f : ∀ q, A q → B q) (s : S.Fam A U) (x : S.ptOver U p) :
    map f (germ s x) = germ (fun q y => f q (s q y)) x := rfl
@[simp] theorem map_id (a : G A p) : map (fun _ x => x) a = a := by
  induction a using inductionOn; rfl
theorem map_map (f : ∀ q, B q → C q) (g : ∀ q, A q → B q) (a : G A p) :
    map f (map g a) = map (fun q x => f q (g q x)) a := by
  induction a using inductionOn; rfl
theorem map_injective {f : ∀ q, A q → B q} (h : ∀ q, Function.Injective (f q)) :
    Function.Injective (map (p := p) f) := by
  intro a b
  induction a, b using inductionOn₂ with | _ U s t x =>
  rw [map_germ, map_germ, germ_eq, germ_eq]
  rintro ⟨V, y, i, hi, e⟩
  exact ⟨V, y, i, hi, fun q z => h q (e q z)⟩
theorem map_surjective {f : ∀ q, A q → B q} (h : ∀ q, Function.Surjective (f q)) :
    Function.Surjective (map (p := p) f) := by
  intro b
  obtain ⟨g, hg⟩ := Classical.axiom_of_choice (fun q => Classical.axiom_of_choice (h q))
  exact ⟨map g b, by rw [map_map]; simp [hg]⟩
def global (s : ∀ q, A q) (p : S.pt) : G A p :=
  germ (fun q _ => s q) (S.inhabited p).choose_spec.some
theorem global_eq_germ (s : ∀ q, A q) (x : S.ptOver U p) :
    global s p = germ (fun q _ => s q) x := by
  obtain ⟨_, _, _, _, hi, hj⟩ := S.refine_pair _ x
  exact (germ_eq_iff ..).2 ⟨_, _, _, _, hi, hj, fun _ _ => rfl⟩
@[simp] theorem map_global (f : ∀ q, A q → B q) (s : ∀ q, A q) (p : S.pt) :
    map f (global s p) = global (fun q => f q (s q)) p := rfl
def unpair : G (fun q => A q × B q) p → (G A p × G B p) :=
  fun g => (map (fun _ => Prod.fst) g, map (fun _ => Prod.snd) g)
def prodEquiv : G (fun q => A q × B q) p ≃ (G A p × G B p) :=
  Equiv.ofBijective unpair <| by
    constructor
    · intro a b
      induction a, b using inductionOn₂ with | _ U s t x =>
      intro h
      simp only [unpair, map_germ, Prod.mk.injEq] at h
      obtain ⟨V, y, i, hi, e⟩ := (germ_eq _ _ _).1 h.1
      rw [← hi, ← germ_res, ← germ_res]
      have h2 := h.2
      rw [← hi, ← germ_res, ← germ_res, germ_eq] at h2
      obtain ⟨W, z, j, hj, d⟩ := h2
      exact (germ_eq ..).2 ⟨W, z, j, hj, fun q w => Prod.ext (e q _) (d q w)⟩
    · rintro ⟨a, b⟩
      induction a, b using inductionOn₂ with | _ U s t x =>
      exact ⟨germ (fun q y => (s q y, t q y)) x, rfl⟩
def pair (a : G A p) (b : G B p) : G (fun q => A q × B q) p :=
  prodEquiv.symm (a, b)
@[simp] theorem pair_germ (s : S.Fam A U) (t : S.Fam B U) (x : S.ptOver U p) :
    pair (germ s x) (germ t x) = germ (fun q y => (s q y, t q y)) x :=
  prodEquiv.symm_apply_eq.mpr rfl
def map₂ (f : ∀ q, A q → B q → C q) (a : G A p) (b : G B p) : G C p :=
  map (fun q x => f q x.1 x.2) (pair a b)
@[simp] theorem map₂_germ (f : ∀ q, A q → B q → C q) (s : S.Fam A U) (t : S.Fam B U)
    (x : S.ptOver U p) :
    map₂ f (germ s x) (germ t x) = germ (fun q y => f q (s q y) (t q y)) x := by
  rw [map₂, pair_germ, map_germ]
@[simp] theorem map₂_global (f : ∀ q, A q → B q → C q) (s : ∀ q, A q) (t : ∀ q, B q) :
    map₂ f (global s p) (global t p) = global (fun q => f q (s q) (t q)) p := by
  simp [global]
theorem map_map₂ (f : ∀ q, A q → B q → C q) (g : ∀ q, C q → D q)
    (a : G A p) (b : G B p) :
    map g (map₂ f a b) = map₂ (fun q x y => g q (f q x y)) a b := by
  induction a, b using inductionOn₂; simp
theorem map₂_map_left (f : ∀ q, C q → B q → D q) (g : ∀ q, A q → C q)
    (a : G A p) (b : G B p) :
    map₂ f (map g a) b = map₂ (fun q x y => f q (g q x) y) a b := by
  induction a, b using inductionOn₂; simp
theorem map₂_map_right (f : ∀ q, A q → C q → D q) (g : ∀ q, B q → C q)
    (a : G A p) (b : G B p) :
    map₂ f a (map g b) = map₂ (fun q x y => f q x (g q y)) a b := by
  induction a, b using inductionOn₂; simp
def extract : G A p → A p :=
  lift (fun s x => s p x) (fun _ _ _ => rfl)
@[simp] theorem extract_germ (s : S.Fam A U) (x : S.ptOver U p) :
    (germ s x).extract = s p x := rfl
@[simp] theorem extract_global (s : ∀ q, A q) (p : S.pt) :
    (global s p).extract = s p := rfl
def dup : G A p → G (G A) p :=
  lift (fun s x => germ (fun _ y => germ s y) x)
    (by
      intro _ _ s i x
      rw [← germ_res]
      exact germ_congr (fun _ y => germ_res s i y))
@[simp] theorem dup_germ (s : S.Fam A U) (x : S.ptOver U p) :
    (germ s x).dup = germ (fun _ y => germ s y) x := rfl
@[simp] theorem dup_global (s : ∀ q, A q) (p : S.pt) :
    (global s p).dup = global (global s) p := by
  obtain ⟨U, ⟨x⟩⟩ := S.inhabited p
  rw [global_eq_germ _ x, global_eq_germ (global s) x, dup_germ]
  exact germ_congr (fun _ y => (global_eq_germ _ y).symm)
@[simp] theorem extract_dup (a : G A p) : a.dup.extract = a := by
  induction a using inductionOn; rfl
@[simp] theorem map_extract_dup (a : G A p) :
    map (fun _ => extract) a.dup = a := by
  induction a using inductionOn; rfl
theorem dup_dup (a : G A p) : a.dup.dup = map (fun _ => dup) a.dup := by
  induction a using inductionOn; rfl
@[simp] theorem extract_map (f : ∀ q, A q → B q) (a : G A p) :
    (map f a).extract = f p a.extract := by
  induction a using inductionOn; rfl
theorem dup_map (f : ∀ q, A q → B q) (a : G A p) :
    (map f a).dup = map (fun _ => map f) a.dup := by
  induction a using inductionOn; rfl
@[simp] theorem extract_map₂ (f : ∀ q, A q → B q → C q) (a : G A p) (b : G B p) :
    (map₂ f a b).extract = f p a.extract b.extract := by
  induction a, b using inductionOn₂; simp
theorem dup_map₂ (f : ∀ q, A q → B q → C q) (a : G A p) (b : G B p) :
    (map₂ f a b).dup = map₂ (fun _ => map₂ f) a.dup b.dup := by
  induction a, b using inductionOn₂; simp
def Pred (P : ∀ q, A q → Prop) (a : G A p) : Prop :=
  ∃ y : G (fun q => Subtype (P q)) p, a = map (fun _ => Subtype.val) y
variable {P : ∀ q, A q → Prop} {Q : ∀ q, B q → Prop} {R : ∀ q, C q → Prop}
theorem pred_germ {s : S.Fam A U} (x : S.ptOver U p)
    (h : ∀ q y, P q (s q y)) : Pred P (germ s x) :=
  ⟨germ (fun q y => ⟨s q y, h q y⟩) x, rfl⟩
theorem pred_global {s : ∀ q, A q} (p : S.pt) (h : ∀ q, P q (s q)) :
    Pred P (global s p) := pred_germ _ (fun q _ => h q)
theorem pred_germ_iff (s : S.Fam A U) (x : S.ptOver U p) :
    Pred P (germ s x) ↔ ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U),
      S.map i p y = x ∧ ∀ q z, P q (s q (S.map i q z)) := by
  constructor
  · rintro ⟨g, h⟩
    induction g using inductionOn with | _ W t w =>
    rw [map_germ, germ_eq_iff] at h
    obtain ⟨V, y, i, j, hi, _, e⟩ := h
    exact ⟨V, y, i, hi, fun q z => e q z ▸ (t q _).2⟩
  · rintro ⟨V, y, i, rfl, h⟩
    rw [← germ_res]
    exact pred_germ y h
theorem Pred.inductionOn {F : ∀ a : G A p, Pred P a → Prop} (a : G A p) (h : Pred P a)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (x : S.ptOver U p)
      (h : ∀ q y, P q (s q y)), F (germ s x) (pred_germ _ h)) : F a h := by
  obtain ⟨g, rfl⟩ := h
  induction g using G.inductionOn with | _ U s x =>
  exact of_germ U _ x (fun q y => (s q y).2)
theorem Pred.inductionOn₂ {F : ∀ a : G A p, Pred P a → ∀ b : G B p, Pred Q b → Prop}
    (a : G A p) (ha : Pred P a) (b : G B p) (hb : Pred Q b)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (t : S.Fam B U) (x : S.ptOver U p)
      (h : ∀ q y, P q (s q y)) (h' : ∀ q y, Q q (t q y)),
      F (germ s x) (pred_germ _ h) (germ t x) (pred_germ _ h')) : F a ha b hb := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  induction a, b using G.inductionOn₂ with | _ U s t x =>
  exact of_germ U _ _ x (fun q y => (s q y).2) (fun q y => (t q y).2)
theorem Pred.mono {P' : ∀ q, A q → Prop} {a : G A p} (h : Pred P a)
    (f : ∀ q x, P q x → P' q x) : Pred P' a := by
  induction a, h using Pred.inductionOn with | _ _ _ _ hs =>
  exact pred_germ _ (fun q y => f _ _ (hs q y))
theorem Pred.map {a : G A p} (h : Pred P a) {f : ∀ q, A q → B q}
    (hf : ∀ q x, P q x → Q q (f q x)) : Pred Q (map f a) := by
  induction a, h using Pred.inductionOn with | _ _ _ _ hs =>
  rw [map_germ]
  exact pred_germ _ (fun q y => hf _ _ (hs q y))
theorem Pred.map₂ {a : G A p} (ha : Pred P a) {b : G B p} (hb : Pred Q b)
    {f : ∀ q, A q → B q → C q}
    (hf : ∀ q x y, P q x → Q q y → R q (f q x y)) : Pred R (map₂ f a b) := by
  induction a, ha, b, hb using Pred.inductionOn₂ with | _ _ _ _ _ hs ht =>
  rw [map₂_germ]
  exact pred_germ _ (fun q y => hf _ _ _ (hs q y) (ht q y))
theorem Pred.extract {a : G A p} (h : Pred P a) : P p a.extract := by
  induction a, h using Pred.inductionOn with | _ _ _ _ hs =>
  exact hs ..
theorem Pred.dup {a : G A p} (h : Pred P a) :
    Pred (fun _ => Pred P) a.dup := by
  induction a, h using Pred.inductionOn with | _ _ _ _ hs =>
  rw [dup_germ]
  exact pred_germ _ (fun _ _ => pred_germ _ hs)
theorem Pred.and {P' : ∀ q, A q → Prop} {a : G A p} (h : Pred P a) (h' : Pred P' a) :
    Pred (fun q x => P q x ∧ P' q x) a := by
  induction a, h using Pred.inductionOn with | _ U s x hs =>
  obtain ⟨V, y, i, hi, d⟩ := (pred_germ_iff ..).1 h'
  exact (pred_germ_iff ..).2 ⟨V, y, i, hi, fun q z => ⟨hs .., d q z⟩⟩
theorem pred_map_iff (f : ∀ q, A q → B q) (a : G A p) :
    Pred Q (map f a) ↔ Pred (fun q x => Q q (f q x)) a := by
  induction a using inductionOn
  rw [map_germ, pred_germ_iff, pred_germ_iff]
theorem pred_eq_iff (f g : ∀ q, A q → B q) (a : G A p) :
    Pred (fun q x => f q x = g q x) a ↔ map f a = map g a := by
  induction a using inductionOn
  rw [map_germ, map_germ, germ_eq, pred_germ_iff]
def subtypeEquiv (P : ∀ q, A q → Prop) (p : S.pt) :
    G (fun q => Subtype (P q)) p ≃ Subtype (Pred (p := p) P) :=
  Equiv.ofBijective
    (fun a => ⟨map (fun _ => Subtype.val) a, a, rfl⟩)
    ⟨fun _ _ e => map_injective (fun _ => Subtype.val_injective) (congrArg Subtype.val e),
      fun ⟨_, a, e⟩ => ⟨a, Subtype.ext e.symm⟩⟩
structure IsCoaction (f : ∀ p, A p → G A p) : Prop where
  counit (p : S.pt) (a : A p) : (f p a).extract = a
  coassoc (p : S.pt) (a : A p) : (f p a).dup = map f (f p a)
theorem isCoaction_dup (A : S.pt → Type*) :
    IsCoaction (A := G A) (fun _ => dup) := ⟨fun _ => extract_dup, fun _ => dup_dup⟩
end G
end Site
open Site (G)
namespace Sheets
variable {B : S.pt → Type*} {C : S.pt → Type*}
variable {p : S.pt} {U V : S.Obj}
def coact (a : Sheets A) (p : S.pt) (v : A p) : G A p :=
  let h := a.exists_good v
  G.germ h.choose_spec.choose_spec.choose h.choose_spec.choose
theorem coact_repr (a : Sheets A) (p : S.pt) (v : A p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U),
      a.coact p v = G.germ s x ∧ a.Good s ∧ s p x = v :=
  ⟨_, _, _, rfl, (a.exists_good v).choose_spec.choose_spec.choose_spec⟩
theorem coact_good (a : Sheets A) {s : S.Fam A U} (hs : a.Good s) (x : S.ptOver U p) :
    a.coact p (s p x) = G.germ s x := by
  obtain ⟨V, y, t, e, ht, h⟩ := a.coact_repr p (s p x)
  obtain ⟨W, z, i, j, rfl, rfl⟩ := S.refine_pair x y
  rw [e, ← G.germ_res t j z, ← G.germ_res s i z, G.germ_eq]
  exact a.local_eq (a.res j ht) (a.res i hs) z h
theorem good_iff_coact (a : Sheets A) (s : S.Fam A U) :
    a.Good s ↔ ∀ p x, a.coact p (s p x) = G.germ s x := by
  refine ⟨fun hs _ => a.coact_good hs, fun h => a.locality ?_⟩
  intro p x
  obtain ⟨V, y, t, e, ht, _⟩ := a.coact_repr p (s p x)
  rw [h, G.germ_eq_iff] at e
  obtain ⟨W, z, i, j, hi, _, hst⟩ := e
  exact ⟨W, z, i, hi, by simp_rw [hst]; exact a.res j ht⟩
@[simp] theorem extract_coact (a : Sheets A) (p : S.pt) (v : A p) :
    (a.coact p v).extract = v := by
  obtain ⟨_, _, _, e, _, h⟩ := a.coact_repr p v
  rw [e, G.extract_germ, h]
theorem dup_coact (a : Sheets A) (p : S.pt) (v : A p) :
    (a.coact p v).dup = G.map a.coact (a.coact p v) := by
  obtain ⟨U, x, s, e, hs, _⟩ := a.coact_repr p v
  simp [e, a.coact_good hs]
theorem isCoaction_coact (a : Sheets A) : G.IsCoaction a.coact :=
  ⟨a.extract_coact, a.dup_coact⟩
theorem coact_injective (a : Sheets A) (p : S.pt) : Function.Injective (a.coact p) :=
  Function.LeftInverse.injective (a.extract_coact p)
theorem map_iff_coact (a : Sheets A) (b : Sheets B) (f : ∀ p, A p → B p) :
    a.Map b f ↔ ∀ p v, b.coact p (f p v) = G.map f (a.coact p v) := by
  constructor
  · intro h p v
    obtain ⟨_, _, _, e, hs, rfl⟩ := a.coact_repr p v
    rw [e, G.map_germ]
    exact b.coact_good (h hs) _
  · intro h _ _ hs
    exact (b.good_iff_coact _).2 (by simp [h, a.coact_good hs])
theorem Map.coact {a : Sheets A} {b : Sheets B} {f : ∀ p, A p → B p}
    (h : a.Map b f) (p : S.pt) (v : A p) :
    b.coact p (f p v) = G.map f (a.coact p v) :=
  (a.map_iff_coact b f).1 h _ _
theorem map₂_iff_coact (a : Sheets A) (b : Sheets B) (c : Sheets C)
    (f : ∀ p, A p → B p → C p) :
    a.Map₂ b c f ↔ ∀ p u v, c.coact p (f p u v) = G.map₂ f (a.coact p u) (b.coact p v) := by
  constructor
  · intro h p u v
    obtain ⟨_, x, s, e, hs, rfl⟩ := a.coact_repr p u
    obtain ⟨_, y, t, d, ht, rfl⟩ := b.coact_repr p v
    obtain ⟨W, z, i, j, rfl, rfl⟩ := S.refine_pair x y
    rw [e, d, ← G.germ_res s i z, ← G.germ_res t j z, G.map₂_germ]
    exact c.coact_good (h (a.res i hs) (b.res j ht)) _
  · intro h _ _ _ hs ht
    exact (c.good_iff_coact _).2 (by simp [h, a.coact_good hs, b.coact_good ht])
theorem Map₂.coact {a : Sheets A} {b : Sheets B} {c : Sheets C}
    {f : ∀ p, A p → B p → C p} (h : a.Map₂ b c f) (p : S.pt) (u : A p) (v : B p) :
    c.coact p (f p u v) = G.map₂ f (a.coact p u) (b.coact p v) :=
  (a.map₂_iff_coact ..).1 h _ _ _
theorem global_iff_coact (a : Sheets A) (f : ∀ p, A p) :
    a.Global f ↔ ∀ p, a.coact p (f p) = G.global f p := by
  constructor
  · intro h p
    unfold G.global
    exact a.coact_good (h _) _
  · intro h U
    exact (a.good_iff_coact _).2 (fun _ x => (h _).trans (G.global_eq_germ f x))
theorem Global.coact {a : Sheets A} {f : ∀ p, A p} (h : a.Global f) (p : S.pt) :
    a.coact p (f p) = G.global f p := (a.global_iff_coact _).1 h p
def ofCoact (f : ∀ p, A p → G A p)
    (hf : ∀ p (a : A p), ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U),
      (∀ q y, f q (s q y) = G.germ s y) ∧ s p x = a) : Sheets A where
  Good s := ∀ p x, f p (s p x) = G.germ s x
  res i _ hs p x := (hs p _).trans (G.germ_res _ i x).symm
  locality := by
    intro _ _ h p x
    obtain ⟨_, y, i, rfl, e⟩ := h p x
    exact (e _ _).trans (G.germ_res _ i y)
  exists_good := hf _
  local_eq hs ht _ x h := (G.germ_eq ..).1 (by rw [← hs, ← ht, h])
@[simp] theorem coact_ofCoact (f : ∀ p, A p → G A p) (hf : _) :
    (ofCoact f hf).coact = f := by
  funext p v
  obtain ⟨_, _, _, e, hs, rfl⟩ := (ofCoact f hf).coact_repr p v
  exact e.trans (hs ..).symm
def ofCoalgebra (f : ∀ p, A p → G A p) (h : G.IsCoaction f) : Sheets A :=
  ofCoact f (by
    intro p v
    have e := h.coassoc p v
    have d := h.counit p v
    generalize f p v = g at d e
    induction g using G.inductionOn with | _ U s x =>
    rw [G.dup_germ, G.map_germ, G.germ_eq] at e
    obtain ⟨V, y, i, rfl, e⟩ := e
    exact ⟨V, y, fun q z => s q (S.map i q z), fun q z => by rw [G.germ_res, e], d⟩)
@[simp] theorem coact_ofCoalgebra (f : ∀ p, A p → G A p) (h : G.IsCoaction f) :
    (ofCoalgebra f h).coact = f := coact_ofCoact ..
theorem eq_of_coact_eq (a b : Sheets A) (h : a.coact = b.coact) : a = b := by
  have e : @Good _ _ a = @Good _ _ b := by
    funext U s
    rw [good_iff_coact, good_iff_coact, h]
  cases a; cases b; cases e; rfl
end Sheets
namespace Site.G
variable {B : S.pt → Type*} {C : S.pt → Type*}
def sheets (A : S.pt → Type*) : Sheets (G A) :=
  Sheets.ofCoalgebra _ (isCoaction_dup A)
@[simp] theorem coact_sheets (A : S.pt → Type*) :
    (sheets A).coact = fun _ => dup := Sheets.coact_ofCoalgebra _ _
theorem sheets_coact (a : Sheets A) :
    a.Map (sheets A) a.coact :=
  (a.map_iff_coact ..).2 (by rw [coact_sheets]; exact a.dup_coact)
theorem sheets_map (f : ∀ p, A p → B p) :
    (sheets A).Map (sheets B) (fun _ => map f) :=
  ((sheets A).map_iff_coact ..).2 (by simp [dup_map])
theorem sheets_map₂ (f : ∀ p, A p → B p → C p) :
    (sheets A).Map₂ (sheets B) (sheets C) (fun _ => map₂ f) :=
  ((sheets A).map₂_iff_coact ..).2 (by simp [dup_map₂])
theorem sheets_global (f : ∀ p, A p) : (sheets A).Global (global f) :=
  ((sheets A).global_iff_coact _).2 (by simp)
theorem sky_unique (a : Sheets A) (f : ∀ p, A p → G B p) (hf : a.Map (sheets B) f)
    (p : S.pt) (u : A p) :
    map (fun q v => (f q v).extract) (a.coact p u) = f p u := by
  rw [← map_map (fun _ => extract) f, ← hf.coact, coact_sheets, map_extract_dup]
theorem sky_ext {a : Sheets A} {f g : ∀ p, A p → G B p}
    (hf : a.Map (sheets B) f) (hg : a.Map (sheets B) g)
    (h : ∀ p u, (f p u).extract = (g p u).extract) : f = g := by
  funext p u
  rw [← sky_unique a f hf, ← sky_unique a g hg]
  simp_rw [h]
def skyEquiv (a : Sheets A) (B : S.pt → Type*) :
    a.Hom (sheets B) ≃ (∀ p, A p → B p) where
  toFun f p u := (f p u).extract
  invFun f := {
    app := fun p u => map f (a.coact p u)
    map := fun _ _ hs => sheets_map f (sheets_coact a hs) }
  left_inv f := Sheets.Hom.ext (funext fun p => funext fun u =>
    sky_unique a f.app f.map p u)
  right_inv f := funext fun p => funext fun u =>
    show (map f (a.coact p u)).extract = f p u by simp
@[simp] theorem skyEquiv_apply (a : Sheets A) (f : a.Hom (sheets B)) (p) (u) :
    skyEquiv a B f p u = (f p u).extract := rfl
theorem skyEquiv_symm_apply (a : Sheets A) (f : ∀ p, A p → B p) (p) (u) :
    (skyEquiv a B).symm f p u = map f (a.coact p u) := rfl
@[simp] theorem extract_skyEquiv_symm (a : Sheets A) (f : ∀ p, A p → B p) (p) (u) :
    ((skyEquiv a B).symm f p u).extract = f p u := by simp [skyEquiv_symm_apply]
theorem good_sheets {U : S.Obj} (s : S.Fam (G A) U) :
    (sheets A).Good s ↔ ∀ p x, germ (fun q y => (s q y).extract) x = s p x := by
  constructor
  · intro h p x
    rw [← map_germ (fun _ => extract) s, ← (sheets A).coact_good h, coact_sheets,
      map_extract_dup]
  · intro h
    have eq := funext fun p => funext fun x => h p x
    rw [← eq]
    intro p x
    rfl
theorem good_germ {U : S.Obj} (s : S.Fam A U) : (sheets A).Good (fun _ x => germ s x) :=
  fun _ _ => rfl
end Site.G
end OAI361461
end
section
noncomputable section
namespace OAI361461.Site.G
variable {S : Site} {A : S.pt → Type*} {B : S.pt → Type*} {R : S.pt → Type*}
variable {U : S.Obj} {p : S.pt}
section
variable [∀ q, One (A q)]
instance : One (G A p) := ⟨global (fun _ => 1) p⟩
@[simp] theorem global_one :
    global (A := A) (fun _ => 1) p = 1 := rfl
theorem germ_one (x : S.ptOver U p) :
    germ (A := A) (fun _ _ => 1) x = 1 := (global_eq_germ (fun _ => 1) x).symm
theorem extract_one : (1 : G A p).extract = 1 := rfl
theorem dup_one : (1 : G A p).dup = 1 :=
  dup_global (fun _ => 1) p
end
section
variable [∀ q, Zero (A q)]
instance : Zero (G A p) := ⟨global (fun _ => 0) p⟩
@[simp] theorem global_zero :
    global (A := A) (fun _ => 0) p = 0 := rfl
theorem germ_zero (x : S.ptOver U p) :
    germ (A := A) (fun _ _ => 0) x = 0 := (global_eq_germ (fun _ => 0) x).symm
@[simp] theorem extract_zero : (0 : G A p).extract = 0 := rfl
@[simp] theorem dup_zero : (0 : G A p).dup = 0 :=
  dup_global (fun _ => 0) p
end
section
variable [∀ q, Add (A q)]
instance : Add (G A p) := ⟨map₂ (fun _ => (· + ·))⟩
theorem global_add (s : ∀ q, A q) (t : ∀ q, A q) (p : S.pt) :
    global (fun q => s q + t q) p = global s p + global t p :=
  (map₂_global (fun _ => (· + ·)) s t).symm
theorem germ_add (s : S.Fam A U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y + t q y) x = germ s x + germ t x :=
  (map₂_germ (fun _ => (· + ·)) s t x).symm
@[simp] theorem extract_add (a : G A p) (b : G A p) :
    (a + b).extract = a.extract + b.extract :=
  extract_map₂ (fun _ => (· + ·)) a b
@[simp] theorem dup_add (a : G A p) (b : G A p) :
    (a + b).dup = a.dup + b.dup :=
  dup_map₂ (fun _ => (· + ·)) a b
end
section
variable [∀ q, Sub (A q)]
instance : Sub (G A p) := ⟨map₂ (fun _ => (· - ·))⟩
theorem global_sub (s : ∀ q, A q) (t : ∀ q, A q) (p : S.pt) :
    global (fun q => s q - t q) p = global s p - global t p :=
  (map₂_global (fun _ => (· - ·)) s t).symm
theorem germ_sub (s : S.Fam A U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y - t q y) x = germ s x - germ t x :=
  (map₂_germ (fun _ => (· - ·)) s t x).symm
@[simp] theorem extract_sub (a : G A p) (b : G A p) :
    (a - b).extract = a.extract - b.extract :=
  extract_map₂ (fun _ => (· - ·)) a b
@[simp] theorem dup_sub (a : G A p) (b : G A p) :
    (a - b).dup = a.dup - b.dup :=
  dup_map₂ (fun _ => (· - ·)) a b
end
section
variable [∀ q, Neg (A q)]
instance : Neg (G A p) := ⟨map (fun _ => (- ·))⟩
theorem global_neg (s : ∀ q, A q) (p : S.pt) :
    global (fun q => -s q) p = -global s p := rfl
theorem germ_neg (s : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => -s q y) x = -germ s x := rfl
@[simp] theorem extract_neg (a : G A p) :
    (-a).extract = -a.extract :=
  extract_map (fun _ => (- ·)) a
@[simp] theorem dup_neg (a : G A p) :
    (-a).dup = -a.dup :=
  dup_map (fun _ => (- ·)) a
end
instance [∀ q, AddSemigroup (A q)] : AddSemigroup (G A p) where
  add_assoc a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_add, add_assoc]
instance [∀ q, AddCommSemigroup (A q)] : AddCommSemigroup (G A p) where
  add_comm a b := by
    induction a, b using inductionOn₂
    rw [← germ_add, ← germ_add]
    exact germ_congr (fun _ _ => add_comm ..)
section
variable [∀ q, SMul ℕ (A q)]
instance : SMul ℕ (G A p) := ⟨fun n => map (fun _ => (n • ·))⟩
theorem germ_nsmul (s : S.Fam A U) (x : S.ptOver U p) (n : ℕ) :
    germ (fun q y => n • s q y) x = n • germ s x := rfl
end
section
variable [∀ q, SMul ℤ (A q)]
instance : SMul ℤ (G A p) := ⟨fun n => map (fun _ => (n • ·))⟩
theorem germ_zsmul (s : S.Fam A U) (x : S.ptOver U p) (n : ℤ) :
    germ (fun q y => n • s q y) x = n • germ s x := rfl
end
instance [∀ q, AddZeroClass (A q)] : AddZeroClass (G A p) where
  zero_add a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_add]; simp
  add_zero a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_add]; simp
instance [∀ q, AddMonoid (A q)] : AddMonoid (G A p) where
  nsmul n a := map (fun _ => (n • ·)) a
  nsmul_zero a := by
    induction a using inductionOn with | _ U s x =>
    change map _ _ = _
    rw [map_germ, ← germ_zero x]; simp
  nsmul_succ n a := by
    induction a using inductionOn
    change map _ _ = map _ _ + _
    simp [map_germ, ← germ_add, add_nsmul, one_nsmul]
instance [∀ q, AddCommMonoid (A q)] : AddCommMonoid (G A p) where
instance [∀ q, SubNegMonoid (A q)] : SubNegMonoid (G A p) where
  zsmul n a := map (fun _ => (n • ·)) a
  sub_eq_add_neg a b := by
    induction a, b using inductionOn₂
    simp [← germ_sub, ← germ_add, ← germ_neg, sub_eq_add_neg]
  zsmul_zero' a := by
    induction a using inductionOn with | _ U s x =>
    change map _ _ = _
    rw [map_germ, ← germ_zero x]
    exact germ_congr (fun _ _ => SubNegMonoid.zsmul_zero' _)
  zsmul_succ' n a := by
    induction a using inductionOn
    change map _ _ = map _ _ + _
    rw [map_germ, map_germ, ← germ_add]
    exact germ_congr (fun _ _ => SubNegMonoid.zsmul_succ' ..)
  zsmul_neg' n a := by
    induction a using inductionOn
    change map _ _ = -map _ _
    rw [map_germ, map_germ, ← germ_neg]
    exact germ_congr (fun _ _ => SubNegMonoid.zsmul_neg' ..)
instance [∀ q, AddGroup (A q)] : AddGroup (G A p) where
  neg_add_cancel a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_neg, ← germ_add]; simp
instance [∀ q, AddCommGroup (A q)] : AddCommGroup (G A p) where
section AddMonoidHomDefs
variable [∀ q, AddZeroClass (A q)] [∀ q, AddZeroClass (B q)]
def extractAddHom : G A p →+ A p where
  toFun := extract
  map_zero' := extract_zero
  map_add' := extract_add
@[simp] theorem extractAddHom_apply (a : G A p) : extractAddHom a = a.extract := rfl
def dupAddHom : G A p →+ G (G A) p where
  toFun := dup
  map_zero' := dup_zero
  map_add' := dup_add
@[simp] theorem dupAddHom_apply (a : G A p) : dupAddHom a = a.dup := rfl
def mapAddHom (f : ∀ q, A q →+ B q) : G A p →+ G B p where
  toFun := map (fun q => f q)
  map_zero' := by rw [← global_zero, map_global]; simp
  map_add' a b := by
    induction a, b using inductionOn₂
    simp [← germ_add]
theorem mapAddHom_apply (f : ∀ q, A q →+ B q) (a : G A p) :
    mapAddHom f a = G.map (fun q => f q) a := rfl
@[simp] theorem mapAddHom_germ (f : ∀ q, A q →+ B q) (s : S.Fam A U) (x : S.ptOver U p) :
    mapAddHom f (germ s x) = germ (fun q y => f q (s q y)) x := rfl
end AddMonoidHomDefs
section
variable [∀ q, Mul (A q)]
instance : Mul (G A p) := ⟨map₂ (fun _ => (· * ·))⟩
theorem global_mul (s : ∀ q, A q) (t : ∀ q, A q) (p : S.pt) :
    global (fun q => s q * t q) p = global s p * global t p :=
  (map₂_global (fun _ => (· * ·)) s t).symm
theorem germ_mul (s : S.Fam A U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y * t q y) x = germ s x * germ t x :=
  (map₂_germ (fun _ => (· * ·)) s t x).symm
theorem extract_mul (a : G A p) (b : G A p) :
    (a * b).extract = a.extract * b.extract :=
  extract_map₂ (fun _ => (· * ·)) a b
theorem dup_mul (a : G A p) (b : G A p) :
    (a * b).dup = a.dup * b.dup :=
  dup_map₂ (fun _ => (· * ·)) a b
end
section
variable [∀ q, Div (A q)]
instance : Div (G A p) := ⟨map₂ (fun _ => (· / ·))⟩
theorem global_div (s : ∀ q, A q) (t : ∀ q, A q) (p : S.pt) :
    global (fun q => s q / t q) p = global s p / global t p :=
  (map₂_global (fun _ => (· / ·)) s t).symm
theorem germ_div (s : S.Fam A U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y / t q y) x = germ s x / germ t x :=
  (map₂_germ (fun _ => (· / ·)) s t x).symm
theorem extract_div (a : G A p) (b : G A p) :
    (a / b).extract = a.extract / b.extract :=
  extract_map₂ (fun _ => (· / ·)) a b
theorem dup_div (a : G A p) (b : G A p) :
    (a / b).dup = a.dup / b.dup :=
  dup_map₂ (fun _ => (· / ·)) a b
end
section
variable [∀ q, SMul (R q) (A q)]
instance : SMul (G R p) (G A p) := ⟨map₂ (fun _ => (· • ·))⟩
theorem global_smul (s : ∀ q, R q) (t : ∀ q, A q) (p : S.pt) :
    global (fun q => s q • t q) p = global s p • global t p :=
  (map₂_global (fun _ => (· • ·)) s t).symm
theorem germ_smul (s : S.Fam R U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y • t q y) x = germ s x • germ t x :=
  (map₂_germ (fun _ => (· • ·)) s t x).symm
@[simp] theorem extract_smul (a : G R p) (b : G A p) :
    (a • b).extract = a.extract • b.extract :=
  extract_map₂ (fun _ => (· • ·)) a b
@[simp] theorem dup_smul (a : G R p) (b : G A p) :
    (a • b).dup = a.dup • b.dup :=
  dup_map₂ (fun _ => (· • ·)) a b
end
section
variable [∀ q, Inv (A q)]
instance : Inv (G A p) := ⟨map (fun _ => (·⁻¹))⟩
theorem global_inv (s : ∀ q, A q) (p : S.pt) :
    global (fun q => (s q)⁻¹) p = (global s p)⁻¹ := rfl
theorem germ_inv (s : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => (s q y)⁻¹) x = (germ s x)⁻¹ := rfl
theorem extract_inv (a : G A p) :
    (a⁻¹).extract = (a.extract)⁻¹ :=
  extract_map (fun _ => (·⁻¹)) a
theorem dup_inv (a : G A p) :
    (a⁻¹).dup = (a.dup)⁻¹ :=
  dup_map (fun _ => (·⁻¹)) a
end
instance [∀ q, Semigroup (A q)] : Semigroup (G A p) where
  mul_assoc a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_mul, mul_assoc]
instance [∀ q, CommSemigroup (A q)] : CommSemigroup (G A p) where
  mul_comm a b := by
    induction a, b using inductionOn₂
    rw [← germ_mul, ← germ_mul]
    exact germ_congr (fun _ _ => mul_comm ..)
section
variable [∀ q, NPow (A q)]
instance : NPow (G A p) := ⟨fun n => map (fun _ => (· ^ n))⟩
theorem global_npow (s : ∀ q, A q) (p : S.pt) (n : ℕ) :
    global (fun q => s q ^ n) p = global s p ^ n := rfl
theorem germ_npow (s : S.Fam A U) (x : S.ptOver U p) (n : ℕ) :
    germ (fun q y => s q y ^ n) x = germ s x ^ n := rfl
theorem extract_npow (a : G A p) (n : ℕ) :
    (a ^ n).extract = a.extract ^ n :=
  extract_map (fun _ => (· ^ n)) a
theorem dup_npow (a : G A p) (n : ℕ) :
    (a ^ n).dup = a.dup ^ n :=
  dup_map (fun _ => (· ^ n)) a
end
section
variable [∀ q, ZPow (A q)]
instance : ZPow (G A p) := ⟨fun n => map (fun _ => (· ^ n))⟩
theorem global_zpow (s : ∀ q, A q) (p : S.pt) (n : ℤ) :
    global (fun q => s q ^ n) p = global s p ^ n := rfl
theorem germ_zpow (s : S.Fam A U) (x : S.ptOver U p) (n : ℤ) :
    germ (fun q y => s q y ^ n) x = germ s x ^ n := rfl
theorem extract_zpow (a : G A p) (n : ℤ) :
    (a ^ n).extract = a.extract ^ n :=
  extract_map (fun _ => (· ^ n)) a
theorem dup_zpow (a : G A p) (n : ℤ) :
    (a ^ n).dup = a.dup ^ n :=
  dup_map (fun _ => (· ^ n)) a
end
instance [∀ q, MulOneClass (A q)] : MulOneClass (G A p) where
  one_mul a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_one x, ← germ_mul]
    simp
  mul_one a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_one x, ← germ_mul]
    simp
instance [∀ q, Monoid (A q)] : Monoid (G A p) where
  npow_zero a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_npow, ← germ_one x]
    simp
  npow_succ n a := by
    induction a using inductionOn
    simp [← germ_npow, ← germ_mul, pow_succ]
instance [∀ q, CommMonoid (A q)] : CommMonoid (G A p) where
instance [∀ q, DivInvMonoid (A q)] : DivInvMonoid (G A p) where
  div_eq_mul_inv a b := by
    induction a, b using inductionOn₂
    simp [← germ_div, ← germ_mul, ← germ_inv, div_eq_mul_inv]
  zpow_zero' a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zpow, ← germ_one x]
    exact germ_congr (fun _ _ => DivInvMonoid.zpow_zero' _)
  zpow_succ' n a := by
    induction a using inductionOn
    rw [← germ_zpow, ← germ_zpow, ← germ_mul]
    exact germ_congr (fun _ _ => DivInvMonoid.zpow_succ' ..)
  zpow_neg' n a := by
    induction a using inductionOn
    rw [← germ_zpow, ← germ_zpow, ← germ_inv]
    exact germ_congr (fun _ _ => DivInvMonoid.zpow_neg' ..)
instance [∀ q, Group (A q)] : Group (G A p) where
  inv_mul_cancel a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_one x, ← germ_inv, ← germ_mul]
    simp
instance [∀ q, CommGroup (A q)] : CommGroup (G A p) where
section
variable [∀ q, NatCast (A q)]
instance : NatCast (G A p) := ⟨fun n => global (fun q => (n : A q)) p⟩
theorem global_natCast (n : ℕ) : global (A := A) (fun q => (n : A q)) p = n := rfl
theorem germ_natCast (n : ℕ) (x : S.ptOver U p) :
    germ (A := A) (fun _ _ => n) x = n :=
  (global_eq_germ (fun q => (n : A q)) x).symm
@[simp] theorem extract_natCast (n : ℕ) : (n : G A p).extract = n := rfl
@[simp] theorem dup_natCast (n : ℕ) : (n : G A p).dup = n :=
  dup_global (fun q => (n : A q)) p
end
section
variable [∀ q, IntCast (A q)]
instance : IntCast (G A p) := ⟨fun n => global (fun q => (n : A q)) p⟩
theorem global_intCast (n : ℤ) : global (A := A) (fun q => (n : A q)) p = n := rfl
theorem germ_intCast (n : ℤ) (x : S.ptOver U p) :
    germ (A := A) (fun _ _ => n) x = n :=
  (global_eq_germ (fun q => (n : A q)) x).symm
@[simp] theorem extract_intCast (n : ℤ) : (n : G A p).extract = n := rfl
@[simp] theorem dup_intCast (n : ℤ) : (n : G A p).dup = n :=
  dup_global (fun q => (n : A q)) p
end
instance [∀ q, AddMonoidWithOne (A q)] : AddMonoidWithOne (G A p) where
  natCast_zero := by
    change ((0 : ℕ) : G A p) = 0
    rw [← global_natCast]
    simp
  natCast_succ n := by
    change ((n+1 : ℕ) : G A p) = n + 1
    rw [← global_natCast, ← global_natCast, ← global_one, ← global_add]
    simp
instance [∀ q, AddGroupWithOne (A q)] : AddGroupWithOne (G A p) where
  intCast_ofNat n := by
    change ((n : ℤ) : G A p) = n
    rw [← global_intCast, ← global_natCast]
    simp
  intCast_negSucc n := by
    change ((Int.negSucc n : ℤ) : G A p) = -((n+1 : ℕ) : G A p)
    rw [← global_intCast, ← global_natCast, ← global_neg]
    simp
instance [∀ q, Distrib (A q)] : Distrib (G A p) where
  left_distrib a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_mul, ← germ_add, left_distrib]
  right_distrib a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_mul, ← germ_add, right_distrib]
instance [∀ q, MulZeroClass (A q)] : MulZeroClass (G A p) where
  zero_mul a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_mul]
    simp
  mul_zero a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_mul]
    simp
instance [∀ q, AddCommMonoidWithOne (A q)] : AddCommMonoidWithOne (G A p) where
instance [∀ q, AddCommGroupWithOne (A q)] : AddCommGroupWithOne (G A p) where
instance [∀ q, MulZeroOneClass (A q)] : MulZeroOneClass (G A p) where
instance [∀ q, MonoidWithZero (A q)] : MonoidWithZero (G A p) where
instance [∀ q, NonUnitalNonAssocSemiring (A q)] : NonUnitalNonAssocSemiring (G A p) where
instance [∀ q, NonAssocSemiring (A q)] : NonAssocSemiring (G A p) where
instance [∀ q, NonUnitalSemiring (A q)] : NonUnitalSemiring (G A p) where
instance [∀ q, Semiring (A q)] : Semiring (G A p) where
instance [∀ q, NonUnitalNonAssocRing (A q)] : NonUnitalNonAssocRing (G A p) where
instance [∀ q, NonAssocRing (A q)] : NonAssocRing (G A p) where
instance [∀ q, NonUnitalRing (A q)] : NonUnitalRing (G A p) where
instance [∀ q, Ring (A q)] : Ring (G A p) where
instance [∀ q, CommMonoidWithZero (A q)] : CommMonoidWithZero (G A p) where
instance [∀ q, CommSemiring (A q)] : CommSemiring (G A p) where
instance [∀ q, CommRing (A q)] : CommRing (G A p) where
instance [∀ q, Monoid (R q)] [∀ q, MulAction (R q) (A q)] :
    MulAction (G R p) (G A p) where
  one_smul a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_one x, ← germ_smul]
    simp
  mul_smul a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_mul, ← germ_smul, mul_smul]
instance [∀ q, Monoid (R q)] [∀ q, AddMonoid (A q)] [∀ q, DistribMulAction (R q) (A q)] :
    DistribMulAction (G R p) (G A p) where
  smul_zero a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_smul]
    simp
  smul_add a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_add, ← germ_smul, smul_add]
instance [∀ q, Semiring (R q)] [∀ q, AddCommMonoid (A q)] [∀ q, Module (R q) (A q)] :
    Module (G R p) (G A p) where
  zero_smul a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_zero x, ← germ_smul]
    simp
  add_smul a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_add, ← germ_smul, add_smul]
section Monoid
variable [∀ q, MulOneClass (A q)] [∀ q, MulOneClass (B q)]
def germMulHom (x : S.ptOver U p) : S.Fam A U →* G A p where
  toFun s := germ s x
  map_one' := germ_one x
  map_mul' _ _ := germ_mul ..
theorem germMulHom_apply (x : S.ptOver U p) (s : S.Fam A U) :
    germMulHom x s = germ s x := rfl
def extractMulHom : G A p →* A p where
  toFun := extract
  map_one' := extract_one
  map_mul' := extract_mul
theorem extractMulHom_apply (a : G A p) :
    extractMulHom a = a.extract := rfl
def dupMulHom : G A p →* G (G A) p where
  toFun := dup
  map_one' := dup_one
  map_mul' := dup_mul
theorem dupMulHom_apply (a : G A p) :
    dupMulHom a = a.dup := rfl
def mapMulHom (f : ∀ q, A q →* B q) : G A p →* G B p where
  toFun := map (fun q => f q)
  map_one' := by rw [← global_one, map_global]; simp
  map_mul' a b := by
    induction a, b using inductionOn₂
    simp [← germ_mul]
theorem mapMulHom_apply (f : ∀ q, A q →* B q) (a : G A p) :
    mapMulHom f a = G.map (fun q => f q) a := rfl
theorem mapMulHom_germ (f : ∀ q, A q →* B q)
    (s : S.Fam A U) (x : S.ptOver U p) :
    mapMulHom f (germ s x) = germ (fun q y => f q (s q y)) x := rfl
end Monoid
section Ring
variable [∀ q, Semiring (A q)] [∀ q, Semiring (B q)]
def extractRingHom : G A p →+* A p where
  __ := extractMulHom
  __ := extractAddHom
@[simp] theorem extractRingHom_apply (a : G A p) :
    extractRingHom a = a.extract := rfl
def dupRingHom : G A p →+* G (G A) p where
  __ := dupMulHom
  __ := dupAddHom
@[simp] theorem dupRingHom_apply (a : G A p) :
    dupRingHom a = a.dup := rfl
def mapRingHom (f : ∀ q, A q →+* B q) : G A p →+* G B p where
  __ := mapMulHom (fun q => (f q).toMonoidHom)
  __ := mapAddHom (fun q => (f q).toAddMonoidHom)
theorem mapRingHom_apply (f : ∀ q, A q →+* B q) (a : G A p) :
    mapRingHom f a = G.map (fun q => f q) a := rfl
@[simp] theorem mapRingHom_germ (f : ∀ q, A q →+* B q)
    (s : S.Fam A U) (x : S.ptOver U p) :
    mapRingHom f (germ s x) = germ (fun q y => f q (s q y)) x := rfl
end Ring
def constRingHom (K : Type*) [Semiring K] (p : S.pt) : K →+* G (fun _ => K) p where
  toFun a := global (fun _ => a) p
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := global_mul ..
  map_add' _ _ := global_add ..
theorem constRingHom_apply (K : Type*) [Semiring K] (p : S.pt) (a : K) :
    constRingHom K p a = global (fun _ => a) p := rfl
def constModule (K : Type*) [Semiring K] [∀ q, AddCommMonoid (A q)] [∀ q, Module K (A q)] :
    Module K (G A p) where
  smul k := map (fun _ a => k • a)
  one_smul a := by change map _ _ = _; simp
  mul_smul k l a := by change map _ _ = map _ (map _ _); rw [map_map]; simp [mul_smul]
  smul_zero k := by change map _ _ = _; rw [← global_zero, map_global]; simp
  smul_add k a b := by
    change map _ _ = map _ _ + map _ _
    induction a, b using inductionOn₂
    simp [← germ_add, smul_add]
  add_smul k l a := by
    change map _ _ = map _ _ + map _ _
    induction a using inductionOn
    simp [← germ_add, add_smul]
  zero_smul a := by
    change map _ _ = _
    induction a using inductionOn with | _ U s x =>
    rw [map_germ, ← germ_zero x]
    simp
instance [∀ q, AddCommGroup (A q)] : Sheets.Additive (sheets A) where
  zero := sheets_global (fun _ => 0)
  add := sheets_map₂ (fun _ => (· + ·))
  neg := sheets_map (fun _ => (- ·))
end OAI361461.Site.G
namespace OAI361461.Sheets
open Site (G)
variable {S : Site} {A : S.pt → Type*} [∀ p, AddCommGroup (A p)]
variable (a : Sheets A)
section
variable [ha : a.Additive]
@[simp] theorem coact_zero (p : S.pt) : a.coact p 0 = 0 :=
  ha.zero.coact p
@[simp] theorem coact_add (p : S.pt) (x y : A p) :
    a.coact p (x + y) = a.coact p x + a.coact p y :=
  ha.add.coact ..
@[simp] theorem coact_neg (p : S.pt) (x : A p) :
    a.coact p (-x) = -a.coact p x :=
  ha.neg.coact ..
def coactAddHom (p : S.pt) : A p →+ G A p where
  toFun := a.coact p
  map_zero' := a.coact_zero p
  map_add' := a.coact_add p
@[simp] theorem coactAddHom_apply (p : S.pt) (x : A p) : a.coactAddHom p x = a.coact p x := rfl
@[simp] theorem coact_sub (p : S.pt) (x y : A p) :
    a.coact p (x - y) = a.coact p x - a.coact p y :=
  map_sub (a.coactAddHom p) x y
end
theorem additive_of_coact_add
    (h : ∀ p x y, a.coact p (x+y) = a.coact p x + a.coact p y) :
    a.Additive := by
  have hz (p) : a.coact p 0 = 0 := by simpa using h p 0 0
  exact {
    zero := (global_iff_coact ..).2 hz
    add := (map₂_iff_coact ..).2 h
    neg := (map_iff_coact ..).2 (fun p x => by
      change _ = -a.coact p x
      exact eq_neg_of_add_eq_zero_left (by rw [← h, neg_add_cancel, hz]))
  }
end OAI361461.Sheets
end
section
noncomputable section
namespace OAI361461
open Site (G)
open CategoryTheory
namespace Geom
variable {R : Site} {S : Site} {T : Site}
variable {A : T.pt → Type*} {B : T.pt → Type*} {C : T.pt → Type*}
variable (f : Geom S T)
variable {p : S.pt} {U : T.Obj} {D : S.Obj}
def gMap : G A (f p) → G (fun q => A (f q)) p :=
  G.lift (fun {U} s x => G.map (fun q => s (f q)) ((f.overS U).coact p x)) (by
    intro _ _ _ i y
    rw [(f.map i).coact, G.map_map])
theorem gMap_germ (s : T.Fam A U) (x : T.ptOver U (f p)) :
    f.gMap (G.germ s x) = G.map (fun q => s (f q)) ((f.overS U).coact p x) := rfl
theorem gMap_germ_good (s : T.Fam A U) {u : S.Fam (fun q => T.ptOver U (f q)) D}
    (hu : (f.overS U).Good u) (x : S.ptOver D p) :
    f.gMap (G.germ s (u p x)) = G.germ (fun q y => s (f q) (u q y)) x := by
  rw [gMap_germ, (f.overS U).coact_good hu, G.map_germ]
@[simp] theorem gMap_global (s : ∀ q, A q) :
    f.gMap (G.global s (f p)) = G.global (fun q => s (f q)) p := by
  obtain ⟨U, ⟨x⟩⟩ := T.inhabited (f p)
  obtain ⟨D, y, u, hu, rfl⟩ := (f.overS U).exists_good x
  rw [G.global_eq_germ s (u p y), gMap_germ_good _ _ hu, ← G.global_eq_germ]
theorem gMap_map (g : ∀ q, A q → B q) (a : G A (f p)) :
    f.gMap (G.map g a) = G.map (fun q => g (f q)) (f.gMap a) := by
  induction a using G.inductionOn
  rw [G.map_germ, gMap_germ, gMap_germ, G.map_map]
theorem gMap_map₂ (g : ∀ q, A q → B q → C q) (a : G A (f p)) (b : G B (f p)) :
    f.gMap (G.map₂ g a b) = G.map₂ (fun q => g (f q)) (f.gMap a) (f.gMap b) := by
  induction a, b using G.inductionOn₂ with | _ U s t x =>
  obtain ⟨_, _, u, hu, rfl⟩ := (f.overS U).exists_good x
  simp [f.gMap_germ_good _ hu]
theorem gMap_pred {P : ∀ q, A q → Prop} {a : G A (f p)} (h : G.Pred P a) :
    G.Pred (fun q => P (f q)) (f.gMap a) := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨f.gMap y, f.gMap_map ..⟩
@[simp] theorem extract_gMap (a : G A (f p)) : (f.gMap a).extract = a.extract := by
  induction a using G.inductionOn
  simp [gMap_germ]
theorem dup_gMap (a : G A (f p)) :
    (f.gMap a).dup = G.map (fun _ => f.gMap) (f.gMap a.dup) := by
  induction a using G.inductionOn with | _ U s x =>
  obtain ⟨_, _, u, hu, rfl⟩ := (f.overS U).exists_good x
  simp [f.gMap_germ_good _ hu]
theorem coact_pull (a : Sheets A) (p : S.pt) (x : A (f p)) :
    (f.pullSheets a).coact p x = f.gMap (a.coact (f p) x) := by
  obtain ⟨U, v, s, e, hs, rfl⟩ := a.coact_repr (f p) x
  rw [e]
  obtain ⟨_, _, u, hu, rfl⟩ := (f.overS U).exists_good v
  rw [f.gMap_germ_good _ hu]
  exact (f.pullSheets a).coact_good (f.pull_good hu hs) _
theorem sheets_gMap :
    (f.pullSheets (G.sheets A)).Map (G.sheets _) (fun _ => f.gMap) :=
  (Sheets.map_iff_coact ..).2 (by simp [f.coact_pull, f.dup_gMap])
theorem id_gMap (q : T.pt) (a : G A q) : (id T).gMap (p := q) a = a := by
  induction a using G.inductionOn with | _ U s x =>
  exact (id T).gMap_germ_good s (T.chart_good_id U) x
theorem comp_gMap (g : Geom R S) (p : R.pt) (a : G A (f (g p))) :
    (f.comp g).gMap (p := p) a = g.gMap (f.gMap a) := by
  induction a using G.inductionOn with | _ U s x =>
  rw [f.gMap_germ, g.gMap_map]
  exact congrArg (G.map (fun q => s (f (g q)))) (g.coact_pull (f.overS U) p x)
theorem gMap_one [∀ q, One (A q)] : f.gMap (p := p) (A := A) 1 = 1 :=
  f.gMap_global (fun _ => 1)
theorem gMap_mul [∀ q, Mul (A q)] (a b : G A (f p)) :
    f.gMap (a*b) = f.gMap a * f.gMap b :=
  f.gMap_map₂ (fun _ => (· * ·)) a b
theorem gMap_inv [∀ q, Inv (A q)] (a : G A (f p)) : f.gMap a⁻¹ = (f.gMap a)⁻¹ :=
  f.gMap_map (fun _ => Inv.inv) a
@[simp] theorem gMap_smul [∀ q, SMul (A q) (B q)] (a : G A (f p)) (b : G B (f p)) :
    f.gMap (a • b) = f.gMap a • f.gMap b :=
  f.gMap_map₂ (fun _ => (· • ·)) a b
variable {X : S.pt → Type*} {Y : S.pt → Type*}
def gOver (m : ∀ p, A (f p) → X p) (a : G A (f p)) : G X p :=
  G.map m (f.gMap a)
variable (m : ∀ p, A (f p) → X p)
theorem gOver_germ (s : T.Fam A U) (x : T.ptOver U (f p)) :
    f.gOver m (G.germ s x) =
    G.map (fun q y => m q (s (f q) y)) ((f.overS U).coact p x) := by
  rw [gOver, gMap_germ, G.map_map]
@[simp] theorem gOver_global (s : ∀ q, A q) :
    f.gOver m (G.global s (f p)) = G.global (fun q => m q (s (f q))) p := by
  simp [gOver]
theorem map_gOver (n : ∀ q, X q → Y q) (a : G A (f p)) :
    G.map n (f.gOver m a) = f.gOver (fun q x => n q (m q x)) a :=
  G.map_map ..
theorem gOver_map (k : ∀ q, B q → A q) (a : G B (f p)) :
    f.gOver m (G.map k a) = f.gOver (fun q x => m q (k (f q) x)) a := by
  simp [gOver, gMap_map, G.map_map]
@[simp] theorem extract_gOver (a : G A (f p)) : (f.gOver m a).extract = m p a.extract := by
  simp [gOver]
theorem dup_gOver (a : G A (f p)) :
    (f.gOver m a).dup = f.gOver (fun _ => f.gOver m) a.dup := by
  rw [gOver, G.dup_map, dup_gMap, G.map_map]; rfl
theorem sheets_gOver :
    (f.pullSheets (G.sheets A)).Map (G.sheets X) (fun _ => f.gOver m) :=
  (G.sheets_map m).comp f.sheets_gMap
theorem map_pull_iff_coact (a : Sheets A) (b : Sheets X) :
    (f.pullSheets a).Map b m ↔
    ∀ p x, b.coact p (m p x) = f.gOver m (a.coact (f p) x) := by
  rw [Sheets.map_iff_coact]
  simp [coact_pull, gOver]
theorem gOver_gOver {Z : R.pt → Type*} (g : Geom R S)
    (n : ∀ q, X (g q) → Z q) (p : R.pt) (a : G A (f (g p))) :
    g.gOver n (f.gOver m a) =
    (f.comp g).gOver (fun q x => n q (m (g q) x)) (p := p) a := by
  unfold gOver
  erw [gMap_map, G.map_map]
  exact congrArg _ (f.comp_gMap g p a).symm
theorem id_gOver (k : ∀ q, A q → B q) (p : T.pt) (a : G A p) :
    (id T).gOver (p := p) (A := A) k a = G.map k a :=
  congrArg _ (id_gMap p a)
theorem gOver_map₂ {Z : S.pt → Type*}
    (u : ∀ p, B (f p) → Y p) (v : ∀ p, C (f p) → Z p)
    (h : ∀ q, A q → B q → C q) (k : ∀ p, X p → Y p → Z p)
    (e : ∀ p x y, v p (h (f p) x y) = k p (m p x) (u p y))
    (a : G A (f p)) (b : G B (f p)) :
    f.gOver v (G.map₂ h a b) = G.map₂ k (f.gOver m a) (f.gOver u b) := by
  simp only [gOver, gMap_map₂, G.map_map₂, G.map₂_map_left, G.map₂_map_right, e]
@[simp] theorem gMap_zero [∀ q, Zero (A q)] : f.gMap (p := p) (A := A) 0 = 0 :=
  f.gMap_global (fun _ => 0)
@[simp] theorem gMap_add [∀ q, Add (A q)] (a b : G A (f p)) :
    f.gMap (a + b) = f.gMap a + f.gMap b :=
  f.gMap_map₂ (fun _ => (· + ·)) a b
@[simp] theorem gMap_neg [∀ q, Neg (A q)] (a : G A (f p)) : f.gMap (-a) = -(f.gMap a) :=
  f.gMap_map (fun _ => Neg.neg) a
def gOverAddHom [∀ q, AddZeroClass (A q)] [∀ p, AddZeroClass (X p)]
    (h : ∀ p, A (f p) →+ X p) : G A (f p) →+ G X p where
  toFun := f.gOver (fun p => h p)
  map_zero' := by rw [← G.global_zero, gOver_global]; simp [G.global_zero]
  map_add' := f.gOver_map₂ (fun p => h p) (fun p => h p) (fun p => h p)
    (fun _ => (· + ·)) (fun _ => (· + ·)) (fun p x y => map_add (h p) x y)
theorem gOverAddHom_apply [∀ q, AddZeroClass (A q)] [∀ p, AddZeroClass (X p)]
    (h : ∀ p, A (f p) →+ X p) (a : G A (f p)) :
    f.gOverAddHom h a = f.gOver (fun p => h p) a := rfl
def gOverMulHom [∀ q, MulOneClass (A q)] [∀ p, MulOneClass (X p)]
    (h : ∀ p, A (f p) →* X p) : G A (f p) →* G X p where
  toFun := f.gOver (fun p => h p)
  map_one' := by rw [← G.global_one, gOver_global]; simp [G.global_one]
  map_mul' := f.gOver_map₂ (fun p => h p) (fun p => h p) (fun p => h p)
    (fun _ => (· * ·)) (fun _ => (· * ·)) (fun p x y => map_mul (h p) x y)
theorem gOverMulHom_apply [∀ q, MulOneClass (A q)] [∀ p, MulOneClass (X p)]
    (h : ∀ p, A (f p) →* X p) (a : G A (f p)) :
    f.gOverMulHom h a = f.gOver (fun p => h p) a := rfl
def gOverRingHom [∀ q, Semiring (A q)] [∀ p, Semiring (X p)]
    (h : ∀ p, A (f p) →+* X p) : G A (f p) →+* G X p where
  __ := f.gOverMulHom (fun p => (h p).toMonoidHom)
  __ := f.gOverAddHom (fun p => (h p).toAddMonoidHom)
theorem gOverRingHom_apply [∀ q, Semiring (A q)] [∀ p, Semiring (X p)]
    (h : ∀ p, A (f p) →+* X p) (a : G A (f p)) :
    f.gOverRingHom h a = f.gOver (fun p => h p) a := rfl
end Geom
@[simp] theorem Sheets.coact_const (S : Site) {X : Type*} (p : S.pt) (x : X) :
    (Sheets.const S X).coact p x = G.global (fun _ => x) p :=
  (Sheets.global_const S x).coact p
@[simp] theorem Site.coact_chart (S : Site) {U : S.Obj} (p : S.pt) (x : S.ptOver U p) :
    (S.chart U).coact p x = G.germ (fun _ y => y) x :=
  (S.chart U).coact_good (S.chart_good_id U) x
end OAI361461
end
section
section
noncomputable section
namespace OAI361461.Sheets
open CategoryTheory
variable {S : Site} {A : S.pt → Type*} {B : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B}
variable {P Q : ∀ p, A p → Prop}
def Open (a : Sheets A) (P : ∀ p, A p → Prop) : Prop :=
  ∀ ⦃U : S.Obj⦄ ⦃s : S.Fam A U⦄, a.Good s → ∀ ⦃p : S.pt⦄ (x : S.ptOver U p),
    P p (s p x) → ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U),
      S.map i p y = x ∧ ∀ q z, P q (s q (S.map i q z))
theorem Open.congr (hp : a.Open P) (e : ∀ p x, P p x ↔ Q p x) : a.Open Q :=
  show a.Open Q from (show P = Q from funext fun p => funext fun x => propext (e p x)) ▸ hp
def induceOpen (a : Sheets A) (i : ∀ p, B p → A p)
    (hi : ∀ p, Function.Injective (i p))
    (ho : a.Open (fun p y => ∃ x, i p x = y)) : Sheets B where
  Good s := a.Good (fun p x => i p (s p x))
  res f _ hs := a.res f hs
  locality h := a.locality h
  exists_good := by
    intro p x
    obtain ⟨U, u, s, hs, e⟩ := a.exists_good (i p x)
    obtain ⟨V, v, j, rfl, h⟩ := ho hs u ⟨x, e.symm⟩
    obtain ⟨t, ht⟩ := Classical.axiom_of_choice (fun q => Classical.axiom_of_choice (h q))
    refine ⟨V, v, t, ?_, hi p ((ht ..).trans e)⟩
    exact (hs.res j).congr (fun q y => (ht q y).symm)
  local_eq hs ht p x h := by
    obtain ⟨V, v, j, e, f⟩ := a.local_eq hs ht x (congrArg (i p) h)
    exact ⟨V, v, j, e, fun q y => hi q (f q y)⟩
def Open.sub (hp : a.Open P) : Sheets (fun p => Subtype (P p)) :=
  a.induceOpen (fun _ => Subtype.val) (fun _ => Subtype.val_injective)
    (hp.congr (by simp))
theorem Open.map_val (hp : a.Open P) : hp.sub.Map a (fun _ => Subtype.val) :=
  fun _ _ h => h
end OAI361461.Sheets
end
end
end
section
section
namespace OAI361461.Sheets
open CategoryTheory
variable {S : Site}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {A' : S.pt → Type*} {B' : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {a' : Sheets A'} {b' : Sheets B'}
variable {f : ∀ p, A p → B p}
theorem Map.local_lift (hf : a.Map b f)
    {U : S.Obj} {s : S.Fam B U} (hs : b.Good s)
    {p : S.pt} {x : S.ptOver U p} {v : A p} (h : f p v = s p x) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ t : S.Fam A V, a.Good t ∧ t p y = v ∧
        ∀ q z, f q (t q z) = s q (S.map i q z) := by
  obtain ⟨V, y, i, rfl, t, ht, rfl⟩ := a.exists_good_over x v
  obtain ⟨W, z, j, rfl, e⟩ := b.local_eq (hf ht) (hs.res i) y h
  exact ⟨W, z, (j ≫ i), S.map_comp .., _, ht.res j, rfl, by simpa using e⟩
theorem Map.local_surj (hf : a.Map b f) (hsurj : ∀ p, Function.Surjective (f p))
    {U : S.Obj} {s : S.Fam B U} (hs : b.Good s) {p : S.pt} (x : S.ptOver U p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ t : S.Fam A V, a.Good t ∧
        ∀ q z, f q (t q z) = s q (S.map i q z) := by
  obtain ⟨v, hv⟩ := hsurj p (s p x)
  obtain ⟨V, y, i, rfl, t, ht, -, e⟩ := hf.local_lift hs hv
  exact ⟨V, y, i, rfl, t, ht, e⟩
theorem Map.of_surjective (hf : a.Map b f) (hsurj : ∀ p, Function.Surjective (f p))
    {g : ∀ p, B p → C p} (h : a.Map c (fun p x => g p (f p x))) :
    b.Map c g := by
  intro U s hs
  refine c.locality fun p x => ?_
  obtain ⟨V, y, i, rfl, t, ht, e⟩ := hf.local_surj hsurj hs x
  exact ⟨V, y, i, rfl, (h ht).congr (fun q z => congrArg (g q) (e q z))⟩
theorem Map₂.of_surjective (hf : a.Map b f) (hsurj : ∀ p, Function.Surjective (f p))
    {f' : ∀ p, A' p → B' p} (hf' : a'.Map b' f') (hsurj' : ∀ p, Function.Surjective (f' p))
    {g : ∀ p, B p → B' p → C p}
    (h : a.Map₂ a' c (fun p x y => g p (f p x) (f' p y))) :
    b.Map₂ b' c g := by
  intro U s s' hs hs'
  refine c.locality fun p x => ?_
  obtain ⟨V, y, i, rfl, t, ht, e⟩ := hf.local_surj hsurj hs x
  obtain ⟨W, z, j, rfl, t', ht', e'⟩ := hf'.local_surj hsurj' (hs'.res i) y
  exact ⟨W, z, (j ≫ i), S.map_comp .., (h (ht.res j) ht').congr (fun q z => by
    simp only [e, e', S.map_comp])⟩
theorem Map.additive_of_surjective [∀ p, AddCommGroup (A p)] [∀ p, AddCommGroup (B p)]
    [ha : a.Additive] (f : ∀ p, A p →+ B p) (hf : a.Map b (fun p => f p))
    (hsurj : ∀ p, Function.Surjective (f p)) : b.Additive where
  zero U := (hf (ha.zero U)).congr fun _ _ => map_zero _
  add := Map₂.of_surjective hf hsurj hf hsurj
    (fun _ _ _ hs ht => (hf (ha.add hs ht)).congr fun _ _ => map_add _ _ _)
  neg := Map.of_surjective hf hsurj
    (fun _ _ hs => (hf (ha.neg hs)).congr fun _ _ => map_neg _ _)
def KernelPairOpen (a : Sheets A) (f : ∀ p, A p → B p) : Prop :=
  ∀ ⦃U : S.Obj⦄ ⦃s t : S.Fam A U⦄, a.Good s → a.Good t →
    ∀ ⦃p : S.pt⦄ (x : S.ptOver U p), f p (s p x) = f p (t p x) →
      ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
        ∀ q z, f q (s q (S.map i q z)) = f q (t q (S.map i q z))
theorem Map.kernelPairOpen (hf : a.Map b f) : a.KernelPairOpen f :=
  fun _ _ _ hs ht _ x h => b.local_eq (hf hs) (hf ht) x h
def quotientBasis (a : Sheets A) (f : ∀ p, A p → B p)
    (hf : a.KernelPairOpen f) (hsurj : ∀ p, Function.Surjective (f p)) :
    Basis B where
  Basic {U} s := ∃ t : S.Fam A U, a.Good t ∧ s = fun p x => f p (t p x)
  res := by
    rintro _ _ i _ ⟨_, ht, rfl⟩
    exact ⟨_, ht.res i, rfl⟩
  exists_basic {p} v := by
    obtain ⟨w, rfl⟩ := hsurj p v
    obtain ⟨U, x, t, ht, rfl⟩ := a.exists_good w
    exact ⟨U, x, _, ⟨_, ht, rfl⟩, rfl⟩
  local_eq := by rintro _ _ _ ⟨_, hs, rfl⟩ ⟨_, ht, rfl⟩; exact fun x => hf hs ht x
def quotient (a : Sheets A) (f : ∀ p, A p → B p)
    (hf : a.KernelPairOpen f) (hsurj : ∀ p, Function.Surjective (f p)) : Sheets B :=
  (a.quotientBasis f hf hsurj).generate
theorem map_quotient (hf : a.KernelPairOpen f) (hsurj : ∀ p, Function.Surjective (f p)) :
    a.Map (a.quotient f hf hsurj) f :=
  fun _ _ hs => (a.quotientBasis f hf hsurj).good ⟨_, hs, rfl⟩
theorem quotient_eq_of_map (hf : a.KernelPairOpen f)
    (hsurj : ∀ p, Function.Surjective (f p)) (h : a.Map b f) :
    a.quotient f hf hsurj = b :=
  eq_of_le (Map.of_surjective (map_quotient hf hsurj) hsurj h)
end OAI361461.Sheets
end
end
section
section
noncomputable section
namespace OAI361461
open CategoryTheory Topology
variable {S : Site} {p q r : S.pt}
namespace Site
namespace FPath
local instance (a b : ℕ) : TopologicalSpace (Fin a ≃ Fin b) := ⊥
local instance (a b : ℕ) : DiscreteTopology (Fin a ≃ Fin b) := ⟨rfl⟩
abbrev Space (p q : S.pt) := ∀ t : FTest S, t.obj p ≃ t.obj q
structure Condition (S : Site) where
  a : FTest S
  b : FTest S
  f : a.sheets.Hom b.sheets
namespace Condition
def Holds (c : Condition S) (g : Space p q) : Prop :=
  ∀ i, g c.b (c.f p i) = c.f q (g c.a i)
theorem Holds.trans {c : Condition S} {g : Space p q} {h : Space q r}
    (hg : c.Holds g) (hh : c.Holds h) :
    c.Holds (fun t => (g t).trans (h t)) := by
  intro i; unfold Holds at hg hh; simp only [Equiv.trans_apply, hg, hh]
theorem Holds.symm {c : Condition S} {g : Space p q} (hg : c.Holds g) :
    c.Holds (fun t => (g t).symm) := by
  intro i; dsimp; rw [Equiv.symm_apply_eq, hg, Equiv.apply_symm_apply]
theorem holds (c : Condition S) (g : S.FPath p q) : c.Holds g.test :=
  g.natural c.f
theorem closed (c : Condition S) : IsClosed {g : Space p q | c.Holds g} :=
  have h : Continuous (fun g : Space p q => (g c.a, g c.b)) :=
    (continuous_apply _).prodMk (continuous_apply _)
  (isClosed_discrete {z : (c.a.obj p ≃ c.a.obj q) × (c.b.obj p ≃ c.b.obj q) |
    ∀ i, z.2 (c.f p i) = c.f q (z.1 i)}).preimage h
end Condition
theorem mem_range_test (g : Space p q) : g ∈ Set.range test ↔ ∀ c : Condition S, c.Holds g := by
  constructor
  · rintro ⟨h, rfl⟩ c; exact c.holds h
  · intro h
    exact ⟨⟨g, fun {t u} f => h ⟨t, u, f⟩⟩, rfl⟩
instance : TopologicalSpace (S.FPath p q) :=
  .induced test inferInstance
theorem closedEmbedding_test : IsClosedEmbedding (test : S.FPath p q → _) :=
  ⟨⟨⟨rfl⟩, fun _ _ e => test_ext (congr_fun e)⟩, by
    rw [show Set.range test = {g : Space p q | ∀ c : Condition S, c.Holds g} from
      Set.ext mem_range_test, Set.ofPred_forall]; exact isClosed_iInter Condition.closed⟩
instance : CompactSpace (S.FPath p q) := closedEmbedding_test.compactSpace
instance : T2Space (S.FPath p q) := closedEmbedding_test.isEmbedding.t2Space
theorem locallyConstant_test (t : FTest S) : IsLocallyConstant (fun g : S.FPath p q => g.test t) :=
  (IsLocallyConstant.iff_continuous _).mpr ((continuous_apply _).comp closedEmbedding_test.continuous)
theorem continuous_of_test {X : Type*} [TopologicalSpace X] {f : X → S.FPath p q}
    (h : ∀ t, IsLocallyConstant fun x => (f x).test t) : Continuous f :=
  closedEmbedding_test.isInducing.continuous_iff.mpr
    (continuous_pi fun t => (h t).continuous)
theorem locallyConstant_tr {A : S.pt → Type*} {a : Sheets A} (ha : a.Lisse) :
    IsLocallyConstant (fun g : S.FPath p q => g.tr ha) :=
  (locallyConstant_test ha.model.test).comp fun e =>
    (ha.model.equiv p).trans (e.trans (ha.model.equiv q).symm)
theorem continuous_symm : Continuous (FPath.symm : S.FPath p q → _) :=
  continuous_of_test fun t => (locallyConstant_test t).comp Equiv.symm
theorem continuous_trans :
    Continuous (fun z : S.FPath p q × S.FPath q r => z.1.trans z.2) :=
  continuous_of_test fun t =>
    (((locallyConstant_test t).comp_continuous continuous_fst).prodMk
      ((locallyConstant_test t).comp_continuous continuous_snd)).comp fun z => z.1.trans z.2
instance : IsTopologicalGroup (S.FPath p p) where
  continuous_inv := continuous_symm
  continuous_mul := continuous_trans.comp continuous_swap
theorem _root_.OAI361461.Geom.continuous_sendPath {T : Site} (f : Geom S T) :
    Continuous (f.sendPath : S.FPath p q → _) :=
  continuous_of_test fun t => locallyConstant_tr (t.lisse.pull f)
theorem finite_control {U : Set (Space p q)} (ho : IsOpen U)
    (h : ∀ g : S.FPath p q, g.test ∈ U) :
    ∃ s : Finset (Condition S), ∀ g : Space p q, (∀ c ∈ s, c.Holds g) → g ∈ U := by
  obtain ⟨s, hs⟩ := ho.isClosed_compl.isCompact.elim_finite_subfamily_closed
    _ Condition.closed (by
      rw [← Set.disjoint_iff_inter_eq_empty, Set.disjoint_left]
      intro g hg hc
      obtain ⟨k, rfl⟩ := (mem_range_test _).mpr (Set.mem_iInter.mp hc)
      exact hg (h k))
  exact ⟨s, fun g hg => by
    by_contra hn
    exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hs) hn (Set.mem_iInter₂.mpr hg)⟩
theorem finite_control_test (p q : S.pt) (ts : Finset (FTest S)) :
    ∃ s : Finset (Condition S), ∀ g : Space p q, (∀ c ∈ s, c.Holds g) →
      ∃ k : S.FPath p q, ∀ t ∈ ts, g t = k.test t := by
  refine finite_control (U := {g | ∃ k : S.FPath p q, ∀ t ∈ ts, g t = k.test t})
    ?_ (fun k => ⟨k, fun _ _ => rfl⟩)
  rw [Set.ofPred_exists]
  refine isOpen_iUnion fun k => ?_
  simp only [Set.ofPred_forall]
  exact isOpen_biInter_finset fun _ _ =>
    (isOpen_discrete {_}).preimage (continuous_apply _)
open Sheets
theorem nonempty_space (h : S.Preconnected) (p q : S.pt) : Nonempty (Space p q) := by
  refine Classical.nonempty_pi.mpr fun t => ?_
  let P r := Nonempty (t.obj p ≃ t.obj r)
  have : S.Clopen P := fun r => by
    obtain ⟨U, x, e, -⟩ := t.isLocal.frame r
    exact ⟨U, x, fun _ y => ⟨Nonempty.map (·.trans (e _ y)), Nonempty.map (·.trans (e _ y).symm)⟩⟩
  exact (h this p q).mp ⟨.refl _⟩
theorem partial_frames (h : S.Preconnected) (p : S.pt)
    (s : Finset (Condition S)) (ts : Finset (FTest S)) :
    ∃ (U : S.Obj) (_ : S.ptOver U p) (g : ∀ q, S.ptOver U q → Space p q),
      (∀ q y, ∀ c ∈ s, c.Holds (g q y)) ∧
      (∀ t ∈ ts, ∀ i, t.sheets.Good (fun q y => g q y t i)) := by
  classical
  let js := (s.image Condition.a ∪ s.image Condition.b) ∪ ts
  obtain ⟨U, x, e, he⟩ := family_frame (fun t : js => t.val.isLocal) p
  let g (q) (y : S.ptOver U q) : Space p q :=
    fun t => if ht : t ∈ js then e ⟨t, ht⟩ q y else (nonempty_space h p q).some t
  have hg (t : FTest S) (ht : t ∈ js) i :
      t.sheets.Good (fun q y => g q y t i) := by
    simpa only [g, dif_pos ht] using (e ⟨t, ht⟩).good i
  have : Near x (fun q y => ∀ c : s, c.val.Holds (g q y)) := by
    apply Near.all
    rintro ⟨c, hc⟩
    have ha : c.a ∈ js := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc))
    have hb : c.b ∈ js := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc))
    show Near x (fun q y => ∀ _, _)
    apply Near.all
    intro i
    exact (hg _ hb _).near_eq (c.f.map (hg _ ha i)) (by simp [g, ha, hb, he])
  obtain ⟨V, y, f, -, h'⟩ := this
  exact ⟨V, y, fun q z => g q (S.map f q z), fun q z c hc => h' q z ⟨c, hc⟩,
    fun _ ht i => (hg _ (Finset.mem_union_right _ ht) i).res f⟩
theorem nonempty (h : S.Preconnected) (p q : S.pt) : Nonempty (S.FPath p q) := by
  obtain ⟨s, hs⟩ := finite_control_test p q ∅
  let P r := ∃ g : Space p r, ∀ c ∈ s, c.Holds g
  have : S.Clopen P := fun r => by
    obtain ⟨U, x, g, hg, -⟩ := partial_frames h r s ∅
    exact ⟨U, x, fun u y =>
      ⟨fun ⟨_, hk⟩ => ⟨_, fun c hc => (hk c hc).trans (hg u y c hc)⟩,
       fun ⟨_, hk⟩ => ⟨_, fun c hc => (hk c hc).trans (hg u y c hc).symm⟩⟩⟩
  obtain ⟨g, hg⟩ := (h this p q).mp ⟨fun _ => .refl _, fun _ _ _ => rfl⟩
  exact (hs g hg).nonempty
theorem frames (h : S.Preconnected) (p : S.pt) (ts : Finset (FTest S)) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (k : ∀ q, S.ptOver U q → S.FPath p q),
      k p x = .refl p ∧
      ∀ t ∈ ts, ∀ i, t.sheets.Good (fun q y => (k q y).test t i) := by
  obtain ⟨s, hs⟩ := finite_control_test p p ts
  obtain ⟨U, x, g, hc, hg⟩ := partial_frames h p s ts
  have (q) (y : S.ptOver U q) : ∃ k : S.FPath p q, ∀ t ∈ ts, k.test t = g q y t := by
    obtain ⟨l⟩ := nonempty h p q
    obtain ⟨k, hk⟩ := hs _ fun c hcs => (hc q y c hcs).trans (c.holds l.symm)
    exact ⟨k.trans l, fun t ht => by
      simp [FPath.trans, ← hk t ht, FPath.symm, Equiv.trans_assoc]⟩
  choose k hk using this
  exact ⟨U, x, fun q y => (k p x).symm.trans (k q y), symm_trans _,
    fun t ht i => (hg t ht ((k p x).symm.test t i)).congr
      (fun q y => by simp [FPath.trans, hk q y t ht])⟩
structure Web (p : S.pt) where
  U : S.Obj
  x : S.ptOver U p
  path (q : S.pt) (y : S.ptOver U q) : S.FPath p q
  here : path p x = .refl p
variable {A : S.pt → Type*} {B : S.pt → Type*} {a : Sheets A} {b : Sheets B}
def Web.Frames (w : Web p) (ha : a.Lisse) :=
  ∀ i, a.Good (fun q y => (w.path q y).tr ha i)
theorem Web.frames_of_test (w : Web p) (ha : a.Lisse)
    (hw : ∀ j, ha.model.test.sheets.Good (fun q y => (w.path q y).test ha.model.test j)) :
    w.Frames ha :=
  fun i => ha.model.from_map (hw (ha.model.equiv p i))
theorem frame (h : S.Preconnected) (p : S.pt) (ha : a.Lisse) : ∃ w : Web p, w.Frames ha := by
  obtain ⟨U, x, k, e, hk⟩ := frames h p {ha.model.test}
  exact ⟨⟨U, x, k, e⟩, Web.frames_of_test _ _ (hk _ (by simp))⟩
theorem frame_pair (h : S.Preconnected) (p : S.pt) (ha : a.Lisse) (hb : b.Lisse) :
    ∃ w : Web p, w.Frames ha ∧ w.Frames hb := by
  classical
  obtain ⟨U, x, k, e, hk⟩ := frames h p {ha.model.test, hb.model.test}
  exact ⟨⟨U, x, k, e⟩, Web.frames_of_test _ _ (hk _ (by simp)),
    Web.frames_of_test _ _ (hk _ (by simp))⟩
theorem Web.Frames.local_move {w : Web p} {ha : a.Lisse} (hw : w.Frames ha)
    {U : S.Obj} {s : S.Fam A U} (hs : a.Good s) (y : S.ptOver U p) :
    ∃ (V : S.Obj) (z : S.ptOver V p) (f : V ⟶ w.U) (g : V ⟶ U),
      S.map g p z = y ∧ S.map f p z = w.x ∧
      ∀ q t, (w.path q (S.map f q t)).tr ha (s p y) = s q (S.map g q t) := by
  obtain ⟨V, z, f, g, hz, hz'⟩ := S.refine_pair w.x y
  obtain ⟨W, v, i, rfl, hi⟩ := a.local_eq ((hw (s p y)).res f) (hs.res g) z
    (by simp [hz, hz', w.here])
  exact ⟨W, v, (i ≫ f), (i ≫ g), by simpa, by simpa, by simpa⟩
theorem map_of_tr (h : S.Preconnected) (ha : a.Lisse) (hb : b.Lisse)
    {f : ∀ p, A p → B p}
    (hf : ∀ p q (k : S.FPath p q) i, k.tr hb (f p i) = f q (k.tr ha i)) :
    a.Map b f :=
  fun _ s hs => b.locality fun p y => by
    obtain ⟨w, wa, wb⟩ := frame_pair h p ha hb
    obtain ⟨V, z, g, l, hz, -, e⟩ := wa.local_move hs y
    exact ⟨V, z, l, hz, ((wb (f p (s p y))).res g).congr fun q t => by rw [hf, e]⟩
theorem exists_map (h : S.Preconnected) (ha : a.Lisse) (hb : b.Lisse)
    (f : A p → B p) (hf : ∀ k : S.FPath p p, ∀ i, k.tr hb (f i) = f (k.tr ha i)) :
    ∃ g : ∀ p, A p → B p, a.Map b g ∧ g p = f := by
  let k := fun q => (nonempty h p q).some
  let g q v := (k q).tr hb (f (((k q).tr ha).symm v))
  have e (q) (l : S.FPath p q) (i) : g q (l.tr ha i) = l.tr hb (f i) := by
    apply ((k q).tr hb).symm.injective
    simpa [g] using (hf (l.trans (k q).symm) i).symm
  refine ⟨g, map_of_tr h ha hb fun q r l v => ?_,
    funext fun i => by simpa using e p (.refl _) i⟩
  obtain ⟨i, rfl⟩ := ((k q).tr ha).surjective v
  rw [e]
  simpa using (e r ((k q).trans l) i).symm
theorem map_unique (h : S.Preconnected) (ha : a.Lisse) (hb : b.Lisse)
    {f g : ∀ p, A p → B p} (hf : a.Map b f) (hg : a.Map b g) (hfg : f p = g p) :
    f = g := by
  funext q v
  obtain ⟨k⟩ := nonempty h p q
  obtain ⟨i, rfl⟩ := (k.tr ha).surjective v
  rw [← k.tr_map ha hb hf, hfg, k.tr_map ha hb hg]
theorem global_of_tr (h : S.Preconnected) (ha : a.Lisse)
    {s : ∀ p, A p} (hs : ∀ p q (k : S.FPath p q), k.tr ha (s p) = s q) :
    a.Global s :=
  (map_of_tr h (lisse_const S Unit) ha (f := fun p _ => s p)
    (fun p q k _ => hs p q k)).global (global_const S ())
theorem global_of_fixed (h : S.Preconnected) (ha : a.Lisse)
    (v : A p) (hv : ∀ k : S.FPath p p, k.tr ha v = v) :
    ∃ s, a.Global s ∧ s p = v := by
  obtain ⟨_, hm, he⟩ := exists_map (p := p) h (lisse_const S Unit) ha (fun _ => v) (fun k _ => hv k)
  exact ⟨_, hm.global (global_const S ()), congr_fun he ()⟩
def action (ha : a.Lisse) (p : S.pt) : S.FPath p p →* Equiv.Perm (A p) where
  toFun k := k.tr ha
  map_one' := tr_refl p ha
  map_mul' k l := tr_trans l k ha
theorem locallyConstant_action (ha : a.Lisse) (p : S.pt) : IsLocallyConstant (action ha p) :=
  locallyConstant_tr ha
theorem nhds_basis {U : Set (S.FPath p q)} (k : S.FPath p q) (hU : U ∈ 𝓝 k) :
    ∃ (t : FTest S) (v : t.obj p), ∀ l : S.FPath p q,
      l.tr t.lisse v = k.tr t.lisse v → l ∈ U := by
  obtain ⟨V, hv, ho, hk⟩ := mem_nhds_iff.mp hU
  obtain ⟨W, hw, rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨I, u, hu, hw⟩ := isOpen_pi_iff.mp hw k.test hk
  let J := Σ t : I, t.val.obj p
  let d := fun j : J => j.1.val
  let c := pi fun j => (d j).sheets
  have hc : c.Lisse := Lisse.pi fun j => (d j).lisse
  let v := fun j : J => j.2
  refine ⟨hc.model.test, hc.model.equiv p v, fun l hl => hv (hw fun t ht => ?_)⟩
  rw [tr_map l hc _ hc.model.to_map, tr_map k hc _ hc.model.to_map] at hl
  have e := (hc.model.equiv q).injective hl
  suffices l.test t = k.test t from this.symm ▸ (hu t ht).2
  rw [tr_pi l (fun j => (d j).lisse), tr_pi k (fun j => (d j).lisse)] at e
  ext i : 1
  simpa [d, v, tr_test] using congr_fun e ⟨⟨t, ht⟩, i⟩
theorem near_of_tr (h : S.Preconnected) (ha : a.Lisse)
    {P : ∀ p, A p → Prop}
    (hP : ∀ p q (k : S.FPath p q) i, P p i → P q (k.tr ha i))
    {U : S.Obj} {s : S.Fam A U} (hs : a.Good s) (y : S.ptOver U p) (hy : P p (s p y)) :
    Near y (fun q z => P q (s q z)) := by
  obtain ⟨w, hw⟩ := frame h p ha
  obtain ⟨V, v, f, g, ev, -, hh⟩ := hw.local_move hs y
  exact ⟨V, v, g, ev,
    fun q z => by dsimp; exact (hh q z) ▸ hP p q (w.path q _) _ hy⟩
theorem exists_lisse_sub (h : S.Preconnected) (ha : a.Lisse)
    {P : ∀ p, A p → Prop}
    (hP : ∀ p q (k : S.FPath p q) i, P p i → P q (k.tr ha i)) :
    ∃ b : Sheets (fun p => Subtype (P p)), b.Lisse ∧ b.Map a (fun _ => Subtype.val) := by
  have ho : a.Open P := fun _ _ hs _ => near_of_tr h ha hP hs
  have iff (p q) (k : S.FPath p q) (i) : P p i ↔ P q (k.tr ha i) :=
    ⟨hP p q k i, fun hi => by simpa using hP q p k.symm _ hi⟩
  have := ha.finite
  refine ⟨ho.sub, ⟨fun p => ?_, fun _ => inferInstance⟩, ho.map_val⟩
  obtain ⟨w, hw⟩ := frame h p ha
  exact ⟨w.U, w.x, fun q y => ((w.path q y).tr ha).subtypeEquiv (iff p q _),
    fun i => hw i.val⟩
theorem exists_lisse_quotient (h : S.Preconnected) (ha : a.Lisse)
    (f : ∀ p, A p → B p) (hf : ∀ p, Function.Surjective (f p))
    (tr' : ∀ {p q}, S.FPath p q → B p ≃ B q)
    (he : ∀ p q (k : S.FPath p q) i, f q (k.tr ha i) = tr' k (f p i)) :
    ∃ b : Sheets B, ∃ hb : b.Lisse, a.Map b f ∧
      ∀ p q (k : S.FPath p q), k.tr hb = tr' k := by
  have hop : a.KernelPairOpen f := fun _ _ _ hs ht _ y hy =>
    near_of_tr h (ha.prod ha) (P := fun p z => f p z.1 = f p z.2) (by
      intro p q k i hi
      rw [tr_prod k ha ha]
      change f q (k.tr ha _) = f q (k.tr ha _)
      rw [he, he, hi]) (hs.pair ht) y hy
  let b := a.quotient f hop hf
  have hm : a.Map b f := map_quotient hop hf
  have := ha.finite
  have hb : b.Lisse := by
    refine ⟨fun p => ?_, fun q => Finite.of_surjective _ (hf q)⟩
    obtain ⟨w, hw⟩ := frame h p ha
    refine ⟨w.U, w.x, fun q y => tr' (w.path q y), fun i => ?_⟩
    obtain ⟨v, rfl⟩ := hf p i
    exact (hm (hw v)).congr fun q y => he ..
  exact ⟨b, hb, hm, fun p q k => by
    ext v
    obtain ⟨i, rfl⟩ := hf p v
    rw [tr_map k ha hb hm, he]⟩
theorem realize_tr (h : S.Preconnected) (p : S.pt) [Finite (B p)]
    (tr' : ∀ {q r}, S.FPath q r → B q ≃ B r)
    (hid : ∀ q, tr' (.refl q) = .refl _)
    (ht : ∀ q r s (k : S.FPath q r) (l : S.FPath r s),
      tr' (k.trans l) = (tr' k).trans (tr' l))
    (hc : IsLocallyConstant fun k : S.FPath p p => tr' k) :
    ∃ b : Sheets B, ∃ hb : b.Lisse, ∀ q r (k : S.FPath q r), k.tr hb = tr' k := by
  obtain ⟨t, v, hv⟩ := nhds_basis (.refl p) ((hc {Equiv.refl _}).mem_nhds (hid p))
  have key (q) (k l : S.FPath p q) (e : k.tr t.lisse v = l.tr t.lisse v) :
      tr' k = tr' l := by
    have e' : tr' (k.trans l.symm) = Equiv.refl _ := hv _ (by simp [e])
    calc tr' k
        _ = tr' ((k.trans l.symm).trans l) := by simp [trans_assoc]
        _ = tr' l := by rw [ht, e', Equiv.refl_trans]
  let P q (i : t.obj q) := ∃ k : S.FPath p q, k.tr t.lisse v = i
  obtain ⟨o, ho, hm⟩ := exists_lisse_sub h t.lisse (P := P) (by
    rintro q r l i ⟨k, rfl⟩
    exact ⟨k.trans l, by simp⟩)
  choose k hk using (fun q (i : Subtype (P q)) => show ∃ _, _ from i.property)
  let f q (z : Subtype (P q) × B p) := tr' (k q z.1) z.2
  have hf (q) : Function.Surjective (f q) := by
    obtain ⟨l⟩ := nonempty h p q
    let i : Subtype (P q) := ⟨_, l, rfl⟩
    exact fun b => ⟨(i, _), (tr' (k q i)).apply_symm_apply b⟩
  obtain ⟨b, hb, -, e⟩ := exists_lisse_quotient h (ho.prod (lisse_const S (B p))) f hf tr' (by
    intro q r l z
    rw [tr_prod l ho (lisse_const S (B p)), tr_const]
    have : tr' (k r (l.tr ho z.1)) = tr' ((k q z.1).trans l) :=
      key r _ _ (by rw [hk, tr_trans, Equiv.trans_apply, hk]; exact (l.tr_map ho _ hm _).symm)
    rw [ht] at this
    exact DFunLike.congr_fun this z.2)
  exact ⟨b, hb, e⟩
theorem realize (h : S.Preconnected) {I : Type*} [Finite I]
    (act : S.FPath p p →* Equiv.Perm I) (hc : IsLocallyConstant act) :
    ∃ b : Sheets (fun _ : S.pt => I), ∃ hb : b.Lisse, ∀ k : S.FPath p p, k.tr hb = act k := by
  let r q := (nonempty h p q).some
  let l q := (r p).symm.trans (r q)
  let close {q s} (k : S.FPath q s) := (l q).trans (k.trans (l s).symm)
  have ce (k : S.FPath p p) : close k = k := by simp [close, l]; exact trans_refl k
  obtain ⟨b, hb, e⟩ := realize_tr h p (B := fun _ => I) (fun k => act (close k))
    (fun q => by simp [close]; exact map_one act)
    (fun q r s k g => by
      have : close (k.trans g) = close g * close k := by
        simp only [mul_def, close, trans_assoc]
        rw [← trans_assoc (l r).symm, symm_trans, refl_trans]
      rw [this, map_mul]; rfl)
    (by simpa only [ce])
  exact ⟨b, hb, fun k => by rw [e, ce]⟩
theorem mem_closure_of_fixed (h : S.Preconnected) (H : Subgroup (S.FPath p p)) (k : S.FPath p p)
    (hk : ∀ (A : S.pt → Type) (a : Sheets A) (ha : a.Lisse) (v : A p),
      (∀ g ∈ H, g.tr ha v = v) → k.tr ha v = v) :
    k ∈ closure (H : Set (S.FPath p p)) := by
  refine mem_closure_iff_nhds.mpr fun U hU => ?_
  obtain ⟨t, v, hv⟩ := nhds_basis k hU
  let orbit (i : t.obj p) := ∃ l ∈ H, l.tr t.lisse v = i
  let act : S.FPath p p →* Equiv.Perm (t.obj p → Prop) :=
    { toFun := fun g => Equiv.arrowCongr (g.tr t.lisse) (.refl _)
      map_one' := by rw [one_def, tr_refl]; rfl
      map_mul' := by intros; rw [mul_def, tr_trans]; rfl }
  obtain ⟨b, hb, he⟩ := realize h act ((locallyConstant_tr t.lisse).comp
    fun e => Equiv.arrowCongr e (.refl _))
  have iff (g : S.FPath p p) :
      g.tr hb orbit = orbit ↔ ∀ i, orbit i ↔ orbit (g.tr t.lisse i) := by
    rw [he, funext_iff, ← (g.tr t.lisse).forall_congr_right]
    simp [act]
  have inv (g) (hg : g ∈ H) (i) (hi : orbit i) : orbit (tr g t.lisse i) := by
    obtain ⟨l, hl, rfl⟩ := hi
    exact ⟨g * l, H.mul_mem hg hl, by simp [mul_def]⟩
  have e := hk _ b hb orbit (fun g hg => (iff _).mpr fun i =>
    ⟨inv g hg i, fun hi => by simpa [inv_def] using inv _ (H.inv_mem hg) _ hi⟩)
  obtain ⟨g, hg, he⟩ := ((iff _).mp e v).mp ⟨1, H.one_mem, by simp [one_def]⟩
  exact ⟨g, hv g he, hg⟩
end FPath
end Site
end OAI361461
end
end
end
section
section
noncomputable section
open Filter Set Topology
namespace OAI361461.Curves
open Path.Homotopic.Quotient
section Path
open scoped unitInterval
variable {X Y : Type*} [TopologicalSpace Y]
private theorem small_subpath {x y : Y} (p : Path x y) (t : I) {s : Set Y} (hs : s ∈ 𝓝 (p t)) :
    ∀ᶠ z : I × I in 𝓝 (t,t), range (p.subpath z.1 z.2) ⊆ s := by
  have hc : Continuous (fun z : (I × I) × I => p.subpath z.1.1 z.1.2 z.2) :=
    p.subpath_continuous_family.comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have h : ∀ᶠ z : I × I in 𝓝 (t,t), ∀ u ∈ (univ : Set I), p.subpath z.1 z.2 u ∈ s :=
    isCompact_univ.eventually_forall_of_forall_eventually fun u _ =>
      (hc.tendsto ((t,t),u)).eventually (by simpa [Path.subpath_self] using hs)
  simpa only [mem_univ, forall_const, range_subset_iff] using h
theorem path_induction (P : ∀ x y : Y, πpath x y → Prop)
    (trans : ∀ x y z γ δ, P x y γ → P y z δ → P x z (γ.trans δ))
    (loc : ∀ x, ∃ s ∈ 𝓝 x, ∀ y z (p : Path y z), range p ⊆ s → P y z (.mk p)) :
    ∀ x y γ, P x y γ := by
  rintro x y ⟨p⟩
  let R (a b) := P _ _ (.mk (p.subpath a b))
  have tr (a b c) : R a b → R b c → R a c := by
    intro h h'
    have := trans _ _ _ _ _ h h'
    rwa [← mk_trans, eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩] at this
  have near (t) : ∀ᶠ z in 𝓝 t, R t z ∧ R z t := by
    obtain ⟨s,hs,h⟩ := loc (p t)
    have h₀ := small_subpath p t hs
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h₀,
      (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h₀] with z h₁ h₂
    exact ⟨h _ _ _ h₁,h _ _ _ h₂⟩
  have lc : IsLocallyConstant (R 0) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun t => (near t).mono fun z hz =>
      propext ⟨fun h => tr _ _ _ h hz.2, fun h => tr _ _ _ h hz.1⟩
  have h : R 0 1 := (lc.apply_eq_of_preconnectedSpace 0 1).mp (near 0).self_of_nhds.1
  simp only [R, Path.subpath_zero_one] at h
  have step : ∀ {a b} (hx : a = x) (hy : b = y),
      P a b (.mk (p.cast hx hy)) → P x y (.mk p) := by
    rintro _ _ rfl rfl; exact id
  exact step _ _ h
theorem path_induction_dense [LocallyPathConnectedSpace Y] {f : X → Y} (hf : DenseRange f)
    (P : ∀ x y : X, πpath (f x) (f y) → Prop)
    (trans : ∀ x y z γ δ, P x y γ → P y z δ → P x z (γ.trans δ))
    (loc : ∀ a, ∃ s ∈ 𝓝 a, ∀ x y (p : Path (f x) (f y)), range p ⊆ s → P x y (.mk p)) :
    ∀ x y γ, P x y γ := by
  let R (a b : Y) (γ : πpath a b) :=
    ∃ s ∈ 𝓝 a, ∃ t ∈ 𝓝 b, ∀ x y (p : Path (f x) a) (q : Path b (f y)),
      range p ⊆ s → range q ⊆ t → P x y ((mk p).trans (γ.trans (mk q)))
  have all : ∀ a b γ, R a b γ := by
    apply path_induction
    · rintro a b c γ δ ⟨s,hs,u,hu,hγ⟩ ⟨v,hv,t,ht,hδ⟩
      refine ⟨s,hs,t,ht,fun x z p q hp hq => ?_⟩
      obtain ⟨w,⟨hw,hwc⟩,hsub⟩ :=
        (LocallyPathConnectedSpace.path_connected_basis b).mem_iff.mp (inter_mem hu hv)
      obtain ⟨y,hy⟩ := hf.mem_nhds hw
      obtain ⟨r,hr⟩ := hwc.joinedIn _ (mem_of_mem_nhds hw) _ hy
      have h := trans _ y _ _ _
        (hγ _ _ _ r hp (range_subset_iff.mpr fun i => (hsub (hr i)).1))
        (hδ _ _ r.symm _ (range_subset_iff.mpr fun i => (hsub (hr (unitInterval.symm i))).2) hq)
      simp only [mk_symm, trans_assoc] at h
      rw [← trans_assoc (mk r)] at h
      simpa [trans_assoc γ δ] using h
    · intro x
      obtain ⟨s,hs,h⟩ := loc x
      refine ⟨interior s,interior_mem_nhds.mpr hs,fun a b r hr =>
        ⟨s,mem_interior_iff_mem_nhds.mp (hr r.source_mem_range),
          s,mem_interior_iff_mem_nhds.mp (hr r.target_mem_range),
          fun y z p q hp hq => ?_⟩⟩
      rw [← mk_trans, ← mk_trans]
      apply h
      rw [Path.trans_range, Path.trans_range]
      exact union_subset hp (union_subset (hr.trans interior_subset) hq)
  intro x y γ
  obtain ⟨s,hs,t,ht,h⟩ := all _ _ γ
  simpa using h x y (.refl _) (.refl _)
    (range_subset_iff.mpr fun _ => mem_of_mem_nhds hs)
    (range_subset_iff.mpr fun _ => mem_of_mem_nhds ht)
theorem path_class_eq {s : Set Y} (hs : IsSimplyConnected s)
    {x y : Y} {p q : Path x y} (hp : range p ⊆ s) (hq : range q ⊆ s) :
    mk p = mk q := by
  have := hs.simplyConnectedSpace
  lift x to s using hp p.source_mem_range
  lift y to s using hp p.target_mem_range
  let lift (r : Path (x : Y) (y : Y)) (hr : range r ⊆ s) : Path x y :=
    ⟨⟨fun t => ⟨r t,hr (mem_range_self _)⟩,r.continuous.subtype_mk _⟩,
      Subtype.ext r.source, Subtype.ext r.target⟩
  exact eq.mpr ((SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
    ⟨_,continuous_subtype_val⟩)
variable [LocallyPathConnectedSpace Y] [TopologicalSpace X]
theorem paths_surjective_locus (f : C(X,Y)) (hf : DenseRange f)
    (loc : ∀ a, ∃ s ∈ 𝓝 a, IsSimplyConnected s ∧ IsPathConnected (f ⁻¹' s)) :
    ∀ x y, Function.Surjective (fun γ : πpath x y => γ.map f) := by
  apply path_induction_dense hf (fun x y δ => ∃ γ : πpath x y, γ.map f = δ)
  · rintro x y z _ _ ⟨⟨p⟩,rfl⟩ ⟨⟨q⟩,rfl⟩
    exact ⟨mk (p.trans q),congrArg mk (p.map_trans q f.continuous)⟩
  · intro a
    obtain ⟨s,hs,hY,hX⟩ := loc a
    refine ⟨s,hs,fun x y p hp => ?_⟩
    obtain ⟨q,hq⟩ := hX.joinedIn x (hp p.source_mem_range) y (hp p.target_mem_range)
    refine ⟨mk q, ?_⟩
    rw [← mk_map]
    exact path_class_eq hY (range_subset_iff.mpr hq) hp
theorem connected_iff_paths (f : C(X,Y)) (hf : DenseRange f)
    (hp : ∀ x y, Function.Surjective (fun γ : πpath x y => γ.map f)) :
    ConnectedSpace X ↔ ConnectedSpace Y := by
  constructor
  · intro h
    rw [connectedSpace_iff_univ, ← hf.closure_range]
    exact (isConnected_range f.continuous).closure
  · intro h
    have := pathConnectedSpace_iff_connectedSpace.mpr h
    have : PathConnectedSpace X := by
      refine ⟨hf.nonempty,fun x y => ?_⟩
      obtain ⟨⟨p⟩,-⟩ := hp x y (.mk (PathConnectedSpace.somePath ..))
      exact ⟨p⟩
    infer_instance
end Path
end OAI361461.Curves
namespace OAI361461.Analytic
variable {X : Type*} [TopologicalSpace X] [Plots X]
section Disk
variable {k : Reg} {E : Type*} [NormedAddCommGroup E] [Plots E] {x : X}
theorem RegChart.exists_disk (e : RegChart k X E) (hx : x ∈ e.source)
    {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ d : RegChart k X E, x ∈ d.source ∧ d.source ⊆ e.source ∩ s ∧
      ⇑d = e ∧ ⇑d.symm = e.symm ∧ ∃ r > 0, d.target = Metric.ball (e x) r := by
  have ht := e.map_source hx
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (show e.target ∩ e.symm ⁻¹' s ∈ 𝓝 (e x) from
    inter_mem (e.open_target.mem_nhds ht) ((e.symm.continuousAt ht) (by rwa [e.left_inv hx])))
  refine ⟨(e.symm.restr (Metric.ball (e x) r)).symm,?_,?_,rfl,rfl,r,hr,?_⟩
  · simp [hx, Metric.mem_ball_self hr, Metric.isOpen_ball.interior_eq]
  · simp only [symm_source, restr_target, symm_target, symm_symm, Metric.isOpen_ball.interior_eq]
    rintro y ⟨hy,hy'⟩
    exact ⟨hy,e.left_inv hy ▸ mem_preimage.mp (h hy').2⟩
  · rw [symm_target, restr_source, Metric.isOpen_ball.interior_eq, symm_source]
    exact inter_eq_self_of_subset_right (h.trans inter_subset_left)
variable [NormedSpace ℝ E]
theorem RegChart.disk_homeo (d : RegChart k X E) {c : E} {r : ℝ} (hr : 0 < r)
    (h : d.target = Metric.ball c r) : Nonempty (d.source ≃ₜ E) := by
  let u : OpenPartialHomeomorph E E := .univBall c r
  exact ⟨d.toOpenPartialHomeomorph.toHomeomorphSourceTarget.trans <|
    (Homeomorph.setCongr (h.trans (OpenPartialHomeomorph.univBall_target c hr).symm)).trans <|
    u.toHomeomorphSourceTarget.symm.trans <|
    (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source c r)).trans <|
    Homeomorph.Set.univ _⟩
end Disk
variable {x : X} {n : ℕ}
theorem HasDim.disk (hx : HasDim x n) {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ u : Set X, x ∈ u ∧ IsOpen u ∧ u ⊆ s ∧ Nonempty (u ≃ₜ Cn n) := by
  obtain ⟨e,hx⟩ := hx
  obtain ⟨d,hx,hsub,-,-,r,hr,h⟩ := e.exists_disk hx hs
  exact ⟨_,hx,d.open_source,hsub.trans inter_subset_right,d.disk_homeo hr h⟩
variable [CManifold X]
theorem basis_contractible (x : X) :
    (𝓝 x).HasBasis
      (fun u : Set X => x ∈ u ∧ IsOpen u ∧ ContractibleSpace u) id := by
  constructor
  intro s
  constructor
  · intro hs
    obtain ⟨u,xu,ho,hsub,⟨e⟩⟩ := (hasDim_cdim x).disk hs
    exact ⟨u,⟨xu,ho,e.contractibleSpace⟩,hsub⟩
  · rintro ⟨u,⟨xu,ho,-⟩,hsub⟩
    exact mem_of_superset (ho.mem_nhds xu) hsub
variable (X) in
theorem CManifold.lpc : LocallyPathConnectedSpace X := by
  apply LocallyPathConnectedSpace.of_bases basis_contractible
  rintro x s ⟨-,-,hs⟩
  change IsPathConnected s
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
theorem exists_good_disk (hx : 0 < cdim x) {s t : Set X}
    (hs : s ∈ 𝓝 x) (ht : tᶜ.Countable) :
    ∃ u : Set X, u ∈ 𝓝 x ∧ u ⊆ s ∧ IsSimplyConnected u ∧ IsPathConnected (u ∩ t) := by
  obtain ⟨u,xu,ho,hsub,⟨e⟩⟩ := (hasDim_cdim x).disk hs
  have := e.contractibleSpace
  refine ⟨u,ho.mem_nhds xu,hsub,inferInstanceAs (SimplyConnectedSpace u),?_⟩
  rw [← Subtype.image_preimage_val]
  apply IsPathConnected.image _ continuous_subtype_val
  rw [← e.symm.isPathConnected_preimage, ← compl_compl t, preimage_compl, preimage_compl]
  refine Set.Countable.isPathConnected_compl_of_one_lt_rank ?_
    ((ht.preimage Subtype.val_injective).preimage e.symm.injective)
  apply Module.one_lt_rank_of_one_lt_finrank
  rw [← Module.finrank_mul_finrank ℝ ℂ]
  simp [Cn]
  omega
open Curves
variable {Y : Type*} [TopologicalSpace Y]
theorem paths_removal (hdim : ∀ x : X, 0 < cdim x)
    (f : C(Y,X)) (hf : IsInducing f) (h : (range f)ᶜ.Countable) :
    DenseRange f ∧ (ConnectedSpace Y ↔ ConnectedSpace X) ∧
    ∀ x y, Function.Surjective (fun p : πpath x y => p.map f) := by
  have := CManifold.lpc X
  have hd : DenseRange f := by
    intro x
    refine mem_closure_iff_nhds.mpr fun s hs => ?_
    obtain ⟨u,-,hsub,-,hu⟩ := exists_good_disk (hdim x) hs h
    exact hu.nonempty.mono (inter_subset_inter_left _ hsub)
  have hp := paths_surjective_locus f hd (by
    intro x
    obtain ⟨u,hn,-,hs,hu⟩ := exists_good_disk (hdim x) univ_mem h
    refine ⟨u,hn,hs,?_⟩
    rwa [hf.isPathConnected_iff, image_preimage_eq_inter_range])
  exact ⟨hd,connected_iff_paths f hd hp,hp⟩
end OAI361461.Analytic
end
end
end
section
section
noncomputable section
namespace OAI361461
open CategoryTheory TopologicalSpace
abbrev TopSite (X : Type) [TopologicalSpace X] : Site where
  Obj := Opens X
  pt := X
  ptOver U x := PLift (x ∈ U)
  map f _ hx := ⟨f.le hx.down⟩
  map_id _ _ := rfl
  map_comp _ _ _ _ := rfl
  inhabited _ := ⟨⊤, ⟨⟨trivial⟩⟩⟩
  refine_pair {_ U V} h k :=
    ⟨U ⊓ V, ⟨h.down, k.down⟩, inf_le_left.hom, inf_le_right.hom, rfl, rfl⟩
  refine_eq _ _ _ h _ := ⟨_, h, 𝟙 _, rfl, rfl⟩
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
abbrev TopSite.map (f : C(X, Y)) : Geom (TopSite X) (TopSite Y) where
  pt := f
  overS U :=
    { Good := fun _ => True
      res := fun _ _ _ => trivial
      locality := fun _ => trivial
      exists_good := fun h => ⟨Opens.comap f U, h, fun _ h' => h', trivial, rfl⟩
      local_eq := fun _ _ _ h _ => ⟨_, h, 𝟙 _, rfl, fun _ _ => Subsingleton.elim _ _⟩ }
  map _ _ _ _ := trivial
@[simp]
theorem TopSite.map_pt (f : C(X, Y)) : (TopSite.map f).pt = (f : X → Y) := rfl
section
variable {S : Site}
theorem TopSite.over_good (f : Geom S (TopSite X)) (U : Opens X) {V : S.Obj}
    (s : S.Fam (fun x => (TopSite X).ptOver U (f x)) V) : (f.overS U).Good s := by
  refine (f.overS U).locality fun x hx => ?_
  obtain ⟨W, y, t, ht, -⟩ := (f.overS U).exists_good (s x hx)
  obtain ⟨Z, z, i, j, hi, -⟩ := S.refine_pair hx y
  refine ⟨Z, z, i, hi, ?_⟩
  have : (fun p hp => s p (S.map i p hp)) = (fun p hp => t p (S.map j p hp)) :=
    Subsingleton.elim _ _
  rw [this]
  exact (f.overS U).res j ht
theorem TopSite.geom_ext {f g : Geom S (TopSite X)} (h : ∀ x, f x = g x) : f = g := by
  have hf := TopSite.over_good f
  have hg := TopSite.over_good g
  rcases f with ⟨p, a, _⟩
  rcases g with ⟨q, b, _⟩
  obtain rfl : p = q := funext h
  suffices a = b by subst b; rfl
  funext U
  have hU : @(a U).Good = @(b U).Good := by
    funext V s
    exact propext ⟨fun _ => hg U s, fun _ => hf U s⟩
  revert hU
  cases a U
  cases b U
  exact (Sheets.mk.injEq ..).mpr
end
theorem Geom.continuous (f : Geom (TopSite X) (TopSite Y)) : Continuous f := by
  refine continuous_def.mpr fun U hU => isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  obtain ⟨V, y, t, -⟩ := (f.overS ⟨U, hU⟩).exists_good (p := x) ⟨hx⟩
  exact ⟨V, fun _ hy => (t _ ⟨hy⟩).down, V.isOpen, y.down⟩
theorem TopSite.map_bijective :
    Function.Bijective (TopSite.map : C(X, Y) → Geom _ _) :=
  ⟨fun _ _ h => ContinuousMap.coe_injective (congrArg Geom.pt h),
    fun g => ⟨⟨g, g.continuous⟩, geom_ext (fun _ => rfl)⟩⟩
end OAI361461
end
end
end
section
section
noncomputable section
namespace OAI361461
open CategoryTheory TopologicalSpace Filter Topology
variable {X : Type} [TopologicalSpace X]
variable {A : X → Type*} {B : X → Type*} {D : X → Type*}
abbrev TopSheets (A : X → Type*) := Sheets (S := TopSite X) A
theorem TopSite.exists_open_forall {p : X → Prop} {x : X} (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∃ U : Opens X, x ∈ U ∧ ∀ y ∈ U, p y := by
  obtain ⟨V, hV, ho, hx⟩ := mem_nhds_iff.mp hp
  exact ⟨⟨V, ho⟩, hx, fun _ hy => hV hy⟩
theorem TopSite.eventually_mem {x : X} {U : Opens X} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, y ∈ U := U.isOpen.mem_nhds hx
theorem TopSite.exists_extend [∀ x, Nonempty (A x)] {U : Opens X}
    (s : (TopSite X).Fam A U) :
    ∃ t : ∀ x, A x, ∀ x h, t x = s x h := by
  classical
  refine ⟨fun x => if h : x ∈ U then s x ⟨h⟩ else Classical.ofNonempty, fun x h => ?_⟩
  exact dif_pos h.down
namespace Sheets
def RegAt (a : TopSheets A) (x : X) (s : ∀ y, A y) : Prop :=
  ∃ U : Opens X, x ∈ U ∧ a.Good (U := U) (fun y _ => s y)
def RegOn (a : TopSheets A) (W : Set X) (s : ∀ y, A y) : Prop :=
  ∀ ⦃x⦄, x ∈ W → a.RegAt x s
variable {a : TopSheets A} {b : TopSheets B} {d : TopSheets D}
variable {x : X} {U V : Opens X} {W W' : Set X}
variable {s t : ∀ y, A y}
theorem Good.regOn (h : a.Good (U := U) (fun y _ => s y)) : a.RegOn U s :=
  fun _ hx => ⟨U, hx, h⟩
theorem RegOn.good (h : a.RegOn U s) : a.Good (U := U) (fun y _ => s y) := by
  refine a.locality fun p hp => ?_
  obtain ⟨V, hx, hV⟩ := h hp.down
  exact ⟨U ⊓ V, ⟨hp.down, hx⟩, inf_le_left.hom, rfl, a.res inf_le_right.hom hV⟩
theorem regOn_iff_good :
    a.RegOn U s ↔ a.Good (U := U) (fun y _ => s y) :=
  ⟨RegOn.good, Good.regOn⟩
theorem RegAt.exists_regOn (h : a.RegAt x s) :
    ∃ U : Opens X, x ∈ U ∧ a.RegOn U s :=
  let ⟨U, hx, hU⟩ := h
  ⟨U, hx, hU.regOn⟩
theorem RegAt.eventually (h : a.RegAt x s) : ∀ᶠ y in 𝓝 x, a.RegAt y s :=
  let ⟨_, hx, hU⟩ := h.exists_regOn
  (TopSite.eventually_mem hx).mono fun _ hy => hU hy
theorem isOpen_regAt : IsOpen {x | a.RegAt x s} :=
  isOpen_iff_mem_nhds.mpr fun _ hx => RegAt.eventually hx
theorem RegOn.mono (h : a.RegOn W s) (hsub : W' ⊆ W) : a.RegOn W' s :=
  fun _ hx => h (hsub hx)
theorem RegAt.congr (h : a.RegAt x s) (hst : ∀ᶠ y in 𝓝 x, s y = t y) :
    a.RegAt x t := by
  obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (h.eventually.and hst)
  have hs : a.RegOn U s := fun _ hy => (hU _ hy).1
  refine ⟨U, hx, ?_⟩
  have he : (fun y (_ : PLift (y ∈ U)) => s y) = (fun y _ => t y) :=
    funext fun y => funext fun hy => (hU y hy.down).2
  rw [← he]
  exact hs.good
theorem RegOn.congr (h : a.RegOn W s) (ho : IsOpen W) (hst : ∀ y ∈ W, s y = t y) :
    a.RegOn W t :=
  fun x hx => (h hx).congr ((show ∀ᶠ y in 𝓝 x, y ∈ W from ho.mem_nhds hx).mono hst)
theorem RegAt.eventuallyEq (hs : a.RegAt x s) (ht : a.RegAt x t)
    (he : s x = t x) : ∀ᶠ y in 𝓝 x, s y = t y := by
  obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (hs.eventually.and ht.eventually)
  have hus : a.RegOn U s := fun _ hy => (hU _ hy).1
  have hut : a.RegOn U t := fun _ hy => (hU _ hy).2
  obtain ⟨V, hy, _, -, hV⟩ := a.local_eq hus.good hut.good ⟨hx⟩ he
  exact (TopSite.eventually_mem hy.down).mono fun _ hz => hV _ ⟨hz⟩
theorem Good.exists_extend [∀ x, Nonempty (A x)] {r : (TopSite X).Fam A U} (hr : a.Good r) :
    ∃ s, a.RegOn U s ∧ ∀ y h, s y = r y h := by
  obtain ⟨s, he⟩ := TopSite.exists_extend r
  refine ⟨s, regOn_iff_good.mpr ?_, he⟩
  have : (fun y _ => s y) = r := funext fun y => funext (he y)
  rw [this]
  exact hr
theorem exists_regAt [∀ x, Nonempty (A x)] (a : TopSheets A) (v : A x) :
    ∃ s, a.RegAt x s ∧ s x = v := by
  obtain ⟨U, hx, r, hr, he⟩ := a.exists_good v
  obtain ⟨s, hs, hs'⟩ := hr.exists_extend
  exact ⟨s, hs hx.down, (hs' x hx).trans he⟩
theorem Global.regAt (h : a.Global s) (x : X) : a.RegAt x s := ⟨⊤, trivial, h ⊤⟩
theorem Global.regOn (h : a.Global s) (W : Set X) : a.RegOn W s := fun x _ => h.regAt x
theorem global_of_regAt (h : ∀ x, a.RegAt x s) : a.Global s :=
  fun _ => regOn_iff_good.mp (fun x _ => h x)
theorem global_iff_regAt : a.Global s ↔ ∀ x, a.RegAt x s :=
  ⟨fun h => h.regAt, global_of_regAt⟩
@[simp] theorem regOn_univ : a.RegOn Set.univ s ↔ a.Global s :=
  ⟨fun h => global_of_regAt (fun _ => h (Set.mem_univ _)), fun h => h.regOn _⟩
section
variable {f : ∀ x, A x → B x} {g : ∀ x, A x → B x → D x} {r : ∀ x, B x}
theorem Map.regAt (hf : a.Map b f) (hs : a.RegAt x s) :
    b.RegAt x (fun y => f y (s y)) :=
  let ⟨U, hx, hU⟩ := hs
  ⟨U, hx, hf hU⟩
theorem Map.regOn (hf : a.Map b f) (hs : a.RegOn W s) :
    b.RegOn W (fun y => f y (s y)) :=
  fun _ hx => hf.regAt (hs hx)
theorem Map₂.regAt (hg : a.Map₂ b d g) (hs : a.RegAt x s) (hr : b.RegAt x r) :
    d.RegAt x (fun y => g y (s y) (r y)) := by
  obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (hs.eventually.and hr.eventually)
  have hus : a.RegOn U s := fun _ hy => (hU _ hy).1
  have hur : b.RegOn U r := fun _ hy => (hU _ hy).2
  exact ⟨U, hx, hg hus.good hur.good⟩
theorem Map₂.regOn (hg : a.Map₂ b d g) (hs : a.RegOn W s) (hr : b.RegOn W r) :
    d.RegOn W (fun y => g y (s y) (r y)) :=
  fun _ hx => hg.regAt (hs hx) (hr hx)
theorem Hom.regAt (F : a.Hom b) (hs : a.RegAt x s) : b.RegAt x (fun y => F y (s y)) :=
  F.map.regAt hs
theorem Hom.regOn (F : a.Hom b) (hs : a.RegOn W s) : b.RegOn W (fun y => F y (s y)) :=
  F.map.regOn hs
variable [∀ x, Nonempty (A x)]
theorem map_of_regAt (h : ∀ x s, a.RegAt x s → b.RegAt x (fun y => f y (s y))) :
    a.Map b f := by
  intro V s hs
  obtain ⟨s', hs', he⟩ := hs.exists_extend
  have he' : (fun y _ => s' y) = s := funext fun y => funext (he y)
  rw [← he']
  exact RegOn.good fun y hy => h y s' (hs' hy)
theorem map_iff_regAt :
    a.Map b f ↔ ∀ x s, a.RegAt x s → b.RegAt x (fun y => f y (s y)) :=
  ⟨fun hf _ _ => hf.regAt, map_of_regAt⟩
theorem eq_of_regAt {a' : TopSheets A}
    (h : ∀ x s, a.RegAt x s ↔ a'.RegAt x s) : a = a' := by
  have h1 : a.Map a' (fun _ x => x) := map_of_regAt fun x s => (h x s).mp
  have h2 : a'.Map a (fun _ x => x) := map_of_regAt fun x s => (h x s).mpr
  have : @a.Good = @a'.Good :=
    funext fun _ => funext fun _ => propext ⟨fun hs => h1 hs, fun hs => h2 hs⟩
  cases a; cases a'; exact (Sheets.mk.injEq ..).mpr this
variable [∀ x, Nonempty (B x)]
theorem map₂_of_regAt
    (h : ∀ x s r, a.RegAt x s → b.RegAt x r → d.RegAt x (fun y => g y (s y) (r y))) :
    a.Map₂ b d g := by
  intro V s r hs hr
  obtain ⟨s', hs', hse⟩ := hs.exists_extend
  obtain ⟨r', hr', hre⟩ := hr.exists_extend
  have hse' : (fun y _ => s' y) = s := funext fun y => funext (hse y)
  have hre' : (fun y _ => r' y) = r := funext fun y => funext (hre y)
  rw [← hse', ← hre']
  exact RegOn.good fun y hy => h y s' r' (hs' hy) (hr' hy)
theorem map₂_iff_regAt :
    a.Map₂ b d g ↔
      ∀ x s r, a.RegAt x s → b.RegAt x r → d.RegAt x (fun y => g y (s y) (r y)) :=
  ⟨fun hg _ _ _ => hg.regAt, map₂_of_regAt⟩
end
section Additive
variable [∀ x, AddCommGroup (A x)] [a.Additive]
theorem regAt_zero (a : TopSheets A) [a.Additive] (x : X) : a.RegAt x 0 :=
  (Sheets.Additive.zero (a := a)).regAt x
theorem regOn_zero (a : TopSheets A) [a.Additive] (W : Set X) : a.RegOn W 0 :=
  (Sheets.Additive.zero (a := a)).regOn W
theorem RegAt.add (hs : a.RegAt x s) (ht : a.RegAt x t) : a.RegAt x (s + t) :=
  (Sheets.Additive.add (a := a)).regAt hs ht
theorem RegAt.neg (hs : a.RegAt x s) : a.RegAt x (-s) :=
  (Sheets.Additive.neg (a := a)).regAt hs
theorem RegAt.sub (hs : a.RegAt x s) (ht : a.RegAt x t) : a.RegAt x (s - t) := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg
def regAtAddSubgroup (a : TopSheets A) [a.Additive] (x : X) :
    AddSubgroup (∀ x, A x) where
  carrier := {s | a.RegAt x s}
  add_mem' := RegAt.add
  zero_mem' := a.regAt_zero x
  neg_mem' := RegAt.neg
theorem RegAt.nsmul (hs : a.RegAt x s) (n : ℕ) : a.RegAt x (n • s) :=
  (a.regAtAddSubgroup x).nsmul_mem hs n
theorem RegAt.zsmul (hs : a.RegAt x s) (n : ℤ) : a.RegAt x (n • s) :=
  (a.regAtAddSubgroup x).zsmul_mem hs n
theorem regAt_sum {ι : Type*} {I : Finset ι} {f : ι → ∀ x, A x}
    (h : ∀ i ∈ I, a.RegAt x (f i)) : a.RegAt x (∑ i ∈ I, f i) :=
  (a.regAtAddSubgroup x).sum_mem h
theorem RegOn.add (hs : a.RegOn W s) (ht : a.RegOn W t) : a.RegOn W (s + t) :=
  (Sheets.Additive.add (a := a)).regOn hs ht
theorem RegOn.neg (hs : a.RegOn W s) : a.RegOn W (-s) :=
  (Sheets.Additive.neg (a := a)).regOn hs
theorem RegOn.sub (hs : a.RegOn W s) (ht : a.RegOn W t) : a.RegOn W (s - t) := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg
def regOnAddSubgroup (a : TopSheets A) [a.Additive] (W : Set X) :
    AddSubgroup (∀ x, A x) where
  carrier := {s | a.RegOn W s}
  add_mem' := RegOn.add
  zero_mem' := a.regOn_zero W
  neg_mem' := RegOn.neg
theorem RegOn.nsmul (hs : a.RegOn W s) (n : ℕ) : a.RegOn W (n • s) :=
  (a.regOnAddSubgroup W).nsmul_mem hs n
theorem RegOn.zsmul (hs : a.RegOn W s) (n : ℤ) : a.RegOn W (n • s) :=
  (a.regOnAddSubgroup W).zsmul_mem hs n
theorem regOn_sum {ι : Type*} {I : Finset ι} {f : ι → ∀ x, A x}
    (h : ∀ i ∈ I, a.RegOn W (f i)) : a.RegOn W (∑ i ∈ I, f i) :=
  (a.regOnAddSubgroup W).sum_mem h
end Additive
end Sheets
structure SheetGerms (A : X → Type*) where
  RegAt (x : X) (s : ∀ y, A y) : Prop
  congr {x s t} : RegAt x s → (∀ᶠ y in 𝓝 x, s y = t y) → RegAt x t
  eventually {x s} : RegAt x s → ∀ᶠ y in 𝓝 x, RegAt y s
  exists_regAt {x : X} (v : A x) : ∃ s, RegAt x s ∧ s x = v
  local_eq {x s t} : RegAt x s → RegAt x t → s x = t x → ∀ᶠ y in 𝓝 x, s y = t y
def Sheets.sheetGerms [∀ x, Nonempty (A x)] (a : TopSheets A) : SheetGerms A where
  RegAt := a.RegAt
  congr := Sheets.RegAt.congr
  eventually := Sheets.RegAt.eventually
  exists_regAt := a.exists_regAt
  local_eq := Sheets.RegAt.eventuallyEq
namespace SheetGerms
variable (g : SheetGerms A)
def sheets : TopSheets A where
  Good {U} s := ∀ x ∈ U, ∃ t, g.RegAt x t ∧ ∀ᶠ y in 𝓝 x, ∀ h, t y = s y h
  res f _ hs x hx := by
    obtain ⟨t, ht, he⟩ := hs x (f.le hx)
    exact ⟨t, ht, he.mono fun _ hy _ => hy _⟩
  locality h x hx := by
    obtain ⟨V, hy, f, -, hV⟩ := h x ⟨hx⟩
    obtain ⟨t, ht, he⟩ := hV x hy.down
    refine ⟨t, ht, ?_⟩
    filter_upwards [he, TopSite.eventually_mem hy.down] with y he' hy' h'
    rw [he' ⟨hy'⟩]
  exists_good v := by
    obtain ⟨s, hs, he⟩ := g.exists_regAt v
    obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (g.eventually hs)
    exact ⟨U, ⟨hx⟩, fun y _ => s y,
      fun y hy => ⟨s, hU y hy, Eventually.of_forall fun _ _ => rfl⟩, he⟩
  local_eq {U s t} hs ht x hx he := by
    obtain ⟨s', hs', hse⟩ := hs x hx.down
    obtain ⟨t', ht', hte⟩ := ht x hx.down
    have he' : s' x = t' x := by rw [hse.self_of_nhds hx, hte.self_of_nhds hx, he]
    obtain ⟨V, hy, hV⟩ :=
      TopSite.exists_open_forall ((g.local_eq hs' ht' he').and (hse.and hte))
    refine ⟨U ⊓ V, ⟨hx.down, hy⟩, inf_le_left.hom, rfl, fun y hz => ?_⟩
    obtain ⟨hst, hss, htt⟩ := hV y hz.down.2
    rw [← hss, ← htt, hst]
@[simp]
theorem regAt_sheets {x : X} {s : ∀ y, A y} : g.sheets.RegAt x s ↔ g.RegAt x s := by
  constructor
  · rintro ⟨U, hx, hs⟩
    obtain ⟨t, ht, he⟩ := hs x hx
    exact g.congr ht ((he.and (TopSite.eventually_mem hx)).mono fun _ hy => hy.1 ⟨hy.2⟩)
  · intro hs
    obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (g.eventually hs)
    exact ⟨U, hx, fun y hy => ⟨s, hU y hy, Eventually.of_forall fun _ _ => rfl⟩⟩
def equiv [∀ x, Nonempty (A x)] : SheetGerms A ≃ TopSheets A where
  toFun := sheets
  invFun := Sheets.sheetGerms
  left_inv g := by
    have h : g.sheets.sheetGerms.RegAt = g.RegAt :=
      funext fun _ => funext fun _ => propext g.regAt_sheets
    cases g
    exact (SheetGerms.mk.injEq ..).mpr h
  right_inv _ := Sheets.eq_of_regAt fun _ _ => regAt_sheets _
end SheetGerms
end OAI361461
end
end
end
section
section
noncomputable section
namespace OAI361461
open CategoryTheory TopologicalSpace Filter Topology
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
namespace TopSite
theorem map_id : map (ContinuousMap.id X) = Geom.id (TopSite X) :=
  geom_ext (fun _ => rfl)
theorem map_comp (f : C(Y, Z)) (g : C(X, Y)) : map (f.comp g) = (map f).comp (map g) :=
  geom_ext (fun _ => rfl)
theorem chart_good (U : Opens X) {V : Opens X}
    (s : (TopSite X).Fam ((TopSite X).ptOver U) V) : ((TopSite X).chart U).Good s :=
  over_good (Geom.id (TopSite X)) U s
theorem over_eq_chart (f : C(X, Y)) (U : Opens Y) :
    (map f).overS U = (TopSite X).chart (Opens.comap f U) :=
  Sheets.eq_of_le fun _ _ _ => chart_good _ _
theorem pull_chart (f : C(X, Y)) (U : Opens Y) :
    (map f).pullSheets ((TopSite Y).chart U) = (TopSite X).chart (Opens.comap f U) :=
  ((map f).pull_chart U).trans (over_eq_chart f U)
theorem pull_id {A : X → Type*} (a : TopSheets A) :
    (map (ContinuousMap.id X)).pullSheets a = a :=
  Eq.symm <| Sheets.eq_of_le fun _ _ hs =>
    (map (ContinuousMap.id X)).pull_good (u := fun _ h => h) trivial hs
theorem pull_comp {A : Z → Type*} (f : C(Y, Z)) (g : C(X, Y)) (a : TopSheets A) :
    (map (f.comp g)).pullSheets a = (map g).pullSheets ((map f).pullSheets a) := by
  apply Sheets.eq_of_le
  apply Geom.from_pull
  intro U s V t _
  have ht : ((map g).pullSheets ((map f).overS U)).Good t := by
    rw [over_eq_chart]
    erw [pull_chart g (Opens.comap f U)]
    exact chart_good _ _
  exact (map g).pull_map ((map f).pullSec s).map ht
end TopSite
namespace Sheets
section Pull
variable {A : X → Type*} {B : Y → Type*} {a : TopSheets A} {b : TopSheets B}
variable {x : X} {U : Opens Y}
variable (f : C(X, Y))
theorem Good.pull {s : (TopSite Y).Fam B U} (h : b.Good s) :
    ((TopSite.map f).pullSheets b).Good (U := Opens.comap f U) (fun x hx => s (f x) hx) :=
  (TopSite.map f).pull_good (D := Opens.comap f U) (U := U) (u := fun _ h => h) trivial h
theorem RegAt.pull {s : ∀ y, B y} (h : b.RegAt (f x) s) :
    ((TopSite.map f).pullSheets b).RegAt x (fun z => s (f z)) :=
  let ⟨_, hx, hU⟩ := h
  ⟨_, hx, hU.pull f⟩
theorem RegOn.pull {s : ∀ y, B y} {W : Set Y} (h : b.RegOn W s) :
    ((TopSite.map f).pullSheets b).RegOn (f ⁻¹' W) (fun z => s (f z)) :=
  fun _ hz => (h hz).pull f
def Hom.pullOpen (s : b.Sec U) : ((TopSite.map f).pullSheets b).Sec (Opens.comap f U) :=
  mkSec _ _ (s.good.pull f)
@[simp]
theorem Hom.pullOpen_app (s : b.Sec U) (x : X) (h) :
    s.pullOpen f x h = s (f x) h := rfl
variable {f}
theorem regAt_pull_iff [∀ y, Nonempty (B y)] {s : ∀ x, B (f x)} :
    ((TopSite.map f).pullSheets b).RegAt x s ↔
      ∃ t, b.RegAt (f x) t ∧ ∀ᶠ z in 𝓝 x, t (f z) = s z := by
  constructor
  · intro hs
    obtain ⟨t, ht, he⟩ := b.exists_regAt (s x)
    exact ⟨t, ht, (ht.pull f).eventuallyEq hs he⟩
  · rintro ⟨t, ht, he⟩
    exact (ht.pull f).congr he
variable {m : ∀ x, B (f x) → A x}
theorem map_pull_iff [∀ y, Nonempty (B y)] :
    ((TopSite.map f).pullSheets b).Map a m ↔
      ∀ x s, b.RegAt (f x) s → a.RegAt x (fun z => m z (s (f z))) := by
  constructor
  · exact fun h _ _ hs => h.regAt (hs.pull f)
  · intro h
    refine map_of_regAt fun x s hs => ?_
    obtain ⟨t, ht, he⟩ := regAt_pull_iff.mp hs
    exact (h x t ht).congr (he.mono fun z => congrArg (m z))
theorem map_pull_iff_good :
    ((TopSite.map f).pullSheets b).Map a m ↔
      ∀ (V : Opens Y) (s : (TopSite Y).Fam B V), b.Good s →
        a.Good (U := Opens.comap f V) (fun x hx => m x (s (f x) hx)) := by
  constructor
  · exact fun h _ _ hs => h (hs.pull f)
  · intro h
    apply Geom.from_pull
    intro V s
    rw [TopSite.over_eq_chart]
    exact (h _ _ s.good).map
end Pull
section Good
variable {A : X → Type*} {a : TopSheets A} {x : X} {U V : Opens X}
variable {s : (TopSite X).Fam A U} {t : (TopSite X).Fam A V}
theorem Good.eventuallyEq (hs : a.Good s) (ht : a.Good t)
    {hx kx} (h : s x hx = t x kx) :
    ∀ᶠ y in 𝓝 x, ∀ hy ky, s y hy = t y ky := by
  let i : U ⊓ V ⟶ U := inf_le_left.hom
  let j : U ⊓ V ⟶ V := inf_le_right.hom
  obtain ⟨_, hz, _, -, hW⟩ := a.local_eq (hs.res i) (ht.res j)
    (p := x) ⟨hx.down, kx.down⟩ h
  exact (TopSite.eventually_mem hz.down).mono fun y hy _ _ => hW y ⟨hy⟩
theorem Good.isOpen_eq (hs : a.Good s) (ht : a.Good t) :
    IsOpen {x | ∃ hx kx, s x hx = t x kx} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx, kx, h⟩
  filter_upwards [TopSite.eventually_mem hx.down, TopSite.eventually_mem kx.down,
    hs.eventuallyEq ht h] with y hy ky eq
  exact ⟨⟨hy⟩, ⟨ky⟩, eq _ _⟩
theorem good_of_isOpen_eq
    (h : ∀ (V : Opens X) (t : (TopSite X).Fam A V), a.Good t →
      IsOpen {x | ∃ hx kx, s x hx = t x kx}) :
    a.Good s := by
  refine a.locality fun x hx => ?_
  obtain ⟨V, kx, t, ht, e⟩ := a.exists_good (s x hx)
  let W : Opens X := ⟨_, h V t ht⟩
  have i : W ≤ U := by rintro _ ⟨hy, -⟩; exact hy.down
  have j : W ≤ V := by rintro _ ⟨_, ky, -⟩; exact ky.down
  refine ⟨W, ⟨hx, kx, e.symm⟩, i.hom, rfl, (ht.res j.hom).congr fun y hy => ?_⟩
  obtain ⟨hy', ky, e'⟩ := hy.down
  exact e'.symm
theorem good_of_pull (f : C(Y, X))
    (hf : ∀ W : Set X, W ⊆ U → IsOpen (f ⁻¹' W) → IsOpen W)
    (h : ((TopSite.map f).pullSheets a).Good (U := Opens.comap f U)
      (fun y hy => s (f y) hy)) :
    a.Good s := by
  refine good_of_isOpen_eq fun V t ht => hf _ (fun _ h => ?_) ?_
  · obtain ⟨hy, -⟩ := h
    exact hy.down
  exact h.isOpen_eq (ht.pull f)
end Good
end Sheets
namespace TopSite
abbrev val (W : Set X) : C(W, X) := ⟨Subtype.val, continuous_subtype_val⟩
abbrev subtype (W : Set X) := map (val W)
end TopSite
namespace Sheets
section Subtype
variable {A : X → Type*} {a : TopSheets A} {U : Opens X}
abbrev onSet (a : TopSheets A) (W : Set X) : TopSheets (fun x : W => A x) :=
  (TopSite.subtype W).pullSheets a
theorem RegOn.global_onSet {s : ∀ x, A x} {W : Set X} (h : a.RegOn W s) :
    (a.onSet W).Global (fun x => s x) :=
  global_of_regAt fun x => (h x.property).pull (TopSite.val W)
theorem good_iff_global_onSet {s : (TopSite X).Fam A U} :
    a.Good s ↔ (a.onSet U).Global (fun x => s x ⟨x.property⟩) := by
  constructor
  · intro hs V
    have h : V ≤ Opens.comap (TopSite.val U) U := fun x _ => x.property
    exact (hs.pull (TopSite.val U)).res h.hom
  · intro hs
    refine good_of_pull (TopSite.val U) ?_ (hs _)
    intro W hW ho
    have e : Subtype.val '' ((TopSite.val U) ⁻¹' W) = W :=
      Set.image_preimage_eq_of_subset (by simpa only [Subtype.range_coe] using hW)
    exact e ▸ U.isOpen.isOpenMap_subtype_val _ ho
theorem regOn_iff_global_onSet {W : Set X} (ho : IsOpen W) {s : ∀ x, A x} :
    a.RegOn W s ↔ (a.onSet W).Global (fun x => s x) :=
  (regOn_iff_good (U := ⟨W, ho⟩)).trans good_iff_global_onSet
def secEquivOnSet (a : TopSheets A) (U : Opens X) : a.Sec U ≃ (a.onSet U).Sections where
  toFun s := mkGlobal _ _ (good_iff_global_onSet.mp s.good)
  invFun t := mkSec _ (fun x hx => t ⟨x, hx.down⟩ ()) (good_iff_global_onSet.mpr t.isGlobal)
  left_inv _ := rfl
  right_inv _ := rfl
@[simp]
theorem secEquivOnSet_app (s : a.Sec U) (x : U) :
    a.secEquivOnSet U s x () = s x ⟨x.property⟩ := rfl
@[simp]
theorem secEquivOnSet_symm_app (s : (a.onSet U).Sections) (x hx) :
    (a.secEquivOnSet U).symm s x hx = s ⟨x, hx.down⟩ () := rfl
end Subtype
section Const
variable {R : Type*}
theorem regAt_const_iff {x : X} {s : X → R} :
    (const (TopSite X) R).RegAt x s ↔ ∀ᶠ y in 𝓝 x, s y = s x :=
  let h := (global_const (TopSite X) (s x)).regAt x
  ⟨fun hs => hs.eventuallyEq h rfl, fun hs => h.congr (hs.mono fun _ => Eq.symm)⟩
theorem global_const_iff {s : X → R} :
    (const (TopSite X) R).Global s ↔ IsLocallyConstant s := by
  rw [global_iff_regAt, IsLocallyConstant.iff_eventually_eq]
  exact forall_congr' fun _ => regAt_const_iff
theorem onSet_const (W : Set X) :
    (const (TopSite X) R).onSet W = const (TopSite W) R :=
  (TopSite.subtype W).pull_const R
theorem good_const_iff {U : Opens X} {s : (TopSite X).Fam (fun _ => R) U} :
    (const (TopSite X) R).Good s ↔
      IsLocallyConstant (fun x : U => s x ⟨x.property⟩) := by
  rw [good_iff_global_onSet, onSet_const, global_const_iff]
  rfl
end Const
section Extension
variable {A : X → Type*} {a : TopSheets A} {U : Opens X}
def RegOn.sec {s : ∀ x, A x} (h : a.RegOn U s) : a.Sec U := mkSec _ _ h.good
@[simp] theorem RegOn.sec_app {s : ∀ x, A x} (h : a.RegOn U s) (x hx) :
    h.sec x hx = s x := rfl
namespace Hom
variable [∀ x, Zero (A x)] (s : a.Sec U)
open Classical in
def extend (x : X) : A x :=
  if h : x ∈ U then s x ⟨h⟩ else 0
@[simp]
theorem extend_of_mem {x : X} (h : x ∈ U) : s.extend x = s x ⟨h⟩ :=
  dif_pos h
@[simp]
theorem extend_of_notMem {x : X} (h : x ∉ U) : s.extend x = 0 :=
  dif_neg h
theorem regOn_extend : a.RegOn U s.extend :=
  Good.regOn (s.good.congr fun _ h => (s.extend_of_mem h.down).symm)
@[simp]
theorem sec_extend : s.regOn_extend.sec = s :=
  Hom.ext (funext fun _ => funext fun h => s.extend_of_mem h.down)
theorem extend_injective : Function.Injective (extend (a := a) (U := U)) := by
  intro s t e
  refine Hom.ext (funext fun x => funext fun h => ?_)
  exact (s.extend_of_mem h.down).symm.trans ((congrFun e x).trans (t.extend_of_mem h.down))
end Hom
section
variable [∀ x, AddCommGroup (A x)] [a.Additive]
@[simp]
theorem Hom.extend_zero : (0 : a.Sec U).extend = 0 := by
  funext x
  by_cases hx : x ∈ U
  · rw [extend_of_mem _ hx]
    rfl
  · exact extend_of_notMem _ hx
@[simp]
theorem Hom.extend_add (s t : a.Sec U) : (s + t).extend = s.extend + t.extend := by
  funext x
  by_cases hx : x ∈ U
  · rw [extend_of_mem _ hx, Pi.add_apply, extend_of_mem _ hx, extend_of_mem _ hx]
    rfl
  · simp [hx]
def extendAddHom (a : TopSheets A) [a.Additive] (U : Opens X) :
    a.Sec U →+ ∀ x, A x where
  toFun := Hom.extend
  map_zero' := Hom.extend_zero
  map_add' := Hom.extend_add
@[simp] theorem extendAddHom_apply (s : a.Sec U) : a.extendAddHom U s = s.extend := rfl
end
end Extension
section Local
variable {A : X → Type*} {B : X → Type*} {a : TopSheets A} {b : TopSheets B}
variable {s : ∀ x, A x} {x : X} {m : ∀ x, A x → B x}
theorem regAt_of_pull (f : C(Y, X)) (y : Y) (hf : 𝓝 (f y) ≤ Filter.map f (𝓝 y))
    (h : ((TopSite.map f).pullSheets a).RegAt y (fun z => s (f z))) :
    a.RegAt (f y) s := by
  let : ∀ x, Nonempty (A x) := fun x => ⟨s x⟩
  obtain ⟨t, ht, he⟩ := regAt_pull_iff.mp h
  exact ht.congr (Eventually.filter_mono hf (eventually_map.mpr he))
theorem Map.exists_lift_regAt (hm : a.Map b m) [∀ x, Nonempty (A x)]
    {t : ∀ x, B x} (ht : b.RegAt x t) (v : A x) (hv : m x v = t x) :
    ∃ s, a.RegAt x s ∧ s x = v ∧ ∀ᶠ z in 𝓝 x, m z (s z) = t z := by
  obtain ⟨s, hs, rfl⟩ := a.exists_regAt v
  exact ⟨s, hs, rfl, (hm.regAt hs).eventuallyEq ht hv⟩
theorem Map.reflect_regAt (hm : a.Map b m)
    (hi : ∀ᶠ z in 𝓝 x, Function.Injective (m z))
    (h : b.RegAt x (fun z => m z (s z))) :
    a.RegAt x s := by
  let : ∀ x, Nonempty (A x) := fun x => ⟨s x⟩
  obtain ⟨t, ht, -, he⟩ := hm.exists_lift_regAt h (s x) rfl
  exact ht.congr ((hi.and he).mono fun _ hz => hz.1 hz.2)
end Local
end Sheets
end OAI361461
end
end
end
section
section
noncomputable section
namespace OAI361461.Sheets
open CategoryTheory TopologicalSpace Filter Topology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : X → Type*} {a : TopSheets A}
variable {Z : Type*} [TopologicalSpace Z]
structure Total (a : TopSheets A) where
  base : X
  fiber : A base
instance (a : TopSheets A) : TopologicalSpace a.Total :=
  ⨆ (U : Opens X) (s : a.Sec U),
    .coinduced (fun x : U => ⟨x, s x ⟨x.property⟩⟩) inferInstance
variable {U : Opens X}
abbrev graph (a : TopSheets A) (s : (TopSite X).Fam A U) (x : U) : a.Total :=
  ⟨x, s x ⟨x.property⟩⟩
theorem Total.isOpen_iff {W : Set a.Total} :
    IsOpen W ↔ ∀ (U : Opens X) (s : a.Sec U), IsOpen (a.graph s ⁻¹' W) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]
theorem Good.continuous_graph {s : (TopSite X).Fam A U} (h : a.Good s) :
    Continuous (a.graph s) :=
  continuous_def.mpr fun _ ho => Total.isOpen_iff.mp ho U (mkSec _ _ h)
theorem Total.continuous_iff {f : a.Total → Z} :
    Continuous f ↔ ∀ (U : Opens X) (s : a.Sec U), Continuous (fun x : U => f (a.graph s x)) := by
  constructor
  · exact fun hf _ s => hf.comp s.good.continuous_graph
  · intro h
    exact continuous_def.mpr fun _ ho => isOpen_iff.mpr fun _ s => ho.preimage (h _ s)
theorem Total.continuous_base (a : TopSheets A) : Continuous (base (a := a)) :=
  continuous_iff.mpr fun _ _ => continuous_subtype_val
theorem mem_range_graph {s : (TopSite X).Fam A U} {z : a.Total} :
    z ∈ Set.range (a.graph s) ↔ ∃ h, s z.base h = z.fiber := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x.property⟩, rfl⟩
  · rintro ⟨h, he⟩
    exact ⟨⟨z.base, h.down⟩, congrArg (Total.mk z.base) he⟩
theorem Good.isOpen_range_graph {s : (TopSite X).Fam A U} (h : a.Good s) :
    IsOpen (Set.range (a.graph s)) := by
  refine Total.isOpen_iff.mpr fun V t => ?_
  have e : a.graph t ⁻¹' Set.range (a.graph s) =
      Subtype.val ⁻¹' {x | ∃ hx kx, s x hx = t x kx} := by
    ext x
    rw [Set.mem_preimage, mem_range_graph]
    exact ⟨fun ⟨hx, he⟩ => ⟨hx, ⟨x.property⟩, he⟩,
      fun ⟨hx, _, he⟩ => ⟨hx, he⟩⟩
  rw [e]
  exact (h.isOpen_eq t.good).preimage continuous_subtype_val
theorem Total.exists_sec (z : a.Total) :
    ∃ (U : Opens X) (s : a.Sec U), z ∈ Set.range (a.graph s) := by
  obtain ⟨U, hx, s, hs, he⟩ := a.exists_good z.fiber
  exact ⟨U, mkSec _ _ hs, mem_range_graph.mpr ⟨hx, he⟩⟩
namespace Total
theorem isOpenMap_base (a : TopSheets A) : IsOpenMap (base (a := a)) := by
  intro W ho
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨U, s, x, rfl⟩ := z.exists_sec
  exact ⟨Subtype.val '' (a.graph s ⁻¹' W), by
      rintro _ ⟨y, hy, rfl⟩; exact ⟨_, hy, rfl⟩,
    U.isOpen.isOpenMap_subtype_val _ (isOpen_iff.mp ho _ s), x, hz, rfl⟩
theorem isLocalHomeomorph_base (a : TopSheets A) : IsLocalHomeomorph (base (a := a)) := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun z => ?_
  obtain ⟨U, s, hz⟩ := z.exists_sec
  have ho := s.good.isOpen_range_graph
  refine ⟨_, ho.mem_nhds hz,
    .of_continuous_injective_isOpenMap ((continuous_base a).comp continuous_subtype_val) ?_
      ((isOpenMap_base a).comp ho.isOpenMap_subtype_val)⟩
  rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ h
  obtain rfl : x = y := Subtype.ext h
  rfl
end Total
section Lift
variable {p : Z → Y}
def ofLift (hp : IsLocalHomeomorph p) (f : C(X, Y))
    (e : ∀ x, A x ≃ {z : Z // p z = f x}) : TopSheets A where
  Good {U} s := Continuous fun x : U => (e x (s x ⟨x.property⟩)).val
  res i _ h := h.comp (continuous_inclusion i.le)
  locality {U s} h := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨V, hx, i, -, hV⟩ := h x ⟨x.property⟩
    have hi : IsOpenEmbedding (Set.inclusion i.le : V → U) :=
      IsOpenEmbedding.inclusion _ (V.isOpen.preimage continuous_subtype_val)
    exact (hi.continuousAt_iff (x := (⟨x, hx.down⟩ : V))
      (g := fun y : U => (e y (s y ⟨y.property⟩)).val)).mp hV.continuousAt
  exists_good {x} v := by
    obtain ⟨g, hx, rfl⟩ := hp (e x v).val
    have hx' : f x ∈ g.target := (e x v).property ▸ g.map_source hx
    let U : Opens X := ⟨f ⁻¹' g.target, g.open_target.preimage f.continuous⟩
    refine ⟨U, ⟨hx'⟩, fun y hy => (e y).symm ⟨g.symm (f y), g.right_inv hy.down⟩, ?_, ?_⟩
    · simp only [Equiv.apply_symm_apply]
      exact g.symm.continuousOn.comp_continuous
        (f.continuous.comp continuous_subtype_val) (fun y : U => y.property)
    · apply (e x).injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      exact (congrArg g.symm (e x v).property.symm).trans (g.left_inv hx)
  local_eq {U s t} hs ht x hx h := by
    have ho := hp.isLocallyInjective.isOpen_eqLocus hs ht
      (funext fun y => (e y _).property.trans (e y _).property.symm)
    let V : Opens X := ⟨_, U.isOpen.isOpenMap_subtype_val _ ho⟩
    have hV : V ≤ U := by
      rintro _ ⟨z, -, rfl⟩
      exact z.property
    refine ⟨V, ⟨⟨x, hx.down⟩, congrArg (fun b => (e x b).val) h, rfl⟩, hV.hom, rfl, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    exact (e z).injective (Subtype.ext hz)
theorem pull_ofLift (hp : IsLocalHomeomorph p) (f : C(X, Y))
    (e : ∀ x, A x ≃ {z : Z // p z = f x}) {T : Type} [TopologicalSpace T] (g : C(T, X)) :
    (TopSite.map g).pullSheets (ofLift hp f e) =
      ofLift hp (f.comp g) (fun t => e (g t)) := by
  apply eq_of_le
  rw [map_pull_iff_good]
  intro V s h
  change Continuous _ at h
  let i (x : Opens.comap g V) : V := ⟨g x, x.property⟩
  have hi : Continuous i := (g.continuous.comp continuous_subtype_val).subtype_mk _
  exact h.comp hi
def ofFiber (hp : IsLocalHomeomorph p) :
    TopSheets (fun y => {z : Z // p z = y}) :=
  ofLift hp (ContinuousMap.id Y) (fun _ => Equiv.refl _)
def totalFiberEquiv (hp : IsLocalHomeomorph p) : (ofFiber hp).Total ≃ Z where
  toFun z := z.fiber.val
  invFun z := ⟨p z, ⟨z, rfl⟩⟩
  left_inv := by rintro ⟨_, z, rfl⟩; rfl
  right_inv _ := rfl
def totalFiber (hp : IsLocalHomeomorph p) : (ofFiber hp).Total ≃ₜ Z :=
  have hc : Continuous (totalFiberEquiv hp) :=
    Total.continuous_iff.mpr fun _ s => s.good
  have hl : IsLocalHomeomorph (p ∘ totalFiberEquiv hp) := by
    rw [show p ∘ totalFiberEquiv hp = Total.base from funext fun z => z.fiber.property]
    exact Total.isLocalHomeomorph_base _
  (totalFiberEquiv hp).toHomeomorphOfContinuousOpen hc (hl.of_comp hp hc).isOpenMap
@[simp] theorem totalFiber_apply (hp : IsLocalHomeomorph p) (z) :
    totalFiber hp z = z.fiber.val := rfl
@[simp] theorem totalFiber_symm_apply (hp : IsLocalHomeomorph p) (z) :
    (totalFiber hp).symm z = ⟨p z, ⟨z, rfl⟩⟩ := rfl
end Lift
def Total.fiberEquiv (a : TopSheets A) (x : X) :
    A x ≃ {z : a.Total // z.base = x} where
  toFun v := ⟨⟨x, v⟩, rfl⟩
  invFun z := z.property ▸ z.val.fiber
  left_inv _ := rfl
  right_inv := by rintro ⟨z, rfl⟩; rfl
theorem ofLift_total (a : TopSheets A) :
    ofLift (Total.isLocalHomeomorph_base a) (ContinuousMap.id X) (Total.fiberEquiv a) = a :=
  Eq.symm <| eq_of_le fun _ _ hs => hs.continuous_graph
theorem good_iff_continuous_graph {s : (TopSite X).Fam A U} :
    a.Good s ↔ Continuous (a.graph s) :=
  Iff.of_eq (congrArg (fun b => b.Good s) (ofLift_total a).symm)
theorem global_iff_continuous {s : ∀ x, A x} :
    a.Global s ↔ Continuous (fun x => (⟨x, s x⟩ : a.Total)) := by
  refine ⟨fun h => ?_, fun h V => good_iff_continuous_graph.mpr (h.comp continuous_subtype_val)⟩
  let i (x : X) : (⊤ : Opens X) := ⟨x, trivial⟩
  have hi : Continuous i := continuous_id.subtype_mk _
  exact (h ⊤).continuous_graph.comp hi
theorem regAt_iff_continuousAt {s : ∀ x, A x} {x : X} :
    a.RegAt x s ↔ ContinuousAt (fun y => (⟨y, s y⟩ : a.Total)) x := by
  constructor
  · rintro ⟨V, hx, h⟩
    exact (V.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff
      (x := (⟨x, hx⟩ : V))).mp h.continuous_graph.continuousAt
  · intro h
    let : ∀ y, Nonempty (A y) := fun y => ⟨s y⟩
    obtain ⟨t, ⟨V, hx, ht⟩, he⟩ := a.exists_regAt (s x)
    refine (show a.RegAt x t from ⟨V, hx, ht⟩).congr ?_
    filter_upwards [h.preimage_mem_nhds (ht.isOpen_range_graph.mem_nhds
      (mem_range_graph.mpr ⟨⟨hx⟩, he⟩))] with y hy
    obtain ⟨_, e⟩ := mem_range_graph.mp hy
    exact e
section Map
variable {B : X → Type*} {b : TopSheets B}
def Total.map (f : ∀ x, A x → B x) (z : a.Total) : b.Total :=
  ⟨z.base, f z.base z.fiber⟩
theorem map_iff_continuous {f : ∀ x, A x → B x} :
    a.Map b f ↔ Continuous (Total.map f : a.Total → b.Total) := by
  refine ⟨fun h => Total.continuous_iff.mpr fun _ s => (h s.good).continuous_graph, ?_⟩
  exact fun hf _ _ h => good_iff_continuous_graph.mpr (hf.comp h.continuous_graph)
theorem Map.isLocalHomeomorph {f : ∀ x, A x → B x} (hf : a.Map b f) :
    IsLocalHomeomorph (Total.map f : a.Total → b.Total) :=
  IsLocalHomeomorph.of_comp (g := Total.base) (Total.isLocalHomeomorph_base a)
    (Total.isLocalHomeomorph_base b) (map_iff_continuous.mp hf)
end Map
section Pull
variable (f : C(Y, X))
theorem pull_eq_ofLift (a : TopSheets A) :
    (TopSite.map f).pullSheets a =
      ofLift (Total.isLocalHomeomorph_base a) f (fun y => Total.fiberEquiv a (f y)) := by
  conv_lhs => rw [← ofLift_total a]
  exact pull_ofLift _ _ _ _
theorem good_pull_iff_continuous {V : Opens Y}
    {s : (TopSite Y).Fam (fun y => A (f y)) V} :
    ((TopSite.map f).pullSheets a).Good s ↔
      Continuous (fun y : V => (⟨f y, s y ⟨y.property⟩⟩ : a.Total)) := by
  rw [pull_eq_ofLift]
  rfl
theorem global_pull_iff_continuous {s : ∀ y, A (f y)} :
    ((TopSite.map f).pullSheets a).Global s ↔
      Continuous (fun y => (⟨f y, s y⟩ : a.Total)) := by
  refine ⟨fun h => ?_, fun h V => (good_pull_iff_continuous f).mpr
    (h.comp continuous_subtype_val)⟩
  let i (y : Y) : (⊤ : Opens Y) := ⟨y, trivial⟩
  have hi : Continuous i := continuous_id.subtype_mk _
  exact ((good_pull_iff_continuous f).mp (h ⊤)).comp hi
namespace Total
def pullProj (z : ((TopSite.map f).pullSheets a).Total) : a.Total :=
  ⟨f z.base, z.fiber⟩
theorem continuous_pullProj :
    Continuous (pullProj f (a := a)) :=
  continuous_iff.mpr fun _ s => (good_pull_iff_continuous f).mp s.good
theorem ext_pull {z z' : ((TopSite.map f).pullSheets a).Total}
    (h : z.base = z'.base) (h' : pullProj f z = pullProj f z') : z = z' := by
  rcases z with ⟨y, v⟩
  rcases z' with ⟨y', v'⟩
  change y = y' at h
  subst y'
  obtain rfl := eq_of_heq (Total.mk.inj h').2
  rfl
theorem tendsto_pull_iff {ι : Type*} {l : Filter ι}
    {s : ι → ((TopSite.map f).pullSheets a).Total} {z} :
    Tendsto s l (𝓝 z) ↔
      Tendsto (fun i => (s i).base) l (𝓝 z.base) ∧
      Tendsto (fun i => pullProj f (s i)) l (𝓝 (pullProj f z)) := by
  refine ⟨fun h => ⟨((continuous_base _).tendsto _).comp h,
    ((continuous_pullProj f).tendsto _).comp h⟩, ?_⟩
  rintro ⟨hb, hp⟩ W hW
  obtain ⟨V, hVW, hV, hz⟩ := mem_nhds_iff.mp hW
  obtain ⟨O, hO, hz', hi⟩ := (isLocalHomeomorph_base a).isLocallyInjective (pullProj f z)
  have hopen := isOpenMap_base _ _ (hV.inter (hO.preimage (continuous_pullProj f)))
  change s ⁻¹' W ∈ l
  filter_upwards [hb.eventually (hopen.mem_nhds ⟨z, ⟨hz, hz'⟩, rfl⟩),
    hp.eventually (hO.mem_nhds hz')]
  rintro i ⟨t, ⟨ht, ht'⟩, he⟩ h
  have : t = s i := ext_pull f he (hi ht' h (congrArg f he))
  exact hVW (this ▸ ht)
theorem continuous_pull_iff {s : Z → ((TopSite.map f).pullSheets a).Total} :
    Continuous s ↔ Continuous (fun z => (s z).base) ∧ Continuous (fun z => pullProj f (s z)) := by
  simp only [continuous_iff_continuousAt, ContinuousAt]
  rw [← forall_and]
  exact forall_congr' fun _ => tendsto_pull_iff f
def pullHomeomorph (a : TopSheets A) :
    ((TopSite.map f).pullSheets a).Total ≃ₜ {p : Y × a.Total // f p.1 = p.2.base} where
  toFun z := ⟨(z.base, pullProj f z), rfl⟩
  invFun p := ⟨p.val.1, show A (f p.val.1) from p.property.symm ▸ p.val.2.fiber⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨y, x, v⟩, e⟩; change f y = x at e; subst x; rfl
  continuous_toFun := ((continuous_base _).prodMk (continuous_pullProj f)).subtype_mk _
  continuous_invFun := by
    refine (continuous_pull_iff f).mpr ⟨continuous_subtype_val.fst,
      continuous_subtype_val.snd.congr ?_⟩
    rintro ⟨⟨y, x, v⟩, e⟩
    change f y = x at e
    subst x
    rfl
end Total
end Pull
end OAI361461.Sheets
end
end
end
section
section
noncomputable section
namespace OAI361461
open TopologicalSpace Topology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : X → Type*} {B : X → Type*} {a : TopSheets A} {b : TopSheets B}
namespace Sheets
section Covering
variable {U : Opens X} {ι : Type*}
def Frame.homeo [TopologicalSpace ι] [DiscreteTopology ι] (e : a.Frame U ι) :
    (Total.base (a := a) ⁻¹' (U : Set X)) ≃ₜ U × ι where
  toFun z := (⟨z.1.base, z.2⟩, (e z.1.base ⟨z.2⟩).symm z.1.fiber)
  invFun p := ⟨⟨p.1, e p.1 ⟨p.1.prop⟩ p.2⟩, p.1.prop⟩
  left_inv := by intro z; simp
  right_inv := by intro p; simp
  continuous_invFun := continuous_prod_of_discrete_right.mpr fun i =>
    (e.good i).continuous_graph.subtype_mk _
  continuous_toFun := by
    refine (((Total.continuous_base a).comp continuous_subtype_val).subtype_mk _).prodMk ?_
    apply IsLocallyConstant.continuous
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro i
    convert (e.good i).isOpen_range_graph.preimage continuous_subtype_val using 1
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_range_graph, Equiv.symm_apply_eq]
    exact ⟨fun h => ⟨⟨z.prop⟩, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
theorem IsLocal.covering (ha : a.IsLocal) :
    IsCoveringMap (Total.base (a := a)) := by
  intro x
  obtain ⟨U, hx, e, -⟩ := ha.frame x
  let : TopologicalSpace (A x) := ⊥
  have : DiscreteTopology (A x) := ⟨rfl⟩
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := A x)
    ⟨this, U, hx.down, U.isOpen, U.isOpen.preimage (Total.continuous_base _), e.homeo, fun _ => rfl⟩
theorem isLocal_ofFiber {Z : Type*} [TopologicalSpace Z] {p : Z → X} (hp : IsCoveringMap p) :
    (ofFiber hp.isLocalHomeomorph).IsLocal := by
  intro x
  obtain ⟨-, U, hx, ho, -, e, he⟩ := hp x
  have hs z : p (e.symm z) = z.1 := by rw [← he, e.apply_symm_apply]
  exact ⟨⟨U, ho⟩, ⟨hx⟩, fun y hy =>
    { toFun := fun z => ⟨e.symm (⟨y, hy.down⟩, z), hs _⟩
      invFun := fun z => (e ⟨z, show p z ∈ U by rw [z.prop]; exact hy.down⟩).2
      left_inv := by intro; simp
      right_inv := by
        intro z
        let z' : p ⁻¹' U := ⟨z, show p z ∈ U by rw [z.prop]; exact hy.down⟩
        have : (e z').1 = ⟨y, hy.down⟩ := Subtype.ext ((he z').trans z.prop)
        apply Subtype.ext
        change (e.symm (_, (e z').2)).val = z'.val
        rw [← this, Prod.mk.eta, e.symm_apply_apply] },
    fun z => continuous_subtype_val.comp (e.symm.continuous.comp (continuous_id.prodMk continuous_const))⟩
theorem isLocal_iff : a.IsLocal ↔ IsCoveringMap (Total.base (a := a)) := by
  refine ⟨IsLocal.covering, fun h => (isLocal_ofFiber h).of_map
    (fun x => (Total.fiberEquiv a x).symm) ?_⟩
  intro U s hs
  rw [good_iff_continuous_graph]
  change Continuous _ at hs
  refine hs.congr fun x => ?_
  exact congrArg Subtype.val ((Total.fiberEquiv a x).apply_symm_apply _).symm
end Covering
namespace IsLocal
open scoped unitInterval
variable {x y z : X}
def tr (ha : a.IsLocal) (g : (Path.Homotopic.Quotient) x y) : A x ≃ A y :=
  (Total.fiberEquiv a x).trans
    ((Equiv.ofBijective _ (ha.covering.monodromy_bijective g)).trans (Total.fiberEquiv a y).symm)
theorem tr_eq (ha : a.IsLocal) (g : (Path.Homotopic.Quotient) x y) (v : A x) :
    Total.fiberEquiv a y (ha.tr g v) = ha.covering.monodromy g (Total.fiberEquiv a x v) :=
  (Total.fiberEquiv a y).apply_symm_apply _
@[simp]
theorem tr_refl (ha : a.IsLocal) (x : X) : ha.tr (.refl x) = .refl _ := by
  ext
  apply (Total.fiberEquiv a x).injective
  rw [tr_eq, ha.covering.monodromy_refl]
  rfl
@[simp]
theorem tr_trans (ha : a.IsLocal) (g : (Path.Homotopic.Quotient) x y) (h : (Path.Homotopic.Quotient) y z) :
    ha.tr (g.trans h) = (ha.tr g).trans (ha.tr h) := by
  ext
  apply (Total.fiberEquiv a z).injective
  erw [Equiv.trans_apply, tr_eq, tr_eq, tr_eq, ha.covering.monodromy_trans_apply] <;> exact ha
@[simp]
theorem tr_symm (ha : a.IsLocal) (g : (Path.Homotopic.Quotient) x y) : ha.tr g.symm = (ha.tr g).symm := by
  ext
  apply (ha.tr g).injective
  rw [Equiv.apply_symm_apply, ← Equiv.trans_apply, ← tr_trans]
  simp
theorem tr_iff (ha : a.IsLocal) {g : Path x y} {v : A x} {w : A y} :
    ha.tr (.mk g) v = w ↔
      ∃ l : I → a.Total, Continuous l ∧ (∀ t, (l t).base = g t) ∧
        l 0 = ⟨x, v⟩ ∧ l 1 = ⟨y, w⟩ := by
  rw [← (Total.fiberEquiv a y).injective.eq_iff, Subtype.ext_iff, tr_eq]
  refine (exists_eq_left (a' := ⇑(ha.covering.liftPath g ⟨x,v⟩ g.source))
    (p := fun l => l 1 = ⟨y, w⟩)).symm.trans ?_
  exact exists_congr fun l => by rw [IsCoveringMap.eq_liftPath_iff, and_assoc, and_assoc, funext_iff]; rfl
theorem tr_map (ha : a.IsLocal) (hb : b.IsLocal)
    {f : ∀ x, A x → B x} (hf : a.Map b f)
    (g : (Path.Homotopic.Quotient) x y) (v : A x) : hb.tr g (f x v) = f y (ha.tr g v) := by
  induction g using Path.Homotopic.Quotient.ind with | mk g =>
  obtain ⟨l, hl, he, h0, h1⟩ := ha.tr_iff.mp (Eq.refl (ha.tr (.mk g) v))
  exact hb.tr_iff.mpr ⟨_, (map_iff_continuous.mp hf).comp hl, he,
    congrArg (Total.map f) h0, congrArg (Total.map f) h1⟩
theorem tr_pull {x y : Y} (ha : a.IsLocal) (f : C(Y, X))
    (h : ((TopSite.map f).pullSheets a).IsLocal) (g : (Path.Homotopic.Quotient) x y) :
    h.tr g = ha.tr (g.map f) := by
  induction g using Path.Homotopic.Quotient.ind with | mk g =>
  ext v
  obtain ⟨l, hl, he, h0, h1⟩ := h.tr_iff.mp (Eq.refl (h.tr (.mk g) v))
  refine (ha.tr_iff.mpr ?_).symm
  exact ⟨_, (Total.continuous_pullProj f).comp hl, fun t => congrArg f (he t),
    congrArg (Total.pullProj f) h0, congrArg (Total.pullProj f) h1⟩
theorem tr_global (ha : a.IsLocal) {s : ∀ x, A x} (hs : a.Global s)
    (g : (Path.Homotopic.Quotient) x y) : ha.tr g (s x) = s y := by
  induction g using Path.Homotopic.Quotient.ind with | mk g =>
  exact ha.tr_iff.mpr ⟨_, (global_iff_continuous.mp hs).comp g.continuous, fun _ => rfl,
    by rw [Function.comp_apply, g.source], by rw [Function.comp_apply, g.target]⟩
theorem tr_good (ha : a.IsLocal) {U : Opens X} {s : (TopSite X).Fam A U} (hs : a.Good s)
    (g : Path x y) (hg : ∀ t, g t ∈ U) (hx hy) : ha.tr (.mk g) (s x hx) = s y hy := by
  exact ha.tr_iff.mpr ⟨_, hs.continuous_graph.comp (g.continuous.subtype_mk hg), fun _ => rfl,
    congrArg (a.graph s) (show (⟨g 0, hg 0⟩ : U) = ⟨x, hx.down⟩ from Subtype.ext g.source),
    congrArg (a.graph s) (show (⟨g 1, hg 1⟩ : U) = ⟨y, hy.down⟩ from Subtype.ext g.target)⟩
theorem tr_of_fiber {Z : Type*} [TopologicalSpace Z] {p : Z → X} (hp : IsCoveringMap p)
    (g : (Path.Homotopic.Quotient) x y) (v : {z // p z = x}) :
    (isLocal_ofFiber hp).tr g v = hp.monodromy g v := by
  induction g using Path.Homotopic.Quotient.ind with | mk g =>
  apply ((isLocal_ofFiber hp).tr_iff).mpr
  refine ⟨_, (totalFiber hp.isLocalHomeomorph).symm.continuous.comp
    (hp.liftPath g v (g.source.trans v.prop.symm)).continuous,
    congr_fun (hp.liftPath_lifts ..), ?_, ?_⟩ <;>
    rw [Function.comp_apply, Homeomorph.symm_apply_eq]
  · exact hp.liftPath_zero ..
  · rfl
variable {ι : Type*} [Finite ι] {D : ι → X → Type*} {d : ∀ i, TopSheets (D i)}
  {C : X → Type*} {c : TopSheets C}
theorem tr_prod (ha : a.IsLocal) (hb : b.IsLocal) (g : (Path.Homotopic.Quotient) x y) :
    (ha.prod hb).tr g = (ha.tr g).prodCongr (hb.tr g) := by
  ext v : 1
  exact Prod.ext ((ha.prod hb).tr_map ha (map_fst a b) g v).symm
    ((ha.prod hb).tr_map hb (map_snd a b) g v).symm
theorem tr_pi (hd : ∀ i, (d i).IsLocal) (g : (Path.Homotopic.Quotient) x y) :
    (IsLocal.pi hd).tr g = Equiv.piCongrRight (fun i => (hd i).tr g) := by
  ext v i
  exact ((IsLocal.pi hd).tr_map (hd i) (map_eval d i) g v).symm
theorem tr_map₂ (ha : a.IsLocal) (hb : b.IsLocal) (hc : c.IsLocal)
    {f : ∀ r, A r → B r → C r} (hf : a.Map₂ b c f) (g : (Path.Homotopic.Quotient) x y) (v : A x) (w : B x) :
    hc.tr g (f x v w) = f y (ha.tr g v) (hb.tr g w) := by
  simpa [tr_prod ha hb] using (ha.prod hb).tr_map hc hf.uncurry g (v, w)
variable [∀ x, AddCommGroup (A x)] [hadd : a.Additive] in
def trAdd (ha : a.IsLocal) (g : (Path.Homotopic.Quotient) x y) : A x ≃+ A y :=
  ⟨ha.tr g, ha.tr_map₂ ha ha hadd.add g⟩
@[simp] theorem trAdd_toEquiv [∀ x, AddCommGroup (A x)] [a.Additive]
    (ha : a.IsLocal) (g : (Path.Homotopic.Quotient) x y) : (ha.trAdd g).toEquiv = ha.tr g := rfl
theorem tr_congr {a' : TopSheets A} (e : a = a') (ha : a.IsLocal) (ha' : a'.IsLocal)
    (g : (Path.Homotopic.Quotient) x y) : ha.tr g = ha'.tr g := by subst a'; rfl
variable [LocallyPathConnectedSpace X]
theorem good_of_tr (ha : a.IsLocal) {U : Opens X} {s : (TopSite X).Fam A U}
    (hs : ∀ (x y : X) (g : Path x y), (∀ t, g t ∈ U) → ∀ hx hy,
      ha.tr (.mk g) (s x hx) = s y hy) :
    a.Good s := by
  refine a.locality fun x hx => ?_
  obtain ⟨V, y, i, rfl, t, ht, eq⟩ := a.exists_good_over hx (s x hx)
  let W : Opens X := ⟨pathComponentIn (V : Set X) x, V.isOpen.pathComponentIn x⟩
  have e : W ≤ V := pathComponentIn_subset ..
  refine ⟨W, ⟨mem_pathComponentIn_self y.down⟩, (e.trans i.le).hom, rfl,
    (ht.res e.hom).congr fun z hz => ?_⟩
  obtain ⟨g, hg⟩ := hz.down
  rw [← ha.tr_good ht g hg y, eq, hs _ _ _ (fun t => i.le (hg t))]
theorem global_of_tr (ha : a.IsLocal) {s : ∀ x, A x}
    (hs : ∀ (x y : X) (g : (Path.Homotopic.Quotient) x y), ha.tr g (s x) = s y) :
    a.Global s :=
  fun _ => ha.good_of_tr fun x y _ _ _ _ => hs x y _
theorem map_of_tr (ha : a.IsLocal) (hb : b.IsLocal) {f : ∀ x, A x → B x}
    (hf : ∀ (x y : X) (g : (Path.Homotopic.Quotient) x y) v, hb.tr g (f x v) = f y (ha.tr g v)) :
    a.Map b f :=
  fun _ _ h => hb.good_of_tr fun x y g hg hx hy =>
    (hf x y _ _).trans (congrArg _ (ha.tr_good h g hg hx hy))
end IsLocal
end Sheets
namespace TopSite
variable {x y z : X}
def finitePath (g : (Path.Homotopic.Quotient) x y) : (TopSite X).FPath x y where
  test t := t.isLocal.tr g
  natural {s t} f v := s.isLocal.tr_map t.isLocal f.map g v
@[simp]
theorem finitePath_tr (g : (Path.Homotopic.Quotient) x y) (ha : a.Lisse) :
    (finitePath g).tr ha = ha.isLocal.tr g := by
  ext v
  apply (ha.model.equiv y).injective
  simp only [Site.FPath.tr, finitePath, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact ha.isLocal.tr_map _ ha.model.to_map g v
@[simp]
theorem finitePath_refl (x : X) : finitePath (.refl x) = .refl _ := by apply Site.FPath.ext; simp
@[simp]
theorem finitePath_symm (g : (Path.Homotopic.Quotient) x y) : finitePath g.symm = (finitePath g).symm := by apply Site.FPath.ext; simp
theorem finitePath_trans (g : (Path.Homotopic.Quotient) x y) (h : (Path.Homotopic.Quotient) y z) :
    finitePath (g.trans h) = (finitePath g).trans (finitePath h) := by apply Site.FPath.ext; simp
theorem send_finitePath (g : (Path.Homotopic.Quotient) x y) (f : C(X, Y)) :
    (map f).sendPath (finitePath g) = finitePath (g.map f) := by
  apply Site.FPath.ext
  intro _ _ hb
  erw [Geom.sendPath_tr, finitePath_tr, finitePath_tr]
  exact hb.isLocal.tr_pull f _ g
end TopSite
end OAI361461
end
end
end
section
section
noncomputable section
namespace OAI361461
open TopologicalSpace Filter Topology Function Set
namespace Analytic
theorem CManifold.slc (X : Type*) [TopologicalSpace X] [Plots X] [CManifold X] :
    StronglyLocallyContractibleSpace X :=
  .of_bases basis_contractible fun _ _ h => h.2.2
end Analytic
namespace Curves
universe u
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {x y z : X} {F : X → Type u} {F' : X → Type*}
namespace PathAction
def ofSheaf {f : TopSheets F} (h : f.IsLocal) : PathAction F where
  act := h.tr
  act_trans _ _ _ := by rw [h.tr_trans]; rfl
@[simp] theorem act_ofSheaf {f : TopSheets F} (h : f.IsLocal) (p : πpath x y) :
    (ofSheaf h).act p = h.tr p := rfl
def iso_ofSheaf {f : TopSheets F} (h : f.IsLocal) :
    (ofSheaf h).Iso (Covering.action h.covering) where
  e := Sheets.Total.fiberEquiv f
  commutes p a := (h.tr_eq p a).symm
theorem map_ofSheaf {f : TopSheets F} {f' : TopSheets F'}
    (h : f.IsLocal) (h' : f'.IsLocal) {g : ∀ x, F x → F' x} (hg : f.Map f' g) :
    (ofSheaf h).Map (ofSheaf h') g :=
  fun _ _ => h.tr_map h' hg
theorem map_ofSheaf_iff [LocallyPathConnectedSpace X]
    {f : TopSheets F} {f' : TopSheets F'}
    (h : f.IsLocal) (h' : f'.IsLocal) {g : ∀ x, F x → F' x} :
    (ofSheaf h).Map (ofSheaf h') g ↔ f.Map f' g :=
  ⟨fun k => h.map_of_tr h' (fun _ _ p => k p), map_ofSheaf h h'⟩
end PathAction
structure FrameAtlas (F : X → Type u) (I : Type*) where
  patch : I → Set X
  isOpen : ∀ i, IsOpen (patch i)
  covers : ∀ x, ∃ i, x ∈ patch i
  label : I → Type u
  val : ∀ i x, x ∈ patch i → (label i ≃ F x)
  compat : ∀ i j v w x hi hj, val i x hi v = val j x hj w →
    ∀ᶠ y in 𝓝 x, ∀ hi hj, val i y hi v = val j y hj w
namespace FrameAtlas
variable {I : Type*} (A : FrameAtlas F I)
def patchOpen (i : I) : Opens X := ⟨A.patch i, A.isOpen i⟩
def basis : Sheets.Basis (S := TopSite X) F where
  Basic {U} s := ∃ (i : I) (v : A.label i) (h : U ≤ A.patchOpen i),
    s = fun x hx => A.val i x (h hx.down) v
  res f := by
    rintro _ ⟨i, v, h, rfl⟩
    exact ⟨i, v, f.le.trans h, rfl⟩
  exists_basic {x} f := by
    obtain ⟨i, h⟩ := A.covers x
    obtain ⟨v, rfl⟩ := (A.val i x h).surjective f
    exact ⟨A.patchOpen i, ⟨h⟩, _, ⟨i, v, le_rfl, rfl⟩, rfl⟩
  local_eq {U} := by
    rintro _ _ ⟨i, v, h, rfl⟩ ⟨j, w, k, rfl⟩ x hx e
    obtain ⟨V, hV, p⟩ := TopSite.exists_open_forall (A.compat i j v w x _ _ e)
    exact ⟨U ⊓ V, ⟨hx.down, hV⟩, inf_le_left.hom, rfl,
      fun y hy => p y hy.down.2 _ _⟩
def sheaf : TopSheets F := A.basis.generate
def frame (i : I) : A.sheaf.Frame (A.patchOpen i) (A.label i) where
  equiv x h := A.val i x h.down
  good v := A.basis.good ⟨i, v, le_rfl, rfl⟩
theorem isLocal : A.sheaf.IsLocal := .of_frames (fun x => by
  obtain ⟨i, h⟩ := A.covers x
  exact ⟨A.patchOpen i, ⟨h⟩, _, ⟨A.frame i⟩⟩)
def action : PathAction F := .ofSheaf A.isLocal
theorem act_val (i : I) (p : Path x y) (hp : range p ⊆ A.patch i) (v : A.label i) :
    A.action.act (.mk p) (A.val i x (hp p.source_mem_range) v) =
      A.val i y (hp p.target_mem_range) v :=
  A.isLocal.tr_good ((A.frame i).good v) p (fun _ => hp (mem_range_self _))
    ⟨hp p.source_mem_range⟩ ⟨hp p.target_mem_range⟩
theorem action_unique (T : PathAction F)
    (h : ∀ i x y (p : Path x y) (hp : range p ⊆ A.patch i) v,
      T.act (.mk p) (A.val i x (hp p.source_mem_range) v) =
        A.val i y (hp p.target_mem_range) v) : A.action = T := by
  have : ∀ x y (p : πpath x y) a, A.action.act p a = T.act p a := by
    apply path_induction
    · intro x y z p q hp hq a
      rw [PathAction.act_trans, hq, hp, PathAction.act_trans]
    · intro x
      obtain ⟨i, hx⟩ := A.covers x
      refine ⟨_, (A.isOpen i).mem_nhds hx, ?_⟩
      intro y z p hp a
      obtain ⟨v, rfl⟩ := (A.val i y (hp p.source_mem_range)).surjective a
      rw [A.act_val i p hp, h i y z p hp]
  apply PathAction.ext; funext x y p; exact Equiv.ext (this x y p)
end FrameAtlas
namespace PathAction
variable (T : PathAction F)
def Trivializes (s : Set X) (x : X) (e : ∀ y ∈ s, F x ≃ F y) : Prop :=
  ∀ y z (p : Path y z) (hp : range p ⊆ s) a,
    T.act (.mk p) (e y (hp p.source_mem_range) a) = e z (hp p.target_mem_range) a
theorem exists_trivializes {s : Set X} (hs : IsSimplyConnected s) (hx : x ∈ s) :
    ∃ e, T.Trivializes s x e := by
  choose p hp using hs.isPathConnected.joinedIn x hx
  refine ⟨fun y hy => T.act (.mk (p y hy)), ?_⟩
  intro y z q hq a
  rw [← T.act_trans, ← Path.Homotopic.Quotient.mk_trans]
  have eq := @path_class_eq _ _ s hs x z ((p y (hq q.source_mem_range)).trans q)
    (p z (hq q.target_mem_range)) (by
      rw [Path.trans_range]
      exact union_subset (range_subset_iff.mpr (hp _ _)) hq)
    (range_subset_iff.mpr (hp _ _))
  rw [eq]
def LocallyTrivial : Prop :=
  ∀ x, ∃ s, IsOpen s ∧ x ∈ s ∧ ∃ e, T.Trivializes s x e
theorem locallyTrivial [StronglyLocallyContractibleSpace X] : T.LocallyTrivial := by
  intro x
  obtain ⟨s, ⟨hs, h⟩, -⟩ := (contractible_basis x).mem_iff.mp univ_mem
  obtain ⟨e, he⟩ := T.exists_trivializes (by change SimplyConnectedSpace s; infer_instance)
    (mem_of_mem_nhds hs)
  exact ⟨interior s, isOpen_interior, mem_interior_iff_mem_nhds.mpr hs,
    fun y hy => e y (interior_subset hy), fun y z p hp => he _ _ p (hp.trans interior_subset)⟩
theorem LocallyTrivial.realize [LocallyPathConnectedSpace X] {T : PathAction F}
    (h : T.LocallyTrivial) : ∃ (f : TopSheets F) (hf : f.IsLocal), ofSheaf hf = T := by
  choose p po pc e he using h
  let A : FrameAtlas F X := {
    patch := p
    isOpen := po
    covers x := ⟨x, pc x⟩
    label := F
    val := e
    compat := by
      intro i j a b x hi hj eq
      have nh : pathComponentIn (p i ∩ p j) x ∈ 𝓝 x :=
        (((po i).inter (po j)).pathComponentIn x).mem_nhds
          (mem_pathComponentIn_self ⟨hi, hj⟩)
      filter_upwards [nh] with y hy
      intro hi' hj'
      obtain ⟨q, hq⟩ := hy
      rw [← he i x y q (range_subset_iff.mpr (fun t => (hq t).1)),
        ← he j x y q (range_subset_iff.mpr (fun t => (hq t).2)), eq] }
  exact ⟨_, A.isLocal, A.action_unique T he⟩
theorem locallyTrivial_ofSheaf {f : TopSheets F} (h : f.IsLocal) :
    (ofSheaf h).LocallyTrivial := by
  intro x
  obtain ⟨U, hx, e, -⟩ := h.frame x
  exact ⟨U, U.isOpen, hx.down, fun y hy => e y ⟨hy⟩, fun _ _ p hp a =>
    h.tr_good (e.good a) p (fun _ => hp (mem_range_self _)) _ _⟩
theorem unique_ofSheaf [LocallyPathConnectedSpace X] {f f' : TopSheets F}
    (h : f.IsLocal) (h' : f'.IsLocal) (he : ofSheaf h = ofSheaf h') : f = f' := by
  have m₁ : f.Map f' (fun _ => id) := (map_ofSheaf_iff h h').mp
    (by rw [he]; intro _ _ _ _; rfl)
  have m₂ : f'.Map f (fun _ => id) := (map_ofSheaf_iff h' h).mp
    (by rw [he]; intro _ _ _ _; rfl)
  exact Sheets.ext fun _ _ => ⟨fun hs => m₁ hs, fun hs => m₂ hs⟩
variable [StronglyLocallyContractibleSpace X]
theorem exists_isLocal : ∃ (f : TopSheets F) (hf : f.IsLocal), ofSheaf hf = T :=
  T.locallyTrivial.realize
def sheafEquiv : PathAction F ≃ {f : TopSheets F // f.IsLocal} :=
  .symm (Equiv.ofBijective (fun f => ofSheaf f.property)
    ⟨fun _ _ h => Subtype.ext (unique_ofSheaf _ _ h), fun T => by
      obtain ⟨_, h, rfl⟩ := T.exists_isLocal
      exact ⟨⟨_, h⟩, rfl⟩⟩)
theorem exists_covering :
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → X) (hp : IsCoveringMap p),
      Nonempty (T.Iso (Covering.action hp)) := by
  obtain ⟨_, h, rfl⟩ := T.exists_isLocal
  exact ⟨_, _, _, _, ⟨iso_ofSheaf h⟩⟩
theorem exists_lisse [∀ x, Finite (F x)] :
    ∃ (f : TopSheets F) (hf : f.Lisse), ofSheaf hf.isLocal = T := by
  obtain ⟨_, h, rfl⟩ := T.exists_isLocal
  exact ⟨_, ⟨h, inferInstance⟩, rfl⟩
theorem exists_finCovering {F : X → Type} [∀ x, Finite (F x)] (T : PathAction F) :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : E → X) (hp : FinCovering p),
      Nonempty (T.Iso (Covering.action hp.covering)) := by
  obtain ⟨E, t, p, h, ⟨i⟩⟩ := T.exists_covering
  exact ⟨E, t, p, ⟨h, fun x => Finite.of_equiv _ (i.e x)⟩, ⟨i⟩⟩
end PathAction
namespace ProPath
open PathAction
def sitePath (p : ProPath x y) : (TopSite X).FPath x y where
  test t := (ofSheaf t.isLocal).proAct p
  natural f := (map_ofSheaf _ _ f.map).proAct p
@[simp] theorem sitePath_of (γ : πpath x y) :
    (of γ).sitePath = TopSite.finitePath γ := by
  exact Site.FPath.test_ext fun t => (ofSheaf t.isLocal).proAct_of γ
theorem continuous_sitePath : Continuous (sitePath (x := x) (y := y)) :=
  Site.FPath.continuous_of_test fun t => (ofSheaf t.isLocal).isLocallyConstant_proAct
@[simp] theorem sitePath_trans (p : ProPath x y) (q : ProPath y z) :
    (p.trans q).sitePath = p.sitePath.trans q.sitePath :=
  Site.FPath.test_ext fun t => Equiv.ext ((ofSheaf t.isLocal).proAct_trans p q)
@[simp] theorem sitePath_refl (x : X) : (refl x).sitePath = Site.FPath.refl (S := TopSite X) x := by
  rw [←of_refl, sitePath_of, TopSite.finitePath_refl]
@[simp] theorem sitePath_symm (p : ProPath x y) :
    p.symm.sitePath = p.sitePath.symm :=
  Site.FPath.test_ext fun t => (ofSheaf t.isLocal).proAct_symm p
theorem sitePath_map (p : ProPath x y) (f : C(X, Y)) :
    (p.map f).sitePath = (TopSite.map f).sendPath p.sitePath := by
  induction p using ProPath.induction
  · exact isClosed_eq (continuous_sitePath.comp (continuous_map f))
      ((TopSite.map f).continuous_sendPath.comp continuous_sitePath)
  · rw [map_of, sitePath_of, sitePath_of, TopSite.send_finitePath]
theorem sitePath_tr {F : X → Type} {f : TopSheets F} (h : f.Lisse) (p : ProPath x y) :
    letI := h.finite
    p.sitePath.tr h = (ofSheaf h.isLocal).proAct p := by
  let := h.finite
  let : TopologicalSpace (F x ≃ F y) := ⊥
  have : DiscreteTopology (F x ≃ F y) := ⟨rfl⟩
  induction p using ProPath.induction
  · exact isClosed_eq ((Site.FPath.locallyConstant_tr h).continuous.comp continuous_sitePath)
      (ofSheaf h.isLocal).isLocallyConstant_proAct.continuous
  · rw [sitePath_of, TopSite.finitePath_tr, proAct_of]; rfl
theorem sitePath_injective [StronglyLocallyContractibleSpace X] :
    Injective (sitePath (x := x) (y := y)) := by
  intro p q eq
  apply ProPath.ext
  intro A _ T a
  obtain ⟨_, h, rfl⟩ := T.exists_lisse
  rw [← sitePath_tr h, ← sitePath_tr h, eq]
end ProPath
end Curves
namespace TopSite
open Curves
variable {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X] {x y : X}
theorem exists_path_tr {F : X → Type*} {f : TopSheets F} (h : f.Lisse)
    (g : (TopSite X).FPath x y) (a : F x) :
    ∃ p : πpath x y, h.isLocal.tr p a = g.tr h a := by
  let orbit z b := ∃ p : πpath x z, h.isLocal.tr p a = b
  have stable {z w : X} (p : πpath z w) {b} (hb : orbit z b) :
      orbit w (h.isLocal.tr p b) := by
    obtain ⟨q, rfl⟩ := hb
    exact ⟨q.trans p, by rw [h.isLocal.tr_trans, Equiv.trans_apply]⟩
  have c := Sheets.lisse_const (TopSite X) Prop
  have m : f.Map (Sheets.const _ Prop) orbit := by
    apply h.isLocal.map_of_tr c.isLocal
    intro z w p b
    rw [c.isLocal.tr_global (Sheets.global_const _ (orbit z b))]
    exact propext ⟨stable p, fun hb => by simpa using stable p.symm hb⟩
  change orbit y (g.tr h a)
  rw [← g.tr_map h c m, Site.FPath.tr_const, Equiv.refl_apply]
  exact ⟨.refl _, by simp⟩
theorem denseRange_finitePath :
    DenseRange (finitePath (x := x) (y := y)) := by
  intro g
  rw [mem_closure_iff_nhds]
  intro U h
  obtain ⟨t, v, k⟩ := g.nhds_basis h
  obtain ⟨p, hp⟩ := exists_path_tr t.lisse g v
  exact ⟨_, k _ (by rw [finitePath_tr, hp]), p, rfl⟩
end TopSite
namespace Curves.ProPath
variable {X : Type} [TopologicalSpace X] {x y : X}
theorem sitePath_surjective [LocallyPathConnectedSpace X] :
    Surjective (sitePath (x := x) (y := y)) := by
  intro g
  exact closure_minimal (s := range TopSite.finitePath)
    (by rintro _ ⟨p, rfl⟩; exact ⟨_, sitePath_of p⟩)
    (isCompact_range continuous_sitePath).isClosed (TopSite.denseRange_finitePath g)
variable [StronglyLocallyContractibleSpace X]
def siteEquiv (x y : X) : ProPath x y ≃ₜ (TopSite X).FPath x y :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _
    ⟨sitePath_injective, sitePath_surjective⟩) continuous_sitePath
@[simp] theorem siteEquiv_apply (p : ProPath x y) :
    siteEquiv x y p = p.sitePath := rfl
end Curves.ProPath
end OAI361461
end
end
end
section
section
noncomputable section
open Function Set Topology
namespace OAI361461.Curves
namespace Bipartite
variable {X A B : Type} [TopologicalSpace X]
structure Parts (U : Set X) (A : Type) where
  part : A → Set X
  open_part : ∀ i, IsOpen (part i)
  contractible : ∀ i, ContractibleSpace (part i)
  unique : ∀ {x i j}, x ∈ part i → x ∈ part j → i = j
  union : ⋃ i, part i = U
namespace Parts
variable {U : Set X} (P : Parts U A)
include P in
theorem isOpen : IsOpen U := P.union ▸ isOpen_iUnion P.open_part
theorem path (i) : IsPathConnected (P.part i) :=
  have := P.contractible i
  isPathConnected_iff_pathConnectedSpace.mpr inferInstance
lemma sub (i) : P.part i ⊆ U :=
  fun _ h => P.union.le (mem_iUnion.mpr ⟨_, h⟩)
lemma exists_mem {x} (hx : x ∈ U) : ∃ i, x ∈ P.part i :=
  mem_iUnion.mp (P.union.ge hx)
def idx {x} (hx : x ∈ U) : A := (P.exists_mem hx).choose
lemma idx_mem {x} (hx : x ∈ U) : x ∈ P.part (P.idx hx) :=
  (P.exists_mem hx).choose_spec
lemma contains {s : Set X} (hs : IsPreconnected s) (sub : s ⊆ U)
    {x i} (hx : x ∈ s) (hi : x ∈ P.part i) : s ⊆ P.part i := by
  have := Subtype.preconnectedSpace hs
  have h : IsLocallyConstant (fun y : s => P.idx (sub y.property)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    filter_upwards [continuous_subtype_val.continuousAt
      ((P.open_part _).mem_nhds (P.idx_mem (sub y.property)))] with z hz
    exact P.unique (P.idx_mem _) hz
  intro y hy
  rw [← P.unique (P.idx_mem (sub hx)) hi,
    show P.idx (sub hx) = P.idx (sub hy) from h.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩]
  exact P.idx_mem _
open Classical in
def piece {G : Type} (f : A → X → G) (g : X → G) : X → G :=
  fun x => if h : x ∈ U then f (P.idx h) x else g x
lemma piece_apply {G : Type} (f : A → X → G) (g : X → G) {x i} (hx : x ∈ P.part i) :
    P.piece f g x = f i x := by
  rw [piece, dif_pos (P.sub i hx), P.unique (P.idx_mem (P.sub i hx)) hx]
end Parts
section Tree
variable {V E : Type} (l r : E → V)
def Joins (T : Set E) (s : Set V) : Prop :=
  ∀ P : V → Prop, (∀ e ∈ T, P (l e) ↔ P (r e)) → ∀ a ∈ s, ∀ b ∈ s, P a → P b
def Sync (T : Set E) : Prop :=
  ∀ {G : Type} [Nonempty G] (f : E → Equiv.Perm G),
    ∃ g : V → G, ∀ e ∈ T, f e (g (l e)) = g (r e)
structure Tree (T : Set E) : Prop where
  joins : Joins l r T univ
  sync : Sync l r T
variable {l r}
private structure Partial (l r : E → V) (T : Set E) (s : Set V) : Prop where
  ends : ∀ e ∈ T, l e ∈ s ∧ r e ∈ s
  joins : Joins l r T s
  sync : Sync l r T
  card : T.ncard + 1 = s.ncard
  ne : s.Nonempty
private lemma Partial.flip {T : Set E} {s : Set V} (h : Partial l r T s) :
    Partial r l T s where
  ends e he := (h.ends e he).symm
  joins P hp := h.joins P fun e he => (hp e he).symm
  sync := by
    intro G _ f
    obtain ⟨g, hg⟩ := h.sync (fun e => (f e).symm)
    exact ⟨g, fun e he => by rw [← hg e he, Equiv.apply_symm_apply]⟩
  card := h.card
  ne := h.ne
variable [Finite V] [Finite E]
private lemma Partial.step {T : Set E} {s : Set V} (h : Partial l r T s)
    {e} (hl : l e ∈ s) (hr : r e ∉ s) : Partial l r (insert e T) (insert (r e) s) where
  ends := by
    rintro d (rfl|hd)
    · exact ⟨.inr hl, .inl rfl⟩
    · exact ⟨.inr (h.ends d hd).1, .inr (h.ends d hd).2⟩
  joins := by
    intro P hp
    have j := h.joins P fun d hd => hp d (.inr hd)
    have k : ∀ x ∈ insert (r e) s, P (l e) ↔ P x := by
      rintro x (rfl|hx)
      · exact hp e (.inl rfl)
      · exact ⟨j _ hl _ hx, j _ hx _ hl⟩
    exact fun a ha b hb => ((k a ha).symm.trans (k b hb)).mp
  ne := insert_nonempty ..
  card := by
    rw [ncard_insert_of_notMem hr, ncard_insert_of_notMem
      (show e ∉ T from fun he => hr (h.ends e he).2), h.card]
  sync := by
    classical
    intro G _ f
    obtain ⟨g, hg⟩ := h.sync f
    refine ⟨fun v => if v ∈ s then g v else f e (g (l e)), ?_⟩
    rintro d (rfl|hd) <;> dsimp only
    · rw [if_pos hl, if_neg hr]
    · rw [if_pos (h.ends d hd).1, if_pos (h.ends d hd).2, hg d hd]
lemma exists_tree [Nonempty V] (connected : Joins l r univ univ) :
    ∃ T, Tree l r T ∧ Nat.card T + 1 = Nat.card V := by
  let S := {s | ∃ T, Partial l r T s}
  have ne : S.Nonempty := by
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    refine ⟨{v}, ∅, ⟨by simp, by simp [Joins], ?_, by simp, singleton_nonempty v⟩⟩
    intro G _ f
    exact ⟨fun _ => Classical.ofNonempty, by simp⟩
  obtain ⟨s, ⟨T, h⟩, max⟩ := S.toFinite.exists_maximal ne
  have edge (e) : l e ∈ s ↔ r e ∈ s := by
    constructor <;> intro hl <;> by_contra hr
    · exact hr (max ⟨_, h.step hl hr⟩ (subset_insert ..) (.inl rfl))
    · exact hr (max ⟨_, (h.flip.step hl hr).flip⟩ (subset_insert ..) (.inl rfl))
  obtain ⟨v, hv⟩ := h.ne
  obtain rfl : s = univ := eq_univ_of_forall fun b =>
    connected _ (fun e _ => edge e) v trivial b trivial hv
  exact ⟨T, ⟨h.joins, h.sync⟩, by simpa using h.card⟩
end Tree
structure Trace (X G : Type) [TopologicalSpace X] [Group G] where
  val {x y : X} : πpath x y → G
  mul {x y z : X} (p : πpath x y) (q : πpath y z) :
    val (p.trans q) = val q * val p
variable {G : Type} [Group G]
namespace Trace
variable (t : Trace X G)
lemma refl (x : X) : t.val (.refl x) = 1 := by
  have := t.mul (.refl x) (.refl x)
  simpa using this.symm
lemma inv {x y} (p : πpath x y) : t.val p.symm = (t.val p)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← mul]; simp [refl])
def Flat (U : Set X) (c : X → G) : Prop :=
  ∀ ⦃x y⦄ (p : Path x y), range p ⊆ U → t.val (.mk p) * c x = c y
lemma exists_flat {U : Set X} (hu : IsSimplyConnected U) : ∃ c, t.Flat U c := by
  classical
  obtain ⟨o, ho⟩ := hu.isPathConnected.nonempty
  choose p hp using fun x => hu.isPathConnected.joinedIn _ ho x
  refine ⟨fun x => if hx : x ∈ U then t.val (.mk (p x hx)) else 1, ?_⟩
  intro x y q hq
  dsimp only
  rw [dif_pos (hq q.source_mem_range), dif_pos (hq q.target_mem_range), ← mul,
    ← Path.Homotopic.Quotient.mk_trans]
  exact congrArg _ (path_class_eq hu
    (by rw [Path.trans_range]; exact union_subset (range_subset_iff.mpr (hp _ _)) hq)
    (range_subset_iff.mpr (hp _ _)))
lemma exists_faithful [PathConnectedSpace X] (o : X) :
    ∃ t : Trace X (FundamentalGroup X o), ∀ x y, Injective (t.val (x := x) (y := y)) := by
  let p x : πpath o x := .mk (PathConnectedSpace.somePath o x)
  refine ⟨⟨fun {x y} q => ((p x).trans q).trans (p y).symm, ?_⟩, ?_⟩
  · intro x y z a b
    change _ = Path.Homotopic.Quotient.trans _ _
    simp [Path.Homotopic.Quotient.trans_assoc]
  · intro x y a b h
    have := congrArg (fun g => ((p x).symm.trans g).trans (p y)) h
    simpa [Path.Homotopic.Quotient.trans_assoc] using this
lemma from_frames {U V : Set X} (ou : IsOpen U) (ov : IsOpen V) (cover : ∀ x, x ∈ U ∨ x ∈ V)
    (w : X → G) (hw : ∀ x ∈ U ∩ V, ∀ᶠ y in 𝓝 x, w y = w x) :
    ∃ t : Trace X G, t.Flat U (fun _ => 1) ∧ t.Flat V w := by
  let h : Bool → X → G := fun b => if b then w else fun _ => 1
  let a : FrameAtlas (fun _ : X => G) Bool :=
    { patch := fun b => if b then V else U
      isOpen := fun | true => ov | false => ou
      covers := fun x => (cover x).elim (fun m => ⟨false, m⟩) (fun m => ⟨true, m⟩)
      label := fun _ => G
      val := fun b x _ => Equiv.mulLeft (h b x)
      compat := by
        intro i j r s x m n e
        by_cases eq : i = j
        · subst j
          cases (Equiv.mulLeft _).injective e
          exact Filter.Eventually.of_forall fun _ _ _ => rfl
        have hx : x ∈ U ∩ V := by cases i <;> cases j <;> grind
        filter_upwards [hw x hx] with y hy _ _
        have g (b) : h b y = h b x := by cases b <;> simp [h, hy]
        rw [g, g]
        exact e }
  have loc (i) {x y} (p : Path x y) (hp : range p ⊆ a.patch i) (r) :
      a.action.act (.mk p) (h i x * r) = h i y * r :=
    a.act_val i p hp r
  have right : ∀ x y (p : πpath x y) (r s),
      a.action.act p r * s = a.action.act p (r*s) := by
    apply path_induction
    · intro x y z p q hp hq r s
      rw [PathAction.act_trans, hq, hp, PathAction.act_trans]
    · intro x
      obtain ⟨i, hi⟩ := a.covers x
      refine ⟨_, (a.isOpen i).mem_nhds hi, fun y z p hp r s => ?_⟩
      rw [← mul_inv_cancel_left (h i y) r, loc i p hp, mul_assoc (h i y), loc i p hp, mul_assoc]
  let t : Trace X G := ⟨fun p => a.action.act p 1,
    fun p q => by rw [PathAction.act_trans, right, one_mul]⟩
  have flat (i) : t.Flat (a.patch i) (h i) := by
    intro x y p hp
    change a.action.act _ 1 * _ = _
    rw [right, one_mul]
    simpa only [mul_one] using loc i p hp 1
  exact ⟨t, flat false, flat true⟩
end Trace
structure Split (U V : Set X) (A B E : Type) where
  cover : ∀ x, x ∈ U ∨ x ∈ V
  left : Parts U A
  right : Parts V B
  band : Parts (U ∩ V) E
namespace Split
variable {U V : Set X} {E : Type} (D : Split U V A B E)
def patch : A ⊕ B → Set X := Sum.elim D.left.part D.right.part
lemma open_patch (i) : IsOpen (D.patch i) := by
  cases i
  · exact D.left.open_part _
  · exact D.right.open_part _
lemma covers_patch (x : X) : ∃ i, x ∈ D.patch i := by
  cases D.cover x with
  | inl m => exact ⟨.inl _, D.left.idx_mem m⟩
  | inr m => exact ⟨.inr _, D.right.idx_mem m⟩
lemma patch_sc (i) : IsSimplyConnected (D.patch i) := by
  have : ContractibleSpace (D.patch i) := by
    cases i
    · exact D.left.contractible _
    · exact D.right.contractible _
  exact inferInstanceAs (SimplyConnectedSpace _)
def point (e) : D.band.part e := Classical.choice (D.band.path e).nonempty.to_subtype
def l (e : E) : A ⊕ B := .inl (D.left.idx (D.band.sub _ (D.point e).property).1)
def r (e : E) : A ⊕ B := .inr (D.right.idx (D.band.sub _ (D.point e).property).2)
lemma band_left (e) : D.band.part e ⊆ D.patch (D.l e) :=
  D.left.contains (D.band.path e).isConnected.isPreconnected
    (fun _ h => (D.band.sub e h).1) (D.point e).property (D.left.idx_mem _)
lemma band_right (e) : D.band.part e ⊆ D.patch (D.r e) :=
  D.right.contains (D.band.path e).isConnected.isPreconnected
    (fun _ h => (D.band.sub e h).2) (D.point e).property (D.right.idx_mem _)
lemma agree {x : X} {Z : Type} {f : A ⊕ B → Z}
    (hf : ∀ e, x ∈ D.band.part e → f (D.l e) = f (D.r e))
    {i j} (hi : x ∈ D.patch i) (hj : x ∈ D.patch j) :
    f i = f j := by
  have lr {a b} (ha : x ∈ D.left.part a) (hb : x ∈ D.right.part b) :
      f (.inl a) = f (.inr b) := by
    obtain ⟨e, he⟩ := D.band.exists_mem ⟨D.left.sub _ ha, D.right.sub _ hb⟩
    rw [D.left.unique ha (D.band_left e he), D.right.unique hb (D.band_right e he)]
    exact hf e he
  cases i <;> cases j
  · rw [D.left.unique hi hj]
  · exact lr hi hj
  · exact (lr hj hi).symm
  · rw [D.right.unique hi hj]
def vertex (x : X) : A ⊕ B := (D.covers_patch x).choose
lemma vertex_mem (x) : x ∈ D.patch (D.vertex x) := (D.covers_patch x).choose_spec
lemma joins [PreconnectedSpace X] : Joins D.l D.r univ univ := by
  intro P h i _ j _
  have a {x k} (mx : x ∈ D.patch k) : P (D.vertex x) = P k :=
    D.agree (fun e _ => propext (h e trivial)) (D.vertex_mem x) mx
  have lc : IsLocallyConstant (P ∘ D.vertex) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(D.open_patch _).mem_nhds (D.vertex_mem x)] with y hy using a hy
  obtain ⟨x, hx⟩ := (D.patch_sc i).isPathConnected.nonempty
  obtain ⟨y, hy⟩ := (D.patch_sc j).isPathConnected.nonempty
  rw [← a hx, ← a hy]
  exact Eq.mp (lc.apply_eq_of_preconnectedSpace x y)
structure Frames (t : Trace X G) (s : E → G) (f : A ⊕ B → X → G) : Prop where
  flat (i) : t.Flat (D.patch i) (f i)
  transition (e) {x} : x ∈ D.band.part e → f (D.r e) x * s e = f (D.l e) x
lemma exists_frames (t : Trace X G) : ∃ s f, D.Frames t s f := by
  choose f hf using fun i => t.exists_flat (D.patch_sc i)
  refine ⟨fun e => (f (D.r e) (D.point e))⁻¹ * f (D.l e) (D.point e), f, hf, ?_⟩
  intro e x hx
  obtain ⟨p, hp⟩ := (D.band.path e).joinedIn _ (D.point e).property _ hx
  rw [← hf _ p (range_subset_iff.mpr fun z => D.band_left e (hp z)),
    ← hf _ p (range_subset_iff.mpr fun z => D.band_right e (hp z)),
    mul_assoc, mul_inv_cancel_left]
variable {T : Set E}
lemma normalized_frames (tree : Tree D.l D.r T) (t : Trace X G) :
    ∃ s f, D.Frames t s f ∧ ∀ e ∈ T, s e = 1 := by
  obtain ⟨s, f, h⟩ := D.exists_frames t
  obtain ⟨g, hg⟩ := tree.sync (fun e => Equiv.mulLeft (s e))
  refine ⟨fun e => (g (D.r e))⁻¹ * (s e * g (D.l e)), fun i x => f i x * g i,
    ⟨?_, ?_⟩, ?_⟩
  · intro i x y p hp
    dsimp only; rw [← mul_assoc, h.flat i p hp]
  · intro e x hx
    rw [mul_assoc, mul_inv_cancel_left, ← mul_assoc, h.transition e hx]
  · intro e he
    dsimp only
    rw [show s e * g (D.l e) = g (D.r e) from hg e he, inv_mul_cancel]
def rightFrame (s : E → G) : X → G :=
  D.band.piece (fun e _ => (s e)⁻¹) (fun _ => 1)
lemma rightFrame_apply (s : E → G) {x e} (hx : x ∈ D.band.part e) :
    D.rightFrame s x = (s e)⁻¹ :=
  D.band.piece_apply _ _ hx
lemma trace_of_label (s : E → G) :
    ∃ t : Trace X G,
      t.Flat U (fun _ => 1) ∧ t.Flat V (D.rightFrame s) ∧ ∃ f, D.Frames t s f := by
  obtain ⟨t, tu, tv⟩ := Trace.from_frames D.left.isOpen D.right.isOpen D.cover (D.rightFrame s) (by
    intro x hx
    obtain ⟨e, he⟩ := D.band.exists_mem hx
    filter_upwards [(D.band.open_part e).mem_nhds he] with y hy
    rw [D.rightFrame_apply s hy, D.rightFrame_apply s he])
  refine ⟨t, tu, tv, Sum.elim (fun _ _ => 1) (fun _ => D.rightFrame s), ?_, ?_⟩
  · rintro (a|b) x y p hp
    · exact tu p (hp.trans (D.left.sub _))
    · exact tv p (hp.trans (D.right.sub _))
  · intro e x hx
    change D.rightFrame s x * s e = 1
    rw [D.rightFrame_apply s hx, inv_mul_cancel]
variable {D} {t : Trace X G} {s : E → G} {f : A ⊕ B → X → G}
lemma Frames.surj (h : D.Frames t s f) (tree : Tree D.l D.r T) (ht : ∀ e ∈ T, s e = 1)
    (gen : Subgroup.closure (range s) = ⊤)
    (x y : X) : Surjective (t.val (x := x) (y := y)) := by
  let P i z g := ∃ p : πpath x z, t.val p = f i z * g
  let V i g := ∀ z ∈ D.patch i, P i z g
  have step {i z g} (hz : z ∈ D.patch i) : V i g ↔ P i z g := by
    refine ⟨fun hv => hv z hz, ?_⟩
    rintro ⟨p, hp⟩ z' hz'
    obtain ⟨q, hq⟩ := (D.patch_sc i).isPathConnected.joinedIn _ hz _ hz'
    refine ⟨p.trans (.mk q), ?_⟩
    rw [t.mul, hp, ← mul_assoc, h.flat i q (range_subset_iff.mpr hq)]
  have edge e g : V (D.l e) g ↔ V (D.r e) (s e * g) := by
    rw [step (D.band_left _ (D.point e).property), step (D.band_right _ (D.point e).property)]
    unfold P
    rw [← mul_assoc, h.transition e (D.point e).property]
  have same i j g : V i g ↔ V j g := by
    have a := tree.joins (fun i => V i g) (fun e he => by
      simpa [ht e he] using edge e g)
    exact ⟨a i trivial j trivial, a j trivial i trivial⟩
  obtain ⟨i, hi⟩ := D.covers_patch x
  obtain ⟨j, hj⟩ := D.covers_patch y
  have trans (a : G) : ∀ g, V i g ↔ V i (a * g) := by
    have ma : a ∈ Subgroup.closure (range s) := gen ▸ Subgroup.mem_top _
    induction ma using Subgroup.closure_induction with
    | mem _ m =>
      obtain ⟨e, rfl⟩ := m
      exact fun g => (same i _ _).trans ((edge e g).trans (same _ i _))
    | one => simp
    | mul a b _ _ ha hb => intro g; rw [mul_assoc, ← ha, ← hb]
    | inv a _ ha => intro g; simpa using (ha (a⁻¹ * g)).symm
  have full (g) : V j g := by
    rw [same j i, trans ((f i x)⁻¹ * g⁻¹), inv_mul_cancel_right, step hi]
    exact ⟨.refl x, by rw [t.refl, mul_inv_cancel]⟩
  intro a
  obtain ⟨p, hp⟩ := full ((f j y)⁻¹ * a) y hj
  exact ⟨p, hp.trans (mul_inv_cancel_left _ _)⟩
lemma Frames.factor (h : D.Frames t s f)
    {H : Type} [Group H] {t' : Trace X H} {f' : A ⊕ B → X → H} {s' : E → H}
    (h' : D.Frames t' s' f')
    (φ : G →* H) (he : ∀ e, φ (s e) = s' e) :
    ∃ g : X → H, ∀ x y (p : πpath x y), t'.val p * g x = g y * φ (t.val p) := by
  let c i x := f' i x * (φ (f i x))⁻¹
  let g x := c (D.vertex x) x
  have hg {i x} (hx : x ∈ D.patch i) : g x = c i x := by
    refine D.agree (f := fun j => c j x) ?_ (D.vertex_mem x) hx
    intro e he'
    unfold c
    rw [← h.transition e he', ← h'.transition e he', map_mul, he,
      mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  refine ⟨g, path_induction _ ?_ ?_⟩
  · intro x y z p q hp hq
    rw [t'.mul, t.mul, map_mul, mul_assoc, hp, ← mul_assoc, hq, mul_assoc]
  · intro x
    obtain ⟨i, hi⟩ := D.covers_patch x
    refine ⟨_, (D.open_patch i).mem_nhds hi, fun w y p hp => ?_⟩
    rw [hg (hp p.source_mem_range), hg (hp p.target_mem_range)]
    unfold c
    rw [← mul_assoc, h'.flat i p hp, ← h.flat i p hp, map_mul, mul_inv_rev, mul_assoc,
      inv_mul_cancel_right]
variable {α : Type}
open Classical in
def canonical (lab : ↥(Tᶜ) ≃ α) (e : E) : FreeGroup α :=
  if he : e ∈ Tᶜ then FreeGroup.of (lab ⟨e, he⟩) else 1
lemma tree_basis (tree : Tree D.l D.r T) (lab : ↥(Tᶜ) ≃ α) :
    ∃ b : PathBasis X α,
      (∀ {x y} (p : Path x y), range p ⊆ U → b.equiv (.mk p) = 1) ∧
      (∀ {e e' x y} (p : Path x y), range p ⊆ V →
        x ∈ D.band.part e → y ∈ D.band.part e' →
        b.equiv (.mk p) = (canonical lab e')⁻¹ * canonical lab e) := by
  obtain ⟨t, tu, tv, f, h⟩ := D.trace_of_label (canonical lab)
  have surj := h.surj tree (fun e m => by simp [canonical, m]) ?_
  swap
  · rw [eq_top_iff, ← FreeGroup.closure_range_of]
    apply Subgroup.closure_mono
    rintro _ ⟨a, rfl⟩
    obtain ⟨⟨e, m⟩, rfl⟩ := lab.surjective a
    exact ⟨e, dif_pos m⟩
  have inj (x y : X) : Injective (t.val (x := x) (y := y)) := by
    have : PathConnectedSpace X := by
      refine ⟨⟨x⟩, fun a b => ?_⟩
      obtain ⟨⟨p⟩, -⟩ := surj a b 1
      exact ⟨p⟩
    obtain ⟨t', hi⟩ := Trace.exists_faithful x
    obtain ⟨s', f', h', k⟩ := D.normalized_frames tree t'
    obtain ⟨g, hg⟩ := h.factor h' (FreeGroup.lift fun a => s' (lab.symm a).val) (by
      intro e
      by_cases m : e ∈ T <;> simp [canonical, m]
      exact (k e m).symm)
    intro p q e
    apply hi
    apply mul_right_cancel (b := g x)
    rw [hg, hg, e]
  refine ⟨⟨Equiv.ofBijective t.val ⟨inj _ _, surj _ _⟩, fun p q => t.mul p q⟩,
    fun p hp => (mul_one _).symm.trans (tu p hp), ?_⟩
  intro e e' x y p hp hx hy
  have v := tv p hp
  rw [D.rightFrame_apply _ hx, D.rightFrame_apply _ hy] at v
  exact (mul_inv_eq_iff_eq_mul.mp v)
variable (D)
include D in
lemma rank [ConnectedSpace X] [Finite A] [Finite B] [Finite E] :
    ∃ α : Type, Finite α ∧ Nonempty (PathBasis X α) ∧
      Nat.card α + (Nat.card A + Nat.card B) = 1 + Nat.card E := by
  have : Nonempty (A ⊕ B) := ⟨D.vertex Classical.ofNonempty⟩
  obtain ⟨T, tree, c⟩ := exists_tree D.joins
  obtain ⟨b, -⟩ := tree_basis tree (Equiv.refl _)
  refine ⟨_, inferInstance, ⟨b⟩, ?_⟩
  rw [← Nat.card_sum, ← c]
  have := Set.ncard_add_ncard_compl T
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  omega
end Split
end Bipartite
end OAI361461.Curves
end
end
end
section
section
noncomputable section
open Set Topology Filter Function
open scoped unitInterval
namespace OAI361461.Curves.Bipartite
variable {X Y A B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set X}
namespace Parts
def single (ou : IsOpen U) (h : ContractibleSpace U) : Parts U Unit where
  part _ := U
  open_part _ := ou
  contractible _ := h
  unique _ _ := Subsingleton.elim ..
  union := Set.iUnion_const _
def reindex (P : Parts U A) (e : A ≃ B) : Parts U B where
  part j := P.part (e.symm j)
  open_part _ := P.open_part _
  contractible _ := P.contractible _
  unique h h' := e.symm.injective (P.unique h h')
  union := (e.symm.surjective.iUnion_comp P.part).trans P.union
def sigma {s : A → Set X} {β : A → Type} (P : ∀ i, Parts (s i) (β i))
    (u : ∀ {x i j}, x ∈ s i → x ∈ s j → i = j)
    (e : (⋃ i, s i) = U) : Parts U (Σ i, β i) where
  part a := (P a.1).part a.2
  open_part a := (P a.1).open_part a.2
  contractible a := (P a.1).contractible a.2
  unique := by
    rintro x ⟨i, a⟩ ⟨j, b⟩ hx hx'
    obtain rfl : i = j := u ((P i).sub _ hx) ((P j).sub _ hx')
    cases (P i).unique hx hx'
    rfl
  union := by rw [iUnion_sigma]; simp_rw [Parts.union]; exact e
def image (P : Parts U A) {f : X → Y} (h : IsOpenEmbedding f)
    {V : Set Y} (e : f '' U = V) : Parts V A where
  part i := f '' P.part i
  open_part i := h.isOpenMap _ (P.open_part i)
  contractible i :=
    have := P.contractible i
    (h.toIsEmbedding.homeomorphImage _).symm.contractibleSpace
  unique := by
    rintro x i j ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    cases h.injective e
    exact P.unique hz hw
  union := by rw [← image_iUnion, P.union, e]
def prod [ContractibleSpace X] [DiscreteTopology Y] : Parts (univ : Set (X × Y)) Y where
  part y := Prod.snd ⁻¹' {y}
  open_part _ := (isOpen_discrete _).preimage continuous_snd
  contractible y := Homeomorph.contractibleSpace (Y := X) {
    toFun p := p.val.1
    invFun x := ⟨(x, y), rfl⟩
    left_inv p := Subtype.ext (Prod.ext rfl p.property.symm)
    right_inv _ := rfl
    continuous_toFun := continuous_subtype_val.fst
    continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _
  }
  unique h h' := Eq.trans (Eq.symm h) h'
  union := eq_univ_of_forall fun p => mem_iUnion.mpr ⟨p.2, rfl⟩
lemma of_cover [LocallyPathConnectedSpace X] (ou : IsOpen U) (ct : ContractibleSpace U)
    {f : Y → X} (hc : Continuous f) (h : IsCoveringMapOn f U)
    {x} (hx : x ∈ U) :
    Nonempty (Parts (f ⁻¹' U) (Pfiber f x)) := by
  let x' : U := ⟨x, hx⟩
  have := ou.locallyPathConnectedSpace
  have c := h.isCoveringMap_restrictPreimage U
  have := (c x').discreteTopology_fiber
  obtain ⟨e, -⟩ := Covering.trivial_of_simplyConnected c x'
  let r : Pfiber (U.restrictPreimage f) x' ≃ Pfiber f x :=
    { toFun := fun y => ⟨y.val.val, congrArg Subtype.val y.property⟩
      invFun := fun y => ⟨⟨y.val, show f y.val ∈ U by rw [show f y.val = x from y.property]; exact hx⟩,
        Subtype.ext y.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  refine ⟨(prod.reindex r).image ((ou.preimage hc).isOpenEmbedding_subtypeVal.comp
    e.symm.isOpenEmbedding) ?_⟩
  rw [image_comp, image_univ, e.symm.surjective.range_eq, image_univ, Subtype.range_val]
lemma preimage [LocallyPathConnectedSpace X] [Finite A] (P : Parts U A)
    {f : Y → X} (hc : Continuous f) (h : IsCoveringMapOn f U)
    (hf : ∀ x ∈ U, Finite (Pfiber f x)) :
    ∃ B : Type, Finite B ∧ Nonempty (Parts (f ⁻¹' U) B) ∧
      ∀ d, (∀ x ∈ U, Nat.card (Pfiber f x) = d) → Nat.card B = Nat.card A * d := by
  choose x hx using fun a => (P.path a).nonempty
  let Q := fun a => Classical.choice (of_cover (P.open_part a) (P.contractible a) hc
    (h.mono (P.sub a)) (hx a))
  have : ∀ a, Finite (Pfiber f (x a)) := fun a => hf _ (P.sub a (hx a))
  refine ⟨Σ a, Pfiber f (x a), inferInstance,
    ⟨sigma Q (fun h₁ h₂ => P.unique h₁ h₂) (by rw [← preimage_iUnion, P.union])⟩,
    fun d hd => ?_⟩
  let := Fintype.ofFinite A
  rw [Nat.card_sigma]
  simp [hd _ (P.sub _ (hx _)), Nat.card_eq_fintype_card]
end Parts
lemma contractible_via (f : C(X, Y)) (g : C(Y, X)) [ContractibleSpace Y]
    (h : (ContinuousMap.id X).Homotopic (g.comp f)) : ContractibleSpace X := by
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨x, e⟩ := ((id_nullhomotopic Y).comp_left f).comp_right g
  exact ⟨x, h.trans e⟩
lemma Parts.of_basin (S : A → Set X)
    (ct : ∀ a, ContractibleSpace (S a))
    (uniq : ∀ {x a b}, x ∈ S a → x ∈ S b → a = b)
    (H : C(I × X, X)) (h0 : ∀ x, H (0, x) = x)
    (h1 : ∀ x, ∃ a, S a ∈ 𝓝 (H (1, x)))
    (stay : ∀ a, ∃ x ∈ S a, H (1, x) ∈ S a) :
    Nonempty (Parts (univ : Set X) A) := by
  choose k hk' using h1
  have hk x := mem_of_mem_nhds (hk' x)
  have endc : Continuous (fun x => H (1, x)) :=
    H.continuous.comp (continuous_const.prodMk continuous_id)
  have kl : IsLocallyConstant k := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [endc.continuousAt (hk' x)] with z hz
    exact uniq (hk z) hz
  let P a := {x | k x = a}
  refine ⟨⟨P, fun a => kl {a}, ?_, fun h h' => Eq.trans (Eq.symm h) h',
    eq_univ_of_forall (fun x => mem_iUnion.mpr ⟨k x, rfl⟩)⟩⟩
  intro a
  obtain ⟨x, hx, hx'⟩ := stay a
  have := ct a
  have spa : S a ⊆ P a := fun _ hy =>
    ((kl.comp_continuous (show Continuous (Subtype.val : S a → X) from continuous_subtype_val)).apply_eq_of_preconnectedSpace
      ⟨_, hy⟩ ⟨x, hx⟩).trans (uniq (hk x) hx')
  have hit (x : P a) : H (1, x) ∈ S a := by have h := hk x.val; rwa [show k x.val = a from x.property] at h
  have maps (p : I × P a) : H (p.1, p.2) ∈ P a := by
    have hc : Continuous (fun t => H (t, p.2)) :=
      H.continuous.comp (continuous_id.prodMk continuous_const)
    exact ((kl.comp_continuous hc).apply_eq_of_preconnectedSpace p.1 1).trans
      (spa (hit p.2))
  let f : C(P a, S a) := ⟨_, (endc.comp continuous_subtype_val).subtype_mk hit⟩
  refine contractible_via f ⟨inclusion spa, continuous_inclusion _⟩ ⟨⟨⟨_,
    (H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk maps⟩,
      fun x => Subtype.ext (h0 x.val), fun x => rfl⟩⟩
lemma lift_stationary {f : X → Y} {s : Set Y} (hc : Continuous f)
    (hs : IsOpen s) (hf : IsCoveringMapOn f s)
    (h : C(I × X, Y)) (h0 : ∀ x, h (0, x) = f x)
    (hm : ∀ t x, f x ∈ s → h (t, x) ∈ s)
    (hid : ∀ x, f x ∉ s → ∀ᶠ z in 𝓝 x, ∀ t, h (t, z) = f z) :
    ∃ H : C(I × X, X), (∀ x, H (0, x) = x) ∧ (∀ t x, f (H (t, x)) = h (t, x)) ∧
      ∀ t x, f x ∉ s → H (t, x) = x := by
  classical
  let u := f ⁻¹' s
  have c := hf.isCoveringMap_restrictPreimage s
  let a : C(I × u, s) :=
    ⟨_, (h.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk
      (fun p => hm _ _ p.2.property)⟩
  let b : C(I × u, u) := c.liftHomotopy a (.id _) (fun x => Subtype.ext (h0 x))
  have b0 x : b (0, x) = x := c.liftHomotopy_zero ..
  have bl t x : f (b (t, x)) = h (t, x.val) :=
    congrArg Subtype.val (congrFun (c.liftHomotopy_lifts a (.id _) _) _)
  have fix t (x : u) (hx : ∀ t, h (t, x.val) = f x.val) : b (t, x) = x :=
    (c.const_of_comp (g := fun t => b (t, x))
      (b.continuous.comp (continuous_id.prodMk continuous_const))
      (fun _ _ => Subtype.ext (by simp only [restrictPreimage_coe, bl, hx])) t 0).trans (b0 x)
  let H (p : I × X) := if hp : f p.2 ∈ s then (b (p.1, ⟨p.2, hp⟩)).val else p.2
  have cont : Continuous H := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, x⟩
    by_cases hx : f x ∈ s
    · have e : H ∘ Prod.map id Subtype.val = Subtype.val ∘ b := by
        funext p; exact dif_pos p.2.property
      exact (IsOpenEmbedding.id.prodMap (hs.preimage hc).isOpenEmbedding_subtypeVal).continuousAt_iff.mp
        (show ContinuousAt (H ∘ Prod.map id Subtype.val) (t, (⟨x, hx⟩ : u)) from
          e.symm ▸ (continuous_subtype_val.comp b.continuous).continuousAt)
    · apply continuous_snd.continuousAt.congr
      filter_upwards [continuous_snd.continuousAt.eventually (hid x hx)] with p hp
      unfold H
      split
      · rw [fix _ _ hp]
      · rfl
  refine ⟨⟨H, cont⟩, ?_, ?_, fun t x hx => dif_neg hx⟩
  · intro x; simp [H, b0]
  · intro t x
    by_cases hx : f x ∈ s
    · exact (congrArg f (dif_pos hx)).trans (bl t _)
    · exact (congrArg f (dif_neg hx)).trans ((hid x hx).self_of_nhds t).symm
def ShrinksTo (a : Y) : Prop :=
  ∀ W ∈ 𝓝 a, ∃ h : C(I × Y, Y),
    (∀ y, h (0, y) = y) ∧ (∀ y, h (1, y) ∈ W) ∧
    (∀ᶠ y in 𝓝 a, ∀ t, h (t, y) = y) ∧
    (∀ y, y ≠ a → ∀ t, h (t, y) ≠ a)
lemma Parts.of_ramified [StronglyLocallyContractibleSpace X] [T2Space X] [T1Space Y]
    {a : Y} (ha : ShrinksTo a) {f : X → Y} (hc : Continuous f) (hf : IsClosedMap f)
    (fin : (f ⁻¹' {a}).Finite) (cv : IsCoveringMapOn f ({a}ᶜ)) :
    Nonempty (Parts (univ : Set X) (Pfiber f a)) := by
  obtain ⟨U, op, disj⟩ := fin.t2_separation
  choose S s using fun x : Pfiber f a =>
    (contractible_basis x.val).mem_iff.mp ((op x).2.mem_nhds (op x).1)
  let K := ⋃ x, interior (S x)
  have w : (f '' Kᶜ)ᶜ ∈ 𝓝 a := by
    refine (hf _ (isOpen_iUnion (fun _ => isOpen_interior)).isClosed_compl).isOpen_compl.mem_nhds ?_
    rintro ⟨x, hx, h⟩
    exact hx (mem_iUnion.mpr ⟨⟨x, h⟩, mem_interior_iff_mem_nhds.mpr (s ⟨x, h⟩).1.1⟩)
  obtain ⟨h, h0, h1, hid, hm⟩ := ha _ w
  obtain ⟨H, H0, l, id⟩ := lift_stationary hc (isClosed_singleton.isOpen_compl) cv
    ⟨_, h.continuous.comp (continuous_fst.prodMk (hc.comp continuous_snd))⟩
    (fun x => h0 _) (fun t x hx => hm _ hx t)
    (fun x hx => hc.continuousAt.eventually
      ((show f x = a from not_not.mp hx).symm ▸ hid))
  refine of_basin S (fun _ => (s _).1.2) ?_ H H0 ?_ ?_
  · intro x b c hb hc
    refine Subtype.ext (by_contra fun ne =>
      Set.disjoint_left.mp (disj b.property c.property ne) ((s b).2 hb) ((s c).2 hc))
  · intro x
    have : H (1, x) ∈ K := by
      by_contra hn
      exact h1 (f x) ⟨_, hn, l 1 x⟩
    obtain ⟨z, hz⟩ := mem_iUnion.mp this
    exact ⟨z, mem_interior_iff_mem_nhds.mp hz⟩
  · intro z
    have hz := mem_of_mem_nhds (s z).1.1
    exact ⟨z, hz, by rw [id 1 z (not_not.mpr z.property)]; exact hz⟩
lemma shrinks_convex {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} (hs : Convex ℝ s) (a : s) : ShrinksTo a := by
  intro W hW
  obtain ⟨ε, he, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hW
  let r (x : s) := ε / max ε (dist x a)
  have d x : 0 < max ε (dist x a) := he.trans_le (le_max_left ..)
  have rp x : 0 < r x := div_pos he (d x)
  have ru x : r x ≤ 1 := (div_le_one (d x)).mpr (le_max_left ..)
  let k (p : I × s) := 1 - p.1 * (1 - r p.2)
  have kp p : 0 < k p := by
    have q := mul_le_of_le_one_left (sub_nonneg.mpr (ru p.2)) p.1.property.2
    unfold k
    linarith [rp p.2]
  have ku p : k p ≤ 1 := sub_le_self _ (mul_nonneg p.1.property.1 (sub_nonneg.mpr (ru p.2)))
  let h : C(I × s, s) := by
    have rc : Continuous r := continuous_const.div
      (continuous_const.max (continuous_id.dist continuous_const)) (fun x => (d x).ne')
    have kc : Continuous k := by unfold k; fun_prop
    exact ⟨fun p => ⟨(1-k p) • a.val + k p • p.2.val,
      hs a.property p.2.property (sub_nonneg.mpr (ku p)) (kp p).le (sub_add_cancel ..)⟩,
      by fun_prop⟩
  have dist_eq t y : dist (h (t, y)) a = k (t, y) * dist y a := by
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have e : (h (t, y)).val - a.val = k (t, y) • (y.val - a.val) := by
      simp [h, sub_smul, smul_sub]
      abel
    rw [e, norm_smul, Real.norm_of_nonneg (kp _).le]
  refine ⟨h, fun y => Subtype.ext (by simp [h, k]), ?_, ?_, ?_⟩
  · intro y
    apply sub
    rw [Metric.mem_closedBall, dist_eq, show k (1, y) = r y by simp [k]]
    rw [show r y = ε / _ from rfl, div_mul_eq_mul_div, div_le_iff₀ (d y)]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) he.le
  · filter_upwards [Metric.closedBall_mem_nhds a he] with y hy t
    exact Subtype.ext (by simp [h, k, r, max_eq_left (Metric.mem_closedBall.mp hy), he.ne'])
  · intro y ne t
    rw [← dist_pos, dist_eq]
    exact mul_pos (kp _) (dist_pos.mpr ne)
lemma Parts.ramified_convex [StronglyLocallyContractibleSpace X] [T2Space X]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} (hs : Convex ℝ s) (op : IsOpen s) {a : V} (ha : a ∈ s)
    {f : X → V} (hc : Continuous f) (hf : IsClosedMap f)
    (fin : (f ⁻¹' {a}).Finite) (cv : IsCoveringMapOn f (s \ {a})) :
    ∃ B : Type, Finite B ∧ Nonempty (Parts (f ⁻¹' s) B) := by
  let x : s := ⟨a, ha⟩
  have hfin : ((s.restrictPreimage f) ⁻¹' {x}).Finite := by
    apply (fin.preimage Subtype.val_injective.injOn).subset
    intro y hy
    exact congrArg Subtype.val hy
  have := (op.preimage hc).stronglyLocallyContractibleSpace
  obtain ⟨P⟩ := of_ramified (shrinks_convex hs x)
    hc.restrictPreimage (hf.restrictPreimage s) hfin
    ((cv.restrictPreimage s).mono (fun y hy => ⟨y.property, fun h => hy (Subtype.ext h)⟩))
  exact ⟨_, hfin, ⟨P.image (op.preimage hc).isOpenEmbedding_subtypeVal (by rw [image_univ, Subtype.range_val])⟩⟩
end OAI361461.Curves.Bipartite
end
end
end
section
section
noncomputable section
open Function Set Topology
namespace OAI361461.Curves.Bipartite
variable {α : Type}
structure Cuts (p : α → ℂ) where
  c : ℂ
  c_ne : c ≠ 0
  d : ℝ
  pos : 0 < d
  sep : ∀ i j, i ≠ j → 2 * d ≤ dist (c*p i).re (c*p j).re
namespace Cuts
variable {p : α → ℂ}
lemma exists_cuts [Finite α] (h : Injective p) : Nonempty (Cuts p) := by
  let bad : α × α → ℝ := fun (i, j) => (p i - p j).re / (p i - p j).im
  obtain ⟨r, hr⟩ := (finite_range bad).exists_notMem
  let c : ℂ := ⟨1, r⟩
  have hc (i j : α) (ne : i ≠ j) : (c*p i).re ≠ (c*p j).re := by
    intro he
    have : (c*(p i - p j)).re = 0 := by rw [mul_sub, Complex.sub_re, he, sub_self]
    rw [Complex.mul_re, show c.re = 1 from rfl, show c.im = r from rfl, one_mul,
      sub_eq_zero] at this
    have hi : (p i - p j).im ≠ 0 := by
      intro e
      rw [e, mul_zero] at this
      exact ne (h (sub_eq_zero.mp (Complex.ext this e)))
    exact hr ⟨(i, j), (div_eq_iff hi).mpr this⟩
  have : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 2*d ≤ dist (c*p i).re (c*p j).re := by
    simp only [Filter.eventually_all]
    intro i j ne
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (half_pos (dist_pos.mpr (hc i j ne))))] with d hd
    linarith
  obtain ⟨d, hd, se⟩ := (Filter.Eventually.and (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0<d from self_mem_nhdsWithin) this).exists
  refine ⟨c, ?_, d, hd, se⟩
  exact fun e => one_ne_zero (show (1 : ℝ) = 0 from congrArg Complex.re e)
variable (C : Cuts p)
def X : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (C.c • ContinuousLinearMap.id ℝ ℂ)
def Y : ℂ →L[ℝ] ℝ := Complex.imCLM.comp (C.c • ContinuousLinearMap.id ℝ ℂ)
def xy (x y : ℝ) : ℂ := (x + y * Complex.I) / C.c
@[simp] lemma X_xy (x y) : C.X (C.xy x y) = x := by
  change (C.c * (_ / C.c)).re = _
  simp [mul_div_cancel₀ _ C.c_ne]
@[simp] lemma Y_xy (x y) : C.Y (C.xy x y) = y := by
  change (C.c * (_ / C.c)).im = _
  simp [mul_div_cancel₀ _ C.c_ne]
lemma continuous_xy {Z : Type} [TopologicalSpace Z] {x y : Z → ℝ}
    (hx : Continuous x) (hy : Continuous y) : Continuous (fun z => C.xy (x z) (y z)) := by
  unfold xy
  fun_prop
lemma ext {z w} (hx : C.X z = C.X w) (hy : C.Y z = C.Y w) : z = w :=
  mul_left_cancel₀ C.c_ne (Complex.ext hx hy)
def slit : Set ℂ := {z | ∀ i, C.X z = C.X (p i) → C.Y z < C.Y (p i)}
lemma slit_sub : C.slit ⊆ (range p)ᶜ := by
  rintro _ hz ⟨i, rfl⟩
  exact lt_irrefl _ (hz i rfl)
lemma open_slit [Finite α] : IsOpen C.slit := by
  simp only [slit, imp_iff_not_or, ofPred_forall, ofPred_or]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_ne.preimage C.X.continuous).union (isOpen_gt' _ |>.preimage C.Y.continuous)
open unitInterval in
lemma slit_vert [Finite α] {S : Set ℝ} [ContractibleSpace S] :
    ContractibleSpace ↥(C.slit ∩ (C.X ⁻¹' S)) := by
  obtain ⟨m, hm⟩ := (finite_range fun i => C.Y (p i)).bddBelow
  obtain ⟨y, hy⟩ := exists_lt m
  have hy' (i) : y < C.Y (p i) := hy.trans_le (hm ⟨i, rfl⟩)
  let D := C.slit ∩ C.X ⁻¹' S
  let f : C(D, S) := ⟨fun z => ⟨_, z.property.2⟩, by fun_prop⟩
  let g : C(S, D) := ⟨fun x => ⟨C.xy x y, fun i _ => by simpa using hy' i,
    show C.X _ ∈ S by rw [X_xy]; exact x.property⟩, Continuous.subtype_mk (C.continuous_xy continuous_subtype_val continuous_const) _⟩
  let h : I × D → ℂ := fun q =>
    C.xy (C.X q.2) ((1-q.1.val) • C.Y q.2 + q.1.val • y)
  have hm' (q) : h q ∈ D := by
    constructor
    · intro i e
      simp only [h, X_xy] at e
      simp only [h, Y_xy]
      rw [← mem_Iio]
      exact convex_Iio _ (mem_Iio.mpr (q.2.property.1 i e)) (mem_Iio.mpr (hy' i)) (sub_nonneg.mpr q.1.2.2) q.1.2.1 (by ring)
    · simpa [h] using q.2.property.2
  refine contractible_via f g ⟨⟨⟨_, Continuous.subtype_mk (C.continuous_xy (C.X.continuous.comp (continuous_subtype_val.comp continuous_snd)) (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (C.Y.continuous.comp (continuous_subtype_val.comp continuous_snd))).add ((continuous_subtype_val.comp continuous_fst).smul continuous_const))) hm'⟩, ?_, ?_⟩⟩
  · intro z
    apply Subtype.ext
    apply C.ext <;> simp [h]
  · intro z
    apply Subtype.ext
    simp [h, g, f]
def slitParts [Finite α] : Parts C.slit Unit :=
  Parts.single C.open_slit (by
    have := (convex_univ (𝕜:=ℝ)).contractibleSpace (univ_nonempty (α:=ℝ))
    have h := C.slit_vert (S:=univ)
    rwa [preimage_univ, inter_univ] at h)
def strip (i : α) := C.X ⁻¹' Metric.ball (C.X (p i)) C.d
lemma convex_strip (i) : Convex ℝ (C.strip i) :=
  (convex_ball ..).linear_preimage C.X.toLinearMap
lemma open_strip (i) : IsOpen (C.strip i) := Metric.isOpen_ball.preimage C.X.continuous
lemma mem_strip {z i} (hx : C.X z = C.X (p i)) : z ∈ C.strip i := by
  rw [strip, mem_preimage, hx]
  exact Metric.mem_ball_self C.pos
lemma strip_unique {z i j} (hi : z ∈ C.strip i) (hj : z ∈ C.strip j) : i = j := by
  by_contra ne
  have he : 2*C.d ≤ dist (C.X (p i)) (C.X (p j)) := C.sep i j ne
  rw [strip, mem_preimage, Metric.mem_ball] at hi hj
  rw [dist_comm] at hi
  linarith [dist_triangle (C.X (p i)) (C.X z) (C.X (p j))]
lemma strip_sub (i) : C.strip i \ {p i} ⊆ (range p)ᶜ := by
  rintro _ ⟨h, n⟩ ⟨j, rfl⟩
  cases C.strip_unique h (C.mem_strip rfl)
  exact n rfl
lemma strip_slit {z i} (hi : z ∈ C.strip i)
    (h : C.X z = C.X (p i) → C.Y z < C.Y (p i)) : z ∈ C.slit := by
  intro j hx
  cases C.strip_unique hi (C.mem_strip hx)
  exact h hx
lemma slit_or_strip (z) : z ∈ C.slit ∨ z ∈ ⋃ i, C.strip i :=
  or_iff_not_imp_right.mpr fun h i hx => (h (mem_iUnion.mpr ⟨i, C.mem_strip hx⟩)).elim
def stripParts [Finite α] : Parts (C.slit ∩ ⋃ i, C.strip i) α where
  part i := C.slit ∩ C.strip i
  open_part i := C.open_slit.inter (C.open_strip i)
  contractible i := by
    have := (convex_ball (C.X (p i)) C.d).contractibleSpace ⟨_, Metric.mem_ball_self C.pos⟩
    exact C.slit_vert
  unique hi hj := C.strip_unique hi.2 hj.2
  union := (inter_iUnion ..).symm
def spike (i) := C.strip i ∩ C.Y ⁻¹' Ioi (C.Y (p i))
lemma convex_spike (i) : Convex ℝ (C.spike i) :=
  (C.convex_strip i).inter ((convex_Ioi _).linear_preimage C.Y.toLinearMap)
lemma open_spike (i) : IsOpen (C.spike i) :=
  (C.open_strip i).inter (isOpen_Ioi.preimage C.Y.continuous)
def spikes := ⋃ i, C.spike i
lemma spikes_sub : C.spikes ⊆ (range p)ᶜ := by
  refine iUnion_subset fun i z hz => C.strip_sub i ⟨hz.1, ?_⟩
  rintro (rfl : z = p i)
  exact lt_irrefl (C.Y (p i)) hz.2
lemma slit_or_spikes {z} (hz : z ∈ (range p)ᶜ) : z ∈ C.slit ∨ z ∈ C.spikes := by
  refine or_iff_not_imp_right.mpr fun h i hx => lt_of_le_of_ne
    (not_lt.mp fun lt => h (mem_iUnion.mpr ⟨i, C.mem_strip hx, lt⟩))
    fun e => hz ⟨i, (C.ext hx e).symm⟩
def lip (i : α) (right : Bool) :=
  C.spike i ∩ C.X ⁻¹' ((if right then Ioi else Iio) (C.X (p i)))
lemma lip_nonempty (i b) : (C.lip i b).Nonempty := by
  refine ⟨C.xy (C.X (p i) + if b then C.d/2 else -C.d/2) (C.Y (p i)+1), ?_⟩
  cases b <;> simp [lip, spike, strip, Metric.mem_ball, abs_of_pos C.pos] <;>
    repeat' first | constructor | linarith [C.pos]
lemma convex_lip (i b) : Convex ℝ (C.lip i b) := by
  refine (C.convex_spike i).inter (Convex.linear_preimage ?_ C.X.toLinearMap)
  split
  · exact convex_Ioi _
  · exact convex_Iio _
lemma open_lip (i b) : IsOpen (C.lip i b) := by
  refine (C.open_spike i).inter (IsOpen.preimage C.X.continuous ?_)
  split
  · exact isOpen_Ioi
  · exact isOpen_Iio
def spikeParts : Parts C.spikes α where
  part := C.spike
  open_part := C.open_spike
  contractible i := (C.convex_spike i).contractibleSpace
    ((C.lip_nonempty i true).mono inter_subset_left)
  unique hi hj := C.strip_unique hi.1 hj.1
  union := rfl
def lipParts : Parts (C.slit ∩ C.spikes) (α × Bool) where
  part e := C.lip e.1 e.2
  open_part e := C.open_lip e.1 e.2
  contractible e := (C.convex_lip e.1 e.2).contractibleSpace (C.lip_nonempty ..)
  unique := by
    rintro z ⟨i, b⟩ ⟨j, c⟩ hi hj
    obtain rfl : i=j := C.strip_unique hi.1.1 hj.1.1
    cases b <;> cases c
    · rfl
    · exact (lt_asymm (a:=C.X z) (b:=C.X (p i)) hi.2 hj.2).elim
    · exact (lt_asymm (a:=C.X z) (b:=C.X (p i)) hj.2 hi.2).elim
    · rfl
  union := by
    apply Subset.antisymm
    · refine iUnion_subset ?_
      rintro ⟨i, b⟩ z ⟨h, hb⟩
      refine ⟨C.strip_slit h.1 (fun hx => ?_), mem_iUnion.mpr ⟨i, h⟩⟩
      cases b <;> simp [hx] at hb
    · rintro z ⟨h, k⟩
      obtain ⟨i, m⟩ := mem_iUnion.mp k
      rcases lt_trichotomy (C.X z) (C.X (p i)) with l|e|g
      · exact mem_iUnion.mpr ⟨(i, false), m, l⟩
      · exact (lt_asymm (h i e) m.2).elim
      · exact mem_iUnion.mpr ⟨(i, true), m, g⟩
end Cuts
def Parts.subtype {X : Type} [TopologicalSpace X] {s U : Set X}
    (P : Parts U α) (h : U ⊆ s) : Parts ((Subtype.val : s → X) ⁻¹' U) α where
  part i := Subtype.val ⁻¹' P.part i
  open_part i := (P.open_part i).preimage continuous_subtype_val
  contractible i := by
    have := P.contractible i
    exact Homeomorph.contractibleSpace (Y:=P.part i) {
      toFun z := ⟨z.val.val, z.property⟩
      invFun z := ⟨⟨z.val, h (P.sub i z.property)⟩, z.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop
    }
  unique hi hj := P.unique hi hj
  union := by rw [← preimage_iUnion, P.union]
namespace Cuts
variable {p : α → ℂ} (C : Cuts p)
def split [Finite α] :
    Split ((Subtype.val : ↥(range p)ᶜ → ℂ) ⁻¹' C.slit) (Subtype.val ⁻¹' C.spikes)
      Unit α (α × Bool) where
  left := C.slitParts.subtype C.slit_sub
  right := C.spikeParts.subtype C.spikes_sub
  band := C.lipParts.subtype (inter_subset_left.trans C.slit_sub)
  cover z := C.slit_or_spikes z.property
def treeSet : Set (α × Bool) := {e | e.2 = false}
def lab : ↥((treeSet (α:=α))ᶜ) ≃ α where
  toFun e := e.val.1
  invFun i := ⟨(i, true), show true ≠ false by decide⟩
  left_inv := by
    rintro ⟨⟨i, _|_⟩, h⟩
    · exact (h rfl).elim
    · rfl
  right_inv _ := rfl
lemma tree [Finite α] : Tree C.split.l C.split.r treeSet := by
  have el : C.split.l = fun _ => .inl () := rfl
  have er : C.split.r = fun e => .inr e.1 := by
    funext e
    rw [Split.r]
    apply congrArg
    apply C.split.right.unique (C.split.right.idx_mem _)
    exact (C.split.point e).property.1
  rw [el, er]
  constructor
  · intro P h
    have h' : ∀ a, P (.inl ()) ↔ P a
      | .inl _ => Iff.rfl
      | .inr i => h (i, false) rfl
    intro a _ b _
    exact ((h' a).symm.trans (h' b)).mp
  · intro G inst f
    obtain ⟨g⟩ := inst
    refine ⟨Sum.elim (fun _ => g) (fun i => f (i, false) g), ?_⟩
    rintro ⟨i, b⟩ (rfl : b = false)
    rfl
open unitInterval
private lemma upper_arc {x : ℝ} (hx : Real.pi/2<x) (hk : x<2*Real.pi+Real.pi/2)
    (h : Real.cos x = 0) : Real.sin x < 0 := by
  rcases lt_trichotomy x (Real.pi + Real.pi/2) with l|rfl|g
  · exact ((Real.cos_neg_of_pi_div_two_lt_of_lt hx l).ne h).elim
  · simp [Real.sin_add]
  · have : 0 < Real.cos (x-2*Real.pi) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    simp [h] at this
lemma circle (i : α) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : ℂ) (y : ↥(range p)ᶜ) (q : Path y y) (a : I),
      u ≠ 0 ∧ ‖u‖ < ε ∧
      (∀ t, (q t : ℂ) = p i + u * Complex.exp (2*Real.pi*Complex.I*(t : ℝ))) ∧
      (q 0 : ℂ) ∈ C.lip i true ∧ (q a : ℂ) ∈ C.lip i false ∧
      (∀ t ≤ a, (q t : ℂ) ∈ C.spikes) ∧
      (∀ t, a ≤ t → (q t : ℂ) ∈ C.slit) := by
  have hc := norm_pos_iff.mpr C.c_ne
  obtain ⟨r, hr, h⟩ := exists_between (lt_min C.pos (mul_pos hε hc))
  let θ (t : I) := Real.pi/4 + 2*Real.pi*t.val
  let e (x : ℝ) := Complex.exp (x * Complex.I)
  let u := (r/C.c : ℂ) * e (Real.pi/4)
  let z (t : I) := p i + u * Complex.exp (2*Real.pi*Complex.I*(t : ℝ))
  have zz (t) : C.c * z t = C.c * p i + r * e (θ t) := by
    unfold z u θ e
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    push_cast
    field_simp [C.c_ne]
  have x (t) : C.X (z t) = C.X (p i) + r*Real.cos (θ t) := by
    change (C.c * z t).re = (C.c * p i).re + _
    rw [zz]
    simp [e, Complex.exp_ofReal_mul_I_re]
  have y (t) : C.Y (z t) = C.Y (p i) + r*Real.sin (θ t) := by
    change (C.c * z t).im = (C.c * p i).im + _
    rw [zz]
    simp [e, Complex.exp_ofReal_mul_I_im]
  have hs (t) : z t ∈ C.strip i := by
    rw [strip, mem_preimage, Metric.mem_ball, x, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le (Real.abs_cos_le_one _)).trans_lt (lt_min_iff.mp h).1
  let a : I := ⟨1/4, by constructor <;> norm_num⟩
  have ta : θ a = 3*Real.pi/4 := by simp [θ, a]; ring
  have t0 : θ 0 = Real.pi/4 := by simp [θ]
  have inc : Monotone θ := fun _ _ h => by unfold θ; gcongr
  have hp := Real.pi_pos
  have sp (t) (ht : t ≤ a) : z t ∈ C.spike i := by
    refine ⟨hs _, show _ < C.Y _ from ?_⟩
    rw [y, lt_add_iff_pos_right]
    exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi
      (by linarith [inc (show 0 ≤ t from nonneg t)]) (by linarith [inc ht]))
  have spikes (t) (ht : t ≤ a) : z t ∈ C.spikes := mem_iUnion.mpr ⟨_, sp t ht⟩
  have slit (t) (ht : a ≤ t) : z t ∈ C.slit := by
    refine C.strip_slit (hs _) ?_
    rw [x, y, add_eq_left, mul_eq_zero, or_iff_right hr.ne', add_lt_iff_neg_left]
    intro hx
    apply mul_neg_of_pos_of_neg hr
    refine upper_arc (by linarith [inc ht]) ((inc (show t ≤ 1 from le_one t)).trans_lt ?_) hx
    simp [θ]
    linarith
  have m (t) : z t ∈ (range p)ᶜ := (le_total t a).elim
    (fun ht => C.spikes_sub (spikes t ht)) (fun ht => C.slit_sub (slit t ht))
  have n : ‖u‖ = r / ‖C.c‖ := by
    unfold u e
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
    simp [abs_of_pos hr]
  refine ⟨u, ⟨_, m 0⟩,
    ⟨⟨fun t => ⟨_, m t⟩, by unfold z; fun_prop⟩, rfl, Subtype.ext (show z 1 = z 0 by simp [z])⟩,
    a, norm_pos_iff.mp (n.symm ▸ div_pos hr hc), ?_, fun _ => rfl,
    ⟨sp 0 (nonneg a), show C.X (p i) < C.X (z 0) from ?_⟩,
    ⟨sp a le_rfl, show C.X (z a) < C.X (p i) from ?_⟩,
    spikes, slit⟩
  · rw [n, div_lt_iff₀ hc]
    exact (lt_min_iff.mp h).2
  · rw [x, t0, lt_add_iff_pos_right]
    exact mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  · rw [x, ta, add_lt_iff_neg_left]
    exact mul_neg_of_pos_of_neg hr (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith))
open Path.Homotopic.Quotient
lemma subdivide {Z : Type} [TopologicalSpace Z] (b : PathBasis Z α)
    {x y : Z} (q : Path x y) (a : I) :
    b.equiv (.mk q) = b.equiv (.mk (q.subpath a 1)) * b.equiv (.mk (q.subpath 0 a)) := by
  rw [← b.equiv_trans, ← mk_trans,
    eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩, Path.subpath_zero_one]
  exact (b.equiv_cast ..).symm
include C in
lemma positive [Finite α] :
    ∃ b : PathBasis ↥(range p)ᶜ α, ∀ x i, PositiveAround (p i) (b.gen x i) := by
  obtain ⟨b, hb₁, hb₂⟩ := Split.tree_basis C.tree lab
  refine ⟨b, fun x i ε hε => ?_⟩
  obtain ⟨u, y, q, a, ne, lt, e, r, l, h, g⟩ := C.circle i hε
  refine ⟨u, y, b.refPath x y, q, ne, lt, e, b.equiv.injective ?_⟩
  rw [b.equiv_gen, b.equiv_trans, b.equiv_symm, b.equiv_trans, b.equiv_refPath,
    inv_one, one_mul, mul_one, subdivide b q a, hb₁, one_mul,
    hb₂ (e:=(i, true)) (e':=(i, false)) _ _ r l]
  · simp [Split.canonical, treeSet]
    rfl
  · rw [Path.range_subpath_of_le _ _ _ (nonneg a)]
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht.2
  · rw [Path.range_subpath_of_le _ _ _ (le_one a)]
    rintro _ ⟨t, ht, rfl⟩
    exact g t ht.1
end Cuts
variable {X : Type} [TopologicalSpace X] {f : X → ℂ}
theorem rank_cover [ConnectedSpace X] (s : Finset ℂ)
    (hc : Continuous f) (hm : ∀ x, f x ∉ s) (h : IsCoveringMapOn f (s:Set ℂ)ᶜ)
    (hf : ∀ z ∉ s, Finite (Pfiber f z))
    (d) (hd : ∀ z ∉ s, Nat.card (Pfiber f z) = d) :
    ∃ α : Type, Finite α ∧ Nonempty (PathBasis X α) ∧
      0 < d ∧ Nat.card α + d = 1 + d*s.card := by
  let p := (Subtype.val : s → ℂ)
  have e : range p = ↑s := Subtype.range_val
  obtain ⟨C⟩ := Cuts.exists_cuts (p:=p) Subtype.val_injective
  have pull {A : Type} [Finite A] {U : Set ℂ} (P : Parts U A) (sub : U ⊆ (range p)ᶜ) :
      ∃ B : Type, Finite B ∧ Nonempty (Parts (f ⁻¹' U) B) ∧
        Nat.card B = Nat.card A * d := by
    rw [e] at sub
    obtain ⟨B, h₁, h₂, g⟩ := P.preimage hc (h.mono sub) (fun z hz => hf z (sub hz))
    exact ⟨B, h₁, h₂, g d fun z hz => hd z (sub hz)⟩
  obtain ⟨_, _, ⟨L⟩, l⟩ := pull C.slitParts C.slit_sub
  obtain ⟨_, _, ⟨R⟩, r⟩ := pull C.spikeParts C.spikes_sub
  obtain ⟨_, _, ⟨M⟩, m⟩ := pull C.lipParts (inter_subset_left.trans C.slit_sub)
  obtain ⟨β, n, b, k⟩ := Split.rank {
    left:=L, right:=R, band:=M,
    cover:=fun x => by exact C.slit_or_spikes (by rw [e]; exact hm x)}
  refine ⟨β, n, b, ?_, ?_⟩
  · obtain ⟨x⟩ := (inferInstance : Nonempty X)
    rw [← hd _ (hm x)]
    exact Nat.card_pos_iff.mpr ⟨⟨x, rfl⟩, hf _ (hm x)⟩
  · rw [l, r, m] at k
    simp [Nat.card_eq_fintype_card] at k ⊢
    linarith
theorem split_ramified [T2Space X] [StronglyLocallyContractibleSpace X]
    (s : Finset ℂ) (hc : Continuous f) (hf : IsClosedMap f)
    (fin : ∀ z, (f ⁻¹' {z}).Finite) (h : IsCoveringMapOn f (s:Set ℂ)ᶜ) :
    ∃ (U V : Set X) (A B E : Type), Finite A ∧ Finite B ∧ Finite E ∧
      Nonempty (Split U V A B E) := by
  let p := (Subtype.val : s → ℂ)
  have e : range p = ↑s := Subtype.range_val
  rw [←e] at h
  obtain ⟨C⟩ := Cuts.exists_cuts (p:=p) Subtype.val_injective
  obtain ⟨A, m, ⟨L⟩, -⟩ := C.slitParts.preimage hc (h.mono C.slit_sub) (fun z _ => fin z)
  obtain ⟨E, n, ⟨M⟩, -⟩ := C.stripParts.preimage hc
    (h.mono (inter_subset_left.trans C.slit_sub)) (fun z _ => fin z)
  choose B g P using fun i => Parts.ramified_convex (C.convex_strip i) (C.open_strip i)
    (C.mem_strip rfl) hc hf (fin _) (h.mono (C.strip_sub i))
  exact ⟨_, _, A, Σ i, B i, E, m, inferInstance, n, ⟨{
    left := L
    right := Parts.sigma (fun i => Classical.choice (P i))
      (fun hi hj => C.strip_unique hi hj) (preimage_iUnion ..).symm
    band := M
    cover := fun x => C.slit_or_strip (f x)
  }⟩⟩
theorem assemblyStepFreeLine : FreeLine := by
  constructor
  intro α _ s p hs
  subst s
  obtain ⟨C⟩ := Cuts.exists_cuts p.injective
  exact C.positive
end OAI361461.Curves.Bipartite
end
end
end
section
noncomputable section
open Set Function Topology
namespace OAI361461.Curves
open Bipartite Analytic
private theorem _local_Projection_covering_over {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (P : Projection k A) (σ : k →+* ℂ) :
    IsCoveringMapOn (P.z (ι:=σ)) (U (P.L.poles σ)) := by
  let e := (Sol.isOpenEmbedding_restrict_away P.B P.s).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (P.range_restrict σ))
  have op : IsOpen (U (P.L.poles σ)) := (P.L.poles σ).finite_toSet.isClosed.isOpen_compl
  refine .of_isCoveringMap_restrictPreimage _ op (op.preimage (P.isProperMap σ).continuous)
    ((IsCoveringMap.comp_homeomorph_iff e).mp ?_)
  convert P.B.isCoveringMap σ using 1
  funext y
  exact Subtype.ext (P.z_restrict y)
private theorem _local_smooth_split {k A : Type} [Field k] [CommRing A] [Algebra k A]
    [SmoothCurve k A] [CurveTopo] [Shrinking] (σ : k →+* ℂ) :
    ∃ (U V : Set (Sol σ A)) (L R E : Type), Finite L ∧ Finite R ∧ Finite E ∧
      Nonempty (Split U V L R E) := by
  have : CManifold (Sol σ A) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨e, he⟩ := CurveTopo.chart x
    exact ⟨_, (e.hasDim_iff he).mp (hasDim_cdim _)⟩
  have := CManifold.slc (Sol σ A)
  have := σ.charZero
  obtain ⟨P, -⟩ := Shrinking.projection k A ∅
  have pr := P.isProperMap σ
  exact split_ramified (P.L.poles σ) pr.continuous pr.isClosedMap P.finite_fiber (_local_Projection_covering_over P σ)
private theorem _local_FreeCurve_assemblyStep [CurveTopo] [Shrinking] : FreeCurve where
  exists_basis A _ _ _ _ σ _ := by
    obtain ⟨_, _, _, _, _, _, _, _, ⟨D⟩⟩ := _local_smooth_split (A:=A) σ
    obtain ⟨α, h, b, -⟩ := D.rank
    exact ⟨α, h, b⟩
end OAI361461.Curves
end
end
section
noncomputable section
namespace OAI361461.Groups
open MvPolynomial
section Degree
variable {σ : Type*} {R : Type*} [CommSemiring R]
lemma restrictTotalDegree_le_pow {S : Submodule R (MvPolynomial σ R)}
    (hX : ∀ i, X i ∈ S) (h1 : (1 : MvPolynomial σ R) ∈ S) (d : ℕ) :
    restrictTotalDegree σ R d ≤ S ^ d := by
  classical
  intro p hp
  rw [mem_restrictTotalDegree] at hp
  rw [p.as_sum]
  refine sum_mem fun i hi => ?_
  rw [monomial_eq, ← smul_eq_C_mul]
  apply Submodule.smul_mem
  apply pow_le_pow_right' (Submodule.one_le.mpr h1) ((le_totalDegree hi).trans hp)
  unfold Finsupp.prod Finsupp.sum
  induction i.support using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, pow_zero]
    exact Submodule.one_le.mp le_rfl
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, pow_add]
    exact Submodule.mul_mem_mul (S.pow_mem_pow (hX x) _) ih
lemma pow_le_restrictTotalDegree {S : Submodule R (MvPolynomial σ R)}
    (h : S ≤ restrictTotalDegree σ R 1) (d : ℕ) :
    S ^ d ≤ restrictTotalDegree σ R d := by
  induction d with
  | zero => simp [Submodule.one_le, mem_restrictTotalDegree]
  | succ d ih =>
    rw [pow_succ, Submodule.mul_le]
    intro x hx y hy
    rw [mem_restrictTotalDegree]
    exact (totalDegree_mul x y).trans (Nat.add_le_add
      ((mem_restrictTotalDegree ..).mp (ih hx)) ((mem_restrictTotalDegree ..).mp (h hy)))
lemma restrictTotalDegree_eq_span_pow (d : ℕ) :
    restrictTotalDegree σ R d =
      Submodule.span R (insert 1 (Set.range (X (σ := σ)))) ^ d := by
  refine le_antisymm (restrictTotalDegree_le_pow
    (fun i => Submodule.subset_span (Or.inr (Set.mem_range_self i)))
    (Submodule.subset_span (Set.mem_insert ..)) d)
    (pow_le_restrictTotalDegree (Submodule.span_le.mpr ?_) d)
  rintro x (rfl | ⟨i, rfl⟩)
  · exact (mem_restrictTotalDegree ..).mpr (by simp)
  · rcases subsingleton_or_nontrivial R with h | h
    · erw [Subsingleton.elim (X (R := R) i) 0]
      exact Submodule.zero_mem _
    · exact (mem_restrictTotalDegree ..).mpr (by simp)
lemma restrictTotalDegree_mul (i j : ℕ) :
    restrictTotalDegree σ R i * restrictTotalDegree σ R j =
      restrictTotalDegree σ R (i + j) := by
  rw [restrictTotalDegree_eq_span_pow, restrictTotalDegree_eq_span_pow,
    restrictTotalDegree_eq_span_pow, pow_add]
end Degree
open Matrix
structure Moment (n : Type) [DecidableEq n] [Fintype n] where
  e : TensorExpr
  p : e.idx n → MvPolynomial (Bool × n × n) ℤ
variable {n : Type} [DecidableEq n] [Fintype n]
variable {R S : Type*} [CommRing R] [CommRing S]
namespace Moment
variable (μ ν : Moment n)
abbrev idx := μ.e.idx n
def value (g : GL n R) : μ.idx → R :=
  fun i => aeval (glEntries g) (μ.p i)
lemma value_map (f : R →+* S) (g : GL n R) :
    μ.value (GeneralLinearGroup.map f g) = f ∘ μ.value g :=
  funext fun i => aeval_glEntries_map_int f g (μ.p i)
def input : μ.idx → ℤ := μ.value 1
lemma value_one : μ.value (1 : GL n R) = fun i => (μ.input i : R) := by
  have h := μ.value_map (Int.castRingHom R) 1
  rw [_root_.map_one] at h
  exact h
def Works (g : GL n R) : Prop :=
  (μ.e.eval g).val *ᵥ μ.value 1 = μ.value g
lemma Works.input_eq {μ : Moment n} {g : GL n R} (h : μ.Works g) :
    (μ.e.eval g).val *ᵥ (fun i => (μ.input i : R)) = μ.value g := by
  rw [← value_one]
  exact h
def poly (T : Type*) [CommRing T] : μ.idx → MvPolynomial (Bool × n × n) T :=
  fun i => MvPolynomial.map (Int.castRingHom T) (μ.p i)
lemma poly_int : μ.poly ℤ = μ.p := by
  ext1 i
  simp [poly, MvPolynomial.map_id, show Int.castRingHom ℤ = RingHom.id ℤ from Subsingleton.elim _ _]
lemma poly_map (f : R →+* S) (i) :
    MvPolynomial.map f (μ.poly R i) = μ.poly S i := by
  simp [poly, MvPolynomial.map_map, show f.comp (Int.castRingHom R) = Int.castRingHom S from Subsingleton.elim _ _]
lemma aeval_poly [Algebra R S] (g : GL n S) (i) :
    aeval (glEntries g) (μ.poly R i) = μ.value g i :=
  aeval_map_algebraMap R (glEntries g) (μ.p i)
def one : Moment n := ⟨.one, fun _ => 1⟩
lemma value_one_moment (g : GL n R) : one.value g = fun _ => 1 :=
  funext fun _ => _root_.map_one (aeval (glEntries g))
lemma works_one (g : GL n R) : one.Works g := by
  rw [Works, value_one_moment, value_one_moment]
  exact one_mulVec _
def plus : Moment n := ⟨μ.e.plus ν.e, Sum.elim μ.p ν.p⟩
lemma value_plus (g : GL n R) :
    (μ.plus ν).value g = Sum.elim (μ.value g) (ν.value g) :=
  funext fun i => by cases i <;> rfl
variable {μ ν} in
lemma Works.plus {g : GL n R} (hμ : μ.Works g) (hν : ν.Works g) : (μ.plus ν).Works g := by
  rw [Works, value_plus, value_plus]
  exact (fromBlocks_mulVec_sumElim_diag ..).trans (congrArg₂ Sum.elim hμ hν)
def tens : Moment n := ⟨μ.e.tens ν.e, fun i => μ.p i.1 * ν.p i.2⟩
lemma value_tens (g : GL n R) :
    (μ.tens ν).value g = vecTensor (μ.value g) (ν.value g) :=
  funext fun _ => _root_.map_mul (aeval (glEntries g)) _ _
variable {μ ν} in
lemma Works.tens {g : GL n R} (hμ : μ.Works g) (hν : ν.Works g) : (μ.tens ν).Works g := by
  rw [Works, value_tens, value_tens]
  exact (kronecker_mulVec_vecTensor ..).trans
    (congrArg₂ (fun x y => vecTensor x y) hμ hν)
lemma poly_tens (i : μ.idx) (j : ν.idx) :
    (μ.tens ν).poly R (i,j) = μ.poly R i * ν.poly R j :=
  _root_.map_mul (MvPolynomial.map (Int.castRingHom R)) _ _
def span (T : Type*) [CommRing T] : Submodule T (MvPolynomial (Bool × n × n) T) :=
  Submodule.span T (Set.range (μ.poly T))
open scoped Pointwise in
lemma span_tens :
    (μ.tens ν).span R = μ.span R * ν.span R := by
  unfold span
  rw [Submodule.span_mul_span]
  have h : Set.range ((μ.tens ν).poly R) =
      Set.range (μ.poly R) * Set.range (ν.poly R) := by
    ext x
    constructor
    · rintro ⟨⟨i, j⟩, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, (poly_tens ..).symm⟩
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨(i,j), poly_tens ..⟩
  rw [h]
lemma range_one_poly :
    Set.range ((one (n := n)).poly R) = {1} := by
  change Set.range (fun _ : Unit => MvPolynomial.map _ 1) = _
  simp
lemma span_one : (one (n := n)).span R = 1 := by
  rw [span, range_one_poly]
  exact Submodule.one_eq_span.symm
def col (j : n) : Moment n := ⟨.x, fun i => X (false,i,j)⟩
def dualCol (j : n) : Moment n := ⟨.dual .x, fun i => X (true,j,i)⟩
lemma value_col (g : GL n R) (j : n) :
    (col j).value g = g.val.col j :=
  funext fun i => aeval_X (glEntries g) (false,i,j)
lemma value_dualCol (g : GL n R) (j : n) :
    (dualCol j).value g = (glDual g).val.col j :=
  funext fun i => aeval_X (glEntries g) (true,j,i)
lemma works_col (g : GL n R) (j : n) : (col j).Works g := by
  rw [Works, value_col, value_col, Units.val_one]
  exact congrArg (fun M : Matrix n n R => M.col j) (_root_.mul_one g.val)
lemma works_dualCol (g : GL n R) (j : n) : (dualCol j).Works g := by
  rw [Works, value_dualCol, value_dualCol, _root_.map_one, Units.val_one]
  exact congrArg (fun M : Matrix n n R => M.col j) (_root_.mul_one (glDual g).val)
def seed (l : List n) : Moment n :=
  l.foldr (fun j ν => ((col j).plus (dualCol j)).plus ν) one
lemma works_seed (g : GL n R) (l : List n) : (seed l).Works g := by
  induction l with
  | nil => exact works_one g
  | cons j l ih => exact ((works_col g j).plus (works_dualCol g j)).plus ih
open Set in
lemma range_seed_poly_aux (l : List n) :
    range ((seed l).poly R) =
      insert 1 (⋃ j ∈ l, range (fun i => X (false,i,j)) ∪ range (fun i => X (true,j,i))) := by
  induction l with
  | nil => simpa [seed] using (range_one_poly (n := n) (R := R))
  | cons j l ih =>
    have hadd (a b : Moment n) :
        range ((a.plus b).poly R) = range (a.poly R) ∪ range (b.poly R) := by
      ext x
      exact ⟨fun ⟨i, hi⟩ => by
        cases i with
        | inl i => exact .inl ⟨i, hi⟩
        | inr i => exact .inr ⟨i, hi⟩,
        fun h => by
          rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
          · exact ⟨.inl i, hi⟩
          · exact ⟨.inr i, hi⟩⟩
    change range ((((col j).plus (dualCol j)).plus (seed l)).poly R) = _
    rw [hadd, hadd, ih, union_insert]
    unfold poly
    simp [col, dualCol]
open Set in
lemma range_seed_poly {l : List n} (hl : ∀ i, i ∈ l) :
    range ((seed l).poly R) = insert 1 (range X) := by
  rw [range_seed_poly_aux]
  apply congrArg
  ext q
  simp only [mem_iUnion, mem_union, mem_range]
  constructor
  · rintro ⟨j, _, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩ <;> exact ⟨_, rfl⟩
  · rintro ⟨⟨b, i, j⟩, rfl⟩
    cases b
    · exact ⟨j, hl _, .inl ⟨i, rfl⟩⟩
    · exact ⟨i, hl _, .inr ⟨j, rfl⟩⟩
def full (l : List n) : ℕ → Moment n
  | 0 => one
  | d+1 => (full l d).tens (seed l)
theorem works_full (g : GL n R) (l : List n) (d : ℕ) :
    (full l d).Works g := by
  induction d with
  | zero => exact works_one _
  | succ d ih => exact ih.tens (works_seed ..)
theorem span_full {l : List n} (hl : ∀ i, i ∈ l) (d : ℕ) :
    (full l d).span R = restrictTotalDegree (Bool × n × n) R d := by
  rw [restrictTotalDegree_eq_span_pow]
  induction d with
  | zero => rw [full, span_one, pow_zero]
  | succ d ih => rw [full, span_tens, ih, pow_succ, span, range_seed_poly hl]
def expand : (μ.idx → R) →ₗ[R] MvPolynomial (Bool × n × n) R :=
  Fintype.linearCombination R (μ.poly R)
theorem expand_apply (v : μ.idx → R) :
    μ.expand v = ∑ i, v i • μ.poly R i :=
  Fintype.linearCombination_apply ..
theorem range_expand :
    (μ.expand (R := R)).range = μ.span R :=
  Fintype.range_linearCombination ..
theorem map_expand (f : R →+* S) (v : μ.idx → R) :
    MvPolynomial.map f (μ.expand v) = μ.expand (f ∘ v) := by
  simp only [expand_apply, smul_eq_C_mul, _root_.map_sum, _root_.map_mul, map_C,
    Function.comp_apply, poly_map]
theorem aeval_expand [Algebra R S] (g : GL n S) (v : μ.idx → R) :
    aeval (glEntries g) (μ.expand v) = (algebraMap R S ∘ v) ⬝ᵥ μ.value g := by
  simp only [expand_apply, smul_eq_C_mul, _root_.map_sum, _root_.map_mul, aeval_C,
    aeval_poly, dotProduct, Function.comp_apply]
theorem exists_expand_full_iff {l : List n} (hl : ∀ i, i ∈ l) (d : ℕ)
    (p : MvPolynomial (Bool × n × n) R) :
    (∃ v, (full l d).expand v = p) ↔ p.totalDegree ≤ d := by
  rw [← LinearMap.mem_range, range_expand, span_full hl, mem_restrictTotalDegree]
end Moment
theorem exists_coeff_polys (n : Type) [DecidableEq n] [Fintype n] (d : ℕ) :
    ∃ (e : TensorExpr) (u : e.idx n → ℤ),
      ∀ (K : Type*) [CommRing K] (p : MvPolynomial (Bool × n × n) K),
        p.totalDegree ≤ d → ∃ v : e.idx n → K,
          ∀ (L : Type*) [CommRing L] [Algebra K L] (g : GL n L),
            aeval (glEntries g) p =
              (algebraMap K L ∘ v) ⬝ᵥ ((e.eval g).val *ᵥ (fun i => (u i : L))) := by
  let l : List n := Finset.univ.toList
  let μ := Moment.full l d
  refine ⟨μ.e, μ.input, ?_⟩
  intro K _ p hp
  have hl : ∀ i, i ∈ l := by simp [l]
  obtain ⟨v, rfl⟩ := (Moment.exists_expand_full_iff hl d p).mpr hp
  refine ⟨v, ?_⟩
  intro L _ _ g
  rw [Moment.aeval_expand, ← (Moment.works_full g l d).input_eq]
universe u v in
theorem exists_coeff_poly {K : Type u} [CommRing K] (p : MvPolynomial (Bool × n × n) K) :
    ∃ (e : TensorExpr) (u v : e.idx n → K),
      ∀ (L : Type v) [CommRing L] [Algebra K L] (g : GL n L),
        aeval (glEntries g) p =
          (algebraMap K L ∘ v) ⬝ᵥ ((e.eval g).val *ᵥ (algebraMap K L ∘ u)) := by
  obtain ⟨e, u, h⟩ := exists_coeff_polys.{u,v} n p.totalDegree
  obtain ⟨w, hw⟩ := h K p le_rfl
  refine ⟨e, fun i => (u i : K), w, ?_⟩
  intro L _ _ g
  rw [hw L g, show algebraMap K L ∘ (fun i => (u i : K)) = (fun i => (u i : L)) from
    funext fun _ => _root_.map_intCast _ _]
end OAI361461.Groups
end
end
section
noncomputable section
namespace OAI361461.Groups
open Matrix MvPolynomial
variable {n : Type} [DecidableEq n] [Fintype n]
theorem regular_glEntries : Regular (glEntries (R := ℂ) (n := n)) := by
  apply regular_pi
  rintro ⟨(_|_), i, j⟩
  · change Regular (fun x : GL n ℂ => x.val i j)
    exact (regular_apply j).comp ((regular_apply i).comp (regular_units_val (Y := Matrix n n ℂ)))
  · change Regular (fun x : GL n ℂ => (x⁻¹).val i j)
    exact (regular_apply j).comp ((regular_apply i).comp (regular_units_inv (Y := Matrix n n ℂ)))
theorem zInducing_glEntries : ZInducing (glEntries (R := ℂ) (n := n)) := by
  let read (x : Bool × n × n → ℂ) (b : Bool) := Matrix.of fun i j => x (b,i,j)
  have hr (b : Bool) : Regular (fun x => read x b) := by
    unfold read
    exact regular_pi fun i => regular_pi fun j => regular_apply (b, i, j)
  exact zInducing_units.of_factors regular_glEntries ((hr false).prodMk (hr true)) (fun _ => rfl)
theorem twist_glEntries (σ : GalC) (x : GL n ℂ) :
    twist σ (glEntries x) = glEntries (twist σ x) := by
  rw [twist_gl_eq_map, glEntries_map]
  rfl
theorem equivariantOver_glEntries {K : Type} [Field K] [Algebra K ℂ] :
    EquivariantOver K (glEntries (R := ℂ) (n := n)) :=
  fun σ _ x => twist_glEntries σ x
theorem regular_GL_iff {f : GL n ℂ → ℂ} :
    Regular f ↔ ∃ p : MvPolynomial (Bool × n × n) ℂ,
      ∀ x, aeval (glEntries x) p = f x :=
  zInducing_glEntries.regular_iff_polynomial
theorem regular_GL_on_iff {s : Set (GL n ℂ)} {f : s → ℂ} :
    Regular f ↔ ∃ p : MvPolynomial (Bool × n × n) ℂ,
      ∀ x : s, aeval (glEntries x.val) p = f x :=
  (zInducing_glEntries.restrict s).regular_iff_polynomial
theorem Regular.exists_coeff {f : GL n ℂ → ℂ} (hf : Regular f) :
    ∃ (e : TensorExpr) (u v : e.idx n → ℂ),
      ∀ g, f g = v ⬝ᵥ ((e.eval g).val *ᵥ u) := by
  obtain ⟨p, hp⟩ := regular_GL_iff.mp hf
  obtain ⟨e, u, v, h⟩ := exists_coeff_poly.{0,0} p
  exact ⟨e, u, v, fun g => (hp g).symm.trans (h ℂ g)⟩
theorem Regular.exists_coeff_on {s : Set (GL n ℂ)} {f : s → ℂ} (hf : Regular f) :
    ∃ (e : TensorExpr) (u v : e.idx n → ℂ),
      ∀ g : s, f g = v ⬝ᵥ ((e.eval g.val).val *ᵥ u) := by
  obtain ⟨p, hp⟩ := regular_GL_on_iff.mp hf
  obtain ⟨e, u, v, h⟩ := exists_coeff_poly.{0,0} p
  exact ⟨e, u, v, fun g => (hp g).symm.trans (h ℂ g.val)⟩
variable {ι : Type*} [Finite ι]
lemma exists_coeff_poly_family {K : Type} [CommRing K] [Algebra K ℂ]
    (p : ι → MvPolynomial (Bool × n × n) K) :
    ∃ (e : TensorExpr) (u : e.idx n → K) (v : ι → e.idx n → K),
      ∀ i (g : GL n ℂ), aeval (glEntries g) (p i) =
        (algebraMap K ℂ ∘ v i) ⬝ᵥ ((e.eval g).val *ᵥ (algebraMap K ℂ ∘ u)) := by
  obtain ⟨d, hd⟩ := (Set.finite_range fun i => (p i).totalDegree).bddAbove
  obtain ⟨e, u, h⟩ := exists_coeff_polys.{0,0} n d
  choose v hv using fun i => h K (p i) (hd ⟨i, rfl⟩)
  refine ⟨e, fun j => (u j : K), v, fun i g => ?_⟩
  rw [hv i ℂ g, show algebraMap K ℂ ∘ (fun i => (u i : K)) = (fun i => (u i : ℂ)) from
    funext fun _ => _root_.map_intCast _ _]
lemma exists_coeff_on_family {s : Set (GL n ℂ)} {f : ι → s → ℂ} (hf : ∀ i, Regular (f i)) :
    ∃ (e : TensorExpr) (u : e.idx n → ℂ) (v : ι → e.idx n → ℂ),
      ∀ i (g : s), f i g = v i ⬝ᵥ ((e.eval g.val).val *ᵥ u) := by
  choose p hp using fun i => regular_GL_on_iff.mp (hf i)
  obtain ⟨e, u, v, h⟩ := exists_coeff_poly_family p
  exact ⟨e, u, v, fun i g => (hp i g).symm.trans (h i g.val)⟩
end OAI361461.Groups
end
end
section
noncomputable section
namespace OAI361461.Groups
open Set
open scoped TensorProduct
variable {X : Type} [HasSigma X] {K : Type} [Field K] [Algebra K ℂ]
variable {s : Set X} {ι : Type}
theorem DefinedOver.mem_span_iff (hs : DefinedOver K s)
    {f : s → ℂ} (hf : RationalOn K f)
    {u : Set (s → ℂ)} (hu : ∀ g ∈ u, RationalOn K g) :
    f ∈ Submodule.span ℂ u ↔ f ∈ Submodule.span K u := by
  refine ⟨fun h => ?_, fun h => Submodule.span_subset_span K ℂ u h⟩
  obtain ⟨b, hb, e, li⟩ := exists_linearIndependent ℂ u
  rw [← e, ← Subtype.range_val (s := b)] at h
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  rw [Finsupp.sum] at hc
  rw [← hc]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hci : IsRationalPoint K (c i) := by
    intro σ hσ
    apply sub_eq_zero.mp
    refine linearIndependent_iff'.mp li _ (fun j => σ (c j) - c j) ?_ i hi
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    rw [hc, sub_eq_zero]
    funext x
    let y : s := ⟨_, hs σ.symm hσ.symm x.prop⟩
    have hy : twist σ y.val = x.val := twist_twist_symm ..
    rw [← hf.twist_eq hσ hy, ← hc]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, twist_complex, map_sum, map_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← (hu _ (hb j.prop)).twist_eq hσ hy]
    rfl
  obtain ⟨a, ha⟩ := isRationalPoint_iff.mp hci
  rw [← ha, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hb i.prop))
theorem DefinedOver.linearIndependent_iff (hs : DefinedOver K s)
    {f : ι → s → ℂ} (hf : ∀ i, RationalOn K (f i)) :
    LinearIndependent ℂ f ↔ LinearIndependent K f := by
  simp only [linearIndependent_iff_notMem_span]
  refine forall_congr' fun i => not_congr (hs.mem_span_iff (hf i) ?_)
  rintro _ ⟨j,-,rfl⟩
  exact hf j
theorem DefinedOver.mem_adjoin_iff (hs : DefinedOver K s)
    {f : s → ℂ} (hf : RationalOn K f)
    {u : Set (s → ℂ)} (hu : ∀ g ∈ u, RationalOn K g) :
    f ∈ Algebra.adjoin ℂ u ↔ f ∈ Algebra.adjoin K u := by
  rw [← Subalgebra.mem_toSubmodule, ← Subalgebra.mem_toSubmodule (Algebra.adjoin K u),
    Algebra.adjoin_eq_span, Algebra.adjoin_eq_span]
  apply hs.mem_span_iff hf
  intro g hg
  exact Submonoid.closure_induction hu (rationalOn_const isRationalPoint_one)
    (fun _ _ _ _ ha hb => ha.mul hb) hg
theorem eq_zero_of_conjugates {c : ι → ℂ} (li : LinearIndependent K c)
    {I : Finset ι} {a : ι → ℂ}
    (h : ∀ σ : GalC, Fixes σ K → ∑ i ∈ I, σ (c i) * a i = 0) :
    ∀ i ∈ I, a i = 0 := by
  let s := {x | ∃ σ : GalC, Fixes σ K ∧ twist σ c = x}
  have hs : DefinedOver K s := by
    rintro τ hτ _ ⟨σ,hσ,rfl⟩
    exact ⟨σ.trans τ, hσ.trans hτ, twist_trans ..⟩
  let x : s := ⟨c, .refl _, .refl _, twist_refl c⟩
  let f (i : ι) (y : s) := y.val i
  have lf : LinearIndependent ℂ f :=
    (hs.linearIndependent_iff (fun _ _ _ _ _ _ => rfl)).mpr
      (LinearIndependent.of_comp (LinearMap.proj x) li)
  refine linearIndependent_iff'.mp lf I a ?_
  funext y
  obtain ⟨_, σ, hσ, rfl⟩ := y
  simpa [Finset.sum_apply, f, mul_comm] using h σ hσ
theorem DefinedOver.eq_zero_of_sum (hs : DefinedOver K s)
    {I : Finset ι} {c : ι → ℂ} (li : LinearIndependent K c)
    {f : ι → s → ℂ} (hf : ∀ i, RationalOn K (f i))
    (h : ∀ x, ∑ i ∈ I, c i * f i x = 0) :
    ∀ i ∈ I, f i = 0 := by
  intro i hi
  funext x
  refine eq_zero_of_conjugates li (a := fun j => f j x) ?_ i hi
  intro σ hσ
  let y : s := ⟨_, hs σ.symm hσ.symm x.prop⟩
  have hy : twist σ y.val = x.val := twist_twist_symm ..
  simp_rw [← fun j => (hf j).twist_eq hσ hy, twist_complex,
    ← map_mul, ← map_sum, h, map_zero]
theorem twist_mv_aeval {σ : GalC} (h : Fixes σ K) (x : ι → ℂ) (p : MvPolynomial ι K) :
    twist σ (MvPolynomial.aeval x p) = MvPolynomial.aeval (twist σ x) p :=
  MvPolynomial.comp_aeval_apply x h.algEquiv.toAlgHom p
theorem EquivariantOver.mv_aeval {g : X → ι → ℂ}
    (hg : EquivariantOver K g) (p : MvPolynomial ι K) :
    EquivariantOver K (fun x => MvPolynomial.aeval (g x) p) := by
  intro σ h x
  rw [twist_mv_aeval h, hg σ h]
theorem RationalOn.mv_aeval {g : s → ι → ℂ}
    (hg : RationalOn K g) (p : MvPolynomial ι K) :
    RationalOn K (fun x => MvPolynomial.aeval (g x) p) :=
  (equivariantOver_id.mv_aeval p).comp_rationalOn hg
variable [Preaffine X]
theorem mem_rcoords_iff {f : s → ℂ} :
    f ∈ rcoords K s ↔ Regular f ∧ RationalOn K f := by rw [regular_iff]; rfl
theorem Regular.mem_rcoords {f : s → ℂ} (hf : Regular f) (hr : RationalOn K f) :
    f ∈ rcoords K s := mem_rcoords_iff.mpr ⟨hf, hr⟩
theorem regular_rcoord (f : rcoords K s) : Regular f.val :=
  (mem_rcoords_iff.mp f.prop).1
theorem rationalOn_rcoord (f : rcoords K s) : RationalOn K f.val := f.prop.2
def Regular.rcoord {f : s → ℂ} (hf : Regular f) (hr : RationalOn K f) : rcoords K s :=
  ⟨f, hf.mem_rcoords hr⟩
@[simp] theorem Regular.rcoord_val {f : s → ℂ} (hf : Regular f) (hr : RationalOn K f) :
    (hf.rcoord hr).val = f := rfl
theorem rcoords_complex : rcoords ℂ s = coords s := by
  ext
  simp [mem_rcoords_iff, regular_iff]
def rcoordsMap (K : Type) [Field K] [Algebra K ℂ] (s : Set X) :
    rcoords K s →ₐ[K] coords s :=
  (rcoords K s).val.codRestrict ((coords s).restrictScalars K) (fun f => f.prop.1)
@[simp] theorem rcoordsMap_val (f : rcoords K s) :
    (rcoordsMap K s f).val = f.val := rfl
theorem rcoordsMap_injective : Function.Injective (rcoordsMap K s) :=
  fun _ _ h => Subtype.ext (congrArg (fun f : coords s => f.val) h)
def rpoint (K : Type) [Field K] [Algebra K ℂ] (x : s) :
    rcoords K s →ₐ[K] ℂ :=
  ((point x).restrictScalars K).comp (rcoordsMap K s)
@[simp] theorem rpoint_apply (x : s) (f : rcoords K s) : rpoint K x f = f.val x := rfl
theorem rcoord_mv_aeval_apply (f : ι → rcoords K s) (p : MvPolynomial ι K) (x : s) :
    (MvPolynomial.aeval f p).val x = MvPolynomial.aeval (fun i => (f i).val x) p :=
  MvPolynomial.comp_aeval_apply f (rpoint K x) p
theorem DefinedOver.adjoin_rcoords (hs : DefinedOver K s)
    {u : Set (s → ℂ)} (hu : ∀ f ∈ u, RationalOn K f) (h : Algebra.adjoin ℂ u = coords s) :
    Algebra.adjoin K u = rcoords K s := by
  apply le_antisymm
  · refine Algebra.adjoin_le (fun f hf => ⟨?_, hu _ hf⟩)
    rw [← h]
    exact Algebra.subset_adjoin hf
  · intro f hf
    apply (hs.mem_adjoin_iff hf.2 hu).mp
    rw [h]
    exact hf.1
theorem ZInducing.adjoin_rcoords {g : s → ι → ℂ}
    (hg : ZInducing g) (hr : RationalOn K g) (hs : DefinedOver K s) :
    Algebra.adjoin K (range fun i x => g x i) = rcoords K s :=
  hs.adjoin_rcoords (forall_mem_range.mpr (rationalOn_pi_iff.mp hr))
    (zInducing_pi_complex_iff.mp hg)
theorem ZInducing.adjoin_eq_top_rcoords {f : ι → rcoords K s}
    (hf : ZInducing fun x i => (f i).val x) (hs : DefinedOver K s) :
    Algebra.adjoin K (range f) = ⊤ := by
  apply Subalgebra.map_injective (f := (rcoords K s).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, ← range_comp, Algebra.map_top, Subalgebra.range_val]
  exact hf.adjoin_rcoords (rationalOn_pi_iff.mpr fun _ => rationalOn_rcoord _) hs
theorem ZInducing.surjective_aeval_rcoords {f : ι → rcoords K s}
    (hf : ZInducing fun x i => (f i).val x) (hs : DefinedOver K s) :
    Function.Surjective (MvPolynomial.aeval (R := K) f) := by
  rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range]
  exact hf.adjoin_eq_top_rcoords hs
theorem ZInducing.mem_rcoords_iff {g : s → ι → ℂ}
    (hg : ZInducing g) (hr : RationalOn K g) (hs : DefinedOver K s)
    {f : s → ℂ} :
    f ∈ rcoords K s ↔ ∃ p : MvPolynomial ι K, ∀ x, MvPolynomial.aeval (g x) p = f x := by
  constructor
  · intro hf
    let v i := (hg.regular.apply i).rcoord (rationalOn_pi_iff.mp hr i)
    obtain ⟨p,hp⟩ := hg.surjective_aeval_rcoords (f := v) hs ⟨f,hf⟩
    exact ⟨p, fun x => (rcoord_mv_aeval_apply v p x).symm.trans
      (congrFun (congrArg Subtype.val hp) x)⟩
  · rintro ⟨p,hp⟩
    rw [← funext hp]
    exact (hg.regular.mv_aeval p).mem_rcoords (hr.mv_aeval p)
theorem ZInducing.regular_rationalOn_iff {g : s → ι → ℂ}
    (hg : ZInducing g) (hr : RationalOn K g) (hs : DefinedOver K s)
    {f : s → ℂ} :
    Regular f ∧ RationalOn K f ↔
      ∃ p : MvPolynomial ι K, ∀ x, MvPolynomial.aeval (g x) p = f x :=
  Groups.mem_rcoords_iff.symm.trans (hg.mem_rcoords_iff hr hs)
theorem ZInducing.regular_equivariantOver_iff {g : X → ι → ℂ}
    (hg : ZInducing g) (hr : EquivariantOver K g) {f : X → ℂ} :
    Regular f ∧ EquivariantOver K f ↔
      ∃ p : MvPolynomial ι K, ∀ x, MvPolynomial.aeval (g x) p = f x := by
  constructor
  · rintro ⟨hf,he⟩
    obtain ⟨p,hp⟩ := ((hg.restrict univ).regular_rationalOn_iff
      (hr.restrict _) definedOver_univ).mp ⟨hf.restrict univ, he.restrict _⟩
    exact ⟨p, fun x => hp ⟨x,trivial⟩⟩
  · rintro ⟨p,hp⟩
    rw [← funext hp]
    exact ⟨hg.regular.mv_aeval p, hr.mv_aeval p⟩
variable [RationalFrame X]
theorem Regular.exists_extend_equivariantOver (hs : DefinedOver K s)
    {f : s → ℂ} (hf : Regular f) (hr : RationalOn K f) :
    ∃ g : X → ℂ, Regular g ∧ EquivariantOver K g ∧ ∀ x : s, g x = f x := by
  obtain ⟨ι,p,hp,hpr⟩ := exists_zInducing_rat X
  obtain ⟨q,hq⟩ := ((hp.restrict s).regular_rationalOn_iff
    ((hpr.of_rat K).restrict s) hs).mp ⟨hf,hr⟩
  exact ⟨_, hp.regular.mv_aeval q, (hpr.of_rat K).mv_aeval q, hq⟩
theorem DefinedOver.fg_rcoords [ZFiniteType X] (hs : DefinedOver K s) :
    (rcoords K s).FG := by
  obtain ⟨n,p,hp,hpr⟩ := exists_zInducing_fin_rat (ZFiniteType.fg X)
  exact Subalgebra.fg_def.mpr
    ⟨_, finite_range _, (hp.restrict s).adjoin_rcoords ((hpr.of_rat K).restrict s) hs⟩
theorem DefinedOver.finiteType_rcoords [ZFiniteType X] (hs : DefinedOver K s) :
    Algebra.FiniteType K (rcoords K s) :=
  (Subalgebra.fg_iff_finiteType _).mp hs.fg_rcoords
theorem adjoin_rcoords_eq_coords :
    Algebra.adjoin ℂ (rcoords K s : Set (s → ℂ)) = coords s := by
  refine le_antisymm (Algebra.adjoin_le fun _ hf => hf.1) ?_
  obtain ⟨ι,p,hp,hpr⟩ := exists_zInducing_rat X
  rw [← zInducing_pi_complex_iff.mp (hp.restrict s)]
  exact Algebra.adjoin_mono (range_subset_iff.mpr fun i =>
    ((hp.regular.apply i).restrict s).mem_rcoords
      ((equivariantOver_pi_iff.mp hpr i).of_rat K |>.restrict s))
theorem zInducing_rcoords :
    ZInducing (fun x (f : rcoords K s) => f.val x) :=
  zInducing_of_adjoin (adjoin_rcoords_eq_coords (K := K))
theorem adjoin_range_rcoordsMap :
    Algebra.adjoin ℂ (range (rcoordsMap K s)) = ⊤ :=
  zInducing_coord_iff.mp zInducing_rcoords
theorem span_range_rcoordsMap :
    Submodule.span ℂ (range (rcoordsMap K s)) = ⊤ := by
  rw [← show (⊤ : Subalgebra ℂ (coords s)).toSubmodule = ⊤ from rfl,
    ← adjoin_range_rcoordsMap (K := K), Algebra.adjoin_eq_span]
  exact congrArg (fun u : Submonoid (coords s) => Submodule.span ℂ (u : Set (coords s)))
    (Submonoid.closure_eq (rcoordsMap K s).range.toSubmonoid).symm
theorem span_rcoords :
    Submodule.span ℂ (rcoords K s : Set (s → ℂ)) = (coords s).toSubmodule := by
  rw [← adjoin_rcoords_eq_coords (K := K), Algebra.adjoin_eq_span]
  exact congrArg (fun u : Submonoid (s → ℂ) => Submodule.span ℂ (u : Set (s → ℂ)))
    (Submonoid.closure_eq (rcoords K s).toSubmonoid).symm
theorem surjective_baseChange_rcoordsMap :
    Function.Surjective (AlgHom.liftEquiv K ℂ _ _ (rcoordsMap K s)) := by
  rw [← AlgHom.range_eq_top]
  apply top_unique
  conv_lhs => rw [← adjoin_range_rcoordsMap (K := K)]
  exact Algebra.adjoin_le (range_subset_iff.mpr fun f =>
    ⟨1 ⊗ₜ f, (AlgHom.liftEquiv_tmul ..).trans (one_smul ..)⟩)
omit [RationalFrame X] in
theorem DefinedOver.injective_baseChange_rcoordsMap (hs : DefinedOver K s) :
    Function.Injective (AlgHom.liftEquiv K ℂ _ _ (rcoordsMap K s)) := by
  apply (injective_iff_map_eq_zero _).mpr
  let b := Module.Free.chooseBasis K ℂ
  intro z hz
  obtain ⟨f,rfl⟩ := TensorProduct.eq_repr_basis_left b z
  rw [Finsupp.sum, map_sum] at hz
  simp_rw [AlgHom.liftEquiv_tmul] at hz
  have he (x : s) : ∑ i ∈ f.support, b i * (f i).val x = 0 := by
    simpa [smul_eq_mul] using congrArg (point x) hz
  apply Finset.sum_eq_zero
  intro i hi
  have hv := hs.eq_zero_of_sum b.linearIndependent (fun j => rationalOn_rcoord (f j)) he i hi
  rw [show f i = 0 from Subtype.ext hv]
  exact TensorProduct.tmul_zero _ _
def DefinedOver.baseChange (hs : DefinedOver K s) :
    ℂ ⊗[K] rcoords K s ≃ₐ[ℂ] coords s :=
  AlgEquiv.ofBijective _
    ⟨hs.injective_baseChange_rcoordsMap, surjective_baseChange_rcoordsMap⟩
@[simp] theorem DefinedOver.baseChange_tmul (hs : DefinedOver K s)
    (z : ℂ) (f : rcoords K s) :
    hs.baseChange (z ⊗ₜ f) = z • rcoordsMap K s f :=
  AlgHom.liftEquiv_tmul (rcoordsMap K s) z f
@[simp] theorem DefinedOver.baseChange_symm_rcoordsMap (hs : DefinedOver K s)
    (f : rcoords K s) :
    hs.baseChange.symm (rcoordsMap K s f) = 1 ⊗ₜ f :=
  hs.baseChange.injective (by simp)
theorem exists_rcoords_sum (b : Module.Basis ι K ℂ) (f : coords s) :
    ∃ (I : Finset ι) (g : ι → rcoords K s),
      ∑ i ∈ I, b i • rcoordsMap K s (g i) = f := by
  obtain ⟨z,rfl⟩ := surjective_baseChange_rcoordsMap (K := K) f
  obtain ⟨g,rfl⟩ := TensorProduct.eq_repr_basis_left b z
  exact ⟨g.support, g, by simp [Finsupp.sum, AlgHom.liftEquiv_tmul]⟩
theorem Regular.exists_rationalOn_sum (b : Module.Basis ι K ℂ)
    {f : s → ℂ} (hf : Regular f) :
    ∃ (I : Finset ι) (g : ι → s → ℂ), (∀ i, Regular (g i)) ∧ (∀ i, RationalOn K (g i)) ∧
      ∀ x, ∑ i ∈ I, b i * g i x = f x := by
  obtain ⟨I,g,hg⟩ := exists_rcoords_sum b hf.coord
  refine ⟨I, fun i => (g i).val, fun _ => regular_rcoord _, fun _ => rationalOn_rcoord _,
    fun x => ?_⟩
  simpa [smul_eq_mul] using congrArg (point x) hg
theorem Regular.exists_equivariantOver_sum (b : Module.Basis ι K ℂ)
    {f : X → ℂ} (hf : Regular f) :
    ∃ (I : Finset ι) (g : ι → X → ℂ), (∀ i, Regular (g i)) ∧
      (∀ i, EquivariantOver K (g i)) ∧ ∀ x, ∑ i ∈ I, b i * g i x = f x := by
  obtain ⟨I,g,hg,hr,h⟩ := (hf.restrict univ).exists_rationalOn_sum b
  have he : Regular (fun x => (⟨x,trivial⟩ : (univ : Set X))) := regular_id.subtype_mk _
  exact ⟨I, _, fun i => (hg i).comp he, fun i σ hσ x => hr i σ hσ x _ _, fun x => h _⟩
variable {x : X}
omit [RationalFrame X] in
theorem Regular.eq_zero_of_mem_zClosureOver {f : X → ℂ} (hf : Regular f)
    (he : EquivariantOver K f) (h : ∀ y ∈ s, f y = 0) (hx : x ∈ zClosureOver K s) :
    f x = 0 :=
  zClosureOver_minimal h hf.zClosed_eq_zero
    ((definedOver_singleton_iff.mpr isRationalPoint_zero).preimage he) hx
theorem ZClosed.exists_equivariantOver (hs : ZClosed s) (hd : DefinedOver K s) (hx : x ∉ s) :
    ∃ f : X → ℂ, Regular f ∧ EquivariantOver K f ∧ (∀ y ∈ s, f y = 0) ∧ f x ≠ 0 := by
  obtain ⟨f,hf,hfx⟩ := hs.exists_coord hx
  let b := Module.Free.chooseBasis K ℂ
  obtain ⟨I,g,hg,hr,h⟩ := (regular_coord f).exists_equivariantOver_sum b
  have hz := hd.eq_zero_of_sum (I := I) b.linearIndependent (fun i => (hr i).restrict s)
    (fun y => (h _).trans (hf _ y.prop))
  obtain ⟨i,hi,hix⟩ : ∃ i ∈ I, g i x ≠ 0 := by
    by_contra! hc
    exact hfx ((h x).symm.trans (Finset.sum_eq_zero fun i hi => by rw [hc i hi, mul_zero]))
  exact ⟨_,hg i,hr i,fun y hy => congrFun (hz i hi) ⟨y,hy⟩,hix⟩
theorem mem_zClosureOver_iff :
    x ∈ zClosureOver K s ↔
      ∀ f : X → ℂ, Regular f → EquivariantOver K f → (∀ y ∈ s, f y = 0) → f x = 0 := by
  refine ⟨fun hx _ hf he h => hf.eq_zero_of_mem_zClosureOver he h hx, fun h => ?_⟩
  by_contra hc
  obtain ⟨f,hf,he,hz,hn⟩ :=
    zClosed_zClosureOver.exists_equivariantOver definedOver_zClosureOver hc
  exact hn (h f hf he fun _ hy => hz _ (subset_zClosureOver hy))
theorem ZInducing.mem_zClosureOver_iff_polynomial {g : X → ι → ℂ}
    (hg : ZInducing g) (hr : EquivariantOver K g) :
    x ∈ zClosureOver K s ↔
      ∀ p : MvPolynomial ι K, (∀ y ∈ s, MvPolynomial.aeval (g y) p = 0) →
        MvPolynomial.aeval (g x) p = 0 := by
  rw [mem_zClosureOver_iff]
  refine ⟨fun h p => h _ (hg.regular.mv_aeval p) (hr.mv_aeval p), fun h f hf he => ?_⟩
  obtain ⟨p,hp⟩ := (hg.regular_equivariantOver_iff hr).mp ⟨hf,he⟩
  rw [← funext hp]
  exact h p
theorem DefinedOver.mem_zClosureOver_iff_rcoords
    (hs : DefinedOver K s) {t : Set s} {y : s} :
    y.val ∈ zClosureOver K (Subtype.val '' t) ↔
      ∀ f : rcoords K s, (∀ z ∈ t, f.val z = 0) → f.val y = 0 := by
  rw [mem_zClosureOver_iff]
  constructor
  · intro h f hf
    obtain ⟨g,hg,he,e⟩ := (regular_rcoord f).exists_extend_equivariantOver hs (rationalOn_rcoord f)
    rw [← e y]
    apply h g hg he
    rintro _ ⟨z,hz,rfl⟩
    rw [e z, hf z hz]
  · intro h f hf he hf0
    exact h ((hf.restrict s).rcoord (he.restrict s)) (fun _ hz => hf0 _ (mem_image_of_mem _ hz))
theorem ZInducing.mem_zClosureOver_iff_polynomial_on {g : s → ι → ℂ}
    (hg : ZInducing g) (hr : RationalOn K g) (hs : DefinedOver K s)
    {t : Set s} {y : s} :
    y.val ∈ zClosureOver K (Subtype.val '' t) ↔
      ∀ p : MvPolynomial ι K, (∀ z ∈ t, MvPolynomial.aeval (g z) p = 0) →
        MvPolynomial.aeval (g y) p = 0 := by
  rw [hs.mem_zClosureOver_iff_rcoords]
  refine ⟨fun h p => h ((hg.regular.mv_aeval p).rcoord (hr.mv_aeval p)), fun h f => ?_⟩
  obtain ⟨p,hp⟩ := (hg.mem_rcoords_iff hr hs).mp f.prop
  rw [← funext hp]
  exact h p
section
variable {A : Type*} [Semiring A] [Algebra K A] [Algebra ℂ A] [IsScalarTower K ℂ A]
def DefinedOver.lift (hs : DefinedOver K s) (f : rcoords K s →ₐ[K] A) :
    coords s →ₐ[ℂ] A :=
  (AlgHom.liftEquiv K ℂ _ _ f).comp hs.baseChange.symm.toAlgHom
@[simp] theorem DefinedOver.lift_rcoordsMap (hs : DefinedOver K s)
    (f : rcoords K s →ₐ[K] A) (g : rcoords K s) :
    hs.lift f (rcoordsMap K s g) = f g := by
  simp [lift, AlgHom.liftEquiv_tmul]
end
theorem rcoordsMap_algHom_ext {A : Type*} [Semiring A] [Algebra ℂ A]
    {f g : coords s →ₐ[ℂ] A} (h : ∀ i, f (rcoordsMap K s i) = g (rcoordsMap K s i)) :
    f = g := by
  apply AlgHom.ext_of_adjoin_eq_top (adjoin_range_rcoordsMap (K := K))
  rintro _ ⟨i,rfl⟩
  exact h i
theorem rpoint_injective [ZSeparated s] :
    Function.Injective (rpoint K : s → _) :=
  fun _ _ h => (zInducing_rcoords (K := K)).injective (funext (DFunLike.congr_fun h))
theorem DefinedOver.bijective_rpoint [Affine s] (hs : DefinedOver K s) :
    Function.Bijective (rpoint K : s → _) := by
  refine ⟨rpoint_injective, fun f => ?_⟩
  obtain ⟨x,hx⟩ := (Affine.bijective_point _).2 (hs.lift f)
  exact ⟨x, AlgHom.ext fun g =>
    (DFunLike.congr_fun hx (rcoordsMap K s g)).trans (hs.lift_rcoordsMap f g)⟩
theorem exists_extension_complex (R : Type) [CommRing R] [Algebra K R] :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (_ : Algebra ℂ A)
      (_ : IsScalarTower K ℂ A) (j : R →ₐ[K] A), Function.Injective j :=
  ⟨ℂ ⊗[K] R, inferInstance, inferInstance, inferInstance, inferInstance,
    Algebra.TensorProduct.includeRight,
    Algebra.TensorProduct.includeRight_injective (algebraMap K ℂ).injective⟩
theorem DefinedOver.comap_map_rcoordsMap (hs : DefinedOver K s) (I : Ideal (rcoords K s)) :
    Ideal.comap (rcoordsMap K s) (I.map (rcoordsMap K s)) = I := by
  obtain ⟨A,_,_,_,_,j,hj⟩ := exists_extension_complex (K := K) (rcoords K s ⧸ I)
  let f := hs.lift (j.comp (Ideal.Quotient.mkₐ K I))
  have hf (g : rcoords K s) : rcoordsMap K s g ∈ RingHom.ker f ↔ g ∈ I := by
    rw [RingHom.mem_ker, hs.lift_rcoordsMap, AlgHom.comp_apply,
      map_eq_zero_iff j hj]
    exact Ideal.Quotient.eq_zero_iff_mem
  have le : I.map (rcoordsMap K s) ≤ RingHom.ker f :=
    Ideal.map_le_iff_le_comap.mpr fun g hg => (hf g).mpr hg
  exact le_antisymm (fun g hg => (hf g).mp (le hg)) Ideal.le_comap_map
theorem DefinedOver.rcoordsMap_mem_map_iff (hs : DefinedOver K s)
    {I : Ideal (rcoords K s)} {f : rcoords K s} :
    rcoordsMap K s f ∈ I.map (rcoordsMap K s) ↔ f ∈ I := by
  rw [← Ideal.mem_comap, hs.comap_map_rcoordsMap]
end OAI361461.Groups
end
end
section
noncomputable section
namespace OAI361461.Groups
open Matrix MvPolynomial Set
variable {n : Type} [DecidableEq n] [Fintype n]
variable {s t : Set (GL n ℂ)} {x : GL n ℂ}
variable {K : Type} [Field K] [Algebra K ℂ]
variable {R : Type*} [CommRing R] [Algebra R ℂ]
theorem regular_equivariantOver_GL_iff {f : GL n ℂ → ℂ} :
    Regular f ∧ EquivariantOver K f ↔
      ∃ p : MvPolynomial (Bool × n × n) K, ∀ x, aeval (glEntries x) p = f x :=
  zInducing_glEntries.regular_equivariantOver_iff equivariantOver_glEntries
theorem regular_rationalOn_GL_iff (hs : DefinedOver K s) {f : s → ℂ} :
    Regular f ∧ RationalOn K f ↔
      ∃ p : MvPolynomial (Bool × n × n) K, ∀ x : s, aeval (glEntries x.val) p = f x :=
  (zInducing_glEntries.restrict s).regular_rationalOn_iff (equivariantOver_glEntries.restrict s) hs
theorem DefinedOver.exists_coeff_family {ι : Type*} [Finite ι]
    (hs : DefinedOver K s) {f : ι → s → ℂ}
    (hf : ∀ i, Regular (f i)) (hr : ∀ i, RationalOn K (f i)) :
    ∃ (e : TensorExpr) (u : e.idx n → K) (v : ι → e.idx n → K),
      ∀ i (g : s), f i g =
        (algebraMap K ℂ ∘ v i) ⬝ᵥ ((e.eval g.val).val *ᵥ (algebraMap K ℂ ∘ u)) := by
  choose p hp using fun i => (regular_rationalOn_GL_iff hs).mp ⟨hf i, hr i⟩
  obtain ⟨e, u, v, h⟩ := exists_coeff_poly_family p
  exact ⟨e, u, v, fun i g => (hp i g).symm.trans (h i g.val)⟩
theorem mem_zClosureOver_iff_GLRelations :
    x ∈ zClosureOver K s ↔ ∀ p ∈ GLRelations K s, aeval (glEntries x) p = 0 :=
  zInducing_glEntries.mem_zClosureOver_iff_polynomial equivariantOver_glEntries
theorem ZClosed.mem_iff_GLRelations (hs : ZClosed s) (hr : DefinedOver K s) :
    x ∈ s ↔ ∀ p ∈ GLRelations K s, aeval (glEntries x) p = 0 := by
  rw [← mem_zClosureOver_iff_GLRelations, hs.zClosureOver_eq hr]
theorem mem_zClosure_iff_GLRelations :
    x ∈ zClosure s ↔ ∀ p ∈ GLRelations ℂ s, aeval (glEntries x) p = 0 :=
  zInducing_glEntries.mem_zClosure_iff_polynomial
theorem GLRelations_anti (h : s ⊆ t) : GLRelations R t ≤ GLRelations R s :=
  fun _ hp _ hx => hp _ (h hx)
theorem GLRelations_le_iff :
    GLRelations K s ≤ GLRelations K t ↔ t ⊆ zClosureOver K s :=
  ⟨fun h _ hx => mem_zClosureOver_iff_GLRelations.mpr (fun _ hp => h hp _ hx),
    fun h _ hp _ hx => mem_zClosureOver_iff_GLRelations.mp (h hx) _ hp⟩
theorem GLRelations_le_iff_zClosureOver :
    GLRelations K s ≤ GLRelations K t ↔ zClosureOver K t ⊆ zClosureOver K s :=
  GLRelations_le_iff.trans
    ⟨fun h => zClosureOver_minimal h zClosed_zClosureOver definedOver_zClosureOver,
      subset_zClosureOver.trans⟩
theorem GLRelations_eq_iff :
    GLRelations K s = GLRelations K t ↔ zClosureOver K s = zClosureOver K t :=
  le_antisymm_iff.trans ((and_comm.trans (and_congr
    GLRelations_le_iff_zClosureOver GLRelations_le_iff_zClosureOver)).trans le_antisymm_iff.symm)
@[simp] theorem GLRelations_zClosureOver :
    GLRelations K (zClosureOver K s) = GLRelations K s :=
  GLRelations_eq_iff.mpr zClosureOver_zClosureOver
@[simp] theorem GLRelations_zClosure :
    GLRelations R (zClosure s) = GLRelations R s :=
  le_antisymm (GLRelations_anti subset_zClosure) (fun p hp =>
    zClosure_minimal hp (regular_glEntries.mv_aeval p).zClosed_eq_zero)
section
variable {ι σ : Type*} {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
theorem exists_poly_sum_map (b : Module.Basis ι A B) (p : MvPolynomial σ B) :
    ∃ (I : Finset ι) (q : ι → MvPolynomial σ A),
      p = ∑ i ∈ I, b i • MvPolynomial.map (algebraMap A B) (q i) := by
  obtain ⟨z, rfl⟩ := (MvPolynomial.algebraTensorAlgEquiv A B).surjective p
  obtain ⟨q, rfl⟩ := TensorProduct.eq_repr_basis_left b z
  exact ⟨q.support, q, by simp [Finsupp.sum]⟩
theorem support_subset_of_eq_sum_map {c : ι → B} (hli : LinearIndependent A c)
    {p : MvPolynomial σ B} {I : Finset ι} {q : ι → MvPolynomial σ A}
    (hp : p = ∑ i ∈ I, c i • MvPolynomial.map (algebraMap A B) (q i))
    {i} (hi : i ∈ I) :
    (q i).support ⊆ p.support := by
  intro d hd
  rw [mem_support_iff] at hd ⊢
  intro h
  apply hd
  refine linearIndependent_iff'.mp hli I (fun j => coeff d (q j)) ?_ i hi
  simpa [hp, coeff_sum, coeff_map, Algebra.smul_def, mul_comm] using h
end
section
variable {L : Type} [Field L] [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ]
theorem DefinedOver.eq_zero_of_poly_sum
    {X : Type} [HasSigma X] {u : Set X} (hu : DefinedOver K u)
    {σ ι : Type} {g : u → σ → ℂ} (hg : RationalOn K g)
    {c : ι → L} (hli : LinearIndependent K c) {q : ι → MvPolynomial σ K} {I : Finset ι}
    (h : ∀ x, aeval (g x) (∑ i ∈ I, c i • MvPolynomial.map (algebraMap K L) (q i)) = 0) :
    ∀ i ∈ I, ∀ x, aeval (g x) (q i) = 0 := by
  have hl' : LinearIndependent K (algebraMap L ℂ ∘ c) :=
    hli.map' (IsScalarTower.toAlgHom K L ℂ).toLinearMap
      (LinearMap.ker_eq_bot.mpr (algebraMap L ℂ).injective)
  intro i hi x
  refine congrFun (hu.eq_zero_of_sum hl' (fun i => hg.mv_aeval (q i)) ?_ i hi) x
  intro y
  simpa only [_root_.map_sum, _root_.map_mul, AlgHom.commutes, aeval_map_algebraMap,
    Algebra.smul_def, Function.comp_apply] using h y
theorem DefinedOver.mem_GLRelations_of_sum (hs : DefinedOver K s)
    {ι : Type} {c : ι → L} (hli : LinearIndependent K c)
    {q : ι → MvPolynomial (Bool × n × n) K} {I : Finset ι}
    (h : ∑ i ∈ I, c i • MvPolynomial.map (algebraMap K L) (q i) ∈ GLRelations L s) :
    ∀ i ∈ I, q i ∈ GLRelations K s :=
  fun i hi x hx => hs.eq_zero_of_poly_sum (equivariantOver_glEntries.restrict s)
    hli (fun y => h _ y.prop) i hi ⟨x, hx⟩
variable (L)
theorem DefinedOver.map_GLRelations (hs : DefinedOver K s) :
    (GLRelations K s).map (MvPolynomial.map (algebraMap K L)) = GLRelations L s := by
  apply le_antisymm (Ideal.map_le_iff_le_comap.mpr (comap_GLRelations K L s).symm.le)
  intro p hp
  let b := Module.Free.chooseBasis K L
  obtain ⟨I, q, rfl⟩ := exists_poly_sum_map b p
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _
    (Ideal.mem_map_of_mem _ (hs.mem_GLRelations_of_sum b.linearIndependent hp i hi))
theorem map_GLRelations :
    (GLRelations K s).map (MvPolynomial.map (algebraMap K L)) =
      GLRelations L (zClosureOver K s) := by
  rw [← definedOver_zClosureOver.map_GLRelations L, GLRelations_zClosureOver]
end
theorem ZClosed.definedOver_iff_GLRelations (hs : ZClosed s) :
    DefinedOver K s ↔
      (GLRelations K s).map (MvPolynomial.map (algebraMap K ℂ)) = GLRelations ℂ s := by
  refine ⟨fun h => h.map_GLRelations ℂ, ?_⟩
  rw [map_GLRelations, GLRelations_eq_iff, zClosureOver_complex, zClosureOver_complex,
    zClosed_zClosureOver.zClosure_eq, hs.zClosure_eq]
  intro h
  rw [← h]
  exact definedOver_zClosureOver
section
variable (K)
theorem map_GLRelations_from_int :
    (GLRelations ℤ s).map (MvPolynomial.map (algebraMap ℤ K)) =
      GLRelations K (zClosureOver ℚ s) := by
  have : CharZero K := CharZero.of_module ℂ
  rw [← map_GLRelations, ← map_GLRelations_int, Ideal.map_map]
  congr 1
  ext <;> simp
theorem DefinedOver.map_GLRelations_from_int (hs : DefinedOver ℚ s) :
    (GLRelations ℤ s).map (MvPolynomial.map (algebraMap ℤ K)) = GLRelations K s := by
  rw [Groups.map_GLRelations_from_int, hs.zClosureOver_eq, GLRelations_zClosure]
end
theorem isModelPoint_iff {A : Type*} [CommRing A] [Algebra ℚ A]
    {x : GL n A} :
    IsModelPoint s x ↔ ∀ p ∈ GLRelations ℚ s, aeval (glEntries x) p = 0 := by
  change _ ↔ GLRelations ℚ s ≤ RingHom.ker (aeval (glEntries x))
  rw [← map_GLRelations_int, Ideal.map_le_iff_le_comap]
  simp only [SetLike.le_def, Ideal.mem_comap, RingHom.mem_ker, aeval_map_algebraMap]
  rfl
theorem mem_zClosureOver_rat_iff :
    x ∈ zClosureOver ℚ s ↔ IsModelPoint s x :=
  mem_zClosureOver_iff_GLRelations.trans isModelPoint_iff.symm
theorem ZClosed.mem_iff_isModelPoint (hs : ZClosed s) (hr : DefinedOver ℚ s) :
    x ∈ s ↔ IsModelPoint s x := by
  rw [← mem_zClosureOver_rat_iff, hs.zClosureOver_eq hr]
theorem GLRelations_int_le_iff :
    GLRelations ℤ s ≤ GLRelations ℤ t ↔ t ⊆ zClosureOver ℚ s :=
  ⟨fun h _ hx => mem_zClosureOver_rat_iff.mpr (fun _ hp => h hp _ hx),
    fun h _ hp _ hx => mem_zClosureOver_rat_iff.mp (h hx) _ hp⟩
theorem GLRelations_int_zClosureOver :
    GLRelations ℤ (zClosureOver ℚ s) = GLRelations ℤ s :=
  le_antisymm (GLRelations_anti subset_zClosureOver) (GLRelations_int_le_iff.mpr Subset.rfl)
end OAI361461.Groups
end
end
section
section
namespace OAI361461
open Function
variable {R S : Type*} [CommRing R] [CommRing S]
section Generic
theorem formallySmooth_charZero (K L : Type*) [Field K] [Field L] [Algebra K L] [CharZero L] :
    Algebra.FormallySmooth K L := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  have := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1
theorem formallySmooth_of_isField [Algebra R S] (hR : IsField R) (hS : IsField S) [CharZero S] :
    Algebra.FormallySmooth R S := by
  let := hR.toField
  let := hS.toField
  exact formallySmooth_charZero _ _
theorem isField_localization_of_mem_minimalPrimes [IsReduced R]
    {p : Ideal R} [p.IsPrime] (hp : p ∈ minimalPrimes R) :
    IsField (Localization.AtPrime p) := by
  have := Ring.KrullDimLE.of_isLocalization p hp (Localization.AtPrime p)
  exact Ring.KrullDimLE.isField_of_isReduced
theorem isSmoothAt_of_mem_minimalPrimes [Algebra R S] [IsReduced R] [IsReduced S]
    [Algebra ℚ S] {q : Ideal S} [q.IsPrime] (hq : q ∈ minimalPrimes S)
    (hp : q.under R ∈ minimalPrimes R) : Algebra.IsSmoothAt R q := by
  let p := q.under R
  let := Localization.AtPrime.algebraOfLiesOver p q
  have : CharZero (Localization.AtPrime q) := algebraRat.charZero _
  have := formallySmooth_of_isField (isField_localization_of_mem_minimalPrimes hp)
    (isField_localization_of_mem_minimalPrimes hq)
  have : Algebra.FormallySmooth R (Localization.AtPrime p) :=
    .of_isLocalization p.primeCompl
  exact Algebra.FormallySmooth.comp R (Localization.AtPrime p) _
theorem nonempty_smoothLocus [Algebra R S] [IsReduced R] [IsReduced S]
    [Algebra ℚ S] [Nontrivial R] (h : Injective (algebraMap R S)) :
    (Algebra.smoothLocus R S).Nonempty := by
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes (R := R) bot_ne_top
  obtain ⟨q, hq, rfl⟩ := Ideal.exists_minimalPrimes_comap_eq (I := ⊥) (algebraMap R S) p
    (by rwa [Ideal.comap_bot_of_injective _ h])
  have := hq.1.1
  exact ⟨⟨q, this⟩, isSmoothAt_of_mem_minimalPrimes hq hp⟩
end Generic
theorem isSmoothAt_of_equiv {R' S' : Type*} [CommRing R'] [CommRing S']
    [Algebra R S] [Algebra R' S']
    {p : Ideal S} [p.IsPrime] {p' : Ideal S'} [p'.IsPrime]
    (e : R ≃+* R') (f : S ≃+* S')
    (hf : ∀ x, f (algebraMap R S x) = algebraMap R' S' (e x))
    (h : p = p'.comap f) (hp : Algebra.IsSmoothAt R p) :
    Algebra.IsSmoothAt R' p' := by
  let g := Localization.localRingEquiv p p' f h
  have he : algebraMap R' (Localization.AtPrime p') =
      (g : _ →+* _).comp ((algebraMap R (Localization.AtPrime p)).comp e.symm) := by
    ext x
    change _ = g (algebraMap R (Localization.AtPrime p) (e.symm x))
    rw [IsScalarTower.algebraMap_apply R' S', IsScalarTower.algebraMap_apply R S]
    change _ = Localization.localRingHom p p' f h _
    erw [Localization.localRingHom_to_map]
    change _ = algebraMap S' (Localization.AtPrime p') (f _)
    rw [hf, e.apply_symm_apply]
  apply RingHom.formallySmooth_algebraMap.mp
  rw [he]
  exact .comp (.comp (.of_bijective e.symm.bijective) (RingHom.formallySmooth_algebraMap.mpr hp))
    (.of_bijective g.bijective)
theorem smooth_of_homogeneous [Algebra R S] [IsReduced R] [IsReduced S]
    [Algebra ℚ S] [IsJacobsonRing S] [Algebra.FinitePresentation R S]
    (hi : Injective (algebraMap R S))
    (h : ∀ p q : Ideal S, p.IsMaximal → q.IsMaximal →
      ∃ (e : R ≃+* R) (f : S ≃+* S), (∀ x, f (algebraMap R S x) = algebraMap R S (e x)) ∧
        p = q.comap f) :
    Algebra.Smooth R S := by
  refine ⟨Algebra.smoothLocus_eq_univ_iff.mp ?_, inferInstance⟩
  by_contra hn
  have ho : IsOpen (Algebra.smoothLocus R S) := Algebra.isOpen_smoothLocus
  obtain ⟨q, hq, hqm⟩ := nonempty_inter_closedPoints (Set.nonempty_compl.mpr hn)
    ho.isClosed_compl.isLocallyClosed
  have : Nontrivial S := (Ideal.Quotient.mk q.asIdeal).domain_nontrivial
  have : Nontrivial R := (algebraMap R S).domain_nontrivial
  obtain ⟨p, hp, hpm⟩ := nonempty_inter_closedPoints (nonempty_smoothLocus hi) ho.isLocallyClosed
  obtain ⟨e, f, hf, hpq⟩ := h _ _ (p.isClosed_singleton_iff_isMaximal.mp hpm)
    (q.isClosed_singleton_iff_isMaximal.mp hqm)
  exact hq (isSmoothAt_of_equiv e f hf hpq hp)
section Reduced
open Polynomial TensorProduct
theorem natDegree_eq_zero_of_isIntegral [IsReduced R] {p : R[X]} (h : IsIntegral R p) :
    p.natDegree = 0 := by
  obtain ⟨q, hq, he⟩ := h
  have he' : q.comp p = 0 := he
  by_contra hp
  have h := coeff_comp_degree_mul_degree (p := q) hp
  rw [he', coeff_zero, hq.leadingCoeff, one_mul] at h
  have := IsNilpotent.eq_zero (x := p.leadingCoeff) ⟨_, h.symm⟩
  simp at this
  exact hp (by simp [this])
variable (R S) [Algebra R S]
theorem isReduced_of_smooth [Algebra.Smooth R S] [IsReduced R] : IsReduced S where
  eq_zero x := by
    rintro ⟨n, hx⟩
    have h : IsIntegral S (x ⊗ₜ[R] (X : R[X])) :=
      ⟨X ^ n, monic_X_pow _, by simp [Algebra.TensorProduct.tmul_pow, hx]⟩
    obtain ⟨y, hy⟩ := (toIntegralClosure_bijective_of_smooth (R := R)).2 ⟨_, h⟩
    let f := (TensorProduct.rid R S).toLinearMap.comp ((lcoeff R 1).lTensor S)
    have hall (z : S ⊗[R] integralClosure R R[X]) :
        f (toIntegralClosure R S R[X] z) = 0 := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add _ _ h₁ h₂ => simp [h₁, h₂]
      | tmul a p =>
        have hp : (p : R[X]).coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by
          rw [natDegree_eq_zero_of_isIntegral p.prop]
          exact Nat.zero_lt_one)
        simp [toIntegralClosure, f, hp]
    specialize hall y
    rw [hy] at hall
    simpa [f] using hall
end Reduced
end OAI361461
end
end
section
noncomputable section
namespace OAI361461.Groups
open Set
variable {K L : Type} [Field K] [Algebra K ℂ] [Field L] [Algebra L ℂ]
variable {X Y : Type} [Group X] [Group Y] [HasSigma X] [HasSigma Y]
variable {G H : Subgroup X} {s t : Set X}
@[simp] theorem definedOver_subgroup_top :
    DefinedOver K ((⊤ : Subgroup X) : Set X) :=
  definedOver_univ
theorem DefinedOver.map (hG : DefinedOver K (G : Set X))
    {f : X →* Y} (hf : EquivariantOver K f) :
    DefinedOver K (G.map f : Set Y) :=
  hG.image hf
theorem DefinedOver.comap (hG : DefinedOver K (G : Set X))
    {f : Y →* X} (hf : EquivariantOver K f) :
    DefinedOver K (G.comap f : Set Y) :=
  hG.preimage hf
theorem RationalOn.definedOver_range {f : G →* Y} (hf : RationalOn K f)
    (hG : DefinedOver K (G : Set X)) :
    DefinedOver K (f.range : Set Y) :=
  hG.range hf
theorem DefinedOver.map_on (hG : DefinedOver K (G : Set X))
    (h : G ≤ H) {f : H →* Y} (hf : RationalOn K f) :
    DefinedOver K ((G.subgroupOf H).map f : Set Y) := by
  intro σ hσ
  rintro _ ⟨⟨x, hx⟩, hxG, rfl⟩
  have hx' := hG σ hσ (show x ∈ G from hxG)
  exact ⟨⟨_, h hx'⟩, hx', (hf σ hσ x hx (h hx')).symm⟩
theorem DefinedOver.comap_on {H : Subgroup Y} (hH : DefinedOver K (H : Set Y))
    (hG : DefinedOver K (G : Set X)) {f : G →* Y} (hf : RationalOn K f) :
    DefinedOver K ((H.comap f).map G.subtype : Set X) :=
  hH.preimage_on hG hf
theorem DefinedOver.inf (hG : DefinedOver K (G : Set X)) (hH : DefinedOver K (H : Set X)) :
    DefinedOver K ((G ⊓ H : Subgroup X) : Set X) :=
  hG.inter hH
theorem definedOver_iInf {ι : Sort*} {G : ι → Subgroup X}
    (h : ∀ i, DefinedOver K (G i : Set X)) :
    DefinedOver K ((⨅ i, G i : Subgroup X) : Set X) := by
  rw [Subgroup.coe_iInf]
  exact definedOver_iInter h
theorem DefinedOver.prod_subgroup (hG : DefinedOver K (G : Set X)) {H : Subgroup Y}
    (hH : DefinedOver K (H : Set Y)) :
    DefinedOver K (G.prod H : Set (X × Y)) :=
  hG.prod hH
section
variable [TwistMul X]
instance : HasSigma (Subgroup X) where
  twist σ G := G.map (twistMulEquiv σ : X ≃* X)
  twist_refl G := SetLike.coe_injective (by
    change twist (.refl _) '' (G : Set X) = _
    rw [show twist (.refl _) = (id : X → X) from funext twist_refl, image_id])
  twist_trans σ τ G := SetLike.coe_injective (by
    change twist (σ.trans τ) '' (G : Set X) = twist τ '' twist σ '' (G : Set X)
    rw [image_image, show (twist (σ.trans τ) : X → X) = _ from funext (twist_trans σ τ)])
theorem twist_subgroup (σ : GalC) (G : Subgroup X) :
    twist σ G = G.map (twistMulEquiv σ : X ≃* X) :=
  rfl
theorem coe_twist_subgroup (σ : GalC) (G : Subgroup X) :
    ((twist σ G : Subgroup X) : Set X) = twist σ '' (G : Set X) :=
  rfl
@[simp] theorem twist_mem_twist (σ : GalC) {x : X} :
    twist σ x ∈ twist σ G ↔ x ∈ G :=
  (twist_injective σ).mem_set_image
theorem mem_twist_subgroup {σ : GalC} {x : X} :
    x ∈ twist σ G ↔ twist σ.symm x ∈ G := by
  rw [← twist_mem_twist σ (G := G), twist_twist_symm]
theorem twist_subgroup_mono (σ : GalC) (h : G ≤ H) : twist σ G ≤ twist σ H :=
  image_mono h
theorem twist_subgroup_le {σ : GalC} :
    twist σ G ≤ H ↔ G ≤ twist σ.symm H :=
  ⟨fun h => by simpa using twist_subgroup_mono σ.symm h,
   fun h => by simpa using twist_subgroup_mono σ h⟩
def twistSubgroupOrderIso (σ : GalC) : Subgroup X ≃o Subgroup X where
  toEquiv := twistEquiv σ
  map_rel_iff' := twist_subgroup_le.trans (by simp)
theorem twist_subgroup_inf (σ : GalC) (G H : Subgroup X) :
    twist σ (G ⊓ H) = twist σ G ⊓ twist σ H :=
  (twistSubgroupOrderIso σ).map_inf G H
theorem twist_subgroup_sup (σ : GalC) (G H : Subgroup X) :
    twist σ (G ⊔ H) = twist σ G ⊔ twist σ H :=
  (twistSubgroupOrderIso σ).map_sup G H
theorem twist_subgroup_closure (σ : GalC) (s : Set X) :
    twist σ (Subgroup.closure s) = Subgroup.closure (twist σ '' s) := by
  rw [twist_subgroup, MonoidHom.map_closure]
  rfl
theorem DefinedOver.twist_subgroup (hG : DefinedOver K (G : Set X))
    {σ : GalC} (h : Fixes σ K) :
    twist σ G = G :=
  SetLike.coe_injective (hG.image_twist h)
theorem definedOver_subgroup_iff :
    DefinedOver K (G : Set X) ↔ IsRationalPoint K G :=
  ⟨fun hG _ h => hG.twist_subgroup h,
    fun hG σ h _ hx => hG σ h ▸ (twist_mem_twist σ).mpr hx⟩
theorem twist_normalizer (σ : GalC) (s : Set X) :
    twist σ (Subgroup.normalizer s) = Subgroup.normalizer (twist σ '' s) := by
  ext x
  obtain ⟨x, rfl⟩ := twist_surjective σ x
  rw [twist_mem_twist]
  change (∀ y, y ∈ s ↔ x * y * x⁻¹ ∈ s) ↔
    (∀ y, y ∈ twist σ '' s ↔ twist σ x * y * (twist σ x)⁻¹ ∈ twist σ '' s)
  conv_rhs => rw [(twist_surjective σ).forall]
  simp only [← twist_inv, ← twist_mul, (twist_injective σ).mem_set_image]
theorem twist_centralizer (σ : GalC) (s : Set X) :
    twist σ (Subgroup.centralizer s) = Subgroup.centralizer (twist σ '' s) := by
  ext x
  obtain ⟨x, rfl⟩ := twist_surjective σ x
  rw [twist_mem_twist, Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  simp only [forall_mem_image, ← twist_mul, twist_inj]
theorem twist_subgroupCenter (σ : GalC) (G : Subgroup X) :
    twist σ (subgroupCenter G) = subgroupCenter (twist σ G) := by
  rw [subgroupCenter, subgroupCenter, twist_subgroup_inf, twist_centralizer, coe_twist_subgroup]
theorem twist_commutator (σ : GalC) (G H : Subgroup X) :
    twist σ ⁅G, H⁆ = ⁅twist σ G, twist σ H⁆ :=
  Subgroup.map_commutator _ _ _
@[simp] theorem definedOver_subgroup_bot :
    DefinedOver K ((⊥ : Subgroup X) : Set X) :=
  definedOver_singleton_iff.mpr isRationalPoint_one
theorem DefinedOver.subgroup_closure (hs : DefinedOver K s) :
    DefinedOver K (Subgroup.closure s : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_subgroup_closure, hs.image_twist h]
theorem DefinedOver.sup (hG : DefinedOver K (G : Set X)) (hH : DefinedOver K (H : Set X)) :
    DefinedOver K ((G ⊔ H : Subgroup X) : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_subgroup_sup, hG.twist_subgroup h, hH.twist_subgroup h]
theorem DefinedOver.commutator (hG : DefinedOver K (G : Set X)) (hH : DefinedOver K (H : Set X)) :
    DefinedOver K ((⁅G, H⁆ : Subgroup X) : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_commutator, hG.twist_subgroup h, hH.twist_subgroup h]
theorem definedOver_iSup {ι : Sort*} {G : ι → Subgroup X}
    (h : ∀ i, DefinedOver K (G i : Set X)) :
    DefinedOver K ((⨆ i, G i : Subgroup X) : Set X) :=
  definedOver_subgroup_iff.mpr fun σ hσ => ((twistSubgroupOrderIso σ).map_iSup G).trans
    (iSup_congr fun i => (h i).twist_subgroup hσ)
theorem DefinedOver.normalizer (hs : DefinedOver K s) :
    DefinedOver K (Subgroup.normalizer s : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_normalizer, hs.image_twist h]
theorem DefinedOver.centralizer (hs : DefinedOver K s) :
    DefinedOver K (Subgroup.centralizer s : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_centralizer, hs.image_twist h]
theorem DefinedOver.subgroupCenter (hG : DefinedOver K (G : Set X)) :
    DefinedOver K (subgroupCenter G : Set X) :=
  hG.inf hG.centralizer
end
variable [Preaffine X] [Preaffine Y]
omit [Group X] in
theorem ZConnected.image_twist [RationalFrame X] (hs : ZConnected s) (σ : GalC) :
    ZConnected (twist σ '' s) := by
  let := zariski X
  exact hs.isConnected.image _ (zariski_continuous_twist σ).continuousOn
section
variable [TwistMul X] [RationalFrame X]
theorem ZClosed.twist_subgroup (hG : ZClosed (G : Set X)) (σ : GalC) :
    ZClosed ((twist σ G : Subgroup X) : Set X) :=
  hG.image_twist σ
theorem ZConnected.twist_subgroup (hG : ZConnected (G : Set X)) (σ : GalC) :
    ZConnected ((twist σ G : Subgroup X) : Set X) :=
  hG.image_twist σ
theorem twist_zSubgroupClosure (σ : GalC) (s : Set X) :
    twist σ (zSubgroupClosure s) = zSubgroupClosure (twist σ '' s) := by
  apply le_antisymm _ (zSubgroupClosure_minimal (image_mono (subset_zSubgroupClosure s))
    ((zClosed_zSubgroupClosure s).twist_subgroup σ))
  rw [twist_subgroup_le, zSubgroupClosure_le_iff ((zClosed_zSubgroupClosure _).twist_subgroup _)]
  intro x hx
  rw [SetLike.mem_coe, mem_twist_subgroup]
  exact subset_zSubgroupClosure _ (mem_image_of_mem _ hx)
theorem DefinedOver.zSubgroupClosure (hs : DefinedOver K s) :
    DefinedOver K (zSubgroupClosure s : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_zSubgroupClosure, hs.image_twist h]
variable [RegularMul X] [RegularInv X]
theorem twist_zIdentityComponent (σ : GalC) (G : Subgroup X) :
    twist σ (zIdentityComponent G) = zIdentityComponent (twist σ G) := by
  have h (τ : GalC) (H : Subgroup X) :
      twist τ (zIdentityComponent H) ≤ zIdentityComponent (twist τ H) :=
    ((zConnected_zIdentityComponent H).twist_subgroup τ).le_zIdentityComponent
      (twist_subgroup_mono _ (zIdentityComponent_le H))
  apply le_antisymm (h σ G)
  simpa using twist_subgroup_mono σ (h σ.symm (twist σ G))
theorem DefinedOver.zIdentityComponent (hG : DefinedOver K (G : Set X)) :
    DefinedOver K (zIdentityComponent G : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_zIdentityComponent, hG.twist_subgroup h]
end
theorem zSubgroupClosureOver_le_iff (hc : ZClosed (G : Set X)) (hr : DefinedOver K (G : Set X)) :
    zSubgroupClosureOver K s ≤ G ↔ s ⊆ G :=
  ⟨fun h => (subset_zSubgroupClosureOver K s).trans h, fun h => zSubgroupClosureOver_minimal h hc hr⟩
theorem zSubgroupClosureOver_le_of_subset (h : s ⊆ zSubgroupClosureOver K t) :
    zSubgroupClosureOver K s ≤ zSubgroupClosureOver K t :=
  zSubgroupClosureOver_minimal h (zClosed_zSubgroupClosureOver K t) (definedOver_zSubgroupClosureOver K t)
theorem zSubgroupClosureOver_eq_of_subset (h : s ⊆ t) (h' : t ⊆ zSubgroupClosureOver K s) :
    zSubgroupClosureOver K s = zSubgroupClosureOver K t :=
  le_antisymm (zSubgroupClosureOver_mono K h) (zSubgroupClosureOver_le_of_subset h')
theorem zClosureOver_subset_zSubgroupClosureOver :
    zClosureOver K s ⊆ zSubgroupClosureOver K s :=
  zClosureOver_minimal (subset_zSubgroupClosureOver K s)
    (zClosed_zSubgroupClosureOver K s) (definedOver_zSubgroupClosureOver K s)
@[simp] theorem zSubgroupClosureOver_complex :
    zSubgroupClosureOver ℂ s = zSubgroupClosure s :=
  le_antisymm (zSubgroupClosureOver_minimal (subset_zSubgroupClosure s)
    (zClosed_zSubgroupClosure s) (definedOver_complex _)) (zSubgroupClosure_le_zSubgroupClosureOver ℂ s)
@[simp] theorem zSubgroupClosureOver_zSubgroupClosureOver :
    zSubgroupClosureOver K (zSubgroupClosureOver K s : Set X) = zSubgroupClosureOver K s :=
  (zSubgroupClosureOver_eq_of_subset (subset_zSubgroupClosureOver K s) (Subset.refl _)).symm
@[simp] theorem zSubgroupClosureOver_zClosureOver :
    zSubgroupClosureOver K (zClosureOver K s) = zSubgroupClosureOver K s :=
  (zSubgroupClosureOver_eq_of_subset subset_zClosureOver zClosureOver_subset_zSubgroupClosureOver).symm
@[simp] theorem zSubgroupClosureOver_zSubgroupClosure :
    zSubgroupClosureOver K (zSubgroupClosure s : Set X) = zSubgroupClosureOver K s :=
  (zSubgroupClosureOver_eq_of_subset (subset_zSubgroupClosure s)
    (zSubgroupClosure_le_zSubgroupClosureOver K s)).symm
@[simp] theorem zSubgroupClosureOver_closure :
    zSubgroupClosureOver K (Subgroup.closure s : Set X) = zSubgroupClosureOver K s := by
  rw [← zSubgroupClosureOver_zSubgroupClosure, zSubgroupClosure_closure, zSubgroupClosureOver_zSubgroupClosure]
@[simp] theorem zSubgroupClosureOver_zClosure :
    zSubgroupClosureOver K (zClosure s) = zSubgroupClosureOver K s := by
  rw [← zSubgroupClosureOver_zSubgroupClosure, zSubgroupClosure_zClosure, zSubgroupClosureOver_zSubgroupClosure]
instance [Affine X] (K : Type) [Field K] [Algebra K ℂ] (s : Set X) :
    Affine (zSubgroupClosureOver K s) :=
  (zClosed_zSubgroupClosureOver K s).affine_subgroup
theorem zSubgroupClosureOver_anti_of_fixes (h : ∀ σ : GalC, Fixes σ L → Fixes σ K) :
    zSubgroupClosureOver L s ≤ zSubgroupClosureOver K s :=
  zSubgroupClosureOver_minimal (subset_zSubgroupClosureOver K s) (zClosed_zSubgroupClosureOver K s)
    (fun σ hσ => definedOver_zSubgroupClosureOver K s σ (h σ hσ))
theorem zSubgroupClosureOver_anti_range (h : range (algebraMap K ℂ) ⊆ range (algebraMap L ℂ)) :
    zSubgroupClosureOver L s ≤ zSubgroupClosureOver K s :=
  zSubgroupClosureOver_anti_of_fixes fun _ hσ => hσ.of_range_subset h
theorem zSubgroupClosureOver_anti [Algebra K L] [IsScalarTower K L ℂ] :
    zSubgroupClosureOver L s ≤ zSubgroupClosureOver K s :=
  zSubgroupClosureOver_anti_of_fixes fun _ hσ => hσ.of_tower K
section
variable [TwistMul X] [RationalFrame X]
theorem DefinedOver.zSubgroupClosureOver_eq (hs : DefinedOver K s) :
    zSubgroupClosureOver K s = Groups.zSubgroupClosure s :=
  le_antisymm (zSubgroupClosureOver_minimal (subset_zSubgroupClosure s)
    (zClosed_zSubgroupClosure s) hs.zSubgroupClosure) (zSubgroupClosure_le_zSubgroupClosureOver K s)
theorem zSubgroupClosureOver_eq :
    zSubgroupClosureOver K s = zSubgroupClosure (zClosureOver K s) := by
  rw [← definedOver_zClosureOver.zSubgroupClosureOver_eq, zSubgroupClosureOver_zClosureOver]
theorem zSubgroupClosureOver_eq_iUnion :
    zSubgroupClosureOver K s = zSubgroupClosure (⋃ σ : GalC, ⋃ (_ : Fixes σ K), twist σ '' s) := by
  rw [zSubgroupClosureOver_eq, zClosureOver, zSubgroupClosure_zClosure]
variable [RegularMul X] [RegularInv X]
theorem ZConnected.zSubgroupClosureOver (hs : ZConnected s) (h1 : 1 ∈ s) :
    ZConnected (zSubgroupClosureOver K s : Set X) :=
  zConnected_iff_le_zIdentityComponent.mpr (zSubgroupClosureOver_minimal
    (hs.subset_zIdentityComponent (subset_zSubgroupClosureOver K s) h1)
    (zClosed_zSubgroupClosureOver K s).zIdentityComponent
    (definedOver_zSubgroupClosureOver K s).zIdentityComponent)
end
theorem Regular.mapsTo_zSubgroupClosureOver {f : X →* Y} {u : Set Y}
    (hf : Regular f) (he : EquivariantOver K f) (h : MapsTo f s u) :
    MapsTo f (zSubgroupClosureOver K s) (zSubgroupClosureOver K u) :=
  (zSubgroupClosureOver_le_iff ((zClosed_zSubgroupClosureOver K u).comap hf)
    ((definedOver_zSubgroupClosureOver K u).comap he)).mpr
    (fun _ hx => subset_zSubgroupClosureOver K u (h hx))
theorem Regular.map_zSubgroupClosureOver_le {f : X →* Y}
    (hf : Regular f) (he : EquivariantOver K f) (s : Set X) :
    (zSubgroupClosureOver K s).map f ≤ zSubgroupClosureOver K (f '' s) :=
  (hf.mapsTo_zSubgroupClosureOver he (mapsTo_image _ _)).image_subset
theorem Regular.mapsTo_zSubgroupClosureOver_on {t : Set G} {u : Set Y} {f : G →* Y}
    (hf : Regular f) (he : RationalOn K f)
    (hc : ZClosed (G : Set X)) (hr : DefinedOver K (G : Set X))
    (h : MapsTo f t u) :
    MapsTo f (Subtype.val ⁻¹' (zSubgroupClosureOver K (Subtype.val '' t) : Set X))
      (zSubgroupClosureOver K u) := by
  have ht : zSubgroupClosureOver K (Subtype.val '' t) ≤
      ((zSubgroupClosureOver K u).comap f).map G.subtype :=
    zSubgroupClosureOver_minimal
      (image_subset_iff.mpr fun x hx => ⟨x, subset_zSubgroupClosureOver K u (h hx), rfl⟩)
      (hc.map_subtype ((zClosed_zSubgroupClosureOver K u).comap hf))
      ((definedOver_zSubgroupClosureOver K u).comap_on hr he)
  intro x hx
  obtain ⟨y, hy, hyx⟩ := ht hx
  have : y = x := Subtype.ext hyx
  subst y
  exact hy
end OAI361461.Groups
end
end
section
noncomputable section
namespace OAI361461.Groups
open Set
variable {X Y : Type} [Preaffine X] [Group X] [Preaffine Y] [Group Y]
variable [Affine X] [ZFiniteType Y] [ZSeparated Y] [RegularMul Y] [RegularInv Y]
variable {G H : Subgroup X} {f : X →* Y}
theorem ZClosed.map (hG : ZClosed (G : Set X)) (hf : Regular f) :
    ZClosed (G.map f : Set Y) :=
  ZConstructible.zClosed_subgroup (hG.zConstructible.image hf)
theorem Regular.zClosed_monoidHom_range (hf : Regular f) :
    ZClosed (f.range : Set Y) :=
  ZConstructible.zClosed_subgroup hf.zConstructible_range
theorem Regular.zClosed_range_subgroup {f : G →* Y} (hf : Regular f)
    (hG : ZClosed (G : Set X)) :
    ZClosed (f.range : Set Y) :=
  have := hG.affine_subgroup
  hf.zClosed_monoidHom_range
theorem Regular.zClosure_range (hf : Regular f) :
    zClosure (range f) = range f :=
  hf.zClosed_monoidHom_range.zClosure_eq
theorem Regular.surjective_monoidHom (hf : Regular f)
    (hd : zClosure (range f) = univ) : Function.Surjective f :=
  range_eq_univ.mp (hf.zClosure_range.symm.trans hd)
open scoped Pointwise in
theorem ZClosed.sup_of_le_normalizer [RegularMul X] [RegularInv X]
    (hG : ZClosed (G : Set X)) (hH : ZClosed (H : Set X))
    (h : G ≤ Subgroup.normalizer (H : Set X)) :
    ZClosed ((G ⊔ H : Subgroup X) : Set X) := by
  apply ZConstructible.zClosed_subgroup
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ h]
  change ZConstructible (Set.image2 (· * ·) (G : Set X) (H : Set X))
  rw [← Set.image_prod]
  exact (hG.prod hH).zConstructible.image regular_mul
theorem Regular.map_zSubgroupClosure (hf : Regular f) (s : Set X) :
    (zSubgroupClosure s).map f = zSubgroupClosure (f '' s) :=
  le_antisymm (hf.map_zSubgroupClosure_le s) ((zSubgroupClosure_le_iff
    ((zClosed_zSubgroupClosure s).map hf)).mpr (image_mono (subset_zSubgroupClosure s)))
theorem Regular.image_zClosure_subgroup [RegularMul X] [RegularInv X]
    (hf : Regular f) (G : Subgroup X) :
    f '' zClosure (G : Set X) = zClosure (f '' (G : Set X)) := by
  rw [← coe_zSubgroupClosure, ← Subgroup.coe_map, hf.map_zSubgroupClosure,
    ← Subgroup.coe_map, coe_zSubgroupClosure]
theorem Regular.map_zSubgroupClosure_subgroup (hf : Regular f) (G : Subgroup X) :
    (zSubgroupClosure (G : Set X)).map f = zSubgroupClosure (G.map f : Set Y) :=
  hf.map_zSubgroupClosure _
section
variable [HasSigma X] [HasSigma Y] {K : Type} [Field K] [Algebra K ℂ]
theorem Regular.map_zSubgroupClosureOver (hf : Regular f)
    (he : EquivariantOver K f) (s : Set X) :
    (zSubgroupClosureOver K s).map f = zSubgroupClosureOver K (f '' s) :=
  le_antisymm (hf.map_zSubgroupClosureOver_le he s)
    ((zSubgroupClosureOver_le_iff ((zClosed_zSubgroupClosureOver K s).map hf)
      ((definedOver_zSubgroupClosureOver K s).map he)).mpr
        (image_mono (subset_zSubgroupClosureOver K s)))
theorem Regular.map_zSubgroupClosureOver_on {f : G →* Y}
    (hf : Regular f) (he : RationalOn K f) (hc : ZClosed (G : Set X))
    (hr : DefinedOver K (G : Set X)) (t : Set G) :
    ((zSubgroupClosureOver K (Subtype.val '' t)).subgroupOf G).map f =
      zSubgroupClosureOver K (f '' t) := by
  have := hc.affine_subgroup
  apply le_antisymm
  · exact (hf.mapsTo_zSubgroupClosureOver_on he hc hr (mapsTo_image _ _)).image_subset
  apply zSubgroupClosureOver_minimal
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, subset_zSubgroupClosureOver _ _ (mem_image_of_mem _ hx), rfl⟩
  · exact ((zClosed_zSubgroupClosureOver _ _).subgroupOf G).map hf
  · exact (definedOver_zSubgroupClosureOver _ _).map_on
      (zSubgroupClosureOver_minimal (image_subset_iff.mpr fun x _ => x.prop) hc hr) he
end
theorem Regular.map_zSubgroupClosure_on [RegularMul X] [RegularInv X] {f : G →* Y}
    (hf : Regular f) (hc : ZClosed (G : Set X)) (t : Set G) :
    ((zSubgroupClosure (Subtype.val '' t)).subgroupOf G).map f = zSubgroupClosure (f '' t) := by
  have := hc.affine_subgroup
  rw [← hf.map_zSubgroupClosure]
  congr 1
  change (zSubgroupClosure (G.subtype '' t)).subgroupOf G = zSubgroupClosure t
  rw [← (regular_subgroup_subtype G).map_zSubgroupClosure]
  exact Subgroup.comap_map_eq_self_of_injective G.subtype_injective _
variable [RegularMul X] [RegularInv X]
theorem Regular.map_zIdentityComponent (hf : Regular f) (hG : ZClosed (G : Set X)) :
    (zIdentityComponent G).map f = zIdentityComponent (G.map f) := by
  apply le_antisymm (hf.map_zIdentityComponent_le G)
  apply (hG.zIdentityComponent.map hf).zIdentityComponent_le
  rw [← Subgroup.relIndex_comap]
  exact ne_zero_of_dvd_ne_zero (zIdentityComponent_relIndex_ne_zero G)
    (Subgroup.relIndex_dvd_of_le_left _ (Subgroup.le_comap_map _ _))
theorem Regular.map_zIdentityComponent_top (hf : Regular f) :
    (zIdentityComponent ⊤).map f = zIdentityComponent f.range := by
  rw [hf.map_zIdentityComponent zClosed_subgroup_top, MonoidHom.range_eq_map]
theorem Regular.map_zIdentityComponent_range {f : G →* Y}
    (hf : Regular f) (hG : ZClosed (G : Set X)) :
    ((zIdentityComponent G).subgroupOf G).map f = zIdentityComponent f.range := by
  have := hG.affine_subgroup
  rw [← zIdentityComponent_top, hf.map_zIdentityComponent_top]
theorem Regular.zConnected_of_ker_range (hf : Regular f)
    (hk : ZConnected (f.ker : Set X)) (hr : ZConnected (f.range : Set Y)) :
    ZConnected (univ : Set X) := by
  change ZConnected ((⊤ : Subgroup X) : Set X)
  rw [zConnected_iff_zIdentityComponent,
    ← Subgroup.comap_map_eq_self (hk.le_zIdentityComponent le_top),
    hf.map_zIdentityComponent_top, hr.zIdentityComponent_eq]
  exact top_unique (fun x _ => ⟨x, rfl⟩)
theorem Regular.zConnected_subgroup_of_ker_range {f : G →* Y}
    (hf : Regular f) (hG : ZClosed (G : Set X))
    (hk : ZConnected (f.ker : Set G)) (hr : ZConnected (f.range : Set Y)) :
    ZConnected (G : Set X) :=
  have := hG.affine_subgroup
  zConnected_subgroup_iff.mp (hf.zConnected_of_ker_range hk hr)
theorem Regular.zConnected_map_iff (hf : Regular f) (hG : ZClosed (G : Set X))
    (hk : ZConnected ((f.ker ⊓ G : Subgroup X) : Set X)) :
    ZConnected (G.map f : Set Y) ↔ ZConnected (G : Set X) := by
  refine ⟨fun hr => (hf.monoidHom_restrict G).zConnected_subgroup_of_ker_range hG ?_ ?_,
    fun h => h.map hf⟩
  · simpa using hk.subgroupOf (inf_le_right (b := G))
  · simpa using hr
end OAI361461.Groups
end
end
section
noncomputable section
namespace OAI361461.Groups
open Set Function
variable {X Y : Type} [Preaffine X] [Preaffine Y]
noncomputable local instance _linst_8d60_ker_isPrime_1.{_su0, _su1, _su2} : ∀ {R : Type _su0} {S : Type _su1} {F : Type _su2} [inst : Semiring.{_su0} R] [inst_1 : Semiring.{_su1} S] [IsDomain.{_su1} S] [inst_3 : FunLike.{_su2 + 1, _su0 + 1, _su1 + 1} F R S] [inst_4 : RingHomClass.{_su2, _su0, _su1} F R S] (f : F), Ideal.IsPrime.{_su0} (RingHom.ker.{_su0, _su1, _su2} f) := @_root_.RingHom.ker_isPrime.{_su0, _su1, _su2}
section
variable [Affine X] [ZFiniteType Y]
private theorem coord_jacobson : IsJacobsonRing (coords X) :=
  isJacobsonRing_of_finiteType (A := ℂ)
theorem Regular.exists_zOpen_isSmoothAt [Nonempty Y] {f : X → Y} (hf : Regular f)
    (hd : zClosure (range f) = univ) :
    letI := hf.pullAlgebra
    ∃ s : Set X, ZOpen s ∧ s.Nonempty ∧ ∀ x ∈ s, Algebra.IsSmoothAt (coords Y) (RingHom.ker (point x)) := by
  let := hf.pullAlgebra
  have := coord_jacobson (X := X)
  have : Algebra.FinitePresentation (coords Y) (coords X) :=
    RingHom.finitePresentation_algebraMap.mp hf.pull_finitePresentation
  have h := nonempty_smoothLocus (R := coords Y) (S := coords X) (hf.injective_pull_iff.mpr hd)
  have ho : IsOpen (Algebra.smoothLocus (coords Y) (coords X)) := Algebra.isOpen_smoothLocus
  let := zariski X
  refine ⟨_, ho.preimage continuous_toSpec, ?_, fun x hx => hx⟩
  obtain ⟨p, hp, hm⟩ := nonempty_inter_closedPoints h ho.isLocallyClosed
  obtain ⟨x, hx⟩ := isMaximal_iff_ker_point.mp (p.isClosed_singleton_iff_isMaximal.mp hm)
  replace hx : toSpec x = p := PrimeSpectrum.ext hx
  exact ⟨x, show toSpec x ∈ _ from hx.symm ▸ hp⟩
end
section
variable [Group X] [Group Y] [RegularMul X] [RegularMul Y]
def leftTranslation (a : X) : coords X ≃ₐ[ℂ] coords X :=
  AlgEquiv.ofAlgHom
    ((regular_const (y := a)).mul regular_id').pull
    ((regular_const (y := a⁻¹)).mul regular_id').pull
    (by
      apply AlgHom.ext; intro g
      exact Subtype.ext (funext fun x => congrArg g.val (inv_mul_cancel_left _ _)))
    (by
      apply AlgHom.ext; intro g
      exact Subtype.ext (funext fun x => congrArg g.val (mul_inv_cancel_left _ _)))
@[simp] theorem leftTranslation_apply (a : X) (g : coords X) (x : X) :
    (leftTranslation a g).val x = g.val (a * x) := rfl
theorem exists_leftTranslation_ideal [Affine X] {p q : Ideal (coords X)}
    (hp : p.IsMaximal) (hq : q.IsMaximal) :
    ∃ a, p = q.comap (leftTranslation a).toRingEquiv := by
  obtain ⟨x, rfl⟩ := isMaximal_iff_ker_point.mp hp
  obtain ⟨y, rfl⟩ := isMaximal_iff_ker_point.mp hq
  refine ⟨x * y⁻¹, Ideal.ext fun g => ?_⟩
  change g.val x = 0 ↔ g.val (x * y⁻¹ * y) = 0
  simp
variable [Affine X]
variable (X) in
theorem smooth_group : Algebra.Smooth ℂ (coords X) := by
  have := coord_jacobson (X := X)
  have : Algebra.FinitePresentation ℂ (coords X) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  apply smooth_of_homogeneous (algebraMap ℂ (coords X)).injective
  intro p q hp hq
  obtain ⟨a, ha⟩ := exists_leftTranslation_ideal hp hq
  exact ⟨RingEquiv.refl _, (leftTranslation a).toRingEquiv, (leftTranslation a).commutes, ha⟩
theorem Regular.smooth_of_dense [ZFiniteType Y] {f : X →* Y} (hf : Regular f)
    (hd : zClosure (range f) = univ) : hf.pull.toRingHom.Smooth := by
  let := hf.pullAlgebra
  have := coord_jacobson (X := X)
  have : Algebra.FinitePresentation (coords Y) (coords X) :=
    RingHom.finitePresentation_algebraMap.mp hf.pull_finitePresentation
  apply smooth_of_homogeneous (R := coords Y) (S := coords X) (hf.injective_pull_iff.mpr hd)
  intro p q hp hq
  obtain ⟨a, ha⟩ := exists_leftTranslation_ideal hp hq
  refine ⟨(leftTranslation (f a)).toRingEquiv, (leftTranslation a).toRingEquiv, fun g => ?_, ha⟩
  exact Subtype.ext (funext fun x => congrArg g.val (map_mul f a x))
theorem Regular.smooth_of_surjective [ZFiniteType Y] {f : X →* Y} (hf : Regular f)
    (hs : Surjective f) : hf.pull.toRingHom.Smooth :=
  hf.smooth_of_dense (by simp [range_eq_univ.mpr hs])
end
section
variable [Affine Y]
theorem Regular.faithfullyFlat_of_flat {f : X → Y} (hf : Regular f)
    (hs : Surjective f) (h : hf.pull.toRingHom.Flat) :
    hf.pull.toRingHom.FaithfullyFlat := by
  let := hf.pullAlgebra
  have : Module.Flat (coords Y) (coords X) := h
  change Module.FaithfullyFlat (coords Y) (coords X)
  constructor
  intro p hp
  obtain ⟨y, rfl⟩ := isMaximal_iff_ker_point.mp hp
  obtain ⟨x, rfl⟩ := hs y
  rw [Ideal.smul_top_eq_map, Ne, Submodule.restrictScalars_eq_top_iff]
  exact ne_top_of_le_ne_top (isMaximal_ker_point x).ne_top
    (Ideal.map_le_iff_le_comap.mpr (fun _ hz => hz))
variable [Affine X]
theorem Regular.faithfullyFlat_iff {f : X → Y} (hf : Regular f) :
    hf.pull.toRingHom.FaithfullyFlat ↔ Surjective f ∧ hf.pull.toRingHom.Flat := by
  refine ⟨fun h => ⟨?_, h.flat⟩, fun ⟨hs, h⟩ => hf.faithfullyFlat_of_flat hs h⟩
  rw [← range_eq_univ, hf.range_eq_preimage_toSpec,
    range_eq_univ.mpr (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp h).2, preimage_univ]
open scoped TensorProduct in
private theorem descent_aux (R S : Type) [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra R S] [IsScalarTower ℂ R S]
    [Algebra.FiniteType ℂ S] [IsReduced S] [Algebra.Smooth R S] [Module.FaithfullyFlat R S]
    (b : S)
    (h : ∀ u v : S →ₐ[ℂ] ℂ, (∀ a : R, u (algebraMap R S a) = v (algebraMap R S a)) → u b = v b) :
    b ∈ range (algebraMap R S) := by
  have : Algebra.FiniteType ℂ (S ⊗[R] S) := .trans (S := S) inferInstance inferInstance
  have := isReduced_of_smooth S (S ⊗[R] S)
  let i : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeLeft
  let j : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeRight
  apply (Algebra.IsEffective.of_faithfullyFlat R S b).mp
  apply eq_zero_of_forall_algHom ℂ ℂ
  intro φ
  change φ (i b - j b) = _
  rw [map_sub, sub_eq_zero]
  exact h (φ.comp (i.restrictScalars ℂ)) (φ.comp (j.restrictScalars ℂ)) fun a =>
    congrArg φ ((i.commutes a).trans (j.commutes a).symm)
theorem Regular.range_pull_of_smooth {f : X → Y} (hf : Regular f) (hs : Surjective f)
    (h : hf.pull.toRingHom.Smooth) (b : coords X) :
    b ∈ range hf.pull ↔ ∀ x x', f x = f x' → b.val x = b.val x' := by
  constructor
  · rintro ⟨a, rfl⟩ x x' hx
    exact congrArg a.val hx
  intro hb
  let := hf.pullAlgebra
  have := hf.pullAlgebra_tower
  have : Algebra.Smooth (coords Y) (coords X) := h
  have : Module.FaithfullyFlat (coords Y) (coords X) := hf.faithfullyFlat_of_flat hs h.flat
  apply descent_aux (coords Y) (coords X) b
  intro u v he
  obtain ⟨x, rfl⟩ := point_surjective u
  obtain ⟨x', rfl⟩ := point_surjective v
  exact hb x x' (point_injective (AlgHom.ext he))
theorem Regular.of_comp_smooth {Z : Type} [Preaffine Z] {f : X → Y} {g : Y → Z}
    (hf : Regular f) (hs : Surjective f) (h : hf.pull.toRingHom.Smooth)
    (hg : Regular (g ∘ f)) : Regular g := by
  intro b hb
  obtain ⟨a, ha⟩ := (hf.range_pull_of_smooth hs h ⟨_, hg hb⟩).mpr
    (fun _ _ hx => congrArg (b ∘ g) hx)
  have he : a.val = b ∘ g := hs.injective_comp_right (congrArg Subtype.val ha)
  rw [← he]
  exact a.prop
end
section
variable [Group X] [Group Y] [RegularMul X] [RegularMul Y] [Affine X] [Affine Y]
theorem Regular.faithfullyFlat_of_surjective {f : X →* Y} (hf : Regular f)
    (hs : Surjective f) : hf.pull.toRingHom.FaithfullyFlat :=
  hf.faithfullyFlat_of_flat hs (hf.smooth_of_surjective hs).flat
theorem Regular.of_comp_surjective {Z : Type} [Preaffine Z] {f : Y → Z}
    (q : X →* Y) (hq : Regular q) (hs : Surjective q) (hf : Regular (f ∘ q)) :
    Regular f :=
  hq.of_comp_smooth hs (hq.smooth_of_surjective hs) hf
theorem Regular.symm_mulEquiv {f : X ≃* Y} (hf : Regular f) : Regular f.symm :=
  Regular.of_comp_surjective f.toMonoidHom hf f.surjective
    (regular_id.congr fun x => (f.symm_apply_apply x).symm)
theorem Regular.range_pull_iff_of_surjective {f : X →* Y} (hf : Regular f) (hs : Surjective f)
    (b : coords X) :
    b ∈ range hf.pull ↔ ∀ x : X, ∀ k ∈ f.ker, b.val (x * k) = b.val x := by
  rw [hf.range_pull_of_smooth hs (hf.smooth_of_surjective hs)]
  refine ⟨fun h x k (hk : f k = 1) => h _ _ (by rw [map_mul, hk, mul_one]), ?_⟩
  intro h x x' he
  simpa using h x' (x'⁻¹ * x) (show f _ = 1 by simp [he])
variable {Z : Type} [Preaffine Z] [Group Z]
theorem Regular.liftOfSurjective {f : X →* Y} (hf : Regular f) (hs : Surjective f)
    {g : X →* Z} (hg : Regular g) (h : f.ker ≤ g.ker) :
    Regular (f.liftOfSurjective hs ⟨g, h⟩) :=
  Regular.of_comp_surjective f hf hs (hg.congr fun x =>
    (f.liftOfRightInverse_comp_apply _ (rightInverse_surjInv hs) ⟨g, h⟩ x).symm)
theorem Regular.exists_factor {f : X →* Y} (hf : Regular f) (hs : Surjective f)
    {g : X →* Z} (hg : Regular g) (h : f.ker ≤ g.ker) :
    ∃ k : Y →* Z, Regular k ∧ k.comp f = g :=
  ⟨_, hf.liftOfSurjective hs hg h, f.liftOfRightInverse_comp _ (rightInverse_surjInv hs) ⟨g, h⟩⟩
variable [RegularInv Y]
theorem Regular.range_pull_iff {f : X →* Y} (hf : Regular f) (b : coords X) :
    b ∈ range hf.pull ↔ ∀ x : X, ∀ k ∈ f.ker, b.val (x * k) = b.val x := by
  constructor
  · rintro ⟨a, rfl⟩ x k (hk : f k = 1)
    exact congrArg a.val (show f (x * k) = f x by rw [map_mul, hk, mul_one])
  intro h
  have := hf.zClosed_monoidHom_range.affine_subgroup
  obtain ⟨a, rfl⟩ := (hf.monoidHom_rangeRestrict.range_pull_iff_of_surjective
    f.rangeRestrict_surjective b).mpr fun x k hk => h x k (congrArg Subtype.val hk)
  obtain ⟨a, rfl⟩ := zInducing_subtype_val.surjective_pull a
  exact ⟨a, rfl⟩
theorem Regular.zInducing_of_injective {f : X →* Y} (hf : Regular f) (hi : Injective f) :
    ZInducing f := by
  refine hf.zInducing_iff.mpr fun b => (hf.range_pull_iff b).mpr ?_
  intro x k hk
  rw [show k = 1 from hi ((show f k = 1 from hk).trans (map_one f).symm), mul_one]
end
end OAI361461.Groups
end
end
section
noncomputable section
namespace OAI361461.Groups
open Set
variable {X : Type} [Preaffine X] {s t u : Set X}
theorem ZIrreducible.of_dense (hs : ZIrreducible s) (h : s ⊆ Groups.zClosure t)
    (h' : t ⊆ Groups.zClosure s) : ZIrreducible t := by
  rw [← zIrreducible_zClosure_iff, ← Set.Subset.antisymm
    (zClosure_minimal h zClosed_zClosure) (zClosure_minimal h' zClosed_zClosure)]
  exact hs.zClosure
theorem ZIrreducible.of_subset_zClosure (hs : ZIrreducible s)
    (h : s ⊆ t) (h' : t ⊆ Groups.zClosure s) : ZIrreducible t :=
  hs.of_dense (h.trans subset_zClosure) h'
theorem ZIrreducible.inter_zClosure (hs : ZIrreducible s) (h : s ⊆ t) :
    ZIrreducible (t ∩ Groups.zClosure s) :=
  hs.of_subset_zClosure (subset_inter h subset_zClosure) inter_subset_right
theorem ZIsComponent.inter_zClosure_eq (hs : ZIsComponent s t) :
    t ∩ zClosure s = s :=
  (hs.eq (hs.irreducible.inter_zClosure hs.subset) inter_subset_left
    (subset_inter hs.subset subset_zClosure)).symm
section
namespace ZIsComponent
variable [ZFiniteType X]
theorem zClosure_dense_inter (hu : ZIsComponent u t) (h : s ⊆ t) (hd : t ⊆ zClosure s) :
    zClosure (s ∩ u) = zClosure u := by
  apply Set.Subset.antisymm (zClosure_mono inter_subset_right)
  obtain ⟨v,hv,hne,hsub⟩ := hu.exists_open
  rw [← hu.irreducible.zClosure_inter hv (hne.mono (subset_inter hsub inter_subset_right))]
  apply zClosure_minimal _ zClosed_zClosure
  calc u ∩ v
    _ ⊆ v ∩ zClosure s := subset_inter inter_subset_right
      (inter_subset_left.trans (hu.subset.trans hd))
    _ ⊆ zClosure (v ∩ s) := hv.inter_zClosure
    _ ⊆ zClosure (s ∩ u) :=
      zClosure_mono fun _ ⟨hx,hy⟩ => ⟨hy, hsub ⟨h hy,hx⟩⟩
theorem dense_inter (hu : ZIsComponent u t) (h : s ⊆ t) (hd : t ⊆ zClosure s) :
    ZIsComponent (s ∩ u) s := by
  have e := hu.zClosure_dense_inter h hd
  refine ⟨?_, inter_subset_left, fun v hv hvs huv => subset_inter hvs ?_⟩
  · rw [← zIrreducible_zClosure_iff, e]
    exact hu.irreducible.zClosure
  · refine (subset_inter (hvs.trans h) subset_zClosure).trans <|
      hu.maximal (hv.inter_zClosure (hvs.trans h)) inter_subset_left
        (subset_inter hu.subset ?_)
    exact subset_zClosure.trans (e ▸ zClosure_mono huv)
theorem extend (hu : ZIsComponent u s) (h : s ⊆ t) (hd : t ⊆ zClosure s) :
    ZIsComponent (t ∩ zClosure u) t := by
  obtain ⟨v,hv,huv⟩ := hu.irreducible.exists_component (hu.subset.trans h)
  rw [hu.eq (hv.dense_inter h hd).irreducible inter_subset_left (subset_inter hu.subset huv),
    hv.zClosure_dense_inter h hd, hv.inter_zClosure_eq]
  exact hv
theorem zClosure_component (hu : ZIsComponent u s) : ZIsComponent (zClosure u) (zClosure s) := by
  have := hu.extend subset_zClosure (Subset.rfl (s := Groups.zClosure s))
  rwa [inter_eq_self_of_subset_right (zClosure_mono hu.subset)] at this
end ZIsComponent
end
variable [HasSigma X] [RationalFrame X]
variable {K : Type} [Field K] [Algebra K ℂ]
omit [RationalFrame X] in
instance : IsReduced (rcoords K s) :=
  isReduced_of_injective (rcoordsMap K s) rcoordsMap_injective
theorem DefinedOver.isRationalPoint_iff_rcoords [ZSeparated s]
    (hs : DefinedOver K s) {x : s} :
    IsRationalPoint K x.val ↔
      ∀ f : rcoords K s, f.val x ∈ Set.range (algebraMap K ℂ) := by
  simp only [← isRationalPoint_iff]
  refine ⟨fun h f => (rationalOn_rcoord f).isRationalPoint h, fun h σ hσ => ?_⟩
  let y : s := ⟨_, hs σ hσ x.prop⟩
  have e : y = x := (zInducing_rcoords (K := K)).injective <| funext fun f =>
    ((rationalOn_rcoord f).twist_eq hσ (x := x) (x' := y) rfl).symm.trans (h f σ hσ)
  exact congrArg Subtype.val e
theorem DefinedOver.exists_isRationalPoint_algHom [Affine s]
    (hs : DefinedOver K s) (φ : rcoords K s →ₐ[K] K) :
    ∃ x : s, IsRationalPoint K x.val ∧ ∀ f : rcoords K s, f.val x = algebraMap K ℂ (φ f) := by
  obtain ⟨x,hx⟩ := hs.bijective_rpoint.2 ((Algebra.ofId K ℂ).comp φ)
  exact ⟨x, hs.isRationalPoint_iff_rcoords.mpr fun f => ⟨φ f, (DFunLike.congr_fun hx f).symm⟩,
    DFunLike.congr_fun hx⟩
section
variable [Affine X] [IsAlgClosed K]
theorem ZClosed.zClosure_isRationalPoint (hs : ZClosed s) (hd : DefinedOver K s) :
    zClosure {x | x ∈ s ∧ IsRationalPoint K x} = s := by
  set t := {x | x ∈ s ∧ IsRationalPoint K x}
  have ht : DefinedOver K t := .of_isRationalPoint fun _ h => h.2
  apply Set.Subset.antisymm (zClosure_minimal (fun _ h => h.1) hs)
  rw [← ht.zClosureOver_eq]
  have := hs.affine
  have := hd.finiteType_rcoords
  refine fun x hx => mem_zClosureOver_iff.mpr fun f hf he hz => ?_
  let g := (hf.restrict s).rcoord (he.restrict s)
  have hg : g = 0 := by
    apply eq_zero_of_forall_algHom K K
    intro φ
    obtain ⟨y,hy,e⟩ := hd.exists_isRationalPoint_algHom φ
    apply (algebraMap K ℂ).injective
    rw [← e, map_zero]
    exact hz _ ⟨y.prop,hy⟩
  exact congrFun (congrArg Subtype.val hg) ⟨x,hx⟩
theorem zClosure_isRationalPoint :
    zClosure {x : X | IsRationalPoint K x} = univ := by
  simpa using (zClosed_univ (X := X)).zClosure_isRationalPoint (definedOver_univ (K := K))
theorem ZConstructible.zClosure_isRationalPoint_of_closure (hs : ZConstructible s)
    (hd : DefinedOver K (zClosure s)) :
    zClosure {x | x ∈ s ∧ IsRationalPoint K x} = zClosure s := by
  apply Set.Subset.antisymm (zClosure_mono fun _ h => h.1)
  obtain ⟨u,hu,hsub,hde⟩ := hs.exists_relative_dense_open subset_zClosure (Subset.refl _)
  refine hde.trans (zClosure_minimal ?_ zClosed_zClosure)
  rw [inter_comm, ← zClosed_zClosure.zClosure_isRationalPoint hd]
  exact hu.inter_zClosure.trans (zClosure_mono fun _ h => ⟨hsub ⟨h.2.1,h.1⟩,h.2.2⟩)
theorem ZConstructible.zClosure_isRationalPoint (hs : ZConstructible s)
    (hd : DefinedOver K s) :
    zClosure {x | x ∈ s ∧ IsRationalPoint K x} = zClosure s :=
  hs.zClosure_isRationalPoint_of_closure hd.zClosure
theorem ZConstructible.exists_isRationalPoint (hs : ZConstructible s)
    (hd : DefinedOver K s) (hn : s.Nonempty) :
    ∃ x ∈ s, IsRationalPoint K x := by
  change Set.Nonempty {x | x ∈ s ∧ IsRationalPoint K x}
  rwa [← zClosure_nonempty, hs.zClosure_isRationalPoint hd, zClosure_nonempty]
theorem ZClosed.exists_isRationalPoint (hs : ZClosed s)
    (hd : DefinedOver K s) (hn : s.Nonempty) :
    ∃ x ∈ s, IsRationalPoint K x :=
  hs.zConstructible.exists_isRationalPoint hd hn
theorem ZIsComponent.definedOver (ht : ZIsComponent t s)
    (hs : DefinedOver K s) :
    DefinedOver K t := by
  let q := {x | x ∈ zClosure s ∧ IsRationalPoint K x}
  have hq : zClosure q = zClosure s := zClosed_zClosure.zClosure_isRationalPoint hs.zClosure
  have ht' := ht.zClosure_component
  have e := ht'.zClosure_dense_inter (fun x (hx : x ∈ q) => hx.1) hq.ge
  rw [zClosure_zClosure] at e
  rw [← ht.inter_zClosure_eq, ← e]
  exact hs.inter (DefinedOver.of_isRationalPoint fun _ h => h.1.2).zClosure
theorem ZIrreducible.zClosureOver_irreducible (hs : ZIrreducible s) :
    ZIrreducible (zClosureOver K s) := by
  obtain ⟨t,ht,hst⟩ := hs.exists_component (subset_zClosureOver (K := K))
  have h := zClosureOver_minimal hst (ht.zClosed zClosed_zClosureOver)
    (ht.definedOver definedOver_zClosureOver)
  rw [h.antisymm ht.subset]
  exact ht.irreducible
theorem zIrreducible_zClosureOver_singleton (x : X) :
    ZIrreducible (zClosureOver K {x}) :=
  zIrreducible_singleton.zClosureOver_irreducible
end
section
variable [ZFiniteType X]
theorem ZInducing.finite_equations_zClosureOver {ι : Type} {g : X → ι → ℂ}
    (hg : ZInducing g) (hr : EquivariantOver K g) (s : Set X) :
    ∃ p : Finset (MvPolynomial ι K),
      zClosureOver K s = {x | ∀ f ∈ p, MvPolynomial.aeval (g x) f = 0} := by
  classical
  let u := {f : MvPolynomial ι K | ∀ y ∈ s, MvPolynomial.aeval (g y) f = 0}
  let S (f : MvPolynomial ι K) := {x | MvPolynomial.aeval (g x) f = 0}
  obtain ⟨t, ht⟩ := exists_finite_iInter_zClosed (f := fun f : u => S f.val)
    (fun _ => (hg.regular.mv_aeval _).zClosed_eq_zero)
  refine ⟨t.image Subtype.val, ?_⟩
  calc
    _ = ⋂ f : u, S f.val := by
      ext x
      rw [hg.mem_zClosureOver_iff_polynomial hr, mem_iInter, Subtype.forall]
      rfl
    _ = _ := by
      rw [← ht]
      ext
      simp [S]
theorem ZClosed.exists_finite_params (hs : ZClosed s) (hd : DefinedOver K s) :
    ∃ a : Finset K, ∀ σ : GalC, (∀ k ∈ a, σ (algebraMap K ℂ k) = algebraMap K ℂ k) →
      MapsTo (twist σ) s s := by
  classical
  obtain ⟨ι,g,hg,hr⟩ := exists_zInducing_rat X
  obtain ⟨p,hp⟩ := hg.finite_equations_zClosureOver (hr.of_rat K) s
  rw [hs.zClosureOver_eq hd] at hp
  have H (f : MvPolynomial ι K) :
      ∃ a : Finset K, ∀ σ : GalC, (∀ k ∈ a, σ (algebraMap K ℂ k) = algebraMap K ℂ k) →
        ∀ x : X,
          σ (MvPolynomial.aeval (g x) f) = MvPolynomial.aeval (g (twist σ x)) f := by
    induction f using MvPolynomial.induction_on with
    | C k =>
      exact ⟨{k}, fun _ h _ => by simpa using h k (by simp)⟩
    | add _ _ ha hb =>
      obtain ⟨a,ha⟩ := ha
      obtain ⟨b,hb⟩ := hb
      refine ⟨a ∪ b, fun σ h x => ?_⟩
      rw [map_add, map_add, map_add,
        ha σ (fun _ hk => h _ (Finset.mem_union_left _ hk)),
        hb σ (fun _ hk => h _ (Finset.mem_union_right _ hk))]
    | mul_X _ i ha =>
      obtain ⟨a,ha⟩ := ha
      refine ⟨a, fun σ h x => ?_⟩
      rw [map_mul, map_mul, map_mul, ha σ h, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X, ← hr σ (.rat _)]
      rfl
  choose a ha using H
  rw [hp]
  refine ⟨p.biUnion a, fun σ h x hx f hf => ?_⟩
  rw [← ha f σ (fun _ hk => h _ (Finset.mem_biUnion.mpr ⟨f,hf,hk⟩)), hx f hf, map_zero]
end
variable {L : Type} [Field L] [Algebra L ℂ]
def zConjugates (K : Type) [Field K] [Algebra K ℂ] (s : Set X) : Set (Set X) :=
  {t | ∃ σ : GalC, Fixes σ K ∧ twist σ '' s = t}
omit [RationalFrame X] in
theorem zClosureOver_eq_zClosure_sUnion (s : Set X) :
    zClosureOver K s = zClosure (⋃₀ zConjugates K s) := by
  unfold zClosureOver
  congr 1
  ext
  simp [zConjugates]
theorem ZClosed.zClosureOver_eq_sUnion (hs : ZClosed s) (hf : (zConjugates K s).Finite) :
    zClosureOver K s = ⋃₀ zConjugates K s := by
  have := hf.to_subtype
  rw [zClosureOver_eq_zClosure_sUnion, sUnion_eq_iUnion]
  apply ZClosed.zClosure_eq
  apply zClosed_iUnion
  rintro ⟨_,σ,-,rfl⟩
  exact hs.image_twist σ
section Finite
omit [Preaffine X] [RationalFrame X]
theorem DefinedOver.image_twist_eq_of_agree (hs : DefinedOver L s)
    {σ τ : GalC} (h : ∀ x : L, σ (algebraMap L ℂ x) = τ (algebraMap L ℂ x)) :
    twist σ '' s = twist τ '' s := by
  have hfix : Fixes (σ.trans τ.symm) L := fun x => by
    rw [RingEquiv.trans_apply, h, τ.symm_apply_apply]
  conv_rhs => rw [← hs.image_twist hfix, image_image]
  simp only [twist_trans, twist_twist_symm]
variable (K) [Algebra K L] [IsScalarTower K L ℂ]
theorem DefinedOver.finite_zConjugates [FiniteDimensional K L] (hs : DefinedOver L s) :
    (zConjugates K s).Finite := by
  choose σ hσ e using fun t : zConjugates K s => t.prop
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective
    (fun t => (hσ t).algEquiv.toAlgHom.comp (IsScalarTower.toAlgHom K L ℂ)) ?_
  intro t u h
  apply Subtype.ext
  rw [← e t, ← e u]
  exact hs.image_twist_eq_of_agree (DFunLike.congr_fun h)
end Finite
section
variable [ZFiniteType X]
variable (K) [Algebra K L] [Algebra.IsAlgebraic K L]
omit [Algebra K ℂ] in
theorem ZClosed.definedOver_finite (hs : ZClosed s) (hd : DefinedOver L s) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ DefinedOver E s := by
  obtain ⟨a,ha⟩ := hs.exists_finite_params hd
  let E := IntermediateField.adjoin K (a : Set L)
  exact ⟨E, IntermediateField.finiteDimensional_adjoin fun _ _ =>
      (Algebra.IsAlgebraic.isAlgebraic _).isIntegral,
    fun σ h => ha σ (fun k hk =>
      h ⟨k, IntermediateField.subset_adjoin K (a : Set L) hk⟩)⟩
variable (L)
omit [Algebra K ℂ] in
theorem exists_zClosureOver_finite (s : Set X) :
    ∃ E : IntermediateField K L,
      FiniteDimensional K E ∧ zClosureOver E s = zClosureOver L s := by
  obtain ⟨E,hE,hd⟩ := (zClosed_zClosureOver (K := L) (s := s)).definedOver_finite K
    definedOver_zClosureOver
  exact ⟨E,hE,(zClosureOver_minimal subset_zClosureOver zClosed_zClosureOver hd).antisymm
    zClosureOver_anti⟩
variable [IsScalarTower K L ℂ]
theorem ZClosed.finite_zConjugates (hs : ZClosed s) (hd : DefinedOver L s) :
    (zConjugates K s).Finite := by
  obtain ⟨E,hE,he⟩ := hs.definedOver_finite K hd
  exact he.finite_zConjugates K
theorem finite_zConjugates_zClosureOver (s : Set X) :
    (zConjugates K (zClosureOver L s)).Finite :=
  zClosed_zClosureOver.finite_zConjugates K L definedOver_zClosureOver
theorem zClosureOver_eq_sUnion (s : Set X) :
    zClosureOver K s = ⋃₀ zConjugates K (zClosureOver L s) := by
  rw [← zClosed_zClosureOver.zClosureOver_eq_sUnion (finite_zConjugates_zClosureOver K L s)]
  exact (zClosureOver_mono subset_zClosureOver).antisymm
    (zClosureOver_minimal zClosureOver_anti zClosed_zClosureOver definedOver_zClosureOver)
end
section
variable [Affine X]
variable (K L) [Algebra K L] [IsScalarTower K L ℂ] [Algebra.IsAlgebraic K L] [IsAlgClosed L]
theorem ZIrreducible.component_mem_zConjugates (hs : ZIrreducible s)
    (ht : ZIsComponent t (zClosureOver K s)) :
    t ∈ zConjugates K (zClosureOver L s) := by
  have sub := ht.subset
  rw [zClosureOver_eq_sUnion K L] at sub
  have hclosed : ∀ u ∈ zConjugates K (zClosureOver L s), ZClosed u := by
    rintro _ ⟨σ,-,rfl⟩
    exact zClosed_zClosureOver.image_twist _
  obtain ⟨_,⟨σ,hσ,rfl⟩,hu⟩ := ht.irreducible.subset_sUnion
    (finite_zConjugates_zClosureOver K L s) hclosed sub
  exact ⟨σ,hσ,(ht.eq (hs.zClosureOver_irreducible.image_twist _)
    (image_subset_iff.mpr fun _ hx => definedOver_zClosureOver σ hσ
      (zClosureOver_anti hx)) hu).symm⟩
theorem ZIrreducible.isComponent_zClosureOver (hs : ZIrreducible s) :
    ZIsComponent (zClosureOver L s) (zClosureOver K s) := by
  obtain ⟨t,ht,-⟩ := hs.exists_component (subset_zClosureOver (K := K))
  obtain ⟨σ,hσ,rfl⟩ := hs.component_mem_zConjugates K L ht
  have h := ht.image_twist σ.symm
  rwa [definedOver_zClosureOver.image_twist hσ.symm, image_image,
    show (fun x : X => twist σ.symm (twist σ x)) = id from
      funext (twist_symm_twist σ), image_id] at h
theorem ZIrreducible.zComponents_zClosureOver (hs : ZIrreducible s) :
    zComponents (zClosureOver K s) = zConjugates K (zClosureOver L s) := by
  refine Set.ext fun t => ⟨hs.component_mem_zConjugates K L, ?_⟩
  rintro ⟨σ,hσ,rfl⟩
  have h := (hs.isComponent_zClosureOver K L).image_twist σ
  rw [definedOver_zClosureOver.image_twist hσ] at h
  exact h
theorem ZIrreducible.component_eq_zClosureOver (hs : ZIrreducible s)
    (ht : ZIsComponent t (zClosureOver K s)) (h : s ⊆ t) :
    t = zClosureOver L s :=
  ((hs.isComponent_zClosureOver K L).eq ht.irreducible ht.subset
    (zClosureOver_minimal h (ht.zClosed zClosed_zClosureOver)
      (ht.definedOver (definedOver_zClosureOver.mono L)))).symm
end
open Matrix
omit [RationalFrame X] [HasSigma X] in
theorem PrincipalChart.zClosure_preimage {Y : Type} [Preaffine Y]
    {f : X → Y} {d : Y → ℂ} (h : PrincipalChart f d) (v : Set Y) :
    zClosure (f ⁻¹' v) = f ⁻¹' zClosure v :=
  letI := zariski X
  letI := zariski Y
  (h.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage h.regular.continuous v).symm
variable {ι m n : Type}
theorem zClosure_pi_grid {u : ι → Set ℂ} (hu : ∀ i, (u i).Infinite) :
    zClosure {x : ι → ℂ | ∀ i, x i ∈ u i} = univ := by
  refine eq_univ_of_forall fun x => zInducing_id.mem_zClosure_iff_polynomial.mpr fun p hp => ?_
  have h : p = 0 := by
    apply MvPolynomial.funext_set u hu
    intro y hy
    rw [map_zero]
    exact hp y (fun i => hy i (mem_univ i))
  rw [h, map_zero]
theorem zClosure_matrix_grid {u : m → n → Set ℂ} (hu : ∀ i j, (u i j).Infinite) :
    zClosure {x : Matrix m n ℂ | ∀ i j, x i j ∈ u i j} = univ := by
  let f (x : m × n → ℂ) := Matrix.of fun i j => x (i,j)
  have hf : Regular f := regular_matrix_iff.mpr fun i j => regular_apply (i,j)
  have hm : MapsTo f {x | ∀ ij, x ij ∈ u ij.1 ij.2} {x | ∀ i j, x i j ∈ u i j} :=
    fun _ hx i j => hx (i,j)
  have h := hf.mapsTo_zClosure hm
  rw [zClosure_pi_grid (fun ij : m × n => hu ij.1 ij.2)] at h
  exact eq_univ_of_forall fun x => h (mem_univ (fun ij : m × n => x ij.1 ij.2))
variable (K)
theorem infinite_isRationalPoint :
    Set.Infinite {x : ℂ | IsRationalPoint K x} := by
  have : CharZero K := CharZero.of_module ℂ
  simp only [isRationalPoint_iff, ofPred_mem_eq]
  exact infinite_range_of_injective (algebraMap K ℂ).injective
theorem zClosure_complex_isRationalPoint :
    zClosure {x : ℂ | IsRationalPoint K x} = univ :=
  zClosure_eq_univ_of_infinite (infinite_isRationalPoint K)
theorem zClosure_units_isRationalPoint :
    zClosure {x : ℂˣ | IsRationalPoint K x} = univ := by
  simp only [isRationalPoint_units_iff]
  change zClosure (Units.val ⁻¹' {x : ℂ | IsRationalPoint K x}) = _
  rw [principalChart_units.zClosure_preimage, zClosure_complex_isRationalPoint, preimage_univ]
theorem zClosure_pi_isRationalPoint :
    zClosure {x : ι → ℂ | IsRationalPoint K x} = univ := by
  simp only [isRationalPoint_pi_iff]
  exact zClosure_pi_grid (fun _ => infinite_isRationalPoint K)
theorem zClosure_matrix_isRationalPoint :
    zClosure {x : Matrix m n ℂ | IsRationalPoint K x} = univ := by
  simp only [isRationalPoint_matrix_iff]
  exact zClosure_matrix_grid (fun _ _ => infinite_isRationalPoint K)
variable [Fintype n] [DecidableEq n]
theorem zClosure_GL_isRationalPoint :
    zClosure {x : GL n ℂ | IsRationalPoint K x} = univ := by
  simp only [isRationalPoint_gl_iff]
  change zClosure (Units.val ⁻¹' {x : Matrix n n ℂ | IsRationalPoint K x}) = _
  rw [principalChart_GL.zClosure_preimage, zClosure_matrix_isRationalPoint, preimage_univ]
theorem zClosure_range_GL_map :
    zClosure (range (GeneralLinearGroup.map (algebraMap K ℂ) : GL n K → GL n ℂ)) = univ := by
  simpa only [isRationalPoint_gl_iff_range, ← mem_range, ofPred_mem_eq] using
    zClosure_GL_isRationalPoint K (n := n)
end OAI361461.Groups
end
end
section
namespace OAI361461.Exponential.Displacement
open Groups
private theorem inputs (ι : Type) [Fintype ι] [DecidableEq ι] : CharacterGroupInputs ι where
  equations _ _ _ := mem_zClosureOver_iff_GLRelations.mpr
  powers G hg hc hd n hn := by
    have reg : Regular (fun x : Matrix.GeneralLinearGroup ι ℂ => x ^ n) := regular_id.pow n
    apply (hc.subset_zClosure_image_pow hn.ne').trans
    rw [← reg.zClosure_image_zClosure (s := {x | x ∈ G ∧ IsRationalPoint qbar x})]
    exact zClosure_mono (Set.image_mono (hg.zClosure_isRationalPoint hd).ge)
  closure_subgroup H := ⟨_,coe_zSubgroupClosure H⟩
  fst_closed _ h := h.map regular_monoidHom_fst
  descend H G f g hh hG hf hg hs hk := by
    have := hh.affine_subgroup
    have := hG.affine_subgroup
    obtain ⟨k,hreg,rfl⟩ := hf.exists_factor hs hg hk
    exact ⟨k,hreg,fun _ => rfl⟩
theorem CharacterInputs.assemblyStep : CharacterInputs where
  groups := inputs
  uncountable σ := show ¬ Countable σ.S from not_countable
end OAI361461.Exponential.Displacement
end
section
open OAI361461.Exponential.Displacement
end
section
section
noncomputable section
namespace OAI361461.MatrixApprox
open Matrix
open Real (exp log)
variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}
section rank
variable [Field K] [Fintype n]
theorem rank_add_le (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  unfold rank
  rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
namespace LowRank
theorem mono (h : LowRank r A) (hrs : r ≤ s) : LowRank s A := le_trans h hrs
theorem nonneg (h : LowRank r A) : 0 ≤ r := le_trans (Nat.cast_nonneg _) h
theorem zero : LowRank 0 (0 : Matrix m n K) := by simp [LowRank]
theorem eq_zero (h : LowRank 0 A) : A = 0 := by
  classical
  have he : A.rank = 0 := by simpa [LowRank] using h
  have hf : A.mulVecLin = 0 :=
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp he)
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [zero_mulVec]
  exact DFunLike.congr_fun hf _
theorem width (A : Matrix m n K) : LowRank (Fintype.card n) A :=
  Nat.cast_le.mpr A.rank_le_card_width
theorem height [Fintype m] (A : Matrix m n K) : LowRank (Fintype.card m) A :=
  Nat.cast_le.mpr A.rank_le_card_height
theorem add (h : LowRank r A) (h' : LowRank s B) : LowRank (r+s) (A+B) := by
  have H := (Nat.cast_le (α:=ℝ)).mpr (rank_add_le A B)
  rw [Nat.cast_add] at H
  exact H.trans (add_le_add h h')
theorem mul_right [Fintype p] (h : LowRank r A) (B : Matrix n p K) : LowRank r (A * B) :=
  (Nat.cast_le.mpr (A.rank_mul_le_left B)).trans h
theorem mul_left [Fintype m] (h : LowRank r A) (B : Matrix p m K) : LowRank r (B * A) :=
  (Nat.cast_le.mpr (B.rank_mul_le_right A)).trans h
theorem mul [Fintype p] (A : Matrix m p K) (B : Matrix p n K) :
    LowRank (Fintype.card p) (A * B) :=
  (width A).mul_right B
theorem smul (h : LowRank r A) (c : K) : LowRank r (c • A) := by
  classical
  simpa only [Matrix.mul_smul, Matrix.mul_one] using
    h.mul_right (c • (1 : Matrix n n K))
theorem neg (h : LowRank r A) : LowRank r (-A) := by simpa using h.smul (-1)
theorem sub (h : LowRank r A) (h' : LowRank s B) : LowRank (r+s) (A-B) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg
theorem transpose [Fintype m] (h : LowRank r A) : LowRank r Aᵀ := by
  simpa only [LowRank, rank_transpose] using h
theorem submatrix [Fintype q] (h : LowRank r A) (f : p → m) (g : q → n) :
    LowRank r (A.submatrix f g) :=
  (Nat.cast_le.mpr (A.rank_submatrix_le f g)).trans h
theorem reindex [Fintype q] (h : LowRank r A) (f : m ≃ p) (g : n ≃ q) :
    LowRank r (reindex f g A) := h.submatrix _ _
theorem finset_sum {T : Finset ι} {A : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i ∈ T, LowRank (r i) (A i)) :
    LowRank (∑ i ∈ T, r i) (∑ i ∈ T, A i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem sum [Fintype ι] {A : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, LowRank (r i) (A i)) :
    LowRank (∑ i, r i) (∑ i, A i) :=
  finset_sum (fun i _ => h i)
theorem vecMulVec (u : m → K) (v : n → K) : LowRank 1 (vecMulVec u v) := by
  simpa only [LowRank, Nat.cast_one] using (Nat.cast_le (α:=ℝ)).mpr (rank_vecMulVec_le u v)
theorem mul_sub_mul [Fintype p] {B B' : Matrix n p K}
    (h : LowRank r (A-A')) (h' : LowRank s (B-B')) :
    LowRank (r+s) (A*B - A'*B') := by
  simpa only [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] using
    (h.mul_right B).add (h'.mul_left A')
theorem of_cols (P : n → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P j → A i j = 0) :
    LowRank (Fintype.card {j // P j}) A := by
  classical
  let V : Matrix {j // P j} n K := Matrix.of fun j k => if j.val = k then 1 else 0
  suffices (A.submatrix id (Subtype.val : {j // P j} → n)) * V = A from this ▸ mul _ V
  ext i k
  rw [Matrix.mul_apply]
  simp only [V, submatrix_apply, id_eq, of_apply]
  by_cases hk : P k
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : {j // P j})]
    · simp
    · intro j _ hj
      rw [if_neg (fun he => hj (Subtype.ext he)), mul_zero]
    · simp
  · rw [h i k hk, Finset.sum_eq_zero]
    intro j _
    rw [if_neg (fun he : j.val = k => hk (he ▸ j.2)), mul_zero]
theorem of_rows [Fintype m] (P : m → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P i → A i j = 0) :
    LowRank (Fintype.card {i // P i}) A := by
  simpa using (of_cols (A:=Aᵀ) P (fun i j => h j i)).transpose
end LowRank
end rank
section small
variable [NormedField K]
theorem norm_mul_le_exp {x y : K} (hx : ‖x‖ ≤ exp a) (hy : ‖y‖ ≤ exp b) :
    ‖x*y‖ ≤ exp (a+b) := by
  rw [norm_mul, Real.exp_add]
  exact mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le
theorem norm_add_le_exp {x y : K} (hx : ‖x‖ ≤ exp a) (hy : ‖y‖ ≤ exp b) :
    ‖x+y‖ ≤ exp (max a b + 1) := by
  rw [Real.exp_add]
  calc
    _ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
    _ ≤ exp (max a b) + exp (max a b) :=
      add_le_add (hx.trans (Real.exp_le_exp.mpr (le_max_left ..)))
        (hy.trans (Real.exp_le_exp.mpr (le_max_right ..)))
    _ ≤ _ := by
      simpa only [mul_add, mul_one] using
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos (max a b)).le
theorem norm_finset_sum_le_exp {T : Finset ι} {f : ι → K}
    (h : ∀ i ∈ T, ‖f i‖ ≤ exp a) :
    ‖∑ i ∈ T, f i‖ ≤ exp (a + log T.card) := by
  refine (norm_sum_le_of_le T h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  rcases (Nat.cast_nonneg (α:=ℝ) T.card).eq_or_lt with he|hp
  · rw [← he, zero_mul]
    exact (Real.exp_pos _).le
  · rw [Real.exp_add, Real.exp_log hp, mul_comm]
theorem norm_sum_le_exp [Fintype ι] {f : ι → K} (h : ∀ i, ‖f i‖ ≤ exp a) :
    ‖∑ i, f i‖ ≤ exp (a + log (Fintype.card ι)) :=
  norm_finset_sum_le_exp (fun i _ => h i)
namespace MatSmall
theorem mono (h : MatSmall a A) (hab : a ≤ b) : MatSmall b A :=
  fun i j => (h i j).trans (Real.exp_le_exp.mpr hab)
theorem zero : MatSmall a (0 : Matrix m n K) := by
  intro i j; simpa using (Real.exp_pos a).le
theorem neg (h : MatSmall a A) : MatSmall a (-A) := by
  intro i j; simpa using h i j
theorem add (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (max a b + 1) (A+B) :=
  fun i j => norm_add_le_exp (h i j) (h' i j)
theorem sub (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (max a b + 1) (A-B) := by rw [sub_eq_add_neg]; exact h.add h'.neg
theorem smul (h : MatSmall a A) {c : K} (h' : ‖c‖ ≤ exp b) :
    MatSmall (b+a) (c • A) :=
  fun i j => norm_mul_le_exp h' (h i j)
theorem mul [Fintype n] {B : Matrix n p K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a+b + log (Fintype.card n)) (A*B) := by
  intro i j; rw [Matrix.mul_apply]
  exact norm_sum_le_exp (fun k => norm_mul_le_exp (h i k) (h' k j))
theorem transpose (h : MatSmall a A) : MatSmall a Aᵀ := fun i j => h j i
theorem submatrix (h : MatSmall a A) (f : p → m) (g : q → n) :
    MatSmall a (A.submatrix f g) :=
  fun i j => h (f i) (g j)
theorem reindex (h : MatSmall a A) (f : m ≃ p) (g : n ≃ q) :
    MatSmall a (reindex f g A) := h.submatrix _ _
theorem finset_sum {T : Finset ι} {A : ι → Matrix m n K}
    (h : ∀ i ∈ T, MatSmall a (A i)) :
    MatSmall (a + log T.card) (∑ i ∈ T, A i) := by
  intro i j; rw [Matrix.sum_apply]
  exact norm_finset_sum_le_exp (fun k hk => h k hk i j)
theorem sum [Fintype ι] {A : ι → Matrix m n K} (h : ∀ i, MatSmall a (A i)) :
    MatSmall (a + log (Fintype.card ι)) (∑ i, A i) :=
  finset_sum (fun i _ => h i)
theorem diagonal [DecidableEq m] {f : m → K} (h : ∀ i, ‖f i‖ ≤ exp a) :
    MatSmall a (diagonal f) := by
  intro i j
  rw [diagonal_apply]
  split
  · exact h _
  · simpa using (Real.exp_pos a).le
theorem one [DecidableEq m] : MatSmall 0 (1 : Matrix m m K) := by
  intro i j; rw [one_apply]; split <;> simp
end MatSmall
end small
section near
variable [NormedField K] [Fintype n]
theorem MatSmall.near (h : MatSmall a (A-B)) : Near 0 a A B :=
  ⟨0, LowRank.zero, by simpa⟩
theorem LowRank.near (h : LowRank r (A-B)) (a : ℝ) : Near r a A B :=
  ⟨_, h, by rw [sub_self]; exact MatSmall.zero⟩
namespace Near
theorem mono (h : Near r a A B) (hrs : r ≤ s) (hab : a ≤ b) : Near s b A B := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨X, hX.mono hrs, e.mono hab⟩
theorem nonneg (h : Near r a A B) : 0 ≤ r := by
  obtain ⟨_, hX, _⟩ := h
  exact hX.nonneg
theorem refl (a : ℝ) (A : Matrix m n K) : Near 0 a A A :=
  MatSmall.near (by rw [sub_self]; exact MatSmall.zero)
theorem symm (h : Near r a A B) : Near r a B A := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨-X, hX.neg, by rw [show B-A - -X = -(A-B-X) by abel]; exact e.neg⟩
theorem small (h : Near 0 a A B) : MatSmall a (A-B) := by
  obtain ⟨X, hX, e⟩ := h
  simpa [hX.eq_zero] using e
theorem of_corrected {C : Matrix m n K} (e : MatSmall a (A-C)) (h : LowRank r (C-B)) :
    Near r a A B := ⟨_, h, by simpa⟩
theorem corrected (h : Near r a A B) :
    ∃ C, MatSmall a (A-C) ∧ LowRank r (C-B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨B+X, by rwa [← sub_sub], by simpa⟩
theorem corrected' (h : Near r a A B) :
    ∃ C, LowRank r (A-C) ∧ MatSmall a (C-B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨A-X, by simpa, by rwa [sub_right_comm]⟩
theorem trans (h : Near r a A B) (h' : Near s b B B') :
    Near (r+s) (max a b + 1) A B' := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  refine ⟨_, hX.add hY, ?_⟩
  rw [show A-B'-(X+Y) = (A-B-X)+(B-B'-Y) by abel]
  exact e.add f
theorem trans_lowRank (h : Near r a A B) (h' : LowRank s (B-B')) :
    Near (r+s) a A B' := by
  obtain ⟨C, e, hC⟩ := h.corrected
  exact of_corrected e (by simpa using hC.add h')
theorem neg (h : Near r a A A') : Near r a (-A) (-A') := by
  obtain ⟨X, hX, e⟩ := h.symm
  exact ⟨X, hX, by rw [show -A - -A' = A'-A by abel]; exact e⟩
theorem add (h : Near r a A A') (h' : Near s b B B') :
    Near (r+s) (max a b + 1) (A+B) (A'+B') := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  refine ⟨_, hX.add hY, ?_⟩
  rw [show A+B-(A'+B')-(X+Y) = (A-A'-X)+(B-B'-Y) by abel]
  exact e.add f
theorem sub (h : Near r a A A') (h' : Near s b B B') :
    Near (r+s) (max a b + 1) (A-B) (A'-B') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
theorem smul (h : Near r a A A') {c : K} (h' : ‖c‖ ≤ exp b) :
    Near r (b+a) (c • A) (c • A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.smul c, by simpa only [smul_sub] using e.smul h'⟩
theorem transpose [Fintype m] (h : Near r a A A') : Near r a Aᵀ A'ᵀ := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.transpose, by simpa using e.transpose⟩
theorem submatrix [Fintype q] (h : Near r a A A') (f : p → m) (g : q → n) :
    Near r a (A.submatrix f g) (A'.submatrix f g) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.submatrix f g, e.submatrix f g⟩
theorem reindex [Fintype q] (h : Near r a A A') (f : m ≃ p) (g : n ≃ q) :
    Near r a (reindex f g A) (reindex f g A') := h.submatrix _ _
theorem finset_sum {T : Finset ι} {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i ∈ T, Near (r i) a (A i) (B i)) :
    Near (∑ i ∈ T, r i) (a + log T.card) (∑ i ∈ T, A i) (∑ i ∈ T, B i) := by
  unfold Near at h
  choose! X hX e using h
  exact ⟨_, LowRank.finset_sum hX, by
    simpa only [Finset.sum_sub_distrib] using MatSmall.finset_sum e⟩
theorem sum [Fintype ι] {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, Near (r i) a (A i) (B i)) :
    Near (∑ i, r i) (a + log (Fintype.card ι)) (∑ i, A i) (∑ i, B i) :=
  finset_sum (fun i _ => h i)
theorem mul_right [Fintype p] {B : Matrix n p K} (h : Near r a A A') (hB : MatSmall b B) :
    Near r (a+b + log (Fintype.card n)) (A*B) (A'*B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right B, by simpa only [Matrix.sub_mul] using e.mul hB⟩
theorem mul_left [Fintype m] {B : Matrix p m K} (h : Near r a A A') (hB : MatSmall b B) :
    Near r (b+a + log (Fintype.card m)) (B*A) (B*A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left B, by simpa only [Matrix.mul_sub] using hB.mul e⟩
variable [Fintype p] {B B' : Matrix n p K} {e f : ℝ}
theorem mul_cross (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A') (hB : MatSmall b B) :
    Near (r+s) (max (e+b) (a+f) + log (Fintype.card n) + 1) (A*B) (A'*B') := by
  rw [← max_add_add_right]
  exact (h.mul_right hB).trans (h'.mul_left hA)
theorem error_arithmetic (a b e f d : ℝ) :
    max (e+b+d) (max a e + 1 + f + d) + 1 ≤
      max (e+b) (max (a+f) (e+f)) + d + 2 := by
  rw [max_add_add_right a e f]
  rw [← max_add_add_right _ _ 1]
  exact max_le (by linarith [le_max_left (e+b) (max a e + f)])
    (by linarith [le_max_right (e+b) (max a e + f)])
theorem mul (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A) (hB : MatSmall b B) :
    Near (r+s) (max (e+b) (max (a+f) (e+f)) + log (Fintype.card n) + 2) (A*B) (A'*B') := by
  obtain ⟨C, hC, rC⟩ := h.corrected
  obtain ⟨D, hD, rD⟩ := h'.corrected
  refine of_corrected ?_ (rC.mul_sub_mul rD)
  have hCs : MatSmall (max a e + 1) C := by simpa using hA.sub hC
  have hsum := (hC.mul hB).add (hCs.mul hD)
  rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] at hsum
  exact hsum.mono (error_arithmetic ..)
theorem mul_precision {c : ℝ} (h : Near r (a-c) A A') (h' : Near s (b-c) B B')
    (hA : MatSmall a A) (hB : MatSmall b B) (hc : 0 ≤ c) :
    Near (r+s) (a+b + log (Fintype.card n) + 2 - c) (A*B) (A'*B') := by
  refine (h.mul h' hA hB).mono le_rfl ?_
  rw [max_eq_left (show a-c+(b-c) ≤ a+(b-c) by linarith),
      max_eq_left (show a+(b-c) ≤ a-c+b by linarith)]
  linarith
end Near
end near
end OAI361461.MatrixApprox
end
end
end
section
section
namespace Matrix
variable {K L : Type*} [Field K] [Field L]
variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype q]
open Set in
theorem det_submatrix_ne_zero_iff [DecidableEq q] (M : Matrix m n K)
    (hq : M.rank = Fintype.card q) (rows : q → m) (cols : q → n) :
    (M.submatrix rows cols).det ≠ 0 ↔
      LinearIndependent K (M.row ∘ rows) ∧ LinearIndependent K (M.col ∘ cols) := by
  let restrict := LinearMap.funLeft K K cols
  constructor
  · intro h
    exact ⟨LinearIndependent.of_comp restrict (Matrix.linearIndependent_rows_of_det_ne_zero h),
      LinearIndependent.of_comp (LinearMap.funLeft K K rows)
        (Matrix.linearIndependent_cols_of_det_ne_zero h)⟩
  · rintro ⟨hrows, hcols⟩
    have hspan : Submodule.span K (range (M.row ∘ rows)) = Submodule.span K (range M.row) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_mono (range_comp_subset_range ..)
      · rw [← M.rank_eq_finrank_span_row, hq]
        simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hrows).symm
    have hrank : (M.submatrix rows cols).rank = (M.submatrix id cols).rank := by
      rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
      have hs := congrArg (Submodule.map restrict) hspan
      rw [Submodule.map_span, Submodule.map_span, ← range_comp, ← range_comp] at hs
      exact congrArg (fun S : Submodule K (q → K) => Module.finrank K S) hs
    have hfull : (M.submatrix rows cols).rank = Fintype.card q := by
      rw [hrank, Matrix.rank_eq_finrank_span_cols]
      exact (linearIndependent_iff_card_eq_finrank_span.mp hcols).symm
    have h : LinearIndependent K (M.submatrix rows cols).row := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      exact hfull.symm.trans (Matrix.rank_eq_finrank_span_row _)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero
lemma exists_independent_rows (M : Matrix m n K) (h : Fintype.card q ≤ M.rank) :
    ∃ f : q ↪ m, LinearIndependent K (M.row ∘ f) := by
  classical
  obtain ⟨ι, s, hs, hs', hi⟩ := exists_linearIndependent' K M.row
  let := Fintype.ofInjective s hs
  replace h : Fintype.card q ≤ Fintype.card ι := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hi, Set.finrank, hs',
      ← M.rank_eq_finrank_span_row]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨e.trans ⟨s, hs⟩, hi.comp _ e.injective⟩
lemma exists_independent_cols (M : Matrix m n K) (h : Fintype.card q ≤ M.rank) :
    ∃ f : q ↪ n, LinearIndependent K (M.col ∘ f) :=
  M.transpose.exists_independent_rows (by simpa using h)
lemma exists_submatrix_det_ne_zero [DecidableEq q] (M : Matrix m n K)
    (h : Fintype.card q ≤ M.rank) :
    ∃ (f : q ↪ m) (g : q ↪ n), (M.submatrix f g).det ≠ 0 := by
  obtain ⟨f, hf⟩ := M.exists_independent_rows h
  let N := M.submatrix f id
  have hN : N.rank = Fintype.card q := N.rank_eq_finrank_span_row.trans
    (linearIndependent_iff_card_eq_finrank_span.mp hf).symm
  obtain ⟨g, hg⟩ := N.exists_independent_cols hN.ge
  exact ⟨f, g, (N.det_submatrix_ne_zero_iff hN id g).mpr ⟨hf, hg⟩⟩
omit [Fintype m] in
lemma le_rank_of_submatrix_det_ne_zero [DecidableEq q] {M : Matrix m n K}
    {f : q → m} {g : q → n} (h : (M.submatrix f g).det ≠ 0) :
    Fintype.card q ≤ M.rank := by
  rw [← rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))]
  exact M.rank_submatrix_le _ _
theorem le_rank_iff_minor (M : Matrix m n K) (r : ℕ) :
    r ≤ M.rank ↔ ∃ (f : Fin r → m) (g : Fin r → n), (M.submatrix f g).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨f, g, h⟩ := M.exists_submatrix_det_ne_zero
      (show Fintype.card (Fin r) ≤ M.rank by simpa using h)
    exact ⟨_, _, h⟩
  · rintro ⟨f, g, h⟩
    simpa only [Fintype.card_fin] using le_rank_of_submatrix_det_ne_zero h
theorem rank_map (M : Matrix m n K) (j : K →+* L) :
    (M.map j).rank = M.rank := by
  have eqv (r : ℕ) : r ≤ (M.map j).rank ↔ r ≤ M.rank := by
    rw [le_rank_iff_minor, le_rank_iff_minor]
    apply exists_congr
    intro f
    apply exists_congr
    intro g
    rw [← j.injective.ne_iff, map_zero, j.map_det]
    rfl
  exact le_antisymm ((eqv _).mp le_rfl) ((eqv _).mpr le_rfl)
variable [Fintype p]
omit [Fintype m] in
lemma range_fromCols {R : Type*} [CommSemiring R] (M : Matrix m n R) (N : Matrix m p R) :
    (M.fromCols N).mulVecLin.range = M.mulVecLin.range ⊔ N.mulVecLin.range := by
  rw [range_mulVecLin, range_mulVecLin, range_mulVecLin, ← Submodule.span_union]
  congr 1
  ext x
  simp only [Set.mem_range, Sum.exists, Set.mem_union]
  rfl
omit [Fintype m] in
lemma range_le_iff_rank (M : Matrix m n K) (N : Matrix m p K) :
    M.mulVecLin.range ≤ N.mulVecLin.range ↔ (M.fromCols N).rank ≤ N.rank := by
  rw [rank, rank, range_fromCols]
  constructor
  · intro h
    exact Submodule.finrank_mono (sup_le h le_rfl)
  · intro h
    exact sup_eq_right.mp (Submodule.eq_of_le_of_finrank_le le_sup_right h).symm
lemma range_map_le_iff (M : Matrix m n K) (N : Matrix m p K) (j : K →+* L) :
    (M.map j).mulVecLin.range ≤ (N.map j).mulVecLin.range ↔ M.mulVecLin.range ≤ N.mulVecLin.range := by
  rw [range_le_iff_rank, range_le_iff_rank, ← fromCols_map, rank_map, rank_map]
lemma mem_range_map_iff (M : Matrix m n K) (j : K →+* L) (x : m → K) :
    j ∘ x ∈ (M.map j).mulVecLin.range ↔ x ∈ M.mulVecLin.range := by
  have := range_map_le_iff (replicateCol Unit x) M j
  simpa only [range_mulVecLin, Submodule.span_le, Set.range_subset_iff, Unique.forall_iff] using! this
omit [Fintype m] in
lemma injective_mulVec_iff_rank (M : Matrix m n K) :
    Function.Injective M.mulVec ↔ M.rank = Fintype.card n := by
  change Function.Injective M.mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero, rank]
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  omega
lemma surjective_mulVec_iff_rank (M : Matrix m n K) :
    Function.Surjective M.mulVec ↔ M.rank = Fintype.card m := by
  change Function.Surjective M.mulVecLin ↔ _
  rw [← LinearMap.range_eq_top, rank, ← Module.finrank_pi K]
  constructor
  · intro h; rw [h]; simp
  · exact Submodule.eq_top_of_finrank_eq
lemma injective_mulVec_map_iff (M : Matrix m n K) (j : K →+* L) :
    Function.Injective (M.map j).mulVec ↔ Function.Injective M.mulVec := by
  rw [injective_mulVec_iff_rank, injective_mulVec_iff_rank, rank_map]
lemma surjective_mulVec_map_iff (M : Matrix m n K) (j : K →+* L) :
    Function.Surjective (M.map j).mulVec ↔ Function.Surjective M.mulVec := by
  rw [surjective_mulVec_iff_rank, surjective_mulVec_iff_rank, rank_map]
end Matrix
open Module in
lemma LinearMap.finrank_map_add_finrank_inf_ker {L : Type*} [Field L] {V W : Type*}
    [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W]
    (f : V →ₗ[L] W) (U : Submodule L V) [FiniteDimensional L U] :
    finrank L (U.map f) + finrank L ↥(U ⊓ f.ker) = finrank L U := by
  have hr : (f.domRestrict U).range = U.map f := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hk : ((f.domRestrict U).ker).map U.subtype = U ⊓ f.ker := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.property, hy⟩
    · rintro ⟨hx, hf⟩; exact ⟨⟨x, hx⟩, hf, rfl⟩
  have hd := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [hr, ← Submodule.finrank_map_subtype_eq U, hk] at hd
  exact hd
namespace Matrix
lemma rank_add_rank_le_rank_mul_add_card {m n p K : Type*} [Field K] [Fintype n] [Fintype p]
    (M : Matrix m n K) (N : Matrix n p K) :
    M.rank + N.rank ≤ (M * N).rank + Fintype.card n := by
  rw [rank, rank, rank, mulVecLin_mul, LinearMap.range_comp]
  have hp := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hp
  have hn := M.mulVecLin.finrank_map_add_finrank_inf_ker N.mulVecLin.range
  have hk := Submodule.finrank_mono (inf_le_right (a := N.mulVecLin.range) (b := M.mulVecLin.ker))
  omega
end Matrix
end
end
section
section
noncomputable section
namespace OAI361461.MatrixApprox
open Matrix
open Real (exp log)
variable {m n p q K : Type*} {A : Matrix m n K}
section basisMap
section
variable (K) [Zero K] [One K]
open Classical in
def basisMap (f : n → m) : Matrix m n K := (1 : Matrix m m K).submatrix id f
theorem basisMap_apply [DecidableEq m] (f : n → m) (i j) :
    basisMap K f i j = if i = f j then 1 else 0 := by
  simp only [basisMap, submatrix_apply, one_apply, id_eq]
  congr
@[simp]
theorem basisMap_id [DecidableEq m] :
    basisMap K (id : m → m) = 1 := by
  ext; rw [basisMap_apply, one_apply]; rfl
theorem basisMap_transpose (e : m ≃ n) :
    (basisMap K e)ᵀ = basisMap K e.symm := by
  classical
  ext i j
  rw [transpose_apply, basisMap_apply, basisMap_apply]
  simp only [eq_comm (a := j), e.eq_symm_apply]
theorem basisMap_map {L : Type*} [Zero L] [One L]
    {F : Type*} [FunLike F K L] [ZeroHomClass F K L] [OneHomClass F K L]
    (f : n → m) (σ : F) :
    (basisMap K f).map σ = basisMap L f := by
  classical
  ext
  rw [map_apply, basisMap_apply, basisMap_apply, apply_ite σ, map_one, map_zero]
end
section
variable [Semiring K]
theorem mul_basisMap [Fintype n] (A : Matrix m n K) (f : p → n) :
    A * basisMap K f = A.submatrix id f := by
  classical
  ext
  simp [mul_apply, basisMap_apply]
theorem basisMap_transpose_mul [Fintype m] (f : p → m) (A : Matrix m n K) :
    (basisMap K f)ᵀ * A = A.submatrix f id := by
  classical
  ext
  simp [mul_apply, basisMap_apply]
theorem submatrix_eq [Fintype m] [Fintype n] (A : Matrix m n K) (f : p → m) (g : q → n) :
    A.submatrix f g = (basisMap K f)ᵀ * A * basisMap K g := by
  rw [mul_basisMap, basisMap_transpose_mul]; rfl
theorem basisMap_mul [Fintype m] (e : m ≃ p) (A : Matrix m n K) :
    basisMap K e * A = A.submatrix e.symm id := by
  simpa [basisMap_transpose] using basisMap_transpose_mul e.symm A
theorem basisMap_comp (K : Type*) [Semiring K] [Fintype n] (f : n → m) (g : p → n) :
    basisMap K (f ∘ g) = basisMap K f * basisMap K g := by
  rw [mul_basisMap]
  rfl
variable {f : m → p}
theorem basisMap_left_inv [Fintype p] [DecidableEq m] (hf : Function.Injective f) :
    (basisMap K f)ᵀ * basisMap K f = 1 := by
  classical
  rw [basisMap_transpose_mul]
  ext i j
  simp only [submatrix_apply, id_eq, basisMap_apply, one_apply, hf.eq_iff]
variable [Fintype m]
theorem basisMap_mul_apply (hf : Function.Injective f) (A : Matrix m n K) (i j) :
    (basisMap K f * A) (f i) j = A i j := by
  classical
  simp [mul_apply, basisMap_apply, hf.eq_iff]
theorem basisMap_mul_apply_of_notMem {i} (hi : i ∉ Set.range f)
    (A : Matrix m n K) (j) :
    (basisMap K f * A) i j = 0 := by
  classical
  rw [mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [basisMap_apply, if_neg (fun e => hi ⟨k, e.symm⟩), zero_mul]
theorem mul_basisMap_transpose_apply (hf : Function.Injective f) (A : Matrix n m K) (i j) :
    (A * (basisMap K f)ᵀ) i (f j) = A i j := by
  classical
  simp [mul_apply, basisMap_apply, hf.eq_iff]
theorem mul_basisMap_transpose_apply_of_notMem {j} (hj : j ∉ Set.range f)
    (A : Matrix n m K) (i) :
    (A * (basisMap K f)ᵀ) i j = 0 := by
  classical
  rw [mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [transpose_apply, basisMap_apply, if_neg (fun e => hj ⟨k, e.symm⟩), mul_zero]
theorem extend_mul_extend [Fintype p] (hf : Function.Injective f)
    (X : Matrix n m K) (Y : Matrix m q K) :
    X * (basisMap K f)ᵀ * (basisMap K f * Y) = X * Y := by
  classical
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y, basisMap_left_inv hf, Matrix.one_mul]
end
section
variable [NormedField K] {a r : ℝ}
theorem basisMap_small (f : n → m) : MatSmall 0 (basisMap K f) := by
  classical
  intro i j; rw [basisMap_apply]; split <;> simp
theorem MatSmall.extend_rows [Fintype m] {f : m → p} (h : MatSmall a A)
    (hf : Function.Injective f) :
    MatSmall a (basisMap K f * A) := by
  intro i j
  by_cases hi : i ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hi
    rw [basisMap_mul_apply hf]; exact h i j
  · rw [basisMap_mul_apply_of_notMem hi, norm_zero]
    exact (Real.exp_pos _).le
theorem MatSmall.extend_cols [Fintype n] {f : n → p} (h : MatSmall a A)
    (hf : Function.Injective f) :
    MatSmall a (A * (basisMap K f)ᵀ) := by
  simpa only [transpose_mul, transpose_transpose] using (h.transpose.extend_rows hf).transpose
variable [Fintype n] {A' : Matrix m n K}
theorem Near.extend_rows [Fintype m] {f : m → p} (h : Near r a A A')
    (hf : Function.Injective f) :
    Near r a (basisMap K f * A) (basisMap K f * A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left (basisMap K f), by
    simpa only [Matrix.mul_sub] using e.extend_rows hf⟩
theorem Near.extend_cols [Fintype p] {f : n → p} (h : Near r a A A')
    (hf : Function.Injective f) :
    Near r a (A * (basisMap K f)ᵀ) (A' * (basisMap K f)ᵀ) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right (basisMap K f)ᵀ, by
    simpa only [Matrix.sub_mul] using e.extend_cols hf⟩
end
end basisMap
theorem range_le_iff_exists_mul [CommSemiring K] [Fintype n] [Fintype p]
    (A : Matrix m n K) (B : Matrix m p K) :
    A.mulVecLin.range ≤ B.mulVecLin.range ↔ ∃ X : Matrix p n K, B * X = A := by
  constructor
  · intro h
    rw [range_mulVecLin, Submodule.span_le, Set.range_subset_iff] at h
    change ∀ i, ∃ x, B *ᵥ x = A.col i at h
    choose x hx using h
    exact ⟨(Matrix.of x)ᵀ, Matrix.ext fun i j => congrFun (hx j) i⟩
  · rintro ⟨X, rfl⟩
    rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
section rank
variable [Field K] [Fintype n] [Fintype p]
theorem exists_factor_cols (g : p → n) (h : A.rank ≤ (A.submatrix id g).rank) :
    ∃ Y : Matrix p n K, A.submatrix id g * Y = A := by
  rw [← range_le_iff_exists_mul]
  refine ge_of_eq (Submodule.eq_of_le_of_finrank_le ?_ h)
  exact (range_le_iff_exists_mul ..).mpr ⟨_, mul_basisMap A g⟩
section
variable [DecidableEq p]
theorem skeleton (hr : A.rank ≤ Fintype.card p) {f : p → m} {g : p → n}
    (h : (A.submatrix f g).det ≠ 0) :
    A.submatrix id g * (A.submatrix f g)⁻¹ * A.submatrix f id = A := by
  obtain ⟨Y, hY⟩ := exists_factor_cols g
    (hr.trans (le_rank_of_submatrix_det_ne_zero (f := f) (g := id) h))
  have e : A.submatrix f id = A.submatrix f g * Y :=
    congrArg (fun M => M.submatrix f id) hY.symm
  rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mul, hY]
variable [Fintype m]
theorem le_rank_iff_op (A : Matrix m n K) :
    Fintype.card p ≤ A.rank ↔
      ∃ L : Matrix p m K, ∃ R : Matrix n p K, L * A * R = 1 := by
  constructor
  · intro h
    obtain ⟨f, g, hfg⟩ := A.exists_submatrix_det_ne_zero h
    refine ⟨(A.submatrix f g)⁻¹ * (basisMap K f)ᵀ, basisMap K g, ?_⟩
    rw [Matrix.mul_assoc _ _ A, Matrix.mul_assoc, ← submatrix_eq]
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hfg)
  · rintro ⟨L, R, e⟩
    simpa only [e, rank_one] using ((L*A).rank_mul_le_left R).trans (L.rank_mul_le_right A)
end
variable [Fintype m]
theorem op_to_rank (A : Matrix m n K) :
    ∃ L : Matrix (Fin A.rank) m K, ∃ R : Matrix n (Fin A.rank) K, L * A * R = 1 :=
  (le_rank_iff_op A).mp (Fintype.card_fin _).le
theorem factor_rank (A : Matrix m n K) :
    ∃ X : Matrix m (Fin A.rank) K, ∃ Y : Matrix (Fin A.rank) n K, X * Y = A := by
  obtain ⟨f, g, h⟩ := (A.le_rank_iff_minor _).mp le_rfl
  exact ⟨_, _, skeleton (Fintype.card_fin _).ge h⟩
theorem rank_le_iff_factor (A : Matrix m n K) :
    A.rank ≤ Fintype.card p ↔
      ∃ X : Matrix m p K, ∃ Y : Matrix p n K, X * Y = A := by
  constructor
  · intro h
    obtain ⟨X, Y, e⟩ := factor_rank A
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le h)
    exact ⟨_, _, (extend_mul_extend f.injective X Y).trans e⟩
  · rintro ⟨X, Y, rfl⟩
    exact (X.rank_mul_le_left Y).trans X.rank_le_card_width
variable {r : ℝ}
omit [Fintype m] in
theorem LowRank.le_floor (h : LowRank r A) : A.rank ≤ ⌊r⌋₊ :=
  Nat.le_floor h
theorem LowRank.factor (h : LowRank r A) (hp : ⌊r⌋₊ ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K, X * Y = A :=
  (rank_le_iff_factor A).mp (h.le_floor.trans hp)
theorem LowRank.factor_fin (h : LowRank r A) :
    ∃ X : Matrix m (Fin ⌊r⌋₊) K, ∃ Y : Matrix (Fin ⌊r⌋₊) n K, X * Y = A :=
  h.factor (Fintype.card_fin _).ge
theorem LowRank.map (h : LowRank r A) {L : Type*} [Field L] (σ : K →+* L) :
    LowRank r (A.map σ) := by
  simpa only [LowRank, rank_map]
end rank
section minor
variable [Fintype p] [DecidableEq p]
theorem det_minor_update_col [Field K] {f : p → m} {g : p → n}
    (h : (A.submatrix f g).det ≠ 0) (j : p) (k : n) :
    (A.submatrix f (Function.update g j k)).det =
      ((A.submatrix f g)⁻¹ * A.submatrix f id) j k * (A.submatrix f g).det := by
  let M := A.submatrix f g
  let Y := M⁻¹ * A.submatrix f id
  have e : M * Y = A.submatrix f id := by
    unfold Y
    rw [← Matrix.mul_assoc, mul_nonsing_inv M (isUnit_iff_ne_zero.mpr h), Matrix.one_mul]
  refine Eq.trans ?_ (det_updateCol_sum M j (fun i => Y i k))
  congr 1
  ext x y
  rw [updateCol_apply]
  split
  next hy =>
    subst y
    rw [submatrix_apply, Function.update_self]
    simpa only [mul_apply, mul_comm, smul_eq_mul, submatrix_apply, id_eq] using
      (Matrix.ext_iff.mpr e x k).symm
  next hy =>
    rw [submatrix_apply, Function.update_of_ne hy]; rfl
variable [NormedField K]
structure MaxMinor (A : Matrix m n K) (f : p → m) (g : p → n) : Prop where
  ne_zero : (A.submatrix f g).det ≠ 0
  le (u : p → m) (v : p → n) : ‖(A.submatrix u v).det‖ ≤ ‖(A.submatrix f g).det‖
variable {f : p → m} {g : p → n}
namespace MaxMinor
theorem transpose (h : MaxMinor A f g) : MaxMinor Aᵀ g f := by
  constructor
  · rw [← transpose_submatrix, det_transpose]
    exact h.ne_zero
  · intro v u
    rw [← transpose_submatrix, ← transpose_submatrix, det_transpose, det_transpose]
    exact h.le u v
theorem inj_rows (h : MaxMinor A f g) : Function.Injective f := by
  intro i j e
  by_contra ne
  exact h.ne_zero (det_zero_of_row_eq ne (by ext; simp only [submatrix_apply, e]))
theorem inj_cols (h : MaxMinor A f g) : Function.Injective g :=
  h.transpose.inj_rows
theorem small_right (h : MaxMinor A f g) :
    MatSmall 0 ((A.submatrix f g)⁻¹ * A.submatrix f id) := by
  intro j k
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h.ne_zero)
  rw [Real.exp_zero, one_mul, ← norm_mul, ← det_minor_update_col h.ne_zero j k]
  exact h.le ..
theorem small_left (h : MaxMinor A f g) :
    MatSmall 0 (A.submatrix id g * (A.submatrix f g)⁻¹) := by
  have := h.transpose.small_right.transpose
  rwa [transpose_mul, transpose_nonsing_inv, transpose_submatrix, transpose_submatrix,
       transpose_transpose] at this
end MaxMinor
theorem exists_maxMinor [Fintype m] [Fintype n] (hp : Fintype.card p ≤ A.rank) :
    ∃ f : p ↪ m, ∃ g : p ↪ n, MaxMinor A f g := by
  obtain ⟨u, v, h⟩ := A.exists_submatrix_det_ne_zero hp
  have : Nonempty ((p → m) × (p → n)) := ⟨(u, v)⟩
  obtain ⟨⟨f, g⟩, hfg⟩ := Finite.exists_max
    (fun t : (p → m) × (p → n) => ‖(A.submatrix t.1 t.2).det‖)
  have mm : MaxMinor A f g :=
    ⟨norm_pos_iff.mp ((norm_pos_iff.mpr h).trans_le (hfg (u, v))), fun a b => hfg (a, b)⟩
  exact ⟨⟨f, mm.inj_rows⟩, ⟨g, mm.inj_cols⟩, mm⟩
end minor
section
variable [NormedField K] [Fintype m] [Fintype n] [Fintype p] {a r : ℝ}
theorem exists_interpolation [DecidableEq p] (hp : Fintype.card p = A.rank) :
    ∃ g : p ↪ n, ∃ Y : Matrix p n K,
      A.submatrix id g * Y = A ∧ MatSmall 0 Y ∧ Y.submatrix id g = 1 := by
  obtain ⟨f, g, mm⟩ := exists_maxMinor hp.le
  refine ⟨g, _, ?_, mm.small_right, ?_⟩
  · rw [← Matrix.mul_assoc, skeleton hp.ge mm.ne_zero]
  · exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr mm.ne_zero)
theorem factor_small (hs : MatSmall a A) (hp : A.rank ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y := by
  obtain ⟨g, Y, e, hY, _⟩ := exists_interpolation (A := A) (Fintype.card_fin _)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le hp)
  exact ⟨_, _, (extend_mul_extend f.injective _ _).trans e,
    (hs.submatrix _ _).extend_cols f.injective, hY.extend_rows f.injective⟩
theorem LowRank.factor_small (h : LowRank r A) (hs : MatSmall a A)
    (hp : ⌊r⌋₊ ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y :=
  MatrixApprox.factor_small hs (h.le_floor.trans hp)
theorem LowRank.factor_small_fin (h : LowRank r A) (hs : MatSmall a A) :
    ∃ X : Matrix m (Fin ⌊r⌋₊) K, ∃ Y : Matrix (Fin ⌊r⌋₊) n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y :=
  h.factor_small hs (Fintype.card_fin _).ge
end
section block
variable {ι : Type*} [DecidableEq ι]
variable {μ ν : ι → Type*} {M N : ∀ i, Matrix (μ i) (ν i) K}
variable {P Q : ι → Matrix m n K} {r : ι → ℝ} {a : ℝ}
theorem MatSmall.blockDiagonal' [NormedField K] (h : ∀ i, MatSmall a (M i)) :
    MatSmall a (blockDiagonal' M) := by
  rintro ⟨i, x⟩ ⟨j, y⟩
  by_cases e : i = j
  · subst j; rw [blockDiagonal'_apply_eq]
    exact h i x y
  · rw [blockDiagonal'_apply_ne _ _ _ e, norm_zero]
    exact (Real.exp_pos _).le
theorem MatSmall.blockDiagonal [NormedField K] (h : ∀ i, MatSmall a (P i)) :
    MatSmall a (blockDiagonal P) := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal]
  exact (MatSmall.blockDiagonal' h).submatrix _ _
variable [Fintype ι] [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)] [Fintype m] [Fintype n]
theorem rank_blockDiagonal' [Field K] (M : ∀ i, Matrix (μ i) (ν i) K) :
    (blockDiagonal' M).rank = ∑ i, (M i).rank := by
  calc
    _ = Fintype.card (Σ i, Fin (M i).rank) := ?_
    _ = _ := by simp only [Fintype.card_sigma, Fintype.card_fin]
  apply le_antisymm
  · choose X Y e using (fun i => factor_rank (M i))
    exact (rank_le_iff_factor _).mpr
      ⟨_, _, (blockDiagonal'_mul X Y).symm.trans (congrArg _ (funext e))⟩
  · choose L R e using (fun i => op_to_rank (M i))
    refine (le_rank_iff_op _).mpr ⟨blockDiagonal' L, blockDiagonal' R, ?_⟩
    rw [← blockDiagonal'_mul, ← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext e)
theorem rank_blockDiagonal [Field K] (P : ι → Matrix m n K) :
    (blockDiagonal P).rank = ∑ i, (P i).rank := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← rank_blockDiagonal' P]
  exact rank_submatrix _
    ((Equiv.prodComm m ι).trans (Equiv.sigmaEquivProd ι m).symm)
    ((Equiv.prodComm n ι).trans (Equiv.sigmaEquivProd ι n).symm)
theorem LowRank.blockDiagonal' [Field K] (h : ∀ i, LowRank (r i) (M i)) :
    LowRank (∑ i, r i) (blockDiagonal' M) := by
  rw [LowRank, rank_blockDiagonal', Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => h i)
theorem LowRank.blockDiagonal [Field K] (h : ∀ i, LowRank (r i) (P i)) :
    LowRank (∑ i, r i) (blockDiagonal P) := by
  rw [LowRank, rank_blockDiagonal, Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => h i)
theorem Near.blockDiagonal' [NormedField K] (h : ∀ i, Near (r i) a (M i) (N i)) :
    Near (∑ i, r i) a (blockDiagonal' M) (blockDiagonal' N) := by
  unfold Near at h
  choose X hX e using h
  refine ⟨_, LowRank.blockDiagonal' hX, ?_⟩
  rw [← blockDiagonal'_sub, ← blockDiagonal'_sub]
  exact MatSmall.blockDiagonal' e
theorem Near.blockDiagonal [NormedField K] (h : ∀ i, Near (r i) a (P i) (Q i)) :
    Near (∑ i, r i) a (blockDiagonal P) (blockDiagonal Q) := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← blockDiagonal'_submatrix_eq_blockDiagonal]
  exact (Near.blockDiagonal' h).submatrix _ _
end block
end OAI361461.MatrixApprox
end
end
end
section
noncomputable section
namespace OAI361461.Exponential
open Groups Matrix
open scoped Kronecker
variable {m n R S : Type} [CommRing R] [CommRing S]
namespace Lens
structure Pair (m R : Type) where
  N : Matrix m m R
  d : R
theorem _root_.OAI361461.Exponential.Lens.Pair.ext {m R : Type} {x y : OAI361461.Exponential.Lens.Pair m R} : Eq.{1} x.N y.N → Eq.{1} x.d y.d → Eq.{1} x y := by cases x; cases y; intros; simp_all
theorem _root_.OAI361461.Exponential.Lens.Pair.ext_iff {m R : Type} {x y : OAI361461.Exponential.Lens.Pair m R} : Eq.{1} x y ↔ Eq.{1} x.N y.N ∧ Eq.{1} x.d y.d := by cases x; cases y; simp
namespace Pair
def map (f : R →+* S) (P : Pair m R) : Pair m S := ⟨P.N.map f, f P.d⟩
@[simp] theorem _root_.OAI361461.Exponential.Lens.Pair.map_N : ∀ {m R S : Type} [inst : CommRing.{0} R] [inst_1 : CommRing.{0} S] (f : RingHom.{0, 0} R S) (P : OAI361461.Exponential.Lens.Pair m R), Eq.{1} (OAI361461.Exponential.Lens.Pair.map f P).N (Matrix.map.{0, 0, 0, 0} P.N ⇑f) := by intros; rfl
@[simp] theorem _root_.OAI361461.Exponential.Lens.Pair.map_d : ∀ {m R S : Type} [inst : CommRing.{0} R] [inst_1 : CommRing.{0} S] (f : RingHom.{0, 0} R S) (P : OAI361461.Exponential.Lens.Pair m R), Eq.{1} (OAI361461.Exponential.Lens.Pair.map f P).d (f P.d) := by intros; rfl
def sum (P : Pair m R) (Q : Pair n R) : Pair (m ⊕ n) R :=
  ⟨fromBlocks (Q.d • P.N) 0 0 (P.d • Q.N), P.d * Q.d⟩
@[simp] theorem _root_.OAI361461.Exponential.Lens.Pair.sum_N : ∀ {m n R : Type} [inst : CommRing.{0} R] (P : OAI361461.Exponential.Lens.Pair m R) (Q : OAI361461.Exponential.Lens.Pair n R), Eq.{1} (P.sum Q).N (Matrix.fromBlocks.{0, 0, 0, 0, 0} (HSMul.hSMul.{0, 0, 0} Q.d P.N) 0 0 (HSMul.hSMul.{0, 0, 0} P.d Q.N)) := by intros; rfl
@[simp] theorem _root_.OAI361461.Exponential.Lens.Pair.sum_d : ∀ {m n R : Type} [inst : CommRing.{0} R] (P : OAI361461.Exponential.Lens.Pair m R) (Q : OAI361461.Exponential.Lens.Pair n R), Eq.{1} (P.sum Q).d (HMul.hMul.{0, 0, 0} P.d Q.d) := by intros; rfl
def tens (P : Pair m R) (Q : Pair n R) : Pair (m × n) R :=
  ⟨P.N ⊗ₖ Q.N, P.d * Q.d⟩
@[simp] theorem _root_.OAI361461.Exponential.Lens.Pair.tens_d : ∀ {m n R : Type} [inst : CommRing.{0} R] (P : OAI361461.Exponential.Lens.Pair m R) (Q : OAI361461.Exponential.Lens.Pair n R), Eq.{1} (P.tens Q).d (HMul.hMul.{0, 0, 0} P.d Q.d) := by intros; rfl
@[simp] theorem _root_.OAI361461.Exponential.Lens.Pair.tens_N : ∀ {m n R : Type} [inst : CommRing.{0} R] (P : OAI361461.Exponential.Lens.Pair m R) (Q : OAI361461.Exponential.Lens.Pair n R), Eq.{1} (P.tens Q).N (Matrix.kroneckerMap.{0, 0, 0, 0, 0, 0, 0} (fun x1 x2 => HMul.hMul.{0, 0, 0} x1 x2) P.N Q.N) := by intros; rfl
def image [Fintype m] (P : Pair m R) (f : Matrix n m R) (s : Matrix m n R) (b : R) :
    Pair n R :=
  ⟨f * P.N * s, b * P.d⟩
@[simp] theorem _root_.OAI361461.Exponential.Lens.Pair.image_N : ∀ {m n R : Type} [inst : CommRing.{0} R] [inst_1 : Fintype.{0} m] (P : OAI361461.Exponential.Lens.Pair m R) (f : Matrix.{0, 0, 0} n m R) (s : Matrix.{0, 0, 0} m n R) (b : R), Eq.{1} (P.image f s b).N (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} f P.N) s) := by intros; rfl
@[simp] theorem _root_.OAI361461.Exponential.Lens.Pair.image_d : ∀ {m n R : Type} [inst : CommRing.{0} R] [inst_1 : Fintype.{0} m] (P : OAI361461.Exponential.Lens.Pair m R) (f : Matrix.{0, 0, 0} n m R) (s : Matrix.{0, 0, 0} m n R) (b : R), Eq.{1} (P.image f s b).d (HMul.hMul.{0, 0, 0} b P.d) := by intros; rfl
@[simp]
lemma map_sum (f : R →+* S) (P : Pair m R) (Q : Pair n R) :
    (P.sum Q).map f = (P.map f).sum (Q.map f) := by
  refine Pair.ext ?_ (_root_.map_mul f _ _)
  ext (i|i) (j|j) <;> first | exact _root_.map_mul f _ _ | exact _root_.map_zero f
@[simp]
lemma map_tens (f : R →+* S) (P : Pair m R) (Q : Pair n R) :
    (P.tens Q).map f = (P.map f).tens (Q.map f) := by
  refine Pair.ext ?_ (_root_.map_mul f _ _); ext; exact _root_.map_mul f _ _
@[simp]
lemma map_image [Fintype m] (g : R →+* S) (P : Pair m R)
    (f : Matrix n m R) (s : Matrix m n R) (b : R) :
    (P.image f s b).map g = (P.map g).image (f.map g) (s.map g) (g b) := by
  refine Pair.ext ?_ (_root_.map_mul g _ _)
  simp only [map_N, image_N, Matrix.map_mul]
variable [DecidableEq m] [DecidableEq n]
def pure : Pair m R := ⟨1, 1⟩
@[simp] theorem _root_.OAI361461.Exponential.Lens.Pair.pure_N {m R : Type} [CommRing R] [DecidableEq m] : (OAI361461.Exponential.Lens.Pair.pure (m := m) (R := R)).N = 1 := rfl
@[simp] theorem _root_.OAI361461.Exponential.Lens.Pair.pure_d {m R : Type} [CommRing R] [DecidableEq m] : (OAI361461.Exponential.Lens.Pair.pure (m := m) (R := R)).d = 1 := rfl
@[simp]
lemma map_pure (f : R →+* S) :
    (pure (m := m)).map f = pure :=
  Pair.ext (Matrix.map_one _ (_root_.map_zero f) (_root_.map_one f)) (_root_.map_one f)
@[simp]
lemma sum_pure : (pure (m := m) (R := R)).sum (pure (m := n)) = pure := by
  apply Pair.ext <;> simp [fromBlocks_one]
@[simp]
lemma tens_pure : (pure (m := m) (R := R)).tens (pure (m := n)) = pure := by
  apply Pair.ext <;> simp
variable [Fintype m] [Fintype n]
def dual (P : Pair m R) : Pair m R :=
  ⟨P.d • P.N.adjugateᵀ, P.N.det⟩
@[simp] theorem _root_.OAI361461.Exponential.Lens.Pair.dual_d : ∀ {m R : Type} [inst : CommRing.{0} R] [inst_1 : DecidableEq.{1} m] [inst_2 : Fintype.{0} m] (P : OAI361461.Exponential.Lens.Pair m R), Eq.{1} P.dual.d (Matrix.det.{0, 0} P.N) := by intros; rfl
@[simp] theorem _root_.OAI361461.Exponential.Lens.Pair.dual_N : ∀ {m R : Type} [inst : CommRing.{0} R] [inst_1 : DecidableEq.{1} m] [inst_2 : Fintype.{0} m] (P : OAI361461.Exponential.Lens.Pair m R), Eq.{1} P.dual.N (HSMul.hSMul.{0, 0, 0} P.d (Matrix.transpose.{0, 0, 0} (Matrix.adjugate.{0, 0} P.N))) := by intros; rfl
@[simp]
lemma dual_pure : (pure (m := m) (R := R)).dual = pure := by
  apply Pair.ext <;> simp
@[simp]
lemma map_dual (f : R →+* S) (P : Pair m R) : P.dual.map f = (P.map f).dual := by
  refine Pair.ext ?_ (f.map_det _)
  simp only [map_N, dual_N, map_d]
  rw [Matrix.map_smul' _ _ _ (_root_.map_mul f)]
  exact congrArg (fun x => f P.d • xᵀ) (f.map_adjugate _)
end Pair
variable [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
structure Along (g : GL m R) (c : R) (P P' : Pair m R) : Prop where
  N : P'.N = c • (g.val * P.N)
  d : P'.d = c * P.d
variable {P P' : Pair m R} {Q Q' : Pair n R}
variable {g : GL m R} {h : GL n R} {c c' : R}
lemma Along.rfl : Along 1 1 P P := ⟨by simp, by simp⟩
lemma Along.comp {P'' : Pair m R} {g' : GL m R}
    (a : Along g' c' P' P'') (b : Along g c P P') :
    Along (g' * g) (c' * c) P P'' where
  N := by rw [a.N, b.N, mul_smul_comm, Units.val_mul, mul_assoc, mul_smul]
  d := by rw [a.d, b.d, mul_assoc]
lemma Along.map (a : Along g c P P') (f : R →+* S) :
    Along (GeneralLinearGroup.map f g) (f c) (P.map f) (P'.map f) where
  N := by
    rw [Pair.map_N, a.N, Matrix.map_smul' _ _ _ (_root_.map_mul f), Matrix.map_mul]
    rfl
  d := by rw [Pair.map_d, a.d, _root_.map_mul]; rfl
lemma Along.of_map (f : R →+* S) (hf : Function.Injective f)
    (a : Along (GeneralLinearGroup.map f g) (f c) (P.map f) (P'.map f)) : Along g c P P' where
  N := by
    apply Matrix.map_injective hf
    dsimp only
    rw [Matrix.map_smul' _ _ _ (_root_.map_mul f), Matrix.map_mul]
    exact a.N
  d := hf (a.d.trans (_root_.map_mul f _ _).symm)
lemma Along.sum (a : Along g c P P') (b : Along h c' Q Q') :
    Along (glSum (g, h)) (c * c') (P.sum Q) (P'.sum Q') where
  N := by
    simp only [Pair.sum_N, a.N, b.N, a.d, b.d, glSum_val, fromBlocks_multiply, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, fromBlocks_smul, smul_zero, mul_smul_comm, smul_smul]
    rw [mul_comm (c' * _) c, ← mul_assoc, mul_right_comm c P.d]
  d := by rw [Pair.sum_d, a.d, b.d, Pair.sum_d, mul_mul_mul_comm]
lemma Along.tens (a : Along g c P P') (b : Along h c' Q Q') :
    Along (glTens (g, h)) (c * c') (P.tens Q) (P'.tens Q') where
  N := by
    rw [Pair.tens_N, Pair.tens_N, a.N, b.N, glTens_val, ← mul_kronecker_mul,
        smul_kronecker, kronecker_smul, mul_smul]
  d := by rw [Pair.tens_d, a.d, b.d, Pair.tens_d, mul_mul_mul_comm]
lemma Along.image (a : Along g c P P') {f f' : Matrix n m R} (s : Matrix m n R) (b : R)
    (hf : f' * g.val = h.val * f) :
    Along h c (P.image f s b) (P'.image f' s b) where
  N := by
    rw [Pair.image_N, Pair.image_N, a.N, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_assoc, hf, Matrix.mul_assoc h.val, Matrix.mul_assoc]
  d := by rw [Pair.image_d, Pair.image_d, a.d, mul_left_comm]
lemma Along.dual (a : Along g c P P') :
    Along (glDual g) (c • g.val).det P.dual P'.dual where
  N := by
    have : c • (c • g.val).adjugate = (c • g.val).det • (g⁻¹).val := by
      apply g.isUnit.mul_left_cancel
      rw [Matrix.mul_smul, ← Matrix.smul_mul, mul_adjugate, Matrix.mul_smul, Units.mul_inv]
    rw [Pair.dual_N, Pair.dual_N, a.d, a.N, ← Matrix.smul_mul,
      adjugate_mul_distrib, transpose_mul, mul_comm c P.d, mul_smul, ← Matrix.smul_mul,
      ← transpose_smul, this, transpose_smul, Matrix.smul_mul, smul_comm, Matrix.mul_smul]
    rfl
  d := by rw [Pair.dual_d, Pair.dual_d, a.N, ← Matrix.smul_mul, det_mul]
structure Focused (P : Pair m R) : Prop where
  N : P.N = P.d • (1 : Matrix m m R)
  d : P.d ≠ 0
omit [Fintype m] in
lemma Focused.map (a : Focused P) (f : R →+* S) (hf : f P.d ≠ 0) : Focused (P.map f) where
  N := by
    rw [Pair.map_N, a.N, Matrix.map_smul' _ _ _ (_root_.map_mul f),
        Matrix.map_one _ (_root_.map_zero f) (_root_.map_one f)]
    rfl
  d := hf
lemma focused_iff : Focused P ↔ ∃ c : R, c ≠ 0 ∧ Along 1 c .pure P := by
  constructor
  · exact fun a => ⟨_, a.d, by simpa using a.N, by simp⟩
  rintro ⟨c, hc, a⟩
  have : P.d = c := by simpa using a.d
  subst c
  exact ⟨by simpa using a.N, hc⟩
variable [NoZeroDivisors R]
lemma Focused.sum (a : Focused P) (b : Focused Q) : Focused (P.sum Q) := by
  rw [focused_iff] at *
  obtain ⟨c, hc, a⟩ := a
  obtain ⟨c', hc', b⟩ := b
  have h : glSum ((1 : GL m R), (1 : GL n R)) = 1 := _root_.map_one glSum
  exact ⟨_, mul_ne_zero hc hc', by simpa only [h, Pair.sum_pure] using a.sum b⟩
lemma Focused.tens (a : Focused P) (b : Focused Q) : Focused (P.tens Q) := by
  rw [focused_iff] at *
  obtain ⟨c, hc, a⟩ := a
  obtain ⟨c', hc', b⟩ := b
  have h : glTens ((1 : GL m R), (1 : GL n R)) = 1 := _root_.map_one glTens
  exact ⟨_, mul_ne_zero hc hc', by simpa only [h, Pair.tens_pure] using a.tens b⟩
omit [Fintype n] in
lemma Focused.image (a : Focused P) {f : Matrix n m R} {s : Matrix m n R} {b : R}
    (hb : b ≠ 0) (hf : f * s = b • (1 : Matrix n n R)) :
    Focused (P.image f s b) where
  N := by
    rw [Pair.image_N, Pair.image_d, a.N, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hf, smul_smul, mul_comm]
  d := mul_ne_zero hb a.d
variable [Nontrivial R]
lemma det_smul_ne_zero (g : GL m R) (hc : c ≠ 0) : (c • g.val).det ≠ 0 := by
  rw [det_smul]
  exact mul_ne_zero (pow_ne_zero _ hc) ((isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
lemma Focused.dual (a : Focused P) : Focused P.dual := by
  rw [focused_iff] at *
  obtain ⟨c, hc, a⟩ := a
  exact ⟨_, det_smul_ne_zero (1 : GL m R) hc, by simpa using a.dual⟩
end Lens
namespace Lens
open MvPolynomial
variable {u v : Type} {K : IntermediateField ℚ ℂ} {I : Type*}
def beval (x : u → R) : MvPolynomial u ℤ →+* R := eval₂Hom (Int.castRingHom _) x
def reval (K : IntermediateField ℚ ℂ) (x : u → ℂ) :
    MvPolynomial u K →+* ℂ := eval₂Hom (algebraMap K ℂ) x
lemma Pair.map_beval (P : Pair m (MvPolynomial u ℤ)) (f : R →+* S) (x : u → R) :
    (P.map (beval x)).map f = P.map (beval (f ∘ x)) := by
  change P.map (f.comp (beval x)) = _
  congr 1
  ext <;> simp [beval]
variable [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable [DecidableEq u] [Fintype u] [DecidableEq v] [Fintype v]
structure LensAt (Y : RSys K I u) (A : RSys K I m) (a : u → ℤ) where
  B : Pair m (MvPolynomial u ℤ)
  R : Pair m (MvPolynomial u K)
  focus : Focused (B.map (beval a))
  alongP : ∃ c : ℂ, c ≠ 0 ∧ ∀ x, Along A.P c (B.map (beval x))
    (R.map (reval K (Y.P.val *ᵥ x)))
  alongT (i : I) : ∃ c : ℂ, c ≠ 0 ∧ ∀ x, Along (A.T i) c (B.map (beval x))
    (B.map (beval ((Y.T i).val *ᵥ x)))
variable {Y : RSys K I u} {A : RSys K I m} {A' : RSys K I n} {a : u → ℤ}
namespace LensAt
def unit (Y : RSys K I u) (a : u → ℤ) : LensAt Y (RSys.unit K I) a where
  B := .pure
  R := .pure
  focus := by rw [Pair.map_pure, focused_iff]; exact ⟨_, one_ne_zero, .rfl⟩
  alongP := ⟨_, one_ne_zero, fun _ => by simp only [Pair.map_pure]; exact .rfl⟩
  alongT _ := ⟨_, one_ne_zero, fun _ => by simp only [Pair.map_pure]; exact .rfl⟩
def sum (L : LensAt Y A a) (L' : LensAt Y A' a) : LensAt Y (A.sum A') a where
  B := L.B.sum L'.B
  R := L.R.sum L'.R
  focus := by rw [Pair.map_sum]; exact L.focus.sum L'.focus
  alongP := by
    obtain ⟨c, hc, h⟩ := L.alongP
    obtain ⟨c', hc', h'⟩ := L'.alongP
    simp only [Pair.map_sum]
    exact ⟨_, mul_ne_zero hc hc', fun x => (h x).sum (h' x)⟩
  alongT i := by
    obtain ⟨c, hc, h⟩ := L.alongT i
    obtain ⟨c', hc', h'⟩ := L'.alongT i
    simp only [Pair.map_sum]
    exact ⟨_, mul_ne_zero hc hc', fun x => (h x).sum (h' x)⟩
def tens (L : LensAt Y A a) (L' : LensAt Y A' a) : LensAt Y (A.tens A') a where
  B := L.B.tens L'.B
  R := L.R.tens L'.R
  focus := by rw [Pair.map_tens]; exact L.focus.tens L'.focus
  alongP := by
    obtain ⟨c, hc, h⟩ := L.alongP
    obtain ⟨c', hc', h'⟩ := L'.alongP
    simp only [Pair.map_tens]
    exact ⟨_, mul_ne_zero hc hc', fun x => (h x).tens (h' x)⟩
  alongT i := by
    obtain ⟨c, hc, h⟩ := L.alongT i
    obtain ⟨c', hc', h'⟩ := L'.alongT i
    simp only [Pair.map_tens]
    exact ⟨_, mul_ne_zero hc hc', fun x => (h x).tens (h' x)⟩
def dual (L : LensAt Y A a) : LensAt Y A.dual a where
  B := L.B.dual
  R := L.R.dual
  focus := by rw [Pair.map_dual]; exact L.focus.dual
  alongP := by
    obtain ⟨c, hc, h⟩ := L.alongP
    simp only [Pair.map_dual]
    exact ⟨_, det_smul_ne_zero A.P hc, fun x => (h x).dual⟩
  alongT i := by
    obtain ⟨c, hc, h⟩ := L.alongT i
    simp only [Pair.map_dual]
    exact ⟨_, det_smul_ne_zero (A.T i) hc, fun x => (h x).dual⟩
omit [DecidableEq m] [Fintype m] [DecidableEq u] [Fintype u] [DecidableEq v] [Fintype v] in
private lemma map_rename {T S : Type} [CommRing T] [CommRing S]
    (P : Pair m (MvPolynomial u T)) (f : u → v) (g : T →+* S) (x : v → S) :
    (P.map (rename f).toRingHom).map (eval₂Hom g x) =
      P.map (eval₂Hom g (x ∘ f)) := by
  change P.map ((eval₂Hom g x).comp (rename f).toRingHom) = _
  congr 1
  ext <;> simp
def enlarge (L : LensAt Y A a) (Z : RSys K I v) (b : v → ℤ) (f : u → v)
    (ha : b ∘ f = a)
    (hP : ∀ x, (Z.P.val *ᵥ x) ∘ f = Y.P.val *ᵥ (x ∘ f))
    (hT : ∀ i x, ((Z.T i).val *ᵥ x) ∘ f = (Y.T i).val *ᵥ (x ∘ f)) :
    LensAt Z A b where
  B := L.B.map (rename f).toRingHom
  R := L.R.map (rename f).toRingHom
  focus := by rw [beval, map_rename, ha]; exact L.focus
  alongP := by
    obtain ⟨c, hc, h⟩ := L.alongP
    simp only [beval, reval, map_rename, hP]
    exact ⟨_, hc, fun x => h (x ∘ f)⟩
  alongT i := by
    obtain ⟨c, hc, h⟩ := L.alongT i
    simp only [beval, map_rename, hT]
    exact ⟨_, hc, fun x => h (x ∘ f)⟩
private lemma glSum_mulVec (g : GL u ℂ) (h : GL v ℂ) (x : u ⊕ v → ℂ) :
    (glSum (g, h)).val *ᵥ x =
      Sum.elim (g.val *ᵥ (x ∘ Sum.inl)) (h.val *ᵥ (x ∘ Sum.inr)) := by
  rw [glSum_val, ← fromBlocks_mulVec_sumElim_diag]
  congr 1
  funext i
  cases i <;> rfl
def inl (L : LensAt Y A a) (Z : RSys K I v) (b : v → ℤ) :
    LensAt (Y.sum Z) A (Sum.elim a b) :=
  enlarge L _ _ Sum.inl rfl (fun _ => by rw [RSys.sum_P, glSum_mulVec]; rfl)
    (fun _ _ => by rw [RSys.sum_T, glSum_mulVec]; rfl)
def inr (L : LensAt Y A a) (Z : RSys K I v) (b : v → ℤ) :
    LensAt (Z.sum Y) A (Sum.elim b a) :=
  enlarge L _ _ Sum.inr rfl (fun _ => by rw [RSys.sum_P, glSum_mulVec]; rfl)
    (fun _ _ => by rw [RSys.sum_T, glSum_mulVec]; rfl)
end LensAt
end Lens
end OAI361461.Exponential
end
end
section
section
noncomputable section
open scoped NNReal
namespace MvPolynomial
variable {σ R : Type*}
def radiusWeight (r : σ → ℝ≥0) (d : σ →₀ ℕ) : ℝ := d.prod fun i n => (r i : ℝ) ^ n
section Radius
variable (r : σ → ℝ≥0)
lemma radiusWeight_nonneg (d : σ →₀ ℕ) : 0 ≤ radiusWeight r d := by
  unfold radiusWeight Finsupp.prod
  positivity
@[simp]
lemma radiusWeight_one (d : σ →₀ ℕ) : radiusWeight 1 d = 1 := by
  simp [radiusWeight]
@[simp]
lemma radiusWeight_zero : radiusWeight r 0 = 1 := by simp [radiusWeight]
lemma radiusWeight_add (d e : σ →₀ ℕ) :
    radiusWeight r (d + e) = radiusWeight r d * radiusWeight r e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)
@[simp]
lemma radiusWeight_single (i : σ) (n : ℕ) :
    radiusWeight r (Finsupp.single i n) = (r i : ℝ) ^ n :=
  Finsupp.prod_single_index (pow_zero _)
lemma radiusWeight_const (c : ℝ≥0) (d : σ →₀ ℕ) :
    radiusWeight (fun _ => c) d = (c : ℝ) ^ d.degree :=
  Finset.prod_pow_eq_pow_sum ..
end Radius
lemma map_sum_le_sum {A B F ι : Type*} [AddCommMonoid A] [AddCommMonoid B] [PartialOrder B]
    [IsOrderedAddMonoid B] [FunLike F A B] [ZeroHomClass F A B] [SubadditiveHomClass F A B]
    (v : F) (s : Finset ι) (f : ι → A) :
    v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v (f i) :=
  s.le_sum_of_subadditive v (map_zero v).le (map_add_le_add v) f
section Weighted
variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0)
namespace L1Aux
def addNorm : AddGroupSeminorm (MvPolynomial σ R) where
  toFun p := ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d
  map_zero' := by simp
  neg' p := by simp [map_neg_eq_map]
  add_le' p q := by
    classical
    let s := p.support ∪ q.support
    have extSum (f : MvPolynomial σ R) (h : f.support ⊆ s) :
        ∑ d ∈ f.support, v (coeff d f) * radiusWeight r d =
        ∑ d ∈ s, v (coeff d f) * radiusWeight r d := by
      refine Finset.sum_subset h fun d _ hd => ?_
      simp [not_not.mp (mt mem_support_iff.mpr hd)]
    rw [extSum _ support_add, extSum p Finset.subset_union_left,
      extSum q Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [coeff_add_apply, ← add_mul]
    exact mul_le_mul_of_nonneg_right (map_add_le_add v _ _) (radiusWeight_nonneg ..)
lemma monomial_eq (d : σ →₀ ℕ) (a : R) :
    addNorm v r (monomial d a) = v a * radiusWeight r d := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  change ∑ e ∈ _, _ = _
  simp [support_monomial, ha]
lemma mul_le (p q : MvPolynomial σ R) :
    addNorm v r (p * q) ≤ addNorm v r p * addNorm v r q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
  change _ ≤ (∑ d ∈ p.support, v (coeff d p) * radiusWeight r d) *
    (∑ e ∈ q.support, v (coeff e q) * radiusWeight r e)
  rw [Finset.sum_mul]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [MvPolynomial.monomial_mul, monomial_eq, mul_mul_mul_comm (v _), ← radiusWeight_add]
  exact mul_le_mul_of_nonneg_right (map_mul_le_mul v _ _) (radiusWeight_nonneg ..)
end L1Aux
def l1 : RingSeminorm (MvPolynomial σ R) where
  __ := L1Aux.addNorm v r
  mul_le' := L1Aux.mul_le v r
lemma l1_apply (p : MvPolynomial σ R) :
    l1 v r p = ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d := rfl
lemma l1_apply_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) :
    l1 v r p = ∑ d ∈ s, v (coeff d p) * radiusWeight r d := by
  rw [l1_apply]
  refine Finset.sum_subset h fun d _ hd => ?_
  simp [not_not.mp (mt mem_support_iff.mpr hd)]
lemma l1_apply_one (p : MvPolynomial σ R) : l1 v 1 p = ∑ d ∈ p.support, v (coeff d p) := by
  simp [l1_apply]
lemma coeff_weight_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) * radiusWeight r d ≤ l1 v r p := by
  by_cases h : coeff d p = 0
  · simp [h]
  rw [l1_apply]
  exact Finset.single_le_sum
    (fun e _ => mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg r e)) (mem_support_iff.mpr h)
lemma coeff_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) ≤ l1 v 1 p := by
  simpa using coeff_weight_le_l1 v 1 d p
@[simp]
lemma l1_monomial (d : σ →₀ ℕ) (a : R) :
    l1 v r (monomial d a) = v a * radiusWeight r d :=
  L1Aux.monomial_eq ..
@[simp]
lemma l1_C (a : R) : l1 v r (C a) = v a := by
  change l1 v r (monomial 0 a) = _
  simp only [l1_monomial, radiusWeight_zero, mul_one]
@[simp]
lemma l1_one : l1 v r 1 = v 1 := l1_C ..
@[simp]
lemma l1_X (i : σ) : l1 v r (X i) = v 1 * r i := by
  change l1 v r (monomial (Finsupp.single i 1) 1) = _
  rw [l1_monomial, radiusWeight_single, pow_one]
end Weighted
end MvPolynomial
namespace OAI361461.MvPolynomialNorm
open MvPolynomial
variable {σ R : Type*}
scoped instance [SeminormedCommRing R] : SeminormedCommRing (MvPolynomial σ R) where
  __ := (l1 (SeminormedRing.toRingSeminorm R) 1).toSeminormedRing
  __ := (inferInstance : CommRing (MvPolynomial σ R))
end OAI361461.MvPolynomialNorm
open scoped OAI361461.MvPolynomialNorm
namespace MvPolynomial
variable {σ R : Type*} [SeminormedCommRing R]
lemma norm_eq_l1 (p : MvPolynomial σ R) :
    ‖p‖ = l1 (SeminormedRing.toRingSeminorm R) 1 p := rfl
lemma norm_eq_sum (p : MvPolynomial σ R) : ‖p‖ = ∑ d ∈ p.support, ‖coeff d p‖ :=
  l1_apply_one (SeminormedRing.toRingSeminorm R) p
lemma norm_eq_sum_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : ‖p‖ = ∑ d ∈ s, ‖coeff d p‖ := by
  rw [norm_eq_l1, l1_apply_of_support_subset _ _ h]
  simp
lemma norm_coeff_le (d : σ →₀ ℕ) (p : MvPolynomial σ R) : ‖coeff d p‖ ≤ ‖p‖ :=
  coeff_le_l1 (SeminormedRing.toRingSeminorm R) d p
@[simp]
lemma norm_monomial (d : σ →₀ ℕ) (a : R) : ‖monomial d a‖ = ‖a‖ := by
  simp only [norm_eq_l1, l1_monomial, radiusWeight_one, mul_one,
    SeminormedRing.toRingSeminorm_apply]
@[simp]
lemma norm_C (a : R) : ‖(C a : MvPolynomial σ R)‖ = ‖a‖ :=
  norm_monomial 0 a
@[simp]
lemma norm_X [NormOneClass R] (i : σ) : ‖(X i : MvPolynomial σ R)‖ = 1 :=
  (norm_monomial (Finsupp.single i 1) (1 : R)).trans norm_one
end MvPolynomial
namespace OAI361461.MvPolynomialNorm
open MvPolynomial
variable {σ R : Type*}
scoped instance [NormedCommRing R] : NormedCommRing (MvPolynomial σ R) where
  __ := (inferInstance : SeminormedCommRing (MvPolynomial σ R))
  eq_of_dist_eq_zero {p q} h := by
    rw [dist_eq_norm] at h
    apply sub_eq_zero.mp
    ext d
    rw [coeff_zero]
    exact norm_eq_zero.mp ((norm_coeff_le d (p - q)).trans_eq h |>.antisymm (norm_nonneg _))
variable [SeminormedCommRing R]
scoped instance [NormOneClass R] : NormOneClass (MvPolynomial σ R) where
  norm_one := (norm_C (σ := σ) (1 : R)).trans norm_one
scoped instance {S : Type*} [SeminormedRing S] [Module S R] [IsBoundedSMul S R] :
    IsBoundedSMul S (MvPolynomial σ R) := .of_norm_smul_le fun c p => by
  rw [norm_eq_sum_of_support_subset support_smul, MvPolynomial.norm_eq_sum p, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [coeff_smul_apply]
  exact norm_smul_le ..
scoped instance {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R] :
    NormedAlgebra 𝕜 (MvPolynomial σ R) where
  norm_smul_le := norm_smul_le
end OAI361461.MvPolynomialNorm
namespace MvPolynomial
variable {σ τ R S : Type*}
section Weighted
variable [CommRing R] [CommRing S]
  {F G : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  [FunLike G S ℝ] [RingSeminormClass G S ℝ]
  {v : F} {w : G}
lemma eval₂Hom_le_l1 {φ : R →+* S} {x : σ → S} {r : σ → ℝ≥0}
    (hφ : ∀ a, w (φ a) ≤ v a) (hx : ∀ i, w (x i) ≤ r i)
    (p : MvPolynomial σ R) : w (eval₂Hom φ x p) ≤ l1 v r p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  suffices ∀ (d : σ →₀ ℕ) a, w (eval₂Hom φ x (monomial d a)) ≤ v a * radiusWeight r d from
    this d _
  intro e a
  induction e using Finsupp.induction₂ with
  | zero =>
    change w (eval₂Hom φ x (C a)) ≤ _
    rw [eval₂Hom_C, radiusWeight_zero, mul_one]
    exact hφ a
  | add_single i n e _ hn ih =>
    rw [monomial_add_single, map_mul, map_pow, eval₂Hom_X', radiusWeight_add,
      radiusWeight_single, ← mul_assoc]
    refine (map_mul_le_mul ..).trans (mul_le_mul ih ?_ (apply_nonneg w _) ?_)
    · exact (map_pow_le_pow w _ hn).trans (pow_le_pow_left₀ (apply_nonneg w _) (hx i) n)
    · exact mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..)
lemma eval_le_l1 {x : σ → R} {r : σ → ℝ≥0}
    (hx : ∀ i, v (x i) ≤ r i) (p : MvPolynomial σ R) :
    v (eval x p) ≤ l1 v r p :=
  eval₂Hom_le_l1 (φ := RingHom.id R) (fun _ => le_rfl) hx p
lemma l1_bind₁_le {x : σ → MvPolynomial τ R} {r : σ → ℝ≥0} {r' : τ → ℝ≥0}
    (hx : ∀ i, l1 v r' (x i) ≤ r i) (p : MvPolynomial σ R) :
    l1 v r' (bind₁ x p) ≤ l1 v r p :=
  eval₂Hom_le_l1 (φ := C) (fun _ => (l1_C ..).le) hx p
lemma l1_le_of_radiusWeight_le (v : F) {r : σ → ℝ≥0} {A : ℝ} {p : MvPolynomial σ R}
    (h : ∀ d ∈ p.support, radiusWeight r d ≤ A) :
    l1 v r p ≤ l1 v 1 p * A := by
  rw [l1_apply, l1_apply_one, Finset.sum_mul]
  exact Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (h d hd) (apply_nonneg v _)
lemma l1_const_le (v : F) {r : ℝ≥0} (hr : 1 ≤ r) (p : MvPolynomial σ R) :
    l1 v (fun _ => r) p ≤ l1 v 1 p * (r : ℝ) ^ p.totalDegree := by
  refine l1_le_of_radiusWeight_le v fun d hd => ?_
  rw [radiusWeight_const]
  exact pow_le_pow_right₀ (by exact_mod_cast hr) (le_totalDegree hd)
lemma l1_le_of_coeff_le (r : σ → ℝ≥0) {p : MvPolynomial σ R} {q : MvPolynomial σ S}
    (h : ∀ d, v (coeff d p) ≤ w (coeff d q)) :
    l1 v r p ≤ l1 w r q := by
  classical
  rw [l1_apply_of_support_subset _ _ (s := p.support ∪ q.support) Finset.subset_union_left,
      l1_apply_of_support_subset _ _ Finset.subset_union_right]
  exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (h d) (radiusWeight_nonneg ..)
lemma l1_map_le (r : σ → ℝ≥0) {φ : R →+* S} (h : ∀ a, w (φ a) ≤ v a)
    (p : MvPolynomial σ R) : l1 w r (map φ p) ≤ l1 v r p :=
  l1_le_of_coeff_le r fun d => by rw [coeff_map_apply]; exact h _
lemma l1_map (r : σ → ℝ≥0) {φ : R →+* S} (h : ∀ a, w (φ a) = v a)
    (p : MvPolynomial σ R) : l1 w r (map φ p) = l1 v r p := by
  rw [l1_apply_of_support_subset _ _ (support_map_subset ..), l1_apply]
  simp_rw [coeff_map_apply, h]
lemma radiusWeight_mapDomain (r : τ → ℝ≥0) (f : σ → τ) (d : σ →₀ ℕ) :
    radiusWeight r (d.mapDomain f) = radiusWeight (r ∘ f) d :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ => pow_add _)
lemma l1_rename_le (v : F) (r : τ → ℝ≥0) (f : σ → τ) (p : MvPolynomial σ R) :
    l1 v r (rename f p) ≤ l1 v (r ∘ f) p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply v (r ∘ f)]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [rename_monomial, l1_monomial, radiusWeight_mapDomain]
lemma l1_rename (v : F) (r : τ → ℝ≥0) {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ R) : l1 v r (rename f p) = l1 v (r ∘ f) p := by
  classical
  refine (l1_rename_le ..).antisymm ?_
  have hs : p.support.image (Finsupp.mapDomain f) ⊆ (rename f p).support := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    rwa [mem_support_iff, coeff_rename_mapDomain f hf, ← mem_support_iff]
  rw [l1_apply, l1_apply]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
    mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..))
  rw [Finset.sum_image (Finsupp.mapDomain_injective hf).injOn]
  simp_rw [coeff_rename_mapDomain f hf, radiusWeight_mapDomain]
  exact le_rfl
end Weighted
variable [SeminormedCommRing R] [SeminormedCommRing S]
lemma norm_le_of_coeff_le {p : MvPolynomial σ R} {q : MvPolynomial σ S}
    (h : ∀ d, ‖coeff d p‖ ≤ ‖coeff d q‖) : ‖p‖ ≤ ‖q‖ := by
  rw [norm_eq_l1, norm_eq_l1]
  exact l1_le_of_coeff_le _ h
lemma norm_map_le {φ : R →+* S} (h : ∀ a, ‖φ a‖ ≤ ‖a‖) (p : MvPolynomial σ R) :
    ‖map φ p‖ ≤ ‖p‖ :=
  norm_le_of_coeff_le fun d => by rw [coeff_map_apply]; exact h _
lemma norm_map {φ : R →+* S} (h : ∀ a, ‖φ a‖ = ‖a‖) (p : MvPolynomial σ R) :
    ‖map φ p‖ = ‖p‖ := by
  rw [norm_eq_l1, norm_eq_l1]
  exact l1_map _ h p
lemma norm_rename_le (f : σ → τ) (p : MvPolynomial σ R) : ‖rename f p‖ ≤ ‖p‖ :=
  l1_rename_le (SeminormedRing.toRingSeminorm R) 1 f p
lemma norm_rename {f : σ → τ} (hf : Function.Injective f) (p : MvPolynomial σ R) :
    ‖rename f p‖ = ‖p‖ :=
  l1_rename (SeminormedRing.toRingSeminorm R) 1 hf p
variable {B : ℝ}
lemma norm_eval₂Hom_le {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ :=
  eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R) (w := SeminormedRing.toRingSeminorm S)
    (r := 1) hφ hx p
lemma norm_eval₂Hom_le_pow {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ * B ^ p.totalDegree := by
  let b : ℝ≥0 := ⟨B, zero_le_one.trans hB⟩
  apply (eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R)
    (w := SeminormedRing.toRingSeminorm S) (r := fun _ => b) hφ hx p).trans
  exact l1_const_le _ (r := b) hB p
lemma norm_eval_le {x : σ → R} (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖eval x p‖ ≤ ‖p‖ :=
  norm_eval₂Hom_le (φ := RingHom.id R) (fun _ => le_rfl) hx p
lemma norm_eval_le_pow {x : σ → R} (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) : ‖eval x p‖ ≤ ‖p‖ * B ^ p.totalDegree :=
  norm_eval₂Hom_le_pow (φ := RingHom.id R) (fun _ => le_rfl) hB hx p
lemma norm_bind₁_le {x : σ → MvPolynomial τ R}
    (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖bind₁ x p‖ ≤ ‖p‖ :=
  norm_eval₂Hom_le (φ := C) (fun _ => (norm_C _).le) hx p
lemma norm_bind₁_le_pow {x : σ → MvPolynomial τ R}
    (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B) (p : MvPolynomial σ R) :
    ‖bind₁ x p‖ ≤ ‖p‖ * B ^ p.totalDegree :=
  norm_eval₂Hom_le_pow (φ := C) (fun _ => (norm_C _).le) hB hx p
end MvPolynomial
end
end
end
section
section
noncomputable section
namespace OAI361461.PolyAction
open MvPolynomial
open scoped MvPolynomialNorm
variable {σ τ υ I J : Type*} {R : Type*} {d : ℕ} {B : ℝ}
section Graded
variable [CommSemiring R]
lemma coeff_monoEval_graded (P : (τ →₀ ℕ) → R → Prop)
    (zero : ∀ m, P m 0) (one : P 0 1)
    (add : ∀ {m a b}, P m a → P m b → P m (a + b))
    (mul : ∀ {m n a b}, P m a → P n b → P (m + n) (a * b))
    {f : τ → MvPolynomial σ R}
    (hf : ∀ i n, P (Finsupp.single i 1) (coeff n (f i)))
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) : P m (coeff n (monoEval m f)) := by
  classical
  induction m using Finsupp.induction_single_one generalizing n with
  | zero =>
    rw [monoEval_zero, coeff_one_apply]
    split
    · exact one
    · exact zero _
  | step m i ih =>
    rw [monoEval_add, monoEval_single, pow_one, coeff_mul_apply]
    exact Finset.sum_induction _ _ (fun _ _ => add) (zero _) (fun _ _ => mul (ih _) (hf _ _))
lemma coeff_affine_prop [Fintype σ] (P : R → Prop) (zero : P 0)
    {M : Matrix τ σ R} {b : τ → R} {i : τ}
    (hM : ∀ j, P (M i j)) (hb : P (b i)) (n : σ →₀ ℕ) :
    P (coeff n (affine M b i)) := by
  by_cases h : coeff n (affine M b i) = 0
  · rwa [h]
  rcases (mem_support_affine ..).mp (mem_support_iff.mpr h) with ⟨j, rfl, -⟩|⟨rfl, -⟩
  · simpa using hM j
  · simpa using hb
lemma totalDegree_coeff_monoEval_le {f : τ → MvPolynomial σ (MvPolynomial υ R)}
    (hf : ∀ i n, (coeff n (f i)).totalDegree ≤ d)
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) :
    (coeff n (monoEval m f)).totalDegree ≤ m.degree * d :=
  coeff_monoEval_graded (fun m a => totalDegree a ≤ m.degree * d)
    (by simp) (by simp)
    (fun ha hb => (totalDegree_add ..).trans (max_le ha hb))
    (fun ha hb => by rw [map_add, add_mul]; exact (totalDegree_mul ..).trans (add_le_add ha hb))
    (fun i n => by simpa using hf i n) m n
lemma totalDegree_subMat_le (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ)
    {f : τ → MvPolynomial σ (MvPolynomial υ R)}
    (hf : ∀ i n, (coeff n (f i)).totalDegree ≤ d) (i j) :
    (subMat out inp f i j).totalDegree ≤ (out i).degree * d :=
  totalDegree_coeff_monoEval_le hf _ _
lemma totalDegree_affMat_le [Fintype σ] {k : ℕ}
    {M : Matrix τ σ (MvPolynomial υ R)} {b : τ → MvPolynomial υ R}
    (hM : ∀ i j, (M i j).totalDegree ≤ k)
    (hb : ∀ i, (b i).totalDegree ≤ k)
    (m : Mon τ d) (n : Mon σ d) :
    (affMat d M b m n).totalDegree ≤ d * k :=
  (totalDegree_subMat_le Mon.val Mon.val (f := affine M b)
    (fun i => coeff_affine_prop (fun a => totalDegree a ≤ k) (by simp) (hM i) (hb i)) m n).trans
    (Nat.mul_le_mul_right k m.le)
end Graded
section Seminorm
variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ] {v : F}
lemma seminorm_coeff_monoEval_nonarch_le (h : IsNonarchimedean v) (h1 : v 1 ≤ 1)
    (hB : 0 ≤ B) {f : τ → MvPolynomial σ R}
    (hf : ∀ i n, v (coeff n (f i)) ≤ B)
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) :
    v (coeff n (monoEval m f)) ≤ B ^ m.degree :=
  coeff_monoEval_graded (fun m a => v a ≤ B ^ m.degree)
    (fun _ => by rw [map_zero]; exact pow_nonneg hB _)
    (by simpa)
    (fun ha hb => (h ..).trans (max_le ha hb))
    (fun ha hb => by
      rw [map_add, pow_add]
      exact (map_mul_le_mul ..).trans (mul_le_mul ha hb (apply_nonneg ..) (pow_nonneg hB _)))
    (fun i n => by simpa using hf i n) m n
lemma seminorm_affMat_nonarch_le [Fintype σ] (h : IsNonarchimedean v) (h1 : v 1 ≤ 1)
    (hB : 1 ≤ B) {M : Matrix τ σ R} {b : τ → R}
    (hM : ∀ i j, v (M i j) ≤ B) (hb : ∀ i, v (b i) ≤ B)
    (m : Mon τ d) (n : Mon σ d) :
    v (affMat d M b m n) ≤ B ^ d :=
  (seminorm_coeff_monoEval_nonarch_le h h1 (zero_le_one.trans hB)
    (fun i => coeff_affine_prop (v · ≤ B) (by rw [map_zero]; positivity) (hM i) (hb i))
    m.val n.val).trans (pow_le_pow_right₀ hB m.le)
open scoped NNReal
lemma l1_eq_sum_on (v : F) (r : σ → ℝ≥0) [Fintype I]
    (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    l1 v r p = ∑ i, v (coeff (idx i) p) * radiusWeight r (idx i) := by
  let e : I ↪ (σ →₀ ℕ) := ⟨idx, hi⟩
  have h : p.support ⊆ Finset.univ.map e := by
    intro m hm
    obtain ⟨i, rfl⟩ := hp m hm
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rw [l1_apply_of_support_subset v r h, Finset.sum_map]
  rfl
lemma sum_le_l1 (v : F) (r : σ → ℝ≥0) [Fintype I]
    {idx : I → σ →₀ ℕ} (hi : Function.Injective idx) (p : MvPolynomial σ R) :
    ∑ i, v (coeff (idx i) p) * radiusWeight r (idx i) ≤ l1 v r p := by
  classical
  let s := Finset.univ.image idx
  rw [l1_apply_of_support_subset v r (show p.support ⊆ s ∪ p.support from Finset.subset_union_right)]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun _ _ _ => mul_nonneg (apply_nonneg ..) (radiusWeight_nonneg ..)))
  rw [Finset.sum_image hi.injOn]
lemma l1_affine (v : F) (r : σ → ℝ≥0) [Fintype σ]
    (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    l1 v r (affine M b i) = (∑ j, v (M i j) * r j) + v (b i) := by
  let idx (x : Option σ) : σ →₀ ℕ := x.elim 0 (Finsupp.single · 1)
  have hi : Function.Injective idx := by
    rintro (_|x) (_|y) h
    · rfl
    · simpa [idx] using h.symm
    · simp [idx] at h
    · exact congrArg some ((Finsupp.single_left_injective (one_ne_zero (α := ℕ))) h)
  rw [l1_eq_sum_on v r idx hi, Fintype.sum_option, add_comm]
  · simp [idx]
  · intro m hm
    rcases (mem_support_affine ..).mp hm with ⟨j, rfl, -⟩|⟨rfl, -⟩
    · exact ⟨some j, rfl⟩
    · exact ⟨none, rfl⟩
lemma seminorm_monoEval_le (h1 : v 1 ≤ 1)
    {a : σ → R} {r : σ → ℝ≥0} (ha : ∀ i, v (a i) ≤ r i)
    (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ radiusWeight r m := by
  induction m using Finsupp.induction_single_one with
  | zero => simpa
  | step m i ih =>
    rw [monoEval_add, monoEval_single, radiusWeight_add, radiusWeight_single, pow_one, pow_one]
    exact (map_mul_le_mul ..).trans (mul_le_mul ih (ha i) (apply_nonneg ..) (radiusWeight_nonneg ..))
lemma seminorm_monoEval_le_pow (h1 : v 1 ≤ 1) (hB : 0 ≤ B)
    {a : σ → R} (ha : ∀ i, v (a i) ≤ B) (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ B ^ m.degree := by
  exact (seminorm_monoEval_le (r := fun _ => ⟨B, hB⟩) h1 ha m).trans_eq
    (radiusWeight_const ⟨B, hB⟩ m)
lemma sum_seminorm_subMat_le [Fintype J] (h1 : v 1 ≤ 1)
    {f : τ → MvPolynomial σ R}
    {r : σ → ℝ≥0} {s : τ → ℝ≥0} (hf : ∀ i, l1 v r (f i) ≤ s i)
    (out : I → τ →₀ ℕ) {inp : J → σ →₀ ℕ} (hi : Function.Injective inp) (i : I) :
    ∑ j, v (subMat out inp f i j) * radiusWeight r (inp j) ≤ radiusWeight s (out i) :=
  (sum_le_l1 v r hi (monoEval (out i) f)).trans
    (seminorm_monoEval_le (by simpa) hf (out i))
lemma sum_seminorm_affMat_le [Fintype σ] (h1 : v 1 ≤ 1)
    {r : σ → ℝ≥0} {s : τ → ℝ≥0} {M : Matrix τ σ R} {b : τ → R}
    (h : ∀ i, (∑ j, v (M i j) * r j) + v (b i) ≤ s i) (m : Mon τ d) :
    ∑ n, v (affMat d M b m n) * radiusWeight r n.val ≤ radiusWeight s m.val :=
  sum_seminorm_subMat_le h1 (f := affine M b)
    (by simpa only [l1_affine] using h) Mon.val Mon.val_injective m
lemma seminorm_affMat_le [Fintype σ] (h1 : v 1 ≤ 1)
    (hB : 1 ≤ B) {M : Matrix τ σ R} {b : τ → R}
    (h : ∀ i, (∑ j, v (M i j)) + v (b i) ≤ B) (m : Mon τ d) (n : Mon σ d) :
    v (affMat d M b m n) ≤ B ^ d :=
  (coeff_le_l1 v n.val (monoEval m.val (affine M b))).trans <|
    (seminorm_monoEval_le_pow (by simpa) (zero_le_one.trans hB)
      (fun i => by simpa [l1_affine] using h i) _).trans
      (pow_le_pow_right₀ hB m.le)
end Seminorm
section Norm
variable [SeminormedCommRing R]
lemma norm_affine [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    ‖affine M b i‖ = (∑ j, ‖M i j‖) + ‖b i‖ := by
  simp [norm_eq_l1, l1_affine]
lemma norm_eq_sum_on [Fintype I] (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    ‖p‖ = ∑ i, ‖coeff (idx i) p‖ := by
  rw [norm_eq_l1]
  simpa using l1_eq_sum_on (SeminormedRing.toRingSeminorm R) 1 idx hi hp
lemma sum_norm_coeff_le [Fintype I] {idx : I → σ →₀ ℕ}
    (hi : Function.Injective idx) (p : MvPolynomial σ R) :
    ∑ i, ‖coeff (idx i) p‖ ≤ ‖p‖ := by
  rw [norm_eq_l1]
  simpa using sum_le_l1 (SeminormedRing.toRingSeminorm R) 1 hi p
lemma sum_norm_coeffVec_le [Finite σ] (d : ℕ) (p : MvPolynomial σ R) :
    ∑ m, ‖coeffVec d p m‖ ≤ ‖p‖ :=
  sum_norm_coeff_le Mon.val_injective p
lemma norm_fromCoeffs [Finite σ] (c : Mon σ d → R) :
    ‖fromCoeffs c‖ = ∑ m, ‖c m‖ := by
  rw [norm_eq_sum_on Mon.val Mon.val_injective
    (totalDegree_le_iff_Mon.mp (totalDegree_fromCoeffs c))]
  simp_rw [← coeffVec_apply, coeffVec_fromCoeffs]
lemma sum_norm_affMat_eq [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ = ‖monoEval m.val (affine M b)‖ := by
  rw [← norm_fromCoeffs, fromCoeffs_affMat]
lemma norm_affine_le [Fintype σ] {M : Matrix τ σ R} {b : τ → R}
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (i : τ) :
    ‖affine M b i‖ ≤ (Fintype.card σ + 1 : ℝ) * B := by
  rw [norm_affine, add_mul, one_mul]
  refine add_le_add ?_ (hb i)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hM i j)
lemma norm_affine_linear_le [Fintype σ] {M : Matrix τ σ R}
    (hM : ∀ i j, ‖M i j‖ ≤ B) (i : τ) :
    ‖affine M 0 i‖ ≤ Fintype.card σ * B := by
  rw [norm_affine]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hM i j)
variable [NormOneClass R]
lemma norm_monoEval_le (hB : 0 ≤ B) {a : σ → R}
    (ha : ∀ i, ‖a i‖ ≤ B) (m : σ →₀ ℕ) :
    ‖monoEval m a‖ ≤ B ^ m.degree :=
  seminorm_monoEval_le_pow (v := SeminormedRing.toRingSeminorm R) (by simp) hB ha m
lemma norm_evalVec_le (hB : 1 ≤ B) {a : σ → R} (ha : ∀ i, ‖a i‖ ≤ B) (m : Mon σ d) :
    ‖evalVec d a m‖ ≤ B ^ d :=
  (norm_monoEval_le (zero_le_one.trans hB) ha m.val).trans (pow_le_pow_right₀ hB m.le)
lemma norm_subMat_le (hB : 0 ≤ B)
    {f : τ → MvPolynomial σ R} (hf : ∀ i, ‖f i‖ ≤ B)
    (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (i : I) (j : J) :
    ‖subMat out inp f i j‖ ≤ B ^ (out i).degree :=
  (norm_coeff_le ..).trans (norm_monoEval_le hB hf _)
lemma sum_norm_subMat_le (hB : 0 ≤ B) [Fintype J]
    {f : τ → MvPolynomial σ R} (hf : ∀ i, ‖f i‖ ≤ B)
    (out : I → τ →₀ ℕ) {inp : J → σ →₀ ℕ} (hi : Function.Injective inp) (i : I) :
    ∑ j, ‖subMat out inp f i j‖ ≤ B ^ (out i).degree :=
  (sum_norm_coeff_le hi _).trans (norm_monoEval_le hB hf _)
variable [Fintype σ] {M : Matrix τ σ R} {b : τ → R}
lemma sum_norm_affMat_le_of_affine (hB : 1 ≤ B)
    (h : ∀ i, ‖affine M b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ B ^ d := by
  rw [sum_norm_affMat_eq]
  exact norm_evalVec_le hB h m
lemma sum_norm_affMat_le_of_sum (hB : 1 ≤ B)
    (h : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ B ^ d :=
  sum_norm_affMat_le_of_affine hB (by simpa only [norm_affine]) m
lemma sum_norm_affMat_le (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ ((Fintype.card σ + 1 : ℝ) * B) ^ d :=
  sum_norm_affMat_le_of_affine (one_le_mul_of_one_le_of_one_le (by simp) hB)
    (norm_affine_le hM hb) m
lemma sum_norm_affMat_linear_le [Nonempty σ] (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M 0 m n‖ ≤ (Fintype.card σ * B) ^ d :=
  sum_norm_affMat_le_of_affine
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Fintype.card_pos) hB)
    (norm_affine_linear_le hM) m
lemma norm_affMat_le_of_sum (hB : 1 ≤ B)
    (h : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n‖ ≤ B ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_le_of_sum hB h m)
lemma norm_affMat_le (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n‖ ≤ ((Fintype.card σ + 1 : ℝ) * B) ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_le hB hM hb m)
lemma norm_affMat_linear_le [Nonempty σ] (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M 0 m n‖ ≤ (Fintype.card σ * B) ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_linear_le hB hM m)
end Norm
end OAI361461.PolyAction
namespace MvPolynomial
open scoped NNReal OAI361461.MvPolynomialNorm
variable {σ τ R S : Type*} {d : ℕ} {B E : ℝ}
section Seminorm
variable [CommRing R] [CommRing S] {F G : Type*}
variable [FunLike F R ℝ] [RingSeminormClass F R ℝ] [FunLike G S ℝ] [RingSeminormClass G S ℝ]
variable {v : F} {w : G} {φ : R →+* S} {x y : σ → S}
lemma eval₂Hom_sub_le_l1 {r : σ → ℝ≥0}
    (hφ : ∀ a, w (φ a) ≤ v a) (hE : 0 ≤ E)
    (hx : ∀ i, w (x i) ≤ r i) (hy : ∀ i, w (y i) ≤ r i)
    (hxy : ∀ i, w (x i - y i) ≤ r i * E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    w (eval₂Hom φ x p - eval₂Hom φ y p) ≤ l1 v r p * d * E := by
  conv_lhs => rw [p.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  rw [l1_apply, Finset.sum_mul, Finset.sum_mul]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun m hm => ?_)
  have hd : (m.degree : ℝ) ≤ d := by exact_mod_cast (degree_le_totalDegree hm).trans hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg r m))) hE)
  clear hd hm hp
  change w (eval₂Hom φ x (monomial m (p.coeff m)) - eval₂Hom φ y
    (monomial m (p.coeff m))) ≤ v (p.coeff m) * radiusWeight r m * m.degree * E
  generalize p.coeff m = a
  induction m using Finsupp.induction_single_one with
  | zero =>
    change w (eval₂Hom φ x (C a) - eval₂Hom φ y (C a)) ≤ _
    simp
  | step m i ih =>
    have hh : w (eval₂Hom φ y (monomial m a)) ≤ v a * radiusWeight r m := by
      simpa using eval₂Hom_le_l1 hφ hy (monomial m a)
    rw [monomial_add_single, pow_one, map_mul, map_mul, eval₂Hom_X', eval₂Hom_X',
      ← sub_add_sub_cancel _ (eval₂Hom φ y (monomial m a) * x i), ← sub_mul, ← mul_sub]
    refine (map_add_le_add w ..).trans ?_
    refine (add_le_add
      ((map_mul_le_mul ..).trans (mul_le_mul ih (hx i) (apply_nonneg ..)
        ((apply_nonneg ..).trans ih)))
      ((map_mul_le_mul ..).trans (mul_le_mul hh (hxy i) (apply_nonneg ..)
        ((apply_nonneg ..).trans hh)))).trans ?_
    apply le_of_eq
    simp only [radiusWeight_add, radiusWeight_single, pow_one, map_add, Finsupp.degree_single,
      Nat.cast_add, Nat.cast_one]
    ring
lemma eval₂Hom_sub_le_pow
    (hφ : ∀ a, w (φ a) ≤ v a) (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, w (x i) ≤ B) (hy : ∀ i, w (y i) ≤ B)
    (hxy : ∀ i, w (x i - y i) ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    w (eval₂Hom φ x p - eval₂Hom φ y p) ≤ l1 v 1 p * (d * B ^ (d - 1)) * E := by
  have hpos : 0 < B := by positivity
  let b : ℝ≥0 := ⟨B, hpos.le⟩
  have he : 0 ≤ E / B := by positivity
  calc
    _ ≤ l1 v (fun _ => b) p * d * (E / B) :=
      eval₂Hom_sub_le_l1 (r := fun _ => b) hφ he hx hy
        (fun i => (hxy i).trans_eq (mul_div_cancel₀ E hpos.ne').symm) hp
    _ ≤ (l1 v 1 p * B ^ d) * d * (E / B) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((l1_const_le v (r := b) hB p).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hp) (apply_nonneg ..)))
        (Nat.cast_nonneg _)) he
    _ = _ := by
      cases d with
      | zero => simp
      | succ d =>
        rw [Nat.succ_sub_one, pow_succ]
        linear_combination (l1 v 1 p * B ^ d * (d.succ : ℝ)) * mul_div_cancel₀ E hpos.ne'
end Seminorm
variable [SeminormedCommRing R] [SeminormedCommRing S]
lemma norm_eval₂Hom_sub_le_pow {φ : R →+* S} {x y : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    ‖eval₂Hom φ x p - eval₂Hom φ y p‖ ≤ ‖p‖ * (d * B ^ (d - 1)) * E :=
  eval₂Hom_sub_le_pow (v := SeminormedRing.toRingSeminorm R)
    (w := SeminormedRing.toRingSeminorm S) hφ hB hE hx hy hxy hp
lemma norm_eval_sub_le_pow {x y : σ → R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    ‖eval x p - eval y p‖ ≤ ‖p‖ * (d * B ^ (d - 1)) * E :=
  norm_eval₂Hom_sub_le_pow (φ := RingHom.id R) (fun _ => le_rfl) hB hE hx hy hxy hp
lemma norm_bind₁_sub_le_pow {x y : σ → MvPolynomial τ R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    ‖bind₁ x p - bind₁ y p‖ ≤ ‖p‖ * (d * B ^ (d - 1)) * E :=
  norm_eval₂Hom_sub_le_pow (φ := C) (by simp) hB hE hx hy hxy hp
end MvPolynomial
namespace OAI361461.PolyAction
open MvPolynomial
open scoped MvPolynomialNorm
variable {σ τ I J : Type*} {R : Type*} {d : ℕ} {B E : ℝ}
lemma affine_sub [CommRing R] [Fintype σ]
    (M N : Matrix τ σ R) (b c : τ → R) (i : τ) :
    affine M b i - affine N c i = affine (M - N) (b - c) i := by
  simp [affine, sub_mul, Finset.sum_sub_distrib, sub_add_sub_comm]
variable [SeminormedCommRing R] [NormOneClass R]
lemma norm_monoEval_sub_le {x y : σ → R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {m : σ →₀ ℕ} (hm : m.degree ≤ d) :
    ‖monoEval m x - monoEval m y‖ ≤ d * B ^ (d - 1) * E := by
  have hp : (monomial m (1 : R)).totalDegree ≤ d :=
    (totalDegree_monomial_le ..).trans hm
  simpa [monoEval, eval_monomial] using norm_eval_sub_le_pow hB hE hx hy hxy hp
lemma norm_evalVec_sub_le {x y : σ → R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    (m : Mon σ d) :
    ‖evalVec d x m - evalVec d y m‖ ≤ d * B ^ (d - 1) * E :=
  norm_monoEval_sub_le hB hE hx hy hxy m.le
lemma sum_norm_subMat_sub_le [Fintype J] {f g : τ → MvPolynomial σ R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hf : ∀ i, ‖f i‖ ≤ B) (hg : ∀ i, ‖g i‖ ≤ B)
    (hfg : ∀ i, ‖f i - g i‖ ≤ E)
    {out : I → τ →₀ ℕ} {inp : J → σ →₀ ℕ} (hi : Function.Injective inp)
    {i : I} (ho : (out i).degree ≤ d) :
    ∑ j, ‖subMat out inp f i j - subMat out inp g i j‖ ≤ d * B ^ (d - 1) * E := by
  simp only [subMat_apply, ← coeff_sub]
  exact (sum_norm_coeff_le hi _).trans (norm_monoEval_sub_le hB hE hf hg hfg ho)
variable [Fintype σ] {M N : Matrix τ σ R} {b c : τ → R}
lemma sum_norm_affMat_sub_le_of_sum
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hM : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B)
    (hN : ∀ i, (∑ j, ‖N i j‖) + ‖c i‖ ≤ B)
    (h : ∀ i, (∑ j, ‖M i j - N i j‖) + ‖b i - c i‖ ≤ E)
    (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n - affMat d N c m n‖ ≤ d * B ^ (d - 1) * E := by
  apply sum_norm_subMat_sub_le hB hE _ _ _ Mon.val_injective m.le
  · simpa only [norm_affine]
  · simpa only [norm_affine]
  · simpa only [affine_sub, norm_affine]
lemma norm_affMat_sub_le_of_sum
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hM : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B)
    (hN : ∀ i, (∑ j, ‖N i j‖) + ‖c i‖ ≤ B)
    (h : ∀ i, (∑ j, ‖M i j - N i j‖) + ‖b i - c i‖ ≤ E)
    (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n - affMat d N c m n‖ ≤ d * B ^ (d - 1) * E :=
  le_trans (Finset.single_le_sum (f := fun n => ‖affMat d M b m n - affMat d N c m n‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_sub_le_of_sum hB hE hM hN h m)
end OAI361461.PolyAction
namespace OAI361461.AGL
open PolyAction MvPolynomial
open scoped MvPolynomialNorm
variable {ι : Type*} [Fintype ι] {d : ℕ}
lemma totalDegree_symPoly_le (m n : Mon ι d) :
    (symPoly ι d m n).totalDegree ≤ d := by
  unfold symPoly
  exact (totalDegree_affMat_le (k := 1) (by simp) (by simp) m n).trans (by simp)
lemma norm_symPoly_le (m n : Mon ι d) :
    ‖symPoly ι d m n‖ ≤ (Fintype.card ι + 1 : ℝ) ^ d := by
  unfold symPoly
  exact (norm_affMat_le (B := 1) le_rfl (by simp) (by simp) m n).trans (by simp)
lemma totalDegree_symInvPoly_le (m n : Mon ι d) :
    (symInvPoly ι d m n).totalDegree ≤ d := by
  unfold symInvPoly
  exact (totalDegree_affMat_le (k := 1) (by simp) (by simp) m n).trans (by simp)
lemma norm_symInvPoly_le (m n : Mon ι d) :
    ‖symInvPoly ι d m n‖ ≤ (Fintype.card ι + 1 : ℝ) ^ d := by
  unfold symInvPoly
  exact (norm_affMat_le (B := 1) le_rfl (by simp) (by simp) m n).trans (by simp)
variable {R : Type*} [SeminormedCommRing R] [NormOneClass R]
variable [DecidableEq ι] {g : AGL ι R} {B : ℝ}
lemma norm_sym_le (hB : 1 ≤ B) (h : ∀ j, ‖g.coord j‖ ≤ B)
    (m n : Mon ι d) :
    ‖(sym d g).val m n‖ ≤ ((Fintype.card ι + 1 : ℝ) * B) ^ d :=
  norm_affMat_le hB (fun i j => h (.lin i j)) (fun i => h (.offset i)) m n
lemma norm_sym_inv_le (hB : 1 ≤ B) (h : ∀ j, ‖g.coord j‖ ≤ B)
    (m n : Mon ι d) :
    ‖(sym d g⁻¹).val m n‖ ≤ ((Fintype.card ι + 1 : ℝ) * B) ^ d :=
  norm_affMat_le hB (fun i j => h (.linInv i j)) (fun i => h (.offsetInv i)) m n
end OAI361461.AGL
end
end
end
section
section
noncomputable section
namespace OAI361461.PolyAction
open MvPolynomial
variable {K : Type*} [Field K]
lemma span_evalVec_of_test {σ : Type*} [Finite σ] (s : Set (σ → K)) (d : ℕ)
    (h : ∀ p : MvPolynomial σ K, p.totalDegree ≤ d → (∀ x ∈ s, eval x p = 0) → p = 0) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  classical
  by_contra hn
  obtain ⟨f, hf, hmf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hn) inferInstance
  obtain ⟨v, rfl⟩ := (dotProductEquiv K (Mon σ d)).surjective f
  have hp := h (fromCoeffs v) (totalDegree_fromCoeffs v) (by
    intro x hx
    rw [eval_fromCoeffs, ← Submodule.mem_bot K, ← hmf]
    exact ⟨evalVec d x, Submodule.subset_span ⟨x, hx, rfl⟩, rfl⟩)
  have hv : v = 0 := by
    rw [← coeffVec_fromCoeffs v, hp, map_zero]
  exact hf (by rw [hv, map_zero])
variable {σ : Type*} [Finite σ] {d : ℕ}
lemma span_evalVec_grid (s : Set (σ → K)) (grid : σ → Finset K)
    (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : ∀ i, degreeOf i p + d < (grid i).card)
    (hs : ∀ x, (∀ i, x i ∈ grid i) → eval x p ≠ 0 → x ∈ s) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  apply span_evalVec_of_test
  intro q hq hv
  have h : p * q = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset _ grid
    · intro i
      apply lt_of_le_of_lt _ (hd i)
      exact (degreeOf_mul_le _ _ _).trans
        (Nat.add_le_add_left ((degreeOf_le_totalDegree q i).trans hq) _)
    · intro x hx
      rw [map_mul]
      by_cases hz : eval x p = 0
      · rw [hz, zero_mul]
      rw [hv x (hs x hx hz), mul_zero]
  exact (mul_eq_zero.mp h).resolve_left hp
lemma span_evalVec_open (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : Infinite K ∨ p.totalDegree + d < Nat.card K) :
    Submodule.span K (evalVec d '' {x : σ → K | eval x p ≠ 0}) = ⊤ := by
  have hgrid : ∃ grid : Finset K, p.totalDegree + d < grid.card := by
    rcases finite_or_infinite K with h | h
    · let _ := Fintype.ofFinite K
      exact ⟨Finset.univ, by
        simpa only [Finset.card_univ, Nat.card_eq_fintype_card]
          using hd.resolve_left (not_infinite_iff_finite.mpr h)⟩
    · obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq K (p.totalDegree + d + 1)
      exact ⟨s, by rw [hs]; exact Nat.lt_succ_self _⟩
  obtain ⟨grid, hgrid⟩ := hgrid
  exact span_evalVec_grid _ (fun _ => grid) p hp
    (fun i => lt_of_le_of_lt (Nat.add_le_add_right (degreeOf_le_totalDegree p i) _) hgrid)
    (fun _ _ hx => hx)
lemma span_evalVec [Infinite K] (d : ℕ) :
    Submodule.span K (Set.range (fun x : σ → K => evalVec d x)) = ⊤ := by
  simpa using span_evalVec_open (d := d) (1 : MvPolynomial σ K) one_ne_zero
    (Or.inl inferInstance)
lemma exists_basis_evalVec {s : Set (σ → K)}
    (hs : Submodule.span K (evalVec d '' s) = ⊤) :
    ∃ x : Mon σ d → σ → K, (∀ i, x i ∈ s) ∧
      ∃ b : Module.Basis (Mon σ d) K (Mon σ d → K), ∀ i, b i = evalVec d (x i) := by
  classical
  let b := Module.Basis.ofSpan hs.ge
  let b' := b.reindex (b.indexEquiv (Pi.basisFun K (Mon σ d)))
  have h : ∀ i, ∃ x ∈ s, evalVec d x = b' i := by
    intro i
    have hr : Set.range b' ⊆ evalVec d '' s := by
      unfold b'
      rw [Module.Basis.range_reindex]
      exact Module.Basis.ofSpan_subset hs.ge
    exact hr ⟨i, rfl⟩
  choose x hx he using h
  exact ⟨x, hx, b', fun i => (he i).symm⟩
private lemma choose_sample {ι α : Type*} [Nonempty α] [Fintype ι]
    (v : α → ι → K) :
    ∃ t : ι → α, Submodule.span K (Set.range v) ≤ Submodule.span K (Set.range (v ∘ t)) := by
  obtain ⟨f, hf, hs, _⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  choose t ht using hf
  have hsiz : Fintype.card (Fin (Module.finrank K (Submodule.span K (Set.range v)))) ≤
      Fintype.card ι := by
    rw [Fintype.card_fin, ← Module.finrank_fintype_fun_eq_card K]
    exact Submodule.finrank_le _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hsiz
  refine ⟨Function.extend e t (fun _ => Classical.ofNonempty), ?_⟩
  apply hs.ge.trans
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨e i, by rw [Function.comp_apply, e.injective.extend_apply, ht]⟩
lemma exists_eval_sample {α : Type*} [Nonempty α] (x : α → σ → K) (d : ℕ) :
    ∃ t : Mon σ d → α, ∀ p : MvPolynomial σ K, p.totalDegree ≤ d →
      (∀ i, eval (x (t i)) p = 0) → (∀ a, eval (x a) p = 0) := by
  obtain ⟨t, ht⟩ := choose_sample (fun a => evalVec d (x a))
  use t
  intro p hp hv a
  let f := dotProductBilin K K (coeffVec d p)
  rw [← coeffVec_dotProduct _ hp]
  change evalVec d (x a) ∈ LinearMap.ker f
  refine ((ht.trans (Submodule.span_le.mpr ?_)) (Submodule.subset_span ⟨a, rfl⟩))
  rintro _ ⟨i, rfl⟩
  change coeffVec d p ⬝ᵥ evalVec d (x (t i)) = 0
  rw [coeffVec_dotProduct _ hp, hv]
lemma mem_of_sum_evalVec_mem [Infinite K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (S : Submodule K V) (c : Mon σ d → V)
    (h : ∀ x : σ → K, (∑ m, evalVec d x m • c m) ∈ S)
    (m : Mon σ d) : c m ∈ S := by
  classical
  have H (u : Mon σ d → K) : (∑ i, u i • c i) ∈ S := by
    have hu : u ∈ Submodule.span K (Set.range (evalVec d)) := by
      rw [span_evalVec]
      exact Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x, rfl⟩ := hu
      exact h x
    | zero => simp
    | add x y _ _ hx hy =>
      simpa only [Pi.add_apply, add_smul, Finset.sum_add_distrib] using S.add_mem hx hy
    | smul a u _ hu =>
      simpa only [Pi.smul_apply, smul_assoc, Finset.smul_sum] using S.smul_mem a hu
  simpa [Pi.single_apply] using H (Pi.single m 1)
lemma coeff_mem_of_eval_mem [Infinite K]
    {R : Type*} [CommRing R] [Algebra K R]
    (S : Submodule K R) (p : MvPolynomial σ R)
    (h : ∀ x : σ → K, eval (fun i => algebraMap K R (x i)) p ∈ S)
    (m : σ →₀ ℕ) : coeff m p ∈ S := by
  let d := max m.degree p.totalDegree
  refine mem_of_sum_evalVec_mem S (coeffVec d p) ?_ ⟨m, le_max_left ..⟩
  intro x
  specialize h x
  rw [← coeffVec_dotProduct (d := d) _ (le_max_right ..), dotProduct_comm] at h
  simp only [Algebra.smul_def, map_evalVec]
  exact h
end OAI361461.PolyAction
end
end
end
section
noncomputable section
namespace OAI361461.Exponential.Displacement.Amp
open Matrix Lens PolyAction
open scoped Kronecker
variable {ι ν R S : Type} [CommRing R] [CommRing S] {J : ℕ}
section signature
variable [Fintype ι]
def input (P : Pair ι R) (z : Coord ι ν → R) : Coord ι ν → R :=
  glueCoords (block z * P.N) (P.d • (z ∘ Sum.inr))
def signature (P : Pair ι R) (z : Coord ι ν → R) (m : Mon (Coord ι ν) J) : R :=
  P.d ^ (J - m.val.degree) * evalVec J (input P z) m
lemma map_signature (f : R →+* S) (P : Pair ι R) (z : Coord ι ν → R)
    (m : Mon (Coord ι ν) J) :
    f (signature P z m) = signature (P.map f) (f ∘ z) m := by
  have h : f ∘ input P z = input (P.map f) (f ∘ z) := by
    apply coord_ext
    · exact Matrix.map_mul
    · intro; exact _root_.map_mul _ _ _
  rw [signature, signature, _root_.map_mul, _root_.map_pow, map_evalVec, ← h]; rfl
lemma signature_along [DecidableEq ι] {P Q : Pair ι R} {g : GL ι R} {c : R}
    (h : Along g c P Q) (z : Coord ι ν → R) (m : Mon (Coord ι ν) J) :
    signature Q z m = c ^ J * signature P (translate z g.val) m := by
  have : input Q z = c • input P (translate z g.val) := by
    apply coord_ext
    · change block z * Q.N = c • (block z * g.val * P.N)
      rw [h.N, Matrix.mul_smul, Matrix.mul_assoc]
    · intro j
      change Q.d * _ = c * (P.d * _)
      rw [h.d, mul_assoc]; rfl
  rw [signature, signature, h.d, this, mul_pow, evalVec_smul, mul_mul_mul_comm,
    ← pow_add, Nat.sub_add_cancel m.2]
lemma signature_focus [DecidableEq ι] {P : Pair ι R} (h : Focused P) (z : Coord ι ν → R)
    (m : Mon (Coord ι ν) J) :
    signature P z m = P.d ^ J * evalVec J z m := by
  have : input P z = P.d • z := by
    refine coord_ext ?_ (fun _ => rfl)
    change block z * P.N = P.d • block z
    rw [h.N, Matrix.mul_smul, Matrix.mul_one]
  rw [signature, this, evalVec_smul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel m.2]
end signature
variable [DecidableEq ι] [DecidableEq ν]
variable (ν) in
def shape (P : Pair ι R) : Matrix (Coord ι ν) (Coord ι ν) R :=
  fromBlocks (1 ⊗ₖ P.Nᵀ) 0 0 (P.d • (1 : Matrix ν ν R))
lemma map_shape (f : R →+* S) (P : Pair ι R) : (shape ν P).map f = shape ν (P.map f) := by
  ext (_|_) (_|_) <;> simp [shape, one_apply, apply_ite f]
variable [Fintype ι] [Fintype ν]
lemma shape_mulVec (P : Pair ι R) (z : Coord ι ν → R) :
    shape ν P *ᵥ z = input P z := by
  ext (⟨i, j⟩|i)
  · simp [shape, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      one_apply, ite_mul, input, block, mul_apply, mul_comm]
  · simp [shape, mulVec, dotProduct, one_apply, ite_mul, input]
def row (P : Pair ι R) (m : Mon (Coord ι ν) J) : Mon (Coord ι ν) J → R :=
  P.d ^ (J - m.val.degree) • affMat J (shape ν P) 0 m
lemma dot_row (P : Pair ι R) (m : Mon (Coord ι ν) J) (z : Coord ι ν → R) :
    evalVec J z ⬝ᵥ row P m = signature P z m := by
  rw [row, dotProduct_comm, smul_dotProduct]
  change _ * (affMat J (shape ν P) 0 *ᵥ evalVec J z) m = _
  rw [affMat_mulVec_evalVec_linear, shape_mulVec]
  rfl
lemma map_row (f : R →+* S) (P : Pair ι R) (m n : Mon (Coord ι ν) J) :
    f (row P m n) = row (P.map f) m n := by
  have : f (affMat J (shape ν P) 0 m n) = affMat J (shape ν (P.map f)) 0 m n := by
    rw [← map_shape, ← map_affMat_linear]
    rfl
  rw [row, Pi.smul_apply, smul_eq_mul, _root_.map_mul, _root_.map_pow, this]
  rfl
variable {κ : Type} (B : Pair ι (MvPolynomial κ ℤ))
variable (ν) in
def factor : ℕ :=
  B.d.totalDegree + Finset.univ.sup (fun i => Finset.univ.sup
    (fun j => (shape ν B i j).totalDegree))
variable (ν) in
def order (J : ℕ) : ℕ := J * factor ν B
def carrier (m : Mon (Coord ι ν) J) :
    Matrix (Mon (Coord ι ν) J) (Mon κ (order ν B J)) ℤ :=
  of (fun n => coeffVec _ (row B m n))
lemma degree_row (m n : Mon (Coord ι ν) J) : (row B m n).totalDegree ≤ order ν B J := by
  rw [order, factor, mul_add]
  refine (MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add
    ((MvPolynomial.totalDegree_pow ..).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
    (totalDegree_affMat_le ?_ (by simp) _ _))
  intro i j
  exact Finset.le_sup_of_le (Finset.mem_univ i)
    (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl)
variable [Fintype κ]
lemma carrier_mulVec (m : Mon (Coord ι ν) J) (w : κ → R) :
    (carrier B m).map (Int.castRingHom R) *ᵥ evalVec (order ν B J) w =
      row (B.map (beval w)) m := by
  funext n
  rw [← map_row]
  exact map_coeffVec_dotProduct (Int.castRingHom R) w (degree_row B m n)
def lift {α : Type} [DecidableEq α] (j : α × Mon (Coord ι ν) J) :
    Matrix (α × Mon (Coord ι ν) J) (Mon κ (order ν B J)) ℤ :=
  of (fun i n => if i.1 = j.1 then carrier B j.2 i.2 n else 0)
variable {α : Type} [DecidableEq α]
omit [Fintype κ] in
lemma lift_vecMul [Fintype α] (j : α × Mon (Coord ι ν) J)
    (v : α × Mon (Coord ι ν) J → R) :
    v ᵥ* (lift B j).map (Int.castRingHom R) =
      (fun i => v (j.1, i)) ᵥ* (carrier B j.2).map (Int.castRingHom R) := by
  funext n
  simp [lift, vecMul, dotProduct, Fintype.sum_prod_type, apply_ite Int.cast,
    mul_ite]
variable (ν) in
omit [Fintype κ] in
open scoped MvPolynomialNorm in
lemma lift_bound : ∃ C : ℕ, ∀ {α : Type} [DecidableEq α] {J : ℕ}
    (j i : α × Mon (Coord ι ν) J) (n),
      |(lift B j i n : ℝ)| ≤ Real.exp (J * (C : ℝ)) := by
  obtain ⟨r, hr⟩ := (Set.finite_range
    (fun ij : Coord ι ν × Coord ι ν => ‖shape ν B ij.1 ij.2‖)).bddAbove
  let D := max 1 (max ‖B.d‖ r)
  have hD : 1 ≤ D := le_max_left ..
  have hD' : 0 ≤ D := zero_le_one.trans hD
  have hd : ‖B.d‖ ≤ D := le_max_of_le_right (le_max_left ..)
  have hshape (i j) : ‖shape ν B i j‖ ≤ D :=
    (hr (Set.mem_range.mpr ⟨(i, j), rfl⟩)).trans (le_max_of_le_right (le_max_right ..))
  obtain ⟨C, hC⟩ := exists_nat_gt (D * ((Fintype.card (Coord ι ν) + 1 : ℝ) * D))
  use C
  intro α _ J j i n
  rw [lift, of_apply]
  split
  case isFalse => simpa using Real.exp_nonneg _
  rw [← Int.norm_eq_abs, Real.exp_nat_mul]
  refine (MvPolynomial.norm_coeff_le _ _).trans ?_
  rw [row, Pi.smul_apply, smul_eq_mul]
  refine (norm_mul_le ..).trans ?_
  refine (mul_le_mul ?_ (norm_affMat_le hD hshape (by simp [hD']) _ _)
    (norm_nonneg _) (pow_nonneg hD' J)).trans ?_
  · exact (norm_pow_le ..).trans ((pow_le_pow_left₀ (norm_nonneg _) hd _).trans
      (pow_le_pow_right₀ hD (Nat.sub_le ..)))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (hC.le.trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))) _
lemma carrier_signature (m : Mon (Coord ι ν) J) (z : Coord ι ν → R) (w : κ → R) :
    (evalVec J z ᵥ* (carrier B m).map (Int.castRingHom R)) ⬝ᵥ evalVec (order ν B J) w =
      signature (B.map (beval w)) z m := by
  rw [← dotProduct_mulVec, carrier_mulVec, dot_row]
variable {k : Type} [Field k]
private lemma row_ext {σ : Type} [Fintype σ] {v v' : Mon σ J → k}
    (hc : J < Nat.card k) (h : ∀ z, v ⬝ᵥ evalVec J z = v' ⬝ᵥ evalVec J z) : v = v' := by
  have hall (x) : v ⬝ᵥ x = v' ⬝ᵥ x := by
    have hx := Submodule.mem_top (R := k) (x := x)
    rw [← span_evalVec_open 1 one_ne_zero (.inr (by simpa))] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨_, _, rfl⟩ := hx; exact h _
    | zero => simp
    | add _ _ _ _ i j => rw [dotProduct_add, i, j, dotProduct_add]
    | smul _ _ _ i => rw [dotProduct_smul, i, dotProduct_smul]
  classical
  funext i
  simpa using hall (Pi.single i 1)
lemma active [Fintype α] (hc : J < Nat.card k) {w : κ → k}
    (h : Focused (B.map (beval w))) (j : α × Mon (Coord ι ν) J) :
    (lift B j).map (Int.castRingHom k) *ᵥ evalVec (order ν B J) w =
      Pi.single j ((B.map (beval w)).d ^ J) := by
  have hr : row (B.map (beval w)) j.2 = Pi.single j.2 ((B.map (beval w)).d ^ J) := by
    apply row_ext hc
    intro z
    rw [dotProduct_comm, dot_row, signature_focus h, single_dotProduct]
  have hd (v : α × Mon (Coord ι ν) J → k) :
      v ⬝ᵥ ((lift B j).map (Int.castRingHom k) *ᵥ evalVec (order ν B J) w) =
        v ⬝ᵥ Pi.single j ((B.map (beval w)).d ^ J) := by
    rw [dotProduct_mulVec, lift_vecMul, ← dotProduct_mulVec, carrier_mulVec, hr,
      dotProduct_single, dotProduct_single]
  funext i
  simpa only [single_dotProduct, one_mul] using hd (Pi.single i 1)
lemma shift [Fintype α] (hc : order ν B J < Nat.card k) {M : Matrix κ κ k}
    {g : GL ι k} {c : k}
    (h : ∀ w, Along g c (B.map (beval w)) (B.map (beval (M *ᵥ w))))
    (j : α × Mon (Coord ι ν) J) (z : Coord ι ν → k) (v : α → k) :
    (((fun i => v i.1 * evalVec J z i.2) ᵥ* (lift B j).map (Int.castRingHom k)) ᵥ*
      affMat (order ν B J) M 0) =
    c ^ J • ((fun i => v i.1 * evalVec J (translate z g.val) i.2) ᵥ*
      (lift B j).map (Int.castRingHom k)) := by
  apply row_ext hc
  intro w
  rw [← dotProduct_mulVec, affMat_mulVec_evalVec_linear, lift_vecMul, lift_vecMul]
  change ((v j.1 • evalVec J z) ᵥ* _) ⬝ᵥ _ = (c ^ J •
    ((v j.1 • evalVec J (translate z g.val)) ᵥ* _)) ⬝ᵥ _
  rw [smul_vecMul, smul_vecMul, smul_dotProduct, smul_dotProduct, smul_dotProduct,
    carrier_signature, carrier_signature, signature_along (h w), smul_comm (c ^ J)]
  rfl
end OAI361461.Exponential.Displacement.Amp
end
end
section
section
noncomputable section
namespace OAI361461.Exponential.Displacement.Witness
open Matrix MvPolynomial PolyAction
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
variable {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
variable (H : Witness G x y) {J N : ℕ}
def seed (i : Fin (H.e + 1)) : Fin H.e → MvPolynomial (Coord ι ν) ℤ :=
  Fin.lastCases H.u (fun t => Pi.single t H.d) i
@[simp] lemma seed_top : H.seed (Fin.last _) = H.u := by simp [seed]
@[simp] lemma seed_low (t : Fin H.e) : H.seed t.castSucc = Pi.single t H.d := by simp [seed]
def dBase : ℕ :=
  max H.d.totalDegree (max
    (Finset.univ.sup fun i => Finset.univ.sup fun j => (H.seed i j).totalDegree)
    (Finset.univ.sup fun i => Finset.univ.sup fun j => (H.c i j).totalDegree))
def deg (J N : ℕ) : ℕ :=
  J + (N + 1) * H.dBase
abbrev Track (J N : ℕ) :=
  Fin H.e × Mon (Coord ι ν) (H.deg J N)
abbrev Space (J N : ℕ) :=
  Option (Fin H.e ⊕ Fin H.e) × H.Track J N
abbrev ArgA (J : ℕ) := Fin (H.e + 1) × Mon (Coord ι ν) J
abbrev ArgB (J : ℕ) := Fin H.e × Mon (Coord ι ν) J
def runP (N l : ℕ) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J) (r : Fin H.e) :
    MvPolynomial (Coord ι ν) ℤ :=
  monomial m.val 1 * (H.d ^ (N-l) * ((H.c ^ l) *ᵥ H.seed i) r)
private lemma totalDegree_running (l : ℕ) (i : Fin (H.e+1)) (r : Fin H.e) :
    (((H.c ^ l) *ᵥ H.seed i) r).totalDegree ≤ (l+1) * H.dBase := by
  induction l generalizing r with
  | zero =>
    rw [pow_zero, one_mulVec, zero_add, one_mul, dBase]
    refine le_max_of_le_right (le_max_of_le_left ?_)
    exact Finset.le_sup_of_le (Finset.mem_univ i) (Finset.le_sup_of_le (Finset.mem_univ r) le_rfl)
  | succ l ih =>
    rw [pow_succ', ← mulVec_mulVec, Nat.add_comm (l+1) 1, add_mul, one_mul]
    apply totalDegree_finsetSum_le
    intro j _
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (ih j))
    unfold dBase
    refine le_max_of_le_right (le_max_of_le_right ?_)
    exact Finset.le_sup_of_le (Finset.mem_univ r) (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl)
lemma totalDegree_runP {l : ℕ} (hl : l ≤ N) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J)
    (r : Fin H.e) :
    (H.runP N l i m r).totalDegree ≤ H.deg J N := by
  unfold runP deg
  refine (totalDegree_mul _ _).trans (Nat.add_le_add
    ((totalDegree_monomial_le _ _).trans m.le) ?_)
  rw [show N+1 = (N-l) + (l+1) by omega, add_mul]
  exact (totalDegree_mul _ _).trans (Nat.add_le_add
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (le_max_left ..)))
    (H.totalDegree_running ..))
def column (N l : ℕ) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J) :
    H.Track J N → ℤ :=
  fun p => coeffVec _ (H.runP N l i m p.1) p.2
variable {R : Type*} [CommRing R]
def probe (z : Coord ι ν → R) (b : Fin H.e → R) :
    H.Track J N → R :=
  fun p => b p.1 * evalVec _ z p.2
lemma probe_dot_column {l : ℕ} (hl : l ≤ N) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J)
    (z : Coord ι ν → R) (b : Fin H.e → R) :
    H.probe z b ⬝ᵥ (fun p => (H.column N l i m p : R)) =
      (aeval z H.d ^ (N-l) *
        ((b ᵥ* (H.c.map (aeval z) ^ l)) ⬝ᵥ (aeval z ∘ H.seed i))) *
      evalVec J z m := by
  rw [dotProduct, Fintype.sum_prod_type, ← dotProduct_mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  simp only [probe, column, mul_assoc, ← Finset.mul_sum]
  have hs : (∑ i', evalVec (H.deg J N) z i' * ↑(coeffVec _ (H.runP N l i m r) i')) =
      aeval z (H.runP N l i m r) := by
    change (evalVec (H.deg J N) z ⬝ᵥ _) = _
    rw [dotProduct_comm]
    exact map_coeffVec_dotProduct (Int.castRingHom R) z (H.totalDegree_runP hl i m r)
  rw [hs, runP, map_mul, aeval_monomial, map_one, one_mul, map_mul, _root_.map_pow]
  let f := (aeval z (R := ℤ)).toRingHom
  rw [show aeval z (((H.c ^ l) *ᵥ H.seed i) r) = _ from f.map_mulVec _ _ _, Matrix.map_pow]
  unfold f evalVec
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  ring
lemma aeval_seed_low (z : Coord ι ν → R) (t : Fin H.e) :
    aeval z ∘ H.seed t.castSucc = Pi.single t (aeval z H.d) := by
  rw [seed_low]
  funext j
  simp [Pi.single_apply, apply_ite (aeval z)]
def fstLane : Fin H.e := ⟨0, H.e_pos⟩
lemma probe_dot_zero {l : ℕ} (hl : l ≤ N) (m : Mon (Coord ι ν) J) (z : Coord ι ν → R)
    (b : Fin H.e → R) :
    H.probe z b ⬝ᵥ (fun p => (H.column N l 0 m p : R)) =
      (aeval z H.d ^ (N-l+1) * ((b ᵥ* (H.c.map (aeval z) ^ l)) H.fstLane)) *
      evalVec J z m := by
  rw [probe_dot_column _ hl, show (0 : Fin (H.e+1)) = H.fstLane.castSucc from rfl,
    aeval_seed_low, dotProduct_single, pow_succ]
  ring
def tagRow {R' : Type*} (χ : H.Track J N → R')
    (η ψ : Fin H.e → H.Track J N → R') :
    H.Space J N → R' :=
  fun p => p.1.elim χ (Sum.elim η ψ) p.2
def diff (i : Fin (H.e+1)) (j : Fin H.e) : Fin (H.e+1) :=
  ⟨i.val - 1 - j.val, by omega⟩
def matA (J N l : ℕ) : Matrix (H.Space J N) (H.ArgA J) ℤ :=
  .of fun p im =>
    H.tagRow
      (H.column N l im.1 im.2)
      (fun j => if j.val < im.1.val then H.column N l (H.diff im.1 j) im.2 else 0)
      0
      p
def matB (J N l : ℕ) : Matrix (H.Space J N) (H.ArgB J) ℤ :=
  .of fun p im =>
    H.tagRow
      0
      (Pi.single im.1 ((-(l:ℤ)) • H.column N l 0 im.2))
      (Pi.single im.1 (H.column N l 0 im.2))
      p
variable (χ : H.Track J N → R) (η ψ : Fin H.e → H.Track J N → R)
lemma row_matA (l : ℕ) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J) :
    ((H.tagRow χ η ψ) ᵥ* ((H.matA J N l).map (Int.castRingHom R))) (i,m) =
      χ ⬝ᵥ (fun p => (H.column N l i m p : R)) +
      ∑ j, if j.val < i.val then
        η j ⬝ᵥ (fun p => (H.column N l (H.diff i j) m p : R)) else 0 := by
  rw [vecMul, dotProduct, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
  simp [tagRow, matA, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp
lemma row_matB (l : ℕ) (i : Fin H.e) (m : Mon (Coord ι ν) J) :
    ((H.tagRow χ η ψ) ᵥ* ((H.matB J N l).map (Int.castRingHom R))) (i,m) =
      -(l:R) * (η i ⬝ᵥ (fun p => (H.column N l 0 m p : R))) +
      ψ i ⬝ᵥ (fun p => (H.column N l 0 m p : R)) := by
  rw [vecMul, dotProduct, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
  simp [tagRow, matB, Pi.single_apply, ite_apply, dotProduct]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)
def wpowers : Fin H.e → ℂ := fun r => H.w ^ r.val
def evalTrack : H.Track J N → ℂ :=
  ((aeval x H.d ^ (N+1))⁻¹) • H.probe x H.wpowers
def ev (t : ℂ) : H.Space J N → ℂ :=
  H.tagRow H.evalTrack
    (fun j => ((t-H.w) * t ^ j.val) • H.evalTrack)
    (fun j => t ^ (H.e+1+j.val) • H.evalTrack - t ^ j.val • (H.D ∘ H.evalTrack))
lemma wpowers_mul (l : ℕ) :
    H.wpowers ᵥ* (H.c.map (aeval x) ^ l) =
      (aeval x H.d * y) ^ l • H.wpowers := by
  have hone : H.wpowers ᵥ* (H.c.map (aeval x)) = (aeval x H.d * y) • H.wpowers := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, wpowers, H.y_mul]
    exact dotProduct_comm ..
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, hone, smul_smul, ← pow_succ]
lemma wpowers_seed (i : Fin (H.e+1)) :
    H.wpowers ⬝ᵥ (aeval x ∘ H.seed i) = aeval x H.d * H.w ^ i.val := by
  induction i using Fin.lastCases with
  | last =>
    rw [seed_top, Fin.val_last, H.w_pow, dotProduct_comm]
    rfl
  | cast j =>
    rw [aeval_seed_low, dotProduct_single]
    exact mul_comm ..
lemma evalTrack_column {l : ℕ} (hl : l ≤ N) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J) :
    H.evalTrack ⬝ᵥ (fun p => (H.column N l i m p : ℂ)) =
      y^l * evalVec J x m * H.w ^ i.val := by
  rw [evalTrack, smul_dotProduct, smul_eq_mul, probe_dot_column _ hl, wpowers_mul,
    smul_dotProduct, smul_eq_mul, wpowers_seed, mul_pow,
    inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ H.d_ne)]
  rw [pow_succ _ N, show aeval x H.d ^ N = aeval x H.d ^ (N-l) * aeval x H.d ^ l by
    rw [← pow_add, Nat.sub_add_cancel hl]]
  ring
private lemma telescope {n m : ℕ} (h : n ≤ m) (a w t : ℂ) :
    a * w^n +
      (∑ j : Fin m, if j.val < n then
        ((t-w) * t^j.val) * (a * w^(n-1-j.val)) else 0) =
    a * t^n := by
  rw [Fin.sum_univ_eq_sum_range
    (fun j => if j < n then ((t-w) * t^j) * (a * w^(n-1-j)) else 0),
    ← Finset.sum_filter, show {j ∈ Finset.range m | j < n} = Finset.range n by
      ext; simp; omega, ← eq_sub_iff_add_eq',
    ← mul_sub, ← geom_sum₂_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)
lemma ev_matA {l : ℕ} (hl : l ≤ N) (t : ℂ)
    (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J) :
    ((H.ev t) ᵥ* ((H.matA J N l).map (Int.castRingHom ℂ))) (i,m) =
      y^l * (t ^ i.val * evalVec J x m) := by
  rw [ev, row_matA]
  simp only [smul_dotProduct, smul_eq_mul, evalTrack_column _ hl, diff]
  rw [telescope (Nat.le_of_lt_succ i.isLt)]
  ring
private lemma dyPow (l : ℕ) : H.D (y^l) = (l:ℂ) * H.w * y^l := by
  have : H.D y = H.w * y := (eq_div_iff H.y_ne).mp H.w_eq |>.symm
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, H.D.leibniz, ih, this, smul_eq_mul, smul_eq_mul, Nat.cast_succ]
    ring
private lemma dDot {ι' : Type*} [Fintype ι'] (u : ι' → ℂ) (v : ι' → ℤ) :
    (H.D ∘ u) ⬝ᵥ (fun p => (v p : ℂ)) = H.D (u ⬝ᵥ (fun p => (v p : ℂ))) := by
  simp [dotProduct, H.D.leibniz, mul_comm]
lemma ev_matB {l : ℕ} (hl : l ≤ N) (t : ℂ)
    (i : Fin H.e) (m : Mon (Coord ι ν) J) :
    ((H.ev t) ᵥ* ((H.matB J N l).map (Int.castRingHom ℂ))) (i,m) =
      y^l * (t ^ i.val *
        ((t^(H.e+1) - (l:ℂ) * t) * evalVec J x m - H.D (evalVec J x m))) := by
  rw [ev, row_matB, sub_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul, dDot, evalTrack_column _ hl, Fin.val_zero,
    pow_zero, mul_one]
  rw [H.D.leibniz, dyPow, smul_eq_mul, smul_eq_mul]
  ring
lemma linearIndependent_scale {ι' : Type*} {v : ι' → ℂ}
    (h : LinearIndependent ℚ v) {c : ℂ} (hc : c ≠ 0) :
    LinearIndependent ℚ (c • v) :=
  h.map' (LinearMap.mulLeft ℚ c) (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hc))
lemma linearIndependent_evalTrack :
    LinearIndependent ℚ (H.evalTrack (J := J) (N := N)) := by
  unfold evalTrack
  refine linearIndependent_scale ?_ (inv_ne_zero (pow_ne_zero _ H.d_ne))
  have hmem : (aeval x (R:=ℚ)).range ≤ (argField x).toSubalgebra := by
    rw [aeval_range]
    exact Algebra.adjoin_le (IntermediateField.subset_adjoin ..)
  rw [Fintype.linearIndependent_iff]
  rintro c hc ⟨r,m⟩
  let p r := fromCoeffs (fun m => c (r,m))
  let b (r : Fin H.e) : argField x := ⟨aeval x (p r), hmem ⟨_, rfl⟩⟩
  have hb : b r = 0 := by
    apply Fintype.linearIndependent_iff.mp H.linearIndependent
    rw [← hc, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    change aeval x (p i) * H.wpowers i = _
    rw [show p i = fromCoeffs _ from rfl, aeval_fromCoeffs, dotProduct, Finset.sum_mul]
    simp only [Algebra.smul_def, probe]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hz : p r = 0 := H.indep (by rw [map_zero]; exact congrArg Subtype.val hb)
  unfold p at hz
  simpa using congrArg (fun p => coeffVec _ p m) hz
private lemma triangular {α β : Type*} [Fintype α] [Fintype β]
    {v : β → ℂ} (hv : LinearIndependent ℚ v)
    (P : α × β → Polynomial ℂ) (n : α → ℕ) (inj : Function.Injective n)
    (hc : ∀ a b, (P (a,b)).coeff (n a) = v b)
    (hz : ∀ a b m, n a < m → (P (a,b)).coeff m = 0) :
    LinearIndependent ℚ P := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c h p
  by_contra hp
  let s := Finset.univ.filter fun q => c q ≠ 0
  obtain ⟨⟨a,b⟩, hmem, hmax⟩ :=
    s.exists_max_image (fun q => n q.1) ⟨p, by simpa [s]⟩
  apply (Finset.mem_filter.mp hmem).2
  refine Fintype.linearIndependent_iff.mp hv (fun b => c (a,b)) ?_ b
  have eqn := congrArg (fun f : Polynomial ℂ => f.coeff (n a)) h
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_smul, Polynomial.coeff_zero] at eqn
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)] at eqn
  · simpa only [hc] using eqn
  · intro a' _ hne
    apply Finset.sum_eq_zero
    intro b' _
    by_cases h' : c (a',b') = 0
    · rw [h', zero_smul]
    · rw [hz _ _ _ (lt_of_le_of_ne (hmax (a',b') (by simpa [s])) (inj.ne hne)), smul_zero]
private lemma specializeIndependent {α : Type*} [Fintype α]
    {P : α → Polynomial ℂ} (hp : LinearIndependent ℚ P)
    {s : Set ℂ} (hs : ¬ s.Countable) :
    ∃ t ∈ s, LinearIndependent ℚ (fun i => (P i).eval t) := by
  classical
  let S := ⋃ c : {c : α → ℚ // c ≠ 0}, {t | (∑ i, c.val i • P i).IsRoot t}
  have hS : S.Countable := Set.countable_iUnion fun c =>
    (Polynomial.finite_setOfPred_isRoot (fun h => c.property
      (funext (Fintype.linearIndependent_iff.mp hp c.val h)))).countable
  obtain ⟨t,ht,h⟩ := Set.not_subset.mp (fun h => hs (hS.mono h))
  refine ⟨t, ht, Fintype.linearIndependent_iff.mpr ?_⟩
  intro c hc i
  by_contra hn
  apply h
  apply Set.mem_iUnion.mpr
  refine ⟨⟨c, fun hz => hn (congrFun hz i)⟩, ?_⟩
  change Polynomial.evalRingHom t (∑ i, c i • P i) = 0
  simp only [map_sum, map_rat_smul]
  exact hc
lemma exists_ev (J N : ℕ) {s : Set ℂ} (hs : ¬ s.Countable) :
    ∃ t ∈ s, LinearIndependent ℚ (H.ev (J:=J) (N:=N) t) := by
  let n : Option (Fin H.e ⊕ Fin H.e) → ℕ :=
    fun o => o.elim 0 (Sum.elim (fun j => j.val+1) (fun j => H.e+1+j.val))
  let P : H.Space J N → Polynomial ℂ :=
    fun ap =>
      Polynomial.monomial (n ap.1) (H.evalTrack ap.2) -
      H.tagRow 0
        (fun j p => Polynomial.monomial j.val (H.w * H.evalTrack p))
        (fun j p => Polynomial.monomial j.val (H.D (H.evalTrack p))) ap
  have hp : LinearIndependent ℚ P := by
    apply triangular H.linearIndependent_evalTrack P n
    · rintro (_|j|j) (_|k|k) <;> simp [n] <;> omega
    · rintro (_|j|j) p <;> simp [P, n, tagRow, Polynomial.coeff_monomial]
    · rintro (_|j|j) p m h <;> simp [n] at h <;>
        simp [P, n, tagRow, Polynomial.coeff_monomial, Polynomial.coeff_C, h.ne] <;> omega
  obtain ⟨t,ht,h⟩ := specializeIndependent hp hs
  have he : H.ev t = fun i => (P i).eval t := by
    funext i
    rcases i with ⟨(_|j|j),p⟩ <;>
      simp [ev, P, n, tagRow, Polynomial.eval_monomial] <;> ring
  exact ⟨t,ht,he.symm ▸ h⟩
end OAI361461.Exponential.Displacement.Witness
end
end
end
section
section
noncomputable section
namespace OAI361461.Exponential.Displacement.Witness
open Matrix MvPolynomial PolyAction Probe Filter
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
variable {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
variable (H : Witness G x y) {J N : ℕ}
abbrev Island := Option (Fin (2*H.e))
abbrev Lane (i : H.Island) := Fin (i.elim (H.e+1) (fun _ => H.e))
abbrev Key (_H : Witness G x y) (J : ℕ) := Mon (Coord ι ν) J
abbrev Arg (J : ℕ) (i : H.Island) := H.Lane i × H.Key J
structure Schedule where
  s : ℕ
  b : ℕ
  L : ℕ
  stride : ℕ
  [nz_s : NeZero s]
  [nz_b : NeZero b]
  [nz_L : NeZero L]
  [nz_stride : NeZero stride]
  J : ℕ
  N : ℕ
  le : L * stride + 2*H.e ≤ N
def mat (J N l : ℕ) (i : H.Island) : Matrix (H.Space J N) (H.Arg J i) ℤ :=
  match i with
  | none => H.matA J N l
  | some _ => H.matB J N l
variable {H}
namespace Schedule
noncomputable instance _inst_e4eb_nz_s_1 : ∀ {ι ν : Type} [inst : Fintype.{0} ι] [inst_1 : DecidableEq.{1} ι] [inst_2 : Fintype.{0} ν] {G : Subgroup.{0} (Matrix.GeneralLinearGroup.{0, 0} ι ℂ)} {x : OAI361461.Exponential.Displacement.Coord.{0, 0} ι ν → ℂ} {y : ℂ} {H : OAI361461.Exponential.Displacement.Witness G x y} (self : H.Schedule), NeZero.{0} self.s := @_root_.OAI361461.Exponential.Displacement.Witness.Schedule.nz_s
noncomputable instance _inst_e4eb_nz_b_2 : ∀ {ι ν : Type} [inst : Fintype.{0} ι] [inst_1 : DecidableEq.{1} ι] [inst_2 : Fintype.{0} ν] {G : Subgroup.{0} (Matrix.GeneralLinearGroup.{0, 0} ι ℂ)} {x : OAI361461.Exponential.Displacement.Coord.{0, 0} ι ν → ℂ} {y : ℂ} {H : OAI361461.Exponential.Displacement.Witness G x y} (self : H.Schedule), NeZero.{0} self.b := @_root_.OAI361461.Exponential.Displacement.Witness.Schedule.nz_b
noncomputable instance _inst_e4eb_nz_L_3 : ∀ {ι ν : Type} [inst : Fintype.{0} ι] [inst_1 : DecidableEq.{1} ι] [inst_2 : Fintype.{0} ν] {G : Subgroup.{0} (Matrix.GeneralLinearGroup.{0, 0} ι ℂ)} {x : OAI361461.Exponential.Displacement.Coord.{0, 0} ι ν → ℂ} {y : ℂ} {H : OAI361461.Exponential.Displacement.Witness G x y} (self : H.Schedule), NeZero.{0} self.L := @_root_.OAI361461.Exponential.Displacement.Witness.Schedule.nz_L
noncomputable instance _inst_e4eb_nz_stride_4 : ∀ {ι ν : Type} [inst : Fintype.{0} ι] [inst_1 : DecidableEq.{1} ι] [inst_2 : Fintype.{0} ν] {G : Subgroup.{0} (Matrix.GeneralLinearGroup.{0, 0} ι ℂ)} {x : OAI361461.Exponential.Displacement.Coord.{0, 0} ι ν → ℂ} {y : ℂ} {H : OAI361461.Exponential.Displacement.Witness G x y} (self : H.Schedule), NeZero.{0} self.stride := @_root_.OAI361461.Exponential.Displacement.Witness.Schedule.nz_stride
variable (S : H.Schedule)
def time (i : H.Island) (k : Fin S.L) : ℕ :=
  k.val * S.stride + i.elim 0 (fun a => a.val + 1)
lemma time_le (i : H.Island) (k : Fin S.L) : S.time i k ≤ S.N := by
  apply le_trans _ S.le
  unfold time
  apply Nat.add_le_add (Nat.mul_le_mul_right _ k.isLt.le)
  cases i with
  | none => exact Nat.zero_le _
  | some a => exact a.isLt
lemma time_some (a : Fin (2*H.e)) (k : Fin S.L) :
    S.time (some a) k = (S.time none k + 1) + a.val := by
  simp [time]; omega
abbrev board [DecidableEq ν] : Board where
  s := S.s
  b := S.b
  n := 1
  m := 1
  U := 1
  L := S.L
  stride := S.stride
  ib := 2*H.e
  r := 1
  c := 1
  I := H.Arg S.J
  W := H.Space S.J S.N
  M := H.Key S.J
  T i k := H.mat S.J S.N (S.time i k) i
  nz_ib := ⟨(Nat.mul_pos (by decide) H.e_pos).ne'⟩
  neI i := by
    have hl : 0 < i.elim (H.e+1) (fun _ => H.e) := by
      cases i
      · exact Nat.zero_lt_succ _
      · exact H.e_pos
    exact ⟨⟨⟨0,hl⟩,0⟩⟩
end Schedule
variable (H)
section Height
open scoped MvPolynomialNorm
private lemma column_bound {B : ℝ} (hb : 0 ≤ B)
    (hd : ‖H.d‖ ≤ B)
    (hc : ∀ i, ∑ j, ‖H.c i j‖ ≤ B)
    (hs : ∀ i j, ‖H.seed i j‖ ≤ B)
    {l : ℕ} (hl : l ≤ N) (i : Fin (H.e+1)) (m : H.Key J) (p : H.Track J N) :
    ‖H.column N l i m p‖ ≤ B ^ (N+1) := by
  have hrun (k : ℕ) (r : Fin H.e) :
      ‖((H.c ^ k) *ᵥ H.seed i) r‖ ≤ B ^ (k+1) := by
    induction k generalizing r with
    | zero => simpa using hs i r
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, pow_succ' B]
      apply le_trans _ (mul_le_mul_of_nonneg_right (hc r) (by positivity))
      rw [Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (ih j) (norm_nonneg _)))
  rw [column, coeffVec_apply, runP]
  refine (MvPolynomial.norm_coeff_le ..).trans ((norm_mul_le ..).trans ?_)
  rw [norm_monomial, norm_one, one_mul, show N+1 = (N-l)+(l+1) by omega, pow_add]
  exact (norm_mul_le ..).trans (mul_le_mul
    ((norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) hd _))
    (hrun _ _) (norm_nonneg _) (by positivity))
private lemma mat_bound_of_column {B : ℝ} (hb : 0 ≤ B) (l : ℕ)
    (h : ∀ i (m : H.Key J) p, ‖H.column N l i m p‖ ≤ B)
    (i : H.Island) (w : H.Space J N) (j : H.Arg J i) :
    ‖H.mat J N l i w j‖ ≤ ((l:ℝ)+1) * B := by
  have h0 : ‖(0:ℤ)‖ ≤ ((l:ℝ)+1) * B := by rw [norm_zero]; positivity
  have hle : B ≤ ((l:ℝ)+1) * B := le_mul_of_one_le_left hb (by simp)
  cases i with
  | none =>
    change ‖H.matA J N l w j‖ ≤ _
    rcases w with ⟨(_|r|r),p⟩
    · exact (h _ _ _).trans hle
    · change ‖(if r.val < j.1.val then H.column N l (H.diff j.1 r) j.2 else 0) p‖ ≤ _
      split
      · exact (h _ _ _).trans hle
      · exact h0
    · exact h0
  | some a =>
    change ‖H.matB J N l w j‖ ≤ _
    rcases w with ⟨(_|r|r),p⟩
    · exact h0
    · let a' : Fin H.e := j.1
      change ‖Pi.single (M := fun _ : Fin H.e => H.Track J N → ℤ)
        a' ((-(l : ℤ)) • H.column N l 0 j.2) r p‖ ≤ _
      erw [Pi.single_apply]
      split
      · rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_neg, Int.norm_natCast]
        exact mul_le_mul (by simp) (h _ _ _) (norm_nonneg _) (by positivity)
      · exact h0
    · let a' : Fin H.e := j.1
      change ‖Pi.single (M := fun _ : Fin H.e => H.Track J N → ℤ) a' (H.column N l 0 j.2) r p‖ ≤ _
      erw [Pi.single_apply]
      split
      · exact (h _ _ _).trans hle
      · exact h0
lemma exists_mat_bound :
    ∃ A : ℕ, ∀ J N l, l ≤ N → ∀ i w j,
      |(H.mat J N l i w j : ℝ)| ≤ Real.exp (↑((N+1)*A) : ℝ) := by
  obtain ⟨c,hc⟩ := (Set.finite_range (fun i => ∑ j, ‖H.c i j‖)).bddAbove
  obtain ⟨s,hs⟩ := (Set.finite_range (fun ij : Fin (H.e+1) × Fin H.e => ‖H.seed ij.1 ij.2‖)).bddAbove
  obtain ⟨a,ha⟩ := exists_nat_ge (max ‖H.d‖ (max c s))
  have hb := ha.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  use 1+a
  intro J N l hl i w j
  rw [← Int.norm_eq_abs]
  refine (H.mat_bound_of_column (by positivity) l
    (H.column_bound (Real.exp_pos a).le ((le_max_left ..).trans hb)
      (fun i => (hc ⟨i,rfl⟩).trans ((le_max_of_le_right (le_max_left ..)).trans hb))
      (fun i j => (hs ⟨(i,j),rfl⟩).trans ((le_max_of_le_right (le_max_right ..)).trans hb))
      hl) i w j).trans ?_
  · rw [mul_add, mul_one, Nat.cast_add, Nat.cast_mul, Real.exp_add, Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (Real.add_one_le_exp l).trans
      (Real.exp_le_exp.mpr (by exact_mod_cast Nat.le_succ_of_le hl))
end Height
private lemma choose_diff (n k b : ℕ) :
    (n+1) * ((n+b).choose k - n.choose k) ≤ (n+b).choose k * k * b := by
  cases k with
  | zero => simp
  | succ k =>
    induction b with
    | zero => simp
    | succ b ih =>
      rw [← Nat.add_assoc, mul_add _ b 1, mul_one, add_comm (_ * b)]
      have h : (n+b+1).choose (k+1) - n.choose (k+1) =
          (n+b).choose k + ((n+b).choose (k+1) - n.choose (k+1)) := by
        rw [Nat.choose_succ_succ, Nat.add_sub_assoc]
        exact Nat.choose_le_choose _ (Nat.le_add_right ..)
      rw [h, mul_add]
      apply Nat.add_le_add
      · rw [← Nat.add_one_mul_choose_eq]
        exact Nat.mul_le_mul_right _ (by omega)
      · exact ih.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.choose_le_choose _ (Nat.le_succ _))))
private lemma choose_gap {n k b c : ℕ} (h : k * b * (c+1) ≤ n+1) :
    ((n+b).choose k - n.choose k) * c ≤ n.choose k := by
  have h1 : ((n+b).choose k - n.choose k) * (c+1) ≤ (n+b).choose k := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    rw [← mul_assoc]
    refine (Nat.mul_le_mul_right _ (choose_diff n k b)).trans ?_
    rw [mul_assoc _ k b, mul_assoc]
    exact (Nat.mul_le_mul_left _ h).trans_eq (mul_comm ..)
  rw [mul_add, mul_one] at h1
  omega
def Grows (f : ℕ → ℕ) : Prop := ∃ A : ℕ, ∀ᶠ s in atTop, f s ≤ s^A
namespace Grows
lemma const (c : ℕ) : Grows (fun _ => c) :=
  ⟨1, (eventually_ge_atTop c).mono (by simp)⟩
lemma base : Grows (fun s => s) := ⟨1, by simp⟩
variable {f g : ℕ → ℕ}
lemma mono (hf : Grows f) (h : ∀ s, g s ≤ f s) : Grows g :=
  let ⟨A,hf⟩ := hf
  ⟨A,hf.mono fun s => le_trans (h s)⟩
lemma max' (hf : Grows f) (hg : Grows g) : Grows (fun s => max (f s) (g s)) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  use max a b
  filter_upwards [ha,hb,eventually_ge_atTop 1] with s hs ht hp
  exact max_le (hs.trans (Nat.pow_le_pow_right hp (le_max_left ..)))
    (ht.trans (Nat.pow_le_pow_right hp (le_max_right ..)))
lemma mul (hf : Grows f) (hg : Grows g) : Grows (fun s => f s * g s) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  use a+b
  filter_upwards [ha,hb] with s hs ht
  rw [pow_add]
  exact Nat.mul_le_mul hs ht
lemma add (hf : Grows f) (hg : Grows g) : Grows (fun s => f s + g s) :=
  ((const 2).mul (hf.max' hg)).mono (by intro s; omega)
lemma pow (hf : Grows f) (k : ℕ) : Grows (fun s => f s ^ k) := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf
lemma cardMon (hf : Grows f) (σ : Type) [Fintype σ] :
    Grows (fun s => Fintype.card (Mon σ (f s))) :=
  ((hf.add (const 1)).pow (Fintype.card σ)).mono fun _ => Mon.card_le ..
end Grows
private lemma pow_lt_exp (C : ℕ) : ∀ᶠ s : ℕ in atTop, ((s ^ C : ℕ) : ℝ) < Real.exp s := by
  have h := (Real.tendsto_exp_div_pow_atTop C).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_gt_atTop 1), eventually_gt_atTop 0] with s hs hp
  rw [Function.comp_apply, lt_div_iff₀ (by positivity), one_mul] at hs
  rwa [Nat.cast_pow]
variable [DecidableEq ν]
abbrev dim (_H : Witness G x y) (J : ℕ) := Fintype.card (Mon (Coord ι ν) J)
private lemma boardModel (S : H.Schedule) (C : ℕ)
    (he : H.e ≤ C)
    (hL : S.L = S.board.s ^ 100000000) (hl : S.L ≤ S.b)
    (hs : 10^1000 ≤ S.stride) (hs' : S.stride ≤ S.b) (hb : S.b ≤ S.s ^ C)
    (hg : Fintype.card (Coord ι ν) * ((S.N+1)*H.dBase) * (S.s^100 + 1) ≤ S.J)
    (hw : (2*H.e^2+H.e) * H.dim (H.deg S.J S.N) ≤ S.b)
    (ht : ∀ l ≤ S.N, ∀ i w j, |(H.mat S.J S.N l i w j : ℝ)| ≤ Real.exp S.b) :
    S.board.Model C H.e (H.dim S.J) (H.dim (H.deg S.J S.N)) := by
  have hc : Nat.card S.board.W = (2*H.e^2+H.e) * H.dim (H.deg S.J S.N) := by
    change Nat.card (H.Space S.J S.N) = _
    simp [Space, Track, Nat.card_eq_fintype_card, dim]
    ring
  refine {
    e_pos := H.e_pos
    e_le := he
    d_le := ?_
    d_gap := ?_
    b_low := hL.ge.trans hl
    b_high := hb
    L_eq := hL
    stride_low := hs
    stride_high := hs'
    ib_eq := rfl
    card_M := Nat.card_eq_fintype_card
    card_W := hc
    card_A := ?_
    card_B := ?_
    width := hc.le.trans hw
    T_le := fun i k => ht _ (S.time_le i k) i
  }
  · unfold dim deg
    rw [Mon.card, Mon.card]
    exact Nat.choose_le_choose _ (by omega)
  · unfold dim deg
    rw [Mon.card, Mon.card, add_right_comm S.J]
    exact choose_gap (hg.trans (by omega))
  · change Nat.card (H.ArgA _) = _
    simp [ArgA, Nat.card_eq_fintype_card, dim]
  · intro i
    change Nat.card (H.ArgB _) = _
    simp [ArgB, Nat.card_eq_fintype_card, dim]
private lemma exists_schedule_aux (stride : ℕ) (hp : 0 < stride) (hs : 10^1000 ≤ stride)
    (L : ℕ → ℕ) (hl : Grows L) (hLp : ∀ s, 0 < s → 0 < L s)
    (hL : ∀ s, L s = s ^ 100000000)
    (D : ℕ) (r : ℕ → ℕ) (hr : ∀ f, Grows f → Grows (fun s => r (f s))) :
    ∃ C, D ≤ C ∧ ∀ᶠ s in atTop, ∃ S : H.Schedule,
      S.board.s = s ∧ S.board.Model C H.e (H.dim S.J) (H.dim (H.deg S.J S.N)) ∧
      r S.J ≤ S.b ∧ (S.b:ℝ) < Real.exp s := by
  obtain ⟨A,ha⟩ := H.exists_mat_bound
  let N s := L s * stride + 2*H.e
  let delta s := (N s + 1) * H.dBase
  let J s := Fintype.card (Coord ι ν) * delta s * (s ^ 100 + 1)
  let width s := (2*H.e^2+H.e) * H.dim (H.deg (J s) (N s))
  have hn : Grows N := (hl.mul (.const _)).add (.const _)
  have hd : Grows delta := (hn.add (.const _)).mul (.const _)
  have hj : Grows J :=
    ((Grows.const _).mul hd).mul ((Grows.base.pow _).add (.const _))
  have hw : Grows width :=
    (Grows.const _).mul ((hj.add hd).cardMon (Coord ι ν))
  obtain ⟨a,hbudget⟩ :=
    (hl.max' (.const stride)).max' (((hn.add (.const 1)).mul (.const A)).max'
      (hw.max' (hr J hj)))
  let C := max a (max D H.e)
  refine ⟨C, le_max_of_le_right (le_max_left ..), ?_⟩
  filter_upwards [hbudget, eventually_gt_atTop 0, pow_lt_exp a] with s hbud sp hbin
  simp only [max_le_iff] at hbud
  obtain ⟨⟨hbl,hbs⟩,hbA,hbw,hbr⟩ := hbud
  let S : H.Schedule := {
    s := s
    b := s^a
    L := L s
    stride := stride
    nz_s := ⟨sp.ne'⟩
    nz_b := ⟨(pow_pos sp a).ne'⟩
    nz_L := ⟨(hLp _ sp).ne'⟩
    nz_stride := ⟨hp.ne'⟩
    J := J s
    N := N s
    le := le_rfl
  }
  refine ⟨S,rfl,?_,hbr,hbin⟩
  apply H.boardModel S C (le_max_of_le_right (le_max_right ..)) (hL S.board.s) hbl hs hbs
    (Nat.pow_le_pow_right sp (le_max_left ..)) le_rfl hbw
  intro l hl i w j
  exact (ha _ _ _ hl i w j).trans
    (Real.exp_le_exp.mpr (Nat.cast_le.mpr hbA))
lemma exists_schedule (D : ℕ) (r : ℕ → ℕ)
    (hr : ∀ f, Grows f → Grows (fun s => r (f s))) :
    ∃ C, D ≤ C ∧ ∀ᶠ s in atTop, ∃ S : H.Schedule,
      S.board.s = s ∧ S.board.Model C H.e (H.dim S.J) (H.dim (H.deg S.J S.N)) ∧
      r S.J ≤ S.b ∧ (S.b:ℝ) < Real.exp s :=
  H.exists_schedule_aux (10^1000) (pow_pos (by decide) _) le_rfl
    (fun s => s ^ 100000000) (Grows.base.pow _) (fun _ hs => pow_pos hs _) (fun _ => rfl)
    D r hr
end OAI361461.Exponential.Displacement.Witness
end
end
end
section
section
noncomputable section
namespace OAI361461.Exponential.Displacement.Witness
open Matrix MvPolynomial PolyAction Lens Arith Drive Groups Filter
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
variable {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
variable (H : Witness G x y) {J N : ℕ}
section
variable (D : Derivation ℚ ℂ ℂ)
private def Jet (P : MvPolynomial Unit ℂ) (z : ℂ) : Prop :=
  constantCoeff P = z ∧ constantCoeff (pderiv () P) = D z
private lemma jet_mul {P Q : MvPolynomial Unit ℂ} {z w : ℂ} (hP : Jet D P z)
    (hQ : Jet D Q w) : Jet D (P * Q) (z * w) := by
  simp [Jet, hP.1, hP.2, hQ.1, hQ.2, Derivation.leibniz]
private lemma jet_monoEval {τ : Type} {p : τ → MvPolynomial Unit ℂ} {z : τ → ℂ}
    (hp : ∀ i, Jet D (p i) (z i)) (m : τ →₀ ℕ) :
    Jet D (monoEval m p) (monoEval m z) := by
  induction m using Finsupp.induction_linear with
  | zero => simp [Jet]
  | add _ _ i j => rw [monoEval_add, monoEval_add]; exact jet_mul D i j
  | single a b =>
    rw [monoEval_single, monoEval_single]
    induction b with
    | zero => simp [Jet]
    | succ b i => rw [pow_succ, pow_succ]; exact jet_mul D i (hp _)
private lemma derivative_mem {τ : Type} [Fintype τ] {F : IntermediateField ℚ ℂ}
    (z : τ → ℂ) (v : Mon τ J → ℂ)
    (h : ∀ t ∈ F, evalVec J (z + t • (D ∘ z)) ⬝ᵥ v ∈ F) :
    (D ∘ evalVec J z) ⬝ᵥ v ∈ F := by
  let p : τ → MvPolynomial Unit ℂ := fun i => C (z i) + X () * C (D (z i))
  have hp (i) : Jet D (p i) (z i) := by simp [Jet, p]
  let P := ∑ m, C (v m) * evalVec J p m
  rw [dotProduct_comm]
  have : v ⬝ᵥ (D ∘ evalVec J z) = coeff (Finsupp.single () 1) P := by
    refine (Finset.sum_congr rfl ?_).trans (coeff_sum ..).symm
    intro m _
    have := (jet_monoEval D hp m.val).2
    rw [constantCoeff_eq, coeff_pderiv] at this
    rw [coeff_C_mul]
    congr 1
    simpa [evalVec_eq] using this.symm
  rw [this]
  apply coeff_mem_of_eval_mem F.toSubmodule
  intro x
  let r := algebraMap ℚ ℂ ∘ x
  have e : (fun i => eval r (p i)) = z + r () • (D ∘ z) := by funext; simp [p]
  specialize h (r ()) (F.algebraMap_mem _)
  change eval r P ∈ F
  simp only [P, _root_.map_sum, _root_.map_mul, eval_C, map_evalVec, e]
  rwa [dotProduct_comm] at h
end
private lemma segment {F : IntermediateField ℚ ℂ} {a b t : ℂ}
    (hy : y = a * b) (ha : a ∈ F) (ht : t ∈ F)
    (i : H.Island) (p : H.Lane i) {l : ℕ} (hl : l ≤ N) :
    ∃ v : H.Key J → ℂ,
      (fun m => (H.ev t ᵥ* (H.mat J N l i).map (Int.castRingHom ℂ)) (p, m)) =
        b ^ l • v ∧
      ∀ u, evalVec J x ⬝ᵥ u ∈ F → (H.D ∘ evalVec J x) ⬝ᵥ u ∈ F → v ⬝ᵥ u ∈ F := by
  have hyp : y ^ l = b ^ l * a ^ l := by rw [hy, mul_pow, mul_comm]
  have h := F.mul_mem (pow_mem ha l) (pow_mem ht p.val)
  cases i with
  | none =>
    refine ⟨(a ^ l * t ^ p.val) • evalVec J x, ?_, ?_⟩
    · funext m
      refine (H.ev_matA hl t p m).trans ?_
      rw [hyp]
      simp [mul_assoc]
    · intro u hu _
      rw [smul_dotProduct]
      exact F.mul_mem h hu
  | some i =>
    refine ⟨(a ^ l * t ^ p.val) • ((t^(H.e+1) - (l:ℂ)*t) • evalVec J x -
      H.D ∘ evalVec J x), ?_, ?_⟩
    · funext m
      refine (H.ev_matB hl t p m).trans ?_
      rw [hyp]
      simp [mul_assoc]
    · intro u hu hu'
      rw [smul_dotProduct, sub_dotProduct, smul_dotProduct]
      exact F.mul_mem h (F.sub_mem (F.mul_mem (F.sub_mem (pow_mem ht _)
        (F.mul_mem (F.natCast_mem _) ht)) hu) hu')
private lemma derivative_translate {F : IntermediateField ℚ ℂ}
    (P : Matrix ι ι ℂ) (z : Coord ι ν → ℂ) (hz : ∀ i, z i ∈ F) (hx : x = translate z P)
    (v : Mon (Coord ι ν) J → ℂ)
    (h : ∀ w, (∀ i, w i ∈ F) → evalVec J (translate w P) ⬝ᵥ v ∈ F) :
    (H.D ∘ evalVec J x) ⬝ᵥ v ∈ F := by
  apply derivative_mem
  intro t ht
  let u := H.L.map (Int.castRingHom ℂ) *ᵥ z
  have : x + t • (H.D ∘ x) = translate (z + t • u) P := by
    have e : H.D ∘ x = translate u P :=
      H.D_x.trans ((congrArg ((H.L.map (Int.castRingHom ℂ)).mulVec) hx).trans (H.equivariance _ _))
    refine (congrArg₂ (fun v w => v + t • w) hx e).trans (coord_ext ?_ (fun _ => rfl))
    change block z * P + t • (block u * P) = (block z + t • block u) * P
    rw [Matrix.add_mul, Matrix.smul_mul]
  rw [this]
  exact h _ (fun _ => F.add_mem (hz _) (F.mul_mem ht (F.sum_mem (fun _ _ =>
    F.mul_mem (F.intCast_mem _) (hz _)))))
open Amp
variable [DecidableEq ν] {κ : Type} [Fintype κ] [DecidableEq κ]
variable {F K : IntermediateField ℚ ℂ} {σ : Scale}
private def SmallPair (F : IntermediateField ℚ ℂ) (Q : Pair ι ℂ) :=
  Q.d ∈ F ∧ ∀ i j, Q.N i j ∈ F
private def Samples (F : IntermediateField ℚ ℂ) (P : GL ι ℂ) (M : GL κ ℂ) (c : ℂ)
    (B : Pair ι (MvPolynomial κ ℤ)) : Prop :=
  ∀ r : κ → ℚ, ∃ Q, SmallPair F Q ∧ Along P c
    (B.map (beval ((M⁻¹).val *ᵥ (algebraMap ℚ ℂ ∘ r)))) Q
variable {P : GL ι ℂ} {M : GL κ ℂ} {c : ℂ} {B : Pair ι (MvPolynomial κ ℤ)}
omit [DecidableEq ι] [DecidableEq ν] in
private lemma signature_mem {Q : Pair ι ℂ} (h : SmallPair F Q)
    (z : Coord ι ν → ℂ) (hz : ∀ i, z i ∈ F) (m : Mon (Coord ι ν) J) :
    signature Q z m ∈ F := by
  have hi : ∀ i, input Q z i ∈ F := by
    rintro (⟨i,j⟩|i)
    · exact F.sum_mem (fun _ _ => F.mul_mem (hz _) (h.2 _ _))
    · exact F.mul_mem h.1 (hz _)
  rw [signature, evalVec_prod]
  exact F.mul_mem (pow_mem h.1 _) (prod_mem (fun _ _ => pow_mem (hi _) _))
private def response (B : Pair ι (MvPolynomial κ ℤ)) (M : GL κ ℂ) (c : ℂ)
    (m : Mon (Coord ι ν) J) :
    Matrix (Mon (Coord ι ν) J) (Mon κ (order ν B J)) ℂ :=
  c ^ J • ((carrier B m).map (Int.castRingHom ℂ) *
    affMat (order ν B J) (M⁻¹).val 0)
private lemma response_small (h : Samples F P M c B) (m : Mon (Coord ι ν) J)
    (z : Coord ι ν → ℂ) (hz : ∀ i, z i ∈ F) (n) :
    (evalVec J (translate z P.val) ᵥ* response B M c m) n ∈ F := by
  apply mem_of_sum_evalVec_mem F.toSubmodule
  intro r
  simp only [Algebra.smul_def, map_evalVec]
  change evalVec _ (algebraMap ℚ ℂ ∘ r) ⬝ᵥ (evalVec J _ ᵥ* response B M c m) ∈ F
  obtain ⟨Q, hs, ha⟩ := h r
  rw [dotProduct_comm, response, vecMul_smul, smul_dotProduct, smul_eq_mul,
    ← vecMul_vecMul, ← dotProduct_mulVec, affMat_mulVec_evalVec_linear, carrier_signature,
    ← signature_along ha]
  exact signature_mem hs z hz m
private lemma response_mul (m : Mon (Coord ι ν) J) :
    response B M c m * affMat (order ν B J) M.val 0 =
      c ^ J • (carrier B m).map (Int.castRingHom ℂ) := by
  rw [response, Matrix.smul_mul, Matrix.mul_assoc, ← affMat_mul_linear, Units.inv_mul,
    affMat_one, Matrix.mul_one]
private lemma response_law (h : Samples F P M c B)
    {a b t : ℂ} (z : Coord ι ν → ℂ) (hz : ∀ i, z i ∈ F)
    (hx : x = translate z P.val) (hy : y = a * b) (ha : a ∈ F) (ht : t ∈ F)
    (i : H.Island) {l : ℕ} (hl : l ≤ N) (j : H.Arg J i) :
    ∃ u, (∀ n, u n ∈ F) ∧ b ^ l • (u ᵥ* affMat (order ν B J) M.val 0) =
      ((c ^ J • H.ev t) ᵥ* (H.mat J N l i).map (Int.castRingHom ℂ)) ᵥ*
        (Amp.lift B j).map (Int.castRingHom ℂ) := by
  obtain ⟨v, hv, hv'⟩ := H.segment (J := J) hy ha ht i j.1 hl
  refine ⟨v ᵥ* response B M c j.2, fun n => ?_, ?_⟩
  · let u := fun i => response B M c j.2 i n
    have hs (w : Coord ι ν → ℂ) (hw : ∀ i, w i ∈ F) :
        evalVec J (translate w P.val) ⬝ᵥ u ∈ F := response_small h _ w hw n
    have hx' : evalVec J x ⬝ᵥ u ∈ F := (congrArg (evalVec J) hx).symm ▸ hs z hz
    exact hv' u hx' (H.derivative_translate _ z hz hx _ hs)
  · rw [vecMul_vecMul, response_mul, vecMul_smul, smul_vecMul, smul_vecMul, lift_vecMul, hv,
      smul_vecMul, smul_comm]
variable {focus : κ → ℤ}
private lemma samples_of_lens {I : Type*} {Y : RSys qbar I κ} {A : RSys qbar I ι}
    (σ : Scale) (L : LensAt Y A focus) :
    ∃ T : Set ℂ, T.Finite ∧ (∀ t ∈ T, t ∈ σ.S) ∧
      ∀ F : IntermediateField ℚ ℂ, (∀ t ∈ T, t ∈ F) → ∃ c : ℂ, c ≠ 0 ∧
        Samples F (GeneralLinearGroup.map σ.ι.toRingHom A.P)
          (GeneralLinearGroup.map σ.ι.toRingHom Y.P) c L.B := by
  let g := algebraMap qbar ℂ
  let p : Option (ι × ι) → MvPolynomial κ qbar :=
    fun i => i.elim L.R.d (fun ij => L.R.N ij.1 ij.2)
  refine ⟨g '' (⋃ i, ((p i).coeffs : Set qbar)), (Set.finite_iUnion
    (fun _ => Finset.finite_toSet _)).image _, ?_, ?_⟩
  · rintro _ ⟨_, _, rfl⟩
    exact σ.S.algebraMap_mem _
  intro F hF
  obtain ⟨c, hc, h⟩ := L.alongP
  refine ⟨σ.ι c, (map_ne_zero _).mpr hc, ?_⟩
  intro r
  let f := σ.ι.toRingHom
  let r' := algebraMap ℚ ℂ ∘ r
  have hr : f ∘ r' = r' := by ext; simp [r']
  specialize h ((Y.P⁻¹).val *ᵥ r')
  rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at h
  have ha := h.map f
  have e : f ∘ ((Y.P⁻¹).val *ᵥ r') =
      (GeneralLinearGroup.map f Y.P)⁻¹.val *ᵥ r' := by
    funext i
    change f (((Y.P⁻¹).val *ᵥ r') i) = (((Y.P⁻¹).val.map f) *ᵥ r') i
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, _root_.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.map_mul, Matrix.map_apply, show f (r' j) = r' j from congrFun hr j]
  rw [Pair.map_beval, e] at ha
  refine ⟨_, ?_, ha⟩
  have hm (i) : f (eval₂ g r' (p i)) ∈ F := by
    rw [eval₂_eq, _root_.map_sum]
    refine F.sum_mem (fun m hm => ?_)
    rw [_root_.map_mul, _root_.map_prod]
    refine F.mul_mem ?_ (prod_mem (fun j _ => ?_))
    · change σ.ι (algebraMap qbar ℂ _) ∈ _
      rw [σ.ι.commutes]
      exact hF _ ⟨_, Set.mem_iUnion.mpr ⟨i, coeff_mem_coeffs m (mem_support_iff.mp hm)⟩, rfl⟩
    · rw [_root_.map_pow, show f (r' j) = r' j from congrFun hr j]
      exact pow_mem (F.algebraMap_mem _) _
  exact ⟨hm none, fun i j => hm (some (i,j))⟩
def LightCoordination : Prop :=
  ∀ (σ : Scale) (β : qbar) (T : Set ℂ), T.Finite → (∀ t ∈ T, t ∈ σ.S) →
    ∃ K F : IntermediateField ℚ ℂ, NumberField K ∧ (β : ℂ) ∈ K ∧ ¬ (F : Set ℂ).Countable ∧
      (∀ t ∈ T, t ∈ F) ∧
      ∀ z ∈ F, ∃ v, σ.Light v ∧ σ.Rep v z ∧ ∀ᶠ r in σ.ultra, v r ∈ K
variable {H} {base : IntermediateField ℚ ℂ}
structure Kit (V : Vertex base κ) (focus : κ → ℤ)
    (B : Pair ι (MvPolynomial κ ℤ)) (K : IntermediateField ℚ ℂ) (S : H.Schedule) where
  σ : Scale
  β : qbar
  mem : (β : ℂ) ∈ K
  decks : ∃ c ≤ S.b, V.HasDecks False 1 c
  card : Nat.card κ ≤ S.b
  cardMon : Nat.card (Mon κ (order ν B S.J)) ≤ S.b
  bound : order ν B S.J ≤ S.b
  focus_le (r) : (focus r).natAbs ≤ S.b
  bound_lift (i : H.Island) (j a : H.Arg S.J i) (n) :
    |(Amp.lift B j a n : ℝ)| ≤ Real.exp S.b
  ev : H.Space S.J S.N → ℂ
  u : (i : H.Island) → Fin S.L → H.Arg S.J i → Mon κ (order ν B S.J) → ℂ
  indep : LinearIndependent ℚ ev
  light (i k j n) : ∃ v, σ.Light v ∧ σ.Rep v (u i k j n) ∧ ∀ᶠ r in σ.ultra, v r ∈ K
  law (i k j) :
    σ.ι (Complex.exp β) ^ S.time i k •
        (u i k j ᵥ* affMat (order ν B S.J) (V.P.val.map σ.ι) 0) =
      (ev ᵥ* (H.mat S.J S.N (S.time i k) i).map (Int.castRingHom ℂ)) ᵥ*
        (Amp.lift B j).map (Int.castRingHom ℂ)
variable {V : Vertex base κ}
def Kit.make [NumberField base] [NumberField K] {S : H.Schedule}
    (W : Kit V focus B K S) : Lift.Seed S.board where
  F := base
  K := K
  α := W.σ
  β := W.β
  ι := κ
  V := V
  d := order ν B S.J
  x := focus
  M _ := Amp.lift B
  ev := W.ev
  u := W.u
  β_mem := W.mem
  decks := W.decks
  card_ι := W.card
  card_Mon := W.cardMon
  d_le := W.bound
  x_le := W.focus_le
  M_le := W.bound_lift
  ev_indep := W.indep
  u_light := W.light
  law := W.law
lemma kit_exists (H : Witness G x y) (lc : LightCoordination) (hv : V.Ready False)
    {pr : Set Nat.Primes} {A : RSys qbar (↥pr × ↥(GK base)) ι}
    (L : LensAt (V.sys pr) A focus)
    (σ : Scale) (β : qbar) (z : Coord ι ν → ℂ) (hz : ∀ i, z i ∈ σ.S)
    (hx : x = translate z (A.P.val.map σ.ι))
    (a : ℂ) (ha : a ∈ σ.S) (hy : y = a * σ.ι (Complex.exp β)) :
    ∃ (K : IntermediateField ℚ ℂ) (r : ℕ → ℕ), NumberField K ∧
      (∀ f, Grows f → Grows (fun s => r (f s))) ∧
      ∀ S : H.Schedule, r S.J ≤ S.b → Nonempty (Kit V focus L.B K S) := by
  obtain ⟨T, hT, hTs, h⟩ := samples_of_lens σ L
  obtain ⟨K, F, hK, hm, hunc, hF, hl⟩ := lc σ β (insert a (T ∪ Set.range z))
    ((hT.union (Set.finite_range _)).insert _) (by
      rintro _ (rfl|ht|⟨_, rfl⟩)
      exacts [ha, hTs _ ht, hz _])
  obtain ⟨c, hc, hs⟩ := h F (fun _ ht => hF _ (.inr (.inl ht)))
  have hz' (i) : z i ∈ F := hF _ (.inr (.inr ⟨i, rfl⟩))
  have ha' : a ∈ F := hF _ (.inl rfl)
  obtain ⟨d, _, hd⟩ := hv 1
  obtain ⟨C, hC⟩ := lift_bound ν L.B
  obtain ⟨D, hD⟩ := (Set.finite_range (fun i => (focus i).natAbs)).bddAbove
  let o := order ν L.B
  refine ⟨K, fun J => max (max (max d (Nat.card κ)) (Fintype.card (Mon κ (o J))))
    (max (o J) (max D (J*C))), hK, ?_, ?_⟩
  · intro f hf
    have ho : Grows (fun s => o (f s)) := hf.mul (.const _)
    exact .max' (.max' (.const _) (ho.cardMon κ)) (ho.max' (.max' (.const _) (hf.mul (.const _))))
  intro S hb
  simp only [sup_le_iff] at hb
  obtain ⟨⟨⟨hd', hk'⟩, hn⟩, ho', hD', hC'⟩ := hb
  obtain ⟨t, ht, he⟩ := H.exists_ev S.J S.N hunc
  choose u hu hu' using fun i k => H.response_law (J := S.J) hs z hz' hx hy ha' ht i (S.time_le i k)
  refine ⟨⟨σ, β, hm, ⟨d, hd', hd⟩, hk', ?_, ho', ?_, ?_, _, u,
    linearIndependent_scale he (pow_ne_zero S.J hc),
    fun i k j n => hl _ (hu i k j n), hu'⟩⟩
  · rwa [Nat.card_eq_fintype_card]
  · exact fun _ => (hD (Set.mem_range_self _)).trans hD'
  · intro i j a n
    exact (hC j a n).trans (Real.exp_le_exp.mpr (by exact_mod_cast hC'))
end OAI361461.Exponential.Displacement.Witness
end
end
end
section
noncomputable section
namespace OAI361461.Exponential.Lens
open Groups Drive Matrix MvPolynomial
variable {m n u : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable [DecidableEq u] [Fintype u] {K : IntermediateField ℚ ℂ}
section
variable {I : Type*} {Y : RSys K I u} {A : RSys K I m} {D : RSys K I n} {a : u → ℤ}
omit [DecidableEq m] [DecidableEq n] in
private lemma integral {p : Matrix n m ℂ} (hp : IsRationalPoint ℚ p) :
    ∃ (r : ℤ) (f : Matrix n m ℤ), r ≠ 0 ∧ f.map (Int.castRingHom ℂ) = (r : ℂ) • p := by
  obtain ⟨p, rfl⟩ := isRationalPoint_matrix_iff_range.mp hp
  obtain ⟨r, hr⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun ij : n × m => p ij.1 ij.2)
  choose f hf using hr
  refine ⟨r, of (fun i j => f (i, j)), nonZeroDivisors.ne_zero r.property, ?_⟩
  ext i j
  simpa [zsmul_eq_mul] using congrArg (algebraMap ℚ ℂ) (hf (i, j))
section
variable {R S : Type} [CommRing R] [CommRing S]
private def push (P : Pair m (MvPolynomial u R)) (f : Matrix n m R)
    (s : Matrix m n ℤ) (b : ℤ) : Pair n (MvPolynomial u R) :=
  P.image (f.map C) (s.map (Int.castRingHom _)) b
omit [DecidableEq m] [DecidableEq n] [Fintype n] [DecidableEq u] [Fintype u] in
private lemma map_push (P : Pair m (MvPolynomial u R)) (f : Matrix n m R)
    (s : Matrix m n ℤ) (b : ℤ) (g : R →+* S) (x : u → S) :
    (push P f s b).map (eval₂Hom g x) =
      (P.map (eval₂Hom g x)).image (f.map g) (s.map (Int.castRingHom _)) b := by
  rw [push, Pair.map_image, map_intCast]
  congr 1
  · ext; simp
  · ext; exact map_intCast (eval₂Hom g x) _
end
lemma LensAt.of_surjective (L : LensAt Y A a) {p : Matrix n m ℂ}
    (hp : A.IsHom D p) (hp' : Function.Surjective p.mulVec) : Nonempty (LensAt Y D a) := by
  obtain ⟨j, hj, hj'⟩ := hp.rat.exists_rightInverse hp'
  obtain ⟨r, f, hr, hf⟩ := integral hp.rat
  obtain ⟨t, s, ht, hs⟩ := integral hj
  obtain ⟨q, hq⟩ := isRationalPoint_matrix_iff_range.mp hp.rat_dR
  let f' := (r : K) • q
  refine ⟨⟨push L.B f s (r * t), push L.R f' s (r * t), ?_, ?_, ?_⟩⟩
  · rw [beval, map_push, Int.cast_id, show ⇑(Int.castRingHom ℤ) = id from funext fun _ => Int.cast_id,
      Matrix.map_id, Matrix.map_id]
    apply L.focus.image (mul_ne_zero hr ht)
    apply Matrix.map_injective (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)
    dsimp only
    rw [Matrix.map_mul, hf, hs, Matrix.smul_mul, Matrix.mul_smul, hj', smul_smul,
      Matrix.map_smul' _ _ _ (_root_.map_mul _), _root_.map_mul, Matrix.map_one]
    all_goals simp
  · obtain ⟨c, hc, h⟩ := L.alongP
    refine ⟨_, hc, fun x => ?_⟩
    rw [beval, reval, map_push, map_push]
    refine (h x).image _ _ ?_
    have : f'.map (algebraMap K ℂ) = (r : ℂ) • q.map (algebraMap K ℂ) := by
      ext; simp [f']
    rw [hf, this, hq, RSys.dR, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc _ _ A.P.val,
      Units.inv_mul, Matrix.mul_one]
  · intro i
    obtain ⟨c, hc, h⟩ := L.alongT i
    refine ⟨_, hc, fun x => ?_⟩
    rw [beval, beval, map_push, map_push]
    refine (h x).image _ _ ?_
    rw [hf, Matrix.smul_mul, Matrix.mul_smul, hp.comm]
private lemma hom_dual {p : Matrix n m ℂ} (hp : A.IsHom D p) :
    D.dual.IsHom A.dual pᵀ where
  rat := isRationalPoint_matrix_iff.mpr fun i j => isRationalPoint_matrix_iff.mp hp.rat j i
  rat_dR := by
    have : D.dual.dR A.dual pᵀ = (A.dR D p)ᵀ := by
      rw [RSys.dR, RSys.dR, transpose_mul, transpose_mul, Matrix.mul_assoc]
      rfl
    rw [this]
    exact isRationalPoint_matrix_iff.mpr fun i j => isRationalPoint_matrix_iff.mp hp.rat_dR j i
  comm i := by
    simp only [RSys.dual_T, glDual_val, ← transpose_mul]
    congr 1
    calc
      _ = ((D.T i)⁻¹).val * ((p * (A.T i).val) * ((A.T i)⁻¹).val) := by
        rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = _ := by rw [hp.comm, Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
lemma LensAt.of_injective (L : LensAt Y A a) {j : Matrix m n ℂ}
    (hj : D.IsHom A j) (hj' : Function.Injective j.mulVec) : Nonempty (LensAt Y D a) := by
  obtain ⟨p, _, hp⟩ := hj.rat.exists_leftInverse hj'
  have : Function.Surjective jᵀ.mulVec := mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨pᵀ, by rw [← transpose_mul, hp, transpose_one]⟩
  obtain ⟨M⟩ := L.dual.of_surjective (hom_dual hj) this
  exact ⟨M.dual⟩
lemma LensAt.of_subquotient (L : LensAt Y A a) (h : D.Subquotient A) :
    Nonempty (LensAt Y D a) := by
  obtain ⟨_, _, _, _, hj, hj', hp, hp'⟩ := h
  obtain ⟨L'⟩ := L.of_injective hj hj'
  exact L'.of_surjective hp hp'
end
variable {S : Set Nat.Primes}
private def variablePair (m R : Type) [CommRing R] : Pair m (MvPolynomial (m × m) R) :=
  ⟨of (fun i j => X (j, i)), 1⟩
private lemma variablePair_along {R : Type} [CommRing R] (f : R →+* ℂ) (g : GL m ℂ)
    (x : m × m → ℂ) :
    Along g 1 ((variablePair m ℤ).map (beval x))
      ((variablePair m R).map (eval₂Hom f ((glCopies m g).val *ᵥ x))) := by
  constructor
  · rw [one_smul]
    ext i j
    simp [variablePair, beval, mul_apply, glCopies_mulVec]
    rfl
  · simp [variablePair]
lemma lens_copies (V : Vertex K m) (S : Set Nat.Primes) :
    ∃ a, Nonempty (LensAt ((V.copies m).sys S) (V.sys S) a) := by
  refine ⟨(fun p => (1 : Matrix m m ℤ) p.2 p.1),
    ⟨⟨variablePair m ℤ, variablePair m qbar, ?_, ?_, ?_⟩⟩⟩
  · constructor
    · ext; simp [variablePair, beval]
    · simp [variablePair]
  · exact ⟨1, one_ne_zero, variablePair_along _ V.P⟩
  · intro i
    simp only [Vertex.sys_T, Vertex.copies_galC]
    exact ⟨1, one_ne_zero, variablePair_along _ _⟩
def Extracted (K : IntermediateField ℚ ℂ) (S : Set Nat.Primes) (Q : Prop) :
    RSys.Pred qbar (↥S × ↥(GK K)) :=
  fun _ _ _ A => ∃ (i : FI) (V : Vertex K i), V.Ready Q ∧ Continuous V.gal ∧
    ∃ a, Nonempty (LensAt (V.sys S) A a)
variable [Closure] {Q : Prop}
lemma extracted_sys {V : Vertex K m} (hv : V.Ready Q) (h : Continuous V.gal) (S : Set Nat.Primes) :
    Extracted K S Q (V.sys S) :=
  ⟨.of (m × m), V.copies m, hv.copies m, Vertex.continuous_gal_copies h, lens_copies V S⟩
lemma extracted_tensorClosed (K : IntermediateField ℚ ℂ) (S : Set Nat.Primes) (Q : Prop) :
    (Extracted K S Q).TensorClosed where
  unit :=
    ⟨.of Empty, Vertex.unit K Empty, Closure.empty _, continuous_const,
      0, ⟨LensAt.unit _ _⟩⟩
  sum := by
    rintro _ _ _ _ _ _ _ _ ⟨i, V, hv, hv', a, L⟩ ⟨j, W, hw, hw', b, M⟩
    refine ⟨.of (i ⊕ j), V.sum W, hv.sum hw, Vertex.continuous_gal_sum hv' hw',
      Sum.elim a b, ?_⟩
    rw [Vertex.sum_sys]
    exact ⟨(L.some.inl _ _).sum (M.some.inr _ _)⟩
  tens := by
    rintro _ _ _ _ _ _ _ _ ⟨i, V, hv, hv', a, L⟩ ⟨j, W, hw, hw', b, M⟩
    refine ⟨.of (i ⊕ j), V.sum W, hv.sum hw, Vertex.continuous_gal_sum hv' hw',
      Sum.elim a b, ?_⟩
    rw [Vertex.sum_sys]
    exact ⟨(L.some.inl _ _).tens (M.some.inr _ _)⟩
  dual := by
    rintro _ _ _ _ ⟨i, V, hv, hv', a, L⟩
    exact ⟨_, V, hv, hv', _, ⟨L.some.dual⟩⟩
  subquotient := by
    rintro _ _ _ _ _ _ _ _ ⟨i, V, hv, hv', a, L⟩ h
    exact ⟨_, V, hv, hv', _, L.some.of_subquotient h⟩
end OAI361461.Exponential.Lens
end
end
section
section
noncomputable section
namespace OAI361461.Exponential.Displacement.Witness
open Matrix MvPolynomial PolyAction
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
variable {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
variable (H : Witness G x y) {J N : ℕ}
variable {k : Type} [Field k] {l : ℕ}
structure Good (z : Coord ι ν → k) : Prop where
  d_ne : aeval z H.d ≠ 0
  unit : IsUnit (H.c.map (aeval z))
  surj : Function.Surjective (vecMul · (bFrame H.fstLane (H.c.map (aeval z))))
def pointRow {α : Type*} (J : ℕ) (z : Coord ι ν → k) :
    (α → k) →ₗ[k] (α × Mon (Coord ι ν) J → k) where
  toFun v im := v im.1 * evalVec J z im.2
  map_add' v w := by funext; exact add_mul ..
  map_smul' c v := by funext; exact mul_assoc ..
omit [Fintype ι] [DecidableEq ι] [Fintype ν] in
lemma pointRow_apply {α : Type*} (z : Coord ι ν → k) (v : α → k) (i : α)
    (m : Mon (Coord ι ν) J) :
    pointRow J z v (i,m) = v i * evalVec J z m := rfl
structure Sample (pt : Mon (Coord ι ν) J → Coord ι ν → k) : Prop where
  good (j) : H.Good (pt j)
  basis : ∃ b : Module.Basis (Mon (Coord ι ν) J) k (Mon (Coord ι ν) J → k),
    ∀ j, b j = evalVec J (pt j)
variable {pt : Mon (Coord ι ν) J → Coord ι ν → k} {z : Coord ι ν → k}
lemma Sample.expand {α : Type*} {H : Witness G x y} (hs : H.Sample pt)
    (r : α × Mon (Coord ι ν) J → k) :
    ∃ v : Mon (Coord ι ν) J → α → k, ∑ j, pointRow J (pt j) (v j) = r := by
  obtain ⟨b,hb⟩ := hs.basis
  refine ⟨fun j i => b.repr (fun m => r (i,m)) j, ?_⟩
  funext im
  rcases im with ⟨i,m⟩
  rw [Finset.sum_apply]
  simp only [pointRow_apply, ← hb]
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    using congrFun (b.sum_repr (fun m => r (i,m))) m
def chiSet (J N : ℕ) : Finset (H.Space J N) :=
  {none} ×ˢ Finset.univ
lemma card_chiSet :
    (H.chiSet J N).card =
    H.e * Fintype.card (Mon (Coord ι ν) (H.deg J N)) := by
  simp [chiSet, Track]
def pullA (J N l : ℕ) :
    (H.Space J N → k) →ₗ[k] (H.ArgA J → k) :=
  vecMulLinear <| (H.matA J N l).map (Int.castRingHom k)
def pullB (J N l : ℕ) :
    (H.Space J N → k) →ₗ[k] (H.ArgB J → k) :=
  vecMulLinear <| (H.matB J N l).map (Int.castRingHom k)
lemma pullB_zero (r : H.Space J N → k) (h : ∀ w, w ∉ H.chiSet J N → r w = 0) :
    H.pullB J N l r = 0 := by
  funext p
  apply Finset.sum_eq_zero
  intro w _
  by_cases hw : w ∈ H.chiSet J N
  · rcases w with ⟨t,a⟩
    simp [chiSet] at hw
    subst t
    exact mul_eq_zero_of_right _ (Int.cast_zero)
  · exact mul_eq_zero_of_left (h w hw) _
def Reachable (N l : ℕ) (u : H.ArgA J → k) : Prop :=
  ∃ r, (∀ w, w ∉ H.chiSet J N → r w = 0) ∧ H.pullA J N l r = u
def defect (z : Coord ι ν → k) : (Fin (H.e+1) → k) →ₗ[k] k where
  toFun v := v (Fin.last _) - ((v ∘ Fin.castSucc) ⬝ᵥ (aeval z ∘ H.u)) / aeval z H.d
  map_add' v w := by
    rw [Pi.add_apply, show (v+w) ∘ Fin.castSucc = v ∘ Fin.castSucc + w ∘ Fin.castSucc from rfl,
      add_dotProduct, add_div]
    ring
  map_smul' c v := by
    rw [Pi.smul_apply, show (c • v) ∘ Fin.castSucc = c • (v ∘ Fin.castSucc) from rfl,
      smul_dotProduct]
    simp only [smul_eq_mul, RingHom.id_apply]
    ring
private lemma findRow (hz : H.Good z) (N l : ℕ) (w : Fin H.e → k) :
    ∃ b, (aeval z H.d ^ (N-l+1)) • (b ᵥ* (H.c.map (aeval z) ^ l)) = w := by
  obtain ⟨b,hb⟩ := vecMul_surjective_iff_isUnit.mpr (hz.unit.pow l)
    ((aeval z H.d ^ (N-l+1))⁻¹ • w)
  beta_reduce at hb
  exact ⟨b, by rw [hb, smul_inv_smul₀ (pow_ne_zero _ hz.d_ne)]⟩
lemma reachable_of_defect (J : ℕ) (hz : H.Good z) (hl : l ≤ N)
    (v : Fin (H.e+1) → k) (h : H.defect z v = 0) :
    H.Reachable N l (pointRow J z v) := by
  obtain ⟨b,hb⟩ := H.findRow hz N l (v ∘ Fin.castSucc)
  refine ⟨H.tagRow (H.probe z b) 0 0, ?_, ?_⟩
  · rintro ⟨(_|j|j),p⟩ hw
    · simp [chiSet] at hw
    all_goals rfl
  · funext p
    rcases p with ⟨i,m⟩
    rw [pullA, vecMulLinear_apply, row_matA, probe_dot_column _ hl, pointRow_apply]
    simp only [Pi.zero_apply, zero_dotProduct, ite_self, Finset.sum_const_zero, add_zero]
    congr 1
    apply (mul_right_cancel₀ hz.d_ne)
    have HH : (v ∘ Fin.castSucc) ⬝ᵥ (aeval z ∘ H.seed i) = v i * aeval z H.d := by
      induction i using Fin.lastCases with
      | last => rw [seed_top]; exact ((eq_div_iff hz.d_ne).mp (sub_eq_zero.mp h)).symm
      | cast j => rw [aeval_seed_low, dotProduct_single]; rfl
    rw [← HH, ← hb, smul_dotProduct, smul_eq_mul, pow_succ]
    ring
def topLane : Fin (H.e+1) → k := Pi.single (Fin.last _) 1
lemma defect_topLane : H.defect z H.topLane = 1 := by
  have hc : H.topLane ∘ Fin.castSucc = (0 : Fin H.e → k) := by
    funext j
    simp [topLane]
  change (_ : k) - (_ : k) = _
  rw [hc, zero_dotProduct, zero_div, sub_zero, topLane, Pi.single_eq_same]
private lemma defect_single (i : Fin H.e) :
    H.defect z (Pi.single i.castSucc 1) = -(aeval z (H.u i) / aeval z H.d) := by
  have hc : (Pi.single i.castSucc 1) ∘ Fin.castSucc = (Pi.single i 1 : Fin H.e → k) := by
    funext j
    simp [Pi.single_apply]
  change (_ : k) - (_ : k) = _
  rw [hc, single_dotProduct, one_mul]
  simp
def oblique (z : Coord ι ν → k) (i : Fin H.e) : Fin (H.e+1) → k :=
  Pi.single i.castSucc 1 + (aeval z (H.u i) / aeval z H.d) • H.topLane
lemma reachable_oblique (J : ℕ) (hz : H.Good z) (hl : l ≤ N) (i : Fin H.e) :
    H.Reachable N l (pointRow J z (H.oblique z i)) := by
  apply H.reachable_of_defect J hz hl
  rw [oblique, map_add, defect_single, map_smul, defect_topLane, smul_eq_mul, mul_one,
      neg_add_cancel]
lemma reachable_shift (J N : ℕ) (i : Fin H.e) {z z' : Coord ι ν → k} (hz' : H.Good z')
    (h : aeval z (H.u i) / aeval z H.d ≠ aeval z' (H.u i) / aeval z' H.d) :
    ∃ a : k, ∀ l ≤ N, H.Reachable N l
      (pointRow J z' H.topLane + a • pointRow J z' (H.oblique z i)) := by
  have hn : H.defect z' (H.oblique z i) ≠ 0 := by
    rw [oblique, map_add, defect_single, map_smul, defect_topLane, smul_eq_mul,
      mul_one, add_comm, ← sub_eq_add_neg]
    exact sub_ne_zero.mpr h
  use -(H.defect z' (H.oblique z i))⁻¹
  intro l hl
  rw [← map_smul, ← map_add]
  apply H.reachable_of_defect J hz' hl
  rw [map_add, defect_topLane, map_smul, smul_eq_mul, neg_mul, inv_mul_cancel₀ hn]
  exact add_neg_cancel 1
lemma reachable_fill (hs : H.Sample pt) (hl : l ≤ N) (r : H.ArgA J → k) :
    ∃ t : Mon (Coord ι ν) J → k,
      H.Reachable N l (r - ∑ j, t j • pointRow J (pt j) H.topLane) := by
  obtain ⟨v,rfl⟩ := hs.expand r
  let t j := H.defect (pt j) (v j)
  refine ⟨t, ?_⟩
  rw [← Finset.sum_sub_distrib]
  have hp (j) :
      H.Reachable N l (pointRow J (pt j) (v j) - t j • pointRow J (pt j) H.topLane) := by
    rw [← map_smul, ← map_sub]
    apply H.reachable_of_defect J (hs.good j) hl
    rw [map_sub, map_smul, defect_topLane, smul_eq_mul, mul_one, sub_self]
  choose u hu he using hp
  refine ⟨∑ j, u j, ?_, by simp only [map_sum, he]⟩
  intro w hw
  simp only [Finset.sum_apply, hu _ _ hw, Finset.sum_const_zero]
private lemma pull_top (J : ℕ) (hz : H.Good z) (hl : l ≤ N) :
    pointRow J z H.topLane ∈ LinearMap.range (H.pullA J N l) := by
  have := H.e_pos
  let j : Fin H.e := ⟨H.e-1, by omega⟩
  obtain ⟨b,hb⟩ := H.findRow hz N l (fun _ => 1)
  refine ⟨H.tagRow 0 (Pi.single j (H.probe z b)) 0, ?_⟩
  funext p
  rcases p with ⟨i,m⟩
  rw [pullA, vecMulLinear_apply, row_matA, zero_dotProduct, zero_add, pointRow_apply,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, topLane]
    induction i using Fin.lastCases with
    | last =>
      have hd : H.diff (Fin.last _) j = 0 := Fin.ext (by simp [diff, j])
      rw [Fin.val_last, if_pos j.isLt, hd, probe_dot_zero _ hl, Pi.single_eq_same]
      exact congrArg (· * evalVec J z m) (congrFun hb H.fstLane)
    | cast i =>
      rw [if_neg (by simp [j]; omega)]
      simp
  · intro i _ h
    rw [Pi.single_eq_of_ne h, zero_dotProduct, ite_self]
lemma surj_pullA (hs : H.Sample pt) (hl : l ≤ N) :
    Function.Surjective (H.pullA (k:=k) J N l) := by
  intro r
  obtain ⟨t,v,-,hv⟩ := H.reachable_fill hs hl r
  change r ∈ LinearMap.range (H.pullA J N l)
  rw [← (eq_sub_iff_add_eq.mp hv)]
  exact add_mem (LinearMap.mem_range_self _ _) (Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (H.pull_top J (hs.good j) hl))
private lemma solveShifted {e : ℕ} (i : Fin e) {C : Matrix (Fin e) (Fin e) k}
    (hc : IsUnit C) (hf : Function.Surjective (vecMul · (bFrame i C)))
    (l : ℕ) (v : Fin (2*e) → k) :
    ∃ p q : Fin e → k, ∀ a,
      -((l+a.val : ℕ) : k) * ((p ᵥ* (C ^ (l+a.val))) i) +
        (q ᵥ* (C ^ (l+a.val))) i = v a := by
  obtain ⟨w,hw⟩ := hf v
  let p₀ := w ∘ Sum.inr
  let q₀ := w ∘ Sum.inl
  obtain ⟨p,hp⟩ := vecMul_surjective_iff_isUnit.mpr (hc.pow l) p₀
  obtain ⟨q,hq⟩ := vecMul_surjective_iff_isUnit.mpr (hc.pow l) (q₀ + (l:k) • p₀)
  beta_reduce at hp hq hw
  refine ⟨p,q,fun a => ?_⟩
  have hv : (q₀ ᵥ* (C ^ a.val)) i + (- (a.val:k)) * ((p₀ ᵥ* (C ^ a.val)) i) = v a := by
    rw [← hw]
    simp only [vecMul, dotProduct, Fintype.sum_sum_type, bFrame, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)
  rw [pow_add, ← vecMul_vecMul, hp, ← vecMul_vecMul, hq, add_vecMul, smul_vecMul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Nat.cast_add, ← hv]
  ring
private lemma pullB_point (J : ℕ) (hz : H.Good z)
    (hl : ∀ a : Fin (2*H.e), l+a.val ≤ N) (v : Fin (2*H.e) → Fin H.e → k) :
    ∃ u, ∀ a, H.pullB J N (l+a.val) u = pointRow J z (v a) := by
  choose p q hpq using fun i =>
    solveShifted H.fstLane hz.unit hz.surj l
      (fun a => v a i / (aeval z H.d ^ (N-(l+a.val)+1)))
  refine ⟨H.tagRow 0 (fun i => H.probe z (p i)) (fun i => H.probe z (q i)), ?_⟩
  intro a
  funext im
  rcases im with ⟨i,m⟩
  rw [pullB, vecMulLinear_apply, row_matB, probe_dot_zero _ (hl a), probe_dot_zero _ (hl a),
    pointRow_apply, ← (eq_div_iff (pow_ne_zero _ hz.d_ne)).mp (hpq i a)]
  ring
lemma surj_pullB (hs : H.Sample pt) (hl : ∀ a : Fin (2*H.e), l+a.val ≤ N)
    (r : Fin (2*H.e) → H.ArgB J → k) :
    ∃ u, ∀ a, H.pullB J N (l+a.val) u = r a := by
  choose v hv using fun a => hs.expand (r a)
  choose u hu using fun j => H.pullB_point J (hs.good j) hl (fun a => v a j)
  refine ⟨∑ j, u j, fun a => ?_⟩
  rw [map_sum, ← hv]
  exact Finset.sum_congr rfl (fun j _ => hu j a)
def frameIndex : Fin (2*H.e) ≃ (Fin H.e ⊕ Fin H.e) :=
  Fintype.equivOfCardEq (by simp [two_mul])
def frameDet : MvPolynomial (Coord ι ν) ℤ :=
  ((bFrame H.fstLane H.c).submatrix H.frameIndex id).det
def goodPoly : MvPolynomial (Coord ι ν) ℤ :=
  H.d * H.c.det * H.frameDet
lemma aeval_frameDet :
    aeval z H.frameDet =
      ((bFrame H.fstLane (H.c.map (aeval z))).submatrix H.frameIndex id).det := by
  let f := (aeval z (R:=ℤ)).toRingHom
  rw [show bFrame H.fstLane (H.c.map (aeval z)) = _ from bFrame_map _ _ f]
  exact RingHom.map_det f _
lemma goodPoly_ne : H.goodPoly ≠ 0 := by
  apply mul_ne_zero (mul_ne_zero (fun e => H.d_ne (by rw [e, map_zero])) H.det_ne)
  suffices aeval x H.frameDet ≠ 0 from fun e => this (by rw [e, map_zero])
  rw [aeval_frameDet, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det,
    ← mulVec_surjective_iff_isUnit]
  intro r
  obtain ⟨v,hv⟩ := H.frame.surjective (r ∘ H.frameIndex.symm)
  refine ⟨v, funext fun i => ?_⟩
  exact (congrFun hv (H.frameIndex i)).trans (by simp)
lemma good_of_aeval_ne (h : aeval z H.goodPoly ≠ 0) : H.Good z := by
  have hdet : aeval z H.c.det = (H.c.map (aeval z)).det :=
    RingHom.map_det (aeval z (R:=ℤ)).toRingHom H.c
  rw [goodPoly, map_mul, map_mul, hdet, aeval_frameDet] at h
  obtain ⟨h,hf⟩ := mul_ne_zero_iff.mp h
  obtain ⟨hd,hc⟩ := mul_ne_zero_iff.mp h
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det] at hc hf
  refine ⟨hd,hc,?_⟩
  intro r
  obtain ⟨b,hb⟩ := vecMul_surjective_iff_isUnit.mpr hf r
  refine ⟨b ∘ H.frameIndex.symm, Eq.trans ?_ hb⟩
  funext i
  simp only [vecMul, dotProduct, Function.comp_apply, submatrix_apply, id_eq]
  rw [← H.frameIndex.sum_comp]
  simp
end OAI361461.Exponential.Displacement.Witness
end
end
end
section
section
noncomputable section
namespace OAI361461.Exponential.Displacement.Witness
open Matrix MvPolynomial PolyAction Arith
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
variable {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
variable (H : Witness G x y) {J N : ℕ}
variable {R S : Type} [CommRing R] [CommRing S]
variable (i : Fin H.e)
def success (z z' : Coord ι ν → R) : R :=
  (aeval z H.goodPoly * aeval z' H.goodPoly) *
    (aeval z (H.u i) * aeval z' H.d - aeval z' (H.u i) * aeval z H.d)
private lemma mapAE {τ : Type*} (f : R →+* S) (z : τ → R) (p : MvPolynomial τ ℤ) :
    f (aeval z p) = aeval (f ∘ z) p :=
  AlgHom.congr_fun (comp_aeval z f.toIntAlgHom) p
private lemma degreeMap {τ : Type*} (f : R →+* S) (p : MvPolynomial τ R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)
lemma map_success (f : R →+* S) (z z' : Coord ι ν → R) :
    f (H.success i z z') = H.success i (f ∘ z) (f ∘ z') := by
  simp only [success, map_mul, map_sub, mapAE]
variable {k : Type} [Field k]
lemma good_of_success {z z' : Coord ι ν → k} (h : H.success i z z' ≠ 0) :
    H.Good z ∧ H.Good z' ∧
      aeval z (H.u i) / aeval z H.d ≠ aeval z' (H.u i) / aeval z' H.d := by
  unfold success at h
  obtain ⟨hg,hn⟩ := mul_ne_zero_iff.mp h
  obtain ⟨hne,hne'⟩ := mul_ne_zero_iff.mp hg
  have hz := H.good_of_aeval_ne hne
  have hz' := H.good_of_aeval_ne hne'
  exact ⟨hz,hz',mt (div_eq_div_iff hz.d_ne hz'.d_ne).mp (sub_ne_zero.mp hn)⟩
def pointPoly (g : Matrix ι ι R) : MvPolynomial (Coord ι ν) R :=
  H.success i X (translate X (g.map C))
omit [DecidableEq ι] [Fintype ν] in
private lemma evalShift (z : Coord ι ν → R) (g : Matrix ι ι R) :
    eval z ∘ translate X (g.map C) = translate z g := by
  rw [map_translate]
  congr 1
  · ext; simp
  · ext; simp
lemma eval_pointPoly (z : Coord ι ν → R) (g : Matrix ι ι R) :
    eval z (H.pointPoly i g) = H.success i z (translate z g) := by
  rw [pointPoly, map_success, evalShift, show eval z ∘ X = z by ext; simp]
lemma exists_pointPoly_ne :
    ∃ i, ∃ g ∈ G, H.pointPoly i g.val ≠ 0 := by
  obtain ⟨i,g,hg,hm⟩ := H.moves
  have hx : aeval x H.goodPoly ≠ 0 :=
    (map_ne_zero_iff _ (H.indep.restrictScalars Int.cast_injective)).mpr H.goodPoly_ne
  refine ⟨i,g,hg,?_⟩
  unfold pointPoly success
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · apply ne_zero_of_map (f := eval x)
    rw [mapAE, show eval x ∘ X = x by ext; simp]
    exact hx
  · apply ne_zero_of_map (f := eval (translate x g⁻¹.val))
    rw [mapAE, evalShift, ← translate_mul, Units.inv_mul, translate_one]
    exact hx
  · apply ne_zero_of_map (f := eval x)
    simp only [map_sub, map_mul, mapAE, evalShift, show eval x ∘ X = x by ext; simp]
    exact sub_ne_zero.mpr hm
private def unknownMat : Matrix ι ι (MvPolynomial (ι × ι) R) :=
  .of fun i j => X (i,j)
private lemma specPointPoly (g : Matrix ι ι R) :
    MvPolynomial.map (aeval (R:=ℤ) (fun ij => g ij.1 ij.2)).toRingHom
        (H.pointPoly i unknownMat) =
      H.pointPoly i g := by
  unfold pointPoly
  rw [map_success, map_translate, show MvPolynomial.map _ ∘ X = X from
    funext (fun _ => MvPolynomial.map_X _ _)]
  congr 2
  ext i j : 2
  simp [unknownMat]
lemma exists_test :
    ∃ (i : Fin H.e) (f : MvPolynomial (ι × ι) ℤ),
      (∃ g ∈ G, aeval (fun ij => g.val ij.1 ij.2) f ≠ 0) ∧
      (∀ {k : Type} [Field k] (g : Matrix ι ι k),
        aeval (fun ij => g ij.1 ij.2) f ≠ 0 → H.pointPoly i g ≠ 0) := by
  obtain ⟨i,g,hg,hn⟩ := H.exists_pointPoly_ne
  obtain ⟨d,hd⟩ : ∃ d, coeff d (H.pointPoly i g.val) ≠ 0 := by
    by_contra! h
    apply hn
    ext d
    change coeff d (H.pointPoly i g.val) = coeff d 0
    rw [h, coeff_zero_apply]
  refine ⟨i, coeff d (H.pointPoly i unknownMat), ⟨g,hg,?_⟩, ?_⟩
  · erw [← H.specPointPoly i g.val, coeff_map_apply] at hd
    exact hd
  · intro k _ g' h e
    have : coeff d (H.pointPoly i g') = 0 := by rw [e, coeff_zero_apply]
    erw [← H.specPointPoly i g', coeff_map_apply] at this
    exact h this
lemma exists_margin :
    ∃ d : ℕ, ∀ {k : Type} [Field k] (g : Matrix ι ι k), H.pointPoly i g ≠ 0 →
      ∀ J, d + J < Nat.card k →
      ∃ pt : Mon (Coord ι ν) J → Coord ι ν → k, H.Sample pt ∧
        ∀ j, H.success i (pt j) (translate (pt j) g) ≠ 0 := by
  use (H.pointPoly i (unknownMat (R:=ℤ))).totalDegree
  intro k _ g hn J hj
  have hdeg : (H.pointPoly i g).totalDegree + J < Nat.card k := by
    rw [← H.specPointPoly i g]
    exact lt_of_le_of_lt (Nat.add_le_add_right (degreeMap _ _) J) hj
  obtain ⟨pt,hpt,hb⟩ := exists_basis_evalVec (span_evalVec_open _ hn (Or.inr hdeg))
  simp only [Set.mem_ofPred, eval_pointPoly] at hpt
  exact ⟨pt, ⟨fun j => (H.good_of_success i (hpt j)).1, hb⟩, hpt⟩
private def matPoly (z z' : Coord ι ν → R) : MvPolynomial (ι × ι) R :=
  H.success i (C ∘ z) (translate (C ∘ z') unknownMat)
private lemma evalMatPoly (z z' : Coord ι ν → R) (g : Matrix ι ι R) :
    eval (fun ij => g ij.1 ij.2) (H.matPoly i z z') =
      H.success i z (translate z' g) := by
  rw [matPoly, map_success, map_translate]
  congr 1
  · ext; simp
  · congr 1
    · ext; simp
    · ext; simp [unknownMat]
private lemma exists_matPolyDegree :
    ∃ d, ∀ {k : Type} [Field k] (z z' : Coord ι ν → k),
      (H.matPoly i z z').totalDegree ≤ d := by
  let p := H.matPoly i (X (R:=ℤ) ∘ Sum.inl) (X ∘ Sum.inr)
  use p.totalDegree
  intro k _ z z'
  let f := (aeval (R:=ℤ) (Sum.elim z z')).toRingHom
  have hp : MvPolynomial.map f p = H.matPoly i z z' := by
    unfold p matPoly
    rw [map_success, map_translate]
    congr 1
    · ext t : 1; simp [f]
    · congr 1
      · ext t : 1; simp [f]
      · ext s t : 2; simp [unknownMat]
  rw [← hp]
  exact degreeMap _ _
private lemma left_cover (d : ℕ)
    (hd : ∀ z z' : Coord ι ν → k, (H.matPoly i z z').totalDegree ≤ d)
    {Γ : Type} [Group Γ] (ρ : Γ →* GL ι k) (z : Coord ι ν → k) (σ₀ : Γ)
    (hn : H.success i z (translate z (ρ σ₀).val) ≠ 0) :
    ∃ τ : Mon (ι × ι) d → Γ, ∀ σ, ∃ j,
      H.success i z (translate z (ρ ((τ j * σ)⁻¹)).val) ≠ 0 := by
  obtain ⟨τ,hτ⟩ := exists_eval_sample
    (fun σ (ij : ι × ι) => (ρ (σ⁻¹)).val ij.1 ij.2) d
  use τ
  intro σ
  by_contra! hz
  specialize hτ _ (hd z (translate z (ρ σ⁻¹).val))
  simp only [evalMatPoly, ← translate_mul, ← Units.val_mul, ← map_mul, ← _root_.mul_inv_rev] at hτ
  exact hn (by simpa using hτ hz (σ₀⁻¹ * σ⁻¹))
open MeasureTheory
open scoped Often
private lemma oftenLeftCover {α : Type} [Fintype α] [Nonempty α]
    (Γ : Subgroup GQ) (ho : IsOpen (Γ : Set GQ))
    (s : Set Γ) (hs : IsClopen s)
    (h : ∃ τ : α → Γ, ∀ σ, ∃ j, τ j * σ ∈ s) :
    Often ((↑(Γ.index * Fintype.card α) : ℝ)⁻¹) (fun σ => ∃ h : σ ∈ Γ, (⟨σ,h⟩ : Γ) ∈ s) := by
  obtain ⟨τ,hτ⟩ := h
  let t := Subtype.val '' s
  let pre (j : α) := ((τ j).val * ·) ⁻¹' t
  refine ⟨t, ⟨(Γ.isClosed_of_isOpen ho).isClosedMap_subtype_val _ hs.isClosed,
    ho.isOpenMap_subtype_val _ hs.isOpen⟩, ?_, ?_⟩
  · have hsub : (Γ : Set GQ) ⊆ ⋃ j, pre j := by
      intro σ hσ
      obtain ⟨j,hj⟩ := hτ ⟨σ,hσ⟩
      exact Set.mem_iUnion.mpr ⟨j,_,hj,rfl⟩
    rw [Nat.cast_mul, mul_inv, ← div_eq_mul_inv, div_le_iff₀' (by positivity),
      ← Often.mass_subgroup Γ ho]
    refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le pre).trans ?_)
    simp [Measure.real_def, pre, measure_preimage_mul]
  · rintro _ ⟨σ,hσ,rfl⟩
    exact ⟨_,hσ⟩
def Passes (K : IntermediateField ℚ ℂ) (C J : ℕ)
    (ρ : GK K →* GL ι k) : Prop :=
  ∃ (pt : Mon (Coord ι ν) J → Coord ι ν → k) (i : Fin H.e), H.Sample pt ∧
    ∀ j, Often (C : ℝ)⁻¹ fun σ => ∃ h : σ ∈ GK K,
      H.success i (pt j) (translate (pt j) (ρ ((⟨σ,h⟩ : GK K)⁻¹)).val) ≠ 0
lemma motion_test (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∃ (f : MvPolynomial (ι × ι) ℤ) (d D : ℕ),
      (∃ g ∈ G, aeval (fun ij => g.val ij.1 ij.2) f ≠ 0) ∧
      (∀ {k : Type} [Field k] (ρ : GK K →* GL ι k),
        IsLocallyConstant ρ →
        (∃ σ, aeval (fun ij => (ρ σ).val ij.1 ij.2) f ≠ 0) →
        ∀ C J, D ≤ C → d + J < Nat.card k → H.Passes K C J ρ) := by
  obtain ⟨i,f,hf,hpoly⟩ := H.exists_test
  obtain ⟨d,hs⟩ := H.exists_margin i
  obtain ⟨d',hd⟩ := H.exists_matPolyDegree i
  refine ⟨f,d,(GK K).index * Fintype.card (Mon (ι × ι) d'),hf,?_⟩
  rintro k _ ρ hl ⟨σ,hσ⟩ C J hC hJ
  obtain ⟨pt,hpt,hne⟩ := hs _ (hpoly _ hσ) J hJ
  refine ⟨pt,i,hpt,?_⟩
  intro j
  let t := {g : GL ι k | H.success i (pt j) (translate (pt j) g.val) ≠ 0}
  have hl' : IsLocallyConstant (ρ ∘ Inv.inv) := hl.comp_continuous continuous_inv
  have hc : IsClopen ((ρ ∘ Inv.inv) ⁻¹' t) := ⟨⟨hl' tᶜ⟩, hl' t⟩
  refine (oftenLeftCover _ (isOpen_GK K) _ hc (H.left_cover i d' hd ρ _ σ (hne j))).mono ?_
    (fun _ => id)
  have : 0 < (GK K).index := by rw [index_GK]; exact Module.finrank_pos
  exact inv_anti₀ (by positivity) (by exact_mod_cast hC)
end OAI361461.Exponential.Displacement.Witness
end
end
end
section
noncomputable section
namespace OAI361461.Exponential.Lens
open Groups Drive Matrix Arith.Local
variable {m u R S : Type} [DecidableEq m] [Fintype m] [DecidableEq u] [Fintype u]
variable [CommRing R] [CommRing S]
def Sends (B : Pair m (MvPolynomial u ℤ)) (g : GL u R) (h : GL m R) (c : R) : Prop :=
  ∀ x, Along h c (B.map (beval x)) (B.map (beval (g.val *ᵥ x)))
variable {B : Pair m (MvPolynomial u ℤ)} {g g' : GL u R} {h h' : GL m R} {c c' : R}
lemma Sends.mul (a : Sends B g h c) (b : Sends B g' h' c') :
    Sends B (g * g') (h * h') (c * c') := by
  intro x
  rw [Units.val_mul, ← mulVec_mulVec]
  exact (a _).comp (b _)
omit [DecidableEq m] [Fintype m] in
lemma Pair.map_beval_mulVec (B : Pair m (MvPolynomial u ℤ)) (f : R →+* S)
    (g : GL u R) (x : u → R) :
    (B.map (beval (g.val *ᵥ x))).map f =
      B.map (beval ((GeneralLinearGroup.map f g).val *ᵥ (f ∘ x))) := by
  rw [Pair.map_beval]
  exact congrArg (fun y => B.map (beval y)) (funext (f.map_mulVec _ _))
lemma Sends.of_map (f : R →+* S) (hf : Function.Injective f)
    (a : Sends B (GeneralLinearGroup.map f g) (GeneralLinearGroup.map f h) (f c)) :
    Sends B g h c := by
  intro x
  apply Along.of_map f hf
  rw [Pair.map_beval, Pair.map_beval_mulVec]
  exact a _
lemma Sends.map (a : Sends B g h c) (f : R →+* S) (hf : Function.Surjective f) :
    Sends B (GeneralLinearGroup.map f g) (GeneralLinearGroup.map f h) (f c) := by
  intro y
  obtain ⟨x, rfl⟩ : ∃ x, f ∘ x = y := ⟨_, funext fun i => (hf (y i)).choose_spec⟩
  have := (a x).map f
  rw [Pair.map_beval, Pair.map_beval_mulVec] at this
  exact this
lemma Sends.read {x : u → R} (a : Sends B g h c) (hx : Focused (B.map (beval x))) :
    (B.map (beval (g.val *ᵥ x))).N = (c * (B.map (beval x)).d) • h.val := by
  rw [(a x).N, hx.N, Matrix.mul_smul, Matrix.mul_one, smul_smul]
lemma Sends.unique [IsDomain R] {x : u → R} (a : Sends B g h c) (b : Sends B g h' c')
    (hc : c ≠ 0) (hx : Focused (B.map (beval x))) : h = h' ∧ c = c' := by
  obtain rfl : c = c' := mul_right_cancel₀ hx.d ((a x).d.symm.trans (b x).d)
  exact ⟨Units.ext (smul_right_injective _ (mul_ne_zero hc hx.d)
    ((a.read hx).symm.trans (b.read hx))), rfl⟩
section
variable {Γ : Type} [Group Γ]
lemma sends_hom [IsDomain R] (g : Γ →* GL u R) (h : Γ → GL m R)
    {x : u → R} (hx : Focused (B.map (beval x)))
    (hh : ∀ σ, ∃ c : Rˣ, Sends B (g σ) (h σ) c) :
    ∃ (ρ : Γ →* GL m R) (χ : Γ →* Rˣ), (∀ σ, ρ σ = h σ) ∧
      ∀ σ, Sends B (g σ) (ρ σ) (χ σ) := by
  choose c hc using hh
  have mul (σ τ) : h (σ * τ) = h σ * h τ ∧
      (c (σ * τ) : R) = (c σ : R) * c τ :=
    (hc _).unique (by rw [_root_.map_mul]; exact (hc _).mul (hc _)) (Units.ne_zero _) hx
  exact ⟨MonoidHom.mk' h (fun _ _ => (mul _ _).1),
    MonoidHom.mk' c (fun _ _ => Units.ext (mul _ _).2), fun _ => rfl, hc⟩
private lemma lift_hom {M N : Type} [Monoid M] [Monoid N]
    (f : M →* N) (hf : Function.Injective f) (h : Γ →* Nˣ)
    (hh : ∀ σ, ∃ x, f x = (h σ).val) :
    ∃ ρ : Γ →* Mˣ, ∀ σ, f (ρ σ).val = (h σ).val := by
  choose x hx using hh
  exact ⟨MonoidHom.toHomUnits {
    toFun := x
    map_one' := hf (by simp [hx])
    map_mul' := fun _ _ => hf (by simp [hx]) }, hx⟩
lemma sends_descend [IsDomain S] (f : R →+* S) (hf : Function.Injective f)
    (g : Γ →* GL u R) (h : Γ → GL m S)
    {x : u → R} (hx : Focused (B.map (beval x))) (hu : IsUnit (B.map (beval x)).d)
    (hh : ∀ σ, ∃ c : Sˣ, Sends B (GeneralLinearGroup.map f (g σ)) (h σ) c) :
    ∃ ρ : Γ →* GL m R, (∀ σ, GeneralLinearGroup.map f (ρ σ) = h σ) ∧
      ∀ σ, ∃ c : Rˣ, Sends B (g σ) (ρ σ) c := by
  have hx' := hx.map f (hu.map f).ne_zero
  rw [Pair.map_beval] at hx'
  obtain ⟨r, χ, hr, a⟩ := sends_hom ((GeneralLinearGroup.map f).comp g) h hx' hh
  simp only [MonoidHom.comp_apply] at a
  have liftc (σ) : ∃ t, f t = (χ σ).val := by
    obtain ⟨t, ht⟩ := hu.dvd (a := (B.map (beval ((g σ).val *ᵥ x))).d)
    have eq := (a σ (f ∘ x)).d
    rw [← Pair.map_beval_mulVec, ← Pair.map_beval, Pair.map_d, Pair.map_d f, ht,
      _root_.map_mul, mul_comm] at eq
    exact ⟨t, (hu.map f).mul_right_cancel eq⟩
  obtain ⟨c, hc⟩ := lift_hom f.toMonoidHom hf χ liftc
  change ∀ σ, f (c σ).val = _ at hc
  have lifth (σ) : ∃ A : Matrix m m R, A.map f = (r σ).val := by
    let v := c σ * hu.unit
    have eq := (a σ).read hx'
    rw [← Pair.map_beval_mulVec, ← Pair.map_beval, Pair.map_N, Pair.map_d, ← hc,
      ← _root_.map_mul] at eq
    refine ⟨v⁻¹.val • (B.map (beval ((g σ).val *ᵥ x))).N, ?_⟩
    rw [Matrix.map_smul' _ _ _ (_root_.map_mul f), eq, smul_smul, ← _root_.map_mul]
    change f (v⁻¹.val * v.val) • _ = _
    rw [Units.inv_mul, _root_.map_one, one_smul]
  obtain ⟨ρ, hρ⟩ := lift_hom f.mapMatrix.toMonoidHom (Matrix.map_injective hf) r lifth
  have e (σ) : GeneralLinearGroup.map f (ρ σ) = r σ := Units.ext (hρ σ)
  exact ⟨ρ, fun σ => (e σ).trans (hr σ),
    fun σ => ⟨c σ, .of_map f hf (by rw [e, hc]; exact a σ)⟩⟩
end
namespace LensAt
variable {K : IntermediateField ℚ ℂ} {P : Set Nat.Primes}
variable {V : Vertex K u} {A : RSys qbar (↥P × ↥(GK K)) m} {a : u → ℤ}
variable (L : LensAt (V.sys P) A a)
def denom : ℤ := (L.B.map (beval a)).d
lemma denom_ne_zero : L.denom ≠ 0 := L.focus.d
lemma focus_cast {R : Type} [CommRing R] (hd : (L.denom : R) ≠ 0) :
    Focused (L.B.map (beval (fun i => (a i : R)))) ∧
    (L.B.map (beval (fun i => (a i : R)))).d = L.denom := by
  change Focused (L.B.map (beval (Int.castRingHom R ∘ a))) ∧
    (L.B.map (beval (Int.castRingHom R ∘ a))).d = _
  rw [← Pair.map_beval]
  exact ⟨L.focus.map _ hd, rfl⟩
lemma sends (p : P) (σ : GK K) :
    ∃ c : ℂˣ, Sends L.B (V.galC p σ) (A.T (p, σ)) c := by
  obtain ⟨c, hc, h⟩ := L.alongT (p, σ)
  exact ⟨Units.mk0 c hc, h⟩
include L in
lemma T_hom (p : P) : ∃ ρ : GK K →* GL m ℂ, ∀ σ, ρ σ = A.T (p, σ) := by
  obtain ⟨ρ, _, h, _⟩ := sends_hom (V.galC p) _
    (L.focus_cast (Int.cast_ne_zero.mpr L.denom_ne_zero)).1 (L.sends p)
  exact ⟨ρ, h⟩
lemma residual (hv : Continuous V.gal) (p : Nat.Primes) (hp : p ∈ P)
    (hd : (L.denom : ZMod p) ≠ 0) :
    ∃ ρ : GK K →* GL m (ZMod p), IsLocallyConstant ρ ∧
      (∀ σ, ∃ c : (ZMod p)ˣ, Sends L.B (V.galMod p σ) (ρ σ) c) ∧
      ∀ (σ) (g : GL m ℤ_[p.val]), GeneralLinearGroup.map (stdEmbInt _) g = A.T (⟨p, hp⟩, σ) →
      ∀ f : MvPolynomial (m × m) ℤ,
        IsUnit (MvPolynomial.aeval (fun ij => g.val ij.1 ij.2) f) →
          MvPolynomial.aeval (fun ij => (ρ σ).val ij.1 ij.2) f ≠ 0 := by
  have hu : IsUnit (L.denom : ℤ_[p.val]) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_intCast]
    exact hd
  obtain ⟨hx, hx'⟩ := L.focus_cast hu.ne_zero
  let g := (GeneralLinearGroup.map (ZHat.proj p)).comp V.gal
  obtain ⟨r, hr, h⟩ := sends_descend (stdEmbInt _) (stdEmbInt_injective _) g
    (fun σ => A.T (⟨p, hp⟩, σ)) hx (hx'.symm ▸ hu) (L.sends ⟨p, hp⟩)
  let ρ := (GeneralLinearGroup.map PadicInt.toZMod).comp r
  have sends (σ) : ∃ c : (ZMod p)ˣ, Sends L.B (V.galMod p σ) (ρ σ) c := by
    obtain ⟨c, hc⟩ := h σ
    have : V.galMod p σ = GeneralLinearGroup.map PadicInt.toZMod (g σ) := by
      ext; exact ZHat.mod_prime p _
    rw [this]
    exact ⟨(c.isUnit.map PadicInt.toZMod).unit, hc.map _ (ZMod.ringHom_surjective _)⟩
  refine ⟨ρ, ?_, sends, ?_⟩
  · have : IsLocallyConstant (V.galMod p) :=
      (IsLocallyConstant.iff_continuous _).mpr (V.continuous_galMod hv p)
    rw [IsLocallyConstant.iff_eventually_eq] at *
    intro σ
    filter_upwards [this σ] with τ he
    obtain ⟨c, hc⟩ := sends τ
    obtain ⟨_, hc'⟩ := sends σ
    rw [he] at hc
    exact (hc.unique hc' c.ne_zero (L.focus_cast hd).1).1
  · intro σ x hx f hf
    obtain rfl : x = r σ := Units.ext (Matrix.map_injective (stdEmbInt_injective _)
      (congrArg Units.val (hx.trans (hr σ).symm)))
    have := (hf.map PadicInt.toZMod).ne_zero
    rw [MvPolynomial.map_aeval, show PadicInt.toZMod.comp (algebraMap ℤ ℤ_[p.val]) =
      algebraMap ℤ _ from Subsingleton.elim _ _] at this
    exact this
end LensAt
end OAI361461.Exponential.Lens
end
end
section
noncomputable section
namespace OAI361461.Exponential.Displacement
open Matrix Groups Drive Arith Probe Lens PolyAction Filter
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Subgroup (GL ι ℂ)}
variable {base K : IntermediateField ℚ ℂ}
namespace Witness
variable {ν κ : Type} [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
variable {x : Coord ι ν → ℂ} {y : ℂ} {H : Witness G x y} {S : H.Schedule}
section
variable {Γ : Type} [Group Γ] {p : Nat.Primes}
variable {pt : H.Key S.J → Coord ι ν → ZMod p}
private def spot (ρ : Γ →* GL ι (ZMod p)) (σ : Γ) (z : Coord ι ν → ZMod p) :=
  translate z (ρ σ⁻¹).val
omit [Fintype ν] [DecidableEq ν] in
private lemma spot_one (ρ : Γ →* GL ι (ZMod p)) : spot (ν := ν) ρ 1 = id := by
  funext z
  simp [spot]
private def packet (hp : H.Sample pt) (ρ : Γ →* GL ι (ZMod p)) (i : Fin H.e) :
    S.board.Packet p Γ where
  F := H.chiSet S.J S.N
  d σ j := pointRow S.J (spot ρ σ (pt j)) H.topLane
  b σ j := pointRow S.J (spot ρ σ (pt j)) (H.oblique (pt j) i)
  surj_A k r := H.surj_pullA hp (S.time_le none k) r
  surj_B k r := by
    have hl (a : Fin (2*H.e)) : S.time none k + 1 + a.val ≤ S.N := by
      rw [← S.time_some]; exact S.time_le _ _
    obtain ⟨u, hu⟩ := H.surj_pullB hp hl r
    exact ⟨u, fun a => by
      specialize hu a
      rw [← S.time_some] at hu
      exact hu⟩
  zero_B _ v hv _ := H.pullB_zero v hv
  fill_A k r := by
    rw [spot_one]
    exact H.reachable_fill hp (S.time_le none k) r
  absorbed_A k j := by
    rw [spot_one]
    exact H.reachable_oblique S.J (hp.good j) (S.time_le none k) i
end
variable {V : Vertex base κ} {pr : Set Nat.Primes}
variable {A : RSys qbar (↥pr × ↥(GK base)) ι} {focus : κ → ℤ}
variable [NumberField base] [NumberField K]
private lemma admits (L : LensAt (V.sys pr) A focus)
    (W : Kit V focus L.B K S)
    (F : IntermediateField ℚ ℂ) (hF : GK F ≤ GK base)
    (p : Nat.Primes) (C : ℕ) (hd : (L.denom : ZMod p) ≠ 0)
    (hJ : S.J < Nat.card (ZMod p)) (hb : S.b < Nat.card (ZMod p))
    (ρ : GK F →* GL ι (ZMod p))
    (hs : ∀ σ, ∃ c : (ZMod p)ˣ,
      Sends L.B (V.galMod p (Subgroup.inclusion hF σ)) (ρ σ) c)
    (hp : H.Passes F C S.J ρ) :
    Admits W.make (GK F) hF p C (H.e * H.dim (H.deg S.J S.N)) := by
  constructor
  · obtain ⟨hf, _⟩ := L.focus_cast hd
    exact ⟨Units.mk0 _ (pow_ne_zero S.J hf.d), fun _ j => Amp.active _ hJ hf j⟩
  obtain ⟨pt, i, hp, ho⟩ := hp
  refine ⟨packet hp ρ i, H.card_chiSet, ?_, ?_⟩
  · intro j
    apply (ho j).mono le_rfl
    rintro σ ⟨hσ, h⟩
    obtain ⟨_, hg, he⟩ := H.good_of_success i h
    obtain ⟨a, ha⟩ := H.reachable_shift S.J S.N i hg he
    exact ⟨hσ, a, fun k => ha _ (S.time_le none k)⟩
  · intro σ
    obtain ⟨c, hc⟩ := hs σ⁻¹
    rw [_root_.map_inv (Subgroup.inclusion hF), _root_.map_inv (V.galMod p)] at hc
    have horder := W.bound.trans_lt hb
    have hr (v : H.Lane none → ZMod p) (z : Coord ι ν → ZMod p) :
        W.make.Rel (Subgroup.inclusion hF σ) (c ^ S.J) none
          (pointRow S.J (spot ρ 1 z) v) (pointRow S.J (spot ρ σ z) v) := by
      rw [spot_one]
      intro j
      exact Amp.shift _ horder hc j z v
    exact ⟨_, fun j => ⟨hr H.topLane (pt j), hr (H.oblique (pt j) i) (pt j)⟩⟩
private lemma threshold {α : Type} (f : α → ℕ) {P : α → Prop} (h : ∀ᶠ t in cofinite, P t) :
    ∃ n, ∀ t, n < f t → P t := by
  obtain ⟨n, hn⟩ := ((eventually_cofinite.mp h).image f).bddAbove
  exact ⟨n, fun t ht => by_contradiction fun h => ht.not_ge (hn ⟨t, h, rfl⟩)⟩
private lemma prepare (H : Witness G x y) (K F : IntermediateField ℚ ℂ)
    [NumberField K] [NumberField F]
    (hF : GK F ≤ GK base) (hv : Continuous V.gal)
    (L : LensAt (V.sys pr) A focus)
    (hpr : ∃ E : IntermediateField ℚ ℂ, NumberField E ∧
      ∀ᶠ p : Nat.Primes in cofinite, (E →+* ℚ_[p]) → p ∈ pr)
    (hm : Motion G pr (fun t : ↥pr × ↥(GK F) => A.T (t.1, Subgroup.inclusion hF t.2))) :
    ∃ (E : IntermediateField ℚ ℂ) (D d m : ℕ), NumberField E ∧
      ∀ (S : H.Schedule) (W : Kit V focus L.B K S) (C : ℕ), D ≤ C →
      ∀ p : Nat.Primes, m < p.val → (E →+* ℚ_[p]) → S.b < p.val → d + S.J < p.val →
        Admits W.make (GK F) hF p C (H.e * H.dim (H.deg S.J S.N)) := by
  obtain ⟨f, d, D, hf, h⟩ := H.motion_test F
  obtain ⟨E₁, _, h₁⟩ := hpr
  obtain ⟨E₂, _, h₂⟩ := hm f hf
  obtain ⟨m₁, hm₁⟩ := threshold (fun p : Nat.Primes => p.val) h₁
  obtain ⟨m₂, hm₂⟩ := threshold (fun p : pr => p.val.val) h₂
  refine ⟨E₁ ⊔ E₂, D, d, max (max m₁ m₂) L.denom.natAbs, inferInstance, ?_⟩
  intro S W C hC p hp ep hb hJ
  simp only [max_lt_iff] at hp
  have hpr := hm₁ p hp.1.1 (ep.comp (IntermediateField.inclusion le_sup_left).toRingHom)
  obtain ⟨σ, g, hg, hu⟩ := hm₂ ⟨p, hpr⟩ hp.1.2
    (ep.comp (IntermediateField.inclusion le_sup_right).toRingHom)
  have hd : (L.denom : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun e => hp.2.not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero e L.denom_ne_zero)
  obtain ⟨ρ, hl, hs, hr⟩ := L.residual hv p hpr hd
  rw [← Nat.card_zmod p.val] at hb hJ
  refine admits L W F hF p C hd (lt_of_le_of_lt (Nat.le_add_left ..) hJ) hb
    (ρ.comp (Subgroup.inclusion hF)) (fun _ => hs _) ?_
  refine h (ρ.comp (Subgroup.inclusion hF)) (hl.comp_continuous
    (show Continuous (Subgroup.inclusion hF) from continuous_subtype_val.subtype_mk _))
    ⟨σ, ?_⟩ C S.J hC hJ
  rw [MonoidHom.comp_apply]
  exact hr (Subgroup.inclusion hF σ) g hg f hu
end Witness
theorem cancels_of_extracted (np : NoPacket) (lc : Witness.LightCoordination)
    [NumberField base]
    {pr : Set Nat.Primes} {A : RSys qbar (↥pr × ↥(GK base)) ι}
    (he : Extracted base pr False A)
    (hpr : ∃ E : IntermediateField ℚ ℂ, NumberField E ∧
      ∀ᶠ p : Nat.Primes in cofinite, (E →+* ℚ_[p]) → p ∈ pr)
    (hm : ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (hF : base ≤ F),
      Motion G pr (fun t : ↥pr × ↥(GK F) =>
        A.T (t.1, Subgroup.inclusion (GK_antitone hF) t.2))) :
    Cancels G A.P := by
  intro scale M hM ν _ z hz β a ha x y hx hy H
  let : DecidableEq ν := Classical.typeDecidableEq ν
  have hx' : x = translate (glueCoords M.val z) (A.P.val.map scale.ι) := hx
  have hz' : ∀ i, glueCoords M.val z i ∈ scale.S := by
    rintro (⟨i,j⟩|i)
    exacts [hM i j, hz i]
  obtain ⟨κ, V, hv, hv', focus, L⟩ := he
  let lens := L.some
  obtain ⟨K, r, hK, hr, kw⟩ := H.kit_exists lc hv lens scale β _ hz' hx' a ha hy
  let F := base ⊔ K
  have ge : base ≤ F := le_sup_left
  obtain ⟨E, D, d, m, hE, admitPkt⟩ := H.prepare K F (GK_antitone ge) hv' lens hpr (hm F ge)
  obtain ⟨C, hC, build⟩ := H.exists_schedule D (fun J => max (r J) (max m (d + J)))
    (fun _ h => (hr _ h).max' (.max' (.const _) (.add (.const _) h)))
  apply np E C
  filter_upwards [build] with s h no
  obtain ⟨S, hs, model, hbudget, hsmall⟩ := h
  simp only [sup_le_iff] at hbudget
  obtain ⟨W⟩ := kw S hbudget.1
  refine no S.board hs _ _ _ model W.make (GK F) (GK_antitone ge)
    (GK_antitone (show K ≤ F from le_sup_right)) ?_
  intro p hp ep
  have hb : S.b < p.val := by
    have : Real.exp s ≤ (p.val : ℝ) := by
      rw [← Real.exp_log (show (0:ℝ) < p.val from Nat.cast_pos.mpr p.2.pos)]
      exact Real.exp_le_exp.mpr hp.1
    exact_mod_cast hsmall.trans_le this
  exact admitPkt S W C hC p (hbudget.2.1.trans_lt hb) ep hb (hbudget.2.2.trans_lt hb)
end OAI361461.Exponential.Displacement
end
end
section
section
noncomputable section
namespace OAI361461.Groups.RSys
open Matrix
variable {K : IntermediateField ℚ ℂ} {I : Type*}
abbrev Op (K : IntermediateField ℚ ℂ) (I : Type*) :=
  ∀ {n : Type} [DecidableEq n] [Fintype n], RSys K I n → Matrix n n ℂ
structure Op.Natural (A : Op K I) : Prop where
  comm {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {X : RSys K I n} {Y : RSys K I m} {f : Matrix m n ℂ} :
    X.IsHom Y f → f * A X = A Y * f
variable {A B : Op K I}
namespace Op.Natural
theorem T (i : I) : Natural (K := K) (fun X => (X.T i).val) where
  comm h := h.comm i
theorem zero : Natural (K := K) (I := I) (fun _ => 0) where
  comm _ := by rw [Matrix.mul_zero, Matrix.zero_mul]
theorem one : Natural (K := K) (I := I) (fun _ => 1) where
  comm _ := by rw [Matrix.mul_one, Matrix.one_mul]
theorem add (hA : A.Natural) (hB : B.Natural) :
    Natural (fun X => A X + B X) where
  comm h := by rw [Matrix.mul_add, Matrix.add_mul, hA.comm h, hB.comm h]
theorem neg (hA : A.Natural) : Natural (fun X => -A X) where
  comm h := by rw [Matrix.mul_neg, Matrix.neg_mul, hA.comm h]
theorem sub (hA : A.Natural) (hB : B.Natural) :
    Natural (fun X => A X - B X) where
  comm h := by rw [Matrix.mul_sub, Matrix.sub_mul, hA.comm h, hB.comm h]
theorem mul (hA : A.Natural) (hB : B.Natural) :
    Natural (fun X => A X * B X) where
  comm h := by rw [← Matrix.mul_assoc, hA.comm h, Matrix.mul_assoc, hB.comm h, Matrix.mul_assoc]
theorem smul (hA : A.Natural) (c : ℂ) : Natural (fun X => c • A X) where
  comm h := by rw [Matrix.mul_smul, Matrix.smul_mul, hA.comm h]
theorem pow (hA : A.Natural) (k : ℕ) : Natural (fun X => A X ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact one
  | succ _ ih => simp only [pow_succ]; exact ih.mul hA
theorem inv
    (F : ∀ {n : Type} [DecidableEq n] [Fintype n], RSys K I n → GL n ℂ)
    (h : Natural (fun X => (F X).val)) :
    Natural (fun X => ((F X)⁻¹).val) where
  comm {n m _ _ _ _ X Y f} hf := by
    have aux := congrArg (fun a => ((F Y)⁻¹).val * (a * ((F X)⁻¹).val)) (h.comm hf)
    rw [Matrix.mul_assoc f, Units.mul_inv, Matrix.mul_one, Matrix.mul_assoc (F Y).val,
      ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at aux
    exact aux.symm
theorem T_inv (i : I) : Natural (K := K) (fun X => ((X.T i)⁻¹).val) :=
  inv (fun X => X.T i) (T i)
end Op.Natural
namespace Subquotient
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {X : RSys K I n} {Y : RSys K I m}
theorem exists_sandwich (h : X.Subquotient Y) :
    ∃ (L : Matrix n m ℚ) (R : Matrix m n ℚ),
    ∀ {A : Op K I}, A.Natural →
      A X = L.map (algebraMap ℚ ℂ) * A Y * R.map (algebraMap ℚ ℂ) := by
  obtain ⟨u, Z, i, p, hi, hi', hp, hp'⟩ := h
  obtain ⟨i', hi'rat, hi'inv⟩ := hi.rat.exists_leftInverse hi'
  obtain ⟨p', hp'rat, hp'inv⟩ := hp.rat.exists_rightInverse hp'
  have hL : IsRationalPoint ℚ (p * i') := fun σ hσ => by
    rw [twist_matrix_mul, hp.rat σ hσ, hi'rat σ hσ]
  have hR : IsRationalPoint ℚ (i * p') := fun σ hσ => by
    rw [twist_matrix_mul, hi.rat σ hσ, hp'rat σ hσ]
  obtain ⟨L, hL⟩ := isRationalPoint_matrix_iff_range.mp hL
  obtain ⟨R, hR⟩ := isRationalPoint_matrix_iff_range.mp hR
  refine ⟨L, R, fun {A} hA => ?_⟩
  rw [hL, hR, Matrix.mul_assoc, ← Matrix.mul_assoc (A Y), ← hA.comm hi,
    Matrix.mul_assoc i, Matrix.mul_assoc, ← Matrix.mul_assoc i', hi'inv, Matrix.one_mul,
    ← Matrix.mul_assoc, hA.comm hp, Matrix.mul_assoc, hp'inv, Matrix.mul_one]
theorem exists_sandwich_T (h : X.Subquotient Y) :
    ∃ (L : Matrix n m ℚ) (R : Matrix m n ℚ), ∀ i,
      (X.T i).val = L.map (algebraMap ℚ ℂ) * (Y.T i).val * R.map (algebraMap ℚ ℂ) := by
  obtain ⟨L, R, hLR⟩ := h.exists_sandwich
  exact ⟨L, R, fun i => hLR (.T i)⟩
theorem op_eq (h : X.Subquotient Y) (hA : A.Natural) (hB : B.Natural) (hY : A Y = B Y) :
    A X = B X := by
  obtain ⟨L, R, hLR⟩ := h.exists_sandwich
  rw [hLR hA, hLR hB, hY]
theorem T_eq (h : X.Subquotient Y) {i j} (hY : Y.T i = Y.T j) :
    X.T i = X.T j :=
  Units.ext (h.op_eq (.T i) (.T j) (congrArg Units.val hY))
theorem T_one (h : X.Subquotient Y) {i} (hY : Y.T i = 1) : X.T i = 1 :=
  Units.ext (h.op_eq (.T i) .one (congrArg Units.val hY))
theorem T_mul (h : X.Subquotient Y) {i j k} (hY : Y.T k = Y.T i * Y.T j) :
    X.T k = X.T i * X.T j :=
  Units.ext (h.op_eq (.T k) (.mul (.T i) (.T j)) (congrArg Units.val hY))
theorem T_commute (h : X.Subquotient Y) {i j} (hY : Commute (Y.T i) (Y.T j)) :
    Commute (X.T i) (X.T j) :=
  Units.ext (h.op_eq (.mul (.T i) (.T j)) (.mul (.T j) (.T i)) (congrArg Units.val hY.eq))
theorem T_scalar (h : X.Subquotient Y) {i} {c : ℂˣ} (hY : Y.T i = c • 1) :
    X.T i = c • 1 :=
  Units.ext (h.op_eq (.T i) (.smul .one c.val) (congrArg Units.val hY))
end Subquotient
end OAI361461.Groups.RSys
end
end
end
section
section
noncomputable section
open Matrix
namespace OAI361461.Groups
variable {K L : IntermediateField ℚ ℂ}
section
variable {X : Type} [HasSigma X]
lemma Fixes.weaken {σ : GalC} (h : Fixes σ L) (hKL : K ≤ L) : Fixes σ K :=
  fun x => h ⟨_, hKL x.prop⟩
lemma fixes_top_iff {σ : GalC} :
    Fixes σ (⊤ : IntermediateField ℚ ℂ) ↔ σ = .refl ℂ :=
  ⟨fun h => RingEquiv.ext (fun x => h ⟨x, trivial⟩), by rintro rfl x; rfl⟩
lemma IsRationalPoint.weaken {x : X} (h : IsRationalPoint K x) (hKL : K ≤ L) :
    IsRationalPoint L x :=
  fun σ hσ => h σ (hσ.weaken hKL)
lemma DefinedOver.weaken {s : Set X} (h : DefinedOver K s) (hKL : K ≤ L) :
    DefinedOver L s :=
  fun σ hσ => h σ (hσ.weaken hKL)
lemma isRationalPoint_top (x : X) :
    IsRationalPoint (⊤ : IntermediateField ℚ ℂ) x := by
  intro σ hσ
  rw [fixes_top_iff.mp hσ, twist_refl]
lemma definedOver_top (s : Set X) :
    DefinedOver (⊤ : IntermediateField ℚ ℂ) s := by
  intro σ hσ x hx
  rwa [fixes_top_iff.mp hσ, twist_refl]
end
namespace RSys
variable {I J : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : RSys K I n} {Y : RSys K I m}
lemma IsHom.restrict {f : Matrix m n ℂ} (h : X.IsHom Y f)
    (hKL : K ≤ L) (r : J → I) :
    (X.restrict L r).IsHom (Y.restrict L r) f where
  rat := h.rat
  rat_dR := h.rat_dR.weaken hKL
  comm j := h.comm (r j)
lemma IsSub.restrict {S : Submodule ℂ (n → ℂ)} (h : X.IsSub S)
    (hKL : K ≤ L) (r : J → I) :
    (X.restrict L r).IsSub S where
  defined := h.defined
  defined_dR := h.defined_dR.weaken hKL
  stable j := h.stable (r j)
lemma Subquotient.restrict (h : X.Subquotient Y)
    (hKL : K ≤ L) (r : J → I) :
    (X.restrict L r).Subquotient (Y.restrict L r) := by
  obtain ⟨u, Z, i, p, hi, hi', hp, hp'⟩ := h
  exact ⟨u, Z.restrict L r, i, p, hi.restrict hKL r, hi', hp.restrict hKL r, hp'⟩
lemma GeneratedBy.restrict (h : X.GeneratedBy Y)
    (hKL : K ≤ L) (r : J → I) :
    (X.restrict L r).GeneratedBy (Y.restrict L r) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, he.restrict hKL r⟩
section
variable (X Y L) (r : J → I)
lemma restrict_trivialSys :
    (trivialSys K I n).restrict L r = trivialSys L J n := rfl
lemma restrict_unit :
    (unit K I).restrict L r = unit L J := rfl
lemma restrict_sum :
    (X.sum Y).restrict L r = (X.restrict L r).sum (Y.restrict L r) := rfl
lemma restrict_tens :
    (X.tens Y).restrict L r = (X.restrict L r).tens (Y.restrict L r) := rfl
lemma restrict_dual :
    X.dual.restrict L r = (X.restrict L r).dual := rfl
lemma restrict_eval (e : TensorExpr) :
    (X.eval e).restrict L r = (X.restrict L r).eval e := rfl
lemma restrict_reindex (e : n ≃ m) :
    (X.reindex e).restrict L r = (X.restrict L r).reindex e := rfl
lemma restrict_changeFrames (b d) :
    (X.changeFrames b d).restrict L r = (X.restrict L r).changeFrames b d := rfl
lemma restrict_dR (f : Matrix m n ℂ) :
    (X.restrict L r).dR (Y.restrict L r) f = X.dR Y f := rfl
lemma restrict_dRSub (S : Submodule ℂ (n → ℂ)) :
    (X.restrict L r).dRSub S = X.dRSub S := rfl
@[simp]
lemma restrict_jump (σ : GalC) :
    (X.restrict L r).jump σ = X.jump σ := rfl
lemma restrict_restrict (M : IntermediateField ℚ ℂ) {J' : Type*} (r' : J' → J) :
    (X.restrict L r).restrict M r' = X.restrict M (r ∘ r') := rfl
lemma restrict_id :
    X.restrict K id = X := rfl
end
lemma Pred.TensorClosed.pre_restrict {p : Pred L J} (h : p.TensorClosed)
    (hKL : K ≤ L) (r : J → I) :
    Pred.TensorClosed (K := K) (fun {_} _ _ X => p (X.restrict L r)) where
  unit := h.unit
  sum {_ _} _ _ _ _ {_ _} ha hb := h.sum ha hb
  tens {_ _} _ _ _ _ {_ _} ha hb := h.tens ha hb
  dual {_} _ _ {_} ha := h.dual ha
  subquotient {_ _} _ _ _ _ {_ _} hb hsub := h.subquotient hb (hsub.restrict hKL r)
lemma Pred.Generate.restrict {p : Pred K I} {q : Pred L J} (h : p.Generate X)
    (hKL : K ≤ L) (r : J → I)
    (hp : ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] ⦃A : RSys K I n⦄,
      p A → q.Generate (A.restrict L r)) :
    q.Generate (X.restrict L r) :=
  generate_le (fun _ _ _ _ ha => hp ha) (q.tensorClosed_generate.pre_restrict hKL r) _ _ _ _ h
variable (X)
lemma group_restrict_le (hKL : K ≤ L) (r : J → I) :
    (X.restrict L r).group ≤ X.group :=
  (X.restrict L r).group_le X.zClosed_group X.definedOver_group
    (fun j => X.T_mem_group (r j))
    (fun _ hσ => X.jump_mem_group (hσ.weaken hKL))
lemma torsor_restrict_subset (hKL : K ≤ L) (r : J → I) :
    (X.restrict L r).torsor ⊆ X.torsor :=
  fun _ h => X.group_restrict_le hKL r h
section Top
variable (X : RSys ⊤ I n) (Y : RSys ⊤ I m)
lemma isHom_top_iff (f : Matrix m n ℂ) :
    X.IsHom Y f ↔ IsRationalPoint ℚ f ∧
      ∀ i, f * (X.T i).val = (Y.T i).val * f :=
  ⟨fun h => ⟨h.rat, h.comm⟩,
   fun h => ⟨h.1, isRationalPoint_top _, h.2⟩⟩
lemma isSub_top_iff (S : Submodule ℂ (n → ℂ)) :
    X.IsSub S ↔ DefinedOver ℚ (SetLike.coe S) ∧
      ∀ i, MatStable (X.T i).val S :=
  ⟨fun h => ⟨h.defined, h.stable⟩,
   fun h => ⟨h.1, definedOver_top _, h.2⟩⟩
lemma group_top_le {G : Subgroup (GL n ℂ)}
    (hG : ZClosed (SetLike.coe G)) (hQ : DefinedOver ℚ (SetLike.coe G))
    (hT : ∀ i, X.T i ∈ G) :
    X.group ≤ G := by
  refine X.group_le hG hQ hT (fun σ hσ => ?_)
  rw [fixes_top_iff.mp hσ, jump, twist_refl, inv_mul_cancel]
  exact G.one_mem
lemma group_top_eq :
    X.group = zSubgroupClosureOver ℚ (Set.range X.T) :=
  le_antisymm
    (X.group_top_le (zClosed_zSubgroupClosureOver ..)
      (definedOver_zSubgroupClosureOver _ _)
      (fun i => subset_zSubgroupClosureOver ℚ _ (Set.mem_range_self i)))
    (zSubgroupClosureOver_minimal (Set.range_subset_iff.mpr X.T_mem_group)
      X.zClosed_group X.definedOver_group)
end Top
end RSys
end OAI361461.Groups
end
end
end
section
section
namespace OAI361461.Groups
open Matrix
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
lemma twist_glSum (σ : GalC) (x : GL n ℂ) (y : GL m ℂ) :
    twist σ (glSum (x, y)) = glSum (twist σ x, twist σ y) :=
  map_glSum σ.toRingHom x y
lemma twist_glTens (σ : GalC) (x : GL n ℂ) (y : GL m ℂ) :
    twist σ (glTens (x, y)) = glTens (twist σ x, twist σ y) :=
  map_glTens σ.toRingHom x y
lemma twist_glDual (σ : GalC) (x : GL n ℂ) :
    twist σ (glDual x) = glDual (twist σ x) :=
  map_glDual σ.toRingHom x
lemma twist_glReindex (σ : GalC) (e : n ≃ m) (x : GL n ℂ) :
    twist σ (glReindex e x) = glReindex e (twist σ x) :=
  map_glReindex σ.toRingHom e x
lemma TensorExpr.twist_eval (σ : GalC) (e : TensorExpr) (x : GL n ℂ) :
    twist σ (e.eval x) = e.eval (twist σ x) :=
  e.map_eval σ.toRingHom x
namespace RSys
variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable (X : RSys K I n) (Y : RSys K I m)
@[simp]
lemma trivialSys_jump (σ) :
    (trivialSys K I n).jump σ = 1 := by
  simp [jump]
@[simp]
lemma unit_jump (σ) :
    (unit K I).jump σ = 1 := by
  simp [jump]
@[simp]
lemma sum_jump (σ) :
    (X.sum Y).jump σ = glSum (X.jump σ, Y.jump σ) := by
  unfold jump
  rw [sum_P, twist_glSum, ← map_inv, ← map_mul]
  rfl
@[simp]
lemma tens_jump (σ) :
    (X.tens Y).jump σ = glTens (X.jump σ, Y.jump σ) := by
  unfold jump
  rw [tens_P, twist_glTens, ← map_inv, ← map_mul]
  rfl
@[simp]
lemma dual_jump (σ) :
    X.dual.jump σ = glDual (X.jump σ) := by
  unfold jump
  rw [dual_P, twist_glDual, ← map_inv, ← map_mul]
@[simp]
lemma eval_jump (e : TensorExpr) (σ) :
    (X.eval e).jump σ = e.eval (X.jump σ) := by
  unfold jump
  rw [eval_P, TensorExpr.twist_eval, ← map_inv, ← map_mul]
@[simp]
lemma reindex_jump (e : n ≃ m) (σ) :
    (X.reindex e).jump σ = glReindex e (X.jump σ) := by
  unfold jump
  rw [reindex_P, twist_glReindex, ← map_inv, ← map_mul]
@[simp]
lemma trivialSys_gen (i) :
    (trivialSys K I n).gen i = 1 := by
  cases i
  · rfl
  · exact trivialSys_jump ..
@[simp]
lemma unit_gen (i) :
    (unit K I).gen i = 1 := by
  cases i
  · rfl
  · exact unit_jump ..
@[simp]
lemma sum_gen (i) :
    (X.sum Y).gen i = glSum (X.gen i, Y.gen i) := by
  cases i
  · rfl
  · exact sum_jump ..
@[simp]
lemma tens_gen (i) :
    (X.tens Y).gen i = glTens (X.gen i, Y.gen i) := by
  cases i
  · rfl
  · exact tens_jump ..
@[simp]
lemma dual_gen (i) :
    X.dual.gen i = glDual (X.gen i) := by
  cases i
  · rfl
  · exact dual_jump ..
@[simp]
lemma eval_gen (e : TensorExpr) (i) :
    (X.eval e).gen i = e.eval (X.gen i) := by
  cases i
  · rfl
  · exact eval_jump ..
@[simp]
lemma reindex_gen (e : n ≃ m) (i) :
    (X.reindex e).gen i = glReindex e (X.gen i) := by
  cases i
  · rfl
  · exact reindex_jump ..
@[simp]
lemma jump_refl : X.jump (.refl _) = 1 := by simp [jump]
lemma jump_trans (σ τ : GalC) :
    X.jump (σ.trans τ) = X.jump τ * twist τ (X.jump σ) := by
  simp only [jump, twist_trans, twist_mul, twist_inv, mul_assoc, mul_inv_cancel_left]
lemma jump_symm (σ : GalC) :
    X.jump σ.symm = twist σ.symm (X.jump σ)⁻¹ := by
  simp [jump]
@[simp]
lemma jump_one : X.jump 1 = 1 := X.jump_refl
lemma jump_mul (σ τ : GalC) :
    X.jump (σ * τ) = X.jump σ * twist σ (X.jump τ) :=
  X.jump_trans τ σ
lemma jump_inv (σ : GalC) :
    X.jump σ⁻¹ = twist σ⁻¹ (X.jump σ)⁻¹ :=
  X.jump_symm σ
lemma P_mul_jump (σ : GalC) :
    X.P * X.jump σ = twist σ X.P := by
  rw [jump, mul_inv_cancel_left]
lemma changeFrames_jump {b d : GL n ℂ} (hb : IsRationalPoint ℚ b)
    (hd : IsRationalPoint K d) {σ : GalC} (hσ : Fixes σ K) :
    (X.changeFrames b d).jump σ = b * X.jump σ * b⁻¹ := by
  simp only [jump, changeFrames_P, twist_mul, twist_inv, hd _ hσ, hb _ (.rat _),
    _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
lemma changeFrames_gen {b d : GL n ℂ} (hb : IsRationalPoint ℚ b)
    (hd : IsRationalPoint K d) (i : Gen K I) :
    (X.changeFrames b d).gen i = b * X.gen i * b⁻¹ := by
  cases i with
  | inl _ => rfl
  | inr σ => exact X.changeFrames_jump hb hd σ.property
def Gen.res (hKL : K ≤ L) (r : J → I) : Gen L J → Gen K I :=
  Sum.map r (fun σ => ⟨σ, σ.property.weaken hKL⟩)
@[simp]
lemma Gen.res_inl (hKL : K ≤ L) (r : J → I) (j : J) :
    Gen.res hKL r (.inl j) = .inl (r j) := rfl
@[simp]
lemma Gen.res_inr (hKL : K ≤ L) (r : J → I) (σ : {σ : GalC // Fixes σ L}) :
    Gen.res hKL r (.inr σ) = .inr ⟨σ, σ.property.weaken hKL⟩ := rfl
lemma restrict_gen (hKL : K ≤ L) (r : J → I) (i : Gen L J) :
    (X.restrict L r).gen i = X.gen (Gen.res hKL r i) := by
  cases i <;> rfl
structure Reads (r : Gen K I → J) (U : RSys L J n) (X : RSys K I n) : Prop where
  read (i) : U.T (r i) = X.gen i
variable {X Y} {r : Gen K I → J} {U : RSys L J n} {V : RSys L J m}
namespace Reads
lemma inl (h : Reads r U X) (i) :
    U.T (r (.inl i)) = X.T i :=
  h.read (.inl i)
lemma inr (h : Reads r U X) (σ : GalC) (hσ : Fixes σ K) :
    U.T (r (.inr ⟨σ, hσ⟩)) = X.jump σ :=
  h.read (.inr ⟨σ, hσ⟩)
lemma group_le (h : Reads r U X) : X.group ≤ U.group :=
  X.group_minimal U.zClosed_group U.definedOver_group fun i =>
    h.read i ▸ U.T_mem_group (r i)
lemma trivialSys :
    Reads r (trivialSys L J n) (trivialSys K I n) where
  read i := by rw [trivialSys_T, trivialSys_gen]
lemma unit :
    Reads r (unit L J) (unit K I) where
  read i := by rw [unit_T, unit_gen]
lemma sum (h : Reads r U X) (h' : Reads r V Y) :
    Reads r (U.sum V) (X.sum Y) where
  read i := by rw [sum_T, sum_gen, h.read, h'.read]
lemma tens (h : Reads r U X) (h' : Reads r V Y) :
    Reads r (U.tens V) (X.tens Y) where
  read i := by rw [tens_T, tens_gen, h.read, h'.read]
lemma dual (h : Reads r U X) :
    Reads r U.dual X.dual where
  read i := by rw [dual_T, dual_gen, h.read]
lemma eval (h : Reads r U X) (e : TensorExpr) :
    Reads r (U.eval e) (X.eval e) where
  read i := by rw [eval_T, eval_gen, h.read]
lemma reindex (h : Reads r U X) (e : n ≃ m) :
    Reads r (U.reindex e) (X.reindex e) where
  read i := by rw [reindex_T, reindex_gen, h.read]
lemma changeFrames (h : Reads r U X) {b d : GL n ℂ}
    (hb : IsRationalPoint ℚ b) (hd : IsRationalPoint K d) (d') :
    Reads r (U.changeFrames b d') (X.changeFrames b d) where
  read i := by rw [changeFrames_T, changeFrames_gen _ hb hd, h.read]
variable {M : IntermediateField ℚ ℂ} {A : Type*}
lemma restrict (h : Reads r U X) (hKM : K ≤ M) (s : A → I) :
    Reads (r ∘ Gen.res hKM s) U (X.restrict M s) where
  read i := by rw [restrict_gen _ hKM, Function.comp_apply, h.read]
lemma trans {s : Gen M A → I} {Y : RSys M A n}
    (h : Reads r U X) (h' : Reads s X Y) :
    Reads (fun i => r (.inl (s i))) U Y where
  read i := (h.inl _).trans (h'.read i)
lemma restrict_iff (M : IntermediateField ℚ ℂ) (s : A → J) (r : Gen K I → A) :
    Reads r (U.restrict M s) X ↔ Reads (s ∘ r) U X :=
  ⟨fun h => ⟨h.read⟩, fun h => ⟨h.read⟩⟩
lemma congr_T {W : RSys M A n} {s : Gen K I → A} (h : Reads r U X)
    (hw : ∀ i, W.T (s i) = U.T (r i)) :
    Reads s W X where
  read i := (hw i).trans (h.read i)
end Reads
end RSys
end OAI361461.Groups
end
end
section
noncomputable section
namespace OAI361461.Groups
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective)
variable {l m n p : Type*} {R : Type*} [CommRing R]
section
variable [Fintype m]
lemma mat_cancel_left {A : Matrix l m R} (hA : Injective A.mulVec) {B C : Matrix m n R}
    (h : A * B = A * C) : B = C := by
  have hc (j : n) : B.col j = C.col j := hA (congrArg (fun M => col M j) h)
  exact Matrix.ext fun _ j => congrFun (hc j) _
lemma mbij_one [DecidableEq m] : Bijective (1 : Matrix m m R).mulVec :=
  (glLinear (1 : GL m R)).bijective
lemma minj_one [DecidableEq m] : Injective (1 : Matrix m m R).mulVec := mbij_one.1
lemma msurj_one [DecidableEq m] : Surjective (1 : Matrix m m R).mulVec := mbij_one.2
lemma mbij_gl [DecidableEq m] (a : GL m R) : Bijective a.val.mulVec :=
  (glLinear a).bijective
lemma minj_gl [DecidableEq m] (a : GL m R) : Injective a.val.mulVec := (mbij_gl a).1
lemma msurj_gl [DecidableEq m] (a : GL m R) : Surjective a.val.mulVec := (mbij_gl a).2
variable [Fintype n]
lemma mat_cancel_right {B : Matrix m n R} (hB : Surjective B.mulVec) {A C : Matrix l m R}
    (h : A * B = C * B) : A = C := by
  apply mulVec_injective
  funext y
  obtain ⟨x, rfl⟩ := hB y
  rw [mulVec_mulVec, mulVec_mulVec, h]
variable {A : Matrix l m R} {B : Matrix m n R}
lemma mat_mul_mulVec (A : Matrix l m R) (B : Matrix m n R) :
    (A * B).mulVec = A.mulVec ∘ B.mulVec :=
  funext fun _ => (mulVec_mulVec ..).symm
lemma minj_mul (hA : Injective A.mulVec) (hB : Injective B.mulVec) :
    Injective (A * B).mulVec := by
  rw [mat_mul_mulVec]
  exact hA.comp hB
lemma msurj_mul (hA : Surjective A.mulVec) (hB : Surjective B.mulVec) :
    Surjective (A * B).mulVec := by
  rw [mat_mul_mulVec]
  exact hA.comp hB
lemma mbij_mul (hA : Bijective A.mulVec) (hB : Bijective B.mulVec) :
    Bijective (A * B).mulVec := by
  rw [mat_mul_mulVec]
  exact hA.comp hB
lemma minj_of_mul (h : Injective (A * B).mulVec) : Injective B.mulVec := by
  rw [mat_mul_mulVec] at h
  exact h.of_comp
lemma msurj_of_mul (h : Surjective (A * B).mulVec) : Surjective A.mulVec := by
  rw [mat_mul_mulVec] at h
  exact h.of_comp
lemma minj_of_leftInverse [DecidableEq n] {C : Matrix n m R}
    (h : C * B = 1) : Injective B.mulVec :=
  minj_of_mul (A := C) (by rw [h]; exact minj_one)
lemma msurj_of_rightInverse [DecidableEq m] {C : Matrix n m R}
    (h : B * C = 1) : Surjective B.mulVec :=
  msurj_of_mul (B := C) (by rw [h]; exact msurj_one)
lemma exists_mat_inverse [DecidableEq m] [DecidableEq n] (h : Bijective B.mulVec) :
    ∃ C : Matrix n m R, C * B = 1 ∧ B * C = 1 := by
  obtain ⟨C, hC⟩ := mulVec_surjective_iff_exists_right_inverse.mp h.2
  refine ⟨C, mat_cancel_left h.1 ?_, hC⟩
  rw [← Matrix.mul_assoc, hC, Matrix.one_mul, Matrix.mul_one]
end
section
variable [Fintype m] [Fintype n]
variable {A : Matrix l m R} {B : Matrix m n R}
lemma minj_mul_iff_left (h : Bijective B.mulVec) :
    Injective (A * B).mulVec ↔ Injective A.mulVec := by
  rw [mat_mul_mulVec]
  exact Function.Injective.of_comp_iff' _ h
lemma minj_mul_iff_right (h : Injective A.mulVec) :
    Injective (A * B).mulVec ↔ Injective B.mulVec := by
  rw [mat_mul_mulVec]
  exact Function.Injective.of_comp_iff h _
lemma msurj_mul_iff_left (h : Surjective B.mulVec) :
    Surjective (A * B).mulVec ↔ Surjective A.mulVec := by
  rw [mat_mul_mulVec]
  exact Function.Surjective.of_comp_iff _ h
lemma msurj_mul_iff_right (h : Bijective A.mulVec) :
    Surjective (A * B).mulVec ↔ Surjective B.mulVec := by
  rw [mat_mul_mulVec]
  exact Function.Surjective.of_comp_iff' h _
lemma mbij_mul_iff_left (h : Bijective B.mulVec) :
    Bijective (A * B).mulVec ↔ Bijective A.mulVec := by
  rw [mat_mul_mulVec]
  exact Function.Bijective.of_comp_iff _ h
lemma mbij_mul_iff_right (h : Bijective A.mulVec) :
    Bijective (A * B).mulVec ↔ Bijective B.mulVec := by
  rw [mat_mul_mulVec]
  exact Function.Bijective.of_comp_iff' h _
end
section
variable [Fintype m] [DecidableEq m]
lemma gl_inv_mul_cancel_left (g : GL m R) (A : Matrix m n R) :
    (g⁻¹).val * (g.val * A) = A := by
  rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
lemma gl_mul_inv_cancel_left (g : GL m R) (A : Matrix m n R) :
    g.val * ((g⁻¹).val * A) = A :=
  gl_inv_mul_cancel_left (g⁻¹) A
lemma gl_mul_inv_cancel_right (A : Matrix n m R) (g : GL m R) :
    A * g.val * (g⁻¹).val = A := by
  rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
lemma gl_inv_mul_cancel_right (A : Matrix n m R) (g : GL m R) :
    A * (g⁻¹).val * g.val = A :=
  gl_mul_inv_cancel_right A (g⁻¹)
lemma gl_inv_mul_eq {g : GL m R} {A B : Matrix m n R} :
    (g⁻¹).val * A = B ↔ A = g.val * B :=
  ⟨by rintro rfl; rw [gl_mul_inv_cancel_left], by rintro rfl; rw [gl_inv_mul_cancel_left]⟩
lemma gl_mul_inv_eq {g : GL m R} {A B : Matrix n m R} :
    A * (g⁻¹).val = B ↔ A = B * g.val :=
  ⟨by rintro rfl; rw [gl_inv_mul_cancel_right], by rintro rfl; rw [gl_mul_inv_cancel_right]⟩
lemma eq_gl_inv_mul {g : GL m R} {A B : Matrix m n R} :
    A = (g⁻¹).val * B ↔ g.val * A = B :=
  eq_comm.trans (gl_inv_mul_eq.trans eq_comm)
lemma eq_gl_mul_inv {g : GL m R} {A B : Matrix n m R} :
    A = B * (g⁻¹).val ↔ A * g.val = B :=
  eq_comm.trans (gl_mul_inv_eq.trans eq_comm)
lemma gl_inv_mulVec_cancel (g : GL m R) (v : m → R) : (g⁻¹).val *ᵥ g.val *ᵥ v = v := by
  rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
lemma gl_mulVec_inv_cancel (g : GL m R) (v : m → R) : g.val *ᵥ (g⁻¹).val *ᵥ v = v :=
  gl_inv_mulVec_cancel (g⁻¹) v
end
section
variable {x x' x'' y y' y'' z z' : Type*} [Fintype x'] [Fintype y]
variable {f : Matrix y x R} {f' : Matrix y' x' R}
variable {A : Matrix x' x R} {B : Matrix y' y R}
lemma msq_mulVec [Fintype x] (h : f' * A = B * f) (v : x → R) :
    f' *ᵥ A *ᵥ v = B *ᵥ f *ᵥ v := by rw [mulVec_mulVec, mulVec_mulVec, h]
lemma msq_comp [Fintype y'] [Fintype z]
    {g : Matrix z y R} {g' : Matrix z' y' R} {C : Matrix z' z R}
    (hg : g' * B = C * g) (hf : f' * A = B * f) :
    g' * f' * A = C * (g * f) := by
  rw [Matrix.mul_assoc, hf, ← Matrix.mul_assoc, hg, Matrix.mul_assoc]
lemma msq_mul [Fintype x''] [Fintype y']
    {f'' : Matrix y'' x'' R} {A' : Matrix x'' x' R} {B' : Matrix y'' y' R}
    (h' : f'' * A' = B' * f') (h : f' * A = B * f) :
    f'' * (A' * A) = B' * B * f :=
  (msq_comp h'.symm h.symm).symm
lemma msq_cancel_left [Fintype y'] [Fintype z]
    {g : Matrix z y R} {g' : Matrix z' y' R} {C : Matrix z' z R}
    (hg : g' * B = C * g) (hi : Injective g'.mulVec) (h : g' * f' * A = C * (g * f)) :
    f' * A = B * f := by
  apply mat_cancel_left hi
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, hg, Matrix.mul_assoc]
lemma msq_cancel_right [Fintype x] [Fintype y'] [Fintype z]
    {g : Matrix z y R} {g' : Matrix z' y' R} {C : Matrix z' z R}
    (hf : f' * A = B * f) (hs : Surjective f.mulVec) (h : g' * f' * A = C * (g * f)) :
    g' * B = C * g := by
  apply mat_cancel_right hs
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← hf, ← Matrix.mul_assoc, h]
lemma msq_map {S : Type*} [CommRing S] (φ : R →+* S) (h : f' * A = B * f) :
    f'.map φ * A.map φ = B.map φ * f.map φ := by
  rw [← Matrix.map_mul, ← Matrix.map_mul, h]
lemma msq_id [Fintype x] [DecidableEq x] [DecidableEq x'] (A : Matrix x' x R) :
    (1 : Matrix x' x' R) * A = A * (1 : Matrix x x R) := by
  rw [Matrix.one_mul, Matrix.mul_one]
lemma msq_zero (A : Matrix x' x R) (B : Matrix y' y R) :
    (0 : Matrix y' x' R) * A = B * (0 : Matrix y x R) := by
  rw [Matrix.zero_mul, Matrix.mul_zero]
lemma msq_fromRows [Fintype z] {g : Matrix z x R} {g' : Matrix z' x' R} {C : Matrix z' z R}
    (hf : f' * A = B * f) (hg : g' * A = C * g) :
    fromRows f' g' * A = fromBlocks B 0 0 C * fromRows f g := by
  rw [fromRows_mul, fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.zero_mul, add_zero,
    zero_add, hf, hg]
lemma msq_fromCols [Fintype z'] {g : Matrix y z R} {g' : Matrix y' z' R} {C : Matrix z' z R}
    (hf : f' * A = B * f) (hg : g' * C = B * g) :
    fromCols f' g' * fromBlocks A 0 0 C = B * fromCols f g := by
  rw [mul_fromCols, fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_zero, add_zero,
    zero_add, hf, hg]
variable {w w' : Type*} [Fintype z'] [Fintype w]
variable {g : Matrix w z R} {g' : Matrix w' z' R}
variable {C : Matrix z' z R} {D : Matrix w' w R}
lemma msq_sum (hf : f' * A = B * f) (hg : g' * C = D * g) :
    fromBlocks f' 0 0 g' * fromBlocks A 0 0 C = fromBlocks B 0 0 D * fromBlocks f 0 0 g := by
  simp only [fromBlocks_multiply, hf, hg, Matrix.zero_mul, Matrix.mul_zero]
lemma msq_tens (hf : f' * A = B * f) (hg : g' * C = D * g) :
    (f' ⊗ₖ g') * (A ⊗ₖ C) = (B ⊗ₖ D) * (f ⊗ₖ g) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, hf, hg]
end
section
variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable {f f' : Matrix m n R} {a : GL n R} {b : GL m R}
lemma msq_inv (h : f' * a.val = b.val * f) :
    f * (a⁻¹).val = (b⁻¹).val * f' := by
  rw [gl_mul_inv_eq, Matrix.mul_assoc, h, gl_inv_mul_cancel_left]
lemma msq_dual (h : f' * a.val = b.val * f) :
    f'ᵀ * (glDual b).val = (glDual a).val * fᵀ := by
  rw [glDual_val, glDual_val, ← transpose_mul, ← transpose_mul, msq_inv h]
end
section
variable [Fintype n] (A : Matrix l m R) (B : Matrix m n R)
lemma mat_mem_ker {v : n → R} : v ∈ B.mulVecLin.ker ↔ B *ᵥ v = 0 := .rfl
lemma mat_mem_range {v : m → R} : v ∈ B.mulVecLin.range ↔ ∃ w, B *ᵥ w = v := .rfl
lemma mat_range_eq_top : B.mulVecLin.range = ⊤ ↔ Surjective B.mulVec :=
  LinearMap.range_eq_top
lemma mat_ker_eq_bot : B.mulVecLin.ker = ⊥ ↔ Injective B.mulVec :=
  LinearMap.ker_eq_bot
lemma mat_range_le {S : Submodule R (m → R)} :
    B.mulVecLin.range ≤ S ↔ ∀ j, B.col j ∈ S := by
  rw [range_mulVecLin, Submodule.span_le, Set.range_subset_iff]
  rfl
lemma mat_col_mem_range (j : n) : B.col j ∈ B.mulVecLin.range :=
  (mat_range_le B).mp le_rfl j
lemma mat_mulVecLin_injective : Injective (mulVecLin (m := m) (n := n) (R := R)) :=
  fun _ _ h => mulVec_injective (congrArg DFunLike.coe h)
variable [Fintype m]
lemma mat_range_le_ker : B.mulVecLin.range ≤ A.mulVecLin.ker ↔ A * B = 0 := by
  rw [LinearMap.range_le_ker_iff, ← mulVecLin_mul, ← mulVecLin_zero,
    mat_mulVecLin_injective.eq_iff]
lemma mat_range_mul :
    (A * B).mulVecLin.range = B.mulVecLin.range.map A.mulVecLin := by
  rw [mulVecLin_mul, LinearMap.range_comp]
lemma mat_ker_mul :
    (A * B).mulVecLin.ker = A.mulVecLin.ker.comap B.mulVecLin := by
  rw [mulVecLin_mul, LinearMap.ker_comp]
lemma mat_range_mul_le : (A * B).mulVecLin.range ≤ A.mulVecLin.range := by
  rw [mulVecLin_mul]
  exact LinearMap.range_comp_le_range ..
lemma mat_le_ker_mul : B.mulVecLin.ker ≤ (A * B).mulVecLin.ker := by
  rw [mulVecLin_mul]
  exact LinearMap.ker_le_ker_comp ..
variable {A B}
lemma mat_range_mul_of_surjective (h : Surjective B.mulVec) :
    (A * B).mulVecLin.range = A.mulVecLin.range := by
  rw [mulVecLin_mul]
  exact LinearMap.range_comp_of_range_eq_top _ ((mat_range_eq_top B).mpr h)
lemma mat_ker_mul_of_injective (h : Injective A.mulVec) :
    (A * B).mulVecLin.ker = B.mulVecLin.ker := by
  rw [mulVecLin_mul]
  exact LinearMap.ker_comp_of_ker_eq_bot _ ((mat_ker_eq_bot A).mpr h)
variable {C : Matrix l n R}
lemma mat_range_lift (h : C.mulVecLin.range ≤ A.mulVecLin.range) :
    ∃ B : Matrix m n R, A * B = C := by
  choose v hv using show ∀ j, ∃ w, A *ᵥ w = C.col j from (mat_range_le C).mp h
  exact ⟨(of v)ᵀ, Matrix.ext fun i j => congrFun (hv j) i⟩
lemma mat_range_lift_eq [DecidableEq m] [Fintype l] {D : Matrix m l R}
    (hD : D * A = 1) (h : C.mulVecLin.range ≤ A.mulVecLin.range) :
    A * (D * C) = C := by
  obtain ⟨B, rfl⟩ := mat_range_lift h
  rw [← Matrix.mul_assoc D, hD, Matrix.one_mul]
lemma mat_ker_desc_eq [DecidableEq m] {D : Matrix n m R}
    (hD : B * D = 1) (h : B.mulVecLin.ker ≤ C.mulVecLin.ker) :
    C * D * B = C := by
  classical
  have hr : (D * B - (1 : Matrix n n R)).mulVecLin.range ≤ B.mulVecLin.ker := by
    rw [mat_range_le_ker, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      hD, Matrix.one_mul, sub_self]
  have := (mat_range_le_ker ..).mp (hr.trans h)
  rwa [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] at this
lemma mat_ker_desc (hB : Surjective B.mulVec) (h : B.mulVecLin.ker ≤ C.mulVecLin.ker) :
    ∃ A : Matrix l m R, A * B = C := by
  classical
  obtain ⟨D, hD⟩ := mulVec_surjective_iff_exists_right_inverse.mp hB
  exact ⟨_, mat_ker_desc_eq hD h⟩
end
section
variable [Fintype n] [DecidableEq n]
def glSub (a : GL n R) : Submodule R (n → R) ≃o Submodule R (n → R) :=
  Submodule.orderIsoMapComap (glLinear a)
variable (a b : GL n R) (S : Submodule R (n → R))
lemma glSub_eq_map : glSub a S = S.map a.val.mulVecLin := rfl
lemma mem_glSub {v : n → R} : v ∈ glSub a S ↔ (a⁻¹).val *ᵥ v ∈ S :=
  Submodule.mem_map_equiv (e := glLinear a) S
lemma glSub_eq_comap : glSub a S = S.comap (a⁻¹).val.mulVecLin :=
  Submodule.ext fun _ => mem_glSub ..
lemma glSub_inv : glSub (a⁻¹) = (glSub a).symm :=
  OrderIso.ext (funext (glSub_eq_comap (a⁻¹)))
lemma glSub_symm : (glSub a).symm = glSub (a⁻¹) := (glSub_inv a).symm
lemma gl_mem_glSub {v : n → R} : a.val *ᵥ v ∈ glSub a S ↔ v ∈ S := by
  rw [mem_glSub, gl_inv_mulVec_cancel]
lemma glSub_one : glSub 1 S = S := by
  rw [glSub_eq_map, Units.val_one, mulVecLin_one, Submodule.map_id]
lemma glSub_mul : glSub (a * b) S = glSub a (glSub b S) := by
  rw [glSub_eq_map, glSub_eq_map, glSub_eq_map, Units.val_mul, mulVecLin_mul, Submodule.map_comp]
end
section
variable [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable {f f' : Matrix m n R} {a : GL n R} {b : GL m R}
lemma msq_glSub_map (h : f' * a.val = b.val * f) (S : Submodule R (n → R)) :
    glSub b (S.map f.mulVecLin) = (glSub a S).map f'.mulVecLin := by
  rw [glSub_eq_map, glSub_eq_map, ← Submodule.map_comp, ← Submodule.map_comp,
    ← mulVecLin_mul, ← mulVecLin_mul, h]
lemma msq_glSub_comap (h : f' * a.val = b.val * f) (S : Submodule R (m → R)) :
    glSub a (S.comap f.mulVecLin) = (glSub b S).comap f'.mulVecLin := by
  rw [glSub_eq_comap, glSub_eq_comap, ← Submodule.comap_comp, ← Submodule.comap_comp,
    ← mulVecLin_mul, ← mulVecLin_mul, msq_inv h]
lemma msq_glSub_range (h : f' * a.val = b.val * f) :
    glSub b f.mulVecLin.range = f'.mulVecLin.range := by
  rw [glSub_eq_map, ← mat_range_mul, ← h, mat_range_mul_of_surjective (msurj_gl a)]
lemma msq_glSub_ker (h : f' * a.val = b.val * f) :
    glSub a f.mulVecLin.ker = f'.mulVecLin.ker := by
  rw [glSub_eq_comap, ← mat_ker_mul, msq_inv h, mat_ker_mul_of_injective (minj_gl _)]
end
end OAI361461.Groups
end
end
section
noncomputable section
namespace OAI361461.Groups
open Matrix
open Function (Injective Surjective)
variable {n m R : Type*} [CommRing R] [Fintype n]
variable {A B : Matrix n n R} {S T : Submodule R (n → R)}
lemma matStable_iff_le_comap :
    MatStable A S ↔ S ≤ S.comap A.mulVecLin := .rfl
lemma matStable_iff_map_le :
    MatStable A S ↔ S.map A.mulVecLin ≤ S :=
  matStable_iff_le_comap.trans Submodule.map_le_iff_le_comap.symm
lemma MatStable.map_le (h : MatStable A S) : S.map A.mulVecLin ≤ S :=
  matStable_iff_map_le.mp h
lemma MatStable.le_comap (h : MatStable A S) : S ≤ S.comap A.mulVecLin := h
lemma MatStable.mem (h : MatStable A S) {v : n → R} (hv : v ∈ S) : A *ᵥ v ∈ S := h hv
lemma MatStable.mul (h : MatStable A S) (h' : MatStable B S) :
    MatStable (A * B) S :=
  fun v hv => (mulVec_mulVec v A B) ▸ h (h' hv)
lemma MatStable.add (h : MatStable A S) (h' : MatStable B S) :
    MatStable (A + B) S := by
  intro v hv
  rw [add_mulVec]
  exact S.add_mem (h hv) (h' hv)
lemma MatStable.smul (h : MatStable A S) (r : R) :
    MatStable (r • A) S := by
  intro v hv
  rw [smul_mulVec]
  exact S.smul_mem r (h hv)
lemma matStable_one [DecidableEq n] : MatStable 1 S := by
  intro v hv
  rwa [one_mulVec]
lemma matStable_zero : MatStable 0 S := by
  intro v _
  rw [zero_mulVec]
  exact S.zero_mem
def matStabilizer [DecidableEq n] (S : Submodule R (n → R)) :
    Subalgebra R (Matrix n n R) where
  carrier := {A | MatStable A S}
  add_mem' := MatStable.add
  mul_mem' := MatStable.mul
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact matStable_one.smul r
lemma mem_matStabilizer [DecidableEq n] : A ∈ matStabilizer S ↔ MatStable A S := .rfl
lemma matStable_top : MatStable A ⊤ := fun _ _ => trivial
lemma matStable_bot : MatStable A ⊥ :=
  Module.End.invtSubmodule.bot_mem A.mulVecLin
lemma MatStable.inf (h : MatStable A S) (h' : MatStable A T) :
    MatStable A (S ⊓ T) :=
  Module.End.invtSubmodule.inf_mem (f := A.mulVecLin) h h'
lemma MatStable.sup (h : MatStable A S) (h' : MatStable A T) :
    MatStable A (S ⊔ T) :=
  Module.End.invtSubmodule.sup_mem (f := A.mulVecLin) h h'
lemma MatStable.iInf {ι : Sort*} {U : ι → Submodule R (n → R)}
    (h : ∀ i, MatStable A (U i)) : MatStable A (⨅ i, U i) := by
  rw [matStable_iff_map_le]
  exact le_iInf fun i => (Submodule.map_mono (iInf_le U i)).trans (h i).map_le
lemma MatStable.iSup {ι : Sort*} {U : ι → Submodule R (n → R)}
    (h : ∀ i, MatStable A (U i)) : MatStable A (⨆ i, U i) := by
  rw [matStable_iff_le_comap]
  exact iSup_le fun i => (h i).le_comap.trans (Submodule.comap_mono (le_iSup U i))
lemma matStable_span_iff {s : Set (n → R)} :
    MatStable A (Submodule.span R s) ↔ ∀ v ∈ s, A *ᵥ v ∈ Submodule.span R s := by
  rw [matStable_iff_le_comap, Submodule.span_le]
  exact ⟨fun h _ hv => h hv, fun h _ hv => h _ hv⟩
lemma matStable_span_singleton_iff {v : n → R} :
    MatStable A (R ∙ v) ↔ A *ᵥ v ∈ R ∙ v := by
  simp only [matStable_span_iff, Set.mem_singleton_iff, forall_eq]
section
variable [Fintype m] {C : Matrix m m R} {f : Matrix m n R}
variable {U : Submodule R (m → R)}
lemma MatStable.map (h : MatStable A S) (hf : f * A = C * f) :
    MatStable C (S.map f.mulVecLin) := by
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨_, h hv, msq_mulVec hf v⟩
lemma MatStable.comap (h : MatStable C U) (hf : f * A = C * f) :
    MatStable A (U.comap f.mulVecLin) := by
  intro v hv
  change f *ᵥ A *ᵥ v ∈ U
  rw [msq_mulVec hf]
  exact h hv
lemma matStable_range_iff :
    MatStable C f.mulVecLin.range ↔
      (C * f).mulVecLin.range ≤ f.mulVecLin.range := by
  rw [matStable_iff_map_le, mat_range_mul]
omit [Fintype m] in
lemma matStable_ker_iff :
    MatStable A f.mulVecLin.ker ↔
      f.mulVecLin.ker ≤ (f * A).mulVecLin.ker := by
  rw [matStable_iff_le_comap, mat_ker_mul]
lemma matStable_range (h : f * A = C * f) :
    MatStable C f.mulVecLin.range := by
  rw [matStable_range_iff, ← h]
  exact mat_range_mul_le ..
lemma matStable_ker (h : f * A = C * f) :
    MatStable A f.mulVecLin.ker := by
  rw [matStable_ker_iff, h]
  exact mat_le_ker_mul ..
lemma matStable_range_iff_exists :
    MatStable C f.mulVecLin.range ↔ ∃ A : Matrix n n R, f * A = C * f :=
  ⟨fun h => mat_range_lift (matStable_range_iff.mp h),
    fun ⟨_, h⟩ => matStable_range h⟩
lemma matStable_ker_iff_exists (hf : Surjective f.mulVec) :
    MatStable A f.mulVecLin.ker ↔ ∃ C : Matrix m m R, f * A = C * f := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := mat_ker_desc hf (matStable_ker_iff.mp h)
    exact ⟨C, hC.symm⟩
  · rintro ⟨_, h⟩
    exact matStable_ker h
end
section
variable [DecidableEq n] {g : GL n R}
lemma MatStable.inv (h : MatStable g.val S) : MatStable (g⁻¹).val S := by
  let f := S.mapQ S g.val.mulVecLin h.le_comap
  have hf (v) : f (S.mkQ ((g⁻¹).val *ᵥ v)) = S.mkQ v :=
    congrArg (⇑S.mkQ) (gl_mulVec_inv_cancel g v)
  have hi : Injective f := by
    apply OrzechProperty.injective_of_surjective_endomorphism
    intro w
    obtain ⟨v, rfl⟩ := S.mkQ_surjective w
    exact ⟨_, hf v⟩
  intro v hv
  rw [← S.ker_mkQ, LinearMap.mem_ker] at hv ⊢
  exact hi (by rw [hf, hv, map_zero])
lemma MatStable.mem_iff (h : MatStable g.val S) {v : n → R} :
    g.val *ᵥ v ∈ S ↔ v ∈ S :=
  ⟨fun hv => gl_inv_mulVec_cancel g v ▸ h.inv hv, fun hv => h hv⟩
lemma MatStable.comap_eq (h : MatStable g.val S) :
    S.comap g.val.mulVecLin = S :=
  Submodule.ext fun _ => h.mem_iff
lemma MatStable.glSub_eq (h : MatStable g.val S) :
    glSub g S = S :=
  (glSub_eq_comap g S).trans h.inv.comap_eq
lemma MatStable.map_eq (h : MatStable g.val S) :
    S.map g.val.mulVecLin = S := h.glSub_eq
lemma matStable_iff_glSub :
    MatStable g.val S ↔ glSub g S = S :=
  ⟨fun h => h.glSub_eq, fun h => matStable_iff_map_le.mpr h.le⟩
open scoped Pointwise
lemma glSub_eq_smul (g : GL n R) (S : Submodule R (n → R)) :
    glSub g S = g • S := rfl
def glSubStabilizer (S : Submodule R (n → R)) : Subgroup (GL n R) :=
  MulAction.stabilizer _ S
lemma mem_glSubStabilizer :
    g ∈ glSubStabilizer S ↔ MatStable g.val S :=
  matStable_iff_glSub.symm
end
lemma exists_gl_of_range_eq [DecidableEq n]
    {i j : Matrix m n R} (hi : Injective i.mulVec) (hj : Injective j.mulVec)
    (h : i.mulVecLin.range = j.mulVecLin.range) :
    ∃ a : GL n R, i * a.val = j := by
  obtain ⟨A, hA⟩ := mat_range_lift h.ge
  obtain ⟨B, hB⟩ := mat_range_lift h.le
  refine ⟨⟨A, B, mat_cancel_left hi ?_, mat_cancel_left hj ?_⟩, hA⟩
  · rw [← Matrix.mul_assoc, hA, hB, Matrix.mul_one]
  · rw [← Matrix.mul_assoc, hB, hA, Matrix.mul_one]
variable [Fintype m] [DecidableEq m]
lemma exists_gl_of_ker_eq {p q : Matrix m n R}
    (hp : Surjective p.mulVec) (hq : Surjective q.mulVec)
    (h : p.mulVecLin.ker = q.mulVecLin.ker) :
    ∃ b : GL m R, b.val * p = q := by
  obtain ⟨A, hA⟩ := mat_ker_desc hp h.le
  obtain ⟨B, hB⟩ := mat_ker_desc hq h.ge
  refine ⟨⟨A, B, mat_cancel_right hq ?_, mat_cancel_right hp ?_⟩, hA⟩
  · rw [Matrix.mul_assoc, hB, hA, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hA, hB, Matrix.one_mul]
variable [DecidableEq n] {f f' : Matrix m n R} {a : GL n R} {b : GL m R}
lemma exists_msq_of_glSub_range (hi : Injective f.mulVec) (hi' : Injective f'.mulVec)
    (h : glSub b f.mulVecLin.range = f'.mulVecLin.range) :
    ∃ a : GL n R, f' * a.val = b.val * f :=
  exists_gl_of_range_eq hi' (minj_mul (minj_gl b) hi) (by rw [mat_range_mul]; exact h.symm)
lemma exists_msq_of_glSub_ker (hs : Surjective f.mulVec) (hs' : Surjective f'.mulVec)
    (h : glSub a f.mulVecLin.ker = f'.mulVecLin.ker) :
    ∃ b : GL m R, f' * a.val = b.val * f := by
  have he : f.mulVecLin.ker = (f' * a.val).mulVecLin.ker := by
    rw [mat_ker_mul, ← h]
    exact ((glSub a).symm_apply_apply _).symm
  obtain ⟨b, hb⟩ := exists_gl_of_ker_eq hs (msurj_mul hs' (msurj_gl a)) he
  exact ⟨b, hb.symm⟩
lemma MatStable.lift_gl (h : MatStable b.val f.mulVecLin.range)
    (hi : Injective f.mulVec) :
    ∃ a : GL n R, f * a.val = b.val * f :=
  exists_msq_of_glSub_range hi hi h.glSub_eq
lemma MatStable.desc_gl (h : MatStable a.val f.mulVecLin.ker)
    (hs : Surjective f.mulVec) :
    ∃ b : GL m R, f * a.val = b.val * f :=
  exists_msq_of_glSub_ker hs hs h.glSub_eq
variable {G : Type*} [Monoid G]
lemma exists_lift_gl (ρ : G →* GL m R)
    (hi : Injective f.mulVec) (h : ∀ g, MatStable (ρ g).val f.mulVecLin.range) :
    ∃ σ : G →* GL n R, ∀ g, f * (σ g).val = (ρ g).val * f := by
  choose σ hσ using fun g => (h g).lift_gl hi
  refine ⟨{ toFun := σ, map_one' := ?_, map_mul' := ?_ }, hσ⟩
  · refine Units.ext (mat_cancel_left hi ?_)
    rw [hσ, map_one, Units.val_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
  · intro g g'
    refine Units.ext (mat_cancel_left hi ?_)
    rw [hσ, map_mul, Units.val_mul, Units.val_mul]
    exact (msq_mul (hσ _) (hσ _)).symm
lemma exists_desc_gl (ρ : G →* GL n R)
    (hs : Surjective f.mulVec) (h : ∀ g, MatStable (ρ g).val f.mulVecLin.ker) :
    ∃ σ : G →* GL m R, ∀ g, f * (ρ g).val = (σ g).val * f := by
  choose σ hσ using fun g => (h g).desc_gl hs
  refine ⟨{ toFun := σ, map_one' := ?_, map_mul' := ?_ }, hσ⟩
  · refine Units.ext (mat_cancel_right hs ?_)
    rw [← hσ, map_one, Units.val_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
  · intro g g'
    refine Units.ext (mat_cancel_right hs ?_)
    rw [← hσ, map_mul, Units.val_mul, Units.val_mul]
    exact msq_mul (hσ _) (hσ _)
end OAI361461.Groups
end
end
section
section
namespace OAI361461.MatrixApprox
open scoped Kronecker
theorem rank_kronecker {K m n p q : Type*} [Field K]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n K) (B : Matrix p q K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  let bm := Pi.basisFun K m
  let bn := Pi.basisFun K n
  let bp := Pi.basisFun K p
  let bq := Pi.basisFun K q
  rw [(A ⊗ₖ B).rank_eq_finrank_range_toLin (bm.tensorProduct bp) (bn.tensorProduct bq),
    Matrix.toLin_kronecker, A.rank_eq_finrank_range_toLin bm bn,
    B.rank_eq_finrank_range_toLin bp bq, TensorProduct.range_map, ← TensorProduct.range_mapIncl,
    LinearMap.finrank_range_of_inj (Module.Flat.tensorProduct_mapIncl_injective_of_right _ _),
    Module.finrank_tensorProduct]
end OAI361461.MatrixApprox
end
end
section
noncomputable section
namespace OAI361461.Groups
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective)
open MatrixApprox
variable {l m n p R K : Type*} [CommRing R] [Field K]
section
lemma basisMap_toMatrix [DecidableEq n] (e : n ≃ m) :
    basisMap R e = e.symm.toPEquiv.toMatrix := by
  classical
  ext i j
  simp only [basisMap_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_some_iff, e.symm_apply_eq]
lemma msq_basisMap [Fintype m] [Fintype p] (e : m ≃ l) (d : n ≃ p)
    (A : Matrix m n R) :
    basisMap R e * A = reindex e d A * basisMap R d := by
  rw [basisMap_mul, mul_basisMap]
  ext
  simp
lemma msq_glReindex [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : n ≃ m) (a : GL n R) :
    basisMap R e * a.val = (glReindex e a).val * basisMap R e :=
  msq_basisMap e e _
variable [Fintype m]
lemma basisMap_transpose_mulVec (f : n → m) (v : m → R) :
    (basisMap R f)ᵀ *ᵥ v = v ∘ f := by
  classical
  ext
  simp [mulVec, dotProduct, basisMap_apply]
lemma basisMap_mulVec_equiv (e : m ≃ n) (v : m → R) :
    basisMap R e *ᵥ v = v ∘ e.symm := by
  simpa only [basisMap_transpose, Equiv.symm_symm] using basisMap_transpose_mulVec e.symm v
lemma basisMap_symm_mul [DecidableEq n] (e : n ≃ m) :
    basisMap R e.symm * basisMap R e = 1 := by
  rw [← basisMap_transpose, basisMap_left_inv e.injective]
lemma basisMap_mul_symm [DecidableEq n] (e : m ≃ n) :
    basisMap R e * basisMap R e.symm = 1 :=
  basisMap_symm_mul e.symm
lemma mbij_basisMap [Fintype n] (e : m ≃ n) :
    Bijective (basisMap R e).mulVec := by
  classical
  exact ⟨minj_of_leftInverse (basisMap_symm_mul e),
    msurj_of_rightInverse (basisMap_mul_symm e)⟩
end
variable [Fintype m] [Fintype n]
lemma minj_transpose {A : Matrix m n K} :
    Injective Aᵀ.mulVec ↔ Surjective A.mulVec := by
  rw [injective_mulVec_iff_rank, surjective_mulVec_iff_rank, rank_transpose]
lemma msurj_transpose {A : Matrix m n K} :
    Surjective Aᵀ.mulVec ↔ Injective A.mulVec :=
  (minj_transpose (A := Aᵀ)).symm
lemma minj_iff_leftInverse [DecidableEq n] {A : Matrix m n K} :
    Injective A.mulVec ↔ ∃ B : Matrix n m K, B * A = 1 := by
  refine ⟨?_, fun ⟨_, h⟩ => minj_of_leftInverse h⟩
  rw [← msurj_transpose, mulVec_surjective_iff_exists_right_inverse]
  rintro ⟨C, hC⟩
  exact ⟨Cᵀ, by simpa using congrArg transpose hC⟩
section
variable [Fintype l] [Fintype p]
variable {A : Matrix m n K} {B : Matrix l p K}
lemma minj_kronecker (hA : Injective A.mulVec) (hB : Injective B.mulVec) :
    Injective (A ⊗ₖ B).mulVec := by
  rw [injective_mulVec_iff_rank] at *
  rw [rank_kronecker, hA, hB, Fintype.card_prod]
lemma msurj_kronecker (hA : Surjective A.mulVec) (hB : Surjective B.mulVec) :
    Surjective (A ⊗ₖ B).mulVec := by
  rw [surjective_mulVec_iff_rank] at *
  rw [rank_kronecker, hA, hB, Fintype.card_prod]
lemma mbij_kronecker (hA : Bijective A.mulVec) (hB : Bijective B.mulVec) :
    Bijective (A ⊗ₖ B).mulVec :=
  ⟨minj_kronecker hA.1 hB.1, msurj_kronecker hA.2 hB.2⟩
end
section
variable [Fintype p] {A : Matrix l n R} {B : Matrix m p R}
omit [Fintype m]
lemma fromBlocks_mulVec_eq (A : Matrix l n R) (B : Matrix m p R) :
    (fromBlocks A 0 0 B).mulVec =
      vecSumEquiv l m R ∘ Prod.map A.mulVec B.mulVec ∘ (vecSumEquiv n p R).symm := by
  funext x
  obtain ⟨w, rfl⟩ := (vecSumEquiv n p R).surjective x
  rw [Function.comp_apply, Function.comp_apply, LinearEquiv.symm_apply_apply]
  exact fromBlocks_mulVec_vecSumEquiv ..
lemma minj_sum (hA : Injective A.mulVec) (hB : Injective B.mulVec) :
    Injective (fromBlocks A 0 0 B).mulVec := by
  rw [fromBlocks_mulVec_eq]
  exact (vecSumEquiv ..).injective.comp ((hA.prodMap hB).comp (vecSumEquiv ..).symm.injective)
lemma msurj_sum (hA : Surjective A.mulVec) (hB : Surjective B.mulVec) :
    Surjective (fromBlocks A 0 0 B).mulVec := by
  rw [fromBlocks_mulVec_eq]
  exact (vecSumEquiv ..).surjective.comp ((hA.prodMap hB).comp (vecSumEquiv ..).symm.surjective)
lemma mbij_sum (hA : Bijective A.mulVec) (hB : Bijective B.mulVec) :
    Bijective (fromBlocks A 0 0 B).mulVec := by
  rw [fromBlocks_mulVec_eq]
  exact (vecSumEquiv ..).bijective.comp ((hA.prodMap hB).comp (vecSumEquiv ..).symm.bijective)
end
open Module (finrank)
lemma exists_minj_range (S : Submodule K (m → K)) (h : finrank K S = Fintype.card n) :
    ∃ A : Matrix m n K, Injective A.mulVec ∧ A.mulVecLin.range = S := by
  classical
  let e := LinearEquiv.ofFinrankEq (R := K) (n → K) S (by rw [Module.finrank_pi, h])
  obtain ⟨A, hA⟩ := toLin'.surjective (S.subtype.comp e.toLinearMap)
  refine ⟨A, ?_, ?_⟩
  · change Injective (toLin' A)
    rw [hA]
    exact S.subtype_injective.comp e.injective
  · rw [← toLin'_apply', hA,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective),
      Submodule.range_subtype]
lemma minj_exists_rows_unit [DecidableEq n] {A : Matrix m n K} (h : Injective A.mulVec) :
    ∃ f : n ↪ m, IsUnit (A.submatrix f id) := by
  obtain ⟨f, hf⟩ := A.exists_independent_rows ((injective_mulVec_iff_rank A).mp h).ge
  exact ⟨f, linearIndependent_rows_iff_isUnit.mp hf⟩
lemma exists_mat_pivot [DecidableEq n] (S : Submodule K (m → K))
    (h : finrank K S = Fintype.card n) :
    ∃ (A : Matrix m n K) (f : n ↪ m),
      Injective A.mulVec ∧ A.mulVecLin.range = S ∧ A.submatrix f id = 1 := by
  obtain ⟨B, hi, rfl⟩ := exists_minj_range S h
  obtain ⟨f, u, hu⟩ := minj_exists_rows_unit hi
  refine ⟨B * (u⁻¹).val, f, minj_mul hi (minj_gl _),
    mat_range_mul_of_surjective (msurj_gl _), ?_⟩
  change B.submatrix f id * (u⁻¹).val = 1
  rw [← hu, Units.mul_inv]
omit [Fintype m] in
lemma mat_pivot_unique [DecidableEq n] {f : n → m} {A B : Matrix m n R}
    (hA : A.submatrix f id = 1) (hB : B.submatrix f id = 1)
    (h : A.mulVecLin.range ≤ B.mulVecLin.range) : A = B := by
  obtain ⟨C, rfl⟩ := mat_range_lift h
  change B.submatrix f id * C = 1 at hA
  rw [hB, Matrix.one_mul] at hA
  rw [hA, Matrix.mul_one]
lemma finrank_glSub [DecidableEq n] (g : GL n K) (S : Submodule K (n → K)) :
    finrank K (glSub g S) = finrank K S :=
  (LinearEquiv.finrank_map_eq (glLinear g) S)
def dotPerp (S : Submodule R (n → R)) : Submodule R (n → R) :=
  S.dualAnnihilator.comap (dotProductBilin R R)
lemma dotPerp_eq_comap [DecidableEq n] (S : Submodule R (n → R)) :
    dotPerp S = S.dualAnnihilator.comap (dotProductEquiv R n).toLinearMap := rfl
section
variable {S T : Submodule R (n → R)}
lemma mem_dotPerp {v : n → R} :
    v ∈ dotPerp S ↔ ∀ w ∈ S, v ⬝ᵥ w = 0 :=
  Submodule.mem_dualAnnihilator _
lemma dotPerp_anti (h : S ≤ T) : dotPerp T ≤ dotPerp S :=
  fun _ hv => mem_dotPerp.mpr fun _ hw => mem_dotPerp.mp hv _ (h hw)
lemma le_dotPerp_of_le_dotPerp (h : T ≤ dotPerp S) : S ≤ dotPerp T :=
  fun _ hv => mem_dotPerp.mpr fun _ hw =>
    (dotProduct_comm ..).trans (mem_dotPerp.mp (h hw) _ hv)
lemma le_dotPerp : S ≤ dotPerp T ↔ T ≤ dotPerp S :=
  ⟨le_dotPerp_of_le_dotPerp, le_dotPerp_of_le_dotPerp⟩
lemma le_dotPerp_dotPerp (S : Submodule R (n → R)) : S ≤ dotPerp (dotPerp S) :=
  le_dotPerp_of_le_dotPerp le_rfl
lemma dotPerp_sup (S T : Submodule R (n → R)) :
    dotPerp (S ⊔ T) = dotPerp S ⊓ dotPerp T := by
  apply eq_of_forall_le_iff
  intro U
  rw [le_dotPerp, sup_le_iff, le_inf_iff]
  exact and_congr le_dotPerp le_dotPerp
lemma dotPerp_iSup {ι : Sort*} (S : ι → Submodule R (n → R)) :
    dotPerp (⨆ i, S i) = ⨅ i, dotPerp (S i) := by
  apply eq_of_forall_le_iff
  intro U
  rw [le_dotPerp, iSup_le_iff, le_iInf_iff]
  exact forall_congr' fun _ => le_dotPerp
lemma dotPerp_bot : dotPerp (⊥ : Submodule R (n → R)) = ⊤ :=
  top_unique (le_dotPerp_of_le_dotPerp bot_le)
lemma dotPerp_top : dotPerp (⊤ : Submodule R (n → R)) = ⊥ := by
  classical
  refine bot_unique fun v hv => ?_
  change v = 0
  funext i
  simpa using mem_dotPerp.mp hv (Pi.single i 1) trivial
lemma dotPerp_map (S : Submodule R (n → R)) (A : Matrix m n R) :
    dotPerp (S.map A.mulVecLin) = (dotPerp S).comap Aᵀ.mulVecLin := by
  ext v
  rw [mem_dotPerp, Submodule.mem_comap, mem_dotPerp, mulVecLin_apply]
  simp only [transpose_mulVec_dotProduct]
  refine ⟨fun h w hw => h _ ⟨w, hw, rfl⟩, ?_⟩
  rintro h _ ⟨w, hw, rfl⟩
  exact h w hw
lemma dotPerp_range (A : Matrix m n R) :
    dotPerp A.mulVecLin.range = Aᵀ.mulVecLin.ker := by
  rw [← Submodule.map_top, dotPerp_map, dotPerp_top, Submodule.comap_bot]
lemma dotPerp_glSub [DecidableEq n] (g : GL n R) (S : Submodule R (n → R)) :
    dotPerp (glSub g S) = glSub (glDual g) (dotPerp S) := by
  rw [glSub_eq_map, dotPerp_map, glSub_eq_comap, glDual_inv_val]
lemma MatStable.dotPerp_transpose {A : Matrix n n R} (h : MatStable A S) :
    MatStable Aᵀ (dotPerp S) := by
  rw [matStable_iff_le_comap, ← dotPerp_map]
  exact dotPerp_anti h.map_le
lemma MatStable.dotPerp_dual [DecidableEq n] {g : GL n R} (h : MatStable g.val S) :
    MatStable (glDual g).val (dotPerp S) :=
  h.inv.dotPerp_transpose
end
lemma finrank_add_finrank_dotPerp (S : Submodule K (n → K)) :
    finrank K S + finrank K (dotPerp S) = Fintype.card n := by
  classical
  rw [dotPerp_eq_comap, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    Subspace.finrank_add_finrank_dualAnnihilator_eq, Module.finrank_pi]
@[simp]
lemma dotPerp_dotPerp (S : Submodule K (n → K)) : dotPerp (dotPerp S) = S := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (le_dotPerp_dotPerp S)
  rw [← add_left_inj (finrank K (dotPerp S)), finrank_add_finrank_dotPerp,
    add_comm, finrank_add_finrank_dotPerp]
lemma dotPerp_injective : Injective (dotPerp (R := K) (n := n)) :=
  Function.Involutive.injective dotPerp_dotPerp
lemma dotPerp_le_iff {S T : Submodule K (n → K)} :
    dotPerp S ≤ dotPerp T ↔ T ≤ S := by rw [le_dotPerp, dotPerp_dotPerp]
lemma dotPerp_inf (S T : Submodule K (n → K)) :
    dotPerp (S ⊓ T) = dotPerp S ⊔ dotPerp T := by
  apply dotPerp_injective
  rw [dotPerp_dotPerp, dotPerp_sup, dotPerp_dotPerp, dotPerp_dotPerp]
lemma dotPerp_iInf {ι : Sort*} (S : ι → Submodule K (n → K)) :
    dotPerp (⨅ i, S i) = ⨆ i, dotPerp (S i) := by
  apply dotPerp_injective
  simp only [dotPerp_iSup, dotPerp_dotPerp]
lemma dotPerp_comap (S : Submodule K (m → K)) (A : Matrix m n K) :
    dotPerp (S.comap A.mulVecLin) = (dotPerp S).map Aᵀ.mulVecLin := by
  apply dotPerp_injective
  rw [dotPerp_dotPerp, dotPerp_map, dotPerp_dotPerp, transpose_transpose]
lemma dotPerp_ker (A : Matrix m n K) :
    dotPerp A.mulVecLin.ker = Aᵀ.mulVecLin.range := by
  apply dotPerp_injective
  rw [dotPerp_dotPerp, dotPerp_range, transpose_transpose]
lemma mat_ker_le_iff_exists_mul [Fintype l]
    {B : Matrix m n K} {C : Matrix l n K} :
    B.mulVecLin.ker ≤ C.mulVecLin.ker ↔ ∃ A : Matrix l m K, A * B = C := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [← dotPerp_le_iff, dotPerp_ker, dotPerp_ker] at h
    obtain ⟨A, hA⟩ := mat_range_lift h
    exact ⟨Aᵀ, by simpa using congrArg transpose hA⟩
  · rintro ⟨A, rfl⟩
    exact mat_le_ker_mul ..
open Function (Exact)
lemma mat_exact_iff {A : Matrix m n R} {B : Matrix l m R} :
    Exact A.mulVec B.mulVec ↔ B.mulVecLin.ker = A.mulVecLin.range :=
  LinearMap.exact_iff (f := A.mulVecLin) (g := B.mulVecLin)
lemma mat_exact_mul {A : Matrix m n R} {B : Matrix l m R} (h : Exact A.mulVec B.mulVec) :
    B * A = 0 :=
  (mat_range_le_ker ..).mp (mat_exact_iff.mp h).ge
lemma mat_exact_transpose [Fintype l] {A : Matrix m n K} {B : Matrix l m K} :
    Exact Bᵀ.mulVec Aᵀ.mulVec ↔ Exact A.mulVec B.mulVec := by
  rw [mat_exact_iff, mat_exact_iff, ← dotPerp_range, ← dotPerp_ker,
    dotPerp_injective.eq_iff, eq_comm]
end OAI361461.Groups
end
end
section
noncomputable section
namespace OAI361461.Groups
open Matrix
open scoped Kronecker
open Function (Injective Surjective)
open MatrixApprox
open Module (finrank)
variable {K : Type} [Field K] [Algebra K ℂ]
class TwistSMul (X : Type) [HasSigma X] [SMul ℂ X] : Prop where
  twist_smul : ∀ (σ : GalC) (c : ℂ) (x : X), twist σ (c • x) = (twist σ c) • twist σ x
export TwistSMul (twist_smul)
instance : TwistSMul ℂ where
  twist_smul := twist_mul
instance {ι : Type} {X : ι → Type} [∀ i, HasSigma (X i)] [∀ i, SMul ℂ (X i)]
    [∀ i, TwistSMul (X i)] : TwistSMul (∀ i, X i) where
  twist_smul σ c x := funext fun i => twist_smul σ c (x i)
instance {m n X : Type} [HasSigma X] [SMul ℂ X] [TwistSMul X] :
    TwistSMul (Matrix m n X) :=
  inferInstanceAs (TwistSMul (m → n → X))
lemma IsRationalPoint.csmul {X : Type} [HasSigma X] [SMul ℂ X] [TwistSMul X]
    {c : ℂ} {x : X} (hc : IsRationalPoint K c) (hx : IsRationalPoint K x) :
    IsRationalPoint K (c • x) := by
  intro σ h
  rw [twist_smul, hc σ h, hx σ h]
section
variable {X : Type} [HasSigma X] [AddCommMonoid X] [Module ℂ X] [TwistAdd X] [TwistSMul X]
local instance _linst_of_ringEquiv.{_su0, _su1} {R₁ : Type _su0} {R₂ : Type _su1} [Semiring R₁] [Semiring R₂] (e : R₁ ≃+* R₂) : RingHomInvPair (e : R₁ →+* R₂) (e.symm : R₂ →+* R₁) := RingHomInvPair.of_ringEquiv e
local instance _linst_of_ringEquiv_symm.{_su0, _su1} {R₁ : Type _su0} {R₂ : Type _su1} [Semiring R₁] [Semiring R₂] (e : R₁ ≃+* R₂) : RingHomInvPair (e.symm : R₂ →+* R₁) (e : R₁ →+* R₂) := RingHomInvPair.of_ringEquiv_symm e
def twistSemiLinear (σ : GalC) : X ≃ₛₗ[(σ : ℂ →+* ℂ)] X where
  __ := twistAddEquiv σ
  map_smul' := twist_smul σ
lemma twistSemiLinear_apply (σ : GalC) (x : X) :
    twistSemiLinear σ x = twist σ x := rfl
def twistSub (σ : GalC) : Submodule ℂ X ≃o Submodule ℂ X :=
  Submodule.orderIsoMapComap (twistSemiLinear σ)
variable (σ : GalC) (S : Submodule ℂ X)
lemma coe_twistSub : (twistSub σ S : Set X) = twist σ '' SetLike.coe S := rfl
lemma mem_twistSub {x : X} :
    x ∈ twistSub σ S ↔ twist σ.symm x ∈ S :=
  Submodule.mem_map_equiv (e := twistSemiLinear σ) S
lemma twist_mem_twistSub {x : X} :
    twist σ x ∈ twistSub σ S ↔ x ∈ S := by rw [mem_twistSub, twist_symm_twist]
lemma symm_twistSub : (twistSub (X := X) σ).symm = twistSub σ.symm :=
  OrderIso.ext (funext fun S => Submodule.ext fun _ => (mem_twistSub σ.symm S).symm)
lemma twistSub_trans (σ τ : GalC) (S : Submodule ℂ X) :
    twistSub (σ.trans τ) S = twistSub τ (twistSub σ S) := by
  apply SetLike.coe_injective
  rw [coe_twistSub, coe_twistSub, coe_twistSub, Set.image_image,
    funext (twist_trans σ τ : ∀ x : X, _)]
lemma twistSub_span (s : Set X) :
    twistSub σ (Submodule.span ℂ s) = Submodule.span ℂ (twist σ '' s) :=
  Submodule.map_span (twistSemiLinear σ).toLinearMap _
variable {σ S}
lemma DefinedOver.twistSub_eq (h : DefinedOver K (SetLike.coe S)) (hσ : Fixes σ K) :
    twistSub σ S = S :=
  SetLike.coe_injective ((coe_twistSub σ S).trans (h.image_twist hσ))
lemma definedOver_iff_twistSub :
    DefinedOver K (SetLike.coe S) ↔ ∀ σ, Fixes σ K → twistSub σ S = S := by
  refine ⟨fun h _ hσ => h.twistSub_eq hσ, fun h σ hσ x hx => ?_⟩
  change twist σ x ∈ S
  rw [← h σ hσ, twist_mem_twistSub]
  exact hx
lemma DefinedOver.sub_span {s : Set X} (hs : DefinedOver K s) :
    DefinedOver K (SetLike.coe (Submodule.span ℂ s)) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [twistSub_span, hs.image_twist hσ]
lemma IsRationalPoint.definedOver_span {x : X} (hx : IsRationalPoint K x) :
    DefinedOver K (SetLike.coe (ℂ ∙ x)) :=
  (definedOver_singleton_iff.mpr hx).sub_span
lemma definedOver_sub_top :
    DefinedOver K (SetLike.coe (⊤ : Submodule ℂ X)) :=
  definedOver_iff_twistSub.mpr fun _ _ => map_top _
lemma definedOver_sub_bot :
    DefinedOver K (SetLike.coe (⊥ : Submodule ℂ X)) :=
  definedOver_iff_twistSub.mpr fun _ _ => map_bot _
lemma DefinedOver.sub_sup {T : Submodule ℂ X}
    (h : DefinedOver K (SetLike.coe S)) (h' : DefinedOver K (SetLike.coe T)) :
    DefinedOver K (SetLike.coe (S ⊔ T)) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [map_sup, h.twistSub_eq hσ, h'.twistSub_eq hσ]
lemma DefinedOver.sub_iSup {ι : Sort*} {U : ι → Submodule ℂ X}
    (h : ∀ i, DefinedOver K (SetLike.coe (U i))) :
    DefinedOver K (SetLike.coe (⨆ i, U i)) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [map_iSup]
  exact iSup_congr fun i => (h i).twistSub_eq hσ
lemma DefinedOver.sub_inf {T : Submodule ℂ X}
    (h : DefinedOver K (SetLike.coe S)) (h' : DefinedOver K (SetLike.coe T)) :
    DefinedOver K (SetLike.coe (S ⊓ T)) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [map_inf, h.twistSub_eq hσ, h'.twistSub_eq hσ]
lemma DefinedOver.sub_iInf {ι : Sort*} {U : ι → Submodule ℂ X}
    (h : ∀ i, DefinedOver K (SetLike.coe (U i))) :
    DefinedOver K (SetLike.coe (⨅ i, U i)) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [map_iInf]
  exact iInf_congr fun i => (h i).twistSub_eq hσ
end
variable {l m n p : Type}
lemma twist_basisMap (σ : GalC) (f : n → m) :
    twist σ (basisMap ℂ f) = basisMap ℂ f :=
  basisMap_map ℂ f σ
lemma isRationalPoint_basisMap (f : n → m) :
    IsRationalPoint K (basisMap ℂ f) :=
  fun σ _ => twist_basisMap σ f
lemma twist_kronecker (σ : GalC) (A : Matrix m n ℂ) (B : Matrix l p ℂ) :
    twist σ (A ⊗ₖ B) = twist σ A ⊗ₖ twist σ B := by
  ext
  exact map_mul σ _ _
lemma twist_vecTensor (σ : GalC) (v : n → ℂ) (w : m → ℂ) :
    twist σ (vecTensor v w) = vecTensor (twist σ v) (twist σ w) :=
  funext fun _ => map_mul σ _ _
lemma twist_fromRows (σ : GalC) (A : Matrix m n ℂ) (B : Matrix l n ℂ) :
    twist σ (fromRows A B) = fromRows (twist σ A) (twist σ B) :=
  fromRows_map A B σ
lemma twist_fromCols (σ : GalC) (A : Matrix m n ℂ) (B : Matrix m p ℂ) :
    twist σ (fromCols A B) = fromCols (twist σ A) (twist σ B) :=
  fromCols_map A B σ
lemma twist_submatrix (σ : GalC) (A : Matrix m n ℂ) (f : l → m) (g : p → n) :
    twist σ (A.submatrix f g) = (twist σ A).submatrix f g := rfl
namespace IsRationalPoint
variable {A : Matrix m n ℂ}
lemma mat_mul [Fintype n] {B : Matrix n p ℂ} (h : IsRationalPoint K A)
    (h' : IsRationalPoint K B) : IsRationalPoint K (A * B) := by
  intro σ hσ
  rw [twist_matrix_mul, h σ hσ, h' σ hσ]
lemma mulVec [Fintype n] {B : n → ℂ} (h : IsRationalPoint K A)
    (h' : IsRationalPoint K B) : IsRationalPoint K (A *ᵥ B) := by
  intro σ hσ
  rw [twist_matrix_mulVec, h σ hσ, h' σ hσ]
lemma kronecker {B : Matrix l p ℂ} (h : IsRationalPoint K A)
    (h' : IsRationalPoint K B) : IsRationalPoint K (A ⊗ₖ B) := by
  intro σ hσ
  rw [twist_kronecker, h σ hσ, h' σ hσ]
lemma fromRows {B : Matrix l n ℂ} (h : IsRationalPoint K A)
    (h' : IsRationalPoint K B) : IsRationalPoint K (fromRows A B) := by
  intro σ hσ
  rw [twist_fromRows, h σ hσ, h' σ hσ]
lemma fromCols {B : Matrix m p ℂ} (h : IsRationalPoint K A)
    (h' : IsRationalPoint K B) : IsRationalPoint K (fromCols A B) := by
  intro σ hσ
  rw [twist_fromCols, h σ hσ, h' σ hσ]
lemma fromBlocks {B : Matrix m p ℂ} {C : Matrix l n ℂ} {D : Matrix l p ℂ}
    (hA : IsRationalPoint K A) (hB : IsRationalPoint K B)
    (hC : IsRationalPoint K C) (hD : IsRationalPoint K D) :
    IsRationalPoint K (fromBlocks A B C D) := by
  rw [← fromRows_fromCols_eq_fromBlocks]
  exact (hA.fromCols hB).fromRows (hC.fromCols hD)
lemma transpose (h : IsRationalPoint K A) : IsRationalPoint K Aᵀ := by
  intro σ hσ
  rw [twist_matrix_transpose, h σ hσ]
lemma submatrix (h : IsRationalPoint K A) (f : l → m) (g : p → n) :
    IsRationalPoint K (A.submatrix f g) := by
  intro σ hσ
  rw [twist_submatrix, h σ hσ]
lemma col (h : IsRationalPoint K A) (j : n) : IsRationalPoint K (A.col j) :=
  isRationalPoint_pi_iff.mpr fun i => isRationalPoint_matrix_iff.mp h i j
lemma vecTensor {v : n → ℂ} {w : m → ℂ}
    (h : IsRationalPoint K v) (h' : IsRationalPoint K w) :
    IsRationalPoint K (vecTensor v w) := by
  intro σ hσ
  rw [twist_vecTensor, h σ hσ, h' σ hσ]
lemma gl_val [Fintype n] [DecidableEq n] {g : GL n ℂ} (h : IsRationalPoint K g) :
    IsRationalPoint K g.val :=
  isRationalPoint_gl_iff.mp h
lemma mat_cancel_left [Fintype n] {B : Matrix n p ℂ}
    (hA : IsRationalPoint K A) (hi : Injective A.mulVec)
    (h : IsRationalPoint K (A * B)) : IsRationalPoint K B := by
  intro σ hσ
  specialize h σ hσ
  rw [twist_matrix_mul, hA σ hσ] at h
  exact Groups.mat_cancel_left hi h
lemma mat_cancel_right [Fintype n] [Fintype m] {B : Matrix l m ℂ}
    (hA : IsRationalPoint K A) (hs : Surjective A.mulVec)
    (h : IsRationalPoint K (B * A)) : IsRationalPoint K B := by
  intro σ hσ
  specialize h σ hσ
  rw [twist_matrix_mul, hA σ hσ] at h
  exact Groups.mat_cancel_right hs h
end IsRationalPoint
variable [Fintype n]
lemma twistSub_map (σ : GalC) (A : Matrix m n ℂ) (S : Submodule ℂ (n → ℂ)) :
    twistSub σ (S.map A.mulVecLin) =
      (twistSub σ S).map (twist σ A).mulVecLin := by
  apply SetLike.coe_injective
  rw [coe_twistSub, Submodule.map_coe, Submodule.map_coe, coe_twistSub,
    Set.image_image, Set.image_image]
  exact congrArg (· '' (SetLike.coe S)) (funext (twist_matrix_mulVec σ A))
lemma twistSub_comap (σ : GalC) (A : Matrix m n ℂ) (S : Submodule ℂ (m → ℂ)) :
    twistSub σ (S.comap A.mulVecLin) =
      (twistSub σ S).comap (twist σ A).mulVecLin := by
  ext
  rw [mem_twistSub, Submodule.mem_comap, Submodule.mem_comap, mem_twistSub,
    mulVecLin_apply, mulVecLin_apply, twist_matrix_mulVec, twist_symm_twist]
lemma twistSub_range (σ : GalC) (A : Matrix m n ℂ) :
    twistSub σ A.mulVecLin.range = (twist σ A).mulVecLin.range := by
  rw [← Submodule.map_top, twistSub_map, map_top, Submodule.map_top]
lemma twistSub_ker (σ : GalC) (A : Matrix m n ℂ) :
    twistSub σ A.mulVecLin.ker = (twist σ A).mulVecLin.ker := by
  rw [← Submodule.comap_bot, twistSub_comap, map_bot, Submodule.comap_bot]
lemma twistSub_glSub [DecidableEq n] (σ : GalC) (g : GL n ℂ) (S : Submodule ℂ (n → ℂ)) :
    twistSub σ (glSub g S) = glSub (twist σ g) (twistSub σ S) :=
  twistSub_map ..
lemma twistSub_dotPerp (σ : GalC) (S : Submodule ℂ (n → ℂ)) :
    twistSub σ (dotPerp S) = dotPerp (twistSub σ S) := by
  obtain ⟨A, _, h⟩ := exists_minj_range S (Fintype.card_fin _).symm
  rw [← h, twistSub_range, dotPerp_range, dotPerp_range, twistSub_ker,
    twist_matrix_transpose]
variable {S : Submodule ℂ (n → ℂ)} {T : Submodule ℂ (m → ℂ)} {A : Matrix m n ℂ}
lemma matStable_twist_iff {B : Matrix n n ℂ} (σ : GalC) :
    MatStable (twist σ B) (twistSub σ S) ↔ MatStable B S := by
  rw [matStable_iff_map_le, matStable_iff_map_le, ← twistSub_map, OrderIso.le_iff_le]
lemma MatStable.twist {B : Matrix n n ℂ} (h : MatStable B S) (σ : GalC) :
    MatStable (twist σ B) (twistSub σ S) :=
  (matStable_twist_iff σ).mpr h
lemma DefinedOver.mat_map (h : DefinedOver K (SetLike.coe S)) (hA : IsRationalPoint K A) :
    DefinedOver K (SetLike.coe (S.map A.mulVecLin)) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [twistSub_map, h.twistSub_eq hσ, hA σ hσ]
lemma DefinedOver.mat_comap (h : DefinedOver K (SetLike.coe T)) (hA : IsRationalPoint K A) :
    DefinedOver K (SetLike.coe (T.comap A.mulVecLin)) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [twistSub_comap, h.twistSub_eq hσ, hA σ hσ]
lemma IsRationalPoint.definedOver_range (h : IsRationalPoint K A) :
    DefinedOver K (SetLike.coe A.mulVecLin.range) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [twistSub_range, h σ hσ]
lemma IsRationalPoint.definedOver_ker (h : IsRationalPoint K A) :
    DefinedOver K (SetLike.coe A.mulVecLin.ker) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [twistSub_ker, h σ hσ]
lemma DefinedOver.dotPerp (h : DefinedOver K (SetLike.coe S)) :
    DefinedOver K (SetLike.coe (dotPerp S)) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [twistSub_dotPerp, h.twistSub_eq hσ]
variable [Fintype m]
lemma DefinedOver.exists_mat_pivot [DecidableEq m]
    (h : DefinedOver K (SetLike.coe S)) (hd : finrank ℂ S = Fintype.card m) :
    ∃ (A : Matrix n m ℂ) (f : m ↪ n), IsRationalPoint K A ∧
      Injective A.mulVec ∧ A.mulVecLin.range = S ∧ A.submatrix f id = 1 := by
  obtain ⟨A, f, hi, rfl, he⟩ := Groups.exists_mat_pivot S hd
  refine ⟨A, f, ?_, hi, rfl, he⟩
  intro σ hσ
  apply mat_pivot_unique _ he
  · rw [← twistSub_range, h.twistSub_eq hσ]
  · rw [← twist_submatrix, he, twist_one]
lemma DefinedOver.exists_minj_range
    (h : DefinedOver K (SetLike.coe S)) (hd : finrank ℂ S = Fintype.card m) :
    ∃ A : Matrix n m ℂ, IsRationalPoint K A ∧ Injective A.mulVec ∧ A.mulVecLin.range = S := by
  classical
  obtain ⟨A, _, hr, hi, he, _⟩ := h.exists_mat_pivot hd
  exact ⟨A, hr, hi, he⟩
lemma DefinedOver.exists_msurj_ker (h : DefinedOver K (SetLike.coe S))
    (hd : finrank ℂ (Groups.dotPerp S) = Fintype.card m) :
    ∃ A : Matrix m n ℂ, IsRationalPoint K A ∧ Surjective A.mulVec ∧ A.mulVecLin.ker = S := by
  obtain ⟨A, hr, hi, he⟩ := h.dotPerp.exists_minj_range hd
  refine ⟨Aᵀ, hr.transpose, msurj_transpose.mpr hi, ?_⟩
  rw [← dotPerp_range, he, dotPerp_dotPerp]
lemma DefinedOver.span_rat (h : DefinedOver K (SetLike.coe S)) :
    Submodule.span ℂ {v | v ∈ S ∧ IsRationalPoint K v} = S := by
  obtain ⟨A, hr, _, he⟩ := h.exists_minj_range (Fintype.card_fin _).symm
  rw [← he]
  exact le_antisymm (Submodule.span_le.mpr fun _ hv => hv.1)
    ((mat_range_le A).mpr fun j => Submodule.subset_span ⟨mat_col_mem_range A j, hr.col j⟩)
lemma definedOver_iff_span_rat :
    DefinedOver K (SetLike.coe S) ↔
      Submodule.span ℂ {v | v ∈ S ∧ IsRationalPoint K v} = S := by
  refine ⟨DefinedOver.span_rat, fun h => ?_⟩
  rw [← h]
  exact (DefinedOver.of_isRationalPoint (fun _ hv => hv.2)).sub_span
lemma DefinedOver.le_of_rat (h : DefinedOver K (SetLike.coe S))
    {U : Submodule ℂ (n → ℂ)}
    (h' : ∀ v ∈ S, IsRationalPoint K v → v ∈ U) :
    S ≤ U := by
  rw [← h.span_rat, Submodule.span_le]
  exact fun _ hv => h' _ hv.1 hv.2
lemma DefinedOver.span_rat_of_range
    {X : Type} [HasSigma X] [AddCommMonoid X] [Module ℂ X]
    {U : Submodule ℂ X} (h : DefinedOver K (SetLike.coe U))
    (f : (n → ℂ) →ₗ[ℂ] X) (hf : EquivariantOver K f) (hu : U ≤ f.range) :
    Submodule.span ℂ {x | x ∈ U ∧ IsRationalPoint K x} = U := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hx => hx.1) ?_
  have hc : DefinedOver K (SetLike.coe (U.comap f)) := h.preimage hf
  apply (Submodule.map_comap_eq_self hu).ge.trans
  rw [Submodule.map_le_iff_le_comap]
  exact hc.le_of_rat fun _ hv hr => Submodule.subset_span ⟨hv, hr.map hf⟩
lemma DefinedOver.span_rat_matrix {U : Submodule ℂ (Matrix m n ℂ)}
    (h : DefinedOver K (SetLike.coe U)) :
    Submodule.span ℂ {x | x ∈ U ∧ IsRationalPoint K x} = U := by
  let f : (m × n → ℂ) →ₗ[ℂ] Matrix m n ℂ :=
    { toFun := fun v => of fun i j => v (i, j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact h.span_rat_of_range f (fun _ _ _ => rfl)
    (fun M _ => ⟨fun ij => M ij.1 ij.2, rfl⟩)
end OAI361461.Groups
end
end
section
noncomputable section
namespace OAI361461.Groups.RSys
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective Exact)
variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m l p : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I l) (W : RSys K I p)
lemma dR_eq_iff {f d : Matrix m n ℂ} :
    X.dR Y f = d ↔ d * X.P.val = Y.P.val * f := by
  rw [dR, gl_mul_inv_eq, eq_comm]
lemma dR_comm (f : Matrix m n ℂ) :
    X.dR Y f * X.P.val = Y.P.val * f :=
  (X.dR_eq_iff Y).mp rfl
lemma dR_comm_inv (f : Matrix m n ℂ) :
    f * (X.P⁻¹).val = (Y.P⁻¹).val * X.dR Y f :=
  msq_inv (X.dR_comm Y f)
lemma dR_add (f g : Matrix m n ℂ) :
    X.dR Y (f + g) = X.dR Y f + X.dR Y g := by
  simp only [dR, Matrix.mul_add, Matrix.add_mul]
lemma dR_smul (c : ℂ) (f : Matrix m n ℂ) :
    X.dR Y (c • f) = c • X.dR Y f := by
  simp only [dR, Matrix.mul_smul, Matrix.smul_mul]
def dREquiv : Matrix m n ℂ ≃ₗ[ℂ] Matrix m n ℂ where
  toFun := X.dR Y
  map_add' := X.dR_add Y
  map_smul' := X.dR_smul Y
  invFun := fun d => (Y.P⁻¹).val * (d * X.P.val)
  left_inv f := by simp only [dR_comm, gl_inv_mul_cancel_left]
  right_inv d := by simp only [dR_eq_iff, gl_mul_inv_cancel_left]
lemma dR_injective : Injective (X.dR Y) := (X.dREquiv Y).injective
lemma dR_surjective : Surjective (X.dR Y) := (X.dREquiv Y).surjective
@[simp]
lemma dR_zero : X.dR Y 0 = 0 := map_zero (X.dREquiv Y)
lemma dR_neg (f : Matrix m n ℂ) : X.dR Y (-f) = -X.dR Y f :=
  map_neg (X.dREquiv Y) f
lemma dR_sub (f g : Matrix m n ℂ) :
    X.dR Y (f - g) = X.dR Y f - X.dR Y g :=
  map_sub (X.dREquiv Y) f g
@[simp]
lemma dR_one : X.dR X 1 = 1 :=
  (X.dR_eq_iff X).mpr (msq_id _)
lemma dR_mul (g : Matrix l m ℂ) (f : Matrix m n ℂ) :
    X.dR Z (g * f) = Y.dR Z g * X.dR Y f :=
  (X.dR_eq_iff Z).mpr (msq_comp (Y.dR_comm Z g) (X.dR_comm Y f))
lemma minj_dR {f : Matrix m n ℂ} :
    Injective (X.dR Y f).mulVec ↔ Injective f.mulVec := by
  rw [dR, minj_mul_iff_left (mbij_gl _), minj_mul_iff_right (minj_gl _)]
lemma msurj_dR {f : Matrix m n ℂ} :
    Surjective (X.dR Y f).mulVec ↔ Surjective f.mulVec := by
  rw [dR, msurj_mul_iff_left (msurj_gl _), msurj_mul_iff_right (mbij_gl _)]
lemma mbij_dR {f : Matrix m n ℂ} :
    Bijective (X.dR Y f).mulVec ↔ Bijective f.mulVec :=
  and_congr (X.minj_dR Y) (X.msurj_dR Y)
lemma exact_dR {f : Matrix m n ℂ} {g : Matrix l m ℂ} :
    Exact (X.dR Y f).mulVec (Y.dR Z g).mulVec ↔ Exact f.mulVec g.mulVec := by
  rw [mat_exact_iff, mat_exact_iff, ← msq_glSub_range (X.dR_comm Y f),
    ← msq_glSub_ker (Y.dR_comm Z g), EmbeddingLike.apply_eq_iff_eq]
lemma dR_fromRows (f : Matrix m n ℂ) (g : Matrix l n ℂ) :
    X.dR (Y.sum Z) (fromRows f g) = fromRows (X.dR Y f) (X.dR Z g) :=
  (X.dR_eq_iff _).mpr (msq_fromRows (X.dR_comm Y f) (X.dR_comm Z g))
lemma dR_fromCols (f : Matrix l n ℂ) (g : Matrix l m ℂ) :
    (X.sum Y).dR Z (fromCols f g) = fromCols (X.dR Z f) (Y.dR Z g) :=
  (dR_eq_iff _ _).mpr (msq_fromCols (X.dR_comm Z f) (Y.dR_comm Z g))
lemma dR_fromBlocks (a : Matrix l n ℂ) (b : Matrix l m ℂ)
    (c : Matrix p n ℂ) (d : Matrix p m ℂ) :
    (X.sum Y).dR (Z.sum W) (fromBlocks a b c d) =
      fromBlocks (X.dR Z a) (Y.dR Z b) (X.dR W c) (Y.dR W d) := by
  rw [← fromRows_fromCols_eq_fromBlocks, dR_fromRows, dR_fromCols, dR_fromCols,
    fromRows_fromCols_eq_fromBlocks]
lemma dR_tens (f : Matrix m n ℂ) (g : Matrix p l ℂ) :
    (X.tens Z).dR (Y.tens W) (f ⊗ₖ g) = X.dR Y f ⊗ₖ Z.dR W g :=
  (dR_eq_iff _ _).mpr (msq_tens (X.dR_comm Y f) (Z.dR_comm W g))
lemma dR_dual (f : Matrix m n ℂ) :
    Y.dual.dR X.dual fᵀ = (X.dR Y f)ᵀ :=
  (dR_eq_iff _ _).mpr (msq_dual (X.dR_comm Y f))
lemma dR_changeFrames (b d : GL n ℂ) :
    X.dR (X.changeFrames b d) b.val = d.val := by
  rw [dR_eq_iff, changeFrames_P, Units.val_mul, Units.val_mul, gl_inv_mul_cancel_right]
lemma twist_dR_eq_iff (σ : GalC) (f : Matrix m n ℂ) :
    twist σ (X.dR Y f) = X.dR Y f ↔
      f * (X.jump σ).val = (Y.jump σ).val * twist σ f := by
  let d := X.dR Y f
  have h : twist σ d * (twist σ X.P).val = (twist σ Y.P).val * twist σ f :=
    msq_map σ.toRingHom (X.dR_comm Y f)
  constructor
  · intro he
    change twist σ d = d at he
    rw [he] at h
    exact msq_mul (X.dR_comm_inv Y f) h
  · intro he
    apply mat_cancel_right (msurj_gl (twist σ X.P))
    refine h.trans (Eq.symm ?_)
    rw [← P_mul_jump, ← P_mul_jump, Units.val_mul, Units.val_mul]
    exact msq_mul (X.dR_comm Y f) he
variable {X Y Z W} {f : Matrix m n ℂ}
lemma twist_dR_eq_iff_of_rat (hr : IsRationalPoint ℚ f) (σ : GalC) :
    twist σ (X.dR Y f) = X.dR Y f ↔
      f * (X.jump σ).val = (Y.jump σ).val * f := by
  rw [twist_dR_eq_iff, hr σ (.rat σ)]
lemma IsHom.jump_comm (h : X.IsHom Y f) {σ : GalC} (hσ : Fixes σ K) :
    f * (X.jump σ).val = (Y.jump σ).val * f :=
  (twist_dR_eq_iff_of_rat h.rat σ).mp (h.rat_dR σ hσ)
lemma IsHom.gen_comm (h : X.IsHom Y f) (i : Gen K I) :
    f * (X.gen i).val = (Y.gen i).val * f := by
  cases i with
  | inl i => exact h.comm i
  | inr σ => exact h.jump_comm σ.property
lemma isHom_iff_gen :
    X.IsHom Y f ↔ IsRationalPoint ℚ f ∧
      ∀ i, f * (X.gen i).val = (Y.gen i).val * f :=
  ⟨fun h => ⟨h.rat, h.gen_comm⟩,
    fun ⟨hr, h⟩ => ⟨hr, fun σ hσ => (twist_dR_eq_iff_of_rat hr σ).mpr (h (.inr ⟨σ, hσ⟩)),
      fun i => h (.inl i)⟩⟩
lemma IsHom.of_gen {U : RSys L J n} {V : RSys L J m}
    (h : U.IsHom V f)
    (h' : ∀ i, ∃ j, X.gen i = U.gen j ∧ Y.gen i = V.gen j) :
    X.IsHom Y f := by
  rw [isHom_iff_gen]
  refine ⟨h.rat, fun i => ?_⟩
  obtain ⟨j, hX, hY⟩ := h' i
  rw [hX, hY]
  exact h.gen_comm j
lemma IsHom.of_reads {U : RSys L J n} {V : RSys L J m}
    (h : U.IsHom V f) {r : Gen K I → J} (hX : Reads r U X) (hY : Reads r V Y) :
    X.IsHom Y f :=
  h.of_gen fun i => ⟨.inl (r i), (hX.read i).symm, (hY.read i).symm⟩
lemma isHom_zero (X : RSys K I n) (Y : RSys K I m) : X.IsHom Y 0 :=
  isHom_iff_gen.mpr ⟨isRationalPoint_zero, fun _ => msq_zero ..⟩
lemma isHom_id (X : RSys K I n) : X.IsHom X 1 :=
  isHom_iff_gen.mpr ⟨isRationalPoint_one, fun _ => msq_id _⟩
lemma isHom_id_iff {U : RSys K I n} :
    X.IsHom U 1 ↔ ∀ i, X.gen i = U.gen i := by
  simp only [isHom_iff_gen, isRationalPoint_one, true_and, Matrix.one_mul, Matrix.mul_one,
    Units.ext_iff]
lemma isHom_trivialSys_iff :
    (trivialSys K I n).IsHom (trivialSys K I m) f ↔ IsRationalPoint ℚ f := by
  simp [isHom_iff_gen]
namespace IsHom
lemma comp {g : Matrix l m ℂ} (hg : Y.IsHom Z g) (hf : X.IsHom Y f) :
    X.IsHom Z (g * f) :=
  isHom_iff_gen.mpr ⟨hg.rat.mat_mul hf.rat,
    fun i => msq_comp (hg.gen_comm i) (hf.gen_comm i)⟩
lemma add {g : Matrix m n ℂ} (hf : X.IsHom Y f) (hg : X.IsHom Y g) :
    X.IsHom Y (f + g) := by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.add hg.rat, fun i => ?_⟩
  rw [Matrix.add_mul, hf.gen_comm, hg.gen_comm, Matrix.mul_add]
lemma csmul (hf : X.IsHom Y f) {c : ℂ} (hc : IsRationalPoint ℚ c) :
    X.IsHom Y (c • f) := by
  rw [isHom_iff_gen]
  refine ⟨hc.csmul hf.rat, fun i => ?_⟩
  rw [Matrix.smul_mul, hf.gen_comm, Matrix.mul_smul]
lemma smul (hf : X.IsHom Y f) (q : ℚ) : X.IsHom Y (q • f) := by
  rw [← algebraMap_smul ℂ q f]
  exact hf.csmul (isRationalPoint_algebraMap _)
end IsHom
variable (X Y) in
def homSpace : Submodule ℚ (Matrix m n ℂ) where
  carrier := {f | X.IsHom Y f}
  zero_mem' := X.isHom_zero Y
  add_mem' := IsHom.add
  smul_mem' q _ h := IsHom.smul h q
lemma mem_homSpace : f ∈ X.homSpace Y ↔ X.IsHom Y f := .rfl
namespace IsHom
lemma neg (hf : X.IsHom Y f) : X.IsHom Y (-f) :=
  (X.homSpace Y).neg_mem hf
lemma sub {g : Matrix m n ℂ} (hf : X.IsHom Y f) (hg : X.IsHom Y g) :
    X.IsHom Y (f - g) :=
  (X.homSpace Y).sub_mem hf hg
lemma finsetSum {ι : Type*} {s : Finset ι} {g : ι → Matrix m n ℂ}
    (h : ∀ i ∈ s, X.IsHom Y (g i)) : X.IsHom Y (∑ i ∈ s, g i) :=
  (X.homSpace Y).sum_mem h
lemma fromRows {g : Matrix l n ℂ} (hf : X.IsHom Y f) (hg : X.IsHom Z g) :
    X.IsHom (Y.sum Z) (fromRows f g) := by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.fromRows hg.rat, fun i => ?_⟩
  rw [sum_gen, glSum_val]
  exact msq_fromRows (hf.gen_comm i) (hg.gen_comm i)
lemma fromCols {g : Matrix m l ℂ} (hf : X.IsHom Y f) (hg : Z.IsHom Y g) :
    (X.sum Z).IsHom Y (fromCols f g) := by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.fromCols hg.rat, fun i => ?_⟩
  rw [sum_gen, glSum_val]
  exact msq_fromCols (hf.gen_comm i) (hg.gen_comm i)
lemma fromBlocks {a : Matrix l n ℂ} {b : Matrix l m ℂ}
    {c : Matrix p n ℂ} {d : Matrix p m ℂ}
    (ha : X.IsHom Z a) (hb : Y.IsHom Z b) (hc : X.IsHom W c) (hd : Y.IsHom W d) :
    (X.sum Y).IsHom (Z.sum W) (fromBlocks a b c d) := by
  rw [← fromRows_fromCols_eq_fromBlocks]
  exact (ha.fromCols hb).fromRows (hc.fromCols hd)
lemma sum {g : Matrix p l ℂ} (hf : X.IsHom Y f) (hg : Z.IsHom W g) :
    (X.sum Z).IsHom (Y.sum W) (Matrix.fromBlocks f 0 0 g) :=
  hf.fromBlocks (isHom_zero ..) (isHom_zero ..) hg
lemma tens {g : Matrix p l ℂ} (hf : X.IsHom Y f) (hg : Z.IsHom W g) :
    (X.tens Z).IsHom (Y.tens W) (f ⊗ₖ g) := by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.kronecker hg.rat, fun i => ?_⟩
  rw [tens_gen, tens_gen, glTens_val, glTens_val]
  exact msq_tens (hf.gen_comm i) (hg.gen_comm i)
lemma dual (hf : X.IsHom Y f) : Y.dual.IsHom X.dual fᵀ := by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.transpose, fun i => ?_⟩
  rw [dual_gen, dual_gen]
  exact msq_dual (hf.gen_comm i)
end IsHom
lemma isHom_dual_iff : Y.dual.IsHom X.dual fᵀ ↔ X.IsHom Y f :=
  ⟨fun h => h.dual, fun h => h.dual⟩
lemma isHom_changeFrames_iff (b d : GL n ℂ) :
    X.IsHom (X.changeFrames b d) b.val ↔
      IsRationalPoint ℚ b ∧ IsRationalPoint K d := by
  rw [isRationalPoint_gl_iff, isRationalPoint_gl_iff, ← dR_changeFrames X b d]
  refine ⟨fun h => ⟨h.rat, h.rat_dR⟩, fun h => ⟨h.1, h.2, fun i => ?_⟩⟩
  rw [changeFrames_T, Units.val_mul, Units.val_mul, gl_inv_mul_cancel_right]
lemma isHom_changeFrames {b d : GL n ℂ}
    (hb : IsRationalPoint ℚ b) (hd : IsRationalPoint K d) :
    X.IsHom (X.changeFrames b d) b.val :=
  (isHom_changeFrames_iff ..).mpr ⟨hb, hd⟩
lemma IsHom.exists_changeFrames {U : RSys K I n} {b : GL n ℂ}
    (h : X.IsHom U b.val) :
    ∃ d, IsRationalPoint K d ∧ U = X.changeFrames b d := by
  let d := U.P * b * X.P⁻¹
  refine ⟨d, isRationalPoint_gl_iff.mpr h.rat_dR, RSys.ext ?_ (funext fun i => ?_)⟩
  · rw [changeFrames_P]
    exact (show U.P * b * X.P⁻¹ * X.P * b⁻¹ = U.P by
      rw [inv_mul_cancel_right, mul_inv_cancel_right]).symm
  · rw [changeFrames_T, Units.ext_iff, Units.val_mul, Units.val_mul, h.comm,
      gl_mul_inv_cancel_right]
namespace IsHom
lemma cancel_left {g : Matrix l m ℂ} (hg : Y.IsHom Z g)
    (hi : Injective g.mulVec) (h : X.IsHom Z (g * f)) :
    X.IsHom Y f :=
  isHom_iff_gen.mpr
    ⟨hg.rat.mat_cancel_left hi h.rat,
      fun i => msq_cancel_left (hg.gen_comm i) hi (h.gen_comm i)⟩
lemma cancel_right {g : Matrix l m ℂ} (hf : X.IsHom Y f)
    (hs : Surjective f.mulVec) (h : X.IsHom Z (g * f)) :
    Y.IsHom Z g :=
  isHom_iff_gen.mpr
    ⟨hf.rat.mat_cancel_right hs h.rat,
      fun i => msq_cancel_right (hf.gen_comm i) hs (h.gen_comm i)⟩
lemma exists_inverse (hf : X.IsHom Y f) (hb : Bijective f.mulVec) :
    ∃ g : Matrix n m ℂ, Y.IsHom X g ∧ g * f = 1 ∧ f * g = 1 := by
  obtain ⟨g, h1, h2⟩ := exists_mat_inverse hb
  exact ⟨g, hf.cancel_left hb.1 (h2.symm ▸ Y.isHom_id), h1, h2⟩
lemma inv {U : RSys K I n} {b : GL n ℂ} (h : X.IsHom U b.val) :
    U.IsHom X (b⁻¹).val :=
  h.cancel_left (minj_gl _) (by rw [Units.mul_inv]; exact U.isHom_id)
lemma lift {g : Matrix m l ℂ} (hf : X.IsHom Y f) (hi : Injective f.mulVec)
    (hg : Z.IsHom Y g) (h : g.mulVecLin.range ≤ f.mulVecLin.range) :
    ∃ r : Matrix n l ℂ, Z.IsHom X r ∧ f * r = g := by
  obtain ⟨r, rfl⟩ := mat_range_lift h
  exact ⟨r, hf.cancel_left hi hg, rfl⟩
lemma desc {g : Matrix l n ℂ} (hf : X.IsHom Y f) (hs : Surjective f.mulVec)
    (hg : X.IsHom Z g) (h : f.mulVecLin.ker ≤ g.mulVecLin.ker) :
    ∃ r : Matrix l m ℂ, Y.IsHom Z r ∧ r * f = g := by
  obtain ⟨r, rfl⟩ := mat_ker_desc hs h
  exact ⟨r, hf.cancel_right hs hg, rfl⟩
end IsHom
lemma Subquotient.of_mono_epi {p : Matrix l n ℂ}
    (hf : X.IsHom Y f) (hi : Injective f.mulVec)
    (hp : X.IsHom Z p) (hs : Surjective p.mulVec) :
    Z.Subquotient Y :=
  ⟨.of n, X, f, p, hf, hi, hp, hs⟩
lemma Subquotient.of_mono (hf : X.IsHom Y f) (hi : Injective f.mulVec) :
    X.Subquotient Y :=
  .of_mono_epi hf hi X.isHom_id msurj_one
lemma Subquotient.of_epi (hf : X.IsHom Y f) (hs : Surjective f.mulVec) :
    Y.Subquotient X :=
  .of_mono_epi X.isHom_id minj_one hf hs
lemma Subquotient.refl (X : RSys K I n) : X.Subquotient X :=
  .of_mono X.isHom_id minj_one
lemma Subquotient.generatedBy (h : X.Subquotient Y) : X.GeneratedBy Y :=
  ⟨.x, h⟩
lemma GeneratedBy.of_mono (hf : X.IsHom Y f) (hi : Injective f.mulVec) :
    X.GeneratedBy Y :=
  (Subquotient.of_mono hf hi).generatedBy
lemma GeneratedBy.of_epi (hf : X.IsHom Y f) (hs : Surjective f.mulVec) :
    Y.GeneratedBy X :=
  (Subquotient.of_epi hf hs).generatedBy
lemma GeneratedBy.refl (X : RSys K I n) : X.GeneratedBy X :=
  (Subquotient.refl X).generatedBy
variable (X Y) in
def Isomorphic : Prop :=
  ∃ f : Matrix m n ℂ, X.IsHom Y f ∧ Bijective f.mulVec
lemma IsHom.isomorphic (hf : X.IsHom Y f) (hb : Bijective f.mulVec) : X.Isomorphic Y :=
  ⟨f, hf, hb⟩
namespace Isomorphic
lemma refl (X : RSys K I n) : X.Isomorphic X := X.isHom_id.isomorphic mbij_one
lemma symm (h : X.Isomorphic Y) : Y.Isomorphic X := by
  obtain ⟨f, hf, hb⟩ := h
  obtain ⟨g, hg, h1, h2⟩ := hf.exists_inverse hb
  exact hg.isomorphic ⟨minj_of_leftInverse h2, msurj_of_rightInverse h1⟩
lemma trans (h : X.Isomorphic Y) (h' : Y.Isomorphic Z) : X.Isomorphic Z := by
  obtain ⟨_, hf, hf'⟩ := h
  obtain ⟨_, hg, hg'⟩ := h'
  exact (hg.comp hf).isomorphic (mbij_mul hg' hf')
lemma subquotient (h : X.Isomorphic Y) : X.Subquotient Y := by
  obtain ⟨_, hf, hb⟩ := h
  exact .of_mono hf hb.1
lemma gen_eq {U : RSys K I n} (h : ∀ i, X.gen i = U.gen i) :
    X.Isomorphic U :=
  (isHom_id_iff.mpr h).isomorphic mbij_one
lemma sum (h : X.Isomorphic Y) (h' : Z.Isomorphic W) :
    (X.sum Z).Isomorphic (Y.sum W) := by
  obtain ⟨_, hf, hf'⟩ := h
  obtain ⟨_, hg, hg'⟩ := h'
  exact (hf.sum hg).isomorphic (mbij_sum hf' hg')
lemma tens (h : X.Isomorphic Y) (h' : Z.Isomorphic W) :
    (X.tens Z).Isomorphic (Y.tens W) := by
  obtain ⟨_, hf, hf'⟩ := h
  obtain ⟨_, hg, hg'⟩ := h'
  exact (hf.tens hg).isomorphic (mbij_kronecker hf' hg')
lemma dual (h : X.Isomorphic Y) : X.dual.Isomorphic Y.dual := by
  obtain ⟨_, hf, hi, hs⟩ := h.symm
  exact hf.dual.isomorphic ⟨minj_transpose.mpr hs, msurj_transpose.mpr hi⟩
lemma eval (h : X.Isomorphic Y) (e : TensorExpr) :
    (X.eval e).Isomorphic (Y.eval e) := by
  induction e with
  | x => exact h
  | one => exact Isomorphic.refl _
  | plus _ _ ih jh => exact ih.sum jh
  | tens _ _ ih jh => exact ih.tens jh
  | dual _ ih => exact ih.dual
end Isomorphic
lemma Subquotient.card_le (h : X.Subquotient Y) :
    Fintype.card n ≤ Fintype.card m := by
  obtain ⟨_, _, i, p, _, hi, _, hp⟩ := h
  rw [← (surjective_mulVec_iff_rank p).mp hp]
  refine p.rank_le_card_width.trans ?_
  rw [← (injective_mulVec_iff_rank i).mp hi]
  exact i.rank_le_card_height
lemma Subquotient.isomorphic (h : X.Subquotient Y)
    (hle : Fintype.card m ≤ Fintype.card n) :
    X.Isomorphic Y := by
  obtain ⟨u, V, i, p, hi, hi', hp, hp'⟩ := h
  have h1 := (Subquotient.of_mono hi hi').card_le
  have h2 := (Subquotient.of_epi hp hp').card_le
  have his : Surjective i.mulVec :=
    (surjective_mulVec_iff_rank i).mpr (((injective_mulVec_iff_rank i).mp hi').trans
      (le_antisymm h1 (hle.trans h2)))
  have hpi : Injective p.mulVec :=
    (injective_mulVec_iff_rank p).mpr (((surjective_mulVec_iff_rank p).mp hp').trans
      (le_antisymm h2 (h1.trans hle)))
  exact (hp.isomorphic ⟨hpi, hp'⟩).symm.trans (hi.isomorphic ⟨hi', his⟩)
lemma Isomorphic.card_eq (h : X.Isomorphic Y) : Fintype.card n = Fintype.card m :=
  le_antisymm h.subquotient.card_le h.symm.subquotient.card_le
lemma isomorphic_iff_subquotient : X.Isomorphic Y ↔ X.Subquotient Y ∧ Y.Subquotient X :=
  ⟨fun h => ⟨h.subquotient, h.symm.subquotient⟩,
   fun h => h.1.isomorphic h.2.card_le⟩
end OAI361461.Groups.RSys
end
end
section
noncomputable section
namespace OAI361461.Groups.RSys
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective Exact)
variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m l p : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I l) (W : RSys K I p)
open Module (finrank)
variable (S : Submodule ℂ (n → ℂ)) (T : Submodule ℂ (m → ℂ))
variable (f : Matrix m n ℂ)
lemma dRSub_eq_glSub : X.dRSub S = glSub X.P S := rfl
lemma dRSub_injective : Injective X.dRSub := (glSub X.P).injective
lemma finrank_dRSub : finrank ℂ (X.dRSub S) = finrank ℂ S :=
  finrank_glSub X.P S
lemma P_mem_dRSub (v : n → ℂ) :
    X.P.val *ᵥ v ∈ X.dRSub S ↔ v ∈ S :=
  gl_mem_glSub X.P S
lemma dRSub_map :
    Y.dRSub (S.map f.mulVecLin) = (X.dRSub S).map (X.dR Y f).mulVecLin :=
  msq_glSub_map (X.dR_comm Y f) S
lemma dRSub_comap :
    X.dRSub (T.comap f.mulVecLin) = (Y.dRSub T).comap (X.dR Y f).mulVecLin :=
  msq_glSub_comap (X.dR_comm Y f) T
lemma dRSub_range : Y.dRSub f.mulVecLin.range = (X.dR Y f).mulVecLin.range :=
  msq_glSub_range (X.dR_comm Y f)
lemma dRSub_ker : X.dRSub f.mulVecLin.ker = (X.dR Y f).mulVecLin.ker :=
  msq_glSub_ker (X.dR_comm Y f)
lemma dRSub_dotPerp : X.dual.dRSub (dotPerp S) = dotPerp (X.dRSub S) :=
  (dotPerp_glSub _ _).symm
lemma twistSub_dRSub (σ : GalC) :
    twistSub σ (X.dRSub S) = X.dRSub (glSub (X.jump σ) (twistSub σ S)) := by
  rw [dRSub_eq_glSub, twistSub_glSub, ← P_mul_jump, glSub_mul, dRSub_eq_glSub]
variable {X Y Z W S T f}
lemma definedOver_dRSub_iff (h : DefinedOver K (SetLike.coe S)) :
    DefinedOver K (SetLike.coe (X.dRSub S)) ↔
      ∀ σ, Fixes σ K → MatStable (X.jump σ).val S := by
  rw [definedOver_iff_twistSub]
  refine forall_congr' fun σ => imp_congr_right fun hσ => ?_
  rw [twistSub_dRSub, h.twistSub_eq hσ, X.dRSub_injective.eq_iff, matStable_iff_glSub]
lemma IsSub.stable_jump (hs : X.IsSub S) {σ : GalC} (hσ : Fixes σ K) :
    MatStable (X.jump σ).val S :=
  (definedOver_dRSub_iff (hs.defined.of_rat K)).mp hs.defined_dR σ hσ
lemma IsSub.stable_gen (hs : X.IsSub S) (i : Gen K I) :
    MatStable (X.gen i).val S := by
  cases i with
  | inl i => exact hs.stable i
  | inr σ => exact hs.stable_jump σ.property
lemma isSub_iff_gen :
    X.IsSub S ↔ DefinedOver ℚ (SetLike.coe S) ∧ ∀ i, MatStable (X.gen i).val S :=
  ⟨fun h => ⟨h.defined, h.stable_gen⟩,
    fun ⟨hd, h⟩ =>
      ⟨hd, (definedOver_dRSub_iff (hd.of_rat K)).mpr (fun σ hσ => h (.inr ⟨σ, hσ⟩)),
        fun i => h (.inl i)⟩⟩
lemma IsSub.of_gen {U : RSys L J n} (h : U.IsSub S)
    (h' : ∀ i, ∃ j, X.gen i = U.gen j) : X.IsSub S := by
  refine isSub_iff_gen.mpr ⟨h.defined, fun i => ?_⟩
  obtain ⟨j, hj⟩ := h' i
  rw [hj]
  exact h.stable_gen j
lemma IsSub.of_reads {U : RSys L J n} (h : U.IsSub S)
    {r : Gen K I → J} (hX : Reads r U X) : X.IsSub S :=
  h.of_gen fun i => ⟨.inl (r i), (hX.read i).symm⟩
lemma isSub_top (X : RSys K I n) : X.IsSub ⊤ :=
  isSub_iff_gen.mpr ⟨definedOver_sub_top, fun _ => matStable_top⟩
lemma isSub_bot (X : RSys K I n) : X.IsSub ⊥ :=
  isSub_iff_gen.mpr ⟨definedOver_sub_bot, fun _ => matStable_bot⟩
namespace IsSub
lemma sup {U : Submodule ℂ (n → ℂ)} (h : X.IsSub S) (h' : X.IsSub U) :
    X.IsSub (S ⊔ U) :=
  isSub_iff_gen.mpr ⟨h.defined.sub_sup h'.defined,
    fun j => (h.stable_gen j).sup (h'.stable_gen j)⟩
lemma iSup {ι : Sort*} {U : ι → Submodule ℂ (n → ℂ)} (h : ∀ i, X.IsSub (U i)) :
    X.IsSub (⨆ i, U i) :=
  isSub_iff_gen.mpr ⟨DefinedOver.sub_iSup fun i => (h i).defined,
    fun j => MatStable.iSup fun i => (h i).stable_gen j⟩
lemma inf {U : Submodule ℂ (n → ℂ)} (h : X.IsSub S) (h' : X.IsSub U) :
    X.IsSub (S ⊓ U) :=
  isSub_iff_gen.mpr ⟨h.defined.sub_inf h'.defined,
    fun j => (h.stable_gen j).inf (h'.stable_gen j)⟩
lemma iInf {ι : Sort*} {U : ι → Submodule ℂ (n → ℂ)} (h : ∀ i, X.IsSub (U i)) :
    X.IsSub (⨅ i, U i) :=
  isSub_iff_gen.mpr ⟨DefinedOver.sub_iInf fun i => (h i).defined,
    fun j => MatStable.iInf fun i => (h i).stable_gen j⟩
lemma map (h : X.IsSub S) (hf : X.IsHom Y f) :
    Y.IsSub (S.map f.mulVecLin) :=
  isSub_iff_gen.mpr ⟨h.defined.mat_map hf.rat,
    fun i => (h.stable_gen i).map (hf.gen_comm i)⟩
lemma comap (h : Y.IsSub T) (hf : X.IsHom Y f) :
    X.IsSub (T.comap f.mulVecLin) :=
  isSub_iff_gen.mpr ⟨h.defined.mat_comap hf.rat,
    fun i => (h.stable_gen i).comap (hf.gen_comm i)⟩
lemma dual (h : X.IsSub S) : X.dual.IsSub (dotPerp S) := by
  refine isSub_iff_gen.mpr ⟨h.defined.dotPerp, fun i => ?_⟩
  rw [dual_gen]
  exact (h.stable_gen i).dotPerp_dual
end IsSub
lemma isSub_dual_iff : X.dual.IsSub (dotPerp S) ↔ X.IsSub S := by
  refine ⟨fun h => ?_, IsSub.dual⟩
  rw [← dotPerp_dotPerp S]
  exact h.dual
lemma IsHom.range (hf : X.IsHom Y f) : Y.IsSub f.mulVecLin.range := by
  rw [← Submodule.map_top]
  exact X.isSub_top.map hf
lemma IsHom.ker (hf : X.IsHom Y f) : X.IsSub f.mulVecLin.ker := by
  rw [← Submodule.comap_bot]
  exact Y.isSub_bot.comap hf
lemma IsHom.isSub_map_iff (hf : X.IsHom Y f) (hi : Injective f.mulVec) :
    Y.IsSub (S.map f.mulVecLin) ↔ X.IsSub S := by
  refine ⟨fun h => ?_, fun h => h.map hf⟩
  rw [← Submodule.comap_map_eq_of_injective (f := f.mulVecLin) hi S]
  exact h.comap hf
lemma IsHom.isSub_comap_iff (hf : X.IsHom Y f) (hs : Surjective f.mulVec) :
    X.IsSub (T.comap f.mulVecLin) ↔ Y.IsSub T := by
  refine ⟨fun h => ?_, fun h => h.comap hf⟩
  rw [← Submodule.map_comap_eq_of_surjective (f := f.mulVecLin) hs T]
  exact h.map hf
lemma exists_mono_dR {d : Matrix m n ℂ}
    (hr : IsRationalPoint ℚ f) (hr' : IsRationalPoint K d)
    (hi : Injective f.mulVec) (hi' : Injective d.mulVec)
    (hd : Y.dRSub f.mulVecLin.range = d.mulVecLin.range)
    (h : ∀ i, MatStable (Y.T i).val f.mulVecLin.range) :
    ∃ X : RSys K I n, X.IsHom Y f ∧ X.dR Y f = d := by
  obtain ⟨P, hP⟩ := exists_msq_of_glSub_range (b := Y.P) hi hi' hd
  choose T hT using fun i => (h i).lift_gl hi
  let X : RSys K I n := ⟨P, T⟩
  have he := (X.dR_eq_iff Y).mpr hP
  exact ⟨X, ⟨hr, he.symm ▸ hr', hT⟩, he⟩
lemma exists_epi_dR {d : Matrix m n ℂ}
    (hr : IsRationalPoint ℚ f) (hr' : IsRationalPoint K d)
    (hs : Surjective f.mulVec) (hs' : Surjective d.mulVec)
    (hd : X.dRSub f.mulVecLin.ker = d.mulVecLin.ker)
    (h : ∀ i, MatStable (X.T i).val f.mulVecLin.ker) :
    ∃ Y : RSys K I m, X.IsHom Y f ∧ X.dR Y f = d := by
  obtain ⟨P, hP⟩ := exists_msq_of_glSub_ker (a := X.P) hs hs' hd
  choose T hT using fun i => (h i).desc_gl hs
  let Y : RSys K I m := ⟨P, T⟩
  have he := (X.dR_eq_iff Y).mpr hP
  exact ⟨Y, ⟨hr, he.symm ▸ hr', hT⟩, he⟩
namespace IsSub
lemma exists_domain (h : Y.IsSub f.mulVecLin.range)
    (hr : IsRationalPoint ℚ f) (hi : Injective f.mulVec) :
    ∃ X : RSys K I n, X.IsHom Y f := by
  have hd : finrank ℂ (Y.dRSub f.mulVecLin.range) = Fintype.card n :=
    (Y.finrank_dRSub _).trans ((injective_mulVec_iff_rank f).mp hi)
  obtain ⟨d, hr', hi', he⟩ := h.defined_dR.exists_minj_range hd
  obtain ⟨X, hX, _⟩ := exists_mono_dR hr hr' hi hi' he.symm h.stable
  exact ⟨X, hX⟩
lemma exists_codomain (h : X.IsSub f.mulVecLin.ker)
    (hr : IsRationalPoint ℚ f) (hs : Surjective f.mulVec) :
    ∃ Y : RSys K I m, X.IsHom Y f := by
  have h' := h.dual
  rw [dotPerp_ker] at h'
  obtain ⟨Y, hY⟩ := h'.exists_domain hr.transpose (minj_transpose.mpr hs)
  exact ⟨Y.dual, hY.dual⟩
lemma exists_mono_of_card (h : X.IsSub S) (hd : finrank ℂ S = Fintype.card m) :
    ∃ (Y : RSys K I m) (i : Matrix n m ℂ),
      Y.IsHom X i ∧ Injective i.mulVec ∧ i.mulVecLin.range = S := by
  obtain ⟨i, hr, hi, rfl⟩ := h.defined.exists_minj_range hd
  obtain ⟨Y, hY⟩ := h.exists_domain hr hi
  exact ⟨Y, i, hY, hi, rfl⟩
lemma exists_epi_of_card (h : X.IsSub S) (hd : finrank ℂ (dotPerp S) = Fintype.card m) :
    ∃ (Y : RSys K I m) (p : Matrix m n ℂ),
      X.IsHom Y p ∧ Surjective p.mulVec ∧ p.mulVecLin.ker = S := by
  obtain ⟨p, hr, hs, rfl⟩ := h.defined.exists_msurj_ker hd
  obtain ⟨Y, hY⟩ := h.exists_codomain hr hs
  exact ⟨Y, p, hY, hs, rfl⟩
lemma exists_mono (h : X.IsSub S) :
    ∃ (u : FI) (Y : RSys K I u) (i : Matrix n u ℂ),
      Y.IsHom X i ∧ Injective i.mulVec ∧ i.mulVecLin.range = S :=
  ⟨.of _, h.exists_mono_of_card (Fintype.card_fin _).symm⟩
lemma exists_epi (h : X.IsSub S) :
    ∃ (u : FI) (Y : RSys K I u) (p : Matrix u n ℂ),
      X.IsHom Y p ∧ Surjective p.mulVec ∧ p.mulVecLin.ker = S :=
  ⟨.of _, h.exists_epi_of_card (Fintype.card_fin _).symm⟩
end IsSub
lemma exists_mono_gen (hr : IsRationalPoint ℚ f) (hi : Injective f.mulVec)
    (h : ∀ i, MatStable (Y.gen i).val f.mulVecLin.range) :
    ∃ X : RSys K I n, X.IsHom Y f :=
  (isSub_iff_gen.mpr ⟨hr.definedOver_range, h⟩).exists_domain hr hi
lemma exists_epi_gen (hr : IsRationalPoint ℚ f) (hs : Surjective f.mulVec)
    (h : ∀ i, MatStable (X.gen i).val f.mulVecLin.ker) :
    ∃ Y : RSys K I m, X.IsHom Y f :=
  (isSub_iff_gen.mpr ⟨hr.definedOver_ker, h⟩).exists_codomain hr hs
lemma IsHom.exists_kernel (hf : X.IsHom Y f) :
    ∃ (u : FI) (V : RSys K I u) (i : Matrix n u ℂ),
      V.IsHom X i ∧ Injective i.mulVec ∧ Exact i.mulVec f.mulVec := by
  obtain ⟨u, V, i, hi, hi', he⟩ := hf.ker.exists_mono
  exact ⟨u, V, i, hi, hi', mat_exact_iff.mpr he.symm⟩
lemma IsHom.exists_cokernel (hf : X.IsHom Y f) :
    ∃ (u : FI) (V : RSys K I u) (p : Matrix u m ℂ),
      Y.IsHom V p ∧ Surjective p.mulVec ∧ Exact f.mulVec p.mulVec := by
  obtain ⟨u, V, p, hp, hp', he⟩ := hf.range.exists_epi
  exact ⟨u, V, p, hp, hp', mat_exact_iff.mpr he⟩
lemma IsHom.exists_factor (hf : X.IsHom Y f) :
    ∃ (u : FI) (V : RSys K I u) (p : Matrix u n ℂ) (i : Matrix m u ℂ),
      X.IsHom V p ∧ Surjective p.mulVec ∧ V.IsHom Y i ∧ Injective i.mulVec ∧ i * p = f := by
  obtain ⟨u, V, i, hi, hi', he⟩ := hf.range.exists_mono
  obtain ⟨p, hp, rfl⟩ := hi.lift hi' hf he.ge
  refine ⟨u, V, p, i, hp, ?_, hi, hi', rfl⟩
  intro v
  obtain ⟨w, hw⟩ := he.le (show i *ᵥ v ∈ i.mulVecLin.range from ⟨v, rfl⟩)
  exact ⟨w, hi' ((mulVec_mulVec ..).trans hw)⟩
variable {i : Matrix n m ℂ} {q : Matrix l m ℂ}
lemma exists_roof
    (hir : IsRationalPoint ℚ i) (hi : Injective i.mulVec)
    (hqr : IsRationalPoint ℚ q) (hq : Surjective q.mulVec)
    (h1 : X.IsSub i.mulVecLin.range)
    (h2 : X.IsSub (q.mulVecLin.ker.map i.mulVecLin)) :
    ∃ (Y : RSys K I m) (Z : RSys K I l), Y.IsHom X i ∧ Y.IsHom Z q := by
  obtain ⟨Y, hY⟩ := h1.exists_domain hir hi
  obtain ⟨Z, hZ⟩ := ((hY.isSub_map_iff hi).mp h2).exists_codomain hqr hq
  exact ⟨Y, Z, hY, hZ⟩
lemma exists_roof_gen
    (hir : IsRationalPoint ℚ i) (hi : Injective i.mulVec)
    (hqr : IsRationalPoint ℚ q) (hq : Surjective q.mulVec)
    (h1 : ∀ j, MatStable (X.gen j).val i.mulVecLin.range)
    (h2 : ∀ j, MatStable (X.gen j).val (q.mulVecLin.ker.map i.mulVecLin)) :
    ∃ (Y : RSys K I m) (Z : RSys K I l), Y.IsHom X i ∧ Y.IsHom Z q :=
  exists_roof hir hi hqr hq
    (isSub_iff_gen.mpr ⟨hir.definedOver_range, h1⟩)
    (isSub_iff_gen.mpr ⟨hqr.definedOver_ker.mat_map hir, h2⟩)
lemma exists_roof_group
    (hir : IsRationalPoint ℚ i) (hi : Injective i.mulVec)
    (hqr : IsRationalPoint ℚ q) (hq : Surjective q.mulVec)
    (h1 : ∀ g ∈ X.group, MatStable g.val i.mulVecLin.range)
    (h2 : ∀ g ∈ X.group, MatStable g.val (q.mulVecLin.ker.map i.mulVecLin)) :
    ∃ (Y : RSys K I m) (Z : RSys K I l), Y.IsHom X i ∧ Y.IsHom Z q :=
  exists_roof_gen hir hi hqr hq (fun j => h1 _ (X.gen_mem_group j)) (fun j => h2 _ (X.gen_mem_group j))
end OAI361461.Groups.RSys
end
end
section
noncomputable section
namespace OAI361461.Groups
open Matrix
open Function (Injective Surjective)
section
variable (n m R : Type*) [CommRing R] [DecidableEq n] [DecidableEq m]
def matInl : Matrix (n ⊕ m) n R := fromRows 1 0
def matFst : Matrix n (n ⊕ m) R := fromCols 1 0
def matInr : Matrix (n ⊕ m) m R := fromRows 0 1
def matSnd : Matrix m (n ⊕ m) R := fromCols 0 1
variable {n m R} {l : Type*}
section
omit [DecidableEq m]
lemma transpose_matInl : (matInl n m R)ᵀ = matFst n m R := by
  rw [matInl, transpose_fromRows, transpose_one, transpose_zero]; rfl
lemma transpose_matFst : (matFst n m R)ᵀ = matInl n m R := by
  rw [← transpose_matInl, transpose_transpose]
lemma matInl_mulVec [Fintype n] (v : n → R) :
    matInl n m R *ᵥ v = Sum.elim v 0 := by
  rw [matInl, fromRows_mulVec, one_mulVec, zero_mulVec]
variable [Fintype n] [Fintype m]
lemma matFst_mulVec (v : n ⊕ m → R) : matFst n m R *ᵥ v = v ∘ Sum.inl := by
  simp [matFst, fromCols_mulVec]
lemma matFst_mul_rows (A : Matrix n l R) (B : Matrix m l R) :
    matFst n m R * fromRows A B = A := by
  simp [matFst, fromCols_mul_fromRows]
lemma cols_mul_matInl (A : Matrix l n R) (B : Matrix l m R) :
    fromCols A B * matInl n m R = A := by
  simp [matInl, fromCols_mul_fromRows]
end
section
omit [DecidableEq n]
lemma transpose_matInr : (matInr n m R)ᵀ = matSnd n m R := by
  rw [matInr, transpose_fromRows, transpose_one, transpose_zero]; rfl
lemma transpose_matSnd : (matSnd n m R)ᵀ = matInr n m R := by
  rw [← transpose_matInr, transpose_transpose]
lemma matInr_mulVec [Fintype m] (v : m → R) :
    matInr n m R *ᵥ v = Sum.elim (0 : n → R) v := by
  rw [matInr, fromRows_mulVec, one_mulVec, zero_mulVec]
variable [Fintype n] [Fintype m]
lemma matSnd_mulVec (v : n ⊕ m → R) : matSnd n m R *ᵥ v = v ∘ Sum.inr := by
  simp [matSnd, fromCols_mulVec]
lemma matSnd_mul_rows (A : Matrix n l R) (B : Matrix m l R) :
    matSnd n m R * fromRows A B = B := by
  simp [matSnd, fromCols_mul_fromRows]
lemma cols_mul_matInr (A : Matrix l n R) (B : Matrix l m R) :
    fromCols A B * matInr n m R = B := by
  simp [matInr, fromCols_mul_fromRows]
end
variable [Fintype n] [Fintype m]
section
omit [DecidableEq m]
lemma matFst_mul (A : Matrix (n ⊕ m) l R) : matFst n m R * A = A.toRows₁ :=
  calc
    _ = matFst n m R * fromRows A.toRows₁ A.toRows₂ := by rw [fromRows_toRows]
    _ = _ := matFst_mul_rows ..
lemma mul_matInl (A : Matrix l (n ⊕ m) R) : A * matInl n m R = A.toCols₁ :=
  calc
    _ = fromCols A.toCols₁ A.toCols₂ * matInl n m R := by rw [fromCols_toCols]
    _ = _ := cols_mul_matInl ..
lemma matFst_mul_matInl : matFst n m R * matInl n m R = 1 :=
  matFst_mul_rows ..
lemma minj_matInl : Injective (matInl n m R).mulVec :=
  minj_of_leftInverse matFst_mul_matInl
lemma msurj_matFst : Surjective (matFst n m R).mulVec :=
  msurj_of_rightInverse matFst_mul_matInl
end
section
omit [DecidableEq n]
lemma matSnd_mul (A : Matrix (n ⊕ m) l R) : matSnd n m R * A = A.toRows₂ :=
  calc
    _ = matSnd n m R * fromRows A.toRows₁ A.toRows₂ := by rw [fromRows_toRows]
    _ = _ := matSnd_mul_rows ..
lemma mul_matInr (A : Matrix l (n ⊕ m) R) : A * matInr n m R = A.toCols₂ :=
  calc
    _ = fromCols A.toCols₁ A.toCols₂ * matInr n m R := by rw [fromCols_toCols]
    _ = _ := cols_mul_matInr ..
lemma matSnd_mul_matInr : matSnd n m R * matInr n m R = 1 :=
  matSnd_mul_rows ..
lemma minj_matInr : Injective (matInr n m R).mulVec :=
  minj_of_leftInverse matSnd_mul_matInr
lemma msurj_matSnd : Surjective (matSnd n m R).mulVec :=
  msurj_of_rightInverse matSnd_mul_matInr
end
lemma matFst_mul_matInr : matFst n m R * matInr n m R = 0 :=
  matFst_mul_rows ..
lemma matSnd_mul_matInl : matSnd n m R * matInl n m R = 0 :=
  matSnd_mul_rows ..
lemma mat_rows_ext {A B : Matrix (n ⊕ m) l R}
    (h : matFst n m R * A = matFst n m R * B)
    (k : matSnd n m R * A = matSnd n m R * B) : A = B := by
  rw [matFst_mul, matFst_mul] at h
  rw [matSnd_mul, matSnd_mul] at k
  rw [← fromRows_toRows A, h, k, fromRows_toRows]
lemma mat_cols_ext {A B : Matrix l (n ⊕ m) R}
    (h : A * matInl n m R = B * matInl n m R)
    (k : A * matInr n m R = B * matInr n m R) : A = B := by
  rw [mul_matInl, mul_matInl] at h
  rw [mul_matInr, mul_matInr] at k
  rw [← fromCols_toCols A, h, k, fromCols_toCols]
lemma matInl_mul_matFst_add :
    matInl n m R * matFst n m R + matInr n m R * matSnd n m R = 1 := by
  apply mat_cols_ext <;>
    simp [Matrix.add_mul, Matrix.mul_assoc, matFst_mul_matInl, matSnd_mul_matInr,
      matFst_mul_matInr, matSnd_mul_matInl]
end
section
variable {n m l p R : Type*} [CommRing R]
variable (A : Matrix l n R) (B : Matrix p m R)
section
variable [DecidableEq n] [DecidableEq l]
lemma msq_matInl [Fintype n] [Fintype m] [Fintype l] :
    matInl l p R * A = fromBlocks A 0 0 B * matInl n m R :=
  msq_fromRows (msq_id A) (msq_zero A B)
lemma msq_matFst [Fintype n] [Fintype l] [Fintype p] :
    matFst l p R * fromBlocks A 0 0 B = A * matFst n m R :=
  msq_fromCols (msq_id A) (msq_zero B A)
end
section
variable [DecidableEq m] [DecidableEq p]
lemma msq_matInr [Fintype n] [Fintype m] [Fintype p] :
    matInr l p R * B = fromBlocks A 0 0 B * matInr n m R :=
  msq_fromRows (msq_zero B A) (msq_id B)
lemma msq_matSnd [Fintype m] [Fintype l] [Fintype p] :
    matSnd l p R * fromBlocks A 0 0 B = B * matSnd n m R :=
  msq_fromCols (msq_zero A B) (msq_id B)
end
end
variable {n m R R' : Type*} [CommRing R] [CommRing R']
lemma map_matInl [DecidableEq n] (φ : R →+* R') :
    (matInl n m R).map φ = matInl n m R' := by
  simp [matInl, fromRows_map]
lemma map_matFst [DecidableEq n] (φ : R →+* R') :
    (matFst n m R).map φ = matFst n m R' := by
  simp [matFst, fromCols_map]
lemma map_matInr [DecidableEq m] (φ : R →+* R') :
    (matInr n m R).map φ = matInr n m R' := by
  simp [matInr, fromRows_map]
lemma map_matSnd [DecidableEq m] (φ : R →+* R') :
    (matSnd n m R).map φ = matSnd n m R' := by
  simp [matSnd, fromCols_map]
namespace RSys
variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m l p : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I l) (W : RSys K I p)
lemma dR_matInl :
    X.dR (X.sum Y) (matInl n m ℂ) = matInl n m ℂ :=
  (dR_eq_iff ..).mpr (msq_matInl X.P.val Y.P.val)
lemma dR_matFst :
    (X.sum Y).dR X (matFst n m ℂ) = matFst n m ℂ :=
  (dR_eq_iff ..).mpr (msq_matFst X.P.val Y.P.val)
lemma isHom_matInl : X.IsHom (X.sum Y) (matInl n m ℂ) :=
  IsHom.fromRows X.isHom_id (X.isHom_zero Y)
lemma isHom_matFst : (X.sum Y).IsHom X (matFst n m ℂ) :=
  IsHom.fromCols X.isHom_id (Y.isHom_zero X)
lemma subquotient_sum_left : X.Subquotient (X.sum Y) :=
  .of_mono (X.isHom_matInl Y) minj_matInl
lemma generatedBy_sum_left : X.GeneratedBy (X.sum Y) :=
  (X.subquotient_sum_left Y).generatedBy
lemma dR_matInr :
    Y.dR (X.sum Y) (matInr n m ℂ) = matInr n m ℂ :=
  (dR_eq_iff ..).mpr (msq_matInr X.P.val Y.P.val)
lemma dR_matSnd :
    (X.sum Y).dR Y (matSnd n m ℂ) = matSnd n m ℂ :=
  (dR_eq_iff ..).mpr (msq_matSnd X.P.val Y.P.val)
lemma isHom_matInr : Y.IsHom (X.sum Y) (matInr n m ℂ) :=
  IsHom.fromRows (Y.isHom_zero X) Y.isHom_id
lemma isHom_matSnd : (X.sum Y).IsHom Y (matSnd n m ℂ) :=
  IsHom.fromCols (X.isHom_zero Y) Y.isHom_id
lemma subquotient_sum_right : Y.Subquotient (X.sum Y) :=
  .of_mono (X.isHom_matInr Y) minj_matInr
lemma generatedBy_sum_right : Y.GeneratedBy (X.sum Y) :=
  (X.subquotient_sum_right Y).generatedBy
variable {X Y Z W}
lemma IsHom.toRows₁ {f : Matrix (n ⊕ m) l ℂ} (h : Z.IsHom (X.sum Y) f) :
    Z.IsHom X f.toRows₁ := by
  rw [← matFst_mul]
  exact (X.isHom_matFst Y).comp h
lemma IsHom.toCols₁ {f : Matrix l (n ⊕ m) ℂ} (h : (X.sum Y).IsHom Z f) :
    X.IsHom Z f.toCols₁ := by
  rw [← mul_matInl]
  exact h.comp (X.isHom_matInl Y)
lemma IsHom.toRows₂ {f : Matrix (n ⊕ m) l ℂ} (h : Z.IsHom (X.sum Y) f) :
    Z.IsHom Y f.toRows₂ := by
  rw [← matSnd_mul]
  exact (X.isHom_matSnd Y).comp h
lemma IsHom.toCols₂ {f : Matrix l (n ⊕ m) ℂ} (h : (X.sum Y).IsHom Z f) :
    Y.IsHom Z f.toCols₂ := by
  rw [← mul_matInr]
  exact h.comp (X.isHom_matInr Y)
lemma isHom_fromRows_iff {f : Matrix n l ℂ} {g : Matrix m l ℂ} :
    Z.IsHom (X.sum Y) (fromRows f g) ↔ Z.IsHom X f ∧ Z.IsHom Y g :=
  ⟨fun h => ⟨h.toRows₁, h.toRows₂⟩, fun h => h.1.fromRows h.2⟩
lemma isHom_fromCols_iff {f : Matrix l n ℂ} {g : Matrix l m ℂ} :
    (X.sum Y).IsHom Z (fromCols f g) ↔ X.IsHom Z f ∧ Y.IsHom Z g :=
  ⟨fun h => ⟨h.toCols₁, h.toCols₂⟩, fun h => h.1.fromCols h.2⟩
lemma isHom_fromBlocks_iff {a : Matrix l n ℂ} {b : Matrix l m ℂ}
    {c : Matrix p n ℂ} {d : Matrix p m ℂ} :
    (X.sum Y).IsHom (Z.sum W) (fromBlocks a b c d) ↔
      X.IsHom Z a ∧ Y.IsHom Z b ∧ X.IsHom W c ∧ Y.IsHom W d := by
  rw [← fromRows_fromCols_eq_fromBlocks, isHom_fromRows_iff, isHom_fromCols_iff,
    isHom_fromCols_iff, and_assoc]
end RSys
end OAI361461.Groups
end
end
section
section
noncomputable section
namespace OAI361461.Groups
open Matrix
section gl
variable {R n m k n' m' : Type*} [CommRing R]
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] [DecidableEq k] [Fintype k]
variable [DecidableEq n'] [Fintype n'] [DecidableEq m'] [Fintype m']
variable (x : GL n R) (y : GL m R) (z : GL k R)
variable (e : n ≃ n') (f : m ≃ m')
@[simp] lemma glReindex_refl : glReindex (Equiv.refl _) x = x := rfl
lemma glReindex_trans (g : n' ≃ k) :
    glReindex (e.trans g) x = glReindex g (glReindex e x) := rfl
@[simp] lemma glReindex_symm_apply (e : n ≃ n') :
    glReindex e.symm (glReindex e x) = x :=
  (glReindex e).symm_apply_apply _
@[simp] lemma glReindex_apply_symm (e : n' ≃ n) :
    glReindex e (glReindex e.symm x) = x :=
  (glReindex e).apply_symm_apply _
lemma glReindex_sumCongr :
    glReindex (Equiv.sumCongr e f) (glSum (x, y)) =
      glSum (glReindex e x, glReindex f y) := by
  ext i j
  cases i <;> cases j <;> rfl
lemma glReindex_sumComm :
    glReindex (Equiv.sumComm n m) (glSum (x, y)) = glSum (y, x) := by
  ext i j
  cases i <;> cases j <;> rfl
lemma glReindex_sumAssoc :
    glReindex (Equiv.sumAssoc n m k) (glSum (glSum (x, y), z)) =
      glSum (x, glSum (y, z)) := by
  ext i j
  rcases i with _|(_|_) <;> rcases j with _|(_|_) <;> rfl
lemma glReindex_sumEmpty [IsEmpty m] :
    glReindex (Equiv.sumEmpty n m) (glSum (x, y)) = x := rfl
lemma glReindex_emptySum [IsEmpty n] :
    glReindex (Equiv.emptySum n m) (glSum (x, y)) = y := rfl
lemma glReindex_prodCongr :
    glReindex (Equiv.prodCongr e f) (glTens (x, y)) =
      glTens (glReindex e x, glReindex f y) := rfl
lemma glReindex_prodComm :
    glReindex (Equiv.prodComm n m) (glTens (x, y)) = glTens (y, x) := by
  ext ⟨i', i⟩ ⟨j', j⟩
  exact _root_.mul_comm (x.val i j) (y.val i' j')
lemma glReindex_prodAssoc :
    glReindex (Equiv.prodAssoc n m k) (glTens (glTens (x, y), z)) =
      glTens (x, glTens (y, z)) := by
  ext ⟨i, i', i''⟩ ⟨j, j', j''⟩
  exact _root_.mul_assoc (x.val i j) (y.val i' j') (z.val i'' j'')
lemma glReindex_prodPUnit :
    glReindex (Equiv.prodPUnit n) (glTens (x, (1 : GL PUnit R))) = x := by
  ext i j
  simp
lemma glReindex_punitProd :
    glReindex (Equiv.punitProd n) (glTens ((1 : GL PUnit R), x)) = x := by
  ext i j
  simp
lemma glReindex_sumProdDistrib :
    glReindex (Equiv.sumProdDistrib n m k) (glTens (glSum (x, y), z)) =
      glSum (glTens (x, z), glTens (y, z)) := by
  ext i j
  cases i <;> cases j <;> simp
lemma glReindex_prodSumDistrib :
    glReindex (Equiv.prodSumDistrib n m k) (glTens (x, glSum (y, z))) =
      glSum (glTens (x, y), glTens (x, z)) := by
  ext i j
  cases i <;> cases j <;> simp
lemma glReindex_glDual : glReindex e (glDual x) = glDual (glReindex e x) := rfl
lemma glDual_glSum : glDual (glSum (x, y)) = glSum (glDual x, glDual y) := by
  ext i j
  cases i <;> cases j <;> rfl
lemma glDual_glTens : glDual (glTens (x, y)) = glTens (glDual x, glDual y) := rfl
end gl
variable {n m k n' m' : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] [DecidableEq k] [Fintype k]
variable [DecidableEq n'] [Fintype n'] [DecidableEq m'] [Fintype m']
namespace TensorExpr
def idxCongr (e : n ≃ n') (u : TensorExpr) : u.idx n ≃ u.idx n' :=
  TensorExpr.rec (motive := fun v => v.idx n ≃ v.idx n')
    e (.refl Unit) (fun _ _ i j => .sumCongr i j) (fun _ _ i j => .prodCongr i j)
      (fun _ i => i) u
lemma glReindex_eval {R : Type*} [CommRing R] (x : GL n R) (e : n ≃ n') (u : TensorExpr) :
    glReindex (u.idxCongr e) (u.eval x) = u.eval (glReindex e x) := by
  induction u with
  | x => rfl
  | one => rfl
  | plus u v ih jh =>
    rw [eval_plus, eval_plus, ← ih, ← jh]
    exact glReindex_sumCongr ..
  | tens u v ih jh =>
    rw [eval_tens, eval_tens, ← ih, ← jh]
    exact glReindex_prodCongr ..
  | dual u ih => rw [eval_dual, eval_dual, ← ih]; rfl
end TensorExpr
namespace RSys
variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I k)
variable (e : n ≃ n') (f : m ≃ m')
@[simp] lemma reindex_refl : X.reindex (.refl _) = X := rfl
lemma reindex_trans (g : n' ≃ k) : X.reindex (e.trans g) = (X.reindex e).reindex g := rfl
@[simp] lemma reindex_reindex_symm : (X.reindex e).reindex e.symm = X := by
  rw [← reindex_trans, Equiv.self_trans_symm, reindex_refl]
@[simp] lemma reindex_symm_reindex (e : n' ≃ n) :
    (X.reindex e.symm).reindex e = X :=
  X.reindex_reindex_symm e.symm
lemma reindex_eq_iff_eq_reindex_symm (e : n ≃ m) :
    X.reindex e = Y ↔ X = Y.reindex e.symm :=
  ⟨fun h => by rw [← h, reindex_reindex_symm], fun h => by rw [h, reindex_symm_reindex]⟩
lemma reindex_sumCongr :
    (X.sum Y).reindex (Equiv.sumCongr e f) = (X.reindex e).sum (Y.reindex f) :=
  RSys.ext (glReindex_sumCongr ..) (funext fun _ => glReindex_sumCongr ..)
lemma reindex_sumComm :
    (X.sum Y).reindex (Equiv.sumComm n m) = Y.sum X :=
  RSys.ext (glReindex_sumComm ..) (funext fun _ => glReindex_sumComm ..)
lemma reindex_sumAssoc :
    ((X.sum Y).sum Z).reindex (Equiv.sumAssoc n m k) = X.sum (Y.sum Z) :=
  RSys.ext (glReindex_sumAssoc ..) (funext fun _ => glReindex_sumAssoc ..)
lemma reindex_sumEmpty [IsEmpty m] :
    (X.sum Y).reindex (Equiv.sumEmpty n m) = X :=
  RSys.ext (glReindex_sumEmpty ..) (funext fun _ => glReindex_sumEmpty ..)
lemma reindex_emptySum [IsEmpty n] :
    (X.sum Y).reindex (Equiv.emptySum n m) = Y :=
  RSys.ext (glReindex_emptySum ..) (funext fun _ => glReindex_emptySum ..)
lemma reindex_prodCongr :
    (X.tens Y).reindex (Equiv.prodCongr e f) = (X.reindex e).tens (Y.reindex f) :=
  RSys.ext (glReindex_prodCongr ..) (funext fun _ => glReindex_prodCongr ..)
lemma reindex_prodComm :
    (X.tens Y).reindex (Equiv.prodComm n m) = Y.tens X :=
  RSys.ext (glReindex_prodComm ..) (funext fun _ => glReindex_prodComm ..)
lemma reindex_prodAssoc :
    ((X.tens Y).tens Z).reindex (Equiv.prodAssoc n m k) = X.tens (Y.tens Z) :=
  RSys.ext (glReindex_prodAssoc ..) (funext fun _ => glReindex_prodAssoc ..)
lemma reindex_prodPUnit :
    (X.tens (unit K I)).reindex (Equiv.prodPUnit n) = X :=
  RSys.ext (glReindex_prodPUnit ..) (funext fun _ => glReindex_prodPUnit ..)
lemma reindex_punitProd :
    ((unit K I).tens X).reindex (Equiv.punitProd n) = X :=
  RSys.ext (glReindex_punitProd ..) (funext fun _ => glReindex_punitProd ..)
lemma reindex_sumProdDistrib :
    ((X.sum Y).tens Z).reindex (Equiv.sumProdDistrib n m k) = (X.tens Z).sum (Y.tens Z) :=
  RSys.ext (glReindex_sumProdDistrib ..) (funext fun _ => glReindex_sumProdDistrib ..)
lemma reindex_prodSumDistrib :
    (X.tens (Y.sum Z)).reindex (Equiv.prodSumDistrib n m k) = (X.tens Y).sum (X.tens Z) :=
  RSys.ext (glReindex_prodSumDistrib ..) (funext fun _ => glReindex_prodSumDistrib ..)
lemma reindex_dual :
    X.dual.reindex e = (X.reindex e).dual := rfl
lemma reindex_eval (u : TensorExpr) :
    (X.eval u).reindex (u.idxCongr e) = (X.reindex e).eval u :=
  RSys.ext (u.glReindex_eval ..) (funext fun _ => u.glReindex_eval ..)
lemma reindex_changeFrames (b d) :
    (X.changeFrames b d).reindex e =
      (X.reindex e).changeFrames (glReindex e b) (glReindex e d) := by
  simp [RSys.ext_iff, funext_iff]
@[simp] lemma reindex_trivialSys :
    (trivialSys K I n).reindex e = trivialSys K I n' := by
  simp [RSys.ext_iff, funext_iff]
@[simp] lemma dual_dual : X.dual.dual = X := rfl
@[simp] lemma dual_unit : (unit K I).dual = unit K I := by
  simp [RSys.ext_iff, funext_iff]
lemma dual_sum : (X.sum Y).dual = X.dual.sum Y.dual :=
  RSys.ext (glDual_glSum ..) (funext fun _ => glDual_glSum ..)
lemma dual_tens : (X.tens Y).dual = X.dual.tens Y.dual := rfl
@[simp] lemma dual_trivialSys :
    (trivialSys K I n).dual = trivialSys K I n := by
  simp [RSys.ext_iff, funext_iff]
lemma dual_eval (u : TensorExpr) :
    (X.eval u).dual = X.dual.eval u := by
  induction u with
  | x => rfl
  | one => exact dual_unit
  | plus _ _ ih jh => rw [eval_plus, dual_sum, ih, jh, eval_plus]
  | tens _ _ ih jh => rw [eval_tens, dual_tens, ih, jh, eval_tens]
  | dual _ ih => rw [eval_dual, ih, eval_dual]
open MatrixApprox
lemma dR_reindex :
    X.dR (X.reindex e) (basisMap ℂ e) = basisMap ℂ e := by
  rw [dR, reindex_P, gl_mul_inv_eq, msq_glReindex]
lemma isHom_reindex : X.IsHom (X.reindex e) (basisMap ℂ e) where
  rat := fun σ _ => basisMap_map ℂ e σ
  rat_dR := by
    rw [dR_reindex]
    exact fun σ _ => basisMap_map ℂ e σ
  comm _ := msq_glReindex ..
lemma reindex_dR (g : Matrix m n ℂ) :
    (X.reindex e).dR (Y.reindex f) (Matrix.reindex f e g) =
      Matrix.reindex f e (X.dR Y g) := by
  simp [dR]
variable {X Y} in
lemma IsHom.reindex {g : Matrix m n ℂ} (h : X.IsHom Y g) :
    (X.reindex e).IsHom (Y.reindex f) (Matrix.reindex f e g) where
  rat σ hσ := congrArg (Matrix.reindex f e) (h.rat σ hσ)
  rat_dR := by
    rw [reindex_dR]
    exact fun σ hσ => congrArg (Matrix.reindex f e) (h.rat_dR σ hσ)
  comm i := by simp [h.comm]
lemma reindex_subquotient : (X.reindex e).Subquotient X :=
  ⟨.of n, X, _, _, X.isHom_reindex (.refl n), (mbij_basisMap _).1,
    X.isHom_reindex e, (mbij_basisMap _).2⟩
lemma subquotient_reindex : X.Subquotient (X.reindex e) := by
  simpa using (X.reindex e).reindex_subquotient e.symm
variable {p : Pred K I}
lemma Pred.TensorClosed.reindex (h : p.TensorClosed) {X : RSys K I n} (hx : p X)
    (e : n ≃ n') : p (X.reindex e) :=
  h.subquotient hx (X.reindex_subquotient e)
lemma Pred.TensorClosed.reindex_iff (h : p.TensorClosed) :
    p (X.reindex e) ↔ p X :=
  ⟨fun hx => h.subquotient hx (X.subquotient_reindex e), fun hx => h.reindex hx e⟩
end RSys
end OAI361461.Groups
end
end
end
section
noncomputable section
namespace OAI361461.Groups.RSys
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective Exact)
variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m l p : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I l) (W : RSys K I p)
variable {X Y Z W}
lemma exists_roof_of_epi_mono {f : Matrix l n ℂ} {g : Matrix l m ℂ}
    (hf : X.IsHom Z f) (hs : Surjective f.mulVec)
    (hg : Y.IsHom Z g) (hi : Injective g.mulVec) :
    ∃ (u : FI) (V : RSys K I u) (i : Matrix n u ℂ) (q : Matrix m u ℂ),
      V.IsHom X i ∧ Injective i.mulVec ∧ V.IsHom Y q ∧ Surjective q.mulVec ∧
        f * i = g * q ∧ i.mulVecLin.range = g.mulVecLin.range.comap f.mulVecLin := by
  obtain ⟨u, V, i, hiV, hii, he⟩ := (hg.range.comap hf).exists_mono
  have hr : (f * i).mulVecLin.range = g.mulVecLin.range := by
    rw [mat_range_mul, he, Submodule.map_comap_eq_of_surjective (f := f.mulVecLin) hs]
  obtain ⟨q, hq, heq⟩ := hg.lift hi (hf.comp hiV) hr.le
  refine ⟨u, V, i, q, hiV, hii, hq, ?_, heq.symm, he⟩
  rw [← heq] at hr
  intro v
  obtain ⟨w, hw⟩ := hr.ge (show g *ᵥ v ∈ g.mulVecLin.range from ⟨v, rfl⟩)
  exact ⟨w, hi ((mulVec_mulVec ..).trans hw)⟩
namespace Subquotient
lemma of_epi_mono {f : Matrix l n ℂ} {g : Matrix l m ℂ}
    (hf : X.IsHom Z f) (hs : Surjective f.mulVec)
    (hg : Y.IsHom Z g) (hi : Injective g.mulVec) :
    Y.Subquotient X := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq', _⟩ := exists_roof_of_epi_mono hf hs hg hi
  exact .of_mono_epi hi hi' hq hq'
lemma trans (h : X.Subquotient Y) (h' : Y.Subquotient Z) :
    X.Subquotient Z := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
  obtain ⟨_, _, _, _, hj, hj', hr, hr'⟩ := h'
  obtain ⟨_, _, _, _, ha, ha', hb, hb'⟩ := of_epi_mono hr hr' hi hi'
  exact .of_mono_epi (hj.comp ha) (minj_mul hj' ha') (hq.comp hb) (msurj_mul hq' hb')
lemma sum (h : X.Subquotient Y) (h' : Z.Subquotient W) :
    (X.sum Z).Subquotient (Y.sum W) := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
  obtain ⟨_, _, _, _, hj, hj', hr, hr'⟩ := h'
  exact .of_mono_epi (hi.sum hj) (minj_sum hi' hj')
    (hq.sum hr) (msurj_sum hq' hr')
lemma tens (h : X.Subquotient Y) (h' : Z.Subquotient W) :
    (X.tens Z).Subquotient (Y.tens W) := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
  obtain ⟨_, _, _, _, hj, hj', hr, hr'⟩ := h'
  exact .of_mono_epi (hi.tens hj) (minj_kronecker hi' hj')
    (hq.tens hr) (msurj_kronecker hq' hr')
lemma dual (h : X.Subquotient Y) :
    X.dual.Subquotient Y.dual := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
  exact .of_epi_mono hi.dual (msurj_transpose.mpr hi') hq.dual (minj_transpose.mpr hq')
lemma eval (h : X.Subquotient Y) (e : TensorExpr) :
    (X.eval e).Subquotient (Y.eval e) := by
  induction e with
  | x => exact h
  | one => exact .refl _
  | plus _ _ ih jh => exact ih.sum jh
  | tens _ _ ih jh => exact ih.tens jh
  | dual _ ih => exact ih.dual
end Subquotient
lemma subquotient_dual_iff : X.dual.Subquotient Y.dual ↔ X.Subquotient Y :=
  ⟨fun h => h.dual, fun h => h.dual⟩
lemma subquotient_iff_epi_mono :
    X.Subquotient Y ↔
      ∃ (u : FI) (V : RSys K I u) (f : Matrix u m ℂ) (g : Matrix u n ℂ),
        Y.IsHom V f ∧ Surjective f.mulVec ∧ X.IsHom V g ∧ Injective g.mulVec := by
  constructor
  · intro h
    obtain ⟨u, V, i, q, hi, hi', hq, hq'⟩ := h.dual
    exact ⟨u, V.dual, iᵀ, qᵀ, hi.dual, msurj_transpose.mpr hi', hq.dual,
      minj_transpose.mpr hq'⟩
  · rintro ⟨_, _, _, _, hf, hf', hg, hg'⟩
    exact .of_epi_mono hf hf' hg hg'
lemma isomorphic_reindex (X : RSys K I n) (e : n ≃ m) :
    X.Isomorphic (X.reindex e) :=
  (X.isHom_reindex e).isomorphic (mbij_basisMap e)
lemma Isomorphic.subquotient_iff (h : X.Isomorphic Y) (h' : Z.Isomorphic W) :
    X.Subquotient Z ↔ Y.Subquotient W :=
  ⟨fun hx => (h.symm.subquotient.trans hx).trans h'.subquotient,
    fun hy => (h.subquotient.trans hy).trans h'.symm.subquotient⟩
lemma subquotient_reindex_iff (e : n ≃ l) (d : m ≃ p) :
    (X.reindex e).Subquotient (Y.reindex d) ↔ X.Subquotient Y :=
  ((X.isomorphic_reindex e).subquotient_iff (Y.isomorphic_reindex d)).symm
lemma subquotient_iff_relation :
    X.Subquotient Y ↔
      ∃ S, (Y.sum X).IsSub S ∧
        (SetLike.coe S).InjOn (matFst m n ℂ).mulVec ∧
        S.map (matSnd m n ℂ).mulVecLin = ⊤ := by
  constructor
  · rintro ⟨_, _, i, q, hi, hi', hq, hq'⟩
    refine ⟨_, (hi.fromRows hq).range, ?_, ?_⟩
    · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ he
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec,
        matFst_mul_rows] at he
      rw [hi' he]
    · rw [← mat_range_mul, matSnd_mul_rows, mat_range_eq_top]
      exact hq'
  · rintro ⟨S, h, h₁, h₂⟩
    obtain ⟨_, _, i, hi, hi', rfl⟩ := h.exists_mono
    rw [← mat_range_mul, mat_range_eq_top] at h₂
    refine .of_mono_epi ((Y.isHom_matFst X).comp hi) ?_ ((Y.isHom_matSnd X).comp hi) h₂
    intro v w he
    rw [← mulVec_mulVec, ← mulVec_mulVec] at he
    exact hi' (h₁ ⟨v, rfl⟩ ⟨w, rfl⟩ he)
namespace Subquotient
variable {U : RSys L J n} {V : RSys L J m}
lemma transfer (h : U.Subquotient V)
    (h' : ∀ S, (V.sum U).IsSub S → (Y.sum X).IsSub S) :
    X.Subquotient Y := by
  obtain ⟨S, hS, h₁, h₂⟩ := subquotient_iff_relation.mp h
  exact subquotient_iff_relation.mpr ⟨S, h' S hS, h₁, h₂⟩
lemma of_gen (h : U.Subquotient V)
    (h' : ∀ i, ∃ j, X.gen i = U.gen j ∧ Y.gen i = V.gen j) :
    X.Subquotient Y := by
  refine h.transfer fun S hS => hS.of_gen fun i => ?_
  obtain ⟨j, hx, hy⟩ := h' i
  exact ⟨j, by rw [sum_gen, sum_gen, hx, hy]⟩
lemma of_reads (h : U.Subquotient V)
    {r : Gen K I → J} (hX : Reads r U X) (hY : Reads r V Y) :
    X.Subquotient Y :=
  h.transfer fun _ hS => hS.of_reads (hY.sum hX)
end Subquotient
lemma exists_homs_iff {i : Matrix m l ℂ} {q : Matrix n l ℂ}
    (hi : Injective (fromRows i q).mulVec) :
    (∃ Z : RSys K I l, Z.IsHom Y i ∧ Z.IsHom X q) ↔
      IsRationalPoint ℚ i ∧ IsRationalPoint ℚ q ∧
        (Y.sum X).IsSub (fromRows i q).mulVecLin.range := by
  constructor
  · rintro ⟨_, hi, hq⟩
    exact ⟨hi.rat, hq.rat, (hi.fromRows hq).range⟩
  · rintro ⟨ri, rq, h⟩
    obtain ⟨Z, hZ⟩ := h.exists_domain (ri.fromRows rq) hi
    exact ⟨Z, isHom_fromRows_iff.mp hZ⟩
lemma transfer_roof {i : Matrix m l ℂ} {q : Matrix n l ℂ}
    {U : RSys L J n} {V : RSys L J m} {R : RSys L J l}
    (hi : R.IsHom V i) (hi' : Injective i.mulVec) (hq : R.IsHom U q)
    (h : ∀ S, (V.sum U).IsSub S → (Y.sum X).IsSub S) :
    ∃ Z : RSys K I l, Z.IsHom Y i ∧ Z.IsHom X q := by
  have hm : Injective (fromRows i q).mulVec :=
    minj_of_mul (A := matFst m n ℂ) (by rwa [matFst_mul_rows])
  exact (exists_homs_iff hm).mpr ⟨hi.rat, hq.rat, h _ (hi.fromRows hq).range⟩
lemma isHom_iff_graph {f : Matrix m n ℂ} :
    X.IsHom Y f ↔ (X.sum Y).IsSub (fromRows (1 : Matrix n n ℂ) f).mulVecLin.range := by
  refine ⟨fun h => (X.isHom_id.fromRows h).range, fun h => ?_⟩
  obtain ⟨_, R, i, hi, _, he⟩ := h.exists_mono
  let g := matFst n m ℂ * i
  have hg : R.IsHom X g := (X.isHom_matFst Y).comp hi
  have hs : Surjective g.mulVec := by
    dsimp only [g]
    rw [← mat_range_eq_top, mat_range_mul, he,
      ← mat_range_mul, matFst_mul_rows, mat_range_eq_top]
    exact msurj_one
  have hf : f * g = matSnd n m ℂ * i := by
    dsimp only [g]
    obtain ⟨j, rfl⟩ := mat_range_lift he.le
    rw [← Matrix.mul_assoc (matFst n m ℂ), ← Matrix.mul_assoc (matSnd n m ℂ),
      matFst_mul_rows, matSnd_mul_rows, Matrix.one_mul]
  apply hg.cancel_right hs
  rw [hf]
  exact (X.isHom_matSnd Y).comp hi
end OAI361461.Groups.RSys
end
end
section
noncomputable section
namespace OAI361461.Groups.RSys
variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n : Type} [DecidableEq n] [Fintype n]
def Principal (X : RSys K I n) : Pred K I :=
  fun _ _ _ Y => Y.GeneratedBy X
def Pred.SinglyGenerated (p : Pred K I) : Prop :=
  ∃ (n : FI) (X : RSys K I n), p = X.Principal
theorem singlyGenerated_principal (X : RSys K I n) : Pred.SinglyGenerated X.Principal :=
  ⟨.of n, X, rfl⟩
universe u
class Goursat : Prop where
  criterion {K : IntermediateField ℚ ℂ} {I : Type u} {n m : Type}
      [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      (X : RSys K I n) (Y : RSys K I m) (a b) :
    glSum (a, b) ∈ (X.sum Y).group ↔
      ∀ ⦃r : Type⦄ [DecidableEq r] [Fintype r] ⦃Z : RSys K I r⦄,
        Z.GeneratedBy X → Z.GeneratedBy Y →
        ∃ c, glSum (a, c) ∈ (X.sum Z).group ∧ glSum (b, c) ∈ (Y.sum Z).group
  criterion_single {K : IntermediateField ℚ ℂ} {I : Type u} {n m r : Type}
      [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] [DecidableEq r] [Fintype r]
      {X : RSys K I n} {Y : RSys K I m} {Z : RSys K I r} :
    X.Principal ⊓ Y.Principal = Z.Principal → ∀ {a b},
      glSum (a, b) ∈ (X.sum Y).group ↔
        ∃ c, glSum (a, c) ∈ (X.sum Z).group ∧ glSum (b, c) ∈ (Y.sum Z).group
  singly_generated {K : IntermediateField ℚ ℂ} {I : Type u} {p q : Pred K I} :
    p.TensorClosed → q.SinglyGenerated → p ≤ q → p.SinglyGenerated
end OAI361461.Groups.RSys
end
end
section
noncomputable section
namespace OAI361461.Groups.RSys
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective Exact)
variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m l p : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I l) (W : RSys K I p)
namespace GeneratedBy
lemma unit : (RSys.unit K I).GeneratedBy X :=
  ⟨.one, .refl _⟩
variable {X Y Z}
lemma sum (h : X.GeneratedBy Z) (h' : Y.GeneratedBy Z) :
    (X.sum Y).GeneratedBy Z :=
  let ⟨e, he⟩ := h
  let ⟨f, hf⟩ := h'
  ⟨.plus e f, he.sum hf⟩
lemma tens (h : X.GeneratedBy Z) (h' : Y.GeneratedBy Z) :
    (X.tens Y).GeneratedBy Z :=
  let ⟨e, he⟩ := h
  let ⟨f, hf⟩ := h'
  ⟨.tens e f, he.tens hf⟩
lemma dual (h : X.GeneratedBy Y) :
    X.dual.GeneratedBy Y :=
  let ⟨e, he⟩ := h
  ⟨.dual e, he.dual⟩
lemma subquotient (h : Y.GeneratedBy Z) (h' : X.Subquotient Y) :
    X.GeneratedBy Z :=
  let ⟨e, he⟩ := h
  ⟨e, h'.trans he⟩
end GeneratedBy
lemma tensorClosed_principal : X.Principal.TensorClosed where
  unit := GeneratedBy.unit X
  sum _ _ _ _ _ _ _ _ := GeneratedBy.sum
  tens _ _ _ _ _ _ _ _ := GeneratedBy.tens
  dual _ _ _ _ := GeneratedBy.dual
  subquotient _ _ _ _ _ _ _ _ := GeneratedBy.subquotient
lemma principal_apply : Y.Principal X ↔ X.GeneratedBy Y := Iff.rfl
lemma principal_self : X.Principal X := GeneratedBy.refl X
lemma eval_generatedBy (e : TensorExpr) : (X.eval e).GeneratedBy X :=
  ⟨e, .refl _⟩
lemma sum_generatedBy_iff :
    (X.sum Y).GeneratedBy Z ↔ X.GeneratedBy Z ∧ Y.GeneratedBy Z :=
  ⟨fun h => ⟨h.subquotient (X.subquotient_sum_left Y),
    h.subquotient (X.subquotient_sum_right Y)⟩,
    fun h => h.1.sum h.2⟩
variable {X Y Z W} {P Q : Pred K I}
lemma GeneratedBy.trans (h : X.GeneratedBy Y) (h' : Y.GeneratedBy Z) :
    X.GeneratedBy Z :=
  Z.tensorClosed_principal.generatedBy h' h
lemma GeneratedBy.eval (h : X.GeneratedBy Y) (e : TensorExpr) :
    (X.eval e).GeneratedBy Y :=
  (X.eval_generatedBy e).trans h
lemma Pred.TensorClosed.principal_le (h : P.TensorClosed) (hX : P X) :
    X.Principal ≤ P :=
  fun _ _ _ _ hY => h.generatedBy hX hY
lemma Pred.TensorClosed.principal_le_iff (h : P.TensorClosed) :
    X.Principal ≤ P ↔ P X :=
  ⟨fun h' => h' _ _ _ X X.principal_self, h.principal_le⟩
lemma GeneratedBy.principal_le (h : X.GeneratedBy Y) :
    X.Principal ≤ Y.Principal :=
  Y.tensorClosed_principal.principal_le h
lemma principal_le_principal :
    X.Principal ≤ Y.Principal ↔ X.GeneratedBy Y :=
  Y.tensorClosed_principal.principal_le_iff
lemma principal_eq_principal :
    X.Principal = Y.Principal ↔ X.GeneratedBy Y ∧ Y.GeneratedBy X :=
  le_antisymm_iff.trans (and_congr principal_le_principal principal_le_principal)
lemma Isomorphic.generatedBy (h : X.Isomorphic Y) :
    X.GeneratedBy Y :=
  h.subquotient.generatedBy
lemma Isomorphic.principal_eq (h : X.Isomorphic Y) : X.Principal = Y.Principal :=
  principal_eq_principal.mpr ⟨h.generatedBy, h.symm.generatedBy⟩
lemma Isomorphic.generatedBy_iff (h : X.Isomorphic Y) (h' : Z.Isomorphic W) :
    X.GeneratedBy Z ↔ Y.GeneratedBy W := by
  simp only [← principal_le_principal, h.principal_eq, h'.principal_eq]
lemma principal_dual (X : RSys K I n) : X.dual.Principal = X.Principal :=
  principal_eq_principal.mpr
    ⟨(GeneratedBy.refl X).dual, (GeneratedBy.refl X.dual).dual⟩
lemma dual_generatedBy_iff : X.dual.GeneratedBy Y ↔ X.GeneratedBy Y :=
  ⟨fun h => h.dual, GeneratedBy.dual⟩
lemma generatedBy_dual_iff : X.GeneratedBy Y.dual ↔ X.GeneratedBy Y := by
  simp only [← principal_apply, principal_dual]
lemma principal_reindex (X : RSys K I n) (e : n ≃ m) :
    (X.reindex e).Principal = X.Principal :=
  (X.isomorphic_reindex e).symm.principal_eq
lemma GeneratedBy.reindex (h : X.GeneratedBy Y) (e : n ≃ l) :
    (X.reindex e).GeneratedBy Y :=
  h.subquotient (X.reindex_subquotient e)
namespace Pred
lemma generate_mono : Monotone (Generate (K := K) (I := I)) :=
  fun _ Q le => generate_le (le.trans (le_generate Q)) Q.tensorClosed_generate
lemma TensorClosed.generate_le_iff (h : Q.TensorClosed) :
    P.Generate ≤ Q ↔ P ≤ Q :=
  ⟨(le_generate P).trans, fun le => Pred.generate_le le h⟩
lemma TensorClosed.generate_eq (h : P.TensorClosed) : P.Generate = P :=
  le_antisymm (h.generate_le_iff.mpr le_rfl) (le_generate P)
lemma generate_generate (P : Pred K I) : P.Generate.Generate = P.Generate :=
  P.tensorClosed_generate.generate_eq
lemma generate_bot : Generate (⊥ : Pred K I) = (unit K I).Principal :=
  le_antisymm (generate_le bot_le (tensorClosed_principal _))
    ((tensorClosed_generate _).principal_le Generate.unit)
lemma apply_le (h : P ≤ Q) (hX : P X) : Q X :=
  h _ _ _ _ hX
lemma inf_iff : (P ⊓ Q) X ↔ P X ∧ Q X := Iff.rfl
lemma sup_iff : (P ⊔ Q) X ↔ P X ∨ Q X := Iff.rfl
variable {α : Sort*} (p : α → Pred K I) (X)
lemma iInf_iff : (⨅ i, p i) X ↔ ∀ i, p i X := by
  simp only [iInf_apply, iInf_Prop_eq]
lemma iSup_iff : (⨆ i, p i) X ↔ ∃ i, p i X := by
  simp only [iSup_apply, iSup_Prop_eq]
variable {X p}
lemma tensorClosed_iff_generate_le : P.TensorClosed ↔ P.Generate ≤ P :=
  ⟨fun h => h.generate_eq.le, fun h =>
    (le_antisymm h (le_generate _)) ▸ P.tensorClosed_generate⟩
lemma TensorClosed.inf (h : P.TensorClosed) (h' : Q.TensorClosed) :
    (P ⊓ Q).TensorClosed :=
  tensorClosed_iff_generate_le.mpr
    (le_inf (generate_le inf_le_left h) (generate_le inf_le_right h'))
lemma tensorClosed_iInf (h : ∀ i, (p i).TensorClosed) :
    (⨅ i, p i).TensorClosed :=
  tensorClosed_iff_generate_le.mpr (le_iInf fun i => generate_le (iInf_le p i) (h i))
lemma tensorClosed_top : TensorClosed (⊤ : Pred K I) :=
  tensorClosed_iff_generate_le.mpr le_top
lemma exists_both_of_directed (h : Directed (· ≤ ·) p)
    (hx : (⨆ i, p i) X) (hy : (⨆ i, p i) Y) :
    ∃ i, p i X ∧ p i Y := by
  obtain ⟨i, hi⟩ := (iSup_iff _ _).mp hx
  obtain ⟨j, hj⟩ := (iSup_iff _ _).mp hy
  obtain ⟨k, hik, hjk⟩ := h i j
  exact ⟨k, apply_le hik hi, apply_le hjk hj⟩
lemma tensorClosed_iSup_of_directed [Nonempty α] (h : ∀ i, (p i).TensorClosed)
    (hd : Directed (· ≤ ·) p) :
    (⨆ i, p i).TensorClosed where
  unit := (iSup_iff _ _).mpr ⟨Classical.arbitrary α, (h _).unit⟩
  sum _ _ _ _ _ _ _ _ hx hy := by
    obtain ⟨i, hx', hy'⟩ := exists_both_of_directed hd hx hy
    exact apply_le (le_iSup p i) ((h i).sum hx' hy')
  tens _ _ _ _ _ _ _ _ hx hy := by
    obtain ⟨i, hx', hy'⟩ := exists_both_of_directed hd hx hy
    exact apply_le (le_iSup p i) ((h i).tens hx' hy')
  dual _ _ _ _ hx := by
    obtain ⟨i, hx'⟩ := (iSup_iff _ _).mp hx
    exact apply_le (le_iSup p i) ((h i).dual hx')
  subquotient _ _ _ _ _ _ _ _ hx he := by
    obtain ⟨i, hx'⟩ := (iSup_iff _ _).mp hx
    exact apply_le (le_iSup p i) ((h i).subquotient hx' he)
lemma generate_iSup_of_directed [Nonempty α] (hd : Directed (· ≤ ·) p) :
    (⨆ i, p i).Generate = ⨆ i, (p i).Generate := by
  apply le_antisymm _ (iSup_le (fun i => generate_mono (le_iSup p i)))
  apply generate_le (iSup_mono fun i => le_generate _)
  apply tensorClosed_iSup_of_directed (fun i => tensorClosed_generate _)
  intro i j
  obtain ⟨k, hik, hjk⟩ := hd i j
  exact ⟨k, generate_mono hik, generate_mono hjk⟩
namespace TensorClosed
lemma mono (h : P.TensorClosed) (hy : P Y) {f : Matrix m n ℂ}
    (hf : X.IsHom Y f) (hi : Injective f.mulVec) : P X :=
  h.subquotient hy (.of_mono hf hi)
lemma epi (h : P.TensorClosed) (hx : P X) {f : Matrix m n ℂ}
    (hf : X.IsHom Y f) (hs : Surjective f.mulVec) : P Y :=
  h.subquotient hx (.of_epi hf hs)
lemma iso (h : P.TensorClosed) (hx : P X) (e : X.Isomorphic Y) : P Y :=
  h.subquotient hx e.symm.subquotient
lemma iso_iff (h : P.TensorClosed) (e : X.Isomorphic Y) : P X ↔ P Y :=
  ⟨fun hx => h.iso hx e, fun hy => h.iso hy e.symm⟩
lemma dual_iff (h : P.TensorClosed) : P X.dual ↔ P X :=
  ⟨fun hx => h.dual hx, fun hx => h.dual hx⟩
lemma sum_iff (h : P.TensorClosed) : P (X.sum Y) ↔ P X ∧ P Y :=
  ⟨fun hxy => ⟨h.subquotient hxy (X.subquotient_sum_left Y),
    h.subquotient hxy (X.subquotient_sum_right Y)⟩,
    fun hxy => h.sum hxy.1 hxy.2⟩
end TensorClosed
lemma TensorClosed.of_epi (unit : P (RSys.unit K I))
    (sum : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄, P A → P B → P (A.sum B))
    (tens : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄, P A → P B → P (A.tens B))
    (dual : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄, P A → P A.dual)
    (epi : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ ⦃f : Matrix b a ℂ⦄,
      P A → A.IsHom B f → Surjective f.mulVec → P B) :
    P.TensorClosed where
  unit := unit
  sum := sum
  tens := tens
  dual := dual
  subquotient _ _ _ _ _ _ _ _ hy h := by
    obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
    exact epi (dual (epi (dual hy) hi.dual (msurj_transpose.mpr hi'))) hq hq'
lemma TensorClosed.of_mono (unit : P (RSys.unit K I))
    (sum : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄, P A → P B → P (A.sum B))
    (tens : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄, P A → P B → P (A.tens B))
    (dual : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄, P A → P A.dual)
    (mono : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ ⦃f : Matrix b a ℂ⦄,
      P B → A.IsHom B f → Injective f.mulVec → P A) :
    P.TensorClosed :=
  .of_epi unit sum tens dual <| by
    intro _ _ _ _ _ _ _ _ _ hx hf hs
    exact dual (mono (dual hx) hf.dual (minj_transpose.mpr hs))
end Pred
namespace GeneratedBy
variable {motive : ∀ {a : Type} [DecidableEq a] [Fintype a] (A : RSys K I a),
  A.GeneratedBy Y → Prop}
variable
    (base : motive Y (.refl _))
    (unit : motive (RSys.unit K I) (.unit _))
    (sum : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄
      (h : A.GeneratedBy Y) (k : B.GeneratedBy Y),
      motive A h → motive B k → motive (A.sum B) (h.sum k))
    (tens : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄
      (h : A.GeneratedBy Y) (k : B.GeneratedBy Y),
      motive A h → motive B k → motive (A.tens B) (h.tens k))
    (dual : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄
      (h : A.GeneratedBy Y),
      motive A h → motive A.dual h.dual)
include base unit sum tens dual
lemma induction
    (subquotient : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄
      (h : B.GeneratedBy Y) (k : A.Subquotient B),
      motive B h → motive A (h.subquotient k))
    {a : Type} [DecidableEq a] [Fintype a] {A : RSys K I a}
    (h : A.GeneratedBy Y) :
    motive A h := by
  suffices aux : ∀ e : TensorExpr, motive (Y.eval e) (Y.eval_generatedBy e) by
    obtain ⟨e, he⟩ := h
    exact subquotient _ he (aux e)
  intro e
  induction e with
  | x => exact base
  | one => exact unit
  | plus _ _ ih jh => exact sum _ _ ih jh
  | tens _ _ ih jh => exact tens _ _ ih jh
  | dual _ ih => exact dual _ ih
lemma induction_epi
    (epi : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ ⦃f : Matrix b a ℂ⦄
      (h : A.GeneratedBy Y) (hf : A.IsHom B f) (hs : Surjective f.mulVec),
      motive A h → motive B (h.subquotient (.of_epi hf hs)))
    {a : Type} [DecidableEq a] [Fintype a] {A : RSys K I a}
    (h : A.GeneratedBy Y) :
    motive A h := by
  refine GeneratedBy.induction base unit sum tens dual ?_ h
  intro _ _ _ _ _ _ _ _ h k ih
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := k
  exact epi _ hq hq' (dual _ (epi _ hi.dual (msurj_transpose.mpr hi') (dual h ih)))
lemma induction_mono
    (mono : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ ⦃f : Matrix b a ℂ⦄
      (h : B.GeneratedBy Y) (hf : A.IsHom B f) (hi : Injective f.mulVec),
      motive B h → motive A (h.subquotient (.of_mono hf hi)))
    {a : Type} [DecidableEq a] [Fintype a] {A : RSys K I a}
    (h : A.GeneratedBy Y) :
    motive A h := by
  refine induction_epi base unit sum tens dual ?_ h
  intro _ _ _ _ _ _ _ _ _ h hf hs ih
  exact dual _ (mono _ hf.dual (minj_transpose.mpr hs) (dual h ih))
end GeneratedBy
lemma principal_sum (X : RSys K I n) (Y : RSys K I m) :
    (X.sum Y).Principal = Pred.Generate (X.Principal ⊔ Y.Principal) :=
  le_antisymm
    ((Pred.tensorClosed_generate _).principal_le (.sum
      (.of (Or.inl X.principal_self)) (.of (Or.inr Y.principal_self))))
    (Pred.generate_le
      (sup_le (X.generatedBy_sum_left Y).principal_le (X.generatedBy_sum_right Y).principal_le)
      (tensorClosed_principal _))
lemma Pred.SinglyGenerated.tensorClosed (h : P.SinglyGenerated) : P.TensorClosed := by
  obtain ⟨_, _, rfl⟩ := h
  exact tensorClosed_principal _
lemma Pred.SinglyGenerated.generate_sup (h : P.SinglyGenerated) (h' : Q.SinglyGenerated) :
    (Pred.Generate (P ⊔ Q)).SinglyGenerated := by
  obtain ⟨_, X, rfl⟩ := h
  obtain ⟨_, Y, rfl⟩ := h'
  rw [← principal_sum]
  exact singlyGenerated_principal _
namespace GeneratedBy
variable {U : RSys L J n} {V : RSys L J m}
lemma transfer (h : U.GeneratedBy V)
    (h' : ∀ e S, ((V.eval e).sum U).IsSub S → ((Y.eval e).sum X).IsSub S) :
    X.GeneratedBy Y :=
  let ⟨e, he⟩ := h
  ⟨e, he.transfer (h' e)⟩
lemma of_gen (h : U.GeneratedBy V)
    (h' : ∀ i, ∃ j, X.gen i = U.gen j ∧ Y.gen i = V.gen j) :
    X.GeneratedBy Y := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, he.of_gen fun i => ?_⟩
  obtain ⟨j, hx, hy⟩ := h' i
  exact ⟨j, hx, by rw [eval_gen, eval_gen, hy]⟩
lemma of_reads (h : U.GeneratedBy V)
    {r : Gen K I → J} (hX : Reads r U X) (hY : Reads r V Y) :
    X.GeneratedBy Y :=
  h.transfer fun e _ hS => hS.of_reads ((hY.eval e).sum hX)
end GeneratedBy
end OAI361461.Groups.RSys
end
end
section
noncomputable section
namespace OAI361461.Groups
open Matrix
section
variable (K : Type*) [CommRing K] {Ω : Type*} [CommRing Ω] [Algebra K Ω]
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
def matrixAlg (p : GL n Ω) : Subalgebra K Ω :=
  Algebra.adjoin K (Set.range (fun i : n × n => p i.1 i.2) ∪
    Set.range (fun i : n × n => (p⁻¹) i.1 i.2))
variable {K} {p : GL n Ω} {A : Subalgebra K Ω}
theorem matrixAlg_le_iff :
    matrixAlg K p ≤ A ↔ (∀ i j, p i j ∈ A) ∧ (∀ i j, (p⁻¹) i j ∈ A) := by
  simp [matrixAlg, Algebra.adjoin_le_iff, Set.union_subset_iff, Set.range_subset_iff]
variable (K) (p)
theorem matrixAlg_mem (i j : n) : p i j ∈ matrixAlg K p :=
  (matrixAlg_le_iff.mp le_rfl).1 _ _
theorem matrixAlg_inv_mem (i j : n) : (p⁻¹) i j ∈ matrixAlg K p :=
  (matrixAlg_le_iff.mp le_rfl).2 _ _
@[simp]
theorem matrixAlg_inv : matrixAlg K p⁻¹ = matrixAlg K p := by
  apply eq_of_forall_ge_iff
  intro A
  rw [matrixAlg_le_iff, matrixAlg_le_iff, inv_inv, and_comm]
@[simp]
theorem matrixAlg_one : matrixAlg K (1 : GL n Ω) = ⊥ := by
  apply bot_unique
  rw [matrixAlg_le_iff, inv_one, and_self]
  intro i j
  change (1 : Matrix n n Ω) i j ∈ _
  rw [Matrix.one_apply]
  split
  · exact one_mem _
  · exact zero_mem _
variable {K p}
def overAlg (hp : matrixAlg K p ≤ A) : GL n A where
  val := of fun i j => ⟨p i j, hp (matrixAlg_mem K p i j)⟩
  inv := of fun i j => ⟨(p⁻¹) i j, hp (matrixAlg_inv_mem K p i j)⟩
  val_inv := by
    apply (show Function.Injective (A.val.toRingHom.mapMatrix (m := n)) from
      Matrix.map_injective Subtype.val_injective)
    rw [map_one, map_mul]
    exact p.mul_inv
  inv_val := by
    apply (show Function.Injective (A.val.toRingHom.mapMatrix (m := n)) from
      Matrix.map_injective Subtype.val_injective)
    rw [map_one, map_mul]
    exact p.inv_mul
@[simp]
theorem map_overAlg (hp : matrixAlg K p ≤ A) :
    GeneralLinearGroup.map A.val.toRingHom (overAlg hp) = p :=
  Units.ext rfl
theorem matrixAlg_le_iff_mem_range :
    matrixAlg K p ≤ A ↔ p ∈ (GeneralLinearGroup.map A.val.toRingHom).range := by
  refine ⟨fun h => ⟨_, map_overAlg h⟩, ?_⟩
  rintro ⟨q,rfl⟩
  rw [matrixAlg_le_iff, ← map_inv]
  exact ⟨fun i j => (q i j).2, fun i j => ((q⁻¹) i j).2⟩
theorem matrixAlg_mul_le {q : GL n Ω} (hp : matrixAlg K p ≤ A) (hq : matrixAlg K q ≤ A) :
    matrixAlg K (p * q) ≤ A := by
  rw [matrixAlg_le_iff_mem_range] at hp hq ⊢
  exact mul_mem hp hq
variable (K) (p)
@[simp]
theorem matrixAlg_glSum (q : GL m Ω) :
    matrixAlg K (glSum (p, q)) = matrixAlg K p ⊔ matrixAlg K q := by
  apply eq_of_forall_ge_iff
  intro A
  rw [sup_le_iff]
  constructor
  · simp only [matrixAlg_le_iff]
    rintro ⟨h,k⟩
    exact ⟨⟨fun i j => h (.inl i) (.inl j), fun i j => k (.inl i) (.inl j)⟩,
      ⟨fun i j => h (.inr i) (.inr j), fun i j => k (.inr i) (.inr j)⟩⟩
  · simp only [matrixAlg_le_iff_mem_range]
    rintro ⟨⟨x,rfl⟩, ⟨y,rfl⟩⟩
    exact ⟨_, map_glSum _ x y⟩
@[simp]
theorem matrixAlg_glDual : matrixAlg K (glDual p) = matrixAlg K p := by
  apply eq_of_forall_ge_iff
  intro A
  rw [matrixAlg_le_iff, matrixAlg_le_iff]
  exact ⟨fun h => ⟨fun i j => h.2 j i, fun i j => h.1 j i⟩,
    fun h => ⟨fun i j => h.2 j i, fun i j => h.1 j i⟩⟩
variable {K p}
theorem matrixAlg_glTens_le {q : GL m Ω}
    (hp : matrixAlg K p ≤ A) (hq : matrixAlg K q ≤ A) :
    matrixAlg K (glTens (p, q)) ≤ A := by
  rw [matrixAlg_le_iff_mem_range] at hp hq ⊢
  obtain ⟨x,rfl⟩ := hp
  obtain ⟨y,rfl⟩ := hq
  exact ⟨_, map_glTens _ x y⟩
end
section
variable {K : Type*} [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω]
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
theorem matrixAlg_le_toSubalgebra {p : GL n Ω} {F : IntermediateField K Ω} :
    matrixAlg K p ≤ F.toSubalgebra ↔ matrixField K p ≤ F := by
  rw [matrixAlg_le_iff_mem_range, matrixField_le_iff_mem_range]
  rfl
theorem matrixField_le_of_matrixAlg_le {p : GL n Ω} {q : GL m Ω}
    (h : matrixAlg K p ≤ matrixAlg K q) : matrixField K p ≤ matrixField K q :=
  matrixAlg_le_toSubalgebra.mp (h.trans (matrixAlg_le_toSubalgebra.mpr le_rfl))
variable (K)
theorem adjoin_matrixAlg (p : GL n Ω) :
    IntermediateField.adjoin K (matrixAlg K p : Set Ω) = matrixField K p := by
  apply eq_of_forall_ge_iff
  intro F
  rw [IntermediateField.adjoin_le_iff, ← matrixAlg_le_toSubalgebra]
  rfl
@[simp]
theorem matrixField_glSum (p : GL n Ω) (q : GL m Ω) :
    matrixField K (glSum (p, q)) = matrixField K p ⊔ matrixField K q := by
  apply eq_of_forall_ge_iff
  intro F
  rw [← matrixAlg_le_toSubalgebra, matrixAlg_glSum, sup_le_iff, sup_le_iff,
    matrixAlg_le_toSubalgebra, matrixAlg_le_toSubalgebra]
@[simp]
theorem matrixField_glDual (p : GL n Ω) :
    matrixField K (glDual p) = matrixField K p := by
  rw [← adjoin_matrixAlg, matrixAlg_glDual, adjoin_matrixAlg]
end
namespace RSys
variable {K : IntermediateField ℚ ℂ} {I : Type*}
section morphism
variable {l m n : Type} {A : Subalgebra K ℂ}
private theorem entries_mul [Fintype m] {f : Matrix l m ℂ} {g : Matrix m n ℂ}
    (hf : ∀ i j, f i j ∈ A) (hg : ∀ i j, g i j ∈ A) :
    ∀ i j, (f * g) i j ∈ A := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum_mem fun _ _ => mul_mem (hf _ _) (hg _ _)
private theorem entries_mem {f : Matrix m n ℂ}
    (h : IsRationalPoint K f) (i j) : f i j ∈ A := by
  obtain ⟨z,hz⟩ := isRationalPoint_iff.mp (isRationalPoint_matrix_iff.mp h i j)
  rw [← hz]
  exact A.algebraMap_mem _
variable [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable {X : RSys K I n} {Y : RSys K I m} {f : Matrix m n ℂ}
private theorem cmp_fwd (X : RSys K I n) (Y : RSys K I m) (f : Matrix m n ℂ) :
    X.dR Y f * X.P.val = Y.P.val * f := by
  rw [dR, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
private theorem cmp_bwd (X : RSys K I n) (Y : RSys K I m) (f : Matrix m n ℂ) :
    f * (X.P⁻¹).val = (Y.P⁻¹).val * X.dR Y f := by
  rw [dR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
private theorem cmp_vec (X : RSys K I n) (Y : RSys K I m) (f : Matrix m n ℂ) :
    (X.dR Y f).mulVec = glLinear Y.P ∘ f.mulVec ∘ glLinear X.P⁻¹ := by
  funext v
  simp only [Function.comp_apply, glLinear_apply, mulVec_mulVec, dR, Matrix.mul_assoc]
theorem IsHom.matrixAlg_le_of_injective (h : X.IsHom Y f)
    (hi : Function.Injective f.mulVec) : matrixAlg K X.P ≤ matrixAlg K Y.P := by
  have hg : Function.Injective (X.dR Y f).mulVec := by
    rw [cmp_vec]
    exact (glLinear _).injective.comp (hi.comp (glLinear _).injective)
  have hf := h.rat.of_rat K
  rw [matrixAlg_le_iff]
  constructor
  · obtain ⟨u,hu,eu⟩ := h.rat_dR.exists_leftInverse hg
    change ∀ i j, X.P.val i j ∈ _
    rw [← Matrix.one_mul X.P.val, ← eu, Matrix.mul_assoc, cmp_fwd]
    exact entries_mul (entries_mem hu) (entries_mul (matrixAlg_mem _ _) (entries_mem hf))
  · obtain ⟨u,hu,eu⟩ := hf.exists_leftInverse hi
    change ∀ i j, (X.P⁻¹).val i j ∈ _
    rw [← Matrix.one_mul (X.P⁻¹).val, ← eu, Matrix.mul_assoc, cmp_bwd X Y]
    exact entries_mul (entries_mem hu) (entries_mul (matrixAlg_inv_mem _ _) (entries_mem h.rat_dR))
theorem IsHom.matrixAlg_le_of_surjective (h : X.IsHom Y f)
    (hi : Function.Surjective f.mulVec) : matrixAlg K Y.P ≤ matrixAlg K X.P := by
  have hg : Function.Surjective (X.dR Y f).mulVec := by
    rw [cmp_vec]
    exact (glLinear _).surjective.comp (hi.comp (glLinear _).surjective)
  have hf := h.rat.of_rat K
  rw [matrixAlg_le_iff]
  constructor
  · obtain ⟨u,hu,eu⟩ := hf.exists_rightInverse hi
    change ∀ i j, Y.P.val i j ∈ _
    rw [← Matrix.mul_one Y.P.val, ← eu, ← Matrix.mul_assoc, ← cmp_fwd X]
    exact entries_mul (entries_mul (entries_mem h.rat_dR) (matrixAlg_mem _ _)) (entries_mem hu)
  · obtain ⟨u,hu,eu⟩ := h.rat_dR.exists_rightInverse hg
    change ∀ i j, (Y.P⁻¹).val i j ∈ _
    rw [← Matrix.mul_one (Y.P⁻¹).val, ← eu, ← Matrix.mul_assoc, ← cmp_bwd]
    exact entries_mul (entries_mul (entries_mem hf) (matrixAlg_inv_mem _ _)) (entries_mem hu)
theorem IsHom.matrixAlg_eq (h : X.IsHom Y f) (hi : Function.Bijective f.mulVec) :
    matrixAlg K X.P = matrixAlg K Y.P :=
  le_antisymm (h.matrixAlg_le_of_injective hi.1) (h.matrixAlg_le_of_surjective hi.2)
theorem Subquotient.matrixAlg_le (h : X.Subquotient Y) :
    matrixAlg K X.P ≤ matrixAlg K Y.P := by
  obtain ⟨_,_,_,_, hi, hinj, hp, hsurj⟩ := h
  exact (hp.matrixAlg_le_of_surjective hsurj).trans (hi.matrixAlg_le_of_injective hinj)
theorem Subquotient.matrixField_le (h : X.Subquotient Y) :
    matrixField K X.P ≤ matrixField K Y.P :=
  matrixField_le_of_matrixAlg_le h.matrixAlg_le
theorem tensorClosed_matrixAlg_le (A : Subalgebra K ℂ) :
    Pred.TensorClosed (K := K) (I := I) (fun _ _ _ X => matrixAlg K X.P ≤ A) where
  unit := by change matrixAlg K 1 ≤ A; simp
  sum := by
    rintro a b _ _ _ _ X Y hx hy
    change matrixAlg K (glSum _) ≤ A
    rw [matrixAlg_glSum]
    exact sup_le hx hy
  tens := fun _ _ _ _ _ _ _ _ hx hy => matrixAlg_glTens_le hx hy
  dual := by
    intro a _ _ X hx
    change matrixAlg K (glDual _) ≤ A
    rwa [matrixAlg_glDual]
  subquotient := fun _ _ _ _ _ _ _ _ hx h => h.matrixAlg_le.trans hx
theorem GeneratedBy.matrixAlg_le (h : X.GeneratedBy Y) :
    matrixAlg K X.P ≤ matrixAlg K Y.P :=
  (tensorClosed_matrixAlg_le _).generatedBy le_rfl h
theorem GeneratedBy.matrixField_le (h : X.GeneratedBy Y) :
    matrixField K X.P ≤ matrixField K Y.P :=
  matrixField_le_of_matrixAlg_le h.matrixAlg_le
end morphism
theorem tensorClosed_matrixField_le (F : IntermediateField K ℂ) :
    Pred.TensorClosed (K := K) (I := I) (fun _ _ _ X => matrixField K X.P ≤ F) := by
  simp_rw [← matrixAlg_le_toSubalgebra]
  exact tensorClosed_matrixAlg_le _
namespace Pred
def periodRing (p : Pred K I) : Subalgebra K ℂ :=
  ⨆ (n : FI) (X : RSys K I n) (_ : p X), matrixAlg K X.P
theorem periodRing_le_iff {p : Pred K I} {A : Subalgebra K ℂ} :
    periodRing p ≤ A ↔ ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] ⦃X : RSys K I n⦄,
      p X → matrixAlg K X.P ≤ A := by
  simp only [periodRing, iSup_le_iff]
  exact ⟨fun h n _ _ X => h (.of n) X, fun h _ _ hx => h hx⟩
variable {p q : Pred K I} {n : Type} [DecidableEq n] [Fintype n] {X : RSys K I n}
theorem matrixAlg_le_periodRing (h : p X) :
    matrixAlg K X.P ≤ periodRing p :=
  periodRing_le_iff.mp le_rfl h
theorem mem_periodRing (h : p X) (i j) : X.P i j ∈ periodRing p :=
  matrixAlg_le_periodRing h (matrixAlg_mem K X.P i j)
theorem inv_mem_periodRing (h : p X) (i j) : (X.P⁻¹) i j ∈ periodRing p :=
  matrixAlg_le_periodRing h (matrixAlg_inv_mem K X.P i j)
theorem periodRing_mono (h : p ≤ q) : periodRing p ≤ periodRing q :=
  periodRing_le_iff.mpr fun _ _ _ _ hx => matrixAlg_le_periodRing (h _ _ _ _ hx)
@[simp]
theorem periodRing_generate (p : Pred K I) :
    periodRing (Generate p) = periodRing p := by
  refine le_antisymm ?_ (periodRing_mono (le_generate p))
  rw [periodRing_le_iff]
  have h := generate_le (p := p) (fun _ _ _ _ hx => matrixAlg_le_periodRing hx)
    (tensorClosed_matrixAlg_le (periodRing p))
  exact h
theorem periodRing_eq_adjoin
    (h : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃X : RSys K I a⦄, p X → p X.dual) :
    periodRing p = Algebra.adjoin K {z | ∃ (n : FI) (X : RSys K I n), p X ∧ ∃ i j, X.P i j = z} := by
  apply le_antisymm
  · rw [periodRing_le_iff]
    intro n _ _ X hx
    rw [matrixAlg_le_iff]
    exact ⟨fun i j => Algebra.subset_adjoin ⟨.of n, X, hx, i, j, rfl⟩,
      fun i j => Algebra.subset_adjoin ⟨.of n, X.dual, h hx, j, i, rfl⟩⟩
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨_,_,hx,i,j,rfl⟩
    exact mem_periodRing hx i j
def periodField (p : Pred K I) : IntermediateField K ℂ :=
  IntermediateField.adjoin K (periodRing p : Set ℂ)
theorem periodRing_le_periodField (p : Pred K I) :
    periodRing p ≤ (periodField p).toSubalgebra :=
  IntermediateField.subset_adjoin K _
theorem periodField_le_iff {F : IntermediateField K ℂ} :
    periodField p ≤ F ↔ ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] ⦃X : RSys K I n⦄,
      p X → matrixField K X.P ≤ F := by
  rw [periodField, IntermediateField.adjoin_le_iff]
  change periodRing p ≤ F.toSubalgebra ↔ _
  simp only [periodRing_le_iff, matrixAlg_le_toSubalgebra]
theorem matrixField_le_periodField (h : p X) :
    matrixField K X.P ≤ periodField p :=
  periodField_le_iff.mp le_rfl h
theorem mem_periodField (h : p X) (i j) : X.P i j ∈ periodField p :=
  periodRing_le_periodField p (mem_periodRing h i j)
theorem periodField_mono (h : p ≤ q) : periodField p ≤ periodField q :=
  IntermediateField.adjoin.mono _ _ _ (periodRing_mono h)
@[simp]
theorem periodField_generate (p : Pred K I) :
    periodField (Generate p) = periodField p := by
  rw [periodField, periodRing_generate, periodField]
theorem TensorClosed.capture_periodField
    (hp : TensorClosed p) {ι : Type*} [Finite ι] (x : ι → ℂ)
    (hx : ∀ i, x i ∈ periodField p) :
    ∃ (n : FI) (X : RSys K I n), p X ∧ ∀ i, x i ∈ matrixField K X.P := by
  classical
  let J := Σ n : FI, {X : RSys K I n // p X}
  let f (j : J) := matrixField K j.2.1.P
  have : Nonempty J := ⟨⟨.of Unit, _, hp.unit⟩⟩
  have d : Directed (· ≤ ·) f := by
    rintro ⟨a,X,hX⟩ ⟨b,Y,hY⟩
    refine ⟨⟨.of (a ⊕ b), _, hp.sum hX hY⟩, ?_⟩
    simp [f]
  have h : periodField p ≤ iSup f :=
    periodField_le_iff.mpr fun n _ _ X hX => le_iSup f ⟨.of n,X,hX⟩
  have mem (i : ι) : x i ∈ (↑(iSup f) : Set ℂ) := h (hx i)
  simp only [IntermediateField.coe_iSup_of_directed d, Set.mem_iUnion] at mem
  choose g hg using mem
  obtain ⟨j,hj⟩ := d.finset_le (Set.finite_range g).toFinset
  exact ⟨j.1,j.2.1,j.2.2,fun i => hj (g i) (by simp) (hg i)⟩
theorem TensorClosed.capture_periodRing
    (hp : TensorClosed p) {ι : Type*} [Finite ι] (x : ι → ℂ)
    (hx : ∀ i, x i ∈ periodRing p) :
    ∃ (n : FI) (X : RSys K I n), p X ∧ ∀ i, x i ∈ matrixAlg K X.P := by
  classical
  let J := Σ n : FI, {X : RSys K I n // p X}
  let f (j : J) := matrixAlg K j.2.1.P
  have : Nonempty J := ⟨⟨.of Unit, _, hp.unit⟩⟩
  have d : Directed (· ≤ ·) f := by
    rintro ⟨a,X,hX⟩ ⟨b,Y,hY⟩
    refine ⟨⟨.of (a ⊕ b), _, hp.sum hX hY⟩, ?_⟩
    simp [f]
  have h : periodRing p ≤ iSup f :=
    periodRing_le_iff.mpr fun n _ _ X hX => le_iSup f ⟨.of n,X,hX⟩
  have mem (i : ι) : x i ∈ (↑(iSup f) : Set ℂ) := h (hx i)
  simp only [Subalgebra.coe_iSup_of_directed d, Set.mem_iUnion] at mem
  choose g hg using mem
  obtain ⟨j,hj⟩ := d.finset_le (Set.finite_range g).toFinset
  exact ⟨j.1,j.2.1,j.2.2,fun i => hj (g i) (by simp) (hg i)⟩
end Pred
end RSys
end OAI361461.Groups
end
end
section
section
noncomputable section
namespace OAI361461.Curves
open Matrix Groups Drive
variable {K L : IntermediateField ℚ ℂ} {S T : Set Nat.Primes}
  {ι : Type} [DecidableEq ι] [Fintype ι] {A : Type} [CommRing A] [Algebra K A] {α : Type}
namespace PathFrame
theorem connected (F : PathFrame K A α) : ConnectedSpace (Sol (algebraMap K ℂ) A) :=
  F.b.connectedOfPt F.xc
theorem exists_frame [SmoothCurve K A] [ConnectedSpace (Sol (algebraMap K ℂ) A)]
    [FreeCurve] [Perfect] (x y : Sol (RingHom.id K) A) :
    ∃ α : Type, Finite α ∧ ∃ F : PathFrame K A α, F.x = x ∧ F.y = y := by
  obtain ⟨α, _, ⟨b⟩⟩ := FreeCurve.exists_basis A (algebraMap K ℂ)
  obtain ⟨ω, hω⟩ := b.exists_isFormBasis
  exact ⟨α, inferInstance, ⟨x, y, b, ω, hω⟩, rfl, rfl⟩
open scoped TensorProduct
open KaehlerDifferential
def baseChange (F : PathFrame K A α) (h : K ≤ L) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    PathFrame L (L ⊗[K] A) α :=
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  { x := Sol.extendTensor (σ := .id L) (F.x.extend (algebraMap K L))
    y := Sol.extendTensor (σ := .id L) (F.y.extend (algebraMap K L))
    b := F.b.comapHomeo (Sol.tensorHomeomorph (σ := algebraMap L ℂ) (R := K) (A := A))
    ω := _
    basis := F.basis.tensor L }
private theorem point_eq (h : K ≤ L) (x : Sol (RingHom.id K) A) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    let y : Sol (RingHom.id L) (L ⊗[K] A) :=
      Sol.extendTensor (σ := .id L) (x.extend (algebraMap K L))
    Sol.tensorHomeomorph (y.extend (algebraMap L ℂ)) =
      x.extend ((algebraMap L ℂ).comp (algebraMap K L)) := by
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  dsimp only
  apply Sol.ext; intro a
  change algebraMap L ℂ (Sol.extendTensor (R := K) (A := A) (σ := .id L)
    (x.extend (algebraMap K L)) (1 ⊗ₜ[K] a)) = _
  rw [Sol.extendTensor_tmul, map_one, one_mul]
  rfl
variable [Finite α] [DecidableEq α] (F : PathFrame K A α)
variable [NumberField K] [SmoothCurve K A]
theorem continuous_gal [ProGalois] (j : ℕ) : Continuous (F.vertex j).gal :=
  F.b.continuous_gal ..
open Series
private theorem vertex_eq [Perfect] [CurveTopo] [ProGalois]
    [NumberField L] [Algebra K L] {B : Type} [CommRing B]
    [Algebra K B] [Algebra L B] [IsScalarTower K L B] [SmoothCurve L B]
    (h : K ≤ L) (G : PathFrame L B α)
    (f : A →ₐ[K] B) (e : Sol (algebraMap L ℂ) B ≃ₜ Sol (algebraMap K ℂ) A)
    (he : ∀ x a, e x a = x (f a))
    (hb : G.b = F.b.comapHomeo e) (hw : G.ω = fun i => omegaMapTo L f (F.ω i))
    (hx : e G.xc = F.xc) (hy : e G.yc = F.yc)
    (j : ℕ) :
    G.vertex j = (F.vertex j).baseChange h := by
  apply Vertex.ext
  · rw [vertex_P, hb, hw, F.b.compGL_comapHomeo F.basis f e he, hx, hy]
    rfl
  · apply MonoidHom.ext; intro τ
    let τ' := Subgroup.inclusion (GK_antitone h) τ
    have hp : G.b.push ZHat j F.b e G.xc G.yc = LinearMap.id := by
      rw [hb, F.b.comapHomeo_push]
    have := G.b.gal_natural j G.x G.y F.b F.x F.y f.toRingHom
      (f := (e : C(_, _))) he hx hy τ τ' rfl
    rw [hp, toMatrix_id, one_mul, mul_one] at this
    exact Units.ext this.symm
theorem vertex_baseChange [Perfect] [CurveTopo] [ProGalois]
    [NumberField L] (h : K ≤ L) (j : ℕ) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    (F.baseChange h).vertex j = (F.vertex j).baseChange h := by
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  let G : PathFrame L (L ⊗[K] A) α := F.baseChange h
  let e : Sol (algebraMap L ℂ) (L ⊗[K] A) ≃ₜ Sol (algebraMap K ℂ) A :=
    Sol.tensorHomeomorph
  let f : A →ₐ[K] (L ⊗[K] A) := Algebra.TensorProduct.includeRight
  refine F.vertex_eq h G f e (fun _ _ => rfl) rfl ?_
    (point_eq h F.x) (point_eq h F.y) j
  dsimp only [G, baseChange, f]
variable {B β : Type} [Finite β] [DecidableEq β] [CommRing B] [Algebra K B]
  [SmoothCurve K B] (G : PathFrame K B β)
theorem isHom_push [CurveTopo] [Perfect] [ProGalois]
    (f : B →ₐ[K] A)
    (g : C(Sol (algebraMap K ℂ) A, Sol (algebraMap K ℂ) B))
    (hg : ∀ x b, g x b = x (f b))
    (hx : g F.xc = G.xc) (hy : g F.yc = G.yc)
    (j : ℕ) (S : Set Nat.Primes) :
    (F.sys j S).IsHom (G.sys j S) (toMatrix (F.b.push ℂ j G.b g F.xc F.yc)) := by
  have P {R : Type} [CommRing R] (φ : R →+* ℂ) :
      (toMatrix (F.b.push R j G.b g F.xc F.yc)).map φ =
        toMatrix (F.b.push ℂ j G.b g F.xc F.yc) := by
    rw [toMatrix_map_iff]
    exact F.b.map_push G.b g φ _ _
  constructor
  · exact isRationalPoint_matrix_iff_range.mpr ⟨_, P (algebraMap ℚ ℂ)⟩
  · obtain ⟨D, hD⟩ := F.b.compGL_push (x := F.xc) (y := F.yc) G.b F.basis G.basis j f g hg
      (fun a => ⟨F.x a, rfl⟩) (fun a => ⟨F.y a, rfl⟩)
    rw [hx, hy] at hD
    rw [RSys.dR, sys, sys, Vertex.sys_P, Vertex.sys_P,
      vertex_P, vertex_P, ← hD, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    exact (isRationalPoint_matrix_iff_range.mpr ⟨D, rfl⟩).weaken (nf_le_qbar K)
  · intro i
    let p : Nat.Primes := i.1
    letI : Fact (Nat.Prime p.val) := ⟨p.prop⟩
    let σ := (Arith.Local.stdEmbInt p.val).comp (ZHat.proj p)
    have := congrArg (fun M => M.map σ) (F.b.gal_natural j F.x F.y G.b G.x G.y f.toRingHom
      (f := g) hg hx hy i.2 i.2 rfl)
    rw [Matrix.map_mul, Matrix.map_mul, P] at this
    exact this.symm
end PathFrame
variable {X : RSys qbar (↥S × ↥(GK K)) ι}
variable [NumberField K] [CurveTopo] [Perfect]
theorem PathGenerated.matrixField_le [IteratedComparison] (h : PathGenerated X) :
    matrixField qbar X.P ≤ periodField :=
  RSys.Pred.generate_le (by
    rintro _ _ _ _ ⟨F, j⟩
    rw [matrixField_le_iff]
    exact F.b.compGL_period F.basis j (F.x.algebraic_extend _) (F.y.algebraic_extend _))
    (RSys.tensorClosed_matrixField_le periodField) _ _ _ X h
variable [ProGalois]
theorem PathGenerated.restrict [NumberField L] (p : PathGenerated X)
    (h : K ≤ L) (t : T ⊆ S) :
    PathGenerated (sysRestrict h t X) := by
  refine RSys.Pred.Generate.restrict p le_rfl _ ?_
  rintro _ _ _ _ ⟨F, j⟩
  rw [PathFrame.sys, ← Vertex.baseChange_sys, ← PathFrame.vertex_baseChange]
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  exact (F.baseChange h).pathGenerated _ _
theorem PathGenerated.base [NumberField L] (p : PathGenerated X) (h : K ≤ L) :
    PathGenerated (sysBase h X) :=
  p.restrict _ _
section
variable [Shrinking] [FreeCurve]
theorem PathFrame.subquotient_cover [SmoothCurve K A] [Finite α] [DecidableEq α]
    (F : PathFrame K A α) :
    ∃ (D : Line K) (B : Cover D) (β : Type) (_ : Finite β) (_ : DecidableEq β)
      (G : PathFrame K B β), ∀ j S, (F.sys j S).Subquotient (G.sys j S) := by
  classical
  obtain ⟨P, hP⟩ := Shrinking.rational {F.x, F.y}
  have hx : IsUnit (F.x P.s) := (P.ne_zero_of_z (hP _ (by simp))).isUnit
  have hy : IsUnit (F.y P.s) := (P.ne_zero_of_z (hP _ (by simp))).isUnit
  have := (P.connected_iff _).mpr F.connected
  obtain ⟨β, _, G, hGx, hGy⟩ := exists_frame
    (F.x.liftAway P.B P.s hx) (F.y.liftAway P.B P.s hy)
  refine ⟨P.L, P.B, β, inferInstance, inferInstance, G, fun j S => ?_⟩
  refine .of_epi (G.isHom_push F (IsScalarTower.toAlgHom K A P.B)
    (Sol.restrictC A) (fun _ _ => rfl) ?_ ?_ j S) ?_
  · change ((G.x.restrict A).extend (algebraMap K ℂ)) = _
    rw [hGx, Sol.restrict_liftAway]
  · change ((G.y.restrict A).extend (algebraMap K ℂ)) = _
    rw [hGy, Sol.restrict_liftAway]
  · rintro v
    obtain ⟨w, rfl⟩ := Series.coeffEquiv.surjective v
    obtain ⟨u, rfl⟩ := G.b.push_surjective F.b _ G.xc G.yc (P.surjective_path _ _ _) w
    exact ⟨u.coeff, Series.toMatrix_mulVec ..⟩
theorem pathGenerated_le (p : RSys.Pred qbar (↥S × ↥(GK K))) (hp : p.TensorClosed)
    (hcov : ∀ (D : Line K) (B : Cover D) (β : Type) [Finite β] [DecidableEq β]
      (G : PathFrame K B β) j, p (G.sys j S)) :
    PathGenerated ≤ p := by
  apply RSys.Pred.generate_le _ hp
  rintro _ _ _ _ ⟨F, j⟩
  obtain ⟨D, B, β, _, _, G, h⟩ := F.subquotient_cover
  exact hp.subquotient (hcov ..) (h j S)
theorem PathGenerated.exists_vertex (h : PathGenerated X)
    (W : ∀ {n : Type} [DecidableEq n] [Fintype n], Vertex K n → Prop)
    (h0 : ∃ (n : FI) (V : Vertex K n), W V)
    (hs : ∀ {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {V : Vertex K n} {U : Vertex K m}, W V → W U → W (V.sum U))
    (hcov : ∀ (D : Line K) (B : Cover D) (β : Type) [Finite β] [DecidableEq β]
      (G : PathFrame K B β) j, W (G.vertex j)) :
    ∃ (n : FI) (V : Vertex K n), W V ∧ X.GeneratedBy (V.sys S) := by
  let I := Σ n : FI, {V : Vertex K n // W V}
  let u (i : I) := (i.2.val.sys S).Principal
  have : Nonempty I := by obtain ⟨n, V, hV⟩ := h0; exact ⟨⟨n, V, hV⟩⟩
  have cl : (⨆ i, u i).TensorClosed := by
    apply RSys.Pred.tensorClosed_iSup_of_directed (fun _ => RSys.tensorClosed_principal _)
    rintro ⟨n, V, hV⟩ ⟨m, U, hU⟩
    use ⟨⟨_⟩, V.sum U, hs hV hU⟩
    change (V.sys S).Principal ≤ ((V.sum U).sys S).Principal ∧
      (U.sys S).Principal ≤ ((V.sum U).sys S).Principal
    rw [Vertex.sum_sys]
    obtain ⟨a, b⟩ := (RSys.sum_generatedBy_iff (V.sys S) (U.sys S) _).mp (.refl _)
    exact ⟨a.principal_le, b.principal_le⟩
  have cov : PathGenerated ≤ ⨆ i, u i := by
    refine pathGenerated_le _ cl ?_
    intro D B β _ _ G j
    rw [RSys.Pred.iSup_iff]
    exact ⟨⟨⟨_⟩, G.vertex j, hcov ..⟩, RSys.GeneratedBy.refl _⟩
  obtain ⟨⟨n, V, hV⟩, e⟩ := (RSys.Pred.iSup_iff _ _).mp (cov _ _ _ X h)
  exact ⟨n, V, hV, e⟩
theorem PathGenerated.exists_ready (h : PathGenerated X)
    (Q : Prop) [CoverReady Q] [Closure] (hK : Dense (K : Set ℂ)) :
    ∃ (n : FI) (V : Vertex K n),
      Continuous V.gal ∧ V.Ready Q ∧ X.GeneratedBy (V.sys S) := by
  simp only [← and_assoc]
  refine h.exists_vertex (fun V => Continuous V.gal ∧ V.Ready Q) ?_ ?_ ?_
  · exact ⟨⟨Empty⟩, Vertex.unit K _, continuous_const, Closure.empty _⟩
  · rintro n m _ _ _ _ _ _ ⟨hV, h⟩ ⟨hU, g⟩
    exact ⟨Vertex.continuous_gal_sum hV hU, h.sum g⟩
  · intro D B β _ _ G j
    exact ⟨G.continuous_gal _, CoverReady.ready hK B G _⟩
end
theorem tensorClosed_potentialPathGenerated :
    RSys.Pred.TensorClosed (PotentialPathGenerated (K := K) (S := S)) where
  unit := PathGenerated.potential .unit
  sum := by
    rintro _ _ _ _ _ _ X Y ⟨L, _, h, p⟩ ⟨L', _, g, q⟩
    exact ⟨L ⊔ L', inferInstance, h.trans le_sup_left,
      (p.base le_sup_left).sum (q.base le_sup_right)⟩
  tens := by
    rintro _ _ _ _ _ _ X Y ⟨L, _, h, p⟩ ⟨L', _, g, q⟩
    exact ⟨L ⊔ L', inferInstance, h.trans le_sup_left,
      (p.base le_sup_left).tens (q.base le_sup_right)⟩
  dual := by
    rintro _ _ _ _ ⟨L, _, h, p⟩
    exact ⟨L, inferInstance, h, p.dual⟩
  subquotient := by
    rintro _ _ _ _ _ _ X Y ⟨L, _, h, p⟩ g
    exact ⟨L, inferInstance, h, p.subquotient (g.restrict le_rfl _)⟩
omit [NumberField K] in
theorem PotentialPathGenerated.restrict [NumberField L] (p : PotentialPathGenerated X)
    (h : K ≤ L) (t : T ⊆ S) :
    PotentialPathGenerated (sysRestrict h t X) := by
  obtain ⟨M, _, g, p⟩ := p
  exact ⟨L ⊔ M, inferInstance, le_sup_left, PathGenerated.restrict p le_sup_right t⟩
theorem PotentialPathGenerated.of_span (h : ∀ W : Submodule ℂ (ι → ℂ), W ≠ ⊤ →
    ∃ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (h : K ≤ M) (n : FI)
      (Y : RSys qbar (↥S × ↥(GK M)) n) (f : Matrix ι n ℂ),
        PathGenerated Y ∧ Y.IsHom (sysBase h X) f ∧ ¬ f.mulVecLin.range ≤ W) :
    PotentialPathGenerated X := by
  suffices hh : ∀ W : Submodule ℂ (ι → ℂ),
      ∀ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (h : K ≤ M) (n : FI)
        (Y : RSys qbar (↥S × ↥(GK M)) n) (f : Matrix ι n ℂ),
        PathGenerated Y → Y.IsHom (sysBase h X) f → f.mulVecLin.range = W →
        PotentialPathGenerated X from
    hh _ K inferInstance le_rfl ⟨_⟩ _ 0 .unit (RSys.isHom_zero ..) rfl
  intro W
  induction W using (show WellFounded (fun a b : Submodule ℂ (ι → ℂ) => b < a) from wellFounded_gt).induction with
  | h W ih =>
    rintro M _ p n Y f hY hf rfl
    by_cases e : f.mulVecLin.range = ⊤
    · exact ⟨M, inferInstance, p, hY.subquotient (.of_epi hf (LinearMap.range_eq_top.mp e))⟩
    obtain ⟨N, _, q, m, Z, g, hZ, hg, hg'⟩ := h _ e
    let a : M ≤ M ⊔ N := le_sup_left
    let b : N ≤ M ⊔ N := le_sup_right
    have hf' : (sysBase a Y).IsHom (sysBase (p.trans a) X) f :=
      hf.restrict le_rfl _
    have hg'' : (sysBase b Z).IsHom (sysBase (p.trans a) X) g :=
      hg.restrict le_rfl _
    refine ih _ ?_ (M ⊔ N) inferInstance (p.trans a) ⟨n ⊕ m⟩
      ((sysBase a Y).sum (sysBase b Z)) (fromCols f g)
      ((hY.base a).sum (hZ.base b)) (hf'.fromCols hg'') rfl
    change f.mulVecLin.range < (fromCols f g).mulVecLin.range
    rw [lt_iff_le_not_ge]
    constructor
    · rintro _ ⟨x, rfl⟩
      exact ⟨Sum.elim x 0, by simp⟩
    · intro e
      refine hg' (le_trans ?_ e)
      rintro _ ⟨x, rfl⟩
      exact ⟨Sum.elim 0 x, by simp⟩
end OAI361461.Curves
end
end
end
section
namespace OAI361461
open Groups Matrix Curves Drive Arith Filter
variable {K : IntermediateField ℚ ℂ} {S : Set Nat.Primes}
variable {ι : Type} [DecidableEq ι] [Fintype ι]
lemma Curves.PathGenerated.T_mul {X : RSys qbar (↥S × ↥(GK K)) ι}
    (h : PathGenerated X) (p : S) (g g' : GK K) :
    X.T (p, g*g') = X.T (p,g) * X.T (p,g') := by
  induction h with
  | of h =>
    cases h with
    | sys F j => exact map_mul ((F.vertex j).galC p) g g'
  | unit => exact (one_mul _).symm
  | sum _ _ ih ij =>
    rw [RSys.sum_T, ih, ij]
    exact map_mul glSum (_,_) (_,_)
  | tens _ _ ih ij =>
    rw [RSys.tens_T, ih, ij]
    exact map_mul glTens (_,_) (_,_)
  | dual _ ih =>
    rw [RSys.dual_T, ih]
    exact map_mul glDual _ _
  | subquotient _ e ih => exact e.T_mul ih
namespace Exponential
open Lens Displacement
open IntermediateField in
private lemma extend (K : IntermediateField ℚ ℂ) [NumberField K] (β : qbar) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ K ≤ L ∧ (β : ℂ) ∈ L := by
  have : FiniteDimensional ℚ ℚ⟮(β:ℂ)⟯ := adjoin.finiteDimensional β.property
  have : NumberField ℚ⟮(β:ℂ)⟯ := NumberField.of_module_finite ℚ _
  exact ⟨K ⊔ ℚ⟮(β:ℂ)⟯, inferInstance, le_sup_left,
    (show ℚ⟮(β:ℂ)⟯ ≤ _ from le_sup_right) (mem_adjoin_simple_self ℚ _)⟩
private lemma dense_extension (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ K ≤ L ∧ Dense (L : Set ℂ) := by
  obtain ⟨L,hL,h,hi⟩ := extend K ⟨Complex.I, Complex.isIntegral_rat_I⟩
  refine ⟨L,hL,h,fun z => ?_⟩
  let C := L.toSubfield.topologicalClosure
  have hr (x : ℝ) : (x:ℂ) ∈ C := by
    refine Rat.denseRange_cast.induction_on x ?_ ?_
    · exact L.toSubfield.isClosed_topologicalClosure.preimage Complex.continuous_ofReal
    · intro q
      rw [Complex.ofReal_ratCast]
      exact L.toSubfield.le_topologicalClosure (L.algebraMap_mem q)
  change z ∈ C
  rw [← Complex.re_add_im z]
  exact C.add_mem (hr _) (C.mul_mem (hr _) (L.toSubfield.le_topologicalClosure hi))
private lemma coordination : Witness.LightCoordination := by
  intro σ β T hf ht
  obtain ⟨K,hK,h⟩ := Scale.finite_over hf ht
  obtain ⟨L,hL,ge,hb⟩ := extend K β
  refine ⟨L,σ.Sover L,hL,hb, ?_, fun t hm => σ.Sover_mono ge (h t hm),
    fun _ he => Scale.mem_Sover.mp he⟩
  exact not_countable (α := σ.Sover L)
theorem PathCharacterObstruction.assemblyStep
    [CurveTopo] [Perfect] [ProGalois] [Shrinking] [FreeCurve]
    [Closure] [CoverReadyQual]
    (ct : CancelToChar) (np : Probe.NoPacket) :
    PathCharacterObstruction := by
  intro K _ S ι _ _ X hx hs G hm hz hc hd
  refine ct _ _ hz hc hd ?_
  obtain ⟨L,hL,e,hl⟩ := dense_extension K
  have he : Extracted L S False (sysBase e X) := by
    refine pathGenerated_le _ (extracted_tensorClosed ..) ?_ _ _ _ _ (hx.base e)
    intro D B β _ _ F j
    exact extracted_sys (CoverReady.ready hl B F j) (F.continuous_gal j) _
  change Cancels G (sysBase e X).P
  refine cancels_of_extracted np coordination he ⟨K, inferInstance, ?_⟩ ?_
  · exact (eventually_cofinite.mpr hs).mono fun _ h _ => h
  · intro F _ ef
    have : (Subgroup.inclusion (GK_antitone (e.trans ef))).range.FiniteIndex := by
      rw [Subgroup.inclusion_range]
      infer_instance
    exact hm.restrict_finiteIndex hc hx.T_mul
      (Subgroup.inclusion (GK_antitone (e.trans ef)))
end Exponential
end OAI361461
end

open OAI361461.Curves
open OAI361461.Exponential


theorem OMA.solution : OMA.R_mo_361461_R2_H3_R1_H3_R1.H2 := by
  intro hNP hCT hSh hFL hP hPG hCR hDC
  haveI := hCT
  haveI := hSh
  haveI := hFL
  haveI := hP
  haveI := hPG
  haveI := hCR
  haveI := hDC
  haveI := _local_FreeCurve_assemblyStep
  exact PathCharacterObstruction.assemblyStep
    (Displacement.CancelToChar.assemblyStep Displacement.CharacterInputs.assemblyStep) hNP
