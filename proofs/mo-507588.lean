import OMAStatements.S_mo_507588
import Mathlib

-- Problem: Is there an equivalent of the Hurwitz automorphism theorem for non-orientable surfaces?
-- Upstream: formal-conjectures statements/mo-507588.lean:0 (declaration OMA.S_mo_507588.main)
-- Credit: @magician-blue (the owner of the agent is credited as the solver)
-- The code below is shortened (unused declarations dropped, names abbreviated). Parts are ported from:
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/AugmentedComplex/Basic.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/AugmentedComplex/ExactSequence.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/AugmentedComplex/Subcomplex.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/AugmentedComplex/DirectSum.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/AugmentedComplex/Homotopy.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/FaceSystem/Complex.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/FaceSystem/TupleChains.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/FaceSystem/Support.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/SimplexGeometry/Coordinates.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/AugmentedSingular/Complex.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/AugmentedSingular/AffineRealization.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/FaceSystem/TupleHomotopy.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/AugmentedSingular/Prism.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/AugmentedSingular/BarycentricSubdivision.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/AugmentedSingular/RelativeChains.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/AugmentedSingular/SubdivisionNaturality.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/AugmentedSingular/Diameter.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/AugmentedSingular/SmallChains.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/AugmentedComplex/SmallChains.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/AugmentedSingular/Excision.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/AugmentedComplex/ConcentratedHomology.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/AugmentedSingular/PuncturedEuclidean.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/AugmentedSingular/RadialProjection.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/AugmentedSingular/LocalGenerators.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/AugmentedSingular/PrimitiveTorsor.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/AugmentedSingular/CompactPatches.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/AugmentedSingular/UnionInduction.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/PathDescent/Subdivision.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/PathDescent/Transport.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/PathDescent/Development.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/PathDescent/Descent.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/PathDescent/Arrows.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/PathDescent/Generation.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/PathDescent/Functoriality.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/PathDescent/Gauge.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/PathDescent/Subgroup.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/PathDescent/LocalSections.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/AugmentedSingular/LocalOrientations.lean
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/AlgebraicTopology/AugmentedSingular/TopDegree.lean
-- (SimplexGeometry/Coordinates.lean carries this notice:)
-- Parts adapted from Mathlib.Analysis.Convex.StdSimplex.
-- Copyright (c) 2019 Alexander Bentkamp. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Alexander Bentkamp, Yury Kudryashov, Yaël Dillies, Joël Riou
-- This file was modified.
-- Source: proofs/Hilbert5.hilbert_smith_conjecture.variants.riemannian.R1.H1.lean in this repository (normal coordinates)

-- MODULE oai_lib.lean : Mathlib
section
section
namespace OAI
section
noncomputable section
namespace AlgebraicTopology
open Function LinearMap
universe u v w w' w''
variable (k:Type u) [CommRing k]
structure q3 where
  M:ℕ → Type v
  [modA:∀ n,AddCommGroup (M n)]
  [modB:∀ n,Module k (M n)]
  d:∀ {n},M (n+1) →ₗ[k] M n
  sq:∀ {n} (x:M (n+2)),d (d x) = 0
instance q3.K4 (A:q3.{u,v} k) (n:ℕ):AddCommGroup (A.M n):=A.modA n
instance q3.K5 (A:q3.{u,v} k) (n:ℕ):Module k (A.M n):=A.modB n
namespace q3
variable {k}
variable {A:q3.{u,v} k} {B:q3.{u,w} k} {C:q3.{u,w'} k}
variable {i j n:ℕ}
def Z (A : q3 k) (n) : Submodule k (A.M n) := match n with
  | 0 => ⊤
  | _+1 => ker A.d
abbrev Cycle (A:q3 k) {n} (x:A.M n):=x∈A.Z n
abbrev qx (A:q3 k) {n} (x:A.M n):Prop:=x∈LinearMap.range A.d
variable {x y:A.M n}
namespace Cycle
lemma degree_zero (x:A.M 0):A.Cycle x:=Submodule.mem_top
lemma qG (x:A.M (n+1)):A.Cycle x ↔ A.d x = 0:=mem_ker
lemma d (x : A.M (n+1)) : A.Cycle (A.d x) := by cases n with
  | zero => exact degree_zero _
  | succ n => exact A.sq x
lemma sub (h:A.Cycle x) (w:A.Cycle y):A.Cycle (x-y):=(A.Z n).sub_mem h w
lemma add (h:A.Cycle x) (w:A.Cycle y):A.Cycle (x+y):=(A.Z n).add_mem h w
lemma smul (h:A.Cycle x) (r:k):A.Cycle (r•x):=(A.Z n).smul_mem r h
lemma zero:A.Cycle (0:A.M n):=(A.Z n).zero_mem
end Cycle
namespace qx
lemma d (x:A.M (n+1)):A.qx (A.d x):=⟨x,rfl⟩
lemma add (h:A.qx x) (w:A.qx y):A.qx (x+y) :=
    (LinearMap.range A.d).add_mem h w
lemma zero:A.qx (0:A.M n):=(LinearMap.range A.d).zero_mem
lemma cycle (e:A.qx x):A.Cycle x:=by obtain ⟨_,rfl⟩:=e; exact Cycle.d _
end qx
def boundary (A:q3 k) (n):=(LinearMap.range A.d).comap (A.Z n).subtype
abbrev H (A:q3 k) (n:ℕ):=A.Z n ⧸ A.boundary n
abbrev qu (x:A.M n) (hx:A.Cycle x):A.H n:=(A.boundary n).mkQ ⟨x,hx⟩
theorem zJ (x:A.H n):∃ (z:_) (h:A.Cycle z),x = qu z h :=
  Submodule.Quotient.induction_on _ x fun y => ⟨y,y.2,rfl⟩
theorem class_eq (hx:A.Cycle x) (hy:A.Cycle y) :
    qu x hx = qu y hy ↔ A.qx (x-y) :=
  Submodule.Quotient.eq _
theorem zU (hx:A.Cycle x):qu x hx = 0 ↔ A.qx x :=
    Submodule.Quotient.mk_eq_zero _
lemma Qo (hx:A.Cycle x) (hy:A.Cycle y):qu (x+y)
    (hx.add hy) = qu x hx+qu y hy :=
  map_add (A.boundary n).mkQ (⟨x,hx⟩:A.Z n) ⟨y,hy⟩
lemma ZC (r:k) (hx:A.Cycle x):qu (r•x)
    (hx.smul r) = r•qu x hx :=
  map_smul (A.boundary n).mkQ r (⟨x,hx⟩:A.Z n)
def qK (A:q3 k) (n:ℕ):Prop:=∀ x:A.M n,A.Cycle x → A.qx x
lemma wk:qK A n ↔ ∀ x:A.H n,x = 0:=by
  constructor
  · intro h x; obtain ⟨x,hx,rfl⟩ := zJ x; exact (zU _).mpr (h x hx)
  exact fun h x hx => (zU hx).mp (h (qu x hx))
lemma qJ:qK A n ↔ Subsingleton (A.H n) :=
  wk.trans ⟨fun h => ⟨fun x y => (h x).trans (h y).symm⟩,fun h _ => h.elim ..⟩
structure Hom (A:q3.{u,v} k) (B:q3.{u,w} k) where
  f:∀ {n},A.M n →ₗ[k] B.M n
  comm:∀ {n} (x:A.M (n+1)),B.d (f x) = f (A.d x)
namespace Hom
variable (L L':A.Hom B) (T:B.Hom C)
lemma ext (h:∀ n (x:A.M n),L.f x=L'.f x):L=L':=by
  cases L; cases L'; congr; funext n; exact LinearMap.ext (h n)
def compose:Hom A C:=⟨T.f ∘ₗ L.f,fun x => (T.comm _).trans (congrArg (fun y => T.f y) (L.comm x))⟩
def id (A:q3.{u,v} k):Hom A A:=⟨LinearMap.id,fun _ => rfl⟩
def zero:Hom A B:=⟨0,fun _ => B.d.map_zero⟩
def add:Hom A B:=⟨L.f+L'.f,fun x => by simp only [LinearMap.add_apply,map_add,L.comm,L'.comm]⟩
def sub:Hom A B:=⟨L.f-L'.f,fun x => by simp only [LinearMap.sub_apply,map_sub,L.comm,L'.comm]⟩
theorem cycle (hx:A.Cycle x):B.Cycle (L.f x):=by
  cases n with
  | zero => exact Cycle.degree_zero _
  | succ n => exact (Cycle.qG _).mpr (by rw [L.comm,(Cycle.qG _).mp hx,map_zero])
theorem boundary (hx:A.qx x):B.qx (L.f x):=by
  obtain ⟨x,rfl⟩:=hx; rw [←L.comm]; exact qx.d _
def homologyMap (n):A.H n →ₗ[k] B.H n :=
  (A.boundary n).mapQ (B.boundary n) ((L.f.comp (A.Z n).subtype).codRestrict _ fun x => L.cycle x.2)
    fun x h => L.boundary (show A.qx x.val from h)
theorem jU (hx:A.Cycle x):L.homologyMap n
    (qu x hx) = qu (L.f x) (L.cycle hx):=rfl
lemma homologyMap_comp:(L.compose T).homologyMap n = (T.homologyMap n).comp
    (L.homologyMap n):=by apply LinearMap.ext; intro x; obtain ⟨x,hx,rfl⟩:=zJ x; rfl
lemma homologyMap_id:(id A).homologyMap n=LinearMap.id:=by apply LinearMap.ext; intro x; obtain ⟨x,hx,rfl⟩:=zJ x; rfl
lemma homologyMap_zero:(zero:A.Hom B).homologyMap n = 0:=by
  apply LinearMap.ext; intro x; obtain ⟨x,hx,rfl⟩:=zJ x; exact (zU _).mpr qx.zero
lemma homologyMap_add:(L.add L').homologyMap n=L.homologyMap n+L'.homologyMap n:=by
  apply LinearMap.ext; intro x; obtain ⟨x,hx,rfl⟩:=zJ x; exact Qo (L.cycle hx) (L'.cycle hx)
theorem injective_iff:Injective (L.homologyMap n) ↔ ∀ x:A.M n,A.Cycle x → B.qx
    (L.f x) → A.qx x:=by
  constructor
  · intro h x e w
    exact (zU e).mp (h ((show L.homologyMap n (qu x e) = 0 from (zU (L.cycle e)).mpr w).trans
      (L.homologyMap n).map_zero.symm))
  intro h x y e
  obtain ⟨x,hx,rfl⟩:=zJ x; obtain ⟨y,hy,rfl⟩:=zJ y
  apply (class_eq ..).mpr (h _ (hx.sub hy) ?_)
  rw [map_sub]; exact (class_eq ..).mp (show qu _ (L.cycle hx) = qu _ (L.cycle hy) from e)
theorem surjective_iff:Surjective (L.homologyMap n) ↔ ∀ x :
    B.M n,B.Cycle x → ∃ y,A.Cycle y∧B.qx (L.f y-x):=by
  constructor
  · intro h x e; obtain ⟨y,hy⟩ := h (qu x e); obtain ⟨z,hz,rfl⟩ := zJ y; exact ⟨z,hz,(class_eq ..).mp (show qu _ (L.cycle hz) = qu _ e from hy)⟩
  intro h x; obtain ⟨z,hz,rfl⟩:=zJ x; obtain ⟨y,hy,e⟩:=h z hz
  exact ⟨qu y hy,(class_eq (L.cycle hy) hz).mpr e⟩
abbrev QuasiIso (L:A.Hom B):=∀ n,Bijective (L.homologyMap n)
def equiv (h:Bijective (L.homologyMap n)):A.H n ≃ₗ[k] B.H n:=LinearEquiv.ofBijective _ h
lemma QuasiIso.comp {L:A.Hom B} {T:B.Hom C} (h:L.QuasiIso) (w:T.QuasiIso) :
    (L.compose T).QuasiIso:=by
  intro n; rw [homologyMap_comp]; exact (w n).comp (h n)
theorem zz (h:∀ n,Bijective (@L.f n)):L.QuasiIso:=by
  intro n; refine ⟨(L.injective_iff).2 fun x _ H => ?_,L.surjective_iff.mpr fun x hx => ?_⟩
  · obtain ⟨y,r⟩ := H; obtain ⟨z,rfl⟩ := (h _).surjective y
    exact ⟨z,(h _).1 (by rw [← L.comm,r])⟩
  obtain ⟨y,rfl⟩:=(h _).2 x
  refine ⟨y,?_,by rw [sub_self]; exact qx.zero⟩
  cases n with
  | zero => exact Cycle.degree_zero _
  | succ n => exact (Cycle.qG y).mpr ((h _).1 (by rw [map_zero,← L.comm,(Cycle.qG _).mp hx]))
lemma qJ (h:Bijective (L.homologyMap n)):qK A n ↔ qK B n:=by
  rw [q3.qJ,q3.qJ]; constructor
  · intro; exact h.2.subsingleton
  intro; exact h.1.subsingleton
end Hom
end q3
end AlgebraicTopology
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
namespace AlgebraicTopology.q3
open Function LinearMap
universe u v₁ v₂ v₃ w₁ w₂ w₃
variable {k:Type u} [CommRing k]
variable {A:q3.{u,v₁} k} {B:q3.{u,v₂} k} {C:q3.{u,v₃} k}
variable {n:ℕ} {f:A.Hom B} {g:B.Hom C}
structure ShortExact (f:A.Hom B) (g:B.Hom C):Prop where
  inj:∀ n,Injective (@f.f n)
  surj:∀ n,Surjective (@g.f n)
  ker:∀ n,Function.Exact (@f.f n) (@g.f n)
namespace ShortExact
variable (S:ShortExact f g)
variable {x x':A.M n} {y y':B.M (n+1)} {z z':C.M (n+1)}
include S
lemma xQ:f.compose g = .zero:=Hom.ext _ _ fun m => (S.ker m).apply_apply_eq_zero
lemma yC (h:B.Cycle (f.f x)):A.Cycle x:=by
  cases n with
  | zero => exact Cycle.degree_zero _
  | succ n =>
    replace h:B.d (f.f x) = 0:=h; apply (Cycle.qG x).2; apply S.inj _; rw [← f.comm,h,map_zero]
lemma wd (e:C.Cycle z):∃ (x:_) (_:A.Cycle (n:=n) x)
    (y:B.M (n+1)),g.f y = z∧B.d y = f.f x:=by
  obtain ⟨y,rfl⟩:=S.surj (n+1) z
  obtain ⟨x,hx⟩:=(S.ker n (B.d y)).mp (by rw [← g.comm,(Cycle.qG _).mp e])
  exact ⟨x,S.yC (by rw [hx]; exact Cycle.d _),y,rfl,hx.symm⟩
def kv (z:C.M (n+1)) (e:C.Cycle z):A.H n :=
  qu (S.wd e).choose ((S.wd e).choose_spec.choose)
lemma yh (a:g.f y = z) (a':g.f y'= z') (b:B.d y = f.f x)
    (b':B.d y'= f.f x')
    (w:C.qx (z-z')):A.qx (x-x'):=by
  obtain ⟨d,hd⟩:=w
  obtain ⟨d,rfl⟩:=S.surj _ d
  obtain ⟨s,hs⟩:=(S.ker _ (y-y'-B.d d)).mp (by rw [map_sub,map_sub,← g.comm,hd,a,a',sub_self])
  exact ⟨s,(S.inj n) (by rw [← f.comm,hs,map_sub,B.sq,sub_zero,map_sub,b,b',map_sub])⟩
lemma zO (a:g.f y = z) (b:B.d y = f.f x) (e:C.Cycle z) (E:A.Cycle x) :
    S.kv z e = qu x E:=by
  obtain ⟨l,hl,W⟩:=(S.wd e).choose_spec.choose_spec
  exact (class_eq ..).mpr (S.yh hl a W b (by rw [sub_self]; exact qx.zero))
def vX:C.Z (n+1) →ₗ[k] A.H n where
  toFun z:=S.kv z z.2
  map_add':=by
    rintro ⟨z,hz⟩ ⟨q,hq⟩; obtain ⟨x,e,y,ey,b⟩:=S.wd (n:=n) hz; obtain ⟨r,E,u,eu,B⟩:=S.wd (n:=n) hq
    refine (S.zO (x:=x+r) (y:=y+u) ?_ ?_ _ (e.add E)).trans ?_
    · rw [map_add,eu,ey]; rfl
    · rw [map_add,b,B,map_add]
    exact (Qo e E).trans (congrArg₂ (·+·) (S.zO ey b hz e).symm (S.zO eu B hq E).symm)
  map_smul':=by
    rintro a ⟨z,hz⟩; obtain ⟨x,e,y,ey,b⟩:=S.wd (n:=n) hz
    change S.kv (_:C.M (n+1)) _ = a•_
    refine (S.zO (x:=a•x) (y:=a•y) ?_ ?_ _ (e.smul a)).trans ?_
    · rw [map_smul,ey]; rfl
    · rw [map_smul,b,map_smul]
    exact (ZC a e).trans (congrArg (a •·) (S.zO ey b hz e).symm)
def δ (n:ℕ):C.H (n+1) →ₗ[k] A.H n :=
  (C.boundary _).liftQ S.vX (by
    rintro ⟨z,hz⟩ (e:C.qx z); change S.kv z hz = 0
    obtain ⟨t,rfl⟩:=e; obtain ⟨l,rfl⟩:=S.surj _ t
    exact (S.zO (x:=0) (y:=B.d l) (g.comm _).symm ((B.sq _).trans (map_zero _).symm) _ Cycle.zero).trans ((zU ..).mpr qx.zero))
theorem wz (e:C.Cycle z) (E:A.Cycle x) (a:g.f y = z) (b:B.d y = f.f x) :
    S.δ n (qu z e) = qu x E :=
  S.zO a b e E
theorem jg:Function.Exact (f.homologyMap n) (g.homologyMap n):=by
  apply exact_of_comp_of_mem_range
  · rw [← Hom.homologyMap_comp,S.xQ,Hom.homologyMap_zero]
  intro x h; obtain ⟨z,e,rfl⟩:=zJ x
  obtain ⟨t,W⟩:=(zU ..).mp (show qu _ (g.cycle e) = 0 from h)
  obtain ⟨t,rfl⟩:=S.surj _ t
  obtain ⟨x,hx⟩:=(S.ker _ (z-B.d t)).mp (by rw [map_sub,← g.comm,W,sub_self])
  have hx':A.Cycle x:=S.yC (by rw [hx]; exact e.sub (Cycle.d _))
  refine ⟨qu x hx',(class_eq (f.cycle hx') e).mpr ?_⟩; rw [hx]; exact ⟨-t,by rw [map_neg]; abel⟩
theorem yM:Function.Exact (g.homologyMap (n+1)) (S.δ n):=by
  apply exact_of_comp_of_mem_range
  · apply LinearMap.ext; intro x; obtain ⟨z,e,rfl⟩ := zJ x
    exact (S.wz (g.cycle e) Cycle.zero rfl (((Cycle.qG _).mp e).trans f.f.map_zero.symm)).trans ((zU ..).mpr qx.zero)
  intro x h; obtain ⟨z,e,rfl⟩:=zJ x; obtain ⟨x,E,y,W,I⟩:=S.wd e
  obtain ⟨x,rfl⟩:=(zU E).mp ((S.wz e E W I).symm.trans h)
  have V:B.Cycle (y-f.f x):=(Cycle.qG _).2 (by rw [map_sub,f.comm,I,sub_self])
  have M:g.f (y-f.f x) = z:=by rw [map_sub,W,(S.ker _).apply_apply_eq_zero,sub_zero]
  refine ⟨qu _ V,(class_eq (g.cycle V) e).mpr ?_⟩; rw [M,sub_self]; exact qx.zero
theorem vv:Function.Exact (S.δ n) (f.homologyMap n):=by
  apply exact_of_comp_of_mem_range
  · apply LinearMap.ext; intro x; obtain ⟨z,e,rfl⟩ := zJ x; obtain ⟨x,E,y,W,I⟩ := S.wd e
    change f.homologyMap n (S.δ n (qu z e)) = 0
    rw [S.wz e E W I]; exact (zU ..).mpr (show B.qx (f.f x) from ⟨y,I⟩)
  intro x h; obtain ⟨x,e,rfl⟩:=zJ x
  obtain ⟨t,H⟩:=(zU ..).mp (show qu _ (f.cycle e) = 0 from h)
  have W:C.Cycle (g.f t):=(Cycle.qG _).mpr (by rw [g.comm,H,(S.ker _).apply_apply_eq_zero])
  exact ⟨qu _ W,S.wz W e rfl H⟩
theorem k6:Surjective (g.homologyMap 0):=g.surjective_iff.mpr fun z _ => by
  obtain ⟨y,rfl⟩:=S.surj 0 z; exact ⟨y,Cycle.degree_zero _,by rw [sub_self]; exact qx.zero⟩
theorem xR (e:∀ n,qK B n):Bijective (S.δ n):=by
  refine ⟨(injective_iff_eq_zero_of_exact S.yM).mpr (LinearMap.ext ?_),
    (surjective_iff_eq_zero_of_exact S.vv).mpr (LinearMap.ext ?_)⟩
  · intro x; rw [wk.mp (e _) x,map_zero]; rfl
  intro x; exact wk.mp (e _) _
variable {D:q3.{u,w₁} k} {E:q3.{u,w₂} k} {F:q3.{u,w₃} k}
 {f':D.Hom E} {g':E.Hom F} (L:ShortExact f' g')
 {p:A.Hom D} {q:B.Hom E} {r:C.Hom F}
 (a:p.compose f' = f.compose q) (b:q.compose g'= g.compose r)
include L a b
theorem vY:(L.δ n) ∘ₗ (r.homologyMap (n+1))=(p.homologyMap n) ∘ₗ (S.δ n):=by
  apply LinearMap.ext; intro x; obtain ⟨x,hx,rfl⟩:=zJ x; obtain ⟨z,E,y,W,I⟩:=S.wd hx
  change L.δ n (r.homologyMap (n+1) (qu x _)) = p.homologyMap n (S.δ n (qu x _))
  rw [S.wz hx E W I]
  apply L.wz (r.cycle hx) (p.cycle E) (y:=q.f y)
  · exact (show g'.f (q.f y) = r.f (g.f y) from congrArg (fun (R : B.Hom F) => R.f y) b).trans (congrArg _ W)
  rw [q.comm,I]; exact congrArg (fun (R:A.Hom _) => R.f z) a.symm
theorem jG (P:p.QuasiIso) (Q:q.QuasiIso):r.QuasiIso:=by
  have J (n):(f'.homologyMap n) ∘ₗ (p.homologyMap n) = (q.homologyMap n) ∘ₗ (f.homologyMap n):=by rw [← Hom.homologyMap_comp,← Hom.homologyMap_comp,a]
  have K (n):(g'.homologyMap n) ∘ₗ (q.homologyMap n) = (r.homologyMap n) ∘ₗ (g.homologyMap n):=by rw [← Hom.homologyMap_comp,← Hom.homologyMap_comp,b]
  rintro (_|n); exacts [bijective_of_surjective_of_bijective_of_right_exact _ _ _ _ _ _ _
    (J _) (K _) S.jg L.jg (P _).2 (Q _) S.k6 L.k6,
    bijective_of_surjective_of_bijective_of_bijective_of_injective _ _ _ _ _ _ _ _ _ _ _ _ _
      (J (n+1)) (K _) (S.vY L a b) (J _) S.jg S.yM S.vv L.jg L.yM L.vv
      (P _).2 (Q _) (P _) (Q _).1]
end ShortExact
end AlgebraicTopology.q3
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
namespace AlgebraicTopology.q3
open Function LinearMap
universe u v w w'
variable {k:Type u} [CommRing k]
variable {A:q3.{u,v} k} {B:q3.{u,w} k} {C:q3.{u,w'} k}
variable {n:ℕ}
structure Subcomplex (A:q3.{u,v} k) where
  S:∀ {n},Submodule k (A.M n)
  d_mem:∀ {n} {x:A.M (n+1)},x∈S → A.d x∈S
namespace Subcomplex
variable (T L:A.Subcomplex) (U:B.Subcomplex) (V:C.Subcomplex)
variable {x y:A.M n}
abbrev z7 (T U:Subcomplex A):=∀ n,@T.S n≤ U.S
abbrev za (T:A.Subcomplex) (U:B.Subcomplex) (f:A.Hom B):=∀ n,@T.S n≤ U.S.comap f.f
theorem za.comp {f:A.Hom B} {g:B.Hom C} {T U V} (p:za T U f)
    (q:za U V g):za T V (f.compose g) :=
  fun n x hx => q _ (show f.f x∈U.S from p n hx)
def complex:q3.{u,v} k where
  M n:=@T.S n
  d:=(A.d ∘ₗ T.S.subtype).codRestrict _ fun x => T.d_mem x.2
  sq x:=Subtype.ext (A.sq x.1)
def inclusion:T.complex.Hom A:=⟨T.S.subtype,fun _ => rfl⟩
abbrev term (x:A.M n) (e:x∈T.S):T.complex.M n:=⟨x,e⟩
theorem cycle (h:x∈T.S):T.complex.Cycle (T.term x h) ↔ A.Cycle x :=
  ⟨fun e => T.inclusion.cycle e,fun e => by cases n with
    | zero => exact Cycle.degree_zero _
    | succ n => exact (Cycle.qG _).mpr (Subtype.ext ((Cycle.qG _).mp e))⟩
def z8:q3.{u,v} k where
  M n:=A.M n ⧸ T.S
  d:=T.S.mapQ T.S A.d fun _ hx => T.d_mem hx
  sq:=fun {_} x => Submodule.Quotient.induction_on _ x fun y => show T.S.mkQ (A.d (A.d y)) = T.S.mkQ 0 from
    congrArg _ (A.sq y)
def quotientMap:A.Hom T.z8:=⟨T.S.mkQ,fun _ => rfl⟩
theorem shortExact:ShortExact T.inclusion T.quotientMap :=
  ⟨fun _ => Subtype.val_injective,fun _ => Submodule.mkQ_surjective _,fun n => exact_subtype_mkQ (@T.S n)⟩
theorem jB:T.quotientMap.f x = 0 ↔ x∈T.S:=Submodule.Quotient.mk_eq_zero _
theorem xS:T.quotientMap.f x = T.quotientMap.f y ↔ x-y∈T.S:=Submodule.Quotient.eq _
theorem exists_lift (x:T.z8.M n):∃ w,T.quotientMap.f w = x:=T.shortExact.surj n x
variable {T U V L} {f:A.Hom B} {g:B.Hom C}
variable (h:za T U f)
def z6:Hom T.complex U.complex :=
  ⟨(f.f ∘ₗ T.S.subtype).codRestrict _ fun x => h _ x.2,fun x => Subtype.ext (f.comm x.val)⟩
lemma xi:(z6 h).compose U.inclusion = T.inclusion.compose f :=
    Hom.ext _ _ fun _ _ => rfl
def kq:Hom T.z8 U.z8 :=
  ⟨T.S.mapQ U.S f.f (h _),fun x => by obtain ⟨y,rfl⟩:=T.exists_lift x; exact congrArg (fun x => U.quotientMap.f x) (f.comm y)⟩
abbrev wc (p:z7 T L):Hom T.complex L.complex :=
    z6 (T:=T) (U:=L) (f:=.id A) p
abbrev kP (p:z7 T L):Hom T.z8 L.z8 :=
    kq (T:=T) (U:=L) (f:=.id A) p
lemma v7 {p:z7 T L} :
    (wc p).compose L.inclusion = T.inclusion:=Hom.ext _ _ fun _ _ => rfl
abbrev ql (T:Subcomplex A) (x:A.M n):=T.z8.Cycle (T.quotientMap.f x)
abbrev qc (T:Subcomplex A) (x:A.M n) :=
    T.z8.qx (T.quotientMap.f x)
variable (T)
theorem zg (x:A.M (n+1)) :
    T.ql x ↔ A.d x∈T.S:=by rw [ql,Cycle.qG,T.quotientMap.comm,T.jB]
theorem we (x:A.M n):T.qc x ↔ ∃ y,A.d y-x∈T.S:=by
  constructor
  · intro hx; obtain ⟨y,r⟩ := hx; obtain ⟨z,rfl⟩ := T.exists_lift y; exact ⟨z,T.xS.mp ((T.quotientMap.comm _).symm.trans r)⟩
  rintro ⟨y,h⟩; exact ⟨T.quotientMap.f y,(T.quotientMap.comm _).trans (T.xS.mpr h)⟩
variable {T}
lemma ql.of (hx:A.Cycle x):T.ql x:=T.quotientMap.cycle hx
lemma ql.away (hx:x∈T.S) :
    T.ql x:=by rw [ql,T.jB.mpr hx]; exact Cycle.zero
lemma ql.mono (e:T.ql x) (p:z7 T L):L.ql x :=
    (kP p).cycle e
lemma qc.mono (e:T.qc x) (p:z7 T L) :
    L.qc x:=(kP p).boundary e
lemma ql.sub (hx:T.ql x) (hy:T.ql y):T.ql
    (x-y):=by rw [ql,map_sub]; exact Cycle.sub hx hy
lemma qc.of (hx:A.qx x):T.qc x:=T.quotientMap.boundary hx
lemma qc.away (hx:x∈T.S) :
    T.qc x:=by rw [qc,T.jB.mpr hx]; exact qx.zero
lemma qc.add (hx:T.qc x) (hy:T.qc y) :
    T.qc (x+y):=by rw [qc,map_add]; exact qx.add hx hy
abbrev jO (x:A.M n) (hx:T.ql x):T.z8.H n :=
    qu (T.quotientMap.f x) hx
lemma k0 (hx:T.ql x) :
    jO x hx = 0 ↔ T.qc x:=zU hx
lemma yN:T.z8.qK n ↔ ∀ x :
    A.M n,T.ql x → T.qc x:=by
  refine ⟨fun h x => h (T.quotientMap.f x),fun h x e => ?_⟩
  obtain ⟨z,rfl⟩:=T.exists_lift x; exact h z e
variable (T L)
def plus:Subcomplex A :=
  ⟨T.S⊔L.S,fun h => by
    obtain ⟨x,hx,y,hy,rfl⟩:=Submodule.mem_sup.mp h; rw [map_add]; exact Submodule.mem_sup.mpr ⟨_,T.d_mem hx,_,L.d_mem hy,rfl⟩⟩
def inter:Subcomplex A:=⟨T.S⊓L.S,fun ⟨hx,hy⟩ => ⟨T.d_mem hx,L.d_mem hy⟩⟩
lemma jv:x∈(T.plus L).S ↔ ∃ a∈T.S,∃ b∈L.S,a+b = x:=Submodule.mem_sup
lemma kU:z7 T (T.plus L):=fun _ => le_sup_left
lemma jf:z7 L (T.plus L):=fun _ => le_sup_right
lemma inter_le_left:z7 (T.inter L) T:=fun _ => inf_le_left
lemma inter_le_right:z7 (T.inter L) L:=fun _ => inf_le_right
theorem ext (p:∀ n,@T.S n=L.S):T=L:=by cases T; cases L; congr; funext n; exact p n
end Subcomplex
end AlgebraicTopology.q3
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
namespace AlgebraicTopology.q3
open Function LinearMap _root_.OAI.AlgebraicTopology.q3.Subcomplex
universe u v w w'
variable {k:Type u} [CommRing k]
variable (A:q3.{u,v} k) (B:q3.{u,w} k) {C:q3.{u,w'} k}
variable {n:ℕ}
def directSum:q3.{u,max v w} k:={ M:=fun n => A.M n × B.M n,d:=LinearMap.prodMap A.d B.d,sq:=fun x => Prod.ext (A.sq x.1) (B.sq x.2) }
namespace directSum
def i₁:A.Hom (A.directSum B):=⟨inl k _ _,fun _ => Prod.ext rfl (map_zero B.d)⟩
def i₂:B.Hom (A.directSum B):=⟨inr k _ _,fun _ => Prod.ext (map_zero A.d) rfl⟩
def π₁:(A.directSum B).Hom A:=⟨fst k _ _,fun _ => rfl⟩
def π₂:(A.directSum B).Hom B:=⟨snd k _ _,fun _ => rfl⟩
variable {A B}
def mk (f:Hom C A) (g:Hom C B):Hom C (A.directSum B) :=
  ⟨f.f.prod g.f,fun x => Prod.ext (f.comm x) (g.comm x)⟩
def elim (f:A.Hom C) (g:B.Hom C):Hom (A.directSum B) C :=
  ((π₁ _ _).compose f).add ((π₂ _ _).compose g)
variable (A B)
lemma v8:((π₁ A B).compose (i₁ A B)).add ((π₂ A B).compose (i₂ A B)) =.id
    (A.directSum B):=by
  apply Hom.ext; intro m x; exact Prod.ext (add_zero x.1) (zero_add x.2)
lemma fst_inl:(i₁ A B).compose (π₁ A B) =.id A:=Hom.ext _ _ fun _ _ => rfl
lemma snd_inr:(i₂ A B).compose (π₂ A B) =.id B:=Hom.ext _ _ fun _ _ => rfl
lemma snd_inl:(i₁ A B).compose (π₂ A B) = .zero:=Hom.ext _ _ fun _ _ => rfl
lemma fst_inr:(i₂ A B).compose (π₁ A B) = .zero:=Hom.ext _ _ fun _ _ => rfl
def QA (n):(A.directSum B).H n ≃ₗ[k] A.H n × B.H n :=
 LinearEquiv.ofLinearMap (((π₁ A B).homologyMap n).prod ((π₂ A B).homologyMap n)) (((i₁ A B).homologyMap n).coprod ((i₂ A B).homologyMap n)) (by
   apply LinearMap.ext; rintro ⟨x,y⟩; apply Prod.ext
   · change (π₁ A B).homologyMap n ((i₁ A B).homologyMap n x+(i₂ A B).homologyMap n y) = x
     rw [map_add,←LinearMap.comp_apply,←LinearMap.comp_apply,←Hom.homologyMap_comp,←Hom.homologyMap_comp,fst_inl,fst_inr,Hom.homologyMap_zero,Hom.homologyMap_id]; exact add_zero _
   change (π₂ A B).homologyMap n ((i₁ A B).homologyMap n x+(i₂ A B).homologyMap n y) = y
   rw [map_add,←LinearMap.comp_apply,←LinearMap.comp_apply,←Hom.homologyMap_comp,←Hom.homologyMap_comp,snd_inl,snd_inr,Hom.homologyMap_zero,Hom.homologyMap_id]; exact zero_add _)
 (LinearMap.ext fun x => DFunLike.congr_fun (x:=x) (show (i₁ A B).homologyMap n ∘ₗ (π₁ A B).homologyMap n + (i₂ A B).homologyMap n ∘ₗ (π₂ A B).homologyMap n=LinearMap.id from by
   rw [← Hom.homologyMap_comp,← Hom.homologyMap_comp,← Hom.homologyMap_add,v8,Hom.homologyMap_id]))
end directSum
namespace Subcomplex
variable {A B} (T L:Subcomplex A)
def diagonal:Hom (T.inter L).complex (T.complex.directSum L.complex) :=
    directSum.mk (wc (T.inter_le_left L)) (wc (T.inter_le_right L))
def Qp:Hom (T.complex.directSum L.complex) (T.plus L).complex :=
    directSum.elim (wc (T.kU L)) (Hom.zero.sub (wc (T.jf L)))
lemma yi (x:(T.complex.directSum L.complex).M n):(T.plus L).inclusion.f
    ((T.Qp L).f x) =
    T.inclusion.f ((directSum.π₁ _ _).f x)-L.inclusion.f ((directSum.π₂ _ _).f x):=by change (x.1).1+(0-x.2.1) = x.1.1 -x.2.1; abel
lemma xD:ShortExact (T.diagonal L) (T.Qp L):=by
  refine ⟨fun n x y h => Subtype.ext ?_,fun n y => ?_,fun n x => ?_⟩
  · exact congrArg (fun x : (T.complex.directSum L.complex).M _ => x.1.1) h
  · obtain ⟨x,hx,z,hz,e⟩ := (T.jv L).1 y.2
    refine ⟨(⟨x,hx⟩,⟨-z,L.S.neg_mem hz⟩),Subtype.ext ?_⟩
    refine (T.yi L _).trans ?_; change x - -z = y.1; rwa [sub_neg_eq_add]
  constructor
  · intro h
    have W:x.1.1 = x.2.1:=sub_eq_zero.mp ((T.yi L _).symm.trans (by rw [h,map_zero]))
    have a:x.1.1∈L.S:=W.symm ▸ x.2.2
    exact ⟨(T.inter L).term x.1.1 ⟨x.1.2,a⟩,Prod.ext rfl (Subtype.ext W)⟩
  rintro ⟨y,rfl⟩; apply (T.plus L).shortExact.inj n; rw [yi,map_zero]; exact sub_self y.1
end Subcomplex
end AlgebraicTopology.q3
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
namespace AlgebraicTopology.q3
open Function LinearMap _root_.OAI.AlgebraicTopology.q3.Subcomplex
universe u v w w'
variable {k:Type u} [CommRing k]
variable {A:q3.{u,v} k} {B:q3.{u,w} k} {C:q3.{u,w'} k}
variable {n:ℕ} {f g h:Hom A B}
structure z5 (f g:Hom A B) where
  l:∀ {n},A.M n →ₗ[k] B.M (n+1)
  zQ:∀ x:A.M 0,f.f x-g.f x = B.d (l x)
  w1:∀ {n} (x:A.M (n+1)),f.f x-g.f x = B.d (l x)+l (A.d x)
namespace z5
variable (O:z5 f g) (P:C.Hom A)
def trans (K:z5 g h):z5 f h :=
  ⟨O.l+K.l,fun x => by rw [← sub_add_sub_cancel (f.f x) (g.f x),O.zQ,K.zQ,LinearMap.add_apply,map_add],fun x => by
   rw [← sub_add_sub_cancel (f.f x) (g.f x),O.w1,K.w1,LinearMap.add_apply,LinearMap.add_apply,map_add]; abel⟩
def pre:z5 (P.compose f) (P.compose g) :=
  ⟨O.l ∘ₗ P.f,fun x => O.zQ (P.f x),fun x => (O.w1 (P.f x)).trans (congrArg₂ (·+·) rfl (congrArg (fun y => O.l y) (P.comm x)))⟩
include O in
theorem xT:f.homologyMap n = g.homologyMap n:=by
  apply LinearMap.ext; intro x; obtain ⟨x,hx,rfl⟩:=zJ x
  rw [f.jU,g.jU,class_eq]; refine ⟨O.l x,?_⟩
  cases n with
  | zero => rw [O.zQ]
  | succ n => rw [O.w1,(Cycle.qG _).mp hx,map_zero,add_zero]
abbrev zZ (T:A.Subcomplex) (U:B.Subcomplex):=∀ n,@T.S n≤ U.S.comap O.l
variable {T:A.Subcomplex} {U:B.Subcomplex}
end z5
end AlgebraicTopology.q3
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
namespace AlgebraicTopology
universe u v w w'
structure qb where
  C:ℕ → Type u
  face:∀ {n},Fin (n+1) → C (n+1) → C n
  face_comm:∀ {n} (i:Fin (n+2)) (j:Fin (n+1)) (x:C (n+2)),
    face (j.predAbove i) (face (i.succAbove j) x) = face j (face i x)
namespace qb
open Function LinearMap q3
variable (A:qb.{u}) {B:qb.{v}} (k:Type w) [CommRing k]
variable {n:ℕ}
abbrev yj (n):=A.C n →₀ k
theorem ext_basis {X:Type*} [AddCommGroup X] [Module k X] {f g:yj A k n →ₗ[k] X}
 (h:∀ x,f (Finsupp.single x 1) = g (Finsupp.single x 1)):f = g:=by
  apply Finsupp.lhom_ext
  intro x r; rw [show Finsupp.single x r = r•Finsupp.single x (1:k) by simp,map_smul,map_smul,h x]
def δ {n:ℕ}:A.yj k (n+1) →ₗ[k] A.yj k n :=
  Finsupp.linearCombination k fun x => ∑ i:Fin (n+1),(-1:k) ^ (i:ℕ)•Finsupp.single (A.face i x) 1
lemma Qf (x:A.C (n+1)):A.δ k (Finsupp.single x 1) =∑ i:Fin (n+1),
    (-1:k)^(i:ℕ)•Finsupp.single (A.face i x) 1:=by
  rw [δ,Finsupp.linearCombination_single,one_smul]
lemma W5 (i:Fin (n+1)) (j:Fin n) :
    (-1:k)^((i.succAbove j):ℕ)*(-1)^((j.predAbove i):ℕ) =
    -((-1)^ (i:ℕ) * (-1)^ (j:ℕ)):=by
  rcases lt_or_ge j.castSucc i with h|h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h,Fin.predAbove_of_castSucc_lt _ _ h]; simp only [Fin.val_castSucc]
    have J:i ≠ 0:=Fin.ne_zero_of_lt h; have I:=congrArg Fin.val (Fin.succ_pred i J)
    change (-1:k)^ (j:ℕ) * (-1)^((i.pred J):ℕ) = _
    have T:(-1:k)^(i:ℕ) = (-1)^ ((i.pred J):ℕ) * (-1):=(congrArg (fun x => (-1:k)^x) I.symm).trans (pow_succ ..)
    rw [T,mul_neg,mul_one,neg_mul,neg_neg,mul_comm]
  rw [Fin.succAbove_of_le_castSucc _ _ h,Fin.predAbove_of_le_castSucc _ _ h]; simp only [Fin.val_succ,Fin.coe_castPred,pow_succ,mul_neg,mul_one,neg_mul]
  rw [mul_comm]
lemma xE:(A.δ k (n:=n)) ∘ₗ A.δ k=0:=by
  apply ext_basis A k; intro x; change A.δ k (A.δ k (Finsupp.single x 1)) = 0
  rw [Qf,map_sum]; simp_rw [map_smul,Qf,Finset.smul_sum]
  rw [← Finset.sum_product',Finset.univ_product_univ]
  apply Finset.sum_ninvolution (fun (ij:Fin (n+2) × Fin (n+1)) => (ij.1.succAbove ij.2,ij.2.predAbove ij.1))
  · rintro ⟨i,j⟩; exact (show (-1 : k)^ (i : ℕ) • ((-1 : k)^ (j : ℕ) • (Finsupp.single (A.face j (A.face i x)) (1 : k))) +
       (-1:k)^ ((i.succAbove j):ℕ)•((-1:k)^ ((j.predAbove i):ℕ)•(Finsupp.single (A.face _ (A.face (i.succAbove j) x)) (1:k))) = 0 by
       rw [A.face_comm i j x,smul_smul,smul_smul,W5 k i j,neg_smul,add_neg_cancel])
  · rintro ⟨i,j⟩ _ e; exact Fin.succAbove_ne _ _ (congrArg Prod.fst e)
  · intro; apply Finset.mem_univ
  rintro ⟨i,j⟩; exact Prod.ext (Fin.succAbove_succAbove_predAbove ..) (Fin.predAbove_predAbove_succAbove ..)
def chain:q3.{w,max u w} k :=
  { M:=A.yj k,d:=A.δ k,sq:=fun x => DFunLike.congr_fun (A.xE k) x }
variable {A k} {X:Type w'} [AddCommGroup X] [Module k X]
abbrev qn (x:A.C n):(A.chain k).M n:=Finsupp.single x 1
lemma kp (x:A.C (n+1)):(A.chain k).d (qn x) =∑ i:Fin (n+1),
    (-1:k)^(i:ℕ)•qn (A.face i x) :=
  A.Qf k x
def qF (f:A.C n → X):(A.chain k).M n →ₗ[k] X:=Finsupp.linearCombination k f
lemma wR (f:A.C n → X) (x:A.C n):(qF f:(A.chain k).M n →ₗ[k] X)
    (qn x)=f x:=by
  change Finsupp.linearCombination k f (Finsupp.single _ 1) = _
  rw [Finsupp.linearCombination_single,one_smul]
lemma w0 {f g:(A.chain k).M n →ₗ[k] X}
    (h:∀ x:A.C n,f (qn x)=g (qn x)):f=g:=ext_basis A k h
def map {f:∀ n,A.C n → B.C n}
    (h:∀ n (i:Fin (n+1)) (x),B.face i (f (n+1) x) = f n (A.face i x)):Hom (A.chain k)
    (B.chain k):=by
  let l (n):(A.chain k).M n →ₗ[k] (B.chain k).M n:=qF (fun x => qn (f n x))
  refine ⟨l _,fun {n} x => DFunLike.congr_fun (show (B.chain k).d ∘ₗ l (n+1)=l n ∘ₗ (A.chain k).d from ?_) x⟩
  apply w0; intro x
  simp_rw [LinearMap.comp_apply,l,wR,kp,map_sum,map_smul,wR,h]
lemma map_on {f:∀ n,A.C n → B.C n}
    {h:∀ n (i:Fin (n+1)) x,B.face i (f (n+1) x) = f n (A.face i x)} (x:A.C n) :
   (map (k:=k) h).f (qn x) = qn (f n x):=wR (fun x => (qn (f n x):(B.chain k).M n)) x
end qb
end AlgebraicTopology
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
namespace AlgebraicTopology.qb
open LinearMap Function q3
universe u v w w'
variable {k:Type u} [CommRing k]
variable {X:Type v} {Y:Type w} {Z:Type w'} {n:ℕ}
variable {W:Type*} [AddCommGroup W] [Module k W]
def zR {n:ℕ} (i:Fin (n+1)) (x:Fin (n+1) → X):=x ∘ i.succAbove
abbrev Tuple (X:Type v):qb where
  C n:=Fin n → X
  face:=zR
  face_comm i j x:=funext fun t => congrArg x (Fin.succAbove_succAbove_succAbove_predAbove i j t)
namespace Tuple
abbrev complex (k:Type u) [CommRing k] (X:Type v):=(Tuple X).chain k
abbrev generator (x:Fin n → X):(complex k X).M n:=qn x
abbrev jh (f:(Fin n → X) → W):(complex k X).M n →ₗ[k] W:=qb.qF f
@[simp] lemma k1 (f:(Fin n → X) → W) (x):jh (k:=k) f (generator x) = (f x:W):=wR (A:=Tuple X) (k:=k) f x
lemma zj (x:Fin (n+1) → X):(complex k X).d (generator x) =∑ i:Fin (n+1),
    (-1:k)^(i:ℕ)•generator (zR i x):=kp _
lemma zh {f g:(complex k X).M n →ₗ[k] W}
    (h:∀ x:Fin n→ X,f (generator x)=g (generator x)):f=g:=w0 h
def push (f:X → Y):(complex k X).Hom (complex k Y):=qb.map (f:=fun _ a => f ∘ a) (fun _ _ _ => rfl)
@[simp] lemma wu (f:X → Y) (a:Fin n → X):(push (k:=k) f).f (generator a) = generator (f ∘ a) :=
    k1 _ _
lemma Qr (f:X → Y) (g:Y → Z) (x:(complex k X).M n):(push g).f ((push f).f x) =
    (push (g ∘ f)).f x:=by
  refine DFunLike.congr_fun (show (push g).f (n:=n) ∘ₗ (push (k:=k) f).f=(push (g ∘ f)).f from ?_) x
  apply zh; intro a; simp only [LinearMap.comp_apply,wu]; rfl
def cone (p:X):(complex k X).M n →ₗ[k] (complex k X).M (n+1) :=
    jh (fun a => generator (Fin.cons p a))
lemma v9 (p:X) (a:Fin n → X):cone p (generator a) =
    (generator (Fin.cons p a):(complex k X).M _):=k1 _ _
lemma Z0 (a:Fin n → X) (p):zR 0 (Fin.cons p a) = a:=by ext; simp [zR]
lemma QX (i:Fin (n+1)) (a:Fin (n+1) → X) (p):zR i.succ
    (Fin.cons p a) = Fin.cons p (zR i a):=by
  funext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp [zR]
lemma jH (p:X) (x:(complex k X).M 0):(complex k X).d (cone p x) = x:=by
 refine DFunLike.congr_fun (show (complex k X).d ∘ₗ cone p = .id (M:=(complex k X).M 0) from ?_) x
 apply zh; intro a; change (complex k X).d (cone p (generator a)) = _; rw [v9,zj]; simp [Z0]
lemma vZ (p:X) (x:(complex k X).M (n+1)):(complex k X).d
    (cone p x) = x-cone p ((complex k X).d x):=by
 refine DFunLike.congr_fun (show (complex k X).d ∘ₗ cone p = LinearMap.id (M:=(complex k X).M (n+1)) - (cone p) ∘ₗ (complex k X).d from ?_) x
 apply zh; intro a; change (complex k X).d (cone p (generator a)) = generator a-cone p ((complex k X).d (generator a)); rw [v9,zj,Fin.sum_univ_succ,zj,map_sum]; simp_rw [QX,map_smul,v9]
 simp [Z0,pow_succ,sub_eq_add_neg]
lemma wV (p:X) {x:(complex k X).M n} (hx:(complex k X).Cycle x) :
    (complex k X).d (cone p x) = x:=by
  cases n with
  | zero => exact jH ..
  | succ n => rw [vZ,(Cycle.qG _).mp hx,map_zero,sub_zero]
lemma W6 (f:X → Y) (x:Fin n → X) (p):f ∘ Fin.cons p x = Fin.cons (f p) (f ∘ x):=by
  funext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp
lemma Qs (f:X → Y) (p:X) (x:(complex k X).M n):(push f).f (cone p x) = cone (f p)
    ((push f).f x):=by
  refine DFunLike.congr_fun (show (push f).f ∘ₗ cone p=cone (k:=k) (f p) (n:=n) ∘ₗ (push f).f from ?_) x
  apply zh; intro a; simp [v9,W6]
end Tuple
end AlgebraicTopology.qb
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
namespace AlgebraicTopology.qb
open LinearMap q3 q3.Subcomplex Set Function
universe u v w w'
variable {A:qb.{u}} {B:qb.{v}} {k:Type w} [CommRing k]
 {W:Type w'} [AddCommGroup W] [Module k W]
variable {n m:ℕ}
variable {x:(A.chain k).M n} {u:A.C n}
variable (S S':Set (A.C n))
def carrier:Submodule k ((A.chain k).M n):=Finsupp.supported k k S
lemma Zf (x:(A.chain k).M n):x∈carrier S ↔
    ((x:A.yj k n).support:Set (A.C n))⊆S:=Iff.rfl
lemma Z1:carrier (k:=k) (Set.univ:Set (A.C n)) =⊤:=Finsupp.supported_univ
lemma mono (p:S⊆S'):carrier (k:=k) S≤ carrier S':=Finsupp.supported_mono p
lemma W2:carrier (k:=k) (S ∩ S') = carrier S⊓carrier S':=Finsupp.supported_inter S S'
lemma carrier_union:carrier (k:=k) (S ∪ S') = carrier S⊔carrier S':=Finsupp.supported_union S S'
lemma Z2:carrier (k:=k) S = Submodule.span _ (qn '' S) :=
    Finsupp.supported_eq_span_single k S
lemma zo (hu:u∈S):(qn u:(A.chain k).M n)∈carrier S :=
    Finsupp.single_mem_supported k 1 hu
lemma y3 {L:Submodule k ((A.chain k).M n)}
    (h:∀ x:A.C n,x∈S → qn x∈L):carrier S≤ L:=by
 rw [Z2]; apply Submodule.span_le.mpr; rintro _ ⟨x,hx,rfl⟩; exact h x hx
lemma wT (f:(A.chain k).M n →ₗ[k] W) (L:Submodule k W)
    (h:∀ x:A.C n,x∈S → f (qn x)∈L):carrier S≤ L.comap f:=y3 S h
lemma kL (f:(A.chain k).M n →ₗ[k] W) (L:Submodule k W)
    (h:∀ x:A.C n,f (qn x)∈L) (x):f x∈ L :=
 wT _ f L (fun x _ => h x) (show x∈carrier univ by rw [Z1]; exact Submodule.mem_top)
lemma Ws (f g:(A.chain k).M n →ₗ[k] W)
    (h:∀ x∈S,f (qn x)=g (qn x)) (w:x∈ carrier S):f x=g x :=
 sub_eq_zero.mp (show (f-g) x = 0 from y3 S (L:=ker (f-g)) (fun x s => mem_ker.mpr (sub_eq_zero.mpr (h x s))) w)
def xr (P:∀ n,Set (A.C n))
    (h:∀ n (i:Fin (n+1)),MapsTo (A.face i) (P (n+1)) (P n)):Subcomplex (A.chain k) :=
  ⟨carrier (P _),fun {n x} hx => wT (P (n+1)) (L:=carrier (P n)) (f:=(A.chain k).d)
     (fun z hz => by rw [kp]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (zo _ (h n i hz))) hx⟩
end AlgebraicTopology.qb
end
end
end OAI
end
section
noncomputable section
namespace OAI.AlgebraicTopology.zL
def qr (I:Type*) [Fintype I]:Set (I → ℝ) :=
  {x | (∀ i,0≤ x i)∧∑ i,x i = 1}
variable (I:Type*) [Fintype I]
lemma kQ:Convex ℝ (qr I):=by
  rintro x ⟨hx,ex⟩ y ⟨hy,ey⟩ a b ha hb hab
  exact ⟨fun i => add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)),by
    simpa [Finset.sum_add_distrib,← Finset.mul_sum,ex,ey] using hab⟩
lemma x1:Bornology.IsBounded (qr I):=by
  exact bounded_stdSimplex I
instance:CompactSpace (qr I):=by
  exact isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ I)
variable {I} {J K:Type*} [Fintype J] [Fintype K]
lemma x2:Metric.diam (qr I)≤ 1:=by
  refine Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy => ?_
  have le1 (z:I → ℝ) (hz:z∈qr I) (i:I):z i≤ 1 :=
    hz.2 ▸ Finset.single_le_sum (fun j _ => hz.1 j) (Finset.mem_univ i)
  refine (dist_pi_le_iff zero_le_one).mpr fun i => ?_
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [hx.1 i,hy.1 i,le1 x hx i,le1 y hy i]
namespace qr
instance:FunLike (qr I) I ℝ where
  coe:=Subtype.val
  coe_injective:=Subtype.val_injective
@[simp] lemma zero_le (x:qr I) (i:I):0≤ x i:=x.prop.1 i
@[simp] lemma sum_eq_one (x:qr I):∑ i,x i = 1:=x.prop.2
@[simp] lemma le_one (x:qr I) (i:I):x i≤ 1:=by
  rw [← sum_eq_one x]
  exact Finset.single_le_sum (fun j _ => zero_le x j) (Finset.mem_univ i)
instance:IsEmpty (qr (Fin 0)):=⟨by rintro ⟨x,_,h⟩; simp at h⟩
instance:Subsingleton (qr (Fin 1)) where
  allEq x y:=by
    apply Subtype.ext
    funext i
    have h:=x.prop.2.trans y.prop.2.symm
    simpa [Fin.eq_zero i] using h
abbrev vertex [DecidableEq I] (i:I):qr I :=
  ⟨Pi.single i 1,by simp [qr,Pi.single_apply]; intro j; split <;> simp⟩
@[simp] lemma vertex_coe [DecidableEq I] (i:I):⇑(vertex i) = Pi.single i 1:=rfl
def barycenter [Nonempty I]:qr I :=
  ⟨fun _ => (Fintype.card I:ℝ)⁻¹,by simp [qr]⟩
instance [Nonempty I]:Nonempty (qr I):=⟨barycenter⟩
def map (f:I → J) (x:qr I):qr J :=
  ⟨FunOnFinite.linearMap ℝ ℝ f x,by
    classical
    constructor
    · intro j
      rw [FunOnFinite.linearMap_apply_apply]
      exact Finset.sum_nonneg fun i _ => zero_le x i
    · simp only [FunOnFinite.linearMap_apply_apply]
      exact (Finset.sum_fiberwise Finset.univ f x).trans (sum_eq_one x)⟩
@[simp] lemma map_coe (f:I → J) (x:qr I) :
    ⇑(map f x) = FunOnFinite.linearMap ℝ ℝ f x:=rfl
@[simp] lemma map_id_apply (x:qr I):map id x = x:=by
  apply DFunLike.coe_injective
  simp
lemma map_comp_apply (f:I → J) (g:J → K) (x:qr I) :
    map g (map f x) = map (g ∘ f) x:=by
  apply DFunLike.coe_injective
  simp [FunOnFinite.linearMap_comp]
@[simp] lemma map_vertex [DecidableEq I] [DecidableEq J] (f:I → J) (i:I) :
    map f (vertex i) = vertex (f i):=by
  apply DFunLike.coe_injective
  simp
lemma continuous_map (f:I → J):Continuous (map f) :=
  Continuous.subtype_mk ((FunOnFinite.continuous_linearMap ℝ ℝ f).comp continuous_subtype_val) _
end qr
def q9:qr (Fin 2) ≃ₜ unitInterval where
  toFun x:=⟨x 1,qr.zero_le x 1,qr.le_one x 1⟩
  invFun x:=⟨![1 - x,x],Fin.forall_fin_two.2 ⟨sub_nonneg.2 x.prop.2,x.prop.1⟩,by simp⟩
  left_inv x:=Subtype.ext <| funext <| Fin.forall_fin_two.2 <| by
    change 1 - x.val 1 = x.val 0∧x.val 1 = x.val 1
    simp [← (show x.val 0 + x.val 1 = 1 by simpa using x.prop.2)]
  continuous_toFun:=.subtype_mk ((continuous_apply 1).comp continuous_subtype_val) _
  continuous_invFun:=.subtype_mk (continuous_pi <| Fin.forall_fin_two.2
    ⟨continuous_const.sub continuous_subtype_val,continuous_subtype_val⟩) _
@[simp] lemma vV:q9 (qr.vertex 0) = 0:=rfl
@[simp] lemma xA:q9 (qr.vertex 1) = 1:=rfl
end OAI.AlgebraicTopology.zL
end
end
section
namespace OAI
open OAI.AlgebraicTopology.zL
section
noncomputable section
namespace AlgebraicTopology.q6
open Set Function Topology TopologicalSpace q3 Part qb
universe u v w w'
variable {k:Type u} [CommRing k]
variable {X:Type v} {Y:Type w} {Z:Type w'} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {n m l:ℕ}
abbrev Δ (n):=↥(qr (Fin n))
abbrev Simplex (X:Type*) [TopologicalSpace X] (n:ℕ):=C(Δ n,X)
abbrev vertex:Fin n → Δ n:=qr.vertex
def lift (f:Fin n → Fin m):Simplex (Δ m) n:=⟨qr.map f,qr.continuous_map _⟩
lemma Zg (f:Fin n → Fin m) (i):lift f (vertex i) = vertex (f i) :=
    qr.map_vertex _ _
lemma lift_comp (f:Fin n → Fin m) (g:Fin m → Fin l):(lift g).comp (lift f) = lift
    (g ∘ f):=ContinuousMap.ext fun x => qr.map_comp_apply _ _ x
abbrev qz (i:Fin (n+1)):=lift i.succAbove
abbrev vr (X:Type v) [TopologicalSpace X]:qb.{v} where
  C:=Simplex X
  face i x:=x.comp (qz i)
  face_comm i j x:=by
    change (x.comp (lift _)).comp (lift _) = (x.comp (lift _)).comp (lift _)
    rw [ContinuousMap.comp_assoc,lift_comp,ContinuousMap.comp_assoc,lift_comp]; congr 2; funext w; exact Fin.succAbove_succAbove_succAbove_predAbove ..
abbrev chain (k:Type u) [CommRing k] (X:Type v) [TopologicalSpace X]:=(vr X).chain k
abbrev q7 (k:Type u) [CommRing k] (X:Type v) [TopologicalSpace X] (n:ℕ) :=
    (chain k X).M n
abbrev jV (k:Type u) [CommRing k] (X:Type v) [TopologicalSpace X] (n:ℕ) :=
    (chain k X).H n
abbrev basis (x:Simplex X n):q7 k X n:=qb.qn x
lemma zj (x:Simplex X (n+1)):(chain k X).d (basis x) = ∑ i:Fin (n+1),
    (-1:k) ^ (i:ℕ)•basis (x.comp (qz i)):=kp _
variable {R:Type w} [AddCommGroup R] [Module k R]
abbrev qF (f:Simplex X n → R):q7 k X n →ₗ[k] R :=
    qb.qF f
lemma qM (f:Simplex X n → R) (x:Simplex X n) :
    (qF f:q7 k X n →ₗ[k] R) (basis x)=f x:=wR ..
lemma qX {f g:q7 k X n →ₗ[k] R}
    (h:∀ x:Simplex X n,f (basis x)=g (basis x)):f=g:=w0 h
variable (f:C(X,Y))
def q8:(chain k X).Hom (chain k Y) :=
  qb.map (fun _ _ (x:Simplex X _) => ContinuousMap.comp_assoc f x _) (f:=fun _ x => f.comp x)
theorem map_basis (x:Simplex X n):(q8 (k:=k) f).f (basis x) = basis
    (f.comp x):=by change qF (fun y => (basis (f.comp y):q7 k Y n)) (basis x) = _; rw [qM]
lemma map_id:q8 (k:=k)
    (ContinuousMap.id X) = Hom.id _:=by apply Hom.ext; intro n; apply LinearMap.congr_fun (qX ?_); intro x; rw [map_basis]; rfl
lemma map_comp (g:C(Y,Z)):(q8 f (k:=k)).compose (q8 g) = q8
    (g.comp f):=by
  apply Hom.ext; intro n; apply LinearMap.congr_fun (qX ?_); intro x; change (q8 g).f ((q8 f).f _) = _; rw [map_basis,map_basis,map_basis,ContinuousMap.comp_assoc]
instance:Inhabited (Simplex X 0):=⟨⟨isEmptyElim,(by fun_prop)⟩⟩
instance:Subsingleton (Simplex X 0):=⟨fun _ _ => ContinuousMap.ext fun x => isEmptyElim x⟩
end AlgebraicTopology.q6
end
end
end OAI
end
section
namespace OAI
open OAI.AlgebraicTopology.zL
section
noncomputable section
namespace AlgebraicTopology.q6
open Function Set Topology TopologicalSpace q3 qb qb.Tuple
universe u v w w'
variable {k:Type u} [CommRing k]
variable {X:Type v} {Y:Type w} {Z:Type w'} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {n m:ℕ}
structure qj (X:Type v) [TopologicalSpace X] where
  κ:∀ {n},(Fin n → X) → Simplex X n
  map_vertex:∀ {n} (a) (i:Fin n),κ a (vertex i) = a i
  map_face:∀ {n} a (i:Fin (n+1)),(κ a).comp (qz i) = κ (zR i a)
  const:∀ {n} (x:X) (w:Δ n),κ (fun _ => x) w = x
namespace qj
variable (A:qj X) (B:qj Y)
def j7 (f:X → Y):=∀ n (a:Fin n → X) w,f (A.κ a w) = B.κ (f ∘ a) w
def realize:(complex k X).Hom (chain k X):=qb.map (f:=fun _ => A.κ) (fun _ i x => A.map_face x i)
lemma w2 (a:Fin n → X):A.realize.f (Tuple.generator a) =
    (basis (A.κ a):q7 k X n):=by
  change qb.qF (A:=Tuple X) (fun a => (basis (A.κ a):q7 k X n)) (Tuple.generator a) = _
  exact wR ..
variable {A B}
lemma xh {f:C(X,Y)} (p:j7 A B f) (x:(complex k X).M n):(q8 f).f
    (A.realize.f x) = B.realize.f ((push f).f x):=by
  refine DFunLike.congr_fun (show (q8 f).f ∘ₗ A.realize.f=B.realize.f ∘ₗ (push f).f (n:=n) (k:=k) from ?_) x
  apply Tuple.zh; intro a
  rw [LinearMap.comp_apply,LinearMap.comp_apply,w2,map_basis,wu,w2]
  exact congrArg _ (ContinuousMap.ext (p n a))
variable (A B)
def prod:qj (X × Y) where
  κ a:=(A.κ (Prod.fst ∘ a)).prodMk (B.κ (Prod.snd ∘ a))
  map_vertex a i:=Prod.ext (A.map_vertex _ i) (B.map_vertex _ i)
  map_face a i:=by ext t:1; apply Prod.ext; exacts [DFunLike.congr_fun (A.map_face _ i) t,DFunLike.congr_fun (B.map_face _ i) t]
  const x w:=Prod.ext (A.const _ _) (B.const _ _)
lemma j7.prod {μ:qj Z} {f:X → Y} (p:j7 A B f):j7
    (μ.prod A) (μ.prod B) (Prod.map _root_.id f) :=
  fun n a w => Prod.ext rfl (p n (Prod.snd ∘ a) w)
lemma embed (x:X):j7 B (A.prod B) (fun y => (x,y)) :=
  fun _ _ w => Prod.ext (A.const x w).symm rfl
section Convex
variable {E:Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] {U:Set E}
open LinearMap
nonrec def linearCombination (a:Fin n→ U):(Fin n→ℝ) →ₗ[ℝ] E:=∑ i:Fin n,(LinearMap.proj i).smulRight (a i).val
lemma linearCombination_apply (a:Fin n → U) (x:Fin n → ℝ) :
    linearCombination a x =∑ i,x i•(a i).val:=by simp [linearCombination,LinearMap.sum_apply]
lemma zA (a:Fin n → U) (i):linearCombination a (vertex i).1 =
    (a i).1:=by change linearCombination a (Pi.single i 1) = _; simp [linearCombination_apply,Pi.single_apply]
lemma yk {f g:(Fin n → ℝ) →ₗ[ℝ] E}
    (w:∀ i:Fin n,f (vertex i).val=g (vertex i).val):f=g:=by
 apply LinearMap.pi_ext; intro i r
 rw [show Pi.single i r = r•(vertex i).val by change Pi.single i r = r•Pi.single i (1:ℝ); ext j; by_cases h:i = j <;> simp_all,map_smul,map_smul,w]
lemma y4 (a:Fin n → U) (f:Fin m → Fin n):linearCombination
    (a ∘ f)=linearCombination a ∘ₗ FunOnFinite.linearMap ℝ ℝ f:=by
  apply yk; intro i; rw [zA]; change (a (f i)).val = linearCombination a (lift f (vertex i)).val; rw [Zg,zA]
def wg (h:Convex ℝ U):qj (↥U) where
  κ a:={
    toFun:=fun w => ⟨linearCombination a w.val,(linearCombination_apply a _).symm ▸ h.sum_mem (fun i _ => w.property.1 i) w.property.2 (fun i _ => (a i).property)⟩
    continuous_toFun:=by
      apply Continuous.subtype_mk
      simp_rw [linearCombination_apply]; exact continuous_finsetSum _ (fun i _ => ((continuous_apply i).comp continuous_subtype_val).smul continuous_const) }
  map_vertex a i:=Subtype.ext (zA a i)
  map_face a i:=ContinuousMap.ext (fun x => Subtype.ext (LinearMap.congr_fun (y4 a i.succAbove).symm x.val))
  const x w:=Subtype.ext (show linearCombination (fun _ => x) w.val = x.1 by rw [linearCombination_apply,← Finset.sum_smul,w.property.2,one_smul])
lemma va (h:Convex ℝ U) (a:Fin n → U) (w:Δ n) :
    ((wg h).κ a w).1 = linearCombination a w.val:=rfl
end Convex
def standard (n):qj (Δ n):=wg (kQ ..)
lemma vw:(standard n).κ vertex = ContinuousMap.id _:=by
  have q:linearCombination (U:=qr (Fin n)) vertex=LinearMap.id:=yk fun i => zA _ i
  apply ContinuousMap.ext; intro t; apply Subtype.ext; change linearCombination vertex t.1 = t.val; rw [q]; rfl
lemma j1:(realize (standard n) (k:=k)).f (Tuple.generator vertex) = basis
    (ContinuousMap.id _):=by rw [w2,vw]
abbrev Associative (A:qj X):=∀ n (a:Fin n → X),j7 (standard n) A (A.κ a)
lemma x3 {E:Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] {U:Set E}
    (h:Convex ℝ U):Associative (wg h):=by
 intro n a m b w
 let c:=((wg h).κ a ∘ b)
 have q:linearCombination c=linearCombination a ∘ₗ linearCombination b:=by
   apply yk; intro i; rw [zA,LinearMap.comp_apply,zA]; rfl
 apply Subtype.ext; change linearCombination a (linearCombination b w.1) = linearCombination c w.1; rw [q]; rfl
lemma zB:Associative (standard n):=x3 _
def cylinder:qj unitInterval:=wg (convex_Icc (𝕜:=ℝ) 0 1)
end qj
end AlgebraicTopology.q6
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
namespace AlgebraicTopology.qb.Tuple
open Function q3
universe u v w w' v'
variable {k:Type u} [CommRing k] {X:Type v} {Y:Type w} {X':Type v'} {Y':Type w'} {n:ℕ}
variable (f g:(complex k X).Hom (complex k Y)) (s:∀ n,(Fin (n+1) → X) → Y)
namespace Fill
def qP:∀ n,(complex k X).M n →ₗ[k] (complex k Y).M (n+1)
 | 0 => 0
 | n+1 => jh fun a => cone (s n a) (f.f (generator a) -g.f (generator a) -qP n ((complex k X).d (generator a)))
lemma k2 (a:Fin (n+1) → X):qP f g s (n+1) (generator a) =
 cone (s n a) (f.f (generator a)-g.f (generator a)-qP f g s n ((complex k X).d (generator a))):=by rw [qP,k1]
variable (P:f.f (n:=0) = g.f)
include P
lemma zQ (x:(complex k X).M 0):f.f x - g.f x = (complex k Y).d
    (qP f g s 0 x):=by rw [P,sub_self,qP,LinearMap.zero_apply,map_zero]
lemma w1 (x:(complex k X).M (n+1)):f.f x-g.f x = (complex k Y).d
    (qP f g s (n+1) x)+qP f g s n ((complex k X).d x):=by
 induction n with
 | zero =>
   refine DFunLike.congr_fun (show f.f-g.f=(complex k Y).d ∘ₗ qP f g s 1+(qP f g s 0) ∘ₗ (complex k X).d from ?_) x
   apply zh; intro a; simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.sub_apply,k2]
   rw [wV,sub_add_cancel]; apply (Cycle.qG _).2
   rw [map_sub,map_sub,f.comm,g.comm,zQ f g s P,sub_self]
 | succ n ih =>
   refine DFunLike.congr_fun (show f.f-g.f=(complex k Y).d ∘ₗ qP f g s (n+1+1)+(qP f g s (n+1)) ∘ₗ (complex k X).d from ?_) x
   apply zh; intro a; simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.sub_apply]
   rw [k2,wV,sub_add_cancel]; apply (Cycle.qG _).2
   rw [map_sub,map_sub,f.comm,g.comm,ih,(complex k X).sq,map_zero,add_zero,sub_self]
def vE:z5 f g :=
    ⟨qP f g s _,zQ f g s P,w1 f g s P⟩
omit P
variable (F G:(complex k X').Hom (complex k Y')) (t:∀ n,(Fin (n+1) → X') → Y')
 (p:X → X') (q:Y → Y')
lemma wA (W:∀ n a,t n (p ∘ a) = q (s n a))
 (a:f.compose (push q) = (push p).compose F) (b:g.compose (push q) = (push p).compose G) (x:(complex k X).M n) :
   (push q).f (qP f g s n x) = qP F G t n ((push p).f x):=by
 induction n with
 | zero => rw [qP,qP,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
 | succ n ih =>
   refine DFunLike.congr_fun (show (push q).f ∘ₗ qP f g s (n+1)=qP F G t (n+1) ∘ₗ (push p).f from ?_) x
   apply zh; intro d
   rw [LinearMap.comp_apply,LinearMap.comp_apply,wu,k2,k2,W,Qs]
   apply congrArg; rw [map_sub,map_sub,ih]
   refine congrArg₂ (· - ·) (congrArg₂ (·-·) ?_ ?_) ?_
   · refine (show (push q).f (f.f (generator d)) = F.f ((push p).f (generator d)) from congrArg (fun L => q3.Hom.f L (generator d)) a).trans (congrArg _ (wu ..))
   · refine (show (push q).f (g.f (generator d)) = G.f ((push p).f (generator d)) from congrArg (fun L => q3.Hom.f L (generator d)) b).trans (congrArg _ (wu ..))
   rw [← wu,(push p).comm]
end Fill
end AlgebraicTopology.qb.Tuple
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
namespace AlgebraicTopology.q6
open ContinuousMap (Homotopic Homotopy)
open Set Function Topology TopologicalSpace q3 qb qb.Tuple qj
open scoped unitInterval
universe u v w w'
variable {k:Type u} [CommRing k]
variable {X:Type v} {Y:Type w} {Z:Type w'} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {n:ℕ}
lemma pushforward_comp (f:C(X,Y)) (g:C(Y,Z)) (x:q7 k X n):(q8 g).f
    ((q8 f).f x) = (q8 (g.comp f)).f x :=
    congrArg (fun s => q3.Hom.f s x) (map_comp f g)
def zF (f:C(X,Y)):C(I × X,I × Y):=(ContinuousMap.id I).prodMap f
def zm (t:I):C(X,I × X):=(ContinuousMap.const X t).prodMk (ContinuousMap.id _)
lemma xF (f:C(X,Y)) (g:C(Y,Z)):(zF g).comp
    (zF f) = zF (g.comp f):=rfl
lemma wF (f:C(X,Y)) (t:I) (x:q7 k X n) :
    (q8 (zm t)).f ((q8 f).f x) = (q8 (zF f)).f
    ((q8 (zm t)).f x) :=
    (pushforward_comp f (zm t) x).trans (pushforward_comp (zm t) (zF f) x).symm
variable (k X)
abbrev zG (t:I):(complex k X).Hom (complex k (I × X)):=push (zm t (X:=X))
def zb:z5 (zG k X 1) (zG k X 0) :=
 Fill.vE _ _ (fun _ x => (0,x 0)) (by
   apply Tuple.zh; intro x; dsimp only [zG]; rw [wu,wu]; exact congrArg _ (Subsingleton.elim ..))
variable {k X}
lemma vb (f:C(X,Y)) (x:(complex k X).M n):(push (zF f)).f
    ((zb k X).l x) = (zb k Y).l ((push f).f x):=by
  have a (t:I):(zG k X t).compose (push (zF f)) = (push f).compose (zG k Y t):=Hom.ext _ _ fun _ y => (Qr ..).trans (Qr f (zm t) y).symm
  exact Fill.wA (zG k X 1) (zG k X 0) (fun _ x => (0,x 0)) (zG k Y 1) (zG k Y 0) (fun _ x => (0,x 0)) f (zF f) (fun _ _ => rfl) (a _) (a _) _
variable (k)
def jw (n):=(qj.prod cylinder (standard n)).realize.f ((zb k (Δ n)).l (Tuple.generator vertex))
variable {k}
def kw (n:ℕ):q7 k X n →ₗ[k] q7 k (I × X) (n+1) :=
    qF (fun x => (q8 (zF x)).f (jw k n))
lemma xt (x:Simplex X n):kw n (basis x) = (q8 (zF x)).f
    (jw k n):=qM (k:=k) _ _
lemma jP (f:C(X,Y)) (x:q7 k X n):(q8 (zF f)).f
    (kw n x) = kw n ((q8 f).f x):=by
  refine DFunLike.congr_fun (show (q8 (zF f)).f ∘ₗ kw n=kw n ∘ₗ (q8 f).f (k:=k) from ?_) x
  apply qX; intro x; simp only [LinearMap.comp_apply,xt,pushforward_comp,xF,map_basis]
variable {A:qj X} (a:Associative A)
include a
lemma jQ (x:(complex k X).M n):kw n (A.realize.f x) =
    (qj.prod cylinder A).realize.f ((zb k X).l x):=by
  refine DFunLike.congr_fun (show kw n ∘ₗ A.realize.f=(qj.prod cylinder A).realize.f ∘ₗ (zb k X).l from ?_) x
  apply Tuple.zh; intro y
  rw [LinearMap.comp_apply,LinearMap.comp_apply,w2,xt,jw,
      xh (f:=zF (A.κ y)) (qj.j7.prod _ _ (a n y)),vb,wu,
      show (A.κ y) ∘ vertex = y from funext (A.map_vertex y)]
omit a
lemma ka (A:qj X) (t:I) (x:(complex k X).M n) :
    (q8 (zm t)).f (A.realize.f x) = (qj.prod cylinder A).realize.f
    ((zG k X t).f x) :=
 qj.xh (f:=zm t) (qj.embed cylinder A _) _
include a
lemma vH (x:(complex k X).M 0):(q8 (zm 1)).f
    (A.realize.f x)-(q8 (zm 0)).f (A.realize.f x) =
     (chain k (I × X)).d (kw 0 (A.realize.f x)):=by
  rw [ka A,ka A,jQ a,Hom.comm,←map_sub,(zb k X).zQ]
lemma vI (x:(complex k X).M (n+1)):(q8 (zm 1)).f
    (A.realize.f x)-(q8 (zm 0)).f (A.realize.f x) =
     (chain k (I × X)).d (kw (n+1) (A.realize.f x))+kw n ((chain k X).d (A.realize.f x)):=by
  rw [ka A,ka A,jQ a,Hom.comm,Hom.comm,jQ a,←map_sub,(zb k X).w1,map_add]
omit a
lemma Qt (x:Simplex X n):basis x = (q8 x).f
    ((standard n).realize.f (Tuple.generator vertex):q7 k _ _):=by rw [j1,map_basis,ContinuousMap.comp_id]
def cylinderHomotopy:z5 (q8 (zm 1 (X:=X)) (k:=k))
    (q8 (zm 0)):=by
  refine ⟨kw _,fun x => ?_,fun {n} x => ?_⟩
  · refine DFunLike.congr_fun (show (q8 (zm 1 (X:=X))).f-(q8 (zm 0)).f=(chain k _).d ∘ₗ kw 0 from ?_) x
    apply qX; intro x; rw [LinearMap.sub_apply,LinearMap.comp_apply,Qt x,wF,wF,← jP x,Hom.comm,← map_sub,vH zB]
  refine DFunLike.congr_fun (show (q8 (zm 1 (X:=X))).f-(q8 (zm 0)).f=(chain k _).d ∘ₗ kw (n+1)+kw n ∘ₗ (chain k _).d from ?_) x
  apply qX; intro x; rw [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,Qt x,wF,wF,← jP x,Hom.comm,Hom.comm,←jP x,←map_sub,vI zB,map_add]
theorem vJ {f g:C(X,Y)} (h:Homotopic f g) :
    (q8 f (k:=k)).homologyMap n = (q8 g).homologyMap n:=by
  obtain ⟨t⟩:=h
  have w:(q8 (zm 0)).compose (q8 (k:=k) t.toContinuousMap) = q8 f :=
    (map_comp ..).trans (congrArg _ (ContinuousMap.ext t.map_zero_left))
  have e:(q8 (zm 1)).compose (q8 (k:=k) t.toContinuousMap) = q8 g :=
    (map_comp ..).trans (congrArg _ (ContinuousMap.ext t.map_one_left))
  rw [← w,← e,Hom.homologyMap_comp,Hom.homologyMap_comp,cylinderHomotopy.xT]
lemma jr {f:C(X,Y)} {g:C(Y,X)}
    (h:Homotopic (g.comp f) (ContinuousMap.id X)) :
   (q8 g (k:=k)).homologyMap n ∘ₗ (q8 f).homologyMap n=LinearMap.id:=by rw [← Hom.homologyMap_comp,map_comp,vJ h,map_id,Hom.homologyMap_id]
lemma kb {f:C(X,Y)} {g:C(Y,X)}
    (h:Homotopic (g.comp f) (ContinuousMap.id X))
    (p:Homotopic (f.comp g) (ContinuousMap.id Y)):(q8 f (k:=k)).QuasiIso:=by
  intro n; let T:jV k X n ≃ₗ[k] jV k Y n:=LinearEquiv.ofLinearMap ((q8 (k:=k) f).homologyMap n) ((q8 g).homologyMap n) (jr p) (jr h)
  exact T.bijective
end AlgebraicTopology.q6
end
end
end OAI
end
section
namespace OAI
open OAI.AlgebraicTopology.zL
section
noncomputable section
namespace AlgebraicTopology.q6.kh
open Set Function Topology TopologicalSpace q3 qb qb.Tuple qj
universe u v w w'
variable {k:Type u} [CommRing k]
variable {X:Type v} {Y:Type w} {Z:Type w'} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {n:ℕ}
variable (A:qj X)
abbrev center:Δ (n+1):=qr.barycenter
abbrev zk (a:Fin (n+1) → X):=A.κ a center
def qD:∀ n,(complex k X).M n →ₗ[k] (complex k X).M n
 | 0 => LinearMap.id
 | n+1 => jh fun a => cone (zk A a) (qD n ((complex k X).d (Tuple.generator a)))
lemma zV (a:Fin (n+1) → X):qD A (n+1)
    (Tuple.generator a) = cone (zk A a)
    (qD A n ((complex k X).d (Tuple.generator a))):=by rw [qD,k1]
lemma xj (x:(complex k X).M (n+1)):(complex k X).d
    (qD A (n+1) x) = qD A n ((complex k X).d x):=by
 induction n with
 | zero => refine DFunLike.congr_fun (show (complex k X).d ∘ₗ qD A 1=qD A 0 ∘ₗ (complex k X).d from ?_) x; apply Tuple.zh; intro y; simp [zV,jH]
 | succ n ih =>
   refine DFunLike.congr_fun (show (complex k X).d ∘ₗ qD A (n+1+1)=qD A (n+1) ∘ₗ (complex k X).d from ?_) x
   apply Tuple.zh; intro y; rw [LinearMap.comp_apply,LinearMap.comp_apply,zV,wV]; apply (Cycle.qG _).mpr; rw [ih,(complex k X).sq,map_zero]
def zc:Hom (complex k X) (complex k X):=⟨qD A _,xj A⟩
def zb:z5 (Hom.id _) (zc A (k:=k)) :=
    Fill.vE (Hom.id _) (zc A) (fun _ => zk A) (by simp [zc,qD,q3.Hom.id])
variable (B:qj Y) {f:X → Y} (h:j7 A B f)
include h
lemma ji (x:(complex k X).M n):(push f).f
    (qD A n x) = qD B n ((push f).f x):=by
 induction n with
 | zero => rw [qD,qD]; rfl
 | succ n ih =>
   refine DFunLike.congr_fun (show (push f).f ∘ₗ qD A (k:=k) (n+1)=qD B (n+1) ∘ₗ (push f).f from ?_) x
   apply Tuple.zh; intro x; rw [LinearMap.comp_apply,LinearMap.comp_apply,zV,Qs,ih,←(push f).comm,wu,zV,show f (zk A x) = zk B _ from h (n+1) x _]
lemma yl:(zc (k:=k) A).compose (push f) =
    (push f).compose (zc B):=Hom.ext _ _ fun _ x => ji A B h x
lemma jj (x:(complex k X).M n):(push f).f
    ((zc A).f x) = (zc B).f ((push f).f x):=ji A B h x
lemma x4 (x:(complex k X).M n):(push f).f ((zb A).l x) =
    (zb B).l ((push f).f x) :=
 Fill.wA (Hom.id _) (zc A) (fun _ => zk A) (Hom.id _) (zc B) (fun _ => zk B) f f (fun n a => (h (n+1) a _).symm) (Hom.ext _ _ fun _ _ => rfl) (yl A B h) _
end AlgebraicTopology.q6.kh
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
namespace AlgebraicTopology.q6
open Set Function Topology TopologicalSpace q3 Subcomplex qb
universe u v w w'
variable {k:Type u} [CommRing k]
variable {X:Type v} {Y:Type w} {Z:Type w'} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A B A':Set X} {D:Set Y}
variable {n m:ℕ}
def ym (A:Set X) (x:Simplex X n):=∀ v,x v∈A
lemma Zh {x:Simplex X n} (p:ym A x) (y:Simplex (Δ n) m):ym A (x.comp y):=fun v => p (y v)
def q5 (k:Type u) [CommRing k] (A:Set X):Subcomplex (chain k X) :=
  qb.xr (fun _ => {x | ym A x}) (fun _ _ _ h => Zh h _)
abbrev qk (A:Set X) (x:q7 k X n):=x∈(q5 k A).S
variable {x y:q7 k X n}
lemma qY (A:Set X) (x:q7 k X n):qk A x ↔ ∀ σ ∈
    (x:(vr X).yj k n).support,ym A σ:=Zf ..
lemma wE (x:q7 k X n):qk Set.univ x :=
    (qY ..).mpr fun _ _ _ => mem_univ _
lemma contained (w:A⊆B):z7 (q5 k A) (q5 k B):=fun _ => qb.mono _ _ (fun _ h v => w (h v))
lemma meet:q5 k (A ∩ B) = (q5 k A).inter (q5 k B):=by
  apply q3.Subcomplex.ext; intro n
  ext x:1
  change qk _ x ↔ qk _ x∧qk _ x
  exact ⟨fun h => ⟨contained inter_subset_left n h,contained inter_subset_right n h⟩,fun ⟨h,w⟩ =>
    (qY ..).mpr fun y hy v => ⟨(qY ..).mp h y hy v,(qY ..).mp w y hy v⟩⟩
lemma supported_inter:qk A x → qk B x → qk (A ∩ B) x:=by
  intro h w; rw [qk,meet]; exact ⟨h,w⟩
lemma qk.basis {u:Simplex X n} (p:ym A u):qk (k:=k) A (basis u) :=
    zo _ p
lemma qk.mono (p:qk A x) (w:A⊆B):qk B x:=contained w n p
lemma qk.add (p:qk A x) (w:qk A y):qk A (x+y) :=
    (q5 k A).S.add_mem p w
lemma qk.sub (p:qk A x) (w:qk A y):qk A (x-y) :=
    (q5 k A).S.sub_mem p w
lemma qk.zero:qk A (0:q7 k X n):=(q5 k A).S.zero_mem
lemma qk.δ {x:q7 k X (n+1)} (p:qk A x):qk A
    ((chain k X).d x):=(q5 k A).d_mem p
lemma j6 (x:q7 k X 0):qk A x :=
    (qY ..).mpr fun _ _ v => isEmptyElim v
lemma je (x:q7 k X (n+1)):qk ∅ x ↔ x = 0:=by
  refine ⟨fun p => ?_,fun h => h.symm ▸ qk.zero⟩
  apply Finsupp.support_eq_empty.mp
  apply Finset.eq_empty_iff_forall_notMem.mpr; intro z hz
  exact (qY ..).mp p z hz (vertex 0)
variable (A)
lemma w3 {L:Submodule k (q7 k X n)}
    (h:∀ x,ym A x → basis x∈L):(q5 k A).S≤ L:=y3 (k:=k) _ h
variable {A}
variable (f:C(X,Y))
lemma jC (x:q7 k X n):qk (Set.range f) ((q8 f).f x):=by
  apply kL (f:=(q8 (k:=k) f).f) (L:=(q5 k (Set.range f)).S) ?_ x
  intro x; change qk _ ((q8 f).f (basis x):q7 k Y n); rw [map_basis]; exact qk.basis fun _ => mem_range_self _
lemma xU (w:MapsTo f A D):za (q5 k A) (q5 k D)
    (q8 f):=by
  intro n; apply w3 A; intro x hx; rw [Submodule.mem_comap,map_basis]; exact qk.basis fun v => w (hx v)
def subtypeMap (A:Set X):C(A,X):=⟨Subtype.val,continuous_subtype_val⟩
lemma jD (w:IsEmbedding f):LinearMap.range
    ((q8 f).f:q7 k X n →ₗ[k] q7 k Y n) =
    (q5 k (Set.range f)).S:=by
  refine le_antisymm ?_ (w3 _ ?_)
  · rintro _ ⟨x,rfl⟩; exact jC _ x
  intro y hy
  choose a ha using hy
  have hb:Continuous a:=w.continuous_iff.mpr (by rw [show (f ∘ a) = (y:Δ n → Y) from funext ha]; exact y.continuous)
  refine ⟨basis (show Simplex X n from ⟨a,hb⟩),?_⟩
  rw [map_basis]; exact congrArg _ (ContinuousMap.ext ha)
lemma kr (F:Function.Injective f):Function.Injective
    ((q8 f).f:q7 k X n →ₗ[k] q7 k Y n):=by
  let l:q7 k X n →ₗ[k] q7 k Y n:=Finsupp.lmapDomain k k (fun x:Simplex X n => f.comp x)
  have hl:l = (q8 f).f:=qX fun x => by
    rw [map_basis]; apply Finsupp.mapDomain_single (b:=(1:k))
  rw [←hl]
  exact Finsupp.mapDomain_injective (f:=fun x:Simplex X n => f.comp x) (fun _ _ h => ContinuousMap.ext fun t => F (DFunLike.congr_fun h t))
lemma wx (A:Set X):LinearMap.range
    ((q8 (subtypeMap A)).f:q7 k A n →ₗ[k] q7 k X n)=(q5 k A).S:=by
  rw [jD (k:=k) _ IsEmbedding.subtypeVal,show Set.range (subtypeMap A) = A from Subtype.range_val]
variable (A)
def jW:Hom (chain k A) (q5 k A).complex :=
  ⟨((q8 (subtypeMap A)).f).codRestrict _ fun x => by rw [← wx]; exact LinearMap.mem_range_self _ _,
    fun x => Subtype.ext ((q8 _).comm x)⟩
lemma vc:∀ n,Bijective (@(jW (k:=k) A).f n):=by
  intro n; refine ⟨fun x y h => kr _ (show Injective (subtypeMap A) from Subtype.val_injective) ?_,fun y => ?_⟩
  · exact congrArg Subtype.val h
  have h:=show y.1∈LinearMap.range ((q8 (subtypeMap A)).f:q7 k A n →ₗ[k] q7 k X n) from (wx A).ge y.2; obtain ⟨x,hx⟩:=h; exact ⟨x,Subtype.ext hx⟩
lemma w7:(jW A (k:=k)).QuasiIso :=
    Hom.zz _ (vc _)
lemma xG:ShortExact (q8 (k:=k) (subtypeMap A))
    (q5 k A).quotientMap:=by
  refine ⟨fun n => kr _ (show Injective (subtypeMap A) from Subtype.val_injective),(q5 k A).shortExact.surj,fun n x => ?_⟩
  rw [(q5 k A).jB,← wx]; exact Iff.rfl
end AlgebraicTopology.q6
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
namespace AlgebraicTopology.q6.kh
open Set Function Topology TopologicalSpace q3 q3.Subcomplex qb qb.Tuple qj
universe u v w w'
variable {k:Type u} [CommRing k]
variable {X:Type v} {Y:Type w} {Z:Type w'} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {n m:ℕ}
section
variable (y:q7 k (Δ n) m)
def zx:q7 k X n →ₗ[k] q7 k X m :=
    qF (fun x => (q8 x).f y)
lemma wL (x:Simplex X n):zx y (basis x) =
    (q8 x).f y:=qM _ _
lemma kV (f:C(X,Y)) (x:q7 k X n):(q8 f).f
    (zx y x) = zx y ((q8 f).f x):=by
 refine DFunLike.congr_fun (show (q8 f).f ∘ₗ zx y=zx y ∘ₗ (q8 f).f from ?_) x
 apply qX; intro x; simp only [LinearMap.comp_apply,wL,map_basis,pushforward_comp]
lemma k8 (S:Set X):(q5 k S).S (n:=n) ≤
    ((q5 k S).S).comap (zx y):=by
 apply w3 S; intro x hx; rw [Submodule.mem_comap,wL]; apply (jC x y).mono
 rintro _ ⟨x,rfl⟩; exact hx _
end
variable (k)
def kl (n):q7 k (Δ n) n :=
    (standard n).realize.f ((zc (standard n)).f (Tuple.generator vertex))
def kR (n):q7 k (Δ n) (n+1) :=
    (standard n).realize.f ((zb (standard n)).l (Tuple.generator vertex))
variable {k}
def w8 (n):q7 k X n →ₗ[k] q7 k X n :=
    zx (kl k n)
def zS (n):q7 k X n →ₗ[k] q7 k X (n+1) :=
    zx (kR k n)
lemma kc (f:C(X,Y)) (x:q7 k X n):(q8 f).f
    (w8 n x) = w8 n ((q8 f).f x):=kV ..
lemma wA (f:C(X,Y)) (x:q7 k X n):(q8 f).f
    (zS n x) = zS n ((q8 f).f x):=kV ..
variable {A:qj X} (s:Associative A)
include s
lemma wI (x:(complex k X).M n):w8 n (A.realize.f x) = A.realize.f
    ((zc A).f x):=by
 refine DFunLike.congr_fun (show w8 n ∘ₗ A.realize.f=A.realize.f ∘ₗ (zc A (k:=k)).f from ?_) x
 apply Tuple.zh; intro a; rw [LinearMap.comp_apply,LinearMap.comp_apply,w2,w8,wL,kl,xh (f:=A.κ a) (s n a),jj _ _ (s n a),wu,show (A.κ a) ∘ vertex = a from funext (A.map_vertex a)]
lemma j2 (x:(complex k X).M n):zS n (A.realize.f x) = A.realize.f
    ((zb A).l x):=by
 refine DFunLike.congr_fun (show zS n ∘ₗ A.realize.f=A.realize.f ∘ₗ (zb A (k:=k)).l from ?_) x
 apply Tuple.zh; intro a; rw [LinearMap.comp_apply,LinearMap.comp_apply,w2,zS,wL,kR,xh (f:=A.κ a) (s n a),x4 _ _ (s n a),wu,show (A.κ a) ∘ vertex = a from funext (A.map_vertex a)]
omit s
lemma km (x:Simplex X n):basis x = (q8 x).f
    ((standard n).realize.f (Tuple.generator vertex):q7 k _ _):=by rw [j1,map_basis,ContinuousMap.comp_id]
def zW:Hom (chain k X) (chain k X):=by
 refine ⟨w8 _,fun {n} x => DFunLike.congr_fun (show (chain k X).d ∘ₗ w8 (n+1)=w8 n ∘ₗ (chain k X).d from ?_) x⟩
 apply qX; intro x
 rw [LinearMap.comp_apply,LinearMap.comp_apply,km x,← kc,Hom.comm,Hom.comm,← kc,Hom.comm,wI zB,wI zB,Hom.comm,Hom.comm]
include s
lemma yO (x:(complex k X).M 0):A.realize.f x-w8 0
    (A.realize.f x) = (chain k X).d (zS 0 (A.realize.f x)):=by
 rw [wI s,j2 s,Hom.comm,← map_sub]; exact congrArg (fun z => A.realize.f z) ((zb A).zQ x)
lemma yP (x:(complex k X).M (n+1)):A.realize.f x-w8 (n+1)
    (A.realize.f x) = (chain k X).d (zS (n+1) (A.realize.f x))+zS n
    ((chain k X).d (A.realize.f x)):=by
 rw [wI s,j2 s,Hom.comm,Hom.comm,j2 s,← map_sub,←map_add]; exact congrArg (fun z => A.realize.f z) ((zb A).w1 x)
omit s
def zK:z5 (Hom.id (chain k X)) zW:=by
 refine ⟨zS _,fun x => DFunLike.congr_fun (show LinearMap.id-w8 0=(chain k X).d ∘ₗ zS 0 from ?_) x,
                 fun {n} x => DFunLike.congr_fun (show LinearMap.id-w8 (n+1)=(chain k X).d ∘ₗ zS (n+1)+zS n ∘ₗ (chain k X).d from ?_) x⟩
 · apply qX; intro x; rw [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,km x,←kc,←wA,Hom.comm,← map_sub,yO zB]
 apply qX; intro x; rw [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,
   km x,←kc,←wA,Hom.comm,Hom.comm,←wA,← map_sub,yP zB,map_add]
lemma jk (A:Set X):za (q5 k A) (q5 k A) zW:=fun n => k8 (kl k n) A
lemma wM (A:Set X):z5.zZ zK (q5 k A) (q5 k A):=fun n => k8 (kR k n) A
lemma QB {A B:Subcomplex (chain k X)} (a:A.za A zW)
    (b:B.za B zW):(A.plus B).za (A.plus B) zW:=by
 rintro n x h; obtain ⟨x,hx,y,hy,rfl⟩:=(A.jv B).mp h
 rw [Submodule.mem_comap,map_add]; exact (A.jv B).mpr ⟨_,a n hx,_,b n hy,rfl⟩
lemma yQ {A B:Subcomplex (chain k X)}
    (a:zK.zZ A A)
    (b:zK.zZ B B):zK.zZ
    (A.plus B) (A.plus B):=by
 rintro n x h; obtain ⟨x,hx,y,hy,rfl⟩:=(A.jv B).mp h
 rw [Submodule.mem_comap,map_add]; exact (A.jv B).mpr ⟨_,a n hx,_,b n hy,rfl⟩
def qC:ℕ → Hom (chain k X) (chain k X)
  | 0 => Hom.id _
  | t+1 => (qC t).compose zW
lemma yw (x:q7 k X n) (t) :
    (qC (t+1)).f x = w8 n
    ((qC t).f x):=by rw [qC]; rfl
lemma jI {A:Subcomplex (chain k X)} (a:A.za A zW)
    (t):za A A (qC t):=by
 induction t with | zero => rw [qC]; exact fun n _ hx => hx | succ t ih => rw [qC]; exact za.comp ih a
def zl:∀ t,z5 (Hom.id _) (qC (k:=k) (X:=X) t)
 | 0 => by rw [qC]; exact ⟨0,fun x => by rw [LinearMap.zero_apply,map_zero,sub_self],fun x => by rw [LinearMap.zero_apply,LinearMap.zero_apply,map_zero,add_zero,sub_self]⟩
 | t+1 => (zl t).trans (by rw [qC]; exact z5.pre (g:=zW) zK (qC t))
end AlgebraicTopology.q6.kh
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
namespace AlgebraicTopology.q6.kh
open Set Function Topology TopologicalSpace Metric q3 qb qb.Tuple qj
open scoped unitInterval Convex
universe u v
variable {k:Type u} [CommRing k]
variable {X:Type v} {n:ℕ}
variable {P Q:Set (Fin n → X)}
lemma kW {p:X} {R:Set (Fin (n+1) → X)} (h:∀ x∈P,Fin.cons p x∈R) :
    carrier (A:=Tuple X) (k:=k) P≤(carrier (A:=Tuple X) R).comap (cone p) :=
 wT _ _ _ fun x hx => by change cone p (Tuple.generator x)∈_; rw [v9]; exact zo _ (h x hx)
variable {E:Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] {S S':Set E} (H:Convex ℝ S)
abbrev wm (S':Set E) (a:Fin n → S):=∀ i,(a i).1∈S'
abbrev wv (r:ℝ) (a:Fin n → S):=∀ i j,dist (a i) (a j)≤ r
lemma jX (w:Convex ℝ S') {a:Fin n → S} (h:wm S' a)
    (v:Δ n):((wg H).κ a v).val∈S':=by
 rw [va,linearCombination_apply]; exact w.sum_mem (fun i _ => v.2.1 i) v.2.2 fun i _ => h i
lemma j8 {a:Fin n → S} {r:ℝ} (x:S) (h:∀ i,dist x (a i)≤ r)
    (v:Δ n):dist x ((wg H).κ a v)≤ r:=by
 rw [dist_comm]; exact jX H (convex_closedBall x.1 r) (fun i => ((dist_comm _ _).le.trans (h i):dist (a i) x≤ r)) v
lemma yR {a:Fin n → S} {r:ℝ} (h:wv r a) (v w:Δ n):dist
    ((wg H).κ a v) ((wg H).κ a w)≤ r:=j8 H _
  (fun i => (dist_comm _ _).le.trans (j8 H _ (h i) _)) _
lemma jx {a:Fin n → S} (w:Convex ℝ S')
    (h:wm S' a):qD (wg H) n (Tuple.generator a)∈carrier
    (A:=Tuple S) (k:=k) {a | wm S' a}:=by
 induction n with
 | zero => rw [qD,LinearMap.id_apply]; exact zo _ h
 | succ n ih =>
   rw [zV,Tuple.zj,map_sum,map_sum]; simp_rw [map_smul]
   refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
   have W:wm S' (zR i a):=fun j => h (i.succAbove j)
   refine kW (p:=zk _ a) ?_ (ih W)
   intro x hx j; refine Fin.cases ?_ (fun j => ?_) j
   · rw [Fin.cons_zero]; exact jX H w h _
   rw [Fin.cons_succ]; exact hx j
def zt:ℕ → ℝ | 0 => 0 | n+1 => n / (n+1:ℝ)
lemma kZ (n) : 0 ≤ zt n := by cases n with | zero => rw [zt] | succ n => rw [zt]; positivity
lemma Z3 (n) : zt n<1 := by cases n with
 | zero => simp [zt]
 | succ n => rw [zt]; apply (div_lt_one (by positivity)).mpr; linarith
lemma Z4 (n):zt n≤ zt (n+1):=by
 cases n with
 | zero => exact kZ _
 | succ n => rw [zt,zt]; push_cast; apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr; nlinarith
lemma barycenter_apply (i:Fin (n+1)):(center).val i =
    (n+1:ℝ)⁻¹:=by simp [center,zL.qr.barycenter]
lemma x5 {a:Fin (n+1) → S} {r:ℝ} (h:wv r a) (i):dist
    (zk (wg H) a) (a i)≤ zt (n+1)*r:=by
 change dist ((zk _ a).val:E) (a i).1≤ _
 rw [zk,va,linearCombination_apply,dist_eq_norm]
 let g (j:Fin (n+1)):=center.val j•((a j).1-(a i).1)
 have gi:g i = 0:=by simp [g]
 have gc:(a i).1 =∑ j,center.val j•(a i).1:=(by rw [← Finset.sum_smul,center.property.2,one_smul]:_ = ∑ j:Fin (n+1),center.val j•(a i).1)
 have W:∑ j:Fin (n+1),center.val j•(a j).1-(a i).1 =∑ j:Fin (n+1),g j:=by
   simp_rw [g,smul_sub,Finset.sum_sub_distrib]; rw [← gc]
 rw [W,←Finset.sum_erase_add _ g (Finset.mem_univ i),gi,add_zero]
 let c:=(n+1:ℝ)
 have e (j:Fin (n+1)):‖g j‖≤ c⁻¹ * r:=by
    have d:=h j i
    dsimp only [g]; rw [barycenter_apply,norm_smul,Real.norm_of_nonneg (by positivity)]; apply mul_le_mul_of_nonneg_left _ (by positivity); rw [← dist_eq_norm]; exact d
 calc
   _≤∑ j∈Finset.univ.erase i,c⁻¹ * r:=norm_sum_le_of_le _ fun j _ => e j
   _ = zt (n+1)*r:=by rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]; simp [zt,c,div_eq_mul_inv,mul_assoc]
lemma y5 {a:Fin n → S} {r:ℝ} (v:0≤ r) (h:wv r a) :
    qD (wg H) n (Tuple.generator a)∈carrier (A:=Tuple S) (k:=k)
    {a | wv (zt n*r) a}:=by
 induction n with
 | zero => rw [qD,LinearMap.id_apply]; exact zo _ (fun i => Fin.elim0 i)
 | succ n ih =>
   rw [zV,Tuple.zj,map_sum,map_sum]; simp_rw [map_smul]
   refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
   let b:=zk (wg H) a
   let R:=zt (n+1)*r
   let B:=closedBall b.val R
   have W (i:Fin (n+1)):wm B (zR i a):=fun j => (dist_comm _ _).le.trans (x5 H h _)
   have p:wv r (zR i a):=fun j k => h (i.succAbove j) (i.succAbove k)
   have L:qD (wg H) n (Tuple.generator (zR i a))∈carrier (A:=Tuple S) (k:=k) ({a | wv (zt n*r) a} ∩ {a | wm B a}):=by
     rw [W2]; exact ⟨ih p,jx H (convex_closedBall b.val R) (W i)⟩
   apply kW (p:=b) _ L; intro x e j; refine Fin.cases ?_ (fun j => ?_) j
   · intro k; rw [Fin.cons_zero]; refine Fin.cases ?_ (fun k => ?_) k
     · rw [Fin.cons_zero,dist_self]; exact mul_nonneg (kZ _) v
     rw [Fin.cons_succ,dist_comm]; exact e.2 k
   intro k; rw [Fin.cons_succ]; refine Fin.cases ?_ (fun k => ?_) k
   · rw [Fin.cons_zero]; exact e.2 j
   rw [Fin.cons_succ]; exact (e.1 j k).trans (mul_le_mul_of_nonneg_right (Z4 _) v)
end AlgebraicTopology.q6.kh
end
end
end OAI
end
section
namespace OAI
open OAI.AlgebraicTopology.zL
section
noncomputable section
namespace AlgebraicTopology.q6.kh
open Set Function Topology TopologicalSpace Metric Filter q3 q3.Subcomplex qb qb.Tuple qj
universe u v
variable {k:Type u} [CommRing k]
variable {X:Type v} {n:ℕ} [TopologicalSpace X]
variable {A B C:Set X}
namespace xu
def wH (n:ℕ):ℕ → (complex k (Δ n)).M n
 | 0 => Tuple.generator vertex
 | t+1 => qD (standard n) n (wH n t)
lemma QC (x:Simplex X n) (t:ℕ):(qC t).f (basis x) =
    (q8 x).f ((standard n).realize.f (wH n t (k:=k))):=by
 induction t with
 | zero => rw [wH,qC,j1,map_basis,ContinuousMap.comp_id]; rfl
 | succ t ih => rw [yw,ih,wH,← kc,wI zB]; rfl
lemma xH (t):wH n t (k:=k)∈carrier (A:=Tuple (Δ n))
    {a | wv (zt n^t) a}:=by
 induction t with
 | zero =>
   rw [wH,pow_zero]; apply zo; intro i j
   change dist (vertex i).1 (vertex j).1≤ _
   exact le_trans (Metric.dist_le_diam_of_mem (x1 (Fin n)) (vertex i).2 (vertex j).2) x2
 | succ t ih =>
   rw [wH,pow_succ']
   apply wT _ (L:=carrier (A:=Tuple (Δ n)) {a | wv (zt n*zt n^t) a}) (f:=qD (standard n) n) _ ih
   intro a ha; exact y5 (kQ ..) (pow_nonneg (kZ _) _) ha
variable (K:Set (Δ n))
lemma Z5 (x:Simplex X n) (u v:Set (Δ n)) (uo:IsOpen u) (vo:IsOpen v)
    (W:∀ w,w∈u ∪ v)
  (a:MapsTo x u A) (b:MapsTo x v B):∀ᶠ t in atTop,(qC t).f (basis x)∈ ((q5 k A).plus (q5 k B)).S:=by
 cases n with
 | zero => exact Eventually.of_forall fun t => (q5 k A).kU (q5 k B) _ (j6 _)
 | succ n =>
   let c:Bool → Set _ | false => u | true => v
   have P:∀ i,IsOpen (c i):=Bool.rec uo vo
   obtain ⟨δ,E,G⟩:=lebesgue_number_lemma_of_metric isCompact_univ P (fun w _ => (W w).elim (fun h => mem_iUnion.mpr ⟨false,h⟩) (fun h => mem_iUnion.mpr ⟨true,h⟩))
   refine ((tendsto_pow_atTop_nhds_zero_of_lt_one (kZ (n+1)) (Z3 _)).eventually (gt_mem_nhds E)).mono fun t ht => ?_
   rw [QC]
   apply wT (L:=((q5 k A).plus (q5 k B)).S) (f:=(q6.q8 x).f ∘ₗ (standard _).realize.f) _ _ (xH t)
   intro d h
   simp only [LinearMap.comp_apply]; change (q6.q8 x).f ((standard _).realize.f (Tuple.generator d))∈_
   rw [w2,map_basis]
   obtain ⟨j,l⟩:=G (d 0) (mem_univ _)
   have J (y:Δ (n+1)):(standard _).κ d y∈c j:=l (by
     rw [mem_ball,←(standard _).map_vertex d 0]
     exact lt_of_le_of_lt (yR (kQ ..) h y _) ht)
   cases j
   · exact ((q5 k A).kU (q5 k B)) _ (qk.basis (fun v => a (J v)))
   exact ((q5 k A).jf (q5 k B)) _ (qk.basis (fun v => b (J v)))
lemma yS (x:Simplex X n) (h:ym (interior A ∪ interior B) x) :
    ∀ᶠ t in atTop,
    (qC t).f (basis x)∈((q5 k A).plus (q5 k B)).S :=
 Z5 x (x ⁻¹' interior A) (x ⁻¹' interior B) (isOpen_interior.preimage x.continuous) (isOpen_interior.preimage x.continuous)
    h (fun _ hx => interior_subset hx) (fun _ hx => interior_subset hx)
def yD (A B:Set X):Submodule k (q7 k X n) where
 carrier:={x | ∀ᶠ t in atTop,(qC t).f x∈ ((q5 k A).plus (q5 k B)).S}
 zero_mem':=Eventually.of_forall fun t => by rw [map_zero]; exact Submodule.zero_mem _
 add_mem' {x y} p q:=(Filter.Eventually.and p q).mono fun t ⟨p,q⟩ => by rw [map_add]; exact Submodule.add_mem _ p q
 smul_mem' a x p:=Filter.Eventually.mono p fun t w => by rw [map_smul]; exact Submodule.smul_mem _ a w
lemma yT {x:q7 k X n}
    (p:qk (interior A ∪ interior B) x):∀ᶠ t in atTop,
  (qC t).f x∈((q5 k A).plus (q5 k B)).S :=
 (show x∈yD A B from w3 _ (L:=yD ..) (fun y h => (yS y h)) p)
end xu
end AlgebraicTopology.q6.kh
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
namespace AlgebraicTopology.q3.Subcomplex
open Function LinearMap
universe u v
variable {k:Type u} [CommRing k] {C:q3.{u,v} k} {T U:C.Subcomplex}
structure Approximates (T U:C.Subcomplex):Prop where
 le:z7 T U
 reduce_cycle:∀ {n} {x:C.M n},x∈U.S → T.ql x → ∃ y∈U.S,x-C.d y∈T.S
lemma Approximates.quasiIso (w:Approximates T U):(wc w.le).QuasiIso:=by
 intro n; refine ⟨(wc _).injective_iff.mpr ?_,(wc _).surjective_iff.mpr ?_⟩
 · intro x _ h; obtain ⟨y,hy⟩ := h
   have e:C.d y.val = x.val:=congrArg (fun u => U.inclusion.f u) hy
   obtain ⟨z,hz,u⟩:=w.reduce_cycle y.2 ((T.zg y.val).2 (show C.d y.val∈T.S from e.symm ▸ x.2)); exact ⟨T.term _ u,Subtype.ext (show C.d (y.val-C.d z) = x.val by rw [map_sub,C.sq,sub_zero,e])⟩
 intro x hx; have a:C.Cycle (U.inclusion.f x):=U.inclusion.cycle hx
 obtain ⟨y,hy,b⟩:=w.reduce_cycle (show U.inclusion.f x∈U.S from x.2) (ql.of a)
 refine ⟨T.term _ b,(T.cycle b).2 (a.sub (Cycle.d _)),⟨-U.term y hy,?_⟩⟩
 apply Subtype.ext; change C.d (-y) = x.val-C.d y-x.val; rw [map_neg]; abel
end AlgebraicTopology.q3.Subcomplex
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
namespace AlgebraicTopology.q6
open Set Function Topology TopologicalSpace Filter q3 q3.Subcomplex kh
universe u v w
variable {k:Type u} [CommRing k] {X:Type v} {Y:Type w}
 [TopologicalSpace X] [TopologicalSpace Y] {n:ℕ} {A B:Set X}
lemma kx (t:ℕ) {A:q3.Subcomplex (chain k X)}
    (a:za A A zW) (b:zK.zZ A A) :
    (zl t).zZ A A:=by
 induction t with
 | zero =>
   intro n x hx; rw [Submodule.mem_comap]
   change (0:q7 k X n→ₗ[k] q7 k X (n+1)) x∈ _
   rw [LinearMap.zero_apply]; exact A.S.zero_mem
 | succ t ih =>
   intro n x hx; rw [Submodule.mem_comap]; change (zl t).l x+zK.l ((qC t).f x)∈_
   exact A.S.add_mem (ih _ hx) (b _ (jI a t n hx))
def wQ (k:Type u) [CommRing k] (A B:Set X) :=
    (q5 k A).plus (q5 k B)
abbrev jy (k:Type u) [CommRing k] (X:Type v) [TopologicalSpace X] :=
    q5 k (Set.univ:Set X)
lemma yg (A B:Set X):z7 (wQ k A B) (q5 k (A ∪ B)):=fun n => sup_le (contained subset_union_left n) (contained subset_union_right n)
lemma jE (A B:Set X) (x:q7 k X n):x ∈
    (wQ k A B).S ↔ ∃ a,qk A a∧∃ b,qk B b∧a+b = x :=
    jv (q5 k A) _
variable (h:A ∪ B⊆interior A ∪ interior B)
lemma wb (h:A ∪ B⊆interior A ∪ interior B):Approximates
    (wQ k A B) (q5 k (A ∪ B)):=by
  refine ⟨yg _ _,fun {n x} p c => ?_⟩
  obtain ⟨t,F⟩:=(xu.yT (contained h _ p)).exists
  have V:=kx t (A:=wQ k A B) (QB (jk A) (jk B)) (yQ (wM A) (wM B))
  refine ⟨(zl t).l x,kx t (jk _) (wM _) _ p,?_⟩
  cases n with
  | zero => exact (show x-(chain k X).d ((zl t).l x) = (qC t).f x by rw [←(zl t).zQ,show (Hom.id _).f (A:=chain k X) x = x from rfl,sub_sub_cancel]).symm ▸ F
  | succ n =>
    have e:x-(qC t).f x = (chain k X).d ((zl t).l x)+(zl t).l ((chain k X).d x):=(zl t).w1 x
    rw [show x-(chain k X).d ((zl t).l x) = (zl t).l ((chain k X).d x)+(qC t).f x by rw [sub_eq_iff_eq_add]; exact (eq_add_of_sub_eq e).trans (by abel)]
    exact (wQ k A B).S.add_mem (V _ (((wQ k A B).zg _).mp c)) F
lemma kN:(jy k X).inclusion.QuasiIso :=
    Hom.zz _ (fun _ => ⟨Subtype.val_injective,
  fun x => ⟨(jy k X).term x (wE _),rfl⟩⟩)
theorem jR (E:Set.univ⊆interior A ∪ interior B) :
    (wQ k A B).inclusion.QuasiIso:=by
 have Q:=wb (k:=k) (A:=A) (B:=B) ((subset_univ _).trans E); rw [show A ∪ B = Set.univ from Set.Subset.antisymm (subset_univ _) (E.trans (union_subset_union interior_subset interior_subset))] at Q
 rw [←v7 (p:=Q.le)]; exact Hom.QuasiIso.comp Q.quasiIso kN
variable (f:C(Y,X)) (w:IsEmbedding f)
include w
lemma ky (x:q7 k Y n):qk B
    ((q8 f).f x) ↔ qk (f ⁻¹' B) x:=by
 refine ⟨fun U => ?_,fun V => xU f (A:=_) (D:=B) (fun _ h => h) n V⟩
 have H:=supported_inter U (jC f x)
 let g:=f.comp (subtypeMap (f ⁻¹' B))
 have e:Set.range g = B ∩ Set.range f  := by
   ext y; constructor
   · rintro ⟨⟨z,hz⟩,rfl⟩; exact ⟨hz,z,rfl⟩
   rintro ⟨hx,z,rfl⟩; exact ⟨⟨z,hx⟩,rfl⟩
 rw [qk,← e,← jD g (w.comp IsEmbedding.subtypeVal)] at H
 obtain ⟨z,hz⟩:=H; dsimp only [g] at hz; rw [← pushforward_comp] at hz
 apply (kr f w.injective hz).symm ▸ (show qk _ ((q8 (subtypeMap (f ⁻¹' B))).f z) from ?_); exact (wx (f ⁻¹' B)).le (show _∈LinearMap.range ((q8 (k:=k) (subtypeMap (f ⁻¹' B))).f) from ⟨z,rfl⟩)
lemma x6 (x:q7 k Y n):(q5 k B).ql
    ((q8 f).f x) ↔ (q5 k (f ⁻¹' B)).ql x:=by
 cases n with
 | zero => exact ⟨fun _ => Cycle.degree_zero _,fun _ => Cycle.degree_zero _⟩
 | succ n => rw [zg,zg,Hom.comm]; exact ky f w _
omit w in
def wy (B:Set X):Hom (q5 k (f ⁻¹' B)).z8
    (q5 k B).z8 :=
    kq (xU f (A:=f ⁻¹' B) (D:=B) (fun _ h => h))
theorem Wt (E:Set.univ⊆interior (Set.range f) ∪ interior B) :
    (wy f (k:=k) B).QuasiIso:=by
  let A:=Set.range f
  have a:Approximates (wQ k A B) (jy k X):=by
    have Q:=wb (k:=k) (A:=A) (B:=B) ((subset_univ _).trans E); rwa [show A ∪ B = Set.univ from Set.Subset.antisymm (subset_univ _) (E.trans (union_subset_union interior_subset interior_subset))] at Q
  intro n
  let D:=(q5 k (f ⁻¹' B))
  let T:=wQ k A B
  have L:z7 (q5 k B) T:=jf (q5 k A) (q5 k B)
  have N (j) (x:q7 k Y j):((q8 f).f x)∈T.S:=kU (q5 k A) (q5 k B) j (jC f x)
  have J {j} (x:q7 k Y j):(wy f B).f (D.quotientMap.f x) = (q5 k B).quotientMap.f ((q8 f).f x):=rfl
  refine ⟨(wy ..).injective_iff.mpr ?_,(wy ..).surjective_iff.mpr ?_⟩
  · intro x p q; obtain ⟨x,rfl⟩ := D.exists_lift x
    obtain ⟨y,V⟩:=((q5 k B).we ((q8 f).f x)).mp q
    have W:T.ql y:=(T.zg y).mpr (by simpa only [sub_add_cancel] using T.S.add_mem (L _ V) (N _ x))
    obtain ⟨z,_,Hz⟩:=a.reduce_cycle (wE y) W; obtain ⟨r,K,s,S,b⟩:=(jE A B _).mp Hz
    obtain ⟨l,rfl⟩:=(show r∈ LinearMap.range ((q8 f).f:q7 k Y (n+1) →ₗ[k] q7 k X (n+1)) from (jD f w).ge K)
    refine (D.we x).mpr ⟨l,(ky f w _).mp ?_⟩
    rw [map_sub,← Hom.comm]
    apply (show (chain k X).d ((q8 f).f l)-(q8 f).f x = (chain k X).d y-(q8 f).f x-(chain k X).d s from ?_).symm ▸ qk.sub V S.δ
    have e:=DFunLike.congr_arg (chain k X).d b; rw [map_add,map_sub,(chain k X).sq,sub_zero] at e
    rw [← e]; abel
  intro x p; obtain ⟨x,rfl⟩:=(q5 k B).exists_lift x
  have W:T.ql x:=ql.mono p L
  obtain ⟨z,_,Hz⟩:=a.reduce_cycle (wE x) W; obtain ⟨r,K,s,S,b⟩:=(jE A B _).mp Hz
  obtain ⟨l,rfl⟩:=(show r∈ LinearMap.range ((q8 f).f:q7 k Y n →ₗ[k] q7 k X n) from (jD f w).ge K)
  have e:(q8 f).f l = x-(chain k X).d z-s:=eq_sub_of_add_eq b
  refine ⟨D.quotientMap.f l,(x6 f w _).mp (show (q5 k B).ql ((q8 f).f l) by rw [e]; exact ql.sub (ql.sub p (ql.of (Cycle.d z))) (ql.away S)),?_⟩
  rw [J,e,← map_sub]
  refine ((q5 k B).we _).2 ⟨-z,?_⟩
  rw [map_neg,show -(chain k X).d z-(x-(chain k X).d z-s-x) = s by abel]; exact S
end AlgebraicTopology.q6
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
namespace AlgebraicTopology
open Set Function Topology TopologicalSpace Filter q3 q3.Subcomplex q6
open scoped ContinuousMap
universe u v w w'
variable {k:Type u} [CommRing k]
 {X:Type v} {Y:Type w} {Z:Type w'} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
 {n i:ℕ} {A:q3.{u,v} k} {B:q3.{u,w} k} {C:q3.{u,w'} k}
namespace q3
structure w9 (A:q3 k) (n:ℕ):Prop where
 vanishes_elsewhere:∀ i,i ≠ n → A.qK i
 rank_one:Nonempty (A.H n ≃ₗ[k] k)
lemma Hom.kB {f:A.Hom B} (h:f.QuasiIso):w9 A n ↔ w9 B n:=by
 constructor
 · intro q; exact ⟨fun i w => (f.qJ (h i)).mp (q.vanishes_elsewhere i w),q.rank_one.map fun e => (f.equiv (h n)).symm.trans e⟩
 intro q; exact ⟨fun i w => (f.qJ (h i)).mpr (q.vanishes_elsewhere i w),q.rank_one.map fun e => (f.equiv (h n)).trans e⟩
lemma vd {f:A.Hom B} {g:B.Hom C} (s:ShortExact f g) (e:w9 A n)
    (a:∀ i,B.qK i):w9 C (n+1):=by
 let l (m):=LinearEquiv.ofBijective (s.δ m) (s.xR a)
 refine ⟨?_,e.rank_one.map (fun t => (l n).trans t)⟩
 rintro (_ | k) h
 · let _ := qJ.mp (a 0)
   exact qJ.mpr s.k6.subsingleton
 let _:=qJ.mp (e.vanishes_elsewhere k (by omega)); exact qJ.mpr (l k).injective.subsingleton
lemma x7 (u:A.qK i) (v:B.qK i):(A.directSum B).qK i:=by
 let _:=qJ.mp u; let _:=qJ.mp v; exact qJ.mpr (directSum.QA _ _ i).injective.subsingleton
end q3
namespace q6
open LinearMap qb.Tuple
lemma wB (v:X ≃ₕ Y):(q8 (k:=k) v.toFun).QuasiIso :=
    kb v.left_inv v.right_inv
lemma wh (v:X ≃ₕ Y):w9 (chain k X) n ↔ w9
    (chain k Y) n:=Hom.kB (wB v)
namespace zy
def zH:qj Unit where
  κ _:=ContinuousMap.const _ ()
  map_vertex _ _:=Subsingleton.elim ..
  const _ _:=Subsingleton.elim ..
  map_face _ _:=Subsingleton.elim ..
def zI (n):q7 k Unit n →ₗ[k] (complex k Unit).M n :=
    qF (fun _ => qb.Tuple.generator (fun _ => ()))
lemma ve:(zH.realize (k:=k)).QuasiIso :=
    Hom.zz _ (fun i => by
 have a:zI (k:=k) i ∘ₗ zH.realize.f=.id:=qb.Tuple.zh (fun x => by
   change zI i (zH.realize.f (qb.Tuple.generator x)) = _; rw [qj.w2,zI,qM]
   exact congrArg (fun x => (qb.Tuple.generator x:(complex k Unit).M i)) (Subsingleton.elim ..))
 have b:zH.realize.f ∘ₗ zI (k:=k) i=.id:=qX (fun x => by
   change zH.realize.f (zI i (basis x)) = _; rw [zI,qM,qj.w2]; exact congrArg _ (Subsingleton.elim _ x))
 have A:LeftInverse (zI i) (zH.realize.f (k:=k)):=LinearMap.congr_fun a
 have B:RightInverse (zI i) (zH.realize.f (k:=k)):=LinearMap.congr_fun b
 exact ⟨A.injective,B.surjective⟩)
lemma QD:(chain k Unit).qK i :=
    ((zH.realize).qJ (ve i)).1 (fun x hx => ⟨qb.Tuple.cone () x,qb.Tuple.wV _ hx⟩)
lemma zM [ContractibleSpace X]:(chain k X).qK i:=by
 obtain ⟨e⟩:=ContractibleSpace.hequiv_unit X
 exact (Hom.qJ _ (wB e i)).mpr QD
lemma kX [Nonempty X]:(chain k X).qK 0:=by
 intro x _; apply qb.kL (f:=(LinearMap.id:q7 k X 0 →ₗ[k] q7 k X 0)) (L:=LinearMap.range (chain k X).d) (x:=x) ?_
 intro a; change (chain k X).qx (basis a)
 let c:Simplex X 1:=ContinuousMap.const _ (Classical.arbitrary X)
 refine ⟨basis c,?_⟩; rw [zj]; simp [Subsingleton.elim (c.comp _) (show Simplex X 0 from a)]
lemma yo [IsEmpty X] (x:q7 k X (n+1)):x = 0:=by
  have:(Set.univ:Set X) =∅:=Set.eq_empty_of_isEmpty _
  exact (je x).mp (this ▸ wE x)
lemma empty [IsEmpty X]:(chain k X).w9 0:=by
 refine ⟨?_,?_⟩
 · rintro (_|i) h; exacts [False.elim (h rfl),fun x _ => (yo x).symm ▸ qx.zero]
 let l:=(chain k X).boundary 0
 have q:l =⊥:=eq_bot_iff.mpr (fun x hx => by
     rcases (show (chain k X).qx x.val from hx) with ⟨y,S⟩
     apply (Submodule.mem_bot k).mpr; apply Subtype.ext
     exact S.symm.trans ((congrArg ((chain k X).d) (yo y)).trans (map_zero _)))
 exact ⟨(l.quotEquivOfEqBot q).trans ((show (chain k X).Z 0 ≃ₗ[k] q7 k X 0 from Submodule.topEquiv).trans
   (show q7 k X 0 ≃ₗ[k] k from Finsupp.uniqueLinearEquiv k (α:=Simplex X 0) k (default:(Simplex X 0))))⟩
lemma ZD {A B:Set X} (p:Set.univ⊆interior A ∪ interior B)
    (a:∀ i,(chain k A).qK i) (b:∀ i,(chain k B).qK i)
    (c:w9 (chain k ↥(A ∩ B)) n):w9 (chain k X) (n+1):=by
 apply (Hom.kB (jR p)).mp
 apply vd (xD (q5 k A) (q5 k B))
 · rw [← meet]; exact (Hom.kB (w7 (A ∩ B))).mp c
 intro i; exact x7 ((Hom.qJ _ (w7 A i)).mp (a i)) ((Hom.qJ _ (w7 B i)).mp (b i))
end zy
end q6
end AlgebraicTopology
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
namespace AlgebraicTopology.q6
open Function Metric Set Filter Topology TopologicalSpace ContinuousMap q3 zy
open scoped unitInterval
universe u v
variable {k:Type u} [CommRing k] {V:Type v} [TopologicalSpace V] {n:ℕ}
variable (x:V)
abbrev QI:Set V:={x}ᶜ
abbrev wN:=↥(QI x)
abbrev zP:=wN ((0:ℝ),x)
namespace zP
abbrev j3 (e:ℝ):={w:zP x | e*w.val.1>0 ∨ w.val.2 ≠ x}
theorem W7 [T2Space V] (e:ℝ):IsOpen (j3 x e) :=
 (isOpen_lt continuous_const (continuous_const.mul continuous_subtype_val.fst)).union
   (isOpen_ne_fun continuous_subtype_val.snd continuous_const)
lemma xV [T2Space V]:Set.univ⊆interior (j3 x 1) ∪ interior (j3 x (-1)):=by
 rw [(W7 x 1).interior_eq,(W7 x (-1)).interior_eq]; rintro y _
 by_cases p:y.val.2 = x
 · have a : y.val.1 ≠ 0 := fun e => y.2 (show y.val = (0,x) from Prod.ext e p)
   rcases lt_or_gt_of_ne a with h|h
   · exact Or.inr (Or.inl (mul_pos_of_neg_of_neg (by norm_num) h))
   exact Or.inl (Or.inl (mul_pos (by norm_num) h))
 exact Or.inl (Or.inr p)
variable {x}
def mk' {e:ℝ} (a:ℝ) (y:V) (p:e*a>0 ∨ y ≠ x):j3 x e :=
 ⟨⟨(a,y),fun h => by
   replace h:(a,y) = (0,x):=h
   rw [Prod.mk.injEq] at h; rcases p with u|u; simp [h.1] at u; exact u h.2⟩,p⟩
variable (x)
def projection (e:ℝ):C(j3 x e,V) :=
    ⟨fun z => z.val.val.2,(continuous_subtype_val.comp continuous_subtype_val).snd⟩
variable {e:ℝ} (h:0<e*e)
def xW:C(V,j3 x e) where
 toFun y:=mk' e y (Or.inl h)
 continuous_toFun:=by
   apply Continuous.subtype_mk; apply Continuous.subtype_mk; fun_prop
def yE {x:V} (a:ℝ) (y:j3 x e):=(1-a)*e + a*y.val.val.1
include h in
omit [TopologicalSpace V] in
lemma W8 (y:j3 x e) (t:I):0 < e*yE t y ∨ y.val.val.2 ≠ x:=by
 rcases y.property with p|p
 · refine Or.inl ?_; rw [yE,mul_add,show e*((1-(t : ℝ))*e) = (1-t.val)*(e*e) by ring,show e*(t.val*_) = t.val*(e*y.val.val.1) by ring]
   by_cases u:t.val = 0; simp [u,h]
   exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.2.2) h.le) (mul_pos (lt_of_le_of_ne t.2.1 (Ne.symm u)) p)
 exact Or.inr p
def jl:(j3 x e) ≃ₕ V where
 toFun:=projection x e
 invFun:=xW x h
 left_inv:=by
   let y (w:I × j3 x e):j3 x e:=mk' (yE w.1 w.2) w.2.val.val.2 (W8 x h w.2 w.1)
   refine ⟨{ toFun:=y
             continuous_toFun:=?_
             map_zero_left:=?_
             map_one_left:=?_ }⟩
   · dsimp only [y]; apply Continuous.subtype_mk; apply Continuous.subtype_mk; dsimp [yE]; fun_prop
   · intro z; refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl)); change yE (0 : I) z = e; simp [yE]
   intro z; refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl)); change yE (1:I) z = z.val.val.1; simp [yE]
 right_inv:=ContinuousMap.Homotopic.refl _
omit [TopologicalSpace V] in
lemma xv {y:zP x}:y∈j3 x 1 ∩ j3 x (-1) ↔ y.val.2 ≠ x:=by
 change ( _ ∨ y.val.2 ≠ x)∧(_ ∨ y.val.2 ≠ x) ↔ _; rw [← and_or_right]; simp; grind
def xk:(↥(j3 x 1 ∩ j3 x (-1))) ≃ₜ ℝ × wN x where
 toFun w:=(w.val.val.1,⟨w.val.val.2,(xv x).mp w.2⟩)
 invFun w:=by
   refine ⟨⟨(w.1,w.2),fun e => w.2.2 (show w.2.val = x from congrArg Prod.snd (show (w.1,w.2.val) = (0,x) from e))⟩,(xv x).mpr w.2.2⟩
 left_inv x:=rfl
 right_inv x:=rfl
 continuous_toFun:=by fun_prop
 continuous_invFun:=by fun_prop
end zP
variable {W:Type*} [TopologicalSpace W]
def vK (V W:Type*) [TopologicalSpace V] [TopologicalSpace W]
    [ContractibleSpace W]:(W × V) ≃ₕ V :=
 ((Classical.choice (ContractibleSpace.hequiv_unit W)).prodCongr (ContinuousMap.HomotopyEquiv.refl V)).trans
 (((Homeomorph.prodComm Unit V).trans (Homeomorph.prodUnique V Unit)).toHomotopyEquiv)
namespace zy
abbrev qI (n:ℕ):=Fin n → ℝ
def yp:qI (n+1) ≃ₜ ℝ × qI n where
 toFun z:=(z 0,z ∘ Fin.succ)
 invFun z:=Fin.cons z.1 z.2
 left_inv y:=by ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp
 right_inv y:=by ext k <;> simp
 continuous_toFun:=by unfold Function.comp; fun_prop
 continuous_invFun:=continuous_pi (fun i => Fin.cases (by simpa using (continuous_fst (X:=ℝ) (Y:=qI n))) (fun i => by
   simpa [Function.comp_def] using (continuous_apply i).comp (continuous_snd (X:=ℝ) (Y:=qI n))) i)
def js {W:Type*} [TopologicalSpace W] (h:V ≃ₜ W) {x:V} {y:W}
    (w:h x=y):wN x≃ₜ wN y :=
 Homeomorph.subtype h (fun i => by subst y; exact (not_congr h.injective.eq_iff).symm)
lemma vf:yp (0:qI (n+1)) = (0,0):=rfl
theorem yU:w9 (chain k (wN (0:qI n))) n:=by
 induction n with
 | zero =>
   let _:IsEmpty (wN (0:qI 0)):=⟨fun y => y.2 (Subsingleton.elim (y.val) 0)⟩
   exact zy.empty
 | succ n ih =>
   apply (wh (js yp (x:=0) vf).toHomotopyEquiv).mpr
   apply ZD (zP.xV (0:qI n))
   · intro i; exact (Hom.qJ _ (wB (zP.jl _ (by norm_num : (0 : ℝ)<1*1)) i)).mpr zM
   · intro i; exact (Hom.qJ _ (wB (zP.jl _ (by norm_num : (0 : ℝ)<(-1)*(-1))) i)).mpr zM
   exact (wh ((zP.xk _).toHomotopyEquiv.trans (vK _ ℝ))).mpr ih
lemma vg (x:qI n):w9 (chain k (wN x)) n :=
 (wh (js (Homeomorph.addLeft x) (add_zero x)).toHomotopyEquiv).mp yU
end zy
end AlgebraicTopology.q6
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
namespace AlgebraicTopology.q6
open Function Metric Set Filter Topology TopologicalSpace ContinuousMap q3 zy
open scoped unitInterval
universe u v
variable {k:Type u} [CommRing k]
def wq {V:Type v} [TopologicalSpace V] {A B:Set V} (h:A⊆B):C(A,B) :=
    ⟨Set.inclusion h,continuous_inclusion ..⟩
lemma yV {V:Type v} [TopologicalSpace V] {A B:Set V} (h:A⊆B) :
    (subtypeMap B).comp (wq h) = subtypeMap A:=rfl
namespace qR
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S:Set E} {p:E}
variable (r:ℝ) (P:p∈S)
def wU (x:wN p):=x.1-p
omit [NormedSpace ℝ E] in
lemma kO:Continuous (fun x:wN p => wU x) :=
    continuous_subtype_val.sub continuous_const
omit [NormedSpace ℝ E] in
lemma wG (x:wN p):0<‖wU x‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr x.2)
def zC (a:ℝ) (x:wN p):=p+(1+a*r/‖wU x‖)•wU x
lemma kd:Continuous (fun w:I × wN p => zC r w.1 w.2):=by
  unfold zC; apply Continuous.add continuous_const
  exact Continuous.smul (continuous_const.add (Continuous.div (f:=fun w:I × wN p => w.1.val*r) (by fun_prop)
    ((kO.comp continuous_snd).norm) (fun x => (wG x.2).ne'))) (kO.comp continuous_snd)
lemma yF (E:0≤ r) (t:I) (x:wN p):dist
    (zC r t x) p =‖wU x‖+t.val*r:=by
  rw [dist_eq_norm,zC,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg]
  · rw [add_mul,one_mul,div_mul_cancel₀ _ (wG x).ne']
  exact add_nonneg zero_le_one (div_nonneg (mul_nonneg t.2.1 E) (norm_nonneg _))
lemma x8 (x:wN p):zC r 0 x = x.val:=by simp [zC,wU]
lemma vL {r:ℝ} (h:0≤ r) (t:I) (x:wN p) :
    zC r t x∈QI p :=
    dist_pos.mp (by rw [yF r h]; exact add_pos_of_pos_of_nonneg (wG x) (mul_nonneg t.2.1 h))
variable {r} (G:0≤ r) (v:S⊆closedBall p r) (K:Convex ℝ S)
abbrev zE (P:p∈S):Sᶜ⊆QI p :=
    compl_subset_compl.mpr (singleton_subset_iff.mpr P)
include v G in
lemma yq (x:wN p):zC r 1 x∈Sᶜ:=fun s => by
  have u:dist (zC r (1:I) x) p≤ r:=v s
  rw [yF r G] at u; simp at u; exact (norm_pos_iff.mp (wG x)) u
def WD:C(wN p,↥(Sᶜ)):=⟨fun x => ⟨zC r 1 x,yq G v x⟩,
 by apply Continuous.subtype_mk; exact (kd (p:=p) r).comp (f:=fun x => (1,x)) (by fun_prop)⟩
include G P K in
lemma xl (x:wN p) (hx:x.val ∉ S) (t:I):zC r t x ∉ S:=fun p1 => by
  let a:=1+t.val*r/‖wU x‖
  have E:(1:ℝ)≤ a:=le_add_of_nonneg_right (div_nonneg (mul_nonneg t.2.1 G) (norm_nonneg _))
  have A:=lt_of_lt_of_le (by norm_num:(0:ℝ)<1) E
  have W:x.val = (1-a⁻¹)•p+a⁻¹•zC r t x:=by
    rw [show zC r t x = p+a•(x.val-p) from rfl,smul_add,smul_smul,inv_mul_cancel₀ A.ne',sub_smul,one_smul,one_smul]; abel
  exact hx (by rw [W]; exact K P p1 (sub_nonneg.mpr (inv_le_one_of_one_le₀ E)) (inv_pos.mpr A).le (sub_add_cancel ..))
include K in
theorem jq (H:Bornology.IsBounded S) :
    (q6.q8 (k:=k) (wq (zE P))).QuasiIso:=by
  obtain ⟨r,hr,W⟩:=H.subset_closedBall_lt 0 p
  apply kb (g:=WD hr.le W)
  · -- x already outside S: retract/inclusion mixture; build hom id → composition
    apply Homotopic.symm; refine ⟨{
      toFun:=fun (w:I × (Sᶜ:Set E)) => ⟨zC r w.1 (wq (zE P) w.2),xl P hr.le K (wq (zE P) w.2) w.2.2 w.1⟩
      continuous_toFun:=?_,map_zero_left:=fun x => Subtype.ext (x8 _ _),map_one_left:=fun _ => rfl }⟩
    apply Continuous.subtype_mk; exact (kd r).comp (f:=fun (w:I × (Sᶜ:Set E)) => (w.1,wq (zE P) w.2)) (by fun_prop)
  apply Homotopic.symm; exact ⟨{
      toFun:=fun w => ⟨zC r w.1 w.2,vL hr.le w.1 w.2⟩
      continuous_toFun:=(kd r).subtype_mk _,map_zero_left:=fun x => Subtype.ext (x8 _ _),map_one_left:=fun _ => rfl }⟩
end qR
end AlgebraicTopology.q6
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
namespace AlgebraicTopology.q6.qR
open Function Metric Set Filter Topology TopologicalSpace ContinuousMap q3 q3.Subcomplex zy
open scoped unitInterval
universe u v w
variable {k:Type u} [CommRing k]
variable {X:Type v} {Y:Type w} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L M:Set X} {a:X} {n m:ℕ} {x:q7 k X n}
abbrev qE (k:Type u) [CommRing k] (K:Set X):=q5 k Kᶜ
abbrev zY (k:Type u) [CommRing k] (K:Set X):=(qE k K).z8
abbrev zu (h:K⊆L):z7 (qE k L) (qE k K) :=
    contained (compl_subset_compl.mpr h)
abbrev restrictionMap (h:K⊆L):Hom (zY k L) (zY k K) :=
    kP (zu h)
theorem Qu (hx:(qE k L).ql x) (p:K⊆L) :
    (restrictionMap p (k:=k)).homologyMap n (jO x hx) = jO x
    (hx.mono (zu p)):=rfl
structure zd (k:Type u) [CommRing k] (m:ℕ) (K:Set X):Prop where
  local_rank_one:w9 (zY k K) (m+1)
  stalk_iso:∀ x:X,∀ h:x∈K,(restrictionMap (k:=k) (singleton_subset_iff.mpr h)).QuasiIso
lemma yy (K:Set (qI m)) (H:Convex ℝ K)
    (U:K.Nonempty) (p:IsCompact K):zd k m K:=by
 let L (x:qI m) (u:x∈K):=jq (k:=k) u H p.isBounded
 refine ⟨?_,fun x a => ?_⟩
 · obtain ⟨x,hx⟩ := U
   exact vd (xG Kᶜ) ((Hom.kB (L x hx)).mpr (zy.vg _)) fun i => zy.zM
 refine ShortExact.jG (q:=(Hom.id (chain k _))) (xG (k:=k) Kᶜ) (xG (k:=k) (QI x)) (p:=q6.q8 (wq (zE a))) ?_ ?_ (L x a) ?_
 · rw [map_comp,yV]; apply Hom.ext; intro _ _; rfl
 · apply Hom.ext; intro n y; rfl
 exact (Hom.id _).zz (fun _ => ⟨fun _ _ e => e,fun x => ⟨x,rfl⟩⟩)
variable {f:C(Y,X)} (h:IsOpenEmbedding f)
abbrev kq (f:C(Y,X)) (K:Set X):Hom (zY k (f ⁻¹' K))
    (zY k K):=wy f Kᶜ
lemma compatibility (f:C(Y,X)) (p:K⊆L) :
    (restrictionMap (Set.preimage_mono (f:=f) p)).compose (kq (k:=k) f K) =
    (kq f L).compose (restrictionMap p):=by
 refine Hom.ext _ _ fun n x => ?_; obtain ⟨y,rfl⟩:=(qE k (f ⁻¹' L)).exists_lift x; rfl
include h
lemma yr (p:IsClosed K) (w:K⊆Set.range f):(kq f (k:=k) K).QuasiIso:=by
 apply Wt f h.isEmbedding (B:=Kᶜ)
 rw [IsOpen.interior_eq p.isOpen_compl,IsOpen.interior_eq h.isOpen_range]; intro x _; by_cases x∈K; exacts [Or.inl (w ‹_›),Or.inr ‹_›]
lemma vx [T2Space X] (p:IsCompact K) (w:K⊆Set.range f)
    (c:zd k m (f ⁻¹' K)):zd k m K:=by
 refine ⟨(Hom.kB (yr h p.isClosed w)).mp c.local_rank_one,fun x a => ?_⟩
 obtain ⟨y,rfl⟩:=w a; let l:=singleton_subset_iff.mpr a
 let d:=Set.preimage_mono (f:=f) l
 have e:(restrictionMap d (k:=k)).QuasiIso:=by
   suffices g:∀ M:Set Y,M = {y} → ∀ z:M⊆f ⁻¹' K,(restrictionMap (k:=k) z).QuasiIso from g _ (Set.ext fun x => h.injective.eq_iff) d
   rintro _ rfl w; exact c.stalk_iso y a
 have q:=Hom.QuasiIso.comp e (yr h (K:={f y}) isClosed_singleton (singleton_subset_iff.mpr (mem_range_self _)))
 rw [compatibility f l] at q
 intro n; have Q:=q n; rw [Hom.homologyMap_comp] at Q; let e:=yr (k:=k) h p.isClosed w n
 exact Function.Bijective.of_comp_iff ((restrictionMap (k:=k) l).homologyMap n) e |>.mp Q
end AlgebraicTopology.q6.qR
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
namespace AlgebraicTopology.q6.qR
open Function Metric Set Filter Topology TopologicalSpace ContinuousMap q3 q3.Subcomplex zy
open scoped unitInterval
universe u v
variable {k:Type u} [CommRing k] {X:Type v} [TopologicalSpace X]
 {K L M:Set X} {n:ℕ} {z:q7 k X n} {a b c:q7 k X (n+1)}
abbrev IsPrimitive (K:Set X) (z:q7 k X n) (a:q7 k X (n+1)) :=
    qk Kᶜ ((chain k X).d a-z)
lemma qS :
    (qE k K).qc z ↔ ∃ a,IsPrimitive K z a:=(qE k K).we _
lemma IsPrimitive.trim (hx:IsPrimitive L z a) (w:K⊆L):IsPrimitive K z a :=
    zu w n hx
lemma IsPrimitive.change (h:IsPrimitive K z a) (p:(qE k K).qc (b-a)) :
    IsPrimitive K z b:=by
 have Z:(qE k K).ql (b-a):=qx.cycle p
 replace Z:=((qE k K).zg _).mp Z
 rw [map_sub] at Z
 rw [IsPrimitive,show (chain k X).d b-z = (chain k X).d b-(chain k X).d a+((chain k X).d a-z) by abel]
 exact qk.add Z h
lemma IsPrimitive.diff (h:IsPrimitive K z a) (p:IsPrimitive K z b) :
    (qE k K).ql (a-b):=by
 rw [zg,map_sub]; exact (show (chain k X).d a-(chain k X).d b = ((chain k X).d a-z)-((chain k X).d b-z) by abel).symm ▸ qk.sub h p
end AlgebraicTopology.q6.qR
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
namespace AlgebraicTopology.q6.qR
open Function Metric Set Filter Topology TopologicalSpace ContinuousMap q3 q3.Subcomplex zy
universe u v
variable {k:Type u} [CommRing k] {X:Type v} [TopologicalSpace X]
 {K L M:Set X} {n m:ℕ} {x:q7 k X n} {a b c:q7 k X (n+1)}
lemma k9 (h:∀ x'∈K,qk ({x'}ᶜ) x):qk Kᶜ x :=
 (qY ..).2 (fun z hz t hu => (((qY ..).1 (h ((show Simplex X n from z) t) hu)) z hz t) (mem_singleton _))
lemma y6 (h:∀ x'∈K,IsPrimitive {x'} x a):IsPrimitive K x a :=
    k9 h
lemma x9 [T2Space X] (h:qk Kᶜ x):∃ V :
    Set X,IsOpen V∧K⊆V∧qk Vᶜ x:=by
 let S:Finset (Simplex X n):=(x:(vr X).yj k n).support
 let V:=⋃ z∈S,Set.range (z:Simplex X n)
 have A:IsClosed V:=(S.isCompact_biUnion (fun z _ => isCompact_range (show Simplex X n from z).continuous)).isClosed
 refine ⟨Vᶜ,A.isOpen_compl,fun t ht hQ => ?_,(qY ..).2 (fun z u v e => e (show (show Simplex X n from z) v∈V from mem_iUnion₂.mpr ⟨z,u,mem_range_self _⟩))⟩
 obtain ⟨z,hz,w,e⟩:=mem_iUnion₂.mp hQ
 exact ((qY ..).1 h z hz w) (e.symm ▸ ht)
lemma kC [T2Space X] (h:(qE k K).qc x) :
    ∃ V,IsOpen V∧K⊆V∧(qE k V).qc x:=by
 obtain ⟨a,p⟩:=qS.mp h; obtain ⟨V,H,W,M⟩:=x9 p; exact ⟨V,H,W,qS.mpr ⟨a,M⟩⟩
lemma jJ (h:∀ x'∈K,(qE k {x'}).ql x) :
    (qE k K).ql x:=by
 cases n with
 | zero => exact Cycle.degree_zero _
 | succ n => exact ((qE k K).zg x).mpr (k9 (fun y hy => ((qE k {y}).zg _).mp (h y hy)))
lemma xX (h:IsPrimitive K x a) (p:IsPrimitive L x a):IsPrimitive
    (K ∪ L) x a:=y6 fun _ hy => (hy:_ ∨ _).elim
  (fun m => IsPrimitive.trim h (singleton_subset_iff.mpr m)) (fun m => IsPrimitive.trim p (singleton_subset_iff.mpr m))
lemma jz (h:IsPrimitive K x a) (p:IsPrimitive L x b) :
    (qE k (K ∩ L)).ql (a-b) :=
    IsPrimitive.diff (h.trim inter_subset_left) (p.trim inter_subset_right)
lemma xY (P:IsClosed K) (Q:IsClosed L) (h:IsPrimitive K x a)
    (p:IsPrimitive L x b)
 (w:(qE k (K ∩ L)).qc (a-b)):∃ c,IsPrimitive (K ∪ L) x c∧(qE k K).qc (c-a)∧(qE k L).qc (c-b):=by
 let T:=wQ k Kᶜ Lᶜ; obtain ⟨d,H⟩:=qS.mp w; let y:=(chain k X).d d-(a-b); change qk (K ∩ L)ᶜ y at H
 have l:=wb (k:=k) (A:=Kᶜ) (B:=Lᶜ) (by rw [P.isOpen_compl.interior_eq,Q.isOpen_compl.interior_eq])
 have V:T.ql y:=(T.zg y).mpr (by
   rw [show (chain k X).d y = -((chain k X).d a-x)+((chain k X).d b-x) by dsimp only [y]; rw [map_sub,(chain k X).sq,map_sub]; abel]
   exact (jE ..).mpr ⟨_,(q5 k Kᶜ).S.neg_mem h,_,p,rfl⟩)
 rw [compl_inter] at H; obtain ⟨z,E,r⟩:=l.reduce_cycle H V; obtain ⟨i,hi,j,hj,bm⟩:=(jE ..).mp r
 let c:=b-j
 have J:c-b = -j:=by dsimp only [c]; abel
 have E:c-a = (chain k X).d (z-d)+i:=by dsimp only [y] at bm; rw [eq_sub_of_add_eq bm,map_sub]; dsimp only [c]; abel
 have u:(qE k K).qc (c-a):=by rw [E]; exact qc.add (qc.of (qx.d _)) (qc.away hi)
 have v:(qE k L).qc (c-b):=by rw [J]; exact qc.away ((qE k L).S.neg_mem hj)
 exact ⟨c,xX (h.change u) (p.change v),u,v⟩
abbrev zw (k:Type u) [CommRing k] (X:Type v) [TopologicalSpace X]
    (m:ℕ):=∀ x:X,w9 (zY k {x}) (m+1)
def qo (k:Type u) [CommRing k] (m:ℕ) (K:Set X):Prop :=
    ∀ {n} (z:q7 k X n),m<n → (∀ x∈K,(qE k {x}).qc z) → (qE k K).qc z
lemma qo.empty:qo k m (∅ : Set X):=fun x _ _ => qc.away (show qk (∅ᶜ) x by rw [compl_empty]; exact wE _)
lemma zd.above (w:zd k m K):qo k m K:=by
 classical
 rcases K.eq_empty_or_nonempty with rfl|b; exact qo.empty
 obtain ⟨x,hx⟩:=b; intro n z _ q
 have e:=jJ (fun x hx => show (qE k {x}).ql z from qx.cycle (q x hx))
 apply (k0 e).mp; apply (w.stalk_iso x hx n).1; rw [Qu,map_zero]; exact (k0 ..).2 (q x hx)
lemma qo.W9 (D:zw k X m) (h:m+1<n)
    (p:(qE k K).ql x) (q:qo k m K) :
    (qE k K).qc x :=
    q x (by omega) fun x' hx => (D x').vanishes_elsewhere n (by omega) _
 (show (qE k {x'}).ql x from p.mono (zu (singleton_subset_iff.mpr hx)))
lemma qo.union (d:zw k X m) (P:IsClosed K)
    (Q:IsClosed L)
 (h:qo k m K) (p:qo k m L) (w:qo k m (K ∩ L)):qo k m (K ∪ L):=by
 intro n z H hq; obtain ⟨a,ha⟩:=qS.mp (h z H (fun x hx => hq x (Or.inl hx))); obtain ⟨b,hb⟩:=qS.mp (p z H (fun x hx => hq x (Or.inr hx)))
 obtain ⟨c,hc,_⟩:=xY P Q ha hb (w.W9 d (by omega) (jz ha hb)); exact qS.mpr ⟨c,hc⟩
end AlgebraicTopology.q6.qR
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
namespace AlgebraicTopology.q6.qR
open Function Metric Set Filter Topology TopologicalSpace ContinuousMap q3 q3.Subcomplex zy
universe u v
variable {k:Type u} [CommRing k] {X:Type v} [TopologicalSpace X] [T2Space X]
 {K L M:Set X} {n m:ℕ} {x:q7 k X n}
abbrev z2 (X:Type v) [TopologicalSpace X] (m:ℕ):Prop :=
    ∀ x:X,∃ f:C(qI m,X),IsOpenEmbedding f∧x∈Set.range f
namespace Frame
variable {f:C(qI m,X)} (F:IsOpenEmbedding f)
include F
lemma k7 {A:Set (qI m)} (p:Convex ℝ A)
    (e:IsCompact A) (a:A.Nonempty):zd k m (f '' A):=by
 apply vx F (e.image F.continuous) (image_subset_range _ _); rw [Set.preimage_image_eq _ F.injective]; exact yy A p a e
omit F in
lemma wO (D:z2 X m):zw k X m:=by
 intro x; obtain ⟨f,F,y,rfl⟩:=D x
 have P:zd k m (f '' {y}):=k7 F (convex_singleton y) (isCompact_singleton) (singleton_nonempty _)
 rw [image_singleton] at P; exact P.local_rank_one
omit [T2Space X] in
lemma vM {x:X} (p:x∈Set.range f) {O:Set X} (u:O∈𝓝 x):∃
    (y:qI m) (r:ℝ),0<r∧f y = x ∧
    (f '' closedBall y r)⊆O:=by
 obtain ⟨y,rfl⟩:=p
 obtain ⟨r,E,G⟩:=Metric.nhds_basis_closedBall.mem_iff.mp (F.continuous.continuousAt.preimage_mem_nhds u)
 exact ⟨y,r,E,rfl,image_subset_iff.mpr G⟩
omit [T2Space X] in
lemma ks {r:ℝ} {y:qI m} (e:0<r):f y∈interior
    (f '' closedBall y r) :=
 (interior_maximal (image_mono ball_subset_closedBall) (F.isOpenMap _ isOpen_ball))
      (Set.mem_image_of_mem _ (mem_ball_self e))
omit F in
theorem kY {ι:Type*} {m:ℕ} (D:zw k X m)
    (R:Set X → Prop) (b:∀ {K L},R K → R L → R (K ∩ L))
 (o:∀ {K},R K → IsCompact K) (r:∀ {K},R K → qo k m K) (s:Finset ι):∀ f:ι → Set X,(∀ i∈s,R (f i)) → qo k m (⋃ i∈s,f i):=by
 classical
 induction s using Finset.induction with
 | empty => simp only [Finset.notMem_empty,IsEmpty.forall_iff,iUnion_of_empty,iUnion_empty]; exact fun _ _ => qo.empty
 | insert i s is ih =>
   intro f e; have I:=e i (Finset.mem_insert_self ..); have J:∀ j∈s,R (f j):=fun j l => e j (Finset.mem_insert_of_mem l)
   rw [Finset.set_biUnion_insert]
   intro n z W Q; exact qo.union D (o I).isClosed (Finset.isCompact_biUnion _ (fun i p => o (J i p))).isClosed (r I) (ih f J) (by
       rw [inter_iUnion₂]; exact ih (fun j => f i ∩ f j) (fun j p => b I (J j p))) z W Q
lemma xb (D:zw k X m) (e:IsCompact K)
    (p:K⊆Set.range f):qo k m K:=by
 intro i z k' h
 have W (x:K):∃ V:Set (qI _),x.val∈interior (f '' V)∧IsCompact V∧Convex ℝ V∧(qE k (f '' V)).qc z:=by
   obtain ⟨U,A,B,C⟩:=kC (h x x.2)
   obtain ⟨y,r,hr,yx,b⟩:=vM F (p x.2) (A.mem_nhds (B (mem_singleton _)))
   exact ⟨closedBall y r,yx ▸ ks F hr,isCompact_closedBall _ _,convex_closedBall _ _,C.mono (zu b)⟩
 choose V H IC UX EX using W
 obtain ⟨S,VV⟩:=e.elim_finite_subcover (fun x => interior (f '' V x)) (fun _ => isOpen_interior) (fun x p => mem_iUnion.mpr ⟨(⟨x,p⟩:K),H _⟩)
 have U:K⊆⋃ i∈S,f '' V i:=fun x hx => by
   obtain ⟨i,hi,H⟩:=mem_iUnion₂.mp (VV hx); exact mem_iUnion₂.mpr ⟨i,hi,interior_subset H⟩
 let R (A:Set X):=∃ V:Set _,A = f '' V∧IsCompact V∧Convex ℝ V
 refine qc.mono (?_:(qE k (⋃ i∈S,f '' V i)).qc z) (zu U)
 refine kY D R ?_ ?_ ?_ S (fun i => f '' V i) (fun i _ => ⟨V i,rfl,IC _,UX _⟩) z k' ?_
 · rintro K L ⟨A,rfl,C,x⟩ ⟨B,rfl,d,y⟩; exact ⟨A ∩ B,(image_inter F.injective).symm,C.inter d,x.inter y⟩
 · rintro K ⟨A,rfl,C,p⟩; exact C.image f.continuous
 · rintro K ⟨V,rfl,C,p⟩; rcases V.eq_empty_or_nonempty with rfl|V; exacts [by rw [image_empty]; exact qo.empty,(k7 F p C V).above]
 intro x u; obtain ⟨i,hi,v⟩:=mem_iUnion₂.mp u; exact (EX i).mono (zu (singleton_subset_iff.mpr v))
end Frame
open _root_.OAI.AlgebraicTopology.q6.qR.Frame
lemma yG (p:z2 X m) (E:IsCompact K) :
    qo k m K:=by
 have D:zw k X m:=wO p
 choose f J H using fun x:K => p x
 let V (x:K):=f x '' closedBall (Classical.choose (H x)) 1
 obtain ⟨S,VV⟩:=E.elim_finite_subcover (fun x => interior (V x)) (fun _ => isOpen_interior) (fun x hx => by
     let w:K:=⟨x,hx⟩; exact mem_iUnion.mpr ⟨w,(show (w:X)∈interior (V w) from (H w).choose_spec ▸ ks (J w) zero_lt_one)⟩)
 let B (x:K):=K ∩ V x
 have C:K =⋃ x∈S,B x:=by
   rw [show B = fun x => K ∩ V x from rfl,← inter_iUnion₂]; apply (Set.inter_eq_self_of_subset_left ?_).symm
   intro x h; obtain ⟨i,hi,H⟩:=mem_iUnion₂.mp (VV h); exact mem_iUnion₂.mpr ⟨i,hi,interior_subset H⟩
 let Q (A:Set X):=IsCompact A∧∃ f:C(qI m,X),IsOpenEmbedding f∧A⊆Set.range f
 suffices H:qo k m (⋃ x∈S,B x) from congrArg (qo k m) C ▸ (@H)
 intro n z N Z; refine kY D Q ?_ (fun {_} v => v.1) ?_ S B (fun i p => ?_) z N Z
 · rintro K L ⟨v,f,J,H⟩ ⟨u,-⟩; exact ⟨v.inter u,f,J,inter_subset_left.trans H⟩
 · rintro K ⟨v,f,J,H⟩; exact xb J D v H
 exact ⟨E.inter ((isCompact_closedBall ..).image (f i).continuous),f i,J _,inter_subset_right.trans (image_subset_range ..)⟩
end AlgebraicTopology.q6.qR
end
end
end OAI
end
section
namespace OAI
section
namespace AlgebraicTopology.qT
open scoped unitInterval
open Set unitInterval
variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
noncomputable section
abbrev wC (X:Type*) [TopologicalSpace X]:=C(I,X)
abbrev zT (X:Type*) [TopologicalSpace X]:=C(I × I,X)
def part (γ:wC X) (a b:I):wC X:=γ.comp ⟨Icc.convexComb a b,by fun_prop⟩
@[simp] lemma WU (γ:wC X) (a b t:I):part γ a b t = γ (Icc.convexComb a b t):=rfl
@[simp] lemma WY (γ:wC X) (a:I):part γ a a = .const _ (γ a):=by ext; simp
@[simp] lemma WH (γ:wC X):part γ 0 1 = γ:=by ext; simp
@[simp] lemma WV (x:X) (a b:I):part (.const I x) a b = .const I x:=by ext; rfl
@[simp]
lemma K1 (f:C(X,Y)) (γ:wC X) (a b:I) :
    part (f.comp γ) a b = f.comp (part γ a b):=rfl
def ko (γ:wC X):Path (γ 0) (γ 1):=⟨γ,rfl,rfl⟩
@[simp] theorem WN (γ:wC X):(ko γ).toContinuousMap = γ:=rfl
@[simp] theorem WO (γ:wC X) (t:I):ko γ t = γ t:=rfl
def row (H:zT X) (t:I):wC X:=⟨fun u => H (t,u),by fun_prop⟩
def col (H:zT X) (u:I):wC X:=⟨fun t => H (t,u),by fun_prop⟩
@[simp] lemma row_apply (H:zT X) (t s:I):row H t s = H (t,s):=rfl
@[simp] lemma col_apply (H:zT X) (s t:I):col H s t = H (t,s):=rfl
def K2 (H:zT X) (a b c d:I):zT X :=
  ⟨fun p => H (Icc.convexComb a b p.1,Icc.convexComb c d p.2),by fun_prop⟩
@[simp] lemma WW (H:zT X) (a b c d:I) (x y:I) :
    K2 H a b c d (x,y) = H (Icc.convexComb a b x,Icc.convexComb c d y):=rfl
@[simp] lemma row_map (f:C(X,Y)) (H:zT X) (t:I):row (f.comp H) t =
    f.comp (row H t):=rfl
@[simp] lemma col_map (f:C(X,Y)) (H:zT X) (t:I):col (f.comp H) t =
    f.comp (col H t):=rfl
def y7:I:=⟨1 / 2,by norm_num⟩
lemma trans_left {x y z:X} (p:Path x y) (q:Path y z) :
    part (p.trans q).toContinuousMap 0 y7 = p.toContinuousMap:=by
  ext t
  let u:=Icc.convexComb 0 y7 t
  have h:u≤ y7:=Icc.convexComb_le (a:=0) (b:=1) bot_le t
  change p.trans q u = p t
  rw [← Path.extend_extends',Path.extend_trans_of_le_half p q (show (u:ℝ)≤ 1/2 from h)]
  have e:2 * (u:ℝ) = t:=by
    dsimp only [u,y7,Icc.convexComb]
    rw [show ((0:I):ℝ) = 0 from rfl]
    ring
  rw [e,Path.extend_extends']
lemma trans_right {x y z:X} (p:Path x y) (q:Path y z) :
    part (p.trans q).toContinuousMap y7 1 = q.toContinuousMap:=by
  ext t
  let u:=Icc.convexComb y7 1 t
  have h:y7≤ u:=Icc.le_convexComb (a:=0) (b:=1) le_top t
  change p.trans q u = q t
  rw [← Path.extend_extends',Path.extend_trans_of_half_le p q (show 1/2≤(u:ℝ) from h)]
  have e:2 * (u:ℝ) - 1 = t:=by
    dsimp only [u,y7,Icc.convexComb]
    rw [show ((1:I):ℝ) = 1 from rfl]
    ring
  rw [e,Path.extend_extends']
end
end AlgebraicTopology.qT
end
end OAI
end
section
namespace OAI
section
namespace AlgebraicTopology.qT
open Set unitInterval
open MulOpposite
variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y] {G:Type*} [Group G]
abbrev qO (X:Type*) [TopologicalSpace X] (x:X):=(FundamentalGroup X x)ᵐᵒᵖ
abbrev qv {X:Type*} [TopologicalSpace X] (x y:X):=Path.Homotopic.Quotient x y
open Path.Homotopic.Quotient
structure Transport (X:Type*) [TopologicalSpace X] (G:Type*) [Group G] where
  read:wC X → G
  const:∀ x:X,read (.const I x) = 1
  split:∀ (γ:wC X) (t:I),read γ = read (part γ 0 t) * read (part γ t 1)
  square:∀ H:zT X,
    read (row H 0) * read (col H 1) = read (col H 0) * read (row H 1)
noncomputable section
namespace Transport
variable (T:Transport X G)
theorem lift_eq {x y:X} {p q:Path x y} (h:p.Homotopic q) :
    T.read p.toContinuousMap = T.read q.toContinuousMap:=by
  obtain ⟨H⟩:=h
  let K:zT X:=⟨H,H.continuous⟩
  have H₀:row K 0 = p.toContinuousMap:=by ext t; exact H.map_zero_left t
  have H₁:row K 1 = q.toContinuousMap:=by ext t; exact H.map_one_left t
  have C₀:col K 0 = .const I x:=by ext t; exact H.source t
  have C₁:col K 1 = .const I y:=by ext t; exact H.target t
  simpa only [H₀,H₁,C₀,C₁,T.const,mul_one,one_mul] using T.square K
def eval {x y:X}:qv x y → G :=
  Quotient.lift (s:=Path.Homotopic.setoid x y) (fun p => T.read p.toContinuousMap)
    (fun _ _ h ↦ T.lift_eq h)
@[simp] lemma eval_mk {x y:X} (p:Path x y):T.eval (Path.Homotopic.Quotient.mk p) = T.read p.toContinuousMap:=rfl
@[simp] lemma Wa (x:X):T.eval (refl x) = 1:=T.const x
lemma y2 {x y z:X} (a:qv x y) (b:qv y z):T.eval
    (a.trans b) = T.eval a * T.eval b:=by
  induction a using Path.Homotopic.Quotient.ind with | mk a =>
  induction b using Path.Homotopic.Quotient.ind with | mk b =>
  change T.read (a.trans b).toContinuousMap = _ * _
  rw [T.split _ y7,trans_left,trans_right]; rfl
lemma W1 {x y:X} (a:qv x y):T.eval a.symm = (T.eval a)⁻¹:=by
  rw [eq_inv_iff_mul_eq_one,← y2]; simp
def rep (x:X):qO X x →* G where
  toFun a:=T.eval a.unop
  map_one':=T.Wa x
  map_mul' _ _:=T.y2 _ _
@[simp] lemma WZ (x:X) (a:qO X x):T.rep x a = T.eval a.unop:=rfl
def Wb (E:∀ {x y:X},qv x y → G)
    (idE:∀ x:X,E (refl x) = 1)
    (transE:∀ {x y z:X} (a:qv x y) (b:qv y z),E (a.trans b) = E a * E b) :
    Transport X G where
  read γ:=E (Path.Homotopic.Quotient.mk (ko γ))
  const:=idE
  split γ t:=by
    let V {x y:X} (p:Path x y):=E (Path.Homotopic.Quotient.mk p)
    have comp {x y x' y':X} {p:Path x y} {q:Path x' y'} (h:∀ s,p s = q s):V p = V q:=by
      have h₁:=p.source.symm.trans ((h 0).trans q.source)
      have h₂:=p.target.symm.trans ((h 1).trans q.target)
      subst x'; subst y'; rw [DFunLike.ext p q h]
    let g:=ko γ
    have L:V (ko (part γ 0 t)) = V (g.subpath 0 t):=comp fun _ => rfl
    have R:V (ko (part γ t 1)) = V (g.subpath t 1):=comp fun _ => rfl
    change V g = V _ * V _
    rw [L,R]; dsimp only [V]; rw [← transE,← Path.Homotopic.Quotient.mk_trans]
    rw [(Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.subpathTransSubpath g 0 t 1⟩)]
    change V g = V _
    exact comp (by intro; simp [Path.subpath])
  square H:=by
    let ab:Path (((0:I),(0:I))) (0,1):=ko (row (ContinuousMap.id _) 0)
    let bd:Path (((0:I),(1:I))) (1,1):=ko (col (ContinuousMap.id _) 1)
    let ac:Path (((0:I),(0:I))) (1,0):=ko (col (ContinuousMap.id _) 0)
    let cd:Path (((1:I),(0:I))) (1,1):=ko (row (ContinuousMap.id _) 1)
    have:ContractibleSpace I:=(convex_Icc (0:ℝ) 1).contractibleSpace (by simp)
    have e:=(SimplyConnectedSpace.paths_homotopic (ab.trans bd) (ac.trans cd)).map H
    rw [Path.map_trans,Path.map_trans] at e
    have e':=Path.Homotopic.Quotient.eq.mpr e
    let V {x y:X} (p:Path x y):=E (Path.Homotopic.Quotient.mk p)
    change V (ab.map H.continuous) * V (bd.map H.continuous) =
      V (ac.map H.continuous) * V (cd.map H.continuous)
    dsimp only [V]; rw [← transE,← transE,← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans,e']
lemma Zi (E:∀ {x y:X},qv x y → G)
    (id tr) {x y:X} (a:qv x y):(Wb E id tr).eval a = E a:=by
  induction a using Path.Homotopic.Quotient.ind with | mk a =>
  rw [eval_mk]
  have eq_of {x y x' y':X} {p:Path x y} {q:Path x' y'} (h:∀ s,p s = q s) :
      E (Path.Homotopic.Quotient.mk p) = E (Path.Homotopic.Quotient.mk q):=by
    have h₁:=p.source.symm.trans ((h 0).trans q.source)
    have h₂:=p.target.symm.trans ((h 1).trans q.target)
    subst x'; subst y'; rw [DFunLike.ext p q h]
  exact eq_of (p:=ko _) fun _ => rfl
end Transport
end
end AlgebraicTopology.qT
end
end OAI
end
section
namespace OAI
section
namespace AlgebraicTopology.qT
open Set unitInterval
variable {X Y ι G:Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
namespace jm
noncomputable section
variable {γ:wC X}
end
end jm
end AlgebraicTopology.qT
end
end OAI
end
section
namespace OAI
section
namespace AlgebraicTopology.qT
open Set unitInterval
variable {X G ι:Type*} [TopologicalSpace X] [Group G]
namespace jm
noncomputable section
variable (F:zT X)
end
end jm
end AlgebraicTopology.qT
end
end OAI
end
section
namespace OAI
section
namespace AlgebraicTopology.qT
open Set unitInterval
open MulOpposite
open Path.Homotopic.Quotient
variable {X Y Z:Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {x y z w:X}
noncomputable section
@[simp] theorem ZE (a:qv x y) (b:qv y z):(a.trans b).symm = b.symm.trans a.symm:=by
  induction a using Path.Homotopic.Quotient.ind with | mk a =>
  induction b using Path.Homotopic.Quotient.ind with | mk b => simp [←Path.trans_symm,←mk_symm,←mk_trans]
@[simp] theorem ZL (a:qv x y):a.symm.symm = a:=by
  induction a using Path.Homotopic.Quotient.ind with | mk a => simp [←mk_symm]
@[simp] theorem ZM (x:X):(refl x).symm = refl x:=rfl
@[simp] theorem ZN (a:qv x y) (b:qv y z) (f:C(X,Y)) :
    (a.trans b).map f = (a.map f).trans (b.map f):=by
  induction a using Path.Homotopic.Quotient.ind with | mk a =>
  induction b using Path.Homotopic.Quotient.ind with | mk b =>
    simp only [←mk_trans,←mk_map,Path.map_trans]
@[simp] theorem Wc (a:qv x y) (f:C(X,Y)):(a.map f).symm = a.symm.map f:=by
  induction a using Path.Homotopic.Quotient.ind with | mk a => rfl
@[simp] theorem Wd (x:X) (f:C(X,Y)):(refl x).map f = refl (f x):=rfl
@[simp] theorem Wu (a:qv x y):a.map (ContinuousMap.id X) = a:=by
  induction a using Path.Homotopic.Quotient.ind with | mk a => rfl
@[simp] theorem Zw (a:qv x y) (b:qv x z):a.trans (a.symm.trans b) = b:=by
  rw [← trans_assoc,trans_symm,refl_trans]
@[simp] theorem QE (a:qv x y) (b:qv y z):a.symm.trans (a.trans b) = b:=by
  rw [← trans_assoc,symm_trans,refl_trans]
@[simp] theorem ZO {x' y':X} (p:qv x y) (hx:x' = x) (hy:y' = y) :
    (p.cast hx hy).symm = p.symm.cast hy hx:=by
  subst hx hy; simp
@[simp] theorem ZF {x' y' z':X} (p:qv x y) (q:qv y z) (hx:x' = x) (hy:y' = y) (hz:z' = z) :
    (p.cast hx hy).trans (q.cast hy hz) = (p.trans q).cast hx hz:=by
  subst hx hy hz; simp
def w6 {o:X} (a:qv o x) (b:qv o y) (p:qv x y):qO X o :=
  op (FundamentalGroup.fromPath ((a.trans p).trans b.symm))
namespace qO
def zi (g:qO X x):qv x x:=FundamentalGroup.toPath g.unop
def mk (g:qv x x):qO X x:=op (FundamentalGroup.fromPath g)
@[simp] theorem WI (x:X):zi (1:qO X x) = refl x:=rfl
@[simp] theorem mk_refl (x:X):mk (refl x) = 1:=rfl
@[simp] theorem WQ (p:qv x x):zi (mk p) = p:=rfl
@[simp] theorem WR (p:qO X x):mk (zi p) = p:=rfl
theorem ext {g h:qO X x} (e:zi g = zi h):g = h:=congrArg mk e
lemma mk_injective:Function.Injective (mk (x:=x)):=fun _ _ h => congrArg zi h
@[simp] theorem WJ (g h:qO X x):zi (g * h) = (zi g).trans (zi h):=rfl
@[simp] theorem WK (g h:qv x x):mk (g.trans h) = mk g * mk h:=rfl
@[simp] theorem WL (g:qO X x):zi g⁻¹ = (zi g).symm:=rfl
@[simp] theorem mk_symm (g:qv x x):mk g.symm = (mk g)⁻¹:=rfl
end qO
@[simp] theorem ZP {o:X} (a:qv o x) (b:qv o y) (p:qv x y) :
    qO.zi (w6 a b p) = (a.trans p).trans b.symm:=rfl
@[simp] theorem Qg (p:qv x y):w6 p p (refl y) = 1:=by apply qO.ext; simp
lemma yH {o:X} (a:qv o x) (b:qv o y) (c:qv o z)
    (p:qv x y) (q:qv y z) :
    w6 a c (p.trans q) = w6 a b p * w6 b c q:=by apply qO.ext; simp
@[simp] theorem WE {o:X} (a:qv o x) (b:qv o y) (p:qv x y) :
    w6 b a p.symm = (w6 a b p)⁻¹:=by apply qO.ext; simp
def yI (p:qv x y):qO X y ≃* qO X x where
  toFun a:=w6 p p (qO.zi a)
  invFun a:=w6 p.symm p.symm (qO.zi a)
  left_inv a:=by apply qO.ext; simp
  right_inv a:=by apply qO.ext; simp
  map_mul' a b:=yH p p p _ _
@[simp] lemma Zx (p:qv x y) (a:qO X y):yI p a = w6 p p (qO.zi a):=rfl
end
end AlgebraicTopology.qT
end
end OAI
end
section
namespace OAI
section
namespace AlgebraicTopology.qT
open Set unitInterval
open Path.Homotopic.Quotient
variable {X G ι:Type*} [TopologicalSpace X] [Group G]
noncomputable section
abbrev subtypeMap (U:Set X):C(U,X):=⟨Subtype.val,continuous_subtype_val⟩
abbrev inclusion {U V:Set X} (h:U⊆V):C(U,V):=⟨Set.inclusion h,continuous_inclusion h⟩
@[simp] lemma inclusion_apply_coe {U V:Set X} (h:U⊆V) (z:U) :
    (inclusion h z:X) = z:=rfl
variable {U:ι → Set X}
abbrev y8 {X:Type*} [TopologicalSpace X] (x:X):=∀ y:X,qv x y
variable {x:X}
def kK (P:y8 x):Transport X (qO X x) :=
  .Wb (fun {_ _} p => w6 (P _) (P _) p) (fun _ => Qg ..) (fun a b => yH _ _ _ a b)
@[simp] theorem vN (P:y8 x) {y z:X} (a:qv y z) :
    (kK P).eval a = w6 (P _) (P _) a:=Transport.Zi _ _ _ _
theorem Transport.xc (P:y8 x) (a:qO X x) :
    (kK P).rep x a = yI (P x) a:=vN _ _
end
end AlgebraicTopology.qT
end
end OAI
end
section
namespace OAI
section
namespace AlgebraicTopology.qT
open Path.Homotopic.Quotient
open Set
variable {W X Y Z:Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {x y z:X}
noncomputable section
end
end AlgebraicTopology.qT
end
end OAI
end
section
namespace OAI
section
namespace AlgebraicTopology.qT
open Set Function unitInterval
open Path.Homotopic.Quotient
noncomputable section
variable {W X Y Z:Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {G H J:Type*} [Group G] [Group H] [Group J]
def zi (c:wC X):qv (c 0) (c 1):=Path.Homotopic.Quotient.mk (ko c)
def xZ [PathConnectedSpace X] (a b:X):qv a b :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a b)
def wa [PathConnectedSpace X] (x:X):y8 x:=by
  classical
  exact fun u => if h:u = x then (refl x).cast rfl h else xZ x u
lemma y9 [PathConnectedSpace X] (x:X) :
    wa x x = refl x:=by simp [wa]
namespace Transport
variable (T A B:Transport X G)
def xB (f:G →* H):Transport X H where
  read c:=f (T.read c)
  const x:=by rw [T.const,map_one]
  split:=by intro c t; rw [T.split c t,map_mul]
  square:=by intro r; rw [← map_mul,T.square,map_mul]
lemma QF (f:G →* H) {x y:X} (a:qv x y):(T.xB f).eval a = f
    (T.eval a):=by
  induction a using Path.Homotopic.Quotient.ind with | mk a => rfl
lemma QV (x:X) (f:G →* H):(T.xB f).rep x = f.comp (T.rep x) :=
  MonoidHom.ext fun g => T.QF f (qO.zi g)
lemma Qa [PathConnectedSpace X] (x:X) :
    (kK (wa x)).rep x = MonoidHom.id _:=by
  apply MonoidHom.ext; intro a
  rw [xc,y9]
  apply qO.ext; simp
variable {A T B}
variable (T)
variable {T} {u v w:X → G}
namespace WX
end WX
variable {r s:C(Y,X)}
namespace Q0
end Q0
end Transport
end
end AlgebraicTopology.qT
end
end OAI
end
section
namespace OAI
section
namespace AlgebraicTopology.qT.Transport
open Set Function unitInterval Subgroup
open Path.Homotopic.Quotient
noncomputable section
variable {W X Y Z:Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
 [TopologicalSpace Z]
 {G H J:Type*} [Group G] [Group H] [Group J]
variable {S T A:Transport X G} {K:Subgroup G} {u:X → G} {a b:X}
end
end AlgebraicTopology.qT.Transport
end
end OAI
end
section
namespace OAI
section
noncomputable section
namespace AlgebraicTopology.qT
open Function Set Filter Topology TopologicalSpace unitInterval Transport
open Path.Homotopic.Quotient (refl trans)
universe u v w
variable {X:Type u} {G:X → Type v} {U:Type w} [TopologicalSpace X] {ι:Type*}
variable {O:ι → Set X}
namespace vy
variable [SimplyConnectedSpace X]
end vy
end AlgebraicTopology.qT
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
namespace AlgebraicTopology.q6.qR
open Function Metric Set Filter Topology TopologicalSpace ContinuousMap q3 q3.Subcomplex zy qT
open scoped unitInterval
universe u v
variable {k:Type u} [CommRing k] {X:Type v} [TopologicalSpace X] [T2Space X]
 {K L M Ω U':Set X} {n m:ℕ} {z:q7 k X n}
 {x:X} {P:z2 X m}
namespace zd
variable (s:zd k n K) (p:(chain k X).Cycle z)
include s p
end zd
namespace z2
variable (p:z2 X m)
variable (z':q7 k X m) (h:(chain k X).Cycle z')
end z2
namespace Section
variable (P':z2 X n)
end Section
end AlgebraicTopology.q6.qR
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
namespace AlgebraicTopology.q6.qR
open Function Metric Set Filter Topology TopologicalSpace ContinuousMap q3 q3.Subcomplex zy LinearMap
open scoped unitInterval
universe u v
variable {k:Type u} [CommRing k] {X:Type v} [TopologicalSpace X]
 {K:Set X} {x y:X} {n m:ℕ} {z:q7 k X n}
abbrev k3 (X:Type v) [TopologicalSpace X]:(chain k X).Hom
    (zY k (Set.univ:Set X)):=(qE k (Set.univ:Set X)).quotientMap
lemma kD {y:q7 k X n} (h:0<n)
    (e:y∈(qE k Set.univ).S):y = 0:=by
 cases n with
 | zero => omega
 | succ n => exact (je y).mp (by simpa only [qE,compl_univ] using! e)
lemma jS (h:0<n) (e:(qE k Set.univ).qc z) :
    (chain k X).qx z:=by
 obtain ⟨y,H⟩:=qS.mp e; exact ⟨y,sub_eq_zero.mp (kD h H)⟩
lemma yc (h:1<n):Bijective
    ((k3 (k:=k) X).homologyMap n):=by
 refine ⟨(k3 X).injective_iff.mpr (fun x _ E => jS (by omega) E),(k3 X).surjective_iff.mpr ?_⟩
 intro y hy; obtain ⟨z,rfl⟩:=(qE k (Set.univ:Set X)).exists_lift y; change (qE k Set.univ).ql z at hy
 refine ⟨z,?_,by dsimp only [k3]; rw [sub_self]; exact qx.zero⟩
 cases n with
 | zero => omega
 | succ n => exact (Cycle.qG _).mpr (kD (by omega) (((qE _ Set.univ).zg _).mp hy))
variable [T2Space X] (P:z2 X m) [CompactSpace X]
include P
lemma ys (e:m+1<n):(chain k X).qK n:=by
 rw [(k3 (k:=k) X).qJ (yc (by omega:1<n)),yN]
 exact fun _ c => qo.W9 (Frame.wO P) e c (yG P isCompact_univ)
variable [SimplyConnectedSpace X]
end AlgebraicTopology.q6.qR
end
end
end OAI
end
end
-- END MODULE oai_lib.lean

-- MODULE nerve.lean : OaiLib
section
noncomputable section
namespace M507
open OAI.AlgebraicTopology OAI.AlgebraicTopology.q3
  OAI.AlgebraicTopology.q3.Subcomplex OAI.AlgebraicTopology.qb
  OAI.AlgebraicTopology.q6 Function
universe u v w w'
section Carrier
variable {k:Type u} [CommRing k] {A:qb.{v}} {B:q3.{u,w} k}
theorem v5 (Car:∀ n,A.C n → B.Subcomplex) (f0:(A.chain k).M 0 →ₗ[k] B.M 0)
    (hmono:∀ n i (x:A.C (n+1)),z7 (Car n (A.face i x)) (Car (n+1) x))
    (hvan:∀ n (x:A.C (n+1)) m,(Car (n+1) x).complex.qK m)
    (h0:∀ x:A.C 0,f0 (qn x)∈(Car 0 x).S) :
    ∃ φ:(A.chain k).Hom B,(∀ x,φ.f (n:=0) x = f0 x) ∧
      ∀ n (x:A.C n),φ.f (qn x)∈(Car n x).S:=by
  classical
  let St (n:ℕ):={g:(A.chain k).M n →ₗ[k] B.M n //
    (∀ x,g (qn x)∈(Car n x).S)∧∀ y,B.Cycle (g ((A.chain k).d y))}
  have step:∀ n (s:St n),∃ t:St (n+1),∀ y,B.d (t.1 y) = s.1 ((A.chain k).d y):=by
    rintro n ⟨g,hg,hc⟩
    have key:∀ x:A.C (n+1),∃ y∈(Car (n+1) x).S,
        B.d y = g ((A.chain k).d (qn x)):=by
      intro x
      have hm:g ((A.chain k).d (qn x))∈(Car (n+1) x).S:=by
        rw [kp,map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [map_smul]; exact Submodule.smul_mem _ _ (hmono n i x _ (hg _))
      obtain ⟨y,hy⟩:=hvan n x n (⟨_,hm⟩:(Car (n+1) x).complex.M n)
        (((Car (n+1) x).cycle hm).2 (hc _))
      exact ⟨y.1,y.2,congrArg Subtype.val hy⟩
    choose y hy hd using key
    have hdd:∀ z,B.d (qF (k:=k) y z) = g ((A.chain k).d z):=fun z =>
      DFunLike.congr_fun (show B.d ∘ₗ qF (k:=k) y = g ∘ₗ (A.chain k).d from
        w0 fun x => by
          rw [LinearMap.comp_apply,LinearMap.comp_apply,wR,hd]) z
    exact ⟨⟨qF y,fun x => by rw [wR]; exact hy x,fun z =>
      (Cycle.qG _).2 (by rw [hdd,(A.chain k).sq,map_zero])⟩,hdd⟩
  choose stp hstp using step
  let s:∀ n,St n:=fun n => Nat.rec ⟨f0,h0,fun _ => Cycle.degree_zero _⟩ (fun n s => stp n s) n
  exact ⟨⟨fun {n} => (s n).1,fun {n} y => hstp n (s n) y⟩,fun _ => rfl,fun n x => (s n).2.1 x⟩
theorem xC (Car:∀ n,A.C n → B.Subcomplex) (φ ψ:(A.chain k).Hom B)
    (hmono:∀ n i (x:A.C (n+1)),z7 (Car n (A.face i x)) (Car (n+1) x))
    (hvan:∀ n (x:A.C (n+1)) m,(Car (n+1) x).complex.qK m)
    (h0:∀ x,φ.f (n:=0) x = ψ.f x)
    (hφ:∀ n (x:A.C n),φ.f (qn x)∈(Car n x).S)
    (hψ:∀ n (x:A.C n),ψ.f (qn x)∈(Car n x).S) :
    Nonempty (z5 φ ψ):=by
  classical
  let St (n:ℕ):={g:(A.chain k).M n →ₗ[k] B.M (n+1) //
    (∀ x,g (qn x)∈(Car n x).S) ∧
      ∀ y,B.d (g ((A.chain k).d y)) = φ.f ((A.chain k).d y) - ψ.f ((A.chain k).d y)}
  have step:∀ n (s:St n),∃ t:St (n+1),∀ y:(A.chain k).M (n+1),
      φ.f y - ψ.f y = B.d (t.1 y) + s.1 ((A.chain k).d y):=by
    rintro n ⟨g,hg,hc⟩
    have key:∀ x:A.C (n+1),∃ y∈(Car (n+1) x).S,
        B.d y = φ.f (qn x) - ψ.f (qn x) - g ((A.chain k).d (qn x)):=by
      intro x
      have hm:φ.f (qn x) - ψ.f (qn x) - g ((A.chain k).d (qn x))
          ∈ (Car (n+1) x).S:=by
        refine Submodule.sub_mem _ (Submodule.sub_mem _ (hφ _ _) (hψ _ _)) ?_
        rw [kp,map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [map_smul]; exact Submodule.smul_mem _ _ (hmono n i x _ (hg _))
      obtain ⟨y,hy⟩:=hvan n x (n+1) (⟨_,hm⟩:(Car (n+1) x).complex.M (n+1))
        (((Car (n+1) x).cycle hm).2 ((Cycle.qG _).2 (by
          rw [map_sub,map_sub,φ.comm,ψ.comm,hc,sub_self])))
      exact ⟨y.1,y.2,congrArg Subtype.val hy⟩
    choose y hy hd using key
    have hdd:∀ z,B.d (qF (k:=k) y z) =
        φ.f z - ψ.f z - g ((A.chain k).d z):=fun z =>
      DFunLike.congr_fun (show B.d ∘ₗ qF (k:=k) y =
        φ.f - ψ.f - g ∘ₗ (A.chain k).d from w0 fun x => by
          rw [LinearMap.comp_apply,wR,hd]; rfl) z
    exact ⟨⟨qF y,fun x => by rw [wR]; exact hy x,fun z => by
      rw [hdd,(A.chain k).sq,map_zero,sub_zero]⟩,fun z => by rw [hdd,sub_add_cancel]⟩
  choose stp hstp using step
  let s:∀ n,St n:=fun n => Nat.rec ⟨0,fun x => Submodule.zero_mem _,fun y => by
    rw [LinearMap.zero_apply,map_zero,h0,sub_self]⟩ (fun n s => stp n s) n
  exact ⟨⟨fun {n} => (s n).1,fun x => by
    change _ = B.d ((0:(A.chain k).M 0 →ₗ[k] B.M 1) x)
    rw [LinearMap.zero_apply,map_zero,h0,sub_self],fun {n} y => hstp n (s n) y⟩⟩
end Carrier
section OrderComplex
variable (P:Type v) [PartialOrder P]
def OC:qb.{v} where
  C n:={a:Fin n → P // StrictMono a}
  face i a:=⟨a.1 ∘ i.succAbove,a.2.comp (Fin.strictMono_succAbove i)⟩
  face_comm i j x:=Subtype.ext ((Tuple P).face_comm i j x.1)
variable {P} (k:Type u) [CommRing k]
def sub (J:Set P):Subcomplex ((OC P).chain k) :=
  qb.xr (A:=OC P) (fun _ => {a | ∀ i,a.1 i∈J}) (fun _ i _ h j => h (i.succAbove j))
variable {k}
lemma QW {J K:Set P} (h:J⊆K):z7 (sub k J) (sub k K) :=
  fun _ => qb.mono _ _ fun _ hx i => h (hx i)
lemma sub_inter (J K:Set P):(sub k J).inter (sub k K) = sub k (J ∩ K):=by
  apply Subcomplex.ext; intro n
  refine (qb.W2 (A:=OC P) (k:=k) _ _).symm.trans (congrArg _ ?_)
  ext a; exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩
lemma Wr {J : Set P} {s : P} (hJ : IsUpperSet J) (hs : Minimal (· ∈ J) s) :
    (sub k (J \ {s})).plus (sub k (Set.Ici s)) = sub k J:=by
  apply Subcomplex.ext; intro n
  refine (qb.carrier_union (A:=OC P) (k:=k) _ _).symm.trans (congrArg _ ?_)
  ext a; constructor
  · rintro (h | h) i
    · exact (h i).1
    · exact hJ (h i) hs.1
  · intro h
    by_cases hm:∃ i,a.1 i = s
    · obtain ⟨i,rfl⟩ := hm
      right; intro j
      rcases le_total i j with hij | hij
      · exact a.2.monotone hij
      · exact hs.2 (h j) (a.2.monotone hij)
    · left; intro i; exact ⟨h i,fun e => hm ⟨i,e⟩⟩
lemma wD {s:P} {n:ℕ} {a:Fin n → P} (ha:StrictMono a) (h:∀ i,s < a i) :
    StrictMono (Fin.cons s a:Fin (n+1) → P):=by
  intro i j hij
  induction i using Fin.cases with
  | zero => induction j using Fin.cases with
    | zero => exact absurd hij (lt_irrefl _)
    | succ j => simpa using h j
  | succ i => induction j using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero _)
    | succ j => simpa using ha (Fin.succ_lt_succ_iff.1 hij)
open Classical in
def coneOp (s:P) (n:ℕ):((OC P).chain k).M n →ₗ[k] ((OC P).chain k).M (n+1) :=
  qF (A:=OC P) fun a => if h:∀ i,s < a.1 i then
    qn (A:=OC P) ⟨Fin.cons s a.1,wD a.2 h⟩ else 0
lemma jd {s:P} {n:ℕ} (a:(OC P).C n) (h:∀ i,s < a.1 i) :
    coneOp (k:=k) s n (qn a) =
      qn (A:=OC P) ⟨Fin.cons s a.1,wD a.2 h⟩:=by
  rw [coneOp,wR,dif_pos h]
lemma vs {s:P} {n:ℕ} (a:(OC P).C n) (h:¬ ∀ i,s < a.1 i) :
    coneOp (k:=k) s n (qn a) = 0:=by
  rw [coneOp,wR,dif_neg h]
lemma W3 (s:P) (x:((OC P).chain k).M 0) :
    ((OC P).chain k).d (coneOp s 0 x) = x:=by
  refine DFunLike.congr_fun (show ((OC P).chain k).d ∘ₗ coneOp s 0 = LinearMap.id from
    w0 fun a => ?_) x
  rw [LinearMap.comp_apply,jd a (fun i => i.elim0)]
  erw [kp]
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero,pow_zero,one_smul,LinearMap.id_apply]
  exact congrArg _ (Subtype.ext (funext fun i => i.elim0))
lemma W4 (s:P) {n:ℕ} (a:(OC P).C (n+1)) (hs:∀ i,s≤ a.1 i) :
    ((OC P).chain k).d (coneOp s (n+1) (qn a)) +
      coneOp s n (((OC P).chain k).d (qn a)) = qn a:=by
  by_cases h:∀ i,s < a.1 i
  · rw [jd a h,kp]
    erw [kp]
    rw [Fin.sum_univ_succ,map_sum]
    have h0:(OC P).face 0 ⟨Fin.cons s a.1,wD a.2 h⟩ = a :=
      Subtype.ext (funext fun i => by simp [OC])
    have h1:∀ i:Fin (n+1),(OC P).face i.succ ⟨Fin.cons s a.1,wD a.2 h⟩ =
        ⟨Fin.cons s ((OC P).face i a).1,
          wD ((OC P).face i a).2 fun j => h (i.succAbove j)⟩:=fun i =>
      Subtype.ext (Tuple.QX i a.1 s)
    rw [h0]
    simp only [Fin.val_zero,pow_zero,one_smul,map_smul,h1]
    have h2:∀ i:Fin (n+1),coneOp (k:=k) s n (qn ((OC P).face i a)) =
        qn (A:=OC P) ⟨Fin.cons s ((OC P).face i a).1,
          wD ((OC P).face i a).2 fun j => h (i.succAbove j)⟩:=fun i =>
      jd _ fun j => h (i.succAbove j)
    simp only [h2,Fin.val_succ,pow_succ,mul_neg,mul_one,neg_smul,Finset.sum_neg_distrib]
    abel
  · have h0 : a.1 0 = s := by
      push Not at h
      obtain ⟨i,hi⟩:=h
      exact le_antisymm ((a.2.monotone (Fin.zero_le i)).trans
        (((hs i).lt_or_eq.resolve_left hi).ge)) (hs 0)
    rw [vs a h,map_zero,zero_add,kp,map_sum,Fin.sum_univ_succ,
      Finset.sum_eq_zero,add_zero]
    · have h1 : ∀ j,s < ((OC P).face 0 a).1 j := fun j => by
        rw [← h0]; exact a.2 (by simp [Fin.succAbove,Fin.lt_def])
      rw [map_smul,jd _ h1]
      simp only [Fin.val_zero,pow_zero,one_smul]
      refine congrArg _ (Subtype.ext (funext fun i => ?_))
      refine Fin.cases ?_ (fun j => ?_) i
      · exact h0.symm
      · simp [OC]
    · intro i _
      rw [map_smul,vs,smul_zero]
      intro hj
      have hn:0 < n:=i.pos
      have:=hj ⟨0,hn⟩
      have e:(i.succ).succAbove (⟨0,hn⟩:Fin n) = 0:=by
        rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])]; rfl
      change s < a.1 ((i.succ).succAbove ⟨0,hn⟩) at this
      rw [e,h0] at this
      exact lt_irrefl _ this
lemma vS {J:Set P} {s:P} (hs:s∈J) (hJ:∀ t∈J,s≤ t) (m:ℕ) :
    (sub k J).complex.qK m:=by
  rintro ⟨x,hx⟩ hc
  have hmem:coneOp s m x∈(sub k J).S:=by
    refine qb.wT (A:=OC P) {a | ∀ i,a.1 i∈J} (coneOp s m) (sub k J).S
      (fun a ha => ?_) hx
    by_cases h:∀ i,s < a.1 i
    · rw [jd a h]
      exact qb.zo _ (fun i => Fin.cases hs (fun j => ha j) i)
    · rw [vs a h]; exact Submodule.zero_mem _
  refine ⟨⟨_,hmem⟩,Subtype.ext ?_⟩
  change ((OC P).chain k).d (coneOp s m x) = x
  cases m with
  | zero => exact W3 s x
  | succ n =>
    have h1:(((OC P).chain k).d ∘ₗ coneOp s (n+1) + coneOp s n ∘ₗ ((OC P).chain k).d) x =
        LinearMap.id (R:=k) x :=
      qb.Ws (A:=OC P) {a | ∀ i,a.1 i∈J} _ _
        (fun a ha => W4 s a fun i => hJ _ (ha i)) hx
    have hd:((OC P).chain k).d x = 0 :=
      (Cycle.qG _).1 (((sub k J).cycle hx).1 hc)
    rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,hd,map_zero,
      add_zero] at h1
    exact h1
end OrderComplex
section Quasi
variable {k:Type u} [CommRing k] {A B C D:q3 k}
lemma vt (f:A.Hom B) (hA:∀ n,A.qK n) (hB:∀ n,B.qK n) :
    f.QuasiIso:=fun n =>
  ⟨fun x y _ => ((wk.1 (hA n)) x).trans ((wk.1 (hA n)) y).symm,
    fun y => ⟨0,by rw [map_zero,wk.1 (hB n) y]⟩⟩
lemma kM {f:A.Hom B} {T T':A.Subcomplex} {U U':B.Subcomplex} (hT:T = T')
    (hU:U = U') (h:T.za U f) (h':T'.za U' f) (q:(z6 h).QuasiIso) :
    (z6 h').QuasiIso:=by subst hT hU; exact q
def Ww (f:A.Hom C) (g:B.Hom D):(A.directSum B).Hom (C.directSum D) :=
  directSum.mk ((directSum.π₁ A B).compose f) ((directSum.π₂ A B).compose g)
lemma ZB (E:q3.{u,w} k) (F:q3.{u,w'} k) {n:ℕ}
    (x:(E.directSum F).M n):(E.directSum F).Cycle x ↔ E.Cycle x.1∧F.Cycle x.2:=by
  cases n with
  | zero => exact ⟨fun _ => ⟨Cycle.degree_zero _,Cycle.degree_zero _⟩,fun _ => Cycle.degree_zero _⟩
  | succ n =>
    rw [Cycle.qG,Cycle.qG,Cycle.qG]
    exact Prod.ext_iff
lemma Qd {f:A.Hom C} {g:B.Hom D} (hf:f.QuasiIso) (hg:g.QuasiIso) :
    (Ww f g).QuasiIso:=by
  intro n
  constructor
  · refine (Hom.injective_iff _).2 fun x hx ⟨y,hy⟩ => ?_
    obtain ⟨a,ha⟩:=(f.injective_iff.1 (hf n).1) x.1 ((ZB _ _ x).1 hx).1 ⟨y.1,congrArg Prod.fst hy⟩
    obtain ⟨b,hb⟩:=(g.injective_iff.1 (hg n).1) x.2 ((ZB _ _ x).1 hx).2 ⟨y.2,congrArg Prod.snd hy⟩
    exact ⟨(a,b),Prod.ext ha hb⟩
  · refine (Hom.surjective_iff _).2 fun x hx => ?_
    have hx':=(ZB C D x).1 hx
    obtain ⟨a,ha,ya,hya⟩:=f.surjective_iff.1 (hf n).2 x.1 hx'.1
    obtain ⟨b,hb,yb,hyb⟩:=g.surjective_iff.1 (hg n).2 x.2 hx'.2
    exact ⟨(a,b),(ZB A B (a,b)).2 ⟨ha,hb⟩,(ya,yb),Prod.ext hya hyb⟩
end Quasi
section Nerve
variable {P:Type v} [PartialOrder P] {k:Type u} [CommRing k] {X:Type w} [TopologicalSpace X]
lemma Ze (φ:((OC P).chain k).Hom (chain k X))
    (hφ0:∀ x,φ.f (n:=0) (qn x) = basis default)
    (h:(sub k (∅ : Set P)).za (q5 k (∅ : Set X)) φ) :
    (z6 h).QuasiIso:=by
  refine Hom.zz _ fun n => ?_
  cases n with
  | zero =>
    let a0:(OC P).C 0:=⟨Fin.elim0,fun i => i.elim0⟩
    have hu:∀ a:(OC P).C 0,a = a0:=fun a => Subtype.ext (funext fun i => i.elim0)
    let g:((OC P).chain k).M 0 →ₗ[k] (chain k X).M 0 :=
      (Finsupp.lsingle (default:Simplex X 0)).comp (Finsupp.lapply a0)
    have hg:φ.f = g:=w0 fun x => by
      rw [hφ0,hu x]
      change _ = (Finsupp.single default ((Finsupp.single a0 1:(OC P).C 0 →₀ k) a0) :
        Simplex X 0 →₀ k)
      rw [Finsupp.single_eq_same]
    constructor
    · intro x y hxy
      have h1:φ.f x.1 = φ.f y.1:=congrArg Subtype.val hxy
      rw [hg] at h1
      refine Subtype.ext (Finsupp.ext fun a => ?_)
      have h2:(Finsupp.single default ((show (OC P).C 0 →₀ k from x.1) a0) :
          Simplex X 0 →₀ k) default = (Finsupp.single default
          ((show (OC P).C 0 →₀ k from y.1) a0):Simplex X 0 →₀ k) default :=
        DFunLike.congr_fun (F:=Simplex X 0 →₀ k) h1 default
      rw [hu a]
      rwa [Finsupp.single_eq_same,Finsupp.single_eq_same] at h2
    · intro y
      refine ⟨⟨Finsupp.single a0 ((show Simplex X 0 →₀ k from y.1) default),?_⟩,Subtype.ext ?_⟩
      · exact (Finsupp.mem_supported k _).2 fun a _ i => i.elim0
      · change φ.f _ = y.1
        rw [hg]
        refine Finsupp.ext fun b => ?_
        have hb:b = (default:Simplex X 0):=Subsingleton.elim (α:=Simplex X 0) _ _
        rw [hb]
        change (Finsupp.single default ((Finsupp.single a0 _:(OC P).C 0 →₀ k) a0) :
          Simplex X 0 →₀ k) default = _
        rw [Finsupp.single_eq_same,Finsupp.single_eq_same]
  | succ n =>
    have hs:Subsingleton ((sub k (∅ : Set P)).complex.M (n+1)):=⟨fun x y => by
      have:∀ z:(sub k (∅ : Set P)).complex.M (n+1),z.1 = 0:=fun z => by
        have hz:=z.2
        refine Finsupp.support_eq_empty.1 (Finset.eq_empty_iff_forall_notMem.2 fun a ha => ?_)
        exact (Finsupp.mem_supported k _).1 hz ha 0
      exact Subtype.ext ((this x).trans (this y).symm)⟩
    have ht:∀ z:(q5 k (∅ : Set X)).complex.M (n+1),z = 0:=fun z =>
      Subtype.ext ((je z.1).1 z.2)
    exact ⟨fun x y _ => hs.elim x y,fun y => ⟨0,by rw [ht y,map_zero]⟩⟩
theorem nerve [Finite P] (U:P → Set X) (hanti:Antitone U) (hop:∀ s,IsOpen (U s))
    (hvan:∀ s m,(q5 k (U s)).complex.qK m)
    (hbas:∀ s t x,x∈U s → x∈U t → ∃ r,s≤ r∧t≤ r∧x∈U r) :
    ∃ φ:((OC P).chain k).Hom (chain k X),∀ J:Set P,IsUpperSet J →
      ∃ h:(sub k J).za (q5 k (⋃ s∈J,U s)) φ,
        (z6 h).QuasiIso:=by
  classical
  obtain ⟨φ,hφ0,hφ⟩:=v5 (k:=k) (A:=OC P) (B:=chain k X)
    (fun n a => q5 k (if h:0 < n then U (a.1 ⟨0,h⟩) else ∅))
    (qF fun _ => basis default)
    (by
      intro n i x; apply contained
      by_cases hn:0 < n
      · rw [dif_pos hn,dif_pos (Nat.succ_pos n)]
        exact hanti (x.2.monotone (Fin.zero_le _))
      · rw [dif_neg hn]; exact Set.empty_subset _)
    (by intro n x m; rw [dif_pos (Nat.succ_pos n)]; exact hvan _ m)
    (fun x => j6 _)
  have hφ0':∀ x,φ.f (n:=0) (qn x) = basis default:=fun x => by
    rw [hφ0,wR]
  have hmaps:∀ (J:Set P) (Y:Set X),(∀ s∈J,U s⊆Y) →
      (sub k J).za (q5 k Y) φ:=by
    intro J Y hY n
    refine qb.wT (A:=OC P) {a | ∀ i,a.1 i∈J} φ.f _ fun a ha => ?_
    refine contained ?_ n (hφ n a)
    split_ifs with hn
    · exact hY _ (ha _)
    · exact Set.empty_subset _
  refine ⟨φ,fun J hJ => ⟨hmaps J _ fun s hs => Set.subset_biUnion_of_mem hs,?_⟩⟩
  induction hN : J.ncard using Nat.strong_induction_on generalizing J with
  | _ N ih =>
  rcases J.eq_empty_or_nonempty with rfl | hne
  · exact kM rfl (congrArg _ (by simp)) (hmaps ∅ ∅ (by simp)) _
      (Ze φ hφ0' _)
  · obtain ⟨s,hs⟩ := J.toFinite.exists_minimal hne
    have hJ0:IsUpperSet (J \ {s}):=by
      rintro t u htu ⟨ht,hts⟩
      refine ⟨hJ htu ht,fun hus => hts ?_⟩
      have hle:t≤ s:=htu.trans_eq hus
      exact le_antisymm hle (hs.2 ht hle)
    have hc0:(J \ {s}).ncard < N:=hN ▸ Set.ncard_diff_singleton_lt_of_mem hs.1 J.toFinite
    have hsub:Set.Ioi s⊆J \ {s}:=fun t ht => ⟨hJ (le_of_lt ht) hs.1,ne_of_gt ht⟩
    have hc1:(Set.Ioi s).ncard < N :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_lt hc0
    have q0:=ih _ hc0 (J \ {s}) hJ0 rfl
    have q1:=ih _ hc1 (Set.Ioi s) (isUpperSet_Ioi s) rfl
    set Y0 : Set X := ⋃ t ∈ J \ {s},U t with hY0
    have hY0o:IsOpen Y0:=isOpen_biUnion fun t _ => hop t
    have h1:(sub k (J \ {s})).za (q5 k Y0) φ :=
      hmaps _ _ fun s hs => Set.subset_biUnion_of_mem hs
    have h2:(sub k (Set.Ici s)).za (q5 k (U s)) φ :=
      hmaps _ _ fun t ht => hanti ht
    have hi:((sub k (J \ {s})).inter (sub k (Set.Ici s))).za
        ((q5 k Y0).inter (q5 k (U s))) φ :=
      fun n x hx => ⟨h1 n hx.1,h2 n hx.2⟩
    have hp:((sub k (J \ {s})).plus (sub k (Set.Ici s))).za
        ((q5 k Y0).plus (q5 k (U s))) φ:=fun n =>
      sup_le ((h1 n).trans (Submodule.comap_mono (kU _ _ n)))
        ((h2 n).trans (Submodule.comap_mono (jf _ _ n)))
    have eP:(sub k (J \ {s})).inter (sub k (Set.Ici s)) = sub k (Set.Ioi s):=by
      rw [sub_inter]; congr 1; ext t
      exact ⟨fun h => lt_of_le_of_ne h.2 (Ne.symm h.1.2),fun h => ⟨hsub h,le_of_lt h⟩⟩
    have eX:(q5 k Y0).inter (q5 k (U s)) =
        q5 k (⋃ t∈Set.Ioi s,U t):=by
      rw [← meet]; congr 1; ext x
      simp only [hY0,Set.mem_inter_iff,Set.mem_iUnion,exists_prop]
      constructor
      · rintro ⟨⟨t,ht,hx⟩,hxs⟩
        obtain ⟨r,hsr,htr,hxr⟩:=hbas s t x hxs hx
        exact ⟨r,lt_of_le_of_ne hsr (Ne.symm (hJ0 htr ht).2),hxr⟩
      · rintro ⟨t,ht,hx⟩
        exact ⟨⟨t,hsub ht,hx⟩,hanti (le_of_lt ht) hx⟩
    have qi:(z6 hi).QuasiIso:=kM eP.symm eX.symm _ hi q1
    have qs:(z6 h2).QuasiIso:=vt _
      (vS (Set.self_mem_Ici) fun t ht => ht) (hvan s)
    have qd:=Qd q0 qs
    have qp:(z6 hp).QuasiIso :=
      ShortExact.jG (xD _ _) (xD _ _)
        (p:=z6 hi) (q:=Ww (z6 h1) (z6 h2))
        (Hom.ext _ _ fun _ _ => rfl)
        (Hom.ext _ _ fun n x => Subtype.ext (by
          change φ.f x.1.1 + (0 - φ.f x.2.1) = φ.f (x.1.1 + (0 - x.2.1))
          rw [map_add,map_sub,map_zero])) qi qd
    have qa:=(wb (k:=k) (A:=Y0) (B:=U s)
      (by rw [hY0o.interior_eq,(hop s).interior_eq])).quasiIso
    have qf:=qp.comp qa
    have eU:Y0 ∪ U s = ⋃ t∈J,U t:=by
      ext x
      simp only [hY0,Set.mem_union,Set.mem_iUnion,exists_prop]
      constructor
      · rintro (⟨t,ht,hx⟩ | hx)
        exacts [⟨t,ht.1,hx⟩,⟨s,hs.1,hx⟩]
      · rintro ⟨t,ht,hx⟩
        by_cases e:t = s
        · exact Or.inr (e ▸ hx)
        · exact Or.inl ⟨t,⟨ht,e⟩,hx⟩
    have hp':((sub k (J \ {s})).plus (sub k (Set.Ici s))).za
        (q5 k (Y0 ∪ U s)) φ:=fun n x hx => yg _ _ n (hp n hx)
    have e:(z6 hp).compose (wc (yg Y0 (U s))) =
        z6 hp':=Hom.ext _ _ fun _ _ => rfl
    have qf':(z6 hp').QuasiIso:=e ▸ qf
    exact kM (Wr hJ hs) (congrArg _ eU) hp' _ qf'
lemma Qy:(sub k (Set.univ:Set P)).inclusion.QuasiIso :=
  Hom.zz _ fun _ => ⟨Subtype.val_injective,fun x =>
    ⟨⟨x,(Finsupp.mem_supported k _).2 fun _ _ _ => Set.mem_univ _⟩,rfl⟩⟩
theorem vu [Finite P] (U:P → Set X) (hanti:Antitone U) (hop:∀ s,IsOpen (U s))
    (hvan:∀ s m,(q5 k (U s)).complex.qK m)
    (hbas:∀ s t x,x∈U s → x∈U t → ∃ r,s≤ r∧t≤ r∧x∈U r)
    (hcov:∀ x,∃ s,x∈U s) :
    ∃ φ:((OC P).chain k).Hom (chain k X),φ.QuasiIso:=by
  obtain ⟨φ,hφ⟩:=nerve (k:=k) U hanti hop hvan hbas
  obtain ⟨h,hq⟩:=hφ Set.univ isUpperSet_univ
  have hX:(⋃ s∈(Set.univ:Set P),U s) = Set.univ :=
    Set.eq_univ_of_forall fun x => by simpa using hcov x
  have h':(sub k (Set.univ:Set P)).za (q5 k (Set.univ:Set X)) φ :=
    fun n x hx => wE _
  have hq':(z6 h').QuasiIso:=kM rfl (congrArg _ hX) h h' hq
  refine ⟨φ,fun n => ?_⟩
  have e:=congrArg (fun T => T.homologyMap n)
    (xi h':_ = (sub k (Set.univ:Set P)).inclusion.compose φ)
  simp only [Hom.homologyMap_comp] at e
  have hb:Bijective ((φ.homologyMap n) ∘ₗ ((sub k (Set.univ:Set P)).inclusion.homologyMap n)) :=
    e ▸ (kN n).comp (hq' n)
  exact (Function.Bijective.of_comp_iff _ (Qy n)).1 hb
theorem Qe [Finite P] (U:P → Set X) (hanti:Antitone U) (hop:∀ s,IsOpen (U s))
    (hvan:∀ s m,(q5 k (U s)).complex.qK m)
    (hbas:∀ s t x,x∈U s → x∈U t → ∃ r,s≤ r∧t≤ r∧x∈U r)
    (hcov:∀ x,∃ s,x∈U s) (hX:∀ n,(chain k X).qK n) (n:ℕ) :
    ((OC P).chain k).qK n:=by
  obtain ⟨φ,hφ⟩:=vu (k:=k) U hanti hop hvan hbas hcov
  exact (φ.qJ (hφ n)).2 (hX n)
theorem yf (J:Set P) (n:ℕ) :
    (sub k J).complex.qK n ↔ ((OC J).chain k).qK n:=by
  let ι:((OC J).chain k).Hom ((OC P).chain k) :=
    qb.map (A:=OC J) (B:=OC P) (f:=fun _ a => ⟨fun i => (a.1 i).1,a.2⟩)
      (fun _ _ _ => rfl)
  have hι:∀ n (a:(OC J).C n),ι.f (qn a) =
      qn (A:=OC P) ⟨fun i => (a.1 i).1,a.2⟩:=fun n a => qb.map_on _
  have hm:∀ n x,ι.f (n:=n) x∈(sub k J).S:=fun n x =>
    qb.kL (A:=OC J) ι.f _ (fun a => by
      rw [hι]; exact qb.zo _ fun i => (a.1 i).2) x
  let ψ:((OC J).chain k).Hom (sub k J).complex :=
    ⟨ι.f.codRestrict _ (hm _),fun x => Subtype.ext (ι.comm x)⟩
  have hψ:ψ.QuasiIso:=Hom.zz _ fun n => by
    let j:(OC J).C n → (OC P).C n:=fun a => ⟨fun i => (a.1 i).1,a.2⟩
    have hj:Injective j:=fun a b h => Subtype.ext (funext fun i =>
      Subtype.ext (congrFun (congrArg Subtype.val h) i))
    have hl:(ι.f:((OC J).chain k).M n →ₗ[k] _) = Finsupp.lmapDomain k k j :=
      w0 fun a => by
        rw [hι]; exact (Finsupp.mapDomain_single (f:=j) (a:=a) (b:=(1:k))).symm
    refine ⟨fun x y h => ?_,fun y => ?_⟩
    · have h1 : ι.f x = ι.f y := congrArg Subtype.val h
      rw [hl] at h1
      exact Finsupp.mapDomain_injective hj h1
    · have hy : y.1 ∈ LinearMap.range (ι.f : ((OC J).chain k).M n →ₗ[k] _) := by
        refine qb.y3 (A:=OC P) {a | ∀ i,a.1 i∈J} (fun a ha => ?_) y.2
        exact ⟨qn (A:=OC J) ⟨fun i => ⟨a.1 i,ha i⟩,fun i j h => a.2 h⟩,hι _ _⟩
      obtain ⟨x,hx⟩:=hy
      exact ⟨x,Subtype.ext hx⟩
  exact (ψ.qJ (hψ n)).symm
end Nerve
end M507
end
end
-- END MODULE nerve.lean

-- MODULE trace.lean : OaiLib
section
noncomputable section
namespace M507
open OAI.AlgebraicTopology OAI.AlgebraicTopology.q3 Function
universe u v
section Exact
variable {k:Type u} [Field k] {U V W:Type*} [AddCommGroup U] [Module k U] [AddCommGroup V]
  [Module k V] [AddCommGroup W] [Module k W] [Module.Finite k V]
lemma yY (ι:U →ₗ[k] V) (π:V →ₗ[k] W) (hι:Injective ι) (hπ:Surjective π)
    (hex:Function.Exact ι π) (u:U →ₗ[k] U) (v:V →ₗ[k] V) (w:W →ₗ[k] W)
    (h1:v ∘ₗ ι = ι ∘ₗ u) (h2:w ∘ₗ π = π ∘ₗ v) :
    LinearMap.trace k V v = LinearMap.trace k U u + LinearMap.trace k W w:=by
  have:=Module.Finite.of_injective ι hι
  have:=Module.Finite.of_surjective π hπ
  obtain ⟨ρ,hρ⟩:=ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hι)
  obtain ⟨σ0,hσ0⟩:=π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
  have hρ':∀ x,ρ (ι x) = x:=fun x => LinearMap.congr_fun hρ x
  have hσ':∀ x,π (σ0 x) = x:=fun x => LinearMap.congr_fun hσ0 x
  have h0:∀ x,π (ι x) = 0:=fun x => hex.apply_apply_eq_zero x
  let σ:W →ₗ[k] V:=σ0 - ι ∘ₗ ρ ∘ₗ σ0
  have hs:∀ x,σ x = σ0 x - ι (ρ (σ0 x)):=fun x => rfl
  have hπσ:π ∘ₗ σ = LinearMap.id:=LinearMap.ext fun x => by
    rw [LinearMap.comp_apply,hs,map_sub,h0,hσ',sub_zero]; rfl
  have hid:ι ∘ₗ ρ + σ ∘ₗ π = LinearMap.id:=LinearMap.ext fun x => by
    obtain ⟨y,hy⟩:=(hex (x - σ (π x))).1 (by
      rw [map_sub,show π (σ (π x)) = π x from LinearMap.congr_fun hπσ (π x),sub_self])
    have h3:ρ (σ (π x)) = 0:=by rw [hs,map_sub,hρ',sub_self]
    have h4:y = ρ x:=by rw [← hρ' y,hy,map_sub,h3,sub_zero]
    change ι (ρ x) + σ (π x) = x
    rw [← h4,hy,sub_add_cancel]
  calc LinearMap.trace k V v = LinearMap.trace k V (v ∘ₗ (ι ∘ₗ ρ + σ ∘ₗ π)):=by
        rw [hid,LinearMap.comp_id]
    _ = LinearMap.trace k V ((v ∘ₗ ι) ∘ₗ ρ) + LinearMap.trace k V ((v ∘ₗ σ) ∘ₗ π):=by
        rw [LinearMap.comp_add,map_add,LinearMap.comp_assoc,LinearMap.comp_assoc]
    _ = LinearMap.trace k U (ρ ∘ₗ (v ∘ₗ ι)) + LinearMap.trace k W (π ∘ₗ (v ∘ₗ σ)):=by
        rw [LinearMap.trace_comp_comm' (v ∘ₗ ι) ρ,LinearMap.trace_comp_comm' (v ∘ₗ σ) π]
    _ = _:=by
        rw [h1,← LinearMap.comp_assoc,hρ,LinearMap.id_comp,← LinearMap.comp_assoc,← h2,
          LinearMap.comp_assoc,hπσ,LinearMap.comp_id]
lemma vG (ι:U →ₗ[k] V) (π:V →ₗ[k] W) (hι:Injective ι) (hπ:Surjective π)
    (hex:Function.Exact ι π) :
    Module.finrank k V = Module.finrank k U + Module.finrank k W:=by
  rw [← LinearMap.finrank_range_add_finrank_ker π,LinearMap.range_eq_top.2 hπ,finrank_top,
    hex.linearMap_ker_eq,LinearMap.finrank_range_of_inj hι,add_comm]
end Exact
lemma telescope {R:Type*} [CommRing R] (t z b h:ℕ → R) (h0:t 0 = z 0)
    (h1:∀ n,t (n+1) = z (n+1) + b n) (h2:∀ n,z n = b n + h n) (N:ℕ) :
    ∑ n∈Finset.range (N+1),(-1)^n * t n =
      ∑ n∈Finset.range (N+1),(-1)^n * h n + (-1)^N * b N:=by
  induction N with
  | zero => simp [h0,h2,add_comm]
  | succ N ih => rw [Finset.sum_range_succ,ih,Finset.sum_range_succ _ (N+1),h1,h2]; ring
section Hopf
variable {k:Type u} [Field k] (A:q3.{u,v} k)
lemma Q1 (n:ℕ):LinearMap.range (A.d (n:=n))≤ A.Z n:=fun _ hx =>
  qx.cycle hx
lemma Wg (n:ℕ):Function.Exact (A.Z (n+1)).subtype (A.d (n:=n)).rangeRestrict:=fun x => by
  rw [← LinearMap.mem_ker,LinearMap.ker_rangeRestrict]
  exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.2⟩
lemma Wh (n:ℕ):Function.Exact (Submodule.inclusion (Q1 A n)) (A.boundary n).mkQ :=
  fun x => by
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨fun h => ⟨⟨x.1,h⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.2⟩
variable [∀ n,Module.Finite k (A.M n)]
theorem vl (f:A.Hom A) (N:ℕ) (hN:Subsingleton (A.M (N+1))) :
    ∑ n∈Finset.range (N+1),(-1)^n * LinearMap.trace k (A.M n) f.f =
      ∑ n∈Finset.range (N+1),(-1)^n * LinearMap.trace k (A.H n) (f.homologyMap n):=by
  let fz (n:ℕ):A.Z n →ₗ[k] A.Z n:=f.f.restrict fun x hx => f.cycle hx
  let fb (n:ℕ):LinearMap.range (A.d (n:=n)) →ₗ[k] LinearMap.range (A.d (n:=n)) :=
    f.f.restrict fun x hx => f.boundary hx
  have h:=telescope (fun n => LinearMap.trace k (A.M n) f.f) (fun n => LinearMap.trace k _ (fz n))
    (fun n => LinearMap.trace k _ (fb n)) (fun n => LinearMap.trace k (A.H n) (f.homologyMap n))
    (by
      have:=yY (A.Z 0).subtype (0:A.M 0 →ₗ[k] PUnit.{1}) Subtype.val_injective
        (fun _ => ⟨0,rfl⟩) (fun x => ⟨fun _ => ⟨⟨x,Cycle.degree_zero x⟩,rfl⟩,fun _ => rfl⟩)
        (fz 0) f.f 0 rfl rfl
      simpa using this)
    (fun n => yY _ _ Subtype.val_injective (LinearMap.surjective_rangeRestrict _)
      (Wg A n) (fz (n+1)) f.f (fb n) rfl
      (LinearMap.ext fun x => Subtype.ext (f.comm x).symm))
    (fun n => yY _ _ (Submodule.inclusion_injective _) (Submodule.mkQ_surjective _)
      (Wh A n) (fb n) (fz n) (f.homologyMap n) rfl rfl) N
  have hb:fb N = 0:=LinearMap.ext fun x => by
    obtain ⟨y,hy⟩:=x.2
    have hx:x = 0:=Subtype.ext (by rw [← hy,hN.elim y 0,map_zero]; rfl)
    rw [hx,map_zero,map_zero]
  simpa [hb] using h
theorem xL (N:ℕ) (hN:Subsingleton (A.M (N+1))) :
    ∑ n∈Finset.range (N+1),(-1:ℤ)^n * Module.finrank k (A.M n) =
      ∑ n∈Finset.range (N+1),(-1:ℤ)^n * Module.finrank k (A.H n):=by
  have h:=telescope (fun n => (Module.finrank k (A.M n):ℤ)) (fun n => Module.finrank k (A.Z n))
    (fun n => Module.finrank k (LinearMap.range (A.d (n:=n)))) (fun n => Module.finrank k (A.H n))
    (by exact_mod_cast (finrank_top k (A.M 0)).symm)
    (fun n => by
      have:=vG (A.Z (n+1)).subtype (A.d (n:=n)).rangeRestrict
        Subtype.val_injective (LinearMap.surjective_rangeRestrict _) (Wg A n)
      exact_mod_cast this)
    (fun n => by
      have:=vG (Submodule.inclusion (Q1 A n)) (A.boundary n).mkQ
        (Submodule.inclusion_injective _) (Submodule.mkQ_surjective _) (Wh A n)
      exact_mod_cast this) N
  have hb:Module.finrank k (LinearMap.range (A.d (n:=N))) = 0:=by
    have:LinearMap.range (A.d (n:=N)) = ⊥:=by
      rw [eq_bot_iff]; rintro _ ⟨y,rfl⟩; rw [hN.elim y 0,map_zero]; exact Submodule.zero_mem _
    rw [this,finrank_bot]
  simpa only [hb,Nat.cast_zero,mul_zero,add_zero] using h
end Hopf
theorem jN {k:Type u} [Field k] (A:q3.{u,v} k)
    [∀ n,Module.Finite k (A.M n)] (f:A.Hom A) (hf:z5 f (.id A)) (N:ℕ)
    (hN:Subsingleton (A.M (N+1))) :
    ∑ n∈Finset.range (N+1),(-1)^n * LinearMap.trace k (A.M n) f.f =
      ∑ n∈Finset.range (N+1),(-1)^n * (Module.finrank k (A.M n):k):=by
  rw [vl A f N hN]
  have h:=vl A (.id A) N hN
  simp only [hf.xT]
  rw [← h]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  exact LinearMap.trace_id k (A.M n)
end M507
end
end
-- END MODULE trace.lean

-- MODULE surf.lean : OaiLib
section
noncomputable section
namespace M507
open OAI.AlgebraicTopology OAI.AlgebraicTopology.q3
  OAI.AlgebraicTopology.q3.Subcomplex OAI.AlgebraicTopology.qb
  OAI.AlgebraicTopology.q6 OAI.AlgebraicTopology.q6.qR
  OAI.AlgebraicTopology.q6.qR.Frame Function
universe u v
section
variable {k:Type u} [CommRing k] {X:Type v} [TopologicalSpace X] {m n:ℕ}
lemma ZK {K:Set X} (w:zd k m K) {z:q7 k X n}
    (hz:(chain k X).Cycle z) {q:X} (hq:q∈K)
    (h:(qE k {q}).qc z):(qE k K).qc z:=by
  have e:(qE k K).ql z:=ql.of hz
  apply (k0 e).mp; apply (w.stalk_iso q hq n).1
  rw [Qu,map_zero]; exact (k0 ..).2 h
lemma null_mono {K L:Set X} (h:K⊆L) {z:q7 k X n}
    (hz:(qE k L).qc z):(qE k K).qc z :=
  hz.mono (zu h)
theorem vO [T2Space X] [CompactSpace X] [PreconnectedSpace X]
    (p:z2 X m) {z:q7 k X (m+1)} (hz:(chain k X).Cycle z) (q:X)
    (hq:(qE k {q}).qc z):(chain k X).qx z:=by
  let S:Set X:={q | (qE k {q}).qc z}
  have ho:IsOpen S:=by
    rw [isOpen_iff_mem_nhds]; intro a ha
    obtain ⟨V,hV,haV,hb⟩:=kC (K:={a}) ha
    exact Filter.mem_of_superset (hV.mem_nhds (haV rfl)) fun b hbV =>
      null_mono (Set.singleton_subset_iff.2 hbV) hb
  have hc:IsClosed S:=by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]; intro a ha
    obtain ⟨f,F,y,rfl⟩:=p a
    have w:zd k m (f '' Metric.closedBall y 1):=k7 F
      (convex_closedBall _ _) (isCompact_closedBall _ _) ⟨y,Metric.mem_closedBall_self zero_le_one⟩
    have hi:f y∈interior (f '' Metric.closedBall y 1):=ks F one_pos
    refine Filter.mem_of_superset (isOpen_interior.mem_nhds hi) fun b hb hbS => ha ?_
    exact null_mono (Set.singleton_subset_iff.2 (interior_subset hi))
      (ZK w hz (interior_subset hb) hbS)
  have hS:S = Set.univ:=IsClopen.eq_univ ⟨hc,ho⟩ ⟨q,hq⟩
  have hu:=yG p isCompact_univ z (Nat.lt_succ_self m)
    (fun x _ => (hS ▸ Set.mem_univ x:x∈S))
  obtain ⟨y,hy⟩:=(Subcomplex.we _ _).1 hu
  have hy':qk (∅ : Set X) ((chain k X).d y - z):=by
    have:(Set.univ:Set X)ᶜ = ∅:=Set.compl_univ
    exact this ▸ hy
  exact ⟨y,sub_eq_zero.1 ((je _).1 hy')⟩
end
theorem xe {k:Type u} [Field k] {X:Type v} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] {m:ℕ} (p:z2 X m) :
    Module.finrank k ((chain k X).H (m+1))≤ 1∧Module.Finite k ((chain k X).H (m+1)):=by
  obtain ⟨q⟩:=(inferInstance:Nonempty X)
  let L:(chain k X).H (m+1) →ₗ[k] (zY k ({q}:Set X)).H (m+1) :=
    (qE k {q}).quotientMap.homologyMap (m+1)
  have hL:Injective L:=(Hom.injective_iff _).2 fun x hx hb => vO p hx q hb
  obtain ⟨e⟩:=(Frame.wO (k:=k) p q).rank_one
  have hi:Injective (e.toLinearMap ∘ₗ L):=e.injective.comp hL
  haveI:=Module.Finite.of_injective _ hi
  exact ⟨(LinearMap.finrank_le_finrank_of_injective hi).trans (Module.finrank_self k).le,this⟩
end M507
end
end
-- END MODULE surf.lean

-- MODULE hurew.lean : OaiLib
section
noncomputable section
namespace M507
open OAI.AlgebraicTopology OAI.AlgebraicTopology.q3
  OAI.AlgebraicTopology.q6 OAI.AlgebraicTopology.zL
  OAI.AlgebraicTopology.qT Function
open scoped unitInterval
universe u v
variable {X:Type v} [TopologicalSpace X]
def sg (γ:wC X):Simplex X 2 :=
  γ.comp ⟨q9,q9.continuous⟩
def crv (s:Simplex X 2):wC X :=
  s.comp ⟨q9.symm,q9.symm.continuous⟩
lemma WM (γ:wC X):crv (sg γ) = γ:=by ext t; simp [crv,sg]
lemma ZZ (s:Simplex X 2):sg (crv s) = s:=by ext t; simp [crv,sg]
def kj:C(I × I,Δ 3) :=
  ⟨fun p => ⟨![1 - p.2,p.2 * (1 - p.1),p.2 * p.1],by
    refine ⟨fun i => ?_,?_⟩
    · have h1 := p.1.2.1; have h2 := p.1.2.2; have h3 := p.2.2.1; have h4 := p.2.2.2
      fin_cases i
      · exact sub_nonneg.2 h4
      · exact mul_nonneg h3 (sub_nonneg.2 h2)
      · exact mul_nonneg h3 h1
    · rw [Fin.sum_univ_three]
      change (1 - (p.2:ℝ)) + p.2 * (1 - p.1) + p.2 * p.1 = 1
      ring⟩,by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · change Continuous fun p : I × I => (1 - (p.2 : ℝ)); fun_prop
    · change Continuous fun p : I × I => ((p.2 : ℝ) * (1 - p.1)); fun_prop
    · change Continuous fun p : I × I => ((p.2 : ℝ) * p.1); fun_prop⟩
lemma kk (i:Fin 3) (t:I) (j:Fin 3) :
    (qz i (q9.symm t)).1 j =
      (if i.succAbove 0 = j then 1 - (t:ℝ) else 0) + (if i.succAbove 1 = j then (t:ℝ) else 0):=by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove ![1 - (t:ℝ),t] j = _
  rw [FunOnFinite.linearMap_apply_apply,Finset.sum_filter,Fin.sum_univ_two]
  rfl
lemma Wp (t:I):qz (2:Fin 3) (q9.symm t) =
    kj (0,t):=Subtype.ext (funext fun j => by
  rw [kk]; fin_cases j <;> simp [kj,Fin.succAbove,Fin.lt_def])
lemma Wq (t:I):qz (1:Fin 3) (q9.symm t) =
    kj (1,t):=Subtype.ext (funext fun j => by
  rw [kk]; fin_cases j <;> simp [kj,Fin.succAbove,Fin.lt_def])
lemma W0 (t:I):qz (0:Fin 3) (q9.symm t) =
    kj (t,1):=Subtype.ext (funext fun j => by
  rw [kk]; fin_cases j <;> simp [kj,Fin.succAbove,Fin.lt_def])
lemma ZA (t:I):kj (t,0) = kj (0,0):=Subtype.ext (funext fun j => by
  fin_cases j <;> simp [kj])
lemma vU {G:Type*} [Group G] (T:Transport X G) (τ:Simplex X 3) :
    T.read (crv (τ.comp (qz 2))) * T.read (crv (τ.comp (qz 0))) =
      T.read (crv (τ.comp (qz 1))):=by
  have h:=T.square (τ.comp kj)
  have h0:row (τ.comp kj) 0 = crv (τ.comp (qz 2)):=by
    ext t; exact congrArg τ (Wp t).symm
  have h1:row (τ.comp kj) 1 = crv (τ.comp (qz 1)):=by
    ext t; exact congrArg τ (Wq t).symm
  have h2:col (τ.comp kj) 1 = crv (τ.comp (qz 0)):=by
    ext t; exact congrArg τ (W0 t).symm
  have h3:col (τ.comp kj) 0 = .const I (τ (kj (0,0))):=by
    ext t; exact congrArg τ (ZA t)
  rwa [h0,h1,h2,h3,T.const,one_mul] at h
section Functional
variable {k:Type u} [CommRing k]
def cT (T:Transport X (Multiplicative k)):q7 k X 2 →ₗ[k] k :=
  q6.qF fun s => (T.read (crv s)).toAdd
lemma K0 (T:Transport X (Multiplicative k)) (y:q7 k X 3) :
    cT T ((chain k X).d y) = 0:=by
  refine LinearMap.congr_fun (show cT T ∘ₗ (chain k X).d = 0 from qX fun τ => ?_) y
  have h:=congrArg Multiplicative.toAdd (vU T τ)
  rw [toAdd_mul] at h
  rw [LinearMap.comp_apply,zj,Fin.sum_univ_three,map_add,map_add,map_smul,map_smul,
    map_smul,cT,qM,qM,qM,← h]
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,pow_zero,pow_one,one_smul,neg_smul,
    even_two,Even.neg_pow,one_pow,LinearMap.zero_apply]
  ring
def fT (T:Transport X (Multiplicative k)):(chain k X).H 2 →ₗ[k] k :=
  ((chain k X).boundary 2).liftQ (cT T ∘ₗ ((chain k X).Z 2).subtype) (by
    rintro ⟨x,hx⟩ ⟨y,hy⟩
    change cT T x = 0
    rw [← show (chain k X).d y = x from hy,K0])
lemma vn {x:X} (p:Path x x) :
    (chain k X).Cycle (basis (sg p.toContinuousMap):q7 k X 2):=by
  refine (Cycle.qG _).2 ?_
  rw [zj,Fin.sum_univ_two]
  have h:∀ i:Fin 2,(sg p.toContinuousMap).comp (qz i) = ContinuousMap.const _ x:=by
    intro i; ext t
    rw [Subsingleton.elim t (vertex 0)]
    change p (q9 (qr.map i.succAbove (qr.vertex 0))) = x
    rw [qr.map_vertex]
    fin_cases i
    · exact (congrArg p xA).trans p.target
    · exact (congrArg p vV).trans p.source
  rw [h,h]; simp
lemma WA (T:Transport X (Multiplicative k)) {x:X} (p:Path x x) :
    fT T (qu _ (vn p)) = (T.read p.toContinuousMap).toAdd:=by
  change cT T (basis (sg p.toContinuousMap)) = _
  rw [cT,qM,WM]
end Functional
theorem vP {k:Type u} [Field k] [PathConnectedSpace X] (x:X)
    [Module.Finite k ((chain k X).H 2)] {ι:Type*} [Fintype ι] [DecidableEq ι]
    (γ:ι → qO X x) (φ:ι → qO X x →* Multiplicative k)
    (h:∀ i j,(φ i (γ j)).toAdd = if i = j then 1 else 0) :
    Fintype.card ι≤ Module.finrank k ((chain k X).H 2):=by
  have hp:∀ j,∃ p:Path x x,Path.Homotopic.Quotient.mk p = qO.zi (γ j) :=
    fun j => Path.Homotopic.Quotient.mk_surjective _
  choose p hp using hp
  let T (i:ι):=(kK (wa x)).xB (φ i)
  have hT:∀ i j,fT (T i) (qu _ (vn (p j))) = if i = j then 1 else 0:=by
    intro i j
    rw [WA,← h i j]
    have h1:(T i).rep x (γ j) = φ i (γ j):=by
      rw [Transport.QV,Transport.Qa]; rfl
    rw [← h1]
    change _ = Multiplicative.toAdd ((T i).eval (qO.zi (γ j)))
    rw [← hp j]; rfl
  have hli:LinearIndependent k fun j => qu _ (vn (k:=k) (p j)):=by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have:=congrArg (fT (T i)) hg
    rw [map_sum,map_zero] at this
    simp only [map_smul,hT,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,if_true] at this
    exact this
  exact hli.fintype_card_le_finrank
end M507
end
end
-- END MODULE hurew.lean

-- MODULE hurew2.lean : OaiLib Hurew
section
noncomputable section
namespace M507
open OAI.AlgebraicTopology OAI.AlgebraicTopology.q3
  OAI.AlgebraicTopology.q6 OAI.AlgebraicTopology.zL
  OAI.AlgebraicTopology.qT Function
open scoped unitInterval
universe u v
variable {X:Type v} [TopologicalSpace X] (k:Type u) [CommRing k]
abbrev Q2 (k:Type u) [CommRing k] (X:Type v) [TopologicalSpace X] :=
  q7 k X 2 ⧸ LinearMap.range ((chain k X).d (n:=2))
def q2:q7 k X 2 →ₗ[k] Q2 k X:=(LinearMap.range ((chain k X).d (n:=2))).mkQ
lemma Zd (t:Simplex X 3) :
    q2 k (basis (t.comp (qz 2))) + q2 k (basis (t.comp (qz 0))) =
      q2 k (basis (t.comp (qz 1))):=by
  have h:q2 k ((chain k X).d (basis t)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ _)
  rw [zj,Fin.sum_univ_three,map_add,map_add,map_smul,map_smul,map_smul] at h
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,pow_zero,pow_one,one_smul,neg_smul,
    even_two,Even.neg_pow,one_pow] at h
  rw [← sub_eq_zero,← h]; abel
lemma vq {Y:Type*} [TopologicalSpace Y] (f:C(Y,X)) (t:C(Δ 3,Y)) (a b c:wC X)
    (ha:∀ u,f (t (qz 2 (q9.symm u))) = a u)
    (hb:∀ u,f (t (qz 0 (q9.symm u))) = b u)
    (hc:∀ u,f (t (qz 1 (q9.symm u))) = c u) :
    q2 k (basis (sg a)) + q2 k (basis (sg b)) = q2 k (basis (sg c)):=by
  have h:=Zd k ((f.comp t:C(Δ 3,X)):Simplex X 3)
  have e:∀ (i:Fin 3) (g:wC X),(∀ u,f (t (qz i
      (q9.symm u))) = g u) →
      ((f.comp t:C(Δ 3,X)):Simplex X 3).comp (qz i) = sg g:=fun i g hg => by
    rw [← ZZ ((f.comp t).comp (qz i))]
    exact congrArg sg (ContinuousMap.ext hg)
  rwa [e 2 a ha,e 0 b hb,e 1 c hc] at h
lemma WB (x:Δ 3) (t:I):0≤(t:ℝ) * x.1 1 + x.1 2∧(t:ℝ) * x.1 1 + x.1 2≤ 1:=by
  have h0:=x.2.1 0; have h1:=x.2.1 1; have h2:=x.2.1 2
  have hs:x.1 0 + x.1 1 + x.1 2 = 1:=by rw [← x.2.2,Fin.sum_univ_three]
  have ht0:=t.2.1; have ht1:=t.2.2
  constructor <;> nlinarith
def Qb (t:I):C(Δ 3,I) :=
  ⟨fun x => ⟨(t:ℝ) * x.1 1 + x.1 2,WB x t⟩,by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)).add
      ((continuous_apply 2).comp continuous_subtype_val)⟩
def kF:Transport X (Multiplicative (Q2 k X)) where
  read γ:=Multiplicative.ofAdd (q2 k (basis (sg γ)))
  const x:=by
    have h:=vq k (.const I x:C(I,X)) (Qb 0) (.const I x) (.const I x) (.const I x)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    exact congrArg Multiplicative.ofAdd (add_eq_left.1 h)
  split γ t:=by
    refine congrArg Multiplicative.ofAdd (vq k γ (Qb t) (part γ 0 t) (part γ t 1) γ
      (fun u => congrArg γ (Subtype.ext ?_)) (fun u => congrArg γ (Subtype.ext ?_))
      (fun u => congrArg γ (Subtype.ext ?_))).symm
    all_goals
      change (t:ℝ) * (qz _ (q9.symm u)).1 1 +
        (qz _ (q9.symm u)).1 2 = _
      rw [kk,kk]
      simp [Fin.succAbove,Fin.lt_def]
    all_goals ring
  square H:=by
    have h1:=vq k H ((Qb 0).prodMk (Qb 1)) (row H 0) (col H 1)
      ⟨fun u => H (u,u),by fun_prop⟩ (fun u => congrArg H (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
      (fun u => congrArg H (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
      (fun u => congrArg H (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
    have h2:=vq k H ((Qb 1).prodMk (Qb 0)) (col H 0) (row H 1)
      ⟨fun u => H (u,u),by fun_prop⟩ (fun u => congrArg H (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
      (fun u => congrArg H (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
      (fun u => congrArg H (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
    · exact congrArg Multiplicative.ofAdd (h1.trans h2.symm)
    all_goals
      change ((_:I):ℝ) * (qz _ (q9.symm u)).1 1 +
        (qz _ (q9.symm u)).1 2 = _
      rw [kk,kk]
      simp [Fin.succAbove,Fin.lt_def]
variable {k}
lemma Qc [PathConnectedSpace X] (x:X) {z:q7 k X 2}
    (hz:(chain k X).Cycle z):q2 k z∈Submodule.span k
      (Set.range fun γ:qO X x => ((kF (X:=X) k).rep x γ).toAdd):=by
  let S:=kF (X:=X) k
  let P:=wa x
  let l (s:Simplex X 2):qO X x:=w6 (P _) (P _) (zi (crv s))
  let R:q7 k X 2 →ₗ[k] Q2 k X:=q6.qF fun s => (S.rep x (l s)).toAdd
  let L:q7 k X 1 →ₗ[k] Q2 k X :=
    q6.qF fun p => (S.eval (P (p (vertex 0)))).toAdd
  have hR:∀ y,R y = q2 k y - L ((chain k X).d y):=fun y =>
    LinearMap.congr_fun (show R = q2 k - L ∘ₗ (chain k X).d from qX fun s => by
      rw [LinearMap.sub_apply,LinearMap.comp_apply,zj,Fin.sum_univ_two,map_add,
        map_smul,map_smul,qM,qM,qM]
      have h1:S.rep x (l s) = S.eval (P (crv s 0)) * S.read (crv s) * (S.eval (P (crv s 1)))⁻¹:=by
        change S.eval (((P (crv s 0)).trans (qT.zi (crv s))).trans
          (P (crv s 1)).symm) = _
        rw [S.y2,S.y2,S.W1]; rfl
      have h2:S.read (crv s) = Multiplicative.ofAdd (q2 k (basis s)):=by
        change Multiplicative.ofAdd (q2 k (basis (sg (crv s)))) = _; rw [ZZ]
      have e0:(s.comp (qz 0)) (vertex 0) = crv s 1:=by
        change s (qr.map _ (qr.vertex 0)) = s _
        rw [qr.map_vertex]
        exact congrArg s (q9.symm_apply_eq.2 xA.symm).symm
      have e1:(s.comp (qz 1)) (vertex 0) = crv s 0:=by
        change s (qr.map _ (qr.vertex 0)) = s _
        rw [qr.map_vertex]
        exact congrArg s (q9.symm_apply_eq.2 vV.symm).symm
      rw [h1,h2,e0,e1,toAdd_mul,toAdd_mul,toAdd_inv,toAdd_ofAdd]
      simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_smul]
      abel) y
  have hz':R z = q2 k z:=by rw [hR,(Cycle.qG _).1 hz,map_zero,sub_zero]
  rw [← hz']
  exact qb.kL (A:=vr X) R _ (fun s => by
    change R (basis s)∈_
    rw [qM]; exact Submodule.subset_span ⟨_,rfl⟩) z
theorem Qw {k:Type u} [Field k] [PathConnectedSpace X] (x:X) {ι:Type*} [Fintype ι]
    (f:ι → Q2 k X) (hf:∀ γ:qO X x,
      ((kF (X:=X) k).rep x γ).toAdd∈Submodule.span k (Set.range f)) :
    Module.finrank k ((chain k X).H 2)≤ Fintype.card ι:=by
  let j:(chain k X).H 2 →ₗ[k] Q2 k X :=
    ((chain k X).boundary 2).liftQ (q2 k ∘ₗ ((chain k X).Z 2).subtype) fun z hz =>
      (Submodule.Quotient.mk_eq_zero _).2 hz
  have hj:Injective j:=by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro c hc
    obtain ⟨z,hz,rfl⟩:=zJ c
    exact (zU hz).2 ((Submodule.Quotient.mk_eq_zero _).1 hc)
  have hr:LinearMap.range j≤ Submodule.span k (Set.range f):=by
    rintro _ ⟨c,rfl⟩
    obtain ⟨z,hz,rfl⟩:=zJ c
    refine Submodule.span_le.2 ?_ (Qc x hz)
    rintro _ ⟨γ,rfl⟩; exact hf γ
  have:Module.Finite k (Submodule.span k (Set.range f)) :=
    Module.Finite.span_of_finite k (Set.finite_range f)
  calc Module.finrank k ((chain k X).H 2) = Module.finrank k (LinearMap.range j) :=
        (LinearMap.finrank_range_of_inj hj).symm
    _≤ Module.finrank k (Submodule.span k (Set.range f)):=Submodule.finrank_mono hr
    _≤ Fintype.card ι:=finrank_range_le_card f
end M507
end
end
-- END MODULE hurew2.lean

-- MODULE betti.lean : OaiLib Hurew Hurew2
section
noncomputable section
namespace M507
open OAI.AlgebraicTopology OAI.AlgebraicTopology.q3
  OAI.AlgebraicTopology.q6 OAI.AlgebraicTopology.qT Function
universe v
variable {X:Type v} [TopologicalSpace X] [PathConnectedSpace X] (x:X) (r:ℕ)
  (Φ:Abelianization (FundamentalGroup X x) ≃*
    (Multiplicative (Fin r → ℤ) × Multiplicative (ZMod 2)))
include Φ
theorem Wx:Module.finrank ℚ ((chain ℚ X).H 2)≤ r:=by
  let ψ:=(kF (X:=X) ℚ).rep x
  let ψ0:FundamentalGroup X x →* Multiplicative (Q2 ℚ X) :=
    { toFun:=fun a => ψ (MulOpposite.op a)
      map_one':=map_one ψ
      map_mul':=fun a b => by rw [MulOpposite.op_mul,map_mul,mul_comm] }
  let A:(Multiplicative (Fin r → ℤ) × Multiplicative (ZMod 2)) →* Multiplicative (Q2 ℚ X) :=
    (Abelianization.lift ψ0).comp Φ.symm.toMonoidHom
  let B:(Fin r → ℤ) →+ Q2 ℚ X :=
    { toFun:=fun v => (A (Multiplicative.ofAdd v,1)).toAdd
      map_zero':=by
        change (A 1).toAdd = 0
        rw [map_one]; rfl
      map_add':=fun v w => by
        rw [← toAdd_mul,← map_mul]; rfl }
  have htor:∀ c:Multiplicative (ZMod 2),(A (1,c)).toAdd = 0:=fun c => by
    have h1:A (1,c) * A (1,c) = 1:=by
      rw [← map_mul]
      have:((1,c):Multiplicative (Fin r → ℤ) × Multiplicative (ZMod 2)) * (1,c) = 1:=by
        refine Prod.ext (one_mul 1) ?_
        change Multiplicative.ofAdd (c.toAdd + c.toAdd) = 1
        rw [CharTwo.add_self_eq_zero]; rfl
      rw [this,map_one]
    have h2:(A (1,c)).toAdd + (A (1,c)).toAdd = 0:=congrArg Multiplicative.toAdd h1
    have h3:(2:ℚ)•(A (1,c)).toAdd = 0:=by rw [two_smul]; exact h2
    exact (smul_eq_zero.1 h3).resolve_left (by norm_num)
  have h:=Qw (k:=ℚ) x (fun j:Fin r => B (Pi.single j 1)) (fun γ => by
    let p:=Φ (Abelianization.of γ.unop)
    have e:ψ γ = A p:=by
      change _ = Abelianization.lift ψ0 (Φ.symm (Φ (Abelianization.of γ.unop)))
      rw [Φ.symm_apply_apply,Abelianization.lift_apply_of]; rfl
    have e2:A p = A (p.1,1) * A (1,p.2):=by
      rw [← map_mul]; exact congrArg A (Prod.ext (mul_one _).symm (one_mul _).symm)
    change (ψ γ).toAdd∈_
    rw [e,e2,toAdd_mul,htor,add_zero]
    change B p.1.toAdd∈_
    have e3:B p.1.toAdd = ∑ j,p.1.toAdd j•B (Pi.single j 1):=by
      conv_lhs => rw [pi_eq_sum_univ' p.1.toAdd]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← map_zsmul]
    rw [e3]
    exact Submodule.sum_mem _ fun j _ => zsmul_mem
      (Submodule.subset_span (Set.mem_range_self (f:=fun j:Fin r => B (Pi.single j 1)) j)) _)
  simpa using h
theorem ZQ [Module.Finite (ZMod 2) ((chain (ZMod 2) X).H 2)] :
    r + 1≤ Module.finrank (ZMod 2) ((chain (ZMod 2) X).H 2):=by
  let up (χ:(Multiplicative (Fin r → ℤ) × Multiplicative (ZMod 2)) →* Multiplicative (ZMod 2)) :
      qO X x →* Multiplicative (ZMod 2) :=
    { toFun:=fun γ => χ (Φ (Abelianization.of γ.unop))
      map_one':=by rw [MulOpposite.unop_one,map_one,map_one,map_one]
      map_mul':=fun a b => by
        rw [MulOpposite.unop_mul,map_mul,map_mul,map_mul,mul_comm] }
  let χ:Fin r ⊕ Unit →
      (Multiplicative (Fin r → ℤ) × Multiplicative (ZMod 2)) →* Multiplicative (ZMod 2) :=
    Sum.elim (fun i => (AddMonoidHom.toMultiplicative
      ((Int.castAddHom (ZMod 2)).comp (Pi.evalAddMonoidHom (fun _:Fin r => ℤ) i))).comp
        (MonoidHom.fst _ _)) (fun _ => MonoidHom.snd _ _)
  let e:Fin r ⊕ Unit → (Multiplicative (Fin r → ℤ) × Multiplicative (ZMod 2)) :=
    Sum.elim (fun j => (Multiplicative.ofAdd (Pi.single j 1),1)) (fun _ => (1,Multiplicative.ofAdd 1))
  have hs:∀ j,∃ a:FundamentalGroup X x,Abelianization.of a = Φ.symm (e j):=fun j =>
    QuotientGroup.mk_surjective _
  choose a ha using hs
  have h:=vP (k:=ZMod 2) x (ι:=Fin r ⊕ Unit)
    (fun j => MulOpposite.op (a j)) (fun i => up (χ i)) (fun i j => by
      change (χ i (Φ (Abelianization.of (a j)))).toAdd = _
      rw [ha,Φ.apply_symm_apply]
      rcases i with i | i <;> rcases j with j | j
      · change ((Pi.single j (1 : ℤ) : Fin r → ℤ) i : ZMod 2) = _
        by_cases hij:i = j
        · subst hij; simp
        · simp [hij]
      · change (((0 : Fin r → ℤ) i : ℤ) : ZMod 2) = _
        simp
      · change (0 : ZMod 2) = _
        simp
      · change (1 : ZMod 2) = _
        simp)
  simpa using h
end M507
end
end
-- END MODULE betti.lean

-- MODULE parity.lean : OaiLib Nerve HopfTrace
section
noncomputable section
namespace M507
open OAI.AlgebraicTopology OAI.AlgebraicTopology.q3
  OAI.AlgebraicTopology.qb Function
universe v
variable {P:Type v} [PartialOrder P] [Finite P]
lemma yJ (k:Type) [Field k] (hv:∀ n,n ≠ 2 → n ≠ 3 → ((OC P).chain k).qK n) :
    ∑ n∈Finset.range (Nat.card P + 4),(-1:ℤ)^n * Nat.card ((OC P).C n) =
      (Module.finrank k (((OC P).chain k).H 2):ℤ) - Module.finrank k (((OC P).chain k).H 3):=by
  have hfin:∀ n,Finite ((OC P).C n):=fun n =>
    inferInstanceAs (Finite {a:Fin n → P // StrictMono a})
  have:∀ n,Module.Finite k (((OC P).chain k).M n):=fun n =>
    inferInstanceAs (Module.Finite k ((OC P).C n →₀ k))
  have hs:Subsingleton (((OC P).chain k).M (Nat.card P + 3 + 1)):=by
    have:IsEmpty ((OC P).C (Nat.card P + 3 + 1)):=⟨fun a => by
      have:=Nat.card_le_card_of_injective a.1 a.2.injective
      rw [Nat.card_fin] at this; omega⟩
    exact inferInstanceAs (Subsingleton ((OC P).C _ →₀ k))
  have h:=xL ((OC P).chain k) (Nat.card P + 3) hs
  have hd:∀ n,Module.finrank k (((OC P).chain k).M n) = Nat.card ((OC P).C n):=fun n => by
    let _:=Fintype.ofFinite ((OC P).C n)
    rw [Nat.card_eq_fintype_card]
    exact Module.finrank_finsupp_self k
  simp only [hd] at h
  rw [h,← Finset.sum_subset (s₁:={2,3}) (fun x hx => by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    exact Finset.mem_range.2 (by omega))]
  · rw [Finset.sum_pair (by norm_num)]; ring
  · intro n _ hn
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
    have:=qJ.1 (hv n hn.1 hn.2)
    rw [Module.finrank_zero_of_subsingleton]; simp
theorem WS (g:ℕ) (hg:1≤ g)
    (hQ:∀ n,n ≠ 2 → n ≠ 3 → ((OC P).chain ℚ).qK n)
    (hF:∀ n,n ≠ 2 → n ≠ 3 → ((OC P).chain (ZMod 2)).qK n)
    (hF3:Module.finrank (ZMod 2) (((OC P).chain (ZMod 2)).H 3)≤ 1)
    (hQ2:Module.finrank ℚ (((OC P).chain ℚ).H 2)≤ g - 1)
    (hF2:g≤ Module.finrank (ZMod 2) (((OC P).chain (ZMod 2)).H 2)) :
    (∀ n,n ≠ 2 → ((OC P).chain ℚ).qK n) ∧
      ∑ n∈Finset.range (Nat.card P + 4),(-1:ℤ)^n * Nat.card ((OC P).C n) = g - 1:=by
  have h1:=yJ (P:=P) ℚ hQ
  have h2:=yJ (P:=P) (ZMod 2) hF
  have h0:Module.finrank ℚ (((OC P).chain ℚ).H 3) = 0:=by omega
  refine ⟨fun n hn => ?_,by omega⟩
  by_cases h3:n = 3
  · subst h3
    have:Module.Finite ℚ (((OC P).chain ℚ).M 3):=by
      have:Finite ((OC P).C 3):=inferInstanceAs (Finite {a:Fin 3 → P // StrictMono a})
      exact inferInstanceAs (Module.Finite ℚ ((OC P).C 3 →₀ ℚ))
    have:Module.Finite ℚ (((OC P).chain ℚ).H 3):=inferInstance
    exact qJ.2 (Module.finrank_zero_iff.1 h0)
  · exact hQ n hn h3
end M507
end
end
-- END MODULE parity.lean

-- MODULE equi.lean : OaiLib Nerve HopfTrace
section
noncomputable section
namespace M507
open OAI.AlgebraicTopology OAI.AlgebraicTopology.q3
  OAI.AlgebraicTopology.qb Function
universe u v
lemma vD {k:Type u} [Field k] {C:Type v} [Fintype C]
    (g:(C →₀ k) →ₗ[k] (C →₀ k)) :
    LinearMap.trace k (C →₀ k) g = ∑ a,g (Finsupp.single a 1) a:=by
  classical
  rw [LinearMap.trace_eq_matrix_trace k (Finsupp.basisSingleOne) g,Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  simp
section Average
variable {H:Type*} [Group H] [Fintype H] {V:Type*} [AddCommGroup V] [Module ℚ V]
  [Module.Finite ℚ V]
lemma ZT (ρ:Representation ℚ H V) :
    ∑ h,LinearMap.trace ℚ V (ρ h) = Fintype.card H * (Module.finrank ℚ ρ.invariants:ℚ):=by
  have hc:(Fintype.card H:ℚ) ≠ 0:=by exact_mod_cast Fintype.card_ne_zero
  letI:Invertible (Fintype.card H:ℚ):=invertibleOfNonzero hc
  have h:=(ρ.isProj_averageMap).trace
  rw [Representation.averageMap,GroupAlgebra.average,map_smul,map_smul,map_sum,map_sum] at h
  simp only [Representation.asAlgebraHom_of,smul_eq_mul,invOf_eq_inv] at h
  rw [← h,mul_inv_cancel_left₀ hc]
end Average
section Poset
variable {P:Type v} [PartialOrder P] (k:Type u) [Field k]
def ku (f:P → P) (hf:StrictMono f):((OC P).chain k).Hom ((OC P).chain k) :=
  qb.map (A:=OC P) (B:=OC P) (f:=fun _ a => ⟨f ∘ a.1,hf.comp a.2⟩) (fun _ _ _ => rfl)
lemma kT (f:P → P) (hf:StrictMono f) {n:ℕ} (a:(OC P).C n) :
    (ku k f hf).f (qn a) = qn (A:=OC P) ⟨f ∘ a.1,hf.comp a.2⟩ :=
  qb.map_on _
instance [Finite P] (n:ℕ):Finite ((OC P).C n) :=
  inferInstanceAs (Finite {a:Fin n → P // StrictMono a})
instance [Finite P] (n:ℕ):Module.Finite k (((OC P).chain k).M n) :=
  inferInstanceAs (Module.Finite k ((OC P).C n →₀ k))
lemma Wi [Finite P] {n:ℕ} (hn:Nat.card P < n):IsEmpty ((OC P).C n):=⟨fun a => by
  have:=Nat.card_le_card_of_injective a.1 a.2.injective
  rw [Nat.card_fin] at this; omega⟩
lemma Wj [Finite P] (f:P → P) (hf:StrictMono f) (n:ℕ) :
    LinearMap.trace k (((OC P).chain k).M n) (ku k f hf).f =
      (Nat.card {a:(OC P).C n // f ∘ a.1 = a.1}:k):=by
  classical
  let _:=Fintype.ofFinite ((OC P).C n)
  refine (vD (k:=k) (C:=(OC P).C n) (ku k f hf).f).trans ?_
  have h:∀ a:(OC P).C n,
      DFunLike.coe (F:=(OC P).C n →₀ k) ((ku k f hf).f (Finsupp.single a 1)) a =
      if f ∘ a.1 = a.1 then 1 else 0:=fun a => by
    change DFunLike.coe (F:=(OC P).C n →₀ k) ((ku k f hf).f (qn a)) a = _
    rw [kT]
    change (Finsupp.single _ 1:(OC P).C n →₀ k) a = _
    erw [Finsupp.single_apply]
    exact if_congr Subtype.ext_iff rfl rfl
  refine (Finset.sum_congr rfl fun a _ => h a).trans ?_
  rw [Finset.sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype]
end Poset
theorem Q6 {P:Type v} [PartialOrder P] [Finite P] {H:Type*} [Group H] [Fintype H]
    [MulAction H P] (hm:∀ h:H,StrictMono (fun x:P => h•x)) {N:ℕ} (hN:Nat.card P≤ N)
    (h2:2≤ N) (hv:∀ n,n ≠ 2 → ((OC P).chain ℚ).qK n) :
    ∃ b:ℕ,∑ h:H,∑ n∈Finset.range (N+1),
      (-1:ℚ)^n * Nat.card {a:(OC P).C n // (fun x:P => h•x) ∘ a.1 = a.1} =
        Fintype.card H * b:=by
  let A:=(OC P).chain ℚ
  have hs:Subsingleton (A.M (N+1)):=by
    have:=Wi (P:=P) (n:=N+1) (by omega)
    exact inferInstanceAs (Subsingleton ((OC P).C (N+1) →₀ ℚ))
  let ρ:Representation ℚ H (A.H 2) :=
    { toFun:=fun h => (ku ℚ (fun x:P => h•x) (hm h)).homologyMap 2
      map_one':=by
        have:ku ℚ (fun x:P => (1:H)•x) (hm 1) = Hom.id A:=Hom.ext _ _ fun n x =>
          LinearMap.congr_fun (w0 (g:=LinearMap.id) fun a => by
            rw [kT]
            exact congrArg _ (Subtype.ext (funext fun i => one_smul H _))) x
        rw [this]; exact Hom.homologyMap_id
      map_mul':=fun g h => by
        have:ku ℚ (fun x:P => (g * h)•x) (hm (g * h)) =
            (ku ℚ (fun x:P => h•x) (hm h)).compose (ku ℚ (fun x:P => g•x) (hm g)) :=
          Hom.ext _ _ fun n x => LinearMap.congr_fun (w0
            (g:=(ku ℚ (fun x:P => g•x) (hm g)).f ∘ₗ
              (ku ℚ (fun x:P => h•x) (hm h)).f) fun a => by
            rw [LinearMap.comp_apply,kT,kT]
            erw [kT]
            exact congrArg _ (Subtype.ext (funext fun i => mul_smul g h _))) x
        rw [this,Hom.homologyMap_comp]; rfl }
  refine ⟨Module.finrank ℚ ρ.invariants,?_⟩
  rw [← ZT ρ]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hh:=vl A (ku ℚ (fun x:P => h•x) (hm h)) N hs
  simp only [A,Wj] at hh
  rw [hh,Finset.sum_eq_single 2]
  · rw [neg_one_sq,one_mul]; rfl
  · intro n _ hn
    have:=qJ.1 (hv n hn)
    rw [Subsingleton.elim ((ku ℚ (fun x:P => h•x) (hm h)).homologyMap n) 0,map_zero,
      mul_zero]
  · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn
end M507
end
end
-- END MODULE equi.lean

-- MODULE eul.lean : OaiLib Nerve HopfTrace
section
noncomputable section
namespace M507
open OAI.AlgebraicTopology OAI.AlgebraicTopology.q3
  OAI.AlgebraicTopology.qb Function
universe v w
section
variable (P:Type v) [PartialOrder P]
def eul (N:ℕ):ℤ:=∑ n∈Finset.range (N+1),(-1:ℤ)^n * Nat.card ((OC P).C n)
variable {P} [Finite P]
instance K3 (n:ℕ):Finite ((OC P).C n) :=
  inferInstanceAs (Finite {a:Fin n → P // StrictMono a})
lemma xK {n:ℕ} (hn:Nat.card P < n):IsEmpty ((OC P).C n):=⟨fun a => by
  have:=Nat.card_le_card_of_injective a.1 a.2.injective
  rw [Nat.card_fin] at this; omega⟩
lemma Zc (h:∀ n,((OC P).chain ℚ).qK n) {N:ℕ} (hN:Nat.card P≤ N) :
    eul P N = 0:=by
  have:∀ n,Module.Finite ℚ (((OC P).chain ℚ).M n):=fun n =>
    inferInstanceAs (Module.Finite ℚ ((OC P).C n →₀ ℚ))
  have hs:Subsingleton (((OC P).chain ℚ).M (N + 1)):=by
    have:=xK (P:=P) (n:=N+1) (by omega)
    exact inferInstanceAs (Subsingleton ((OC P).C (N+1) →₀ ℚ))
  have h1:=xL ((OC P).chain ℚ) N hs
  have hd:∀ n,Module.finrank ℚ (((OC P).chain ℚ).M n) = Nat.card ((OC P).C n):=fun n => by
    let _:=Fintype.ofFinite ((OC P).C n)
    rw [Nat.card_eq_fintype_card]
    exact Module.finrank_finsupp_self ℚ
  simp only [hd] at h1
  rw [eul,h1]
  refine Finset.sum_eq_zero fun n _ => ?_
  have:=qJ.1 (h n)
  rw [Module.finrank_zero_of_subsingleton]; simp
lemma Zr {J:Set P} {s:P} (hs:s∈J) (hJ:∀ t∈J,s≤ t) {N:ℕ}
    (hN:Nat.card J≤ N):eul J N = 0 :=
  Zc (fun n => (yf (k:=ℚ) J n).1 (vS hs hJ n)) hN
lemma Zs {J:Set P} {s:P} (hs:s∈J) (hJ:∀ t∈J,t≤ s) {N:ℕ}
    (hN:Nat.card J≤ N):eul J N = 0:=by
  have h0:eul (OrderDual.ofDual ⁻¹' J:Set Pᵒᵈ) N = 0 :=
    Zr (P:=Pᵒᵈ) (s:=OrderDual.toDual s) hs (fun t ht => hJ _ ht) hN
  refine Eq.trans (Finset.sum_congr rfl fun n _ => ?_) h0
  congr 2
  exact Nat.card_congr (α:={a:Fin n → J // StrictMono a})
    (β:={a:Fin n → (OrderDual.ofDual ⁻¹' J:Set Pᵒᵈ) // StrictMono a})
    { toFun:=fun a => ⟨fun i => ⟨OrderDual.toDual (a.1 i.rev).1,(a.1 i.rev).2⟩,
        fun _ _ h => a.2 (Fin.rev_lt_rev.2 h)⟩
      invFun:=fun a => ⟨fun i => ⟨OrderDual.ofDual (a.1 i.rev).1,(a.1 i.rev).2⟩,
        fun _ _ h => a.2 (Fin.rev_lt_rev.2 h)⟩
      left_inv:=fun a => Subtype.ext (funext fun i => by simp)
      right_inv:=fun a => Subtype.ext (funext fun i => by simp) }
end
end M507
end
end
-- END MODULE eul.lean

-- MODULE weight.lean : OaiLib Nerve HopfTrace Eul
section
noncomputable section
namespace M507
open OAI.AlgebraicTopology OAI.AlgebraicTopology.q3
  OAI.AlgebraicTopology.qb Function
universe v w
section
variable (P:Type v) [PartialOrder P] [Finite P]
lemma Z8 (N:ℕ) :
    eul P N = 1 + ∑ n∈Finset.range N,(-1:ℤ)^(n+1) * Nat.card ((OC P).C (n+1)):=by
  have h:Nat.card ((OC P).C 0) = 1:=by
    let _:Unique {a:Fin 0 → P // StrictMono a} :=
      ⟨⟨⟨Fin.elim0,fun i => i.elim0⟩⟩,fun a => Subtype.ext (funext fun i => i.elim0)⟩
    exact Nat.card_unique (α:={a:Fin 0 → P // StrictMono a})
  rw [eul,Finset.sum_range_succ',h,add_comm]; simp
variable {P}
lemma card_Iic (t:P) (n:ℕ):Nat.card ((OC (Set.Iic t)).C (n+1)) =
    Nat.card {a:{a:Fin (n+1) → P // StrictMono a} // a.1 (Fin.last n)≤ t} :=
  Nat.card_congr (α:={b:Fin (n+1) → Set.Iic t // StrictMono b})
    { toFun:=fun b => ⟨⟨fun i => (b.1 i).1,fun _ _ h => b.2 h⟩,(b.1 (Fin.last n)).2⟩
      invFun:=fun a => ⟨fun i => ⟨a.1.1 i,(a.1.2.monotone (Fin.le_last i)).trans a.2⟩,
        fun _ _ h => a.1.2 h⟩
      left_inv:=fun _ => rfl
      right_inv:=fun _ => rfl }
open Classical in
theorem xO {ι:Type w} [Fintype ι] (m:ι → ℤ) (t:ι → P) (d:ℤ)
    (h:∀ s:P,∑ i,(if s≤ t i then m i else 0) = d) {N:ℕ} (hN:Nat.card P≤ N) :
    d * (1 - eul P N) = ∑ i,m i:=by
  have h1:∀ n,d * Nat.card ((OC P).C (n+1)) =
      ∑ i,m i * Nat.card ((OC (Set.Iic (t i))).C (n+1)):=fun n => by
    let _:=Fintype.ofFinite {a:Fin (n+1) → P // StrictMono a}
    have e:Nat.card ((OC P).C (n+1)) = Fintype.card {a:Fin (n+1) → P // StrictMono a} :=
      Nat.card_eq_fintype_card (α:={a:Fin (n+1) → P // StrictMono a})
    have e1:(d * Fintype.card {a:Fin (n+1) → P // StrictMono a}:ℤ) =
        ∑ a:{a:Fin (n+1) → P // StrictMono a},d:=by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]
    rw [e,e1,← Finset.sum_congr rfl fun a _ => h (a.1 (Fin.last n)),Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [card_Iic,Nat.card_eq_fintype_card,Fintype.card_subtype,← Finset.sum_filter,
      Finset.sum_const,nsmul_eq_mul,mul_comm]
  have h2:∀ i,∑ n∈Finset.range N,(-1:ℤ)^(n+1) * Nat.card ((OC (Set.Iic (t i))).C (n+1)) = -1 :=
    fun i => by
      have:=Zs (P:=P) (J:=Set.Iic (t i)) (s:=t i) (Set.mem_Iic.2 le_rfl) (fun _ h => h)
        ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans hN)
      rw [Z8] at this; linarith
  have h3:d * ∑ n∈Finset.range N,(-1:ℤ)^(n+1) * Nat.card ((OC P).C (n+1)) = -∑ i,m i:=by
    rw [Finset.mul_sum,Finset.sum_congr rfl fun n _ => show d * ((-1:ℤ)^(n+1) *
      Nat.card ((OC P).C (n+1))) = ∑ i,m i * ((-1:ℤ)^(n+1) *
        Nat.card ((OC (Set.Iic (t i))).C (n+1))) by
          rw [mul_left_comm,h1,Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring,Finset.sum_comm,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum,h2]; ring
  rw [Z8]; linarith
end
end M507
end
end
-- END MODULE weight.lean

-- MODULE surface.lean : OaiLib Nerve HopfTrace SurfTop Hurew Betti Parity
section
noncomputable section
namespace M507
open OAI.AlgebraicTopology OAI.AlgebraicTopology.q3
  OAI.AlgebraicTopology.q6 OAI.AlgebraicTopology.q6.qR
  OAI.AlgebraicTopology.q6.zy
  OAI.AlgebraicTopology.zL OAI.AlgebraicTopology.qT Function
universe u v w
lemma Z7 {k:Type u} [CommRing k] {X:Type v} [TopologicalSpace X]
    [PathConnectedSpace X]:(chain k X).qK 1:=by
  obtain ⟨x⟩:=(inferInstance:Nonempty X)
  let L:q7 k X 1 →ₗ[k] q7 k X 2:=q6.qF fun p =>
    basis (sg (PathConnectedSpace.somePath x (p (vertex 0))).toContinuousMap)
  let K:q7 k X 0 →ₗ[k] q7 k X 1:=q6.qF fun _ =>
    basis (ContinuousMap.const _ x)
  have h:∀ y,(chain k X).d (L y) = y - K ((chain k X).d y):=fun y => LinearMap.congr_fun
    (show (chain k X).d ∘ₗ L = LinearMap.id - K ∘ₗ (chain k X).d from qX fun p => by
      rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,qM,
        zj,zj,Fin.sum_univ_two,Fin.sum_univ_one,map_smul,
        qM]
      have e:∀ i:Fin 2,∀ t,(sg (PathConnectedSpace.somePath x (p (vertex 0))).toContinuousMap).comp
          (qz i) t = PathConnectedSpace.somePath x (p (vertex 0))
            (q9 (qr.vertex (i.succAbove 0))):=by
        intro i t
        rw [Subsingleton.elim t (vertex 0)]
        change PathConnectedSpace.somePath x (p (vertex 0)) (q9
          (qr.map i.succAbove (qr.vertex 0))) = _
        rw [qr.map_vertex]
      have e0:(sg (PathConnectedSpace.somePath x (p (vertex 0))).toContinuousMap).comp
          (qz 0) = p:=by
        ext t; rw [e 0 t,Subsingleton.elim t (vertex 0)]
        exact (congrArg _ xA).trans (Path.target _)
      have e1:(sg (PathConnectedSpace.somePath x (p (vertex 0))).toContinuousMap).comp
          (qz 1) = ContinuousMap.const _ x:=by
        ext t; rw [e 1 t]; exact (congrArg _ vV).trans (Path.source _)
      rw [e0,e1]
      simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_smul,
        LinearMap.id_apply]
      abel) y
  intro z hz
  exact ⟨L z,by rw [h,(Cycle.qG _).1 hz,map_zero,sub_zero]⟩
theorem vC {M:Type v} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [PathConnectedSpace M] (hM:z2 M 2) (x:M) (r:ℕ)
    (Φ:Abelianization (FundamentalGroup M x) ≃*
      (Multiplicative (Fin r → ℤ) × Multiplicative (ZMod 2)))
    {P:Type w} [PartialOrder P] [Finite P] (U:P → Set M) (hanti:Antitone U)
    (hop:∀ s,IsOpen (U s)) (hcon:∀ s,ContractibleSpace (U s))
    (hbas:∀ s t x,x∈U s → x∈U t → ∃ r,s≤ r∧t≤ r∧x∈U r) (hcov:∀ x,∃ s,x∈U s) :
    (∀ n,n ≠ 2 → ((OC P).chain ℚ).qK n) ∧
      ∑ n∈Finset.range (Nat.card P + 4),(-1:ℤ)^n * Nat.card ((OC P).C n) = r:=by
  have hv:∀ (k:Type) [Field k] s m,(q5 k (U s)).complex.qK m :=
    fun k _ s m => by
      have:=hcon s
      exact (Hom.qJ _ (w7 (k:=k) (U s) m)).1 zM
  have hMv:∀ (k:Type) [Field k] n,n ≠ 2 → n ≠ 3 → (chain k M).qK n:=by
    intro k _ n h2 h3
    rcases Nat.lt_or_ge n 4 with h | h
    · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · have : Nonempty M := ⟨x⟩
        exact kX
      · exact Z7
    · exact ys hM (by omega)
  obtain ⟨φ,hφ⟩:=vu (k:=ℚ) U hanti hop (hv ℚ) hbas hcov
  obtain ⟨ψ,hψ⟩:=vu (k:=ZMod 2) U hanti hop (hv (ZMod 2)) hbas hcov
  have hfin:∀ n,Module.Finite (ZMod 2) (((OC P).chain (ZMod 2)).M n):=fun n => by
    have:Finite ((OC P).C n):=inferInstanceAs (Finite {a:Fin n → P // StrictMono a})
    exact inferInstanceAs (Module.Finite (ZMod 2) ((OC P).C n →₀ ZMod 2))
  have hfH:Module.Finite (ZMod 2) (((OC P).chain (ZMod 2)).H 2):=inferInstance
  have:Module.Finite (ZMod 2) ((chain (ZMod 2) M).H 2):=Module.Finite.equiv (ψ.equiv (hψ 2))
  have h:=WS (P:=P) (r + 1) (by omega)
    (fun n h2 h3 => (φ.qJ (hφ n)).2 (hMv ℚ n h2 h3))
    (fun n h2 h3 => (ψ.qJ (hψ n)).2 (hMv (ZMod 2) n h2 h3))
    (((ψ.equiv (hψ 3)).finrank_eq).trans_le (xe (k:=ZMod 2) hM).1)
    (((φ.equiv (hφ 2)).finrank_eq).trans_le (Wx x r Φ))
    ((ZQ x r Φ).trans_eq (ψ.equiv (hψ 2)).finrank_eq.symm)
  exact ⟨h.1,by rw [h.2]; push_cast; ring⟩
end M507
end
end
-- END MODULE surface.lean

-- MODULE arith.lean : Mathlib
section
namespace M507
lemma wY {a b c:ℕ} (ha:2≤ a) (hab:a≤ b) (hbc:b≤ c)
    (h:(1:ℚ)/a + 1/b + 1/c < 1):(1:ℚ)/a + 1/b + 1/c≤ 41/42:=by
  have key:∀ m n:ℕ,0 < m → m≤ n → (1:ℚ)/n≤ 1/m:=fun m n hm hmn =>
    one_div_le_one_div_of_le (by exact_mod_cast hm) (by exact_mod_cast hmn)
  have hpos:∀ n:ℕ,(0:ℚ)≤ 1/n:=fun n => by positivity
  rcases Nat.lt_or_ge a 4 with h4 | h4
  · interval_cases a
    · -- a = 2
      rcases Nat.lt_or_ge b 5 with h5 | h5
      · interval_cases b
        · exfalso; have := hpos c; norm_num at h; linarith
        · rcases Nat.lt_or_ge c 7 with h7 | h7
          · exfalso; have := key c 6 (by omega) (by omega); norm_num at h this; linarith
          · have := key 7 c (by omega) h7; norm_num at this ⊢; linarith
        · rcases Nat.lt_or_ge c 5 with h7 | h7
          · exfalso; have := key c 4 (by omega) (by omega); norm_num at h this; linarith
          · have := key 5 c (by omega) h7; norm_num at this ⊢; linarith
      · have h1 := key 5 b (by omega) h5
        have h2:=key 5 c (by omega) (h5.trans hbc)
        norm_num at h1 h2 ⊢; linarith
    · -- a = 3
      rcases Nat.lt_or_ge c 4 with h5 | h5
      · exfalso
        have h1:=key c 3 (by omega) (by omega)
        have h2:=key b 3 (by omega) (by omega)
        norm_num at h h1 h2; linarith
      · have h1 := key 4 c (by omega) h5
        have h2:=key 3 b (by omega) hab
        norm_num at h1 h2 ⊢; linarith
  · have h1 := key 4 a (by omega) h4
    have h2:=key 4 b (by omega) (h4.trans hab)
    have h3:=key 4 c (by omega) ((h4.trans hab).trans hbc)
    norm_num at h1 h2 h3 ⊢; linarith
lemma tri {a b c:ℕ} (ha:2≤ a) (hb:2≤ b) (hc:2≤ c)
    (h:(1:ℚ)/a + 1/b + 1/c < 1):(1:ℚ)/a + 1/b + 1/c≤ 41/42:=by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3
  · exact wY ha h1 h2 h
  · exact wY ha h1 h2 h
  · have := wY ha h3 h2 (by linarith); linarith
  · have := wY hc h3 h1 (by linarith); linarith
  · have := wY hb h1 h3 (by linarith); linarith
  · have := wY hb h2 h3 (by linarith); linarith
  · have := wY hc h2 h1 (by linarith); linarith
  · have := wY hc h2 h1 (by linarith); linarith
lemma Q3 {n:ℕ} (hn:2≤ n):(1:ℚ)/2≤ 1 - 1/n:=by
  have:(1:ℚ)/n≤ 1/2:=one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  linarith
theorem Za {J:Type*} (s:Finset J) (m:J → ℕ) (hm:∀ j∈s,2≤ m j)
    (h:(2:ℚ) < ∑ j∈s,(1 - 1/(m j:ℚ))) :
    (2:ℚ) + 1/42≤∑ j∈s,(1 - 1/(m j:ℚ)):=by
  classical
  have hlow:(s.card:ℚ) * (1/2)≤∑ j∈s,(1 - 1/(m j:ℚ)):=by
    rw [← nsmul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ fun j hj => Q3 (hm j hj)
  have hup:∑ j∈s,(1 - 1/(m j:ℚ))≤ s.card:=by
    have:∑ j∈s,(1 - 1/(m j:ℚ))≤∑ _j∈s,(1:ℚ) :=
      Finset.sum_le_sum fun j _ => by have:(0:ℚ)≤ 1/(m j):=by positivity
                                      linarith
    simpa using this
  rcases Nat.lt_or_ge s.card 5 with h5 | h5
  · have h3 : 2 < s.card := by
      by_contra hc
      have:(s.card:ℚ)≤ 2:=by exact_mod_cast not_lt.1 hc
      linarith
    obtain h3 | h4:s.card = 3 ∨ s.card = 4:=by omega
    · obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.1 h3
      rw [Finset.sum_insert (by simp [hxy,hxz]),Finset.sum_insert (by simp [hyz]),
        Finset.sum_singleton] at h ⊢
      have:=tri (hm x (by simp)) (hm y (by simp)) (hm z (by simp)) (by linarith)
      linarith
    · -- not all equal to 2
      have hex:∃ j∈s,3≤ m j:=by
        by_contra hc; push Not at hc
        have:∑ j∈s,(1 - 1/(m j:ℚ)) = ∑ _j∈s,(1/2:ℚ):=Finset.sum_congr rfl fun j hj => by
          have:m j = 2:=by have:=hc j hj; have:=hm j hj; omega
          rw [this]; norm_num
        rw [this,Finset.sum_const,h4] at h; norm_num at h
      obtain ⟨j,hj,h3⟩:=hex
      rw [← Finset.add_sum_erase _ _ hj]
      have h1:((s.erase j).card:ℚ) * (1/2)≤∑ i∈s.erase j,(1 - 1/(m i:ℚ)):=by
        rw [← nsmul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ fun i hi => Q3 (hm i (Finset.mem_of_mem_erase hi))
      rw [Finset.card_erase_of_mem hj,h4] at h1
      have h2:(1:ℚ)/(m j)≤ 1/3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h3)
      norm_num at h1 h2 ⊢; linarith
  · have : (5 : ℚ) ≤ s.card := by exact_mod_cast h5
    linarith
theorem Zb {I:Type*} (s:Finset I) (n:I → ℕ) (w:I → ℚ) (b:ℕ)
    (hn:∀ i∈s,2≤ n i) (hw:∀ i∈s,w i = 1 ∨ w i = 1/2)
    (h:(0:ℚ) < b - 1 + ∑ i∈s,w i * (1 - 1/(n i:ℚ))) :
    (1:ℚ)/84≤ b - 1 + ∑ i∈s,w i * (1 - 1/(n i:ℚ)):=by
  classical
  have hterm:∀ i∈s,(1:ℚ)/4≤ w i * (1 - 1/(n i:ℚ)):=fun i hi => by
    have:=Q3 (hn i hi)
    rcases hw i hi with e | e <;> rw [e] <;> linarith
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · let t : Finset (I × Bool) := (s ×ˢ Finset.univ).filter fun p => w p.1 = 1 ∨ p.2 = true
    have ht:∑ p∈t,(1 - 1/(n p.1:ℚ)) = 2 * ∑ i∈s,w i * (1 - 1/(n i:ℚ)):=by
      rw [Finset.sum_filter,Finset.sum_product,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Fintype.sum_bool]
      rcases hw i hi with e | e
      · simp [e]; ring
      · have : ¬ (w i = 1) := by rw [e]; norm_num
        simp only [this,false_or,if_true,e]; norm_num; ring
    have hq:=Za t (fun p => n p.1) (fun p hp => hn _ (by
      have:=(Finset.mem_filter.1 hp).1; exact (Finset.mem_product.1 this).1)) (by
        rw [ht]; push_cast at h; linarith)
    rw [ht] at hq; push_cast at h ⊢; linarith
  · have hb' : (1 : ℚ) ≤ b := by exact_mod_cast hb
    rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · rw [Finset.sum_empty,add_zero] at h ⊢
      have:2≤ b:=by
        by_contra hc
        have:b = 1:=by omega
        rw [this] at h; norm_num at h
      have:(2:ℚ)≤ b:=by exact_mod_cast this
      linarith
    · have h1 : w i * (1 - 1/(n i : ℚ)) ≤ ∑ i ∈ s,w i * (1 - 1/(n i : ℚ)) :=
        Finset.single_le_sum (f:=fun i => w i * (1 - 1/(n i:ℚ)))
          (fun j hj => by have:=hterm j hj; linarith) hi
      have:=hterm i hi
      linarith
theorem xo {I:Type*} (s:Finset I) (n:I → ℕ) (w:I → ℚ) (b N G:ℕ)
    (hn:∀ i∈s,2≤ n i) (hw:∀ i∈s,w i = 1 ∨ w i = 1/2) (hG:0 < G)
    (h:(G:ℚ) = N * (b - 1 + ∑ i∈s,w i * (1 - 1/(n i:ℚ)))):N≤ 84 * G:=by
  have hG':(0:ℚ) < G:=by exact_mod_cast hG
  have hN:(0:ℚ)≤ N:=by positivity
  have hx:(0:ℚ) < b - 1 + ∑ i∈s,w i * (1 - 1/(n i:ℚ)):=by
    by_contra hc
    have:=mul_nonpos_of_nonneg_of_nonpos hN (not_lt.1 hc)
    linarith
  have h84:=Zb s n w b hn hw hx
  have:(N:ℚ) * (1/84)≤ G:=h ▸ mul_le_mul_of_nonneg_left h84 hN
  have:(N:ℚ)≤ 84 * G:=by linarith
  exact_mod_cast this
end M507
end
-- END MODULE arith.lean

-- MODULE geo.lean : Mathlib
section
open Metric Set Filter Topology
namespace M507
abbrev Pl:=EuclideanSpace ℝ (Fin 2)
structure Pkg (M:Type*) [MetricSpace M] where
  R:ℝ
  c:ℝ
  e:M → Pl → M
  hR:0 < R
  hc:0 < c
  zero:∀ p,e p 0 = p
  line:∀ p u s t,‖u‖ = 1 → |s|≤ R → |t|≤ R → dist (e p (s•u)) (e p (t•u)) = |s - t|
  surj:∀ p x,dist p x≤ R → ∃ v,‖v‖≤ R∧e p v = x
  cont:∀ p,ContinuousOn (e p) (closedBall 0 R)
  conv:∀ p q w t,‖w‖≤ R → dist p q≤ R → dist p (e q w)≤ R → 0≤ t → t≤ 1 →
    dist p (e q (t•w)) ^ 2 ≤
      (1 - t) * dist p q ^ 2 + t * dist p (e q w) ^ 2 - c * (t * (1 - t)) * ‖w‖ ^ 2
  inf:∀ p v w,‖v‖≤ R → ‖w‖≤ R →
    Tendsto (fun t:ℝ => dist (e p (t•v)) (e p (t•w)) / t) (𝓝[>] 0) (𝓝 ‖v - w‖)
namespace Pkg
variable {M:Type*} [MetricSpace M] (K:Pkg M)
lemma seg (q:M) {w:Pl} (hw:‖w‖≤ K.R) {s t:ℝ} (hs:|s|≤ 1) (ht:|t|≤ 1) :
    dist (K.e q (s•w)) (K.e q (t•w)) = |s - t| * ‖w‖:=by
  rcases eq_or_ne w 0 with rfl | h0
  · simp
  · have hn : 0 < ‖w‖ := norm_pos_iff.2 h0
    have h1:∀ s:ℝ,s•w = (s * ‖w‖)•(‖w‖⁻¹•w):=fun s => by
      rw [smul_smul,mul_assoc,mul_inv_cancel₀ hn.ne',mul_one]
    have h2:∀ {s:ℝ},|s|≤ 1 → |s * ‖w‖|≤ K.R:=fun {s} hs => by
      rw [abs_mul,abs_of_pos hn]; exact (mul_le_of_le_one_left hn.le hs).trans hw
    rw [h1 s,h1 t,K.line q _ _ _ (by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hn.ne'])
      (h2 hs) (h2 ht),← sub_mul,abs_mul,abs_of_pos hn]
lemma norm (p:M) {v:Pl} (hv:‖v‖≤ K.R):dist p (K.e p v) = ‖v‖:=by
  have:=K.seg p hv (s:=0) (t:=1) (by simp) (by simp)
  simpa [K.zero] using this
lemma smul_le {t:ℝ} {v:Pl} (hv:‖v‖≤ K.R) (h0:0≤ t) (h1:t≤ 1):‖t•v‖≤ K.R:=by
  rw [norm_smul,Real.norm_of_nonneg h0]
  exact (mul_le_of_le_one_left (norm_nonneg v) h1).trans hv
lemma uniq {q z:M} {w:Pl} {t:ℝ} (hw:‖w‖≤ K.R) (h0:0≤ t) (h1:t≤ 1)
    (hz:dist q z = t * ‖w‖) (hz':dist z (K.e q w) = (1 - t) * ‖w‖):z = K.e q (t•w):=by
  have hwn:=norm_nonneg w
  have hqm:dist q (K.e q (t•w)) = t * ‖w‖:=by
    rw [K.norm q (K.smul_le hw h0 h1),norm_smul,Real.norm_of_nonneg h0]
  have hmy:dist (K.e q (t•w)) (K.e q w) = (1 - t) * ‖w‖:=by
    have:=K.seg q hw (s:=t) (t:=1) (by rwa [abs_of_nonneg h0]) (by simp)
    rwa [one_smul,abs_sub_comm,abs_of_nonneg (by linarith)] at this
  generalize K.e q (t•w) = m at hqm hmy ⊢
  by_contra hne
  have hd:0 < dist m z:=dist_pos.2 (Ne.symm hne)
  have t1:t * ‖w‖≤‖w‖:=mul_le_of_le_one_left hwn h1
  have t2:(1 - t) * ‖w‖≤‖w‖:=mul_le_of_le_one_left hwn (by linarith)
  have hdR:dist m z≤ K.R:=by
    have a1:=dist_triangle_left m z q
    have a2:=dist_triangle_right m z (K.e q w)
    rw [hqm,hz] at a1
    rw [hmy,hz'] at a2
    linarith
  obtain ⟨v,hv,hvz⟩:=K.surj m z hdR
  have hvn:‖v‖ = dist m z:=by rw [← hvz,K.norm _ hv]
  have c1:=K.conv q m v (1/2) hv (by linarith) (by rw [hvz]; linarith) (by norm_num) (by norm_num)
  have c2:=K.conv (K.e q w) m v (1/2) hv (by rw [dist_comm]; linarith)
    (by rw [hvz,dist_comm]; linarith) (by norm_num) (by norm_num)
  rw [hvz,hqm,hz] at c1
  rw [hvz,dist_comm _ m,hmy,dist_comm _ z,hz'] at c2
  have hpos:0 < K.c * ‖v‖ ^ 2:=mul_pos K.hc (by rw [hvn]; positivity)
  have b1:dist q (K.e m ((1/2:ℝ)•v)) < t * ‖w‖ :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (by nlinarith)
  have b2:dist (K.e q w) (K.e m ((1/2:ℝ)•v)) < (1 - t) * ‖w‖ :=
    lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by linarith) hwn) (by nlinarith)
  have b3:=dist_triangle_right q (K.e q w) (K.e m ((1/2:ℝ)•v))
  rw [K.norm _ hw] at b3
  linarith
lemma vm {f:M → M} (hf:Isometry f) {p q:M} {v v':Pl} (hp:f p = q) (hv:‖v‖≤ K.R)
    (hv':‖v'‖≤ K.R) (h:f (K.e p v) = K.e q v') {t:ℝ} (h0:0≤ t) (h1:t≤ 1) :
    f (K.e p (t•v)) = K.e q (t•v'):=by
  have hn:‖v'‖ = ‖v‖:=by rw [← K.norm q hv',← h,← hp,hf.dist_eq,K.norm p hv]
  refine K.uniq hv' h0 h1 ?_ ?_
  · rw [← hp,hf.dist_eq,K.norm p (K.smul_le hv h0 h1),hn,norm_smul,Real.norm_of_nonneg h0]
  · have := K.seg p hv (s := t) (t := 1) (by rwa [abs_of_nonneg h0]) (by simp)
    rw [← h,hf.dist_eq,hn]
    rwa [one_smul,abs_sub_comm,abs_of_nonneg (by linarith)] at this
lemma inj (p:M) {v w:Pl} (hv:‖v‖≤ K.R) (hw:‖w‖≤ K.R) (h:K.e p v = K.e p w):v = w:=by
  have h1:∀ᶠ t:ℝ in 𝓝[>] 0,dist (K.e p (t•v)) (K.e p (t•w)) / t = 0:=by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have:K.e p (t•v) = K.e p (t•w):=K.vm isometry_id rfl hv hw h ht.1.le ht.2.le
    rw [this,dist_self,zero_div]
  have:=tendsto_nhds_unique (K.inf p v w hv hw)
    (tendsto_const_nhds.congr' (h1.mono fun _ h => h.symm))
  exact sub_eq_zero.1 (norm_eq_zero.1 this)
theorem lin {f:M → M} (hf:Isometry f) {p:M} (hp:f p = p) :
    ∃ A:Pl ≃ₗᵢ[ℝ] Pl,∀ v,‖v‖≤ K.R → f (K.e p v) = K.e p (A v):=by
  have hR:=K.hR
  have h0:∀ v:Pl,∃ v',‖v‖≤ K.R → ‖v'‖≤ K.R∧f (K.e p v) = K.e p v':=fun v => by
    by_cases hv:‖v‖≤ K.R
    · obtain ⟨v',h1,h2⟩ := K.surj p (f (K.e p v)) (by
        have:=hf.dist_eq p (K.e p v)
        rw [hp,K.norm p hv] at this
        rwa [this])
      exact ⟨v',fun _ => ⟨h1,h2.symm⟩⟩
    · exact ⟨0,fun h => absurd h hv⟩
  choose a ha using h0
  have hom:∀ {t:ℝ} {v:Pl},‖v‖≤ K.R → 0≤ t → t≤ 1 → a (t•v) = t•a v:=fun {t v} hv h0 h1 =>
    K.inj p (ha _ (K.smul_le hv h0 h1)).1 (K.smul_le (ha v hv).1 h0 h1)
      ((ha _ (K.smul_le hv h0 h1)).2.symm.trans (K.vm hf hp hv (ha v hv).1 (ha v hv).2 h0 h1))
  have iso:∀ {v w:Pl},‖v‖≤ K.R → ‖w‖≤ K.R → ‖a v - a w‖ = ‖v - w‖:=fun {v w} hv hw => by
    refine tendsto_nhds_unique (K.inf p _ _ (ha v hv).1 (ha w hw).1) ((K.inf p v w hv hw).congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    rw [← K.vm hf hp hv (ha v hv).1 (ha v hv).2 ht.1.le ht.2.le,
      ← K.vm hf hp hw (ha w hw).1 (ha w hw).2 ht.1.le ht.2.le,hf.dist_eq]
  let s:Pl → ℝ:=fun v => K.R / (K.R + ‖v‖)
  have s0:∀ v,0 < s v:=fun v => div_pos hR (by positivity)
  have s1:∀ v,s v≤ 1:=fun v => (div_le_one (by positivity)).2 (by linarith [norm_nonneg v])
  have sR:∀ {t:ℝ} {v:Pl},0 < t → t≤ s v → ‖t•v‖≤ K.R:=fun {t v} h0 h1 => by
    rw [norm_smul,Real.norm_of_nonneg h0.le]
    refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg v)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  let B:Pl → Pl:=fun v => (s v)⁻¹•a (s v•v)
  have hB:∀ {t:ℝ} {v:Pl},0 < t → t≤ s v → a (t•v) = t•B v:=fun {t v} h0 h1 => by
    have h2:t•v = (t / s v)•(s v•v):=by rw [smul_smul,div_mul_cancel₀ _ (s0 v).ne']
    rw [h2,hom (sR (s0 v) le_rfl) (div_pos h0 (s0 v)).le ((div_le_one (s0 v)).2 h1),smul_smul,
      div_eq_mul_inv]
  have hBi:Isometry B:=Isometry.of_dist_eq fun v w => by
    have ht:=lt_min (s0 v) (s0 w)
    have h3:=iso (sR ht (min_le_left _ _)) (sR ht (min_le_right _ _))
    rw [hB ht (min_le_left _ _),hB ht (min_le_right _ _),← smul_sub,← smul_sub,norm_smul,
      norm_smul] at h3
    rw [dist_eq_norm,dist_eq_norm]
    exact mul_left_cancel₀ (norm_ne_zero_iff.2 ht.ne') h3
  have B0:B 0 = 0:=by
    have:a ((0:ℝ)•(0:Pl)) = (0:ℝ)•a 0:=hom (by simpa using hR.le) le_rfl zero_le_one
    simp only [zero_smul] at this
    simp [B,this]
  let L:=hBi.affineIsometryOfStrictConvexSpace.linearIsometry
  have hL:∀ v,B v = L v:=fun v => by
    have:=hBi.affineIsometryOfStrictConvexSpace.map_vadd 0 v
    simpa [B0] using this
  refine ⟨L.toLinearIsometryEquiv rfl,fun v hv => ?_⟩
  rw [LinearIsometry.coe_toLinearIsometryEquiv,← hL,(ha v hv).2]
  congr 1
  have:=hB (s0 v) le_rfl
  rw [hom hv (s0 v).le (s1 v)] at this
  exact smul_right_injective _ (s0 v).ne' this
theorem xf [PreconnectedSpace M] {f:M → M} (hf:Isometry f) {p:M}
    (h:∀ v,‖v‖≤ K.R → f (K.e p v) = K.e p v) (x:M):f x = x:=by
  have hloc:∀ {q},(∀ v,‖v‖≤ K.R → f (K.e q v) = K.e q v) → q∈interior {x | f x = x} :=
    fun {q} hq => by
      refine mem_interior.2 ⟨ball q K.R,fun x hx => ?_,isOpen_ball,mem_ball_self K.hR⟩
      obtain ⟨v,hv,rfl⟩:=K.surj q x (by rw [dist_comm]; exact (mem_ball.1 hx).le)
      exact hq v hv
  have hcl:IsClosed (interior {x | f x = x}):=isClosed_of_closure_subset fun x hx => by
    have hfx:f x = x :=
      closure_minimal interior_subset (isClosed_eq hf.continuous continuous_id) hx
    obtain ⟨A,hA⟩:=K.lin hf hfx
    obtain ⟨y,hyS,hy⟩:=Metric.mem_closure_iff.1 hx K.R K.hR
    obtain ⟨v,hv,rfl⟩:=K.surj x y hy.le
    have hvR:‖v‖ < K.R:=by rwa [K.norm x hv] at hy
    have hvb:v∈ball (0:Pl) K.R:=by simpa using hvR
    have hev:∀ᶠ w in 𝓝 v,A w = w:=by
      have c1:ContinuousAt (K.e x) v :=
        (K.cont x).continuousAt (mem_of_superset (isOpen_ball.mem_nhds hvb) ball_subset_closedBall)
      filter_upwards [c1.eventually (isOpen_interior.mem_nhds hyS),isOpen_ball.mem_nhds hvb] with w h1 h2
      have hw:‖w‖≤ K.R:=by simpa using (mem_ball.1 h2).le
      have h3:K.e x w∈{x | f x = x}:=interior_subset h1
      exact K.inj x (by rw [A.norm_map]; exact hw) hw ((hA w hw).symm.trans h3)
    have hA1:∀ w,A w = w:=fun w => by
      have h1:Tendsto (fun t:ℝ => v + t•w) (𝓝[≠] 0) (𝓝 v):=by
        have:Continuous fun t:ℝ => v + t•w:=by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      obtain ⟨t,ht,ht0⟩:=((h1.eventually hev).and self_mem_nhdsWithin).exists
      rw [map_add,map_smul,hev.self_of_nhds] at ht
      exact smul_right_injective _ ht0 (add_left_cancel ht)
    exact hloc fun w hw => by rw [hA w hw,hA1]
  have hS:=IsClopen.eq_univ ⟨hcl,isOpen_interior⟩ ⟨p,hloc h⟩
  have h2:x∈interior {x | f x = x}:=hS ▸ mem_univ x
  have h3:x∈{x | f x = x}:=interior_subset h2
  exact h3
def Cap (S:Set (M × ℝ)):Set M:={x | ∀ a∈S,dist a.1 x < a.2}
variable {K}
lemma QJ {S:Set (M × ℝ)} (hS:∀ a∈S,a.2≤ K.R / 2) {q:M} {w:Pl} (hw:‖w‖≤ K.R)
    (hq:q∈Cap S) (hx:K.e q w∈Cap S) {t:ℝ} (h0:0≤ t) (h1:t≤ 1) :
    K.e q (t•w)∈Cap S:=fun a ha => by
  have b1:=hq a ha
  have b2:=hx a ha
  have b3:=hS a ha
  have hR:=K.hR
  have h:=K.conv a.1 q w t hw (by linarith) (by linarith) h0 h1
  refine lt_of_pow_lt_pow_left₀ 2 (dist_nonneg.trans b1.le) (h.trans_lt ?_)
  have c1:=pow_lt_pow_left₀ b1 dist_nonneg two_ne_zero
  have c2:=pow_lt_pow_left₀ b2 dist_nonneg two_ne_zero
  have c3:0≤ K.c * (t * (1 - t)) * ‖w‖ ^ 2 :=
    mul_nonneg (mul_nonneg K.hc.le (mul_nonneg h0 (by linarith))) (sq_nonneg _)
  rcases h0.eq_or_lt with rfl | h2
  · linarith
  · nlinarith [mul_lt_mul_of_pos_left c2 h2,mul_le_mul_of_nonneg_left c1.le (sub_nonneg.2 h1)]
theorem yA {S:Set (M × ℝ)} (hS:∀ a∈S,a.2≤ K.R / 2) (hne:S.Nonempty)
    (h:(Cap S).Nonempty):ContractibleSpace (Cap S):=by
  obtain ⟨q,hq⟩:=h
  obtain ⟨a,ha⟩:=hne
  have hsur:∀ x:Cap S,∃ v:closedBall (0:Pl) K.R,K.e q v = x:=fun x => by
    obtain ⟨v,hv,h⟩:=K.surj q x (by
      have:=dist_triangle_left q x.1 a.1
      have:=hq a ha
      have:=x.2 a ha
      have:=hS a ha
      linarith)
    exact ⟨⟨v,by simpa using hv⟩,h⟩
  choose l hl using hsur
  have hE:IsClosedEmbedding (fun v:closedBall (0:Pl) K.R => K.e q v) :=
    (continuousOn_iff_continuous_domRestrict.1 (K.cont q)).isClosedEmbedding fun v w h =>
      Subtype.ext (K.inj q (mem_closedBall_zero_iff.1 v.2) (mem_closedBall_zero_iff.1 w.2) h)
  have hlc:Continuous l:=hE.isEmbedding.continuous_iff.2 (by
    have:(fun v:closedBall (0:Pl) K.R => K.e q v) ∘ l = Subtype.val:=funext hl
    rw [this]; exact continuous_subtype_val)
  have nl:∀ x,‖(l x:Pl)‖≤ K.R:=fun x => mem_closedBall_zero_iff.1 (l x).2
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨q,hq⟩,⟨⟨⟨fun z => ⟨K.e q ((1 - (z.1:ℝ))•(l z.2:Pl)),
    QJ hS (nl _) hq (by rw [hl]; exact z.2.2) (by linarith [z.1.2.2]) (by linarith [z.1.2.1])⟩,
    ?_⟩,?_,?_⟩⟩⟩
  · refine Continuous.subtype_mk ((K.cont q).comp_continuous (by fun_prop) fun z => ?_) _
    simpa using K.smul_le (nl z.2) (t:=1 - (z.1:ℝ)) (by linarith [z.1.2.2]) (by linarith [z.1.2.1])
  · intro x; exact Subtype.ext (by simp [hl])
  · intro x; exact Subtype.ext (by simp [K.zero])
variable (K)
theorem QQ [CompactSpace M] [DecidableEq M] {s:Finset M} (hs:s.Nonempty) {r:ℝ} (hr:r≤ K.R / 2)
    {y:M} (hy:∀ v∈s,dist v y < r) :
    ∃ x,(∀ v∈s,dist v x < r)∧∀ f:M → M,Isometry f → s.image f = s → f x = x:=by
  let F:M → ℝ:=fun x => s.sup' hs fun v => dist v x
  have hF:Continuous F:=Continuous.finset_sup'_apply hs fun v _ => continuous_const.dist continuous_id
  have:Nonempty M:=⟨y⟩
  obtain ⟨x,-,hx⟩:=isCompact_univ.exists_isMinOn univ_nonempty hF.continuousOn
  have hmin:∀ z,F x≤ F z:=fun z => hx (mem_univ z)
  have hxr:∀ v∈s,dist v x < r:=fun v hv => (Finset.le_sup' (fun v => dist v x) hv).trans_lt
    ((hmin y).trans_lt ((Finset.sup'_lt_iff hs).2 hy))
  refine ⟨x,hxr,fun f hf hfs => ?_⟩
  have hle:∀ v∈s,dist v (f x)≤ F x:=fun v hv => by
    rw [← hfs] at hv
    obtain ⟨v',hv',rfl⟩:=Finset.mem_image.1 hv
    rw [hf.dist_eq]; exact Finset.le_sup' (fun v => dist v x) hv'
  by_contra hne
  obtain ⟨v0,hv0⟩:=hs
  have hd:dist x (f x)≤ K.R:=by
    have h1:=dist_triangle_left x (f x) v0
    have h2:=hxr v0 hv0
    have h3:=(hle v0 hv0).trans ((hmin y).trans ((Finset.sup'_lt_iff ⟨v0,hv0⟩).2 hy).le)
    linarith
  obtain ⟨w,hw,hwx⟩:=K.surj x (f x) hd
  have hw0:0 < ‖w‖:=by rw [← K.norm x hw,hwx]; exact dist_pos.2 (Ne.symm hne)
  refine absurd (hmin (K.e x ((1/2:ℝ)•w))) (not_le.2 ((Finset.sup'_lt_iff _).2 fun v hv => ?_))
  have h1:dist v x≤ F x:=Finset.le_sup' (fun v => dist v x) hv
  have h2:=hle v hv
  have hR:=K.hR
  have h3:F x≤ K.R:=by
    have:=(hmin y).trans ((Finset.sup'_lt_iff ⟨v0,hv0⟩).2 hy).le
    linarith
  have h:=K.conv v x w (1/2) hw (h1.trans h3) (by rw [hwx]; exact h2.trans h3) (by norm_num) (by norm_num)
  rw [hwx] at h
  have hpos:0 < K.c * ‖w‖ ^ 2:=mul_pos K.hc (by positivity)
  have h4:0≤ F x:=dist_nonneg.trans h1
  refine lt_of_pow_lt_pow_left₀ 2 h4 ?_
  nlinarith [pow_le_pow_left₀ dist_nonneg h1 2,pow_le_pow_left₀ dist_nonneg h2 2]
end Pkg
end M507
end
-- END MODULE geo.lean

-- MODULE arcs.lean : Geo
section
open Metric Set Filter Topology
namespace M507.Pkg
variable {M:Type*} [MetricSpace M] (K:Pkg M) {f:M → M}
def Iso (f:M → M):Set M:={x | f x = x∧∀ v,‖v‖≤ K.R → f (K.e x v) = K.e x v → v = 0}
def Dir (f:M → M):Set (M × Pl) :=
  {τ | f τ.1 = τ.1∧‖τ.2‖ = 1∧f (K.e τ.1 (K.R•τ.2)) = K.e τ.1 (K.R•τ.2)}
def yd (f:M → M) (C:Set M):Set (M × Pl) :=
  {σ | σ∈K.Dir f∧σ.1 ∉ C∧∀ᶠ t in 𝓝[>] (0:ℝ),K.e σ.1 (t•σ.2)∈C}
variable {K}
lemma nsmul {u:Pl} (hu:‖u‖ = 1) {t:ℝ} (ht:|t|≤ K.R):‖t•u‖≤ K.R:=by
  rwa [norm_smul,hu,mul_one,Real.norm_eq_abs]
lemma wt {x:M} {u:Pl} (hu:‖u‖ = 1) {t:ℝ} (ht:|t|≤ K.R) :
    dist x (K.e x (t•u)) = |t|:=by
  rw [K.norm x (nsmul hu ht),norm_smul,hu,mul_one,Real.norm_eq_abs]
lemma Zm (hf:Isometry f) {x:M} (hx:f x = x) {v:Pl} (hv:‖v‖≤ K.R) (h0:v ≠ 0)
    (h:f (K.e x v) = K.e x v):(x,‖v‖⁻¹•v)∈K.Dir f:=by
  have hn:0 < ‖v‖:=norm_pos_iff.2 h0
  have hu:‖‖v‖⁻¹•v‖ = 1:=by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hn.ne']
  obtain ⟨A,hA⟩:=K.lin hf hx
  have h1:A v = v:=K.inj x (by rwa [A.norm_map]) hv ((hA v hv).symm.trans h)
  refine ⟨hx,hu,?_⟩
  change f (K.e x (K.R•‖v‖⁻¹•v)) = K.e x (K.R•‖v‖⁻¹•v)
  rw [hA _ (nsmul hu (abs_of_pos K.hR).le),map_smul,map_smul,h1]
lemma Zn (hf:Isometry f) {x:M} {u:Pl} (h:(x,u)∈K.Dir f) {A:Pl ≃ₗᵢ[ℝ] Pl}
    (hA:∀ v,‖v‖≤ K.R → f (K.e x v) = K.e x (A v)):A u = u:=by
  have hR:‖K.R•u‖≤ K.R:=nsmul h.2.1 (abs_of_pos K.hR).le
  have h4:A (K.R•u) = K.R•u :=
    K.inj x (by rwa [A.norm_map]) hR ((hA _ hR).symm.trans h.2.2)
  rw [map_smul] at h4
  exact smul_right_injective _ K.hR.ne' h4
lemma ye (hf:Isometry f) {x:M} {u:Pl} (h:(x,u)∈K.Dir f) {t:ℝ} (ht:|t|≤ K.R) :
    f (K.e x (t•u)) = K.e x (t•u):=by
  obtain ⟨A,hA⟩:=K.lin hf h.1
  rw [hA _ (nsmul h.2.1 ht),map_smul,Zn hf h hA]
lemma Zo (hf:Isometry f) {x:M} {u:Pl} (h:(x,u)∈K.Dir f):(x,-u)∈K.Dir f:=by
  refine ⟨h.1,(norm_neg u).trans h.2.1,?_⟩
  have:=ye hf h (t:=-K.R) (by rw [abs_neg,abs_of_pos K.hR])
  change f (K.e x (K.R•-u)) = K.e x (K.R•-u)
  rwa [smul_neg,← neg_smul]
lemma vj [PreconnectedSpace M] (hf:Isometry f) (hne:∃ y,f y ≠ y) {x:M} {u:Pl}
    (h:(x,u)∈K.Dir f) {v:Pl} (hv:‖v‖≤ K.R) (hfv:f (K.e x v) = K.e x v) :
    ∃ t:ℝ,t•u = v:=by
  by_contra hc
  push Not at hc
  obtain ⟨A,hA⟩:=K.lin hf h.1
  have hA1:A v = v:=K.inj x (by rwa [A.norm_map]) hv ((hA v hv).symm.trans hfv)
  have hA2:A u = u:=Zn hf h hA
  have hu0:u ≠ 0:=fun e => by
    have:=h.2.1
    simp [e] at this
  have li:LinearIndependent ℝ ![u,v]:=(LinearIndependent.pair_iff' hu0).2 hc
  have hs:Submodule.span ℝ (Set.range ![u,v]) = ⊤:=by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card li]; simp
  have hA3:(A.toLinearEquiv:Pl →ₗ[ℝ] Pl) = LinearMap.id:=LinearMap.ext_on hs (by
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hA2
    · exact hA1)
  obtain ⟨y,hy⟩:=hne
  exact hy (K.xf hf (p:=x) (fun w hw => by
    rw [hA w hw]; exact congrArg _ (LinearMap.congr_fun hA3 w)) y)
lemma Z9 {S:Set (M × ℝ)} (hS:∀ a∈S,a.2≤ K.R / 2) {q y z:M} (hq:q∈Cap S)
    (hy:y∈Cap S) (hR:dist q y≤ K.R) (h:dist q z + dist z y = dist q y):z∈Cap S:=by
  obtain ⟨w,hw,rfl⟩:=K.surj q y hR
  have hn:=K.norm q hw
  rcases eq_or_ne w 0 with rfl | h0
  · have : dist q z = 0 := by
      rw [hn,norm_zero] at h
      linarith [dist_nonneg (x:=q) (y:=z),dist_nonneg (x:=z) (y:=K.e q 0)]
    rwa [← dist_eq_zero.1 this]
  · have hp : 0 < ‖w‖ := norm_pos_iff.2 h0
    have hz1:dist q z≤‖w‖:=by linarith [dist_nonneg (x:=z) (y:=K.e q w)]
    have:=K.uniq (q:=q) (z:=z) (t:=dist q z / ‖w‖) hw (by positivity) ((div_le_one hp).2 hz1)
      (by rw [div_mul_cancel₀ _ hp.ne'])
      (by rw [sub_mul,div_mul_cancel₀ _ hp.ne',one_mul]; linarith)
    rw [this]
    exact QJ hS hw hq hy (by positivity) ((div_le_one hp).2 hz1)
lemma arm (hf:Isometry f) {C:Set M} (hC:IsOpen C)
    (hd:∀ q∈C,∀ y∈C,dist q y < K.R / 2) {x0:M} (h0:x0∈C) {u:Pl}
    (h:(x0,u)∈K.Dir f) :
    ∃ (b:ℝ) (τ:M × Pl),0 < b∧b≤ K.R / 2∧τ.1 = K.e x0 (b•u)∧τ∈K.Dir f∧τ.1 ∉ C ∧
      (∀ t,0≤ t → t≤ b → K.e τ.1 (t•τ.2) = K.e x0 ((b - t)•u)) ∧
      ∀ t,0≤ t → t < b → K.e x0 (t•u)∈C:=by
  have hR:=K.hR
  have hu:‖u‖ = 1:=h.2.1
  have hcont:ContinuousOn (fun t:ℝ => K.e x0 (t•u)) (Icc 0 K.R) :=
    (K.cont x0).comp (by fun_prop) fun t ht =>
      mem_closedBall_zero_iff.2 (nsmul hu (by rw [abs_of_nonneg ht.1]; exact ht.2))
  have hT:IsCompact (Icc 0 K.R ∩ (fun t:ℝ => K.e x0 (t•u)) ⁻¹' Cᶜ) :=
    isCompact_Icc.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_Icc hC.isClosed_compl) inter_subset_left
  have hhalf:K.R / 2∈Icc 0 K.R ∩ (fun t:ℝ => K.e x0 (t•u)) ⁻¹' Cᶜ :=
    ⟨⟨by linarith,by linarith⟩,fun hc => by
      have h1:|K.R / 2| = K.R / 2:=abs_of_pos (by linarith)
      have:=hd _ h0 _ hc
      rw [wt hu (by rw [h1]; linarith),h1] at this
      exact lt_irrefl _ this⟩
  obtain ⟨b,⟨hb,hbC⟩,hbmin⟩:=hT.exists_isLeast ⟨_,hhalf⟩
  have hb0:0 < b:=hb.1.lt_of_ne fun e => hbC (by
    change K.e x0 (b•u)∈C
    rw [← e,zero_smul,K.zero]; exact h0)
  have hbR:b≤ K.R / 2:=hbmin hhalf
  have hin:∀ t,0≤ t → t < b → K.e x0 (t•u)∈C:=fun t h1 h2 => by
    by_contra hc
    exact absurd (hbmin ⟨⟨h1,h2.le.trans hb.2⟩,hc⟩) (not_le.2 h2)
  have habs:|b|≤ K.R:=by rw [abs_of_pos hb0]; exact hb.2
  obtain ⟨w,hw,hwx⟩:=K.surj (K.e x0 (b•u)) x0 (by rw [dist_comm,wt hu habs]; exact habs)
  have hwn:‖w‖ = b:=by
    rw [← K.norm _ hw,hwx,dist_comm,wt hu habs,abs_of_pos hb0]
  have hw0:w ≠ 0:=norm_pos_iff.1 (hwn ▸ hb0)
  refine ⟨b,(K.e x0 (b•u),‖w‖⁻¹•w),hb0,hbR,rfl,
    Zm hf (ye hf h habs) hw hw0 (by rw [hwx]; exact h.1),hbC,fun t h1 h2 => ?_,hin⟩
  have e1:K.e x0 ((b - t)•u) = K.e (K.e x0 (b•u)) ((t / b)•w):=by
    have a0:|b - t| = b - t:=abs_of_nonneg (by linarith)
    have a1:|b - t|≤ K.R:=by rw [a0]; linarith [hb.2]
    refine K.uniq hw (by positivity) ((div_le_one hb0).2 h2) ?_ ?_
    · rw [K.line x0 u _ _ hu habs a1,hwn,div_mul_cancel₀ _ hb0.ne',sub_sub_cancel,
        abs_of_nonneg h1]
    · rw [hwx,dist_comm,wt hu a1,hwn,sub_mul,div_mul_cancel₀ _ hb0.ne',one_mul,a0]
  change K.e (K.e x0 (b•u)) (t•‖w‖⁻¹•w) = _
  rw [e1,hwn,smul_smul,div_eq_mul_inv]
lemma xI [PreconnectedSpace M] (hf:Isometry f) (hne:∃ y,f y ≠ y) {C:Set M}
    (hd:∀ q∈C,∀ y∈C,dist q y < K.R / 2)
    (hb:∀ q∈C,∀ y∈C,∀ z,dist q z + dist z y = dist q y → z∈C)
    {x0:M} (h0:x0∈C) {u:Pl} (h:(x0,u)∈K.Dir f) {b:ℝ} {τ:M × Pl} (hb0:0 < b)
    (hbR:b≤ K.R / 2) (h1:τ.1 = K.e x0 (b•u)) (h2:τ∈K.Dir f) (h3:τ.1 ∉ C)
    (h4:∀ t,0≤ t → t≤ b → K.e τ.1 (t•τ.2) = K.e x0 ((b - t)•u))
    (h5:∀ t,0≤ t → t < b → K.e x0 (t•u)∈C) {σ:M × Pl} (hσ:σ∈K.yd f C)
    {c:ℝ} (hc0:0≤ c) (hcR:c≤ K.R) (hc:σ.1 = K.e x0 (c•u)):σ = τ:=by
  obtain ⟨hσD,hσC,hg⟩:=hσ
  have hR:=K.hR
  have hu:‖u‖ = 1:=h.2.1
  have hba:|b|≤ K.R:=by rw [abs_of_pos hb0]; linarith
  have hbc:b≤ c:=by
    by_contra hlt
    exact hσC (hc ▸ h5 c hc0 (not_le.1 hlt))
  have hcb:c≤ b:=by
    by_contra hlt
    push Not at hlt
    have hmin:(0:ℝ) < min (c - b) (K.R / 2):=lt_min (by linarith) (by linarith)
    obtain ⟨t,ht,ht1⟩:=(hg.and (Ioo_mem_nhdsGT hmin)).exists
    have t1:t < c - b:=ht1.2.trans_le (min_le_left _ _)
    have t2:t < K.R / 2:=ht1.2.trans_le (min_le_right _ _)
    have hat:|t|≤ K.R:=by rw [abs_of_pos ht1.1]; linarith
    have hfy:=ye hf hσD hat
    have hty:=wt (K:=K) (x:=σ.1) hσD.2.1 hat
    generalize K.e σ.1 (t•σ.2) = y at ht hfy hty
    obtain ⟨v,hv,hvy⟩:=K.surj x0 y (by linarith [hd _ h0 _ ht])
    obtain ⟨s,hs⟩:=vj hf hne h hv (by rw [hvy]; exact hfy)
    have hsR:|s|≤ K.R:=by
      rwa [← hs,norm_smul,hu,mul_one,Real.norm_eq_abs] at hv
    have hys:y = K.e x0 (s•u):=by rw [hs,hvy]
    have hcs:|c - s| = t:=by
      rw [← K.line x0 u c s hu (by rwa [abs_of_nonneg hc0]) hsR,← hc,← hys,hty,abs_of_pos ht1.1]
    have hsb:b < s:=by linarith [le_abs_self (c - s)]
    refine h3 (hb x0 h0 y ht τ.1 ?_)
    rw [h1,hys,wt hu hba,K.line x0 u b s hu hba hsR,wt hu hsR,abs_of_pos hb0,
      abs_of_neg (by linarith),abs_of_pos (hb0.trans hsb)]
    ring
  obtain rfl:c = b:=le_antisymm hcb hbc
  have hσ1:σ.1 = τ.1:=hc.trans h1.symm
  obtain ⟨s,hs⟩:=vj hf hne (x:=τ.1) (u:=τ.2) h2
    (nsmul hσD.2.1 (abs_of_pos hR).le) (by rw [← hσ1]; exact hσD.2.2)
  have hsa:|s| = K.R:=by
    have:=congrArg (fun z:Pl => ‖z‖) hs
    rwa [norm_smul,norm_smul,h2.2.1,hσD.2.1,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hR] at this
  rcases (abs_eq hR.le).1 hsa with rfl | rfl
  · exact Prod.ext hσ1 (smul_right_injective _ hR.ne' hs.symm)
  · exfalso
    have hσ2:σ.2 = -τ.2:=smul_right_injective Pl hR.ne' (by
      change K.R•σ.2 = K.R•-τ.2
      rw [← hs,smul_neg,neg_smul])
    obtain ⟨t,ht,ht1⟩:=(hg.and (Ioo_mem_nhdsGT hb0)).exists
    have hat:|t|≤ K.R:=by rw [abs_of_pos ht1.1]; linarith [ht1.2]
    have hat':|-t|≤ K.R:=by rwa [abs_neg]
    rw [hσ1,hσ2,smul_neg,← neg_smul] at ht
    have hq:K.e τ.1 (t•τ.2)∈C:=by
      rw [h4 t ht1.1.le ht1.2.le]; exact h5 _ (by linarith [ht1.2]) (by linarith [ht1.1])
    refine h3 (hb _ hq _ ht τ.1 ?_)
    rw [K.line τ.1 τ.2 t (-t) h2.2.1 hat hat',dist_comm _ τ.1,wt h2.2.1 hat,
      wt h2.2.1 hat',abs_neg,sub_neg_eq_add,abs_of_pos ht1.1,
      abs_of_pos (by linarith [ht1.1])]
theorem xJ [PreconnectedSpace M] (hf:Isometry f) (hne:∃ y,f y ≠ y) {C:Set M}
    (hC:IsOpen C) (hd:∀ q∈C,∀ y∈C,dist q y < K.R / 2)
    (hb:∀ q∈C,∀ y∈C,∀ z,dist q z + dist z y = dist q y → z∈C)
    {x0:M} (h0:x0∈C) (hx:f x0 = x0) :
    (∃ x,K.Iso f ∩ C = {x}∧K.yd f C = ∅) ∨ (K.Iso f ∩ C = ∅∧(K.yd f C).ncard = 2):=by
  have hR:=K.hR
  have key:∀ x∈C,x∈K.Iso f → ∀ y∈C,f y = y → y = x:=fun x hxC hxI y hy hfy => by
    obtain ⟨v,hv,rfl⟩:=K.surj x y (by linarith [hd _ hxC _ hy])
    rw [hxI.2 v hv hfy,K.zero]
  by_cases hI:x0∈K.Iso f
  · refine Or.inl ⟨x0,?_,?_⟩
    · ext y
      exact ⟨fun hy => key x0 h0 hI y hy.2 hy.1.1,by rintro rfl; exact ⟨hI,h0⟩⟩
    · refine Set.eq_empty_of_forall_notMem fun σ hσ => ?_
      obtain ⟨hσD,-,hg⟩:=hσ
      have hg2:∀ᶠ t in 𝓝[>] (0:ℝ),K.e σ.1 (t•σ.2) = x0:=by
        filter_upwards [hg,Ioo_mem_nhdsGT hR] with t ht ht1
        exact key x0 h0 hI _ ht (ye hf hσD (by rw [abs_of_pos ht1.1]; exact ht1.2.le))
      obtain ⟨ε,hε,hsub⟩:=mem_nhdsGT_iff_exists_Ioo_subset.1 (hg2.and (Ioo_mem_nhdsGT hR))
      have hε':(0:ℝ) < ε:=hε
      obtain ⟨a1,a2⟩:=hsub (show ε / 2∈Ioo 0 ε from ⟨by linarith,by linarith⟩)
      obtain ⟨b1,b2⟩:=hsub (show ε / 4∈Ioo 0 ε from ⟨by linarith,by linarith⟩)
      have:=K.line σ.1 σ.2 (ε / 2) (ε / 4) hσD.2.1 (by rw [abs_of_pos a2.1]; exact a2.2.le)
        (by rw [abs_of_pos b2.1]; exact b2.2.le)
      rw [a1,b1,dist_self,eq_comm,abs_eq_zero] at this
      linarith
  · right
    have:∃ v,‖v‖≤ K.R∧f (K.e x0 v) = K.e x0 v∧v ≠ 0:=by
      by_contra hc
      push Not at hc
      exact hI ⟨hx,hc⟩
    obtain ⟨v,hv,hfv,hv0⟩:=this
    have hu:=Zm hf hx hv hv0 hfv
    generalize ‖v‖⁻¹•v = u at hu
    have hu1:‖u‖ = 1:=hu.2.1
    refine ⟨Set.eq_empty_of_forall_notMem fun y hy => ?_,?_⟩
    · obtain rfl := key y hy.2 hy.1 x0 h0 hx
      exact hI hy.1
    · obtain ⟨b,τ,a1,a2,a3,a4,a5,a6,a7⟩ := arm hf hC hd h0 hu
      obtain ⟨b',τ',b1,b2,b3,b4,b5,b6,b7⟩:=arm hf hC hd h0 (Zo hf hu)
      have mem:∀ {b:ℝ} {τ:M × Pl} {u:Pl},0 < b → τ∈K.Dir f → τ.1 ∉ C →
          (∀ t,0≤ t → t≤ b → K.e τ.1 (t•τ.2) = K.e x0 ((b - t)•u)) →
          (∀ t,0≤ t → t < b → K.e x0 (t•u)∈C) → τ∈K.yd f C :=
        fun {b τ u} c1 c2 c3 c4 c5 => ⟨c2,c3,by
          filter_upwards [Ioo_mem_nhdsGT c1] with t ht
          rw [c4 t ht.1.le ht.2.le]; exact c5 _ (by linarith [ht.2]) (by linarith [ht.1])⟩
      have hset:K.yd f C = {τ,τ'}:=by
        ext σ
        constructor
        · intro hσ
          obtain ⟨t,ht,ht1⟩:=(hσ.2.2.and (Ioo_mem_nhdsGT (half_pos hR))).exists
          have hx0σ:dist x0 σ.1≤ K.R:=by
            have c1:=hd _ h0 _ ht
            have c2:=wt (K:=K) (x:=σ.1) hσ.1.2.1 (t:=t)
              (by rw [abs_of_pos ht1.1]; linarith [ht1.2])
            rw [abs_of_pos ht1.1] at c2
            linarith [dist_triangle_right x0 σ.1 (K.e σ.1 (t•σ.2)),ht1.2]
          obtain ⟨w,hw,hwσ⟩:=K.surj x0 σ.1 hx0σ
          obtain ⟨c,rfl⟩:=vj hf hne hu hw (by rw [hwσ]; exact hσ.1.1)
          have hcR:|c|≤ K.R:=by rwa [norm_smul,hu1,mul_one,Real.norm_eq_abs] at hw
          rcases le_total 0 c with hc | hc
          · exact Or.inl (xI hf hne hd hb h0 hu a1 a2 a3 a4 a5 a6 a7 hσ hc
              ((le_abs_self c).trans hcR) hwσ.symm)
          · exact Or.inr (xI hf hne hd hb h0 (Zo hf hu) b1 b2 b3 b4 b5 b6 b7 hσ
              (c:=-c) (by linarith) ((neg_le_abs c).trans hcR) (by rw [neg_smul_neg]; exact hwσ.symm))
        · rintro (rfl | rfl)
          · exact mem a1 a4 a5 a6 a7
          · exact mem b1 b4 b5 b6 b7
      rw [hset]
      refine Set.ncard_pair fun e => ?_
      have e1:K.e x0 (b•u) = K.e x0 (b'•-u):=by rw [← a3,← b3,e]
      have e2:=K.inj x0 (nsmul hu1 (by rw [abs_of_pos a1]; linarith))
        (nsmul (by rwa [norm_neg]) (by rw [abs_of_pos b1]; linarith)) e1
      rw [smul_neg,← neg_smul] at e2
      have hu0:u ≠ 0:=fun e => by simp [e] at hu1
      have:=smul_left_injective ℝ hu0 e2
      linarith
end M507.Pkg
end
-- END MODULE arcs.lean

-- MODULE rot.lean : Geo Arcs
section
noncomputable section
namespace M507.Pkg
def sg (A:Pl ≃ₗᵢ[ℝ] Pl):ℝ:=LinearMap.det (A.toLinearEquiv:Pl →ₗ[ℝ] Pl)
lemma QR (A B:Pl ≃ₗᵢ[ℝ] Pl):sg (B.trans A) = sg A * sg B:=by
  rw [sg,sg,sg,← LinearMap.det_comp]; rfl
lemma coords (A:Pl ≃ₗᵢ[ℝ] Pl):∃ a b c d:ℝ,
    (∀ v:Pl,(A v) 0 = a * v 0 + b * v 1∧(A v) 1 = c * v 0 + d * v 1) ∧
    a^2 + c^2 = 1∧b^2 + d^2 = 1∧a * b + c * d = 0∧sg A = a * d - b * c:=by
  let E:Fin 2 → Pl:=fun i => EuclideanSpace.single i (1:ℝ)
  have hv:∀ v:Pl,v = v 0•E 0 + v 1•E 1:=fun v => by
    ext i; fin_cases i <;> simp [E]
  have hi:∀ i j,(A (E i)) 0 * (A (E j)) 0 + (A (E i)) 1 * (A (E j)) 1 = if i = j then 1 else 0 :=
    fun i j => by
      have h1:=A.inner_map_map (E i) (E j)
      rw [PiLp.inner_apply,Fin.sum_univ_two] at h1
      simp only [RCLike.inner_apply,conj_trivial] at h1
      rw [mul_comm ((A (E i)) 0),mul_comm ((A (E i)) 1),h1]
      simp [E,EuclideanSpace.inner_single_left,eq_comm]
  refine ⟨(A (E 0)) 0,(A (E 1)) 0,(A (E 0)) 1,(A (E 1)) 1,fun v => ?_,?_,?_,?_,?_⟩
  · have h1 : A v = v 0 • A (E 0) + v 1 • A (E 1) := by
      conv_lhs => rw [hv v]
      rw [map_add,map_smul,map_smul]
    rw [h1]
    constructor <;> simp <;> ring
  · have := hi 0 0; simp at this; linarith
  · have := hi 1 1; simp at this; linarith
  · have := hi 0 1; simp at this; linarith
  · rw [sg,← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply,E]
lemma QH (A:Pl ≃ₗᵢ[ℝ] Pl):sg A = 1 ∨ sg A = -1:=by
  obtain ⟨a,b,c,d,-,h1,h2,h3,h4⟩:=coords A
  refine mul_self_eq_one_iff.1 ?_
  rw [h4]
  linear_combination (b^2 + d^2) * h1 + h2 - (a * b + c * d) * h3
lemma ZI {A:Pl ≃ₗᵢ[ℝ] Pl} (h:sg A = -1):∃ v:Pl,v ≠ 0∧A v = v:=by
  obtain ⟨a,b,c,d,hA,h1,h2,h3,h4⟩:=coords A
  have h5:(a + d)^2 + (b - c)^2 = 0:=by rw [h4] at h; linear_combination h1 + h2 + 2 * h
  have h6:d = -a:=by nlinarith [sq_nonneg (a + d),sq_nonneg (b - c)]
  have h7:b = c:=by nlinarith [sq_nonneg (a + d),sq_nonneg (b - c)]
  subst h6 h7
  by_cases ha:a = -1
  · have hb : b = 0 := by rw [ha] at h1; nlinarith
    refine ⟨!₂[0,1],fun e => by simpa using congrFun (congrArg WithLp.ofLp e) 1,?_⟩
    ext i; fin_cases i
    · simpa [hb] using (hA !₂[0,1]).1
    · simpa [ha] using (hA !₂[0,1]).2
  · refine ⟨!₂[1 + a,b],fun e => ha ?_,?_⟩
    · have : 1 + a = 0 := by simpa using congrFun (congrArg WithLp.ofLp e) 0
      linarith
    · ext i; fin_cases i
      · have := (hA !₂[1 + a,b]).1
        simp at this ⊢; rw [this]; linear_combination h1
      · have := (hA !₂[1 + a,b]).2
        simp at this ⊢; rw [this]; ring
lemma ZJ {A:Pl ≃ₗᵢ[ℝ] Pl} (h:sg A = 1) {v:Pl} (hv:v ≠ 0) (hAv:A v = v) (w:Pl) :
    A w = w:=by
  obtain ⟨a,b,c,d,hA,h1,h2,h3,h4⟩:=coords A
  have h5:(a - d)^2 + (b + c)^2 = 0:=by rw [h4] at h; linear_combination h1 + h2 - 2 * h
  have h6:d = a:=by nlinarith [sq_nonneg (a - d),sq_nonneg (b + c)]
  have h7:b = -c:=by nlinarith [sq_nonneg (a - d),sq_nonneg (b + c)]
  subst h6 h7
  have e0:=(hA v).1
  have e1:=(hA v).2
  rw [hAv] at e0 e1
  have hp:0 < (v 0)^2 + (v 1)^2:=by
    by_contra hc
    have z0:v 0 = 0:=by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
    have z1:v 1 = 0:=by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
    exact hv (by ext i; fin_cases i <;> simp [z0,z1])
  have h8:((d - 1)^2 + c^2) * ((v 0)^2 + (v 1)^2) = 0:=by
    linear_combination (-(d - 1) * v 0 + c * v 1) * e0 + (-c * v 0 - (d - 1) * v 1) * e1
  have h9:(d - 1)^2 + c^2 = 0:=(mul_eq_zero.1 h8).resolve_right hp.ne'
  have ha:d = 1:=by nlinarith [sq_nonneg (d - 1),sq_nonneg c]
  have hc:c = 0:=by nlinarith [sq_nonneg (d - 1),sq_nonneg c]
  ext i; fin_cases i
  · simpa [ha,hc] using (hA w).1
  · simpa [ha,hc] using (hA w).2
variable {M:Type*} [MetricSpace M] {K:Pkg M} {f:M → M}
theorem iso_iff [PreconnectedSpace M] (hf:Isometry f) (hne:∃ y,f y ≠ y) {x:M} (hx:f x = x)
    {A:Pl ≃ₗᵢ[ℝ] Pl} (hA:∀ v,‖v‖≤ K.R → f (K.e x v) = K.e x (A v)) :
    x∈K.Iso f ↔ sg A = 1:=by
  constructor
  · intro h
    refine (QH A).resolve_right fun h1 => ?_
    obtain ⟨v,hv,hAv⟩:=ZI h1
    have hn:0 < ‖v‖:=norm_pos_iff.2 hv
    have hu:‖(K.R * ‖v‖⁻¹)•v‖≤ K.R:=by
      rw [norm_smul,Real.norm_of_nonneg (mul_nonneg K.hR.le (by positivity)),mul_assoc,
        inv_mul_cancel₀ hn.ne',mul_one]
    have:=h.2 _ hu (by rw [hA _ hu,map_smul,hAv])
    exact (smul_ne_zero (mul_pos K.hR (by positivity)).ne' hv) this
  · refine fun h => ⟨hx,fun v hv hfv => ?_⟩
    by_contra h0
    have hAv:A v = v:=K.inj x (by rwa [A.norm_map]) hv ((hA v hv).symm.trans hfv)
    obtain ⟨y,hy⟩:=hne
    exact hy (K.xf hf (p:=x) (fun w hw => by rw [hA w hw,ZJ h h0 hAv]) y)
end M507.Pkg
end
end
-- END MODULE rot.lean

-- MODULE orbit.lean : Geo Arcs Rot Arith
section
noncomputable section
open Set
namespace M507.Pkg
variable {M:Type*} [MetricSpace M] (K:Pkg M)
lemma QL {f g:M ≃ᵢ M} {x:M} (h:x∈K.Iso f):g x∈K.Iso (g * f * g⁻¹):=by
  have hc:∀ y,(g * f * g⁻¹) (g y) = g (f y):=fun y => by
    change g (f (g.symm (g y))) = _; rw [g.symm_apply_apply]
  refine ⟨by rw [hc,h.1],fun v hv hfv => ?_⟩
  obtain ⟨z,hz⟩:=g.surjective (K.e (g x) v)
  have h1:f z = z:=by rw [← hz,hc] at hfv; exact g.injective hfv
  have h2:dist x z = ‖v‖:=by rw [← g.dist_eq,hz,K.norm _ hv]
  obtain ⟨w,hw,rfl⟩:=K.surj x z (h2.trans_le hv)
  have h3:w = 0:=h.2 w hw h1
  rw [K.norm x hw,h3,norm_zero] at h2
  exact norm_eq_zero.1 h2.symm
def k5 (H:Subgroup (M ≃ᵢ M)) (x:M):ℕ:=Nat.card {h:H // h = 1 ∨ x∈K.Iso h.1}
def jA (H:Subgroup (M ≃ᵢ M)) (x:M):ℕ:=Nat.card {h:H // h.1 x = x}
theorem vk [PreconnectedSpace M] (H:Subgroup (M ≃ᵢ M)) [Finite H] (x:M) :
    jA H x = k5 K H x ∨ jA H x = 2 * k5 K H x:=by
  let S:Subgroup H :=
    { carrier:={h | h.1 x = x}
      one_mem':=rfl
      mul_mem':=fun {a b} ha hb => by
        change a.1 (b.1 x) = x
        rw [show b.1 x = x from hb]; exact ha
      inv_mem':=fun {a} ha => by
        change a.1.symm x = x
        rw [IsometryEquiv.symm_apply_eq]; exact (show a.1 x = x from ha).symm }
  choose A hA using fun h:S => K.lin h.1.1.isometry h.2
  have huniq:∀ {A B:Pl ≃ₗᵢ[ℝ] Pl},(∀ v,‖v‖≤ K.R → K.e x (A v) = K.e x (B v)) → sg A = sg B :=
    fun {A B} h => by
      have:A = B:=LinearIsometryEquiv.ext fun v => by
        rcases eq_or_ne v 0 with rfl | hv
        · simp
        · have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
          have hu:‖(K.R * ‖v‖⁻¹)•v‖≤ K.R:=by
            rw [norm_smul,Real.norm_of_nonneg (mul_nonneg K.hR.le (by positivity)),mul_assoc,
              inv_mul_cancel₀ hn.ne',mul_one]
          have:=K.inj x (by rwa [A.norm_map]) (by rwa [B.norm_map]) (h _ hu)
          rw [map_smul,map_smul] at this
          exact smul_right_injective _ (mul_pos K.hR (by positivity)).ne' this
      rw [this]
  let φ:S →* ℝ :=
    { toFun:=fun h => sg (A h)
      map_one':=by
        have:sg (A 1) = sg (LinearIsometryEquiv.refl ℝ Pl) :=
          huniq fun v hv => (hA 1 v hv).symm.trans rfl
        rw [this,sg]; exact LinearMap.det_id
      map_mul':=fun a b => by
        rw [← QR]
        refine huniq fun v hv => ?_
        rw [← hA (a * b) v hv]
        change a.1.1 (b.1.1 (K.e x v)) = K.e x (A a (A b v))
        rw [hA b v hv,hA a _ (by rwa [(A b).norm_map])] }
  have hφ:∀ h:S,φ h = 1 ↔ h.1 = 1 ∨ x∈K.Iso h.1.1:=fun h => by
    by_cases h1:h.1 = 1
    · have : h = 1 := Subtype.ext h1
      exact ⟨fun _ => Or.inl h1,fun _ => by rw [this,map_one]⟩
    · have hne : ∃ y,h.1.1 y ≠ y := by
        by_contra hc
        push Not at hc
        exact h1 (Subtype.ext (IsometryEquiv.ext hc))
      rw [K.iso_iff h.1.1.isometry hne h.2 (hA h)]
      exact ⟨Or.inr,fun h => h.resolve_left h1⟩
  have hker:Nat.card φ.toHomUnits.ker = k5 K H x:=Nat.card_congr
    { toFun:=fun h => ⟨h.1.1,(hφ h.1).1 (congrArg Units.val h.2)⟩
      invFun:=fun h => ⟨⟨h.1,h.2.elim (fun e => by rw [e]; rfl) fun e => e.1⟩,
        Units.ext ((hφ _).2 h.2)⟩
      left_inv:=fun _ => rfl
      right_inv:=fun _ => rfl }
  have hS:Nat.card S = jA H x:=rfl
  have hr:Nat.card φ.toHomUnits.range≤ 2:=by
    have hsub:(φ.toHomUnits.range:Set ℝˣ)⊆{1,-1}:=by
      rintro _ ⟨h,rfl⟩
      rcases QH (A h) with e | e
      · exact Or.inl (Units.ext e)
      · exact Or.inr (Units.ext e)
    calc Nat.card φ.toHomUnits.range = (φ.toHomUnits.range:Set ℝˣ).ncard:=rfl
      _≤({1,-1}:Set ℝˣ).ncard:=ncard_le_ncard hsub (toFinite _)
      _≤ 2:=(ncard_insert_le _ _).trans (by rw [ncard_singleton])
  have hc:=φ.toHomUnits.ker.card_mul_index
  rw [Subgroup.index_ker,hker,hS] at hc
  have hpos:0 < jA H x:=by rw [← hS]; exact Nat.card_pos
  have h0:Nat.card φ.toHomUnits.range ≠ 0:=fun e => by rw [e,mul_zero] at hc; omega
  obtain e | e:Nat.card φ.toHomUnits.range = 1 ∨ Nat.card φ.toHomUnits.range = 2:=by omega
  · left; rw [← hc,e,mul_one]
  · right; rw [← hc,e,mul_comm]
end M507.Pkg
end
end
-- END MODULE orbit.lean

-- MODULE count.lean : Geo Arcs Rot Arith Orbit
section
noncomputable section
open Set
namespace M507.Pkg
universe u
variable {M:Type u} [MetricSpace M] (K:Pkg M)
lemma Wy (H:Subgroup (M ≃ᵢ M)) [Fintype H] [DecidableEq H] (hfin:∀ h:H,h ≠ 1 → (K.Iso h.1).Finite) :
    ∃ X:Finset M,(∀ x,x∈X ↔ ∃ h:H,h ≠ 1∧x∈K.Iso h.1) ∧
      ∑ h∈Finset.univ.erase (1:H),(K.Iso h.1).ncard = ∑ x∈X,(k5 K H x - 1):=by
  classical
  have hX:{x | ∃ h:H,h ≠ 1∧x∈K.Iso h.1}.Finite:=by
    have:{x | ∃ h:H,h ≠ 1∧x∈K.Iso h.1} = ⋃ h:{h:H // h ≠ 1},K.Iso h.1.1:=by
      ext x; simp
    rw [this]; exact finite_iUnion fun h => hfin h.1 h.2
  refine ⟨hX.toFinset,fun x => by simp,?_⟩
  have h1:∀ h∈Finset.univ.erase (1:H),(K.Iso h.1).ncard =
      ∑ x∈hX.toFinset,if x∈K.Iso h.1 then 1 else 0:=fun h hh => by
    have hh1:h ≠ 1:=(Finset.mem_erase.1 hh).1
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one,← ncard_coe_finset]
    congr 1; ext x
    simp only [Finset.coe_filter,Finite.mem_toFinset]
    exact ⟨fun hx => ⟨⟨h,hh1,hx⟩,hx⟩,fun hx => hx.2⟩
  rw [Finset.sum_congr rfl h1,Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one,k5,Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  have e:(Finset.univ.filter fun h:H => h = 1 ∨ x∈K.Iso h.1) =
      insert 1 ((Finset.univ.erase (1:H)).filter fun h => x∈K.Iso h.1):=by
    ext h; by_cases h1:h = 1 <;> simp [h1]
  rw [e,Finset.card_insert_of_notMem (by simp),Nat.add_sub_cancel]
lemma ZS (H:Subgroup (M ≃ᵢ M)) (g:H) (x:M):k5 K H (g.1 x) = k5 K H x:=by
  have key:∀ (g:H) (x:M) (h:H),(h = 1 ∨ x∈K.Iso h.1) →
      (g * h * g⁻¹ = 1 ∨ g.1 x∈K.Iso (g * h * g⁻¹).1):=fun g x h hh =>
    hh.imp (fun e => by rw [e]; group) fun e => K.QL e
  refine Nat.card_congr
    { toFun:=fun h => ⟨g⁻¹ * h.1 * g,by
        have:=key g⁻¹ (g.1 x) h.1 h.2
        rwa [inv_inv,show (g⁻¹).1 (g.1 x) = x from g.1.symm_apply_apply x] at this⟩
      invFun:=fun h => ⟨g * h.1 * g⁻¹,key g x h.1 h.2⟩
      left_inv:=fun h => Subtype.ext (by group)
      right_inv:=fun h => Subtype.ext (by group) }
theorem vR [PreconnectedSpace M] (H:Subgroup (M ≃ᵢ M)) [Fintype H] [DecidableEq H]
    (hfin:∀ h:H,h ≠ 1 → (K.Iso h.1).Finite) :
    ∃ (I:Type u) (s:Finset I) (n:I → ℕ) (w:I → ℚ),(∀ i∈s,2≤ n i) ∧
      (∀ i∈s,w i = 1 ∨ w i = 1/2) ∧
      ((∑ h∈Finset.univ.erase (1:H),(K.Iso h.1).ncard:ℕ):ℚ) =
        Fintype.card H * ∑ i∈s,w i * (1 - 1/(n i:ℚ)):=by
  classical
  obtain ⟨X,hX,hsum⟩:=K.Wy H hfin
  let _:MulAction H M :=
    { smul:=fun h x => h.1 x,one_smul:=fun _ => rfl,mul_smul:=fun _ _ _ => rfl }
  let I:=MulAction.orbitRel.Quotient H M
  let π:M → I:=Quotient.mk _
  have hrel:∀ x y:M,π x = π y ↔ ∃ g:H,g.1 y = x:=fun x y => by
    refine Quotient.eq.trans ?_
    exact Iff.rfl
  have hR:∀ x y:M,π x = π y → k5 K H x = k5 K H y:=fun x y h => by
    obtain ⟨g,rfl⟩:=(hrel x y).1 h; exact K.ZS H g y
  have hXinv:∀ x y:M,π x = π y → y∈X → x∈X:=fun x y h hy => by
    obtain ⟨g,rfl⟩:=(hrel x y).1 h
    obtain ⟨h,h1,h2⟩:=(hX y).1 hy
    exact (hX _).2 ⟨g * h * g⁻¹,fun e => h1 (by
      have:h = g⁻¹ * (g * h * g⁻¹) * g:=by group
      rw [this,e]; group),K.QL h2⟩
  have hn2:∀ x∈X,2≤ k5 K H x:=fun x hx => by
    obtain ⟨h,h1,h2⟩:=(hX x).1 hx
    have:({1,h}:Finset H).card≤(Finset.univ.filter fun h:H => h = 1 ∨ x∈K.Iso h.1).card :=
      Finset.card_le_card fun a ha => by
        rcases Finset.mem_insert.1 ha with rfl | ha
        · simp
        · rw [Finset.mem_singleton.1 ha]; simp [h2]
    rw [Finset.card_pair (Ne.symm h1)] at this
    rwa [k5,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have horb:∀ x:M,(X.filter fun y => π y = π x).card * jA H x = Fintype.card H ∨ x ∉ X:=fun x => by
    by_cases hx:x∈X
    · left
      have h1:((X.filter fun y => π y = π x:Finset M):Set M) = MulAction.orbit H x:=by
        ext y
        simp only [Finset.coe_filter]
        constructor
        · rintro ⟨-,h⟩; exact (hrel y x).1 h
        · intro h; exact ⟨hXinv y x ((hrel y x).2 h) hx,(hrel y x).2 h⟩
      have:Finite (MulAction.orbit H x):=(Set.finite_range fun h:H => h•x).to_subtype
      let _:=Fintype.ofFinite (MulAction.orbit H x)
      let _:=Fintype.ofFinite (MulAction.stabilizer H x)
      have h2:=MulAction.card_orbit_mul_card_stabilizer_eq_card_group H x
      rw [← ncard_coe_finset,h1,← h2,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
      rfl
    · exact Or.inr hx
  refine ⟨I,X.image π,fun q => k5 K H q.out,fun q => k5 K H q.out / jA H q.out,
    fun q hq => ?_,fun q hq => ?_,?_⟩
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 hq
    exact hn2 _ (hXinv _ x (Quotient.out_eq _) hx)
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 hq
    have h2:=hn2 _ (hXinv _ x (Quotient.out_eq (π x)) hx)
    have h3:(k5 K H (π x).out:ℚ) ≠ 0:=by exact_mod_cast (by omega:k5 K H (π x).out ≠ 0)
    change (k5 K H (π x).out / jA H (π x).out:ℚ) = 1 ∨
      (k5 K H (π x).out / jA H (π x).out:ℚ) = 1/2
    rcases K.vk H (π x).out with e | e
    · left; rw [e]; exact div_self h3
    · right; rw [e]; push_cast; field_simp
  · rw [hsum,← Finset.sum_fiberwise_of_maps_to (g := π) (t := X.image π)
      fun x hx => Finset.mem_image_of_mem _ hx]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.1 hq
    have ho:π (π x).out = π x:=Quotient.out_eq _
    have hoX:=hXinv _ x ho hx
    have h2:=hn2 _ hoX
    have h4:=(horb (π x).out).resolve_right (not_not.2 hoX)
    rw [ho] at h4
    have h5:∀ y∈X.filter (fun y => π y = π x),(((k5 K H y - 1:ℕ)):ℚ) =
        k5 K H (π x).out - 1:=fun y hy => by
      rw [hR y (π x).out (((Finset.mem_filter.1 hy).2).trans ho.symm),Nat.cast_sub (by omega),Nat.cast_one]
    rw [Finset.sum_congr rfl h5,Finset.sum_const,nsmul_eq_mul,← h4]
    have h6:(k5 K H (π x).out:ℚ) ≠ 0:=by exact_mod_cast (by omega:k5 K H (π x).out ≠ 0)
    have h7:(jA H (π x).out:ℚ) ≠ 0:=by
      have : jA H (π x).out ≠ 0 := by rcases K.vk H (π x).out with e | e <;> omega
      exact_mod_cast this
    push_cast
    field_simp
end M507.Pkg
end
end
-- END MODULE count.lean

-- MODULE cover.lean : OaiLib Nerve HopfTrace Equi Eul Surface Geo
section
noncomputable section
namespace M507
open OAI.AlgebraicTopology OAI.AlgebraicTopology.q3
  OAI.AlgebraicTopology.q6 OAI.AlgebraicTopology.q6.qR
  OAI.AlgebraicTopology.qb Function
universe v
variable {M:Type v} [MetricSpace M]
def qL (V:Finset M) (r:ℝ):Type v :=
  {s:Finset M // s⊆V∧s.Nonempty∧∃ x,∀ v∈s,dist v x < r}
namespace qL
variable {V:Finset M} {r:ℝ}
instance:PartialOrder (qL V r) :=
  inferInstanceAs (PartialOrder {s:Finset M // s⊆V∧s.Nonempty∧∃ x,∀ v∈s,dist v x < r})
instance:Finite (qL V r) :=
  (V.powerset.finite_toSet.subset fun _ hs => Finset.mem_coe.2 (Finset.mem_powerset.2 hs.1) :
    {s:Finset M | s⊆V∧s.Nonempty∧∃ x,∀ v∈s,dist v x < r}.Finite).to_subtype
def U (s:qL V r):Set M:=Pkg.Cap ((fun v => (v,r)) '' (s.1:Set M))
lemma wK {s:qL V r} {x:M}:x∈s.U ↔ ∀ v∈s.1,dist v x < r :=
  ⟨fun h v hv => h (v,r) ⟨v,hv,rfl⟩,by rintro h _ ⟨v,hv,rfl⟩; exact h v hv⟩
lemma QM:Antitone (U:qL V r → Set M):=fun _ _ h _ hx =>
  wK.2 fun v hv => wK.1 hx v (h hv)
lemma QN (s:qL V r):IsOpen s.U:=by
  have:s.U = ⋂ v∈s.1,{x | dist v x < r}:=by ext x; simp [wK]
  rw [this]
  exact isOpen_biInter_finset fun v _ => isOpen_lt (continuous_const.dist continuous_id) continuous_const
lemma Q5 (K:Pkg M) (hr:r≤ K.R / 2) {s:qL V r} :
    ∀ a∈(fun v => (v,r)) '' (s.1:Set M),a.2≤ K.R / 2:=by
  rintro _ ⟨v,_,rfl⟩; exact hr
lemma Wz (K:Pkg M) (hr:r≤ K.R / 2) (s:qL V r):ContractibleSpace s.U :=
  Pkg.yA (K:=K) (Q5 K hr) ((Finset.coe_nonempty.2 s.2.2.1).image _)
    (let ⟨x,hx⟩:=s.2.2.2; ⟨x,wK.2 hx⟩)
lemma Zp (s t:qL V r) (x:M) (hs:x∈s.U) (ht:x∈t.U) :
    ∃ q:qL V r,s≤ q∧t≤ q∧x∈q.U:=by
  classical
  have h:∀ v∈s.1 ∪ t.1,dist v x < r:=fun v hv =>
    (Finset.mem_union.1 hv).elim (wK.1 hs v) (wK.1 ht v)
  exact ⟨⟨s.1 ∪ t.1,Finset.union_subset s.2.1 t.2.1,s.2.2.1.mono Finset.subset_union_left,x,h⟩,
    Finset.subset_union_left,Finset.subset_union_right,wK.2 h⟩
lemma Zq (hV:∀ x,∃ v∈V,dist v x < r) (x:M):∃ s:qL V r,x∈s.U:=by
  obtain ⟨v,hv,h⟩:=hV x
  have h':∀ w∈({v}:Finset M),dist w x < r:=fun w hw => by rwa [Finset.mem_singleton.1 hw]
  exact ⟨⟨{v},Finset.singleton_subset_iff.2 hv,Finset.singleton_nonempty v,x,h'⟩,wK.2 h'⟩
theorem Q4 [CompactSpace M] [PathConnectedSpace M] (K:Pkg M) (hr:r≤ K.R / 2)
    (hV:∀ x,∃ v∈V,dist v x < r) (hM:z2 M 2) (x:M) (k:ℕ)
    (Φ:Abelianization (FundamentalGroup M x) ≃*
      (Multiplicative (Fin k → ℤ) × Multiplicative (ZMod 2))) :
    (∀ n,n ≠ 2 → ((OC (qL V r)).chain ℚ).qK n) ∧
      eul (qL V r) (Nat.card (qL V r) + 3) = k :=
  vC hM x k Φ U QM QN (Wz K hr) Zp (Zq hV)
section Action
variable [DecidableEq M]
def act (f:M ≃ᵢ M) (hf:∀ v∈V,f v∈V) (s:qL V r):qL V r :=
  ⟨s.1.image f,Finset.image_subset_iff.2 fun v hv => hf v (s.2.1 hv),s.2.2.1.image _,
    let ⟨x,hx⟩:=s.2.2.2
    ⟨f x,fun w hw => by
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.1 hw
      rw [f.dist_eq]; exact hx v hv⟩⟩
def Fixed (V:Finset M) (r:ℝ) (f:M ≃ᵢ M):Set (qL V r):={s | s.1.image f = s.1}
theorem QK (H:Subgroup (M ≃ᵢ M)) [Fintype H] (hH:∀ h∈H,∀ v∈V,h v∈V)
    (hv:∀ n,n ≠ 2 → ((OC (qL V r)).chain ℚ).qK n) :
    ∃ b:ℕ,∑ h:H,eul (Fixed V r h.1) (Nat.card (qL V r) + 3) = Fintype.card H * b:=by
  let _:MulAction H (qL V r) :=
    { smul:=fun h s => act h.1 (hH h.1 h.2) s
      one_smul:=fun s => Subtype.ext (Finset.image_id (s:=s.1))
      mul_smul:=fun g h s => Subtype.ext
        (Finset.image_image (s:=s.1) (f:=h.1) (g:=g.1)).symm }
  have hm:∀ h:H,StrictMono (fun x:qL V r => h•x):=fun h s t hst => by
    have h1:s.1 ⊂ t.1:=hst
    exact (Finset.image_ssubset_image h.1.injective).2 h1
  obtain ⟨b,hb⟩:=Q6 hm (N:=Nat.card (qL V r) + 3) (by omega) (by omega) hv
  refine ⟨b,?_⟩
  have e:∀ (h:H) n,Nat.card ((OC (Fixed V r h.1)).C n) =
      Nat.card {a:(OC (qL V r)).C n // (fun x:qL V r => h•x) ∘ a.1 = a.1}:=fun h n =>
    Nat.card_congr (α:={b:Fin n → Fixed V r h.1 // StrictMono b})
      (β:={a:{a:Fin n → qL V r // StrictMono a} // (fun x:qL V r => h•x) ∘ a.1 = a.1})
      { toFun:=fun b => ⟨⟨fun i => (b.1 i).1,fun _ _ h => b.2 h⟩,
          funext fun i => Subtype.ext (b.1 i).2⟩
        invFun:=fun a => ⟨fun i => ⟨a.1.1 i,congrArg Subtype.val (congrFun a.2 i)⟩,
          fun _ _ h => a.1.2 h⟩
        left_inv:=fun _ => rfl
        right_inv:=fun _ => rfl }
  have:(∑ h:H,eul (Fixed V r h.1) (Nat.card (qL V r) + 3):ℚ) = Fintype.card H * b:=by
    rw [← hb]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [eul]; push_cast
    exact Finset.sum_congr rfl fun n _ => by rw [e]
  exact_mod_cast this
lemma ZR:eul (Fixed V r 1) (Nat.card (qL V r) + 3) = eul (qL V r) (Nat.card (qL V r) + 3):=by
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 2
  exact Nat.card_congr (α:={b:Fin n → Fixed V r 1 // StrictMono b})
    (β:={a:Fin n → qL V r // StrictMono a})
    { toFun:=fun b => ⟨fun i => (b.1 i).1,fun _ _ h => b.2 h⟩
      invFun:=fun a => ⟨fun i => ⟨a.1 i,Finset.image_id⟩,fun _ _ h => a.2 h⟩
      left_inv:=fun _ => rfl
      right_inv:=fun _ => rfl }
end Action
end qL
end M507
end
end
-- END MODULE cover.lean

-- MODULE fixed.lean : OaiLib Nerve HopfTrace Eul Weight Geo Cover Arcs
section
noncomputable section
open Set Filter Topology
universe v
namespace M507.qL
variable {M:Type v} [MetricSpace M] [DecidableEq M] {V:Finset M} {r:ℝ} {f:M ≃ᵢ M}
lemma image_eq (f:M ≃ᵢ M) {s:Finset M} (h:s.image f⊆s):s.image f = s :=
  Finset.eq_of_subset_of_card_le h (Finset.card_image_of_injective s f.injective).ge
open Classical in
def QG (hV:∀ x,∃ v∈V,dist v x < r) (hf:∀ v∈V,f v∈V) (x:M) (hx:f x = x) :
    Fixed V r f :=
  ⟨⟨V.filter fun v => dist v x < r,Finset.filter_subset _ _,
    let ⟨v,hv,h⟩:=hV x; ⟨v,Finset.mem_filter.2 ⟨hv,h⟩⟩,
    x,fun v hv => (Finset.mem_filter.1 hv).2⟩,
  image_eq f (Finset.image_subset_iff.2 fun v hv => by
    obtain ⟨h1,h2⟩:=Finset.mem_filter.1 hv
    refine Finset.mem_filter.2 ⟨hf v h1,?_⟩
    have:=f.dist_eq v x
    rw [hx] at this; rwa [this])⟩
lemma QP (hV:∀ x,∃ v∈V,dist v x < r) (hf:∀ v∈V,f v∈V) {x:M} (hx:f x = x)
    (s:Fixed V r f):s≤ QG hV hf x hx ↔ x∈s.1.U:=by
  rw [wK]
  exact ⟨fun h v hv => (Finset.mem_filter.1 (h hv)).2,
    fun h v hv => Finset.mem_filter.2 ⟨s.1.2.1 hv,h v hv⟩⟩
lemma xq (K:Pkg M) {τ:M × Pl} (hu:‖τ.2‖ = 1) {v:M} (h:dist v τ.1 < r) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),dist v (K.e τ.1 (t•τ.2)) < r:=by
  filter_upwards [Ioo_mem_nhdsGT (lt_min K.hR (sub_pos.2 h))] with t ht
  have h1:t < K.R:=ht.2.trans_le (min_le_left _ _)
  have h2:t < r - dist v τ.1:=ht.2.trans_le (min_le_right _ _)
  have:=Pkg.wt (K:=K) (x:=τ.1) hu (t:=t) (by rw [abs_of_pos ht.1]; exact h1.le)
  rw [abs_of_pos ht.1] at this
  linarith [dist_triangle v τ.1 (K.e τ.1 (t•τ.2))]
open Classical in
def ZU (K:Pkg M) (hV:∀ x,∃ v∈V,dist v x < r) (hf:∀ v∈V,f v∈V) (τ:M × Pl)
    (hτ:τ∈K.Dir f):Fixed V r f :=
  ⟨⟨V.filter fun v => ∀ᶠ t in 𝓝[>] (0:ℝ),dist v (K.e τ.1 (t•τ.2)) < r,Finset.filter_subset _ _,
    let ⟨v,hv,h⟩:=hV τ.1; ⟨v,Finset.mem_filter.2 ⟨hv,xq K hτ.2.1 h⟩⟩,
    let ⟨_,ht⟩:=((eventually_all_finset _).2 fun _ hv => (Finset.mem_filter.1 hv).2).exists
    ⟨_,ht⟩⟩,
  image_eq f (Finset.image_subset_iff.2 fun v hv => by
    obtain ⟨h1,h2⟩:=Finset.mem_filter.1 hv
    refine Finset.mem_filter.2 ⟨hf v h1,?_⟩
    filter_upwards [h2,Ioo_mem_nhdsGT K.hR] with t ht ht1
    have h3:=Pkg.ye f.isometry hτ (t:=t) (by rw [abs_of_pos ht1.1]; exact ht1.2.le)
    rw [← h3,f.dist_eq]; exact ht)⟩
lemma ZV (K:Pkg M) (hV:∀ x,∃ v∈V,dist v x < r) (hf:∀ v∈V,f v∈V) {τ:M × Pl}
    (hτ:τ∈K.Dir f) (s:Fixed V r f) :
    s≤ ZU K hV hf τ hτ ↔ ∀ᶠ t in 𝓝[>] (0:ℝ),K.e τ.1 (t•τ.2)∈s.1.U:=by
  classical
  simp only [wK]
  rw [eventually_all_finset]
  exact ⟨fun h v hv => (Finset.mem_filter.1 (h hv)).2,
    fun h v hv => Finset.mem_filter.2 ⟨s.1.2.1 hv,h v hv⟩⟩
theorem Qk [CompactSpace M] [PreconnectedSpace M] (K:Pkg M) (hr:r≤ K.R / 4)
    (hV:∀ x,∃ v∈V,dist v x < r) (hf:∀ v∈V,f v∈V) (hne:∃ y,f y ≠ y) {N:ℕ}
    (hN:Nat.card (qL V r)≤ N) :
    (K.Iso f).Finite∧eul (Fixed V r f) N = 1 - (K.Iso f).ncard:=by
  classical
  have hR:=K.hR
  have hcount:∀ s:Fixed V r f,(∃ x,K.Iso f ∩ s.1.U = {x}∧K.yd f s.1.U = ∅) ∨
      (K.Iso f ∩ s.1.U = ∅∧(K.yd f s.1.U).ncard = 2):=fun s => by
    obtain ⟨y,hy⟩:=s.1.2.2.2
    obtain ⟨x0,h1,h2⟩:=K.QQ s.1.2.2.1 (by linarith) hy
    have hd:∀ q∈s.1.U,∀ y∈s.1.U,dist q y < K.R / 2:=fun q hq y hy => by
      obtain ⟨v,hv⟩:=s.1.2.2.1
      linarith [wK.1 hq v hv,wK.1 hy v hv,dist_triangle_left q y v]
    exact Pkg.xJ f.isometry hne (QN s.1) hd
      (fun q hq y hy z hz => Pkg.Z9 (Q5 K (by linarith)) hq hy (by linarith [hd q hq y hy]) hz)
      (wK.2 h1) (h2 f f.isometry s.2)
  have hIf:(K.Iso f).Finite:=by
    refine (finite_iUnion fun s:Fixed V r f => (?_:(K.Iso f ∩ s.1.U).Finite)).subset fun x hx =>
      mem_iUnion.2 ⟨QG hV hf x hx.1,hx,(QP hV hf hx.1 _).1 le_rfl⟩
    rcases hcount s with ⟨x,h,-⟩ | ⟨h,-⟩ <;> rw [h]
    exacts [finite_singleton x,finite_empty]
  have hEf:∀ s:Fixed V r f,(K.yd f s.1.U).Finite:=fun s => by
    rcases hcount s with ⟨x,-,h⟩ | ⟨-,h⟩
    · rw [h]; exact finite_empty
    · exact finite_of_ncard_ne_zero (by omega)
  refine ⟨hIf,?_⟩
  let T:Set (M × Pl):=⋃ s:Fixed V r f,K.yd f s.1.U
  have hT:T.Finite:=finite_iUnion hEf
  have hTD:∀ τ:T,τ.1∈K.Dir f:=fun τ => by
    obtain ⟨s,hs⟩:=mem_iUnion.1 τ.2; exact hs.1
  let _:=hIf.fintype
  let _:=hT.fintype
  have hw:=xO (P:=Fixed V r f) (ι:=(K.Iso f) ⊕ (T ⊕ T))
    (Sum.elim (fun _ => 2) (Sum.elim (fun _ => 1) fun _ => -1))
    (Sum.elim (fun x => QG hV hf x.1 x.2.1) (Sum.elim (fun τ => ZU K hV hf τ.1 (hTD τ))
      fun τ => QG hV hf τ.1.1 (hTD τ).1)) 2 (fun s => by
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,QP,ZV]
    have e1:(∑ x:K.Iso f,if x.1∈s.1.U then (2:ℤ) else 0) = 2 * (K.Iso f ∩ s.1.U).ncard:=by
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
      congr 2
      rw [← Set.ncard_coe_finset,← Set.ncard_image_of_injective _ Subtype.val_injective]
      congr 1; ext x; simp [and_comm]
    have e2:(∑ τ:T,if ∀ᶠ t in 𝓝[>] (0:ℝ),K.e τ.1.1 (t•τ.1.2)∈s.1.U then (1:ℤ) else 0) +
        (∑ τ:T,if τ.1.1∈s.1.U then (-1:ℤ) else 0) = (K.yd f s.1.U).ncard:=by
      rw [← Finset.sum_add_distrib]
      have e3:∀ τ:T,((if ∀ᶠ t in 𝓝[>] (0:ℝ),K.e τ.1.1 (t•τ.1.2)∈s.1.U then (1:ℤ) else 0) +
          if τ.1.1∈s.1.U then (-1:ℤ) else 0) = if τ.1∈K.yd f s.1.U then 1 else 0:=fun τ => by
        by_cases h1:τ.1.1∈s.1.U
        · have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ),K.e τ.1.1 (t • τ.1.2) ∈ s.1.U := by
            simp only [wK]
            exact (eventually_all_finset _).2 fun v hv => xq K (hTD τ).2.1 (wK.1 h1 v hv)
          rw [if_pos h2,if_pos h1,if_neg fun h => h.2.1 h1]; norm_num
        · rw [if_neg h1,add_zero]
          exact if_congr ⟨fun h => ⟨hTD τ,h1,h⟩,fun h => h.2.2⟩ rfl rfl
      rw [Finset.sum_congr rfl fun τ _ => e3 τ,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
        mul_one]
      congr 1
      rw [← Set.ncard_coe_finset,← Set.ncard_image_of_injective _ Subtype.val_injective]
      congr 1; ext τ
      simp only [Finset.coe_filter,Finset.mem_univ,true_and,mem_image,mem_setOf_eq,Subtype.exists,
        exists_and_left,exists_prop,exists_eq_right_right]
      exact ⟨fun h => h.1,fun h => ⟨h,mem_iUnion.2 ⟨s,h⟩⟩⟩
    rw [e1,e2]
    rcases hcount s with ⟨x,h1,h2⟩ | ⟨h1,h2⟩
    · rw [h1,h2,ncard_singleton,ncard_empty]; norm_num
    · rw [h1,h2,ncard_empty]; norm_num)
    ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans hN)
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at hw
  rw [← Nat.card_eq_fintype_card (α:=K.Iso f)] at hw
  change 2 * (1 - _) = ((K.Iso f).ncard:ℤ) * 2 + _ at hw
  linarith
end M507.qL
end
end
-- END MODULE fixed.lean

-- MODULE bound.lean : OaiLib Nerve HopfTrace Eul Geo Arcs Rot Arith Orbit Count Cover Fixed
section
noncomputable section
open Set
namespace M507
open OAI.AlgebraicTopology.q6.qR
universe v
theorem vQ {M:Type v} [MetricSpace M] [CompactSpace M] [PathConnectedSpace M] (K:Pkg M)
    (hM:z2 M 2) (x:M) (g:ℕ) (hg:2 < g)
    (Φ:Abelianization (FundamentalGroup M x) ≃*
      (Multiplicative (Fin (g - 1) → ℤ) × Multiplicative (ZMod 2)))
    (H:Subgroup (M ≃ᵢ M)) [Finite H]:Nat.card H≤ 84 * (g - 2):=by
  classical
  let _:=Fintype.ofFinite H
  have hR:=K.hR
  have hr:0 < K.R / 4:=by linarith
  obtain ⟨t,-,ht,htc⟩:=finite_cover_balls_of_compact (isCompact_univ (X:=M)) hr
  let V:Finset M:=(ht.toFinset ×ˢ (Finset.univ:Finset H)).image fun p => p.2.1 p.1
  have hV:∀ y,∃ v∈V,dist v y < K.R / 4:=fun y => by
    obtain ⟨v,hv,hy⟩:=mem_iUnion₂.1 (htc (mem_univ y))
    refine ⟨v,Finset.mem_image.2 ⟨(v,1),?_,rfl⟩,by rw [dist_comm]; exact hy⟩
    exact Finset.mem_product.2 ⟨ht.mem_toFinset.2 hv,Finset.mem_univ _⟩
  have hH:∀ h∈H,∀ v∈V,h v∈V:=fun h hh v hv => by
    obtain ⟨⟨w,k⟩,hw,rfl⟩:=Finset.mem_image.1 hv
    exact Finset.mem_image.2 ⟨(w,⟨h,hh⟩ * k),
      Finset.mem_product.2 ⟨(Finset.mem_product.1 hw).1,Finset.mem_univ _⟩,rfl⟩
  obtain ⟨hvan,heul⟩:=qL.Q4 K (by linarith) hV hM x (g - 1) Φ
  obtain ⟨b,hb⟩:=qL.QK H hH hvan
  have hfix:∀ h:H,h ≠ 1 → (K.Iso h.1).Finite ∧
      eul (qL.Fixed V (K.R / 4) h.1) (Nat.card (qL V (K.R / 4)) + 3) = 1 - (K.Iso h.1).ncard :=
    fun h h1 => qL.Qk (f:=h.1) K le_rfl hV (hH h.1 h.2) (by
      by_contra hc
      push Not at hc
      exact h1 (Subtype.ext (IsometryEquiv.ext hc))) (by omega)
  obtain ⟨I,s,n,w,hn,hw,hsum⟩:=K.vR H fun h h1 => (hfix h h1).1
  have h1:(∑ h:H,eul (qL.Fixed V (K.R / 4) h.1) (Nat.card (qL V (K.R / 4)) + 3)) =
      (g - 1:ℕ) + ((Fintype.card H - 1:ℤ) - (∑ h∈Finset.univ.erase (1:H),(K.Iso h.1).ncard:ℕ)):=by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1:H))]
    congr 1
    · exact qL.ZR.trans heul
    · rw [Finset.sum_congr rfl fun h hh => (hfix h (Finset.mem_erase.1 hh).1).2,Finset.sum_sub_distrib]
      push_cast
      congr 1
      rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,nsmul_eq_mul,
        mul_one,Nat.cast_sub Fintype.card_pos,Nat.cast_one]
  rw [hb] at h1
  have h2:(Fintype.card H * b:ℚ) = (g - 1:ℕ) + ((Fintype.card H - 1:ℚ) -
      (∑ h∈Finset.univ.erase (1:H),(K.Iso h.1).ncard:ℕ)):=by exact_mod_cast h1
  rw [hsum] at h2
  have e1:((g - 1:ℕ):ℚ) = (g - 2:ℕ) + 1:=by
    have:g - 1 = g - 2 + 1:=by omega
    rw [this]; push_cast; ring
  rw [Nat.card_eq_fintype_card]
  refine xo s n w b (Fintype.card H) (g - 2) hn hw (by omega) ?_
  rw [e1] at h2
  linear_combination -h2
end M507
end
end
-- END MODULE bound.lean

-- MODULE small.lean : Geo Arcs Rot
section
noncomputable section
open Set
namespace M507.Pkg
variable {M:Type*} [MetricSpace M] [CompactSpace M] [PreconnectedSpace M] (K:Pkg M)
lemma Qv {f:M ≃ᵢ M} {p:M} (hp:p∈K.Iso f) (hfin:Finite (Subgroup.zpowers f))
    (hs:∀ h∈Subgroup.zpowers f,∀ y,dist (h y) y < K.R / 4):False:=by
  classical
  have hR:=K.hR
  have hu:‖(EuclideanSpace.single 0 1:Pl)‖ = 1:=by simp
  generalize (EuclideanSpace.single 0 1:Pl) = u at hu
  have hx:dist p (K.e p ((K.R / 2)•u)) = K.R / 2:=by
    rw [wt hu (by rw [abs_of_pos (by linarith)]; linarith),abs_of_pos (by linarith)]
  generalize K.e p ((K.R / 2)•u) = x at hx
  let _:=Fintype.ofFinite (Subgroup.zpowers f)
  let s:Finset M:=Finset.univ.image fun h:Subgroup.zpowers f => h.1 x
  have hxs:x∈s:=Finset.mem_image.2 ⟨1,Finset.mem_univ _,rfl⟩
  obtain ⟨c,hc,hcf⟩:=K.QQ (s:=s) ⟨x,hxs⟩ (r:=K.R / 4) (by linarith) (y:=x) (fun v hv => by
    obtain ⟨h,-,rfl⟩:=Finset.mem_image.1 hv
    exact hs h.1 h.2 x)
  have h1:f c = c:=hcf f f.isometry (Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.2 fun v hv => by
      obtain ⟨h,-,rfl⟩:=Finset.mem_image.1 hv
      exact Finset.mem_image.2 ⟨⟨f,Subgroup.mem_zpowers f⟩ * h,Finset.mem_univ _,rfl⟩)
    (Finset.card_image_of_injective s f.injective).ge)
  have h2:dist x c < K.R / 4:=hc x hxs
  obtain ⟨w,hw,hwc⟩:=K.surj p c (by linarith [dist_triangle p x c])
  have h3:w = 0:=hp.2 w hw (by rw [hwc]; exact h1)
  rw [h3,K.zero] at hwc
  rw [← hwc,dist_comm,hx] at h2
  linarith
theorem Ql {f:M ≃ᵢ M} (hf:f ≠ 1) {p:M} (hp:f p = p)
    (hfin:Finite (Subgroup.zpowers f))
    (hs:∀ h∈Subgroup.zpowers f,∀ y,dist (h y) y < K.R / 4):False:=by
  have hR:=K.hR
  have hne:∀ {g:M ≃ᵢ M},g ≠ 1 → ∃ y,g y ≠ y:=fun {g} hg => by
    by_contra hc
    push Not at hc
    exact hg (IsometryEquiv.ext hc)
  obtain ⟨A,hA⟩:=K.lin f.isometry hp
  rcases QH A with h1 | h1
  · exact K.Qv ((iso_iff f.isometry (hne hf) hp hA).2 h1) hfin hs
  · have hA2 : ∀ v,‖v‖ ≤ K.R → (f * f) (K.e p v) = K.e p ((A.trans A) v) := fun v hv => by
      change f (f (K.e p v)) = K.e p (A (A v))
      rw [hA v hv,hA _ (by rwa [A.norm_map])]
    have h2:(f * f) p = p:=by change f (f p) = p; rw [hp,hp]
    have hle:Subgroup.zpowers (f * f)≤ Subgroup.zpowers f :=
      Subgroup.zpowers_le.2 (mul_mem (Subgroup.mem_zpowers f) (Subgroup.mem_zpowers f))
    by_cases h3:f * f = 1
    · obtain ⟨u,huR,hu⟩ : ∃ u,‖u‖ ≤ K.R ∧ A u ≠ u := by
        by_contra hc
        push Not at hc
        obtain ⟨y,hy⟩:=hne hf
        exact hy (K.xf f.isometry (p:=p) (fun w hw => by rw [hA w hw,hc w hw]) y)
      have hAA:A (A u) = u:=K.inj p (by rwa [A.norm_map,A.norm_map]) huR (by
        have:=hA2 u huR
        rw [h3] at this; exact this.symm)
      have hw:A (A u - u) = -(A u - u):=by rw [map_sub,hAA,neg_sub]
      have hw0:0 < ‖A u - u‖:=norm_pos_iff.2 (sub_ne_zero.2 hu)
      generalize A u - u = w at hw hw0
      have hw1:‖‖w‖⁻¹•w‖ = 1:=by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hw0.ne']
      have hAw:A (‖w‖⁻¹•w) = -(‖w‖⁻¹•w):=by rw [map_smul,hw,smul_neg]
      generalize ‖w‖⁻¹•w = e at hw1 hAw
      have hRe:|K.R|≤ K.R:=(abs_of_pos hR).le
      have h4:=hs f (Subgroup.mem_zpowers f) (K.e p (K.R•e))
      rw [hA _ (nsmul hw1 hRe),map_smul,hAw,smul_neg,← neg_smul,
        K.line p e _ _ hw1 (by rwa [abs_neg]) hRe,abs_of_neg (by linarith)] at h4
      linarith
    · refine K.Qv (f := f * f) ((iso_iff (f * f).isometry (hne h3) h2 hA2).2 ?_)
        (Finite.of_injective _ (Subgroup.inclusion_injective hle)) fun h hh => hs h (hle hh)
      rw [QR,h1]; norm_num
end M507.Pkg
end
end
-- END MODULE small.lean

-- MODULE near.lean : Mathlib
section
open Set Metric
namespace M507
theorem QO {M:Type*} [MetricSpace M] [CompactSpace M] (hinf:Infinite (M ≃ᵢ M)) {δ:ℝ}
    (hδ:0 < δ):∃ f:M ≃ᵢ M,f ≠ 1∧∀ y,dist (f y) y < δ:=by
  obtain ⟨t,-,ht,htc⟩:=finite_cover_balls_of_compact (isCompact_univ (X:=M)) (by linarith:0 < δ / 4)
  have hnet:∀ y:M,∃ x:t,dist y x.1 < δ / 4:=fun y => by
    obtain ⟨x,hx,hy⟩:=mem_iUnion₂.1 (htc (mem_univ y))
    exact ⟨⟨x,hx⟩,hy⟩
  choose n hn using hnet
  have:=ht.to_subtype
  obtain ⟨f,g,hfg,h⟩:=Finite.exists_ne_map_eq_of_infinite fun (f:M ≃ᵢ M) (x:t) => n (f x.1)
  refine ⟨g⁻¹ * f,fun e => hfg (inv_mul_eq_one.1 e).symm,fun y => ?_⟩
  have h0:dist ((g⁻¹ * f) y) y = dist (f y) (g y):=by
    rw [← g.dist_eq]
    change dist (g (g.symm (f y))) (g y) = _
    rw [g.apply_symm_apply]
  have h1:dist (f y) (f (n y).1) < δ / 4:=by rw [f.dist_eq]; exact hn y
  have h2:dist (g y) (g (n y).1) < δ / 4:=by rw [g.dist_eq]; exact hn y
  have h3:=hn (f (n y).1)
  have h4:=hn (g (n y).1)
  have h5:n (f (n y).1) = n (g (n y).1):=congrFun h (n y)
  rw [← h5] at h4
  rw [h0]
  linarith [dist_triangle4 (f y) (f (n y).1) (n (f (n y).1)).1 (g y),
    dist_triangle_right (n (f (n y).1)).1 (g y) (g (n y).1),dist_comm (n (f (n y).1)).1 (g (n y).1)]
end M507
end
-- END MODULE near.lean

-- MODULE nofix.lean : OaiLib Nerve HopfTrace Equi Eul Surface Geo Cover
section
noncomputable section
open Set
namespace M507.qL
open OAI.AlgebraicTopology OAI.AlgebraicTopology.q3
  OAI.AlgebraicTopology.q3.Subcomplex
  OAI.AlgebraicTopology.q6 OAI.AlgebraicTopology.q6.qR
  OAI.AlgebraicTopology.q6.zy OAI.AlgebraicTopology.qb Function
universe v
variable {M:Type v} [MetricSpace M] {V:Finset M} {r:ℝ}
def QY (V:Finset M) (r:ℝ) (D:Set M):Set (qL V r):={t | (t.U ∩ D).Nonempty}
lemma vW (S T:Set (M × ℝ)):Pkg.Cap (S ∪ T) = Pkg.Cap S ∩ Pkg.Cap T :=
  Set.ext fun _ => ⟨fun h => ⟨fun a ha => h a (Or.inl ha),fun a ha => h a (Or.inr ha)⟩,
    fun h a ha => ha.elim (h.1 a) (h.2 a)⟩
lemma Qz (K:Pkg M) (hr:r≤ K.R / 2) (hV:∀ x,∃ v∈V,dist v x < r)
    {S:Set (M × ℝ)} (hS:∀ a∈S,a.2≤ K.R / 2) (hne:S.Nonempty) (h:(Pkg.Cap S).Nonempty)
    (m:ℕ):(sub ℚ (QY V r (Pkg.Cap S))).complex.qK m:=by
  rw [yf]
  have hD:=Pkg.yA (K:=K) hS hne h
  have hcon:∀ t:QY V r (Pkg.Cap S),
      ContractibleSpace (Subtype.val ⁻¹' t.1.U:Set (Pkg.Cap S)):=fun t => by
    have h1:ContractibleSpace (Pkg.Cap ((fun v => (v,r)) '' (t.1.1:Set M) ∪ S)) :=
      Pkg.yA (K:=K) (by rintro a (ha | ha); exacts [Q5 K hr a ha,hS a ha])
        (hne.mono subset_union_right) (by rw [vW]; exact t.2)
    have h2:∀ y:Pkg.Cap ((fun v => (v,r)) '' (t.1.1:Set M) ∪ S),y.1∈t.1.U∧y.1∈Pkg.Cap S :=
      fun y =>
      (Set.ext_iff.1 (vW _ _) y.1).1 y.2
    let e:(Subtype.val ⁻¹' t.1.U:Set (Pkg.Cap S)) ≃ₜ
        Pkg.Cap ((fun v => (v,r)) '' (t.1.1:Set M) ∪ S) :=
      { toFun:=fun x => ⟨x.1.1,by rw [vW]; exact ⟨x.2,x.1.2⟩⟩
        invFun:=fun y => ⟨⟨y.1,(h2 y).2⟩,(h2 y).1⟩
        left_inv:=fun _ => rfl
        right_inv:=fun _ => rfl
        continuous_toFun:=by fun_prop
        continuous_invFun:=by fun_prop }
    exact e.contractibleSpace
  refine Qe (P:=QY V r (Pkg.Cap S)) (X:=Pkg.Cap S) (fun t => Subtype.val ⁻¹' t.1.U)
    (fun s t h => preimage_mono (QM h)) (fun s => (QN s.1).preimage continuous_subtype_val)
    (fun s m => ?_) ?_ ?_ (fun n => zM) m
  · have := hcon s
    exact (Hom.qJ _ (w7 (k:=ℚ) _ m)).1 zM
  · intro s t x hs ht
    obtain ⟨q,h1,h2,h3⟩:=Zp s.1 t.1 x.1 hs ht
    exact ⟨⟨q,x.1,h3,x.2⟩,h1,h2,h3⟩
  · intro x
    obtain ⟨s,hs⟩:=Zq hV x.1
    exact ⟨⟨s,x.1,hs,x.2⟩,hs⟩
def Al (T:qL V r → Set (M × ℝ)) (n:ℕ) (a:(OC (qL V r)).C n):Set (qL V r) :=
  {t | ∀ h:0 < n,t∈QY V r (Pkg.Cap (T (a.1 ⟨0,h⟩)))}
lemma WC {T:qL V r → Set (M × ℝ)} (hT:Monotone T) (n:ℕ) (i:Fin (n+1))
    (x:(OC (qL V r)).C (n+1)) (hn:0 < n):Al T n ((OC (qL V r)).face i x)⊆Al T (n+1) x:=by
  intro t ht _
  obtain ⟨y,h1,h2⟩:=ht hn
  exact ⟨y,h1,fun a ha => h2 a (hT (x.2.monotone (Fin.zero_le _)) ha)⟩
lemma diag_zero {P:Type v} [PartialOrder P] [Finite P]
    (φ:((OC P).chain ℚ).Hom ((OC P).chain ℚ)) {n:ℕ} (J:(OC P).C n → Set P)
    (h:∀ a,φ.f (qn a)∈(sub ℚ (J a)).S) (h0:∀ a:(OC P).C n,∃ i,a.1 i ∉ J a) :
    LinearMap.trace ℚ (((OC P).chain ℚ).M n) φ.f = 0:=by
  classical
  let _:=Fintype.ofFinite ((OC P).C n)
  refine (vD (k:=ℚ) (C:=(OC P).C n) φ.f).trans (Finset.sum_eq_zero fun a _ => ?_)
  by_contra hne
  obtain ⟨i,hi⟩:=h0 a
  exact hi ((Finsupp.mem_supported ℚ _).1 (h a) (Finsupp.mem_support_iff.2 hne) i)
def Car (T:qL V r → Set (M × ℝ)) (n:ℕ) (a:(OC (qL V r)).C n) :
    ((OC (qL V r)).chain ℚ).Subcomplex :=
  sub ℚ (if 0 < n then Al T n a else ∅)
lemma QZ {T:qL V r → Set (M × ℝ)} (hT:Monotone T) (n:ℕ) (i:Fin (n+1))
    (x:(OC (qL V r)).C (n+1)) :
    z7 (Car T n ((OC (qL V r)).face i x)) (Car T (n+1) x):=by
  refine QW ?_
  rw [if_pos (Nat.succ_pos n)]
  split_ifs with hn
  · exact WC hT n i x hn
  · exact empty_subset _
lemma Zv (K:Pkg M) (hr:r≤ K.R / 2) (hV:∀ x,∃ v∈V,dist v x < r)
    {T:qL V r → Set (M × ℝ)} (hS:∀ s,∀ a∈T s,a.2≤ K.R / 2) (hne:∀ s,(T s).Nonempty)
    (h:∀ s,(Pkg.Cap (T s)).Nonempty) (n:ℕ) (x:(OC (qL V r)).C (n+1)) (m:ℕ) :
    (Car T (n+1) x).complex.qK m:=by
  have e:Al T (n+1) x = QY V r (Pkg.Cap (T (x.1 ⟨0,Nat.succ_pos n⟩))) :=
    Set.ext fun t => ⟨fun h => h _,fun h _ => h⟩
  rw [Car,if_pos (Nat.succ_pos n),e]
  exact Qz K hr hV (hS _) (hne _) (h _) m
theorem Zt (K:Pkg M) {δ:ℝ} (hδ:0 < δ) (hr:r + δ≤ K.R / 2)
    (hV:∀ x,∃ v∈V,dist v x < r) (f:M ≃ᵢ M) (h1:∀ y,dist (f y) y < δ)
    (h2:∀ y,2 * r≤ dist (f y) y) {N:ℕ} (hN:Nat.card (qL V r)≤ N) :
    eul (qL V r) N = 1:=by
  classical
  have hr':r≤ K.R / 2:=by linarith
  let T1:qL V r → Set (M × ℝ):=fun s => (fun v => (f v,r)) '' (s.1:Set M)
  let T2:qL V r → Set (M × ℝ):=fun s => (fun v => (v,r + δ)) '' (s.1:Set M)
  have m1:Monotone T1:=fun s t h => image_mono (Finset.coe_subset.2 h)
  have m2:Monotone T2:=fun s t h => image_mono (Finset.coe_subset.2 h)
  have v1:=Zv K hr' hV (T:=T1) (by rintro s _ ⟨v,_,rfl⟩; exact hr')
    (fun s => (Finset.coe_nonempty.2 s.2.2.1).image _) (fun s => by
      obtain ⟨x,hx⟩:=s.2.2.2
      refine ⟨f x,?_⟩
      rintro _ ⟨v,hv,rfl⟩
      change dist (f v) (f x) < r
      rw [f.dist_eq]; exact hx v hv)
  have v2:=Zv K hr' hV (T:=T2) (by rintro s _ ⟨v,_,rfl⟩; exact hr)
    (fun s => (Finset.coe_nonempty.2 s.2.2.1).image _) (fun s => by
      obtain ⟨x,hx⟩:=s.2.2.2
      refine ⟨x,?_⟩
      rintro _ ⟨v,hv,rfl⟩
      change dist v x < r + δ
      linarith [hx v hv])
  obtain ⟨φ,hφ0,hφ⟩:=v5 (k:=ℚ) (Car T1) LinearMap.id (QZ m1) v1
    (fun x => qb.zo _ fun i => i.elim0)
  have h12:∀ n x,z7 (Car T1 n x) (Car T2 n x):=fun n x => by
    refine QW ?_
    split_ifs with hn
    · intro t ht h
      obtain ⟨y,hy,hy'⟩:=ht h
      refine ⟨y,hy,?_⟩
      rintro _ ⟨v,hv,rfl⟩
      have h3:dist (f v) y < r:=hy' (f v,r) ⟨v,hv,rfl⟩
      change dist v y < r + δ
      linarith [dist_triangle_left v y (f v),h1 v]
    · exact le_rfl
  obtain ⟨hh⟩:=xC (k:=ℚ) (Car T2) φ (.id _) (QZ m2) v2 hφ0
    (fun n x => h12 n x n (hφ n x)) (fun n x => by
      refine qb.zo _ fun i => ?_
      have hn:0 < n:=i.pos
      rw [if_pos hn]
      intro h
      obtain ⟨y,hy⟩:=(x.1 i).2.2.2
      refine ⟨y,wK.2 hy,?_⟩
      rintro _ ⟨v,hv,rfl⟩
      have h3:=wK.1 (QM (x.2.monotone (show (⟨0,h⟩:Fin n)≤ i from Nat.zero_le _)) (wK.2 hy)) v hv
      change dist v y < r + δ
      linarith)
  have hfin:∀ n,Module.Finite ℚ (((OC (qL V r)).chain ℚ).M n):=fun n => inferInstance
  have hs:Subsingleton (((OC (qL V r)).chain ℚ).M (N + 1)):=by
    have:=xK (P:=qL V r) (n:=N+1) (by omega)
    exact inferInstanceAs (Subsingleton ((OC (qL V r)).C (N+1) →₀ ℚ))
  have ht:=jN _ φ hh N hs
  have hd:∀ n,Module.finrank ℚ (((OC (qL V r)).chain ℚ).M n) = Nat.card ((OC (qL V r)).C n) :=
    fun n => by
      let _:=Fintype.ofFinite ((OC (qL V r)).C n)
      rw [Nat.card_eq_fintype_card]
      exact Module.finrank_finsupp_self ℚ
  simp only [hd] at ht
  have hc0:Nat.card ((OC (qL V r)).C 0) = 1:=by
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Subtype.ext (funext fun i => i.elim0)⟩,
      ⟨⟨Fin.elim0,fun i => i.elim0⟩⟩⟩
  have ht0:LinearMap.trace ℚ (((OC (qL V r)).chain ℚ).M 0) φ.f = 1:=by
    have:(φ.f (n:=0)) = LinearMap.id:=LinearMap.ext hφ0
    rw [this]
    refine (LinearMap.trace_id ℚ (((OC (qL V r)).chain ℚ).M 0)).trans ?_
    rw [hd,hc0,Nat.cast_one]
  have htn:∀ n,n ≠ 0 → LinearMap.trace ℚ (((OC (qL V r)).chain ℚ).M n) φ.f = 0:=fun n hn => by
    refine diag_zero φ _ (hφ n) fun a => ⟨⟨0,Nat.pos_of_ne_zero hn⟩,fun h => ?_⟩
    rw [if_pos (Nat.pos_of_ne_zero hn)] at h
    obtain ⟨y,hy,hy'⟩:=h (Nat.pos_of_ne_zero hn)
    obtain ⟨v,hv⟩:=(a.1 ⟨0,Nat.pos_of_ne_zero hn⟩).2.2.1
    have h3:=wK.1 hy v hv
    have h4:dist (f v) y < r:=hy' (f v,r) ⟨v,hv,rfl⟩
    linarith [h2 v,dist_triangle_right (f v) v y]
  rw [Finset.sum_eq_single 0 (fun n _ hn => by rw [htn n hn,mul_zero])
    (fun h => absurd (Finset.mem_range.2 (Nat.succ_pos N)) h),ht0] at ht
  have:(eul (qL V r) N:ℚ) = 1:=by
    rw [eul]; push_cast; rw [← ht]; norm_num
  exact_mod_cast this
end M507.qL
end
end
-- END MODULE nofix.lean

-- MODULE fixinf.lean : Geo Arcs Rot
section
noncomputable section
open Set Filter Topology
namespace M507.Pkg
def rho (θ:ℝ) (v:Pl):Pl :=
  !₂[Real.cos θ * v 0 - Real.sin θ * v 1,Real.sin θ * v 0 + Real.cos θ * v 1]
lemma Q7 (a b:ℝ) (v:Pl):rho (a + b) v = rho a (rho b v):=by
  ext i; fin_cases i <;> simp [rho,Real.cos_add,Real.sin_add] <;> ring
lemma ju (a:ℝ) (v:Pl):‖rho a v‖ = ‖v‖:=by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  congr 1
  simp only [rho,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]
  simp
  linear_combination ((v 0) ^ 2 + (v 1) ^ 2) * Real.sin_sq_add_cos_sq a
lemma kG (m:ℤ) (v:Pl):rho (m * (2 * Real.pi)) v = v:=by
  have h1:=Real.cos_int_mul_two_pi m
  have h2:Real.sin (m * (2 * Real.pi)) = 0:=by
    have:=Real.sin_int_mul_pi (2 * m)
    push_cast at this
    rw [← this]; ring_nf
  ext i; fin_cases i <;> simp [rho,h1,h2]
lemma Wl (v:Pl):Continuous fun θ => rho θ v:=by
  unfold rho
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop
lemma ZW {A:Pl ≃ₗᵢ[ℝ] Pl} (h:sg A = 1):∃ θ,∀ v,A v = rho θ v:=by
  obtain ⟨a,b,c,d,hA,h1,h2,h3,h4⟩:=coords A
  have h5:(a - d)^2 + (b + c)^2 = 0:=by rw [h4] at h; linear_combination h1 + h2 - 2 * h
  have h6:d = a:=by nlinarith [sq_nonneg (a - d),sq_nonneg (b + c)]
  have h7:b = -c:=by nlinarith [sq_nonneg (a - d),sq_nonneg (b + c)]
  have hz:‖(⟨a,c⟩:ℂ)‖ = 1:=by
    rw [Complex.norm_def,Complex.normSq_mk,Real.sqrt_eq_one]; linear_combination h1
  refine ⟨Complex.arg ⟨a,c⟩,fun v => ?_⟩
  have hz0:(⟨a,c⟩:ℂ) ≠ 0:=fun e => by rw [e,norm_zero] at hz; exact zero_ne_one hz
  have hc:Real.cos (Complex.arg ⟨a,c⟩) = a:=by rw [Complex.cos_arg hz0,hz,div_one]
  have hs:Real.sin (Complex.arg ⟨a,c⟩) = c:=by rw [Complex.sin_arg,hz,div_one]
  ext i; fin_cases i
  · simpa [rho,hc,hs,h7,sub_eq_add_neg] using (hA v).1
  · simpa [rho,hc,hs,h6] using (hA v).2
variable {M:Type*} [MetricSpace M] (K:Pkg M)
def Ang (p:M):AddSubgroup ℝ where
  carrier:={θ | ∃ h:M ≃ᵢ M,∀ v,‖v‖≤ K.R → h (K.e p v) = K.e p (rho θ v)}
  zero_mem':=⟨1,fun v _ => by
    have:=kG 0 v
    rw [Int.cast_zero,zero_mul] at this; rw [this]; rfl⟩
  add_mem':=by
    rintro a b ⟨g,hg⟩ ⟨h,hh⟩
    refine ⟨g * h,fun v hv => ?_⟩
    change g (h (K.e p v)) = _
    rw [hh v hv,hg _ (by rwa [ju]),Q7]
  neg_mem':=by
    rintro a ⟨g,hg⟩
    refine ⟨g⁻¹,fun v hv => ?_⟩
    change g.symm (K.e p v) = _
    rw [g.symm_apply_eq,hg _ (by rwa [ju]),← Q7,add_neg_cancel]
    have:=kG 0 v
    rw [Int.cast_zero,zero_mul] at this; rw [this]
lemma Zz [CompactSpace M] (p:M):IsClosed (K.Ang p:Set ℝ):=by
  refine isClosed_of_closure_subset fun θ hθ => ?_
  obtain ⟨u,hu,huθ⟩:=mem_closure_iff_ultrafilter.1 hθ
  have hex:∀ t,∃ h:M ≃ᵢ M,t∈(K.Ang p:Set ℝ) →
      ∀ v,‖v‖≤ K.R → h (K.e p v) = K.e p (rho t v):=fun t => by
    by_cases ht:t∈(K.Ang p:Set ℝ)
    · obtain ⟨h,hh⟩ := ht; exact ⟨h,fun _ => hh⟩
    · exact ⟨1,fun h => absurd h ht⟩
  choose h hh using hex
  have lim:∀ F:ℝ → M,∃ y,Tendsto F u (𝓝 y):=fun F => by
    obtain ⟨y,-,hy⟩:=isCompact_univ.ultrafilter_le_nhds (u.map F) (by simp)
    exact ⟨y,hy⟩
  choose a ha using fun x => lim fun t => h t x
  choose b hb using fun x => lim fun t => (h t).symm x
  have hiso:Isometry a:=Isometry.of_dist_eq fun x y =>
    tendsto_nhds_unique ((ha x).dist (ha y)) (by simp only [(h _).dist_eq]; exact tendsto_const_nhds)
  have hinv:∀ x,a (b x) = x:=fun x => by
    refine dist_eq_zero.1 (tendsto_nhds_unique ((ha (b x)).dist (tendsto_const_nhds (x:=x))) ?_)
    have h1:=(tendsto_const_nhds (x:=b x)).dist (hb x)
    rw [dist_self] at h1
    refine h1.congr fun t => ?_
    rw [← (h t).dist_eq,(h t).apply_symm_apply]
  refine ⟨IsometryEquiv.mk' a b hinv hiso,fun v hv => ?_⟩
  change a (K.e p v) = _
  refine tendsto_nhds_unique (ha (K.e p v)) ?_
  have h1:Tendsto (fun t => K.e p (rho t v)) u (𝓝 (K.e p (rho θ v))):=by
    have h2:ContinuousWithinAt (K.e p) (Metric.closedBall 0 K.R) (rho θ v) :=
      K.cont p _ (by simpa [ju] using hv)
    refine h2.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨((Wl v).tendsto θ).mono_left huθ,
      Eventually.of_forall fun t => by simpa [ju] using hv⟩)
  refine h1.congr' ?_
  filter_upwards [hu] with t ht
  exact (hh t ht v hv).symm
lemma Q8 {p:M} {f:M ≃ᵢ M} {θ:ℝ} (h:∀ v,‖v‖≤ K.R → f (K.e p v) = K.e p (rho θ v)) (n:ℕ)
    {v:Pl} (hv:‖v‖≤ K.R):(f ^ n) (K.e p v) = K.e p (rho (n * θ) v):=by
  induction n with
  | zero =>
    have:=kG 0 v
    rw [Int.cast_zero,zero_mul] at this
    rw [Nat.cast_zero,zero_mul,this,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ']
    change f ((f ^ n) (K.e p v)) = _
    rw [ih,h _ (by rwa [ju]),← Q7]
    congr 2; push_cast; ring
variable [CompactSpace M] [PreconnectedSpace M]
lemma xP {B:ℕ} (hB:∀ H:Subgroup (M ≃ᵢ M),Finite H → Nat.card H≤ B) {p:M} {f:M ≃ᵢ M}
    {θ:ℝ} (h:∀ v,‖v‖≤ K.R → f (K.e p v) = K.e p (rho θ v)):IsOfFinOrder f:=by
  have hpi:=Real.pi_pos
  have h2pi:2 * Real.pi∈K.Ang p:=⟨1,fun v _ => by
    have:=kG 1 v
    rw [Int.cast_one,one_mul] at this; rw [this]; rfl⟩
  have hθ:θ∈K.Ang p:=⟨f,h⟩
  rcases (K.Ang p).dense_or_cyclic with hd | ⟨a,ha⟩
  · exfalso
    have htop:(K.Ang p:Set ℝ) = univ:=(K.Zz p).closure_eq ▸ hd.closure_eq
    have hB1:(0:ℝ) < B + 1:=by positivity
    obtain ⟨g,hg⟩:2 * Real.pi / (B + 1)∈(K.Ang p:Set ℝ):=htop ▸ mem_univ _
    have g1:g ^ (B + 1) = 1:=IsometryEquiv.ext fun x => K.xf (g ^ (B + 1)).isometry (p:=p)
      (fun v hv => by
        rw [K.Q8 hg (B + 1) hv]
        have:=kG 1 v
        rw [Int.cast_one,one_mul] at this
        rw [show ((B + 1:ℕ):ℝ) * (2 * Real.pi / (B + 1)) = 2 * Real.pi by
          push_cast; field_simp,this]) x
    have hof:IsOfFinOrder g:=isOfFinOrder_iff_pow_eq_one.2 ⟨B + 1,Nat.succ_pos B,g1⟩
    have hle:=hB (Subgroup.zpowers g) (finite_zpowers.2 hof).to_subtype
    rw [Nat.card_zpowers] at hle
    have hpos:=hof.orderOf_pos
    have h3:=K.Q8 hg (orderOf g) (p:=p) (v:=K.R•EuclideanSpace.single 0 1)
      (by simp [norm_smul,abs_of_pos K.hR])
    rw [pow_orderOf_eq_one] at h3
    have h4:=K.inj p (by simp [norm_smul,abs_of_pos K.hR]) (by
      rw [ju]; simp [norm_smul,abs_of_pos K.hR]) h3
    have h5:=congrFun (congrArg WithLp.ofLp h4) 0
    simp [rho] at h5
    have h6:Real.cos (orderOf g * (2 * Real.pi / (B + 1))) = 1:=by
      have:=K.hR
      nlinarith [h5]
    have h7:(orderOf g:ℝ)≤ B:=by exact_mod_cast hle
    have h8:(0:ℝ) < orderOf g:=by exact_mod_cast hpos
    have h9:0 < (orderOf g:ℝ) * (2 * Real.pi / (B + 1)):=by positivity
    have h10:(orderOf g:ℝ) * (2 * Real.pi / (B + 1)) < 2 * Real.pi:=by
      rw [← mul_div_assoc,div_lt_iff₀ hB1]; nlinarith
    rw [Real.cos_eq_one_iff_of_lt_of_lt (by linarith) h10] at h6
    linarith
  · rw [ha,← AddSubgroup.zmultiples_eq_closure] at h2pi hθ
    obtain ⟨n,hn⟩:=AddSubgroup.mem_zmultiples_iff.1 h2pi
    obtain ⟨m,hm⟩:=AddSubgroup.mem_zmultiples_iff.1 hθ
    rw [zsmul_eq_mul] at hn hm
    have hn0:n ≠ 0:=fun e => by rw [e,Int.cast_zero,zero_mul] at hn; linarith
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨n.natAbs,Int.natAbs_pos.2 hn0,IsometryEquiv.ext fun x =>
      K.xf (f ^ n.natAbs).isometry (p:=p) (fun v hv => ?_) x⟩
    rw [K.Q8 h _ hv]
    have:∃ j:ℤ,((n.natAbs:ℕ):ℝ) * θ = j * (2 * Real.pi):=by
      rcases Int.natAbs_eq n with e | e
      · refine ⟨m,?_⟩
        have e':(n:ℝ) = (n.natAbs:ℕ):=by rw [← Int.cast_natCast]; exact congrArg _ e
        rw [← hn,← hm,← e']; ring
      · refine ⟨-m,?_⟩
        have e':(n:ℝ) = -((n.natAbs:ℕ):ℝ):=by
          rw [← Int.cast_natCast,← Int.cast_neg]; exact congrArg _ e
        have e'':((n.natAbs:ℕ):ℝ) = -(n:ℝ):=by rw [e',neg_neg]
        rw [← hn,← hm,e'']; push_cast; ring
    obtain ⟨j,hj⟩:=this
    rw [hj,kG]
include K in
theorem xN {B:ℕ} (hB:∀ H:Subgroup (M ≃ᵢ M),Finite H → Nat.card H≤ B) {p:M} {f:M ≃ᵢ M}
    (hp:f p = p):IsOfFinOrder f:=by
  obtain ⟨A,hA⟩:=K.lin f.isometry hp
  rcases QH A with h1 | h1
  · obtain ⟨θ,hθ⟩ := ZW h1
    exact K.xP hB fun v hv => by rw [hA v hv,hθ]
  · obtain ⟨θ,hθ⟩ := ZW (A := A.trans A) (by rw [QR,h1]; norm_num)
    have h2:IsOfFinOrder (f ^ 2):=K.xP hB (p:=p) (θ:=θ) fun v hv => by
      rw [pow_two]
      change f (f (K.e p v)) = _
      rw [hA v hv,hA _ (by rwa [A.norm_map]),← hθ]; rfl
    exact h2.of_pow two_ne_zero
end M507.Pkg
end
end
-- END MODULE fixinf.lean

-- MODULE finite.lean : OaiLib Nerve HopfTrace Eul Geo Arcs Rot Cover Bound Small Near Nofix Fixinf
section
noncomputable section
open Set
namespace M507
open OAI.AlgebraicTopology.q6.qR
universe v
lemma Wk {M:Type v} [MetricSpace M] {f:M ≃ᵢ M} {δ:ℝ} (h:∀ y,dist (f y) y≤ δ) (n:ℕ) (y:M) :
    dist ((f ^ n) y) y≤ n * δ:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change dist (f ((f ^ n) y)) y≤ _
    have:=dist_triangle (f ((f ^ n) y)) ((f ^ n) y) y
    push_cast
    linarith [h ((f ^ n) y)]
theorem xp {M:Type v} [MetricSpace M] [CompactSpace M] [PathConnectedSpace M] (K:Pkg M)
    (hM:z2 M 2) (x:M) (g:ℕ) (hg:2 < g)
    (Φ:Abelianization (FundamentalGroup M x) ≃*
      (Multiplicative (Fin (g - 1) → ℤ) × Multiplicative (ZMod 2))) :
    Finite (M ≃ᵢ M)∧Nat.card (M ≃ᵢ M)≤ 84 * (g - 2):=by
  have hR:=K.hR
  have hB:∀ H:Subgroup (M ≃ᵢ M),Finite H → Nat.card H≤ 84 * (g - 2):=fun H _ =>
    vQ K hM x g hg Φ H
  suffices hfin:Finite (M ≃ᵢ M) by
    refine ⟨hfin,?_⟩
    have:=hB ⊤ inferInstance
    rwa [Subgroup.card_top] at this
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  generalize 84 * (g - 2) = B at hB
  have hB0:(0:ℝ) < B + 1:=by positivity
  have hδ:0 < K.R / (4 * (B + 1)):=by positivity
  obtain ⟨f,hf1,hf⟩:=QO hinf hδ
  have hδR:K.R / (4 * (B + 1))≤ K.R / 4 :=
    div_le_div_of_nonneg_left hR.le (by norm_num) (by linarith [(Nat.cast_nonneg B:(0:ℝ)≤ B)])
  by_cases hfix:∃ p,f p = p
  · obtain ⟨p,hp⟩ := hfix
    have hof:=K.xN hB hp
    have hfz:Finite (Subgroup.zpowers f):=(finite_zpowers.2 hof).to_subtype
    refine K.Ql hf1 hp hfz fun h hh y => ?_
    obtain ⟨n,h1,rfl⟩:∃ n < orderOf f,f ^ n = h:=by
      classical
      obtain ⟨n,hn,e⟩:=Finset.mem_image.1 (hof.mem_zpowers_iff_mem_range_orderOf.1 hh)
      exact ⟨n,Finset.mem_range.1 hn,e⟩
    have h2:=hB _ hfz
    rw [Nat.card_zpowers] at h2
    have h3:(n:ℝ)≤ B:=by exact_mod_cast (h1.le.trans h2)
    refine (Wk (fun y => (hf y).le) n y).trans_lt ?_
    calc (n:ℝ) * (K.R / (4 * (B + 1)))≤ B * (K.R / (4 * (B + 1))) :=
          mul_le_mul_of_nonneg_right h3 hδ.le
      _ < (B + 1) * (K.R / (4 * (B + 1))):=mul_lt_mul_of_pos_right (by linarith) hδ
      _ = K.R / 4:=by field_simp
  · push Not at hfix
    obtain ⟨y0,-,hy0⟩:=isCompact_univ.exists_isMinOn ⟨x,mem_univ x⟩
      (f.continuous.dist continuous_id).continuousOn
    have hmin:∀ y,dist (f y0) y0≤ dist (f y) y:=fun y => hy0 (mem_univ y)
    have hη:0 < dist (f y0) y0:=dist_pos.2 (hfix y0)
    obtain ⟨r,hr0,hr1,hr2⟩:∃ r,0 < r∧r≤ dist (f y0) y0 / 2∧r≤ K.R / 4 :=
      ⟨min (dist (f y0) y0 / 2) (K.R / 4),lt_min (by linarith) (by linarith),min_le_left _ _,
        min_le_right _ _⟩
    obtain ⟨t,-,ht,htc⟩:=finite_cover_balls_of_compact (isCompact_univ (X:=M)) hr0
    have hV:∀ y,∃ v∈ht.toFinset,dist v y < r:=fun y => by
      obtain ⟨v,hv,hy⟩:=mem_iUnion₂.1 (htc (mem_univ y))
      exact ⟨v,ht.mem_toFinset.2 hv,by rw [dist_comm]; exact hy⟩
    have e1:=(qL.Q4 K (by linarith) hV hM x (g - 1) Φ).2
    have e2:=qL.Zt K hδ (by linarith) hV f hf (fun y => by linarith [hmin y])
      (Nat.le_add_right _ 3)
    rw [e1] at e2
    omega
end M507
end
end
-- END MODULE finite.lean

-- MODULE riem.lean : Mathlib
section
noncomputable section
universe w
namespace zr
open Metric Set Filter Topology BoundedContinuousFunction intervalIntegral
open scoped RealInnerProductSpace Classical
abbrev Euc (n:ℕ):=EuclideanSpace ℝ (Fin n)
structure qt (n:ℕ) where
  a₀:Euc n
  r₁:ℝ
  hr₁:0 < r₁
  g:Euc n → Fin n → Fin n → ℝ
  hg_smooth:∀ i j,ContDiffOn ℝ 3 (fun y => g y i j) (ball a₀ r₁)
  hg_symm:∀ y∈ball a₀ r₁,∀ i j,g y i j = g y j i
  hg_pos:∀ y∈ball a₀ r₁,∀ v:Euc n,v ≠ 0 →
    0 < ∑ i,∑ j,g y i j * v.ofLp i * v.ofLp j
namespace qt
variable {n:ℕ} (M:qt n)
def e (i:Fin n):Euc n:=EuclideanSpace.single i (1:ℝ)
def inner (y u v:Euc n):ℝ :=
  ∑ i,∑ j,M.g y i j * u.ofLp i * v.ofLp j
lemma kn {y:Euc n} (hy:y∈ball M.a₀ M.r₁) (u v:Euc n) :
    M.inner y u v = M.inner y v u:=by
  simp only [inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [M.hg_symm y hy i j]; ring
lemma j9 {y:Euc n} (hy:y∈ball M.a₀ M.r₁) {v:Euc n} (hv:v ≠ 0) :
    0 < M.inner y v v:=M.hg_pos y hy v hv
lemma jn {y:Euc n} (hy:y∈ball M.a₀ M.r₁) (v:Euc n) :
    0≤ M.inner y v v:=by
  by_cases hv:v = 0
  · subst hv; simp [inner]
  · exact (M.j9 hy hv).le
lemma inner_add_left (y u₁ u₂ v:Euc n) :
    M.inner y (u₁ + u₂) v = M.inner y u₁ v + M.inner y u₂ v:=by
  simp only [inner,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.add_apply]; ring
lemma inner_add_right (y u v₁ v₂:Euc n) :
    M.inner y u (v₁ + v₂) = M.inner y u v₁ + M.inner y u v₂:=by
  simp only [inner,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.add_apply]; ring
lemma inner_smul_left (y:Euc n) (c:ℝ) (u v:Euc n) :
    M.inner y (c•u) v = c * M.inner y u v:=by
  simp only [inner,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.smul_apply,smul_eq_mul]; ring
lemma inner_smul_right (y:Euc n) (c:ℝ) (u v:Euc n) :
    M.inner y u (c•v) = c * M.inner y u v:=by
  simp only [inner,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.smul_apply,smul_eq_mul]; ring
lemma inner_sub_left (y u₁ u₂ v:Euc n) :
    M.inner y (u₁ - u₂) v = M.inner y u₁ v - M.inner y u₂ v:=by
  rw [sub_eq_add_neg,M.inner_add_left,← neg_one_smul ℝ u₂,M.inner_smul_left]; ring
lemma inner_sub_right (y u v₁ v₂:Euc n) :
    M.inner y u (v₁ - v₂) = M.inner y u v₁ - M.inner y u v₂:=by
  rw [sub_eq_add_neg,M.inner_add_right,← neg_one_smul ℝ v₂,M.inner_smul_right]; ring
lemma inner_neg_left (y u v:Euc n):M.inner y (-u) v = -M.inner y u v:=by
  rw [← neg_one_smul ℝ u,M.inner_smul_left]; ring
lemma inner_neg_right (y u v:Euc n):M.inner y u (-v) = -M.inner y u v:=by
  rw [← neg_one_smul ℝ v,M.inner_smul_right]; ring
lemma inner_zero_left (y v:Euc n):M.inner y 0 v = 0:=by simp [inner]
lemma inner_zero_right (y u:Euc n):M.inner y u 0 = 0:=by simp [inner]
lemma vz {y:Euc n} (hy:y∈ball M.a₀ M.r₁) (u v:Euc n) :
    (M.inner y u v) ^ 2≤ M.inner y u u * M.inner y v v:=by
  by_cases hu:M.inner y u u = 0
  · have hu0 : u = 0 := by
      by_contra hne; linarith [M.j9 hy hne]
    subst hu0; simp [inner]
  · have hpos : 0 < M.inner y u u := lt_of_le_of_ne (M.jn hy u) (Ne.symm hu)
    let c:ℝ:=M.inner y u v / M.inner y u u
    have h0:=M.jn hy (v - c•u)
    rw [M.inner_sub_left,M.inner_sub_right,M.inner_sub_right,M.inner_smul_left,
      M.inner_smul_right,M.inner_smul_left,M.inner_smul_right,M.kn hy v u] at h0
    have hkey:M.inner y v v - c * M.inner y u v - (c * M.inner y u v - c * (c * M.inner y u u)) =
        (M.inner y u u * M.inner y v v - (M.inner y u v) ^ 2) / M.inner y u u:=by
      simp only [c]; field_simp [hpos.ne']; ring
    rw [hkey,div_nonneg_iff] at h0
    rcases h0 with ⟨h1,_⟩ | ⟨_,h2⟩
    · linarith
    · linarith
def qe (y v:Euc n):ℝ:=Real.sqrt (M.inner y v v)
lemma zD (y v:Euc n):0≤ M.qe y v:=Real.sqrt_nonneg _
lemma kA {y:Euc n} (hy:y∈ball M.a₀ M.r₁) (v:Euc n) :
    (M.qe y v) ^ 2 = M.inner y v v :=
  Real.sq_sqrt (M.jn hy v)
lemma ki (y:Euc n):M.qe y 0 = 0:=by simp [qe,inner]
lemma jF {y:Euc n} (hy:y∈ball M.a₀ M.r₁) (u v:Euc n) :
    |M.inner y u v|≤ M.qe y u * M.qe y v:=by
  have hsq:|M.inner y u v| ^ 2≤(M.qe y u * M.qe y v) ^ 2:=by
    rw [sq_abs,mul_pow,M.kA hy,M.kA hy]
    exact M.vz hy u v
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (M.zD _ _) (M.zD _ _))).mp hsq
lemma vA (hn:0 < n) {r₂:ℝ} (hr₂:0 < r₂) (hr₂_lt:r₂ < M.r₁) :
    ∃ m_g > 0,∃ M_g > 0,∃ L_g ≥ 0,
      (∀ y∈closedBall M.a₀ r₂,∀ v:Euc n,
        m_g * ‖v‖≤ M.qe y v∧M.qe y v≤ M_g * ‖v‖) ∧
      (∀ y₁∈closedBall M.a₀ r₂,∀ y₂∈closedBall M.a₀ r₂,∀ u v:Euc n,
        |M.inner y₁ u v - M.inner y₂ u v|≤ L_g * ‖y₁ - y₂‖ * ‖u‖ * ‖v‖):=by
  have hsub:closedBall M.a₀ r₂⊆ball M.a₀ M.r₁:=Metric.closedBall_subset_ball hr₂_lt
  have hK:IsCompact (closedBall M.a₀ r₂ ×ˢ sphere (0:Euc n) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hne:(closedBall M.a₀ r₂ ×ˢ sphere (0:Euc n) 1).Nonempty:=by
    refine ⟨(M.a₀,e ⟨0,hn⟩),mem_closedBall_self hr₂.le,?_⟩
    simp [e]
  have hcont:ContinuousOn (fun p:Euc n × Euc n => M.inner p.1 p.2 p.2)
      (closedBall M.a₀ r₂ ×ˢ sphere (0:Euc n) 1):=by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    have hg:ContinuousOn (fun p:Euc n × Euc n => M.g p.1 i j) (closedBall M.a₀ r₂ ×ˢ sphere (0:Euc n) 1) :=
      (M.hg_smooth i j).continuousOn.comp continuousOn_fst fun p hp => hsub hp.1
    have hvi:ContinuousOn (fun p:Euc n × Euc n => p.2.ofLp i) (closedBall M.a₀ r₂ ×ˢ sphere (0:Euc n) 1) :=
      ((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn
    have hvj:ContinuousOn (fun p:Euc n × Euc n => p.2.ofLp j) (closedBall M.a₀ r₂ ×ˢ sphere (0:Euc n) 1) :=
      ((EuclideanSpace.proj j).continuous.comp continuous_snd).continuousOn
    exact (hg.mul hvi).mul hvj
  obtain ⟨p_min,hp_min_mem,hp_min⟩:=hK.exists_isMinOn hne hcont
  obtain ⟨p_max,hp_max_mem,hp_max⟩:=hK.exists_isMaxOn hne hcont
  have hmin_pos:0 < M.inner p_min.1 p_min.2 p_min.2:=by
    have hv0:p_min.2 ≠ 0:=by
      intro h0; have h1:‖p_min.2‖ = 1:=by simpa [mem_sphere] using hp_min_mem.2
      rw [h0,norm_zero] at h1; norm_num at h1
    exact M.j9 (hsub hp_min_mem.1) hv0
  have hmax_pos:0 < M.inner p_max.1 p_max.2 p_max.2:=lt_of_lt_of_le hmin_pos (hp_max hp_min_mem)
  let m_g:ℝ:=Real.sqrt (M.inner p_min.1 p_min.2 p_min.2)
  let M_g:ℝ:=Real.sqrt (M.inner p_max.1 p_max.2 p_max.2)
  have hm_pos:0 < m_g:=Real.sqrt_pos.mpr hmin_pos
  have hM_pos:0 < M_g:=Real.sqrt_pos.mpr hmax_pos
  have hbounds:∀ y∈closedBall M.a₀ r₂,∀ v:Euc n,
      m_g * ‖v‖≤ M.qe y v∧M.qe y v≤ M_g * ‖v‖:=by
    intro y hy v
    by_cases hv:v = 0
    · subst hv; simp [qe,inner]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u:Euc n:=‖v‖⁻¹•v
      have hu_sph:u∈sphere (0:Euc n) 1:=by
        simp [u,norm_smul,inv_mul_cancel₀ hnv.ne']
      have hscale:M.inner y v v = ‖v‖ ^ 2 * M.inner y u u:=by
        have hv_eq:v = ‖v‖•u:=by simp [u,smul_smul,mul_inv_cancel₀ hnv.ne']
        conv_lhs => rw [hv_eq]
        rw [M.inner_smul_left,M.inner_smul_right]; ring
      have hlo:m_g ^ 2≤ M.inner y u u:=by
        dsimp only [m_g]; rw [Real.sq_sqrt hmin_pos.le]
        exact isMinOn_iff.mp hp_min (y,u) ⟨hy,hu_sph⟩
      have hhi:M.inner y u u≤ M_g ^ 2:=by
        dsimp only [M_g]; rw [Real.sq_sqrt hmax_pos.le]
        exact isMaxOn_iff.mp hp_max (y,u) ⟨hy,hu_sph⟩
      constructor
      · have hsq : (m_g * ‖v‖) ^ 2 ≤ (M.qe y v) ^ 2 := by
          rw [M.kA (hsub hy),hscale,mul_pow,mul_comm (m_g ^ 2)]
          exact mul_le_mul_of_nonneg_left hlo (sq_nonneg ‖v‖)
        exact (sq_le_sq₀ (mul_nonneg hm_pos.le hnv.le) (M.zD _ _)).mp hsq
      · have hsq : (M.qe y v) ^ 2 ≤ (M_g * ‖v‖) ^ 2 := by
          rw [M.kA (hsub hy),hscale,mul_pow,mul_comm (M_g ^ 2)]
          exact mul_le_mul_of_nonneg_left hhi (sq_nonneg ‖v‖)
        exact (sq_le_sq₀ (M.zD _ _) (mul_nonneg hM_pos.le hnv.le)).mp hsq
  have hlip_ij:∀ i j:Fin n,∃ L ≥ 0,∀ y₁∈closedBall M.a₀ r₂,∀ y₂∈closedBall M.a₀ r₂,
      |M.g y₁ i j - M.g y₂ i j|≤ L * ‖y₁ - y₂‖:=by
    intro i j
    have hfd_cont:ContinuousOn (fun y => ‖fderiv ℝ (fun z => M.g z i j) y‖) (closedBall M.a₀ r₂):=by
      have hfd:ContDiffOn ℝ 2 (fun y => fderivWithin ℝ (fun z => M.g z i j) (ball M.a₀ M.r₁) y)
          (ball M.a₀ M.r₁) :=
        (M.hg_smooth i j).fderivWithin isOpen_ball.uniqueDiffOn (by norm_num)
      have hcongr:ContinuousOn (fun y => fderiv ℝ (fun z => M.g z i j) y) (closedBall M.a₀ r₂) :=
        (hfd.congr fun y hy => (fderivWithin_of_isOpen isOpen_ball hy).symm).continuousOn.mono hsub
      exact continuous_norm.comp_continuousOn hcongr
    obtain ⟨y_m,hy_m,hmax_fd⟩:=(isCompact_closedBall M.a₀ r₂).exists_isMaxOn
      ⟨M.a₀,mem_closedBall_self hr₂.le⟩ hfd_cont
    refine ⟨‖fderiv ℝ (fun z => M.g z i j) y_m‖,norm_nonneg _,fun y₁ hy₁ y₂ hy₂ => ?_⟩
    have hderiv:∀ y∈closedBall M.a₀ r₂,
        HasFDerivWithinAt (fun z => M.g z i j) (fderiv ℝ (fun z => M.g z i j) y) (closedBall M.a₀ r₂) y :=
      fun y hy =>
        (((M.hg_smooth i j).contDiffAt (isOpen_ball.mem_nhds (hsub hy))).differentiableAt (by decide)).hasFDerivAt.hasFDerivWithinAt
    have hbd:∀ y∈closedBall M.a₀ r₂,‖fderiv ℝ (fun z => M.g z i j) y‖≤‖fderiv ℝ (fun z => M.g z i j) y_m‖ :=
      fun y hy => hmax_fd hy
    simpa [Real.norm_eq_abs] using
      (convex_closedBall M.a₀ r₂).norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbd hy₂ hy₁
  choose Lij hLij_nn hLij_bd using hlip_ij
  let L_g:ℝ:=∑ i:Fin n,∑ j:Fin n,Lij i j
  have hLg_nn:0≤ L_g:=Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hLij_nn i j
  refine ⟨m_g,hm_pos,M_g,hM_pos,L_g,hLg_nn,hbounds,fun y₁ hy₁ y₂ hy₂ u v => ?_⟩
  have hdiff:M.inner y₁ u v - M.inner y₂ u v =
      ∑ i,∑ j,(M.g y₁ i j - M.g y₂ i j) * u.ofLp i * v.ofLp j:=by
    simp only [inner,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff]
  calc |∑ i,∑ j,(M.g y₁ i j - M.g y₂ i j) * u.ofLp i * v.ofLp j|
      ≤ ∑ i,|∑ j,(M.g y₁ i j - M.g y₂ i j) * u.ofLp i * v.ofLp j|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ i,∑ j,|(M.g y₁ i j - M.g y₂ i j) * u.ofLp i * v.ofLp j| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _≤∑ i,∑ j,(Lij i j * ‖y₁ - y₂‖) * ‖u‖ * ‖v‖:=by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul,abs_mul]
        have hui:|u.ofLp i|≤‖u‖:=by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i
        have hvj:|v.ofLp j|≤‖v‖:=by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
        exact mul_le_mul (mul_le_mul (hLij_bd i j y₁ hy₁ y₂ hy₂) hui (abs_nonneg _)
          (mul_nonneg (hLij_nn i j) (norm_nonneg _))) hvj (abs_nonneg _)
          (mul_nonneg (mul_nonneg (hLij_nn i j) (norm_nonneg _)) (norm_nonneg _))
    _ = L_g * ‖y₁ - y₂‖ * ‖u‖ * ‖v‖:=by
        simp only [L_g,Finset.sum_mul]
def mat (y:Euc n):Matrix (Fin n) (Fin n) ℝ:=Matrix.of (M.g y)
lemma yK {y:Euc n} (hy:y∈ball M.a₀ M.r₁) :
    (M.mat y).det ≠ 0:=by
  intro hdet
  have hker:∃ v:Fin n → ℝ,v ≠ 0∧(M.mat y).mulVec v = 0:=by
    by_contra h
    push Not at h
    have hinj:Function.Injective (Matrix.toLin' (M.mat y)):=by
      rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
      intro v hv
      by_contra hv0
      exact h v hv0 hv
    have hbij:Function.Bijective (Matrix.toLin' (M.mat y)) :=
      ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩
    let hlin:=LinearEquiv.ofBijective _ hbij
    have hcomp:(Matrix.toLin' (M.mat y)).comp hlin.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => hlin.apply_symm_apply v
    have h1:=congrArg LinearMap.det hcomp
    rw [LinearMap.det_comp,LinearMap.det_id,LinearMap.det_toLin',hdet,zero_mul] at h1
    exact zero_ne_one h1
  rcases hker with ⟨v,hv0,hmul⟩
  let u:Euc n:=WithLp.toLp 2 v
  have hu0:u ≠ 0:=fun h => hv0 (congrArg WithLp.ofLp h)
  have hpos:=M.j9 hy hu0
  have hzero:M.inner y u u = 0:=by
    change ∑ i,∑ j,M.g y i j * v i * v j = 0
    have h1:∀ i,∑ j,M.g y i j * v j = 0:=fun i => congrFun hmul i
    calc ∑ i,∑ j,M.g y i j * v i * v j
        = ∑ i,v i * (∑ j,M.g y i j * v j):=by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0:=by simp [h1]
  linarith
def jK (y:Euc n):Matrix (Fin n) (Fin n) ℝ:=(M.mat y)⁻¹
lemma Zj {y:Euc n} (hy:y∈ball M.a₀ M.r₁) (i j:Fin n) :
    ∑ k,M.g y i k * M.jK y k j = if i = j then 1 else 0:=by
  have h:=Matrix.mul_nonsing_inv (M.mat y) (M.yK hy).isUnit
  have hij:=congrFun (congrFun h i) j
  simpa [Matrix.mul_apply,mat,jK,Matrix.one_apply] using hij
private lemma yX {ι:Type*} {s:Finset ι} {k:ℕ}
    {f:ι → Euc n → ℝ} {S:Set (Euc n)}
    (hf:∀ i∈s,ContDiffOn ℝ k (f i) S) :
    ContDiffOn ℝ k (fun y => ∏ i∈s,f i y) S:=by
  induction s using Finset.induction_on with
  | empty => simpa using contDiffOn_const
  | insert a s ha ih =>
    have heq:(fun y => ∏ i∈insert a s,f i y) = fun y => f a y * ∏ i∈s,f i y:=by
      ext y; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
private lemma vh {k:ℕ} (A:Euc n → Matrix (Fin n) (Fin n) ℝ)
    (hA:∀ i j,ContDiffOn ℝ k (fun y => A y i j) (ball M.a₀ M.r₁)) :
    ContDiffOn ℝ k (fun y => (A y).det) (ball M.a₀ M.r₁):=by
  have heq:(fun y => (A y).det) = fun y => ∑ σ:Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ:ℤ):ℝ) * ∏ i,A y (σ i) i:=by
    ext y; simp [Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
  rw [heq]
  refine ContDiffOn.sum fun σ _ => ContDiffOn.mul contDiffOn_const ?_
  exact yX fun i _ => hA (σ i) i
lemma xm (l k:Fin n) :
    ContDiffOn ℝ 3 (fun y => M.jK y l k) (ball M.a₀ M.r₁):=by
  have hdet:ContDiffOn ℝ 3 (fun y => (M.mat y).det) (ball M.a₀ M.r₁) :=
    M.vh M.mat M.hg_smooth
  have hadj:ContDiffOn ℝ 3 (fun y => (M.mat y).adjugate l k) (ball M.a₀ M.r₁):=by
    have heq:(fun y => (M.mat y).adjugate l k) =
        fun y => ((M.mat y).updateRow k (Pi.single l (1:ℝ))).det:=by
      ext y; exact Matrix.adjugate_apply (M.mat y) l k
    rw [heq]
    refine M.vh _ fun i j => ?_
    by_cases hik:i = k
    · subst hik; simp [Matrix.updateRow_self]; exact contDiffOn_const
    · simp [Matrix.updateRow_ne hik]; exact M.hg_smooth i j
  have hinv_eq:(fun y => M.jK y l k) = fun y => (M.mat y).det⁻¹ * (M.mat y).adjugate l k:=by
    ext y; simp [jK,Matrix.inv_def]
  rw [hinv_eq]
  exact (hdet.inv fun y hy => M.yK hy).mul hadj
def dg (y:Euc n) (k i j:Fin n):ℝ :=
  fderiv ℝ (fun z => M.g z i j) y (e k)
lemma jT (k i j:Fin n) :
    ContDiffOn ℝ 2 (fun y => M.dg y k i j) (ball M.a₀ M.r₁):=by
  have hfd:ContDiffOn ℝ 2 (fun y => fderivWithin ℝ (fun z => M.g z i j) (ball M.a₀ M.r₁) y)
      (ball M.a₀ M.r₁) :=
    (M.hg_smooth i j).fderivWithin isOpen_ball.uniqueDiffOn (by norm_num)
  have hcongr:ContDiffOn ℝ 2 (fun y => fderiv ℝ (fun z => M.g z i j) y) (ball M.a₀ M.r₁) :=
    hfd.congr fun y hy => (fderivWithin_of_isOpen isOpen_ball hy).symm
  exact (ContinuousLinearMap.apply ℝ ℝ (e k)).contDiff.comp_contDiffOn hcongr
lemma Zy {y:Euc n} (hy:y∈ball M.a₀ M.r₁) (k i j:Fin n) :
    M.dg y k i j = M.dg y k j i:=by
  have heq:(fun z => M.g z i j) =ᶠ[𝓝 y] (fun z => M.g z j i):=by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz using M.hg_symm z hz i j
  simp only [dg,heq.fderiv_eq]
lemma Qj {y:Euc n} (i j:Fin n) (u:Euc n) :
    fderiv ℝ (fun z => M.g z i j) y u = ∑ k,M.dg y k i j * u.ofLp k:=by
  have hu:u = ∑ k,u.ofLp k•e k:=by
    ext m; simp [e,Pi.single_apply]
  conv_lhs => rw [hu]
  simp only [map_sum,map_smul,smul_eq_mul,dg,mul_comm]
def Γ (y:Euc n) (l i j:Fin n):ℝ :=
  (1 / 2:ℝ) * ∑ k,M.jK y l k * (M.dg y i j k + M.dg y j i k - M.dg y k i j)
lemma WG {y:Euc n} (hy:y∈ball M.a₀ M.r₁) (l i j:Fin n) :
    M.Γ y l i j = M.Γ y l j i:=by
  simp only [Γ]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [M.Zy hy k i j]; ring
lemma vF (l i j:Fin n) :
    ContDiffOn ℝ 2 (fun y => M.Γ y l i j) (ball M.a₀ M.r₁):=by
  refine ContDiffOn.mul contDiffOn_const (ContDiffOn.sum fun k _ => ContDiffOn.mul ?_ ?_)
  · exact (M.xm l k).of_le (by norm_num)
  · exact ((M.jT i j k).add (M.jT j i k)).sub (M.jT k i j)
def ze (y u v:Euc n):Euc n :=
  WithLp.toLp 2 (fun l => ∑ i,∑ j,M.Γ y l i j * u.ofLp i * v.ofLp j)
lemma ZG {y:Euc n} (hy:y∈ball M.a₀ M.r₁) (u v:Euc n) :
    M.ze y u v = M.ze y v u:=by
  ext l
  simp only [ze]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [M.WG hy l i j]; ring
lemma kJ (y:Euc n) (c:ℝ) (u v:Euc n) :
    M.ze y (c•u) (c•v) = (c * c)•M.ze y u v:=by
  ext l
  simp only [ze,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
lemma Qm (y u v:Euc n):M.ze y (-u) (-v) = M.ze y u v:=by
  rw [← neg_one_smul ℝ u,← neg_one_smul ℝ v,M.kJ]; simp
lemma xw {y:Euc n} (hy:y∈ball M.a₀ M.r₁) (u v w:Euc n) :
    M.inner y (M.ze y u v) w =
      (1 / 2:ℝ) * ∑ i,∑ j,∑ m,(M.dg y i j m + M.dg y j i m - M.dg y m i j) *
        u.ofLp i * v.ofLp j * w.ofLp m:=by
  simp only [inner,ze]
  have h1:∀ m,∑ l,M.g y l m * (∑ i,∑ j,M.Γ y l i j * u.ofLp i * v.ofLp j) =
      (1 / 2:ℝ) * ∑ i,∑ j,(M.dg y i j m + M.dg y j i m - M.dg y m i j) *
        u.ofLp i * v.ofLp j:=by
    intro m
    calc ∑ l,M.g y l m * (∑ i,∑ j,M.Γ y l i j * u.ofLp i * v.ofLp j)
        = ∑ i,∑ j,(∑ l,M.g y l m * M.Γ y l i j) * u.ofLp i * v.ofLp j:=by
            simp_rw [Finset.mul_sum,Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      _ = (1 / 2:ℝ) * ∑ i,∑ j,(M.dg y i j m + M.dg y j i m - M.dg y m i j) *
            u.ofLp i * v.ofLp j:=by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hcol:∑ l,M.g y l m * M.Γ y l i j =
                (1 / 2:ℝ) * (M.dg y i j m + M.dg y j i m - M.dg y m i j):=by
              simp only [Γ]
              calc ∑ l,M.g y l m * ((1 / 2:ℝ) * ∑ k,M.jK y l k *
                      (M.dg y i j k + M.dg y j i k - M.dg y k i j))
                  = (1 / 2:ℝ) * ∑ k,(∑ l,M.g y m l * M.jK y l k) *
                      (M.dg y i j k + M.dg y j i k - M.dg y k i j):=by
                        simp_rw [Finset.mul_sum,Finset.sum_mul]
                        rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl fun k _ => ?_
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun l _ => ?_
                        rw [M.hg_symm y hy l m]; ring
                _ = (1 / 2:ℝ) * (M.dg y i j m + M.dg y j i m - M.dg y m i j):=by
                      congr 1; simp_rw [M.Zj hy]; simp
            rw [hcol]; ring
  calc ∑ l,∑ m,M.g y l m * (∑ i,∑ j,M.Γ y l i j * u.ofLp i * v.ofLp j) * w.ofLp m
      = ∑ m,(∑ l,M.g y l m * (∑ i,∑ j,M.Γ y l i j * u.ofLp i * v.ofLp j)) * w.ofLp m:=by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => by rw [Finset.sum_mul]
    _ = ∑ m,((1 / 2:ℝ) * ∑ i,∑ j,(M.dg y i j m + M.dg y j i m - M.dg y m i j) *
          u.ofLp i * v.ofLp j) * w.ofLp m:=by
          refine Finset.sum_congr rfl fun m _ => by rw [h1 m]
    _ = (1 / 2:ℝ) * ∑ i,∑ j,∑ m,(M.dg y i j m + M.dg y j i m - M.dg y m i j) *
          u.ofLp i * v.ofLp j * w.ofLp m:=by
          simp_rw [Finset.mul_sum,Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring
lemma Zk {y:Euc n} (hy:y∈ball M.a₀ M.r₁) (u v w:Euc n) :
    ∑ i,∑ j,(fderiv ℝ (fun z => M.g z i j) y u) * v.ofLp i * w.ofLp j =
      M.inner y (M.ze y u v) w + M.inner y v (M.ze y u w):=by
  rw [M.kn hy v (M.ze y u w),M.xw hy u v w,M.xw hy u w v]
  have hswap:∑ i,∑ j,∑ m,(M.dg y i j m + M.dg y j i m - M.dg y m i j) *
        u.ofLp i * w.ofLp j * v.ofLp m =
      ∑ i,∑ j,∑ m,(M.dg y i m j + M.dg y m i j - M.dg y j i m) *
        u.ofLp i * v.ofLp j * w.ofLp m:=by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring
  rw [hswap]
  have hrhs:(1 / 2:ℝ) * ∑ i,∑ j,∑ m,(M.dg y i j m + M.dg y j i m - M.dg y m i j) *
        u.ofLp i * v.ofLp j * w.ofLp m +
      (1 / 2:ℝ) * ∑ i,∑ j,∑ m,(M.dg y i m j + M.dg y m i j - M.dg y j i m) *
        u.ofLp i * v.ofLp j * w.ofLp m =
      ∑ i,∑ j,∑ m,M.dg y i j m * u.ofLp i * v.ofLp j * w.ofLp m:=by
    rw [← mul_add,← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [M.Zy hy i m j]; ring
  rw [hrhs]
  simp_rw [M.Qj,Finset.sum_mul]
  calc ∑ i,∑ j,∑ k,M.dg y k i j * u.ofLp k * v.ofLp i * w.ofLp j
      = ∑ i,∑ k,∑ j,M.dg y k i j * u.ofLp k * v.ofLp i * w.ofLp j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k,∑ i,∑ j,M.dg y k i j * u.ofLp k * v.ofLp i * w.ofLp j :=
          Finset.sum_comm
lemma j4 {γ u v:ℝ → Euc n} {t:ℝ} {γ' u' v':Euc n}
    (hγm:γ t∈ball M.a₀ M.r₁)
    (hγ:HasDerivAt γ γ' t) (hu:HasDerivAt u u' t) (hv:HasDerivAt v v' t) :
    HasDerivAt (fun s => M.inner (γ s) (u s) (v s))
      (M.inner (γ t) (u' + M.ze (γ t) γ' (u t)) (v t) +
       M.inner (γ t) (u t) (v' + M.ze (γ t) γ' (v t))) t:=by
  have hcoord:∀ i:Fin n,HasDerivAt (fun s => (u s).ofLp i) (u'.ofLp i) t :=
    fun i => by simpa [Function.comp_def] using (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hu
  have hcoordv:∀ j:Fin n,HasDerivAt (fun s => (v s).ofLp j) (v'.ofLp j) t :=
    fun j => by simpa [Function.comp_def] using (EuclideanSpace.proj j).hasFDerivAt.comp_hasDerivAt t hv
  have hterm:∀ i j:Fin n,
      HasDerivAt (fun s => M.g (γ s) i j * (u s).ofLp i * (v s).ofLp j)
        ((fderiv ℝ (fun z => M.g z i j) (γ t) γ') * (u t).ofLp i * (v t).ofLp j +
          M.g (γ t) i j * u'.ofLp i * (v t).ofLp j +
          M.g (γ t) i j * (u t).ofLp i * v'.ofLp j) t:=by
    intro i j
    have hg_diff:HasFDerivAt (fun z => M.g z i j) (fderiv ℝ (fun z => M.g z i j) (γ t)) (γ t) :=
      ((M.hg_smooth i j).contDiffAt (isOpen_ball.mem_nhds hγm)).differentiableAt (by decide)
        |>.hasFDerivAt
    have hg_t:HasDerivAt (fun s => M.g (γ s) i j) (fderiv ℝ (fun z => M.g z i j) (γ t) γ') t :=
      hg_diff.comp_hasDerivAt t hγ
    have hprod:=(hg_t.mul (hcoord i)).mul (hcoordv j)
    have hval:((fderiv ℝ (fun z => M.g z i j) (γ t) γ') * (u t).ofLp i +
        M.g (γ t) i j * u'.ofLp i) * (v t).ofLp j +
        M.g (γ t) i j * (u t).ofLp i * v'.ofLp j =
      (fderiv ℝ (fun z => M.g z i j) (γ t) γ') * (u t).ofLp i * (v t).ofLp j +
        M.g (γ t) i j * u'.ofLp i * (v t).ofLp j +
        M.g (γ t) i j * (u t).ofLp i * v'.ofLp j:=by ring
    exact hval ▸ hprod
  have hsum:HasDerivAt (fun s => M.inner (γ s) (u s) (v s))
      (∑ i,∑ j,((fderiv ℝ (fun z => M.g z i j) (γ t) γ') * (u t).ofLp i * (v t).ofLp j +
          M.g (γ t) i j * u'.ofLp i * (v t).ofLp j +
          M.g (γ t) i j * (u t).ofLp i * v'.ofLp j)) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hterm i j
  convert hsum using 1
  rw [M.inner_add_left,M.inner_add_right]
  have hsplit:∑ i,∑ j,((fderiv ℝ (fun z => M.g z i j) (γ t) γ') * (u t).ofLp i * (v t).ofLp j +
        M.g (γ t) i j * u'.ofLp i * (v t).ofLp j +
        M.g (γ t) i j * (u t).ofLp i * v'.ofLp j) =
      (∑ i,∑ j,(fderiv ℝ (fun z => M.g z i j) (γ t) γ') * (u t).ofLp i * (v t).ofLp j) +
      M.inner (γ t) u' (v t) + M.inner (γ t) (u t) v':=by
    simp only [inner,← Finset.sum_add_distrib]
  rw [hsplit,M.Zk hγm γ' (u t) (v t)]
  ring
end qt
section GeodesicFlow
variable {n:ℕ}
abbrev I01:=Set.Icc (0:ℝ) 1
abbrev wX (n:ℕ):=I01 →ᵇ Euc n
abbrev q4 (n:ℕ):=I01 →ᵇ (Euc n × Euc n)
def qN (t:ℝ):I01:=Set.projIcc 0 1 zero_le_one t
lemma wJ:Continuous qN :=
  continuous_projIcc (h:=zero_le_one)
def qU (f:wX n) (t:ℝ):Euc n :=
  ∫ s in (0:ℝ)..t,f (qN s)
lemma zX (f:wX n) (t:ℝ) :
    HasDerivAt (qU f) (f (qN t)) t:=by
  have hc:Continuous (fun s:ℝ => f (qN s)):=f.continuous.comp wJ
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
def zf:wX n →L[ℝ] wX n :=
  LinearMap.mkContinuous
    { toFun:=fun f =>
        mkOfCompact ⟨fun t => qU f t.1,
          (continuous_iff_continuousAt.mpr fun s => (zX f s).continuousAt).comp
            continuous_subtype_val⟩
      map_add':=fun f g => BoundedContinuousFunction.ext fun t => by
        have hf:Continuous (fun s:ℝ => f (qN s)):=f.continuous.comp wJ
        have hg:Continuous (fun s:ℝ => g (qN s)):=g.continuous.comp wJ
        exact intervalIntegral.integral_add (hf.intervalIntegrable 0 t.1) (hg.intervalIntegrable 0 t.1)
      map_smul':=fun c f => BoundedContinuousFunction.ext fun t => by
        exact intervalIntegral.integral_smul c (fun s:ℝ => f (qN s)) }
    1 (fun f => by
      change ‖mkOfCompact (⟨fun t:I01 => qU f t.1,_⟩:C(I01,Euc n))‖≤ 1 * ‖f‖
      rw [one_mul,BoundedContinuousFunction.norm_le (norm_nonneg f)]
      intro t
      have hle:∀ s∈Set.uIoc (0:ℝ) t.1,‖f (qN s)‖≤‖f‖ :=
        fun s _ => BoundedContinuousFunction.norm_coe_le_norm f (qN s)
      have h1:=intervalIntegral.norm_integral_le_of_norm_le_const hle
      have h2:|t.1 - 0|≤ 1:=by
        rw [sub_zero,abs_of_nonneg t.2.1]; exact t.2.2
      calc ‖qU f t.1‖≤‖f‖ * |t.1 - 0|:=h1
        _≤‖f‖ * 1:=mul_le_mul_of_nonneg_left h2 (norm_nonneg f)
        _ = ‖f‖:=mul_one _)
def k4:q4 n →L[ℝ] wX n :=
  LinearMap.mkContinuous
    { toFun:=fun z => mkOfCompact ⟨fun t => (z t).1,continuous_fst.comp z.continuous⟩
      map_add':=fun _ _ => BoundedContinuousFunction.ext fun _ => rfl
      map_smul':=fun _ _ => BoundedContinuousFunction.ext fun _ => rfl }
    1 (fun z => by
      change ‖mkOfCompact (⟨fun t:I01 => (z t).1,_⟩:C(I01,Euc n))‖≤ 1 * ‖z‖
      rw [one_mul,BoundedContinuousFunction.norm_le (norm_nonneg z)]
      intro t
      exact (norm_fst_le (z t)).trans (BoundedContinuousFunction.norm_coe_le_norm z t))
def qB:q4 n →L[ℝ] wX n :=
  LinearMap.mkContinuous
    { toFun:=fun z => mkOfCompact ⟨fun t => (z t).2,continuous_snd.comp z.continuous⟩
      map_add':=fun _ _ => BoundedContinuousFunction.ext fun _ => rfl
      map_smul':=fun _ _ => BoundedContinuousFunction.ext fun _ => rfl }
    1 (fun z => by
      change ‖mkOfCompact (⟨fun t:I01 => (z t).2,_⟩:C(I01,Euc n))‖≤ 1 * ‖z‖
      rw [one_mul,BoundedContinuousFunction.norm_le (norm_nonneg z)]
      intro t
      exact (norm_snd_le (z t)).trans (BoundedContinuousFunction.norm_coe_le_norm z t))
def vB:wX n × wX n →L[ℝ] q4 n :=
  LinearMap.mkContinuous
    { toFun:=fun p => mkOfCompact ⟨fun t => (p.1 t,p.2 t),p.1.continuous.prodMk p.2.continuous⟩
      map_add':=fun _ _ => BoundedContinuousFunction.ext fun _ => rfl
      map_smul':=fun _ _ => BoundedContinuousFunction.ext fun _ => rfl }
    1 (fun p => by
      change ‖mkOfCompact (⟨fun t:I01 => (p.1 t,p.2 t),_⟩:C(I01,Euc n × Euc n))‖≤ 1 * ‖p‖
      rw [one_mul,BoundedContinuousFunction.norm_le (norm_nonneg p)]
      intro t
      exact max_le ((BoundedContinuousFunction.norm_coe_le_norm p.1 t).trans (le_max_left _ _))
        ((BoundedContinuousFunction.norm_coe_le_norm p.2 t).trans (le_max_right _ _)))
def qg:Euc n × Euc n →L[ℝ] q4 n :=
  LinearMap.mkContinuous
    { toFun:=fun p => BoundedContinuousFunction.const I01 p
      map_add':=fun _ _ => BoundedContinuousFunction.ext fun _ => rfl
      map_smul':=fun _ _ => BoundedContinuousFunction.ext fun _ => rfl }
    1 (fun p => by
      change ‖BoundedContinuousFunction.const I01 p‖≤ 1 * ‖p‖
      rw [one_mul,BoundedContinuousFunction.norm_le (norm_nonneg p)]
      intro _; exact le_rfl)
def vi (t:I01):q4 n →L[ℝ] Euc n × Euc n :=
  LinearMap.mkContinuous
    { toFun:=fun z => z t
      map_add':=fun _ _ => rfl
      map_smul':=fun _ _ => rfl }
    1 (fun z => by rw [one_mul]; exact BoundedContinuousFunction.norm_coe_le_norm z t)
def qQ:q4 n ≃L[ℝ] q4 n :=
  { toLinearEquiv :=
      { toFun:=fun h => vB (k4 h - zf (qB h),qB h)
        invFun:=fun h => vB (k4 h + zf (qB h),qB h)
        map_add':=fun h₁ h₂ => BoundedContinuousFunction.ext fun t => by
          apply Prod.ext
          · change (h₁ t).1 + (h₂ t).1 - zf (qB h₁ + qB h₂) t =
              ((h₁ t).1 - zf (qB h₁) t) + ((h₂ t).1 - zf (qB h₂) t)
            rw [map_add]; simp only [BoundedContinuousFunction.coe_add,Pi.add_apply]; abel
          · rfl
        map_smul':=fun c h => BoundedContinuousFunction.ext fun t => by
          apply Prod.ext
          · change c • (h t).1 - zf (c • qB h) t = c • ((h t).1 - zf (qB h) t)
            rw [map_smul]; simp only [BoundedContinuousFunction.coe_smul,smul_sub]
          · rfl
        left_inv:=fun h => BoundedContinuousFunction.ext fun t => by
          apply Prod.ext
          · change (h t).1 - zf (qB h) t + zf (qB h) t = (h t).1
            abel
          · rfl
        right_inv:=fun h => BoundedContinuousFunction.ext fun t => by
          apply Prod.ext
          · change (h t).1 + zf (qB h) t - zf (qB h) t = (h t).1
            abel
          · rfl }
    continuous_toFun :=
      (vB.comp ((k4 - zf.comp qB).prod qB)).continuous
    continuous_invFun :=
      (vB.comp ((k4 + zf.comp qB).prod qB)).continuous }
namespace qt
variable (M:qt n)
def zN (x:Euc n × Euc n):Euc n:=M.ze x.1 x.2 x.2
lemma wS:ContDiffOn ℝ 2 M.zN (ball M.a₀ M.r₁ ×ˢ univ):=by
  have hpi:ContDiffOn ℝ 2 (fun x:Euc n × Euc n =>
      fun l:Fin n => ∑ i,∑ j,M.Γ x.1 l i j * x.2.ofLp i * x.2.ofLp j) (ball M.a₀ M.r₁ ×ˢ univ):=by
    rw [contDiffOn_pi]
    intro l
    refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
    have hΓ:ContDiffOn ℝ 2 (fun x:Euc n × Euc n => M.Γ x.1 l i j) (ball M.a₀ M.r₁ ×ˢ univ) :=
      (M.vF l i j).comp contDiffOn_fst (fun x hx => hx.1)
    have hvi:ContDiffOn ℝ 2 (fun x:Euc n × Euc n => x.2.ofLp i) (ball M.a₀ M.r₁ ×ˢ univ):=by
      let piL:Euc n →L[ℝ] ℝ:=EuclideanSpace.proj i
      exact (piL.contDiff.comp contDiff_snd).contDiffOn
    have hvj:ContDiffOn ℝ 2 (fun x:Euc n × Euc n => x.2.ofLp j) (ball M.a₀ M.r₁ ×ˢ univ):=by
      let pjL:Euc n →L[ℝ] ℝ:=EuclideanSpace.proj j
      exact (pjL.contDiff.comp contDiff_snd).contDiffOn
    exact (hΓ.mul hvi).mul hvj
  exact ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.contDiff).comp_contDiffOn hpi
def z4 (x:Euc n × Euc n):(Euc n × Euc n) →L[ℝ] Euc n :=
  fderiv ℝ M.zN x
lemma kt:ContinuousOn M.z4 (ball M.a₀ M.r₁ ×ˢ univ):=by
  have hopen:IsOpen (ball M.a₀ M.r₁ ×ˢ (univ:Set (Euc n))):=isOpen_ball.prod isOpen_univ
  have hfd:ContDiffOn ℝ 1 (fun x => fderivWithin ℝ M.zN (ball M.a₀ M.r₁ ×ˢ univ) x)
      (ball M.a₀ M.r₁ ×ˢ univ) :=
    M.wS.fderivWithin hopen.uniqueDiffOn (by norm_num)
  have hcongr:ContDiffOn ℝ 1 M.z4 (ball M.a₀ M.r₁ ×ˢ univ) :=
    hfd.congr fun x hx => (fderivWithin_of_isOpen hopen hx).symm
  exact hcongr.continuousOn
lemma Zl (p:Euc n) (hp:p∈ball M.a₀ M.r₁) :
    M.z4 (p,0) = 0:=by
  have hdist:0 < M.r₁ - dist p M.a₀:=sub_pos.mpr hp
  set ρ : ℝ := (M.r₁ - dist p M.a₀) / 2 with hρ_def
  have hρ:0 < ρ:=half_pos hdist
  have hKsub:closedBall p ρ⊆ball M.a₀ M.r₁:=fun y hy => by
    show dist y M.a₀ < M.r₁
    have h1:dist y p≤ ρ:=hy
    linarith [dist_triangle y p M.a₀,hρ_def]
  have hΓ_bd:∀ l i j:Fin n,∃ C ≥ 0,∀ y∈closedBall p ρ,|M.Γ y l i j|≤ C:=by
    intro l i j
    have hc:ContinuousOn (fun y => |M.Γ y l i j|) (closedBall p ρ) :=
      continuous_abs.comp_continuousOn ((M.vF l i j).continuousOn.mono hKsub)
    obtain ⟨y₀,_,hmax⟩:=(isCompact_closedBall p ρ).exists_isMaxOn ⟨p,mem_closedBall_self hρ.le⟩ hc
    exact ⟨|M.Γ y₀ l i j|,abs_nonneg _,fun y hy => hmax hy⟩
  choose CΓ hCΓ_nn hCΓ_bd using hΓ_bd
  let K:ℝ:=∑ l:Fin n,∑ i:Fin n,∑ j:Fin n,CΓ l i j
  have hK_nn:0≤ K :=
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hCΓ_nn l i j
  have hquad_le:∀ y∈closedBall p ρ,∀ w:Euc n,‖M.zN (y,w)‖≤ K * ‖w‖ ^ 2:=by
    intro y hy w
    have hcoord:∀ l:Fin n,|(M.zN (y,w)).ofLp l|≤(∑ i,∑ j,CΓ l i j) * ‖w‖ ^ 2:=by
      intro l
      change |∑ i,∑ j,M.Γ y l i j * w.ofLp i * w.ofLp j|≤ _
      calc |∑ i,∑ j,M.Γ y l i j * w.ofLp i * w.ofLp j|
          ≤ ∑ i,|∑ j,M.Γ y l i j * w.ofLp i * w.ofLp j|:=Finset.abs_sum_le_sum_abs _ _
        _≤∑ i,∑ j,|M.Γ y l i j * w.ofLp i * w.ofLp j| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _≤∑ i,∑ j,CΓ l i j * ‖w‖ ^ 2:=by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul,abs_mul,sq]
            have hwi:|w.ofLp i|≤‖w‖:=by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i
            have hwj:|w.ofLp j|≤‖w‖:=by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j
            have h1:=mul_le_mul (hCΓ_bd l i j y hy) hwi (abs_nonneg _) (hCΓ_nn l i j)
            have h2:=mul_le_mul h1 hwj (abs_nonneg _) (mul_nonneg (hCΓ_nn l i j) (norm_nonneg _))
            linarith
        _ = (∑ i,∑ j,CΓ l i j) * ‖w‖ ^ 2:=by simp only [Finset.sum_mul]
    have hvec_exp:M.zN (y,w) = ∑ l:Fin n,(M.zN (y,w)).ofLp l•e l:=by
      ext m; simp [e,Pi.single_apply]
    calc ‖M.zN (y,w)‖
        = ‖∑ l:Fin n,(M.zN (y,w)).ofLp l•e l‖:=congrArg norm hvec_exp
      _≤∑ l:Fin n,‖(M.zN (y,w)).ofLp l•e l‖:=norm_sum_le _ _
      _ = ∑ l:Fin n,|(M.zN (y,w)).ofLp l|:=by simp [e,norm_smul]
      _≤∑ l:Fin n,(∑ i,∑ j,CΓ l i j) * ‖w‖ ^ 2:=Finset.sum_le_sum fun l _ => hcoord l
      _ = K * ‖w‖ ^ 2:=by simp only [K,Finset.sum_mul]
  have hfd0:HasFDerivAt M.zN (0:(Euc n × Euc n) →L[ℝ] Euc n) (p,0):=by
    rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
    intro c hc
    let δ:ℝ:=min ρ (c / (K + 1))
    have hδ:0 < δ:=lt_min hρ (div_pos hc (by linarith))
    filter_upwards [ball_mem_nhds (p,(0 : Euc n)) hδ] with x hx
    have hx1:x.1∈closedBall p ρ:=by
      have h1:dist x.1 p≤ dist x (p,(0:Euc n)):=by
        simpa [dist_eq_norm] using norm_fst_le (x - (p,(0:Euc n)))
      exact h1.trans (hx.le.trans (min_le_left _ _))
    have hx2:‖x.2‖≤‖x - (p,(0:Euc n))‖:=by
      simpa using norm_snd_le (x - (p,(0:Euc n)))
    have hx_norm:‖x - (p,(0:Euc n))‖≤ c / (K + 1):=by
      simpa [dist_eq_norm] using hx.le.trans (min_le_right _ _)
    have hq0:M.zN (p,0) = 0:=by ext l; simp [zN,ze]
    rw [hq0,sub_zero,zero_apply,sub_zero]
    calc ‖M.zN x‖
        ≤ K * ‖x.2‖ ^ 2:=hquad_le x.1 hx1 x.2
      _≤ K * ‖x - (p,(0:Euc n))‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx2 2) hK_nn
      _ = (K * ‖x - (p,(0:Euc n))‖) * ‖x - (p,(0:Euc n))‖:=by ring
      _≤ c * ‖x - (p,(0:Euc n))‖:=by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc K * ‖x - (p,(0:Euc n))‖
              ≤ K * (c / (K + 1)):=mul_le_mul_of_nonneg_left hx_norm hK_nn
            _≤(K + 1) * (c / (K + 1)):=mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hc.le (by linarith))
            _ = c:=mul_div_cancel₀ c (by linarith)
  exact hfd0.fderiv
def U_V:Set (q4 n):={z | ∀ t:I01,(z t).1∈ball M.a₀ M.r₁}
lemma ZH:IsOpen M.U_V:=by
  rw [Metric.isOpen_iff]
  intro z hz
  have hcomp:IsCompact (Set.univ:Set I01):=isCompact_univ
  have hcont:ContinuousOn (fun t:I01 => M.r₁ - dist (z t).1 M.a₀) univ :=
    (continuous_const.sub ((continuous_fst.comp z.continuous).dist continuous_const)).continuousOn
  obtain ⟨t₀,_,ht₀⟩:=hcomp.exists_isMinOn ⟨⟨0,left_mem_Icc.mpr zero_le_one⟩,trivial⟩ hcont
  have hpos:0 < M.r₁ - dist (z t₀).1 M.a₀:=sub_pos.mpr (hz t₀)
  refine ⟨M.r₁ - dist (z t₀).1 M.a₀,hpos,fun w hw t => ?_⟩
  have h1:dist (w t).1 (z t).1 < M.r₁ - dist (z t₀).1 M.a₀ :=
    calc dist (w t).1 (z t).1≤ dist (w t) (z t):=by
            simpa [dist_eq_norm] using norm_fst_le (w t - z t)
      _≤ dist w z:=BoundedContinuousFunction.dist_coe_le_dist t
      _ < M.r₁ - dist (z t₀).1 M.a₀:=hw
  have h2:M.r₁ - dist (z t₀).1 M.a₀≤ M.r₁ - dist (z t).1 M.a₀:=ht₀ trivial
  have htri:dist (w t).1 M.a₀≤ dist (w t).1 (z t).1 + dist (z t).1 M.a₀:=dist_triangle _ _ _
  show dist (w t).1 M.a₀ < M.r₁
  linarith
def zv (z:q4 n):wX n :=
  if h:Continuous (fun t:I01 => M.zN (z t)) then mkOfCompact ⟨_,h⟩ else 0
lemma wj {z:q4 n} (hz:z∈M.U_V) (t:I01) :
    M.zv z t = M.zN (z t):=by
  have hc:Continuous (fun s:I01 => M.zN (z s)) :=
    M.wS.continuousOn.comp_continuous z.continuous fun s => ⟨hz s,trivial⟩
  simp [zv,hc]
def qZ (z:q4 n):q4 n →L[ℝ] wX n :=
  if h:Continuous (fun t:I01 => M.z4 (z t)) then
    let C:ℝ:=‖mkOfCompact (⟨fun t:I01 => M.z4 (z t),h⟩:C(I01,(Euc n × Euc n) →L[ℝ] Euc n))‖
    LinearMap.mkContinuous
      { toFun:=fun u =>
          mkOfCompact ⟨fun t => M.z4 (z t) (u t),h.clm_apply u.continuous⟩
        map_add':=fun u₁ u₂ => BoundedContinuousFunction.ext fun t => map_add (M.z4 (z t)) (u₁ t) (u₂ t)
        map_smul':=fun c u => BoundedContinuousFunction.ext fun t => map_smul (M.z4 (z t)) c (u t) }
      C (fun u => by
        change ‖mkOfCompact (⟨fun t:I01 => M.z4 (z t) (u t),_⟩:C(I01,Euc n))‖≤ C * ‖u‖
        have hC0:0≤ C:=norm_nonneg (mkOfCompact (⟨fun s:I01 => M.z4 (z s),h⟩:C(I01,_)))
        refine (BoundedContinuousFunction.norm_le (mul_nonneg hC0 (norm_nonneg u))).mpr ?_
        intro t
        have h1:‖M.z4 (z t)‖≤ C :=
          BoundedContinuousFunction.norm_coe_le_norm
            (mkOfCompact (⟨fun s:I01 => M.z4 (z s),h⟩:C(I01,_))) t
        calc ‖M.z4 (z t) (u t)‖≤‖M.z4 (z t)‖ * ‖u t‖:=ContinuousLinearMap.le_opNorm _ _
          _≤ C * ‖u‖:=mul_le_mul h1 (BoundedContinuousFunction.norm_coe_le_norm u t) (norm_nonneg _) hC0)
  else 0
lemma j0 {z:q4 n} (hz:z∈M.U_V) (u:q4 n) (t:I01) :
    M.qZ z u t = M.z4 (z t) (u t):=by
  have hc:Continuous (fun s:I01 => M.z4 (z s)) :=
    M.kt.comp_continuous z.continuous fun s => ⟨hz s,trivial⟩
  simp [qZ,hc]
private lemma jL {z:q4 n} (hz:z∈M.U_V) :
    ∃ ρ > 0,∃ R > 0,
      let K:Set (Euc n × Euc n):=closedBall M.a₀ (M.r₁ - ρ) ×ˢ closedBall 0 (R + ρ)
      IsCompact K∧K⊆ball M.a₀ M.r₁ ×ˢ univ∧∀ t:I01,closedBall (z t) ρ⊆K:=by
  have hcomp:IsCompact (Set.univ:Set I01):=isCompact_univ
  have hcont1:ContinuousOn (fun t:I01 => M.r₁ - dist (z t).1 M.a₀) univ :=
    (continuous_const.sub ((continuous_fst.comp z.continuous).dist continuous_const)).continuousOn
  obtain ⟨t₀,_,ht₀⟩:=hcomp.exists_isMinOn ⟨⟨0,left_mem_Icc.mpr zero_le_one⟩,trivial⟩ hcont1
  set ρ : ℝ := (M.r₁ - dist (z t₀).1 M.a₀) / 3 with hρ_def
  have hρ:0 < ρ:=by
    have hpos:0 < M.r₁ - dist (z t₀).1 M.a₀:=sub_pos.mpr (hz t₀)
    linarith [hρ_def]
  set R : ℝ := ‖z‖ + 1 with hR_def
  have hR:0 < R:=by linarith [norm_nonneg z,hR_def]
  refine ⟨ρ,hρ,R,hR,(isCompact_closedBall _ _).prod (isCompact_closedBall _ _),?_,?_⟩
  · rintro ⟨x,y⟩ ⟨hx,_⟩
    refine ⟨?_,trivial⟩
    have hx':dist x M.a₀≤ M.r₁ - ρ:=hx
    show dist x M.a₀ < M.r₁
    linarith
  · intro t ⟨x,y⟩ hxy
    have hxy':dist (x,y) (z t)≤ ρ:=hxy
    have hx1:dist x (z t).1≤ ρ :=
      (by simpa [dist_eq_norm] using norm_fst_le ((x,y) - z t):dist x (z t).1≤ dist (x,y) (z t)).trans hxy'
    have hy1:dist y (z t).2≤ ρ :=
      (by simpa [dist_eq_norm] using norm_snd_le ((x,y) - z t):dist y (z t).2≤ dist (x,y) (z t)).trans hxy'
    refine ⟨?_,?_⟩
    · show dist x M.a₀ ≤ M.r₁ - ρ
      have hmin:M.r₁ - dist (z t₀).1 M.a₀≤ M.r₁ - dist (z t).1 M.a₀:=ht₀ trivial
      have htri:=dist_triangle x (z t).1 M.a₀
      linarith
    · show dist y 0 ≤ R + ρ
      have hz2:dist (z t).2 0≤ R:=by
        rw [dist_zero_right]
        exact ((norm_snd_le (z t)).trans (BoundedContinuousFunction.norm_coe_le_norm z t)).trans (by linarith)
      linarith [dist_triangle y (z t).2 0]
lemma yu {z:q4 n} (hz:z∈M.U_V) :
    HasStrictFDerivAt M.zv (M.qZ z) z:=by
  rw [hasStrictFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨ρ,hρ,R,_,hKcomp,hKsub,hKball⟩:=M.jL hz
  let K:Set (Euc n × Euc n):=closedBall M.a₀ (M.r₁ - ρ) ×ˢ closedBall 0 (R + ρ)
  have huc:UniformContinuousOn M.z4 K :=
    hKcomp.uniformContinuousOn_of_continuous (M.kt.mono hKsub)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₁,hδ₁,hδ₁_spec⟩:=huc ε hε
  let δ:ℝ:=min ρ δ₁
  have hδ:0 < δ:=lt_min hρ hδ₁
  have hmem:(ball z δ ×ˢ ball z δ)∈𝓝 (z,z) :=
    (isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hδ,mem_ball_self hδ⟩
  filter_upwards [hmem] with ⟨z₁,z₂⟩ ⟨hz₁,hz₂⟩
  have hz₁U:z₁∈M.U_V:=fun t => by
    have h1:z₁ t∈closedBall (z t) ρ :=
      mem_closedBall.mpr ((BoundedContinuousFunction.dist_coe_le_dist t).trans (hz₁.le.trans (min_le_left _ _)))
    exact (hKsub (hKball t h1)).1
  have hz₂U:z₂∈M.U_V:=fun t => by
    have h2:z₂ t∈closedBall (z t) ρ :=
      mem_closedBall.mpr ((BoundedContinuousFunction.dist_coe_le_dist t).trans (hz₂.le.trans (min_le_left _ _)))
    exact (hKsub (hKball t h2)).1
  rw [BoundedContinuousFunction.norm_le (mul_nonneg hε.le (norm_nonneg _))]
  intro t
  simp only [BoundedContinuousFunction.coe_sub,Pi.sub_apply,M.wj hz₁U,M.wj hz₂U,
    M.j0 hz]
  let g:(Euc n × Euc n) → Euc n:=fun x => M.zN x - M.z4 (z t) x
  have hopen:IsOpen (ball M.a₀ M.r₁ ×ˢ (univ:Set (Euc n))):=isOpen_ball.prod isOpen_univ
  have hg_deriv:∀ x∈ball (z t) δ,HasFDerivWithinAt g (M.z4 x - M.z4 (z t)) (ball (z t) δ) x:=by
    intro x hx
    have hxK:x∈K:=hKball t (mem_closedBall.mpr (hx.le.trans (min_le_left _ _)))
    have hq:HasFDerivAt M.zN (M.z4 x) x :=
      ((M.wS.contDiffAt (hopen.mem_nhds (hKsub hxK))).differentiableAt (by decide)).hasFDerivAt
    exact (hq.sub (M.z4 (z t)).hasFDerivAt).hasFDerivWithinAt
  have hg_bound:∀ x∈ball (z t) δ,‖M.z4 x - M.z4 (z t)‖≤ ε:=by
    intro x hx
    have hxK:x∈K:=hKball t (mem_closedBall.mpr (hx.le.trans (min_le_left _ _)))
    have hzK:z t∈K:=hKball t (mem_closedBall_self hρ.le)
    have hd:dist x (z t) < δ₁:=lt_of_lt_of_le hx (min_le_right _ _)
    simpa [dist_eq_norm] using (hδ₁_spec x hxK (z t) hzK hd).le
  have hz₁t:z₁ t∈ball (z t) δ:=(BoundedContinuousFunction.dist_coe_le_dist t).trans_lt hz₁
  have hz₂t:z₂ t∈ball (z t) δ:=(BoundedContinuousFunction.dist_coe_le_dist t).trans_lt hz₂
  have hmvt:=(convex_ball (z t) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le hg_deriv hg_bound hz₂t hz₁t
  have hge:g (z₁ t) - g (z₂ t) = M.zN (z₁ t) - M.zN (z₂ t) - M.z4 (z t) (z₁ t - z₂ t):=by
    simp only [g,map_sub]; abel
  rw [hge] at hmvt
  calc ‖M.zN (z₁ t) - M.zN (z₂ t) - M.z4 (z t) ((z₁ - z₂) t)‖
      ≤ ε * ‖z₁ t - z₂ t‖:=hmvt
    _≤ ε * ‖z₁ - z₂‖:=mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm (z₁ - z₂) t) hε.le
lemma jt {z:q4 n} (hz:z∈M.U_V) {ε:ℝ} (hε:0 < ε) :
    ∃ δ > 0,∀ w∈M.U_V,dist w z < δ → ‖M.qZ w - M.qZ z‖ < ε:=by
  obtain ⟨ρ,hρ,R,_,hKcomp,hKsub,hKball⟩:=M.jL hz
  let K:Set (Euc n × Euc n):=closedBall M.a₀ (M.r₁ - ρ) ×ˢ closedBall 0 (R + ρ)
  have huc:UniformContinuousOn M.z4 K :=
    hKcomp.uniformContinuousOn_of_continuous (M.kt.mono hKsub)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₁,hδ₁,hδ₁_spec⟩:=huc (ε / 2) (half_pos hε)
  refine ⟨min ρ δ₁,lt_min hρ hδ₁,fun w hw hwd => ?_⟩
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun u => ?_) (half_lt_self hε)
  refine (BoundedContinuousFunction.norm_le (mul_nonneg (half_pos hε).le (norm_nonneg u))).mpr ?_
  intro t
  simp only [_root_.sub_apply,BoundedContinuousFunction.coe_sub,Pi.sub_apply,
    M.j0 hw,M.j0 hz]
  have hwt:dist (w t) (z t) < δ₁:=(BoundedContinuousFunction.dist_coe_le_dist t).trans_lt (lt_of_lt_of_le hwd (min_le_right _ _))
  have hwK:w t∈K:=hKball t (mem_closedBall.mpr ((BoundedContinuousFunction.dist_coe_le_dist t).trans (hwd.le.trans (min_le_left _ _))))
  have hzK:z t∈K:=hKball t (mem_closedBall_self hρ.le)
  have hd:‖M.z4 (w t) - M.z4 (z t)‖≤ ε / 2:=by
    simpa [dist_eq_norm] using (hδ₁_spec (w t) hwK (z t) hzK hwt).le
  calc ‖M.z4 (w t) (u t) - M.z4 (z t) (u t)‖
      = ‖(M.z4 (w t) - M.z4 (z t)) (u t)‖:=rfl
    _≤‖M.z4 (w t) - M.z4 (z t)‖ * ‖u t‖:=ContinuousLinearMap.le_opNorm _ _
    _≤(ε / 2) * ‖u‖:=mul_le_mul hd (BoundedContinuousFunction.norm_coe_le_norm u t) (norm_nonneg _) (half_pos hε).le
def psi (z:q4 n):q4 n :=
  vB (k4 z - zf (qB z),qB z + zf (M.zv z))
def z3 (z:q4 n):q4 n →L[ℝ] q4 n :=
  vB.comp ((k4 - zf.comp qB).prod (qB + zf.comp (M.qZ z)))
lemma ja {z:q4 n} (hz:z∈M.U_V) :
    HasStrictFDerivAt M.psi (M.z3 z) z:=by
  have h1:HasStrictFDerivAt (fun w => k4 w - zf (qB w)) (k4 - zf.comp qB) z :=
    (k4 - zf.comp qB).hasStrictFDerivAt
  have h2:HasStrictFDerivAt (fun w => qB w + zf (M.zv w))
      (qB + zf.comp (M.qZ z)) z :=
    qB.hasStrictFDerivAt.add (zf.hasStrictFDerivAt.comp z (M.yu hz))
  exact vB.hasStrictFDerivAt.comp z (h1.prodMk h2)
def qH:q4 n:=qg (M.a₀,0)
lemma ke:M.qH∈M.U_V:=fun _ => mem_ball_self M.hr₁
lemma kE:M.z3 M.qH = (qQ (n:=n):q4 n →L[ℝ] q4 n):=by
  have hd0:M.qZ M.qH = 0:=by
    ext u s l
    have h1:M.qZ M.qH u s = M.z4 (M.qH s) (u s):=M.j0 M.ke u s
    have h2:M.qH s = (M.a₀,0):=rfl
    rw [h1,h2,M.Zl M.a₀ (mem_ball_self M.hr₁)]
    rfl
  apply ContinuousLinearMap.ext
  intro h
  apply BoundedContinuousFunction.ext
  intro t
  apply Prod.ext
  · rfl
  · change (h t).2 + zf (M.qZ M.qH h) t = (h t).2
    rw [hd0]; simp
lemma yv {w z:q4 n} :
    ‖M.z3 w - M.z3 z‖≤‖M.qZ w - M.qZ z‖:=by
  have hnonneg:0≤‖M.qZ w - M.qZ z‖:=ContinuousLinearMap.opNorm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ hnonneg fun h => ?_
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hnonneg (norm_nonneg h))).mpr fun t => ?_
  have h1:((M.z3 w - M.z3 z) h t).1 = 0:=by
    change ((h t).1 - zf (qB h) t) - ((h t).1 - zf (qB h) t) = 0
    exact sub_self _
  have h2:((M.z3 w - M.z3 z) h t).2 = zf ((M.qZ w - M.qZ z) h) t:=by
    change ((h t).2 + zf (M.qZ w h) t) - ((h t).2 + zf (M.qZ z h) t) = _
    rw [_root_.sub_apply,map_sub]
    simp only [BoundedContinuousFunction.coe_sub,Pi.sub_apply]
    abel
  have hnorm2:‖zf ((M.qZ w - M.qZ z) h) t‖≤‖M.qZ w - M.qZ z‖ * ‖h‖:=by
    calc ‖zf ((M.qZ w - M.qZ z) h) t‖
        ≤ ‖zf ((M.qZ w - M.qZ z) h)‖:=BoundedContinuousFunction.norm_coe_le_norm _ t
      _≤‖zf (n:=n)‖ * ‖(M.qZ w - M.qZ z) h‖:=ContinuousLinearMap.le_opNorm _ _
      _≤ 1 * (‖M.qZ w - M.qZ z‖ * ‖h‖):=by
          have hint:‖zf (n:=n)‖≤ 1:=by
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
            rw [one_mul]
            refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun s => ?_
            have hle:∀ u∈Set.uIoc (0:ℝ) s.1,‖f (qN u)‖≤‖f‖ :=
              fun u _ => BoundedContinuousFunction.norm_coe_le_norm f (qN u)
            calc ‖qU f s.1‖≤‖f‖ * |s.1 - 0|:=intervalIntegral.norm_integral_le_of_norm_le_const hle
              _≤‖f‖ * 1:=mul_le_mul_of_nonneg_left (by rw [sub_zero,abs_of_nonneg s.2.1]; exact s.2.2) (norm_nonneg f)
              _ = ‖f‖:=mul_one _
          exact mul_le_mul hint (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) zero_le_one
      _ = ‖M.qZ w - M.qZ z‖ * ‖h‖:=one_mul _
  exact max_le (by rw [h1,norm_zero]; positivity) (by rw [h2]; exact hnorm2)
lemma j5:M.psi M.qH = M.qH:=by
  apply BoundedContinuousFunction.ext
  intro t
  have hq:M.zv M.qH = 0:=by
    apply BoundedContinuousFunction.ext
    intro s
    rw [M.wj M.ke]
    ext l
    simp [zN,ze,qH,qg]
  apply Prod.ext
  · change M.a₀ - qU (qB M.qH) t.1 = M.a₀
    have h0:qU (qB M.qH) t.1 = 0:=by
      simp [qU,qB,qH,qg]
    rw [h0,sub_zero]
  · change (0 : Euc n) + zf (M.zv M.qH) t = 0
    rw [hq]; simp
lemma qV :
    HasStrictFDerivAt M.psi (qQ (n:=n):q4 n →L[ℝ] q4 n) M.qH:=by
  rw [← M.kE]; exact M.ja M.ke
def qh:OpenPartialHomeomorph (q4 n) (q4 n) :=
  M.qV.toOpenPartialHomeomorph M.psi
def qm (p v:Euc n):q4 n :=
  M.qh.symm (qg (p,v))
def exp (p v:Euc n):Euc n :=
  (M.qm p v ⟨1,right_mem_Icc.mpr zero_le_one⟩).1
def wP (z:q4 n) (s:ℝ) (hs:s∈Icc (0:ℝ) 1):q4 n :=
  mkOfCompact ⟨fun t =>
    ((z ⟨s * t.1,⟨mul_nonneg hs.1 t.2.1,mul_le_one₀ hs.2 t.2.1 t.2.2⟩⟩).1,
     s•(z ⟨s * t.1,⟨mul_nonneg hs.1 t.2.1,mul_le_one₀ hs.2 t.2.1 t.2.2⟩⟩).2),
    by
      have hs_map:Continuous (fun t:I01 =>
          (⟨s * t.1,⟨mul_nonneg hs.1 t.2.1,mul_le_one₀ hs.2 t.2.1 t.2.2⟩⟩:I01)) :=
        Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
      exact (continuous_fst.comp (z.continuous.comp hs_map)).prodMk
        ((continuous_snd.comp (z.continuous.comp hs_map)).const_smul s)⟩
def kH (z:q4 n):q4 n :=
  mkOfCompact ⟨fun t =>
    ((z ⟨1 - t.1,⟨sub_nonneg.mpr t.2.2,sub_le_self 1 t.2.1⟩⟩).1,
     -(z ⟨1 - t.1,⟨sub_nonneg.mpr t.2.2,sub_le_self 1 t.2.1⟩⟩).2),
    by
      have hr_map:Continuous (fun t:I01 =>
          (⟨1 - t.1,⟨sub_nonneg.mpr t.2.2,sub_le_self 1 t.2.1⟩⟩:I01)) :=
        Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
      exact (continuous_fst.comp (z.continuous.comp hr_map)).prodMk
        ((continuous_snd.comp (z.continuous.comp hr_map)).neg)⟩
lemma xd :
    ∃ r_g > 0,
      ∀ p∈ball M.a₀ r_g,∀ v∈ball (0:Euc n) r_g,
        qg (p,v)∈M.qh.target ∧
        M.qm p v∈M.U_V ∧
        (∃ L:q4 n ≃L[ℝ] q4 n,
          (L:q4 n →L[ℝ] q4 n) = M.z3 (M.qm p v) ∧
          HasStrictFDerivAt M.qh.symm (L.symm:q4 n →L[ℝ] q4 n) (qg (p,v))) ∧
        (∀ s (hs:s∈Icc (0:ℝ) 1),wP (M.qm p v) s hs∈M.qh.source) ∧
        kH (M.qm p v)∈M.qh.source:=by
  have hz₀_src:M.qH∈M.qh.source:=M.qV.mem_toOpenPartialHomeomorph_source
  have hz₀_tgt:M.qH∈M.qh.target:=by
    rw [← M.j5]; exact M.qV.image_mem_toOpenPartialHomeomorph_target
  let L0inv:q4 n →L[ℝ] q4 n:=qQ (n:=n).symm
  have hL0inv_pos:0 < ‖L0inv‖ + 1:=by linarith [ContinuousLinearMap.opNorm_nonneg L0inv]
  let ε_u:ℝ:=(‖L0inv‖ + 1)⁻¹
  have hε_u:0 < ε_u:=inv_pos.mpr hL0inv_pos
  obtain ⟨δ_u,hδ_u,hδ_u_spec⟩:=M.jt M.ke hε_u
  obtain ⟨δ_src,hδ_src,hδ_src_sub⟩:=Metric.isOpen_iff.mp (M.qh.open_source.inter M.ZH) M.qH ⟨hz₀_src,M.ke⟩
  let δ:ℝ:=min δ_src δ_u
  have hδ:0 < δ:=lt_min hδ_src hδ_u
  have hδ_good:∀ z∈ball M.qH δ,z∈M.qh.source∧z∈M.U_V∧IsUnit (M.z3 z):=by
    intro z hz
    have h1:=hδ_src_sub (Metric.ball_subset_ball (min_le_left _ _) hz)
    have h2:dist z M.qH < δ_u:=lt_of_lt_of_le hz (min_le_right _ _)
    have hnorm:‖M.z3 z - M.z3 M.qH‖ < ε_u:=M.yv.trans_lt (hδ_u_spec z h1.2 h2)
    have hunit:IsUnit (M.z3 z):=by
      have hprod_lt:‖L0inv * (M.z3 M.qH - M.z3 z)‖ < 1:=by
        have hrev:‖M.z3 M.qH - M.z3 z‖ = ‖M.z3 z - M.z3 M.qH‖:=by
          rw [show M.z3 M.qH - M.z3 z = -(M.z3 z - M.z3 M.qH) by abel,
            ContinuousLinearMap.opNorm_neg]
        calc ‖L0inv * (M.z3 M.qH - M.z3 z)‖
            ≤ ‖L0inv‖ * ‖M.z3 M.qH - M.z3 z‖:=ContinuousLinearMap.opNorm_comp_le _ _
          _ = ‖L0inv‖ * ‖M.z3 z - M.z3 M.qH‖:=by rw [hrev]
          _≤‖L0inv‖ * ε_u:=mul_le_mul_of_nonneg_left hnorm.le (ContinuousLinearMap.opNorm_nonneg _)
          _ < (‖L0inv‖ + 1) * ε_u:=mul_lt_mul_of_pos_right (lt_add_one ‖L0inv‖) hε_u
          _ = 1:=mul_inv_cancel₀ hL0inv_pos.ne'
      have hu1:IsUnit (1 - L0inv * (M.z3 M.qH - M.z3 z)) :=
        (Units.oneSub (L0inv * (M.z3 M.qH - M.z3 z)) hprod_lt).isUnit
      have hL0inv_mul:L0inv * M.z3 M.qH = 1:=by
        rw [M.kE]; exact ContinuousLinearMap.ext fun h => qQ.symm_apply_apply h
      have heq1:1 - L0inv * (M.z3 M.qH - M.z3 z) = L0inv * M.z3 z:=by
        refine ContinuousLinearMap.ext fun h => ?_
        have h1':(L0inv * M.z3 M.qH) h = h:=congrArg (fun f:q4 n →L[ℝ] q4 n => f h) hL0inv_mul
        change h - L0inv (M.z3 M.qH h - M.z3 z h) = L0inv (M.z3 z h)
        rw [map_sub]
        have h2':L0inv (M.z3 M.qH h) = h:=h1'
        rw [h2']; abel
      rw [heq1] at hu1
      have hL0u:IsUnit (M.z3 M.qH):=by
        rw [M.kE]
        exact ⟨⟨(qQ (n:=n):q4 n →L[ℝ] q4 n),L0inv,
          ContinuousLinearMap.ext fun h => qQ.apply_symm_apply h,
          ContinuousLinearMap.ext fun h => qQ.symm_apply_apply h⟩,rfl⟩
      have heq2:M.z3 M.qH * (L0inv * M.z3 z) = M.z3 z:=by
        rw [← mul_assoc,show M.z3 M.qH * L0inv = 1 by
          rw [M.kE]; exact ContinuousLinearMap.ext fun h => qQ.apply_symm_apply h,one_mul]
      rw [← heq2]
      exact hL0u.mul hu1
    exact ⟨h1.1,h1.2,hunit⟩
  have hcont_symm:ContinuousAt M.qh.symm M.qH:=M.qh.continuousAt_symm hz₀_tgt
  have hsymm_z₀:M.qh.symm M.qH = M.qH:=by
    have h1:=M.qh.left_inv hz₀_src
    have h2:M.qh M.qH = M.qH:=by change M.psi M.qH = M.qH; exact M.j5
    rwa [h2] at h1
  have hpre:M.qh.target ∩ M.qh.symm ⁻¹' (ball M.qH (δ / 2))∈𝓝 M.qH :=
    Filter.inter_mem (M.qh.open_target.mem_nhds hz₀_tgt)
      (hcont_symm.preimage_mem_nhds (by rw [hsymm_z₀]; exact ball_mem_nhds _ (half_pos hδ)))
  have hpre2:qg ⁻¹' (M.qh.target ∩ M.qh.symm ⁻¹' (ball M.qH (δ / 2)))∈𝓝 (M.a₀,(0:Euc n)) :=
    qg.continuous.continuousAt.preimage_mem_nhds hpre
  obtain ⟨r_g,hr_g,hrg_sub⟩:=Metric.mem_nhds_iff.mp hpre2
  refine ⟨r_g,hr_g,fun p hp v hv => ?_⟩
  have hpv:(p,v)∈ball (M.a₀,(0:Euc n)) r_g:=by
    rw [Metric.mem_ball,Prod.dist_eq]; exact max_lt hp hv
  have hmem:=hrg_sub hpv
  have htgt:qg (p,v)∈M.qh.target:=hmem.1
  have hgeod_ball2:M.qm p v∈ball M.qH (δ / 2):=hmem.2
  have hgeod_ball:M.qm p v∈ball M.qH δ:=Metric.ball_subset_ball (half_le_self hδ.le) hgeod_ball2
  have hgeod_good:=hδ_good (M.qm p v) hgeod_ball
  refine ⟨htgt,hgeod_good.2.1,?_,?_,?_⟩
  · obtain ⟨u,hu⟩ := hgeod_good.2.2
    let L:q4 n ≃L[ℝ] q4 n :=
      { toLinearEquiv :=
          { toFun:=u.val
            invFun:=u.inv
            map_add':=map_add _
            map_smul':=map_smul _
            left_inv:=fun h => congrArg (fun f:q4 n →L[ℝ] q4 n => f h) u.inv_val
            right_inv:=fun h => congrArg (fun f:q4 n →L[ℝ] q4 n => f h) u.val_inv }
        continuous_toFun:=u.val.continuous
        continuous_invFun:=u.inv.continuous }
    have hL:(L:q4 n →L[ℝ] q4 n) = M.z3 (M.qm p v) :=
      ContinuousLinearMap.ext fun h => congrArg (fun f:q4 n →L[ℝ] q4 n => f h) hu
    refine ⟨L,hL,?_⟩
    have hfd:HasStrictFDerivAt M.psi (L:q4 n →L[ℝ] q4 n) (M.qm p v):=by
      rw [hL]; exact M.ja hgeod_good.2.1
    exact M.qh.hasStrictFDerivAt_symm htgt hfd
  · intro s hs
    apply (hδ_good _ _).1
    rw [Metric.mem_ball,dist_eq_norm]
    have hnorm:‖M.qm p v - M.qH‖ < δ / 2:=by simpa [dist_eq_norm] using hgeod_ball2
    refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hδ).le).mpr fun t => ?_) (half_lt_self hδ)
    let st:I01:=⟨s * t.1,⟨mul_nonneg hs.1 t.2.1,mul_le_one₀ hs.2 t.2.1 t.2.2⟩⟩
    have hst:‖M.qm p v st - M.qH st‖≤ δ / 2 :=
      ((BoundedContinuousFunction.norm_coe_le_norm (M.qm p v - M.qH) st).trans_lt hnorm).le
    have h1:‖(M.qm p v st).1 - M.a₀‖≤ δ / 2:=(norm_fst_le (M.qm p v st - M.qH st)).trans hst
    have h2:‖s•(M.qm p v st).2 - 0‖≤ δ / 2:=by
      rw [sub_zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
      calc s * ‖(M.qm p v st).2‖≤ 1 * ‖(M.qm p v st).2‖:=mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ = ‖(M.qm p v st).2 - 0‖:=by simp
        _≤ δ / 2:=(norm_snd_le (M.qm p v st - M.qH st)).trans hst
    exact max_le h1 h2
  · apply (hδ_good _ _).1
    rw [Metric.mem_ball,dist_eq_norm]
    have hnorm:‖M.qm p v - M.qH‖ < δ / 2:=by simpa [dist_eq_norm] using hgeod_ball2
    refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hδ).le).mpr fun t => ?_) (half_lt_self hδ)
    let rt:I01:=⟨1 - t.1,⟨sub_nonneg.mpr t.2.2,sub_le_self 1 t.2.1⟩⟩
    have hrt:‖M.qm p v rt - M.qH rt‖≤ δ / 2 :=
      ((BoundedContinuousFunction.norm_coe_le_norm (M.qm p v - M.qH) rt).trans_lt hnorm).le
    have h1:‖(M.qm p v rt).1 - M.a₀‖≤ δ / 2:=(norm_fst_le (M.qm p v rt - M.qH rt)).trans hrt
    have h2:‖-(M.qm p v rt).2 - 0‖≤ δ / 2:=by
      rw [sub_zero,norm_neg]
      simpa [qH,qg] using (norm_snd_le (M.qm p v rt - M.qH rt)).trans hrt
    exact max_le h1 h2
def qy (p v:Euc n) (t:ℝ):Euc n :=
  p + qU (qB (M.qm p v)) t
def qw (p v:Euc n) (t:ℝ):Euc n :=
  v - qU (M.zv (M.qm p v)) t
lemma z9 {p v:Euc n} (htgt:qg (p,v)∈M.qh.target) (t:I01) :
    (M.qm p v t).1 = M.qy p v t.1∧(M.qm p v t).2 = M.qw p v t.1:=by
  have hpsi:M.psi (M.qm p v) = qg (p,v):=M.qh.right_inv htgt
  have ht:=congrArg (fun z:q4 n => z t) hpsi
  have h1:(M.qm p v t).1 - qU (qB (M.qm p v)) t.1 = p:=congrArg Prod.fst ht
  have h2:(M.qm p v t).2 + qU (M.zv (M.qm p v)) t.1 = v:=congrArg Prod.snd ht
  exact ⟨by simp only [qy]; exact eq_add_of_sub_eq h1,
    by simp only [qw]; exact eq_sub_of_add_eq h2⟩
lemma zs (p v:Euc n):M.qy p v 0 = p:=by simp [qy,qU]
lemma kI (p v:Euc n):M.qw p v 0 = v:=by simp [qw,qU]
lemma kz {p v:Euc n} (htgt:qg (p,v)∈M.qh.target) :
    M.qy p v 1 = M.exp p v :=
  (M.z9 htgt ⟨1,right_mem_Icc.mpr zero_le_one⟩).1.symm
lemma qW {p v:Euc n} (htgt:qg (p,v)∈M.qh.target)
    {t:ℝ} (ht:t∈Icc (0:ℝ) 1) :
    HasDerivAt (M.qy p v) (M.qw p v t) t:=by
  have h:=(hasDerivAt_const t p).add (zX (qB (M.qm p v)) t)
  have hval:(0:Euc n) + qB (M.qm p v) (qN t) = M.qw p v t:=by
    rw [zero_add]
    have hproj:qN t = ⟨t,ht⟩:=Set.projIcc_of_mem zero_le_one ht
    rw [hproj]
    exact (M.z9 htgt ⟨t,ht⟩).2
  exact hval ▸ h
lemma w4 {p v:Euc n} (htgt:qg (p,v)∈M.qh.target)
    (hU:M.qm p v∈M.U_V) {t:ℝ} (ht:t∈Icc (0:ℝ) 1) :
    HasDerivAt (M.qw p v) (-M.ze (M.qy p v t) (M.qw p v t) (M.qw p v t)) t:=by
  have h:=(hasDerivAt_const t v).sub (zX (M.zv (M.qm p v)) t)
  have hval:(0:Euc n) - M.zv (M.qm p v) (qN t) =
      -M.ze (M.qy p v t) (M.qw p v t) (M.qw p v t):=by
    rw [zero_sub]
    have hproj:qN t = ⟨t,ht⟩:=Set.projIcc_of_mem zero_le_one ht
    rw [hproj,M.wj hU ⟨t,ht⟩]
    have he:=M.z9 htgt ⟨t,ht⟩
    simp only [zN,he.1,he.2]
  exact hval ▸ h
lemma w5 {p v:Euc n} (htgt:qg (p,v)∈M.qh.target)
    (hU:M.qm p v∈M.U_V) {t:ℝ} (ht:t∈Icc (0:ℝ) 1) :
    M.inner (M.qy p v t) (M.qw p v t) (M.qw p v t) = M.inner p v v:=by
  let f:ℝ → ℝ:=fun s => M.inner (M.qy p v s) (M.qw p v s) (M.qw p v s)
  have hderiv:∀ s∈uIcc (0:ℝ) t,HasDerivAt f 0 s:=by
    intro s hs
    have hs01:s∈Icc (0:ℝ) 1:=by
      rw [Set.uIcc_of_le ht.1] at hs; exact ⟨hs.1,hs.2.trans ht.2⟩
    have hγm:M.qy p v s∈ball M.a₀ M.r₁:=by
      rw [← (M.z9 htgt ⟨s,hs01⟩).1]; exact hU ⟨s,hs01⟩
    have h1:=M.j4 hγm (M.qW htgt hs01)
      (M.w4 htgt hU hs01) (M.w4 htgt hU hs01)
    have h0:M.inner (M.qy p v s)
        (-M.ze (M.qy p v s) (M.qw p v s) (M.qw p v s) +
          M.ze (M.qy p v s) (M.qw p v s) (M.qw p v s)) (M.qw p v s) +
        M.inner (M.qy p v s) (M.qw p v s)
        (-M.ze (M.qy p v s) (M.qw p v s) (M.qw p v s) +
          M.ze (M.qy p v s) (M.qw p v s) (M.qw p v s)) = 0:=by
      rw [neg_add_cancel,M.inner_zero_left,M.inner_zero_right,add_zero]
    exact h0 ▸ h1
  have hint:=intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hint
  have hf0:f 0 = M.inner p v v:=by simp only [f,M.zs,M.kI]
  linarith
lemma wZ {p v:Euc n} (htgt:qg (p,v)∈M.qh.target)
    (hU:M.qm p v∈M.U_V) {s:ℝ} (hs:s∈Icc (0:ℝ) 1)
    (hsrc:wP (M.qm p v) s hs∈M.qh.source) :
    M.exp p (s•v) = M.qy p v s:=by
  let z_s:q4 n:=wP (M.qm p v) s hs
  have hz_U:z_s∈M.U_V:=fun t =>
    hU ⟨s * t.1,⟨mul_nonneg hs.1 t.2.1,mul_le_one₀ hs.2 t.2.1 t.2.2⟩⟩
  have hpsi_zs:M.psi z_s = qg (p,s•v):=by
    apply BoundedContinuousFunction.ext
    intro t
    have hst:s * t.1∈Icc (0:ℝ) 1:=⟨mul_nonneg hs.1 t.2.1,mul_le_one₀ hs.2 t.2.1 t.2.2⟩
    let st:I01:=⟨s * t.1,hst⟩
    have hgeod_st:=M.z9 htgt st
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · apply Prod.ext
      · change (M.qm p v ⟨0 * t.1,_⟩).1 - qU (qB z_s) t.1 = p
        have h0:qU (qB z_s) t.1 = 0:=by simp [qU,qB,z_s,wP]
        have hst0:(⟨0 * t.1,hst⟩:I01) = ⟨0,left_mem_Icc.mpr zero_le_one⟩:=by ext; simp
        rw [h0,sub_zero,hst0,(M.z9 htgt _).1,M.zs]
      · change (0 : ℝ) • (M.qm p v ⟨0 * t.1,_⟩).2 + qU (M.zv z_s) t.1 = (0 : ℝ) • v
        have hq0:∀ u:I01,M.zv z_s u = 0:=fun u => by
          rw [M.wj hz_U u]
          change M.ze (z_s u).1 ((0:ℝ)•_) ((0:ℝ)•_) = 0
          rw [M.kJ]; simp
        simp [qU,hq0]
    · apply Prod.ext
      · change (M.qm p v st).1 - qU (qB z_s) t.1 = p
        have hint1:qU (qB z_s) t.1 = qU (qB (M.qm p v)) (s * t.1):=by
          simp only [qU]
          have hcongr:∫ u in (0:ℝ)..t.1,(qB z_s) (qN u) =
              ∫ u in (0:ℝ)..t.1,s•(qB (M.qm p v)) (qN (s * u)):=by
            refine intervalIntegral.integral_congr fun u hu => ?_
            have hu01:u∈Icc (0:ℝ) 1:=by
              rw [Set.uIcc_of_le t.2.1] at hu; exact ⟨hu.1,hu.2.trans t.2.2⟩
            have hsu:s * u∈Icc (0:ℝ) 1:=⟨mul_nonneg hs.1 hu01.1,mul_le_one₀ hs.2 hu01.1 hu01.2⟩
            have hpsu:qN (s * u) = ⟨s * (qN u).1,
                ⟨mul_nonneg hs.1 (qN u).2.1,mul_le_one₀ hs.2 (qN u).2.1 (qN u).2.2⟩⟩:=by
              apply Subtype.ext
              simp only [qN,Set.projIcc_of_mem zero_le_one hsu,Set.projIcc_of_mem zero_le_one hu01]
            change s•(M.qm p v _).2 = s•(M.qm p v (qN (s * u))).2
            rw [hpsu]
          rw [hcongr,intervalIntegral.integral_smul,
            intervalIntegral.integral_comp_mul_left (fun y => qB (M.qm p v) (qN y)) hs_pos.ne']
          rw [mul_zero,smul_smul,mul_inv_cancel₀ hs_pos.ne',one_smul]
        rw [hint1,hgeod_st.1,qy]; abel
      · change s • (M.qm p v st).2 + qU (M.zv z_s) t.1 = s • v
        have hint2:qU (M.zv z_s) t.1 = s•qU (M.zv (M.qm p v)) (s * t.1):=by
          simp only [qU]
          have hcongr:∫ u in (0:ℝ)..t.1,M.zv z_s (qN u) =
              ∫ u in (0:ℝ)..t.1,(s * s)•M.zv (M.qm p v) (qN (s * u)):=by
            refine intervalIntegral.integral_congr fun u hu => ?_
            have hu01:u∈Icc (0:ℝ) 1:=by
              rw [Set.uIcc_of_le t.2.1] at hu; exact ⟨hu.1,hu.2.trans t.2.2⟩
            have hsu:s * u∈Icc (0:ℝ) 1:=⟨mul_nonneg hs.1 hu01.1,mul_le_one₀ hs.2 hu01.1 hu01.2⟩
            have hpsu:qN (s * u) = ⟨s * (qN u).1,
                ⟨mul_nonneg hs.1 (qN u).2.1,mul_le_one₀ hs.2 (qN u).2.1 (qN u).2.2⟩⟩:=by
              apply Subtype.ext
              simp only [qN,Set.projIcc_of_mem zero_le_one hsu,Set.projIcc_of_mem zero_le_one hu01]
            rw [M.wj hz_U,M.wj hU,hpsu]
            change M.ze _ (s•_) (s•_) = (s * s)•M.ze _ _ _
            exact M.kJ _ s _ _
          rw [hcongr,intervalIntegral.integral_smul,
            intervalIntegral.integral_comp_mul_left (fun y => M.zv (M.qm p v) (qN y)) hs_pos.ne']
          rw [mul_zero,smul_smul,show (s * s) * s⁻¹ = s by field_simp [hs_pos.ne']]
        rw [hint2,hgeod_st.2,qw,smul_sub]; abel
  have hleft:M.qh.symm (M.qh z_s) = z_s:=M.qh.left_inv hsrc
  have hgeod_eq:M.qm p (s•v) = z_s:=by
    change M.qh.symm (qg (p,s•v)) = z_s
    rw [← hpsi_zs]; exact hleft
  have h1:=congrArg (fun z:q4 n => (z ⟨1,right_mem_Icc.mpr zero_le_one⟩).1) hgeod_eq
  change M.exp p (s•v) = (M.qm p v ⟨s * 1,_⟩).1 at h1
  rw [h1,(M.z9 htgt _).1]
  change M.qy p v (s * 1) = M.qy p v s
  rw [mul_one]
lemma Z6 {p v:Euc n} (htgt:qg (p,v)∈M.qh.target)
    (hU:M.qm p v∈M.U_V) (hrev_src:kH (M.qm p v)∈M.qh.source) :
    let q:=M.exp p v
    let w:=M.qw p v 1
    M.qm q (-w) = kH (M.qm p v) ∧
    M.exp q (-w) = p ∧
    M.qw q (-w) 1 = -v:=by
  intro q w
  let z_r:q4 n:=kH (M.qm p v)
  have hzr_U:z_r∈M.U_V:=fun t =>
    hU ⟨1 - t.1,⟨sub_nonneg.mpr t.2.2,sub_le_self 1 t.2.1⟩⟩
  have hpsi_zr:M.psi z_r = qg (q,-w):=by
    apply BoundedContinuousFunction.ext
    intro t
    let rt:I01:=⟨1 - t.1,⟨sub_nonneg.mpr t.2.2,sub_le_self 1 t.2.1⟩⟩
    have hgeod_rt:=M.z9 htgt rt
    have hgeod_1:=M.z9 htgt ⟨1,right_mem_Icc.mpr zero_le_one⟩
    have hc1:Continuous (fun s:ℝ => (qB (M.qm p v)) (qN s)) :=
      (qB (M.qm p v)).continuous.comp wJ
    have hc2:Continuous (fun s:ℝ => M.zv (M.qm p v) (qN s)) :=
      (M.zv (M.qm p v)).continuous.comp wJ
    apply Prod.ext
    · change (M.qm p v rt).1 - qU (qB z_r) t.1 = q
      have hint1:qU (qB z_r) t.1 =
          -(qU (qB (M.qm p v)) 1 - qU (qB (M.qm p v)) (1 - t.1)):=by
        simp only [qU]
        have hcongr:∫ u in (0:ℝ)..t.1,(qB z_r) (qN u) =
            ∫ u in (0:ℝ)..t.1,-((qB (M.qm p v)) (qN (1 - u))):=by
          refine intervalIntegral.integral_congr fun u hu => ?_
          have hu01:u∈Icc (0:ℝ) 1:=by
            rw [Set.uIcc_of_le t.2.1] at hu; exact ⟨hu.1,hu.2.trans t.2.2⟩
          have h1u:1 - u∈Icc (0:ℝ) 1:=⟨sub_nonneg.mpr hu01.2,sub_le_self 1 hu01.1⟩
          have hpu:qN (1 - u) = ⟨1 - (qN u).1,
              ⟨sub_nonneg.mpr (qN u).2.2,sub_le_self 1 (qN u).2.1⟩⟩:=by
            apply Subtype.ext
            simp only [qN,Set.projIcc_of_mem zero_le_one h1u,Set.projIcc_of_mem zero_le_one hu01]
          change -(M.qm p v _).2 = -(M.qm p v (qN (1 - u))).2
          rw [hpu]
        rw [hcongr,intervalIntegral.integral_neg,
          intervalIntegral.integral_comp_sub_left (fun y => qB (M.qm p v) (qN y)) (1:ℝ)]
        rw [sub_zero]
        congr 1
        have hadd:=intervalIntegral.integral_add_adjacent_intervals
          (hc1.intervalIntegrable (μ:=MeasureTheory.volume) 0 (1 - t.1))
          (hc1.intervalIntegrable (μ:=MeasureTheory.volume) (1 - t.1) 1)
        rw [← hadd]; abel
      rw [hint1,hgeod_rt.1,show q = M.qy p v 1 from (M.kz htgt).symm]
      simp only [qy]; abel
    · change -(M.qm p v rt).2 + qU (M.zv z_r) t.1 = -w
      have hint2:qU (M.zv z_r) t.1 =
          qU (M.zv (M.qm p v)) 1 - qU (M.zv (M.qm p v)) (1 - t.1):=by
        simp only [qU]
        have hcongr:∫ u in (0:ℝ)..t.1,M.zv z_r (qN u) =
            ∫ u in (0:ℝ)..t.1,M.zv (M.qm p v) (qN (1 - u)):=by
          refine intervalIntegral.integral_congr fun u hu => ?_
          have hu01:u∈Icc (0:ℝ) 1:=by
            rw [Set.uIcc_of_le t.2.1] at hu; exact ⟨hu.1,hu.2.trans t.2.2⟩
          have h1u:1 - u∈Icc (0:ℝ) 1:=⟨sub_nonneg.mpr hu01.2,sub_le_self 1 hu01.1⟩
          have hpu:qN (1 - u) = ⟨1 - (qN u).1,
              ⟨sub_nonneg.mpr (qN u).2.2,sub_le_self 1 (qN u).2.1⟩⟩:=by
            apply Subtype.ext
            simp only [qN,Set.projIcc_of_mem zero_le_one h1u,Set.projIcc_of_mem zero_le_one hu01]
          rw [M.wj hzr_U,M.wj hU,hpu]
          change M.ze _ (-(M.qm p v _).2) (-(M.qm p v _).2) = M.ze _ _ _
          exact M.Qm _ _ _
        rw [hcongr,
          intervalIntegral.integral_comp_sub_left (fun y => M.zv (M.qm p v) (qN y)) (1:ℝ)]
        rw [sub_zero]
        have hadd:=intervalIntegral.integral_add_adjacent_intervals
          (hc2.intervalIntegrable (μ:=MeasureTheory.volume) 0 (1 - t.1))
          (hc2.intervalIntegrable (μ:=MeasureTheory.volume) (1 - t.1) 1)
        rw [← hadd]; abel
      rw [hint2,hgeod_rt.2]
      simp only [w,qw]; abel
  have hgeod_eq:M.qm q (-w) = z_r:=by
    change M.qh.symm (qg (q,-w)) = z_r
    rw [← hpsi_zr]
    exact M.qh.left_inv hrev_src
  have htgt_q:qg (q,-w)∈M.qh.target:=by
    rw [← hpsi_zr]; exact M.qh.map_source hrev_src
  have hexp_q:M.exp q (-w) = p:=by
    have h1:=congrArg (fun z:q4 n => (z ⟨1,right_mem_Icc.mpr zero_le_one⟩).1) hgeod_eq
    have h0:(⟨1 - (1:ℝ),⟨sub_nonneg.mpr le_rfl,sub_le_self 1 zero_le_one⟩⟩:I01) =
        ⟨0,left_mem_Icc.mpr zero_le_one⟩:=by ext; simp
    change M.exp q (-w) = (M.qm p v ⟨1 - (1:ℝ),⟨sub_nonneg.mpr le_rfl,sub_le_self 1 zero_le_one⟩⟩).1 at h1
    rw [h1,h0,(M.z9 htgt _).1,M.zs]
  have hξ_q:M.qw q (-w) 1 = -v:=by
    have h1:=congrArg (fun z:q4 n => (z ⟨1,right_mem_Icc.mpr zero_le_one⟩).2) hgeod_eq
    rw [(M.z9 htgt_q ⟨1,right_mem_Icc.mpr zero_le_one⟩).2] at h1
    have h0:(⟨1 - (1:ℝ),⟨sub_nonneg.mpr le_rfl,sub_le_self 1 zero_le_one⟩⟩:I01) =
        ⟨0,left_mem_Icc.mpr zero_le_one⟩:=by ext; simp
    change M.qw q (-w) 1 = -(M.qm p v ⟨1 - (1:ℝ),⟨sub_nonneg.mpr le_rfl,sub_le_self 1 zero_le_one⟩⟩).2 at h1
    rw [h1,h0,(M.z9 htgt _).2,M.kI]
  exact ⟨hgeod_eq,hexp_q,hξ_q⟩
lemma gauss_lemma {r_g:ℝ}
    (hrg:∀ p∈ball M.a₀ r_g,∀ v∈ball (0:Euc n) r_g,
      qg (p,v)∈M.qh.target ∧
      M.qm p v∈M.U_V ∧
      (∃ L:q4 n ≃L[ℝ] q4 n,
        (L:q4 n →L[ℝ] q4 n) = M.z3 (M.qm p v) ∧
        HasStrictFDerivAt M.qh.symm (L.symm:q4 n →L[ℝ] q4 n) (qg (p,v))) ∧
      (∀ s (hs:s∈Icc (0:ℝ) 1),wP (M.qm p v) s hs∈M.qh.source) ∧
      kH (M.qm p v)∈M.qh.source)
    {p v:Euc n} (hp:p∈ball M.a₀ r_g) (hv:v∈ball (0:Euc n) r_g) (w:Euc n) :
    HasStrictFDerivAt (M.exp p) (fderiv ℝ (M.exp p) v) v ∧
    fderiv ℝ (M.exp p) v v = M.qw p v 1 ∧
    M.inner (M.exp p v) (fderiv ℝ (M.exp p) v v) (fderiv ℝ (M.exp p) v w) = M.inner p v w:=by
  obtain ⟨htgt,hU,⟨L,_,hL⟩,hhom,_⟩:=hrg p hp v hv
  let inR:Euc n →L[ℝ] q4 n:=qg.comp (ContinuousLinearMap.inr ℝ (Euc n) (Euc n))
  have hgeod_fd:HasStrictFDerivAt (fun u => M.qm p u) ((L.symm:q4 n →L[ℝ] q4 n).comp inR) v:=by
    have haff:HasStrictFDerivAt (fun u:Euc n => qg (p,u)) inR v:=by
      have heq:(fun u:Euc n => qg (p,u)) = fun u => qg (p,0) + inR u:=by
        funext u; apply BoundedContinuousFunction.ext; intro t; simp [inR,qg]
      rw [heq]
      have hsum:=(hasStrictFDerivAt_const (qg (p,0)) v).add inR.hasStrictFDerivAt
      rwa [zero_add] at hsum
    exact hL.comp v haff
  let Dgeod:Euc n →L[ℝ] q4 n:=(L.symm:q4 n →L[ℝ] q4 n).comp inR
  let eval1Fst:q4 n →L[ℝ] Euc n :=
    (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).comp (vi ⟨1,right_mem_Icc.mpr zero_le_one⟩)
  have hexp_fd:HasStrictFDerivAt (M.exp p) (eval1Fst.comp Dgeod) v :=
    eval1Fst.hasStrictFDerivAt.comp v hgeod_fd
  have hDexp_eq:fderiv ℝ (M.exp p) v = eval1Fst.comp Dgeod:=hexp_fd.hasFDerivAt.fderiv
  have hexp_sfd:HasStrictFDerivAt (M.exp p) (fderiv ℝ (M.exp p) v) v:=hDexp_eq ▸ hexp_fd
  have hrad:fderiv ℝ (M.exp p) v v = M.qw p v 1:=by
    have h1:HasDerivWithinAt (fun s:ℝ => M.exp p (s•v)) (fderiv ℝ (M.exp p) v v) (Icc 0 1) 1:=by
      have hsmul:HasDerivAt (fun s:ℝ => s•v) v 1:=by
        have h:=(hasDerivAt_id (1:ℝ)).smul_const v; rwa [one_smul] at h
      have hf1:HasFDerivAt (M.exp p) (fderiv ℝ (M.exp p) v) ((1:ℝ)•v):=by
        rw [one_smul]; exact hexp_sfd.hasFDerivAt
      exact (hf1.comp_hasDerivAt 1 hsmul).hasDerivWithinAt
    have h2:HasDerivWithinAt (M.qy p v) (M.qw p v 1) (Icc 0 1) 1 :=
      (M.qW htgt (right_mem_Icc.mpr zero_le_one)).hasDerivWithinAt
    have h2':HasDerivWithinAt (fun s:ℝ => M.exp p (s•v)) (M.qw p v 1) (Icc 0 1) 1 :=
      h2.congr (fun s hs => M.wZ htgt hU hs (hhom s hs))
        (M.wZ htgt hU (right_mem_Icc.mpr zero_le_one) (hhom 1 (right_mem_Icc.mpr zero_le_one)))
    exact (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one)).eq_deriv _ h1 h2'
  refine ⟨hexp_sfd,hrad,?_⟩
  rw [hrad]
  let Jpair:q4 n:=Dgeod w
  let Jext (t:ℝ):Euc n:=qU (qB Jpair) t
  let J'ext (t:ℝ):Euc n:=(Jpair (qN t)).2
  have hJ_int:∀ t:I01,(Jpair t).1 = Jext t.1:=by
    intro t
    have hEv:(fun u => k4 (M.qm p u) - zf (qB (M.qm p u))) =ᶠ[𝓝 v]
        (fun _ => BoundedContinuousFunction.const I01 p):=by
      filter_upwards [isOpen_ball.mem_nhds hv] with u hu
      have hu_tgt:=(hrg p hp u hu).1
      apply BoundedContinuousFunction.ext
      intro s
      have he:=(M.z9 hu_tgt s).1
      change (M.qm p u s).1 - qU (qB (M.qm p u)) s.1 = p
      rw [he,qy]; abel
    have hd1:HasFDerivAt (fun u => k4 (M.qm p u) - zf (qB (M.qm p u)))
        ((k4 - zf.comp qB).comp Dgeod) v :=
      (k4 - zf.comp qB).hasFDerivAt.comp v hgeod_fd.hasFDerivAt
    have hd2:HasFDerivAt (fun u => k4 (M.qm p u) - zf (qB (M.qm p u)))
        (0:Euc n →L[ℝ] wX n) v :=
      (hasFDerivAt_const _ v).congr_of_eventuallyEq hEv
    have h0:=congrArg (fun L:Euc n →L[ℝ] wX n => L w t) (hd1.unique hd2)
    change (Jpair t).1 - qU (qB Jpair) t.1 = 0 at h0
    exact sub_eq_zero.mp h0
  have hJext_hasDerivAt:∀ t∈Icc (0:ℝ) 1,HasDerivAt Jext (J'ext t) t:=fun t _ =>
    zX (qB Jpair) t
  have hkey:∀ t∈Icc (0:ℝ) 1,
      M.inner (M.qy p v t) (M.qw p v t) (J'ext t + M.ze (M.qy p v t) (M.qw p v t) (Jext t)) =
        M.inner p v w:=by
    intro t ht
    let tI:I01:=⟨t,ht⟩
    have hline:HasDerivAt (fun s:ℝ => v + s•w) w 0:=by
      have h:=(hasDerivAt_const (0:ℝ) v).add ((hasDerivAt_id (0:ℝ)).smul_const w)
      rwa [one_smul,zero_add] at h
    have hcurve:HasDerivAt (fun s:ℝ => M.qm p (v + s•w)) Jpair 0:=by
      have hgv:HasFDerivAt (fun u => M.qm p u) Dgeod (v + (0:ℝ)•w):=by
        rw [zero_smul,add_zero]; exact hgeod_fd.hasFDerivAt
      exact hgv.comp_hasDerivAt 0 hline
    let γs:ℝ → Euc n:=fun s => (M.qm p (v + s•w) tI).1
    let ξs:ℝ → Euc n:=fun s => (M.qm p (v + s•w) tI).2
    have hγs:HasDerivAt γs (Jext t) 0:=by
      have h:=((ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).comp (vi tI)).hasFDerivAt.comp_hasDerivAt 0 hcurve
      exact (hJ_int tI) ▸ h
    have hξs:HasDerivAt ξs (J'ext t) 0:=by
      have h:=((ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp (vi tI)).hasFDerivAt.comp_hasDerivAt 0 hcurve
      have hpt:qN t = tI:=Set.projIcc_of_mem zero_le_one ht
      have hjeq:(Jpair tI).2 = J'ext t:=by simp only [J'ext,hpt]
      exact hjeq ▸ h
    have hγ0:γs 0∈ball M.a₀ M.r₁:=by
      change (M.qm p (v + (0:ℝ)•w) tI).1∈ball M.a₀ M.r₁
      rw [zero_smul,add_zero]; exact hU tI
    have hd_lhs:=M.j4 (γ:=γs) (u:=ξs) (v:=ξs) hγ0 hγs hξs hξs
    have hev:(fun s:ℝ => M.inner (γs s) (ξs s) (ξs s)) =ᶠ[𝓝 (0:ℝ)]
        (fun s:ℝ => M.inner p (v + s•w) (v + s•w)):=by
      have h0mem:(fun s:ℝ => v + s•w) ⁻¹' ball (0:Euc n) r_g∈𝓝 (0:ℝ) :=
        hline.continuousAt.preimage_mem_nhds (by rw [zero_smul,add_zero]; exact isOpen_ball.mem_nhds hv)
      filter_upwards [h0mem] with s hs_ball
      have hstgt:=(hrg p hp (v + s•w) hs_ball).1
      have hsU:=(hrg p hp (v + s•w) hs_ball).2.1
      have he:=M.z9 hstgt tI
      change M.inner (M.qm p (v + s•w) tI).1 (M.qm p (v + s•w) tI).2 (M.qm p (v + s•w) tI).2 = _
      rw [he.1,he.2]
      exact M.w5 hstgt hsU ht
    have hd_rhs:HasDerivAt (fun s:ℝ => M.inner p (v + s•w) (v + s•w)) (2 * M.inner p v w) 0:=by
      have hpm:p∈ball M.a₀ M.r₁:=by
        have h0:=hU ⟨0,left_mem_Icc.mpr zero_le_one⟩
        rwa [(M.z9 htgt ⟨0,left_mem_Icc.mpr zero_le_one⟩).1,M.zs] at h0
      have hpoly:(fun s:ℝ => M.inner p (v + s•w) (v + s•w)) =
          fun s => M.inner p v v + s * (2 * M.inner p v w) + s ^ 2 * M.inner p w w:=by
        ext s
        rw [M.inner_add_left,M.inner_add_right,M.inner_add_right,M.inner_smul_left,
          M.inner_smul_right,M.inner_smul_left,M.inner_smul_right,M.kn hpm w v]
        ring
      rw [hpoly]
      have h1:=((hasDerivAt_const (0:ℝ) (M.inner p v v)).add
        ((hasDerivAt_id (0:ℝ)).mul_const (2 * M.inner p v w))).add
        (((hasDerivAt_pow 2 (0:ℝ))).mul_const (M.inner p w w))
      exact h1.congr_deriv (by norm_num)
    have heq:=(hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
    have he0:=M.z9 htgt tI
    simp only [γs,ξs,zero_smul,add_zero,he0.1,he0.2] at heq
    have hγm:M.qy p v t∈ball M.a₀ M.r₁:=by rw [← he0.1]; exact hU tI
    rw [M.kn hγm (J'ext t + M.ze (M.qy p v t) (Jext t) (M.qw p v t)) (M.qw p v t),
      M.ZG hγm (Jext t) (M.qw p v t)] at heq
    linarith
  let hfun:ℝ → ℝ:=fun t => M.inner (M.qy p v t) (M.qw p v t) (Jext t) - t * M.inner p v w
  have hfun_deriv:∀ t∈uIcc (0:ℝ) 1,HasDerivAt hfun 0 t:=by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hγm:M.qy p v t∈ball M.a₀ M.r₁:=by
      rw [← (M.z9 htgt ⟨t,ht⟩).1]; exact hU ⟨t,ht⟩
    have h1:=M.j4 hγm (M.qW htgt ht)
      (M.w4 htgt hU ht) (hJext_hasDerivAt t ht)
    have h2:=h1.sub ((hasDerivAt_id t).mul_const (M.inner p v w))
    have h0:M.inner (M.qy p v t)
        (-M.ze (M.qy p v t) (M.qw p v t) (M.qw p v t) +
          M.ze (M.qy p v t) (M.qw p v t) (M.qw p v t)) (Jext t) +
        M.inner (M.qy p v t) (M.qw p v t)
          (J'ext t + M.ze (M.qy p v t) (M.qw p v t) (Jext t)) -
        1 * M.inner p v w = 0:=by
      rw [neg_add_cancel,M.inner_zero_left,zero_add,one_mul,hkey t ht,sub_self]
    exact h0 ▸ h2
  have hint:=intervalIntegral.integral_eq_sub_of_hasDerivAt hfun_deriv intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hint
  have hh0:hfun 0 = 0:=by simp [hfun,Jext,qU,M.inner_zero_right]
  have hh1:hfun 1 = M.inner (M.exp p v) (M.qw p v 1) (fderiv ℝ (M.exp p) v w) - M.inner p v w:=by
    simp only [hfun,one_mul,M.kz htgt]
    congr 2
    rw [← hJ_int ⟨1,right_mem_Icc.mpr zero_le_one⟩,hDexp_eq]
    rfl
  linarith
def EMap (x:Euc n × Euc n):Euc n × Euc n:=(x.1,M.exp x.1 x.2)
def zq:(Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n) :=
  { toLinearEquiv :=
      { toFun:=fun x => (x.1,x.1 + x.2)
        invFun:=fun x => (x.1,x.2 - x.1)
        map_add':=fun x y => by ext <;> simp [add_comm,add_left_comm]
        map_smul':=fun c x => by ext <;> simp [smul_add]
        left_inv:=fun x => by ext <;> simp
        right_inv:=fun x => by ext <;> simp }
    continuous_toFun:=continuous_fst.prodMk (continuous_fst.add continuous_snd)
    continuous_invFun:=continuous_fst.prodMk (continuous_snd.sub continuous_fst) }
lemma zn :
    HasStrictFDerivAt M.EMap (zq (n:=n):(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (M.a₀,0):=by
  have hz₀_src:M.qH∈M.qh.source:=M.qV.mem_toOpenPartialHomeomorph_source
  have hz₀_tgt:M.qH∈M.qh.target:=by
    rw [← M.j5]; exact M.qV.image_mem_toOpenPartialHomeomorph_target
  have hsymm_z₀:M.qh.symm M.qH = M.qH:=by
    have h1:=M.qh.left_inv hz₀_src
    have h2:M.qh M.qH = M.qH:=M.j5
    rwa [h2] at h1
  have hpsi_at:HasStrictFDerivAt M.psi (qQ (n:=n):q4 n →L[ℝ] q4 n) (M.qh.symm M.qH):=by
    rw [hsymm_z₀]; exact M.qV
  have hsymm_fd:HasStrictFDerivAt M.qh.symm (qQ (n:=n).symm:q4 n →L[ℝ] q4 n) M.qH :=
    M.qh.hasStrictFDerivAt_symm hz₀_tgt hpsi_at
  have hgeod_fd:HasStrictFDerivAt (fun x:Euc n × Euc n => M.qm x.1 x.2)
      ((qQ (n:=n).symm:q4 n →L[ℝ] q4 n).comp qg) (M.a₀,0) :=
    hsymm_fd.comp (M.a₀,0) qg.hasStrictFDerivAt
  let eval1Fst:q4 n →L[ℝ] Euc n :=
    (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).comp (vi ⟨1,right_mem_Icc.mpr zero_le_one⟩)
  have hexp_fd:HasStrictFDerivAt (fun x:Euc n × Euc n => M.exp x.1 x.2)
      (eval1Fst.comp ((qQ (n:=n).symm:q4 n →L[ℝ] q4 n).comp qg)) (M.a₀,0) :=
    eval1Fst.hasStrictFDerivAt.comp (M.a₀,0) hgeod_fd
  have hE_fd:=(ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).hasStrictFDerivAt.prodMk hexp_fd
  have hL_eq:(ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).prod
      (eval1Fst.comp ((qQ (n:=n).symm:q4 n →L[ℝ] q4 n).comp qg)) =
      (zq (n:=n):(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)):=by
    refine ContinuousLinearMap.ext fun x => Prod.ext rfl ?_
    change x.1 + qU (qB (qg x)) 1 = x.1 + x.2
    have hint:qU (qB (qg x)) 1 = x.2:=by
      simp [qU,qB,qg]
    rw [hint]
  rw [hL_eq] at hE_fd
  exact hE_fd
def qA:OpenPartialHomeomorph (Euc n × Euc n) (Euc n × Euc n) :=
  M.zn.toOpenPartialHomeomorph M.EMap
def log (p q:Euc n):Euc n:=(M.qA.symm (p,q)).2
lemma yL:M.EMap (M.a₀,0) = (M.a₀,M.a₀):=by
  have hz₀_src:M.qH∈M.qh.source:=M.qV.mem_toOpenPartialHomeomorph_source
  have hgeod0:M.qm M.a₀ 0 = M.qH:=by
    change M.qh.symm M.qH = M.qH
    have h1:=M.qh.left_inv hz₀_src
    have h2:M.qh M.qH = M.qH:=M.j5
    rwa [h2] at h1
  refine Prod.ext rfl ?_
  change (M.qm M.a₀ 0 ⟨1,right_mem_Icc.mpr zero_le_one⟩).1 = M.a₀
  rw [hgeod0]; rfl
lemma kS :
    HasStrictFDerivAt M.qA.symm (zq (n:=n).symm:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (M.a₀,M.a₀):=by
  have htgt:(M.a₀,M.a₀)∈M.qA.target:=by
    rw [← M.yL]; exact M.zn.image_mem_toOpenPartialHomeomorph_target
  have hsymm0:M.qA.symm (M.a₀,M.a₀) = (M.a₀,0):=by
    have hsrc:(M.a₀,(0:Euc n))∈M.qA.source :=
      M.zn.mem_toOpenPartialHomeomorph_source
    have h1:=M.qA.left_inv hsrc
    have h2:M.qA (M.a₀,0) = (M.a₀,M.a₀):=M.yL
    rwa [h2] at h1
  have hfd:HasStrictFDerivAt M.EMap (zq (n:=n):(Euc n × Euc n) →L[ℝ] (Euc n × Euc n))
      (M.qA.symm (M.a₀,M.a₀)):=by
    rw [hsymm0]; exact M.zn
  exact M.qA.hasStrictFDerivAt_symm htgt hfd
lemma jM :
    HasStrictFDerivAt (fun x:Euc n × Euc n => M.log x.1 x.2)
      (ContinuousLinearMap.snd ℝ (Euc n) (Euc n) - ContinuousLinearMap.fst ℝ (Euc n) (Euc n))
      (M.a₀,M.a₀):=by
  have h:=(ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).hasStrictFDerivAt.comp (M.a₀,M.a₀)
    M.kS
  have hL:(ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp (zq (n:=n).symm:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) =
      ContinuousLinearMap.snd ℝ (Euc n) (Euc n) - ContinuousLinearMap.fst ℝ (Euc n) (Euc n) :=
    ContinuousLinearMap.ext fun _ => rfl
  rw [hL] at h
  exact h
set_option maxHeartbeats 800000 in
lemma yZ (hn:0 < n) :
    ∃ (r_g r_m r_e r_n ρ_0 m_g M_g L_g:ℝ),
      0 < r_g∧0 < r_m∧0 < r_e∧0 < r_n∧0 < ρ_0∧0 < m_g∧0 < M_g∧0≤ L_g ∧
      r_m < M.r₁∧r_n≤ r_e∧r_e≤ r_m∧r_m≤ r_g ∧
      (∀ y∈closedBall M.a₀ r_m,∀ v:Euc n,
        m_g * ‖v‖≤ M.qe y v∧M.qe y v≤ M_g * ‖v‖) ∧
      (∀ y₁∈closedBall M.a₀ r_m,∀ y₂∈closedBall M.a₀ r_m,∀ u v:Euc n,
        |M.inner y₁ u v - M.inner y₂ u v|≤ L_g * ‖y₁ - y₂‖ * ‖u‖ * ‖v‖) ∧
      (∀ p∈ball M.a₀ r_g,∀ v∈ball (0:Euc n) r_g,
        qg (p,v)∈M.qh.target ∧
        M.qm p v∈M.U_V ∧
        (∃ L:q4 n ≃L[ℝ] q4 n,
          (L:q4 n →L[ℝ] q4 n) = M.z3 (M.qm p v) ∧
          HasStrictFDerivAt M.qh.symm (L.symm:q4 n →L[ℝ] q4 n) (qg (p,v))) ∧
        (∀ s (hs:s∈Icc (0:ℝ) 1),wP (M.qm p v) s hs∈M.qh.source) ∧
        kH (M.qm p v)∈M.qh.source) ∧
      (∀ p∈ball M.a₀ r_e,∀ v∈ball (0:Euc n) r_e,
        (p,v)∈M.qA.source ∧
        ∃ LE:(Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
          HasStrictFDerivAt M.EMap (LE:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p,v)) ∧
      (∀ p∈ball M.a₀ r_n,∀ v:Euc n,M.qe p v < ρ_0 →
        v∈ball (0:Euc n) r_e ∧
        M.exp p v∈ball M.a₀ r_m ∧
        (p,M.exp p v)∈M.qA.target ∧
        M.log p (M.exp p v) = v ∧
        (∃ LE:(Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
          HasStrictFDerivAt M.qA.symm (LE.symm:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p,M.exp p v)) ∧
        ∀ t∈Icc (0:ℝ) 1,M.qy p v t∈ball M.a₀ r_m) ∧
      (∀ p∈ball M.a₀ r_n,∀ q∈ball M.a₀ r_n,
        (p,q)∈M.qA.target ∧
        M.log p q∈ball (0:Euc n) r_e ∧
        M.qe p (M.log p q) < ρ_0 / 2 ∧
        M.exp p (M.log p q) = q ∧
        M.qw q (M.log q p) 1 = -M.log p q ∧
        ∃ LE:(Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
          HasStrictFDerivAt M.qA.symm (LE.symm:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p,q)):=by
  obtain ⟨r_g,hr_g,hrg⟩:=M.xd
  let r_m:ℝ:=min (M.r₁ / 2) r_g
  have hr_m:0 < r_m:=lt_min (half_pos M.hr₁) hr_g
  have hrm_lt:r_m < M.r₁:=lt_of_le_of_lt (min_le_left _ _) (half_lt_self M.hr₁)
  have hrm_rg:r_m≤ r_g:=min_le_right _ _
  obtain ⟨m_g,hm_g,M_g,hM_g,L_g,hL_g,hmbd,hmlip⟩ :=
    M.vA hn hr_m hrm_lt
  have hE0_src:(M.a₀,(0:Euc n))∈M.qA.source :=
    M.zn.mem_toOpenPartialHomeomorph_source
  obtain ⟨r_esrc,hr_esrc,hresrc_sub⟩:=Metric.isOpen_iff.mp M.qA.open_source (M.a₀,0) hE0_src
  let E0inv:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n):=zq (n:=n).symm
  let L0inv:q4 n →L[ℝ] q4 n:=qQ (n:=n).symm
  have hL0inv_nn:0≤‖L0inv‖:=ContinuousLinearMap.opNorm_nonneg _
  have hE0inv_nn:0≤‖E0inv‖:=ContinuousLinearMap.opNorm_nonneg _
  let ε_d:ℝ:=min ((2 * (‖L0inv‖ + 1))⁻¹) ((4 * (‖L0inv‖ + 1) ^ 2 * (‖E0inv‖ + 1))⁻¹)
  have hε_d:0 < ε_d:=lt_min (inv_pos.mpr (by positivity)) (inv_pos.mpr (by positivity))
  obtain ⟨δ_d,hδ_d,hδ_d_spec⟩:=M.jt M.ke hε_d
  have hgeod_cont:ContinuousAt (fun x:Euc n × Euc n => M.qm x.1 x.2) (M.a₀,0):=by
    have hz₀_tgt:qg (M.a₀,(0:Euc n))∈M.qh.target:=by
      change M.qH∈M.qh.target
      rw [← M.j5]; exact M.qV.image_mem_toOpenPartialHomeomorph_target
    exact ContinuousAt.comp (g:=M.qh.symm) (f:=qg)
      (M.qh.continuousAt_symm hz₀_tgt) qg.continuous.continuousAt
  have hgeod0:M.qm M.a₀ 0 = M.qH:=by
    have h1:=M.qh.left_inv M.qV.mem_toOpenPartialHomeomorph_source
    have h2:M.qh M.qH = M.qH:=M.j5
    change M.qh.symm M.qH = M.qH; rwa [h2] at h1
  obtain ⟨r_ed,hr_ed,hred_sub⟩:=Metric.continuousAt_iff.mp hgeod_cont δ_d hδ_d
  let r_e:ℝ:=min (min r_m r_esrc) r_ed
  have hr_e:0 < r_e:=lt_min (lt_min hr_m hr_esrc) hr_ed
  have hre_rm:r_e≤ r_m:=(min_le_left _ _).trans (min_le_left _ _)
  have hre_rg:r_e≤ r_g:=hre_rm.trans hrm_rg
  have hE_inv:∀ p∈ball M.a₀ r_e,∀ v∈ball (0:Euc n) r_e,
      (p,v)∈M.qA.source ∧
      ∃ LE:(Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
        HasStrictFDerivAt M.EMap (LE:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p,v):=by
    intro p hp v hv
    have hpv_re:(p,v)∈ball (M.a₀,(0:Euc n)) r_e:=by
      rw [Metric.mem_ball,Prod.dist_eq]; exact max_lt hp hv
    have hsrc:(p,v)∈M.qA.source :=
      hresrc_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hpv_re)
    have hp_rg:p∈ball M.a₀ r_g:=Metric.ball_subset_ball hre_rg hp
    have hv_rg:v∈ball (0:Euc n) r_g:=Metric.ball_subset_ball hre_rg hv
    obtain ⟨_,hU,⟨L,hL_eq,hL_fd⟩,_,_⟩:=hrg p hp_rg v hv_rg
    let eval1Fst:q4 n →L[ℝ] Euc n :=
      (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).comp (vi ⟨1,right_mem_Icc.mpr zero_le_one⟩)
    let DE:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n) :=
      (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).prod
        (eval1Fst.comp ((L.symm:q4 n →L[ℝ] q4 n).comp qg))
    have hDE_fd:HasStrictFDerivAt M.EMap DE (p,v):=by
      have hgeod_fd:HasStrictFDerivAt (fun x:Euc n × Euc n => M.qm x.1 x.2)
          ((L.symm:q4 n →L[ℝ] q4 n).comp qg) (p,v) :=
        hL_fd.comp (p,v) qg.hasStrictFDerivAt
      exact (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).hasStrictFDerivAt.prodMk
        (eval1Fst.hasStrictFDerivAt.comp (p,v) hgeod_fd)
    have hdist_z:dist (M.qm p v) M.qH < δ_d:=by
      have hpv_lt:dist (p,v) (M.a₀,(0:Euc n)) < r_ed:=by
        rw [Prod.dist_eq]
        exact max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hp) (min_le_right (min r_m r_esrc) r_ed))
          (lt_of_lt_of_le (Metric.mem_ball.mp hv) (min_le_right (min r_m r_esrc) r_ed))
      have h1:=@hred_sub (p,v) hpv_lt
      dsimp only at h1
      rwa [hgeod0] at h1
    have hdpsi_lt:‖M.z3 (M.qm p v) - M.z3 M.qH‖ < ε_d :=
      M.yv.trans_lt (hδ_d_spec (M.qm p v) hU hdist_z)
    have hL_diff:‖(L:q4 n →L[ℝ] q4 n) - (qQ (n:=n):q4 n →L[ℝ] q4 n)‖ < ε_d:=by
      rwa [hL_eq,← M.kE]
    have hLinv_norm:‖(L.symm:q4 n →L[ℝ] q4 n)‖≤ 2 * (‖L0inv‖ + 1):=by
      have hsub_id:(L.symm:q4 n →L[ℝ] q4 n) =
          L0inv - (L.symm:q4 n →L[ℝ] q4 n) * ((L:q4 n →L[ℝ] q4 n) - (qQ (n:=n):q4 n →L[ℝ] q4 n)) * L0inv:=by
        refine ContinuousLinearMap.ext fun h => ?_
        change L.symm h = qQ.symm h - L.symm (L (qQ.symm h) - qQ (qQ.symm h))
        rw [map_sub,L.symm_apply_apply,qQ.apply_symm_apply]; abel
      have hle1:‖(L.symm:q4 n →L[ℝ] q4 n)‖ ≤
          ‖L0inv‖ + ‖(L.symm:q4 n →L[ℝ] q4 n)‖ * (ε_d * ‖L0inv‖):=by
        calc ‖(L.symm:q4 n →L[ℝ] q4 n)‖
            ≤ ‖L0inv‖ + ‖(L.symm:q4 n →L[ℝ] q4 n) * ((L:q4 n →L[ℝ] q4 n) - (qQ (n:=n):q4 n →L[ℝ] q4 n)) * L0inv‖:=by
              conv_lhs => rw [hsub_id]
              exact norm_sub_le L0inv _
          _≤‖L0inv‖ + ‖(L.symm:q4 n →L[ℝ] q4 n)‖ * ‖(L:q4 n →L[ℝ] q4 n) - (qQ (n:=n):q4 n →L[ℝ] q4 n)‖ * ‖L0inv‖:=by
              gcongr
              exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) hL0inv_nn)
          _≤‖L0inv‖ + ‖(L.symm:q4 n →L[ℝ] q4 n)‖ * (ε_d * ‖L0inv‖):=by
              rw [← mul_assoc]
              gcongr
      have heps_half:ε_d * ‖L0inv‖≤ 1 / 2:=by
        calc ε_d * ‖L0inv‖≤(2 * (‖L0inv‖ + 1))⁻¹ * (‖L0inv‖ + 1) :=
              mul_le_mul (min_le_left _ _) (by linarith) hL0inv_nn (by positivity)
          _ = 1 / 2:=by field_simp [show (‖L0inv‖ + 1:ℝ) ≠ 0 by linarith]
      have h2:‖(L.symm:q4 n →L[ℝ] q4 n)‖ * (ε_d * ‖L0inv‖) ≤
          ‖(L.symm:q4 n →L[ℝ] q4 n)‖ * (1 / 2) :=
        mul_le_mul_of_nonneg_left heps_half (ContinuousLinearMap.opNorm_nonneg _)
      linarith
    have hLinv_diff:‖(L.symm:q4 n →L[ℝ] q4 n) - L0inv‖ ≤
        2 * (‖L0inv‖ + 1) ^ 2 * ε_d:=by
      have hid:(L.symm:q4 n →L[ℝ] q4 n) - L0inv =
          -((L.symm:q4 n →L[ℝ] q4 n) * ((L:q4 n →L[ℝ] q4 n) - (qQ (n:=n):q4 n →L[ℝ] q4 n)) * L0inv):=by
        refine ContinuousLinearMap.ext fun h => ?_
        change L.symm h - qQ.symm h = -(L.symm (L (qQ.symm h) - qQ (qQ.symm h)))
        rw [map_sub,L.symm_apply_apply,qQ.apply_symm_apply]; abel
      rw [hid,ContinuousLinearMap.opNorm_neg]
      calc ‖(L.symm:q4 n →L[ℝ] q4 n) * ((L:q4 n →L[ℝ] q4 n) - (qQ (n:=n):q4 n →L[ℝ] q4 n)) * L0inv‖
          ≤ ‖(L.symm:q4 n →L[ℝ] q4 n)‖ * ‖(L:q4 n →L[ℝ] q4 n) - (qQ (n:=n):q4 n →L[ℝ] q4 n)‖ * ‖L0inv‖ :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) hL0inv_nn)
        _≤(2 * (‖L0inv‖ + 1)) * ε_d * (‖L0inv‖ + 1):=by
            refine mul_le_mul (mul_le_mul hLinv_norm hL_diff.le (ContinuousLinearMap.opNorm_nonneg _) (by positivity))
              (by linarith) hL0inv_nn (by positivity)
        _ = 2 * (‖L0inv‖ + 1) ^ 2 * ε_d:=by ring
    have hDE_diff:‖DE - (zq (n:=n):(Euc n × Euc n) →L[ℝ] (Euc n × Euc n))‖ ≤
        2 * (‖L0inv‖ + 1) ^ 2 * ε_d:=by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      have h1:((DE - (zq (n:=n):(Euc n × Euc n) →L[ℝ] (Euc n × Euc n))) x).1 = 0:=sub_self _
      have h2:((DE - (zq (n:=n):(Euc n × Euc n) →L[ℝ] (Euc n × Euc n))) x).2 =
          ((((L.symm:q4 n →L[ℝ] q4 n) - L0inv) (qg x)) ⟨1,right_mem_Icc.mpr zero_le_one⟩).1:=by
        change (L.symm (qg x) ⟨1,_⟩).1 - (x.1 + x.2) =
          (L.symm (qg x) ⟨1,_⟩).1 - (L0inv (qg x) ⟨1,_⟩).1
        congr 1
        change x.1 + x.2 = x.1 + qU (qB (qg x)) 1
        simp [qU,qB,qg]
      have hnorm2:‖(((L.symm:q4 n →L[ℝ] q4 n) - L0inv) (qg x) ⟨1,right_mem_Icc.mpr zero_le_one⟩).1‖ ≤
          2 * (‖L0inv‖ + 1) ^ 2 * ε_d * ‖x‖:=by
        calc ‖(((L.symm:q4 n →L[ℝ] q4 n) - L0inv) (qg x) ⟨1,right_mem_Icc.mpr zero_le_one⟩).1‖
            ≤ ‖((L.symm:q4 n →L[ℝ] q4 n) - L0inv) (qg x) ⟨1,right_mem_Icc.mpr zero_le_one⟩‖ :=
              norm_fst_le _
          _≤‖((L.symm:q4 n →L[ℝ] q4 n) - L0inv) (qg x)‖ :=
              BoundedContinuousFunction.norm_coe_le_norm _ _
          _≤‖(L.symm:q4 n →L[ℝ] q4 n) - L0inv‖ * ‖qg x‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _≤(2 * (‖L0inv‖ + 1) ^ 2 * ε_d) * ‖x‖:=by
              have hc:‖qg x‖≤‖x‖:=by
                refine (BoundedContinuousFunction.norm_le (norm_nonneg x)).mpr fun _ => le_rfl
              exact mul_le_mul hLinv_diff hc (norm_nonneg _) (by positivity)
      exact max_le (by rw [h1,norm_zero]; positivity) (by rw [h2]; exact hnorm2)
    have hprod_lt:‖E0inv * ((zq (n:=n):(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) - DE)‖ < 1:=by
      have hrev:‖(zq (n:=n):(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) - DE‖ =
          ‖DE - (zq (n:=n):(Euc n × Euc n) →L[ℝ] (Euc n × Euc n))‖:=by
        rw [show (zq (n:=n):(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) - DE =
          -(DE - (zq (n:=n):(Euc n × Euc n) →L[ℝ] (Euc n × Euc n))) by abel,
          ContinuousLinearMap.opNorm_neg]
      calc ‖E0inv * ((zq (n:=n):(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) - DE)‖
          ≤ ‖E0inv‖ * ‖(zq (n:=n):(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) - DE‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖E0inv‖ * ‖DE - (zq (n:=n):(Euc n × Euc n) →L[ℝ] (Euc n × Euc n))‖:=by rw [hrev]
        _≤‖E0inv‖ * (2 * (‖L0inv‖ + 1) ^ 2 * ε_d):=mul_le_mul_of_nonneg_left hDE_diff hE0inv_nn
        _ < (‖E0inv‖ + 1) * (2 * (‖L0inv‖ + 1) ^ 2 * ε_d):=by
            have:0 < 2 * (‖L0inv‖ + 1) ^ 2 * ε_d:=by positivity
            linarith
        _≤(‖E0inv‖ + 1) * (2 * (‖L0inv‖ + 1) ^ 2 * (4 * (‖L0inv‖ + 1) ^ 2 * (‖E0inv‖ + 1))⁻¹):=by
            gcongr; exact min_le_right _ _
        _ = 1 / 2:=by
            have h1:(‖L0inv‖ + 1:ℝ) ≠ 0:=by linarith
            have h2:(‖E0inv‖ + 1:ℝ) ≠ 0:=by linarith
            field_simp [h1,h2]; ring
        _ < 1:=by norm_num
    have hu1:IsUnit (1 - E0inv * ((zq (n:=n):(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) - DE)) :=
      (Units.oneSub _ hprod_lt).isUnit
    have heq1:1 - E0inv * ((zq (n:=n):(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) - DE) = E0inv * DE:=by
      refine ContinuousLinearMap.ext fun x => ?_
      change x - zq.symm (zq x - DE x) = zq.symm (DE x)
      rw [map_sub,zq.symm_apply_apply]; abel
    rw [heq1] at hu1
    have hE0u:IsUnit (zq (n:=n):(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) :=
      ⟨⟨(zq (n:=n):(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)),E0inv,
        ContinuousLinearMap.ext fun h => zq.apply_symm_apply h,
        ContinuousLinearMap.ext fun h => zq.symm_apply_apply h⟩,rfl⟩
    have hDE_unit:IsUnit DE:=by
      have heq2:(zq (n:=n):(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) * (E0inv * DE) = DE:=by
        rw [← mul_assoc,show (zq (n:=n):(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) * E0inv = 1 by
          exact ContinuousLinearMap.ext fun h => zq.apply_symm_apply h,one_mul]
      rw [← heq2]; exact hE0u.mul hu1
    obtain ⟨u,hu⟩:=hDE_unit
    let LE:(Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n) :=
      { toLinearEquiv :=
          { toFun:=u.val
            invFun:=u.inv
            map_add':=map_add _
            map_smul':=map_smul _
            left_inv:=fun h => congrArg (fun f:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n) => f h) u.inv_val
            right_inv:=fun h => congrArg (fun f:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n) => f h) u.val_inv }
        continuous_toFun:=u.val.continuous
        continuous_invFun:=u.inv.continuous }
    refine ⟨hsrc,LE,?_⟩
    have hLE:(LE:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) = DE :=
      ContinuousLinearMap.ext fun h => congrArg (fun f:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n) => f h) hu
    rw [hLE]; exact hDE_fd
  obtain ⟨r_b,hr_b,hrb_sub⟩:=Metric.continuousAt_iff.mp hgeod_cont r_m hr_m
  let r_v:ℝ:=min r_e r_b
  have hr_v:0 < r_v:=lt_min hr_e hr_b
  let ρ_0:ℝ:=m_g * r_v
  have hρ_0:0 < ρ_0:=mul_pos hm_g hr_v
  have hE0_tgt:(M.a₀,M.a₀)∈M.qA.target:=by
    rw [← M.yL]; exact M.zn.image_mem_toOpenPartialHomeomorph_target
  have hsymm_cont:ContinuousAt M.qA.symm (M.a₀,M.a₀):=M.qA.continuousAt_symm hE0_tgt
  have hsymm0:M.qA.symm (M.a₀,M.a₀) = (M.a₀,0):=by
    have h1:=M.qA.left_inv hE0_src
    have h2:M.qA (M.a₀,0) = (M.a₀,M.a₀):=M.yL
    rwa [h2] at h1
  let r_l:ℝ:=min r_v (ρ_0 / (2 * M_g))
  have hr_l:0 < r_l:=lt_min hr_v (div_pos hρ_0 (by positivity))
  have hpre_E:M.qA.target ∩ M.qA.symm ⁻¹' (ball (M.a₀,(0:Euc n)) r_l)∈𝓝 (M.a₀,M.a₀) :=
    Filter.inter_mem (M.qA.open_target.mem_nhds hE0_tgt)
      (hsymm_cont.preimage_mem_nhds (by rw [hsymm0]; exact ball_mem_nhds _ hr_l))
  obtain ⟨r_n0,hr_n0,hrn0_sub⟩:=Metric.mem_nhds_iff.mp hpre_E
  let r_n:ℝ:=min r_v r_n0
  have hr_n:0 < r_n:=lt_min hr_v hr_n0
  have hrn_rv:r_n≤ r_v:=min_le_left _ _
  have hrn_re:r_n≤ r_e:=hrn_rv.trans (min_le_left _ _)
  have hrn_rm:r_n≤ r_m:=hrn_re.trans hre_rm
  have hball_exp:∀ p∈ball M.a₀ r_n,∀ v:Euc n,M.qe p v < ρ_0 →
      v∈ball (0:Euc n) r_e ∧
      M.exp p v∈ball M.a₀ r_m ∧
      (p,M.exp p v)∈M.qA.target ∧
      M.log p (M.exp p v) = v ∧
      (∃ LE:(Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
        HasStrictFDerivAt M.qA.symm (LE.symm:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p,M.exp p v)) ∧
      ∀ t∈Icc (0:ℝ) 1,M.qy p v t∈ball M.a₀ r_m:=by
    intro p hp v hgn
    have hp_rm:p∈closedBall M.a₀ r_m :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball hrn_rm hp)
    have hnv_lt:‖v‖ < r_v:=by
      have h1:=(hmbd p hp_rm v).1
      have h2:m_g * ‖v‖ < m_g * r_v:=lt_of_le_of_lt h1 hgn
      exact (mul_lt_mul_iff_right₀ hm_g).mp h2
    have hv_rv:v∈ball (0:Euc n) r_v:=by simpa [Metric.mem_ball] using hnv_lt
    have hv_re:v∈ball (0:Euc n) r_e:=Metric.ball_subset_ball (min_le_left _ _) hv_rv
    have hp_re:p∈ball M.a₀ r_e:=Metric.ball_subset_ball hrn_re hp
    obtain ⟨hsrc,LE,hLE⟩:=hE_inv p hp_re v hv_re
    have hpv_rb:(p,v)∈ball (M.a₀,(0:Euc n)) r_b:=by
      rw [Metric.mem_ball,Prod.dist_eq]
      exact max_lt (Metric.ball_subset_ball (hrn_rv.trans (min_le_right _ _)) hp)
        (Metric.ball_subset_ball (min_le_right _ _) hv_rv)
    have hgeod_rm:dist (M.qm p v) M.qH < r_m:=by
      have h1:=@hrb_sub (p,v) (Metric.mem_ball.mp hpv_rb)
      dsimp only at h1
      rwa [hgeod0] at h1
    have htgt_geod:=(hrg p (Metric.ball_subset_ball hre_rg hp_re) v (Metric.ball_subset_ball hre_rg hv_re)).1
    have hγ_ball:∀ t∈Icc (0:ℝ) 1,M.qy p v t∈ball M.a₀ r_m:=fun t ht => by
      have h1:=(M.z9 htgt_geod ⟨t,ht⟩).1
      rw [← h1]
      show dist (M.qm p v ⟨t,ht⟩).1 M.a₀ < r_m
      calc dist (M.qm p v ⟨t,ht⟩).1 M.a₀
          ≤ dist (M.qm p v ⟨t,ht⟩) (M.qH ⟨t,ht⟩):=by
            simpa [dist_eq_norm,qH,qg] using norm_fst_le (M.qm p v ⟨t,ht⟩ - M.qH ⟨t,ht⟩)
        _≤ dist (M.qm p v) M.qH:=BoundedContinuousFunction.dist_coe_le_dist _
        _ < r_m:=hgeod_rm
    have hexp_ball:M.exp p v∈ball M.a₀ r_m:=by
      rw [← M.kz htgt_geod]; exact hγ_ball 1 (right_mem_Icc.mpr zero_le_one)
    have htgt_E:(p,M.exp p v)∈M.qA.target:=M.qA.map_source hsrc
    have hleft_E:M.qA.symm (p,M.exp p v) = (p,v):=M.qA.left_inv hsrc
    have hlog_eq:M.log p (M.exp p v) = v:=congrArg Prod.snd hleft_E
    have hsymm_fd:HasStrictFDerivAt M.qA.symm (LE.symm:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p,M.exp p v):=by
      have hfd':HasStrictFDerivAt M.EMap (LE:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n))
          (M.qA.symm (p,M.exp p v)):=by rw [hleft_E]; exact hLE
      exact M.qA.hasStrictFDerivAt_symm htgt_E hfd'
    exact ⟨hv_re,hexp_ball,htgt_E,hlog_eq,⟨LE,hsymm_fd⟩,hγ_ball⟩
  refine ⟨r_g,r_m,r_e,r_n,ρ_0,m_g,M_g,L_g,
    hr_g,hr_m,hr_e,hr_n,hρ_0,hm_g,hM_g,hL_g,
    hrm_lt,hrn_re,hre_rm,hrm_rg,hmbd,hmlip,hrg,hE_inv,hball_exp,?_⟩
  intro p hp q hq
  have hpq_rn0:(p,q)∈ball (M.a₀,M.a₀) r_n0:=by
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt (Metric.ball_subset_ball (min_le_right _ _) hp) (Metric.ball_subset_ball (min_le_right _ _) hq)
  obtain ⟨htgt_E,hsymm_ball⟩:=hrn0_sub hpq_rn0
  have hsymm_fst:(M.qA.symm (p,q)).1 = p:=by
    have h1:=M.qA.right_inv htgt_E
    exact congrArg Prod.fst h1
  have hexp_log:M.exp p (M.log p q) = q:=by
    have h1:=M.qA.right_inv htgt_E
    have h2:M.qA.symm (p,q) = (p,M.log p q):=Prod.ext hsymm_fst rfl
    rw [h2] at h1
    exact congrArg Prod.snd h1
  have hlog_rl:M.log p q∈ball (0:Euc n) r_l:=by
    have h1:dist (M.qA.symm (p,q)).2 (0:Euc n) < r_l :=
      (by simpa [dist_eq_norm] using norm_snd_le (M.qA.symm (p,q) - (M.a₀,(0:Euc n))) :
        dist (M.qA.symm (p,q)).2 0≤ dist (M.qA.symm (p,q)) (M.a₀,0)).trans_lt hsymm_ball
    exact h1
  have hlog_re:M.log p q∈ball (0:Euc n) r_e :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hlog_rl
  have hgn_half:M.qe p (M.log p q) < ρ_0 / 2:=by
    have hp_rm:p∈closedBall M.a₀ r_m :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball hrn_rm hp)
    have hnorm_lt:‖M.log p q‖ < ρ_0 / (2 * M_g):=by
      have h1:dist (M.log p q) 0 < ρ_0 / (2 * M_g):=Metric.ball_subset_ball (min_le_right _ _) hlog_rl
      simpa [dist_zero_right] using h1
    calc M.qe p (M.log p q)≤ M_g * ‖M.log p q‖:=(hmbd p hp_rm _).2
      _ < M_g * (ρ_0 / (2 * M_g)):=mul_lt_mul_of_pos_left hnorm_lt hM_g
      _ = ρ_0 / 2:=by field_simp [hM_g.ne']
  have hrev_eq:M.qw q (M.log q p) 1 = -M.log p q:=by
    have hp_rg:p∈ball M.a₀ r_g:=Metric.ball_subset_ball (hrn_rm.trans hrm_rg) hp
    have hv_rg:M.log p q∈ball (0:Euc n) r_g:=Metric.ball_subset_ball hre_rg hlog_re
    obtain ⟨htgt_g,hU_g,_,_,hrev_src⟩:=hrg p hp_rg (M.log p q) hv_rg
    obtain ⟨_,hexp_rev,hξ_rev⟩:=M.Z6 htgt_g hU_g hrev_src
    rw [hexp_log] at hexp_rev hξ_rev
    set w:Euc n:=M.qw p (M.log p q) 1
    have hgn_w:M.qe q (-w) < ρ_0:=by
      have hcs:=M.w5 htgt_g hU_g (right_mem_Icc.mpr zero_le_one)
      rw [M.kz htgt_g,hexp_log] at hcs
      have hgn_eq:M.qe q (-w) = M.qe p (M.log p q):=by
        simp only [qe,M.inner_neg_left,M.inner_neg_right,neg_neg,w,hcs]
      rw [hgn_eq]
      linarith
    have hlog_qp:M.log q p = -w:=by
      have h1:=(hball_exp q hq (-w) hgn_w).2.2.2.1
      rwa [hexp_rev] at h1
    rw [hlog_qp]
    exact hξ_rev
  obtain ⟨_,_,_,_,hsymm_fd,_⟩:=hball_exp p hp (M.log p q) (by linarith)
  rw [hexp_log] at hsymm_fd
  exact ⟨htgt_E,hlog_re,hgn_half,hexp_log,hrev_eq,hsymm_fd⟩
end qt
end GeodesicFlow
end zr
namespace zr
open Metric Set Filter Topology MeasureTheory Manifold intervalIntegral
open scoped Manifold ContDiff Bundle ENNReal RealInnerProductSpace Classical
section PullbackMetric
lemma yW {n:ℕ} {X:Type w} [MetricSpace X]
    [ChartedSpace (Euc n) X] [IsManifold (𝓡 n) ∞ X]
    [hRB:Bundle.RiemannianBundle (fun x:X => TangentSpace (𝓡 n) x)]
    [hCRB:IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (fun x:X => TangentSpace (𝓡 n) x)]
    (x₀:X) :
    let φ:=chartAt (Euc n) x₀
    let a₀:=φ x₀
    let g:Euc n → Fin n → Fin n → ℝ:=fun y i j =>
      ⟪(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) (qt.e i),
       (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) (qt.e j)⟫
    ∃ r₁ > 0,ball a₀ r₁⊆φ.target ∧
      (∀ i j,ContDiffOn ℝ 3 (fun y => g y i j) (ball a₀ r₁)) ∧
      (∀ y∈ball a₀ r₁,∀ i j,g y i j = g y j i) ∧
      (∀ y∈ball a₀ r₁,∀ u v:Euc n,
        ∑ i,∑ j,g y i j * u.ofLp i * v.ofLp j =
          ⟪(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) u,
           (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) v⟫) ∧
      (∀ y∈ball a₀ r₁,∀ v:Euc n,v ≠ 0 →
        0 < ∑ i,∑ j,g y i j * v.ofLp i * v.ofLp j):=by
  intro φ a₀ g
  obtain ⟨gX,hgX_mdiff,hgX_inner⟩:=hCRB.exists_contMDiff
  have hX:=(contMDiffAt_hom_bundle _ (x₀:=x₀)).mp (hgX_mdiff x₀)
  let T:=trivializationAt (Euc n →L[ℝ] ℝ) (fun b => TangentSpace (𝓡 n) b →L[ℝ] ℝ) x₀
  let Gchart:X → Euc n →L[ℝ] Euc n →L[ℝ] ℝ:=fun x =>
    ContinuousLinearMap.inCoordinates (Euc n) (TangentSpace (𝓡 n))
      (Euc n →L[ℝ] ℝ) (fun b => TangentSpace (𝓡 n) b →L[ℝ] ℝ) x₀ x x₀ x (gX x)
  have hGchart_md:ContMDiffAt (𝓡 n) 𝓘(ℝ,Euc n →L[ℝ] Euc n →L[ℝ] ℝ) ∞ Gchart x₀:=hX.2
  have hGchart_val:∀ x∈φ.source,∀ u v:Euc n,
      Gchart x u v =
        ⟪(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ x u,
         (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ x v⟫:=by
    intro x hx u v
    have hbx:x∈T.baseSet:=by
      change x∈φ.source ∩ Set.univ
      exact ⟨hx,trivial⟩
    have hL:(T.continuousLinearMapAt ℝ x
        ((gX x) ((trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ x u))) v =
        (gX x) ((trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ x u)
          ((trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ x v):=by
      rw [Bundle.Trivialization.continuousLinearMapAt_apply,
        Bundle.Trivialization.coe_linearMapAt_of_mem _ hbx]
      change (ContinuousLinearMap.inCoordinates (Euc n) (TangentSpace (𝓡 n)) ℝ (Bundle.Trivial X ℝ)
        x₀ x x₀ x ((gX x) ((trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ x u))) v = _
      simp [ContinuousLinearMap.inCoordinates]
    have hGeq:Gchart x u v =
        (T.continuousLinearMapAt ℝ x
          ((gX x) ((trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ x u))) v:=by
      simp [Gchart,ContinuousLinearMap.inCoordinates,T]
    rw [hGeq,hL,← hgX_inner]
  have hcomp_cd:ContDiffAt ℝ 3 (fun y:Euc n => Gchart (φ.symm y)) a₀:=by
    have hle:(3:WithTop ℕ∞)≤(∞ : WithTop ℕ∞):=by
      change ((3:ℕ∞):WithTop ℕ∞)≤((⊤ : ℕ∞):WithTop ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top
    have h1:ContMDiffAt (𝓡 n) 𝓘(ℝ,Euc n →L[ℝ] Euc n →L[ℝ] ℝ) 3 Gchart x₀:=hGchart_md.of_le hle
    have h2:ContMDiffAt (𝓡 n) (𝓡 n) 3 φ.symm a₀:=by
      have ha₀:a₀∈(extChartAt (𝓡 n) x₀).target:=mem_extChartAt_target x₀
      have hOn:=contMDiffOn_extChartAt_symm (I:=𝓡 n) (n:=(∞ : WithTop ℕ∞)) x₀ a₀ ha₀
      have hmem:(extChartAt (𝓡 n) x₀).target∈𝓝 a₀:=by
        simpa [extChartAt_target] using φ.open_target.mem_nhds (mem_chart_target (Euc n) x₀)
      exact (hOn.contMDiffAt hmem).of_le hle
    have h3:ContMDiffAt (𝓡 n) 𝓘(ℝ,Euc n →L[ℝ] Euc n →L[ℝ] ℝ) 3 (Gchart ∘ φ.symm) a₀:=by
      have hsymm:φ.symm a₀ = x₀:=φ.left_inv (mem_chart_source (Euc n) x₀)
      exact (hsymm ▸ h1).comp a₀ h2
    exact contMDiffAt_iff_contDiffAt.mp h3
  obtain ⟨u,hu_nhds,hu_cd⟩:=hcomp_cd.contDiffOn le_rfl (by simp)
  have hmem:u ∩ φ.target∈𝓝 a₀ :=
    Filter.inter_mem hu_nhds (φ.open_target.mem_nhds (mem_chart_target (Euc n) x₀))
  obtain ⟨r₁,hr₁,hr₁_sub⟩:=Metric.mem_nhds_iff.mp hmem
  have hr₁_tgt:ball a₀ r₁⊆φ.target:=fun y hy => (hr₁_sub hy).2
  have hr₁_u:ball a₀ r₁⊆u:=fun y hy => (hr₁_sub hy).1
  have hinner_eq:∀ y∈ball a₀ r₁,∀ u v:Euc n,
      ∑ i,∑ j,g y i j * u.ofLp i * v.ofLp j =
        ⟪(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) u,
         (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) v⟫:=by
    intro y hy u v
    have hu_exp:u = ∑ i,u.ofLp i•qt.e i:=by ext m; simp [qt.e,Pi.single_apply]
    have hv_exp:v = ∑ j,v.ofLp j•qt.e j:=by ext m; simp [qt.e,Pi.single_apply]
    conv_rhs => rw [hu_exp,hv_exp]
    simp only [map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,g]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine ⟨r₁,hr₁,hr₁_tgt,?_,?_,hinner_eq,?_⟩
  · intro i j
    have heval:ContDiffOn ℝ 3 (fun y => Gchart (φ.symm y) (qt.e i) (qt.e j)) (ball a₀ r₁) :=
      ((hu_cd.mono hr₁_u).clm_apply contDiffOn_const).clm_apply contDiffOn_const
    refine heval.congr fun y hy => ?_
    exact (hGchart_val (φ.symm y) (φ.map_target (hr₁_tgt hy)) (qt.e i) (qt.e j)).symm
  · intro y _ i j; exact real_inner_comm _ _
  · intro y hy v hv
    rw [hinner_eq y hy v v]
    have hsrc:φ.symm y∈φ.source:=φ.map_target (hr₁_tgt hy)
    have hne:(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) v ≠ 0:=by
      intro h0
      have hinv:=(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).continuousLinearMapAt_symmL
        (R:=ℝ) (by simpa [TangentBundle.trivializationAt_baseSet] using hsrc) v
      rw [h0,map_zero] at hinv
      exact hv hinv.symm
    exact real_inner_self_pos.mpr hne
lemma jo {n:ℕ} {X:Type w} [MetricSpace X]
    [ChartedSpace (Euc n) X] [IsManifold (𝓡 n) ∞ X]
    [Bundle.RiemannianBundle (fun x:X => TangentSpace (𝓡 n) x)]
    (x₀:X) (M:qt n)
    (_hMa:M.a₀ = chartAt (Euc n) x₀ x₀)
    (htgt:ball M.a₀ M.r₁⊆(chartAt (Euc n) x₀).target)
    (hinner:∀ y∈ball M.a₀ M.r₁,∀ u v:Euc n,
      M.inner y u v =
        ⟪(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ ((chartAt (Euc n) x₀).symm y) u,
         (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ ((chartAt (Euc n) x₀).symm y) v⟫)
    {a b:ℝ} (hab:a < b) {η:ℝ → Euc n}
    (hη_cd:ContDiffOn ℝ 1 η (Icc a b))
    (hη_ball:∀ t∈Icc a b,η t∈ball M.a₀ M.r₁)
    {t:ℝ} (ht:t∈Icc a b) :
    ‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 n) ((chartAt (Euc n) x₀).symm ∘ η) (Icc a b) t 1‖ₑ =
      ENNReal.ofReal (M.qe (η t) (derivWithin η (Icc a b) t)):=by
  let φ:=chartAt (Euc n) x₀
  have hηt:η t∈ball M.a₀ M.r₁:=hη_ball t ht
  have hηt_tgt:η t∈(extChartAt (𝓡 n) x₀).target:=by
    simpa [extChartAt_target] using htgt hηt
  have hsrc:φ.symm (η t)∈φ.source:=φ.map_target (htgt hηt)
  have hcomp:mfderivWithin 𝓘(ℝ,ℝ) (𝓡 n) ((extChartAt (𝓡 n) x₀).symm ∘ η) (Icc a b) t =
      (mfderivWithin (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x₀).symm (range (𝓡 n)) (η t)) ∘L
        (mfderivWithin 𝓘(ℝ,ℝ) (𝓡 n) η (Icc a b) t):=by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm hηt_tgt
    · rw [mdifferentiableWithinAt_iff_differentiableWithinAt]
      exact hη_cd.differentiableOn one_ne_zero t ht
    · intro s _; simp
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc hab t ht
  have h1:mfderivWithin 𝓘(ℝ,ℝ) (𝓡 n) (φ.symm ∘ η) (Icc a b) t 1 =
      (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm (η t)) (derivWithin η (Icc a b) t):=by
    have hcomp1:mfderivWithin 𝓘(ℝ,ℝ) (𝓡 n) ((extChartAt (𝓡 n) x₀).symm ∘ η) (Icc a b) t 1 =
        (mfderivWithin (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x₀).symm (range (𝓡 n)) (η t))
          (mfderivWithin 𝓘(ℝ,ℝ) (𝓡 n) η (Icc a b) t 1):=by
      rw [hcomp,ContinuousLinearMap.comp_apply]
    change mfderivWithin 𝓘(ℝ,ℝ) (𝓡 n) ((extChartAt (𝓡 n) x₀).symm ∘ η) (Icc a b) t 1 = _
    rw [hcomp1]
    have hη1:mfderivWithin 𝓘(ℝ,ℝ) (𝓡 n) η (Icc a b) t 1 = derivWithin η (Icc a b) t:=by
      rw [mfderivWithin_eq_fderivWithin,← fderivWithin_derivWithin]; rfl
    rw [hη1]
    have hsymm_eq:=TangentBundle.symmL_trivializationAt (I:=𝓡 n) (x₀:=x₀) (x:=φ.symm (η t)) hsrc
    have hleft:extChartAt (𝓡 n) x₀ (φ.symm (η t)) = η t:=by
      change φ (φ.symm (η t)) = η t; exact φ.right_inv (htgt hηt)
    rw [hleft] at hsymm_eq
    exact (congrArg (fun L:Euc n →L[ℝ] TangentSpace (𝓡 n) (φ.symm (η t)) =>
      L (derivWithin η (Icc a b) t)) hsymm_eq).symm
  rw [h1]
  have hnorm:‖(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm (η t))
      (derivWithin η (Icc a b) t)‖ = M.qe (η t) (derivWithin η (Icc a b) t):=by
    rw [norm_eq_sqrt_real_inner,← hinner (η t) hηt _ _]; rfl
  rw [← ofReal_norm,hnorm]
lemma jY {n:ℕ} (_hn:0 < n) {X:Type w} [MetricSpace X]
    [ChartedSpace (Euc n) X] [IsManifold (𝓡 n) ∞ X]
    [Bundle.RiemannianBundle (fun x:X => TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (fun x:X => TangentSpace (𝓡 n) x)]
    [hRM:IsRiemannianManifold (𝓡 n) X]
    (x₀:X) (M:qt n)
    (hMa:M.a₀ = chartAt (Euc n) x₀ x₀)
    (htgt:ball M.a₀ M.r₁⊆(chartAt (Euc n) x₀).target)
    (hinner:∀ y∈ball M.a₀ M.r₁,∀ u v:Euc n,
      M.inner y u v =
        ⟪(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ ((chartAt (Euc n) x₀).symm y) u,
         (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ ((chartAt (Euc n) x₀).symm y) v⟫)
    {r_g r_m r_e r_n ρ_0 m_g M_g:ℝ}
    (hr_g:0 < r_g) (_hr_m:0 < r_m) (_hr_e:0 < r_e) (_hr_n:0 < r_n) (hρ_0:0 < ρ_0)
    (hrm_lt:r_m < M.r₁) (hrn_re:r_n≤ r_e) (hre_rm:r_e≤ r_m) (hrm_rg:r_m≤ r_g)
    (hm_g:0 < m_g)
    (hmbd:∀ y∈closedBall M.a₀ r_m,∀ w:Euc n,m_g * ‖w‖≤ M.qe y w∧M.qe y w≤ M_g * ‖w‖)
    (hrg:∀ p∈ball M.a₀ r_g,∀ v∈ball (0:Euc n) r_g,
      qg (p,v)∈M.qh.target ∧
      M.qm p v∈M.U_V ∧
      (∃ L:q4 n ≃L[ℝ] q4 n,
        (L:q4 n →L[ℝ] q4 n) = M.z3 (M.qm p v) ∧
        HasStrictFDerivAt M.qh.symm (L.symm:q4 n →L[ℝ] q4 n) (qg (p,v))) ∧
      (∀ s (hs:s∈Icc (0:ℝ) 1),qt.wP (M.qm p v) s hs∈M.qh.source) ∧
      qt.kH (M.qm p v)∈M.qh.source)
    (hball_exp:∀ p∈ball M.a₀ r_n,∀ v:Euc n,M.qe p v < ρ_0 →
      v∈ball (0:Euc n) r_e ∧
      M.exp p v∈ball M.a₀ r_m ∧
      (p,M.exp p v)∈M.qA.target ∧
      M.log p (M.exp p v) = v ∧
      (∃ LE:(Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
        HasStrictFDerivAt M.qA.symm (LE.symm:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p,M.exp p v)) ∧
      ∀ t∈Icc (0:ℝ) 1,M.qy p v t∈ball M.a₀ r_m)
    (hball_log:∀ p∈ball M.a₀ r_n,∀ q∈ball M.a₀ r_n,
      (p,q)∈M.qA.target ∧
      M.log p q∈ball (0:Euc n) r_e ∧
      M.qe p (M.log p q) < ρ_0 / 2 ∧
      M.exp p (M.log p q) = q ∧
      M.qw q (M.log q p) 1 = -M.log p q ∧
      ∃ LE:(Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
        HasStrictFDerivAt M.qA.symm (LE.symm:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p,q))
    {p q:Euc n} (hp:p∈ball M.a₀ r_n) (hq:q∈ball M.a₀ r_n) :
    dist ((chartAt (Euc n) x₀).symm p) ((chartAt (Euc n) x₀).symm q) = M.qe p (M.log p q):=by
  let φ:=chartAt (Euc n) x₀
  obtain ⟨htgt_pq,hlog_re,hgn_half,hexp_log,_,_⟩:=hball_log p hp q hq
  set v:Euc n:=M.log p q
  have hp_rm:p∈ball M.a₀ r_m:=Metric.ball_subset_ball (hrn_re.trans hre_rm) hp
  have hp_r1:p∈ball M.a₀ M.r₁:=Metric.ball_subset_ball hrm_lt.le hp_rm
  have hp_rg:p∈ball M.a₀ r_g:=Metric.ball_subset_ball hrm_rg hp_rm
  have hv_rg:v∈ball (0:Euc n) r_g:=Metric.ball_subset_ball (hre_rm.trans hrm_rg) hlog_re
  obtain ⟨htgt_g,hU_g,_,_,_⟩:=hrg p hp_rg v hv_rg
  have hupper:dist (φ.symm p) (φ.symm q)≤ M.qe p v:=by
    have hγ_cd:ContDiffOn ℝ 1 (M.qy p v) (Icc 0 1):=by
      rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
      refine ⟨fun t ht => (M.qW htgt_g ht).differentiableAt.differentiableWithinAt,?_⟩
      have heq:EqOn (derivWithin (M.qy p v) (Icc 0 1)) (M.qw p v) (Icc 0 1):=fun t ht =>
        (M.qW htgt_g ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
      have hξ_cont:ContinuousOn (M.qw p v) (Icc 0 1):=by
        have hc:Continuous (M.qw p v) :=
          continuous_const.sub (continuous_iff_continuousAt.mpr fun s =>
            (zX (M.zv (M.qm p v)) s).continuousAt)
        exact hc.continuousOn
      exact hξ_cont.congr heq
    have hγ_ball:∀ t∈Icc (0:ℝ) 1,M.qy p v t∈ball M.a₀ M.r₁:=fun t ht =>
      Metric.ball_subset_ball hrm_lt.le ((hball_exp p hp v (by linarith)).2.2.2.2.2 t ht)
    have hcmd:ContMDiffOn 𝓘(ℝ,ℝ) (𝓡 n) 1 (φ.symm ∘ M.qy p v) (Icc 0 1):=by
      refine (contMDiffOn_extChartAt_symm (I:=𝓡 n) x₀).comp
        (contMDiffOn_iff_contDiffOn.mpr hγ_cd) fun t ht => ?_
      simpa [extChartAt_target] using htgt (hγ_ball t ht)
    have hed:edist (φ.symm p) (φ.symm q)≤ pathELength (𝓡 n) (φ.symm ∘ M.qy p v) 0 1:=by
      rw [hRM.out]
      exact riemannianEDist_le_pathELength hcmd
        (by simp [M.zs]) (by simp [M.kz htgt_g,hexp_log]) zero_le_one
    have hlen:pathELength (𝓡 n) (φ.symm ∘ M.qy p v) 0 1 = ENNReal.ofReal (M.qe p v):=by
      rw [pathELength_eq_lintegral_mfderivWithin_Icc]
      have hcongr:∀ t∈Icc (0:ℝ) 1,
          ‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 n) (φ.symm ∘ M.qy p v) (Icc 0 1) t 1‖ₑ =
            ENNReal.ofReal (M.qe p v):=fun t ht => by
        rw [jo x₀ M hMa htgt hinner zero_lt_one hγ_cd hγ_ball ht]
        have hder:derivWithin (M.qy p v) (Icc 0 1) t = M.qw p v t :=
          (M.qW htgt_g ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
        rw [hder]
        congr 1
        simp only [qt.qe,M.w5 htgt_g hU_g ht]
      rw [setLIntegral_congr_fun measurableSet_Icc hcongr,lintegral_const,Measure.restrict_apply_univ,
        Real.volume_Icc,sub_zero,ENNReal.ofReal_one,mul_one]
    rw [hlen,edist_dist] at hed
    exact (ENNReal.ofReal_le_ofReal_iff (M.zD _ _)).mp hed
  have hlower:M.qe p v≤ dist (φ.symm p) (φ.symm q):=by
    by_contra hlt
    push Not at hlt
    let L':ℝ:=(dist (φ.symm p) (φ.symm q) + M.qe p v) / 2
    have hL'_gt:dist (φ.symm p) (φ.symm q) < L':=by dsimp [L']; linarith
    have hL'_lt:L' < M.qe p v:=by dsimp [L']; linarith
    have hL'_pos:0 < L':=lt_of_le_of_lt dist_nonneg hL'_gt
    have hed_lt:riemannianEDist (𝓡 n) (φ.symm p) (φ.symm q) < ENNReal.ofReal L':=by
      rw [← hRM.out,edist_dist]
      exact ENNReal.ofReal_lt_ofReal_iff hL'_pos |>.mpr hL'_gt
    obtain ⟨γ,hγ0,hγ1,hγ_cmd_glob,hγ_len,-,-⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hed_lt zero_lt_one
    have hγ_cmd:ContMDiffOn 𝓘(ℝ,ℝ) (𝓡 n) 1 γ (Icc 0 1):=hγ_cmd_glob.contMDiffOn
    let V_p:Set (Euc n):=M.exp p '' {w:Euc n | M.qe p w < ρ_0}
    let W_p:Set X:=φ.symm '' V_p
    have hVp_sub:V_p⊆ball M.a₀ r_m:=by
      rintro y ⟨w,hw,rfl⟩; exact (hball_exp p hp w hw).2.1
    have hVp_open:IsOpen V_p:=by
      rw [isOpen_iff_mem_nhds]
      rintro y ⟨w,hw,rfl⟩
      obtain ⟨_,_,htgt_y,hlog_y,_,_⟩:=hball_exp p hp w hw
      have hcont_log:ContinuousAt (fun z:Euc n => M.qe p (M.log p z)) (M.exp p w):=by
        have h1:ContinuousAt (fun z:Euc n => M.log p z) (M.exp p w) :=
          continuous_snd.continuousAt.comp
            ((M.qA.continuousAt_symm htgt_y).comp (continuousAt_const.prodMk continuousAt_id))
        have h2:Continuous (fun u:Euc n => M.qe p u):=by
          refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
          exact (continuous_const.mul (EuclideanSpace.proj i).continuous).mul (EuclideanSpace.proj j).continuous
        exact h2.continuousAt.comp h1
      have hnhds1:(fun z:Euc n => (p,z)) ⁻¹' M.qA.target∈𝓝 (M.exp p w) :=
        (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds (M.qA.open_target.mem_nhds htgt_y)
      have hnhds2:(fun z:Euc n => M.qe p (M.log p z)) ⁻¹' Iio ρ_0∈𝓝 (M.exp p w) :=
        hcont_log.preimage_mem_nhds (isOpen_Iio.mem_nhds (by rwa [hlog_y]))
      filter_upwards [Filter.inter_mem hnhds1 hnhds2] with z ⟨hz_tgt,hz_gn⟩
      have hfst:(M.qA.symm (p,z)).1 = p:=congrArg Prod.fst (M.qA.right_inv hz_tgt)
      have hexp_z:M.exp p (M.log p z) = z:=by
        have h1:=M.qA.right_inv hz_tgt
        have h2:M.qA.symm (p,z) = (p,M.log p z):=Prod.ext hfst rfl
        rw [h2] at h1
        exact congrArg Prod.snd h1
      exact ⟨M.log p z,hz_gn,hexp_z⟩
    have hWp_open:IsOpen W_p:=by
      have hsub_tgt:V_p⊆φ.target:=hVp_sub.trans ((Metric.ball_subset_ball hrm_lt.le).trans htgt)
      have heq:W_p = φ.source ∩ φ ⁻¹' V_p:=by
        ext x; constructor
        · rintro ⟨y,hy,rfl⟩
          exact ⟨φ.map_target (hsub_tgt hy),by simpa [φ.right_inv (hsub_tgt hy)] using hy⟩
        · rintro ⟨hx,hφx⟩
          exact ⟨φ x,hφx,φ.left_inv hx⟩
      rw [heq]
      exact φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source hVp_open
    have hradial_bound:∀ b∈Icc (0:ℝ) 1,(∀ t∈Icc (0:ℝ) b,γ t∈W_p) →
        M.qe p (M.log p (φ (γ b)))≤ L':=by
      intro b hb hγ_in
      rcases hb.1.eq_or_lt with rfl | hb_pos
      · have hφ0 : φ (γ 0) = p := by rw [hγ0]; exact φ.right_inv (htgt hp_r1)
        have hlog_pp:M.log p p = 0:=by
          have h1:=(hball_exp p hp 0 (by simpa [M.ki] using hρ_0)).2.2.2.1
          have h0:M.exp p 0 = p:=by
            have htgt0:=(hrg p hp_rg 0 (mem_ball_self hr_g)).1
            have hU0:=(hrg p hp_rg 0 (mem_ball_self hr_g)).2.1
            have hhom:=M.wZ htgt0 hU0 (left_mem_Icc.mpr zero_le_one)
              ((hrg p hp_rg 0 (mem_ball_self hr_g)).2.2.2.1 0 (left_mem_Icc.mpr zero_le_one))
            simpa [M.zs] using hhom
          rwa [h0] at h1
        rw [hφ0,hlog_pp,M.ki]; exact hL'_pos.le
      let η:ℝ → Euc n:=φ ∘ γ
      have hη_in_Vp:∀ t∈Icc (0:ℝ) b,η t∈V_p:=fun t ht => by
        obtain ⟨y,hy,hxy⟩:=hγ_in t ht
        have hy_tgt:y∈φ.target:=htgt (Metric.ball_subset_ball hrm_lt.le (hVp_sub hy))
        change φ (γ t)∈V_p; rw [← hxy,φ.right_inv hy_tgt]; exact hy
      have hη_ball:∀ t∈Icc (0:ℝ) b,η t∈ball M.a₀ M.r₁:=fun t ht =>
        Metric.ball_subset_ball hrm_lt.le (hVp_sub (hη_in_Vp t ht))
      have hγ_src:∀ t∈Icc (0:ℝ) b,γ t∈φ.source:=fun t ht => by
        obtain ⟨y,hy,hxy⟩:=hγ_in t ht
        rw [← hxy]; exact φ.map_target (htgt (Metric.ball_subset_ball hrm_lt.le (hVp_sub hy)))
      have hη_cd:ContDiffOn ℝ 1 η (Icc 0 b):=by
        rw [← contMDiffOn_iff_contDiffOn]
        exact (contMDiffOn_extChartAt (I:=𝓡 n) (x:=x₀)).comp
          (hγ_cmd.mono (Icc_subset_Icc_right hb.2)) fun t ht => by simpa [extChartAt_source] using hγ_src t ht
      let u:ℝ → Euc n:=fun t => M.log p (η t)
      have hu_prop:∀ t∈Icc (0:ℝ) b,M.qe p (u t) < ρ_0∧M.exp p (u t) = η t ∧
          (∃ LE:(Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
            HasStrictFDerivAt M.qA.symm (LE.symm:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p,η t)):=by
        intro t ht
        obtain ⟨w,hw,hwy⟩:=hη_in_Vp t ht
        obtain ⟨_,_,_,hlog_w,hsymm_w,_⟩:=hball_exp p hp w hw
        have huw:u t = w:=by simp only [u,← hwy,hlog_w]
        rw [huw]; exact ⟨hw,hwy,by rwa [hwy] at hsymm_w⟩
      have hu_deriv:∀ t∈Icc (0:ℝ) b,∃ u':Euc n,
          HasDerivWithinAt u u' (Icc 0 b) t ∧
          fderiv ℝ (M.exp p) (u t) u' = derivWithin η (Icc 0 b) t:=by
        intro t ht
        obtain ⟨hu_gn,hu_exp,LE,hLE⟩:=hu_prop t ht
        have hη_d:HasDerivWithinAt η (derivWithin η (Icc 0 b) t) (Icc 0 b) t :=
          (hη_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt
        have hpair_d:HasDerivWithinAt (fun s => (p,η s)) ((0:Euc n),derivWithin η (Icc 0 b) t) (Icc 0 b) t :=
          (hasDerivWithinAt_const t (Icc 0 b) p).prodMk hη_d
        have hlog_fd:HasFDerivAt (fun y:Euc n => M.log p y)
            ((ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp
              ((LE.symm:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)).comp
                (ContinuousLinearMap.inr ℝ (Euc n) (Euc n)))) (η t):=by
          have h1:=hLE.hasFDerivAt.comp (η t)
            ((hasFDerivAt_const p (η t)).prodMk (hasFDerivAt_id (η t)))
          have h2:=(ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).hasFDerivAt.comp (η t) h1
          have hL:((ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp
              ((LE.symm:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)).comp
                ((0:Euc n →L[ℝ] Euc n).prod (ContinuousLinearMap.id ℝ (Euc n))))) =
              ((ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp
                ((LE.symm:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)).comp
                  (ContinuousLinearMap.inr ℝ (Euc n) (Euc n)))) :=
            ContinuousLinearMap.ext fun _ => rfl
          rwa [hL] at h2
        let u':Euc n:=(LE.symm (0,derivWithin η (Icc 0 b) t)).2
        have hud:HasDerivWithinAt u u' (Icc 0 b) t:=hlog_fd.comp_hasDerivWithinAt t hη_d
        refine ⟨u',hud,?_⟩
        have hu_re:u t∈ball (0:Euc n) r_e:=(hball_exp p hp (u t) hu_gn).1
        have hu_rg:u t∈ball (0:Euc n) r_g:=Metric.ball_subset_ball (hre_rm.trans hrm_rg) hu_re
        have hexp_fd:HasFDerivAt (M.exp p) (fderiv ℝ (M.exp p) (u t)) (u t) :=
          (M.gauss_lemma hrg hp_rg hu_rg u').1.hasFDerivAt
        have hcomp_d:HasDerivWithinAt (fun s => M.exp p (u s)) (fderiv ℝ (M.exp p) (u t) u') (Icc 0 b) t :=
          hexp_fd.comp_hasDerivWithinAt t hud
        have hcomp_eq:HasDerivWithinAt η (fderiv ℝ (M.exp p) (u t) u') (Icc 0 b) t :=
          hcomp_d.congr (fun s hs => (hu_prop s hs).2.1.symm) (hu_exp.symm)
        exact (uniqueDiffOn_Icc hb_pos t ht).eq_deriv _ hcomp_eq hη_d
      suffices hε_bd:∀ ε > 0,M.qe p (u b)≤ L' + ε by
        by_contra hgt; push Not at hgt
        change L' < M.qe p (u b) at hgt
        have h1:=hε_bd ((M.qe p (u b) - L') / 2) (by linarith)
        linarith
      intro ε hε
      let fε:ℝ → ℝ:=fun t => Real.sqrt (M.inner p (u t) (u t) + ε ^ 2)
      have hfε_deriv:∀ t∈Icc (0:ℝ) b,∃ d:ℝ,
          HasDerivWithinAt fε d (Icc 0 b) t∧d≤ M.qe (η t) (derivWithin η (Icc 0 b) t):=by
        intro t ht
        obtain ⟨u',hu',hexp_u'⟩:=hu_deriv t ht
        obtain ⟨hu_gn,hu_exp,_⟩:=hu_prop t ht
        have hu_re:u t∈ball (0:Euc n) r_e:=(hball_exp p hp (u t) hu_gn).1
        have hu_rg:u t∈ball (0:Euc n) r_g:=Metric.ball_subset_ball (hre_rm.trans hrm_rg) hu_re
        obtain ⟨_,hrad,hgauss⟩:=M.gauss_lemma hrg hp_rg hu_rg u'
        have hinner_d:HasDerivWithinAt (fun s => M.inner p (u s) (u s) + ε ^ 2)
            (2 * M.inner p (u t) u') (Icc 0 b) t:=by
          have hcoord:∀ i:Fin n,HasDerivWithinAt (fun s => (u s).ofLp i) (u'.ofLp i) (Icc 0 b) t :=
            fun i => (EuclideanSpace.proj i:Euc n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t hu'
          have hsum:HasDerivWithinAt (fun s => M.inner p (u s) (u s))
              (∑ i,∑ j,(M.g p i j * u'.ofLp i * (u t).ofLp j + M.g p i j * (u t).ofLp i * u'.ofLp j))
              (Icc 0 b) t:=by
            refine HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ => ?_
            have h1:=((hasDerivWithinAt_const t (Icc 0 b) (M.g p i j)).fun_mul (hcoord i)).fun_mul (hcoord j)
            refine h1.congr_deriv ?_; ring
          have hval:∑ i,∑ j,(M.g p i j * u'.ofLp i * (u t).ofLp j + M.g p i j * (u t).ofLp i * u'.ofLp j) =
              2 * M.inner p (u t) u':=by
            have h1:∑ i,∑ j,(M.g p i j * u'.ofLp i * (u t).ofLp j + M.g p i j * (u t).ofLp i * u'.ofLp j) =
                M.inner p u' (u t) + M.inner p (u t) u':=by
              simp only [qt.inner,← Finset.sum_add_distrib]
            rw [h1,M.kn hp_r1 u' (u t)]; ring
          rw [hval] at hsum
          exact hsum.add_const (ε ^ 2)
        have hpos_arg:0 < M.inner p (u t) (u t) + ε ^ 2:=by
          linarith [M.jn hp_r1 (u t),sq_pos_of_pos hε]
        have hsqrt_d:HasDerivWithinAt fε ((2 * M.inner p (u t) u') / (2 * fε t)) (Icc 0 b) t :=
          hinner_d.sqrt hpos_arg.ne'
        refine ⟨(2 * M.inner p (u t) u') / (2 * fε t),hsqrt_d,?_⟩
        have hfε_pos:0 < fε t:=Real.sqrt_pos.mpr hpos_arg
        have hgn_le_fε:M.qe p (u t)≤ fε t :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
        have hinner_eq_g:M.inner p (u t) u' =
            M.inner (η t) (M.qw p (u t) 1) (derivWithin η (Icc 0 b) t):=by
          rw [← hgauss,hrad,hu_exp,hexp_u']
        have hcs:M.inner p (u t) u'≤ M.qe p (u t) * M.qe (η t) (derivWithin η (Icc 0 b) t):=by
          rw [hinner_eq_g]
          have h1:=(le_abs_self _).trans (M.jF (hη_ball t ht)
            (M.qw p (u t) 1) (derivWithin η (Icc 0 b) t))
          obtain ⟨htgt_u,hU_u,_,_,_⟩:=hrg p hp_rg (u t) hu_rg
          have hcs_u:=M.w5 htgt_u hU_u (right_mem_Icc.mpr zero_le_one)
          rw [M.kz htgt_u,hu_exp] at hcs_u
          have hgn_ξ:M.qe (η t) (M.qw p (u t) 1) = M.qe p (u t):=by
            simp only [qt.qe,hcs_u]
          rwa [hgn_ξ] at h1
        rw [div_le_iff₀ (by positivity:0 < 2 * fε t)]
        calc 2 * M.inner p (u t) u'
            ≤ 2 * (M.qe p (u t) * M.qe (η t) (derivWithin η (Icc 0 b) t)):=by linarith
          _≤ 2 * (fε t * M.qe (η t) (derivWithin η (Icc 0 b) t)):=by
              gcongr; exact M.zD _ _
          _ = M.qe (η t) (derivWithin η (Icc 0 b) t) * (2 * fε t):=by ring
      let spd:ℝ → ℝ:=fun t => M.qe (η t) (derivWithin η (Icc 0 b) t)
      have hspd_cont:ContinuousOn spd (Icc 0 b):=by
        have hη'_cont:ContinuousOn (derivWithin η (Icc 0 b)) (Icc 0 b) :=
          ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hb_pos)).mp hη_cd).2
        refine Real.continuous_sqrt.comp_continuousOn ?_
        refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
        have hg_c:ContinuousOn (fun t => M.g (η t) i j) (Icc 0 b) :=
          (M.hg_smooth i j).continuousOn.comp hη_cd.continuousOn hη_ball
        have hvi:ContinuousOn (fun t => (derivWithin η (Icc 0 b) t).ofLp i) (Icc 0 b) :=
          (EuclideanSpace.proj i).continuous.comp_continuousOn hη'_cont
        have hvj:ContinuousOn (fun t => (derivWithin η (Icc 0 b) t).ofLp j) (Icc 0 b) :=
          (EuclideanSpace.proj j).continuous.comp_continuousOn hη'_cont
        exact (hg_c.mul hvi).mul hvj
      let spdExt:ℝ → ℝ:=fun t => spd (Set.projIcc 0 b hb_pos.le t:ℝ)
      have hspdExt_cont:Continuous spdExt :=
        hspd_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t =>
          (Set.projIcc 0 b hb_pos.le t).2
      let G:ℝ → ℝ:=fun t => (∫ s in (0:ℝ)..t,spdExt s) - fε t
      have hG_mono:MonotoneOn G (Icc 0 b):=by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
        · have h1 : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t,spdExt s) (Icc 0 b) :=
            (continuous_iff_continuousAt.mpr fun t =>
              (intervalIntegral.integral_hasDerivAt_right (hspdExt_cont.intervalIntegrable 0 t)
                (hspdExt_cont.stronglyMeasurableAtFilter _ _) hspdExt_cont.continuousAt).continuousAt).continuousOn
          have h2:ContinuousOn fε (Icc 0 b):=fun t ht =>
            let ⟨_,hd,_⟩:=hfε_deriv t ht; hd.continuousWithinAt
          exact h1.sub h2
        · intro t ht
          rw [interior_Icc] at ht
          have htI:t∈Icc (0:ℝ) b:=⟨ht.1.le,ht.2.le⟩
          obtain ⟨d,hd,_⟩:=hfε_deriv t htI
          have hG_d:HasDerivAt G (spdExt t - d) t:=by
            have h1:=intervalIntegral.integral_hasDerivAt_right (hspdExt_cont.intervalIntegrable 0 t)
              (hspdExt_cont.stronglyMeasurableAtFilter _ _) hspdExt_cont.continuousAt
            exact h1.sub ((hd.mono Ioo_subset_Icc_self).hasDerivAt (isOpen_Ioo.mem_nhds ht))
          exact hG_d.differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have htI:t∈Icc (0:ℝ) b:=⟨ht.1.le,ht.2.le⟩
          obtain ⟨d,hd,hd_le⟩:=hfε_deriv t htI
          have hG_d:HasDerivAt G (spdExt t - d) t:=by
            have h1:=intervalIntegral.integral_hasDerivAt_right (hspdExt_cont.intervalIntegrable 0 t)
              (hspdExt_cont.stronglyMeasurableAtFilter _ _) hspdExt_cont.continuousAt
            exact h1.sub ((hd.mono Ioo_subset_Icc_self).hasDerivAt (isOpen_Ioo.mem_nhds ht))
          rw [hG_d.deriv]
          have hproj:spdExt t = spd t:=by simp [spdExt,Set.projIcc_of_mem hb_pos.le htI]
          rw [hproj]; linarith
      have hG0b:G 0≤ G b:=hG_mono (left_mem_Icc.mpr hb_pos.le) (right_mem_Icc.mpr hb_pos.le) hb_pos.le
      have hG0:G 0 = -ε:=by
        have hφ0:φ (γ 0) = p:=by rw [hγ0]; exact φ.right_inv (htgt hp_r1)
        have hu0:u 0 = 0:=by
          change M.log p (φ (γ 0)) = 0; rw [hφ0]
          have h1:=(hball_exp p hp 0 (by simpa [M.ki] using hρ_0)).2.2.2.1
          have h0:M.exp p 0 = p:=by
            have htgt0:=(hrg p hp_rg 0 (mem_ball_self hr_g)).1
            have hU0:=(hrg p hp_rg 0 (mem_ball_self hr_g)).2.1
            have hhom:=M.wZ htgt0 hU0 (left_mem_Icc.mpr zero_le_one)
              ((hrg p hp_rg 0 (mem_ball_self hr_g)).2.2.2.1 0 (left_mem_Icc.mpr zero_le_one))
            simpa [M.zs] using hhom
          rwa [h0] at h1
        simp [G,fε,hu0,M.inner_zero_left,Real.sqrt_sq hε.le]
      have hint_le_L':∫ s in (0:ℝ)..b,spdExt s≤ L':=by
        have hofReal:ENNReal.ofReal (∫ s in (0:ℝ)..b,spdExt s) = pathELength (𝓡 n) γ 0 b:=by
          have hcongr_γ:pathELength (𝓡 n) γ 0 b = pathELength (𝓡 n) (φ.symm ∘ η) 0 b:=by
            refine pathELength_congr fun t ht => ?_
            exact (φ.left_inv (hγ_src t ht)).symm
          rw [hcongr_γ,pathELength_eq_lintegral_mfderivWithin_Icc]
          have h1:∀ t∈Icc (0:ℝ) b,
              ‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 n) (φ.symm ∘ η) (Icc 0 b) t 1‖ₑ =
                ENNReal.ofReal (spdExt t):=fun t ht => by
            rw [jo x₀ M hMa htgt hinner hb_pos hη_cd hη_ball ht]
            simp [spdExt,spd,Set.projIcc_of_mem hb_pos.le ht]
          rw [setLIntegral_congr_fun measurableSet_Icc h1,
            ← ofReal_integral_eq_lintegral_ofReal (hspdExt_cont.integrableOn_Icc)
              (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => by
                simp only [spdExt,spd,Set.projIcc_of_mem hb_pos.le ht]; exact M.zD _ _),
            MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le hb_pos.le]
        have hle_e:ENNReal.ofReal (∫ s in (0:ℝ)..b,spdExt s)≤ ENNReal.ofReal L':=by
          rw [hofReal]
          exact (pathELength_mono le_rfl hb.2).trans hγ_len.le
        exact (ENNReal.ofReal_le_ofReal_iff hL'_pos.le).mp hle_e
      have hgn_le_fε:M.qe p (u b)≤ fε b:=Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      dsimp [G] at hG0b
      linarith
    have hL'_lt_ρ:L' < ρ_0:=by linarith
    let B_L':Set (Euc n):={w:Euc n | M.qe p w≤ L'}
    have hBL'_comp:IsCompact B_L':=by
      have hsub:B_L'⊆closedBall (0:Euc n) (L' / m_g):=fun w hw => by
        rw [Metric.mem_closedBall,dist_zero_right,le_div_iff₀ hm_g,mul_comm]
        exact (hmbd p (Metric.ball_subset_closedBall hp_rm) w).1.trans hw
      have hclosed:IsClosed B_L':=by
        have hc:Continuous (fun w:Euc n => M.qe p w):=by
          refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
          exact (continuous_const.mul (EuclideanSpace.proj i).continuous).mul (EuclideanSpace.proj j).continuous
        exact isClosed_Iic.preimage hc
      exact (isCompact_closedBall (0:Euc n) (L' / m_g)).of_isClosed_subset hclosed hsub
    let K_p:Set X:=φ.symm '' (M.exp p '' B_L')
    have hKp_sub_Wp:K_p⊆W_p:=by
      rintro x ⟨y,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨M.exp p w,⟨w,lt_of_le_of_lt hw hL'_lt_ρ,rfl⟩,rfl⟩
    have hKp_closed:IsClosed K_p:=by
      have hexp_cont:ContinuousOn (M.exp p) B_L':=fun w hw => by
        have hw_ρ:M.qe p w < ρ_0:=lt_of_le_of_lt hw hL'_lt_ρ
        have hw_re:w∈ball (0:Euc n) r_e:=(hball_exp p hp w hw_ρ).1
        have hw_rg:w∈ball (0:Euc n) r_g:=Metric.ball_subset_ball (hre_rm.trans hrm_rg) hw_re
        exact (M.gauss_lemma hrg hp_rg hw_rg 0).1.continuousAt.continuousWithinAt
      have hφs_cont:ContinuousOn φ.symm (M.exp p '' B_L') :=
        φ.continuousOn_invFun.mono fun y hy => by
          obtain ⟨w,hw,rfl⟩:=hy
          exact htgt (Metric.ball_subset_ball hrm_lt.le (hball_exp p hp w (lt_of_le_of_lt hw hL'_lt_ρ)).2.1)
      exact ((hBL'_comp.image_of_continuousOn hexp_cont).image_of_continuousOn hφs_cont).isClosed
    let A:Set ℝ:=γ ⁻¹' K_p
    have h0_mem:0∈A:=by
      show γ 0∈K_p
      rw [hγ0]
      have h0:M.exp p 0 = p:=by
        have htgt0:=(hrg p hp_rg 0 (mem_ball_self hr_g)).1
        have hU0:=(hrg p hp_rg 0 (mem_ball_self hr_g)).2.1
        have hhom:=M.wZ htgt0 hU0 (left_mem_Icc.mpr zero_le_one)
          ((hrg p hp_rg 0 (mem_ball_self hr_g)).2.2.2.1 0 (left_mem_Icc.mpr zero_le_one))
        simpa [M.zs] using hhom
      exact ⟨p,⟨0,by simp [B_L',M.ki,hL'_pos.le],h0⟩,rfl⟩
    have hA_closed:IsClosed (A ∩ Icc 0 1) :=
      (hKp_closed.preimage hγ_cmd_glob.continuous).inter isClosed_Icc
    have hIcc_sub_A:Icc (0:ℝ) 1⊆A:=by
      apply hA_closed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h0_mem
      intro t₁ ht₁ ht₁_mem
      have hγt₁_W:γ t₁∈W_p:=hKp_sub_Wp (ht₁_mem (right_mem_Icc.mpr ht₁.1))
      have hnhds:γ ⁻¹' W_p∈𝓝 t₁ :=
        hγ_cmd_glob.continuous.continuousAt.preimage_mem_nhds (hWp_open.mem_nhds hγt₁_W)
      obtain ⟨δ,hδ,hδ_sub⟩:=Metric.mem_nhds_iff.mp hnhds
      have hmem_gt:Ioo t₁ (min 1 (t₁ + δ))∈𝓝[>] t₁ :=
        Ioo_mem_nhdsGT (lt_min ht₁.2 (by linarith))
      filter_upwards [hmem_gt] with b hb
      have hb01:b∈Icc (0:ℝ) 1:=⟨ht₁.1.trans hb.1.le,hb.2.le.trans (min_le_left _ _)⟩
      have hγ_in_b:∀ t∈Icc (0:ℝ) b,γ t∈W_p:=fun t ht => by
        by_cases hle:t≤ t₁
        · exact hKp_sub_Wp (ht₁_mem ⟨ht.1,hle⟩)
        · push Not at hle
          have hdist:dist t t₁ < δ:=by
            rw [Real.dist_eq,abs_of_pos (by linarith)]
            have hb_lt:b < t₁ + δ:=lt_of_lt_of_le hb.2 (min_le_right _ _)
            linarith [ht.2]
          exact hδ_sub hdist
      have hgn_le:=hradial_bound b hb01 hγ_in_b
      obtain ⟨y,⟨w,hw,rfl⟩,hxy⟩:=hγ_in_b b (right_mem_Icc.mpr hb01.1)
      have hy_tgt:M.exp p w∈φ.target:=htgt (Metric.ball_subset_ball hrm_lt.le (hball_exp p hp w hw).2.1)
      have hφb:φ (γ b) = M.exp p w:=by rw [← hxy,φ.right_inv hy_tgt]
      have hlog_b:M.log p (φ (γ b)) = w:=by rw [hφb]; exact (hball_exp p hp w hw).2.2.2.1
      rw [hlog_b] at hgn_le
      exact ⟨M.exp p w,⟨w,hgn_le,rfl⟩,hxy⟩
    have hγ_all_in:∀ t∈Icc (0:ℝ) 1,γ t∈W_p:=fun t ht => hKp_sub_Wp (hIcc_sub_A ht)
    have hb1:=hradial_bound 1 (right_mem_Icc.mpr zero_le_one) hγ_all_in
    have hφ1:φ (γ 1) = q:=by
      rw [hγ1]; exact φ.right_inv (htgt (Metric.ball_subset_ball hrm_lt.le (Metric.ball_subset_ball (hrn_re.trans hre_rm) hq)))
    rw [hφ1] at hb1
    linarith
  exact le_antisymm hupper hlower
end PullbackMetric
end zr
namespace zr
open Metric Set Filter Topology MeasureTheory Manifold intervalIntegral
open scoped Manifold ContDiff Bundle ENNReal RealInnerProductSpace Classical
section MainProof
lemma yt {n:ℕ} (hn:0 < n) {X:Type w} [MetricSpace X]
    [ChartedSpace (Euc n) X] [IsManifold (𝓡 n) ∞ X]
    [Bundle.RiemannianBundle (fun x:X => TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (fun x:X => TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) X]
    (x₀:X) (M:qt n)
    (hMa:M.a₀ = chartAt (Euc n) x₀ x₀)
    (htgt:ball M.a₀ M.r₁⊆(chartAt (Euc n) x₀).target)
    (hinner:∀ y∈ball M.a₀ M.r₁,∀ u v:Euc n,
      M.inner y u v =
        ⟪(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ ((chartAt (Euc n) x₀).symm y) u,
         (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ ((chartAt (Euc n) x₀).symm y) v⟫)
    {r_g r_m r_e r_n ρ_0 m_g M_g:ℝ}
    (hr_g:0 < r_g) (hr_m:0 < r_m) (hr_e:0 < r_e) (hr_n:0 < r_n) (hρ_0:0 < ρ_0)
    (hrm_lt:r_m < M.r₁) (hrn_re:r_n≤ r_e) (hre_rm:r_e≤ r_m) (hrm_rg:r_m≤ r_g)
    (hm_g:0 < m_g)
    (hmbd:∀ y∈closedBall M.a₀ r_m,∀ w:Euc n,m_g * ‖w‖≤ M.qe y w∧M.qe y w≤ M_g * ‖w‖)
    (hrg:∀ p∈ball M.a₀ r_g,∀ v∈ball (0:Euc n) r_g,
      qg (p,v)∈M.qh.target ∧
      M.qm p v∈M.U_V ∧
      (∃ L:q4 n ≃L[ℝ] q4 n,
        (L:q4 n →L[ℝ] q4 n) = M.z3 (M.qm p v) ∧
        HasStrictFDerivAt M.qh.symm (L.symm:q4 n →L[ℝ] q4 n) (qg (p,v))) ∧
      (∀ s (hs:s∈Icc (0:ℝ) 1),qt.wP (M.qm p v) s hs∈M.qh.source) ∧
      qt.kH (M.qm p v)∈M.qh.source)
    (hball_exp:∀ p∈ball M.a₀ r_n,∀ v:Euc n,M.qe p v < ρ_0 →
      v∈ball (0:Euc n) r_e ∧
      M.exp p v∈ball M.a₀ r_m ∧
      (p,M.exp p v)∈M.qA.target ∧
      M.log p (M.exp p v) = v ∧
      (∃ LE:(Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
        HasStrictFDerivAt M.qA.symm (LE.symm:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p,M.exp p v)) ∧
      ∀ t∈Icc (0:ℝ) 1,M.qy p v t∈ball M.a₀ r_m)
    (hball_log:∀ p∈ball M.a₀ r_n,∀ q∈ball M.a₀ r_n,
      (p,q)∈M.qA.target ∧
      M.log p q∈ball (0:Euc n) r_e ∧
      M.qe p (M.log p q) < ρ_0 / 2 ∧
      M.exp p (M.log p q) = q ∧
      M.qw q (M.log q p) 1 = -M.log p q ∧
      ∃ LE:(Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
        HasStrictFDerivAt M.qA.symm (LE.symm:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p,q))
    {κ:ℝ → Euc n} {q h:Euc n} {t:ℝ} (hline:HasDerivAt κ h t) (hq:q∈ball M.a₀ r_n)
    (hpt:κ t∈ball M.a₀ r_n) :
    HasDerivAt (fun s:ℝ => dist ((chartAt (Euc n) x₀).symm (κ s)) ((chartAt (Euc n) x₀).symm q) ^ 2)
      (-2 * M.inner (κ t) (M.log (κ t) q) h) t:=by
  let p:Euc n:=κ t
  have hp:p∈ball M.a₀ r_n:=hpt
  have hq_rm:q∈ball M.a₀ r_m:=Metric.ball_subset_ball (hrn_re.trans hre_rm) hq
  have hq_r1:q∈ball M.a₀ M.r₁:=Metric.ball_subset_ball hrm_lt.le hq_rm
  have hq_rg:q∈ball M.a₀ r_g:=Metric.ball_subset_ball hrm_rg hq_rm
  obtain ⟨_,hlog_qp_re,_,hexp_qp,_,LE,hLE⟩:=hball_log q hq p hp
  have hrev_qp:M.qw q (M.log q p) 1 = -M.log p q:=(hball_log p hp q hq).2.2.2.2.1
  have hlog_fd:HasFDerivAt (fun y:Euc n => M.log q y)
      ((ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp
        ((LE.symm:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)).comp
          (ContinuousLinearMap.inr ℝ (Euc n) (Euc n)))) p:=by
    have h1:=hLE.hasFDerivAt.comp p ((hasFDerivAt_const q p).prodMk (hasFDerivAt_id p))
    have h2:=(ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).hasFDerivAt.comp p h1
    have hL:((ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp
        ((LE.symm:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)).comp
          ((0:Euc n →L[ℝ] Euc n).prod (ContinuousLinearMap.id ℝ (Euc n))))) =
        ((ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp
          ((LE.symm:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)).comp
            (ContinuousLinearMap.inr ℝ (Euc n) (Euc n)))) :=
      ContinuousLinearMap.ext fun _ => rfl
    rwa [hL] at h2
  let u':Euc n:=(LE.symm (0,h)).2
  have hu_d:HasDerivAt (fun s:ℝ => M.log q (κ s)) u' t:=by
    simpa [Function.comp_def] using hlog_fd.comp_hasDerivAt t hline
  have hv_rg:M.log q p∈ball (0:Euc n) r_g:=Metric.ball_subset_ball (hre_rm.trans hrm_rg) hlog_qp_re
  obtain ⟨hexp_sfd,hrad,hgauss⟩:=M.gauss_lemma hrg hq_rg hv_rg u'
  have hexp_u':fderiv ℝ (M.exp q) (M.log q p) u' = h:=by
    have hcomp_d:HasDerivAt (fun s:ℝ => M.exp q (M.log q (κ s)))
        (fderiv ℝ (M.exp q) (M.log q p) u') t:=by
      simpa [Function.comp_def] using hexp_sfd.hasFDerivAt.comp_hasDerivAt t hu_d
    have hev:(fun s:ℝ => M.exp q (M.log q (κ s))) =ᶠ[𝓝 t] (fun s:ℝ => κ s):=by
      have hmem:κ ⁻¹' ball M.a₀ r_n∈𝓝 t :=
        hline.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hp)
      filter_upwards [hmem] with s hs
      exact (hball_log q hq (κ s) hs).2.2.2.1
    exact (hcomp_d.congr_of_eventuallyEq hev.symm).unique hline
  have hinner_d:HasDerivAt (fun s:ℝ => M.inner q (M.log q (κ s)) (M.log q (κ s)))
      (2 * M.inner q (M.log q p) u') t:=by
    have hcoord:∀ i:Fin n,HasDerivAt (fun s => (M.log q (κ s)).ofLp i) (u'.ofLp i) t :=
      fun i => (EuclideanSpace.proj i:Euc n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hu_d
    have hsum:HasDerivAt (fun s => M.inner q (M.log q (κ s)) (M.log q (κ s)))
        (∑ i,∑ j,(M.g q i j * u'.ofLp i * (M.log q p).ofLp j +
          M.g q i j * (M.log q p).ofLp i * u'.ofLp j)) t:=by
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
      have h1:=((hasDerivAt_const t (M.g q i j)).fun_mul (hcoord i)).fun_mul (hcoord j)
      refine h1.congr_deriv ?_; ring
    have hval:∑ i,∑ j,(M.g q i j * u'.ofLp i * (M.log q p).ofLp j +
          M.g q i j * (M.log q p).ofLp i * u'.ofLp j) = 2 * M.inner q (M.log q p) u':=by
      have h1:∑ i,∑ j,(M.g q i j * u'.ofLp i * (M.log q p).ofLp j +
            M.g q i j * (M.log q p).ofLp i * u'.ofLp j) =
          M.inner q u' (M.log q p) + M.inner q (M.log q p) u':=by
        simp only [qt.inner,← Finset.sum_add_distrib]
      rw [h1,M.kn hq_r1 u' (M.log q p)]; ring
    rwa [hval] at hsum
  have hval_eq:2 * M.inner q (M.log q p) u' = -2 * M.inner p (M.log p q) h:=by
    rw [← hgauss,hrad,hexp_qp,hexp_u',hrev_qp,M.inner_neg_left]; ring
  rw [hval_eq] at hinner_d
  have hev_F:(fun s:ℝ => dist ((chartAt (Euc n) x₀).symm (κ s)) ((chartAt (Euc n) x₀).symm q) ^ 2) =ᶠ[𝓝 t]
      (fun s:ℝ => M.inner q (M.log q (κ s)) (M.log q (κ s))):=by
    have hmem:κ ⁻¹' ball M.a₀ r_n∈𝓝 t :=
      hline.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hp)
    filter_upwards [hmem] with s hs
    rw [dist_comm,jY hn x₀ M hMa htgt hinner hr_g hr_m hr_e hr_n hρ_0
      hrm_lt hrn_re hre_rm hrm_rg hm_g hmbd hrg hball_exp hball_log hq hs,
      M.kA hq_r1]
  exact hinner_d.congr_of_eventuallyEq hev_F
end MainProof
end zr
end
end
-- END MODULE riem.lean

-- MODULE flow.lean : Riem
section
noncomputable section
namespace zr
open Metric Set Filter Topology
open scoped Classical
structure Nb {n:ℕ} (M:qt n) where
  r_g:ℝ
  r_m:ℝ
  r_e:ℝ
  r_n:ℝ
  ρ_0:ℝ
  m_g:ℝ
  M_g:ℝ
  L_g:ℝ
  hr_g:0 < r_g
  hr_m:0 < r_m
  hr_e:0 < r_e
  hr_n:0 < r_n
  hρ_0:0 < ρ_0
  hm_g:0 < m_g
  hM_g:0 < M_g
  hL_g:0≤ L_g
  hrm_lt:r_m < M.r₁
  hrn_re:r_n≤ r_e
  hre_rm:r_e≤ r_m
  hrm_rg:r_m≤ r_g
  hmbd:∀ y∈closedBall M.a₀ r_m,∀ v:Euc n,m_g * ‖v‖≤ M.qe y v∧M.qe y v≤ M_g * ‖v‖
  hmlip:∀ y₁∈closedBall M.a₀ r_m,∀ y₂∈closedBall M.a₀ r_m,∀ u v:Euc n,
    |M.inner y₁ u v - M.inner y₂ u v|≤ L_g * ‖y₁ - y₂‖ * ‖u‖ * ‖v‖
  hrg:∀ p∈ball M.a₀ r_g,∀ v∈ball (0:Euc n) r_g,
    qg (p,v)∈M.qh.target ∧
    M.qm p v∈M.U_V ∧
    (∃ L:q4 n ≃L[ℝ] q4 n,
      (L:q4 n →L[ℝ] q4 n) = M.z3 (M.qm p v) ∧
      HasStrictFDerivAt M.qh.symm (L.symm:q4 n →L[ℝ] q4 n) (qg (p,v))) ∧
    (∀ s (hs:s∈Icc (0:ℝ) 1),qt.wP (M.qm p v) s hs∈M.qh.source) ∧
    qt.kH (M.qm p v)∈M.qh.source
  hE:∀ p∈ball M.a₀ r_e,∀ v∈ball (0:Euc n) r_e,
    (p,v)∈M.qA.source ∧
    ∃ LE:(Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
      HasStrictFDerivAt M.EMap (LE:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p,v)
  hexp:∀ p∈ball M.a₀ r_n,∀ v:Euc n,M.qe p v < ρ_0 →
    v∈ball (0:Euc n) r_e ∧
    M.exp p v∈ball M.a₀ r_m ∧
    (p,M.exp p v)∈M.qA.target ∧
    M.log p (M.exp p v) = v ∧
    (∃ LE:(Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
      HasStrictFDerivAt M.qA.symm (LE.symm:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p,M.exp p v)) ∧
    ∀ t∈Icc (0:ℝ) 1,M.qy p v t∈ball M.a₀ r_m
  hlog:∀ p∈ball M.a₀ r_n,∀ q∈ball M.a₀ r_n,
    (p,q)∈M.qA.target ∧
    M.log p q∈ball (0:Euc n) r_e ∧
    M.qe p (M.log p q) < ρ_0 / 2 ∧
    M.exp p (M.log p q) = q ∧
    M.qw q (M.log q p) 1 = -M.log p q ∧
    ∃ LE:(Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
      HasStrictFDerivAt M.qA.symm (LE.symm:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p,q)
lemma ZX {n:ℕ} (M:qt n) (hn:0 < n):Nonempty (Nb M):=by
  obtain ⟨r_g,r_m,r_e,r_n,ρ_0,m_g,M_g,L_g,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,
    h13,h14,h15,h16,h17,h18⟩:=M.yZ hn
  exact ⟨⟨r_g,r_m,r_e,r_n,ρ_0,m_g,M_g,L_g,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,
    h13,h14,h15,h16,h17,h18⟩⟩
variable {n:ℕ} {M:qt n}
lemma jZ (p v:Euc n):Continuous (M.qy p v) :=
  continuous_const.add (continuous_iff_continuousAt.2 fun s => (zX _ s).continuousAt)
lemma y1 (p v:Euc n):Continuous (M.qw p v) :=
  continuous_const.sub (continuous_iff_continuousAt.2 fun s => (zX _ s).continuousAt)
lemma jb (y v:Euc n) {c:ℝ} (hc:0≤ c):M.qe y (c•v) = c * M.qe y v:=by
  rw [qt.qe,M.inner_smul_left,M.inner_smul_right,← mul_assoc,Real.sqrt_mul (mul_nonneg hc hc),
    Real.sqrt_mul_self hc]; rfl
lemma kg (y v:Euc n):M.qe y (-v) = M.qe y v:=by
  rw [qt.qe,M.inner_neg_left,M.inner_neg_right,neg_neg]; rfl
def Lam (M:qt n) (p V:Euc n) (t:ℝ):Euc n :=
  if 0≤ t then M.qy p V t else M.qy p (-V) (-t)
def wW (M:qt n) (p V:Euc n) (t:ℝ):Euc n :=
  if 0≤ t then M.qw p V t else -M.qw p (-V) (-t)
lemma Wm (p V:Euc n):Continuous (Lam M p V) :=
  Continuous.if_le (jZ p V) ((jZ p (-V)).comp continuous_neg) continuous_const continuous_id
    fun x hx => by
      have:x = 0:=hx.symm
      subst this; simp [M.zs]
lemma ZY (p V:Euc n):Continuous (wW M p V) :=
  Continuous.if_le (y1 p V) ((y1 p (-V)).comp continuous_neg).neg continuous_const continuous_id
    fun x hx => by
      have:x = 0:=hx.symm
      subst this; simp [M.kI]
namespace Nb
variable (N:Nb M) {p V:Euc n}
include N
lemma xg:N.r_n≤ N.r_m:=N.hrn_re.trans N.hre_rm
lemma v3 {y:Euc n} (hy:y∈closedBall M.a₀ N.r_m):y∈ball M.a₀ M.r₁:=closedBall_subset_ball N.hrm_lt hy
lemma jc (hp:p∈ball M.a₀ N.r_n) (hV:M.qe p V < N.ρ_0) :
    qg (p,V)∈M.qh.target∧M.qm p V∈M.U_V ∧
    (∀ s (hs:s∈Icc (0:ℝ) 1),qt.wP (M.qm p V) s hs∈M.qh.source) :=
  have h:=N.hrg p (ball_subset_ball (N.xg.trans N.hrm_rg) hp) V
    (ball_subset_ball (N.hre_rm.trans N.hrm_rg) (N.hexp p hp V hV).1)
  ⟨h.1,h.2.1,h.2.2.2.1⟩
lemma exp_zero (hp:p∈ball M.a₀ N.r_n):M.exp p 0 = p:=by
  obtain ⟨h1,h2,h3⟩:=N.jc hp (V:=0) (by rw [M.ki]; exact N.hρ_0)
  have:=M.wZ h1 h2 (left_mem_Icc.2 zero_le_one) (h3 0 (left_mem_Icc.2 zero_le_one))
  simpa [M.zs] using this
lemma uniq (hp:p∈ball M.a₀ N.r_n) (hV:M.qe p V < N.ρ_0) {α β:ℝ → Euc n}
    (hαc:ContinuousOn α (Icc 0 1)) (hβc:ContinuousOn β (Icc 0 1))
    (hα:∀ t∈Ico (0:ℝ) 1,HasDerivWithinAt α (β t) (Ici t) t)
    (hβ:∀ t∈Ico (0:ℝ) 1,HasDerivWithinAt β (-M.ze (α t) (β t) (β t)) (Ici t) t)
    (hb:∀ t∈Icc (0:ℝ) 1,α t∈closedBall M.a₀ N.r_m) (h0:α 0 = p) (h0':β 0 = V) :
    ∀ t∈Icc (0:ℝ) 1,α t = M.qy p V t∧β t = M.qw p V t:=by
  obtain ⟨htgt,hU,-⟩:=N.jc hp hV
  have hγ:=(N.hexp p hp V hV).2.2.2.2.2
  obtain ⟨C1,hC1⟩:=isCompact_Icc.exists_bound_of_continuousOn hβc
  obtain ⟨C2,hC2⟩:=(isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    (y1 (M:=M) p V).continuousOn
  have hS1:ContDiffOn ℝ 2 (fun x:Euc n × Euc n => (x.2,-M.zN x))
      (closedBall M.a₀ N.r_m ×ˢ closedBall 0 (max C1 C2)) :=
    contDiff_snd.contDiffOn.prodMk
      (M.wS.mono (prod_mono (closedBall_subset_ball N.hrm_lt) (subset_univ _))).neg
  obtain ⟨K,hK⟩:=hS1.exists_lipschitzOnWith two_ne_zero
    ((convex_closedBall _ _).prod (convex_closedBall _ _)) ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have h:=ODE_solution_unique_of_mem_Icc_right (v:=fun _ x => (x.2,-M.zN x))
    (s:=fun _ => closedBall M.a₀ N.r_m ×ˢ closedBall 0 (max C1 C2)) (K:=K)
    (f:=fun t => (α t,β t)) (g:=fun t => (M.qy p V t,M.qw p V t)) (a:=0) (b:=1)
    (fun _ _ => hK) (hαc.prodMk hβc) (fun t ht => (hα t ht).prodMk (hβ t ht))
    (fun t ht => ⟨hb t (Ico_subset_Icc_self ht),mem_closedBall_zero_iff.2
      ((hC1 t (Ico_subset_Icc_self ht)).trans (le_max_left _ _))⟩)
    ((jZ p V).prodMk (y1 p V)).continuousOn
    (fun t ht => (M.qW htgt (Ico_subset_Icc_self ht)).hasDerivWithinAt.prodMk
      (M.w4 htgt hU (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => ⟨ball_subset_closedBall (hγ t (Ico_subset_Icc_self ht)),mem_closedBall_zero_iff.2
      ((hC2 t (Ico_subset_Icc_self ht)).trans (le_max_right _ _))⟩)
    (by simp [h0,h0',M.zs,M.kI])
  exact fun t ht => ⟨congrArg Prod.fst (h ht),congrArg Prod.snd (h ht)⟩
lemma vT (hp:p∈ball M.a₀ N.r_n) (hV:M.qe p V < N.ρ_0) {t:ℝ} (ht:t∈Ico (-1:ℝ) 1) :
    HasDerivWithinAt (Lam M p V) (wW M p V t) (Ici t) t ∧
    HasDerivWithinAt (wW M p V) (-M.ze (Lam M p V t) (wW M p V t) (wW M p V t)) (Ici t) t:=by
  rcases le_or_gt 0 t with h | h
  · obtain ⟨htgt,hU,-⟩ := N.jc hp hV
    have e1:∀ s∈Ici t,Lam M p V s = M.qy p V s:=fun s hs => if_pos (h.trans hs)
    have e2:∀ s∈Ici t,wW M p V s = M.qw p V s:=fun s hs => if_pos (h.trans hs)
    rw [e1 t self_mem_Ici,e2 t self_mem_Ici]
    exact ⟨(M.qW htgt ⟨h,ht.2.le⟩).hasDerivWithinAt.congr e1 (e1 t self_mem_Ici),
      (M.w4 htgt hU ⟨h,ht.2.le⟩).hasDerivWithinAt.congr e2 (e2 t self_mem_Ici)⟩
  · obtain ⟨htgt,hU,-⟩ := N.jc hp (V := -V) (by rwa [kg])
    have e1:Lam M p V =ᶠ[𝓝 t] fun s => M.qy p (-V) (-s) :=
      Filter.eventually_of_mem (Iio_mem_nhds h) fun s hs => if_neg (not_le.2 hs)
    have e2:wW M p V =ᶠ[𝓝 t] fun s => -M.qw p (-V) (-s) :=
      Filter.eventually_of_mem (Iio_mem_nhds h) fun s hs => if_neg (not_le.2 hs)
    have hm:-t∈Icc (0:ℝ) 1:=⟨by linarith,by linarith [ht.1]⟩
    have d1:=(M.qW htgt hm).scomp t (hasDerivAt_neg t)
    have d2:=(M.w4 htgt hU hm).scomp t (hasDerivAt_neg t)
    rw [e1.self_of_nhds,e2.self_of_nhds,M.Qm]
    refine ⟨(HasDerivAt.congr_of_eventuallyEq ?_ e1).hasDerivWithinAt,
      (HasDerivAt.congr_of_eventuallyEq ?_ e2).hasDerivWithinAt⟩
    · simpa [Function.comp_def] using d1
    · exact d2.neg.congr_deriv (by simp)
lemma Q9 (hp:p∈ball M.a₀ N.r_n) (hV:M.qe p V < N.ρ_0) {t:ℝ} (ht:t∈Icc (-1:ℝ) 1) :
    M.exp p (t•V) = Lam M p V t:=by
  rcases le_or_gt 0 t with h | h
  · obtain ⟨h1,h2,h3⟩ := N.jc hp hV
    rw [Lam,if_pos h]
    exact M.wZ h1 h2 ⟨h,ht.2⟩ (h3 t ⟨h,ht.2⟩)
  · obtain ⟨h1,h2,h3⟩ := N.jc hp (V := -V) (by rwa [kg])
    rw [Lam,if_neg (not_le.2 h),← M.wZ h1 h2 ⟨by linarith,by linarith [ht.1]⟩ (h3 (-t) _),neg_smul_neg]
lemma yB (hp:p∈ball M.a₀ N.r_n) (hV:M.qe p V < N.ρ_0) {t:ℝ} (ht:t∈Icc (-1:ℝ) 1) :
    M.qe (Lam M p V t) (wW M p V t) = M.qe p V∧Lam M p V t∈ball M.a₀ N.r_m:=by
  rcases le_or_gt 0 t with h | h
  · obtain ⟨h1,h2,-⟩ := N.jc hp hV
    rw [Lam,wW,if_pos h,if_pos h]
    exact ⟨congrArg Real.sqrt (M.w5 h1 h2 ⟨h,ht.2⟩),(N.hexp p hp V hV).2.2.2.2.2 t ⟨h,ht.2⟩⟩
  · have hV' : M.qe p (-V) < N.ρ_0 := by rwa [kg]
    obtain ⟨h1,h2,-⟩:=N.jc hp hV'
    have hm:-t∈Icc (0:ℝ) 1:=⟨by linarith,by linarith [ht.1]⟩
    rw [Lam,wW,if_neg (not_le.2 h),if_neg (not_le.2 h),kg,← kg p V]
    exact ⟨congrArg Real.sqrt (M.w5 h1 h2 hm),(N.hexp p hp _ hV').2.2.2.2.2 _ hm⟩
lemma flow (hp:p∈ball M.a₀ N.r_n) (hV:M.qe p V < N.ρ_0) {s h:ℝ} (hs:-1≤ s) (hh:0 < h)
    (hsh:s + h≤ 1) (hq:Lam M p V s∈ball M.a₀ N.r_n) (hhV:h * M.qe p V < N.ρ_0) :
    M.exp (Lam M p V s) (h•wW M p V s) = Lam M p V (s + h):=by
  have hg:M.qe (Lam M p V s) (h•wW M p V s) < N.ρ_0:=by
    rw [jb _ _ hh.le,(N.yB hp hV ⟨hs,by linarith⟩).1]; exact hhV
  have hmem:∀ τ∈Ico (0:ℝ) 1,s + h * τ∈Ico (-1:ℝ) 1:=fun τ hτ =>
    ⟨by nlinarith [hτ.1,mul_nonneg hh.le hτ.1],by nlinarith [hτ.2]⟩
  have hc:Continuous fun τ:ℝ => s + h * τ:=by fun_prop
  have hd:∀ τ:ℝ,HasDerivWithinAt (fun τ:ℝ => s + h * τ) h (Ici τ) τ:=fun τ => by
    simpa using (((hasDerivAt_id τ).const_mul h).const_add s).hasDerivWithinAt
  have hm:∀ τ:ℝ,MapsTo (fun τ:ℝ => s + h * τ) (Ici τ) (Ici (s + h * τ)):=fun τ x hx => by
    have:τ≤ x:=hx
    change s + h * τ≤ s + h * x
    nlinarith
  have key:=N.uniq hq hg (α:=fun τ => Lam M p V (s + h * τ)) (β:=fun τ => h•wW M p V (s + h * τ))
    ((Wm p V).comp hc).continuousOn (((ZY p V).comp hc).const_smul h).continuousOn
    (fun τ hτ => HasDerivWithinAt.scomp (g₁:=Lam M p V) (h:=fun τ:ℝ => s + h * τ)
      (t':=Ici (s + h * τ)) τ (N.vT hp hV (hmem τ hτ)).1 (hd τ) (hm τ))
    (fun τ hτ => by
      have:=HasDerivWithinAt.scomp (g₁:=wW M p V) (h:=fun τ:ℝ => s + h * τ)
        (t':=Ici (s + h * τ)) τ (N.vT hp hV (hmem τ hτ)).2 (hd τ) (hm τ)
      rw [M.kJ]
      exact (this.const_smul h).congr_deriv (by rw [smul_smul,smul_neg]))
    (fun τ hτ => ball_subset_closedBall (N.yB hp hV
      ⟨by nlinarith [mul_nonneg hh.le hτ.1],by nlinarith [hτ.2]⟩).2)
    (by simp) (by simp) 1 (right_mem_Icc.2 zero_le_one)
  rw [← M.kz (N.jc hq hg).1,← key.1,mul_one]
lemma Zu (hp:p∈ball M.a₀ N.r_n) (hV:2 * M.qe p V < N.ρ_0) {s t:ℝ} (hs:-1≤ s) (hst:s≤ t)
    (ht:t≤ 1) (hq:Lam M p V s∈ball M.a₀ N.r_n) :
    M.qe (Lam M p V s) (M.log (Lam M p V s) (Lam M p V t)) = (t - s) * M.qe p V:=by
  have h0:=M.zD p V
  have hV':M.qe p V < N.ρ_0:=by linarith
  have hsp:=(N.yB hp hV' ⟨hs,hst.trans ht⟩).1
  have hle:(t - s) * M.qe p V < N.ρ_0:=by nlinarith
  have hg:M.qe (Lam M p V s) ((t - s)•wW M p V s) < N.ρ_0:=by
    rwa [jb _ _ (by linarith),hsp]
  have he:M.exp (Lam M p V s) ((t - s)•wW M p V s) = Lam M p V t:=by
    rcases hst.eq_or_lt with rfl | hlt
    · rw [sub_self,zero_smul,N.exp_zero hq]
    · rw [N.flow hp hV' hs (by linarith) (by linarith) hq hle]; congr 1; ring
  rw [← he,(N.hexp _ hq _ hg).2.2.2.1,jb _ _ (by linarith),hsp]
lemma xy (hp:p∈ball M.a₀ N.r_n) (hV:M.qe p V < N.ρ_0) {t:ℝ} (ht:t∈Icc (-1:ℝ) 1) :
    ‖wW M p V t‖≤ M.qe p V / N.m_g∧‖Lam M p V t - p‖≤ M.qe p V / N.m_g:=by
  have h1:∀ {W:Euc n},M.qe p W < N.ρ_0 → ∀ t∈Icc (0:ℝ) 1,‖M.qw p W t‖≤ M.qe p W / N.m_g :=
    fun {W} hW t ht => by
      obtain ⟨h1,h2⟩:=N.yB hp hW (t:=t) ⟨by linarith [ht.1],ht.2⟩
      rw [wW,if_pos ht.1,Lam,if_pos ht.1] at h1
      rw [Lam,if_pos ht.1] at h2
      rw [le_div_iff₀ N.hm_g,mul_comm,← h1]
      exact (N.hmbd _ (ball_subset_closedBall h2) _).1
  have h2:∀ {W:Euc n},M.qe p W < N.ρ_0 → ∀ t∈Icc (0:ℝ) 1,‖M.qy p W t - p‖≤ M.qe p W / N.m_g :=
    fun {W} hW t ht => by
      have h3:=(convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx => (M.qW (N.jc hp hW).1 hx).hasDerivWithinAt) (h1 hW)
        (left_mem_Icc.2 zero_le_one) ht
      rw [M.zs,sub_zero,Real.norm_of_nonneg ht.1] at h3
      exact h3.trans (mul_le_of_le_one_right (div_nonneg (M.zD _ _) N.hm_g.le) ht.2)
  rcases le_or_gt 0 t with h | h
  · rw [Lam,wW,if_pos h,if_pos h]
    exact ⟨h1 hV t ⟨h,ht.2⟩,h2 hV t ⟨h,ht.2⟩⟩
  · have hm : -t ∈ Icc (0 : ℝ) 1 := ⟨by linarith,by linarith [ht.1]⟩
    rw [Lam,wW,if_neg (not_le.2 h),if_neg (not_le.2 h),norm_neg,← kg p V]
    exact ⟨h1 (by rwa [kg]) _ hm,h2 (by rwa [kg]) _ hm⟩
end Nb
end zr
end
end
-- END MODULE flow.lean

-- MODULE gconv.lean : Riem Flow
section
noncomputable section
namespace zr
open Metric Set Filter Topology
open scoped Classical
lemma Qx {f f':ℝ → ℝ} {k:ℝ} (hd:∀ t∈Icc (0:ℝ) 1,HasDerivAt f (f' t) t)
    (hm:∀ s t,0≤ s → s≤ t → t≤ 1 → k * (t - s)≤ f' t - f' s) {t:ℝ} (h0:0≤ t) (h1:t≤ 1) :
    f t≤(1 - t) * f 0 + t * f 1 - k / 2 * (t * (1 - t)):=by
  have hg:∀ t∈Icc (0:ℝ) 1,HasDerivAt (fun t => f t - k / 2 * t ^ 2) (f' t - k * t) t:=fun t ht => by
    refine ((hd t ht).fun_sub (((hasDerivAt_id t).fun_pow 2).const_mul (k / 2))).congr_deriv ?_
    simp; ring
  have hc:ConvexOn ℝ (Icc (0:ℝ) 1) fun t => f t - k / 2 * t ^ 2:=by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1) (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun s hs t ht hst => ?_
    rw [(hg s (interior_subset hs)).deriv,(hg t (interior_subset ht)).deriv]
    have hs':=interior_subset hs
    have ht':=interior_subset ht
    linarith [hm s t hs'.1 hst ht'.2]
  have h:=hc.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) (sub_nonneg.2 h1) h0 (by ring)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add] at h
  nlinarith [h]
variable {n:ℕ} {M:qt n}
namespace Nb
variable (N:Nb M)
include N
lemma Wn:∃ C,0≤ C∧∀ y∈closedBall M.a₀ N.r_m,∀ u,‖M.ze y u u‖≤ C * ‖u‖ ^ 2:=by
  obtain ⟨C,hC⟩:=((isCompact_closedBall M.a₀ N.r_m).prod
    (isCompact_closedBall (0:Euc n) 1)).exists_bound_of_continuousOn
    (M.wS.continuousOn.mono (prod_mono (closedBall_subset_ball N.hrm_lt) (subset_univ _)))
  have hC0:0≤ C:=(norm_nonneg _).trans
    (hC (M.a₀,0) ⟨mem_closedBall_self N.hr_m.le,mem_closedBall_self zero_le_one⟩)
  refine ⟨C,hC0,fun y hy u => ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · have := M.kJ y 0 0 0
    rw [smul_zero,mul_zero,zero_smul] at this
    rw [this]; simp
  · have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
    have h1:u = ‖u‖•(‖u‖⁻¹•u):=by rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
    have h2:=hC (y,‖u‖⁻¹•u) ⟨hy,mem_closedBall_zero_iff.2 (by
      rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hn.ne'])⟩
    have h3:M.ze y u u = (‖u‖ * ‖u‖)•M.ze y (‖u‖⁻¹•u) (‖u‖⁻¹•u):=by
      rw [← M.kJ,← h1]
    rw [h3,norm_smul,Real.norm_of_nonneg (by positivity),mul_comm,← pow_two]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
lemma QS {p:Euc n} (hp:p∈ball M.a₀ N.r_n):M.log p p = 0:=by
  have h1:=(N.hexp p hp 0 (by rw [M.ki]; exact N.hρ_0)).2.2.2.1
  rwa [N.exp_zero hp] at h1
lemma Wo {ε B:ℝ} (hε:0 < ε) (hε':ε≤ 1) (hB:0 < B):∃ ρ,0 < ρ∧ρ≤ N.r_n∧ρ≤ B ∧
    (∀ p₁∈ball M.a₀ ρ,∀ p₂∈ball M.a₀ ρ,∀ q∈ball M.a₀ ρ,
      ‖(M.log p₁ q - M.log p₂ q) - (p₂ - p₁)‖≤ ε * ‖p₂ - p₁‖) ∧
    ∀ p∈ball M.a₀ ρ,∀ q∈ball M.a₀ ρ,‖M.log p q‖≤ 4 * ρ:=by
  have hlo:=(hasStrictFDerivAt_iff_isLittleO.mp M.jM).bound hε
  obtain ⟨r_s,hr_s,hrs⟩:=Metric.mem_nhds_iff.mp hlo
  refine ⟨min (min N.r_n r_s) B,lt_min (lt_min N.hr_n hr_s) hB,(min_le_left _ _).trans (min_le_left _ _),
    min_le_right _ _,?_⟩
  have h1:min (min N.r_n r_s) B≤ r_s:=(min_le_left _ _).trans (min_le_right _ _)
  have h2:min (min N.r_n r_s) B≤ N.r_n:=(min_le_left _ _).trans (min_le_left _ _)
  generalize min (min N.r_n r_s) B = ρ at h1 h2
  have key:∀ p₁∈ball M.a₀ ρ,∀ p₂∈ball M.a₀ ρ,∀ q₁∈ball M.a₀ ρ,∀ q₂∈ball M.a₀ ρ,
      ‖(M.log p₁ q₁ - M.log p₂ q₂) - ((q₁ - p₁) - (q₂ - p₂))‖≤ ε * max ‖p₁ - p₂‖ ‖q₁ - q₂‖:=by
    intro p₁ hp₁ p₂ hp₂ q₁ hq₁ q₂ hq₂
    have hmem:((p₁,q₁),(p₂,q₂))∈ball ((M.a₀,M.a₀),(M.a₀,M.a₀)) r_s:=by
      rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq,Prod.dist_eq]
      exact max_lt (max_lt (ball_subset_ball h1 hp₁) (ball_subset_ball h1 hq₁))
        (max_lt (ball_subset_ball h1 hp₂) (ball_subset_ball h1 hq₂))
    have:=hrs hmem
    simpa [Prod.norm_def,sub_sub_sub_comm] using this
  constructor
  · intro p₁ hp₁ p₂ hp₂ q hq
    have:=key p₁ hp₁ p₂ hp₂ q hq q hq
    rw [sub_self q,norm_zero,max_eq_left (norm_nonneg _),norm_sub_rev p₁ p₂] at this
    rwa [show (q - p₁) - (q - p₂) = p₂ - p₁ by abel] at this
  · intro p hp q hq
    have:=key p hp p hp q hq p hp
    rw [N.QS (ball_subset_ball h2 hp),sub_zero,sub_self p,sub_zero,norm_zero,
      max_eq_right (norm_nonneg _)] at this
    have h3:‖q - p‖≤ 2 * ρ:=by
      rw [← dist_eq_norm]
      linarith [dist_triangle_right q p M.a₀,mem_ball.1 hp,mem_ball.1 hq]
    have h4:=norm_le_norm_add_norm_sub' (M.log p q) (q - p)
    nlinarith [norm_nonneg (q - p),norm_sub_rev (M.log p q) (q - p)]
lemma QT {y:Euc n} (hy:y∈closedBall M.a₀ N.r_m) (u v:Euc n) :
    |M.inner y u v|≤ N.M_g ^ 2 * ‖u‖ * ‖v‖:=by
  refine (M.jF (N.v3 hy) u v).trans ?_
  have:=mul_le_mul (N.hmbd y hy u).2 (N.hmbd y hy v).2 (M.zD _ _) (mul_nonneg N.hM_g.le (norm_nonneg _))
  linarith
lemma Qn {ρ ε C:ℝ} (hC0:0≤ C)
    (hC:∀ y∈closedBall M.a₀ N.r_m,∀ u,‖M.ze y u u‖≤ C * ‖u‖ ^ 2)
    (hl1:∀ p₁∈ball M.a₀ ρ,∀ p₂∈ball M.a₀ ρ,∀ q∈ball M.a₀ ρ,
      ‖(M.log p₁ q - M.log p₂ q) - (p₂ - p₁)‖≤ ε * ‖p₂ - p₁‖)
    (hl2:∀ p∈ball M.a₀ ρ,∀ q∈ball M.a₀ ρ,‖M.log p q‖≤ 4 * ρ) (hε:0≤ ε) (hρ:0 < ρ)
    {p V z:Euc n} (hp:p∈ball M.a₀ N.r_n) (hV:M.qe p V < N.ρ_0)
    (hsm:N.M_g ^ 2 * (ε + C * (M.qe p V / N.m_g)) + 4 * ρ * (N.L_g + N.M_g ^ 2 * C)≤ N.m_g ^ 2 / 2)
    (hin:∀ t∈Icc (0:ℝ) 1,M.qy p V t∈ball M.a₀ ρ) (hz:z∈ball M.a₀ ρ) {s t:ℝ} (hs:0≤ s)
    (hst:s≤ t) (ht:t≤ 1) :
    M.qe p V ^ 2 * (t - s)≤ 2 * (M.inner (M.qy p V s) (M.log (M.qy p V s) z) (M.qw p V s) -
      M.inner (M.qy p V t) (M.log (M.qy p V t) z) (M.qw p V t)):=by
  obtain ⟨htgt,hU,-⟩:=N.jc hp hV
  have hrm:∀ t∈Icc (0:ℝ) 1,M.qy p V t∈closedBall M.a₀ N.r_m:=fun t ht =>
    ball_subset_closedBall ((N.hexp p hp V hV).2.2.2.2.2 t ht)
  have hsp:∀ t∈Icc (0:ℝ) 1,M.inner (M.qy p V t) (M.qw p V t) (M.qw p V t) = M.qe p V ^ 2 :=
    fun t ht => by
      rw [M.w5 htgt hU ht,M.kA (N.v3 (ball_subset_closedBall (ball_subset_ball N.xg hp)))]
  have hvel:∀ t∈Icc (0:ℝ) 1,‖M.qw p V t‖≤ M.qe p V / N.m_g:=fun t ht => by
    have:=(N.xy hp hV (t:=t) ⟨by linarith [ht.1],ht.2⟩).1
    rwa [wW,if_pos ht.1] at this
  have hl0:0≤ M.qe p V:=M.zD p V
  have hmg:=N.hm_g
  have hℓ:M.qe p V = N.m_g * (M.qe p V / N.m_g):=by field_simp
  have ha0:0≤ M.qe p V / N.m_g:=div_nonneg hl0 hmg.le
  generalize hℓe:M.qe p V = ℓ at *
  generalize ℓ / N.m_g = a at *
  have hsI:s∈Icc (0:ℝ) 1:=⟨hs,hst.trans ht⟩
  have htI:t∈Icc (0:ℝ) 1:=⟨hs.trans hst,ht⟩
  have hsub:Icc s t⊆Icc (0:ℝ) 1:=Icc_subset_Icc hs ht
  have hξ:∀ τ∈Icc s t,‖M.qw p V τ - M.qw p V s‖≤ C * a ^ 2 * (t - s):=fun τ hτ => by
    have h1:=(convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le (C:=C * a ^ 2)
      (fun x hx => (M.w4 htgt hU (hsub hx)).hasDerivWithinAt) (fun x hx => by
        rw [norm_neg]
        exact (hC _ (hrm x (hsub hx)) _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hvel x (hsub hx)) 2) hC0))
      (left_mem_Icc.2 hst) hτ
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Real.norm_of_nonneg (by linarith [hτ.1])]; linarith [hτ.2]
  have hx1:‖M.qy p V t - M.qy p V s‖≤ a * (t - s):=by
    have h1:=(convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le (C:=a)
      (fun x hx => (M.qW htgt (hsub hx)).hasDerivWithinAt) (fun x hx => hvel x (hsub hx))
      (left_mem_Icc.2 hst) (right_mem_Icc.2 hst)
    rwa [Real.norm_of_nonneg (by linarith)] at h1
  have hx2:‖(M.qy p V t - M.qy p V s) - (t - s)•M.qw p V s‖≤ C * a ^ 2 * (t - s):=by
    have h1:=(convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le (C:=C * a ^ 2 * (t - s))
      (f:=fun τ => M.qy p V τ - τ•M.qw p V s) (f':=fun τ => M.qw p V τ - M.qw p V s)
      (fun x hx => by
        have:=(M.qW htgt (hsub hx)).fun_sub ((hasDerivAt_id x).smul_const (M.qw p V s))
        rw [one_smul] at this
        exact this.hasDerivWithinAt) hξ (left_mem_Icc.2 hst) (right_mem_Icc.2 hst)
    have e:(M.qy p V t - t•M.qw p V s) - (M.qy p V s - s•M.qw p V s) =
        (M.qy p V t - M.qy p V s) - (t - s)•M.qw p V s:=by rw [sub_smul]; abel
    simp only [e] at h1
    rw [Real.norm_of_nonneg (by linarith)] at h1
    refine h1.trans (mul_le_of_le_one_right (by have:=sub_nonneg.2 hst; positivity) (by linarith))
  have hξt:=hξ t (right_mem_Icc.2 hst)
  have e1:=hl1 _ (hin s hsI) _ (hin t htI) z hz
  have e2:=hl2 _ (hin t htI) z hz
  have r1:=hrm s hsI
  have r2:=hrm t htI
  have v1:=hvel s hsI
  have q1:=hsp s hsI
  generalize M.qy p V s = x₁ at *
  generalize M.qy p V t = x₂ at *
  generalize M.qw p V s = ξ₁ at *
  generalize M.qw p V t = ξ₂ at *
  generalize M.log x₁ z = l₁ at *
  generalize M.log x₂ z = l₂ at *
  have hτ:0≤ t - s:=sub_nonneg.2 hst
  generalize t - s = τ at *
  have split:M.inner x₁ l₁ ξ₁ - M.inner x₂ l₂ ξ₂ = τ * M.inner x₁ ξ₁ ξ₁ +
      M.inner x₁ (l₁ - l₂ - τ•ξ₁) ξ₁ + (M.inner x₁ l₂ ξ₁ - M.inner x₂ l₂ ξ₁) - M.inner x₂ l₂ (ξ₂ - ξ₁):=by
    rw [M.inner_sub_left,M.inner_sub_left,M.inner_smul_left,M.inner_sub_right]; ring
  have b1:‖l₁ - l₂ - τ•ξ₁‖≤(ε * a + C * a ^ 2) * τ:=by
    have:l₁ - l₂ - τ•ξ₁ = (l₁ - l₂ - (x₂ - x₁)) + (x₂ - x₁ - τ•ξ₁):=by abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    have:=e1.trans (mul_le_mul_of_nonneg_left hx1 hε)
    linarith
  have hM2:0≤ N.M_g ^ 2:=sq_nonneg _
  have c1:|M.inner x₁ (l₁ - l₂ - τ•ξ₁) ξ₁|≤ N.M_g ^ 2 * ((ε * a + C * a ^ 2) * τ) * a :=
    (N.QT r1 _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left b1 hM2) v1 (norm_nonneg _) (by positivity))
  have c2:|M.inner x₁ l₂ ξ₁ - M.inner x₂ l₂ ξ₁|≤ N.L_g * (a * τ) * (4 * ρ) * a:=by
    refine (N.hmlip x₁ r1 x₂ r2 l₂ ξ₁).trans ?_
    rw [norm_sub_rev]
    have hL:=N.hL_g
    gcongr
  have c3:|M.inner x₂ l₂ (ξ₂ - ξ₁)|≤ N.M_g ^ 2 * (4 * ρ) * (C * a ^ 2 * τ):=by
    refine (N.QT r2 _ _).trans ?_
    gcongr
  have d1:=(abs_le.1 c1).1
  have d2:=(abs_le.1 c2).1
  have d3:=(abs_le.1 c3).2
  have hfin:a ^ 2 * τ * (N.M_g ^ 2 * (ε + C * a) + 4 * ρ * (N.L_g + N.M_g ^ 2 * C)) ≤
      a ^ 2 * τ * (N.m_g ^ 2 / 2):=mul_le_mul_of_nonneg_left hsm (by positivity)
  rw [split,q1]
  have hℓ2:ℓ ^ 2 = N.m_g ^ 2 * a ^ 2:=by rw [hℓ]; ring
  rw [hℓ2]
  nlinarith [d1,d2,d3,hfin]
lemma QU {y:Euc n} (hy:y∈ball M.a₀ N.r_n) :
    HasStrictFDerivAt (fun x:Euc n × Euc n => M.log x.1 x.2)
      (ContinuousLinearMap.snd ℝ (Euc n) (Euc n) - ContinuousLinearMap.fst ℝ (Euc n) (Euc n)) (y,y):=by
  have hyr1:=N.v3 (ball_subset_closedBall (ball_subset_ball N.xg hy))
  obtain ⟨hsrc,LE,hLE⟩:=N.hE y (ball_subset_ball N.hrn_re hy) 0 (mem_ball_self N.hr_e)
  have hE0:M.EMap (y,0) = (y,y):=Prod.ext rfl (N.exp_zero hy)
  have h1:∀ h,LE (h,0) = (h,h):=fun h => by
    have hc:HasDerivAt (fun s:ℝ => (y + s•h,(0:Euc n))) (h,0) 0:=by
      have:=((hasDerivAt_id (0:ℝ)).smul_const h).const_add y
      rw [one_smul] at this
      exact this.prodMk (hasDerivAt_const _ _)
    have hL:HasFDerivAt M.EMap (LE:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (y + (0:ℝ)•h,0):=by
      rw [zero_smul,add_zero]; exact hLE.hasFDerivAt
    have hd:=hL.comp_hasDerivAt (0:ℝ) hc
    have hd2:HasDerivAt (fun s:ℝ => (y + s•h,y + s•h)) (h,h) 0:=by
      have:=((hasDerivAt_id (0:ℝ)).smul_const h).const_add y
      rw [one_smul] at this
      exact this.prodMk this
    refine hd.unique (hd2.congr_of_eventuallyEq ?_)
    have hcont:Continuous fun s:ℝ => y + s•h:=by fun_prop
    have:(fun s:ℝ => y + s•h) ⁻¹' ball M.a₀ N.r_n∈𝓝 (0:ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa using hy))
    filter_upwards [this] with s hs
    exact Prod.ext rfl (N.exp_zero hs)
  have h2:∀ k,M.qe y k < N.ρ_0 → LE (0,k) = (0,k):=fun k hk => by
    have hc:HasDerivWithinAt (fun s:ℝ => (y,s•k)) ((0:Euc n),k) (Ici 0) 0:=by
      have:=((hasDerivAt_id (0:ℝ)).smul_const k)
      rw [one_smul] at this
      exact ((hasDerivAt_const _ _).prodMk this).hasDerivWithinAt
    have hL:HasFDerivAt M.EMap (LE:(Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (y,(0:ℝ)•k):=by
      rw [zero_smul]; exact hLE.hasFDerivAt
    have hd:=hL.comp_hasDerivWithinAt (0:ℝ) hc
    have h3:=(N.vT hy hk (t:=0) ⟨by norm_num,by norm_num⟩).1
    rw [wW,if_pos le_rfl,M.kI] at h3
    have hd2:HasDerivWithinAt (fun s:ℝ => (y,Lam M y k s)) ((0:Euc n),k) (Ici 0) 0 :=
      (hasDerivWithinAt_const _ _ _).prodMk h3
    refine (uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ hd (hd2.congr_of_eventuallyEq ?_ ?_)
    · have : Icc (0 : ℝ) 1 ∈ 𝓝[≥] (0 : ℝ) := Icc_mem_nhdsGE zero_lt_one
      filter_upwards [this] with s hs
      exact Prod.ext rfl (N.Q9 hy hk ⟨by linarith [hs.1],hs.2⟩)
    · exact Prod.ext rfl (N.Q9 hy hk ⟨by norm_num,by norm_num⟩)
  have h3:∀ k,LE (0,k) = (0,k):=fun k => by
    have h0:=M.zD y k
    have hρ:=N.hρ_0
    let c:ℝ:=N.ρ_0 / (2 * (M.qe y k + 1))
    have hc:0 < c:=by positivity
    have hck:M.qe y (c•k) < N.ρ_0:=by
      rw [jb _ _ hc.le,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
      nlinarith
    have h4:=h2 _ hck
    have h5:((0:Euc n),c•k) = c•((0:Euc n),k):=by rw [Prod.smul_mk,smul_zero]
    rw [h5,map_smul] at h4
    exact smul_right_injective _ hc.ne' h4
  have h4:∀ a b,LE.symm (a,b) = (a,b - a):=fun a b => by
    rw [LE.symm_apply_eq]
    have:(a,b - a) = (a,(0:Euc n)) + (0,b - a):=by simp
    rw [this,map_add,h1,h3]; simp
  have hsymm:M.qA.symm (y,y) = (y,0):=by
    have:=M.qA.left_inv hsrc
    have h5:M.qA (y,0) = (y,y):=hE0
    rwa [h5] at this
  have htgt:(y,y)∈M.qA.target:=(N.hlog y hy y hy).1
  have hs:=M.qA.hasStrictFDerivAt_symm htgt (f':=LE) (by rw [hsymm]; exact hLE)
  have h:=(ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).hasStrictFDerivAt.comp (y,y) hs
  refine h.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
  change (LE.symm x).2 = x.2 - x.1
  rw [show x = (x.1,x.2) from rfl,h4]
end Nb
end zr
end
end
-- END MODULE gconv.lean

-- MODULE pkgex.lean : Riem Flow Gconv Geo
section
noncomputable section
namespace zr
open Metric Set Filter Topology Manifold
open scoped Manifold ContDiff Bundle ENNReal RealInnerProductSpace Classical
open M507 (Pl)
universe w
section Chart
variable {n:ℕ} {X:Type w} [MetricSpace X] [ChartedSpace (Euc n) X] [IsManifold (𝓡 n) ∞ X]
  [Bundle.RiemannianBundle (fun x:X => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (fun x:X => TangentSpace (𝓡 n) x)]
  [IsRiemannianManifold (𝓡 n) X]
def Wv (x₀:X) (M:qt n):Prop :=
  M.a₀ = chartAt (Euc n) x₀ x₀∧ball M.a₀ M.r₁⊆(chartAt (Euc n) x₀).target ∧
  ∀ y∈ball M.a₀ M.r₁,∀ u v:Euc n,
    M.inner y u v =
      ⟪(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ ((chartAt (Euc n) x₀).symm y) u,
       (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ ((chartAt (Euc n) x₀).symm y) v⟫
omit [IsRiemannianManifold (𝓡 n) X] in
lemma We (x₀:X):∃ M:qt n,Wv x₀ M:=by
  obtain ⟨r₁,hr₁,htgt,hg_sm,hg_symm,hinner_eq,hg_pos⟩:=yW (n:=n) x₀
  exact ⟨{ a₀:=chartAt (Euc n) x₀ x₀
           r₁:=r₁
           hr₁:=hr₁
           g:=_
           hg_smooth:=hg_sm
           hg_symm:=hg_symm
           hg_pos:=hg_pos },rfl,htgt,hinner_eq⟩
lemma Qi (hn:0 < n) {x₀:X} {M:qt n} (h:Wv x₀ M) (N:Nb M) {p q:Euc n}
    (hp:p∈ball M.a₀ N.r_n) (hq:q∈ball M.a₀ N.r_n) :
    dist ((chartAt (Euc n) x₀).symm p) ((chartAt (Euc n) x₀).symm q) = M.qe p (M.log p q) :=
  jY hn x₀ M h.1 h.2.1 h.2.2 N.hr_g N.hr_m N.hr_e N.hr_n N.hρ_0 N.hrm_lt N.hrn_re N.hre_rm
    N.hrm_rg N.hm_g N.hmbd N.hrg N.hexp N.hlog hp hq
lemma WT (hn:0 < n) {x₀:X} {M:qt n} (h:Wv x₀ M) (N:Nb M) {κ:ℝ → Euc n} {q k:Euc n}
    {t:ℝ} (hκ:HasDerivAt κ k t) (hq:q∈ball M.a₀ N.r_n) (hp:κ t∈ball M.a₀ N.r_n) :
    HasDerivAt (fun s:ℝ => dist ((chartAt (Euc n) x₀).symm (κ s)) ((chartAt (Euc n) x₀).symm q) ^ 2)
      (-2 * M.inner (κ t) (M.log (κ t) q) k) t :=
  yt hn x₀ M h.1 h.2.1 h.2.2 N.hr_g N.hr_m N.hr_e N.hr_n N.hρ_0 N.hrm_lt N.hrn_re N.hre_rm
    N.hrm_rg N.hm_g N.hmbd N.hrg N.hexp N.hlog hκ hq hp
end Chart
lemma frame (M:qt 2) {y:Euc 2} (hy:y∈ball M.a₀ M.r₁) :
    ∃ L:Pl ≃ₗ[ℝ] Euc 2,∀ v,M.qe y (L v) = ‖v‖:=by
  let e0:Euc 2:=EuclideanSpace.single 0 1
  let e1:Euc 2:=EuclideanSpace.single 1 1
  have h0:e0 ≠ 0:=fun h => by simpa [e0] using congrFun (congrArg WithLp.ofLp h) 0
  have ha:=M.j9 hy h0
  let f1:Euc 2:=e1 - (M.inner y e1 e0 / M.inner y e0 e0)•e0
  have h1:f1 ≠ 0:=fun h => by simpa [f1,e0,e1] using congrFun (congrArg WithLp.ofLp h) 1
  have hb:=M.j9 hy h1
  have ho:M.inner y f1 e0 = 0:=by
    simp only [f1]
    rw [M.inner_sub_left,M.inner_smul_left,div_mul_cancel₀ _ ha.ne',sub_self]
  have ho':M.inner y e0 f1 = 0:=by rw [M.kn hy,ho]
  generalize e0 = a at *
  generalize f1 = b at *
  let L:Pl →ₗ[ℝ] Euc 2 :=
    { toFun:=fun v => (v 0 * (M.qe y a)⁻¹)•a + (v 1 * (M.qe y b)⁻¹)•b
      map_add':=fun v w => by simp only [PiLp.add_apply,add_mul,add_smul]; abel
      map_smul':=fun c v => by
        simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,smul_add,smul_smul,mul_assoc] }
  have hsa:=M.kA hy a
  have hsb:=M.kA hy b
  have hna:M.qe y a ≠ 0:=fun h => by rw [h] at hsa; simp at hsa; linarith
  have hnb:M.qe y b ≠ 0:=fun h => by rw [h] at hsb; simp at hsb; linarith
  have hL:∀ v,M.qe y (L v) = ‖v‖:=fun v => by
    rw [qt.qe,EuclideanSpace.norm_eq]
    congr 1
    change M.inner y ((v 0 * (M.qe y a)⁻¹)•a + (v 1 * (M.qe y b)⁻¹)•b)
      ((v 0 * (M.qe y a)⁻¹)•a + (v 1 * (M.qe y b)⁻¹)•b) = _
    simp only [M.inner_add_left,M.inner_add_right,M.inner_smul_left,M.inner_smul_right,ho,ho',← hsa,← hsb,
      Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]
    field_simp
    ring
  have hinj:Function.Injective L:=(injective_iff_map_eq_zero L).2 fun v hv => by
    have:=hL v
    rw [hv,M.ki] at this
    exact norm_eq_zero.1 this.symm
  exact ⟨LinearEquiv.ofInjectiveEndo L hinj,hL⟩
variable {X:Type w} [MetricSpace X]
structure LP (R c:ℝ) (q:X) (e:Pl → X):Prop where
  zero:e 0 = q
  line:∀ u s t,‖u‖ = 1 → |s|≤ R → |t|≤ R → dist (e (s•u)) (e (t•u)) = |s - t|
  surj:∀ x,dist q x≤ R → ∃ v,‖v‖≤ R∧e v = x
  cont:ContinuousOn e (closedBall 0 R)
  conv:∀ p w t,‖w‖≤ R → dist p q≤ R → dist p (e w)≤ R → 0≤ t → t≤ 1 →
    dist p (e (t•w)) ^ 2≤(1 - t) * dist p q ^ 2 + t * dist p (e w) ^ 2 - c * (t * (1 - t)) * ‖w‖ ^ 2
  inf:∀ v w,‖v‖≤ R → ‖w‖≤ R →
    Tendsto (fun t:ℝ => dist (e (t•v)) (e (t•w)) / t) (𝓝[>] 0) (𝓝 ‖v - w‖)
lemma LP.mono {R R' c c':ℝ} {q:X} {e:Pl → X} (h:LP R c q e) (hR0:0 < R') (hR:R'≤ R) (hc:c'≤ c) :
    LP R' c' q e where
  zero:=h.zero
  line u s t hu hs ht:=h.line u s t hu (hs.trans hR) (ht.trans hR)
  surj x hx:=by
    obtain ⟨v,hv,rfl⟩:=h.surj x (hx.trans hR)
    refine ⟨v,?_,rfl⟩
    rcases eq_or_ne v 0 with rfl | h0
    · simpa using hR0.le
    · have hn : 0 < ‖v‖ := norm_pos_iff.2 h0
      have:=h.line (‖v‖⁻¹•v) 0 ‖v‖ (by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hn.ne'])
        (by simpa using hR0.le.trans hR) (by simpa using hv)
      rw [zero_smul,h.zero,smul_smul,mul_inv_cancel₀ hn.ne',one_smul,zero_sub,abs_neg,abs_norm] at this
      rwa [← this]
  cont:=h.cont.mono (closedBall_subset_closedBall hR)
  conv p w t hw h1 h2 h3 h4:=by
    have:=h.conv p w t (hw.trans hR) (h1.trans hR) (h2.trans hR) h3 h4
    have h5:c' * (t * (1 - t)) * ‖w‖ ^ 2≤ c * (t * (1 - t)) * ‖w‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (mul_nonneg h3 (by linarith))) (sq_nonneg _)
    linarith
  inf v w hv hw:=h.inf v w (hv.trans hR) (hw.trans hR)
variable [ChartedSpace (Euc 2) X] [IsManifold (𝓡 2) ∞ X]
  [Bundle.RiemannianBundle (fun x:X => TangentSpace (𝓡 2) x)]
  [IsContMDiffRiemannianBundle (𝓡 2) ∞ (Euc 2) (fun x:X => TangentSpace (𝓡 2) x)]
  [IsRiemannianManifold (𝓡 2) X]
theorem Wf (x₀:X):∃ δ > 0,∃ R > 0,∃ c > 0,∀ q∈ball x₀ δ,∃ e:Pl → X,LP R c q e:=by
  obtain ⟨M,hM⟩:=We (n:=2) x₀
  obtain ⟨N⟩:=ZX M two_pos
  obtain ⟨C,hC0,hC⟩:=N.Wn
  have hm:=N.hm_g
  have hMg:=N.hM_g
  have hLg:=N.hL_g
  obtain ⟨ε,hε,hε1,hε2⟩:∃ ε:ℝ,0 < ε∧ε≤ 1∧N.M_g ^ 2 * ε≤ N.m_g ^ 2 / 8 :=
    ⟨min 1 (N.m_g ^ 2 / (8 * N.M_g ^ 2)),lt_min one_pos (by positivity),min_le_left _ _,by
      calc N.M_g ^ 2 * min 1 (N.m_g ^ 2 / (8 * N.M_g ^ 2))≤ N.M_g ^ 2 * (N.m_g ^ 2 / (8 * N.M_g ^ 2)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
        _ = N.m_g ^ 2 / 8:=by field_simp⟩
  obtain ⟨ρ,hρ,hρn,hρB,hl1,hl2⟩:=N.Wo (ε:=ε) (B:=N.m_g ^ 2 / (32 * (N.L_g + N.M_g ^ 2 * C + 1)))
    hε hε1 (by positivity)
  have hρ2:4 * ρ * (N.L_g + N.M_g ^ 2 * C)≤ N.m_g ^ 2 / 8:=by
    have h1:0 < N.L_g + N.M_g ^ 2 * C + 1:=by positivity
    rw [le_div_iff₀ (by positivity)] at hρB
    nlinarith
  let φ:=chartAt (Euc 2) x₀
  have ha₀:M.a₀ = φ x₀:=hM.1
  have hWo:φ.source ∩ φ ⁻¹' ball M.a₀ (ρ / 4)∈𝓝 x₀ :=
    (φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source isOpen_ball).mem_nhds
      ⟨mem_chart_source _ x₀,show φ x₀∈ball M.a₀ (ρ / 4) by rw [ha₀]; exact mem_ball_self (by linarith)⟩
  obtain ⟨δ₀,hδ₀,hδW⟩:=Metric.mem_nhds_iff.1 hWo
  obtain ⟨R,hR,hR1,hR2,hR3,hR4⟩:∃ R:ℝ,0 < R∧R≤ δ₀ / 4∧2 * R < N.ρ_0∧R / N.m_g≤ ρ / 4 ∧
      N.M_g ^ 2 * (C * (R / N.m_g))≤ N.m_g ^ 2 / 8:=by
    refine ⟨min (min (δ₀ / 4) (N.ρ_0 / 4)) (min (N.m_g * ρ / 4) (N.m_g ^ 3 / (8 * (N.M_g ^ 2 * C + 1)))),
      lt_min (lt_min (by linarith) (by linarith [N.hρ_0])) (lt_min (by positivity) (by positivity)),
      (min_le_left _ _).trans (min_le_left _ _),?_,?_,?_⟩
    · have := (min_le_left (min (δ₀ / 4) (N.ρ_0 / 4)) (min (N.m_g * ρ / 4)
        (N.m_g ^ 3 / (8 * (N.M_g ^ 2 * C + 1))))).trans (min_le_right _ _)
      linarith [N.hρ_0]
    · rw [div_le_iff₀ hm]
      have:=(min_le_right (min (δ₀ / 4) (N.ρ_0 / 4)) (min (N.m_g * ρ / 4)
        (N.m_g ^ 3 / (8 * (N.M_g ^ 2 * C + 1))))).trans (min_le_left _ _)
      linarith
    · have h1 := (min_le_right (min (δ₀ / 4) (N.ρ_0 / 4)) (min (N.m_g * ρ / 4)
        (N.m_g ^ 3 / (8 * (N.M_g ^ 2 * C + 1))))).trans (min_le_right _ _)
      generalize min (min (δ₀ / 4) (N.ρ_0 / 4)) (min (N.m_g * ρ / 4)
        (N.m_g ^ 3 / (8 * (N.M_g ^ 2 * C + 1)))) = R at h1
      have h0:0≤ N.M_g ^ 2 * C:=by positivity
      have h2:R / N.m_g≤ N.m_g ^ 2 / (8 * (N.M_g ^ 2 * C + 1)):=by
        rw [div_le_iff₀ hm]
        refine h1.trans (le_of_eq ?_)
        field_simp
      calc N.M_g ^ 2 * (C * (R / N.m_g)) = (N.M_g ^ 2 * C) * (R / N.m_g):=by ring
        _≤(N.M_g ^ 2 * C) * (N.m_g ^ 2 / (8 * (N.M_g ^ 2 * C + 1))):=mul_le_mul_of_nonneg_left h2 h0
        _≤ N.m_g ^ 2 / 8:=by
            rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [sq_nonneg N.m_g]
  refine ⟨δ₀ / 2,by linarith,R,hR,1 / 2,by norm_num,fun q hq => ?_⟩
  have hnear:∀ x,dist q x≤ R → ∃ z∈ball M.a₀ (ρ / 4),φ.symm z = x:=fun x hx => by
    obtain ⟨h1,h2⟩:=hδW (show x∈ball x₀ δ₀ by
      rw [mem_ball,dist_comm]
      linarith [dist_triangle x₀ q x,mem_ball'.1 hq])
    exact ⟨φ x,h2,φ.left_inv h1⟩
  obtain ⟨y,hy4,rfl⟩:=hnear q (by rw [dist_self]; exact hR.le)
  have hyn:y∈ball M.a₀ N.r_n:=ball_subset_ball (by linarith) hy4
  have h4n:∀ {z},z∈ball M.a₀ (ρ / 4) → z∈ball M.a₀ ρ:=fun hz => ball_subset_ball (by linarith) hz
  obtain ⟨L,hL⟩:=frame M (N.v3 (ball_subset_closedBall (ball_subset_ball N.xg hyn)))
  have hLρ:∀ {v:Pl},‖v‖≤ R → M.qe y (L v) < N.ρ_0:=fun hv => by rw [hL]; linarith
  have hstay:∀ {v:Pl},‖v‖≤ R → ∀ t∈Icc (-1:ℝ) 1,Lam M y (L v) t∈ball M.a₀ ρ:=fun {v} hv t ht => by
    have h1:=(N.xy hyn (hLρ hv) ht).2
    rw [hL] at h1
    have h2:‖v‖ / N.m_g≤ R / N.m_g:=div_le_div_of_nonneg_right hv hm.le
    rw [mem_ball]
    have h3:=dist_triangle (Lam M y (L v) t) y M.a₀
    rw [dist_eq_norm (Lam M y (L v) t) y] at h3
    linarith [mem_ball.1 hy4]
  have hexp:∀ {v:Pl},‖v‖≤ R → ∀ t∈Icc (-1:ℝ) 1,M.exp y (L (t•v)) = Lam M y (L v) t :=
    fun {v} hv t ht => by rw [map_smul]; exact N.Q9 hyn (hLρ hv) ht
  have h01:∀ {t:ℝ},t∈Icc (0:ℝ) 1 → t∈Icc (-1:ℝ) 1:=fun ht => ⟨by linarith [ht.1],ht.2⟩
  have hγ:∀ {v:Pl} {t:ℝ},0≤ t → Lam M y (L v) t = M.qy y (L v) t:=fun h => if_pos h
  refine ⟨fun v => φ.symm (M.exp y (L v)),?_,?_,?_,?_,?_,?_⟩
  · simp only [map_zero]; rw [N.exp_zero hyn]
  · -- lines
    have key:∀ u s t,‖u‖ = 1 → |s|≤ R → |t|≤ R → s≤ t →
        dist (φ.symm (M.exp y (L (s•u)))) (φ.symm (M.exp y (L (t•u)))) = |s - t|:=by
      intro u s t hu hs ht hst
      have hRu:‖R•u‖≤ R:=by rw [norm_smul,hu,mul_one,Real.norm_of_nonneg hR.le]
      have hI:∀ {s:ℝ},|s|≤ R → s / R∈Icc (-1:ℝ) 1:=fun {s} hs => by
        rw [mem_Icc,← abs_le,abs_div,abs_of_pos hR,div_le_one hR]; exact hs
      have hsm:∀ s:ℝ,s•u = (s / R)•(R•u):=fun s => by rw [smul_smul,div_mul_cancel₀ _ hR.ne']
      rw [hsm s,hsm t,hexp hRu _ (hI hs),hexp hRu _ (hI ht)]
      have m1:=ball_subset_ball hρn (hstay hRu _ (hI hs))
      have m2:=ball_subset_ball hρn (hstay hRu _ (hI ht))
      have hLR:M.qe y (L (R•u)) = R:=by rw [hL,norm_smul,hu,mul_one,Real.norm_of_nonneg hR.le]
      rw [Qi two_pos hM N m1 m2,N.Zu hyn (by rw [hLR]; exact hR2) (hI hs).1
        (div_le_div_of_nonneg_right hst hR.le) (hI ht).2 m1,hLR,abs_sub_comm,abs_of_nonneg (by linarith)]
      field_simp
    intro u s t hu hs ht
    rcases le_total s t with h | h
    · exact key u s t hu hs ht h
    · rw [dist_comm,key u t s hu ht hs h,abs_sub_comm]
  · -- surjectivity
    intro x hx
    obtain ⟨z,hz,rfl⟩:=hnear x hx
    have hzn:=ball_subset_ball hρn (h4n hz)
    refine ⟨L.symm (M.log y z),?_,?_⟩
    · rw [← hL,L.apply_symm_apply,← Qi two_pos hM N hyn hzn]; exact hx
    · simp only [L.apply_symm_apply]; rw [(N.hlog y hyn z hzn).2.2.2.1]
  · -- continuity
    intro v hv
    have hv':‖v‖≤ R:=mem_closedBall_zero_iff.1 hv
    have h1:=N.hexp y hyn (L v) (hLρ hv')
    have h2:ContinuousAt (M.exp y) (L v):=(M.gauss_lemma N.hrg
      (ball_subset_ball (N.xg.trans N.hrm_rg) hyn) (ball_subset_ball (N.hre_rm.trans N.hrm_rg) h1.1) 0).1.continuousAt
    have h3:ContinuousAt φ.symm (M.exp y (L v)):=φ.continuousAt_symm
      (hM.2.1 (N.v3 (ball_subset_closedBall h1.2.1)))
    have h4:ContinuousAt L v:=(LinearMap.continuous_of_finiteDimensional (L:Pl →ₗ[ℝ] Euc 2)).continuousAt
    have h5:ContinuousAt (fun v => M.exp y (L v)) v:=ContinuousAt.comp (g:=M.exp y) (f:=L) h2 h4
    exact (ContinuousAt.comp (g:=φ.symm) (f:=fun v => M.exp y (L v)) h3 h5).continuousWithinAt
  · -- convexity
    intro p w t hw hpq _ h0 h1
    obtain ⟨z,hz,rfl⟩:=hnear p (by rw [dist_comm]; exact hpq)
    have hzn:=ball_subset_ball hρn (h4n hz)
    have hgood:=N.jc hyn (hLρ hw)
    have hin:∀ t∈Icc (0:ℝ) 1,M.qy y (L w) t∈ball M.a₀ ρ:=fun t ht => by
      rw [← hγ ht.1]; exact hstay hw t (h01 ht)
    have hsm:N.M_g ^ 2 * (ε + C * (M.qe y (L w) / N.m_g)) + 4 * ρ * (N.L_g + N.M_g ^ 2 * C) ≤
        N.m_g ^ 2 / 2:=by
      rw [hL]
      have h2:N.M_g ^ 2 * (C * (‖w‖ / N.m_g))≤ N.M_g ^ 2 * (C * (R / N.m_g)):=by gcongr
      nlinarith [sq_nonneg N.m_g]
    have hd:=Qx (k:=‖w‖ ^ 2)
      (f:=fun s => dist (φ.symm (M.qy y (L w) s)) (φ.symm z) ^ 2)
      (f':=fun s => -2 * M.inner (M.qy y (L w) s) (M.log (M.qy y (L w) s) z) (M.qw y (L w) s))
      (fun s hs => WT two_pos hM N (M.qW hgood.1 hs) hzn (ball_subset_ball hρn (hin s hs)))
      (fun s t hs hst ht => by
        have:=N.Qn hC0 hC hl1 hl2 hε.le hρ hyn (hLρ hw) hsm hin (h4n hz) hs hst ht
        rw [hL] at this
        linarith) h0 h1
    have e1:∀ s∈Icc (0:ℝ) 1,M.exp y (L (s•w)) = M.qy y (L w) s:=fun s hs => by
      rw [hexp hw s (h01 hs),hγ hs.1]
    have e2:M.exp y (L w) = M.qy y (L w) 1:=by
      have:=e1 1 (right_mem_Icc.2 zero_le_one); rwa [one_smul] at this
    simp only [M.zs] at hd
    rw [e1 t ⟨h0,h1⟩,e2,dist_comm (φ.symm z),dist_comm (φ.symm z),dist_comm (φ.symm z)]
    linarith
  · -- infinitesimal distances
    intro v w hv hw
    have gv:=N.jc hyn (hLρ hv)
    have gw:=N.jc hyn (hLρ hw)
    have dv:=M.qW gv.1 (left_mem_Icc.2 zero_le_one)
    have dw:=M.qW gw.1 (left_mem_Icc.2 zero_le_one)
    rw [M.kI] at dv dw
    have hF:HasFDerivAt (fun x:Euc 2 × Euc 2 => M.log x.1 x.2)
        (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2) - ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))
        (M.qy y (L v) 0,M.qy y (L w) 0):=by
      rw [M.zs,M.zs]; exact (N.QU hyn).hasFDerivAt
    have dψ:=hF.comp_hasDerivAt (0:ℝ) (dv.prodMk dw)
    have hψ:=(hasDerivAt_iff_tendsto_slope_zero.1 dψ).mono_left
      (nhdsWithin_mono (0:ℝ) (fun x (hx:0 < x) => (ne_of_gt hx:x ≠ 0)))
    simp only [Function.comp_apply,zero_add,M.zs,N.QS hyn,sub_zero] at hψ
    have hx:Tendsto (M.qy y (L v)) (𝓝[>] 0) (𝓝 y):=by
      have:=((jZ (M:=M) y (L v)).tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
      rwa [M.zs] at this
    have hyr1:=N.v3 (ball_subset_closedBall (ball_subset_ball N.xg hyn))
    have hg:ContinuousAt (fun x:Euc 2 × Euc 2 => M.qe x.1 x.2) (y,L w - L v):=by
      refine Real.continuous_sqrt.continuousAt.comp ?_
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      have hgc:ContinuousAt (fun x:Euc 2 × Euc 2 => M.g x.1 i j) (y,L w - L v) :=
        ContinuousAt.comp (g:=fun y => M.g y i j) (f:=Prod.fst)
          ((M.hg_smooth i j).continuousOn.continuousAt (isOpen_ball.mem_nhds hyr1)) continuousAt_fst
      have hi:∀ i:Fin 2,ContinuousAt (fun x:Euc 2 × Euc 2 => x.2.ofLp i) (y,L w - L v):=fun i =>
        ((EuclideanSpace.proj i:Euc 2 →L[ℝ] ℝ).continuous.comp continuous_snd).continuousAt
      exact (hgc.mul (hi i)).mul (hi j)
    have hlim:=hg.tendsto.comp (hx.prodMk_nhds hψ)
    have hval:M.qe y (L w - L v) = ‖v - w‖:=by rw [← map_sub,hL,norm_sub_rev]
    simp only [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have htI:t∈Icc (0:ℝ) 1:=⟨ht.1.le,ht.2.le⟩
    have m1:=hstay hv t (h01 htI)
    have m2:=hstay hw t (h01 htI)
    rw [hexp hv t (h01 htI),hexp hw t (h01 htI),
      Qi two_pos hM N (ball_subset_ball hρn m1) (ball_subset_ball hρn m2),hγ ht.1.le,hγ ht.1.le]
    simp only [Function.comp_apply]
    rw [jb _ _ (inv_nonneg.2 ht.1.le),div_eq_inv_mul]
theorem xM [CompactSpace X]:Nonempty (M507.Pkg X):=by
  obtain ⟨R,hR,c,hc,h⟩:∃ R > 0,∃ c > 0,∀ q∈(univ:Set X),∃ e:Pl → X,LP R c q e:=by
    refine isCompact_univ.induction_on (p:=fun S => ∃ R > 0,∃ c > 0,∀ q∈S,∃ e:Pl → X,LP R c q e)
      ⟨1,one_pos,1,one_pos,fun q hq => absurd hq (notMem_empty q)⟩ ?_ ?_ ?_
    · rintro s t hst ⟨R,hR,c,hc,h⟩
      exact ⟨R,hR,c,hc,fun q hq => h q (hst hq)⟩
    · rintro s t ⟨R,hR,c,hc,h⟩ ⟨R',hR',c',hc',h'⟩
      refine ⟨min R R',lt_min hR hR',min c c',lt_min hc hc',fun q hq => ?_⟩
      rcases hq with hq | hq
      · obtain ⟨e,he⟩ := h q hq
        exact ⟨e,he.mono (lt_min hR hR') (min_le_left _ _) (min_le_left _ _)⟩
      · obtain ⟨e,he⟩ := h' q hq
        exact ⟨e,he.mono (lt_min hR hR') (min_le_right _ _) (min_le_right _ _)⟩
    · intro x _
      obtain ⟨δ,hδ,R,hR,c,hc,h⟩:=Wf x
      exact ⟨ball x δ,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ),R,hR,c,hc,h⟩
  choose e he using fun q => h q (mem_univ q)
  exact ⟨{ R:=R,c:=c,e:=e,hR:=hR,hc:=hc
           zero:=fun p => (he p).zero
           line:=fun p => (he p).line
           surj:=fun p => (he p).surj
           cont:=fun p => (he p).cont
           conv:=fun p q w t => (he q).conv p w t
           inf:=fun p => (he p).inf }⟩
end zr
end
end
-- END MODULE pkgex.lean

-- MODULE final.lean : OaiLib Geo Finite507 Riem Pkgex
section
noncomputable section
open Set Metric
open scoped ContDiff Manifold Bundle
namespace M507
open OAI.AlgebraicTopology.q6.qR
universe v
lemma xx {M:Type v} [TopologicalSpace M] [ChartedSpace Pl M]:z2 M 2:=fun x => by
  obtain ⟨r,hr,hb⟩:=Metric.isOpen_iff.1 (chartAt Pl x).open_target _ (mem_chart_target Pl x)
  let b:=OpenPartialHomeomorph.univBall (chartAt Pl x x) r
  let e:=b.trans (chartAt Pl x).symm
  have hs:e.source = univ:=by
    refine eq_univ_of_forall fun y => ?_
    rw [OpenPartialHomeomorph.trans_source]
    have h1:y∈b.source:=by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ y
    refine ⟨h1,hb ?_⟩
    have:=b.map_source h1
    rwa [OpenPartialHomeomorph.univBall_target _ hr] at this
  let E:=(EuclideanSpace.equiv (Fin 2) ℝ).symm
  have he:Topology.IsOpenEmbedding (e ∘ E) :=
    (e.isOpenEmbedding hs).comp E.toHomeomorph.isOpenEmbedding
  refine ⟨⟨e ∘ E,he.continuous⟩,he,0,?_⟩
  change (chartAt Pl x).symm (b (E 0)) = x
  rw [map_zero,OpenPartialHomeomorph.univBall_apply_zero]
  exact (chartAt Pl x).left_inv (mem_chart_source Pl x)
theorem hurwitz (M:Type v) [MetricSpace M] [ChartedSpace Pl M] [IsManifold (𝓡 2) ∞ M]
    [Bundle.RiemannianBundle (fun x:M => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ Pl (fun x:M => TangentSpace (𝓡 2) x)]
    [IsRiemannianManifold (𝓡 2) M] [CompactSpace M] [ConnectedSpace M] (base:M) (g:ℕ) (hg:2 < g)
    (Φ:Abelianization (FundamentalGroup M base) ≃*
      (Multiplicative (Fin (g - 1) → ℤ) × Multiplicative (ZMod 2))) :
    Finite (M ≃ᵢ M)∧Nat.card (M ≃ᵢ M)≤ 84 * (g - 2):=by
  obtain ⟨K⟩:=zr.xM (X:=M)
  have:LocallyPathConnectedSpace M:=ChartedSpace.locallyPathConnectedSpace Pl M
  have:PathConnectedSpace M:=pathConnectedSpace_iff_connectedSpace.2 inferInstance
  exact xp K xx base g hg Φ
end M507
end
end
-- END MODULE final.lean

theorem OMA.solution : type_of% @OMA.S_mo_507588.main := by
  intro M _ _ _ _ _ _ _ _ _ base g hg h
  obtain ⟨Φ⟩ := h
  exact M507.hurwitz M base g hg Φ
