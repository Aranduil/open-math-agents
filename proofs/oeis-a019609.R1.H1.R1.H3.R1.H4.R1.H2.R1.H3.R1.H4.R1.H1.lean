import OMAReductions.R_oeis_a019609_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1

/-!
-- Source: https://github.com/openai/math/tree/0a7d702/lean/OAI/NumberTheory/Transcendence
-- Credit: OpenAI (openai/math, commit 0a7d702, Apache License 2.0)
Adapted under Apache License 2.0 into a shallow 4-ary reduction tree (<= 4 levels below H1).
-/

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Connectivity ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
private lemma twice (A B : Type) {C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra A B] [Algebra A C] [Algebra B C]
    [IsScalarTower k A B] [IsScalarTower k A C] [IsScalarTower k B C] [IsScalarTower A B C]
    {ι : k →+* ℂ} (y : Sol ι C) :
    (y.restrict B).restrict A = y.restrict A :=
  Sol.ext fun a => congrArg _ (IsScalarTower.algebraMap_apply A B C a).symm
lemma exists_projection_through [SmoothCurve k A] (ι : k →+* ℂ)
    (S : Finset (Sol ι A)) :
    ∃ P : Projection k A, ∀ x ∈ S, ∃ y : Sol ι P.B, y.restrict A = x := by
  obtain ⟨T,hT⟩ := Projection.Pair.exists_through ι S
  refine ⟨T.P, fun x hx => ?_⟩
  obtain ⟨y,rfl⟩ := hT x hx
  exact ⟨y.restrict T.P.B, twice ..⟩
theorem CurveTopo.assemblyStep [CurveCoord] : CurveTopo where
  chart x := (CurveCoord.curve).charts x
  loc A _ _ _ _ ι := by
    have : CManifold (Sol ι A) := (isAnalyticCurve_iff.mp CurveCoord.curve).cManifold
    exact CManifold.lpc _
  finite {_ A} _ _ _ _ {ι _} _ f hf hfin := by
    have h : PureDim (Sol ι A) 1 := isAnalyticCurve_iff.mp CurveCoord.curve
    have := h.cManifold
    exact paths_removal (fun x => by rw [(h x).cdim_eq]; decide) f hf.isInducing hfin.countable
section Clopen
variable {ι : k →+* ℂ}
private lemma pair_cover (T : Projection.Pair k A) (x : Sol ι A) :
    x ∈ Set.range (Sol.restrict A (B := T.P.B)) ∨ x ∈ Set.range (Sol.restrict A (B := T.Q.B)) := by
  rw [Sol.range_restrict_away T.P.s, Sol.range_restrict_away T.Q.s]
  have h : IsCoprime (x T.P.s) (x T.Q.s) := T.coprime.map x.toRingHom
  by_cases e : x T.Q.s = 0
  · rw [e] at h
    exact .inl (isCoprime_zero_right.mp h)
  · exact .inr (isUnit_iff_ne_zero.mpr e)
lemma clopen_algebraic [Cover.Clopen] [IsAlgClosed k] [SmoothCurve k A]
    {S : Set (Sol ι A)} (h : IsClopen S) :
    ∃ e : A, IsIdempotentElem e ∧ ∀ x : Sol ι A, x e ≠ 0 ↔ x ∈ S := by
  classical
  let f (x : Sol ι A) : ℂ := if x ∈ S then 1 else 0
  have localE (P : Projection k A) : ∃ e : P.B, ∀ y : Sol ι P.B, y e = f (y.restrict A) := by
    obtain ⟨e,he,hf⟩ := Cover.Clopen.exists_idempotent P.B ι _ (h.preimage (Sol.continuous_restrict A))
    refine ⟨e, fun y => ?_⟩
    unfold f
    split
    · exact (hf y).mpr ‹_›
    · by_contra hn
      exact ‹y.restrict A ∉ S› ((hf y).mp ((mul_eq_left₀ hn).mp (he.map y)))
  obtain ⟨T,-⟩ := Projection.Pair.exists_through (A := A) ι ∅
  obtain ⟨p,hp⟩ := localE T.P
  obtain ⟨q,hq⟩ := localE T.Q
  have eq : algebraMap T.P.B T.R p = algebraMap T.Q.B T.R q := by
    refine ext_points ι fun y => ?_
    rw [← Sol.restrict_apply, ← Sol.restrict_apply, hp, hq, twice, twice]
  obtain ⟨e,hep,heq⟩ := T.glue_funcs eq
  have he (x : Sol ι A) : x e = f x := by
    rcases pair_cover T x with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · rw [Sol.restrict_apply, hep, hp]
    · rw [Sol.restrict_apply, heq, hq]
  refine ⟨e, ext_points ι fun x => ?_, fun x => ?_⟩ <;>
    by_cases hx : x ∈ S <;> simp [he, f, hx]
theorem CurveComponents.assemblyStep [Cover.Clopen] [CurveTopo] : CurveComponents where
  cut {_} _ _ _ {A} _ _ _ {ι} x := by
    have := CurveTopo.loc A ι
    exact clopen_algebraic (S := pathComponent x)
      (by rw [pathComponent_eq_connectedComponent]; exact isClopen_connectedComponent)
end Clopen
open PrimeSpectrum in
lemma connectedSpectrum_iff (R : Type*) [CommRing R] :
    ConnectedSpace (PrimeSpectrum R) ↔
      Nontrivial R ∧ ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  constructor
  · intro h
    refine ⟨nonempty_iff_nontrivial.mp h.toNonempty, fun e he => ?_⟩
    rcases preconnectedSpace_iff_clopen.mp h.toPreconnectedSpace (basicOpen e)
        (PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩) with h'|h'
    · refine .inl (basicOpen_injOn_isIdempotentElem he IsIdempotentElem.zero (SetLike.ext' ?_))
      simpa using h'
    · refine .inr (basicOpen_injOn_isIdempotentElem he IsIdempotentElem.one (SetLike.ext' ?_))
      simpa using h'
  · rintro ⟨hn,h⟩
    refine { toNonempty := nonempty_iff_nontrivial.mpr hn,
             toPreconnectedSpace := preconnectedSpace_iff_clopen.mpr (fun S hS => ?_) }
    obtain ⟨e,he,rfl⟩ := PrimeSpectrum.isClopen_iff.mp hS
    rcases h e he with rfl|rfl <;> simp
lemma connected_spectrum_iff_sol [Cover.Clopen] [IsAlgClosed k] [SmoothCurve k A]
    (ι : k →+* ℂ) :
    ConnectedSpace (PrimeSpectrum A) ↔ ConnectedSpace (Sol ι A) := by
  rw [connectedSpectrum_iff]
  constructor
  · rintro ⟨hn,h⟩
    obtain ⟨m,hm⟩ := Ideal.exists_maximal A
    obtain ⟨x,_⟩ := Sol.exists_over_maximal ι m
    refine { toNonempty := ⟨x⟩
             toPreconnectedSpace := preconnectedSpace_iff_clopen.mpr (fun S hS => ?_) }
    obtain ⟨e,he,he'⟩ := clopen_algebraic hS
    rcases h e he with rfl|rfl
    · left; ext y; simp [← he' y]
    · right; ext y; simp [← he' y]
  · intro hc
    obtain ⟨x⟩ := hc.toNonempty
    refine ⟨⟨0,1,fun h => by simpa using congrArg x h⟩, fun e he => ?_⟩
    have hi (y : Sol ι A) (hy : y e ≠ 0) : y e = 1 := (mul_eq_left₀ hy).mp (he.map y)
    have cl : IsClopen {y : Sol ι A | y e ≠ 0} := by
      refine ⟨?_, isOpen_ne_fun (Sol.continuous_apply e) continuous_const⟩
      have eq (y : Sol ι A) : y e ≠ 0 ↔ y e = 1 := ⟨hi y,fun h => h.symm ▸ one_ne_zero⟩
      simp_rw [eq]
      exact isClosed_eq (Sol.continuous_apply e) continuous_const
    rcases isClopen_iff.mp cl with h|h
    · refine .inl (ext_points ι fun y => ?_)
      rw [map_zero]
      simpa using Set.ext_iff.mp h y
    · refine .inr (ext_points ι fun y => ?_)
      rw [map_one]
      exact hi y ((Set.ext_iff.mp h y).mpr trivial)
open TensorProduct
lemma specialize_tensor_ne {B : Type} [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] (K : Type) [Field K] [Algebra k K] [IsAlgClosed K]
    {x y : B ⊗[k] A} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ f : B →ₐ[k] K, Algebra.TensorProduct.map f (AlgHom.id k A) x ≠ 0 ∧
      Algebra.TensorProduct.map f (AlgHom.id k A) y ≠ 0 := by
  let b := Module.Free.chooseBasis k A
  let β := (b.baseChange B).repr
  have detect {z} (hz : z ≠ 0) : ∃ i, β z i ≠ 0 := by
    by_contra! h
    exact hz (β.injective (by rw [map_zero]; exact Finsupp.ext h))
  obtain ⟨i, hi⟩ := detect hx
  obtain ⟨j, hj⟩ := detect hy
  have : ∃ p : Sol (algebraMap k K) B, p (β x i * β y j) ≠ 0 := by
    by_contra! h
    exact (mul_ne_zero hi hj) (Sol.eq_of_forall (algebraMap k K) (fun p => by rw [map_zero, h]))
  obtain ⟨p,hp⟩ := this
  let f := Sol.equivAlgHom p
  have eq (z : B ⊗[k] A) (l) :
      f (β z l) =
        (b.baseChange K).repr (Algebra.TensorProduct.map f (AlgHom.id k A) z) l := by
    induction z with
    | zero => simp
    | tmul => simp [β, Module.Basis.baseChange_repr_tmul]
    | add _ _ h g => simp [h,g]
  change f _ ≠ 0 at hp
  rw [map_mul, eq, eq] at hp
  exact ⟨f, fun h => hp (by simp [h]), fun h => hp (by simp [h])⟩
lemma geoConn_iff_of_isAlgClosed (K : Type) [Field K] [Algebra k K] [IsAlgClosed K] :
    GeoConn k A ↔ ConnectedSpace (PrimeSpectrum (K ⊗[k] A)) := by
  refine ⟨fun h => h K, ?_⟩
  rw [connectedSpectrum_iff]
  rintro ⟨hn,h⟩ L _ _
  rw [connectedSpectrum_iff]
  have : Nontrivial A := (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A).toRingHom.domain_nontrivial
  refine ⟨inferInstance, ?_⟩
  intro t ht
  obtain ⟨B,hB,z,hz⟩ := TensorProduct.Algebra.exists_of_fg t
  have := B.fg_iff_finiteType.mp hB
  let j := Algebra.TensorProduct.map B.val (AlgHom.id k A)
  have inj : Function.Injective j :=
    Module.Flat.rTensor_preserves_injective_linearMap B.val.toLinearMap Subtype.val_injective
  change j z = t at hz
  subst t
  have hz : IsIdempotentElem z := inj (by rw [map_mul]; exact ht)
  by_contra! bad
  have h0 : z ≠ 0 := fun e => bad.1 (by rw [e,map_zero])
  have h1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun e => bad.2 (by rw [e,map_one])
  obtain ⟨f,hf,hf'⟩ := specialize_tensor_ne K h0 h1
  rw [map_sub,map_one] at hf'
  exact (h _ (hz.map (Algebra.TensorProduct.map f (AlgHom.id k A)))).elim hf (sub_ne_zero.mp hf')
lemma GeoConn.iff_connectedSpace [IsAlgClosed k] :
    GeoConn k A ↔ ConnectedSpace (PrimeSpectrum A) :=
  (geoConn_iff_of_isAlgClosed k).trans (PrimeSpectrum.homeomorphOfRingEquiv
    (Algebra.TensorProduct.lid k A).toRingEquiv).connectedSpace_iff
theorem CurveConn.assemblyStep [Cover.Clopen] : CurveConn where
  iff_connected A _ _ _ _ σ := by
    let := σ.toAlgebra
    rw [geoConn_iff_of_isAlgClosed ℂ, connected_spectrum_iff_sol (RingHom.id ℂ)]
    exact Sol.tensorHomeomorph.connectedSpace_iff
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.GalExists ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open TensorProduct Set Filter Topology
namespace Sol
variable {R A B K K' : Type*}
  [CommRing R] [CommRing A] [CommRing B] [CommRing K] [CommRing K']
  [Algebra R A] [Algebra R B] {ι : R →+* K}
public def tensorLift (a : Sol ι A) (b : Sol ι B) : Sol ι (A ⊗[R] B) :=
  letI := ι.toAlgebra
  equivAlgHom.symm (Algebra.TensorProduct.lift
    (equivAlgHom a) (equivAlgHom b) (fun _ _ => .all _ _))
@[simp] theorem tensorLift_tmul (a : Sol ι A) (b : Sol ι B) (x : A) (y : B) :
    tensorLift a b (x ⊗ₜ[R] y) = a x * b y := by
  let := ι.toAlgebra
  exact Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => .all _ _) _ _
@[simp] theorem tensorLift_comp_left (a : Sol ι A) (b : Sol ι B) :
    (a.tensorLift b).comp Algebra.TensorProduct.includeLeft = a := by
  apply Sol.ext; intro x; simp
@[simp] theorem tensorLift_comp_right (a : Sol ι A) (b : Sol ι B) :
    (a.tensorLift b).comp Algebra.TensorProduct.includeRight = b := by
  apply Sol.ext; intro x; simp
theorem tensor_ext {a b : Sol ι (A ⊗[R] B)}
    (hl : a.comp Algebra.TensorProduct.includeLeft = b.comp Algebra.TensorProduct.includeLeft)
    (hr : a.comp Algebra.TensorProduct.includeRight = b.comp Algebra.TensorProduct.includeRight) :
    a = b :=
  letI := ι.toAlgebra
  equivAlgHom.injective <| Algebra.TensorProduct.ext
    (congrArg equivAlgHom hl) (congrArg equivAlgHom hr)
theorem tensorLift_map_apply (σ : K →+* K') {ι' : R →+* K'}
    {a : Sol ι A} {b : Sol ι B}
    {a' : Sol ι' A} {b' : Sol ι' B}
    (ha : ∀ z, σ (a z) = a' z) (hb : ∀ z, σ (b z) = b' z)
    (z : A ⊗[R] B) : σ (a.tensorLift b z) = a'.tensorLift b' z := by
  induction z with
  | zero => simp
  | tmul x y => simp [ha, hb]
  | add u v hu hv => simp only [map_add, hu, hv]
end Sol
namespace Curves
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ : Gal(ℂ/ℚ)}
  {x y : Sol ι A} {x' y' : Sol ι' A}
namespace FinEt
public instance [SmoothCurve k A] (B : FinEt k A) : SmoothCurve k B :=
  SmoothCurve.of_etale k A B
public abbrev tensor (B D : FinEt k A) : FinEt k A where
  carrier := B ⊗[A] D
  etale := Algebra.Etale.comp A B _
theorem tr_tensorLift (B D : FinEt k A) (p : ProPath x y) (u : B.Fiber x) (v : D.Fiber x) :
    (B.tensor D).tr p (u.tensorLift v) = (B.tr p u).tensorLift (D.tr p v) := by
  apply Sol.tensor_ext
  · rw [← tr_comp, Sol.tensorLift_comp_left, Sol.tensorLift_comp_left]
  · rw [← tr_comp, Sol.tensorLift_comp_right, Sol.tensorLift_comp_right]
theorem tr_tensorLift_eq_iff (B D : FinEt k A) (p : ProPath x y)
    (u : B.Fiber x) (v : D.Fiber x) (u' : B.Fiber y) (v' : D.Fiber y) :
    (B.tensor D).tr p (u.tensorLift v) = u'.tensorLift v' ↔
      B.tr p u = u' ∧ D.tr p v = v' := by
  rw [tr_tensorLift]
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun z => z.comp Algebra.TensorProduct.includeLeft) h,
      by simpa using congrArg (fun z => z.comp Algebra.TensorProduct.includeRight) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl
theorem exists_tr_iff (B : FinEt k A) (u : B.Fiber x) (v : B.Fiber y) :
    (∃ p, B.tr p u = v) ↔ Joined (B.point u) (B.point v) := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨q, _⟩ := (B.tr_eq_iff ..).mp h
    exact q.joined
  · intro h
    let q : ProPath (B.point u) (B.point v) := ⟨h, 1⟩
    exact ⟨(q.map (B.proj ι)).cast (B.proj_point u).symm (B.proj_point v).symm,
      (B.tr_eq_iff ..).mpr ⟨q, by
        erw [ProPath.cast_cast]
        rfl⟩⟩
end FinEt
theorem ProPath.exists_for_rel (hxy : Joined x y)
    (r : (B : FinEt k A) → B.Fiber x → B.Fiber y → Prop)
    (hj : ∀ B u v, r B u v → Joined (B.point u) (B.point v))
    (ht : ∀ B D u v w z, r B u v → r D w z → r (B.tensor D) (u.tensorLift w) (v.tensorLift z)) :
    ∃ p, ∀ B u v, r B u v → B.tr p u = v := by
  let I := (B : FinEt k A) × (u : B.Fiber x) × {v : B.Fiber y // r B u v}
  rcases isEmpty_or_nonempty I with h|h
  · exact ⟨⟨hxy, 1⟩, fun B u v h' => (h.false ⟨B, u, v, h'⟩).elim⟩
  let t (i : I) := {p | i.1.tr p i.2.1 = i.2.2.val}
  have hc i : IsClosed (t i) := ((i.1.lc _ _ _).isClopen_fiber _).isClosed
  have hn i : (t i).Nonempty := (i.1.exists_tr_iff ..).mpr (hj _ _ _ i.2.2.property)
  have hd : Directed (· ⊇ ·) t := by
    rintro ⟨B, u, v, hr⟩ ⟨D, w, z, hr'⟩
    refine ⟨⟨_, _, _, ht B D u v w z hr hr'⟩, fun p hp => ?_, fun p hp => ?_⟩
    · exact ((B.tr_tensorLift_eq_iff D p u w v z).mp hp).1
    · exact ((B.tr_tensorLift_eq_iff D p u w v z).mp hp).2
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t hd hn (fun i => (hc i).isCompact) hc
  exact ⟨p, fun B u v h => mem_iInter.mp hp ⟨B, u, v, h⟩⟩
theorem idempotent_eq_of_joined (h : Joined x y) (a : A) (ha : IsIdempotentElem a) :
    x a = y a := by
  let f (x : Sol ι A) : ({0, 1} : Set ℂ) :=
    ⟨x a, IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map x)⟩
  let p := h.somePath.map (f := f) ((Sol.continuous_apply _).subtype_mk _)
  exact congrArg Subtype.val ((isPreconnected_range p.continuous).subsingleton
    ⟨0, p.source⟩ ⟨1, p.target⟩)
variable [CurveComponents]
theorem joined_iff_idempotent [IsAlgClosed k] [SmoothCurve k A] :
    Joined x y ↔ ∀ a, IsIdempotentElem a → x a = y a := by
  have : CharZero k := ι.charZero
  refine ⟨fun h => idempotent_eq_of_joined h, fun h => ?_⟩
  obtain ⟨a, ha, h'⟩ := CurveComponents.cut x
  exact (h' y).mp ((h a ha) ▸ ((h' x).mpr (.refl x)))
theorem joined_iff_tensor_idempotent [SmoothCurve k A]
    {L : Type} [Field L] [IsAlgClosed L] [Algebra k L] (j : L →+* ℂ)
    {x y : Sol (j.comp (algebraMap k L)) A} :
    Joined x y ↔ ∀ a : L ⊗[k] A, IsIdempotentElem a → x.extendTensor a = y.extendTensor a := by
  let e : Sol j (L ⊗[k] A) ≃ₜ _ := Sol.tensorHomeomorph
  rw [← joined_iff_idempotent]
  change Joined x y ↔ Joined (e.symm x) (e.symm y)
  exact ⟨fun h => ⟨h.somePath.map e.symm.continuous⟩,
    fun h => by simpa using (show Joined _ _ from ⟨h.somePath.map e.continuous⟩)⟩
theorem joined_conj [SmoothCurve k A]
    (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (h : Joined x y) : Joined x' y' := by
  let := ι.toAlgebra
  have he : ι' = (σ : ℂ →+* ℂ).comp (algebraMap k ℂ) :=
    RingHom.ext (fun a => (hx.base a).symm)
  subst ι'
  have key (x : Sol ι A) (x' : Sol ((σ : ℂ →+* ℂ).comp (algebraMap k ℂ)) A)
      (hx : Sol.Conj σ x x') (a : ℂ ⊗[k] A) :
      σ (x.extendTensor (σ := RingHom.id ℂ) a) = x'.extendTensor a := by
    induction a with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul a b => simp [hx b]
  refine (joined_iff_tensor_idempotent _).mpr (fun a ha => ?_)
  rw [← key x x' hx, ← key y y' hy]
  exact congrArg σ ((joined_iff_tensor_idempotent (RingHom.id ℂ)).mp h a ha)
theorem ProPath.exists_galRel [SmoothCurve k A]
    (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (p : ProPath x y) : ∃ p' : ProPath x' y', GalRel σ p p' := by
  let r (B : FinEt k A) (u' : B.Fiber x') (v' : B.Fiber y') :=
    ∃ u : B.Fiber x, Sol.Conj σ u u' ∧ Sol.Conj σ (B.tr p u) v'
  obtain ⟨p', hp'⟩ := ProPath.exists_for_rel (joined_conj hx hy p.joined) r (by
      rintro B u' v' ⟨u, hu, hv⟩
      exact joined_conj (σ := σ) hu hv ((B.exists_tr_iff ..).mp ⟨p, rfl⟩))
    (by
      rintro B D u' v' w' z' ⟨u, hu, hv⟩ ⟨w, hw, hz⟩
      refine ⟨u.tensorLift w, Sol.tensorLift_map_apply (σ : ℂ →+* ℂ) hu hw, ?_⟩
      rw [FinEt.tr_tensorLift]
      exact Sol.tensorLift_map_apply (σ : ℂ →+* ℂ) hv hz)
  refine ⟨p', hx, hy, fun B u u' hu => ?_⟩
  rw [hp' B u' _ ⟨u, hu, Sol.Conj.conj σ hy _⟩]
  exact .conj σ hy _
omit [CurveComponents] in
public abbrev FinEt.trivial (k A : Type) [Field k] [CommRing A] [Algebra k A] : FinEt k A where
  carrier := A
set_option maxHeartbeats 800000 in
theorem ProPath.exists_tr_of_natural [IsAlgClosed k] [SmoothCurve k A]
    (f : (B : FinEt k A) → B.Fiber x → B.Fiber y)
    (hn : ∀ (B D : FinEt k A) (g : D.carrier →ₐ[A] B.carrier) (u : B.Fiber x),
      f D (u.comp g) = (f B u).comp g) :
    ∃ p : ProPath x y, ∀ (B : FinEt k A) u, B.tr p u = f B u := by
  have : CharZero k := ι.charZero
  have hj (B : FinEt k A) (u : B.Fiber x) : Joined (B.point u) (B.point (f B u)) := by
    obtain ⟨r, hr, h⟩ := CurveComponents.cut (B.point u)
    have hu : IsUnit (u.toRingHom r) := isUnit_iff_ne_zero.mpr ((h _).mpr (.refl _))
    let D : FinEt k A :=
      { carrier := Localization.Away r
        etale := Algebra.Etale.comp A B _
        finite := .of_surjective (IsScalarTower.toAlgHom A B _).toLinearMap
          (IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem r hr) }
    let i : B →ₐ[A] D := IsScalarTower.toAlgHom ..
    let v : D.Fiber x := ⟨IsLocalization.Away.lift r hu,
      fun a => by rw [← i.commutes]; exact (IsLocalization.Away.lift_eq ..).trans (u.commutes a)⟩
    apply (h _).mp
    rw [show u = v.comp i from Sol.ext fun a => (IsLocalization.Away.lift_eq r hu a).symm, hn]
    exact ((IsLocalization.Away.algebraMap_isUnit r).map (f D v)).ne_zero
  have hxy : Joined x y := by
    let B := FinEt.trivial k A
    let u : B.Fiber x := ⟨x.toRingHom, fun _ => rfl⟩
    exact ⟨((hj B u).somePath.map (B.proj ι).continuous).cast
      (B.proj_point u).symm (B.proj_point _).symm⟩
  obtain ⟨p, hp⟩ := exists_for_rel hxy (fun B u v => f B u = v)
    (by rintro B u _ rfl; exact hj B u)
    (by
      rintro B D u _ v _ rfl rfl
      apply Sol.tensor_ext
      · rw [← hn _ B, Sol.tensorLift_comp_left, Sol.tensorLift_comp_left]
      · rw [← hn _ D, Sol.tensorLift_comp_right, Sol.tensorLift_comp_right])
  exact ⟨p, fun B u => hp B u _ rfl⟩
section
variable {L M D : Type} [Field L] [CommRing M] [Nontrivial M] [CommRing D]
theorem joined_of_specialization [SmoothCurve k A] [IsAlgClosed L]
    (j : k →+* L) (d : L →+* D)
    (l : L →+* ℂ) (ρ : L →+* M) (s t : D →+* M)
    (hs : ∀ z, s (d z) = ρ z) (ht : ∀ z, t (d z) = ρ z)
    (hι : ∀ z, l (j z) = ι z)
    (hid : ∀ a, IsIdempotentElem a → s a = t a)
    (φ : A →+* D) (hφ : ∀ z, φ (algebraMap k A z) = d (j z))
    (hx : ∀ a, ∃ z, x a = l z ∧ s (φ a) = ρ z)
    (hy : ∀ a, ∃ z, y a = l z ∧ t (φ a) = ρ z) :
    Joined x y := by
  let := j.toAlgebra
  obtain rfl : ι = l.comp (algebraMap k L) := RingHom.ext fun z => (hι z).symm
  let ψ : Sol (d.comp (algebraMap k L)) A := ⟨φ, hφ⟩
  have key (x : Sol (l.comp (algebraMap k L)) A) (s : D →+* M)
      (hs : ∀ z, s (d z) = ρ z)
      (hx : ∀ a, ∃ z, x a = l z ∧ s (ψ a) = ρ z)
      (b : L ⊗[k] A) :
      ∃ z, x.extendTensor b = l z ∧ s (ψ.extendTensor b) = ρ z := by
    induction b with
    | zero => exact ⟨0, by simp, by simp⟩
    | add a b ha hb =>
      obtain ⟨u, hu, hu'⟩ := ha
      obtain ⟨v, hv, hv'⟩ := hb
      exact ⟨u+v, by simp [hu, hv, hu', hv']⟩
    | tmul z a =>
      obtain ⟨u, hu, hu'⟩ := hx a
      exact ⟨z*u, by simp [hu, hu', hs]⟩
  refine (joined_iff_tensor_idempotent l).mpr fun b hb => ?_
  obtain ⟨u, hu, hu'⟩ := key x s hs hx b
  obtain ⟨v, hv, hv'⟩ := key y t ht hy b
  rw [hu, hv, ρ.injective (hu'.symm.trans ((hid _ (hb.map _)).trans hv'))]
omit [CurveComponents] [Nontrivial M] in
private theorem tensor_match {B E : FinEt k A} {φ : A →+* D}
    {l : L →+* ℂ} {ρ : L →+* M} {s : D →+* M}
    (u : B.Fiber x) (v : E.Fiber x) (f : Sol φ B) (g : Sol φ E)
    (hf : ∀ b, ∃ z, u b = l z ∧ s (f b) = ρ z)
    (hg : ∀ b, ∃ z, v b = l z ∧ s (g b) = ρ z)
    (a : B ⊗[A] E) :
    ∃ z, u.tensorLift v a = l z ∧ s (f.tensorLift g a) = ρ z := by
  induction a with
  | zero => exact ⟨0, by simp, by simp⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨z, h, h'⟩ := h₁
    obtain ⟨w, e, e'⟩ := h₂
    exact ⟨z+w, by simp [h, e, h', e']⟩
  | tmul b c =>
    obtain ⟨z, h, h'⟩ := hf b
    obtain ⟨w, e, e'⟩ := hg c
    exact ⟨z*w, by simp [h, e, h', e']⟩
theorem ProPath.exists_of_specialization [SmoothCurve k A] [IsAlgClosed L]
    (j : k →+* L) (d : L →+* D)
    (l : L →+* ℂ) (ρ : L →+* M) (s t : D →+* M)
    (hs : ∀ z, s (d z) = ρ z) (ht : ∀ z, t (d z) = ρ z)
    (hι : ∀ z, l (j z) = ι z)
    (hid : ∀ a, IsIdempotentElem a → s a = t a)
    (φ : A →+* D) (hφ : ∀ z, φ (algebraMap k A z) = d (j z))
    (hx : ∀ a, ∃ z, x a = l z ∧ s (φ a) = ρ z)
    (hy : ∀ a, ∃ z, y a = l z ∧ t (φ a) = ρ z) :
    ∃ p : ProPath x y, ∀ (B : FinEt k A) (w : Sol φ B) (u : B.Fiber x) (v : B.Fiber y),
      (∀ b, ∃ z, u b = l z ∧ s (w b) = ρ z) →
      (∀ b, ∃ z, v b = l z ∧ t (w b) = ρ z) →
      B.tr p u = v := by
  have hxy := joined_of_specialization j d l ρ s t hs ht hι hid φ hφ hx hy
  obtain ⟨p, hp⟩ := exists_for_rel hxy
    (fun B u v => ∃ w : Sol φ B, (∀ b, ∃ z, u b = l z ∧ s (w b) = ρ z) ∧
      (∀ b, ∃ z, v b = l z ∧ t (w b) = ρ z))
    (by
      rintro B u v ⟨w, hu, hv⟩
      exact joined_of_specialization j d l ρ s t hs ht hι hid w.toRingHom
        (fun z => by rw [IsScalarTower.algebraMap_apply k A B]; exact (w.commutes _).trans (hφ _))
        hu hv)
    (by
      rintro B E u v u' v' ⟨f, hu, hv⟩ ⟨g, hu', hv'⟩
      exact ⟨f.tensorLift g, tensor_match u u' f g hu hu', tensor_match v v' f g hv hv'⟩)
  exact ⟨p, fun B w u v hu hv => hp B u v ⟨w, hu, hv⟩⟩
end
end Curves
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Topos.OverSite ===
section
section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory CategoryTheory.Limits
universe u
variable {C : Type u} [Category.{0} C]
variable {ι : Type u} {Z : ι → C} {X : C} {P : MorphismProperty C}
public structure OverPoint (Z : ι → C) (X : C) where
  idx : ι
  hom : Z idx ⟶ X
public structure OverChart (P : MorphismProperty C) (X : C) where
  left : C
  hom : left ⟶ X
  prop : P hom
namespace OverChart
public structure Hom (U V : OverChart P X) where
  left : U.left ⟶ V.left
  w : left ≫ V.hom = U.hom
theorem _root_.OAI.NumberTheory.Transcendence.OverChart.Hom.ext.{_w0} : ∀ {C : Type _w0} {inst : CategoryTheory.Category.{0, _w0} C} {X : C} {P : CategoryTheory.MorphismProperty.{0, _w0} C} {U V : OAI.NumberTheory.Transcendence.OverChart.{_w0} P X} {x y : OAI.NumberTheory.Transcendence.OverChart.Hom.{_w0} U V}, Eq.{1} (OAI.NumberTheory.Transcendence.OverChart.Hom.left.{_w0} x) (OAI.NumberTheory.Transcendence.OverChart.Hom.left.{_w0} y) → Eq.{1} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.OverChart.Hom.ext_iff.{_w0} : ∀ {C : Type _w0} {inst : CategoryTheory.Category.{0, _w0} C} {X : C} {P : CategoryTheory.MorphismProperty.{0, _w0} C} {U V : OAI.NumberTheory.Transcendence.OverChart.{_w0} P X} {x y : OAI.NumberTheory.Transcendence.OverChart.Hom.{_w0} U V}, Eq.{1} x y ↔ Eq.{1} (OAI.NumberTheory.Transcendence.OverChart.Hom.left.{_w0} x) (OAI.NumberTheory.Transcendence.OverChart.Hom.left.{_w0} y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.OverChart.Hom.ext; exact _h⟩
public instance : Category (OverChart P X) where
  Hom := Hom
  id U := ⟨𝟙 _, Category.id_comp _⟩
  comp f g := ⟨f.left ≫ g.left, by rw [Category.assoc, g.w, f.w]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc ..)
@[simp] theorem id_left (U : OverChart P X) : Hom.left (𝟙 U) = 𝟙 _ := rfl
@[simp] theorem comp_left {U V W : OverChart P X} (f : U ⟶ V) (g : V ⟶ W) :
    (f ≫ g).left = f.left ≫ g.left := rfl
theorem ext {U V : OverChart P X} (f g : U ⟶ V) (h : f.left = g.left) : f = g :=
  Hom.ext h
@[simp] theorem _mtSimp_100.{_w0} : ∀ {C : Type _w0} [inst : CategoryTheory.Category.{0, _w0} C] {X : C} {P : CategoryTheory.MorphismProperty.{0, _w0} C} {U V : OAI.NumberTheory.Transcendence.OverChart.{_w0} P X} (self : OAI.NumberTheory.Transcendence.OverChart.Hom.{_w0} U V), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, _w0} (OAI.NumberTheory.Transcendence.OverChart.Hom.left.{_w0} self) (OAI.NumberTheory.Transcendence.OverChart.hom.{_w0} V)) (OAI.NumberTheory.Transcendence.OverChart.hom.{_w0} U) := @_root_.OAI.NumberTheory.Transcendence.OverChart.Hom.w.{_w0}
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverChart.Hom.w_assoc.{_w0} : ∀ {C : Type _w0} [inst : CategoryTheory.Category.{0, _w0} C] {X : C} {P : CategoryTheory.MorphismProperty.{0, _w0} C} {U V : OAI.NumberTheory.Transcendence.OverChart.{_w0} P X} (self : OAI.NumberTheory.Transcendence.OverChart.Hom.{_w0} U V) {Z : C} (h : Quiver.Hom.{0, _w0} X Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, _w0} (OAI.NumberTheory.Transcendence.OverChart.Hom.left.{_w0} self) (CategoryTheory.CategoryStruct.comp.{0, _w0} (OAI.NumberTheory.Transcendence.OverChart.hom.{_w0} V) h)) (CategoryTheory.CategoryStruct.comp.{0, _w0} (OAI.NumberTheory.Transcendence.OverChart.hom.{_w0} U) h) := by intros; simp only [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverChart.Hom.w, CategoryTheory.Category.id_comp]
end OverChart
namespace OverPoint
public abbrev push {Y : C} (p : OverPoint Z X) (f : X ⟶ Y) : OverPoint Z Y :=
  ⟨p.idx, p.hom ≫ f⟩
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.push_hom.{_w0} : ∀ {C : Type _w0} [inst : CategoryTheory.Category.{0, _w0} C] {ι : Type _w0} {Z : ι → C} {X Y : C} (p : OAI.NumberTheory.Transcendence.OverPoint.{_w0} Z X) (f : Quiver.Hom.{0, _w0} X Y), Eq.{1} (OAI.NumberTheory.Transcendence.OverPoint.hom.{_w0} (OAI.NumberTheory.Transcendence.OverPoint.push.{_w0} p f)) (CategoryTheory.CategoryStruct.comp.{0, _w0} (OAI.NumberTheory.Transcendence.OverPoint.hom.{_w0} p) f) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.push_idx.{_w0} : ∀ {C : Type _w0} [inst : CategoryTheory.Category.{0, _w0} C] {ι : Type _w0} {Z : ι → C} {X Y : C} (p : OAI.NumberTheory.Transcendence.OverPoint.{_w0} Z X) (f : Quiver.Hom.{0, _w0} X Y), Eq.{_w0 + 1} (OAI.NumberTheory.Transcendence.OverPoint.idx.{_w0} (OAI.NumberTheory.Transcendence.OverPoint.push.{_w0} p f)) (OAI.NumberTheory.Transcendence.OverPoint.idx.{_w0} p) := by intros; rfl
@[simp] theorem push_id (p : OverPoint Z X) : p.push (𝟙 _) = p := by
  simp [push]
@[simp] theorem push_comp (p : OverPoint Z X) {Y W : C} (f : X ⟶ Y) (g : Y ⟶ W) :
    p.push (f ≫ g) = (p.push f).push g := by
  simp [push]
public structure Lift {Y : C} (p : OverPoint Z X) (f : Y ⟶ X) where
  hom : Z p.idx ⟶ Y
  fac : hom ≫ f = p.hom
theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.ext.{_w0} : ∀ {C : Type _w0} {inst : CategoryTheory.Category.{0, _w0} C} {ι : Type _w0} {Z : ι → C} {X Y : C} {p : OAI.NumberTheory.Transcendence.OverPoint.{_w0} Z X} {f : Quiver.Hom.{0, _w0} Y X} {x y : OAI.NumberTheory.Transcendence.OverPoint.Lift.{_w0} p f}, Eq.{1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{_w0} x) (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{_w0} y) → Eq.{1} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.ext_iff.{_w0} : ∀ {C : Type _w0} {inst : CategoryTheory.Category.{0, _w0} C} {ι : Type _w0} {Z : ι → C} {X Y : C} {p : OAI.NumberTheory.Transcendence.OverPoint.{_w0} Z X} {f : Quiver.Hom.{0, _w0} Y X} {x y : OAI.NumberTheory.Transcendence.OverPoint.Lift.{_w0} p f}, Eq.{1} x y ↔ Eq.{1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{_w0} x) (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{_w0} y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.ext; exact _h⟩
@[simp] theorem _mtSimp_101.{_w0} : ∀ {C : Type _w0} [inst : CategoryTheory.Category.{0, _w0} C] {ι : Type _w0} {Z : ι → C} {X Y : C} {p : OAI.NumberTheory.Transcendence.OverPoint.{_w0} Z X} {f : Quiver.Hom.{0, _w0} Y X} (self : OAI.NumberTheory.Transcendence.OverPoint.Lift.{_w0} p f), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, _w0} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{_w0} self) f) (OAI.NumberTheory.Transcendence.OverPoint.hom.{_w0} p) := @_root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.fac.{_w0}
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.fac_assoc.{_w0} : ∀ {C : Type _w0} [inst : CategoryTheory.Category.{0, _w0} C] {ι : Type _w0} {Z : ι → C} {X Y : C} {p : OAI.NumberTheory.Transcendence.OverPoint.{_w0} Z X} {f : Quiver.Hom.{0, _w0} Y X} (self : OAI.NumberTheory.Transcendence.OverPoint.Lift.{_w0} p f) {Z_1 : C} (h : Quiver.Hom.{0, _w0} X Z_1), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, _w0} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{_w0} self) (CategoryTheory.CategoryStruct.comp.{0, _w0} f h)) (CategoryTheory.CategoryStruct.comp.{0, _w0} (OAI.NumberTheory.Transcendence.OverPoint.hom.{_w0} p) h) := by intros; simp only [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.fac, CategoryTheory.Category.id_comp]
public def Lift.res {p : OverPoint Z X} {U V : OverChart P X} (x : p.Lift U.hom) (f : U ⟶ V) :
    p.Lift V.hom :=
  ⟨x.hom ≫ f.left, by simp⟩
end OverPoint
variable [HasPullbacks C] [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    [P.HasOfPostcompProperty P]
theorem OverPoint.refineEqual {U V : OverChart P X} (f g : U ⟶ V) {p : OverPoint Z X}
    (x : p.Lift U.hom) (h : x.res f = x.res g) :
    ∃ (W : OverChart P X) (z : p.Lift W.hom) (i : W ⟶ U),
      z.res i = x ∧ i ≫ f = i ≫ g := by
  let d : _ ⟶ pullback V.hom V.hom := pullback.lift (𝟙 _) (𝟙 _) rfl
  have hd : P d := by
    apply P.of_postcomp (W' := P) d (pullback.fst _ _)
      (MorphismProperty.pullback_fst _ _ V.prop)
    simpa [d, pullback.lift_fst] using P.id_mem V.left
  let a := pullback.lift f.left g.left (f.w.trans g.w.symm)
  let W : OverChart P X :=
    ⟨_, pullback.fst a d ≫ U.hom,
      P.comp_mem _ _ (MorphismProperty.pullback_fst _ _ hd) U.prop⟩
  let i : W ⟶ U := ⟨pullback.fst a d, rfl⟩
  have hx : x.hom ≫ a = (x.hom ≫ f.left) ≫ d := by
    apply pullback.hom_ext
    · simp [a,d, pullback.lift_fst]
    · simp [a,d, pullback.lift_snd]
      exact congrArg OverPoint.Lift.hom h.symm
  refine ⟨W, ⟨pullback.lift _ _ hx,
    by simp [W, pullback.lift_fst_assoc]⟩, i, OverPoint.Lift.ext (pullback.lift_fst ..), OverChart.ext _ _ ?_⟩
  change pullback.fst a d ≫ f.left = _ ≫ g.left
  trans pullback.snd a d
  · simpa [a,d,pullback.lift_fst] using
      (pullback.condition_assoc (f := a) (g := d) (pullback.fst _ _))
  · symm
    simpa [a,d,pullback.lift_snd] using
      (pullback.condition_assoc (f := a) (g := d) (pullback.snd _ _))
public abbrev OverSite (P : MorphismProperty C) [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    [P.HasOfPostcompProperty P] (Z : ι → C) (X : C) : Site where
  Obj := OverChart P X
  pt := OverPoint Z X
  ptOver U p := p.Lift U.hom
  map f _ x := x.res f
  map_id _ _ := OverPoint.Lift.ext (Category.comp_id _)
  map_comp f g _ _ := OverPoint.Lift.ext (Category.assoc _ f.left g.left).symm
  inhabited p := ⟨⟨X, 𝟙 _, P.id_mem _⟩, ⟨⟨p.hom, Category.comp_id _⟩⟩⟩
  refine_pair {p U V} x y := by
    let W : OverChart P X :=
      ⟨_, pullback.fst U.hom V.hom ≫ U.hom,
        P.comp_mem _ _ (MorphismProperty.pullback_fst _ _ V.prop) U.prop⟩
    exact ⟨W, ⟨pullback.lift x.hom y.hom (x.fac.trans y.fac.symm), by simp [W, pullback.lift_fst_assoc]⟩,
      ⟨pullback.fst .., rfl⟩, ⟨pullback.snd .., pullback.condition.symm⟩,
      OverPoint.Lift.ext (pullback.lift_fst ..), OverPoint.Lift.ext (pullback.lift_snd ..)⟩
  refine_eq f g _ x h := OverPoint.refineEqual f g x h
end OAI.NumberTheory.Transcendence
theorem _root_.OAI.NumberTheory.Transcendence.OverChart.ext_iff.{_w0} : ∀ {C : Type _w0} [inst : CategoryTheory.Category.{0, _w0} C] {X : C} {P : CategoryTheory.MorphismProperty.{0, _w0} C} {U V : OAI.NumberTheory.Transcendence.OverChart.{_w0} P X} {f g : Quiver.Hom.{0, _w0} U V}, Eq.{1} f g ↔ Eq.{1} (OAI.NumberTheory.Transcendence.OverChart.Hom.left.{_w0} f) (OAI.NumberTheory.Transcendence.OverChart.Hom.left.{_w0} g) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.OverChart.ext; exact _h⟩
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Topos.OverPoint ===
section
section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Transcendence.OverPoint
universe u
variable {C : Type u} [Category.{0} C]
variable {ι : Type u} {A : ι → C} {X Y Z : C}
variable (x : OverPoint A X)
theorem push_eq_iff (f g : X ⟶ Y) :
    x.push f = x.push g ↔ x.hom ≫ f = x.hom ≫ g := by
  simp [push]
public abbrev taut (f : X ⟶ Y) : (x.push f).Lift f := ⟨x.hom, rfl⟩
namespace Lift
variable {x} {f : Y ⟶ X} (t : x.Lift f)
public abbrev up : OverPoint A Y := ⟨x.idx, t.hom⟩
@[simp] lemma push_up : t.up.push f = x := congrArg (OverPoint.mk x.idx) t.fac
@[simp] lemma hom_taut (y : OverPoint A Y) : (y.taut f).hom = y.hom := rfl
@[simp] lemma up_taut (y : OverPoint A Y) : (y.taut f).up = y := rfl
public def induction {motive : (x : OverPoint A X) → (t : x.Lift f) → Sort*}
    (taut : ∀ y : OverPoint A Y, motive _ (y.taut f))
    (x : OverPoint A X) (t : x.Lift f) : motive x t := by
  cases x with | mk Ω hom =>
  cases t with | mk g fac =>
  change A Ω ⟶ Y at g
  change g ≫ f = hom at fac
  subst hom
  exact taut ⟨Ω, g⟩
public def sigmaEquiv (f : Y ⟶ X) : (Σ x : OverPoint A X, Lift x f) ≃ OverPoint A Y where
  toFun p := p.2.up
  invFun y := ⟨_, y.taut f⟩
  left_inv := by
    rintro ⟨x, t⟩
    induction x, t using Lift.induction with | taut y => rfl
  right_inv _ := rfl
lemma up_injective : Function.Injective (up (x := x) (f := f)) := by
  intro t s h
  exact Sigma.mk.inj_iff.mp ((sigmaEquiv f).injective (a₁ := ⟨_, t⟩) (a₂ := ⟨_, s⟩) h)
    |>.2 |> eq_of_heq
public instance [Mono f] : Subsingleton (x.Lift f) :=
  ⟨fun t s => Lift.ext ((cancel_mono f).mp (t.fac.trans s.fac.symm))⟩
public def post (g : Y ⟶ Z) {i : Z ⟶ X} (w : g ≫ i = f) : x.Lift i where
  hom := t.hom ≫ g
  fac := by rw [Category.assoc, w, t.fac]
@[simp] lemma hom_post (g : Y ⟶ Z) {i : Z ⟶ X} (w : g ≫ i = f) :
    (t.post g w).hom = t.hom ≫ g := rfl
@[simp] lemma up_post (g : Y ⟶ Z) {i : Z ⟶ X} (w : g ≫ i = f) :
    (t.post g w).up = t.up.push g := rfl
variable {W : C} {i : Y ⟶ Z} {g : X ⟶ W} {p : Z ⟶ W}
public def map (w : CommSq i f p g) : (x.push g).Lift p where
  hom := t.hom ≫ i
  fac := by rw [Category.assoc, w.w, t.fac_assoc, push_hom]
@[simp] lemma hom_map (w : CommSq i f p g) : (t.map w).hom = t.hom ≫ i := rfl
@[simp] lemma up_map (w : CommSq i f p g) : (t.map w).up = t.up.push i := rfl
lemma map_bijective (h : IsPullback i f p g) :
    Function.Bijective (fun t : x.Lift f => t.map h.toCommSq) := by
  constructor
  · intro t s e
    exact Lift.ext (h.hom_ext (congrArg Lift.hom e) (by simp))
  · intro s
    obtain ⟨l, h₁, h₂⟩ := h.exists_lift s.hom x.hom s.fac
    exact ⟨⟨l, h₂⟩, Lift.ext h₁⟩
public def equiv (x : OverPoint A X) (h : IsPullback i f p g) : x.Lift f ≃ (x.push g).Lift p :=
  Equiv.ofBijective _ (map_bijective h)
@[simp] lemma equiv_apply (h : IsPullback i f p g) :
    equiv _ h t = t.map h.toCommSq := rfl
end Lift
end OAI.NumberTheory.Transcendence.OverPoint
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Et.Site ===
section
section
noncomputable section
open CategoryTheory Limits
open AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence
public structure EtField where
  carrier : Type
  [field : Field carrier]
  [closed : IsAlgClosed carrier]
public instance _mtInst_65 : (self : OAI.NumberTheory.Transcendence.EtField) → Field.{0} self.carrier := @_root_.OAI.NumberTheory.Transcendence.EtField.field
public instance _mtInst_66 : ∀ (self : OAI.NumberTheory.Transcendence.EtField), IsAlgClosed.{0} self.carrier := @_root_.OAI.NumberTheory.Transcendence.EtField.closed
public abbrev EtField.sp (k : EtField) := Sp k.carrier
public abbrev EtSite (X : Scheme.{0}) := OverSite (@Etale) EtField.sp X
end OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence
namespace AlgebraicGeometry.Scheme
public abbrev GeomPt (X : Scheme.{0}) := OverPoint EtField.sp X
public abbrev GeomPt.of {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsAlgClosed Ω] (f : Sp Ω ⟶ X) :
    X.GeomPt := ⟨⟨Ω⟩, f⟩
public abbrev EtChart (X : Scheme.{0}) := OverChart (@Etale) X
public instance (X : Scheme.{0}) : Category.{0} X.EtChart :=
  OverChart.instCategory
public abbrev EtChart.of {X Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] : X.EtChart :=
  ⟨_, f, inferInstance⟩
end AlgebraicGeometry.Scheme
namespace OAI.NumberTheory.Transcendence
variable {X Y Z : Scheme.{0}}
public instance (U : X.EtChart) : Etale U.hom := U.prop
public instance {U V : X.EtChart} (f : OverChart.Hom U V) : Etale f.left := by
  have : Etale (f.left ≫ V.hom) := f.w.symm ▸ (inferInstance : Etale U.hom)
  exact Etale.of_comp f.left V.hom
namespace OverPoint
variable (x : X.GeomPt)
public abbrev Ω := x.idx.carrier
public abbrev pt : X.pt x.Ω := ⟨x.hom⟩
public def center : X := x.hom default
@[simp] lemma center_push (f : X ⟶ Y) : (x.push f).center = f x.center := rfl
@[simp] lemma hom_apply (t : Sp x.Ω) : x.hom t = x.center :=
  congrArg _ (Subsingleton.elim t default)
public def ofPoint (x : X) : X.GeomPt :=
  ⟨⟨AlgebraicClosure (X.residueField x)⟩,
    Sp.map (algebraMap (X.residueField x) _) ≫ X.fromSpecResidueField x⟩
@[simp] lemma center_ofPoint (x : X) : (ofPoint x).center = x := by
  exact X.fromSpecResidueField_apply x
    ((Sp.map (algebraMap (X.residueField x) (AlgebraicClosure (X.residueField x)))) default)
lemma center_surjective : Function.Surjective (center (X := X)) :=
  fun x => ⟨_, center_ofPoint x⟩
@[simp] lemma Lift.apply_center_up {x : X.GeomPt} {f : Y ⟶ X} (t : x.Lift f) :
    f t.up.center = x.center := congrArg center t.push_up
section
variable (f : Y ⟶ X) [Etale f]
lemma exists_lift_of_center (y : Y) (h : f y = x.center) :
    ∃ t : x.Lift f, t.up.center = y := by
  obtain ⟨l, h₁, h₂⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f x.hom _ h
  exact ⟨⟨l, h₁⟩, h₂⟩
lemma nonempty_lift_iff : Nonempty (x.Lift f) ↔ x.center ∈ Set.range f := by
  constructor
  · rintro ⟨t⟩
    exact ⟨_, t.apply_center_up⟩
  · rintro ⟨y, hy⟩
    obtain ⟨t, _⟩ := x.exists_lift_of_center f y hy
    exact ⟨t⟩
end
theorem isPullback_equalizer_diagonal {C : Type*} [Category* C] {X Y Z : C}
    {f g : X ⟶ Y} {p : Y ⟶ Z} [HasEqualizer f g] [HasPullback p p]
    (h : f ≫ p = g ≫ p) :
    IsPullback (equalizer.ι f g) (equalizer.ι f g ≫ f)
      (pullback.lift f g h) (pullback.diagonal p) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · apply pullback.hom_ext
    · simp [Category.assoc, pullback.lift_fst, pullback.diagonal_fst, equalizer.condition f g]
    · simp [Category.assoc, pullback.lift_snd, pullback.diagonal_snd, equalizer.condition f g]
  · exact fun _ _ _ e _ => (cancel_mono (equalizer.ι f g)).mp e
  · intro T a b w
    have e : a ≫ f = b := by have h1 := congrArg (· ≫ pullback.fst p p) w; simpa [Category.assoc, pullback.lift_fst, pullback.diagonal_fst] using h1
    have e' : a ≫ g = b := by have h2 := congrArg (· ≫ pullback.snd p p) w; simpa [Category.assoc, pullback.lift_snd, pullback.diagonal_snd] using h2
    exact ⟨equalizer.lift a (e.trans e'.symm), by simp, by simp [e]⟩
lemma isOpenImmersion_equalizer {f g : X ⟶ Y} (p : Y ⟶ Z)
    [IsOpenImmersion (pullback.diagonal p)] (h : f ≫ p = g ≫ p) :
    IsOpenImmersion (equalizer.ι f g) :=
  MorphismProperty.of_isPullback (isPullback_equalizer_diagonal h).flip inferInstance
lemma nonempty_lift_equalizer (x : X.GeomPt) (f g : X ⟶ Y) :
    Nonempty (x.Lift (equalizer.ι f g)) ↔ x.push f = x.push g := by
  rw [push_eq_iff]
  constructor
  · rintro ⟨t⟩
    rw [← t.fac, Category.assoc, Category.assoc, equalizer.condition]
  · exact fun h => ⟨⟨equalizer.lift _ h, equalizer.lift_ι _ h⟩⟩
lemma hom_ext {f g : X ⟶ Y} (p : Y ⟶ Z) [IsOpenImmersion (pullback.diagonal p)]
    (w : f ≫ p = g ≫ p) (h : ∀ x : X.GeomPt, x.push f = x.push g) : f = g := by
  have := isOpenImmersion_equalizer p w
  have he : IsIso (equalizer.ι f g) := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨this, ⟨fun y => ?_⟩⟩
    obtain ⟨x, rfl⟩ := center_surjective y
    exact (x.nonempty_lift_iff _).mp ((x.nonempty_lift_equalizer ..).mpr (h x))
  exact (cancel_epi _).mp (equalizer.condition f g)
end OverPoint
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Topos.OverMap ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory CategoryTheory.Limits
universe u
variable {C : Type u} [Category.{0} C]
variable {P : MorphismProperty C}
variable {ι : Type u} {Z : ι → C} {X Y : C}
namespace OverChart
section
variable (P X)
public abbrev toOver : OverChart P X ⥤ P.Over ⊤ X where
  obj U := MorphismProperty.Over.mk _ U.hom U.prop
  map f := MorphismProperty.Over.homMk f.left f.w
  map_id _ := rfl
  map_comp _ _ := rfl
public abbrev ofOver : P.Over ⊤ X ⥤ OverChart P X where
  obj U := ⟨U.left, U.hom, U.prop⟩
  map f := ⟨f.left, MorphismProperty.Over.w f⟩
  map_id _ := rfl
  map_comp _ _ := rfl
theorem to_of : toOver P X ⋙ ofOver P X = 𝟭 _ := rfl
theorem of_to : ofOver P X ⋙ toOver P X = 𝟭 _ := rfl
public def equivalence : OverChart P X ≌ P.Over ⊤ X where
  functor := toOver P X
  inverse := ofOver P X
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp U := Category.comp_id (𝟙 ((toOver P X).obj U))
end
public abbrev unit (P : MorphismProperty C) [P.ContainsIdentities] (X : C) : OverChart P X :=
  ⟨X, 𝟙 X, P.id_mem _⟩
public abbrev toUnit [P.ContainsIdentities] (U : OverChart P X) : U ⟶ unit P X :=
  ⟨U.hom, Category.comp_id _⟩
public abbrev join [P.IsStableUnderComposition] (U : OverChart P X) (V : OverChart P U.left) :
    OverChart P X :=
  ⟨V.left, V.hom ≫ U.hom, P.comp_mem _ _ V.prop U.prop⟩
public abbrev joinHom [P.IsStableUnderComposition] (U : OverChart P X) (V : OverChart P U.left) :
    U.join V ⟶ U :=
  ⟨V.hom, rfl⟩
theorem Hom.prop [P.HasOfPostcompProperty P] {U V : OverChart P X} (f : U ⟶ V) :
    P f.left :=
  P.of_postcomp f.left V.hom V.prop (f.w.symm ▸ U.prop)
section
variable [HasPullbacks C] [P.IsStableUnderBaseChange]
public abbrev pull (U : OverChart P Y) (f : X ⟶ Y) : OverChart P X :=
  ⟨_, pullback.snd U.hom f, MorphismProperty.pullback_snd _ _ U.prop⟩
public abbrev fst (U : OverChart P Y) (f : X ⟶ Y) : (U.pull f).left ⟶ U.left :=
  pullback.fst _ _
theorem isPullback (U : OverChart P Y) (f : X ⟶ Y) :
    IsPullback (U.fst f) (U.pull f).hom U.hom f :=
  IsPullback.of_hasPullback _ _
end
theorem factor {U U' : OverChart P X} {V : OverChart P Y} {f : X ⟶ Y}
    {g : U.left ⟶ V.left} {g' : U'.left ⟶ V.left}
    (h : IsPullback g U.hom V.hom f) (h' : CommSq g' U'.hom V.hom f) :
    ∃ i : U' ⟶ U, i.left ≫ g = g' :=
  ⟨⟨h.lift _ _ h'.w, h.lift_snd ..⟩, h.lift_fst ..⟩
variable [HasPullbacks C] [P.IsStableUnderBaseChange] [P.IsMultiplicative]
    [P.HasOfPostcompProperty P]
theorem refine_square_equal {U : OverChart P X} {V : OverChart P Y} {f : X ⟶ Y}
    {g g' : U.left ⟶ V.left} (h : CommSq g U.hom V.hom f) (h' : CommSq g' U.hom V.hom f)
    {p : OverPoint Z X} (x : p.Lift U.hom) (he : x.hom ≫ g = x.hom ≫ g') :
    ∃ (W : OverChart P X) (y : p.Lift W.hom) (i : W ⟶ U),
      y.res i = x ∧ i.left ≫ g = i.left ≫ g' := by
  obtain ⟨j, rfl⟩ := factor (V.isPullback f) h
  obtain ⟨j', rfl⟩ := factor (V.isPullback f) h'
  obtain ⟨W, y, i, hy, hi⟩ := OverPoint.refineEqual j j' x <| by
    refine OverPoint.Lift.ext <| (V.isPullback f).hom_ext ?_ (by simp)
    simpa [OverPoint.Lift.res] using he
  exact ⟨W, y, i, hy, by simp [← Category.assoc, ← comp_left, hi]⟩
end OverChart
namespace OverPoint.Lift
theorem cast_up {p q : OverPoint Z X} (h : p = q) {f : Y ⟶ X} (x : p.Lift f) :
    (h ▸ x : q.Lift f).up = x.up := by
  cases h; rfl
@[simp] theorem res_up {p : OverPoint Z X} {U V : OverChart P X} (x : p.Lift U.hom)
    (i : U ⟶ V) : (x.res i).up = x.up.push i.left := rfl
theorem eq_cast {p q : OverPoint Z X} (h : p = q) {f : Y ⟶ X} {x : p.Lift f} {y : q.Lift f}
    (hu : y.up = x.up) :
    y = h ▸ x := by
  cases h; exact up_injective hu
end OverPoint.Lift
namespace OverSite
open OverPoint
variable [HasPullbacks C] [P.IsStableUnderBaseChange] [P.IsMultiplicative]
    [P.HasOfPostcompProperty P]
theorem site_map {U V : OverChart P X} (i : U ⟶ V) (p : OverPoint Z X) :
    (OverSite P Z X).map i p = fun x => x.res i := rfl
public def squareBasis (Z : ι → C) (f : X ⟶ Y) (V : OverChart P Y) :
    Sheets.Basis (S := OverSite P Z X) (fun p => (p.push f).Lift V.hom) where
  Basic {U} s := ∃ (g : U.left ⟶ V.left) (w : CommSq g U.hom V.hom f),
    s = fun _ x => x.map w
  res i _ hs := by
    obtain ⟨g, w, rfl⟩ := hs
    exact ⟨i.left ≫ g, ⟨by rw [Category.assoc, w.w, i.w_assoc]⟩,
      funext fun p => funext fun x => Lift.ext (Category.assoc ..)⟩
  exists_basic y := by
    let h := V.isPullback f
    obtain ⟨x, hx⟩ := (Lift.map_bijective h).surjective y
    exact ⟨V.pull f, x, _, ⟨_, h.toCommSq, rfl⟩, hx⟩
  local_eq hs ht _ x he := by
    obtain ⟨g, w, rfl⟩ := hs
    obtain ⟨g', w', rfl⟩ := ht
    obtain ⟨W, y, i, hy, hi⟩ := OverChart.refine_square_equal w w' x (congrArg Lift.hom he)
    exact ⟨W, y, i, hy, fun q z => Lift.ext <| show (_ ≫ _) ≫ _ = (_ ≫ _) ≫ _ by
      rw [Category.assoc, Category.assoc, hi]⟩
variable (P Z) in
public abbrev map (f : X ⟶ Y) :
    Geom (OverSite P Z X) (OverSite P Z Y) where
  pt p := p.push f
  «over» V := (squareBasis Z f V).generate
  map {V W} i := by
    apply (squareBasis Z f V).map
    rintro U s ⟨g, w, rfl⟩
    apply (squareBasis Z f W).good
    exact ⟨g ≫ i.left, ⟨by rw [Category.assoc, i.w, w.w]⟩,
      funext fun p => funext fun x => Lift.ext (Category.assoc ..)⟩
@[simp] theorem map_pt (f : X ⟶ Y) (p : OverPoint Z X) :
    map P Z f p = p.push f := rfl
variable {f : X ⟶ Y} {U : OverChart P X} {V : OverChart P Y} {g : U.left ⟶ V.left}
theorem square_good (w : CommSq g U.hom V.hom f) :
    ((map P Z f).over V).Good (U := U) (fun _ x => x.map w) :=
  (squareBasis ..).good ⟨_, w, rfl⟩
public def square (Z : ι → C) (w : CommSq g U.hom V.hom f) :
    ((map P Z f).over V).Sec U :=
  Sheets.mkSec _ _ (square_good w)
@[simp] theorem square_app (w : CommSq g U.hom V.hom f) (p : OverPoint Z X)
    (x : p.Lift U.hom) :
    square Z w p x = x.map w := rfl
theorem triangle_global (g : X ⟶ V.left) (w : g ≫ V.hom = f) :
    ((map P Z f).over V).Global (fun p => ⟨p.hom ≫ g, by simp [w]⟩) := by
  intro U
  have w' : CommSq (U.hom ≫ g) U.hom V.hom f := ⟨by rw [Category.assoc, w]⟩
  exact (square_good w').congr fun p x => Lift.ext (x.fac_assoc _)
theorem taut_global (V : OverChart P Y) :
    ((map P Z V.hom).over V).Global (fun p => p.taut V.hom) :=
  fun U => (triangle_global _ (Category.id_comp V.hom) U).congr fun _ _ =>
    Lift.ext (Category.comp_id _)
public def taut (Z : ι → C) (V : OverChart P Y) :
    ((map P Z V.hom).over V).Sections :=
  Sheets.mkGlobal _ _ (taut_global V)
theorem from_over {A : OverPoint Z X → Type*} {a : Sheets (S := OverSite P Z X) A}
    {m : ∀ p : OverPoint Z X, (p.push f).Lift V.hom → A p}
    (h : ∀ ⦃U : OverChart P X⦄ ⦃g : U.left ⟶ V.left⦄ (w : CommSq g U.hom V.hom f),
      a.Good (U := U) (fun p x => m p (x.map w))) :
    ((map P Z f).over V).Map a m :=
  (squareBasis ..).map (by rintro _ _ ⟨_, w, rfl⟩; exact h w)
theorem from_pull {A : OverPoint Z X → Type*} {a : Sheets (S := OverSite P Z X) A}
    {B : OverPoint Z Y → Type*} {b : Sheets (S := OverSite P Z Y) B}
    {m : ∀ p : OverPoint Z X, B (p.push f) → A p}
    (h : ∀ ⦃U : OverChart P X⦄ ⦃V : OverChart P Y⦄ ⦃g : U.left ⟶ V.left⦄
      (w : CommSq g U.hom V.hom f) (s : b.Sec V),
      a.Good (U := U) (fun p x => m p (s (p.push f) (x.map w)))) :
    ((map P Z f).pullSheets b).Map a m :=
  (map P Z f).from_pull fun _ s => from_over fun _ _ w => h w s
variable (P Z)
@[simp] theorem map_id :
    map P Z (𝟙 X) = Geom.id (OverSite P Z X) := by
  symm
  refine Geom.ext (fun p => (p.push_id).symm) fun U => Sheets.Good.map ?_
  have w : CommSq (𝟙 _) U.hom U.hom (𝟙 _) := ⟨by simp⟩
  exact (square_good w).congr fun p x => Lift.eq_cast _ <| by
    exact (Lift.up_map ..).trans (push_id _)
theorem map_comp {T : C} (f : X ⟶ Y) (g : Y ⟶ T) :
    map P Z (f ≫ g) = (map P Z g).comp (map P Z f) := by
  refine Geom.ext (fun p => p.push_comp f g) fun V => from_over ?_
  intro U h w
  let pb := V.isPullback g
  obtain ⟨k, rfl, hk⟩ := pb.exists_lift h (U.hom ≫ f) (by rw [w.w, Category.assoc])
  exact ((map P Z f).pull_good (square_good ⟨hk⟩) (square_good pb.toCommSq)).congr
    fun p x => Lift.eq_cast _ <| by
      rw [Lift.up_map, Lift.up_map, Lift.up_map, push_comp]
variable {P Z}
theorem from_over_pullback {A : OverPoint Z X → Type*} {a : Sheets (S := OverSite P Z X) A}
    {m : ∀ p : OverPoint Z X, (p.push f).Lift V.hom → A p}
    (h : IsPullback g U.hom V.hom f)
    (hm : a.Good (U := U) (fun p x => m p (x.map h.toCommSq))) :
    ((map P Z f).over V).Map a m := by
  apply from_over
  intro U' g' w
  obtain ⟨i, rfl⟩ := OverChart.factor h w
  exact (hm.res i).congr fun p x => congrArg (m p) (Lift.ext (Category.assoc ..))
end OverSite
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Topos.GermMap ===
section
section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory
lemma Sheets.map_of_enough_germs {S : Site} {A : S.pt → Type*} {B : S.pt → Type*}
    {a : Sheets A} {b : Sheets B} {m : ∀ p, A p → B p}
    (h : ∀ p (t : A p), ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U),
      s p x = t ∧ a.Good s ∧ b.Good (fun q z => m q (s q z))) :
    a.Map b m := by
  intro U s hs
  apply b.locality
  intro p x
  obtain ⟨V, y, t, e, ht, hm⟩ := h p (s p x)
  obtain ⟨W, z, i, j, hi, hj⟩ := S.refine_pair x y
  obtain ⟨W', z', k, hk, he⟩ := a.local_eq (ht.res j) (hs.res i) z (by simpa [hi, hj])
  exact ⟨W', z', k ≫ i, by simp [hk, hi],
    ((hm.res j).res k).congr fun q z => by simp [he]⟩
lemma Geom.from_pull_enough_germs {S : Site} {T : Site} {f : Geom S T}
    {A : T.pt → Type*} {B : S.pt → Type*}
    {a : Sheets A} {b : Sheets B} {m : ∀ p, A (f p) → B p}
    (h : ∀ p (t : A (f p)), ∃ (U : T.Obj) (x : T.ptOver U (f p)) (s : T.Fam A U),
      s (f p) x = t ∧ a.Good s ∧
      (f.over U).Map b (fun q z => m q (s (f q) z))) :
    (f.pullSheets a).Map b m := by
  apply Sheets.map_of_enough_germs
  intro p t
  obtain ⟨U, x, s, e, hs, hm⟩ := h p t
  obtain ⟨V, y, u, hu, rfl⟩ := (f.over U).exists_good x
  exact ⟨V, y, _, e, f.pull_good hu hs, hm hu⟩
lemma Geom.from_pull_generate {S : Site} {T : Site} {f : Geom S T}
    {A : T.pt → Type*} {B : S.pt → Type*}
    (a : Sheets.Basis A) {b : Sheets B} {m : ∀ p, A (f p) → B p}
    (h : ∀ {U : T.Obj} (s : T.Fam A U), a.Basic s →
      (f.over U).Map b (fun q z => m q (s (f q) z))) :
    (f.pullSheets a.generate).Map b m := by
  apply Geom.from_pull_enough_germs
  intro p t
  obtain ⟨U, x, s, hs, e⟩ := a.exists_basic t
  exact ⟨_, x, s, e, a.good hs, h s hs⟩
end OAI.NumberTheory.Transcendence
end
end


-- === MOD: OAI.NumberTheory.Transcendence.Deep.Lisse.Affine ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory AlgebraicGeometry TensorProduct
variable {X : Scheme.{0}}
variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
namespace OverPoint
public abbrev ofRing {K : Type} [Field K] [IsAlgClosed K] (t : R →+* K) :
    (Sp R).GeomPt := .of (Sp.map t)
public def rv (x : (Sp R).GeomPt) : R →+* x.Ω := Sp.pre x.hom
variable (x : (Sp R).GeomPt)
@[simp] theorem map_rv : Sp.map x.rv = x.hom := Sp.map_pre _
@[simp] theorem rv_ofRing {K : Type} [Field K] [IsAlgClosed K] (t : R →+* K) :
    (ofRing t).rv = t := Sp.pre_map t
theorem rv_push (f : S →+* R) :
    (x.push (Sp.map f)).rv = x.rv.comp f := by
  apply Function.LeftInverse.injective Sp.pre_map
  simp [Sp.map_comp]
public def ps : PrimeSpectrum R := x.center
theorem ps_mem_basicOpen (r : R) :
    x.ps ∈ PrimeSpectrum.basicOpen r ↔ x.rv r ≠ 0 := by
  rw [PrimeSpectrum.mem_basicOpen, ps, center, ← map_rv]
  generalize (default : Sp x.Ω) = p
  let q : PrimeSpectrum x.Ω := p
  change x.rv r ∉ q.asIdeal ↔ _
  have h : q = ⟨⊥, inferInstance⟩ := Subsingleton.elim ..
  rw [h]; rfl
theorem ps_surjective : Function.Surjective (ps (R := R)) := center_surjective
end OverPoint
open OverPoint
theorem rv_ext_idem {s t : R} (hs : IsIdempotentElem s) (ht : IsIdempotentElem t)
    (h : ∀ x : (Sp R).GeomPt, x.rv s = x.rv t) : s = t := by
  suffices e : (⟨s, hs⟩ : {s : R // IsIdempotentElem s}) = ⟨t, ht⟩ from congrArg Subtype.val e
  apply PrimeSpectrum.isIdempotentElemEquivClopens.injective
  ext p
  obtain ⟨x, rfl⟩ := ps_surjective p
  exact (x.ps_mem_basicOpen s).trans (by rw [h]; exact (x.ps_mem_basicOpen t).symm)
namespace EtSite
theorem of_clopen {P : X.GeomPt → Prop} (h : (EtSite X).Clopen P) :
    ∃ s : Set X, IsClopen s ∧ ∀ x, P x ↔ x.center ∈ s := by
  let s : Set X := {x | P (ofPoint x)}
  have key (x : X.GeomPt) : ∀ᶠ y in nhds x.center, P x ↔ y ∈ s := by
    obtain ⟨U, t, ht⟩ := h x
    filter_upwards [U.hom.isOpenMap.isOpen_range.mem_nhds ⟨_, t.apply_center_up⟩] with y hy
    exact ht (ofPoint y) (((ofPoint y).nonempty_lift_iff U.hom).mpr (by simpa)).some
  refine ⟨s, And.symm ⟨isOpen_iff_mem_nhds.mpr ?_, isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)⟩,
    fun x => (key x).self_of_nhds⟩
  · intro x hx
    simpa using (key (ofPoint x)).mono (fun _ e => e.mp hx)
  · intro x hx
    change ∀ᶠ y in nhds x, y ∉ s
    change ¬P (ofPoint x) at hx
    simpa using (key (ofPoint x)).mono (fun _ e => mt e.mpr hx)
theorem preconnected (X : Scheme.{0}) [PreconnectedSpace X] :
    (EtSite X).Preconnected := by
  intro P h
  obtain ⟨s, hs, h⟩ := of_clopen h
  suffices ∀ x y, P x → P y from fun x y => ⟨this x y, this y x⟩
  rintro x y
  rw [h, h]
  intro hx
  rw [hs.eq_univ ⟨_, hx⟩]
  trivial
open scoped Classical in
theorem of_clopen_affine {P : (Sp R).GeomPt → Prop} (h : (EtSite (Sp R)).Clopen P) :
    ∃ e : R, IsIdempotentElem e ∧ ∀ x, x.rv e = if P x then 1 else 0 := by
  obtain ⟨s, hs, h⟩ := of_clopen h
  obtain ⟨e, he, hs⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen (R := R) hs
  refine ⟨e, he, fun x => ?_⟩
  have hh : P x ↔ x.rv e ≠ 0 := (h x).trans <| by
    change x.ps ∈ (s : Set (PrimeSpectrum R)) ↔ _
    rw [hs]
    exact x.ps_mem_basicOpen e
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (he.map x.rv) with H|H <;> simp [hh, H]
end EtSite
namespace Sheets
theorem IsLocal.clopen_eq {S : Site} {M : S.pt → Type*} {a : Sheets M}
    (ha : a.IsLocal) {s t : ∀ x, M x} (hs : a.Global s) (ht : a.Global t) :
    S.Clopen (fun x => s x = t x) := by
  intro x
  obtain ⟨U, y, e, he⟩ := ha.frame x
  have h := ((hs U).near_eq (e.good (s x)) (x := y) (by simp [he])).and
    ((ht U).near_eq (e.good (t x)) (x := y) (by simp [he]))
  obtain ⟨V, z, f, -, h⟩ := h
  exact ⟨V, z, fun p w => by dsimp; rw [(h p w).1, (h p w).2, Equiv.apply_eq_iff_eq]⟩
end Sheets
namespace OverPoint
variable [Algebra R S]
public def liftSol (x : (Sp R).GeomPt) :
    x.Lift (Sp.map (algebraMap R S)) ≃ Sol x.rv S where
  toFun t := ⟨t.up.rv, fun r => by
    have h : t.up.rv.comp (algebraMap R S) = x.rv := by
      apply Function.LeftInverse.injective Sp.pre_map
      rw [Sp.map_comp, map_rv, map_rv]
      exact t.fac
    exact DFunLike.congr_fun h r⟩
  invFun u := ⟨Sp.map u.toRingHom, by
    have h : u.toRingHom.comp (algebraMap R S) = x.rv := RingHom.ext u.commutes
    rw [← Sp.map_comp, h, map_rv]⟩
  left_inv t := Lift.ext t.up.map_rv
  right_inv u := Sol.ext (by have := DFunLike.congr_fun (Sp.pre_map u.toRingHom); exact this)
end OverPoint
variable {I : Type} [Finite I] {D : I → Type} [∀ i, CommRing (D i)] [∀ i, Algebra R (D i)]
namespace Sol
variable {K : Type*} [CommRing K] [IsDomain K] {σ : R →+* K}
theorem pi_bijective : Function.Bijective
    (fun p : (i : I) × Sol σ (D i) => p.2.comp (Pi.evalAlgHom R D p.1)) := by
  classical
  constructor
  · rintro ⟨i, u⟩ ⟨j, v⟩ h
    have h' (a : ∀ i, D i) : u (a i) = v (a j) := by
      have := DFunLike.congr_fun h a; exact this
    obtain rfl : i = j := by
      by_contra! ne
      simpa [ne.symm] using h' (Pi.single i 1)
    congr
    apply Sol.ext; intro a
    simpa using h' (Pi.single i a)
  · intro u
    obtain ⟨i, q, h⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq ⟨RingHom.ker u.toRingHom,
      RingHom.ker_isPrime _⟩
    let f := Pi.evalRingHom D i
    have ker : RingHom.ker f ≤ RingHom.ker u.toRingHom := by
      rw [← show q.asIdeal.comap f = RingHom.ker u.toRingHom from congrArg PrimeSpectrum.asIdeal h]
      apply Ideal.ker_le_comap
    let g := f.liftOfSurjective (Function.surjective_eval _) ⟨_, ker⟩
    have hg (a : ∀ i, D i) : g (a i) = u a := by
      have hh : g.comp f = u.toRingHom := RingHom.liftOfSurjective_comp ..
      have := DFunLike.congr_fun hh a; exact this
    exact ⟨⟨i, g, fun r => (hg (algebraMap R _ r)).trans (u.commutes r)⟩, Sol.ext hg⟩
public def ofPi : (Σ i, Sol σ (D i)) ≃ Sol σ (∀ i, D i) :=
  Equiv.ofBijective _ pi_bijective
@[simp]
theorem ofPi_symm_eval (i : I) (u : Sol σ (D i)) :
    ofPi.symm (u.comp (Pi.evalAlgHom R D i)) = ⟨i, u⟩ :=
  ofPi.symm_apply_apply ⟨i, u⟩
end Sol
namespace EtSite
variable [Algebra R S]
theorem etale_iff : Etale (Sp.map (algebraMap R S)) ↔ Algebra.Etale R S :=
  HasRingHomProperty.Spec_iff.trans RingHom.etale_algebraMap
variable [Algebra.Etale R S]
public abbrev affine (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra.Etale R S] :
    (Sp R).EtChart :=
  ⟨Sp S, Sp.map (algebraMap R S), etale_iff.mpr inferInstance⟩
variable [Algebra R A] [Algebra R B] [Algebra.Etale R A] [Algebra.Etale R B]
public def affineMap (f : A →ₐ[R] B) : affine R B ⟶ affine R A :=
  ⟨Sp.map f.toRingHom, by
    change Sp.map f.toRingHom ≫ Sp.map (algebraMap R A) = Sp.map (algebraMap R B)
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext f.commutes)⟩
theorem liftSol_res {x : (Sp R).GeomPt} (u : x.Lift (affine R B).hom) (f : A →ₐ[R] B) :
    x.liftSol (u.res (affineMap f)) = (x.liftSol u).comp f := by
  have := DFunLike.congr_fun (u.up.rv_push f.toRingHom)
  exact Sol.ext this
theorem sp_etale : Etale (Sp.map (algebraMap R S)) := (affine R S).prop
local instance _mtInst_67 : ∀ {R S : Type} [inst : CommRing.{0} R] [inst_1 : CommRing.{0} S] [inst_2 : Algebra.{0, 0} R S] [Algebra.Etale.{0, 0} R S], AlgebraicGeometry.Etale.{0} (AlgebraicGeometry.Sp.map.{0} (Algebra.algebraMap.{0, 0} R S)) := @_root_.OAI.NumberTheory.Transcendence.EtSite.sp_etale
theorem hasSol [Module.FaithfullyFlat R S] (x : (Sp R).GeomPt) : Nonempty (Sol x.rv S) :=
  ((x.nonempty_lift_iff (affine R S).hom).mpr
    (PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := S) x.ps)).map x.liftSol
end EtSite
namespace Sheets
open EtSite
local instance _mtInst_68 : ∀ {R S : Type} [inst : CommRing.{0} R] [inst_1 : CommRing.{0} S] [inst_2 : Algebra.{0, 0} R S] [Algebra.Etale.{0, 0} R S], AlgebraicGeometry.Etale.{0} (AlgebraicGeometry.Sp.map.{0} (Algebra.algebraMap.{0, 0} R S)) := @_root_.OAI.NumberTheory.Transcendence.EtSite.sp_etale
variable {M : (EtSite (Sp R)).pt → Type*} {a : Sheets M}
variable [Algebra R S] [Algebra.Etale R S] [Algebra R A] [Algebra.Etale R A]
public def AffGood (a : Sheets M) (s : ∀ x : (Sp R).GeomPt, Sol x.rv S → M x) : Prop :=
  a.Good (U := affine R S) (fun x t => s x (x.liftSol t))
variable {s t : ∀ x : (Sp R).GeomPt, Sol x.rv S → M x}
theorem AffGood.res (hs : a.AffGood s) (f : S →ₐ[R] A) :
    a.AffGood (fun x u => s x (u.comp f)) :=
  (Good.res hs (affineMap f)).congr fun _ _ => congrArg _ (liftSol_res _ _)
open scoped Classical in
theorem AffGood.equalizer (hs : a.AffGood s) (ht : a.AffGood t) (ha : a.IsLocal) :
    ∃ e : S, IsIdempotentElem e ∧
      ∀ (x : (Sp R).GeomPt) (u : Sol x.rv S), u e = if s x u = t x u then 1 else 0 := by
  let V := affine R S
  let f := OverSite.map (@Etale) EtField.sp V.hom
  have h {v : ∀ x : (Sp R).GeomPt, Sol x.rv S → M x} (hv : a.AffGood v) :
      (f.pullSheets a).Global (fun y => v _ ((f y).liftSol (y.taut V.hom))) :=
    fun U => f.pull_good (OverSite.taut_global V U) hv
  obtain ⟨e, he, H⟩ := of_clopen_affine ((ha.pull f).clopen_eq (h hs) (h ht))
  refine ⟨e, he, fun x u => ?_⟩
  obtain ⟨u, rfl⟩ := x.liftSol.surjective u
  induction x, u using Lift.induction with
  | taut y => exact H y
variable [∀ i, Algebra.Etale R (D i)]
theorem AffGood.pi {v : ∀ x : (Sp R).GeomPt, Sol x.rv (∀ i, D i) → M x}
    (h : ∀ i, a.AffGood (fun x u => v x (u.comp (Pi.evalAlgHom R D i)))) :
    a.AffGood v := by
  apply a.locality
  intro x w
  obtain ⟨⟨i, u⟩, eq⟩ := Sol.pi_bijective.surjective (x.liftSol w)
  obtain ⟨y, rfl⟩ := x.liftSol.surjective u
  refine ⟨_, y, affineMap (Pi.evalAlgHom R D i), x.liftSol.injective
    ((liftSol_res _ _).trans eq), ?_⟩
  exact Good.congr (h i) fun p z => congrArg (v p) (liftSol_res _ _).symm
theorem AffGood.glue (v : ∀ (i : I) (x : (Sp R).GeomPt), Sol x.rv (D i) → M x)
    (h : ∀ i, a.AffGood (v i)) :
    ∃ w : ∀ x : (Sp R).GeomPt, Sol x.rv (∀ i, D i) → M x, a.AffGood w ∧
      ∀ i x u, w x (u.comp (Pi.evalAlgHom R D i)) = v i x u := by
  refine ⟨fun x u => (fun p : Σ i, Sol x.rv (D i) => v p.1 x p.2)
    (Sol.ofPi.symm u), ?_, ?_⟩
  · apply pi
    intro i
    exact Good.congr (h i) fun x t => by dsimp; rw [Sol.ofPi_symm_eval]
  · intro i x u; dsimp; rw [Sol.ofPi_symm_eval]
public structure AffFrame (a : Sheets M) (S : Type) [CommRing S] [Algebra R S] [Algebra.Etale R S]
    (J : Type*) where
  equiv (x : (Sp R).GeomPt) (u : Sol x.rv S) : J ≃ M x
  good (i : J) : a.AffGood (fun x u => equiv x u i)
variable {J : Type*}
public instance : CoeFun (a.AffFrame S J) (fun _ => ∀ x, Sol x.rv S → (J ≃ M x)) :=
  ⟨AffFrame.equiv⟩
public def Frame.affine (f : a.Frame (EtSite.affine R S) J) : a.AffFrame S J where
  equiv x u := f x (x.liftSol.symm u)
  good i := (f.good i).congr (fun _ _ => by simp)
public def AffFrame.frame (f : a.AffFrame S J) : a.Frame (affine R S) J :=
  ⟨fun x u => f x (x.liftSol u), f.good⟩
public def AffFrame.pi (f : ∀ i, a.AffFrame (D i) J) : a.AffFrame (∀ i, D i) J where
  equiv x u := (f (Sol.ofPi.symm u).1) x (Sol.ofPi.symm u).2
  good j := AffGood.pi (fun i => Good.congr ((f i).good j) fun x t => by
    dsimp; rw [Sol.ofPi_symm_eval])
private theorem affine_refinement (U : (Sp R).EtChart) (p : U.left) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (_ : Algebra.Etale R C)
      (g : affine R C ⟶ U), p ∈ Set.range g.left := by
  suffices h : ∃ (C : CommRingCat) (f : Spec C ⟶ U.left), Etale f ∧ p ∈ Set.range f by
    obtain ⟨C, f, hf, hp⟩ := h
    let i : Sp C ⟶ U.left := f
    have : Etale i := hf
    let := (Sp.pre (i ≫ U.hom)).toAlgebra
    have w : i ≫ U.hom = Sp.map (algebraMap R C) := (Sp.map_pre _).symm
    have : Algebra.Etale R C := etale_iff.mp (w ▸ inferInstanceAs (Etale (i ≫ U.hom)))
    exact ⟨C, _, _, this, ⟨i, w⟩, hp⟩
  obtain ⟨i, hi⟩ := U.left.affineCover.exists_eq p
  have : Etale (U.left.affineCover.f i) := by infer_instance
  exact ⟨_, U.left.affineCover.f i, this, hi⟩
theorem IsLocal.affine_frame (ha : a.IsLocal)
    (e : ∀ x, Nonempty (J ≃ M x)) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra.Etale R S)
      (_ : Module.FaithfullyFlat R S), Nonempty (a.AffFrame S J) := by
  have h (p : Sp R) :
      ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (_ : Algebra.Etale R C),
        p ∈ Set.range (affine R C).hom ∧ Nonempty (a.AffFrame C J) := by
    obtain ⟨x, rfl⟩ := center_surjective p
    obtain ⟨U, u, f, -⟩ := ha.frame x
    obtain ⟨C, _, _, _, g, y, hy⟩ := affine_refinement U u.up.center
    exact ⟨C, _, _, inferInstance, ⟨y, by rw [← g.w, Scheme.Hom.comp_apply, hy,
      Lift.apply_center_up]⟩, ⟨((f.res g).relabel (e x).some).affine⟩⟩
  choose C _ _ _ hp f using h
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover
    (fun p => Set.range (affine R (C p)).hom)
    (fun p _ => (affine R (C p)).hom.isOpenMap.isOpen_range.mem_nhds (hp p))
  refine ⟨∀ i : t, C i, inferInstance, inferInstance, inferInstance, ?_,
    ⟨.pi (fun i => (f i).some)⟩⟩
  apply Module.FaithfullyFlat.of_comap_surjective
  change Function.Surjective (affine R (∀ i : t, C i)).hom
  intro p
  obtain ⟨i, hi, y, hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p))
  let g := affineMap (Pi.evalAlgHom R (fun i : t => C i) ⟨i, hi⟩)
  exact ⟨g.left y, by rw [← Scheme.Hom.comp_apply, g.w]; exact hy⟩
theorem Lisse.affine_frame (ha : a.Lisse) [ConnectedSpace (PrimeSpectrum R)] :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra.Etale R S)
      (_ : Module.FaithfullyFlat R S) (n : ℕ), Nonempty (a.AffFrame S (Fin n)) := by
  have : ConnectedSpace (Sp R) := inferInstanceAs (ConnectedSpace (PrimeSpectrum R))
  obtain ⟨p⟩ := (inferInstance : Nonempty (Sp R))
  let x := ofPoint p
  have := ha.finite x
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (M x)
  obtain ⟨S, _, _, _, _, h⟩ := ha.isLocal.affine_frame (fun y =>
    (Site.FPath.nonempty (preconnected _) x y).map fun g => e.symm.trans (g.tr ha))
  exact ⟨S, _, _, _, inferInstance, n, h⟩
variable [Module.FaithfullyFlat R S]
theorem AffFrame.lisse [Finite J] (f : a.AffFrame S J) : a.Lisse where
  isLocal := .of_frames (fun x => ⟨_, x.liftSol.symm (hasSol x).some, _, ⟨f.frame⟩⟩)
  finite x := Finite.of_equiv J (f x (hasSol x).some)
theorem AffFrame.compare {N : (EtSite (Sp R)).pt → Type*} {b : Sheets N}
    (f : a.AffFrame S J) (g : b.AffFrame S J)
    (h : ∀ x u v i j, f x u i = f x v j → g x u i = g x v j) :
    ∃ m : ∀ x, M x ≃ N x, a.Map b (fun x => m x) := by
  let u (x : (Sp R).GeomPt) : Sol x.rv S := (hasSol x).some
  refine ⟨fun x => (f x (u x)).symm.trans (g x (u x)), map_of_enough_germs fun x w => ?_⟩
  obtain ⟨i, rfl⟩ := (f x (u x)).surjective w
  exact ⟨_, x.liftSol.symm (u x), _, by simp, f.good i,
    Good.congr (g.good i) fun y _ => h _ _ _ _ _ (Equiv.apply_symm_apply _ _).symm⟩
end Sheets
namespace EtSite
public def sol (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra.Etale R A] :
    Sheets (S := EtSite (Sp R)) (fun x => Sol x.rv A) :=
  ((EtSite (Sp R)).chart (affine R A)).reindex (fun x => x.liftSol)
variable [Algebra R A] [Algebra.Etale R A] [Algebra R S] [Algebra.Etale R S]
theorem affGood_sol : (sol R A).AffGood (fun _ u => u) :=
  (Sheets.map_reindex ..).good
theorem map_sol_iff {M : (EtSite (Sp R)).pt → Type*} {a : Sheets M}
    {f : ∀ x : (Sp R).GeomPt, Sol x.rv A → M x} :
    (sol R A).Map a f ↔ a.AffGood f := by
  refine ⟨fun h => h affGood_sol, fun h => ?_⟩
  exact Sheets.map_of_enough_germs fun x u => ⟨_, x.liftSol.symm u, _, by simp, affGood_sol, h⟩
theorem map_sol_comp (f : A →ₐ[R] S) :
    (sol R S).Map (sol R A) (fun _ u => u.comp f) :=
  map_sol_iff.mpr (affGood_sol.res f)
end EtSite
namespace EtSite
variable [Algebra R A] [Algebra R S]
variable {K : Type*} [CommRing K] {σ τ : R →+* K}
public def solCast (h : σ = τ) : Sol σ A ≃ Sol τ A where
  toFun x := x.ofEq h
  invFun x := x.ofEq h.symm
  left_inv _ := rfl
  right_inv _ := rfl
public def solEquiv (e : A ≃ₐ[R] S) : Sol σ S ≃ Sol σ A where
  toFun x := x.comp e.toAlgHom
  invFun x := x.comp e.symm.toAlgHom
  left_inv _ := Sol.ext (by simp)
  right_inv _ := Sol.ext (by simp)
public def solPi [IsDomain K] : I ≃ Sol σ (I → R) :=
  Equiv.trans (β := Σ _i : I, Sol σ R)
    { toFun i := ⟨i, σ, fun _ => rfl⟩
      invFun := Sigma.fst
      left_inv _ := rfl
      right_inv := by rintro ⟨i, u⟩; exact congrArg (Sigma.mk i) (Sol.ext fun r => (u.commutes r).symm) }
    Sol.ofPi
public def ofSplit [IsDomain K] (e : (S ⊗[R] A) ≃ₐ[S] (I → S)) (u : Sol σ S) :
    I ≃ Sol σ A :=
  ((solPi (σ := u.toRingHom)).trans (solEquiv e)).trans
    (Sol.tensorEquiv.trans (solCast (RingHom.ext u.commutes)))
theorem ofSplit_apply [IsDomain K] (e : (S ⊗[R] A) ≃ₐ[S] (I → S))
    (u : Sol σ S) (i : I) (a) :
    ofSplit e u i a = u (e (1 ⊗ₜ a) i) := rfl
variable [Algebra.Etale R A] [Algebra.Etale R S]
public def splitFrame (e : (S ⊗[R] A) ≃ₐ[S] (I → S)) :
    (sol R A).AffFrame S I where
  equiv _ u := ofSplit e u
  good i :=
    affGood_sol.res <|
      (Pi.evalAlgHom R (fun _ => S) i).comp <|
        (e.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight
theorem lisse_sol [Module.Finite R A] [ConnectedSpace (PrimeSpectrum R)] :
    (sol R A).Lisse := by
  have := Module.FinitePresentation.of_finite_of_finitePresentation R A
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  have h : Module.rankAtStalk (R := R) A = (Module.rankAtStalk A p : ℕ) := by
    ext q; simp only [Pi.natCast_apply, Nat.cast_id]
    exact Module.isLocallyConstant_rankAtStalk.apply_eq_of_preconnectedSpace q p
  obtain ⟨S, _, _, _, _, _, h⟩ := Algebra.IsFiniteSplit.exists_tensorProduct_of_etale h
  obtain ⟨_, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun S (S ⊗[R] A)
  exact (splitFrame e).lisse
end EtSite
namespace EtSite
variable [Algebra R S]
theorem idem_ext {a b : S} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (h : ∀ (x : (Sp R).GeomPt) (u : Sol x.rv S), u a = u b) : a = b :=
  rv_ext_idem ha hb fun y => h _ (_root_.OAI.NumberTheory.Transcendence.OverPoint.liftSol _ (y.taut _))
private theorem zero_cover {J : Type*} (e : J → S)
    (h : ∀ (x : (Sp R).GeomPt) (u : Sol x.rv S), ∃ i, u (e i) ≠ 0)
    (z : S) (hz : ∀ i, e i * z = 0) : z = 0 := by
  let K := LinearMap.ker (LinearMap.mulRight S z)
  have top : K = ⊤ := by
    by_contra hK
    obtain ⟨P, hp, le⟩ := Ideal.exists_le_maximal K hK
    obtain ⟨y, hy⟩ := ps_surjective ⟨P, inferInstance⟩
    have : ∃ i, y.rv (e i) ≠ 0 := h _ (liftSol _ (y.taut _))
    obtain ⟨i, hi⟩ := this
    rw [← y.ps_mem_basicOpen, hy, PrimeSpectrum.mem_basicOpen] at hi
    exact hi (le (hz i))
  have : (1 : S) ∈ K := top ▸ trivial
  simpa using (show 1 * z = 0 from this)
end EtSite
end OAI.NumberTheory.Transcendence
end
end
noncomputable section
namespace OAI.NumberTheory.Transcendence.Sheets
open AlgebraicGeometry TensorProduct EtSite
open scoped Classical
variable {R S D : Type} [CommRing R] [CommRing S] [CommRing D]
variable [Algebra R S] [Algebra R D]
variable {M : (EtSite (Sp R)).pt → Type*} {a : Sheets M}
namespace Descend
open Algebra.TensorProduct (includeLeft includeRight)
public structure Witness (τ : ∀ x : (Sp R).GeomPt, Sol x.rv D → M x) where
  E : D ⊗[R] D
  idem : IsIdempotentElem E
  detect (x : (Sp R).GeomPt) (u : Sol x.rv (D ⊗[R] D)) :
    u E = if τ x (u.comp ((includeLeft : D →ₐ[R] D ⊗[R] D))) = τ x (u.comp ((includeRight : D →ₐ[R] D ⊗[R] D))) then 1 else 0
  O : Type
  [ring : CommRing O]
  [algebra : Algebra R O]
  p : D →ₐ[R] O
  q : D →ₐ[R] O
  related (x : (Sp R).GeomPt) (u : Sol x.rv O) : τ x (u.comp p) = τ x (u.comp q)
  comm (z : D) (hz : p z = q z) : E * ((includeLeft : D →ₐ[R] D ⊗[R] D)) z = E * ((includeRight : D →ₐ[R] D ⊗[R] D)) z
variable {τ : ∀ x : (Sp R).GeomPt, Sol x.rv D → M x}
theorem witness [Algebra.Etale R D] (ha : a.IsLocal) (hτ : a.AffGood τ) :
    Nonempty (Witness τ) := by
  have : Algebra.Etale R (D ⊗[R] D) := .comp _ D _
  obtain ⟨E, he, detect⟩ := (hτ.res ((includeLeft : D →ₐ[R] D ⊗[R] D))).equalizer (hτ.res ((includeRight : D →ₐ[R] D ⊗[R] D))) ha
  let g := IsScalarTower.toAlgHom R (D ⊗[R] D) (Localization.Away E)
  refine ⟨⟨E, he, detect, Localization.Away E, g.comp ((includeLeft : D →ₐ[R] D ⊗[R] D)), g.comp ((includeRight : D →ₐ[R] D ⊗[R] D)), ?_, ?_⟩⟩
  · intro x u
    have h : IsUnit (g E) := IsLocalization.Away.algebraMap_isUnit E
    have h' : (u.comp g) E ≠ 0 := (h.map u).ne_zero
    rw [detect] at h'
    exact of_not_not fun h => h' (if_neg h)
  · intro z hz
    change algebraMap _ (Localization.Away E) (((includeLeft : D →ₐ[R] D ⊗[R] D)) z) = algebraMap _ _ (((includeRight : D →ₐ[R] D ⊗[R] D)) z) at hz
    obtain ⟨n, h⟩ := IsLocalization.Away.exists_of_eq E hz
    rw [← he.pow_succ_eq n, pow_succ', mul_assoc, mul_assoc, h]
namespace Witness
public instance _mtInst_69.{_w0} : {R D : Type} → [inst : CommRing.{0} R] → [inst_1 : CommRing.{0} D] → [inst_2 : Algebra.{0, 0} R D] → {M : OAI.NumberTheory.Transcendence.Site.pt.{1} (OAI.NumberTheory.Transcendence.EtSite (AlgebraicGeometry.Sp.{0} R)) → Type _w0} → {τ : (x : (AlgebraicGeometry.Sp.{0} R).GeomPt) → OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} (OAI.NumberTheory.Transcendence.OverPoint.rv x) D → M x} → (self : OAI.NumberTheory.Transcendence.Sheets.Descend.Witness.{_w0} τ) → CommRing.{0} (OAI.NumberTheory.Transcendence.Sheets.Descend.Witness.O.{_w0} self) := @_root_.OAI.NumberTheory.Transcendence.Sheets.Descend.Witness.ring.{_w0}
public instance _mtInst_70.{_w0} : {R D : Type} → [inst : CommRing.{0} R] → [inst_1 : CommRing.{0} D] → [inst_2 : Algebra.{0, 0} R D] → {M : OAI.NumberTheory.Transcendence.Site.pt.{1} (OAI.NumberTheory.Transcendence.EtSite (AlgebraicGeometry.Sp.{0} R)) → Type _w0} → {τ : (x : (AlgebraicGeometry.Sp.{0} R).GeomPt) → OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} (OAI.NumberTheory.Transcendence.OverPoint.rv x) D → M x} → (self : OAI.NumberTheory.Transcendence.Sheets.Descend.Witness.{_w0} τ) → Algebra.{0, 0} R (OAI.NumberTheory.Transcendence.Sheets.Descend.Witness.O.{_w0} self) := @_root_.OAI.NumberTheory.Transcendence.Sheets.Descend.Witness.algebra.{_w0}
variable (W : Witness τ)
public abbrev B := W.p.equalizer W.q
public def diag (d : D →ₐ[R] S) : S ⊗[R] D :=
  Algebra.TensorProduct.map d (AlgHom.id R D) W.E
theorem idem_diag (d : D →ₐ[R] S) : IsIdempotentElem (W.diag d) := W.idem.map _
theorem diag_detect (d : D →ₐ[R] S) (x : (Sp R).GeomPt) (u : Sol x.rv (S ⊗[R] D)) :
    u (W.diag d) =
      if τ x ((u.comp includeLeft).comp d) = τ x (u.comp includeRight) then 1 else 0 := by
  let v := u.comp (Algebra.TensorProduct.map d (AlgHom.id R D))
  have h₁ : v.comp ((includeLeft : D →ₐ[R] D ⊗[R] D)) = (u.comp includeLeft).comp d := by apply Sol.ext; intro a; simp [v]
  have h₂ : v.comp ((includeRight : D →ₐ[R] D ⊗[R] D)) = u.comp includeRight := by apply Sol.ext; intro a; simp [v]
  change v W.E = _
  simpa only [h₁, h₂] using W.detect x v
public def inc : S ⊗[R] W.B →ₐ[R] S ⊗[R] D :=
  Algebra.TensorProduct.map (AlgHom.id R S) W.B.val
theorem inc_injective [Module.Flat R S] :
    Function.Injective (W.inc (S := S)) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := S) W.B.val.toLinearMap
    Subtype.val_injective
theorem exists_inc_diag [Module.Flat R S] (d : D →ₐ[R] S) :
    ∃ z, W.inc z = W.diag d := by
  suffices h : Algebra.TensorProduct.map (AlgHom.id R S) W.p (W.diag d) =
      Algebra.TensorProduct.map (AlgHom.id R S) W.q (W.diag d) by
    obtain ⟨z, hz⟩ := (AlgHom.tensorEqualizerEquiv R S W.p W.q).surjective ⟨_, h⟩
    rw [AlgHom.tensorEqualizerEquiv_apply] at hz
    exact ⟨z, by have hh := congrArg Subtype.val hz; rwa [AlgHom.coe_tensorEqualizer] at hh⟩
  apply idem_ext (R := R) ((W.idem_diag d).map _) ((W.idem_diag d).map _)
  intro x u
  have H (f : D →ₐ[R] W.O) :
      u (Algebra.TensorProduct.map (AlgHom.id R S) f (W.diag d)) =
      if τ x ((u.comp includeLeft).comp d) = τ x ((u.comp includeRight).comp f)
      then 1 else 0 := by
    let v := u.comp (Algebra.TensorProduct.map (AlgHom.id R S) f)
    have h₁ : v.comp includeLeft = u.comp includeLeft := by apply Sol.ext; intro a; simp [v]
    have h₂ : v.comp includeRight = (u.comp includeRight).comp f := by apply Sol.ext; intro a; simp [v]
    rw [← h₁, ← h₂]
    exact W.diag_detect d x v
  rw [H, H, W.related]
public def eval (d : D →ₐ[R] S) : S ⊗[R] D →ₐ[S] S :=
  Algebra.TensorProduct.lift (AlgHom.id S S) d fun _ _ => Commute.all ..
theorem diag_eval (d : D →ₐ[R] S) (z : S ⊗[R] W.B) :
    W.diag d * includeLeft (S := R) (eval d (W.inc z)) = W.diag d * W.inc z := by
  induction z with
  | zero => simp
  | add _ _ h k => simp only [map_add, mul_add, h, k]
  | tmul s b =>
    have h := congrArg (Algebra.TensorProduct.map d (AlgHom.id R D)) (W.comm b b.property)
    rw [map_mul, map_mul, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, map_one, map_one] at h
    change W.diag d * (d b ⊗ₜ 1) = W.diag d * (1 ⊗ₜ (b : D)) at h
    have h' := congrArg (· * (s ⊗ₜ 1)) h
    simpa [eval, inc, mul_assoc, mul_comm (d b) s] using h'
variable {I : Type} [Finite I]
public def splitMap (d : I → D →ₐ[R] S) : S ⊗[R] W.B →ₐ[S] (I → S) :=
  AlgHom.pi (fun i => (eval (d i)).comp (Algebra.TensorProduct.map (AlgHom.id S S) W.B.val))
omit [Finite I] in
theorem splitMap_apply (d : I → D →ₐ[R] S) (z) (i) :
    W.splitMap d z i = eval (d i) (W.inc z) := rfl
variable (d : I → D →ₐ[R] S)
  (hd : ∀ x (u : Sol x.rv S), Function.Bijective (fun i => τ x (u.comp (d i))))
include hd
omit [Finite I] in
theorem splitMap_injective [Module.Flat R S] : Function.Injective (W.splitMap d) := by
  rw [injective_iff_map_eq_zero]
  intro z h
  apply W.inc_injective
  rw [map_zero]
  refine zero_cover (R := R) (fun i => W.diag (d i)) ?_ _ ?_
  · intro x u
    obtain ⟨i, hi⟩ := (hd x (u.comp includeLeft)).surjective (τ x (u.comp includeRight))
    exact ⟨i, by rw [diag_detect, if_pos hi]; exact one_ne_zero⟩
  · intro i
    rw [← W.diag_eval, ← splitMap_apply, h]
    simp
omit [Finite I] in
theorem eval_diag (i j : I) : eval (d j) (W.diag (d i)) = if i = j then 1 else 0 := by
  apply idem_ext (R := R) ((W.idem_diag _).map _) (by split; exact .one; exact .zero)
  intro x u
  let v := u.comp ((eval (d j)).restrictScalars R)
  change v (W.diag _) = _
  have h₁ : v.comp includeLeft = u := by apply Sol.ext; intro a; simp [v, eval]
  have h₂ : v.comp includeRight = u.comp (d j) := by apply Sol.ext; intro a; simp [v, eval]
  rw [diag_detect, h₁, h₂]
  have eq : τ x (u.comp (d i)) = τ x (u.comp (d j)) ↔ i = j :=
    (hd x u).injective.eq_iff
  simp only [eq, apply_ite u, map_one, map_zero]
theorem splitMap_surjective [Module.Flat R S] : Function.Surjective (W.splitMap d) := by
  cases nonempty_fintype I
  choose z h using fun i => W.exists_inc_diag (d i)
  intro t
  refine ⟨∑ i, t i • z i, funext fun j => ?_⟩
  simp only [map_sum, map_smul]
  simp [splitMap_apply, h, W.eval_diag d hd]
omit hd
theorem _root_.OAI.NumberTheory.Transcendence.Sol.exists_tensor_pair {K : Type*} [CommRing K] {σ : R →+* K} (u : Sol σ S) (v : Sol σ D) :
    ∃ z : Sol σ (S ⊗[R] D), z.comp includeLeft = u ∧ z.comp includeRight = v := by
  let := σ.toAlgebra
  change Sol (algebraMap R K) _ at u v
  let w := Algebra.TensorProduct.lift (Sol.equivAlgHom u) (Sol.equivAlgHom v)
    (fun _ _ => Commute.all ..)
  change ∃ z : Sol (algebraMap R K) (S ⊗[R] D), z.comp includeLeft = u ∧ z.comp includeRight = v
  exact ⟨Sol.equivAlgHom.symm w, by apply Sol.ext; intro a; simp [w], by apply Sol.ext; intro a; simp [w]⟩
theorem desc {x : (Sp R).GeomPt} {u v : Sol x.rv D} (h : τ x u = τ x v) (b : W.B) :
    u b = v b := by
  obtain ⟨z, rfl, rfl⟩ := Sol.exists_tensor_pair u v
  have he : z W.E = 1 := by rw [W.detect, if_pos h]
  have := congrArg z (W.comm b b.property)
  rw [map_mul, map_mul, he, one_mul, one_mul] at this
  exact this
end Witness
variable [Algebra.Etale R S] [Module.FaithfullyFlat R S] [Algebra.Etale R D]
theorem represent {I : Type} [Finite I] (f : a.AffFrame S I)
    (hτ : a.AffGood τ) (d : I → D →ₐ[R] S)
    (hd : ∀ x u i, τ x (u.comp (d i)) = f x u i) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Etale R B)
      (_ : Module.Finite R B) (m : ∀ x, M x ≃ Sol x.rv B),
      a.Map (sol R B) (fun x => m x) := by
  obtain ⟨W⟩ := witness f.lisse.isLocal hτ
  have h (x) (u : Sol x.rv S) : Function.Bijective (fun i => τ x (u.comp (d i))) := by
    simp_rw [hd]; exact (f x u).bijective
  let e := AlgEquiv.ofBijective (W.splitMap d) ⟨W.splitMap_injective d h,
    W.splitMap_surjective d h⟩
  have : Algebra.IsFiniteSplit S (S ⊗[R] W.B) := .of_algEquiv e.symm
  have : Module.Finite R W.B := .of_finite_tensorProduct_of_faithfullyFlat S
  have : Algebra.Etale R W.B := .of_etale_tensorProduct_of_faithfullyFlat S
  have eval (x) (u) (i) (b : W.B) : splitFrame e x u i b = u (d i b) := by
    change u (W.splitMap d (1 ⊗ₜ b) i) = _
    simp [W.splitMap_apply, Witness.inc, Witness.eval]
  refine ⟨W.B, _, _, _, inferInstance, f.compare (splitFrame e) ?_⟩
  intro x u v i j eq
  apply Sol.ext; intro b
  rw [eval, eval]
  rw [← hd, ← hd] at eq
  exact W.desc eq b
end Descend
end OAI.NumberTheory.Transcendence.Sheets
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Cx.Basic ===
section
section
open CategoryTheory
universe u v w u'
namespace OAI.NumberTheory.Transcendence
public structure Cx where
  E : ℤ → AddCommGrpCat.{u}
  d {i j} (h : i + 1 = j) : E i →+ E j
  d_d {i j k} (h : i + 1 = j) (g : j + 1 = k) (x : E i) : d g (d h x) = 0
@[simp] theorem _mtSimp_80.{_w0} : ∀ (self : OAI.NumberTheory.Transcendence.Cx.{_w0}) {i j k : ℤ} (h : Eq.{1} (HAdd.hAdd.{0, 0, 0} i 1) j) (g : Eq.{1} (HAdd.hAdd.{0, 0, 0} j 1) k) (x : ↑(OAI.NumberTheory.Transcendence.Cx.E.{_w0} self i)), Eq.{_w0 + 1} ((OAI.NumberTheory.Transcendence.Cx.d.{_w0} self g) ((OAI.NumberTheory.Transcendence.Cx.d.{_w0} self h) x)) 0 := @_root_.OAI.NumberTheory.Transcendence.Cx.d_d.{_w0}
public structure Cx.Hom (X : Cx.{u}) (Y : Cx.{v}) where
  f (i : ℤ) : X.E i →+ Y.E i
  comm {i j} (h : i + 1 = j) (x : X.E i) : Y.d h (f i x) = f j (X.d h x)
@[simp] theorem _mtSimp_81.{_w0,_w1} : ∀ {X : OAI.NumberTheory.Transcendence.Cx.{_w0}} {Y : OAI.NumberTheory.Transcendence.Cx.{_w1}} (self : OAI.NumberTheory.Transcendence.Cx.Hom.{_w0, _w1} X Y) {i j : ℤ} (h : Eq.{1} (HAdd.hAdd.{0, 0, 0} i 1) j) (x : ↑(OAI.NumberTheory.Transcendence.Cx.E.{_w0} X i)), Eq.{_w1 + 1} ((OAI.NumberTheory.Transcendence.Cx.d.{_w1} Y h) ((OAI.NumberTheory.Transcendence.Cx.Hom.f.{_w0, _w1} self i) x)) ((OAI.NumberTheory.Transcendence.Cx.Hom.f.{_w0, _w1} self j) ((OAI.NumberTheory.Transcendence.Cx.d.{_w0} X h) x)) := @_root_.OAI.NumberTheory.Transcendence.Cx.Hom.comm.{_w0,_w1}
namespace Cx
variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {W : Cx.{u'}}
namespace Hom
lemma f_injective : Function.Injective (f : (_root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl
lemma ext {f g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)} (h : ∀ i x, f.f i x = g.f i x) : f = g :=
  f_injective (funext fun i => AddMonoidHom.ext (h i))
public def id (X : Cx) : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (X) where
  f _ := AddMonoidHom.id _
  comm _ _ := rfl
public def comp (g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z)) (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Z) where
  f i := (g.f i).comp (f.f i)
  comm _ _ := by simp
@[simp] lemma id_f (i : ℤ) : (id X).f i = AddMonoidHom.id _ := rfl
@[simp] lemma comp_f (g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z)) (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) :
    (g.comp f).f i = (g.f i).comp (f.f i) := rfl
@[simp] lemma id_comp (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) : (id Y).comp f = f := rfl
@[simp] lemma comp_id (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) : f.comp (id X) = f := rfl
lemma comp_assoc (h : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Z) (W)) (g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z)) (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl
public instance : Zero (_root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) := ⟨⟨0, by simp⟩⟩
public instance : Add (_root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) := ⟨fun f g => ⟨f.f + g.f, by simp⟩⟩
public instance : Neg (_root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) := ⟨fun f => ⟨-f.f, by simp⟩⟩
public instance : Sub (_root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) := ⟨fun f g => ⟨f.f - g.f, by simp⟩⟩
public instance : SMul ℕ (_root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) := ⟨fun n f => ⟨n • f.f, by simp⟩⟩
public instance : SMul ℤ (_root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) := ⟨fun n f => ⟨n • f.f, by simp⟩⟩
public instance : AddCommGroup (_root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) :=
  Function.Injective.addCommGroup f f_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
@[simp] lemma zero_f (i : ℤ) : (0 : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)).f i = 0 := rfl
@[simp] lemma add_f (f g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) : (f + g).f i = f.f i + g.f i := rfl
@[simp] lemma neg_f (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) : (-f).f i = -f.f i := rfl
@[simp] lemma sub_f (f g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) : (f - g).f i = f.f i - g.f i := rfl
@[simp] lemma nsmul_f (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) (n : ℕ) : (n • f).f i = n • f.f i := rfl
@[simp] lemma zsmul_f (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) (n : ℤ) : (n • f).f i = n • f.f i := rfl
@[simp] lemma comp_zero (g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z)) : g.comp (0 : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) = 0 := by apply Hom.ext; intro i x; simp
@[simp] lemma zero_comp (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) : (0 : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z)).comp f = 0 := by apply Hom.ext; intro i x; simp
lemma add_comp (g h : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z)) (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) :
    (g + h).comp f = g.comp f + h.comp f := by apply Hom.ext; intro i x; simp
lemma comp_add (g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z)) (f h : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) :
    g.comp (f + h) = g.comp f + g.comp h := by apply Hom.ext; intro i x; simp
end Hom
public instance : Category.{u} Cx.{u} where
  Hom := Hom
  id := Hom.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
public instance : Preadditive Cx where
  homGroup _ _ := Hom.instAddCommGroup
  add_comp _ _ _ f g h := h.comp_add f g
  comp_add _ _ _ f g h := g.add_comp h f
@[simp] lemma id_f (i : ℤ) : Hom.f (𝟙 X) i = AddMonoidHom.id _ := rfl
@[simp] lemma comp_f {Y Z : Cx.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℤ) :
    (f ≫ g).f i = (g.f i).comp (f.f i) := rfl
lemma comp_eq {Y Z : Cx.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) : f ≫ g = g.comp f := rfl
section
variable {Y : Cx.{u}}
lemma cat_ext {f g : X ⟶ Y} (h : ∀ i x, f.f i x = g.f i x) : f = g :=
  Hom.ext h
@[simp] lemma zero_f (i : ℤ) : (0 : X ⟶ Y).f i = 0 := rfl
@[simp] lemma add_f (f g : X ⟶ Y) (i : ℤ) : (f + g).f i = f.f i + g.f i := rfl
@[simp] lemma neg_f (f : X ⟶ Y) (i : ℤ) : (-f).f i = -f.f i := rfl
@[simp] lemma sub_f (f g : X ⟶ Y) (i : ℤ) : (f - g).f i = f.f i - g.f i := rfl
@[simp] lemma nsmul_f (f : X ⟶ Y) (i : ℤ) (n : ℕ) : (n • f).f i = n • f.f i := rfl
@[simp] lemma zsmul_f (f : X ⟶ Y) (i : ℤ) (n : ℤ) : (n • f).f i = n • f.f i := rfl
end
variable {i j k : ℤ}
public def Cycle (X : Cx) (x : X.E i) : Prop := X.d rfl x = 0
public def Bdry (X : Cx) (x : X.E i) : Prop :=
  ∃ y, X.d (sub_add_cancel i 1) y = x
lemma cycle_iff (h : i + 1 = j) (x : X.E i) : X.Cycle x ↔ X.d h x = 0 := by subst j; rfl
lemma bdry_iff (h : i + 1 = j) (x : X.E j) : X.Bdry x ↔ ∃ y, X.d h y = x := by
  obtain rfl : i = j - 1 := by omega
  rfl
lemma Cycle.d_zero {x : X.E i} (hx : X.Cycle x) (h : i + 1 = j) : X.d h x = 0 :=
  (cycle_iff h x).mp hx
lemma Bdry.exists_d_eq {x : X.E j} (hx : X.Bdry x) (h : i + 1 = j) : ∃ y, X.d h y = x :=
  (bdry_iff h x).mp hx
lemma Bdry.cycle {x : X.E i} (hx : X.Bdry x) : X.Cycle x := by
  rcases hx with ⟨y, rfl⟩; exact d_d ..
@[simp] lemma bdry_d (h : i + 1 = j) (x : X.E i) : X.Bdry (X.d h x) :=
  (bdry_iff h _).mpr ⟨_, rfl⟩
@[simp] lemma cycle_d (h : i + 1 = j) (x : X.E i) : X.Cycle (X.d h x) :=
  d_d ..
public def cycles (X : Cx) (i : ℤ) : AddSubgroup (X.E i) := (X.d rfl).ker
public def boundaries (X : Cx) (i : ℤ) : AddSubgroup (X.E i) :=
  (X.d (sub_add_cancel i 1)).range
@[simp] lemma mem_cycles (x : X.E i) : x ∈ X.cycles i ↔ X.Cycle x := Iff.rfl
@[simp] lemma mem_boundaries (x : X.E i) : x ∈ X.boundaries i ↔ X.Bdry x := Iff.rfl
section
variable {x y : X.E i}
@[simp] lemma cycle_zero : X.Cycle (0 : X.E i) := (X.cycles i).zero_mem
lemma Cycle.add (hx : X.Cycle x) (hy : X.Cycle y) : X.Cycle (x + y) := (X.cycles i).add_mem hx hy
lemma Cycle.sub (hx : X.Cycle x) (hy : X.Cycle y) : X.Cycle (x - y) := (X.cycles i).sub_mem hx hy
lemma Cycle.neg (hx : X.Cycle x) : X.Cycle (-x) := (X.cycles i).neg_mem hx
lemma Cycle.zsmul (hx : X.Cycle x) (n : ℤ) : X.Cycle (n • x) := (X.cycles i).zsmul_mem hx n
@[simp] lemma bdry_zero : X.Bdry (0 : X.E i) := (X.boundaries i).zero_mem
lemma Bdry.add (hx : X.Bdry x) (hy : X.Bdry y) : X.Bdry (x + y) := (X.boundaries i).add_mem hx hy
lemma Bdry.sub (hx : X.Bdry x) (hy : X.Bdry y) : X.Bdry (x - y) := (X.boundaries i).sub_mem hx hy
lemma Bdry.neg (hx : X.Bdry x) : X.Bdry (-x) := (X.boundaries i).neg_mem hx
lemma Bdry.zsmul (hx : X.Bdry x) (n : ℤ) : X.Bdry (n • x) := (X.boundaries i).zsmul_mem hx n
lemma Cycle.map (hx : X.Cycle x) (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) : Y.Cycle (f.f i x) := by
  unfold Cycle; rw [f.comm, hx.d_zero, map_zero]
lemma Bdry.map (hx : X.Bdry x) (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) : Y.Bdry (f.f i x) := by
  obtain ⟨z, rfl⟩ := hx
  rw [← f.comm]
  exact bdry_d ..
end
end Cx
end OAI.NumberTheory.Transcendence
end
section
noncomputable section
open CategoryTheory
universe u v w u'
namespace OAI.NumberTheory.Transcendence.Cx
variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {W : Cx.{u'}}
  {i j k : ℤ}
namespace HCore
public def Ty (X : Cx) (i : ℤ) : Type _ :=
  X.cycles i ⧸ ((X.boundaries i).comap (X.cycles i).subtype)
public def grp (X : Cx) (i : ℤ) : AddCommGroup (Ty X i) := by
  unfold Ty
  infer_instance
local instance _mtInst_82.{_w0} : (X : OAI.NumberTheory.Transcendence.Cx.{_w0}) → (i : ℤ) → AddCommGroup.{_w0} (OAI.NumberTheory.Transcendence.Cx.HCore.Ty.{_w0} X i) := @_root_.OAI.NumberTheory.Transcendence.Cx.HCore.grp.{_w0}
public def map (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) : Ty X i →+ Ty Y i :=
  QuotientAddGroup.map _ _
    (((f.f i).comp (X.cycles i).subtype).codRestrict (Y.cycles i)
      (fun x => Cycle.map x.2 f))
    (fun _ hx => Bdry.map hx f)
lemma compat (n : ℤ) (a : Ty X i) : map (n • Hom.id X) i a = n • a := by rfl
public def reset {A : Type*} [g : AddCommGroup A]
    (f : ℤ → A → A) (eq : ∀ n a, f n a = n • a) : AddCommGroup A :=
  { g with
    zsmul := f
    zsmul_zero' := by
      intro a
      change f 0 a = 0
      rw [eq]
      exact SubNegMonoid.zsmul_zero' a
    zsmul_succ' := by
      intro n a
      change f n.succ a = f n a + a
      rw [eq, eq]
      exact SubNegMonoid.zsmul_succ' n a
    zsmul_neg' := by
      intro n a
      change f (Int.negSucc n) a = -f n.succ a
      rw [eq, eq]
      exact SubNegMonoid.zsmul_neg' n a }
public def group (X : Cx) (i : ℤ) : AddCommGroup (Ty X i) :=
  reset (fun n a => map (n • Hom.id X) i a) compat
end HCore
public def H (X : Cx) (i : ℤ) : AddCommGrpCat :=
  @AddCommGrpCat.of (HCore.Ty X i) (HCore.group X i)
public def cyclesCl (X : Cx) (i : ℤ) : X.cycles i →+ X.H i :=
  QuotientAddGroup.mk' _
public def cl (X : Cx) (x : X.E i) : X.H i := by
  classical exact if hx : X.Cycle x then X.cyclesCl i ⟨x, hx⟩ else 0
lemma cl_def {x : X.E i} (hx : X.Cycle x) : X.cl x = X.cyclesCl i ⟨x, hx⟩ := by
  unfold cl; rw [dif_pos hx]
@[simp] lemma cyclesCl_apply (x : X.cycles i) : X.cyclesCl i x = X.cl x.1 := by
  rw [cl_def x.2]
lemma cl_surj (a : X.H i) : ∃ x, X.Cycle x ∧ X.cl x = a := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective _ a
  exact ⟨x.1, x.2, (cl_def x.2).trans hx⟩
lemma cl_eq_zero {x : X.E i} (hx : X.Cycle x) : X.cl x = 0 ↔ X.Bdry x := by
  rw [cl_def hx]
  exact QuotientAddGroup.eq_zero_iff _
@[simp] lemma cl_zero : X.cl (0 : X.E i) = 0 :=
  (cl_eq_zero cycle_zero).mpr bdry_zero
@[simp] lemma cl_d (h : i + 1 = j) (x : X.E i) :
    X.cl (X.d h x) = 0 := (cl_eq_zero (cycle_d _ _)).mpr (bdry_d _ _)
section
variable {x y : X.E i}
@[simp] lemma cl_add (hx : X.Cycle x) (hy : X.Cycle y) :
    X.cl (x + y) = X.cl x + X.cl y := by
  rw [cl_def hx, cl_def hy, cl_def (hx.add hy)]
  exact map_add (X.cyclesCl i) ⟨x, hx⟩ ⟨y, hy⟩
@[simp] lemma cl_sub (hx : X.Cycle x) (hy : X.Cycle y) :
    X.cl (x - y) = X.cl x - X.cl y := by
  rw [cl_def hx, cl_def hy, cl_def (hx.sub hy)]
  exact map_sub (X.cyclesCl i) ⟨x, hx⟩ ⟨y, hy⟩
@[simp] lemma cl_neg (hx : X.Cycle x) : X.cl (-x) = -X.cl x := by
  rw [cl_def hx, cl_def hx.neg]
  exact map_neg (X.cyclesCl i) ⟨x, hx⟩
@[simp] lemma cl_zsmul (n : ℤ) (hx : X.Cycle x) : X.cl (n • x) = n • X.cl x := by
  rw [cl_def hx, cl_def (hx.zsmul n)]
  exact map_zsmul (X.cyclesCl i) n ⟨x, hx⟩
lemma cl_eq_cl (hx : X.Cycle x) (hy : X.Cycle y) :
    X.cl x = X.cl y ↔ X.Bdry (x - y) := by
  rw [← sub_eq_zero, ← cl_sub hx hy, cl_eq_zero (hx.sub hy)]
end
section
variable {A : Type*} [AddCommGroup A]
public def desc (X : Cx) (f : X.E i → A)
    (add : ∀ x y, X.Cycle x → X.Cycle y → f (x + y) = f x + f y)
    (bd : ∀ x, X.Bdry x → f x = 0) :
    X.H i →+ A :=
  QuotientAddGroup.lift _
    { toFun := fun x => f x.val
      map_zero' := bd _ bdry_zero
      map_add' := fun x y => add _ _ x.prop y.prop }
    (fun _ hx => bd _ hx)
@[simp] lemma desc_cl (f : X.E i → A) (add bd) {x : X.E i} (hx : X.Cycle x) :
    X.desc f add bd (X.cl x) = f x := by
  rw [cl_def hx]; rfl
lemma H_ext {f g : X.H i →+ A} (h : ∀ x, X.Cycle x → f (X.cl x) = g (X.cl x)) :
    f = g := by
  ext a
  obtain ⟨x, hx, rfl⟩ := cl_surj a
  exact h x hx
end
@[simp] theorem _mtSimp_83.{_w0,_w1} : ∀ {X : OAI.NumberTheory.Transcendence.Cx.{_w0}} {Y : OAI.NumberTheory.Transcendence.Cx.{_w1}} {i : ℤ} {x : ↑(OAI.NumberTheory.Transcendence.Cx.E.{_w0} X i)}, OAI.NumberTheory.Transcendence.Cx.Cycle.{_w0} X x → ∀ (f : OAI.NumberTheory.Transcendence.Cx.Hom.{_w0, _w1} X Y), OAI.NumberTheory.Transcendence.Cx.Cycle.{_w1} Y ((OAI.NumberTheory.Transcendence.Cx.Hom.f.{_w0, _w1} f i) x) := @_root_.OAI.NumberTheory.Transcendence.Cx.Cycle.map.{_w0,_w1}
@[simp] theorem _mtSimp_84.{_w0} : ∀ {X : OAI.NumberTheory.Transcendence.Cx.{_w0}} {i : ℤ} {x y : ↑(OAI.NumberTheory.Transcendence.Cx.E.{_w0} X i)}, OAI.NumberTheory.Transcendence.Cx.Cycle.{_w0} X x → OAI.NumberTheory.Transcendence.Cx.Cycle.{_w0} X y → OAI.NumberTheory.Transcendence.Cx.Cycle.{_w0} X (HAdd.hAdd.{_w0, _w0, _w0} x y) := @_root_.OAI.NumberTheory.Transcendence.Cx.Cycle.add.{_w0}
@[simp] theorem _mtSimp_85.{_w0} : ∀ {X : OAI.NumberTheory.Transcendence.Cx.{_w0}} {i : ℤ} {x y : ↑(OAI.NumberTheory.Transcendence.Cx.E.{_w0} X i)}, OAI.NumberTheory.Transcendence.Cx.Cycle.{_w0} X x → OAI.NumberTheory.Transcendence.Cx.Cycle.{_w0} X y → OAI.NumberTheory.Transcendence.Cx.Cycle.{_w0} X (HSub.hSub.{_w0, _w0, _w0} x y) := @_root_.OAI.NumberTheory.Transcendence.Cx.Cycle.sub.{_w0}
@[simp] theorem _mtSimp_86.{_w0} : ∀ {X : OAI.NumberTheory.Transcendence.Cx.{_w0}} {i : ℤ} {x : ↑(OAI.NumberTheory.Transcendence.Cx.E.{_w0} X i)}, OAI.NumberTheory.Transcendence.Cx.Cycle.{_w0} X x → OAI.NumberTheory.Transcendence.Cx.Cycle.{_w0} X (Neg.neg.{_w0} x) := @_root_.OAI.NumberTheory.Transcendence.Cx.Cycle.neg.{_w0}
@[simp] theorem _mtSimp_87.{_w0} : ∀ {X : OAI.NumberTheory.Transcendence.Cx.{_w0}} {i : ℤ} {x : ↑(OAI.NumberTheory.Transcendence.Cx.E.{_w0} X i)}, OAI.NumberTheory.Transcendence.Cx.Cycle.{_w0} X x → ∀ (n : ℤ), OAI.NumberTheory.Transcendence.Cx.Cycle.{_w0} X (HSMul.hSMul.{0, _w0, _w0} n x) := @_root_.OAI.NumberTheory.Transcendence.Cx.Cycle.zsmul.{_w0}
namespace Hom
public def H (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) : X.H i →+ Y.H i :=
  HCore.map f i
@[simp] lemma H_cl (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) {x : X.E i} (hx : X.Cycle x) :
    f.H i (X.cl x) = Y.cl (f.f i x) := by
  rw [cl_def hx, cl_def (hx.map f)]
  rfl
@[simp] lemma id_H (i : ℤ) : (id X).H i = AddMonoidHom.id _ := by
  apply H_ext; intro x hx; simp [hx]
@[simp] lemma comp_H (g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z)) (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) :
    (g.comp f).H i = (g.H i).comp (f.H i) := by
  apply H_ext; intro x hx; simp [hx]
@[simp] lemma zero_H (i : ℤ) : (0 : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)).H i = 0 := by
  apply H_ext; intro x hx; simp [hx]
@[simp] lemma add_H (f g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) : (f + g).H i = f.H i + g.H i := by
  apply H_ext; intro x hx; simp [hx]
public def HAdd (X : Cx) (Y : Cx) (i : ℤ) : (_root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) →+ (X.H i →+ Y.H i) where
  toFun f := f.H i
  map_zero' := zero_H i
  map_add' f g := add_H f g i
@[simp] lemma HAdd_apply (i : ℤ) (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) : HAdd X Y i f = f.H i := by
  unfold HAdd; rfl
@[simp] lemma sub_H (f g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) : (f - g).H i = f.H i - g.H i :=
  map_sub (HAdd X Y i) f g
@[simp] lemma neg_H (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) : (-f).H i = -f.H i :=
  map_neg (HAdd X Y i) f
end Hom
section
variable {Y Z : Cx.{u}}
@[simp] lemma id_H (i : ℤ) : Hom.H (𝟙 X) i = AddMonoidHom.id _ := Hom.id_H i
@[simp] lemma comp_H (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℤ) :
    (f ≫ g).H i = (g.H i).comp (f.H i) := Hom.comp_H g f i
@[simp] lemma zero_H (i : ℤ) : (0 : X ⟶ Y).H i = 0 := Hom.zero_H i
@[simp] lemma add_H (f g : X ⟶ Y) (i : ℤ) : (f + g).H i = f.H i + g.H i := Hom.add_H f g i
@[simp] lemma sub_H (f g : X ⟶ Y) (i : ℤ) : (f - g).H i = f.H i - g.H i := Hom.sub_H f g i
@[simp] lemma neg_H (f : X ⟶ Y) (i : ℤ) : (-f).H i = -f.H i := Hom.neg_H f i
end
public def IsGE (X : Cx) (b : ℤ) : Prop := ∀ i, i < b → Subsingleton (X.E i)
public def IsLE (X : Cx) (b : ℤ) : Prop := ∀ i, b < i → Subsingleton (X.E i)
public def BoundedBelow (X : Cx) : Prop := ∃ b, X.IsGE b
public def Acyclic (X : Cx) : Prop := ∀ i, Subsingleton (X.H i)
lemma exact_iff : Subsingleton (X.H i) ↔ ∀ x : X.E i, X.Cycle x → X.Bdry x := by
  constructor
  · intro _ x hx
    exact (cl_eq_zero hx).mp (Subsingleton.elim _ _)
  · intro h
    suffices hz : ∀ a : X.H i, a = 0 from
      ⟨fun a b => (hz a).trans (hz b).symm⟩
    intro a
    obtain ⟨x, hx, rfl⟩ := cl_surj a
    exact (cl_eq_zero hx).mpr (h x hx)
public instance [Subsingleton (X.E i)] : Subsingleton (X.H i) := by
  rw [exact_iff]
  intro x _
  rw [Subsingleton.elim x 0]
  exact bdry_zero
namespace Hom
public def Qiso (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) : Prop := ∀ i, Function.Bijective (f.H i)
@[simp] lemma qiso_id : (id X).Qiso := by
  intro i; rw [id_H]; exact Function.bijective_id
lemma Qiso.comp {f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)} {g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z)} (hg : g.Qiso) (hf : f.Qiso) :
    (g.comp f).Qiso := by
  intro i; rw [comp_H]; exact (hg i).comp (hf i)
lemma Qiso.cancel_left {f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)} {g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z)} (hg : g.Qiso)
    (hc : (g.comp f).Qiso) : f.Qiso := by
  intro i; specialize hc i; rw [comp_H] at hc
  exact (Function.Bijective.of_comp_iff' (hg i) _).mp hc
lemma Qiso.cancel_right {f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)} {g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z)} (hf : f.Qiso)
    (hc : (g.comp f).Qiso) : g.Qiso := by
  intro i; specialize hc i; rw [comp_H] at hc
  exact (Function.Bijective.of_comp_iff _ (hf i)).mp hc
lemma H_inj_iff (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) :
    Function.Injective (f.H i) ↔
    ∀ x, X.Cycle x → Y.Bdry (f.f i x) → X.Bdry x := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h x hx hfx
    rw [← cl_eq_zero hx]
    apply h
    rw [H_cl _ hx]
    exact (cl_eq_zero (hx.map _)).mpr hfx
  · intro h a
    obtain ⟨x, hx, rfl⟩ := cl_surj a
    rw [H_cl _ hx, cl_eq_zero hx, cl_eq_zero (hx.map _)]
    exact h x hx
lemma H_surj_iff (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) :
    Function.Surjective (f.H i) ↔
    ∀ y, Y.Cycle y → ∃ x, X.Cycle x ∧ Y.Bdry (f.f i x - y) := by
  constructor
  · intro h y hy
    obtain ⟨a, ha⟩ := h (Y.cl y)
    obtain ⟨x, hx, rfl⟩ := cl_surj a
    rw [H_cl _ hx, cl_eq_cl (hx.map _) hy] at ha
    exact ⟨x, hx, ha⟩
  · intro h b
    obtain ⟨y, hy, rfl⟩ := cl_surj b
    obtain ⟨x, hx, he⟩ := h y hy
    refine ⟨X.cl x, ?_⟩
    rw [H_cl _ hx, cl_eq_cl (hx.map _) hy]
    exact he
lemma qiso_of_bijective (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (h : ∀ i, Function.Bijective (f.f i)) : f.Qiso := by
  intro i
  constructor
  · rw [H_inj_iff]
    rintro x _ ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := (h _).2 z
    exact ⟨w, (h _).1 ((f.comm _ w).symm.trans hz)⟩
  · rw [H_surj_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := (h _).2 y
    refine ⟨x, ?_, by simp⟩
    exact (h _).1 (by rw [← f.comm, hy.d_zero, map_zero])
end Hom
end OAI.NumberTheory.Transcendence.Cx
theorem _root_.OAI.NumberTheory.Transcendence.Cx.Hom.ext_iff.{_w0,_w1} : ∀ {X : OAI.NumberTheory.Transcendence.Cx.{_w0}} {Y : OAI.NumberTheory.Transcendence.Cx.{_w1}} {f g : OAI.NumberTheory.Transcendence.Cx.Hom.{_w0, _w1} X Y}, Eq.{max (_w0 + 1) (_w1 + 1)} f g ↔ ∀ (i : ℤ) (x : ↑(OAI.NumberTheory.Transcendence.Cx.E.{_w0} X i)), Eq.{_w1 + 1} ((OAI.NumberTheory.Transcendence.Cx.Hom.f.{_w0, _w1} f i) x) ((OAI.NumberTheory.Transcendence.Cx.Hom.f.{_w0, _w1} g i) x) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.ext; exact _h⟩
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Topos.CxSh ===
section
section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory
universe u v
variable {S : Site} {T : Site} {R : Site} {Q : Site}
public structure CxSh (S : Site.{u}) where
  stalk : S.pt → Cx.{v}
  sheets (i : ℤ) : Sheets (fun p => (stalk p).E i)
  additive (i : ℤ) : (sheets i).Additive
  d_map {i j} (h : i+1=j) : (sheets i).Map (sheets j) (fun p => (stalk p).d h)
public instance _mtInst_94.{_w0,_w1} : ∀ {S : OAI.NumberTheory.Transcendence.Site.{_w0}} (self : OAI.NumberTheory.Transcendence.CxSh.{_w0, _w1} S) (i : ℤ), OAI.NumberTheory.Transcendence.Sheets.Additive.{_w1, _w0} (OAI.NumberTheory.Transcendence.CxSh.sheets.{_w0, _w1} self i) := @_root_.OAI.NumberTheory.Transcendence.CxSh.additive.{_w0,_w1}
namespace CxSh
public def term (A : CxSh S) (i : ℤ) : AbSh S :=
  ⟨_, A.sheets i, A.additive i⟩
public def d (A : CxSh S) {i j} (h : i+1=j) : (A.term i).Hom (A.term j) :=
  ⟨_, A.d_map h⟩
public structure Hom (A : CxSh S) (B : CxSh S) where
  app (p : S.pt) : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (A.stalk p) (B.stalk p)
  map (i : ℤ) : (A.sheets i).Map (B.sheets i) (fun p => (app p).f i)
namespace Hom
variable {A : CxSh S} {B : CxSh S} {C : CxSh S} {D : CxSh S}
public def term (f : A.Hom B) (i : ℤ) : (A.term i).Hom (B.term i) :=
  ⟨_, f.map i⟩
lemma app_injective : Function.Injective (app : A.Hom B → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl
lemma ext {f g : A.Hom B} (h : ∀ p, f.app p = g.app p) : f = g :=
  app_injective (funext h)
public def id (A : CxSh S) : A.Hom A :=
  ⟨fun _ => .id _, fun _ => .id _⟩
public def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C :=
  ⟨fun p => (g.app p).comp (f.app p), fun i => (g.map i).comp (f.map i)⟩
@[simp] lemma id_app (p : S.pt) : (id A).app p = .id _ := rfl
@[simp] lemma comp_app (g : B.Hom C) (f : A.Hom B) (p : S.pt) :
    (g.comp f).app p = (g.app p).comp (f.app p) := rfl
@[simp] lemma id_comp (f : A.Hom B) : (id B).comp f = f := rfl
@[simp] lemma comp_id (f : A.Hom B) : f.comp (id A) = f := rfl
lemma comp_assoc (h : C.Hom D) (g : B.Hom C) (f : A.Hom B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl
public instance : Zero (A.Hom B) :=
  ⟨⟨0, fun _ _ _ _ => Sheets.good_zero _ _⟩⟩
public instance : Add (A.Hom B) :=
  ⟨fun f g => ⟨f.app + g.app, fun i _ _ hs => (f.map i hs).add (g.map i hs)⟩⟩
public instance : Neg (A.Hom B) :=
  ⟨fun f => ⟨-f.app, fun i _ _ hs => (f.map i hs).neg⟩⟩
public instance : Sub (A.Hom B) :=
  ⟨fun f g => ⟨f.app - g.app, fun i _ _ hs => (f.map i hs).sub (g.map i hs)⟩⟩
public instance : SMul ℕ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun i _ _ hs => (f.map i hs).nsmul n⟩⟩
public instance : SMul ℤ (A.Hom B) :=
  ⟨fun z f => ⟨z • f.app, fun i _ _ hs => (f.map i hs).zsmul z⟩⟩
public instance : AddCommGroup (A.Hom B) :=
  Function.Injective.addCommGroup app app_injective
    rfl (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
@[simp] lemma zero_app : (0 : A.Hom B).app = 0 := rfl
@[simp] lemma add_app (f g : A.Hom B) : (f+g).app = f.app + g.app := rfl
@[simp] lemma neg_app (f : A.Hom B) : (-f).app = -f.app := rfl
@[simp] lemma sub_app (f g : A.Hom B) : (f-g).app = f.app - g.app := rfl
@[simp] lemma nsmul_app (n : ℕ) (f : A.Hom B) : (n • f).app = n • f.app := rfl
@[simp] lemma zsmul_app (z : ℤ) (f : A.Hom B) : (z • f).app = z • f.app := rfl
public def Qiso (f : A.Hom B) : Prop := ∀ p, (f.app p).Qiso
end Hom
end CxSh
public def Geom.pullCx (f : Geom S T) (A : CxSh T) : CxSh S where
  stalk p := A.stalk (f p)
  sheets i := f.pullSheets (A.sheets i)
  additive i := f.pull_additive (A.sheets i)
  d_map h := f.pull_map (A.d_map h)
public def Geom.pullCxHom (f : Geom S T) {A : CxSh T} {B : CxSh T} (u : A.Hom B) :
    (f.pullCx A).Hom (f.pullCx B) where
  app p := u.app (f p)
  map i := f.pull_map (u.map i)
namespace CxSh
public structure Arrow (A : CxSh T) (B : CxSh S) where
  base : Geom S T
  app (p : S.pt) : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (A.stalk (base p)) (B.stalk p)
  map (i : ℤ) : (base.pullSheets (A.sheets i)).Map (B.sheets i)
    (fun p => (app p).f i)
public def Hom.arrow {A : CxSh S} {B : CxSh S} (u : A.Hom B) : A.Arrow B where
  base := .id _
  app := u.app
  map i := by rw [Geom.pull_id]; exact u.map i
namespace Arrow
variable {A : CxSh T} {B : CxSh S} {C : CxSh R} {D : CxSh Q}
lemma ext {f g : A.Arrow B} (hb : f.base = g.base)
    (ha : ∀ p, HEq (f.app p) (g.app p)) : f = g := by
  rcases f with ⟨b, f, hf⟩
  rcases g with ⟨b', g, hg⟩
  obtain rfl : b = b' := hb
  obtain rfl : f = g := funext fun p => eq_of_heq (ha p)
  rfl
lemma ext_apply {f g : A.Arrow B} (hb : f.base = g.base)
    (ha : ∀ p (h : f.base p = g.base p) i x,
      (f.app p).f i x = (g.app p).f i (h ▸ x)) : f = g := by
  rcases f with ⟨b, f, hf⟩
  rcases g with ⟨b', g, hg⟩
  obtain rfl : b = b' := hb
  obtain rfl : f = g := funext fun p => Cx.Hom.ext (ha p rfl)
  rfl
public def ofHom (f : Geom S T) (u : (f.pullCx A).Hom B) : A.Arrow B :=
  ⟨f, u.app, u.map⟩
public def hom (u : A.Arrow B) : (u.base.pullCx A).Hom B :=
  ⟨u.app, u.map⟩
public def id (A : CxSh T) : A.Arrow A := (Hom.id A).arrow
public def comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C where
  base := u.base.comp v.base
  app p := (v.app p).comp (u.app (v.base p))
  map i := (u.map i).pull_trans (v.map i)
lemma comp_base (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).base = u.base.comp v.base := rfl
lemma comp_app (v : B.Arrow C) (u : A.Arrow B) (p : R.pt) :
    (v.comp u).app p = (v.app p).comp (u.app (v.base p)) := rfl
@[simp] lemma id_comp (u : A.Arrow B) : (id B).comp u = u :=
  ext (Geom.comp_id _) fun _ => .refl _
@[simp] lemma comp_id (u : A.Arrow B) : u.comp (id A) = u :=
  ext (Geom.id_comp _) fun _ => .refl _
lemma comp_assoc (w : C.Arrow D) (v : B.Arrow C) (u : A.Arrow B) :
    (w.comp v).comp u = w.comp (v.comp u) :=
  ext (Geom.comp_assoc ..).symm fun _ => .refl _
end Arrow
lemma Hom.comp_arrow {A : CxSh S} {B : CxSh S} {C : CxSh S}
    (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).arrow = g.arrow.comp f.arrow :=
  Arrow.ext (Geom.comp_id _).symm fun _ => .refl _
public def sectionCx (A : CxSh S) (U : Sh S) : Cx where
  E i := AddCommGrpCat.of (U.sheets.Hom (A.sheets i))
  d h := {
    toFun := fun x => ⟨fun p y => (A.stalk p).d h (x p y), (A.d_map h).comp x.map⟩
    map_zero' := Sheets.Hom.ext (funext fun _ => funext fun _ => map_zero _)
    map_add' := fun _ _ => Sheets.Hom.ext (funext fun _ => funext fun _ => map_add _ _ _) }
  d_d _ _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => Cx.d_d ..)
end CxSh
namespace Sh
public structure Piece (f : Geom S T) (U : Sh T) (V : Sh S) where
  app (p : S.pt) : V p → U (f p)
  map : V.sheets.Map (f.pullSheets U.sheets) app
namespace Piece
variable {f : Geom S T} {g : Geom R S}
variable {U : Sh T} {V : Sh S} {W : Sh R}
public def ofHom {U : Sh T} {V : Sh T} (i : V.Hom U) : Piece (.id T) U V :=
  ⟨i.app, by rw [Geom.pull_id]; exact i.map⟩
public def id (U : Sh T) : Piece (.id T) U U :=
  ofHom (Sheets.id _)
public def ofMap (i : V.Hom (f.pullSh U)) : Piece f U V :=
  ⟨i.app, i.map⟩
public def hom (i : Piece f U V) : V.Hom (f.pullSh U) :=
  ⟨i.app, i.map⟩
public def canonical (f : Geom S T) (U : Sh T) : Piece f U (f.pullSh U) :=
  ofMap (Sheets.id _)
public def chart {U : T.Obj} (i : V.sheets.Hom (f.over U)) : Piece f (T.yon U) V :=
  ⟨i.app, by change V.sheets.Map (f.pullSheets (T.chart U)) _; rw [f.pull_chart]; exact i.map⟩
public def trans (i : Piece f U V) (j : Piece g V W) : Piece (f.comp g) U W :=
  ⟨fun p x => i.app _ (j.app p x), by rw [Geom.pull_comp]; exact (g.pull_map i.map).comp j.map⟩
public def pre (i : Piece f U V) {V' : Sh S} (k : V'.Hom V) : Piece f U V' :=
  ofMap (i.hom.comp k)
public def post (i : Piece f U V) {U' : Sh T} (k : U.Hom U') : Piece f U' V :=
  ofMap ((f.pullHom k).comp i.hom)
public def unit (f : Geom S T) (V : Sh S) : Piece f (Sh.const T Unit) V :=
  ⟨fun _ _ => (), by
    change V.sheets.Map (f.pullSheets (Sheets.const T Unit)) _
    rw [f.pull_const]
    exact fun _ _ _ => Sheets.global_const S () _⟩
lemma ext {i j : Piece f U V} (h : ∀ p x, i.app p x = j.app p x) : i = j := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  obtain rfl : i = j := funext fun p => funext (h p)
  rfl
end Piece
end Sh
namespace CxSh
variable {U : Sh T} {V : Sh S}
variable {A : CxSh T} {B : CxSh S}
public def sectionEval (A : CxSh T) (U : Sh T) (p : T.pt) (x : U p) :
_root_.OAI.NumberTheory.Transcendence.Cx.Hom (A.sectionCx U) (A.stalk p) where
  f i := Sheets.evalAdd _ (A.sheets i) p x
  comm _ _ := rfl
lemma section_ext {i : ℤ} {s t : (A.sectionCx U).E i}
    (h : ∀ p x, (A.sectionEval U p x).f i s = (A.sectionEval U p x).f i t) : s = t :=
  Sheets.Hom.ext (funext fun p => funext (h p))
lemma map_sectionEval {i : ℤ} (s : (A.sectionCx U).E i) :
    U.sheets.Map (A.sheets i) (fun p x => (A.sectionEval U p x).f i s) :=
  Sheets.Hom.map s
public def mkSection (A : CxSh T) {i : ℤ} (s : ∀ p, U p → (A.stalk p).E i)
    (hs : U.sheets.Map (A.sheets i) s) : (A.sectionCx U).E i :=
  ⟨s, hs⟩
namespace Arrow
public def onSection (u : A.Arrow B) (k : Sh.Piece u.base U V) :
_root_.OAI.NumberTheory.Transcendence.Cx.Hom (A.sectionCx U) (B.sectionCx V) where
  f i := {
    toFun := fun s =>
      B.mkSection
        (fun p x => (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i s))
        (((u.map i).comp (u.base.pull_map (A.map_sectionEval s))).comp k.map)
    map_zero' := by
      apply section_ext
      intro p x
      change (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i 0) = _
      rw [map_zero, map_zero, map_zero]
    map_add' := by
      intro s t
      apply section_ext
      intro p x
      rw [map_add]
      change (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i (s+t)) = _
      rw [map_add, map_add]
      rfl }
  comm h s :=
    section_ext fun p x => (u.app p).comm h _
lemma eval_onSection (u : A.Arrow B) (k : Sh.Piece u.base U V) (p : S.pt) (x : V p) :
    (B.sectionEval V p x).comp (u.onSection k) =
    (u.app p).comp (A.sectionEval U _ (k.app p x)) :=
  Cx.Hom.ext fun _ _ => rfl
lemma eval_onSection_f (u : A.Arrow B) (k : Sh.Piece u.base U V) (p : S.pt) (x : V p) (i s) :
    (B.sectionEval V p x).f i ((u.onSection k).f i s) =
    (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i s) := rfl
lemma id_onSection :
    (id A).onSection (.id U) = .id _ := rfl
lemma comp_onSection {W : Sh R} {C : CxSh R}
    (v : B.Arrow C) (u : A.Arrow B) (k : Sh.Piece u.base U V) (l : Sh.Piece v.base V W) :
    (v.comp u).onSection (k.trans l) = (v.onSection l).comp (u.onSection k) := rfl
lemma onSection_congr {u u' : A.Arrow B} {k : Sh.Piece u.base U V}
    {k' : Sh.Piece u'.base U V} (h : u = u')
    (h' : ∀ p (e : u.base p = u'.base p) x, (e ▸ k.app p x) = k'.app p x) :
    u.onSection k = u'.onSection k' := by
  subst u'
  obtain rfl : k = k' := Sh.Piece.ext fun p x => h' p rfl x
  rfl
end Arrow
public def res (A : CxSh T) {U : Sh T} {V : Sh T} (i : V.Hom U) :
_root_.OAI.NumberTheory.Transcendence.Cx.Hom (A.sectionCx U) (A.sectionCx V):=
  (Arrow.id A).onSection (.ofHom i)
lemma res_comp (A : CxSh T) {U : Sh T} {V : Sh T} {W : Sh T}
    (i : V.Hom U) (j : W.Hom V) :
    A.res (i.comp j) = (A.res j).comp (A.res i) := rfl
lemma eval_res (A : CxSh T) {U : Sh T} {V : Sh T} (i : V.Hom U) (p : T.pt) (x : V p) (j s) :
    (A.sectionEval V p x).f j ((A.res i).f j s) =
    (A.sectionEval U p (i p x)).f j s := rfl
namespace Hom
variable {C : CxSh T}
public def onSection (f : A.Hom C) (U : Sh T) : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (A.sectionCx U) (C.sectionCx U):=
  f.arrow.onSection (.id _)
lemma id_onSection (U : Sh T) : (id A).onSection U = .id _ := rfl
lemma comp_onSection {D : CxSh T} (g : C.Hom D) (f : A.Hom C) (U : Sh T) :
    (g.comp f).onSection U = (g.onSection U).comp (f.onSection U) := rfl
lemma eval_onSection (f : A.Hom C) (U : Sh T) (p : T.pt) (x : U p) (j s) :
    (C.sectionEval U p x).f j ((f.onSection U).f j s) =
    (f.app p).f j ((A.sectionEval U p x).f j s) := rfl
end Hom
public abbrev globalCx (A : CxSh S) := A.sectionCx (Sh.const S Unit)
public def presheaf (A : CxSh S) : S.Objᵒᵖ ⥤ Cx where
  obj U := A.sectionCx (S.yon U.unop)
  map i := A.res (S.yonMap i.unop)
  map_id U := Cx.Hom.ext fun j s => section_ext fun p x => by
    change (A.sectionEval (S.yon U.unop) p (S.map (𝟙 _) p x)).f j s = _
    erw [S.map_id]
    rfl
  map_comp {U _ _} i k := Cx.Hom.ext fun j s => section_ext fun p x => by
    change (A.sectionEval (S.yon U.unop) p (S.map (k.unop ≫ i.unop) p x)).f j s = _
    erw [S.map_comp]
    rfl
public def const (S : Site) (X : Cx) : CxSh S where
  stalk _ := X
  sheets i := Sheets.const S (X.E i)
  additive _ := Sheets.const_additive S _
  d_map _ := Sheets.map_const S _
public def Arrow.const (f : Geom S T) {X : Cx} {Y : Cx} (u : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) :
    (CxSh.const T X).Arrow (CxSh.const S Y) where
  base := f
  app _ := u
  map i := by
    change (f.pullSheets (Sheets.const _ _)).Map (Sheets.const _ _) _
    rw [f.pull_const]
    exact Sheets.map_const S (u.f i)
end CxSh
end OAI.NumberTheory.Transcendence
theorem _root_.OAI.NumberTheory.Transcendence.Sh.Piece.ext_iff.{_w0,_w1,_w2,_w3} : ∀ {S : OAI.NumberTheory.Transcendence.Site.{_w0}} {T : OAI.NumberTheory.Transcendence.Site.{_w1}} {f : OAI.NumberTheory.Transcendence.Geom.{_w0, _w1} S T} {U : OAI.NumberTheory.Transcendence.Sh.{_w1, _w2} T} {V : OAI.NumberTheory.Transcendence.Sh.{_w0, _w3} S} {i j : OAI.NumberTheory.Transcendence.Sh.Piece.{_w0, _w1, _w2, _w3} f U V}, Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)} i j ↔ ∀ (p : OAI.NumberTheory.Transcendence.Site.pt.{_w0} S) (x : OAI.NumberTheory.Transcendence.Sh.carrier.{_w0, _w3} V p), Eq.{_w2 + 1} (OAI.NumberTheory.Transcendence.Sh.Piece.app.{_w0, _w1, _w2, _w3} i p x) (OAI.NumberTheory.Transcendence.Sh.Piece.app.{_w0, _w1, _w2, _w3} j p x) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Sh.Piece.ext; exact _h⟩
theorem _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ext_iff.{_w0,_w1,_w2} : ∀ {S : OAI.NumberTheory.Transcendence.Site.{_w0}} {A : OAI.NumberTheory.Transcendence.CxSh.{_w0, _w1} S} {B : OAI.NumberTheory.Transcendence.CxSh.{_w0, _w2} S} {f g : OAI.NumberTheory.Transcendence.CxSh.Hom.{_w0, _w1, _w2} A B}, Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w1 + 1)} f g ↔ ∀ (p : OAI.NumberTheory.Transcendence.Site.pt.{_w0} S), Eq.{max (_w2 + 1) (_w1 + 1)} (OAI.NumberTheory.Transcendence.CxSh.Hom.app.{_w0, _w1, _w2} f p) (OAI.NumberTheory.Transcendence.CxSh.Hom.app.{_w0, _w1, _w2} g p) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ext; exact _h⟩
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Topos.Diagram ===
section
section
open CategoryTheory
namespace OAI.NumberTheory.Transcendence
universe u v
public structure Sites (J : Type*) [Category* J] where
  obj : J → Site.{u}
  map {i j : J} (f : i ⟶ j) : Geom (obj i) (obj j)
  map_id (i) : map (𝟙 i) = .id _
  map_comp {i j k} (f : i ⟶ j) (g : j ⟶ k) :
    map (f ≫ g) = (map g).comp (map f)
variable {J I : Type*} [Category* J] [Category* I]
namespace Sites
@[simp] theorem _mtSimp_99.{_w0,_w1,_w2} : ∀ {J : Type _w2} [inst : CategoryTheory.Category.{_w1, _w2} J] (self : OAI.NumberTheory.Transcendence.Sites.{_w0, _w1, _w2} J) (i : J), Eq.{_w0 + 1} (OAI.NumberTheory.Transcendence.Sites.map.{_w0, _w1, _w2} self (CategoryTheory.CategoryStruct.id.{_w1, _w2} i)) (OAI.NumberTheory.Transcendence.Geom.id.{_w0} (OAI.NumberTheory.Transcendence.Sites.obj.{_w0, _w1, _w2} self i)) := @_root_.OAI.NumberTheory.Transcendence.Sites.map_id.{_w0,_w1,_w2}
public structure Map (S : Sites J) (T : Sites J) where
  app (i) : Geom (S.obj i) (T.obj i)
  naturality {i j} (f : i ⟶ j) :
    (T.map f).comp (app i) = (app j).comp (S.map f)
theorem _root_.OAI.NumberTheory.Transcendence.Sites.Map.ext.{_w0,_w1,_w2,_w3} : ∀ {J : Type _w1} {inst : CategoryTheory.Category.{_w0, _w1} J} {S : OAI.NumberTheory.Transcendence.Sites.{_w2, _w0, _w1} J} {T : OAI.NumberTheory.Transcendence.Sites.{_w3, _w0, _w1} J} {x y : OAI.NumberTheory.Transcendence.Sites.Map.{_w0, _w1, _w2, _w3} S T}, Eq.{max (max (_w1 + 1) (_w2 + 1)) (_w3 + 1)} (OAI.NumberTheory.Transcendence.Sites.Map.app.{_w0, _w1, _w2, _w3} x) (OAI.NumberTheory.Transcendence.Sites.Map.app.{_w0, _w1, _w2, _w3} y) → Eq.{max (max (_w1 + 1) (_w2 + 1)) (_w3 + 1)} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Sites.Map.ext_iff.{_w0,_w1,_w2,_w3} : ∀ {J : Type _w1} {inst : CategoryTheory.Category.{_w0, _w1} J} {S : OAI.NumberTheory.Transcendence.Sites.{_w2, _w0, _w1} J} {T : OAI.NumberTheory.Transcendence.Sites.{_w3, _w0, _w1} J} {x y : OAI.NumberTheory.Transcendence.Sites.Map.{_w0, _w1, _w2, _w3} S T}, Eq.{max (max (_w1 + 1) (_w2 + 1)) (_w3 + 1)} x y ↔ Eq.{max (max (_w1 + 1) (_w2 + 1)) (_w3 + 1)} (OAI.NumberTheory.Transcendence.Sites.Map.app.{_w0, _w1, _w2, _w3} x) (OAI.NumberTheory.Transcendence.Sites.Map.app.{_w0, _w1, _w2, _w3} y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Sites.Map.ext; exact _h⟩
variable {S : Sites J} {T : Sites J} {R : Sites J} {Q : Sites J}
namespace Map
public def id (S : Sites J) : S.Map S where
  app _ := .id _
  naturality _ := by simp
public def comp (β : T.Map R) (α : S.Map T) : S.Map R where
  app i := (β.app i).comp (α.app i)
  naturality f := by
    rw [← Geom.comp_assoc, β.naturality, Geom.comp_assoc, α.naturality, ← Geom.comp_assoc]
@[simp] lemma id_app (i) : (id S).app i = .id _ := rfl
@[simp] lemma comp_app (β : T.Map R) (α : S.Map T) (i) :
    (β.comp α).app i = (β.app i).comp (α.app i) := rfl
@[simp] lemma id_comp (α : S.Map T) : (id T).comp α = α := by apply ext; funext i; simp
@[simp] lemma comp_id (α : S.Map T) : α.comp (id S) = α := by apply ext; funext i; simp
lemma comp_assoc (γ : R.Map Q) (β : T.Map R) (α : S.Map T) :
    (γ.comp β).comp α = γ.comp (β.comp α) := by
  apply ext; funext i; exact Geom.comp_assoc ..
end Map
public abbrev pre (S : Sites J) (F : I ⥤ J) : Sites I where
  obj i := S.obj (F.obj i)
  map f := S.map (F.map f)
  map_id _ := by rw [F.map_id, S.map_id]
  map_comp _ _ := by rw [F.map_comp, S.map_comp]
lemma pre_obj (S : Sites J) (F : I ⥤ J) (i) : (S.pre F).obj i = S.obj (F.obj i) := rfl
lemma pre_map (S : Sites J) (F : I ⥤ J) {i j} (f : i ⟶ j) :
    (S.pre F).map f = S.map (F.map f) := rfl
public abbrev Map.pre (α : S.Map T) (F : I ⥤ J) : (S.pre F).Map (T.pre F) where
  app i := α.app (F.obj i)
  naturality f := α.naturality (F.map f)
lemma Map.pre_app (α : S.Map T) (F : I ⥤ J) (i) :
    (α.pre F).app i = α.app (F.obj i) := rfl
public def preMap (S : Sites J) {F G : I ⥤ J} (η : F ⟶ G) : (S.pre F).Map (S.pre G) where
  app i := S.map (η.app i)
  naturality f := by rw [pre_map, pre_map, ← S.map_comp, ← η.naturality, S.map_comp]
lemma preMap_app (S : Sites J) {F G : I ⥤ J} (η : F ⟶ G) (i) :
    (S.preMap η).app i = S.map (η.app i) := rfl
@[simp] lemma preMap_id (S : Sites J) (F : I ⥤ J) :
    S.preMap (𝟙 F) = .id _ := by apply Map.ext; funext i; exact S.map_id _
lemma preMap_comp (S : Sites J) {F G H : I ⥤ J} (η : F ⟶ G) (θ : G ⟶ H) :
    S.preMap (η ≫ θ) = (S.preMap θ).comp (S.preMap η) := by apply Map.ext; funext i; exact S.map_comp _ _
end Sites
open CxSh.Arrow (ofHom)
public structure Coeffs (S : Sites.{u} J) where
  obj (i : J) : CxSh.{u,v} (S.obj i)
  move {i j : J} (f : i ⟶ j) : ((S.map f).pullCx (obj j)).Hom (obj i)
  move_id (i : J) : ofHom _ (move (𝟙 i)) = .id _
  move_comp {i j k} (f : i ⟶ j) (g : j ⟶ k) :
    ofHom _ (move (f ≫ g)) = (ofHom _ (move f)).comp (ofHom _ (move g))
namespace Coeffs
variable {S : Sites J} {T : Sites J} {R : Sites J} {Q : Sites J}
public abbrev atPt (A : Coeffs S) {i j} (f : i ⟶ j) (p) :
_root_.OAI.NumberTheory.Transcendence.Cx.Hom ((A.obj j).stalk (S.map f p)) ((A.obj i).stalk p):=
  (A.move f).app p
public abbrev map (A : Coeffs S) {i j} (f : i ⟶ j) : (A.obj j).Arrow (A.obj i) where
  base := S.map f
  app := A.atPt f
  map := (A.move f).map
lemma map_base (A : Coeffs S) {i j} (f : i ⟶ j) :
    (A.map f).base = S.map f := rfl
lemma map_app (A : Coeffs S) {i j} (f : i ⟶ j) (p) :
    (A.map f).app p = A.atPt f p := rfl
@[simp] lemma map_id (A : Coeffs S) (i) : A.map (𝟙 i) = .id _ := A.move_id i
lemma map_comp (A : Coeffs S) {i j k} (f : i ⟶ j) (g : j ⟶ k) :
    A.map (f ≫ g) = (A.map f).comp (A.map g) :=
  A.move_comp ..
public structure Arrow (A : Coeffs S) (B : Coeffs T) where
  app (i : J) : (A.obj i).Arrow (B.obj i)
  naturality {i j : J} (f : i ⟶ j) :
    (B.map f).comp (app j) = (app i).comp (A.map f)
theorem _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.ext.{_w0,_w1,_w2,_w3,_w4,_w5} : ∀ {J : Type _w1} {inst : CategoryTheory.Category.{_w0, _w1} J} {S : OAI.NumberTheory.Transcendence.Sites.{_w2, _w0, _w1} J} {T : OAI.NumberTheory.Transcendence.Sites.{_w3, _w0, _w1} J} {A : OAI.NumberTheory.Transcendence.Coeffs.{_w2, _w4, _w0, _w1} S} {B : OAI.NumberTheory.Transcendence.Coeffs.{_w3, _w5, _w0, _w1} T} {x y : OAI.NumberTheory.Transcendence.Coeffs.Arrow.{_w0, _w1, _w2, _w3, _w4, _w5} A B}, Eq.{max (max (max (max (_w1 + 1) (_w2 + 1)) (_w3 + 1)) (_w4 + 1)) (_w5 + 1)} (OAI.NumberTheory.Transcendence.Coeffs.Arrow.app.{_w0, _w1, _w2, _w3, _w4, _w5} x) (OAI.NumberTheory.Transcendence.Coeffs.Arrow.app.{_w0, _w1, _w2, _w3, _w4, _w5} y) → Eq.{max (max (max (max (_w1 + 1) (_w2 + 1)) (_w3 + 1)) (_w4 + 1)) (_w5 + 1)} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.ext_iff.{_w0,_w1,_w2,_w3,_w4,_w5} : ∀ {J : Type _w1} {inst : CategoryTheory.Category.{_w0, _w1} J} {S : OAI.NumberTheory.Transcendence.Sites.{_w2, _w0, _w1} J} {T : OAI.NumberTheory.Transcendence.Sites.{_w3, _w0, _w1} J} {A : OAI.NumberTheory.Transcendence.Coeffs.{_w2, _w4, _w0, _w1} S} {B : OAI.NumberTheory.Transcendence.Coeffs.{_w3, _w5, _w0, _w1} T} {x y : OAI.NumberTheory.Transcendence.Coeffs.Arrow.{_w0, _w1, _w2, _w3, _w4, _w5} A B}, Eq.{max (max (max (max (_w1 + 1) (_w2 + 1)) (_w3 + 1)) (_w4 + 1)) (_w5 + 1)} x y ↔ Eq.{max (max (max (max (_w1 + 1) (_w2 + 1)) (_w3 + 1)) (_w4 + 1)) (_w5 + 1)} (OAI.NumberTheory.Transcendence.Coeffs.Arrow.app.{_w0, _w1, _w2, _w3, _w4, _w5} x) (OAI.NumberTheory.Transcendence.Coeffs.Arrow.app.{_w0, _w1, _w2, _w3, _w4, _w5} y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.ext; exact _h⟩
namespace Arrow
variable {A : Coeffs S} {B : Coeffs T} {C : Coeffs R} {D : Coeffs Q}
public def base (α : A.Arrow B) : T.Map S where
  app i := (α.app i).base
  naturality f := congrArg CxSh.Arrow.base (α.naturality f).symm
lemma base_app (α : A.Arrow B) (i) : α.base.app i = (α.app i).base := rfl
public def id (A : Coeffs S) : A.Arrow A where
  app i := .id _
  naturality _ := by simp
public def comp (β : B.Arrow C) (α : A.Arrow B) : A.Arrow C where
  app i := (β.app i).comp (α.app i)
  naturality f := by
    rw [← CxSh.Arrow.comp_assoc, β.naturality, CxSh.Arrow.comp_assoc, α.naturality,
      ← CxSh.Arrow.comp_assoc]
@[simp] lemma id_app (i) : (id A).app i = .id _ := rfl
@[simp] lemma comp_app (β : B.Arrow C) (α : A.Arrow B) (i) :
    (β.comp α).app i = (β.app i).comp (α.app i) := rfl
@[simp] lemma id_base : (id A).base = .id _ := rfl
@[simp] lemma comp_base (β : B.Arrow C) (α : A.Arrow B) :
    (β.comp α).base = α.base.comp β.base := rfl
@[simp] lemma id_comp (α : A.Arrow B) : (id B).comp α = α := by apply ext; funext i; simp
@[simp] lemma comp_id (α : A.Arrow B) : α.comp (id A) = α := by apply ext; funext i; simp
lemma comp_assoc (γ : C.Arrow D) (β : B.Arrow C) (α : A.Arrow B) :
    (γ.comp β).comp α = γ.comp (β.comp α) := by apply ext; funext i; exact CxSh.Arrow.comp_assoc ..
end Arrow
public structure Hom (A : Coeffs S) (B : Coeffs S) where
  app (i : J) : (A.obj i).Hom (B.obj i)
  commute {i j : J} (f : i ⟶ j) (p : (S.obj i).pt) :
    (B.atPt f p).comp ((app j).app (S.map f p)) =
      ((app i).app p).comp (A.atPt f p)
namespace Hom
variable {A : Coeffs S} {B : Coeffs S} {C : Coeffs S} {D : Coeffs S}
lemma app_injective : Function.Injective (app : A.Hom B → _) := by
  rintro ⟨⟩ ⟨⟩ e; cases e; rfl
lemma ext {α β : A.Hom B} (h : ∀ i, α.app i = β.app i) : α = β :=
  app_injective (funext h)
lemma naturality (α : A.Hom B) {i j : J} (f : i ⟶ j) :
    (B.map f).comp (α.app j).arrow = (α.app i).arrow.comp (A.map f) :=
  CxSh.Arrow.ext ((Geom.id_comp (S.map f)).trans (Geom.comp_id _).symm) fun p =>
    heq_of_eq (α.commute f p)
public def arrow (α : A.Hom B) : A.Arrow B where
  app i := (α.app i).arrow
  naturality f := α.naturality f
@[simp] lemma arrow_app (α : A.Hom B) (i) : α.arrow.app i = (α.app i).arrow := rfl
@[simp] lemma arrow_base (α : A.Hom B) : α.arrow.base = .id _ := rfl
public def id (A : Coeffs S) : A.Hom A where
  app _ := .id _
  commute _ _ := rfl
public def comp (β : B.Hom C) (α : A.Hom B) : A.Hom C where
  app i := (β.app i).comp (α.app i)
  commute f p := by
    rw [CxSh.Hom.comp_app, ← Cx.Hom.comp_assoc, β.commute,
      Cx.Hom.comp_assoc, α.commute]
    rfl
@[simp] lemma id_app (i) : (id A).app i = .id _ := rfl
@[simp] lemma comp_app (β : B.Hom C) (α : A.Hom B) (i) :
    (β.comp α).app i = (β.app i).comp (α.app i) := rfl
@[simp] lemma id_arrow : (id A).arrow = .id _ := rfl
@[simp] lemma comp_arrow (β : B.Hom C) (α : A.Hom B) :
    (β.comp α).arrow = β.arrow.comp α.arrow := by apply Arrow.ext; funext i; exact CxSh.Hom.comp_arrow ..
@[simp] lemma id_comp (α : A.Hom B) : (id B).comp α = α := rfl
@[simp] lemma comp_id (α : A.Hom B) : α.comp (id A) = α := rfl
lemma comp_assoc (γ : C.Hom D) (β : B.Hom C) (α : A.Hom B) :
    (γ.comp β).comp α = γ.comp (β.comp α) := rfl
lemma commute_apply (α : A.Hom B) {i j : J} (f : i ⟶ j) (p) (k : ℤ) (x) :
    (B.atPt f p).f k (((α.app j).app (S.map f p)).f k x) =
      ((α.app i).app p).f k ((A.atPt f p).f k x) :=
  congrArg (fun g => g.f k x) (α.commute f p)
public instance : Zero (A.Hom B) :=
  ⟨⟨0, fun _ _ => by simp⟩⟩
public instance : Add (A.Hom B) :=
  ⟨fun f g => ⟨f.app + g.app, fun _ _ => by apply Cx.Hom.ext; intro j x; simp [commute_apply]⟩⟩
public instance : Neg (A.Hom B) :=
  ⟨fun f => ⟨-f.app, fun _ _ => by apply Cx.Hom.ext; intro j x; simp [commute_apply]⟩⟩
public instance : Sub (A.Hom B) :=
  ⟨fun f g => ⟨f.app - g.app, fun _ _ => by apply Cx.Hom.ext; intro j x; simp [commute_apply]⟩⟩
public instance : SMul ℕ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ => by apply Cx.Hom.ext; intro j x; simp [commute_apply]⟩⟩
public instance : SMul ℤ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ => by apply Cx.Hom.ext; intro j x; simp [commute_apply]⟩⟩
public instance : AddCommGroup (A.Hom B) :=
  Function.Injective.addCommGroup app app_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
@[simp] lemma zero_app (i) : (0 : A.Hom B).app i = 0 := rfl
@[simp] lemma add_app (α β : A.Hom B) (i) : (α + β).app i = α.app i + β.app i := rfl
@[simp] lemma neg_app (α : A.Hom B) (i) : (-α).app i = -α.app i := rfl
@[simp] lemma sub_app (α β : A.Hom B) (i) : (α - β).app i = α.app i - β.app i := rfl
@[simp] lemma nsmul_app (n : ℕ) (α : A.Hom B) (i) : (n • α).app i = n • α.app i := rfl
@[simp] lemma zsmul_app (n : ℤ) (α : A.Hom B) (i) : (n • α).app i = n • α.app i := rfl
public def Qiso (α : A.Hom B) : Prop := ∀ i, (α.app i).Qiso
end Hom
public abbrev pre (A : Coeffs S) (F : I ⥤ J) : Coeffs (S.pre F) where
  obj i := A.obj (F.obj i)
  move f := A.move (F.map f)
  move_id i := by
    change A.map (F.map (𝟙 i)) = .id _
    rw [F.map_id, A.map_id]
  move_comp f g := by
    change A.map (F.map (f ≫ g)) = _
    rw [F.map_comp]; exact A.map_comp ..
lemma pre_obj (A : Coeffs S) (F : I ⥤ J) (i) : (A.pre F).obj i = A.obj (F.obj i) := rfl
lemma pre_map (A : Coeffs S) (F : I ⥤ J) {i j} (f : i ⟶ j) :
    (A.pre F).map f = A.map (F.map f) := rfl
public abbrev Arrow.pre {A : Coeffs S} {B : Coeffs T} (α : A.Arrow B) (F : I ⥤ J) :
    (A.pre F).Arrow (B.pre F) where
  app i := α.app (F.obj i)
  naturality f := α.naturality (F.map f)
lemma Arrow.pre_app {A : Coeffs S} {B : Coeffs T} (α : A.Arrow B) (F : I ⥤ J) (i) :
    (α.pre F).app i = α.app (F.obj i) := rfl
@[simp] lemma Arrow.pre_base {A : Coeffs S} {B : Coeffs T} (α : A.Arrow B) (F : I ⥤ J) :
    (α.pre F).base = α.base.pre F := rfl
public abbrev Hom.pre {A : Coeffs S} {B : Coeffs S} (α : A.Hom B) (F : I ⥤ J) :
    (A.pre F).Hom (B.pre F) where
  app i := α.app (F.obj i)
  commute f := α.commute (F.map f)
lemma Hom.pre_app {A : Coeffs S} {B : Coeffs S} (α : A.Hom B) (F : I ⥤ J) (i) :
    (α.pre F).app i = α.app (F.obj i) := rfl
@[simp] lemma Hom.pre_arrow {A : Coeffs S} {B : Coeffs S} (α : A.Hom B) (F : I ⥤ J) :
    (α.pre F).arrow = α.arrow.pre F := rfl
public def preMap (A : Coeffs S) {F G : I ⥤ J} (η : F ⟶ G) :
    (A.pre G).Arrow (A.pre F) where
  app i := A.map (η.app i)
  naturality f := by rw [pre_map, pre_map, ← A.map_comp, η.naturality, A.map_comp]
lemma preMap_app (A : Coeffs S) {F G : I ⥤ J} (η : F ⟶ G) (i) :
    (A.preMap η).app i = A.map (η.app i) := rfl
@[simp] lemma preMap_base (A : Coeffs S) {F G : I ⥤ J} (η : F ⟶ G) :
    (A.preMap η).base = S.preMap η := rfl
@[simp] lemma preMap_id (A : Coeffs S) (F : I ⥤ J) :
    A.preMap (𝟙 F) = .id _ := by apply Arrow.ext; funext i; exact A.map_id _
lemma preMap_comp (A : Coeffs S) {F G H : I ⥤ J} (η : F ⟶ G) (θ : G ⟶ H) :
    A.preMap (η ≫ θ) = (A.preMap η).comp (A.preMap θ) := by apply Arrow.ext; funext i; exact A.map_comp _ _
lemma Arrow.pre_naturality {A : Coeffs S} {B : Coeffs T} (α : A.Arrow B)
    {F G : I ⥤ J} (η : F ⟶ G) :
    (B.preMap η).comp (α.pre G) = (α.pre F).comp (A.preMap η) := by
  apply Arrow.ext; funext i; exact α.naturality _
public abbrev const (S : Sites J) (X : Cx) : Coeffs S where
  obj i := .const (S.obj i) X
  move f := (CxSh.Arrow.const (S.map f) (.id X)).hom
  move_id i := CxSh.Arrow.ext (S.map_id i) fun _ => .refl _
  move_comp f g := CxSh.Arrow.ext (S.map_comp f g) fun _ => .refl _
lemma const_obj (S : Sites J) (X : Cx) (i) :
    (const S X).obj i = .const (S.obj i) X := rfl
lemma const_map (S : Sites J) (X : Cx) {i j} (f : i ⟶ j) :
    (const S X).map f = .const (S.map f) (.id _) := rfl
public def Arrow.const (g : T.Map S) {X : Cx} {Y : Cx} (u : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) :
    (const S X).Arrow (const T Y) where
  app i := .const (g.app i) u
  naturality f := CxSh.Arrow.ext (g.naturality f).symm fun _ => .refl _
@[simp] lemma Arrow.const_base (g : T.Map S) {X : Cx} {Y : Cx} (u : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) :
    (Arrow.const g u).base = g := rfl
lemma Arrow.const_app (g : T.Map S) {X : Cx} {Y : Cx} (u : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i) :
    (Arrow.const g u).app i = .const (g.app i) u := rfl
@[simp] lemma Arrow.const_id (S : Sites J) (X : Cx) :
    Arrow.const (.id S) (.id X) = Arrow.id _ := rfl
lemma Arrow.const_comp (g : T.Map S) (h : R.Map T)
    {X : Cx} {Y : Cx} {Z : Cx} (u : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (v : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z)) :
    Arrow.const (g.comp h) (v.comp u) = (Arrow.const h v).comp (Arrow.const g u) := rfl
public def Hom.const (S : Sites J) {X : Cx} {Y : Cx} (u : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) :
    (const S X).Hom (const S Y) where
  app _ := ⟨fun _ => u, fun k => Sheets.map_const _ (u.f k)⟩
  commute _ _ := rfl
@[simp] lemma Hom.const_arrow (S : Sites J) {X : Cx} {Y : Cx} (u : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) :
    (Hom.const S u).arrow = Arrow.const (.id S) u := rfl
@[simp] lemma Hom.const_id (S : Sites J) (X : Cx) :
    Hom.const S (.id X) = Hom.id _ := rfl
lemma Hom.const_comp (S : Sites J) {X : Cx} {Y : Cx} {Z : Cx}
    (v : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z)) (u : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) :
    Hom.const S (v.comp u) = (Hom.const S v).comp (Hom.const S u) := rfl
end Coeffs
end OAI.NumberTheory.Transcendence
theorem _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.ext_iff.{_w0,_w1,_w2,_w3,_w4} : ∀ {J : Type _w1} [inst : CategoryTheory.Category.{_w0, _w1} J] {S : OAI.NumberTheory.Transcendence.Sites.{_w2, _w0, _w1} J} {A : OAI.NumberTheory.Transcendence.Coeffs.{_w2, _w3, _w0, _w1} S} {B : OAI.NumberTheory.Transcendence.Coeffs.{_w2, _w4, _w0, _w1} S} {α β : OAI.NumberTheory.Transcendence.Coeffs.Hom.{_w0, _w1, _w2, _w3, _w4} A B}, Eq.{max (max (max (_w1 + 1) (_w2 + 1)) (_w4 + 1)) (_w3 + 1)} α β ↔ ∀ (i : J), Eq.{max (max (_w2 + 1) (_w4 + 1)) (_w3 + 1)} (OAI.NumberTheory.Transcendence.Coeffs.Hom.app.{_w0, _w1, _w2, _w3, _w4} α i) (OAI.NumberTheory.Transcendence.Coeffs.Hom.app.{_w0, _w1, _w2, _w3, _w4} β i) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.ext; exact _h⟩
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Et.Map ===
section
section
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace OAI.NumberTheory.Transcendence
variable {X Y Z : Scheme.{0}}
public abbrev etSites : Sites Scheme.{0} where
  obj := EtSite
  map := OverSite.map _ _
  map_id _ := OverSite.map_id ..
  map_comp := OverSite.map_comp _ _
namespace EtSite
public abbrev map (f : X ⟶ Y) : Geom (EtSite X) (EtSite Y) := OverSite.map _ _ f
@[simp]
lemma map_id : map (𝟙 X) = Geom.id (EtSite X) :=
  etSites.map_id X
lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    map (f ≫ g) = (map g).comp (map f) :=
  etSites.map_comp f g
@[simp] lemma map_pt (f : X ⟶ Y) (x : X.GeomPt) : map f x = x.push f := rfl
end EtSite
lemma etSites_map (f : X ⟶ Y) : etSites.map f = EtSite.map f := rfl
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Et.Strict ===
section
section
open CategoryTheory Limits AlgebraicGeometry
open IsLocalRing
noncomputable section
namespace OAI.NumberTheory.Transcendence
variable {X Y Z : Scheme.{0}} {R : Type} [CommRing R]
lemma spMap_inj {S : Type} [CommRing S] : Function.Injective (Sp.map (A := R) (B := S)) :=
  Function.LeftInverse.injective (g := Sp.pre) Sp.pre_map
lemma isOpenImmersion_of_section (f : Y ⟶ X)
    [IsOpenImmersion (pullback.diagonal f)] (s : X ⟶ Y) (hs : s ≫ f = 𝟙 _) :
    IsOpenImmersion s := by
  let P : MorphismProperty Scheme.{0} := @IsOpenImmersion
  have : P.HasOfPostcompProperty P.diagonal :=
    (MorphismProperty.hasOfPostcompProperty_iff_le_diagonal ..).mpr le_rfl
  exact P.of_postcomp (W' := P.diagonal) s f (by rw [MorphismProperty.diagonal_iff]; unfold P; infer_instance)
    (by rw [hs]; exact P.id_mem _)
lemma section_rigidity (f : Y ⟶ X) (s : X ⟶ Y) [IsOpenImmersion s]
    (hs : s ≫ f = 𝟙 _) (g : Z ⟶ Y) (h : Set.range g ⊆ Set.range s) :
    (g ≫ f) ≫ s = g := by
  rw [← IsOpenImmersion.lift_fac s g h, Category.assoc _ _ f, hs, Category.comp_id]
public structure IsStrictCenter (a : X) : Prop where
  section_through : ∀ {Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] (y : Y), f y = a →
    ∃ s : X ⟶ Y, s ≫ f = 𝟙 _ ∧ s a = y
namespace IsStrictCenter
variable {a : X} (ha : IsStrictCenter a)
include ha
lemma isIso (f : Y ⟶ X) [IsOpenImmersion f] (h : a ∈ Set.range f) : IsIso f := by
  obtain ⟨y, h⟩ := h
  obtain ⟨s, hs, -⟩ := ha.section_through f y h
  exact ⟨s, (cancel_mono f).mp (by simp [hs]), hs⟩
lemma eq_top (U : X.Opens) (h : a ∈ U) : U = ⊤ := by
  have := ha.isIso U.ι ⟨⟨a, h⟩, rfl⟩
  apply top_unique
  intro x _
  obtain ⟨t, rfl⟩ := U.ι.surjective x
  exact t.property
lemma specializes (x : X) : x ⤳ a := by
  rw [specializes_iff_forall_open]
  intro s hs h
  change x ∈ (⟨s, hs⟩ : X.Opens)
  rw [ha.eq_top ⟨s, hs⟩ h]
  trivial
lemma isClosed : IsClosed ({a} : Set X) := by
  apply isClosed_of_closure_subset
  intro x hx
  exact ((ha.specializes x).antisymm (specializes_iff_mem_closure.mpr hx)).eq
lemma hom_ext {u v : X ⟶ Y} (f : Y ⟶ Z) [IsOpenImmersion (pullback.diagonal f)]
    (h : u ≫ f = v ≫ f) {T : Scheme.{0}} (p : T ⟶ X)
    (hp : a ∈ Set.range p) (h' : p ≫ u = p ≫ v) :
    u = v := by
  obtain ⟨t, ht⟩ := hp
  have := OverPoint.isOpenImmersion_equalizer f h
  have := ha.isIso (equalizer.ι u v)
    ⟨equalizer.lift p h' t, by rw [← Scheme.Hom.comp_apply, equalizer.lift_ι, ht]⟩
  exact (cancel_epi _).mp (equalizer.condition u v)
lemma eq_of_center {u v : X ⟶ Y} (f : Y ⟶ X) [IsOpenImmersion (pullback.diagonal f)]
    (hu : u ≫ f = 𝟙 _) (hv : v ≫ f = 𝟙 _) (h : u a = v a) :
    u = v := by
  have := isOpenImmersion_of_section f v hv
  have H := ha.eq_top (u ⁻¹ᵁ v.opensRange) ⟨a, h.symm⟩
  have w : Set.range u ⊆ Set.range v := by
    rintro _ ⟨x, rfl⟩
    change x ∈ u ⁻¹ᵁ v.opensRange
    rw [H]
    trivial
  simpa [hu] using (section_rigidity f v hv u w).symm
variable {K : Type} [Field K]
lemma section_with (f : Y ⟶ X) [Etale f] (p : Sp K ⟶ Y) (hp : f (p default) = a) :
    ∃ s : X ⟶ Y, s ≫ f = 𝟙 _ ∧ (p ≫ f) ≫ s = p := by
  obtain ⟨s, h₁, h₂⟩ := ha.section_through f _ hp
  have := isOpenImmersion_of_section f s h₁
  refine ⟨s, h₁, section_rigidity f s h₁ p ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [Subsingleton.elim t default]
  exact ⟨a, h₂⟩
lemma exists_lift (f : Y ⟶ Z) [Etale f] (g : X ⟶ Z)
    (p : Sp K ⟶ Y) (q : Sp K ⟶ X) (hq : q default = a)
    (h : p ≫ f = q ≫ g) :
    ∃ l : X ⟶ Y, l ≫ f = g ∧ q ≫ l = p := by
  let t := pullback.lift p q h
  have ht : t ≫ pullback.snd f g = q := pullback.lift_snd ..
  obtain ⟨s, h₁, h₂⟩ := ha.section_with (pullback.snd f g) t
    (by rw [← Scheme.Hom.comp_apply, ht, hq])
  refine ⟨s ≫ pullback.fst _ _, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, h₁, Category.id_comp]
  · rw [← Category.assoc, ← ht, h₂]
    exact pullback.lift_fst ..
lemma of_iso (e : X ⟶ Y) [IsIso e] : IsStrictCenter (e a) := by
  constructor
  intro Z f _ z hz
  obtain ⟨s, h₁, h₂⟩ := ha.section_through (f ≫ inv e) z
    (by rw [Scheme.Hom.comp_apply, hz, ← Scheme.Hom.comp_apply, IsIso.hom_inv_id]; rfl)
  refine ⟨inv e ≫ s, ?_, ?_⟩
  · apply (cancel_mono (inv e)).mp
    simp [h₁]
  · rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id_assoc, h₂]
end IsStrictCenter
namespace Hensel
variable [HenselianLocalRing R]
open IsLocalRing
lemma affine_smooth_section {A : Type} [CommRing A]
    (f : Sp A ⟶ Sp R) [Smooth f]
    (p : Sp (ResidueField R) ⟶ Sp A) (h : p ≫ f = Sp.map (residue R)) :
    ∃ s : Sp R ⟶ Sp A, s ≫ f = 𝟙 _ ∧ Sp.map (residue R) ≫ s = p := by
  obtain ⟨f, rfl⟩ : ∃ f', Sp.map f' = f := ⟨_, Sp.map_pre _⟩
  obtain ⟨p, rfl⟩ : ∃ p', Sp.map p' = p := ⟨_, Sp.map_pre _⟩
  let := f.toAlgebra
  have : Algebra.Smooth R A :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mp (show Smooth (Sp.map f) from inferInstance)
  rw [← Sp.map_comp] at h
  obtain ⟨g, hg⟩ := smooth_lift (R := R) (A := R)
    { p with commutes' := DFunLike.congr_fun (spMap_inj h) }
  refine ⟨Sp.map g.toRingHom, ?_, ?_⟩
  · rw [← Sp.map_comp, ← Sp.map_id]
    exact congrArg _ (RingHom.ext g.commutes)
  · rw [← Sp.map_comp]
    exact congrArg _ (RingHom.ext hg)
lemma smooth_section (f : X ⟶ Sp R) [Smooth f]
    (p : Sp (ResidueField R) ⟶ X) (h : p ≫ f = Sp.map (residue R)) :
    ∃ s : Sp R ⟶ X, s ≫ f = 𝟙 _ ∧ Sp.map (residue R) ≫ s = p := by
  obtain ⟨A, j, _, hj, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (x := p default) (U := ⊤) trivial
  have w : Set.range p ⊆ Set.range j := by
    rintro _ ⟨t, rfl⟩
    rwa [Subsingleton.elim t default]
  obtain ⟨s, hs₁, hs₂⟩ := affine_smooth_section (j ≫ f) (IsOpenImmersion.lift j p w)
    (by rw [IsOpenImmersion.lift_fac_assoc, h])
  exact ⟨s ≫ j, by rw [Category.assoc, hs₁], by
    rw [← Category.assoc, hs₂, IsOpenImmersion.lift_fac]⟩
lemma exists_lift (f : X ⟶ Y) [Smooth f] (g : Sp R ⟶ Y)
    (p : Sp (ResidueField R) ⟶ X)
    (h : p ≫ f = Sp.map (residue R) ≫ g) :
    ∃ l : Sp R ⟶ X, l ≫ f = g ∧ Sp.map (residue R) ≫ l = p := by
  obtain ⟨s, h₁, h₂⟩ := smooth_section (pullback.snd f g) (pullback.lift _ _ h)
    (pullback.lift_snd ..)
  exact ⟨s ≫ pullback.fst _ _, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, h₁, Category.id_comp], by
    rw [← Category.assoc, h₂, pullback.lift_fst]⟩
end Hensel
lemma spMap_field_closed [IsLocalRing R] {K : Type} [Field K] (f : R →+* K)
    [IsLocalHom f] (x : Sp K) :
    Sp.map f x = closedPoint R := by
  rw [Subsingleton.elim x (closedPoint K)]
  exact comap_closedPoint f
lemma isStrictCenter_closedPoint (R : Type) [CommRing R] [StrictHenselian R] :
    IsStrictCenter (X := Sp R) (closedPoint R) where
  section_through f _ y hy := by
    obtain ⟨p, hp₁, hp₂⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f (Sp.map (residue R)) y
      (hy.trans (spMap_field_closed ..).symm)
    obtain ⟨s, h₁, h₂⟩ := Hensel.smooth_section f p hp₁
    exact ⟨s, h₁, by rw [← h₂, Scheme.Hom.comp_apply, spMap_field_closed] at hp₂; exact hp₂⟩
lemma isStrictCenter_field {K : Type} [Field K] [IsSepClosed K] (a : Sp K) :
    IsStrictCenter a := by
  rw [Subsingleton.elim a (closedPoint K)]
  exact isStrictCenter_closedPoint _
open Polynomial
open scoped Polynomial
namespace StrictHenselian
lemma of_lift_simple [IsLocalRing R] {K : Type*} [Field K] [IsSepClosed K]
    (v : R →+* K) [IsLocalHom v]
    (h : ∀ p : R[X], p.Monic → ∀ a : K, p.eval₂ v a = 0 →
      p.derivative.eval₂ v a ≠ 0 → ∃ r : R, p.IsRoot r ∧ v r = a) :
    StrictHenselian R := by
  let f := ResidueField.lift v
  have he : f.comp (residue R) = v := by ext; simp [f]
  have he₁ (p : R[X]) (a : ResidueField R) : p.eval₂ v (f a) = f (aeval a p) := by
    rw [← he, aeval_def, ResidueField.algebraMap_eq]
    rw [← eval₂_map, eval₂_at_apply, Polynomial.eval_map]
  have : HenselianLocalRing R := by
    apply ((HenselianLocalRing.TFAE R).out 0 1 rfl rfl).mpr
    intro p hp a ha ha'
    obtain ⟨r, hr, hr'⟩ := h p hp (f a) (by rw [he₁, ha, map_zero])
      (by rw [he₁, _root_.map_ne_zero]; exact ha')
    exact ⟨r, hr, f.injective ((DFunLike.congr_fun he r).trans hr')⟩
  refine ⟨IsSepClosed.of_exists_root _ fun p hm hi hs => ?_⟩
  obtain ⟨a, ha⟩ := IsSepClosed.exists_eval₂_eq_zero f p hi.degree_pos.ne' hs
  have ha' : p.derivative.eval₂ f a ≠ 0 := by
    have := IsCoprime.map hs (eval₂RingHom f a)
    change IsCoprime (p.eval₂ f a) (p.derivative.eval₂ f a) at this
    intro h0; simp [ha, h0] at this
  obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic
    (f := residue R) (p.lifts_iff_coeff_lifts.mpr (fun _ => residue_surjective _)) hm
  rw [derivative_map] at ha'
  rw [eval₂_map, he] at ha ha'
  obtain ⟨r, hr, -⟩ := h q hq a ha ha'
  exact ⟨residue R r, by rw [Polynomial.eval_map, eval₂_at_apply, hr, map_zero]⟩
end StrictHenselian
namespace Hensel
variable {A : Type} [CommRing A] {K : Type} [Field K]
public def EtaleLifting (i : A →+* R) (v : R →+* K) : Prop :=
  ∀ {B : Type} [CommRing B] (f : A →+* B), RingHom.Etale f →
    ∀ g : B →+* K, g.comp f = v.comp i →
      ∃ u : B →+* R, u.comp f = i ∧ v.comp u = g
namespace EtaleLifting
variable {i : A →+* R} {v : R →+* K} (h : EtaleLifting i v)
lemma of_scheme
    (h : ∀ {Y : Scheme.{0}} (f : Y ⟶ Sp A) [Etale f]
      (g : Sp K ⟶ Y), g ≫ f = Sp.map v ≫ Sp.map i →
        ∃ u : Sp R ⟶ Y, u ≫ f = Sp.map i ∧ Sp.map v ≫ u = g) :
    EtaleLifting i v := by
  intro B _ f hf g he
  have : Etale (Sp.map f) := HasRingHomProperty.Spec_iff.mpr hf
  obtain ⟨u, h₁, h₂⟩ := h (Sp.map f) (Sp.map g)
    (by rw [← Sp.map_comp, he, Sp.map_comp])
  exact ⟨Sp.pre u, spMap_inj (by rw [Sp.map_comp, Sp.map_pre, h₁]),
    spMap_inj (by rw [Sp.map_comp, Sp.map_pre, h₂])⟩
include h
lemma isUnit (a : A) (ha : IsUnit (v (i a))) : IsUnit (i a) := by
  obtain ⟨u, hu, -⟩ := h (algebraMap A (Localization.Away a))
    (RingHom.etale_algebraMap.mpr inferInstance)
    (IsLocalization.Away.lift a (g := v.comp i) ha) (by ext; simp)
  rw [← hu]
  exact (IsLocalization.Away.algebraMap_isUnit a).map u
lemma lift_simple (p : A[X]) (hp : p.Monic) (a : K)
    (ha : p.eval₂ (v.comp i) a = 0)
    (ha' : p.derivative.eval₂ (v.comp i) a ≠ 0) :
    ∃ r : R, (p.map i).IsRoot r ∧ v r = a := by
  let P : StandardEtalePair A := ⟨p, hp, derivative p, 1, 0, 1, by simp⟩
  let := (v.comp i).toAlgebra
  let g := P.lift a ⟨ha, isUnit_iff_ne_zero.mpr ha'⟩
  obtain ⟨u, h₁, h₂⟩ := h (algebraMap A P.Ring)
    (RingHom.etale_algebraMap.mpr inferInstance) g.toRingHom
    (RingHom.ext g.commutes)
  refine ⟨u P.X, ?_, (DFunLike.congr_fun h₂ _).trans (P.lift_X ..)⟩
  let := i.toAlgebra
  let f : P.Ring →ₐ[A] R := { u with commutes' := DFunLike.congr_fun h₁ }
  rw [Polynomial.IsRoot, Polynomial.eval_map]
  exact (P.hasMap_X.map f).1
end EtaleLifting
end Hensel
lemma isLocalRing_of_local {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing S]
    (f : R →+* S) [IsLocalHom f] : IsLocalRing R := by
  have := f.domain_nontrivial
  apply of_isUnit_or_isUnit_of_isUnit_add
  intro x y h
  rw [← isUnit_map_iff f, ← isUnit_map_iff f y]
  exact isUnit_or_isUnit_of_isUnit_add (by rw [← map_add]; exact h.map f)
lemma StrictHenselian.of_approx {K : Type} [Field K] [IsSepClosed K]
    (v : R →+* K)
    (h : ∀ s : Set R, s.Finite →
      ∃ (A : Type) (_ : CommRing A) (i : A →+* R),
        Hensel.EtaleLifting i v ∧ s ⊆ Set.range i) :
    IsLocalHom v ∧ StrictHenselian R := by
  have : IsLocalHom v := by
    constructor
    intro x
    obtain ⟨A, _, i, hi, hx⟩ := h _ (Set.finite_singleton x)
    obtain ⟨a, rfl⟩ := hx (Set.mem_singleton x)
    exact hi.isUnit a
  have := isLocalRing_of_local v
  refine ⟨inferInstance, of_lift_simple v ?_⟩
  intro p hp a ha ha'
  obtain ⟨A, _, i, hi, hr⟩ := h _ (p.support.finite_toSet.image p.coeff)
  have hl : p ∈ lifts i := by
    apply p.lifts_iff_coeff_lifts.mpr
    intro n
    by_cases hn : p.coeff n = 0
    · exact ⟨0, (map_zero i).trans hn.symm⟩
    · exact hr ⟨n, mem_support_iff.mpr hn, rfl⟩
  obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl hp
  rw [derivative_map] at ha'
  rw [eval₂_map] at ha ha'
  exact hi.lift_simple q hq a ha ha'
lemma strict_of_center {a : Sp R} (ha : IsStrictCenter a) :
    StrictHenselian R := by
  obtain ⟨x, rfl⟩ := OverPoint.center_surjective a
  apply (StrictHenselian.of_approx (Sp.pre x.hom) ?_).2
  intro s _
  refine ⟨R, inferInstance, RingHom.id _, Hensel.EtaleLifting.of_scheme ?_, fun r _ => ⟨r, rfl⟩⟩
  intro Y f _ g hg
  exact ha.exists_lift _ _ _ _ (by rw [Sp.map_pre]; rfl) hg
lemma IsStrictCenter.unique {a b : X} (ha : IsStrictCenter a) (hb : IsStrictCenter b) :
    a = b :=
  ((hb.specializes a).antisymm (ha.specializes b)).eq
theorem isStrictCenter_iff (a : X) :
    IsStrictCenter a ↔ ∃ (R : Type) (_ : CommRing R) (_ : StrictHenselian R)
      (e : Sp R ≅ X), e.hom (closedPoint R) = a := by
  constructor
  · intro ha
    obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (x := a) (U := ⊤) trivial
    have := ha.isIso j hj
    have := strict_of_center (ha.of_iso (inv j))
    exact ⟨R, _, this, asIso j,
      ((isStrictCenter_closedPoint R).of_iso j).unique ha⟩
  · rintro ⟨R, _, _, e, rfl⟩
    exact (isStrictCenter_closedPoint R).of_iso e.hom
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Et.Basis ===
section
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace OAI.NumberTheory.Transcendence.OverPoint
variable {X Y : Scheme.{0}}
public structure AffineBasis (x : X.GeomPt) where
  Idx : Type
  [order : Preorder Idx]
  [directed : IsDirectedOrder Idx]
  [nonempty : Nonempty Idx]
  ring : Idx → Type
  [cr : ∀ i, CommRing (ring i)]
  map (i : Idx) : Sp (ring i) ⟶ X
  [et : ∀ i, Etale (map i)]
  pt (i : Idx) : x.Lift (map i)
  trans {i j : Idx} (h : i ≤ j) : Sp (ring j) ⟶ Sp (ring i)
  trans_id (i : Idx) : trans (le_refl i) = 𝟙 _
  trans_comp {i j k : Idx} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    trans h₂ ≫ trans h₁ = trans (h₁.trans h₂)
  trans_map {i j : Idx} (h : i ≤ j) : trans h ≫ map i = map j
  pt_trans {i j : Idx} (h : i ≤ j) : (pt j).hom ≫ trans h = (pt i).hom
  dominates (i : Idx) {Y : Scheme.{0}} (f : Y ⟶ Sp (ring i)) [Etale f]
    (t : (pt i).up.Lift f) :
    ∃ j, ∃ h : i ≤ j, ∃ g : Sp (ring j) ⟶ Y, g ≫ f = trans h ∧ (pt j).hom ≫ g = t.hom
namespace AffineBasis
variable {x : X.GeomPt}
public instance (B : AffineBasis x) : Preorder B.Idx := B.order
public instance (B : AffineBasis x) : IsDirectedOrder B.Idx := B.directed
public instance (B : AffineBasis x) : Nonempty B.Idx := B.nonempty
public instance (B : AffineBasis x) (i : B.Idx) : CommRing (B.ring i) := B.cr i
public instance (B : AffineBasis x) (i : B.Idx) : Etale (B.map i) := B.et i
@[simp] theorem trans_id_simp (B : AffineBasis x) (i : B.Idx) : B.trans (le_refl i) = 𝟙 (Sp (B.ring i)) := B.trans_id i
@[simp] theorem trans_comp_simp (B : AffineBasis x) {i j k : B.Idx} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    B.trans h₂ ≫ B.trans h₁ = B.trans (h₁.trans h₂) := B.trans_comp h₁ h₂
@[simp] theorem trans_comp_assoc (B : AffineBasis x) {i j k : B.Idx} (h₁ : i ≤ j) (h₂ : j ≤ k) {Z : Scheme.{0}} (h : Sp (B.ring i) ⟶ Z) :
    B.trans h₂ ≫ B.trans h₁ ≫ h = B.trans (h₁.trans h₂) ≫ h := by rw [← Category.assoc, B.trans_comp]
@[simp] theorem trans_map_simp (B : AffineBasis x) {i j : B.Idx} (h : i ≤ j) : B.trans h ≫ B.map i = B.map j := B.trans_map h
@[simp] theorem trans_map_assoc (B : AffineBasis x) {i j : B.Idx} (h : i ≤ j) {Z : Scheme.{0}} (f : X ⟶ Z) :
    B.trans h ≫ B.map i ≫ f = B.map j ≫ f := by rw [← Category.assoc, B.trans_map]
@[simp] theorem pt_trans_simp (B : AffineBasis x) {i j : B.Idx} (h : i ≤ j) : (B.pt j).hom ≫ B.trans h = (B.pt i).hom := B.pt_trans h
@[simp] theorem pt_trans_assoc (B : AffineBasis x) {i j : B.Idx} (h : i ≤ j) {Z : Scheme.{0}} (f : Sp (B.ring i) ⟶ Z) :
    (B.pt j).hom ≫ B.trans h ≫ f = (B.pt i).hom ≫ f := by rw [← Category.assoc, B.pt_trans]
variable {x : X.GeomPt} (B : x.AffineBasis)
lemma exists_factor {f : Y ⟶ X} [Etale f] (t : x.Lift f) :
    ∃ i, ∃ g : Sp (B.ring i) ⟶ Y, g ≫ f = B.map i ∧ (B.pt i).hom ≫ g = t.hom := by
  obtain ⟨i⟩ := B.nonempty
  let p := pullback.lift (B.pt i).hom t.hom ((B.pt i).fac.trans t.fac.symm)
  obtain ⟨j, h, g, hg₁, hg₂⟩ := B.dominates i (pullback.fst (B.map i) f)
    ⟨p, pullback.lift_fst ..⟩
  change _ = p at hg₂
  refine ⟨j, g ≫ pullback.snd _ _, ?_, ?_⟩
  · rw [Category.assoc, ← pullback.condition, ← Category.assoc, hg₁, trans_map]
  · rw [← Category.assoc, hg₂]; exact pullback.lift_snd ..
end AffineBasis
public structure SmallAtlas (X : Scheme.{0}) where
  Idx : Type
  ring : Idx → Type
  [cr : ∀ i, CommRing (ring i)]
  map (i : Idx) : Sp (ring i) ⟶ X
  [et : ∀ i, Etale (map i)]
  covers {Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] (y : Y) :
    ∃ i, ∃ g : Sp (ring i) ⟶ Y, IsOpenImmersion g ∧ g ≫ f = map i ∧ y ∈ Set.range g
public instance _mtInst_60 : {X : AlgebraicGeometry.Scheme.{0}} → (self : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X) → (i : self.Idx) → CommRing.{0} (self.ring i) := @_root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.cr
public instance _mtInst_61 : ∀ {X : AlgebraicGeometry.Scheme.{0}} (self : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X) (i : self.Idx), AlgebraicGeometry.Etale.{0} (self.map i) := @_root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.et
public instance : Nonempty (SmallAtlas X) := by
  let e := equivSmallModel.{0} X.AffineEtale
  let R (i) := (e.inverse.obj i).left.unop
  refine ⟨{
    Idx := SmallModel.{0} X.AffineEtale
    ring := fun i => R i
    map := fun i => (e.inverse.obj i).hom
    et := fun i => (e.inverse.obj i).prop
    covers := ?_
  }⟩
  intro Y f _ y
  obtain ⟨A, g, hg, ⟨a, ha⟩, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (x := y) (U := ⊤) trivial
  let U := Scheme.AffineEtale.mk (g ≫ f)
  let i := e.functor.obj U
  let h := (Scheme.AffineEtale.Spec X ⋙ Scheme.Etale.forget X).mapIso (e.unitIso.app U).symm
  let l : Sp (R i) ⟶ Spec A := h.hom.left
  have : IsIso l := ((CategoryTheory.Over.forget X).mapIso h).isIso_hom
  refine ⟨i, l ≫ g, inferInstance, ?_, ?_⟩
  · rw [Category.assoc]
    exact Over.w h.hom
  · obtain ⟨b, hb⟩ := l.surjective a
    exact ⟨b, show g (l b) = _ by rw [hb, ha]⟩
namespace SmallAtlas
variable (A : SmallAtlas X) (x : X.GeomPt)
public structure Nbhd where
  i : A.Idx
  pt : x.Lift (A.map i)
namespace Nbhd
variable {A x}
public abbrev sp (N : A.Nbhd x) := Sp (A.ring N.i)
public abbrev map (N : A.Nbhd x) : N.sp ⟶ X := A.map N.i
public structure Hom (M N : A.Nbhd x) where
  left : M.sp ⟶ N.sp
  w : left ≫ N.map = M.map
  fac : M.pt.hom ≫ left = N.pt.hom
theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.ext : ∀ {X : AlgebraicGeometry.Scheme.{0}} {A : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} {x_1 y : M.Hom N}, Eq.{1} x_1.left y.left → Eq.{1} x_1 y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.ext_iff : ∀ {X : AlgebraicGeometry.Scheme.{0}} {A : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} {x_1 y : M.Hom N}, Eq.{1} x_1 y ↔ Eq.{1} x_1.left y.left := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.ext; exact _h⟩
@[simp] theorem _mtSimp_62 : ∀ {X : AlgebraicGeometry.Scheme.{0}} {A : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} (self : M.Hom N), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} self.left N.map) M.map := @_root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.w
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.w_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} {A : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} (self : M.Hom N) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} X Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} self.left (CategoryTheory.CategoryStruct.comp.{0, 1} N.map h)) (CategoryTheory.CategoryStruct.comp.{0, 1} M.map h) := by intros; simp only [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.w, CategoryTheory.Category.id_comp]
@[simp] theorem _mtSimp_63 : ∀ {X : AlgebraicGeometry.Scheme.{0}} {A : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} (self : M.Hom N), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{1} M.pt) self.left) (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{1} N.pt) := @_root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.fac
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.fac_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} {A : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} (self : M.Hom N) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} N.sp Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{1} M.pt) (CategoryTheory.CategoryStruct.comp.{0, 1} self.left h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{1} N.pt) h) := by intros; simp only [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.fac, CategoryTheory.Category.id_comp]
public instance : SmallCategory (A.Nbhd x) where
  Hom := Hom
  id M := ⟨𝟙 _, Category.id_comp _, Category.comp_id _⟩
  comp f g := ⟨f.left ≫ g.left, by simp, by simp⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc ..)
variable (A)
private lemma factor {f : Y ⟶ X} [Etale f] (t : x.Lift f) :
    ∃ N : A.Nbhd x, ∃ g : N.sp ⟶ Y, g ≫ f = N.map ∧ N.pt.hom ≫ g = t.hom := by
  obtain ⟨i, g, hg, h, ht⟩ := A.covers f t.up.center
  obtain ⟨s⟩ := (t.up.nonempty_lift_iff g).mpr ht
  exact ⟨⟨i, s.hom, by rw [← h, s.fac_assoc]; exact t.fac⟩, g, h, s.fac⟩
variable {A}
private lemma factor' (N : A.Nbhd x) {f : Y ⟶ N.sp} [Etale f] (t : N.pt.up.Lift f) :
    ∃ M : A.Nbhd x, ∃ u : M ⟶ N, ∃ g : M.sp ⟶ Y,
      g ≫ f = u.left ∧ M.pt.hom ≫ g = t.hom := by
  obtain ⟨M, g, h₁, h₂⟩ := factor A (x := x) (f := f ≫ N.map)
    ⟨t.hom, by rw [t.fac_assoc]; exact N.pt.fac⟩
  change _ = t.hom at h₂
  refine ⟨M, ⟨g ≫ f, by rwa [Category.assoc], ?_⟩, g, rfl, h₂⟩
  rw [← Category.assoc, h₂]; exact t.fac
public instance : IsCofiltered (A.Nbhd x) where
  nonempty := by
    obtain ⟨N, -⟩ := factor A (x := x) (f := 𝟙 X) ⟨x.hom, Category.comp_id _⟩
    exact ⟨N⟩
  cone_objs M N := by
    let p := pullback.lift M.pt.hom N.pt.hom (M.pt.fac.trans N.pt.fac.symm)
    obtain ⟨T, u, g, h₁, h₂⟩ := factor' M (f := pullback.fst M.map N.map)
      ⟨p, pullback.lift_fst ..⟩
    change _ = p at h₂
    refine ⟨T, u, ⟨g ≫ pullback.snd _ _, ?_, ?_⟩, trivial⟩
    · rw [Category.assoc, ← pullback.condition, ← Category.assoc, h₁, u.w]
    · rw [← Category.assoc, h₂]; exact pullback.lift_snd ..
  cone_maps {M N} u v := by
    have := isOpenImmersion_equalizer N.map (u.w.trans v.w.symm)
    obtain ⟨t⟩ := (M.pt.up.nonempty_lift_equalizer u.left v.left).mpr
      ((push_eq_iff ..).mpr (u.fac.trans v.fac.symm))
    obtain ⟨T, a, g, h, -⟩ := factor' M t
    refine ⟨T, a, Hom.ext ?_⟩
    change a.left ≫ u.left = a.left ≫ v.left
    rw [← h, Category.assoc, Category.assoc, equalizer.condition]
private lemma factors_initial {C D : Type} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) [IsCofiltered C] [F.Initial] {d : D} {c : C} (f : d ⟶ F.obj c) :
    ∃ k, ∃ u : k ⟶ c, ∃ v : F.obj k ⟶ d, v ≫ f = F.map u := by
  obtain ⟨a, ⟨g⟩⟩ := (F.initial_iff_of_isCofiltered.mp inferInstance).1 d
  obtain ⟨b, p, q, -⟩ := IsCofilteredOrEmpty.cone_objs a c
  obtain ⟨k, t, ht⟩ := Functor.Initial.exists_eq F (F.map p ≫ g ≫ f) (F.map q)
  exact ⟨k, t ≫ q, F.map t ≫ F.map p ≫ g, by rw [Category.assoc, Category.assoc, ht, F.map_comp]⟩
open Opposite
variable (A x) in
include A in
private theorem basis_exists : Nonempty (AffineBasis x) := by
  obtain ⟨I, _, _, _, G, _⟩ := IsFiltered.exists_directed (A.Nbhd x)ᵒᵖ
  let F := G.leftOp
  have : F.Initial := by unfold F; infer_instance
  refine ⟨{
    Idx := I
    ring := fun i => A.ring (F.obj (op i)).i
    map := fun i => (F.obj (op i)).map
    pt := fun i => (F.obj (op i)).pt
    trans := fun h => (F.map (homOfLE h).op).left
    trans_id := fun i => congrArg Hom.left (F.map_id _)
    trans_comp := ?_
    trans_map := fun _ => Hom.w _
    pt_trans := fun _ => Hom.fac _
    dominates := ?_
  }⟩
  · intro i j k h₁ h₂
    exact congrArg Hom.left (F.map_comp (homOfLE h₂).op (homOfLE h₁).op).symm
  · intro i Y f _ t
    obtain ⟨M, u, g, h₁, h₂⟩ := factor' (F.obj (op i)) t
    obtain ⟨k, p, q, h⟩ := factors_initial F u
    refine ⟨k.unop, leOfHom p.unop, q.left ≫ g, ?_, ?_⟩
    · rw [Category.assoc, h₁]
      exact congrArg Hom.left h
    · rw [q.fac_assoc, h₂]
end Nbhd
end SmallAtlas
public instance (x : X.GeomPt) : Nonempty (AffineBasis x) :=
  SmallAtlas.Nbhd.basis_exists (Classical.ofNonempty : SmallAtlas X) x
public def basis (x : X.GeomPt) : AffineBasis x := Classical.ofNonempty
end OAI.NumberTheory.Transcendence.OverPoint
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global ===
section
section
noncomputable section
open CategoryTheory
namespace AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}}
variable {A B R S : Type u} [CommRing A] [CommRing B] [CommRing R] [CommRing S]
lemma Scheme.Hom.comp_appTop_apply (f : X ⟶ Y) (g : Y ⟶ Z) (z : Γ(Z, ⊤)) :
    (f ≫ g).appTop z = f.appTop (g.appTop z) := rfl
lemma Scheme.Hom.id_appTop_apply (x : Γ(X, ⊤)) :
    (𝟙 X :).appTop x = x := rfl
namespace Sp
@[simp] lemma appTop_map_global (f : R →+* S) (r : R) :
    (map f).appTop (global r) = global (f r) :=
  ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)).symm r
@[simp] lemma global_symm_appTop_map (f : R →+* S) (x : Γ(Sp R, ⊤)) :
    global.symm ((map f).appTop x) = f (global.symm x) :=
  ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)) x
public def adj : (X ⟶ Sp R) ≃ (R →+* Γ(X, ⊤)) :=
  (ΓSpec.adjunction.homEquiv X (.op (.of R))).symm.trans <|
    (opEquiv _ (.op (CommRingCat.of R))).trans <|
      ConcreteCategory.homEquiv (X := CommRingCat.of R) (Y := Γ(X, ⊤))
lemma adj_apply (f : X ⟶ Sp R) (r : R) : adj f r = f.appTop (global r) := rfl
lemma adj_symm_eq (f : R →+* Γ(X, ⊤)) :
    adj.symm f = X.toSpecΓ ≫ map f := rfl
@[simp] lemma adj_id (r : R) : adj (𝟙 (Sp R)) r = global r := rfl
@[simp] lemma adj_symm_appTop (f : R →+* Γ(X, ⊤)) (r : R) :
    (adj.symm f).appTop (global r) = f r := by
  rw [← adj_apply, Equiv.apply_symm_apply]
@[simp] lemma adj_map (f : R →+* S) (r : R) :
    adj (map f) r = global (f r) := by
  rw [adj_apply, appTop_map_global]
lemma adj_comp (f : X ⟶ Y) (g : Y ⟶ Sp R) (r : R) :
    adj (f ≫ g) r = f.appTop (adj g r) := rfl
@[simp] lemma adj_comp_map (f : X ⟶ Sp S) (g : R →+* S) (r : R) :
    adj (f ≫ map g) r = adj f (g r) := by
  rw [adj_comp, adj_map, adj_apply]
@[simp] lemma adj_toSpecΓ :
    adj (R := Γ(X, ⊤)) X.toSpecΓ = RingHom.id _ := by
  apply adj.symm.injective
  rw [Equiv.symm_apply_apply, adj_symm_eq, map_id]
  exact (Category.comp_id X.toSpecΓ).symm
lemma adj_pre (f : Sp S ⟶ Sp R) (r : R) :
    adj f r = global (pre f r) := by
  rw [← adj_map, map_pre]
end Sp
namespace Scheme.pt
public def evalΓ (x : X.pt A) : Γ(X, ⊤) →+* A :=
  Sp.global.symm.toRingHom.comp x.hom.appTop.hom
lemma evalΓ_def (x : X.pt A) (s : Γ(X, ⊤)) :
    x.evalΓ s = Sp.global.symm (x.hom.appTop s) := rfl
lemma global_evalΓ (x : X.pt A) (s : Γ(X, ⊤)) :
    Sp.global (x.evalΓ s) = x.hom.appTop s :=
  Sp.global.apply_symm_apply _
@[simp] lemma evalΓ_map (x : X.pt A) (f : A →+* B) (s : Γ(X, ⊤)) :
    (x.map f).evalΓ s = f (x.evalΓ s) :=
  Sp.global_symm_appTop_map f (x.hom.appTop s)
lemma evalΓ_pt (f : X ⟶ Y) (x : X.pt A) (s : Γ(Y, ⊤)) :
    (f.pt x).evalΓ s = x.evalΓ (f.appTop s) := rfl
@[simp] lemma evalΓ_global (x : (Sp R).pt A) (r : R) :
    x.evalΓ (Sp.global r) = x.toRingHom r := by
  rw [evalΓ_def, ← Sp.adj_apply, Sp.adj_pre, RingEquiv.symm_apply_apply]
  rfl
@[simp] lemma evalΓ_adj (x : X.pt A) (f : X ⟶ Sp R) (r : R) :
    x.evalΓ (Sp.adj f r) = (f.pt x).toRingHom r := by
  rw [Sp.adj_apply, ← evalΓ_pt, evalΓ_global]
@[simp] lemma toRingHom_pt_toSpecΓ (x : X.pt A) :
    toRingHom (R := Γ(X, ⊤)) (X.toSpecΓ.pt x) = x.evalΓ := by
  ext s
  rw [← evalΓ_adj, Sp.adj_toSpecΓ, RingHom.id_apply]
variable [IsLocalRing A]
@[simp] lemma evalΓ_ptOs (x : X) (s : Γ(X, ⊤)) :
    (X.ptOs x).evalΓ s = X.germOs ⊤ x trivial s := by
  rw [← toRingHom_pt_toSpecΓ]
  exact (Hom.spCoord_apply (R := Γ(X, ⊤)) X.toSpecΓ s x).symm.trans
    (Hom.spCoord_toSpecΓ s x)
lemma evalOs'_germOs_top (x : X.pt A) (y : X) (h : x.support = y) (s : Γ(X, ⊤)) :
    x.evalOs' y h (X.germOs ⊤ y trivial s) = x.evalΓ s := by
  rw [← evalΓ_ptOs, ← evalΓ_map, ptOs_map_evalOs']
lemma evalOs_germOs_top (x : X.pt A) (s : Γ(X, ⊤)) :
    x.evalOs (X.germOs ⊤ _ trivial s) = x.evalΓ s :=
  x.evalOs'_germOs_top _ rfl _
lemma eval_rawOf_top (x : X.pt A) (s : Γ(X, ⊤)) :
    x.eval (X.rawOf ⊤ s) = x.evalΓ s := by
  rw [eval_def, X.rawOf_apply s trivial, evalOs_germOs_top]
lemma support_basicOpen_iff_evalΓ (x : X.pt A) (s : Γ(X, ⊤)) :
    x.support ∈ X.basicOpen s ↔ IsUnit (x.evalΓ s) := by
  rw [← x.evalOs_germOs_top, isUnit_map_iff]
  exact X.mem_basicOpen_top _ _
end Scheme.pt
lemma Scheme.Hom.germOs_adj (f : X ⟶ Sp R) (r : R) (x : X) :
    X.germOs ⊤ x trivial (Sp.adj f r) = f.spCoord r x := by
  rw [← pt.evalΓ_ptOs, pt.evalΓ_adj, spCoord_apply]
lemma Scheme.Hom.rawOf_adj (f : X ⟶ Sp R) (r : R) :
    X.rawOf ⊤ (Sp.adj f r) = f.spCoord r := by
  funext x
  rw [X.rawOf_apply (Sp.adj f r) trivial, germOs_adj]
lemma Scheme.ext_evalΓ_local {s t : Γ(X, ⊤)}
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A] (x : X.pt A),
      x.evalΓ s = x.evalΓ t) : s = t := by
  apply X.germOs_ext
  intro x _
  rw [← Scheme.pt.evalΓ_ptOs, h, Scheme.pt.evalΓ_ptOs]
namespace Scheme.Hom
public def unitMap (f : X ⟶ Y) : (Γ(Y, ⊤))ˣ →* (Γ(X, ⊤))ˣ :=
  Units.map f.appTop.hom.toMonoidHom
@[simp] lemma val_unitMap (f : X ⟶ Y) (u : (Γ(Y, ⊤))ˣ) :
    ↑(f.unitMap u) = f.appTop ↑u := rfl
@[simp] lemma id_unitMap (u : (Γ(X, ⊤))ˣ) :
    (𝟙 X :).unitMap u = u := rfl
@[simp] lemma comp_unitMap (f : X ⟶ Y) (g : Y ⟶ Z) (u : (Γ(Z, ⊤))ˣ) :
    (f ≫ g).unitMap u = f.unitMap (g.unitMap u) := rfl
end Scheme.Hom
namespace Scheme.pt
public def evalUnit (x : X.pt A) : (Γ(X, ⊤))ˣ →* Aˣ :=
  Units.map x.evalΓ.toMonoidHom
@[simp] lemma val_evalUnit (x : X.pt A) (u : (Γ(X, ⊤))ˣ) :
    (x.evalUnit u : A) = x.evalΓ ↑u := rfl
@[simp] lemma evalUnit_map (x : X.pt A) (f : A →+* B) (u : (Γ(X, ⊤))ˣ) :
    (x.map f).evalUnit u = Units.map f.toMonoidHom (x.evalUnit u) :=
  Units.ext (evalΓ_map x f ↑u)
lemma evalUnit_pt (f : X ⟶ Y) (x : X.pt A) (u : (Γ(Y, ⊤))ˣ) :
    (f.pt x).evalUnit u = x.evalUnit (f.unitMap u) := rfl
end Scheme.pt
end AlgebraicGeometry
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Et.Loc ===
section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence.OverPoint
variable {X Y Z : Scheme.{0}} (x : X.GeomPt)
section
public abbrev Idx := x.basis.Idx
public abbrev stage (i : x.Idx) : X.EtChart := .of (x.basis.map i)
public def stageMap (i j : x.Idx) (h : i ≤ j) : x.basis.ring i →+* x.basis.ring j :=
  Sp.pre (x.basis.trans h)
@[simp] lemma spMap_stageMap {i j : x.Idx} (h : i ≤ j) :
    Sp.map (x.stageMap i j h) = x.basis.trans h := Sp.map_pre _
lemma stageMap_id (i : x.Idx) :
    x.stageMap i i le_rfl = RingHom.id _ :=
  spMap_inj (by simp)
lemma stageMap_comp {i j k : x.Idx} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    (x.stageMap _ _ h₂).comp (x.stageMap _ _ h₁) = x.stageMap _ _ (h₁.trans h₂) :=
  spMap_inj (by simp [Sp.map_comp])
end
private instance : DirectedSystem x.basis.ring (fun _ _ h => x.stageMap _ _ h) where
  map_self := fun _ => DFunLike.congr_fun (x.stageMap_id _)
  map_map _ _ _ h₁ h₂ := DFunLike.congr_fun (x.stageMap_comp h₁ h₂)
public def locRing : CommRingCat.{0} := CommRingCat.of (DirectLimit x.basis.ring x.stageMap)
section
public def O : Type := x.locRing
public instance : CommRing x.O := inferInstanceAs (CommRing x.locRing)
public abbrev loc := Sp x.O
end
public def ofStage (i : x.Idx) : x.basis.ring i →+* x.O :=
  DirectLimit.Ring.of _ x.stageMap i
section
@[simp] lemma ofStage_stageMap {i j : x.Idx} (h : i ≤ j) (a : x.basis.ring i) :
    x.ofStage j (x.stageMap _ _ h a) = x.ofStage i a :=
  (DirectLimit.eq_of_le (f := x.stageMap) ⟨i, a⟩ j h).symm
lemma exists_ofStage (a : x.O) : ∃ i, ∃ b, x.ofStage i b = a := by
  refine DirectLimit.induction x.stageMap ?_ a
  exact fun i b => ⟨i, b, rfl⟩
lemma ofStage_eq {i : x.Idx} {a b : x.basis.ring i}
    (h : x.ofStage i a = x.ofStage i b) :
    ∃ j, ∃ e : i ≤ j, x.stageMap _ _ e a = x.stageMap _ _ e b := by
  obtain ⟨j, e, _, h⟩ := Quotient.exact h
  exact ⟨j, e, h⟩
lemma desc_exists {R : Type*} [CommRing R]
    (f : ∀ i, x.basis.ring i →+* R)
    (h : ∀ i j (e : i ≤ j) a, f j (x.stageMap _ _ e a) = f i a) :
    ∃ g : x.O →+* R, ∀ i a, g (x.ofStage i a) = f i a :=
  ⟨DirectLimit.Ring.lift _ _ _ f h, DirectLimit.Ring.lift_of _ f h⟩
public def proj (i : x.Idx) : x.loc ⟶ Sp (x.basis.ring i) :=
  Sp.map (x.ofStage i)
@[simp]
lemma proj_trans {i j : x.Idx} (h : i ≤ j) :
    x.proj j ≫ x.basis.trans h = x.proj i := by
  rw [← x.spMap_stageMap]
  unfold proj
  rw [← Sp.map_comp]
  exact congrArg _ (RingHom.ext (x.ofStage_stageMap h))
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.proj_trans_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) {i j : OAI.NumberTheory.Transcendence.OverPoint.Idx x} (h : LE.le.{0} i j) {Z : AlgebraicGeometry.Scheme.{0}} (h_1 : Quiver.Hom.{0, 1} (AlgebraicGeometry.Sp.{0} ((OAI.NumberTheory.Transcendence.OverPoint.basis x).ring i)) Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.proj x j) (CategoryTheory.CategoryStruct.comp.{0, 1} ((OAI.NumberTheory.Transcendence.OverPoint.basis x).trans h) h_1)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.proj x i) h_1) := by intros; simp only [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverPoint.proj_trans, CategoryTheory.Category.id_comp]
lemma cone_exists (p : ∀ i, Y ⟶ Sp (x.basis.ring i))
    (h : ∀ i j (e : i ≤ j), p j ≫ x.basis.trans e = p i) :
    ∃ f : Y ⟶ x.loc, ∀ i, f ≫ x.proj i = p i := by
  obtain ⟨f, hf⟩ := x.desc_exists (fun i => Sp.adj (p i)) (by
    intro i j e a
    rw [← Sp.adj_comp_map, x.spMap_stageMap, h])
  refine ⟨Sp.adj.symm f, fun i => Sp.adj.injective (RingHom.ext fun a => ?_)⟩
  rw [proj, Sp.adj_comp_map, Equiv.apply_symm_apply, hf]
lemma proj_ext {f g : Y ⟶ x.loc} (h : ∀ i, f ≫ x.proj i = g ≫ x.proj i) : f = g := by
  refine Sp.adj.injective (RingHom.ext fun a => ?_)
  obtain ⟨i, b, rfl⟩ := x.exists_ofStage a
  unfold proj at h
  rw [← Sp.adj_comp_map, h, Sp.adj_comp_map]
public def locMap : x.loc ⟶ X :=
  let i : x.Idx := Classical.ofNonempty
  x.proj i ≫ x.basis.map i
@[simp]
lemma proj_map (i : x.Idx) :
    x.proj i ≫ x.basis.map i = x.locMap := by
  let j : x.Idx := Classical.ofNonempty
  obtain ⟨k, e, e'⟩ := exists_ge_ge i j
  change _ = x.proj j ≫ x.basis.map j
  rw [← x.proj_trans e, Category.assoc, x.basis.trans_map,
    ← x.proj_trans e', Category.assoc, x.basis.trans_map]
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.proj_map_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (i : OAI.NumberTheory.Transcendence.OverPoint.Idx x) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} X Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.proj x i) (CategoryTheory.CategoryStruct.comp.{0, 1} ((OAI.NumberTheory.Transcendence.OverPoint.basis x).map i) h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.locMap x) h) := by intros; simp only [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverPoint.proj_map, CategoryTheory.Category.id_comp]
lemma val_exists :
    ∃ v : x.O →+* x.Ω, ∀ i, Sp.map v ≫ x.proj i = (x.basis.pt i).hom := by
  obtain ⟨p, hp⟩ := x.cone_exists (fun i => (x.basis.pt i).hom)
    (fun _ _ e => x.basis.pt_trans e)
  exact ⟨Sp.pre p, by simpa⟩
public def val : x.O →+* x.Ω := x.val_exists.choose
lemma val_proj (i : x.Idx) : Sp.map x.val ≫ x.proj i = (x.basis.pt i).hom :=
  x.val_exists.choose_spec i
lemma val_locMap : Sp.map x.val ≫ x.locMap = x.hom := by
  rw [← x.proj_map Classical.ofNonempty, ← Category.assoc, x.val_proj, Lift.fac]
public def locLift : x.Lift x.locMap := ⟨Sp.map x.val, x.val_locMap⟩
public abbrev locPt : x.loc.GeomPt := x.locLift.up
lemma locPt_hom : x.locPt.hom = Sp.map x.val := rfl
@[simp] lemma push_locPt : x.locPt.push x.locMap = x := x.locLift.push_up
@[simp]
lemma locPt_locMap : x.locPt.hom ≫ x.locMap = x.hom := x.val_locMap
@[simp]
lemma locPt_locMap_assoc {Z : Scheme.{0}} (h : X ⟶ Z) : x.locPt.hom ≫ x.locMap ≫ h = x.hom ≫ h := by rw [← Category.assoc, x.locPt_locMap]
@[simp]
lemma locPt_proj (i : x.Idx) : x.locPt.hom ≫ x.proj i = (x.basis.pt i).hom := x.val_proj i
@[simp]
lemma locPt_proj_assoc (i : x.Idx) {Z : Scheme.{0}} (h : Sp (x.basis.ring i) ⟶ Z) : x.locPt.hom ≫ x.proj i ≫ h = (x.basis.pt i).hom ≫ h := by rw [← Category.assoc, x.locPt_proj]
lemma ofStage_lifting (i : x.Idx) :
    Hensel.EtaleLifting (x.ofStage i) x.val := by
  apply Hensel.EtaleLifting.of_scheme
  intro Y f _ p hp
  change _ = Sp.map x.val ≫ x.proj i at hp
  rw [x.val_proj] at hp
  obtain ⟨j, e, g, h₁, h₂⟩ := x.basis.dominates i f ⟨p, hp⟩
  exact ⟨x.proj j ≫ g, by rw [Category.assoc, h₁, x.proj_trans]; rfl, by
    rw [← Category.assoc, x.val_proj]; exact h₂⟩
private lemma strict_aux : IsLocalHom x.val ∧ StrictHenselian x.O := by
  apply StrictHenselian.of_approx
  intro s hs
  choose i b h using x.exists_ofStage
  obtain ⟨j, hj⟩ := (hs.image i).bddAbove
  refine ⟨_, _, x.ofStage j, x.ofStage_lifting j, fun a ha => ?_⟩
  exact ⟨_, (x.ofStage_stageMap (hj (Set.mem_image_of_mem i ha)) (b a)).trans (h a)⟩
public instance : StrictHenselian x.O := x.strict_aux.2
public instance : IsLocalHom x.val := x.strict_aux.1
@[simp] lemma center_locPt : x.locPt.center = IsLocalRing.closedPoint x.O :=
  spMap_field_closed x.val _
lemma strict_loc : IsStrictCenter x.locPt.center := by
  rw [x.center_locPt]
  exact isStrictCenter_closedPoint _
end
end OAI.NumberTheory.Transcendence.OverPoint
section
namespace OAI.NumberTheory.Transcendence
variable {X Y Z T : Scheme.{0}} {K : Type} [Field K]
public class StrictUniqueLift (f : X ⟶ Y) : Prop where
  existsLift {K : Type} [Field K] {T : Scheme.{0}} (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) (g : T ⟶ Y) (a : Sp K ⟶ X)
    (w : a ≫ f = p ≫ g) :
    ∃ l : T ⟶ X, l ≫ f = g ∧ p ≫ l = a
  homExt {K : Type} [Field K] {T : Scheme.{0}} (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) {u v : T ⟶ X}
    (w : u ≫ f = v ≫ f) (e : p ≫ u = p ≫ v) : u = v
namespace StrictUniqueLift
lemma exists_lift (f : X ⟶ Y) [StrictUniqueLift f] (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) (g : T ⟶ Y) (a : Sp K ⟶ X)
    (w : a ≫ f = p ≫ g) :
    ∃ l : T ⟶ X, l ≫ f = g ∧ p ≫ l = a := existsLift p h g a w
lemma ext (f : X ⟶ Y) [StrictUniqueLift f] (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) {u v : T ⟶ X}
    (w : u ≫ f = v ≫ f) (e : p ≫ u = p ≫ v) : u = v := homExt p h w e
public instance (f : X ⟶ Y) [Etale f] : StrictUniqueLift f where
  existsLift p h g a w := h.exists_lift f g a p rfl w
  homExt p h _ _ w e := h.hom_ext _ w p ⟨_, rfl⟩ e
public instance comp (f : X ⟶ Y) (g : Y ⟶ Z) [StrictUniqueLift f] [StrictUniqueLift g] :
    StrictUniqueLift (f ≫ g) where
  existsLift p h k a w := by
    obtain ⟨b, hb, h'⟩ := exists_lift g p h k (a ≫ f) (by rwa [Category.assoc])
    obtain ⟨l, hl, h''⟩ := exists_lift f p h b a h'.symm
    exact ⟨l, by rw [← Category.assoc, hl, hb], h''⟩
  homExt p h u v w e := by
    apply ext f p h _ e
    apply ext g p h
    · simpa
    · rw [← Category.assoc, ← Category.assoc, e]
lemma of_comp (f : X ⟶ Y) (g : Y ⟶ Z) [StrictUniqueLift g]
    [StrictUniqueLift (f ≫ g)] : StrictUniqueLift f where
  existsLift p h k a w := by
    obtain ⟨l, hl, e⟩ := exists_lift (f ≫ g) p h (k ≫ g) a
      (by rw [← Category.assoc, w, Category.assoc])
    exact ⟨l, ext g p h (by rwa [Category.assoc])
      (by rw [← Category.assoc, e, w]), e⟩
  homExt p h _ _ w e := ext (f ≫ g) p h
    (by rw [← Category.assoc, ← Category.assoc, w]) e
lemma base_change {S : Scheme.{0}} {i : X ⟶ Y} {j : X ⟶ Z}
    {f : Y ⟶ S} {g : Z ⟶ S} (H : IsPullback i j f g) [StrictUniqueLift f] :
    StrictUniqueLift j where
  existsLift p h k a w := by
    obtain ⟨b, hb, e⟩ := exists_lift f p h (k ≫ g) (a ≫ i)
      (by rw [Category.assoc, H.w, ← Category.assoc, w, Category.assoc])
    obtain ⟨l, h₁, h₂⟩ := H.exists_lift b k hb
    exact ⟨l, h₂, H.hom_ext (by rw [Category.assoc, h₁, e])
      (by rw [Category.assoc, h₂, w])⟩
  homExt p h _ _ w e := H.hom_ext (ext f p h
    (by rw [Category.assoc, Category.assoc, H.w, ← Category.assoc, w, Category.assoc])
    (by rw [← Category.assoc, ← Category.assoc, e])) w
end StrictUniqueLift
namespace OverPoint
variable (x : X.GeomPt)
public instance : StrictUniqueLift x.locMap where
  existsLift p h g a w := by
    choose u h₁ h₂ using fun i =>
      StrictUniqueLift.exists_lift (x.basis.map i) p h g (a ≫ x.proj i) (by simp [w])
    obtain ⟨l, hl⟩ := x.cone_exists u (by
      intro i j e
      apply StrictUniqueLift.ext (x.basis.map i) p h
      · simp [h₁]
      · rw [← Category.assoc, h₂, Category.assoc, x.proj_trans, h₂])
    exact ⟨l, by rw [← x.proj_map Classical.ofNonempty, ← Category.assoc, hl, h₁],
      x.proj_ext (by simp [hl, h₂])⟩
  homExt p h _ _ w e := x.proj_ext fun i =>
    StrictUniqueLift.ext (x.basis.map i) p h (by simp [w])
      (by rw [← Category.assoc, ← Category.assoc, e])
lemma factor_loc (p : Sp K ⟶ T) (h : IsStrictCenter (p default))
    (g : T ⟶ X) (m : Sp K ⟶ Sp x.Ω) (w : m ≫ x.hom = p ≫ g) :
    ∃ l : T ⟶ x.loc, l ≫ x.locMap = g ∧ p ≫ l = m ≫ x.locPt.hom :=
  StrictUniqueLift.exists_lift _ p h g _ (by simp [w])
lemma loc_ext (p : Sp K ⟶ T) (h : IsStrictCenter (p default))
    {u v : T ⟶ x.loc} (w : u ≫ x.locMap = v ≫ x.locMap) (e : p ≫ u = p ≫ v) :
    u = v := StrictUniqueLift.ext _ p h w e
lemma locMap_isIso (h : IsStrictCenter x.center) : IsIso x.locMap := by
  obtain ⟨s, h₁, h₂⟩ := StrictUniqueLift.exists_lift x.locMap x.hom h (𝟙 X)
    x.locPt.hom (by simp)
  refine ⟨s, x.loc_ext x.locPt.hom x.strict_loc (by simp [h₁]) ?_, h₁⟩
  rw [← Category.assoc, x.locPt_locMap, h₂, Category.comp_id]
lemma ext_loc (f : Y ⟶ Z) [StrictUniqueLift f] {u v : x.loc ⟶ Y}
    (w : u ≫ f = v ≫ f) (e : x.locPt.hom ≫ u = x.locPt.hom ≫ v) :
    u = v := StrictUniqueLift.ext _ x.locPt.hom x.strict_loc w e
namespace Lift
variable {x} {f : Y ⟶ X} [StrictUniqueLift f] (t : x.Lift f)
lemma span_exists : ∃ l : x.loc ⟶ Y, l ≫ f = x.locMap ∧ x.locPt.hom ≫ l = t.hom :=
  StrictUniqueLift.exists_lift _ _ x.strict_loc _ _ (by simp)
public def span : x.loc ⟶ Y := t.span_exists.choose
@[simp] lemma span_fac : t.span ≫ f = x.locMap :=
  t.span_exists.choose_spec.1
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.span_fac_assoc : ∀ {X Y : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} {f : Quiver.Hom.{0, 1} Y X} [inst : OAI.NumberTheory.Transcendence.StrictUniqueLift f] (t : OAI.NumberTheory.Transcendence.OverPoint.Lift.{1} x f) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} X Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} t.span (CategoryTheory.CategoryStruct.comp.{0, 1} f h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.locMap x) h) := by intros; simp only [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.span_fac, CategoryTheory.Category.id_comp]
@[simp] lemma locPt_span : x.locPt.hom ≫ t.span = t.hom :=
  t.span_exists.choose_spec.2
@[simp] lemma locPt_span_assoc {Z : Scheme.{0}} (h : Y ⟶ Z) : x.locPt.hom ≫ t.span ≫ h = t.hom ≫ h := by rw [← Category.assoc, t.locPt_span]
lemma eq_span (u : x.loc ⟶ Y) (w : u ≫ f = x.locMap)
    (e : x.locPt.hom ≫ u = t.hom) : u = t.span :=
  x.ext_loc f (by rw [w, span_fac]) (by rw [e, locPt_span])
lemma span_post (g : Y ⟶ Z) {f' : Z ⟶ X} [StrictUniqueLift f'] (w : g ≫ f' = f) :
    (t.post g w).span = t.span ≫ g := by
  symm
  exact eq_span _ _ (by simp [w]) (by rw [← Category.assoc, t.locPt_span]; rfl)
theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.span_post_assoc : ∀ {X Y Z : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} {f : Quiver.Hom.{0, 1} Y X} [inst : OAI.NumberTheory.Transcendence.StrictUniqueLift f] (t : OAI.NumberTheory.Transcendence.OverPoint.Lift.{1} x f) (g : Quiver.Hom.{0, 1} Y Z) {f' : Quiver.Hom.{0, 1} Z X} [inst_1 : OAI.NumberTheory.Transcendence.StrictUniqueLift f'] (w : Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} g f') f) {Z_1 : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} Z Z_1), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.post.{1} t g w).span h) (CategoryTheory.CategoryStruct.comp.{0, 1} t.span (CategoryTheory.CategoryStruct.comp.{0, 1} g h)) := by intros; simp only [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.span_post, CategoryTheory.Category.id_comp]
lemma span_eq_span {t' : x.Lift f} : t.span = t'.span ↔ t = t' :=
  ⟨fun h => Lift.ext (by rw [← t.locPt_span, h, t'.locPt_span]), congrArg _⟩
public instance : StrictUniqueLift t.span := by
  have : StrictUniqueLift (t.span ≫ f) := by rw [span_fac]; infer_instance
  exact StrictUniqueLift.of_comp t.span f
end Lift
@[simp]
lemma span_res {U V : X.EtChart} (t : x.Lift U.hom) (i : U ⟶ V) :
    (t.res i).span = t.span ≫ i.left := t.span_post i.left i.w
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.span_res_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) {U V : X.EtChart} (t : OAI.NumberTheory.Transcendence.OverPoint.Lift.{1} x (OAI.NumberTheory.Transcendence.OverChart.hom.{1} U)) (i : Quiver.Hom.{0, 1} U V) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} (OAI.NumberTheory.Transcendence.OverChart.left.{1} V) Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.res.{1} t i).span h) (CategoryTheory.CategoryStruct.comp.{0, 1} t.span (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverChart.Hom.left.{1} i) h)) := by intros; simp only [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverPoint.span_res, CategoryTheory.Category.id_comp]
@[simp] lemma span_proj (i : x.Idx) : (x.basis.pt i).span = x.proj i :=
  (Lift.eq_span _ _ (x.proj_map _) (x.locPt_proj _)).symm
@[simp] lemma span_locLift : x.locLift.span = 𝟙 _ :=
  (Lift.eq_span _ _ (Category.id_comp _) (Category.comp_id _)).symm
variable (f : X ⟶ Y)
lemma mapLoc_exists : ∃ l : x.loc ⟶ (x.push f).loc,
    l ≫ (x.push f).locMap = x.locMap ≫ f ∧
    x.locPt.hom ≫ l = (x.push f).locPt.hom :=
  StrictUniqueLift.exists_lift _ _ x.strict_loc _ _ (by simp)
public def mapLoc : x.loc ⟶ (x.push f).loc := (x.mapLoc_exists f).choose
@[simp]
lemma mapLoc_locMap :
    x.mapLoc f ≫ (x.push f).locMap = x.locMap ≫ f :=
  (x.mapLoc_exists f).choose_spec.1
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.mapLoc_locMap_assoc : ∀ {X Y : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (f : Quiver.Hom.{0, 1} X Y) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} Y Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.mapLoc x f) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.push.{1} x f).locMap h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.locMap x) (CategoryTheory.CategoryStruct.comp.{0, 1} f h)) := by intros; simp only [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverPoint.mapLoc_locMap, CategoryTheory.Category.id_comp]
@[simp]
lemma locPt_mapLoc :
    x.locPt.hom ≫ x.mapLoc f = (x.push f).locPt.hom :=
  (x.mapLoc_exists f).choose_spec.2
@[simp]
lemma locPt_mapLoc_assoc {Z : Scheme.{0}} (h : (x.push f).loc ⟶ Z) :
    x.locPt.hom ≫ x.mapLoc f ≫ h = (x.push f).locPt.hom ≫ h := by rw [← Category.assoc, x.locPt_mapLoc]
@[simp] lemma push_mapLoc :
    x.locPt.push (x.mapLoc f) = (x.push f).locPt :=
  congrArg (OverPoint.mk _) (x.locPt_mapLoc f)
public def mapLocTo (y : Y.GeomPt) (h : x.push f = y) : x.loc ⟶ y.loc :=
  h ▸ x.mapLoc f
@[simp]
lemma mapLocTo_locMap (y : Y.GeomPt) (h : x.push f = y) :
    x.mapLocTo f y h ≫ y.locMap = x.locMap ≫ f := by
  subst y; exact mapLoc_locMap ..
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.mapLocTo_locMap_assoc : ∀ {X Y : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (f : Quiver.Hom.{0, 1} X Y) (y : Y.GeomPt) (h : Eq.{2} (OAI.NumberTheory.Transcendence.OverPoint.push.{1} x f) y) {Z : AlgebraicGeometry.Scheme.{0}} (h_1 : Quiver.Hom.{0, 1} Y Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.mapLocTo x f y h) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.locMap y) h_1)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.locMap x) (CategoryTheory.CategoryStruct.comp.{0, 1} f h_1)) := by intros; simp only [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverPoint.mapLocTo_locMap, CategoryTheory.Category.id_comp]
@[simp] lemma push_mapLocTo (y : Y.GeomPt) (h : x.push f = y) :
    x.locPt.push (x.mapLocTo f y h) = y.locPt := by
  subst y; exact push_mapLoc ..
lemma mapLocTo_rfl : x.mapLocTo f _ rfl = x.mapLoc f := rfl
@[simp] lemma mapLocTo_id :
    x.mapLocTo (𝟙 _) _ x.push_id = 𝟙 _ :=
  x.ext_loc x.locMap (by simp) ((push_eq_iff ..).mp (by simp))
lemma mapLocTo_comp (g : Y ⟶ Z) (y : Y.GeomPt) (z : Z.GeomPt)
    (h : x.push f = y) (k : y.push g = z) :
    x.mapLocTo f y h ≫ y.mapLocTo g z k =
      x.mapLocTo (f ≫ g) z (by rw [push_comp, h, k]) :=
  x.ext_loc z.locMap (by simp)
    ((push_eq_iff ..).mp (by rw [push_comp, push_mapLocTo, push_mapLocTo, push_mapLocTo]))
lemma mapLocTo_comp_assoc (g : Y ⟶ Z) (y : Y.GeomPt) (z : Z.GeomPt)
    (h : x.push f = y) (k : y.push g = z) {Z₁ : Scheme.{0}} (h₁ : z.loc ⟶ Z₁) :
    x.mapLocTo f y h ≫ y.mapLocTo g z k ≫ h₁ =
      x.mapLocTo (f ≫ g) z (by rw [push_comp, h, k]) ≫ h₁ := by
  rw [← Category.assoc, x.mapLocTo_comp]
lemma mapLoc_comp (g : Y ⟶ Z) :
    x.mapLoc (f ≫ g) = x.mapLoc f ≫ (x.push f).mapLoc g :=
  (x.mapLocTo_comp f g _ _ rfl rfl).symm
lemma mapLoc_id : x.mapLoc (𝟙 _) = 𝟙 x.loc := x.mapLocTo_id
lemma span_map {i : Z ⟶ T} {u : Z ⟶ X} {v : T ⟶ Y}
    [StrictUniqueLift u] [StrictUniqueLift v]
    (w : CommSq i u v f) (t : x.Lift u) :
    x.mapLoc f ≫ (t.map w).span = t.span ≫ i := by
  apply x.ext_loc v
  · rw [Category.assoc, Lift.span_fac, mapLoc_locMap, Category.assoc, w.w,
      Lift.span_fac_assoc]
  · rw [locPt_mapLoc_assoc, Lift.locPt_span, Lift.locPt_span_assoc, Lift.hom_map]
theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.span_map_assoc : ∀ {X Y Z T : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (f : Quiver.Hom.{0, 1} X Y) {i : Quiver.Hom.{0, 1} Z T} {u : Quiver.Hom.{0, 1} Z X} {v : Quiver.Hom.{0, 1} T Y} [inst : OAI.NumberTheory.Transcendence.StrictUniqueLift u] [inst_1 : OAI.NumberTheory.Transcendence.StrictUniqueLift v] (w : CategoryTheory.CommSq.{0, 1} i u v f) (t : OAI.NumberTheory.Transcendence.OverPoint.Lift.{1} x u) {Z_1 : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} T Z_1), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.mapLoc x f) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.map.{1} t w).span h)) (CategoryTheory.CategoryStruct.comp.{0, 1} t.span (CategoryTheory.CategoryStruct.comp.{0, 1} i h)) := by intros; simp only [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverPoint.span_map, CategoryTheory.Category.id_comp]
section
variable [StrictUniqueLift f]
@[simp]
lemma mapLoc_span : x.mapLoc f ≫ (x.taut f).span = x.locMap :=
  x.ext_loc f (by simp) (by rw [locPt_mapLoc_assoc, Lift.locPt_span]; exact x.locPt_locMap.symm)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.mapLoc_span_assoc : ∀ {X Y : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (f : Quiver.Hom.{0, 1} X Y) [inst : OAI.NumberTheory.Transcendence.StrictUniqueLift f] {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} X Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.mapLoc x f) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.taut.{1} x f).span h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.locMap x) h) := by intros; simp only [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverPoint.mapLoc_span, CategoryTheory.Category.id_comp]
public instance : IsIso (x.mapLoc f) := by
  obtain ⟨g, h₁, h₂⟩ := StrictUniqueLift.exists_lift x.locMap
    (x.push f).locPt.hom (x.push f).strict_loc (x.taut f).span x.locPt.hom (by rw [Lift.locPt_span]; exact x.locPt_locMap)
  exact ⟨g,
    x.ext_loc x.locMap (by rw [Category.assoc, h₁, mapLoc_span, Category.id_comp]) (by rw [locPt_mapLoc_assoc, h₂, Category.comp_id]),
    (x.push f).ext_loc (x.push f).locMap (by
      rw [Category.assoc, mapLoc_locMap, ← Category.assoc, h₁, Lift.span_fac,
        Category.id_comp]) (by rw [← Category.assoc, h₂, x.locPt_mapLoc, Category.comp_id])⟩
public instance (y : Y.GeomPt) (h : x.push f = y) : IsIso (x.mapLocTo f y h) := by
  subst y
  rw [mapLocTo_rfl]
  infer_instance
end
variable {x f}
namespace Lift
variable {f : Y ⟶ X} [StrictUniqueLift f] (t : x.Lift f)
public abbrev down : t.up.loc ⟶ x.loc := t.up.mapLocTo f x t.push_up
@[simp]
lemma down_span : t.down ≫ t.span = t.up.locMap := by
  induction x, t using Lift.induction with
  | taut y => exact y.mapLoc_span f
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.down_span_assoc : ∀ {X Y : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} {f : Quiver.Hom.{0, 1} Y X} [inst : OAI.NumberTheory.Transcendence.StrictUniqueLift f] (t : OAI.NumberTheory.Transcendence.OverPoint.Lift.{1} x f) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} Y Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} t.down (CategoryTheory.CategoryStruct.comp.{0, 1} t.span h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.up.{1} t).locMap h) := by intros; simp only [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.down_span, CategoryTheory.Category.id_comp]
omit [StrictUniqueLift f] in
@[simp]
lemma locPt_down : t.up.locPt.hom ≫ t.down = x.locPt.hom := by
  induction x, t using Lift.induction with
  | taut y => exact y.locPt_mapLoc f
@[simp]
lemma locPt_down_assoc {Z : Scheme.{0}} (h : x.loc ⟶ Z) :
    t.up.locPt.hom ≫ t.down ≫ h = x.locPt.hom ≫ h := by rw [← Category.assoc, t.locPt_down]
end Lift
variable (x f)
public def mapO : (x.push f).O →+* x.O := Sp.pre (x.mapLoc f)
@[simp] lemma spMap_mapO : Sp.map (x.mapO f) = x.mapLoc f := Sp.map_pre _
@[simp] lemma val_mapO (a : (x.push f).O) :
    x.val (x.mapO f a) = (x.push f).val a :=
  DFunLike.congr_fun (show x.val.comp (x.mapO f) = (x.push f).val from
    spMap_inj (by rw [Sp.map_comp, spMap_mapO]; exact x.locPt_mapLoc f)) a
public instance : IsLocalHom (x.mapO f) where
  map_nonunit a h := IsUnit.of_map (x.push f).val _ (by rw [← x.val_mapO]; exact h.map _)
lemma mapO_id : x.mapO (𝟙 X) = RingHom.id x.O :=
  spMap_inj ((x.spMap_mapO _).trans ((x.mapLoc_id).trans Sp.map_id.symm))
lemma mapO_comp (g : Y ⟶ Z) :
    x.mapO (f ≫ g) = (x.mapO f).comp ((x.push f).mapO g) := by
  have h : Sp.map ((x.mapO f).comp ((x.push f).mapO g)) =
      x.mapLoc f ≫ (x.push f).mapLoc g := by
    rw [Sp.map_comp, spMap_mapO, spMap_mapO]
  exact spMap_inj ((x.spMap_mapO (f ≫ g)).trans ((x.mapLoc_comp f g).trans h.symm))
lemma bijective_pre {A B : Type} [CommRing A] [CommRing B] (g : Sp B ⟶ Sp A)
    [IsIso g] : Function.Bijective (Sp.pre g) := by
  have l : (Sp.pre (inv g)).comp (Sp.pre g) = RingHom.id _ :=
    spMap_inj (by simp [Sp.map_comp])
  have r : (Sp.pre g).comp (Sp.pre (inv g)) = RingHom.id _ :=
    spMap_inj (by simp [Sp.map_comp])
  exact ⟨Function.LeftInverse.injective (g := Sp.pre (inv g)) (DFunLike.congr_fun l),
    fun b => ⟨_, DFunLike.congr_fun r b⟩⟩
lemma bijective_mapO [StrictUniqueLift f] : Function.Bijective (x.mapO f) :=
  bijective_pre _
public def locPoint : X.pt x.O := ⟨x.locMap⟩
@[simp]
lemma support_locPoint : x.locPoint.support = x.center := by
  change x.locMap (IsLocalRing.closedPoint x.O) = _
  rw [← x.center_locPt]
  exact congrArg center x.push_locPt
lemma locPoint_mapO :
    (x.push f).locPoint.map (x.mapO f) = f.pt x.locPoint :=
  Scheme.pt.ext (by rw [Scheme.pt.hom_map, spMap_mapO]; exact x.mapLoc_locMap f)
public def ofOs : X.Os x.center →+* x.O :=
  x.locPoint.evalOs' _ x.support_locPoint
public instance : IsLocalHom x.ofOs := by unfold ofOs; infer_instance
lemma ptOs_ofOs : (X.ptOs x.center).map x.ofOs = x.locPoint :=
  Scheme.pt.ptOs_map_evalOs' ..
lemma ofOs_naturality :
    (x.mapO f).comp (x.push f).ofOs = x.ofOs.comp (f.mapOs' x.center (x.push f).center rfl) := by
  apply Scheme.ptOs_map_injective (x.push f).center
  rw [← Scheme.pt.map_map, ptOs_ofOs, locPoint_mapO]
  rw [← x.ptOs_ofOs, Scheme.pt.pt_map, Scheme.pt_ptOs, Scheme.pt.map_map]
  rfl
public def germ : Γ(X, ⊤) →+* x.O := x.locPoint.evalΓ
lemma germ_def (s : Γ(X, ⊤)) : x.germ s = Sp.global.symm (x.locMap.appTop s) := rfl
lemma ofOs_germOs_top (s : Γ(X, ⊤)) :
    x.ofOs (X.germOs ⊤ _ trivial s) = x.germ s :=
  Scheme.pt.evalOs'_germOs_top ..
lemma germ_naturality (s : Γ(Y, ⊤)) :
    x.mapO f ((x.push f).germ s) = x.germ (f.appTop s) := by
  rw [germ, ← Scheme.pt.evalΓ_map, locPoint_mapO]
  rfl
lemma val_locPoint : x.locPoint.map x.val = x.pt := Scheme.pt.ext x.val_locMap
lemma val_germ (s : Γ(X, ⊤)) : x.val (x.germ s) = x.pt.evalΓ s := by
  rw [germ, ← Scheme.pt.evalΓ_map, val_locPoint]
lemma germ_isUnit (s : Γ(X, ⊤)) :
    IsUnit (x.germ s) ↔ x.center ∈ X.basicOpen s := by
  rw [← x.support_locPoint, Scheme.pt.support_basicOpen_iff_evalΓ, germ]
end OverPoint
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Et.LocFlat ===
section
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace OAI.NumberTheory.Transcendence.OverPoint
variable {X Y : Scheme.{0}} (x : X.GeomPt)
public instance {i j : x.Idx} (h : i ≤ j) : Etale (x.basis.trans h) := by
  have : Etale (x.basis.trans h ≫ x.basis.map i) := by
    rw [x.basis.trans_map]
    infer_instance
  exact Etale.of_comp _ (x.basis.map i)
lemma flat_stageMap {i j : x.Idx} (h : i ≤ j) : (x.stageMap i j h).Flat := by
  have : Flat (Sp.map (x.stageMap i j h)) := by
    rw [spMap_stageMap]
    infer_instance
  exact Flat.SpecMap_iff.mp this
private lemma spread_rel (i : x.Idx) {ι : Type} [Fintype ι]
    (f : ι → x.basis.ring i) (v : ι → x.O)
    (h : ∑ n, x.ofStage i (f n) * v n = 0) :
    ∃ k, ∃ e : i ≤ k, ∃ w : ι → x.basis.ring k,
      (∀ n, x.ofStage k (w n) = v n) ∧
      ∑ n, x.stageMap i k e (f n) * w n = 0 := by
  choose l a ha using fun n => x.exists_ofStage (v n)
  obtain ⟨j, hj⟩ := ((Set.finite_range l).insert i).bddAbove
  have e : i ≤ j := hj (Set.mem_insert _ _)
  have e' (n) : l n ≤ j := hj (Set.mem_insert_of_mem _ ⟨n, rfl⟩)
  let b (n) := x.stageMap _ _ (e' n) (a n)
  have hv (n) : x.ofStage j (b n) = v n := by simpa [b] using ha n
  have h' : x.ofStage j (∑ n, x.stageMap _ _ e (f n) * b n) = x.ofStage j 0 := by
    simpa [hv]
  obtain ⟨k, d, hk⟩ := x.ofStage_eq h'
  refine ⟨k, e.trans d, fun n => x.stageMap _ _ d (b n), by simp [hv], ?_⟩
  rw [← x.stageMap_comp]
  simpa using hk
lemma flat_ofStage (i : x.Idx) : (x.ofStage i).Flat := by
  let := (x.ofStage i).toAlgebra
  apply Module.Flat.of_forall_isTrivialRelation
  intro n f v h
  obtain ⟨k, e, w, hv, hw⟩ := x.spread_rel i f v h
  let := (x.stageMap _ _ e).toAlgebra
  obtain ⟨m, a, u, h₁, h₂⟩ :=
    (Module.Flat.iff_forall_isTrivialRelation
      (R := x.basis.ring i) (M := x.basis.ring k)).mp
      (x.flat_stageMap e) (f := f) (x := w) hw
  refine ⟨m, a, fun j => x.ofStage k (u j), fun n => ?_, h₂⟩
  rw [← hv n, h₁, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change x.ofStage k (x.stageMap i k e _ * _) = x.ofStage i (a n j) * _
  rw [map_mul, ofStage_stageMap]
public instance (i : x.Idx) : Flat (x.proj i) := Flat.SpecMap_iff.mpr (x.flat_ofStage i)
public instance : Flat x.locMap := by
  rw [← x.proj_map Classical.ofNonempty]
  infer_instance
lemma isPullback_ofOs :
    IsPullback (𝟙 _) (Sp.map x.ofOs) x.locMap (X.ptOs x.center).hom := by
  have w : Sp.map x.ofOs ≫ (X.ptOs x.center).hom = x.locMap :=
    congrArg Scheme.pt.hom x.ptOs_ofOs
  exact IsPullback.mk' (by simp [w]) (fun _ _ _ h _ => by simpa using h)
    (fun _ a b e => ⟨a, Category.comp_id _, (cancel_mono (X.ptOs x.center).hom).mp
      (by rw [Category.assoc, w, e])⟩)
lemma faithfullyFlat_ofOs : x.ofOs.FaithfullyFlat := by
  have h : Flat (Sp.map x.ofOs) :=
    MorphismProperty.of_isPullback x.isPullback_ofOs inferInstance
  let := x.ofOs.toAlgebra
  have : Module.Flat (X.Os x.center) x.O := Flat.SpecMap_iff.mp h
  have : IsLocalHom (algebraMap (X.Os x.center) x.O) :=
    inferInstanceAs (IsLocalHom x.ofOs)
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom
lemma ofOs_injective : Function.Injective x.ofOs := x.faithfullyFlat_ofOs.injective
lemma germ_eq_iff (s t : Γ(X, ⊤)) :
    x.germ s = x.germ t ↔ X.germOs ⊤ x.center trivial s = X.germOs ⊤ x.center trivial t := by
  rw [← x.ofOs_injective.eq_iff, x.ofOs_germOs_top, x.ofOs_germOs_top]
lemma ext_germ {s t : Γ(X, ⊤)} (h : ∀ x : X.GeomPt, x.germ s = x.germ t) : s = t := by
  apply X.germOs_ext
  intro y _
  obtain ⟨x, rfl⟩ := center_surjective y
  exact (x.germ_eq_iff ..).mp (h x)
lemma fpqc_ofOs : Flat (Sp.map x.ofOs) ∧ Surjective (Sp.map x.ofOs) :=
  (flat_and_surjective_SpecMap_iff _).mpr x.faithfullyFlat_ofOs
lemma ext_locMap {f g : X ⟶ Y}
    (h : ∀ x : X.GeomPt, x.locMap ≫ f = x.locMap ≫ g) : f = g := by
  apply Scheme.Hom.ext_ptOs
  intro y
  obtain ⟨x, rfl⟩ := center_surjective y
  obtain ⟨_, _⟩ := x.fpqc_ofOs
  have := Flat.epi_of_flat_of_surjective (Sp.map x.ofOs)
  apply Scheme.pt.ext
  have e : Sp.map x.ofOs ≫ (X.ptOs x.center).hom = x.locMap :=
    congrArg Scheme.pt.hom x.ptOs_ofOs
  rw [← cancel_epi (Sp.map x.ofOs), Scheme.pt.hom_pt, Scheme.pt.hom_pt,
    ← Category.assoc, ← Category.assoc, e]
  exact h x
lemma range_locMap :
    Set.range x.locMap = {a | a ⤳ x.center} := by
  have w : Sp.map x.ofOs ≫ (X.ptOs x.center).hom = x.locMap :=
    congrArg Scheme.pt.hom x.ptOs_ofOs
  have := x.fpqc_ofOs.2
  rw [← w]
  change Set.range ((X.ptOs x.center).hom ∘ Sp.map x.ofOs) = _
  rw [Set.range_comp, (Sp.map x.ofOs).surjective.range_eq, Set.image_univ]
  exact Scheme.range_fromSpecStalk
section
variable (f : Y ⟶ X) [StrictUniqueLift f]
lemma exists_lift_strict (y : Y) (h : f y = x.center) :
    ∃ t : x.Lift f, t.up.center = y := by
  obtain ⟨p, hp, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := x.hom) y default h
  obtain ⟨p, rfl⟩ := center_surjective p
  let a := p.hom ≫ pullback.fst f x.hom
  let b := p.hom ≫ pullback.snd f x.hom
  obtain ⟨l, w, e⟩ := StrictUniqueLift.exists_lift f b (isStrictCenter_field _)
    x.hom a (by simp [a, b, pullback.condition])
  refine ⟨⟨l, w⟩, ?_⟩
  change l default = _
  rw [Subsingleton.elim (default : Sp x.Ω) (b default), ← Scheme.Hom.comp_apply, e]
  exact hp
lemma nonempty_lift_strict : Nonempty (x.Lift f) ↔ x.center ∈ Set.range f :=
  ⟨fun ⟨t⟩ => ⟨_, t.apply_center_up⟩, fun ⟨y, hy⟩ =>
    ⟨(x.exists_lift_strict f y hy).choose⟩⟩
end
lemma nonempty_lift_locMap (y : X.GeomPt) :
    Nonempty (y.Lift x.locMap) ↔ y.center ⤳ x.center := by
  rw [nonempty_lift_strict, range_locMap]
  rfl
end OAI.NumberTheory.Transcendence.OverPoint
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.ModSh.Defs ===
section
section
namespace OAI.NumberTheory.Transcendence
universe u v w
variable {S : Site}
public structure RingSh (S : Site.{u}) where
  stalk : S.pt → Type v
  [instCommRing (p : S.pt) : CommRing (stalk p)]
  sheets : Sheets stalk
  good_zero {U : S.Obj} : sheets.Good (0 : S.Fam stalk U)
  good_add {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s + t)
  good_neg {U : S.Obj} {s : S.Fam stalk U} :
    sheets.Good s → sheets.Good (-s)
  good_one {U : S.Obj} : sheets.Good (1 : S.Fam stalk U)
  good_mul {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s * t)
public instance _mtInst_89.{_w0,_w1} : {S : OAI.NumberTheory.Transcendence.Site.{_w0}} → (self : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w1} S) → (p : OAI.NumberTheory.Transcendence.Site.pt.{_w0} S) → CommRing.{_w1} (OAI.NumberTheory.Transcendence.RingSh.stalk.{_w0, _w1} self p) := @_root_.OAI.NumberTheory.Transcendence.RingSh.instCommRing.{_w0,_w1}
public instance {S : Site.{u}} : CoeFun (RingSh.{u,v} S) (fun _ ↦ S.pt → Type v) :=
  ⟨RingSh.stalk⟩
public structure ModSh {S : Site.{u}} (R : RingSh.{u,v} S) where
  stalk : S.pt → Type w
  [instAddCommGroup (p : S.pt) : AddCommGroup (stalk p)]
  [instModule (p : S.pt) : Module (R p) (stalk p)]
  sheets : Sheets stalk
  good_zero {U : S.Obj} : sheets.Good (0 : S.Fam stalk U)
  good_add {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s + t)
  good_neg {U : S.Obj} {s : S.Fam stalk U} :
    sheets.Good s → sheets.Good (-s)
  good_smul {U : S.Obj} {a : S.Fam R U} {s : S.Fam stalk U} :
    R.sheets.Good a → sheets.Good s → sheets.Good (a • s)
public instance _mtInst_90.{_w0,_w1,_w2} : {S : OAI.NumberTheory.Transcendence.Site.{_w0}} → {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w1} S} → (self : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w2} R) → (p : OAI.NumberTheory.Transcendence.Site.pt.{_w0} S) → AddCommGroup.{_w2} (OAI.NumberTheory.Transcendence.ModSh.stalk.{_w0, _w1, _w2} self p) := @_root_.OAI.NumberTheory.Transcendence.ModSh.instAddCommGroup.{_w0,_w1,_w2}
public instance _mtInst_91.{_w0,_w1,_w2} : {S : OAI.NumberTheory.Transcendence.Site.{_w0}} → {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w1} S} → (self : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w2} R) → (p : OAI.NumberTheory.Transcendence.Site.pt.{_w0} S) → _root_.Module.{_w1, _w2} (OAI.NumberTheory.Transcendence.RingSh.stalk.{_w0, _w1} R p) (OAI.NumberTheory.Transcendence.ModSh.stalk.{_w0, _w1, _w2} self p) := @_root_.OAI.NumberTheory.Transcendence.ModSh.instModule.{_w0,_w1,_w2}
public instance {S : Site.{u}} {R : RingSh.{u,v} S} :
    CoeFun (ModSh.{u,v,w} R) (fun _ ↦ S.pt → Type w) :=
  ⟨ModSh.stalk⟩
namespace RingSh
variable (R : RingSh S)
public abbrev Fam := S.Fam R
public abbrev Raw := ∀ p, R p
public abbrev Good {U : S.Obj} := R.sheets.Good (U := U)
public instance : R.sheets.Additive where
  zero _ := R.good_zero
  add _ _ _ := R.good_add
  neg _ _ := R.good_neg
public abbrev self : ModSh R where
  stalk := R
  sheets := R.sheets
  good_zero := R.good_zero
  good_add := R.good_add
  good_neg := R.good_neg
  good_smul := R.good_mul
end RingSh
variable {R : RingSh S}
namespace ModSh
variable (M : ModSh R)
public abbrev Fam := S.Fam M
public abbrev Raw := ∀ p, M p
public abbrev Good {U : S.Obj} := M.sheets.Good (U := U)
public instance : M.sheets.Additive where
  zero _ := M.good_zero
  add _ _ _ := M.good_add
  neg _ _ := M.good_neg
public abbrev toAbSh : AbSh S where
  stalk p := AddCommGrpCat.of (M p)
  sheets := M.sheets
  additive := by infer_instance
public abbrev toSh : Sh S := ⟨_, M.sheets⟩
end ModSh
public abbrev RingSh.toAbSh (R : RingSh S) := R.self.toAbSh
public abbrev RingSh.toSh (R : RingSh S) := R.self.toSh
public structure RingSh.Hom (R : RingSh S) (T : RingSh S) where
  stalk (p : S.pt) : R p →+* T p
  good : R.sheets.Map T.sheets (fun p ↦ stalk p)
theorem _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.ext.{_w0,_w1,_w2} : ∀ {S : OAI.NumberTheory.Transcendence.Site.{_w0}} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w1} S} {T : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w2} S} {x y : OAI.NumberTheory.Transcendence.RingSh.Hom.{_w0, _w1, _w2} R T}, Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} (OAI.NumberTheory.Transcendence.RingSh.Hom.stalk.{_w0, _w1, _w2} x) (OAI.NumberTheory.Transcendence.RingSh.Hom.stalk.{_w0, _w1, _w2} y) → Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.ext_iff.{_w0,_w1,_w2} : ∀ {S : OAI.NumberTheory.Transcendence.Site.{_w0}} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w1} S} {T : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w2} S} {x y : OAI.NumberTheory.Transcendence.RingSh.Hom.{_w0, _w1, _w2} R T}, Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} x y ↔ Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} (OAI.NumberTheory.Transcendence.RingSh.Hom.stalk.{_w0, _w1, _w2} x) (OAI.NumberTheory.Transcendence.RingSh.Hom.stalk.{_w0, _w1, _w2} y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.ext; exact _h⟩
public structure ModSh.Hom (M : ModSh R) (N : ModSh R) where
  stalk (p : S.pt) : M p →ₗ[R p] N p
  good : M.sheets.Map N.sheets (fun p ↦ stalk p)
theorem _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ext.{_w0,_w1,_w2,_w3} : ∀ {S : OAI.NumberTheory.Transcendence.Site.{_w0}} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w1} S} {M : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w2} R} {N : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w3} R} {x y : OAI.NumberTheory.Transcendence.ModSh.Hom.{_w0, _w1, _w2, _w3} M N}, Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)} (OAI.NumberTheory.Transcendence.ModSh.Hom.stalk.{_w0, _w1, _w2, _w3} x) (OAI.NumberTheory.Transcendence.ModSh.Hom.stalk.{_w0, _w1, _w2, _w3} y) → Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ext_iff.{_w0,_w1,_w2,_w3} : ∀ {S : OAI.NumberTheory.Transcendence.Site.{_w0}} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w1} S} {M : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w2} R} {N : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w3} R} {x y : OAI.NumberTheory.Transcendence.ModSh.Hom.{_w0, _w1, _w2, _w3} M N}, Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)} x y ↔ Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)} (OAI.NumberTheory.Transcendence.ModSh.Hom.stalk.{_w0, _w1, _w2, _w3} x) (OAI.NumberTheory.Transcendence.ModSh.Hom.stalk.{_w0, _w1, _w2, _w3} y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ext; exact _h⟩
namespace RingSh.Hom
variable {M : RingSh S} {N : RingSh S} {P : RingSh S} {Q : RingSh S}
public instance : CoeFun (M.Hom N) (fun _ ↦ ∀ p, M p →+* N p) := ⟨stalk⟩
public def id (M : RingSh S) : M.Hom M where
  stalk _ := RingHom.id _
  good _ _ h := h
@[simp] theorem id_stalk (p : S.pt) :
    id M p = RingHom.id _ := rfl
public def comp (g : N.Hom P) (f : M.Hom N) : M.Hom P where
  stalk p := (g p).comp (f p)
  good _ _ h := g.good (f.good h)
@[simp] theorem comp_stalk (g : N.Hom P) (f : M.Hom N) (p : S.pt) :
    g.comp f p = (g p).comp (f p) := rfl
@[simp] theorem id_comp (f : M.Hom N) : (id N).comp f = f := by apply Hom.ext; rfl
@[simp] theorem comp_id (f : M.Hom N) : f.comp (id M) = f := by apply Hom.ext; rfl
theorem comp_assoc (f : P.Hom Q) (g : N.Hom P) (h : M.Hom N) :
    (f.comp g).comp h = f.comp (g.comp h) := by apply Hom.ext; rfl
public abbrev toAbSh (f : M.Hom N) : M.toAbSh.Hom N.toAbSh where
  app p := (f p).toAddMonoidHom
  map := f.good
public abbrev toSheets (f : M.Hom N) : M.sheets.Hom N.sheets where
  app p := f p
  map := f.good
public def rawMap (f : M.Hom N) : M.Raw →+* N.Raw where
  toFun x p := f p (x p)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_zero' := funext fun _ ↦ map_zero _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _
  map_one' := funext fun _ ↦ map_one _
@[simp] theorem rawMap_apply (f : M.Hom N) (x : M.Raw) (p : S.pt) :
    f.rawMap x p = f p (x p) := rfl
end RingSh.Hom
namespace ModSh.Hom
variable {M : ModSh R} {N : ModSh R} {P : ModSh R} {Q : ModSh R}
public instance : CoeFun (M.Hom N) (fun _ ↦ ∀ p, M p →ₗ[R p] N p) := ⟨stalk⟩
public def id (M : ModSh R) : M.Hom M where
  stalk _ := LinearMap.id
  good _ _ h := h
@[simp] theorem id_stalk (p : S.pt) :
    id M p = LinearMap.id := rfl
public def comp (g : N.Hom P) (f : M.Hom N) : M.Hom P where
  stalk p := (g p).comp (f p)
  good _ _ h := g.good (f.good h)
@[simp] theorem comp_stalk (g : N.Hom P) (f : M.Hom N) (p : S.pt) :
    g.comp f p = (g p).comp (f p) := rfl
@[simp] theorem id_comp (f : M.Hom N) : (id N).comp f = f := by apply Hom.ext; rfl
@[simp] theorem comp_id (f : M.Hom N) : f.comp (id M) = f := by apply Hom.ext; rfl
theorem comp_assoc (f : P.Hom Q) (g : N.Hom P) (h : M.Hom N) :
    (f.comp g).comp h = f.comp (g.comp h) := by apply Hom.ext; rfl
public abbrev toAbSh (f : M.Hom N) : M.toAbSh.Hom N.toAbSh where
  app p := (f p).toAddMonoidHom
  map := f.good
public abbrev toSheets (f : M.Hom N) : M.sheets.Hom N.sheets where
  app p := f p
  map := f.good
public def rawMap (f : M.Hom N) : M.Raw →ₗ[R.Raw] N.Raw where
  toFun x p := f p (x p)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_smul _ _ _
@[simp] theorem rawMap_apply (f : M.Hom N) (x : M.Raw) (p : S.pt) :
    f.rawMap x p = f p (x p) := rfl
end ModSh.Hom
namespace ModSh.Hom
variable {M : ModSh R} {N : ModSh R}
public def subgroup (M : ModSh R) (N : ModSh R) :
    AddSubgroup (∀ p, M p →ₗ[R p] N p) where
  carrier := {f | M.sheets.Map N.sheets (fun p ↦ f p)}
  zero_mem' := fun _ _ _ ↦ N.good_zero
  add_mem' hf hg := fun _ _ h ↦ N.good_add (hf h) (hg h)
  neg_mem' hf := fun _ _ h ↦ N.good_neg (hf h)
public instance : Zero (M.Hom N) := ⟨⟨0, fun _ _ _ ↦ N.good_zero⟩⟩
public instance : Add (M.Hom N) :=
  ⟨fun f g ↦ ⟨f.stalk + g.stalk, (subgroup M N).add_mem f.good g.good⟩⟩
public instance : Neg (M.Hom N) :=
  ⟨fun f ↦ ⟨-f.stalk, (subgroup M N).neg_mem f.good⟩⟩
public instance : Sub (M.Hom N) :=
  ⟨fun f g ↦ ⟨f.stalk - g.stalk, (subgroup M N).sub_mem f.good g.good⟩⟩
public instance : SMul ℕ (M.Hom N) :=
  ⟨fun n f ↦ ⟨n • f.stalk, (subgroup M N).nsmul_mem f.good n⟩⟩
public instance : SMul ℤ (M.Hom N) :=
  ⟨fun n f ↦ ⟨n • f.stalk, (subgroup M N).zsmul_mem f.good n⟩⟩
public instance : AddCommGroup (M.Hom N) :=
  Function.Injective.addCommGroup stalk (fun _ _ ↦ Hom.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
@[simp] theorem zero_stalk (p : S.pt) : (0 : M.Hom N) p = 0 := rfl
@[simp] theorem add_stalk (f g : M.Hom N) (p : S.pt) : (f+g) p = f p + g p := rfl
@[simp] theorem neg_stalk (f : M.Hom N) (p : S.pt) : (-f) p = -f p := rfl
@[simp] theorem sub_stalk (f g : M.Hom N) (p : S.pt) : (f-g) p = f p - g p := rfl
public def stalkAddHom (p : S.pt) : M.Hom N →+ (M p →ₗ[R p] N p) where
  toFun f := f p
  map_zero' := rfl
  map_add' _ _ := rfl
end ModSh.Hom
public structure RingSh.Equiv (R : RingSh S) (T : RingSh S) where
  stalk (p : S.pt) : R p ≃+* T p
  good : R.sheets.Map T.sheets (fun p ↦ stalk p)
theorem _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.ext.{_w0,_w1,_w2} : ∀ {S : OAI.NumberTheory.Transcendence.Site.{_w0}} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w1} S} {T : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w2} S} {x y : OAI.NumberTheory.Transcendence.RingSh.Equiv.{_w0, _w1, _w2} R T}, Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} (OAI.NumberTheory.Transcendence.RingSh.Equiv.stalk.{_w0, _w1, _w2} x) (OAI.NumberTheory.Transcendence.RingSh.Equiv.stalk.{_w0, _w1, _w2} y) → Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.ext_iff.{_w0,_w1,_w2} : ∀ {S : OAI.NumberTheory.Transcendence.Site.{_w0}} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w1} S} {T : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w2} S} {x y : OAI.NumberTheory.Transcendence.RingSh.Equiv.{_w0, _w1, _w2} R T}, Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} x y ↔ Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} (OAI.NumberTheory.Transcendence.RingSh.Equiv.stalk.{_w0, _w1, _w2} x) (OAI.NumberTheory.Transcendence.RingSh.Equiv.stalk.{_w0, _w1, _w2} y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.ext; exact _h⟩
public structure ModSh.Equiv (M : ModSh R) (N : ModSh R) where
  stalk (p : S.pt) : M p ≃ₗ[R p] N p
  good : M.sheets.Map N.sheets (fun p ↦ stalk p)
theorem _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.ext.{_w0,_w1,_w2,_w3} : ∀ {S : OAI.NumberTheory.Transcendence.Site.{_w0}} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w1} S} {M : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w2} R} {N : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w3} R} {x y : OAI.NumberTheory.Transcendence.ModSh.Equiv.{_w0, _w1, _w2, _w3} M N}, Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)} (OAI.NumberTheory.Transcendence.ModSh.Equiv.stalk.{_w0, _w1, _w2, _w3} x) (OAI.NumberTheory.Transcendence.ModSh.Equiv.stalk.{_w0, _w1, _w2, _w3} y) → Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.ext_iff.{_w0,_w1,_w2,_w3} : ∀ {S : OAI.NumberTheory.Transcendence.Site.{_w0}} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w1} S} {M : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w2} R} {N : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w3} R} {x y : OAI.NumberTheory.Transcendence.ModSh.Equiv.{_w0, _w1, _w2, _w3} M N}, Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)} x y ↔ Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)} (OAI.NumberTheory.Transcendence.ModSh.Equiv.stalk.{_w0, _w1, _w2, _w3} x) (OAI.NumberTheory.Transcendence.ModSh.Equiv.stalk.{_w0, _w1, _w2, _w3} y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.ext; exact _h⟩
public structure ModSh.Pairing (M : ModSh R) (N : ModSh R) (P : ModSh R) where
  stalk (p : S.pt) : M p →ₗ[R p] N p →ₗ[R p] P p
  good : M.sheets.Map₂ N.sheets P.sheets (fun p s t ↦ stalk p s t)
theorem _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.ext.{_w0,_w1,_w2,_w3,_w4} : ∀ {S : OAI.NumberTheory.Transcendence.Site.{_w0}} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w1} S} {M : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w2} R} {N : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w3} R} {P : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w4} R} {x y : OAI.NumberTheory.Transcendence.ModSh.Pairing.{_w0, _w1, _w2, _w3, _w4} M N P}, Eq.{max (max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)) (_w4 + 1)} (OAI.NumberTheory.Transcendence.ModSh.Pairing.stalk.{_w0, _w1, _w2, _w3, _w4} x) (OAI.NumberTheory.Transcendence.ModSh.Pairing.stalk.{_w0, _w1, _w2, _w3, _w4} y) → Eq.{max (max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)) (_w4 + 1)} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.ext_iff.{_w0,_w1,_w2,_w3,_w4} : ∀ {S : OAI.NumberTheory.Transcendence.Site.{_w0}} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w1} S} {M : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w2} R} {N : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w3} R} {P : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w4} R} {x y : OAI.NumberTheory.Transcendence.ModSh.Pairing.{_w0, _w1, _w2, _w3, _w4} M N P}, Eq.{max (max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)) (_w4 + 1)} x y ↔ Eq.{max (max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)) (_w4 + 1)} (OAI.NumberTheory.Transcendence.ModSh.Pairing.stalk.{_w0, _w1, _w2, _w3, _w4} x) (OAI.NumberTheory.Transcendence.ModSh.Pairing.stalk.{_w0, _w1, _w2, _w3, _w4} y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.ext; exact _h⟩
public instance {T : RingSh S} : CoeFun (R.Equiv T) (fun _ ↦ ∀ p, R p ≃+* T p) :=
  ⟨RingSh.Equiv.stalk⟩
public instance {M : ModSh R} {N : ModSh R} :
    CoeFun (M.Equiv N) (fun _ ↦ ∀ p, M p ≃ₗ[R p] N p) :=
  ⟨ModSh.Equiv.stalk⟩
public instance {M : ModSh R} {N : ModSh R} {P : ModSh R} :
    CoeFun (M.Pairing N P) (fun _ ↦ ∀ p, M p →ₗ[R p] N p →ₗ[R p] P p) :=
  ⟨ModSh.Pairing.stalk⟩
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.ModSh.Sections ===
section
section
namespace OAI.NumberTheory.Transcendence
variable {S : Site}
variable {D : S.pt → Type*} {d : Sheets D}
namespace Sheets
variable {A : S.pt → Type*} {B : S.pt → Type*}
public class HasMul [∀ p, One (A p)] [∀ p, Mul (A p)] (a : Sheets A) : Prop where
  one : a.Global 1
  mul : a.Map₂ a a (fun _ ↦ (· * ·))
public class HasSMul [∀ p, SMul (A p) (B p)] (a : Sheets A) (b : Sheets B) : Prop where
  smul : a.Map₂ b b (fun _ ↦ (· • ·))
public instance [∀ p, MulOneClass (A p)] {a : Sheets A} [h : a.HasMul] : a.HasSMul a :=
  ⟨h.mul⟩
variable {a : Sheets A} {b : Sheets B} {U : S.Obj}
section
variable [∀ p, SMul (A p) (B p)] [hs : a.HasSMul b]
lemma Good.smul {s : S.Fam A U} {t : S.Fam B U}
    (h : a.Good s) (h' : b.Good t) : b.Good (s • t) :=
  hs.smul h h'
lemma Global.smul {s : ∀ p, A p} {t : ∀ p, B p}
    (h : a.Global s) (h' : b.Global t) : b.Global (s • t) :=
  fun V ↦ hs.smul (h V) (h' V)
public instance : SMul (d.Hom a) (d.Hom b) :=
  ⟨fun f g ↦ ⟨f.app • g.app, fun _ _ h ↦ hs.smul (f.map h) (g.map h)⟩⟩
@[simp] lemma Hom.smul_app (f : d.Hom a) (g : d.Hom b) :
    (f • g).app = f.app • g.app := rfl
end
section
variable [∀ p, One (A p)] [∀ p, Mul (A p)]
lemma global_one (a : Sheets A) [hm : a.HasMul] : a.Global 1 := hm.one
lemma good_one (a : Sheets A) [a.HasMul] (U : S.Obj) : a.Good (U := U) 1 :=
  a.global_one U
variable [hm : a.HasMul]
lemma Good.mul {s t : S.Fam A U} (h : a.Good s) (h' : a.Good t) : a.Good (s * t) :=
  hm.mul h h'
lemma Global.mul {s t} (h : a.Global s) (h' : a.Global t) : a.Global (s * t) :=
  fun V ↦ hm.mul (h V) (h' V)
public instance : One (d.Hom a) := ⟨⟨1, fun _ _ _ ↦ a.good_one _⟩⟩
public instance : Mul (d.Hom a) :=
  ⟨fun f g ↦ ⟨f.app * g.app, fun _ _ h ↦ (f.map h).mul (g.map h)⟩⟩
@[simp] lemma Hom.one_app : (1 : d.Hom a).app = 1 := rfl
@[simp] lemma Hom.mul_app (f g : d.Hom a) : (f * g).app = f.app * g.app := rfl
end
section
variable [∀ p, CommRing (A p)]
lemma Good.pow [a.HasMul] {s : S.Fam A U} (h : a.Good s) (n : ℕ) : a.Good (s ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact a.good_one _
  | succ _ ih => rw [pow_succ]; exact ih.mul h
public instance [a.HasMul] : Pow (d.Hom a) ℕ :=
  ⟨fun f n ↦ ⟨f.app ^ n, fun _ _ h ↦ (f.map h).pow n⟩⟩
lemma good_natCast (a : Sheets A) [a.Additive] [a.HasMul] (U : S.Obj) (n : ℕ) :
    a.Good (U := U) n := by
  simpa only [nsmul_eq_mul, mul_one] using (a.good_one U).nsmul n
lemma good_intCast (a : Sheets A) [a.Additive] [a.HasMul] (U : S.Obj) (n : ℤ) :
    a.Good (U := U) n := by
  simpa only [zsmul_eq_mul, mul_one] using (a.good_one U).zsmul n
@[simp] lemma Hom.pow_app [a.HasMul] (f : d.Hom a) (n : ℕ) : (f^n).app = f.app ^ n := rfl
variable [a.Additive] [a.HasMul]
public instance : NatCast (d.Hom a) := ⟨fun n ↦ ⟨n, fun _ _ _ ↦ a.good_natCast _ n⟩⟩
public instance : IntCast (d.Hom a) := ⟨fun n ↦ ⟨n, fun _ _ _ ↦ a.good_intCast _ n⟩⟩
public instance : CommRing (d.Hom a) := by
  apply Function.Injective.commRing Hom.app Hom.app_injective <;> intros <;> rfl
@[simp] lemma Hom.natCast_app (n : ℕ) : (n : d.Hom a).app = n := rfl
@[simp] lemma Hom.intCast_app (n : ℤ) : (n : d.Hom a).app = n := rfl
variable [∀ p, AddCommGroup (B p)] [∀ p, Module (A p) (B p)] [b.Additive] [a.HasSMul b]
public instance : Module (d.Hom a) (d.Hom b) where
  one_smul f := Hom.ext (one_smul (∀ p, D p → A p) f.app)
  mul_smul f g h := Hom.ext (mul_smul f.app g.app h.app)
  smul_zero f := Hom.ext (smul_zero f.app)
  smul_add f g h := Hom.ext (smul_add f.app g.app h.app)
  add_smul f g h := Hom.ext (add_smul f.app g.app h.app)
  zero_smul f := Hom.ext (zero_smul (∀ p, D p → A p) f.app)
end
end Sheets
variable {R : RingSh S}
public instance (R : RingSh S) : R.sheets.HasMul where
  one _ := R.good_one
  mul _ _ _ := R.good_mul
public instance (M : ModSh R) : R.sheets.HasSMul M.sheets where
  smul _ _ _ := M.good_smul
public abbrev RingSh.Over (R : RingSh S) (d : Sheets D) := d.Hom R.sheets
public abbrev RingSh.Sec (R : RingSh S) := R.sheets.Sec
public abbrev RingSh.Sections (R : RingSh S) := R.sheets.Sections
public abbrev ModSh.Over (M : ModSh R) (d : Sheets D) := d.Hom M.sheets
public abbrev ModSh.Sec (M : ModSh R) := M.sheets.Sec
public abbrev ModSh.Sections (M : ModSh R) := M.sheets.Sections
variable {U V : S.Obj} {E : S.pt → Type*} {e : Sheets E}
open CategoryTheory
namespace RingSh
variable (R)
public def eval (d : Sheets D) (p : S.pt) (x : D p) : R.Over d →+* R p where
  toFun s := s p x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
public abbrev germ (U : S.Obj) (p : S.pt) (x : S.ptOver U p) : R.Sec U →+* R p :=
  R.eval _ p x
public def pre (f : e.Hom d) : R.Over d →+* R.Over e where
  toFun s := s.comp f
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
public def res (i : V ⟶ U) : R.Sec U →+* R.Sec V :=
  R.pre (S.yonMap i)
variable {R} {T : RingSh S}
public def Hom.over (f : R.Hom T) (d : Sheets D) : R.Over d →+* T.Over d where
  toFun s := f.toSheets.comp s
  map_one' := by apply Sheets.Hom.ext; funext p x; exact map_one (f _)
  map_zero' := by apply Sheets.Hom.ext; funext p x; exact map_zero (f _)
  map_add' _ _ := by apply Sheets.Hom.ext; funext p x; exact map_add (f _) _ _
  map_mul' _ _ := by apply Sheets.Hom.ext; funext p x; exact map_mul (f _) _ _
public def Hom.sec (f : R.Hom T) (U : S.Obj) : R.Sec U →+* T.Sec U := f.over _
public def Hom.sections (f : R.Hom T) : R.Sections →+* T.Sections := f.over _
end RingSh
namespace ModSh
variable (M : ModSh R)
public def eval (d : Sheets D) (p : S.pt) (x : D p) :
    M.Over d →ₛₗ[R.eval d p x] M p where
  toFun s := s p x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
public abbrev germ (U : S.Obj) (p : S.pt) (x : S.ptOver U p) :
    M.Sec U →ₛₗ[R.germ U p x] M p :=
  M.eval _ p x
public def pre (f : e.Hom d) : M.Over d →ₛₗ[R.pre f] M.Over e where
  toFun s := s.comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
public def res (i : V ⟶ U) : M.Sec U →ₛₗ[R.res i] M.Sec V :=
  M.pre (S.yonMap i)
variable {M} {N : ModSh R}
public def Hom.over (f : M.Hom N) (d : Sheets D) : M.Over d →ₗ[R.Over d] N.Over d where
  toFun s := f.toSheets.comp s
  map_add' _ _ := by apply Sheets.Hom.ext; funext p x; exact map_add (f _) _ _
  map_smul' _ _ := by apply Sheets.Hom.ext; funext p x; exact map_smul (f _) _ _
public def Hom.sec (f : M.Hom N) (U : S.Obj) : M.Sec U →ₗ[R.Sec U] N.Sec U :=
  f.over _
public def Hom.sections (f : M.Hom N) : M.Sections →ₗ[R.Sections] N.Sections :=
  f.over _
end ModSh
namespace RingSh
variable (M : RingSh S)
@[simp] lemma eval_apply (p : S.pt) (x : D p) (s : M.Over d) :
    M.eval d p x s = s p x := rfl
lemma germ_apply (p : S.pt) (x : S.ptOver U p) (s : M.Sec U) :
    M.germ U p x s = s p x := rfl
@[simp] lemma pre_apply (f : e.Hom d) (s : M.Over d) (p : S.pt) (x : E p) :
    M.pre f s p x = s p (f p x) := rfl
@[simp] lemma res_apply (i : V ⟶ U) (s : M.Sec U) (p : S.pt) (x : S.ptOver V p) :
    M.res i s p x = s p (S.map i p x) := rfl
variable {M} {N : RingSh S}
@[simp] lemma Hom.over_apply (f : M.Hom N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl
@[simp] lemma Hom.sec_apply (f : M.Hom N) (s : M.Sec U) (p : S.pt) (x : S.ptOver U p) :
    f.sec U s p x = f p (s p x) := rfl
@[simp] lemma Hom.sections_apply (f : M.Hom N) (s : M.Sections) (p : S.pt) (x : Unit) :
    f.sections s p x = f p (s p x) := rfl
end RingSh
namespace ModSh
variable (M : ModSh R)
@[simp] lemma eval_apply (p : S.pt) (x : D p) (s : M.Over d) :
    M.eval d p x s = s p x := rfl
lemma germ_apply (p : S.pt) (x : S.ptOver U p) (s : M.Sec U) :
    M.germ U p x s = s p x := rfl
@[simp] lemma pre_apply (f : e.Hom d) (s : M.Over d) (p : S.pt) (x : E p) :
    M.pre f s p x = s p (f p x) := rfl
@[simp] lemma res_apply (i : V ⟶ U) (s : M.Sec U) (p : S.pt) (x : S.ptOver V p) :
    M.res i s p x = s p (S.map i p x) := rfl
variable {M} {N : ModSh R}
@[simp] lemma Hom.over_apply (f : M.Hom N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl
@[simp] lemma Hom.sec_apply (f : M.Hom N) (s : M.Sec U) (p : S.pt) (x : S.ptOver U p) :
    f.sec U s p x = f p (s p x) := rfl
@[simp] lemma Hom.sections_apply (f : M.Hom N) (s : M.Sections) (p : S.pt) (x : Unit) :
    f.sections s p x = f p (s p x) := rfl
end ModSh
public instance (S : Site) (K : Type*) [CommRing K] : (Sheets.const S K).HasMul where
  one := Sheets.global_const S 1
  mul := Sheets.map₂_const S _
public instance (S : Site) (K : Type*) (L : Type*) [SMul K L] :
    (Sheets.const S K).HasSMul (Sheets.const S L) where
  smul := Sheets.map₂_const S _
public def RingSh.const (S : Site) (K : Type*) [CommRing K] : RingSh S where
  stalk _ := K
  sheets := Sheets.const S K
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_one := Sheets.good_one _ _
  good_mul := Sheets.Good.mul
public def ModSh.const (S : Site) (K : Type*) [CommRing K]
    (L : Type*) [AddCommGroup L] [Module K L] :
    ModSh (RingSh.const S K) where
  stalk _ := L
  instModule _ := ‹Module K L›
  sheets := Sheets.const S L
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul := fun h h' ↦ Sheets.map₂_const S (fun (x : K) (y : L) ↦ x • y) h h'
namespace RingSh.Equiv
variable {M : RingSh S} {N : RingSh S} {P : RingSh S}
public def toHom (f : M.Equiv N) : M.Hom N where
  stalk p := (f p).toRingHom
  good := f.good
@[simp] lemma toHom_stalk (f : M.Equiv N) (p : S.pt) : f.toHom p = (f p).toRingHom := rfl
public def refl (M : RingSh S) : M.Equiv M where
  stalk _ := RingEquiv.refl _
  good _ _ h := h
@[simp] lemma refl_stalk (p : S.pt) : refl M p = RingEquiv.refl _ := rfl
public def trans (f : M.Equiv N) (g : N.Equiv P) : M.Equiv P where
  stalk p := (f p).trans (g p)
  good _ _ h := g.good (f.good h)
@[simp] lemma trans_stalk (f : M.Equiv N) (g : N.Equiv P) (p : S.pt) :
    f.trans g p = (f p).trans (g p) := rfl
public def symm (f : M.Equiv N) : N.Equiv M where
  stalk p := (f p).symm
  good _ _ h := f.good.reflect (fun p ↦ (f p).injective)
    (h.congr fun p _ ↦ ((f p).apply_symm_apply _).symm)
@[simp] lemma symm_stalk (f : M.Equiv N) (p : S.pt) : f.symm p = (f p).symm := rfl
@[simp] lemma symm_symm (f : M.Equiv N) : f.symm.symm = f := rfl
public noncomputable def ofBijective (f : M.Hom N) (h : ∀ p, Function.Bijective (f p)) :
    M.Equiv N where
  stalk p := RingEquiv.ofBijective (f p) (h p)
  good := f.good
public def «over» (f : M.Equiv N) (d : Sheets D) : M.Over d ≃+* N.Over d where
  __ := f.toHom.over d
  invFun := f.symm.toHom.over d
  left_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).symm_apply_apply _)
  right_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).apply_symm_apply _)
public abbrev sec (f : M.Equiv N) (U : S.Obj) : M.Sec U ≃+* N.Sec U :=
  f.over _
@[simp] lemma over_apply (f : M.Equiv N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl
@[simp] lemma over_symm_apply (f : M.Equiv N) (s : N.Over d) (p : S.pt) (x : D p) :
    (f.over d).symm s p x = (f p).symm (s p x) := rfl
end RingSh.Equiv
namespace ModSh.Equiv
variable {M : ModSh R} {N : ModSh R} {P : ModSh R}
public def toHom (f : M.Equiv N) : M.Hom N where
  stalk p := (f p).toLinearMap
  good := f.good
@[simp] lemma toHom_stalk (f : M.Equiv N) (p : S.pt) : f.toHom p = (f p).toLinearMap := rfl
public def refl (M : ModSh R) : M.Equiv M where
  stalk _ := LinearEquiv.refl _ _
  good _ _ h := h
@[simp] lemma refl_stalk (p : S.pt) : refl M p = LinearEquiv.refl _ _ := rfl
public def trans (f : M.Equiv N) (g : N.Equiv P) : M.Equiv P where
  stalk p := (f p).trans (g p)
  good _ _ h := g.good (f.good h)
@[simp] lemma trans_stalk (f : M.Equiv N) (g : N.Equiv P) (p : S.pt) :
    f.trans g p = (f p).trans (g p) := rfl
public def symm (f : M.Equiv N) : N.Equiv M where
  stalk p := (f p).symm
  good _ _ h := f.good.reflect (fun p ↦ (f p).injective)
    (h.congr fun p _ ↦ ((f p).apply_symm_apply _).symm)
@[simp] lemma symm_stalk (f : M.Equiv N) (p : S.pt) : f.symm p = (f p).symm := rfl
@[simp] lemma symm_symm (f : M.Equiv N) : f.symm.symm = f := rfl
public noncomputable def ofBijective (f : M.Hom N) (h : ∀ p, Function.Bijective (f p)) :
    M.Equiv N where
  stalk p := LinearEquiv.ofBijective (f p) (h p)
  good := f.good
public def «over» (f : M.Equiv N) (d : Sheets D) : M.Over d ≃ₗ[R.Over d] N.Over d where
  __ := f.toHom.over d
  invFun := f.symm.toHom.over d
  left_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).symm_apply_apply _)
  right_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).apply_symm_apply _)
public abbrev sec (f : M.Equiv N) (U : S.Obj) : M.Sec U ≃ₗ[R.Sec U] N.Sec U :=
  f.over _
@[simp] lemma over_apply (f : M.Equiv N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl
@[simp] lemma over_symm_apply (f : M.Equiv N) (s : N.Over d) (p : S.pt) (x : D p) :
    (f.over d).symm s p x = (f p).symm (s p x) := rfl
end ModSh.Equiv
end OAI.NumberTheory.Transcendence
end
end


-- === MOD: OAI.NumberTheory.Transcendence.Geo.ModSh.Map ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
variable {X : Site} {Y : Site} {Z : Site}
namespace Geom
variable (f : Geom X Y) {A : Y.pt → Type*} {B : Y.pt → Type*}
theorem pull_hasMul [∀ p, One (A p)] [∀ p, Mul (A p)] (a : Sheets A) [ha : a.HasMul] :
    (f.pullSheets a).HasMul where
  one := f.pull_global ha.one
  mul := f.pull_map₂ ha.mul
theorem pull_hasSMul [∀ p, SMul (A p) (B p)] (a : Sheets A) (b : Sheets B)
    [h : a.HasSMul b] :
    (f.pullSheets a).HasSMul (f.pullSheets b) where
  smul := f.pull_map₂ h.smul
public def pullRing (R : RingSh Y) : RingSh X where
  stalk p := R (f p)
  sheets := f.pullSheets R.sheets
  good_zero := f.pull_global R.sheets.global_zero _
  good_add := fun h h' ↦ (f.pull_additive R.sheets).add h h'
  good_neg := fun h ↦ (f.pull_additive R.sheets).neg h
  good_one := f.pull_global R.sheets.global_one _
  good_mul := fun h h' ↦ (f.pull_hasMul R.sheets).mul h h'
public def pullMod {R : RingSh Y} (M : ModSh R) : ModSh (f.pullRing R) where
  stalk p := M (f p)
  instModule p := M.instModule (f p)
  sheets := f.pullSheets M.sheets
  good_zero := f.pull_global M.sheets.global_zero _
  good_add := fun h h' ↦ (f.pull_additive M.sheets).add h h'
  good_neg := fun h ↦ (f.pull_additive M.sheets).neg h
  good_smul := fun h h' ↦ (f.pull_hasSMul R.sheets M.sheets).smul h h'
end Geom
variable {f : Geom X Y} {g : Geom Y Z}
public structure RingSh.Map (f : Geom X Y) (S : RingSh Y) (R : RingSh X) where
  stalk (p : X.pt) : S (f p) →+* R p
  good : (f.pullSheets S.sheets).Map R.sheets (fun p ↦ stalk p)
theorem _root_.OAI.NumberTheory.Transcendence.RingSh.Map.ext.{_w0,_w1,_w2,_w3} : ∀ {X : OAI.NumberTheory.Transcendence.Site.{_w0}} {Y : OAI.NumberTheory.Transcendence.Site.{_w1}} {f : OAI.NumberTheory.Transcendence.Geom.{_w0, _w1} X Y} {S : OAI.NumberTheory.Transcendence.RingSh.{_w1, _w2} Y} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w3} X} {x y : OAI.NumberTheory.Transcendence.RingSh.Map.{_w0, _w1, _w2, _w3} f S R}, Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)} (OAI.NumberTheory.Transcendence.RingSh.Map.stalk.{_w0, _w1, _w2, _w3} x) (OAI.NumberTheory.Transcendence.RingSh.Map.stalk.{_w0, _w1, _w2, _w3} y) → Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.RingSh.Map.ext_iff.{_w0,_w1,_w2,_w3} : ∀ {X : OAI.NumberTheory.Transcendence.Site.{_w0}} {Y : OAI.NumberTheory.Transcendence.Site.{_w1}} {f : OAI.NumberTheory.Transcendence.Geom.{_w0, _w1} X Y} {S : OAI.NumberTheory.Transcendence.RingSh.{_w1, _w2} Y} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w3} X} {x y : OAI.NumberTheory.Transcendence.RingSh.Map.{_w0, _w1, _w2, _w3} f S R}, Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)} x y ↔ Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)} (OAI.NumberTheory.Transcendence.RingSh.Map.stalk.{_w0, _w1, _w2, _w3} x) (OAI.NumberTheory.Transcendence.RingSh.Map.stalk.{_w0, _w1, _w2, _w3} y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.ext; exact _h⟩
variable {R : RingSh X} {S : RingSh Y} {T : RingSh Z}
public structure ModSh.Map (φ : RingSh.Map f S R) (N : ModSh S) (M : ModSh R) where
  stalk (p : X.pt) : N (f p) →ₛₗ[φ.stalk p] M p
  good : (f.pullSheets N.sheets).Map M.sheets (fun p ↦ stalk p)
theorem _root_.OAI.NumberTheory.Transcendence.ModSh.Map.ext.{_w0,_w1,_w2,_w3,_w4,_w5} : ∀ {X : OAI.NumberTheory.Transcendence.Site.{_w0}} {Y : OAI.NumberTheory.Transcendence.Site.{_w1}} {f : OAI.NumberTheory.Transcendence.Geom.{_w0, _w1} X Y} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w2} X} {S : OAI.NumberTheory.Transcendence.RingSh.{_w1, _w3} Y} {φ : OAI.NumberTheory.Transcendence.RingSh.Map.{_w0, _w1, _w3, _w2} f S R} {N : OAI.NumberTheory.Transcendence.ModSh.{_w1, _w3, _w4} S} {M : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w2, _w5} R} {x y : OAI.NumberTheory.Transcendence.ModSh.Map.{_w0, _w1, _w2, _w3, _w4, _w5} φ N M}, Eq.{max (max (_w0 + 1) (_w4 + 1)) (_w5 + 1)} (OAI.NumberTheory.Transcendence.ModSh.Map.stalk.{_w0, _w1, _w2, _w3, _w4, _w5} x) (OAI.NumberTheory.Transcendence.ModSh.Map.stalk.{_w0, _w1, _w2, _w3, _w4, _w5} y) → Eq.{max (max (_w0 + 1) (_w4 + 1)) (_w5 + 1)} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.ModSh.Map.ext_iff.{_w0,_w1,_w2,_w3,_w4,_w5} : ∀ {X : OAI.NumberTheory.Transcendence.Site.{_w0}} {Y : OAI.NumberTheory.Transcendence.Site.{_w1}} {f : OAI.NumberTheory.Transcendence.Geom.{_w0, _w1} X Y} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w2} X} {S : OAI.NumberTheory.Transcendence.RingSh.{_w1, _w3} Y} {φ : OAI.NumberTheory.Transcendence.RingSh.Map.{_w0, _w1, _w3, _w2} f S R} {N : OAI.NumberTheory.Transcendence.ModSh.{_w1, _w3, _w4} S} {M : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w2, _w5} R} {x y : OAI.NumberTheory.Transcendence.ModSh.Map.{_w0, _w1, _w2, _w3, _w4, _w5} φ N M}, Eq.{max (max (_w0 + 1) (_w4 + 1)) (_w5 + 1)} x y ↔ Eq.{max (max (_w0 + 1) (_w4 + 1)) (_w5 + 1)} (OAI.NumberTheory.Transcendence.ModSh.Map.stalk.{_w0, _w1, _w2, _w3, _w4, _w5} x) (OAI.NumberTheory.Transcendence.ModSh.Map.stalk.{_w0, _w1, _w2, _w3, _w4, _w5} y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.ext; exact _h⟩
namespace RingSh.Map
public instance : CoeFun (Map f S R) (fun _ ↦ ∀ p, S (f p) →+* R p) := ⟨stalk⟩
variable (φ : Map f S R)
public abbrev toHom : (f.pullRing S).Hom R where
  stalk := φ
  good := φ.good
public abbrev ofHom (h : (f.pullRing S).Hom R) : Map f S R where
  stalk := h
  good := h.good
public def rawMap : S.Raw →+* R.Raw where
  toFun s p := φ p (s (f p))
  map_add' _ _ := funext fun p ↦ map_add (φ p) _ _
  map_mul' _ _ := funext fun p ↦ map_mul (φ p) _ _
  map_zero' := funext fun p ↦ map_zero (φ p)
  map_one' := funext fun p ↦ map_one (φ p)
lemma rawMap_apply (s : S.Raw) (p : X.pt) : φ.rawMap s p = φ p (s (f p)) := rfl
public def stalk' (p : X.pt) (q : Y.pt) (h : f p = q) : S q →+* R p :=
  h ▸ φ p
lemma stalk'_rfl (p : X.pt) : φ.stalk' p _ rfl = φ p := rfl
lemma rawMap_apply' (s : S.Raw) (p : X.pt) (q : Y.pt) (h : f p = q) :
    φ.rawMap s p = φ.stalk' p q h (s q) := by
  subst q; rfl
lemma ext_raw {φ ψ : Map f S R} (h : ∀ s, φ.rawMap s = ψ.rawMap s) : φ = ψ := by
  classical
  apply Map.ext; funext p; ext v
  let s := Function.update (0 : S.Raw) (f p) v
  simpa only [rawMap_apply, s, Function.update_self] using congrFun (h s) p
public def comp (ψ : Map g T S) : Map (g.comp f) T R where
  stalk p := (φ p).comp (ψ (f p))
  good := ψ.good.pull_trans φ.good
lemma comp_stalk (ψ : Map g T S) (p : X.pt) :
    φ.comp ψ p = (φ p).comp (ψ (f p)) := rfl
@[simp] lemma comp_rawMap_apply (ψ : Map g T S) (s : T.Raw) :
    (φ.comp ψ).rawMap s = φ.rawMap (ψ.rawMap s) := rfl
public def castBase {f' : Geom X Y} (e : f = f') : Map f' S R := e ▸ φ
@[simp] lemma castBase_rawMap {f' : Geom X Y} (e : f = f') :
    (φ.castBase e).rawMap = φ.rawMap := by
  subst f'; rfl
public def ofId {T : RingSh X} (h : T.Hom R) : Map (Geom.id X) T R where
  stalk := h
  good := by rw [Geom.pull_id]; exact h.good
public def toId {T : RingSh X} (h : Map (Geom.id X) T R) : T.Hom R where
  stalk := h
  good := by
    have he := h.good
    rw [Geom.pull_id] at he
    exact he
public def id (R : RingSh X) : Map (Geom.id X) R R := ofId (Hom.id R)
@[simp] lemma id_rawMap : (id R).rawMap = RingHom.id R.Raw := rfl
public def pull (f : Geom X Y) (S : RingSh Y) : Map f S (f.pullRing S) :=
  ofHom (Hom.id _)
end RingSh.Map
variable {φ : RingSh.Map f S R} {ψ : RingSh.Map g T S}
  {M : ModSh R} {N : ModSh S} {P : ModSh T}
namespace ModSh.Map
public instance : CoeFun (Map φ N M) (fun _ ↦ ∀ p, N (f p) →ₛₗ[φ p] M p) := ⟨stalk⟩
variable (u : Map φ N M)
public def rawMap : N.Raw →ₛₗ[φ.rawMap] M.Raw where
  toFun s p := u p (s (f p))
  map_add' _ _ := funext fun p ↦ map_add (u p) _ _
  map_smul' _ _ := funext fun p ↦ (u p).map_smulₛₗ _ _
lemma rawMap_apply (s : N.Raw) (p : X.pt) : u.rawMap s p = u p (s (f p)) := rfl
public def stalk' (p : X.pt) (q : Y.pt) (h : f p = q) :
    N q →ₛₗ[φ.stalk' p q h] M p := by
  subst q; exact u p
lemma stalk'_rfl (p : X.pt) : u.stalk' p _ rfl = u p := rfl
lemma rawMap_apply' (s : N.Raw) (p : X.pt) (q : Y.pt) (h : f p = q) :
    u.rawMap s p = u.stalk' p q h (s q) := by
  subst q; rfl
lemma ext_raw {u v : Map φ N M} (h : ∀ s, u.rawMap s = v.rawMap s) : u = v := by
  classical
  apply Map.ext; funext p; ext w
  let s := Function.update (0 : N.Raw) (f p) w
  simpa only [rawMap_apply, s, Function.update_self] using congrFun (h s) p
public def comp (v : Map ψ P N) : Map (φ.comp ψ) P M where
  stalk p := by
    letI : RingHomCompTriple (ψ (f p)) (φ p) ((φ p).comp (ψ (f p))) := ⟨rfl⟩
    exact (LinearMap.comp (σ₁₃ := (φ p).comp (ψ (f p))) (u p) (v (f p)) :
      P (g (f p)) →ₛₗ[(φ p).comp (ψ (f p))] M p)
  good := v.good.pull_trans u.good
lemma comp_stalk_apply (v : Map ψ P N) (p : X.pt) (s : P (g (f p))) :
    u.comp v p s = u p (v (f p) s) := rfl
@[simp] lemma comp_rawMap_apply (v : Map ψ P N) (s : P.Raw) :
    (u.comp v).rawMap s = u.rawMap (v.rawMap s) := rfl
public def castBase {f' : Geom X Y} (φ' : RingSh.Map f' S R)
    (e : f = f') (h : ∀ s, φ'.rawMap s = φ.rawMap s) : Map φ' N M := by
  subst f'
  obtain rfl := RingSh.Map.ext_raw h
  exact u
@[simp] lemma castBase_rawMap_apply {f' : Geom X Y} (φ' : RingSh.Map f' S R)
    (e : f = f') (h : ∀ s, φ'.rawMap s = φ.rawMap s) (s : N.Raw) :
    (u.castBase φ' e h).rawMap s = u.rawMap s := by
  subst f'
  obtain rfl := RingSh.Map.ext_raw h
  rfl
public def compAs (v : Map ψ P N) {g' : Geom X Z} (χ : RingSh.Map g' T R) (e : g.comp f = g')
    (h : ∀ s, χ.rawMap s = φ.rawMap (ψ.rawMap s)) :
    Map χ P M :=
  (u.comp v).castBase χ e h
@[simp] lemma compAs_rawMap_apply (v : Map ψ P N) {g' : Geom X Z}
    (χ : RingSh.Map g' T R) (e : g.comp f = g')
    (h : ∀ s, χ.rawMap s = φ.rawMap (ψ.rawMap s)) (s : P.Raw) :
    (u.compAs v χ e h).rawMap s = u.rawMap (v.rawMap s) :=
  (u.comp v).castBase_rawMap_apply χ e h s
lemma stalk'_eq_of_rawMap {f' : Geom X Y} {φ' : RingSh.Map f' S R}
    (u' : Map φ' N M) (h : ∀ s, u.rawMap s = u'.rawMap s)
    (p : X.pt) (q : Y.pt) (e : f p = q) (e' : f' p = q) (s : N q) :
    u.stalk' p q e s = u'.stalk' p q e' s := by
  classical
  let t := Function.update (0 : N.Raw) q s
  have H := congrFun (h t) p
  rw [u.rawMap_apply' _ _ _ e, u'.rawMap_apply' _ _ _ e'] at H
  simpa only [t, Function.update_self] using H
lemma comp_stalk'_apply (v : Map ψ P N) (p : X.pt) (q : Y.pt) (r : Z.pt)
    (e : f p = q) (e' : g q = r) (s : P r) :
    (u.comp v).stalk' p r ((congrArg g e).trans e') s =
      u.stalk' p q e (v.stalk' q r e' s) := by
  subst q r; rfl
lemma compAs_stalk'_apply (v : Map ψ P N) {g' : Geom X Z}
    (χ : RingSh.Map g' T R) (e : g.comp f = g')
    (h : ∀ s, χ.rawMap s = φ.rawMap (ψ.rawMap s))
    (p : X.pt) (q : Y.pt) (r : Z.pt) (e₁ : f p = q) (e₂ : g q = r) (s : P r) :
    (u.compAs v χ e h).stalk' p r (by rw [← e, Geom.comp_pt, e₁, e₂]) s =
      u.stalk' p q e₁ (v.stalk' q r e₂ s) := by
  rw [← u.comp_stalk'_apply]
  exact stalk'_eq_of_rawMap _ _ (u.compAs_rawMap_apply v χ e h) _ _ _ _ _
public def precomp {N' : ModSh S} (h : N'.Hom N) : Map φ N' M where
  stalk p := (u p).comp (h (f p))
  good := u.good.comp (f.pull_map h.good)
public def postcomp {M' : ModSh R} (h : M.Hom M') : Map φ N M' where
  stalk p := (h p).comp (u p)
  good := h.good.comp u.good
@[simp] lemma precomp_stalk {N' : ModSh S} (h : N'.Hom N) (p : X.pt) :
    u.precomp h p = (u p).comp (h (f p)) := rfl
@[simp] lemma postcomp_stalk {M' : ModSh R} (h : M.Hom M') (p : X.pt) :
    u.postcomp h p = (h p).comp (u p) := rfl
@[simp] lemma precomp_rawMap_apply {N' : ModSh S} (h : N'.Hom N) (s : N'.Raw) :
    (u.precomp h).rawMap s = u.rawMap (h.rawMap s) := rfl
@[simp] lemma postcomp_rawMap_apply {M' : ModSh R} (h : M.Hom M') (s : N.Raw) :
    (u.postcomp h).rawMap s = h.rawMap (u.rawMap s) := rfl
public def pull (f : Geom X Y) (N : ModSh S) :
    Map (RingSh.Map.pull f S) N (f.pullMod N) where
  stalk p := (LinearMap.id : N (f p) →ₗ[S (f p)] N (f p))
  good := Sheets.Map.id _
variable {M' : ModSh R}
public def ofId (h : M.Hom M') : Map (RingSh.Map.id R) M M' where
  stalk := h
  good := by rw [Geom.pull_id]; exact h.good
public def toId (h : Map (RingSh.Map.id R) M M') : M.Hom M' where
  stalk := h
  good := by
    have he := h.good
    rw [Geom.pull_id] at he
    exact he
public def id (M : ModSh R) : Map (RingSh.Map.id R) M M := ofId (Hom.id M)
@[simp] lemma id_rawMap_apply (s : M.Raw) : (id M).rawMap s = s := rfl
end ModSh.Map
section Sections
variable {D : X.pt → Type*} {E : Y.pt → Type*}
  {d : Sheets D} {e : Sheets E}
namespace RingSh.Map
variable (φ)
public def «over» (h : d.Hom (f.pullSheets e)) : S.Over e →+* R.Over d where
  toFun s := {
    app p x := φ p (s (f p) (h p x))
    map := φ.good.comp ((f.pull_map s.map).comp h.map) }
  map_add' _ _ := by apply Sheets.Hom.ext; funext p x; exact map_add (φ _) _ _
  map_mul' _ _ := by apply Sheets.Hom.ext; funext p x; exact map_mul (φ _) _ _
  map_one' := by apply Sheets.Hom.ext; funext p x; exact map_one (φ _)
  map_zero' := by apply Sheets.Hom.ext; funext p x; exact map_zero (φ _)
public def sections : S.Sections →+* R.Sections :=
  φ.over {
    app _ _ := ()
    map := Sheets.map_from_const fun _ ↦ f.pull_global (Sheets.global_const Y ()) }
@[simp] lemma over_apply (h : d.Hom (f.pullSheets e)) (s : S.Over e) (p : X.pt) (x : D p) :
    φ.over h s p x = φ p (s (f p) (h p x)) := rfl
@[simp] lemma sections_apply (s : S.Sections) (p : X.pt) (x : Unit) :
    φ.sections s p x = φ p (s (f p) x) := rfl
end RingSh.Map
namespace ModSh.Map
variable (u : Map φ N M)
public def «over» (h : d.Hom (f.pullSheets e)) :
    N.Over e →ₛₗ[φ.over h] M.Over d where
  toFun s := {
    app p x := u p (s (f p) (h p x))
    map := u.good.comp ((f.pull_map s.map).comp h.map) }
  map_add' _ _ := by apply Sheets.Hom.ext; funext p x; exact map_add (u _) _ _
  map_smul' _ _ := by apply Sheets.Hom.ext; funext p x; exact LinearMap.map_smulₛₗ (u _) _ _
public def sections : N.Sections →ₛₗ[φ.sections] M.Sections :=
  u.over (d := Sheets.const X Unit) (e := Sheets.const Y Unit) {
    app _ _ := ()
    map := Sheets.map_from_const fun _ ↦ f.pull_global (Sheets.global_const Y ()) }
@[simp] lemma over_apply (h : d.Hom (f.pullSheets e)) (s : N.Over e) (p : X.pt) (x : D p) :
    u.over h s p x = u p (s (f p) (h p x)) := rfl
@[simp] lemma sections_apply (s : N.Sections) (p : X.pt) (x : Unit) :
    u.sections s p x = u p (s (f p) x) := rfl
end ModSh.Map
variable {U : X.Obj} {V : Y.Obj}
public def RingSh.Map.sec (φ : RingSh.Map f S R) (h : (f.over V).Sec U) :
    S.Sec V →+* R.Sec U :=
  φ.over {
    app := h
    map := by rw [Geom.pull_chart]; exact h.map }
public def ModSh.Map.sec (u : ModSh.Map φ N M) (h : (f.over V).Sec U) :
    N.Sec V →ₛₗ[φ.sec h] M.Sec U :=
  u.over {
    app := h
    map := by rw [Geom.pull_chart]; exact h.map }
@[simp] lemma RingSh.Map.sec_apply (φ : RingSh.Map f S R) (h : (f.over V).Sec U)
    (s : S.Sec V) (p : X.pt) (x : X.ptOver U p) :
    φ.sec h s p x = φ p (s (f p) (h p x)) := rfl
@[simp] lemma ModSh.Map.sec_apply (u : ModSh.Map φ N M) (h : (f.over V).Sec U)
    (s : N.Sec V) (p : X.pt) (x : X.ptOver U p) :
    u.sec h s p x = u p (s (f p) (h p x)) := rfl
end Sections
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Et.EtO ===
section
section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence
open OverPoint
local instance : CategoryTheory.MorphismProperty.IsStableUnderComposition (@Etale : CategoryTheory.MorphismProperty Scheme) where
  comp_mem _ _ hf hg := have : Etale _ := hf; have : Etale _ := hg; inferInstance
variable {X Y Z : Scheme.{0}}
namespace EtSite
variable {U V W : X.EtChart} {ι : Type*}
lemma effectiveEpiFamily {Z : ι → Scheme.{0}} (f : ∀ i, Z i ⟶ X) [∀ i, Etale (f i)]
    (h : ∀ x, ∃ i, x ∈ Set.range (f i)) : EffectiveEpiFamily Z f := by
  have hs : Presieve.ofArrows Z f ∈ Scheme.fppfPrecoverage X :=
    (Scheme.ofArrows_mem_precoverage_iff _).mpr ⟨h, fun _ => ⟨inferInstance, inferInstance⟩⟩
  rw [← Sieve.effectiveEpimorphic_family,
    Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  intro Y
  exact (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _).isSheafFor _
    (Precoverage.generate_mem_toGrothendieck hs)
lemma cover_iff {V : ι → X.EtChart} (f : ∀ i, V i ⟶ U) :
    (∀ (x : X.GeomPt) (t : x.Lift U.hom), ∃ i, ∃ s : x.Lift (V i).hom, s.res (f i) = t) ↔
      ∀ u, ∃ i, u ∈ Set.range (f i).left := by
  constructor
  · intro h u
    obtain ⟨y, rfl⟩ := center_surjective u
    obtain ⟨i, s, e⟩ := h _ (y.taut U.hom)
    exact ⟨i, s.up.center, congrArg (fun t => t.up.center) e⟩
  · intro h x t
    obtain ⟨i, hi⟩ := h t.up.center
    obtain ⟨s⟩ := (nonempty_lift_iff ..).mpr hi
    exact ⟨i, ⟨s.hom, by rw [← (f i).w, s.fac_assoc]; exact t.fac⟩, Lift.ext s.fac⟩
lemma glue_hom {V : ι → X.EtChart} (f : ∀ i, V i ⟶ U)
    (h : ∀ u, ∃ i, u ∈ Set.range (f i).left)
    (g : ∀ i, (V i).left ⟶ Y)
    (hg : ∀ i j (W : X.EtChart) (a : W ⟶ V i) (b : W ⟶ V j), a ≫ f i = b ≫ f j →
      a.left ≫ g i = b.left ≫ g j) :
    ∃ l : U.left ⟶ Y, ∀ i, (f i).left ≫ l = g i := by
  have := effectiveEpiFamily _ h
  refine ⟨_, EffectiveEpiFamily.fac _ _ g ?_⟩
  intro Z i j a b h
  let p := pullback.fst (f i).left (f j).left
  let q := pullback.snd (f i).left (f j).left
  have w : p ≫ (f i).left = q ≫ (f j).left := pullback.condition
  have e : p ≫ g i = q ≫ g j := hg i j (.of (p ≫ (V i).hom)) ⟨p, rfl⟩
    ⟨q, show q ≫ (V j).hom = p ≫ (V i).hom by
      rw [← (f j).w, ← (f i).w, ← Category.assoc, ← Category.assoc, w]⟩
    (OverChart.ext _ _ w)
  simpa [p, q, pullback.lift_fst_assoc, pullback.lift_snd_assoc] using congrArg (pullback.lift a b h ≫ ·) e
lemma ext_span (U : X.EtChart) {a b : U.left ⟶ Y}
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), t.span ≫ a = t.span ≫ b) :
    a = b := by
  apply ext_locMap
  intro y
  rw [← y.mapLoc_span U.hom, Category.assoc, Category.assoc, h]
lemma glue_span (s : ∀ (x : X.GeomPt), x.Lift U.hom → (x.loc ⟶ Y))
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), ∃ (V : X.EtChart) (u : x.Lift V.hom) (f : V ⟶ U),
      u.res f = t ∧ ∃ g : V.left ⟶ Y, ∀ (y : X.GeomPt) (v : y.Lift V.hom),
        s y (v.res f) = v.span ≫ g) :
    ∃ g : U.left ⟶ Y, ∀ x t, s x t = t.span ≫ g := by
  choose V u f hu g hg using (fun i : Σ x : X.GeomPt, x.Lift U.hom => h i.1 i.2)
  obtain ⟨l, hl⟩ := glue_hom f ((cover_iff _).mp fun x t => ⟨⟨x,t⟩, u ⟨x,t⟩, hu ⟨x,t⟩⟩) g (by
    intro i j W a b he
    apply ext_span W
    intro y v
    rw [← Category.assoc, ← Category.assoc, ← span_res, ← span_res, ← hg, ← hg]
    exact congrArg (s y) (((EtSite X).map_comp ..).symm.trans (by
      rw [he]; exact (EtSite X).map_comp ..)))
  refine ⟨l, fun x t => ?_⟩
  let i : Σ x : X.GeomPt, x.Lift U.hom := ⟨x,t⟩
  change s i.1 i.2 = i.2.span ≫ l
  rw [← hu i, hg, span_res, Category.assoc, hl]
lemma chart_good_iff (s : ∀ x : X.GeomPt, x.Lift U.hom → x.Lift V.hom) :
    ((EtSite X).chart V).Good (U := U) s ↔ ∃ f : U ⟶ V, s = (EtSite X).map f := by
  refine ⟨fun hs => ?_, by rintro ⟨f, rfl⟩; exact (EtSite X).chart_good f⟩
  obtain ⟨g, hg⟩ := glue_span (U := U) (fun x t => (s x t).span) (by
    intro x t
    obtain ⟨W, u, f, h, g, e⟩ := hs x t
    refine ⟨W, u, f, h, g.left, fun y v => ?_⟩
    have : v.res g = s y (v.res f) := congrFun (congrFun e y) v
    rw [← this, span_res])
  have w : g ≫ V.hom = U.hom := ext_span U (fun x t => by
    rw [← Category.assoc, ← hg, Lift.span_fac, Lift.span_fac])
  let f : U ⟶ V := ⟨g, w⟩
  exact ⟨f, funext fun x => funext fun t =>
    (Lift.span_eq_span _).mp ((hg x t).trans (span_res x t f).symm)⟩
lemma chart_inj {f g : U ⟶ V} (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom),
    t.res f = t.res g) : f = g := by
  refine OverChart.ext _ _ (ext_span U fun x t => ?_)
  rw [← span_res, ← span_res, h]
public def chartEquiv (U V : X.EtChart) : (U ⟶ V) ≃ ((EtSite X).chart V).Sec U :=
  Equiv.ofBijective (EtSite X).yonMap
    ⟨fun _ _ e => chart_inj (fun x t => congrArg (fun h => h.app x t) e), fun s => by
      obtain ⟨f, h⟩ := (chart_good_iff _).mp s.good
      exact ⟨f, Sheets.Hom.ext h.symm⟩⟩
@[simp] lemma chartEquiv_apply (f : U ⟶ V) (x : X.GeomPt) (t : x.Lift U.hom) :
    chartEquiv U V f x t = t.res f := rfl
variable {D : Y.EtChart} {f : X ⟶ Y}
lemma over_good_iff (s : ∀ x : X.GeomPt, x.Lift U.hom → (x.push f).Lift D.hom) :
    ((map f).over D).Good (U := U) s ↔
      ∃ (g : U.left ⟶ D.left) (w : CommSq g U.hom D.hom f),
        ∀ x t, s x t = t.map w := by
  refine ⟨fun hs => ?_, fun ⟨g, w, h⟩ => (OverSite.square_good w).congr fun x t => (h x t).symm⟩
  have pb := D.isPullback f
  let e (x : X.GeomPt) := Lift.equiv x pb
  have h : ((EtSite X).chart (D.pull f)).Good (U := U) (fun x t => (e x).symm (s x t)) :=
    (OverSite.square_good pb.toCommSq).map.reflect (fun x => (e x).injective)
      (hs.congr fun x t => ((e x).apply_symm_apply _).symm)
  obtain ⟨i, hi⟩ := (chart_good_iff _).mp h
  refine ⟨i.left ≫ D.fst f, ⟨by rw [Category.assoc, pb.w, i.w_assoc]⟩, fun x t => ?_⟩
  exact ((e x).symm_apply_eq.mp (congrFun (congrFun hi x) t)).trans
    (Lift.ext (Category.assoc ..))
lemma square_inj {g g' : U.left ⟶ D.left}
    (w : CommSq g U.hom D.hom f) (w' : CommSq g' U.hom D.hom f)
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), t.map w = t.map w') : g = g' :=
  ext_span U fun x t => by rw [← span_map x f w, h, span_map]
lemma over_global_iff (s : ∀ x : X.GeomPt, (x.push f).Lift D.hom) :
    ((map f).over D).Global s ↔ ∃ g : X ⟶ D.left, g ≫ D.hom = f ∧
      ∀ x, (s x).hom = x.hom ≫ g := by
  refine ⟨fun hs => ?_, fun ⟨g, w, h⟩ U => (OverSite.triangle_global g w U).congr
    fun x _ => Lift.ext (h x).symm⟩
  obtain ⟨g, w, e⟩ := (over_good_iff _).mp (hs (Scheme.EtChart.of (𝟙 X)))
  exact ⟨g, w.w.trans (Category.id_comp _), fun x =>
    congrArg Lift.hom (e x ⟨x.hom, Category.comp_id _⟩)⟩
lemma chart_global_iff (s : ∀ x : X.GeomPt, x.Lift V.hom) :
    ((EtSite X).chart V).Global s ↔ ∃ g : X ⟶ V.left, g ≫ V.hom = 𝟙 X ∧
      ∀ x, (s x).hom = x.hom ≫ g := by
  constructor
  · intro hs
    obtain ⟨f, hf⟩ := (chart_good_iff _).mp (hs (Scheme.EtChart.of (𝟙 X)))
    exact ⟨f.left, f.w, fun x =>
      congrArg Lift.hom (congrFun (congrFun hf x) ⟨x.hom, Category.comp_id _⟩)⟩
  · rintro ⟨g, w, h⟩ U
    let i : U ⟶ V := ⟨U.hom ≫ g, by simp [w]⟩
    exact ((EtSite X).chart_good i).congr fun x t =>
      Lift.ext ((t.fac_assoc g).trans (h x).symm)
end EtSite
namespace OverPoint.Lift
variable {x : X.GeomPt}
section
variable {f : Y ⟶ X} [StrictUniqueLift f] (t : x.Lift f)
public abbrev spanPt : Y.pt x.O := ⟨t.span⟩
lemma pt_spanPt : f.pt t.spanPt = x.locPoint := Scheme.pt.ext t.span_fac
lemma spanPt_val : t.spanPt.map x.val = t.up.pt := Scheme.pt.ext t.locPt_span
@[simp] lemma support_spanPt : t.spanPt.support = t.up.center := by
  change t.span (IsLocalRing.closedPoint x.O) = _
  rw [← x.center_locPt]
  exact congrArg (· default) t.locPt_span
public def downO : x.O ≃+* t.up.O :=
  RingEquiv.ofBijective _ (bijective_pre t.down)
lemma spanPt_downO : t.spanPt.map t.downO.toRingHom = t.up.locPoint :=
  Scheme.pt.ext (show Sp.map (Sp.pre t.down) ≫ t.span = _ by
    rw [Sp.map_pre]; exact t.down_span)
public def germ : Γ(Y, ⊤) →+* x.O := t.spanPt.evalΓ
lemma germ_def (s : Γ(Y, ⊤)) : t.germ s = Sp.global.symm (t.span.appTop s) := rfl
lemma germ_val (s : Γ(Y, ⊤)) : x.val (t.germ s) = t.up.pt.evalΓ s := by
  rw [germ, ← Scheme.pt.evalΓ_map, spanPt_val]
@[simp] lemma germ_appTop (s : Γ(X, ⊤)) : t.germ (f.appTop s) = x.germ s := by
  rw [germ, ← Scheme.pt.evalΓ_pt, pt_spanPt, OverPoint.germ]
@[simp] lemma downO_germ (s : Γ(Y, ⊤)) : t.downO (t.germ s) = t.up.germ s := by
  rw [OverPoint.germ, ← t.spanPt_downO, Scheme.pt.evalΓ_map]
  rfl
lemma germ_isUnit (s : Γ(Y, ⊤)) : IsUnit (t.germ s) ↔ t.up.center ∈ Y.basicOpen s := by
  rw [← t.support_spanPt, Scheme.pt.support_basicOpen_iff_evalΓ, germ]
lemma germ_eq_iff (s r : Γ(Y, ⊤)) : t.germ s = t.germ r ↔
    Y.germOs ⊤ t.up.center trivial s = Y.germOs ⊤ t.up.center trivial r := by
  rw [← t.downO.injective.eq_iff, downO_germ, downO_germ, OverPoint.germ_eq_iff]
lemma germ_taut (y : Y.GeomPt) (s : Γ(Y, ⊤)) :
    y.mapO f ((y.taut f).germ s) = y.germ s :=
  (y.taut f).downO_germ s
lemma germ_ext (f : Y ⟶ X) [StrictUniqueLift f] {s r : Γ(Y, ⊤)}
    (h : ∀ (x : X.GeomPt) (t : x.Lift f), t.germ s = t.germ r) : s = r :=
  ext_germ (fun y => by rw [← germ_taut (f := f), h, germ_taut])
end
lemma germ_res {U V : X.EtChart} (t : x.Lift U.hom) (i : U ⟶ V) (s : Γ(V.left, ⊤)) :
    (t.res i).germ s = t.germ (i.left.appTop s) := by
  rw [germ_def, span_res]
  rfl
lemma spanPt_map {W : Scheme.{0}} {f : X ⟶ Y} {i : Z ⟶ W} {u : Z ⟶ X} {v : W ⟶ Y}
    [StrictUniqueLift u] [StrictUniqueLift v]
    (t : x.Lift u) (w : CommSq i u v f) :
    (t.map w).spanPt.map (x.mapO f) = i.pt t.spanPt :=
  Scheme.pt.ext (by rw [Scheme.pt.hom_map, spMap_mapO]; exact x.span_map f w t)
lemma germ_map {W : Scheme.{0}} {f : X ⟶ Y} {i : Z ⟶ W} {u : Z ⟶ X} {v : W ⟶ Y}
    [StrictUniqueLift u] [StrictUniqueLift v]
    (t : x.Lift u) (w : CommSq i u v f) (s : Γ(W, ⊤)) :
    x.mapO f ((t.map w).germ s) = t.germ (i.appTop s) := by
  rw [germ, ← Scheme.pt.evalΓ_map, spanPt_map, Scheme.pt.evalΓ_pt, germ]
lemma germ_basis (i : x.Idx) (a : x.basis.ring i) :
    (x.basis.pt i).germ (Sp.global a) = x.ofStage i a := by
  rw [germ_def, span_proj]
  change Sp.global.symm ((Sp.map (x.ofStage i)).appTop (Sp.global a)) = _
  rw [Sp.appTop_map_global, RingEquiv.symm_apply_apply]
lemma germ_eq_open {f : Y ⟶ X} [StrictUniqueLift f] (t : x.Lift f)
    {s r : Γ(Y, ⊤)} (h : t.germ s = t.germ r) :
    ∃ W : Y.Opens, t.up.center ∈ W ∧ W.ι.appTop s = W.ι.appTop r := by
  obtain ⟨W, hw, i, j, he⟩ := Y.presheaf.germ_eq t.up.center
    (U := ⊤) (V := ⊤) trivial trivial s r ((t.germ_eq_iff ..).mp h)
  change Y.Opens at W
  refine ⟨W, hw, ?_⟩
  rw [Scheme.Opens.ι_appTop]
  have hw' : W.ι ''ᵁ ⊤ = W := by simp
  have eq (A : Y.Opens) (e : A = W) :
      let g := Y.presheaf.map (homOfLE (show A ≤ ⊤ from le_top)).op
      g s = g r := by subst A; exact he
  exact eq _ hw'
lemma refine_open {U : X.EtChart} (t : x.Lift U.hom)
    (W : U.left.Opens) (h : t.up.center ∈ W) :
    let V := Scheme.EtChart.of W.ι
    ∃ v : x.Lift (U.join V).hom, v.res (U.joinHom V) = t := by
  obtain ⟨u⟩ := (t.up.nonempty_lift_iff W.ι).mpr (by rw [W.range_ι]; exact h)
  exact ⟨⟨u.hom, (u.fac_assoc _).trans t.fac⟩, Lift.ext u.fac⟩
lemma exists_germ (a : x.O) :
    ∃ (U : X.EtChart) (t : x.Lift U.hom) (s : Γ(U.left, ⊤)), t.germ s = a := by
  obtain ⟨i, a, rfl⟩ := x.exists_ofStage a
  exact ⟨.of (x.basis.map i), x.basis.pt i, _, germ_basis i a⟩
end OverPoint.Lift
namespace EtO
private def classify (s : Γ(X, ⊤)) : X ⟶ Sp (Polynomial ℤ) :=
  Sp.adj.symm (Polynomial.eval₂RingHom (Int.castRingHom _) s)
private lemma classify_X (s : Γ(X, ⊤)) : Sp.adj (classify s) Polynomial.X = s := by
  rw [classify, Equiv.apply_symm_apply]
  exact Polynomial.eval₂_X ..
private lemma classify_eq (s : Γ(X, ⊤)) (f : X ⟶ Sp (Polynomial ℤ))
    (h : s = Sp.adj f Polynomial.X) : classify s = f := by
  apply Sp.adj.injective
  exact Polynomial.ringHom_ext (DFunLike.congr_fun (show
    (Sp.adj (classify s)).comp Polynomial.C = (Sp.adj f).comp Polynomial.C
      from Subsingleton.elim ..)) ((classify_X s).trans h)
lemma glue_germ {U : X.EtChart} (s : ∀ x : X.GeomPt, x.Lift U.hom → x.O)
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), ∃ (V : X.EtChart) (u : x.Lift V.hom) (f : V ⟶ U),
      u.res f = t ∧ ∃ r : Γ(V.left, ⊤), ∀ (y : X.GeomPt) (v : y.Lift V.hom),
        s y (v.res f) = v.germ r) :
    ∃ r : Γ(U.left, ⊤), ∀ x t, s x t = t.germ r := by
  obtain ⟨g, hg⟩ := EtSite.glue_span (U := U) (fun x t => classify (Sp.global (s x t))) (by
    intro x t
    obtain ⟨V, u, f, e, r, hr⟩ := h x t
    refine ⟨V, u, f, e, classify r, fun y v => classify_eq _ _ ?_⟩
    rw [Sp.adj_comp, classify_X, hr, Lift.germ_def, RingEquiv.apply_symm_apply])
  refine ⟨Sp.adj g Polynomial.X, fun x t => ?_⟩
  rw [Lift.germ_def, ← Sp.adj_comp, ← hg, classify_X, RingEquiv.symm_apply_apply]
end EtO
public def EtOSheets (X : Scheme.{0}) : Sheets (fun x : (EtSite X).pt => x.O) where
  Good {U} s := ∃ r : Γ(U.left, ⊤), ∀ x t, s x t = t.germ r
  res i _ := by
    rintro ⟨r, hr⟩
    exact ⟨i.left.appTop r, fun x t => (hr _ _).trans (t.germ_res i r)⟩
  locality h := EtO.glue_germ _ h
  exists_good a := by
    obtain ⟨U, t, r, e⟩ := Lift.exists_germ a
    exact ⟨U, t, fun _ v => v.germ r, ⟨r, fun _ _ => rfl⟩, e⟩
  local_eq := by
    rintro U s s' ⟨r, hr⟩ ⟨r', hr'⟩ x t h
    rw [hr, hr'] at h
    obtain ⟨W, hw, he⟩ := t.germ_eq_open h
    obtain ⟨u, e⟩ := t.refine_open W hw
    let i := U.joinHom (Scheme.EtChart.of W.ι)
    refine ⟨_, u, i, e, fun y v => ?_⟩
    rw [hr, hr']
    exact (v.germ_res i r).trans ((congrArg v.germ he).trans (v.germ_res i r').symm)
public abbrev EtO (X : Scheme.{0}) : RingSh (EtSite X) where
  stalk x := x.O
  sheets := EtOSheets X
  good_zero := ⟨0, fun _ t => (map_zero t.germ).symm⟩
  good_one := ⟨1, fun _ t => (map_one t.germ).symm⟩
  good_add := by
    rintro U s s' ⟨r, hr⟩ ⟨r', hr'⟩
    refine ⟨r + r', fun x t => ?_⟩
    rw [map_add, ← hr, ← hr']; rfl
  good_neg := by
    rintro U s ⟨r, hr⟩
    refine ⟨-r, fun x t => ?_⟩
    rw [map_neg, ← hr]; rfl
  good_mul := by
    rintro U s s' ⟨r, hr⟩ ⟨r', hr'⟩
    refine ⟨r * r', fun x t => ?_⟩
    rw [map_mul, ← hr, ← hr']; rfl
namespace EtO
public instance : (EtOSheets X).Additive :=
  (fun R : RingSh (EtSite X) => (inferInstance : R.sheets.Additive)) (EtO X)
public instance : (EtOSheets X).HasMul :=
  (fun R : RingSh (EtSite X) => (inferInstance : R.sheets.HasMul)) (EtO X)
public instance (M : ModSh (EtO X)) (x : X.GeomPt) : Module x.O (M x) := M.instModule x
public instance (M : ModSh (EtO X)) : (EtOSheets X).HasSMul M.sheets := ⟨fun _ _ _ => M.good_smul⟩
public instance : (EtOSheets X).HasSMul (EtOSheets X) := ⟨fun _ _ _ => (EtO X).good_mul⟩
variable {U V : X.EtChart}
lemma good_iff (s : (EtO X).Fam U) :
    (EtO X).Good s ↔ ∃ r : Γ(U.left, ⊤), ∀ x t, s x t = t.germ r := Iff.rfl
lemma germ_good (U : X.EtChart) (r : Γ(U.left, ⊤)) :
    (EtO X).Good (U := U) (fun _ t => t.germ r) := ⟨r, fun _ _ => rfl⟩
public def secEquiv (U : X.EtChart) : Γ(U.left, ⊤) ≃+* (EtO X).Sec U where
  toEquiv := Equiv.ofBijective (fun r => (EtO X).sheets.mkSec _ (germ_good U r))
    ⟨fun _ _ e => Lift.germ_ext U.hom fun x t => congrArg (fun s => s.app x t) e, fun s => by
      obtain ⟨r, hr⟩ := s.good
      exact ⟨r, Sheets.Hom.ext (funext fun x => funext fun t => (hr x t).symm)⟩⟩
  map_add' _ _ := Sheets.Hom.ext (funext fun _ => funext fun t => map_add t.germ _ _)
  map_mul' _ _ := Sheets.Hom.ext (funext fun _ => funext fun t => map_mul t.germ _ _)
@[simp] lemma secEquiv_apply (U : X.EtChart) (r : Γ(U.left, ⊤))
    (x : X.GeomPt) (t : x.Lift U.hom) :
    secEquiv U r x t = t.germ r := rfl
lemma secEquiv_res (i : V ⟶ U) (r : Γ(U.left, ⊤)) :
    (EtO X).res i (secEquiv U r) = secEquiv V (i.left.appTop r) := by
  apply Sheets.Hom.ext; funext x t; exact t.germ_res i r
lemma global_germ (r : Γ(X, ⊤)) :
    (EtO X).sheets.Global (fun x => x.germ r) :=
  fun U => ⟨U.hom.appTop r, fun _ t => (t.germ_appTop r).symm⟩
lemma global_iff (s : (EtO X).Raw) :
    (EtO X).sheets.Global s ↔ ∃ r : Γ(X, ⊤), ∀ x, s x = x.germ r := by
  constructor
  · intro hs
    obtain ⟨r, hr⟩ := hs (Scheme.EtChart.of (𝟙 X))
    let t (x : X.GeomPt) : x.Lift (𝟙 X) := ⟨x.hom, Category.comp_id _⟩
    exact ⟨r, fun x => (hr x (t x)).trans ((t x).germ_appTop r)⟩
  · rintro ⟨r, hr⟩
    exact (funext hr).symm ▸ global_germ r
public def globalEquiv (X : Scheme.{0}) : Γ(X, ⊤) ≃+* (EtO X).Sections where
  toEquiv := Equiv.ofBijective (fun r => (EtO X).sheets.mkGlobal _ (global_germ r))
    ⟨fun _ _ e => ext_germ fun x => congrArg (fun s => s.app x ()) e, fun s => by
      obtain ⟨r, hr⟩ := (global_iff _).mp s.isGlobal
      exact ⟨r, Sheets.Hom.ext (funext fun x => funext fun _ => (hr x).symm)⟩⟩
  map_add' _ _ := Sheets.Hom.ext (funext fun x => funext fun _ => map_add x.germ _ _)
  map_mul' _ _ := Sheets.Hom.ext (funext fun x => funext fun _ => map_mul x.germ _ _)
@[simp] lemma globalEquiv_apply (r : Γ(X, ⊤)) (x : X.GeomPt) (u : Unit) :
    globalEquiv X r x u = x.germ r := rfl
public abbrev map (f : X ⟶ Y) : RingSh.Map (EtSite.map f) (EtO Y) (EtO X) where
  stalk x := x.mapO f
  good := by
    apply OverSite.from_pull
    intro U V i w s
    obtain ⟨r, rfl⟩ := (secEquiv V).surjective s
    exact ⟨i.appTop r, fun x t => t.germ_map w r⟩
lemma map_stalk (f : X ⟶ Y) (x : X.GeomPt) : map f x = x.mapO f := rfl
lemma rawMap_apply (f : X ⟶ Y) (s : (EtO Y).Raw) (x : X.GeomPt) :
    (map f).rawMap s x = x.mapO f (s (x.push f)) := rfl
@[simp] lemma rawMap_id (s : (EtO X).Raw) : (map (𝟙 X)).rawMap s = s :=
  funext fun x => DFunLike.congr_fun x.mapO_id (s x)
lemma rawMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (s : (EtO Z).Raw) :
    (map (f ≫ g)).rawMap s = (map f).rawMap ((map g).rawMap s) :=
  funext fun x => DFunLike.congr_fun (x.mapO_comp f g) (s (x.push (f ≫ g)))
lemma sections_globalEquiv (f : X ⟶ Y) (r : Γ(Y, ⊤)) :
    (map f).sections (globalEquiv Y r) = globalEquiv X (f.appTop r) := by
  apply Sheets.Hom.ext; funext x _
  exact x.germ_naturality f r
lemma sec_secEquiv {V : Y.EtChart} {f : X ⟶ Y} {i : U.left ⟶ V.left}
    (w : CommSq i U.hom V.hom f) (r : Γ(V.left, ⊤)) :
    (map f).sec (OverSite.square _ w) (secEquiv V r) = secEquiv U (i.appTop r) := by
  apply Sheets.Hom.ext; funext x t
  exact t.germ_map w r
end EtO
end OAI.NumberTheory.Transcendence
end
end
end

namespace OAI.MT
public def M5 : Prop := ∀ {R : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {M : (OAI.NumberTheory.Transcendence.EtSite (AlgebraicGeometry.Sp R)).pt → Type} {a : OAI.NumberTheory.Transcendence.Sheets M}, a.Lisse → ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Etale R B) (_ : Module.Finite R B) (m : ∀ x, M x ≃ OAI.NumberTheory.Transcendence.Sol x.rv B), a.Map (OAI.NumberTheory.Transcendence.EtSite.sol R B) (fun x => m x)
end OAI.MT

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Lisse.EtGalois ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory AlgebraicGeometry TensorProduct
open OverPoint
variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
namespace EtSite
public abbrev spMap (σ : R →+* S) := map (Sp.map σ)
variable {σ : R →+* S} [Algebra R A]
public def ev (x : (Sp S).GeomPt) (s : Sol σ A) : Sol (spMap σ x).rv A :=
  (s.map x.rv).ofEq (x.rv_push σ).symm
@[simp] theorem ev_apply (x : (Sp S).GeomPt) (s : Sol σ A) (a) :
    ev x s a = x.rv (s a) := rfl
local instance _mtInst_71 : ∀ {R S : Type} [inst : CommRing.{0} R] [inst_1 : CommRing.{0} S] [inst_2 : Algebra.{0, 0} R S] [Algebra.Etale.{0, 0} R S], AlgebraicGeometry.Etale.{0} (AlgebraicGeometry.Sp.map.{0} (Algebra.algebraMap.{0, 0} R S)) := @_root_.OAI.NumberTheory.Transcendence.EtSite.sp_etale
theorem triangle (s : Sol σ A) :
    Sp.map s.toRingHom ≫ Sp.map (algebraMap R A) = Sp.map σ := by
  rw [← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext s.commutes)
theorem of_triangle (g : Sp S ⟶ Sp A)
    (h : g ≫ Sp.map (algebraMap R A) = Sp.map σ) :
    ∃ s : Sol σ A, Sp.map s.toRingHom = g := by
  have e : (Sp.pre g).comp (algebraMap R A) = σ := by
    apply Function.LeftInverse.injective Sp.pre_map
    rw [Sp.map_comp, Sp.map_pre, h]
  have := DFunLike.congr_fun e
  exact ⟨⟨Sp.pre g, this⟩, Sp.map_pre g⟩
theorem hom_ev (x : (Sp S).GeomPt) (s : Sol σ A) :
    ((spMap σ x).liftSol.symm (ev x s)).hom = x.hom ≫ Sp.map s.toRingHom := by
  change Sp.map (x.rv.comp s.toRingHom) = _
  rw [Sp.map_comp, map_rv]
variable [Algebra.Etale R A]
theorem ev_ext (s t : Sol σ A) (h : ∀ x, ev x s = ev x t) : s = t := by
  have hh : Sp.map s.toRingHom = Sp.map t.toRingHom := by
    refine OverPoint.hom_ext _ ((triangle s).trans (triangle t).symm) ?_
    intro x
    rw [push_eq_iff, ← hom_ev, ← hom_ev, h]
  have he := DFunLike.congr_fun (Function.LeftInverse.injective Sp.pre_map hh)
  exact Sol.ext he
theorem global_ev (s : Sol σ A) :
    ((spMap σ).pullSheets (sol R A)).Global (fun x => ev x s) := by
  have hu : ((spMap σ).over (affine R A)).Global
      (fun x => (spMap σ x).liftSol.symm (ev x s)) :=
    (over_global_iff _).mpr ⟨_, triangle s, fun x => hom_ev x s⟩
  intro U
  exact ((spMap σ).pull_good (hu U) affGood_sol).congr fun x _ => Equiv.apply_symm_apply ..
theorem of_global {u : ∀ x, Sol (spMap σ x).rv A}
    (h : ((spMap σ).pullSheets (sol R A)).Global u) :
    ∃ s : Sol σ A, ∀ x, ev x s = u x := by
  have hu : ((spMap σ).over (affine R A)).Global
      (fun x => (spMap σ x).liftSol.symm (u x)) := by
    rw [← Geom.pull_chart]
    exact ((spMap σ).pull_map (Sheets.map_reindex_symm ..)).global h
  obtain ⟨g, hg, eq⟩ := (over_global_iff _).mp hu
  obtain ⟨s, rfl⟩ := of_triangle g hg
  exact ⟨s, fun x => (spMap σ x).liftSol.symm.injective (Lift.ext
    ((hom_ev x s).trans (eq x).symm))⟩
variable [Algebra R B]
public def self (R B : Type) [CommRing R] [CommRing B] [Algebra R B] : Sol (algebraMap R B) B :=
  ⟨RingHom.id _, fun _ => rfl⟩
theorem sol_induction {motive : ∀ x : (Sp R).GeomPt, Sol x.rv B → Prop}
    (taut : ∀ y, motive _ (ev y (self R B))) (x : (Sp R).GeomPt) (u : Sol x.rv B) :
    motive x u := by
  obtain ⟨u, rfl⟩ := x.liftSol.surjective u
  induction x, u using Lift.induction with
  | taut y => exact taut y
theorem hom_ext (f g : A →ₐ[R] B)
    (h : ∀ (x : (Sp R).GeomPt) (u : Sol x.rv B), u.comp f = u.comp g) : f = g :=
  Sol.equivAlgHom.symm.injective (ev_ext _ _ fun y => h _ (ev y (self R B)))
theorem of_map [Algebra.Etale R B] {f : ∀ x : (Sp R).GeomPt, Sol x.rv B → Sol x.rv A}
    (h : (sol R B).Map (sol R A) f) :
    ∃ g : A →ₐ[R] B, ∀ x u, u.comp g = f x u := by
  obtain ⟨s, hs⟩ := of_global
    (((spMap _).pull_map h).global (global_ev (self R B)))
  exact ⟨Sol.equivAlgHom s, sol_induction hs⟩
omit [Algebra.Etale R A] in
public def evalSelf (x : (Sp R).GeomPt) : Sol x.rv R := ⟨x.rv, fun _ => rfl⟩
theorem global_evalSelf : (sol R R).Global evalSelf := by
  have hu (x : (Sp R).GeomPt) (u : Sol x.rv R) : u = evalSelf x := Sol.ext u.commutes
  intro U
  refine (sol R R).locality fun x t => ?_
  obtain ⟨_, _, _, e, s, hs, -⟩ := (sol R R).exists_good_over t (evalSelf x)
  exact ⟨_, _, _, e, hs.congr (fun y _ => hu y _)⟩
theorem global_sol {s : ∀ x : (Sp R).GeomPt, Sol x.rv A} :
    (sol R A).Global s ↔ ∃ f : A →ₐ[R] R, ∀ x, (evalSelf x).comp f = s x := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := of_map (B := R) (f := fun x _ => s x) fun _ _ _ => h _
    exact ⟨f, fun x => hf x _⟩
  · rintro ⟨f, hf⟩
    rw [← funext hf]
    exact (map_sol_comp f).global global_evalSelf
end EtSite
namespace EtSite
variable [Algebra R A]
public def res [Algebra S B] {σ : R →+* S} (f : Sol ((algebraMap S B).comp σ) A)
    (x : (Sp S).GeomPt) (u : Sol x.rv B) : Sol (spMap σ x).rv A :=
  (f.map u.toRingHom).ofEq (Eq.trans
    (RingHom.ext fun r => u.commutes (σ r)) (x.rv_push σ).symm)
@[simp]
theorem res_apply [Algebra S B] {σ : R →+* S} (f : Sol ((algebraMap S B).comp σ) A)
    (x : (Sp S).GeomPt) (u : Sol x.rv B) (a) :
    res f x u a = u (f a) := rfl
theorem map_res [Algebra.Etale R A] [Algebra S B] [Algebra.Etale S B]
    {σ : R →+* S} (f : Sol ((algebraMap S B).comp σ) A) :
    (sol S B).Map ((spMap σ).pullSheets (sol R A)) (res f) := by
  have w : CommSq (Sp.map f.toRingHom) (affine S B).hom (affine R A).hom (Sp.map σ) :=
    ⟨(triangle f).trans (Sp.map_comp ..)⟩
  rw [map_sol_iff]
  refine ((spMap σ).pull_good (OverSite.square_good w) affGood_sol).congr fun x t => ?_
  have := DFunLike.congr_fun (t.up.rv_push f.toRingHom)
  exact Sol.ext this
variable [Algebra R S]
public def tensor (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra R S]
    (x : (Sp S).GeomPt) :
    Sol x.rv (S ⊗[R] A) ≃ Sol (spMap (algebraMap R S) x).rv A :=
  Sol.tensorEquiv.trans (solCast (x.rv_push _).symm)
@[simp] theorem tensor_apply (x : (Sp S).GeomPt) (u : Sol x.rv (S ⊗[R] A)) (a : A) :
    tensor R A x u a = u (1 ⊗ₜ a) := rfl
theorem map_tensor [Algebra.Etale R A] :
    (sol S (S ⊗[R] A)).Map ((spMap (algebraMap R S)).pullSheets (sol R A))
      (fun x => tensor R A x) := by
  let f : A →ₐ[R] S ⊗[R] A := Algebra.TensorProduct.includeRight
  exact map_res ((Sol.equivAlgHom.symm f).ofEq (IsScalarTower.algebraMap_eq R S _))
end EtSite
namespace Geom
variable {S T : Site}
public def sendLoop (f : Geom S T) (x : S.pt) : S.FPath x x →* T.FPath (f x) (f x) where
  toFun := f.sendPath
  map_one' := f.sendPath_refl x
  map_mul' _ _ := f.sendPath_trans _ _
theorem continuous_sendLoop (f : Geom S T) (x : S.pt) : Continuous (f.sendLoop x) :=
  f.continuous_sendPath
end Geom
public abbrev EtPath {X : Scheme.{0}} (x y : X.GeomPt) := (EtSite X).FPath x y
namespace Site.FPath
open EtSite
variable [ConnectedSpace (PrimeSpectrum R)]
variable {x y z : (EtSite (Sp R)).pt} {u v : (EtSite (Sp S)).pt} {σ : R →+* S}
variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
public def trSol (g : EtPath x y) : Sol x.rv A ≃ Sol y.rv A :=
  g.tr lisse_sol
theorem locallyConstant_trSol :
    IsLocallyConstant (fun g : EtPath x y => g.trSol (A := A)) :=
  locallyConstant_tr lisse_sol
@[simp] theorem trSol_refl : (.refl x : EtPath x x).trSol (A := A) = .refl _ :=
  tr_refl _ lisse_sol
@[simp]
theorem trSol_trans (g : EtPath x y) (k : EtPath y z) :
    (g.trans k).trSol (A := A) = g.trSol.trans k.trSol :=
  tr_trans _ _ lisse_sol
@[simp] theorem trSol_symm (g : EtPath x y) :
    g.symm.trSol (A := A) = g.trSol.symm :=
  tr_symm _ lisse_sol
theorem trSol_ev (g : EtPath u v) (s : Sol σ A) :
    ((spMap σ).sendPath g).trSol (ev u s) = ev v s := by
  rw [trSol, Geom.sendPath_tr]
  exact g.tr_global _ (global_ev s)
theorem trSol_evalSelf (g : EtPath x y) :
    g.trSol (evalSelf x) = evalSelf y :=
  g.tr_global lisse_sol global_evalSelf
theorem trSol_comp [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
    (g : EtPath x y) (s : Sol x.rv A) (f : B →ₐ[R] A) :
    g.trSol (s.comp f) = (g.trSol s).comp f :=
  g.tr_map lisse_sol lisse_sol (map_sol_comp f) s
variable [ConnectedSpace (PrimeSpectrum S)]
theorem trSol_res [Algebra S B] [Algebra.Etale S B] [Module.Finite S B]
    (g : EtPath u v) (s : Sol u.rv B) (f : Sol ((algebraMap S B).comp σ) A) :
    ((spMap σ).sendPath g).trSol (res f u s) = res f v (g.trSol s) := by
  rw [trSol, Geom.sendPath_tr]
  exact g.tr_map lisse_sol _ (map_res f) s
theorem trSol_tensor [Algebra R S] (g : EtPath u v) (s : Sol u.rv (S ⊗[R] A)) :
    ((spMap (algebraMap R S)).sendPath g).trSol (tensor R A u s) =
      tensor R A v (g.trSol s) := by
  rw [trSol, Geom.sendPath_tr]
  exact g.tr_map lisse_sol _ map_tensor s
end Site.FPath
namespace EtSite
open Site
variable [ConnectedSpace (PrimeSpectrum R)]
variable {x : (EtSite (Sp R)).pt}
theorem sp_preconnected (R : Type) [CommRing R] [PreconnectedSpace (PrimeSpectrum R)] :
    (EtSite (Sp R)).Preconnected := by
  have : PreconnectedSpace (Sp R) := inferInstanceAs (PreconnectedSpace (PrimeSpectrum R))
  exact preconnected _
theorem path_nonempty (x y : (Sp R).GeomPt) : Nonempty (EtPath x y) :=
  FPath.nonempty (sp_preconnected _) x y
variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
theorem fixed (s : Sol x.rv A) (h : ∀ g : EtPath x x, g.trSol s = s) :
    ∃ f : A →ₐ[R] R, (evalSelf x).comp f = s := by
  obtain ⟨t, ht, e⟩ := FPath.global_of_fixed (sp_preconnected _) lisse_sol s h
  obtain ⟨f, hf⟩ := global_sol.mp ht
  exact ⟨f, (hf x).trans e⟩
variable [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
theorem full (f : Sol x.rv B → Sol x.rv A)
    (h : ∀ g : EtPath x x, ∀ s, g.trSol (f s) = f (g.trSol s)) :
    ∃ m : A →ₐ[R] B, ∀ s, s.comp m = f s := by
  obtain ⟨t, ht, rfl⟩ := FPath.exists_map (sp_preconnected _) lisse_sol lisse_sol f h
  obtain ⟨m, hm⟩ := of_map ht
  exact ⟨m, hm x⟩
theorem faithful (f g : A →ₐ[R] B) (h : ∀ s : Sol x.rv B, s.comp f = s.comp g) :
    f = g := by
  have := FPath.map_unique (sp_preconnected _) lisse_sol lisse_sol
    (map_sol_comp f) (map_sol_comp g) (funext h)
  exact hom_ext _ _ (congr_fun₂ this)
theorem full_iso (e : Sol x.rv B ≃ Sol x.rv A)
    (h : ∀ g : EtPath x x, ∀ s, g.trSol (e s) = e (g.trSol s)) :
    ∃ m : A ≃ₐ[R] B, ∀ s, s.comp m.toAlgHom = e s := by
  obtain ⟨f, hf⟩ := full e h
  obtain ⟨g, hg⟩ := full e.symm fun k s =>
    e.injective (by rw [← h, e.apply_symm_apply, e.apply_symm_apply])
  have fg : f.comp g = .id .. := faithful (x := x) _ _ fun s =>
    show (s.comp f).comp g = s from by rw [hg, hf, e.symm_apply_apply]
  have gf : g.comp f = .id .. := faithful (x := x) _ _ fun s =>
    show (s.comp g).comp f = s from by rw [hf, hg, e.apply_symm_apply]
  exact ⟨.ofAlgHom f g fg gf, hf⟩
theorem mem_closure [Fact OAI.MT.M5] (H : Subgroup (EtPath x x)) (k : EtPath x x)
    (h : ∀ (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
      (s : Sol x.rv A), (∀ g ∈ H, g.trSol s = s) → k.trSol s = s) :
    k ∈ closure (H : Set (EtPath x x)) := by
  apply FPath.mem_closure_of_fixed (sp_preconnected _)
  intro M a ha v hv
  obtain ⟨A, _, _, _, _, e, he⟩ := (Fact.out (p := OAI.MT.M5)) ha
  have eq (g : EtPath x x) : g.trSol (e x v) = e x (g.tr ha v) :=
    g.tr_map ha lisse_sol he v
  apply (e x).injective
  rw [← eq]
  exact h _ _ fun g hg => by rw [eq, hv g hg]
theorem dense [Fact OAI.MT.M5] (H : Subgroup (EtPath x x))
    (h : ∀ (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
      (s : Sol x.rv A), (∀ g ∈ H, g.trSol s = s) →
        ∃ f : A →ₐ[R] R, (evalSelf x).comp f = s) :
    Dense (H : Set (EtPath x x)) := fun k => mem_closure H k fun A _ _ _ _ s hs => by
  obtain ⟨f, rfl⟩ := h A s hs
  rw [k.trSol_comp, k.trSol_evalSelf]
variable [ConnectedSpace (PrimeSpectrum S)]
theorem pull_fixed {σ : R →+* S} (y : (Sp S).GeomPt)
    (s : Sol (spMap σ y).rv A)
    (h : ∀ g : EtPath y y, ((spMap σ).sendPath g).trSol s = s) :
    ∃ t, ev y t = s := by
  simp only [FPath.trSol, Geom.sendPath_tr] at h
  obtain ⟨r, hr, rfl⟩ := FPath.global_of_fixed (sp_preconnected _) (lisse_sol.pull _) s h
  obtain ⟨t, ht⟩ := of_global hr
  exact ⟨t, ht y⟩
variable [Algebra R S]
end EtSite
namespace EtSite
open scoped Classical
open Site
variable [ConnectedSpace (PrimeSpectrum R)] {x : (EtSite (Sp R)).pt}
variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
theorem invariant_idem (P : Sol x.rv A → Prop)
    (h : ∀ (g : EtPath x x) s, P (g.trSol s) ↔ P s) :
    ∃ a : A, IsIdempotentElem a ∧
      ∀ y (g : EtPath x y) s, g.trSol s a = if P s then 1 else 0 := by
  obtain ⟨f, hf, eq⟩ := FPath.exists_map (sp_preconnected _) lisse_sol
    (Sheets.lisse_const _ Prop) P (fun g s => by rw [FPath.tr_const]; exact propext (h g s).symm)
  rw [map_sol_iff] at hf
  have hu : (Sheets.const (EtSite (Sp R)) Prop).AffGood (fun x (_ : Sol x.rv A) => True) :=
    Sheets.global_const _ _ _
  obtain ⟨a, idem, ea⟩ := hf.equalizer hu (Sheets.isLocal_const _ _)
  refine ⟨a, idem, fun y g s => ?_⟩
  have e := g.tr_map lisse_sol (Sheets.lisse_const _ Prop) (map_sol_iff.mpr hf) s
  rw [FPath.tr_const, eq, Equiv.refl_apply] at e
  rw [ea, FPath.trSol, ← e]
  simp
variable [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
open Algebra.TensorProduct (includeLeft includeRight)
theorem transfer_idem {I : Type*} [Fintype I] (b : Module.Basis I R A)
    (P : Sol x.rv A → Sol x.rv B → Prop)
    (h : ∀ (g : EtPath x x) s t, P (g.trSol s) (g.trSol t) ↔ P s t) :
    ∃ c : I → B, IsIdempotentElem (∑ i, c i ⊗ₜ[R] b i) ∧
      ∀ y (g : EtPath x y) s t,
        ∑ i, g.trSol t (c i) * g.trSol s (b i) = if P s t then 1 else 0 := by
  have : Algebra.Etale R (B ⊗[R] A) := .comp _ B _
  have : Module.Finite R (B ⊗[R] A) := .trans B _
  obtain ⟨J, hJ, e⟩ := invariant_idem (fun z : Sol x.rv (B ⊗[R] A) =>
    P (z.comp includeRight) (z.comp includeLeft)) (fun g z => by
      rw [← g.trSol_comp, ← g.trSol_comp]; exact h ..)
  let c := fun i => (b.baseChange B).repr J i
  have Jc : ∑ i, c i ⊗ₜ[R] b i = J := by
    simpa [c, smul_tmul'] using (b.baseChange B).sum_repr J
  refine ⟨c, by rw [Jc]; exact hJ, fun y g s t => ?_⟩
  obtain ⟨z, rfl, rfl⟩ := Sol.exists_tensor_pair t s
  rw [← e y g z, g.trSol_comp, g.trSol_comp, ← Jc]
  simp [← map_mul]
end EtSite
public structure EtRoot (R : Type) [CommRing R] where
  n : ℕ
  ne : n ≠ 0
  t : R
  t_unit : IsUnit t
  n_unit : IsUnit (n : R)
theorem _root_.OAI.NumberTheory.Transcendence.EtRoot.ext : ∀ {R : Type} {inst : CommRing.{0} R} {x y : OAI.NumberTheory.Transcendence.EtRoot R}, Eq.{1} x.n y.n → Eq.{1} x.t y.t → Eq.{1} x y := by intros; rename_i _x _y _h1 _h2; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.EtRoot.ext_iff : ∀ {R : Type} {inst : CommRing.{0} R} {x y : OAI.NumberTheory.Transcendence.EtRoot R}, Eq.{1} x y ↔ Eq.{1} x.n y.n ∧ Eq.{1} x.t y.t := by intros; refine ⟨by rintro rfl; simp, by rintro ⟨_h0, _h1⟩; exact _root_.OAI.NumberTheory.Transcendence.EtRoot.ext _h0 _h1⟩
namespace EtRoot
open Polynomial EtSite
theorem etale_adjoinRoot (f : R[X]) (hf : f.Monic) (h : f.Separable) :
    Algebra.Etale R (AdjoinRoot f) := by
  obtain ⟨a, b, e⟩ := h
  let P : StandardEtalePair R := ⟨f, hf, 1, b, a, 0, by rw [pow_zero, mul_comm, mul_comm f,
    add_comm, e]⟩
  have : IsLocalization.Away (1 : AdjoinRoot P.f)
      (Localization.Away (AdjoinRoot.mk P.f P.g)) := by
    rw [show P.g = 1 from rfl, map_one]
    infer_instance
  exact .of_equiv <| P.equivAwayAdjoinRoot.trans
    ((IsLocalization.atOne _ _).restrictScalars R).symm
variable (P : EtRoot R)
public def poly : R[X] := X ^ P.n - C P.t
theorem monic : P.poly.Monic := monic_X_pow_sub_C _ P.ne
theorem separable : P.poly.Separable := separable_X_pow_sub_C_unit P.t_unit.unit P.n_unit
public abbrev Alg := AdjoinRoot P.poly
public instance : Algebra.Etale R P.Alg := etale_adjoinRoot _ P.monic P.separable
public instance : Module.Finite R P.Alg := Module.Finite.of_basis (AdjoinRoot.powerBasis' P.monic).basis
public def root : P.Alg := AdjoinRoot.root P.poly
theorem root_pow : P.root ^ P.n = algebraMap R P.Alg P.t := by
  have h : eval₂ (algebraMap R P.Alg) P.root (X ^ P.n - C P.t) = 0 := AdjoinRoot.eval₂_root P.poly
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  exact sub_eq_zero.mp h
public def lift (σ : R →+* S) (a : S) (h : a ^ P.n = σ P.t) : Sol σ P.Alg :=
  ⟨AdjoinRoot.lift σ a (by simp [poly, h]), fun _ => AdjoinRoot.lift_of ..⟩
@[simp] theorem lift_root (σ : R →+* S) (a : S) (h) : P.lift σ a h P.root = a :=
  AdjoinRoot.lift_root (h := by simp [poly, h]) ..
public def equiv (σ : R →+* S) : Sol σ P.Alg ≃ {z : S // z ^ P.n = σ P.t} where
  toFun s := ⟨s P.root, by rw [← map_pow, root_pow, Sol.commutes]⟩
  invFun z := P.lift σ z z.property
  left_inv s := by
    let u := P.lift σ (s P.root) (by rw [← map_pow, root_pow, Sol.commutes])
    have : u.toRingHom = s.toRingHom :=
      AdjoinRoot.ringHom_ext (RingHom.ext fun r => (u.commutes r).trans (s.commutes r).symm)
        (P.lift_root ..)
    have := DFunLike.congr_fun this
    exact Sol.ext this
  right_inv z := Subtype.ext (P.lift_root ..)
public abbrev Roots (x : (EtSite (Sp R)).pt) := {z : x.Ω // z ^ P.n = x.rv P.t}
public def base (σ : R →+* S) : EtRoot S :=
  ⟨P.n, P.ne, σ P.t, P.t_unit.map σ, by rw [← map_natCast σ]; exact P.n_unit.map σ⟩
variable [ConnectedSpace (PrimeSpectrum R)] {x y z : (EtSite (Sp R)).pt}
public def tr (g : EtPath x y) : P.Roots x ≃ P.Roots y :=
  (P.equiv _).symm.trans (g.trSol.trans (P.equiv _))
@[simp] theorem tr_refl : P.tr (.refl x) = .refl _ := by ext; simp [tr]
@[simp] theorem tr_trans (g : EtPath x y) (k : EtPath y z) :
    P.tr (g.trans k) = (P.tr g).trans (P.tr k) := by ext; simp [tr]
theorem locallyConstant_tr : IsLocallyConstant (P.tr (x := x) (y := y)) :=
  Site.FPath.locallyConstant_trSol.comp (fun e => (P.equiv _).symm.trans (e.trans (P.equiv _)))
public def Moves (g : EtPath x y) (u : x.Ω) (v : y.Ω) : Prop :=
  ∃ s : Sol x.rv P.Alg, u = s P.root ∧ v = g.trSol s P.root
theorem moves_tr (g : EtPath x y) (u : P.Roots x) :
    P.Moves g u (P.tr g u) :=
  ⟨(P.equiv _).symm u, (P.lift_root _ _ u.2).symm, rfl⟩
variable {P} {g : EtPath x y} {u : x.Ω} {v : y.Ω}
theorem Moves.unique (h : P.Moves g u v) {v'} (h' : P.Moves g u v') : v = v' := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨s', e, rfl⟩ := h'
  obtain rfl : s = s' := (P.equiv _).injective (Subtype.ext e)
  rfl
theorem Moves.eq_tr (h : P.Moves g u v) {t : P.Roots x} (ht : t.val = u) :
    v = (P.tr g t).val :=
  h.unique (ht ▸ P.moves_tr g t)
theorem moves_of_sol (P : EtRoot R) (g : EtPath x y)
    [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
    (s : Sol x.rv A) (a : A) (h : a ^ P.n = algebraMap R A P.t) :
    P.Moves g (s a) (g.trSol s a) := by
  let f := Sol.equivAlgHom (P.lift _ a h)
  have e : f P.root = a := P.lift_root _ _ h
  exact ⟨s.comp f, by rw [Sol.comp_apply, e], by rw [g.trSol_comp, Sol.comp_apply, e]⟩
theorem Moves.pow (h : P.Moves g u v) (Q : EtRoot R) (k : ℕ)
    (hn : P.n = Q.n * k) (ht : P.t = Q.t) :
    Q.Moves g (u^k) (v^k) := by
  obtain ⟨s, rfl, rfl⟩ := h
  rw [← map_pow, ← map_pow]
  exact Q.moves_of_sol g s _ (by rw [← pow_mul', ← hn, root_pow, ht])
theorem Moves.mul {Q : EtRoot R} (h : P.Moves g u v) {u' v'} (h' : Q.Moves g u' v')
    (L : EtRoot R) (hn : P.n = L.n) (hn' : Q.n = L.n) (ht : P.t * Q.t = L.t) :
    L.Moves g (u * u') (v * v') := by
  have : Algebra.Etale R (P.Alg ⊗[R] Q.Alg) := .comp _ P.Alg _
  have : Module.Finite R (P.Alg ⊗[R] Q.Alg) := .trans P.Alg _
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  obtain ⟨z, rfl, rfl⟩ := Sol.exists_tensor_pair s t
  rw [g.trSol_comp, g.trSol_comp, Sol.comp_apply, Sol.comp_apply, Sol.comp_apply,
    Sol.comp_apply, ← map_mul, ← map_mul]
  exact L.moves_of_sol g z _ (by
    rw [mul_pow, ← map_pow, ← map_pow, ← hn, P.root_pow, hn, ← hn', Q.root_pow,
      AlgHom.commutes, AlgHom.commutes, ← map_mul, ht])
theorem Moves.eq_refl {u v : x.Ω} (h : P.Moves (.refl x) u v) : u = v := by
  obtain ⟨s, rfl, rfl⟩ := h
  simp
variable (P) {x' y' : (EtSite (Sp S)).pt}
theorem moves_ev (σ : R →+* S) (g : EtPath x' y') (a : S) (h : a ^ P.n = σ P.t) :
    P.Moves ((spMap σ).sendPath g) (x'.rv a) (y'.rv a) :=
  ⟨ev x' (P.lift _ a h), by rw [ev_apply, lift_root], by rw [g.trSol_ev, ev_apply, lift_root]⟩
theorem moves_base [ConnectedSpace (PrimeSpectrum S)] (σ : R →+* S) (g : EtPath x' y')
    {u v} (h : (P.base σ).Moves g u v) :
    P.Moves ((spMap σ).sendPath g) u v := by
  let Q := P.base σ
  let f := P.lift ((algebraMap S Q.Alg).comp σ) Q.root Q.root_pow
  have e : f P.root = Q.root := P.lift_root _ _ Q.root_pow
  obtain ⟨s, rfl, rfl⟩ := h
  exact ⟨res f _ s, by rw [res_apply, e], by rw [g.trSol_res, res_apply, e]⟩
end EtRoot
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.ArithmeticBridge ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge
open Set Function Topology
open scoped TensorProduct
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
section Descent
variable [Algebra k ℂ]
private def twist (σ : Gal(ℂ/k)) : ℂ ⊗[k] A →ₐ[k] ℂ ⊗[k] A :=
  Algebra.TensorProduct.map σ.toAlgHom (.id k A)
private lemma twist_mul (σ τ : Gal(ℂ/k)) (z : ℂ ⊗[k] A) :
    twist σ (twist τ z) = twist (σ*τ) z := by
  induction z with
  | zero => simp
  | add x y h g => rw [map_add, map_add, map_add, h, g]
  | tmul => simp [twist]
private lemma twist_one (z : ℂ ⊗[k] A) : twist 1 z = z := by
  induction z with
  | zero => simp
  | add x y h g => rw [map_add, h, g]
  | tmul => simp [twist]
private lemma descend (z : ℂ ⊗[k] A) (h : ∀ σ, twist σ z = z) :
    ∃ a : A, (1:ℂ) ⊗ₜ[k] a = z := by
  have := (algebraMap k ℂ).charZero
  let b := Module.Free.chooseBasis k A
  let d := b.baseChange ℂ
  have hb (i) (σ : Gal(ℂ/k)) (w : ℂ ⊗[k] A) :
      σ (d.repr w i) = d.repr (twist σ w) i := by
    induction w with
    | zero => simp
    | add _ _ e g => simp only [map_add, Finsupp.add_apply, e, g]
    | tmul => simp [d, twist]; rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, Algebra.smul_def]
  change z ∈ (Algebra.TensorProduct.includeRight : A →ₐ[k] ℂ ⊗[k] A).range
  rw [← d.linearCombination_repr z]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  apply sum_mem
  intro i _
  obtain ⟨r, e⟩ := IntermediateField.mem_bot.mp ((Fields.fixed_iff k (d.repr z i)).mp
    (fun σ => by rw [hb, h]))
  rw [← e, algebraMap_smul]
  rw [show d i = (1:ℂ) ⊗ₜ[k] b i by simp [d]]
  refine ⟨r • b i, ?_⟩
  simp
private def satIdeal (e : ℂ ⊗[k] A) : Ideal (ℂ ⊗[k] A) :=
  Ideal.span (range fun σ => twist σ e)
private lemma saturated [Algebra.FiniteType k A] (e : ℂ ⊗[k] A) (he : IsIdempotentElem e) :
    ∃ a : A, IsIdempotentElem a ∧ 1 ⊗ₜ a ∈ satIdeal e ∧ (1 ⊗ₜ a) * e = e := by
  have mem (σ) : twist σ e ∈ satIdeal e := Ideal.subset_span ⟨_, rfl⟩
  have h : satIdeal e ≤ satIdeal e * satIdeal e := by
    apply Ideal.span_le.mpr
    rintro _ ⟨σ, rfl⟩
    change twist σ e ∈ satIdeal e * satIdeal e
    exact (he.map (twist σ)).eq ▸ Ideal.mul_mem_mul (mem σ) (mem σ)
  have := Algebra.FiniteType.isNoetherianRing ℂ (ℂ ⊗[k] A)
  obtain ⟨r, hr, g⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul _ _
    (IsNoetherian.noetherian _) h
  simp only [smul_eq_mul] at g
  have t (σ) : twist σ r ∈ satIdeal e := by
    have : satIdeal e ≤ Ideal.comap (twist σ) (satIdeal e) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨τ, rfl⟩
      change twist σ (twist τ e) ∈ satIdeal e
      rw [twist_mul]
      exact mem _
    exact this hr
  obtain ⟨a, rfl⟩ := descend r (fun σ => by
    have := congrArg (twist σ) (g _ (t σ⁻¹))
    rwa [map_mul, twist_mul, mul_inv_cancel, twist_one, mul_comm, g _ (t σ)] at this)
  refine ⟨a, ?_, hr, g _ (by simpa only [twist_one] using mem 1)⟩
  apply Algebra.TensorProduct.includeRight_injective (algebraMap k ℂ).injective
  rw [map_mul]
  exact g _ hr
end Descent
variable {ι : k →+* ℂ}
lemma conjugate_joined [SmoothCurve k A] [CurveComponents]
    (x y : Sol ι A)
    (h : ∀ a, IsIdempotentElem a → x a = y a) :
    ∃ (σ : Gal(ℂ/ℚ)) (z : Sol ι A), Sol.Conj σ x z ∧ Joined z y := by
  let := ι.toAlgebra
  let f : Sol (RingHom.id ℂ) (ℂ ⊗[k] A) ≃ₜ Sol ι A := Sol.tensorHomeomorph
  have tm (w) (c : ℂ) (a : A) : f.symm w (c ⊗ₜ a) = c * w a :=
    w.extendTensor_tmul (σ:=RingHom.id ℂ) c a
  obtain ⟨e, he, cut⟩ := CurveComponents.cut (f.symm y)
  obtain ⟨a, ha, ma, g⟩ := saturated e he
  have h₁ : f.symm y e ≠ 0 := (cut _).mpr (.refl _)
  have h₂ : f.symm x (1 ⊗ₜ a) ≠ 0 := by
    rw [tm, h a ha, ← tm]
    exact left_ne_zero_of_mul (by rw [← map_mul, g]; exact h₁)
  obtain ⟨τ, hτ⟩ : ∃ τ : Gal(ℂ/k), f.symm x (twist τ e) ≠ 0 := by
    by_contra! k
    have : satIdeal e ≤ RingHom.ker (f.symm x).toRingHom :=
      Ideal.span_le.mpr (by rintro _ ⟨τ, rfl⟩; exact k τ)
    exact h₂ (this ma)
  have := ι.charZero
  let σ : Gal(ℂ/ℚ) := τ.symm.restrictScalars ℚ
  let z := Sol.conj σ (fun a => τ.symm.commutes a : ∀ a, σ (ι a) = ι a) x
  have tw (b) : f.symm x (twist τ b) = τ (f.symm z b) := by
    induction b with
    | zero => simp
    | add _ _ h g => simp only [map_add, h, g]
    | tmul c d =>
      have : τ (z d) = x d := τ.apply_symm_apply _
      simp [twist, tm, this]
  rw [tw, map_ne_zero_iff _ τ.injective] at hτ
  refine ⟨σ, z, fun _ => rfl, ?_⟩
  have j : Joined (f (f.symm z)) (f (f.symm y)) :=
    ⟨((cut _).mp hτ).symm.somePath.map f.continuous⟩
  simpa using j
variable (x : Sol ι A)
public structure Actions (G : Type*) [TopologicalSpace G] where
  act (B : FinEt k A) : G → Equiv.Perm (B.Fiber x)
  lc (B) (u) : IsLocallyConstant (fun g => act B g u)
  natural {B D} (f : D.carrier →ₐ[A] B.carrier) (g : G) (u : B.Fiber x) :
    act D g (u.comp f) = (act B g u).comp f
namespace Actions
variable {x} {G H : Type*} [TopologicalSpace G] [TopologicalSpace H]
    (r : Actions x G)
set_option maxHeartbeats 800000 in
lemma preserves_idempotent (B : FinEt k A) (g : G) (u : B.Fiber x)
    (a : B) (ha : IsIdempotentElem a) :
    u a = r.act B g u a := by
  have nz (a : B) (ha : IsIdempotentElem a) (h : u a ≠ 0) :
      r.act B g u a ≠ 0 := by
    have hu : IsUnit (u.toRingHom a) := isUnit_iff_ne_zero.mpr h
    let D : FinEt k A :=
      { carrier := Localization.Away a
        etale := Algebra.Etale.comp A B _
        finite := .of_surjective (IsScalarTower.toAlgHom A B _).toLinearMap
          (IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem a ha) }
    let i : B →ₐ[A] D := IsScalarTower.toAlgHom ..
    let v : D.Fiber x := ⟨IsLocalization.Away.lift a hu,
      fun b => by rw [← i.commutes]; exact (IsLocalization.Away.lift_eq ..).trans (u.commutes b)⟩
    rw [show u = v.comp i from Sol.ext fun b => (IsLocalization.Away.lift_eq a hu b).symm,
      r.natural]
    exact ((IsLocalization.Away.algebraMap_isUnit a).map (r.act D g v)).ne_zero
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map u) with h|h
  · have n := nz _ ha.one_sub (by simp [h])
    rw [map_sub, map_one, sub_ne_zero] at n
    exact h.trans ((IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map _)).resolve_right (Ne.symm n)).symm
  · exact h.trans ((IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map _)).resolve_left
      (nz a ha (by simp [h]))).symm
public def Complete : Prop :=
  ∀ (B : FinEt k A) (u v : B.Fiber x),
    (∀ a, IsIdempotentElem a → u a = v a) → ∃ g : G, r.act B g u = v
lemma exists_match [CompactSpace G] (c : r.Complete)
    (s : Actions x H) (h : H) : ∃ g : G, ∀ B, r.act B g = s.act B h := by
  let I := (B : FinEt k A) × B.Fiber x
  have : Nonempty I := ⟨FinEt.trivial k A, x.toRingHom, fun _ => rfl⟩
  let t (i : I) := {g | r.act i.1 g i.2 = s.act i.1 h i.2}
  have cn i : (t i).Nonempty := c _ _ _ (s.preserves_idempotent _ h _)
  have cl i : IsClosed (t i) := ((r.lc _ _).isClopen_fiber _).isClosed
  have d : Directed (· ⊇ ·) t := by
    have sub {B D : FinEt k A} (f : D →ₐ[A] B) (u : B.Fiber x) (v : D.Fiber x)
        (e : u.comp f = v) : t ⟨B, u⟩ ⊆ t ⟨D, v⟩ := by
      intro g (m : r.act B g u = s.act B h u)
      change r.act D g v = s.act D h v
      rw [← e, r.natural, s.natural, m]
    rintro ⟨B, u⟩ ⟨D, v⟩
    exact ⟨⟨B.tensor D, u.tensorLift v⟩,
      sub _ _ _ (Sol.tensorLift_comp_left u v),
      sub _ _ _ (Sol.tensorLift_comp_right u v)⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t d cn (fun i => (cl i).isCompact) cl
  exact ⟨g, fun B => Equiv.ext fun u => mem_iInter.mp hg ⟨B, u⟩⟩
end Actions
section Et
public abbrev point := OverPoint.ofRing x.toRingHom
public abbrev Γ := EtPath (point x) (point x)
public def cmp (B : FinEt k A) : Sol (point x).rv B ≃ B.Fiber x :=
  EtSite.solCast (OverPoint.rv_ofRing _)
variable [ConnectedSpace (PrimeSpectrum A)]
open Site.FPath
public def perm (B : FinEt k A) : Γ x →* Equiv.Perm (B.Fiber x) :=
  MonoidHom.mk' (fun g => (cmp x B).symm.trans (g.trSol.trans (cmp x B))) (by
    intro g h
    change (cmp x B).symm.trans ((h.trans g).trSol.trans _) = _
    rw [trSol_trans]
    ext; rfl)
lemma lc_perm (B : FinEt k A) : IsLocallyConstant (perm x B) :=
  locallyConstant_trSol.comp
    (fun e => (cmp x B).symm.trans (e.trans (cmp x B)))
public def et : Actions x (Γ x) where
  act B := perm x B
  lc B u := (lc_perm x B).comp (fun e => e u)
  natural {B D} f g u := congrArg (cmp x D) (trSol_comp g ((cmp x B).symm u) f)
lemma et_complete : (et x).Complete := by
  intro B u v h
  let P w := ∃ g, perm x B g u = w
  have inv (g) (w) : P w → P (perm x B g w) := by
    rintro ⟨k, rfl⟩
    exact ⟨g*k, by rw [map_mul]; rfl⟩
  have iff (g) (w) : P (perm x B g w) ↔ P w :=
    ⟨fun a => by simpa using inv g⁻¹ _ a, inv g w⟩
  obtain ⟨a, ha, d⟩ := EtSite.invariant_idem (x:=point x) (fun s => P (cmp x B s))
    (fun g s => iff g (cmp x B s))
  have k (w) : P w ↔ w a = 1 := by
    have e := d _ (.refl _) ((cmp x B).symm w)
    rw [trSol_refl, Equiv.refl_apply, Equiv.apply_symm_apply] at e
    change w a = _ at e
    rw [e]
    simp
  change P v
  rw [k, ← h a ha, ← k]
  exact ⟨1, by simp⟩
lemma full (B D : FinEt k A) (f : B.Fiber x → D.Fiber x)
    (hf : ∀ g u, perm x D g (f u) = f (perm x B g u)) :
    ∃ φ : D →ₐ[A] B, ∀ u : B.Fiber x, u.comp φ = f u := by
  obtain ⟨φ, h⟩ := EtSite.full (x:=point x)
    (fun s => (cmp x D).symm (f (cmp x B s)))
    (fun g s => congrArg (cmp x D).symm (hf g (cmp x B s)))
  exact ⟨φ, fun u => congrArg (cmp x D) (h ((cmp x B).symm u))⟩
end Et
section Pairs
public structure Pair where
  σ : Gal(ℂ/ℚ)
  fix : Sol.Conj σ x x
  p : ProPath x x
namespace Pair
variable {x}
public def key (g : Pair x) : GQ × ProPath x x := (galRes g.σ, g.p)
public instance : TopologicalSpace (Pair x) := .induced key inferInstance
lemma inducing : IsInducing (key (x:=x)) := ⟨rfl⟩
lemma continuous_p : Continuous (p (x:=x)) := inducing.continuous.snd
lemma continuous_σ : Continuous (galRes ∘ σ (x:=x)) := inducing.continuous.fst
lemma compact (hx : x.Algebraic) : CompactSpace (Pair x) := by
  let q (a : A) : qbar := ⟨x a, hx a⟩
  have e : range (key (x:=x)) = ⋂ a, {z | z.1 (q a) = q a} := by
    ext ⟨s, p⟩
    obtain ⟨σ, rfl⟩ := galRes_surjective s
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨g, m⟩ a
      rw [← show galRes g.σ = galRes σ from congrArg Prod.fst m]
      exact Subtype.ext ((coe_galRes ..).trans (g.fix a))
    · intro h
      exact ⟨⟨σ, fun a => (coe_galRes σ (q a)).symm.trans (congrArg Subtype.val (h a)), p⟩, rfl⟩
  constructor
  rw [inducing.isCompact_iff, image_univ, e]
  refine (isClosed_iInter fun a => ?_).isCompact
  have lc : IsLocallyConstant (fun s : GQ => s (q a)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr
      (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic _))
  exact ((lc.isClopen_fiber _).isClosed.preimage continuous_fst)
public def move (g : Pair x) (B : FinEt k A) : Equiv.Perm (B.Fiber x) :=
  (Sol.conj g.σ g.fix).trans (B.tr g.p)
public def family (hx : x.Algebraic) : Actions x (Pair x) where
  act B g := g.move B
  lc B u := by
    have c := (B.algebraic hx u).continuous_conj σ continuous_σ (fun g => g.fix)
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have j : ∀ᶠ g' in 𝓝 g, Sol.conj g'.σ g'.fix u = Sol.conj g.σ g.fix u :=
      c.tendsto g ((isOpen_discrete {Sol.conj g.σ g.fix u}).mem_nhds rfl)
    filter_upwards [j,
      (continuous_p.tendsto g).eventually ((IsLocallyConstant.iff_eventually_eq _).mp
        (B.lc _ _ (Sol.conj g.σ g.fix u)) g.p)]
      with g' h h'
    change B.tr g'.p (Sol.conj g'.σ g'.fix u) = _
    rw [h]
    exact h'
  natural f g u := FinEt.tr_comp f g.p (Sol.conj g.σ g.fix u)
lemma complete [SmoothCurve k A] [CurveComponents]
    (a : Sol (RingHom.id k) A) (hx : (a.extend ι).Algebraic) : (family hx).Complete := by
  intro B u v h
  obtain ⟨σ, z, c, j⟩ := conjugate_joined (B.point u) (B.point v) h
  have ha := a.conj_extend c.base
  rw [show z = B.point (Sol.conj σ ha u) from Sol.ext (fun b => (c b).symm)] at j
  obtain ⟨p, hp⟩ := (B.exists_tr_iff _ _).mpr j
  exact ⟨⟨σ, ha, p⟩, hp⟩
lemma sigma_eq (g h : Pair x) (e : ∀ B, g.move B = h.move B) : galRes g.σ = galRes h.σ := by
  have := ι.charZero
  let := ι.toAlgebra
  refine AlgEquiv.ext (fun z => Subtype.ext ?_)
  rw [coe_galRes, coe_galRes]
  have hz : IsIntegral k (z:ℂ) :=
    ((mem_algebraicClosure_iff.mp z.property).isIntegral.tower_top)
  let L := IntermediateField.adjoin k ({(z:ℂ)} : Set ℂ)
  have : Module.Finite k L := IntermediateField.adjoin.finiteDimensional hz
  have : Algebra.Etale k L :=
    .mk ((Algebra.FormallyEtale.iff_isSeparable ..).mpr inferInstance)
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance)
  let B : FinEt k A := { carrier := A ⊗[k] L }
  let w : Sol ι (A ⊗[k] L) := x.tensorLift (Sol.equivAlgHom.symm L.val)
  let u : B.Fiber x := ⟨w.toRingHom, fun b => by
    change w (b ⊗ₜ 1) = x b
    simp [w]⟩
  let z' : L := ⟨_, IntermediateField.subset_adjoin k _ rfl⟩
  let r : L →ₐ[k] B := Algebra.TensorProduct.includeRight
  let f : Sol ι B → Sol ι L := fun s => s.comp r
  have fc : Continuous f := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
  have : Finite (Sol ι L) := Finite.of_equiv (L →ₐ[k] ℂ) Sol.equivAlgHom.symm
  have mv (d : Pair x) : d.move B u (r z') = d.σ z := by
    have j : Joined (B.point (Sol.conj d.σ d.fix u)) (B.point (d.move B u)) :=
      (B.exists_tr_iff ..).mp ⟨d.p, rfl⟩
    have eq := (isPreconnected_range (j.somePath.map fc).continuous).subsingleton
      ⟨0, (j.somePath.map fc).source⟩ ⟨1, (j.somePath.map fc).target⟩
    have : w (r z') = z := by
      change w (1 ⊗ₜ z') = _
      rw [show w = _ from rfl, Sol.tensorLift_tmul, map_one, one_mul]
      rfl
    exact (DFunLike.congr_fun eq.symm z').trans (congrArg d.σ this)
  rw [← mv, ← mv, e]
variable [ProGalois] [SmoothCurve k A]
lemma p_eq (hx : x.Algebraic) (g h : Pair x) (e : ∀ B, g.move B = h.move B) : g.p = h.p := by
  apply ProPath.finite_ext
  intro B v
  obtain ⟨u, rfl⟩ := (Sol.conj g.σ g.fix).surjective v
  change g.move B u = _
  rw [e, (show Sol.conj g.σ g.fix u = Sol.conj h.σ h.fix u from
    (Sol.Conj.of_galRes_eq (B.algebraic hx _) (.conj h.σ h.fix u) (sigma_eq g h e)).conj_eq)]
  rfl
public def mul (g h : Pair x) : Pair x :=
  ⟨g.σ*h.σ, h.fix.trans g.fix, (ProPath.gal g.σ g.fix g.fix h.p).trans g.p⟩
lemma move_mul (g h : Pair x) (B) : (g.mul h).move B = g.move B * h.move B := by
  ext1 u
  change B.tr ((ProPath.gal g.σ g.fix g.fix h.p).trans g.p)
      (Sol.conj g.σ g.fix (Sol.conj h.σ h.fix u)) =
    B.tr g.p (Sol.conj g.σ g.fix (B.tr h.p _))
  rw [B.tr_trans, (ProPath.galRel ..).tr_conj]
end Pair
variable [ConnectedSpace (PrimeSpectrum A)] {x}
public def Match (g : Pair x) (γ : Γ x) : Prop := ∀ B, g.move B = perm x B γ
lemma Pair.exists_match (hx : x.Algebraic) (g : Pair x) : ∃ γ, Match g γ := by
  obtain ⟨γ, e⟩ := (et x).exists_match (et_complete x) (Pair.family hx) g
  exact ⟨γ, fun B => (e B).symm⟩
variable [SmoothCurve k A] [CurveComponents] [NumberField k]
  (a : Sol (RingHom.id k) A)
lemma exists_match (γ : Γ (a.extend ι)) : ∃ g, Match g γ := by
  have hx := a.algebraic_extend ι
  have := Pair.compact hx
  exact (Pair.family hx).exists_match (Pair.complete a hx) (et _) γ
variable [ProGalois]
lemma descend_pair {H : Type} [Group H]
    (f : Pair (a.extend ι) → H) (c : IsLocallyConstant f)
    (mul : ∀ g h, f (g.mul h) = f g * f h)
    (ext : ∀ g h, galRes g.σ = galRes h.σ → g.p = h.p → f g = f h) :
    ∃ r : Γ (a.extend ι) →* H, IsLocallyConstant r ∧ ∀ g γ, Match g γ → f g = r γ := by
  have hx := a.algebraic_extend ι
  have := Pair.compact hx
  choose p hp using exists_match (ι:=ι) a
  have eq g γ (m : Match g γ) : f g = f (p γ) :=
    have e B := (m B).trans (hp γ B).symm
    ext _ _ (Pair.sigma_eq _ _ e) (Pair.p_eq hx _ _ e)
  refine ⟨MonoidHom.mk' (f ∘ p) ?_, ?_, eq⟩
  · intro γ δ
    simp only [comp_apply]
    rw [← mul, eq ((p γ).mul (p δ)) (γ*δ) (by intro B; rw [Pair.move_mul, hp γ B, hp δ B, map_mul])]
  · change IsLocallyConstant (f ∘ p)
    have cl : IsClosed {z : Pair (a.extend ι) × Γ (a.extend ι) | Match z.1 z.2} := by
      simp only [Match, Equiv.ext_iff, ofPred_forall]
      refine isClosed_iInter fun B => isClosed_iInter fun u => isClosed_eq ?_ ?_
      · exact ((Pair.family hx).lc B u).continuous.comp continuous_fst
      · exact ((lc_perm _ B).comp (fun e => e u)).continuous.comp continuous_snd
    intro s
    rw [← isClosed_compl_iff, ← preimage_compl]
    have e : (f ∘ p) ⁻¹' sᶜ = Prod.snd '' ({z | Match z.1 z.2} ∩ Prod.fst ⁻¹' (f ⁻¹' sᶜ)) :=
      Subset.antisymm (fun γ h => ⟨(p γ, γ), ⟨hp γ, h⟩, rfl⟩) (by
        rintro _ ⟨⟨g, γ⟩, ⟨m, n⟩, rfl⟩
        change f (p γ) ∈ sᶜ
        rw [← eq g γ m]
        exact n)
    rw [e]
    have k : IsClosed (f ⁻¹' sᶜ) := (c s).isClosed_compl
    exact ((cl.inter (k.preimage continuous_fst)).isCompact.image continuous_snd).isClosed
end Pairs
lemma perm_as_tr [CurveComponents] [IsAlgClosed k] [SmoothCurve k A]
    [ConnectedSpace (PrimeSpectrum A)] (γ : Γ x) :
    ∃ p : ProPath x x, ∀ B, perm x B γ = B.tr p := by
  obtain ⟨p, h⟩ := ProPath.exists_tr_of_natural (x:=x) (y:=x)
    (fun B => perm x B γ) (fun _ _ f u => (et x).natural f γ u)
  exact ⟨p, fun B => Equiv.ext (fun u => (h B u).symm)⟩
end OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge
end
end
end


namespace OAI.MT
public def M18 : Prop := ∀ {k A : Type} [Field k] [CommRing A] [Algebra k A] {ι : k →+* ℂ} (x : OAI.NumberTheory.Transcendence.Sol ι A) [ConnectedSpace (PrimeSpectrum A)] {I : Type} [Finite I] (r : OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Γ x →* Equiv.Perm I), IsLocallyConstant r → ∃ (B : OAI.NumberTheory.Transcendence.Curves.FinEt k A) (e : B.Fiber x ≃ I), ∀ g u, e (OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.perm x B g u) = r g (e u)
end OAI.MT

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.FiniteLabels ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.FiniteLabels
open Set Function Topology Matrix
open ArithmeticBridge Series
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {ι ι' ι'' : k →+* ℂ}
public structure Arrow (x : Sol ι A) (y : Sol ι' A) where
  σ : Gal(ℂ/ℚ)
  mid : Sol ι' A
  conj : Sol.Conj σ x mid
  p : ProPath mid y
variable {x : Sol ι A} {y : Sol ι' A} {z : Sol ι'' A}
public def Arrow.act (f : Arrow x y) (B : FinEt k A) : B.Fiber x ≃ B.Fiber y :=
  (Sol.conj f.σ f.conj).trans (B.tr f.p)
variable {α : Type} [Finite α] [DecidableEq α]
public abbrev GroupMat (α : Type) [Finite α] [DecidableEq α] (n m : ℕ) :=
  GL (Word α n) (ZMod m)
variable (a : Sol (RingHom.id k) A) (n m : ℕ) [NeZero m]
    (b : PathBasis (Sol ι A) α) (b' : PathBasis (Sol ι' A) α)
    (b'' : PathBasis (Sol ι'' A) α)
public def mat (f : Arrow x y) : GroupMat α n m :=
  labelGL (b'.proLabel (ZMod m) n f.p) *
    GeneralLinearGroup.map (ZHat.mod m)
      (b.galMatrix n b' (a.extend ι) x (a.extend ι') f.mid f.σ)
variable [SmoothCurve k A] [ProGalois]
public def thenArrow (f : Arrow x y) (g : Arrow y z)
    (w : Sol ι'' A) (hw : Sol.Conj g.σ f.mid w) : Arrow x z :=
  ⟨_, w, f.conj.trans hw, (ProPath.gal g.σ hw g.conj f.p).trans g.p⟩
lemma act_thenArrow (f : Arrow x y) (g : Arrow y z)
    (w : Sol ι'' A) (hw : Sol.Conj g.σ f.mid w) (B) (u : B.Fiber x) :
    (thenArrow f g w hw).act B u = g.act B (f.act B u) := by
  change B.tr ((ProPath.gal g.σ hw g.conj f.p).trans g.p)
      (Sol.conj g.σ hw (Sol.conj f.σ f.conj u)) = _
  rw [B.tr_trans, (ProPath.galRel ..).tr_conj]
  rfl
lemma mat_thenArrow (f : Arrow x y) (g : Arrow y z)
    (w : Sol ι'' A) (hw : Sol.Conj g.σ f.mid w) :
    mat a n m b b'' (thenArrow f g w hw) = mat a n m b' b'' g * mat a n m b b' f := by
  have e := a.conj_extend g.conj.base
  have tr := b'.mod_galMatrix_transport n b'' m e (ProPath.galRel g.σ hw g.conj f.p)
  simp only [mat, thenArrow, PathBasis.proLabel_trans]
  rw [b.galMatrix_mul n b' b'' (a.conj_extend f.conj.base) f.conj e hw,
    map_mul, map_mul, mul_assoc, ← mul_assoc _ _ (GeneralLinearGroup.map _ (b.galMatrix ..)), ← tr]
  simp only [mul_assoc]
variable [NumberField k]
omit [ProGalois] in
lemma conjugate (ι ι' : k →+* ℂ) : ∃ σ : Gal(ℂ/ℚ), ∀ t, σ (ι t) = ι' t := by
  let i : k →ₐ[ℚ] ℂ := ⟨ι, by simp⟩
  let j : k →ₐ[ℚ] ℂ := ⟨ι', by simp⟩
  let e : k ≃ₐ[ℚ] i.fieldRange := AlgEquiv.ofInjectiveField i
  obtain ⟨σ, h⟩ := Fields.exists_extend (j.comp e.symm.toAlgHom)
    (.inl (by erw [← e.trdeg_eq, trdeg_eq_zero]; exact Cardinal.aleph0_pos))
  exact ⟨σ, fun t => (h (e t)).trans (congrArg j (e.symm_apply_apply _))⟩
omit [ProGalois] [Finite α] [DecidableEq α] [SmoothCurve k A] in
include b' in
lemma arrow_nonempty : Nonempty (Arrow x y) := by
  obtain ⟨σ, h⟩ := conjugate ι ι'
  exact ⟨σ, Sol.conj σ h x, Sol.Conj.conj σ h x, .of (b'.refPath _ _)⟩
public def loop (g : Pair x) : Arrow x x := ⟨g.σ, x, g.fix, g.p⟩
variable [ConnectedSpace (PrimeSpectrum A)] [CurveComponents]
lemma etRep :
    ∃ r : Γ (a.extend ι) →* GroupMat α n m, IsLocallyConstant r ∧
      ∀ g γ, Match g γ → mat a n m b b (loop g) = r γ := by
  apply descend_pair
  · unfold mat loop
    have hx := a.algebraic_extend ι
    have gp := b.continuous_galMatrix n b hx hx (fun g => g.fix) (fun g => g.fix) Pair.continuous_σ
    intro s
    apply IsOpen.preimage _ (isOpen_discrete s)
    apply Continuous.mul
    · exact continuous_of_discreteTopology.comp (b.continuous_proLabel.comp Pair.continuous_p)
    · apply PathBasis.embedding_units.continuous_iff.mpr
      exact (Units.continuous_val.comp gp).matrix_map (ZHat.continuous_mod m)
  · intro g h
    exact mat_thenArrow a n m b b b (loop h) (loop g) _ g.fix
  · intro g h e hp
    have hx := a.algebraic_extend ι
    simp only [mat, loop, b.galMatrix_ext n b hx hx g.fix g.fix e, hp]
variable {X J : Type}
omit [NumberField k] [SmoothCurve k A] [CurveComponents] [ProGalois]
  [ConnectedSpace (PrimeSpectrum A)] in
lemma restrict_perm [Finite J] (i : J ↪ X) (p : Equiv.Perm X)
    (h : ∀ j, p (i j) ∈ range i) :
    ∃ e : Equiv.Perm J, ∀ j, i (e j) = p (i j) := by
  choose f hf using h
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
    intro a b he; apply i.injective; apply p.injective; rw [← hf, ← hf, he])), hf⟩
omit [NumberField k] [SmoothCurve k A] [CurveComponents] [ProGalois] in
lemma realize_sub [Fact OAI.MT.M18] [Finite J] (i : J ↪ X) (r : Γ x →* Equiv.Perm X)
    (hc : IsLocallyConstant r) (h : ∀ γ j, r γ (i j) ∈ range i) :
    ∃ (B : FinEt k A) (e : B.Fiber x ≃ J),
      ∀ γ u, i (e (perm x B γ u)) = r γ (i (e u)) := by
  choose p hp using fun γ => restrict_perm i (r γ) (h γ)
  let d : Γ x →* Equiv.Perm J := MonoidHom.mk' p (by
    intro γ δ
    exact Equiv.ext fun j => i.injective (by rw [hp, Equiv.Perm.mul_apply, hp, hp, map_mul]; rfl))
  have lc : IsLocallyConstant p := by
    rw [IsLocallyConstant.iff_eventually_eq] at *
    intro γ
    filter_upwards [hc γ] with δ h
    exact Equiv.ext fun j => i.injective (by rw [hp, hp, h])
  obtain ⟨B, e, m⟩ := (Fact.out (p := OAI.MT.M18)) x d lc
  exact ⟨B, e, fun γ u => by rw [m]; exact hp γ _⟩
public def Stable (i : J ↪ X) (r : GroupMat α n m →* Equiv.Perm X) : Prop :=
  ∀ {ι ι'} (b : PathBasis (Sol ι A) α) (b' : PathBasis (Sol ι' A) α)
    {x : Sol ι A} {y : Sol ι' A} (f : Arrow x y) (j : J),
    r (mat a n m b b' f) (i j) ∈ range i
lemma label_base [Fact OAI.MT.M18] [Finite J] (i : J ↪ X) (r : GroupMat α n m →* Equiv.Perm X)
    (h : Stable a n m i r) :
    ∃ (B : FinEt k A) (e : B.Fiber (a.extend ι) ≃ J),
      ∀ f : Arrow (a.extend ι) (a.extend ι), ∀ u,
        i (e (f.act B u)) = r (mat a n m b b f) (i (e u)) := by
  obtain ⟨d, lc, hd⟩ := etRep a n m b
  obtain ⟨B, e, g⟩ := realize_sub i (r.comp d) (lc.comp r) (by
    intro γ j
    obtain ⟨p, hp⟩ := exists_match a γ
    rw [MonoidHom.comp_apply, ← hd p γ hp]
    exact h b b _ j)
  refine ⟨B, e, ?_⟩
  rintro ⟨σ, w, t, p⟩ u
  have e' : w = a.extend ι := Sol.ext (fun z => (t z).symm.trans (a.conj_extend t.base z))
  subst w
  let q : Pair (a.extend ι) := ⟨σ, t, p⟩
  obtain ⟨γ, hm⟩ := Pair.exists_match (a.algebraic_extend ι) q
  change i (e (q.move B u)) = r (mat a n m b b (loop q)) _
  rw [hd q γ hm, hm B]
  exact g _ _
lemma labels [Fact OAI.MT.M18] [Finite J] (i : J ↪ X) (r : GroupMat α n m →* Equiv.Perm X)
    (h : Stable a n m i r)
    (b₀ : PathBasis (Sol ι A) α) :
    ∃ (B : FinEt k A) (e : ∀ {s} (_ : PathBasis (Sol s A) α) (x : Sol s A), B.Fiber x ≃ J),
      ∀ {s t} (b : PathBasis (Sol s A) α) (b' : PathBasis (Sol t A) α)
        {x : Sol s A} {y : Sol t A} (f : Arrow x y) (u),
        i (e b' y (f.act B u)) = r (mat a n m b b' f) (i (e b x u)) := by
  obtain ⟨B, d, hd⟩ := label_base a n m b₀ i r h
  have step {s} (b : PathBasis (Sol s A) α) (x : Sol s A) :
      ∃ e : B.Fiber x ≃ J, ∀ f : Arrow (a.extend ι) x, ∀ u,
        i (e (f.act B u)) = r (mat a n m b₀ b f) (i (d u)) := by
    obtain ⟨g⟩ : Nonempty (Arrow x (a.extend ι)) := arrow_nonempty b₀
    obtain ⟨p, hp⟩ := restrict_perm i _ (h b b₀ g)
    refine ⟨(g.act B).trans (d.trans p.symm), fun f u => ?_⟩
    apply (r (mat a n m b b₀ g)).injective
    have k := hd (thenArrow f g _ (Sol.Conj.conj _ g.conj.base _)) u
    rw [mat_thenArrow a n m b₀ b b₀, act_thenArrow, map_mul] at k
    rwa [← hp, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  choose e he using fun {s} => @step s
  refine ⟨B, e, ?_⟩
  intro s t b b' x y f u
  obtain ⟨g⟩ : Nonempty (Arrow (a.extend ι) x) := arrow_nonempty b
  obtain ⟨u, rfl⟩ := (g.act B).surjective u
  have k := he b' y (thenArrow g f _ (Sol.Conj.conj _ f.conj.base _)) u
  rw [act_thenArrow, mat_thenArrow a n m b₀ b b', map_mul] at k
  rw [he b x]
  exact k
public structure FrameTag (a : Sol (RingHom.id k) A)
    (α : Type) [Finite α] [DecidableEq α] (n m : ℕ) [NeZero m] (B : FinEt k A) where
  label {s} (c : PathBasis (Sol s A) α) (x : Sol s A) : B.Fiber x ≃ GroupMat α n m
  rule {s t} (b : PathBasis (Sol s A) α) (b' : PathBasis (Sol t A) α)
      {x : Sol s A} {y : Sol t A} (f : Arrow x y) (u) :
    label b' y (f.act B u) = mat a n m b b' f * label b x u
include b in
lemma exists_frameTag [Fact OAI.MT.M18] : ∃ B, Nonempty (FrameTag a α n m B) := by
  let r := MulAction.toPermHom (GroupMat α n m) (GroupMat α n m)
  obtain ⟨B, e, h⟩ := labels a n m (Embedding.refl _) r
    (by intro _ _ _ _ _ _ _ _; exact ⟨_, rfl⟩) b
  exact ⟨B, ⟨e, @h⟩⟩
public structure PathTag (a : Sol (RingHom.id k) A)
    (α : Type) [Finite α] [DecidableEq α] (n m : ℕ) [NeZero m] (B : FinEt k A) where
  label {s} (c : PathBasis (Sol s A) α) (x : Sol s A) : B.Fiber x ≃ magnusImage (ZMod m) α n
  rule {s t} (b : PathBasis (Sol s A) α) (b' : PathBasis (Sol t A) α)
      {x : Sol s A} {y : Sol t A} (f : Arrow x y) (u) :
    (label b' y (f.act B u)).val.coeff = (mat a n m b b' f).val *ᵥ (label b x u).val.coeff
include b in
lemma exists_pathTag [Fact OAI.MT.M18] : ∃ B, Nonempty (PathTag a α n m B) := by
  let r := MulAction.toPermHom (GroupMat α n m) (Word α n → ZMod m)
  let i : magnusImage (ZMod m) α n ↪ (Word α n → ZMod m) :=
    ⟨fun j => j.val.coeff, fun _ _ h => Subtype.ext (coeff_injective h)⟩
  have st : Stable a n m i r := by
    intro s t d d' x y f j
    obtain ⟨p, rfl⟩ := d.proLabel_surjective (x:=a.extend s) (y:=x) j
    have c := a.conj_extend f.conj.base
    refine ⟨d'.proLabel _ _ ((ProPath.gal _ c f.conj p).trans f.p), ?_⟩
    change (d'.proBetti (ZMod m) n _).coeff = (mat a n m d d' f).val *ᵥ (d.proBetti _ _ p).coeff
    rw [d'.proBetti_trans, mat, Units.val_mul, ← mulVec_mulVec,
      d.mod_galMatrix_proBetti n d' m (ProPath.galRel _ c f.conj p), labelGL_val, leftMatrix_mulVec]
    rfl
  obtain ⟨B, e, h⟩ := labels a n m i r st b
  exact ⟨B, ⟨e, @h⟩⟩
omit [NumberField k] [ConnectedSpace (PrimeSpectrum A)] [CurveComponents]
namespace PathTag
variable {a n m} {B : FinEt k A}
    (T : PathTag a α n m B)
lemma tr {z : Sol ι A} (p : ProPath x z) (u) :
    T.label b z (B.tr p u) = b.proLabel (ZMod m) n p * T.label b x u := by
  have h := T.rule b b ⟨1, x, .one _, p⟩ u
  simp only [mat, PathBasis.galMatrix_one, map_one, mul_one, labelGL_val, leftMatrix_mulVec] at h
  exact Subtype.ext (coeff_injective h)
omit [SmoothCurve k A] [ProGalois] in
lemma conj {σ : Gal(ℂ/ℚ)} {u : B.Fiber x} {v : B.Fiber y} (c : Sol.Conj σ u v) :
    (T.label b' y v).val.coeff =
      (GeneralLinearGroup.map (ZHat.mod m)
        (b.galMatrix n b' (a.extend ι) x (a.extend ι') y σ)).val *ᵥ
          (T.label b x u).val.coeff := by
  have h := T.rule b b' ⟨σ, y, c.base, .refl y⟩ u
  simp only [Arrow.act, Equiv.trans_apply, B.tr_refl, Equiv.refl_apply,
    mat, b'.proLabel_refl, map_one, one_mul] at h
  rwa [c.conj_eq] at h
end PathTag
namespace FrameTag
variable {a n m} {B : FinEt k A}
    (T : FrameTag a α n m B)
public def tag (u : Sol ι B) : GroupMat α n m :=
  T.label b (B.proj ι u) (B.fiberEquiv _ ⟨u, rfl⟩)
omit [SmoothCurve k A] [ProGalois] in
lemma bijective : Bijective fun u => (B.proj ι u, T.tag b u) := by
  have aux (x) (u) (h : B.proj ι u = x) :
      T.tag b u = T.label b x (B.fiberEquiv _ ⟨u, h⟩) := by
    subst x
    rfl
  constructor
  · intro u v h
    have hu : B.proj ι u = B.proj ι v := congrArg Prod.fst h
    have k : T.tag b u = T.tag b v := congrArg Prod.snd h
    rw [aux _ u hu, aux _ v rfl] at k
    exact congrArg Subtype.val ((B.fiberEquiv _).injective ((T.label b _).injective k))
  · rintro ⟨x, g⟩
    obtain ⟨u, rfl⟩ := (T.label b x).surjective g
    obtain ⟨⟨w, h⟩, rfl⟩ := (B.fiberEquiv _).surjective u
    exact ⟨w, Prod.ext h (aux _ _ h)⟩
lemma tag_tr {u v : Sol ι B} (p : ProPath u v) :
    T.tag b v = labelGL (b.proLabel (ZMod m) n (p.map (B.proj ι))) * T.tag b u := by
  have h := T.rule b b ⟨1, _, .one _, p.map (B.proj ι)⟩ (B.fiberEquiv _ ⟨u, rfl⟩)
  simp only [mat, b.galMatrix_one, map_one, mul_one] at h
  have e : (Arrow.mk 1 _ (.one (B.proj ι u)) (p.map (B.proj ι))).act B
      (B.fiberEquiv _ ⟨u, rfl⟩) = B.fiberEquiv _ ⟨v, rfl⟩ :=
    (B.tr_eq_iff _ (B.fiberEquiv _ ⟨u, rfl⟩) _).mpr ⟨p, rfl⟩
  rw [e] at h
  exact h
omit [SmoothCurve k A] [ProGalois] in
lemma tag_conj {σ : Gal(ℂ/ℚ)} {u : Sol ι B} {v : Sol ι' B}
    (c : Sol.Conj σ u v) :
    T.tag b' v = GeneralLinearGroup.map (ZHat.mod m)
      (b.galMatrix n b' (a.extend ι) (B.proj ι u) (a.extend ι') (B.proj ι' v) σ) * T.tag b u := by
  have c' : Sol.Conj σ (B.fiberEquiv _ ⟨u, rfl⟩) (B.fiberEquiv _ ⟨v, rfl⟩) := c
  have h := T.rule b b' ⟨_, _, c'.base, .refl _⟩ (B.fiberEquiv _ ⟨u, rfl⟩)
  simp only [Arrow.act, Equiv.trans_apply, B.tr_refl, Equiv.refl_apply,
    mat, b'.proLabel_refl, map_one, one_mul] at h
  rw [c'.conj_eq] at h
  exact h
end FrameTag
end OAI.NumberTheory.Transcendence.Curves.FiniteLabels
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.RCost.SplitDiagonal ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Module Function
open scoped TensorProduct
variable {k : Type} [Field k] {L : Line k} {A T : Cover L}
namespace Cover
section Casimir
variable {J : Type} [Fintype J] (b : Basis J L.R A)
public def casimir (g g' : A →ₐ[L.R] T) : T :=
  ∑ j, g (b j) * g' (A.traceDual b j)
theorem casimir_idempotent (g g' : A →ₐ[L.R] T) :
    IsIdempotentElem (casimir b g g') :=
  (A.dual b).idempotent (Sol.equivAlgHom.symm g) (Sol.equivAlgHom.symm g')
theorem casimir_self (g : A →ₐ[L.R] T) : casimir b g g = 1 :=
  (A.dual b).dot_self (Sol.equivAlgHom.symm g)
theorem point_casimir_zero_iff {K : Type} [CommRing K] [IsDomain K]
    {ι : k →+* K} {z : K} (p : T.Fiber ι z) (g g' : A →ₐ[L.R] T) :
    p.val (casimir b g g') = 0 ↔ pullFiber g p ≠ pullFiber g' p := by
  have hz : IsUnit (L.d.eval₂ ι z) := p.property ▸ T.eval_isUnit p.val
  let e := A.fiberEquiv z hz
  rw [← e.injective.ne_iff]
  simp only [casimir, map_sum, map_mul]
  change ∑ j, (e (pullFiber g p)) (b j) * (e (pullFiber g' p)) (A.traceDual b j)
    = 0 ↔ _
  constructor
  · intro h h'
    rw [h', (A.dual b).dot_self] at h
    exact one_ne_zero h
  · exact (A.dual b).dot_zero
end Casimir
variable {I : Type*} {f : I → A →ₐ[L.R] T}
theorem Splits.casimir [DecidableEq I] (h : Splits f)
    {J : Type} [Fintype J] (b : Basis J L.R A) (i i' : I) :
    ∑ j, f i (b j) * f i' (A.traceDual b j) = if i = i' then 1 else 0 := by
  split
  next e => subst i'; exact casimir_self ..
  next e =>
    apply T.pt_ext (algebraMap k (AlgebraicClosure k))
    intro p
    rw [map_zero]
    exact (point_casimir_zero_iff b ⟨p,rfl⟩ ..).mpr ((h ⟨p,rfl⟩).injective.ne e)
variable [Fintype I]
theorem Splits.of_fiber_split {K : Type} [CommRing K] [IsDomain K]
    {ι : k →+* K} {z : K} {S : Type} {x : S → T.Fiber ι z}
    (hi : Fintype.card I = A.deg)
    (hx : T.IsSplitting x)
    (h : ∀ s, Injective fun i => pullFiber (f i) (x s)) :
    Splits f := by
  intro E _ _ ι' z' p
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  have hz : L.d.eval₂ ι' z' ≠ 0 := p.property ▸ (T.eval_isUnit p.val).ne_zero
  constructor
  · intro i i' he
    by_contra hn
    have ha : Cover.casimir A.basis (f i) (f i') = 0 :=
      hx.idempotent_zero (casimir_idempotent ..) fun s =>
        (point_casimir_zero_iff _ (x s) ..).mpr ((h s).ne hn)
    exact (point_casimir_zero_iff A.basis p (f i) (f i')).mp (by rw [ha, map_zero]) he
  · rw [A.card_fiber hz, hi]
theorem Splits.of_fiber {K : Type} [Field K] [IsAlgClosed K]
    {ι : k →+* K} {z : K}
    (hi : Fintype.card I = A.deg)
    (hz : L.d.eval₂ ι z ≠ 0)
    (h : ∀ p : T.Fiber ι z, Injective fun i => pullFiber (f i) p) :
    Splits f :=
  Splits.of_fiber_split hi (T.isSplitting hz) h
theorem SplitBy.of_fiber (f : I → A →ₐ[L.R] T)
    {K : Type} [Field K] [IsAlgClosed K] {ι : k →+* K} {z : K}
    (hi : Fintype.card I = A.deg)
    (hz : L.d.eval₂ ι z ≠ 0)
    (h : ∀ p : T.Fiber ι z, Injective fun i => pullFiber (f i) p) :
    A.SplitBy T :=
  Splits.splitBy (Splits.of_fiber hi hz h) (Fintype.equivFinOfCardEq hi)
end Cover
namespace RCost.Short
open Polynomial
public abbrev D (L : Line k) : ℕ := L.d.natDegree + 1
public abbrev B (L : Line k) : ℕ := D L + D L
public abbrev pred (L : Line k) : ℕ := D L + L.d.natDegree
public abbrev top (L : Line k) : ℕ := B L + B L
public abbrev mid (L : Line k) : ℕ := B L + D L
public abbrev TW (A T : Cover L) (b : ℕ) := A.W b ⊗[k] T.W b
section Mult
variable (A) {m n : ℕ}
public abbrev punct : A := algebraMap k[X] A L.d
theorem punct_unit : IsUnit (punct A) := by
  rw [punct, IsScalarTower.algebraMap_apply k[X] L.R A]
  exact L.d_unit.map _
theorem map_punct (f : A →ₐ[L.R] T) : f (punct A) = punct T :=
  (f.restrictScalars k[X]).commutes _
public def mulPunct (h : m + D L ≤ n) : A.W m →ₗ[k] A.W n :=
  (LinearMap.mulLeft k (punct A)).restrict fun _ hx =>
    A.W_mono (show (D L : ℤ) + (m : ℤ) ≤ n by omega)
      (Cover.mul_mem_W (A.polynomial_mem_W (by intro; dsimp [D]; omega)) hx)
@[simp] theorem mulPunct_apply (h : m + D L ≤ n) (x : A.W m) :
    (mulPunct A h x).val = punct A * x.val := rfl
theorem mulPunct_injective (h : m + D L ≤ n) : Injective (mulPunct A h) :=
  fun _ _ e => Subtype.ext ((punct_unit A).mul_right_inj.mp (congrArg Subtype.val e))
public abbrev mulLow : A.W (D L) →ₗ[k] A.W (B L) := mulPunct A le_rfl
public abbrev mulHigh : A.W (mid L) →ₗ[k] A.W (top L) :=
  mulPunct A (by unfold mid top B; omega)
public abbrev H := (A.W (B L)) ⧸ LinearMap.range (mulLow A)
public abbrev toH : A.W (B L) →ₗ[k] H A := Submodule.mkQ _
theorem toH_surjective : Surjective (toH A) := Submodule.mkQ_surjective _
public abbrev centered (c : k) : A := A.t - algebraMap k A c
theorem centered_mem (c : k) : centered A c ∈ A.W 1 :=
  (A.W _).sub_mem A.t_mem_W (by
    simpa [Algebra.smul_def] using (A.W 1).smul_mem c
      (A.W_mono (show (0:ℤ) ≤ 1 by decide) A.one_mem_W))
theorem centered_pow_mem (c : k) (j : ℕ) : centered A c ^ j ∈ A.W j := by
  induction j with
  | zero => simpa using A.one_mem_W
  | succ _ ih => simpa [pow_succ] using Cover.mul_mem_W ih (centered_mem A c)
public def shift (c : k) (j : ℕ) (h : m + j ≤ n) : A.W m →ₗ[k] A.W n :=
  (LinearMap.mulLeft k (centered A c ^ j)).restrict fun _ hx =>
    A.W_mono (show (j:ℤ) + m ≤ n by omega) (Cover.mul_mem_W (centered_pow_mem ..) hx)
@[simp] theorem shift_apply (c : k) (j : ℕ) (h : m + j ≤ n) (x : A.W m) :
    (shift A c j h x).val = centered A c ^ j * x.val := rfl
theorem map_centered (f : A →ₐ[L.R] T) (c : k) : f (centered A c) = centered T c := by
  rw [centered, centered, map_sub,
    show f A.t = T.t from f.commutes _,
    show f (algebraMap k A c) = _ from (f.restrictScalars k).commutes c]
public abbrev raise (c : k) (b : ℕ) : A.W b →ₗ[k] A.W (b+1 : ℕ) :=
  shift A c 1 le_rfl
public abbrev up (b : ℕ) : A.W b →ₗ[k] A.W (b+1 : ℕ) :=
  Submodule.inclusion (A.W_mono (by omega))
@[simp] theorem up_apply (b : ℕ) (x : A.W b) : (up A b x).val = x.val := rfl
variable (T)
local instance (b : ℕ) : AddCommGroup (TW A T b) := inferInstance
local instance (b : ℕ) : Module k (TW A T b) := inferInstance
public def diff (c : k) (b : ℕ) : TW A T b →ₗ[k] TW A T (b+1) :=
  TensorProduct.map (raise A c b) (up T b) - TensorProduct.map (up A b) (raise T c b)
theorem diff_tmul (c : k) (b : ℕ) (x : A.W b) (y : T.W b) :
    diff A T c b (x ⊗ₜ y) = raise A c b x ⊗ₜ up T b y - up A b x ⊗ₜ raise T c b y := by
  rw [diff, LinearMap.sub_apply, TensorProduct.map_tmul, TensorProduct.map_tmul]
end Mult
section Diagonal
variable {I : Type} (f : I → A →ₐ[L.R] T)
public def diag (b : ℕ) : TW A T b →ₗ[k] (I → T.W (b+b : ℕ)) :=
  TensorProduct.lift (LinearMap.mk₂ k
    (fun x y i => ⟨f i x * y, by
      rw [Nat.cast_add]
      exact Cover.mul_mem_W (Cover.map_mem_W (f i) x.property) y.property⟩)
    (by intros; ext; simp [add_mul])
    (fun r x y => funext fun i => Subtype.ext <| by
      change f i (r • x.val) * y.val = r • _
      rw [show f i (r • x.val) = _ from map_smul ((f i).restrictScalars k) r x.val]
      exact smul_mul_assoc ..)
    (by intros; ext; simp [mul_add])
    (fun r x y => funext fun i => Subtype.ext <| mul_smul_comm ..))
theorem diag_tmul (b : ℕ) (x : A.W b) (y : T.W b) (i) :
    (diag f b (x ⊗ₜ y) i).val = f i x * y := by
  rw [diag, TensorProduct.lift.tmul]; rfl
theorem diag_diff (c : k) (b : ℕ) (x : TW A T b) :
    diag f (b+1) (diff A T c b x) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add _ _ ih ih' => rw [map_add, map_add, ih, ih', add_zero]
  | tmul x y =>
    rw [diff_tmul, map_sub, sub_eq_zero]
    ext i
    rw [diag_tmul, diag_tmul, up_apply, up_apply, raise, raise, shift_apply, shift_apply,
      pow_one, pow_one, map_mul, map_centered]
    ac_rfl
public abbrev Image := LinearMap.range (diag f (B L))
public abbrev onto : TW A T (B L) →ₗ[k] Image f := LinearMap.rangeRestrict _
theorem diag_sum {S : Type} (b : ℕ) (s : Finset S)
    (z : S → TW A T b) (i) :
    (diag f b (∑ j ∈ s, z j) i).val = ∑ j ∈ s, (diag f b (z j) i).val := by
  rw [map_sum, Finset.sum_apply, Submodule.coe_sum]
theorem exists_diag_mul {S : Type} (G : T.Frame S)
    (b : ℕ) (hw : ∀ s, G.wt s ≤ b)
    {m : ℕ} (hm : m ≤ b) {a : A} (ha : a ∈ A.W m)
    {y : T} (hy : y ∈ T.W ((b:ℤ)+b-m)) :
    ∃ z : TW A T b, ∀ i, (diag f b z i).val = f i a * y := by
  let n := (b:ℤ)+b-m
  have := G.finiteIndex
  let := Fintype.ofFinite S
  let e := G.WBasis n
  have monomial (s : G.WIdx n) :
      ∃ z : TW A T b, ∀ i, (diag f b z i).val = f i a * (e s).val := by
    obtain ⟨s,j⟩ := s
    let l := min j.val (b-m)
    let r := j.val - l
    have hl : (l:ℤ) + m ≤ b := by unfold l; omega
    have hr : (r:ℤ) + G.wt s ≤ b := by
      have := hw s
      have hj := j.isLt
      unfold r l
      unfold n at *
      omega
    have hj : l+r = j.val := by unfold r l; omega
    let u : A.W b := ⟨A.t ^ l * a, A.W_mono hl
      (Cover.mul_mem_W (A.t_pow_mem_W l) ha)⟩
    let v : T.W b := ⟨T.t ^ r * G s, T.W_mono hr
      (Cover.mul_mem_W (T.t_pow_mem_W r) (G.mem_W s))⟩
    refine ⟨u ⊗ₜ v, fun i => ?_⟩
    rw [diag_tmul, G.WBasis_apply]
    change f i (A.t ^ l * a) * (T.t ^ r * G s) = f i a * (T.t ^ j.val * G s)
    rw [map_mul, map_pow, show f i A.t = T.t from (f i).commutes _, ← hj, pow_add]
    ac_rfl
  choose z hz using monomial
  let c := e.repr ⟨y,hy⟩
  refine ⟨∑ s, c s • z s, fun i => ?_⟩
  rw [diag_sum]
  calc
    _ = f i a * (∑ s, c s • e s).val := by
      rw [Submodule.coe_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, Pi.smul_apply, Submodule.coe_smul_of_tower, hz,
        Submodule.coe_smul_of_tower, mul_smul_comm]
    _ = _ := by rw [e.sum_repr]
public structure GoodFrame {S : Type} (F : A.Frame S) : Prop where
  weight (s) : F.wt s ≤ D L
  dual (s) : punct A * A.traceDual F.toBasis s ∈ A.W ((D L:ℤ) - F.wt s)
public def Contains : Prop := ∀ y : I → T.W (mid L), (fun i => mulHigh T (y i)) ∈ Image f
theorem contains_of_splits [Fintype I] (hf : Cover.Splits f)
    {S R : Type} {F : A.Frame S} {G : T.Frame R} (hF : GoodFrame F) (hG : GoodFrame G) :
    Contains f := by
  classical
  have := F.finiteIndex
  let := Fintype.ofFinite S
  have hdb : D L ≤ B L := Nat.le_add_right ..
  intro y
  let a := A.traceDual F.toBasis
  let v (j : I) (s : S) := f j (punct A * a s) * (y j).val
  have hv j s : v j s ∈ T.W ((B L:ℤ) + B L - F.wt s) :=
    T.W_mono (by show (D L:ℤ) - F.wt s + mid L ≤ _; unfold mid B; omega)
      (Cover.mul_mem_W (Cover.map_mem_W (f j) (hF.dual s)) (y j).property)
  choose z hz using fun j s => exists_diag_mul f G (B L)
    (fun r => (hG.weight r).trans hdb) ((hF.weight s).trans hdb) (F.mem_W s) (hv j s)
  refine ⟨∑ j, ∑ s, z j s, ?_⟩
  ext i
  simp_rw [diag_sum, hz]
  calc
    _ = ∑ j, (if i = j then 1 else 0) * (punct T * (y j).val) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hf.casimir F.toBasis i j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold v a
      rw [map_mul, map_punct]
      ac_rfl
    _ = _ := by simp [mulHigh]; rfl
namespace Contains
variable {f} (hc : Contains f)
public def bulk : (I → T.W (mid L)) →ₗ[k] Image f :=
  (LinearMap.pi fun i => (mulHigh T).comp (LinearMap.proj i)).codRestrict _ hc
theorem bulk_apply (y : I → T.W (mid L)) (i) :
    (hc.bulk y).val i = mulHigh T (y i) := rfl
theorem bulk_injective : Injective hc.bulk :=
  fun _ _ e => funext fun i => mulPunct_injective _ (by unfold mid top B; omega)
    (congrFun (congrArg Subtype.val e) i)
local instance : AddCommGroup (Image f) := Submodule.addCommGroup (Image f)
local instance : Module k (Image f) := Submodule.module (Image f)
public abbrev Edge := Image f ⧸ LinearMap.range hc.bulk
public abbrev toEdge : Image f →ₗ[k] hc.Edge := Submodule.mkQ _
theorem toEdge_surjective : Surjective hc.toEdge := Submodule.mkQ_surjective _
theorem zero_left (x : A.W (D L)) (y : T.W (B L)) :
    hc.toEdge (onto f (mulLow A x ⊗ₜ y)) = 0 := by
  rw [toEdge, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let z : I → T.W (mid L) := fun i => ⟨f i x * y,
    T.W_mono (show (D L:ℤ)+B L ≤ mid L by unfold mid; omega)
      (Cover.mul_mem_W (Cover.map_mem_W (f i) x.property) y.property)⟩
  refine ⟨z, Subtype.ext ?_⟩
  ext i
  rw [bulk_apply]
  change punct T * (f i x.val * y.val) = (diag f _ _ i).val
  rw [diag_tmul]
  change _ = f i (punct A * x.val) * _
  rw [map_mul, map_punct, mul_assoc]
theorem zero_right (x : A.W (B L)) (y : T.W (D L)) :
    hc.toEdge (onto f (x ⊗ₜ mulLow T y)) = 0 := by
  rw [toEdge, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let z : I → T.W (mid L) := fun i => ⟨f i x * y,
    T.W_mono (show (B L:ℤ)+D L ≤ mid L by unfold mid; omega)
      (Cover.mul_mem_W (Cover.map_mem_W (f i) x.property) y.property)⟩
  refine ⟨z, Subtype.ext ?_⟩
  ext i
  rw [bulk_apply]
  change punct T * (f i x.val * y.val) = (diag f _ _ i).val
  rw [diag_tmul]
  exact mul_left_comm _ _ _
theorem descent_tensor
    {U V X Y Z : Type}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z]
    (u : U →ₗ[k] X) (v : V →ₗ[k] Y)
    (g : X ⊗[k] Y →ₗ[k] Z) (hs : Surjective g)
    (hl : ∀ a y, g (u a ⊗ₜ y) = 0) (hr : ∀ x b, g (x ⊗ₜ v b) = 0) :
    ∃ e : (X ⧸ LinearMap.range u) ⊗[k] (Y ⧸ LinearMap.range v) →ₗ[k] Z,
      Surjective e ∧ ∀ x y, e (Submodule.mkQ _ x ⊗ₜ Submodule.mkQ _ y) = g (x ⊗ₜ y) := by
  let g₁ := (LinearMap.range u).liftQ (TensorProduct.curry g) (by
    rintro _ ⟨a,rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.ext fun y => hl a y))
  let g₂ := (LinearMap.range v).liftQ g₁.flip (by
    rintro _ ⟨b,rfl⟩
    apply LinearMap.mem_ker.mpr
    refine LinearMap.ext fun x => ?_
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective _ x
    exact hr x b)
  let e := TensorProduct.lift g₂.flip
  have he (x y) : e (Submodule.mkQ _ x ⊗ₜ Submodule.mkQ _ y) = g (x ⊗ₜ y) := by
    unfold e
    rw [TensorProduct.lift.tmul]
    rfl
  refine ⟨e, fun z => ?_, he⟩
  obtain ⟨q,rfl⟩ := hs z
  refine ⟨TensorProduct.map (Submodule.mkQ _) (Submodule.mkQ _) q, ?_⟩
  induction q using TensorProduct.induction_on with
  | zero => simp
  | tmul => rw [TensorProduct.map_tmul, he]
  | add _ _ ih ih' => rw [map_add, map_add, map_add, ih, ih']
theorem edge_descent :
    ∃ e : H A ⊗[k] H T →ₗ[k] hc.Edge, Surjective e ∧
      ∀ x y, e (toH A x ⊗ₜ toH T y) = hc.toEdge (onto f (x ⊗ₜ y)) :=
  descent_tensor (mulLow A) (mulLow T) (hc.toEdge.comp (onto f))
    (hc.toEdge_surjective.comp (LinearMap.surjective_rangeRestrict _))
    hc.zero_left hc.zero_right
end Contains
end Diagonal
public class Frameable (A : Cover L) : Prop where
  exists_good : ∃ F : A.Frame (Fin A.deg), GoodFrame F
public abbrev twistCap (L : Line k) := 8 * D L
public abbrev cap (A : Cover L) := twistCap L * A.deg
variable (A) [Frameable A]
scoped instance (n : ℤ) : Module.Finite k (A.W n) := by
  obtain ⟨F,_⟩ := Frameable.exists_good (A := A)
  exact F.finite_W n
theorem dim_bound {n : ℕ} (hn : n < twistCap L) :
    finrank k (A.W n) ≤ cap A := by
  obtain ⟨F,_⟩ := Frameable.exists_good (A := A)
  rw [F.finrank_W]
  calc
    _ ≤ ∑ _ : Fin A.deg, twistCap L := Finset.sum_le_sum fun _ _ => by omega
    _ = _ := by simp [cap, mul_comm]
theorem dim_jump (n j : ℕ) (hn : D L ≤ n) :
    finrank k (A.W (n+j : ℕ)) = finrank k (A.W n) + j*A.deg := by
  obtain ⟨F,hF⟩ := Frameable.exists_good (A := A)
  rw [F.finrank_W, F.finrank_W, show j*A.deg = ∑ _ : Fin A.deg, j by simp [mul_comm],
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by have := hF.weight i; omega
theorem dim_H : finrank k (H A) ≤ cap A :=
  le_trans (Submodule.finrank_quotient_le _) (dim_bound A (by unfold twistCap B D; omega))
variable (T) [Frameable T]
theorem dim_TW {n : ℕ} (hn : n < twistCap L) :
    finrank k (TW A T n) ≤ cap A * cap T := by
  unfold TW
  rw [finrank_tensorProduct]
  exact Nat.mul_le_mul (dim_bound A hn) (dim_bound T hn)
theorem dim_H_tensor : finrank k (H A ⊗[k] H T) ≤ cap A * cap T := by
  rw [finrank_tensorProduct]
  exact Nat.mul_le_mul (dim_H A) (dim_H T)
variable {A T} {I : Type} (f : I → A →ₐ[L.R] T)
theorem dim_image : finrank k (Image f) ≤ cap A * cap T :=
  (LinearMap.finrank_range_le _).trans (dim_TW A T (by unfold B twistCap D; omega))
theorem dim_edge [Finite I] (hc : Contains f) : finrank k hc.Edge ≤ cap A * cap T :=
  (Submodule.finrank_quotient_le _).trans (dim_image f)
theorem contains [Fintype I] (hf : Cover.Splits f) : Contains f :=
  contains_of_splits f hf Frameable.exists_good.choose_spec Frameable.exists_good.choose_spec
end RCost.Short
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.RCost.SplitMap ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover
open Function
variable {k : Type} [Field k] {L : Line k} {A T : Cover L}
variable {K : Type} [Field K] {M : Line K} {B S : Cover M}
variable {I : Type*} {f : I → A →ₐ[L.R] T} {σ : k →+* K}
theorem Splits.change (h : Splits f) (e : Change σ A B) (d : Change σ T S) :
    Splits (fun i => e.hom d (f i)) := by
  intro E _ _ ι x p
  apply (Bijective.of_comp_iff' (e.fiber ι x).bijective _).mp
  convert h (d.fiber ι x p) using 1
  funext i
  exact Subtype.ext (e.pt_pull d (f i) ι p.val)
theorem SplitBy.change (h : A.SplitBy T) (e : Change σ A B) (d : Change σ T S) :
    B.SplitBy S := by
  obtain ⟨_, hf⟩ := h
  exact Splits.splitBy (hf.change e d) (finCongr e.deg.symm)
theorem Regular.change (h : A.Regular) (e : Change σ A B) : B.Regular :=
  ⟨h.1.change e e, e.deg.trans_ne h.2⟩
theorem SplitBy.map (h : A.SplitBy T) (σ : k →+* K) :
    (A.map σ).SplitBy (T.map σ) := h.change (A.change σ) (T.change σ)
theorem Regular.map (h : A.Regular) (σ : k →+* K) :
    (A.map σ).Regular := h.change (A.change σ)
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.SheetBounds ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.FiniteLabels
open ArithmeticBridge Function Series
variable {k : Type} [Field k] {ι : k →+* ℂ} {L : Line k}
public def coverOf (B : FinEt k L.R) : Cover L := by
  letI := Algebra.compHom B (algebraMap (Polynomial k) L.R)
  exact { carrier := B, towerPoly := .of_algebraMap_eq fun _ => rfl }
section Split
variable (x : Sol ι L.R)
public abbrev F (E : Cover L) := E.asFinEt.Fiber x
local instance finiteF (E : Cover L) : Finite (F x E) :=
  Finite.of_equiv _ (E.fiberOfSol x).symm
public abbrev action (E : Cover L) : Γ x →* Equiv.Perm (F x E) :=
  perm x E.asFinEt
lemma splits (E T : Cover L) (f : F x T → Equiv.Perm (F x E))
    (h : ∀ γ u i, action x E γ (f u i) = f (action x T γ u) i) :
    E.SplitBy T := by
  let := Fintype.ofFinite (F x E)
  choose g hg using fun i =>
    full x T.asFinEt E.asFinEt (fun u => f u i) (fun γ u => h γ u i)
  apply Cover.SplitBy.of_fiber g _ (L.eval_isUnit x).ne_zero
  · intro t
    obtain ⟨u, rfl⟩ := (T.fiberOfSol x).surjective t
    intro i j e
    have : u.comp (g i) = u.comp (g j) := (E.fiberOfSol x).injective e
    rw [hg, hg] at this
    exact (f u).injective this
  · rw [← Nat.card_eq_fintype_card]
    exact E.card_asFinEt_fiber x
lemma regular {G : Type} [Group G] (T : Cover L) (e : F x T ≃ G)
    (h : ∀ γ, ∃ g : G, ∀ u, e (action x T γ u) = g * e u) :
    T.Regular := by
  constructor
  · refine splits x T T (fun u => e.trans ((Equiv.mulLeft (e u)).trans e.symm)) ?_
    intro γ u i
    obtain ⟨g, hg⟩ := h γ
    apply e.injective
    simp [hg]
  · have : Nonempty (F x T) := ⟨e.symm 1⟩
    exact (T.card_asFinEt_fiber x).symm.trans_ne (Nat.card_pos (α:=F x T)).ne'
lemma closure_exists [Fact OAI.MT.M18] (E : Cover L) :
    ∃ T : Cover L, T.Regular ∧ E.SplitBy T ∧ T.deg = Nat.card (action x E).range := by
  let G := (action x E).range
  let π := (action x E).rangeRestrict
  have lc : IsLocallyConstant π := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro γ
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
      (lc_perm x E.asFinEt) γ] with δ h
    exact Subtype.ext h
  let r := MulAction.toPermHom G G
  obtain ⟨B, e, h⟩ := (Fact.out (p := OAI.MT.M18)) x (r.comp π) (lc.comp r)
  let T := coverOf B
  change F x T ≃ G at e
  change ∀ γ u, e (action x T γ u) = π γ * e u at h
  refine ⟨T, regular x T e (fun γ => ⟨_, h γ⟩), splits x E T (fun u => (e u).val) ?_,
    (T.card_asFinEt_fiber x).symm.trans (Nat.card_congr e)⟩
  intro γ u i
  rw [h]
  rfl
end Split
local instance _mtInst_50 : ∀ {k : Type} [inst : Field.{0} k] {ι : RingHom.{0, 0} k ℂ} {L : OAI.NumberTheory.Transcendence.Curves.Line k} (x : OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} ι L.R) (E : OAI.NumberTheory.Transcendence.Curves.Cover L), Finite.{1} (OAI.NumberTheory.Transcendence.Curves.FiniteLabels.F x E) := @_root_.OAI.NumberTheory.Transcendence.Curves.FiniteLabels.finiteF
section Wreath
variable (x : Sol ι L.R)
lemma wreath {G : Type} [Group G] [Finite G]
    (A E : Cover L) (π : A →ₐ[L.R] E) (tag : E.Pt ι → G)
    (bij : Bijective fun u => (Cover.pull π u, tag u))
    (act : ∀ g, ∃ φ : E →ₐ[L.R] E, ∀ u : E.Pt ι,
      Cover.pull π (Cover.pull φ u) = Cover.pull π u ∧ tag (Cover.pull φ u) = tag u * g) :
    Nat.card (action x E).range ≤ A.deg.factorial * Nat.card G ^ A.deg := by
  let p : F x E → F x A := fun u => u.comp π
  let t : F x E → G := fun u => tag (E.asFinEt.point u)
  have pt (T : Cover L) : Injective (T.asFinEt.point (x:=x)) := by
    intro u v e
    exact (T.asFinEt.fiberEquiv x).symm.injective (Subtype.ext e)
  have ext (u v : F x E) (h : p u = p v) (k : t u = t v) : u = v := by
    have eq : E.asFinEt.point u = E.asFinEt.point v :=
      bij.1 (Prod.ext (congrArg A.asFinEt.point h) k)
    exact pt _ eq
  have h₀ (i : F x A) : ∃ u, p u = i ∧ t u = 1 := by
    obtain ⟨w, hw⟩ := bij.2 (A.asFinEt.point i, 1)
    have e : Cover.pull π w = A.asFinEt.point i := congrArg Prod.fst hw
    refine ⟨⟨w.toRingHom, fun b => ?_⟩, pt _ e, congrArg Prod.snd hw⟩
    rw [← π.commutes]
    exact (DFunLike.congr_fun e _).trans (i.commutes b)
  choose u₀ pu tu using h₀
  choose γ hy using fun g : (action x E).range => g.property
  let r g := (action x A (γ g), fun i => t (g.val (u₀ i)))
  have inj : Injective r := by
    intro g h e
    have rr (i) : g.val (u₀ i) = h.val (u₀ i) := by
      refine ext _ _ ?_ (congrFun (congrArg Prod.snd e) i)
      rw [← hy, ← hy]
      change ((et x).act E.asFinEt _ _).comp π = ((et x).act E.asFinEt _ _).comp π
      rw [← (et x).natural (D:=A.asFinEt), ← (et x).natural (D:=A.asFinEt)]
      exact DFunLike.congr_fun (congrArg Prod.fst e) _
    apply Subtype.ext
    refine Equiv.ext fun v => ?_
    obtain ⟨φ, hφ⟩ := act (t v)
    let w := u₀ (p v)
    have hw : w.comp φ = v := by
      have f := hφ (E.asFinEt.point w)
      have wt : t w = 1 := tu _
      exact ext _ _ ((pt A (a₁:=p (w.comp φ)) (a₂:=p w) f.1).trans (pu _))
        (f.2.trans (show t w * t v = t v by rw [wt, one_mul]))
    rw [← hw, ← hy, ← hy]
    change (et x).act E.asFinEt _ _ = (et x).act E.asFinEt _ _
    rw [(et x).natural (B:=E.asFinEt), (et x).natural (B:=E.asFinEt)]
    change (action x E _ w).comp φ = (action x E _ w).comp φ
    rw [hy, hy, rr]
  have perm : Nat.card (Equiv.Perm (F x A)) = (Nat.card (F x A)).factorial := by
    classical
    let := Fintype.ofFinite (F x A)
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.card_eq_fintype_card]
  simpa [perm, Nat.card_prod, Nat.card_fun, A.card_asFinEt_fiber x] using
    Nat.card_le_card_of_injective r inj
end Wreath
variable {α : Type} [Finite α] [DecidableEq α] {n m : ℕ} [NeZero m]
lemma card_mat : Nat.card (GroupMat α n m) ≤ m ^ (Nat.card (Word α n) ^ 2) := by
  have h := Nat.card_le_card_of_injective (Units.val : GroupMat α n m → _)
    (fun _ _ => Units.ext)
  change _ ≤ Nat.card (Word α n → Word α n → ZMod m) at h
  simpa [Nat.card_fun, ← pow_mul, pow_two] using h
variable [NumberField k] [CurveComponents]
lemma PathTag.split [Fact OAI.MT.M18] {a : Sol (RingHom.id k) L.R} {B : FinEt k L.R}
    (s : PathTag a α n m B) (b : PathBasis (Sol ι L.R) α) :
    ∃ T : Cover L, T.Regular ∧ (coverOf B).SplitBy T ∧
      T.deg ≤ m ^ (Nat.card (Word α n) ^ 2) := by
  let x := a.extend ι
  obtain ⟨T, h, r, d⟩ := closure_exists x (coverOf B)
  refine ⟨T, h, r, d.trans_le (le_trans ?_ card_mat)⟩
  change Nat.card (perm x B).range ≤ _
  choose γ hy using fun g : (perm x B).range => g.property
  choose p hp using fun g => exists_match a (γ g)
  refine Nat.card_le_card_of_injective (fun g => mat a n m b b (loop (p g))) ?_
  intro g h e
  refine Subtype.ext (Equiv.ext fun u => (s.label b x).injective
    (Subtype.ext (coeff_injective ?_)))
  rw [← hy, ← hy, ← hp g B, ← hp h B]
  beta_reduce at e
  exact (s.rule b b (loop (p g)) u).trans (by rw [e]; exact (s.rule b b (loop (p h)) u).symm)
namespace FrameTag
variable {A : Type} [CommRing A] [Algebra k A] [SmoothCurve k A]
    [ConnectedSpace (PrimeSpectrum A)] {a : Sol (RingHom.id k) A}
    {B : FinEt k A}
lemma shift (s : FrameTag a α n m B) (b : PathBasis (Sol ι A) α)
    (g : GroupMat α n m) :
    ∃ φ : B →ₐ[A] B, ∀ y u, s.label b y (u.comp φ) = s.label b y u * g := by
  let x := a.extend ι
  let l := s.label b x
  let f := fun u => l.symm (l u * g)
  have hf u : s.label b x (f u) = l u * g := l.apply_symm_apply _
  obtain ⟨φ, hφ⟩ := full x B B f (by
    intro γ u
    obtain ⟨p, hp⟩ := exists_match a γ
    rw [← hp B]
    change (loop p).act B (f u) = f ((loop p).act B u)
    apply (s.label b x).injective
    rw [s.rule, hf, hf]
    unfold l
    rw [s.rule, mul_assoc])
  refine ⟨φ, fun y u => ?_⟩
  let p : ProPath x y := .of (b.refPath _ _)
  let q : Arrow x y := ⟨1, x, .one x, p⟩
  obtain ⟨u, rfl⟩ := (B.tr p).surjective u
  rw [← FinEt.tr_comp]
  change s.label b y (q.act B (u.comp φ)) = s.label b y (q.act B u) * g
  rw [s.rule, s.rule, hφ, hf, ← mul_assoc]
end FrameTag
omit [Finite α] [DecidableEq α] [NumberField k] [CurveComponents] in
private lemma connected_spectrum (A : Cover L) (b : PathBasis (A.Pt ι) α)
    (x : A.Pt ι) : ConnectedSpace (PrimeSpectrum A) := by
  refine { toNonempty := PrimeSpectrum.nonempty_iff_nontrivial.mpr
             x.toRingHom.domain_nontrivial
           toPreconnectedSpace := preconnectedSpace_iff_clopen.mpr (fun S hS => ?_) }
  obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hS
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (he.map x) with h|h
  · have : e = 0 := A.pt_ext ι fun y => by rw [idempotent_eq_of_joined (b.joined y x) e he, h, map_zero]
    simp [this]
  · have : e = 1 := A.pt_ext ι fun y => by rw [idempotent_eq_of_joined (b.joined y x) e he, h, map_one]
    simp [this]
variable [ProGalois]
lemma frameSheet [Fact OAI.MT.M18] (A : Cover L) (b : PathBasis (A.Pt ι) α)
    (a : Sol (RingHom.id k) A) :
    Nonempty (A.FrameSheet a α n m) := by
  have := connected_spectrum A b (a.extend ι)
  obtain ⟨B, ⟨s⟩⟩ := exists_frameTag a n m b
  let := Algebra.compHom B (algebraMap L.R A)
  let : IsScalarTower L.R A B := .of_algebraMap_eq fun _ => rfl
  let : IsScalarTower k L.R B := .of_algebraMap_eq fun x =>
    (IsScalarTower.algebraMap_apply k A B x).trans (by
      rw [IsScalarTower.algebraMap_apply k L.R A x]; rfl)
  let D : FinEt k L.R := {
    carrier := B
    etale := .comp _ A _
    finite := .trans A _
  }
  let E := coverOf D
  let π : A →ₐ[L.R] E := IsScalarTower.toAlgHom L.R A B
  refine ⟨{
    E := E
    proj := π
    tag c := s.tag c
    bijective c := s.bijective c
    tag_tr c := fun p => s.tag_tr c p
    tag_conj c d := fun h => s.tag_conj c d h
    split := ?_
  }⟩
  let x := A.res (a.extend ι)
  obtain ⟨T, r, h, d⟩ := closure_exists x E
  refine ⟨T, r, h, d.trans_le ((wreath x A E π (s.tag b) (s.bijective b) ?_).trans ?_)⟩
  · intro g
    obtain ⟨φ, hφ⟩ := s.shift b g
    refine ⟨(φ.restrictScalars L.R : B →ₐ[L.R] B), fun u => ?_⟩
    let u : Sol ι B := u
    let v := u.comp (φ.restrictScalars k)
    have e : B.proj ι v = B.proj ι u := Sol.ext fun a => congrArg _ (φ.commutes a)
    refine ⟨e, ?_⟩
    have aux (y) (hy : B.proj ι v = y) :
        s.tag b v = s.label b y (B.fiberEquiv _ ⟨v, hy⟩) := by
      subst y
      rfl
    exact (aux _ e).trans (hφ _ (B.fiberEquiv _ ⟨u, rfl⟩))
  · rw [pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left card_mat _)
namespace PathTag
variable {a : Sol (RingHom.id k) L.R} {B : FinEt k L.R}
    (s : PathTag a α n m B)
include s
omit [NumberField k] in
lemma regular_at {K : Type} [Field K] [IsAlgClosed K]
    (σ : k →+* K) (τ : K →+* ℂ)
    (b : PathBasis (Sol (τ.comp σ) L.R) α) :
    ((coverOf B).map σ).Regular := by
  let M := L.map σ
  let E : Cover M := (coverOf B).map σ
  let d := (coverOf B).change σ
  let φ := d.line.hom
  let f : C(Sol τ M.R, Sol (τ.comp σ) L.R) :=
    ⟨d.line.isChange.sol τ, (Sol.continuous_iff _).mpr (fun t => Sol.continuous_apply (φ t))⟩
  let x : Sol τ M.R := (d.line.isChange.sol τ).symm (a.extend _)
  let e : F x E ≃ B.Fiber (f x) := d.isChangeR.sol x.toRingHom
  refine regular x E (e.trans (s.label b (f x))) ?_
  intro γ
  obtain ⟨p, h⟩ := perm_as_tr x γ
  refine ⟨b.proLabel (ZMod m) n (p.map f), fun u => ?_⟩
  rw [action, h E.asFinEt, Equiv.trans_apply, Equiv.trans_apply, ← s.tr]
  exact congrArg _ (Sol.ext fun z => (E.asFinEt.tr_natural B f φ (fun _ _ => rfl)
    d.toRingHom d.map_L p u (e u) (fun _ => rfl) z).symm)
omit [NumberField k] in
lemma regular_all (b : PathBasis (Sol ι L.R) α)
    {K : Type} [Field K] [IsAlgClosed K] (σ : k →+* K) :
    ((coverOf B).map σ).Regular := by
  let σ₀ := algebraMap k (AlgebraicClosure k)
  have r : ((coverOf B).map σ₀).Regular := by
    let := ι.toAlgebra
    let τ : AlgebraicClosure k →ₐ[k] ℂ := IsAlgClosed.lift
    exact s.regular_at σ₀ τ.toRingHom
      ((show ι = τ.toRingHom.comp σ₀ from RingHom.ext (fun z => (τ.commutes z).symm)) ▸ b)
  let := σ.toAlgebra
  let τ : AlgebraicClosure k →ₐ[k] K := IsAlgClosed.lift
  have c : σ = τ.toRingHom.comp σ₀ := RingHom.ext (fun z => (τ.commutes z).symm)
  let d : Line.Change τ.toRingHom (L.map σ₀) (L.map σ) := by
    rw [c, ← L.map_map]
    exact Line.change ..
  let f := ((coverOf B).map σ₀).changeTo d
  let g := (f.comp ((coverOf B).change σ₀)).ofEq c.symm
  exact (r.change f).change (.ofEquiv (g.compare ((coverOf B).change σ)))
end PathTag
lemma pathSheet [Fact OAI.MT.M18] (b : PathBasis (Sol ι L.R) α) (a : Sol (RingHom.id k) L.R) :
    Nonempty (L.PathSheet a α n m) := by
  obtain ⟨B, ⟨s⟩⟩ := exists_pathTag a n m b
  exact ⟨{
    E := coverOf B
    label c := s.label c
    label_tr c := fun p u => s.tr c p u
    label_conj c d := fun h => s.conj c d h
    regular σ := s.regular_all b σ
    split := s.split b
  }⟩
end OAI.NumberTheory.Transcendence.Curves.FiniteLabels
namespace OAI.NumberTheory.Transcendence.Curves
theorem Line.PathSheets.assemblyStep [Fact OAI.MT.M18] [CurveComponents] [ProGalois] :
    Line.PathSheets where
  nonempty b a _ _ := FiniteLabels.pathSheet b a
end OAI.NumberTheory.Transcendence.Curves
end
end
end

namespace OAI.MT
public def M6 : Prop := ∀ {R : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {x : (OAI.NumberTheory.Transcendence.EtSite (AlgebraicGeometry.Sp R)).pt} {I : Type} [Finite I] (act : OAI.NumberTheory.Transcendence.EtPath x x →* Equiv.Perm I), IsLocallyConstant act → ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.Etale R A) (_ : Module.Finite R A) (e : I ≃ OAI.NumberTheory.Transcendence.Sol x.rv A), ∀ g : OAI.NumberTheory.Transcendence.EtPath x x, ∀ i, g.trSol (e i) = e (act g i)
end OAI.MT

noncomputable section
namespace OAI.NumberTheory.Transcendence.Sheets
open CategoryTheory AlgebraicGeometry EtSite
variable {R : Type} [CommRing R] {M : (EtSite (Sp R)).pt → Type} {a : Sheets M}
theorem Lisse.represent [ConnectedSpace (PrimeSpectrum R)] (ha : a.Lisse) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Etale R B)
      (_ : Module.Finite R B) (m : ∀ x, M x ≃ Sol x.rv B),
      a.Map (sol R B) (fun x => m x) := by
  obtain ⟨S, _, _, _, _, n, ⟨f⟩⟩ := ha.affine_frame
  obtain ⟨τ, hτ, e⟩ := AffGood.glue (D := fun _ => S) _ f.good
  exact Descend.represent f hτ (Pi.evalAlgHom R _) (fun x u i => e i x u)

end OAI.NumberTheory.Transcendence.Sheets
end

noncomputable section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory AlgebraicGeometry
namespace EtSite
open Site
variable {R : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {x : (EtSite (Sp R)).pt}
theorem realize [Fact OAI.MT.M5] {I : Type} [Finite I] (act : EtPath x x →* Equiv.Perm I)
    (hc : IsLocallyConstant act) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A)
      (_ : Algebra.Etale R A) (_ : Module.Finite R A)
      (e : I ≃ Sol x.rv A), ∀ g : EtPath x x, ∀ i, g.trSol (e i) = e (act g i) := by
  obtain ⟨a, ha, h⟩ := FPath.realize (sp_preconnected _) act hc
  obtain ⟨A, _, _, _, _, e, he⟩ := (Fact.out (p := OAI.MT.M5)) ha
  exact ⟨A, _, _, inferInstance, inferInstance, e x, fun g i => by rw [← h]; exact g.tr_map ha lisse_sol he i⟩

end EtSite
end OAI.NumberTheory.Transcendence
end

noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge
variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {ι : k →+* ℂ} (x : Sol ι A) [ConnectedSpace (PrimeSpectrum A)]
lemma realize [Fact OAI.MT.M6] {I : Type} [Finite I] (r : Γ x →* Equiv.Perm I) (hc : IsLocallyConstant r) :
    ∃ (B : FinEt k A) (e : B.Fiber x ≃ I), ∀ g u, e (perm x B g u) = r g (e u) := by
  have h6 : OAI.MT.M6 := @Fact.out OAI.MT.M6 _; obtain ⟨E, _, _, _, _, e, h⟩ := @h6 A _ _ (point x) I _ r hc
  let : Algebra k E := Algebra.compHom E (algebraMap k A)
  let : IsScalarTower k A E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let B := FinEt.of k A E
  refine ⟨B, (e.trans (cmp x B)).symm, fun g u => ?_⟩
  change e.symm (g.trSol _) = r g (e.symm ((cmp x B).symm u))
  erw [Equiv.symm_apply_eq, ← h, Equiv.apply_symm_apply]

end OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge
end

noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
theorem Cover.FrameSheets.assemblyStep [Fact OAI.MT.M18] [CurveComponents] [ProGalois] :
    Cover.FrameSheets where
  nonempty b a _ _ := FiniteLabels.frameSheet _ b a

end OAI.NumberTheory.Transcendence.Curves
end

theorem OMA.solution : OMA.R_oeis_a019609_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro hCT hPG
  have hm5 : OAI.MT.M5 := by
    intro R _ _ M a ha
    exact OAI.NumberTheory.Transcendence.Sheets.Lisse.represent ha
  letI : Fact OAI.MT.M5 := ⟨hm5⟩
  have hm6 : OAI.MT.M6 := by
    intro R _ _ x I _ act hc
    exact OAI.NumberTheory.Transcendence.EtSite.realize act hc
  letI : Fact OAI.MT.M6 := ⟨hm6⟩
  have hm18 : OAI.MT.M18 := by
    intro k A _ _ _ ι x _ I _ r hc
    exact OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.realize x r hc
  letI : Fact OAI.MT.M18 := ⟨hm18⟩
  let := hCT
  let := hPG
  let : OAI.NumberTheory.Transcendence.Curves.Cover.Clopen :=
    OAI.NumberTheory.Transcendence.Curves.Cover.Clopen.assemblyStep
  let : OAI.NumberTheory.Transcendence.Curves.CurveComponents :=
    OAI.NumberTheory.Transcendence.Curves.CurveComponents.assemblyStep
  exact OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assemblyStep
