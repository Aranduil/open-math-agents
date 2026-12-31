import OMAStatements.S_mo_425671

namespace OMA.P_mo_425671

open OMA.S_mo_425671

/-!
# Proof of MO 425671: Index-Coclosure for Monoidal Categories

We prove all four parts of `OMA.S_mo_425671.main` (zero extra imports beyond the statement
module):
1. Exact equivalence `IndexCoclosure C T ≃ ParametricLeftAdjoint C T` and extension of any
   index-coclosure to a full left adjoint `PolyLeftAdjoint C T Y` on `Poly_C^op`.
2. Uniqueness of index-coclosures up to canonical natural isomorphism in `Poly_C`.
3. Preservation of all pullbacks and equalizers (connected limits) by `Y ⊗ -`.
4. Explicit index-coclosures for arbitrary Cartesian categories, `(Set, +)`, `(Poly_Set, ⊗_D)`,
   and `(Poly_Set, ◁)`.
-/

/-! ## Section 0: Elementary Helpers on `Poly_C` -/

private def yonHomEquiv {C : Cat} (P : PolyObj C) (Z : C.Obj) :
    PolyHom (yonObj C Z) P ≃ Σ i : P.idx, C.Hom (P.dir i) Z :=
  ⟨fun φ => φ ⟨⟩, fun s _ => s, fun _ => rfl, fun _ => rfl⟩

/-! ## Section 1: Canonical Characterizations (Part 1) -/

private def indexToParametric {C : Cat} {T : Bifunctor C} (E : IndexCoclosure C T) :
    ParametricLeftAdjoint C T where
  Lobj := E.obj
  Lmap := E.map
  Lmap_id := E.map_id
  Lmap_comp := E.map_comp
  adjEquiv X Y Z := (yonHomEquiv (E.obj X Y) Z).trans (E.equiv X Y Z).symm
  adjNat f g h φ := (E.equiv _ _ _).injective (by
    rw [E.nat]
    dsimp only [Equiv.trans_apply, yonHomEquiv]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact Sigma.ext rfl (heq_of_eq (C.comp_assoc _ _ _)))

private def parametricToIndex {C : Cat} {T : Bifunctor C} (P : ParametricLeftAdjoint C T) :
    IndexCoclosure C T where
  obj := P.Lobj
  map := P.Lmap
  map_id := P.Lmap_id
  map_comp := P.Lmap_comp
  equiv X Y Z := (P.adjEquiv X Y Z).symm.trans (yonHomEquiv (P.Lobj X Y) Z)
  nat f g h k := by
    have hNat := P.adjNat f g h ((P.adjEquiv _ _ _).symm k)
    rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply] at hNat
    exact (congrFun hNat.symm ⟨⟩).trans (Sigma.ext rfl (heq_of_eq (C.comp_assoc _ _ _)))

private def part1a_equiv (C : Cat) (T : Bifunctor C) :
    IndexCoclosure C T ≃ ParametricLeftAdjoint C T :=
  ⟨indexToParametric, parametricToIndex, fun _ => rfl, fun _ => rfl⟩

private def part1b_polyLeftAdjoint (C : Cat) (T : Bifunctor C)
    (E : IndexCoclosure C T) (Y : C.Obj) : PolyLeftAdjoint C T Y where
  Lobj P := ⟨Σ i : P.idx, (E.obj (P.dir i) Y).idx, fun ik => (E.obj (P.dir ik.1) Y).dir ik.2⟩
  Lmap α := fun ik =>
    ⟨⟨(α ik.1).1, (E.map (α ik.1).2 (C.id Y) ik.2).1⟩, (E.map (α ik.1).2 (C.id Y) ik.2).2⟩
  Lmap_id P := funext fun ⟨i, k⟩ => by
    dsimp only [polyId]
    rw [E.map_id]
    rfl
  Lmap_comp φ ψ := funext fun ⟨i, k⟩ => by
    have hc := E.map_comp (φ i).2 (ψ (φ i).1).2 (C.id Y) (C.id Y)
    rw [C.id_comp] at hc
    dsimp only [polyComp]
    rw [hc]
    rfl
  adjEquiv P Q :=
    let e j := (Equiv.sigmaAssoc fun i k => C.Hom ((E.obj (P.dir i) Y).dir k) (Q.dir j)).trans
      (Equiv.sigmaCongrRight fun i => (E.equiv (P.dir i) Y (Q.dir j)).symm)
    ⟨fun φ j => e j (φ j), fun ψ j => (e j).symm (ψ j),
      fun _ => funext fun j => (e j).symm_apply_apply _,
      fun _ => funext fun j => (e j).apply_symm_apply _⟩
  adjNat α β φ := funext fun j' => by
    refine Sigma.ext rfl (heq_of_eq ?_)
    let k := (φ (β j').1).1.2
    let m := (φ (β j').1).2
    let a := (α (φ (β j').1).1.1).2
    change (E.equiv _ Y _).symm
        ⟨(E.map a (C.id Y) k).1, C.comp (C.comp (E.map a (C.id Y) k).2 m) (β j').2⟩ =
      C.comp (C.comp a ((E.equiv _ Y _).symm ⟨k, m⟩)) (T.map (C.id Y) (β j').2)
    apply (E.equiv _ _ _).injective
    rw [Equiv.apply_symm_apply, C.comp_assoc a, E.nat, Equiv.apply_symm_apply]
    exact Sigma.ext rfl (heq_of_eq (C.comp_assoc _ _ _))

/-! ## Section 2: Uniqueness up to Canonical Natural Isomorphism (Part 2) -/

private lemma equiv_comp_map_id {C : Cat} {T : Bifunctor C} (E : IndexCoclosure C T)
    {W Y Z Z' : C.Obj} (h : C.Hom Z Z') (k : C.Hom W (T.obj Y Z)) :
    E.equiv W Y Z' (C.comp k (T.map (C.id Y) h)) =
      ⟨(E.equiv W Y Z k).1, C.comp (E.equiv W Y Z k).2 h⟩ := by
  have hn := E.nat (C.id W) (C.id Y) h k
  rw [C.id_comp, E.map_id] at hn
  exact hn.trans (Sigma.ext rfl (heq_of_eq (C.id_comp _)))

private def coclosureTrans {C : Cat} {T : Bifunctor C}
    (E₁ E₂ : IndexCoclosure C T) (X Y : C.Obj) :
    PolyHom (E₁.obj X Y) (E₂.obj X Y) :=
  fun i => E₂.equiv X Y ((E₁.obj X Y).dir i)
    ((E₁.equiv X Y ((E₁.obj X Y).dir i)).symm ⟨i, C.id _⟩)

private lemma equiv_eq_comp_coclosureTrans {C : Cat} {T : Bifunctor C}
    (E₁ E₂ : IndexCoclosure C T) {X Y Z : C.Obj} (k : C.Hom X (T.obj Y Z)) :
    E₂.equiv X Y Z k =
      ⟨(coclosureTrans E₁ E₂ X Y (E₁.equiv X Y Z k).1).1,
        C.comp (coclosureTrans E₁ E₂ X Y (E₁.equiv X Y Z k).1).2 (E₁.equiv X Y Z k).2⟩ := by
  have hk : C.comp ((E₁.equiv X Y _).symm ⟨(E₁.equiv X Y Z k).1, C.id _⟩)
      (T.map (C.id Y) (E₁.equiv X Y Z k).2) = k :=
    (E₁.equiv X Y Z).injective (by rw [equiv_comp_map_id, Equiv.apply_symm_apply, C.id_comp])
  exact (congrArg (E₂.equiv X Y Z) hk.symm).trans (equiv_comp_map_id E₂ _ _)

private lemma coclosureTrans_inv {C : Cat} {T : Bifunctor C}
    (E₁ E₂ : IndexCoclosure C T) (X Y : C.Obj) :
    polyComp (coclosureTrans E₁ E₂ X Y) (coclosureTrans E₂ E₁ X Y) = polyId _ :=
  funext fun _ => (equiv_eq_comp_coclosureTrans E₂ E₁ _).symm.trans (Equiv.apply_symm_apply _ _)

private def part2_iso {C : Cat} {T : Bifunctor C}
    (E₁ E₂ : IndexCoclosure C T) (X Y : C.Obj) :
    PolyIso (E₁.obj X Y) (E₂.obj X Y) :=
  ⟨coclosureTrans E₁ E₂ X Y, coclosureTrans E₂ E₁ X Y, coclosureTrans_inv E₁ E₂ X Y,
    coclosureTrans_inv E₂ E₁ X Y⟩

private lemma part2_nat {C : Cat} {T : Bifunctor C}
    (E₁ E₂ : IndexCoclosure C T) {X X' Y Y' : C.Obj}
    (f : C.Hom X' X) (g : C.Hom Y Y') :
    polyComp (E₁.map f g) (part2_iso E₁ E₂ X' Y').toHom =
      polyComp (part2_iso E₁ E₂ X Y).toHom (E₂.map f g) := by
  funext i
  have h := equiv_eq_comp_coclosureTrans E₁ E₂
    (C.comp f (C.comp ((E₁.equiv X Y _).symm ⟨i, C.id _⟩) (T.map g (C.id _))))
  rw [E₁.nat, E₂.nat, Equiv.apply_symm_apply] at h
  simp only [C.id_comp, C.comp_id] at h
  exact h.symm

/-! ## Section 3: Connected Limit Preservation (Part 3) -/

private lemma symm_comp {C : Cat} {T : Bifunctor C} (E : IndexCoclosure C T)
    {W Y Z Z' : C.Obj} (i) (h : C.Hom ((E.obj W Y).dir i) Z) (p : C.Hom Z Z') :
    C.comp ((E.equiv W Y Z).symm ⟨i, h⟩) (T.map (C.id Y) p) =
      (E.equiv W Y Z').symm ⟨i, C.comp h p⟩ :=
  (E.equiv W Y Z').injective (by
    rw [equiv_comp_map_id, Equiv.apply_symm_apply, Equiv.apply_symm_apply])

private lemma part3_preserves_pullback {C : Cat} {T : Bifunctor C} (E : IndexCoclosure C T)
    (Y : C.Obj) {P A B D : C.Obj}
    (p₁ : C.Hom P A) (p₂ : C.Hom P B) (f : C.Hom A D) (g : C.Hom B D)
    (hpb : IsPullback C p₁ p₂ f g) :
    IsPullback C (T.map (C.id Y) p₁) (T.map (C.id Y) p₂)
      (T.map (C.id Y) f) (T.map (C.id Y) g) := by
  refine ⟨?_, fun {W} u v huv => ?_⟩
  · rw [← T.map_comp, ← T.map_comp, C.id_comp, hpb.1]
  obtain ⟨⟨i, u⟩, rfl⟩ := (E.equiv W Y A).symm.surjective u
  obtain ⟨⟨j, v⟩, rfl⟩ := (E.equiv W Y B).symm.surjective v
  rw [symm_comp, symm_comp, Equiv.apply_eq_iff_eq, Sigma.mk.injEq] at huv
  obtain ⟨rfl, huv⟩ := huv
  obtain ⟨h, ⟨h1, h2⟩, hu⟩ := hpb.2 u v (eq_of_heq huv)
  refine ⟨(E.equiv W Y P).symm ⟨i, h⟩, by simp [symm_comp, h1, h2], fun x hx => ?_⟩
  obtain ⟨⟨k, x⟩, rfl⟩ := (E.equiv W Y P).symm.surjective x
  simp only [symm_comp, Equiv.apply_eq_iff_eq, Sigma.mk.injEq] at hx
  obtain ⟨⟨rfl, h3⟩, -, h4⟩ := hx
  rw [hu x ⟨eq_of_heq h3, eq_of_heq h4⟩]

private lemma part3_preserves_equalizer {C : Cat} {T : Bifunctor C} (E : IndexCoclosure C T)
    (Y : C.Obj) {EqObj A B : C.Obj}
    (e : C.Hom EqObj A) (f g : C.Hom A B)
    (heq : IsEqualizer C e f g) :
    IsEqualizer C (T.map (C.id Y) e) (T.map (C.id Y) f) (T.map (C.id Y) g) := by
  refine ⟨?_, fun {W} u hu => ?_⟩
  · rw [← T.map_comp, ← T.map_comp, C.id_comp, heq.1]
  obtain ⟨⟨i, u⟩, rfl⟩ := (E.equiv W Y A).symm.surjective u
  rw [symm_comp, symm_comp, Equiv.apply_eq_iff_eq] at hu
  obtain ⟨h, h1, huniq⟩ := heq.2 u (eq_of_heq (Sigma.mk.inj hu).2)
  refine ⟨(E.equiv W Y EqObj).symm ⟨i, h⟩, by simp [symm_comp, h1], fun x hx => ?_⟩
  obtain ⟨⟨k, x⟩, rfl⟩ := (E.equiv W Y EqObj).symm.surjective x
  simp only [symm_comp, Equiv.apply_eq_iff_eq, Sigma.mk.injEq] at hx
  obtain ⟨rfl, hx⟩ := hx
  rw [huniq x (eq_of_heq hx)]

/-! ## Section 4: Four Explicit Families of Index-Coclosures (Part 4) -/

/-- Part 4a: Every Cartesian category `(C, ×)` is index-coclosed via `I(X, Y) = C(X, Y)` and
`c_i = X`. -/
private def part4a_cartesian (C : Cat) (P : HasBinaryProducts C) :
    IndexCoclosure C (prodBifunctor P) where
  obj X Y := ⟨C.Hom X Y, fun _ => X⟩
  map f g := fun i => ⟨C.comp f (C.comp i g), f⟩
  map_id X Y := funext fun i => by simp [polyId, C.id_comp, C.comp_id]
  map_comp _ _ _ _ := funext fun i => by simp [polyComp, C.comp_assoc]
  equiv X Y Z :=
    ⟨fun k => ⟨C.comp k (P.fst Y Z), C.comp k (P.snd Y Z)⟩, fun p => P.pair p.1 p.2,
      P.pair_uniq, fun ⟨i, h⟩ => Sigma.ext (P.pair_fst i h) (heq_of_eq (P.pair_snd i h))⟩
  nat f g h k := by
    refine Sigma.ext ?_ (heq_of_eq ?_) <;>
      refine (C.comp_assoc _ _ _).trans (congrArg (C.comp f) ((C.comp_assoc _ _ _).trans
        (.trans (congrArg (C.comp k) ?_) (C.comp_assoc _ _ _).symm)))
    · apply P.pair_fst
    · apply P.pair_snd

private lemma sigma_fiber_ext {X Y A : Type} {i j : X → Option Y}
    {h : { x // i x = none } → A} {k : { x // j x = none } → A} (e : i = j)
    (H : ∀ x a b, h ⟨x, a⟩ = k ⟨x, b⟩) :
    (⟨i, h⟩ : Σ i : X → Option Y, { x // i x = none } → A) = ⟨j, k⟩ := by
  cases e; exact congrArg _ (funext fun _ => H _ _ _)

private def sumArrowEquiv (X Y Z : Type) :
    (X → Y ⊕ Z) ≃ Σ i : X → Option Y, ({ x // i x = none } → Z) where
  toFun k := ⟨fun x => (k x).getLeft?, fun x => (k x.1).getRight (Sum.getLeft?_eq_none_iff.1 x.2)⟩
  invFun p x := match h : p.1 x with
    | some y => Sum.inl y
    | none => Sum.inr (p.2 ⟨x, h⟩)
  left_inv k := funext fun x => by
    dsimp only
    split <;> simp_all
  right_inv := fun ⟨i, h⟩ =>
    sigma_fiber_ext (funext fun x => by dsimp only; split <;> simp_all) fun x a b =>
      Sum.inr.inj (by rw [Sum.inr_getRight]; dsimp only; split <;> simp_all)

/-- Part 4b: The extensive coproduct `(Set, +)` is index-coclosed via `I(X, Y) = (X → Y + 1)`
and `c_i = i⁻¹(1)`. -/
private def part4b_extensiveSet : IndexCoclosure SetCat setSumBifunctor where
  obj X Y := ⟨X → Option Y, fun i => { x : X // i x = none }⟩
  map f g := fun i =>
    ⟨fun x => (i (f x)).map g, fun x => ⟨f x.1, Option.map_eq_none_iff.1 x.2⟩⟩
  map_id _ _ := funext fun _ => sigma_fiber_ext (funext fun _ => Option.map_id') fun _ _ _ => rfl
  map_comp _ _ g₁ g₂ := funext fun _ =>
    sigma_fiber_ext (funext fun _ => (Option.map_map g₂ g₁ _).symm) fun _ _ _ => rfl
  equiv := sumArrowEquiv
  nat f g h k :=
    sigma_fiber_ext (funext fun x => Sum.getLeft?_map g h (k (f x))) fun x _ _ =>
      Sum.inr.inj ((Sum.inr_getRight _ _).trans
        (congrArg (Sum.map g h) (Sum.inr_getRight (k (f x)) _).symm))

/-- Part 4c: The Dirichlet tensor product `⊗_D` on `Poly_Set` is index-coclosed via
`I((A, p), (B, q)) = (A → B)` and `c_f = (A, a ↦ (q_(f a) → p_a))`. -/
private def part4c_polyDirichlet :
    IndexCoclosure (PolyCat SetCat) polyDirichletBifunctor where
  obj A B := ⟨A.idx → B.idx, fun f => ⟨A.idx, fun a => B.dir (f a) → A.dir a⟩⟩
  map φ ψ := fun f =>
    ⟨fun a' => (ψ (f (φ a').1)).1,
      fun a' => ⟨(φ a').1, fun k d' => (φ a').2 (k ((ψ (f (φ a').1)).2 d'))⟩⟩
  map_id _ _ := rfl
  map_comp _ _ _ _ := rfl
  equiv _ _ _ :=
    ⟨fun k => ⟨fun a => (k a).1.1, fun a => ⟨(k a).1.2, fun dC dB => (k a).2 (dB, dC)⟩⟩,
      fun fh a => ⟨(fh.1 a, (fh.2 a).1), fun pq => (fh.2 a).2 pq.2 pq.1⟩,
      fun _ => rfl, fun _ => rfl⟩
  nat _ _ _ _ := rfl

/-- Part 4d: The substitution (composition) product `◁` on `Poly_Set` is index-coclosed via
`I((A, p), (B, q)) = (A → B)` and `c_f = (Σ a : A, q_(f a), (a, d) ↦ p_a)`. -/
private def part4d_polySubst :
    IndexCoclosure (PolyCat SetCat) polySubstBifunctor where
  obj A B := ⟨A.idx → B.idx, fun f => ⟨Σ a : A.idx, B.dir (f a), fun ad => A.dir ad.1⟩⟩
  map φ ψ := fun f =>
    ⟨fun a' => (ψ (f (φ a').1)).1,
      fun ad' => ⟨⟨(φ ad'.1).1, (ψ (f (φ ad'.1).1)).2 ad'.2⟩, (φ ad'.1).2⟩⟩
  map_id _ _ := rfl
  map_comp _ _ _ _ := rfl
  equiv _ _ _ :=
    ⟨fun k => ⟨fun a => (k a).1.1,
        fun ad => ⟨(k ad.1).1.2 ad.2, fun r => (k ad.1).2 ⟨ad.2, r⟩⟩⟩,
      fun fh a => ⟨⟨fh.1 a, fun d => (fh.2 ⟨a, d⟩).1⟩, fun dr => (fh.2 ⟨a, dr.1⟩).2 dr.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  nat _ _ _ _ := rfl

end OMA.P_mo_425671

theorem OMA.solution : type_of% @OMA.S_mo_425671.main := by
  exact ⟨fun C T => ⟨⟨OMA.P_mo_425671.part1a_equiv C T⟩,
      fun E Y => ⟨OMA.P_mo_425671.part1b_polyLeftAdjoint C T E Y⟩⟩,
    fun _ _ E₁ E₂ => ⟨OMA.P_mo_425671.part2_iso E₁ E₂, OMA.P_mo_425671.part2_nat E₁ E₂⟩,
    fun _ _ E Y => ⟨OMA.P_mo_425671.part3_preserves_pullback E Y,
      OMA.P_mo_425671.part3_preserves_equalizer E Y⟩,
    fun C P => ⟨OMA.P_mo_425671.part4a_cartesian C P⟩,
    ⟨OMA.P_mo_425671.part4b_extensiveSet⟩,
    ⟨OMA.P_mo_425671.part4c_polyDirichlet⟩,
    ⟨OMA.P_mo_425671.part4d_polySubst⟩⟩
