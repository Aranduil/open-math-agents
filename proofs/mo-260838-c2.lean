import OMAStatements.S_mo_260838_c2

open CategoryTheory OMA.S_mo_260838_c2

namespace Mo260838c2

universe u

section Basic

variable {M : Type u} [Monoid M]

private lemma hom_comm {X Y : MS M} (f : X ⟶ Y) (m : M) (x : X.V) :
    f.hom (X.ρ m x) = Y.ρ m (f.hom x) :=
  ConcreteCategory.congr_hom (f.comm m) x

private lemma rho_one (X : MS M) (x : X.V) : X.ρ 1 x = x :=
  ConcreteCategory.congr_hom (show X.ρ 1 = 𝟙 X.V from X.ρ.map_one) x

private lemma rho_mul (X : MS M) (m₁ m₂ : M) (x : X.V) :
    X.ρ (m₁ * m₂) x = X.ρ m₁ (X.ρ m₂ x) :=
  ConcreteCategory.congr_hom
    (show X.ρ (m₁ * m₂) = X.ρ m₂ ≫ X.ρ m₁ from X.ρ.map_mul m₁ m₂) x

private def mkHom {X Y : MS M} (f : X.V → Y.V)
    (hf : ∀ m x, f (X.ρ m x) = Y.ρ m (f x)) : X ⟶ Y where
  hom := TypeCat.ofHom f
  comm m := by
    ext x
    exact hf m x

private lemma hom_ext {X Y : MS M} {f g : X ⟶ Y} (h : ∀ x, f.hom x = g.hom x) : f = g := by
  apply Action.Hom.ext
  ext x
  exact h x

private lemma hom_apply_eq {X Y : MS M} {f g : X ⟶ Y} (h : f = g) (x : X.V) :
    f.hom x = g.hom x :=
  ConcreteCategory.congr_hom (congrArg Action.Hom.hom h) x

private noncomputable def isoOfBijective {X Y : MS M} (f : X ⟶ Y)
    (hf : Function.Bijective f.hom) : X ≅ Y := by
  let e : X.V ≃ Y.V := Equiv.ofBijective f.hom hf
  let g : Y ⟶ X := mkHom e.symm (fun m y => by
    apply hf.1
    change e (e.symm (Y.ρ m y)) = f.hom (X.ρ m (e.symm y))
    rw [e.apply_symm_apply, hom_comm f m (e.symm y)]
    exact congrArg (Y.ρ m) (e.apply_symm_apply y).symm)
  exact
    { hom := f
      inv := g
      hom_inv_id := hom_ext fun x => e.symm_apply_apply x
      inv_hom_id := hom_ext fun y => e.apply_symm_apply y }

/-! ### Subobjects, products, and equalizers in `MS M` -/

private def subMS (P : MS M) (U : Set P.V) (hU : ∀ m x, x ∈ U → P.ρ m x ∈ U) : MS M where
  V := { x : P.V // x ∈ U }
  ρ :=
    { toFun := fun m => TypeCat.ofHom (fun x => ⟨P.ρ m x.1, hU m x.1 x.2⟩)
      map_one' := by
        change (_ : { x : P.V // x ∈ U } ⟶ _) = 𝟙 _
        ext x
        exact rho_one P x.1
      map_mul' := fun m₁ m₂ => by
        change (_ : { x : P.V // x ∈ U } ⟶ _) = _
        ext x
        exact rho_mul P m₁ m₂ x.1 }

private def subIncl (P : MS M) (U : Set P.V) (hU : ∀ m x, x ∈ U → P.ρ m x ∈ U) :
    subMS P U hU ⟶ P :=
  mkHom Subtype.val (fun _ _ => rfl)

private def subLift {X P : MS M} {U : Set P.V} (hU : ∀ m x, x ∈ U → P.ρ m x ∈ U)
    (f : X ⟶ P) (hf : ∀ x, f.hom x ∈ U) : X ⟶ subMS P U hU :=
  mkHom (fun x => ⟨f.hom x, hf x⟩) (fun m x => Subtype.ext (hom_comm f m x))

private lemma subLift_comp {X P : MS M} {U : Set P.V} (hU : ∀ m x, x ∈ U → P.ρ m x ∈ U)
    (f : X ⟶ P) (hf : ∀ x, f.hom x ∈ U) :
    subLift hU f hf ≫ subIncl P U hU = f :=
  hom_ext fun _ => rfl

private def prodProj {J : Type u} (F : J → MS M) (j : J) : prodMS F ⟶ F j :=
  mkHom (fun x => x j) (fun _ _ => rfl)

private def prodLift {J : Type u} {F : J → MS M} {X : MS M} (g : ∀ j, X ⟶ F j) :
    X ⟶ prodMS F :=
  mkHom (fun x j => (g j).hom x) (fun m x => funext fun j => hom_comm (g j) m x)

private lemma prodLift_comp {J : Type u} {F : J → MS M} {X : MS M}
    (g : ∀ j, X ⟶ F j) (j : J) :
    prodLift g ≫ prodProj F j = g j :=
  hom_ext fun _ => rfl

private lemma prod_ext {J : Type u} {F : J → MS M} {X : MS M} {a b : X ⟶ prodMS F}
    (h : ∀ j, a ≫ prodProj F j = b ≫ prodProj F j) : a = b :=
  hom_ext fun x => funext fun j => hom_apply_eq (h j) x

private def eqIncl {X Y : MS M} (u v : X ⟶ Y) : eqMS u v ⟶ X :=
  mkHom Subtype.val (fun _ _ => rfl)

private lemma eqIncl_cond {X Y : MS M} (u v : X ⟶ Y) :
    eqIncl u v ≫ u = eqIncl u v ≫ v :=
  hom_ext fun x => x.2

private def eqLift {W X Y : MS M} {u v : X ⟶ Y} (f : W ⟶ X) (hf : f ≫ u = f ≫ v) :
    W ⟶ eqMS u v :=
  mkHom (fun w => ⟨f.hom w, hom_apply_eq hf w⟩) (fun m w => Subtype.ext (hom_comm f m w))

private lemma eqLift_comp {W X Y : MS M} {u v : X ⟶ Y} (f : W ⟶ X) (hf : f ≫ u = f ≫ v) :
    eqLift f hf ≫ eqIncl u v = f :=
  hom_ext fun _ => rfl

private lemma eqIncl_mono {W X Y : MS M} {u v : X ⟶ Y} {g₁ g₂ : W ⟶ eqMS u v}
    (h : g₁ ≫ eqIncl u v = g₂ ≫ eqIncl u v) : g₁ = g₂ :=
  hom_ext fun w => Subtype.ext (hom_apply_eq h w)

/-! ### Orthogonality and closure properties of `Hull` -/

private lemma orth_of_iso {X Y T₁ T₂ : MS M} {f : X ⟶ Y} (e : T₁ ≅ T₂) (h : Orth f T₁) :
    Orth f T₂ := by
  refine ⟨fun g₁ g₂ hEq => ?_, fun k => ?_⟩
  · dsimp only at hEq
    have h' : f ≫ (g₁ ≫ e.inv) = f ≫ (g₂ ≫ e.inv) := by
      rw [← Category.assoc, ← Category.assoc, hEq]
    have hinv : g₁ ≫ e.inv = g₂ ≫ e.inv := h.1 h'
    calc g₁ = (g₁ ≫ e.inv) ≫ e.hom := by rw [Category.assoc, e.inv_hom_id, Category.comp_id]
      _ = (g₂ ≫ e.inv) ≫ e.hom := by rw [hinv]
      _ = g₂ := by rw [Category.assoc, e.inv_hom_id, Category.comp_id]
  · rcases h.2 (k ≫ e.inv) with ⟨g, hg⟩
    dsimp only at hg
    refine ⟨g ≫ e.hom, ?_⟩
    dsimp only
    rw [← Category.assoc, hg, Category.assoc, e.inv_hom_id, Category.comp_id]

private lemma orth_of_iso_dom {X Y T : MS M} (e : X ≅ Y) : Orth e.hom T := by
  refine ⟨fun g₁ g₂ hEq => ?_, fun k => ⟨e.inv ≫ k, ?_⟩⟩
  · dsimp only at hEq
    calc g₁ = e.inv ≫ (e.hom ≫ g₁) := by rw [← Category.assoc, e.inv_hom_id, Category.id_comp]
      _ = e.inv ≫ (e.hom ≫ g₂) := by rw [hEq]
      _ = g₂ := by rw [← Category.assoc, e.inv_hom_id, Category.id_comp]
  · dsimp only
    rw [← Category.assoc, e.hom_inv_id, Category.id_comp]

private lemma hull_subset (C : MS M → Prop) : ∀ T, C T → Hull C T :=
  fun T hT _ _ _ hf => hf T hT

private lemma hull_repl (C : MS M → Prop) : Repl (Hull C) :=
  fun e hX A B f hf => orth_of_iso e (hX A B f hf)

private lemma orth_prod {A B : MS M} {f : A ⟶ B} {J : Type u} {F : J → MS M}
    (hF : ∀ j, Orth f (F j)) : Orth f (prodMS F) := by
  refine ⟨fun g₁ g₂ hEq => prod_ext fun j => (hF j).1 ?_, fun h => ?_⟩
  · dsimp only at hEq ⊢
    rw [← Category.assoc, ← Category.assoc, hEq]
  · let k : ∀ j, B ⟶ F j := fun j => Classical.choose ((hF j).2 (h ≫ prodProj F j))
    have hk : ∀ j, f ≫ k j = h ≫ prodProj F j :=
      fun j => Classical.choose_spec ((hF j).2 (h ≫ prodProj F j))
    refine ⟨prodLift k, prod_ext fun j => ?_⟩
    dsimp only
    rw [Category.assoc, prodLift_comp, hk j]

private lemma hull_closedUnderProducts (C : MS M → Prop) : ClosedUnderProducts (Hull C) :=
  fun _ _ hF A B f hf => orth_prod fun j => hF j A B f hf

private lemma orth_eq {A B X Y : MS M} {f : A ⟶ B} {u v : X ⟶ Y}
    (hX : Orth f X) (hY : Orth f Y) : Orth f (eqMS u v) := by
  refine ⟨fun g₁ g₂ hEq => eqIncl_mono (hX.1 ?_), fun h => ?_⟩
  · dsimp only at hEq ⊢
    rw [← Category.assoc, ← Category.assoc, hEq]
  · rcases hX.2 (h ≫ eqIncl u v) with ⟨k, hk⟩
    dsimp only at hk
    have hkuv : k ≫ u = k ≫ v := by
      apply hY.1
      dsimp only
      calc f ≫ (k ≫ u) = (f ≫ k) ≫ u := (Category.assoc _ _ _).symm
        _ = (h ≫ eqIncl u v) ≫ u := by rw [hk]
        _ = h ≫ (eqIncl u v ≫ u) := Category.assoc _ _ _
        _ = h ≫ (eqIncl u v ≫ v) := by rw [eqIncl_cond u v]
        _ = (h ≫ eqIncl u v) ≫ v := (Category.assoc _ _ _).symm
        _ = (f ≫ k) ≫ v := by rw [hk]
        _ = f ≫ (k ≫ v) := Category.assoc _ _ _
    refine ⟨eqLift k hkuv, eqIncl_mono ?_⟩
    dsimp only
    rw [Category.assoc, eqLift_comp, hk]

private lemma hull_closedUnderEqualizers (C : MS M → Prop) : ClosedUnderEqualizers (Hull C) :=
  fun hX hY _ _ A B f hf => orth_eq (hX A B f hf) (hY A B f hf)

private lemma hull_minimal {C D : MS M → Prop} (hRepl : Repl D) (hRefl : Reflects D)
    (hCD : ∀ T, C T → D T) : ∀ T, Hull C T → D T := by
  intro T hT
  rcases hRefl T with ⟨Y, f, hDY, hEqv⟩
  have hEqvC : Eqv C f := fun S hS => hEqv S (hCD S hS)
  have hOrthT : Orth f T := hT T Y f hEqvC
  have hOrthY : Orth f Y := hEqv Y hDY
  rcases hOrthT.2 (𝟙 T) with ⟨g, hfg⟩
  dsimp only at hfg
  have hgf : g ≫ f = 𝟙 Y := by
    apply hOrthY.1
    dsimp only
    rw [← Category.assoc, hfg, Category.id_comp, Category.comp_id]
  exact hRepl { hom := g, inv := f, hom_inv_id := hgf, inv_hom_id := hfg } hDY

/-! ### Subobject intersections and Freyd's reflectivity criterion -/

private lemma closed_subInter {D : MS M → Prop} (hRepl : Repl D)
    (hProd : ClosedUnderProducts D) (hEq : ClosedUnderEqualizers D)
    {P : MS M} (hDP : D P) {K : Type u} (U : K → Set P.V)
    (hU : ∀ k m x, x ∈ U k → P.ρ m x ∈ U k)
    (hDU : ∀ k, D (subMS P (U k) (hU k))) :
    ∃ hInter : (∀ m x, x ∈ (⋂ k, U k) → P.ρ m x ∈ (⋂ k, U k)),
      D (subMS P (⋂ k, U k) hInter) := by
  have hInter : ∀ m x, x ∈ (⋂ k, U k) → P.ρ m x ∈ (⋂ k, U k) :=
    fun m x hx => Set.mem_iInter.mpr fun k => hU k m x (Set.mem_iInter.mp hx k)
  refine ⟨hInter, ?_⟩
  let F : Option K → MS M := fun o =>
    match o with
    | none => P
    | some k => subMS P (U k) (hU k)
  have hDF : ∀ o, D (F o) := by
    intro o
    cases o with
    | none => exact hDP
    | some k => exact hDU k
  let G : K → MS M := fun _ => P
  have hDPF : D (prodMS F) := hProd (Option K) F hDF
  have hDPG : D (prodMS G) := hProd K G (fun _ => hDP)
  let u : prodMS F ⟶ prodMS G := mkHom (fun x _ => x none) (fun _ _ => rfl)
  let v : prodMS F ⟶ prodMS G := mkHom (fun x k => (x (some k)).1) (fun _ _ => rfl)
  have hDeq : D (eqMS u v) := hEq hDPF hDPG u v
  let φ : eqMS u v ⟶ subMS P (⋂ k, U k) hInter :=
    mkHom (fun z => ⟨z.1 none, Set.mem_iInter.mpr fun k => by
      have hk : z.1 none = (z.1 (some k)).1 := congrFun z.2 k
      rw [hk]
      exact (z.1 (some k)).2⟩) (fun _ _ => Subtype.ext rfl)
  let ψ : subMS P (⋂ k, U k) hInter ⟶ eqMS u v :=
    mkHom (fun y =>
      ⟨fun o => match o with
        | none => y.1
        | some k => ⟨y.1, Set.mem_iInter.mp y.2 k⟩,
       rfl⟩) (fun m y => by
      apply Subtype.ext
      funext o
      cases o <;> rfl)
  have hIso : eqMS u v ≅ subMS P (⋂ k, U k) hInter :=
    { hom := φ
      inv := ψ
      hom_inv_id := hom_ext fun z => by
        apply Subtype.ext
        funext o
        cases o with
        | none => rfl
        | some k => exact Subtype.ext (congrFun z.2 k)
      inv_hom_id := hom_ext fun _ => Subtype.ext rfl }
  exact hRepl hIso hDeq

private lemma closed_subEq {D : MS M → Prop} (hRepl : Repl D)
    (hEq : ClosedUnderEqualizers D)
    {P Y : MS M} {U : Set P.V} (hU : ∀ m x, x ∈ U → P.ρ m x ∈ U)
    (hDU : D (subMS P U hU)) (hDY : D Y) (a b : subMS P U hU ⟶ Y) :
    ∃ hE : (∀ m x, x ∈ { x : P.V | ∃ hx : x ∈ U, a.hom ⟨x, hx⟩ = b.hom ⟨x, hx⟩ } →
        P.ρ m x ∈ { x : P.V | ∃ hx : x ∈ U, a.hom ⟨x, hx⟩ = b.hom ⟨x, hx⟩ }),
      D (subMS P { x : P.V | ∃ hx : x ∈ U, a.hom ⟨x, hx⟩ = b.hom ⟨x, hx⟩ } hE) := by
  let E : Set P.V := { x : P.V | ∃ hx : x ∈ U, a.hom ⟨x, hx⟩ = b.hom ⟨x, hx⟩ }
  have hE : ∀ m x, x ∈ E → P.ρ m x ∈ E := by
    rintro m x ⟨hx, hab⟩
    refine ⟨hU m x hx, ?_⟩
    have ha := hom_comm a m ⟨x, hx⟩
    have hb := hom_comm b m ⟨x, hx⟩
    change a.hom ((subMS P U hU).ρ m ⟨x, hx⟩) = b.hom ((subMS P U hU).ρ m ⟨x, hx⟩)
    rw [ha, hb, hab]
  refine ⟨hE, ?_⟩
  have hDeq : D (eqMS a b) := hEq hDU hDY a b
  let φ : eqMS a b ⟶ subMS P E hE :=
    mkHom (fun z => let p := z.1; ⟨p.1, ⟨p.2, z.2⟩⟩) (fun _ _ => Subtype.ext rfl)
  let ψ : subMS P E hE ⟶ eqMS a b :=
    mkHom (fun w => let hw := w.2; ⟨⟨w.1, hw.1⟩, hw.2⟩) (fun _ _ => Subtype.ext (Subtype.ext rfl))
  have hIso : eqMS a b ≅ subMS P E hE :=
    { hom := φ
      inv := ψ
      hom_inv_id := hom_ext fun _ => Subtype.ext (Subtype.ext rfl)
      inv_hom_id := hom_ext fun _ => Subtype.ext rfl }
  exact hRepl hIso hDeq

private lemma subobj_reflection {D : MS M → Prop} (hRepl : Repl D)
    (hProd : ClosedUnderProducts D) (hEq : ClosedUnderEqualizers D)
    {X P : MS M} (hDP : D P) (e : X ⟶ P) :
    ∃ (Y : MS M) (η : X ⟶ Y), D Y ∧
      (∀ Z, D Z → Function.Injective (fun g : Y ⟶ Z => η ≫ g)) ∧
      (∀ Z (f : X ⟶ Z), (∃ t : P ⟶ Z, f = e ≫ t) → ∃ g : Y ⟶ Z, η ≫ g = f) := by
  let K : Type u :=
    { U : Set P.V // ∃ hU : (∀ m x, x ∈ U → P.ρ m x ∈ U),
      (∀ x : X.V, e.hom x ∈ U) ∧ D (subMS P U hU) }
  have hUk : ∀ (k : K) (m : M) (x : P.V), x ∈ k.1 → P.ρ m x ∈ k.1 := by
    intro k m x hx
    rcases k.2 with ⟨hU, _, _⟩
    exact hU m x hx
  have hDUk : ∀ k : K, D (subMS P k.1 (hUk k)) := by
    intro k
    rcases k.2 with ⟨hU, _, hDU⟩
    exact hDU
  rcases closed_subInter hRepl hProd hEq hDP (fun k : K => k.1) hUk hDUk with ⟨hR, hDR⟩
  let R : Set P.V := ⋂ k : K, k.1
  have heR : ∀ x : X.V, e.hom x ∈ R := by
    intro x
    refine Set.mem_iInter.mpr fun k => ?_
    rcases k.2 with ⟨_, hek, _⟩
    exact hek x
  let Y : MS M := subMS P R hR
  let η : X ⟶ Y := subLift hR e heR
  refine ⟨Y, η, hDR, ?_, ?_⟩
  · intro Z hDZ a b hab
    let E : Set P.V := { x : P.V | ∃ hx : x ∈ R, a.hom ⟨x, hx⟩ = b.hom ⟨x, hx⟩ }
    rcases closed_subEq hRepl hEq hR hDR hDZ a b with ⟨hE, hDE⟩
    have heE : ∀ x : X.V, e.hom x ∈ E :=
      fun x => ⟨heR x, hom_apply_eq hab x⟩
    let kE : K := ⟨E, ⟨hE, heE, hDE⟩⟩
    apply hom_ext
    intro y
    have hyE : y.1 ∈ E := Set.mem_iInter.mp y.2 kE
    rcases hyE with ⟨hyR, hEqy⟩
    exact hEqy
  · rintro Z f ⟨t, rfl⟩
    refine ⟨subIncl P R hR ≫ t, ?_⟩
    rw [← Category.assoc, subLift_comp]

private lemma reflects_iff_freyd {D : MS M → Prop} (hRepl : Repl D) :
    Reflects D ↔ ClosedUnderProducts D ∧ ClosedUnderEqualizers D ∧ SolutionSet D := by
  constructor
  · intro hRefl
    have hD_eq : ∀ T, Hull D T → D T := hull_minimal hRepl hRefl (fun _ h => h)
    refine ⟨?_, ?_, ?_⟩
    · intro J F hF
      exact hD_eq _ (hull_closedUnderProducts D J F (fun j => hull_subset D _ (hF j)))
    · intro X Y hX hY u v
      exact hD_eq _ (hull_closedUnderEqualizers D (hull_subset D _ hX) (hull_subset D _ hY) u v)
    · intro X
      rcases hRefl X with ⟨Y, η, hDY, hEqv⟩
      refine ⟨PUnit.{u + 1}, fun _ => Y, fun _ => hDY, fun Z hDZ f => ?_⟩
      rcases (hEqv Z hDZ).2 f with ⟨h, hh⟩
      exact ⟨PUnit.unit, η, h, hh.symm⟩
  · rintro ⟨hProd, hEq, hSol⟩ X
    rcases hSol X with ⟨J, S, hDS, hFac⟩
    let Idx : Type u := Σ j : J, (X ⟶ S j)
    let P : MS M := prodMS (fun p : Idx => S p.1)
    have hDP : D P := hProd Idx (fun p => S p.1) (fun p => hDS p.1)
    let e : X ⟶ P := prodLift (fun p : Idx => p.2)
    rcases subobj_reflection hRepl hProd hEq hDP e with ⟨Y, η, hDY, hInj, hSurj⟩
    refine ⟨Y, η, hDY, fun Z hDZ => ⟨hInj Z hDZ, fun f => hSurj Z f ?_⟩⟩
    rcases hFac Z hDZ f with ⟨j, g, h, hEqf⟩
    refine ⟨prodProj (fun p : Idx => S p.1) ⟨j, g⟩ ≫ h, ?_⟩
    rw [hEqf, ← Category.assoc, prodLift_comp]

private lemma small_family_reflects {I : Type u} (C : I → MS M) :
    Reflects (Hull (Set.range C)) := by
  let S : MS M → Prop := Set.range C
  let D : MS M → Prop := Hull S
  have hRepl : Repl D := hull_repl S
  have hProd : ClosedUnderProducts D := hull_closedUnderProducts S
  have hEq : ClosedUnderEqualizers D := hull_closedUnderEqualizers S
  intro X
  let Idx : Type u := Σ i : I, (X ⟶ C i)
  let P : MS M := prodMS (fun p : Idx => C p.1)
  have hDP : D P := hProd Idx (fun p => C p.1) (fun p => hull_subset S (C p.1) ⟨p.1, rfl⟩)
  let e : X ⟶ P := prodLift (fun p : Idx => p.2)
  rcases subobj_reflection hRepl hProd hEq hDP e with ⟨Y, η, hDY, hInj, hSurj⟩
  have hEqvS : Eqv S η := by
    rintro T ⟨i, rfl⟩
    refine ⟨hInj (C i) (hull_subset S (C i) ⟨i, rfl⟩), fun f => hSurj (C i) f ?_⟩
    refine ⟨prodProj (fun p : Idx => C p.1) ⟨i, f⟩, ?_⟩
    exact (prodLift_comp (fun p : Idx => p.2) ⟨i, f⟩).symm
  exact ⟨Y, η, hDY, fun Z hDZ => hDZ X Y η hEqvS⟩

/-! ### Part 4: Trivial `M`-sets vs `cogenMS M` -/

private lemma bijective_of_comp_eq {α β γ δ : Type*}
    {p : α → β} {q : γ → δ} {r : α → γ} {s : β → δ}
    (hsq : ∀ a, s (p a) = q (r a))
    (hp : Function.Bijective p) (hq : Function.Bijective q) (hr : Function.Bijective r) :
    Function.Bijective s := by
  refine ⟨fun b₁ b₂ hEq => ?_, fun d => ?_⟩
  · rcases hp.2 b₁ with ⟨a₁, rfl⟩
    rcases hp.2 b₂ with ⟨a₂, rfl⟩
    rw [hsq a₁, hsq a₂] at hEq
    exact congrArg p (hr.1 (hq.1 hEq))
  · rcases hq.2 d with ⟨c, rfl⟩
    rcases hr.2 c with ⟨a, rfl⟩
    exact ⟨p a, hsq a⟩

private lemma bijective_of_comp_eq_right {α β γ δ : Type*}
    {p : α → β} {q : γ → δ} {r : α → γ} {s : β → δ}
    (hsq : ∀ a, s (p a) = q (r a))
    (hp : Function.Bijective p) (hq : Function.Bijective q) (hs : Function.Bijective s) :
    Function.Bijective r := by
  refine ⟨fun a₁ a₂ hEq => ?_, fun c => ?_⟩
  · have h' : s (p a₁) = s (p a₂) := by rw [hsq a₁, hsq a₂, hEq]
    exact hp.1 (hs.1 h')
  · rcases hs.2 (q c) with ⟨b, hb⟩
    rcases hp.2 b with ⟨a, rfl⟩
    refine ⟨a, hq.1 ?_⟩
    rw [← hsq a, hb]

private lemma bijective_of_bool_bijective {α β : Type u} (f : α → β)
    (hf : Function.Bijective (fun g : β → ULift.{u} Bool => g ∘ f)) :
    Function.Bijective f := by
  classical
  refine ⟨fun x₁ x₂ hEq => ?_, fun y => ?_⟩
  · let k : α → ULift.{u} Bool := fun a => if a = x₁ then ULift.up true else ULift.up false
    rcases hf.2 k with ⟨g, hg⟩
    have h1 : k x₁ = k x₂ := by
      have hx1 : g (f x₁) = k x₁ := congrFun hg x₁
      have hx2 : g (f x₂) = k x₂ := congrFun hg x₂
      rw [← hx1, ← hx2, hEq]
    have htrue : k x₁ = ULift.up true := if_pos rfl
    rw [htrue] at h1
    by_contra hne
    have hfalse : k x₂ = ULift.up false := if_neg (Ne.symm hne)
    rw [hfalse] at h1
    cases h1
  · by_contra hno
    have hne : ∀ x : α, f x ≠ y := fun x hx => hno ⟨x, hx⟩
    let g₁ : β → ULift.{u} Bool := fun _ => ULift.up false
    let g₂ : β → ULift.{u} Bool := fun b => if b = y then ULift.up true else ULift.up false
    have hcomp : g₁ ∘ f = g₂ ∘ f := by
      funext x
      change ULift.up false = if f x = y then ULift.up true else ULift.up false
      rw [if_neg (hne x)]
    have hg : g₁ = g₂ := hf.1 hcomp
    have hy := congrFun hg y
    change ULift.up false = if y = y then ULift.up true else ULift.up false at hy
    rw [if_pos rfl] at hy
    cases hy

private def TrivMS (T : MS M) : Prop :=
  ∀ (m : M) (x : T.V), T.ρ m x = x

private lemma triv_trivial (α : Type u) : TrivMS (Action.trivial M α) :=
  fun _ _ => rfl

private lemma repl_triv : Repl (TrivMS (M := M)) := by
  intro X Y e hX m y
  have h1 : e.hom.hom (e.inv.hom y) = y := hom_apply_eq e.inv_hom_id y
  calc Y.ρ m y = Y.ρ m (e.hom.hom (e.inv.hom y)) := by rw [h1]
    _ = e.hom.hom (X.ρ m (e.inv.hom y)) := (hom_comm e.hom m (e.inv.hom y)).symm
    _ = e.hom.hom (e.inv.hom y) := by rw [hX m (e.inv.hom y)]
    _ = y := h1

private def coinvRel (X : MS M) (x y : X.V) : Prop :=
  ∃ m : M, X.ρ m x = y

private def coinvMS (X : MS M) : MS M :=
  Action.trivial M (Quot (coinvRel X))

private def coinvProj (X : MS M) : X ⟶ coinvMS X :=
  mkHom (Quot.mk (coinvRel X)) (fun m _ => (Quot.sound ⟨m, rfl⟩).symm)

private lemma orth_coinvProj (X T : MS M) (hT : TrivMS T) : Orth (coinvProj X) T := by
  refine ⟨fun g₁ g₂ hEq => hom_ext fun q => ?_, fun f => ?_⟩
  · refine Quot.inductionOn q fun x => ?_
    exact hom_apply_eq hEq x
  · let gFun : (coinvMS X).V → T.V :=
      Quot.lift f.hom (fun x y ⟨m, hxy⟩ => by
        rw [← hxy, hom_comm f m x, hT m (f.hom x)])
    let g : coinvMS X ⟶ T :=
      mkHom gFun (fun m q => (hT m (gFun q)).symm)
    exact ⟨g, hom_ext fun _ => rfl⟩

private lemma reflects_triv : Reflects (TrivMS (M := M)) :=
  fun X => ⟨coinvMS X, coinvProj X, triv_trivial _, fun T hT => orth_coinvProj X T hT⟩

private def trivHomEquiv {W Z : MS M} (hW : TrivMS W) (hZ : TrivMS Z) :
    (W.V → Z.V) ≃ (W ⟶ Z) where
  toFun φ := mkHom φ (fun m w => by rw [hW m w, hZ m (φ w)])
  invFun g := fun w => g.hom w
  left_inv _ := rfl
  right_inv _ := hom_ext fun _ => rfl

private lemma hull_trivBool_iff (T : MS M) :
    Hull (fun X => X = Action.trivial M (ULift.{u} Bool)) T ↔ TrivMS T := by
  let B : MS M := Action.trivial M (ULift.{u} Bool)
  constructor
  · exact hull_minimal repl_triv reflects_triv (fun X hX => by subst hX; exact triv_trivial _) T
  · intro hT A A' f hf
    have hfB : Orth f B := hf B rfl
    let fBar : coinvMS A ⟶ coinvMS A' :=
      mkHom (Quot.lift (fun x => Quot.mk (coinvRel A') (f.hom x))
        (fun x y ⟨m, hxy⟩ => by
          have hfx : A'.ρ m (f.hom x) = f.hom y := by rw [← hom_comm f m x, hxy]
          exact Quot.sound ⟨m, hfx⟩))
        (fun _ _ => rfl)
    have hcomm : coinvProj A ≫ fBar = f ≫ coinvProj A' :=
      hom_ext fun _ => rfl
    let eA' : ((coinvMS A').V → ULift.{u} Bool) ≃ (coinvMS A' ⟶ B) :=
      trivHomEquiv (W := coinvMS A') (Z := B) (triv_trivial _) (triv_trivial _)
    let eA : ((coinvMS A).V → ULift.{u} Bool) ≃ (coinvMS A ⟶ B) :=
      trivHomEquiv (W := coinvMS A) (Z := B) (triv_trivial _) (triv_trivial _)
    let p : ((coinvMS A').V → ULift.{u} Bool) → (A' ⟶ B) :=
      fun φ => coinvProj A' ≫ eA' φ
    let q : ((coinvMS A).V → ULift.{u} Bool) → (A ⟶ B) :=
      fun ψ => coinvProj A ≫ eA ψ
    have hp : Function.Bijective p :=
      (orth_coinvProj A' B (triv_trivial _)).comp eA'.bijective
    have hq : Function.Bijective q :=
      (orth_coinvProj A B (triv_trivial _)).comp eA.bijective
    have hsq : ∀ φ, f ≫ p φ = q (φ ∘ fBar.hom) :=
      fun _ => hom_ext fun _ => rfl
    have hCompBij : Function.Bijective (fun φ : (coinvMS A').V → ULift.{u} Bool => φ ∘ fBar.hom) :=
      bijective_of_comp_eq_right hsq hp hq hfB
    have hfBarBij : Function.Bijective fBar.hom := bijective_of_bool_bijective fBar.hom hCompBij
    let eBar : coinvMS A ≅ coinvMS A' := isoOfBijective fBar hfBarBij
    have hsqT : ∀ g : coinvMS A' ⟶ T, f ≫ (coinvProj A' ≫ g) = coinvProj A ≫ (fBar ≫ g) := by
      intro g
      rw [← Category.assoc, ← hcomm, Category.assoc]
    exact bijective_of_comp_eq hsqT (orth_coinvProj A' T hT) (orth_coinvProj A T hT)
      (orth_of_iso_dom eBar)

private def leftRegMS (M : Type u) [Monoid M] : MS M where
  V := M
  ρ :=
    { toFun := fun m => TypeCat.ofHom (fun x => m * x)
      map_one' := by
        change (_ : M ⟶ M) = 𝟙 _
        ext x
        exact one_mul x
      map_mul' := fun m₁ m₂ => by
        change (_ : M ⟶ M) = _
        ext x
        exact mul_assoc m₁ m₂ x }

private def cogenEquiv (X : MS M) : (X.V → ULift.{u} Bool) ≃ (X ⟶ cogenMS M) where
  toFun φ := mkHom (fun x k => φ (X.ρ k x)) (fun m x => funext fun k =>
    congrArg φ (rho_mul X k m x).symm)
  invFun g := fun x => g.hom x 1
  left_inv φ := funext fun x => congrArg φ (rho_one X x)
  right_inv g := hom_ext fun x => funext fun k => by
    have hc : g.hom (X.ρ k x) = (cogenMS M).ρ k (g.hom x) := hom_comm g k x
    have hk := congrFun hc 1
    change g.hom (X.ρ k x) 1 = g.hom x (1 * k) at hk
    rw [one_mul] at hk
    exact hk

private lemma hull_cogen (T : MS M) : Hull (fun X => X = cogenMS M) T := by
  intro A B f hf
  have hfC : Orth f (cogenMS M) := hf (cogenMS M) rfl
  have hsq : ∀ φ : B.V → ULift.{u} Bool, f ≫ cogenEquiv B φ = cogenEquiv A (φ ∘ f.hom) := by
    intro φ
    refine hom_ext fun x => funext fun k => ?_
    exact congrArg φ (hom_comm f k x).symm
  have hCompBij : Function.Bijective (fun φ : B.V → ULift.{u} Bool => φ ∘ f.hom) :=
    bijective_of_comp_eq_right hsq (cogenEquiv B).bijective (cogenEquiv A).bijective hfC
  have hfBij : Function.Bijective f.hom := bijective_of_bool_bijective f.hom hCompBij
  exact orth_of_iso_dom (isoOfBijective f hfBij)

private theorem main_proof :
    ∀ (M : Type u) [Monoid M],
      (∀ (I : Type u) (C : I → MS M),
        let S := Set.range C
        (∀ i, Hull S (C i)) ∧
        Repl (Hull S) ∧
        Reflects (Hull S) ∧
        (∀ D : MS M → Prop, Repl D → Reflects D → (∀ i, D (C i)) →
          ∀ T, Hull S T → D T)) ∧
      (∀ D : MS M → Prop, Repl D →
        (Reflects D ↔ ClosedUnderProducts D ∧ ClosedUnderEqualizers D ∧ SolutionSet D)) ∧
      (∀ C : MS M → Prop,
        (∀ T, C T → Hull C T) ∧
        Repl (Hull C) ∧
        ClosedUnderProducts (Hull C) ∧
        ClosedUnderEqualizers (Hull C) ∧
        (Reflects (Hull C) ↔ SolutionSet (Hull C)) ∧
        (Reflects (Hull C) →
          ∀ D : MS M → Prop, Repl D → Reflects D → (∀ T, C T → D T) →
            ∀ T, Hull C T → D T)) ∧
      ((∀ T : MS M, Hull (fun X => X = Action.trivial M (ULift.{u} Bool)) T ↔
          ∀ (m : M) (x : T.V), T.ρ m x = x) ∧
        Reflects (Hull (fun X => X = Action.trivial M (ULift.{u} Bool))) ∧
        ((∃ m : M, m ≠ 1) →
          ∃ T : MS M, ¬ Hull (fun X => X = Action.trivial M (ULift.{u} Bool)) T) ∧
        (∀ T : MS M, Hull (fun X => X = cogenMS M) T)) := by
  intro M _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I C
    refine ⟨fun i => hull_subset (Set.range C) (C i) ⟨i, rfl⟩,
      hull_repl (Set.range C), small_family_reflects C, ?_⟩
    intro D hReplD hReflD hDC
    exact hull_minimal hReplD hReflD (by rintro _ ⟨i, rfl⟩; exact hDC i)
  · intro D hReplD
    exact reflects_iff_freyd hReplD
  · intro C
    have hProd : ClosedUnderProducts (Hull C) := hull_closedUnderProducts C
    have hEq : ClosedUnderEqualizers (Hull C) := hull_closedUnderEqualizers C
    have hRepl : Repl (Hull C) := hull_repl C
    refine ⟨hull_subset C, hRepl, hProd, hEq, ?_, ?_⟩
    · rw [reflects_iff_freyd hRepl]
      exact ⟨fun h => h.2.2, fun hSol => ⟨hProd, hEq, hSol⟩⟩
    · intro _ D hReplD hReflD hCD
      exact hull_minimal hReplD hReflD hCD
  · refine ⟨fun T => hull_trivBool_iff T, ?_, ?_, fun T => hull_cogen T⟩
    · intro X
      rcases reflects_triv X with ⟨Y, η, hY, hEqv⟩
      refine ⟨Y, η, (hull_trivBool_iff Y).mpr hY, ?_⟩
      intro Z hZ
      exact hEqv Z ((hull_trivBool_iff Z).mp hZ)
    · rintro ⟨m, hm⟩
      refine ⟨leftRegMS M, fun h => hm ?_⟩
      have htriv := (hull_trivBool_iff (leftRegMS M)).mp h m (1 : M)
      change m * 1 = 1 at htriv
      rwa [mul_one] at htriv

end Basic

end Mo260838c2

theorem OMA.solution : type_of% @OMA.S_mo_260838_c2.main :=
  Mo260838c2.main_proof
