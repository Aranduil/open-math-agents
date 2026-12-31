import OMAStatements.S_mo_471943
open OMA.S_mo_471943

/-!
# Proof of mo-471943: Pullbacks in Cat as 2-cartesian 1-cells in Fib → Cat

We prove all four parts purely constructively (zero `Classical.choice`):
1. Pulling back a Grothendieck fibration `p : E → B` along any `u : I → B` gives a fibration
   `pbFst u p : I ×_B E → I` by lifting `u(f)` via `p`.
2. Any compatible cone `(V, F)` lifts uniquely to `I ×_B E`.
3. Natural transformations `H₁ ⇒ H₂` into `I ×_B E` correspond bijectively to compatible pairs
   of natural transformations along `pbFst` and `pbSnd` (2-cartesianness).
4. A constant functor on the indiscrete two-object category has no lift of the arrow `false → true`.
-/

private theorem moveEq (C : SmallCat) {X Y Z : C.Obj} (e : X = Y)
    {f : C.Hom X Z} {g : C.Hom Y Z} :
    f = C.comp (eqToHom C e) g ↔ g = C.comp (eqToHom C e.symm) f := by
  cases e
  change f = C.comp (C.id X) g ↔ g = C.comp (C.id X) f
  rw [C.id_comp, C.id_comp, eq_comm]

private theorem pbObj_ext {I E B : SmallCat}
    {u : Functor I B} {p : Functor E B}
    {x y : PbObj u p} (h1 : x.i = y.i) (h2 : x.e = y.e) : x = y := by
  cases x
  cases y
  cases h1
  cases h2
  rfl

private theorem pbHom_ext {I E B : SmallCat}
    {u : Functor I B} {p : Functor E B}
    {x y : PbObj u p} {f g : PbHom x y}
    (h1 : f.fst = g.fst) (h2 : f.snd = g.snd) : f = g := by
  cases f
  cases g
  cases h1
  cases h2
  rfl

private theorem functor_map_eq {C D : SmallCat}
    {F₁ F₂ : Functor C D} (h : F₁ = F₂) {X Y : C.Obj} (f : C.Hom X Y) :
    D.comp (F₁.map f) (eqToHom D (congrFun (congrArg Functor.obj h) Y)) =
      D.comp (eqToHom D (congrFun (congrArg Functor.obj h) X)) (F₂.map f) := by
  cases h
  exact (D.comp_id (F₁.map f)).trans (D.id_comp (F₁.map f)).symm

private theorem natTrans_ext {C D : SmallCat}
    {F G : Functor C D} {α β : NatTrans F G}
    (h : α.app = β.app) : α = β := by
  cases α
  cases β
  cases h
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_471943.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Pullback of a Grothendieck fibration is a Grothendieck fibration
    intro I E B u p hp y i₁ f
    let fB : B.Hom (u.obj i₁) (p.obj y.e) := B.comp (u.map f) (eqToHom B y.eq)
    obtain ⟨e₁, he, g, hpg, hcart⟩ := hp y.e (u.obj i₁) fB
    let x : PbObj u p := ⟨i₁, e₁, he.symm⟩
    have hcompat :
        B.comp (u.map f) (eqToHom B y.eq) =
          B.comp (eqToHom B x.eq) (p.map g) := (moveEq B x.eq).mpr hpg.symm
    let fg : PbHom x y := ⟨f, g, hcompat⟩
    refine ⟨x, rfl, fg, I.id_comp f, ?_⟩
    intro z h k hkf
    let kB : B.Hom (p.obj z.e) (p.obj e₁) :=
      B.comp (eqToHom B z.eq.symm)
        (B.comp (u.map k) (eqToHom B x.eq))
    have hkB : B.comp kB (p.map g) = p.map h.snd := by
      unfold kB
      erw [B.assoc, B.assoc, ← hcompat, ← B.assoc (u.map k), ← u.map_comp,
        show I.comp k f = h.fst from hkf]
      exact ((moveEq B z.eq).mp h.compat).symm
    obtain ⟨m₂, ⟨hm₂g, hm₂p⟩, hm₂uniq⟩ := hcart z.e h.snd kB hkB
    have hm_compat :
        B.comp (u.map k) (eqToHom B x.eq) =
          B.comp (eqToHom B z.eq) (p.map m₂) := (moveEq B z.eq).mpr hm₂p
    refine ⟨⟨k, m₂, hm_compat⟩, ⟨pbHom_ext hkf hm₂g, rfl⟩, ?_⟩
    intro m' ⟨hm'fg, hm'k⟩
    have hm'fst : m'.fst = k := hm'k
    have hm'snd_g : E.comp m'.snd g = h.snd := congrArg PbHom.snd hm'fg
    have hm'snd_p : p.map m'.snd = kB := by
      have e := (moveEq B z.eq).mp m'.compat
      erw [hm'fst] at e
      exact e
    exact pbHom_ext hm'fst (hm₂uniq m'.snd ⟨hm'snd_g, hm'snd_p⟩)
  · -- Part 2: 1-cell universal property of pullback in Cat
    intro X I E B u p V F hobj hmap
    let H₀ : Functor X (pbCat u p) :=
      { obj := λ x ↦ ⟨V.obj x, F.obj x, hobj x⟩
        map := λ f ↦ ⟨V.map f, F.map f, hmap f⟩
        map_id := λ x ↦ pbHom_ext (V.map_id x) (F.map_id x)
        map_comp := λ f g ↦ pbHom_ext (V.map_comp f g) (F.map_comp f g) }
    have hH₀_fst : functorComp H₀ (pbFst u p) = V := by
      cases V
      rfl
    have hH₀_snd : functorComp H₀ (pbSnd u p) = F := by
      cases F
      rfl
    refine ⟨H₀, ⟨hH₀_fst, hH₀_snd⟩, ?_⟩
    intro H ⟨h1, h2⟩
    have hobj_eq : H.obj = H₀.obj := by
      funext x
      exact pbObj_ext
        (congrFun (congrArg Functor.obj h1) x)
        (congrFun (congrArg Functor.obj h2) x)
    cases H with
    | mk obj₁ map₁ mid₁ mcomp₁ =>
      dsimp only at hobj_eq h1 h2
      subst hobj_eq
      have hmap_eq : @map₁ = @H₀.map := by
        funext x y f
        have hf1 := functor_map_eq h1 f
        have hf2 := functor_map_eq h2 f
        have hfst : (map₁ f).fst = V.map f :=
          (I.comp_id (map₁ f).fst).symm.trans (hf1.trans (I.id_comp (V.map f)))
        have hsnd : (map₁ f).snd = F.map f :=
          (E.comp_id (map₁ f).snd).symm.trans (hf2.trans (E.id_comp (F.map f)))
        exact pbHom_ext hfst hsnd
      cases hmap_eq
      rfl
  · -- Part 3: 2-cell (2-cartesian) universal property of pullback in Cat
    intro X I E B u p H₁ H₂
    refine ⟨{
      toFun := λ γ ↦
        ⟨({ app := λ x ↦ (γ.app x).fst
            naturality := λ f ↦ congrArg PbHom.fst (γ.naturality f) },
          { app := λ x ↦ (γ.app x).snd
            naturality := λ f ↦ congrArg PbHom.snd (γ.naturality f) }),
          λ x ↦ (γ.app x).compat⟩
      invFun := λ pair ↦
        { app := λ x ↦ ⟨pair.1.1.app x, pair.1.2.app x, pair.2 x⟩
          naturality := λ f ↦ pbHom_ext (pair.1.1.naturality f) (pair.1.2.naturality f) }
      left_inv := λ γ ↦ by
        apply natTrans_ext
        funext x
        exact pbHom_ext rfl rfl
      right_inv := λ pair ↦ by
        cases pair with
        | mk p1 p2 =>
          cases p1 with
          | mk β α =>
            cases β
            cases α
            rfl }⟩
  · -- The constant functor misses the source of the arrow from false to true.
    let C : SmallCat :=
      ⟨Bool, λ _ _ ↦ Unit, λ _ ↦ (), λ _ _ ↦ (),
        λ _ ↦ rfl, λ _ ↦ rfl, λ _ _ _ ↦ rfl⟩
    let p : Functor C C :=
      ⟨λ _ ↦ true, λ _ ↦ (), λ _ ↦ rfl, λ _ _ ↦ rfl⟩
    refine ⟨C, C, p, λ h ↦ ?_⟩
    obtain ⟨_, e, _⟩ := h true false ()
    exact Bool.noConfusion e
