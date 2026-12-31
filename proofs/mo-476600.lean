import OMAStatements.S_mo_476600
import Mathlib
-- Credit: @pankajarm

namespace OMA.X114w5c
open OMA.S_mo_476600

theorem castHom_heq (C : SmallCat) {X₁ X₂ Y₁ Y₂ : C.Obj} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    (f : C.Hom X₁ Y₁) : HEq (castHom C hX hY f) f := by subst hX; subst hY; rfl

theorem comp_heq (C : SmallCat) {a a' b b' c c' : C.Obj} (ha : a = a') (hb : b = b') (hc : c = c')
    {g : C.Hom b c} {g' : C.Hom b' c'} {f : C.Hom a b} {f' : C.Hom a' b'}
    (hg : HEq g g') (hf : HEq f f') : HEq (C.comp g f) (C.comp g' f') := by
  subst ha hb hc; cases hg; cases hf; rfl

theorem id_heq (C : SmallCat) {a a' : C.Obj} (h : a = a') : HEq (C.id a) (C.id a') := by
  subst h; rfl

theorem onHom_heq {C D : SmallCat} (F : CatFunctor C D) {a a' b b' : C.Obj} (ha : a = a')
    (hb : b = b') {f : C.Hom a b} {f' : C.Hom a' b'} (h : HEq f f') :
    HEq (F.onHom f) (F.onHom f') := by
  subst ha hb; cases h; rfl

/-- extensionality for slice morphisms: only the underlying functor matters -/
theorem sliceHom_ext {B : SmallCat} {X Y : SliceObj B} (F G : SliceHom X Y)
    (h1 : ∀ x, F.func.onObj x = G.func.onObj x)
    (h2 : ∀ {x y} (u : X.cat.Hom x y), HEq (F.func.onHom u) (G.func.onHom u)) : F = G := by
  obtain ⟨⟨fo, fh, _, _⟩, _, _⟩ := F
  obtain ⟨⟨go, gh, _, _⟩, _, _⟩ := G
  have e1 : fo = go := funext h1
  subst e1
  have e2 : @fh = @gh := by
    funext x y u
    exact eq_of_heq (h2 u)
  subst e2
  rfl

section Pi
variable {E B : SmallCat} (p : CatFunctor E B) (Y : SliceObj E)

structure RObj where
  b : B.Obj
  so : (e : E.Obj) → b = p.onObj e → Y.cat.Obj
  so_eq : ∀ e h, Y.proj.onObj (so e h) = e
  sh : ∀ {e e' : E.Obj} (h : b = p.onObj e) (h' : b = p.onObj e') (f : E.Hom e e'),
    HEq (B.id b) (p.onHom f) → Y.cat.Hom (so e h) (so e' h')
  sh_eq : ∀ {e e' : E.Obj} h h' (f : E.Hom e e') hf, HEq (Y.proj.onHom (sh h h' f hf)) f
  sh_id : ∀ e h hf, sh h h (E.id e) hf = Y.cat.id (so e h)
  sh_comp : ∀ {e e' e'' : E.Obj} h h' h'' (f : E.Hom e e') (g : E.Hom e' e'') hf hg hgf,
    sh h h'' (E.comp g f) hgf = Y.cat.comp (sh h' h'' g hg) (sh h h' f hf)

variable {p Y}

structure RHom (X1 X2 : RObj p Y) where
  β : B.Hom X1.b X2.b
  ψ : ∀ {e e' : E.Obj} (h : X1.b = p.onObj e) (h' : X2.b = p.onObj e') (f : E.Hom e e'),
    HEq β (p.onHom f) → Y.cat.Hom (X1.so e h) (X2.so e' h')
  ψ_eq : ∀ {e e' : E.Obj} h h' (f : E.Hom e e') hf, HEq (Y.proj.onHom (ψ h h' f hf)) f
  ψ_l : ∀ {e0 e e' : E.Obj} h0 h h' (v : E.Hom e0 e) (f : E.Hom e e') hv hf hfv,
    ψ h0 h' (E.comp f v) hfv = Y.cat.comp (ψ h h' f hf) (X1.sh h0 h v hv)
  ψ_r : ∀ {e e' e'' : E.Obj} h h' h'' (f : E.Hom e e') (v : E.Hom e' e'') hf hv hvf,
    ψ h h'' (E.comp v f) hvf = Y.cat.comp (X2.sh h' h'' v hv) (ψ h h' f hf)

theorem RHom.ψ_congr {X1 X2 : RObj p Y} (F : RHom X1 X2) {e e' : E.Obj} (h : X1.b = p.onObj e)
    (h' : X2.b = p.onObj e') {f f' : E.Hom e e'} (hff : f = f') hf hf' :
    F.ψ h h' f hf = F.ψ h h' f' hf' := by subst hff; rfl

theorem RHom.ext' {X1 X2 : RObj p Y} (F G : RHom X1 X2) (hβ : F.β = G.β)
    (hψ : ∀ {e e' : E.Obj} (h : X1.b = p.onObj e) (h' : X2.b = p.onObj e') (f : E.Hom e e') hf hg,
      F.ψ h h' f hf = G.ψ h h' f hg) : F = G := by
  obtain ⟨β1, ψ1, _, _, _⟩ := F
  obtain ⟨β2, ψ2, _, _, _⟩ := G
  simp only at hβ
  subst hβ
  have : @ψ1 = @ψ2 := by
    funext e e' h h' f hf
    exact hψ h h' f hf hf
  subst this
  rfl

/-- lying over: composites -/
theorem over_comp {b0 b1 b2 : B.Obj} {e0 e1 e2 : E.Obj} (h0 : b0 = p.onObj e0)
    (h1 : b1 = p.onObj e1) (h2 : b2 = p.onObj e2) {β1 : B.Hom b0 b1} {β2 : B.Hom b1 b2}
    {f1 : E.Hom e0 e1} {f2 : E.Hom e1 e2} (hf1 : HEq β1 (p.onHom f1)) (hf2 : HEq β2 (p.onHom f2)) :
    HEq (B.comp β2 β1) (p.onHom (E.comp f2 f1)) := by
  rw [p.map_comp]; exact comp_heq B h0 h1 h2 hf2 hf1

theorem over_comp_id_r {b0 b2 : B.Obj} {e0 e1 e2 : E.Obj} (h0 : b0 = p.onObj e0)
    (h1 : b0 = p.onObj e1) (h2 : b2 = p.onObj e2) {β : B.Hom b0 b2}
    {v : E.Hom e0 e1} {f : E.Hom e1 e2} (hv : HEq (B.id b0) (p.onHom v)) (hf : HEq β (p.onHom f)) :
    HEq β (p.onHom (E.comp f v)) := by
  have := over_comp h0 h1 h2 hv hf
  rwa [B.comp_id_right] at this

theorem over_comp_id_l {b0 b2 : B.Obj} {e0 e1 e2 : E.Obj} (h0 : b0 = p.onObj e0)
    (h1 : b2 = p.onObj e1) (h2 : b2 = p.onObj e2) {β : B.Hom b0 b2}
    {f : E.Hom e0 e1} {v : E.Hom e1 e2} (hf : HEq β (p.onHom f)) (hv : HEq (B.id b2) (p.onHom v)) :
    HEq β (p.onHom (E.comp v f)) := by
  have := over_comp h0 h1 h2 hf hv
  rwa [B.comp_id_left] at this


def mkLift {e0 e2 : E.Obj} {f : E.Hom e0 e2} {b : B.Obj} {α : B.Hom (p.onObj e0) b}
    {β : B.Hom b (p.onObj e2)} (mid : E.Obj) (hm : p.onObj mid = b) (f1 : E.Hom e0 mid)
    (f2 : E.Hom mid e2) (h1 : HEq (p.onHom f1) α) (h2 : HEq (p.onHom f2) β)
    (hc : E.comp f2 f1 = f) : FactLift p f α β :=
  ⟨mid, hm, f1, f2, eq_of_heq ((castHom_heq _ _ _ _).trans h1),
    eq_of_heq ((castHom_heq _ _ _ _).trans h2), hc⟩

theorem lift_pf1 {e0 e2 : E.Obj} {f : E.Hom e0 e2} {b : B.Obj} {α : B.Hom (p.onObj e0) b}
    {β : B.Hom b (p.onObj e2)} (L : FactLift p f α β) : HEq (p.onHom L.f₁) α :=
  (castHom_heq _ _ _ _).symm.trans (heq_of_eq L.pf₁)

theorem lift_pf2 {e0 e2 : E.Obj} {f : E.Hom e0 e2} {b : B.Obj} {α : B.Hom (p.onObj e0) b}
    {β : B.Hom b (p.onObj e2)} (L : FactLift p f α β) : HEq (p.onHom L.f₂) β :=
  (castHom_heq _ _ _ _).symm.trans (heq_of_eq L.pf₂)

variable {X1 X2 X3 : RObj p Y}

def compVal (F : RHom X1 X2) (G : RHom X2 X3) {e e'' : E.Obj} (h : X1.b = p.onObj e)
    (h'' : X3.b = p.onObj e'') {g : E.Hom e e''}
    (L : FactLift p g (castHom B h rfl F.β) (castHom B rfl h'' G.β)) :
    Y.cat.Hom (X1.so e h) (X3.so e'' h'') :=
  Y.cat.comp (G.ψ L.mid_eq.symm h'' L.f₂ ((lift_pf2 L).trans (castHom_heq _ _ _ _)).symm)
    (F.ψ h L.mid_eq.symm L.f₁ ((lift_pf1 L).trans (castHom_heq _ _ _ _)).symm)

theorem compVal_step (F : RHom X1 X2) (G : RHom X2 X3) {e e'' : E.Obj} (h : X1.b = p.onObj e)
    (h'' : X3.b = p.onObj e'') {g : E.Hom e e''}
    (L1 L2 : FactLift p g (castHom B h rfl F.β) (castHom B rfl h'' G.β))
    (hs : FactStep L1 L2) : compVal F G h h'' L1 = compVal F G h h'' L2 := by
  obtain ⟨v, hv, hv1, hv2⟩ := hs
  have hvv : HEq (B.id X2.b) (p.onHom v) :=
    ((castHom_heq _ _ _ _).symm.trans (heq_of_eq hv)).symm
  have hf2 : HEq G.β (p.onHom L2.f₂) := ((lift_pf2 L2).trans (castHom_heq _ _ _ _)).symm
  have hf1 : HEq F.β (p.onHom L1.f₁) := ((lift_pf1 L1).trans (castHom_heq _ _ _ _)).symm
  unfold compVal
  rw [G.ψ_congr _ _ hv2.symm _ (over_comp_id_r L1.mid_eq.symm L2.mid_eq.symm h'' hvv hf2),
    G.ψ_l L1.mid_eq.symm L2.mid_eq.symm h'' v L2.f₂ hvv hf2, Y.cat.comp_assoc,
    ← F.ψ_r h L1.mid_eq.symm L2.mid_eq.symm L1.f₁ v hf1 hvv
      (over_comp_id_l h L1.mid_eq.symm L2.mid_eq.symm hf1 hvv)]
  congr 1
  exact F.ψ_congr _ _ hv1 _ _

theorem compVal_zig (F : RHom X1 X2) (G : RHom X2 X3) {e e'' : E.Obj} (h : X1.b = p.onObj e)
    (h'' : X3.b = p.onObj e'') {g : E.Hom e e''}
    (L1 L2 : FactLift p g (castHom B h rfl F.β) (castHom B rfl h'' G.β))
    (hz : FactZigzag L1 L2) : compVal F G h h'' L1 = compVal F G h h'' L2 := by
  induction hz with
  | refl => rfl
  | fwd hs _ ih => exact (compVal_step F G h h'' _ _ hs).trans ih
  | bwd hs _ ih => exact (compVal_step F G h h'' _ _ hs).symm.trans ih


theorem comp_ok (F : RHom X1 X2) (G : RHom X2 X3) {e e'' : E.Obj} (h : X1.b = p.onObj e)
    (h'' : X3.b = p.onObj e'') {g : E.Hom e e''} (hg : HEq (B.comp G.β F.β) (p.onHom g)) :
    B.comp (castHom B rfl h'' G.β) (castHom B h rfl F.β) = p.onHom g :=
  eq_of_heq ((comp_heq B h.symm rfl h''.symm (castHom_heq _ _ _ _) (castHom_heq _ _ _ _)).trans hg)

theorem compVal_eq (F : RHom X1 X2) (G : RHom X2 X3) {e e'' : E.Obj} (h : X1.b = p.onObj e)
    (h'' : X3.b = p.onObj e'') {g : E.Hom e e''}
    (L : FactLift p g (castHom B h rfl F.β) (castHom B rfl h'' G.β)) :
    HEq (Y.proj.onHom (compVal F G h h'' L)) g := by
  unfold compVal
  rw [Y.proj.map_comp]
  refine HEq.trans ?_ (heq_of_eq L.comp_eq)
  exact comp_heq E (X1.so_eq _ _) (X2.so_eq _ _) (X3.so_eq _ _) (G.ψ_eq _ _ _ _) (F.ψ_eq _ _ _ _)

theorem hf1_of (F : RHom X1 X2) (G : RHom X2 X3) {e e'' : E.Obj} {h : X1.b = p.onObj e}
    {h'' : X3.b = p.onObj e''} {g : E.Hom e e''}
    (L : FactLift p g (castHom B h rfl F.β) (castHom B rfl h'' G.β)) :
    HEq F.β (p.onHom L.f₁) := ((lift_pf1 L).trans (castHom_heq _ _ _ _)).symm

theorem hf2_of (F : RHom X1 X2) (G : RHom X2 X3) {e e'' : E.Obj} {h : X1.b = p.onObj e}
    {h'' : X3.b = p.onObj e''} {g : E.Hom e e''}
    (L : FactLift p g (castHom B h rfl F.β) (castHom B rfl h'' G.β)) :
    HEq G.β (p.onHom L.f₂) := ((lift_pf2 L).trans (castHom_heq _ _ _ _)).symm

theorem lift_cond {e0 e2 : E.Obj} {f : E.Hom e0 e2} {b : B.Obj} {α : B.Hom (p.onObj e0) b}
    {β : B.Hom b (p.onObj e2)} (L : FactLift p f α β) : B.comp β α = p.onHom f := by
  apply eq_of_heq
  rw [← L.comp_eq, p.map_comp]
  exact comp_heq B rfl L.mid_eq.symm rfl (lift_pf2 L).symm (lift_pf1 L).symm

theorem compVal_l (hp : IsConduche p) (F : RHom X1 X2) (G : RHom X2 X3) {e0 e e'' : E.Obj}
    (h0 : X1.b = p.onObj e0) (h : X1.b = p.onObj e) (h'' : X3.b = p.onObj e'')
    {g : E.Hom e e''} (v : E.Hom e0 e) (hv : HEq (B.id X1.b) (p.onHom v))
    (L : FactLift p g (castHom B h rfl F.β) (castHom B rfl h'' G.β))
    (L' : FactLift p (E.comp g v) (castHom B h0 rfl F.β) (castHom B rfl h'' G.β)) :
    compVal F G h0 h'' L' = Y.cat.comp (compVal F G h h'' L) (X1.sh h0 h v hv) := by
  let L'' : FactLift p (E.comp g v) (castHom B h0 rfl F.β) (castHom B rfl h'' G.β) :=
    mkLift L.mid L.mid_eq (E.comp L.f₁ v) L.f₂
      ((over_comp_id_r h0 h L.mid_eq.symm hv (hf1_of F G L)).symm.trans
        (castHom_heq _ _ _ _).symm) (lift_pf2 L) (by rw [← E.comp_assoc, L.comp_eq])
  rw [compVal_zig F G h0 h'' L' L'' ((hp _ _ _ (lift_cond L')).2 L' L'')]
  unfold compVal
  rw [Y.cat.comp_assoc]
  congr 1
  exact F.ψ_l _ _ _ _ _ _ _ _

theorem compVal_r (hp : IsConduche p) (F : RHom X1 X2) (G : RHom X2 X3) {e e'' e3 : E.Obj}
    (h : X1.b = p.onObj e) (h'' : X3.b = p.onObj e'') (h3 : X3.b = p.onObj e3)
    {g : E.Hom e e''} (v : E.Hom e'' e3) (hv : HEq (B.id X3.b) (p.onHom v))
    (L : FactLift p g (castHom B h rfl F.β) (castHom B rfl h'' G.β))
    (L' : FactLift p (E.comp v g) (castHom B h rfl F.β) (castHom B rfl h3 G.β)) :
    compVal F G h h3 L' = Y.cat.comp (X3.sh h'' h3 v hv) (compVal F G h h'' L) := by
  let L'' : FactLift p (E.comp v g) (castHom B h rfl F.β) (castHom B rfl h3 G.β) :=
    mkLift L.mid L.mid_eq L.f₁ (E.comp v L.f₂) (lift_pf1 L)
      ((over_comp_id_l L.mid_eq.symm h'' h3 (hf2_of F G L) hv).symm.trans
        (castHom_heq _ _ _ _).symm) (by rw [E.comp_assoc, L.comp_eq])
  rw [compVal_zig F G h h3 L' L'' ((hp _ _ _ (lift_cond L')).2 L' L'')]
  unfold compVal
  rw [← Y.cat.comp_assoc]
  congr 1
  exact G.ψ_r _ _ _ _ _ _ _ _

noncomputable def RComp (hp : IsConduche p) (F : RHom X1 X2) (G : RHom X2 X3) : RHom X1 X3 where
  β := B.comp G.β F.β
  ψ h h'' g hg := compVal F G h h'' (Classical.choice (hp g _ _ (comp_ok F G h h'' hg)).1)
  ψ_eq h h'' g hg := compVal_eq F G h h'' _
  ψ_l h0 h h'' v _ hv _ _ := compVal_l hp F G h0 h h'' v hv _ _
  ψ_r h h'' h3 _ v _ hv _ := compVal_r hp F G h h'' h3 v hv _ _

theorem RComp_ψ (hp : IsConduche p) (F : RHom X1 X2) (G : RHom X2 X3) {e e'' : E.Obj}
    (h : X1.b = p.onObj e) (h'' : X3.b = p.onObj e'') (g : E.Hom e e'') hg
    (L : FactLift p g (castHom B h rfl F.β) (castHom B rfl h'' G.β)) :
    (RComp hp F G).ψ h h'' g hg = compVal F G h h'' L :=
  compVal_zig F G h h'' _ L ((hp _ _ _ (lift_cond L)).2 _ L)


def RId (X : RObj p Y) : RHom X X where
  β := B.id X.b
  ψ := X.sh
  ψ_eq := X.sh_eq
  ψ_l h0 h h' v f hv hf hfv := X.sh_comp h0 h h' v f hv hf hfv
  ψ_r h h' h'' f v hf hv hvf := X.sh_comp h h' h'' f v hf hv hvf

theorem RComp_id_left (hp : IsConduche p) (F : RHom X1 X2) : RComp hp F (RId X2) = F := by
  refine RHom.ext' _ _ (B.comp_id_left _) ?_
  intro e e' h h' g hf hg
  rw [RComp_ψ hp F (RId X2) h h' g hf (mkLift e' h'.symm g (E.id e')
    (hg.symm.trans (castHom_heq _ _ _ _).symm)
    (by rw [p.map_id]; exact (id_heq B h'.symm).trans (castHom_heq _ _ _ _).symm)
    (E.comp_id_left g))]
  unfold compVal
  exact (congrArg (Y.cat.comp · _) (X2.sh_id _ _ _)).trans (Y.cat.comp_id_left _)

theorem RComp_id_right (hp : IsConduche p) (F : RHom X1 X2) : RComp hp (RId X1) F = F := by
  refine RHom.ext' _ _ (B.comp_id_right _) ?_
  intro e e' h h' g hf hg
  rw [RComp_ψ hp (RId X1) F h h' g hf (mkLift e h.symm (E.id e) g
    (by rw [p.map_id]; exact (id_heq B h.symm).trans (castHom_heq _ _ _ _).symm)
    (hg.symm.trans (castHom_heq _ _ _ _).symm)
    (E.comp_id_right g))]
  unfold compVal
  exact (congrArg (Y.cat.comp _ ·) (X1.sh_id _ _ _)).trans (Y.cat.comp_id_right _)

theorem RComp_assoc (hp : IsConduche p) {X4 : RObj p Y} (F : RHom X1 X2) (G : RHom X2 X3)
    (H : RHom X3 X4) : RComp hp F (RComp hp G H) = RComp hp (RComp hp F G) H := by
  refine RHom.ext' _ _ (B.comp_assoc _ _ _) ?_
  intro e e'' h h'' g hf hg
  obtain ⟨L⟩ := (hp g _ _ (comp_ok F (RComp hp G H) h h'' hf)).1
  obtain ⟨M⟩ := (hp L.f₂ _ _ (comp_ok G H L.mid_eq.symm h'' (hf2_of F (RComp hp G H) L))).1
  let N : FactLift p g (castHom B h rfl (RComp hp F G).β) (castHom B rfl h'' H.β) :=
    mkLift M.mid M.mid_eq (E.comp M.f₁ L.f₁) M.f₂
      ((over_comp h L.mid_eq.symm M.mid_eq.symm (hf1_of F (RComp hp G H) L)
        (hf1_of G H M)).symm.trans (castHom_heq _ _ _ _).symm) (lift_pf2 M)
      (by rw [← E.comp_assoc, M.comp_eq, L.comp_eq])
  let K : FactLift p (E.comp M.f₁ L.f₁) (castHom B h rfl F.β)
      (castHom B rfl M.mid_eq.symm G.β) :=
    mkLift L.mid L.mid_eq L.f₁ M.f₁ (lift_pf1 L)
      ((hf1_of G H M).symm.trans (castHom_heq _ _ _ _).symm) rfl
  rw [RComp_ψ hp F (RComp hp G H) h h'' g hf L, RComp_ψ hp (RComp hp F G) H h h'' g hg N]
  unfold compVal
  rw [RComp_ψ hp G H _ _ _ _ M]
  have := RComp_ψ hp F G h M.mid_eq.symm (E.comp M.f₁ L.f₁)
    ((hf1_of (RComp hp F G) H N)) K
  unfold compVal at this
  refine Eq.trans ?_ (congrArg (Y.cat.comp _) this.symm)
  unfold compVal
  rw [Y.cat.comp_assoc]
  rfl


variable (Y) in
noncomputable def RCat (hp : IsConduche p) : SmallCat where
  Obj := RObj p Y
  Hom := RHom
  id := RId
  comp G F := RComp hp F G
  comp_id_left F := RComp_id_left hp F
  comp_id_right F := RComp_id_right hp F
  comp_assoc H G F := RComp_assoc hp F G H

variable (Y) in
noncomputable def RS (hp : IsConduche p) : SliceObj B where
  cat := RCat Y hp
  proj :=
    { onObj := fun X => X.b
      onHom := fun F => F.β
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }

theorem RObj.ext' (X1 X2 : RObj p Y) (hb : X1.b = X2.b)
    (hso : ∀ e h1 h2, X1.so e h1 = X2.so e h2)
    (hsh : ∀ {e e' : E.Obj} h1 h1' h2 h2' (f : E.Hom e e') hf1 hf2,
      HEq (X1.sh h1 h1' f hf1) (X2.sh h2 h2' f hf2)) : X1 = X2 := by
  obtain ⟨b1, so1, _, sh1, _, _, _⟩ := X1
  obtain ⟨b2, so2, _, sh2, _, _, _⟩ := X2
  simp only at hb
  subst hb
  have : so1 = so2 := funext fun e => funext fun h => hso e h h
  subst this
  have : @sh1 = @sh2 := by
    funext e e' h h' f hf
    exact eq_of_heq (hsh h h' h h' f hf hf)
  subst this
  rfl

theorem RHom.hext {X1 X2 X1' X2' : RObj p Y} (h1 : X1 = X1') (h2 : X2 = X2') (F : RHom X1 X2)
    (F' : RHom X1' X2') (hβ : HEq F.β F'.β)
    (hψ : ∀ {e e' : E.Obj} hA hB hC hD (f : E.Hom e e') hf hf',
      HEq (F.ψ hA hB f hf) (F'.ψ hC hD f hf')) : HEq F F' := by
  subst h1 h2
  exact heq_of_eq (RHom.ext' F F' (eq_of_heq hβ)
    (fun h h' f hf hf' => eq_of_heq (hψ h h' h h' f hf hf')))

theorem RHom.ψ_eqF {X1 X2 : RObj p Y} {F F' : RHom X1 X2} (hF : F = F') {e e' : E.Obj}
    (h : X1.b = p.onObj e) (h' : X2.b = p.onObj e') (f : E.Hom e e') hf hf' :
    F.ψ h h' f hf = F'.ψ h h' f hf' := by subst hF; rfl

end Pi

section Map
variable {E B : SmallCat} {p : CatFunctor E B} {Y1 Y2 : SliceObj E}

theorem slice_hom_heq (G' : SliceHom Y1 Y2) {a b : Y1.cat.Obj} (u : Y1.cat.Hom a b) :
    HEq (Y2.proj.onHom (G'.func.onHom u)) (Y1.proj.onHom u) :=
  (castHom_heq _ _ _ _).symm.trans (heq_of_eq (G'.comm_hom u))

def RObjMap (G' : SliceHom Y1 Y2) (X : RObj p Y1) : RObj p Y2 where
  b := X.b
  so e h := G'.func.onObj (X.so e h)
  so_eq e h := (G'.comm_obj _).trans (X.so_eq e h)
  sh h h' f hf := G'.func.onHom (X.sh h h' f hf)
  sh_eq h h' f hf := (slice_hom_heq G' _).trans (X.sh_eq h h' f hf)
  sh_id e h hf := by rw [X.sh_id]; exact G'.func.map_id _
  sh_comp h h' h'' f g hf hg hgf := by rw [X.sh_comp h h' h'' f g hf hg hgf]; exact G'.func.map_comp _ _

def RHomMap (G' : SliceHom Y1 Y2) {X1 X2 : RObj p Y1} (F : RHom X1 X2) :
    RHom (RObjMap G' X1) (RObjMap G' X2) where
  β := F.β
  ψ h h' f hf := G'.func.onHom (F.ψ h h' f hf)
  ψ_eq h h' f hf := (slice_hom_heq G' _).trans (F.ψ_eq h h' f hf)
  ψ_l h0 h h' v f hv hf hfv := by
    rw [F.ψ_l h0 h h' v f hv hf hfv]; exact G'.func.map_comp _ _
  ψ_r h h' h'' f v hf hv hvf := by
    rw [F.ψ_r h h' h'' f v hf hv hvf]; exact G'.func.map_comp _ _

noncomputable def RMapS (hp : IsConduche p) (G' : SliceHom Y1 Y2) :
    SliceHom (RS Y1 hp) (RS Y2 hp) where
  func :=
    { onObj := RObjMap G'
      onHom := RHomMap G'
      map_id := fun X => RHom.ext' _ _ rfl (fun _ _ _ _ _ => rfl)
      map_comp := fun {X1 X2 X3} G F => by
        refine RHom.ext' _ _ rfl ?_
        intro e e'' h h'' g hf hg
        obtain ⟨L⟩ := (hp g _ _ (comp_ok F G h h'' hf)).1
        show G'.func.onHom ((RComp hp F G).ψ h h'' g hf) =
          (RComp hp (RHomMap G' F) (RHomMap G' G)).ψ h h'' g hg
        rw [RComp_ψ hp F G h h'' g hf L, RComp_ψ hp (RHomMap G' F) (RHomMap G' G) h h'' g hg L]
        exact G'.func.map_comp _ _ }
  comm_obj _ := rfl
  comm_hom _ := rfl

end Map

section Adj
variable {E B : SmallCat} {p : CatFunctor E B} {X : SliceObj B} {Y : SliceObj E}

theorem pbHom_ext {a b : PullbackObjCarrier p X} {m m' : PullbackHom a b} (hu : m.u = m'.u)
    (hf : m.f = m'.f) : m = m' := by
  obtain ⟨u, f, _⟩ := m
  obtain ⟨u', f', _⟩ := m'
  simp only at hu hf
  subst hu hf
  rfl

theorem pb_slice_heq (Φ : SliceHom (pullbackObj p X) Y) {a b : PullbackObjCarrier p X}
    (m : PullbackHom a b) : HEq (Y.proj.onHom (Φ.func.onHom m)) m.f :=
  (castHom_heq _ _ _ _).symm.trans (heq_of_eq (Φ.comm_hom m))

def fwdObj (Φ : SliceHom (pullbackObj p X) Y) (x : X.cat.Obj) : RObj p Y where
  b := X.proj.onObj x
  so e h := Φ.func.onObj ⟨x, e, h⟩
  so_eq e h := Φ.comm_obj ⟨x, e, h⟩
  sh {e e'} h h' f hf := Φ.func.onHom
    (⟨X.cat.id x, f, eq_of_heq ((castHom_heq _ _ _ _).trans (by rw [X.proj.map_id]; exact hf))⟩ :
      PullbackHom (p := p) (X := X) ⟨x, e, h⟩ ⟨x, e', h'⟩)
  sh_eq _ _ _ _ := pb_slice_heq Φ _
  sh_id e h _ := Φ.func.map_id ⟨x, e, h⟩
  sh_comp _ _ _ _ _ _ _ _ :=
    by
      refine (congrArg Φ.func.onHom (pbHom_ext ?_ ?_)).trans (Φ.func.map_comp _ _)
      · exact (X.cat.comp_id_left _).symm
      · rfl

def fwdHom (Φ : SliceHom (pullbackObj p X) Y) {x x' : X.cat.Obj} (u : X.cat.Hom x x') :
    RHom (fwdObj Φ x) (fwdObj Φ x') where
  β := X.proj.onHom u
  ψ {e e'} h h' f hf := Φ.func.onHom
    (⟨u, f, eq_of_heq ((castHom_heq _ _ _ _).trans hf)⟩ :
      PullbackHom (p := p) (X := X) ⟨x, e, h⟩ ⟨x', e', h'⟩)
  ψ_eq _ _ _ _ := pb_slice_heq Φ _
  ψ_l _ _ _ _ _ _ _ _ :=
    by
      refine (congrArg Φ.func.onHom (pbHom_ext ?_ ?_)).trans (Φ.func.map_comp _ _)
      · exact (X.cat.comp_id_right u).symm
      · rfl
  ψ_r _ _ _ _ _ _ _ _ :=
    by
      refine (congrArg Φ.func.onHom (pbHom_ext ?_ ?_)).trans (Φ.func.map_comp _ _)
      · exact (X.cat.comp_id_left u).symm
      · rfl

noncomputable def fwd (hp : IsConduche p) (Φ : SliceHom (pullbackObj p X) Y) :
    SliceHom X (RS Y hp) where
  func :=
    { onObj := fwdObj Φ
      onHom := fwdHom Φ
      map_id := fun x => RHom.ext' _ _ (X.proj.map_id x) (fun _ _ _ _ _ => rfl)
      map_comp := fun {x x' x''} g f => by
        refine RHom.ext' _ _ (X.proj.map_comp g f) ?_
        intro e e'' h h'' k hk hk'
        obtain ⟨L⟩ := (hp k _ _ (comp_ok (fwdHom Φ f) (fwdHom Φ g) h h'' hk')).1
        show _ = (RComp hp (fwdHom Φ f) (fwdHom Φ g)).ψ h h'' k hk'
        rw [RComp_ψ hp _ _ h h'' k hk' L]
        unfold compVal
        refine Eq.trans ?_ (Φ.func.map_comp _ _)
        exact congrArg Φ.func.onHom (pbHom_ext rfl L.comp_eq.symm) }
  comm_obj _ := rfl
  comm_hom _ := rfl

theorem bwd_hb (hp : IsConduche p) (G : SliceHom X (RS Y hp)) (a : PullbackObjCarrier p X) :
    (G.func.onObj a.x).b = p.onObj a.e := (G.comm_obj a.x).trans a.eq_b

theorem bwd_pr (hp : IsConduche p) (G : SliceHom X (RS Y hp)) {a b : PullbackObjCarrier p X}
    (m : PullbackHom a b) : HEq (G.func.onHom m.u).β (p.onHom m.f) :=
  ((castHom_heq _ _ _ _).symm.trans (heq_of_eq (G.comm_hom m.u))).trans
    ((castHom_heq _ _ _ _).symm.trans (heq_of_eq m.eq_hom))

noncomputable def bwd (hp : IsConduche p) (G : SliceHom X (RS Y hp)) :
    SliceHom (pullbackObj p X) Y where
  func :=
    { onObj := fun a => (G.func.onObj a.x).so a.e (bwd_hb hp G a)
      onHom := fun {a b} m => (G.func.onHom m.u).ψ (bwd_hb hp G a) (bwd_hb hp G b) m.f
        (bwd_pr hp G m)
      map_id := fun a => by
        refine (RHom.ψ_eqF (G.func.map_id a.x) _ _ _ _ ?_).trans
          ((G.func.onObj a.x).sh_id _ _ _)
        show HEq (B.id _) (p.onHom (E.id a.e))
        rw [p.map_id]; exact id_heq B (bwd_hb hp G a)
      map_comp := fun {a b c} g f => by
        refine (RHom.ψ_eqF (G.func.map_comp g.u f.u) _ _ _ _ ?_).trans ?_
        · show HEq (B.comp (G.func.onHom g.u).β (G.func.onHom f.u).β) _
          exact over_comp (bwd_hb hp G a) (bwd_hb hp G b) (bwd_hb hp G c) (bwd_pr hp G f)
            (bwd_pr hp G g)
        · exact RComp_ψ hp _ _ _ _ _ _ (mkLift b.e (bwd_hb hp G b).symm f.f g.f
            ((bwd_pr hp G f).symm.trans (castHom_heq _ _ _ _).symm)
            ((bwd_pr hp G g).symm.trans (castHom_heq _ _ _ _).symm) rfl) }
  comm_obj a := (G.func.onObj a.x).so_eq a.e _
  comm_hom m := eq_of_heq ((castHom_heq _ _ _ _).trans ((G.func.onHom m.u).ψ_eq _ _ _ _))

end Adj

section Adj2
variable {E B : SmallCat} {p : CatFunctor E B}

theorem bwd_fwd (hp : IsConduche p) {X : SliceObj B} {Y : SliceObj E}
    (Φ : SliceHom (pullbackObj p X) Y) : bwd hp (fwd hp Φ) = Φ :=
  sliceHom_ext _ _ (fun _ => rfl) (fun _ => HEq.rfl)

theorem fwd_bwd_obj (hp : IsConduche p) {X : SliceObj B} {Y : SliceObj E}
    (G : SliceHom X (RS Y hp)) (x : X.cat.Obj) :
    (fwd hp (bwd hp G)).func.onObj x = G.func.onObj x := by
  refine RObj.ext' _ _ (G.comm_obj x).symm (fun _ _ _ => rfl) ?_
  intro e e' h1 h1' h2 h2' f hf1 hf2
  refine heq_of_eq ((RHom.ψ_eqF (G.func.map_id x) _ _ _ _ ?_).trans rfl)
  exact (id_heq B (G.comm_obj x)).trans hf1

theorem fwd_bwd (hp : IsConduche p) {X : SliceObj B} {Y : SliceObj E}
    (G : SliceHom X (RS Y hp)) : fwd hp (bwd hp G) = G := by
  refine sliceHom_ext _ _ (fwd_bwd_obj hp G) ?_
  intro x x' u
  refine RHom.hext (fwd_bwd_obj hp G x) (fwd_bwd_obj hp G x') _ _ ?_ ?_
  · exact ((castHom_heq _ _ _ _).symm.trans (heq_of_eq (G.comm_hom u))).symm
  · intro e e' hA hB hC hD f hf hf'
    rfl

theorem nat1 (hp : IsConduche p) {X₁ X₂ : SliceObj B} {Y : SliceObj E} (F : SliceHom X₁ X₂)
    (Φ : SliceHom (pullbackObj p X₂) Y) :
    fwd hp (sliceComp Φ (pullbackMap p F)) = sliceComp (fwd hp Φ) F := by
  have hobj : ∀ x, (fwd hp (sliceComp Φ (pullbackMap p F))).func.onObj x =
      (sliceComp (fwd hp Φ) F).func.onObj x := by
    intro x
    refine RObj.ext' _ _ (F.comm_obj x).symm (fun _ _ _ => rfl) ?_
    intro e e' h1 h1' h2 h2' f hf1 hf2
    exact heq_of_eq (congrArg Φ.func.onHom (pbHom_ext (F.func.map_id x) rfl))
  refine sliceHom_ext _ _ hobj ?_
  intro x x' u
  refine RHom.hext (hobj x) (hobj x') _ _ ?_ ?_
  · exact ((castHom_heq _ _ _ _).symm.trans (heq_of_eq (F.comm_hom u))).symm
  · intro e e' hA hB hC hD f hf hf'
    rfl

theorem nat2 (hp : IsConduche p) {X : SliceObj B} {Y₁ Y₂ : SliceObj E} (G' : SliceHom Y₁ Y₂)
    (Φ : SliceHom (pullbackObj p X) Y₁) :
    fwd hp (sliceComp G' Φ) = sliceComp (RMapS hp G') (fwd hp Φ) :=
  sliceHom_ext _ _ (fun _ => rfl) (fun _ => HEq.rfl)

theorem conduche_exp (hp : IsConduche p) : IsExponentiable p :=
  ⟨fun Y => RS Y hp, fun G' => RMapS hp G',
    fun _ => sliceHom_ext _ _ (fun _ => rfl) (fun _ => HEq.rfl),
    fun _ _ => sliceHom_ext _ _ (fun _ => rfl) (fun _ => HEq.rfl),
    fun _ _ => ⟨fwd hp, bwd hp, bwd_fwd hp, fwd_bwd hp⟩,
    fun {_ _} _ F Φ => nat1 hp F Φ, fun _ {_ _} G' Φ => nat2 hp G' Φ⟩

end Adj2

/-- the functor `cat3 → D` determined by two composable morphisms -/
def threeObj (D : SmallCat) (d0 d1 d2 : D.Obj) : Obj3 → D.Obj
  | .i0 => d0
  | .i1 => d1
  | .i2 => d2

def threeHom (D : SmallCat) {d0 d1 d2 : D.Obj} (a : D.Hom d0 d1) (c : D.Hom d1 d2) :
    (x y : Obj3) → obj3Rank x ≤ obj3Rank y → D.Hom (threeObj D d0 d1 d2 x) (threeObj D d0 d1 d2 y)
  | .i0, .i0, _ => D.id _
  | .i0, .i1, _ => a
  | .i0, .i2, _ => D.comp c a
  | .i1, .i1, _ => D.id _
  | .i1, .i2, _ => c
  | .i2, .i2, _ => D.id _
  | .i1, .i0, h => absurd h (by decide)
  | .i2, .i0, h => absurd h (by decide)
  | .i2, .i1, h => absurd h (by decide)

def threeFun (D : SmallCat) {d0 d1 d2 : D.Obj} (a : D.Hom d0 d1) (c : D.Hom d1 d2) :
    CatFunctor cat3 D where
  onObj := threeObj D d0 d1 d2
  onHom {x y} h := threeHom D a c x y h.down
  map_id x := by cases x <;> rfl
  map_comp {x y z} g f := by
    have hf := f.down
    have hg := g.down
    cases x <;> cases y <;> cases z <;>
      first
      | (simp only [threeHom, D.comp_id_left, D.comp_id_right]; done)
      | rfl
      | exact (D.comp_id_right _).symm
      | exact (D.comp_id_left _).symm
      | (exfalso; simp [obj3Rank] at hf hg)


def bsel {T : Type} (x y : T) : Bool → T
  | false => x
  | true => y

section Glue
variable {E B : SmallCat}

def twoFun (D : SmallCat) {d0 d1 : D.Obj} (a : D.Hom d0 d1) : CatFunctor cat2 D where
  onObj := bsel d0 d1
  onHom {i j} u := match i, j, u with
    | false, false, _ => D.id _
    | false, true, _ => a
    | true, true, _ => D.id _
    | true, false, u => absurd u.down (by decide)
  map_id i := by cases i <;> rfl
  map_comp {i j k} g f := by
    have hf := f.down
    have hg := g.down
    cases i <;> cases j <;> cases k <;>
      first
      | (simp only [D.comp_id_left, D.comp_id_right]; done)
      | rfl
      | exact (D.comp_id_right _).symm
      | exact (D.comp_id_left _).symm
      | (exfalso; simp at hf hg)

def cat1 : SmallCat where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  comp_id_left _ := rfl
  comp_id_right _ := rfl
  comp_assoc _ _ _ := rfl

def oneFun (D : SmallCat) (d : D.Obj) : CatFunctor cat1 D where
  onObj _ := d
  onHom _ := D.id d
  map_id _ := rfl
  map_comp _ _ := (D.comp_id_left _).symm

variable {d0 d1 d2 : B.Obj} (α : B.Hom d0 d1) (β : B.Hom d1 d2)

def SX3 : SliceObj B := ⟨cat3, threeFun B α β⟩
def SX2 {c0 c1 : B.Obj} (a : B.Hom c0 c1) : SliceObj B := ⟨cat2, twoFun B a⟩
def SX1 (d : B.Obj) : SliceObj B := ⟨cat1, oneFun B d⟩

def Fa : SliceHom (SX2 α) (SX3 α β) where
  func :=
    { onObj := bsel Obj3.i0 Obj3.i1
      onHom := fun {i j} u => ⟨by have hu := u.down; cases i <;> cases j <;> simp_all [bsel, obj3Rank]⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  comm_obj i := by cases i <;> rfl
  comm_hom {i j} u := by
    have hu := u.down
    cases i <;> cases j
    · rfl
    · rfl
    · exact absurd hu (by decide)
    · rfl

def Fb : SliceHom (SX2 β) (SX3 α β) where
  func :=
    { onObj := bsel Obj3.i1 Obj3.i2
      onHom := fun {i j} u => ⟨by have hu := u.down; cases i <;> cases j <;> simp_all [bsel, obj3Rank]⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  comm_obj i := by cases i <;> rfl
  comm_hom {i j} u := by
    have hu := u.down
    cases i <;> cases j
    · rfl
    · rfl
    · exact absurd hu (by decide)
    · rfl

end Glue

section Glue2
variable {E B : SmallCat} (p : CatFunctor E B)
variable {d0 d1 d2 : B.Obj} (α : B.Hom d0 d1) (β : B.Hom d1 d2)

def ιa : SliceHom (SX1 d1) (SX2 α) where
  func :=
    { onObj := fun _ => true
      onHom := fun _ => ⟨Or.inr rfl⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  comm_obj _ := rfl
  comm_hom _ := rfl

def ιb : SliceHom (SX1 d1) (SX2 β) where
  func :=
    { onObj := fun _ => false
      onHom := fun _ => ⟨Or.inl rfl⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  comm_obj _ := rfl
  comm_hom _ := rfl

theorem glue (R : SliceObj E → SliceObj B)
    (hE : ∀ (X : SliceObj B) (Y : SliceObj E), SliceHom (pullbackObj p X) Y ≃ SliceHom X (R Y))
    (n1 : ∀ {X₁ X₂ : SliceObj B} (Y : SliceObj E) (F : SliceHom X₁ X₂)
        (Φ : SliceHom (pullbackObj p X₂) Y),
      hE X₁ Y (sliceComp Φ (pullbackMap p F)) = sliceComp (hE X₂ Y Φ) F)
    (Y : SliceObj E) (Φa : SliceHom (pullbackObj p (SX2 α)) Y)
    (Φb : SliceHom (pullbackObj p (SX2 β)) Y)
    (hag : sliceComp Φa (pullbackMap p (ιa α)) = sliceComp Φb (pullbackMap p (ιb β))) :
    ∃ Φ : SliceHom (pullbackObj p (SX3 α β)) Y,
      sliceComp Φ (pullbackMap p (Fa α β)) = Φa ∧ sliceComp Φ (pullbackMap p (Fb α β)) = Φb := by
  have h1 : sliceComp (hE _ Y Φa) (ιa α) = sliceComp (hE _ Y Φb) (ιb β) := by
    rw [← n1, ← n1, hag]
  have hmid : (hE _ Y Φa).func.onObj true = (hE _ Y Φb).func.onObj false :=
    congrArg (fun F => F.func.onObj ()) h1
  let D := (R Y).cat
  let tf : cat2.Hom false true := ⟨Or.inl rfl⟩
  have ha : HEq ((R Y).proj.onHom ((hE _ Y Φa).func.onHom tf)) α :=
    (castHom_heq _ _ _ _).symm.trans (heq_of_eq ((hE _ Y Φa).comm_hom tf))
  have hb : HEq ((R Y).proj.onHom
      (castHom D hmid.symm rfl ((hE _ Y Φb).func.onHom tf))) β :=
    (onHom_heq (R Y).proj hmid rfl (castHom_heq _ _ _ _)).trans
      ((castHom_heq _ _ _ _).symm.trans (heq_of_eq ((hE _ Y Φb).comm_hom tf)))
  let G : SliceHom (SX3 α β) (R Y) :=
    { func := threeFun D ((hE _ Y Φa).func.onHom tf)
        (castHom D hmid.symm rfl ((hE _ Y Φb).func.onHom tf))
      comm_obj := fun i => by
        cases i
        · exact (hE _ Y Φa).comm_obj false
        · exact (hE _ Y Φa).comm_obj true
        · exact (hE _ Y Φb).comm_obj true
      comm_hom := fun {x y} u => by
        have hu := u.down
        apply eq_of_heq
        refine (castHom_heq _ _ _ _).trans ?_
        cases x <;> cases y
        · show HEq ((R Y).proj.onHom (D.id _)) (B.id _)
          refine (heq_of_eq ((R Y).proj.map_id _)).trans ?_; exact id_heq B ((hE _ Y Φa).comm_obj false)
        · exact ha
        · show HEq ((R Y).proj.onHom (D.comp _ _)) (B.comp β α)
          refine (heq_of_eq ((R Y).proj.map_comp _ _)).trans ?_
          exact comp_heq B ((hE _ Y Φa).comm_obj false) ((hE _ Y Φa).comm_obj true)
            ((hE _ Y Φb).comm_obj true) hb ha
        · exact absurd hu (by decide)
        · show HEq ((R Y).proj.onHom (D.id _)) (B.id _)
          refine (heq_of_eq ((R Y).proj.map_id _)).trans ?_; exact id_heq B ((hE _ Y Φa).comm_obj true)
        · exact hb
        · exact absurd hu (by decide)
        · exact absurd hu (by decide)
        · show HEq ((R Y).proj.onHom (D.id _)) (B.id _)
          refine (heq_of_eq ((R Y).proj.map_id _)).trans ?_; exact id_heq B ((hE _ Y Φb).comm_obj true) }
  have hGa : sliceComp G (Fa α β) = hE _ Y Φa := by
    refine sliceHom_ext _ _ (fun i => by cases i <;> rfl) ?_
    intro i j u
    have hu := u.down
    cases i <;> cases j
    · exact (heq_of_eq ((hE _ Y Φa).func.map_id false)).symm
    · rfl
    · exact absurd hu (by decide)
    · exact (heq_of_eq ((hE _ Y Φa).func.map_id true)).symm
  have hGb : sliceComp G (Fb α β) = hE _ Y Φb := by
    refine sliceHom_ext _ _ (fun i => by cases i; exact hmid; rfl) ?_
    intro i j u
    have hu := u.down
    cases i <;> cases j
    · exact (id_heq D hmid).trans (heq_of_eq ((hE _ Y Φb).func.map_id false)).symm
    · exact castHom_heq D hmid.symm rfl ((hE _ Y Φb).func.onHom tf)
    · exact absurd hu (by decide)
    · exact (heq_of_eq ((hE _ Y Φb).func.map_id true)).symm
  refine ⟨(hE _ Y).symm G, (hE _ Y).injective ?_, (hE _ Y).injective ?_⟩
  · rw [n1, Equiv.apply_symm_apply, hGa]
  · rw [n1, Equiv.apply_symm_apply, hGb]

end Glue2

section Quo
variable {E B : SmallCat} (p : CatFunctor E B) {d0 d1 d2 : B.Obj} (α : B.Hom d0 d1)
  (β : B.Hom d1 d2)

abbrev PO := PullbackObjCarrier p (SX3 α β)

variable {p α β}

def pc {a b c : PO p α β} (g : PullbackHom b c) (f : PullbackHom a b) : PullbackHom a c :=
  (pullbackCat p (SX3 α β)).comp g f

theorem pc_assoc {a b c d : PO p α β} (h : PullbackHom c d) (g : PullbackHom b c)
    (f : PullbackHom a b) : pc (pc h g) f = pc h (pc g f) :=
  (pullbackCat p (SX3 α β)).comp_assoc h g f

structure Pr (a c : PO p α β) where
  mid : PO p α β
  hm : mid.x = Obj3.i1
  g1 : PullbackHom a mid
  g2 : PullbackHom mid c

def rr {a c : PO p α β} (P Q : Pr a c) : Prop :=
  ∃ k : PullbackHom P.mid Q.mid, Q.g1 = pc k P.g1 ∧ P.g2 = pc Q.g2 k

def pre {a a' c : PO p α β} (f : PullbackHom a a') (P : Pr a' c) : Pr a c :=
  ⟨P.mid, P.hm, pc P.g1 f, P.g2⟩

def post {a c c' : PO p α β} (g : PullbackHom c c') (P : Pr a c) : Pr a c' :=
  ⟨P.mid, P.hm, P.g1, pc g P.g2⟩

theorem pre_resp {a a' c : PO p α β} (f : PullbackHom a a') (P Q : Pr a' c) (h : rr P Q) :
    rr (pre f P) (pre f Q) := by
  obtain ⟨k, h1, h2⟩ := h
  exact ⟨k, by show pc Q.g1 f = pc k (pc P.g1 f); rw [h1, pc_assoc], h2⟩

theorem post_resp {a c c' : PO p α β} (g : PullbackHom c c') (P Q : Pr a c) (h : rr P Q) :
    rr (post g P) (post g Q) := by
  obtain ⟨k, h1, h2⟩ := h
  exact ⟨k, h1, by show pc g P.g2 = pc (pc g Q.g2) k; rw [h2, pc_assoc]⟩

def HomT : Obj3 → Obj3 → Type → Type → Type
  | .i0, .i2, _, Q => Q
  | .i0, .i0, P, _ => P
  | .i0, .i1, P, _ => P
  | .i1, _, P, _ => P
  | .i2, _, P, _ => P

def YH (a c : PO p α β) : Type := HomT a.x c.x (PullbackHom a c) (Quot (rr (a := a) (c := c)))

def ycomp' : (a b c : PO p α β) → YH b c → YH a b → YH a c
  | ⟨.i0, _, _⟩, ⟨.i0, _, _⟩, ⟨.i0, _, _⟩, g, f => pc g f
  | ⟨.i0, _, _⟩, ⟨.i0, _, _⟩, ⟨.i1, _, _⟩, g, f => pc g f
  | ⟨.i0, _, _⟩, ⟨.i0, _, _⟩, ⟨.i2, _, _⟩, g, f => Quot.map (pre f) (pre_resp f) g
  | ⟨.i0, _, _⟩, ⟨.i1, _, _⟩, ⟨.i0, _, _⟩, g, _ => absurd g.u.down (by simp [obj3Rank])
  | ⟨.i0, _, _⟩, ⟨.i1, _, _⟩, ⟨.i1, _, _⟩, g, f => pc g f
  | ⟨.i0, _, _⟩, ⟨.i1, _, _⟩, ⟨.i2, _, _⟩, g, f => Quot.mk _ ⟨_, rfl, f, g⟩
  | ⟨.i0, _, _⟩, ⟨.i2, _, _⟩, ⟨.i0, _, _⟩, g, _ => absurd g.u.down (by simp [obj3Rank])
  | ⟨.i0, _, _⟩, ⟨.i2, _, _⟩, ⟨.i1, _, _⟩, g, _ => absurd g.u.down (by simp [obj3Rank])
  | ⟨.i0, _, _⟩, ⟨.i2, _, _⟩, ⟨.i2, _, _⟩, g, f => Quot.map (post g) (post_resp g) f
  | ⟨.i1, _, _⟩, ⟨.i0, _, _⟩, _, _, f => absurd f.u.down (by simp [obj3Rank])
  | ⟨.i1, _, _⟩, ⟨.i1, _, _⟩, ⟨.i0, _, _⟩, g, _ => absurd g.u.down (by simp [obj3Rank])
  | ⟨.i1, _, _⟩, ⟨.i1, _, _⟩, ⟨.i1, _, _⟩, g, f => pc g f
  | ⟨.i1, _, _⟩, ⟨.i1, _, _⟩, ⟨.i2, _, _⟩, g, f => pc g f
  | ⟨.i1, _, _⟩, ⟨.i2, _, _⟩, ⟨.i0, _, _⟩, g, _ => absurd g.u.down (by simp [obj3Rank])
  | ⟨.i1, _, _⟩, ⟨.i2, _, _⟩, ⟨.i1, _, _⟩, g, _ => absurd g.u.down (by simp [obj3Rank])
  | ⟨.i1, _, _⟩, ⟨.i2, _, _⟩, ⟨.i2, _, _⟩, g, f => pc g f
  | ⟨.i2, _, _⟩, ⟨.i0, _, _⟩, _, _, f => absurd f.u.down (by simp [obj3Rank])
  | ⟨.i2, _, _⟩, ⟨.i1, _, _⟩, _, _, f => absurd f.u.down (by simp [obj3Rank])
  | ⟨.i2, _, _⟩, ⟨.i2, _, _⟩, ⟨.i0, _, _⟩, g, _ => absurd g.u.down (by simp [obj3Rank])
  | ⟨.i2, _, _⟩, ⟨.i2, _, _⟩, ⟨.i1, _, _⟩, g, _ => absurd g.u.down (by simp [obj3Rank])
  | ⟨.i2, _, _⟩, ⟨.i2, _, _⟩, ⟨.i2, _, _⟩, g, f => pc g f

def yid' : (a : PO p α β) → YH a a
  | ⟨.i0, e, h⟩ => (pullbackCat p (SX3 α β)).id ⟨.i0, e, h⟩
  | ⟨.i1, e, h⟩ => (pullbackCat p (SX3 α β)).id ⟨.i1, e, h⟩
  | ⟨.i2, e, h⟩ => (pullbackCat p (SX3 α β)).id ⟨.i2, e, h⟩

end Quo

section Quo2
variable {E B : SmallCat} {p : CatFunctor E B} {d0 d1 d2 : B.Obj} {α : B.Hom d0 d1}
  {β : B.Hom d1 d2}

theorem ycomp_id_left (a c : PO p α β) (f : YH a c) : ycomp' a c c (yid' c) f = f := by
  rcases a with ⟨_ | _ | _, ea, ha⟩ <;> rcases c with ⟨_ | _ | _, ec, hc⟩
  all_goals first
    | exact (pullbackCat p (SX3 α β)).comp_id_left _
    | (have hu := f.u.down; simp [obj3Rank] at hu; done)
    | (induction f using Quot.ind with
        | mk P =>
          obtain ⟨m, hm, g1, g2⟩ := P
          exact congrArg (Quot.mk _) (congrArg (Pr.mk m hm g1)
            ((pullbackCat p (SX3 α β)).comp_id_left g2)))

theorem ycomp_id_right (a c : PO p α β) (f : YH a c) : ycomp' a a c f (yid' a) = f := by
  rcases a with ⟨_ | _ | _, ea, ha⟩ <;> rcases c with ⟨_ | _ | _, ec, hc⟩
  all_goals first
    | exact (pullbackCat p (SX3 α β)).comp_id_right _
    | (have hu := f.u.down; simp [obj3Rank] at hu; done)
    | (induction f using Quot.ind with
        | mk P =>
          obtain ⟨m, hm, g1, g2⟩ := P
          exact congrArg (Quot.mk _) (congrArg (fun t => Pr.mk m hm t g2)
            ((pullbackCat p (SX3 α β)).comp_id_right g1)))

theorem ycomp_assoc (a b c d : PO p α β) (h : YH c d) (g : YH b c) (f : YH a b) :
    ycomp' a b d (ycomp' b c d h g) f = ycomp' a c d h (ycomp' a b c g f) := by
  rcases a with ⟨_ | _ | _, ea, ha⟩ <;> rcases b with ⟨_ | _ | _, eb, hb⟩ <;>
    rcases c with ⟨_ | _ | _, ec, hc⟩ <;> rcases d with ⟨_ | _ | _, ed, hd⟩
  all_goals first
    | exact pc_assoc _ _ _
    | (have hu := f.u.down; simp [obj3Rank] at hu; done)
    | (have hu := g.u.down; simp [obj3Rank] at hu; done)
    | (have hu := h.u.down; simp [obj3Rank] at hu; done)
    | exact Quot.sound ⟨g, rfl, rfl⟩
    | (induction h using Quot.ind with
        | mk P => exact congrArg (Quot.mk _) (congrArg (fun t => Pr.mk P.mid P.hm t P.g2)
            (pc_assoc _ _ _)))
    | (induction g using Quot.ind with
        | mk P => rfl)
    | (induction f using Quot.ind with
        | mk P => exact congrArg (Quot.mk _) (congrArg (fun t => Pr.mk P.mid P.hm P.g1 t)
            (pc_assoc _ _ _)))
    | rfl

theorem rr_comp {a c : PO p α β} (P Q : Pr a c) (h : rr P Q) :
    E.comp P.g2.f P.g1.f = E.comp Q.g2.f Q.g1.f := by
  obtain ⟨k, h1, h2⟩ := h
  rw [h2, h1]
  exact E.comp_assoc _ _ _

def yproj' : (a c : PO p α β) → YH a c → E.Hom a.e c.e
  | ⟨.i0, _, _⟩, ⟨.i2, _, _⟩, f => Quot.lift (fun P => E.comp P.g2.f P.g1.f) rr_comp f
  | ⟨.i0, _, _⟩, ⟨.i0, _, _⟩, f => PullbackHom.f f
  | ⟨.i0, _, _⟩, ⟨.i1, _, _⟩, f => PullbackHom.f f
  | ⟨.i1, _, _⟩, ⟨_, _, _⟩, f => PullbackHom.f f
  | ⟨.i2, _, _⟩, ⟨_, _, _⟩, f => PullbackHom.f f

def Ycat (p : CatFunctor E B) (α : B.Hom d0 d1) (β : B.Hom d1 d2) : SmallCat where
  Obj := PO p α β
  Hom := YH
  id := yid'
  comp g f := ycomp' _ _ _ g f
  comp_id_left f := ycomp_id_left _ _ f
  comp_id_right f := ycomp_id_right _ _ f
  comp_assoc h g f := ycomp_assoc _ _ _ _ h g f

def Yslice (p : CatFunctor E B) (α : B.Hom d0 d1) (β : B.Hom d1 d2) : SliceObj E where
  cat := Ycat p α β
  proj :=
    { onObj := fun a => a.e
      onHom := fun {a c} f => yproj' a c f
      map_id := fun a => by rcases a with ⟨_ | _ | _, ea, ha⟩ <;> rfl
      map_comp := fun {a b c} g f => by
        rcases a with ⟨_ | _ | _, ea, ha⟩ <;> rcases b with ⟨_ | _ | _, eb, hb⟩ <;>
          rcases c with ⟨_ | _ | _, ec, hc⟩
        all_goals first
          | rfl
          | (have hu := f.u.down; simp [obj3Rank] at hu; done)
          | (have hu := g.u.down; simp [obj3Rank] at hu; done)
          | (induction g using Quot.ind with
              | mk P => exact (E.comp_assoc _ _ _).symm)
          | (induction f using Quot.ind with
              | mk P => exact E.comp_assoc _ _ _) }

end Quo2

section Phis
variable {E B : SmallCat} {p : CatFunctor E B} {d0 d1 d2 : B.Obj} {α : B.Hom d0 d1}
  {β : B.Hom d1 d2}

def Φa' : (a c : PullbackObjCarrier p (SX2 α)) → PullbackHom a c →
    YH (α := α) (β := β) ((pullbackMap p (Fa α β)).func.onObj a)
      ((pullbackMap p (Fa α β)).func.onObj c)
  | ⟨false, _, _⟩, ⟨false, _, _⟩, m => (pullbackMap p (Fa α β)).func.onHom m
  | ⟨false, _, _⟩, ⟨true, _, _⟩, m => (pullbackMap p (Fa α β)).func.onHom m
  | ⟨true, _, _⟩, ⟨false, _, _⟩, m => absurd m.u.down (by simp)
  | ⟨true, _, _⟩, ⟨true, _, _⟩, m => (pullbackMap p (Fa α β)).func.onHom m

def Φb' : (a c : PullbackObjCarrier p (SX2 β)) → PullbackHom a c →
    YH (α := α) (β := β) ((pullbackMap p (Fb α β)).func.onObj a)
      ((pullbackMap p (Fb α β)).func.onObj c)
  | ⟨false, _, _⟩, ⟨false, _, _⟩, m => (pullbackMap p (Fb α β)).func.onHom m
  | ⟨false, _, _⟩, ⟨true, _, _⟩, m => (pullbackMap p (Fb α β)).func.onHom m
  | ⟨true, _, _⟩, ⟨false, _, _⟩, m => absurd m.u.down (by simp)
  | ⟨true, _, _⟩, ⟨true, _, _⟩, m => (pullbackMap p (Fb α β)).func.onHom m

def Φa : SliceHom (pullbackObj p (SX2 α)) (Yslice p α β) where
  func :=
    { onObj := (pullbackMap p (Fa α β)).func.onObj
      onHom := fun {a c} m => Φa' a c m
      map_id := fun a => by rcases a with ⟨_ | _, e, h⟩ <;> rfl
      map_comp := fun {a b c} g f => by
        rcases a with ⟨_ | _, ea, ha⟩ <;> rcases b with ⟨_ | _, eb, hb⟩ <;>
          rcases c with ⟨_ | _, ec, hc⟩
        all_goals first
          | rfl
          | (have hu := f.u.down; simp at hu; done)
          | (have hu := g.u.down; simp at hu; done) }
  comm_obj _ := rfl
  comm_hom {a c} m := by
    rcases a with ⟨_ | _, ea, ha⟩ <;> rcases c with ⟨_ | _, ec, hc⟩
    all_goals first
      | rfl
      | (have hu := m.u.down; simp at hu; done)

def Φb : SliceHom (pullbackObj p (SX2 β)) (Yslice p α β) where
  func :=
    { onObj := (pullbackMap p (Fb α β)).func.onObj
      onHom := fun {a c} m => Φb' a c m
      map_id := fun a => by rcases a with ⟨_ | _, e, h⟩ <;> rfl
      map_comp := fun {a b c} g f => by
        rcases a with ⟨_ | _, ea, ha⟩ <;> rcases b with ⟨_ | _, eb, hb⟩ <;>
          rcases c with ⟨_ | _, ec, hc⟩
        all_goals first
          | rfl
          | (have hu := f.u.down; simp at hu; done)
          | (have hu := g.u.down; simp at hu; done) }
  comm_obj _ := rfl
  comm_hom {a c} m := by
    rcases a with ⟨_ | _, ea, ha⟩ <;> rcases c with ⟨_ | _, ec, hc⟩
    all_goals first
      | rfl
      | (have hu := m.u.down; simp at hu; done)

theorem hag : sliceComp (Φa (p := p) (α := α) (β := β)) (pullbackMap p (ιa α)) =
    sliceComp Φb (pullbackMap p (ιb β)) := by
  refine sliceHom_ext _ _ (fun _ => rfl) ?_
  intro a c m
  rcases a with ⟨⟨⟩, ea, ha⟩
  rcases c with ⟨⟨⟩, ec, hc⟩
  rfl

end Phis

section Fin
variable {E B : SmallCat} {p : CatFunctor E B}

theorem zz_trans {e₀ e₂ : E.Obj} {f : E.Hom e₀ e₂} {b : B.Obj}
    {α : B.Hom (p.onObj e₀) b} {β : B.Hom b (p.onObj e₂)} {L1 L2 L3 : FactLift p f α β}
    (h : FactZigzag L1 L2) : FactZigzag L2 L3 → FactZigzag L1 L3 := by
  induction h with
  | refl => exact id
  | fwd s _ ih => exact fun h' => .fwd s (ih h')
  | bwd s _ ih => exact fun h' => .bwd s (ih h')

theorem zz_symm {e₀ e₂ : E.Obj} {f : E.Hom e₀ e₂} {b : B.Obj}
    {α : B.Hom (p.onObj e₀) b} {β : B.Hom b (p.onObj e₂)} {L1 L2 : FactLift p f α β}
    (h : FactZigzag L1 L2) : FactZigzag L2 L1 := by
  induction h with
  | refl => exact .refl _
  | fwd s _ ih => exact zz_trans ih (.bwd s (.refl _))
  | bwd s _ ih => exact zz_trans ih (.fwd s (.refl _))

variable {d0 d1 d2 : B.Obj} (α : B.Hom d0 d1) (β : B.Hom d1 d2)

theorem three01 (x : Obj3) (hx : x = .i1) (u : cat3.Hom .i0 x) :
    HEq ((SX3 α β).proj.onHom u) α := by subst hx; rfl

theorem three12 (x : Obj3) (hx : x = .i1) (u : cat3.Hom x .i2) :
    HEq ((SX3 α β).proj.onHom u) β := by subst hx; rfl

theorem three11 (x y : Obj3) (hx : x = .i1) (hy : y = .i1) (u : cat3.Hom x y) :
    HEq ((SX3 α β).proj.onHom u) (B.id d1) := by subst hx hy; rfl

theorem eqhom_heq {X : SliceObj B} {a c : PullbackObjCarrier p X} (m : PullbackHom a c) :
    HEq (X.proj.onHom m.u) (p.onHom m.f) :=
  (castHom_heq _ _ _ _).symm.trans (heq_of_eq m.eq_hom)

theorem mid_eq_of {e0 e2 : E.Obj} {b : B.Obj} {α : B.Hom (p.onObj e0) b}
    {β : B.Hom b (p.onObj e2)} (m : PO p α β) (hm : m.x = .i1) : p.onObj m.e = b := by
  have h := m.eq_b; rw [hm] at h; exact h.symm

variable {α β}

def liftOf {e0 e2 : E.Obj} {b : B.Obj} {α : B.Hom (p.onObj e0) b} {β : B.Hom b (p.onObj e2)}
    {f : E.Hom e0 e2} (P : Pr (p := p) (α := α) (β := β) ⟨.i0, e0, rfl⟩ ⟨.i2, e2, rfl⟩)
    (hc : E.comp P.g2.f P.g1.f = f) : FactLift p f α β where
  mid := P.mid.e
  mid_eq := mid_eq_of P.mid P.hm
  f₁ := P.g1.f
  f₂ := P.g2.f
  pf₁ := eq_of_heq ((castHom_heq _ _ _ _).trans
    ((eqhom_heq P.g1).symm.trans (three01 α β _ P.hm _)))
  pf₂ := eq_of_heq ((castHom_heq _ _ _ _).trans
    ((eqhom_heq P.g2).symm.trans (three12 α β _ P.hm _)))
  comp_eq := hc

theorem eqv_comp {a c : PO p α β} {P Q : Pr a c} (h : Relation.EqvGen rr P Q) :
    E.comp P.g2.f P.g1.f = E.comp Q.g2.f Q.g1.f := by
  induction h with
  | rel _ _ hr => exact rr_comp _ _ hr
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem zig_of_eqv {e0 e2 : E.Obj} {b : B.Obj} {α : B.Hom (p.onObj e0) b}
    {β : B.Hom b (p.onObj e2)} {f : E.Hom e0 e2}
    {P Q : Pr (p := p) (α := α) (β := β) ⟨.i0, e0, rfl⟩ ⟨.i2, e2, rfl⟩}
    (h : Relation.EqvGen rr P Q) :
    ∀ (hP : E.comp P.g2.f P.g1.f = f) (hQ : E.comp Q.g2.f Q.g1.f = f),
      FactZigzag (liftOf P hP) (liftOf Q hQ) := by
  induction h with
  | rel P Q hr =>
    intro hP hQ
    obtain ⟨k, hk1, hk2⟩ := hr
    refine FactZigzag.fwd (L₂ := liftOf Q hQ) ?_ (.refl _)
    refine ⟨k.f, ?_, (congrArg PullbackHom.f hk1).symm, (congrArg PullbackHom.f hk2).symm⟩
    exact eq_of_heq ((castHom_heq _ _ _ _).trans
      ((eqhom_heq k).symm.trans (three11 α β _ _ P.hm Q.hm _)))
  | refl => intro hP hQ; exact .refl _
  | symm _ _ _ ih => intro hP hQ; exact zz_symm (ih hQ hP)
  | trans _ _ _ h1 _ ih1 ih2 =>
    intro hP hQ
    exact zz_trans (ih1 hP ((eqv_comp h1).symm.trans hP)) (ih2 _ hQ)

theorem slice_congr_heq {X Y : SliceObj B} {F G : SliceHom X Y} (h : F = G) {a c : X.cat.Obj}
    (m : X.cat.Hom a c) : HEq (F.func.onHom m) (G.func.onHom m) := by subst h; rfl

end Fin

theorem exp_conduche {E B : SmallCat} (p : CatFunctor E B) (hx : IsExponentiable p) :
    IsConduche p := by
  obtain ⟨R, R_map, _, _, hE, n1, _⟩ := hx
  intro e0 e2 f b α β hc
  obtain ⟨Φ, h1, h2⟩ := glue p α β R hE n1 (Yslice p α β) Φa Φb hag
  let a0 : PO p α β := ⟨Obj3.i0, e0, rfl⟩
  let a2 : PO p α β := ⟨Obj3.i2, e2, rfl⟩
  have hΦ0 : Φ.func.onObj a0 = a0 :=
    congrArg (fun F => F.func.onObj (⟨false, e0, rfl⟩ : PullbackObjCarrier p (SX2 α))) h1
  have hΦ2 : Φ.func.onObj a2 = a2 :=
    congrArg (fun F => F.func.onObj (⟨true, e2, rfl⟩ : PullbackObjCarrier p (SX2 β))) h2
  let mf : PullbackHom a0 a2 := ⟨⟨Nat.zero_le _⟩, f, hc⟩
  let Q : Quot (rr (a := a0) (c := a2)) := castHom (Ycat p α β) hΦ0 hΦ2 (Φ.func.onHom mf)
  have hQ : HEq Q (Φ.func.onHom mf) := castHom_heq _ _ _ _
  have key : ∀ L : FactLift p f α β, Q = Quot.mk _ (⟨⟨Obj3.i1, L.mid, L.mid_eq.symm⟩, rfl,
      ⟨⟨Nat.zero_le _⟩, L.f₁, eq_of_heq ((castHom_heq _ _ _ _).trans (lift_pf1 L).symm)⟩,
      ⟨⟨Nat.le_succ 1⟩, L.f₂, eq_of_heq ((castHom_heq _ _ _ _).trans (lift_pf2 L).symm)⟩⟩ :
        Pr a0 a2) := by
    intro L
    let aL : PO p α β := ⟨Obj3.i1, L.mid, L.mid_eq.symm⟩
    let m1 : PullbackHom a0 aL :=
      ⟨⟨Nat.zero_le _⟩, L.f₁, eq_of_heq ((castHom_heq _ _ _ _).trans (lift_pf1 L).symm)⟩
    let m2 : PullbackHom aL a2 :=
      ⟨⟨Nat.le_succ 1⟩, L.f₂, eq_of_heq ((castHom_heq _ _ _ _).trans (lift_pf2 L).symm)⟩
    have hmf : mf = pc m2 m1 := pbHom_ext rfl L.comp_eq.symm
    let m1' : PullbackHom (p := p) (X := SX2 α) ⟨false, e0, rfl⟩ ⟨true, L.mid, L.mid_eq.symm⟩ :=
      ⟨⟨Or.inl rfl⟩, L.f₁, eq_of_heq ((castHom_heq _ _ _ _).trans (lift_pf1 L).symm)⟩
    let m2' : PullbackHom (p := p) (X := SX2 β) ⟨false, L.mid, L.mid_eq.symm⟩ ⟨true, e2, rfl⟩ :=
      ⟨⟨Or.inl rfl⟩, L.f₂, eq_of_heq ((castHom_heq _ _ _ _).trans (lift_pf2 L).symm)⟩
    have hm1 : HEq (Φ.func.onHom m1) m1 := slice_congr_heq h1 m1'
    have hm2 : HEq (Φ.func.onHom m2) m2 := slice_congr_heq h2 m2'
    have hΦL : Φ.func.onObj aL = aL := congrArg (fun F => F.func.onObj
      (⟨true, L.mid, L.mid_eq.symm⟩ : PullbackObjCarrier p (SX2 α))) h1
    apply eq_of_heq
    refine hQ.trans ?_
    rw [hmf]
    refine (heq_of_eq (Φ.func.map_comp m2 m1)).trans ?_
    exact comp_heq (Ycat p α β) hΦ0 hΦL hΦ2 hm2 hm1
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP⟩ := Quot.exists_rep Q
    have hcP : E.comp P.g2.f P.g1.f = f := by
      have e1 : HEq ((Yslice p α β).proj.onHom (Φ.func.onHom mf)) f :=
        (castHom_heq _ _ _ _).symm.trans (heq_of_eq (Φ.comm_hom mf))
      have e2 : HEq ((Yslice p α β).proj.onHom (X := a0) (Y := a2) Q) ((Yslice p α β).proj.onHom (Φ.func.onHom mf)) :=
        onHom_heq (Yslice p α β).proj hΦ0.symm hΦ2.symm hQ
      have e3 := eq_of_heq (e2.trans e1)
      rw [← hP] at e3
      exact e3
    exact ⟨liftOf P hcP⟩
  · intro L1 L2
    have := Quot.eqvGen_exact ((key L1).symm.trans (key L2))
    exact zig_of_eqv this L1.comp_eq L2.comp_eq

theorem collapse_conduche : IsConduche collapse32 := by
  intro e0 e2 f b α β _
  have hsub3 : ∀ {a c : Obj3} (u v : cat3.Hom a c), u = v := fun u v => by
    cases u; cases v; rfl
  have hsub2 : ∀ {a c : Bool} (u v : cat2.Hom a c), u = v := fun u v => by
    cases u; cases v; rfl
  refine ⟨?_, ?_⟩
  · cases b with
    | false =>
      have hα := α.down
      refine ⟨⟨e0, ?_, cat3.id e0, f, hsub2 _ _, hsub2 _ _, hsub3 _ _⟩⟩
      cases e0 <;> first | rfl | (exfalso; rcases hα with h | h <;> exact Bool.noConfusion h)
    | true =>
      have hβ := β.down
      refine ⟨⟨e2, ?_, f, cat3.id e2, hsub2 _ _, hsub2 _ _, hsub3 _ _⟩⟩
      cases e2 <;> first | rfl | (exfalso; rcases hβ with h | h <;> exact Bool.noConfusion h)
  · intro L1 L2
    have step : ∀ (A B : FactLift collapse32 f α β), obj3Rank A.mid ≤ obj3Rank B.mid →
        FactStep A B := fun A B hle => ⟨⟨hle⟩, hsub2 _ _, hsub3 _ _, hsub3 _ _⟩
    by_cases hle : obj3Rank L1.mid ≤ obj3Rank L2.mid
    · exact FactZigzag.fwd (step L1 L2 hle) (FactZigzag.refl _)
    · exact FactZigzag.bwd (step L2 L1 (by omega)) (FactZigzag.refl _)

theorem hsub3 : ∀ {a c : Obj3} (u v : cat3.Hom a c), u = v := fun u v => by
  cases u; cases v; rfl
theorem hsub2 : ∀ {a c : Bool} (u v : cat2.Hom a c), u = v := fun u v => by
  cases u; cases v; rfl
theorem hsubD : ∀ {a c : ObjDiam} (u v : catDiam.Hom a c), u = v := fun u v => by
  cases u; cases v; rfl

theorem skip_not : ¬ IsConduche skip23 := by
  intro h
  obtain ⟨⟨L⟩, _⟩ := h (⟨Or.inr rfl⟩ : cat2.Hom false true) (b := Obj3.i1)
    (⟨by decide⟩ : cat3.Hom Obj3.i0 Obj3.i1) (⟨by decide⟩ : cat3.Hom Obj3.i1 Obj3.i2) (hsub3 _ _)
  have := L.mid_eq
  rcases L with ⟨m, hm, _, _, _, _, _⟩
  cases m <;> exact Obj3.noConfusion hm

def mkLiftD {e0 e2 : ObjDiam} {f : catDiam.Hom e0 e2} {b : Obj3}
    {α : cat3.Hom (diamTo3.onObj e0) b} {β : cat3.Hom b (diamTo3.onObj e2)}
    (mid : ObjDiam) (h : diamTo3.onObj mid = b) (h1 : diamLe e0 mid) (h2 : diamLe mid e2) :
    FactLift diamTo3 f α β :=
  ⟨mid, h, ⟨h1⟩, ⟨h2⟩, hsub3 _ _, hsub3 _ _, hsubD _ _⟩

theorem diam_exists : ∀ {e₀ e₂ : catDiam.Obj} (f : catDiam.Hom e₀ e₂) {b : cat3.Obj}
        (α : cat3.Hom (diamTo3.onObj e₀) b) (β : cat3.Hom b (diamTo3.onObj e₂)),
        cat3.comp β α = diamTo3.onHom f → Nonempty (FactLift diamTo3 f α β) := by
  intro e0 e2 f b α β _
  have hf := f.down
  have ha := α.down
  have hb := β.down
  cases e0 <;> cases e2 <;> cases b <;>
    first
    | exact ⟨mkLiftD .d0 rfl trivial trivial⟩
    | exact ⟨mkLiftD .d1a rfl trivial trivial⟩
    | exact ⟨mkLiftD .d1b rfl trivial trivial⟩
    | exact ⟨mkLiftD .d2 rfl trivial trivial⟩
    | (exfalso; simp [diamLe, obj3Rank, diamTo3] at hf ha hb)

theorem diam_not : ¬ IsConduche diamTo3 := by
  intro h
  let f : catDiam.Hom ObjDiam.d0 ObjDiam.d2 := ⟨trivial⟩
  let α : cat3.Hom (diamTo3.onObj ObjDiam.d0) Obj3.i1 := ⟨by decide⟩
  let β : cat3.Hom Obj3.i1 (diamTo3.onObj ObjDiam.d2) := ⟨by decide⟩
  have h2 := (h f α β (hsub3 _ _)).2
  let L1 : FactLift diamTo3 f α β := mkLiftD .d1a rfl trivial trivial
  let L2 : FactLift diamTo3 f α β := mkLiftD .d1b rfl trivial trivial
  have stepInv : ∀ A B : FactLift diamTo3 f α β, FactStep A B → (A.mid = .d1a ↔ B.mid = .d1a) := by
    intro A B hs
    obtain ⟨v, _, _, _⟩ := hs
    have hv := v.down
    have hA := A.mid_eq
    have hB := B.mid_eq
    revert hv hA hB
    generalize A.mid = a
    generalize B.mid = c
    intro hv hA hB
    cases a <;> cases c <;> simp_all [diamLe, diamTo3]
  have inv : ∀ A B : FactLift diamTo3 f α β, FactZigzag A B → (A.mid = .d1a ↔ B.mid = .d1a) := by
    intro A B hz
    induction hz with
    | refl => exact Iff.rfl
    | fwd hs _ ih => exact (stepInv _ _ hs).trans ih
    | bwd hs _ ih => exact (stepInv _ _ hs).symm.trans ih
  have := (inv L1 L2 (h2 L1 L2)).1 rfl
  exact ObjDiam.noConfusion this

theorem collapse_witness : ∃ (L₁ L₂ : FactLift collapse32 (⟨Nat.zero_le 2⟩ : cat3.Hom .i0 .i2)
          (cat2.id false) (⟨Or.inl rfl⟩ : cat2.Hom false true)),
        L₁.mid ≠ L₂.mid ∧ FactStep L₁ L₂ :=
  ⟨⟨.i0, rfl, ⟨by decide⟩, ⟨by decide⟩, hsub2 _ _, hsub2 _ _, hsub3 _ _⟩,
   ⟨.i1, rfl, ⟨by decide⟩, ⟨by decide⟩, hsub2 _ _, hsub2 _ _, hsub3 _ _⟩,
   fun h => Obj3.noConfusion h, ⟨⟨by decide⟩, hsub2 _ _, hsub3 _ _, hsub3 _ _⟩⟩


theorem giraud {E B : SmallCat} (p : CatFunctor E B) : IsExponentiable p ↔ IsConduche p :=
  ⟨exp_conduche p, conduche_exp⟩

end OMA.X114w5c

open OMA.X114w5c OMA.S_mo_476600 in
theorem OMA.solution : type_of% @OMA.S_mo_476600.main :=
  ⟨fun p => giraud p,
    ⟨collapse_conduche, conduche_exp collapse_conduche, collapse_witness⟩,
    ⟨skip_not, fun h => skip_not (exp_conduche _ h)⟩,
    ⟨diam_exists, diam_not, fun h => diam_not (exp_conduche _ h)⟩⟩
