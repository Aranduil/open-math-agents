import OMAStatements.S_mo_315180
import Mathlib

-- Credit: @pankajarm

namespace OMA.X315180
open OMA.S_mo_315180

theorem nt_ext {C D : SmallCat} {F G : CatFunctor C D} (α β : NatTrans F G)
    (h : ∀ a, α.app a = β.app a) : α = β := by
  cases α with | mk a1 n1 => cases β with | mk a2 n2 =>
  have : a1 = a2 := funext h
  subst this; rfl

theorem functor_ext {C D : SmallCat} (F G : CatFunctor C D) (hobj : ∀ a, F.obj a = G.obj a)
    (hmap : ∀ a b (f : C.Hom a b), HEq (F.map f) (G.map f)) : F = G := by
  cases F with | mk o1 m1 i1 c1 => cases G with | mk o2 m2 i2 c2 =>
  have : o1 = o2 := funext hobj
  subst this
  have : @m1 = @m2 := by
    funext a b f; exact eq_of_heq (hmap a b f)
  subst this; rfl

theorem alghom_ext {B : SmallCat} {M : SmallMonad B} {X Y : EMAlgebra M} (f g : EMAlgHom X Y)
    (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

theorem alghom_heq {B : SmallCat} {M : SmallMonad B} {X X' Y Y' : EMAlgebra M} (hX : X = X')
    (hY : Y = Y') (f : EMAlgHom X Y) (g : EMAlgHom X' Y') (h : HEq f.hom g.hom) : HEq f g := by
  subst hX; subst hY; exact heq_of_eq (alghom_ext f g (eq_of_heq h))

theorem alghom_heq_sub {B : SmallCat} {M : SmallMonad B} {X X' Y Y' : EMAlgebra M} (hX : X = X')
    (hY : Y = Y') (f : EMAlgHom X Y) (g : EMAlgHom X' Y')
    (h : ∀ u v : B.Hom X'.carrier Y'.carrier, u = v) : HEq f g := by
  subst hX; subst hY; exact heq_of_eq (alghom_ext f g (h _ _))

theorem alg_eq {B : SmallCat} {M : SmallMonad B} (X : EMAlgebra M) (act : B.Hom (M.T.obj X.carrier) X.carrier)
    (u : B.comp act (M.eta.app X.carrier) = B.id X.carrier)
    (as : B.comp act (M.mu.app X.carrier) = B.comp act (M.T.map act))
    (ha : act = X.act) :
    ({ carrier := X.carrier, act := act, unit := u, assoc := as } : EMAlgebra M) = X := by
  subst ha; rfl

/-! identity monad and the density rule -/

def idMonad (B : SmallCat) : SmallMonad B where
  T := CatFunctor.id B
  eta := NatTrans.id (CatFunctor.id B)
  mu := { app := fun b => B.id b, naturality := fun f => by
            show B.comp f (B.id _) = B.comp (B.id _) f
            rw [B.comp_id, B.id_comp] }
  left_unit b := B.id_comp _
  right_unit b := B.id_comp _
  assoc b := rfl

def freeId (B : SmallCat) : CatFunctor B (emAlgCat (idMonad B)) where
  obj b := { carrier := b, act := B.id b, unit := B.id_comp _, assoc := rfl }
  map f := { hom := f, comm := by
              show B.comp f (B.id _) = B.comp (B.id _) f
              rw [B.comp_id, B.id_comp] }
  map_id _ := alghom_ext _ _ rfl
  map_comp _ _ := alghom_ext _ _ rfl

def idIso (B : SmallCat) : CatIso (emAlgCat (idMonad B)) B where
  toFun := emForget _
  invFun := freeId B
  left_inv := by
    have hobj : ∀ X : EMAlgebra (idMonad B),
        (CatFunctor.comp (freeId B) (emForget (idMonad B))).obj X = X := fun X =>
      alg_eq X _ _ _ ((B.comp_id X.act).symm.trans X.unit).symm
    exact functor_ext _ _ hobj (fun a b f => alghom_heq (hobj a) (hobj b) _ _ HEq.rfl)
  right_inv := rfl

def denseKan {A B : SmallCat} {j : CatFunctor A B} (hd : IsDense j) : CodensityKan j where
  T := CatFunctor.id B
  counit := NatTrans.id j
  univ := hd

theorem part3 : ∀ {A B : SmallCat} {j : CatFunctor A B},
      IsDense j →
      ∃ (R : CodensityKan j) (M : SmallMonad B),
        R.T = CatFunctor.id B ∧ M.T = CatFunctor.id B ∧
        Nonempty (CatIso (emAlgCat M) B) :=
  fun {_ B _} hd => ⟨denseKan hd, idMonad B, rfl, rfl, ⟨idIso B⟩⟩

/-! continuation -/

def contEquiv (F : TypeFunctor) : TypeNat F (contFunctor Bool) ≃ (F.obj Bool → Bool) where
  toFun α := fun y => α.app Bool y id
  invFun g := { app := fun X x k => g (F.map k x), naturality := fun f x => by
                  funext k
                  show g (F.map (k ∘ f) x) = g (F.map k (F.map f x))
                  rw [F.map_comp] }
  left_inv α := by
    cases α with | mk app nat =>
    have : (fun X x k => app Bool (F.map k x) id) = app := by
      funext X x k
      have := congrFun (nat k x) id
      exact this.symm
    simp only [this]
  right_inv g := by
    funext y
    show g (F.map id y) = g y
    rw [F.map_id]

theorem part4 : (∀ (F : TypeFunctor),
        Nonempty (TypeNat F (contFunctor Bool) ≃ (F.obj Bool → Bool))) ∧
      (∃ Φ : (contFunctor Bool).obj Bool, ∀ b : Bool, (fun k => k b) ≠ Φ) := by
  refine ⟨fun F => ⟨contEquiv F⟩, ⟨fun _ => true, fun b h => ?_⟩⟩
  have := congrFun h (fun _ => false)
  exact Bool.noConfusion this

/-! true inclusion -/

theorem arr_sub {a b : Bool} (u v : arrowCat.Hom a b) : u = v := by
  rcases u with ⟨u⟩; rcases v with ⟨v⟩; rfl

def constT : CatFunctor arrowCat arrowCat where
  obj _ := true
  map _ := ⟨Or.inr rfl⟩
  map_id _ := arr_sub _ _
  map_comp _ _ := arr_sub _ _

def inclKan : CodensityKan trueInclFunctor where
  T := constT
  counit := { app := fun _ => ⟨Or.inr rfl⟩, naturality := fun _ => arr_sub _ _ }
  univ _ _ := ⟨{ app := fun _ => ⟨Or.inr rfl⟩, naturality := fun _ => arr_sub _ _ },
    nt_ext _ _ (fun _ => arr_sub _ _), fun _ _ => nt_ext _ _ (fun _ => arr_sub _ _)⟩

def constMonad : SmallMonad arrowCat where
  T := constT
  eta := { app := fun _ => ⟨Or.inr rfl⟩, naturality := fun _ => arr_sub _ _ }
  mu := { app := fun _ => ⟨Or.inr rfl⟩, naturality := fun _ => arr_sub _ _ }
  left_unit _ := arr_sub _ _
  right_unit _ := arr_sub _ _
  assoc _ := arr_sub _ _

def trueAlg : EMAlgebra constMonad where
  carrier := true
  act := ⟨Or.inr rfl⟩
  unit := arr_sub _ _
  assoc := arr_sub _ _

theorem trueAlg_eq (X : EMAlgebra constMonad) : trueAlg = X := by
  obtain ⟨c, act, u, as⟩ := X
  have hc : c = true := by
    rcases act with ⟨h⟩
    rcases h with h | h
    · exact Bool.noConfusion h
    · exact h
  subst hc
  have : act = ⟨Or.inr rfl⟩ := arr_sub _ _
  subst this
  rfl

def constIso : CatIso (emAlgCat constMonad) unitCat where
  toFun := { obj := fun _ => (), map := fun _ => (), map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  invFun := { obj := fun _ => trueAlg, map := fun _ => ⟨⟨Or.inr rfl⟩, arr_sub _ _⟩,
              map_id := fun _ => alghom_ext _ _ (arr_sub _ _),
              map_comp := fun _ _ => alghom_ext _ _ (arr_sub _ _) }
  left_inv := by
    have hobj : ∀ X : EMAlgebra constMonad, trueAlg = X := trueAlg_eq
    exact functor_ext _ _ hobj (fun a b f => alghom_heq_sub (hobj a) (hobj b) _ _ arr_sub)
  right_inv := rfl

theorem part5 : ∃ (R : CodensityKan trueInclFunctor) (M : SmallMonad arrowCat),
      M.T = R.T ∧ M.T ≠ CatFunctor.id arrowCat ∧
      Nonempty (CatIso (emAlgCat M) unitCat) := by
  refine ⟨inclKan, constMonad, rfl, fun h => ?_, ⟨constIso⟩⟩
  have := congrArg (fun G : CatFunctor arrowCat arrowCat => G.obj false) h
  exact Bool.noConfusion this

/-! collapse -/

theorem unitAlg_sub (X Y : EMAlgebra (idMonad unitCat)) : X = Y := by
  cases X; cases Y; rfl

theorem part6 : IsDense collapseFunctor ∧
      ∃ (M : SmallMonad unitCat),
        M.T = CatFunctor.id unitCat ∧
        Nonempty (CatIso (emAlgCat M) unitCat) ∧
        IsEmpty (CatIso (emAlgCat M) arrowCat) := by
  refine ⟨fun G β => ⟨{ app := fun _ => (), naturality := fun _ => rfl },
    nt_ext _ _ (fun _ => rfl), fun _ _ => nt_ext _ _ (fun _ => rfl)⟩,
    idMonad unitCat, rfl, ⟨idIso unitCat⟩, ⟨fun I => ?_⟩⟩
  have h1 := congrArg (fun G : CatFunctor arrowCat arrowCat => G.obj true) I.right_inv
  have h2 := congrArg (fun G : CatFunctor arrowCat arrowCat => G.obj false) I.right_inv
  have h3 : I.invFun.obj true = I.invFun.obj false := unitAlg_sub _ _
  simp only [CatFunctor.comp, CatFunctor.id] at h1 h2
  rw [h3, h2] at h1
  exact Bool.noConfusion h1


/-! Kan extension helpers -/

theorem kan_unique {A B : SmallCat} {j : CatFunctor A B} (R : CodensityKan j)
    (F : CatFunctor B B) (α1 α2 : NatTrans F R.T)
    (h : ∀ a, B.comp (R.counit.app a) (α1.app (j.obj a)) =
      B.comp (R.counit.app a) (α2.app (j.obj a))) : α1 = α2 := by
  obtain ⟨α, _, hu⟩ := R.univ F (NatTrans.vcomp R.counit (NatTrans.whiskerRight α1 j))
  have e1 := hu α1 rfl
  have e2 := hu α2 (nt_ext _ _ (fun a => (h a).symm))
  rw [e1, e2]

theorem kan_exists {A B : SmallCat} {j : CatFunctor A B} (R : CodensityKan j)
    (F : CatFunctor B B) (β : NatTrans (CatFunctor.comp F j) j) :
    ∃ α : NatTrans F R.T, ∀ a, B.comp (R.counit.app a) (α.app (j.obj a)) = β.app a := by
  obtain ⟨α, h, _⟩ := R.univ F β
  exact ⟨α, fun a => congrArg (fun γ : NatTrans (CatFunctor.comp F j) j => γ.app a) h⟩

/-! adjunction -/

def adjAlpha {A B : SmallCat} {F : CatFunctor B A} {j : CatFunctor A B}
    (adj : SmallAdjunction F j) (G : CatFunctor B B) (β : NatTrans (CatFunctor.comp G j) j) :
    NatTrans G (CatFunctor.comp j F) where
  app b := B.comp (β.app (F.obj b)) (G.map (adj.unit.app b))
  naturality {b b'} f := by
    have hβ : B.comp (j.map (F.map f)) (β.app (F.obj b)) =
        B.comp (β.app (F.obj b')) (G.map (j.map (F.map f))) := β.naturality (F.map f)
    have hη : B.comp (j.map (F.map f)) (adj.unit.app b) = B.comp (adj.unit.app b') f :=
      adj.unit.naturality f
    dsimp only [CatFunctor.comp, CatFunctor.id] at hβ hη ⊢
    rw [← B.comp_assoc, hβ, B.comp_assoc, ← G.map_comp, hη, G.map_comp, B.comp_assoc]

def adjKan {A B : SmallCat} {F : CatFunctor B A} {j : CatFunctor A B}
    (adj : SmallAdjunction F j) : CodensityKan j where
  T := CatFunctor.comp j F
  counit := NatTrans.whiskerLeft j adj.counit
  univ G β := by
    refine ⟨adjAlpha adj G β, nt_ext _ _ (fun a => ?_), fun α' h => nt_ext _ _ (fun b => ?_)⟩
    · have hβ : B.comp (j.map (adj.counit.app a)) (β.app (F.obj (j.obj a))) =
          B.comp (β.app a) (G.map (j.map (adj.counit.app a))) := β.naturality (adj.counit.app a)
      have htr := adj.triangle_right a
      dsimp only [CatFunctor.comp, CatFunctor.id, NatTrans.vcomp, NatTrans.whiskerRight,
        NatTrans.whiskerLeft, adjAlpha] at hβ htr ⊢
      rw [← B.comp_assoc, hβ, B.comp_assoc, ← G.map_comp, htr, G.map_id, B.comp_id]
    · have ha : ∀ a, B.comp (j.map (adj.counit.app a)) (α'.app (j.obj a)) = β.app a :=
        fun a => congrArg (fun γ : NatTrans (CatFunctor.comp G j) j => γ.app a) h
      have hn : B.comp (j.map (F.map (adj.unit.app b))) (α'.app b) =
          B.comp (α'.app (j.obj (F.obj b))) (G.map (adj.unit.app b)) :=
        α'.naturality (adj.unit.app b)
      have htl := adj.triangle_left b
      dsimp only [CatFunctor.comp, CatFunctor.id, NatTrans.vcomp, NatTrans.whiskerRight,
        NatTrans.whiskerLeft, adjAlpha] at ha hn htl ⊢
      rw [← ha (F.obj b), B.comp_assoc, ← hn, ← B.comp_assoc, ← j.map_comp, htl, j.map_id,
        B.id_comp]

theorem part2 : ∀ {A B : SmallCat} {F : CatFunctor B A} {j : CatFunctor A B}
       (adj : SmallAdjunction F j),
      ∃ (R : CodensityKan j) (hT : R.T = CatFunctor.comp j F),
        (∀ a, castHom (congrArg (fun G => G.obj (j.obj a)) hT) rfl (R.counit.app a) =
          j.map (adj.counit.app a)) ∧
        (∀ (M : SmallMonad B) (hMT : M.T = CatFunctor.comp j F),
          (∀ a, B.comp (j.map (adj.counit.app a))
            (castHom rfl (congrArg (fun G => G.obj (j.obj a)) hMT) (M.eta.app (j.obj a))) =
            B.id (j.obj a)) →
          (∀ a, B.comp (j.map (adj.counit.app a))
            (castHom (congrArg (fun G => G.obj (G.obj (j.obj a))) hMT)
              (congrArg (fun G => G.obj (j.obj a)) hMT) (M.mu.app (j.obj a))) =
            B.comp (j.map (adj.counit.app a)) (j.map (F.map (j.map (adj.counit.app a))))) →
          M = adjMonad adj) := by
  intro A B F j adj
  refine ⟨adjKan adj, rfl, fun a => rfl, ?_⟩
  intro M
  cases M with | mk T eta mu lu ru as => ?_
  show ∀ (hMT : T = CatFunctor.comp j F), _
  intro hMT h1 h2
  subst hMT
  have he : eta = adj.unit := kan_unique (adjKan adj) (CatFunctor.id B) eta adj.unit
    (fun a => (h1 a).trans (adj.triangle_right a).symm)
  have hm : mu = (adjMonad adj).mu := kan_unique (adjKan adj) _ mu (adjMonad adj).mu
    (fun a => by
      refine (h2 a).trans ?_
      have hn := adj.counit.naturality (adj.counit.app a)
      dsimp only [CatFunctor.comp, CatFunctor.id, adjMonad, adjKan, NatTrans.whiskerLeft] at hn ⊢
      rw [← j.map_comp, ← j.map_comp, hn])
  subst he; subst hm; rfl


/-! general codensity monad -/

section codensity
variable {A B : SmallCat} {j : CatFunctor A B}

theorem eps_nat (R : CodensityKan j) {a a' : A.Obj} (f : A.Hom a a') :
    B.comp (j.map f) (R.counit.app a) = B.comp (R.counit.app a') (R.T.map (j.map f)) :=
  R.counit.naturality f

def betaEta (j : CatFunctor A B) : NatTrans (CatFunctor.comp (CatFunctor.id B) j) j where
  app a := B.id (j.obj a)
  naturality f := by
    dsimp only [CatFunctor.comp, CatFunctor.id]
    rw [B.comp_id, B.id_comp]

def betaMu (R : CodensityKan j) : NatTrans (CatFunctor.comp (CatFunctor.comp R.T R.T) j) j where
  app a := B.comp (R.counit.app a) (R.T.map (R.counit.app a))
  naturality {a a'} f := by
    have h := eps_nat R f
    dsimp only [CatFunctor.comp, CatFunctor.id] at h ⊢
    rw [← B.comp_assoc, h, B.comp_assoc, ← R.T.map_comp, h, R.T.map_comp, B.comp_assoc]

noncomputable def etaK (R : CodensityKan j) : NatTrans (CatFunctor.id B) R.T :=
  Classical.choose (kan_exists R _ (betaEta j))

theorem etaK_spec (R : CodensityKan j) (a : A.Obj) :
    B.comp (R.counit.app a) ((etaK R).app (j.obj a)) = B.id (j.obj a) :=
  Classical.choose_spec (kan_exists R _ (betaEta j)) a

noncomputable def muK (R : CodensityKan j) : NatTrans (CatFunctor.comp R.T R.T) R.T :=
  Classical.choose (kan_exists R _ (betaMu R))

theorem muK_spec (R : CodensityKan j) (a : A.Obj) :
    B.comp (R.counit.app a) ((muK R).app (j.obj a)) =
      B.comp (R.counit.app a) (R.T.map (R.counit.app a)) :=
  Classical.choose_spec (kan_exists R _ (betaMu R)) a

theorem lu_K (R : CodensityKan j) (b : B.Obj) :
    B.comp ((muK R).app b) ((etaK R).app (R.T.obj b)) = B.id (R.T.obj b) := by
  let α1 : NatTrans R.T R.T :=
    { app := fun b => B.comp ((muK R).app b) ((etaK R).app (R.T.obj b)),
      naturality := fun f => (NatTrans.vcomp (muK R) (NatTrans.whiskerRight (etaK R) R.T)).naturality f }
  have := kan_unique R R.T α1 (NatTrans.id R.T) (fun a => by
    have h1 := muK_spec R a
    have h2 := etaK_spec R a
    have h3 := (etaK R).naturality (R.counit.app a)
    dsimp only [α1, NatTrans.id, CatFunctor.comp, CatFunctor.id] at h1 h2 h3 ⊢
    rw [← B.comp_assoc, h1, B.comp_assoc, h3, ← B.comp_assoc, h2, B.id_comp, B.comp_id])
  exact congrArg (fun γ : NatTrans R.T R.T => γ.app b) this

theorem ru_K (R : CodensityKan j) (b : B.Obj) :
    B.comp ((muK R).app b) (R.T.map ((etaK R).app b)) = B.id (R.T.obj b) := by
  let α1 : NatTrans R.T R.T :=
    { app := fun b => B.comp ((muK R).app b) (R.T.map ((etaK R).app b)),
      naturality := fun f => (NatTrans.vcomp (muK R) (NatTrans.whiskerLeft R.T (etaK R))).naturality f }
  have := kan_unique R R.T α1 (NatTrans.id R.T) (fun a => by
    have h1 := muK_spec R a
    have h2 := etaK_spec R a
    dsimp only [α1, NatTrans.id, CatFunctor.comp, CatFunctor.id] at h1 h2 ⊢
    rw [← B.comp_assoc, h1, B.comp_assoc, ← R.T.map_comp, h2, R.T.map_id])
  exact congrArg (fun γ : NatTrans R.T R.T => γ.app b) this

theorem as_K (R : CodensityKan j) (b : B.Obj) :
    B.comp ((muK R).app b) ((muK R).app (R.T.obj b)) =
      B.comp ((muK R).app b) (R.T.map ((muK R).app b)) := by
  let T3 := CatFunctor.comp (CatFunctor.comp R.T R.T) R.T
  let α1 : NatTrans T3 R.T :=
    { app := fun b => B.comp ((muK R).app b) ((muK R).app (R.T.obj b)),
      naturality := fun f => (NatTrans.vcomp (muK R) (NatTrans.whiskerRight (muK R) R.T)).naturality f }
  let α2 : NatTrans T3 R.T :=
    { app := fun b => B.comp ((muK R).app b) (R.T.map ((muK R).app b)),
      naturality := fun f => (NatTrans.vcomp (muK R) (NatTrans.whiskerLeft R.T (muK R))).naturality f }
  have := kan_unique R T3 α1 α2 (fun a => by
    have h1 := muK_spec R a
    have h3 := (muK R).naturality (R.counit.app a)
    dsimp only [α1, α2, T3, CatFunctor.comp, CatFunctor.id] at h1 h3 ⊢
    rw [← B.comp_assoc, h1, B.comp_assoc, h3, ← B.comp_assoc, h1, ← B.comp_assoc, h1,
      B.comp_assoc, B.comp_assoc, ← R.T.map_comp, ← R.T.map_comp, h1, R.T.map_comp])
  exact congrArg (fun γ : NatTrans T3 R.T => γ.app b) this

noncomputable def monK (R : CodensityKan j) : SmallMonad B where
  T := R.T
  eta := etaK R
  mu := muK R
  left_unit := lu_K R
  right_unit := ru_K R
  assoc := as_K R

noncomputable def liftK (R : CodensityKan j) : MonadLift j (monK R) where
  lift :=
    { obj := fun a => { carrier := j.obj a, act := R.counit.app a, unit := etaK_spec R a,
                        assoc := muK_spec R a }
      map := fun f => { hom := j.map f, comm := eps_nat R f }
      map_id := fun a => alghom_ext _ _ (j.map_id a)
      map_comp := fun g f => alghom_ext _ _ (j.map_comp g f) }
  fac := rfl

end codensity


section terminal
variable {A B : SmallCat}

theorem mm_ext {S M : SmallMonad B} (ψ φ : MonadMorphism S M) (h : ψ.toNat = φ.toNat) : ψ = φ := by
  cases ψ; cases φ; subst h; rfl

theorem act_heq {M : SmallMonad B} {X Y : EMAlgebra M} (h : X = Y) : HEq X.act Y.act := by
  subst h; rfl

def sNat (S : SmallMonad B) (L : CatFunctor A (emAlgCat S)) :
    NatTrans (CatFunctor.comp S.T (CatFunctor.comp (emForget S) L)) (CatFunctor.comp (emForget S) L) where
  app a := (L.obj a).act
  naturality f := (L.map f).comm

theorem terminal_aux (S : SmallMonad B) (L : CatFunctor A (emAlgCat S))
    (R : CodensityKan (CatFunctor.comp (emForget S) L)) :
    ∃! (φ : MonadMorphism S (monK R)),
      CatFunctor.comp (restrictAlg φ) (liftK R).lift = L := by
  obtain ⟨φ0, hφ0⟩ := kan_exists R S.T (sNat S L)
  have heta : ∀ b, B.comp (φ0.app b) (S.eta.app b) = (etaK R).app b := by
    intro b
    let α1 : NatTrans (CatFunctor.id B) R.T :=
      { app := fun b => B.comp (φ0.app b) (S.eta.app b),
        naturality := fun f => (NatTrans.vcomp φ0 S.eta).naturality f }
    have := kan_unique R (CatFunctor.id B) α1 (etaK R) (fun a => by
      have h1 := hφ0 a
      have h2 := etaK_spec R a
      have h3 := (L.obj a).unit
      dsimp only [α1, sNat, CatFunctor.comp, CatFunctor.id, emForget] at h1 h2 h3 ⊢
      rw [h2, ← B.comp_assoc, h1, h3])
    exact congrArg (fun γ : NatTrans (CatFunctor.id B) R.T => γ.app b) this
  have mmu : ∀ b, B.comp (φ0.app b) (S.mu.app b) =
      B.comp ((muK R).app b) (B.comp (R.T.map (φ0.app b)) (φ0.app (S.T.obj b))) := by
    intro b
    let SS := CatFunctor.comp S.T S.T
    let α1 : NatTrans SS R.T :=
      { app := fun b => B.comp (φ0.app b) (S.mu.app b),
        naturality := fun f => (NatTrans.vcomp φ0 S.mu).naturality f }
    let α2 : NatTrans SS R.T :=
      { app := fun b => B.comp ((muK R).app b) (B.comp (R.T.map (φ0.app b)) (φ0.app (S.T.obj b))),
        naturality := fun f => (NatTrans.vcomp (muK R) (NatTrans.vcomp
          (NatTrans.whiskerLeft R.T φ0) (NatTrans.whiskerRight φ0 S.T))).naturality f }
    have := kan_unique R SS α1 α2 (fun a => by
      have h1 := hφ0 a
      have h2 := muK_spec R a
      have h3 := (L.obj a).assoc
      have h4 := φ0.naturality (L.obj a).act
      dsimp only [α1, α2, SS, sNat, CatFunctor.comp, CatFunctor.id, emForget] at h1 h2 h3 h4 ⊢
      rw [← B.comp_assoc, h1, h3, ← B.comp_assoc, h2, B.comp_assoc, ← B.comp_assoc (R.T.map _),
        ← R.T.map_comp, h1, h4, ← B.comp_assoc, h1])
    exact congrArg (fun γ : NatTrans SS R.T => γ.app b) this
  let φ : MonadMorphism S (monK R) := ⟨φ0, heta, mmu⟩
  have hobj : ∀ a, (CatFunctor.comp (restrictAlg φ) (liftK R).lift).obj a = L.obj a :=
    fun a => alg_eq (L.obj a) _ _ _ (hφ0 a)
  refine ⟨φ, functor_ext _ _ hobj (fun a b f => alghom_heq (hobj a) (hobj b) _ _ HEq.rfl), ?_⟩
  intro ψ hψ
  apply mm_ext
  apply kan_unique R S.T
  intro a
  have e1 := congrArg (fun G : CatFunctor A (emAlgCat S) => G.obj a) hψ
  have e2 := act_heq (M := S) (X := (CatFunctor.comp (restrictAlg ψ) (liftK R).lift).obj a)
    (Y := L.obj a) e1
  exact (eq_of_heq e2).trans (hφ0 a).symm

theorem terminal {j : CatFunctor A B} (R : CodensityKan j) (S : SmallMonad B)
    (L : MonadLift j S) :
    ∃! (φ : MonadMorphism S (monK R)),
      CatFunctor.comp (restrictAlg φ) (liftK R).lift = L.lift := by
  obtain ⟨L, fac⟩ := L
  subst fac
  exact terminal_aux S L R

end terminal


theorem part1 : ∀ {A B : SmallCat} {j : CatFunctor A B} (R : CodensityKan j),
      ∃ (M : SmallMonad B) (K : MonadLift j M) (hT : M.T = R.T),
        (∀ a, B.comp (R.counit.app a)
          (castHom rfl (congrArg (fun G => G.obj (j.obj a)) hT) (M.eta.app (j.obj a))) =
          B.id (j.obj a)) ∧
        (∀ (S : SmallMonad B) (L : MonadLift j S),
          ∃! (φ : MonadMorphism S M),
            CatFunctor.comp (restrictAlg φ) K.lift = L.lift) :=
  fun R => ⟨monK R, liftK R, rfl, fun a => etaK_spec R a, fun S L => terminal R S L⟩

theorem sol : type_of% @OMA.S_mo_315180.main :=
  ⟨part1, part2, part3, part4, part5, part6⟩

end OMA.X315180

theorem OMA.solution : type_of% @OMA.S_mo_315180.main := OMA.X315180.sol
