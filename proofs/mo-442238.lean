import OMAStatements.S_mo_442238
import Mathlib

-- Problem: mo-442238
-- Upstream: https://mathoverflow.net/questions/442238
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_442238
open OMA.S_mo_442238
variable {A B : SmallCat} {u : OMA.S_mo_442238.Functor A B} {b : B.Obj} {X Y Z : PSh A}

def Join (x y : CoendElem u X b) : Prop :=
  ∃ c, ∃ t : B.Hom b (u.obj c), ∃ f g,
    B.comp t (u.map f) = x.mor ∧ B.comp t (u.map g) = y.mor ∧ X.map f x.val = X.map g y.val

lemma cid {c : A.Obj} (t : B.Hom b (u.obj c)) : B.comp t (u.map (A.id c)) = t := by
  rw [u.map_id,B.comp_id]

lemma step {a c : A.Obj} (g : A.Hom c a) (x : X.obj a) {r : B.Hom b (u.obj c)} {s}
    (h : B.comp r (u.map g) = s) :
    Quot.mk (CoendRel u X b) ⟨a,x,s⟩ = Quot.mk _ ⟨c,X.map g x,r⟩ :=
  h ▸ Quot.sound (CoendRel.step g x r)

lemma sound {x y : CoendElem u X b} (h : Join x y) :
    Quot.mk (CoendRel u X b) x = Quot.mk _ y := by
  obtain ⟨c,t,f,g,i,j,e⟩ := h
  exact (step f _ i).trans (e ▸ (step g _ j).symm)

lemma joined (H : CofilteredComma u b) {x y : CoendElem u X b}
    (e : Quot.mk (CoendRel u X b) x = Quot.mk _ y) : Join x y := by
  replace e := Quot.eqvGen_exact e
  induction e with
  | rel _ _ h =>
    obtain ⟨g,a,t⟩ := h
    exact ⟨_,t,g,A.id _,rfl,cid _,(X.map_id _ _).symm⟩
  | refl x => exact ⟨_,x.mor,A.id _,A.id _,cid _,cid _,rfl⟩
  | symm _ _ _ h =>
    obtain ⟨c,t,f,g,i,j,e⟩ := h
    exact ⟨c,t,g,f,j,i,e.symm⟩
  | trans _ _ _ _ _ p q =>
    obtain ⟨c,s,f,g,hf,hg,e⟩ := p
    obtain ⟨d,t,k,l,hk,hl,a⟩ := q
    obtain ⟨v,q,i,j,hi,hj⟩ := H.2.1 c d s t
    obtain ⟨w,r,h,eq,fac⟩ := H.2.2 v _ q (A.comp i g) (A.comp j k)
      (by simp only [u.map_comp,← B.assoc,hi,hj,hg,hk])
    refine ⟨w,r,A.comp h (A.comp i f),A.comp h (A.comp j l),?_,?_,?_⟩
    · simp only [u.map_comp,← B.assoc,fac,hi,hf]
    · simp only [u.map_comp,← B.assoc,fac,hj,hl]
    · simp only [X.map_comp,e,← a]
      simp only [← X.map_comp,eq]

lemma terminal (H : ∀ b, CofilteredComma u b) : PreservesTerminal u := by
  intro b
  obtain ⟨a,⟨t⟩⟩ := (H b).1
  refine ⟨⟨Quot.mk _ ⟨a,⟨⟩,t⟩⟩,?_⟩
  rintro ⟨x⟩ ⟨y⟩
  obtain ⟨c,r,f,g,i,j⟩ := (H b).2.1 _ _ x.mor y.mor
  exact sound ⟨c,r,f,g,i,j,rfl⟩

lemma pulls (H : ∀ b, CofilteredComma u b) : PreservesPullbacks u := by
  intro X Y Z m n b
  constructor
  · rintro ⟨x⟩ ⟨y⟩ e
    obtain ⟨c,s,f,g,hf,hg,p⟩ := joined (H b) (congrArg (·.val.1) e)
    obtain ⟨d,t,k,l,hk,hl,q⟩ := joined (H b)
      ((step f x.val.val.2 hf).symm.trans ((congrArg (·.val.2) e).trans (step g y.val.val.2 hg)))
    obtain ⟨v,a,h,eq,fac⟩ := (H b).2.2 _ _ t k l (hk.trans hl.symm)
    dsimp [pbFst] at p
    refine sound ⟨v,a,A.comp h (A.comp k f),A.comp h (A.comp l g),?_,?_,
      Subtype.ext (Prod.ext ?_ ?_)⟩
    · simp only [u.map_comp,← B.assoc,fac,hk,hf]
    · simp only [u.map_comp,← B.assoc,fac,hl,hg]
    · simp only [pullbackPSh,← A.assoc,← eq,X.map_comp,p]
    · simp only [pullbackPSh,Y.map_comp,q]
  · rintro ⟨⟨⟨x⟩,⟨y⟩⟩,e⟩
    obtain ⟨c,r,f,g,i,j,p⟩ := joined (H b) e
    exact ⟨Quot.mk _ ⟨c,⟨(X.map f x.val,Y.map g y.val),by rwa [m.naturality,n.naturality]⟩,r⟩,
      Subtype.ext (Prod.ext (step f _ i).symm (step g _ j).symm)⟩

lemma monos (P : PreservesPullbacks u) : PreservesMonos u := by
  intro X Y m hm b x y e
  obtain ⟨⟨q⟩,h⟩ := (P _ _ _ m m b).2 ⟨(x,y),e⟩
  cases h
  exact congrArg (fun v => Quot.mk (CoendRel u X b) ⟨q.obj,v,q.mor⟩) (hm _ _ _ q.val.2)

def rep (a : A.Obj) : PSh A where
  obj c := A.Hom c a
  map f g := A.comp f g
  map_id _ := A.id_comp
  map_comp := A.assoc

def yon {a} (x : X.obj a) : PShHom (rep a) X := ⟨fun _ h => X.map h x,fun _ _ => X.map_comp _ _ _⟩

def forget (X : PSh A) : PShHom X (termPSh A) := ⟨fun _ _ => ⟨⟩,fun _ _ => rfl⟩

def readRep (u : OMA.S_mo_442238.Functor A B) (b : B.Obj) (a : A.Obj) :
    lanObj u (rep a) b → B.Hom b (u.obj a) :=
  Quot.lift (fun x => B.comp x.mor (u.map x.val)) (by
    rintro _ _ ⟨g,v,t⟩
    exact (B.assoc _ _ _).trans (congrArg _ (u.map_comp _ _).symm))

lemma liftRep (P : PreservesPullbacks u) {x y : CoendElem u Z b}
    (e : Quot.mk (CoendRel u Z b) x = Quot.mk _ y) : Join x y := by
  have k (z : CoendElem u Z b) :
      (lanMap u (yon z.val)).app b (Quot.mk _ ⟨_,A.id _,z.mor⟩) = Quot.mk _ z :=
    congrArg (fun v => Quot.mk (CoendRel u Z b) ⟨_,v,z.mor⟩) (Z.map_id _ _)
  obtain ⟨⟨q⟩,h⟩ := (P _ _ _ (yon x.val) (yon y.val) b).2
    ⟨(Quot.mk _ ⟨_,A.id _,x.mor⟩,Quot.mk _ ⟨_,A.id _,y.mor⟩),(k x).trans (e.trans (k y).symm)⟩
  obtain ⟨i,j⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
  exact ⟨q.obj,q.mor,q.val.val.1,q.val.val.2,(congrArg (readRep u b _) i).trans (cid _),
    (congrArg (readRep u b _) j).trans (cid _),q.val.property⟩

lemma converse (T : PreservesTerminal u) (P : PreservesPullbacks u) (b : B.Obj) :
    CofilteredComma u b := by
  refine ⟨?_,fun a d s t => ?_,fun a d s f g e => ?_⟩
  · obtain ⟨⟨q⟩⟩ := (T b).1
    exact ⟨_,⟨q.mor⟩⟩
  · obtain ⟨c,r,f,g,i,j,-⟩ := liftRep P (Z := termPSh A) (x := ⟨a,⟨⟩,s⟩) (y := ⟨d,⟨⟩,t⟩) ((T b).2 _ _)
    exact ⟨c,r,f,g,i,j⟩
  · obtain ⟨c,r,h,k,i,-,p⟩ := liftRep P ((P _ _ _ (forget (rep d)) (forget (rep d)) b).1
      (Quot.mk _ ⟨a,⟨(A.comp f (A.id d),A.comp g (A.id d)),rfl⟩,s⟩)
      (Quot.mk _ ⟨d,⟨(A.id d,A.id d),rfl⟩,B.comp s (u.map f)⟩)
      (Subtype.ext (Prod.ext (step (X := rep d) f (A.id d) rfl).symm (step (X := rep d) g (A.id d) e.symm).symm)))
    refine ⟨c,r,h,?_,i⟩
    rw [← A.comp_id f,← A.comp_id g]
    exact (congrArg (·.val.1) p).trans (congrArg (·.val.2) p).symm

lemma finite (L : HasFiniteLimits A) (H : PreservesFiniteLimits L u) (b : B.Obj) :
    CofilteredComma u b := by
  refine ⟨⟨L.term,(H.1 b).1⟩,fun a d s t => ?_,fun a d s f g e => ?_⟩
  · obtain ⟨r,i,j⟩ := H.2.1 b a d s t
    exact ⟨_,r,_,_,i,j⟩
  · obtain ⟨r,i⟩ := H.2.2 b a d f g s e
    exact ⟨_,r,_,L.eqCond f g,i⟩

lemma catMono (H : PreservesCatPullbacks u) : PreservesCatMonos u := by
  intro x y m hm w f g e
  obtain ⟨_,i,j,-⟩ := (H _ _ _ _ (show IsCatPullback (A.id x) (A.id x) m m from
    ⟨rfl,fun i j a => ⟨i,A.comp_id i,(A.comp_id i).trans (hm i j a),
      fun k h _ => (A.comp_id k).symm.trans h⟩⟩)).2 f g e
  exact i.symm.trans j

lemma transfer (M : BousfieldAdjunctionData) {x y : M.C.Obj} (f : M.C.Hom x y) (z : M.D.Obj) :
    IsBijective (M.D.comp (z := z) (M.L.map f)) ↔
    IsBijective (M.C.comp (z := M.R.obj z) f) := by
  let e x : M.D.Hom (M.L.obj x) z ≃ M.C.Hom x (M.R.obj z) :=
    ⟨M.adjTo,M.adjFrom,M.left_inv,M.right_inv⟩
  change Function.Bijective _ ↔ Function.Bijective _
  rw [← (e y).bijective_comp,← (e x).comp_bijective]
  exact iff_of_eq (congrArg _ (funext (M.nat_left f)))

def walkLimits : HasFiniteLimits walkArrowCat where
  term := true
  toTerm _ := ⟨.inr rfl⟩
  toTerm_uniq _ _ := rfl
  prod x y := x && y
  fst x y := ⟨by cases x <;> cases y <;> simp⟩
  snd x y := ⟨by cases x <;> cases y <;> simp⟩
  pair f g := ⟨f.down.elim .inl fun a => g.down.imp_right fun b => by simp [a,b]⟩
  pair_fst _ _ := rfl
  pair_snd _ _ := rfl
  pair_uniq _ := rfl
  eqObj {x _} _ _ := x
  eqMor {x _} _ _ := walkArrowCat.id x
  eqCond _ _ := rfl
  eqLift h _ := h
  eqLift_fac _ _ := rfl
  eqLift_uniq _ _ _ h := h

lemma walkPres : PreservesFiniteLimits walkLimits walkArrowToTerm :=
  ⟨fun _ => ⟨⟨⟨⟩⟩,fun _ _ => rfl⟩,fun _ _ _ _ _ => ⟨⟨⟩,rfl,rfl⟩,fun _ _ _ _ _ _ _ => ⟨⟨⟩,rfl⟩⟩

lemma discFail : ¬ PreservesTerminal discTwoToTerm := fun h => by
  have e := (h ⟨⟩).2 (Quot.mk _ ⟨false,⟨⟩,⟨⟩⟩) (Quot.mk _ ⟨true,⟨⟩,⟨⟩⟩)
  cases congrArg (Quot.lift CoendElem.obj (by rintro _ _ ⟨f,-,-⟩; exact f.down.symm)) e

end OMA.Aux_mo_442238

open OMA.S_mo_442238 OMA.Aux_mo_442238 in
theorem OMA.solution : type_of% @OMA.S_mo_442238.main := by
  refine ⟨fun _ _ _ => ⟨⟨fun h => converse h.1 h.2,fun H => ⟨terminal H,pulls H⟩⟩,
      fun H => monos (pulls H)⟩,
    fun _ _ L _ h => have H := finite L h; ⟨H,terminal H,pulls H,monos (pulls H)⟩,
    ⟨fun A B u => ?_,fun _ _ _ => catMono,fun M => ?_⟩,?_,?_,discFail,fun h => discFail (h 0)⟩
  · refine ⟨⟨fun ⟨T,P⟩ => ?_,fun H => ⟨fun _ => terminal H,
      fun _ _ _ m n i => pulls H _ _ _ (m.lvl i) (n.lvl i)⟩⟩,
      fun H _ _ m h i => monos (pulls H) _ _ (m.lvl i) (h i)⟩
    let c (X : PSh A) : SimpPSh A :=
      ⟨fun _ => X,fun _ => pshId X,fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩
    exact converse (u := u) (T 0) fun X Y Z m n => P (c X) (c Y) (c Z)
      ⟨fun _ => m,fun _ _ _ => rfl⟩ ⟨fun _ => n,fun _ _ _ => rfl⟩ 0
  · have R (H : ∀ {x y : M.C.Obj} (s : M.C.Hom x y), M.S₁ s → IsLocalEquiv (@M.S₂) (M.L.map s))
        (z) (hz : IsLocalObj (@M.S₂) z) : IsLocalObj (@M.S₁) (M.R.obj z) :=
      fun s hs => (transfer M s z).1 (H s hs z hz)
    exact ⟨⟨fun H _ _ s hs => H s fun _ hz => hz s hs,
      fun H _ _ f hf z hz => (transfer M f z).2 (hf _ (R H z hz))⟩,
      R,fun H _ _ s hs z hz => (transfer M s z).2 (H z hz s hs)⟩
  · have H := finite walkLimits walkPres
    exact ⟨walkLimits,walkPres,fun _ => terminal H,
      fun _ _ _ m n i => pulls H _ _ _ (m.lvl i) (n.lvl i),
      fun _ _ m h i => monos (pulls H) _ _ (m.lvl i) (h i)⟩
  · intro H
    obtain ⟨c,_,f,g,-⟩ := H.2.1 false true ⟨⟩ ⟨⟩
    cases f.down.symm.trans g.down
