import OMAStatements.S_mo_289389
import Mathlib

-- Problem: mo-289389
-- Upstream: https://mathoverflow.net/questions/289389
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.H289389
open OMA.S_mo_289389

theorem contMap_ext {X Y : T1Space} (f g : T1ContMap X Y) (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  cases f; cases g; congr; exact funext h

theorem natTrans_ext {C : PointedCat} {F G : ModuliFunctor C} (a b : NatTrans F G)
    (h : ∀ T ξ, a.app T ξ = b.app T ξ) : a = b := by
  cases a; cases b; congr; funext T ξ; exact h T ξ

variable (S : T1GSpace) (M : ModuliFunctor T1TopCat) (P : GITPresentation S M) (Y : T1Space)
  (π : T1ContMap S.toT1Space Y) (hg : IsGoodQuotient S Y π)

theorem cl_const {Z : T1Space} (f : T1ContMap S.toT1Space Z) (hf : IsGInvariantMap S f.toFun)
    {x z : S.carrier} (h : InOrbitClosure S x z) : f.toFun z = f.toFun x :=
  h _ (f.continuous _ (Z.closed_singleton _)) fun g => hf g x

theorem cl_closed (x : S.carrier) : S.IsClosed (InOrbitClosure S x) := by
  convert S.closed_sInter {Z // S.IsClosed Z ∧ ∀ g, Z (S.act g x)} (·.1) (·.2.1) using 2
  simp [InOrbitClosure]

theorem cl_inv (x : S.carrier) : IsGInvariantSet S (InOrbitClosure S x) :=
  fun g _ h Z hZ ho => h _ (S.act_continuous g Z hZ) fun k => S.act_mul g k x ▸ ho _

theorem cl_self (x : S.carrier) : InOrbitClosure S x x :=
  fun _ _ h => S.act_one x ▸ h S.gOne

theorem good_sequiv (hg : IsGoodQuotient S Y π) (x y : S.carrier) :
    π.toFun x = π.toFun y ↔ SEquiv S x y :=
  ⟨fun h => of_not_not fun n => hg.2.2.2.2 _ _ (cl_closed S x) (cl_inv S x) (cl_closed S y)
      (cl_inv S y) (fun z a => n ⟨z, a⟩) _ _ (cl_self S x) (cl_self S y) h,
    fun ⟨_, a, b⟩ => (cl_const S π hg.1 a).symm.trans (cl_const S π hg.1 b)⟩

theorem good_cat (hg : IsGoodQuotient S Y π) : IsCategoricalQuotient S Y π :=
  ⟨hg.1, fun Z f hf => by
    choose s hs using hg.2.1
    have h x : f.toFun (s (π.toFun x)) = f.toFun x :=
      let ⟨_, a, b⟩ := (good_sequiv S Y π hg _ _).1 (hs (π.toFun x))
      (cl_const S f hf a).symm.trans (cl_const S f hf b)
    exact ⟨⟨fun y => f.toFun (s y), fun W hW => (hg.2.2.1 _).2 (by
      simp only [h]; exact f.continuous W hW)⟩, h,
      fun g' k => contMap_ext _ _ fun y => hs y ▸ k (s y)⟩⟩

theorem good_corep : Corepresents M Y (P.liftMap π hg.1) := by
  intro (Z : T1Space) Ψ
  obtain ⟨g, hg1, hg2⟩ := (good_cat S Y π hg).2 Z (P.evalMap Ψ) (P.evalMap_inv Ψ)
  refine ⟨g, fun T ξ => ?_, fun (g' : T1ContMap Y Z) h => hg2 g' fun x => by
    rw [← natTrans_ext _ _ h, P.eval_natComp, P.eval_lift]; rfl⟩
  rw [show natComp (yonedaPost g) (P.liftMap π hg.1) = Ψ by
    rw [← P.lift_eval (natComp _ _), ← P.lift_eval Ψ]
    congr 1
    rw [P.eval_natComp, P.eval_lift]
    exact contMap_ext _ _ hg1]

theorem coarse_iff_geom :
    IsCoarseModuliSpace M Y (P.liftMap π hg.1) ↔ IsGeometricQuotient S Y π := by
  have p := P.lift_point π hg.1
  refine ⟨fun ⟨_, i, _⟩ => ⟨hg, fun x y => ⟨fun h => (P.pointOf_eq_iff x y).1
      (i _ _ (contMap_ext _ _ fun _ => (p x).trans (h.trans (p y).symm))),
      fun ⟨g, e⟩ => e ▸ (hg.1 g x).symm⟩⟩,
    fun ⟨_, G⟩ => ⟨good_corep S M P Y π hg, fun a b h => ?_, fun (y : T1ContMap ptSpace Y) => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := P.pointOf_surj a
    obtain ⟨z, rfl⟩ := P.pointOf_surj b
    exact (P.pointOf_eq_iff x z).2 ((G x z).1 ((p x).symm.trans (h ▸ p z)))
  · obtain ⟨x, h⟩ := hg.2.1 (y.toFun ())
    exact ⟨P.pointOf x, contMap_ext _ _ fun _ => (p x).trans h⟩

def univF : (orbitModuliFunctor S).obj S.toT1Space :=
  ⟨Quot.mk _, fun _ h _ => h⟩

theorem app_pt {Z} (Ψ : NatTrans (orbitModuliFunctor S) (repFunctor T1TopCat Z)) {T T'}
    (ξ : (orbitModuliFunctor S).obj T) (ξ' : (orbitModuliFunctor S).obj T') (t t')
    (h : ξ.1 t = ξ'.1 t') : (Ψ.app T ξ).toFun t = (Ψ.app T' ξ').toFun t' := by
  have e (T) (ξ : (orbitModuliFunctor S).obj T) (t) : (Ψ.app T ξ).toFun t =
      (Ψ.app ptSpace ⟨fun _ => ξ.1 t, fun _ _ _ => trivial⟩).toFun () :=
    congrArg (·.toFun ()) (Ψ.naturality (T₁ := ptSpace) ⟨fun _ => t, fun _ _ => trivial⟩ ξ).symm
  rw [e, e T']; simp only [h]

def genP : GITPresentation S (orbitModuliFunctor S) where
  univFamily := univF S
  evalMap Ψ := Ψ.app _ (univF S)
  evalMap_inv Ψ g _ := app_pt S Ψ (univF S) (univF S) _ _ (Quot.sound ⟨g, rfl⟩).symm
  liftMap f hf := ⟨fun T ξ => ⟨fun t => Quot.lift f.toFun (fun a _ ⟨g, h⟩ => h ▸ (hf g a).symm) (ξ.1 t),
    fun W hW => by
      refine cast (congrArg T.IsClosed (funext fun t => ?_))
        (ξ.2 _ (f.continuous W hW) fun g x h => by simpa [hf g x])
      exact Quot.inductionOn (ξ.1 t) fun _ => rfl⟩, fun _ _ => rfl⟩
  eval_lift _ _ := rfl
  lift_eval Ψ := natTrans_ext _ _ fun T ξ => contMap_ext _ _ fun t =>
    let ⟨x, h⟩ := Quot.exists_rep (ξ.1 t)
    (congrArg (Quot.lift _ _) h.symm).trans (app_pt S Ψ (univF S) ξ x t h)
  eval_natComp _ _ := rfl
  pointOf x := ⟨fun _ => Quot.mk _ x, fun _ _ _ => trivial⟩
  pointOf_surj ξ := (Quot.exists_rep (ξ.1 ())).imp fun _ h => Subtype.ext (funext fun _ => h)
  pointOf_eq_iff _ _ := Iff.trans ⟨fun h => congrArg (·.1 ()) h, fun h => Subtype.ext (funext fun _ => h)⟩
    (Equivalence.quot_mk_eq_iff ⟨fun x => ⟨_, S.act_one x⟩,
      fun ⟨g, h⟩ => ⟨S.gInv g, by rw [← h, ← S.act_mul, S.gInv_mul, S.act_one]⟩,
      fun ⟨g, h⟩ ⟨k, h'⟩ => ⟨S.gMul k g, by rw [S.act_mul, h, h']⟩⟩ _ _)
  lift_point _ _ _ := rfl

theorem good_to_pt (x0 : S.carrier)
    (H : ∀ Z, S.IsClosed Z → IsGInvariantSet S Z → ∀ x, Z x → Z x0) :
    IsGoodQuotient S ptSpace (toPtMap _) :=
  ⟨fun _ _ => rfl, fun _ => ⟨x0, rfl⟩, fun U => ⟨(toPtMap _).continuous U, fun _ => trivial⟩,
    fun _ _ _ => trivial, fun _ _ h1 i1 h2 i2 d _ _ a b _ =>
      d x0 ⟨H _ h1 i1 _ a, H _ h2 i2 _ b⟩⟩

theorem aff_none (Z : Option Int → Prop) (hZ : affineLineGSpace.IsClosed Z) (x : Option Int)
    (ho : ∀ g : Int, Z (affineLineGSpace.act g x)) : Z none := by
  cases x with
  | none => exact ho 0
  | some z =>
    obtain h | ⟨N, hN⟩ := hZ
    · exact h _
    · have := hN _ (show Z (some (N - z + z)) from ho _)
      omega

theorem aff_good : IsGoodQuotient affineLineGSpace ptSpace (toPtMap _) :=
  good_to_pt _ none fun _ h i x a => aff_none _ h x fun g => i g x a

theorem aff_not_geom : ¬ IsGeometricQuotient affineLineGSpace ptSpace (toPtMap _) :=
  fun h => nomatch (h.2 none (some (0 : Int))).1 rfl

theorem st_geom : IsGeometricQuotient stableOrbitGSpace ptSpace (toPtMap _) :=
  ⟨good_to_pt _ (0 : Int) fun _ _ i (x : Int) a => Int.add_left_neg x ▸ i (-x) x a,
    fun (x y : Int) => ⟨fun _ => ⟨y - x, Int.sub_add_cancel y x⟩, fun _ => rfl⟩⟩

end OMA.H289389

open OMA.H289389 OMA.S_mo_289389 in
theorem OMA.solution : type_of% @OMA.S_mo_289389.main :=
  ⟨⟨good_cat, good_sequiv, good_corep⟩,
   fun S M P Y π hg => ⟨coarse_iff_geom S M P Y π hg, (coarse_iff_geom S M P Y π hg).trans
     ⟨fun h x y e => (h.2 x y).1 ((good_sequiv S Y π hg x y).2 e),
      fun H => ⟨hg, fun x y => ⟨fun e => H x y ((good_sequiv S Y π hg x y).1 e),
        fun ⟨g, e⟩ => e ▸ (hg.1 g x).symm⟩⟩⟩⟩,
   ⟨aff_good, aff_not_geom, genP _, aff_good, good_corep _ _ _ _ _ aff_good,
    fun h => aff_not_geom ((coarse_iff_geom _ _ _ _ _ aff_good).1 h)⟩,
   ⟨st_geom, _, (coarse_iff_geom _ _ (genP _) _ _ st_geom.1).2 st_geom⟩,
   ⟨⟨fun T _ => toPtMap T, fun _ _ => rfl⟩, by
     have s x : Quot.mk (SEquiv affineLineGSpace) x = Quot.mk _ none :=
       Quot.sound ⟨none, fun Z h => aff_none Z h x, fun _ _ h => h (0 : Int)⟩
     have u T (a b : (sEquivModuliFunctor affineLineGSpace).obj T) : a = b :=
       Subtype.ext (funext fun t => Quot.induction_on₂ (a.1 t) (b.1 t) fun x y => (s x).trans (s y).symm)
     have z : (sEquivModuliFunctor affineLineGSpace).obj ptSpace :=
       ⟨fun _ => Quot.mk _ none, fun _ _ => trivial⟩
     exact ⟨fun _ Ψ => ⟨Ψ.app _ z, fun T ξ => (Ψ.naturality (toPtMap T) z).symm.trans
       (congrArg _ (u _ _ ξ)), fun _ H => H _ z⟩, fun _ _ _ => u _ _ _, fun _ => ⟨z, rfl⟩⟩⟩,
   fun C M Y₁ Y₂ Φ₁ Φ₂ h1 h2 => by
     obtain ⟨f, hf, -⟩ := h1 Y₂ Φ₂
     obtain ⟨g, hg, -⟩ := h2 Y₁ Φ₁
     obtain ⟨_, _, u⟩ := h1 Y₁ Φ₁
     obtain ⟨_, _, v⟩ := h2 Y₂ Φ₂
     exact ⟨⟨f, g, (u _ fun T ξ => (C.comp_assoc g f _).trans
         ((congrArg (C.comp g) (hf T ξ)).trans (hg T ξ))).trans (u _ fun _ _ => C.id_comp _).symm,
       (v _ fun T ξ => (C.comp_assoc f g _).trans
         ((congrArg (C.comp f) (hg T ξ)).trans (hf T ξ))).trans (v _ fun _ _ => C.id_comp _).symm⟩⟩⟩
