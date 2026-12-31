import OMAStatements.S_mo_354628
import Mathlib.Tactic

namespace OMA.P_mo_354628

open OMA.S_mo_354628

lemma counit_nat {C D} {L : Functor C D} {R : Functor D C} (a : Adjunction L R)
    {x y} (f : D.Hom x y) : D.comp (L.map (R.map f)) (a.counit y) = D.comp (a.counit x) f :=
  (a.homEquiv _ _).injective <| by simp [Adjunction.counit, a.nat_left, a.nat_right, C.comp_id, C.id_comp]

lemma inv_nat {C D} {F G : Functor C D} (n : NatIso F G) {x y} (f : C.Hom x y) :
    D.comp (G.map f) (n.inv y) = D.comp (n.inv x) (F.map f) := by
  rw [← D.id_comp (D.comp _ _), ← n.inv_hom, D.comp_assoc, ← D.comp_assoc (n.hom x), ← n.naturality,
    D.comp_assoc, n.hom_inv, D.comp_id]

lemma mate_nat {HX HY SX SY} (sq : DirectImageSuspensionSquare HX HY SX SY)
    {E E'} (g : HY.Hom E E') :
    SX.comp (sq.suspX.map (sq.fPushH.map g)) (directImageMate sq E') =
    SX.comp (directImageMate sq E) (sq.fPushS.map (sq.suspY.map g)) := by
  unfold directImageMate
  rw [← sq.adjS.nat_left, ← sq.adjS.nat_right]
  congr 1
  erw [← SY.comp_assoc, inv_nat sq.pullComm, SY.comp_assoc, ← sq.suspY.map_comp, counit_nat,
    sq.suspY.map_comp, SY.comp_assoc]
  rfl

lemma isoCompAux {C : Cat} {x y z : C.Obj} {f : C.Hom x y} {g : C.Hom y z} : IsIso f → IsIso g → IsIso (C.comp f g)
  | ⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩ => ⟨C.comp v u, by rw [C.comp_assoc, ← C.comp_assoc g, hv, C.id_comp, hu],
      by rw [C.comp_assoc, ← C.comp_assoc u, hu', C.id_comp, hv']⟩

lemma iso_map {C D : Cat} (F : Functor C D) {x y : C.Obj} {f : C.Hom x y} : IsIso f → IsIso (F.map f)
  | ⟨g, h, h'⟩ => ⟨F.map g, by rw [← F.map_comp, h, F.map_id], by rw [← F.map_comp, h', F.map_id]⟩

lemma mate_iso {HX HY SX SY} (sq : DirectImageSuspensionSquare HX HY SX SY)
    (h : IsAdjointEquiv sq.adjH) (s : IsAdjointEquiv sq.adjS) (E : HY.Obj) : IsIso (directImageMate sq E) := by
  unfold directImageMate
  erw [← SY.id_comp (SY.comp _ _), sq.adjS.nat_right]
  exact isoCompAux (s.1 _) (iso_map _ (isoCompAux ⟨_, sq.pullComm.inv_hom _, sq.pullComm.hom_inv _⟩ (iso_map _ (h.2 E))))

def ptdAdj : Adjunction (diagFunctor PtdSetCat) ptdProdFunctor :=
  ⟨fun _ _ =>
    ⟨fun f => ⟨fun a => (f.1.val a, f.2.val a), Prod.ext f.1.property f.2.property⟩,
      fun f => (⟨fun a => (f.val a).1, congrArg Prod.fst f.property⟩, ⟨fun a => (f.val a).2, congrArg Prod.snd f.property⟩),
      fun _ => rfl, fun _ => rfl⟩,
    fun _ _ => rfl, fun _ _ => rfl⟩

def supAdj : Adjunction (diagFunctor SupLatCat) supLatProdFunctor :=
  ⟨fun _ p =>
    ⟨fun f => ⟨fun a => (f.1.val a, f.2.val a), fun P => Prod.ext
        ((f.1.property P).trans (congrArg _ (by ext; dsimp [supLatProdFunctor]; aesop)))
        ((f.2.property P).trans (congrArg _ (by ext; dsimp [supLatProdFunctor]; aesop)))⟩,
      fun f => (⟨fun a => (f.val a).1, fun P => (congrArg Prod.fst (f.property P)).trans (congrArg p.1.sup (by ext; dsimp [supLatProdFunctor]; aesop))⟩,
        ⟨fun a => (f.val a).2, fun P => (congrArg Prod.snd (f.property P)).trans (congrArg p.2.sup (by ext; dsimp [supLatProdFunctor]; aesop))⟩),
      fun _ => rfl, fun _ => rfl⟩,
    fun _ _ => rfl, fun _ _ => rfl⟩

lemma map_bot {L M : CompleteSupLat} (f : SupLatHom L M) : f.val L.bot = M.bot :=
  (f.property _).trans (congrArg _ (by simp))

def loop : Functor SupLatCat PtdSetCat :=
  ⟨fun L => ⟨L.ty, L.bot⟩, fun f => ⟨f.val, map_bot f⟩, fun _ => rfl, fun _ _ => rfl⟩

def gen (A : PtdSet) (a : A.ty) : (powPtdObj A).ty := ⟨fun b => b = A.pt ∨ b = a, Or.inl rfl⟩

lemma gen_pt (A : PtdSet) : gen A A.pt = (powPtdObj A).bot :=
  Subtype.ext (funext fun _ => by simp [gen, CompleteSupLat.bot, powPtdObj])

def extend {A : PtdSet} {L : CompleteSupLat} (f : PtdHom A (loop.obj L)) : SupLatHom (powPtdObj A) L :=
  ⟨fun S => L.sup (fun y => ∃ a, S.val a ∧ f.val a = y), fun P => by
    refine L.le_antisymm (L.sup_le _ _ ?_) (L.sup_le _ _ ?_)
    · rintro _ ⟨a, rfl | ⟨S, hS, ha⟩, rfl⟩
      · rw [f.property]; exact L.sup_le _ _ fun _ => False.elim
      · exact L.le_trans (L.le_sup _ _ ⟨a, ha, rfl⟩) (L.le_sup _ _ ⟨S, hS, rfl⟩)
    · rintro _ ⟨S, hS, rfl⟩
      exact L.sup_le _ _ fun _ ⟨a, ha, e⟩ => L.le_sup _ _ ⟨a, Or.inr ⟨S, hS, ha⟩, e⟩⟩

lemma extend_gen {A : PtdSet} {L : CompleteSupLat} (f : PtdHom A (loop.obj L)) (a : A.ty) :
    (extend f).val (gen A a) = f.val a := by
  refine L.le_antisymm (L.sup_le _ _ ?_) (L.le_sup _ _ ⟨a, Or.inr rfl, rfl⟩)
  rintro _ ⟨b, rfl | rfl, rfl⟩
  · rw [f.property]; exact L.sup_le _ _ fun _ => False.elim
  · exact L.le_refl _

lemma extend_unique {A : PtdSet} {L : CompleteSupLat} (h : SupLatHom (powPtdObj A) L) (f : PtdHom A (loop.obj L))
    (e : ∀ a, h.val (gen A a) = f.val a) : extend f = h := by
  refine Subtype.ext (funext fun S => (congrArg L.sup (by simp [e]; rfl)).trans
    ((h.property fun T => ∃ a, S.val a ∧ gen A a = T).symm.trans (congrArg h.val ?_)))
  refine (powPtdObj A).le_antisymm ((powPtdObj A).sup_le _ _ ?_) fun b hb => Or.inr ⟨_, ⟨b, hb, rfl⟩, Or.inr rfl⟩
  rintro _ ⟨a, ha, rfl⟩ _ (rfl | rfl)
  exacts [S.property, ha]

abbrev susp : Functor PtdSetCat SupLatCat :=
  ⟨powPtdObj, fun f => extend (L := powPtdObj _) ⟨fun a => gen _ (f.val a), (congrArg (gen _) f.property).trans (gen_pt _)⟩,
    fun _ => extend_unique _ _ fun _ => rfl,
    fun _ _ => extend_unique _ _ fun _ => by simp only [SupLatCat]; erw [extend_gen, extend_gen]; rfl⟩

def suspAdj : Adjunction susp loop :=
  ⟨fun A _ =>
    ⟨fun h => ⟨fun a => h.val (gen A a), (congrArg _ (gen_pt A)).trans (map_bot h)⟩, extend,
      fun h => extend_unique h _ fun _ => rfl,
      fun f => Subtype.ext (funext (extend_gen f))⟩,
    fun _ g => Subtype.ext (funext fun a => congrArg g.val (extend_gen _ a)),
    fun _ _ => rfl⟩

def prodAdj {C D : Cat} {L : Functor C D} {R : Functor D C} (a : Adjunction L R) :
    Adjunction (prodFunctor L) (prodFunctor R) :=
  ⟨fun _ _ => (a.homEquiv _ _).prodCongr (a.homEquiv _ _),
    fun f g => Prod.ext (a.nat_left f.1 g.1) (a.nat_left f.2 g.2),
    fun g h => Prod.ext (a.nat_right g.1 h.1) (a.nat_right g.2 h.2)⟩

abbrev square : DirectImageSuspensionSquare PtdSetCat (ProdCat PtdSetCat) SupLatCat (ProdCat SupLatCat) :=
  ⟨diagFunctor _, _, ptdAdj, diagFunctor _, _, supAdj, susp, _, suspAdj, prodFunctor susp, _, prodAdj suspAdj,
    ⟨fun _ => (ProdCat _).id _, fun _ => (ProdCat _).id _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩

lemma pos (A : PtdSet) : IsIso (directImageMate square (A,PtdUnit)) := by
  let l : PtdHom A (ptdProdFunctor.obj (A,PtdUnit)) := ⟨fun a => (a, ()), rfl⟩
  let c := ptdAdj.counit (A,PtdUnit)
  let g := SupLatCat.comp (supAdj.counit (powPtdObj A, powPtdObj PtdUnit)).1 (susp.map l)
  refine ⟨g, (susp.map_comp c.1 l).symm.trans (susp.map_id _), Subtype.ext (funext fun p => Prod.ext ?_ ?_)⟩
  · exact congrFun (congrArg Subtype.val ((susp.map_comp l c.1).symm.trans (susp.map_id _))) p.1
  · exact Subtype.ext (funext fun _ => propext ⟨fun _ => Subtype.property p.2, fun _ => Subtype.property ((susp.map c.2).val _)⟩)

lemma neg : ¬ IsIso (directImageMate square (PtdS0,PtdS0)) := by
  rintro ⟨inv, h, _⟩
  let S : (powPtdObj (ptdProdFunctor.obj (PtdS0,PtdS0))).ty := ⟨fun p => p.1 = p.2, rfl⟩
  have e : S = ⟨fun _ => True, trivial⟩ := by
    refine Function.LeftInverse.injective (g := inv.val) (congrFun (congrArg Subtype.val h)) ?_
    apply Prod.ext <;> apply Subtype.ext <;> funext b <;>
      exact propext ⟨fun _ => Or.inr ⟨_, ⟨(b,b), trivial, rfl⟩, Or.inr rfl⟩, fun _ => Or.inr ⟨_, ⟨(b,b), rfl, rfl⟩, Or.inr rfl⟩⟩
  cases (e ▸ trivial : S.val (false,true))

end OMA.P_mo_354628

open OMA.P_mo_354628 in
theorem OMA.solution : type_of% @OMA.S_mo_354628.main := by
  exact ⟨mate_nat, mate_iso, square, rfl, rfl, rfl, rfl, pos, neg⟩
