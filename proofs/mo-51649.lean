import OMAStatements.S_mo_51649
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Tactic.Abel

open OMA.S_mo_51649
namespace OMA.P51649

private theorem p0e {G : Grpd} {x y : G.Obj} (h : (Quot.mk _ x : Pi0 G) = Quot.mk _ y) : Nonempty (G.Hom x y) := by
  let P : Pi0 G → Prop := Quot.lift (fun z => Nonempty (G.Hom x z)) fun _ _ ⟨u⟩ =>
    propext ⟨fun ⟨v⟩ => ⟨G.comp u v⟩, fun ⟨v⟩ => ⟨G.comp (G.inv u) v⟩⟩
  exact cast (congrArg P h) (show P (Quot.mk _ x) from ⟨G.id x⟩)

private theorem p0i {G H : Grpd} (F : GrpdFun G H) :
    Function.Injective (pi0Map F) ↔ ∀ x y, Nonempty (H.Hom (F.obj x) (F.obj y)) → Nonempty (G.Hom x y) :=
  ⟨fun h x y hf => p0e (h (Quot.sound hf)), fun h a b hab => by
    obtain ⟨x, rfl⟩ := Quot.exists_rep a; obtain ⟨y, rfl⟩ := Quot.exists_rep b
    exact Quot.sound (h x y (p0e hab))⟩

private theorem p2t {G H K : Grpd} {F : GrpdFun G K} (J : GrpdFun H K) (hF : IsGrpdNegOneTrunc F) :
    IsGrpdNegOneTrunc (twoFiberProj2 F J) := by
  have lift : ∀ (p q : TwoFiberObj F J) (β : H.Hom p.snd q.snd), ∃ m : TwoFiberHom p q, m.snd = β := fun p q β => by
    let φ := K.comp (K.inv q.iso) (K.comp (J.map β) p.iso)
    obtain ⟨δ⟩ := (p0i F).1 hF.1 p.fst q.fst ⟨φ⟩
    obtain ⟨a, ha⟩ := (hF.2 p.fst).2 (K.comp (K.inv (F.map δ)) φ)
    have hγ : F.map (G.comp δ a) = φ := by rw [F.map_comp, show F.map a = _ from ha, ← K.assoc, K.comp_inv, K.id_comp]
    exact ⟨⟨G.comp δ a, β, by rw [hγ, ← K.assoc q.iso (K.inv q.iso), K.comp_inv, K.id_comp]⟩, rfl⟩
  refine ⟨(p0i _).2 fun p q ⟨β⟩ => let ⟨m, _⟩ := lift p q β; ⟨m⟩, fun p => ⟨?_, fun β => lift p p β⟩⟩
  intro m m' hm
  have hs : m.snd = m'.snd := hm
  have hc : K.comp p.iso (F.map m.fst) = K.comp p.iso (F.map m'.fst) := by rw [← m.comm, ← m'.comm, hs]
  have hf : m.fst = m'.fst := (hF.2 p.fst).1 <| by
    have := congrArg (K.comp (K.inv p.iso)) hc
    rwa [← K.assoc, ← K.assoc, K.inv_comp, K.id_comp, K.id_comp] at this
  cases m; cases m'; cases hf; cases hs; rfl

private def sG (G : Grpd) (P : G.Obj → Prop) : Grpd :=
  ⟨{x // P x}, fun x y => G.Hom x.1 y.1, fun x => G.id x.1, G.comp, G.inv, G.id_comp, G.comp_id, G.assoc, G.inv_comp, G.comp_inv⟩

private def sF {G H : Grpd} (F : GrpdFun G H) (P : G.Obj → Prop) (Q : H.Obj → Prop) (h : ∀ x, P x → Q (F.obj x)) :
    GrpdFun (sG G P) (sG H Q) := ⟨fun x => ⟨F.obj x.1, h x.1 x.2⟩, F.map, fun x => F.map_id x.1, F.map_comp⟩

private def coF {G H : Grpd} (F : GrpdFun G H) (Q : H.Obj → Prop) (h : ∀ x, Q (F.obj x)) :
    GrpdFun G (sG H Q) := ⟨fun x => ⟨F.obj x, h x⟩, F.map, F.map_id, F.map_comp⟩

private def iP {C : SmallCat} {X Y : GrpdPrestack C} (F : GrpdPrestackMor X Y) (U : C.Obj) (y : (Y.sec U).Obj) :=
  ∃ x, (F.app U).obj x = y

private theorem iR {C : SmallCat} {X Y : GrpdPrestack C} (F : GrpdPrestackMor X Y) {U V : C.Obj} (f : C.Hom U V) :
    ∀ y, iP F V y → iP F U ((Y.res f).obj y) := by
  rintro y ⟨x, rfl⟩; exact ⟨(X.res f).obj x, congrArg (fun H => H.obj x) (F.nat f)⟩

private theorem sId {G : Grpd} {F : GrpdFun G G} (e : F = GrpdFun.id G) (P) (h) : sF F P P h = GrpdFun.id (sG G P) := by subst e; rfl
private theorem sCp {G H K : Grpd} {F : GrpdFun G K} {F1 : GrpdFun G H} {F2 : GrpdFun H K} (e : F = F2.comp F1) (P Q R h h1 h2) :
    sF F P R h = (sF F2 Q R h2).comp (sF F1 P Q h1) := by subst e; rfl
private theorem cNt {G H G' H' : Grpd} (A : GrpdFun G H) (B : GrpdFun G' G) (A' : GrpdFun G' H') (B' : GrpdFun H' H)
    (e : A.comp B = B'.comp A') (Q Q' hA hA' hB') : (coF A Q hA).comp B = (sF B' Q' Q hB').comp (coF A' Q' hA') := by
  have k : ∀ (Z : GrpdFun G' H) (e' : A.comp B = Z) (hZ : ∀ x, Q (Z.obj x)), (coF A Q hA).comp B = coF Z Q hZ := fun _ e' _ => by subst e'; rfl
  exact k _ e fun x => hB' _ (hA' x)

private theorem p1a {C : SmallCat} {X Y : GrpdPrestack C} (F : GrpdPrestackMor X Y) :
    ∃ (I : GrpdPrestack C) (E : GrpdPrestackMor X I) (M : GrpdPrestackMor I Y),
      IsPrestackZeroConn E ∧ IsPrestackNegOneTrunc M ∧ M.comp E = F := by
  let I : GrpdPrestack C := ⟨fun U => sG (Y.sec U) (iP F U), fun f => sF (Y.res f) _ _ (iR F f),
    fun U => sId (Y.res_id U) _ _, fun g f => sCp (Y.res_comp g f) _ _ _ _ _ _⟩
  let E : GrpdPrestackMor X I := ⟨fun U => coF (F.app U) (iP F U) fun x => ⟨x, rfl⟩,
    fun f => cNt (F.app _) (X.res f) (F.app _) (Y.res f) (F.nat f) _ _ _ _ (iR F f)⟩
  let M : GrpdPrestackMor I Y := ⟨fun _ => ⟨Subtype.val, id, fun _ => rfl, fun _ _ => rfl⟩, fun _ => rfl⟩
  exact ⟨I, E, M, fun _ b => by obtain ⟨⟨_, x, rfl⟩, rfl⟩ := Quot.exists_rep b; exact ⟨Quot.mk _ x, rfl⟩,
    fun _ => ⟨(p0i _).2 fun _ _ h => h, fun _ => ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩⟩, by cases F; rfl⟩

private theorem p2 {C : SmallCat} {X Y : GrpdPrestack C} (F : GrpdPrestackMor X Y) :
    (∀ (Z : GrpdPrestack C) (J : GrpdPrestackMor Z Y) (U : C.Obj),
      IsGrpdPiMono (twoFiberProj2 (F.app U) (J.app U))) ↔ IsPrestackNegOneTrunc F := by
  refine ⟨fun h U => ?_, fun hT Z J U => let h := p2t (J.app U) (hT U); ⟨h.1, fun x => (h.2 x).1⟩⟩
  let idY : GrpdPrestackMor Y Y := ⟨fun V => GrpdFun.id (Y.sec V), fun _ => rfl⟩
  have h1 := h Y idY U
  have h2 := h X F U
  refine ⟨(p0i _).2 fun x y ⟨φ⟩ => ?_, fun x => ⟨fun a a' ha => ?_, fun φ => ?_⟩⟩
  · obtain ⟨m⟩ := (p0i _).1 h1.1
      (⟨x, (F.app U).obj x, (Y.sec U).id _⟩ : TwoFiberObj (F.app U) (idY.app U))
      (⟨y, (F.app U).obj y, (Y.sec U).id _⟩ : TwoFiberObj (F.app U) (idY.app U)) ⟨φ⟩
    exact ⟨m.fst⟩
  · let p : TwoFiberObj (F.app U) (idY.app U) := ⟨x, (F.app U).obj x, (Y.sec U).id _⟩
    have hc : ∀ u : (X.sec U).Hom x x, (Y.sec U).comp ((F.app U).map u) ((Y.sec U).id _) = (Y.sec U).comp ((Y.sec U).id _) ((F.app U).map u) :=
      fun _ => by rw [(Y.sec U).comp_id, (Y.sec U).id_comp]
    exact congrArg TwoFiberHom.fst ((h1.2 p) (a₁ := ⟨a, (F.app U).map a, hc a⟩) (a₂ := ⟨a', (F.app U).map a', hc a'⟩) ha)
  · obtain ⟨m⟩ := (p0i _).1 h2.1 (⟨x, x, φ⟩ : TwoFiberObj (F.app U) (F.app U)) ⟨x, x, (Y.sec U).id _⟩ ⟨(X.sec U).id x⟩
    refine ⟨(X.sec U).comp ((X.sec U).inv m.snd) m.fst, ?_⟩
    have hc : (Y.sec U).comp ((F.app U).map m.snd) φ = (F.app U).map m.fst := by
      have := m.comm; rwa [(Y.sec U).id_comp] at this
    show (F.app U).map ((X.sec U).comp ((X.sec U).inv m.snd) m.fst) = φ
    rw [(F.app U).map_comp, ← hc, ← (Y.sec U).assoc, ← (F.app U).map_comp, (X.sec U).inv_comp, (F.app U).map_id, (Y.sec U).id_comp]

private def bZ2 : Grpd :=
  ⟨Unit, fun _ _ => Bool, fun _ => false, fun g f => cond g (!f) f, id,
    fun f => by cases f <;> rfl, fun f => by cases f <;> rfl,
    fun h g f => by cases h <;> cases g <;> cases f <;> rfl,
    fun f => by cases f <;> rfl, fun f => by cases f <;> rfl⟩

private def uG : Grpd := ⟨Unit, fun _ _ => Unit, fun _ => (), fun _ _ => (), id, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem p3 (C : SmallCat) (hC : Nonempty C.Obj) :
    ∃ (X Y : GrpdPrestack C) (i : GrpdPrestackMor X Y),
      IsPrestackZeroConn i ∧ IsPrestackPiMono i ∧ ¬ IsPrestackEquiv i ∧ ¬ IsPrestackNegOneTrunc i ∧
      ∃ U : C.Obj, ¬ IsGrpdPiMono (twoFiberProj2 (i.app U) (i.app U)) := by
  obtain ⟨U⟩ := hC
  let cU' : GrpdPrestack C := ⟨fun _ => uG, fun _ => GrpdFun.id _, fun _ => rfl, fun _ _ => rfl⟩
  let cB' : GrpdPrestack C := ⟨fun _ => bZ2, fun _ => GrpdFun.id _, fun _ => rfl, fun _ _ => rfl⟩
  let i : GrpdPrestackMor cU' cB' := ⟨fun _ => ⟨id, fun _ => false, fun _ => rfl, fun _ _ => rfl⟩, fun _ => rfl⟩
  refine ⟨cU', cB', i, fun _ b => by obtain ⟨_, rfl⟩ := Quot.exists_rep b; exact ⟨Quot.mk _ (), rfl⟩,
    fun _ => ⟨fun a b _ => by obtain ⟨_, rfl⟩ := Quot.exists_rep a; obtain ⟨_, rfl⟩ := Quot.exists_rep b; rfl, fun _ _ _ _ => rfl⟩,
    fun h => let ⟨_, ha⟩ := ((h U).2 ()).2 true; Bool.false_ne_true ha,
    fun h => let ⟨_, ha⟩ := ((h U).2 ()).2 true; Bool.false_ne_true ha,
    U, fun h => let ⟨m⟩ := (p0i _).1 h.1 (⟨(), (), false⟩ : TwoFiberObj (i.app U) (i.app U)) ⟨(), (), true⟩ ⟨()⟩; Bool.false_ne_true m.comm⟩

/-! ## Chain complexes -/

instance abACG (A : AbGroup) : AddCommGroup A.G :=
  { @AddGroup.ofLeftAxioms A.G ⟨A.add⟩ ⟨A.neg⟩ ⟨A.zero⟩ A.add_assoc A.zero_add A.add_left_neg with add_comm := A.add_comm }

@[simp] private theorem abA (A : AbGroup) (a b : A.G) : A.add a b = a + b := rfl
@[simp] private theorem abN (A : AbGroup) (a : A.G) : A.neg a = -a := rfl
@[simp] private theorem ab0 (A : AbGroup) : A.zero = 0 := rfl
@[simp] private theorem h0 {A B : AbGroup} (h : AbHom A B) : h.toFun 0 = 0 := h.map_zero
@[simp] private theorem ha {A B : AbGroup} (h : AbHom A B) (x y : A.G) : h.toFun (x + y) = h.toFun x + h.toFun y := h.map_add x y
@[simp] private theorem hn {A B : AbGroup} (h : AbHom A B) (x : A.G) : h.toFun (-x) = -h.toFun x :=
  eq_neg_of_add_eq_zero_left (by rw [← ha, neg_add_cancel, h0])
@[simp] private theorem za (D : ChainCpx) (n : Nat) (x : (zeroChainCpx.obj n).G) : ((zeroToChainMap D).map n).toFun x = 0 := rfl
@[simp] private theorem zaU (D : ChainCpx) (n : Nat) : ((zeroToChainMap D).map n).toFun PUnit.unit = 0 := rfl

private theorem hEq {C : ChainCpx} {n : Nat} (a b : Cycle C n) :
    (Quot.mk _ a : Homology C n) = Quot.mk _ b ↔ ∃ z, (C.d n).toFun z = a.1 + -b.1 := by
  refine ⟨fun h => ?_, fun h => Quot.sound h⟩
  let P : Homology C n → Prop := Quot.lift (fun b' => ∃ z, (C.d n).toFun z = a.1 + -b'.1) fun _ _ ⟨w, hw⟩ =>
    propext ⟨fun ⟨z, hz⟩ => ⟨z + w, by simp only [abA, abN] at hw; rw [ha, hz, hw]; abel⟩,
      fun ⟨z, hz⟩ => ⟨z + -w, by simp only [abA, abN] at hw; rw [ha, hn, hz, hw]; abel⟩⟩
  exact cast (congrArg P h) (show P (Quot.mk _ a) from ⟨0, by show (C.d n).toFun 0 = _; rw [h0, add_neg_cancel]⟩)

private theorem c0 (C : ChainCpx) (n : Nat) : IsCycle C n 0 := by cases n with | zero => trivial | succ m => exact h0 (C.d m)
private theorem cU (n : Nat) : IsCycle zeroChainCpx n PUnit.unit := by cases n <;> trivial
private theorem cSub (C : ChainCpx) (n : Nat) (a b : (C.obj n).G) (ha' : IsCycle C n a) (hb' : IsCycle C n b) :
    IsCycle C n (a + -b) := by
  cases n with
  | zero => trivial
  | succ m => show (C.d m).toFun (a + -b) = 0; rw [ha, hn, show (C.d m).toFun a = 0 from ha', show (C.d m).toFun b = 0 from hb', neg_zero, add_zero]

private theorem hZSub (n : Nat) : Subsingleton (Homology zeroChainCpx n) :=
  ⟨fun x y => by obtain ⟨_, rfl⟩ := Quot.exists_rep x; obtain ⟨_, rfl⟩ := Quot.exists_rep y; exact congrArg (Quot.mk _) (Subtype.ext (Subsingleton.elim (α := PUnit.{1}) _ _))⟩

section PB
variable {C D E : ChainCpx} (f : ChainMap C D) (g : ChainMap E D)

private def pf : (n : Nat) → ((HomotopyPullback f g).obj n).G → (C.obj n).G | 0, t => t.1.1 | _+1, t => t.1
private def ps : (n : Nat) → ((HomotopyPullback f g).obj n).G → (E.obj n).G | 0, t => t.1.2.1 | _+1, t => t.2.1
private def pt : (n : Nat) → ((HomotopyPullback f g).obj n).G → (D.obj (n+1)).G | 0, t => t.1.2.2 | _+1, t => t.2.2

@[simp] private theorem pfS (n) (z : ((HomotopyPullback f g).obj (n+1)).G) : pf f g (n+1) z = z.1 := rfl
@[simp] private theorem psS (n) (z : ((HomotopyPullback f g).obj (n+1)).G) : ps f g (n+1) z = z.2.1 := rfl
@[simp] private theorem ptS (n) (z : ((HomotopyPullback f g).obj (n+1)).G) : pt f g (n+1) z = z.2.2 := rfl
@[simp] private theorem pfA (n) (a b : ((HomotopyPullback f g).obj n).G) : pf f g n (a + b) = pf f g n a + pf f g n b := by cases n <;> rfl
@[simp] private theorem psA (n) (a b : ((HomotopyPullback f g).obj n).G) : ps f g n (a + b) = ps f g n a + ps f g n b := by cases n <;> rfl
@[simp] private theorem ptA (n) (a b : ((HomotopyPullback f g).obj n).G) : pt f g n (a + b) = pt f g n a + pt f g n b := by cases n <;> rfl
@[simp] private theorem pfN (n) (a : ((HomotopyPullback f g).obj n).G) : pf f g n (-a) = -pf f g n a := by cases n <;> rfl
@[simp] private theorem psN (n) (a : ((HomotopyPullback f g).obj n).G) : ps f g n (-a) = -ps f g n a := by cases n <;> rfl
@[simp] private theorem ptN (n) (a : ((HomotopyPullback f g).obj n).G) : pt f g n (-a) = -pt f g n a := by cases n <;> rfl
@[simp] private theorem pf0 (n) : pf f g n 0 = 0 := by cases n <;> rfl
@[simp] private theorem ps0 (n) : ps f g n 0 = 0 := by cases n <;> rfl
@[simp] private theorem pt0 (n) : pt f g n 0 = 0 := by cases n <;> rfl
@[simp] private theorem pf0' (n) : pf f g n ((HomotopyPullback f g).obj n).zero = 0 := by cases n <;> rfl
@[simp] private theorem ps0' (n) : ps f g n ((HomotopyPullback f g).obj n).zero = 0 := by cases n <;> rfl
@[simp] private theorem pt0' (n) : pt f g n ((HomotopyPullback f g).obj n).zero = 0 := by cases n <;> rfl
@[simp] private theorem pfN0 (n) : pf f g n (-0) = 0 := by rw [pfN, pf0, neg_zero]
@[simp] private theorem ptN0 (n) : pt f g n (-0) = 0 := by rw [ptN, pt0, neg_zero]
@[simp] private theorem pfD (n) (z : ((HomotopyPullback f g).obj (n+1)).G) : pf f g n (((HomotopyPullback f g).d n).toFun z) = (C.d n).toFun (pf f g (n+1) z) := by cases n <;> rfl
@[simp] private theorem psD (n) (z : ((HomotopyPullback f g).obj (n+1)).G) : ps f g n (((HomotopyPullback f g).d n).toFun z) = (E.d n).toFun (ps f g (n+1) z) := by cases n <;> rfl
@[simp] private theorem ptD (n) (z : ((HomotopyPullback f g).obj (n+1)).G) : pt f g n (((HomotopyPullback f g).d n).toFun z) =
    (f.map (n+1)).toFun (pf f g (n+1) z) + -(g.map (n+1)).toFun (ps f g (n+1) z) + -(D.d (n+1)).toFun (pt f g (n+1) z) := by cases n <;> rfl

private theorem pext (n) (a b : ((HomotopyPullback f g).obj n).G) (h1 : pf f g n a = pf f g n b) (h2 : ps f g n a = ps f g n b) (h3 : pt f g n a = pt f g n b) : a = b := by
  cases n with | zero => exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3)) | succ _ => exact Prod.ext h1 (Prod.ext h2 h3)

private theorem pCyc (n) (t : ((HomotopyPullback f g).obj n).G) :
    IsCycle (HomotopyPullback f g) n t ↔ IsCycle C n (pf f g n t) ∧ IsCycle E n (ps f g n t) ∧
      (f.map n).toFun (pf f g n t) + -(g.map n).toFun (ps f g n t) = (D.d n).toFun (pt f g n t) := by
  cases n with
  | zero => exact ⟨fun _ => ⟨trivial, trivial, t.2⟩, fun _ => trivial⟩
  | succ m =>
    refine ⟨fun h => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩
    · have h' : ((HomotopyPullback f g).d m).toFun t = 0 := h
      exact ⟨show (C.d m).toFun _ = 0 by simpa using congrArg (pf f g m) h',
        show (E.d m).toFun _ = 0 by simpa using congrArg (ps f g m) h',
        add_neg_eq_zero.1 (by simpa using congrArg (pt f g m) h')⟩
    · exact pext f g m _ _ (by rw [pfD, pf0']; exact h1) (by rw [psD, ps0']; exact h2) (by rw [ptD, pt0']; exact add_neg_eq_zero.2 h3)

private def pmk : (n : Nat) → (c : (C.obj n).G) → (e : (E.obj n).G) → (y : (D.obj (n+1)).G) →
    (f.map n).toFun c + -(g.map n).toFun e = (D.d n).toFun y → ((HomotopyPullback f g).obj n).G
  | 0, c, e, y, h => ⟨(c, e, y), h⟩ | _+1, c, e, y, _ => (c, e, y)

private theorem exC (n) (c e y) (hc : IsCycle C n c) (he : IsCycle E n e) (h : (f.map n).toFun c + -(g.map n).toFun e = (D.d n).toFun y) :
    ∃ t : Cycle (HomotopyPullback f g) n, pf f g n t.1 = c ∧ ps f g n t.1 = e ∧ pt f g n t.1 = y := by
  have p1 : pf f g n (pmk f g n c e y h) = c := by cases n <;> rfl
  have p2' : ps f g n (pmk f g n c e y h) = e := by cases n <;> rfl
  have p3' : pt f g n (pmk f g n c e y h) = y := by cases n <;> rfl
  exact ⟨⟨pmk f g n c e y h, (pCyc f g n _).2 ⟨by rw [p1]; exact hc, by rw [p2']; exact he, by rw [p1, p2', p3']; exact h⟩⟩, p1, p2', p3'⟩

private def p3t (n : Nat) (c : (C.obj (n+1)).G) (e : (E.obj (n+1)).G) (y : (D.obj (n+2)).G) : ((HomotopyPullback f g).obj (n+1)).G := (c, e, y)
@[simp] private theorem p3f (n c e y) : pf f g (n+1) (p3t f g n c e y) = c := rfl
@[simp] private theorem p3s (n c e y) : ps f g (n+1) (p3t f g n c e y) = e := rfl
@[simp] private theorem p3y (n c e y) : pt f g (n+1) (p3t f g n c e y) = y := rfl
end PB

private theorem cMk {C D : ChainCpx} (f : ChainMap C D) (n : Nat) (w : Cycle D (n+1)) :
    ∃ s : Cycle (HomotopyPullback f (zeroToChainMap D)) n, connectingMap f n (Quot.mk _ w) = Quot.mk _ s ∧
      pf f (zeroToChainMap D) n s.1 = 0 ∧ pt f (zeroToChainMap D) n s.1 = w.1 := by
  obtain ⟨_, _⟩ := w; cases n <;> exact ⟨_, rfl, rfl, rfl⟩

private theorem fBd {C D : ChainCpx} (f : ChainMap C D) (hi : ∀ n, Function.Injective (homologyMap f n))
    (n : Nat) (t : Cycle (HomotopyPullback f (zeroToChainMap D)) n) : ∃ c', (C.d n).toFun c' = pf f (zeroToChainMap D) n t.1 := by
  obtain ⟨hc, -, h⟩ := (pCyc f (zeroToChainMap D) n t.1).1 t.2; simp at h
  have key : (Quot.mk _ ⟨_, hc⟩ : Homology C n) = Quot.mk _ ⟨0, c0 C n⟩ :=
    hi n ((hEq (C := D) _ _).2 ⟨pt f (zeroToChainMap D) n t.1, by simpa using h.symm⟩)
  obtain ⟨c', hc'⟩ := (hEq _ _).1 key; exact ⟨c', by simpa using hc'⟩

private theorem fYc {C D : ChainCpx} (f : ChainMap C D) (n : Nat) (t : Cycle (HomotopyPullback f (zeroToChainMap D)) n) (c')
    (hc' : (C.d n).toFun c' = pf f (zeroToChainMap D) n t.1) : IsCycle D (n+1) (pt f (zeroToChainMap D) n t.1 + -(f.map (n+1)).toFun c') := by
  obtain ⟨-, -, h⟩ := (pCyc f (zeroToChainMap D) n t.1).1 t.2; simp at h
  show (D.d n).toFun _ = 0; rw [ha, hn, f.comm n c', hc', h, add_neg_cancel]

private theorem l4a {C D : ChainCpx} (f : ChainMap C D) : IsChainPiMono f ↔ ∀ n, Function.Surjective (connectingMap f n) := by
  refine ⟨fun hi n X => ?_, fun hs n X Y hXY => ?_⟩
  · obtain ⟨t, rfl⟩ := Quot.exists_rep X
    obtain ⟨c', hc'⟩ := fBd f hi n t
    obtain ⟨s, hs, hs1, hs3⟩ := cMk f n ⟨_, fYc f n t c' hc'⟩
    refine ⟨Quot.mk _ ⟨_, fYc f n t c' hc'⟩, hs ▸ (hEq (C := HomotopyPullback f (zeroToChainMap D)) _ _).2
      ⟨p3t f (zeroToChainMap D) n (-c') 0 0, pext f (zeroToChainMap D) n _ _
        (by rw [pfD, p3f, pfA, pfN, hs1, hn, hc', zero_add]) rfl
        (by rw [ptD, p3f, p3s, p3y, ptA, ptN, hs3, za, hn, h0, neg_zero, add_zero, add_zero]; dsimp only; abel)⟩⟩
  · obtain ⟨a, rfl⟩ := Quot.exists_rep X; obtain ⟨b, rfl⟩ := Quot.exists_rep Y
    obtain ⟨y, hy⟩ := (hEq (C := D) _ _).1 hXY; dsimp at hy
    obtain ⟨t, ht1, -, -⟩ := exC f (zeroToChainMap D) n (a.1 + -b.1) PUnit.unit y (cSub _ _ _ _ a.2 b.2) (cU n) (by simp [hy.symm])
    obtain ⟨W, hW⟩ := hs n (Quot.mk _ t); obtain ⟨w, rfl⟩ := Quot.exists_rep W
    obtain ⟨s, hsm, hs1, -⟩ := cMk f n w; rw [hsm] at hW
    obtain ⟨z, hz⟩ := (hEq (C := HomotopyPullback f (zeroToChainMap D)) _ _).1 hW
    have e1 := congrArg (pf f (zeroToChainMap D) n) hz; simp [hs1, ht1] at e1
    exact (hEq (C := C) _ _).2 ⟨-z.1, by rw [hn, e1]; abel⟩

private theorem l4bt {C D : ChainCpx} (f : ChainMap C D) (hT : IsChainNegOneTrunc f) (n : Nat) :
    Subsingleton (Homology (HomotopyFiber f) n) := by
  have hi : ∀ n, Function.Injective (homologyMap f n) := fun | 0 => hT.1 | m+1 => (hT.2 m).1
  have k : ∀ t : Cycle (HomotopyPullback f (zeroToChainMap D)) n,
      (Quot.mk _ t : Homology (HomotopyPullback f (zeroToChainMap D)) n) = Quot.mk _ ⟨0, c0 _ n⟩ := fun t => by
    obtain ⟨c', hc'⟩ := fBd f hi n t
    obtain ⟨X, hX⟩ := (hT.2 n).2 (Quot.mk _ ⟨_, fYc f n t c' hc'⟩)
    obtain ⟨c'', rfl⟩ := Quot.exists_rep X
    obtain ⟨w, hw⟩ := (hEq (C := D) _ _).1 hX; dsimp at hw
    exact (hEq (C := HomotopyPullback f (zeroToChainMap D)) _ _).2 ⟨p3t f (zeroToChainMap D) n (c' + c''.1) 0 w,
      pext f (zeroToChainMap D) n _ _
        (by rw [pfD, p3f, ha, hc', show (C.d n).toFun c''.1 = 0 from c''.2, pfA, pfN, pf0, neg_zero, add_zero]) rfl
        (by rw [ptD, p3f, p3s, p3y, za, ha, hw, ptA, ptN, pt0, neg_zero, add_zero]; abel)⟩
  show Subsingleton (Homology (HomotopyPullback f (zeroToChainMap D)) n)
  exact ⟨fun x y => by obtain ⟨a, rfl⟩ := Quot.exists_rep x; obtain ⟨b, rfl⟩ := Quot.exists_rep y; rw [k a, k b]⟩

private theorem l4bf {C D : ChainCpx} (f : ChainMap C D) (hS : ∀ n, Subsingleton (Homology (HomotopyFiber f) n)) :
    IsChainNegOneTrunc f := by
  have hi : ∀ n, Function.Injective (homologyMap f n) := fun n X Y hXY => by
    obtain ⟨a, rfl⟩ := Quot.exists_rep X; obtain ⟨b, rfl⟩ := Quot.exists_rep Y
    obtain ⟨y, hy⟩ := (hEq (C := D) _ _).1 hXY; dsimp at hy
    obtain ⟨t, ht1, -, -⟩ := exC f (zeroToChainMap D) n (a.1 + -b.1) PUnit.unit y (cSub _ _ _ _ a.2 b.2) (cU n) (by simp [hy.symm])
    have h0 : (Quot.mk _ t : Homology (HomotopyPullback f (zeroToChainMap D)) n) = Quot.mk _ ⟨0, c0 _ n⟩ := @Subsingleton.elim _ (hS n) _ _
    obtain ⟨z, hz⟩ := (hEq (C := HomotopyPullback f (zeroToChainMap D)) _ _).1 h0
    exact (hEq (C := C) _ _).2 ⟨z.1, by have e1 := congrArg (pf f (zeroToChainMap D) n) hz; dsimp at e1; rw [pfD, pfA, pfN, pf0, neg_zero, add_zero, ht1] at e1; exact e1⟩
  refine ⟨hi 0, fun n => ⟨hi (n+1), fun Y => ?_⟩⟩
  obtain ⟨y, rfl⟩ := Quot.exists_rep Y
  obtain ⟨t, ht1, -, ht3⟩ := exC f (zeroToChainMap D) n 0 PUnit.unit y.1 (c0 _ n) (cU n) (by simp [show (D.d n).toFun y.1 = 0 from y.2])
  have h0 : (Quot.mk _ t : Homology (HomotopyPullback f (zeroToChainMap D)) n) = Quot.mk _ ⟨0, c0 _ n⟩ := @Subsingleton.elim _ (hS n) _ _
  obtain ⟨z, hz⟩ := (hEq (C := HomotopyPullback f (zeroToChainMap D)) _ _).1 h0
  have e1 := congrArg (pf f (zeroToChainMap D) n) hz; dsimp at e1; rw [pfD, pfA, pfN, pf0, neg_zero, add_zero, ht1] at e1
  have e3 := congrArg (pt f (zeroToChainMap D) n) hz; dsimp at e3; rw [ptD, ptA, ptN, pt0, neg_zero, add_zero, ht3, za] at e3
  simp only [pfS, ptS, neg_zero, add_zero] at e3
  exact ⟨Quot.mk _ ⟨z.1, e1⟩, (hEq (C := D) _ _).2 ⟨z.2.2, by dsimp; rw [← e3]; abel⟩⟩

private theorem l4cf {C D : ChainCpx} (f : ChainMap C D) (hT : IsChainNegOneTrunc f) (E : ChainCpx) (g : ChainMap E D) :
    IsChainPiMono (homotopyPullbackProj2 f g) := fun n X Y hXY => by
  obtain ⟨a, rfl⟩ := Quot.exists_rep X; obtain ⟨b, rfl⟩ := Quot.exists_rep Y
  obtain ⟨z, hz⟩ := (hEq (C := E) _ _).1 hXY
  have hz' : (E.d n).toFun z = ps f g n a.1 + -ps f g n b.1 := by cases n <;> exact hz
  obtain ⟨ha1, -, ha3⟩ := (pCyc f g n a.1).1 a.2; obtain ⟨hb1, -, hb3⟩ := (pCyc f g n b.1).1 b.2
  obtain ⟨s, hs1, -, hs3⟩ := exC f (zeroToChainMap D) n (pf f g n a.1 + -pf f g n b.1) PUnit.unit
    (pt f g n a.1 + -pt f g n b.1 + (g.map (n+1)).toFun z) (cSub _ _ _ _ ha1 hb1) (cU n)
    (by simp [← ha3, ← hb3, g.comm n z, hz']; abel)
  have h0 : (Quot.mk _ s : Homology (HomotopyPullback f (zeroToChainMap D)) n) = Quot.mk _ ⟨0, c0 _ n⟩ := @Subsingleton.elim _ (l4bt f hT n) _ _
  obtain ⟨Z, hZ⟩ := (hEq (C := HomotopyPullback f (zeroToChainMap D)) _ _).1 h0
  have e1 := congrArg (pf f (zeroToChainMap D) n) hZ; dsimp at e1; rw [pfD, pfA, pfN, pf0, neg_zero, add_zero, hs1] at e1
  have e3 := congrArg (pt f (zeroToChainMap D) n) hZ; dsimp at e3; rw [ptD, ptA, ptN, pt0, neg_zero, add_zero, hs3, za] at e3
  simp only [pfS, ptS, neg_zero, add_zero] at e3
  exact (hEq (C := HomotopyPullback f g) _ _).2 ⟨p3t f g n Z.1 z Z.2.2, pext f g n _ _
    (by rw [pfD, p3f, pfA, pfN]; exact e1) (by rw [psD, p3s, psA, psN]; exact hz')
    (by rw [ptD, p3f, p3s, p3y, ptA, ptN]
        calc (f.map (n+1)).toFun Z.1 + -(g.map (n+1)).toFun z + -(D.d (n+1)).toFun Z.2.2
            = ((f.map (n+1)).toFun Z.1 + -(D.d (n+1)).toFun Z.2.2) + -(g.map (n+1)).toFun z := by abel
          _ = pt f g n a.1 + -pt f g n b.1 := by rw [e3]; abel)⟩

private def bC : ChainCpx :=
  ⟨fun _ => ⟨Bool, false, fun a b => cond a (!b) b, id,
      fun a b c => by cases a <;> cases b <;> cases c <;> rfl, fun a => by cases a <;> rfl,
      fun a => by cases a <;> rfl, fun a b => by cases a <;> cases b <;> rfl⟩,
    fun _ => ⟨fun _ => false, rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩

private theorem p5 (m : Nat) : ∃ D : ChainCpx, IsChainPiMono (zeroToChainMap D) ∧ ¬ IsChainNegOneTrunc (zeroToChainMap D) ∧
    ¬ Subsingleton (Homology (HomotopyFiber (zeroToChainMap D)) m) ∧
    ¬ IsChainPiMono (homotopyPullbackProj2 (zeroToChainMap D) (zeroToChainMap D)) := by
  have hns : ¬ Subsingleton (Homology (HomotopyFiber (zeroToChainMap bC)) m) := fun hS => by
    obtain ⟨t, -, -, ht3⟩ := exC (zeroToChainMap bC) (zeroToChainMap bC) m PUnit.unit PUnit.unit true (cU m) (cU m) rfl
    have h0 : (Quot.mk _ t : Homology (HomotopyPullback (zeroToChainMap bC) (zeroToChainMap bC)) m) = Quot.mk _ ⟨0, c0 _ m⟩ := @Subsingleton.elim _ hS _ _
    obtain ⟨z, hz⟩ := (hEq (C := HomotopyPullback (zeroToChainMap bC) (zeroToChainMap bC)) _ _).1 h0
    have e3 := congrArg (pt (zeroToChainMap bC) (zeroToChainMap bC) m) hz; dsimp at e3
    rw [ptD, ptA, ptN, pt0, neg_zero, add_zero, ht3, za, za, neg_zero, add_zero] at e3
    exact Bool.false_ne_true (by rw [zero_add] at e3; exact e3)
  exact ⟨bC, fun n _ _ _ => @Subsingleton.elim _ (hZSub n) _ _, fun h => hns (l4bt _ h m), hns,
    fun h => hns ⟨fun _ _ => h m (@Subsingleton.elim _ (hZSub m) _ _)⟩⟩

end OMA.P51649

open OMA.P51649 in
theorem OMA.solution : type_of% @OMA.S_mo_51649.main :=
  ⟨fun _ _ _ F => ⟨p1a F, ⟨fun ⟨h0, h1⟩ U => ⟨⟨(h1 U).1, h0 U⟩, (h1 U).2⟩, fun h => ⟨fun U => (h U).1.2, fun U => ⟨(h U).1.1, (h U).2⟩⟩⟩,
      fun hF _ J U => p2t (J.app U) (hF U)⟩,
    fun _ _ _ F => p2 F, p3,
    fun _ _ f => ⟨l4a f, ⟨l4bt f, l4bf f⟩, ⟨fun h => l4bf f fun n => ⟨fun _ _ => h zeroChainCpx (zeroToChainMap _) n (@Subsingleton.elim _ (hZSub n) _ _)⟩,
      fun h E g => l4cf f h E g⟩⟩,
    p5⟩
