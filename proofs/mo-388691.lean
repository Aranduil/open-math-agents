import OMAStatements.S_mo_388691
import Mathlib
-- Credit: @pankajarm

namespace OMA.P388691
open OMA.S_mo_388691

theorem hom_ext {S : Pomonoid} {X Y : PoAct S} {f g : PoActHom X Y}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; exact funext h

theorem appEq {S : Pomonoid} {X Y : PoAct S} {f g : PoActHom X Y} (h : f = g) (x) :
    f.toFun x = g.toFun x := h ▸ rfl

theorem inj {S : Pomonoid} {X Y : PoAct S} (i : PoActIso X Y) : Function.Injective i.hom.toFun :=
  Function.LeftInverse.injective (g := i.inv.toFun) (appEq i.inv_hom)

structure MData (S T : Pomonoid) extends MoritaIdempotent S where
  φ : T.Carrier → S.Carrier
  ψ : S.Carrier → T.Carrier
  φ_one : φ T.one = e
  φ_mul : ∀ a b, φ (T.mul a b) = S.mul (φ a) (φ b)
  φ_le : ∀ {a b}, T.le a b → S.le (φ a) (φ b)
  ψ_le : ∀ {a b}, S.le a b → T.le (ψ a) (ψ b)
  φψ : ∀ s, φ (ψ s) = S.mul (S.mul e s) e
  ψφ : ∀ t, ψ (φ t) = t

variable {S T : Pomonoid} (D : MData S T)

theorem idem' (x) : S.mul D.e (S.mul D.e x) = S.mul D.e x := by
  rw [← S.mul_assoc, D.idem]

theorem full' (x) : S.mul D.u (S.mul D.e (S.mul D.v x)) = x := by
  rw [← S.mul_assoc, ← S.mul_assoc, D.full, S.one_mul]

theorem full'' : S.mul D.u (S.mul D.e D.v) = S.one := (S.mul_assoc _ _ _).symm.trans D.full

theorem φeq (t) : D.φ t = S.mul (S.mul D.e (D.φ t)) D.e := by
  rw [← D.φψ, D.ψφ]

theorem φe (t) : S.mul (D.φ t) D.e = D.φ t := by
  rw [φeq D t, S.mul_assoc _ D.e, D.idem]

theorem eφ (t) : S.mul D.e (D.φ t) = D.φ t := by
  rw [φeq D t, S.mul_assoc, idem']

theorem φe' (t x) : S.mul (D.φ t) (S.mul D.e x) = S.mul (D.φ t) x := by
  rw [← S.mul_assoc, φe]

theorem eφ' (t x) : S.mul D.e (S.mul (D.φ t) x) = S.mul (D.φ t) x := by
  rw [← S.mul_assoc, eφ]

theorem ψeq {a t} (h : S.mul (S.mul D.e a) D.e = D.φ t) : D.ψ a = t :=
  Function.LeftInverse.injective D.ψφ ((D.φψ a).trans h)

theorem ψ_e : D.ψ D.e = T.one := ψeq D (by simp only [D.φ_one, D.idem])

theorem key_unit2 (a) : S.mul a D.e =
    S.mul (S.mul D.u D.e) (D.φ (D.ψ (S.mul D.v a))) := by
  simp only [D.φψ, S.mul_assoc, idem', full']

def Fobj (X : PoAct S) : PoAct T :=
  ⟨{x : X.Carrier // X.act x D.e = x}, fun a b => X.le a.1 b.1,
    fun a t => ⟨X.act a.1 (D.φ t), by rw [X.act_mul, φe]⟩,
    fun _ => X.le_refl _, X.le_trans, fun h1 h2 => Subtype.ext (X.le_antisymm h1 h2),
    fun a => Subtype.ext ((congrArg _ D.φ_one).trans a.2),
    fun _ _ _ => Subtype.ext (by simp only [X.act_mul, D.φ_mul]),
    fun h1 h2 => X.act_le h1 (D.φ_le h2)⟩

def Fmap {X Y : PoAct S} (g : PoActHom X Y) : PoActHom (Fobj D X) (Fobj D Y) :=
  ⟨fun x => ⟨g.toFun x.1, by rw [← g.map_act, x.2]⟩, g.map_le, fun x _ => Subtype.ext (g.map_act x.1 _)⟩

structure GElt (Y : PoAct T) where
  f : S.Carrier → Y.Carrier
  mono : ∀ {a b}, S.le a b → Y.le (f a) (f b)
  equiv : ∀ a t, f (S.mul a (D.φ t)) = Y.act (f a) t

theorem GElt.inv {D : MData S T} {Y : PoAct T} (x : GElt D Y) (a) : x.f (S.mul a D.e) = x.f a := by
  rw [← D.φ_one, x.equiv, Y.act_one]

theorem GElt.ext' {Y : PoAct T} {x y : GElt D Y} (h : ∀ a, x.f a = y.f a) : x = y := by
  cases x; cases y; congr; exact funext h

def Gobj (Y : PoAct T) : PoAct S :=
  ⟨GElt D Y, fun x y => ∀ a, Y.le (x.f a) (y.f a),
    fun x s => ⟨fun a => x.f (S.mul s a), fun h => x.mono (S.mul_le_mul (S.le_refl s) h),
      fun a t => by rw [← S.mul_assoc, x.equiv]⟩,
    fun _ _ => Y.le_refl _, fun h1 h2 a => Y.le_trans (h1 a) (h2 a),
    fun h1 h2 => GElt.ext' D fun a => Y.le_antisymm (h1 a) (h2 a),
    fun x => GElt.ext' D fun a => congrArg x.f (S.one_mul a),
    fun x _ _ => GElt.ext' D fun _ => congrArg x.f (S.mul_assoc _ _ _).symm,
    fun h1 h2 a => Y.le_trans (h1 _) (GElt.mono _ (S.mul_le_mul h2 (S.le_refl a)))⟩

def Gmap {X Y : PoAct T} (g : PoActHom X Y) : PoActHom (Gobj D X) (Gobj D Y) :=
  ⟨fun x => ⟨fun a => g.toFun (x.f a), fun h => g.map_le (x.mono h),
      fun a t => by rw [x.equiv, g.map_act]⟩, fun h a => g.map_le (h a), fun _ _ => rfl⟩

def unitHom (X : PoAct S) : PoActHom X (Gobj D (Fobj D X)) :=
  ⟨fun x => ⟨fun a => ⟨X.act x (S.mul a D.e), by rw [X.act_mul, S.mul_assoc, D.idem]⟩,
      fun h => X.act_le (X.le_refl x) (S.mul_le_mul h (S.le_refl D.e)),
      fun a t => Subtype.ext <|
        (congrArg (X.act x) (by simp only [S.mul_assoc, φe, eφ])).trans (X.act_mul _ _ _).symm⟩,
    fun h _ => X.act_le h (S.le_refl _),
    fun _ _ => GElt.ext' D fun _ => Subtype.ext <|
      (X.act_mul _ _ _).trans (congrArg _ (S.mul_assoc _ _ _).symm)⟩

theorem key {X : PoAct S} (g : GElt D (Fobj D X)) (a) :
    (g.f a).1 = X.act (X.act (g.f (S.mul D.u D.e)).1 D.v) (S.mul a D.e) := by
  conv_lhs => rw [← g.inv, key_unit2 D, g.equiv]
  show X.act _ (D.φ _) = _
  rw [D.φψ, X.act_mul, S.mul_assoc, S.mul_assoc, ← X.act_mul, (g.f _).2]

def unitInv (X : PoAct S) : PoActHom (Gobj D (Fobj D X)) X :=
  ⟨fun g => X.act (g.f (S.mul D.u D.e)).1 D.v, fun h => X.act_le (h _) (S.le_refl _),
    fun g _ => (congrArg (X.act · D.v) (key D g _)).trans
      (by simp only [X.act_mul, S.mul_assoc, idem', full'', S.mul_one])⟩

def unitIso (X : PoAct S) : PoActIso X (Gobj D (Fobj D X)) :=
  ⟨unitHom D X, unitInv D X,
    hom_ext fun x => (X.act_mul _ _ _).trans
      ((congrArg (X.act x) (by rw [S.mul_assoc D.u, D.idem, D.full])).trans (X.act_one x)),
    hom_ext fun g => GElt.ext' D fun a => Subtype.ext (key D g a).symm⟩

def counitHom (Y : PoAct T) : PoActHom (Fobj D (Gobj D Y)) Y :=
  ⟨fun g => g.1.f D.e, fun h => h D.e,
    fun g _ => (congrArg g.1.f ((φe D _).trans (eφ D _).symm)).trans (g.1.equiv _ _)⟩

def counitInv (Y : PoAct T) : PoActHom Y (Fobj D (Gobj D Y)) :=
  ⟨fun y => ⟨⟨fun a => Y.act y (D.ψ a), fun h => Y.act_le (Y.le_refl y) (D.ψ_le h),
      fun a t => (congrArg _ (ψeq D (by simp only [D.φ_mul, D.φψ, S.mul_assoc, φe, eφ]))).trans
        (Y.act_mul _ _ _).symm⟩,
      GElt.ext' D fun a => congrArg _ (ψeq D (by simp only [D.φψ, S.mul_assoc, idem']))⟩,
    fun h _ => Y.act_le h (T.le_refl _),
    fun _ _ => Subtype.ext <| GElt.ext' D fun _ => (Y.act_mul _ _ _).trans
      (congrArg _ (ψeq D (by simp only [D.φ_mul, D.φψ, S.mul_assoc, φe', eφ'])).symm)⟩

def counitIso (Y : PoAct T) : PoActIso (Fobj D (Gobj D Y)) Y :=
  ⟨counitHom D Y, counitInv D Y,
    hom_ext fun g => Subtype.ext <| GElt.ext' D fun a => (g.1.equiv _ _).symm.trans <|
      (congrArg g.1.f ((eφ D _).trans (D.φψ a))).trans <|
      (g.1.inv _).trans (congrArg (GElt.f · a) g.2),
    hom_ext fun y => (congrArg _ (ψ_e D)).trans (Y.act_one y)⟩

def theEquiv : PoActEquiv S T :=
  ⟨⟨Fobj D, Fmap D, fun _ => rfl, fun _ _ => rfl⟩, ⟨Gobj D, Gmap D, fun _ => rfl, fun _ _ => rfl⟩,
    unitIso D, fun f => hom_ext fun x => GElt.ext' D fun _ => Subtype.ext (f.map_act x _).symm,
    counitIso D, fun _ => rfl⟩

def cornerData (S : Pomonoid) (m : MoritaIdempotent S) :
    MData S (cornerPomonoid S m.e m.idem) :=
  ⟨m, Subtype.val, fun s => ⟨S.mul (S.mul m.e s) m.e,
      by rw [← S.mul_assoc, ← S.mul_assoc, m.idem], by rw [S.mul_assoc _ m.e m.e, m.idem]⟩,
    rfl, fun _ _ => rfl, id, fun h => S.mul_le_mul (S.mul_le_mul (S.le_refl _) h) (S.le_refl _),
    fun _ => rfl, fun c => Subtype.ext ((congrArg (S.mul · m.e) c.2.1).trans c.2.2)⟩

def EndN : Pomonoid :=
  ⟨ℕ →o ℕ, .id, .comp, (· ≤ ·), fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, le_refl, le_trans,
    le_antisymm, fun h1 h2 => OrderHom.comp_mono h1 h2⟩

def endM : MoritaIdempotent EndN :=
  let u : ℕ →o ℕ := ⟨(· / 2), fun _ _ => Nat.div_le_div_right⟩
  let v : ℕ →o ℕ := ⟨(2 * ·), fun _ _ => Nat.mul_le_mul_left 2⟩
  have h : u.comp v = .id := by ext n; exact Nat.mul_div_right n two_pos
  ⟨v.comp u, u, v, congrArg (fun k : ℕ →o ℕ => v.comp (k.comp u)) h, congrArg (fun k : ℕ →o ℕ => k.comp k) h⟩

abbrev BP : Pomonoid :=
  ⟨Bool, true, (· && ·), (· = ·), Bool.true_and, Bool.and_true, Bool.and_assoc, fun _ => rfl,
    Eq.trans, fun h _ => h, congrArg₂ _⟩

abbrev CP : Pomonoid := cornerPomonoid BP false rfl

def oneC : PoAct CP :=
  ⟨Unit, fun _ _ => True, fun _ _ => (), fun _ => trivial, fun _ _ => trivial, fun _ _ => rfl,
    fun _ => rfl, fun _ _ _ => rfl, fun _ _ => trivial⟩

def ptC (Y : PoAct CP) (y : Y.Carrier) : PoActHom oneC Y :=
  ⟨fun _ => y, fun _ => Y.le_refl y, fun _ s => by
    rw [show s = CP.one from Subtype.ext s.2.1.symm, Y.act_one]⟩

def AB : PoAct BP :=
  ⟨Bool, BP.le, BP.mul, BP.le_refl, BP.le_trans, BP.le_antisymm, BP.mul_one, BP.mul_assoc,
    BP.mul_le_mul⟩

def constF : PoActHom AB AB := ⟨fun _ => false, fun _ => rfl, fun _ _ => rfl⟩

theorem F_faithful {S T : Pomonoid} (E : PoActEquiv S T) {X Y : PoAct S}
    (f g : PoActHom X Y) (h : E.toFun.map f = E.toFun.map g) : f = g := by
  have : poActComp (E.unit Y).hom f = poActComp (E.unit Y).hom g := by
    rw [E.unit_nat, h, ← E.unit_nat]
  exact hom_ext fun x => inj (E.unit Y) (appEq this x)

end OMA.P388691

open OMA.P388691 OMA.S_mo_388691 in
theorem OMA.solution : type_of% @OMA.S_mo_388691.main :=
by
  have h1 : ∀ f : ℕ →o ℕ, f 1 = 0 → f ≠ .id := fun _ h0 h => by simp [h] at h0
  refine ⟨fun _ _ => ⟨theEquiv (cornerData _ _)⟩, fun S T ⟨C⟩ => ?_, ⟨EndN, endM, h1 _ rfl,
    ⟨OrderHom.const ℕ 0, EndN.one, fun _ => Nat.zero_le _, h1 _ rfl⟩, ⟨theEquiv (cornerData _ _)⟩⟩,
    BP, false, rfl, Bool.false_ne_true, fun u _ => by cases u <;> exact Bool.false_ne_true, fun ⟨E⟩ => ?_⟩
  · let D : MData S T :=
      ⟨⟨C.mu C.q0 C.p0, C.mu C.q1 C.p0, C.mu C.q0 C.p1,
          by simp only [← C.mu_rAct, ← C.assoc_P, C.tau_surj, C.lActP_one],
          by simp only [← C.mu_rAct, ← C.assoc_P, C.tau_surj, C.lActP_one, C.mu_surj]⟩,
        fun t => C.mu (C.rActQ C.q0 t) C.p0, fun s => C.tau (C.rActP C.p0 s) C.q0,
        by rw [C.rActQ_one],
        fun a b => by simp only [← C.mu_rAct, ← C.assoc_P, C.tau_rAct, C.tau_surj, T.one_mul, ← C.mu_bal,
          C.rActQ_mul],
        fun h => C.mu_le (C.rActQ_le (C.leQ_refl _) h) (C.leP_refl _),
        fun h => C.tau_le (C.rActP_le (C.leP_refl _) h) (C.leQ_refl _),
        fun s => by rw [C.mu_bal, C.assoc_P, C.rActP_mul, C.mu_rAct, S.mul_assoc],
        fun t => by rw [← C.assoc_P, C.tau_rAct, C.tau_surj, T.one_mul, C.tau_lAct, C.tau_surj, T.mul_one]⟩
    refine ⟨D.toMoritaIdempotent, ⟨⟨fun t => ⟨D.φ t, eφ D t, φe D t⟩, Subtype.ext D.φ_one,
      fun a b => Subtype.ext (D.φ_mul a b), D.φ_le⟩, ⟨fun c => D.ψ c.1, ψ_e D, fun a b => ?_, D.ψ_le⟩,
      D.ψφ, fun c => Subtype.ext ((D.φψ _).trans (by rw [c.2.1, c.2.2]))⟩, ⟨theEquiv D⟩⟩
    rw [← D.ψφ (T.mul _ _), D.φ_mul, D.φψ, D.φψ, a.2.1, a.2.2, b.2.1, b.2.2]
    rfl
  · let Z := E.invFun.obj oneC
    have fix (z) : (E.invFun.obj oneC).act z false = z :=
      (appEq (F_faithful E (X := AB) (Y := Z) ⟨Z.act z, Z.act_le (Z.le_refl z), fun _ _ => (Z.act_mul z _ _).symm⟩
        ⟨fun _ => Z.act z false, fun _ => Z.le_refl _, fun _ _ => (Z.act_mul z false _).symm⟩
        (hom_ext fun _ => inj (E.counit oneC) rfl)) true).symm.trans (Z.act_one z)
    have h : E.toFun.map (poActId AB) = E.toFun.map constF := hom_ext fun y => by
      let q (f : PoActHom AB AB) := poActComp (E.toFun.map f) (ptC _ y)
      have hG : E.invFun.map (q (poActId AB)) = E.invFun.map (q constF) := by
        simp only [q, E.invFun.map_comp]
        refine hom_ext fun z => ?_
        have hr : (E.unit AB).inv.toFun ((E.invFun.map (ptC _ y)).toFun z) = false := by
          rw [← fix z, PoActHom.map_act, PoActHom.map_act]; exact Bool.and_false _
        have hw : (E.unit AB).hom.toFun false = (E.invFun.map (ptC _ y)).toFun z :=
          (congrArg _ hr).symm.trans (appEq (E.unit AB).hom_inv _)
        simp only [poActComp, ← hw]
        exact (appEq (E.unit_nat (poActId AB)) false).symm.trans (appEq (E.unit_nat constF) false)
      have n := appEq (E.counit_nat (q (poActId AB))) ((E.counit oneC).inv.toFun ())
      rw [hG] at n
      exact n.symm.trans (appEq (E.counit_nat _) _)
    exact Bool.noConfusion (appEq (F_faithful E _ _ h) true)
