import OMAStatements.S_mo_498383
import Mathlib

-- Credit: @pankajarm
namespace OMA.X113w2C

open OMA.S_mo_498383

theorem hom_ext' {R : CRing} {M N : RMod R} {f g : ModHom M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  rcases f with ⟨f1, _, _, _⟩
  rcases g with ⟨g1, _, _, _⟩
  have : f1 = g1 := funext h
  subst this
  rfl

instance rmodAdd {R : CRing} (M : RMod R) : Add M.carrier := ⟨M.add⟩
instance rmodZero {R : CRing} (M : RMod R) : Zero M.carrier := ⟨M.zero⟩
instance rmodNeg {R : CRing} (M : RMod R) : Neg M.carrier := ⟨M.neg⟩

instance rmodACG {R : CRing} (M : RMod R) : AddCommGroup M.carrier :=
  { AddGroup.ofLeftAxioms M.add_assoc M.zero_add M.add_left_neg with
    add_comm := M.add_comm }

theorem radd {R : CRing} (M : RMod R) (a b : M.carrier) : M.add a b = a + b := rfl
theorem rzero {R : CRing} (M : RMod R) : M.zero = 0 := rfl

theorem smul_zero_left {R : CRing} (M : RMod R) (x : M.carrier) : M.smul R.zero x = M.zero := by
  have h := M.add_smul R.zero R.zero x
  rw [R.zero_add, radd] at h
  rw [rzero]
  exact (left_eq_add.mp h)

abbrev zRing : CRing where
  carrier := Int
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc a b c := by ring
  zero_add a := by ring
  add_comm a b := by ring
  add_left_neg a := by ring
  mul_assoc a b c := by ring
  one_mul a := by ring
  mul_comm a b := by ring
  left_distrib a b c := by ring

abbrev z2Ring : CRing where
  carrier := ZMod 2
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc a b c := by ring
  zero_add a := by ring
  add_comm a b := by ring
  add_left_neg a := by ring
  mul_assoc a b c := by ring
  one_mul a := by ring
  mul_comm a b := by ring
  left_distrib a b c := by ring

abbrev zMod : RMod zRing where
  carrier := Int
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· * ·)
  add_assoc a b c := by ring
  zero_add a := by ring
  add_comm a b := by ring
  add_left_neg a := by ring
  one_smul a := by show 1 * a = a; ring
  mul_smul a b c := by show a * b * c = a * (b * c); ring
  smul_zero a := by show a * 0 = 0; ring
  smul_add a b c := by ring
  add_smul a b c := by show (a + b) * c = a * c + b * c; ring

abbrev z2M : RMod z2Ring where
  carrier := ZMod 2
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· * ·)
  add_assoc a b c := by ring
  zero_add a := by ring
  add_comm a b := by ring
  add_left_neg a := by ring
  one_smul a := by show 1 * a = a; ring
  mul_smul a b c := by show a * b * c = a * (b * c); ring
  smul_zero a := by show a * 0 = 0; ring
  smul_add a b c := by ring
  add_smul a b c := by show (a + b) * c = a * c + b * c; ring

def zeroMod (R : CRing) : RMod R where
  carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  smul _ _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl

theorem zeroMod_proj (R : CRing) : IsProjective (zeroMod R) := by
  intro M N e _ f
  refine ⟨ModHom.zero _ _, fun x => ?_⟩
  show e.toFun M.zero = f.toFun x
  rw [e.map_zero]
  exact f.map_zero.symm

theorem zMod_proj : IsProjective zMod := by
  intro M N e he f
  obtain ⟨m, hm⟩ := he (f.toFun (1 : Int))
  refine ⟨{ toFun := fun n => M.smul n m
            map_zero := smul_zero_left M m
            map_add := fun a b => M.add_smul a b m
            map_smul := fun r a => M.mul_smul r a m }, fun x => ?_⟩
  show e.toFun (M.smul x m) = f.toFun x
  rw [e.map_smul, hm, ← f.map_smul]
  congr 1
  exact mul_one x

theorem z2M_proj : IsProjective z2M := by
  intro M N e he f
  obtain ⟨m, hm⟩ := he (f.toFun (1 : ZMod 2))
  refine ⟨{ toFun := fun n => M.smul n m
            map_zero := smul_zero_left M m
            map_add := fun a b => M.add_smul a b m
            map_smul := fun r a => M.mul_smul r a m }, fun x => ?_⟩
  show e.toFun (M.smul x m) = f.toFun x
  rw [e.map_smul, hm, ← f.map_smul]
  congr 1
  exact mul_one x


theorem two_torsion (d : RMod z2Ring) (x : d.carrier) : d.add x x = d.zero := by
  have h := d.add_smul (1 : ZMod 2) (1 : ZMod 2) x
  rw [d.one_smul] at h
  rw [← h]
  have : z2Ring.add (1 : ZMod 2) (1 : ZMod 2) = z2Ring.zero := by decide
  rw [this, smul_zero_left]

abbrev resObj (M : RMod z2Ring) : RMod zRing where
  carrier := M.carrier
  zero := M.zero
  add := M.add
  neg := M.neg
  smul n x := M.smul ((n : ZMod 2)) x
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_comm := M.add_comm
  add_left_neg := M.add_left_neg
  one_smul x := by
    show M.smul (((1 : Int)) : ZMod 2) x = x
    rw [Int.cast_one]; exact M.one_smul x
  mul_smul r s x := by
    show M.smul (((r * s : Int)) : ZMod 2) x = M.smul (r : ZMod 2) (M.smul (s : ZMod 2) x)
    rw [Int.cast_mul]; exact M.mul_smul _ _ _
  smul_zero r := M.smul_zero _
  smul_add r x y := M.smul_add _ _ _
  add_smul r s x := by
    show M.smul (((r + s : Int)) : ZMod 2) x = M.add (M.smul (r : ZMod 2) x) (M.smul (s : ZMod 2) x)
    rw [Int.cast_add]; exact M.add_smul _ _ _

abbrev resF : AddFunctor z2Ring zRing where
  obj := resObj
  map f := { toFun := f.toFun, map_zero := f.map_zero, map_add := f.map_add,
             map_smul := fun r x => f.map_smul _ x }
  map_id _ := rfl
  map_comp _ _ _ := rfl
  map_zero _ := rfl
  map_add _ _ _ := rfl

theorem tor_add (N : RMod zRing) (a b : N.carrier) (ha : N.add a a = N.zero)
    (hb : N.add b b = N.zero) : N.add (N.add a b) (N.add a b) = N.zero := by
  rw [radd, radd] at *
  rw [rzero] at *
  calc a + b + (a + b) = (a + a) + (b + b) := by abel
    _ = 0 := by rw [ha, hb, add_zero]

theorem tor_neg (N : RMod zRing) (a : N.carrier) (ha : N.add a a = N.zero) :
    N.add (N.neg a) (N.neg a) = N.zero := by
  rw [radd, rzero] at *
  show -a + -a = 0
  rw [← neg_add, ha, neg_zero]

abbrev coObj (N : RMod zRing) : RMod z2Ring where
  carrier := {x : N.carrier // N.add x x = N.zero}
  zero := ⟨N.zero, N.zero_add N.zero⟩
  add a b := ⟨N.add a.1 b.1, tor_add N _ _ a.2 b.2⟩
  neg a := ⟨N.neg a.1, tor_neg N _ a.2⟩
  smul b x := ⟨if b = 0 then N.zero else x.1, by split; exact N.zero_add N.zero; exact x.2⟩
  add_assoc a b c := Subtype.ext (N.add_assoc _ _ _)
  zero_add a := Subtype.ext (N.zero_add _)
  add_comm a b := Subtype.ext (N.add_comm _ _)
  add_left_neg a := Subtype.ext (N.add_left_neg _)
  one_smul x := by
    apply Subtype.ext
    show (if (1 : ZMod 2) = 0 then N.zero else x.1) = x.1
    exact if_neg (show (1 : ZMod 2) ≠ 0 by decide)
  mul_smul r s x := by
    apply Subtype.ext
    show (if r * s = 0 then N.zero else x.1) =
      if r = 0 then N.zero else (if s = 0 then N.zero else x.1)
    fin_cases r <;> fin_cases s <;> rfl
  smul_zero r := by
    apply Subtype.ext
    show (if r = 0 then N.zero else N.zero) = N.zero
    split <;> rfl
  smul_add r x y := by
    apply Subtype.ext
    show (if r = 0 then N.zero else N.add x.1 y.1) =
      N.add (if r = 0 then N.zero else x.1) (if r = 0 then N.zero else y.1)
    split
    · exact (N.zero_add N.zero).symm
    · rfl
  add_smul r s x := by
    apply Subtype.ext
    show (if r + s = 0 then N.zero else x.1) =
      N.add (if r = 0 then N.zero else x.1) (if s = 0 then N.zero else x.1)
    fin_cases r <;> fin_cases s
    · exact (N.zero_add N.zero).symm
    · exact (N.zero_add x.1).symm
    · show x.1 = N.add x.1 N.zero
      rw [N.add_comm]; exact (N.zero_add x.1).symm
    · exact x.2.symm

def coMap {M N : RMod zRing} (v : ModHom M N) : ModHom (coObj M) (coObj N) where
  toFun x := ⟨v.toFun x.1, by rw [← v.map_add, x.2, v.map_zero]⟩
  map_zero := Subtype.ext v.map_zero
  map_add x y := Subtype.ext (v.map_add _ _)
  map_smul b x := by
    apply Subtype.ext
    show v.toFun (if b = 0 then M.zero else x.1) = (if b = 0 then N.zero else v.toFun x.1)
    split
    · exact v.map_zero
    · rfl

abbrev coF : AddFunctor zRing z2Ring where
  obj := coObj
  map v := coMap v
  map_id _ := rfl
  map_comp _ _ _ := rfl
  map_zero _ := rfl
  map_add _ _ _ := rfl

theorem int_smul_tor (c : RMod zRing) (n : Int) (y : c.carrier) (hy : c.add y y = c.zero) :
    c.smul n y = if ((n : ZMod 2)) = 0 then c.zero else y := by
  have h2 : c.smul 2 y = c.zero := by
    have := c.add_smul 1 1 y
    rw [c.one_smul] at this
    rw [← hy, ← this]; rfl
  have hn : n = 2 * (n / 2) + n % 2 := (Int.mul_ediv_add_emod n 2).symm
  have hsplit : c.smul n y = c.smul (n % 2) y := by
    conv_lhs => rw [hn]
    rw [show (2 * (n / 2) + n % 2 : Int) = zRing.add (zRing.mul (n / 2) 2) (n % 2) by
      show _ = n / 2 * 2 + n % 2; ring]
    rw [c.add_smul, c.mul_smul, h2, c.smul_zero, c.zero_add]
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · rw [if_pos, hsplit, h]
    · exact smul_zero_left c y
    · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact Int.dvd_of_emod_eq_zero h
  · rw [if_neg, hsplit, h]
    · exact c.one_smul y
    · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; omega

def adjEquiv (d : RMod z2Ring) (c : RMod zRing) :
    ModHom (resF.obj d) c ≃ ModHom d (coF.obj c) where
  toFun f := { toFun := fun x => ⟨f.toFun x, by
                  rw [← f.map_add]
                  show f.toFun (d.add x x) = c.zero
                  rw [two_torsion, ← f.map_zero]⟩
               map_zero := Subtype.ext f.map_zero
               map_add := fun x y => Subtype.ext (f.map_add x y)
               map_smul := fun b x => by
                 apply Subtype.ext
                 show f.toFun (d.smul b x) = (if b = 0 then c.zero else f.toFun x)
                 fin_cases b
                 · show f.toFun (d.smul 0 x) = c.zero
                   rw [smul_zero_left d x]; exact f.map_zero
                 · show f.toFun (d.smul 1 x) = f.toFun x
                   rw [d.one_smul] }
  invFun g := { toFun := fun x => (g.toFun x).1
                map_zero := congrArg Subtype.val g.map_zero
                map_add := fun x y => congrArg Subtype.val (g.map_add x y)
                map_smul := fun n x => by
                  show (g.toFun (d.smul (n : ZMod 2) x)).1 = c.smul n (g.toFun x).1
                  rw [g.map_smul, int_smul_tor c n _ (g.toFun x).2] }
  left_inv f := hom_ext' fun _ => rfl
  right_inv g := hom_ext' fun _ => rfl

def adj : AddAdjunction resF coF where
  homEquiv := adjEquiv
  homEquiv_zero _ _ _ := rfl
  homEquiv_add _ _ _ _ _ := rfl
  natural_left _ _ _ _ := rfl
  natural_right _ _ _ _ _ _ := rfl


abbrev M2 : RMod zRing := resF.obj z2M

def augZ : ModHom zMod M2 where
  toFun n := ((n : Int) : ZMod 2)
  map_zero := Int.cast_zero
  map_add x y := Int.cast_add x y
  map_smul r x := Int.cast_mul r x

theorem augZ_surj : IsSurj augZ := by
  intro y
  fin_cases y
  · exact ⟨(0 : Int), rfl⟩
  · exact ⟨(1 : Int), rfl⟩

def addZ {X : RMod zRing} (a b : ModHom X zMod) : ModHom X zMod where
  toFun x := a.toFun x + b.toFun x
  map_zero := by rw [a.map_zero, b.map_zero]; rfl
  map_add x y := by
    rw [a.map_add, b.map_add]; show _ + _ + (_ + _) = (_ + _) + (_ + _); ring
  map_smul r x := by
    rw [a.map_smul, b.map_smul]; show r * _ + r * _ = r * (_ + _); ring

def subZ {X : RMod zRing} (a b : ModHom X zMod) : ModHom X zMod where
  toFun x := a.toFun x - b.toFun x
  map_zero := by rw [a.map_zero, b.map_zero]; rfl
  map_add x y := by
    rw [a.map_add, b.map_add]; show _ + _ - (_ + _) = (_ - _) + (_ - _); ring
  map_smul r x := by
    rw [a.map_smul, b.map_smul]; show r * _ - r * _ = r * (_ - _); ring

theorem key {N : RMod zRing} (P : ProjRes N) (hN : N = M2) : ∃ x y : Ext P zMod 1, x ≠ y := by
  subst hN
  obtain ⟨φ, hφ⟩ := P.proj 0 zMod M2 augZ augZ_surj P.aug
  have heven : ∀ y, (2 : Int) ∣ φ.toFun ((P.d 0).toFun y) := by
    intro y
    have h1 := hφ ((P.d 0).toFun y)
    rw [P.exact_zero.1 y] at h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h1
  let f : ModHom (P.obj 1) zMod :=
    { toFun := fun y => φ.toFun ((P.d 0).toFun y) / 2
      map_zero := by
        show φ.toFun ((P.d 0).toFun (P.obj 1).zero) / 2 = 0
        rw [(P.d 0).map_zero, φ.map_zero]; rfl
      map_add := fun x y => by
        show φ.toFun ((P.d 0).toFun ((P.obj 1).add x y)) / 2 =
          φ.toFun ((P.d 0).toFun x) / 2 + φ.toFun ((P.d 0).toFun y) / 2
        have h1 := heven x
        have h2 := heven y
        rw [(P.d 0).map_add, φ.map_add]
        show (φ.toFun ((P.d 0).toFun x) + φ.toFun ((P.d 0).toFun y)) / 2 = _
        exact Int.add_ediv_of_dvd_left h1
      map_smul := fun r x => by
        show φ.toFun ((P.d 0).toFun ((P.obj 1).smul r x)) / 2 =
          r * (φ.toFun ((P.d 0).toFun x) / 2)
        obtain ⟨k, hk⟩ := heven x
        rw [(P.d 0).map_smul, φ.map_smul]
        show r * φ.toFun ((P.d 0).toFun x) / 2 = _
        rw [hk, show r * (2 * k) = 2 * (r * k) by ring, Int.mul_ediv_cancel_left _ two_ne_zero,
          Int.mul_ediv_cancel_left _ two_ne_zero] }
  let cf : Cocycle P zMod 1 := ⟨f, fun z => by
    show φ.toFun ((P.d 0).toFun ((P.d 1).toFun z)) / 2 = 0
    rw [(P.exact_succ 0).1 z, φ.map_zero]; rfl⟩
  let c0 : Cocycle P zMod 1 := ⟨ModHom.zero _ _, fun _ => rfl⟩
  let Q : Cocycle P zMod 1 → Prop := fun u =>
    ∃ h : ModHom (P.obj 0) zMod, ∀ y, u.1.toFun y = h.toFun ((P.d 0).toFun y)
  have resp : ∀ u w : Cocycle P zMod 1, Cohomologous P zMod 1 u w → Q u = Q w := by
    rintro u w ⟨h, hh⟩
    apply propext
    constructor
    · rintro ⟨h', hh'⟩
      refine ⟨subZ h' h, fun y => ?_⟩
      have e1 := hh y
      have e2 := hh' y
      show w.1.toFun y = h'.toFun _ - h.toFun _
      change u.1.toFun y = w.1.toFun y + h.toFun _ at e1
      change (u.1.toFun y : Int) = h'.toFun _ at e2
      change (w.1.toFun y : Int) = h'.toFun _ - h.toFun _
      linarith
    · rintro ⟨h', hh'⟩
      refine ⟨addZ h' h, fun y => ?_⟩
      have e1 := hh y
      have e2 := hh' y
      show u.1.toFun y = h'.toFun _ + h.toFun _
      change u.1.toFun y = w.1.toFun y + h.toFun _ at e1
      change (w.1.toFun y : Int) = h'.toFun _ at e2
      change (u.1.toFun y : Int) = h'.toFun _ + h.toFun _
      linarith
  let QL : Ext P zMod 1 → Prop := Quot.lift Q resp
  refine ⟨Quot.mk _ cf, Quot.mk _ c0, fun heq => ?_⟩
  have hQ0 : QL (Quot.mk _ c0) := ⟨ModHom.zero _ _, fun _ => rfl⟩
  rw [← heq] at hQ0
  obtain ⟨h, hh⟩ := hQ0
  obtain ⟨x0, hx0⟩ := P.aug_surj (1 : ZMod 2)
  have hz : P.aug.toFun ((P.obj 0).smul 2 x0) = M2.zero := by
    rw [P.aug.map_smul, hx0]; rfl
  obtain ⟨y, hy⟩ := P.exact_zero.2 _ hz
  have e := hh y
  change φ.toFun ((P.d 0).toFun y) / 2 = h.toFun ((P.d 0).toFun y) at e
  rw [hy, φ.map_smul, h.map_smul] at e
  change 2 * φ.toFun x0 / 2 = 2 * h.toFun x0 at e
  rw [Int.mul_ediv_cancel_left _ two_ne_zero] at e
  have e2 := hφ x0
  rw [hx0, e] at e2
  change (((2 * h.toFun x0 : Int)) : ZMod 2) = 1 at e2
  rw [Int.cast_mul] at e2
  have : ((2 : Int) : ZMod 2) = 0 := rfl
  rw [this, zero_mul] at e2
  exact absurd e2 (by decide)


def zObj : Nat → RMod zRing
  | 0 => zMod
  | 1 => zMod
  | _ + 2 => zeroMod zRing

def times2 : ModHom zMod zMod where
  toFun x := 2 * x
  map_zero := by show (2 : Int) * 0 = 0; ring
  map_add x y := by show (2 : Int) * (x + y) = 2 * x + 2 * y; ring
  map_smul r x := by show (2 : Int) * (r * x) = r * (2 * x); ring

def zD : (n : Nat) → ModHom (zObj (n + 1)) (zObj n)
  | 0 => times2
  | n + 1 => ModHom.zero _ _

def zRes : ProjRes M2 where
  obj := zObj
  proj n := by
    rcases n with _ | _ | n
    · exact zMod_proj
    · exact zMod_proj
    · exact zeroMod_proj zRing
  aug := augZ
  aug_surj := augZ_surj
  d := zD
  exact_zero := by
    refine ⟨fun a => ?_, fun b hb => ?_⟩
    · show (((2 * (show Int from a) : Int)) : ZMod 2) = 0
      rw [Int.cast_mul]
      have : ((2 : Int) : ZMod 2) = 0 := rfl
      rw [this, zero_mul]
    · have hb' : (((show Int from b)) : ZMod 2) = 0 := hb
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hb'
      exact ⟨k, hk.symm⟩
  exact_succ n := by
    rcases n with _ | n
    · refine ⟨fun a => ?_, fun b hb => ⟨(), ?_⟩⟩
      · show (2 : Int) * 0 = 0; ring
      · have hb' : (2 : Int) * (show Int from b) = 0 := hb
        show (0 : Int) = (show Int from b)
        omega
    · exact ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩

def z2Obj : Nat → RMod z2Ring
  | 0 => z2M
  | _ + 1 => zeroMod z2Ring

def z2Res : ProjRes z2M where
  obj := z2Obj
  proj n := by
    rcases n with _ | n
    · exact z2M_proj
    · exact zeroMod_proj z2Ring
  aug := ModHom.id z2M
  aug_surj y := ⟨y, rfl⟩
  d n := ModHom.zero _ _
  exact_zero := by
    refine ⟨fun a => rfl, fun b hb => ⟨(), ?_⟩⟩
    exact hb.symm
  exact_succ n := ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩

theorem ext_sub (P : ProjRes z2M) (x y : Ext P (coF.obj zMod) 1) : x = y := by
  induction x using Quot.ind with
  | mk a =>
  induction y using Quot.ind with
  | mk b =>
  congr 1
  apply Subtype.ext
  apply hom_ext'
  intro z
  apply Subtype.ext
  have h1 := (a.1.toFun z).2
  have h2 := (b.1.toFun z).2
  change ((a.1.toFun z).1 : Int) + (a.1.toFun z).1 = 0 at h1
  change ((b.1.toFun z).1 : Int) + (b.1.toFun z).1 = 0 at h2
  change ((a.1.toFun z).1 : Int) = (b.1.toFun z).1
  linarith

def idF : AddFunctor zRing zRing where
  obj M := M
  map f := f
  map_id _ := rfl
  map_comp _ _ _ := rfl
  map_zero _ := rfl
  map_add _ _ _ := rfl

def idAdj : AddAdjunction idF idF where
  homEquiv _ _ := Equiv.refl _
  homEquiv_zero _ _ _ := rfl
  homEquiv_add _ _ _ _ _ := rfl
  natural_left _ _ _ _ := rfl
  natural_right _ _ _ _ _ _ := rfl

theorem part2 : ∃ (R S : CRing) (F : AddFunctor R S) (G : AddFunctor S R),
        Nonempty (AddAdjunction F G) ∧
        ∃ (d : RMod R) (c : RMod S),
          Nonempty (ProjRes (F.obj d)) ∧ Nonempty (ProjRes d) ∧
          ∀ (P_Fd : ProjRes (F.obj d)) (P_d : ProjRes d),
            (Ext P_Fd c 1 ≃ Ext P_d (G.obj c) 1) → False := by
  refine ⟨z2Ring, zRing, resF, coF, ⟨adj⟩, z2M, zMod, ⟨zRes⟩, ⟨z2Res⟩, fun PF Pd e => ?_⟩
  obtain ⟨x, y, hxy⟩ := key PF rfl
  exact hxy (e.injective (ext_sub Pd _ _))

theorem part3 : ∃ (R S : CRing) (F : AddFunctor R S) (G : AddFunctor S R),
        Nonempty (AddAdjunction F G) ∧
        PreservesExact F ∧ PreservesSurj F ∧ PreservesSurj G ∧
        ∃ (d : RMod R) (c : RMod S) (P : ProjRes d)
          (x y : Ext P (G.obj c) 1), x ≠ y := by
  refine ⟨zRing, zRing, idF, idF, ⟨idAdj⟩, fun _ _ h => h, fun _ h => h, fun _ h => h,
    M2, zMod, zRes, ?_⟩
  exact key zRes rfl

section Part1

variable {R S : CRing} {F : AddFunctor R S} {G : AddFunctor S R} (A : AddAdjunction F G)

theorem he_inj {d : RMod R} {c : RMod S} {f g : ModHom (F.obj d) c}
    (h : ∀ x, (A.homEquiv d c f).toFun x = (A.homEquiv d c g).toFun x) : f = g :=
  (A.homEquiv d c).injective (hom_ext' h)

theorem he_zero (d : RMod R) (c : RMod S) :
    A.homEquiv d c (ModHom.zero _ _) = ModHom.zero _ _ :=
  hom_ext' (A.homEquiv_zero d c)

theorem he_symm_zero (d : RMod R) (c : RMod S) :
    (A.homEquiv d c).symm (ModHom.zero _ _) = ModHom.zero _ _ := by
  rw [Equiv.symm_apply_eq, he_zero]

theorem he_symm_natural_left {d' d : RMod R} (c : RMod S) (u : ModHom d' d)
    (g : ModHom d (G.obj c)) :
    ModHom.comp ((A.homEquiv d c).symm g) (F.map u) =
      (A.homEquiv d' c).symm (ModHom.comp g u) := by
  apply he_inj A
  intro x
  rw [A.natural_left, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

include A in
theorem proj_F (hSG : PreservesSurj G) {P : RMod R} (hP : IsProjective P) :
    IsProjective (F.obj P) := by
  intro M N e he f
  obtain ⟨g', hg'⟩ := hP (G.obj M) (G.obj N) (G.map e) (hSG e he) (A.homEquiv _ _ f)
  refine ⟨(A.homEquiv _ _).symm g', fun x => ?_⟩
  have : ModHom.comp e ((A.homEquiv _ _).symm g') = f := by
    apply he_inj A
    intro y
    rw [A.natural_right, Equiv.apply_symm_apply, hg']
  exact congrArg (fun k : ModHom _ _ => k.toFun x) this

def FPres (hEx : PreservesExact F) (hSF : PreservesSurj F) (hSG : PreservesSurj G)
    (d : RMod R) (P : ProjRes d) : ProjRes (F.obj d) where
  obj n := F.obj (P.obj n)
  proj n := proj_F A hSG (P.proj n)
  aug := F.map P.aug
  aug_surj := hSF _ P.aug_surj
  d n := F.map (P.d n)
  exact_zero := hEx _ _ P.exact_zero
  exact_succ n := hEx _ _ (P.exact_succ n)

variable (hEx : PreservesExact F) (hSF : PreservesSurj F) (hSG : PreservesSurj G)
  (d : RMod R) (P : ProjRes d)

def cocEquiv (c : RMod S) (n : Nat) :
    Cocycle (FPres A hEx hSF hSG d P) c n ≃ Cocycle P (G.obj c) n where
  toFun f := ⟨A.homEquiv _ _ f.1, fun x => by
    rw [← A.natural_left c (P.d n) f.1 x]
    have : ModHom.comp f.1 (F.map (P.d n)) = ModHom.zero _ _ := hom_ext' (fun y => f.2 y)
    exact (congrArg (fun k => (A.homEquiv _ c k).toFun x) this).trans (A.homEquiv_zero _ _ x)⟩
  invFun g := ⟨(A.homEquiv _ _).symm g.1, fun x => by
    have h1 := he_symm_natural_left A c (P.d n) g.1
    have : ModHom.comp g.1 (P.d n) = ModHom.zero _ _ := hom_ext' (fun y => g.2 y)
    rw [this, he_symm_zero] at h1
    exact congrArg (fun k : ModHom _ _ => k.toFun x) h1⟩
  left_inv f := Subtype.ext (Equiv.symm_apply_apply _ _)
  right_inv g := Subtype.ext (Equiv.apply_symm_apply _ _)

theorem cocEquiv_rel (c : RMod S) (n : Nat) (f g : Cocycle (FPres A hEx hSF hSG d P) c n) :
    Cohomologous (FPres A hEx hSF hSG d P) c n f g ↔
      Cohomologous P (G.obj c) n (cocEquiv A hEx hSF hSG d P c n f)
        (cocEquiv A hEx hSF hSG d P c n g) := by
  cases n with
  | zero =>
    show (∀ x, f.val.toFun x = g.val.toFun x) ↔
      (∀ x, (A.homEquiv _ _ f.1).toFun x = (A.homEquiv _ _ g.1).toFun x)
    constructor
    · intro h x
      rw [hom_ext' h]
    · intro h x
      rw [he_inj A h]
  | succ k =>
    show (∃ h : ModHom (F.obj (P.obj k)) c,
        ∀ x, f.val.toFun x = c.add (g.val.toFun x) (h.toFun ((F.map (P.d k)).toFun x))) ↔
      (∃ h : ModHom (P.obj k) (G.obj c),
        ∀ x, (A.homEquiv _ _ f.1).toFun x =
          (G.obj c).add ((A.homEquiv _ _ g.1).toFun x) (h.toFun ((P.d k).toFun x)))
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨A.homEquiv _ _ h, fun x => ?_⟩
      have : f.1 = ModHom.add g.1 (ModHom.comp h (F.map (P.d k))) := hom_ext' hh
      rw [this]
      exact (A.homEquiv_add _ c g.1 (ModHom.comp h (F.map (P.d k))) x).trans
        (congrArg _ (A.natural_left c (P.d k) h x))
    · rintro ⟨h, hh⟩
      refine ⟨(A.homEquiv _ _).symm h, fun x => ?_⟩
      have : f.1 = ModHom.add g.1 (ModHom.comp ((A.homEquiv _ _).symm h) (F.map (P.d k))) := by
        apply he_inj A
        intro y
        rw [hh]
        refine Eq.trans ?_ (A.homEquiv_add _ c g.1
          (ModHom.comp ((A.homEquiv _ _).symm h) (F.map (P.d k))) y).symm
        rw [A.natural_left, Equiv.apply_symm_apply]
      rw [this]
      rfl

def extEquiv (c : RMod S) (n : Nat) :
    Ext (FPres A hEx hSF hSG d P) c n ≃ Ext P (G.obj c) n :=
  Quot.congr (cocEquiv A hEx hSF hSG d P c n) (cocEquiv_rel A hEx hSF hSG d P c n)

theorem extEquiv_nat (i : Nat) {c c' : RMod S} (v : ModHom c c')
    (x : Ext (FPres A hEx hSF hSG d P) c i) :
    extEquiv A hEx hSF hSG d P c' i (Ext.mapRight (FPres A hEx hSF hSG d P) v i x) =
      Ext.mapRight P (G.map v) i (extEquiv A hEx hSF hSG d P c i x) := by
  induction x using Quot.ind with
  | mk f =>
  cases i with
  | zero =>
    show Quot.mk _ _ = Quot.mk _ _
    congr 1
    exact Subtype.ext (hom_ext' fun y => A.natural_right _ _ _ _)
  | succ k =>
    show Quot.mk _ _ = Quot.mk _ _
    congr 1
    exact Subtype.ext (hom_ext' fun y => A.natural_right _ _ _ _)

end Part1

theorem part1 : ∀ {R S : CRing} (F : AddFunctor R S) (G : AddFunctor S R),
        AddAdjunction F G →
        PreservesExact F → PreservesSurj F → PreservesSurj G →
        ∀ (d : RMod R) (P : ProjRes d),
          ∃ (FP : ProjRes (F.obj d)),
            (∀ n, FP.obj n = F.obj (P.obj n)) ∧
            (∀ (i : Nat),
              ∃ (e : ∀ c : RMod S, Ext FP c i ≃ Ext P (G.obj c) i),
                ∀ {c c' : RMod S} (v : ModHom c c') (x : Ext FP c i),
                  e c' (Ext.mapRight FP v i x) =
                    Ext.mapRight P (G.map v) i (e c x)) := by
  intro R S F G A hEx hSF hSG d P
  exact ⟨FPres A hEx hSF hSG d P, fun _ => rfl, fun i =>
    ⟨fun c => extEquiv A hEx hSF hSG d P c i, fun v x => extEquiv_nat A hEx hSF hSG d P i v x⟩⟩

end OMA.X113w2C

theorem OMA.solution : type_of% @OMA.S_mo_498383.main :=
  ⟨OMA.X113w2C.part1, OMA.X113w2C.part2, OMA.X113w2C.part3⟩
