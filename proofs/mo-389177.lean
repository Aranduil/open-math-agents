import OMAStatements.S_mo_389177
import Mathlib
-- Credit: @pankajarm

namespace OMA.X112w3C
open OMA.S_mo_389177

def Z2G (P : Prop) [Decidable P] : AbGroup where
  Carrier := {x : ZMod 2 // ¬P → x = 0}
  add a b := ⟨a.1 + b.1, fun h => by rw [a.2 h, b.2 h]; rfl⟩
  zero := ⟨0, fun _ => rfl⟩
  neg a := ⟨-a.1, fun h => by rw [a.2 h]; rfl⟩
  add_assoc a b c := Subtype.ext (add_assoc _ _ _)
  add_comm a b := Subtype.ext (add_comm _ _)
  zero_add a := Subtype.ext (zero_add _)
  neg_add_cancel a := Subtype.ext (neg_add_cancel _)

def T {P Q : Prop} [Decidable P] [Decidable Q] : AbHom (Z2G P) (Z2G Q) where
  toFun x := ⟨if Q then x.1 else 0, fun h => by simp [h]⟩
  map_add a b := by
    apply Subtype.ext
    show (if Q then a.1 + b.1 else 0) = (if Q then a.1 else 0) + (if Q then b.1 else 0)
    split_ifs <;> simp

theorem T_val {P Q : Prop} [Decidable P] [Decidable Q] (x : (Z2G P).Carrier) :
    ((T : AbHom (Z2G P) (Z2G Q)).toFun x).1 = if Q then x.1 else 0 := rfl

theorem zero_val {P : Prop} [Decidable P] : ((Z2G P).zero).1 = 0 := rfl
theorem add_val {P : Prop} [Decidable P] (a b : (Z2G P).Carrier) :
    ((Z2G P).add a b).1 = a.1 + b.1 := rfl

def fl (n p q : Nat) : Prop := p + q = n ∨ p + q + 1 = n

instance (n p q : Nat) : Decidable (fl n p q) := by unfold fl; infer_instance

def edge (n : Nat) : ChainComplex where
  obj p := Z2G (p = n)
  d p := T
  d_d p x := by
    apply Subtype.ext
    rw [T_val, T_val, zero_val]
    by_cases h : p + 2 = n
    · rw [if_neg (by omega)]
    · rw [x.2 h]; simp

theorem edge_min (n : Nat) : IsMinimal (edge n) := by
  intro p x
  apply Subtype.ext
  show (if p = n then x.1 else 0) = 0
  by_cases h : p + 1 = n
  · rw [if_neg (by omega)]
  · rw [x.2 h]; simp

theorem vz {P : Prop} [Decidable P] (x : (Z2G P).Carrier) (h : ¬P) : x.1 = 0 := x.2 h

def stair (n : Nat) : AugDoubleComplex where
  obj p q := Z2G (fl n p q)
  dh p q := T
  dv p q := T
  dh_dh p q x := by
    apply Subtype.ext
    rw [T_val, T_val, zero_val]
    by_cases h : fl n (p + 2) q
    · rw [if_neg (by unfold fl at *; omega)]
    · rw [vz x h]; simp
  dv_dv p q x := by
    apply Subtype.ext
    rw [T_val, T_val, zero_val]
    by_cases h : fl n p (q + 2)
    · rw [if_neg (by unfold fl at *; omega)]
    · rw [vz x h]; simp
  dh_dv p q x := by
    apply Subtype.ext
    show (if fl n p q then (if fl n (p + 1) q then x.1 else 0) else 0) +
      (if fl n p q then (if fl n p (q + 1) then x.1 else 0) else 0) = 0
    by_cases h : fl n (p + 1) (q + 1)
    · have : ¬ fl n p q := by unfold fl at *; omega
      simp [this]
    · rw [vz x h]; simp
  leftEdge := edge n
  rightEdge := edge n
  augV p := T
  augH q := T
  augV_dv p x := by
    apply Subtype.ext
    show (if p = n then (if fl n p 0 then x.1 else 0) else 0) = 0
    by_cases h : fl n p 1
    · have : ¬ p = n := by unfold fl at *; omega
      simp [this]
    · rw [vz x h]; simp
  augV_comm p x := by
    apply Subtype.ext
    show (if p = n then (if p + 1 = n then x.1 else 0) else 0) =
      (if p = n then (if fl n p 0 then x.1 else 0) else 0)
    by_cases h : fl n (p + 1) 0
    · have : ¬ p = n := by unfold fl at *; omega
      simp [this]
    · rw [vz x h]; simp
  augH_dh q x := by
    apply Subtype.ext
    show (if q = n then (if fl n 0 q then x.1 else 0) else 0) = 0
    by_cases h : fl n 1 q
    · have : ¬ q = n := by unfold fl at *; omega
      simp [this]
    · rw [vz x h]; simp
  augH_comm q x := by
    apply Subtype.ext
    show (if q = n then (if q + 1 = n then x.1 else 0) else 0) =
      (if q = n then (if fl n 0 q then x.1 else 0) else 0)
    by_cases h : fl n 0 (q + 1)
    · have : ¬ q = n := by unfold fl at *; omega
      simp [this]
    · rw [vz x h]; simp

theorem liftT (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R]
    (x : (Z2G P).Carrier) (hx : (if R then x.1 else 0) = 0) (himp : P → ¬Q → R) :
    ∃ y : (Z2G Q).Carrier, (T : AbHom (Z2G Q) (Z2G P)).toFun y = x := by
  refine ⟨⟨x.1, fun hq => ?_⟩, ?_⟩
  · by_cases hp : P
    · have := himp hp hq
      simpa [this] using hx
    · exact vz x hp
  · apply Subtype.ext
    show (if P then x.1 else 0) = x.1
    by_cases hp : P
    · simp [hp]
    · rw [vz x hp]; simp

theorem stair_cols (n : Nat) : ColsExact (stair n) := by
  refine ⟨fun p a => ?_, fun p x hx => ?_, fun p q x hx => ?_⟩
  · exact liftT (p = n) (fl n p 0) False a (by simp) (fun h1 h2 => h2 (Or.inl (by omega)))
  · have hx' := congrArg Subtype.val hx
    exact liftT (fl n p 0) (fl n p 1) (p = n) x hx' (fun h1 h2 => by unfold fl at *; omega)
  · have hx' := congrArg Subtype.val hx
    exact liftT (fl n p (q + 1)) (fl n p (q + 2)) (fl n p q) x hx'
      (fun h1 h2 => by unfold fl at *; omega)

theorem stair_rows (n : Nat) : RowsExact (stair n) := by
  refine ⟨fun q b => ?_, fun q x hx => ?_, fun p q x hx => ?_⟩
  · exact liftT (q = n) (fl n 0 q) False b (by simp) (fun h1 h2 => h2 (Or.inl (by omega)))
  · have hx' := congrArg Subtype.val hx
    exact liftT (fl n 0 q) (fl n 1 q) (q = n) x hx' (fun h1 h2 => by unfold fl at *; omega)
  · have hx' := congrArg Subtype.val hx
    exact liftT (fl n (p + 1) q) (fl n (p + 2) q) (fl n p q) x hx'
      (fun h1 h2 => by unfold fl at *; omega)

def coef (p1 q1 p2 q2 : Nat) : Prop := (p1 = 0 ∧ q1 = 1) ∨ (p2 = 1 ∧ q2 = 0)

instance (p1 q1 p2 q2 : Nat) : Decidable (coef p1 q1 p2 q2) := by unfold coef; infer_instance

def mulF (p1 q1 p2 q2 : Nat) (x : ((stair 1).obj p1 q1).Carrier)
    (y : ((stair 1).obj p2 q2).Carrier) : ((stair 2).obj (p1 + p2) (q1 + q2)).Carrier :=
  ⟨if fl 2 (p1 + p2) (q1 + q2) ∧ coef p1 q1 p2 q2 then x.1 * y.1 else 0, by
    intro h; simp [h]⟩

theorem mul_val (p1 q1 p2 q2 : Nat) (x : ((stair 1).obj p1 q1).Carrier)
    (y : ((stair 1).obj p2 q2).Carrier) : (mulF p1 q1 p2 q2 x y).1 =
      if fl 2 (p1 + p2) (q1 + q2) ∧ coef p1 q1 p2 q2 then x.1 * y.1 else 0 := rfl

theorem dh_val (n p q : Nat) (x : ((stair n).obj (p + 1) q).Carrier) :
    ((stair n).dh p q |>.toFun x).1 = if fl n p q then x.1 else 0 := rfl
theorem dv_val (n p q : Nat) (x : ((stair n).obj p (q + 1)).Carrier) :
    ((stair n).dv p q |>.toFun x).1 = if fl n p q then x.1 else 0 := rfl
theorem sadd_val (n p q : Nat) (a b : ((stair n).obj p q).Carrier) :
    (((stair n).obj p q).add a b).1 = a.1 + b.1 := rfl
theorem sign_val (n p q m : Nat) (a : ((stair n).obj p q).Carrier) :
    (signAct ((stair n).obj p q) m a).1 = a.1 := by
  unfold signAct
  split_ifs
  · rfl
  · show -a.1 = a.1
    exact ZMod.neg_eq_self_mod_two _
theorem cast_val (n : Nat) {p p' q q' : Nat} (hp : p = p') (hq : q = q')
    (a : ((stair n).obj p q).Carrier) : (castObj (stair n) hp hq a).1 = a.1 := by
  subst hp; subst hq; rfl
theorem sval (n p q : Nat) (a : ((stair n).obj p q).Carrier) :
    a.1 = if fl n p q then a.1 else 0 := by
  by_cases h : fl n p q
  · simp [h]
  · rw [if_neg h]; exact vz a h

theorem augV_val (n p : Nat) (x : ((stair n).obj p 0).Carrier) :
    ((stair n).augV p |>.toFun x).1 = if p = n then x.1 else 0 := rfl
theorem augH_val (n q : Nat) (x : ((stair n).obj 0 q).Carrier) :
    ((stair n).augH q |>.toFun x).1 = if q = n then x.1 else 0 := rfl

def pairing : DoubleComplexPairing (stair 1) (stair 1) (stair 2) where
  mul := mulF
  mulA p1 p2 a b := ⟨if p1 + p2 = 2 then a.1 * b.1 else 0, by intro h; simp [h]⟩
  mulB q1 q2 a b := ⟨if q1 + q2 = 2 then a.1 * b.1 else 0, by intro h; simp [h]⟩
  mul_add_left p1 q1 p2 q2 x1 x2 y := by
    apply Subtype.ext
    simp only [mul_val, sadd_val]
    split_ifs <;> ring
  mul_add_right p1 q1 p2 q2 x y1 y2 := by
    apply Subtype.ext
    simp only [mul_val, sadd_val]
    split_ifs <;> ring
  leibniz_dh_pos p1 q1 p2 q2 x y := by
    apply Subtype.ext
    simp only [mul_val, sadd_val, dh_val, dv_val, sign_val, cast_val]
    rw [sval 1 _ _ x, sval 1 _ _ y]
    generalize x.1 = a at *
    generalize y.1 = b at *
    clear x y
    rcases p1 with _ | _ | p1 <;>
      rcases q1 with _ | _ | q1 <;>
      rcases p2 with _ | _ | p2 <;>
      rcases q2 with _ | _ | q2 <;>
      simp +arith [fl, coef] <;> (revert a b; decide)
  leibniz_dh_zero_left q1 p2 q2 x y := by
    apply Subtype.ext
    simp only [mul_val, sadd_val, dh_val, dv_val, sign_val, cast_val]
    rw [sval 1 _ _ x, sval 1 _ _ y]
    generalize x.1 = a at *
    generalize y.1 = b at *
    clear x y
    rcases q1 with _ | _ | q1 <;>
      rcases p2 with _ | _ | p2 <;>
      rcases q2 with _ | _ | q2 <;>
      simp +arith [fl, coef] <;> (revert a b; decide)
  leibniz_dh_zero_right p1 q1 q2 x y := by
    apply Subtype.ext
    simp only [mul_val, sadd_val, dh_val, dv_val, sign_val, cast_val]
    rw [sval 1 _ _ x, sval 1 _ _ y]
    generalize x.1 = a at *
    generalize y.1 = b at *
    clear x y
    rcases p1 with _ | _ | p1 <;>
      rcases q1 with _ | _ | q1 <;>
      rcases q2 with _ | _ | q2 <;>
      simp +arith [fl, coef] <;> (revert a b; decide)
  leibniz_dv_pos p1 q1 p2 q2 x y := by
    apply Subtype.ext
    simp only [mul_val, sadd_val, dh_val, dv_val, sign_val, cast_val]
    rw [sval 1 _ _ x, sval 1 _ _ y]
    generalize x.1 = a at *
    generalize y.1 = b at *
    clear x y
    rcases p1 with _ | _ | p1 <;>
      rcases q1 with _ | _ | q1 <;>
      rcases p2 with _ | _ | p2 <;>
      rcases q2 with _ | _ | q2 <;>
      simp +arith [fl, coef] <;> (revert a b; decide)
  leibniz_dv_zero_left p1 p2 q2 x y := by
    apply Subtype.ext
    simp only [mul_val, sadd_val, dh_val, dv_val, sign_val, cast_val]
    rw [sval 1 _ _ x, sval 1 _ _ y]
    generalize x.1 = a at *
    generalize y.1 = b at *
    clear x y
    rcases p1 with _ | _ | p1 <;>
      rcases p2 with _ | _ | p2 <;>
      rcases q2 with _ | _ | q2 <;>
      simp +arith [fl, coef] <;> (revert a b; decide)
  leibniz_dv_zero_right p1 q1 p2 x y := by
    apply Subtype.ext
    simp only [mul_val, sadd_val, dh_val, dv_val, sign_val, cast_val]
    rw [sval 1 _ _ x, sval 1 _ _ y]
    generalize x.1 = a at *
    generalize y.1 = b at *
    clear x y
    rcases p1 with _ | _ | p1 <;>
      rcases q1 with _ | _ | q1 <;>
      rcases p2 with _ | _ | p2 <;>
      simp +arith [fl, coef] <;> (revert a b; decide)
  augV_mul p1 p2 x y := by
    apply Subtype.ext
    simp only [mul_val, augV_val]
    rw [sval 1 _ _ x, sval 1 _ _ y]
    generalize x.1 = a at *
    generalize y.1 = b at *
    clear x y
    rcases p1 with _ | _ | p1 <;>
      rcases p2 with _ | _ | p2 <;>
      simp +arith [fl, coef] <;> (revert a b; decide)
  augH_mul q1 q2 x y := by
    apply Subtype.ext
    simp only [mul_val, augH_val]
    rw [sval 1 _ _ x, sval 1 _ _ y]
    generalize x.1 = a at *
    generalize y.1 = b at *
    clear x y
    rcases q1 with _ | _ | q1 <;>
      rcases q2 with _ | _ | q2 <;>
      simp +arith [fl, coef] <;> (revert a b; decide)

def zz (n : Nat) : ZigZag (stair n) n where
  entry p q h := ⟨1, fun h' => absurd (Or.inl h) h'⟩
  zz_eq p q h1 h2 := by
    apply Subtype.ext
    show (if fl n p q then (1 : ZMod 2) else 0) + (if fl n p q then 1 else 0) = 0
    split_ifs <;> decide

theorem cyc (n : Nat) (x : ((edge (n + 1)).obj (n + 1)).Carrier) :
    IsCycle (edge (n + 1)) (n + 1) x := by
  apply Subtype.ext
  show (if n = n + 1 then x.1 else 0) = 0
  simp

theorem hom_inv (n m : Nat) (hm : m + 1 ≠ n) (x y : Cycles (edge n) m)
    (h : Relation.EqvGen (Homologous (edge n) m) x y) : x.1.1 = y.1.1 := by
  induction h with
  | rel a b hab =>
    obtain ⟨y', hy'⟩ := hab
    have h1 := congrArg Subtype.val hy'
    have h2 : (if m = n then y'.1 else (0 : ZMod 2)) = a.1.1 + -b.1.1 := h1
    rw [vz y' hm] at h2
    have h3 : a.1.1 + -b.1.1 = 0 := by rw [← h2]; split_ifs <;> rfl
    rw [← sub_eq_add_neg, sub_eq_zero] at h3
    exact h3
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem nz (n : Nat) (x : ((edge (n + 1)).obj (n + 1)).Carrier) (hx : x.1 = 1) :
    mkHomology (edge (n + 1)) (n + 1) ⟨x, cyc n x⟩ ≠ homologyZero (edge (n + 1)) (n + 1) := by
  intro h
  have := hom_inv (n + 1) (n + 1) (by omega) _ _ (Quot.eqvGen_exact h)
  rw [hx] at this
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  exact h1 this

theorem part4 : ∃ (D1 D2 D12 : AugDoubleComplex) (P : DoubleComplexPairing D1 D2 D12)
      (z1 : ZigZag D1 1) (z2 : ZigZag D2 1) (z12 : ZigZag D12 2)
      (hb1 : IsCycle D1.rightEdge 1 (rightEnd z1))
      (hb2 : IsCycle D2.rightEdge 1 (rightEnd z2))
      (hb12 : IsCycle D12.rightEdge 2 (rightEnd z12)),
      RowsExact D1 ∧ ColsExact D1 ∧ IsMinimal D1.leftEdge ∧
      RowsExact D2 ∧ ColsExact D2 ∧ IsMinimal D2.leftEdge ∧
      RowsExact D12 ∧ ColsExact D12 ∧ IsMinimal D12.leftEdge ∧
      leftEnd z12 = P.mulA 1 1 (leftEnd z1) (leftEnd z2) ∧
      rightEnd z12 = P.mulB 1 1 (rightEnd z1) (rightEnd z2) ∧
      mkHomology D1.rightEdge 1 ⟨rightEnd z1, hb1⟩ ≠ homologyZero D1.rightEdge 1 ∧
      mkHomology D2.rightEdge 1 ⟨rightEnd z2, hb2⟩ ≠ homologyZero D2.rightEdge 1 ∧
      mkHomology D12.rightEdge 2 ⟨rightEnd z12, hb12⟩ ≠ homologyZero D12.rightEdge 2 :=
  ⟨stair 1, stair 1, stair 2, pairing, zz 1, zz 1, zz 2, cyc 0 _, cyc 0 _, cyc 1 _,
    stair_rows 1, stair_cols 1, edge_min 1, stair_rows 1, stair_cols 1, edge_min 1,
    stair_rows 2, stair_cols 2, edge_min 2, Subtype.ext rfl, Subtype.ext rfl,
    nz 0 _ rfl, nz 0 _ rfl, nz 1 _ rfl⟩

end OMA.X112w3C

namespace OMA.X114w4b
open OMA.S_mo_389177

instance iAdd (G : AbGroup) : Add G.Carrier := ⟨G.add⟩
instance iZero (G : AbGroup) : Zero G.Carrier := ⟨G.zero⟩
instance iNeg (G : AbGroup) : Neg G.Carrier := ⟨G.neg⟩
instance iACG (G : AbGroup) : AddCommGroup G.Carrier :=
  { AddGroup.ofLeftAxioms G.add_assoc G.zero_add G.neg_add_cancel with add_comm := G.add_comm }

def am {G H : AbGroup} (f : AbHom G H) : G.Carrier →+ H.Carrier := AddMonoidHom.mk' f.toFun f.map_add

lemma hadd {G H : AbGroup} (f : AbHom G H) (a b : G.Carrier) :
    f.toFun (a + b) = f.toFun a + f.toFun b := f.map_add a b
lemma hzero {G H : AbGroup} (f : AbHom G H) : f.toFun 0 = 0 := map_zero (am f)
lemma hneg {G H : AbGroup} (f : AbHom G H) (a : G.Carrier) : f.toFun (-a) = -f.toFun a :=
  map_neg (am f) a
lemma hsub {G H : AbGroup} (f : AbHom G H) (a b : G.Carrier) :
    f.toFun (a - b) = f.toFun a - f.toFun b := map_sub (am f) a b

section bd
variable (C : ChainComplex) (n : Nat)

lemma bd_zero : IsBoundary C n 0 := ⟨0, hzero _⟩
lemma bd_add {a b : (C.obj n).Carrier} (ha : IsBoundary C n a) (hb : IsBoundary C n b) :
    IsBoundary C n (a + b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  exact ⟨x + y, by rw [hadd, hx, hy]⟩
lemma bd_neg {a : (C.obj n).Carrier} (ha : IsBoundary C n a) : IsBoundary C n (-a) := by
  obtain ⟨x, hx⟩ := ha
  exact ⟨-x, by rw [hneg, hx]⟩

lemma hom_iff (x y : Cycles C n) :
    mkHomology C n x = mkHomology C n y ↔ IsBoundary C n (x.1 - y.1) := by
  constructor
  · intro h
    have := Quot.eqvGen_exact h
    clear h
    induction this with
    | rel x y hxy =>
      have : IsBoundary C n (x.1 + -y.1) := hxy
      rwa [← sub_eq_add_neg] at this
    | refl x => rw [sub_self]; exact bd_zero C n
    | symm x y _ ih => have := bd_neg C n ih; rwa [neg_sub] at this
    | trans x y z _ _ ih1 ih2 =>
      have := bd_add C n ih1 ih2; rwa [sub_add_sub_cancel] at this
  · intro h
    apply Quot.sound
    show IsBoundary C n (x.1 + -y.1)
    rwa [← sub_eq_add_neg]

end bd

section zz
variable {D : AugDoubleComplex}

lemma zz' {n : Nat} (z : ZigZag D n) (p q : Nat) (h1 : (p + 1) + q = n) (h2 : p + (q + 1) = n) :
    (D.dh p q).toFun (z.entry (p + 1) q h1) + (D.dv p q).toFun (z.entry p (q + 1) h2) = 0 :=
  z.zz_eq p q h1 h2

lemma dh_dv' (p q : Nat) (x : (D.obj (p + 1) (q + 1)).Carrier) :
    (D.dh p q).toFun ((D.dv (p + 1) q).toFun x) + (D.dv p q).toFun ((D.dh p (q + 1)).toFun x) = 0 :=
  D.dh_dv p q x

lemma dv_dh_eq (p q : Nat) (x : (D.obj (p + 1) (q + 1)).Carrier) :
    (D.dv p q).toFun ((D.dh p (q + 1)).toFun x) = -(D.dh p q).toFun ((D.dv (p + 1) q).toFun x) :=
  eq_neg_of_add_eq_zero_right (dh_dv' p q x)

lemma dh_dh' (p q : Nat) (x : (D.obj (p + 2) q).Carrier) :
    (D.dh p q).toFun ((D.dh (p + 1) q).toFun x) = 0 := D.dh_dh p q x

lemma augV_dv' (p : Nat) (x : (D.obj p 1).Carrier) : (D.augV p).toFun ((D.dv p 0).toFun x) = 0 :=
  D.augV_dv p x
lemma augH_dh' (q : Nat) (x : (D.obj 1 q).Carrier) : (D.augH q).toFun ((D.dh 0 q).toFun x) = 0 :=
  D.augH_dh q x

lemma leftEnd_cycle {n : Nat} (z : ZigZag D n) : IsCycle D.leftEdge n (leftEnd z) := by
  cases n with
  | zero => trivial
  | succ k =>
    show (D.leftEdge.d k).toFun ((D.augV (k + 1)).toFun (z.entry (k + 1) 0 rfl)) = 0
    rw [D.augV_comm]
    have h := zz' z k 0 rfl rfl
    rw [eq_neg_of_add_eq_zero_left h, hneg, augV_dv', neg_zero]

lemma rightEnd_cycle {n : Nat} (z : ZigZag D n) : IsCycle D.rightEdge n (rightEnd z) := by
  cases n with
  | zero => trivial
  | succ k =>
    show (D.rightEdge.d k).toFun ((D.augH (k + 1)).toFun (z.entry 0 (k + 1) (Nat.zero_add _))) = 0
    rw [D.augH_comm]
    have h := zz' z 0 k (by omega) (by omega)
    rw [eq_neg_of_add_eq_zero_right h, hneg, augH_dh', neg_zero]

def zsub {n : Nat} (z z' : ZigZag D n) : ZigZag D n where
  entry p q h := z.entry p q h - z'.entry p q h
  zz_eq p q h1 h2 := by
    show (D.dh p q).toFun (z.entry (p + 1) q h1 - z'.entry (p + 1) q h1) +
      (D.dv p q).toFun (z.entry p (q + 1) h2 - z'.entry p (q + 1) h2) = 0
    rw [hsub, hsub]
    calc _ = ((D.dh p q).toFun (z.entry (p + 1) q h1) + (D.dv p q).toFun (z.entry p (q + 1) h2)) -
          ((D.dh p q).toFun (z'.entry (p + 1) q h1) + (D.dv p q).toFun (z'.entry p (q + 1) h2)) := by abel
      _ = 0 := by rw [zz' z, zz' z', sub_zero]

def zadd {n : Nat} (z z' : ZigZag D n) : ZigZag D n where
  entry p q h := z.entry p q h + z'.entry p q h
  zz_eq p q h1 h2 := by
    show (D.dh p q).toFun (z.entry (p + 1) q h1 + z'.entry (p + 1) q h1) +
      (D.dv p q).toFun (z.entry p (q + 1) h2 + z'.entry p (q + 1) h2) = 0
    rw [hadd, hadd]
    calc _ = ((D.dh p q).toFun (z.entry (p + 1) q h1) + (D.dv p q).toFun (z.entry p (q + 1) h2)) +
          ((D.dh p q).toFun (z'.entry (p + 1) q h1) + (D.dv p q).toFun (z'.entry p (q + 1) h2)) := by abel
      _ = 0 := by rw [zz' z, zz' z', add_zero]

lemma zsub_left {n : Nat} (z z' : ZigZag D n) : leftEnd (zsub z z') = leftEnd z - leftEnd z' := hsub _ _ _
lemma zsub_right {n : Nat} (z z' : ZigZag D n) : rightEnd (zsub z z') = rightEnd z - rightEnd z' :=
  hsub _ _ _
lemma zadd_left {n : Nat} (z z' : ZigZag D n) : leftEnd (zadd z z') = leftEnd z + leftEnd z' := hadd _ _ _
lemma zadd_right {n : Nat} (z z' : ZigZag D n) : rightEnd (zadd z z') = rightEnd z + rightEnd z' :=
  hadd _ _ _

end zz

def tr (C : ChainComplex) {a b : Nat} (h : a = b) (x : (C.obj a).Carrier) : (C.obj b).Carrier := h ▸ x

section LA
variable (D : AugDoubleComplex) (hc : ColsExact D) (n : Nat) (x : (D.leftEdge.obj n).Carrier)

open Classical in
noncomputable def stf (D : AugDoubleComplex) (hc : ColsExact D) (n : Nat) (x : (D.leftEdge.obj n).Carrier) :
    (q : Nat) → (p : Nat) → p + q = n → (D.obj p q).Carrier
  | 0, p, h => Classical.choose (hc.1 p (tr D.leftEdge (show n = p by omega) x))
  | q + 1, p, _ =>
    if hh : ∃ w : (D.obj p (q + 1)).Carrier,
        (D.dv p q).toFun w = -(D.dh p q).toFun (stf D hc n x q (p + 1) (by omega)) then Classical.choose hh else 0

lemma stf_zero (p : Nat) (h : p + 0 = n) :
    (D.augV p).toFun (stf D hc n x 0 p h) = tr D.leftEdge (show n = p by omega) x := by
  rw [stf]; exact
  Classical.choose_spec (hc.1 p _)

lemma stf_succ (q p : Nat) (h : p + (q + 1) = n) (h' : p + 1 + q = n)
    (hh : ∃ w : (D.obj p (q + 1)).Carrier,
        (D.dv p q).toFun w = -(D.dh p q).toFun (stf D hc n x q (p + 1) h')) :
    (D.dv p q).toFun (stf D hc n x (q + 1) p h) = -(D.dh p q).toFun (stf D hc n x q (p + 1) h') := by
  rw [stf, dif_pos hh]
  exact Classical.choose_spec hh

lemma stf_ex (hx : IsCycle D.leftEdge n x) : ∀ (q p : Nat) (h' : p + 1 + q = n),
    ∃ w : (D.obj p (q + 1)).Carrier,
        (D.dv p q).toFun w = -(D.dh p q).toFun (stf D hc n x q (p + 1) h') := by
  intro q
  induction q with
  | zero =>
    intro p h'
    apply hc.2.1 p
    show (D.augV p).toFun (-(D.dh p 0).toFun (stf D hc n x 0 (p + 1) h')) = 0
    rw [hneg, ← D.augV_comm, stf_zero]
    subst h'
    have : (D.leftEdge.d p).toFun x = 0 := hx
    rw [neg_eq_zero]
    exact this
  | succ q ih =>
    intro p h'
    apply hc.2.2 p q
    show (D.dv p q).toFun (-(D.dh p (q + 1)).toFun (stf D hc n x (q + 1) (p + 1) h')) = 0
    rw [hneg, dv_dh_eq, stf_succ D hc n x q (p + 1) h' (by omega) (ih (p + 1) (by omega)), hneg,
      dh_dh', neg_zero, neg_zero, neg_zero]

noncomputable def zzA (hx : IsCycle D.leftEdge n x) : ZigZag D n where
  entry p q h := stf D hc n x q p h
  zz_eq p q h1 h2 := by
    show (D.dh p q).toFun (stf D hc n x q (p + 1) h1) + (D.dv p q).toFun (stf D hc n x (q + 1) p h2) = 0
    rw [stf_succ D hc n x q p h2 h1 (stf_ex D hc n x hx q p h1), add_neg_cancel]

lemma zzA_left (hx : IsCycle D.leftEdge n x) : leftEnd (zzA D hc n x hx) = x :=
  stf_zero D hc n x n rfl

end LA

section LC
variable (D : AugDoubleComplex) (hc : ColsExact D) (n : Nat) (z : ZigZag D n)
  (a' : (D.leftEdge.obj (n + 1)).Carrier)

open Classical in
noncomputable def gf (D : AugDoubleComplex) (hc : ColsExact D) (n : Nat) (z : ZigZag D n)
    (a' : (D.leftEdge.obj (n + 1)).Carrier) :
    (q : Nat) → (p : Nat) → p + q = n + 1 → (D.obj p q).Carrier
  | 0, p, h => Classical.choose (hc.1 p (tr D.leftEdge (show n + 1 = p by omega) a'))
  | q + 1, p, h =>
    if hh : ∃ w : (D.obj p (q + 1)).Carrier,
        (D.dv p q).toFun w = z.entry p q (by omega) - (D.dh p q).toFun (gf D hc n z a' q (p + 1) (by omega))
    then Classical.choose hh else 0

lemma gf_zero (p : Nat) (h : p + 0 = n + 1) :
    (D.augV p).toFun (gf D hc n z a' 0 p h) = tr D.leftEdge (show n + 1 = p by omega) a' := by
  rw [gf]; exact
  Classical.choose_spec (hc.1 p _)

lemma gf_succ (q p : Nat) (h : p + (q + 1) = n + 1) (h' : p + 1 + q = n + 1) (h'' : p + q = n)
    (hh : ∃ w : (D.obj p (q + 1)).Carrier,
        (D.dv p q).toFun w = z.entry p q h'' - (D.dh p q).toFun (gf D hc n z a' q (p + 1) h')) :
    (D.dv p q).toFun (gf D hc n z a' (q + 1) p h) =
      z.entry p q h'' - (D.dh p q).toFun (gf D hc n z a' q (p + 1) h') := by
  rw [gf, dif_pos hh]
  exact Classical.choose_spec hh

lemma gf_ex (ha : (D.leftEdge.d n).toFun a' = leftEnd z) : ∀ (q p : Nat) (h' : p + 1 + q = n + 1)
    (h'' : p + q = n), ∃ w : (D.obj p (q + 1)).Carrier,
        (D.dv p q).toFun w = z.entry p q h'' - (D.dh p q).toFun (gf D hc n z a' q (p + 1) h') := by
  intro q
  induction q with
  | zero =>
    intro p h' h''
    apply hc.2.1 p
    obtain rfl : p = n := by omega
    show (D.augV p).toFun (z.entry p 0 h'' - (D.dh p 0).toFun (gf D hc p z a' 0 (p + 1) h')) = 0
    rw [hsub, ← D.augV_comm, gf_zero]
    exact sub_eq_zero.mpr ha.symm
  | succ q ih =>
    intro p h' h''
    apply hc.2.2 p q
    show (D.dv p q).toFun (z.entry p (q + 1) h'' - (D.dh p (q + 1)).toFun (gf D hc n z a' (q + 1) (p + 1) h')) = 0
    rw [hsub, dv_dh_eq, gf_succ D hc n z a' q (p + 1) h' (by omega) (by omega) (ih (p + 1) (by omega) (by omega)),
      hsub, dh_dh', sub_zero, eq_neg_of_add_eq_zero_right (zz' z p q (by omega) h'')]
    abel

lemma lemC (D : AugDoubleComplex) (hc : ColsExact D) (n : Nat) (z : ZigZag D n)
  (a' : (D.leftEdge.obj (n + 1)).Carrier) (ha : (D.leftEdge.d n).toFun a' = leftEnd z) : IsBoundary D.rightEdge n (rightEnd z) := by
  refine ⟨(D.augH (n + 1)).toFun (gf D hc n z a' (n + 1) 0 (by omega)), ?_⟩
  rw [D.augH_comm, gf_succ D hc n z a' n 0 (by omega) (by omega) (by omega)
    (gf_ex D hc n z a' ha n 0 (by omega) (by omega)), hsub, augH_dh', sub_zero]
  rfl

end LC

lemma lemC' (D : AugDoubleComplex) (hc : ColsExact D) (n : Nat) (z : ZigZag D n)
    (h : IsBoundary D.leftEdge n (leftEnd z)) : IsBoundary D.rightEdge n (rightEnd z) := by
  obtain ⟨a', ha⟩ := h
  exact lemC D hc n z a' ha


def DT (D : AugDoubleComplex) : AugDoubleComplex where
  obj p q := D.obj q p
  dh p q := D.dv q p
  dv p q := D.dh q p
  dh_dh p q x := D.dv_dv q p x
  dv_dv p q x := D.dh_dh q p x
  dh_dv p q x := ((D.obj q p).add_comm _ _).trans (D.dh_dv q p x)
  leftEdge := D.rightEdge
  rightEdge := D.leftEdge
  augV p := D.augH p
  augH q := D.augV q
  augV_dv p x := D.augH_dh p x
  augV_comm p x := D.augH_comm p x
  augH_dh q x := D.augV_dv q x
  augH_comm q x := D.augV_comm q x

lemma colsT (D : AugDoubleComplex) (hr : RowsExact D) : ColsExact (DT D) :=
  ⟨hr.1, hr.2.1, fun p q x h => hr.2.2 q p x h⟩

def zT {D : AugDoubleComplex} {n : Nat} (z : ZigZag D n) : ZigZag (DT D) n where
  entry p q h := z.entry q p (by omega)
  zz_eq p q h1 h2 := ((D.obj q p).add_comm _ _).trans (z.zz_eq q p (by omega) (by omega))

def zT' {D : AugDoubleComplex} {n : Nat} (z : ZigZag (DT D) n) : ZigZag D n where
  entry p q h := z.entry q p (by omega)
  zz_eq p q h1 h2 := ((D.obj p q).add_comm _ _).trans (z.zz_eq q p (by omega) (by omega))

lemma relT {D : AugDoubleComplex} {n : Nat} {a : Homology D.leftEdge n} {b : Homology D.rightEdge n}
    (h : ZigZagRel D n a b) : ZigZagRel (DT D) n b a := by
  obtain ⟨z, ha, hb, h1, h2⟩ := h
  exact ⟨zT z, hb, ha, h2, h1⟩

lemma relT' {D : AugDoubleComplex} {n : Nat} {a : Homology D.leftEdge n} {b : Homology D.rightEdge n}
    (h : ZigZagRel (DT D) n b a) : ZigZagRel D n a b := by
  obtain ⟨z, ha, hb, h1, h2⟩ := h
  exact ⟨zT' z, hb, ha, h2, h1⟩

lemma part1a (D : AugDoubleComplex) (hc : ColsExact D) (n : Nat) :
    ∀ a, ∃ b, ZigZagRel D n a b ∧ ∀ b', ZigZagRel D n a b' → b' = b := by
  intro a
  induction a using Quot.ind with
  | mk x =>
    let z := zzA D hc n x.1 x.2
    refine ⟨mkHomology D.rightEdge n ⟨rightEnd z, rightEnd_cycle z⟩,
      ⟨z, leftEnd_cycle z, rightEnd_cycle z, ?_, rfl⟩, ?_⟩
    · have : (⟨leftEnd z, leftEnd_cycle z⟩ : Cycles D.leftEdge n) = x := Subtype.ext (zzA_left D hc n x.1 x.2)
      rw [this]; rfl
    · rintro b' ⟨z', ha', hb', h1, h2⟩
      rw [← h2]
      apply (hom_iff _ _ _ _).2
      show IsBoundary _ _ (rightEnd z' - rightEnd z)
      rw [← zsub_right]
      apply lemC' D hc n
      rw [zsub_left]
      have := (hom_iff D.leftEdge n ⟨_, ha'⟩ x).1 h1
      show IsBoundary _ _ (leftEnd z' - leftEnd (zzA D hc n x.1 x.2))
      rw [zzA_left]; exact this

lemma part1b (D : AugDoubleComplex) (hr : RowsExact D) (n : Nat) :
    ∀ b, ∃ a, ZigZagRel D n a b ∧ ∀ a', ZigZagRel D n a' b → a' = a := by
  intro b
  obtain ⟨a, h1, h2⟩ := part1a (DT D) (colsT D hr) n b
  exact ⟨a, relT' h1, fun a' h => h2 a' (relT h)⟩

lemma part1c (D : AugDoubleComplex) (n : Nat) :
    ∀ (x1 x2 : Cycles D.leftEdge n) (y1 y2 : Cycles D.rightEdge n)
        (hx : IsCycle D.leftEdge n ((D.leftEdge.obj n).add x1.1 x2.1))
        (hy : IsCycle D.rightEdge n ((D.rightEdge.obj n).add y1.1 y2.1)),
        ZigZagRel D n (mkHomology D.leftEdge n x1) (mkHomology D.rightEdge n y1) →
        ZigZagRel D n (mkHomology D.leftEdge n x2) (mkHomology D.rightEdge n y2) →
        ZigZagRel D n (mkHomology D.leftEdge n ⟨_, hx⟩) (mkHomology D.rightEdge n ⟨_, hy⟩) := by
  rintro x1 x2 y1 y2 hx hy ⟨z1, a1, b1, e1, f1⟩ ⟨z2, a2, b2, e2, f2⟩
  refine ⟨zadd z1 z2, leftEnd_cycle _, rightEnd_cycle _, ?_, ?_⟩
  · apply (hom_iff _ _ _ _).2
    show IsBoundary _ _ (leftEnd (zadd z1 z2) - (x1.1 + x2.1))
    rw [zadd_left]
    have := bd_add _ _ ((hom_iff _ _ _ _).1 e1) ((hom_iff _ _ _ _).1 e2)
    convert this using 1
    show _ = (leftEnd z1 - x1.1) + (leftEnd z2 - x2.1)
    abel
  · apply (hom_iff _ _ _ _).2
    show IsBoundary _ _ (rightEnd (zadd z1 z2) - (y1.1 + y2.1))
    rw [zadd_right]
    have := bd_add _ _ ((hom_iff _ _ _ _).1 f1) ((hom_iff _ _ _ _).1 f2)
    convert this using 1
    show _ = (rightEnd z1 - y1.1) + (rightEnd z2 - y2.1)
    abel

lemma part2 (D : AugDoubleComplex) (hr : RowsExact D) (hc : ColsExact D) (hmin : IsMinimal D.leftEdge)
    (n : Nat) :
      (∀ x : (D.leftEdge.obj n).Carrier,
        ∃ b : Homology D.rightEdge n,
          (∃ (z : ZigZag D n) (hb : IsCycle D.rightEdge n (rightEnd z)),
            leftEnd z = x ∧ mkHomology D.rightEdge n ⟨rightEnd z, hb⟩ = b) ∧
          (∀ b' (z' : ZigZag D n) (hb' : IsCycle D.rightEdge n (rightEnd z')),
            leftEnd z' = x → mkHomology D.rightEdge n ⟨rightEnd z', hb'⟩ = b' → b' = b)) ∧
      (∀ b : Homology D.rightEdge n,
        ∃ x : (D.leftEdge.obj n).Carrier,
          (∃ (z : ZigZag D n) (hb : IsCycle D.rightEdge n (rightEnd z)),
            leftEnd z = x ∧ mkHomology D.rightEdge n ⟨rightEnd z, hb⟩ = b) ∧
          (∀ x' (z' : ZigZag D n) (hb' : IsCycle D.rightEdge n (rightEnd z')),
            leftEnd z' = x' → mkHomology D.rightEdge n ⟨rightEnd z', hb'⟩ = b → x' = x)) := by
  constructor
  · intro x
    have hx : IsCycle D.leftEdge n x := by
      cases n with
      | zero => trivial
      | succ k => exact hmin k x
    let z := zzA D hc n x hx
    refine ⟨mkHomology D.rightEdge n ⟨rightEnd z, rightEnd_cycle z⟩,
      ⟨z, rightEnd_cycle z, zzA_left D hc n x hx, rfl⟩, ?_⟩
    rintro b' z' hb' hz' rfl
    apply (hom_iff _ _ _ _).2
    show IsBoundary _ _ (rightEnd z' - rightEnd z)
    rw [← zsub_right]
    apply lemC' D hc n
    rw [zsub_left, hz']
    show IsBoundary _ _ (x - leftEnd (zzA D hc n x hx))
    rw [zzA_left, sub_self]
    exact bd_zero _ _
  · intro b
    induction b using Quot.ind with
    | mk y =>
      let zt := zzA (DT D) (colsT D hr) n y.1 y.2
      let z : ZigZag D n := zT' zt
      have hzr : rightEnd z = y.1 := zzA_left (DT D) (colsT D hr) n y.1 y.2
      refine ⟨leftEnd z, ⟨z, rightEnd_cycle z, rfl, ?_⟩, ?_⟩
      · have : (⟨rightEnd z, rightEnd_cycle z⟩ : Cycles D.rightEdge n) = y := Subtype.ext hzr
        rw [this]; rfl
      · rintro x' z' hb' rfl h
        have hbd := (hom_iff D.rightEdge n ⟨_, hb'⟩ y).1 h
        have hb2 : IsBoundary (DT D).leftEdge n (leftEnd (zT (zsub z' z))) := by
          show IsBoundary D.rightEdge n (rightEnd (zsub z' z))
          rw [zsub_right, hzr]; exact hbd
        obtain ⟨w, hw⟩ := lemC' (DT D) (colsT D hr) n (zT (zsub z' z)) hb2
        have hw' : (D.leftEdge.d n).toFun w = leftEnd z' - leftEnd z := by
          rw [← zsub_left]; exact hw
        have h0 : (D.leftEdge.d n).toFun w = 0 := hmin n w
        rw [h0] at hw'
        exact (sub_eq_zero.mp hw'.symm)

end OMA.X114w4b

namespace OMA.X114w4c
open OMA.S_mo_389177


def am {G H : AbGroup} (f : AbHom G H) : G.Carrier →+ H.Carrier := AddMonoidHom.mk' f.toFun f.map_add
lemma am_apply {G H : AbGroup} (f : AbHom G H) (x : G.Carrier) : am f x = f.toFun x := rfl
lemma hzero {G H : AbGroup} (f : AbHom G H) : f.toFun 0 = 0 := map_zero (am f)

section K
variable {D1 D2 D12 : AugDoubleComplex}

lemma castObj_add {D : AugDoubleComplex} {p p' q q' : Nat} (hp : p = p') (hq : q = q')
    (u v : (D.obj p q).Carrier) : castObj D hp hq (u + v) = castObj D hp hq u + castObj D hp hq v := by
  subst hp; subst hq; rfl

lemma castObj_zero {D : AugDoubleComplex} {p p' q q' : Nat} (hp : p = p') (hq : q = q') :
    castObj D hp hq (0 : (D.obj p q).Carrier) = 0 := by
  subst hp; subst hq; rfl

lemma sgn_add (G : AbGroup) (k : Nat) (u v : G.Carrier) :
    signAct G k (u + v) = signAct G k u + signAct G k v := by
  unfold signAct
  split_ifs
  · rfl
  · exact neg_add u v

def sgnH (G : AbGroup) (k : Nat) : G.Carrier →+ G.Carrier := AddMonoidHom.mk' (signAct G k) (sgn_add G k)

lemma sgnH_apply (G : AbGroup) (k : Nat) (u : G.Carrier) : sgnH G k u = signAct G k u := rfl

lemma sign_congr (G : AbGroup) {k k' : Nat} (h : k = k') (u : G.Carrier) :
    signAct G k u = signAct G k' u := by subst h; rfl

def mulL (P : DoubleComplexPairing D1 D2 D12) (a c b d : Nat) (v : (D2.obj b d).Carrier) :
    (D1.obj a c).Carrier →+ (D12.obj (a + b) (c + d)).Carrier :=
  AddMonoidHom.mk' (fun u => P.mul a c b d u v) (fun u u' => P.mul_add_left a c b d u u' v)

def mulR (P : DoubleComplexPairing D1 D2 D12) (a c b d : Nat) (u : (D1.obj a c).Carrier) :
    (D2.obj b d).Carrier →+ (D12.obj (a + b) (c + d)).Carrier :=
  AddMonoidHom.mk' (fun v => P.mul a c b d u v) (fun v v' => P.mul_add_right a c b d u v v')

def M (P : DoubleComplexPairing D1 D2 D12) {p q : Nat} (a c b d : Nat) (u : (D1.obj a c).Carrier)
    (v : (D2.obj b d).Carrier) (hp : a + b = p) (hq : c + d = q) : (D12.obj p q).Carrier :=
  castObj D12 hp hq (P.mul a c b d u v)

open Classical in
noncomputable def pick {α : Type} [Zero α] (Pr : Nat → Nat → Nat → Prop)
    (f : ∀ c b d, Pr c b d → α) : α :=
  if h : ∃ t : Nat × Nat × Nat, Pr t.1 t.2.1 t.2.2 then f _ _ _ (Classical.choose_spec h) else 0

lemma fcongr {α : Type} {Pr : Nat → Nat → Nat → Prop} (f : ∀ c b d, Pr c b d → α)
    {c b d c' b' d' : Nat} (e1 : c = c') (e2 : b = b') (e3 : d = d') (h : Pr c b d) (h' : Pr c' b' d') :
    f c b d h = f c' b' d' h' := by
  subst e1; subst e2; subst e3; rfl

lemma pick_eq {α : Type} [Zero α] (Pr : Nat → Nat → Nat → Prop) (f : ∀ c b d, Pr c b d → α)
    (huniq : ∀ c b d c' b' d', Pr c b d → Pr c' b' d' → c = c' ∧ b = b' ∧ d = d')
    {c b d : Nat} (h : Pr c b d) : pick Pr f = f c b d h := by
  unfold pick
  have hex : ∃ t : Nat × Nat × Nat, Pr t.1 t.2.1 t.2.2 := ⟨(c, b, d), h⟩
  rw [dif_pos hex]
  obtain ⟨e1, e2, e3⟩ := huniq _ _ _ _ _ _ (Classical.choose_spec hex) h
  exact fcongr f e1 e2 e3 _ _

lemma pick_zero {α : Type} [Zero α] (Pr : Nat → Nat → Nat → Prop) (f : ∀ c b d, Pr c b d → α)
    (h : ∀ c b d, ¬ Pr c b d) : pick Pr f = 0 := by
  unfold pick
  rw [dif_neg]
  rintro ⟨⟨c, b, d⟩, ht⟩
  exact h c b d ht

-- normalized Leibniz rules
lemma LdhA (P : DoubleComplexPairing D1 D2 D12) {p q k c j d : Nat} (hp : (k + 1) + (j + 1) = p + 1)
    (hq : c + d = q) (hp1 : k + (j + 1) = p) (hp2 : (k + 1) + j = p)
    (x : (D1.obj (k + 1) c).Carrier) (y : (D2.obj (j + 1) d).Carrier) :
    (D12.dh p q).toFun (M P (k + 1) c (j + 1) d x y hp hq) =
      M P k c (j + 1) d ((D1.dh k c).toFun x) y hp1 hq +
        signAct (D12.obj p q) (k + 1 + c) (M P (k + 1) c j d x ((D2.dh j d).toFun y) hp2 hq) := by
  obtain rfl : p = k + j + 1 := by omega
  subst hq
  exact P.leibniz_dh_pos k c j d x y

lemma LdhB (P : DoubleComplexPairing D1 D2 D12) {p q c j d : Nat} (hp : 0 + (j + 1) = p + 1)
    (hq : c + d = q) (hp2 : 0 + j = p)
    (x : (D1.obj 0 c).Carrier) (y : (D2.obj (j + 1) d).Carrier) :
    (D12.dh p q).toFun (M P 0 c (j + 1) d x y hp hq) =
      signAct (D12.obj p q) c (M P 0 c j d x ((D2.dh j d).toFun y) hp2 hq) := by
  obtain rfl : j = p := by omega
  subst hq
  exact P.leibniz_dh_zero_left c j d x y

lemma LdhC (P : DoubleComplexPairing D1 D2 D12) {p q k c d : Nat} (hp : (k + 1) + 0 = p + 1)
    (hq : c + d = q) (hp1 : k + 0 = p)
    (x : (D1.obj (k + 1) c).Carrier) (y : (D2.obj 0 d).Carrier) :
    (D12.dh p q).toFun (M P (k + 1) c 0 d x y hp hq) =
      M P k c 0 d ((D1.dh k c).toFun x) y hp1 hq := by
  obtain rfl : k = p := by omega
  subst hq
  exact P.leibniz_dh_zero_right k c d x y

lemma LdvA (P : DoubleComplexPairing D1 D2 D12) {p q a k b j : Nat} (hp : a + b = p)
    (hq : (k + 1) + (j + 1) = q + 1) (hq1 : k + (j + 1) = q) (hq2 : (k + 1) + j = q)
    (x : (D1.obj a (k + 1)).Carrier) (y : (D2.obj b (j + 1)).Carrier) :
    (D12.dv p q).toFun (M P a (k + 1) b (j + 1) x y hp hq) =
      M P a k b (j + 1) ((D1.dv a k).toFun x) y hp hq1 +
        signAct (D12.obj p q) (a + k + 1) (M P a (k + 1) b j x ((D2.dv b j).toFun y) hp hq2) := by
  obtain rfl : q = k + j + 1 := by omega
  subst hp
  exact P.leibniz_dv_pos a k b j x y

lemma LdvB (P : DoubleComplexPairing D1 D2 D12) {p q a b j : Nat} (hp : a + b = p)
    (hq : 0 + (j + 1) = q + 1) (hq2 : 0 + j = q)
    (x : (D1.obj a 0).Carrier) (y : (D2.obj b (j + 1)).Carrier) :
    (D12.dv p q).toFun (M P a 0 b (j + 1) x y hp hq) =
      signAct (D12.obj p q) a (M P a 0 b j x ((D2.dv b j).toFun y) hp hq2) := by
  obtain rfl : j = q := by omega
  subst hp
  exact P.leibniz_dv_zero_left a b j x y

lemma LdvC (P : DoubleComplexPairing D1 D2 D12) {p q a k b : Nat} (hp : a + b = p)
    (hq : (k + 1) + 0 = q + 1) (hq1 : k + 0 = q)
    (x : (D1.obj a (k + 1)).Carrier) (y : (D2.obj b 0).Carrier) :
    (D12.dv p q).toFun (M P a (k + 1) b 0 x y hp hq) =
      M P a k b 0 ((D1.dv a k).toFun x) y hp hq1 := by
  obtain rfl : k = q := by omega
  subst hp
  exact P.leibniz_dv_zero_right a k b x y


lemma zz1 {D : AugDoubleComplex} {n : Nat} (z : ZigZag D n) (p q : Nat) (h1 : (p + 1) + q = n)
    (h2 : p + (q + 1) = n) :
    (D.dh p q).toFun (z.entry (p + 1) q h1) + (D.dv p q).toFun (z.entry p (q + 1) h2) = 0 :=
  z.zz_eq p q h1 h2

end K

section S
variable {D1 D2 D12 : AugDoubleComplex} (P : DoubleComplexPairing D1 D2 D12) {m n : Nat}
  (z1 : ZigZag D1 m) (z2 : ZigZag D2 n)

noncomputable def S (p q a : Nat) : (D12.obj p q).Carrier :=
  pick (fun c b d => a + c = m ∧ b + d = n ∧ a + b = p ∧ c + d = q)
    (fun c b d h => M P a c b d (z1.entry a c h.1) (z2.entry b d h.2.1) h.2.2.1 h.2.2.2)

noncomputable def SXh (p q k : Nat) : (D12.obj p q).Carrier :=
  pick (fun c b d => k + 1 + c = m ∧ b + d = n ∧ k + b = p ∧ c + d = q)
    (fun c b d h => M P k c b d ((D1.dh k c).toFun (z1.entry (k + 1) c h.1)) (z2.entry b d h.2.1)
      h.2.2.1 h.2.2.2)

noncomputable def SXv (p q k : Nat) : (D12.obj p q).Carrier :=
  pick (fun c b d => k + (c + 1) = m ∧ b + d = n ∧ k + b = p ∧ c + d = q)
    (fun c b d h => M P k c b d ((D1.dv k c).toFun (z1.entry k (c + 1) h.1)) (z2.entry b d h.2.1)
      h.2.2.1 h.2.2.2)

noncomputable def SYh (p q a : Nat) : (D12.obj p q).Carrier :=
  pick (fun c j d => a + c = m ∧ j + 1 + d = n ∧ a + j = p ∧ c + d = q)
    (fun c j d h => M P a c j d (z1.entry a c h.1) ((D2.dh j d).toFun (z2.entry (j + 1) d h.2.1))
      h.2.2.1 h.2.2.2)

noncomputable def SYv (p q a : Nat) : (D12.obj p q).Carrier :=
  pick (fun c j d => a + c = m ∧ j + (d + 1) = n ∧ a + j = p ∧ c + d = q)
    (fun c j d h => M P a c j d (z1.entry a c h.1) ((D2.dv j d).toFun (z2.entry j (d + 1) h.2.1))
      h.2.2.1 h.2.2.2)

lemma SX_pair (p q k : Nat) : SXh P z1 z2 p q k + SXv P z1 z2 p q k = 0 := by
  by_cases hv : ∃ c b d, k + 1 + c = m ∧ b + d = n ∧ k + b = p ∧ c + d = q
  · obtain ⟨c, b, d, h⟩ := hv
    rw [SXh, pick_eq _ _ (by intros; omega) h, SXv,
      pick_eq _ _ (by intros; omega) (⟨by omega, h.2.1, h.2.2.1, h.2.2.2⟩ :
        k + (c + 1) = m ∧ b + d = n ∧ k + b = p ∧ c + d = q)]
    unfold M
    rw [← castObj_add]
    show castObj D12 _ _ (mulL P k c b d _ _ + mulL P k c b d _ _) = 0
    rw [← map_add, zz1 z1 k c, map_zero, castObj_zero]
  · rw [SXh, SXv, pick_zero, pick_zero, add_zero]
    · intro c b d h; exact hv ⟨c, b, d, by omega, h.2.1, h.2.2.1, h.2.2.2⟩
    · intro c b d h; exact hv ⟨c, b, d, h⟩

lemma SY_pair (p q a : Nat) : SYh P z1 z2 p q a + SYv P z1 z2 p q a = 0 := by
  by_cases hv : ∃ c j d, a + c = m ∧ j + 1 + d = n ∧ a + j = p ∧ c + d = q
  · obtain ⟨c, j, d, h⟩ := hv
    rw [SYh, pick_eq _ _ (by intros; omega) h, SYv,
      pick_eq _ _ (by intros; omega) (⟨h.1, by omega, h.2.2.1, h.2.2.2⟩ :
        a + c = m ∧ j + (d + 1) = n ∧ a + j = p ∧ c + d = q)]
    unfold M
    rw [← castObj_add]
    show castObj D12 _ _ (mulR P a c j d _ _ + mulR P a c j d _ _) = 0
    rw [← map_add, zz1 z2 j d, map_zero, castObj_zero]
  · rw [SYh, SYv, pick_zero, pick_zero, add_zero]
    · intro c j d h; exact hv ⟨c, j, d, h.1, by omega, h.2.2.1, h.2.2.2⟩
    · intro c j d h; exact hv ⟨c, j, d, h⟩


lemma dhS0 (p q : Nat) :
    (D12.dh p q).toFun (S P z1 z2 (p + 1) q 0) = sgnH (D12.obj p q) m (SYh P z1 z2 p q 0) := by
  by_cases hv : ∃ c b d, 0 + c = m ∧ b + d = n ∧ 0 + b = p + 1 ∧ c + d = q
  · obtain ⟨c, b, d, h⟩ := hv
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    rw [S, pick_eq _ _ (by intros; omega) h, SYh,
      pick_eq _ _ (by intros; omega) (⟨h.1, by omega, by omega, h.2.2.2⟩ :
        0 + c = m ∧ j + 1 + d = n ∧ 0 + j = p ∧ c + d = q),
      LdhB P h.2.2.1 h.2.2.2 (by omega), sgnH_apply, sign_congr _ (show c = m by omega)]
  · rw [S, SYh, pick_zero, pick_zero, map_zero, hzero]
    · intro c j d h; exact hv ⟨c, j + 1, d, h.1, by omega, by omega, h.2.2.2⟩
    · intro c b d h; exact hv ⟨c, b, d, h⟩

lemma dhS (p q k : Nat) :
    (D12.dh p q).toFun (S P z1 z2 (p + 1) q (k + 1)) =
      SXh P z1 z2 p q k + sgnH (D12.obj p q) m (SYh P z1 z2 p q (k + 1)) := by
  by_cases hv : ∃ c b d, k + 1 + c = m ∧ b + d = n ∧ k + 1 + b = p + 1 ∧ c + d = q
  · obtain ⟨c, b, d, h⟩ := hv
    cases b with
    | zero =>
      rw [S, pick_eq _ _ (by intros; omega) h, LdhC P h.2.2.1 h.2.2.2 (by omega), SXh,
        pick_eq _ _ (by intros; omega) (⟨h.1, h.2.1, by omega, h.2.2.2⟩ :
          k + 1 + c = m ∧ 0 + d = n ∧ k + 0 = p ∧ c + d = q),
        SYh, pick_zero, map_zero]
      · exact (add_zero _).symm
      · intro c' j d' h'; omega
    | succ j =>
      rw [S, pick_eq _ _ (by intros; omega) h, LdhA P h.2.2.1 h.2.2.2 (by omega) (by omega), SXh,
        pick_eq _ _ (by intros; omega) (⟨h.1, h.2.1, by omega, h.2.2.2⟩ :
          k + 1 + c = m ∧ (j + 1) + d = n ∧ k + (j + 1) = p ∧ c + d = q),
        SYh, pick_eq _ _ (by intros; omega) (⟨h.1, by omega, by omega, h.2.2.2⟩ :
          k + 1 + c = m ∧ j + 1 + d = n ∧ k + 1 + j = p ∧ c + d = q),
        sgnH_apply, sign_congr _ (show k + 1 + c = m by omega)]
  · rw [S, SXh, SYh, pick_zero, pick_zero, pick_zero, map_zero, hzero, add_zero]
    · intro c j d h; exact hv ⟨c, j + 1, d, h.1, by omega, by omega, h.2.2.2⟩
    · intro c b d h; exact hv ⟨c, b, d, h.1, h.2.1, by omega, h.2.2.2⟩
    · intro c b d h; exact hv ⟨c, b, d, h⟩

lemma dvS (p q a : Nat) :
    (D12.dv p q).toFun (S P z1 z2 p (q + 1) a) =
      SXv P z1 z2 p q a + sgnH (D12.obj p q) m (SYv P z1 z2 p q a) := by
  by_cases hv : ∃ c b d, a + c = m ∧ b + d = n ∧ a + b = p ∧ c + d = q + 1
  · obtain ⟨c, b, d, h⟩ := hv
    cases c with
    | zero =>
      obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨q, by omega⟩
      rw [S, pick_eq _ _ (by intros; omega) h, LdvB P h.2.2.1 h.2.2.2 (by omega), SXv, pick_zero,
        SYv, pick_eq _ _ (by intros; omega) (⟨h.1, by omega, h.2.2.1, by omega⟩ :
          a + 0 = m ∧ b + (j + 1) = n ∧ a + b = p ∧ 0 + j = q),
        sgnH_apply, sign_congr _ (show a = m by omega)]
      · exact (zero_add _).symm
      · intro c' b' d' h'; omega
    | succ k =>
      cases d with
      | zero =>
        rw [S, pick_eq _ _ (by intros; omega) h, LdvC P h.2.2.1 h.2.2.2 (by omega), SXv,
          pick_eq _ _ (by intros; omega) (⟨h.1, h.2.1, h.2.2.1, by omega⟩ :
            a + (k + 1) = m ∧ b + 0 = n ∧ a + b = p ∧ k + 0 = q),
          SYv, pick_zero, map_zero]
        · exact (add_zero _).symm
        · intro c' j d' h'; omega
      | succ j =>
        rw [S, pick_eq _ _ (by intros; omega) h, LdvA P h.2.2.1 h.2.2.2 (by omega) (by omega), SXv,
          pick_eq _ _ (by intros; omega) (⟨h.1, h.2.1, h.2.2.1, by omega⟩ :
            a + (k + 1) = m ∧ b + (j + 1) = n ∧ a + b = p ∧ k + (j + 1) = q),
          SYv, pick_eq _ _ (by intros; omega) (⟨h.1, by omega, h.2.2.1, by omega⟩ :
            a + (k + 1) = m ∧ b + (j + 1) = n ∧ a + b = p ∧ (k + 1) + j = q),
          sgnH_apply, sign_congr _ (show a + k + 1 = m by omega)]
  · rw [S, SXv, SYv, pick_zero, pick_zero, pick_zero, map_zero, hzero, add_zero]
    · intro c j d h; exact hv ⟨c, j, d + 1, h.1, by omega, h.2.2.1, by omega⟩
    · intro c b d h; exact hv ⟨c + 1, b, d, h.1, h.2.1, h.2.2.1, by omega⟩
    · intro c b d h; exact hv ⟨c, b, d, h⟩


lemma dh_sum (p q : Nat) :
    (D12.dh p q).toFun (∑ a ∈ Finset.range (m + 1), S P z1 z2 (p + 1) q a) =
      (∑ k ∈ Finset.range m, SXh P z1 z2 p q k) +
        ∑ a ∈ Finset.range (m + 1), sgnH (D12.obj p q) m (SYh P z1 z2 p q a) := by
  rw [← am_apply, map_sum]
  simp only [am_apply]
  rw [Finset.sum_range_succ', dhS0]
  simp only [dhS]
  rw [Finset.sum_add_distrib, Finset.sum_range_succ' (fun a => sgnH (D12.obj p q) m (SYh P z1 z2 p q a)) m]
  abel

lemma dv_sum (p q : Nat) :
    (D12.dv p q).toFun (∑ a ∈ Finset.range (m + 1), S P z1 z2 p (q + 1) a) =
      (∑ k ∈ Finset.range m, SXv P z1 z2 p q k) +
        ∑ a ∈ Finset.range (m + 1), sgnH (D12.obj p q) m (SYv P z1 z2 p q a) := by
  rw [← am_apply, map_sum]
  simp only [am_apply]
  simp only [dvS]
  have hm : SXv P z1 z2 p q m = 0 := by
    rw [SXv, pick_zero]
    intro c b d h; omega
  rw [Finset.sum_add_distrib, Finset.sum_range_succ (fun a => SXv P z1 z2 p q a) m, hm, add_zero]

lemma total_zero (p q : Nat) :
    (D12.dh p q).toFun (∑ a ∈ Finset.range (m + 1), S P z1 z2 (p + 1) q a) +
      (D12.dv p q).toFun (∑ a ∈ Finset.range (m + 1), S P z1 z2 p (q + 1) a) = 0 := by
  rw [dh_sum, dv_sum]
  have hX : (∑ k ∈ Finset.range m, SXh P z1 z2 p q k) + (∑ k ∈ Finset.range m, SXv P z1 z2 p q k) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero (fun k _ => SX_pair P z1 z2 p q k)
  have hY : (∑ a ∈ Finset.range (m + 1), sgnH (D12.obj p q) m (SYh P z1 z2 p q a)) +
      (∑ a ∈ Finset.range (m + 1), sgnH (D12.obj p q) m (SYv P z1 z2 p q a)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [← map_add, SY_pair, map_zero]
  calc _ = ((∑ k ∈ Finset.range m, SXh P z1 z2 p q k) + (∑ k ∈ Finset.range m, SXv P z1 z2 p q k)) +
      ((∑ a ∈ Finset.range (m + 1), sgnH (D12.obj p q) m (SYh P z1 z2 p q a)) +
      (∑ a ∈ Finset.range (m + 1), sgnH (D12.obj p q) m (SYv P z1 z2 p q a))) := by abel
    _ = 0 := by rw [hX, hY, add_zero]

end S

theorem part3 (D1 D2 D12 : AugDoubleComplex) (P : DoubleComplexPairing D1 D2 D12)
    (m n : Nat) (z1 : ZigZag D1 m) (z2 : ZigZag D2 n) :
    ∃ z12 : ZigZag D12 (m + n),
      leftEnd z12 = P.mulA m n (leftEnd z1) (leftEnd z2) ∧
      rightEnd z12 = P.mulB m n (rightEnd z1) (rightEnd z2) := by
  let z12 : ZigZag D12 (m + n) :=
    { entry := fun p q _ => ∑ a ∈ Finset.range (m + 1), S P z1 z2 p q a
      zz_eq := fun p q _ _ => total_zero P z1 z2 p q }
  refine ⟨z12, ?_, ?_⟩
  · show (D12.augV (m + n)).toFun (∑ a ∈ Finset.range (m + 1), S P z1 z2 (m + n) 0 a) = _
    rw [← am_apply, map_sum, Finset.sum_eq_single m]
    · rw [am_apply, S, pick_eq _ _ (by intros; omega)
        (⟨Nat.add_zero m, Nat.add_zero n, rfl, rfl⟩ : m + 0 = m ∧ n + 0 = n ∧ m + n = m + n ∧ 0 + 0 = 0)]
      exact P.augV_mul m n _ _
    · intro b _ hb
      rw [S, pick_zero, map_zero]
      intro c b' d h; omega
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · show (D12.augH (m + n)).toFun (∑ a ∈ Finset.range (m + 1), S P z1 z2 0 (m + n) a) = _
    rw [← am_apply, map_sum, Finset.sum_eq_single 0]
    · rw [am_apply, S, pick_eq _ _ (by intros; omega)
        (⟨Nat.zero_add m, Nat.zero_add n, rfl, rfl⟩ : 0 + m = m ∧ 0 + n = n ∧ 0 + 0 = 0 ∧ m + n = m + n)]
      exact P.augH_mul m n _ _
    · intro b _ hb
      rw [S, pick_zero, map_zero]
      intro c b' d h; omega
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

end OMA.X114w4c

theorem OMA.solution : type_of% @OMA.S_mo_389177.main :=
  ⟨fun D hr hc n => ⟨OMA.X114w4b.part1a D hc n, OMA.X114w4b.part1b D hr n, OMA.X114w4b.part1c D n⟩,
    fun D hr hc hmin n => OMA.X114w4b.part2 D hr hc hmin n,
    fun D1 D2 D12 P m n z1 z2 => OMA.X114w4c.part3 D1 D2 D12 P m n z1 z2, OMA.X112w3C.part4⟩
