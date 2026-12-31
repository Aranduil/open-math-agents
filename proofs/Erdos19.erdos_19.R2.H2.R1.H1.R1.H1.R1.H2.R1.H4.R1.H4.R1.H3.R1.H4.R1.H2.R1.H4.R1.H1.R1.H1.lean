import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1

/-! Proof of H4.R1.H3.R1.H4.R1.H2.R1.H4.R1.H1.R1.H1: no induced 4-cycle in B6. -/

open Finset
open scoped Classical

open private d Packing Packing.size Packing.linear
  Packing.full Packing.lower Packing.upper Packing.noFive
  Packing.paired complete pair_degree_eq
  Ready SaturatedRecovery from
  OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1

open private Pt Blk Spc Compat6 Compat6.mk Compat6.hpairs Compat6.hmatch Compat6.havoid Compat6.hunique
  U6 E6 degN dE tCols nCols usedCols freeCols
  B6 over6 B6_2 E_B6 score6 dE_eq card_freeCols card_Enbrs card_Nnbrs sum_dT_eq_three_card
  deg_le_five pair_other pair_mem_P_iff
  min_M1 min_M2 min_M4 min_M3_B6 min_M3_B6_2 min_M3_EB6
  mem_tCols_iff mem_nCols_iff from
  OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1

namespace E19NoC4

private structure M6 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  deriving DecidableEq

private def M6.zero : M6 := ⟨false,false,false,false,false,false⟩
private def M6.get (m : M6) : Nat → Bool
  | 0 => m.b0 | 1 => m.b1 | 2 => m.b2 | 3 => m.b3 | 4 => m.b4 | _ => m.b5
private def M6.set (m : M6) : Nat → M6
  | 0 => {m with b0 := true} | 1 => {m with b1 := true} | 2 => {m with b2 := true}
  | 3 => {m with b3 := true} | 4 => {m with b4 := true} | _ => {m with b5 := true}
private def M6.or (a b : M6) : M6 :=
  ⟨a.b0||b.b0, a.b1||b.b1, a.b2||b.b2, a.b3||b.b3, a.b4||b.b4, a.b5||b.b5⟩
private def M6.disj (a b : M6) : Bool :=
  !(a.b0&&b.b0) && !(a.b1&&b.b1) && !(a.b2&&b.b2) && !(a.b3&&b.b3) && !(a.b4&&b.b4) && !(a.b5&&b.b5)
private def M6.sub (a b : M6) : Bool :=
  (!a.b0||b.b0) && (!a.b1||b.b1) && (!a.b2||b.b2) && (!a.b3||b.b3) && (!a.b4||b.b4) && (!a.b5||b.b5)
private def M6.hit (a b : M6) : Bool :=
  (a.b0&&b.b0) || (a.b1&&b.b1) || (a.b2&&b.b2) || (a.b3&&b.b3) || (a.b4&&b.b4) || (a.b5&&b.b5)
private def M6.nonZero (m : M6) : Bool :=
  m.b0 || m.b1 || m.b2 || m.b3 || m.b4 || m.b5
private def b2n (b : Bool) : Nat := if b then 1 else 0
private def M6.pop (m : M6) : Nat :=
  Nat.add (Nat.add (b2n m.b0) (b2n m.b1)) (Nat.add (Nat.add (b2n m.b2) (b2n m.b3)) (Nat.add (b2n m.b4) (b2n m.b5)))
private def M6.popDiff (a b : M6) : Nat :=
  Nat.add (Nat.add (b2n (a.b0 && !b.b0)) (b2n (a.b1 && !b.b1)))
    (Nat.add (Nat.add (b2n (a.b2 && !b.b2)) (b2n (a.b3 && !b.b3)))
             (Nat.add (b2n (a.b4 && !b.b4)) (b2n (a.b5 && !b.b5))))
private def M6.compl (m : M6) : M6 := ⟨!m.b0, !m.b1, !m.b2, !m.b3, !m.b4, !m.b5⟩
private def nmin (a b : Nat) : Nat := if Nat.ble a b then a else b

private lemma nmin_eq (a b : Nat) : nmin a b = Nat.min a b := by
  unfold nmin; split_ifs with h
  · exact (Nat.min_eq_left (Nat.le_of_ble_eq_true h)).symm
  · exact (Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_le (fun hle => h (Nat.ble_eq_true_of_le hle))))).symm

private lemma nadd_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nmul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma nsub_eq (a b : Nat) : Nat.sub a b = a - b := rfl

private def m0 : M6 := ⟨false,false,false,false,false,false⟩
private def m1 : M6 := ⟨true,false,false,false,false,false⟩
private def m2 : M6 := ⟨false,true,false,false,false,false⟩
private def m3 : M6 := ⟨true,true,false,false,false,false⟩
private def m4 : M6 := ⟨false,false,true,false,false,false⟩
private def m5 : M6 := ⟨true,false,true,false,false,false⟩
private def m6 : M6 := ⟨false,true,true,false,false,false⟩
private def m7 : M6 := ⟨true,true,true,false,false,false⟩
private def m8 : M6 := ⟨false,false,false,true,false,false⟩
private def m9 : M6 := ⟨true,false,false,true,false,false⟩
private def m10 : M6 := ⟨false,true,false,true,false,false⟩
private def m11 : M6 := ⟨true,true,false,true,false,false⟩
private def m12 : M6 := ⟨false,false,true,true,false,false⟩
private def m13 : M6 := ⟨true,false,true,true,false,false⟩
private def m14 : M6 := ⟨false,true,true,true,false,false⟩
private def m15 : M6 := ⟨true,true,true,true,false,false⟩
private def m16 : M6 := ⟨false,false,false,false,true,false⟩
private def m17 : M6 := ⟨true,false,false,false,true,false⟩
private def m18 : M6 := ⟨false,true,false,false,true,false⟩
private def m19 : M6 := ⟨true,true,false,false,true,false⟩
private def m20 : M6 := ⟨false,false,true,false,true,false⟩
private def m21 : M6 := ⟨true,false,true,false,true,false⟩
private def m22 : M6 := ⟨false,true,true,false,true,false⟩
private def m23 : M6 := ⟨true,true,true,false,true,false⟩
private def m24 : M6 := ⟨false,false,false,true,true,false⟩
private def m25 : M6 := ⟨true,false,false,true,true,false⟩
private def m26 : M6 := ⟨false,true,false,true,true,false⟩
private def m27 : M6 := ⟨true,true,false,true,true,false⟩
private def m28 : M6 := ⟨false,false,true,true,true,false⟩
private def m29 : M6 := ⟨true,false,true,true,true,false⟩
private def m30 : M6 := ⟨false,true,true,true,true,false⟩
private def m31 : M6 := ⟨true,true,true,true,true,false⟩
private def m32 : M6 := ⟨false,false,false,false,false,true⟩
private def m33 : M6 := ⟨true,false,false,false,false,true⟩
private def m34 : M6 := ⟨false,true,false,false,false,true⟩
private def m35 : M6 := ⟨true,true,false,false,false,true⟩
private def m36 : M6 := ⟨false,false,true,false,false,true⟩
private def m37 : M6 := ⟨true,false,true,false,false,true⟩
private def m38 : M6 := ⟨false,true,true,false,false,true⟩
private def m39 : M6 := ⟨true,true,true,false,false,true⟩
private def m40 : M6 := ⟨false,false,false,true,false,true⟩
private def m41 : M6 := ⟨true,false,false,true,false,true⟩
private def m42 : M6 := ⟨false,true,false,true,false,true⟩
private def m43 : M6 := ⟨true,true,false,true,false,true⟩
private def m44 : M6 := ⟨false,false,true,true,false,true⟩
private def m45 : M6 := ⟨true,false,true,true,false,true⟩
private def m46 : M6 := ⟨false,true,true,true,false,true⟩
private def m47 : M6 := ⟨true,true,true,true,false,true⟩
private def m48 : M6 := ⟨false,false,false,false,true,true⟩
private def m49 : M6 := ⟨true,false,false,false,true,true⟩
private def m50 : M6 := ⟨false,true,false,false,true,true⟩
private def m51 : M6 := ⟨true,true,false,false,true,true⟩
private def m52 : M6 := ⟨false,false,true,false,true,true⟩
private def m53 : M6 := ⟨true,false,true,false,true,true⟩
private def m54 : M6 := ⟨false,true,true,false,true,true⟩
private def m55 : M6 := ⟨true,true,true,false,true,true⟩
private def m56 : M6 := ⟨false,false,false,true,true,true⟩
private def m57 : M6 := ⟨true,false,false,true,true,true⟩
private def m58 : M6 := ⟨false,true,false,true,true,true⟩
private def m59 : M6 := ⟨true,true,false,true,true,true⟩
private def m60 : M6 := ⟨false,false,true,true,true,true⟩
private def m61 : M6 := ⟨true,false,true,true,true,true⟩
private def m62 : M6 := ⟨false,true,true,true,true,true⟩
private def m63 : M6 := ⟨true,true,true,true,true,true⟩

private structure VType where
  m0 : Bool
  m1 : Bool
  m2 : Bool
  m3 : Bool
  tr0 : Nat
  tr1 : Nat
  tr2 : Nat
  tr3 : Nat
  fq : M6
  ftc : M6
  dT : Nat
  dn : Nat
  dR : Nat
  dR0 : Bool
  dR1 : Bool
  dR4 : Bool
  h4p : Bool
  h5p : Bool
  c4 : Bool
  c5 : Bool
  a0p : Bool
  a1p : Bool
  hitS0 : Bool
  hitS1 : Bool
  k4p : Bool
  isB6 : Bool
  eb0 : Bool
  eb1 : Bool
  eb2 : Bool
  eb3 : Bool
  hasEb : Bool

private def VType.maskAt (t : VType) : Nat → Bool
  | 0 => t.m0 | 1 => t.m1 | 2 => t.m2 | _ => t.m3
private def VType.trAt (t : VType) : Nat → Nat
  | 0 => t.tr0 | 1 => t.tr1 | 2 => t.tr2 | _ => t.tr3

private def F4get (f0 f1 f2 f3 : M6) : Nat → M6
  | 0 => f0 | 1 => f1 | 2 => f2 | _ => f3
private def prev4 : Nat → Nat | 0 => 3 | 1 => 0 | 2 => 1 | _ => 2
private def next4 : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 3 | _ => 0

private def forallSubsets (avail : M6) (k : Nat) (p : M6 → Bool) : Bool :=
  let rec go : Nat → Nat → M6 → Bool
    | 0, rem, cur => if Nat.beq rem 0 then p cur else true
    | n + 1, rem, cur =>
      if !go n rem cur then false
      else if Nat.ble 1 rem && avail.get n then go n (Nat.sub rem 1) (cur.set n)
      else true
  go 6 k M6.zero

private def forallBool (p : Bool → Bool) : Bool := p false && p true

private def fB (b : Bool) (k : Bool → Bool) : Bool :=
  match b with | true => k true | false => k false

private def fM6 (m : M6) (k : M6 → Bool) : Bool :=
  fB m.b0 fun b0 => fB m.b1 fun b1 => fB m.b2 fun b2 =>
  fB m.b3 fun b3 => fB m.b4 fun b4 => fB m.b5 fun b5 =>
    k ⟨b0, b1, b2, b3, b4, b5⟩

private def fN7 (n : Nat) (k : Nat → Bool) : Bool :=
  match n with | 0 => k 0 | 1 => k 1 | 2 => k 2 | 3 => k 3 | 4 => k 4 | 5 => k 5 | _ => k 6

private def callP (p : VType → Bool) (s0 s1 : M6) (m0 m1 m2 m3 : Bool) (t0 t1 t2 t3 : Nat)
    (fq tc : M6) (dT dn dR : Nat) (isB6 eb0 eb1 eb2 eb3 hasEb : Bool) : Bool :=
  fM6 fq fun fq => fM6 (fq.or tc) fun ftc =>
  fN7 dT fun dT => fN7 dn fun dn => fN7 dR fun dR =>
  fB (Nat.beq dR 0) fun dR0 => fB (Nat.ble 1 dR) fun dR1 => fB (Nat.ble 4 dR) fun dR4 =>
  fB (dR1 && fq.b4) fun h4p => fB (dR1 && fq.b5) fun h5p =>
  fB (dR1 && s0.sub ftc) fun a0p => fB (dR1 && s1.sub ftc) fun a1p =>
  fB (fq.hit s0) fun hitS0 => fB (fq.hit s1) fun hitS1 =>
  fB (dR4 && fq.b4) fun k4p =>
  fB isB6 fun isB6 => fB eb0 fun eb0 => fB eb1 fun eb1 => fB eb2 fun eb2 => fB eb3 fun eb3 => fB hasEb fun hasEb =>
    p ⟨m0,m1,m2,m3,t0,t1,t2,t3,fq,ftc,dT,dn,dR,dR0,dR1,dR4,h4p,h5p,ftc.b4,ftc.b5,a0p,a1p,hitS0,hitS1,k4p,isB6,eb0,eb1,eb2,eb3,hasEb⟩

private def checkTrigCol (f0 f1 f2 f3 : M6) (m0 m1 m2 m3 : Bool) (v i : Nat)
    (p : Nat → Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  let mk (u : Nat) : Bool := match u with | 0 => m0 | 1 => m1 | 2 => m2 | _ => m3
  let fg := F4get f0 f1 f2 f3
  let vm := prev4 v; let vp := next4 v
  let fv := fg v; let fvm := fg vm; let fvp := fg vp
  let pvm := Nat.sub fvm.pop 1; let pvp := Nat.sub fvp.pop 1
  let s := Nat.add (Nat.add (b2n m0) (b2n m1)) (Nat.add (b2n m2) (b2n m3))
  if fv.get i then true
  else
    let ivm := fvm.get i; let ivp := fvp.get i
    if !(ivm || ivp) then true
    else
      let okU (u : Nat) : Bool :=
        if !(mk u) || !((fg u).get i) then true
        else (!ivm || Nat.beq u vm) && (!ivp || Nat.beq u vp)
      if !(okU 0 && okU 1 && okU 2 && okU 3) then true
      else
        let n2 := (ivm && Nat.beq pvm 2) || (ivp && Nat.beq pvp 2)
        let ebm := ivm && Nat.beq pvm 1 && Nat.beq (Nat.sub s (b2n (mk vm))) 0
        let ebp := ivp && Nat.beq pvp 1 && Nat.beq (Nat.sub s (b2n (mk vp))) 0
        let eb0 := (ebm && Nat.beq vm 0) || (ebp && Nat.beq vp 0)
        let eb1 := (ebm && Nat.beq vm 1) || (ebp && Nat.beq vp 1)
        let eb2 := (ebm && Nat.beq vm 2) || (ebp && Nat.beq vp 2)
        let eb3 := (ebm && Nat.beq vm 3) || (ebp && Nat.beq vp 3)
        p i n2 eb0 eb1 eb2 eb3

private def forallTrigOpt (f0 f1 f2 f3 : M6) (m0 m1 m2 m3 : Bool) (v : Nat)
    (p : Nat → Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  let mk (u : Nat) : Bool := match u with | 0 => m0 | 1 => m1 | 2 => m2 | _ => m3
  if mk v then p 6 false false false false false
  else
    p 6 false false false false false &&
    checkTrigCol f0 f1 f2 f3 m0 m1 m2 m3 v 0 p &&
    checkTrigCol f0 f1 f2 f3 m0 m1 m2 m3 v 1 p &&
    checkTrigCol f0 f1 f2 f3 m0 m1 m2 m3 v 2 p &&
    checkTrigCol f0 f1 f2 f3 m0 m1 m2 m3 v 3 p &&
    checkTrigCol f0 f1 f2 f3 m0 m1 m2 m3 v 4 p &&
    checkTrigCol f0 f1 f2 f3 m0 m1 m2 m3 v 5 p

private def checkB6Core (p : VType → Bool) (s0 s1 : M6) (m0 m1 m2 m3 : Bool) (t0 t1 t2 t3 : Nat)
    (tc avail uCols : M6) (s tcnt uCnt dT : Nat) : Bool :=
  let degN := Nat.sub 5 (Nat.mul 2 dT); let fsz := Nat.add 1 dT
  if Nat.ble tcnt degN then
    forallSubsets avail fsz fun fq =>
      let ftc := fq.or tc
      let kun := nmin uCnt (uCols.popDiff ftc)
      let dn := nmin degN (Nat.add tcnt kun)
      callP p s0 s1 m0 m1 m2 m3 t0 t1 t2 t3 fq tc dT dn (Nat.sub 6 s) true false false false false false
  else true

private def checkPairCore (p : VType → Bool) (s0 s1 : M6) (m0 m1 m2 m3 : Bool) (t0 t1 t2 t3 : Nat)
    (tc avail uCols : M6) (s tcnt uCnt loDE : Nat) (n2 eb0 eb1 eb2 eb3 anyEb : Bool)
    (dE dT degN fsz : Nat) : Bool :=
  if !Nat.ble loDE dE || !Nat.ble tcnt degN then true
  else if Nat.ble 1 tcnt && Nat.beq dE 5 && n2 && Nat.beq dT 1 then true
  else
    let isEb := Nat.ble 1 tcnt && Nat.beq dE 5 && Nat.beq dT 1
    let e0 := isEb && eb0; let e1 := isEb && eb1
    let e2 := isEb && eb2; let e3 := isEb && eb3
    let he := isEb && anyEb
    forallSubsets avail fsz fun fq =>
      let ftc := fq.or tc
      let kun := nmin uCnt (uCols.popDiff ftc)
      let dn := nmin degN (Nat.add tcnt kun)
      callP p s0 s1 m0 m1 m2 m3 t0 t1 t2 t3 fq tc dT dn (Nat.sub dE s) false e0 e1 e2 e3 he

private def forallTypes (f0 f1 f2 f3 s0 s1 : M6) (p : VType → Bool) : Bool :=
  let fg := F4get f0 f1 f2 f3
  let um (v : Nat) : M6 := ((fg v).or ((fg (prev4 v)).or (fg (next4 v)))).compl
  let um0 := um 0; let um1 := um 1; let um2 := um 2; let um3 := um 3
  let u0ne := um0.nonZero; let u1ne := um1.nonZero
  let u2ne := um2.nonZero; let u3ne := um3.nonZero
  forallBool fun m0 => forallBool fun m1 => forallBool fun m2 => forallBool fun m3 =>
    let s := Nat.add (Nat.add (b2n m0) (b2n m1)) (Nat.add (b2n m2) (b2n m3))
    let hasAdj := (m0 && m1) || (m1 && m2) || (m2 && m3) || (m3 && m0)
    let umE := (if m0 then f0 else M6.zero).or ((if m1 then f1 else M6.zero).or
               ((if m2 then f2 else M6.zero).or (if m3 then f3 else M6.zero)))
    forallTrigOpt f0 f1 f2 f3 m0 m1 m2 m3 0 fun t0 n20 e00 e01 e02 e03 =>
    forallTrigOpt f0 f1 f2 f3 m0 m1 m2 m3 1 fun t1 n21 e10 e11 e12 e13 =>
      if Nat.ble t0 5 && Nat.beq t1 t0 then true else
    forallTrigOpt f0 f1 f2 f3 m0 m1 m2 m3 2 fun t2 n22 e20 e21 e22 e23 =>
      if Nat.ble t2 5 && (Nat.beq t2 t0 || Nat.beq t2 t1) then true else
    forallTrigOpt f0 f1 f2 f3 m0 m1 m2 m3 3 fun t3 n23 e30 e31 e32 e33 =>
      if Nat.ble t3 5 && (Nat.beq t3 t0 || Nat.beq t3 t1 || Nat.beq t3 t2) then true else
      let b0 := Nat.ble t0 5; let b1 := Nat.ble t1 5; let b2 := Nat.ble t2 5; let b3 := Nat.ble t3 5
      let tc := (if b0 then M6.zero.set t0 else M6.zero).or
                ((if b1 then M6.zero.set t1 else M6.zero).or
                ((if b2 then M6.zero.set t2 else M6.zero).or
                 (if b3 then M6.zero.set t3 else M6.zero)))
      let tcnt := Nat.add (Nat.add (b2n b0) (b2n b1)) (Nat.add (b2n b2) (b2n b3))
      let fU := umE.or ((if b0 then f0 else M6.zero).or ((if b1 then f1 else M6.zero).or
                ((if b2 then f2 else M6.zero).or (if b3 then f3 else M6.zero))))
      let n2 := n20 || n21 || n22 || n23
      let avail := (fU.or tc).compl
      let u0 := !m0 && !b0 && u0ne; let u1 := !m1 && !b1 && u1ne
      let u2 := !m2 && !b2 && u2ne; let u3 := !m3 && !b3 && u3ne
      let uCols := (if u0 then um0 else M6.zero).or ((if u1 then um1 else M6.zero).or
                   ((if u2 then um2 else M6.zero).or (if u3 then um3 else M6.zero)))
      let uCnt := Nat.add (Nat.add (b2n u0) (b2n u1)) (Nat.add (b2n u2) (b2n u3))
      let okB6 := if hasAdj then true else
        checkB6Core p s0 s1 m0 m1 m2 m3 t0 t1 t2 t3 tc avail uCols s tcnt uCnt 1 &&
        checkB6Core p s0 s1 m0 m1 m2 m3 t0 t1 t2 t3 tc avail uCols s tcnt uCnt 2
      if !okB6 then false
      else
        let loDE := if Nat.ble 1 tcnt then 5 else s
        let eb0 := e00 || e10 || e20 || e30
        let eb1 := e01 || e11 || e21 || e31
        let eb2 := e02 || e12 || e22 || e32
        let eb3 := e03 || e13 || e23 || e33
        let anyEb := eb0 || eb1 || eb2 || eb3
        let cp := checkPairCore p s0 s1 m0 m1 m2 m3 t0 t1 t2 t3 tc avail uCols s tcnt uCnt loDE n2 eb0 eb1 eb2 eb3 anyEb
        cp 5 1 4 1 && cp 5 2 2 2 && cp 5 3 0 3 &&
        cp 4 1 5 0 && cp 4 2 3 1 && cp 4 3 1 2 &&
        cp 3 2 4 0 && cp 3 3 2 1 && cp 3 4 0 2 &&
        cp 2 3 3 0 && cp 2 4 1 1 &&
        cp 1 4 2 0 && cp 1 5 0 1 &&
        cp 0 5 1 0

/-! `typesAt`: the part of `forallTypes` for one mask, and only for the first trigger colours that `g0`, `g1`, `g2` allow. Each part is one kernel check. -/
private def typesAt (f0 f1 f2 f3 s0 s1 : M6) (p : VType → Bool) (m0 m1 m2 m3 : Bool) (g0 g1 g2 : Nat → Bool) : Bool :=
  let fg := F4get f0 f1 f2 f3
  let um (v : Nat) : M6 := ((fg v).or ((fg (prev4 v)).or (fg (next4 v)))).compl
  let um0 := um 0; let um1 := um 1; let um2 := um 2; let um3 := um 3
  let u0ne := um0.nonZero; let u1ne := um1.nonZero
  let u2ne := um2.nonZero; let u3ne := um3.nonZero
    let s := Nat.add (Nat.add (b2n m0) (b2n m1)) (Nat.add (b2n m2) (b2n m3))
    let hasAdj := (m0 && m1) || (m1 && m2) || (m2 && m3) || (m3 && m0)
    let umE := (if m0 then f0 else M6.zero).or ((if m1 then f1 else M6.zero).or
               ((if m2 then f2 else M6.zero).or (if m3 then f3 else M6.zero)))
    forallTrigOpt f0 f1 f2 f3 m0 m1 m2 m3 0 fun t0 n20 e00 e01 e02 e03 => if !g0 t0 then true else
    forallTrigOpt f0 f1 f2 f3 m0 m1 m2 m3 1 fun t1 n21 e10 e11 e12 e13 => if !g1 t1 then true else
      if Nat.ble t0 5 && Nat.beq t1 t0 then true else
    forallTrigOpt f0 f1 f2 f3 m0 m1 m2 m3 2 fun t2 n22 e20 e21 e22 e23 => if !g2 t2 then true else
      if Nat.ble t2 5 && (Nat.beq t2 t0 || Nat.beq t2 t1) then true else
    forallTrigOpt f0 f1 f2 f3 m0 m1 m2 m3 3 fun t3 n23 e30 e31 e32 e33 =>
      if Nat.ble t3 5 && (Nat.beq t3 t0 || Nat.beq t3 t1 || Nat.beq t3 t2) then true else
      let b0 := Nat.ble t0 5; let b1 := Nat.ble t1 5; let b2 := Nat.ble t2 5; let b3 := Nat.ble t3 5
      let tc := (if b0 then M6.zero.set t0 else M6.zero).or
                ((if b1 then M6.zero.set t1 else M6.zero).or
                ((if b2 then M6.zero.set t2 else M6.zero).or
                 (if b3 then M6.zero.set t3 else M6.zero)))
      let tcnt := Nat.add (Nat.add (b2n b0) (b2n b1)) (Nat.add (b2n b2) (b2n b3))
      let fU := umE.or ((if b0 then f0 else M6.zero).or ((if b1 then f1 else M6.zero).or
                ((if b2 then f2 else M6.zero).or (if b3 then f3 else M6.zero))))
      let n2 := n20 || n21 || n22 || n23
      let avail := (fU.or tc).compl
      let u0 := !m0 && !b0 && u0ne; let u1 := !m1 && !b1 && u1ne
      let u2 := !m2 && !b2 && u2ne; let u3 := !m3 && !b3 && u3ne
      let uCols := (if u0 then um0 else M6.zero).or ((if u1 then um1 else M6.zero).or
                   ((if u2 then um2 else M6.zero).or (if u3 then um3 else M6.zero)))
      let uCnt := Nat.add (Nat.add (b2n u0) (b2n u1)) (Nat.add (b2n u2) (b2n u3))
      let okB6 := if hasAdj then true else
        checkB6Core p s0 s1 m0 m1 m2 m3 t0 t1 t2 t3 tc avail uCols s tcnt uCnt 1 &&
        checkB6Core p s0 s1 m0 m1 m2 m3 t0 t1 t2 t3 tc avail uCols s tcnt uCnt 2
      if !okB6 then false
      else
        let loDE := if Nat.ble 1 tcnt then 5 else s
        let eb0 := e00 || e10 || e20 || e30
        let eb1 := e01 || e11 || e21 || e31
        let eb2 := e02 || e12 || e22 || e32
        let eb3 := e03 || e13 || e23 || e33
        let anyEb := eb0 || eb1 || eb2 || eb3
        let cp := checkPairCore p s0 s1 m0 m1 m2 m3 t0 t1 t2 t3 tc avail uCols s tcnt uCnt loDE n2 eb0 eb1 eb2 eb3 anyEb
        cp 5 1 4 1 && cp 5 2 2 2 && cp 5 3 0 3 &&
        cp 4 1 5 0 && cp 4 2 3 1 && cp 4 3 1 2 &&
        cp 3 2 4 0 && cp 3 3 2 1 && cp 3 4 0 2 &&
        cp 2 3 3 0 && cp 2 4 1 1 &&
        cp 1 4 2 0 && cp 1 5 0 1 &&
        cp 0 5 1 0

/-- `F q` is true exactly when `q` is true on a fixed set of arguments, and the first argument is at most 6. -/
private def Rep (F : (Nat → Bool → Bool → Bool → Bool → Bool → Bool) → Bool) : Prop := ∃ R : Nat → Bool → Bool → Bool → Bool → Bool → Prop,
  (∀ t a b c d e, R t a b c d e → t ≤ 6) ∧ ∀ q, F q = true ↔ ∀ t a b c d e, R t a b c d e → q t a b c d e = true

private lemma Rep.triv : Rep (fun _ => true) := ⟨fun _ _ _ _ _ _ => False, by simp, by simp⟩
private lemma Rep.app {t : Nat} (ht : t ≤ 6) (a b c d e : Bool) : Rep (fun q => q t a b c d e) :=
  ⟨fun t' a' b' c' d' e' => t' = t ∧ a' = a ∧ b' = b ∧ c' = c ∧ d' = d ∧ e' = e, by rintro _ _ _ _ _ _ ⟨rfl, _⟩; exact ht,
    fun q => ⟨by rintro h _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; exact h, fun h => h _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
private lemma Rep.and {F G} : Rep F → Rep G → Rep (fun q => F q && G q) := by
  rintro ⟨R, h1, h2⟩ ⟨S, h3, h4⟩
  refine ⟨fun t a b c d e => R t a b c d e ∨ S t a b c d e, fun t a b c d e h => h.elim (h1 _ _ _ _ _ _) (h3 _ _ _ _ _ _), fun q => ?_⟩
  rw [Bool.and_eq_true, h2, h4]
  exact ⟨fun h t a b c d e x => x.elim (h.1 _ _ _ _ _ _) (h.2 _ _ _ _ _ _), fun h => ⟨fun t a b c d e x => h _ _ _ _ _ _ (.inl x), fun t a b c d e x => h _ _ _ _ _ _ (.inr x)⟩⟩
private lemma Rep.ite (c : Prop) [Decidable c] {F G} (hF : Rep F) (hG : Rep G) : Rep (fun q => if c then F q else G q) := by
  by_cases h : c
  · simpa only [if_pos h] using hF
  · simpa only [if_neg h] using hG
private lemma rep_trigCol (f0 f1 f2 f3 : M6) (m0 m1 m2 m3 : Bool) (v i : Nat) (hi : i ≤ 6) :
    Rep (checkTrigCol f0 f1 f2 f3 m0 m1 m2 m3 v i) :=
  Rep.ite _ Rep.triv (Rep.ite _ Rep.triv (Rep.ite _ Rep.triv (Rep.app hi _ _ _ _ _)))
private lemma rep_trigOpt (f0 f1 f2 f3 : M6) (m0 m1 m2 m3 : Bool) (v : Nat) : Rep (forallTrigOpt f0 f1 f2 f3 m0 m1 m2 m3 v) :=
  have c (i : Nat) (hi : i ≤ 6) := rep_trigCol f0 f1 f2 f3 m0 m1 m2 m3 v i hi
  Rep.ite _ (Rep.app (le_refl 6) _ _ _ _ _) ((((((Rep.app (le_refl 6) _ _ _ _ _).and (c 0 (by omega))).and (c 1 (by omega))).and
    (c 2 (by omega))).and (c 3 (by omega))).and (c 4 (by omega)) |>.and (c 5 (by omega)))
private lemma Rep.cut {F} (hF : Rep F) {p : Nat → Bool → Bool → Bool → Bool → Bool → Bool}
    (h : ∀ k, k ≤ 6 → F (fun t a b c d e => if !Nat.beq t k then true else p t a b c d e) = true) : F p = true := by
  obtain ⟨R, h1, h2⟩ := hF
  refine (h2 p).2 fun t a b c d e x => ?_
  simpa using (h2 _).1 (h t (h1 _ _ _ _ _ _ x)) t a b c d e x
private lemma Rep.cut2 {F G} (hF : Rep F) (hG : Rep G) {g : Nat → Bool} {p : Nat → Bool → Bool → Bool → Bool → Bool → Nat → Bool → Bool → Bool → Bool → Bool → Bool}
    (h : ∀ k, k ≤ 6 → F (fun t a b c d e => if !g t then true else
      G (fun t' a' b' c' d' e' => if !Nat.beq t' k then true else p t a b c d e t' a' b' c' d' e')) = true) :
    F (fun t a b c d e => if !g t then true else G (p t a b c d e)) = true := by
  obtain ⟨R, h1, h2⟩ := hF
  refine (h2 _).2 fun t a b c d e x => ?_
  by_cases hg : g t = true
  · simp only [hg, Bool.not_true, Bool.false_eq_true, if_false]
    refine hG.cut fun k hk => ?_
    simpa only [hg, Bool.not_true, Bool.false_eq_true, if_false] using (h2 _).1 (h k hk) t a b c d e x
  · simp [hg]

private lemma of_not_ite {{c : Prop}} [Decidable c] {{x : Bool}} (h : ¬c → x = true) : (if c then true else x) = true := by
  by_cases hc : c
  · rw [if_pos hc]
  · rw [if_neg hc]; exact h hc
private lemma Rep.mono {{F}} (hF : Rep F) {{q : Nat → Nat → Bool → Bool → Bool → Bool → Bool → Bool}} {{q' : Nat → Bool → Bool → Bool → Bool → Bool → Bool}}
    (h : ∀ k, k ≤ 6 → F (q k) = true) (m : ∀ t a b c d e, (∀ k, k ≤ 6 → q k t a b c d e = true) → q' t a b c d e = true) : F q' = true := by
  obtain ⟨R, _, h2⟩ := hF
  exact (h2 _).2 fun t a b c d e x => m _ _ _ _ _ _ fun k hk => (h2 _).1 (h k hk) t a b c d e x

private lemma le6 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) : ∀ k, k ≤ 6 → P k := by
  intro k hk; interval_cases k <;> assumption

private lemma typesAt_cut0 {{f0 f1 f2 f3 s0 s1 : M6}} {{p : VType → Bool}} {{m0 m1 m2 m3 : Bool}}
    (h : ∀ k, k ≤ 6 → typesAt f0 f1 f2 f3 s0 s1 p m0 m1 m2 m3 (fun t => Nat.beq t k) (fun _ => true) (fun _ => true) = true) :
    typesAt f0 f1 f2 f3 s0 s1 p m0 m1 m2 m3 (fun _ => true) (fun _ => true) (fun _ => true) = true := by
  unfold typesAt at h ⊢; dsimp only at h ⊢
  exact (rep_trigOpt f0 f1 f2 f3 m0 m1 m2 m3 0).cut h

private lemma typesAt_cut1 {{f0 f1 f2 f3 s0 s1 : M6}} {{p : VType → Bool}} {{m0 m1 m2 m3 : Bool}} {{g : Nat → Bool}}
    (h : ∀ k, k ≤ 6 → typesAt f0 f1 f2 f3 s0 s1 p m0 m1 m2 m3 g (fun t => Nat.beq t k) (fun _ => true) = true) :
    typesAt f0 f1 f2 f3 s0 s1 p m0 m1 m2 m3 g (fun _ => true) (fun _ => true) = true := by
  unfold typesAt at h ⊢; dsimp only at h ⊢
  exact (rep_trigOpt f0 f1 f2 f3 m0 m1 m2 m3 0).cut2 (rep_trigOpt f0 f1 f2 f3 m0 m1 m2 m3 1) h

private lemma typesAt_cut2 {{f0 f1 f2 f3 s0 s1 : M6}} {{p : VType → Bool}} {{m0 m1 m2 m3 : Bool}} {{g g' : Nat → Bool}}
    (h : ∀ k, k ≤ 6 → typesAt f0 f1 f2 f3 s0 s1 p m0 m1 m2 m3 g g' (fun t => Nat.beq t k) = true) :
    typesAt f0 f1 f2 f3 s0 s1 p m0 m1 m2 m3 g g' (fun _ => true) = true := by
  unfold typesAt at h ⊢; dsimp only at h ⊢
  refine (rep_trigOpt f0 f1 f2 f3 m0 m1 m2 m3 0).mono h fun t _ _ _ _ _ h => ?_
  refine of_not_ite fun hg => ?_
  have h := fun k hk => (if_neg hg).symm.trans (h k hk)
  refine (rep_trigOpt f0 f1 f2 f3 m0 m1 m2 m3 1).mono h fun t' _ _ _ _ _ h => ?_
  refine of_not_ite fun hg' => ?_
  have h := fun k hk => (if_neg hg').symm.trans (h k hk)
  refine of_not_ite fun hc => ?_
  have h := fun k hk => (if_neg hc).symm.trans (h k hk)
  exact (rep_trigOpt f0 f1 f2 f3 m0 m1 m2 m3 2).cut h

private lemma forallTypes_of {f0 f1 f2 f3 s0 s1 : M6} {p : VType → Bool}
    (h : ∀ m0 m1 m2 m3, typesAt f0 f1 f2 f3 s0 s1 p m0 m1 m2 m3 (fun _ => true) (fun _ => true) (fun _ => true) = true) :
    forallTypes f0 f1 f2 f3 s0 s1 p = true := by
  have e : forallTypes f0 f1 f2 f3 s0 s1 p = forallBool fun m0 => forallBool fun m1 => forallBool fun m2 => forallBool fun m3 =>
      typesAt f0 f1 f2 f3 s0 s1 p m0 m1 m2 m3 (fun _ => true) (fun _ => true) (fun _ => true) := rfl
  rw [e]; simp only [forallBool, h, Bool.and_self]

private inductive RowTag where
  | sum1_le | sum1_ge
  | mask_le (v : Nat) | mask_ge (v : Nat)
  | z_le | z_ge
  | h4_le | h4_ge | h5_le | h5_ge
  | a0_le | a0_ge | a1_le | a1_ge
  | s4_le | s4_ge
  | k4_le | k4_ge
  | grH4 (hi : Nat) | grH5 (hi : Nat) | grA0 (hi : Nat) | grA1 (hi : Nat)
  | egS4 (shi klo : Nat)
  | dT_ge | dn_ge | bR1 | bno (u : Nat)
  | tr_ge (v : Nat) | tr_le (v : Nat)
  | mcap (v i : Nat)
  | ch1 (S : M6) | ch2 (S : M6) | eb (S : M6)

private inductive SplitVar where
  | z | h4 | h5 | a0 | a1 | s4 | k4

private inductive CertTree where
  | contraH5
  | leaf (terms : List (RowTag × Nat))
  | split (v : SplitVar) (mid : Nat) (l r : CertTree)

private structure Ctx where
  bR : Nat
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  needDT : Nat
  r0 : Nat
  r1 : Nat
  r2 : Nat
  r3 : Nat
  nt0 : Nat
  nt1 : Nat
  nt2 : Nat
  nt3 : Nat
  zlo : Nat
  zhi : Nat
  h4lo : Nat
  h4hi : Nat
  h5lo : Nat
  h5hi : Nat
  a0lo : Nat
  a0hi : Nat
  a1lo : Nat
  a1hi : Nat
  s4lo : Nat
  s4hi : Nat
  k4lo : Nat
  k4hi : Nat
  symA : Bool
  symH : Bool

private def Ctx.remAt (c : Ctx) : Nat → Nat | 0 => c.r0 | 1 => c.r1 | 2 => c.r2 | _ => c.r3
private def Ctx.ntAt (c : Ctx) : Nat → Nat | 0 => c.nt0 | 1 => c.nt1 | 2 => c.nt2 | _ => c.nt3
private def Ctx.bnoAt (c : Ctx) : Nat → Bool | 0 => c.b0 | 1 => c.b1 | 2 => c.b2 | _ => c.b3

private def tagOk (c : Ctx) : RowTag → Bool
  | .grH4 hi => Nat.ble c.h4hi hi
  | .grH5 hi => Nat.ble c.h5hi hi
  | .grA0 hi => Nat.ble c.a0hi hi
  | .grA1 hi => Nat.ble c.a1hi hi
  | .egS4 shi klo => Nat.ble c.s4hi shi && Nat.ble klo c.k4lo
  | .bR1 => Nat.beq c.bR 1
  | .bno u => Nat.beq c.bR 1 && c.bnoAt u
  | .mcap _ i => Nat.ble i 5
  | _ => true

private def checkConsts (c : Ctx) : List (RowTag × Nat) → Nat → Nat → Bool
  | [], aL, aR => Nat.ble (Nat.add aR 1) aL
  | (tag, w) :: rest, aL, aR =>
    if !tagOk c tag then false
    else match tag with
    | .sum1_le => checkConsts c rest aL (Nat.add aR (Nat.mul w 8))
    | .sum1_ge => checkConsts c rest (Nat.add aL (Nat.mul w 8)) aR
    | .mask_le _ => checkConsts c rest aL (Nat.add aR (Nat.mul w 4))
    | .mask_ge _ => checkConsts c rest (Nat.add aL (Nat.mul w 4)) aR
    | .z_le => checkConsts c rest aL (Nat.add aR (Nat.mul w c.zhi))
    | .z_ge => checkConsts c rest (Nat.add aL (Nat.mul w c.zlo)) aR
    | .h4_le => checkConsts c rest aL (Nat.add aR (Nat.mul w c.h4hi))
    | .h4_ge => checkConsts c rest (Nat.add aL (Nat.mul w c.h4lo)) aR
    | .h5_le => checkConsts c rest aL (Nat.add aR (Nat.mul w c.h5hi))
    | .h5_ge => checkConsts c rest (Nat.add aL (Nat.mul w c.h5lo)) aR
    | .a0_le => checkConsts c rest aL (Nat.add aR (Nat.mul w c.a0hi))
    | .a0_ge => checkConsts c rest (Nat.add aL (Nat.mul w c.a0lo)) aR
    | .a1_le => checkConsts c rest aL (Nat.add aR (Nat.mul w c.a1hi))
    | .a1_ge => checkConsts c rest (Nat.add aL (Nat.mul w c.a1lo)) aR
    | .s4_le => checkConsts c rest aL (Nat.add aR (Nat.mul w c.s4hi))
    | .s4_ge => checkConsts c rest (Nat.add aL (Nat.mul w c.s4lo)) aR
    | .k4_le => checkConsts c rest aL (Nat.add aR (Nat.mul w c.k4hi))
    | .k4_ge => checkConsts c rest (Nat.add aL (Nat.mul w c.k4lo)) aR
    | .egS4 shi klo =>
      let rhs := Nat.sub (Nat.mul shi (Nat.sub shi 1)) (Nat.mul klo (Nat.sub klo 1))
      checkConsts c rest aL (Nat.add aR (Nat.mul w rhs))
    | .dT_ge => checkConsts c rest (Nat.add aL (Nat.mul w c.needDT)) aR
    | .dn_ge => checkConsts c rest (Nat.add aL (Nat.mul w (Nat.add (Nat.add c.r0 c.r1) (Nat.add c.r2 c.r3)))) aR
    | .bR1 => checkConsts c rest (Nat.add aL w) aR
    | .bno _ => checkConsts c rest (Nat.add aL w) aR
    | .tr_ge v => checkConsts c rest (Nat.add aL (Nat.mul w (c.ntAt v))) aR
    | .tr_le v => checkConsts c rest aL (Nat.add aR (Nat.mul w (c.remAt v)))
    | .mcap _ _ => checkConsts c rest aL (Nat.add aR w)
    | _ => checkConsts c rest aL aR

private def checkPt (t : VType) : List (RowTag × Nat) → Nat → Nat → Bool
  | [], aL, aR => Nat.ble aR aL
  | (tag, w) :: rest, aL, aR =>
    match tag with
    | .sum1_le => checkPt t rest (Nat.add aL w) aR
    | .sum1_ge => checkPt t rest aL (Nat.add aR w)
    | .mask_le v => checkPt t rest (if t.maskAt v then Nat.add aL w else aL) aR
    | .mask_ge v => checkPt t rest aL (if t.maskAt v then Nat.add aR w else aR)
    | .z_le => checkPt t rest (if t.dR0 then Nat.add aL w else aL) aR
    | .z_ge => checkPt t rest aL (if t.dR0 then Nat.add aR w else aR)
    | .h4_le => checkPt t rest (if t.h4p then Nat.add aL w else aL) aR
    | .h4_ge => checkPt t rest aL (if t.h4p then Nat.add aR w else aR)
    | .h5_le => checkPt t rest (if t.h5p then Nat.add aL w else aL) aR
    | .h5_ge => checkPt t rest aL (if t.h5p then Nat.add aR w else aR)
    | .a0_le => checkPt t rest (if t.a0p then Nat.add aL w else aL) aR
    | .a0_ge => checkPt t rest aL (if t.a0p then Nat.add aR w else aR)
    | .a1_le => checkPt t rest (if t.a1p then Nat.add aL w else aL) aR
    | .a1_ge => checkPt t rest aL (if t.a1p then Nat.add aR w else aR)
    | .s4_le => checkPt t rest (if t.dR4 then Nat.add aL w else aL) aR
    | .s4_ge => checkPt t rest aL (if t.dR4 then Nat.add aR w else aR)
    | .k4_le => checkPt t rest (if t.k4p then Nat.add aL w else aL) aR
    | .k4_ge => checkPt t rest aL (if t.k4p then Nat.add aR w else aR)
    | .grH4 hi =>
      let aL' := if t.h4p then Nat.add aL (Nat.mul w t.dR) else aL
      let aR' := if !t.c4 then Nat.add aR (Nat.mul w (nmin t.dR hi)) else aR
      checkPt t rest aL' aR'
    | .grH5 hi =>
      let aL' := if t.h5p then Nat.add aL (Nat.mul w t.dR) else aL
      let aR' := if !t.c5 then Nat.add aR (Nat.mul w (nmin t.dR hi)) else aR
      checkPt t rest aL' aR'
    | .grA0 hi =>
      let aL' := if t.a0p then Nat.add aL (Nat.mul w t.dR) else aL
      let aR' := if !t.hitS0 then Nat.add aR (Nat.mul w (nmin t.dR hi)) else aR
      checkPt t rest aL' aR'
    | .grA1 hi =>
      let aL' := if t.a1p then Nat.add aL (Nat.mul w t.dR) else aL
      let aR' := if !t.hitS1 then Nat.add aR (Nat.mul w (nmin t.dR hi)) else aR
      checkPt t rest aL' aR'
    | .egS4 shi _ =>
      if t.dR4 then checkPt t rest (Nat.add aL (Nat.mul w t.dR)) aR
      else checkPt t rest aL (Nat.add aR (Nat.mul w (nmin t.dR shi)))
    | .dT_ge => checkPt t rest aL (Nat.add aR (Nat.mul w t.dT))
    | .dn_ge => checkPt t rest aL (Nat.add aR (Nat.mul w t.dn))
    | .bR1 => checkPt t rest aL (if t.isB6 then Nat.add aR w else aR)
    | .bno u => checkPt t rest aL (if t.isB6 && !(t.maskAt u) then Nat.add aR w else aR)
    | .tr_ge v => checkPt t rest aL (if Nat.ble (t.trAt v) 5 then Nat.add aR w else aR)
    | .tr_le v => checkPt t rest (if Nat.ble (t.trAt v) 5 then Nat.add aL w else aL) aR
    | .mcap v i => checkPt t rest (if Nat.beq (t.trAt v) i then Nat.add aL w else aL) aR
    | .ch1 S =>
      let aL' := if S.sub t.ftc then Nat.add aL (Nat.mul w t.dR) else aL
      let aR' := if !(t.fq.hit S) then Nat.add aR (Nat.mul w t.dR) else aR
      checkPt t rest aL' aR'
    | .ch2 S =>
      let aL' := if t.fq.hit S then Nat.add aL (Nat.mul w t.dR) else aL
      let aR' := if !(S.sub t.ftc) then Nat.add aR (Nat.mul w t.dR) else aR
      checkPt t rest aL' aR'
    | .eb S =>
      let aL' := if t.hasEb && S.sub t.ftc then Nat.add aL w else aL
      let aR' := if t.isB6 && !(t.fq.hit S) then Nat.add aR (Nat.mul w t.dR) else aR
      checkPt t rest aL' aR'

private def keepType (t : VType) (zlo zhi h4lo h4hi h5lo h5hi a0lo a0hi a1lo a1hi s4hi k4hi : Nat) : Bool :=
  let npos := Nat.sub 8 zlo
  (t.dR0 || Nat.ble (Nat.add t.dR 1) npos) &&
  (!t.dR0 || Nat.ble 1 zhi) &&
  (!t.h4p || (Nat.ble 1 h4hi && Nat.ble (Nat.add t.dR h4lo) npos)) &&
  (!(t.dR1 && t.c4 && !t.fq.b4) || Nat.ble (Nat.add (Nat.add t.dR 1) h4lo) npos) &&
  (!t.h5p || (Nat.ble 1 h5hi && Nat.ble (Nat.add t.dR h5lo) npos)) &&
  (!(t.dR1 && t.c5 && !t.fq.b5) || Nat.ble (Nat.add (Nat.add t.dR 1) h5lo) npos) &&
  (!t.a0p || Nat.ble 1 a0hi) &&
  (!(t.dR1 && t.hitS0) || (if t.a0p then Nat.ble (Nat.add t.dR a0lo) npos else Nat.ble (Nat.add (Nat.add t.dR 1) a0lo) npos)) &&
  (!t.a1p || Nat.ble 1 a1hi) &&
  (!(t.dR1 && t.hitS1) || (if t.a1p then Nat.ble (Nat.add t.dR a1lo) npos else Nat.ble (Nat.add (Nat.add t.dR 1) a1lo) npos)) &&
  (!t.dR4 || Nat.ble 1 s4hi) &&
  (!t.k4p || Nat.ble 1 k4hi)

private def checkConstsTree (c : Ctx) : CertTree → Bool
  | .contraH5 => c.symH && Nat.ble (Nat.add c.h4hi 1) c.h5lo
  | .leaf terms => checkConsts c terms 0 0
  | .split sv mid l r =>
    let npos := Nat.sub 8 c.zlo
    match sv with
    | .z => checkConstsTree {c with zhi := mid} l && checkConstsTree {c with zlo := Nat.add mid 1} r
    | .h4 =>
      let hi := nmin c.h4hi npos
      checkConstsTree {c with h4hi := mid} l && checkConstsTree {c with h4lo := Nat.add mid 1, h4hi := hi} r
    | .h5 =>
      let hi := nmin c.h5hi (nmin npos (if c.symH then c.h4hi else 8))
      checkConstsTree {c with h5hi := mid} l && checkConstsTree {c with h5lo := Nat.add mid 1, h5hi := hi} r
    | .a0 =>
      let hi := nmin c.a0hi npos
      checkConstsTree {c with a0hi := mid} l && checkConstsTree {c with a0lo := Nat.add mid 1, a0hi := hi} r
    | .a1 =>
      let hi := nmin c.a1hi (nmin npos (if c.symA then c.a0hi else 8))
      checkConstsTree {c with a1hi := mid} l && checkConstsTree {c with a1lo := Nat.add mid 1, a1hi := hi} r
    | .s4 =>
      let hi := nmin c.s4hi npos
      checkConstsTree {c with s4hi := mid} l && checkConstsTree {c with s4lo := Nat.add mid 1, s4hi := hi} r
    | .k4 =>
      let hi := nmin c.k4hi (nmin npos (nmin c.s4hi c.h4hi))
      checkConstsTree {c with k4hi := mid} l && checkConstsTree {c with k4lo := Nat.add mid 1, k4hi := hi} r

private def checkTreeAtType (t : VType) (symA symH : Bool)
    (zlo zhi h4lo h4hi h5lo h5hi a0lo a0hi a1lo a1hi s4hi k4hi : Nat) : CertTree → Bool
  | .contraH5 => true
  | .leaf terms =>
    if keepType t zlo zhi h4lo h4hi h5lo h5hi a0lo a0hi a1lo a1hi s4hi k4hi then checkPt t terms 0 0 else true
  | .split sv mid l r =>
    if !keepType t zlo zhi h4lo h4hi h5lo h5hi a0lo a0hi a1lo a1hi s4hi k4hi then true
    else
      let npos := Nat.sub 8 zlo
      let m1 := Nat.add mid 1
      match sv with
      | .z =>
        checkTreeAtType t symA symH zlo mid h4lo h4hi h5lo h5hi a0lo a0hi a1lo a1hi s4hi k4hi l &&
        checkTreeAtType t symA symH m1 zhi h4lo h4hi h5lo h5hi a0lo a0hi a1lo a1hi s4hi k4hi r
      | .h4 =>
        let hi := nmin h4hi npos
        checkTreeAtType t symA symH zlo zhi h4lo mid h5lo h5hi a0lo a0hi a1lo a1hi s4hi k4hi l &&
        checkTreeAtType t symA symH zlo zhi m1 hi h5lo h5hi a0lo a0hi a1lo a1hi s4hi k4hi r
      | .h5 =>
        let hi := nmin h5hi (nmin npos (if symH then h4hi else 8))
        checkTreeAtType t symA symH zlo zhi h4lo h4hi h5lo mid a0lo a0hi a1lo a1hi s4hi k4hi l &&
        checkTreeAtType t symA symH zlo zhi h4lo h4hi m1 hi a0lo a0hi a1lo a1hi s4hi k4hi r
      | .a0 =>
        let hi := nmin a0hi npos
        checkTreeAtType t symA symH zlo zhi h4lo h4hi h5lo h5hi a0lo mid a1lo a1hi s4hi k4hi l &&
        checkTreeAtType t symA symH zlo zhi h4lo h4hi h5lo h5hi m1 hi a1lo a1hi s4hi k4hi r
      | .a1 =>
        let hi := nmin a1hi (nmin npos (if symA then a0hi else 8))
        checkTreeAtType t symA symH zlo zhi h4lo h4hi h5lo h5hi a0lo a0hi a1lo mid s4hi k4hi l &&
        checkTreeAtType t symA symH zlo zhi h4lo h4hi h5lo h5hi a0lo a0hi m1 hi s4hi k4hi r
      | .s4 =>
        let hi := nmin s4hi npos
        checkTreeAtType t symA symH zlo zhi h4lo h4hi h5lo h5hi a0lo a0hi a1lo a1hi mid k4hi l &&
        checkTreeAtType t symA symH zlo zhi h4lo h4hi h5lo h5hi a0lo a0hi a1lo a1hi hi k4hi r
      | .k4 =>
        let hi := nmin k4hi (nmin npos (nmin s4hi h4hi))
        checkTreeAtType t symA symH zlo zhi h4lo h4hi h5lo h5hi a0lo a0hi a1lo a1hi s4hi mid l &&
        checkTreeAtType t symA symH zlo zhi h4lo h4hi h5lo h5hi a0lo a0hi a1lo a1hi s4hi hi r

private def keepBno (bR : Nat) (b0 b1 b2 b3 : Bool) (forb : M6) (t : VType) : Bool :=
  if Nat.beq bR 2 then true
  else if Nat.beq bR 0 then !t.isB6 && !t.hasEb
  else
    (!t.isB6 || ((b0 || t.m0) && (b1 || t.m1) && (b2 || t.m2) && (b3 || t.m3))) &&
    (!t.eb0 || b0) && (!t.eb1 || b1) && (!t.eb2 || b2) && (!t.eb3 || b3) &&
    (!t.hasEb || Nat.ble (t.ftc.or forb).pop 4)


/- Pure-Nat Farkas soundness -/

private def rowCL (c : Ctx) : RowTag → Nat
  | .sum1_ge => 8 | .mask_ge _ => 4 | .z_ge => c.zlo
  | .h4_ge => c.h4lo | .h5_ge => c.h5lo | .a0_ge => c.a0lo | .a1_ge => c.a1lo
  | .s4_ge => c.s4lo | .k4_ge => c.k4lo | .dT_ge => c.needDT
  | .dn_ge => c.r0 + c.r1 + c.r2 + c.r3 | .bR1 => 1 | .bno _ => 1
  | .tr_ge v => c.ntAt v | _ => 0

private def rowCR (c : Ctx) : RowTag → Nat
  | .sum1_le => 8 | .mask_le _ => 4 | .z_le => c.zhi
  | .h4_le => c.h4hi | .h5_le => c.h5hi | .a0_le => c.a0hi | .a1_le => c.a1hi
  | .s4_le => c.s4hi | .k4_le => c.k4hi
  | .egS4 shi klo => shi * (shi - 1) - klo * (klo - 1)
  | .tr_le v => c.remAt v | .mcap _ _ => 1 | _ => 0

private def rowLHS (t : VType) : RowTag → Nat
  | .sum1_le => 1 | .mask_le v => b2n (t.maskAt v)
  | .z_le => b2n t.dR0 | .h4_le => b2n t.h4p | .h5_le => b2n t.h5p
  | .a0_le => b2n t.a0p | .a1_le => b2n t.a1p | .s4_le => b2n t.dR4 | .k4_le => b2n t.k4p
  | .grH4 _ => if t.h4p then t.dR else 0 | .grH5 _ => if t.h5p then t.dR else 0
  | .grA0 _ => if t.a0p then t.dR else 0 | .grA1 _ => if t.a1p then t.dR else 0
  | .egS4 _ _ => if t.dR4 then t.dR else 0
  | .tr_le v => b2n (Nat.ble (t.trAt v) 5) | .mcap v i => b2n (Nat.beq (t.trAt v) i)
  | .ch1 S => if S.sub t.ftc then t.dR else 0
  | .ch2 S => if t.fq.hit S then t.dR else 0
  | .eb S => b2n (t.hasEb && S.sub t.ftc) | _ => 0

private def rowRHS (t : VType) : RowTag → Nat
  | .sum1_ge => 1 | .mask_ge v => b2n (t.maskAt v)
  | .z_ge => b2n t.dR0 | .h4_ge => b2n t.h4p | .h5_ge => b2n t.h5p
  | .a0_ge => b2n t.a0p | .a1_ge => b2n t.a1p | .s4_ge => b2n t.dR4 | .k4_ge => b2n t.k4p
  | .grH4 hi => if !t.c4 then Nat.min t.dR hi else 0
  | .grH5 hi => if !t.c5 then Nat.min t.dR hi else 0
  | .grA0 hi => if !t.hitS0 then Nat.min t.dR hi else 0
  | .grA1 hi => if !t.hitS1 then Nat.min t.dR hi else 0
  | .egS4 shi _ => if t.dR4 then 0 else Nat.min t.dR shi
  | .dT_ge => t.dT | .dn_ge => t.dn | .bR1 => b2n t.isB6
  | .bno u => b2n (t.isB6 && !(t.maskAt u)) | .tr_ge v => b2n (Nat.ble (t.trAt v) 5)
  | .ch1 S => if !(t.fq.hit S) then t.dR else 0
  | .ch2 S => if !(S.sub t.ftc) then t.dR else 0
  | .eb S => if t.isB6 && !(t.fq.hit S) then t.dR else 0 | _ => 0

private def sumCL (c : Ctx) : List (RowTag × Nat) → Nat
  | [] => 0 | (tag, w) :: rest => w * rowCL c tag + sumCL c rest
private def sumCR (c : Ctx) : List (RowTag × Nat) → Nat
  | [] => 0 | (tag, w) :: rest => w * rowCR c tag + sumCR c rest
private def sumLHS (t : VType) : List (RowTag × Nat) → Nat
  | [] => 0 | (tag, w) :: rest => w * rowLHS t tag + sumLHS t rest
private def sumRHS (t : VType) : List (RowTag × Nat) → Nat
  | [] => 0 | (tag, w) :: rest => w * rowRHS t tag + sumRHS t rest

private lemma checkConsts_sound (c : Ctx) : ∀ (terms : List (RowTag × Nat)) (aL aR : Nat),
    checkConsts c terms aL aR = true →
    (∀ p ∈ terms, tagOk c p.1 = true) ∧ aR + sumCR c terms < aL + sumCL c terms
  | [], aL, aR, h => by
    simp only [checkConsts] at h
    have hle := Nat.le_of_ble_eq_true h
    refine ⟨fun _ hp => ?_, ?_⟩
    · cases hp
    · simp only [sumCL, sumCR, nadd_eq] at hle ⊢; omega
  | (tag, w) :: rest, aL, aR, h => by
    simp only [checkConsts] at h
    by_cases hok : tagOk c tag = true
    · rw [hok] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases tag <;> (
        dsimp only at h
        obtain ⟨hr, hlt⟩ := checkConsts_sound c rest _ _ h
        refine ⟨fun p hp => ?_, ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp; exact hok; exact hr p hp
        · simp only [sumCL, sumCR, rowCL, rowCR, nadd_eq, nmul_eq, nsub_eq, Nat.add_assoc] at hlt ⊢; omega)
    · have hfl : tagOk c tag = false := Bool.eq_false_iff.mpr hok
      rw [hfl] at h; simp at h

private lemma checkPt_sound (t : VType) : ∀ (terms : List (RowTag × Nat)) (aL aR : Nat),
    checkPt t terms aL aR = true → aR + sumRHS t terms ≤ aL + sumLHS t terms
  | [], aL, aR, h => by
    simp only [checkPt] at h; simp only [sumLHS, sumRHS]; have := Nat.le_of_ble_eq_true h; omega
  | (tag, w) :: rest, aL, aR, h => by
    simp only [checkPt] at h
    cases tag with
    | egS4 shi klo =>
      dsimp only at h
      by_cases hd : t.dR4 = true
      · rw [if_pos hd] at h; have ih := checkPt_sound t rest _ _ h
        simp only [sumLHS, sumRHS, rowLHS, rowRHS, hd, ↓reduceIte, nadd_eq, nmul_eq] at ih ⊢; omega
      · rw [if_neg hd] at h; have ih := checkPt_sound t rest _ _ h
        have hdf : t.dR4 = false := Bool.eq_false_iff.mpr hd
        simp only [sumLHS, sumRHS, rowLHS, rowRHS, hdf, Bool.false_eq_true, ↓reduceIte, nmin_eq, nadd_eq, nmul_eq] at ih ⊢; omega
    | _ =>
      dsimp only at h
      have ih := checkPt_sound t rest _ _ h
      simp only [sumLHS, sumRHS, rowLHS, rowRHS, b2n, nmin_eq, nadd_eq, nmul_eq] at ih ⊢
      try split_ifs at ih ⊢
      all_goals omega

private lemma sum_farkas_rows {R : Finset Pt} {vt : Pt → VType} {c : Ctx} :
    ∀ (terms : List (RowTag × Nat)),
    (∀ p ∈ terms, (∑ q ∈ R, rowLHS (vt q) p.1) + rowCL c p.1 ≤
                  (∑ q ∈ R, rowRHS (vt q) p.1) + rowCR c p.1) →
    (∑ q ∈ R, sumLHS (vt q) terms) + sumCL c terms ≤
    (∑ q ∈ R, sumRHS (vt q) terms) + sumCR c terms
  | [], _ => by simp [sumLHS, sumRHS, sumCL, sumCR]
  | (tag, w) :: rest, h => by
    have h1 := h (tag, w) (List.mem_cons_self ..)
    have h1w : w * ((∑ q ∈ R, rowLHS (vt q) tag) + rowCL c tag) ≤
               w * ((∑ q ∈ R, rowRHS (vt q) tag) + rowCR c tag) := Nat.mul_le_mul_left w h1
    have ih := sum_farkas_rows rest (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have hL : ∑ q ∈ R, sumLHS (vt q) ((tag, w) :: rest) =
        w * (∑ q ∈ R, rowLHS (vt q) tag) + ∑ q ∈ R, sumLHS (vt q) rest := by
      simp only [sumLHS, sum_add_distrib, ← mul_sum]
    have hR : ∑ q ∈ R, sumRHS (vt q) ((tag, w) :: rest) =
        w * (∑ q ∈ R, rowRHS (vt q) tag) + ∑ q ∈ R, sumRHS (vt q) rest := by
      simp only [sumRHS, sum_add_distrib, ← mul_sum]
    rw [hL, hR]; simp only [sumCL, sumCR]
    rw [Nat.mul_add, Nat.mul_add] at h1w; omega

private lemma farkas_unsat {R : Finset Pt} {vt : Pt → VType} {c : Ctx}
    {terms : List (RowTag × Nat)}
    (hc : checkConsts c terms 0 0 = true)
    (hpt : ∀ q ∈ R, checkPt (vt q) terms 0 0 = true)
    (hrows : ∀ tag, tagOk c tag = true →
      (∑ q ∈ R, rowLHS (vt q) tag) + rowCL c tag ≤
      (∑ q ∈ R, rowRHS (vt q) tag) + rowCR c tag) : False := by
  obtain ⟨hok, hgap⟩ := checkConsts_sound c terms 0 0 hc
  have hsum_rows := sum_farkas_rows (R := R) (vt := vt) (c := c) terms (fun p hp => hrows p.1 (hok p hp))
  have hsum_pt : ∑ q ∈ R, sumRHS (vt q) terms ≤ ∑ q ∈ R, sumLHS (vt q) terms :=
    sum_le_sum fun q hq => by simpa using checkPt_sound (vt q) terms 0 0 (hpt q hq)
  omega

/- M6 <-> Finset (Fin 6) bridges -/

private def m6Of (S : Finset (Fin 6)) : M6 :=
  ⟨decide ((0 : Fin 6) ∈ S), decide ((1 : Fin 6) ∈ S), decide ((2 : Fin 6) ∈ S),
   decide ((3 : Fin 6) ∈ S), decide ((4 : Fin 6) ∈ S), decide ((5 : Fin 6) ∈ S)⟩

private def m6Set (m : M6) : Finset (Fin 6) := univ.filter fun i => m.get i.val = true

private lemma m6Of_get (S : Finset (Fin 6)) (i : Fin 6) : (m6Of S).get i.val = decide (i ∈ S) := by
  fin_cases i <;> rfl
private lemma mem_m6Set_iff (m : M6) (i : Fin 6) : i ∈ m6Set m ↔ m.get i.val = true := by simp [m6Set]
private lemma m6Of_m6Set (m : M6) : m6Of (m6Set m) = m := by
  rcases m with ⟨b0, b1, b2, b3, b4, b5⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide
private lemma m6Set_m6Of (S : Finset (Fin 6)) : m6Set (m6Of S) = S := by
  ext i; simp [mem_m6Set_iff, m6Of_get]
private lemma m6Of_zero : m6Of ∅ = M6.zero := rfl
private lemma m6Of_set (S : Finset (Fin 6)) (i : Fin 6) : (m6Of S).set i.val = m6Of (insert i S) := by
  fin_cases i <;> simp [m6Of, M6.set]
private lemma m6Of_or (A B : Finset (Fin 6)) : (m6Of A).or (m6Of B) = m6Of (A ∪ B) := by
  simp [m6Of, M6.or]
private lemma m6Of_compl (A : Finset (Fin 6)) : (m6Of A).compl = m6Of (univ \ A) := by
  simp [m6Of, M6.compl]
private lemma m6Of_pop (A : Finset (Fin 6)) : (m6Of A).pop = A.card := by
  have h : A.card = ∑ i : Fin 6, if i ∈ A then 1 else 0 := by
    rw [← card_filter, filter_mem_eq_inter, univ_inter]
  rw [h, Fin.sum_univ_six]; simp [m6Of, M6.pop, b2n, nadd_eq]; omega
private lemma m6Of_popDiff (A B : Finset (Fin 6)) : (m6Of A).popDiff (m6Of B) = (A \ B).card := by
  have h : (A \ B).card = ∑ i : Fin 6, if i ∈ A ∧ i ∉ B then 1 else 0 := by
    rw [← card_filter]; congr 1; ext i; simp
  rw [h, Fin.sum_univ_six]; simp [m6Of, M6.popDiff, b2n, nadd_eq]; omega
private lemma m6Of_sub_iff (A B : Finset (Fin 6)) : (m6Of A).sub (m6Of B) = true ↔ A ⊆ B := by
  simp only [M6.sub, m6Of, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, Finset.subset_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ i hi
    fin_cases i
    · exact h0.resolve_left (not_not.mpr hi)
    · exact h1.resolve_left (not_not.mpr hi)
    · exact h2.resolve_left (not_not.mpr hi)
    · exact h3.resolve_left (not_not.mpr hi)
    · exact h4.resolve_left (not_not.mpr hi)
    · exact h5.resolve_left (not_not.mpr hi)
  · intro h
    have mk : ∀ i : Fin 6, i ∉ A ∨ i ∈ B := fun i => if hi : i ∈ A then Or.inr (h hi) else Or.inl hi
    exact ⟨⟨⟨⟨⟨mk 0, mk 1⟩, mk 2⟩, mk 3⟩, mk 4⟩, mk 5⟩
private lemma m6Of_hit_iff (A B : Finset (Fin 6)) : (m6Of A).hit (m6Of B) = true ↔ (A ∩ B).Nonempty := by
  simp only [M6.hit, m6Of, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Finset.Nonempty, mem_inter]
  constructor
  · rintro (((((h | h) | h) | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
  · rintro ⟨i, hiA, hiB⟩; fin_cases i <;> simp_all
private lemma m6Of_disj_iff (A B : Finset (Fin 6)) : (m6Of A).disj (m6Of B) = true ↔ Disjoint A B := by
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty, ← m6Of_hit_iff]
  rcases m6Of A with ⟨a0, a1, a2, a3, a4, a5⟩; rcases m6Of B with ⟨b0, b1, b2, b3, b4, b5⟩
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;>
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide
private lemma m6Of_nonZero_iff (A : Finset (Fin 6)) : (m6Of A).nonZero = true ↔ A.Nonempty := by
  have h := m6Of_hit_iff A A; rw [inter_self] at h; rw [← h]
  rcases m6Of A with ⟨b0, b1, b2, b3, b4, b5⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
private lemma m6_sub_iff (S : M6) (B : Finset (Fin 6)) : S.sub (m6Of B) = true ↔ m6Set S ⊆ B := by
  conv_lhs => rw [← m6Of_m6Set S]
  exact m6Of_sub_iff (m6Set S) B
private lemma m6_hit_iff (A : Finset (Fin 6)) (S : M6) : (m6Of A).hit S = true ↔ (A ∩ m6Set S).Nonempty := by
  conv_lhs => rw [← m6Of_m6Set S]
  exact m6Of_hit_iff A (m6Set S)
private lemma m6_or_m6Set (A : Finset (Fin 6)) (S : M6) : (m6Of A).or S = m6Of (A ∪ m6Set S) := by
  conv_lhs => rw [← m6Of_m6Set S]
  exact m6Of_or A (m6Set S)

private lemma forallBool_true {p : Bool → Bool} (h : forallBool p = true) (b : Bool) : p b = true := by
  unfold forallBool at h; simp only [Bool.and_eq_true] at h
  cases b; exact h.1; exact h.2
private lemma fB_eq (b : Bool) (k : Bool → Bool) : fB b k = k b := by cases b <;> rfl
private lemma fM6_eq (m : M6) (k : M6 → Bool) : fM6 m k = k m := by
  rcases m with ⟨b0, b1, b2, b3, b4, b5⟩; simp [fM6, fB_eq]
private lemma fN7_eq {n : Nat} (hn : n ≤ 6) (k : Nat → Bool) : fN7 n k = k n := by
  interval_cases n <;> rfl

private lemma m6_get_set_eq (m : M6) {n : Nat} (hn : n < 6) : (m.set n).get n = true := by
  interval_cases n <;> rfl
private lemma m6_get_set_ne (m : M6) {n : Nat} (hn : n < 6) (i : Fin 6) (hne : i.val ≠ n) :
    (m.set n).get i.val = m.get i.val := by
  interval_cases n <;> fin_cases i <;> simp_all [M6.set, M6.get]

private lemma forallSubsets_go_true (avail : M6) (p : M6 → Bool) :
    ∀ (n rem : Nat) (cur target : M6),
    forallSubsets.go avail p n rem cur = true →
    (∀ i : Fin 6, n ≤ i.val → target.get i.val = cur.get i.val) →
    (∀ i : Fin 6, i.val < n → cur.get i.val = false) →
    (∀ i : Fin 6, i.val < n → target.get i.val = true → avail.get i.val = true) →
    (univ.filter fun i : Fin 6 => i.val < n ∧ target.get i.val = true).card = rem →
    p target = true
  | 0, rem, cur, target, hgo, hge, _, _, hcard => by
    have hrem0 : rem = 0 := by rw [← hcard]; exact card_eq_zero.mpr (by ext i; simp)
    subst hrem0
    have heq : cur = target := by
      have hg : ∀ i : Fin 6, cur.get i.val = target.get i.val := fun i => (hge i (Nat.zero_le _)).symm
      rcases cur with ⟨a0, a1, a2, a3, a4, a5⟩; rcases target with ⟨b0, b1, b2, b3, b4, b5⟩
      have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3; have h4 := hg 4; have h5 := hg 5
      simp [M6.get] at h0 h1 h2 h3 h4 h5; simp [h0, h1, h2, h3, h4, h5]
    subst heq; simpa [forallSubsets.go] using hgo
  | n + 1, rem, cur, target, hgo, hge, hlt0, hav, hcard => by
    simp only [forallSubsets.go] at hgo
    have hskip : forallSubsets.go avail p n rem cur = true := by
      by_cases hs : forallSubsets.go avail p n rem cur = true
      · exact hs
      · rw [Bool.eq_false_iff.mpr hs] at hgo; simp at hgo
    rw [hskip] at hgo; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgo
    by_cases hn6 : n < 6
    · let fn : Fin 6 := ⟨n, hn6⟩
      by_cases ht : target.get n = true
      · have hav_n : avail.get n = true := hav fn (Nat.lt_succ_self n) ht
        have hpos : 1 ≤ rem := by
          rw [← hcard]; exact card_pos.mpr ⟨fn, mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_self n, ht⟩⟩
        rw [if_pos (by simp [Nat.ble_eq_true_of_le hpos, hav_n])] at hgo
        apply forallSubsets_go_true avail p n (rem - 1) (cur.set n) target hgo
        · intro i hi
          by_cases hin : i.val = n
          · rw [hin, ht, m6_get_set_eq cur hn6]
          · rw [m6_get_set_ne cur hn6 i hin]; exact hge i (by omega)
        · intro i hi
          rw [m6_get_set_ne cur hn6 i (by omega)]; exact hlt0 i (Nat.lt_succ_of_lt hi)
        · intro i hi hti; exact hav i (Nat.lt_succ_of_lt hi) hti
        · have hsplit : (univ.filter fun i : Fin 6 => i.val < n + 1 ∧ target.get i.val = true) =
              insert fn (univ.filter fun i : Fin 6 => i.val < n ∧ target.get i.val = true) := by
            ext i; simp only [mem_filter, mem_univ, true_and, mem_insert]
            constructor
            · rintro ⟨hlt, hti⟩; by_cases hin : i.val = n; exact Or.inl (Fin.ext hin); exact Or.inr ⟨by omega, hti⟩
            · rintro (rfl | ⟨hlt, hti⟩); exact ⟨Nat.lt_succ_self n, ht⟩; exact ⟨Nat.lt_succ_of_lt hlt, hti⟩
          rw [hsplit, card_insert_of_notMem (by simp [fn])] at hcard; omega
      · have htf : target.get n = false := Bool.eq_false_iff.mpr ht
        apply forallSubsets_go_true avail p n rem cur target hskip
        · intro i hi
          by_cases hin : i.val = n
          · rw [hin, htf, hlt0 ⟨n, hn6⟩ (Nat.lt_succ_self n)]
          · exact hge i (by omega)
        · intro i hi; exact hlt0 i (Nat.lt_succ_of_lt hi)
        · intro i hi hti; exact hav i (Nat.lt_succ_of_lt hi) hti
        · rw [← hcard]; congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hti⟩; exact ⟨Nat.lt_succ_of_lt hlt, hti⟩
          · rintro ⟨hlt, hti⟩; refine ⟨?_, hti⟩
            by_contra hge'; have : i.val = n := by omega
            rw [this, htf] at hti; cases hti
    · apply forallSubsets_go_true avail p n rem cur target hskip
      · intro i hi; omega
      · intro i hi; exact hlt0 i (Nat.lt_succ_of_lt hi)
      · intro i hi hti; exact hav i (Nat.lt_succ_of_lt hi) hti
      · rw [← hcard]; congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
        have := i.isLt; exact ⟨fun ⟨_, h⟩ => ⟨by omega, h⟩, fun ⟨_, h⟩ => ⟨by omega, h⟩⟩

private lemma forallSubsets_true {A F : Finset (Fin 6)} {p : M6 → Bool}
    (h : forallSubsets (m6Of A) F.card p = true) (hsub : F ⊆ A) : p (m6Of F) = true := by
  apply forallSubsets_go_true (m6Of A) p 6 F.card M6.zero (m6Of F) h
  · intro i hi; have := i.isLt; omega
  · intro i _; fin_cases i <;> rfl
  · intro i _ hti; rw [m6Of_get, decide_eq_true_eq] at hti ⊢; exact hsub hti
  · have : (univ.filter fun i : Fin 6 => i.val < 6 ∧ (m6Of F).get i.val = true) = F := by
      ext i; simp [i.isLt, m6Of_get]
    rw [this]


private structure C4Data where
  T : Spc
  hT : Packing T
  h8 : 8 ≤ T.card
  c : ↑T → Fin 6
  hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B
  hpair : ∀ i : Fin 6, (univ.filter fun A : ↑T => c A = i).card ≤ 2
  N : Fin 6 → Spc
  hN : Compat6 T c N
  hmin : ∀ N', Compat6 T c N' → score6 T N ≤ score6 T N'
  hle6 : ∀ v : Pt, dE T N v ≤ 6
  hno3 : ∀ u v w : Pt, u ∈ B6 T N → v ∈ B6 T N → w ∈ B6 T N →
    ({u, v} : Blk) ∈ E6 T N → ({v, w} : Blk) ∈ E6 T N → ({w, u} : Blk) ∈ E6 T N → False
  f : Fin 4 → Pt
  hinj : Function.Injective f
  hfB : ∀ v : Fin 4, f v ∈ B6 T N
  hind : ∀ u v : Fin 4, ({f u, f v} : Blk) ∈ E6 T N ↔
    (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val

private def C4Data.Cset (D : C4Data) : Finset Pt := univ.image D.f
private def C4Data.Rset (D : C4Data) : Finset Pt := univ \ D.Cset
private def C4Data.F (D : C4Data) (v : Fin 4) : Finset (Fin 6) := freeCols D.c D.N (D.f v)
private def fin4Prev : Fin 4 → Fin 4 | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2
private def fin4Next : Fin 4 → Fin 4 | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0
private lemma fin4Prev_val (v : Fin 4) : (fin4Prev v).val = prev4 v.val := by fin_cases v <;> rfl
private lemma fin4Next_val (v : Fin 4) : (fin4Next v).val = next4 v.val := by fin_cases v <;> rfl

private lemma C4Data.card_Cset (D : C4Data) : D.Cset.card = 4 := by
  rw [C4Data.Cset, card_image_of_injective _ D.hinj, card_univ, Fintype.card_fin]
private lemma C4Data.card_Rset (D : C4Data) : D.Rset.card = 8 := by
  rw [C4Data.Rset, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, D.card_Cset]
private lemma C4Data.mem_Rset_iff (D : C4Data) (q : Pt) : q ∈ D.Rset ↔ ∀ v : Fin 4, q ≠ D.f v := by
  simp [C4Data.Rset, C4Data.Cset, eq_comm]
private lemma C4Data.adj_prev (D : C4Data) (v : Fin 4) : ({D.f (fin4Prev v), D.f v} : Blk) ∈ E6 D.T D.N := by
  rw [D.hind]; fin_cases v <;> decide
private lemma C4Data.adj_next (D : C4Data) (v : Fin 4) : ({D.f (fin4Next v), D.f v} : Blk) ∈ E6 D.T D.N := by
  rw [D.hind]; fin_cases v <;> decide
private lemma C4Data.f_dE (D : C4Data) (v : Fin 4) : dE D.T D.N (D.f v) = 6 :=
  (mem_filter.mp (D.hfB v)).2

private lemma C4Data.b6_props (D : C4Data) {q : Pt} (hq : q ∈ B6 D.T D.N) :
    dE D.T D.N q = 6 ∧ (d D.T q = 1 ∨ d D.T q = 2) ∧
    (freeCols D.c D.N q).card = d D.T q + 1 ∧ degN D.N q + 2 * d D.T q = 5 := by
  have h6 : dE D.T D.N q = 6 := (mem_filter.mp hq).2
  have hde := dE_eq D.hT D.hN q
  have hfc := card_freeCols D.hc D.hN q
  have hlo : 1 ≤ d D.T q := Packing.full D.hT q
  refine ⟨h6, by omega, by omega, by omega⟩

private lemma C4Data.F_disj_next (D : C4Data) (v : Fin 4) : Disjoint (D.F v) (D.F (fin4Next v)) := by
  have h := D.adj_next v; rw [pair_comm] at h; exact min_M1 D.hN D.hmin h

private lemma C4Data.F_card_23 (D : C4Data) (v : Fin 4) : (D.F v).card = 2 ∨ (D.F v).card = 3 := by
  obtain ⟨_, h12, hfc, _⟩ := D.b6_props (D.hfB v); change (D.F v).card = _ at hfc; omega

private lemma C4Data.f_degR (D : C4Data) (v : Fin 4) :
    (D.Rset.filter fun q => ({D.f v, q} : Blk) ∈ E6 D.T D.N).card = 4 := by
  have hall := card_Enbrs (T := D.T) (N := D.N) (D.f v)
  have h6 := D.f_dE v
  let E_all := univ.filter fun q : Pt => ({D.f v, q} : Blk) ∈ E6 D.T D.N
  change E_all.card = dE D.T D.N (D.f v) at hall
  have hC_sub : E_all ∩ D.Cset = {D.f (fin4Prev v), D.f (fin4Next v)} := by
    ext q; simp only [E_all, mem_inter, mem_filter, mem_univ, true_and, C4Data.Cset, mem_image,
      mem_insert, mem_singleton]
    constructor
    · rintro ⟨hqE, u, rfl⟩; rw [D.hind] at hqE; fin_cases v <;> fin_cases u <;> simp_all [fin4Prev, fin4Next]
    · rintro (rfl | rfl)
      · exact ⟨by rw [pair_comm]; exact D.adj_prev v, fin4Prev v, rfl⟩
      · exact ⟨by rw [pair_comm]; exact D.adj_next v, fin4Next v, rfl⟩
  have hne : D.f (fin4Prev v) ≠ D.f (fin4Next v) := fun h => by
    have := D.hinj h; fin_cases v <;> simp [fin4Prev, fin4Next] at this
  have hC_card : (E_all ∩ D.Cset).card = 2 := by rw [hC_sub, card_pair hne]
  have hR_eq : (D.Rset.filter fun q => ({D.f v, q} : Blk) ∈ E6 D.T D.N) = E_all \ D.Cset := by
    ext q; simp [E_all, C4Data.Rset, and_comm]
  have hsplit := card_sdiff_add_card_inter E_all D.Cset
  rw [hR_eq]; omega

private def C4Data.actCols (D : C4Data) (v : Fin 4) : Finset (Fin 6) :=
  D.F (fin4Prev v) ∪ D.F (fin4Next v)
private def C4Data.untrigCols (D : C4Data) (v : Fin 4) : Finset (Fin 6) :=
  univ \ (D.F v ∪ D.actCols v)
private def C4Data.dR (D : C4Data) (q : Pt) : Nat :=
  (D.Rset.filter fun r => ({q, r} : Blk) ∈ E6 D.T D.N).card
private def C4Data.sC (D : C4Data) (q : Pt) : Nat :=
  (univ.filter fun v : Fin 4 => ({D.f v, q} : Blk) ∈ E6 D.T D.N).card

private lemma C4Data.dE_split (D : C4Data) (q : Pt) : D.sC q + D.dR q = dE D.T D.N q := by
  have hall := card_Enbrs (T := D.T) (N := D.N) q
  let E_all := univ.filter fun r : Pt => ({q, r} : Blk) ∈ E6 D.T D.N
  change E_all.card = dE D.T D.N q at hall
  have h1 : (E_all ∩ D.Cset).card = D.sC q := by
    have heq : E_all ∩ D.Cset = (univ.filter fun v : Fin 4 => ({D.f v, q} : Blk) ∈ E6 D.T D.N).image D.f := by
      ext r; simp only [E_all, mem_inter, mem_filter, mem_univ, true_and, C4Data.Cset, mem_image]
      exact ⟨fun ⟨hrE, v, hv⟩ => ⟨v, by subst hv; rw [pair_comm]; exact hrE, hv⟩,
             fun ⟨v, hvE, hv⟩ => ⟨by subst hv; rw [pair_comm]; exact hvE, v, hv⟩⟩
    rw [heq, card_image_of_injective _ D.hinj]; rfl
  have h2 : (E_all \ D.Cset).card = D.dR q := by congr 1; ext r; simp [E_all, C4Data.Rset, and_comm]
  have hsp := card_sdiff_add_card_inter E_all D.Cset; omega

private lemma C4Data.not_E6_of_N (D : C4Data) {u v : Pt} {i : Fin 6}
    (h : ({u, v} : Blk) ∈ D.N i) : ({u, v} : Blk) ∉ E6 D.T D.N := fun hE =>
  (mem_sdiff.mp hE).2 (mem_biUnion.mpr ⟨i, mem_univ _, h⟩)

private lemma C4Data.col_not_free_of_N (D : C4Data) {u v : Pt} {i : Fin 6}
    (h : ({u, v} : Blk) ∈ D.N i) : i ∉ freeCols D.c D.N u ∧ i ∉ freeCols D.c D.N v :=
  ⟨fun hf => (mem_sdiff.mp hf).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{u, v}, h, by simp⟩)),
   fun hf => (mem_sdiff.mp hf).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{u, v}, h, by simp⟩))⟩

private lemma C4Data.N_unique_col (D : C4Data) {u v : Pt} {i j : Fin 6}
    (hi : ({u, v} : Blk) ∈ D.N i) (hj : ({u, v} : Blk) ∈ D.N j) : i = j := by
  by_contra hne; exact disjoint_left.mp (Compat6.hunique D.hN i j hne) hi hj

private lemma C4Data.N_unique_nbr (D : C4Data) {u v w : Pt} {i : Fin 6}
    (hv : ({u, v} : Blk) ∈ D.N i) (hw : ({u, w} : Blk) ∈ D.N i) : v = w := by
  by_contra hne
  have hene : ({u, v} : Blk) ≠ {u, w} := fun h => by
    have : v ∈ ({u, w} : Blk) := h ▸ by simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    · have h2 := (mem_filter.mp (Compat6.hpairs D.hN i hv)).2
      rw [pair_eq_singleton, card_singleton] at h2; omega
    · exact hne rfl
  exact disjoint_left.mp (Compat6.hmatch D.hN i _ hv _ hw hene) (by simp : u ∈ ({u, v} : Blk)) (by simp : u ∈ ({u, w} : Blk))

private noncomputable def C4Data.trigColAt (D : C4Data) (v : Fin 4) (q : Pt) : Nat :=
  if h : ∃ i : Fin 6, ({D.f v, q} : Blk) ∈ D.N i ∧ i ∈ D.actCols v then (Classical.choose h).val else 6

private lemma C4Data.trigColAt_lt_iff (D : C4Data) (v : Fin 4) (q : Pt) :
    D.trigColAt v q ≤ 5 ↔ ∃ i : Fin 6, ({D.f v, q} : Blk) ∈ D.N i ∧ i ∈ D.actCols v := by
  unfold C4Data.trigColAt; split_ifs with h
  · exact ⟨fun _ => h, fun _ => Nat.le_of_lt_succ (Classical.choose h).isLt⟩
  · exact ⟨fun h5 => by omega, fun h' => absurd h' h⟩

private lemma C4Data.trigColAt_eq_iff (D : C4Data) (v : Fin 4) (q : Pt) (i : Fin 6) :
    D.trigColAt v q = i.val ↔ ({D.f v, q} : Blk) ∈ D.N i ∧ i ∈ D.actCols v := by
  unfold C4Data.trigColAt; split_ifs with h
  · constructor
    · intro heq; have hci : Classical.choose h = i := Fin.ext heq; rw [← hci]; exact Classical.choose_spec h
    · intro hi; have hci : Classical.choose h = i := D.N_unique_col (Classical.choose_spec h).1 hi.1; rw [hci]
  · exact ⟨fun heq => by have := i.isLt; omega, fun hi => absurd ⟨i, hi⟩ h⟩

private def C4Data.trigColsOf (D : C4Data) (q : Pt) : Finset (Fin 6) :=
  univ.filter fun i : Fin 6 => ∃ v : Fin 4, ({D.f v, q} : Blk) ∈ D.N i ∧ i ∈ D.actCols v

private lemma C4Data.no_edge_cov_hit (D : C4Data) {q r : Pt}
    (hr : r ∈ D.Rset) (hqr : ({q, r} : Blk) ∈ E6 D.T D.N) :
    Disjoint (freeCols D.c D.N r) (freeCols D.c D.N q ∪ D.trigColsOf q) := by
  rw [disjoint_union_right]
  refine ⟨(min_M1 D.hN D.hmin hqr).symm, ?_⟩
  rw [disjoint_left]; intro i hir hit
  obtain ⟨v, hvN, hvact⟩ := (mem_filter.mp hit).2
  rcases mem_union.mp hvact with hip | hin
  · exact min_M4 D.hN D.hmin (D.f_dE (fin4Prev v)).ge (((D.mem_Rset_iff r).mp hr (fin4Prev v)).symm)
      (D.adj_prev v) hqr hip hir hvN
  · exact min_M4 D.hN D.hmin (D.f_dE (fin4Next v)).ge (((D.mem_Rset_iff r).mp hr (fin4Next v)).symm)
      (D.adj_next v) hqr hin hir hvN

private lemma C4Data.sum_dR_le_sum_min (D : C4Data) (A B : Finset Pt)
    (hAR : A ⊆ D.Rset) (hBR : B ⊆ D.Rset)
    (hno : ∀ q ∈ A, ∀ r ∈ D.Rset, ({q, r} : Blk) ∈ E6 D.T D.N → r ∈ B)
    {hi : Nat} (hAhi : A.card ≤ hi) :
    ∑ q ∈ A, D.dR q ≤ ∑ r ∈ B, Nat.min (D.dR r) hi := by
  have hdeg_eq : ∀ q ∈ A, D.dR q = (B.filter fun r => ({q, r} : Blk) ∈ E6 D.T D.N).card := fun q hq => by
    unfold C4Data.dR; congr 1; ext r; simp only [mem_filter]
    exact ⟨fun ⟨hr, hqr⟩ => ⟨hno q hq r hr hqr, hqr⟩, fun ⟨hrB, hqr⟩ => ⟨hBR hrB, hqr⟩⟩
  calc ∑ q ∈ A, D.dR q
      = ∑ q ∈ A, (B.filter fun r => ({q, r} : Blk) ∈ E6 D.T D.N).card := sum_congr rfl hdeg_eq
    _ = ∑ q ∈ A, ∑ r ∈ B, if ({q, r} : Blk) ∈ E6 D.T D.N then 1 else 0 := sum_congr rfl fun _ _ => by rw [card_filter]
    _ = ∑ r ∈ B, ∑ q ∈ A, if ({q, r} : Blk) ∈ E6 D.T D.N then 1 else 0 := sum_comm
    _ ≤ ∑ r ∈ B, Nat.min (D.dR r) hi := by
          refine sum_le_sum fun r _ => ?_; rw [← card_filter]
          refine le_min ?_ ((card_filter_le _ _).trans hAhi)
          exact card_le_card fun q hq => by
            obtain ⟨hqA, hqr⟩ := mem_filter.mp hq
            exact mem_filter.mpr ⟨hAR hqA, by rw [pair_comm]; exact hqr⟩

private lemma C4Data.sum_dR_le_sum (D : C4Data) (A B : Finset Pt)
    (hAR : A ⊆ D.Rset) (hBR : B ⊆ D.Rset)
    (hno : ∀ q ∈ A, ∀ r ∈ D.Rset, ({q, r} : Blk) ∈ E6 D.T D.N → r ∈ B) :
    ∑ q ∈ A, D.dR q ≤ ∑ r ∈ B, D.dR r :=
  (D.sum_dR_le_sum_min A B hAR hBR hno le_rfl).trans (sum_le_sum fun _ _ => Nat.min_le_left _ _)

private lemma C4Data.eg_s4_k4 (D : C4Data) (H K : Finset Pt)
    (hHR : H ⊆ D.Rset) (hKH : K ⊆ H)
    (hKind : ∀ u ∈ K, ∀ v ∈ K, ({u, v} : Blk) ∉ E6 D.T D.N)
    {shi klo : Nat} (hHhi : H.card ≤ shi) (hKlo : klo ≤ K.card) :
    ∑ q ∈ H, D.dR q ≤ (∑ r ∈ D.Rset \ H, Nat.min (D.dR r) shi) +
      (shi * (shi - 1) - klo * (klo - 1)) := by
  have hsplit : ∀ q ∈ H, D.dR q =
      (H.filter fun r => ({q, r} : Blk) ∈ E6 D.T D.N).card +
      ((D.Rset \ H).filter fun r => ({q, r} : Blk) ∈ E6 D.T D.N).card := fun q _ => by
    rw [C4Data.dR, ← card_union_of_disjoint]
    · congr 1; ext r; simp only [mem_union, mem_filter, mem_sdiff]
      constructor
      · intro ⟨hr, hqr⟩; by_cases hrH : r ∈ H; exact Or.inl ⟨hrH, hqr⟩; exact Or.inr ⟨⟨hr, hrH⟩, hqr⟩
      · rintro (⟨hrH, hqr⟩ | ⟨⟨hr, _⟩, hqr⟩); exact ⟨hHR hrH, hqr⟩; exact ⟨hr, hqr⟩
    · rw [disjoint_left]; intro r hr1 hr2
      exact (mem_sdiff.mp (mem_filter.mp hr2).1).2 (mem_filter.mp hr1).1
  rw [sum_congr rfl hsplit, sum_add_distrib]
  have hcross : ∑ q ∈ H, ((D.Rset \ H).filter fun r => ({q, r} : Blk) ∈ E6 D.T D.N).card ≤
      ∑ r ∈ D.Rset \ H, Nat.min (D.dR r) shi := by
    calc ∑ q ∈ H, ((D.Rset \ H).filter fun r => ({q, r} : Blk) ∈ E6 D.T D.N).card
        = ∑ q ∈ H, ∑ r ∈ D.Rset \ H, if ({q, r} : Blk) ∈ E6 D.T D.N then 1 else 0 :=
            sum_congr rfl fun _ _ => by rw [card_filter]
      _ = ∑ r ∈ D.Rset \ H, ∑ q ∈ H, if ({q, r} : Blk) ∈ E6 D.T D.N then 1 else 0 := sum_comm
      _ ≤ ∑ r ∈ D.Rset \ H, Nat.min (D.dR r) shi := by
            refine sum_le_sum fun r _ => ?_; rw [← card_filter]
            refine le_min ?_ ((card_filter_le _ _).trans hHhi)
            exact card_le_card fun q hq => by
              obtain ⟨hqH, hqr⟩ := mem_filter.mp hq
              exact mem_filter.mpr ⟨hHR hqH, by rw [pair_comm]; exact hqr⟩
  have hno_self : ∀ q : Pt, ({q, q} : Blk) ∉ E6 D.T D.N := fun q hq => by
    have h2 := (mem_filter.mp (mem_sdiff.mp hq).1).2
    rw [pair_eq_singleton, card_singleton] at h2; omega
  have hint : ∑ q ∈ H, (H.filter fun r => ({q, r} : Blk) ∈ E6 D.T D.N).card ≤
      H.card * (H.card - 1) - K.card * (K.card - 1) := by
    have h1 : ∀ q ∈ H, (H.filter fun r => ({q, r} : Blk) ∈ E6 D.T D.N).card ≤
        if q ∈ K then H.card - K.card else H.card - 1 := fun q hq => by
      split_ifs with hqK
      · have hc := card_le_card (show (H.filter fun r => ({q, r} : Blk) ∈ E6 D.T D.N) ⊆ H \ K from fun r hr => by
          obtain ⟨hrH, hqr⟩ := mem_filter.mp hr
          exact mem_sdiff.mpr ⟨hrH, fun hrK => hKind q hqK r hrK hqr⟩)
        rwa [card_sdiff_of_subset hKH] at hc
      · have hc := card_le_card (show (H.filter fun r => ({q, r} : Blk) ∈ E6 D.T D.N) ⊆ H.erase q from fun r hr => by
          obtain ⟨hrH, hqr⟩ := mem_filter.mp hr
          exact mem_erase.mpr ⟨fun h => hno_self q (h ▸ hqr), hrH⟩)
        rwa [card_erase_of_mem hq] at hc
    calc ∑ q ∈ H, (H.filter fun r => ({q, r} : Blk) ∈ E6 D.T D.N).card
        ≤ ∑ q ∈ H, if q ∈ K then H.card - K.card else H.card - 1 := sum_le_sum h1
      _ = (∑ _ ∈ K, (H.card - K.card)) + ∑ _ ∈ H \ K, (H.card - 1) := by
            rw [← sum_sdiff hKH, add_comm]; congr 1
            · exact sum_congr rfl fun _ hq => if_pos hq
            · exact sum_congr rfl fun _ hq => if_neg (mem_sdiff.mp hq).2
      _ = K.card * (H.card - K.card) + (H.card - K.card) * (H.card - 1) := by
            rw [sum_const, smul_eq_mul, sum_const, smul_eq_mul, card_sdiff_of_subset hKH]
      _ ≤ H.card * (H.card - 1) - K.card * (K.card - 1) := by
            have hKHc : K.card ≤ H.card := card_le_card hKH
            have hprod : K.card * (H.card - K.card) + (H.card - K.card) * (H.card - 1) + K.card * (K.card - 1)
                ≤ H.card * (H.card - 1) := by
              rcases Nat.eq_zero_or_pos H.card with h0 | hpos
              · have hk0 : K.card = 0 := by omega
                simp [h0, hk0]
              · rcases Nat.eq_zero_or_pos K.card with hk0 | hkpos
                · simp [hk0]
                · zify [hKHc, hpos, hkpos]; nlinarith
            omega
  have hmono : H.card * (H.card - 1) - K.card * (K.card - 1) ≤ shi * (shi - 1) - klo * (klo - 1) := by
    have hH2 := Nat.mul_le_mul hHhi (Nat.sub_le_sub_right hHhi 1)
    have hK2 := Nat.mul_le_mul hKlo (Nat.sub_le_sub_right hKlo 1)
    omega
  omega

private def C4Data.ebMaskAt (D : C4Data) (q : Pt) (u : Fin 4) : Bool :=
  decide (dE D.T D.N q = 5 ∧ d D.T q = 1 ∧ d D.T (D.f u) = 1 ∧
    (∃ v : Fin 4, ({D.f u, D.f v} : Blk) ∈ E6 D.T D.N ∧
      ∃ i : Fin 6, i ∈ D.F u ∧ ({D.f v, q} : Blk) ∈ D.N i) ∧
    D.sC q - b2n (decide (({D.f u, q} : Blk) ∈ E6 D.T D.N)) = 0)

private lemma C4Data.eb_exists_b6_nbr (D : C4Data) {q : Pt} {u : Fin 4}
    (heb : D.ebMaskAt q u = true) :
    (∃ r ∈ D.Rset, r ∈ B6 D.T D.N ∧ ({D.f u, r} : Blk) ∉ E6 D.T D.N) ∧
    (∃ r ∈ D.Rset, r ∈ B6 D.T D.N ∧ ({q, r} : Blk) ∈ E6 D.T D.N) := by
  simp only [C4Data.ebMaskAt, decide_eq_true_eq] at heb
  obtain ⟨hq5, hq1, hu1, ⟨v, huvE, i, hiu, hvqN⟩, hs0⟩ := heb
  have hM3 := min_M3_EB6 D.hN D.hmin D.hle6 (D.hfB u) (D.hfB v) hu1 hq1 hq5 huvE hiu hvqN
  let BR := (B6 D.T D.N) ∩ D.Rset
  have hLHS : 2 + (BR.filter fun r => ({D.f u, r} : Blk) ∈ E6 D.T D.N).card ≤
      ((B6 D.T D.N).filter fun r => ({D.f u, r} : Blk) ∈ E6 D.T D.N).card := by
    have hdisj : Disjoint ({D.f (fin4Prev u), D.f (fin4Next u)} : Finset Pt)
        (BR.filter fun r => ({D.f u, r} : Blk) ∈ E6 D.T D.N) := by
      rw [disjoint_left]; intro x hx1 hx2
      have hxR := (mem_inter.mp (mem_filter.mp hx2).1).2
      simp only [mem_insert, mem_singleton] at hx1
      rcases hx1 with rfl | rfl
      · exact (D.mem_Rset_iff _).mp hxR (fin4Prev u) rfl
      · exact (D.mem_Rset_iff _).mp hxR (fin4Next u) rfl
    have hsub : {D.f (fin4Prev u), D.f (fin4Next u)} ∪
        (BR.filter fun r => ({D.f u, r} : Blk) ∈ E6 D.T D.N) ⊆
        (B6 D.T D.N).filter fun r => ({D.f u, r} : Blk) ∈ E6 D.T D.N := by
      refine union_subset ?_ (fun r hr => mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hr).1).1, (mem_filter.mp hr).2⟩)
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨D.hfB _, by rw [pair_comm]; exact D.adj_prev u⟩
      · exact mem_filter.mpr ⟨D.hfB _, by rw [pair_comm]; exact D.adj_next u⟩
    have hne : D.f (fin4Prev u) ≠ D.f (fin4Next u) := fun h => by
      have := D.hinj h; fin_cases u <;> simp [fin4Prev, fin4Next] at this
    have hc := card_le_card hsub; rw [card_union_of_disjoint hdisj, card_pair hne] at hc; exact hc
  have hRHS : (((B6 D.T D.N).erase (D.f u)).filter fun r => ({q, r} : Blk) ∈ E6 D.T D.N).card ≤
      (BR.filter fun r => ({q, r} : Blk) ∈ E6 D.T D.N).card := by
    refine card_le_card fun r hr => ?_
    obtain ⟨hrB', hqr⟩ := mem_filter.mp hr; obtain ⟨hru, hrB⟩ := mem_erase.mp hrB'
    refine mem_filter.mpr ⟨mem_inter.mpr ⟨hrB, ?_⟩, hqr⟩
    rw [D.mem_Rset_iff]; intro w rfl
    have hwu : w ≠ u := fun h => hru (h ▸ rfl)
    have hfwq : ({D.f w, q} : Blk) ∈ E6 D.T D.N := by rw [pair_comm]; exact hqr
    have hge : b2n (decide (({D.f u, q} : Blk) ∈ E6 D.T D.N)) + 1 ≤ D.sC q := by
      by_cases huq : ({D.f u, q} : Blk) ∈ E6 D.T D.N
      · have hsub2 : ({u, w} : Finset (Fin 4)) ⊆ univ.filter fun x => ({D.f x, q} : Blk) ∈ E6 D.T D.N := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl; exact mem_filter.mpr ⟨mem_univ _, huq⟩; exact mem_filter.mpr ⟨mem_univ _, hfwq⟩
        have hc := card_le_card hsub2; rw [card_pair hwu.symm] at hc; simp [b2n, huq]; exact hc
      · have hpos : 1 ≤ D.sC q := card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hfwq⟩⟩
        simp [b2n, huq]; exact hpos
    omega
  have hstrict : (BR.filter fun r => ({D.f u, r} : Blk) ∈ E6 D.T D.N).card + 1 ≤
      (BR.filter fun r => ({q, r} : Blk) ∈ E6 D.T D.N).card := by omega
  constructor
  · by_contra! hall
    have hle : (BR.filter fun r => ({q, r} : Blk) ∈ E6 D.T D.N).card ≤ BR.card := card_filter_le _ _
    have heq : (BR.filter fun r => ({D.f u, r} : Blk) ∈ E6 D.T D.N) = BR :=
      filter_true_of_mem fun r hr => hall r (mem_inter.mp hr).2 (mem_inter.mp hr).1
    rw [heq] at hstrict; omega
  · obtain ⟨r, hr⟩ := card_pos.mp (by omega : 0 < (BR.filter fun r => ({q, r} : Blk) ∈ E6 D.T D.N).card)
    obtain ⟨hrBR, hqr⟩ := mem_filter.mp hr
    exact ⟨r, (mem_inter.mp hrBR).2, (mem_inter.mp hrBR).1, hqr⟩

private lemma C4Data.eb_need_le (D : C4Data) (S : M6) :
    (D.Rset.filter fun q =>
      ((D.ebMaskAt q 0 || D.ebMaskAt q 1 || D.ebMaskAt q 2 || D.ebMaskAt q 3) &&
       S.sub (m6Of (freeCols D.c D.N q ∪ D.trigColsOf q))) = true).card ≤
    ∑ r ∈ D.Rset.filter (fun r => r ∈ B6 D.T D.N ∧ !((m6Of (freeCols D.c D.N r)).hit S)), D.dR r := by
  let A := D.Rset.filter fun q =>
    ((D.ebMaskAt q 0 || D.ebMaskAt q 1 || D.ebMaskAt q 2 || D.ebMaskAt q 3) &&
     S.sub (m6Of (freeCols D.c D.N q ∪ D.trigColsOf q))) = true
  let B := D.Rset.filter fun r => r ∈ B6 D.T D.N ∧ !((m6Of (freeCols D.c D.N r)).hit S)
  calc A.card = ∑ _ ∈ A, 1 := by simp
    _ ≤ ∑ q ∈ A, (B.filter fun r => ({q, r} : Blk) ∈ E6 D.T D.N).card := by
          refine sum_le_sum fun q hq => ?_
          obtain ⟨_, hcond⟩ := mem_filter.mp hq
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hcond
          obtain ⟨heb, hSsub⟩ := hcond
          have hex : ∃ r ∈ D.Rset, r ∈ B6 D.T D.N ∧ ({q, r} : Blk) ∈ E6 D.T D.N := by
            rcases heb with ((h0 | h1) | h2) | h3
            · exact (D.eb_exists_b6_nbr h0).2
            · exact (D.eb_exists_b6_nbr h1).2
            · exact (D.eb_exists_b6_nbr h2).2
            · exact (D.eb_exists_b6_nbr h3).2
          obtain ⟨r, hrR, hrB, hqr⟩ := hex
          have hdisj := D.no_edge_cov_hit hrR hqr
          have hS : m6Set S ⊆ freeCols D.c D.N q ∪ D.trigColsOf q := (m6_sub_iff S _).mp hSsub
          have hnohit : (m6Of (freeCols D.c D.N r)).hit S = false :=
            Bool.eq_false_iff.mpr fun h => by
              obtain ⟨i, hi⟩ := (m6_hit_iff _ _).mp h
              exact disjoint_left.mp hdisj (mem_inter.mp hi).1 (hS (mem_inter.mp hi).2)
          exact card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_filter.mpr ⟨hrR, hrB, by simp [hnohit]⟩, hqr⟩⟩
    _ = ∑ q ∈ A, ∑ r ∈ B, if ({q, r} : Blk) ∈ E6 D.T D.N then 1 else 0 := sum_congr rfl fun _ _ => by rw [card_filter]
    _ = ∑ r ∈ B, ∑ q ∈ A, if ({q, r} : Blk) ∈ E6 D.T D.N then 1 else 0 := sum_comm
    _ ≤ ∑ r ∈ B, D.dR r := by
          refine sum_le_sum fun r _ => ?_; rw [← card_filter]
          exact card_le_card fun q hq => by
            obtain ⟨hqA, hqr⟩ := mem_filter.mp hq
            exact mem_filter.mpr ⟨(mem_filter.mp hqA).1, by rw [pair_comm]; exact hqr⟩

private noncomputable def C4Data.vtypeOf (D : C4Data) (s0 s1 : M6) (q : Pt) : VType :=
  let m0 := decide (({D.f 0, q} : Blk) ∈ E6 D.T D.N)
  let m1 := decide (({D.f 1, q} : Blk) ∈ E6 D.T D.N)
  let m2 := decide (({D.f 2, q} : Blk) ∈ E6 D.T D.N)
  let m3 := decide (({D.f 3, q} : Blk) ∈ E6 D.T D.N)
  let t0 := D.trigColAt 0 q
  let t1 := D.trigColAt 1 q
  let t2 := D.trigColAt 2 q
  let t3 := D.trigColAt 3 q
  let fq := m6Of (freeCols D.c D.N q)
  let tc := m6Of (D.trigColsOf q)
  let ftc := fq.or tc
  let dT := d D.T q
  let degN_q := degN D.N q
  let tcnt := Nat.add (Nat.add (b2n (Nat.ble t0 5)) (b2n (Nat.ble t1 5)))
                      (Nat.add (b2n (Nat.ble t2 5)) (b2n (Nat.ble t3 5)))
  let u0 := !m0 && !Nat.ble t0 5 && (m6Of (D.untrigCols 0)).nonZero
  let u1 := !m1 && !Nat.ble t1 5 && (m6Of (D.untrigCols 1)).nonZero
  let u2 := !m2 && !Nat.ble t2 5 && (m6Of (D.untrigCols 2)).nonZero
  let u3 := !m3 && !Nat.ble t3 5 && (m6Of (D.untrigCols 3)).nonZero
  let uCols := (if u0 then m6Of (D.untrigCols 0) else M6.zero).or
               ((if u1 then m6Of (D.untrigCols 1) else M6.zero).or
               ((if u2 then m6Of (D.untrigCols 2) else M6.zero).or
                (if u3 then m6Of (D.untrigCols 3) else M6.zero)))
  let uCnt := Nat.add (Nat.add (b2n u0) (b2n u1)) (Nat.add (b2n u2) (b2n u3))
  let kun := nmin uCnt (uCols.popDiff ftc)
  let dn := nmin degN_q (Nat.add tcnt kun)
  let dr := D.dR q
  let isB6 := decide (q ∈ B6 D.T D.N)
  let eb0 := D.ebMaskAt q 0
  let eb1 := D.ebMaskAt q 1
  let eb2 := D.ebMaskAt q 2
  let eb3 := D.ebMaskAt q 3
  let hasEb := eb0 || eb1 || eb2 || eb3
  ⟨m0, m1, m2, m3, t0, t1, t2, t3, fq, ftc, dT, dn, dr,
   Nat.beq dr 0, Nat.ble 1 dr, Nat.ble 4 dr,
   Nat.ble 1 dr && fq.b4, Nat.ble 1 dr && fq.b5, ftc.b4, ftc.b5,
   Nat.ble 1 dr && s0.sub ftc, Nat.ble 1 dr && s1.sub ftc,
   fq.hit s0, fq.hit s1, Nat.ble 4 dr && fq.b4,
   isB6, eb0, eb1, eb2, eb3, hasEb⟩

private lemma C4Data.degN_C_le_dn (D : C4Data) (s0 s1 : M6) {q : Pt} :
    (univ.filter fun v : Fin 4 => ∃ i : Fin 6, ({D.f v, q} : Blk) ∈ D.N i).card ≤ (D.vtypeOf s0 s1 q).dn := by
  let S := univ.filter fun v : Fin 4 => ∃ i : Fin 6, ({D.f v, q} : Blk) ∈ D.N i
  let St := S.filter fun v : Fin 4 => D.trigColAt v q ≤ 5
  let Su := S.filter fun v : Fin 4 => ¬ (D.trigColAt v q ≤ 5)
  have hS_sp : S.card = St.card + Su.card := (card_filter_add_card_filter_not _).symm
  have hle_degN : S.card ≤ degN D.N q := by
    rw [← card_Nnbrs D.hN q, ← card_image_of_injective S D.hinj]
    refine card_le_card fun r hr => ?_
    obtain ⟨v, hvS, rfl⟩ := mem_image.mp hr; obtain ⟨i, hi⟩ := (mem_filter.mp hvS).2
    exact mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨i, mem_univ _, by rw [pair_comm]; exact hi⟩⟩
  have hSt_eq : St.card =
      Nat.add (Nat.add (b2n (Nat.ble (D.trigColAt 0 q) 5)) (b2n (Nat.ble (D.trigColAt 1 q) 5)))
              (Nat.add (b2n (Nat.ble (D.trigColAt 2 q) 5)) (b2n (Nat.ble (D.trigColAt 3 q) 5))) := by
    have hEq : St = univ.filter fun v : Fin 4 => Nat.ble (D.trigColAt v q) 5 = true := by
      ext v; simp only [St, S, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨_, h5⟩; exact Nat.ble_eq_true_of_le h5
      · intro hb; have h5 := Nat.le_of_ble_eq_true hb
        obtain ⟨i, hi, _⟩ := (D.trigColAt_lt_iff v q).mp h5; exact ⟨⟨i, hi⟩, h5⟩
    rw [hEq, card_filter, Fin.sum_univ_four]; simp only [b2n, nadd_eq]; split_ifs <;> omega
  let uPred (v : Fin 4) : Bool :=
    !decide (({D.f v, q} : Blk) ∈ E6 D.T D.N) && !Nat.ble (D.trigColAt v q) 5 &&
    (m6Of (D.untrigCols v)).nonZero
  have hSu_sub : ∀ v ∈ Su, uPred v = true ∧ ∃ i : Fin 6, ({D.f v, q} : Blk) ∈ D.N i ∧
      i ∈ D.untrigCols v ∧ i ∉ freeCols D.c D.N q ∪ D.trigColsOf q := fun v hv => by
    obtain ⟨hvS, hnt⟩ := mem_filter.mp hv; obtain ⟨i, hi⟩ := (mem_filter.mp hvS).2
    have hnE := D.not_E6_of_N hi
    have hniF := (D.col_not_free_of_N hi).1; have hniFq := (D.col_not_free_of_N hi).2
    have hniAct : i ∉ D.actCols v := fun ha => hnt ((D.trigColAt_lt_iff v q).mpr ⟨i, hi, ha⟩)
    have hiU : i ∈ D.untrigCols v := by unfold C4Data.untrigCols; exact mem_sdiff.mpr ⟨mem_univ _, by simp [C4Data.F, hniF, hniAct]⟩
    have hniTc : i ∉ D.trigColsOf q := fun htc => by
      obtain ⟨w, hwN, hwAct⟩ := (mem_filter.mp htc).2
      have hweq := D.hinj (D.N_unique_nbr (by rw [pair_comm]; exact hwN) (by rw [pair_comm]; exact hi))
      subst hweq; exact hniAct hwAct
    refine ⟨?_, i, hi, hiU, by simp [hniFq, hniTc]⟩
    simp only [uPred, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, m6Of_nonZero_iff]
    exact ⟨⟨hnE, Bool.eq_false_iff.mpr fun hb => hnt (Nat.le_of_ble_eq_true hb)⟩, ⟨i, hiU⟩⟩
  have hSu_uCnt : Su.card ≤ Nat.add (Nat.add (b2n (uPred 0)) (b2n (uPred 1))) (Nat.add (b2n (uPred 2)) (b2n (uPred 3))) := by
    have hsub : Su ⊆ univ.filter fun v : Fin 4 => uPred v = true := fun v hv => mem_filter.mpr ⟨mem_univ _, (hSu_sub v hv).1⟩
    calc Su.card ≤ (univ.filter fun v : Fin 4 => uPred v = true).card := card_le_card hsub
      _ = ∑ v : Fin 4, if uPred v = true then 1 else 0 := by rw [card_filter]
      _ = _ := by rw [Fin.sum_univ_four]; simp only [b2n, nadd_eq]; split_ifs <;> omega
  let Uset : Finset (Fin 6) := (univ.filter fun v : Fin 4 => uPred v = true).biUnion D.untrigCols
  have hUset_m6 : m6Of Uset =
      (if uPred 0 then m6Of (D.untrigCols 0) else M6.zero).or
      ((if uPred 1 then m6Of (D.untrigCols 1) else M6.zero).or
      ((if uPred 2 then m6Of (D.untrigCols 2) else M6.zero).or
       (if uPred 3 then m6Of (D.untrigCols 3) else M6.zero))) := by
    have hif (b : Bool) (A : Finset (Fin 6)) : (if b then m6Of A else M6.zero) = m6Of (if b then A else ∅) := by
      cases b <;> rfl
    rw [hif, hif, hif, hif, m6Of_or, m6Of_or, m6Of_or]; congr 1; ext i
    simp only [Uset, mem_biUnion, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨v, hv, hi⟩; fin_cases v <;> simp_all
    · intro h; rcases h with h0 | h1 | h2 | h3
      · by_cases hp : uPred 0 = true; exact ⟨0, hp, by simpa [hp] using h0⟩; simp [hp] at h0
      · by_cases hp : uPred 1 = true; exact ⟨1, hp, by simpa [hp] using h1⟩; simp [hp] at h1
      · by_cases hp : uPred 2 = true; exact ⟨2, hp, by simpa [hp] using h2⟩; simp [hp] at h2
      · by_cases hp : uPred 3 = true; exact ⟨3, hp, by simpa [hp] using h3⟩; simp [hp] at h3
  have hSu_cols : Su.card ≤ (Uset \ (freeCols D.c D.N q ∪ D.trigColsOf q)).card := by
    let g : Fin 4 → Fin 6 := fun v => if h : v ∈ Su then Classical.choose (hSu_sub v h).2 else 0
    have hinj : Set.InjOn g Su := fun v hv w hw hvw => by
      have hv0 : v ∈ Su := hv; have hw0 : w ∈ Su := hw
      have hv' : ({D.f v, q} : Blk) ∈ D.N (g v) := by dsimp [g]; rw [dif_pos hv0]; exact (Classical.choose_spec (hSu_sub v hv0).2).1
      have hw' : ({D.f w, q} : Blk) ∈ D.N (g w) := by dsimp [g]; rw [dif_pos hw0]; exact (Classical.choose_spec (hSu_sub w hw0).2).1
      rw [← hvw] at hw'
      exact D.hinj (D.N_unique_nbr (by rw [pair_comm]; exact hv') (by rw [pair_comm]; exact hw'))
    have hsub : Su.image g ⊆ Uset \ (freeCols D.c D.N q ∪ D.trigColsOf q) := fun i hi => by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hi; have hsp := Classical.choose_spec (hSu_sub v hv).2
      rw [show g v = Classical.choose (hSu_sub v hv).2 from dif_pos hv]
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, (hSu_sub v hv).1⟩, hsp.2.1⟩, hsp.2.2⟩
    rw [← card_image_of_injOn hinj]; exact card_le_card hsub
  change S.card ≤ nmin (degN D.N q) _; rw [nmin_eq, nmin_eq]
  have hpop : ((if uPred 0 then m6Of (D.untrigCols 0) else M6.zero).or
               ((if uPred 1 then m6Of (D.untrigCols 1) else M6.zero).or
               ((if uPred 2 then m6Of (D.untrigCols 2) else M6.zero).or
                (if uPred 3 then m6Of (D.untrigCols 3) else M6.zero)))).popDiff
      ((m6Of (freeCols D.c D.N q)).or (m6Of (D.trigColsOf q))) =
      (Uset \ (freeCols D.c D.N q ∪ D.trigColsOf q)).card := by
    rw [← hUset_m6, m6Of_or, m6Of_popDiff]
  rw [hpop]
  exact le_min hle_degN (by rw [hS_sp, hSt_eq]; exact Nat.add_le_add_left (le_min hSu_uCnt hSu_cols) _)

-- Exact bridge for forallTrigOpt!
private def C4Data.ebFromV (D : C4Data) (q : Pt) (v u : Fin 4) : Prop :=
  ({D.f u, D.f v} : Blk) ∈ E6 D.T D.N ∧ d D.T (D.f u) = 1 ∧
  (∃ i : Fin 6, i ∈ D.F u ∧ ({D.f v, q} : Blk) ∈ D.N i) ∧
  D.sC q - b2n (decide (({D.f u, q} : Blk) ∈ E6 D.T D.N)) = 0

private lemma C4Data.ebMaskAt_iff (D : C4Data) (q : Pt) (u : Fin 4) :
    D.ebMaskAt q u = true ↔
    dE D.T D.N q = 5 ∧ d D.T q = 1 ∧
    (D.ebFromV q 0 u ∨ D.ebFromV q 1 u ∨ D.ebFromV q 2 u ∨ D.ebFromV q 3 u) := by
  simp only [C4Data.ebMaskAt, C4Data.ebFromV, decide_eq_true_eq]
  constructor
  · rintro ⟨h5, h1, hu1, ⟨v, huv, i, hiu, hvN⟩, hs0⟩
    refine ⟨h5, h1, ?_⟩
    fin_cases v
    · exact Or.inl ⟨huv, hu1, ⟨i, hiu, hvN⟩, hs0⟩
    · exact Or.inr (Or.inl ⟨huv, hu1, ⟨i, hiu, hvN⟩, hs0⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨huv, hu1, ⟨i, hiu, hvN⟩, hs0⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨huv, hu1, ⟨i, hiu, hvN⟩, hs0⟩))
  · rintro ⟨h5, h1, (⟨huv, hu1, hex, hs0⟩ | ⟨huv, hu1, hex, hs0⟩ | ⟨huv, hu1, hex, hs0⟩ | ⟨huv, hu1, hex, hs0⟩)⟩
    · exact ⟨h5, h1, hu1, ⟨0, huv, hex⟩, hs0⟩
    · exact ⟨h5, h1, hu1, ⟨1, huv, hex⟩, hs0⟩
    · exact ⟨h5, h1, hu1, ⟨2, huv, hex⟩, hs0⟩
    · exact ⟨h5, h1, hu1, ⟨3, huv, hex⟩, hs0⟩

private lemma C4Data.forallTrigOpt_vtypeOf (D : C4Data) {f0 f1 f2 f3 : M6}
    (hf0 : m6Of (D.F 0) = f0) (hf1 : m6Of (D.F 1) = f1)
    (hf2 : m6Of (D.F 2) = f2) (hf3 : m6Of (D.F 3) = f3)
    {q : Pt} (v : Fin 4) {p : Nat → Bool → Bool → Bool → Bool → Bool → Bool}
    (hall : forallTrigOpt f0 f1 f2 f3
      (decide (({D.f 0, q} : Blk) ∈ E6 D.T D.N)) (decide (({D.f 1, q} : Blk) ∈ E6 D.T D.N))
      (decide (({D.f 2, q} : Blk) ∈ E6 D.T D.N)) (decide (({D.f 3, q} : Blk) ∈ E6 D.T D.N))
      v.val p = true) :
    ∃ n2 : Bool,
      p (D.trigColAt v q) n2
        (decide (D.ebFromV q v 0)) (decide (D.ebFromV q v 1))
        (decide (D.ebFromV q v 2)) (decide (D.ebFromV q v 3)) = true ∧
      (n2 = true → dE D.T D.N q = 5 → 2 ≤ d D.T q) := by
  have hfg : ∀ u : Fin 4, F4get f0 f1 f2 f3 u.val = m6Of (D.F u) := fun u => by
    fin_cases u <;> simp [F4get, hf0, hf1, hf2, hf3]
  have hmk : ∀ u : Fin 4, (match u.val with
      | 0 => decide (({D.f 0, q} : Blk) ∈ E6 D.T D.N)
      | 1 => decide (({D.f 1, q} : Blk) ∈ E6 D.T D.N)
      | 2 => decide (({D.f 2, q} : Blk) ∈ E6 D.T D.N)
      | _ => decide (({D.f 3, q} : Blk) ∈ E6 D.T D.N)) =
      decide (({D.f u, q} : Blk) ∈ E6 D.T D.N) := fun u => by fin_cases u <;> rfl
  have hsC_eq : Nat.add (Nat.add (b2n (decide (({D.f 0, q} : Blk) ∈ E6 D.T D.N)))
      (b2n (decide (({D.f 1, q} : Blk) ∈ E6 D.T D.N))))
      (Nat.add (b2n (decide (({D.f 2, q} : Blk) ∈ E6 D.T D.N)))
      (b2n (decide (({D.f 3, q} : Blk) ∈ E6 D.T D.N)))) = D.sC q := by
    unfold C4Data.sC; rw [card_filter, Fin.sum_univ_four]
    simp only [b2n, nadd_eq, decide_eq_true_eq]; split_ifs <;> omega
  have hno_eb_of_6 : D.trigColAt v q = 6 → ∀ u : Fin 4, decide (D.ebFromV q v u) = false := fun h6 u => by
    rw [decide_eq_false_iff_not]; rintro ⟨huv, _, ⟨i, hiu, hvN⟩, _⟩
    have hiAct : i ∈ D.actCols v := by
      rw [D.hind] at huv; unfold C4Data.actCols
      fin_cases v <;> fin_cases u <;> simp_all [fin4Prev, fin4Next]
    have h5 := (D.trigColAt_lt_iff v q).mpr ⟨i, hvN, hiAct⟩; omega
  unfold forallTrigOpt at hall; dsimp only at hall
  by_cases hmv : ({D.f v, q} : Blk) ∈ E6 D.T D.N
  · have hmvb : (match v.val with
        | 0 => decide (({D.f 0, q} : Blk) ∈ E6 D.T D.N) | 1 => decide (({D.f 1, q} : Blk) ∈ E6 D.T D.N)
        | 2 => decide (({D.f 2, q} : Blk) ∈ E6 D.T D.N) | _ => decide (({D.f 3, q} : Blk) ∈ E6 D.T D.N)) = true := by
      rw [hmk v]; exact decide_eq_true hmv
    rw [if_pos hmvb] at hall
    have htr6 : D.trigColAt v q = 6 := by
      unfold C4Data.trigColAt; rw [dif_neg]; rintro ⟨i, hi, _⟩; exact D.not_E6_of_N hi hmv
    refine ⟨false, ?_, fun h => by cases h⟩
    rw [htr6, hno_eb_of_6 htr6 0, hno_eb_of_6 htr6 1, hno_eb_of_6 htr6 2, hno_eb_of_6 htr6 3]; exact hall
  · have hmvb : (match v.val with
        | 0 => decide (({D.f 0, q} : Blk) ∈ E6 D.T D.N) | 1 => decide (({D.f 1, q} : Blk) ∈ E6 D.T D.N)
        | 2 => decide (({D.f 2, q} : Blk) ∈ E6 D.T D.N) | _ => decide (({D.f 3, q} : Blk) ∈ E6 D.T D.N)) = false := by
      rw [hmk v]; exact decide_eq_false hmv
    rw [if_neg (by simp [hmvb])] at hall; simp only [Bool.and_eq_true] at hall
    by_cases htr : D.trigColAt v q ≤ 5
    · obtain ⟨i, hiN, hiAct⟩ := (D.trigColAt_lt_iff v q).mp htr
      have hti : D.trigColAt v q = i.val := (D.trigColAt_eq_iff v q i).mpr ⟨hiN, hiAct⟩
      have hci : checkTrigCol f0 f1 f2 f3
          (decide (({D.f 0, q} : Blk) ∈ E6 D.T D.N)) (decide (({D.f 1, q} : Blk) ∈ E6 D.T D.N))
          (decide (({D.f 2, q} : Blk) ∈ E6 D.T D.N)) (decide (({D.f 3, q} : Blk) ∈ E6 D.T D.N))
          v.val i.val p = true := by
        fin_cases i
        · exact hall.1.1.1.1.1.2
        · exact hall.1.1.1.1.2
        · exact hall.1.1.1.2
        · exact hall.1.1.2
        · exact hall.1.2
        · exact hall.2
      unfold checkTrigCol at hci; dsimp only at hci
      have hniFv : (F4get f0 f1 f2 f3 v.val).get i.val = false := by
        rw [hfg v, m6Of_get, decide_eq_false_iff_not]; exact (D.col_not_free_of_N hiN).1
      rw [if_neg (by simp [hniFv])] at hci
      have hivm_eq : (F4get f0 f1 f2 f3 (prev4 v.val)).get i.val = decide (i ∈ D.F (fin4Prev v)) := by
        rw [← fin4Prev_val, hfg (fin4Prev v), m6Of_get]
      have hivp_eq : (F4get f0 f1 f2 f3 (next4 v.val)).get i.val = decide (i ∈ D.F (fin4Next v)) := by
        rw [← fin4Next_val, hfg (fin4Next v), m6Of_get]
      have hor : ((F4get f0 f1 f2 f3 (prev4 v.val)).get i.val || (F4get f0 f1 f2 f3 (next4 v.val)).get i.val) = true := by
        rw [hivm_eq, hivp_eq, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact mem_union.mp hiAct
      rw [if_neg (by simp [hor])] at hci
      have hokU_all : ∀ u : Fin 4,
          (if !(match u.val with
                | 0 => decide (({D.f 0, q} : Blk) ∈ E6 D.T D.N) | 1 => decide (({D.f 1, q} : Blk) ∈ E6 D.T D.N)
                | 2 => decide (({D.f 2, q} : Blk) ∈ E6 D.T D.N) | _ => decide (({D.f 3, q} : Blk) ∈ E6 D.T D.N)) ||
              !((F4get f0 f1 f2 f3 u.val).get i.val) then true
           else (!((F4get f0 f1 f2 f3 (prev4 v.val)).get i.val) || Nat.beq u.val (prev4 v.val)) &&
                (!((F4get f0 f1 f2 f3 (next4 v.val)).get i.val) || Nat.beq u.val (next4 v.val))) = true := fun u => by
        rw [hmk u, hfg u, m6Of_get, hivm_eq, hivp_eq, ← fin4Prev_val, ← fin4Next_val]
        by_cases huq : ({D.f u, q} : Blk) ∈ E6 D.T D.N
        · by_cases hiu : i ∈ D.F u
          · simp only [decide_eq_true huq, decide_eq_true hiu, Bool.not_true, Bool.or_self,
              Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
              decide_eq_false_iff_not, Nat.beq_eq]
            refine ⟨?_, ?_⟩
            · by_cases hp : i ∈ D.F (fin4Prev v)
              · right; by_contra hne
                exact min_M4 D.hN D.hmin (D.f_dE _).ge (fun h => hne (congrArg Fin.val (D.hinj h)).symm)
                  (D.adj_prev v) (by rw [pair_comm]; exact huq) hp hiu hiN
              · exact Or.inl hp
            · by_cases hn : i ∈ D.F (fin4Next v)
              · right; by_contra hne
                exact min_M4 D.hN D.hmin (D.f_dE _).ge (fun h => hne (congrArg Fin.val (D.hinj h)).symm)
                  (D.adj_next v) (by rw [pair_comm]; exact huq) hn hiu hiN
              · exact Or.inl hn
          · simp [hiu]
        · simp [huq]
      have hok0 := hokU_all 0; have hok1 := hokU_all 1; have hok2 := hokU_all 2; have hok3 := hokU_all 3
      rw [show (0 : Fin 4).val = 0 from rfl] at hok0
      rw [show (1 : Fin 4).val = 1 from rfl] at hok1
      rw [show (2 : Fin 4).val = 2 from rfl] at hok2
      rw [show (3 : Fin 4).val = 3 from rfl] at hok3
      rw [if_neg (by rw [hok0, hok1, hok2, hok3]; decide)] at hci
      have hpvm : Nat.sub (F4get f0 f1 f2 f3 (prev4 v.val)).pop 1 = d D.T (D.f (fin4Prev v)) := by
        rw [← fin4Prev_val, hfg, m6Of_pop, nsub_eq]; have hfc := (D.b6_props (D.hfB (fin4Prev v))).2.2.1; change (D.F (fin4Prev v)).card = _ at hfc; omega
      have hpvp : Nat.sub (F4get f0 f1 f2 f3 (next4 v.val)).pop 1 = d D.T (D.f (fin4Next v)) := by
        rw [← fin4Next_val, hfg, m6Of_pop, nsub_eq]; have hfc := (D.b6_props (D.hfB (fin4Next v))).2.2.1; change (D.F (fin4Next v)).card = _ at hfc; omega
      have heb_eq : ∀ u : Fin 4,
          (((F4get f0 f1 f2 f3 (prev4 v.val)).get i.val && Nat.beq (Nat.sub (F4get f0 f1 f2 f3 (prev4 v.val)).pop 1) 1 &&
            Nat.beq (Nat.sub (Nat.add (Nat.add (b2n (decide (({D.f 0, q} : Blk) ∈ E6 D.T D.N)))
              (b2n (decide (({D.f 1, q} : Blk) ∈ E6 D.T D.N))))
              (Nat.add (b2n (decide (({D.f 2, q} : Blk) ∈ E6 D.T D.N)))
              (b2n (decide (({D.f 3, q} : Blk) ∈ E6 D.T D.N)))))
              (b2n (match prev4 v.val with
                | 0 => decide (({D.f 0, q} : Blk) ∈ E6 D.T D.N) | 1 => decide (({D.f 1, q} : Blk) ∈ E6 D.T D.N)
                | 2 => decide (({D.f 2, q} : Blk) ∈ E6 D.T D.N) | _ => decide (({D.f 3, q} : Blk) ∈ E6 D.T D.N)))) 0 &&
            Nat.beq (prev4 v.val) u.val) ||
           ((F4get f0 f1 f2 f3 (next4 v.val)).get i.val && Nat.beq (Nat.sub (F4get f0 f1 f2 f3 (next4 v.val)).pop 1) 1 &&
            Nat.beq (Nat.sub (Nat.add (Nat.add (b2n (decide (({D.f 0, q} : Blk) ∈ E6 D.T D.N)))
              (b2n (decide (({D.f 1, q} : Blk) ∈ E6 D.T D.N))))
              (Nat.add (b2n (decide (({D.f 2, q} : Blk) ∈ E6 D.T D.N)))
              (b2n (decide (({D.f 3, q} : Blk) ∈ E6 D.T D.N)))))
              (b2n (match next4 v.val with
                | 0 => decide (({D.f 0, q} : Blk) ∈ E6 D.T D.N) | 1 => decide (({D.f 1, q} : Blk) ∈ E6 D.T D.N)
                | 2 => decide (({D.f 2, q} : Blk) ∈ E6 D.T D.N) | _ => decide (({D.f 3, q} : Blk) ∈ E6 D.T D.N)))) 0 &&
            Nat.beq (next4 v.val) u.val)) = decide (D.ebFromV q v u) := fun u => by
        rw [hivm_eq, hivp_eq, hpvm, hpvp, hsC_eq, ← fin4Prev_val, ← fin4Next_val, hmk (fin4Prev v), hmk (fin4Next v)]
        rw [Bool.eq_iff_iff, decide_eq_true_iff]
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, C4Data.ebFromV]
        constructor
        · rintro (⟨⟨⟨hip, hu1⟩, hs0⟩, hpu⟩ | ⟨⟨⟨hin, hu1⟩, hs0⟩, hnu⟩)
          · have hue : fin4Prev v = u := Fin.ext hpu; subst hue
            exact ⟨D.adj_prev v, hu1, ⟨i, hip, hiN⟩, hs0⟩
          · have hue : fin4Next v = u := Fin.ext hnu; subst hue
            exact ⟨D.adj_next v, hu1, ⟨i, hin, hiN⟩, hs0⟩
        · rintro ⟨huv, hu1, ⟨j, hju, hjN⟩, hs0⟩
          have hji := D.N_unique_col hjN hiN; subst hji
          have hu_pn : u = fin4Prev v ∨ u = fin4Next v := by
            rw [D.hind] at huv; fin_cases v <;> fin_cases u <;> simp_all [fin4Prev, fin4Next]
          rcases hu_pn with rfl | rfl
          · exact Or.inl ⟨⟨⟨hju, hu1⟩, hs0⟩, rfl⟩
          · exact Or.inr ⟨⟨⟨hju, hu1⟩, hs0⟩, rfl⟩
      have he0 := heb_eq 0; have he1 := heb_eq 1; have he2 := heb_eq 2; have he3 := heb_eq 3
      rw [show (0 : Fin 4).val = 0 from rfl] at he0
      rw [show (1 : Fin 4).val = 1 from rfl] at he1
      rw [show (2 : Fin 4).val = 2 from rfl] at he2
      rw [show (3 : Fin 4).val = 3 from rfl] at he3
      rw [he0, he1, he2, he3] at hci
      refine ⟨_, by rwa [hti], fun hn2 hq5 => ?_⟩
      rw [hivm_eq, hivp_eq, hpvm, hpvp] at hn2
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at hn2
      rcases hn2 with ⟨hip, h2⟩ | ⟨hin, h2⟩
      · exact min_M3_B6_2 D.hN D.hmin D.hle6 (D.hfB (fin4Prev v)) (by omega) (D.adj_prev v) hip hiN hq5
      · exact min_M3_B6_2 D.hN D.hmin D.hle6 (D.hfB (fin4Next v)) (by omega) (D.adj_next v) hin hiN hq5
    · have htr6 : D.trigColAt v q = 6 := by
        unfold C4Data.trigColAt at htr ⊢; split_ifs at htr with h
        · have := (Classical.choose h).isLt; omega
        · rw [dif_neg h]
      refine ⟨false, ?_, fun h => by cases h⟩
      rw [htr6, hno_eb_of_6 htr6 0, hno_eb_of_6 htr6 1, hno_eb_of_6 htr6 2, hno_eb_of_6 htr6 3]
      exact hall.1.1.1.1.1.1

private lemma callP_eq {p : VType → Bool} {s0 s1 : M6} {m0 m1 m2 m3 : Bool} {t0 t1 t2 t3 : Nat}
    {fq tc : M6} {dT dn dR : Nat} {isB6 eb0 eb1 eb2 eb3 hasEb : Bool}
    (hdT : dT ≤ 6) (hdn : dn ≤ 6) (hdR : dR ≤ 6) :
    callP p s0 s1 m0 m1 m2 m3 t0 t1 t2 t3 fq tc dT dn dR isB6 eb0 eb1 eb2 eb3 hasEb =
    p ⟨m0,m1,m2,m3,t0,t1,t2,t3,fq,fq.or tc,dT,dn,dR,
       Nat.beq dR 0, Nat.ble 1 dR, Nat.ble 4 dR,
       Nat.ble 1 dR && fq.b4, Nat.ble 1 dR && fq.b5, (fq.or tc).b4, (fq.or tc).b5,
       Nat.ble 1 dR && s0.sub (fq.or tc), Nat.ble 1 dR && s1.sub (fq.or tc),
       fq.hit s0, fq.hit s1, Nat.ble 4 dR && fq.b4,
       isB6,eb0,eb1,eb2,eb3,hasEb⟩ := by
  unfold callP
  rw [fM6_eq, fM6_eq, fN7_eq hdT, fN7_eq hdn, fN7_eq hdR]
  simp only [fB_eq]

private lemma ite_false_eq_true_iff {b c : Bool} :
    (if (!b) = true then false else c) = true ↔ b = true ∧ c = true := by
  cases b <;> cases c <;> decide

set_option maxHeartbeats 1200000 in
private lemma C4Data.forallTypes_vtypeOf (D : C4Data) {f0 f1 f2 f3 s0 s1 : M6}
    (hf0 : m6Of (D.F 0) = f0) (hf1 : m6Of (D.F 1) = f1)
    (hf2 : m6Of (D.F 2) = f2) (hf3 : m6Of (D.F 3) = f3)
    {p : VType → Bool} (hall : forallTypes f0 f1 f2 f3 s0 s1 p = true)
    {q : Pt} : p (D.vtypeOf s0 s1 q) = true := by
  have hfg : ∀ u : Fin 4, F4get f0 f1 f2 f3 u.val = m6Of (D.F u) := fun u => by
    fin_cases u <;> simp [F4get, hf0, hf1, hf2, hf3]
  have hum : ∀ v : Fin 4, ((F4get f0 f1 f2 f3 v.val).or
      ((F4get f0 f1 f2 f3 (prev4 v.val)).or (F4get f0 f1 f2 f3 (next4 v.val)))).compl =
      m6Of (D.untrigCols v) := fun v => by
    rw [← fin4Prev_val, ← fin4Next_val, hfg, hfg, hfg, m6Of_or, m6Of_or, m6Of_compl]; rfl
  unfold forallTypes at hall; dsimp only at hall
  have h0 := forallBool_true hall (decide (({D.f 0, q} : Blk) ∈ E6 D.T D.N))
  have h1 := forallBool_true h0 (decide (({D.f 1, q} : Blk) ∈ E6 D.T D.N))
  have h2 := forallBool_true h1 (decide (({D.f 2, q} : Blk) ∈ E6 D.T D.N))
  have h3 := forallBool_true h2 (decide (({D.f 3, q} : Blk) ∈ E6 D.T D.N))
  obtain ⟨n20, ht0, hsp0⟩ := D.forallTrigOpt_vtypeOf hf0 hf1 hf2 hf3 0 h3
  obtain ⟨n21, ht1, hsp1⟩ := D.forallTrigOpt_vtypeOf hf0 hf1 hf2 hf3 1 ht0
  have htr_ne : ∀ u v : Fin 4, u ≠ v → D.trigColAt u q ≤ 5 → D.trigColAt v q ≠ D.trigColAt u q := by
    intro u v huv hu5 heq
    obtain ⟨i, hiN, hiAct⟩ := (D.trigColAt_lt_iff u q).mp hu5
    have hiu := (D.trigColAt_eq_iff u q i).mpr ⟨hiN, hiAct⟩
    obtain ⟨j, hjN, hjAct⟩ := (D.trigColAt_lt_iff v q).mp (by omega)
    have hjv := (D.trigColAt_eq_iff v q j).mpr ⟨hjN, hjAct⟩
    have hij : j = i := Fin.ext (by omega); subst hij
    exact huv (D.hinj (D.N_unique_nbr (by rw [pair_comm]; exact hiN) (by rw [pair_comm]; exact hjN)))
  rw [if_neg (by simp only [Bool.and_eq_true, not_and]; intro h5 heq; exact htr_ne 0 1 (by decide) (Nat.le_of_ble_eq_true h5) (Nat.eq_of_beq_eq_true heq))] at ht1
  obtain ⟨n22, ht2, hsp2⟩ := D.forallTrigOpt_vtypeOf hf0 hf1 hf2 hf3 2 ht1
  rw [if_neg (by simp only [Bool.and_eq_true, Bool.or_eq_true, not_and]; intro h5 h; rcases h with h | h; exact htr_ne 2 0 (by decide) (Nat.le_of_ble_eq_true h5) (Nat.eq_of_beq_eq_true h).symm; exact htr_ne 2 1 (by decide) (Nat.le_of_ble_eq_true h5) (Nat.eq_of_beq_eq_true h).symm)] at ht2
  obtain ⟨n23, ht3, hsp3⟩ := D.forallTrigOpt_vtypeOf hf0 hf1 hf2 hf3 3 ht2
  rw [if_neg (by simp only [Bool.and_eq_true, Bool.or_eq_true, not_and]; intro h5 h; rcases h with (h | h) | h; exact htr_ne 3 0 (by decide) (Nat.le_of_ble_eq_true h5) (Nat.eq_of_beq_eq_true h).symm; exact htr_ne 3 1 (by decide) (Nat.le_of_ble_eq_true h5) (Nat.eq_of_beq_eq_true h).symm; exact htr_ne 3 2 (by decide) (Nat.le_of_ble_eq_true h5) (Nat.eq_of_beq_eq_true h).symm)] at ht3
  have hsC_eq : Nat.add (Nat.add (b2n (decide (({D.f 0, q} : Blk) ∈ E6 D.T D.N)))
      (b2n (decide (({D.f 1, q} : Blk) ∈ E6 D.T D.N))))
      (Nat.add (b2n (decide (({D.f 2, q} : Blk) ∈ E6 D.T D.N)))
      (b2n (decide (({D.f 3, q} : Blk) ∈ E6 D.T D.N)))) = D.sC q := by
    unfold C4Data.sC; rw [card_filter, Fin.sum_univ_four]; simp only [b2n, nadd_eq, decide_eq_true_eq]; split_ifs <;> omega
  have htc_eq : (if Nat.ble (D.trigColAt 0 q) 5 then M6.zero.set (D.trigColAt 0 q) else M6.zero).or
      ((if Nat.ble (D.trigColAt 1 q) 5 then M6.zero.set (D.trigColAt 1 q) else M6.zero).or
      ((if Nat.ble (D.trigColAt 2 q) 5 then M6.zero.set (D.trigColAt 2 q) else M6.zero).or
       (if Nat.ble (D.trigColAt 3 q) 5 then M6.zero.set (D.trigColAt 3 q) else M6.zero))) =
      m6Of (D.trigColsOf q) := by
    have h1 (v : Fin 4) : (if Nat.ble (D.trigColAt v q) 5 then M6.zero.set (D.trigColAt v q) else M6.zero) =
        m6Of (univ.filter fun i : Fin 6 => ({D.f v, q} : Blk) ∈ D.N i ∧ i ∈ D.actCols v) := by
      by_cases h5 : Nat.ble (D.trigColAt v q) 5 = true
      · rw [if_pos h5]
        obtain ⟨i, hiN, hiAct⟩ := (D.trigColAt_lt_iff v q).mp (Nat.le_of_ble_eq_true h5)
        rw [(D.trigColAt_eq_iff v q i).mpr ⟨hiN, hiAct⟩, ← m6Of_zero, m6Of_set]
        congr 1; ext j; simp only [mem_insert, notMem_empty, or_false, mem_filter, mem_univ, true_and]
        exact ⟨by rintro rfl; exact ⟨hiN, hiAct⟩, fun ⟨hjN, _⟩ => D.N_unique_col hjN hiN⟩
      · rw [if_neg h5, ← m6Of_zero]; congr 1; ext j
        simp only [notMem_empty, mem_filter, mem_univ, true_and, false_iff]
        rintro ⟨hjN, hjAct⟩; exact h5 (Nat.ble_eq_true_of_le ((D.trigColAt_lt_iff v q).mpr ⟨j, hjN, hjAct⟩))
    rw [h1 0, h1 1, h1 2, h1 3, m6Of_or, m6Of_or, m6Of_or]
    congr 1; ext i; simp only [C4Data.trigColsOf, mem_union, mem_filter, mem_univ, true_and]
    exact ⟨fun h => by rcases h with h | h | h | h; exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩; exact ⟨3, h⟩,
           fun ⟨v, hv⟩ => by fin_cases v <;> simp_all⟩
  let ForbSet : Finset (Fin 6) :=
    (univ.filter fun u : Fin 4 => ({D.f u, q} : Blk) ∈ E6 D.T D.N ∨ D.trigColAt u q ≤ 5).biUnion D.F ∪
    D.trigColsOf q
  have hFq_sub : freeCols D.c D.N q ⊆ univ \ ForbSet := fun i hi => by
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    simp only [ForbSet, mem_union, mem_biUnion, mem_filter, mem_univ, true_and]
    rintro (⟨u, huE | huT, hiu⟩ | hitc)
    · exact disjoint_left.mp (min_M1 D.hN D.hmin huE) hiu hi
    · obtain ⟨j, hjN, hjAct⟩ := (D.trigColAt_lt_iff u q).mp huT
      rcases mem_union.mp hjAct with hjp | hjn
      · exact disjoint_left.mp (min_M2 D.hN D.hmin (D.adj_prev u) hjp hjN) hiu hi
      · exact disjoint_left.mp (min_M2 D.hN D.hmin (D.adj_next u) hjn hjN) hiu hi
    · obtain ⟨v, hvN, _⟩ := (mem_filter.mp hitc).2; exact (D.col_not_free_of_N hvN).2 hi
  have havail_eq :
      ((((if decide (({D.f 0, q} : Blk) ∈ E6 D.T D.N) then f0 else M6.zero).or
        ((if decide (({D.f 1, q} : Blk) ∈ E6 D.T D.N) then f1 else M6.zero).or
        ((if decide (({D.f 2, q} : Blk) ∈ E6 D.T D.N) then f2 else M6.zero).or
         (if decide (({D.f 3, q} : Blk) ∈ E6 D.T D.N) then f3 else M6.zero)))).or
       ((if Nat.ble (D.trigColAt 0 q) 5 then f0 else M6.zero).or
        ((if Nat.ble (D.trigColAt 1 q) 5 then f1 else M6.zero).or
        ((if Nat.ble (D.trigColAt 2 q) 5 then f2 else M6.zero).or
         (if Nat.ble (D.trigColAt 3 q) 5 then f3 else M6.zero))))).or
      (m6Of (D.trigColsOf q))).compl = m6Of (univ \ ForbSet) := by
    have hif (b : Bool) (A : Finset (Fin 6)) : (if b then m6Of A else M6.zero) = m6Of (if b then A else ∅) := by
      cases b <;> rfl
    rw [← hf0, ← hf1, ← hf2, ← hf3, hif, hif, hif, hif, hif, hif, hif, hif]
    simp only [m6Of_or, m6Of_compl]; congr 1; ext i
    simp only [mem_sdiff, mem_univ, true_and, ForbSet, mem_union, mem_biUnion, mem_filter]
    constructor
    · intro h hF; apply h
      rcases hF with ⟨u, huE | huT, hiu⟩ | hitc
      · left; left; fin_cases u
        · exact Or.inl (by have h' : ({D.f 0, q} : Blk) ∈ E6 D.T D.N := huE; rw [if_pos (decide_eq_true h')]; exact hiu)
        · exact Or.inr (Or.inl (by have h' : ({D.f 1, q} : Blk) ∈ E6 D.T D.N := huE; rw [if_pos (decide_eq_true h')]; exact hiu))
        · exact Or.inr (Or.inr (Or.inl (by have h' : ({D.f 2, q} : Blk) ∈ E6 D.T D.N := huE; rw [if_pos (decide_eq_true h')]; exact hiu)))
        · exact Or.inr (Or.inr (Or.inr (by have h' : ({D.f 3, q} : Blk) ∈ E6 D.T D.N := huE; rw [if_pos (decide_eq_true h')]; exact hiu)))
      · left; right; have hb := Nat.ble_eq_true_of_le huT; fin_cases u
        · exact Or.inl (by have h' : Nat.ble (D.trigColAt 0 q) 5 = true := hb; rw [if_pos h']; exact hiu)
        · exact Or.inr (Or.inl (by have h' : Nat.ble (D.trigColAt 1 q) 5 = true := hb; rw [if_pos h']; exact hiu))
        · exact Or.inr (Or.inr (Or.inl (by have h' : Nat.ble (D.trigColAt 2 q) 5 = true := hb; rw [if_pos h']; exact hiu)))
        · exact Or.inr (Or.inr (Or.inr (by have h' : Nat.ble (D.trigColAt 3 q) 5 = true := hb; rw [if_pos h']; exact hiu)))
      · exact Or.inr hitc
    · intro h hU; apply h
      rcases hU with ((hE | hT) | hitc)
      · left; rcases hE with h0 | h1 | h2 | h3
        · by_cases he : ({D.f 0, q} : Blk) ∈ E6 D.T D.N; exact ⟨0, Or.inl he, by simpa [he] using h0⟩; simp [he] at h0
        · by_cases he : ({D.f 1, q} : Blk) ∈ E6 D.T D.N; exact ⟨1, Or.inl he, by simpa [he] using h1⟩; simp [he] at h1
        · by_cases he : ({D.f 2, q} : Blk) ∈ E6 D.T D.N; exact ⟨2, Or.inl he, by simpa [he] using h2⟩; simp [he] at h2
        · by_cases he : ({D.f 3, q} : Blk) ∈ E6 D.T D.N; exact ⟨3, Or.inl he, by simpa [he] using h3⟩; simp [he] at h3
      · left; rcases hT with h0 | h1 | h2 | h3
        · by_cases he : Nat.ble (D.trigColAt 0 q) 5 = true; exact ⟨0, Or.inr (Nat.le_of_ble_eq_true he), by simpa [he] using h0⟩; simp [he] at h0
        · by_cases he : Nat.ble (D.trigColAt 1 q) 5 = true; exact ⟨1, Or.inr (Nat.le_of_ble_eq_true he), by simpa [he] using h1⟩; simp [he] at h1
        · by_cases he : Nat.ble (D.trigColAt 2 q) 5 = true; exact ⟨2, Or.inr (Nat.le_of_ble_eq_true he), by simpa [he] using h2⟩; simp [he] at h2
        · by_cases he : Nat.ble (D.trigColAt 3 q) 5 = true; exact ⟨3, Or.inr (Nat.le_of_ble_eq_true he), by simpa [he] using h3⟩; simp [he] at h3
      · exact Or.inr hitc
  let tcnt := Nat.add (Nat.add (b2n (Nat.ble (D.trigColAt 0 q) 5)) (b2n (Nat.ble (D.trigColAt 1 q) 5)))
                      (Nat.add (b2n (Nat.ble (D.trigColAt 2 q) 5)) (b2n (Nat.ble (D.trigColAt 3 q) 5)))
  have htcnt_le : tcnt ≤ degN D.N q := by
    have h1 : tcnt = (univ.filter fun v : Fin 4 => Nat.ble (D.trigColAt v q) 5 = true).card := by
      rw [card_filter, Fin.sum_univ_four]; simp only [tcnt, b2n, nadd_eq]; split_ifs <;> omega
    rw [h1, ← card_Nnbrs D.hN q, ← card_image_of_injective _ D.hinj]
    refine card_le_card fun r hr => ?_
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hr
    obtain ⟨i, hiN, _⟩ := (D.trigColAt_lt_iff v q).mp (Nat.le_of_ble_eq_true (mem_filter.mp hv).2)
    exact mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨i, mem_univ _, by rw [pair_comm]; exact hiN⟩⟩
  have htcnt_dE5 : 1 ≤ tcnt → 5 ≤ dE D.T D.N q := fun h1 => by
    have hex : ∃ v : Fin 4, D.trigColAt v q ≤ 5 := by
      by_contra! hnone
      have hb : ∀ v : Fin 4, Nat.ble (D.trigColAt v q) 5 = false := fun v =>
        Bool.eq_false_iff.mpr fun h => by have := Nat.le_of_ble_eq_true h; have := hnone v; omega
      simp [tcnt, hb 0, hb 1, hb 2, hb 3, b2n] at h1
    obtain ⟨v, hv⟩ := hex; obtain ⟨i, hiN, hiAct⟩ := (D.trigColAt_lt_iff v q).mp hv
    rcases mem_union.mp hiAct with hip | hin
    · exact min_M3_B6 D.hN D.hmin D.hle6 (D.hfB (fin4Prev v)) (D.adj_prev v) hip hiN
    · exact min_M3_B6 D.hN D.hmin D.hle6 (D.hfB (fin4Next v)) (D.adj_next v) hin hiN
  have hde := dE_eq D.hT D.hN q; have hfc := card_freeCols D.hc D.hN q
  have hlo := Packing.full D.hT q; have hhi := deg_le_five D.hT q
  have hle6 := D.hle6 q; have hsdr := D.dE_split q
  have hqB_iff : q ∈ B6 D.T D.N ↔ dE D.T D.N q = 6 := by simp [B6]
  have hdn_le : ∀ degN_v kun : Nat, degN_v ≤ 6 → nmin degN_v (Nat.add tcnt kun) ≤ 6 := fun degN_v kun h6 => by
    rw [nmin_eq]; exact le_trans (Nat.min_le_left _ _) h6
  -- Simplify ht3 using hum, hsC_eq, htc_eq, havail_eq!
  have hu0 := hum 0; have hu1 := hum 1; have hu2 := hum 2; have hu3 := hum 3
  rw [show (0 : Fin 4).val = 0 from rfl] at hu0
  rw [show (1 : Fin 4).val = 1 from rfl] at hu1
  rw [show (2 : Fin 4).val = 2 from rfl] at hu2
  rw [show (3 : Fin 4).val = 3 from rfl] at hu3
  simp only [hu0, hu1, hu2, hu3, hsC_eq, htc_eq, havail_eq] at ht3
  let u0 := !decide (({D.f 0, q} : Blk) ∈ E6 D.T D.N) && !Nat.ble (D.trigColAt 0 q) 5 && (m6Of (D.untrigCols 0)).nonZero
  let u1 := !decide (({D.f 1, q} : Blk) ∈ E6 D.T D.N) && !Nat.ble (D.trigColAt 1 q) 5 && (m6Of (D.untrigCols 1)).nonZero
  let u2 := !decide (({D.f 2, q} : Blk) ∈ E6 D.T D.N) && !Nat.ble (D.trigColAt 2 q) 5 && (m6Of (D.untrigCols 2)).nonZero
  let u3 := !decide (({D.f 3, q} : Blk) ∈ E6 D.T D.N) && !Nat.ble (D.trigColAt 3 q) 5 && (m6Of (D.untrigCols 3)).nonZero
  let uCols := (if u0 then m6Of (D.untrigCols 0) else M6.zero).or
               ((if u1 then m6Of (D.untrigCols 1) else M6.zero).or
               ((if u2 then m6Of (D.untrigCols 2) else M6.zero).or
                (if u3 then m6Of (D.untrigCols 3) else M6.zero)))
  let uCnt := Nat.add (Nat.add (b2n u0) (b2n u1)) (Nat.add (b2n u2) (b2n u3))
  -- Split ht3 into okB6 = true AND nonB6 = true!
  by_cases hqB : q ∈ B6 D.T D.N
  · obtain ⟨hq6, hq12, hqf, hqN⟩ := D.b6_props hqB
    have hnoAdj : ((decide (({D.f 0, q} : Blk) ∈ E6 D.T D.N) && decide (({D.f 1, q} : Blk) ∈ E6 D.T D.N)) ||
        (decide (({D.f 1, q} : Blk) ∈ E6 D.T D.N) && decide (({D.f 2, q} : Blk) ∈ E6 D.T D.N)) ||
        (decide (({D.f 2, q} : Blk) ∈ E6 D.T D.N) && decide (({D.f 3, q} : Blk) ∈ E6 D.T D.N)) ||
        (decide (({D.f 3, q} : Blk) ∈ E6 D.T D.N) && decide (({D.f 0, q} : Blk) ∈ E6 D.T D.N))) = false := by
      rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with (((⟨h0, h1⟩ | ⟨h1, h2⟩) | ⟨h2, h3⟩) | ⟨h3, h0⟩)
      · exact D.hno3 (D.f 0) (D.f 1) q (D.hfB 0) (D.hfB 1) hqB (by rw [pair_comm]; exact D.adj_next 0) h1 (by rw [pair_comm]; exact h0)
      · exact D.hno3 (D.f 1) (D.f 2) q (D.hfB 1) (D.hfB 2) hqB (by rw [pair_comm]; exact D.adj_next 1) h2 (by rw [pair_comm]; exact h1)
      · exact D.hno3 (D.f 2) (D.f 3) q (D.hfB 2) (D.hfB 3) hqB (by rw [pair_comm]; exact D.adj_next 2) h3 (by rw [pair_comm]; exact h2)
      · exact D.hno3 (D.f 3) (D.f 0) q (D.hfB 3) (D.hfB 0) hqB (by rw [pair_comm]; exact D.adj_next 3) h0 (by rw [pair_comm]; exact h3)
    rw [hnoAdj] at ht3; simp only [Bool.false_eq_true, ↓reduceIte] at ht3
    have hokB6 := Bool.and_eq_true _ _ |>.mp (ite_false_eq_true_iff.mp ht3).1
    have heb_f : ∀ u : Fin 4, D.ebMaskAt q u = false := fun u => by simp [C4Data.ebMaskAt, hq6]
    have huse : ∀ dt : Nat, d D.T q = dt → checkB6Core p s0 s1
        (decide (({D.f 0, q} : Blk) ∈ E6 D.T D.N)) (decide (({D.f 1, q} : Blk) ∈ E6 D.T D.N))
        (decide (({D.f 2, q} : Blk) ∈ E6 D.T D.N)) (decide (({D.f 3, q} : Blk) ∈ E6 D.T D.N))
        (D.trigColAt 0 q) (D.trigColAt 1 q) (D.trigColAt 2 q) (D.trigColAt 3 q)
        (m6Of (D.trigColsOf q)) (m6Of (univ \ ForbSet)) uCols (D.sC q) tcnt uCnt dt = true →
        p (D.vtypeOf s0 s1 q) = true := fun dt hdt hch => by
      unfold checkB6Core at hch
      have hdegN_eq : Nat.sub 5 (Nat.mul 2 dt) = degN D.N q := by change 5 - 2 * dt = _; omega
      have hfsz_eq : Nat.add 1 dt = (freeCols D.c D.N q).card := by change 1 + dt = _; omega
      have hdr_eq : Nat.sub 6 (D.sC q) = D.dR q := by change 6 - D.sC q = _; omega
      rw [hdegN_eq, if_pos (Nat.ble_eq_true_of_le htcnt_le), hfsz_eq] at hch
      have hsub := forallSubsets_true hch hFq_sub
      rw [callP_eq (by omega) (hdn_le _ _ (by omega)) (by change 6 - D.sC q ≤ 6; omega), hdr_eq] at hsub
      convert hsub using 2
      simp only [C4Data.vtypeOf, hdt, hqB, decide_true, heb_f 0, heb_f 1, heb_f 2, heb_f 3, Bool.or_self]; rfl
    rcases hq12 with hq1 | hq2
    · exact huse 1 hq1 hokB6.1
    · exact huse 2 hq2 hokB6.2
  · have hq5 : dE D.T D.N q ≤ 5 := by
      have : dE D.T D.N q ≠ 6 := fun h => hqB (hqB_iff.mpr h); omega
    have hc14 := (ite_false_eq_true_iff.mp ht3).2
    have huse_p : ∀ (de dt dn_v fsz : Nat),
        dE D.T D.N q = de → d D.T q = dt → degN D.N q = dn_v → (freeCols D.c D.N q).card = fsz →
        checkPairCore p s0 s1
          (decide (({D.f 0, q} : Blk) ∈ E6 D.T D.N)) (decide (({D.f 1, q} : Blk) ∈ E6 D.T D.N))
          (decide (({D.f 2, q} : Blk) ∈ E6 D.T D.N)) (decide (({D.f 3, q} : Blk) ∈ E6 D.T D.N))
          (D.trigColAt 0 q) (D.trigColAt 1 q) (D.trigColAt 2 q) (D.trigColAt 3 q)
          (m6Of (D.trigColsOf q)) (m6Of (univ \ ForbSet)) uCols (D.sC q) tcnt uCnt
          (if Nat.ble 1 tcnt then 5 else D.sC q) (n20 || n21 || n22 || n23)
          (decide (D.ebFromV q 0 0) || decide (D.ebFromV q 1 0) || decide (D.ebFromV q 2 0) || decide (D.ebFromV q 3 0))
          (decide (D.ebFromV q 0 1) || decide (D.ebFromV q 1 1) || decide (D.ebFromV q 2 1) || decide (D.ebFromV q 3 1))
          (decide (D.ebFromV q 0 2) || decide (D.ebFromV q 1 2) || decide (D.ebFromV q 2 2) || decide (D.ebFromV q 3 2))
          (decide (D.ebFromV q 0 3) || decide (D.ebFromV q 1 3) || decide (D.ebFromV q 2 3) || decide (D.ebFromV q 3 3))
          (((decide (D.ebFromV q 0 0) || decide (D.ebFromV q 1 0) || decide (D.ebFromV q 2 0) || decide (D.ebFromV q 3 0)) ||
            (decide (D.ebFromV q 0 1) || decide (D.ebFromV q 1 1) || decide (D.ebFromV q 2 1) || decide (D.ebFromV q 3 1)) ||
            (decide (D.ebFromV q 0 2) || decide (D.ebFromV q 1 2) || decide (D.ebFromV q 2 2) || decide (D.ebFromV q 3 2)) ||
            (decide (D.ebFromV q 0 3) || decide (D.ebFromV q 1 3) || decide (D.ebFromV q 2 3) || decide (D.ebFromV q 3 3))))
          de dt dn_v fsz = true →
        p (D.vtypeOf s0 s1 q) = true := fun de dt dn_v fsz hde_q hdt_q hdn_q hfsz_q hch => by
      unfold checkPairCore at hch
      have hlo_le : (if Nat.ble 1 tcnt then 5 else D.sC q) ≤ de := by
        split_ifs with ht1'
        · have := htcnt_dE5 (Nat.le_of_ble_eq_true ht1'); omega
        · omega
      rw [if_neg (by rw [Nat.ble_eq_true_of_le hlo_le, Nat.ble_eq_true_of_le (by omega : tcnt ≤ dn_v)]; decide)] at hch
      have hn2_f : (Nat.ble 1 tcnt && Nat.beq de 5 && (n20 || n21 || n22 || n23) && Nat.beq dt 1) = false := by
        rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
        rcases h with ⟨⟨⟨_, h5⟩, ((h | h) | h) | h⟩, h1⟩
        · have := hsp0 h (by omega); omega
        · have := hsp1 h (by omega); omega
        · have := hsp2 h (by omega); omega
        · have := hsp3 h (by omega); omega
      rw [if_neg (by rw [hn2_f]; decide), ← hfsz_q] at hch
      have hsub := forallSubsets_true hch hFq_sub
      have hdr_eq : Nat.sub de (D.sC q) = D.dR q := by change de - D.sC q = _; omega
      have heb_match : ∀ u : Fin 4,
          (Nat.ble 1 tcnt && Nat.beq de 5 && Nat.beq dt 1 &&
           (decide (D.ebFromV q 0 u) || decide (D.ebFromV q 1 u) || decide (D.ebFromV q 2 u) || decide (D.ebFromV q 3 u))) =
          D.ebMaskAt q u := fun u => by
        rw [Bool.eq_iff_iff, D.ebMaskAt_iff]
        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨⟨_, h5⟩, h1⟩, hor⟩
          refine ⟨by omega, by omega, ?_⟩
          rcases hor with ((h | h) | h) | h; exact Or.inl h; exact Or.inr (Or.inl h)
          exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))
        · rintro ⟨h5, h1, hor⟩
          have ht1_pos : 1 ≤ tcnt := by
            have hex : ∃ v : Fin 4, D.trigColAt v q ≤ 5 := by
              have hstep (v : Fin 4) (hv : D.ebFromV q v u) : D.trigColAt v q ≤ 5 := by
                obtain ⟨huv, _, ⟨i, hiu, hvN⟩, _⟩ := hv
                have hiAct : i ∈ D.actCols v := by
                  rw [D.hind] at huv; unfold C4Data.actCols
                  clear * - huv hiu; fin_cases v <;> fin_cases u <;> simp_all [fin4Prev, fin4Next]
                exact (D.trigColAt_lt_iff v q).mpr ⟨i, hvN, hiAct⟩
              rcases hor with h | h | h | h
              · exact ⟨0, hstep 0 h⟩
              · exact ⟨1, hstep 1 h⟩
              · exact ⟨2, hstep 2 h⟩
              · exact ⟨3, hstep 3 h⟩
            obtain ⟨v, hv⟩ := hex
            have hb := Nat.ble_eq_true_of_le hv
            fin_cases v
            · have hb' : Nat.ble (D.trigColAt 0 q) 5 = true := hb; simp [tcnt, hb', b2n, nadd_eq]; omega
            · have hb' : Nat.ble (D.trigColAt 1 q) 5 = true := hb; simp [tcnt, hb', b2n, nadd_eq]; omega
            · have hb' : Nat.ble (D.trigColAt 2 q) 5 = true := hb; simp [tcnt, hb', b2n, nadd_eq]; omega
            · have hb' : Nat.ble (D.trigColAt 3 q) 5 = true := hb; simp [tcnt, hb', b2n, nadd_eq]; omega
          refine ⟨⟨⟨Nat.ble_eq_true_of_le ht1_pos, by omega⟩, by omega⟩, ?_⟩
          rcases hor with h | h | h | h; exact Or.inl (Or.inl (Or.inl h)); exact Or.inl (Or.inl (Or.inr h))
          exact Or.inl (Or.inr h); exact Or.inr h
      have hhe_match :
          (Nat.ble 1 tcnt && Nat.beq de 5 && Nat.beq dt 1 &&
           ((decide (D.ebFromV q 0 0) || decide (D.ebFromV q 1 0) || decide (D.ebFromV q 2 0) || decide (D.ebFromV q 3 0)) ||
            (decide (D.ebFromV q 0 1) || decide (D.ebFromV q 1 1) || decide (D.ebFromV q 2 1) || decide (D.ebFromV q 3 1)) ||
            (decide (D.ebFromV q 0 2) || decide (D.ebFromV q 1 2) || decide (D.ebFromV q 2 2) || decide (D.ebFromV q 3 2)) ||
            (decide (D.ebFromV q 0 3) || decide (D.ebFromV q 1 3) || decide (D.ebFromV q 2 3) || decide (D.ebFromV q 3 3)))) =
          (D.ebMaskAt q 0 || D.ebMaskAt q 1 || D.ebMaskAt q 2 || D.ebMaskAt q 3) := by
        rw [← heb_match 0, ← heb_match 1, ← heb_match 2, ← heb_match 3]
        cases (Nat.ble 1 tcnt && Nat.beq de 5 && Nat.beq dt 1) <;> simp
      rw [callP_eq (by omega) (hdn_le _ _ (by omega)) (by change de - D.sC q ≤ 6; omega),
        hdn_q.symm, hdr_eq, heb_match 0, heb_match 1, heb_match 2, heb_match 3, hhe_match] at hsub
      convert hsub using 2
      simp only [C4Data.vtypeOf, hdt_q, hqB, decide_false]; rfl
    have ⟨hc13, hp14⟩ := Bool.and_eq_true _ _ |>.mp hc14
    have ⟨hc12, hp13⟩ := Bool.and_eq_true _ _ |>.mp hc13
    have ⟨hc11, hp12⟩ := Bool.and_eq_true _ _ |>.mp hc12
    have ⟨hc10, hp11⟩ := Bool.and_eq_true _ _ |>.mp hc11
    have ⟨hc9,  hp10⟩ := Bool.and_eq_true _ _ |>.mp hc10
    have ⟨hc8,  hp9⟩  := Bool.and_eq_true _ _ |>.mp hc9
    have ⟨hc7,  hp8⟩  := Bool.and_eq_true _ _ |>.mp hc8
    have ⟨hc6,  hp7⟩  := Bool.and_eq_true _ _ |>.mp hc7
    have ⟨hc5,  hp6⟩  := Bool.and_eq_true _ _ |>.mp hc6
    have ⟨hc4,  hp5⟩  := Bool.and_eq_true _ _ |>.mp hc5
    have ⟨hc3,  hp4⟩  := Bool.and_eq_true _ _ |>.mp hc4
    have ⟨hc2,  hp3⟩  := Bool.and_eq_true _ _ |>.mp hc3
    have ⟨hp1,  hp2⟩  := Bool.and_eq_true _ _ |>.mp hc2
    -- Dispatch on the exact (dE q, dT q) ∈ 14 valid pairs!
    have hde_vals : dE D.T D.N q = 0 ∨ dE D.T D.N q = 1 ∨ dE D.T D.N q = 2 ∨
                    dE D.T D.N q = 3 ∨ dE D.T D.N q = 4 ∨ dE D.T D.N q = 5 := by omega
    have hdt_vals : d D.T q = 1 ∨ d D.T q = 2 ∨ d D.T q = 3 ∨ d D.T q = 4 ∨ d D.T q = 5 := by omega
    rcases hde_vals with he | he | he | he | he | he <;> rcases hdt_vals with ht | ht | ht | ht | ht
    all_goals first | omega | (
      first
      | exact huse_p 5 1 4 1 he ht (by omega) (by omega) hp1
      | exact huse_p 5 2 2 2 he ht (by omega) (by omega) hp2
      | exact huse_p 5 3 0 3 he ht (by omega) (by omega) hp3
      | exact huse_p 4 1 5 0 he ht (by omega) (by omega) hp4
      | exact huse_p 4 2 3 1 he ht (by omega) (by omega) hp5
      | exact huse_p 4 3 1 2 he ht (by omega) (by omega) hp6
      | exact huse_p 3 2 4 0 he ht (by omega) (by omega) hp7
      | exact huse_p 3 3 2 1 he ht (by omega) (by omega) hp8
      | exact huse_p 3 4 0 2 he ht (by omega) (by omega) hp9
      | exact huse_p 2 3 3 0 he ht (by omega) (by omega) hp10
      | exact huse_p 2 4 1 1 he ht (by omega) (by omega) hp11
      | exact huse_p 1 4 2 0 he ht (by omega) (by omega) hp12
      | exact huse_p 1 5 0 1 he ht (by omega) (by omega) hp13
      | exact huse_p 0 5 1 0 he ht (by omega) (by omega) hp14)


/- Global quantities on R, keepBno, keepType, row_valid, and universal checkTree_unsat -/

private def C4Data.Zset (D : C4Data) : Finset Pt := D.Rset.filter fun q => D.dR q = 0
private def C4Data.Rpos (D : C4Data) : Finset Pt := D.Rset.filter fun q => 1 ≤ D.dR q
private def C4Data.HitP (D : C4Data) (S : M6) : Finset Pt :=
  D.Rset.filter fun q => 1 ≤ D.dR q ∧ (m6Of (freeCols D.c D.N q)).hit S = true
private def C4Data.CovP (D : C4Data) (S : M6) : Finset Pt :=
  D.Rset.filter fun q => 1 ≤ D.dR q ∧ S.sub ((m6Of (freeCols D.c D.N q)).or (m6Of (D.trigColsOf q))) = true
private def C4Data.H4set (D : C4Data) : Finset Pt := D.Rset.filter fun q => 4 ≤ D.dR q
private def C4Data.K4set (D : C4Data) : Finset Pt :=
  D.Rset.filter fun q => 4 ≤ D.dR q ∧ (4 : Fin 6) ∈ freeCols D.c D.N q

private lemma C4Data.card_Z_add_Rpos (D : C4Data) : D.Zset.card + D.Rpos.card = 8 := by
  have h1 : D.Zset.card + (D.Rset.filter fun q => ¬ D.dR q = 0).card = D.Rset.card :=
    card_filter_add_card_filter_not _
  have h2 : (D.Rset.filter fun q => ¬ D.dR q = 0) = D.Rpos := by ext q; simp [C4Data.Rpos]; omega
  rw [h2, D.card_Rset] at h1; exact h1

private lemma C4Data.dR_le_Rpos_sub (D : C4Data) {q : Pt} (hqR : q ∈ D.Rset) (A : Finset Pt)
    (hA : A ⊆ D.Rpos) (hno : ∀ r ∈ A, ({q, r} : Blk) ∉ E6 D.T D.N) :
    (q ∈ A → D.dR q + A.card ≤ D.Rpos.card) ∧ (q ∉ A → 1 ≤ D.dR q → D.dR q + 1 + A.card ≤ D.Rpos.card) := by
  have hsub_Rpos : (D.Rset.filter fun r => ({q, r} : Blk) ∈ E6 D.T D.N) ⊆ D.Rpos \ A := fun r hr => by
    obtain ⟨hrR, hqr⟩ := mem_filter.mp hr
    have hr1 : 1 ≤ D.dR r := card_pos.mpr ⟨q, mem_filter.mpr ⟨hqR, by rw [pair_comm]; exact hqr⟩⟩
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hrR, hr1⟩, fun hrA => hno r hrA hqr⟩
  have hno_self : ({q, q} : Blk) ∉ E6 D.T D.N := fun h => by
    have h2 := (mem_filter.mp (mem_sdiff.mp h).1).2
    rw [pair_eq_singleton, card_singleton] at h2; omega
  constructor
  · intro _
    have hc := card_le_card hsub_Rpos; rw [card_sdiff_of_subset hA] at hc
    change D.dR q ≤ _ at hc
    have hA_le := card_le_card hA; omega
  · intro hqnA hq1
    have hqP : q ∈ D.Rpos := mem_filter.mpr ⟨hqR, hq1⟩
    have hsub' : (D.Rset.filter fun r => ({q, r} : Blk) ∈ E6 D.T D.N) ⊆ (D.Rpos \ A).erase q := fun r hr =>
      mem_erase.mpr ⟨fun h => hno_self (h ▸ (mem_filter.mp hr).2), hsub_Rpos hr⟩
    have hc := card_le_card hsub'
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨hqP, hqnA⟩), card_sdiff_of_subset hA] at hc
    change D.dR q ≤ _ at hc
    have hA_le : A.card < D.Rpos.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA, fun heq => hqnA (heq ▸ hqP)⟩)
    omega

private lemma C4Data.keepBno_vtypeOf (D : C4Data) (s0 s1 : M6)
    (bR : Nat) (b0 b1 b2 b3 : Bool) (forb : M6)
    (hbR : bR = 2 ∨ bR = 0 ∨ bR = 1)
    (hbR0 : bR = 0 → ∀ r ∈ D.Rset, r ∉ B6 D.T D.N)
    (hbR1_m : bR = 1 → ∀ u : Fin 4, (match u with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3) = false →
      ∀ r ∈ D.Rset, r ∈ B6 D.T D.N → ({D.f u, r} : Blk) ∈ E6 D.T D.N)
    (hbR1_f : bR = 1 → ∀ i ∈ m6Set forb, ∃ u : Fin 4,
      (match u with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3) = false ∧ i ∈ D.F u)
    {q : Pt} (hqR : q ∈ D.Rset) :
    keepBno bR b0 b1 b2 b3 forb (D.vtypeOf s0 s1 q) = true := by
  unfold keepBno
  rcases hbR with rfl | rfl | rfl
  · rfl
  · change (!decide (q ∈ B6 D.T D.N) && !(D.ebMaskAt q 0 || D.ebMaskAt q 1 || D.ebMaskAt q 2 || D.ebMaskAt q 3)) = true
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨decide_eq_false (hbR0 rfl q hqR), ?_⟩
    rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true] at h
    rcases h with (((h | h) | h) | h)
    · obtain ⟨r, hrR, hrB, _⟩ := (D.eb_exists_b6_nbr h).2; exact hbR0 rfl r hrR hrB
    · obtain ⟨r, hrR, hrB, _⟩ := (D.eb_exists_b6_nbr h).2; exact hbR0 rfl r hrR hrB
    · obtain ⟨r, hrR, hrB, _⟩ := (D.eb_exists_b6_nbr h).2; exact hbR0 rfl r hrR hrB
    · obtain ⟨r, hrR, hrB, _⟩ := (D.eb_exists_b6_nbr h).2; exact hbR0 rfl r hrR hrB
  · change ((!decide (q ∈ B6 D.T D.N) || ((b0 || decide (({D.f 0, q} : Blk) ∈ E6 D.T D.N)) &&
        (b1 || decide (({D.f 1, q} : Blk) ∈ E6 D.T D.N)) &&
        (b2 || decide (({D.f 2, q} : Blk) ∈ E6 D.T D.N)) &&
        (b3 || decide (({D.f 3, q} : Blk) ∈ E6 D.T D.N)))) &&
      (!D.ebMaskAt q 0 || b0) && (!D.ebMaskAt q 1 || b1) && (!D.ebMaskAt q 2 || b2) && (!D.ebMaskAt q 3 || b3) &&
      (!(D.ebMaskAt q 0 || D.ebMaskAt q 1 || D.ebMaskAt q 2 || D.ebMaskAt q 3) ||
        Nat.ble (((m6Of (freeCols D.c D.N q)).or (m6Of (D.trigColsOf q))).or forb).pop 4)) = true
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    have hm_ok : ∀ u : Fin 4, (match u with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3) = true ∨
        (q ∈ B6 D.T D.N → ({D.f u, q} : Blk) ∈ E6 D.T D.N) := fun u => by
      cases hbu : (match u with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3)
      · exact Or.inr (fun hqB => hbR1_m rfl u hbu q hqR hqB)
      · exact Or.inl rfl
    have heb_ok : ∀ u : Fin 4, D.ebMaskAt q u = false ∨
        (match u with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3) = true := fun u => by
      by_cases he : D.ebMaskAt q u = true
      · right; by_contra hf; have hbf := Bool.eq_false_iff.mpr hf
        obtain ⟨r, hrR, hrB, hne⟩ := (D.eb_exists_b6_nbr he).1
        exact hne (hbR1_m rfl u hbf r hrR hrB)
      · exact Or.inl (Bool.eq_false_iff.mpr he)
    have hpop_ok : (D.ebMaskAt q 0 || D.ebMaskAt q 1 || D.ebMaskAt q 2 || D.ebMaskAt q 3) = false ∨
        Nat.ble (((m6Of (freeCols D.c D.N q)).or (m6Of (D.trigColsOf q))).or forb).pop 4 = true := by
      by_cases he : (D.ebMaskAt q 0 || D.ebMaskAt q 1 || D.ebMaskAt q 2 || D.ebMaskAt q 3) = true
      · right; apply Nat.ble_eq_true_of_le
        simp only [Bool.or_eq_true] at he
        have hex : ∃ r ∈ D.Rset, r ∈ B6 D.T D.N ∧ ({q, r} : Blk) ∈ E6 D.T D.N := by
          rcases he with ((h | h) | h) | h
          · exact (D.eb_exists_b6_nbr h).2
          · exact (D.eb_exists_b6_nbr h).2
          · exact (D.eb_exists_b6_nbr h).2
          · exact (D.eb_exists_b6_nbr h).2
        obtain ⟨r, hrR, hrB, hqr⟩ := hex
        have hdisj1 := D.no_edge_cov_hit hrR hqr
        have hdisj2 : Disjoint (freeCols D.c D.N r) (m6Set forb) := by
          rw [disjoint_left]; intro i hir hif
          obtain ⟨u, hbu, hiu⟩ := hbR1_f rfl i hif
          exact disjoint_left.mp (min_M1 D.hN D.hmin (hbR1_m rfl u hbu r hrR hrB)) hiu hir
        have hdisj := disjoint_union_right.mpr ⟨hdisj1, hdisj2⟩
        have h2 : 2 ≤ (freeCols D.c D.N r).card := by
          obtain ⟨_, h12, hfc, _⟩ := D.b6_props hrB; omega
        have hcard_u := card_union_of_disjoint hdisj
        have hle6 : (freeCols D.c D.N r ∪ ((freeCols D.c D.N q ∪ D.trigColsOf q) ∪ m6Set forb)).card ≤ 6 :=
          (card_le_univ _).trans (by simp)
        rw [m6Of_or, m6_or_m6Set, m6Of_pop]; omega
      · exact Or.inl (Bool.eq_false_iff.mpr he)
    refine ⟨⟨⟨⟨⟨?_, heb_ok 0⟩, heb_ok 1⟩, heb_ok 2⟩, heb_ok 3⟩, hpop_ok⟩
    by_cases hqB : q ∈ B6 D.T D.N
    · right
      have h0 := hm_ok 0; have h1 := hm_ok 1; have h2 := hm_ok 2; have h3 := hm_ok 3
      simp only [decide_eq_true_eq]
      exact ⟨⟨⟨h0.imp_right (· hqB), h1.imp_right (· hqB)⟩, h2.imp_right (· hqB)⟩, h3.imp_right (· hqB)⟩
    · exact Or.inl (decide_eq_false hqB)

private lemma C4Data.keepType_vtypeOf (D : C4Data) (s0 s1 : M6)
    {zlo zhi h4lo h4hi h5lo h5hi a0lo a0hi a1lo a1hi s4hi k4hi : Nat}
    (hz : zlo ≤ D.Zset.card ∧ D.Zset.card ≤ zhi)
    (hh4 : h4lo ≤ (D.HitP m16).card ∧ (D.HitP m16).card ≤ h4hi)
    (hh5 : h5lo ≤ (D.HitP m32).card ∧ (D.HitP m32).card ≤ h5hi)
    (ha0 : a0lo ≤ (D.CovP s0).card ∧ (D.CovP s0).card ≤ a0hi)
    (ha1 : a1lo ≤ (D.CovP s1).card ∧ (D.CovP s1).card ≤ a1hi)
    (hs4 : D.H4set.card ≤ s4hi) (hk4 : D.K4set.card ≤ k4hi)
    {q : Pt} (hqR : q ∈ D.Rset) :
    keepType (D.vtypeOf s0 s1 q) zlo zhi h4lo h4hi h5lo h5hi a0lo a0hi a1lo a1hi s4hi k4hi = true := by
  have hZR := D.card_Z_add_Rpos
  have hRpos_le : D.Rpos.card ≤ 8 - zlo := by omega
  have hno_cov_hit : ∀ (S : M6) (a b : Pt), b ∈ D.Rset →
      S.sub ((m6Of (freeCols D.c D.N a)).or (m6Of (D.trigColsOf a))) = true →
      (m6Of (freeCols D.c D.N b)).hit S = true → ({a, b} : Blk) ∉ E6 D.T D.N := fun S a b hbR hcov hhit hab => by
    rw [m6Of_or, m6_sub_iff] at hcov; rw [m6_hit_iff] at hhit
    obtain ⟨i, hi⟩ := hhit; obtain ⟨hib, hiS⟩ := mem_inter.mp hi
    exact disjoint_left.mp (D.no_edge_cov_hit hbR hab) hib (hcov hiS)
  have hm16_b4 : ∀ A : Finset (Fin 6), (m6Of A).hit m16 = (m6Of A).b4 := fun A => by
    simp [M6.hit, m16]
  have hm32_b5 : ∀ A : Finset (Fin 6), (m6Of A).hit m32 = (m6Of A).b5 := fun A => by
    simp [M6.hit, m32]
  have hm16_sub : ∀ A : Finset (Fin 6), m16.sub (m6Of A) = (m6Of A).b4 := fun A => by
    simp [M6.sub, m16]
  have hm32_sub : ∀ A : Finset (Fin 6), m32.sub (m6Of A) = (m6Of A).b5 := fun A => by
    simp [M6.sub, m32]
  unfold keepType; simp only [C4Data.vtypeOf, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', nadd_eq, nsub_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- dR = 0 ∨ dR + 1 ≤ 8 - zlo
    by_cases h0 : D.dR q = 0
    · exact Or.inl (Nat.beq_eq.mpr h0)
    · right; apply Nat.ble_eq_true_of_le
      have h1 := (D.dR_le_Rpos_sub hqR ∅ (empty_subset _) (fun _ h => by cases h)).2 (notMem_empty _) (by omega)
      simp at h1; omega
  · -- dR ≠ 0 ∨ 1 ≤ zhi
    by_cases h0 : D.dR q = 0
    · right; apply Nat.ble_eq_true_of_le
      have : 1 ≤ D.Zset.card := card_pos.mpr ⟨q, mem_filter.mpr ⟨hqR, h0⟩⟩; omega
    · exact Or.inl (Bool.eq_false_iff.mpr fun h => h0 (Nat.eq_of_beq_eq_true h))
  · -- h4p -> 1 ≤ h4hi ∧ dR + h4lo ≤ 8 - zlo
    by_cases hp : (Nat.ble 1 (D.dR q) && (m6Of (freeCols D.c D.N q)).b4) = true
    · right; simp only [Bool.and_eq_true] at hp
      have hq1 := Nat.le_of_ble_eq_true hp.1
      have hqH : q ∈ D.HitP m16 := mem_filter.mpr ⟨hqR, hq1, by rw [hm16_b4]; exact hp.2⟩
      have hpos : 1 ≤ (D.HitP m16).card := card_pos.mpr ⟨q, hqH⟩
      have hsub : D.HitP m16 ⊆ D.Rpos := fun r hr => mem_filter.mpr ⟨(mem_filter.mp hr).1, (mem_filter.mp hr).2.1⟩
      have hno : ∀ r ∈ D.HitP m16, ({q, r} : Blk) ∉ E6 D.T D.N := fun r hr hqr => by
        have hq4 : (4 : Fin 6) ∈ freeCols D.c D.N q := by
          have := hp.2; simp [m6Of] at this; exact this
        have hr4 : (4 : Fin 6) ∈ freeCols D.c D.N r := by
          have := (mem_filter.mp hr).2.2; rw [hm16_b4] at this; simp [m6Of] at this; exact this
        exact disjoint_left.mp (min_M1 D.hN D.hmin hqr) hq4 hr4
      have hle := (D.dR_le_Rpos_sub hqR (D.HitP m16) hsub hno).1 hqH
      exact ⟨Nat.ble_eq_true_of_le (by omega), Nat.ble_eq_true_of_le (by omega)⟩
    · exact Or.inl (Bool.eq_false_iff.mpr hp)
  · -- dR1 && c4 && !fq.b4 -> dR + 1 + h4lo ≤ 8 - zlo
    by_cases hp : (Nat.ble 1 (D.dR q) && ((m6Of (freeCols D.c D.N q)).or (m6Of (D.trigColsOf q))).b4 &&
        !(m6Of (freeCols D.c D.N q)).b4) = true
    · right; apply Nat.ble_eq_true_of_le
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
      have hq1 := Nat.le_of_ble_eq_true hp.1.1
      have hsub : D.HitP m16 ⊆ D.Rpos := fun r hr => mem_filter.mpr ⟨(mem_filter.mp hr).1, (mem_filter.mp hr).2.1⟩
      have hqn : q ∉ D.HitP m16 := fun h => by
        have := (mem_filter.mp h).2.2; rw [hm16_b4, hp.2] at this; cases this
      have hno : ∀ r ∈ D.HitP m16, ({q, r} : Blk) ∉ E6 D.T D.N := fun r hr =>
        hno_cov_hit m16 q r (mem_filter.mp hr).1 (by rw [m6Of_or, hm16_sub, ← m6Of_or]; exact hp.1.2) (mem_filter.mp hr).2.2
      have hle := (D.dR_le_Rpos_sub hqR (D.HitP m16) hsub hno).2 hqn hq1
      omega
    · exact Or.inl (Bool.eq_false_iff.mpr hp)
  · -- h5p -> 1 ≤ h5hi ∧ dR + h5lo ≤ 8 - zlo
    by_cases hp : (Nat.ble 1 (D.dR q) && (m6Of (freeCols D.c D.N q)).b5) = true
    · right; simp only [Bool.and_eq_true] at hp
      have hq1 := Nat.le_of_ble_eq_true hp.1
      have hqH : q ∈ D.HitP m32 := mem_filter.mpr ⟨hqR, hq1, by rw [hm32_b5]; exact hp.2⟩
      have hpos : 1 ≤ (D.HitP m32).card := card_pos.mpr ⟨q, hqH⟩
      have hsub : D.HitP m32 ⊆ D.Rpos := fun r hr => mem_filter.mpr ⟨(mem_filter.mp hr).1, (mem_filter.mp hr).2.1⟩
      have hno : ∀ r ∈ D.HitP m32, ({q, r} : Blk) ∉ E6 D.T D.N := fun r hr hqr => by
        have hq5 : (5 : Fin 6) ∈ freeCols D.c D.N q := by have := hp.2; simp [m6Of] at this; exact this
        have hr5 : (5 : Fin 6) ∈ freeCols D.c D.N r := by
          have := (mem_filter.mp hr).2.2; rw [hm32_b5] at this; simp [m6Of] at this; exact this
        exact disjoint_left.mp (min_M1 D.hN D.hmin hqr) hq5 hr5
      have hle := (D.dR_le_Rpos_sub hqR (D.HitP m32) hsub hno).1 hqH
      exact ⟨Nat.ble_eq_true_of_le (by omega), Nat.ble_eq_true_of_le (by omega)⟩
    · exact Or.inl (Bool.eq_false_iff.mpr hp)
  · -- dR1 && c5 && !fq.b5 -> dR + 1 + h5lo ≤ 8 - zlo
    by_cases hp : (Nat.ble 1 (D.dR q) && ((m6Of (freeCols D.c D.N q)).or (m6Of (D.trigColsOf q))).b5 &&
        !(m6Of (freeCols D.c D.N q)).b5) = true
    · right; apply Nat.ble_eq_true_of_le
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
      have hq1 := Nat.le_of_ble_eq_true hp.1.1
      have hsub : D.HitP m32 ⊆ D.Rpos := fun r hr => mem_filter.mpr ⟨(mem_filter.mp hr).1, (mem_filter.mp hr).2.1⟩
      have hqn : q ∉ D.HitP m32 := fun h => by
        have := (mem_filter.mp h).2.2; rw [hm32_b5, hp.2] at this; cases this
      have hno : ∀ r ∈ D.HitP m32, ({q, r} : Blk) ∉ E6 D.T D.N := fun r hr =>
        hno_cov_hit m32 q r (mem_filter.mp hr).1 (by rw [m6Of_or, hm32_sub, ← m6Of_or]; exact hp.1.2) (mem_filter.mp hr).2.2
      have hle := (D.dR_le_Rpos_sub hqR (D.HitP m32) hsub hno).2 hqn hq1
      omega
    · exact Or.inl (Bool.eq_false_iff.mpr hp)
  · -- a0p -> 1 ≤ a0hi
    by_cases hp : (Nat.ble 1 (D.dR q) && s0.sub ((m6Of (freeCols D.c D.N q)).or (m6Of (D.trigColsOf q)))) = true
    · right; apply Nat.ble_eq_true_of_le; simp only [Bool.and_eq_true] at hp
      have hpos : 1 ≤ (D.CovP s0).card := card_pos.mpr ⟨q, mem_filter.mpr ⟨hqR, Nat.le_of_ble_eq_true hp.1, hp.2⟩⟩
      omega
    · exact Or.inl (Bool.eq_false_iff.mpr hp)
  · -- dR1 && hitS0 -> dR + [not a0p] + a0lo ≤ 8 - zlo
    by_cases hp : (Nat.ble 1 (D.dR q) && (m6Of (freeCols D.c D.N q)).hit s0) = true
    · right; simp only [Bool.and_eq_true] at hp
      have hq1 := Nat.le_of_ble_eq_true hp.1
      have hsub : D.CovP s0 ⊆ D.Rpos := fun r hr => mem_filter.mpr ⟨(mem_filter.mp hr).1, (mem_filter.mp hr).2.1⟩
      have hno : ∀ r ∈ D.CovP s0, ({q, r} : Blk) ∉ E6 D.T D.N := fun r hr hqr =>
        hno_cov_hit s0 r q hqR (mem_filter.mp hr).2.2 hp.2 (by rw [pair_comm]; exact hqr)
      split_ifs with ha0p
      · apply Nat.ble_eq_true_of_le
        have hqC : q ∈ D.CovP s0 := mem_filter.mpr ⟨hqR, hq1, ha0p.2⟩
        have hle := (D.dR_le_Rpos_sub hqR (D.CovP s0) hsub hno).1 hqC; omega
      · apply Nat.ble_eq_true_of_le
        have hqnC : q ∉ D.CovP s0 := fun h => ha0p ⟨hp.1, (mem_filter.mp h).2.2⟩
        have hle := (D.dR_le_Rpos_sub hqR (D.CovP s0) hsub hno).2 hqnC hq1; omega
    · exact Or.inl (Bool.eq_false_iff.mpr hp)
  · -- a1p -> 1 ≤ a1hi
    by_cases hp : (Nat.ble 1 (D.dR q) && s1.sub ((m6Of (freeCols D.c D.N q)).or (m6Of (D.trigColsOf q)))) = true
    · right; apply Nat.ble_eq_true_of_le; simp only [Bool.and_eq_true] at hp
      have hpos : 1 ≤ (D.CovP s1).card := card_pos.mpr ⟨q, mem_filter.mpr ⟨hqR, Nat.le_of_ble_eq_true hp.1, hp.2⟩⟩
      omega
    · exact Or.inl (Bool.eq_false_iff.mpr hp)
  · -- dR1 && hitS1 -> dR + [not a1p] + a1lo ≤ 8 - zlo
    by_cases hp : (Nat.ble 1 (D.dR q) && (m6Of (freeCols D.c D.N q)).hit s1) = true
    · right; simp only [Bool.and_eq_true] at hp
      have hq1 := Nat.le_of_ble_eq_true hp.1
      have hsub : D.CovP s1 ⊆ D.Rpos := fun r hr => mem_filter.mpr ⟨(mem_filter.mp hr).1, (mem_filter.mp hr).2.1⟩
      have hno : ∀ r ∈ D.CovP s1, ({q, r} : Blk) ∉ E6 D.T D.N := fun r hr hqr =>
        hno_cov_hit s1 r q hqR (mem_filter.mp hr).2.2 hp.2 (by rw [pair_comm]; exact hqr)
      split_ifs with ha1p
      · apply Nat.ble_eq_true_of_le
        have hle := (D.dR_le_Rpos_sub hqR (D.CovP s1) hsub hno).1 (mem_filter.mpr ⟨hqR, hq1, ha1p.2⟩); omega
      · apply Nat.ble_eq_true_of_le
        have hqnC : q ∉ D.CovP s1 := fun h => ha1p ⟨hp.1, (mem_filter.mp h).2.2⟩
        have hle := (D.dR_le_Rpos_sub hqR (D.CovP s1) hsub hno).2 hqnC hq1; omega
    · exact Or.inl (Bool.eq_false_iff.mpr hp)
  · -- dR4 -> 1 ≤ s4hi
    by_cases hp : Nat.ble 4 (D.dR q) = true
    · right; apply Nat.ble_eq_true_of_le
      have hpos : 1 ≤ D.H4set.card := card_pos.mpr ⟨q, mem_filter.mpr ⟨hqR, Nat.le_of_ble_eq_true hp⟩⟩; omega
    · exact Or.inl (Bool.eq_false_iff.mpr hp)
  · -- k4p -> 1 ≤ k4hi
    by_cases hp : (Nat.ble 4 (D.dR q) && (m6Of (freeCols D.c D.N q)).b4) = true
    · right; apply Nat.ble_eq_true_of_le; simp only [Bool.and_eq_true] at hp
      have hq4 : (4 : Fin 6) ∈ freeCols D.c D.N q := by have := hp.2; simp [m6Of] at this; exact this
      have hpos : 1 ≤ D.K4set.card := card_pos.mpr ⟨q, mem_filter.mpr ⟨hqR, Nat.le_of_ble_eq_true hp.1, hq4⟩⟩; omega
    · exact Or.inl (Bool.eq_false_iff.mpr hp)

-- Sum of b2n (p q) over R equals (R.filter p).card:
private lemma sum_b2n_eq_card (R : Finset Pt) (p : Pt → Bool) :
    ∑ q ∈ R, b2n (p q) = (R.filter fun q => p q = true).card := by
  rw [card_filter]; refine sum_congr rfl fun q _ => ?_
  cases p q <;> rfl

-- Sum of (if p q then f q else 0) over R equals sum over R.filter p:
private lemma sum_ite_bool_eq_filter (R : Finset Pt) (p : Pt → Bool) (f : Pt → Nat) :
    ∑ q ∈ R, (if p q = true then f q else 0) = ∑ q ∈ R.filter (fun q => p q = true), f q := by
  rw [sum_filter]

set_option maxHeartbeats 1200000 in
private lemma C4Data.row_valid (D : C4Data) (s0 s1 : M6) (c : Ctx)
    (hneedDT : c.needDT + (d D.T (D.f 0) + d D.T (D.f 1) + d D.T (D.f 2) + d D.T (D.f 3)) = 24)
    (hrem : ∀ v : Fin 4, (D.Rset.filter fun q => ∃ i : Fin 6, ({D.f v, q} : Blk) ∈ D.N i).card = c.remAt v.val)
    (hnt : ∀ v : Fin 4, c.ntAt v.val ≤ (D.Rset.filter fun q => D.trigColAt v q ≤ 5).card)
    (hbR1 : c.bR = 1 → (∃ r ∈ D.Rset, r ∈ B6 D.T D.N) ∧
      ∀ u : Fin 4, c.bnoAt u.val = true → ∃ r ∈ D.Rset, r ∈ B6 D.T D.N ∧ ({D.f u, r} : Blk) ∉ E6 D.T D.N)
    (hz : c.zlo ≤ D.Zset.card ∧ D.Zset.card ≤ c.zhi)
    (hh4 : c.h4lo ≤ (D.HitP m16).card ∧ (D.HitP m16).card ≤ c.h4hi)
    (hh5 : c.h5lo ≤ (D.HitP m32).card ∧ (D.HitP m32).card ≤ c.h5hi)
    (ha0 : c.a0lo ≤ (D.CovP s0).card ∧ (D.CovP s0).card ≤ c.a0hi)
    (ha1 : c.a1lo ≤ (D.CovP s1).card ∧ (D.CovP s1).card ≤ c.a1hi)
    (hs4 : c.s4lo ≤ D.H4set.card ∧ D.H4set.card ≤ c.s4hi)
    (hk4 : c.k4lo ≤ D.K4set.card ∧ D.K4set.card ≤ c.k4hi)
    (tag : RowTag) (hok : tagOk c tag = true) :
    (∑ q ∈ D.Rset, rowLHS (D.vtypeOf s0 s1 q) tag) + rowCL c tag ≤
    (∑ q ∈ D.Rset, rowRHS (D.vtypeOf s0 s1 q) tag) + rowCR c tag := by
  have hm16_b4 : ∀ A : Finset (Fin 6), (m6Of A).hit m16 = (m6Of A).b4 := fun A => by simp [M6.hit, m16]
  have hm32_b5 : ∀ A : Finset (Fin 6), (m6Of A).hit m32 = (m6Of A).b5 := fun A => by simp [M6.hit, m32]
  have hm16_sub : ∀ A : Finset (Fin 6), m16.sub (m6Of A) = (m6Of A).b4 := fun A => by simp [M6.sub, m16]
  have hm32_sub : ∀ A : Finset (Fin 6), m32.sub (m6Of A) = (m6Of A).b5 := fun A => by simp [M6.sub, m32]
  have hno_cov_hit : ∀ (S : M6) (a b : Pt), b ∈ D.Rset →
      S.sub ((m6Of (freeCols D.c D.N a)).or (m6Of (D.trigColsOf a))) = true →
      (m6Of (freeCols D.c D.N b)).hit S = true → ({a, b} : Blk) ∉ E6 D.T D.N := fun S a b hbR hcov hhit hab => by
    rw [m6Of_or, m6_sub_iff] at hcov; rw [m6_hit_iff] at hhit
    obtain ⟨i, hi⟩ := hhit; exact disjoint_left.mp (D.no_edge_cov_hit hbR hab) (mem_inter.mp hi).1 (hcov (mem_inter.mp hi).2)
  have hZ_eq : (D.Rset.filter fun q => (D.vtypeOf s0 s1 q).dR0 = true) = D.Zset := by
    ext q; simp [C4Data.vtypeOf, C4Data.Zset]
  have hH4p_eq : (D.Rset.filter fun q => (D.vtypeOf s0 s1 q).h4p = true) = D.HitP m16 := by
    ext q; simp [C4Data.vtypeOf, C4Data.HitP, hm16_b4, Nat.ble_eq]
  have hH5p_eq : (D.Rset.filter fun q => (D.vtypeOf s0 s1 q).h5p = true) = D.HitP m32 := by
    ext q; simp [C4Data.vtypeOf, C4Data.HitP, hm32_b5, Nat.ble_eq]
  have hA0p_eq : (D.Rset.filter fun q => (D.vtypeOf s0 s1 q).a0p = true) = D.CovP s0 := by
    ext q; simp [C4Data.vtypeOf, C4Data.CovP, Nat.ble_eq]
  have hA1p_eq : (D.Rset.filter fun q => (D.vtypeOf s0 s1 q).a1p = true) = D.CovP s1 := by
    ext q; simp [C4Data.vtypeOf, C4Data.CovP, Nat.ble_eq]
  have hS4_eq : (D.Rset.filter fun q => (D.vtypeOf s0 s1 q).dR4 = true) = D.H4set := by
    ext q; simp [C4Data.vtypeOf, C4Data.H4set, Nat.ble_eq]
  have hK4_eq : (D.Rset.filter fun q => (D.vtypeOf s0 s1 q).k4p = true) = D.K4set := by
    ext q; simp [C4Data.vtypeOf, C4Data.K4set, m6Of, Nat.ble_eq]
  have hmask_eq : ∀ v : Nat, (D.Rset.filter fun q => (D.vtypeOf s0 s1 q).maskAt v = true).card = 4 := fun v => by
    match v with
    | 0 => convert D.f_degR 0 using 2; ext q; simp [C4Data.vtypeOf, VType.maskAt]
    | 1 => convert D.f_degR 1 using 2; ext q; simp [C4Data.vtypeOf, VType.maskAt]
    | 2 => convert D.f_degR 2 using 2; ext q; simp [C4Data.vtypeOf, VType.maskAt]
    | _ + 3 => convert D.f_degR 3 using 2; ext q; simp [C4Data.vtypeOf, VType.maskAt]
  cases tag with
  | sum1_le => simp only [rowLHS, rowRHS, rowCL, rowCR, sum_const, smul_eq_mul, mul_one, sum_const_zero, D.card_Rset]; omega
  | sum1_ge => simp only [rowLHS, rowRHS, rowCL, rowCR, sum_const, smul_eq_mul, mul_one, sum_const_zero, D.card_Rset]; omega
  | mask_le v => simp only [rowLHS, rowRHS, rowCL, rowCR, sum_const_zero, sum_b2n_eq_card, hmask_eq v]; omega
  | mask_ge v => simp only [rowLHS, rowRHS, rowCL, rowCR, sum_const_zero, sum_b2n_eq_card, hmask_eq v]; omega
  | z_le => simp only [rowLHS, rowRHS, rowCL, rowCR, sum_const_zero, sum_b2n_eq_card, hZ_eq]; omega
  | z_ge => simp only [rowLHS, rowRHS, rowCL, rowCR, sum_const_zero, sum_b2n_eq_card, hZ_eq]; omega
  | h4_le => simp only [rowLHS, rowRHS, rowCL, rowCR, sum_const_zero, sum_b2n_eq_card, hH4p_eq]; omega
  | h4_ge => simp only [rowLHS, rowRHS, rowCL, rowCR, sum_const_zero, sum_b2n_eq_card, hH4p_eq]; omega
  | h5_le => simp only [rowLHS, rowRHS, rowCL, rowCR, sum_const_zero, sum_b2n_eq_card, hH5p_eq]; omega
  | h5_ge => simp only [rowLHS, rowRHS, rowCL, rowCR, sum_const_zero, sum_b2n_eq_card, hH5p_eq]; omega
  | a0_le => simp only [rowLHS, rowRHS, rowCL, rowCR, sum_const_zero, sum_b2n_eq_card, hA0p_eq]; omega
  | a0_ge => simp only [rowLHS, rowRHS, rowCL, rowCR, sum_const_zero, sum_b2n_eq_card, hA0p_eq]; omega
  | a1_le => simp only [rowLHS, rowRHS, rowCL, rowCR, sum_const_zero, sum_b2n_eq_card, hA1p_eq]; omega
  | a1_ge => simp only [rowLHS, rowRHS, rowCL, rowCR, sum_const_zero, sum_b2n_eq_card, hA1p_eq]; omega
  | s4_le => simp only [rowLHS, rowRHS, rowCL, rowCR, sum_const_zero, sum_b2n_eq_card, hS4_eq]; omega
  | s4_ge => simp only [rowLHS, rowRHS, rowCL, rowCR, sum_const_zero, sum_b2n_eq_card, hS4_eq]; omega
  | k4_le => simp only [rowLHS, rowRHS, rowCL, rowCR, sum_const_zero, sum_b2n_eq_card, hK4_eq]; omega
  | k4_ge => simp only [rowLHS, rowRHS, rowCL, rowCR, sum_const_zero, sum_b2n_eq_card, hK4_eq]; omega
  | grH4 hi =>
    simp only [rowLHS, rowRHS, rowCL, rowCR, add_zero, sum_ite_bool_eq_filter, hH4p_eq]
    have hhi : (D.HitP m16).card ≤ hi := le_trans hh4.2 (Nat.le_of_ble_eq_true hok)
    have hle := D.sum_dR_le_sum_min (D.HitP m16) (D.Rset.filter fun r => (!(D.vtypeOf s0 s1 r).c4) = true)
      (filter_subset _ _) (filter_subset _ _)
      (fun q hq r hrR hqr => mem_filter.mpr ⟨hrR, by
        simp only [Bool.not_eq_true', Bool.eq_false_iff]
        intro hc4; exact hno_cov_hit m16 r q (mem_filter.mp hq).1
          (by rw [m6Of_or, hm16_sub, ← m6Of_or]; exact hc4) (mem_filter.mp hq).2.2 (by rw [pair_comm]; exact hqr)⟩) hhi
    exact hle
  | grH5 hi =>
    simp only [rowLHS, rowRHS, rowCL, rowCR, add_zero, sum_ite_bool_eq_filter, hH5p_eq]
    have hhi : (D.HitP m32).card ≤ hi := le_trans hh5.2 (Nat.le_of_ble_eq_true hok)
    have hle := D.sum_dR_le_sum_min (D.HitP m32) (D.Rset.filter fun r => (!(D.vtypeOf s0 s1 r).c5) = true)
      (filter_subset _ _) (filter_subset _ _)
      (fun q hq r hrR hqr => mem_filter.mpr ⟨hrR, by
        simp only [Bool.not_eq_true', Bool.eq_false_iff]
        intro hc5; exact hno_cov_hit m32 r q (mem_filter.mp hq).1
          (by rw [m6Of_or, hm32_sub, ← m6Of_or]; exact hc5) (mem_filter.mp hq).2.2 (by rw [pair_comm]; exact hqr)⟩) hhi
    exact hle
  | grA0 hi =>
    simp only [rowLHS, rowRHS, rowCL, rowCR, add_zero, sum_ite_bool_eq_filter, hA0p_eq]
    have hhi : (D.CovP s0).card ≤ hi := le_trans ha0.2 (Nat.le_of_ble_eq_true hok)
    exact D.sum_dR_le_sum_min (D.CovP s0) (D.Rset.filter fun r => (!(D.vtypeOf s0 s1 r).hitS0) = true)
      (filter_subset _ _) (filter_subset _ _)
      (fun q hq r hrR hqr => mem_filter.mpr ⟨hrR, by
        simp only [Bool.not_eq_true', Bool.eq_false_iff]
        intro hh; exact hno_cov_hit s0 q r hrR (mem_filter.mp hq).2.2 hh hqr⟩) hhi
  | grA1 hi =>
    simp only [rowLHS, rowRHS, rowCL, rowCR, add_zero, sum_ite_bool_eq_filter, hA1p_eq]
    have hhi : (D.CovP s1).card ≤ hi := le_trans ha1.2 (Nat.le_of_ble_eq_true hok)
    exact D.sum_dR_le_sum_min (D.CovP s1) (D.Rset.filter fun r => (!(D.vtypeOf s0 s1 r).hitS1) = true)
      (filter_subset _ _) (filter_subset _ _)
      (fun q hq r hrR hqr => mem_filter.mpr ⟨hrR, by
        simp only [Bool.not_eq_true', Bool.eq_false_iff]
        intro hh; exact hno_cov_hit s1 q r hrR (mem_filter.mp hq).2.2 hh hqr⟩) hhi
  | egS4 shi klo =>
    simp only [tagOk, Bool.and_eq_true] at hok
    have hshi : D.H4set.card ≤ shi := le_trans hs4.2 (Nat.le_of_ble_eq_true hok.1)
    have hklo : klo ≤ D.K4set.card := le_trans (Nat.le_of_ble_eq_true hok.2) hk4.1
    have hKH : D.K4set ⊆ D.H4set := fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.1⟩
    have hKind : ∀ u ∈ D.K4set, ∀ v ∈ D.K4set, ({u, v} : Blk) ∉ E6 D.T D.N := fun u hu v hv huv =>
      disjoint_left.mp (min_M1 D.hN D.hmin huv) (mem_filter.mp hu).2.2 (mem_filter.mp hv).2.2
    have heg := D.eg_s4_k4 D.H4set D.K4set (filter_subset _ _) hKH hKind hshi hklo
    simp only [rowLHS, rowRHS, rowCL, rowCR, add_zero]
    rw [sum_ite_bool_eq_filter, hS4_eq]
    have hR_eq : ∑ q ∈ D.Rset, (if (D.vtypeOf s0 s1 q).dR4 = true then 0 else Nat.min (D.vtypeOf s0 s1 q).dR shi) =
        ∑ r ∈ D.Rset \ D.H4set, Nat.min (D.dR r) shi := by
      have : ∀ q ∈ D.Rset, (if (D.vtypeOf s0 s1 q).dR4 = true then 0 else Nat.min (D.vtypeOf s0 s1 q).dR shi) =
          if q ∈ D.Rset \ D.H4set then Nat.min (D.dR q) shi else 0 := fun q hq => by
        simp only [C4Data.vtypeOf, C4Data.H4set, mem_sdiff, mem_filter, hq, true_and, Nat.ble_eq]
        split_ifs <;> omega
      rw [sum_congr rfl this, ← sum_filter]
      congr 1; ext q; simp
    rw [hR_eq]; exact heg
  | dT_ge =>
    simp only [rowLHS, rowRHS, rowCL, rowCR, sum_const_zero, zero_add, add_zero, C4Data.vtypeOf]
    have hsum := sum_dT_eq_three_card D.hT
    have hsp : ∑ v : Pt, d D.T v = (∑ v ∈ D.Cset, d D.T v) + ∑ q ∈ D.Rset, d D.T q := by
      rw [C4Data.Rset, add_comm, sum_sdiff (subset_univ _)]
    have hCsum : ∑ v ∈ D.Cset, d D.T v = d D.T (D.f 0) + d D.T (D.f 1) + d D.T (D.f 2) + d D.T (D.f 3) := by
      rw [C4Data.Cset, sum_image (fun a _ b _ h => D.hinj h), Fin.sum_univ_four]
    have h8 := D.h8; omega
  | dn_ge =>
    simp only [rowLHS, rowRHS, rowCL, rowCR, sum_const_zero, zero_add, add_zero]
    have hsum_rem : c.r0 + c.r1 + c.r2 + c.r3 =
        ∑ v : Fin 4, (D.Rset.filter fun q => ∃ i : Fin 6, ({D.f v, q} : Blk) ∈ D.N i).card := by
      rw [Fin.sum_univ_four, hrem 0, hrem 1, hrem 2, hrem 3]; simp [Ctx.remAt]
    rw [hsum_rem]
    calc ∑ v : Fin 4, (D.Rset.filter fun q => ∃ i : Fin 6, ({D.f v, q} : Blk) ∈ D.N i).card
        = ∑ v : Fin 4, ∑ q ∈ D.Rset, if ∃ i : Fin 6, ({D.f v, q} : Blk) ∈ D.N i then 1 else 0 :=
            sum_congr rfl fun _ _ => by rw [card_filter]
      _ = ∑ q ∈ D.Rset, ∑ v : Fin 4, if ∃ i : Fin 6, ({D.f v, q} : Blk) ∈ D.N i then 1 else 0 := sum_comm
      _ = ∑ q ∈ D.Rset, (univ.filter fun v : Fin 4 => ∃ i : Fin 6, ({D.f v, q} : Blk) ∈ D.N i).card :=
            sum_congr rfl fun _ _ => by rw [← card_filter]
      _ ≤ ∑ q ∈ D.Rset, (D.vtypeOf s0 s1 q).dn := sum_le_sum fun _ _ => D.degN_C_le_dn s0 s1
  | bR1 =>
    simp only [rowLHS, rowRHS, rowCL, rowCR, sum_const_zero, zero_add, add_zero, sum_b2n_eq_card]
    obtain ⟨r, hrR, hrB⟩ := (hbR1 (Nat.eq_of_beq_eq_true hok)).1
    exact card_pos.mpr ⟨r, mem_filter.mpr ⟨hrR, by simp [C4Data.vtypeOf, hrB]⟩⟩
  | bno u =>
    simp only [tagOk, Bool.and_eq_true] at hok
    simp only [rowLHS, rowRHS, rowCL, rowCR, sum_const_zero, zero_add, add_zero, sum_b2n_eq_card]
    have huse (uf : Fin 4) (hbu : c.bnoAt uf.val = true) :
        1 ≤ (D.Rset.filter fun q => ((D.vtypeOf s0 s1 q).isB6 && !(D.vtypeOf s0 s1 q).maskAt uf.val) = true).card := by
      obtain ⟨r, hrR, hrB, hne⟩ := (hbR1 (Nat.eq_of_beq_eq_true hok.1)).2 uf hbu
      refine card_pos.mpr ⟨r, mem_filter.mpr ⟨hrR, ?_⟩⟩
      fin_cases uf <;> simpa [C4Data.vtypeOf, VType.maskAt, hrB] using hne
    match u with
    | 0 => exact huse 0 hok.2
    | 1 => exact huse 1 hok.2
    | 2 => exact huse 2 hok.2
    | _ + 3 => exact huse 3 hok.2
  | tr_ge v =>
    simp only [rowLHS, rowRHS, rowCL, rowCR, sum_const_zero, zero_add, add_zero, sum_b2n_eq_card]
    have huse (vf : Fin 4) : c.ntAt vf.val ≤ (D.Rset.filter fun q => Nat.ble ((D.vtypeOf s0 s1 q).trAt vf.val) 5 = true).card := by
      have h := hnt vf; convert h using 2; ext q; fin_cases vf <;> simp [C4Data.vtypeOf, VType.trAt, Nat.ble_eq]
    match v with | 0 => exact huse 0 | 1 => exact huse 1 | 2 => exact huse 2 | _ + 3 => exact huse 3
  | tr_le v =>
    simp only [rowLHS, rowRHS, rowCL, rowCR, sum_const_zero, add_zero, zero_add, sum_b2n_eq_card]
    have huse (vf : Fin 4) : (D.Rset.filter fun q => Nat.ble ((D.vtypeOf s0 s1 q).trAt vf.val) 5 = true).card ≤ c.remAt vf.val := by
      rw [← hrem vf]; refine card_le_card fun q hq => ?_
      obtain ⟨hqR, hb⟩ := mem_filter.mp hq
      have h5 : D.trigColAt vf q ≤ 5 := by fin_cases vf <;> exact Nat.le_of_ble_eq_true hb
      obtain ⟨i, hiN, _⟩ := (D.trigColAt_lt_iff vf q).mp h5
      exact mem_filter.mpr ⟨hqR, i, hiN⟩
    match v with | 0 => exact huse 0 | 1 => exact huse 1 | 2 => exact huse 2 | _ + 3 => exact huse 3
  | mcap v i =>
    simp only [tagOk] at hok
    simp only [rowLHS, rowRHS, rowCL, rowCR, sum_const_zero, add_zero, zero_add, sum_b2n_eq_card]
    let fi : Fin 6 := ⟨i, Nat.lt_succ_of_le (Nat.le_of_ble_eq_true hok)⟩
    have huse (vf : Fin 4) : (D.Rset.filter fun q => Nat.beq ((D.vtypeOf s0 s1 q).trAt vf.val) i = true).card ≤ 1 := by
      rw [Finset.card_le_one]; intro a ha b hb
      have ha' : D.trigColAt vf a = fi.val := by
        have := Nat.eq_of_beq_eq_true (mem_filter.mp ha).2; fin_cases vf <;> exact this
      have hb' : D.trigColAt vf b = fi.val := by
        have := Nat.eq_of_beq_eq_true (mem_filter.mp hb).2; fin_cases vf <;> exact this
      exact D.N_unique_nbr ((D.trigColAt_eq_iff vf a fi).mp ha').1 ((D.trigColAt_eq_iff vf b fi).mp hb').1
    match v with | 0 => exact huse 0 | 1 => exact huse 1 | 2 => exact huse 2 | _ + 3 => exact huse 3
  | ch1 S =>
    simp only [rowLHS, rowRHS, rowCL, rowCR, add_zero, sum_ite_bool_eq_filter]
    exact D.sum_dR_le_sum
      (D.Rset.filter fun q => S.sub (D.vtypeOf s0 s1 q).ftc = true)
      (D.Rset.filter fun r => (!((D.vtypeOf s0 s1 r).fq.hit S)) = true)
      (filter_subset _ _) (filter_subset _ _)
      (fun q hq r hrR hqr => mem_filter.mpr ⟨hrR, by
        simp only [Bool.not_eq_true', Bool.eq_false_iff]
        intro hh; exact hno_cov_hit S q r hrR (mem_filter.mp hq).2 hh hqr⟩)
  | ch2 S =>
    simp only [rowLHS, rowRHS, rowCL, rowCR, add_zero, sum_ite_bool_eq_filter]
    exact D.sum_dR_le_sum
      (D.Rset.filter fun q => (D.vtypeOf s0 s1 q).fq.hit S = true)
      (D.Rset.filter fun r => (!(S.sub (D.vtypeOf s0 s1 r).ftc)) = true)
      (filter_subset _ _) (filter_subset _ _)
      (fun q hq r hrR hqr => mem_filter.mpr ⟨hrR, by
        simp only [Bool.not_eq_true', Bool.eq_false_iff]
        intro hc; exact hno_cov_hit S r q (mem_filter.mp hq).1 hc (mem_filter.mp hq).2 (by rw [pair_comm]; exact hqr)⟩)
  | eb S =>
    simp only [rowLHS, rowRHS, rowCL, rowCR, add_zero, sum_b2n_eq_card, sum_ite_bool_eq_filter]
    have h := D.eb_need_le S
    convert h using 2
    · ext q; simp [C4Data.vtypeOf, m6Of_or]
    · ext r; simp [C4Data.vtypeOf]
    · rfl


private lemma C4Data.checkTree_unsat (D : C4Data) (s0 s1 : M6) :
    ∀ (tree : CertTree) (c : Ctx),
    checkConstsTree c tree = true →
    (∀ q ∈ D.Rset, checkTreeAtType (D.vtypeOf s0 s1 q) c.symA c.symH
      c.zlo c.zhi c.h4lo c.h4hi c.h5lo c.h5hi c.a0lo c.a0hi c.a1lo c.a1hi c.s4hi c.k4hi tree = true) →
    c.needDT + (d D.T (D.f 0) + d D.T (D.f 1) + d D.T (D.f 2) + d D.T (D.f 3)) = 24 →
    (∀ v : Fin 4, (D.Rset.filter fun q => ∃ i : Fin 6, ({D.f v, q} : Blk) ∈ D.N i).card = c.remAt v.val) →
    (∀ v : Fin 4, c.ntAt v.val ≤ (D.Rset.filter fun q => D.trigColAt v q ≤ 5).card) →
    (c.bR = 1 → (∃ r ∈ D.Rset, r ∈ B6 D.T D.N) ∧
      ∀ u : Fin 4, c.bnoAt u.val = true → ∃ r ∈ D.Rset, r ∈ B6 D.T D.N ∧ ({D.f u, r} : Blk) ∉ E6 D.T D.N) →
    (c.symH = true → (D.HitP m32).card ≤ (D.HitP m16).card) →
    (c.symA = true → (D.CovP s1).card ≤ (D.CovP s0).card) →
    (c.zlo ≤ D.Zset.card ∧ D.Zset.card ≤ c.zhi) →
    (c.h4lo ≤ (D.HitP m16).card ∧ (D.HitP m16).card ≤ c.h4hi) →
    (c.h5lo ≤ (D.HitP m32).card ∧ (D.HitP m32).card ≤ c.h5hi) →
    (c.a0lo ≤ (D.CovP s0).card ∧ (D.CovP s0).card ≤ c.a0hi) →
    (c.a1lo ≤ (D.CovP s1).card ∧ (D.CovP s1).card ≤ c.a1hi) →
    (c.s4lo ≤ D.H4set.card ∧ D.H4set.card ≤ c.s4hi) →
    (c.k4lo ≤ D.K4set.card ∧ D.K4set.card ≤ c.k4hi) →
    False
  | .contraH5, c, hcc, _, _, _, _, _, hsymH, _, _, hh4, hh5, _, _, _, _ => by
    simp only [checkConstsTree, Bool.and_eq_true] at hcc
    have hle := hsymH hcc.1
    have hgt := Nat.le_of_ble_eq_true hcc.2; rw [nadd_eq] at hgt
    omega
  | .leaf terms, c, hcc, hpt_tree, hneedDT, hrem, hnt, hbR1, _, _, hz, hh4, hh5, ha0, ha1, hs4, hk4 => by
    refine farkas_unsat (R := D.Rset) (vt := D.vtypeOf s0 s1) (c := c) (terms := terms) hcc ?_ ?_
    · intro q hqR
      have hkt := D.keepType_vtypeOf s0 s1 hz hh4 hh5 ha0 ha1 hs4.2 hk4.2 hqR
      have hq := hpt_tree q hqR
      simp only [checkTreeAtType, hkt, ↓reduceIte] at hq; exact hq
    · exact D.row_valid s0 s1 c hneedDT hrem hnt hbR1 hz hh4 hh5 ha0 ha1 hs4 hk4
  | .split sv mid l r, c, hcc, hpt_tree, hneedDT, hrem, hnt, hbR1, hsymH, hsymA, hz, hh4, hh5, ha0, ha1, hs4, hk4 => by
    have hZR := D.card_Z_add_Rpos
    have hRpos_le : D.Rpos.card ≤ 8 - c.zlo := by omega
    have hH4_le_Rpos : (D.HitP m16).card ≤ D.Rpos.card := card_le_card fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.1⟩
    have hH5_le_Rpos : (D.HitP m32).card ≤ D.Rpos.card := card_le_card fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.1⟩
    have hA0_le_Rpos : (D.CovP s0).card ≤ D.Rpos.card := card_le_card fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.1⟩
    have hA1_le_Rpos : (D.CovP s1).card ≤ D.Rpos.card := card_le_card fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.1⟩
    have hS4_le_Rpos : D.H4set.card ≤ D.Rpos.card := card_le_card fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, by have := (mem_filter.mp hq).2; omega⟩
    have hK4_le_S4 : D.K4set.card ≤ D.H4set.card := card_le_card fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.1⟩
    have hK4_le_H4 : D.K4set.card ≤ (D.HitP m16).card := card_le_card fun q hq => by
      obtain ⟨hqR, hq4, h4f⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hqR, by omega, by simp [M6.hit, m16, m6Of, h4f]⟩
    have hK4_le_Rpos : D.K4set.card ≤ D.Rpos.card := le_trans hK4_le_S4 hS4_le_Rpos
    have hpt_raw : ∀ q ∈ D.Rset,
        (checkTreeAtType (D.vtypeOf s0 s1 q) c.symA c.symH c.zlo c.zhi c.h4lo c.h4hi c.h5lo c.h5hi c.a0lo c.a0hi c.a1lo c.a1hi c.s4hi c.k4hi (.split sv mid l r) = true ∧
         keepType (D.vtypeOf s0 s1 q) c.zlo c.zhi c.h4lo c.h4hi c.h5lo c.h5hi c.a0lo c.a0hi c.a1lo c.a1hi c.s4hi c.k4hi = true) :=
      fun q hqR => ⟨hpt_tree q hqR, D.keepType_vtypeOf s0 s1 hz hh4 hh5 ha0 ha1 hs4.2 hk4.2 hqR⟩
    cases sv with
    | z =>
      have hpt_step : ∀ q ∈ D.Rset,
          checkTreeAtType (D.vtypeOf s0 s1 q) c.symA c.symH c.zlo mid c.h4lo c.h4hi c.h5lo c.h5hi c.a0lo c.a0hi c.a1lo c.a1hi c.s4hi c.k4hi l = true ∧
          checkTreeAtType (D.vtypeOf s0 s1 q) c.symA c.symH (Nat.add mid 1) c.zhi c.h4lo c.h4hi c.h5lo c.h5hi c.a0lo c.a0hi c.a1lo c.a1hi c.s4hi c.k4hi r = true := fun q hq => by
        obtain ⟨h1, h2⟩ := hpt_raw q hq; simpa [checkTreeAtType, h2] using h1
      simp only [checkConstsTree, Bool.and_eq_true] at hcc
      by_cases hle : D.Zset.card ≤ mid
      · exact D.checkTree_unsat s0 s1 l {c with zhi := mid} hcc.1 (fun q hq => (hpt_step q hq).1) hneedDT hrem hnt hbR1 hsymH hsymA ⟨hz.1, hle⟩ hh4 hh5 ha0 ha1 hs4 hk4
      · exact D.checkTree_unsat s0 s1 r {c with zlo := Nat.add mid 1} hcc.2 (fun q hq => (hpt_step q hq).2) hneedDT hrem hnt hbR1 hsymH hsymA ⟨by dsimp only; rw [nadd_eq]; omega, hz.2⟩ hh4 hh5 ha0 ha1 hs4 hk4
    | h4 =>
      have hpt_step : ∀ q ∈ D.Rset,
          checkTreeAtType (D.vtypeOf s0 s1 q) c.symA c.symH c.zlo c.zhi c.h4lo mid c.h5lo c.h5hi c.a0lo c.a0hi c.a1lo c.a1hi c.s4hi c.k4hi l = true ∧
          checkTreeAtType (D.vtypeOf s0 s1 q) c.symA c.symH c.zlo c.zhi (Nat.add mid 1) (nmin c.h4hi (Nat.sub 8 c.zlo)) c.h5lo c.h5hi c.a0lo c.a0hi c.a1lo c.a1hi c.s4hi c.k4hi r = true := fun q hq => by
        obtain ⟨h1, h2⟩ := hpt_raw q hq; simpa [checkTreeAtType, h2] using h1
      simp only [checkConstsTree, Bool.and_eq_true] at hcc
      by_cases hle : (D.HitP m16).card ≤ mid
      · exact D.checkTree_unsat s0 s1 l {c with h4hi := mid} hcc.1 (fun q hq => (hpt_step q hq).1) hneedDT hrem hnt hbR1 hsymH hsymA hz ⟨hh4.1, hle⟩ hh5 ha0 ha1 hs4 hk4
      · exact D.checkTree_unsat s0 s1 r {c with h4lo := Nat.add mid 1, h4hi := nmin c.h4hi (Nat.sub 8 c.zlo)} hcc.2 (fun q hq => (hpt_step q hq).2) hneedDT hrem hnt hbR1 hsymH hsymA hz ⟨by dsimp only; rw [nadd_eq]; omega, by dsimp only; rw [nmin_eq, nsub_eq]; exact le_min hh4.2 (by omega)⟩ hh5 ha0 ha1 hs4 hk4
    | h5 =>
      have hpt_step : ∀ q ∈ D.Rset,
          checkTreeAtType (D.vtypeOf s0 s1 q) c.symA c.symH c.zlo c.zhi c.h4lo c.h4hi c.h5lo mid c.a0lo c.a0hi c.a1lo c.a1hi c.s4hi c.k4hi l = true ∧
          checkTreeAtType (D.vtypeOf s0 s1 q) c.symA c.symH c.zlo c.zhi c.h4lo c.h4hi (Nat.add mid 1) (nmin c.h5hi (nmin (Nat.sub 8 c.zlo) (if c.symH then c.h4hi else 8))) c.a0lo c.a0hi c.a1lo c.a1hi c.s4hi c.k4hi r = true := fun q hq => by
        obtain ⟨h1, h2⟩ := hpt_raw q hq; simpa [checkTreeAtType, h2] using h1
      simp only [checkConstsTree, Bool.and_eq_true] at hcc
      by_cases hle : (D.HitP m32).card ≤ mid
      · exact D.checkTree_unsat s0 s1 l {c with h5hi := mid} hcc.1 (fun q hq => (hpt_step q hq).1) hneedDT hrem hnt hbR1 hsymH hsymA hz hh4 ⟨hh5.1, hle⟩ ha0 ha1 hs4 hk4
      · have hhi5 : (D.HitP m32).card ≤ nmin c.h5hi (nmin (Nat.sub 8 c.zlo) (if c.symH then c.h4hi else 8)) := by
          rw [nmin_eq, nmin_eq, nsub_eq]; refine le_min hh5.2 (le_min (by omega) ?_)
          split_ifs with hs; exact le_trans (hsymH hs) hh4.2; omega
        exact D.checkTree_unsat s0 s1 r {c with h5lo := Nat.add mid 1, h5hi := nmin c.h5hi (nmin (Nat.sub 8 c.zlo) (if c.symH then c.h4hi else 8))} hcc.2 (fun q hq => (hpt_step q hq).2) hneedDT hrem hnt hbR1 hsymH hsymA hz hh4 ⟨by dsimp only; rw [nadd_eq]; omega, hhi5⟩ ha0 ha1 hs4 hk4
    | a0 =>
      have hpt_step : ∀ q ∈ D.Rset,
          checkTreeAtType (D.vtypeOf s0 s1 q) c.symA c.symH c.zlo c.zhi c.h4lo c.h4hi c.h5lo c.h5hi c.a0lo mid c.a1lo c.a1hi c.s4hi c.k4hi l = true ∧
          checkTreeAtType (D.vtypeOf s0 s1 q) c.symA c.symH c.zlo c.zhi c.h4lo c.h4hi c.h5lo c.h5hi (Nat.add mid 1) (nmin c.a0hi (Nat.sub 8 c.zlo)) c.a1lo c.a1hi c.s4hi c.k4hi r = true := fun q hq => by
        obtain ⟨h1, h2⟩ := hpt_raw q hq; simpa [checkTreeAtType, h2] using h1
      simp only [checkConstsTree, Bool.and_eq_true] at hcc
      by_cases hle : (D.CovP s0).card ≤ mid
      · exact D.checkTree_unsat s0 s1 l {c with a0hi := mid} hcc.1 (fun q hq => (hpt_step q hq).1) hneedDT hrem hnt hbR1 hsymH hsymA hz hh4 hh5 ⟨ha0.1, hle⟩ ha1 hs4 hk4
      · exact D.checkTree_unsat s0 s1 r {c with a0lo := Nat.add mid 1, a0hi := nmin c.a0hi (Nat.sub 8 c.zlo)} hcc.2 (fun q hq => (hpt_step q hq).2) hneedDT hrem hnt hbR1 hsymH hsymA hz hh4 hh5 ⟨by dsimp only; rw [nadd_eq]; omega, by dsimp only; rw [nmin_eq, nsub_eq]; exact le_min ha0.2 (by omega)⟩ ha1 hs4 hk4
    | a1 =>
      have hpt_step : ∀ q ∈ D.Rset,
          checkTreeAtType (D.vtypeOf s0 s1 q) c.symA c.symH c.zlo c.zhi c.h4lo c.h4hi c.h5lo c.h5hi c.a0lo c.a0hi c.a1lo mid c.s4hi c.k4hi l = true ∧
          checkTreeAtType (D.vtypeOf s0 s1 q) c.symA c.symH c.zlo c.zhi c.h4lo c.h4hi c.h5lo c.h5hi c.a0lo c.a0hi (Nat.add mid 1) (nmin c.a1hi (nmin (Nat.sub 8 c.zlo) (if c.symA then c.a0hi else 8))) c.s4hi c.k4hi r = true := fun q hq => by
        obtain ⟨h1, h2⟩ := hpt_raw q hq; simpa [checkTreeAtType, h2] using h1
      simp only [checkConstsTree, Bool.and_eq_true] at hcc
      by_cases hle : (D.CovP s1).card ≤ mid
      · exact D.checkTree_unsat s0 s1 l {c with a1hi := mid} hcc.1 (fun q hq => (hpt_step q hq).1) hneedDT hrem hnt hbR1 hsymH hsymA hz hh4 hh5 ha0 ⟨ha1.1, hle⟩ hs4 hk4
      · have hhi1 : (D.CovP s1).card ≤ nmin c.a1hi (nmin (Nat.sub 8 c.zlo) (if c.symA then c.a0hi else 8)) := by
          rw [nmin_eq, nmin_eq, nsub_eq]; refine le_min ha1.2 (le_min (by omega) ?_)
          split_ifs with hs; exact le_trans (hsymA hs) ha0.2; omega
        exact D.checkTree_unsat s0 s1 r {c with a1lo := Nat.add mid 1, a1hi := nmin c.a1hi (nmin (Nat.sub 8 c.zlo) (if c.symA then c.a0hi else 8))} hcc.2 (fun q hq => (hpt_step q hq).2) hneedDT hrem hnt hbR1 hsymH hsymA hz hh4 hh5 ha0 ⟨by dsimp only; rw [nadd_eq]; omega, hhi1⟩ hs4 hk4
    | s4 =>
      have hpt_step : ∀ q ∈ D.Rset,
          checkTreeAtType (D.vtypeOf s0 s1 q) c.symA c.symH c.zlo c.zhi c.h4lo c.h4hi c.h5lo c.h5hi c.a0lo c.a0hi c.a1lo c.a1hi mid c.k4hi l = true ∧
          checkTreeAtType (D.vtypeOf s0 s1 q) c.symA c.symH c.zlo c.zhi c.h4lo c.h4hi c.h5lo c.h5hi c.a0lo c.a0hi c.a1lo c.a1hi (nmin c.s4hi (Nat.sub 8 c.zlo)) c.k4hi r = true := fun q hq => by
        obtain ⟨h1, h2⟩ := hpt_raw q hq; simpa [checkTreeAtType, h2] using h1
      simp only [checkConstsTree, Bool.and_eq_true] at hcc
      by_cases hle : D.H4set.card ≤ mid
      · exact D.checkTree_unsat s0 s1 l {c with s4hi := mid} hcc.1 (fun q hq => (hpt_step q hq).1) hneedDT hrem hnt hbR1 hsymH hsymA hz hh4 hh5 ha0 ha1 ⟨hs4.1, hle⟩ hk4
      · exact D.checkTree_unsat s0 s1 r {c with s4lo := Nat.add mid 1, s4hi := nmin c.s4hi (Nat.sub 8 c.zlo)} hcc.2 (fun q hq => (hpt_step q hq).2) hneedDT hrem hnt hbR1 hsymH hsymA hz hh4 hh5 ha0 ha1 ⟨by dsimp only; rw [nadd_eq]; omega, by dsimp only; rw [nmin_eq, nsub_eq]; exact le_min hs4.2 (by omega)⟩ hk4
    | k4 =>
      have hpt_step : ∀ q ∈ D.Rset,
          checkTreeAtType (D.vtypeOf s0 s1 q) c.symA c.symH c.zlo c.zhi c.h4lo c.h4hi c.h5lo c.h5hi c.a0lo c.a0hi c.a1lo c.a1hi c.s4hi mid l = true ∧
          checkTreeAtType (D.vtypeOf s0 s1 q) c.symA c.symH c.zlo c.zhi c.h4lo c.h4hi c.h5lo c.h5hi c.a0lo c.a0hi c.a1lo c.a1hi c.s4hi (nmin c.k4hi (nmin (Nat.sub 8 c.zlo) (nmin c.s4hi c.h4hi))) r = true := fun q hq => by
        obtain ⟨h1, h2⟩ := hpt_raw q hq; simpa [checkTreeAtType, h2] using h1
      simp only [checkConstsTree, Bool.and_eq_true] at hcc
      by_cases hle : D.K4set.card ≤ mid
      · exact D.checkTree_unsat s0 s1 l {c with k4hi := mid} hcc.1 (fun q hq => (hpt_step q hq).1) hneedDT hrem hnt hbR1 hsymH hsymA hz hh4 hh5 ha0 ha1 hs4 ⟨hk4.1, hle⟩
      · have hhiK : D.K4set.card ≤ nmin c.k4hi (nmin (Nat.sub 8 c.zlo) (nmin c.s4hi c.h4hi)) := by
          rw [nmin_eq, nmin_eq, nmin_eq, nsub_eq]
          exact le_min hk4.2 (le_min (by omega) (le_min (le_trans hK4_le_S4 hs4.2) (le_trans hK4_le_H4 hh4.2)))
        exact D.checkTree_unsat s0 s1 r {c with k4lo := Nat.add mid 1, k4hi := nmin c.k4hi (nmin (Nat.sub 8 c.zlo) (nmin c.s4hi c.h4hi))} hcc.2 (fun q hq => (hpt_step q hq).2) hneedDT hrem hnt hbR1 hsymH hsymA hz hh4 hh5 ha0 ha1 hs4 ⟨by dsimp only; rw [nadd_eq]; omega, hhiK⟩

-- Helper: C4Data rem/need_t bridge!
private def validDiag (f0 f1 f2 f3 : M6) (a b : Nat) (i : Nat) : Bool :=
  let fg := F4get f0 f1 f2 f3
  let fa := fg a; let fb := fg b
  if fa.get i || fb.get i then false
  else
    let c1 := next4 a; let c2 := prev4 a
    let h1 := (fg c1).get i; let h2 := (fg c2).get i
    if (h1 || h2) && !(fa.disj fb) then false
    else if h1 && h2 then false
    else true

private lemma C4Data.validDiag_of_N (D : C4Data) {f0 f1 f2 f3 : M6}
    (hf0 : m6Of (D.F 0) = f0) (hf1 : m6Of (D.F 1) = f1)
    (hf2 : m6Of (D.F 2) = f2) (hf3 : m6Of (D.F 3) = f3)
    {a b : Fin 4} (hopp : b = fin4Next (fin4Next a)) {i : Fin 6}
    (hN : ({D.f a, D.f b} : Blk) ∈ D.N i) :
    validDiag f0 f1 f2 f3 a.val b.val i.val = true := by
  have hfg : ∀ u : Fin 4, F4get f0 f1 f2 f3 u.val = m6Of (D.F u) := fun u => by fin_cases u <;> simp [F4get, hf0, hf1, hf2, hf3]
  have hna : i ∉ D.F a := (D.col_not_free_of_N hN).1
  have hnb : i ∉ D.F b := (D.col_not_free_of_N hN).2
  have hc1b : ({D.f (fin4Next a), D.f b} : Blk) ∈ E6 D.T D.N := by subst hopp; rw [pair_comm]; exact D.adj_next (fin4Next a)
  have hc2b : ({D.f (fin4Prev a), D.f b} : Blk) ∈ E6 D.T D.N := by
    subst hopp; rw [D.hind]; fin_cases a <;> decide
  have hc12_ne : D.f (fin4Next a) ≠ D.f (fin4Prev a) := fun h => by
    have := D.hinj h; fin_cases a <;> simp [fin4Next, fin4Prev] at this
  unfold validDiag; dsimp only
  rw [hfg a, hfg b, ← fin4Next_val, ← fin4Prev_val, hfg (fin4Next a), hfg (fin4Prev a),
      m6Of_get, m6Of_get, m6Of_get, m6Of_get]
  simp only [decide_eq_false hna, decide_eq_false hnb, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : i ∈ D.F (fin4Next a)
  · by_cases h2 : i ∈ D.F (fin4Prev a)
    · exfalso; exact min_M4 D.hN D.hmin (D.f_dE _).ge hc12_ne (D.adj_next a) (by rw [pair_comm]; exact hc2b) h1 h2 hN
    · have hdisj : (m6Of (D.F a)).disj (m6Of (D.F b)) = true :=
        (m6Of_disj_iff _ _).mpr (min_M2 D.hN D.hmin (D.adj_next a) h1 hN)
      simp [h1, h2, hdisj]
  · by_cases h2 : i ∈ D.F (fin4Prev a)
    · have hdisj : (m6Of (D.F a)).disj (m6Of (D.F b)) = true :=
        (m6Of_disj_iff _ _).mpr (min_M2 D.hN D.hmin (D.adj_prev a) h2 hN)
      simp [h1, h2, hdisj]
    · simp [h1, h2]

private lemma C4Data.rem_and_nt (D : C4Data) (v : Fin 4) :
    let w := fin4Next (fin4Next v)
    let eOpp := b2n (decide (∃ i : Fin 6, ({D.f v, D.f w} : Blk) ∈ D.N i))
    (D.Rset.filter fun q => ∃ i : Fin 6, ({D.f v, q} : Blk) ∈ D.N i).card + eOpp = degN D.N (D.f v) ∧
    ((∀ i : Fin 6, ({D.f v, D.f w} : Blk) ∈ D.N i → i ∈ D.untrigCols v) →
     degN D.N (D.f v) - (D.untrigCols v).card ≤ (D.Rset.filter fun q => D.trigColAt v q ≤ 5).card) := by
  intro w eOpp
  have h1 : (D.Rset.filter fun q => ∃ i : Fin 6, ({D.f v, q} : Blk) ∈ D.N i).card + eOpp = degN D.N (D.f v) := by
    rw [← card_Nnbrs D.hN (D.f v)]
    let AllN := univ.filter fun q : Pt => ∃ i : Fin 6, ({D.f v, q} : Blk) ∈ D.N i
    have hR : (D.Rset.filter fun q => ∃ i : Fin 6, ({D.f v, q} : Blk) ∈ D.N i) = AllN \ D.Cset := by
      ext q; simp [AllN, C4Data.Rset, and_comm]
    have hC : AllN ∩ D.Cset = if ∃ i : Fin 6, ({D.f v, D.f w} : Blk) ∈ D.N i then {D.f w} else ∅ := by
      ext q; simp only [AllN, C4Data.Cset, mem_inter, mem_filter, mem_univ, true_and, mem_image]
      split_ifs with hex
      · simp only [mem_singleton]
        constructor
        · rintro ⟨⟨i, hi⟩, u, rfl⟩
          have hne_v : u ≠ v := fun h => by
            subst h; have h2 := (mem_filter.mp (Compat6.hpairs D.hN i hi)).2
            rw [pair_eq_singleton, card_singleton] at h2; omega
          have hne_p : u ≠ fin4Prev v := fun h => by
            subst h; exact D.not_E6_of_N hi (by rw [pair_comm]; exact D.adj_prev v)
          have hne_n : u ≠ fin4Next v := fun h => by
            subst h; exact D.not_E6_of_N hi (by rw [pair_comm]; exact D.adj_next v)
          have huw : u = w := by fin_cases v <;> fin_cases u <;> simp_all [w, fin4Prev, fin4Next]
          rw [huw]
        · rintro rfl; exact ⟨hex, w, rfl⟩
      · simp only [notMem_empty, iff_false, not_and]; rintro ⟨i, hi⟩ ⟨u, rfl⟩
        have hne_v : u ≠ v := fun h => by
          subst h; have h2 := (mem_filter.mp (Compat6.hpairs D.hN i hi)).2
          rw [pair_eq_singleton, card_singleton] at h2; omega
        have hne_p : u ≠ fin4Prev v := fun h => by subst h; exact D.not_E6_of_N hi (by rw [pair_comm]; exact D.adj_prev v)
        have hne_n : u ≠ fin4Next v := fun h => by subst h; exact D.not_E6_of_N hi (by rw [pair_comm]; exact D.adj_next v)
        have huw : u = w := by fin_cases v <;> fin_cases u <;> simp_all [w, fin4Prev, fin4Next]
        exact hex ⟨i, huw ▸ hi⟩
    have hsp := card_sdiff_add_card_inter AllN D.Cset
    rw [← hR, hC] at hsp
    have hAllN : AllN.card = (univ.filter fun w : Pt => ({D.f v, w} : Blk) ∈ U6 D.N).card := by
      congr 1; ext q; simp [AllN, U6]
    have hcC : (if ∃ i : Fin 6, ({D.f v, D.f w} : Blk) ∈ D.N i then ({D.f w} : Finset Pt) else ∅).card = eOpp := by
      by_cases h : ∃ i : Fin 6, ({D.f v, D.f w} : Blk) ∈ D.N i <;> simp [eOpp, b2n, h]
    omega
  refine ⟨h1, fun hdiag => ?_⟩
  -- Every untriggered N-neighbor q ∈ R of f v uses a distinct color i ∈ untrigCols v (and ≠ diag color if eOpp=1)!
  let NR := D.Rset.filter fun q => ∃ i : Fin 6, ({D.f v, q} : Blk) ∈ D.N i
  let NR_tr := D.Rset.filter fun q => D.trigColAt v q ≤ 5
  let NR_un := NR \ NR_tr
  change NR.card + eOpp = degN D.N (D.f v) at h1
  change degN D.N (D.f v) - (D.untrigCols v).card ≤ NR_tr.card
  have htr_sub : NR_tr ⊆ NR := fun q hq => by
    obtain ⟨hqR, h5⟩ := mem_filter.mp hq
    obtain ⟨i, hi, _⟩ := (D.trigColAt_lt_iff v q).mp h5
    exact mem_filter.mpr ⟨hqR, i, hi⟩
  have hsp_NR : NR_un.card + NR_tr.card = NR.card := card_sdiff_add_card_eq_card htr_sub
  let g : Pt → Fin 6 := fun q =>
    if h : ∃ i : Fin 6, ({D.f v, q} : Blk) ∈ D.N i then Classical.choose h else 0
  have hg_N : ∀ q ∈ NR_un, ({D.f v, q} : Blk) ∈ D.N (g q) := fun q hq => by
    have hqN := (mem_filter.mp (mem_sdiff.mp hq).1).2
    simpa [g, dif_pos hqN] using Classical.choose_spec hqN
  have hg_inj : Set.InjOn g NR_un := fun a ha b hb hab => by
    have haN := hg_N a ha; have hbN := hg_N b hb; rw [hab] at haN
    exact D.N_unique_nbr haN hbN
  have hg_inU : ∀ q ∈ NR_un, g q ∈ D.untrigCols v := fun q hq => by
    have hqN := hg_N q hq; have hqR := (mem_filter.mp (mem_sdiff.mp hq).1).1
    have hntr : ¬ (D.trigColAt v q ≤ 5) := fun h5 => (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨hqR, h5⟩)
    exact mem_sdiff.mpr ⟨mem_univ _, by
      simp only [mem_union, not_or]
      exact ⟨(D.col_not_free_of_N hqN).1, fun hact => hntr ((D.trigColAt_lt_iff v q).mpr ⟨g q, hqN, hact⟩)⟩⟩
  have hUn_cap : NR_un.card + eOpp ≤ (D.untrigCols v).card := by
    by_cases hex : ∃ i : Fin 6, ({D.f v, D.f w} : Blk) ∈ D.N i
    · obtain ⟨i0, hi0⟩ := hex
      have he1 : eOpp = 1 := by simp [eOpp, b2n, show ∃ i : Fin 6, ({D.f v, D.f w} : Blk) ∈ D.N i from ⟨i0, hi0⟩]
      have hsub : NR_un.image g ⊆ (D.untrigCols v).erase i0 := fun i hi => by
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hi
        refine mem_erase.mpr ⟨fun heq => ?_, hg_inU q hq⟩
        have hqN := hg_N q hq; rw [heq] at hqN
        have hqw := D.N_unique_nbr hqN hi0
        exact (D.mem_Rset_iff q).mp (mem_filter.mp (mem_sdiff.mp hq).1).1 w hqw
      have hc := card_le_card hsub
      rw [card_image_of_injOn hg_inj, card_erase_of_mem (hdiag i0 hi0)] at hc
      have hpos : 1 ≤ (D.untrigCols v).card := card_pos.mpr ⟨i0, hdiag i0 hi0⟩
      omega
    · have he0 : eOpp = 0 := by simp [eOpp, b2n, hex]
      have hc := card_le_card (show NR_un.image g ⊆ D.untrigCols v from fun i hi => by
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hi; exact hg_inU q hq)
      rw [card_image_of_injOn hg_inj] at hc; omega
  omega


/- Color and C4 dihedral symmetries + normalization to the 13 canonical orbits -/

private lemma perm_Compat6 {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) (σ : Equiv.Perm (Fin 6)) :
    Compat6 T (σ ∘ c) (fun i => N (σ.symm i)) :=
  Compat6.mk (fun i => Compat6.hpairs hN (σ.symm i))
   (fun i => Compat6.hmatch hN (σ.symm i))
   (fun A e he => Compat6.havoid hN A e (by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using he))
   (fun i j hne => Compat6.hunique hN (σ.symm i) (σ.symm j) (fun h => hne (σ.symm.injective h)))

private lemma perm_U6 (N : Fin 6 → Spc) (σ : Equiv.Perm (Fin 6)) :
    U6 (fun i => N (σ.symm i)) = U6 N := by
  ext e; simp only [U6, mem_biUnion, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨σ.symm i, hi⟩, fun ⟨j, hj⟩ => ⟨σ j, by simpa using hj⟩⟩

private lemma perm_freeCols {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (σ : Equiv.Perm (Fin 6)) (v : Pt) :
    freeCols (σ ∘ c) (fun i => N (σ.symm i)) v = (freeCols c N v).image σ := by
  ext i
  simp only [freeCols, usedCols, mem_sdiff, mem_univ, true_and, mem_union, mem_tCols_iff, mem_nCols_iff,
    mem_image, Function.comp_apply]
  constructor
  · intro h; refine ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
    rintro (⟨A, hvA, hAi⟩ | ⟨e, he, hve⟩)
    · exact h (Or.inl ⟨A, hvA, by rw [hAi, σ.apply_symm_apply]⟩)
    · exact h (Or.inr ⟨e, he, hve⟩)
  · rintro ⟨j, hj, rfl⟩ (⟨A, hvA, hAi⟩ | ⟨e, he, hve⟩)
    · exact hj (Or.inl ⟨A, hvA, σ.injective hAi⟩)
    · exact hj (Or.inr ⟨e, by simpa using he, hve⟩)

private lemma B6_eq_of_E6_eq {T : Spc} {N1 N2 : Fin 6 → Spc} (h : E6 T N1 = E6 T N2) :
    B6 T N1 = B6 T N2 := by unfold B6 dE; rw [h]

private lemma score6_eq_of_E6_eq {T : Spc} {N1 N2 : Fin 6 → Spc} (h : E6 T N1 = E6 T N2) :
    score6 T N1 = score6 T N2 := by
  have hB : B6 T N1 = B6 T N2 := B6_eq_of_E6_eq h
  have hB2 : B6_2 T N1 = B6_2 T N2 := by ext x; simp [B6_2, hB]
  have hEB : E_B6 T N1 = E_B6 T N2 := by ext x; simp [E_B6, h, hB]
  have hov : over6 T N1 = over6 T N2 := by simp [over6, dE, h]
  simp [score6, hov, hB, hB2, hEB, h]

private def C4Data.permColors (D : C4Data) (σ : Equiv.Perm (Fin 6)) : C4Data where
  T := D.T
  hT := D.hT
  h8 := D.h8
  c := σ ∘ D.c
  hc := fun A B hne hne2 h => D.hc A B hne hne2 (σ.injective h)
  hpair := fun i => by
    have heq : (univ.filter fun A : ↑D.T => (σ ∘ D.c) A = i) =
        (univ.filter fun A : ↑D.T => D.c A = σ.symm i) := by
      ext A; simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
      exact ⟨fun h => by rw [← h, σ.symm_apply_apply], fun h => by rw [h, σ.apply_symm_apply]⟩
    rw [heq]; exact D.hpair (σ.symm i)
  N := fun i => D.N (σ.symm i)
  hN := perm_Compat6 D.hN σ
  hmin := fun N' hN' => by
    have hE_eq : E6 D.T (fun i => D.N (σ.symm i)) = E6 D.T D.N := by simp only [E6, perm_U6]
    have hsc_eq : score6 D.T (fun i => D.N (σ.symm i)) = score6 D.T D.N := score6_eq_of_E6_eq hE_eq
    have hN'_orig : Compat6 D.T D.c (fun i => N' (σ i)) := by
      have h := perm_Compat6 hN' σ.symm
      convert h using 1
      · ext A; simp
      · ext i; simp
    have hsc'_eq : score6 D.T (fun i => N' (σ i)) = score6 D.T N' :=
      score6_eq_of_E6_eq (by
        have hU : U6 (fun i => N' (σ i)) = U6 N' := by have := perm_U6 N' σ.symm; simpa using this
        simp only [E6, hU])
    rw [hsc_eq, ← hsc'_eq]; exact D.hmin _ hN'_orig
  hle6 := fun v => by simpa only [dE, E6, perm_U6] using D.hle6 v
  hno3 := fun u v w hu hv hw huv hvw hwu => by
    have hE_eq : E6 D.T (fun i => D.N (σ.symm i)) = E6 D.T D.N := by simp only [E6, perm_U6]
    have hB_eq : B6 D.T (fun i => D.N (σ.symm i)) = B6 D.T D.N := B6_eq_of_E6_eq hE_eq
    rw [hB_eq] at hu hv hw; rw [hE_eq] at huv hvw hwu
    exact D.hno3 u v w hu hv hw huv hvw hwu
  f := D.f
  hinj := D.hinj
  hfB := fun v => by
    rw [B6_eq_of_E6_eq (N2 := D.N) (by simp only [E6, perm_U6])]; exact D.hfB v
  hind := fun u v => by simpa only [E6, perm_U6] using D.hind u v

private lemma C4Data.permColors_F (D : C4Data) (σ : Equiv.Perm (Fin 6)) (v : Fin 4) :
    (D.permColors σ).F v = (D.F v).image σ := perm_freeCols σ (D.f v)

private lemma C4Data.permColors_Rset (D : C4Data) (σ : Equiv.Perm (Fin 6)) :
    (D.permColors σ).Rset = D.Rset := rfl

private lemma C4Data.permColors_E6 (D : C4Data) (σ : Equiv.Perm (Fin 6)) :
    E6 (D.permColors σ).T (D.permColors σ).N = E6 D.T D.N := by simp only [C4Data.permColors, E6, perm_U6]

private lemma C4Data.permColors_f (D : C4Data) (σ : Equiv.Perm (Fin 6)) (v : Fin 4) :
    (D.permColors σ).f v = D.f v := rfl

private lemma C4Data.permColors_B6 (D : C4Data) (σ : Equiv.Perm (Fin 6)) :
    B6 (D.permColors σ).T (D.permColors σ).N = B6 D.T D.N := B6_eq_of_E6_eq (D.permColors_E6 σ)

private lemma C4Data.permColors_dR (D : C4Data) (σ : Equiv.Perm (Fin 6)) (q : Pt) :
    (D.permColors σ).dR q = D.dR q := by simp only [C4Data.dR, D.permColors_Rset, D.permColors_E6]

private def C4Data.permCycle (D : C4Data) (τ : Equiv.Perm (Fin 4))
    (hτ : ∀ u v : Fin 4, ((τ u).val + 1) % 4 = (τ v).val ∨ ((τ v).val + 1) % 4 = (τ u).val ↔
      (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val) : C4Data where
  T := D.T; hT := D.hT; h8 := D.h8; c := D.c; hc := D.hc; hpair := D.hpair
  N := D.N; hN := D.hN; hmin := D.hmin; hle6 := D.hle6; hno3 := D.hno3
  f := D.f ∘ τ
  hinj := D.hinj.comp τ.injective
  hfB := fun v => D.hfB (τ v)
  hind := fun u v => (D.hind (τ u) (τ v)).trans (hτ u v)

private lemma C4Data.permCycle_F (D : C4Data) (τ : Equiv.Perm (Fin 4)) (hτ) (v : Fin 4) :
    (D.permCycle τ hτ).F v = D.F (τ v) := rfl

private lemma C4Data.permCycle_Rset (D : C4Data) (τ : Equiv.Perm (Fin 4)) (hτ) :
    (D.permCycle τ hτ).Rset = D.Rset := by
  ext q; simp only [C4Data.Rset, C4Data.Cset, C4Data.permCycle, mem_sdiff, mem_univ, true_and, mem_image,
    Function.comp_apply]
  exact not_congr ⟨fun ⟨v, hv⟩ => ⟨τ v, hv⟩, fun ⟨v, hv⟩ => ⟨τ.symm v, by simpa using hv⟩⟩

private lemma C4Data.permCycle_dR (D : C4Data) (τ : Equiv.Perm (Fin 4)) (hτ) (q : Pt) :
    (D.permCycle τ hτ).dR q = D.dR q := by dsimp only [C4Data.dR]; rw [D.permCycle_Rset]; rfl

private lemma C4Data.permCycle_f (D : C4Data) (τ : Equiv.Perm (Fin 4)) (hτ) (v : Fin 4) :
    (D.permCycle τ hτ).f v = D.f (τ v) := rfl

private lemma C4Data.permCycle_B6 (D : C4Data) (τ : Equiv.Perm (Fin 4)) (hτ) :
    B6 (D.permCycle τ hτ).T (D.permCycle τ hτ).N = B6 D.T D.N := rfl

private lemma C4Data.permCycle_E6 (D : C4Data) (τ : Equiv.Perm (Fin 4)) (hτ) :
    E6 (D.permCycle τ hτ).T (D.permCycle τ hτ).N = E6 D.T D.N := rfl

private def d4Perm : Fin 8 → Equiv.Perm (Fin 4)
  | 0 => ⟨fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3, fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3, by decide, by decide⟩
  | 1 => ⟨fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0, fun | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2, by decide, by decide⟩
  | 2 => ⟨fun | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1, fun | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1, by decide, by decide⟩
  | 3 => ⟨fun | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2, fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0, by decide, by decide⟩
  | 4 => ⟨fun | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1, fun | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1, by decide, by decide⟩
  | 5 => ⟨fun | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0, fun | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0, by decide, by decide⟩
  | 6 => ⟨fun | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 3, fun | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 3, by decide, by decide⟩
  | 7 => ⟨fun | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2, fun | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2, by decide, by decide⟩

private lemma d4Perm_adj (k : Fin 8) (u v : Fin 4) :
    ((d4Perm k u).val + 1) % 4 = (d4Perm k v).val ∨ ((d4Perm k v).val + 1) % 4 = (d4Perm k u).val ↔
    (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val := by
  fin_cases k <;> fin_cases u <;> fin_cases v <;> decide

private def colPerm0 : Equiv.Perm (Fin 6) :=
  ⟨fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5, fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5, by decide, by decide⟩
private def colPerm1 : Equiv.Perm (Fin 6) :=
  ⟨fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5 | 5 => 4, fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5 | 5 => 4, by decide, by decide⟩
private def colPerm2 : Equiv.Perm (Fin 6) :=
  ⟨fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5, fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5, by decide, by decide⟩
private def colPerm3 : Equiv.Perm (Fin 6) :=
  ⟨fun | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 5, fun | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 5, by decide, by decide⟩
private def colPerm4 : Equiv.Perm (Fin 6) :=
  ⟨fun | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4, fun | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4, by decide, by decide⟩
private def colPerm5 : Equiv.Perm (Fin 6) :=
  ⟨fun | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 2 | 4 => 3 | 5 => 5, fun | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 2 | 5 => 5, by decide, by decide⟩
private def colPerm6 : Equiv.Perm (Fin 6) :=
  ⟨fun | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5, fun | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5, by decide, by decide⟩
private def colPerm7 : Equiv.Perm (Fin 6) :=
  ⟨fun | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 5 | 5 => 4, fun | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 5 | 5 => 4, by decide, by decide⟩
private def colPerm8 : Equiv.Perm (Fin 6) :=
  ⟨fun | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 5, fun | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 5, by decide, by decide⟩
private def colPerm9 : Equiv.Perm (Fin 6) :=
  ⟨fun | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4, fun | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4, by decide, by decide⟩
private def colPerm10 : Equiv.Perm (Fin 6) :=
  ⟨fun | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 1 | 4 => 3 | 5 => 5, fun | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 4 | 4 => 1 | 5 => 5, by decide, by decide⟩
private def colPerm11 : Equiv.Perm (Fin 6) :=
  ⟨fun | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 1 | 4 => 5 | 5 => 3, fun | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 5 | 4 => 1 | 5 => 4, by decide, by decide⟩
private def colPerm12 : Equiv.Perm (Fin 6) :=
  ⟨fun | 0 => 4 | 1 => 2 | 2 => 0 | 3 => 1 | 4 => 3 | 5 => 5, fun | 0 => 2 | 1 => 3 | 2 => 1 | 3 => 4 | 4 => 0 | 5 => 5, by decide, by decide⟩
private def colPerm13 : Equiv.Perm (Fin 6) :=
  ⟨fun | 0 => 4 | 1 => 2 | 2 => 0 | 3 => 1 | 4 => 5 | 5 => 3, fun | 0 => 2 | 1 => 3 | 2 => 1 | 3 => 5 | 4 => 0 | 5 => 4, by decide, by decide⟩
private def colPerm14 : Equiv.Perm (Fin 6) :=
  ⟨fun | 0 => 4 | 1 => 5 | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 3, fun | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 0 | 5 => 1, by decide, by decide⟩

private def colPerm : Fin 15 → Equiv.Perm (Fin 6)
  | 0 => colPerm0 | 1 => colPerm1 | 2 => colPerm2 | 3 => colPerm3 | 4 => colPerm4 | 5 => colPerm5 | 6 => colPerm6 | 7 => colPerm7 | 8 => colPerm8 | 9 => colPerm9 | 10 => colPerm10 | 11 => colPerm11 | 12 => colPerm12 | 13 => colPerm13 | 14 => colPerm14

private def permM6 (σ : Equiv.Perm (Fin 6)) (m : M6) : M6 :=
  ⟨m.get (σ.symm 0).val, m.get (σ.symm 1).val, m.get (σ.symm 2).val,
   m.get (σ.symm 3).val, m.get (σ.symm 4).val, m.get (σ.symm 5).val⟩

private lemma permM6_m6Of (σ : Equiv.Perm (Fin 6)) (S : Finset (Fin 6)) :
    permM6 σ (m6Of S) = m6Of (S.image σ) := by
  have hmem (i : Fin 6) : i ∈ S.image σ ↔ σ.symm i ∈ S := by
    simp only [mem_image]
    exact ⟨fun ⟨j, hj, hji⟩ => by rwa [← hji, σ.symm_apply_apply], fun h => ⟨σ.symm i, h, σ.apply_symm_apply i⟩⟩
  simp only [permM6, m6Of_get]; simp only [m6Of, hmem]

private def canon13 : List (M6 × M6 × M6 × M6) :=
  [(m3,m12,m3,m12), (m3,m12,m3,m20), (m3,m12,m3,m48), (m3,m12,m17,m36), (m3,m12,m3,m28), (m3,m12,m3,m52), (m3,m12,m17,m44), (m3,m12,m19,m44), (m3,m28,m3,m28), (m3,m28,m3,m44), (m3,m28,m33,m28), (m3,m28,m35,m28), (m7,m56,m7,m56)]

private def allM6_23 : List M6 :=
  ([false, true]).flatMap fun b0 => ([false, true]).flatMap fun b1 =>
  ([false, true]).flatMap fun b2 => ([false, true]).flatMap fun b3 =>
  ([false, true]).flatMap fun b4 => ([false, true]).filterMap fun b5 =>
    let m : M6 := ⟨b0,b1,b2,b3,b4,b5⟩
    if m.pop == 2 || m.pop == 3 then some m else none

private def normHits13 : Bool :=
  ([(m3,m12,2,2),(m3,m12,2,3),(m3,m12,3,3),(m3,m28,2,3),(m3,m28,3,3),(m7,m56,3,3)]).all fun (f0,f1,c2,c3) =>
    allM6_23.all fun f2 =>
      if f2.pop != c2 || !(f1.disj f2) then true else
      allM6_23.all fun f3 =>
        if f3.pop != c3 || !(f2.disj f3) || !(f3.disj f0) then true else
        (List.finRange 8).any fun di =>
          let d := d4Perm di
          let g (v : Fin 4) := F4get f0 f1 f2 f3 (d v).val
          (List.finRange 15).any fun pi =>
            let p := colPerm pi
            canon13.contains (permM6 p (g 0), permM6 p (g 1), permM6 p (g 2), permM6 p (g 3))

private theorem normHits13_true : normHits13 = true := by decide

private lemma mem_allM6_23 (m : M6) (hp : m.pop = 2 ∨ m.pop = 3) : m ∈ allM6_23 := by
  rcases m with ⟨b0, b1, b2, b3, b4, b5⟩
  unfold allM6_23
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨b0, by cases b0 <;> simp, b1, by cases b1 <;> simp, b2, by cases b2 <;> simp,
    b3, by cases b3 <;> simp, b4, by cases b4 <;> simp, b5, by cases b5 <;> simp, ?_⟩
  rcases hp with h | h <;> simp [h]

private lemma exists_color_perm (A B : Finset (Fin 6)) (hAB : Disjoint A B) :
    ∃ σ : Equiv.Perm (Fin 6),
      (∀ i : Fin 6, i ∈ A ↔ (σ i).val < A.card) ∧
      (∀ i : Fin 6, i ∈ B ↔ A.card ≤ (σ i).val ∧ (σ i).val < A.card + B.card) := by
  let C : Finset (Fin 6) := univ \ (A ∪ B)
  have hABC_card : A.card + B.card + C.card = 6 := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ (A ∪ B))
    rw [card_univ, Fintype.card_fin, card_union_of_disjoint hAB] at h1
    change C.card + (A.card + B.card) = 6 at h1; omega
  have eA : ↑A ≃ Fin A.card := equivFin A
  have eB : ↑B ≃ Fin B.card := equivFin B
  have eC : ↑C ≃ Fin C.card := equivFin C
  let toFin : Fin 6 → Fin 6 := fun i =>
    if hA : i ∈ A then ⟨(eA ⟨i, hA⟩).val, by have := (eA ⟨i, hA⟩).isLt; omega⟩
    else if hB : i ∈ B then ⟨A.card + (eB ⟨i, hB⟩).val, by have := (eB ⟨i, hB⟩).isLt; omega⟩
    else ⟨A.card + B.card + (eC ⟨i, mem_sdiff.mpr ⟨mem_univ _, by simp [hA, hB]⟩⟩).val,
      by have := (eC ⟨i, mem_sdiff.mpr ⟨mem_univ _, by simp [hA, hB]⟩⟩).isLt; omega⟩
  have hinj : Function.Injective toFin := by
    intro i j hij; have hval : (toFin i).val = (toFin j).val := congrArg Fin.val hij
    by_cases hiA : i ∈ A <;> by_cases hjA : j ∈ A
    · simp only [toFin, dif_pos hiA, dif_pos hjA, Fin.val_mk] at hval; exact congrArg Subtype.val (eA.injective (Fin.ext hval))
    · by_cases hjB : j ∈ B
      · simp only [toFin, dif_pos hiA, dif_neg hjA, dif_pos hjB, Fin.val_mk] at hval; have := (eA ⟨i, hiA⟩).isLt; omega
      · simp only [toFin, dif_pos hiA, dif_neg hjA, dif_neg hjB, Fin.val_mk] at hval; have := (eA ⟨i, hiA⟩).isLt; omega
    · by_cases hiB : i ∈ B
      · simp only [toFin, dif_neg hiA, dif_pos hjA, dif_pos hiB, Fin.val_mk] at hval; have := (eA ⟨j, hjA⟩).isLt; omega
      · simp only [toFin, dif_neg hiA, dif_pos hjA, dif_neg hiB, Fin.val_mk] at hval; have := (eA ⟨j, hjA⟩).isLt; omega
    · by_cases hiB : i ∈ B <;> by_cases hjB : j ∈ B
      · simp only [toFin, dif_neg hiA, dif_pos hiB, dif_neg hjA, dif_pos hjB, Fin.val_mk] at hval
        exact congrArg Subtype.val (eB.injective (show eB ⟨i, hiB⟩ = eB ⟨j, hjB⟩ from Fin.ext (by omega)))
      · simp only [toFin, dif_neg hiA, dif_pos hiB, dif_neg hjA, dif_neg hjB, Fin.val_mk] at hval; have := (eB ⟨i, hiB⟩).isLt; omega
      · simp only [toFin, dif_neg hiA, dif_neg hiB, dif_neg hjA, dif_pos hjB, Fin.val_mk] at hval; have := (eB ⟨j, hjB⟩).isLt; omega
      · simp only [toFin, dif_neg hiA, dif_neg hiB, dif_neg hjA, dif_neg hjB, Fin.val_mk] at hval
        exact congrArg Subtype.val (eC.injective (show eC ⟨i, mem_sdiff.mpr ⟨mem_univ _, by simp [hiA, hiB]⟩⟩ = eC ⟨j, mem_sdiff.mpr ⟨mem_univ _, by simp [hjA, hjB]⟩⟩ from Fin.ext (by omega)))
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective toFin (Finite.injective_iff_bijective.mp hinj)
  refine ⟨σ, fun i => ?_, fun i => ?_⟩
  · change i ∈ A ↔ (toFin i).val < A.card
    by_cases hiA : i ∈ A
    · simp only [toFin, dif_pos hiA, Fin.val_mk]; exact ⟨fun _ => (eA ⟨i, hiA⟩).isLt, fun _ => hiA⟩
    · by_cases hiB : i ∈ B
      · simp only [toFin, dif_neg hiA, dif_pos hiB, Fin.val_mk]; exact ⟨fun h => absurd h hiA, fun h => by omega⟩
      · simp only [toFin, dif_neg hiA, dif_neg hiB, Fin.val_mk]; exact ⟨fun h => absurd h hiA, fun h => by omega⟩
  · change i ∈ B ↔ A.card ≤ (toFin i).val ∧ (toFin i).val < A.card + B.card
    by_cases hiA : i ∈ A
    · simp only [toFin, dif_pos hiA, Fin.val_mk]; have := (eA ⟨i, hiA⟩).isLt
      exact ⟨fun h => absurd h (disjoint_left.mp hAB hiA), fun h => by omega⟩
    · by_cases hiB : i ∈ B
      · simp only [toFin, dif_neg hiA, dif_pos hiB, Fin.val_mk]; have := (eB ⟨i, hiB⟩).isLt; exact ⟨fun _ => by omega, fun _ => hiB⟩
      · simp only [toFin, dif_neg hiA, dif_neg hiB, Fin.val_mk]; exact ⟨fun h => absurd h hiB, fun h => by omega⟩

private lemma exists_canon13 (D : C4Data) :
    ∃ D' : C4Data, (m6Of (D'.F 0), m6Of (D'.F 1), m6Of (D'.F 2), m6Of (D'.F 3)) ∈ canon13 := by
  -- Step 1: pick a D4 rotation/reflection so (|F 0|, |F 1|, |F 2|, |F 3|) is one of the 6 reps!
  have hpat6 : ∃ k : Fin 8,
      let F' (v : Fin 4) := (D.F (d4Perm k v)).card
      (F' 0, F' 1, F' 2, F' 3) ∈ [(2,2,2,2),(2,2,2,3),(2,2,3,3),(2,3,2,3),(2,3,3,3),(3,3,3,3)] := by
    have h0 := D.F_card_23 0; have h1 := D.F_card_23 1; have h2 := D.F_card_23 2; have h3 := D.F_card_23 3
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    · exact ⟨0, by simp [d4Perm, h0, h1, h2, h3]⟩
    · exact ⟨0, by simp [d4Perm, h0, h1, h2, h3]⟩
    · exact ⟨3, by simp [d4Perm, h0, h1, h2, h3]⟩
    · exact ⟨0, by simp [d4Perm, h0, h1, h2, h3]⟩
    · exact ⟨2, by simp [d4Perm, h0, h1, h2, h3]⟩
    · exact ⟨0, by simp [d4Perm, h0, h1, h2, h3]⟩
    · exact ⟨3, by simp [d4Perm, h0, h1, h2, h3]⟩
    · exact ⟨0, by simp [d4Perm, h0, h1, h2, h3]⟩
    · exact ⟨1, by simp [d4Perm, h0, h1, h2, h3]⟩
    · exact ⟨1, by simp [d4Perm, h0, h1, h2, h3]⟩
    · exact ⟨1, by simp [d4Perm, h0, h1, h2, h3]⟩
    · exact ⟨1, by simp [d4Perm, h0, h1, h2, h3]⟩
    · exact ⟨2, by simp [d4Perm, h0, h1, h2, h3]⟩
    · exact ⟨2, by simp [d4Perm, h0, h1, h2, h3]⟩
    · exact ⟨3, by simp [d4Perm, h0, h1, h2, h3]⟩
    · exact ⟨0, by simp [d4Perm, h0, h1, h2, h3]⟩
  obtain ⟨k0, hk0⟩ := hpat6
  let D1 := D.permCycle (d4Perm k0) (d4Perm_adj k0)
  -- Step 2: permute colors so F1 0 = [0..a-1], F1 1 = [a..a+b-1]!
  obtain ⟨σ0, hσA, hσB⟩ := exists_color_perm (D1.F 0) (D1.F 1) (D1.F_disj_next 0)
  let D2 := D1.permColors σ0
  have hD2_card (v : Fin 4) : (D2.F v).card = (D1.F v).card := by
    rw [C4Data.permColors_F, card_image_of_injective _ σ0.injective]
  have hF2_0 (c0 : Nat) (hc0 : (D1.F 0).card = c0) : ∀ i : Fin 6, i ∈ D2.F 0 ↔ i.val < c0 := fun i => by
    rw [C4Data.permColors_F, mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩; rw [← hc0]; exact (hσA j).mp hj
    · intro hlt; refine ⟨σ0.symm i, (hσA _).mpr ?_, σ0.apply_symm_apply i⟩; simpa [hc0] using hlt
  have hF2_1 (c0 c1 : Nat) (hc0 : (D1.F 0).card = c0) (hc1 : (D1.F 1).card = c1) :
      ∀ i : Fin 6, i ∈ D2.F 1 ↔ c0 ≤ i.val ∧ i.val < c0 + c1 := fun i => by
    rw [C4Data.permColors_F, mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩; rw [← hc0, ← hc1]; exact (hσB j).mp hj
    · intro hlt; refine ⟨σ0.symm i, (hσB _).mpr ?_, σ0.apply_symm_apply i⟩; simpa [hc0, hc1] using hlt
  have hstep : ∀ (f0 f1 : M6) (c2 c3 : Nat),
      (f0, f1, c2, c3) ∈ [(m3,m12,2,2),(m3,m12,2,3),(m3,m12,3,3),(m3,m28,2,3),(m3,m28,3,3),(m7,m56,3,3)] →
      m6Of (D2.F 0) = f0 → m6Of (D2.F 1) = f1 → (D2.F 2).card = c2 → (D2.F 3).card = c3 →
      ∃ D' : C4Data, (m6Of (D'.F 0), m6Of (D'.F 1), m6Of (D'.F 2), m6Of (D'.F 3)) ∈ canon13 := by
    intro f0 f1 c2 c3 hmem hf0 hf1 hc2 hc3
    have hnorm := List.all_eq_true.mp normHits13_true (f0, f1, c2, c3) hmem
    have h2 := List.all_eq_true.mp hnorm (m6Of (D2.F 2)) (mem_allM6_23 _ (by rw [m6Of_pop]; exact D2.F_card_23 2))
    have h12 : (f1.disj (m6Of (D2.F 2))) = true := by rw [← hf1, m6Of_disj_iff]; exact D2.F_disj_next 1
    rw [if_neg (by simp [m6Of_pop, hc2, h12])] at h2
    have h3 := List.all_eq_true.mp h2 (m6Of (D2.F 3)) (mem_allM6_23 _ (by rw [m6Of_pop]; exact D2.F_card_23 3))
    have h23 : ((m6Of (D2.F 2)).disj (m6Of (D2.F 3))) = true := by rw [m6Of_disj_iff]; exact D2.F_disj_next 2
    have h30 : ((m6Of (D2.F 3)).disj f0) = true := by rw [← hf0, m6Of_disj_iff]; exact D2.F_disj_next 3
    rw [if_neg (by simp [m6Of_pop, hc3, h23, h30])] at h3
    obtain ⟨di, _, hpi⟩ := List.any_eq_true.mp h3
    obtain ⟨pi, _, hcon⟩ := List.any_eq_true.mp hpi
    refine ⟨(D2.permCycle (d4Perm di) (d4Perm_adj di)).permColors (colPerm pi), ?_⟩
    have hfg : ∀ v : Fin 4, F4get f0 f1 (m6Of (D2.F 2)) (m6Of (D2.F 3)) (d4Perm di v).val = m6Of (D2.F (d4Perm di v)) := fun v => by
      have hx : d4Perm di v = 0 ∨ d4Perm di v = 1 ∨ d4Perm di v = 2 ∨ d4Perm di v = 3 := by
        generalize d4Perm di v = x; fin_cases x <;> decide
      rcases hx with h | h | h | h <;> simp [h, F4get, hf0, hf1]
    simp only [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]
    rw [← hfg 0, ← hfg 1, ← hfg 2, ← hfg 3]
    exact List.contains_iff_mem.mp hcon
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk0
  rcases hk0 with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · exact hstep m3 m12 2 2 (by simp) (by simp [m6Of, m3, hF2_0 2 h0]) (by simp [m6Of, m12, hF2_1 2 2 h0 h1]) (by rw [hD2_card]; exact h2) (by rw [hD2_card]; exact h3)
  · exact hstep m3 m12 2 3 (by simp) (by simp [m6Of, m3, hF2_0 2 h0]) (by simp [m6Of, m12, hF2_1 2 2 h0 h1]) (by rw [hD2_card]; exact h2) (by rw [hD2_card]; exact h3)
  · exact hstep m3 m12 3 3 (by simp) (by simp [m6Of, m3, hF2_0 2 h0]) (by simp [m6Of, m12, hF2_1 2 2 h0 h1]) (by rw [hD2_card]; exact h2) (by rw [hD2_card]; exact h3)
  · exact hstep m3 m28 2 3 (by simp) (by simp [m6Of, m3, hF2_0 2 h0]) (by simp [m6Of, m28, hF2_1 2 3 h0 h1]) (by rw [hD2_card]; exact h2) (by rw [hD2_card]; exact h3)
  · exact hstep m3 m28 3 3 (by simp) (by simp [m6Of, m3, hF2_0 2 h0]) (by simp [m6Of, m28, hF2_1 2 3 h0 h1]) (by rw [hD2_card]; exact h2) (by rw [hD2_card]; exact h3)
  · exact hstep m7 m56 3 3 (by simp) (by simp [m6Of, m7, hF2_0 3 h0]) (by simp [m6Of, m56, hF2_1 3 3 h0 h1]) (by rw [hD2_card]; exact h2) (by rw [hD2_card]; exact h3)


/- Compact greedy Farkas certificate trees for all 13 canonical C4 orbits -/

private def tree_o0_c0 : CertTree := .split .z 3 (.split .h4 4 (.split .a0 4 (.split .k4 2 (.split .a1 0 (.split .s4 4 (.split .s4 2 (.leaf [(.sum1_le,16),(.mask_ge 0,3),(.mask_ge 1,2),(.mask_ge 2,3),(.mask_ge 3,2),(.s4_le,4),(.egS4 2 0,1),(.dT_ge,2),(.tr_ge 0,19),(.tr_ge 1,12),(.tr_ge 2,19),(.tr_ge 3,12),(.ch1 m16,1),(.ch1 m32,1)]) (.split .s4 3 (.leaf [(.sum1_le,48),(.mask_ge 0,9),(.mask_ge 1,6),(.mask_ge 2,9),(.mask_ge 3,6),(.s4_ge,33),(.grH4 4,1),(.egS4 3 0,6),(.dT_ge,6),(.tr_ge 0,24),(.tr_ge 1,19),(.tr_ge 2,24),(.tr_ge 3,19),(.ch1 m32,1)]) (.leaf [(.sum1_le,360),(.mask_ge 0,51),(.mask_ge 1,51),(.mask_ge 2,51),(.mask_ge 3,51),(.s4_ge,343),(.grH4 4,6),(.egS4 4 0,41),(.dT_ge,51),(.tr_ge 0,51),(.tr_ge 1,51),(.tr_ge 2,51),(.tr_ge 3,51),(.ch1 m35,13)]))) (.leaf [(.sum1_le,25),(.mask_ge 0,4),(.mask_ge 1,4),(.mask_ge 2,4),(.mask_ge 3,4),(.z_le,3),(.k4_le,4),(.s4_ge,13),(.dT_ge,4),(.tr_ge 0,4),(.tr_ge 1,4),(.tr_ge 2,4),(.tr_ge 3,4),(.ch1 m35,1)])) (.split .h5 0 (.split .s4 4 (.leaf [(.sum1_le,360),(.mask_ge 0,51),(.mask_ge 1,51),(.mask_ge 2,51),(.mask_ge 3,51),(.egS4 4 0,41),(.dT_ge,51),(.tr_ge 0,394),(.tr_ge 1,394),(.tr_ge 2,394),(.tr_ge 3,394),(.ch1 m16,6)]) (.leaf [(.sum1_le,6),(.mask_ge 0,1),(.mask_ge 1,1),(.mask_ge 2,1),(.mask_ge 3,1),(.z_le,1),(.k4_le,1),(.s4_ge,3),(.dT_ge,1),(.tr_ge 0,1),(.tr_ge 1,1),(.tr_ge 2,1),(.tr_ge 3,1)])) (.split .k4 0 (.split .s4 4 (.leaf [(.sum1_le,168),(.mask_ge 0,24),(.mask_ge 1,24),(.mask_ge 2,24),(.mask_ge 3,24),(.egS4 4 0,13),(.dT_ge,24),(.tr_ge 0,160),(.tr_ge 1,160),(.tr_ge 2,160),(.tr_ge 3,160),(.ch1 m32,3)]) (.leaf [(.sum1_le,49),(.mask_ge 0,8),(.mask_ge 1,8),(.mask_ge 2,8),(.mask_ge 3,8),(.z_le,7),(.grH5 4,1),(.s4_ge,21),(.dT_ge,8),(.tr_ge 0,8),(.tr_ge 1,8),(.tr_ge 2,8),(.tr_ge 3,8)])) (.split .h4 0 (.leaf [(.k4_ge,1)]) (.split .h5 1 (.split .s4 3 (.leaf [(.sum1_le,42),(.mask_ge 0,6),(.mask_ge 1,6),(.mask_ge 2,6),(.mask_ge 3,6),(.h5_le,32),(.egS4 3 1,5),(.dT_ge,6),(.tr_ge 0,46),(.tr_ge 1,46),(.tr_ge 2,46),(.tr_ge 3,46),(.ch1 m16,1)]) (.split .s4 4 (.leaf [(.sum1_le,168),(.mask_ge 0,24),(.mask_ge 1,24),(.mask_ge 2,24),(.mask_ge 3,24),(.h5_le,24),(.s4_ge,160),(.grH4 4,3),(.egS4 4 1,19),(.dT_ge,24),(.tr_ge 0,24),(.tr_ge 1,24),(.tr_ge 2,24),(.tr_ge 3,24)]) (.leaf [(.sum1_le,19),(.mask_ge 0,3),(.mask_ge 1,3),(.mask_ge 2,3),(.mask_ge 3,3),(.z_le,2),(.grH5 1,1),(.k4_le,3),(.s4_ge,9),(.dT_ge,3),(.tr_ge 0,3),(.tr_ge 1,3),(.tr_ge 2,3),(.tr_ge 3,3)]))) (.split .z 2 (.split .s4 4 (.split .s4 1 (.leaf [(.s4_le,2),(.tr_ge 0,1),(.tr_ge 1,1),(.tr_ge 2,1),(.tr_ge 3,1)]) (.split .k4 1 (.split .h5 3 (.split .h4 3 (.split .s4 2 (.leaf [(.k4_le,1),(.s4_le,1),(.tr_ge 0,1),(.tr_ge 1,1),(.tr_ge 2,1),(.tr_ge 3,1)]) (.split .h5 2 (.split .z 1 (.split .s4 3 (.leaf [(.sum1_le,50),(.mask_ge 0,10),(.mask_ge 1,10),(.mask_ge 2,10),(.mask_ge 3,10),(.h5_le,6),(.k4_ge,1),(.s4_ge,29),(.z_le,8),(.grH4 3,1),(.egS4 3 1,5),(.dT_ge,6),(.tr_ge 0,22),(.tr_ge 1,22),(.tr_ge 2,22),(.tr_ge 3,22)]) (.leaf [(.sum1_le,15),(.mask_ge 0,3),(.mask_ge 1,3),(.mask_ge 2,3),(.mask_ge 3,3),(.h5_le,2),(.k4_le,2),(.s4_ge,12),(.z_le,3),(.egS4 4 1,1),(.dT_ge,2),(.tr_ge 0,2),(.tr_ge 1,2),(.tr_ge 2,2),(.tr_ge 3,2)])) (.leaf [(.sum1_le,53),(.mask_ge 0,8),(.mask_ge 1,8),(.mask_ge 2,8),(.mask_ge 3,8),(.z_le,3),(.h5_ge,4),(.k4_le,8),(.grH5 2,2),(.egS4 4 1,3),(.dT_ge,8),(.tr_ge 0,45),(.tr_ge 1,45),(.tr_ge 2,45),(.tr_ge 3,45)])) (.split .z 1 (.split .s4 3 (.leaf [(.sum1_le,127),(.mask_ge 0,20),(.mask_ge 1,20),(.mask_ge 2,20),(.mask_ge 3,20),(.h5_ge,6),(.k4_le,1),(.s4_ge,55),(.z_le,7),(.grH4 3,2),(.grH5 3,3),(.egS4 3 1,10),(.dT_ge,18),(.dn_ge,3),(.tr_ge 0,50),(.tr_ge 1,50),(.tr_ge 2,50),(.tr_ge 3,50)]) (.leaf [(.sum1_le,39),(.mask_ge 0,6),(.mask_ge 1,6),(.mask_ge 2,6),(.mask_ge 3,6),(.h5_ge,2),(.k4_le,6),(.s4_ge,25),(.z_le,3),(.grH5 3,1),(.egS4 4 1,2),(.dT_ge,6),(.tr_ge 0,6),(.tr_ge 1,6),(.tr_ge 2,6),(.tr_ge 3,6)])) (.leaf [(.sum1_le,1),(.z_ge,1),(.h5_ge,1),(.tr_ge 0,1),(.tr_ge 1,1),(.tr_ge 2,1),(.tr_ge 3,1)])))) (.leaf [(.sum1_le,909),(.mask_ge 0,120),(.mask_ge 1,154),(.mask_ge 2,154),(.mask_ge 3,120),(.h4_ge,94),(.k4_le,214),(.grH5 3,17),(.egS4 4 1,43),(.dT_ge,120),(.tr_ge 0,754),(.tr_ge 1,789),(.tr_ge 2,789),(.tr_ge 3,754)])) (.leaf [(.sum1_le,63),(.mask_ge 0,9),(.mask_ge 1,9),(.mask_ge 2,9),(.mask_ge 3,9),(.h5_ge,7),(.k4_le,9),(.egS4 4 1,4),(.dT_ge,9),(.tr_ge 0,53),(.tr_ge 1,53),(.tr_ge 2,53),(.tr_ge 3,53),(.ch1 m32,2)])) (.split .h4 2 (.leaf [(.sum1_le,294),(.mask_ge 0,54),(.mask_ge 1,54),(.mask_ge 2,54),(.mask_ge 3,54),(.k4_ge,280),(.grH4 2,48),(.grH5 4,1),(.egS4 4 2,5),(.dT_ge,26),(.tr_ge 0,116),(.tr_ge 1,116),(.tr_ge 2,116),(.tr_ge 3,116)]) (.split .z 0 (.leaf [(.sum1_le,80),(.mask_ge 0,16),(.mask_ge 1,16),(.mask_ge 2,16),(.mask_ge 3,16),(.k4_ge,32),(.grH4 4,5),(.egS4 4 2,2),(.dT_ge,10),(.dn_ge,2),(.tr_ge 0,32),(.tr_ge 1,32),(.tr_ge 2,32),(.tr_ge 3,32),(.ch1 m32,1)]) (.split .z 1 (.leaf [(.sum1_le,13),(.mask_ge 0,2),(.mask_ge 1,2),(.mask_ge 2,2),(.mask_ge 3,2),(.z_le,1),(.egS4 4 2,1),(.dT_ge,2),(.dn_ge,1),(.tr_ge 0,9),(.tr_ge 1,9),(.tr_ge 2,9),(.tr_ge 3,9)]) (.leaf [(.k4_ge,1)])))))) (.leaf [(.sum1_le,51),(.mask_ge 0,9),(.mask_ge 1,9),(.mask_ge 2,9),(.mask_ge 3,9),(.z_le,9),(.grH5 4,1),(.k4_le,8),(.s4_ge,22),(.dT_ge,8),(.tr_ge 0,8),(.tr_ge 1,8),(.tr_ge 2,8),(.tr_ge 3,8)])) (.leaf [(.sum1_le,1),(.z_ge,1),(.h5_ge,1),(.tr_ge 0,1),(.tr_ge 1,1),(.tr_ge 2,1),(.tr_ge 3,1)]))))))) (.leaf [(.sum1_le,22),(.mask_ge 0,4),(.mask_ge 1,4),(.mask_ge 2,5),(.mask_ge 3,5),(.grH4 4,3),(.k4_ge,24),(.dT_ge,1),(.dn_ge,1),(.tr_ge 0,1),(.tr_ge 1,1),(.tr_ge 2,2),(.tr_ge 3,2)])) (.leaf [(.sum1_le,1),(.mask_ge 0,1),(.a0_ge,1),(.tr_ge 0,1)])) (.leaf [(.sum1_le,1),(.h4_ge,1),(.tr_ge 0,1),(.tr_ge 1,1),(.tr_ge 2,1),(.tr_ge 3,1)])) (.leaf [(.tr_ge 0,1)])
private def tree_o0_c1 : CertTree := .split .z 3 (.split .h4 4 (.split .a0 4 (.split .a1 4 (.split .k4 2 (.split .h5 0 (.split .s4 4 (.leaf [(.sum1_le,360),(.mask_ge 0,51),(.mask_ge 1,51),(.mask_ge 2,51),(.mask_ge 3,51),(.grH4 4,6),(.egS4 4 0,41),(.dT_ge,51),(.tr_ge 0,394),(.tr_ge 1,394),(.tr_ge 2,394),(.tr_ge 3,394)]) (.leaf [(.sum1_le,6),(.mask_ge 0,1),(.mask_ge 1,1),(.mask_ge 2,1),(.mask_ge 3,1),(.z_le,1),(.k4_le,1),(.s4_ge,3),(.dT_ge,1),(.tr_ge 0,1),(.tr_ge 1,1),(.tr_ge 2,1),(.tr_ge 3,1)])) (.split .h4 0 (.contraH5) (.split .h4 1 (.split .s4 3 (.leaf [(.sum1_le,70),(.mask_ge 0,10),(.mask_ge 1,10),(.mask_ge 2,10),(.mask_ge 3,10),(.h4_le,36),(.grH4 1,2),(.egS4 3 0,7),(.dT_ge,10),(.dn_ge,2),(.tr_ge 0,66),(.tr_ge 1,66),(.tr_ge 2,66),(.tr_ge 3,66),(.ch1 m32,1)]) (.split .s4 4 (.leaf [(.sum1_le,210),(.mask_ge 0,30),(.mask_ge 1,30),(.mask_ge 2,30),(.mask_ge 3,30),(.h4_le,24),(.s4_ge,188),(.grH5 4,3),(.egS4 4 0,23),(.dT_ge,30),(.dn_ge,6),(.tr_ge 0,24),(.tr_ge 1,24),(.tr_ge 2,24),(.tr_ge 3,24)]) (.leaf [(.sum1_le,51),(.mask_ge 0,8),(.mask_ge 1,8),(.mask_ge 2,8),(.mask_ge 3,8),(.z_le,5),(.grH4 1,2),(.grH5 4,1),(.s4_ge,21),(.dT_ge,8),(.tr_ge 0,8),(.tr_ge 1,8),(.tr_ge 2,8),(.tr_ge 3,8)]))) (.split .z 2 (.split .s4 4 (.split .h4 3 (.split .k4 0 (.leaf [(.sum1_le,104),(.mask_ge 0,16),(.mask_ge 1,16),(.mask_ge 2,16),(.mask_ge 3,16),(.z_le,8),(.egS4 4 0,7),(.dT_ge,16),(.dn_ge,8),(.tr_ge 0,72),(.tr_ge 1,72),(.tr_ge 2,72),(.tr_ge 3,72),(.ch1 m32,1)]) (.split .h4 2 (.split .s4 2 (.leaf [(.sum1_le,22),(.mask_ge 0,4),(.mask_ge 1,4),(.mask_ge 2,4),(.mask_ge 3,4),(.h4_ge,5),(.grH4 2,3),(.s4_le,16),(.dT_ge,2),(.dn_ge,2),(.tr_ge 0,20),(.tr_ge 1,20),(.tr_ge 2,20),(.tr_ge 3,20)]) (.split .s4 3 (.leaf [(.sum1_le,250),(.mask_ge 0,37),(.mask_ge 1,37),(.mask_ge 2,37),(.mask_ge 3,37),(.h4_ge,24),(.s4_ge,112),(.grH4 2,8),(.grH5 4,3),(.egS4 3 1,21),(.dT_ge,34),(.dn_ge,10),(.tr_ge 0,93),(.tr_ge 1,93),(.tr_ge 2,93),(.tr_ge 3,93)]) (.split .k4 1 (.leaf [(.sum1_le,104),(.mask_ge 0,16),(.mask_ge 1,16),(.mask_ge 2,16),(.mask_ge 3,16),(.k4_le,8),(.s4_ge,64),(.z_le,8),(.grH5 4,1),(.egS4 4 1,7),(.dT_ge,16),(.dn_ge,8),(.tr_ge 0,8),(.tr_ge 1,8),(.tr_ge 2,8),(.tr_ge 3,8)]) (.leaf [(.sum1_le,13),(.mask_ge 0,2),(.mask_ge 1,2),(.mask_ge 2,2),(.mask_ge 3,2),(.s4_ge,9),(.z_le,1),(.egS4 4 2,1),(.dT_ge,2),(.dn_ge,1)])))) (.split .s4 2 (.leaf [(.sum1_le,74),(.mask_ge 0,11),(.mask_ge 1,11),(.mask_ge 2,11),(.mask_ge 3,11),(.h4_ge,16),(.grH4 3,7),(.grH5 4,1),(.s4_le,24),(.egS4 2 1,2),(.dT_ge,10),(.dn_ge,2),(.tr_ge 0,54),(.tr_ge 1,54),(.tr_ge 2,54),(.tr_ge 3,54)]) (.split .z 1 (.split .z 0 (.leaf [(.sum1_le,107),(.mask_ge 0,21),(.mask_ge 1,21),(.mask_ge 2,21),(.mask_ge 3,21),(.h4_le,8),(.s4_ge,12),(.dT_ge,16),(.dn_ge,8),(.tr_ge 0,30),(.tr_ge 1,30),(.tr_ge 2,30),(.tr_ge 3,30),(.ch1 m32,1)]) (.leaf [(.sum1_le,13),(.mask_ge 0,2),(.mask_ge 1,2),(.mask_ge 2,2),(.mask_ge 3,2),(.z_le,1),(.egS4 4 1,1),(.dT_ge,2),(.dn_ge,1),(.tr_ge 0,9),(.tr_ge 1,9),(.tr_ge 2,9),(.tr_ge 3,9)])) (.leaf [(.k4_ge,1)]))))) (.leaf [(.sum1_le,135),(.mask_ge 0,20),(.mask_ge 1,20),(.mask_ge 2,19),(.mask_ge 3,19),(.h4_ge,16),(.grH4 4,2),(.egS4 4 0,6),(.dT_ge,19),(.dn_ge,15),(.tr_ge 0,64),(.tr_ge 1,64),(.tr_ge 2,63),(.tr_ge 3,63),(.ch1 m48,1)])) (.leaf [(.sum1_le,12),(.mask_ge 0,2),(.mask_ge 1,2),(.mask_ge 2,2),(.mask_ge 3,2),(.z_le,2),(.s4_ge,4),(.dT_ge,2),(.dn_ge,1)])) (.leaf [(.sum1_le,1),(.z_ge,1),(.h4_ge,1),(.tr_ge 0,1),(.tr_ge 1,1),(.tr_ge 2,1),(.tr_ge 3,1)]))))) (.leaf [(.sum1_le,72),(.mask_ge 0,10),(.mask_ge 1,10),(.mask_ge 2,10),(.mask_ge 3,10),(.grH4 4,7),(.k4_ge,55),(.dT_ge,10),(.dn_ge,5),(.tr_ge 0,3),(.tr_ge 1,3),(.tr_ge 2,3),(.tr_ge 3,3)])) (.leaf [(.sum1_le,1),(.mask_ge 1,1),(.a1_ge,1),(.tr_ge 1,1)])) (.leaf [(.sum1_le,1),(.mask_ge 2,1),(.a0_ge,1),(.tr_ge 2,1)])) (.leaf [(.sum1_le,1),(.h4_ge,1),(.tr_ge 0,1),(.tr_ge 1,1),(.tr_ge 2,1),(.tr_ge 3,1)])) (.leaf [(.tr_ge 0,1)])
private def tree_o0_c2 : CertTree := .split .z 4 (.split .h4 4 (.split .a0 4 (.split .s4 4 (.split .s4 2 (.leaf [(.sum1_le,9),(.mask_ge 0,2),(.mask_ge 1,1),(.mask_ge 2,1),(.mask_ge 3,2),(.egS4 2 0,1),(.dT_ge,1),(.dn_ge,1),(.tr_ge 0,5),(.tr_ge 1,5),(.tr_ge 2,5),(.tr_ge 3,5)]) (.split .s4 3 (.leaf [(.sum1_le,28),(.mask_ge 0,4),(.mask_ge 1,4),(.mask_ge 2,4),(.mask_ge 3,4),(.s4_ge,12),(.egS4 3 0,2),(.dT_ge,4),(.dn_ge,3),(.tr_ge 0,6),(.tr_ge 1,6),(.tr_ge 2,6),(.tr_ge 3,6)]) (.leaf [(.sum1_le,28),(.mask_ge 0,4),(.mask_ge 1,4),(.mask_ge 2,4),(.mask_ge 3,4),(.s4_ge,18),(.egS4 4 0,2),(.dT_ge,4),(.dn_ge,3)]))) (.leaf [(.sum1_le,7),(.mask_ge 0,1),(.mask_ge 1,1),(.mask_ge 2,1),(.mask_ge 3,1),(.s4_ge,2),(.dT_ge,1),(.dn_ge,1)])) (.leaf [(.sum1_le,1),(.mask_ge 2,1),(.a0_ge,1),(.tr_ge 2,1)])) (.leaf [(.sum1_le,7),(.mask_ge 0,1),(.mask_ge 1,1),(.mask_ge 2,1),(.mask_ge 3,1),(.h4_ge,1),(.dT_ge,1),(.dn_ge,1),(.tr_ge 0,2),(.tr_ge 1,2),(.tr_ge 2,2),(.tr_ge 3,2)])) (.leaf [(.tr_ge 0,1)])
private def tree_o0_c3 : CertTree := .split .z 2 (.split .h4 4 (.split .a0 4 (.split .s4 4 (.split .k4 2 (.split .s4 1 (.leaf [(.s4_le,3),(.tr_ge 0,1),(.tr_ge 1,1),(.tr_ge 2,1),(.tr_ge 3,1)]) (.split .k4 0 (.leaf [(.sum1_le,25),(.mask_ge 0,4),(.mask_ge 1,4),(.mask_ge 2,4),(.mask_ge 3,4),(.z_le,3),(.dT_ge,4),(.bno 0,3),(.bno 1,2),(.bno 2,3),(.bno 3,3),(.tr_ge 0,13),(.tr_ge 1,13),(.tr_ge 2,13),(.tr_ge 3,13),(.ch2 m32,1),(.eb m39,13),(.eb m43,13),(.eb m45,13),(.eb m46,13)]) (.split .h5 2 (.split .h5 0 (.leaf [(.sum1_le,1158),(.mask_ge 0,165),(.mask_ge 1,165),(.mask_ge 2,165),(.mask_ge 3,165),(.grH4 4,69),(.egS4 4 1,97),(.dT_ge,165),(.bno 0,239),(.bno 1,239),(.bno 2,239),(.bno 3,239),(.tr_ge 0,938),(.tr_ge 1,938),(.tr_ge 2,938),(.tr_ge 3,938),(.eb m19,57),(.eb m21,57),(.eb m22,57),(.eb m23,824),(.eb m25,57),(.eb m26,57),(.eb m27,824),(.eb m28,57),(.eb m29,824),(.eb m30,824)]) (.split .s4 3 (.split .h5 1 (.split .a1 0 (.leaf [(.sum1_le,136),(.mask_ge 0,25),(.mask_ge 1,17),(.mask_ge 2,25),(.mask_ge 3,17),(.h5_ge,17),(.grH4 4,8),(.grH5 1,17),(.egS4 3 1,8),(.dT_ge,17),(.bR1,7),(.bno 0,30),(.bno 1,25),(.bno 2,30),(.bno 3,8),(.tr_ge 0,141),(.tr_ge 1,41),(.tr_ge 2,141),(.tr_ge 3,24),(.ch1 m19,1),(.eb m18,3),(.eb m19,16),(.eb m33,3),(.eb m35,13)]) (.split .s4 2 (.split .k4 1 (.leaf [(.sum1_le,32),(.mask_ge 0,5),(.mask_ge 1,5),(.mask_ge 2,5),(.mask_ge 3,5),(.h5_ge,2),(.k4_le,9),(.s4_ge,16),(.grH5 1,2),(.egS4 2 1,4),(.dT_ge,4),(.bno 0,7),(.bno 1,7),(.bno 2,7),(.bno 3,7),(.tr_ge 0,13),(.tr_ge 1,13),(.tr_ge 2,13),(.tr_ge 3,13),(.ch2 m53,1),(.ch2 m54,1),(.ch2 m57,1),(.ch2 m58,1)]) (.leaf [(.sum1_le,48),(.mask_ge 0,7),(.mask_ge 1,7),(.mask_ge 2,7),(.mask_ge 3,7),(.h5_le,1),(.k4_ge,34),(.grH5 1,1),(.egS4 2 2,7),(.dT_ge,6),(.bno 0,4),(.bno 1,4),(.bno 2,4),(.bno 3,4),(.tr_ge 0,19),(.tr_ge 1,19),(.tr_ge 2,19),(.tr_ge 3,19),(.ch1 m22,2),(.ch1 m25,2),(.ch1 m53,1),(.ch1 m58,1),(.eb m16,6)])) (.leaf [(.sum1_le,210),(.mask_ge 0,30),(.mask_ge 1,30),(.mask_ge 2,30),(.mask_ge 3,30),(.h5_le,35),(.s4_ge,172),(.grH4 4,5),(.k4_ge,10),(.egS4 3 1,25),(.dT_ge,30),(.bno 0,14),(.bno 1,14),(.bno 2,14),(.bno 3,14),(.tr_ge 0,51),(.tr_ge 1,51),(.tr_ge 2,51),(.tr_ge 3,51),(.eb m21,5),(.eb m26,5),(.eb m38,5),(.eb m41,5)]))) (.split .h4 1 (.contraH5) (.split .z 1 (.split .h4 3 (.split .a1 0 (.leaf [(.sum1_le,38),(.mask_ge 0,8),(.mask_ge 1,5),(.mask_ge 2,8),(.mask_ge 3,8),(.h5_ge,1),(.z_le,6),(.h4_ge,1),(.grH4 3,2),(.grH5 2,2),(.k4_ge,1),(.egS4 3 1,1),(.dT_ge,5),(.bno 0,7),(.bno 1,6),(.bno 2,7),(.bno 3,4),(.tr_ge 0,30),(.tr_ge 1,6),(.tr_ge 2,30),(.tr_ge 3,6),(.ch2 m51,1),(.eb m35,1)]) (.split .s4 2 (.split .z 0 (.leaf [(.sum1_le,74),(.mask_ge 0,15),(.mask_ge 1,15),(.mask_ge 2,15),(.mask_ge 3,15),(.h5_le,9),(.s4_ge,33),(.h4_le,1),(.grH4 3,1),(.egS4 2 1,7),(.dT_ge,9),(.dn_ge,1),(.bR1,6),(.bno 0,9),(.bno 1,9),(.bno 2,9),(.bno 3,9),(.tr_ge 0,23),(.tr_ge 1,23),(.tr_ge 2,23),(.tr_ge 3,23),(.ch2 m53,4),(.ch2 m58,4)]) (.leaf [(.s4_le,9),(.bno 0,2),(.bno 1,2),(.bno 2,2),(.bno 3,2),(.tr_ge 0,3),(.tr_ge 1,3),(.tr_ge 2,3),(.tr_ge 3,3)])) (.split .z 0 (.leaf [(.sum1_le,9),(.mask_ge 0,2),(.mask_ge 1,2),(.mask_ge 2,2),(.mask_ge 3,2),(.h5_le,1),(.s4_ge,8),(.h4_le,1),(.egS4 3 1,1),(.dT_ge,1),(.tr_ge 0,2),(.tr_ge 1,2),(.tr_ge 2,2),(.tr_ge 3,2)]) (.leaf [(.sum1_le,10612),(.mask_ge 0,1276),(.mask_ge 1,2953),(.mask_ge 2,2953),(.mask_ge 3,1276),(.z_le,1676),(.h5_le,1241),(.s4_ge,6011),(.grH4 3,212),(.grH5 2,6),(.k4_ge,206),(.egS4 3 1,1059),(.dT_ge,1276),(.bno 0,504),(.bno 1,2180),(.bno 2,2180),(.bno 3,504),(.tr_ge 0,3114),(.tr_ge 1,3114),(.tr_ge 2,3114),(.tr_ge 3,3114),(.ch1 m38,12),(.ch1 m41,12),(.eb m37,29),(.eb m42,29)])))) (.leaf [(.sum1_le,3795),(.mask_ge 0,572),(.mask_ge 1,572),(.mask_ge 2,796),(.mask_ge 3,796),(.h5_ge,137),(.z_le,398),(.grH4 4,44),(.grH5 2,224),(.k4_ge,298),(.egS4 3 1,218),(.dT_ge,485),(.bno 0,765),(.bno 1,765),(.bno 2,989),(.bno 3,989),(.tr_ge 0,1892),(.tr_ge 1,1892),(.tr_ge 2,1892),(.tr_ge 3,1892),(.ch1 m37,81),(.ch1 m38,6),(.ch1 m41,6),(.ch1 m42,81),(.eb m38,34),(.eb m41,34)])) (.leaf [(.s4_le,1),(.tr_ge 0,1),(.tr_ge 1,1),(.tr_ge 2,1),(.tr_ge 3,1)])))) (.leaf [(.sum1_le,9849),(.mask_ge 0,1415),(.mask_ge 1,1415),(.mask_ge 2,1415),(.mask_ge 3,1415),(.s4_ge,7485),(.z_le,59),(.grH4 4,177),(.grH5 2,236),(.egS4 4 1,944),(.dT_ge,1415),(.bno 0,356),(.bno 1,356),(.bno 2,356),(.bno 3,356),(.tr_ge 0,2128),(.tr_ge 1,2128),(.tr_ge 2,2128),(.tr_ge 3,2128),(.eb m10,213),(.eb m21,305),(.eb m26,92),(.eb m37,213),(.eb m38,33),(.eb m41,33)]))) (.split .z 1 (.split .s4 2 (.leaf [(.sum1_le,14),(.mask_ge 0,2),(.mask_ge 1,2),(.mask_ge 2,2),(.mask_ge 3,2),(.s4_le,11),(.egS4 2 1,2),(.dT_ge,2),(.bno 0,6),(.bno 1,6),(.bno 2,6),(.bno 3,6),(.tr_ge 0,11),(.tr_ge 1,11),(.tr_ge 2,11),(.tr_ge 3,11)]) (.split .s4 3 (.split .z 0 (.leaf [(.sum1_le,325),(.mask_ge 0,50),(.mask_ge 1,50),(.mask_ge 2,50),(.mask_ge 3,50),(.s4_ge,152),(.egS4 3 1,25),(.dT_ge,50),(.dn_ge,25),(.bno 0,24),(.bno 1,24),(.bno 2,24),(.bno 3,24),(.tr_ge 0,51),(.tr_ge 1,51),(.tr_ge 2,51),(.tr_ge 3,51),(.eb m22,5),(.eb m25,5),(.eb m38,5),(.eb m41,5)]) (.leaf [(.sum1_le,308),(.mask_ge 0,50),(.mask_ge 1,50),(.mask_ge 2,50),(.mask_ge 3,50),(.z_le,25),(.s4_ge,143),(.grH5 4,3),(.egS4 3 1,25),(.dT_ge,44),(.dn_ge,13),(.bno 0,32),(.bno 1,32),(.bno 2,32),(.bno 3,32),(.tr_ge 0,77),(.tr_ge 1,77),(.tr_ge 2,77),(.tr_ge 3,77),(.ch1 m16,3),(.ch1 m21,6),(.ch1 m26,6),(.eb m22,5),(.eb m25,5)])) (.leaf [(.sum1_le,997),(.mask_ge 0,153),(.mask_ge 1,153),(.mask_ge 2,153),(.mask_ge 3,153),(.s4_ge,560),(.z_le,77),(.egS4 4 1,77),(.dT_ge,153),(.dn_ge,77),(.bno 0,27),(.bno 1,27),(.bno 2,27),(.bno 3,27),(.tr_ge 0,130),(.tr_ge 1,130),(.tr_ge 2,130),(.tr_ge 3,130),(.eb m6,15),(.eb m9,15),(.eb m21,15),(.eb m26,15),(.eb m38,15),(.eb m41,15)]))) (.leaf [(.sum1_le,39),(.mask_ge 0,4),(.mask_ge 1,4),(.mask_ge 2,4),(.mask_ge 3,4),(.z_ge,11),(.grH4 4,2),(.h5_ge,13),(.dT_ge,4),(.bno 0,6),(.bno 1,6),(.bno 2,6),(.bno 3,6),(.tr_ge 0,23),(.tr_ge 1,23),(.tr_ge 2,23),(.tr_ge 3,23),(.eb m17,1),(.eb m20,1),(.eb m21,22),(.eb m26,23)]))))) (.leaf [(.sum1_le,86),(.mask_ge 0,12),(.mask_ge 1,12),(.mask_ge 2,12),(.mask_ge 3,12),(.grH4 4,6),(.k4_ge,58),(.egS4 4 3,2),(.dT_ge,12),(.dn_ge,6),(.bno 0,3),(.bno 1,3),(.bno 2,3),(.bno 3,3),(.tr_ge 0,11),(.tr_ge 1,11),(.tr_ge 2,11),(.tr_ge 3,11),(.eb m16,1),(.eb m17,1),(.eb m22,1),(.eb m24,1),(.eb m38,2),(.eb m41,2)])) (.leaf [(.sum1_le,4104),(.mask_ge 0,681),(.mask_ge 1,681),(.mask_ge 2,681),(.mask_ge 3,681),(.z_le,663),(.grH4 4,9),(.s4_ge,1320),(.dT_ge,681),(.bno 0,30),(.bno 1,30),(.bno 2,30),(.bno 3,30),(.tr_ge 0,741),(.tr_ge 1,741),(.tr_ge 2,741),(.tr_ge 3,741),(.ch1 m32,9),(.ch1 m54,22),(.ch1 m57,22),(.eb m21,120),(.eb m26,120),(.eb m38,111),(.eb m41,111)])) (.leaf [(.sum1_le,1),(.mask_ge 2,1),(.a0_ge,1)])) (.leaf [(.sum1_le,51),(.mask_ge 0,8),(.mask_ge 1,8),(.mask_ge 2,8),(.mask_ge 3,8),(.h4_ge,8),(.dT_ge,6),(.bno 0,6),(.bno 1,6),(.bno 2,6),(.bno 3,6),(.tr_ge 0,28),(.tr_ge 1,28),(.tr_ge 2,28),(.tr_ge 3,28),(.ch1 m32,2),(.eb m35,1),(.eb m37,1),(.eb m38,1),(.eb m39,26),(.eb m41,1),(.eb m42,1),(.eb m43,26),(.eb m44,1),(.eb m45,26),(.eb m46,26)])) (.leaf [(.sum1_le,1),(.z_ge,1),(.bno 0,1),(.bno 1,1),(.tr_ge 0,1),(.tr_ge 1,1),(.tr_ge 2,1),(.tr_ge 3,1)])
private def tree_o0_c4 : CertTree := .split .z 2 (.split .h4 4 (.split .a0 4 (.split .a1 4 (.split .s4 4 (.split .s4 1 (.leaf [(.s4_le,3),(.tr_ge 0,1),(.tr_ge 1,1),(.tr_ge 2,1),(.tr_ge 3,1)]) (.split .k4 2 (.split .s4 3 (.split .s4 2 (.split .h4 2 (.split .z 0 (.leaf [(.sum1_le,760),(.mask_ge 0,153),(.mask_ge 1,153),(.mask_ge 2,153),(.mask_ge 3,153),(.s4_ge,294),(.h4_le,97),(.egS4 2 0,58),(.dT_ge,97),(.dn_ge,32),(.bno 0,94),(.bno 1,94),(.bno 2,94),(.bno 3,94),(.tr_ge 0,191),(.tr_ge 1,191),(.tr_ge 2,191),(.tr_ge 3,191),(.ch1 m32,7),(.ch1 m38,2),(.ch1 m41,2),(.ch1 m53,31),(.ch1 m58,31),(.eb m32,3),(.eb m37,1),(.eb m42,1)]) (.split .z 1 (.split .h4 1 (.leaf [(.sum1_le,115),(.mask_ge 0,22),(.mask_ge 1,22),(.mask_ge 2,23),(.mask_ge 3,23),(.z_le,20),(.s4_ge,46),(.h4_le,13),(.egS4 2 0,9),(.dT_ge,15),(.dn_ge,5),(.bno 0,14),(.bno 1,14),(.bno 2,15),(.bno 3,15),(.tr_ge 0,28),(.tr_ge 1,28),(.tr_ge 2,28),(.tr_ge 3,28),(.ch2 m32,1),(.ch2 m54,5),(.ch2 m57,5)]) (.leaf [(.sum1_le,13),(.mask_ge 0,2),(.mask_ge 1,2),(.mask_ge 2,2),(.mask_ge 3,2),(.z_le,1),(.s4_le,7),(.egS4 2 0,1),(.dT_ge,2),(.dn_ge,1),(.bno 0,4),(.bno 1,4),(.bno 2,4),(.bno 3,4),(.tr_ge 0,6),(.tr_ge 1,6),(.tr_ge 2,6),(.tr_ge 3,6)])) (.leaf [(.sum1_le,8),(.z_ge,8),(.egS4 2 0,4),(.bno 0,6),(.bno 1,6),(.bno 2,6),(.bno 3,6),(.tr_ge 0,9),(.tr_ge 1,9),(.tr_ge 2,9),(.tr_ge 3,9)]))) (.leaf [(.sum1_le,18),(.mask_ge 0,4),(.mask_ge 1,4),(.mask_ge 2,2),(.mask_ge 3,2),(.s4_le,3),(.egS4 2 0,2),(.dT_ge,2),(.dn_ge,2),(.bno 0,6),(.bno 1,6),(.bno 2,4),(.bno 3,4),(.tr_ge 0,7),(.tr_ge 1,7),(.tr_ge 2,7),(.tr_ge 3,7)])) (.leaf [(.sum1_le,767),(.mask_ge 0,118),(.mask_ge 1,118),(.mask_ge 2,118),(.mask_ge 3,118),(.s4_ge,424),(.z_le,59),(.egS4 3 0,59),(.dT_ge,118),(.dn_ge,59),(.bno 0,24),(.bno 1,24),(.bno 2,24),(.bno 3,24),(.tr_ge 0,102),(.tr_ge 1,102),(.tr_ge 2,102),(.tr_ge 3,102),(.eb m21,22),(.eb m26,22),(.eb m38,22),(.eb m41,22)])) (.leaf [(.sum1_le,3364),(.mask_ge 0,517),(.mask_ge 1,517),(.mask_ge 2,517),(.mask_ge 3,517),(.s4_ge,1890),(.z_le,259),(.egS4 4 0,259),(.dT_ge,517),(.dn_ge,259),(.bno 0,90),(.bno 1,90),(.bno 2,90),(.bno 3,90),(.tr_ge 0,439),(.tr_ge 1,439),(.tr_ge 2,439),(.tr_ge 3,439),(.eb m6,9),(.eb m21,92),(.eb m25,9),(.eb m26,92),(.eb m38,92),(.eb m41,101)])) (.leaf [(.sum1_le,58),(.mask_ge 0,8),(.mask_ge 1,8),(.mask_ge 2,8),(.mask_ge 3,8),(.grH4 4,5),(.k4_ge,40),(.egS4 4 3,1),(.dT_ge,8),(.dn_ge,4),(.bno 0,1),(.bno 1,1),(.bno 2,1),(.bno 3,1),(.tr_ge 0,7),(.tr_ge 1,7),(.tr_ge 2,7),(.tr_ge 3,7),(.eb m37,2),(.eb m42,2)]))) (.leaf [(.sum1_le,204),(.mask_ge 0,34),(.mask_ge 1,34),(.mask_ge 2,34),(.mask_ge 3,34),(.z_le,34),(.s4_ge,48),(.dT_ge,34),(.dn_ge,17),(.bno 0,1),(.bno 1,1),(.bno 2,1),(.bno 3,1),(.tr_ge 0,20),(.tr_ge 1,20),(.tr_ge 2,20),(.tr_ge 3,20),(.eb m6,1),(.eb m22,5),(.eb m25,6),(.eb m38,5),(.eb m41,6)])) (.leaf [(.sum1_le,1),(.mask_ge 3,1),(.a1_ge,1)])) (.leaf [(.sum1_le,1),(.mask_ge 0,1),(.a0_ge,1)])) (.leaf [(.sum1_le,7),(.mask_ge 0,1),(.mask_ge 1,1),(.mask_ge 2,1),(.mask_ge 3,1),(.h4_ge,1),(.dT_ge,1),(.dn_ge,1),(.bno 1,1),(.bno 2,1),(.bno 3,1),(.tr_ge 0,1),(.tr_ge 1,1),(.tr_ge 3,1),(.eb m39,1),(.eb m43,1)])) (.leaf [(.sum1_le,1),(.z_ge,1),(.bno 0,1),(.bno 1,1),(.tr_ge 0,1),(.tr_ge 1,1),(.tr_ge 2,1),(.tr_ge 3,1)])
private def tree_o0_c5 : CertTree := .split .z 3 (.split .h4 4 (.split .a0 4 (.split .s4 4 (.split .s4 1 (.leaf [(.s4_le,3),(.tr_ge 0,1),(.tr_ge 1,1),(.tr_ge 2,1),(.tr_ge 3,1)]) (.split .k4 2 (.split .z 2 (.split .h4 0 (.leaf [(.sum1_le,12),(.mask_ge 0,2),(.mask_ge 1,2),(.mask_ge 2,2),(.mask_ge 3,2),(.z_le,2),(.dT_ge,2),(.dn_ge,1),(.bno 0,1),(.bno 2,1),(.tr_ge 0,4),(.tr_ge 1,4),(.tr_ge 2,3),(.tr_ge 3,4),(.eb m35,1),(.eb m37,1),(.eb m38,1),(.eb m39,3),(.eb m41,1),(.eb m42,1),(.eb m43,3),(.eb m45,3),(.eb m46,3)]) (.split .s4 2 (.leaf [(.sum1_le,37),(.mask_ge 0,6),(.mask_ge 1,5),(.mask_ge 2,5),(.mask_ge 3,6),(.s4_ge,22),(.egS4 2 0,4),(.dT_ge,5),(.dn_ge,3),(.bno 0,5),(.bno 1,3),(.bno 2,2),(.bno 3,3),(.tr_ge 0,6),(.tr_ge 1,6),(.tr_ge 2,6),(.tr_ge 3,6),(.ch2 m54,1),(.ch2 m57,1)]) (.split .s4 3 (.leaf [(.sum1_le,1485),(.mask_ge 0,228),(.mask_ge 1,228),(.mask_ge 2,228),(.mask_ge 3,228),(.s4_ge,821),(.z_le,114),(.egS4 3 0,114),(.dT_ge,228),(.dn_ge,114),(.bno 0,46),(.bno 1,46),(.bno 2,46),(.bno 3,46),(.tr_ge 0,197),(.tr_ge 1,197),(.tr_ge 2,197),(.tr_ge 3,197),(.eb m21,43),(.eb m26,43),(.eb m37,43),(.eb m42,43)]) (.leaf [(.sum1_le,248),(.mask_ge 0,35),(.mask_ge 1,35),(.mask_ge 2,35),(.mask_ge 3,35),(.s4_ge,138),(.egS4 4 0,18),(.dT_ge,35),(.dn_ge,27),(.bno 0,6),(.bno 1,6),(.bno 2,6),(.bno 3,6),(.tr_ge 0,21),(.tr_ge 1,21),(.tr_ge 2,21),(.tr_ge 3,21),(.eb m5,1),(.eb m10,1),(.eb m21,6),(.eb m26,6),(.eb m38,6),(.eb m41,6)])))) (.leaf [(.sum1_le,1),(.z_ge,1),(.bno 0,1),(.bno 1,1),(.tr_ge 0,1),(.tr_ge 1,1),(.tr_ge 2,1),(.tr_ge 3,1)])) (.leaf [(.sum1_le,45),(.mask_ge 0,4),(.mask_ge 1,4),(.mask_ge 2,4),(.mask_ge 3,4),(.grH4 4,3),(.k4_ge,29),(.egS4 4 3,1),(.dT_ge,8),(.dn_ge,4),(.bno 0,2),(.bno 1,2),(.bno 2,2),(.bno 3,2),(.tr_ge 0,4),(.tr_ge 1,4),(.tr_ge 2,4),(.tr_ge 3,4),(.eb m37,1),(.eb m42,1)]))) (.leaf [(.sum1_le,7),(.mask_ge 0,1),(.mask_ge 1,1),(.mask_ge 2,1),(.mask_ge 3,1),(.s4_ge,2),(.dT_ge,1),(.dn_ge,1)])) (.leaf [(.sum1_le,1),(.mask_ge 2,1),(.a0_ge,1)])) (.leaf [(.sum1_le,21),(.mask_ge 0,3),(.mask_ge 1,3),(.mask_ge 2,3),(.mask_ge 3,3),(.h4_ge,3),(.dT_ge,3),(.dn_ge,3),(.bno 0,1),(.bno 1,1),(.bno 2,1),(.bno 3,1),(.tr_ge 0,5),(.tr_ge 1,5),(.tr_ge 2,5),(.tr_ge 3,5),(.eb m35,1),(.eb m37,1),(.eb m38,1),(.eb m39,6),(.eb m41,1),(.eb m42,1),(.eb m43,6),(.eb m44,1),(.eb m45,6),(.eb m46,6)])) (.leaf [(.bR1,1)])
private def tree_o0_c6 : CertTree := .split .z 2 (.split .h4 4 (.split .a0 4 (.split .a1 4 (.split .s4 3 (.leaf [(.sum1_le,105),(.mask_ge 0,14),(.mask_ge 1,18),(.mask_ge 2,22),(.mask_ge 3,18),(.z_le,9),(.grA1 4,1),(.s4_le,1),(.egS4 3 0,8),(.dT_ge,14),(.dn_ge,1),(.bno 2,25),(.bno 3,66),(.tr_ge 0,71),(.tr_ge 1,71),(.tr_ge 2,30),(.tr_ge 3,71),(.ch2 m48,4),(.ch2 m49,1),(.ch2 m50,1),(.ch2 m53,1),(.ch2 m54,1),(.ch2 m57,1),(.ch2 m58,1)]) (.split .s4 4 (.leaf [(.sum1_le,188),(.mask_ge 0,28),(.mask_ge 1,28),(.mask_ge 2,28),(.mask_ge 3,28),(.s4_ge,132),(.z_le,8),(.grA1 4,2),(.grA0 4,3),(.egS4 4 0,16),(.dT_ge,28),(.dn_ge,8),(.bno 2,47),(.tr_ge 0,20),(.tr_ge 1,20),(.tr_ge 2,20),(.tr_ge 3,20),(.ch1 m12,1),(.ch1 m48,4)]) (.leaf [(.sum1_le,817),(.mask_ge 0,131),(.mask_ge 1,131),(.mask_ge 2,154),(.mask_ge 3,131),(.z_le,126),(.grA1 4,2),(.grA0 4,6),(.s4_ge,276),(.dT_ge,131),(.dn_ge,8),(.bno 2,141),(.tr_ge 0,124),(.tr_ge 1,116),(.tr_ge 2,147),(.tr_ge 3,116),(.ch1 m16,1),(.ch1 m28,8),(.ch1 m32,1),(.ch1 m44,8),(.ch1 m52,8),(.ch1 m56,8)]))) (.leaf [(.sum1_le,1),(.mask_ge 1,1),(.a1_ge,1),(.bno 2,1),(.tr_ge 1,1)])) (.leaf [(.sum1_le,1),(.mask_ge 0,1),(.a0_ge,1),(.tr_ge 0,1)])) (.leaf [(.sum1_le,1),(.h4_ge,1),(.bR1,1),(.tr_ge 0,1),(.tr_ge 1,1),(.tr_ge 3,1)])) (.leaf [(.bno 2,1)])
private def tree_o0_c7 : CertTree := .split .z 2 (.split .h4 4 (.split .a0 4 (.split .a1 2 (.split .s4 3 (.leaf [(.sum1_le,20),(.mask_ge 0,3),(.mask_ge 1,3),(.mask_ge 2,4),(.mask_ge 3,3),(.z_le,2),(.a1_le,1),(.egS4 3 0,1),(.dT_ge,3),(.dn_ge,1),(.bno 3,9),(.tr_ge 0,11),(.tr_ge 1,11),(.tr_ge 2,9),(.tr_ge 3,11),(.ch2 m48,1)]) (.leaf [(.sum1_le,266),(.mask_ge 0,43),(.mask_ge 1,43),(.mask_ge 2,45),(.mask_ge 3,43),(.z_le,37),(.grA1 2,7),(.grA0 4,5),(.grH4 4,3),(.s4_ge,80),(.dT_ge,43),(.dn_ge,19),(.bR1,1),(.bno 2,49),(.tr_ge 0,25),(.tr_ge 1,24),(.tr_ge 2,27),(.tr_ge 3,24),(.ch1 m32,3)])) (.leaf [(.sum1_le,23),(.mask_ge 0,2),(.mask_ge 1,6),(.mask_ge 2,4),(.mask_ge 3,6),(.z_le,1),(.a1_ge,10),(.grA1 8,1),(.dT_ge,2),(.dn_ge,2),(.bno 2,10),(.tr_ge 0,5),(.tr_ge 1,5),(.tr_ge 3,5)])) (.leaf [(.sum1_le,1),(.mask_ge 0,1),(.a0_ge,1),(.tr_ge 0,1)])) (.leaf [(.sum1_le,7),(.mask_ge 0,1),(.mask_ge 1,1),(.mask_ge 2,1),(.mask_ge 3,1),(.h4_ge,1),(.dT_ge,1),(.dn_ge,1),(.bR1,2),(.tr_ge 0,2),(.tr_ge 1,2),(.tr_ge 2,1),(.tr_ge 3,2)])) (.leaf [(.bno 2,1)])
private def tree_o0_c8 : CertTree := .split .z 2 (.split .h4 4 (.split .a0 4 (.split .a1 2 (.split .s4 3 (.leaf [(.sum1_le,20),(.mask_ge 0,3),(.mask_ge 1,3),(.mask_ge 2,4),(.mask_ge 3,3),(.z_le,2),(.a1_le,1),(.egS4 3 0,1),(.dT_ge,3),(.dn_ge,1),(.bno 2,7),(.tr_ge 0,11),(.tr_ge 1,11),(.tr_ge 2,11),(.tr_ge 3,11),(.ch2 m48,1)]) (.leaf [(.sum1_le,266),(.mask_ge 0,43),(.mask_ge 1,43),(.mask_ge 2,45),(.mask_ge 3,43),(.z_le,37),(.grA1 2,7),(.grA0 4,5),(.grH4 4,3),(.s4_ge,80),(.dT_ge,43),(.dn_ge,19),(.bR1,1),(.bno 2,49),(.tr_ge 0,25),(.tr_ge 1,24),(.tr_ge 2,27),(.tr_ge 3,24),(.ch1 m32,3)])) (.leaf [(.sum1_le,23),(.mask_ge 0,2),(.mask_ge 1,6),(.mask_ge 2,4),(.mask_ge 3,6),(.z_le,1),(.a1_ge,10),(.grA1 8,1),(.dT_ge,2),(.dn_ge,2),(.bno 2,10),(.tr_ge 0,5),(.tr_ge 1,5),(.tr_ge 3,5)])) (.leaf [(.sum1_le,1),(.mask_ge 0,1),(.a0_ge,1),(.tr_ge 0,1)])) (.leaf [(.sum1_le,7),(.mask_ge 0,1),(.mask_ge 1,1),(.mask_ge 2,1),(.mask_ge 3,1),(.h4_ge,1),(.dT_ge,1),(.dn_ge,1),(.bR1,2),(.tr_ge 0,2),(.tr_ge 1,2),(.tr_ge 2,1),(.tr_ge 3,2)])) (.leaf [(.bno 2,1)])
private def tree_o0_c9 : CertTree := .split .h4 1 (.leaf [(.sum1_le,99),(.mask_ge 0,14),(.mask_ge 1,14),(.mask_ge 2,15),(.mask_ge 3,14),(.grH4 1,2),(.dT_ge,14),(.dn_ge,13),(.bno 2,30),(.tr_ge 0,29),(.tr_ge 1,26),(.tr_ge 2,18),(.tr_ge 3,26),(.ch2 m44,1)]) (.leaf [(.sum1_le,1535),(.mask_ge 0,217),(.mask_ge 1,220),(.mask_ge 2,224),(.mask_ge 3,220),(.h4_ge,248),(.grH4 8,33),(.dT_ge,217),(.dn_ge,200),(.bR1,311),(.bno 2,183),(.tr_ge 0,329),(.tr_ge 1,329),(.tr_ge 2,84),(.tr_ge 3,329),(.ch1 m32,8),(.ch1 m44,1)])
private def tree_o0_c10 : CertTree := .split .z 3 (.split .h4 4 (.split .a0 4 (.split .a1 4 (.split .s4 3 (.leaf [(.sum1_le,21),(.mask_ge 0,3),(.mask_ge 1,3),(.mask_ge 2,3),(.mask_ge 3,3),(.egS4 3 0,2),(.dT_ge,3),(.bR1,16),(.tr_ge 0,15),(.tr_ge 1,15),(.tr_ge 2,15),(.tr_ge 3,15),(.ch1 m48,1)]) (.split .s4 6 (.split .k4 2 (.split .a1 0 (.leaf [(.sum1_le,441),(.mask_ge 0,72),(.mask_ge 1,72),(.mask_ge 2,72),(.mask_ge 3,72),(.z_le,63),(.k4_le,72),(.dT_ge,72),(.bR1,261),(.tr_ge 0,333),(.tr_ge 1,181),(.tr_ge 2,333),(.tr_ge 3,181),(.ch1 m32,9),(.ch1 m49,20),(.ch1 m50,20)]) (.split .s4 4 (.leaf [(.sum1_le,168),(.mask_ge 0,24),(.mask_ge 1,24),(.mask_ge 2,24),(.mask_ge 3,24),(.s4_ge,90),(.grH4 4,3),(.egS4 4 0,16),(.dT_ge,24),(.bR1,46),(.tr_ge 0,70),(.tr_ge 1,70),(.tr_ge 2,70),(.tr_ge 3,70),(.ch1 m32,3)]) (.split .h4 2 (.leaf [(.sum1_le,77),(.mask_ge 0,12),(.mask_ge 1,12),(.mask_ge 2,12),(.mask_ge 3,12),(.z_le,7),(.grH4 2,2),(.s4_ge,25),(.dT_ge,12),(.bR1,12),(.tr_ge 0,24),(.tr_ge 1,12),(.tr_ge 2,24),(.tr_ge 3,12),(.ch1 m44,3)]) (.leaf [(.sum1_le,112),(.mask_ge 0,16),(.mask_ge 1,16),(.mask_ge 2,16),(.mask_ge 3,16),(.grA1 4,1),(.h4_ge,12),(.k4_le,28),(.s4_ge,48),(.dT_ge,16),(.bR1,16),(.tr_ge 0,32),(.tr_ge 1,16),(.tr_ge 2,32),(.tr_ge 3,16),(.ch1 m32,1),(.ch1 m44,2)])))) (.leaf [(.sum1_le,9),(.mask_ge 0,2),(.mask_ge 1,2),(.mask_ge 2,1),(.mask_ge 3,1),(.grH4 4,1),(.k4_ge,8),(.dT_ge,1),(.tr_ge 0,2),(.tr_ge 1,1),(.tr_ge 2,1),(.tr_ge 3,1)])) (.leaf [(.sum1_le,3),(.mask_ge 1,1),(.mask_ge 2,1),(.mask_ge 3,1),(.s4_ge,2),(.tr_ge 2,1)]))) (.leaf [(.sum1_le,1),(.mask_ge 1,1),(.a1_ge,1),(.bR1,1),(.tr_ge 1,1)])) (.leaf [(.sum1_le,1),(.mask_ge 2,1),(.a0_ge,1),(.tr_ge 2,1)])) (.leaf [(.sum1_le,1),(.h4_ge,1),(.bR1,1),(.tr_ge 0,1),(.tr_ge 1,1),(.tr_ge 2,1),(.tr_ge 3,1)])) (.leaf [(.bR1,1)])
private def tree_o0_c11 : CertTree := .split .z 2 (.split .h4 4 (.split .a0 4 (.split .a1 4 (.split .s4 3 (.leaf [(.sum1_le,39),(.mask_ge 0,6),(.mask_ge 1,6),(.mask_ge 2,6),(.mask_ge 3,6),(.z_le,3),(.egS4 3 0,3),(.dT_ge,6),(.dn_ge,3),(.bR1,23),(.tr_ge 0,18),(.tr_ge 1,18),(.tr_ge 2,18),(.tr_ge 3,18)]) (.split .h4 2 (.leaf [(.sum1_le,295),(.mask_ge 0,48),(.mask_ge 1,48),(.mask_ge 2,48),(.mask_ge 3,48),(.z_le,41),(.grH4 2,4),(.s4_ge,28),(.dT_ge,48),(.dn_ge,24),(.bR1,55),(.tr_ge 0,79),(.tr_ge 1,79),(.tr_ge 2,79),(.tr_ge 3,79),(.ch1 m32,3)]) (.leaf [(.sum1_le,774),(.mask_ge 0,111),(.mask_ge 1,111),(.mask_ge 2,111),(.mask_ge 3,111),(.h4_ge,128),(.grH4 4,17),(.s4_ge,38),(.dT_ge,110),(.dn_ge,102),(.bR1,128),(.tr_ge 0,137),(.tr_ge 1,137),(.tr_ge 2,137),(.tr_ge 3,137),(.ch1 m32,1)]))) (.leaf [(.sum1_le,1),(.mask_ge 1,1),(.a1_ge,1),(.bR1,1),(.tr_ge 1,1)])) (.leaf [(.sum1_le,1),(.mask_ge 2,1),(.a0_ge,1),(.tr_ge 2,1)])) (.leaf [(.sum1_le,1),(.h4_ge,1),(.bR1,1),(.tr_ge 0,1),(.tr_ge 1,1),(.tr_ge 2,1),(.tr_ge 3,1)])) (.leaf [(.sum1_le,57),(.mask_ge 0,8),(.mask_ge 1,8),(.mask_ge 2,8),(.mask_ge 3,8),(.z_ge,1),(.dT_ge,8),(.dn_ge,8),(.bR1,21),(.tr_ge 0,21),(.tr_ge 1,13),(.tr_ge 2,21),(.tr_ge 3,13),(.ch1 m12,1)])
private def tree_o0_c12 : CertTree := .split .z 2 (.split .h4 4 (.split .a0 4 (.split .a1 4 (.split .s4 3 (.leaf [(.sum1_le,39),(.mask_ge 0,6),(.mask_ge 1,6),(.mask_ge 2,6),(.mask_ge 3,6),(.z_le,3),(.egS4 3 0,3),(.dT_ge,6),(.dn_ge,3),(.bR1,23),(.tr_ge 0,18),(.tr_ge 1,18),(.tr_ge 2,18),(.tr_ge 3,18)]) (.split .h4 2 (.leaf [(.sum1_le,295),(.mask_ge 0,48),(.mask_ge 1,48),(.mask_ge 2,48),(.mask_ge 3,48),(.z_le,41),(.grH4 2,4),(.s4_ge,28),(.dT_ge,48),(.dn_ge,24),(.bR1,55),(.tr_ge 0,79),(.tr_ge 1,79),(.tr_ge 2,79),(.tr_ge 3,79),(.ch1 m32,3)]) (.leaf [(.sum1_le,774),(.mask_ge 0,111),(.mask_ge 1,111),(.mask_ge 2,111),(.mask_ge 3,111),(.h4_ge,128),(.grH4 4,17),(.s4_ge,38),(.dT_ge,110),(.dn_ge,102),(.bR1,128),(.tr_ge 0,137),(.tr_ge 1,137),(.tr_ge 2,137),(.tr_ge 3,137),(.ch1 m32,1)]))) (.leaf [(.sum1_le,1),(.mask_ge 1,1),(.a1_ge,1),(.bR1,1),(.tr_ge 1,1)])) (.leaf [(.sum1_le,1),(.mask_ge 2,1),(.a0_ge,1),(.tr_ge 2,1)])) (.leaf [(.sum1_le,1),(.h4_ge,1),(.bR1,1),(.tr_ge 0,1),(.tr_ge 1,1),(.tr_ge 2,1),(.tr_ge 3,1)])) (.leaf [(.sum1_le,57),(.mask_ge 0,8),(.mask_ge 1,8),(.mask_ge 2,8),(.mask_ge 3,8),(.z_ge,1),(.dT_ge,8),(.dn_ge,8),(.bR1,21),(.tr_ge 0,21),(.tr_ge 1,13),(.tr_ge 2,21),(.tr_ge 3,13),(.ch1 m12,1)])
private def tree_o0_c13 : CertTree := .leaf [(.sum1_le,678),(.mask_ge 0,99),(.mask_ge 1,96),(.mask_ge 2,99),(.mask_ge 3,96),(.dT_ge,96),(.dn_ge,93),(.bR1,198),(.tr_ge 0,180),(.tr_ge 1,150),(.tr_ge 2,180),(.tr_ge 3,150),(.ch1 m20,1),(.ch1 m36,5),(.ch1 m40,6)]
private def ok_o0_b0_0_p : VType → Bool := fun t => !keepBno 0 false false false false m0 t || (checkTreeAtType t true true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c0 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c1 && checkTreeAtType t true true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c2)
private def ok_o0_b1_15_p : VType → Bool := fun t => !keepBno 1 true true true true m0 t || (checkTreeAtType t true true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c3 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c4 && checkTreeAtType t true true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c5)
private def ok_o0_b1_14_p : VType → Bool := fun t => !keepBno 1 false true true true m3 t || (checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c6 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c7 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c8 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c9)
private def ok_o0_b1_10_p : VType → Bool := fun t => !keepBno 1 false true false true m3 t || (checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c10 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c11 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c12 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c13)
private def tree_o1_c0 : CertTree := .split .z 3 (.split .h5 4 (.split .a0 4 (.split .z 1 (.leaf [(.sum1_le,29),(.mask_ge 0,7),(.mask_ge 1,6),(.mask_ge 2,5),(.mask_ge 3,6),(.z_le,5),(.grH5 4,1),(.dT_ge,4),(.tr_ge 0,8),(.tr_ge 1,15),(.tr_ge 2,8),(.tr_ge 3,15)]) (.split .h5 1 (.leaf [(.sum1_le,6),(.mask_ge 0,1),(.mask_ge 1,1),(.mask_ge 3,1),(.h5_le,4),(.dT_ge,1),(.tr_ge 0,4),(.tr_ge 1,4),(.tr_ge 2,3),(.tr_ge 3,4)]) (.split .a0 2 (.split .h5 2 (.leaf [(.sum1_le,144),(.mask_ge 0,19),(.mask_ge 1,22),(.mask_ge 2,19),(.mask_ge 3,22),(.h5_ge,27),(.z_le,4),(.grA0 2,3),(.grH5 2,15),(.dT_ge,22),(.tr_ge 0,45),(.tr_ge 1,82),(.tr_ge 2,45),(.tr_ge 3,82)]) (.leaf [(.sum1_le,7),(.mask_ge 0,1),(.mask_ge 1,1),(.mask_ge 2,1),(.mask_ge 3,1),(.grA0 2,1),(.dT_ge,1),(.tr_ge 0,1),(.tr_ge 1,9),(.tr_ge 2,1),(.tr_ge 3,9)])) (.leaf [(.sum1_le,2),(.mask_ge 0,1),(.mask_ge 2,1),(.a0_ge,2),(.tr_ge 0,1),(.tr_ge 1,1),(.tr_ge 2,1),(.tr_ge 3,1)])))) (.leaf [(.sum1_le,1),(.mask_ge 0,1),(.a0_ge,1),(.tr_ge 1,1),(.tr_ge 3,1)])) (.leaf [(.sum1_le,170),(.mask_ge 0,24),(.mask_ge 1,24),(.mask_ge 2,24),(.mask_ge 3,24),(.h5_ge,36),(.grH5 8,11),(.dT_ge,24),(.tr_ge 0,52),(.tr_ge 1,65),(.tr_ge 2,52),(.tr_ge 3,65),(.ch1 m56,3)])) (.leaf [(.tr_ge 1,1)])
private def tree_o1_c1 : CertTree := .split .a0 1 (.split .z 3 (.split .h5 4 (.split .z 2 (.leaf [(.sum1_le,83),(.mask_ge 0,12),(.mask_ge 1,14),(.mask_ge 2,12),(.mask_ge 3,14),(.z_le,11),(.a0_le,5),(.grH5 4,3),(.dT_ge,14),(.dn_ge,6),(.tr_ge 0,19),(.tr_ge 1,36),(.tr_ge 2,19),(.tr_ge 3,36)]) (.split .h5 1 (.leaf [(.sum1_le,25),(.mask_ge 0,2),(.mask_ge 1,4),(.mask_ge 2,2),(.mask_ge 3,4),(.a0_le,1),(.grA0 1,1),(.grH5 1,3),(.dT_ge,4),(.dn_ge,1),(.tr_ge 0,9),(.tr_ge 1,15),(.tr_ge 2,9),(.tr_ge 3,15)]) (.leaf [(.sum1_le,1),(.z_ge,1),(.grA0 1,1),(.tr_ge 1,3),(.tr_ge 3,3)]))) (.leaf [(.a0_le,1),(.tr_ge 1,1),(.tr_ge 3,1)])) (.leaf [(.tr_ge 1,1)])) (.leaf [(.sum1_le,303),(.mask_ge 0,85),(.mask_ge 1,21),(.mask_ge 2,85),(.mask_ge 3,21),(.a0_ge,156),(.grA0 8,7),(.dT_ge,28),(.dn_ge,20),(.tr_ge 0,86),(.tr_ge 1,86),(.tr_ge 2,86),(.tr_ge 3,86),(.ch1 m35,2)])
private def tree_o1_c2 : CertTree := .split .a0 1 (.split .z 3 (.split .h5 4 (.split .z 2 (.leaf [(.sum1_le,83),(.mask_ge 0,12),(.mask_ge 1,14),(.mask_ge 2,12),(.mask_ge 3,14),(.z_le,11),(.a0_le,5),(.grH5 4,3),(.dT_ge,14),(.dn_ge,6),(.tr_ge 0,19),(.tr_ge 1,36),(.tr_ge 2,19),(.tr_ge 3,36)]) (.split .h5 1 (.leaf [(.sum1_le,25),(.mask_ge 0,2),(.mask_ge 1,4),(.mask_ge 2,2),(.mask_ge 3,4),(.a0_le,1),(.grA0 1,1),(.grH5 1,3),(.dT_ge,4),(.dn_ge,1),(.tr_ge 0,9),(.tr_ge 1,15),(.tr_ge 2,9),(.tr_ge 3,15)]) (.leaf [(.sum1_le,1),(.z_ge,1),(.grA0 1,1),(.tr_ge 1,3),(.tr_ge 3,3)]))) (.leaf [(.a0_le,1),(.tr_ge 1,1),(.tr_ge 3,1)])) (.leaf [(.tr_ge 1,1)])) (.leaf [(.sum1_le,303),(.mask_ge 0,85),(.mask_ge 1,21),(.mask_ge 2,85),(.mask_ge 3,21),(.a0_ge,156),(.grA0 8,7),(.dT_ge,28),(.dn_ge,20),(.tr_ge 0,86),(.tr_ge 1,86),(.tr_ge 2,86),(.tr_ge 3,86),(.ch1 m35,2)])
private def tree_o1_c3 : CertTree := .leaf [(.sum1_le,110),(.mask_ge 0,15),(.mask_ge 1,16),(.mask_ge 2,15),(.mask_ge 3,16),(.dT_ge,16),(.dn_ge,14),(.tr_ge 0,21),(.tr_ge 1,37),(.tr_ge 2,21),(.tr_ge 3,37),(.ch1 m32,2),(.ch1 m56,1)]
private def tree_o1_c4 : CertTree := .split .z 2 (.split .h5 4 (.split .a0 2 (.split .z 1 (.leaf [(.sum1_le,184),(.mask_ge 0,35),(.mask_ge 1,39),(.mask_ge 2,35),(.mask_ge 3,39),(.z_le,33),(.a0_le,12),(.grH5 4,6),(.dT_ge,27),(.bno 0,20),(.bno 1,25),(.bno 2,14),(.bno 3,25),(.tr_ge 0,48),(.tr_ge 1,61),(.tr_ge 2,48),(.tr_ge 3,61),(.ch2 m24,4),(.ch2 m57,4),(.ch2 m58,4),(.eb m28,4)]) (.split .h5 1 (.leaf [(.sum1_le,1119),(.mask_ge 0,250),(.mask_ge 1,288),(.mask_ge 2,250),(.mask_ge 3,288),(.z_le,245),(.a0_le,128),(.h5_le,234),(.grH5 1,43),(.dT_ge,144),(.bno 0,139),(.bno 1,216),(.bno 2,139),(.bno 3,216),(.tr_ge 0,366),(.tr_ge 1,465),(.tr_ge 2,366),(.tr_ge 3,465),(.ch1 m24,47),(.ch1 m28,4),(.ch1 m57,16),(.ch1 m58,16),(.eb m13,10),(.eb m14,10),(.eb m45,20),(.eb m46,20),(.eb m53,30),(.eb m54,30),(.eb m57,57),(.eb m58,57)]) (.leaf [(.sum1_le,131),(.mask_ge 0,26),(.mask_ge 1,27),(.mask_ge 2,26),(.mask_ge 3,27),(.z_le,20),(.grH5 4,2),(.dT_ge,18),(.bno 0,21),(.bno 1,18),(.bno 2,20),(.bno 3,18),(.tr_ge 0,32),(.tr_ge 1,54),(.tr_ge 2,32),(.tr_ge 3,54),(.ch1 m24,2),(.ch1 m57,4),(.ch1 m58,4),(.eb m13,2),(.eb m25,2),(.eb m26,4),(.eb m57,8),(.eb m58,5)]))) (.leaf [(.sum1_le,51),(.mask_ge 0,20),(.mask_ge 1,4),(.mask_ge 2,20),(.mask_ge 3,4),(.z_le,3),(.a0_ge,32),(.grH5 4,1),(.dT_ge,2),(.bno 0,2),(.bno 1,1),(.bno 2,2),(.tr_ge 0,21),(.tr_ge 2,21)])) (.leaf [(.sum1_le,327),(.mask_ge 0,45),(.mask_ge 1,45),(.mask_ge 2,45),(.mask_ge 3,45),(.h5_ge,45),(.dT_ge,48),(.bno 1,99),(.bno 3,18),(.tr_ge 0,99),(.tr_ge 1,162),(.tr_ge 2,99),(.tr_ge 3,162),(.ch1 m56,18),(.eb m24,1),(.eb m28,8),(.eb m29,72),(.eb m30,72)])) (.leaf [(.sum1_le,352),(.mask_ge 0,32),(.mask_ge 1,32),(.mask_ge 2,32),(.mask_ge 3,32),(.dT_ge,64),(.bno 0,160),(.bno 1,160),(.tr_ge 0,136),(.tr_ge 1,164),(.tr_ge 2,136),(.tr_ge 3,164),(.ch1 m40,8),(.ch1 m41,3),(.ch1 m42,3),(.ch1 m48,8),(.ch1 m49,3),(.ch1 m50,3),(.ch1 m57,1),(.ch1 m58,1),(.eb m17,2),(.eb m41,2),(.eb m57,84),(.eb m58,88)])
private def tree_o1_c5 : CertTree := .split .z 2 (.split .h5 4 (.split .a0 4 (.split .h5 2 (.leaf [(.sum1_le,93),(.mask_ge 0,26),(.mask_ge 1,20),(.mask_ge 2,16),(.mask_ge 3,20),(.z_le,17),(.h5_le,6),(.grH5 2,3),(.dT_ge,12),(.dn_ge,4),(.bno 0,7),(.bno 1,13),(.bno 2,7),(.bno 3,12),(.tr_ge 0,29),(.tr_ge 1,24),(.tr_ge 2,19),(.tr_ge 3,24),(.ch2 m24,2),(.ch2 m57,1),(.ch2 m58,1),(.eb m24,1),(.eb m28,1),(.eb m29,1),(.eb m30,1)]) (.split .z 1 (.leaf [(.sum1_le,79),(.mask_ge 0,16),(.mask_ge 1,16),(.mask_ge 2,18),(.mask_ge 3,16),(.z_le,15),(.h5_le,3),(.grH5 4,1),(.dT_ge,11),(.bno 0,10),(.bno 1,9),(.bno 2,10),(.bno 3,11),(.tr_ge 0,21),(.tr_ge 1,24),(.tr_ge 2,23),(.tr_ge 3,24),(.ch2 m24,1),(.ch2 m56,1),(.ch2 m57,1),(.ch2 m58,1),(.eb m57,1),(.eb m58,1)]) (.leaf [(.sum1_le,3),(.z_ge,3),(.h5_ge,3),(.bno 0,1),(.bno 1,1),(.bno 2,1),(.bno 3,1),(.tr_ge 1,3),(.tr_ge 3,3)]))) (.leaf [(.sum1_le,1),(.mask_ge 2,1),(.a0_ge,1),(.bno 2,1)])) (.leaf [(.sum1_le,51),(.mask_ge 0,7),(.mask_ge 1,7),(.mask_ge 2,7),(.mask_ge 3,7),(.h5_ge,7),(.dT_ge,7),(.bno 1,15),(.bno 3,3),(.tr_ge 0,15),(.tr_ge 1,25),(.tr_ge 2,15),(.tr_ge 3,25),(.ch1 m56,3),(.eb m25,1),(.eb m28,1),(.eb m29,10),(.eb m30,11)])) (.leaf [(.sum1_le,7),(.mask_ge 0,1),(.mask_ge 1,1),(.mask_ge 2,1),(.mask_ge 3,1),(.dT_ge,1),(.dn_ge,1),(.bno 2,3),(.bno 3,2),(.tr_ge 0,1),(.tr_ge 1,1),(.tr_ge 2,1),(.tr_ge 3,1),(.eb m57,1),(.eb m58,1)])
private def tree_o1_c6 : CertTree := .split .z 2 (.split .h5 4 (.split .a0 4 (.split .h5 2 (.leaf [(.sum1_le,93),(.mask_ge 0,16),(.mask_ge 1,20),(.mask_ge 2,26),(.mask_ge 3,20),(.z_le,17),(.h5_le,6),(.grH5 2,3),(.dT_ge,12),(.dn_ge,4),(.bno 0,7),(.bno 1,12),(.bno 2,8),(.bno 3,12),(.tr_ge 0,19),(.tr_ge 1,24),(.tr_ge 2,29),(.tr_ge 3,24),(.ch2 m24,2),(.ch2 m57,1),(.ch2 m58,1),(.eb m24,1),(.eb m28,1),(.eb m29,1),(.eb m30,1)]) (.split .z 1 (.leaf [(.sum1_le,79),(.mask_ge 0,18),(.mask_ge 1,16),(.mask_ge 2,16),(.mask_ge 3,16),(.z_le,15),(.h5_le,3),(.grH5 4,1),(.dT_ge,11),(.bno 0,10),(.bno 1,9),(.bno 2,10),(.bno 3,11),(.tr_ge 0,23),(.tr_ge 1,24),(.tr_ge 2,21),(.tr_ge 3,24),(.ch2 m24,1),(.ch2 m56,1),(.ch2 m57,1),(.ch2 m58,2),(.eb m57,1)]) (.leaf [(.sum1_le,3),(.z_ge,3),(.h5_ge,3),(.bno 0,1),(.bno 1,1),(.bno 2,1),(.bno 3,1),(.tr_ge 1,3),(.tr_ge 3,3)]))) (.leaf [(.sum1_le,1),(.mask_ge 2,1),(.a0_ge,1),(.bno 2,1)])) (.leaf [(.sum1_le,51),(.mask_ge 0,7),(.mask_ge 1,7),(.mask_ge 2,7),(.mask_ge 3,7),(.h5_ge,7),(.dT_ge,7),(.bno 1,15),(.bno 3,3),(.tr_ge 0,15),(.tr_ge 1,25),(.tr_ge 2,15),(.tr_ge 3,25),(.ch1 m56,3),(.eb m25,1),(.eb m28,1),(.eb m29,10),(.eb m30,11)])) (.leaf [(.sum1_le,7),(.mask_ge 0,1),(.mask_ge 1,1),(.mask_ge 2,1),(.mask_ge 3,1),(.dT_ge,1),(.dn_ge,1),(.bno 2,3),(.bno 3,2),(.tr_ge 0,2),(.tr_ge 1,1),(.tr_ge 3,1),(.eb m57,1),(.eb m58,1)])
private def tree_o1_c7 : CertTree := .split .z 4 (.split .h5 4 (.split .a0 4 (.split .h5 2 (.leaf [(.sum1_le,20646),(.mask_ge 0,3380),(.mask_ge 1,4684),(.mask_ge 2,3646),(.mask_ge 3,4684),(.z_le,434),(.grH5 2,434),(.dT_ge,2342),(.dn_ge,2342),(.bR1,2083),(.bno 0,178),(.bno 1,1821),(.bno 2,1379),(.bno 3,1821),(.tr_ge 0,3470),(.tr_ge 1,3127),(.tr_ge 2,3127),(.tr_ge 3,3127),(.ch1 m24,172),(.ch1 m56,348),(.ch1 m57,1),(.ch1 m58,1),(.eb m28,1),(.eb m29,796),(.eb m30,796)]) (.split .z 2 (.leaf [(.sum1_le,1911),(.mask_ge 0,388),(.mask_ge 1,454),(.mask_ge 2,220),(.mask_ge 3,454),(.z_le,89),(.grH5 4,9),(.dT_ge,234),(.dn_ge,154),(.bno 0,57),(.bno 1,322),(.bno 2,57),(.bno 3,322),(.tr_ge 0,412),(.tr_ge 1,421),(.tr_ge 2,243),(.tr_ge 3,421),(.ch1 m56,56),(.ch1 m57,14),(.ch1 m58,14),(.eb m28,14),(.eb m29,37),(.eb m30,37)]) (.leaf [(.sum1_le,13),(.mask_ge 0,1),(.mask_ge 1,1),(.mask_ge 2,1),(.mask_ge 3,1),(.h5_ge,1),(.dT_ge,2),(.dn_ge,1),(.bno 0,7),(.bno 1,5),(.tr_ge 0,5),(.tr_ge 1,7),(.tr_ge 2,5),(.tr_ge 3,7)]))) (.leaf [(.sum1_le,1),(.mask_ge 2,1),(.a0_ge,1),(.bno 2,1)])) (.leaf [(.sum1_le,7),(.mask_ge 0,1),(.mask_ge 1,1),(.mask_ge 2,1),(.mask_ge 3,1),(.h5_ge,1),(.dT_ge,1),(.bno 0,2),(.tr_ge 0,1),(.tr_ge 1,4),(.tr_ge 2,2),(.tr_ge 3,4),(.eb m29,1),(.eb m30,1)])) (.leaf [(.bR1,1)])
private def tree_o1_c8 : CertTree := .split .z 2 (.leaf [(.sum1_le,122),(.mask_ge 0,15),(.mask_ge 1,23),(.mask_ge 2,31),(.mask_ge 3,23),(.z_le,19),(.dT_ge,18),(.dn_ge,3),(.bR1,21),(.bno 2,10),(.tr_ge 0,32),(.tr_ge 1,59),(.tr_ge 2,32),(.tr_ge 3,59),(.ch1 m32,4)]) (.leaf [(.bno 2,1)])
private def tree_o1_c9 : CertTree := .leaf [(.sum1_le,234),(.mask_ge 0,30),(.mask_ge 1,32),(.mask_ge 2,32),(.mask_ge 3,32),(.dT_ge,35),(.dn_ge,30),(.bR1,36),(.tr_ge 0,48),(.tr_ge 1,79),(.tr_ge 2,48),(.tr_ge 3,79),(.ch1 m32,5),(.ch1 m56,2)]
private def tree_o1_c10 : CertTree := .leaf [(.sum1_le,234),(.mask_ge 0,30),(.mask_ge 1,32),(.mask_ge 2,32),(.mask_ge 3,32),(.dT_ge,35),(.dn_ge,30),(.bR1,36),(.tr_ge 0,48),(.tr_ge 1,79),(.tr_ge 2,48),(.tr_ge 3,79),(.ch1 m32,5),(.ch1 m56,2)]
private def tree_o1_c11 : CertTree := .leaf [(.sum1_le,70),(.mask_ge 0,10),(.mask_ge 1,11),(.mask_ge 2,10),(.mask_ge 3,11),(.dT_ge,9),(.dn_ge,9),(.bR1,14),(.tr_ge 0,13),(.tr_ge 1,22),(.tr_ge 2,13),(.tr_ge 3,22),(.ch1 m32,1),(.ch1 m56,1)]
private def tree_o1_c12 : CertTree := .split .z 2 (.leaf [(.sum1_le,943),(.mask_ge 0,193),(.mask_ge 1,180),(.mask_ge 2,193),(.mask_ge 3,180),(.z_le,155),(.dT_ge,133),(.dn_ge,3),(.bR1,243),(.bno 3,126),(.tr_ge 0,304),(.tr_ge 1,420),(.tr_ge 2,304),(.tr_ge 3,383),(.mcap 0 4,11),(.mcap 2 4,11),(.ch1 m32,25),(.ch1 m56,26)]) (.leaf [(.bno 3,1)])
private def tree_o1_c13 : CertTree := .leaf [(.sum1_le,1828),(.mask_ge 0,277),(.mask_ge 1,314),(.mask_ge 2,277),(.mask_ge 3,314),(.dT_ge,240),(.dn_ge,240),(.bno 3,609),(.tr_ge 0,295),(.tr_ge 1,646),(.tr_ge 2,295),(.tr_ge 3,498),(.ch1 m32,15),(.ch1 m40,22)]
private def tree_o1_c14 : CertTree := .leaf [(.sum1_le,1828),(.mask_ge 0,277),(.mask_ge 1,314),(.mask_ge 2,277),(.mask_ge 3,314),(.dT_ge,240),(.dn_ge,240),(.bno 3,609),(.tr_ge 0,295),(.tr_ge 1,646),(.tr_ge 2,295),(.tr_ge 3,498),(.ch1 m32,15),(.ch1 m40,22)]
private def tree_o1_c15 : CertTree := .leaf [(.sum1_le,76),(.mask_ge 0,11),(.mask_ge 1,11),(.mask_ge 2,11),(.mask_ge 3,11),(.dT_ge,10),(.dn_ge,10),(.bno 3,28),(.tr_ge 0,12),(.tr_ge 1,25),(.tr_ge 2,12),(.tr_ge 3,19),(.ch1 m32,1)]
private def tree_o1_c16 : CertTree := .leaf [(.sum1_le,28),(.mask_ge 0,3),(.mask_ge 1,3),(.mask_ge 2,2),(.mask_ge 3,3),(.dT_ge,5),(.bno 3,13),(.tr_ge 0,12),(.tr_ge 1,11),(.tr_ge 2,11),(.tr_ge 3,11),(.ch2 m40,1),(.ch2 m48,1)]
private def tree_o1_c17 : CertTree := .leaf [(.sum1_le,27),(.mask_ge 0,3),(.mask_ge 1,4),(.mask_ge 2,4),(.mask_ge 3,4),(.dT_ge,4),(.dn_ge,3),(.bno 3,9),(.tr_ge 0,6),(.tr_ge 1,7),(.tr_ge 2,6),(.tr_ge 3,7),(.ch2 m56,1)]
private def tree_o1_c18 : CertTree := .leaf [(.sum1_le,27),(.mask_ge 0,3),(.mask_ge 1,4),(.mask_ge 2,4),(.mask_ge 3,4),(.dT_ge,4),(.dn_ge,3),(.bno 3,9),(.tr_ge 0,6),(.tr_ge 1,7),(.tr_ge 2,6),(.tr_ge 3,7),(.ch2 m56,1)]
private def tree_o1_c19 : CertTree := .leaf [(.sum1_le,7),(.mask_ge 0,1),(.mask_ge 1,1),(.mask_ge 2,1),(.mask_ge 3,1),(.dT_ge,1),(.dn_ge,1),(.bR1,2),(.tr_ge 0,1),(.tr_ge 1,2),(.tr_ge 2,1),(.tr_ge 3,2)]
private def tree_o1_c20 : CertTree := .leaf [(.sum1_le,528),(.mask_ge 0,93),(.mask_ge 1,25),(.mask_ge 2,93),(.mask_ge 3,25),(.dT_ge,79),(.bR1,342),(.tr_ge 0,220),(.tr_ge 1,260),(.tr_ge 2,220),(.tr_ge 3,260),(.ch1 m32,14),(.ch1 m45,8),(.ch1 m46,8),(.ch1 m53,8),(.ch1 m54,8),(.ch1 m57,8),(.ch1 m58,8)]
private def tree_o1_c21 : CertTree := .leaf [(.sum1_le,61),(.mask_ge 0,8),(.mask_ge 1,8),(.mask_ge 2,8),(.mask_ge 3,8),(.dT_ge,9),(.dn_ge,8),(.bR1,23),(.tr_ge 0,11),(.tr_ge 1,21),(.tr_ge 2,11),(.tr_ge 3,21),(.ch1 m32,1)]
private def tree_o1_c22 : CertTree := .leaf [(.sum1_le,61),(.mask_ge 0,8),(.mask_ge 1,8),(.mask_ge 2,8),(.mask_ge 3,8),(.dT_ge,9),(.dn_ge,8),(.bR1,23),(.tr_ge 0,11),(.tr_ge 1,21),(.tr_ge 2,11),(.tr_ge 3,21),(.ch1 m32,1)]
private def tree_o1_c23 : CertTree := .leaf [(.sum1_le,114),(.mask_ge 0,15),(.mask_ge 1,15),(.mask_ge 2,15),(.mask_ge 3,15),(.dT_ge,17),(.dn_ge,15),(.bR1,43),(.tr_ge 0,21),(.tr_ge 1,39),(.tr_ge 2,21),(.tr_ge 3,39),(.ch1 m32,2)]
private def ok_o1_p : VType → Bool := fun t => (!keepBno 0 false false false false m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c0) && (!keepBno 0 false false false false m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c1) && (!keepBno 0 false false false false m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c2) && (!keepBno 0 false false false false m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c3) && (!keepBno 1 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c4) && (!keepBno 1 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c5) && (!keepBno 1 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c6) && (!keepBno 1 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c7) && (!keepBno 1 false true true true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c8) && (!keepBno 1 false true true true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c9) && (!keepBno 1 false true true true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c10) && (!keepBno 1 false true true true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c11) && (!keepBno 1 true false true true m12 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c12) && (!keepBno 1 true false true true m12 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c13) && (!keepBno 1 true false true true m12 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c14) && (!keepBno 1 true false true true m12 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c15) && (!keepBno 1 false true false true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c16) && (!keepBno 1 false true false true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c17) && (!keepBno 1 false true false true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c18) && (!keepBno 1 false true false true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c19) && (!keepBno 1 true false true false m28 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c20) && (!keepBno 1 true false true false m28 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c21) && (!keepBno 1 true false true false m28 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c22) && (!keepBno 1 true false true false m28 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c23)
private def tree_o2_c0 : CertTree := .leaf [(.sum1_le,10),(.mask_ge 0,1),(.mask_ge 1,3),(.mask_ge 2,2),(.mask_ge 3,3),(.dT_ge,1),(.dn_ge,1),(.tr_ge 0,1),(.tr_ge 1,2),(.tr_ge 2,2),(.tr_ge 3,2)]
private def tree_o3_c0 : CertTree := .leaf [(.sum1_le,18),(.mask_ge 0,3),(.mask_ge 1,3),(.mask_ge 2,3),(.mask_ge 3,3),(.dT_ge,3),(.tr_ge 0,5),(.tr_ge 1,5),(.tr_ge 2,5),(.tr_ge 3,5)]
private def tree_o4_c0 : CertTree := .leaf [(.sum1_le,64),(.mask_ge 0,16),(.mask_ge 1,8),(.mask_ge 2,8),(.mask_ge 3,16),(.dT_ge,8),(.tr_ge 0,48),(.tr_ge 1,8),(.tr_ge 2,40),(.ch1 m28,3),(.ch1 m36,1),(.ch1 m44,2),(.ch1 m48,1),(.ch1 m56,1)]
private def tree_o4_c1 : CertTree := .leaf [(.sum1_le,64),(.mask_ge 0,16),(.mask_ge 1,8),(.mask_ge 2,8),(.mask_ge 3,16),(.dT_ge,8),(.tr_ge 0,48),(.tr_ge 1,8),(.tr_ge 2,40),(.ch1 m28,3),(.ch1 m36,1),(.ch1 m40,1),(.ch1 m44,2),(.ch1 m48,1)]
private def tree_o4_c2 : CertTree := .leaf [(.sum1_le,64),(.mask_ge 0,16),(.mask_ge 1,8),(.mask_ge 2,8),(.mask_ge 3,16),(.dT_ge,8),(.tr_ge 0,48),(.tr_ge 1,8),(.tr_ge 2,40),(.ch1 m28,3),(.ch1 m36,1),(.ch1 m40,1),(.ch1 m44,2),(.ch1 m48,1)]
private def tree_o4_c3 : CertTree := .leaf [(.sum1_le,19),(.mask_ge 0,3),(.mask_ge 1,4),(.mask_ge 2,4),(.mask_ge 3,3),(.dT_ge,2),(.dn_ge,2),(.tr_ge 0,9),(.tr_ge 1,1),(.tr_ge 2,10),(.ch2 m28,1),(.ch2 m44,1)]
private def ok_o4_p : VType → Bool := fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o4_c0) && (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o4_c1) && (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o4_c2) && (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o4_c3)
private def tree_o5_c0 : CertTree := .leaf [(.sum1_le,8),(.mask_ge 0,1),(.mask_ge 1,2),(.mask_ge 2,1),(.mask_ge 3,2),(.dT_ge,1),(.dn_ge,1),(.tr_ge 0,2),(.tr_ge 2,2)]
private def tree_o6_c0 : CertTree := .leaf [(.sum1_le,92),(.mask_ge 0,23),(.mask_ge 1,11),(.mask_ge 2,23),(.mask_ge 3,23),(.dT_ge,11),(.tr_ge 0,59),(.tr_ge 1,24),(.tr_ge 2,59),(.tr_ge 3,37),(.mcap 1 0,4),(.ch1 m18,1),(.ch1 m36,2),(.ch1 m40,2)]
private def tree_o7_c0 : CertTree := .leaf [(.sum1_le,34),(.mask_ge 0,7),(.mask_ge 1,7),(.mask_ge 2,8),(.mask_ge 3,8),(.dT_ge,4),(.dn_ge,3),(.tr_ge 0,15),(.tr_ge 1,15),(.tr_ge 2,16),(.tr_ge 3,16),(.ch1 m17,1),(.ch1 m18,1),(.ch1 m36,1),(.ch1 m40,1)]
private def tree_o8_c0 : CertTree := .leaf [(.sum1_le,21),(.mask_ge 0,2),(.mask_ge 1,3),(.mask_ge 2,6),(.mask_ge 3,3),(.dT_ge,3),(.tr_ge 0,13),(.tr_ge 2,17),(.ch2 m28,2),(.ch2 m32,1)]
private def tree_o8_c1 : CertTree := .leaf [(.sum1_le,21),(.mask_ge 0,2),(.mask_ge 1,3),(.mask_ge 2,6),(.mask_ge 3,3),(.dT_ge,3),(.tr_ge 0,13),(.tr_ge 2,17),(.ch2 m28,2),(.ch2 m32,1)]
private def tree_o8_c2 : CertTree := .leaf [(.sum1_le,21),(.mask_ge 0,2),(.mask_ge 1,3),(.mask_ge 2,6),(.mask_ge 3,3),(.dT_ge,3),(.tr_ge 0,13),(.tr_ge 2,17),(.ch2 m28,2),(.ch2 m32,1)]
private def tree_o8_c3 : CertTree := .leaf [(.sum1_le,36),(.mask_ge 0,12),(.mask_ge 1,4),(.mask_ge 2,4),(.mask_ge 3,8),(.dT_ge,4),(.dn_ge,4),(.tr_ge 0,24),(.tr_ge 2,16),(.ch1 m28,3),(.ch1 m32,1)]
private def ok_o8_p : VType → Bool := fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o8_c0) && (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o8_c1) && (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o8_c2) && (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o8_c3)
private def tree_o9_c0 : CertTree := .leaf [(.sum1_le,39),(.mask_ge 0,13),(.mask_ge 1,9),(.mask_ge 2,4),(.mask_ge 3,9),(.dT_ge,4),(.tr_ge 0,30),(.tr_ge 2,21),(.ch1 m28,1),(.ch1 m44,1),(.ch1 m52,1),(.ch1 m56,1)]
private def tree_o10_c0 : CertTree := .leaf [(.sum1_le,48),(.mask_ge 0,12),(.mask_ge 1,6),(.mask_ge 2,12),(.mask_ge 3,12),(.dT_ge,6),(.tr_ge 0,36),(.tr_ge 1,9),(.tr_ge 2,36),(.tr_ge 3,15),(.ch1 m12,1),(.ch1 m20,1),(.ch1 m24,1)]
private def tree_o11_c0 : CertTree := .leaf [(.sum1_le,1),(.mask_ge 0,1),(.dn_ge,1),(.tr_le 2,1)]
private def tree_o12_c0 : CertTree := .split .a0 4 (.split .a0 2 (.leaf [(.sum1_le,18),(.mask_ge 0,3),(.mask_ge 1,7),(.mask_ge 2,3),(.mask_ge 3,3),(.grA0 2,3),(.dT_ge,2),(.dn_ge,5),(.tr_ge 1,18),(.tr_ge 3,14)]) (.split .a0 3 (.leaf [(.sum1_le,5),(.mask_ge 0,1),(.mask_ge 1,1),(.mask_ge 2,1),(.mask_ge 3,2),(.a0_ge,5),(.grA0 3,1),(.dn_ge,1),(.tr_ge 1,1),(.tr_ge 3,2)]) (.leaf [(.sum1_le,1),(.mask_ge 2,1),(.a0_ge,1),(.tr_ge 2,1)]))) (.leaf [(.tr_ge 1,1)])
/- Dispatch helper to fire a single certified tree on C4Data -/

private lemma C4Data.fire_tree (D : C4Data) {s0 s1 : M6} (c : Ctx) (tree : CertTree)
    (hcc : checkConstsTree c tree = true)
    (hpt : ∀ q ∈ D.Rset, checkTreeAtType (D.vtypeOf s0 s1 q) c.symA c.symH
      0 8 0 8 0 8 0 8 0 8 8 8 tree = true)
    (hbR1_ex : c.bR = 1 → (∃ r ∈ D.Rset, r ∈ B6 D.T D.N) ∧
      ∀ u : Fin 4, c.bnoAt u.val = true → ∃ r ∈ D.Rset, r ∈ B6 D.T D.N ∧ ({D.f u, r} : Blk) ∉ E6 D.T D.N)
    (hneedDT : c.needDT + (d D.T (D.f 0) + d D.T (D.f 1) + d D.T (D.f 2) + d D.T (D.f 3)) = 24)
    (hrem : ∀ v : Fin 4, (D.Rset.filter fun q => ∃ i : Fin 6, ({D.f v, q} : Blk) ∈ D.N i).card = c.remAt v.val)
    (hnt : ∀ v : Fin 4, c.ntAt v.val ≤ (D.Rset.filter fun q => D.trigColAt v q ≤ 5).card)
    (hsymH : c.symH = true → (D.HitP m32).card ≤ (D.HitP m16).card)
    (hsymA : c.symA = true → (D.CovP s1).card ≤ (D.CovP s0).card)
    (hbounds : c.zlo = 0 ∧ c.zhi = 8 ∧ c.h4lo = 0 ∧ c.h4hi = 8 ∧ c.h5lo = 0 ∧ c.h5hi = 8 ∧
               c.a0lo = 0 ∧ c.a0hi = 8 ∧ c.a1lo = 0 ∧ c.a1hi = 8 ∧ c.s4lo = 0 ∧ c.s4hi = 8 ∧
               c.k4lo = 0 ∧ c.k4hi = 8) : False := by
  have hle8 (S : Finset Pt) (hsub : S ⊆ D.Rset) : S.card ≤ 8 := (card_le_card hsub).trans D.card_Rset.le
  refine D.checkTree_unsat s0 s1 tree c hcc ?_ hneedDT hrem hnt hbR1_ex hsymH hsymA
    ⟨by omega, by have := hle8 D.Zset (filter_subset _ _); omega⟩
    ⟨by omega, by have := hle8 (D.HitP m16) (filter_subset _ _); omega⟩
    ⟨by omega, by have := hle8 (D.HitP m32) (filter_subset _ _); omega⟩
    ⟨by omega, by have := hle8 (D.CovP s0) (filter_subset _ _); omega⟩
    ⟨by omega, by have := hle8 (D.CovP s1) (filter_subset _ _); omega⟩
    ⟨by omega, by have := hle8 D.H4set (filter_subset _ _); omega⟩
    ⟨by omega, by have := hle8 D.K4set (filter_subset _ _); omega⟩
  intro q hqR
  rcases hbounds with ⟨h1', h2', h3', h4', h5', h6', h7', h8', h9', h10', _, h12', _, h14'⟩
  rw [h1', h2', h3', h4', h5', h6', h7', h8', h9', h10', h12', h14']; exact hpt q hqR

-- Helper to get dT, degN, untrigCols.card for any fixed canonical orbit!
private lemma C4Data.orbit_basics (D : C4Data) {f0 f1 f2 f3 : M6}
    (hf0 : m6Of (D.F 0) = f0) (hf1 : m6Of (D.F 1) = f1)
    (hf2 : m6Of (D.F 2) = f2) (hf3 : m6Of (D.F 3) = f3) :
    (∀ v : Fin 4, d D.T (D.f v) = (F4get f0 f1 f2 f3 v.val).pop - 1) ∧
    (∀ v : Fin 4, degN D.N (D.f v) = 7 - 2 * (F4get f0 f1 f2 f3 v.val).pop) ∧
    (∀ v : Fin 4, (D.untrigCols v).card = ((F4get f0 f1 f2 f3 v.val).or
      ((F4get f0 f1 f2 f3 (prev4 v.val)).or (F4get f0 f1 f2 f3 (next4 v.val)))).compl.pop) := by
  have hfg : ∀ v : Fin 4, F4get f0 f1 f2 f3 v.val = m6Of (D.F v) := fun v => by fin_cases v <;> simp [F4get, hf0, hf1, hf2, hf3]
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
  · rw [hfg v, m6Of_pop]; have hfc := (D.b6_props (D.hfB v)).2.2.1; change (D.F v).card = _ at hfc; omega
  · rw [hfg v, m6Of_pop]; obtain ⟨_, _, hfc, hdn⟩ := D.b6_props (D.hfB v); change (D.F v).card = _ at hfc; omega
  · rw [← fin4Prev_val, ← fin4Next_val, hfg, hfg, hfg, m6Of_or, m6Of_or, m6Of_compl, m6Of_pop]; rfl

-- Helper: when validDiag is false for all i ∈ Fin 6, opposite pair has NO N-edge!
private lemma C4Data.no_diag_N (D : C4Data) {f0 f1 f2 f3 : M6}
    (hf0 : m6Of (D.F 0) = f0) (hf1 : m6Of (D.F 1) = f1)
    (hf2 : m6Of (D.F 2) = f2) (hf3 : m6Of (D.F 3) = f3)
    {a b : Fin 4} (hopp : b = fin4Next (fin4Next a))
    (hno : ∀ i : Fin 6, validDiag f0 f1 f2 f3 a.val b.val i.val = false) :
    ¬ ∃ i : Fin 6, ({D.f a, D.f b} : Blk) ∈ D.N i := by
  rintro ⟨i, hi⟩
  have ht := D.validDiag_of_N hf0 hf1 hf2 hf3 hopp hi
  rw [hno i] at ht; cases ht

-- Helper: when every validDiag i lies in untrigCols, we get the exact rem & need_t!
private lemma C4Data.diag_in_untrig (D : C4Data) {f0 f1 f2 f3 : M6}
    (hf0 : m6Of (D.F 0) = f0) (hf1 : m6Of (D.F 1) = f1)
    (hf2 : m6Of (D.F 2) = f2) (hf3 : m6Of (D.F 3) = f3)
    {a b : Fin 4} (hopp : b = fin4Next (fin4Next a))
    (hin : ∀ i : Fin 6, validDiag f0 f1 f2 f3 a.val b.val i.val = true →
      ((F4get f0 f1 f2 f3 a.val).or ((F4get f0 f1 f2 f3 (prev4 a.val)).or (F4get f0 f1 f2 f3 (next4 a.val)))).compl.get i.val = true) :
    ∀ i : Fin 6, ({D.f a, D.f b} : Blk) ∈ D.N i → i ∈ D.untrigCols a := fun i hi => by
  have hfg : ∀ v : Fin 4, F4get f0 f1 f2 f3 v.val = m6Of (D.F v) := fun v => by fin_cases v <;> simp [F4get, hf0, hf1, hf2, hf3]
  have h1 := hin i (D.validDiag_of_N hf0 hf1 hf2 hf3 hopp hi)
  rw [← fin4Prev_val, ← fin4Next_val, hfg, hfg, hfg, m6Of_or, m6Of_or, m6Of_compl] at h1
  change (m6Of (D.untrigCols a)).get i.val = true at h1
  rwa [m6Of_get, decide_eq_true_eq] at h1

-- Helper: classify B6 ∩ R into bR = 0 or one of the 7 independent-set bno modes!
private lemma C4Data.classify_bno (D : C4Data) :
    (∀ r ∈ D.Rset, r ∉ B6 D.T D.N) ∨
    ((∃ r ∈ D.Rset, r ∈ B6 D.T D.N) ∧
      ∃ (b0 b1 b2 b3 : Bool),
        (b0, b1, b2, b3) ∈ [(true,true,true,true),(false,true,true,true),(true,false,true,true),
                            (true,true,false,true),(true,true,true,false),(false,true,false,true),(true,false,true,false)] ∧
        (∀ u : Fin 4, (match u with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3) = false →
          ∀ r ∈ D.Rset, r ∈ B6 D.T D.N → ({D.f u, r} : Blk) ∈ E6 D.T D.N) ∧
        (∀ u : Fin 4, (match u with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3) = true →
          ∃ r ∈ D.Rset, r ∈ B6 D.T D.N ∧ ({D.f u, r} : Blk) ∉ E6 D.T D.N)) := by
  by_cases h0 : ∀ r ∈ D.Rset, r ∉ B6 D.T D.N
  · exact Or.inl h0
  · push Not at h0; obtain ⟨r0, hr0R, hr0B⟩ := h0
    right; refine ⟨⟨r0, hr0R, hr0B⟩, ?_⟩
    let b (u : Fin 4) : Bool := decide (∃ r ∈ D.Rset, r ∈ B6 D.T D.N ∧ ({D.f u, r} : Blk) ∉ E6 D.T D.N)
    refine ⟨b 0, b 1, b 2, b 3, ?_, ?_, ?_⟩
    · -- Two adjacent vertices of C4 cannot BOTH have b = false (else r0 forms a triangle in B6!)
      have hno_adj : ∀ u : Fin 4, b u = false → b (fin4Next u) = false → False := fun u hu hn => by
        have h1 : ({D.f u, r0} : Blk) ∈ E6 D.T D.N := by
          by_contra hne; simp only [b, decide_eq_false_iff_not] at hu; exact hu ⟨r0, hr0R, hr0B, hne⟩
        have h2 : ({D.f (fin4Next u), r0} : Blk) ∈ E6 D.T D.N := by
          by_contra hne; simp only [b, decide_eq_false_iff_not] at hn; exact hn ⟨r0, hr0R, hr0B, hne⟩
        exact D.hno3 (D.f u) (D.f (fin4Next u)) r0 (D.hfB u) (D.hfB (fin4Next u)) hr0B
          (by rw [pair_comm]; exact D.adj_next u) h2 (by rw [pair_comm]; exact h1)
      cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> cases h3 : b 3 <;> simp
      all_goals first
        | exact hno_adj 0 h0 h1 | exact hno_adj 1 h1 h2 | exact hno_adj 2 h2 h3 | exact hno_adj 3 h3 h0
    · intro u hu r hrR hrB
      have hbu : b u = false := by fin_cases u <;> exact hu
      simp only [b, decide_eq_false_iff_not] at hbu
      by_contra hne; exact hbu ⟨r, hrR, hrB, hne⟩
    · intro u hu
      have hbu : b u = true := by fin_cases u <;> exact hu
      simpa [b] using hbu

-- Specific small color permutations for Orbit 0, Orbit 1, Orbit 12 symmetries:
private def swap45 : Equiv.Perm (Fin 6) :=
  ⟨fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5 | 5 => 4,
   fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5 | 5 => 4, by decide, by decide⟩
private def swap01_23 : Equiv.Perm (Fin 6) :=
  ⟨fun | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 5,
   fun | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 5, by decide, by decide⟩
private def swap34 : Equiv.Perm (Fin 6) :=
  ⟨fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5,
   fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5, by decide, by decide⟩
private def swap012_345 : Equiv.Perm (Fin 6) :=
  ⟨fun | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2,
   fun | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2, by decide, by decide⟩


private lemma C4Data.trigColsOf_perm (D : C4Data) (τ : Equiv.Perm (Fin 4)) (hτ) (σ : Equiv.Perm (Fin 6)) (q : Pt) :
    ((D.permCycle τ hτ).permColors σ).trigColsOf q = (D.trigColsOf q).image σ := by
  have hact (v : Fin 4) : ((D.permCycle τ hτ).permColors σ).actCols v = (D.actCols (τ v)).image σ := by
    unfold C4Data.actCols
    rw [C4Data.permColors_F, C4Data.permColors_F, C4Data.permCycle_F, C4Data.permCycle_F, ← image_union]
    congr 1
    have hp := (hτ (fin4Prev v) v).mpr (by fin_cases v <;> decide)
    have hn := (hτ (fin4Next v) v).mpr (by fin_cases v <;> decide)
    have hne : τ (fin4Prev v) ≠ τ (fin4Next v) := fun h => by
      have := τ.injective h; fin_cases v <;> simp [fin4Prev, fin4Next] at this
    have hmem (u : Fin 4) : ((u.val + 1) % 4 = (τ v).val ∨ ((τ v).val + 1) % 4 = u.val) ↔ u = fin4Prev (τ v) ∨ u = fin4Next (τ v) := by
      generalize τ v = tv; fin_cases tv <;> fin_cases u <;> decide
    have h1' := (hmem _).mp hp; have h2' := (hmem _).mp hn
    rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
    · exact absurd (h1'.trans h2'.symm) hne
    · rw [h1', h2']
    · rw [h1', h2', union_comm]
    · exact absurd (h1'.trans h2'.symm) hne
  ext i; simp only [C4Data.trigColsOf, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨v, hvN, hvA⟩
    rw [hact v, mem_image] at hvA; obtain ⟨j, hjA, rfl⟩ := hvA
    have hvN' : ({D.f (τ v), q} : Blk) ∈ D.N j := by
      simpa [C4Data.permColors, C4Data.permCycle] using hvN
    exact ⟨j, ⟨τ v, hvN', hjA⟩, rfl⟩
  · rintro ⟨j, ⟨w, hwN, hwA⟩, rfl⟩
    refine ⟨τ.symm w, ?_, ?_⟩
    · simpa [C4Data.permColors, C4Data.permCycle] using hwN
    · rw [hact, Equiv.apply_symm_apply]; exact mem_image_of_mem σ hwA

private lemma C4Data.CovP_perm (D : C4Data) (τ : Equiv.Perm (Fin 4)) (hτ) (σ : Equiv.Perm (Fin 6)) (S : M6) :
    ((D.permCycle τ hτ).permColors σ).CovP (permM6 σ S) = D.CovP S := by
  ext q
  simp only [C4Data.CovP, mem_filter, C4Data.permColors_Rset, C4Data.permCycle_Rset, C4Data.permColors_dR, C4Data.permCycle_dR]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  have hf : freeCols ((D.permCycle τ hτ).permColors σ).c ((D.permCycle τ hτ).permColors σ).N q = (freeCols D.c D.N q).image σ :=
    perm_freeCols σ q
  have ht := D.trigColsOf_perm τ hτ σ q
  rw [hf, ht, m6Of_or, m6Of_or, ← image_union, ← m6Of_m6Set S, permM6_m6Of, m6Of_sub_iff, m6Of_sub_iff]
  exact ⟨fun h x hx => by
    have := h (mem_image_of_mem σ hx)
    obtain ⟨y, hy, hyx⟩ := mem_image.mp this
    rwa [← σ.injective hyx], fun h y hy => by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem σ (h hx)⟩

private lemma C4Data.HitP_perm (D : C4Data) (τ : Equiv.Perm (Fin 4)) (hτ) (σ : Equiv.Perm (Fin 6)) (S : M6) :
    ((D.permCycle τ hτ).permColors σ).HitP (permM6 σ S) = D.HitP S := by
  ext q
  simp only [C4Data.HitP, mem_filter, C4Data.permColors_Rset, C4Data.permCycle_Rset, C4Data.permColors_dR, C4Data.permCycle_dR]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  have hf : freeCols ((D.permCycle τ hτ).permColors σ).c ((D.permCycle τ hτ).permColors σ).N q = (freeCols D.c D.N q).image σ :=
    perm_freeCols σ q
  rw [hf, ← m6Of_m6Set S, permM6_m6Of, m6Of_hit_iff, m6Of_hit_iff]
  constructor
  · rintro ⟨i, hi⟩; obtain ⟨hi1, hi2⟩ := mem_inter.mp hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi1; obtain ⟨y, hy, hyx⟩ := mem_image.mp hi2
    exact ⟨x, mem_inter.mpr ⟨hx, σ.injective hyx ▸ hy⟩⟩
  · rintro ⟨x, hx⟩; obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
    exact ⟨σ x, mem_inter.mpr ⟨mem_image_of_mem σ hx1, mem_image_of_mem σ hx2⟩⟩

private lemma C4Data.HitP_permColors (D : C4Data) (σ : Equiv.Perm (Fin 6)) (S : M6) :
    (D.permColors σ).HitP (permM6 σ S) = D.HitP S := by
  ext q
  simp only [C4Data.HitP, mem_filter, C4Data.permColors_Rset, C4Data.permColors_dR]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  have hf : freeCols (D.permColors σ).c (D.permColors σ).N q = (freeCols D.c D.N q).image σ :=
    perm_freeCols σ q
  rw [hf, ← m6Of_m6Set S, permM6_m6Of, m6Of_hit_iff, m6Of_hit_iff]
  constructor
  · rintro ⟨i, hi⟩; obtain ⟨hi1, hi2⟩ := mem_inter.mp hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi1; obtain ⟨y, hy, hyx⟩ := mem_image.mp hi2
    exact ⟨x, mem_inter.mpr ⟨hx, σ.injective hyx ▸ hy⟩⟩
  · rintro ⟨x, hx⟩; obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
    exact ⟨σ x, mem_inter.mpr ⟨mem_image_of_mem σ hx1, mem_image_of_mem σ hx2⟩⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem seqChk0 :
    ((checkConstsTree ⟨0,false,false,false,false,20,2,2,2,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,true,true⟩ tree_o0_c0 && checkConstsTree ⟨0,false,false,false,false,20,2,3,2,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c1 && checkConstsTree ⟨0,false,false,false,false,20,3,3,3,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,true,true⟩ tree_o0_c2 && forallTypes m3 m12 m3 m12 m3 m12 (fun t => !keepBno 0 false false false false m0 t || (checkTreeAtType t true true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c0 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c1 && checkTreeAtType t true true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c2))) = true) ∧
    ((checkConstsTree ⟨1,true,true,true,true,20,2,2,2,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,true,true⟩ tree_o0_c3 && checkConstsTree ⟨1,true,true,true,true,20,2,3,2,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c4 && checkConstsTree ⟨1,true,true,true,true,20,3,3,3,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,true,true⟩ tree_o0_c5 && forallTypes m3 m12 m3 m12 m3 m12 (fun t => !keepBno 1 true true true true m0 t || (checkTreeAtType t true true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c3 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c4 && checkTreeAtType t true true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c5))) = true) ∧
    ((checkConstsTree ⟨1,false,true,true,true,20,2,2,2,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c6 && checkConstsTree ⟨1,false,true,true,true,20,2,3,2,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c7 && checkConstsTree ⟨1,false,true,true,true,20,3,2,3,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c8 && checkConstsTree ⟨1,false,true,true,true,20,3,3,3,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c9 && forallTypes m3 m12 m3 m12 m3 m12 (fun t => !keepBno 1 false true true true m3 t || (checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c6 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c7 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c8 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c9))) = true) ∧
    ((checkConstsTree ⟨1,false,true,false,true,20,2,2,2,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c10 && checkConstsTree ⟨1,false,true,false,true,20,2,3,2,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c11 && checkConstsTree ⟨1,false,true,false,true,20,3,2,3,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c12 && checkConstsTree ⟨1,false,true,false,true,20,3,3,3,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c13 && forallTypes m3 m12 m3 m12 m3 m12 (fun t => !keepBno 1 false true false true m3 t || (checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c10 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c11 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c12 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c13))) = true) ∧
    ((checkConstsTree ⟨0,false,false,false,false,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c0 && checkConstsTree ⟨0,false,false,false,false,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c1 && checkConstsTree ⟨0,false,false,false,false,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c2 && checkConstsTree ⟨0,false,false,false,false,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c3 && checkConstsTree ⟨1,true,true,true,true,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c4 && checkConstsTree ⟨1,true,true,true,true,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c5 && checkConstsTree ⟨1,true,true,true,true,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c6 && checkConstsTree ⟨1,true,true,true,true,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c7 && checkConstsTree ⟨1,false,true,true,true,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c8 && checkConstsTree ⟨1,false,true,true,true,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c9 && checkConstsTree ⟨1,false,true,true,true,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c10 && checkConstsTree ⟨1,false,true,true,true,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c11 && checkConstsTree ⟨1,true,false,true,true,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c12 && checkConstsTree ⟨1,true,false,true,true,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c13 && checkConstsTree ⟨1,true,false,true,true,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c14 && checkConstsTree ⟨1,true,false,true,true,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c15 && checkConstsTree ⟨1,false,true,false,true,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c16 && checkConstsTree ⟨1,false,true,false,true,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c17 && checkConstsTree ⟨1,false,true,false,true,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c18 && checkConstsTree ⟨1,false,true,false,true,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c19 && checkConstsTree ⟨1,true,false,true,false,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c20 && checkConstsTree ⟨1,true,false,true,false,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c21 && checkConstsTree ⟨1,true,false,true,false,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c22 && checkConstsTree ⟨1,true,false,true,false,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c23 && forallTypes m3 m12 m3 m20 m3 m28 (fun t => (!keepBno 0 false false false false m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c0) && (!keepBno 0 false false false false m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c1) && (!keepBno 0 false false false false m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c2) && (!keepBno 0 false false false false m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c3) && (!keepBno 1 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c4) && (!keepBno 1 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c5) && (!keepBno 1 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c6) && (!keepBno 1 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c7) && (!keepBno 1 false true true true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c8) && (!keepBno 1 false true true true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c9) && (!keepBno 1 false true true true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c10) && (!keepBno 1 false true true true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c11) && (!keepBno 1 true false true true m12 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c12) && (!keepBno 1 true false true true m12 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c13) && (!keepBno 1 true false true true m12 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c14) && (!keepBno 1 true false true true m12 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c15) && (!keepBno 1 false true false true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c16) && (!keepBno 1 false true false true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c17) && (!keepBno 1 false true false true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c18) && (!keepBno 1 false true false true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c19) && (!keepBno 1 true false true false m28 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c20) && (!keepBno 1 true false true false m28 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c21) && (!keepBno 1 true false true false m28 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c22) && (!keepBno 1 true false true false m28 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c23))) = true) ∧
    ((checkConstsTree ⟨2,true,true,true,true,20,3,3,3,3,3,1,3,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o2_c0 && forallTypes m3 m12 m3 m48 m3 m60 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o2_c0))) = true) ∧
    ((checkConstsTree ⟨2,true,true,true,true,20,3,3,3,3,2,2,2,2,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o3_c0 && forallTypes m3 m12 m17 m36 m19 m44 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o3_c0))) = true) ∧
    ((checkConstsTree ⟨2,true,true,true,true,19,2,2,2,0,2,1,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o4_c0 && checkConstsTree ⟨2,true,true,true,true,19,2,3,2,1,2,1,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o4_c1 && checkConstsTree ⟨2,true,true,true,true,19,3,2,3,0,2,1,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o4_c2 && checkConstsTree ⟨2,true,true,true,true,19,3,3,3,1,2,1,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o4_c3 && forallTypes m3 m12 m3 m28 m3 m28 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o4_c0) && (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o4_c1) && (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o4_c2) && (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o4_c3))) = true) ∧
    ((checkConstsTree ⟨2,true,true,true,true,19,3,3,3,1,3,1,3,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o5_c0 && forallTypes m3 m12 m3 m52 m3 m60 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o5_c0))) = true) ∧
    ((checkConstsTree ⟨2,true,true,true,true,19,3,3,3,1,2,2,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o6_c0 && forallTypes m3 m12 m17 m44 m19 m44 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o6_c0))) = true) ∧
    ((checkConstsTree ⟨2,true,true,true,true,18,3,3,1,1,2,2,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o7_c0 && forallTypes m3 m12 m19 m44 m19 m44 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o7_c0))) = true) ∧
    ((checkConstsTree ⟨2,true,true,true,true,18,2,0,2,0,2,0,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o8_c0 && checkConstsTree ⟨2,true,true,true,true,18,2,1,2,1,2,0,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o8_c1 && checkConstsTree ⟨2,true,true,true,true,18,3,0,3,0,2,0,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o8_c2 && checkConstsTree ⟨2,true,true,true,true,18,3,1,3,1,2,0,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o8_c3 && forallTypes m3 m28 m3 m28 m3 m28 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o8_c0) && (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o8_c1) && (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o8_c2) && (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o8_c3))) = true) ∧
    ((checkConstsTree ⟨2,true,true,true,true,18,3,1,3,1,3,0,3,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o9_c0 && forallTypes m3 m28 m3 m44 m3 m60 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o9_c0))) = true) ∧
    ((checkConstsTree ⟨2,true,true,true,true,18,3,1,3,1,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o10_c0 && forallTypes m3 m28 m33 m28 m35 m28 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o10_c0))) = true) ∧
    ((checkConstsTree ⟨2,true,true,true,true,17,3,1,1,1,2,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o11_c0 && forallTypes m3 m28 m35 m28 m35 m28 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o11_c0))) = true) ∧
    ((checkConstsTree ⟨2,true,true,true,true,16,1,1,1,1,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,true,false⟩ tree_o12_c0 && forallTypes m7 m56 m7 m56 m7 m56 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t true false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o12_c0))) = true) := by
  have ok_o0_b0_0 : (checkConstsTree ⟨0,false,false,false,false,20,2,2,2,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,true,true⟩ tree_o0_c0 && checkConstsTree ⟨0,false,false,false,false,20,2,3,2,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c1 && checkConstsTree ⟨0,false,false,false,false,20,3,3,3,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,true,true⟩ tree_o0_c2 && forallTypes m3 m12 m3 m12 m3 m12 (fun t => !keepBno 0 false false false false m0 t || (checkTreeAtType t true true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c0 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c1 && checkTreeAtType t true true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c2))) = true := by
      have c : (checkConstsTree ⟨0,false,false,false,false,20,2,2,2,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,true,true⟩ tree_o0_c0 && checkConstsTree ⟨0,false,false,false,false,20,2,3,2,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c1 && checkConstsTree ⟨0,false,false,false,false,20,3,3,3,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,true,true⟩ tree_o0_c2) = true := by decide +kernel
      have a0 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false false false false (fun t => Nat.beq t 0) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a1 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false false false false (fun t => Nat.beq t 1) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a2 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false false false false (fun t => Nat.beq t 2) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a3 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false false false false (fun t => Nat.beq t 3) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a4 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false false false false (fun t => Nat.beq t 4) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a5 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false false false false (fun t => Nat.beq t 5) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have b0 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 0) (fun _ => true) = true := by decide +kernel
      have b1 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 1) (fun _ => true) = true := by decide +kernel
      have b2 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 2) (fun _ => true) = true := by decide +kernel
      have b3 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 3) (fun _ => true) = true := by decide +kernel
      have b4 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 4) (fun _ => true) = true := by decide +kernel
      have b5 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 5) (fun _ => true) = true := by decide +kernel
      have c0 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 0) = true := by decide +kernel
      have c1 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 1) = true := by decide +kernel
      have c2 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 2) = true := by decide +kernel
      have c3 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 3) = true := by decide +kernel
      have c4 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 4) = true := by decide +kernel
      have c5 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 5) = true := by decide +kernel
      have c6 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) = true := by decide +kernel
      have b6 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun _ => true) = true := typesAt_cut2 (le6 c0 c1 c2 c3 c4 c5 c6)
      have a6 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false false false false (fun t => Nat.beq t 6) (fun _ => true) (fun _ => true) = true := typesAt_cut1 (le6 b0 b1 b2 b3 b4 b5 b6)
      have h0 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false false false false (fun _ => true) (fun _ => true) (fun _ => true) = true := typesAt_cut0 (le6 a0 a1 a2 a3 a4 a5 a6)
      have h1 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false false false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h2 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false false true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h3 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false false true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h4 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false true false false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h5 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false true false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h6 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false true true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h7 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p false true true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h8 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p true false false false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h9 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p true false false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h10 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p true false true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h11 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p true false true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h12 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p true true false false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h13 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p true true false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h14 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p true true true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h15 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p true true true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h : forallTypes m3 m12 m3 m12 m3 m12 ok_o0_b0_0_p = true := forallTypes_of fun
        | false, false, false, false => h0
        | false, false, false, true => h1
        | false, false, true, false => h2
        | false, false, true, true => h3
        | false, true, false, false => h4
        | false, true, false, true => h5
        | false, true, true, false => h6
        | false, true, true, true => h7
        | true, false, false, false => h8
        | true, false, false, true => h9
        | true, false, true, false => h10
        | true, false, true, true => h11
        | true, true, false, false => h12
        | true, true, false, true => h13
        | true, true, true, false => h14
        | true, true, true, true => h15
      exact (Bool.and_eq_true _ _).mpr ⟨c, h⟩
  have ok_o0_b1_15 : (checkConstsTree ⟨1,true,true,true,true,20,2,2,2,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,true,true⟩ tree_o0_c3 && checkConstsTree ⟨1,true,true,true,true,20,2,3,2,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c4 && checkConstsTree ⟨1,true,true,true,true,20,3,3,3,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,true,true⟩ tree_o0_c5 && forallTypes m3 m12 m3 m12 m3 m12 (fun t => !keepBno 1 true true true true m0 t || (checkTreeAtType t true true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c3 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c4 && checkTreeAtType t true true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c5))) = true := by
      have c : (checkConstsTree ⟨1,true,true,true,true,20,2,2,2,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,true,true⟩ tree_o0_c3 && checkConstsTree ⟨1,true,true,true,true,20,2,3,2,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c4 && checkConstsTree ⟨1,true,true,true,true,20,3,3,3,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,true,true⟩ tree_o0_c5) = true := by decide +kernel
      have a0 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false false false false (fun t => Nat.beq t 0) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a1 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false false false false (fun t => Nat.beq t 1) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a2 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false false false false (fun t => Nat.beq t 2) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a3 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false false false false (fun t => Nat.beq t 3) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a4 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false false false false (fun t => Nat.beq t 4) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a5 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false false false false (fun t => Nat.beq t 5) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have b0 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 0) (fun _ => true) = true := by decide +kernel
      have b1 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 1) (fun _ => true) = true := by decide +kernel
      have b2 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 2) (fun _ => true) = true := by decide +kernel
      have b3 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 3) (fun _ => true) = true := by decide +kernel
      have b4 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 4) (fun _ => true) = true := by decide +kernel
      have b5 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 5) (fun _ => true) = true := by decide +kernel
      have c0 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 0) = true := by decide +kernel
      have c1 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 1) = true := by decide +kernel
      have c2 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 2) = true := by decide +kernel
      have c3 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 3) = true := by decide +kernel
      have c4 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 4) = true := by decide +kernel
      have c5 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 5) = true := by decide +kernel
      have c6 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) = true := by decide +kernel
      have b6 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun _ => true) = true := typesAt_cut2 (le6 c0 c1 c2 c3 c4 c5 c6)
      have a6 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false false false false (fun t => Nat.beq t 6) (fun _ => true) (fun _ => true) = true := typesAt_cut1 (le6 b0 b1 b2 b3 b4 b5 b6)
      have h0 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false false false false (fun _ => true) (fun _ => true) (fun _ => true) = true := typesAt_cut0 (le6 a0 a1 a2 a3 a4 a5 a6)
      have h1 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false false false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h2 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false false true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h3 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false false true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h4 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false true false false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h5 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false true false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h6 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false true true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h7 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p false true true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h8 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p true false false false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h9 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p true false false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h10 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p true false true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h11 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p true false true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h12 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p true true false false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h13 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p true true false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h14 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p true true true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h15 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p true true true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h : forallTypes m3 m12 m3 m12 m3 m12 ok_o0_b1_15_p = true := forallTypes_of fun
        | false, false, false, false => h0
        | false, false, false, true => h1
        | false, false, true, false => h2
        | false, false, true, true => h3
        | false, true, false, false => h4
        | false, true, false, true => h5
        | false, true, true, false => h6
        | false, true, true, true => h7
        | true, false, false, false => h8
        | true, false, false, true => h9
        | true, false, true, false => h10
        | true, false, true, true => h11
        | true, true, false, false => h12
        | true, true, false, true => h13
        | true, true, true, false => h14
        | true, true, true, true => h15
      exact (Bool.and_eq_true _ _).mpr ⟨c, h⟩
  have ok_o0_b1_14 : (checkConstsTree ⟨1,false,true,true,true,20,2,2,2,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c6 && checkConstsTree ⟨1,false,true,true,true,20,2,3,2,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c7 && checkConstsTree ⟨1,false,true,true,true,20,3,2,3,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c8 && checkConstsTree ⟨1,false,true,true,true,20,3,3,3,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c9 && forallTypes m3 m12 m3 m12 m3 m12 (fun t => !keepBno 1 false true true true m3 t || (checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c6 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c7 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c8 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c9))) = true := by
      have c : (checkConstsTree ⟨1,false,true,true,true,20,2,2,2,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c6 && checkConstsTree ⟨1,false,true,true,true,20,2,3,2,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c7 && checkConstsTree ⟨1,false,true,true,true,20,3,2,3,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c8 && checkConstsTree ⟨1,false,true,true,true,20,3,3,3,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c9) = true := by decide +kernel
      have a0 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false false false false (fun t => Nat.beq t 0) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a1 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false false false false (fun t => Nat.beq t 1) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a2 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false false false false (fun t => Nat.beq t 2) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a3 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false false false false (fun t => Nat.beq t 3) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a4 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false false false false (fun t => Nat.beq t 4) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a5 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false false false false (fun t => Nat.beq t 5) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have b0 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 0) (fun _ => true) = true := by decide +kernel
      have b1 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 1) (fun _ => true) = true := by decide +kernel
      have b2 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 2) (fun _ => true) = true := by decide +kernel
      have b3 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 3) (fun _ => true) = true := by decide +kernel
      have b4 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 4) (fun _ => true) = true := by decide +kernel
      have b5 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 5) (fun _ => true) = true := by decide +kernel
      have c0 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 0) = true := by decide +kernel
      have c1 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 1) = true := by decide +kernel
      have c2 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 2) = true := by decide +kernel
      have c3 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 3) = true := by decide +kernel
      have c4 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 4) = true := by decide +kernel
      have c5 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 5) = true := by decide +kernel
      have c6 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) = true := by decide +kernel
      have b6 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun _ => true) = true := typesAt_cut2 (le6 c0 c1 c2 c3 c4 c5 c6)
      have a6 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false false false false (fun t => Nat.beq t 6) (fun _ => true) (fun _ => true) = true := typesAt_cut1 (le6 b0 b1 b2 b3 b4 b5 b6)
      have h0 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false false false false (fun _ => true) (fun _ => true) (fun _ => true) = true := typesAt_cut0 (le6 a0 a1 a2 a3 a4 a5 a6)
      have h1 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false false false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h2 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false false true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h3 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false false true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h4 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false true false false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h5 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false true false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h6 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false true true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h7 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p false true true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h8 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p true false false false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h9 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p true false false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h10 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p true false true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h11 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p true false true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h12 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p true true false false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h13 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p true true false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h14 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p true true true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h15 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p true true true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h : forallTypes m3 m12 m3 m12 m3 m12 ok_o0_b1_14_p = true := forallTypes_of fun
        | false, false, false, false => h0
        | false, false, false, true => h1
        | false, false, true, false => h2
        | false, false, true, true => h3
        | false, true, false, false => h4
        | false, true, false, true => h5
        | false, true, true, false => h6
        | false, true, true, true => h7
        | true, false, false, false => h8
        | true, false, false, true => h9
        | true, false, true, false => h10
        | true, false, true, true => h11
        | true, true, false, false => h12
        | true, true, false, true => h13
        | true, true, true, false => h14
        | true, true, true, true => h15
      exact (Bool.and_eq_true _ _).mpr ⟨c, h⟩
  have ok_o0_b1_10 : (checkConstsTree ⟨1,false,true,false,true,20,2,2,2,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c10 && checkConstsTree ⟨1,false,true,false,true,20,2,3,2,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c11 && checkConstsTree ⟨1,false,true,false,true,20,3,2,3,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c12 && checkConstsTree ⟨1,false,true,false,true,20,3,3,3,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c13 && forallTypes m3 m12 m3 m12 m3 m12 (fun t => !keepBno 1 false true false true m3 t || (checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c10 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c11 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c12 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c13))) = true := by
      have c : (checkConstsTree ⟨1,false,true,false,true,20,2,2,2,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c10 && checkConstsTree ⟨1,false,true,false,true,20,2,3,2,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c11 && checkConstsTree ⟨1,false,true,false,true,20,3,2,3,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c12 && checkConstsTree ⟨1,false,true,false,true,20,3,3,3,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c13) = true := by decide +kernel
      have a0 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false false false false (fun t => Nat.beq t 0) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a1 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false false false false (fun t => Nat.beq t 1) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a2 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false false false false (fun t => Nat.beq t 2) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a3 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false false false false (fun t => Nat.beq t 3) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a4 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false false false false (fun t => Nat.beq t 4) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a5 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false false false false (fun t => Nat.beq t 5) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have b0 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 0) (fun _ => true) = true := by decide +kernel
      have b1 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 1) (fun _ => true) = true := by decide +kernel
      have b2 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 2) (fun _ => true) = true := by decide +kernel
      have b3 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 3) (fun _ => true) = true := by decide +kernel
      have b4 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 4) (fun _ => true) = true := by decide +kernel
      have b5 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 5) (fun _ => true) = true := by decide +kernel
      have c0 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 0) = true := by decide +kernel
      have c1 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 1) = true := by decide +kernel
      have c2 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 2) = true := by decide +kernel
      have c3 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 3) = true := by decide +kernel
      have c4 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 4) = true := by decide +kernel
      have c5 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 5) = true := by decide +kernel
      have c6 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) = true := by decide +kernel
      have b6 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun _ => true) = true := typesAt_cut2 (le6 c0 c1 c2 c3 c4 c5 c6)
      have a6 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false false false false (fun t => Nat.beq t 6) (fun _ => true) (fun _ => true) = true := typesAt_cut1 (le6 b0 b1 b2 b3 b4 b5 b6)
      have h0 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false false false false (fun _ => true) (fun _ => true) (fun _ => true) = true := typesAt_cut0 (le6 a0 a1 a2 a3 a4 a5 a6)
      have h1 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false false false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h2 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false false true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h3 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false false true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h4 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false true false false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h5 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false true false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h6 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false true true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h7 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p false true true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h8 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p true false false false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h9 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p true false false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h10 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p true false true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h11 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p true false true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h12 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p true true false false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h13 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p true true false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h14 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p true true true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h15 : typesAt m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p true true true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h : forallTypes m3 m12 m3 m12 m3 m12 ok_o0_b1_10_p = true := forallTypes_of fun
        | false, false, false, false => h0
        | false, false, false, true => h1
        | false, false, true, false => h2
        | false, false, true, true => h3
        | false, true, false, false => h4
        | false, true, false, true => h5
        | false, true, true, false => h6
        | false, true, true, true => h7
        | true, false, false, false => h8
        | true, false, false, true => h9
        | true, false, true, false => h10
        | true, false, true, true => h11
        | true, true, false, false => h12
        | true, true, false, true => h13
        | true, true, true, false => h14
        | true, true, true, true => h15
      exact (Bool.and_eq_true _ _).mpr ⟨c, h⟩
  have ok_o1 : (checkConstsTree ⟨0,false,false,false,false,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c0 && checkConstsTree ⟨0,false,false,false,false,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c1 && checkConstsTree ⟨0,false,false,false,false,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c2 && checkConstsTree ⟨0,false,false,false,false,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c3 && checkConstsTree ⟨1,true,true,true,true,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c4 && checkConstsTree ⟨1,true,true,true,true,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c5 && checkConstsTree ⟨1,true,true,true,true,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c6 && checkConstsTree ⟨1,true,true,true,true,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c7 && checkConstsTree ⟨1,false,true,true,true,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c8 && checkConstsTree ⟨1,false,true,true,true,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c9 && checkConstsTree ⟨1,false,true,true,true,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c10 && checkConstsTree ⟨1,false,true,true,true,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c11 && checkConstsTree ⟨1,true,false,true,true,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c12 && checkConstsTree ⟨1,true,false,true,true,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c13 && checkConstsTree ⟨1,true,false,true,true,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c14 && checkConstsTree ⟨1,true,false,true,true,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c15 && checkConstsTree ⟨1,false,true,false,true,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c16 && checkConstsTree ⟨1,false,true,false,true,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c17 && checkConstsTree ⟨1,false,true,false,true,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c18 && checkConstsTree ⟨1,false,true,false,true,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c19 && checkConstsTree ⟨1,true,false,true,false,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c20 && checkConstsTree ⟨1,true,false,true,false,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c21 && checkConstsTree ⟨1,true,false,true,false,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c22 && checkConstsTree ⟨1,true,false,true,false,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c23 && forallTypes m3 m12 m3 m20 m3 m28 (fun t => (!keepBno 0 false false false false m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c0) && (!keepBno 0 false false false false m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c1) && (!keepBno 0 false false false false m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c2) && (!keepBno 0 false false false false m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c3) && (!keepBno 1 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c4) && (!keepBno 1 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c5) && (!keepBno 1 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c6) && (!keepBno 1 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c7) && (!keepBno 1 false true true true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c8) && (!keepBno 1 false true true true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c9) && (!keepBno 1 false true true true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c10) && (!keepBno 1 false true true true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c11) && (!keepBno 1 true false true true m12 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c12) && (!keepBno 1 true false true true m12 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c13) && (!keepBno 1 true false true true m12 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c14) && (!keepBno 1 true false true true m12 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c15) && (!keepBno 1 false true false true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c16) && (!keepBno 1 false true false true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c17) && (!keepBno 1 false true false true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c18) && (!keepBno 1 false true false true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c19) && (!keepBno 1 true false true false m28 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c20) && (!keepBno 1 true false true false m28 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c21) && (!keepBno 1 true false true false m28 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c22) && (!keepBno 1 true false true false m28 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c23))) = true := by
      have c : (checkConstsTree ⟨0,false,false,false,false,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c0 && checkConstsTree ⟨0,false,false,false,false,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c1 && checkConstsTree ⟨0,false,false,false,false,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c2 && checkConstsTree ⟨0,false,false,false,false,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c3 && checkConstsTree ⟨1,true,true,true,true,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c4 && checkConstsTree ⟨1,true,true,true,true,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c5 && checkConstsTree ⟨1,true,true,true,true,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c6 && checkConstsTree ⟨1,true,true,true,true,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c7 && checkConstsTree ⟨1,false,true,true,true,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c8 && checkConstsTree ⟨1,false,true,true,true,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c9 && checkConstsTree ⟨1,false,true,true,true,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c10 && checkConstsTree ⟨1,false,true,true,true,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c11 && checkConstsTree ⟨1,true,false,true,true,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c12 && checkConstsTree ⟨1,true,false,true,true,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c13 && checkConstsTree ⟨1,true,false,true,true,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c14 && checkConstsTree ⟨1,true,false,true,true,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c15 && checkConstsTree ⟨1,false,true,false,true,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c16 && checkConstsTree ⟨1,false,true,false,true,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c17 && checkConstsTree ⟨1,false,true,false,true,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c18 && checkConstsTree ⟨1,false,true,false,true,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c19 && checkConstsTree ⟨1,true,false,true,false,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c20 && checkConstsTree ⟨1,true,false,true,false,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c21 && checkConstsTree ⟨1,true,false,true,false,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c22 && checkConstsTree ⟨1,true,false,true,false,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c23) = true := by decide +kernel
      have a0 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false false false false (fun t => Nat.beq t 0) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a1 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false false false false (fun t => Nat.beq t 1) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a2 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false false false false (fun t => Nat.beq t 2) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a3 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false false false false (fun t => Nat.beq t 3) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a4 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false false false false (fun t => Nat.beq t 4) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a5 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false false false false (fun t => Nat.beq t 5) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have b0 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 0) (fun _ => true) = true := by decide +kernel
      have b1 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 1) (fun _ => true) = true := by decide +kernel
      have b2 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 2) (fun _ => true) = true := by decide +kernel
      have b3 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 3) (fun _ => true) = true := by decide +kernel
      have b4 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 4) (fun _ => true) = true := by decide +kernel
      have b5 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 5) (fun _ => true) = true := by decide +kernel
      have c0 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 0) = true := by decide +kernel
      have c1 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 1) = true := by decide +kernel
      have c2 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 2) = true := by decide +kernel
      have c3 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 3) = true := by decide +kernel
      have c4 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 4) = true := by decide +kernel
      have c5 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 5) = true := by decide +kernel
      have c6 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) = true := by decide +kernel
      have b6 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun _ => true) = true := typesAt_cut2 (le6 c0 c1 c2 c3 c4 c5 c6)
      have a6 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false false false false (fun t => Nat.beq t 6) (fun _ => true) (fun _ => true) = true := typesAt_cut1 (le6 b0 b1 b2 b3 b4 b5 b6)
      have h0 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false false false false (fun _ => true) (fun _ => true) (fun _ => true) = true := typesAt_cut0 (le6 a0 a1 a2 a3 a4 a5 a6)
      have h1 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false false false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h2 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false false true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h3 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false false true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h4 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false true false false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h5 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false true false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h6 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false true true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h7 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p false true true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h8 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p true false false false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h9 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p true false false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h10 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p true false true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h11 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p true false true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h12 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p true true false false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h13 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p true true false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h14 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p true true true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h15 : typesAt m3 m12 m3 m20 m3 m28 ok_o1_p true true true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h : forallTypes m3 m12 m3 m20 m3 m28 ok_o1_p = true := forallTypes_of fun
        | false, false, false, false => h0
        | false, false, false, true => h1
        | false, false, true, false => h2
        | false, false, true, true => h3
        | false, true, false, false => h4
        | false, true, false, true => h5
        | false, true, true, false => h6
        | false, true, true, true => h7
        | true, false, false, false => h8
        | true, false, false, true => h9
        | true, false, true, false => h10
        | true, false, true, true => h11
        | true, true, false, false => h12
        | true, true, false, true => h13
        | true, true, true, false => h14
        | true, true, true, true => h15
      exact (Bool.and_eq_true _ _).mpr ⟨c, h⟩
  have ok_o2 : (checkConstsTree ⟨2,true,true,true,true,20,3,3,3,3,3,1,3,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o2_c0 && forallTypes m3 m12 m3 m48 m3 m60 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o2_c0))) = true := by decide +kernel
  have ok_o3 : (checkConstsTree ⟨2,true,true,true,true,20,3,3,3,3,2,2,2,2,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o3_c0 && forallTypes m3 m12 m17 m36 m19 m44 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o3_c0))) = true := by decide +kernel
  have ok_o4 : (checkConstsTree ⟨2,true,true,true,true,19,2,2,2,0,2,1,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o4_c0 && checkConstsTree ⟨2,true,true,true,true,19,2,3,2,1,2,1,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o4_c1 && checkConstsTree ⟨2,true,true,true,true,19,3,2,3,0,2,1,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o4_c2 && checkConstsTree ⟨2,true,true,true,true,19,3,3,3,1,2,1,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o4_c3 && forallTypes m3 m12 m3 m28 m3 m28 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o4_c0) && (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o4_c1) && (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o4_c2) && (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o4_c3))) = true := by
      have c : (checkConstsTree ⟨2,true,true,true,true,19,2,2,2,0,2,1,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o4_c0 && checkConstsTree ⟨2,true,true,true,true,19,2,3,2,1,2,1,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o4_c1 && checkConstsTree ⟨2,true,true,true,true,19,3,2,3,0,2,1,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o4_c2 && checkConstsTree ⟨2,true,true,true,true,19,3,3,3,1,2,1,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o4_c3) = true := by decide +kernel
      have a0 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false false false false (fun t => Nat.beq t 0) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a1 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false false false false (fun t => Nat.beq t 1) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a2 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false false false false (fun t => Nat.beq t 2) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a3 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false false false false (fun t => Nat.beq t 3) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a4 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false false false false (fun t => Nat.beq t 4) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a5 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false false false false (fun t => Nat.beq t 5) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have b0 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 0) (fun _ => true) = true := by decide +kernel
      have b1 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 1) (fun _ => true) = true := by decide +kernel
      have b2 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 2) (fun _ => true) = true := by decide +kernel
      have b3 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 3) (fun _ => true) = true := by decide +kernel
      have b4 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 4) (fun _ => true) = true := by decide +kernel
      have b5 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 5) (fun _ => true) = true := by decide +kernel
      have c0 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 0) = true := by decide +kernel
      have c1 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 1) = true := by decide +kernel
      have c2 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 2) = true := by decide +kernel
      have c3 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 3) = true := by decide +kernel
      have c4 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 4) = true := by decide +kernel
      have c5 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 5) = true := by decide +kernel
      have c6 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) = true := by decide +kernel
      have b6 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun _ => true) = true := typesAt_cut2 (le6 c0 c1 c2 c3 c4 c5 c6)
      have a6 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false false false false (fun t => Nat.beq t 6) (fun _ => true) (fun _ => true) = true := typesAt_cut1 (le6 b0 b1 b2 b3 b4 b5 b6)
      have h0 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false false false false (fun _ => true) (fun _ => true) (fun _ => true) = true := typesAt_cut0 (le6 a0 a1 a2 a3 a4 a5 a6)
      have h1 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false false false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h2 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false false true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h3 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false false true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h4 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false true false false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h5 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false true false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h6 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false true true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h7 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p false true true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h8 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p true false false false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h9 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p true false false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h10 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p true false true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h11 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p true false true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h12 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p true true false false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h13 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p true true false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h14 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p true true true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h15 : typesAt m3 m12 m3 m28 m3 m28 ok_o4_p true true true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h : forallTypes m3 m12 m3 m28 m3 m28 ok_o4_p = true := forallTypes_of fun
        | false, false, false, false => h0
        | false, false, false, true => h1
        | false, false, true, false => h2
        | false, false, true, true => h3
        | false, true, false, false => h4
        | false, true, false, true => h5
        | false, true, true, false => h6
        | false, true, true, true => h7
        | true, false, false, false => h8
        | true, false, false, true => h9
        | true, false, true, false => h10
        | true, false, true, true => h11
        | true, true, false, false => h12
        | true, true, false, true => h13
        | true, true, true, false => h14
        | true, true, true, true => h15
      exact (Bool.and_eq_true _ _).mpr ⟨c, h⟩
  have ok_o5 : (checkConstsTree ⟨2,true,true,true,true,19,3,3,3,1,3,1,3,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o5_c0 && forallTypes m3 m12 m3 m52 m3 m60 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o5_c0))) = true := by decide +kernel
  have ok_o6 : (checkConstsTree ⟨2,true,true,true,true,19,3,3,3,1,2,2,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o6_c0 && forallTypes m3 m12 m17 m44 m19 m44 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o6_c0))) = true := by decide +kernel
  have ok_o7 : (checkConstsTree ⟨2,true,true,true,true,18,3,3,1,1,2,2,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o7_c0 && forallTypes m3 m12 m19 m44 m19 m44 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o7_c0))) = true := by decide +kernel
  have ok_o8 : (checkConstsTree ⟨2,true,true,true,true,18,2,0,2,0,2,0,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o8_c0 && checkConstsTree ⟨2,true,true,true,true,18,2,1,2,1,2,0,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o8_c1 && checkConstsTree ⟨2,true,true,true,true,18,3,0,3,0,2,0,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o8_c2 && checkConstsTree ⟨2,true,true,true,true,18,3,1,3,1,2,0,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o8_c3 && forallTypes m3 m28 m3 m28 m3 m28 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o8_c0) && (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o8_c1) && (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o8_c2) && (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o8_c3))) = true := by
      have c : (checkConstsTree ⟨2,true,true,true,true,18,2,0,2,0,2,0,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o8_c0 && checkConstsTree ⟨2,true,true,true,true,18,2,1,2,1,2,0,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o8_c1 && checkConstsTree ⟨2,true,true,true,true,18,3,0,3,0,2,0,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o8_c2 && checkConstsTree ⟨2,true,true,true,true,18,3,1,3,1,2,0,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o8_c3) = true := by decide +kernel
      have a0 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false false false false (fun t => Nat.beq t 0) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a1 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false false false false (fun t => Nat.beq t 1) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a2 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false false false false (fun t => Nat.beq t 2) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a3 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false false false false (fun t => Nat.beq t 3) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a4 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false false false false (fun t => Nat.beq t 4) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have a5 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false false false false (fun t => Nat.beq t 5) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have b0 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 0) (fun _ => true) = true := by decide +kernel
      have b1 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 1) (fun _ => true) = true := by decide +kernel
      have b2 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 2) (fun _ => true) = true := by decide +kernel
      have b3 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 3) (fun _ => true) = true := by decide +kernel
      have b4 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 4) (fun _ => true) = true := by decide +kernel
      have b5 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 5) (fun _ => true) = true := by decide +kernel
      have c0 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 0) = true := by decide +kernel
      have c1 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 1) = true := by decide +kernel
      have c2 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 2) = true := by decide +kernel
      have c3 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 3) = true := by decide +kernel
      have c4 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 4) = true := by decide +kernel
      have c5 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 5) = true := by decide +kernel
      have c6 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) = true := by decide +kernel
      have b6 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false false false false (fun t => Nat.beq t 6) (fun t => Nat.beq t 6) (fun _ => true) = true := typesAt_cut2 (le6 c0 c1 c2 c3 c4 c5 c6)
      have a6 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false false false false (fun t => Nat.beq t 6) (fun _ => true) (fun _ => true) = true := typesAt_cut1 (le6 b0 b1 b2 b3 b4 b5 b6)
      have h0 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false false false false (fun _ => true) (fun _ => true) (fun _ => true) = true := typesAt_cut0 (le6 a0 a1 a2 a3 a4 a5 a6)
      have h1 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false false false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h2 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false false true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h3 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false false true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h4 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false true false false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h5 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false true false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h6 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false true true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h7 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p false true true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h8 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p true false false false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h9 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p true false false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h10 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p true false true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h11 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p true false true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h12 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p true true false false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h13 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p true true false true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h14 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p true true true false (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h15 : typesAt m3 m28 m3 m28 m3 m28 ok_o8_p true true true true (fun _ => true) (fun _ => true) (fun _ => true) = true := by decide +kernel
      have h : forallTypes m3 m28 m3 m28 m3 m28 ok_o8_p = true := forallTypes_of fun
        | false, false, false, false => h0
        | false, false, false, true => h1
        | false, false, true, false => h2
        | false, false, true, true => h3
        | false, true, false, false => h4
        | false, true, false, true => h5
        | false, true, true, false => h6
        | false, true, true, true => h7
        | true, false, false, false => h8
        | true, false, false, true => h9
        | true, false, true, false => h10
        | true, false, true, true => h11
        | true, true, false, false => h12
        | true, true, false, true => h13
        | true, true, true, false => h14
        | true, true, true, true => h15
      exact (Bool.and_eq_true _ _).mpr ⟨c, h⟩
  have ok_o9 : (checkConstsTree ⟨2,true,true,true,true,18,3,1,3,1,3,0,3,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o9_c0 && forallTypes m3 m28 m3 m44 m3 m60 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o9_c0))) = true := by decide +kernel
  have ok_o10 : (checkConstsTree ⟨2,true,true,true,true,18,3,1,3,1,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o10_c0 && forallTypes m3 m28 m33 m28 m35 m28 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o10_c0))) = true := by decide +kernel
  have ok_o11 : (checkConstsTree ⟨2,true,true,true,true,17,3,1,1,1,2,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o11_c0 && forallTypes m3 m28 m35 m28 m35 m28 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o11_c0))) = true := by decide +kernel
  have ok_o12 : (checkConstsTree ⟨2,true,true,true,true,16,1,1,1,1,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,true,false⟩ tree_o12_c0 && forallTypes m7 m56 m7 m56 m7 m56 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t true false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o12_c0))) = true := by decide +kernel
  exact ⟨ok_o0_b0_0, ok_o0_b1_15, ok_o0_b1_14, ok_o0_b1_10, ok_o1, ok_o2, ok_o3, ok_o4, ok_o5, ok_o6, ok_o7, ok_o8, ok_o9, ok_o10, ok_o11, ok_o12⟩

private theorem ok_o0_b0_0 : (checkConstsTree ⟨0,false,false,false,false,20,2,2,2,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,true,true⟩ tree_o0_c0 && checkConstsTree ⟨0,false,false,false,false,20,2,3,2,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c1 && checkConstsTree ⟨0,false,false,false,false,20,3,3,3,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,true,true⟩ tree_o0_c2 && forallTypes m3 m12 m3 m12 m3 m12 (fun t => !keepBno 0 false false false false m0 t || (checkTreeAtType t true true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c0 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c1 && checkTreeAtType t true true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c2))) = true := seqChk0.1
private theorem ok_o0_b1_15 : (checkConstsTree ⟨1,true,true,true,true,20,2,2,2,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,true,true⟩ tree_o0_c3 && checkConstsTree ⟨1,true,true,true,true,20,2,3,2,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c4 && checkConstsTree ⟨1,true,true,true,true,20,3,3,3,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,true,true⟩ tree_o0_c5 && forallTypes m3 m12 m3 m12 m3 m12 (fun t => !keepBno 1 true true true true m0 t || (checkTreeAtType t true true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c3 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c4 && checkTreeAtType t true true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c5))) = true := seqChk0.2.1
private theorem ok_o0_b1_14 : (checkConstsTree ⟨1,false,true,true,true,20,2,2,2,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c6 && checkConstsTree ⟨1,false,true,true,true,20,2,3,2,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c7 && checkConstsTree ⟨1,false,true,true,true,20,3,2,3,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c8 && checkConstsTree ⟨1,false,true,true,true,20,3,3,3,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c9 && forallTypes m3 m12 m3 m12 m3 m12 (fun t => !keepBno 1 false true true true m3 t || (checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c6 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c7 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c8 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c9))) = true := seqChk0.2.2.1
private theorem ok_o0_b1_10 : (checkConstsTree ⟨1,false,true,false,true,20,2,2,2,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c10 && checkConstsTree ⟨1,false,true,false,true,20,2,3,2,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c11 && checkConstsTree ⟨1,false,true,false,true,20,3,2,3,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c12 && checkConstsTree ⟨1,false,true,false,true,20,3,3,3,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c13 && forallTypes m3 m12 m3 m12 m3 m12 (fun t => !keepBno 1 false true false true m3 t || (checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c10 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c11 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c12 && checkTreeAtType t false true 0 8 0 8 0 8 0 8 0 8 8 8 tree_o0_c13))) = true := seqChk0.2.2.2.1
private theorem ok_o1 : (checkConstsTree ⟨0,false,false,false,false,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c0 && checkConstsTree ⟨0,false,false,false,false,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c1 && checkConstsTree ⟨0,false,false,false,false,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c2 && checkConstsTree ⟨0,false,false,false,false,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c3 && checkConstsTree ⟨1,true,true,true,true,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c4 && checkConstsTree ⟨1,true,true,true,true,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c5 && checkConstsTree ⟨1,true,true,true,true,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c6 && checkConstsTree ⟨1,true,true,true,true,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c7 && checkConstsTree ⟨1,false,true,true,true,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c8 && checkConstsTree ⟨1,false,true,true,true,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c9 && checkConstsTree ⟨1,false,true,true,true,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c10 && checkConstsTree ⟨1,false,true,true,true,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c11 && checkConstsTree ⟨1,true,false,true,true,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c12 && checkConstsTree ⟨1,true,false,true,true,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c13 && checkConstsTree ⟨1,true,false,true,true,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c14 && checkConstsTree ⟨1,true,false,true,true,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c15 && checkConstsTree ⟨1,false,true,false,true,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c16 && checkConstsTree ⟨1,false,true,false,true,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c17 && checkConstsTree ⟨1,false,true,false,true,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c18 && checkConstsTree ⟨1,false,true,false,true,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c19 && checkConstsTree ⟨1,true,false,true,false,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c20 && checkConstsTree ⟨1,true,false,true,false,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c21 && checkConstsTree ⟨1,true,false,true,false,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c22 && checkConstsTree ⟨1,true,false,true,false,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c23 && forallTypes m3 m12 m3 m20 m3 m28 (fun t => (!keepBno 0 false false false false m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c0) && (!keepBno 0 false false false false m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c1) && (!keepBno 0 false false false false m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c2) && (!keepBno 0 false false false false m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c3) && (!keepBno 1 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c4) && (!keepBno 1 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c5) && (!keepBno 1 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c6) && (!keepBno 1 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c7) && (!keepBno 1 false true true true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c8) && (!keepBno 1 false true true true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c9) && (!keepBno 1 false true true true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c10) && (!keepBno 1 false true true true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c11) && (!keepBno 1 true false true true m12 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c12) && (!keepBno 1 true false true true m12 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c13) && (!keepBno 1 true false true true m12 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c14) && (!keepBno 1 true false true true m12 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c15) && (!keepBno 1 false true false true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c16) && (!keepBno 1 false true false true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c17) && (!keepBno 1 false true false true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c18) && (!keepBno 1 false true false true m3 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c19) && (!keepBno 1 true false true false m28 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c20) && (!keepBno 1 true false true false m28 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c21) && (!keepBno 1 true false true false m28 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c22) && (!keepBno 1 true false true false m28 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o1_c23))) = true := seqChk0.2.2.2.2.1
private theorem ok_o2 : (checkConstsTree ⟨2,true,true,true,true,20,3,3,3,3,3,1,3,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o2_c0 && forallTypes m3 m12 m3 m48 m3 m60 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o2_c0))) = true := seqChk0.2.2.2.2.2.1
private theorem ok_o3 : (checkConstsTree ⟨2,true,true,true,true,20,3,3,3,3,2,2,2,2,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o3_c0 && forallTypes m3 m12 m17 m36 m19 m44 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o3_c0))) = true := seqChk0.2.2.2.2.2.2.1
private theorem ok_o4 : (checkConstsTree ⟨2,true,true,true,true,19,2,2,2,0,2,1,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o4_c0 && checkConstsTree ⟨2,true,true,true,true,19,2,3,2,1,2,1,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o4_c1 && checkConstsTree ⟨2,true,true,true,true,19,3,2,3,0,2,1,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o4_c2 && checkConstsTree ⟨2,true,true,true,true,19,3,3,3,1,2,1,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o4_c3 && forallTypes m3 m12 m3 m28 m3 m28 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o4_c0) && (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o4_c1) && (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o4_c2) && (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o4_c3))) = true := seqChk0.2.2.2.2.2.2.2.1
private theorem ok_o5 : (checkConstsTree ⟨2,true,true,true,true,19,3,3,3,1,3,1,3,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o5_c0 && forallTypes m3 m12 m3 m52 m3 m60 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o5_c0))) = true := seqChk0.2.2.2.2.2.2.2.2.1
private theorem ok_o6 : (checkConstsTree ⟨2,true,true,true,true,19,3,3,3,1,2,2,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o6_c0 && forallTypes m3 m12 m17 m44 m19 m44 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o6_c0))) = true := seqChk0.2.2.2.2.2.2.2.2.2.1
private theorem ok_o7 : (checkConstsTree ⟨2,true,true,true,true,18,3,3,1,1,2,2,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o7_c0 && forallTypes m3 m12 m19 m44 m19 m44 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o7_c0))) = true := seqChk0.2.2.2.2.2.2.2.2.2.2.1
private theorem ok_o8 : (checkConstsTree ⟨2,true,true,true,true,18,2,0,2,0,2,0,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o8_c0 && checkConstsTree ⟨2,true,true,true,true,18,2,1,2,1,2,0,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o8_c1 && checkConstsTree ⟨2,true,true,true,true,18,3,0,3,0,2,0,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o8_c2 && checkConstsTree ⟨2,true,true,true,true,18,3,1,3,1,2,0,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o8_c3 && forallTypes m3 m28 m3 m28 m3 m28 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o8_c0) && (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o8_c1) && (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o8_c2) && (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o8_c3))) = true := seqChk0.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ok_o9 : (checkConstsTree ⟨2,true,true,true,true,18,3,1,3,1,3,0,3,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o9_c0 && forallTypes m3 m28 m3 m44 m3 m60 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o9_c0))) = true := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ok_o10 : (checkConstsTree ⟨2,true,true,true,true,18,3,1,3,1,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o10_c0 && forallTypes m3 m28 m33 m28 m35 m28 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o10_c0))) = true := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ok_o11 : (checkConstsTree ⟨2,true,true,true,true,17,3,1,1,1,2,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o11_c0 && forallTypes m3 m28 m35 m28 m35 m28 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t false false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o11_c0))) = true := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ok_o12 : (checkConstsTree ⟨2,true,true,true,true,16,1,1,1,1,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,true,false⟩ tree_o12_c0 && forallTypes m7 m56 m7 m56 m7 m56 (fun t => (!keepBno 2 true true true true m0 t || checkTreeAtType t true false 0 8 0 8 0 8 0 8 0 8 8 8 tree_o12_c0))) = true := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/- Orbit-by-orbit refutation lemmas (orbits 0..12) -/

private lemma kill_o2 (D : C4Data)
    (hf0 : m6Of (D.F 0) = m3) (hf1 : m6Of (D.F 1) = m12)
    (hf2 : m6Of (D.F 2) = m3) (hf3 : m6Of (D.F 3) = m48) : False := by
  obtain ⟨hdT, hdegN, hun⟩ := D.orbit_basics hf0 hf1 hf2 hf3
  have hdT0 : d D.T (D.f 0) = 1 := by rw [hdT 0]; decide
  have hdT1 : d D.T (D.f 1) = 1 := by rw [hdT 1]; decide
  have hdT2 : d D.T (D.f 2) = 1 := by rw [hdT 2]; decide
  have hdT3 : d D.T (D.f 3) = 1 := by rw [hdT 3]; decide
  have hdN0 : degN D.N (D.f 0) = 3 := by rw [hdegN 0]; decide
  have hdN1 : degN D.N (D.f 1) = 3 := by rw [hdegN 1]; decide
  have hdN2 : degN D.N (D.f 2) = 3 := by rw [hdegN 2]; decide
  have hdN3 : degN D.N (D.f 3) = 3 := by rw [hdegN 3]; decide
  have hu0 : (D.untrigCols 0).card = 0 := by rw [hun 0]; decide
  have hu1 : (D.untrigCols 1).card = 2 := by rw [hun 1]; decide
  have hu2 : (D.untrigCols 2).card = 0 := by rw [hun 2]; decide
  have hu3 : (D.untrigCols 3).card = 2 := by rw [hun 3]; decide
  have hno02 := D.no_diag_N hf0 hf1 hf2 hf3 (a := 0) (b := 2) rfl (by decide)
  have hno13 := D.no_diag_N hf0 hf1 hf2 hf3 (a := 1) (b := 3) rfl (by decide)
  have hno20 : ¬ ∃ i : Fin 6, ({D.f 2, D.f 0} : Blk) ∈ D.N i := fun ⟨i, hi⟩ => hno02 ⟨i, by rw [pair_comm]; exact hi⟩
  have hno31 : ¬ ∃ i : Fin 6, ({D.f 3, D.f 1} : Blk) ∈ D.N i := fun ⟨i, hi⟩ => hno13 ⟨i, by rw [pair_comm]; exact hi⟩
  have hok := Bool.and_eq_true _ _ |>.mp ok_o2
  refine D.fire_tree (s0 := m3) (s1 := m60) ⟨2,true,true,true,true,20,3,3,3,3,3,1,3,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o2_c0 hok.1
    (fun q _ => by simpa [keepBno] using D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q))
    (fun h => by cases h)
    (by dsimp only; omega)
    (fun v => by
      fin_cases v
      · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, hno02, hdN0] at hr ⊢; exact hr
      · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, hno13, hdN1] at hr ⊢; exact hr
      · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, hno20, hdN2] at hr ⊢; exact hr
      · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, hno31, hdN3] at hr ⊢; exact hr)
    (fun v => by
      fin_cases v
      · have h2 := (D.rem_and_nt 0).2 (fun i hi => absurd ⟨i, hi⟩ hno02); rw [hdN0, hu0] at h2; exact h2
      · have h2 := (D.rem_and_nt 1).2 (fun i hi => absurd ⟨i, hi⟩ hno13); rw [hdN1, hu1] at h2; exact h2
      · have h2 := (D.rem_and_nt 2).2 (fun i hi => absurd ⟨i, hi⟩ hno20); rw [hdN2, hu2] at h2; exact h2
      · have h2 := (D.rem_and_nt 3).2 (fun i hi => absurd ⟨i, hi⟩ hno31); rw [hdN3, hu3] at h2; exact h2)
    (fun h => by cases h) (fun h => by cases h) (by simp)

private lemma kill_o3 (D : C4Data)
    (hf0 : m6Of (D.F 0) = m3) (hf1 : m6Of (D.F 1) = m12)
    (hf2 : m6Of (D.F 2) = m17) (hf3 : m6Of (D.F 3) = m36) : False := by
  obtain ⟨hdT, hdegN, hun⟩ := D.orbit_basics hf0 hf1 hf2 hf3
  have hdT0 : d D.T (D.f 0) = 1 := by rw [hdT 0]; decide
  have hdT1 : d D.T (D.f 1) = 1 := by rw [hdT 1]; decide
  have hdT2 : d D.T (D.f 2) = 1 := by rw [hdT 2]; decide
  have hdT3 : d D.T (D.f 3) = 1 := by rw [hdT 3]; decide
  have hdN0 : degN D.N (D.f 0) = 3 := by rw [hdegN 0]; decide
  have hdN1 : degN D.N (D.f 1) = 3 := by rw [hdegN 1]; decide
  have hdN2 : degN D.N (D.f 2) = 3 := by rw [hdegN 2]; decide
  have hdN3 : degN D.N (D.f 3) = 3 := by rw [hdegN 3]; decide
  have hu0 : (D.untrigCols 0).card = 1 := by rw [hun 0]; decide
  have hu1 : (D.untrigCols 1).card = 1 := by rw [hun 1]; decide
  have hu2 : (D.untrigCols 2).card = 1 := by rw [hun 2]; decide
  have hu3 : (D.untrigCols 3).card = 1 := by rw [hun 3]; decide
  have hno02 := D.no_diag_N hf0 hf1 hf2 hf3 (a := 0) (b := 2) rfl (by decide)
  have hno13 := D.no_diag_N hf0 hf1 hf2 hf3 (a := 1) (b := 3) rfl (by decide)
  have hno20 : ¬ ∃ i : Fin 6, ({D.f 2, D.f 0} : Blk) ∈ D.N i := fun ⟨i, hi⟩ => hno02 ⟨i, by rw [pair_comm]; exact hi⟩
  have hno31 : ¬ ∃ i : Fin 6, ({D.f 3, D.f 1} : Blk) ∈ D.N i := fun ⟨i, hi⟩ => hno13 ⟨i, by rw [pair_comm]; exact hi⟩
  have hok := Bool.and_eq_true _ _ |>.mp ok_o3
  refine D.fire_tree (s0 := m19) (s1 := m44) ⟨2,true,true,true,true,20,3,3,3,3,2,2,2,2,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o3_c0 hok.1
    (fun q _ => by simpa [keepBno] using D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q))
    (fun h => by cases h)
    (by dsimp only; omega)
    (fun v => by
      fin_cases v
      · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, hno02, hdN0] at hr ⊢; exact hr
      · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, hno13, hdN1] at hr ⊢; exact hr
      · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, hno20, hdN2] at hr ⊢; exact hr
      · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, hno31, hdN3] at hr ⊢; exact hr)
    (fun v => by
      fin_cases v
      · have h2 := (D.rem_and_nt 0).2 (fun i hi => absurd ⟨i, hi⟩ hno02); rw [hdN0, hu0] at h2; exact h2
      · have h2 := (D.rem_and_nt 1).2 (fun i hi => absurd ⟨i, hi⟩ hno13); rw [hdN1, hu1] at h2; exact h2
      · have h2 := (D.rem_and_nt 2).2 (fun i hi => absurd ⟨i, hi⟩ hno20); rw [hdN2, hu2] at h2; exact h2
      · have h2 := (D.rem_and_nt 3).2 (fun i hi => absurd ⟨i, hi⟩ hno31); rw [hdN3, hu3] at h2; exact h2)
    (fun h => by cases h) (fun h => by cases h) (by simp)

private lemma kill_o5 (D : C4Data)
    (hf0 : m6Of (D.F 0) = m3) (hf1 : m6Of (D.F 1) = m12)
    (hf2 : m6Of (D.F 2) = m3) (hf3 : m6Of (D.F 3) = m52) : False := by
  obtain ⟨hdT, hdegN, hun⟩ := D.orbit_basics hf0 hf1 hf2 hf3
  have hdT0 : d D.T (D.f 0) = 1 := by rw [hdT 0]; decide
  have hdT1 : d D.T (D.f 1) = 1 := by rw [hdT 1]; decide
  have hdT2 : d D.T (D.f 2) = 1 := by rw [hdT 2]; decide
  have hdT3 : d D.T (D.f 3) = 2 := by rw [hdT 3]; decide
  have hdN0 : degN D.N (D.f 0) = 3 := by rw [hdegN 0]; decide
  have hdN1 : degN D.N (D.f 1) = 3 := by rw [hdegN 1]; decide
  have hdN2 : degN D.N (D.f 2) = 3 := by rw [hdegN 2]; decide
  have hdN3 : degN D.N (D.f 3) = 1 := by rw [hdegN 3]; decide
  have hu0 : (D.untrigCols 0).card = 0 := by rw [hun 0]; decide
  have hu1 : (D.untrigCols 1).card = 2 := by rw [hun 1]; decide
  have hu2 : (D.untrigCols 2).card = 0 := by rw [hun 2]; decide
  have hu3 : (D.untrigCols 3).card = 1 := by rw [hun 3]; decide
  have hno02 := D.no_diag_N hf0 hf1 hf2 hf3 (a := 0) (b := 2) rfl (by decide)
  have hno13 := D.no_diag_N hf0 hf1 hf2 hf3 (a := 1) (b := 3) rfl (by decide)
  have hno20 : ¬ ∃ i : Fin 6, ({D.f 2, D.f 0} : Blk) ∈ D.N i := fun ⟨i, hi⟩ => hno02 ⟨i, by rw [pair_comm]; exact hi⟩
  have hno31 : ¬ ∃ i : Fin 6, ({D.f 3, D.f 1} : Blk) ∈ D.N i := fun ⟨i, hi⟩ => hno13 ⟨i, by rw [pair_comm]; exact hi⟩
  have hok := Bool.and_eq_true _ _ |>.mp ok_o5
  refine D.fire_tree (s0 := m3) (s1 := m60) ⟨2,true,true,true,true,19,3,3,3,1,3,1,3,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o5_c0 hok.1
    (fun q _ => by simpa [keepBno] using D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q))
    (fun h => by cases h)
    (by dsimp only; omega)
    (fun v => by
      fin_cases v
      · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, hno02, hdN0] at hr ⊢; exact hr
      · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, hno13, hdN1] at hr ⊢; exact hr
      · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, hno20, hdN2] at hr ⊢; exact hr
      · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, hno31, hdN3] at hr ⊢; exact hr)
    (fun v => by
      fin_cases v
      · have h2 := (D.rem_and_nt 0).2 (fun i hi => absurd ⟨i, hi⟩ hno02); rw [hdN0, hu0] at h2; exact h2
      · have h2 := (D.rem_and_nt 1).2 (fun i hi => absurd ⟨i, hi⟩ hno13); rw [hdN1, hu1] at h2; exact h2
      · have h2 := (D.rem_and_nt 2).2 (fun i hi => absurd ⟨i, hi⟩ hno20); rw [hdN2, hu2] at h2; exact h2
      · have h2 := (D.rem_and_nt 3).2 (fun i hi => absurd ⟨i, hi⟩ hno31); rw [hdN3, hu3] at h2; exact h2)
    (fun h => by cases h) (fun h => by cases h) (by simp)

private lemma kill_o6 (D : C4Data)
    (hf0 : m6Of (D.F 0) = m3) (hf1 : m6Of (D.F 1) = m12)
    (hf2 : m6Of (D.F 2) = m17) (hf3 : m6Of (D.F 3) = m44) : False := by
  obtain ⟨hdT, hdegN, hun⟩ := D.orbit_basics hf0 hf1 hf2 hf3
  have hdT0 : d D.T (D.f 0) = 1 := by rw [hdT 0]; decide
  have hdT1 : d D.T (D.f 1) = 1 := by rw [hdT 1]; decide
  have hdT2 : d D.T (D.f 2) = 1 := by rw [hdT 2]; decide
  have hdT3 : d D.T (D.f 3) = 2 := by rw [hdT 3]; decide
  have hdN0 : degN D.N (D.f 0) = 3 := by rw [hdegN 0]; decide
  have hdN1 : degN D.N (D.f 1) = 3 := by rw [hdegN 1]; decide
  have hdN2 : degN D.N (D.f 2) = 3 := by rw [hdegN 2]; decide
  have hdN3 : degN D.N (D.f 3) = 1 := by rw [hdegN 3]; decide
  have hu0 : (D.untrigCols 0).card = 1 := by rw [hun 0]; decide
  have hu1 : (D.untrigCols 1).card = 1 := by rw [hun 1]; decide
  have hu2 : (D.untrigCols 2).card = 1 := by rw [hun 2]; decide
  have hu3 : (D.untrigCols 3).card = 0 := by rw [hun 3]; decide
  have hno02 := D.no_diag_N hf0 hf1 hf2 hf3 (a := 0) (b := 2) rfl (by decide)
  have hno13 := D.no_diag_N hf0 hf1 hf2 hf3 (a := 1) (b := 3) rfl (by decide)
  have hno20 : ¬ ∃ i : Fin 6, ({D.f 2, D.f 0} : Blk) ∈ D.N i := fun ⟨i, hi⟩ => hno02 ⟨i, by rw [pair_comm]; exact hi⟩
  have hno31 : ¬ ∃ i : Fin 6, ({D.f 3, D.f 1} : Blk) ∈ D.N i := fun ⟨i, hi⟩ => hno13 ⟨i, by rw [pair_comm]; exact hi⟩
  have hok := Bool.and_eq_true _ _ |>.mp ok_o6
  refine D.fire_tree (s0 := m19) (s1 := m44) ⟨2,true,true,true,true,19,3,3,3,1,2,2,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o6_c0 hok.1
    (fun q _ => by simpa [keepBno] using D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q))
    (fun h => by cases h)
    (by dsimp only; omega)
    (fun v => by
      fin_cases v
      · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, hno02, hdN0] at hr ⊢; exact hr
      · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, hno13, hdN1] at hr ⊢; exact hr
      · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, hno20, hdN2] at hr ⊢; exact hr
      · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, hno31, hdN3] at hr ⊢; exact hr)
    (fun v => by
      fin_cases v
      · have h2 := (D.rem_and_nt 0).2 (fun i hi => absurd ⟨i, hi⟩ hno02); rw [hdN0, hu0] at h2; exact h2
      · have h2 := (D.rem_and_nt 1).2 (fun i hi => absurd ⟨i, hi⟩ hno13); rw [hdN1, hu1] at h2; exact h2
      · have h2 := (D.rem_and_nt 2).2 (fun i hi => absurd ⟨i, hi⟩ hno20); rw [hdN2, hu2] at h2; exact h2
      · have h2 := (D.rem_and_nt 3).2 (fun i hi => absurd ⟨i, hi⟩ hno31); rw [hdN3, hu3] at h2; exact h2)
    (fun h => by cases h) (fun h => by cases h) (by simp)

private lemma kill_o7 (D : C4Data)
    (hf0 : m6Of (D.F 0) = m3) (hf1 : m6Of (D.F 1) = m12)
    (hf2 : m6Of (D.F 2) = m19) (hf3 : m6Of (D.F 3) = m44) : False := by
  obtain ⟨hdT, hdegN, hun⟩ := D.orbit_basics hf0 hf1 hf2 hf3
  have hdT0 : d D.T (D.f 0) = 1 := by rw [hdT 0]; decide
  have hdT1 : d D.T (D.f 1) = 1 := by rw [hdT 1]; decide
  have hdT2 : d D.T (D.f 2) = 2 := by rw [hdT 2]; decide
  have hdT3 : d D.T (D.f 3) = 2 := by rw [hdT 3]; decide
  have hdN0 : degN D.N (D.f 0) = 3 := by rw [hdegN 0]; decide
  have hdN1 : degN D.N (D.f 1) = 3 := by rw [hdegN 1]; decide
  have hdN2 : degN D.N (D.f 2) = 1 := by rw [hdegN 2]; decide
  have hdN3 : degN D.N (D.f 3) = 1 := by rw [hdegN 3]; decide
  have hu0 : (D.untrigCols 0).card = 1 := by rw [hun 0]; decide
  have hu1 : (D.untrigCols 1).card = 1 := by rw [hun 1]; decide
  have hu2 : (D.untrigCols 2).card = 0 := by rw [hun 2]; decide
  have hu3 : (D.untrigCols 3).card = 0 := by rw [hun 3]; decide
  have hno02 := D.no_diag_N hf0 hf1 hf2 hf3 (a := 0) (b := 2) rfl (by decide)
  have hno13 := D.no_diag_N hf0 hf1 hf2 hf3 (a := 1) (b := 3) rfl (by decide)
  have hno20 : ¬ ∃ i : Fin 6, ({D.f 2, D.f 0} : Blk) ∈ D.N i := fun ⟨i, hi⟩ => hno02 ⟨i, by rw [pair_comm]; exact hi⟩
  have hno31 : ¬ ∃ i : Fin 6, ({D.f 3, D.f 1} : Blk) ∈ D.N i := fun ⟨i, hi⟩ => hno13 ⟨i, by rw [pair_comm]; exact hi⟩
  have hok := Bool.and_eq_true _ _ |>.mp ok_o7
  refine D.fire_tree (s0 := m19) (s1 := m44) ⟨2,true,true,true,true,18,3,3,1,1,2,2,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o7_c0 hok.1
    (fun q _ => by simpa [keepBno] using D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q))
    (fun h => by cases h)
    (by dsimp only; omega)
    (fun v => by
      fin_cases v
      · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, hno02, hdN0] at hr ⊢; exact hr
      · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, hno13, hdN1] at hr ⊢; exact hr
      · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, hno20, hdN2] at hr ⊢; exact hr
      · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, hno31, hdN3] at hr ⊢; exact hr)
    (fun v => by
      fin_cases v
      · have h2 := (D.rem_and_nt 0).2 (fun i hi => absurd ⟨i, hi⟩ hno02); rw [hdN0, hu0] at h2; exact h2
      · have h2 := (D.rem_and_nt 1).2 (fun i hi => absurd ⟨i, hi⟩ hno13); rw [hdN1, hu1] at h2; exact h2
      · have h2 := (D.rem_and_nt 2).2 (fun i hi => absurd ⟨i, hi⟩ hno20); rw [hdN2, hu2] at h2; exact h2
      · have h2 := (D.rem_and_nt 3).2 (fun i hi => absurd ⟨i, hi⟩ hno31); rw [hdN3, hu3] at h2; exact h2)
    (fun h => by cases h) (fun h => by cases h) (by simp)

private lemma kill_o9 (D : C4Data)
    (hf0 : m6Of (D.F 0) = m3) (hf1 : m6Of (D.F 1) = m28)
    (hf2 : m6Of (D.F 2) = m3) (hf3 : m6Of (D.F 3) = m44) : False := by
  obtain ⟨hdT, hdegN, hun⟩ := D.orbit_basics hf0 hf1 hf2 hf3
  have hdT0 : d D.T (D.f 0) = 1 := by rw [hdT 0]; decide
  have hdT1 : d D.T (D.f 1) = 2 := by rw [hdT 1]; decide
  have hdT2 : d D.T (D.f 2) = 1 := by rw [hdT 2]; decide
  have hdT3 : d D.T (D.f 3) = 2 := by rw [hdT 3]; decide
  have hdN0 : degN D.N (D.f 0) = 3 := by rw [hdegN 0]; decide
  have hdN1 : degN D.N (D.f 1) = 1 := by rw [hdegN 1]; decide
  have hdN2 : degN D.N (D.f 2) = 3 := by rw [hdegN 2]; decide
  have hdN3 : degN D.N (D.f 3) = 1 := by rw [hdegN 3]; decide
  have hu0 : (D.untrigCols 0).card = 0 := by rw [hun 0]; decide
  have hu1 : (D.untrigCols 1).card = 1 := by rw [hun 1]; decide
  have hu2 : (D.untrigCols 2).card = 0 := by rw [hun 2]; decide
  have hu3 : (D.untrigCols 3).card = 1 := by rw [hun 3]; decide
  have hno02 := D.no_diag_N hf0 hf1 hf2 hf3 (a := 0) (b := 2) rfl (by decide)
  have hno13 := D.no_diag_N hf0 hf1 hf2 hf3 (a := 1) (b := 3) rfl (by decide)
  have hno20 : ¬ ∃ i : Fin 6, ({D.f 2, D.f 0} : Blk) ∈ D.N i := fun ⟨i, hi⟩ => hno02 ⟨i, by rw [pair_comm]; exact hi⟩
  have hno31 : ¬ ∃ i : Fin 6, ({D.f 3, D.f 1} : Blk) ∈ D.N i := fun ⟨i, hi⟩ => hno13 ⟨i, by rw [pair_comm]; exact hi⟩
  have hok := Bool.and_eq_true _ _ |>.mp ok_o9
  refine D.fire_tree (s0 := m3) (s1 := m60) ⟨2,true,true,true,true,18,3,1,3,1,3,0,3,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o9_c0 hok.1
    (fun q _ => by simpa [keepBno] using D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q))
    (fun h => by cases h)
    (by dsimp only; omega)
    (fun v => by
      fin_cases v
      · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, hno02, hdN0] at hr ⊢; exact hr
      · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, hno13, hdN1] at hr ⊢; exact hr
      · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, hno20, hdN2] at hr ⊢; exact hr
      · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, hno31, hdN3] at hr ⊢; exact hr)
    (fun v => by
      fin_cases v
      · have h2 := (D.rem_and_nt 0).2 (fun i hi => absurd ⟨i, hi⟩ hno02); rw [hdN0, hu0] at h2; exact h2
      · have h2 := (D.rem_and_nt 1).2 (fun i hi => absurd ⟨i, hi⟩ hno13); rw [hdN1, hu1] at h2; exact h2
      · have h2 := (D.rem_and_nt 2).2 (fun i hi => absurd ⟨i, hi⟩ hno20); rw [hdN2, hu2] at h2; exact h2
      · have h2 := (D.rem_and_nt 3).2 (fun i hi => absurd ⟨i, hi⟩ hno31); rw [hdN3, hu3] at h2; exact h2)
    (fun h => by cases h) (fun h => by cases h) (by simp)

private lemma kill_o10 (D : C4Data)
    (hf0 : m6Of (D.F 0) = m3) (hf1 : m6Of (D.F 1) = m28)
    (hf2 : m6Of (D.F 2) = m33) (hf3 : m6Of (D.F 3) = m28) : False := by
  obtain ⟨hdT, hdegN, hun⟩ := D.orbit_basics hf0 hf1 hf2 hf3
  have hdT0 : d D.T (D.f 0) = 1 := by rw [hdT 0]; decide
  have hdT1 : d D.T (D.f 1) = 2 := by rw [hdT 1]; decide
  have hdT2 : d D.T (D.f 2) = 1 := by rw [hdT 2]; decide
  have hdT3 : d D.T (D.f 3) = 2 := by rw [hdT 3]; decide
  have hdN0 : degN D.N (D.f 0) = 3 := by rw [hdegN 0]; decide
  have hdN1 : degN D.N (D.f 1) = 1 := by rw [hdegN 1]; decide
  have hdN2 : degN D.N (D.f 2) = 3 := by rw [hdegN 2]; decide
  have hdN3 : degN D.N (D.f 3) = 1 := by rw [hdegN 3]; decide
  have hu0 : (D.untrigCols 0).card = 1 := by rw [hun 0]; decide
  have hu1 : (D.untrigCols 1).card = 0 := by rw [hun 1]; decide
  have hu2 : (D.untrigCols 2).card = 1 := by rw [hun 2]; decide
  have hu3 : (D.untrigCols 3).card = 0 := by rw [hun 3]; decide
  have hno02 := D.no_diag_N hf0 hf1 hf2 hf3 (a := 0) (b := 2) rfl (by decide)
  have hno13 := D.no_diag_N hf0 hf1 hf2 hf3 (a := 1) (b := 3) rfl (by decide)
  have hno20 : ¬ ∃ i : Fin 6, ({D.f 2, D.f 0} : Blk) ∈ D.N i := fun ⟨i, hi⟩ => hno02 ⟨i, by rw [pair_comm]; exact hi⟩
  have hno31 : ¬ ∃ i : Fin 6, ({D.f 3, D.f 1} : Blk) ∈ D.N i := fun ⟨i, hi⟩ => hno13 ⟨i, by rw [pair_comm]; exact hi⟩
  have hok := Bool.and_eq_true _ _ |>.mp ok_o10
  refine D.fire_tree (s0 := m35) (s1 := m28) ⟨2,true,true,true,true,18,3,1,3,1,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o10_c0 hok.1
    (fun q _ => by simpa [keepBno] using D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q))
    (fun h => by cases h)
    (by dsimp only; omega)
    (fun v => by
      fin_cases v
      · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, hno02, hdN0] at hr ⊢; exact hr
      · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, hno13, hdN1] at hr ⊢; exact hr
      · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, hno20, hdN2] at hr ⊢; exact hr
      · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, hno31, hdN3] at hr ⊢; exact hr)
    (fun v => by
      fin_cases v
      · have h2 := (D.rem_and_nt 0).2 (fun i hi => absurd ⟨i, hi⟩ hno02); rw [hdN0, hu0] at h2; exact h2
      · have h2 := (D.rem_and_nt 1).2 (fun i hi => absurd ⟨i, hi⟩ hno13); rw [hdN1, hu1] at h2; exact h2
      · have h2 := (D.rem_and_nt 2).2 (fun i hi => absurd ⟨i, hi⟩ hno20); rw [hdN2, hu2] at h2; exact h2
      · have h2 := (D.rem_and_nt 3).2 (fun i hi => absurd ⟨i, hi⟩ hno31); rw [hdN3, hu3] at h2; exact h2)
    (fun h => by cases h) (fun h => by cases h) (by simp)

private lemma kill_o11 (D : C4Data)
    (hf0 : m6Of (D.F 0) = m3) (hf1 : m6Of (D.F 1) = m28)
    (hf2 : m6Of (D.F 2) = m35) (hf3 : m6Of (D.F 3) = m28) : False := by
  obtain ⟨hdT, hdegN, hun⟩ := D.orbit_basics hf0 hf1 hf2 hf3
  have hdT0 : d D.T (D.f 0) = 1 := by rw [hdT 0]; decide
  have hdT1 : d D.T (D.f 1) = 2 := by rw [hdT 1]; decide
  have hdT2 : d D.T (D.f 2) = 2 := by rw [hdT 2]; decide
  have hdT3 : d D.T (D.f 3) = 2 := by rw [hdT 3]; decide
  have hdN0 : degN D.N (D.f 0) = 3 := by rw [hdegN 0]; decide
  have hdN1 : degN D.N (D.f 1) = 1 := by rw [hdegN 1]; decide
  have hdN2 : degN D.N (D.f 2) = 1 := by rw [hdegN 2]; decide
  have hdN3 : degN D.N (D.f 3) = 1 := by rw [hdegN 3]; decide
  have hu0 : (D.untrigCols 0).card = 1 := by rw [hun 0]; decide
  have hu1 : (D.untrigCols 1).card = 0 := by rw [hun 1]; decide
  have hu2 : (D.untrigCols 2).card = 0 := by rw [hun 2]; decide
  have hu3 : (D.untrigCols 3).card = 0 := by rw [hun 3]; decide
  have hno02 := D.no_diag_N hf0 hf1 hf2 hf3 (a := 0) (b := 2) rfl (by decide)
  have hno13 := D.no_diag_N hf0 hf1 hf2 hf3 (a := 1) (b := 3) rfl (by decide)
  have hno20 : ¬ ∃ i : Fin 6, ({D.f 2, D.f 0} : Blk) ∈ D.N i := fun ⟨i, hi⟩ => hno02 ⟨i, by rw [pair_comm]; exact hi⟩
  have hno31 : ¬ ∃ i : Fin 6, ({D.f 3, D.f 1} : Blk) ∈ D.N i := fun ⟨i, hi⟩ => hno13 ⟨i, by rw [pair_comm]; exact hi⟩
  have hok := Bool.and_eq_true _ _ |>.mp ok_o11
  refine D.fire_tree (s0 := m35) (s1 := m28) ⟨2,true,true,true,true,17,3,1,1,1,2,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o11_c0 hok.1
    (fun q _ => by simpa [keepBno] using D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q))
    (fun h => by cases h)
    (by dsimp only; omega)
    (fun v => by
      fin_cases v
      · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, hno02, hdN0] at hr ⊢; exact hr
      · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, hno13, hdN1] at hr ⊢; exact hr
      · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, hno20, hdN2] at hr ⊢; exact hr
      · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, hno31, hdN3] at hr ⊢; exact hr)
    (fun v => by
      fin_cases v
      · have h2 := (D.rem_and_nt 0).2 (fun i hi => absurd ⟨i, hi⟩ hno02); rw [hdN0, hu0] at h2; exact h2
      · have h2 := (D.rem_and_nt 1).2 (fun i hi => absurd ⟨i, hi⟩ hno13); rw [hdN1, hu1] at h2; exact h2
      · have h2 := (D.rem_and_nt 2).2 (fun i hi => absurd ⟨i, hi⟩ hno20); rw [hdN2, hu2] at h2; exact h2
      · have h2 := (D.rem_and_nt 3).2 (fun i hi => absurd ⟨i, hi⟩ hno31); rw [hdN3, hu3] at h2; exact h2)
    (fun h => by cases h) (fun h => by cases h) (by simp)

private lemma kill_o4 (D : C4Data)
    (hf0 : m6Of (D.F 0) = m3) (hf1 : m6Of (D.F 1) = m12)
    (hf2 : m6Of (D.F 2) = m3) (hf3 : m6Of (D.F 3) = m28) : False := by
  obtain ⟨hdT, hdegN, hun⟩ := D.orbit_basics hf0 hf1 hf2 hf3
  have hdT0 : d D.T (D.f 0) = 1 := by rw [hdT 0]; decide
  have hdT1 : d D.T (D.f 1) = 1 := by rw [hdT 1]; decide
  have hdT2 : d D.T (D.f 2) = 1 := by rw [hdT 2]; decide
  have hdT3 : d D.T (D.f 3) = 2 := by rw [hdT 3]; decide
  have hdN0 : degN D.N (D.f 0) = 3 := by rw [hdegN 0]; decide
  have hdN1 : degN D.N (D.f 1) = 3 := by rw [hdegN 1]; decide
  have hdN2 : degN D.N (D.f 2) = 3 := by rw [hdegN 2]; decide
  have hdN3 : degN D.N (D.f 3) = 1 := by rw [hdegN 3]; decide
  have hu0 : (D.untrigCols 0).card = 1 := by rw [hun 0]; decide
  have hu1 : (D.untrigCols 1).card = 2 := by rw [hun 1]; decide
  have hu2 : (D.untrigCols 2).card = 1 := by rw [hun 2]; decide
  have hu3 : (D.untrigCols 3).card = 1 := by rw [hun 3]; decide
  have hd02 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 0) (b := 2) rfl (by decide)
  have hd20 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 2) (b := 0) rfl (by decide)
  have hd13 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 1) (b := 3) rfl (by decide)
  have hd31 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 3) (b := 1) rfl (by decide)
  have hok := Bool.and_eq_true _ _ |>.mp ok_o4
  have hcc := hok.1; simp only [Bool.and_eq_true] at hcc
  have hdt_sum : 19 + (d D.T (D.f 0) + d D.T (D.f 1) + d D.T (D.f 2) + d D.T (D.f 3)) = 24 := by omega
  have hnt_all (v : Fin 4) : (match v.val with | 0 => 2 | 1 => 1 | 2 => 2 | _ => 0) ≤ (D.Rset.filter fun q => D.trigColAt v q ≤ 5).card := by
    fin_cases v
    · have h2 := (D.rem_and_nt 0).2 hd02; rw [hdN0, hu0] at h2; exact h2
    · have h2 := (D.rem_and_nt 1).2 hd13; rw [hdN1, hu1] at h2; exact h2
    · have h2 := (D.rem_and_nt 2).2 hd20; rw [hdN2, hu2] at h2; exact h2
    · have h2 := (D.rem_and_nt 3).2 hd31; rw [hdN3, hu3] at h2; exact h2
  have h20 : (∃ i : Fin 6, ({D.f 2, D.f 0} : Blk) ∈ D.N i) ↔ (∃ i : Fin 6, ({D.f 0, D.f 2} : Blk) ∈ D.N i) := by
    constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, by rw [pair_comm]; exact hi⟩
  have h31 : (∃ i : Fin 6, ({D.f 3, D.f 1} : Blk) ∈ D.N i) ↔ (∃ i : Fin 6, ({D.f 1, D.f 3} : Blk) ∈ D.N i) := by
    constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, by rw [pair_comm]; exact hi⟩
  by_cases he02 : ∃ i : Fin 6, ({D.f 0, D.f 2} : Blk) ∈ D.N i <;>
  by_cases he13 : ∃ i : Fin 6, ({D.f 1, D.f 3} : Blk) ∈ D.N i

  · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨2,true,true,true,true,19,2,2,2,0,2,1,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o4_c0 hcc.1.1.1
      (fun q _ => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true, keepBno, Nat.beq, ↓reduceIte, Bool.not_true, Bool.false_or] at hq; exact hq.1.1.1)
      (fun h => by cases h) hdt_sum
      (fun v => by
        fin_cases v
        · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
        · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
        · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
        · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
      (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)

  · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨2,true,true,true,true,19,2,3,2,1,2,1,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o4_c1 hcc.1.1.2
      (fun q _ => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true, keepBno, Nat.beq, ↓reduceIte, Bool.not_true, Bool.false_or] at hq; exact hq.1.1.2)
      (fun h => by cases h) hdt_sum
      (fun v => by
        fin_cases v
        · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
        · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
        · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
        · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
      (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)

  · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨2,true,true,true,true,19,3,2,3,0,2,1,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o4_c2 hcc.1.2
      (fun q _ => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true, keepBno, Nat.beq, ↓reduceIte, Bool.not_true, Bool.false_or] at hq; exact hq.1.2)
      (fun h => by cases h) hdt_sum
      (fun v => by
        fin_cases v
        · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
        · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
        · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
        · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
      (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)

  · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨2,true,true,true,true,19,3,3,3,1,2,1,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o4_c3 hcc.2
      (fun q _ => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true, keepBno, Nat.beq, ↓reduceIte, Bool.not_true, Bool.false_or] at hq; exact hq.2)
      (fun h => by cases h) hdt_sum
      (fun v => by
        fin_cases v
        · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
        · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
        · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
        · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
      (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)

private lemma kill_o8 (D : C4Data)
    (hf0 : m6Of (D.F 0) = m3) (hf1 : m6Of (D.F 1) = m28)
    (hf2 : m6Of (D.F 2) = m3) (hf3 : m6Of (D.F 3) = m28) : False := by
  obtain ⟨hdT, hdegN, hun⟩ := D.orbit_basics hf0 hf1 hf2 hf3
  have hdT0 : d D.T (D.f 0) = 1 := by rw [hdT 0]; decide
  have hdT1 : d D.T (D.f 1) = 2 := by rw [hdT 1]; decide
  have hdT2 : d D.T (D.f 2) = 1 := by rw [hdT 2]; decide
  have hdT3 : d D.T (D.f 3) = 2 := by rw [hdT 3]; decide
  have hdN0 : degN D.N (D.f 0) = 3 := by rw [hdegN 0]; decide
  have hdN1 : degN D.N (D.f 1) = 1 := by rw [hdegN 1]; decide
  have hdN2 : degN D.N (D.f 2) = 3 := by rw [hdegN 2]; decide
  have hdN3 : degN D.N (D.f 3) = 1 := by rw [hdegN 3]; decide
  have hu0 : (D.untrigCols 0).card = 1 := by rw [hun 0]; decide
  have hu1 : (D.untrigCols 1).card = 1 := by rw [hun 1]; decide
  have hu2 : (D.untrigCols 2).card = 1 := by rw [hun 2]; decide
  have hu3 : (D.untrigCols 3).card = 1 := by rw [hun 3]; decide
  have hd02 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 0) (b := 2) rfl (by decide)
  have hd20 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 2) (b := 0) rfl (by decide)
  have hd13 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 1) (b := 3) rfl (by decide)
  have hd31 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 3) (b := 1) rfl (by decide)
  have hok := Bool.and_eq_true _ _ |>.mp ok_o8
  have hcc := hok.1; simp only [Bool.and_eq_true] at hcc
  have hdt_sum : 18 + (d D.T (D.f 0) + d D.T (D.f 1) + d D.T (D.f 2) + d D.T (D.f 3)) = 24 := by omega
  have hnt_all (v : Fin 4) : (match v.val with | 0 => 2 | 1 => 0 | 2 => 2 | _ => 0) ≤ (D.Rset.filter fun q => D.trigColAt v q ≤ 5).card := by
    fin_cases v
    · have h2 := (D.rem_and_nt 0).2 hd02; rw [hdN0, hu0] at h2; exact h2
    · have h2 := (D.rem_and_nt 1).2 hd13; rw [hdN1, hu1] at h2; exact h2
    · have h2 := (D.rem_and_nt 2).2 hd20; rw [hdN2, hu2] at h2; exact h2
    · have h2 := (D.rem_and_nt 3).2 hd31; rw [hdN3, hu3] at h2; exact h2
  have h20 : (∃ i : Fin 6, ({D.f 2, D.f 0} : Blk) ∈ D.N i) ↔ (∃ i : Fin 6, ({D.f 0, D.f 2} : Blk) ∈ D.N i) := by
    constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, by rw [pair_comm]; exact hi⟩
  have h31 : (∃ i : Fin 6, ({D.f 3, D.f 1} : Blk) ∈ D.N i) ↔ (∃ i : Fin 6, ({D.f 1, D.f 3} : Blk) ∈ D.N i) := by
    constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, by rw [pair_comm]; exact hi⟩
  by_cases he02 : ∃ i : Fin 6, ({D.f 0, D.f 2} : Blk) ∈ D.N i <;>
  by_cases he13 : ∃ i : Fin 6, ({D.f 1, D.f 3} : Blk) ∈ D.N i

  · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨2,true,true,true,true,18,2,0,2,0,2,0,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o8_c0 hcc.1.1.1
      (fun q _ => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true, keepBno, Nat.beq, ↓reduceIte, Bool.not_true, Bool.false_or] at hq; exact hq.1.1.1)
      (fun h => by cases h) hdt_sum
      (fun v => by
        fin_cases v
        · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
        · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
        · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
        · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
      (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)

  · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨2,true,true,true,true,18,2,1,2,1,2,0,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o8_c1 hcc.1.1.2
      (fun q _ => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true, keepBno, Nat.beq, ↓reduceIte, Bool.not_true, Bool.false_or] at hq; exact hq.1.1.2)
      (fun h => by cases h) hdt_sum
      (fun v => by
        fin_cases v
        · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
        · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
        · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
        · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
      (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)

  · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨2,true,true,true,true,18,3,0,3,0,2,0,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o8_c2 hcc.1.2
      (fun q _ => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true, keepBno, Nat.beq, ↓reduceIte, Bool.not_true, Bool.false_or] at hq; exact hq.1.2)
      (fun h => by cases h) hdt_sum
      (fun v => by
        fin_cases v
        · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
        · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
        · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
        · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
      (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)

  · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨2,true,true,true,true,18,3,1,3,1,2,0,2,0,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o8_c3 hcc.2
      (fun q _ => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true, keepBno, Nat.beq, ↓reduceIte, Bool.not_true, Bool.false_or] at hq; exact hq.2)
      (fun h => by cases h) hdt_sum
      (fun v => by
        fin_cases v
        · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
        · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
        · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
        · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
      (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)

private lemma kill_o12_sym (D : C4Data)
    (hf0 : m6Of (D.F 0) = m7) (hf1 : m6Of (D.F 1) = m56)
    (hf2 : m6Of (D.F 2) = m7) (hf3 : m6Of (D.F 3) = m56)
    (ha : (D.CovP m56).card ≤ (D.CovP m7).card) : False := by
  obtain ⟨hdT, hdegN, hun⟩ := D.orbit_basics hf0 hf1 hf2 hf3
  have hdT0 : d D.T (D.f 0) = 2 := by rw [hdT 0]; decide
  have hdT1 : d D.T (D.f 1) = 2 := by rw [hdT 1]; decide
  have hdT2 : d D.T (D.f 2) = 2 := by rw [hdT 2]; decide
  have hdT3 : d D.T (D.f 3) = 2 := by rw [hdT 3]; decide
  have hdN0 : degN D.N (D.f 0) = 1 := by rw [hdegN 0]; decide
  have hdN1 : degN D.N (D.f 1) = 1 := by rw [hdegN 1]; decide
  have hdN2 : degN D.N (D.f 2) = 1 := by rw [hdegN 2]; decide
  have hdN3 : degN D.N (D.f 3) = 1 := by rw [hdegN 3]; decide
  have hu0 : (D.untrigCols 0).card = 0 := by rw [hun 0]; decide
  have hu1 : (D.untrigCols 1).card = 0 := by rw [hun 1]; decide
  have hu2 : (D.untrigCols 2).card = 0 := by rw [hun 2]; decide
  have hu3 : (D.untrigCols 3).card = 0 := by rw [hun 3]; decide
  have hno02 := D.no_diag_N hf0 hf1 hf2 hf3 (a := 0) (b := 2) rfl (by decide)
  have hno13 := D.no_diag_N hf0 hf1 hf2 hf3 (a := 1) (b := 3) rfl (by decide)
  have hno20 : ¬ ∃ i : Fin 6, ({D.f 2, D.f 0} : Blk) ∈ D.N i := fun ⟨i, hi⟩ => hno02 ⟨i, by rw [pair_comm]; exact hi⟩
  have hno31 : ¬ ∃ i : Fin 6, ({D.f 3, D.f 1} : Blk) ∈ D.N i := fun ⟨i, hi⟩ => hno13 ⟨i, by rw [pair_comm]; exact hi⟩
  have hok := Bool.and_eq_true _ _ |>.mp ok_o12
  refine D.fire_tree (s0 := m7) (s1 := m56)
    ⟨2,true,true,true,true,16,1,1,1,1,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,true,false⟩ tree_o12_c0 hok.1
    (fun q _ => by simpa [keepBno] using D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q))
    (fun h => by cases h)
    (by dsimp only; omega)
    (fun v => by
      fin_cases v
      · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, hno02, hdN0] at hr ⊢; exact hr
      · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, hno13, hdN1] at hr ⊢; exact hr
      · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, hno20, hdN2] at hr ⊢; exact hr
      · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, hno31, hdN3] at hr ⊢; exact hr)
    (fun v => by
      fin_cases v
      · have h2 := (D.rem_and_nt 0).2 (fun i hi => absurd ⟨i, hi⟩ hno02); rw [hdN0, hu0] at h2; exact h2
      · have h2 := (D.rem_and_nt 1).2 (fun i hi => absurd ⟨i, hi⟩ hno13); rw [hdN1, hu1] at h2; exact h2
      · have h2 := (D.rem_and_nt 2).2 (fun i hi => absurd ⟨i, hi⟩ hno20); rw [hdN2, hu2] at h2; exact h2
      · have h2 := (D.rem_and_nt 3).2 (fun i hi => absurd ⟨i, hi⟩ hno31); rw [hdN3, hu3] at h2; exact h2)
    (fun h => by cases h) (fun _ => ha) (by simp)

private lemma kill_o12 (D : C4Data)
    (hf0 : m6Of (D.F 0) = m7) (hf1 : m6Of (D.F 1) = m56)
    (hf2 : m6Of (D.F 2) = m7) (hf3 : m6Of (D.F 3) = m56) : False := by
  by_cases ha : (D.CovP m56).card ≤ (D.CovP m7).card
  · exact kill_o12_sym D hf0 hf1 hf2 hf3 ha
  · let D' := (D.permCycle (d4Perm 1) (d4Perm_adj 1)).permColors swap012_345
    have hcov0 : D'.CovP m7 = D.CovP m56 := by
      have := D.CovP_perm (d4Perm 1) (d4Perm_adj 1) swap012_345 m56
      simpa [D', show permM6 swap012_345 m56 = m7 by decide] using this
    have hcov1 : D'.CovP m56 = D.CovP m7 := by
      have := D.CovP_perm (d4Perm 1) (d4Perm_adj 1) swap012_345 m7
      simpa [D', show permM6 swap012_345 m7 = m56 by decide] using this
    refine kill_o12_sym D' ?_ ?_ ?_ ?_ (by rw [hcov0, hcov1]; omega)
    · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, hf1]; decide
    · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, hf2]; decide
    · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, hf3]; decide
    · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, hf0]; decide

private lemma kill_o1_mode (D : C4Data)
    (hf0 : m6Of (D.F 0) = m3) (hf1 : m6Of (D.F 1) = m12)
    (hf2 : m6Of (D.F 2) = m3) (hf3 : m6Of (D.F 3) = m20)
    (bR : Nat) (b0 b1 b2 b3 : Bool)
    (hmode : (bR, b0, b1, b2, b3) ∈ [(0,false,false,false,false),(1,true,true,true,true),(1,false,true,true,true),(1,true,false,true,true),(1,false,true,false,true),(1,true,false,true,false)])
    (hbR0 : bR = 0 → ∀ r ∈ D.Rset, r ∉ B6 D.T D.N)
    (hbR1_m : bR = 1 → ∀ u : Fin 4, (match u with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3) = false →
      ∀ r ∈ D.Rset, r ∈ B6 D.T D.N → ({D.f u, r} : Blk) ∈ E6 D.T D.N)
    (hbR1_ex : bR = 1 → (∃ r ∈ D.Rset, r ∈ B6 D.T D.N) ∧
      ∀ u : Fin 4, (match u with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3) = true →
        ∃ r ∈ D.Rset, r ∈ B6 D.T D.N ∧ ({D.f u, r} : Blk) ∉ E6 D.T D.N) : False := by
  obtain ⟨hdT, hdegN, hun⟩ := D.orbit_basics hf0 hf1 hf2 hf3
  have hdT0 : d D.T (D.f 0) = 1 := by rw [hdT 0]; decide
  have hdT1 : d D.T (D.f 1) = 1 := by rw [hdT 1]; decide
  have hdT2 : d D.T (D.f 2) = 1 := by rw [hdT 2]; decide
  have hdT3 : d D.T (D.f 3) = 1 := by rw [hdT 3]; decide
  have hdN0 : degN D.N (D.f 0) = 3 := by rw [hdegN 0]; decide
  have hdN1 : degN D.N (D.f 1) = 3 := by rw [hdegN 1]; decide
  have hdN2 : degN D.N (D.f 2) = 3 := by rw [hdegN 2]; decide
  have hdN3 : degN D.N (D.f 3) = 3 := by rw [hdegN 3]; decide
  have hu0 : (D.untrigCols 0).card = 1 := by rw [hun 0]; decide
  have hu1 : (D.untrigCols 1).card = 2 := by rw [hun 1]; decide
  have hu2 : (D.untrigCols 2).card = 1 := by rw [hun 2]; decide
  have hu3 : (D.untrigCols 3).card = 2 := by rw [hun 3]; decide
  have hd02 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 0) (b := 2) rfl (by decide)
  have hd20 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 2) (b := 0) rfl (by decide)
  have hd13 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 1) (b := 3) rfl (by decide)
  have hd31 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 3) (b := 1) rfl (by decide)
  have hok := Bool.and_eq_true _ _ |>.mp ok_o1
  have hcc := hok.1; simp only [Bool.and_eq_true] at hcc
  have hdt_sum : 20 + (d D.T (D.f 0) + d D.T (D.f 1) + d D.T (D.f 2) + d D.T (D.f 3)) = 24 := by omega
  have hnt_all (v : Fin 4) : (match v.val with | 0 => 2 | 1 => 1 | 2 => 2 | _ => 1) ≤ (D.Rset.filter fun q => D.trigColAt v q ≤ 5).card := by
    fin_cases v
    · have h2 := (D.rem_and_nt 0).2 hd02; rw [hdN0, hu0] at h2; exact h2
    · have h2 := (D.rem_and_nt 1).2 hd13; rw [hdN1, hu1] at h2; exact h2
    · have h2 := (D.rem_and_nt 2).2 hd20; rw [hdN2, hu2] at h2; exact h2
    · have h2 := (D.rem_and_nt 3).2 hd31; rw [hdN3, hu3] at h2; exact h2
  have h20 : (∃ i : Fin 6, ({D.f 2, D.f 0} : Blk) ∈ D.N i) ↔ (∃ i : Fin 6, ({D.f 0, D.f 2} : Blk) ∈ D.N i) := by
    constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, by rw [pair_comm]; exact hi⟩
  have h31 : (∃ i : Fin 6, ({D.f 3, D.f 1} : Blk) ∈ D.N i) ↔ (∃ i : Fin 6, ({D.f 1, D.f 3} : Blk) ∈ D.N i) := by
    constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, by rw [pair_comm]; exact hi⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmode

  rcases hmode with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · have hforb : 0 = 1 → ∀ i ∈ m6Set m0, ∃ u : Fin 4, (match u with | 0 => false | 1 => false | 2 => false | 3 => false) = false ∧ i ∈ D.F u := fun _ i hi => absurd (mem_filter.mp hi).2 (by revert i; decide)
    have hkb (q : Pt) (hqR : q ∈ D.Rset) : keepBno 0 false false false false m0 (D.vtypeOf m3 m28 q) = true :=
      D.keepBno_vtypeOf m3 m28 0 false false false false m0 (by omega) hbR0 hbR1_m hforb hqR
    by_cases he02 : ∃ i : Fin 6, ({D.f 0, D.f 2} : Blk) ∈ D.N i <;>
    by_cases he13 : ∃ i : Fin 6, ({D.f 1, D.f 3} : Blk) ∈ D.N i
    · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨0,false,false,false,false,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c0 hcc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
        (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true] at hq; have hc := hq.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1; rw [hkb q hqR] at hc; simpa using hc)
        (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
        (fun v => by
          fin_cases v
          · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
          · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
          · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
          · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
        (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)
    · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨0,false,false,false,false,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c1 hcc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true] at hq; have hc := hq.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2; rw [hkb q hqR] at hc; simpa using hc)
        (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
        (fun v => by
          fin_cases v
          · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
          · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
          · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
          · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
        (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)
    · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨0,false,false,false,false,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c2 hcc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true] at hq; have hc := hq.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2; rw [hkb q hqR] at hc; simpa using hc)
        (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
        (fun v => by
          fin_cases v
          · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
          · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
          · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
          · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
        (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)
    · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨0,false,false,false,false,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c3 hcc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true] at hq; have hc := hq.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2; rw [hkb q hqR] at hc; simpa using hc)
        (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
        (fun v => by
          fin_cases v
          · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
          · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
          · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
          · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
        (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)
  · have hforb : 1 = 1 → ∀ i ∈ m6Set m0, ∃ u : Fin 4, (match u with | 0 => true | 1 => true | 2 => true | 3 => true) = false ∧ i ∈ D.F u := fun _ i hi => absurd (mem_filter.mp hi).2 (by revert i; decide)
    have hkb (q : Pt) (hqR : q ∈ D.Rset) : keepBno 1 true true true true m0 (D.vtypeOf m3 m28 q) = true :=
      D.keepBno_vtypeOf m3 m28 1 true true true true m0 (by omega) hbR0 hbR1_m hforb hqR
    by_cases he02 : ∃ i : Fin 6, ({D.f 0, D.f 2} : Blk) ∈ D.N i <;>
    by_cases he13 : ∃ i : Fin 6, ({D.f 1, D.f 3} : Blk) ∈ D.N i
    · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨1,true,true,true,true,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c4 hcc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true] at hq; have hc := hq.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2; rw [hkb q hqR] at hc; simpa using hc)
        (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
        (fun v => by
          fin_cases v
          · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
          · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
          · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
          · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
        (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)
    · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨1,true,true,true,true,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c5 hcc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true] at hq; have hc := hq.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2; rw [hkb q hqR] at hc; simpa using hc)
        (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
        (fun v => by
          fin_cases v
          · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
          · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
          · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
          · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
        (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)
    · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨1,true,true,true,true,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c6 hcc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true] at hq; have hc := hq.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2; rw [hkb q hqR] at hc; simpa using hc)
        (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
        (fun v => by
          fin_cases v
          · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
          · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
          · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
          · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
        (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)
    · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨1,true,true,true,true,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c7 hcc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true] at hq; have hc := hq.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2; rw [hkb q hqR] at hc; simpa using hc)
        (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
        (fun v => by
          fin_cases v
          · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
          · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
          · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
          · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
        (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)
  · have hforb : 1 = 1 → ∀ i ∈ m6Set m3, ∃ u : Fin 4, (match u with | 0 => false | 1 => true | 2 => true | 3 => true) = false ∧ i ∈ D.F u := fun _ i hi => by
      fin_cases i
      · exact ⟨0, rfl, by have h := congrArg (fun m => m.get (0 : Fin 6).val) hf0; rw [m6Of_get] at h; simpa [m3, M6.get] using h⟩
      · exact ⟨0, rfl, by have h := congrArg (fun m => m.get (1 : Fin 6).val) hf0; rw [m6Of_get] at h; simpa [m3, M6.get] using h⟩
      · exact absurd (show m3.get 2 = true from (mem_filter.mp hi).2) (by decide)
      · exact absurd (show m3.get 3 = true from (mem_filter.mp hi).2) (by decide)
      · exact absurd (show m3.get 4 = true from (mem_filter.mp hi).2) (by decide)
      · exact absurd (show m3.get 5 = true from (mem_filter.mp hi).2) (by decide)
    have hkb (q : Pt) (hqR : q ∈ D.Rset) : keepBno 1 false true true true m3 (D.vtypeOf m3 m28 q) = true :=
      D.keepBno_vtypeOf m3 m28 1 false true true true m3 (by omega) hbR0 hbR1_m hforb hqR
    by_cases he02 : ∃ i : Fin 6, ({D.f 0, D.f 2} : Blk) ∈ D.N i <;>
    by_cases he13 : ∃ i : Fin 6, ({D.f 1, D.f 3} : Blk) ∈ D.N i
    · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨1,false,true,true,true,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c8 hcc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true] at hq; have hc := hq.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2; rw [hkb q hqR] at hc; simpa using hc)
        (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
        (fun v => by
          fin_cases v
          · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
          · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
          · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
          · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
        (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)
    · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨1,false,true,true,true,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c9 hcc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true] at hq; have hc := hq.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2; rw [hkb q hqR] at hc; simpa using hc)
        (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
        (fun v => by
          fin_cases v
          · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
          · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
          · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
          · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
        (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)
    · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨1,false,true,true,true,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c10 hcc.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true] at hq; have hc := hq.1.1.1.1.1.1.1.1.1.1.1.1.1.2; rw [hkb q hqR] at hc; simpa using hc)
        (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
        (fun v => by
          fin_cases v
          · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
          · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
          · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
          · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
        (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)
    · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨1,false,true,true,true,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c11 hcc.1.1.1.1.1.1.1.1.1.1.1.1.2
        (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true] at hq; have hc := hq.1.1.1.1.1.1.1.1.1.1.1.1.2; rw [hkb q hqR] at hc; simpa using hc)
        (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
        (fun v => by
          fin_cases v
          · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
          · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
          · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
          · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
        (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)
  · have hforb : 1 = 1 → ∀ i ∈ m6Set m12, ∃ u : Fin 4, (match u with | 0 => true | 1 => false | 2 => true | 3 => true) = false ∧ i ∈ D.F u := fun _ i hi => by
      fin_cases i
      · exact absurd (show m12.get 0 = true from (mem_filter.mp hi).2) (by decide)
      · exact absurd (show m12.get 1 = true from (mem_filter.mp hi).2) (by decide)
      · exact ⟨1, rfl, by have h := congrArg (fun m => m.get (2 : Fin 6).val) hf1; rw [m6Of_get] at h; simpa [m12, M6.get] using h⟩
      · exact ⟨1, rfl, by have h := congrArg (fun m => m.get (3 : Fin 6).val) hf1; rw [m6Of_get] at h; simpa [m12, M6.get] using h⟩
      · exact absurd (show m12.get 4 = true from (mem_filter.mp hi).2) (by decide)
      · exact absurd (show m12.get 5 = true from (mem_filter.mp hi).2) (by decide)
    have hkb (q : Pt) (hqR : q ∈ D.Rset) : keepBno 1 true false true true m12 (D.vtypeOf m3 m28 q) = true :=
      D.keepBno_vtypeOf m3 m28 1 true false true true m12 (by omega) hbR0 hbR1_m hforb hqR
    by_cases he02 : ∃ i : Fin 6, ({D.f 0, D.f 2} : Blk) ∈ D.N i <;>
    by_cases he13 : ∃ i : Fin 6, ({D.f 1, D.f 3} : Blk) ∈ D.N i
    · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨1,true,false,true,true,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c12 hcc.1.1.1.1.1.1.1.1.1.1.1.2
        (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true] at hq; have hc := hq.1.1.1.1.1.1.1.1.1.1.1.2; rw [hkb q hqR] at hc; simpa using hc)
        (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
        (fun v => by
          fin_cases v
          · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
          · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
          · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
          · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
        (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)
    · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨1,true,false,true,true,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c13 hcc.1.1.1.1.1.1.1.1.1.1.2
        (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true] at hq; have hc := hq.1.1.1.1.1.1.1.1.1.1.2; rw [hkb q hqR] at hc; simpa using hc)
        (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
        (fun v => by
          fin_cases v
          · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
          · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
          · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
          · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
        (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)
    · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨1,true,false,true,true,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c14 hcc.1.1.1.1.1.1.1.1.1.2
        (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true] at hq; have hc := hq.1.1.1.1.1.1.1.1.1.2; rw [hkb q hqR] at hc; simpa using hc)
        (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
        (fun v => by
          fin_cases v
          · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
          · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
          · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
          · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
        (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)
    · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨1,true,false,true,true,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c15 hcc.1.1.1.1.1.1.1.1.2
        (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true] at hq; have hc := hq.1.1.1.1.1.1.1.1.2; rw [hkb q hqR] at hc; simpa using hc)
        (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
        (fun v => by
          fin_cases v
          · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
          · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
          · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
          · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
        (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)
  · have hforb : 1 = 1 → ∀ i ∈ m6Set m3, ∃ u : Fin 4, (match u with | 0 => false | 1 => true | 2 => false | 3 => true) = false ∧ i ∈ D.F u := fun _ i hi => by
      fin_cases i
      · exact ⟨0, rfl, by have h := congrArg (fun m => m.get (0 : Fin 6).val) hf0; rw [m6Of_get] at h; simpa [m3, M6.get] using h⟩
      · exact ⟨0, rfl, by have h := congrArg (fun m => m.get (1 : Fin 6).val) hf0; rw [m6Of_get] at h; simpa [m3, M6.get] using h⟩
      · exact absurd (show m3.get 2 = true from (mem_filter.mp hi).2) (by decide)
      · exact absurd (show m3.get 3 = true from (mem_filter.mp hi).2) (by decide)
      · exact absurd (show m3.get 4 = true from (mem_filter.mp hi).2) (by decide)
      · exact absurd (show m3.get 5 = true from (mem_filter.mp hi).2) (by decide)
    have hkb (q : Pt) (hqR : q ∈ D.Rset) : keepBno 1 false true false true m3 (D.vtypeOf m3 m28 q) = true :=
      D.keepBno_vtypeOf m3 m28 1 false true false true m3 (by omega) hbR0 hbR1_m hforb hqR
    by_cases he02 : ∃ i : Fin 6, ({D.f 0, D.f 2} : Blk) ∈ D.N i <;>
    by_cases he13 : ∃ i : Fin 6, ({D.f 1, D.f 3} : Blk) ∈ D.N i
    · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨1,false,true,false,true,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c16 hcc.1.1.1.1.1.1.1.2
        (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true] at hq; have hc := hq.1.1.1.1.1.1.1.2; rw [hkb q hqR] at hc; simpa using hc)
        (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
        (fun v => by
          fin_cases v
          · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
          · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
          · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
          · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
        (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)
    · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨1,false,true,false,true,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c17 hcc.1.1.1.1.1.1.2
        (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true] at hq; have hc := hq.1.1.1.1.1.1.2; rw [hkb q hqR] at hc; simpa using hc)
        (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
        (fun v => by
          fin_cases v
          · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
          · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
          · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
          · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
        (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)
    · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨1,false,true,false,true,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c18 hcc.1.1.1.1.1.2
        (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true] at hq; have hc := hq.1.1.1.1.1.2; rw [hkb q hqR] at hc; simpa using hc)
        (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
        (fun v => by
          fin_cases v
          · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
          · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
          · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
          · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
        (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)
    · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨1,false,true,false,true,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c19 hcc.1.1.1.1.2
        (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true] at hq; have hc := hq.1.1.1.1.2; rw [hkb q hqR] at hc; simpa using hc)
        (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
        (fun v => by
          fin_cases v
          · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
          · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
          · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
          · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
        (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)
  · have hforb : 1 = 1 → ∀ i ∈ m6Set m28, ∃ u : Fin 4, (match u with | 0 => true | 1 => false | 2 => true | 3 => false) = false ∧ i ∈ D.F u := fun _ i hi => by
      fin_cases i
      · exact absurd (show m28.get 0 = true from (mem_filter.mp hi).2) (by decide)
      · exact absurd (show m28.get 1 = true from (mem_filter.mp hi).2) (by decide)
      · exact ⟨1, rfl, by have h := congrArg (fun m => m.get (2 : Fin 6).val) hf1; rw [m6Of_get] at h; simpa [m12, M6.get] using h⟩
      · exact ⟨1, rfl, by have h := congrArg (fun m => m.get (3 : Fin 6).val) hf1; rw [m6Of_get] at h; simpa [m12, M6.get] using h⟩
      · exact ⟨3, rfl, by have h := congrArg (fun m => m.get (4 : Fin 6).val) hf3; rw [m6Of_get] at h; simpa [m20, M6.get] using h⟩
      · exact absurd (show m28.get 5 = true from (mem_filter.mp hi).2) (by decide)
    have hkb (q : Pt) (hqR : q ∈ D.Rset) : keepBno 1 true false true false m28 (D.vtypeOf m3 m28 q) = true :=
      D.keepBno_vtypeOf m3 m28 1 true false true false m28 (by omega) hbR0 hbR1_m hforb hqR
    by_cases he02 : ∃ i : Fin 6, ({D.f 0, D.f 2} : Blk) ∈ D.N i <;>
    by_cases he13 : ∃ i : Fin 6, ({D.f 1, D.f 3} : Blk) ∈ D.N i
    · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨1,true,false,true,false,20,2,2,2,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c20 hcc.1.1.1.2
        (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true] at hq; have hc := hq.1.1.1.2; rw [hkb q hqR] at hc; simpa using hc)
        (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
        (fun v => by
          fin_cases v
          · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
          · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
          · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
          · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
        (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)
    · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨1,true,false,true,false,20,2,3,2,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c21 hcc.1.1.2
        (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true] at hq; have hc := hq.1.1.2; rw [hkb q hqR] at hc; simpa using hc)
        (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
        (fun v => by
          fin_cases v
          · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
          · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
          · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
          · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
        (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)
    · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨1,true,false,true,false,20,3,2,3,2,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c22 hcc.1.2
        (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true] at hq; have hc := hq.1.2; rw [hkb q hqR] at hc; simpa using hc)
        (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
        (fun v => by
          fin_cases v
          · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
          · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
          · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
          · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
        (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)
    · refine D.fire_tree (s0 := m3) (s1 := m28) ⟨1,true,false,true,false,20,3,3,3,3,2,1,2,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,false⟩ tree_o1_c23 hcc.2
        (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); simp only [Bool.and_eq_true] at hq; have hc := hq.2; rw [hkb q hqR] at hc; simpa using hc)
        (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
        (fun v => by
          fin_cases v
          · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
          · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
          · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
          · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
        (fun v => by simpa [Ctx.ntAt] using hnt_all v) (fun h => by cases h) (fun h => by cases h) (by simp)

private lemma kill_o1 (D : C4Data)
    (hf0 : m6Of (D.F 0) = m3) (hf1 : m6Of (D.F 1) = m12)
    (hf2 : m6Of (D.F 2) = m3) (hf3 : m6Of (D.F 3) = m20) : False := by
  rcases D.classify_bno with h0 | ⟨hex, b0, b1, b2, b3, hmem, hm, he⟩
  · exact kill_o1_mode D hf0 hf1 hf2 hf3 0 false false false false (by simp) (fun _ => h0) (fun h => by cases h) (fun h => by cases h)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    · exact kill_o1_mode D hf0 hf1 hf2 hf3 1 true true true true (by simp) (fun h => by cases h) (fun _ => hm) (fun _ => ⟨hex, he⟩)
    · exact kill_o1_mode D hf0 hf1 hf2 hf3 1 false true true true (by simp) (fun h => by cases h) (fun _ => hm) (fun _ => ⟨hex, he⟩)
    · exact kill_o1_mode D hf0 hf1 hf2 hf3 1 true false true true (by simp) (fun h => by cases h) (fun _ => hm) (fun _ => ⟨hex, he⟩)
    · -- (true, true, false, true): swap 0 <-> 2 via d4Perm 6!
      let D' := D.permCycle (d4Perm 6) (d4Perm_adj 6)
      refine kill_o1_mode D' (by simpa [D', C4Data.permCycle_F, d4Perm] using hf2) (by simpa [D', C4Data.permCycle_F, d4Perm] using hf1)
        (by simpa [D', C4Data.permCycle_F, d4Perm] using hf0) (by simpa [D', C4Data.permCycle_F, d4Perm] using hf3)
        1 false true true true (by simp) (fun h => by cases h) ?_ ?_
      · intro _ u hu r hrR hrB; rw [D.permCycle_Rset] at hrR
        fin_cases u
        · exact hm 2 rfl r hrR hrB
        · cases hu
        · cases hu
        · cases hu
      · intro _
        refine ⟨by simpa [D', C4Data.permCycle_Rset, C4Data.permCycle_B6] using hex, fun u hu => ?_⟩
        fin_cases u
        · cases hu
        · simpa [D', C4Data.permCycle_Rset, C4Data.permCycle_B6, C4Data.permCycle_E6, C4Data.permCycle_f, d4Perm] using he 1 rfl
        · simpa [D', C4Data.permCycle_Rset, C4Data.permCycle_B6, C4Data.permCycle_E6, C4Data.permCycle_f, d4Perm] using he 0 rfl
        · simpa [D', C4Data.permCycle_Rset, C4Data.permCycle_B6, C4Data.permCycle_E6, C4Data.permCycle_f, d4Perm] using he 3 rfl
    · -- (true, true, true, false): swap 1 <-> 3 via d4Perm 4 and swap colors 3 <-> 4 via swap34!
      let D' := (D.permCycle (d4Perm 4) (d4Perm_adj 4)).permColors swap34
      refine kill_o1_mode D' ?_ ?_ ?_ ?_ 1 true false true true (by simp) (fun h => by cases h) ?_ ?_
      · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, hf0]; decide
      · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, hf3]; decide
      · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, hf2]; decide
      · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, hf1]; decide
      · intro _ u hu r hrR hrB
        rw [C4Data.permColors_Rset, C4Data.permCycle_Rset] at hrR; rw [C4Data.permColors_B6, C4Data.permCycle_B6] at hrB
        rw [C4Data.permColors_E6, C4Data.permCycle_E6]
        fin_cases u
        · cases hu
        · exact hm 3 rfl r hrR hrB
        · cases hu
        · cases hu
      · intro _
        refine ⟨by simpa [D', C4Data.permColors_Rset, C4Data.permCycle_Rset, C4Data.permColors_B6, C4Data.permCycle_B6] using hex, fun u hu => ?_⟩
        fin_cases u
        · simpa [D', C4Data.permColors_Rset, C4Data.permCycle_Rset, C4Data.permColors_B6, C4Data.permCycle_B6, C4Data.permColors_E6, C4Data.permCycle_E6, C4Data.permColors_f, C4Data.permCycle_f, d4Perm] using he 0 rfl
        · cases hu
        · simpa [D', C4Data.permColors_Rset, C4Data.permCycle_Rset, C4Data.permColors_B6, C4Data.permCycle_B6, C4Data.permColors_E6, C4Data.permCycle_E6, C4Data.permColors_f, C4Data.permCycle_f, d4Perm] using he 2 rfl
        · simpa [D', C4Data.permColors_Rset, C4Data.permCycle_Rset, C4Data.permColors_B6, C4Data.permCycle_B6, C4Data.permColors_E6, C4Data.permCycle_E6, C4Data.permColors_f, C4Data.permCycle_f, d4Perm] using he 1 rfl
    · exact kill_o1_mode D hf0 hf1 hf2 hf3 1 false true false true (by simp) (fun h => by cases h) (fun _ => hm) (fun _ => ⟨hex, he⟩)
    · exact kill_o1_mode D hf0 hf1 hf2 hf3 1 true false true false (by simp) (fun h => by cases h) (fun _ => hm) (fun _ => ⟨hex, he⟩)

private lemma kill_o0_b0_0_core (D : C4Data)
    (hf0 : m6Of (D.F 0) = m3) (hf1 : m6Of (D.F 1) = m12)
    (hf2 : m6Of (D.F 2) = m3) (hf3 : m6Of (D.F 3) = m12)
    (hh54 : (D.HitP m32).card ≤ (D.HitP m16).card)
    (hrot_rem : ¬ ((¬ ∃ i : Fin 6, ({D.f 0, D.f 2} : Blk) ∈ D.N i) ∧ (∃ i : Fin 6, ({D.f 1, D.f 3} : Blk) ∈ D.N i)))
    (hrot_a : ((∃ i : Fin 6, ({D.f 0, D.f 2} : Blk) ∈ D.N i) ↔ (∃ i : Fin 6, ({D.f 1, D.f 3} : Blk) ∈ D.N i)) → (D.CovP m12).card ≤ (D.CovP m3).card)
    (hbR0 : 0 = 0 → ∀ r ∈ D.Rset, r ∉ B6 D.T D.N)
    (hbR1_m : 0 = 1 → ∀ u : Fin 4, (match u with | 0 => false | 1 => false | 2 => false | 3 => false) = false →
      ∀ r ∈ D.Rset, r ∈ B6 D.T D.N → ({D.f u, r} : Blk) ∈ E6 D.T D.N)
    (hbR1_ex : 0 = 1 → (∃ r ∈ D.Rset, r ∈ B6 D.T D.N) ∧
      ∀ u : Fin 4, (match u with | 0 => false | 1 => false | 2 => false | 3 => false) = true →
        ∃ r ∈ D.Rset, r ∈ B6 D.T D.N ∧ ({D.f u, r} : Blk) ∉ E6 D.T D.N) : False := by
  obtain ⟨hdT, hdegN, hun⟩ := D.orbit_basics hf0 hf1 hf2 hf3
  have hdT0 : d D.T (D.f 0) = 1 := by rw [hdT 0]; decide
  have hdT1 : d D.T (D.f 1) = 1 := by rw [hdT 1]; decide
  have hdT2 : d D.T (D.f 2) = 1 := by rw [hdT 2]; decide
  have hdT3 : d D.T (D.f 3) = 1 := by rw [hdT 3]; decide
  have hdN0 : degN D.N (D.f 0) = 3 := by rw [hdegN 0]; decide
  have hdN1 : degN D.N (D.f 1) = 3 := by rw [hdegN 1]; decide
  have hdN2 : degN D.N (D.f 2) = 3 := by rw [hdegN 2]; decide
  have hdN3 : degN D.N (D.f 3) = 3 := by rw [hdegN 3]; decide
  have hu0 : (D.untrigCols 0).card = 2 := by rw [hun 0]; decide
  have hu1 : (D.untrigCols 1).card = 2 := by rw [hun 1]; decide
  have hu2 : (D.untrigCols 2).card = 2 := by rw [hun 2]; decide
  have hu3 : (D.untrigCols 3).card = 2 := by rw [hun 3]; decide
  have hd02 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 0) (b := 2) rfl (by decide)
  have hd20 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 2) (b := 0) rfl (by decide)
  have hd13 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 1) (b := 3) rfl (by decide)
  have hd31 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 3) (b := 1) rfl (by decide)
  have hok := Bool.and_eq_true _ _ |>.mp ok_o0_b0_0
  have hcc := hok.1; simp only [Bool.and_eq_true] at hcc
  have hdt_sum : 20 + (d D.T (D.f 0) + d D.T (D.f 1) + d D.T (D.f 2) + d D.T (D.f 3)) = 24 := by omega
  have hnt_all (v : Fin 4) : 1 ≤ (D.Rset.filter fun q => D.trigColAt v q ≤ 5).card := by
    fin_cases v
    · have h2 := (D.rem_and_nt 0).2 hd02; rw [hdN0, hu0] at h2; exact h2
    · have h2 := (D.rem_and_nt 1).2 hd13; rw [hdN1, hu1] at h2; exact h2
    · have h2 := (D.rem_and_nt 2).2 hd20; rw [hdN2, hu2] at h2; exact h2
    · have h2 := (D.rem_and_nt 3).2 hd31; rw [hdN3, hu3] at h2; exact h2
  have h20 : (∃ i : Fin 6, ({D.f 2, D.f 0} : Blk) ∈ D.N i) ↔ (∃ i : Fin 6, ({D.f 0, D.f 2} : Blk) ∈ D.N i) := by
    constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, by rw [pair_comm]; exact hi⟩
  have h31 : (∃ i : Fin 6, ({D.f 3, D.f 1} : Blk) ∈ D.N i) ↔ (∃ i : Fin 6, ({D.f 1, D.f 3} : Blk) ∈ D.N i) := by
    constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, by rw [pair_comm]; exact hi⟩
  have hforb : 0 = 1 → ∀ i ∈ m6Set m0, ∃ u : Fin 4, (match u with | 0 => false | 1 => false | 2 => false | 3 => false) = false ∧ i ∈ D.F u := fun _ i hi => absurd (mem_filter.mp hi).2 (by revert i; decide)
  have hkb (q : Pt) (hqR : q ∈ D.Rset) : keepBno 0 false false false false m0 (D.vtypeOf m3 m12 q) = true :=
    D.keepBno_vtypeOf m3 m12 0 false false false false m0 (by omega) hbR0 hbR1_m hforb hqR
  by_cases he02 : ∃ i : Fin 6, ({D.f 0, D.f 2} : Blk) ∈ D.N i <;>
  by_cases he13 : ∃ i : Fin 6, ({D.f 1, D.f 3} : Blk) ∈ D.N i
  · refine D.fire_tree (s0 := m3) (s1 := m12) ⟨0,false,false,false,false,20,2,2,2,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,true,true⟩ tree_o0_c0 hcc.1.1
      (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); rw [hkb q hqR] at hq; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hq; exact hq.1.1)
      (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
      (fun v => by
        fin_cases v
        · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
        · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
        · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
        · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
      (fun v => by have := hnt_all v; fin_cases v <;> exact this) (fun _ => hh54) (fun _ => hrot_a (by simp [he02, he13])) (by simp)
  · refine D.fire_tree (s0 := m3) (s1 := m12) ⟨0,false,false,false,false,20,2,3,2,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c1 hcc.1.2
      (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); rw [hkb q hqR] at hq; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hq; exact hq.1.2)
      (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
      (fun v => by
        fin_cases v
        · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
        · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
        · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
        · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
      (fun v => by have := hnt_all v; fin_cases v <;> exact this) (fun _ => hh54) (fun h => by cases h) (by simp)
  · exact hrot_rem ⟨he02, he13⟩
  · refine D.fire_tree (s0 := m3) (s1 := m12) ⟨0,false,false,false,false,20,3,3,3,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,true,true⟩ tree_o0_c2 hcc.2
      (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); rw [hkb q hqR] at hq; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hq; exact hq.2)
      (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
      (fun v => by
        fin_cases v
        · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
        · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
        · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
        · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
      (fun v => by have := hnt_all v; fin_cases v <;> exact this) (fun _ => hh54) (fun _ => hrot_a (by simp [he02, he13])) (by simp)
private lemma kill_o0_b1_15_core (D : C4Data)
    (hf0 : m6Of (D.F 0) = m3) (hf1 : m6Of (D.F 1) = m12)
    (hf2 : m6Of (D.F 2) = m3) (hf3 : m6Of (D.F 3) = m12)
    (hh54 : (D.HitP m32).card ≤ (D.HitP m16).card)
    (hrot_rem : ¬ ((¬ ∃ i : Fin 6, ({D.f 0, D.f 2} : Blk) ∈ D.N i) ∧ (∃ i : Fin 6, ({D.f 1, D.f 3} : Blk) ∈ D.N i)))
    (hrot_a : ((∃ i : Fin 6, ({D.f 0, D.f 2} : Blk) ∈ D.N i) ↔ (∃ i : Fin 6, ({D.f 1, D.f 3} : Blk) ∈ D.N i)) → (D.CovP m12).card ≤ (D.CovP m3).card)
    (hbR0 : 1 = 0 → ∀ r ∈ D.Rset, r ∉ B6 D.T D.N)
    (hbR1_m : 1 = 1 → ∀ u : Fin 4, (match u with | 0 => true | 1 => true | 2 => true | 3 => true) = false →
      ∀ r ∈ D.Rset, r ∈ B6 D.T D.N → ({D.f u, r} : Blk) ∈ E6 D.T D.N)
    (hbR1_ex : 1 = 1 → (∃ r ∈ D.Rset, r ∈ B6 D.T D.N) ∧
      ∀ u : Fin 4, (match u with | 0 => true | 1 => true | 2 => true | 3 => true) = true →
        ∃ r ∈ D.Rset, r ∈ B6 D.T D.N ∧ ({D.f u, r} : Blk) ∉ E6 D.T D.N) : False := by
  obtain ⟨hdT, hdegN, hun⟩ := D.orbit_basics hf0 hf1 hf2 hf3
  have hdT0 : d D.T (D.f 0) = 1 := by rw [hdT 0]; decide
  have hdT1 : d D.T (D.f 1) = 1 := by rw [hdT 1]; decide
  have hdT2 : d D.T (D.f 2) = 1 := by rw [hdT 2]; decide
  have hdT3 : d D.T (D.f 3) = 1 := by rw [hdT 3]; decide
  have hdN0 : degN D.N (D.f 0) = 3 := by rw [hdegN 0]; decide
  have hdN1 : degN D.N (D.f 1) = 3 := by rw [hdegN 1]; decide
  have hdN2 : degN D.N (D.f 2) = 3 := by rw [hdegN 2]; decide
  have hdN3 : degN D.N (D.f 3) = 3 := by rw [hdegN 3]; decide
  have hu0 : (D.untrigCols 0).card = 2 := by rw [hun 0]; decide
  have hu1 : (D.untrigCols 1).card = 2 := by rw [hun 1]; decide
  have hu2 : (D.untrigCols 2).card = 2 := by rw [hun 2]; decide
  have hu3 : (D.untrigCols 3).card = 2 := by rw [hun 3]; decide
  have hd02 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 0) (b := 2) rfl (by decide)
  have hd20 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 2) (b := 0) rfl (by decide)
  have hd13 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 1) (b := 3) rfl (by decide)
  have hd31 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 3) (b := 1) rfl (by decide)
  have hok := Bool.and_eq_true _ _ |>.mp ok_o0_b1_15
  have hcc := hok.1; simp only [Bool.and_eq_true] at hcc
  have hdt_sum : 20 + (d D.T (D.f 0) + d D.T (D.f 1) + d D.T (D.f 2) + d D.T (D.f 3)) = 24 := by omega
  have hnt_all (v : Fin 4) : 1 ≤ (D.Rset.filter fun q => D.trigColAt v q ≤ 5).card := by
    fin_cases v
    · have h2 := (D.rem_and_nt 0).2 hd02; rw [hdN0, hu0] at h2; exact h2
    · have h2 := (D.rem_and_nt 1).2 hd13; rw [hdN1, hu1] at h2; exact h2
    · have h2 := (D.rem_and_nt 2).2 hd20; rw [hdN2, hu2] at h2; exact h2
    · have h2 := (D.rem_and_nt 3).2 hd31; rw [hdN3, hu3] at h2; exact h2
  have h20 : (∃ i : Fin 6, ({D.f 2, D.f 0} : Blk) ∈ D.N i) ↔ (∃ i : Fin 6, ({D.f 0, D.f 2} : Blk) ∈ D.N i) := by
    constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, by rw [pair_comm]; exact hi⟩
  have h31 : (∃ i : Fin 6, ({D.f 3, D.f 1} : Blk) ∈ D.N i) ↔ (∃ i : Fin 6, ({D.f 1, D.f 3} : Blk) ∈ D.N i) := by
    constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, by rw [pair_comm]; exact hi⟩
  have hforb : 1 = 1 → ∀ i ∈ m6Set m0, ∃ u : Fin 4, (match u with | 0 => true | 1 => true | 2 => true | 3 => true) = false ∧ i ∈ D.F u := fun _ i hi => absurd (mem_filter.mp hi).2 (by revert i; decide)
  have hkb (q : Pt) (hqR : q ∈ D.Rset) : keepBno 1 true true true true m0 (D.vtypeOf m3 m12 q) = true :=
    D.keepBno_vtypeOf m3 m12 1 true true true true m0 (by omega) hbR0 hbR1_m hforb hqR
  by_cases he02 : ∃ i : Fin 6, ({D.f 0, D.f 2} : Blk) ∈ D.N i <;>
  by_cases he13 : ∃ i : Fin 6, ({D.f 1, D.f 3} : Blk) ∈ D.N i
  · refine D.fire_tree (s0 := m3) (s1 := m12) ⟨1,true,true,true,true,20,2,2,2,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,true,true⟩ tree_o0_c3 hcc.1.1
      (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); rw [hkb q hqR] at hq; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hq; exact hq.1.1)
      (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
      (fun v => by
        fin_cases v
        · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
        · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
        · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
        · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
      (fun v => by have := hnt_all v; fin_cases v <;> exact this) (fun _ => hh54) (fun _ => hrot_a (by simp [he02, he13])) (by simp)
  · refine D.fire_tree (s0 := m3) (s1 := m12) ⟨1,true,true,true,true,20,2,3,2,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c4 hcc.1.2
      (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); rw [hkb q hqR] at hq; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hq; exact hq.1.2)
      (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
      (fun v => by
        fin_cases v
        · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
        · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
        · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
        · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
      (fun v => by have := hnt_all v; fin_cases v <;> exact this) (fun _ => hh54) (fun h => by cases h) (by simp)
  · exact hrot_rem ⟨he02, he13⟩
  · refine D.fire_tree (s0 := m3) (s1 := m12) ⟨1,true,true,true,true,20,3,3,3,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,true,true⟩ tree_o0_c5 hcc.2
      (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); rw [hkb q hqR] at hq; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hq; exact hq.2)
      (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
      (fun v => by
        fin_cases v
        · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
        · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
        · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
        · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
      (fun v => by have := hnt_all v; fin_cases v <;> exact this) (fun _ => hh54) (fun _ => hrot_a (by simp [he02, he13])) (by simp)
private lemma kill_o0_b1_14_core (D : C4Data)
    (hf0 : m6Of (D.F 0) = m3) (hf1 : m6Of (D.F 1) = m12)
    (hf2 : m6Of (D.F 2) = m3) (hf3 : m6Of (D.F 3) = m12)
    (hh54 : (D.HitP m32).card ≤ (D.HitP m16).card)
    
    
    (hbR0 : 1 = 0 → ∀ r ∈ D.Rset, r ∉ B6 D.T D.N)
    (hbR1_m : 1 = 1 → ∀ u : Fin 4, (match u with | 0 => false | 1 => true | 2 => true | 3 => true) = false →
      ∀ r ∈ D.Rset, r ∈ B6 D.T D.N → ({D.f u, r} : Blk) ∈ E6 D.T D.N)
    (hbR1_ex : 1 = 1 → (∃ r ∈ D.Rset, r ∈ B6 D.T D.N) ∧
      ∀ u : Fin 4, (match u with | 0 => false | 1 => true | 2 => true | 3 => true) = true →
        ∃ r ∈ D.Rset, r ∈ B6 D.T D.N ∧ ({D.f u, r} : Blk) ∉ E6 D.T D.N) : False := by
  obtain ⟨hdT, hdegN, hun⟩ := D.orbit_basics hf0 hf1 hf2 hf3
  have hdT0 : d D.T (D.f 0) = 1 := by rw [hdT 0]; decide
  have hdT1 : d D.T (D.f 1) = 1 := by rw [hdT 1]; decide
  have hdT2 : d D.T (D.f 2) = 1 := by rw [hdT 2]; decide
  have hdT3 : d D.T (D.f 3) = 1 := by rw [hdT 3]; decide
  have hdN0 : degN D.N (D.f 0) = 3 := by rw [hdegN 0]; decide
  have hdN1 : degN D.N (D.f 1) = 3 := by rw [hdegN 1]; decide
  have hdN2 : degN D.N (D.f 2) = 3 := by rw [hdegN 2]; decide
  have hdN3 : degN D.N (D.f 3) = 3 := by rw [hdegN 3]; decide
  have hu0 : (D.untrigCols 0).card = 2 := by rw [hun 0]; decide
  have hu1 : (D.untrigCols 1).card = 2 := by rw [hun 1]; decide
  have hu2 : (D.untrigCols 2).card = 2 := by rw [hun 2]; decide
  have hu3 : (D.untrigCols 3).card = 2 := by rw [hun 3]; decide
  have hd02 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 0) (b := 2) rfl (by decide)
  have hd20 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 2) (b := 0) rfl (by decide)
  have hd13 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 1) (b := 3) rfl (by decide)
  have hd31 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 3) (b := 1) rfl (by decide)
  have hok := Bool.and_eq_true _ _ |>.mp ok_o0_b1_14
  have hcc := hok.1; simp only [Bool.and_eq_true] at hcc
  have hdt_sum : 20 + (d D.T (D.f 0) + d D.T (D.f 1) + d D.T (D.f 2) + d D.T (D.f 3)) = 24 := by omega
  have hnt_all (v : Fin 4) : 1 ≤ (D.Rset.filter fun q => D.trigColAt v q ≤ 5).card := by
    fin_cases v
    · have h2 := (D.rem_and_nt 0).2 hd02; rw [hdN0, hu0] at h2; exact h2
    · have h2 := (D.rem_and_nt 1).2 hd13; rw [hdN1, hu1] at h2; exact h2
    · have h2 := (D.rem_and_nt 2).2 hd20; rw [hdN2, hu2] at h2; exact h2
    · have h2 := (D.rem_and_nt 3).2 hd31; rw [hdN3, hu3] at h2; exact h2
  have h20 : (∃ i : Fin 6, ({D.f 2, D.f 0} : Blk) ∈ D.N i) ↔ (∃ i : Fin 6, ({D.f 0, D.f 2} : Blk) ∈ D.N i) := by
    constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, by rw [pair_comm]; exact hi⟩
  have h31 : (∃ i : Fin 6, ({D.f 3, D.f 1} : Blk) ∈ D.N i) ↔ (∃ i : Fin 6, ({D.f 1, D.f 3} : Blk) ∈ D.N i) := by
    constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, by rw [pair_comm]; exact hi⟩
  have hforb : 1 = 1 → ∀ i ∈ m6Set m3, ∃ u : Fin 4, (match u with | 0 => false | 1 => true | 2 => true | 3 => true) = false ∧ i ∈ D.F u := fun _ i hi => by
    fin_cases i
    · exact ⟨0, rfl, by have h := congrArg (fun m => m.get (0 : Fin 6).val) hf0; rw [m6Of_get] at h; simpa [m3, M6.get] using h⟩
    · exact ⟨0, rfl, by have h := congrArg (fun m => m.get (1 : Fin 6).val) hf0; rw [m6Of_get] at h; simpa [m3, M6.get] using h⟩
    · exact absurd (show m3.get 2 = true from (mem_filter.mp hi).2) (by decide)
    · exact absurd (show m3.get 3 = true from (mem_filter.mp hi).2) (by decide)
    · exact absurd (show m3.get 4 = true from (mem_filter.mp hi).2) (by decide)
    · exact absurd (show m3.get 5 = true from (mem_filter.mp hi).2) (by decide)
  have hkb (q : Pt) (hqR : q ∈ D.Rset) : keepBno 1 false true true true m3 (D.vtypeOf m3 m12 q) = true :=
    D.keepBno_vtypeOf m3 m12 1 false true true true m3 (by omega) hbR0 hbR1_m hforb hqR
  by_cases he02 : ∃ i : Fin 6, ({D.f 0, D.f 2} : Blk) ∈ D.N i <;>
  by_cases he13 : ∃ i : Fin 6, ({D.f 1, D.f 3} : Blk) ∈ D.N i
  · refine D.fire_tree (s0 := m3) (s1 := m12) ⟨1,false,true,true,true,20,2,2,2,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c6 hcc.1.1.1
      (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); rw [hkb q hqR] at hq; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hq; exact hq.1.1.1)
      (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
      (fun v => by
        fin_cases v
        · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
        · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
        · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
        · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
      (fun v => by have := hnt_all v; fin_cases v <;> exact this) (fun _ => hh54) (fun h => by cases h) (by simp)
  · refine D.fire_tree (s0 := m3) (s1 := m12) ⟨1,false,true,true,true,20,2,3,2,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c7 hcc.1.1.2
      (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); rw [hkb q hqR] at hq; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hq; exact hq.1.1.2)
      (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
      (fun v => by
        fin_cases v
        · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
        · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
        · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
        · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
      (fun v => by have := hnt_all v; fin_cases v <;> exact this) (fun _ => hh54) (fun h => by cases h) (by simp)
  · refine D.fire_tree (s0 := m3) (s1 := m12) ⟨1,false,true,true,true,20,3,2,3,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c8 hcc.1.2
      (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); rw [hkb q hqR] at hq; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hq; exact hq.1.2)
      (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
      (fun v => by
        fin_cases v
        · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
        · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
        · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
        · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
      (fun v => by have := hnt_all v; fin_cases v <;> exact this) (fun _ => hh54) (fun h => by cases h) (by simp)
  · refine D.fire_tree (s0 := m3) (s1 := m12) ⟨1,false,true,true,true,20,3,3,3,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c9 hcc.2
      (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); rw [hkb q hqR] at hq; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hq; exact hq.2)
      (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
      (fun v => by
        fin_cases v
        · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
        · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
        · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
        · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
      (fun v => by have := hnt_all v; fin_cases v <;> exact this) (fun _ => hh54) (fun h => by cases h) (by simp)
private lemma kill_o0_b1_10_core (D : C4Data)
    (hf0 : m6Of (D.F 0) = m3) (hf1 : m6Of (D.F 1) = m12)
    (hf2 : m6Of (D.F 2) = m3) (hf3 : m6Of (D.F 3) = m12)
    (hh54 : (D.HitP m32).card ≤ (D.HitP m16).card)
    
    
    (hbR0 : 1 = 0 → ∀ r ∈ D.Rset, r ∉ B6 D.T D.N)
    (hbR1_m : 1 = 1 → ∀ u : Fin 4, (match u with | 0 => false | 1 => true | 2 => false | 3 => true) = false →
      ∀ r ∈ D.Rset, r ∈ B6 D.T D.N → ({D.f u, r} : Blk) ∈ E6 D.T D.N)
    (hbR1_ex : 1 = 1 → (∃ r ∈ D.Rset, r ∈ B6 D.T D.N) ∧
      ∀ u : Fin 4, (match u with | 0 => false | 1 => true | 2 => false | 3 => true) = true →
        ∃ r ∈ D.Rset, r ∈ B6 D.T D.N ∧ ({D.f u, r} : Blk) ∉ E6 D.T D.N) : False := by
  obtain ⟨hdT, hdegN, hun⟩ := D.orbit_basics hf0 hf1 hf2 hf3
  have hdT0 : d D.T (D.f 0) = 1 := by rw [hdT 0]; decide
  have hdT1 : d D.T (D.f 1) = 1 := by rw [hdT 1]; decide
  have hdT2 : d D.T (D.f 2) = 1 := by rw [hdT 2]; decide
  have hdT3 : d D.T (D.f 3) = 1 := by rw [hdT 3]; decide
  have hdN0 : degN D.N (D.f 0) = 3 := by rw [hdegN 0]; decide
  have hdN1 : degN D.N (D.f 1) = 3 := by rw [hdegN 1]; decide
  have hdN2 : degN D.N (D.f 2) = 3 := by rw [hdegN 2]; decide
  have hdN3 : degN D.N (D.f 3) = 3 := by rw [hdegN 3]; decide
  have hu0 : (D.untrigCols 0).card = 2 := by rw [hun 0]; decide
  have hu1 : (D.untrigCols 1).card = 2 := by rw [hun 1]; decide
  have hu2 : (D.untrigCols 2).card = 2 := by rw [hun 2]; decide
  have hu3 : (D.untrigCols 3).card = 2 := by rw [hun 3]; decide
  have hd02 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 0) (b := 2) rfl (by decide)
  have hd20 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 2) (b := 0) rfl (by decide)
  have hd13 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 1) (b := 3) rfl (by decide)
  have hd31 := D.diag_in_untrig hf0 hf1 hf2 hf3 (a := 3) (b := 1) rfl (by decide)
  have hok := Bool.and_eq_true _ _ |>.mp ok_o0_b1_10
  have hcc := hok.1; simp only [Bool.and_eq_true] at hcc
  have hdt_sum : 20 + (d D.T (D.f 0) + d D.T (D.f 1) + d D.T (D.f 2) + d D.T (D.f 3)) = 24 := by omega
  have hnt_all (v : Fin 4) : 1 ≤ (D.Rset.filter fun q => D.trigColAt v q ≤ 5).card := by
    fin_cases v
    · have h2 := (D.rem_and_nt 0).2 hd02; rw [hdN0, hu0] at h2; exact h2
    · have h2 := (D.rem_and_nt 1).2 hd13; rw [hdN1, hu1] at h2; exact h2
    · have h2 := (D.rem_and_nt 2).2 hd20; rw [hdN2, hu2] at h2; exact h2
    · have h2 := (D.rem_and_nt 3).2 hd31; rw [hdN3, hu3] at h2; exact h2
  have h20 : (∃ i : Fin 6, ({D.f 2, D.f 0} : Blk) ∈ D.N i) ↔ (∃ i : Fin 6, ({D.f 0, D.f 2} : Blk) ∈ D.N i) := by
    constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, by rw [pair_comm]; exact hi⟩
  have h31 : (∃ i : Fin 6, ({D.f 3, D.f 1} : Blk) ∈ D.N i) ↔ (∃ i : Fin 6, ({D.f 1, D.f 3} : Blk) ∈ D.N i) := by
    constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, by rw [pair_comm]; exact hi⟩
  have hforb : 1 = 1 → ∀ i ∈ m6Set m3, ∃ u : Fin 4, (match u with | 0 => false | 1 => true | 2 => false | 3 => true) = false ∧ i ∈ D.F u := fun _ i hi => by
    fin_cases i
    · exact ⟨0, rfl, by have h := congrArg (fun m => m.get (0 : Fin 6).val) hf0; rw [m6Of_get] at h; simpa [m3, M6.get] using h⟩
    · exact ⟨0, rfl, by have h := congrArg (fun m => m.get (1 : Fin 6).val) hf0; rw [m6Of_get] at h; simpa [m3, M6.get] using h⟩
    · exact absurd (show m3.get 2 = true from (mem_filter.mp hi).2) (by decide)
    · exact absurd (show m3.get 3 = true from (mem_filter.mp hi).2) (by decide)
    · exact absurd (show m3.get 4 = true from (mem_filter.mp hi).2) (by decide)
    · exact absurd (show m3.get 5 = true from (mem_filter.mp hi).2) (by decide)
  have hkb (q : Pt) (hqR : q ∈ D.Rset) : keepBno 1 false true false true m3 (D.vtypeOf m3 m12 q) = true :=
    D.keepBno_vtypeOf m3 m12 1 false true false true m3 (by omega) hbR0 hbR1_m hforb hqR
  by_cases he02 : ∃ i : Fin 6, ({D.f 0, D.f 2} : Blk) ∈ D.N i <;>
  by_cases he13 : ∃ i : Fin 6, ({D.f 1, D.f 3} : Blk) ∈ D.N i
  · refine D.fire_tree (s0 := m3) (s1 := m12) ⟨1,false,true,false,true,20,2,2,2,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c10 hcc.1.1.1
      (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); rw [hkb q hqR] at hq; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hq; exact hq.1.1.1)
      (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
      (fun v => by
        fin_cases v
        · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
        · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
        · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
        · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
      (fun v => by have := hnt_all v; fin_cases v <;> exact this) (fun _ => hh54) (fun h => by cases h) (by simp)
  · refine D.fire_tree (s0 := m3) (s1 := m12) ⟨1,false,true,false,true,20,2,3,2,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c11 hcc.1.1.2
      (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); rw [hkb q hqR] at hq; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hq; exact hq.1.1.2)
      (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
      (fun v => by
        fin_cases v
        · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
        · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
        · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
        · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
      (fun v => by have := hnt_all v; fin_cases v <;> exact this) (fun _ => hh54) (fun h => by cases h) (by simp)
  · refine D.fire_tree (s0 := m3) (s1 := m12) ⟨1,false,true,false,true,20,3,2,3,2,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c12 hcc.1.2
      (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); rw [hkb q hqR] at hq; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hq; exact hq.1.2)
      (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
      (fun v => by
        fin_cases v
        · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
        · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
        · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
        · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
      (fun v => by have := hnt_all v; fin_cases v <;> exact this) (fun _ => hh54) (fun h => by cases h) (by simp)
  · refine D.fire_tree (s0 := m3) (s1 := m12) ⟨1,false,true,false,true,20,3,3,3,3,1,1,1,1,0,8,0,8,0,8,0,8,0,8,0,8,0,8,false,true⟩ tree_o0_c13 hcc.2
      (fun q hqR => by have hq := D.forallTypes_vtypeOf hf0 hf1 hf2 hf3 hok.2 (q := q); rw [hkb q hqR] at hq; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hq; exact hq.2)
      (fun h => ⟨(hbR1_ex h).1, fun u hu => (hbR1_ex h).2 u (by fin_cases u <;> exact hu)⟩) hdt_sum
      (fun v => by
        fin_cases v
        · have hr := (D.rem_and_nt 0).1; simp [Ctx.remAt, fin4Next, b2n, he02, hdN0] at hr ⊢; omega
        · have hr := (D.rem_and_nt 1).1; simp [Ctx.remAt, fin4Next, b2n, he13, hdN1] at hr ⊢; omega
        · have hr := (D.rem_and_nt 2).1; simp [Ctx.remAt, fin4Next, b2n, h20, he02, hdN2] at hr ⊢; omega
        · have hr := (D.rem_and_nt 3).1; simp [Ctx.remAt, fin4Next, b2n, h31, he13, hdN3] at hr ⊢; omega)
      (fun v => by have := hnt_all v; fin_cases v <;> exact this) (fun _ => hh54) (fun h => by cases h) (by simp)

private lemma kill_o0_b0_0 (D : C4Data)
    (hf0 : m6Of (D.F 0) = m3) (hf1 : m6Of (D.F 1) = m12)
    (hf2 : m6Of (D.F 2) = m3) (hf3 : m6Of (D.F 3) = m12)
    (h0 : ∀ r ∈ D.Rset, r ∉ B6 D.T D.N) : False := by
  have step (D1 : C4Data) (g0 : m6Of (D1.F 0) = m3) (g1 : m6Of (D1.F 1) = m12)
      (g2 : m6Of (D1.F 2) = m3) (g3 : m6Of (D1.F 3) = m12)
      (h0' : ∀ r ∈ D1.Rset, r ∉ B6 D1.T D1.N)
      (hh : (D1.HitP m32).card ≤ (D1.HitP m16).card) : False := by
    by_cases hbad : ((¬ ∃ i : Fin 6, ({D1.f 0, D1.f 2} : Blk) ∈ D1.N i) ∧ (∃ i : Fin 6, ({D1.f 1, D1.f 3} : Blk) ∈ D1.N i)) ∨
        (((∃ i : Fin 6, ({D1.f 0, D1.f 2} : Blk) ∈ D1.N i) ↔ (∃ i : Fin 6, ({D1.f 1, D1.f 3} : Blk) ∈ D1.N i)) ∧ (D1.CovP m3).card < (D1.CovP m12).card)
    · let D2 := (D1.permCycle (d4Perm 1) (d4Perm_adj 1)).permColors swap01_23
      have hh' : (D2.HitP m32).card ≤ (D2.HitP m16).card := by
        have ha := D1.HitP_perm (d4Perm 1) (d4Perm_adj 1) swap01_23 m32
        have hb := D1.HitP_perm (d4Perm 1) (d4Perm_adj 1) swap01_23 m16
        rw [show permM6 swap01_23 m32 = m32 by decide] at ha
        rw [show permM6 swap01_23 m16 = m16 by decide] at hb
        change D2.HitP m32 = D1.HitP m32 at ha
        change D2.HitP m16 = D1.HitP m16 at hb
        rw [ha, hb]; exact hh
      have hcov0 : D2.CovP m3 = D1.CovP m12 := by
        simpa [D2, show permM6 swap01_23 m12 = m3 by decide] using D1.CovP_perm (d4Perm 1) (d4Perm_adj 1) swap01_23 m12
      have hcov1 : D2.CovP m12 = D1.CovP m3 := by
        simpa [D2, show permM6 swap01_23 m3 = m12 by decide] using D1.CovP_perm (d4Perm 1) (d4Perm_adj 1) swap01_23 m3
      have hN02 : (∃ i : Fin 6, ({D2.f 0, D2.f 2} : Blk) ∈ D2.N i) ↔ (∃ i : Fin 6, ({D1.f 1, D1.f 3} : Blk) ∈ D1.N i) := by
        simp only [D2, C4Data.permColors, C4Data.permCycle, Function.comp_apply, d4Perm]
        exact ⟨fun ⟨i, hi⟩ => ⟨swap01_23.symm i, hi⟩, fun ⟨i, hi⟩ => ⟨swap01_23 i, by simpa using hi⟩⟩
      have hN13 : (∃ i : Fin 6, ({D2.f 1, D2.f 3} : Blk) ∈ D2.N i) ↔ (∃ i : Fin 6, ({D1.f 0, D1.f 2} : Blk) ∈ D1.N i) := by
        simp only [D2, C4Data.permColors, C4Data.permCycle, Function.comp_apply, d4Perm]
        exact ⟨fun ⟨i, hi⟩ => ⟨swap01_23.symm i, by rw [pair_comm]; exact hi⟩, fun ⟨i, hi⟩ => ⟨swap01_23 i, by rw [pair_comm]; simpa using hi⟩⟩
      refine kill_o0_b0_0_core D2 ?_ ?_ ?_ ?_ hh' ?_ ?_ ?_ (fun h => by cases h) (fun h => by cases h)
      · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, g1]; decide
      · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, g2]; decide
      · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, g3]; decide
      · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, g0]; decide
      · rw [hN02, hN13]; rcases hbad with ⟨h1, h2⟩ | ⟨hiff, _⟩; exact fun ⟨hn, _⟩ => hn h2; exact fun ⟨hn, hy⟩ => hn (hiff.mp hy)
      · intro hiff'; rw [hcov0, hcov1]; rcases hbad with ⟨h1, h2⟩ | ⟨_, hlt⟩
        · rw [hN02, hN13] at hiff'; exact absurd (hiff'.mp h2) h1
        · omega
      · intro _ r hrR; rw [C4Data.permColors_Rset, C4Data.permCycle_Rset] at hrR; rw [C4Data.permColors_B6, C4Data.permCycle_B6]; exact h0' r hrR
    · rw [not_or] at hbad
      exact kill_o0_b0_0_core D1 g0 g1 g2 g3 hh hbad.1 (fun hiff => by by_contra hlt; exact hbad.2 ⟨hiff, Nat.lt_of_not_le hlt⟩) (fun _ => h0') (fun h => by cases h) (fun h => by cases h)
  by_cases hh : (D.HitP m32).card ≤ (D.HitP m16).card
  · exact step D hf0 hf1 hf2 hf3 h0 hh
  · let D' := D.permColors swap45
    have ha := D.HitP_permColors swap45 m32
    have hb := D.HitP_permColors swap45 m16
    have hh' : (D'.HitP m32).card ≤ (D'.HitP m16).card := by
      have h1 : D'.HitP m32 = D.HitP m16 := by simpa [D', show permM6 swap45 m16 = m32 by decide] using hb
      have h2 : D'.HitP m16 = D.HitP m32 := by simpa [D', show permM6 swap45 m32 = m16 by decide] using ha
      rw [h1, h2]; omega
    refine step D' ?_ ?_ ?_ ?_ (fun r hrR => by simpa [D', C4Data.permColors_Rset, C4Data.permColors_B6] using h0 r hrR) hh'
    · rw [C4Data.permColors_F, ← permM6_m6Of, hf0]; decide
    · rw [C4Data.permColors_F, ← permM6_m6Of, hf1]; decide
    · rw [C4Data.permColors_F, ← permM6_m6Of, hf2]; decide
    · rw [C4Data.permColors_F, ← permM6_m6Of, hf3]; decide

private lemma kill_o0_b1_15 (D : C4Data)
    (hf0 : m6Of (D.F 0) = m3) (hf1 : m6Of (D.F 1) = m12)
    (hf2 : m6Of (D.F 2) = m3) (hf3 : m6Of (D.F 3) = m12)
    (hex : ∃ r ∈ D.Rset, r ∈ B6 D.T D.N)
    (he : ∀ u : Fin 4, ∃ r ∈ D.Rset, r ∈ B6 D.T D.N ∧ ({D.f u, r} : Blk) ∉ E6 D.T D.N) : False := by
  have step (D1 : C4Data) (g0 : m6Of (D1.F 0) = m3) (g1 : m6Of (D1.F 1) = m12)
      (g2 : m6Of (D1.F 2) = m3) (g3 : m6Of (D1.F 3) = m12)
      (hex' : ∃ r ∈ D1.Rset, r ∈ B6 D1.T D1.N)
      (he' : ∀ u : Fin 4, ∃ r ∈ D1.Rset, r ∈ B6 D1.T D1.N ∧ ({D1.f u, r} : Blk) ∉ E6 D1.T D1.N)
      (hh : (D1.HitP m32).card ≤ (D1.HitP m16).card) : False := by
    by_cases hbad : ((¬ ∃ i : Fin 6, ({D1.f 0, D1.f 2} : Blk) ∈ D1.N i) ∧ (∃ i : Fin 6, ({D1.f 1, D1.f 3} : Blk) ∈ D1.N i)) ∨
        (((∃ i : Fin 6, ({D1.f 0, D1.f 2} : Blk) ∈ D1.N i) ↔ (∃ i : Fin 6, ({D1.f 1, D1.f 3} : Blk) ∈ D1.N i)) ∧ (D1.CovP m3).card < (D1.CovP m12).card)
    · let D2 := (D1.permCycle (d4Perm 1) (d4Perm_adj 1)).permColors swap01_23
      have hh' : (D2.HitP m32).card ≤ (D2.HitP m16).card := by
        have ha := D1.HitP_perm (d4Perm 1) (d4Perm_adj 1) swap01_23 m32
        have hb := D1.HitP_perm (d4Perm 1) (d4Perm_adj 1) swap01_23 m16
        rw [show permM6 swap01_23 m32 = m32 by decide] at ha
        rw [show permM6 swap01_23 m16 = m16 by decide] at hb
        change D2.HitP m32 = D1.HitP m32 at ha
        change D2.HitP m16 = D1.HitP m16 at hb
        rw [ha, hb]; exact hh
      have hcov0 : D2.CovP m3 = D1.CovP m12 := by
        simpa [D2, show permM6 swap01_23 m12 = m3 by decide] using D1.CovP_perm (d4Perm 1) (d4Perm_adj 1) swap01_23 m12
      have hcov1 : D2.CovP m12 = D1.CovP m3 := by
        simpa [D2, show permM6 swap01_23 m3 = m12 by decide] using D1.CovP_perm (d4Perm 1) (d4Perm_adj 1) swap01_23 m3
      have hN02 : (∃ i : Fin 6, ({D2.f 0, D2.f 2} : Blk) ∈ D2.N i) ↔ (∃ i : Fin 6, ({D1.f 1, D1.f 3} : Blk) ∈ D1.N i) := by
        simp only [D2, C4Data.permColors, C4Data.permCycle, Function.comp_apply, d4Perm]
        exact ⟨fun ⟨i, hi⟩ => ⟨swap01_23.symm i, hi⟩, fun ⟨i, hi⟩ => ⟨swap01_23 i, by simpa using hi⟩⟩
      have hN13 : (∃ i : Fin 6, ({D2.f 1, D2.f 3} : Blk) ∈ D2.N i) ↔ (∃ i : Fin 6, ({D1.f 0, D1.f 2} : Blk) ∈ D1.N i) := by
        simp only [D2, C4Data.permColors, C4Data.permCycle, Function.comp_apply, d4Perm]
        exact ⟨fun ⟨i, hi⟩ => ⟨swap01_23.symm i, by rw [pair_comm]; exact hi⟩, fun ⟨i, hi⟩ => ⟨swap01_23 i, by rw [pair_comm]; simpa using hi⟩⟩
      refine kill_o0_b1_15_core D2 ?_ ?_ ?_ ?_ hh' ?_ ?_ (fun h => by cases h) (fun _ u hu => by fin_cases u <;> cases hu) ?_
      · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, g1]; decide
      · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, g2]; decide
      · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, g3]; decide
      · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, g0]; decide
      · rw [hN02, hN13]; rcases hbad with ⟨h1, h2⟩ | ⟨hiff, _⟩; exact fun ⟨hn, _⟩ => hn h2; exact fun ⟨hn, hy⟩ => hn (hiff.mp hy)
      · intro hiff'; rw [hcov0, hcov1]; rcases hbad with ⟨h1, h2⟩ | ⟨_, hlt⟩
        · rw [hN02, hN13] at hiff'; exact absurd (hiff'.mp h2) h1
        · omega
      · intro _; refine ⟨by simpa [D2, C4Data.permColors_Rset, C4Data.permCycle_Rset, C4Data.permColors_B6, C4Data.permCycle_B6] using hex', fun u _ => ?_⟩
        simpa [D2, C4Data.permColors_Rset, C4Data.permCycle_Rset, C4Data.permColors_B6, C4Data.permCycle_B6, C4Data.permColors_E6, C4Data.permCycle_E6, C4Data.permColors_f, C4Data.permCycle_f] using he' (d4Perm 1 u)
    · rw [not_or] at hbad
      exact kill_o0_b1_15_core D1 g0 g1 g2 g3 hh hbad.1 (fun hiff => by by_contra hlt; exact hbad.2 ⟨hiff, Nat.lt_of_not_le hlt⟩) (fun h => by cases h) (fun _ u hu => by fin_cases u <;> cases hu) (fun _ => ⟨hex', fun u _ => he' u⟩)
  by_cases hh : (D.HitP m32).card ≤ (D.HitP m16).card
  · exact step D hf0 hf1 hf2 hf3 hex he hh
  · let D' := D.permColors swap45
    have ha := D.HitP_permColors swap45 m32
    have hb := D.HitP_permColors swap45 m16
    have hh' : (D'.HitP m32).card ≤ (D'.HitP m16).card := by
      have h1 : D'.HitP m32 = D.HitP m16 := by simpa [D', show permM6 swap45 m16 = m32 by decide] using hb
      have h2 : D'.HitP m16 = D.HitP m32 := by simpa [D', show permM6 swap45 m32 = m16 by decide] using ha
      rw [h1, h2]; omega
    refine step D' ?_ ?_ ?_ ?_ (by simpa [D', C4Data.permColors_Rset, C4Data.permColors_B6] using hex)
      (fun u => by simpa [D', C4Data.permColors_Rset, C4Data.permColors_B6, C4Data.permColors_E6, C4Data.permColors_f] using he u) hh'
    · rw [C4Data.permColors_F, ← permM6_m6Of, hf0]; decide
    · rw [C4Data.permColors_F, ← permM6_m6Of, hf1]; decide
    · rw [C4Data.permColors_F, ← permM6_m6Of, hf2]; decide
    · rw [C4Data.permColors_F, ← permM6_m6Of, hf3]; decide

private lemma kill_o0_b1_14 (D : C4Data)
    (hf0 : m6Of (D.F 0) = m3) (hf1 : m6Of (D.F 1) = m12)
    (hf2 : m6Of (D.F 2) = m3) (hf3 : m6Of (D.F 3) = m12)
    (hex : ∃ r ∈ D.Rset, r ∈ B6 D.T D.N)
    (hm0 : ∀ r ∈ D.Rset, r ∈ B6 D.T D.N → ({D.f 0, r} : Blk) ∈ E6 D.T D.N)
    (he : ∀ u : Fin 4, u ≠ 0 → ∃ r ∈ D.Rset, r ∈ B6 D.T D.N ∧ ({D.f u, r} : Blk) ∉ E6 D.T D.N) : False := by
  by_cases hh : (D.HitP m32).card ≤ (D.HitP m16).card
  · exact kill_o0_b1_14_core D hf0 hf1 hf2 hf3 hh (fun h => by cases h)
      (fun _ u hu => by fin_cases u; exact hm0; cases hu; cases hu; cases hu)
      (fun _ => ⟨hex, fun u hu => by fin_cases u; cases hu; exact he 1 (by decide); exact he 2 (by decide); exact he 3 (by decide)⟩)
  · let D' := D.permColors swap45
    have ha := D.HitP_permColors swap45 m32
    have hb := D.HitP_permColors swap45 m16
    have hh' : (D'.HitP m32).card ≤ (D'.HitP m16).card := by
      have h1 : D'.HitP m32 = D.HitP m16 := by simpa [D', show permM6 swap45 m16 = m32 by decide] using hb
      have h2 : D'.HitP m16 = D.HitP m32 := by simpa [D', show permM6 swap45 m32 = m16 by decide] using ha
      rw [h1, h2]; omega
    refine kill_o0_b1_14_core D' ?_ ?_ ?_ ?_ hh' (fun h => by cases h)
      (fun _ u hu => by fin_cases u; simpa [D', C4Data.permColors_Rset, C4Data.permColors_B6, C4Data.permColors_E6, C4Data.permColors_f] using hm0; cases hu; cases hu; cases hu)
      (fun _ => ⟨by simpa [D', C4Data.permColors_Rset, C4Data.permColors_B6] using hex, fun u hu => by
        fin_cases u
        · cases hu
        · simpa [D', C4Data.permColors_Rset, C4Data.permColors_B6, C4Data.permColors_E6, C4Data.permColors_f] using he 1 (by decide)
        · simpa [D', C4Data.permColors_Rset, C4Data.permColors_B6, C4Data.permColors_E6, C4Data.permColors_f] using he 2 (by decide)
        · simpa [D', C4Data.permColors_Rset, C4Data.permColors_B6, C4Data.permColors_E6, C4Data.permColors_f] using he 3 (by decide)⟩)
    · rw [C4Data.permColors_F, ← permM6_m6Of, hf0]; decide
    · rw [C4Data.permColors_F, ← permM6_m6Of, hf1]; decide
    · rw [C4Data.permColors_F, ← permM6_m6Of, hf2]; decide
    · rw [C4Data.permColors_F, ← permM6_m6Of, hf3]; decide

private lemma kill_o0_b1_10 (D : C4Data)
    (hf0 : m6Of (D.F 0) = m3) (hf1 : m6Of (D.F 1) = m12)
    (hf2 : m6Of (D.F 2) = m3) (hf3 : m6Of (D.F 3) = m12)
    (hex : ∃ r ∈ D.Rset, r ∈ B6 D.T D.N)
    (hm0 : ∀ r ∈ D.Rset, r ∈ B6 D.T D.N → ({D.f 0, r} : Blk) ∈ E6 D.T D.N)
    (hm2 : ∀ r ∈ D.Rset, r ∈ B6 D.T D.N → ({D.f 2, r} : Blk) ∈ E6 D.T D.N)
    (he1 : ∃ r ∈ D.Rset, r ∈ B6 D.T D.N ∧ ({D.f 1, r} : Blk) ∉ E6 D.T D.N)
    (he3 : ∃ r ∈ D.Rset, r ∈ B6 D.T D.N ∧ ({D.f 3, r} : Blk) ∉ E6 D.T D.N) : False := by
  by_cases hh : (D.HitP m32).card ≤ (D.HitP m16).card
  · exact kill_o0_b1_10_core D hf0 hf1 hf2 hf3 hh (fun h => by cases h)
      (fun _ u hu => by fin_cases u; exact hm0; cases hu; exact hm2; cases hu)
      (fun _ => ⟨hex, fun u hu => by fin_cases u; cases hu; exact he1; cases hu; exact he3⟩)
  · let D' := D.permColors swap45
    have ha := D.HitP_permColors swap45 m32
    have hb := D.HitP_permColors swap45 m16
    have hh' : (D'.HitP m32).card ≤ (D'.HitP m16).card := by
      have h1 : D'.HitP m32 = D.HitP m16 := by simpa [D', show permM6 swap45 m16 = m32 by decide] using hb
      have h2 : D'.HitP m16 = D.HitP m32 := by simpa [D', show permM6 swap45 m32 = m16 by decide] using ha
      rw [h1, h2]; omega
    refine kill_o0_b1_10_core D' ?_ ?_ ?_ ?_ hh' (fun h => by cases h)
      (fun _ u hu => by
        fin_cases u
        · simpa [D', C4Data.permColors_Rset, C4Data.permColors_B6, C4Data.permColors_E6, C4Data.permColors_f] using hm0
        · cases hu
        · simpa [D', C4Data.permColors_Rset, C4Data.permColors_B6, C4Data.permColors_E6, C4Data.permColors_f] using hm2
        · cases hu)
      (fun _ => ⟨by simpa [D', C4Data.permColors_Rset, C4Data.permColors_B6] using hex, fun u hu => by
        fin_cases u
        · cases hu
        · simpa [D', C4Data.permColors_Rset, C4Data.permColors_B6, C4Data.permColors_E6, C4Data.permColors_f] using he1
        · cases hu
        · simpa [D', C4Data.permColors_Rset, C4Data.permColors_B6, C4Data.permColors_E6, C4Data.permColors_f] using he3⟩)
    · rw [C4Data.permColors_F, ← permM6_m6Of, hf0]; decide
    · rw [C4Data.permColors_F, ← permM6_m6Of, hf1]; decide
    · rw [C4Data.permColors_F, ← permM6_m6Of, hf2]; decide
    · rw [C4Data.permColors_F, ← permM6_m6Of, hf3]; decide

private lemma kill_o0 (D : C4Data)
    (hf0 : m6Of (D.F 0) = m3) (hf1 : m6Of (D.F 1) = m12)
    (hf2 : m6Of (D.F 2) = m3) (hf3 : m6Of (D.F 3) = m12) : False := by
  rcases D.classify_bno with h0 | ⟨hex, b0, b1, b2, b3, hmem, hm, he⟩
  · exact kill_o0_b0_0 D hf0 hf1 hf2 hf3 h0
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    · exact kill_o0_b1_15 D hf0 hf1 hf2 hf3 hex (fun u => he u (by fin_cases u <;> rfl))
    · exact kill_o0_b1_14 D hf0 hf1 hf2 hf3 hex (hm 0 rfl) (fun u hu => he u (by fin_cases u <;> simp_all))
    · -- (true, false, true, true): rotate by 1 (d4Perm 1) + swap01_23!
      let D' := (D.permCycle (d4Perm 1) (d4Perm_adj 1)).permColors swap01_23
      refine kill_o0_b1_14 D' ?_ ?_ ?_ ?_ (by simpa [D', C4Data.permColors_Rset, C4Data.permCycle_Rset, C4Data.permColors_B6, C4Data.permCycle_B6] using hex) ?_ ?_
      · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, hf1]; decide
      · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, hf2]; decide
      · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, hf3]; decide
      · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, hf0]; decide
      · intro r hrR hrB; rw [C4Data.permColors_Rset, C4Data.permCycle_Rset] at hrR; rw [C4Data.permColors_B6, C4Data.permCycle_B6] at hrB; rw [C4Data.permColors_E6, C4Data.permCycle_E6]
        exact hm 1 rfl r hrR hrB
      · intro u hu; fin_cases u
        · exact absurd rfl hu
        · simpa [D', C4Data.permColors_Rset, C4Data.permCycle_Rset, C4Data.permColors_B6, C4Data.permCycle_B6, C4Data.permColors_E6, C4Data.permCycle_E6, C4Data.permColors_f, C4Data.permCycle_f, d4Perm] using he 2 rfl
        · simpa [D', C4Data.permColors_Rset, C4Data.permCycle_Rset, C4Data.permColors_B6, C4Data.permCycle_B6, C4Data.permColors_E6, C4Data.permCycle_E6, C4Data.permColors_f, C4Data.permCycle_f, d4Perm] using he 3 rfl
        · simpa [D', C4Data.permColors_Rset, C4Data.permCycle_Rset, C4Data.permColors_B6, C4Data.permCycle_B6, C4Data.permColors_E6, C4Data.permCycle_E6, C4Data.permColors_f, C4Data.permCycle_f, d4Perm] using he 0 rfl
    · -- (true, true, false, true): rotate by 2 (d4Perm 2)!
      let D' := D.permCycle (d4Perm 2) (d4Perm_adj 2)
      refine kill_o0_b1_14 D' (by simpa [D', C4Data.permCycle_F, d4Perm] using hf2) (by simpa [D', C4Data.permCycle_F, d4Perm] using hf3)
        (by simpa [D', C4Data.permCycle_F, d4Perm] using hf0) (by simpa [D', C4Data.permCycle_F, d4Perm] using hf1)
        (by simpa [D', C4Data.permCycle_Rset, C4Data.permCycle_B6] using hex)
        (fun r hrR hrB => hm 2 rfl r (by rwa [C4Data.permCycle_Rset] at hrR) hrB)
        (fun u hu => by fin_cases u; exact absurd rfl hu; simpa [D', C4Data.permCycle_Rset, C4Data.permCycle_B6, C4Data.permCycle_E6, C4Data.permCycle_f, d4Perm] using he 3 rfl; simpa [D', C4Data.permCycle_Rset, C4Data.permCycle_B6, C4Data.permCycle_E6, C4Data.permCycle_f, d4Perm] using he 0 rfl; simpa [D', C4Data.permCycle_Rset, C4Data.permCycle_B6, C4Data.permCycle_E6, C4Data.permCycle_f, d4Perm] using he 1 rfl)
    · -- (true, true, true, false): rotate by 3 (d4Perm 3) + swap01_23!
      let D' := (D.permCycle (d4Perm 3) (d4Perm_adj 3)).permColors swap01_23
      refine kill_o0_b1_14 D' ?_ ?_ ?_ ?_ (by simpa [D', C4Data.permColors_Rset, C4Data.permCycle_Rset, C4Data.permColors_B6, C4Data.permCycle_B6] using hex) ?_ ?_
      · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, hf3]; decide
      · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, hf0]; decide
      · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, hf1]; decide
      · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, hf2]; decide
      · intro r hrR hrB; rw [C4Data.permColors_Rset, C4Data.permCycle_Rset] at hrR; rw [C4Data.permColors_B6, C4Data.permCycle_B6] at hrB; rw [C4Data.permColors_E6, C4Data.permCycle_E6]
        exact hm 3 rfl r hrR hrB
      · intro u hu; fin_cases u
        · exact absurd rfl hu
        · simpa [D', C4Data.permColors_Rset, C4Data.permCycle_Rset, C4Data.permColors_B6, C4Data.permCycle_B6, C4Data.permColors_E6, C4Data.permCycle_E6, C4Data.permColors_f, C4Data.permCycle_f, d4Perm] using he 0 rfl
        · simpa [D', C4Data.permColors_Rset, C4Data.permCycle_Rset, C4Data.permColors_B6, C4Data.permCycle_B6, C4Data.permColors_E6, C4Data.permCycle_E6, C4Data.permColors_f, C4Data.permCycle_f, d4Perm] using he 1 rfl
        · simpa [D', C4Data.permColors_Rset, C4Data.permCycle_Rset, C4Data.permColors_B6, C4Data.permCycle_B6, C4Data.permColors_E6, C4Data.permCycle_E6, C4Data.permColors_f, C4Data.permCycle_f, d4Perm] using he 2 rfl
    · exact kill_o0_b1_10 D hf0 hf1 hf2 hf3 hex (hm 0 rfl) (hm 2 rfl) (he 1 rfl) (he 3 rfl)
    · -- (true, false, true, false): rotate by 1 (d4Perm 1) + swap01_23!
      let D' := (D.permCycle (d4Perm 1) (d4Perm_adj 1)).permColors swap01_23
      refine kill_o0_b1_10 D' ?_ ?_ ?_ ?_ (by simpa [D', C4Data.permColors_Rset, C4Data.permCycle_Rset, C4Data.permColors_B6, C4Data.permCycle_B6] using hex) ?_ ?_ ?_ ?_
      · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, hf1]; decide
      · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, hf2]; decide
      · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, hf3]; decide
      · rw [C4Data.permColors_F, C4Data.permCycle_F, ← permM6_m6Of]; simp [d4Perm, hf0]; decide
      · intro r hrR hrB; rw [C4Data.permColors_Rset, C4Data.permCycle_Rset] at hrR; rw [C4Data.permColors_B6, C4Data.permCycle_B6] at hrB; rw [C4Data.permColors_E6, C4Data.permCycle_E6]
        exact hm 1 rfl r hrR hrB
      · intro r hrR hrB; rw [C4Data.permColors_Rset, C4Data.permCycle_Rset] at hrR; rw [C4Data.permColors_B6, C4Data.permCycle_B6] at hrB; rw [C4Data.permColors_E6, C4Data.permCycle_E6]
        exact hm 3 rfl r hrR hrB
      · simpa [D', C4Data.permColors_Rset, C4Data.permCycle_Rset, C4Data.permColors_B6, C4Data.permCycle_B6, C4Data.permColors_E6, C4Data.permCycle_E6, C4Data.permColors_f, C4Data.permCycle_f, d4Perm] using he 2 rfl
      · simpa [D', C4Data.permColors_Rset, C4Data.permCycle_Rset, C4Data.permColors_B6, C4Data.permCycle_B6, C4Data.permColors_E6, C4Data.permCycle_E6, C4Data.permColors_f, C4Data.permCycle_f, d4Perm] using he 0 rfl

private theorem no_c4_main (D : C4Data) : False := by
  obtain ⟨D', hmem⟩ := exists_canon13 D
  simp only [canon13, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩
  · exact kill_o0 D' h0 h1 h2 h3
  · exact kill_o1 D' h0 h1 h2 h3
  · exact kill_o2 D' h0 h1 h2 h3
  · exact kill_o3 D' h0 h1 h2 h3
  · exact kill_o4 D' h0 h1 h2 h3
  · exact kill_o5 D' h0 h1 h2 h3
  · exact kill_o6 D' h0 h1 h2 h3
  · exact kill_o7 D' h0 h1 h2 h3
  · exact kill_o8 D' h0 h1 h2 h3
  · exact kill_o9 D' h0 h1 h2 h3
  · exact kill_o10 D' h0 h1 h2 h3
  · exact kill_o11 D' h0 h1 h2 h3
  · exact kill_o12 D' h0 h1 h2 h3

end E19NoC4

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro T hT _x _y _hyx _hx _hy h8 _h12 c hc hpair N hN hmin hle6 hno3 f hinj hfB hind
  exact E19NoC4.no_c4_main ⟨T, hT, h8, c, hc, hpair, N, hN, hmin, hle6, hno3, f, hinj, hfB, hind⟩

