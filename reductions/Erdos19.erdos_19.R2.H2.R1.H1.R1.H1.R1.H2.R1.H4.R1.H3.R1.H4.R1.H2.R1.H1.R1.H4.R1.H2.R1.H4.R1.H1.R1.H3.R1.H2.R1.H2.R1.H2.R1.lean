import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
/-! Split Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2 (G3 ∧ G4) into 4 quarters of 2 blocks each. -/
open private G3 G4 B3_1 B3_2 B3_3 B3_4 B4_1 B4_2 B4_3 B4_4 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1


open private c2 b2n pow2 bit minN maxN pop3 pop5 and3 or3 diff3 or9 disj9
  maskToForb9 degW minC2Bal buW td0W tdMinW uYW mfW tblF4 b1Lim b2Lim
  UOpt UOpt.mk UOpt.u UOpt.na UOpt.uMin UOpt.uh UOpt.mt0 UOpt.pt UOpt.miss
  UOpt.pd UOpt.ru UOpt.nwHi UOpt.mtSlack UOpt.f2 UOpt.f3 UOpt.f4
  EOpt EOpt.mk EOpt.p EOpt.r EOpt.nw EOpt.ma EOpt.ba EOpt.minNa EOpt.minPd
  EOpt.minRu EOpt.minF2 EOpt.minF3 EOpt.minF4 EOpt.maxRy EOpt.maxPt EOpt.maxUh
  EOpt.maxMt EOpt.uOr EOpt.us
  buildUs buildUs.go sup3 packEOpt tryEOpt buildEOpts buildEOpts.goP
  anyRange anyRange.go soloYCnt checkC3Ex checkNy5Leaf checkULeaf
  checkELeaf checkEw checkEwTree checkPair checkPairs
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1

namespace Ny2Farkas
open SubA0Ny2Decide

private structure NyWOpt where
  dw : Nat
  p : Nat
  r : Nat
  nw : Nat
  u : Nat
  na : Nat
  uh : Nat
  pt : Nat
  pd0 : Nat
  pdA : Nat
  ru : Nat
  f2 : Nat
  f3 : Nat
  f4 : Nat
  mt0 : Nat
  mtSlack : Nat
  nwHi : Nat
  ch : Nat
  rm : Nat
  w012u3 : Nat
  c0v : Nat
  c1v : Nat
  c2v : Nat

private structure NyPt where
  kETc : Nat
  eAY : Nat
  c3Ex : Nat
  Pv : Nat
  Rv : Nat
  t4 : Nat
  c2I3 : Nat
  y5Def : Nat
  kE2Tc : Nat
  base : Nat

private inductive NyCert where
  | empty : NyCert
  | farkas (m0 m1 m2 m3 m4 mp : Int) (ws : List (Nat × Nat)) : NyCert
  | splitNeed (c1 c2 c3 : NyCert) : NyCert
  | splitW (w kind : Nat) (cT cF : NyCert) : NyCert
  | splitP (fl : Nat) (cL cG : NyCert) : NyCert

private def adjOk (forbE w v : Nat) : Bool :=
  match w, v with
  | 0, 1 | 1, 0 => !bit forbE 0
  | 0, 2 | 2, 0 => !bit forbE 1
  | 0, 3 | 3, 0 => !bit forbE 2
  | 0, 4 | 4, 0 => !bit forbE 3
  | 1, 2 | 2, 1 => !bit forbE 4
  | 1, 3 | 3, 1 => !bit forbE 5
  | 1, 4 | 4, 1 => !bit forbE 6
  | 2, 3 | 3, 2 => !bit forbE 7
  | 2, 4 | 4, 2 => !bit forbE 8
  | _, _ => false

private def degMax (forbE w : Nat) : Nat :=
  b2n (adjOk forbE w 0) + b2n (adjOk forbE w 1) + b2n (adjOk forbE w 2) + b2n (adjOk forbE w 3) + b2n (adjOk forbE w 4)

private def mkWOpt (csz3 w dw ex0 ex1 : Nat) (o : EOpt) (u : UOpt) : Option NyWOpt :=
  let fm := (if ex0 == 0 then 1 else 0) + (if ex1 == 0 then 2 else 0) + (if csz3 == 1 then 4 else 0)
  let fa := pop3 (and3 (UOpt.miss u) fm)
  let na := maxN (UOpt.na u) ((EOpt.ba o) + (EOpt.p o) + fa)
  if Nat.blt (EOpt.ma o) na then none else
  let pdA := (EOpt.r o) + na + (EOpt.nw o) + (EOpt.p o)
  let ch := if (EOpt.p o) == 0 then minN (UOpt.nwHi u) ((11 + (EOpt.ba o) + fa) - (2 * (UOpt.uMin u) + (EOpt.r o))) else 0
  let rm := (EOpt.ma o) - (EOpt.ba o) - (EOpt.p o)
  let w012u3 := if Nat.blt w 3 && bit (UOpt.u u) 2 then minN 1 rm else 0
  let nv := if Nat.blt 0 (EOpt.p o) then (EOpt.nw o) + (if (EOpt.r o) == 5 then (EOpt.p o) else 0) else 0
  let c0v := if !bit (UOpt.u u) 0 then nv else 0
  let c1v := if !bit (UOpt.u u) 1 then nv else 0
  let c2v := if !bit (UOpt.u u) 2 then nv else 0
  some ⟨dw, (EOpt.p o), (EOpt.r o), (EOpt.nw o), (UOpt.u u), na, (UOpt.uh u), (UOpt.pt u), (UOpt.pd u), pdA, (UOpt.ru u), (UOpt.f2 u), (UOpt.f3 u), (UOpt.f4 u),
        (UOpt.mt0 u), (UOpt.mtSlack u), (UOpt.nwHi u), ch, rm, w012u3, c0v, c1v, c2v⟩

private def foldRange {α : Type} (f : Nat → α → α) : Nat → Nat → α → α
  | 0, _, acc => acc
  | n + 1, cur, acc => foldRange f n (cur + 1) (f cur acc)

private def rangeFold {α : Type} (lo hi : Nat) (acc : α) (f : Nat → α → α) : α :=
  if Nat.blt hi lo then acc else foldRange f (hi - lo + 1) lo acc

private def rangeAllGo (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, cur => if f cur then rangeAllGo f n (cur + 1) else false

private def rangeAll (lo hi : Nat) (f : Nat → Bool) : Bool :=
  if Nat.blt hi lo then true else rangeAllGo f (hi - lo + 1) lo

private def rangeAnyGo (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, cur => if f cur then true else rangeAnyGo f n (cur + 1)

private def rangeAny (lo hi : Nat) (f : Nat → Bool) : Bool :=
  if Nat.blt hi lo then false else rangeAnyGo f (hi - lo + 1) lo

private def filterMapAcc {α β : Type} (f : α → Option β) : List α → List β → List β
  | [], acc => acc
  | x :: xs, acc => match f x with
    | none => filterMapAcc f xs acc
    | some y => filterMapAcc f xs (y :: acc)

private def buildWOptsFast (m1 m2 csz3 w forbE ex0 ex1 : Nat) : List NyWOpt :=
  rangeFold 0 (degMax forbE w) [] fun dw acc =>
    (buildEOpts w csz3 dw (buW m1 m2 w) (td0W m1 m2 w) (tdMinW m1 m2 csz3 w) (uYW m1 m2 w)).foldl
      (fun acc2 o => filterMapAcc (mkWOpt csz3 w dw ex0 ex1 o) (EOpt.us o) acc2) acc

private def cnOf (n0 : Nat) (o : NyWOpt) : Nat :=
  if o.u == 7 then minN n0 o.nwHi else 0

private def ctOf (nY5 kE0 kE1 kE2 : Nat) (o : NyWOpt) : Nat :=
  if o.u == 7 then minN nY5 o.nwHi
  else if o.u == 6 then minN kE0 o.nwHi
  else if o.u == 5 then minN kE1 o.nwHi
  else if o.u == 3 then minN kE2 o.nwHi else 0

private def rNa34 (w : Nat) (o : NyWOpt) : Nat :=
  if Nat.ble 3 w then o.r + o.na else 0

private def wCoeff (forbE csz3 nY5 kE0 kE1 kE2 rid w : Nat) (o : NyWOpt) : Int :=
  if Nat.ble 14 rid && Nat.ble rid 38 then
    let q := (rid - 14) / 5; let v := (rid - 14) % 5
    if q != v && adjOk forbE q v then
      if w == q then Int.ofNat o.dw else if w == v then -Int.ofNat o.dw else 0
    else 0
  else if Nat.ble 42 rid && Nat.ble rid 56 then
    let j := (rid - 42) / 5; let q := (rid - 42) % 5
    if w == q then (if !bit o.u j then Int.ofNat o.dw else 0)
    else if adjOk forbE q w && bit o.u j then -1 else 0
  else if Nat.ble 124 rid && Nat.ble rid 133 then
    let p := match rid - 124 with
      | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (1, 2)
      | 5 => (1, 3) | 6 => (1, 4) | 7 => (2, 3) | 8 => (2, 4) | _ => (3, 4)
    if w == p.1 || w == p.2 then Int.ofNat o.dw else -Int.ofNat o.dw
  else
  let n0 := nY5 - (kE0 + kE1 + kE2)
  let needP := 5 - nY5
  match rid with
  | 0 => Int.ofNat o.p
  | 1 => -Int.ofNat o.p
  | 2 => Int.ofNat o.pd0
  | 3 => Int.ofNat o.ru
  | 4 => Int.ofNat o.f2
  | 5 => Int.ofNat o.f3
  | 6 => Int.ofNat o.f4
  | 7 => if csz3 == 1 then Int.ofNat (rNa34 w o) else 0
  | 8 => if Nat.ble 3 w then Int.ofNat o.dw else -Int.ofNat o.dw
  | 9 => if w == 0 then Int.ofNat o.dw else if adjOk forbE 0 w && Nat.ble 1 o.dw then -1 else 0
  | 10 => if w == 1 then Int.ofNat o.dw else if adjOk forbE 1 w && Nat.ble 1 o.dw then -1 else 0
  | 11 => if w == 2 then Int.ofNat o.dw else if adjOk forbE 2 w && Nat.ble 1 o.dw then -1 else 0
  | 12 => if w == 3 then Int.ofNat o.dw else if adjOk forbE 3 w && Nat.ble 1 o.dw then -1 else 0
  | 13 => if w == 4 then Int.ofNat o.dw else if adjOk forbE 4 w && Nat.ble 1 o.dw then -1 else 0
  | 39 => if bit o.u 0 then -Int.ofNat o.dw else Int.ofNat o.dw
  | 40 => if bit o.u 1 then -Int.ofNat o.dw else Int.ofNat o.dw
  | 41 => if bit o.u 2 then -Int.ofNat o.dw else Int.ofNat o.dw
  | 57 => if Nat.ble o.uh 3 then Int.ofNat o.dw else if Nat.ble 4 o.uh then -Int.ofNat o.dw else 0
  | 58 => if Nat.ble o.pt 6 then Int.ofNat o.dw else if Nat.ble 8 o.pt then -Int.ofNat o.dw else 0
  | 61 => if w == 0 then Int.ofNat o.c0v else 0
  | 62 => if w == 1 then Int.ofNat o.c0v else 0
  | 63 => if w == 2 then Int.ofNat o.c0v else 0
  | 64 => if w == 3 then Int.ofNat o.c0v else 0
  | 65 => if w == 4 then Int.ofNat o.c0v else 0
  | 68 => if w == 0 then Int.ofNat o.c1v else 0
  | 69 => if w == 1 then Int.ofNat o.c1v else 0
  | 70 => if w == 2 then Int.ofNat o.c1v else 0
  | 71 => if w == 3 then Int.ofNat o.c1v else 0
  | 72 => if w == 4 then Int.ofNat o.c1v else 0
  | 75 => if w == 0 then Int.ofNat o.c2v else 0
  | 76 => if w == 1 then Int.ofNat o.c2v else 0
  | 77 => if w == 2 then Int.ofNat o.c2v else 0
  | 78 => if w == 3 then Int.ofNat o.c2v else 0
  | 79 => if w == 4 then Int.ofNat o.c2v else 0
  | 80 => if o.p == 0 then -Int.ofNat (ctOf nY5 kE0 kE1 kE2 o) else 0
  | 81 => if csz3 == 1 then (if Nat.blt w 3 && o.p == 0 then -Int.ofNat (ctOf nY5 kE0 kE1 kE2 o) else 0) + Int.ofNat (rNa34 w o) else 0
  | 82 => if Nat.blt 0 o.p then -Int.ofNat (cnOf n0 o) else 0
  | 83 => -Int.ofNat (cnOf n0 o)
  | 84 => if csz3 == 1 then (if Nat.blt 0 o.p || Nat.blt w 3 then -Int.ofNat (cnOf n0 o) else 0) + Int.ofNat (rNa34 w o) else 0
  | 87 => if Nat.blt 0 o.p then -Int.ofNat (ctOf nY5 kE0 kE1 kE2 o) else 0
  | 89 => if Nat.blt 0 needP && Nat.blt 0 o.p then -Int.ofNat (maxN nY5 o.p) else 0
  | 95 => Int.ofNat o.ru
  | 96 => if o.p == 0 then -Int.ofNat (minN (ctOf nY5 kE0 kE1 kE2 o) o.ch) else 0
  | 97 => if csz3 == 1 then (if Nat.blt w 3 && o.p == 0 then -Int.ofNat (minN (ctOf nY5 kE0 kE1 kE2 o) o.ch) else 0) + Int.ofNat (rNa34 w o) else 0
  | 98 => -Int.ofNat o.mtSlack
  | 102 => -Int.ofNat o.rm
  | 103 => if csz3 == 1 then -Int.ofNat o.w012u3 else 0
  | 104 => Int.ofNat o.p
  | 107 => Int.ofNat o.pdA - Int.ofNat o.p
  | 108 => Int.ofNat o.nw - Int.ofNat o.p
  | 110 => Int.ofNat o.pdA - Int.ofNat o.p
  | 111 => Int.ofNat o.ru
  | 113 => Int.ofNat o.p - Int.ofNat o.mt0
  | _ => 0

private def ptCoeff (csz3 nY5 kE0 kE1 kE2 rid : Nat) (pt : NyPt) : Int :=
  if (Nat.ble 8 rid && Nat.ble rid 58) || Nat.ble 124 rid then 0 else
  let kE := kE0 + kE1 + kE2; let needP := 5 - nY5
  match rid with
  | 0 => -Int.ofNat pt.Pv
  | 1 => Int.ofNat pt.Pv
  | 89 => if Nat.blt 0 needP then Int.ofNat (needP * pt.kETc) else 0
  | 99 => if csz3 == 1 then Int.ofNat (kE0 + kE1 - pt.kETc) else Int.ofNat (kE - pt.kETc)
  | 104 => Int.ofNat (2 * pt.eAY)
  | 105 => Int.ofNat (3 * pt.base)
  | 106 => Int.ofNat pt.base
  | 108 => Int.ofNat pt.kE2Tc - Int.ofNat (2 * pt.eAY)
  | 112 => Int.ofNat (pt.Rv + pt.c3Ex)
  | 113 => Int.ofNat (3 * pt.Rv + 2 * pt.eAY)
  | 114 => Int.ofNat (pt.t4 + pt.eAY + pt.c2I3)
  | 115 => Int.ofNat pt.y5Def
  | 119 => Int.ofNat pt.base
  | 123 => Int.ofNat pt.base
  | _ => 0

private def scCoeff (csz3 ex0 ex1 nY5 rid j : Nat) : Int :=
  if (Nat.ble 8 rid && Nat.ble rid 58) || Nat.ble 124 rid then 0 else
  let needP := 5 - nY5
  match rid with
  | 59 => if j == 5 then -1 else 0
  | 60 => if j == 5 then 1 else 0
  | 61 | 62 | 63 | 64 | 65 => if j == 5 then -1 else 0
  | 66 => if j == 6 then -1 else 0
  | 67 => if j == 6 then 1 else 0
  | 68 | 69 | 70 | 71 | 72 => if j == 6 then -1 else 0
  | 73 => if j == 7 then -1 else 0
  | 74 => if j == 7 then 1 else 0
  | 75 | 76 | 77 | 78 | 79 => if j == 7 then -1 else 0
  | 80 => if j == 0 then 1 else 0
  | 81 => if j == 0 then (if csz3 == 1 then 1 else 0) else 0
  | 82 => if j == 0 || j == 1 then -1 else 0
  | 83 => if j == 1 then -1 else 0
  | 84 => if j == 1 then (if csz3 == 1 then -1 else 0) else 0
  | 85 => if j == 1 then 1 else 0
  | 86 => if j == 1 then 1 else if j == 2 then -1 else 0
  | 87 => if j == 0 || j == 2 then -1 else 0
  | 88 => if j == 2 then 1 else if j == 3 then -1 else 0
  | 89 => if j == 0 || j == 3 then (if Nat.blt 0 needP then -1 else 0) else 0
  | 90 => if j == 3 then 1 else 0
  | 91 => if j == 5 || j == 6 || j == 7 then 1 else if j == 4 then -1 else 0
  | 92 => if j == 1 then 3 else if j == 4 then -2 else 0
  | 93 => if j == 2 then 2 else if j == 4 then -3 else 0
  | 94 => if j == 4 then 1 else 0
  | 95 => if j == 0 || j == 3 then 2 else if j == 4 then 1 else 0
  | 96 => if j == 0 then 1 else if j == 8 then -1 else 0
  | 97 => if j == 0 then (if csz3 == 1 then 1 else 0) else if j == 8 then (if csz3 == 1 then -1 else 0) else 0
  | 98 => if j == 0 then 1 else if j == 9 then -1 else 0
  | 99 => if j == 7 then (if csz3 == 1 then 1 else 0) else if j == 13 then -1 else 0
  | 100 => if j == 5 then (if ex0 == 0 then 1 else 0) else if j == 7 then (if ex0 == 0 && csz3 == 1 then 1 else 0) else if j == 13 then (if ex0 == 0 then -1 else 0) else 0
  | 101 => if j == 6 then (if ex1 == 0 then 1 else 0) else if j == 7 then (if ex1 == 0 && csz3 == 1 then 1 else 0) else if j == 13 then (if ex1 == 0 then -1 else 0) else 0
  | 102 => if j == 13 then 1 else if j == 12 then -2 else 0
  | 103 => if j == 7 then (if csz3 == 1 then 1 else 0) else if j == 12 then (if csz3 == 1 then -2 else 0) else 0
  | 104 => if j == 13 then 1 else if j == 10 then -1 else 0
  | 105 => if j == 2 then 5 else if j == 10 then -3 else 0
  | 106 => if j == 1 then 3 else if j == 10 then -1 else 0
  | 107 => if j == 0 || j == 3 then 2 else if j == 8 || j == 10 then 1 else 0
  | 108 => if j == 0 || j == 4 then 1 else if j == 2 then 2 else 0
  | 109 => if j == 11 then 1 else 0
  | 110 => if j == 11 then 6 else if j == 0 || j == 3 then 2 else if j == 8 || j == 10 then 1 else 0
  | 111 => if j == 11 then 3 else if j == 0 || j == 3 then 2 else if j == 4 then 1 else 0
  | 112 => if j == 11 then -1 else 0
  | 113 => if j == 9 then 1 else 0
  | 114 => if j == 12 || j == 3 then 1 else 0
  | 115 => if j == 3 || j == 4 then 1 else 0
  | 116 => if j == 1 then 1 else 0
  | 117 => if j == 1 then -1 else 0
  | 118 => if j == 4 then -1 else 0
  | 119 => if j == 1 then 1 else if j == 10 then -1 else 0
  | 120 => if j == 2 then 1 else 0
  | 121 => if j == 2 then -1 else 0
  | 122 => if j == 4 then -1 else 0
  | 123 => if j == 2 then 1 else if j == 10 then -1 else 0
  | _ => 0

private def rowRhs (m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid : Nat) : Int :=
  if Nat.ble 14 rid && Nat.ble rid 38 then
    let q := (rid - 14) / 5; let v := (rid - 14) % 5
    if q != v && adjOk forbE q v then Int.ofNat (degMax forbE q - 1) else 0
  else if Nat.ble 42 rid && Nat.ble rid 56 then 0
  else if Nat.ble 124 rid && Nat.ble rid 133 then
    let p := match rid - 124 with
      | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (1, 2)
      | 5 => (1, 3) | 6 => (1, 4) | 7 => (2, 3) | 8 => (2, 4) | _ => (3, 4)
    if adjOk forbE p.1 p.2 then 2 else 0
  else
  let t1m := 3 - pop5 m1; let t2m := 3 - pop5 m2; let c2B := c2 t1m + c2 t2m
  let yRem := 6 - nY5; let kE := kE0 + kE1 + kE2; let n0 := nY5 - kE
  let needP := 5 - nY5; let tdU3Yrem := (t1m - kE0) + (t2m - kE1)
  match rid with
  | 2 => 55
  | 3 => Int.ofNat (60 - t1m - t2m)
  | 4 => Int.ofNat (69 - 2 * (t1m + t2m))
  | 5 => Int.ofNat (b1Lim csz3 c2B)
  | 6 => Int.ofNat (b2Lim csz3 c2B)
  | 7 => if csz3 == 1 then 6 else 0
  | 59 => -Int.ofNat t1m
  | 60 => Int.ofNat (kE0 + yRem)
  | 66 => -Int.ofNat t2m
  | 67 => Int.ofNat (kE1 + yRem)
  | 73 => -Int.ofNat kE2
  | 74 => Int.ofNat (kE2 + yRem)
  | 81 => if csz3 == 1 then 6 else 0
  | 82 => -Int.ofNat (4 * n0)
  | 83 => -Int.ofNat (4 * n0)
  | 84 => if csz3 == 1 then 6 - Int.ofNat (4 * n0) else 0
  | 85 => Int.ofNat (minN n0 2 * yRem)
  | 87 => -Int.ofNat (4 * nY5)
  | 89 => if Nat.blt 0 needP then -Int.ofNat (4 * nY5) else 0
  | 90 => Int.ofNat (minN nY5 3 * yRem)
  | 92 => -Int.ofNat (2 * kE)
  | 93 => -Int.ofNat (3 * kE)
  | 94 => Int.ofNat (kE + 3 * yRem)
  | 95 => 60
  | 97 => if csz3 == 1 then 6 else 0
  | 100 => if ex0 == 0 then Int.ofNat (t1m + 1) else 0
  | 101 => if ex1 == 0 then Int.ofNat (t2m + 1) else 0
  | 107 => 57
  | 108 => 12 - Int.ofNat t1m - Int.ofNat t2m
  | 109 => 13
  | 110 => 111
  | 111 => 87
  | 112 => -Int.ofNat (3 + ex0 + ex1)
  | 113 => 24
  | 114 => 15 - Int.ofNat c2B
  | 115 => Int.ofNat (6 * yRem + kE) - Int.ofNat tdU3Yrem
  | 117 => -1
  | 118 => -Int.ofNat (kE + 3)
  | 119 => -4
  | 121 => -1
  | 122 => -Int.ofNat (kE + 2)
  | 123 => -2
  | _ => 0

private def rowAllowed (needMode rid : Nat) : Bool :=
  if Nat.ble rid 115 || (Nat.ble 124 rid && Nat.ble rid 133) then true
  else match needMode with
  | 1 => rid == 117 || rid == 118 || rid == 119
  | 2 => rid == 116 || rid == 120
  | 3 => rid == 116 || rid == 121 || rid == 122 || rid == 123
  | _ => false

private def intPN : Int → Nat × Nat
  | .ofNat n => (n, 0)
  | .negSucc n => (0, n + 1)

private structure PtLin where
  pvP : Nat := 0
  pvN : Nat := 0
  kETcP : Nat := 0
  kSubP : Nat := 0
  eAYP : Nat := 0
  eAYN : Nat := 0
  baseP : Nat := 0
  kE2TcP : Nat := 0
  rvP : Nat := 0
  c3ExP : Nat := 0
  t4c2P : Nat := 0
  y5DefP : Nat := 0

private def addPtRow (nY5 rid wt : Nat) (L : PtLin) : PtLin :=
  match rid with
  | 0 => { L with pvN := L.pvN + wt }
  | 1 => { L with pvP := L.pvP + wt }
  | 89 => let needP := 5 - nY5; if Nat.blt 0 needP then { L with kETcP := L.kETcP + wt * needP } else L
  | 99 => { L with kSubP := L.kSubP + wt }
  | 104 => { L with eAYP := L.eAYP + 2 * wt }
  | 105 => { L with baseP := L.baseP + 3 * wt }
  | 106 | 119 | 123 => { L with baseP := L.baseP + wt }
  | 108 => { L with kE2TcP := L.kE2TcP + wt, eAYN := L.eAYN + 2 * wt }
  | 112 => { L with rvP := L.rvP + wt, c3ExP := L.c3ExP + wt }
  | 113 => { L with rvP := L.rvP + 3 * wt, eAYP := L.eAYP + 2 * wt }
  | 114 => { L with t4c2P := L.t4c2P + wt, eAYP := L.eAYP + wt }
  | 115 => { L with y5DefP := L.y5DefP + wt }
  | _ => L

private structure WLin where
  pP : Nat := 0
  pN : Nat := 0
  pd0P : Nat := 0
  ruP : Nat := 0
  f2P : Nat := 0
  f3P : Nat := 0
  f4P : Nat := 0
  rNaP : Nat := 0
  dwP : Nat := 0
  dwN : Nat := 0
  dw1N : Nat := 0
  u0TN : Nat := 0
  u0FP : Nat := 0
  u0T1N : Nat := 0
  u1TN : Nat := 0
  u1FP : Nat := 0
  u1T1N : Nat := 0
  u2TN : Nat := 0
  u2FP : Nat := 0
  u2T1N : Nat := 0
  uh3P : Nat := 0
  uh4N : Nat := 0
  pt6P : Nat := 0
  pt8N : Nat := 0
  c0vP : Nat := 0
  c1vP : Nat := 0
  c2vP : Nat := 0
  ct0N : Nat := 0
  ctPosN : Nat := 0
  cnPosN : Nat := 0
  cnAllN : Nat := 0
  maxPN : Nat := 0
  minChN : Nat := 0
  mtSlackN : Nat := 0
  rmN : Nat := 0
  w012u3N : Nat := 0
  pdAP : Nat := 0
  nwP : Nat := 0
  mt0N : Nat := 0

private def addWRow (forbE csz3 nY5 w rid wt : Nat) (L : WLin) : WLin :=
  if Nat.ble 14 rid && Nat.ble rid 38 then
    let q := (rid - 14) / 5; let v := (rid - 14) % 5
    if q != v && adjOk forbE q v then
      if w == q then { L with dwP := L.dwP + wt }
      else if w == v then { L with dwN := L.dwN + wt } else L
    else L
  else if Nat.ble 42 rid && Nat.ble rid 56 then
    let j := (rid - 42) / 5; let q := (rid - 42) % 5
    if w == q then
      if j == 0 then { L with u0FP := L.u0FP + wt }
      else if j == 1 then { L with u1FP := L.u1FP + wt }
      else { L with u2FP := L.u2FP + wt }
    else if adjOk forbE q w then
      if j == 0 then { L with u0T1N := L.u0T1N + wt }
      else if j == 1 then { L with u1T1N := L.u1T1N + wt }
      else { L with u2T1N := L.u2T1N + wt }
    else L
  else if Nat.ble 124 rid && Nat.ble rid 133 then
    let p := match rid - 124 with
      | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (1, 2)
      | 5 => (1, 3) | 6 => (1, 4) | 7 => (2, 3) | 8 => (2, 4) | _ => (3, 4)
    if w == p.1 || w == p.2 then { L with dwP := L.dwP + wt } else { L with dwN := L.dwN + wt }
  else
  match rid with
  | 0 => { L with pP := L.pP + wt }
  | 1 => { L with pN := L.pN + wt }
  | 2 => { L with pd0P := L.pd0P + wt }
  | 3 | 95 | 111 => { L with ruP := L.ruP + wt }
  | 4 => { L with f2P := L.f2P + wt }
  | 5 => { L with f3P := L.f3P + wt }
  | 6 => { L with f4P := L.f4P + wt }
  | 7 => if csz3 == 1 && Nat.ble 3 w then { L with rNaP := L.rNaP + wt } else L
  | 8 => if Nat.ble 3 w then { L with dwP := L.dwP + wt } else { L with dwN := L.dwN + wt }
  | 9 => if w == 0 then { L with dwP := L.dwP + wt } else if adjOk forbE 0 w then { L with dw1N := L.dw1N + wt } else L
  | 10 => if w == 1 then { L with dwP := L.dwP + wt } else if adjOk forbE 1 w then { L with dw1N := L.dw1N + wt } else L
  | 11 => if w == 2 then { L with dwP := L.dwP + wt } else if adjOk forbE 2 w then { L with dw1N := L.dw1N + wt } else L
  | 12 => if w == 3 then { L with dwP := L.dwP + wt } else if adjOk forbE 3 w then { L with dw1N := L.dw1N + wt } else L
  | 13 => if w == 4 then { L with dwP := L.dwP + wt } else if adjOk forbE 4 w then { L with dw1N := L.dw1N + wt } else L
  | 39 => { L with u0TN := L.u0TN + wt, u0FP := L.u0FP + wt }
  | 40 => { L with u1TN := L.u1TN + wt, u1FP := L.u1FP + wt }
  | 41 => { L with u2TN := L.u2TN + wt, u2FP := L.u2FP + wt }
  | 57 => { L with uh3P := L.uh3P + wt, uh4N := L.uh4N + wt }
  | 58 => { L with pt6P := L.pt6P + wt, pt8N := L.pt8N + wt }
  | 61 => if w == 0 then { L with c0vP := L.c0vP + wt } else L
  | 62 => if w == 1 then { L with c0vP := L.c0vP + wt } else L
  | 63 => if w == 2 then { L with c0vP := L.c0vP + wt } else L
  | 64 => if w == 3 then { L with c0vP := L.c0vP + wt } else L
  | 65 => if w == 4 then { L with c0vP := L.c0vP + wt } else L
  | 68 => if w == 0 then { L with c1vP := L.c1vP + wt } else L
  | 69 => if w == 1 then { L with c1vP := L.c1vP + wt } else L
  | 70 => if w == 2 then { L with c1vP := L.c1vP + wt } else L
  | 71 => if w == 3 then { L with c1vP := L.c1vP + wt } else L
  | 72 => if w == 4 then { L with c1vP := L.c1vP + wt } else L
  | 75 => if w == 0 then { L with c2vP := L.c2vP + wt } else L
  | 76 => if w == 1 then { L with c2vP := L.c2vP + wt } else L
  | 77 => if w == 2 then { L with c2vP := L.c2vP + wt } else L
  | 78 => if w == 3 then { L with c2vP := L.c2vP + wt } else L
  | 79 => if w == 4 then { L with c2vP := L.c2vP + wt } else L
  | 80 => { L with ct0N := L.ct0N + wt }
  | 81 => if csz3 == 1 then
      if Nat.blt w 3 then { L with ct0N := L.ct0N + wt } else { L with rNaP := L.rNaP + wt }
    else L
  | 82 => { L with cnPosN := L.cnPosN + wt }
  | 83 => { L with cnAllN := L.cnAllN + wt }
  | 84 => if csz3 == 1 then
      if Nat.blt w 3 then { L with cnAllN := L.cnAllN + wt }
      else { L with cnPosN := L.cnPosN + wt, rNaP := L.rNaP + wt }
    else L
  | 87 => { L with ctPosN := L.ctPosN + wt }
  | 89 => if Nat.blt 0 (5 - nY5) then { L with maxPN := L.maxPN + wt } else L
  | 96 => { L with minChN := L.minChN + wt }
  | 97 => if csz3 == 1 then
      if Nat.blt w 3 then { L with minChN := L.minChN + wt } else { L with rNaP := L.rNaP + wt }
    else L
  | 98 => { L with mtSlackN := L.mtSlackN + wt }
  | 102 => { L with rmN := L.rmN + wt }
  | 103 => if csz3 == 1 then { L with w012u3N := L.w012u3N + wt } else L
  | 104 => { L with pP := L.pP + wt }
  | 107 | 110 => { L with pdAP := L.pdAP + wt, pN := L.pN + wt }
  | 108 => { L with nwP := L.nwP + wt, pN := L.pN + wt }
  | 113 => { L with pP := L.pP + wt, mt0N := L.mt0N + wt }
  | _ => L

private structure ScAcc where
  p0 : Nat := 0
  n0 : Nat := 0
  p1 : Nat := 0
  n1 : Nat := 0
  p2 : Nat := 0
  n2 : Nat := 0
  p3 : Nat := 0
  n3 : Nat := 0
  p4 : Nat := 0
  n4 : Nat := 0
  p5 : Nat := 0
  n5 : Nat := 0
  p6 : Nat := 0
  n6 : Nat := 0
  p7 : Nat := 0
  n7 : Nat := 0
  p8 : Nat := 0
  n8 : Nat := 0
  p9 : Nat := 0
  n9 : Nat := 0
  p10 : Nat := 0
  n10 : Nat := 0
  p11 : Nat := 0
  n11 : Nat := 0
  p12 : Nat := 0
  n12 : Nat := 0
  p13 : Nat := 0
  n13 : Nat := 0

private def addScRow (csz3 ex0 ex1 nY5 rid wt : Nat) (s : ScAcc) : ScAcc :=
  match rid with
  | 59 | 61 | 62 | 63 | 64 | 65 => { s with n5 := s.n5 + wt }
  | 60 => { s with p5 := s.p5 + wt }
  | 66 | 68 | 69 | 70 | 71 | 72 => { s with n6 := s.n6 + wt }
  | 67 => { s with p6 := s.p6 + wt }
  | 73 | 75 | 76 | 77 | 78 | 79 => { s with n7 := s.n7 + wt }
  | 74 => { s with p7 := s.p7 + wt }
  | 80 => { s with p0 := s.p0 + wt }
  | 81 => if csz3 == 1 then { s with p0 := s.p0 + wt } else s
  | 82 => { s with n0 := s.n0 + wt, n1 := s.n1 + wt }
  | 83 => { s with n1 := s.n1 + wt }
  | 84 => if csz3 == 1 then { s with n1 := s.n1 + wt } else s
  | 85 => { s with p1 := s.p1 + wt }
  | 86 => { s with p1 := s.p1 + wt, n2 := s.n2 + wt }
  | 87 => { s with n0 := s.n0 + wt, n2 := s.n2 + wt }
  | 88 => { s with p2 := s.p2 + wt, n3 := s.n3 + wt }
  | 89 => if Nat.blt 0 (5 - nY5) then { s with n0 := s.n0 + wt, n3 := s.n3 + wt } else s
  | 90 => { s with p3 := s.p3 + wt }
  | 91 => { s with p5 := s.p5 + wt, p6 := s.p6 + wt, p7 := s.p7 + wt, n4 := s.n4 + wt }
  | 92 => { s with p1 := s.p1 + 3 * wt, n4 := s.n4 + 2 * wt }
  | 93 => { s with p2 := s.p2 + 2 * wt, n4 := s.n4 + 3 * wt }
  | 94 => { s with p4 := s.p4 + wt }
  | 95 => { s with p0 := s.p0 + 2 * wt, p3 := s.p3 + 2 * wt, p4 := s.p4 + wt }
  | 96 => { s with p0 := s.p0 + wt, n8 := s.n8 + wt }
  | 97 => if csz3 == 1 then { s with p0 := s.p0 + wt, n8 := s.n8 + wt } else s
  | 98 => { s with p0 := s.p0 + wt, n9 := s.n9 + wt }
  | 99 => if csz3 == 1 then { s with p7 := s.p7 + wt, n13 := s.n13 + wt } else { s with n13 := s.n13 + wt }
  | 100 => if ex0 == 0 then
      if csz3 == 1 then { s with p5 := s.p5 + wt, p7 := s.p7 + wt, n13 := s.n13 + wt }
      else { s with p5 := s.p5 + wt, n13 := s.n13 + wt }
    else s
  | 101 => if ex1 == 0 then
      if csz3 == 1 then { s with p6 := s.p6 + wt, p7 := s.p7 + wt, n13 := s.n13 + wt }
      else { s with p6 := s.p6 + wt, n13 := s.n13 + wt }
    else s
  | 102 => { s with p13 := s.p13 + wt, n12 := s.n12 + 2 * wt }
  | 103 => if csz3 == 1 then { s with p7 := s.p7 + wt, n12 := s.n12 + 2 * wt } else s
  | 104 => { s with p13 := s.p13 + wt, n10 := s.n10 + wt }
  | 105 => { s with p2 := s.p2 + 5 * wt, n10 := s.n10 + 3 * wt }
  | 106 => { s with p1 := s.p1 + 3 * wt, n10 := s.n10 + wt }
  | 107 => { s with p0 := s.p0 + 2 * wt, p3 := s.p3 + 2 * wt, p8 := s.p8 + wt, p10 := s.p10 + wt }
  | 108 => { s with p0 := s.p0 + wt, p2 := s.p2 + 2 * wt, p4 := s.p4 + wt }
  | 109 => { s with p11 := s.p11 + wt }
  | 110 => { s with p11 := s.p11 + 6 * wt, p0 := s.p0 + 2 * wt, p3 := s.p3 + 2 * wt, p8 := s.p8 + wt, p10 := s.p10 + wt }
  | 111 => { s with p11 := s.p11 + 3 * wt, p0 := s.p0 + 2 * wt, p3 := s.p3 + 2 * wt, p4 := s.p4 + wt }
  | 112 => { s with n11 := s.n11 + wt }
  | 113 => { s with p9 := s.p9 + wt }
  | 114 => { s with p12 := s.p12 + wt, p3 := s.p3 + wt }
  | 115 => { s with p3 := s.p3 + wt, p4 := s.p4 + wt }
  | 116 => { s with p1 := s.p1 + wt }
  | 117 => { s with n1 := s.n1 + wt }
  | 118 | 122 => { s with n4 := s.n4 + wt }
  | 119 => { s with p1 := s.p1 + wt, n10 := s.n10 + wt }
  | 120 => { s with p2 := s.p2 + wt }
  | 121 => { s with n2 := s.n2 + wt }
  | 123 => { s with p2 := s.p2 + wt, n10 := s.n10 + wt }
  | _ => s

private def scAccOk (s : ScAcc) : Bool :=
  Nat.ble s.n0 s.p0 && Nat.ble s.n1 s.p1 && Nat.ble s.n2 s.p2 && Nat.ble s.n3 s.p3 &&
  Nat.ble s.n4 s.p4 && Nat.ble s.n5 s.p5 && Nat.ble s.n6 s.p6 && Nat.ble s.n7 s.p7 &&
  Nat.ble s.n8 s.p8 && Nat.ble s.n9 s.p9 && Nat.ble s.n10 s.p10 && Nat.ble s.n11 s.p11 &&
  Nat.ble s.n12 s.p12 && Nat.ble s.n13 s.p13

private def addRhsRow (m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid wt : Nat) (acc : Nat × Nat) : Nat × Nat :=
  let (rp, rn) := acc
  if Nat.ble 14 rid && Nat.ble rid 38 then
    let q := (rid - 14) / 5; let v := (rid - 14) % 5
    if q != v && adjOk forbE q v then (rp + (degMax forbE q - 1) * wt, rn) else acc
  else if Nat.ble 42 rid && Nat.ble rid 56 then acc
  else if Nat.ble 124 rid && Nat.ble rid 133 then
    let p := match rid - 124 with
      | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (1, 2)
      | 5 => (1, 3) | 6 => (1, 4) | 7 => (2, 3) | 8 => (2, 4) | _ => (3, 4)
    if adjOk forbE p.1 p.2 then (rp + 2 * wt, rn) else acc
  else
  let t1m := 3 - pop5 m1; let t2m := 3 - pop5 m2; let c2B := c2 t1m + c2 t2m
  let yRem := 6 - nY5; let kE := kE0 + kE1 + kE2; let n0 := nY5 - kE
  match rid with
  | 2 => (rp + 55 * wt, rn)
  | 3 => (rp + (60 - t1m - t2m) * wt, rn)
  | 4 => (rp + (69 - 2 * (t1m + t2m)) * wt, rn)
  | 5 => (rp + b1Lim csz3 c2B * wt, rn)
  | 6 => (rp + b2Lim csz3 c2B * wt, rn)
  | 7 | 81 | 97 => if csz3 == 1 then (rp + 6 * wt, rn) else acc
  | 59 => (rp, rn + t1m * wt)
  | 60 => (rp + (kE0 + yRem) * wt, rn)
  | 66 => (rp, rn + t2m * wt)
  | 67 => (rp + (kE1 + yRem) * wt, rn)
  | 73 => (rp, rn + kE2 * wt)
  | 74 => (rp + (kE2 + yRem) * wt, rn)
  | 82 | 83 => (rp, rn + 4 * n0 * wt)
  | 84 => if csz3 == 1 then (rp + 6 * wt, rn + 4 * n0 * wt) else acc
  | 85 => (rp + minN n0 2 * yRem * wt, rn)
  | 87 => (rp, rn + 4 * nY5 * wt)
  | 89 => if Nat.blt 0 (5 - nY5) then (rp, rn + 4 * nY5 * wt) else acc
  | 90 => (rp + minN nY5 3 * yRem * wt, rn)
  | 92 => (rp, rn + 2 * kE * wt)
  | 93 => (rp, rn + 3 * kE * wt)
  | 94 => (rp + (kE + 3 * yRem) * wt, rn)
  | 95 => (rp + 60 * wt, rn)
  | 100 => if ex0 == 0 then (rp + (t1m + 1) * wt, rn) else acc
  | 101 => if ex1 == 0 then (rp + (t2m + 1) * wt, rn) else acc
  | 107 => (rp + 57 * wt, rn)
  | 108 => (rp + 12 * wt, rn + (t1m + t2m) * wt)
  | 109 => (rp + 13 * wt, rn)
  | 110 => (rp + 111 * wt, rn)
  | 111 => (rp + 87 * wt, rn)
  | 112 => (rp, rn + (3 + ex0 + ex1) * wt)
  | 113 => (rp + 24 * wt, rn)
  | 114 => (rp + 15 * wt, rn + c2B * wt)
  | 115 => (rp + (6 * yRem + kE) * wt, rn + ((t1m - kE0) + (t2m - kE1)) * wt)
  | 117 | 121 => (rp, rn + wt)
  | 118 => (rp, rn + (kE + 3) * wt)
  | 119 => (rp, rn + 4 * wt)
  | 122 => (rp, rn + (kE + 2) * wt)
  | 123 => (rp, rn + 2 * wt)
  | _ => acc

private def flatWGe (nY5 kE0 kE1 kE2 n0 mp mn : Nat) (L : WLin) (o : NyWOpt) : Bool :=
  let p := L.pP * o.p + L.pd0P * o.pd0 + L.ruP * o.ru +
    L.f2P * o.f2 + L.f3P * o.f3 + L.f4P * o.f4 +
    L.rNaP * (o.r + o.na) + L.dwP * o.dw +
    (if bit o.u 0 then 0 else L.u0FP * o.dw) +
    (if bit o.u 1 then 0 else L.u1FP * o.dw) +
    (if bit o.u 2 then 0 else L.u2FP * o.dw) +
    (if Nat.ble o.uh 3 then L.uh3P * o.dw else 0) +
    (if Nat.ble o.pt 6 then L.pt6P * o.dw else 0) +
    L.c0vP * o.c0v + L.c1vP * o.c1v + L.c2vP * o.c2v +
    L.pdAP * o.pdA + L.nwP * o.nw
  let n := L.pN * o.p + L.dwN * o.dw +
    (if Nat.ble 1 o.dw then L.dw1N else 0) +
    (if bit o.u 0 then L.u0TN * o.dw + L.u0T1N else 0) +
    (if bit o.u 1 then L.u1TN * o.dw + L.u1T1N else 0) +
    (if bit o.u 2 then L.u2TN * o.dw + L.u2T1N else 0) +
    (if Nat.ble 4 o.uh then L.uh4N * o.dw else 0) +
    (if Nat.ble 8 o.pt then L.pt8N * o.dw else 0) +
    (if o.p == 0 then L.ct0N * ctOf nY5 kE0 kE1 kE2 o + L.minChN * minN (ctOf nY5 kE0 kE1 kE2 o) o.ch
     else L.ctPosN * ctOf nY5 kE0 kE1 kE2 o + L.cnPosN * cnOf n0 o + L.maxPN * maxN nY5 o.p) +
    L.cnAllN * cnOf n0 o + L.mtSlackN * o.mtSlack + L.rmN * o.rm +
    L.w012u3N * o.w012u3 + L.mt0N * o.mt0
  Nat.ble (mp + n) (mn + p)

private def ptsAnyFast (m1 m2 csz3 ex0 ex1 nY5 kE0 kE1 kE2 pMin pMax : Nat) : Bool :=
  let t1m := 3 - pop5 m1; let t2m := 3 - pop5 m2; let c2B := c2 t1m + c2 t2m
  let mc := csz3 + 1; let yRem := 6 - nY5; let eAYLo := (nY5 + 1) / 2
  let b1Y5 := t1m - yRem; let b2Y5 := t2m - yRem; let minKETc := b1Y5 + b2Y5
  let eAYMax := minN (15 - c2B) (c2 nY5 - c2 b1Y5 - c2 b2Y5)
  let kE := kE0 + kE1 + kE2; let n0 := nY5 - kE
  let maxTc0 := if ex0 == 1 then kE0 else minN kE0 (t1m + 1)
  let maxTc1 := if ex1 == 1 then kE1 else minN kE1 (t2m + 1)
  let maxTc2 := if csz3 == 1 then 0 else kE2
  let maxKETcRaw := maxTc0 + maxTc1 + maxTc2
  let needP := 5 - nY5
  if Nat.blt maxKETcRaw minKETc || Nat.blt eAYMax eAYLo || Nat.blt pMax pMin then false else
  rangeAny minKETc maxKETcRaw fun kETc =>
    let kEPc := kE - kETc; let kE2Tc := kETc - maxTc0 - maxTc1; let yHi := 6 - kETc
    let c3Lo := if csz3 == 1 then 0 else 1
    let c3Hi := if csz3 == 1 then 0 else maxN 1 (minN 4 kE2Tc)
    rangeAny eAYLo eAYMax fun eAY =>
      let y5TriCap := 4 * nY5 - maxN (2 * eAY) (4 * kETc + 3 * kEPc + 2 * n0)
      let pLo := maxN pMin (maxN ((4 * kETc + 3 * kEPc + 2 * n0) - 2 * eAY) (if Nat.blt 0 needP then kETc * needP else 0))
      let pHi := minN pMax (minN 16 (24 - 2 * eAY))
      rangeAny pLo pHi fun Pv =>
        let totY := 24 - Pv - 2 * eAY
        rangeAny c3Lo c3Hi fun c3Ex =>
          let c2I3 := if Nat.blt 0 c3Ex && Nat.blt 0 kE2Tc then minC2Bal c3Ex kE2Tc else 0
          if Nat.blt 15 (c2B + eAY + c2I3) then false else
          rangeAny 4 (minN 12 (4 * mc)) fun Rv =>
            let y5Cap := if eAY == c2 nY5 then minN Rv y5TriCap else y5TriCap
            if Nat.blt y5Cap totY && Nat.blt (c2 yRem) (minC2Bal Rv (totY - y5Cap)) then false
            else
              let t4 := tblF4 yHi csz3 totY Rv
              !Nat.blt 15 (c2B + t4 + eAY + c2I3)

private def ptsAllGe (m1 m2 csz3 ex0 ex1 nY5 kE0 kE1 kE2 pMin pMax mpp mpn : Nat) (ptL : PtLin) : Bool :=
  let t1m := 3 - pop5 m1; let t2m := 3 - pop5 m2; let c2B := c2 t1m + c2 t2m
  let mc := csz3 + 1; let yRem := 6 - nY5; let eAYLo := (nY5 + 1) / 2
  let b1Y5 := t1m - yRem; let b2Y5 := t2m - yRem; let minKETc := b1Y5 + b2Y5
  let eAYMax := minN (15 - c2B) (c2 nY5 - c2 b1Y5 - c2 b2Y5)
  let kE := kE0 + kE1 + kE2; let n0 := nY5 - kE
  let maxTc0 := if ex0 == 1 then kE0 else minN kE0 (t1m + 1)
  let maxTc1 := if ex1 == 1 then kE1 else minN kE1 (t2m + 1)
  let maxTc2 := if csz3 == 1 then 0 else kE2
  let maxKETcRaw := maxTc0 + maxTc1 + maxTc2
  let needP := 5 - nY5
  let kSubBase := if csz3 == 1 then kE0 + kE1 else kE
  if Nat.blt maxKETcRaw minKETc || Nat.blt eAYMax eAYLo || Nat.blt pMax pMin then true else
  let rvMin0 := ptL.rvP * 4
  let c3Min0 := if csz3 == 1 then 0 else ptL.c3ExP
  rangeAll minKETc maxKETcRaw fun kETc =>
    let kEPc := kE - kETc; let kE2Tc := kETc - maxTc0 - maxTc1; let yHi := 6 - kETc
    let c3Lo := if csz3 == 1 then 0 else 1
    let c3Hi := if csz3 == 1 then 0 else maxN 1 (minN 4 kE2Tc)
    let p_kETc := ptL.kETcP * kETc + ptL.kSubP * (kSubBase - kETc) + ptL.kE2TcP * kE2Tc
    let baseMin0 := maxN (2 * eAYLo + kEPc) (4 * kE + 2 * n0)
    let pLo0 := maxN pMin (if Nat.blt 0 needP then kETc * needP else 0)
    let pHi0 := minN pMax (minN 16 (24 - 2 * eAYLo))
    if Nat.ble (mpp + ptL.eAYN * eAYMax + ptL.pvN * pHi0)
               (mpn + p_kETc + ptL.eAYP * eAYLo + ptL.baseP * baseMin0 + ptL.pvP * pLo0 + rvMin0 + c3Min0) then true
    else
    rangeAll eAYLo eAYMax fun eAY =>
      let y5TriCap := 4 * nY5 - maxN (2 * eAY) (4 * kETc + 3 * kEPc + 2 * n0)
      let pLo := maxN pMin (maxN ((4 * kETc + 3 * kEPc + 2 * n0) - 2 * eAY) (if Nat.blt 0 needP then kETc * needP else 0))
      let pHi := minN pMax (minN 16 (24 - 2 * eAY))
      let base := maxN (2 * eAY + kEPc) (4 * kE + 2 * n0)
      let p_eAY := p_kETc + ptL.eAYP * eAY + ptL.baseP * base
      let n_eAY := ptL.eAYN * eAY
      if Nat.blt pHi pLo then true
      else if Nat.ble (mpp + n_eAY + ptL.pvN * pHi)
                      (mpn + p_eAY + ptL.pvP * pLo + rvMin0 + c3Min0) then true
      else
      rangeAll pLo pHi fun Pv =>
        let totY := 24 - Pv - 2 * eAY
        let p_Pv := p_eAY + ptL.pvP * Pv
        let n_Pv := n_eAY + ptL.pvN * Pv
        rangeAll c3Lo c3Hi fun c3Ex =>
          let c2I3 := if Nat.blt 0 c3Ex && Nat.blt 0 kE2Tc then minC2Bal c3Ex kE2Tc else 0
          if Nat.blt 15 (c2B + eAY + c2I3) then true else
          let p_c3 := p_Pv + ptL.c3ExP * c3Ex + ptL.t4c2P * c2I3
          if Nat.ble (mpp + n_Pv) (mpn + p_c3 + rvMin0) then true
          else
            rangeAll 4 (minN 12 (4 * mc)) fun Rv =>
              let y5Cap := if eAY == c2 nY5 then minN Rv y5TriCap else y5TriCap
              if Nat.blt y5Cap totY && Nat.blt (c2 yRem) (minC2Bal Rv (totY - y5Cap)) then true
              else
                let t4 := tblF4 yHi csz3 totY Rv
                if Nat.blt 15 (c2B + t4 + eAY + c2I3) then true
                else
                  let y5Def := totY - y5Cap
                  Nat.ble (mpp + n_Pv) (mpn + p_c3 + ptL.rvP * Rv + ptL.t4c2P * t4 + ptL.y5DefP * y5Def)

private def checkFarkasLeafFast (m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 needMode pMin pMax : Nat)
    (w0 w1 w2 w3 w4 : List NyWOpt) (m0 m1' m2' m3' m4' mp : Int) (ws : List (Nat × Nat)) : Bool :=
  if !(ws.all fun p => rowAllowed needMode p.1) then false
  else
    let sc := ws.foldl (fun acc p => addScRow csz3 ex0 ex1 nY5 p.1 p.2 acc) {}
    if !scAccOk sc then false
    else
      let (rhsP, rhsN) := ws.foldl (fun acc p => addRhsRow m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 p.1 p.2 acc) (0, 0)
      let (m0p, m0n) := intPN m0; let (m1p, m1n) := intPN m1'; let (m2p, m2n) := intPN m2'
      let (m3p, m3n) := intPN m3'; let (m4p, m4n) := intPN m4'; let (mpp, mpn) := intPN mp
      if !Nat.blt (rhsP + m0n + m1n + m2n + m3n + m4n + mpn) (rhsN + m0p + m1p + m2p + m3p + m4p + mpp) then false
      else
        let n0 := nY5 - (kE0 + kE1 + kE2)
        let wL0 := ws.foldl (fun acc p => addWRow forbE csz3 nY5 0 p.1 p.2 acc) {}
        if !w0.all (flatWGe nY5 kE0 kE1 kE2 n0 m0p m0n wL0) then false else
        let wL1 := ws.foldl (fun acc p => addWRow forbE csz3 nY5 1 p.1 p.2 acc) {}
        if !w1.all (flatWGe nY5 kE0 kE1 kE2 n0 m1p m1n wL1) then false else
        let wL2 := ws.foldl (fun acc p => addWRow forbE csz3 nY5 2 p.1 p.2 acc) {}
        if !w2.all (flatWGe nY5 kE0 kE1 kE2 n0 m2p m2n wL2) then false else
        let wL3 := ws.foldl (fun acc p => addWRow forbE csz3 nY5 3 p.1 p.2 acc) {}
        if !w3.all (flatWGe nY5 kE0 kE1 kE2 n0 m3p m3n wL3) then false else
        let wL4 := ws.foldl (fun acc p => addWRow forbE csz3 nY5 4 p.1 p.2 acc) {}
        if !w4.all (flatWGe nY5 kE0 kE1 kE2 n0 m4p m4n wL4) then false else
        let ptL := ws.foldl (fun acc p => addPtRow nY5 p.1 p.2 acc) {}
        ptsAllGe m1 m2 csz3 ex0 ex1 nY5 kE0 kE1 kE2 pMin pMax mpp mpn ptL

private def wPred (kind : Nat) (o : NyWOpt) : Bool :=
  match kind with
  | 0 => o.p == 0
  | 1 => o.dw == 0
  | _ => o.u == 7

private def checkNyCertFast (m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 needMode pMin pMax : Nat)
    (w0 w1 w2 w3 w4 : List NyWOpt) : NyCert → Bool
  | .empty => w0.isEmpty || w1.isEmpty || w2.isEmpty || w3.isEmpty || w4.isEmpty || !ptsAnyFast m1 m2 csz3 ex0 ex1 nY5 kE0 kE1 kE2 pMin pMax
  | .farkas m0 m1' m2' m3' m4' mp ws =>
    checkFarkasLeafFast m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 needMode pMin pMax w0 w1 w2 w3 w4 m0 m1' m2' m3' m4' mp ws
  | .splitNeed c1 c2 c3 =>
    checkNyCertFast m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 1 pMin pMax w0 w1 w2 w3 w4 c1 &&
    checkNyCertFast m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 2 pMin pMax w0 w1 w2 w3 w4 c2 &&
    checkNyCertFast m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 3 pMin pMax w0 w1 w2 w3 w4 c3
  | .splitW w kind cT cF =>
    let fT (k : Nat) (xs : List NyWOpt) := if k == w then xs.filter (wPred kind) else xs
    let fF (k : Nat) (xs : List NyWOpt) := if k == w then xs.filter (fun o => !wPred kind o) else xs
    checkNyCertFast m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 needMode pMin pMax (fT 0 w0) (fT 1 w1) (fT 2 w2) (fT 3 w3) (fT 4 w4) cT &&
    checkNyCertFast m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 needMode pMin pMax (fF 0 w0) (fF 1 w1) (fF 2 w2) (fF 3 w3) (fF 4 w4) cF
  | .splitP fl cL cG =>
    checkNyCertFast m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 needMode pMin (minN pMax fl) w0 w1 w2 w3 w4 cL &&
    checkNyCertFast m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 needMode (maxN pMin (fl + 1)) pMax w0 w1 w2 w3 w4 cG

private def sliceKeysNy5 (m1 m2 nY5 : Nat) : List (Nat × Nat × Nat × Nat) :=
  let t1m := 3 - pop5 m1; let t2m := 3 - pop5 m2
  let yRem := 6 - nY5; let b1Y5 := t1m - yRem; let b2Y5 := t2m - yRem
  (rangeFold b1Y5 nY5 [] fun kE0 acc =>
    rangeFold b2Y5 (nY5 - kE0) acc fun kE1 acc =>
      rangeFold 0 (nY5 - kE0 - kE1) acc fun kE2 acc =>
        (nY5, kE0, kE1, kE2) :: acc).reverse

private def checkSliceGoFast (m1 m2 forbE csz3 ex0 ex1 : Nat) (w0 w1 w2 w3 w4 : List NyWOpt) :
    List (Nat × Nat × Nat × Nat) → List NyCert → Bool
  | [], _ => true
  | (nY5, kE0, kE1, kE2) :: rest, cs =>
    if !ptsAnyFast m1 m2 csz3 ex0 ex1 nY5 kE0 kE1 kE2 0 16 then
      checkSliceGoFast m1 m2 forbE csz3 ex0 ex1 w0 w1 w2 w3 w4 rest cs
    else match cs with
      | [] => false
      | c :: cs' =>
        checkNyCertFast m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 0 0 16 w0 w1 w2 w3 w4 c &&
        checkSliceGoFast m1 m2 forbE csz3 ex0 ex1 w0 w1 w2 w3 w4 rest cs'

private def checkSliceNy5 (m1 m2 csz3 ex0 ex1 nY5 : Nat) (cs : List NyCert) : Bool :=
  let forbE := or9 (maskToForb9 m1) (maskToForb9 m2)
  let w0 := buildWOptsFast m1 m2 csz3 0 forbE ex0 ex1
  let w1 := buildWOptsFast m1 m2 csz3 1 forbE ex0 ex1
  let w2 := buildWOptsFast m1 m2 csz3 2 forbE ex0 ex1
  let w3 := buildWOptsFast m1 m2 csz3 3 forbE ex0 ex1
  let w4 := buildWOptsFast m1 m2 csz3 4 forbE ex0 ex1
  checkSliceGoFast m1 m2 forbE csz3 ex0 ex1 w0 w1 w2 w3 w4 (sliceKeysNy5 m1 m2 nY5) cs

private def SliceOk (m1 m2 csz3 ex0 ex1 : Nat) : Prop :=
  ∀ nY5, 2 ≤ nY5 → nY5 ≤ 6 → ∃ cs, checkSliceNy5 m1 m2 csz3 ex0 ex1 nY5 cs = true

private lemma checkSlice5_ok {m1 m2 csz3 ex0 ex1 : Nat} {c2 c3 c4 c5 c6 : List NyCert}
    (h2 : checkSliceNy5 m1 m2 csz3 ex0 ex1 2 c2 = true)
    (h3 : checkSliceNy5 m1 m2 csz3 ex0 ex1 3 c3 = true)
    (h4 : checkSliceNy5 m1 m2 csz3 ex0 ex1 4 c4 = true)
    (h5 : checkSliceNy5 m1 m2 csz3 ex0 ex1 5 c5 = true)
    (h6 : checkSliceNy5 m1 m2 csz3 ex0 ex1 6 c6 = true) :
    SliceOk m1 m2 csz3 ex0 ex1 := by
  intro nY5 hlo hhi
  rcases (show nY5 = 2 ∨ nY5 = 3 ∨ nY5 = 4 ∨ nY5 = 5 ∨ nY5 = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl
  · exact ⟨c2, h2⟩
  · exact ⟨c3, h3⟩
  · exact ⟨c4, h4⟩
  · exact ⟨c5, h5⟩
  · exact ⟨c6, h6⟩

-- === Soundness Proofs ===

private lemma minN_eq (a b : Nat) : minN a b = min a b := by
  unfold minN; split_ifs with h
  · rw [Nat.ble_eq] at h; exact (Nat.min_eq_left h).symm
  · rw [Nat.ble_eq] at h; exact (Nat.min_eq_right (by omega)).symm

private lemma maxN_eq (a b : Nat) : maxN a b = max a b := by
  unfold maxN; split_ifs with h
  · rw [Nat.ble_eq] at h; exact (Nat.max_eq_right h).symm
  · rw [Nat.ble_eq] at h; exact (Nat.max_eq_left (by omega)).symm

private lemma anyRange_go_eq_true (f : Nat → Bool) :
    ∀ rem cur, anyRange.go f cur rem = true → ∃ x, cur ≤ x ∧ x ≤ cur + rem ∧ f x = true
  | 0, cur, h => ⟨cur, Nat.le_refl _, Nat.le_refl _, h⟩
  | n + 1, cur, h => by
    unfold anyRange.go at h
    by_cases hf : f cur = true
    · exact ⟨cur, Nat.le_refl _, by omega, hf⟩
    · simp only [hf] at h
      obtain ⟨x, hx1, hx2, hfx⟩ := anyRange_go_eq_true f n (cur + 1) h
      exact ⟨x, by omega, by omega, hfx⟩

private lemma anyRange_eq_true {lo hi : Nat} {f : Nat → Bool} (h : anyRange lo hi f = true) :
    ∃ x, lo ≤ x ∧ x ≤ hi ∧ f x = true := by
  unfold anyRange at h
  by_cases hlt : Nat.blt hi lo = true
  · rw [if_pos hlt] at h; exact nomatch h
  · rw [if_neg hlt] at h
    have hle : lo ≤ hi := by simp [Nat.blt_eq] at hlt; omega
    obtain ⟨x, hx1, hx2, hfx⟩ := anyRange_go_eq_true f (hi - lo) lo h
    exact ⟨x, hx1, by omega, hfx⟩

private lemma pow2_eq (k : Nat) : pow2 k = 2 ^ k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | n + 10 => rfl

private lemma checkEwTree9_eq_true {m1 m2 csz3 forbE : Nat}
    (h : checkEwTree m1 m2 csz3 forbE 9 0 = true) :
    ∃ ew < 512, (∀ i < 9, bit forbE i = true → bit ew i = false) ∧ checkEw m1 m2 csz3 ew = true := by
  have main : ∀ k ew, k ≤ 9 → (∀ i, k ≤ i → i < 9 → bit forbE i = true → bit ew i = false) →
      ew < 512 → (∀ i < k, bit ew i = false) →
      checkEwTree m1 m2 csz3 forbE k ew = true →
      ∃ ew', ew' < 512 ∧ (∀ i < 9, bit forbE i = true → bit ew' i = false) ∧ checkEw m1 m2 csz3 ew' = true := by
    intro k
    induction k with
    | zero =>
      intro ew _ hforb hlt _ h
      exact ⟨ew, hlt, fun i hi hf => hforb i (Nat.zero_le _) hi hf, h⟩
    | succ k ih =>
      intro ew hk hforb hlt hlow h
      unfold checkEwTree at h
      have hew_k : bit ew k = false := hlow k (Nat.lt_succ_self k)
      by_cases hf : bit forbE k = true
      · rw [if_pos hf] at h
        refine ih ew (by omega) (fun i hi1 hi2 hfi => ?_) hlt (fun i hi => hlow i (by omega)) h
        by_cases hik : i = k
        · subst hik; exact hew_k
        · exact hforb i (by omega) hi2 hfi
      · rw [if_neg hf] at h
        rcases Bool.or_eq_true_iff.mp h with h0 | h1
        · refine ih ew (by omega) (fun i hi1 hi2 hfi => ?_) hlt (fun i hi => hlow i (by omega)) h0
          by_cases hik : i = k
          · subst hik; exact hew_k
          · exact hforb i (by omega) hi2 hfi
        · have hew_mod : ew % 2 ^ (k + 1) = 0 := by
            have h0_lt : ∀ j, j ≤ k + 1 → ew % 2 ^ j = 0 := by
              intro j; induction j with
              | zero => intro _; exact Nat.mod_one ew
              | succ j ihj =>
                intro hj
                have hm := ihj (by omega)
                have hbj : bit ew j = false := hlow j (by omega)
                unfold bit at hbj; rw [pow2_eq] at hbj
                have h2 : (ew / 2 ^ j) % 2 = 0 := by simp at hbj; omega
                have hdiv : ew = 2 ^ j * (ew / 2 ^ j) + ew % 2 ^ j := (Nat.div_add_mod ew (2 ^ j)).symm
                rw [hm, Nat.add_zero] at hdiv
                have h2k : 2 ^ (j + 1) = 2 ^ j * 2 := by rw [Nat.pow_succ]
                rw [h2k, hdiv, Nat.mul_mod_mul_left, h2, Nat.mul_zero]
            exact h0_lt (k + 1) (Nat.le_refl _)
          have hlt2 : ew + pow2 k < 512 := by
            rw [pow2_eq]
            obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hew_mod
            have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
            have hdvd : 2 ^ (k + 1) ∣ 512 := by
              change 2 ^ (k + 1) ∣ 2 ^ 9; exact Nat.pow_dvd_pow 2 hk
            obtain ⟨m, hm⟩ := hdvd
            have hqm : q < m := Nat.lt_of_mul_lt_mul_left (by rw [← hq, ← hm]; exact hlt)
            have hlt_step : ew + 2 ^ k < 2 ^ (k + 1) * (q + 1) := by
              have hpos : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
              rw [hq, Nat.mul_add, Nat.mul_one, h2k]; omega
            have hle_512 : 2 ^ (k + 1) * (q + 1) ≤ 512 := by rw [hm]; exact Nat.mul_le_mul_left _ hqm
            omega
          have hbit_ne : ∀ i, i ≠ k → bit (ew + pow2 k) i = bit ew i := by
            intro i hik
            unfold bit; rw [pow2_eq, pow2_eq]
            by_cases hlt_i : i < k
            · have h1' : 2 ^ i ∣ 2 ^ k := Nat.pow_dvd_pow 2 (Nat.le_of_lt hlt_i)
              have h2' : 2 ^ k / 2 ^ i = 2 ^ (k - i) := by
                rw [Nat.div_eq_of_eq_mul_left (by positivity) (by rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hlt_i)])]
              rw [Nat.add_div_of_dvd_left h1', h2']
              cases hki : k - i with
              | zero => omega
              | succ m => rw [Nat.pow_succ]; simp [Nat.add_mul_mod_self_right]
            · have hgt : k + 1 ≤ i := by omega
              have h1' : 2 ^ (k + 1) ∣ ew := Nat.dvd_of_mod_eq_zero hew_mod
              have h2' : 2 ^ (k + 1) ∣ 2 ^ i := Nat.pow_dvd_pow 2 hgt
              have hr_dvd : 2 ^ (k + 1) ∣ ew % 2 ^ i := (Nat.dvd_mod_iff h2').mpr h1'
              have hr_lt : ew % 2 ^ i + 2 ^ k < 2 ^ i := by
                obtain ⟨q1, hq1⟩ := hr_dvd
                obtain ⟨q2, hq2⟩ := h2'
                have hq12 : q1 < q2 := Nat.lt_of_mul_lt_mul_left (by rw [← hq1, ← hq2]; exact Nat.mod_lt ew (by positivity))
                have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
                have hle_i : 2 ^ (k + 1) * (q1 + 1) ≤ 2 ^ i := by rw [hq2]; exact Nat.mul_le_mul_left _ hq12
                have hpos : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
                rw [Nat.mul_add, Nat.mul_one] at hle_i
                rw [hq1]; omega
              have hdiv_eq : (ew + 2 ^ k) / 2 ^ i = ew / 2 ^ i := by
                have hsplit : ew + 2 ^ k = 2 ^ i * (ew / 2 ^ i) + (ew % 2 ^ i + 2 ^ k) := by
                  have := Nat.div_add_mod ew (2 ^ i); omega
                rw [hsplit, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr_lt, Nat.add_zero]
              rw [hdiv_eq]
          refine ih (ew + pow2 k) (by omega) (fun i hi1 hi2 hfi => ?_) hlt2 (fun i hi => by rw [hbit_ne i (by omega)]; exact hlow i (by omega)) h1
          by_cases hik : i = k
          · subst hik; exact absurd hfi hf
          · rw [hbit_ne i hik]; exact hforb i (by omega) hi2 hfi
  exact main 9 0 (Nat.le_refl 9) (fun _ h1 h2 => by omega) (by decide) (fun i _ => by unfold bit; simp) h

end Ny2Farkas

namespace Ny2Farkas
open SubA0Ny2Decide

private lemma foldl_ws_shift (f : Nat → Int) :
    ∀ (ws : List (Nat × Nat)) (acc : Int),
      ws.foldl (fun a p => a + Int.ofNat p.2 * f p.1) acc =
      acc + ws.foldl (fun a p => a + Int.ofNat p.2 * f p.1) 0
  | [], acc => by simp
  | p :: ps, acc => by
    simp only [List.foldl, Int.zero_add]
    rw [foldl_ws_shift f ps (acc + Int.ofNat p.2 * f p.1), foldl_ws_shift f ps (Int.ofNat p.2 * f p.1)]
    omega

private lemma foldl_ws_add (f g : Nat → Int) :
    ∀ (ws : List (Nat × Nat)),
      ws.foldl (fun a p => a + Int.ofNat p.2 * (f p.1 + g p.1)) 0 =
      ws.foldl (fun a p => a + Int.ofNat p.2 * f p.1) 0 +
      ws.foldl (fun a p => a + Int.ofNat p.2 * g p.1) 0
  | [] => by simp
  | p :: ps => by
    simp only [List.foldl, Int.zero_add]
    rw [foldl_ws_shift (fun k => f k + g k) ps, foldl_ws_shift f ps, foldl_ws_shift g ps, foldl_ws_add f g ps]
    have hmul : Int.ofNat p.2 * (f p.1 + g p.1) = Int.ofNat p.2 * f p.1 + Int.ofNat p.2 * g p.1 := Int.mul_add _ _ _
    omega

private lemma foldl_ws_mul_const (f : Nat → Int) (c : Int) :
    ∀ (ws : List (Nat × Nat)),
      ws.foldl (fun a p => a + Int.ofNat p.2 * (f p.1 * c)) 0 =
      ws.foldl (fun a p => a + Int.ofNat p.2 * f p.1) 0 * c
  | [] => by simp
  | p :: ps => by
    simp only [List.foldl, Int.zero_add]
    rw [foldl_ws_shift (fun k => f k * c) ps, foldl_ws_shift f ps, foldl_ws_mul_const f c ps]
    rw [Int.add_mul, Int.mul_assoc]

private lemma foldl_ws_le (f g : Nat → Int) :
    ∀ (ws : List (Nat × Nat)), (∀ p ∈ ws, f p.1 ≤ g p.1) →
      ws.foldl (fun a p => a + Int.ofNat p.2 * f p.1) 0 ≤
      ws.foldl (fun a p => a + Int.ofNat p.2 * g p.1) 0
  | [], _ => Int.le_refl 0
  | p :: ps, h => by
    simp only [List.foldl, Int.zero_add]
    rw [foldl_ws_shift f ps, foldl_ws_shift g ps]
    have h1 : Int.ofNat p.2 * f p.1 ≤ Int.ofNat p.2 * g p.1 :=
      Int.mul_le_mul_of_nonneg_left (h p (List.mem_cons_self ..)) (Int.natCast_nonneg p.2)
    have h2 := foldl_ws_le f g ps (fun q hq => h q (List.mem_cons_of_mem _ hq))
    omega

private def scSum (csz3 ex0 ex1 nY5 : Nat) (sc : Fin 14 → Int) (rid : Nat) : Int :=
  scCoeff csz3 ex0 ex1 nY5 rid 0 * sc 0 + scCoeff csz3 ex0 ex1 nY5 rid 1 * sc 1 +
  scCoeff csz3 ex0 ex1 nY5 rid 2 * sc 2 + scCoeff csz3 ex0 ex1 nY5 rid 3 * sc 3 +
  scCoeff csz3 ex0 ex1 nY5 rid 4 * sc 4 + scCoeff csz3 ex0 ex1 nY5 rid 5 * sc 5 +
  scCoeff csz3 ex0 ex1 nY5 rid 6 * sc 6 + scCoeff csz3 ex0 ex1 nY5 rid 7 * sc 7 +
  scCoeff csz3 ex0 ex1 nY5 rid 8 * sc 8 + scCoeff csz3 ex0 ex1 nY5 rid 9 * sc 9 +
  scCoeff csz3 ex0 ex1 nY5 rid 10 * sc 10 + scCoeff csz3 ex0 ex1 nY5 rid 11 * sc 11 +
  scCoeff csz3 ex0 ex1 nY5 rid 12 * sc 12 + scCoeff csz3 ex0 ex1 nY5 rid 13 * sc 13

private lemma foldl_ws_scSum (csz3 ex0 ex1 nY5 : Nat) (sc : Fin 14 → Int) (ws : List (Nat × Nat)) :
    ws.foldl (fun a p => a + Int.ofNat p.2 * scSum csz3 ex0 ex1 nY5 sc p.1) 0 =
    ws.foldl (fun a p => a + Int.ofNat p.2 * scCoeff csz3 ex0 ex1 nY5 p.1 0) 0 * sc 0 +
    ws.foldl (fun a p => a + Int.ofNat p.2 * scCoeff csz3 ex0 ex1 nY5 p.1 1) 0 * sc 1 +
    ws.foldl (fun a p => a + Int.ofNat p.2 * scCoeff csz3 ex0 ex1 nY5 p.1 2) 0 * sc 2 +
    ws.foldl (fun a p => a + Int.ofNat p.2 * scCoeff csz3 ex0 ex1 nY5 p.1 3) 0 * sc 3 +
    ws.foldl (fun a p => a + Int.ofNat p.2 * scCoeff csz3 ex0 ex1 nY5 p.1 4) 0 * sc 4 +
    ws.foldl (fun a p => a + Int.ofNat p.2 * scCoeff csz3 ex0 ex1 nY5 p.1 5) 0 * sc 5 +
    ws.foldl (fun a p => a + Int.ofNat p.2 * scCoeff csz3 ex0 ex1 nY5 p.1 6) 0 * sc 6 +
    ws.foldl (fun a p => a + Int.ofNat p.2 * scCoeff csz3 ex0 ex1 nY5 p.1 7) 0 * sc 7 +
    ws.foldl (fun a p => a + Int.ofNat p.2 * scCoeff csz3 ex0 ex1 nY5 p.1 8) 0 * sc 8 +
    ws.foldl (fun a p => a + Int.ofNat p.2 * scCoeff csz3 ex0 ex1 nY5 p.1 9) 0 * sc 9 +
    ws.foldl (fun a p => a + Int.ofNat p.2 * scCoeff csz3 ex0 ex1 nY5 p.1 10) 0 * sc 10 +
    ws.foldl (fun a p => a + Int.ofNat p.2 * scCoeff csz3 ex0 ex1 nY5 p.1 11) 0 * sc 11 +
    ws.foldl (fun a p => a + Int.ofNat p.2 * scCoeff csz3 ex0 ex1 nY5 p.1 12) 0 * sc 12 +
    ws.foldl (fun a p => a + Int.ofNat p.2 * scCoeff csz3 ex0 ex1 nY5 p.1 13) 0 * sc 13 := by
  induction ws with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl, Int.zero_add]
    rw [foldl_ws_shift (fun k => scSum csz3 ex0 ex1 nY5 sc k) ps]
    rw [foldl_ws_shift (fun k => scCoeff csz3 ex0 ex1 nY5 k 0) ps, foldl_ws_shift (fun k => scCoeff csz3 ex0 ex1 nY5 k 1) ps, foldl_ws_shift (fun k => scCoeff csz3 ex0 ex1 nY5 k 2) ps, foldl_ws_shift (fun k => scCoeff csz3 ex0 ex1 nY5 k 3) ps, foldl_ws_shift (fun k => scCoeff csz3 ex0 ex1 nY5 k 4) ps, foldl_ws_shift (fun k => scCoeff csz3 ex0 ex1 nY5 k 5) ps, foldl_ws_shift (fun k => scCoeff csz3 ex0 ex1 nY5 k 6) ps, foldl_ws_shift (fun k => scCoeff csz3 ex0 ex1 nY5 k 7) ps, foldl_ws_shift (fun k => scCoeff csz3 ex0 ex1 nY5 k 8) ps, foldl_ws_shift (fun k => scCoeff csz3 ex0 ex1 nY5 k 9) ps, foldl_ws_shift (fun k => scCoeff csz3 ex0 ex1 nY5 k 10) ps, foldl_ws_shift (fun k => scCoeff csz3 ex0 ex1 nY5 k 11) ps, foldl_ws_shift (fun k => scCoeff csz3 ex0 ex1 nY5 k 12) ps, foldl_ws_shift (fun k => scCoeff csz3 ex0 ex1 nY5 k 13) ps]
    rw [ih]; unfold scSum
    have hmul (x y : Int) : Int.ofNat p.2 * (x * y) = (Int.ofNat p.2 * x) * y := (Int.mul_assoc ..).symm
    simp only [Int.mul_add, Int.add_mul, hmul]; omega

private lemma intPN_val (z : Int) : Int.ofNat (intPN z).1 - Int.ofNat (intPN z).2 = z := by
  cases z with
  | ofNat n => simp [intPN]
  | negSucc n => simp [intPN]; omega

private lemma rangeAllGo_eq_true (f : Nat → Bool) :
    ∀ n cur, rangeAllGo f n cur = true → ∀ x, cur ≤ x → x < cur + n → f x = true
  | 0, _, _, _, h1, h2 => by omega
  | n + 1, cur, h, x, h1, h2 => by
    unfold rangeAllGo at h
    by_cases hf : f cur = true
    · simp only [hf, ↓reduceIte] at h
      by_cases hx : x = cur
      · subst hx; exact hf
      · exact rangeAllGo_eq_true f n (cur + 1) h x (by omega) (by omega)
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h

private lemma rangeAll_eq_true {lo hi : Nat} {f : Nat → Bool} (h : rangeAll lo hi f = true) :
    ∀ x, lo ≤ x → x ≤ hi → f x = true := by
  intro x h1 h2
  unfold rangeAll at h
  have hnb : Nat.blt hi lo = false := Bool.eq_false_iff.mpr fun hb => by rw [Nat.blt_eq] at hb; omega
  rw [hnb, if_neg (by decide)] at h
  exact rangeAllGo_eq_true f (hi - lo + 1) lo h x h1 (by omega)

private lemma rangeAnyGo_eq_false (f : Nat → Bool) :
    ∀ n cur, rangeAnyGo f n cur = false → ∀ x, cur ≤ x → x < cur + n → f x = false
  | 0, _, _, _, h1, h2 => by omega
  | n + 1, cur, h, x, h1, h2 => by
    unfold rangeAnyGo at h
    by_cases hf : f cur = true
    · simp only [hf, ↓reduceIte] at h; exact nomatch h
    · have hff : f cur = false := Bool.eq_false_iff.mpr hf
      rw [hff, if_neg (by decide)] at h
      by_cases hx : x = cur
      · subst hx; exact hff
      · exact rangeAnyGo_eq_false f n (cur + 1) h x (by omega) (by omega)

private lemma rangeAny_eq_false {lo hi : Nat} {f : Nat → Bool} (h : rangeAny lo hi f = false) :
    ∀ x, lo ≤ x → x ≤ hi → f x = false := by
  intro x h1 h2
  unfold rangeAny at h
  have hnb : Nat.blt hi lo = false := Bool.eq_false_iff.mpr fun hb => by rw [Nat.blt_eq] at hb; omega
  rw [hnb, if_neg (by decide)] at h
  exact rangeAnyGo_eq_false f (hi - lo + 1) lo h x h1 (by omega)

private lemma mem_filterMapAcc_acc {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (acc : List β) {y : β}, y ∈ acc → y ∈ filterMapAcc f xs acc
  | [], _, _, hy => hy
  | x :: xs, acc, y, hy => by
    unfold filterMapAcc
    cases f x with
    | none => exact mem_filterMapAcc_acc f xs acc hy
    | some z => exact mem_filterMapAcc_acc f xs (z :: acc) (List.mem_cons_of_mem z hy)

private lemma mem_filterMapAcc {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (acc : List β) {x : α} {y : β}, x ∈ xs → f x = some y → y ∈ filterMapAcc f xs acc
  | [], _, _, _, hx, _ => nomatch hx
  | a :: xs, acc, x, y, hx, hfx => by
    unfold filterMapAcc
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [hfx]; exact mem_filterMapAcc_acc f xs (y :: acc) (List.mem_cons_self ..)
    · cases f a with
      | none => exact mem_filterMapAcc f xs acc hx' hfx
      | some z => exact mem_filterMapAcc f xs (z :: acc) hx' hfx

private lemma mem_foldRange_step {α : Type} (f : Nat → List α → List α)
    (hmono : ∀ i acc x, x ∈ acc → x ∈ f i acc) :
    ∀ n cur acc x, x ∈ acc → x ∈ foldRange f n cur acc
  | 0, _, _, _, hx => hx
  | n + 1, cur, acc, x, hx => mem_foldRange_step f hmono n (cur + 1) (f cur acc) x (hmono cur acc x hx)

private lemma mem_foldRange {α : Type} (f : Nat → List α → List α)
    (hmono : ∀ i acc x, x ∈ acc → x ∈ f i acc) :
    ∀ n cur acc k x, cur ≤ k → k < cur + n → (∀ a, x ∈ f k a) → x ∈ foldRange f n cur acc
  | 0, _, _, _, _, h1, h2, _ => by omega
  | n + 1, cur, acc, k, x, h1, h2, hfx => by
    unfold foldRange
    by_cases hk : k = cur
    · subst hk; exact mem_foldRange_step f hmono n (k + 1) (f k acc) x (hfx acc)
    · exact mem_foldRange f hmono n (cur + 1) (f cur acc) k x (by omega) (by omega) hfx

private lemma mem_rangeFold {α : Type} (lo hi k : Nat) (acc : List α) (f : Nat → List α → List α) {x : α}
    (hmono : ∀ i a y, y ∈ a → y ∈ f i a)
    (h1 : lo ≤ k) (h2 : k ≤ hi) (hfx : ∀ a, x ∈ f k a) :
    x ∈ rangeFold lo hi acc f := by
  unfold rangeFold
  have hnb : Nat.blt hi lo = false := Bool.eq_false_iff.mpr fun hb => by rw [Nat.blt_eq] at hb; omega
  rw [hnb, if_neg (by decide)]
  exact mem_foldRange f hmono (hi - lo + 1) lo acc k x h1 (by omega) hfx

private lemma mem_foldl_mono {α β : Type} (f : List β → α → List β)
    (hmono : ∀ a x y, y ∈ a → y ∈ f a x) :
    ∀ (xs : List α) (acc : List β) (y : β), y ∈ acc → y ∈ xs.foldl f acc
  | [], _, _, hy => hy
  | a :: xs, acc, y, hy => mem_foldl_mono f hmono xs (f acc a) y (hmono acc a y hy)

private lemma mem_foldl_of_mem {α β : Type} (f : List β → α → List β)
    (hmono : ∀ a x y, y ∈ a → y ∈ f a x) :
    ∀ (xs : List α) (acc : List β) {x : α} {y : β}, x ∈ xs → (∀ a, y ∈ f a x) → y ∈ xs.foldl f acc
  | [], _, _, _, hx, _ => nomatch hx
  | a :: xs, acc, x, y, hx, hfy => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact mem_foldl_mono f hmono xs (f acc x) y (hfy acc)
    · exact mem_foldl_of_mem f hmono xs (f acc a) hx' hfy

private lemma mem_buildWOptsFast {m1 m2 csz3 w forbE ex0 ex1 dw : Nat} {o : EOpt} {u : UOpt} {nw : NyWOpt}
    (hdw : dw ≤ degMax forbE w)
    (ho : o ∈ buildEOpts w csz3 dw (buW m1 m2 w) (td0W m1 m2 w) (tdMinW m1 m2 csz3 w) (uYW m1 m2 w))
    (hu : u ∈ EOpt.us o) (hmk : mkWOpt csz3 w dw ex0 ex1 o u = some nw) :
    nw ∈ buildWOptsFast m1 m2 csz3 w forbE ex0 ex1 := by
  unfold buildWOptsFast
  refine mem_rangeFold 0 (degMax forbE w) dw [] _ (fun i a y hy => ?_) (Nat.zero_le _) hdw (fun a => ?_)
  · exact mem_foldl_mono _ (fun a' o' y' hy' => mem_filterMapAcc_acc _ _ _ hy') _ a y hy
  · exact mem_foldl_of_mem _ (fun a' o' y' hy' => mem_filterMapAcc_acc _ _ _ hy') _ a ho (fun a' => mem_filterMapAcc _ _ a' hu hmk)

private lemma mem_sliceKeysNy5 {m1 m2 nY5 kE0 kE1 kE2 : Nat}
    (hk0_lo : (3 - pop5 m1) - (6 - nY5) ≤ kE0) (hk0_hi : kE0 ≤ nY5)
    (hk1_lo : (3 - pop5 m2) - (6 - nY5) ≤ kE1) (hk1_hi : kE1 ≤ nY5 - kE0)
    (hk2_hi : kE2 ≤ nY5 - kE0 - kE1) :
    (nY5, kE0, kE1, kE2) ∈ sliceKeysNy5 m1 m2 nY5 := by
  unfold sliceKeysNy5
  rw [List.mem_reverse]
  have hmono2 : ∀ k1 a y, y ∈ a → y ∈ rangeFold 0 (nY5 - kE0 - k1) a (fun k2 acc => (nY5, kE0, k1, k2) :: acc) := by
    intro k1 a y hy; unfold rangeFold; split_ifs; exact hy
    exact mem_foldRange_step _ (fun _ _ _ h => List.mem_cons_of_mem _ h) _ _ a y hy
  have hmono1 : ∀ k0 a y, y ∈ a → y ∈ rangeFold (3 - pop5 m2 - (6 - nY5)) (nY5 - k0) a (fun k1 acc =>
      rangeFold 0 (nY5 - k0 - k1) acc (fun k2 acc => (nY5, k0, k1, k2) :: acc)) := by
    intro k0 a y hy; unfold rangeFold; split_ifs; exact hy
    exact mem_foldRange_step _ (fun k1 a' y' hy' => by
      split_ifs; exact hy'
      exact mem_foldRange_step _ (fun _ _ _ h => List.mem_cons_of_mem _ h) _ _ a' y' hy') _ _ a y hy
  refine mem_rangeFold _ _ kE0 [] _ hmono1 hk0_lo hk0_hi (fun a => ?_)
  refine mem_rangeFold _ _ kE1 a _ hmono2 hk1_lo hk1_hi (fun a' => ?_)
  refine mem_rangeFold _ _ kE2 a' _ (fun _ _ _ h => List.mem_cons_of_mem _ h) (Nat.zero_le _) hk2_hi (fun a'' => List.mem_cons_self ..)

private def PtValid (m1 m2 csz3 ex0 ex1 nY5 kE0 kE1 kE2 pMin pMax : Nat) (pt : NyPt) : Prop :=
  let t1m := 3 - pop5 m1; let t2m := 3 - pop5 m2; let c2B := c2 t1m + c2 t2m
  let mc := csz3 + 1; let yRem := 6 - nY5; let eAYLo := (nY5 + 1) / 2
  let b1Y5 := t1m - yRem; let b2Y5 := t2m - yRem; let minKETc := b1Y5 + b2Y5
  let eAYMax := c2 nY5 - c2 b1Y5 - c2 b2Y5
  let kE := kE0 + kE1 + kE2; let n0 := nY5 - kE
  let maxTc0 := if ex0 == 1 then kE0 else minN kE0 (t1m + 1)
  let maxTc1 := if ex1 == 1 then kE1 else minN kE1 (t2m + 1)
  let maxTc2 := if csz3 == 1 then 0 else kE2
  let maxKETcRaw := maxTc0 + maxTc1 + maxTc2
  let needP := 5 - nY5
  let kEPc := kE - pt.kETc; let kE2Tc := pt.kETc - maxTc0 - maxTc1; let yHi := 6 - pt.kETc
  let totY := 24 - pt.Pv - 2 * pt.eAY
  let y5TriCap := 4 * nY5 - maxN (2 * pt.eAY) (4 * pt.kETc + 3 * kEPc + 2 * n0)
  let y5Cap := if pt.eAY == c2 nY5 then minN pt.Rv y5TriCap else y5TriCap
  minKETc ≤ pt.kETc ∧ pt.kETc ≤ maxKETcRaw ∧
  eAYLo ≤ pt.eAY ∧ pt.eAY ≤ eAYMax ∧
  pMin ≤ pt.Pv ∧ pt.Pv ≤ pMax ∧ pt.Pv ≤ 16 ∧ pt.Pv + 2 * pt.eAY ≤ 24 ∧
  4 * pt.kETc + 3 * kEPc + 2 * n0 ≤ pt.Pv + 2 * pt.eAY ∧
  (0 < needP → pt.kETc * needP ≤ pt.Pv) ∧
  (if csz3 == 1 then 0 else 1) ≤ pt.c3Ex ∧
  pt.c3Ex ≤ (if csz3 == 1 then 0 else maxN 1 (minN 4 kE2Tc)) ∧
  4 ≤ pt.Rv ∧ pt.Rv ≤ minN 12 (4 * mc) ∧
  (y5Cap < totY → minC2Bal pt.Rv (totY - y5Cap) ≤ c2 yRem) ∧
  c2B + pt.t4 + pt.eAY + pt.c2I3 ≤ 15 ∧
  pt.t4 = tblF4 yHi csz3 totY pt.Rv ∧
  pt.c2I3 = (if Nat.blt 0 pt.c3Ex && Nat.blt 0 kE2Tc then minC2Bal pt.c3Ex kE2Tc else 0) ∧
  pt.y5Def = totY - y5Cap ∧
  pt.kE2Tc = kE2Tc ∧
  pt.base = maxN (2 * pt.eAY + kEPc) (4 * kE + 2 * n0)

private lemma ptsAnyFast_false_sound {m1 m2 csz3 ex0 ex1 nY5 kE0 kE1 kE2 pMin pMax : Nat} {pt : NyPt}
    (hf : ptsAnyFast m1 m2 csz3 ex0 ex1 nY5 kE0 kE1 kE2 pMin pMax = false)
    (hv : PtValid m1 m2 csz3 ex0 ex1 nY5 kE0 kE1 kE2 pMin pMax pt) : False := by
  rcases hv with ⟨hk1, hk2, he1, he2, hpmin, hpmax, hp16, hp24, hp2e, hkneed, hc3_1, hc3_2, hr1, hr2, hy5c, hc2b, ht4, hc2i, _, _, _⟩
  unfold ptsAnyFast at hf
  dsimp only at hf
  have he15 : pt.eAY ≤ 15 - (c2 (3 - pop5 m1) + c2 (3 - pop5 m2)) := by omega
  have hemax : pt.eAY ≤ minN (15 - (c2 (3 - pop5 m1) + c2 (3 - pop5 m2))) (c2 nY5 - c2 (3 - pop5 m1 - (6 - nY5)) - c2 (3 - pop5 m2 - (6 - nY5))) := by
    rw [minN_eq]; omega
  have hguard : (Nat.blt ((if ex0 == 1 then kE0 else minN kE0 (3 - pop5 m1 + 1)) +
      (if ex1 == 1 then kE1 else minN kE1 (3 - pop5 m2 + 1)) + (if csz3 == 1 then 0 else kE2))
      (3 - pop5 m1 - (6 - nY5) + (3 - pop5 m2 - (6 - nY5))) ||
      Nat.blt (minN (15 - (c2 (3 - pop5 m1) + c2 (3 - pop5 m2))) (c2 nY5 - c2 (3 - pop5 m1 - (6 - nY5)) - c2 (3 - pop5 m2 - (6 - nY5)))) ((nY5 + 1) / 2) ||
      Nat.blt pMax pMin) = false := by
    simp only [Bool.or_eq_false_iff]; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> exact Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
  rw [hguard, if_neg (by decide)] at hf
  have h1 := rangeAny_eq_false hf pt.kETc hk1 hk2
  have h2 := rangeAny_eq_false h1 pt.eAY he1 hemax
  have hpLo : maxN pMin (maxN (4 * pt.kETc + 3 * (kE0 + kE1 + kE2 - pt.kETc) + 2 * (nY5 - (kE0 + kE1 + kE2)) - 2 * pt.eAY)
      (if Nat.blt 0 (5 - nY5) then pt.kETc * (5 - nY5) else 0)) ≤ pt.Pv := by
    simp only [maxN_eq]
    by_cases hnp : Nat.blt 0 (5 - nY5) = true
    · rw [if_pos hnp]; have := hkneed (Nat.blt_eq.mp hnp); omega
    · rw [if_neg hnp]; omega
  have hpHi : pt.Pv ≤ minN pMax (minN 16 (24 - 2 * pt.eAY)) := by simp only [minN_eq]; omega
  have h3 := rangeAny_eq_false h2 pt.Pv hpLo hpHi
  have h4 := rangeAny_eq_false h3 pt.c3Ex hc3_1 hc3_2
  have hc2i_nb : Nat.blt 15 (c2 (3 - pop5 m1) + c2 (3 - pop5 m2) + pt.eAY + (if Nat.blt 0 pt.c3Ex && Nat.blt 0 (pt.kETc - (if ex0 == 1 then kE0 else minN kE0 (3 - pop5 m1 + 1)) - (if ex1 == 1 then kE1 else minN kE1 (3 - pop5 m2 + 1))) then minC2Bal pt.c3Ex (pt.kETc - (if ex0 == 1 then kE0 else minN kE0 (3 - pop5 m1 + 1)) - (if ex1 == 1 then kE1 else minN kE1 (3 - pop5 m2 + 1))) else 0)) = false := by
    rw [← hc2i]; exact Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
  rw [hc2i_nb, if_neg (by decide)] at h4
  have h5 := rangeAny_eq_false h4 pt.Rv hr1 hr2
  have hy5_nb : (Nat.blt (if pt.eAY == c2 nY5 then minN pt.Rv (4 * nY5 - maxN (2 * pt.eAY) (4 * pt.kETc + 3 * (kE0 + kE1 + kE2 - pt.kETc) + 2 * (nY5 - (kE0 + kE1 + kE2)))) else 4 * nY5 - maxN (2 * pt.eAY) (4 * pt.kETc + 3 * (kE0 + kE1 + kE2 - pt.kETc) + 2 * (nY5 - (kE0 + kE1 + kE2)))) (24 - pt.Pv - 2 * pt.eAY) &&
      Nat.blt (c2 (6 - nY5)) (minC2Bal pt.Rv (24 - pt.Pv - 2 * pt.eAY - (if pt.eAY == c2 nY5 then minN pt.Rv (4 * nY5 - maxN (2 * pt.eAY) (4 * pt.kETc + 3 * (kE0 + kE1 + kE2 - pt.kETc) + 2 * (nY5 - (kE0 + kE1 + kE2)))) else 4 * nY5 - maxN (2 * pt.eAY) (4 * pt.kETc + 3 * (kE0 + kE1 + kE2 - pt.kETc) + 2 * (nY5 - (kE0 + kE1 + kE2))))))) = false := by
    rw [Bool.and_eq_false_iff]
    by_cases hlt : (if pt.eAY == c2 nY5 then minN pt.Rv (4 * nY5 - maxN (2 * pt.eAY) (4 * pt.kETc + 3 * (kE0 + kE1 + kE2 - pt.kETc) + 2 * (nY5 - (kE0 + kE1 + kE2)))) else 4 * nY5 - maxN (2 * pt.eAY) (4 * pt.kETc + 3 * (kE0 + kE1 + kE2 - pt.kETc) + 2 * (nY5 - (kE0 + kE1 + kE2)))) < 24 - pt.Pv - 2 * pt.eAY
    · right; have := hy5c hlt; exact Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
    · left; exact Bool.eq_false_iff.mpr fun h => hlt (Nat.blt_eq.mp h)
  rw [hy5_nb, if_neg (by decide)] at h5
  rw [← ht4, ← hc2i] at h5
  have hnb15 : Nat.blt 15 (c2 (3 - pop5 m1) + c2 (3 - pop5 m2) + pt.t4 + pt.eAY + pt.c2I3) = false :=
    Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
  rw [hnb15] at h5; exact nomatch h5

private def evalPtLinInt (csz3 kE0 kE1 kE2 : Nat) (L : PtLin) (pt : NyPt) : Int :=
  let kSubBase := if csz3 == 1 then kE0 + kE1 else kE0 + kE1 + kE2
  Int.ofNat (L.pvP * pt.Pv + L.kETcP * pt.kETc + L.kSubP * (kSubBase - pt.kETc) +
    L.eAYP * pt.eAY + L.baseP * pt.base + L.kE2TcP * pt.kE2Tc +
    L.rvP * pt.Rv + L.c3ExP * pt.c3Ex + L.t4c2P * (pt.t4 + pt.c2I3) + L.y5DefP * pt.y5Def) -
  Int.ofNat (L.pvN * pt.Pv + L.eAYN * pt.eAY)

private lemma int_sub_add (a b c d : Nat) :
    Int.ofNat (a + c) - Int.ofNat (b + d) = (Int.ofNat a - Int.ofNat b) + (Int.ofNat c - Int.ofNat d) := by
  simp only [Int.ofNat_eq_natCast, Nat.cast_add]; omega

private lemma sc_eq_0 (a b w : Nat) : Int.ofNat a - Int.ofNat b = Int.ofNat a - Int.ofNat b + Int.ofNat w * 0 := by
  simp only [Int.mul_zero, Int.add_zero]
private lemma sc_eq_p1 (a b w : Nat) : Int.ofNat (a + w) - Int.ofNat b = Int.ofNat a - Int.ofNat b + Int.ofNat w * 1 := by
  simp only [Int.ofNat_eq_natCast, Nat.cast_add, Int.mul_one]; omega
private lemma sc_eq_n1 (a b w : Nat) : Int.ofNat a - Int.ofNat (b + w) = Int.ofNat a - Int.ofNat b + Int.ofNat w * (-1) := by
  simp only [Int.ofNat_eq_natCast, Nat.cast_add]; omega
private lemma sc_eq_pk (a b w k : Nat) : Int.ofNat (a + k * w) - Int.ofNat b = Int.ofNat a - Int.ofNat b + Int.ofNat w * Int.ofNat k := by
  simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_mul]; rw [Int.mul_comm (↑k) (↑w)]; omega
private lemma sc_eq_nk (a b w k : Nat) : Int.ofNat a - Int.ofNat (b + k * w) = Int.ofNat a - Int.ofNat b + Int.ofNat w * (-Int.ofNat k) := by
  simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_mul, Int.mul_neg]; rw [Int.mul_comm (↑k) (↑w)]; omega
private lemma sc_eq_pn (a b w cp cn : Nat) : Int.ofNat (a + cp * w) - Int.ofNat (b + cn * w) = Int.ofNat a - Int.ofNat b + Int.ofNat w * (Int.ofNat cp - Int.ofNat cn) := by
  simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_mul, Int.mul_sub]; rw [Int.mul_comm (↑cp) (↑w), Int.mul_comm (↑cn) (↑w)]; omega
private lemma sc_eq_pn1 (a b w cp cn1 cn2 : Nat) :
    Int.ofNat (a + cp * w) - Int.ofNat (b + (cn1 + cn2) * w) =
    Int.ofNat a - Int.ofNat b + Int.ofNat w * (Int.ofNat cp - Int.ofNat cn1 - Int.ofNat cn2) := by
  simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_mul, Int.mul_sub, Int.add_mul]
  rw [Int.mul_comm (↑cp) (↑w), Int.mul_comm (↑cn1) (↑w), Int.mul_comm (↑cn2) (↑w)]; omega

private def addPtLin (a b : PtLin) : PtLin :=
  { pvP := a.pvP + b.pvP, pvN := a.pvN + b.pvN, kETcP := a.kETcP + b.kETcP, kSubP := a.kSubP + b.kSubP,
    eAYP := a.eAYP + b.eAYP, eAYN := a.eAYN + b.eAYN, baseP := a.baseP + b.baseP, kE2TcP := a.kE2TcP + b.kE2TcP,
    rvP := a.rvP + b.rvP, c3ExP := a.c3ExP + b.c3ExP, t4c2P := a.t4c2P + b.t4c2P, y5DefP := a.y5DefP + b.y5DefP }

private lemma evalPtLinInt_add (csz3 kE0 kE1 kE2 : Nat) (a b : PtLin) (pt : NyPt) :
    evalPtLinInt csz3 kE0 kE1 kE2 (addPtLin a b) pt =
    evalPtLinInt csz3 kE0 kE1 kE2 a pt + evalPtLinInt csz3 kE0 kE1 kE2 b pt := by
  unfold evalPtLinInt addPtLin; dsimp only
  rw [← int_sub_add]
  have h1 : (a.pvP + b.pvP) * pt.Pv + (a.kETcP + b.kETcP) * pt.kETc +
      (a.kSubP + b.kSubP) * ((if (csz3 == 1) = true then kE0 + kE1 else kE0 + kE1 + kE2) - pt.kETc) +
      (a.eAYP + b.eAYP) * pt.eAY + (a.baseP + b.baseP) * pt.base + (a.kE2TcP + b.kE2TcP) * pt.kE2Tc +
      (a.rvP + b.rvP) * pt.Rv + (a.c3ExP + b.c3ExP) * pt.c3Ex + (a.t4c2P + b.t4c2P) * (pt.t4 + pt.c2I3) +
      (a.y5DefP + b.y5DefP) * pt.y5Def =
      (a.pvP * pt.Pv + a.kETcP * pt.kETc + a.kSubP * ((if (csz3 == 1) = true then kE0 + kE1 else kE0 + kE1 + kE2) - pt.kETc) +
        a.eAYP * pt.eAY + a.baseP * pt.base + a.kE2TcP * pt.kE2Tc +
        a.rvP * pt.Rv + a.c3ExP * pt.c3Ex + a.t4c2P * (pt.t4 + pt.c2I3) + a.y5DefP * pt.y5Def) +
      (b.pvP * pt.Pv + b.kETcP * pt.kETc + b.kSubP * ((if (csz3 == 1) = true then kE0 + kE1 else kE0 + kE1 + kE2) - pt.kETc) +
        b.eAYP * pt.eAY + b.baseP * pt.base + b.kE2TcP * pt.kE2Tc +
        b.rvP * pt.Rv + b.c3ExP * pt.c3Ex + b.t4c2P * (pt.t4 + pt.c2I3) + b.y5DefP * pt.y5Def) := by
    simp only [Nat.add_mul]; omega
  have h2 : (a.pvN + b.pvN) * pt.Pv + (a.eAYN + b.eAYN) * pt.eAY =
      (a.pvN * pt.Pv + a.eAYN * pt.eAY) + (b.pvN * pt.Pv + b.eAYN * pt.eAY) := by
    simp only [Nat.add_mul]; omega
  rw [h1, h2]

private lemma addPtRow_eq_add (nY5 rid wt : Nat) (L : PtLin) :
    addPtRow nY5 rid wt L = addPtLin L (addPtRow nY5 rid wt {}) := by
  unfold addPtRow; cases L
  split <;> (try dsimp only; try split_ifs) <;> simp only [addPtLin, Nat.add_zero, Nat.zero_add]

private lemma addPtRow_spec (csz3 nY5 kE0 kE1 kE2 rid wt : Nat) (L : PtLin) (pt : NyPt) :
    evalPtLinInt csz3 kE0 kE1 kE2 (addPtRow nY5 rid wt L) pt =
    evalPtLinInt csz3 kE0 kE1 kE2 L pt + Int.ofNat wt * ptCoeff csz3 nY5 kE0 kE1 kE2 rid pt := by
  rw [addPtRow_eq_add, evalPtLinInt_add]
  congr 1
  by_cases hmid : ((Nat.ble 8 rid && Nat.ble rid 58) || Nat.ble 124 rid) = true
  · have hcase : (rid ≠ 0 ∧ rid ≠ 1 ∧ rid ≠ 89 ∧ rid ≠ 99 ∧ rid ≠ 104 ∧ rid ≠ 105 ∧ rid ≠ 106 ∧
        rid ≠ 108 ∧ rid ≠ 112 ∧ rid ≠ 113 ∧ rid ≠ 114 ∧ rid ≠ 115 ∧ rid ≠ 119 ∧ rid ≠ 123) := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hmid; omega
    have h1 : addPtRow nY5 rid wt {} = {} := by unfold addPtRow; split <;> first | rfl | omega
    rw [h1]; unfold ptCoeff; rw [if_pos hmid]; simp [evalPtLinInt]
  · by_cases hne : (rid ≠ 0 ∧ rid ≠ 1 ∧ rid ≠ 89 ∧ rid ≠ 99 ∧ rid ≠ 104 ∧ rid ≠ 105 ∧ rid ≠ 106 ∧
        rid ≠ 108 ∧ rid ≠ 112 ∧ rid ≠ 113 ∧ rid ≠ 114 ∧ rid ≠ 115 ∧ rid ≠ 119 ∧ rid ≠ 123)
    · have h1 : addPtRow nY5 rid wt {} = {} := by unfold addPtRow; split <;> first | rfl | omega
      have h2 : ptCoeff csz3 nY5 kE0 kE1 kE2 rid pt = 0 := by
        unfold ptCoeff; rw [if_neg hmid]; dsimp only; split <;> first | rfl | omega
      rw [h1, h2]; simp [evalPtLinInt]
    · unfold addPtRow ptCoeff; rw [if_neg hmid]
      rcases (by omega : rid = 0 ∨ rid = 1 ∨ rid = 89 ∨ rid = 99 ∨ rid = 104 ∨ rid = 105 ∨ rid = 106 ∨
          rid = 108 ∨ rid = 112 ∨ rid = 113 ∨ rid = 114 ∨ rid = 115 ∨ rid = 119 ∨ rid = 123) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        try dsimp only
        try split_ifs
        all_goals
          simp only [*, evalPtLinInt, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero, Nat.zero_mul, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Int.zero_sub, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.mul_zero, Int.mul_neg, Int.mul_add, Int.mul_sub]
          try omega
          try ring

private lemma foldl_addPtRow (csz3 nY5 kE0 kE1 kE2 : Nat) (pt : NyPt) :
    ∀ (ws : List (Nat × Nat)) (L : PtLin),
      evalPtLinInt csz3 kE0 kE1 kE2 (ws.foldl (fun acc p => addPtRow nY5 p.1 p.2 acc) L) pt =
      evalPtLinInt csz3 kE0 kE1 kE2 L pt +
      ws.foldl (fun acc p => acc + Int.ofNat p.2 * ptCoeff csz3 nY5 kE0 kE1 kE2 p.1 pt) 0
  | [], L => by simp
  | p :: ws, L => by
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_addPtRow csz3 nY5 kE0 kE1 kE2 pt ws (addPtRow nY5 p.1 p.2 L), addPtRow_spec,
        foldl_ws_shift (fun r => ptCoeff csz3 nY5 kE0 kE1 kE2 r pt) ws (Int.ofNat p.2 * ptCoeff csz3 nY5 kE0 kE1 kE2 p.1 pt)]
    omega

private lemma ptsAllGe_sound {m1 m2 csz3 ex0 ex1 nY5 kE0 kE1 kE2 pMin pMax mpp mpn : Nat}
    {ptL : PtLin} {pt : NyPt}
    (hall : ptsAllGe m1 m2 csz3 ex0 ex1 nY5 kE0 kE1 kE2 pMin pMax mpp mpn ptL = true)
    (hv : PtValid m1 m2 csz3 ex0 ex1 nY5 kE0 kE1 kE2 pMin pMax pt) :
    Int.ofNat mpp - Int.ofNat mpn ≤ evalPtLinInt csz3 kE0 kE1 kE2 ptL pt := by
  rcases hv with ⟨hk1, hk2, he1, he2, hpmin, hpmax, hp16, hp24, hp2e, hkneed, hc3_1, hc3_2, hr1, hr2, hy5c, hc2b, ht4, hc2i, hy5d, hke2, hbase⟩
  unfold ptsAllGe at hall; dsimp only at hall
  have he15 : pt.eAY ≤ 15 - (c2 (3 - pop5 m1) + c2 (3 - pop5 m2)) := by omega
  have hemax : pt.eAY ≤ minN (15 - (c2 (3 - pop5 m1) + c2 (3 - pop5 m2))) (c2 nY5 - c2 (3 - pop5 m1 - (6 - nY5)) - c2 (3 - pop5 m2 - (6 - nY5))) := by
    rw [minN_eq]; omega
  have hguard : (Nat.blt ((if ex0 == 1 then kE0 else minN kE0 (3 - pop5 m1 + 1)) +
      (if ex1 == 1 then kE1 else minN kE1 (3 - pop5 m2 + 1)) + (if csz3 == 1 then 0 else kE2))
      (3 - pop5 m1 - (6 - nY5) + (3 - pop5 m2 - (6 - nY5))) ||
      Nat.blt (minN (15 - (c2 (3 - pop5 m1) + c2 (3 - pop5 m2))) (c2 nY5 - c2 (3 - pop5 m1 - (6 - nY5)) - c2 (3 - pop5 m2 - (6 - nY5)))) ((nY5 + 1) / 2) ||
      Nat.blt pMax pMin) = false := by
    simp only [Bool.or_eq_false_iff]; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> exact Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
  rw [hguard, if_neg (by decide)] at hall
  have h1 := rangeAll_eq_true hall pt.kETc hk1 hk2
  have hrv4 : ptL.rvP * 4 ≤ ptL.rvP * pt.Rv := Nat.mul_le_mul_left _ hr1
  have hc3m : (if csz3 == 1 then 0 else ptL.c3ExP) ≤ ptL.c3ExP * pt.c3Ex := by
    split_ifs with hc1
    · exact Nat.zero_le _
    · have hc3_ge1 : 1 ≤ pt.c3Ex := by simp only [hc1, ↓reduceIte] at hc3_1; exact hc3_1
      calc ptL.c3ExP = ptL.c3ExP * 1 := (Nat.mul_one _).symm
        _ ≤ ptL.c3ExP * pt.c3Ex := Nat.mul_le_mul_left _ hc3_ge1
  have hbase_le : maxN (2 * ((nY5 + 1) / 2) + (kE0 + kE1 + kE2 - pt.kETc)) (4 * (kE0 + kE1 + kE2) + 2 * (nY5 - (kE0 + kE1 + kE2))) ≤ pt.base := by
    rw [hbase]; simp only [maxN_eq]; omega
  have hpLo0 : maxN pMin (if Nat.blt 0 (5 - nY5) then pt.kETc * (5 - nY5) else 0) ≤ pt.Pv := by
    simp only [maxN_eq]
    by_cases hnp : Nat.blt 0 (5 - nY5) = true
    · rw [if_pos hnp]; have := hkneed (Nat.blt_eq.mp hnp); omega
    · rw [if_neg hnp]; omega
  have hpHi0 : pt.Pv ≤ minN pMax (minN 16 (24 - 2 * ((nY5 + 1) / 2))) := by simp only [minN_eq]; omega
  by_cases hskip1 : Nat.ble (mpp + ptL.eAYN * minN (15 - (c2 (3 - pop5 m1) + c2 (3 - pop5 m2))) (c2 nY5 - c2 (3 - pop5 m1 - (6 - nY5)) - c2 (3 - pop5 m2 - (6 - nY5))) + ptL.pvN * minN pMax (minN 16 (24 - 2 * ((nY5 + 1) / 2))))
      (mpn + (ptL.kETcP * pt.kETc + ptL.kSubP * ((if csz3 == 1 then kE0 + kE1 else kE0 + kE1 + kE2) - pt.kETc) + ptL.kE2TcP * (pt.kETc - (if ex0 == 1 then kE0 else minN kE0 (3 - pop5 m1 + 1)) - (if ex1 == 1 then kE1 else minN kE1 (3 - pop5 m2 + 1)))) +
        ptL.eAYP * ((nY5 + 1) / 2) + ptL.baseP * maxN (2 * ((nY5 + 1) / 2) + (kE0 + kE1 + kE2 - pt.kETc)) (4 * (kE0 + kE1 + kE2) + 2 * (nY5 - (kE0 + kE1 + kE2))) +
        ptL.pvP * maxN pMin (if Nat.blt 0 (5 - nY5) then pt.kETc * (5 - nY5) else 0) + ptL.rvP * 4 + (if csz3 == 1 then 0 else ptL.c3ExP)) = true
  · have hle := Nat.le_of_ble_eq_true hskip1
    have hme1 := Nat.mul_le_mul_left ptL.eAYN hemax
    have hme2 := Nat.mul_le_mul_left ptL.eAYP he1
    have hmb := Nat.mul_le_mul_left ptL.baseP hbase_le
    have hmp1 := Nat.mul_le_mul_left ptL.pvN hpHi0
    have hmp2 := Nat.mul_le_mul_left ptL.pvP hpLo0
    unfold evalPtLinInt; rw [hke2]; simp only [Int.ofNat_eq_natCast]; omega
  · rw [if_neg hskip1] at h1
    have h2 := rangeAll_eq_true h1 pt.eAY he1 hemax
    have hpLo : maxN pMin (maxN (4 * pt.kETc + 3 * (kE0 + kE1 + kE2 - pt.kETc) + 2 * (nY5 - (kE0 + kE1 + kE2)) - 2 * pt.eAY)
        (if Nat.blt 0 (5 - nY5) then pt.kETc * (5 - nY5) else 0)) ≤ pt.Pv := by
      simp only [maxN_eq]
      by_cases hnp : Nat.blt 0 (5 - nY5) = true
      · rw [if_pos hnp]; have := hkneed (Nat.blt_eq.mp hnp); omega
      · rw [if_neg hnp]; omega
    have hpHi : pt.Pv ≤ minN pMax (minN 16 (24 - 2 * pt.eAY)) := by simp only [minN_eq]; omega
    have hnb_p : Nat.blt (minN pMax (minN 16 (24 - 2 * pt.eAY))) (maxN pMin (maxN (4 * pt.kETc + 3 * (kE0 + kE1 + kE2 - pt.kETc) + 2 * (nY5 - (kE0 + kE1 + kE2)) - 2 * pt.eAY) (if Nat.blt 0 (5 - nY5) then pt.kETc * (5 - nY5) else 0))) = false :=
      Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
    rw [hnb_p, if_neg (by decide)] at h2
    by_cases hskip2 : Nat.ble (mpp + ptL.eAYN * pt.eAY + ptL.pvN * minN pMax (minN 16 (24 - 2 * pt.eAY)))
        (mpn + (ptL.kETcP * pt.kETc + ptL.kSubP * ((if csz3 == 1 then kE0 + kE1 else kE0 + kE1 + kE2) - pt.kETc) + ptL.kE2TcP * (pt.kETc - (if ex0 == 1 then kE0 else minN kE0 (3 - pop5 m1 + 1)) - (if ex1 == 1 then kE1 else minN kE1 (3 - pop5 m2 + 1))) +
          ptL.eAYP * pt.eAY + ptL.baseP * maxN (2 * pt.eAY + (kE0 + kE1 + kE2 - pt.kETc)) (4 * (kE0 + kE1 + kE2) + 2 * (nY5 - (kE0 + kE1 + kE2)))) +
          ptL.pvP * maxN pMin (maxN (4 * pt.kETc + 3 * (kE0 + kE1 + kE2 - pt.kETc) + 2 * (nY5 - (kE0 + kE1 + kE2)) - 2 * pt.eAY) (if Nat.blt 0 (5 - nY5) then pt.kETc * (5 - nY5) else 0)) + ptL.rvP * 4 + (if csz3 == 1 then 0 else ptL.c3ExP)) = true
    · have hle := Nat.le_of_ble_eq_true hskip2
      have hmp1 := Nat.mul_le_mul_left ptL.pvN hpHi
      have hmp2 := Nat.mul_le_mul_left ptL.pvP hpLo
      unfold evalPtLinInt; rw [hke2, hbase]; simp only [Int.ofNat_eq_natCast]; omega
    · rw [if_neg hskip2] at h2
      have h3 := rangeAll_eq_true h2 pt.Pv hpLo hpHi
      have h4 := rangeAll_eq_true h3 pt.c3Ex hc3_1 hc3_2
      have hc2i_nb : Nat.blt 15 (c2 (3 - pop5 m1) + c2 (3 - pop5 m2) + pt.eAY + (if Nat.blt 0 pt.c3Ex && Nat.blt 0 (pt.kETc - (if ex0 == 1 then kE0 else minN kE0 (3 - pop5 m1 + 1)) - (if ex1 == 1 then kE1 else minN kE1 (3 - pop5 m2 + 1))) then minC2Bal pt.c3Ex (pt.kETc - (if ex0 == 1 then kE0 else minN kE0 (3 - pop5 m1 + 1)) - (if ex1 == 1 then kE1 else minN kE1 (3 - pop5 m2 + 1))) else 0)) = false := by
        rw [← hc2i]; exact Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
      rw [hc2i_nb, if_neg (by decide)] at h4
      rw [← hc2i] at h4
      by_cases hskip3 : Nat.ble (mpp + (ptL.eAYN * pt.eAY + ptL.pvN * pt.Pv))
          (mpn + (ptL.kETcP * pt.kETc + ptL.kSubP * ((if csz3 == 1 then kE0 + kE1 else kE0 + kE1 + kE2) - pt.kETc) + ptL.kE2TcP * (pt.kETc - (if ex0 == 1 then kE0 else minN kE0 (3 - pop5 m1 + 1)) - (if ex1 == 1 then kE1 else minN kE1 (3 - pop5 m2 + 1))) +
            ptL.eAYP * pt.eAY + ptL.baseP * maxN (2 * pt.eAY + (kE0 + kE1 + kE2 - pt.kETc)) (4 * (kE0 + kE1 + kE2) + 2 * (nY5 - (kE0 + kE1 + kE2))) + ptL.pvP * pt.Pv + ptL.c3ExP * pt.c3Ex + ptL.t4c2P * pt.c2I3) + ptL.rvP * 4) = true
      · have hle := Nat.le_of_ble_eq_true hskip3
        have hrv := Nat.mul_le_mul_left ptL.rvP hr1
        unfold evalPtLinInt; rw [hke2, hbase, Nat.mul_add ptL.t4c2P]; simp only [Int.ofNat_eq_natCast]; omega
      · rw [if_neg hskip3] at h4
        have h5 := rangeAll_eq_true h4 pt.Rv hr1 hr2
        have hy5_nb : (Nat.blt (if pt.eAY == c2 nY5 then minN pt.Rv (4 * nY5 - maxN (2 * pt.eAY) (4 * pt.kETc + 3 * (kE0 + kE1 + kE2 - pt.kETc) + 2 * (nY5 - (kE0 + kE1 + kE2)))) else 4 * nY5 - maxN (2 * pt.eAY) (4 * pt.kETc + 3 * (kE0 + kE1 + kE2 - pt.kETc) + 2 * (nY5 - (kE0 + kE1 + kE2)))) (24 - pt.Pv - 2 * pt.eAY) &&
            Nat.blt (c2 (6 - nY5)) (minC2Bal pt.Rv (24 - pt.Pv - 2 * pt.eAY - (if pt.eAY == c2 nY5 then minN pt.Rv (4 * nY5 - maxN (2 * pt.eAY) (4 * pt.kETc + 3 * (kE0 + kE1 + kE2 - pt.kETc) + 2 * (nY5 - (kE0 + kE1 + kE2)))) else 4 * nY5 - maxN (2 * pt.eAY) (4 * pt.kETc + 3 * (kE0 + kE1 + kE2 - pt.kETc) + 2 * (nY5 - (kE0 + kE1 + kE2))))))) = false := by
          rw [Bool.and_eq_false_iff]
          by_cases hlt : (if pt.eAY == c2 nY5 then minN pt.Rv (4 * nY5 - maxN (2 * pt.eAY) (4 * pt.kETc + 3 * (kE0 + kE1 + kE2 - pt.kETc) + 2 * (nY5 - (kE0 + kE1 + kE2)))) else 4 * nY5 - maxN (2 * pt.eAY) (4 * pt.kETc + 3 * (kE0 + kE1 + kE2 - pt.kETc) + 2 * (nY5 - (kE0 + kE1 + kE2)))) < 24 - pt.Pv - 2 * pt.eAY
          · right; have := hy5c hlt; exact Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
          · left; exact Bool.eq_false_iff.mpr fun h => hlt (Nat.blt_eq.mp h)
        rw [hy5_nb, if_neg (by decide)] at h5
        rw [← ht4] at h5
        have hnb15 : Nat.blt 15 (c2 (3 - pop5 m1) + c2 (3 - pop5 m2) + pt.t4 + pt.eAY + pt.c2I3) = false :=
          Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
        rw [hnb15, if_neg (by decide)] at h5
        have hle := Nat.le_of_ble_eq_true h5
        unfold evalPtLinInt; rw [hke2, hbase, hy5d, Nat.mul_add ptL.t4c2P]; simp only [Int.ofNat_eq_natCast]; omega

private def evalWLinInt (nY5 kE0 kE1 kE2 : Nat) (L : WLin) (o : NyWOpt) : Int :=
  let n0 := nY5 - (kE0 + kE1 + kE2)
  Int.ofNat (L.pP * o.p + L.pd0P * o.pd0 + L.ruP * o.ru +
    L.f2P * o.f2 + L.f3P * o.f3 + L.f4P * o.f4 +
    L.rNaP * (o.r + o.na) + L.dwP * o.dw +
    (if bit o.u 0 then 0 else L.u0FP * o.dw) +
    (if bit o.u 1 then 0 else L.u1FP * o.dw) +
    (if bit o.u 2 then 0 else L.u2FP * o.dw) +
    (if Nat.ble o.uh 3 then L.uh3P * o.dw else 0) +
    (if Nat.ble o.pt 6 then L.pt6P * o.dw else 0) +
    L.c0vP * o.c0v + L.c1vP * o.c1v + L.c2vP * o.c2v +
    L.pdAP * o.pdA + L.nwP * o.nw) -
  Int.ofNat (L.pN * o.p + L.dwN * o.dw +
    (if Nat.ble 1 o.dw then L.dw1N else 0) +
    (if bit o.u 0 then L.u0TN * o.dw + L.u0T1N else 0) +
    (if bit o.u 1 then L.u1TN * o.dw + L.u1T1N else 0) +
    (if bit o.u 2 then L.u2TN * o.dw + L.u2T1N else 0) +
    (if Nat.ble 4 o.uh then L.uh4N * o.dw else 0) +
    (if Nat.ble 8 o.pt then L.pt8N * o.dw else 0) +
    (if o.p == 0 then L.ct0N * ctOf nY5 kE0 kE1 kE2 o + L.minChN * minN (ctOf nY5 kE0 kE1 kE2 o) o.ch
     else L.ctPosN * ctOf nY5 kE0 kE1 kE2 o + L.cnPosN * cnOf n0 o + L.maxPN * maxN nY5 o.p) +
    L.cnAllN * cnOf n0 o + L.mtSlackN * o.mtSlack + L.rmN * o.rm +
    L.w012u3N * o.w012u3 + L.mt0N * o.mt0)

private lemma flatWGe_sound {nY5 kE0 kE1 kE2 mp mn : Nat} {L : WLin} {o : NyWOpt}
    (h : flatWGe nY5 kE0 kE1 kE2 (nY5 - (kE0 + kE1 + kE2)) mp mn L o = true) :
    Int.ofNat mp - Int.ofNat mn ≤ evalWLinInt nY5 kE0 kE1 kE2 L o := by
  unfold flatWGe at h; unfold evalWLinInt
  have hle := Nat.le_of_ble_eq_true h
  simp only [Int.ofNat_eq_natCast] at *; omega

private lemma p_zero_iff_not_blt (p : Nat) : (p == 0) = !Nat.blt 0 p := by
  cases p <;> rfl

private lemma blt3_iff_not_ble3 (w : Nat) : Nat.blt w 3 = !Nat.ble 3 w := by
  cases w with | zero => rfl | succ w1 => cases w1 with | zero => rfl | succ w2 => cases w2 <;> rfl

private def addWLin (a b : WLin) : WLin :=
  { pP := a.pP + b.pP, pN := a.pN + b.pN, pd0P := a.pd0P + b.pd0P, ruP := a.ruP + b.ruP,
    f2P := a.f2P + b.f2P, f3P := a.f3P + b.f3P, f4P := a.f4P + b.f4P, rNaP := a.rNaP + b.rNaP,
    dwP := a.dwP + b.dwP, dwN := a.dwN + b.dwN, dw1N := a.dw1N + b.dw1N,
    u0TN := a.u0TN + b.u0TN, u0FP := a.u0FP + b.u0FP, u0T1N := a.u0T1N + b.u0T1N,
    u1TN := a.u1TN + b.u1TN, u1FP := a.u1FP + b.u1FP, u1T1N := a.u1T1N + b.u1T1N,
    u2TN := a.u2TN + b.u2TN, u2FP := a.u2FP + b.u2FP, u2T1N := a.u2T1N + b.u2T1N,
    uh3P := a.uh3P + b.uh3P, uh4N := a.uh4N + b.uh4N, pt6P := a.pt6P + b.pt6P, pt8N := a.pt8N + b.pt8N,
    c0vP := a.c0vP + b.c0vP, c1vP := a.c1vP + b.c1vP, c2vP := a.c2vP + b.c2vP,
    ct0N := a.ct0N + b.ct0N, ctPosN := a.ctPosN + b.ctPosN, cnPosN := a.cnPosN + b.cnPosN,
    cnAllN := a.cnAllN + b.cnAllN, maxPN := a.maxPN + b.maxPN, minChN := a.minChN + b.minChN,
    mtSlackN := a.mtSlackN + b.mtSlackN, rmN := a.rmN + b.rmN, w012u3N := a.w012u3N + b.w012u3N,
    pdAP := a.pdAP + b.pdAP, nwP := a.nwP + b.nwP, mt0N := a.mt0N + b.mt0N }

private lemma ite_zero_add (c : Bool) (x y : Nat) :
    (if c then 0 else x + y) = (if c then 0 else x) + (if c then 0 else y) := by cases c <;> rfl

private lemma ite_add_zero (c : Bool) (x y : Nat) :
    (if c then x + y else 0) = (if c then x else 0) + (if c then y else 0) := by cases c <;> rfl

private lemma ite_pair_zero (c : Bool) (x1 y1 x2 y2 : Nat) :
    (if c then (x1 + y1) + (x2 + y2) else 0) = (if c then x1 + x2 else 0) + (if c then y1 + y2 else 0) := by
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private lemma ite_p0_split (c : Bool) (a1 b1 a2 b2 c1 d1 c2 d2 c3 d3 : Nat) :
    (if c then (a1 + b1) + (a2 + b2) else (c1 + d1) + (c2 + d2) + (c3 + d3)) =
    (if c then a1 + a2 else c1 + c2 + c3) + (if c then b1 + b2 else d1 + d2 + d3) := by
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private lemma evalWLinInt_add (nY5 kE0 kE1 kE2 : Nat) (a b : WLin) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 (addWLin a b) o =
    evalWLinInt nY5 kE0 kE1 kE2 a o + evalWLinInt nY5 kE0 kE1 kE2 b o := by
  unfold evalWLinInt addWLin; dsimp only
  rw [← int_sub_add]
  have hp :
      (a.pP + b.pP) * o.p + (a.pd0P + b.pd0P) * o.pd0 + (a.ruP + b.ruP) * o.ru +
      (a.f2P + b.f2P) * o.f2 + (a.f3P + b.f3P) * o.f3 + (a.f4P + b.f4P) * o.f4 +
      (a.rNaP + b.rNaP) * (o.r + o.na) + (a.dwP + b.dwP) * o.dw +
      (if bit o.u 0 = true then 0 else (a.u0FP + b.u0FP) * o.dw) +
      (if bit o.u 1 = true then 0 else (a.u1FP + b.u1FP) * o.dw) +
      (if bit o.u 2 = true then 0 else (a.u2FP + b.u2FP) * o.dw) +
      (if Nat.ble o.uh 3 = true then (a.uh3P + b.uh3P) * o.dw else 0) +
      (if Nat.ble o.pt 6 = true then (a.pt6P + b.pt6P) * o.dw else 0) +
      (a.c0vP + b.c0vP) * o.c0v + (a.c1vP + b.c1vP) * o.c1v + (a.c2vP + b.c2vP) * o.c2v +
      (a.pdAP + b.pdAP) * o.pdA + (a.nwP + b.nwP) * o.nw =
      (a.pP * o.p + a.pd0P * o.pd0 + a.ruP * o.ru + a.f2P * o.f2 + a.f3P * o.f3 + a.f4P * o.f4 +
       a.rNaP * (o.r + o.na) + a.dwP * o.dw +
       (if bit o.u 0 = true then 0 else a.u0FP * o.dw) + (if bit o.u 1 = true then 0 else a.u1FP * o.dw) +
       (if bit o.u 2 = true then 0 else a.u2FP * o.dw) + (if Nat.ble o.uh 3 = true then a.uh3P * o.dw else 0) +
       (if Nat.ble o.pt 6 = true then a.pt6P * o.dw else 0) + a.c0vP * o.c0v + a.c1vP * o.c1v +
       a.c2vP * o.c2v + a.pdAP * o.pdA + a.nwP * o.nw) +
      (b.pP * o.p + b.pd0P * o.pd0 + b.ruP * o.ru + b.f2P * o.f2 + b.f3P * o.f3 + b.f4P * o.f4 +
       b.rNaP * (o.r + o.na) + b.dwP * o.dw +
       (if bit o.u 0 = true then 0 else b.u0FP * o.dw) + (if bit o.u 1 = true then 0 else b.u1FP * o.dw) +
       (if bit o.u 2 = true then 0 else b.u2FP * o.dw) + (if Nat.ble o.uh 3 = true then b.uh3P * o.dw else 0) +
       (if Nat.ble o.pt 6 = true then b.pt6P * o.dw else 0) + b.c0vP * o.c0v + b.c1vP * o.c1v +
       b.c2vP * o.c2v + b.pdAP * o.pdA + b.nwP * o.nw) := by
    simp only [Nat.add_mul, ite_zero_add, ite_add_zero]; ac_rfl
  have hn :
      (a.pN + b.pN) * o.p + (a.dwN + b.dwN) * o.dw +
      (if Nat.ble 1 o.dw = true then a.dw1N + b.dw1N else 0) +
      (if bit o.u 0 = true then (a.u0TN + b.u0TN) * o.dw + (a.u0T1N + b.u0T1N) else 0) +
      (if bit o.u 1 = true then (a.u1TN + b.u1TN) * o.dw + (a.u1T1N + b.u1T1N) else 0) +
      (if bit o.u 2 = true then (a.u2TN + b.u2TN) * o.dw + (a.u2T1N + b.u2T1N) else 0) +
      (if Nat.ble 4 o.uh = true then (a.uh4N + b.uh4N) * o.dw else 0) +
      (if Nat.ble 8 o.pt = true then (a.pt8N + b.pt8N) * o.dw else 0) +
      (if (o.p == 0) = true then (a.ct0N + b.ct0N) * ctOf nY5 kE0 kE1 kE2 o + (a.minChN + b.minChN) * minN (ctOf nY5 kE0 kE1 kE2 o) o.ch
       else (a.ctPosN + b.ctPosN) * ctOf nY5 kE0 kE1 kE2 o + (a.cnPosN + b.cnPosN) * cnOf (nY5 - (kE0 + kE1 + kE2)) o + (a.maxPN + b.maxPN) * maxN nY5 o.p) +
      (a.cnAllN + b.cnAllN) * cnOf (nY5 - (kE0 + kE1 + kE2)) o + (a.mtSlackN + b.mtSlackN) * o.mtSlack +
      (a.rmN + b.rmN) * o.rm + (a.w012u3N + b.w012u3N) * o.w012u3 + (a.mt0N + b.mt0N) * o.mt0 =
      (a.pN * o.p + a.dwN * o.dw + (if Nat.ble 1 o.dw = true then a.dw1N else 0) +
       (if bit o.u 0 = true then a.u0TN * o.dw + a.u0T1N else 0) +
       (if bit o.u 1 = true then a.u1TN * o.dw + a.u1T1N else 0) +
       (if bit o.u 2 = true then a.u2TN * o.dw + a.u2T1N else 0) +
       (if Nat.ble 4 o.uh = true then a.uh4N * o.dw else 0) + (if Nat.ble 8 o.pt = true then a.pt8N * o.dw else 0) +
       (if (o.p == 0) = true then a.ct0N * ctOf nY5 kE0 kE1 kE2 o + a.minChN * minN (ctOf nY5 kE0 kE1 kE2 o) o.ch
        else a.ctPosN * ctOf nY5 kE0 kE1 kE2 o + a.cnPosN * cnOf (nY5 - (kE0 + kE1 + kE2)) o + a.maxPN * maxN nY5 o.p) +
       a.cnAllN * cnOf (nY5 - (kE0 + kE1 + kE2)) o + a.mtSlackN * o.mtSlack + a.rmN * o.rm + a.w012u3N * o.w012u3 + a.mt0N * o.mt0) +
      (b.pN * o.p + b.dwN * o.dw + (if Nat.ble 1 o.dw = true then b.dw1N else 0) +
       (if bit o.u 0 = true then b.u0TN * o.dw + b.u0T1N else 0) +
       (if bit o.u 1 = true then b.u1TN * o.dw + b.u1T1N else 0) +
       (if bit o.u 2 = true then b.u2TN * o.dw + b.u2T1N else 0) +
       (if Nat.ble 4 o.uh = true then b.uh4N * o.dw else 0) + (if Nat.ble 8 o.pt = true then b.pt8N * o.dw else 0) +
       (if (o.p == 0) = true then b.ct0N * ctOf nY5 kE0 kE1 kE2 o + b.minChN * minN (ctOf nY5 kE0 kE1 kE2 o) o.ch
        else b.ctPosN * ctOf nY5 kE0 kE1 kE2 o + b.cnPosN * cnOf (nY5 - (kE0 + kE1 + kE2)) o + b.maxPN * maxN nY5 o.p) +
       b.cnAllN * cnOf (nY5 - (kE0 + kE1 + kE2)) o + b.mtSlackN * o.mtSlack + b.rmN * o.rm + b.w012u3N * o.w012u3 + b.mt0N * o.mt0) := by
    simp only [Nat.add_mul, ite_p0_split, ite_add_zero]; ac_rfl
  rw [hp, hn]

private lemma addWRow_eq_add (forbE csz3 nY5 w rid wt : Nat) (L : WLin) :
    addWRow forbE csz3 nY5 w rid wt L = addWLin L (addWRow forbE csz3 nY5 w rid wt {}) := by
  unfold addWRow; cases L
  by_cases h14 : (Nat.ble 14 rid && Nat.ble rid 38) = true
  · rw [if_pos h14, if_pos h14]; dsimp only; split_ifs <;> simp only [addWLin, Nat.add_zero, Nat.zero_add]
  · rw [if_neg h14, if_neg h14]
    by_cases h42 : (Nat.ble 42 rid && Nat.ble rid 56) = true
    · rw [if_pos h42, if_pos h42]; dsimp only; split_ifs <;> simp only [addWLin, Nat.add_zero, Nat.zero_add]
    · rw [if_neg h42, if_neg h42]
      by_cases h124 : (Nat.ble 124 rid && Nat.ble rid 133) = true
      · rw [if_pos h124, if_pos h124]; dsimp only; split_ifs <;> simp only [addWLin, Nat.add_zero, Nat.zero_add]
      · rw [if_neg h124, if_neg h124]
        split <;> (try dsimp only; try split_ifs) <;> simp only [addWLin, Nat.add_zero, Nat.zero_add]

private lemma int_ofNat_0 : Int.ofNat 0 = 0 := rfl

private lemma ew_zero (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 {} o = Int.ofNat wt * 0 := by
  simp only [evalWLinInt, Nat.zero_mul, Nat.zero_add, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Int.mul_zero]

private lemma ew_zero0 (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 {} o = Int.ofNat wt * Int.ofNat 0 := ew_zero nY5 kE0 kE1 kE2 wt o

private lemma ew_pP (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with pP := ({} : WLin).pP + wt } o = Int.ofNat wt * Int.ofNat o.p := by
  simp only [evalWLinInt, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Nat.cast_mul]

private lemma ew_pN (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with pN := ({} : WLin).pN + wt } o = Int.ofNat wt * (-Int.ofNat o.p) := by
  simp only [evalWLinInt, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Int.zero_sub, Nat.cast_mul, Int.mul_neg]

private lemma ew_pd0P (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with pd0P := ({} : WLin).pd0P + wt } o = Int.ofNat wt * Int.ofNat o.pd0 := by
  simp only [evalWLinInt, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Nat.cast_mul]

private lemma ew_ruP (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with ruP := ({} : WLin).ruP + wt } o = Int.ofNat wt * Int.ofNat o.ru := by
  simp only [evalWLinInt, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Nat.cast_mul]

private lemma ew_f2P (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with f2P := ({} : WLin).f2P + wt } o = Int.ofNat wt * Int.ofNat o.f2 := by
  simp only [evalWLinInt, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Nat.cast_mul]

private lemma ew_f3P (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with f3P := ({} : WLin).f3P + wt } o = Int.ofNat wt * Int.ofNat o.f3 := by
  simp only [evalWLinInt, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Nat.cast_mul]

private lemma ew_f4P (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with f4P := ({} : WLin).f4P + wt } o = Int.ofNat wt * Int.ofNat o.f4 := by
  simp only [evalWLinInt, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Nat.cast_mul]

private lemma ew_rNaP (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with rNaP := ({} : WLin).rNaP + wt } o = Int.ofNat wt * Int.ofNat (o.r + o.na) := by
  simp only [evalWLinInt, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Nat.cast_mul]

private lemma ew_dwP (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with dwP := ({} : WLin).dwP + wt } o = Int.ofNat wt * Int.ofNat o.dw := by
  simp only [evalWLinInt, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Nat.cast_mul]

private lemma ew_dwN (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with dwN := ({} : WLin).dwN + wt } o = Int.ofNat wt * (-Int.ofNat o.dw) := by
  simp only [evalWLinInt, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Int.zero_sub, Nat.cast_mul, Int.mul_neg]

private lemma ew_dw1N (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with dw1N := ({} : WLin).dw1N + wt } o =
    Int.ofNat wt * (if Nat.ble 1 o.dw then -1 else 0) := by
  cases hd : Nat.ble 1 o.dw <;>
    simp only [evalWLinInt, hd, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Int.zero_sub, Int.mul_zero, Int.mul_neg, Int.mul_one]

private lemma ew_u0FP (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with u0FP := ({} : WLin).u0FP + wt } o =
    Int.ofNat wt * (if !bit o.u 0 then Int.ofNat o.dw else 0) := by
  cases h : bit o.u 0 <;>
    simp only [evalWLinInt, h, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Nat.cast_mul, Int.mul_zero]

private lemma ew_u0T1N (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with u0T1N := ({} : WLin).u0T1N + wt } o =
    Int.ofNat wt * (if bit o.u 0 then -1 else 0) := by
  cases h : bit o.u 0 <;>
    simp only [evalWLinInt, h, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Int.zero_sub, Int.mul_zero, Int.mul_neg, Int.mul_one]

private lemma ew_u1FP (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with u1FP := ({} : WLin).u1FP + wt } o =
    Int.ofNat wt * (if !bit o.u 1 then Int.ofNat o.dw else 0) := by
  cases h : bit o.u 1 <;>
    simp only [evalWLinInt, h, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Nat.cast_mul, Int.mul_zero]

private lemma ew_u1T1N (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with u1T1N := ({} : WLin).u1T1N + wt } o =
    Int.ofNat wt * (if bit o.u 1 then -1 else 0) := by
  cases h : bit o.u 1 <;>
    simp only [evalWLinInt, h, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Int.zero_sub, Int.mul_zero, Int.mul_neg, Int.mul_one]

private lemma ew_u2FP (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with u2FP := ({} : WLin).u2FP + wt } o =
    Int.ofNat wt * (if !bit o.u 2 then Int.ofNat o.dw else 0) := by
  cases h : bit o.u 2 <;>
    simp only [evalWLinInt, h, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Nat.cast_mul, Int.mul_zero]

private lemma ew_u2T1N (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with u2T1N := ({} : WLin).u2T1N + wt } o =
    Int.ofNat wt * (if bit o.u 2 then -1 else 0) := by
  cases h : bit o.u 2 <;>
    simp only [evalWLinInt, h, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Int.zero_sub, Int.mul_zero, Int.mul_neg, Int.mul_one]

private lemma ew_u0 (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with u0TN := ({} : WLin).u0TN + wt, u0FP := ({} : WLin).u0FP + wt } o =
    Int.ofNat wt * (if bit o.u 0 then -Int.ofNat o.dw else Int.ofNat o.dw) := by
  cases h : bit o.u 0 <;>
    simp only [evalWLinInt, h, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Int.zero_sub, Nat.cast_mul, Int.mul_neg]

private lemma ew_u1 (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with u1TN := ({} : WLin).u1TN + wt, u1FP := ({} : WLin).u1FP + wt } o =
    Int.ofNat wt * (if bit o.u 1 then -Int.ofNat o.dw else Int.ofNat o.dw) := by
  cases h : bit o.u 1 <;>
    simp only [evalWLinInt, h, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Int.zero_sub, Nat.cast_mul, Int.mul_neg]

private lemma ew_u2 (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with u2TN := ({} : WLin).u2TN + wt, u2FP := ({} : WLin).u2FP + wt } o =
    Int.ofNat wt * (if bit o.u 2 then -Int.ofNat o.dw else Int.ofNat o.dw) := by
  cases h : bit o.u 2 <;>
    simp only [evalWLinInt, h, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Int.zero_sub, Nat.cast_mul, Int.mul_neg]

private lemma ew_uh (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with uh3P := ({} : WLin).uh3P + wt, uh4N := ({} : WLin).uh4N + wt } o =
    Int.ofNat wt * (if Nat.ble o.uh 3 then Int.ofNat o.dw else if Nat.ble 4 o.uh then -Int.ofNat o.dw else 0) := by
  have huh : Nat.ble o.uh 3 = !Nat.ble 4 o.uh := by
    cases o.uh with | zero => rfl | succ n1 => cases n1 with | zero => rfl | succ n2 => cases n2 with | zero => rfl | succ n3 => cases n3 <;> rfl
  cases h : Nat.ble 4 o.uh <;>
    simp only [evalWLinInt, huh, h, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Int.zero_sub, Nat.cast_mul, Int.mul_neg]

private lemma ew_pt (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with pt6P := ({} : WLin).pt6P + wt, pt8N := ({} : WLin).pt8N + wt } o =
    Int.ofNat wt * (if Nat.ble o.pt 6 then Int.ofNat o.dw else if Nat.ble 8 o.pt then -Int.ofNat o.dw else 0) := by
  cases hp6 : Nat.ble o.pt 6
  · cases hp8 : Nat.ble 8 o.pt <;>
      simp only [evalWLinInt, hp6, hp8, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Int.zero_sub, Nat.cast_mul, Int.mul_zero, Int.mul_neg]
  · have hp8 : Nat.ble 8 o.pt = false := by
      simp only [Nat.ble_eq] at hp6; exact Bool.eq_false_iff.mpr fun h2 => by simp only [Nat.ble_eq] at h2; omega
    simp only [evalWLinInt, hp6, hp8, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Nat.cast_mul]

private lemma ew_c0vP (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with c0vP := ({} : WLin).c0vP + wt } o = Int.ofNat wt * Int.ofNat o.c0v := by
  simp only [evalWLinInt, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Nat.cast_mul]

private lemma ew_c1vP (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with c1vP := ({} : WLin).c1vP + wt } o = Int.ofNat wt * Int.ofNat o.c1v := by
  simp only [evalWLinInt, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Nat.cast_mul]

private lemma ew_c2vP (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with c2vP := ({} : WLin).c2vP + wt } o = Int.ofNat wt * Int.ofNat o.c2v := by
  simp only [evalWLinInt, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Nat.cast_mul]

private lemma ew_ct0N (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with ct0N := ({} : WLin).ct0N + wt } o =
    Int.ofNat wt * (if o.p == 0 then -Int.ofNat (ctOf nY5 kE0 kE1 kE2 o) else 0) := by
  cases hp : (o.p == 0) <;>
    simp only [evalWLinInt, hp, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Int.zero_sub, Nat.cast_mul, Int.mul_zero, Int.mul_neg]

private lemma ew_cnPosN (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with cnPosN := ({} : WLin).cnPosN + wt } o =
    Int.ofNat wt * (if Nat.blt 0 o.p then -Int.ofNat (cnOf (nY5 - (kE0 + kE1 + kE2)) o) else 0) := by
  have hpz := p_zero_iff_not_blt o.p
  cases hp : Nat.blt 0 o.p <;>
    simp only [evalWLinInt, hpz, hp, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Int.zero_sub, Nat.cast_mul, Int.mul_zero, Int.mul_neg]

private lemma ew_cnAllN (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with cnAllN := ({} : WLin).cnAllN + wt } o =
    Int.ofNat wt * (-Int.ofNat (cnOf (nY5 - (kE0 + kE1 + kE2)) o)) := by
  simp only [evalWLinInt, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Int.zero_sub, Nat.cast_mul, Int.mul_neg]

private lemma ew_cnPos_rNa (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with cnPosN := ({} : WLin).cnPosN + wt, rNaP := ({} : WLin).rNaP + wt } o =
    Int.ofNat wt * ((if Nat.blt 0 o.p then -Int.ofNat (cnOf (nY5 - (kE0 + kE1 + kE2)) o) else 0) + Int.ofNat (o.r + o.na)) := by
  have hpz := p_zero_iff_not_blt o.p
  cases hp : Nat.blt 0 o.p <;>
    (simp only [evalWLinInt, hpz, hp, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Int.zero_sub, Int.zero_add, Nat.cast_add, Nat.cast_mul, Int.mul_neg, Int.mul_add]; try omega)

private lemma ew_ctPosN (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with ctPosN := ({} : WLin).ctPosN + wt } o =
    Int.ofNat wt * (if Nat.blt 0 o.p then -Int.ofNat (ctOf nY5 kE0 kE1 kE2 o) else 0) := by
  have hpz := p_zero_iff_not_blt o.p
  cases hp : Nat.blt 0 o.p <;>
    simp only [evalWLinInt, hpz, hp, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Int.zero_sub, Nat.cast_mul, Int.mul_zero, Int.mul_neg]

private lemma ew_maxPN (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with maxPN := ({} : WLin).maxPN + wt } o =
    Int.ofNat wt * (if Nat.blt 0 o.p then -Int.ofNat (maxN nY5 o.p) else 0) := by
  have hpz := p_zero_iff_not_blt o.p
  cases hp : Nat.blt 0 o.p <;>
    simp only [evalWLinInt, hpz, hp, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Int.zero_sub, Nat.cast_mul, Int.mul_zero, Int.mul_neg]

private lemma ew_minChN (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with minChN := ({} : WLin).minChN + wt } o =
    Int.ofNat wt * (if o.p == 0 then -Int.ofNat (minN (ctOf nY5 kE0 kE1 kE2 o) o.ch) else 0) := by
  cases hp : (o.p == 0) <;>
    simp only [evalWLinInt, hp, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Int.zero_sub, Nat.cast_mul, Int.mul_zero, Int.mul_neg]

private lemma ew_mtSlackN (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with mtSlackN := ({} : WLin).mtSlackN + wt } o = Int.ofNat wt * (-Int.ofNat o.mtSlack) := by
  simp only [evalWLinInt, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Int.zero_sub, Nat.cast_mul, Int.mul_neg]

private lemma ew_rmN (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with rmN := ({} : WLin).rmN + wt } o = Int.ofNat wt * (-Int.ofNat o.rm) := by
  simp only [evalWLinInt, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Int.zero_sub, Nat.cast_mul, Int.mul_neg]

private lemma ew_w012u3N (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with w012u3N := ({} : WLin).w012u3N + wt } o = Int.ofNat wt * (-Int.ofNat o.w012u3) := by
  simp only [evalWLinInt, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Int.sub_zero, Int.zero_sub, Nat.cast_mul, Int.mul_neg]

private lemma ew_pdA_p (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with pdAP := ({} : WLin).pdAP + wt, pN := ({} : WLin).pN + wt } o =
    Int.ofNat wt * (Int.ofNat o.pdA - Int.ofNat o.p) := by
  simp only [evalWLinInt, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Nat.cast_mul, Int.mul_sub]

private lemma ew_nw_p (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with nwP := ({} : WLin).nwP + wt, pN := ({} : WLin).pN + wt } o =
    Int.ofNat wt * (Int.ofNat o.nw - Int.ofNat o.p) := by
  simp only [evalWLinInt, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Nat.cast_mul, Int.mul_sub]

private lemma ew_p_mt0 (nY5 kE0 kE1 kE2 wt : Nat) (o : NyWOpt) :
    evalWLinInt nY5 kE0 kE1 kE2 { ({} : WLin) with pP := ({} : WLin).pP + wt, mt0N := ({} : WLin).mt0N + wt } o =
    Int.ofNat wt * (Int.ofNat o.p - Int.ofNat o.mt0) := by
  simp only [evalWLinInt, Nat.zero_add, Nat.add_zero, Nat.zero_mul, ite_self, Int.ofNat_eq_natCast, Nat.cast_zero, Nat.cast_mul, Int.mul_sub]

private lemma rowAllowed_le133 {needMode rid : Nat} (h : rowAllowed needMode rid = true) : rid ≤ 133 := by
  unfold rowAllowed at h
  split_ifs at h with h1
  · simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h1; omega
  · match needMode with
    | 1 => simp only [Bool.or_eq_true, beq_iff_eq] at h; omega
    | 2 => simp only [Bool.or_eq_true, beq_iff_eq] at h; omega
    | 3 => simp only [Bool.or_eq_true, beq_iff_eq] at h; omega
    | 0 | _ + 4 => exact nomatch h

private lemma addWRow_spec_c0 (forbE csz3 nY5 kE0 kE1 kE2 w rid wt : Nat) (o : NyWOpt)
    (hr : rid = 0 ∨ rid = 1 ∨ rid = 2 ∨ rid = 3 ∨ rid = 4 ∨ rid = 5 ∨ rid = 6 ∨ rid = 7 ∨ rid = 8 ∨ rid = 9 ∨ rid = 10 ∨ rid = 11 ∨ rid = 12 ∨ rid = 13) :
    evalWLinInt nY5 kE0 kE1 kE2 (addWRow forbE csz3 nY5 w rid wt {}) o =
    Int.ofNat wt * wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid w o := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show addWRow forbE csz3 nY5 w 0 wt {} = ({ ({} : WLin) with pP := ({} : WLin).pP + wt }) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 0 w o = (Int.ofNat o.p) from rfl]; with_reducible exact ew_pP ..
  · rw [show addWRow forbE csz3 nY5 w 1 wt {} = ({ ({} : WLin) with pN := ({} : WLin).pN + wt }) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 1 w o = (-Int.ofNat o.p) from rfl]; with_reducible exact ew_pN ..
  · rw [show addWRow forbE csz3 nY5 w 2 wt {} = ({ ({} : WLin) with pd0P := ({} : WLin).pd0P + wt }) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 2 w o = (Int.ofNat o.pd0) from rfl]; with_reducible exact ew_pd0P ..
  · rw [show addWRow forbE csz3 nY5 w 3 wt {} = ({ ({} : WLin) with ruP := ({} : WLin).ruP + wt }) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 3 w o = (Int.ofNat o.ru) from rfl]; with_reducible exact ew_ruP ..
  · rw [show addWRow forbE csz3 nY5 w 4 wt {} = ({ ({} : WLin) with f2P := ({} : WLin).f2P + wt }) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 4 w o = (Int.ofNat o.f2) from rfl]; with_reducible exact ew_f2P ..
  · rw [show addWRow forbE csz3 nY5 w 5 wt {} = ({ ({} : WLin) with f3P := ({} : WLin).f3P + wt }) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 5 w o = (Int.ofNat o.f3) from rfl]; with_reducible exact ew_f3P ..
  · rw [show addWRow forbE csz3 nY5 w 6 wt {} = ({ ({} : WLin) with f4P := ({} : WLin).f4P + wt }) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 6 w o = (Int.ofNat o.f4) from rfl]; with_reducible exact ew_f4P ..
  · rw [show addWRow forbE csz3 nY5 w 7 wt {} = (if csz3 == 1 && Nat.ble 3 w then { ({} : WLin) with rNaP := ({} : WLin).rNaP + wt } else {}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 7 w o = (if csz3 == 1 then Int.ofNat (rNa34 w o) else 0) from rfl]; cases hc1 : (csz3 == 1) <;> cases hbw3 : Nat.ble 3 w <;> simp only [rNa34, hc1, hbw3, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, int_ofNat_0] <;> first | with_reducible exact ew_rNaP .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
  · rw [show addWRow forbE csz3 nY5 w 8 wt {} = (if Nat.ble 3 w then { ({} : WLin) with dwP := ({} : WLin).dwP + wt } else { ({} : WLin) with dwN := ({} : WLin).dwN + wt }) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 8 w o = (if Nat.ble 3 w then Int.ofNat o.dw else -Int.ofNat o.dw) from rfl]; cases hbw3 : Nat.ble 3 w <;> simp only [hbw3, Bool.false_eq_true, ↓reduceIte] <;> first | with_reducible exact ew_dwP .. | with_reducible exact ew_dwN ..
  · rw [show addWRow forbE csz3 nY5 w 9 wt {} = (if w == 0 then { ({} : WLin) with dwP := ({} : WLin).dwP + wt } else if adjOk forbE 0 w then { ({} : WLin) with dw1N := ({} : WLin).dw1N + wt } else {}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 9 w o = (if w == 0 then Int.ofNat o.dw else if adjOk forbE 0 w && Nat.ble 1 o.dw then -1 else 0) from rfl]; cases hw : (w == 0) <;> cases ha : adjOk forbE 0 w <;> simp only [hw, ha, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte] <;> first | with_reducible exact ew_dwP .. | with_reducible exact ew_dw1N .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
  · rw [show addWRow forbE csz3 nY5 w 10 wt {} = (if w == 1 then { ({} : WLin) with dwP := ({} : WLin).dwP + wt } else if adjOk forbE 1 w then { ({} : WLin) with dw1N := ({} : WLin).dw1N + wt } else {}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 10 w o = (if w == 1 then Int.ofNat o.dw else if adjOk forbE 1 w && Nat.ble 1 o.dw then -1 else 0) from rfl]; cases hw : (w == 1) <;> cases ha : adjOk forbE 1 w <;> simp only [hw, ha, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte] <;> first | with_reducible exact ew_dwP .. | with_reducible exact ew_dw1N .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
  · rw [show addWRow forbE csz3 nY5 w 11 wt {} = (if w == 2 then { ({} : WLin) with dwP := ({} : WLin).dwP + wt } else if adjOk forbE 2 w then { ({} : WLin) with dw1N := ({} : WLin).dw1N + wt } else {}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 11 w o = (if w == 2 then Int.ofNat o.dw else if adjOk forbE 2 w && Nat.ble 1 o.dw then -1 else 0) from rfl]; cases hw : (w == 2) <;> cases ha : adjOk forbE 2 w <;> simp only [hw, ha, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte] <;> first | with_reducible exact ew_dwP .. | with_reducible exact ew_dw1N .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
  · rw [show addWRow forbE csz3 nY5 w 12 wt {} = (if w == 3 then { ({} : WLin) with dwP := ({} : WLin).dwP + wt } else if adjOk forbE 3 w then { ({} : WLin) with dw1N := ({} : WLin).dw1N + wt } else {}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 12 w o = (if w == 3 then Int.ofNat o.dw else if adjOk forbE 3 w && Nat.ble 1 o.dw then -1 else 0) from rfl]; cases hw : (w == 3) <;> cases ha : adjOk forbE 3 w <;> simp only [hw, ha, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte] <;> first | with_reducible exact ew_dwP .. | with_reducible exact ew_dw1N .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
  · rw [show addWRow forbE csz3 nY5 w 13 wt {} = (if w == 4 then { ({} : WLin) with dwP := ({} : WLin).dwP + wt } else if adjOk forbE 4 w then { ({} : WLin) with dw1N := ({} : WLin).dw1N + wt } else {}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 13 w o = (if w == 4 then Int.ofNat o.dw else if adjOk forbE 4 w && Nat.ble 1 o.dw then -1 else 0) from rfl]; cases hw : (w == 4) <;> cases ha : adjOk forbE 4 w <;> simp only [hw, ha, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte] <;> first | with_reducible exact ew_dwP .. | with_reducible exact ew_dw1N .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..

private lemma addWRow_spec_c1 (forbE csz3 nY5 kE0 kE1 kE2 w rid wt : Nat) (o : NyWOpt)
    (hr : rid = 39 ∨ rid = 40 ∨ rid = 41 ∨ rid = 57 ∨ rid = 58 ∨ rid = 59 ∨ rid = 60 ∨ rid = 61 ∨ rid = 62 ∨ rid = 63 ∨ rid = 64 ∨ rid = 65 ∨ rid = 66 ∨ rid = 67) :
    evalWLinInt nY5 kE0 kE1 kE2 (addWRow forbE csz3 nY5 w rid wt {}) o =
    Int.ofNat wt * wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid w o := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show addWRow forbE csz3 nY5 w 39 wt {} = ({ ({} : WLin) with u0TN := ({} : WLin).u0TN + wt, u0FP := ({} : WLin).u0FP + wt }) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 39 w o = (if bit o.u 0 then -Int.ofNat o.dw else Int.ofNat o.dw) from rfl]; with_reducible exact ew_u0 ..
  · rw [show addWRow forbE csz3 nY5 w 40 wt {} = ({ ({} : WLin) with u1TN := ({} : WLin).u1TN + wt, u1FP := ({} : WLin).u1FP + wt }) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 40 w o = (if bit o.u 1 then -Int.ofNat o.dw else Int.ofNat o.dw) from rfl]; with_reducible exact ew_u1 ..
  · rw [show addWRow forbE csz3 nY5 w 41 wt {} = ({ ({} : WLin) with u2TN := ({} : WLin).u2TN + wt, u2FP := ({} : WLin).u2FP + wt }) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 41 w o = (if bit o.u 2 then -Int.ofNat o.dw else Int.ofNat o.dw) from rfl]; with_reducible exact ew_u2 ..
  · rw [show addWRow forbE csz3 nY5 w 57 wt {} = ({ ({} : WLin) with uh3P := ({} : WLin).uh3P + wt, uh4N := ({} : WLin).uh4N + wt }) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 57 w o = (if Nat.ble o.uh 3 then Int.ofNat o.dw else if Nat.ble 4 o.uh then -Int.ofNat o.dw else 0) from rfl]; with_reducible exact ew_uh ..
  · rw [show addWRow forbE csz3 nY5 w 58 wt {} = ({ ({} : WLin) with pt6P := ({} : WLin).pt6P + wt, pt8N := ({} : WLin).pt8N + wt }) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 58 w o = (if Nat.ble o.pt 6 then Int.ofNat o.dw else if Nat.ble 8 o.pt then -Int.ofNat o.dw else 0) from rfl]; with_reducible exact ew_pt ..
  · rw [show addWRow forbE csz3 nY5 w 59 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 59 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 60 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 60 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 61 wt {} = (if w == 0 then { ({} : WLin) with c0vP := ({} : WLin).c0vP + wt } else {}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 61 w o = (if w == 0 then Int.ofNat o.c0v else 0) from rfl]; cases hw : (w == 0) <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] <;> first | with_reducible exact ew_c0vP .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
  · rw [show addWRow forbE csz3 nY5 w 62 wt {} = (if w == 1 then { ({} : WLin) with c0vP := ({} : WLin).c0vP + wt } else {}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 62 w o = (if w == 1 then Int.ofNat o.c0v else 0) from rfl]; cases hw : (w == 1) <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] <;> first | with_reducible exact ew_c0vP .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
  · rw [show addWRow forbE csz3 nY5 w 63 wt {} = (if w == 2 then { ({} : WLin) with c0vP := ({} : WLin).c0vP + wt } else {}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 63 w o = (if w == 2 then Int.ofNat o.c0v else 0) from rfl]; cases hw : (w == 2) <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] <;> first | with_reducible exact ew_c0vP .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
  · rw [show addWRow forbE csz3 nY5 w 64 wt {} = (if w == 3 then { ({} : WLin) with c0vP := ({} : WLin).c0vP + wt } else {}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 64 w o = (if w == 3 then Int.ofNat o.c0v else 0) from rfl]; cases hw : (w == 3) <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] <;> first | with_reducible exact ew_c0vP .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
  · rw [show addWRow forbE csz3 nY5 w 65 wt {} = (if w == 4 then { ({} : WLin) with c0vP := ({} : WLin).c0vP + wt } else {}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 65 w o = (if w == 4 then Int.ofNat o.c0v else 0) from rfl]; cases hw : (w == 4) <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] <;> first | with_reducible exact ew_c0vP .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
  · rw [show addWRow forbE csz3 nY5 w 66 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 66 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 67 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 67 w o = (0) from rfl]; exact ew_zero ..

private lemma addWRow_spec_c2 (forbE csz3 nY5 kE0 kE1 kE2 w rid wt : Nat) (o : NyWOpt)
    (hr : rid = 68 ∨ rid = 69 ∨ rid = 70 ∨ rid = 71 ∨ rid = 72 ∨ rid = 73 ∨ rid = 74 ∨ rid = 75 ∨ rid = 76 ∨ rid = 77 ∨ rid = 78 ∨ rid = 79 ∨ rid = 80 ∨ rid = 81) :
    evalWLinInt nY5 kE0 kE1 kE2 (addWRow forbE csz3 nY5 w rid wt {}) o =
    Int.ofNat wt * wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid w o := by
  have hbw : Nat.blt w 3 = !Nat.ble 3 w := blt3_iff_not_ble3 w
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show addWRow forbE csz3 nY5 w 68 wt {} = (if w == 0 then { ({} : WLin) with c1vP := ({} : WLin).c1vP + wt } else {}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 68 w o = (if w == 0 then Int.ofNat o.c1v else 0) from rfl]; cases hw : (w == 0) <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] <;> first | with_reducible exact ew_c1vP .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
  · rw [show addWRow forbE csz3 nY5 w 69 wt {} = (if w == 1 then { ({} : WLin) with c1vP := ({} : WLin).c1vP + wt } else {}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 69 w o = (if w == 1 then Int.ofNat o.c1v else 0) from rfl]; cases hw : (w == 1) <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] <;> first | with_reducible exact ew_c1vP .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
  · rw [show addWRow forbE csz3 nY5 w 70 wt {} = (if w == 2 then { ({} : WLin) with c1vP := ({} : WLin).c1vP + wt } else {}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 70 w o = (if w == 2 then Int.ofNat o.c1v else 0) from rfl]; cases hw : (w == 2) <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] <;> first | with_reducible exact ew_c1vP .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
  · rw [show addWRow forbE csz3 nY5 w 71 wt {} = (if w == 3 then { ({} : WLin) with c1vP := ({} : WLin).c1vP + wt } else {}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 71 w o = (if w == 3 then Int.ofNat o.c1v else 0) from rfl]; cases hw : (w == 3) <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] <;> first | with_reducible exact ew_c1vP .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
  · rw [show addWRow forbE csz3 nY5 w 72 wt {} = (if w == 4 then { ({} : WLin) with c1vP := ({} : WLin).c1vP + wt } else {}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 72 w o = (if w == 4 then Int.ofNat o.c1v else 0) from rfl]; cases hw : (w == 4) <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] <;> first | with_reducible exact ew_c1vP .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
  · rw [show addWRow forbE csz3 nY5 w 73 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 73 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 74 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 74 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 75 wt {} = (if w == 0 then { ({} : WLin) with c2vP := ({} : WLin).c2vP + wt } else {}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 75 w o = (if w == 0 then Int.ofNat o.c2v else 0) from rfl]; cases hw : (w == 0) <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] <;> first | with_reducible exact ew_c2vP .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
  · rw [show addWRow forbE csz3 nY5 w 76 wt {} = (if w == 1 then { ({} : WLin) with c2vP := ({} : WLin).c2vP + wt } else {}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 76 w o = (if w == 1 then Int.ofNat o.c2v else 0) from rfl]; cases hw : (w == 1) <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] <;> first | with_reducible exact ew_c2vP .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
  · rw [show addWRow forbE csz3 nY5 w 77 wt {} = (if w == 2 then { ({} : WLin) with c2vP := ({} : WLin).c2vP + wt } else {}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 77 w o = (if w == 2 then Int.ofNat o.c2v else 0) from rfl]; cases hw : (w == 2) <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] <;> first | with_reducible exact ew_c2vP .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
  · rw [show addWRow forbE csz3 nY5 w 78 wt {} = (if w == 3 then { ({} : WLin) with c2vP := ({} : WLin).c2vP + wt } else {}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 78 w o = (if w == 3 then Int.ofNat o.c2v else 0) from rfl]; cases hw : (w == 3) <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] <;> first | with_reducible exact ew_c2vP .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
  · rw [show addWRow forbE csz3 nY5 w 79 wt {} = (if w == 4 then { ({} : WLin) with c2vP := ({} : WLin).c2vP + wt } else {}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 79 w o = (if w == 4 then Int.ofNat o.c2v else 0) from rfl]; cases hw : (w == 4) <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] <;> first | with_reducible exact ew_c2vP .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
  · rw [show addWRow forbE csz3 nY5 w 80 wt {} = ({ ({} : WLin) with ct0N := ({} : WLin).ct0N + wt }) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 80 w o = (if o.p == 0 then -Int.ofNat (ctOf nY5 kE0 kE1 kE2 o) else 0) from rfl]; with_reducible exact ew_ct0N ..
  · rw [show addWRow forbE csz3 nY5 w 81 wt {} = (if csz3 == 1 then if Nat.blt w 3 then { ({} : WLin) with ct0N := ({} : WLin).ct0N + wt } else { ({} : WLin) with rNaP := ({} : WLin).rNaP + wt } else {}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 81 w o = (if csz3 == 1 then (if Nat.blt w 3 && o.p == 0 then -Int.ofNat (ctOf nY5 kE0 kE1 kE2 o) else 0) + Int.ofNat (rNa34 w o) else 0) from rfl]; cases hc1 : (csz3 == 1) <;> cases hbw3 : Nat.ble 3 w <;> simp only [rNa34, hbw, hc1, hbw3, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, int_ofNat_0, Int.add_zero, Int.zero_add] <;> first | with_reducible exact ew_ct0N .. | with_reducible exact ew_rNaP .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..

private lemma addWRow_spec_c3 (forbE csz3 nY5 kE0 kE1 kE2 w rid wt : Nat) (o : NyWOpt)
    (hr : rid = 82 ∨ rid = 83 ∨ rid = 84 ∨ rid = 85 ∨ rid = 86 ∨ rid = 87 ∨ rid = 88 ∨ rid = 89 ∨ rid = 90 ∨ rid = 91 ∨ rid = 92 ∨ rid = 93 ∨ rid = 94 ∨ rid = 95) :
    evalWLinInt nY5 kE0 kE1 kE2 (addWRow forbE csz3 nY5 w rid wt {}) o =
    Int.ofNat wt * wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid w o := by
  have hbw : Nat.blt w 3 = !Nat.ble 3 w := blt3_iff_not_ble3 w
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show addWRow forbE csz3 nY5 w 82 wt {} = ({ ({} : WLin) with cnPosN := ({} : WLin).cnPosN + wt }) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 82 w o = (if Nat.blt 0 o.p then -Int.ofNat (cnOf (nY5 - (kE0 + kE1 + kE2)) o) else 0) from rfl]; with_reducible exact ew_cnPosN ..
  · rw [show addWRow forbE csz3 nY5 w 83 wt {} = ({ ({} : WLin) with cnAllN := ({} : WLin).cnAllN + wt }) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 83 w o = (-Int.ofNat (cnOf (nY5 - (kE0 + kE1 + kE2)) o)) from rfl]; with_reducible exact ew_cnAllN ..
  · rw [show addWRow forbE csz3 nY5 w 84 wt {} = (if csz3 == 1 then if Nat.blt w 3 then { ({} : WLin) with cnAllN := ({} : WLin).cnAllN + wt } else { ({} : WLin) with cnPosN := ({} : WLin).cnPosN + wt, rNaP := ({} : WLin).rNaP + wt } else {}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 84 w o = (if csz3 == 1 then (if Nat.blt 0 o.p || Nat.blt w 3 then -Int.ofNat (cnOf (nY5 - (kE0 + kE1 + kE2)) o) else 0) + Int.ofNat (rNa34 w o) else 0) from rfl]; cases hc1 : (csz3 == 1) <;> cases hbw3 : Nat.ble 3 w <;> simp only [rNa34, hbw, hc1, hbw3, Bool.not_true, Bool.not_false, Bool.or_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, int_ofNat_0, Int.add_zero, Int.zero_add] <;> first | with_reducible exact ew_cnAllN .. | with_reducible exact ew_cnPos_rNa .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
  · rw [show addWRow forbE csz3 nY5 w 85 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 85 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 86 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 86 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 87 wt {} = ({ ({} : WLin) with ctPosN := ({} : WLin).ctPosN + wt }) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 87 w o = (if Nat.blt 0 o.p then -Int.ofNat (ctOf nY5 kE0 kE1 kE2 o) else 0) from rfl]; with_reducible exact ew_ctPosN ..
  · rw [show addWRow forbE csz3 nY5 w 88 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 88 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 89 wt {} = (if Nat.blt 0 (5 - nY5) then { ({} : WLin) with maxPN := ({} : WLin).maxPN + wt } else {}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 89 w o = (if Nat.blt 0 (5 - nY5) && Nat.blt 0 o.p then -Int.ofNat (maxN nY5 o.p) else 0) from rfl]; cases hnp : Nat.blt 0 (5 - nY5) <;> simp only [hnp, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte] <;> first | with_reducible exact ew_maxPN .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
  · rw [show addWRow forbE csz3 nY5 w 90 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 90 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 91 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 91 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 92 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 92 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 93 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 93 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 94 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 94 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 95 wt {} = ({ ({} : WLin) with ruP := ({} : WLin).ruP + wt }) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 95 w o = (Int.ofNat o.ru) from rfl]; with_reducible exact ew_ruP ..

private lemma addWRow_spec_c4 (forbE csz3 nY5 kE0 kE1 kE2 w rid wt : Nat) (o : NyWOpt)
    (hr : rid = 96 ∨ rid = 97 ∨ rid = 98 ∨ rid = 99 ∨ rid = 100 ∨ rid = 101 ∨ rid = 102 ∨ rid = 103 ∨ rid = 104 ∨ rid = 105 ∨ rid = 106 ∨ rid = 107 ∨ rid = 108 ∨ rid = 109) :
    evalWLinInt nY5 kE0 kE1 kE2 (addWRow forbE csz3 nY5 w rid wt {}) o =
    Int.ofNat wt * wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid w o := by
  have hbw : Nat.blt w 3 = !Nat.ble 3 w := blt3_iff_not_ble3 w
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show addWRow forbE csz3 nY5 w 96 wt {} = ({ ({} : WLin) with minChN := ({} : WLin).minChN + wt }) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 96 w o = (if o.p == 0 then -Int.ofNat (minN (ctOf nY5 kE0 kE1 kE2 o) o.ch) else 0) from rfl]; with_reducible exact ew_minChN ..
  · rw [show addWRow forbE csz3 nY5 w 97 wt {} = (if csz3 == 1 then if Nat.blt w 3 then { ({} : WLin) with minChN := ({} : WLin).minChN + wt } else { ({} : WLin) with rNaP := ({} : WLin).rNaP + wt } else {}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 97 w o = (if csz3 == 1 then (if Nat.blt w 3 && o.p == 0 then -Int.ofNat (minN (ctOf nY5 kE0 kE1 kE2 o) o.ch) else 0) + Int.ofNat (rNa34 w o) else 0) from rfl]; cases hc1 : (csz3 == 1) <;> cases hbw3 : Nat.ble 3 w <;> simp only [rNa34, hbw, hc1, hbw3, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, int_ofNat_0, Int.add_zero, Int.zero_add] <;> first | with_reducible exact ew_minChN .. | with_reducible exact ew_rNaP .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
  · rw [show addWRow forbE csz3 nY5 w 98 wt {} = ({ ({} : WLin) with mtSlackN := ({} : WLin).mtSlackN + wt }) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 98 w o = (-Int.ofNat o.mtSlack) from rfl]; with_reducible exact ew_mtSlackN ..
  · rw [show addWRow forbE csz3 nY5 w 99 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 99 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 100 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 100 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 101 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 101 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 102 wt {} = ({ ({} : WLin) with rmN := ({} : WLin).rmN + wt }) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 102 w o = (-Int.ofNat o.rm) from rfl]; with_reducible exact ew_rmN ..
  · rw [show addWRow forbE csz3 nY5 w 103 wt {} = (if csz3 == 1 then { ({} : WLin) with w012u3N := ({} : WLin).w012u3N + wt } else {}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 103 w o = (if csz3 == 1 then -Int.ofNat o.w012u3 else 0) from rfl]; cases hc1 : (csz3 == 1) <;> simp only [hc1, Bool.false_eq_true, ↓reduceIte] <;> first | with_reducible exact ew_w012u3N .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
  · rw [show addWRow forbE csz3 nY5 w 104 wt {} = ({ ({} : WLin) with pP := ({} : WLin).pP + wt }) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 104 w o = (Int.ofNat o.p) from rfl]; with_reducible exact ew_pP ..
  · rw [show addWRow forbE csz3 nY5 w 105 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 105 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 106 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 106 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 107 wt {} = ({ ({} : WLin) with pdAP := ({} : WLin).pdAP + wt, pN := ({} : WLin).pN + wt }) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 107 w o = (Int.ofNat o.pdA - Int.ofNat o.p) from rfl]; with_reducible exact ew_pdA_p ..
  · rw [show addWRow forbE csz3 nY5 w 108 wt {} = ({ ({} : WLin) with nwP := ({} : WLin).nwP + wt, pN := ({} : WLin).pN + wt }) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 108 w o = (Int.ofNat o.nw - Int.ofNat o.p) from rfl]; with_reducible exact ew_nw_p ..
  · rw [show addWRow forbE csz3 nY5 w 109 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 109 w o = (0) from rfl]; exact ew_zero ..

private lemma addWRow_spec_c5 (forbE csz3 nY5 kE0 kE1 kE2 w rid wt : Nat) (o : NyWOpt)
    (hr : rid = 110 ∨ rid = 111 ∨ rid = 112 ∨ rid = 113 ∨ rid = 114 ∨ rid = 115 ∨ rid = 116 ∨ rid = 117 ∨ rid = 118 ∨ rid = 119 ∨ rid = 120 ∨ rid = 121 ∨ rid = 122 ∨ rid = 123) :
    evalWLinInt nY5 kE0 kE1 kE2 (addWRow forbE csz3 nY5 w rid wt {}) o =
    Int.ofNat wt * wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid w o := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show addWRow forbE csz3 nY5 w 110 wt {} = ({ ({} : WLin) with pdAP := ({} : WLin).pdAP + wt, pN := ({} : WLin).pN + wt }) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 110 w o = (Int.ofNat o.pdA - Int.ofNat o.p) from rfl]; with_reducible exact ew_pdA_p ..
  · rw [show addWRow forbE csz3 nY5 w 111 wt {} = ({ ({} : WLin) with ruP := ({} : WLin).ruP + wt }) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 111 w o = (Int.ofNat o.ru) from rfl]; with_reducible exact ew_ruP ..
  · rw [show addWRow forbE csz3 nY5 w 112 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 112 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 113 wt {} = ({ ({} : WLin) with pP := ({} : WLin).pP + wt, mt0N := ({} : WLin).mt0N + wt }) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 113 w o = (Int.ofNat o.p - Int.ofNat o.mt0) from rfl]; with_reducible exact ew_p_mt0 ..
  · rw [show addWRow forbE csz3 nY5 w 114 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 114 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 115 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 115 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 116 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 116 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 117 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 117 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 118 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 118 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 119 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 119 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 120 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 120 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 121 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 121 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 122 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 122 w o = (0) from rfl]; exact ew_zero ..
  · rw [show addWRow forbE csz3 nY5 w 123 wt {} = ({}) from rfl, show wCoeff forbE csz3 nY5 kE0 kE1 kE2 123 w o = (0) from rfl]; exact ew_zero ..

private lemma addWRow_spec (forbE csz3 nY5 kE0 kE1 kE2 w rid wt : Nat) (L : WLin) (o : NyWOpt)
    (hrid : rid ≤ 133) :
    evalWLinInt nY5 kE0 kE1 kE2 (addWRow forbE csz3 nY5 w rid wt L) o =
    evalWLinInt nY5 kE0 kE1 kE2 L o + Int.ofNat wt * wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid w o := by
  rw [addWRow_eq_add, evalWLinInt_add]
  congr 1
  by_cases h14 : 14 ≤ rid ∧ rid ≤ 38
  · unfold addWRow wCoeff
    simp only [Nat.ble_eq.mpr h14.1, Nat.ble_eq.mpr h14.2, Bool.and_self, ↓reduceIte]
    split_ifs <;> first | with_reducible exact ew_dwP .. | with_reducible exact ew_dwN .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
  · by_cases h42 : 42 ≤ rid ∧ rid ≤ 56
    · have hf14 : (Nat.ble 14 rid && Nat.ble rid 38) = false := by
        have : Nat.ble rid 38 = false := Bool.eq_false_iff.mpr fun h => by rw [Nat.ble_eq] at h; omega
        simp [this]
      unfold addWRow wCoeff
      simp only [hf14, Bool.false_eq_true, Nat.ble_eq.mpr h42.1, Nat.ble_eq.mpr h42.2, Bool.and_self, ↓reduceIte]
      have hj : (rid - 42) / 5 = 0 ∨ (rid - 42) / 5 = 1 ∨ (rid - 42) / 5 = 2 := by omega
      have h00 : (0 == 0) = true := rfl; have h01 : (0 == 1) = false := rfl; have h02 : (0 == 2) = false := rfl
      have h10 : (1 == 0) = false := rfl; have h11 : (1 == 1) = true := rfl; have h12 : (1 == 2) = false := rfl
      have h20 : (2 == 0) = false := rfl; have h21 : (2 == 1) = false := rfl; have h22 : (2 == 2) = true := rfl
      rcases hj with hj0 | hj1 | hj2
      · rw [hj0]; simp only [h00, h01, h02, Bool.false_eq_true, ↓reduceIte]
        cases hw : (w == (rid - 42) % 5) <;> cases ha : adjOk forbE ((rid - 42) % 5) w <;>
          simp only [hw, ha, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte] <;>
          first | with_reducible exact ew_u0FP .. | with_reducible exact ew_u0T1N .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
      · rw [hj1]; simp only [h10, h11, h12, Bool.false_eq_true, ↓reduceIte]
        cases hw : (w == (rid - 42) % 5) <;> cases ha : adjOk forbE ((rid - 42) % 5) w <;>
          simp only [hw, ha, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte] <;>
          first | with_reducible exact ew_u1FP .. | with_reducible exact ew_u1T1N .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
      · rw [hj2]; simp only [h20, h21, h22, Bool.false_eq_true, ↓reduceIte]
        cases hw : (w == (rid - 42) % 5) <;> cases ha : adjOk forbE ((rid - 42) % 5) w <;>
          simp only [hw, ha, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte] <;>
          first | with_reducible exact ew_u2FP .. | with_reducible exact ew_u2T1N .. | with_reducible exact ew_zero .. | with_reducible exact ew_zero0 ..
    · by_cases h124 : 124 ≤ rid ∧ rid ≤ 133
      · have hf14 : (Nat.ble 14 rid && Nat.ble rid 38) = false := by
          have : Nat.ble rid 38 = false := Bool.eq_false_iff.mpr fun h => by rw [Nat.ble_eq] at h; omega
          simp [this]
        have hf42 : (Nat.ble 42 rid && Nat.ble rid 56) = false := by
          have : Nat.ble rid 56 = false := Bool.eq_false_iff.mpr fun h => by rw [Nat.ble_eq] at h; omega
          simp [this]
        unfold addWRow wCoeff
        simp only [hf14, hf42, Bool.false_eq_true, Nat.ble_eq.mpr h124.1, Nat.ble_eq.mpr h124.2, Bool.and_self, ↓reduceIte]
        split_ifs <;> first | with_reducible exact ew_dwP .. | with_reducible exact ew_dwN ..
      · by_cases hc0 : rid ≤ 13
        · exact addWRow_spec_c0 forbE csz3 nY5 kE0 kE1 kE2 w rid wt o (by omega)
        · by_cases hc1 : rid ≤ 67
          · exact addWRow_spec_c1 forbE csz3 nY5 kE0 kE1 kE2 w rid wt o (by omega)
          · by_cases hc2 : rid ≤ 81
            · exact addWRow_spec_c2 forbE csz3 nY5 kE0 kE1 kE2 w rid wt o (by omega)
            · by_cases hc3 : rid ≤ 95
              · exact addWRow_spec_c3 forbE csz3 nY5 kE0 kE1 kE2 w rid wt o (by omega)
              · by_cases hc4 : rid ≤ 109
                · exact addWRow_spec_c4 forbE csz3 nY5 kE0 kE1 kE2 w rid wt o (by omega)
                · exact addWRow_spec_c5 forbE csz3 nY5 kE0 kE1 kE2 w rid wt o (by omega)

private lemma foldl_addWRow (forbE csz3 nY5 kE0 kE1 kE2 w : Nat) (o : NyWOpt) :
    ∀ (ws : List (Nat × Nat)) (L : WLin), (∀ p ∈ ws, p.1 ≤ 133) →
      evalWLinInt nY5 kE0 kE1 kE2 (ws.foldl (fun acc p => addWRow forbE csz3 nY5 w p.1 p.2 acc) L) o =
      evalWLinInt nY5 kE0 kE1 kE2 L o +
      ws.foldl (fun acc p => acc + Int.ofNat p.2 * wCoeff forbE csz3 nY5 kE0 kE1 kE2 p.1 w o) 0
  | [], L, _ => by simp
  | p :: ws, L, hall => by
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_addWRow forbE csz3 nY5 kE0 kE1 kE2 w o ws (addWRow forbE csz3 nY5 w p.1 p.2 L) (fun q hq => hall q (List.mem_cons_of_mem _ hq)),
        addWRow_spec _ _ _ _ _ _ _ _ _ _ _ (hall p (List.mem_cons_self ..)),
        foldl_ws_shift (fun r => wCoeff forbE csz3 nY5 kE0 kE1 kE2 r w o) ws (Int.ofNat p.2 * wCoeff forbE csz3 nY5 kE0 kE1 kE2 p.1 w o)]
    omega

private def scAccVal (s : ScAcc) (j : Fin 14) : Int :=
  match j.1 with
  | 0 => Int.ofNat s.p0 - Int.ofNat s.n0 | 1 => Int.ofNat s.p1 - Int.ofNat s.n1
  | 2 => Int.ofNat s.p2 - Int.ofNat s.n2 | 3 => Int.ofNat s.p3 - Int.ofNat s.n3
  | 4 => Int.ofNat s.p4 - Int.ofNat s.n4 | 5 => Int.ofNat s.p5 - Int.ofNat s.n5
  | 6 => Int.ofNat s.p6 - Int.ofNat s.n6 | 7 => Int.ofNat s.p7 - Int.ofNat s.n7
  | 8 => Int.ofNat s.p8 - Int.ofNat s.n8 | 9 => Int.ofNat s.p9 - Int.ofNat s.n9
  | 10 => Int.ofNat s.p10 - Int.ofNat s.n10 | 11 => Int.ofNat s.p11 - Int.ofNat s.n11
  | 12 => Int.ofNat s.p12 - Int.ofNat s.n12 | _ => Int.ofNat s.p13 - Int.ofNat s.n13

private lemma scAccOk_val {s : ScAcc} (h : scAccOk s = true) (j : Fin 14) : 0 ≤ scAccVal s j := by
  unfold scAccOk at h; simp only [Bool.and_eq_true, Nat.ble_eq] at h
  fin_cases j <;> (simp only [scAccVal, Int.ofNat_eq_natCast]; omega)

private lemma addScRow_spec_z0 (csz3 ex0 ex1 nY5 rid wt : Nat) (s : ScAcc) (j : Fin 14)
    (hr : rid = 0 ∨ rid = 1 ∨ rid = 2 ∨ rid = 3 ∨ rid = 4 ∨ rid = 5 ∨ rid = 6 ∨ rid = 7 ∨ rid = 8 ∨ rid = 9 ∨ rid = 10 ∨ rid = 11 ∨ rid = 12 ∨ rid = 13 ∨ rid = 14 ∨ rid = 15 ∨ rid = 16 ∨ rid = 17 ∨ rid = 18 ∨ rid = 19 ∨ rid = 20 ∨ rid = 21 ∨ rid = 22) :
    scAccVal (addScRow csz3 ex0 ex1 nY5 rid wt s) j =
    scAccVal s j + Int.ofNat wt * scCoeff csz3 ex0 ex1 nY5 rid j.1 := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact (Int.add_zero _).symm

private lemma addScRow_spec_z1 (csz3 ex0 ex1 nY5 rid wt : Nat) (s : ScAcc) (j : Fin 14)
    (hr : rid = 23 ∨ rid = 24 ∨ rid = 25 ∨ rid = 26 ∨ rid = 27 ∨ rid = 28 ∨ rid = 29 ∨ rid = 30 ∨ rid = 31 ∨ rid = 32 ∨ rid = 33 ∨ rid = 34 ∨ rid = 35 ∨ rid = 36 ∨ rid = 37 ∨ rid = 38 ∨ rid = 39 ∨ rid = 40 ∨ rid = 41 ∨ rid = 42 ∨ rid = 43 ∨ rid = 44 ∨ rid = 45) :
    scAccVal (addScRow csz3 ex0 ex1 nY5 rid wt s) j =
    scAccVal s j + Int.ofNat wt * scCoeff csz3 ex0 ex1 nY5 rid j.1 := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact (Int.add_zero _).symm

private lemma addScRow_spec_z2 (csz3 ex0 ex1 nY5 rid wt : Nat) (s : ScAcc) (j : Fin 14)
    (hr : rid = 46 ∨ rid = 47 ∨ rid = 48 ∨ rid = 49 ∨ rid = 50 ∨ rid = 51 ∨ rid = 52 ∨ rid = 53 ∨ rid = 54 ∨ rid = 55 ∨ rid = 56 ∨ rid = 57 ∨ rid = 58 ∨ rid = 124 ∨ rid = 125 ∨ rid = 126 ∨ rid = 127 ∨ rid = 128 ∨ rid = 129 ∨ rid = 130 ∨ rid = 131 ∨ rid = 132 ∨ rid = 133) :
    scAccVal (addScRow csz3 ex0 ex1 nY5 rid wt s) j =
    scAccVal s j + Int.ofNat wt * scCoeff csz3 ex0 ex1 nY5 rid j.1 := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact (Int.add_zero _).symm

private lemma addScRow_spec_s0 (csz3 ex0 ex1 nY5 rid wt : Nat) (s : ScAcc) (j : Fin 14)
    (hr : rid = 59 ∨ rid = 60 ∨ rid = 61 ∨ rid = 62 ∨ rid = 63 ∨ rid = 64 ∨ rid = 65 ∨ rid = 66 ∨ rid = 67 ∨ rid = 68 ∨ rid = 69 ∨ rid = 70 ∨ rid = 71) :
    scAccVal (addScRow csz3 ex0 ex1 nY5 rid wt s) j =
    scAccVal s j + Int.ofNat wt * scCoeff csz3 ex0 ex1 nY5 rid j.1 := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _

private lemma addScRow_spec_s1 (csz3 ex0 ex1 nY5 rid wt : Nat) (s : ScAcc) (j : Fin 14)
    (hr : rid = 72 ∨ rid = 73 ∨ rid = 74 ∨ rid = 75 ∨ rid = 76 ∨ rid = 77 ∨ rid = 78 ∨ rid = 79 ∨ rid = 80 ∨ rid = 81 ∨ rid = 82 ∨ rid = 83 ∨ rid = 84) :
    scAccVal (addScRow csz3 ex0 ex1 nY5 rid wt s) j =
    scAccVal s j + Int.ofNat wt * scCoeff csz3 ex0 ex1 nY5 rid j.1 := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · rw [show addScRow csz3 ex0 ex1 nY5 81 wt s = (if csz3 == 1 then { s with p0 := s.p0 + wt } else s) from rfl, show scCoeff csz3 ex0 ex1 nY5 81 j.1 = (if j.1 == 0 then (if csz3 == 1 then 1 else 0) else 0) from rfl]; cases hc1 : (csz3 == 1) <;> (simp only [hc1, Bool.false_eq_true, ↓reduceIte]; fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _)
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · rw [show addScRow csz3 ex0 ex1 nY5 84 wt s = (if csz3 == 1 then { s with n1 := s.n1 + wt } else s) from rfl, show scCoeff csz3 ex0 ex1 nY5 84 j.1 = (if j.1 == 1 then (if csz3 == 1 then -1 else 0) else 0) from rfl]; cases hc1 : (csz3 == 1) <;> (simp only [hc1, Bool.false_eq_true, ↓reduceIte]; fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_n1 _ _ _)

private lemma addScRow_spec_s2 (csz3 ex0 ex1 nY5 rid wt : Nat) (s : ScAcc) (j : Fin 14)
    (hr : rid = 85 ∨ rid = 86 ∨ rid = 87 ∨ rid = 88 ∨ rid = 89 ∨ rid = 90 ∨ rid = 91 ∨ rid = 92 ∨ rid = 93 ∨ rid = 94 ∨ rid = 95 ∨ rid = 96 ∨ rid = 97) :
    scAccVal (addScRow csz3 ex0 ex1 nY5 rid wt s) j =
    scAccVal s j + Int.ofNat wt * scCoeff csz3 ex0 ex1 nY5 rid j.1 := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · rw [show addScRow csz3 ex0 ex1 nY5 89 wt s = (if Nat.blt 0 (5 - nY5) then { s with n0 := s.n0 + wt, n3 := s.n3 + wt } else s) from rfl, show scCoeff csz3 ex0 ex1 nY5 89 j.1 = (if j.1 == 0 || j.1 == 3 then (if Nat.blt 0 (5 - nY5) then -1 else 0) else 0) from rfl]; cases hnp : Nat.blt 0 (5 - nY5) <;> (simp only [hnp, Bool.false_eq_true, ↓reduceIte]; fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_n1 _ _ _)
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · rw [show addScRow csz3 ex0 ex1 nY5 97 wt s = (if csz3 == 1 then { s with p0 := s.p0 + wt, n8 := s.n8 + wt } else s) from rfl, show scCoeff csz3 ex0 ex1 nY5 97 j.1 = (if j.1 == 0 then (if csz3 == 1 then 1 else 0) else if j.1 == 8 then (if csz3 == 1 then -1 else 0) else 0) from rfl]; cases hc1 : (csz3 == 1) <;> (simp only [hc1, Bool.false_eq_true, ↓reduceIte]; fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _)

private lemma addScRow_spec_s3 (csz3 ex0 ex1 nY5 rid wt : Nat) (s : ScAcc) (j : Fin 14)
    (hr : rid = 98 ∨ rid = 99 ∨ rid = 100 ∨ rid = 101 ∨ rid = 102 ∨ rid = 103 ∨ rid = 104 ∨ rid = 105 ∨ rid = 106 ∨ rid = 107 ∨ rid = 108 ∨ rid = 109 ∨ rid = 110) :
    scAccVal (addScRow csz3 ex0 ex1 nY5 rid wt s) j =
    scAccVal s j + Int.ofNat wt * scCoeff csz3 ex0 ex1 nY5 rid j.1 := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · rw [show addScRow csz3 ex0 ex1 nY5 99 wt s = (if csz3 == 1 then { s with p7 := s.p7 + wt, n13 := s.n13 + wt } else { s with n13 := s.n13 + wt }) from rfl, show scCoeff csz3 ex0 ex1 nY5 99 j.1 = (if j.1 == 7 then (if csz3 == 1 then 1 else 0) else if j.1 == 13 then -1 else 0) from rfl]; cases hc1 : (csz3 == 1) <;> (simp only [hc1, Bool.false_eq_true, ↓reduceIte]; fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _)
  · rw [show addScRow csz3 ex0 ex1 nY5 100 wt s = (if ex0 == 0 then if csz3 == 1 then { s with p5 := s.p5 + wt, p7 := s.p7 + wt, n13 := s.n13 + wt } else { s with p5 := s.p5 + wt, n13 := s.n13 + wt } else s) from rfl, show scCoeff csz3 ex0 ex1 nY5 100 j.1 = (if j.1 == 5 then (if ex0 == 0 then 1 else 0) else if j.1 == 7 then (if ex0 == 0 && csz3 == 1 then 1 else 0) else if j.1 == 13 then (if ex0 == 0 then -1 else 0) else 0) from rfl]; cases he0 : (ex0 == 0) <;> cases hc1 : (csz3 == 1) <;> (simp only [he0, hc1, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _)
  · rw [show addScRow csz3 ex0 ex1 nY5 101 wt s = (if ex1 == 0 then if csz3 == 1 then { s with p6 := s.p6 + wt, p7 := s.p7 + wt, n13 := s.n13 + wt } else { s with p6 := s.p6 + wt, n13 := s.n13 + wt } else s) from rfl, show scCoeff csz3 ex0 ex1 nY5 101 j.1 = (if j.1 == 6 then (if ex1 == 0 then 1 else 0) else if j.1 == 7 then (if ex1 == 0 && csz3 == 1 then 1 else 0) else if j.1 == 13 then (if ex1 == 0 then -1 else 0) else 0) from rfl]; cases he1 : (ex1 == 0) <;> cases hc1 : (csz3 == 1) <;> (simp only [he1, hc1, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _)
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · rw [show addScRow csz3 ex0 ex1 nY5 103 wt s = (if csz3 == 1 then { s with p7 := s.p7 + wt, n12 := s.n12 + 2 * wt } else s) from rfl, show scCoeff csz3 ex0 ex1 nY5 103 j.1 = (if j.1 == 7 then (if csz3 == 1 then 1 else 0) else if j.1 == 12 then (if csz3 == 1 then -2 else 0) else 0) from rfl]; cases hc1 : (csz3 == 1) <;> (simp only [hc1, Bool.false_eq_true, ↓reduceIte]; fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_nk _ _ _ _)
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _

private lemma addScRow_spec_s4 (csz3 ex0 ex1 nY5 rid wt : Nat) (s : ScAcc) (j : Fin 14)
    (hr : rid = 111 ∨ rid = 112 ∨ rid = 113 ∨ rid = 114 ∨ rid = 115 ∨ rid = 116 ∨ rid = 117 ∨ rid = 118 ∨ rid = 119 ∨ rid = 120 ∨ rid = 121 ∨ rid = 122 ∨ rid = 123) :
    scAccVal (addScRow csz3 ex0 ex1 nY5 rid wt s) j =
    scAccVal s j + Int.ofNat wt * scCoeff csz3 ex0 ex1 nY5 rid j.1 := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _
  · fin_cases j <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _

private lemma addScRow_spec (csz3 ex0 ex1 nY5 rid wt : Nat) (s : ScAcc) (j : Fin 14)
    (hrid : rid ≤ 133) :
    scAccVal (addScRow csz3 ex0 ex1 nY5 rid wt s) j =
    scAccVal s j + Int.ofNat wt * scCoeff csz3 ex0 ex1 nY5 rid j.1 := by
  by_cases h1 : rid ≤ 22
  · exact addScRow_spec_z0 csz3 ex0 ex1 nY5 rid wt s j (by omega)
  · by_cases h2 : rid ≤ 45
    · exact addScRow_spec_z1 csz3 ex0 ex1 nY5 rid wt s j (by omega)
    · by_cases h3 : rid ≤ 58 ∨ 124 ≤ rid
      · exact addScRow_spec_z2 csz3 ex0 ex1 nY5 rid wt s j (by omega)
      · by_cases h4 : rid ≤ 71
        · exact addScRow_spec_s0 csz3 ex0 ex1 nY5 rid wt s j (by omega)
        · by_cases h5 : rid ≤ 84
          · exact addScRow_spec_s1 csz3 ex0 ex1 nY5 rid wt s j (by omega)
          · by_cases h6 : rid ≤ 97
            · exact addScRow_spec_s2 csz3 ex0 ex1 nY5 rid wt s j (by omega)
            · by_cases h7 : rid ≤ 110
              · exact addScRow_spec_s3 csz3 ex0 ex1 nY5 rid wt s j (by omega)
              · exact addScRow_spec_s4 csz3 ex0 ex1 nY5 rid wt s j (by omega)

private lemma foldl_addScRow (csz3 ex0 ex1 nY5 : Nat) (j : Fin 14) :
    ∀ (ws : List (Nat × Nat)) (s : ScAcc), (∀ p ∈ ws, p.1 ≤ 133) →
      scAccVal (ws.foldl (fun acc p => addScRow csz3 ex0 ex1 nY5 p.1 p.2 acc) s) j =
      scAccVal s j + ws.foldl (fun acc p => acc + Int.ofNat p.2 * scCoeff csz3 ex0 ex1 nY5 p.1 j.1) 0
  | [], s, _ => by simp
  | p :: ws, s, hall => by
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_addScRow csz3 ex0 ex1 nY5 j ws (addScRow csz3 ex0 ex1 nY5 p.1 p.2 s) (fun q hq => hall q (List.mem_cons_of_mem _ hq)),
        addScRow_spec _ _ _ _ _ _ _ _ (hall p (List.mem_cons_self ..)),
        foldl_ws_shift (fun r => scCoeff csz3 ex0 ex1 nY5 r j.1) ws (Int.ofNat p.2 * scCoeff csz3 ex0 ex1 nY5 p.1 j.1)]
    omega

private lemma addRhsRow_spec_r0 (m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid wt rp rn : Nat)
    (hr : rid = 0 ∨ rid = 1 ∨ rid = 2 ∨ rid = 3 ∨ rid = 4 ∨ rid = 5 ∨ rid = 6 ∨ rid = 7 ∨ rid = 8 ∨ rid = 9 ∨ rid = 10 ∨ rid = 11 ∨ rid = 12 ∨ rid = 13) :
    let acc' := addRhsRow m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid wt (rp, rn)
    Int.ofNat acc'.1 - Int.ofNat acc'.2 =
    Int.ofNat rp - Int.ofNat rn + Int.ofNat wt * rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · dsimp only; rw [show addRhsRow m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 7 wt (rp, rn) = (if csz3 == 1 then (rp + 6 * wt, rn) else (rp, rn)) from rfl, show rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 7 = (if csz3 == 1 then 6 else 0) from rfl]; cases hc1 : (csz3 == 1) <;> simp only [hc1, Bool.false_eq_true, ↓reduceIte] <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_pk _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _

private lemma addRhsRow_spec_r1 (m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid wt rp rn : Nat)
    (hr : rid = 39 ∨ rid = 40 ∨ rid = 41 ∨ rid = 57 ∨ rid = 58 ∨ rid = 59 ∨ rid = 60 ∨ rid = 61 ∨ rid = 62 ∨ rid = 63 ∨ rid = 64 ∨ rid = 65 ∨ rid = 66 ∨ rid = 67) :
    let acc' := addRhsRow m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid wt (rp, rn)
    Int.ofNat acc'.1 - Int.ofNat acc'.2 =
    Int.ofNat rp - Int.ofNat rn + Int.ofNat wt * rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _

private lemma addRhsRow_spec_r2 (m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid wt rp rn : Nat)
    (hr : rid = 68 ∨ rid = 69 ∨ rid = 70 ∨ rid = 71 ∨ rid = 72 ∨ rid = 73 ∨ rid = 74 ∨ rid = 75 ∨ rid = 76 ∨ rid = 77 ∨ rid = 78 ∨ rid = 79 ∨ rid = 80 ∨ rid = 81) :
    let acc' := addRhsRow m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid wt (rp, rn)
    Int.ofNat acc'.1 - Int.ofNat acc'.2 =
    Int.ofNat rp - Int.ofNat rn + Int.ofNat wt * rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · dsimp only; rw [show addRhsRow m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 81 wt (rp, rn) = (if csz3 == 1 then (rp + 6 * wt, rn) else (rp, rn)) from rfl, show rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 81 = (if csz3 == 1 then 6 else 0) from rfl]; cases hc1 : (csz3 == 1) <;> simp only [hc1, Bool.false_eq_true, ↓reduceIte] <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_pk _ _ _ _

private lemma addRhsRow_spec_r3 (m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid wt rp rn : Nat)
    (hr : rid = 82 ∨ rid = 83 ∨ rid = 84 ∨ rid = 85 ∨ rid = 86 ∨ rid = 87 ∨ rid = 88 ∨ rid = 89 ∨ rid = 90 ∨ rid = 91 ∨ rid = 92 ∨ rid = 93 ∨ rid = 94 ∨ rid = 95) :
    let acc' := addRhsRow m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid wt (rp, rn)
    Int.ofNat acc'.1 - Int.ofNat acc'.2 =
    Int.ofNat rp - Int.ofNat rn + Int.ofNat wt * rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · dsimp only; rw [show addRhsRow m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 84 wt (rp, rn) = (if csz3 == 1 then (rp + 6 * wt, rn + 4 * (nY5 - (kE0 + kE1 + kE2)) * wt) else (rp, rn)) from rfl, show rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 84 = (if csz3 == 1 then 6 - Int.ofNat (4 * (nY5 - (kE0 + kE1 + kE2))) else 0) from rfl]; cases hc1 : (csz3 == 1) <;> simp only [hc1, Bool.false_eq_true, ↓reduceIte] <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_pn _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · dsimp only; rw [show addRhsRow m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 89 wt (rp, rn) = (if Nat.blt 0 (5 - nY5) then (rp, rn + 4 * nY5 * wt) else (rp, rn)) from rfl, show rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 89 = (if Nat.blt 0 (5 - nY5) then -Int.ofNat (4 * nY5) else 0) from rfl]; cases hnp : Nat.blt 0 (5 - nY5) <;> simp only [hnp, Bool.false_eq_true, ↓reduceIte] <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_nk _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _

private lemma addRhsRow_spec_r4 (m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid wt rp rn : Nat)
    (hr : rid = 96 ∨ rid = 97 ∨ rid = 98 ∨ rid = 99 ∨ rid = 100 ∨ rid = 101 ∨ rid = 102 ∨ rid = 103 ∨ rid = 104 ∨ rid = 105 ∨ rid = 106 ∨ rid = 107 ∨ rid = 108 ∨ rid = 109) :
    let acc' := addRhsRow m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid wt (rp, rn)
    Int.ofNat acc'.1 - Int.ofNat acc'.2 =
    Int.ofNat rp - Int.ofNat rn + Int.ofNat wt * rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · dsimp only; rw [show addRhsRow m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 97 wt (rp, rn) = (if csz3 == 1 then (rp + 6 * wt, rn) else (rp, rn)) from rfl, show rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 97 = (if csz3 == 1 then 6 else 0) from rfl]; cases hc1 : (csz3 == 1) <;> simp only [hc1, Bool.false_eq_true, ↓reduceIte] <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_pk _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · dsimp only; rw [show addRhsRow m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 100 wt (rp, rn) = (if ex0 == 0 then (rp + (3 - pop5 m1 + 1) * wt, rn) else (rp, rn)) from rfl, show rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 100 = (if ex0 == 0 then Int.ofNat (3 - pop5 m1 + 1) else 0) from rfl]; cases he0 : (ex0 == 0) <;> simp only [he0, Bool.false_eq_true, ↓reduceIte] <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_pk _ _ _ _
  · dsimp only; rw [show addRhsRow m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 101 wt (rp, rn) = (if ex1 == 0 then (rp + (3 - pop5 m2 + 1) * wt, rn) else (rp, rn)) from rfl, show rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 101 = (if ex1 == 0 then Int.ofNat (3 - pop5 m2 + 1) else 0) from rfl]; cases he1 : (ex1 == 0) <;> simp only [he1, Bool.false_eq_true, ↓reduceIte] <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_pk _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _

private lemma addRhsRow_spec_r5 (m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid wt rp rn : Nat)
    (hr : rid = 110 ∨ rid = 111 ∨ rid = 112 ∨ rid = 113 ∨ rid = 114 ∨ rid = 115 ∨ rid = 116 ∨ rid = 117 ∨ rid = 118 ∨ rid = 119 ∨ rid = 120 ∨ rid = 121 ∨ rid = 122 ∨ rid = 123) :
    let acc' := addRhsRow m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid wt (rp, rn)
    Int.ofNat acc'.1 - Int.ofNat acc'.2 =
    Int.ofNat rp - Int.ofNat rn + Int.ofNat wt * rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _
  · first | exact sc_eq_0 _ _ _ | exact sc_eq_p1 _ _ _ | exact sc_eq_n1 _ _ _ | exact sc_eq_pk _ _ _ _ | exact sc_eq_nk _ _ _ _ | exact sc_eq_pn _ _ _ _ _ | exact sc_eq_pn1 _ _ _ _ _ _

private lemma addRhsRow_spec (m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid wt : Nat) (acc : Nat × Nat)
    (hrid : rid ≤ 133) :
    let acc' := addRhsRow m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid wt acc
    Int.ofNat acc'.1 - Int.ofNat acc'.2 =
    Int.ofNat acc.1 - Int.ofNat acc.2 + Int.ofNat wt * rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid := by
  rcases acc with ⟨rp, rn⟩
  by_cases h14 : 14 ≤ rid ∧ rid ≤ 38
  · dsimp only; unfold addRhsRow rowRhs
    simp only [Nat.ble_eq.mpr h14.1, Nat.ble_eq.mpr h14.2, Bool.and_self, ↓reduceIte]
    split_ifs <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_pk _ _ _ _
  · by_cases h42 : 42 ≤ rid ∧ rid ≤ 56
    · have hf14 : (Nat.ble 14 rid && Nat.ble rid 38) = false := by
        have : Nat.ble rid 38 = false := Bool.eq_false_iff.mpr fun h => by rw [Nat.ble_eq] at h; omega
        simp [this]
      dsimp only; unfold addRhsRow rowRhs
      simp only [hf14, Bool.false_eq_true, Nat.ble_eq.mpr h42.1, Nat.ble_eq.mpr h42.2, Bool.and_self, ↓reduceIte]
      exact sc_eq_0 _ _ _
    · by_cases h124 : 124 ≤ rid ∧ rid ≤ 133
      · have hf14 : (Nat.ble 14 rid && Nat.ble rid 38) = false := by
          have : Nat.ble rid 38 = false := Bool.eq_false_iff.mpr fun h => by rw [Nat.ble_eq] at h; omega
          simp [this]
        have hf42 : (Nat.ble 42 rid && Nat.ble rid 56) = false := by
          have : Nat.ble rid 56 = false := Bool.eq_false_iff.mpr fun h => by rw [Nat.ble_eq] at h; omega
          simp [this]
        dsimp only; unfold addRhsRow rowRhs
        simp only [hf14, hf42, Bool.false_eq_true, Nat.ble_eq.mpr h124.1, Nat.ble_eq.mpr h124.2, Bool.and_self, ↓reduceIte]
        split_ifs <;> first | exact sc_eq_0 _ _ _ | exact sc_eq_pk _ _ _ _
      · by_cases hc0 : rid ≤ 13
        · exact addRhsRow_spec_r0 m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid wt rp rn (by omega)
        · by_cases hc1 : rid ≤ 67
          · exact addRhsRow_spec_r1 m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid wt rp rn (by omega)
          · by_cases hc2 : rid ≤ 81
            · exact addRhsRow_spec_r2 m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid wt rp rn (by omega)
            · by_cases hc3 : rid ≤ 95
              · exact addRhsRow_spec_r3 m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid wt rp rn (by omega)
              · by_cases hc4 : rid ≤ 109
                · exact addRhsRow_spec_r4 m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid wt rp rn (by omega)
                · exact addRhsRow_spec_r5 m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid wt rp rn (by omega)

private lemma foldl_addRhsRow (m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 : Nat) :
    ∀ (ws : List (Nat × Nat)) (acc : Nat × Nat), (∀ p ∈ ws, p.1 ≤ 133) →
      let r := ws.foldl (fun a p => addRhsRow m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 p.1 p.2 a) acc
      Int.ofNat r.1 - Int.ofNat r.2 =
      Int.ofNat acc.1 - Int.ofNat acc.2 +
      ws.foldl (fun a p => a + Int.ofNat p.2 * rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 p.1) 0
  | [], acc, _ => by simp
  | p :: ws, acc, hall => by
    simp only [List.foldl_cons, Int.zero_add]
    have h1 := foldl_addRhsRow m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 ws (addRhsRow m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 p.1 p.2 acc) (fun q hq => hall q (List.mem_cons_of_mem _ hq))
    have h2 := addRhsRow_spec m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 p.1 p.2 acc (hall p (List.mem_cons_self ..))
    have h3 := foldl_ws_shift (fun r => rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 r) ws (Int.ofNat p.2 * rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 p.1)
    dsimp only at h1 h2; omega

private lemma if_not_false_true {c b : Bool} (h : (if !c then false else b) = true) : c = true ∧ b = true := by
  cases c <;> simp_all

private lemma checkFarkasLeafFast_false {m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 needMode pMin pMax : Nat}
    {w0 w1 w2 w3 w4 : List NyWOpt} {m0 m1' m2' m3' m4' mp : Int} {ws : List (Nat × Nat)}
    (hchk : checkFarkasLeafFast m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 needMode pMin pMax w0 w1 w2 w3 w4 m0 m1' m2' m3' m4' mp ws = true)
    {o0 o1 o2 o3 o4 : NyWOpt} {pt : NyPt} {sc : Fin 14 → Int}
    (h0 : o0 ∈ w0) (h1 : o1 ∈ w1) (h2 : o2 ∈ w2) (h3 : o3 ∈ w3) (h4 : o4 ∈ w4)
    (hpt : PtValid m1 m2 csz3 ex0 ex1 nY5 kE0 kE1 kE2 pMin pMax pt)
    (hsc_nn : ∀ j : Fin 14, 0 ≤ sc j)
    (hrows : ∀ rid, rowAllowed needMode rid = true →
      wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 0 o0 + wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 1 o1 +
      wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 2 o2 + wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 3 o3 +
      wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 4 o4 + ptCoeff csz3 nY5 kE0 kE1 kE2 rid pt +
      scSum csz3 ex0 ex1 nY5 sc rid ≤ rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid) : False := by
  unfold checkFarkasLeafFast at hchk
  obtain ⟨hall', hchk⟩ := if_not_false_true hchk
  dsimp only at hchk
  obtain ⟨hsc', hchk⟩ := if_not_false_true hchk
  obtain ⟨hlt', hchk⟩ := if_not_false_true hchk
  obtain ⟨hw0', hchk⟩ := if_not_false_true hchk
  obtain ⟨hw1', hchk⟩ := if_not_false_true hchk
  obtain ⟨hw2', hchk⟩ := if_not_false_true hchk
  obtain ⟨hw3', hchk⟩ := if_not_false_true hchk
  obtain ⟨hw4', hchk⟩ := if_not_false_true hchk
  have hle0 := flatWGe_sound (List.all_eq_true.mp hw0' o0 h0)
  have hle1 := flatWGe_sound (List.all_eq_true.mp hw1' o1 h1)
  have hle2 := flatWGe_sound (List.all_eq_true.mp hw2' o2 h2)
  have hle3 := flatWGe_sound (List.all_eq_true.mp hw3' o3 h3)
  have hle4 := flatWGe_sound (List.all_eq_true.mp hw4' o4 h4)
  have hlep := ptsAllGe_sound hchk hpt
  have hall133 : ∀ p ∈ ws, p.1 ≤ 133 := fun p hp => rowAllowed_le133 (List.all_eq_true.mp hall' p hp)
  rw [foldl_addWRow _ _ _ _ _ _ _ _ _ _ hall133] at hle0 hle1 hle2 hle3 hle4
  rw [foldl_addPtRow] at hlep
  have hW0z : evalWLinInt nY5 kE0 kE1 kE2 {} o0 = 0 := by simp [evalWLinInt]
  have hW1z : evalWLinInt nY5 kE0 kE1 kE2 {} o1 = 0 := by simp [evalWLinInt]
  have hW2z : evalWLinInt nY5 kE0 kE1 kE2 {} o2 = 0 := by simp [evalWLinInt]
  have hW3z : evalWLinInt nY5 kE0 kE1 kE2 {} o3 = 0 := by simp [evalWLinInt]
  have hW4z : evalWLinInt nY5 kE0 kE1 kE2 {} o4 = 0 := by simp [evalWLinInt]
  have hPtz : evalPtLinInt csz3 kE0 kE1 kE2 {} pt = 0 := by simp [evalPtLinInt]
  rw [hW0z, Int.zero_add, intPN_val] at hle0
  rw [hW1z, Int.zero_add, intPN_val] at hle1
  rw [hW2z, Int.zero_add, intPN_val] at hle2
  rw [hW3z, Int.zero_add, intPN_val] at hle3
  rw [hW4z, Int.zero_add, intPN_val] at hle4
  rw [hPtz, Int.zero_add, intPN_val] at hlep
  have hrhs := foldl_addRhsRow m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 ws (0, 0) hall133
  dsimp only at hrhs
  have hgt : ws.foldl (fun a p => a + Int.ofNat p.2 * rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 p.1) 0 <
      m0 + m1' + m2' + m3' + m4' + mp := by
    have hb := Nat.blt_eq.mp hlt'
    have h0v := intPN_val m0; have h1v := intPN_val m1'; have h2v := intPN_val m2'
    have h3v := intPN_val m3'; have h4v := intPN_val m4'; have hpv := intPN_val mp
    simp only [Int.ofNat_eq_natCast] at hrhs h0v h1v h2v h3v h4v hpv ⊢; omega
  have hcomb := foldl_ws_le
    (fun rid =>
      wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 0 o0 + wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 1 o1 +
      wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 2 o2 + wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 3 o3 +
      wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 4 o4 + ptCoeff csz3 nY5 kE0 kE1 kE2 rid pt +
      scSum csz3 ex0 ex1 nY5 sc rid)
    (fun rid => rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid) ws
    (fun p hp => hrows p.1 (List.all_eq_true.mp hall' p hp))
  have h_1 := foldl_ws_add (fun r => wCoeff forbE csz3 nY5 kE0 kE1 kE2 r 0 o0) (fun r => wCoeff forbE csz3 nY5 kE0 kE1 kE2 r 1 o1) ws
  have h_2 := foldl_ws_add (fun r => wCoeff forbE csz3 nY5 kE0 kE1 kE2 r 0 o0 + wCoeff forbE csz3 nY5 kE0 kE1 kE2 r 1 o1) (fun r => wCoeff forbE csz3 nY5 kE0 kE1 kE2 r 2 o2) ws
  have h_3 := foldl_ws_add (fun r => wCoeff forbE csz3 nY5 kE0 kE1 kE2 r 0 o0 + wCoeff forbE csz3 nY5 kE0 kE1 kE2 r 1 o1 + wCoeff forbE csz3 nY5 kE0 kE1 kE2 r 2 o2) (fun r => wCoeff forbE csz3 nY5 kE0 kE1 kE2 r 3 o3) ws
  have h_4 := foldl_ws_add (fun r => wCoeff forbE csz3 nY5 kE0 kE1 kE2 r 0 o0 + wCoeff forbE csz3 nY5 kE0 kE1 kE2 r 1 o1 + wCoeff forbE csz3 nY5 kE0 kE1 kE2 r 2 o2 + wCoeff forbE csz3 nY5 kE0 kE1 kE2 r 3 o3) (fun r => wCoeff forbE csz3 nY5 kE0 kE1 kE2 r 4 o4) ws
  have h_5 := foldl_ws_add (fun r => wCoeff forbE csz3 nY5 kE0 kE1 kE2 r 0 o0 + wCoeff forbE csz3 nY5 kE0 kE1 kE2 r 1 o1 + wCoeff forbE csz3 nY5 kE0 kE1 kE2 r 2 o2 + wCoeff forbE csz3 nY5 kE0 kE1 kE2 r 3 o3 + wCoeff forbE csz3 nY5 kE0 kE1 kE2 r 4 o4) (fun r => ptCoeff csz3 nY5 kE0 kE1 kE2 r pt) ws
  have h_6 := foldl_ws_add (fun r => wCoeff forbE csz3 nY5 kE0 kE1 kE2 r 0 o0 + wCoeff forbE csz3 nY5 kE0 kE1 kE2 r 1 o1 + wCoeff forbE csz3 nY5 kE0 kE1 kE2 r 2 o2 + wCoeff forbE csz3 nY5 kE0 kE1 kE2 r 3 o3 + wCoeff forbE csz3 nY5 kE0 kE1 kE2 r 4 o4 + ptCoeff csz3 nY5 kE0 kE1 kE2 r pt) (fun r => scSum csz3 ex0 ex1 nY5 sc r) ws
  rw [h_6, h_5, h_4, h_3, h_2, h_1] at hcomb
  have hsc_ge : 0 ≤ ws.foldl (fun a p => a + Int.ofNat p.2 * scSum csz3 ex0 ex1 nY5 sc p.1) 0 := by
    rw [foldl_ws_scSum]
    have hj (j : Fin 14) : 0 ≤ ws.foldl (fun a p => a + Int.ofNat p.2 * scCoeff csz3 ex0 ex1 nY5 p.1 j.1) 0 := by
      have h1 := scAccOk_val hsc' j
      rw [foldl_addScRow _ _ _ _ _ _ _ hall133] at h1
      have h0j : scAccVal {} j = 0 := by fin_cases j <;> rfl
      rw [h0j, Int.zero_add] at h1; exact h1
    have h0' := Int.mul_nonneg (hj 0) (hsc_nn 0); have h1' := Int.mul_nonneg (hj 1) (hsc_nn 1)
    have h2' := Int.mul_nonneg (hj 2) (hsc_nn 2); have h3' := Int.mul_nonneg (hj 3) (hsc_nn 3)
    have h4' := Int.mul_nonneg (hj 4) (hsc_nn 4); have h5' := Int.mul_nonneg (hj 5) (hsc_nn 5)
    have h6' := Int.mul_nonneg (hj 6) (hsc_nn 6); have h7' := Int.mul_nonneg (hj 7) (hsc_nn 7)
    have h8' := Int.mul_nonneg (hj 8) (hsc_nn 8); have h9' := Int.mul_nonneg (hj 9) (hsc_nn 9)
    have h10' := Int.mul_nonneg (hj 10) (hsc_nn 10); have h11' := Int.mul_nonneg (hj 11) (hsc_nn 11)
    have h12' := Int.mul_nonneg (hj 12) (hsc_nn 12); have h13' := Int.mul_nonneg (hj 13) (hsc_nn 13)
    simp only [show (0 : Fin 14).1 = 0 from rfl, show (1 : Fin 14).1 = 1 from rfl, show (2 : Fin 14).1 = 2 from rfl, show (3 : Fin 14).1 = 3 from rfl, show (4 : Fin 14).1 = 4 from rfl, show (5 : Fin 14).1 = 5 from rfl, show (6 : Fin 14).1 = 6 from rfl, show (7 : Fin 14).1 = 7 from rfl, show (8 : Fin 14).1 = 8 from rfl, show (9 : Fin 14).1 = 9 from rfl, show (10 : Fin 14).1 = 10 from rfl, show (11 : Fin 14).1 = 11 from rfl, show (12 : Fin 14).1 = 12 from rfl, show (13 : Fin 14).1 = 13 from rfl] at h0' h1' h2' h3' h4' h5' h6' h7' h8' h9' h10' h11' h12' h13'
    omega
  omega

private lemma checkNyCertFast_false {m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 : Nat}
    {o0 o1 o2 o3 o4 : NyWOpt} {pt : NyPt} {sc : Fin 14 → Int}
    (hsc_nn : ∀ j : Fin 14, 0 ≤ sc j)
    (hrows0 : ∀ rid, (Nat.ble rid 115 || (Nat.ble 124 rid && Nat.ble rid 133)) = true →
      wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 0 o0 + wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 1 o1 +
      wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 2 o2 + wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 3 o3 +
      wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 4 o4 + ptCoeff csz3 nY5 kE0 kE1 kE2 rid pt +
      scSum csz3 ex0 ex1 nY5 sc rid ≤ rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid)
    (hneed1 : 1 ≤ sc 1 → -sc 4 ≤ -Int.ofNat (kE0 + kE1 + kE2 + 3) ∧ Int.ofNat pt.base + sc 1 - sc 10 ≤ -4)
    (hneed3 : 1 ≤ sc 2 → -sc 4 ≤ -Int.ofNat (kE0 + kE1 + kE2 + 2) ∧ Int.ofNat pt.base + sc 2 - sc 10 ≤ -2) :
    ∀ (cert : NyCert) (needMode pMin pMax : Nat) (w0 w1 w2 w3 w4 : List NyWOpt),
      (needMode = 1 → 1 ≤ sc 1) →
      (needMode = 2 → sc 1 ≤ 0 ∧ sc 2 ≤ 0) →
      (needMode = 3 → sc 1 ≤ 0 ∧ 1 ≤ sc 2) →
      o0 ∈ w0 → o1 ∈ w1 → o2 ∈ w2 → o3 ∈ w3 → o4 ∈ w4 →
      PtValid m1 m2 csz3 ex0 ex1 nY5 kE0 kE1 kE2 pMin pMax pt →
      checkNyCertFast m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 needMode pMin pMax w0 w1 w2 w3 w4 cert = true → False
  | .empty, _, pMin, pMax, w0, w1, w2, w3, w4, _, _, _, h0, h1, h2, h3, h4, hpt, hchk => by
    unfold checkNyCertFast at hchk
    simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hchk
    rcases hchk with (((((rfl | rfl) | rfl) | rfl) | rfl) | hf)
    · exact nomatch h0
    · exact nomatch h1
    · exact nomatch h2
    · exact nomatch h3
    · exact nomatch h4
    · exact ptsAnyFast_false_sound hf hpt
  | .farkas m0 m1' m2' m3' m4' mp ws, nm, pMin, pMax, w0, w1, w2, w3, w4, hnm1, hnm2, hnm3, h0, h1, h2, h3, h4, hpt, hchk => by
    refine checkFarkasLeafFast_false hchk h0 h1 h2 h3 h4 hpt hsc_nn (fun rid hallow => ?_)
    unfold rowAllowed at hallow
    by_cases h115 : (Nat.ble rid 115 || (Nat.ble 124 rid && Nat.ble rid 133)) = true
    · exact hrows0 rid h115
    · rw [if_neg (by simp [h115])] at hallow
      cases nm with
      | zero => exact nomatch hallow
      | succ nm' =>
        cases nm' with
        | zero =>
          have hn1 := hnm1 rfl
          have ⟨hu3, hac⟩ := hneed1 hn1
          simp only [Bool.or_eq_true, beq_iff_eq] at hallow
          rcases hallow with (rfl | rfl) | rfl
          · change (0 : Int) + 0 + 0 + 0 + 0 + 0 + (0 * sc 0 + (-1) * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13) ≤ -1; omega
          · change (0 : Int) + 0 + 0 + 0 + 0 + 0 + (0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + (-1) * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13) ≤ -Int.ofNat (kE0 + kE1 + kE2 + 3); omega
          · change (0 : Int) + 0 + 0 + 0 + 0 + Int.ofNat pt.base + (0 * sc 0 + 1 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + (-1) * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13) ≤ -4; omega
        | succ nm'' =>
          cases nm'' with
          | zero =>
            have ⟨hn0, hnd⟩ := hnm2 rfl
            simp only [Bool.or_eq_true, beq_iff_eq] at hallow
            rcases hallow with rfl | rfl
            · change (0 : Int) + 0 + 0 + 0 + 0 + 0 + (0 * sc 0 + 1 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13) ≤ 0; omega
            · change (0 : Int) + 0 + 0 + 0 + 0 + 0 + (0 * sc 0 + 0 * sc 1 + 1 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13) ≤ 0; omega
          | succ nm3 =>
            cases nm3 with
            | zero =>
              have ⟨hn0, hnd⟩ := hnm3 rfl
              have ⟨hu3, hac⟩ := hneed3 hnd
              simp only [Bool.or_eq_true, beq_iff_eq] at hallow
              rcases hallow with ((rfl | rfl) | rfl) | rfl
              · change (0 : Int) + 0 + 0 + 0 + 0 + 0 + (0 * sc 0 + 1 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13) ≤ 0; omega
              · change (0 : Int) + 0 + 0 + 0 + 0 + 0 + (0 * sc 0 + 0 * sc 1 + (-1) * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13) ≤ -1; omega
              · change (0 : Int) + 0 + 0 + 0 + 0 + 0 + (0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + (-1) * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13) ≤ -Int.ofNat (kE0 + kE1 + kE2 + 2); omega
              · change (0 : Int) + 0 + 0 + 0 + 0 + Int.ofNat pt.base + (0 * sc 0 + 0 * sc 1 + 1 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + (-1) * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13) ≤ -2; omega
            | succ _ => exact nomatch hallow
  | .splitNeed c1 c2 c3, _, pMin, pMax, w0, w1, w2, w3, w4, _, _, _, h0, h1, h2, h3, h4, hpt, hchk => by
    unfold checkNyCertFast at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hc1, hc2⟩, hc3⟩
    by_cases h1ge : 1 ≤ sc 1
    · exact checkNyCertFast_false hsc_nn hrows0 hneed1 hneed3 c1 1 pMin pMax w0 w1 w2 w3 w4 (fun _ => h1ge) (by omega) (by omega) h0 h1 h2 h3 h4 hpt hc1
    · have h1le : sc 1 ≤ 0 := by omega
      by_cases h2ge : 1 ≤ sc 2
      · exact checkNyCertFast_false hsc_nn hrows0 hneed1 hneed3 c3 3 pMin pMax w0 w1 w2 w3 w4 (by omega) (by omega) (fun _ => ⟨h1le, h2ge⟩) h0 h1 h2 h3 h4 hpt hc3
      · exact checkNyCertFast_false hsc_nn hrows0 hneed1 hneed3 c2 2 pMin pMax w0 w1 w2 w3 w4 (by omega) (fun _ => ⟨h1le, by omega⟩) (by omega) h0 h1 h2 h3 h4 hpt hc2
  | .splitW w kind cT cF, nm, pMin, pMax, w0, w1, w2, w3, w4, hnm1, hnm2, hnm3, h0, h1, h2, h3, h4, hpt, hchk => by
    unfold checkNyCertFast at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hcT, hcF⟩
    let ow := match w with | 0 => o0 | 1 => o1 | 2 => o2 | 3 => o3 | _ => o4
    by_cases hp : wPred kind ow = true
    · refine checkNyCertFast_false hsc_nn hrows0 hneed1 hneed3 cT nm pMin pMax _ _ _ _ _ hnm1 hnm2 hnm3 ?_ ?_ ?_ ?_ ?_ hpt hcT
      · by_cases hw : (0 == w) = true
        · rw [if_pos hw]; rw [List.mem_filter]; refine ⟨h0, ?_⟩; have : w = 0 := (beq_iff_eq.mp hw).symm; subst this; exact hp
        · rw [if_neg hw]; exact h0
      · by_cases hw : (1 == w) = true
        · rw [if_pos hw]; rw [List.mem_filter]; refine ⟨h1, ?_⟩; have : w = 1 := (beq_iff_eq.mp hw).symm; subst this; exact hp
        · rw [if_neg hw]; exact h1
      · by_cases hw : (2 == w) = true
        · rw [if_pos hw]; rw [List.mem_filter]; refine ⟨h2, ?_⟩; have : w = 2 := (beq_iff_eq.mp hw).symm; subst this; exact hp
        · rw [if_neg hw]; exact h2
      · by_cases hw : (3 == w) = true
        · rw [if_pos hw]; rw [List.mem_filter]; refine ⟨h3, ?_⟩; have : w = 3 := (beq_iff_eq.mp hw).symm; subst this; exact hp
        · rw [if_neg hw]; exact h3
      · by_cases hw : (4 == w) = true
        · rw [if_pos hw]; rw [List.mem_filter]; refine ⟨h4, ?_⟩; have : w = 4 := (beq_iff_eq.mp hw).symm; subst this; exact hp
        · rw [if_neg hw]; exact h4
    · have hpn : (!wPred kind ow) = true := by cases h : wPred kind ow <;> simp_all
      refine checkNyCertFast_false hsc_nn hrows0 hneed1 hneed3 cF nm pMin pMax _ _ _ _ _ hnm1 hnm2 hnm3 ?_ ?_ ?_ ?_ ?_ hpt hcF
      · by_cases hw : (0 == w) = true
        · rw [if_pos hw]; rw [List.mem_filter]; refine ⟨h0, ?_⟩; have : w = 0 := (beq_iff_eq.mp hw).symm; subst this; exact hpn
        · rw [if_neg hw]; exact h0
      · by_cases hw : (1 == w) = true
        · rw [if_pos hw]; rw [List.mem_filter]; refine ⟨h1, ?_⟩; have : w = 1 := (beq_iff_eq.mp hw).symm; subst this; exact hpn
        · rw [if_neg hw]; exact h1
      · by_cases hw : (2 == w) = true
        · rw [if_pos hw]; rw [List.mem_filter]; refine ⟨h2, ?_⟩; have : w = 2 := (beq_iff_eq.mp hw).symm; subst this; exact hpn
        · rw [if_neg hw]; exact h2
      · by_cases hw : (3 == w) = true
        · rw [if_pos hw]; rw [List.mem_filter]; refine ⟨h3, ?_⟩; have : w = 3 := (beq_iff_eq.mp hw).symm; subst this; exact hpn
        · rw [if_neg hw]; exact h3
      · by_cases hw : (4 == w) = true
        · rw [if_pos hw]; rw [List.mem_filter]; refine ⟨h4, ?_⟩; have : w = 4 := (beq_iff_eq.mp hw).symm; subst this; exact hpn
        · rw [if_neg hw]; exact h4
  | .splitP fl cL cG, nm, pMin, pMax, w0, w1, w2, w3, w4, hnm1, hnm2, hnm3, h0, h1, h2, h3, h4, hpt, hchk => by
    unfold checkNyCertFast at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hcL, hcG⟩
    rcases hpt with ⟨a1, a2, a3, a4, hpmin, hpmax, rest⟩
    by_cases hle : pt.Pv ≤ fl
    · exact checkNyCertFast_false hsc_nn hrows0 hneed1 hneed3 cL nm pMin (minN pMax fl) w0 w1 w2 w3 w4 hnm1 hnm2 hnm3 h0 h1 h2 h3 h4
        ⟨a1, a2, a3, a4, hpmin, by rw [minN_eq]; omega, rest⟩ hcL
    · exact checkNyCertFast_false hsc_nn hrows0 hneed1 hneed3 cG nm (maxN pMin (fl + 1)) pMax w0 w1 w2 w3 w4 hnm1 hnm2 hnm3 h0 h1 h2 h3 h4
        ⟨a1, a2, a3, a4, by rw [maxN_eq]; omega, hpmax, rest⟩ hcG

private lemma checkSliceGoFast_mem {m1 m2 forbE csz3 ex0 ex1 : Nat} {w0 w1 w2 w3 w4 : List NyWOpt} :
    ∀ (keys : List (Nat × Nat × Nat × Nat)) (cs : List NyCert) {nY5 kE0 kE1 kE2 : Nat} {pt : NyPt},
      checkSliceGoFast m1 m2 forbE csz3 ex0 ex1 w0 w1 w2 w3 w4 keys cs = true →
      (nY5, kE0, kE1, kE2) ∈ keys →
      PtValid m1 m2 csz3 ex0 ex1 nY5 kE0 kE1 kE2 0 16 pt →
      ∃ c, checkNyCertFast m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 0 0 16 w0 w1 w2 w3 w4 c = true
  | [], _, _, _, _, _, _, _, hmem, _ => nomatch hmem
  | (n', k0', k1', k2') :: rest, cs, nY5, kE0, kE1, kE2, pt, hchk, hmem, hpt => by
    unfold checkSliceGoFast at hchk
    by_cases hem : ptsAnyFast m1 m2 csz3 ex0 ex1 n' k0' k1' k2' 0 16 = false
    · have ht : (!ptsAnyFast m1 m2 csz3 ex0 ex1 n' k0' k1' k2' 0 16) = true := by rw [hem]; rfl
      rw [if_pos ht] at hchk
      rcases List.mem_cons.mp hmem with heq | hmem'
      · rcases Prod.mk.inj heq with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
        exact absurd hpt (fun hv => ptsAnyFast_false_sound hem hv)
      · exact checkSliceGoFast_mem rest cs hchk hmem' hpt
    · have hf : (!ptsAnyFast m1 m2 csz3 ex0 ex1 n' k0' k1' k2' 0 16) = false := by
        cases h : ptsAnyFast m1 m2 csz3 ex0 ex1 n' k0' k1' k2' 0 16 <;> simp_all
      rw [if_neg (by rw [hf]; decide)] at hchk
      cases cs with
      | nil => exact nomatch hchk
      | cons c cs' =>
        simp only [Bool.and_eq_true] at hchk
        rcases List.mem_cons.mp hmem with heq | hmem'
        · rcases Prod.mk.inj heq with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
          exact ⟨c, hchk.1⟩
        · exact checkSliceGoFast_mem rest cs' hchk.2 hmem' hpt

private lemma checkSliceNy5_cert {m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 : Nat} {cs : List NyCert} {pt : NyPt}
    (hforb : forbE = or9 (maskToForb9 m1) (maskToForb9 m2))
    (hcs : checkSliceNy5 m1 m2 csz3 ex0 ex1 nY5 cs = true)
    (hk : (nY5, kE0, kE1, kE2) ∈ sliceKeysNy5 m1 m2 nY5)
    (hpt : PtValid m1 m2 csz3 ex0 ex1 nY5 kE0 kE1 kE2 0 16 pt) :
    ∃ c, checkNyCertFast m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 0 0 16
      (buildWOptsFast m1 m2 csz3 0 forbE ex0 ex1) (buildWOptsFast m1 m2 csz3 1 forbE ex0 ex1)
      (buildWOptsFast m1 m2 csz3 2 forbE ex0 ex1) (buildWOptsFast m1 m2 csz3 3 forbE ex0 ex1)
      (buildWOptsFast m1 m2 csz3 4 forbE ex0 ex1) c = true := by
  subst hforb; unfold checkSliceNy5 at hcs
  exact checkSliceGoFast_mem _ cs hcs hk hpt

private lemma b2n_le1 (b : Bool) : b2n b ≤ 1 := by cases b <;> decide
private lemma b2n_imp {a b : Bool} (h : a = true → b = true) : b2n a ≤ b2n b := by
  cases a <;> cases b <;> simp_all [b2n]

private lemma bit_or3_eq7 {a b : Nat} (h : or3 a b = 7) :
    (bit a 0 = true ∨ bit b 0 = true) ∧ (bit a 1 = true ∨ bit b 1 = true) ∧ (bit a 2 = true ∨ bit b 2 = true) := by
  unfold or3 at h
  cases ha0 : bit a 0 <;> cases hb0 : bit b 0 <;>
  cases ha1 : bit a 1 <;> cases hb1 : bit b 1 <;>
  cases ha2 : bit a 2 <;> cases hb2 : bit b 2 <;>
  simp_all [b2n]

private lemma edge_bip_int {e : Bool} {ca cb : Int}
    (h1 : ca = -1 ∨ ca = 0 ∨ ca = 1) (h2 : cb = -1 ∨ cb = 0 ∨ cb = 1)
    (hbad : e = true → ¬ (ca = 1 ∧ cb = 1))
    (h0 : e = true → ca = 1 → cb = -1) (h0' : e = true → cb = 1 → ca = -1) :
    Int.ofNat (b2n e) * ca + Int.ofNat (b2n e) * cb ≤ 0 := by
  cases e
  · simp [b2n]
  · simp only [b2n]
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · exfalso; have := h0' rfl rfl; contradiction
    · decide
    · exfalso; have := h0 rfl rfl; contradiction
    · exact absurd ⟨rfl, rfl⟩ (hbad rfl)

private lemma b2n_eq_ite (b : Bool) : b2n b = if b then 1 else 0 := rfl

private lemma degW_le_degMax {ew forbE : Nat}
    (hforb : ∀ i < 9, bit forbE i = true → bit ew i = false) (w : Nat) (hw : w < 5) :
    degW ew w ≤ degMax forbE w := by
  have he (i : Nat) (hi : i < 9) : b2n (bit ew i) ≤ b2n (!bit forbE i) :=
    b2n_imp fun h => by
      cases hf : bit forbE i
      · rfl
      · exact absurd h (by rw [hforb i hi hf]; decide)
  have h0 := he 0 (by decide); have h1 := he 1 (by decide); have h2 := he 2 (by decide)
  have h3 := he 3 (by decide); have h4 := he 4 (by decide); have h5 := he 5 (by decide)
  have h6 := he 6 (by decide); have h7 := he 7 (by decide); have h8 := he 8 (by decide)
  have hbf : b2n false = 0 := rfl
  match w with
  | 0 => change b2n (bit ew 0) + b2n (bit ew 1) + b2n (bit ew 2) + b2n (bit ew 3) ≤ 0 + b2n (!bit forbE 0) + b2n (!bit forbE 1) + b2n (!bit forbE 2) + b2n (!bit forbE 3); omega
  | 1 => change b2n (bit ew 0) + b2n (bit ew 4) + b2n (bit ew 5) + b2n (bit ew 6) ≤ b2n (!bit forbE 0) + 0 + b2n (!bit forbE 4) + b2n (!bit forbE 5) + b2n (!bit forbE 6); omega
  | 2 => change b2n (bit ew 1) + b2n (bit ew 4) + b2n (bit ew 7) + b2n (bit ew 8) ≤ b2n (!bit forbE 1) + b2n (!bit forbE 4) + 0 + b2n (!bit forbE 7) + b2n (!bit forbE 8); omega
  | 3 => change b2n (bit ew 2) + b2n (bit ew 5) + b2n (bit ew 7) ≤ b2n (!bit forbE 2) + b2n (!bit forbE 5) + b2n (!bit forbE 7) + 0 + 0; omega
  | 4 => change b2n (bit ew 3) + b2n (bit ew 6) + b2n (bit ew 8) ≤ b2n (!bit forbE 3) + b2n (!bit forbE 6) + b2n (!bit forbE 8) + 0 + 0; omega
  | w + 5 => omega

private lemma if_neg_true {P : Prop} [Decidable P] {b : Bool} (h : (if P then false else b) = true) :
    ¬ P ∧ b = true := by
  by_cases hp : P
  · rw [if_pos hp] at h; exact nomatch h
  · rw [if_neg hp] at h; exact ⟨hp, h⟩


private lemma b2n_false : b2n false = 0 := rfl
private lemma b2n_true : b2n true = 1 := rfl

private lemma edge_bip_of_or (e b1 b2 : Bool) (h : e = true → b1 = true ∨ b2 = true) :
    Int.ofNat (b2n e) * (if b1 then (-1 : Int) else 1) + Int.ofNat (b2n e) * (if b2 then (-1 : Int) else 1) ≤ 0 := by
  cases e <;> cases b1 <;> cases b2 <;> simp_all [b2n]

private lemma edge_cov_of_or (e f b1 b2 : Bool)
    (himp : e = true → b1 = true ∨ b2 = true) (hfi : f = true → e = false) :
    (if !b1 then Int.ofNat (b2n e) else 0) + (if !f && b2 then (-1 : Int) else 0) ≤ 0 := by
  cases e <;> cases f <;> cases b1 <;> cases b2 <;> simp_all [b2n]

private lemma edge_uh_int (e : Bool) (u1 u2 : Nat) (h : e = true → 7 ≤ u1 + u2) :
    Int.ofNat (b2n e) * (if Nat.ble u1 3 then (1 : Int) else if Nat.ble 4 u1 then -1 else 0) +
    Int.ofNat (b2n e) * (if Nat.ble u2 3 then (1 : Int) else if Nat.ble 4 u2 then -1 else 0) ≤ 0 := by
  cases e
  · simp [b2n]
  · have h7 := h rfl
    simp only [b2n_true, Int.ofNat_eq_natCast, Nat.cast_one, one_mul]
    split_ifs <;> simp only [Nat.ble_eq] at * <;> omega

private lemma edge_pt_int (e : Bool) (p1 p2 : Nat) (h : e = true → 14 ≤ p1 + p2) :
    Int.ofNat (b2n e) * (if Nat.ble p1 6 then (1 : Int) else if Nat.ble 8 p1 then -1 else 0) +
    Int.ofNat (b2n e) * (if Nat.ble p2 6 then (1 : Int) else if Nat.ble 8 p2 then -1 else 0) ≤ 0 := by
  cases e
  · simp [b2n]
  · have h14 := h rfl
    simp only [b2n_true, Int.ofNat_eq_natCast, Nat.cast_one, one_mul]
    split_ifs <;> simp only [Nat.ble_eq] at * <;> omega

private lemma mul_ite2_eq (d : Nat) (b : Bool) :
    Int.ofNat d * (if b then (-1 : Int) else 1) = if b then -Int.ofNat d else Int.ofNat d := by
  cases b <;> simp

private lemma mul_ite3_eq (d : Nat) (b1 b2 : Bool) :
    Int.ofNat d * (if b1 then (1 : Int) else if b2 then -1 else 0) =
    if b1 then Int.ofNat d else if b2 then -Int.ofNat d else 0 := by
  cases b1 <;> cases b2 <;> simp

private lemma add4_cov {b : Bool} {e0 e1 e2 e3 d : Nat} {x0 x1 x2 x3 : Int}
    (hd : d = e0 + e1 + e2 + e3)
    (ha : (if b then Int.ofNat e0 else 0) + x0 ≤ 0)
    (hb : (if b then Int.ofNat e1 else 0) + x1 ≤ 0)
    (hc : (if b then Int.ofNat e2 else 0) + x2 ≤ 0)
    (he : (if b then Int.ofNat e3 else 0) + x3 ≤ 0) :
    (if b then Int.ofNat d else 0) + x0 + x1 + x2 + x3 ≤ 0 := by
  subst hd; cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast, Nat.cast_add] at * <;> omega

private lemma add3_cov {b : Bool} {e0 e1 e2 d : Nat} {x0 x1 x2 : Int}
    (hd : d = e0 + e1 + e2)
    (ha : (if b then Int.ofNat e0 else 0) + x0 ≤ 0)
    (hb : (if b then Int.ofNat e1 else 0) + x1 ≤ 0)
    (hc : (if b then Int.ofNat e2 else 0) + x2 ≤ 0) :
    (if b then Int.ofNat d else 0) + x0 + x1 + x2 ≤ 0 := by
  subst hd; cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast, Nat.cast_add] at * <;> omega

private lemma wCoeff_14_38 (forbE csz3 nY5 kE0 kE1 kE2 rid w : Nat) (o : NyWOpt)
    (h1 : 14 ≤ rid) (h2 : rid ≤ 38) :
    wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid w o =
      let q := (rid - 14) / 5; let v := (rid - 14) % 5
      if q != v && adjOk forbE q v then
        if w == q then Int.ofNat o.dw else if w == v then -Int.ofNat o.dw else 0
      else 0 := by
  unfold wCoeff
  simp only [Nat.ble_eq.mpr h1, Nat.ble_eq.mpr h2, Bool.and_self, ↓reduceIte]

private lemma rowRhs_14_38 (m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid : Nat)
    (h1 : 14 ≤ rid) (h2 : rid ≤ 38) :
    rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid =
      let q := (rid - 14) / 5; let v := (rid - 14) % 5
      if q != v && adjOk forbE q v then Int.ofNat (degMax forbE q - 1) else 0 := by
  unfold rowRhs
  simp only [Nat.ble_eq.mpr h1, Nat.ble_eq.mpr h2, Bool.and_self, ↓reduceIte]

private lemma wCoeff_42_56 (forbE csz3 nY5 kE0 kE1 kE2 rid w : Nat) (o : NyWOpt)
    (h1 : 42 ≤ rid) (h2 : rid ≤ 56) :
    wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid w o =
      let j := (rid - 42) / 5; let q := (rid - 42) % 5
      if w == q then (if !bit o.u j then Int.ofNat o.dw else 0)
      else if adjOk forbE q w && bit o.u j then -1 else 0 := by
  have hf : (Nat.ble 14 rid && Nat.ble rid 38) = false := by
    have : Nat.ble rid 38 = false := Bool.eq_false_iff.mpr fun h => by rw [Nat.ble_eq] at h; omega
    simp [this]
  unfold wCoeff
  simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq.mpr h1, Nat.ble_eq.mpr h2, Bool.and_self]

private lemma rowRhs_42_56 (m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid : Nat)
    (h1 : 42 ≤ rid) (h2 : rid ≤ 56) :
    rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid = 0 := by
  have hf : (Nat.ble 14 rid && Nat.ble rid 38) = false := by
    have : Nat.ble rid 38 = false := Bool.eq_false_iff.mpr fun h => by rw [Nat.ble_eq] at h; omega
    simp [this]
  unfold rowRhs
  simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq.mpr h1, Nat.ble_eq.mpr h2, Bool.and_self]

set_option maxHeartbeats 400000 in
private lemma ny2_ew_rows_ok {ew forbE : Nat}
    (hforb : ∀ i < 9, bit forbE i = true → bit ew i = false)
    {o0 o1 o2 o3 o4 : NyWOpt}
    (hd0 : o0.dw = degW ew 0) (hd1 : o1.dw = degW ew 1) (hd2 : o2.dw = degW ew 2)
    (hd3 : o3.dw = degW ew 3) (hd4 : o4.dw = degW ew 4)
    (huOk : ∀ (ei _a _b : Nat) (oa ob : NyWOpt),
      ((ei = 0 ∧ oa = o0 ∧ ob = o1) ∨ (ei = 1 ∧ oa = o0 ∧ ob = o2) ∨ (ei = 2 ∧ oa = o0 ∧ ob = o3) ∨
       (ei = 3 ∧ oa = o0 ∧ ob = o4) ∨ (ei = 4 ∧ oa = o1 ∧ ob = o2) ∨ (ei = 5 ∧ oa = o1 ∧ ob = o3) ∨
       (ei = 6 ∧ oa = o1 ∧ ob = o4) ∨ (ei = 7 ∧ oa = o2 ∧ ob = o3) ∨ (ei = 8 ∧ oa = o2 ∧ ob = o4)) →
      bit ew ei = true → or3 oa.u ob.u = 7 ∧ 7 ≤ oa.uh + ob.uh ∧ 14 ≤ oa.pt + ob.pt)
    {csz3 nY5 kE0 kE1 kE2 m1 m2 ex0 ex1 : Nat}
    {rid : Nat} (hrid1 : 8 ≤ rid) (hrid2 : rid ≤ 58) :
    wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 0 o0 + wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 1 o1 +
    wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 2 o2 + wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 3 o3 +
    wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 4 o4 ≤ rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid := by
  have he (i : Nat) (hi : i < 9) : b2n (bit ew i) ≤ b2n (!bit forbE i) :=
    b2n_imp fun h => by cases hf : bit forbE i; rfl; exact absurd h (by rw [hforb i hi hf]; decide)
  have hle_i (i : Nat) (hi : i < 9) : b2n (bit ew i) ≤ 1 := b2n_le1 _
  have he0 := he 0 (by decide); have he1 := he 1 (by decide); have he2 := he 2 (by decide)
  have he3 := he 3 (by decide); have he4 := he 4 (by decide); have he5 := he 5 (by decide)
  have he6 := he 6 (by decide); have he7 := he 7 (by decide); have he8 := he 8 (by decide)
  have hb0 := hle_i 0 (by decide); have hb1 := hle_i 1 (by decide); have hb2 := hle_i 2 (by decide)
  have hb3 := hle_i 3 (by decide); have hb4 := hle_i 4 (by decide); have hb5 := hle_i 5 (by decide)
  have hb6 := hle_i 6 (by decide); have hb7 := hle_i 7 (by decide); have hb8 := hle_i 8 (by decide)
  have hdw0 : o0.dw = b2n (bit ew 0) + b2n (bit ew 1) + b2n (bit ew 2) + b2n (bit ew 3) := hd0
  have hdw1 : o1.dw = b2n (bit ew 0) + b2n (bit ew 4) + b2n (bit ew 5) + b2n (bit ew 6) := hd1
  have hdw2 : o2.dw = b2n (bit ew 1) + b2n (bit ew 4) + b2n (bit ew 7) + b2n (bit ew 8) := hd2
  have hdw3 : o3.dw = b2n (bit ew 2) + b2n (bit ew 5) + b2n (bit ew 7) := hd3
  have hdw4 : o4.dw = b2n (bit ew 3) + b2n (bit ew 6) + b2n (bit ew 8) := hd4
  -- Helper for bip rows (39, 40, 41, 57, 58)
  have hbip_sum (c0 c1 c2 c3 c4 : Int)
      (h01 : Int.ofNat (b2n (bit ew 0)) * c0 + Int.ofNat (b2n (bit ew 0)) * c1 ≤ 0)
      (h02 : Int.ofNat (b2n (bit ew 1)) * c0 + Int.ofNat (b2n (bit ew 1)) * c2 ≤ 0)
      (h03 : Int.ofNat (b2n (bit ew 2)) * c0 + Int.ofNat (b2n (bit ew 2)) * c3 ≤ 0)
      (h04 : Int.ofNat (b2n (bit ew 3)) * c0 + Int.ofNat (b2n (bit ew 3)) * c4 ≤ 0)
      (h12 : Int.ofNat (b2n (bit ew 4)) * c1 + Int.ofNat (b2n (bit ew 4)) * c2 ≤ 0)
      (h13 : Int.ofNat (b2n (bit ew 5)) * c1 + Int.ofNat (b2n (bit ew 5)) * c3 ≤ 0)
      (h14 : Int.ofNat (b2n (bit ew 6)) * c1 + Int.ofNat (b2n (bit ew 6)) * c4 ≤ 0)
      (h23 : Int.ofNat (b2n (bit ew 7)) * c2 + Int.ofNat (b2n (bit ew 7)) * c3 ≤ 0)
      (h24 : Int.ofNat (b2n (bit ew 8)) * c2 + Int.ofNat (b2n (bit ew 8)) * c4 ≤ 0) :
      Int.ofNat o0.dw * c0 + Int.ofNat o1.dw * c1 + Int.ofNat o2.dw * c2 + Int.ofNat o3.dw * c3 + Int.ofNat o4.dw * c4 ≤ 0 := by
    rw [hdw0, hdw1, hdw2, hdw3, hdw4]
    simp only [Int.ofNat_eq_natCast] at h01 h02 h03 h04 h12 h13 h14 h23 h24 ⊢
    push_cast
    linarith
  -- Split by rid ranges!
  by_cases hr8 : rid = 8
  · subst hr8
    change -Int.ofNat o0.dw + -Int.ofNat o1.dw + -Int.ofNat o2.dw + Int.ofNat o3.dw + Int.ofNat o4.dw ≤ 0
    simp only [Int.ofNat_eq_natCast]; omega
  by_cases hr913 : 9 ≤ rid ∧ rid ≤ 13
  · have hdeg_e (ei : Nat) (dv : Nat) (hf : bit forbE ei = true → bit ew ei = false) (hd : b2n (bit ew ei) ≤ dv) :
        Int.ofNat (b2n (bit ew ei)) + (if !bit forbE ei && Nat.ble 1 dv then -1 else 0) ≤ 0 := by
      cases he' : bit ew ei <;> cases hf' : bit forbE ei
      · simp [b2n]; split_ifs <;> omega
      · simp [b2n]
      · simp only [he', b2n] at hd; have hb : Nat.ble 1 dv = true := Nat.ble_eq.mpr hd; simp [b2n, hb]
      · exact absurd he' (by rw [hf hf']; decide)
    rcases (show rid = 9 ∨ rid = 10 ∨ rid = 11 ∨ rid = 12 ∨ rid = 13 by omega) with rfl | rfl | rfl | rfl | rfl
    · have a := hdeg_e 0 o1.dw (hforb 0 (by decide)) (by omega)
      have b := hdeg_e 1 o2.dw (hforb 1 (by decide)) (by omega)
      have c := hdeg_e 2 o3.dw (hforb 2 (by decide)) (by omega)
      have d := hdeg_e 3 o4.dw (hforb 3 (by decide)) (by omega)
      change Int.ofNat o0.dw + (if !bit forbE 0 && Nat.ble 1 o1.dw then -1 else 0) + (if !bit forbE 1 && Nat.ble 1 o2.dw then -1 else 0) + (if !bit forbE 2 && Nat.ble 1 o3.dw then -1 else 0) + (if !bit forbE 3 && Nat.ble 1 o4.dw then -1 else 0) ≤ 0
      rw [hdw0]; simp only [Int.ofNat_eq_natCast] at a b c d ⊢; push_cast at a b c d ⊢; omega
    · have a := hdeg_e 0 o0.dw (hforb 0 (by decide)) (by omega)
      have b := hdeg_e 4 o2.dw (hforb 4 (by decide)) (by omega)
      have c := hdeg_e 5 o3.dw (hforb 5 (by decide)) (by omega)
      have d := hdeg_e 6 o4.dw (hforb 6 (by decide)) (by omega)
      change (if !bit forbE 0 && Nat.ble 1 o0.dw then -1 else 0) + Int.ofNat o1.dw + (if !bit forbE 4 && Nat.ble 1 o2.dw then -1 else 0) + (if !bit forbE 5 && Nat.ble 1 o3.dw then -1 else 0) + (if !bit forbE 6 && Nat.ble 1 o4.dw then -1 else 0) ≤ 0
      rw [hdw1]; simp only [Int.ofNat_eq_natCast] at a b c d ⊢; push_cast at a b c d ⊢; omega
    · have a := hdeg_e 1 o0.dw (hforb 1 (by decide)) (by omega)
      have b := hdeg_e 4 o1.dw (hforb 4 (by decide)) (by omega)
      have c := hdeg_e 7 o3.dw (hforb 7 (by decide)) (by omega)
      have d := hdeg_e 8 o4.dw (hforb 8 (by decide)) (by omega)
      change (if !bit forbE 1 && Nat.ble 1 o0.dw then -1 else 0) + (if !bit forbE 4 && Nat.ble 1 o1.dw then -1 else 0) + Int.ofNat o2.dw + (if !bit forbE 7 && Nat.ble 1 o3.dw then -1 else 0) + (if !bit forbE 8 && Nat.ble 1 o4.dw then -1 else 0) ≤ 0
      rw [hdw2]; simp only [Int.ofNat_eq_natCast] at a b c d ⊢; push_cast at a b c d ⊢; omega
    · have a := hdeg_e 2 o0.dw (hforb 2 (by decide)) (by omega)
      have b := hdeg_e 5 o1.dw (hforb 5 (by decide)) (by omega)
      have c := hdeg_e 7 o2.dw (hforb 7 (by decide)) (by omega)
      change (if !bit forbE 2 && Nat.ble 1 o0.dw then -1 else 0) + (if !bit forbE 5 && Nat.ble 1 o1.dw then -1 else 0) + (if !bit forbE 7 && Nat.ble 1 o2.dw then -1 else 0) + Int.ofNat o3.dw + (0 : Int) ≤ 0
      rw [hdw3]; simp only [Int.ofNat_eq_natCast] at a b c ⊢; push_cast at a b c ⊢; omega
    · have a := hdeg_e 3 o0.dw (hforb 3 (by decide)) (by omega)
      have b := hdeg_e 6 o1.dw (hforb 6 (by decide)) (by omega)
      have c := hdeg_e 8 o2.dw (hforb 8 (by decide)) (by omega)
      change (if !bit forbE 3 && Nat.ble 1 o0.dw then -1 else 0) + (if !bit forbE 6 && Nat.ble 1 o1.dw then -1 else 0) + (if !bit forbE 8 && Nat.ble 1 o2.dw then -1 else 0) + (0 : Int) + Int.ofNat o4.dw ≤ 0
      rw [hdw4]; simp only [Int.ofNat_eq_natCast] at a b c ⊢; push_cast at a b c ⊢; omega
  by_cases hr1438 : 14 ≤ rid ∧ rid ≤ 38
  · rw [wCoeff_14_38 _ _ _ _ _ _ _ _ _ (by omega) (by omega), wCoeff_14_38 _ _ _ _ _ _ _ _ _ (by omega) (by omega),
        wCoeff_14_38 _ _ _ _ _ _ _ _ _ (by omega) (by omega), wCoeff_14_38 _ _ _ _ _ _ _ _ _ (by omega) (by omega),
        wCoeff_14_38 _ _ _ _ _ _ _ _ _ (by omega) (by omega), rowRhs_14_38 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)]
    rcases (show rid = 14 ∨ rid = 15 ∨ rid = 16 ∨ rid = 17 ∨ rid = 18 ∨ rid = 19 ∨ rid = 20 ∨ rid = 21 ∨
        rid = 22 ∨ rid = 23 ∨ rid = 24 ∨ rid = 25 ∨ rid = 26 ∨ rid = 27 ∨ rid = 28 ∨ rid = 29 ∨ rid = 30 ∨
        rid = 31 ∨ rid = 32 ∨ rid = 33 ∨ rid = 34 ∨ rid = 35 ∨ rid = 36 ∨ rid = 37 ∨ rid = 38 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (0 : Int) + 0 + 0 + 0 + 0 ≤ 0; omega
    · change (if !bit forbE 0 then Int.ofNat o0.dw else 0) + (if !bit forbE 0 then -Int.ofNat o1.dw else 0) + (if !bit forbE 0 then 0 else 0) + (if !bit forbE 0 then 0 else 0) + (if !bit forbE 0 then 0 else 0) ≤ (if !bit forbE 0 then Int.ofNat ((0 + b2n (!bit forbE 0) + b2n (!bit forbE 1) + b2n (!bit forbE 2) + b2n (!bit forbE 3)) - 1) else 0)
      cases hf : bit forbE 0 <;> simp only [hf, Bool.not_false, Bool.not_true, b2n_false, b2n_true, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at he0 ⊢ <;> omega
    · change (if !bit forbE 1 then Int.ofNat o0.dw else 0) + (if !bit forbE 1 then 0 else 0) + (if !bit forbE 1 then -Int.ofNat o2.dw else 0) + (if !bit forbE 1 then 0 else 0) + (if !bit forbE 1 then 0 else 0) ≤ (if !bit forbE 1 then Int.ofNat ((0 + b2n (!bit forbE 0) + b2n (!bit forbE 1) + b2n (!bit forbE 2) + b2n (!bit forbE 3)) - 1) else 0)
      cases hf : bit forbE 1 <;> simp only [hf, Bool.not_false, Bool.not_true, b2n_false, b2n_true, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at he1 ⊢ <;> omega
    · change (if !bit forbE 2 then Int.ofNat o0.dw else 0) + (if !bit forbE 2 then 0 else 0) + (if !bit forbE 2 then 0 else 0) + (if !bit forbE 2 then -Int.ofNat o3.dw else 0) + (if !bit forbE 2 then 0 else 0) ≤ (if !bit forbE 2 then Int.ofNat ((0 + b2n (!bit forbE 0) + b2n (!bit forbE 1) + b2n (!bit forbE 2) + b2n (!bit forbE 3)) - 1) else 0)
      cases hf : bit forbE 2 <;> simp only [hf, Bool.not_false, Bool.not_true, b2n_false, b2n_true, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at he2 ⊢ <;> omega
    · change (if !bit forbE 3 then Int.ofNat o0.dw else 0) + (if !bit forbE 3 then 0 else 0) + (if !bit forbE 3 then 0 else 0) + (if !bit forbE 3 then 0 else 0) + (if !bit forbE 3 then -Int.ofNat o4.dw else 0) ≤ (if !bit forbE 3 then Int.ofNat ((0 + b2n (!bit forbE 0) + b2n (!bit forbE 1) + b2n (!bit forbE 2) + b2n (!bit forbE 3)) - 1) else 0)
      cases hf : bit forbE 3 <;> simp only [hf, Bool.not_false, Bool.not_true, b2n_false, b2n_true, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at he3 ⊢ <;> omega
    · change (if !bit forbE 0 then -Int.ofNat o0.dw else 0) + (if !bit forbE 0 then Int.ofNat o1.dw else 0) + (if !bit forbE 0 then 0 else 0) + (if !bit forbE 0 then 0 else 0) + (if !bit forbE 0 then 0 else 0) ≤ (if !bit forbE 0 then Int.ofNat ((b2n (!bit forbE 0) + 0 + b2n (!bit forbE 4) + b2n (!bit forbE 5) + b2n (!bit forbE 6)) - 1) else 0)
      cases hf : bit forbE 0 <;> simp only [hf, Bool.not_false, Bool.not_true, b2n_false, b2n_true, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at he0 ⊢ <;> omega
    · change (0 : Int) + 0 + 0 + 0 + 0 ≤ 0; omega
    · change (if !bit forbE 4 then 0 else 0) + (if !bit forbE 4 then Int.ofNat o1.dw else 0) + (if !bit forbE 4 then -Int.ofNat o2.dw else 0) + (if !bit forbE 4 then 0 else 0) + (if !bit forbE 4 then 0 else 0) ≤ (if !bit forbE 4 then Int.ofNat ((b2n (!bit forbE 0) + 0 + b2n (!bit forbE 4) + b2n (!bit forbE 5) + b2n (!bit forbE 6)) - 1) else 0)
      cases hf : bit forbE 4 <;> simp only [hf, Bool.not_false, Bool.not_true, b2n_false, b2n_true, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at he4 ⊢ <;> omega
    · change (if !bit forbE 5 then 0 else 0) + (if !bit forbE 5 then Int.ofNat o1.dw else 0) + (if !bit forbE 5 then 0 else 0) + (if !bit forbE 5 then -Int.ofNat o3.dw else 0) + (if !bit forbE 5 then 0 else 0) ≤ (if !bit forbE 5 then Int.ofNat ((b2n (!bit forbE 0) + 0 + b2n (!bit forbE 4) + b2n (!bit forbE 5) + b2n (!bit forbE 6)) - 1) else 0)
      cases hf : bit forbE 5 <;> simp only [hf, Bool.not_false, Bool.not_true, b2n_false, b2n_true, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at he5 ⊢ <;> omega
    · change (if !bit forbE 6 then 0 else 0) + (if !bit forbE 6 then Int.ofNat o1.dw else 0) + (if !bit forbE 6 then 0 else 0) + (if !bit forbE 6 then 0 else 0) + (if !bit forbE 6 then -Int.ofNat o4.dw else 0) ≤ (if !bit forbE 6 then Int.ofNat ((b2n (!bit forbE 0) + 0 + b2n (!bit forbE 4) + b2n (!bit forbE 5) + b2n (!bit forbE 6)) - 1) else 0)
      cases hf : bit forbE 6 <;> simp only [hf, Bool.not_false, Bool.not_true, b2n_false, b2n_true, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at he6 ⊢ <;> omega
    · change (if !bit forbE 1 then -Int.ofNat o0.dw else 0) + (if !bit forbE 1 then 0 else 0) + (if !bit forbE 1 then Int.ofNat o2.dw else 0) + (if !bit forbE 1 then 0 else 0) + (if !bit forbE 1 then 0 else 0) ≤ (if !bit forbE 1 then Int.ofNat ((b2n (!bit forbE 1) + b2n (!bit forbE 4) + 0 + b2n (!bit forbE 7) + b2n (!bit forbE 8)) - 1) else 0)
      cases hf : bit forbE 1 <;> simp only [hf, Bool.not_false, Bool.not_true, b2n_false, b2n_true, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at he1 ⊢ <;> omega
    · change (if !bit forbE 4 then 0 else 0) + (if !bit forbE 4 then -Int.ofNat o1.dw else 0) + (if !bit forbE 4 then Int.ofNat o2.dw else 0) + (if !bit forbE 4 then 0 else 0) + (if !bit forbE 4 then 0 else 0) ≤ (if !bit forbE 4 then Int.ofNat ((b2n (!bit forbE 1) + b2n (!bit forbE 4) + 0 + b2n (!bit forbE 7) + b2n (!bit forbE 8)) - 1) else 0)
      cases hf : bit forbE 4 <;> simp only [hf, Bool.not_false, Bool.not_true, b2n_false, b2n_true, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at he4 ⊢ <;> omega
    · change (0 : Int) + 0 + 0 + 0 + 0 ≤ 0; omega
    · change (if !bit forbE 7 then 0 else 0) + (if !bit forbE 7 then 0 else 0) + (if !bit forbE 7 then Int.ofNat o2.dw else 0) + (if !bit forbE 7 then -Int.ofNat o3.dw else 0) + (if !bit forbE 7 then 0 else 0) ≤ (if !bit forbE 7 then Int.ofNat ((b2n (!bit forbE 1) + b2n (!bit forbE 4) + 0 + b2n (!bit forbE 7) + b2n (!bit forbE 8)) - 1) else 0)
      cases hf : bit forbE 7 <;> simp only [hf, Bool.not_false, Bool.not_true, b2n_false, b2n_true, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at he7 ⊢ <;> omega
    · change (if !bit forbE 8 then 0 else 0) + (if !bit forbE 8 then 0 else 0) + (if !bit forbE 8 then Int.ofNat o2.dw else 0) + (if !bit forbE 8 then 0 else 0) + (if !bit forbE 8 then -Int.ofNat o4.dw else 0) ≤ (if !bit forbE 8 then Int.ofNat ((b2n (!bit forbE 1) + b2n (!bit forbE 4) + 0 + b2n (!bit forbE 7) + b2n (!bit forbE 8)) - 1) else 0)
      cases hf : bit forbE 8 <;> simp only [hf, Bool.not_false, Bool.not_true, b2n_false, b2n_true, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at he8 ⊢ <;> omega
    · change (if !bit forbE 2 then -Int.ofNat o0.dw else 0) + (if !bit forbE 2 then 0 else 0) + (if !bit forbE 2 then 0 else 0) + (if !bit forbE 2 then Int.ofNat o3.dw else 0) + (if !bit forbE 2 then 0 else 0) ≤ (if !bit forbE 2 then Int.ofNat ((b2n (!bit forbE 2) + b2n (!bit forbE 5) + b2n (!bit forbE 7) + 0 + 0) - 1) else 0)
      cases hf : bit forbE 2 <;> simp only [hf, Bool.not_false, Bool.not_true, b2n_false, b2n_true, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at he2 ⊢ <;> omega
    · change (if !bit forbE 5 then 0 else 0) + (if !bit forbE 5 then -Int.ofNat o1.dw else 0) + (if !bit forbE 5 then 0 else 0) + (if !bit forbE 5 then Int.ofNat o3.dw else 0) + (if !bit forbE 5 then 0 else 0) ≤ (if !bit forbE 5 then Int.ofNat ((b2n (!bit forbE 2) + b2n (!bit forbE 5) + b2n (!bit forbE 7) + 0 + 0) - 1) else 0)
      cases hf : bit forbE 5 <;> simp only [hf, Bool.not_false, Bool.not_true, b2n_false, b2n_true, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at he5 ⊢ <;> omega
    · change (if !bit forbE 7 then 0 else 0) + (if !bit forbE 7 then 0 else 0) + (if !bit forbE 7 then -Int.ofNat o2.dw else 0) + (if !bit forbE 7 then Int.ofNat o3.dw else 0) + (if !bit forbE 7 then 0 else 0) ≤ (if !bit forbE 7 then Int.ofNat ((b2n (!bit forbE 2) + b2n (!bit forbE 5) + b2n (!bit forbE 7) + 0 + 0) - 1) else 0)
      cases hf : bit forbE 7 <;> simp only [hf, Bool.not_false, Bool.not_true, b2n_false, b2n_true, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at he7 ⊢ <;> omega
    · change (0 : Int) + 0 + 0 + 0 + 0 ≤ 0; omega
    · change (0 : Int) + 0 + 0 + 0 + 0 ≤ 0; omega
    · change (if !bit forbE 3 then -Int.ofNat o0.dw else 0) + (if !bit forbE 3 then 0 else 0) + (if !bit forbE 3 then 0 else 0) + (if !bit forbE 3 then 0 else 0) + (if !bit forbE 3 then Int.ofNat o4.dw else 0) ≤ (if !bit forbE 3 then Int.ofNat ((b2n (!bit forbE 3) + b2n (!bit forbE 6) + b2n (!bit forbE 8) + 0 + 0) - 1) else 0)
      cases hf : bit forbE 3 <;> simp only [hf, Bool.not_false, Bool.not_true, b2n_false, b2n_true, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at he3 ⊢ <;> omega
    · change (if !bit forbE 6 then 0 else 0) + (if !bit forbE 6 then -Int.ofNat o1.dw else 0) + (if !bit forbE 6 then 0 else 0) + (if !bit forbE 6 then 0 else 0) + (if !bit forbE 6 then Int.ofNat o4.dw else 0) ≤ (if !bit forbE 6 then Int.ofNat ((b2n (!bit forbE 3) + b2n (!bit forbE 6) + b2n (!bit forbE 8) + 0 + 0) - 1) else 0)
      cases hf : bit forbE 6 <;> simp only [hf, Bool.not_false, Bool.not_true, b2n_false, b2n_true, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at he6 ⊢ <;> omega
    · change (if !bit forbE 8 then 0 else 0) + (if !bit forbE 8 then 0 else 0) + (if !bit forbE 8 then -Int.ofNat o2.dw else 0) + (if !bit forbE 8 then 0 else 0) + (if !bit forbE 8 then Int.ofNat o4.dw else 0) ≤ (if !bit forbE 8 then Int.ofNat ((b2n (!bit forbE 3) + b2n (!bit forbE 6) + b2n (!bit forbE 8) + 0 + 0) - 1) else 0)
      cases hf : bit forbE 8 <;> simp only [hf, Bool.not_false, Bool.not_true, b2n_false, b2n_true, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at he8 ⊢ <;> omega
    · change (0 : Int) + 0 + 0 + 0 + 0 ≤ 0; omega
    · change (0 : Int) + 0 + 0 + 0 + 0 ≤ 0; omega
  by_cases hr3941 : 39 ≤ rid ∧ rid ≤ 41
  · rcases (show rid = 39 ∨ rid = 40 ∨ rid = 41 by omega) with rfl | rfl | rfl
    · have hmain := hbip_sum (if bit o0.u 0 then -1 else 1) (if bit o1.u 0 then -1 else 1) (if bit o2.u 0 then -1 else 1) (if bit o3.u 0 then -1 else 1) (if bit o4.u 0 then -1 else 1)
        (edge_bip_of_or (bit ew 0) (bit o0.u 0) (bit o1.u 0) (fun h => (bit_or3_eq7 (huOk 0 0 1 o0 o1 (Or.inl ⟨rfl, rfl, rfl⟩) h).1).1))
        (edge_bip_of_or (bit ew 1) (bit o0.u 0) (bit o2.u 0) (fun h => (bit_or3_eq7 (huOk 1 0 2 o0 o2 (Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).1).1))
        (edge_bip_of_or (bit ew 2) (bit o0.u 0) (bit o3.u 0) (fun h => (bit_or3_eq7 (huOk 2 0 3 o0 o3 (Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).1).1))
        (edge_bip_of_or (bit ew 3) (bit o0.u 0) (bit o4.u 0) (fun h => (bit_or3_eq7 (huOk 3 0 4 o0 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).1).1))
        (edge_bip_of_or (bit ew 4) (bit o1.u 0) (bit o2.u 0) (fun h => (bit_or3_eq7 (huOk 4 1 2 o1 o2 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).1).1))
        (edge_bip_of_or (bit ew 5) (bit o1.u 0) (bit o3.u 0) (fun h => (bit_or3_eq7 (huOk 5 1 3 o1 o3 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).1).1))
        (edge_bip_of_or (bit ew 6) (bit o1.u 0) (bit o4.u 0) (fun h => (bit_or3_eq7 (huOk 6 1 4 o1 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).1).1))
        (edge_bip_of_or (bit ew 7) (bit o2.u 0) (bit o3.u 0) (fun h => (bit_or3_eq7 (huOk 7 2 3 o2 o3 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).1).1))
        (edge_bip_of_or (bit ew 8) (bit o2.u 0) (bit o4.u 0) (fun h => (bit_or3_eq7 (huOk 8 2 4 o2 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, rfl, rfl⟩) h).1).1))
      change (if bit o0.u 0 then -Int.ofNat o0.dw else Int.ofNat o0.dw) + (if bit o1.u 0 then -Int.ofNat o1.dw else Int.ofNat o1.dw) + (if bit o2.u 0 then -Int.ofNat o2.dw else Int.ofNat o2.dw) + (if bit o3.u 0 then -Int.ofNat o3.dw else Int.ofNat o3.dw) + (if bit o4.u 0 then -Int.ofNat o4.dw else Int.ofNat o4.dw) ≤ 0
      simp only [mul_ite2_eq] at hmain; exact hmain
    · have hmain := hbip_sum (if bit o0.u 1 then -1 else 1) (if bit o1.u 1 then -1 else 1) (if bit o2.u 1 then -1 else 1) (if bit o3.u 1 then -1 else 1) (if bit o4.u 1 then -1 else 1)
        (edge_bip_of_or (bit ew 0) (bit o0.u 1) (bit o1.u 1) (fun h => (bit_or3_eq7 (huOk 0 0 1 o0 o1 (Or.inl ⟨rfl, rfl, rfl⟩) h).1).2.1))
        (edge_bip_of_or (bit ew 1) (bit o0.u 1) (bit o2.u 1) (fun h => (bit_or3_eq7 (huOk 1 0 2 o0 o2 (Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).1).2.1))
        (edge_bip_of_or (bit ew 2) (bit o0.u 1) (bit o3.u 1) (fun h => (bit_or3_eq7 (huOk 2 0 3 o0 o3 (Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).1).2.1))
        (edge_bip_of_or (bit ew 3) (bit o0.u 1) (bit o4.u 1) (fun h => (bit_or3_eq7 (huOk 3 0 4 o0 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).1).2.1))
        (edge_bip_of_or (bit ew 4) (bit o1.u 1) (bit o2.u 1) (fun h => (bit_or3_eq7 (huOk 4 1 2 o1 o2 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).1).2.1))
        (edge_bip_of_or (bit ew 5) (bit o1.u 1) (bit o3.u 1) (fun h => (bit_or3_eq7 (huOk 5 1 3 o1 o3 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).1).2.1))
        (edge_bip_of_or (bit ew 6) (bit o1.u 1) (bit o4.u 1) (fun h => (bit_or3_eq7 (huOk 6 1 4 o1 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).1).2.1))
        (edge_bip_of_or (bit ew 7) (bit o2.u 1) (bit o3.u 1) (fun h => (bit_or3_eq7 (huOk 7 2 3 o2 o3 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).1).2.1))
        (edge_bip_of_or (bit ew 8) (bit o2.u 1) (bit o4.u 1) (fun h => (bit_or3_eq7 (huOk 8 2 4 o2 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, rfl, rfl⟩) h).1).2.1))
      change (if bit o0.u 1 then -Int.ofNat o0.dw else Int.ofNat o0.dw) + (if bit o1.u 1 then -Int.ofNat o1.dw else Int.ofNat o1.dw) + (if bit o2.u 1 then -Int.ofNat o2.dw else Int.ofNat o2.dw) + (if bit o3.u 1 then -Int.ofNat o3.dw else Int.ofNat o3.dw) + (if bit o4.u 1 then -Int.ofNat o4.dw else Int.ofNat o4.dw) ≤ 0
      simp only [mul_ite2_eq] at hmain; exact hmain
    · have hmain := hbip_sum (if bit o0.u 2 then -1 else 1) (if bit o1.u 2 then -1 else 1) (if bit o2.u 2 then -1 else 1) (if bit o3.u 2 then -1 else 1) (if bit o4.u 2 then -1 else 1)
        (edge_bip_of_or (bit ew 0) (bit o0.u 2) (bit o1.u 2) (fun h => (bit_or3_eq7 (huOk 0 0 1 o0 o1 (Or.inl ⟨rfl, rfl, rfl⟩) h).1).2.2))
        (edge_bip_of_or (bit ew 1) (bit o0.u 2) (bit o2.u 2) (fun h => (bit_or3_eq7 (huOk 1 0 2 o0 o2 (Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).1).2.2))
        (edge_bip_of_or (bit ew 2) (bit o0.u 2) (bit o3.u 2) (fun h => (bit_or3_eq7 (huOk 2 0 3 o0 o3 (Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).1).2.2))
        (edge_bip_of_or (bit ew 3) (bit o0.u 2) (bit o4.u 2) (fun h => (bit_or3_eq7 (huOk 3 0 4 o0 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).1).2.2))
        (edge_bip_of_or (bit ew 4) (bit o1.u 2) (bit o2.u 2) (fun h => (bit_or3_eq7 (huOk 4 1 2 o1 o2 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).1).2.2))
        (edge_bip_of_or (bit ew 5) (bit o1.u 2) (bit o3.u 2) (fun h => (bit_or3_eq7 (huOk 5 1 3 o1 o3 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).1).2.2))
        (edge_bip_of_or (bit ew 6) (bit o1.u 2) (bit o4.u 2) (fun h => (bit_or3_eq7 (huOk 6 1 4 o1 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).1).2.2))
        (edge_bip_of_or (bit ew 7) (bit o2.u 2) (bit o3.u 2) (fun h => (bit_or3_eq7 (huOk 7 2 3 o2 o3 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).1).2.2))
        (edge_bip_of_or (bit ew 8) (bit o2.u 2) (bit o4.u 2) (fun h => (bit_or3_eq7 (huOk 8 2 4 o2 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, rfl, rfl⟩) h).1).2.2))
      change (if bit o0.u 2 then -Int.ofNat o0.dw else Int.ofNat o0.dw) + (if bit o1.u 2 then -Int.ofNat o1.dw else Int.ofNat o1.dw) + (if bit o2.u 2 then -Int.ofNat o2.dw else Int.ofNat o2.dw) + (if bit o3.u 2 then -Int.ofNat o3.dw else Int.ofNat o3.dw) + (if bit o4.u 2 then -Int.ofNat o4.dw else Int.ofNat o4.dw) ≤ 0
      simp only [mul_ite2_eq] at hmain; exact hmain
  by_cases hr4256 : 42 ≤ rid ∧ rid ≤ 56
  · rw [wCoeff_42_56 _ _ _ _ _ _ _ _ _ hr4256.1 hr4256.2, wCoeff_42_56 _ _ _ _ _ _ _ _ _ hr4256.1 hr4256.2,
        wCoeff_42_56 _ _ _ _ _ _ _ _ _ hr4256.1 hr4256.2, wCoeff_42_56 _ _ _ _ _ _ _ _ _ hr4256.1 hr4256.2,
        wCoeff_42_56 _ _ _ _ _ _ _ _ _ hr4256.1 hr4256.2, rowRhs_42_56 _ _ _ _ _ _ _ _ _ _ _ hr4256.1 hr4256.2]
    have h_e (ei : Nat) (oa ob : NyWOpt) (j : Nat)
        (himp : bit ew ei = true → bit oa.u j = true ∨ bit ob.u j = true) (hfi : bit forbE ei = true → bit ew ei = false) :
        (if !bit oa.u j then Int.ofNat (b2n (bit ew ei)) else 0) + (if !bit forbE ei && bit ob.u j then -1 else 0) ≤ 0 :=
      edge_cov_of_or (bit ew ei) (bit forbE ei) (bit oa.u j) (bit ob.u j) himp hfi
    rcases (show rid = 42 ∨ rid = 43 ∨ rid = 44 ∨ rid = 45 ∨ rid = 46 ∨ rid = 47 ∨ rid = 48 ∨ rid = 49 ∨
        rid = 50 ∨ rid = 51 ∨ rid = 52 ∨ rid = 53 ∨ rid = 54 ∨ rid = 55 ∨ rid = 56 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have a := h_e 0 o0 o1 0 (fun h => (bit_or3_eq7 (huOk 0 0 1 o0 o1 (Or.inl ⟨rfl,rfl,rfl⟩) h).1).1) (hforb 0 (by decide))
      have b := h_e 1 o0 o2 0 (fun h => (bit_or3_eq7 (huOk 1 0 2 o0 o2 (Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).1) (hforb 1 (by decide))
      have c := h_e 2 o0 o3 0 (fun h => (bit_or3_eq7 (huOk 2 0 3 o0 o3 (Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).1) (hforb 2 (by decide))
      have d := h_e 3 o0 o4 0 (fun h => (bit_or3_eq7 (huOk 3 0 4 o0 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).1) (hforb 3 (by decide))
      change (if !bit o0.u 0 then Int.ofNat o0.dw else 0) + (if !bit forbE 0 && bit o1.u 0 then (-1 : Int) else 0) + (if !bit forbE 1 && bit o2.u 0 then (-1 : Int) else 0) + (if !bit forbE 2 && bit o3.u 0 then (-1 : Int) else 0) + (if !bit forbE 3 && bit o4.u 0 then (-1 : Int) else 0) ≤ 0
      have hsum := add4_cov hdw0 a b c d
      clear * - hsum; omega
    · have a := h_e 0 o1 o0 0 (fun h => (bit_or3_eq7 (huOk 0 0 1 o0 o1 (Or.inl ⟨rfl,rfl,rfl⟩) h).1).1.symm) (hforb 0 (by decide))
      have b := h_e 4 o1 o2 0 (fun h => (bit_or3_eq7 (huOk 4 1 2 o1 o2 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).1) (hforb 4 (by decide))
      have c := h_e 5 o1 o3 0 (fun h => (bit_or3_eq7 (huOk 5 1 3 o1 o3 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).1) (hforb 5 (by decide))
      have d := h_e 6 o1 o4 0 (fun h => (bit_or3_eq7 (huOk 6 1 4 o1 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).1) (hforb 6 (by decide))
      change (if !bit forbE 0 && bit o0.u 0 then (-1 : Int) else 0) + (if !bit o1.u 0 then Int.ofNat o1.dw else 0) + (if !bit forbE 4 && bit o2.u 0 then (-1 : Int) else 0) + (if !bit forbE 5 && bit o3.u 0 then (-1 : Int) else 0) + (if !bit forbE 6 && bit o4.u 0 then (-1 : Int) else 0) ≤ 0
      have hsum := add4_cov hdw1 a b c d
      clear * - hsum; omega
    · have a := h_e 1 o2 o0 0 (fun h => (bit_or3_eq7 (huOk 1 0 2 o0 o2 (Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).1.symm) (hforb 1 (by decide))
      have b := h_e 4 o2 o1 0 (fun h => (bit_or3_eq7 (huOk 4 1 2 o1 o2 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).1.symm) (hforb 4 (by decide))
      have c := h_e 7 o2 o3 0 (fun h => (bit_or3_eq7 (huOk 7 2 3 o2 o3 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).1) (hforb 7 (by decide))
      have d := h_e 8 o2 o4 0 (fun h => (bit_or3_eq7 (huOk 8 2 4 o2 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl,rfl,rfl⟩) h).1).1) (hforb 8 (by decide))
      change (if !bit forbE 1 && bit o0.u 0 then (-1 : Int) else 0) + (if !bit forbE 4 && bit o1.u 0 then (-1 : Int) else 0) + (if !bit o2.u 0 then Int.ofNat o2.dw else 0) + (if !bit forbE 7 && bit o3.u 0 then (-1 : Int) else 0) + (if !bit forbE 8 && bit o4.u 0 then (-1 : Int) else 0) ≤ 0
      have hsum := add4_cov hdw2 a b c d
      clear * - hsum; omega
    · have a := h_e 2 o3 o0 0 (fun h => (bit_or3_eq7 (huOk 2 0 3 o0 o3 (Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).1.symm) (hforb 2 (by decide))
      have b := h_e 5 o3 o1 0 (fun h => (bit_or3_eq7 (huOk 5 1 3 o1 o3 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).1.symm) (hforb 5 (by decide))
      have c := h_e 7 o3 o2 0 (fun h => (bit_or3_eq7 (huOk 7 2 3 o2 o3 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).1.symm) (hforb 7 (by decide))
      change (if !bit forbE 2 && bit o0.u 0 then (-1 : Int) else 0) + (if !bit forbE 5 && bit o1.u 0 then (-1 : Int) else 0) + (if !bit forbE 7 && bit o2.u 0 then (-1 : Int) else 0) + (if !bit o3.u 0 then Int.ofNat o3.dw else 0) + (if false && bit o4.u 0 then (-1 : Int) else 0) ≤ 0
      have hsum := add3_cov hdw3 a b c
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
      clear * - hsum; omega
    · have a := h_e 3 o4 o0 0 (fun h => (bit_or3_eq7 (huOk 3 0 4 o0 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).1.symm) (hforb 3 (by decide))
      have b := h_e 6 o4 o1 0 (fun h => (bit_or3_eq7 (huOk 6 1 4 o1 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).1.symm) (hforb 6 (by decide))
      have c := h_e 8 o4 o2 0 (fun h => (bit_or3_eq7 (huOk 8 2 4 o2 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl,rfl,rfl⟩) h).1).1.symm) (hforb 8 (by decide))
      change (if !bit forbE 3 && bit o0.u 0 then (-1 : Int) else 0) + (if !bit forbE 6 && bit o1.u 0 then (-1 : Int) else 0) + (if !bit forbE 8 && bit o2.u 0 then (-1 : Int) else 0) + (if false && bit o3.u 0 then (-1 : Int) else 0) + (if !bit o4.u 0 then Int.ofNat o4.dw else 0) ≤ 0
      have hsum := add3_cov hdw4 a b c
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
      clear * - hsum; omega
    · have a := h_e 0 o0 o1 1 (fun h => (bit_or3_eq7 (huOk 0 0 1 o0 o1 (Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.1) (hforb 0 (by decide))
      have b := h_e 1 o0 o2 1 (fun h => (bit_or3_eq7 (huOk 1 0 2 o0 o2 (Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.1) (hforb 1 (by decide))
      have c := h_e 2 o0 o3 1 (fun h => (bit_or3_eq7 (huOk 2 0 3 o0 o3 (Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.1) (hforb 2 (by decide))
      have d := h_e 3 o0 o4 1 (fun h => (bit_or3_eq7 (huOk 3 0 4 o0 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.1) (hforb 3 (by decide))
      change (if !bit o0.u 1 then Int.ofNat o0.dw else 0) + (if !bit forbE 0 && bit o1.u 1 then (-1 : Int) else 0) + (if !bit forbE 1 && bit o2.u 1 then (-1 : Int) else 0) + (if !bit forbE 2 && bit o3.u 1 then (-1 : Int) else 0) + (if !bit forbE 3 && bit o4.u 1 then (-1 : Int) else 0) ≤ 0
      have hsum := add4_cov hdw0 a b c d
      clear * - hsum; omega
    · have a := h_e 0 o1 o0 1 (fun h => (bit_or3_eq7 (huOk 0 0 1 o0 o1 (Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.1.symm) (hforb 0 (by decide))
      have b := h_e 4 o1 o2 1 (fun h => (bit_or3_eq7 (huOk 4 1 2 o1 o2 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.1) (hforb 4 (by decide))
      have c := h_e 5 o1 o3 1 (fun h => (bit_or3_eq7 (huOk 5 1 3 o1 o3 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.1) (hforb 5 (by decide))
      have d := h_e 6 o1 o4 1 (fun h => (bit_or3_eq7 (huOk 6 1 4 o1 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.1) (hforb 6 (by decide))
      change (if !bit forbE 0 && bit o0.u 1 then (-1 : Int) else 0) + (if !bit o1.u 1 then Int.ofNat o1.dw else 0) + (if !bit forbE 4 && bit o2.u 1 then (-1 : Int) else 0) + (if !bit forbE 5 && bit o3.u 1 then (-1 : Int) else 0) + (if !bit forbE 6 && bit o4.u 1 then (-1 : Int) else 0) ≤ 0
      have hsum := add4_cov hdw1 a b c d
      clear * - hsum; omega
    · have a := h_e 1 o2 o0 1 (fun h => (bit_or3_eq7 (huOk 1 0 2 o0 o2 (Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.1.symm) (hforb 1 (by decide))
      have b := h_e 4 o2 o1 1 (fun h => (bit_or3_eq7 (huOk 4 1 2 o1 o2 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.1.symm) (hforb 4 (by decide))
      have c := h_e 7 o2 o3 1 (fun h => (bit_or3_eq7 (huOk 7 2 3 o2 o3 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.1) (hforb 7 (by decide))
      have d := h_e 8 o2 o4 1 (fun h => (bit_or3_eq7 (huOk 8 2 4 o2 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl,rfl,rfl⟩) h).1).2.1) (hforb 8 (by decide))
      change (if !bit forbE 1 && bit o0.u 1 then (-1 : Int) else 0) + (if !bit forbE 4 && bit o1.u 1 then (-1 : Int) else 0) + (if !bit o2.u 1 then Int.ofNat o2.dw else 0) + (if !bit forbE 7 && bit o3.u 1 then (-1 : Int) else 0) + (if !bit forbE 8 && bit o4.u 1 then (-1 : Int) else 0) ≤ 0
      have hsum := add4_cov hdw2 a b c d
      clear * - hsum; omega
    · have a := h_e 2 o3 o0 1 (fun h => (bit_or3_eq7 (huOk 2 0 3 o0 o3 (Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.1.symm) (hforb 2 (by decide))
      have b := h_e 5 o3 o1 1 (fun h => (bit_or3_eq7 (huOk 5 1 3 o1 o3 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.1.symm) (hforb 5 (by decide))
      have c := h_e 7 o3 o2 1 (fun h => (bit_or3_eq7 (huOk 7 2 3 o2 o3 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.1.symm) (hforb 7 (by decide))
      change (if !bit forbE 2 && bit o0.u 1 then (-1 : Int) else 0) + (if !bit forbE 5 && bit o1.u 1 then (-1 : Int) else 0) + (if !bit forbE 7 && bit o2.u 1 then (-1 : Int) else 0) + (if !bit o3.u 1 then Int.ofNat o3.dw else 0) + (if false && bit o4.u 1 then (-1 : Int) else 0) ≤ 0
      have hsum := add3_cov hdw3 a b c
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
      clear * - hsum; omega
    · have a := h_e 3 o4 o0 1 (fun h => (bit_or3_eq7 (huOk 3 0 4 o0 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.1.symm) (hforb 3 (by decide))
      have b := h_e 6 o4 o1 1 (fun h => (bit_or3_eq7 (huOk 6 1 4 o1 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.1.symm) (hforb 6 (by decide))
      have c := h_e 8 o4 o2 1 (fun h => (bit_or3_eq7 (huOk 8 2 4 o2 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl,rfl,rfl⟩) h).1).2.1.symm) (hforb 8 (by decide))
      change (if !bit forbE 3 && bit o0.u 1 then (-1 : Int) else 0) + (if !bit forbE 6 && bit o1.u 1 then (-1 : Int) else 0) + (if !bit forbE 8 && bit o2.u 1 then (-1 : Int) else 0) + (if false && bit o3.u 1 then (-1 : Int) else 0) + (if !bit o4.u 1 then Int.ofNat o4.dw else 0) ≤ 0
      have hsum := add3_cov hdw4 a b c
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
      clear * - hsum; omega
    · have a := h_e 0 o0 o1 2 (fun h => (bit_or3_eq7 (huOk 0 0 1 o0 o1 (Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.2) (hforb 0 (by decide))
      have b := h_e 1 o0 o2 2 (fun h => (bit_or3_eq7 (huOk 1 0 2 o0 o2 (Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.2) (hforb 1 (by decide))
      have c := h_e 2 o0 o3 2 (fun h => (bit_or3_eq7 (huOk 2 0 3 o0 o3 (Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.2) (hforb 2 (by decide))
      have d := h_e 3 o0 o4 2 (fun h => (bit_or3_eq7 (huOk 3 0 4 o0 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.2) (hforb 3 (by decide))
      change (if !bit o0.u 2 then Int.ofNat o0.dw else 0) + (if !bit forbE 0 && bit o1.u 2 then (-1 : Int) else 0) + (if !bit forbE 1 && bit o2.u 2 then (-1 : Int) else 0) + (if !bit forbE 2 && bit o3.u 2 then (-1 : Int) else 0) + (if !bit forbE 3 && bit o4.u 2 then (-1 : Int) else 0) ≤ 0
      have hsum := add4_cov hdw0 a b c d
      clear * - hsum; omega
    · have a := h_e 0 o1 o0 2 (fun h => (bit_or3_eq7 (huOk 0 0 1 o0 o1 (Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.2.symm) (hforb 0 (by decide))
      have b := h_e 4 o1 o2 2 (fun h => (bit_or3_eq7 (huOk 4 1 2 o1 o2 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.2) (hforb 4 (by decide))
      have c := h_e 5 o1 o3 2 (fun h => (bit_or3_eq7 (huOk 5 1 3 o1 o3 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.2) (hforb 5 (by decide))
      have d := h_e 6 o1 o4 2 (fun h => (bit_or3_eq7 (huOk 6 1 4 o1 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.2) (hforb 6 (by decide))
      change (if !bit forbE 0 && bit o0.u 2 then (-1 : Int) else 0) + (if !bit o1.u 2 then Int.ofNat o1.dw else 0) + (if !bit forbE 4 && bit o2.u 2 then (-1 : Int) else 0) + (if !bit forbE 5 && bit o3.u 2 then (-1 : Int) else 0) + (if !bit forbE 6 && bit o4.u 2 then (-1 : Int) else 0) ≤ 0
      have hsum := add4_cov hdw1 a b c d
      clear * - hsum; omega
    · have a := h_e 1 o2 o0 2 (fun h => (bit_or3_eq7 (huOk 1 0 2 o0 o2 (Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.2.symm) (hforb 1 (by decide))
      have b := h_e 4 o2 o1 2 (fun h => (bit_or3_eq7 (huOk 4 1 2 o1 o2 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.2.symm) (hforb 4 (by decide))
      have c := h_e 7 o2 o3 2 (fun h => (bit_or3_eq7 (huOk 7 2 3 o2 o3 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.2) (hforb 7 (by decide))
      have d := h_e 8 o2 o4 2 (fun h => (bit_or3_eq7 (huOk 8 2 4 o2 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl,rfl,rfl⟩) h).1).2.2) (hforb 8 (by decide))
      change (if !bit forbE 1 && bit o0.u 2 then (-1 : Int) else 0) + (if !bit forbE 4 && bit o1.u 2 then (-1 : Int) else 0) + (if !bit o2.u 2 then Int.ofNat o2.dw else 0) + (if !bit forbE 7 && bit o3.u 2 then (-1 : Int) else 0) + (if !bit forbE 8 && bit o4.u 2 then (-1 : Int) else 0) ≤ 0
      have hsum := add4_cov hdw2 a b c d
      clear * - hsum; omega
    · have a := h_e 2 o3 o0 2 (fun h => (bit_or3_eq7 (huOk 2 0 3 o0 o3 (Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.2.symm) (hforb 2 (by decide))
      have b := h_e 5 o3 o1 2 (fun h => (bit_or3_eq7 (huOk 5 1 3 o1 o3 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.2.symm) (hforb 5 (by decide))
      have c := h_e 7 o3 o2 2 (fun h => (bit_or3_eq7 (huOk 7 2 3 o2 o3 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.2.symm) (hforb 7 (by decide))
      change (if !bit forbE 2 && bit o0.u 2 then (-1 : Int) else 0) + (if !bit forbE 5 && bit o1.u 2 then (-1 : Int) else 0) + (if !bit forbE 7 && bit o2.u 2 then (-1 : Int) else 0) + (if !bit o3.u 2 then Int.ofNat o3.dw else 0) + (if false && bit o4.u 2 then (-1 : Int) else 0) ≤ 0
      have hsum := add3_cov hdw3 a b c
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
      clear * - hsum; omega
    · have a := h_e 3 o4 o0 2 (fun h => (bit_or3_eq7 (huOk 3 0 4 o0 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.2.symm) (hforb 3 (by decide))
      have b := h_e 6 o4 o1 2 (fun h => (bit_or3_eq7 (huOk 6 1 4 o1 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,rfl,rfl⟩) h).1).2.2.symm) (hforb 6 (by decide))
      have c := h_e 8 o4 o2 2 (fun h => (bit_or3_eq7 (huOk 8 2 4 o2 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl,rfl,rfl⟩) h).1).2.2.symm) (hforb 8 (by decide))
      change (if !bit forbE 3 && bit o0.u 2 then (-1 : Int) else 0) + (if !bit forbE 6 && bit o1.u 2 then (-1 : Int) else 0) + (if !bit forbE 8 && bit o2.u 2 then (-1 : Int) else 0) + (if false && bit o3.u 2 then (-1 : Int) else 0) + (if !bit o4.u 2 then Int.ofNat o4.dw else 0) ≤ 0
      have hsum := add3_cov hdw4 a b c
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
      clear * - hsum; omega
  by_cases hr57 : rid = 57
  · subst hr57
    have hmain := hbip_sum (if Nat.ble o0.uh 3 then 1 else if Nat.ble 4 o0.uh then -1 else 0) (if Nat.ble o1.uh 3 then 1 else if Nat.ble 4 o1.uh then -1 else 0) (if Nat.ble o2.uh 3 then 1 else if Nat.ble 4 o2.uh then -1 else 0) (if Nat.ble o3.uh 3 then 1 else if Nat.ble 4 o3.uh then -1 else 0) (if Nat.ble o4.uh 3 then 1 else if Nat.ble 4 o4.uh then -1 else 0)
      (edge_uh_int (bit ew 0) o0.uh o1.uh (fun h => (huOk 0 0 1 o0 o1 (Or.inl ⟨rfl, rfl, rfl⟩) h).2.1))
      (edge_uh_int (bit ew 1) o0.uh o2.uh (fun h => (huOk 1 0 2 o0 o2 (Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).2.1))
      (edge_uh_int (bit ew 2) o0.uh o3.uh (fun h => (huOk 2 0 3 o0 o3 (Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).2.1))
      (edge_uh_int (bit ew 3) o0.uh o4.uh (fun h => (huOk 3 0 4 o0 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).2.1))
      (edge_uh_int (bit ew 4) o1.uh o2.uh (fun h => (huOk 4 1 2 o1 o2 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).2.1))
      (edge_uh_int (bit ew 5) o1.uh o3.uh (fun h => (huOk 5 1 3 o1 o3 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).2.1))
      (edge_uh_int (bit ew 6) o1.uh o4.uh (fun h => (huOk 6 1 4 o1 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).2.1))
      (edge_uh_int (bit ew 7) o2.uh o3.uh (fun h => (huOk 7 2 3 o2 o3 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).2.1))
      (edge_uh_int (bit ew 8) o2.uh o4.uh (fun h => (huOk 8 2 4 o2 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, rfl, rfl⟩) h).2.1))
    change (if Nat.ble o0.uh 3 then Int.ofNat o0.dw else if Nat.ble 4 o0.uh then -Int.ofNat o0.dw else 0) + (if Nat.ble o1.uh 3 then Int.ofNat o1.dw else if Nat.ble 4 o1.uh then -Int.ofNat o1.dw else 0) + (if Nat.ble o2.uh 3 then Int.ofNat o2.dw else if Nat.ble 4 o2.uh then -Int.ofNat o2.dw else 0) + (if Nat.ble o3.uh 3 then Int.ofNat o3.dw else if Nat.ble 4 o3.uh then -Int.ofNat o3.dw else 0) + (if Nat.ble o4.uh 3 then Int.ofNat o4.dw else if Nat.ble 4 o4.uh then -Int.ofNat o4.dw else 0) ≤ 0
    simp only [mul_ite3_eq] at hmain; exact hmain
  by_cases hr58 : rid = 58
  · subst hr58
    have hmain := hbip_sum (if Nat.ble o0.pt 6 then 1 else if Nat.ble 8 o0.pt then -1 else 0) (if Nat.ble o1.pt 6 then 1 else if Nat.ble 8 o1.pt then -1 else 0) (if Nat.ble o2.pt 6 then 1 else if Nat.ble 8 o2.pt then -1 else 0) (if Nat.ble o3.pt 6 then 1 else if Nat.ble 8 o3.pt then -1 else 0) (if Nat.ble o4.pt 6 then 1 else if Nat.ble 8 o4.pt then -1 else 0)
      (edge_pt_int (bit ew 0) o0.pt o1.pt (fun h => (huOk 0 0 1 o0 o1 (Or.inl ⟨rfl, rfl, rfl⟩) h).2.2))
      (edge_pt_int (bit ew 1) o0.pt o2.pt (fun h => (huOk 1 0 2 o0 o2 (Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).2.2))
      (edge_pt_int (bit ew 2) o0.pt o3.pt (fun h => (huOk 2 0 3 o0 o3 (Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).2.2))
      (edge_pt_int (bit ew 3) o0.pt o4.pt (fun h => (huOk 3 0 4 o0 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).2.2))
      (edge_pt_int (bit ew 4) o1.pt o2.pt (fun h => (huOk 4 1 2 o1 o2 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).2.2))
      (edge_pt_int (bit ew 5) o1.pt o3.pt (fun h => (huOk 5 1 3 o1 o3 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).2.2))
      (edge_pt_int (bit ew 6) o1.pt o4.pt (fun h => (huOk 6 1 4 o1 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).2.2))
      (edge_pt_int (bit ew 7) o2.pt o3.pt (fun h => (huOk 7 2 3 o2 o3 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩) h).2.2))
      (edge_pt_int (bit ew 8) o2.pt o4.pt (fun h => (huOk 8 2 4 o2 o4 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, rfl, rfl⟩) h).2.2))
    change (if Nat.ble o0.pt 6 then Int.ofNat o0.dw else if Nat.ble 8 o0.pt then -Int.ofNat o0.dw else 0) + (if Nat.ble o1.pt 6 then Int.ofNat o1.dw else if Nat.ble 8 o1.pt then -Int.ofNat o1.dw else 0) + (if Nat.ble o2.pt 6 then Int.ofNat o2.dw else if Nat.ble 8 o2.pt then -Int.ofNat o2.dw else 0) + (if Nat.ble o3.pt 6 then Int.ofNat o3.dw else if Nat.ble 8 o3.pt then -Int.ofNat o3.dw else 0) + (if Nat.ble o4.pt 6 then Int.ofNat o4.dw else if Nat.ble 8 o4.pt then -Int.ofNat o4.dw else 0) ≤ 0
    simp only [mul_ite3_eq] at hmain; exact hmain
  omega

private lemma ny2_pair_cut_rows_ok {ew forbE : Nat}
    (hforb : ∀ i < 9, bit forbE i = true → bit ew i = false)
    {o0 o1 o2 o3 o4 : NyWOpt}
    (hd0 : o0.dw = degW ew 0) (hd1 : o1.dw = degW ew 1) (hd2 : o2.dw = degW ew 2)
    (hd3 : o3.dw = degW ew 3) (hd4 : o4.dw = degW ew 4)
    {csz3 nY5 kE0 kE1 kE2 m1 m2 ex0 ex1 : Nat}
    {rid : Nat} (hrid1 : 124 ≤ rid) (hrid2 : rid ≤ 133) :
    wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 0 o0 + wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 1 o1 +
    wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 2 o2 + wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 3 o3 +
    wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 4 o4 ≤ rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid := by
  have he (i : Nat) (hi : i < 9) : b2n (bit ew i) ≤ b2n (!bit forbE i) :=
    b2n_imp fun h => by cases hf : bit forbE i; rfl; exact absurd h (by rw [hforb i hi hf]; decide)
  have hle_i (i : Nat) (hi : i < 9) : b2n (bit ew i) ≤ 1 := b2n_le1 _
  have he0 := he 0 (by decide); have he1 := he 1 (by decide); have he2 := he 2 (by decide)
  have he3 := he 3 (by decide); have he4 := he 4 (by decide); have he5 := he 5 (by decide)
  have he6 := he 6 (by decide); have he7 := he 7 (by decide); have he8 := he 8 (by decide)
  have hb0 := hle_i 0 (by decide); have hb1 := hle_i 1 (by decide); have hb2 := hle_i 2 (by decide)
  have hb3 := hle_i 3 (by decide); have hb4 := hle_i 4 (by decide); have hb5 := hle_i 5 (by decide)
  have hb6 := hle_i 6 (by decide); have hb7 := hle_i 7 (by decide); have hb8 := hle_i 8 (by decide)
  have hdw0 : o0.dw = b2n (bit ew 0) + b2n (bit ew 1) + b2n (bit ew 2) + b2n (bit ew 3) := hd0
  have hdw1 : o1.dw = b2n (bit ew 0) + b2n (bit ew 4) + b2n (bit ew 5) + b2n (bit ew 6) := hd1
  have hdw2 : o2.dw = b2n (bit ew 1) + b2n (bit ew 4) + b2n (bit ew 7) + b2n (bit ew 8) := hd2
  have hdw3 : o3.dw = b2n (bit ew 2) + b2n (bit ew 5) + b2n (bit ew 7) := hd3
  have hdw4 : o4.dw = b2n (bit ew 3) + b2n (bit ew 6) + b2n (bit ew 8) := hd4
  rcases (show rid = 124 ∨ rid = 125 ∨ rid = 126 ∨ rid = 127 ∨ rid = 128 ∨
      rid = 129 ∨ rid = 130 ∨ rid = 131 ∨ rid = 132 ∨ rid = 133 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Int.ofNat o0.dw + Int.ofNat o1.dw + -Int.ofNat o2.dw + -Int.ofNat o3.dw + -Int.ofNat o4.dw ≤ (if !bit forbE 0 then 2 else 0)
    cases hf : bit forbE 0 <;> simp only [hf, Bool.not_false, Bool.not_true, b2n_false, b2n_true, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at he0 ⊢ <;> omega
  · change Int.ofNat o0.dw + -Int.ofNat o1.dw + Int.ofNat o2.dw + -Int.ofNat o3.dw + -Int.ofNat o4.dw ≤ (if !bit forbE 1 then 2 else 0)
    cases hf : bit forbE 1 <;> simp only [hf, Bool.not_false, Bool.not_true, b2n_false, b2n_true, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at he1 ⊢ <;> omega
  · change Int.ofNat o0.dw + -Int.ofNat o1.dw + -Int.ofNat o2.dw + Int.ofNat o3.dw + -Int.ofNat o4.dw ≤ (if !bit forbE 2 then 2 else 0)
    cases hf : bit forbE 2 <;> simp only [hf, Bool.not_false, Bool.not_true, b2n_false, b2n_true, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at he2 ⊢ <;> omega
  · change Int.ofNat o0.dw + -Int.ofNat o1.dw + -Int.ofNat o2.dw + -Int.ofNat o3.dw + Int.ofNat o4.dw ≤ (if !bit forbE 3 then 2 else 0)
    cases hf : bit forbE 3 <;> simp only [hf, Bool.not_false, Bool.not_true, b2n_false, b2n_true, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at he3 ⊢ <;> omega
  · change -Int.ofNat o0.dw + Int.ofNat o1.dw + Int.ofNat o2.dw + -Int.ofNat o3.dw + -Int.ofNat o4.dw ≤ (if !bit forbE 4 then 2 else 0)
    cases hf : bit forbE 4 <;> simp only [hf, Bool.not_false, Bool.not_true, b2n_false, b2n_true, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at he4 ⊢ <;> omega
  · change -Int.ofNat o0.dw + Int.ofNat o1.dw + -Int.ofNat o2.dw + Int.ofNat o3.dw + -Int.ofNat o4.dw ≤ (if !bit forbE 5 then 2 else 0)
    cases hf : bit forbE 5 <;> simp only [hf, Bool.not_false, Bool.not_true, b2n_false, b2n_true, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at he5 ⊢ <;> omega
  · change -Int.ofNat o0.dw + Int.ofNat o1.dw + -Int.ofNat o2.dw + -Int.ofNat o3.dw + Int.ofNat o4.dw ≤ (if !bit forbE 6 then 2 else 0)
    cases hf : bit forbE 6 <;> simp only [hf, Bool.not_false, Bool.not_true, b2n_false, b2n_true, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at he6 ⊢ <;> omega
  · change -Int.ofNat o0.dw + -Int.ofNat o1.dw + Int.ofNat o2.dw + Int.ofNat o3.dw + -Int.ofNat o4.dw ≤ (if !bit forbE 7 then 2 else 0)
    cases hf : bit forbE 7 <;> simp only [hf, Bool.not_false, Bool.not_true, b2n_false, b2n_true, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at he7 ⊢ <;> omega
  · change -Int.ofNat o0.dw + -Int.ofNat o1.dw + Int.ofNat o2.dw + -Int.ofNat o3.dw + Int.ofNat o4.dw ≤ (if !bit forbE 8 then 2 else 0)
    cases hf : bit forbE 8 <;> simp only [hf, Bool.not_false, Bool.not_true, b2n_false, b2n_true, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at he8 ⊢ <;> omega
  · change -Int.ofNat o0.dw + -Int.ofNat o1.dw + -Int.ofNat o2.dw + Int.ofNat o3.dw + Int.ofNat o4.dw ≤ 0; simp only [Int.ofNat_eq_natCast]; omega

private lemma td0W_le_tdMinW (m1 m2 csz3 w : Nat) : td0W m1 m2 w ≤ tdMinW m1 m2 csz3 w := by
  unfold tdMinW; split_ifs
  · rw [maxN_eq]; exact Nat.le_max_left _ _
  · exact Nat.le_refl _

private lemma mem_if_acc {α : Type} {Q : Prop} {c : Bool} {acc xs : List α} {x : α}
    (h : x ∈ if c = true then acc else xs) (hacc : x ∈ acc → Q) (hxs : x ∈ xs → Q) : Q := by
  cases c <;> simp at h
  · exact hxs h
  · exact hacc h

private lemma buildUs_go_props (w csz3 ew_w ba maxF4 bu td0 uY cap p r nw ma mfF4 : Nat)
    (hnw : nw = r - ew_w) (hcap : cap ≤ 11 - 2 * td0) (hr : p = 0 → r = ew_w) :
    ∀ (us : List Nat) (acc : List UOpt),
      (∀ u ∈ acc, (UOpt.pd u) = r + (UOpt.na u) + (r - ew_w) + p ∧ (p = 0 → (UOpt.nwHi u) ≤ (UOpt.mt0 u) + (UOpt.mtSlack u))) →
      ∀ u ∈ buildUs.go w csz3 ew_w ba maxF4 bu td0 uY cap p r nw ma mfF4 us acc,
        (UOpt.pd u) = r + (UOpt.na u) + (r - ew_w) + p ∧ (p = 0 → (UOpt.nwHi u) ≤ (UOpt.mt0 u) + (UOpt.mtSlack u))
  | [], acc, hacc, u, hmem => hacc u hmem
  | u0 :: us, acc, hacc, u, hmem => by
    unfold buildUs.go at hmem
    refine buildUs_go_props w csz3 ew_w ba maxF4 bu td0 uY cap p r nw ma mfF4 hnw hcap hr us _ ?_ u hmem
    intro x hx
    refine mem_if_acc hx (hacc x) fun hx => mem_if_acc hx (hacc x) fun hx => mem_if_acc hx (hacc x) fun hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx'
    · refine ⟨by subst hnw; rfl, fun hp0 => ?_⟩
      dsimp only
      simp only [hp0, beq_self_eq_true, ↓reduceIte, minN_eq]
      have hr0 := hr hp0; subst hr0
      omega
    · exact hacc x hx'

private lemma buildUs_props {w csz3 ew_w ba maxF4 bu td0 uY cap p r : Nat}
    (hcap : cap ≤ 11 - 2 * td0) (hr : p = 0 → r = ew_w) {u : UOpt}
    (hu : u ∈ buildUs w csz3 ew_w ba maxF4 bu td0 uY cap p r) :
    (UOpt.pd u) = r + (UOpt.na u) + (r - ew_w) + p ∧ (p = 0 → (UOpt.nwHi u) ≤ (UOpt.mt0 u) + (UOpt.mtSlack u)) :=
  buildUs_go_props w csz3 ew_w ba maxF4 bu td0 uY cap p r (r - ew_w) (cap - r) _ rfl hcap hr (sup3 bu) []
    (fun _ h => nomatch h) u hu

private lemma packEOpt_props {p r nw ma ba : Nat} {us : List UOpt} {o : EOpt}
    (h : packEOpt p r nw ma ba us = some o) :
    (EOpt.p o) = p ∧ (EOpt.r o) = r ∧ (EOpt.nw o) = nw ∧ (EOpt.us o) = us := by
  unfold packEOpt at h
  cases us with
  | nil => exact nomatch h
  | cons u rest =>
    dsimp only at h
    injection h with h'
    subst h'
    exact ⟨rfl, rfl, rfl, rfl⟩

private lemma tryEOpt_props {w csz3 ew_w ba maxF4 bu td0 uY cap p r : Nat} {acc : List EOpt}
    (hcap : cap ≤ 11 - 2 * td0) (hr : p = 0 → r = ew_w)
    (hacc : ∀ o ∈ acc, ∀ u ∈ (EOpt.us o), (UOpt.pd u) = (EOpt.r o) + (UOpt.na u) + (EOpt.nw o) + (EOpt.p o) ∧ ((EOpt.p o) = 0 → (UOpt.nwHi u) ≤ (UOpt.mt0 u) + (UOpt.mtSlack u)))
    {o : EOpt} (ho : o ∈ tryEOpt w csz3 ew_w ba maxF4 bu td0 uY cap p r acc) :
    ∀ u ∈ (EOpt.us o), (UOpt.pd u) = (EOpt.r o) + (UOpt.na u) + (EOpt.nw o) + (EOpt.p o) ∧ ((EOpt.p o) = 0 → (UOpt.nwHi u) ≤ (UOpt.mt0 u) + (UOpt.mtSlack u)) := by
  unfold tryEOpt at ho
  dsimp only at ho
  by_cases h1 : Nat.blt r ew_w = true
  · rw [if_pos h1] at ho; exact hacc o ho
  rw [if_neg h1] at ho
  by_cases h2 : (Nat.blt 6 (r - ew_w + p + uY) || Nat.blt cap (r + ba + p)) = true
  · rw [if_pos h2] at ho; exact hacc o ho
  rw [if_neg h2] at ho
  cases hpk : packEOpt p r (r - ew_w) (cap - r) ba (buildUs w csz3 ew_w ba maxF4 bu td0 uY cap p r) with
  | none => rw [hpk] at ho; exact hacc o ho
  | some eo =>
    rw [hpk] at ho
    rcases List.mem_cons.mp ho with rfl | hmem
    · obtain ⟨hp, hr', hnw, hus⟩ := packEOpt_props hpk
      intro u hu
      rw [hp, hr', hnw]; rw [hus] at hu
      exact buildUs_props hcap hr hu
    · exact hacc o hmem

private lemma buildEOpts_goP_props (w csz3 ew_w bu td0 uY ba maxF4 cap : Nat)
    (hcap : cap ≤ 11 - 2 * td0) :
    ∀ (p : Nat) (acc : List EOpt),
      (∀ o ∈ acc, ∀ u ∈ (EOpt.us o), (UOpt.pd u) = (EOpt.r o) + (UOpt.na u) + (EOpt.nw o) + (EOpt.p o) ∧ ((EOpt.p o) = 0 → (UOpt.nwHi u) ≤ (UOpt.mt0 u) + (UOpt.mtSlack u))) →
      ∀ o ∈ buildEOpts.goP w csz3 ew_w bu td0 uY ba maxF4 cap p acc,
        ∀ u ∈ (EOpt.us o), (UOpt.pd u) = (EOpt.r o) + (UOpt.na u) + (EOpt.nw o) + (EOpt.p o) ∧ ((EOpt.p o) = 0 → (UOpt.nwHi u) ≤ (UOpt.mt0 u) + (UOpt.mtSlack u))
  | 0, acc, hacc => by
    unfold buildEOpts.goP
    simp only [beq_self_eq_true, ↓reduceIte]
    exact fun o ho => tryEOpt_props hcap (fun _ => rfl) hacc ho
  | k + 1, acc, hacc => by
    unfold buildEOpts.goP
    dsimp only
    have hne : (k + 1 == 0) = false := rfl
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    have ha6 : ∀ o ∈ tryEOpt w csz3 ew_w ba maxF4 bu td0 uY cap (k + 1) 6 acc,
        ∀ u ∈ (EOpt.us o), (UOpt.pd u) = (EOpt.r o) + (UOpt.na u) + (EOpt.nw o) + (EOpt.p o) ∧ ((EOpt.p o) = 0 → (UOpt.nwHi u) ≤ (UOpt.mt0 u) + (UOpt.mtSlack u)) :=
      fun o ho => tryEOpt_props (p := k + 1) hcap (fun h => Nat.noConfusion h) hacc ho
    refine buildEOpts_goP_props w csz3 ew_w bu td0 uY ba maxF4 cap hcap k _ ?_
    split_ifs
    · exact fun o ho => tryEOpt_props (p := k + 1) hcap (fun h => Nat.noConfusion h) ha6 ho
    · exact ha6

private lemma buildEOpts_props {m1 m2 csz3 w ew_w : Nat} {o : EOpt}
    (ho : o ∈ buildEOpts w csz3 ew_w (buW m1 m2 w) (td0W m1 m2 w) (tdMinW m1 m2 csz3 w) (uYW m1 m2 w))
    {u : UOpt} (hu : u ∈ (EOpt.us o)) :
    (UOpt.pd u) = (EOpt.r o) + (UOpt.na u) + (EOpt.nw o) + (EOpt.p o) ∧ ((EOpt.p o) = 0 → (UOpt.nwHi u) ≤ (UOpt.mt0 u) + (UOpt.mtSlack u)) := by
  unfold buildEOpts at ho
  have htd := td0W_le_tdMinW m1 m2 csz3 w
  have hcap : minN 9 (11 - 2 * tdMinW m1 m2 csz3 w) ≤ 11 - 2 * td0W m1 m2 w := by
    rw [minN_eq]; omega
  exact buildEOpts_goP_props w csz3 ew_w (buW m1 m2 w) (td0W m1 m2 w) (uYW m1 m2 w) _ _ _ hcap _ []
    (fun _ h => nomatch h) o ho u hu

private lemma checkULeaf_extract {m1 m2 csz3 ew t1m t2m c2B P eRYW_p uPdLim nY5Mask cov0 cov1 cov2 : Nat}
    {o0 o1 o2 o3 o4 : EOpt} {u0 u1 u2 u3 u4 : UOpt}
    (h : checkULeaf m1 m2 csz3 ew t1m t2m c2B P eRYW_p uPdLim nY5Mask cov0 cov1 cov2 o0 o1 o2 o3 o4 u0 u1 u2 u3 u4 = true) :
    40 + ((UOpt.ru u0) + (UOpt.ru u1) + (UOpt.ru u2) + (UOpt.ru u3) + (UOpt.ru u4)) + cov0 + cov1 + cov2 ≤ 100 ∧
    ∃ ex0 ex1, (ex0 = 0 ∨ ex0 = 1) ∧ (ex1 = 0 ∨ ex1 = 1) ∧
      let fm := (if ex0 == 0 then 1 else 0) + (if ex1 == 0 then 2 else 0) + (if csz3 == 1 then 4 else 0)
      let fa0 := pop3 (and3 (UOpt.miss u0) fm); let fa1 := pop3 (and3 (UOpt.miss u1) fm); let fa2 := pop3 (and3 (UOpt.miss u2) fm)
      let fa3 := pop3 (and3 (UOpt.miss u3) fm); let fa4 := pop3 (and3 (UOpt.miss u4) fm)
      let na0 := maxN (UOpt.na u0) ((EOpt.ba o0) + (EOpt.p o0) + fa0); let na1 := maxN (UOpt.na u1) ((EOpt.ba o1) + (EOpt.p o1) + fa1)
      let na2 := maxN (UOpt.na u2) ((EOpt.ba o2) + (EOpt.p o2) + fa2); let na3 := maxN (UOpt.na u3) ((EOpt.ba o3) + (EOpt.p o3) + fa3)
      let na4 := maxN (UOpt.na u4) ((EOpt.ba o4) + (EOpt.p o4) + fa4)
      na0 ≤ (EOpt.ma o0) ∧ na1 ≤ (EOpt.ma o1) ∧ na2 ≤ (EOpt.ma o2) ∧ na3 ≤ (EOpt.ma o3) ∧ na4 ≤ (EOpt.ma o4) ∧
      (csz3 = 1 → (EOpt.r o3) + na3 + (EOpt.r o4) + na4 ≤ 6) ∧
      let pdA := ((EOpt.r o0) + na0 + (EOpt.nw o0) + (EOpt.p o0)) + ((EOpt.r o1) + na1 + (EOpt.nw o1) + (EOpt.p o1)) + ((EOpt.r o2) + na2 + (EOpt.nw o2) + (EOpt.p o2)) +
                 ((EOpt.r o3) + na3 + (EOpt.nw o3) + (EOpt.p o3)) + ((EOpt.r o4) + na4 + (EOpt.nw o4) + (EOpt.p o4))
      let s034Cap := if csz3 == 1 then 6 - ((EOpt.r o3) + na3 + (EOpt.r o4) + na4) else 99
      let chOf (o : EOpt) (u : UOpt) (fa : Nat) : Nat :=
        if (EOpt.p o) == 0 then minN (UOpt.nwHi u) ((11 + (EOpt.ba o) + fa) - (2 * (UOpt.uMin u) + (EOpt.r o))) else 0
      checkNy5Leaf csz3 t1m t2m c2B P eRYW_p ((UOpt.ru u0) + (UOpt.ru u1) + (UOpt.ru u2) + (UOpt.ru u3) + (UOpt.ru u4))
        ((UOpt.mt0 u0) + (UOpt.mt0 u1) + (UOpt.mt0 u2) + (UOpt.mt0 u3) + (UOpt.mt0 u4)) ((UOpt.mtSlack u0) + (UOpt.mtSlack u1) + (UOpt.mtSlack u2) + (UOpt.mtSlack u3) + (UOpt.mtSlack u4))
        (((EOpt.ma o0) - (EOpt.ba o0) - (EOpt.p o0)) + ((EOpt.ma o1) - (EOpt.ba o1) - (EOpt.p o1)) + ((EOpt.ma o2) - (EOpt.ba o2) - (EOpt.p o2)) + ((EOpt.ma o3) - (EOpt.ba o3) - (EOpt.p o3)) + ((EOpt.ma o4) - (EOpt.ba o4) - (EOpt.p o4)))
        ((if bit (UOpt.u u0) 2 then minN 1 ((EOpt.ma o0) - (EOpt.ba o0) - (EOpt.p o0)) else 0) + (if bit (UOpt.u u1) 2 then minN 1 ((EOpt.ma o1) - (EOpt.ba o1) - (EOpt.p o1)) else 0) + (if bit (UOpt.u u2) 2 then minN 1 ((EOpt.ma o2) - (EOpt.ba o2) - (EOpt.p o2)) else 0))
        ex0 ex1 pdA s034Cap nY5Mask o0 o1 o2 o3 o4 u0 u1 u2 u3 u4
        (chOf o0 u0 fa0) (chOf o1 u1 fa1) (chOf o2 u2 fa2) (chOf o3 u3 fa3) (chOf o4 u4 fa4) cov0 cov1 cov2 = true := by
  unfold checkULeaf at h
  obtain ⟨_, h⟩ := if_neg_true h
  obtain ⟨hru, h⟩ := if_neg_true h
  have hru' : 40 + ((UOpt.ru u0) + (UOpt.ru u1) + (UOpt.ru u2) + (UOpt.ru u3) + (UOpt.ru u4)) + cov0 + cov1 + cov2 ≤ 100 := by
    simp only [Nat.blt_eq] at hru; omega
  refine ⟨hru', ?_⟩
  have hrun (ex0 ex1 : Nat) (hx0 : ex0 = 0 ∨ ex0 = 1) (hx1 : ex1 = 0 ∨ ex1 = 1)
      (hr : (let fm := (if ex0 == 0 then 1 else 0) + (if ex1 == 0 then 2 else 0) + (if csz3 == 1 then 4 else 0)
        let fa0 := pop3 (and3 (UOpt.miss u0) fm); let fa1 := pop3 (and3 (UOpt.miss u1) fm); let fa2 := pop3 (and3 (UOpt.miss u2) fm)
        let fa3 := pop3 (and3 (UOpt.miss u3) fm); let fa4 := pop3 (and3 (UOpt.miss u4) fm)
        let na0 := maxN (UOpt.na u0) ((EOpt.ba o0) + (EOpt.p o0) + fa0); let na1 := maxN (UOpt.na u1) ((EOpt.ba o1) + (EOpt.p o1) + fa1)
        let na2 := maxN (UOpt.na u2) ((EOpt.ba o2) + (EOpt.p o2) + fa2); let na3 := maxN (UOpt.na u3) ((EOpt.ba o3) + (EOpt.p o3) + fa3)
        let na4 := maxN (UOpt.na u4) ((EOpt.ba o4) + (EOpt.p o4) + fa4)
        if Nat.blt (EOpt.ma o0) na0 || Nat.blt (EOpt.ma o1) na1 || Nat.blt (EOpt.ma o2) na2 || Nat.blt (EOpt.ma o3) na3 || Nat.blt (EOpt.ma o4) na4 then false else
        let pdA := ((EOpt.r o0) + na0 + (EOpt.nw o0) + (EOpt.p o0)) + ((EOpt.r o1) + na1 + (EOpt.nw o1) + (EOpt.p o1)) + ((EOpt.r o2) + na2 + (EOpt.nw o2) + (EOpt.p o2)) +
                   ((EOpt.r o3) + na3 + (EOpt.nw o3) + (EOpt.p o3)) + ((EOpt.r o4) + na4 + (EOpt.nw o4) + (EOpt.p o4))
        if Nat.blt uPdLim pdA then false else
        if csz3 == 1 && Nat.blt 6 ((EOpt.r o3) + na3 + (EOpt.r o4) + na4) then false else
        let fm0 := and3 (UOpt.miss u0) fm; let fm1 := and3 (UOpt.miss u1) fm; let fm2 := and3 (UOpt.miss u2) fm; let fm3 := and3 (UOpt.miss u3) fm; let fm4 := and3 (UOpt.miss u4) fm
        if (Nat.blt 0 (EOpt.p o0) && Nat.blt 6 ((EOpt.nw o0) + (EOpt.p o0) + uYW m1 m2 0 + soloYCnt ew fm0 fm1 fm2 fm3 fm4 0)) ||
           (Nat.blt 0 (EOpt.p o1) && Nat.blt 6 ((EOpt.nw o1) + (EOpt.p o1) + uYW m1 m2 1 + soloYCnt ew fm0 fm1 fm2 fm3 fm4 1)) ||
           (Nat.blt 0 (EOpt.p o2) && Nat.blt 6 ((EOpt.nw o2) + (EOpt.p o2) + uYW m1 m2 2 + soloYCnt ew fm0 fm1 fm2 fm3 fm4 2)) ||
           (Nat.blt 0 (EOpt.p o3) && Nat.blt 6 ((EOpt.nw o3) + (EOpt.p o3) + uYW m1 m2 3 + soloYCnt ew fm0 fm1 fm2 fm3 fm4 3)) ||
           (Nat.blt 0 (EOpt.p o4) && Nat.blt 6 ((EOpt.nw o4) + (EOpt.p o4) + uYW m1 m2 4 + soloYCnt ew fm0 fm1 fm2 fm3 fm4 4)) then false else
        let s034Cap := if csz3 == 1 then 6 - ((EOpt.r o3) + na3 + (EOpt.r o4) + na4) else 99
        let chOf (o : EOpt) (u : UOpt) (fa : Nat) : Nat :=
          if (EOpt.p o) == 0 then minN (UOpt.nwHi u) ((11 + (EOpt.ba o) + fa) - (2 * (UOpt.uMin u) + (EOpt.r o))) else 0
        checkNy5Leaf csz3 t1m t2m c2B P eRYW_p ((UOpt.ru u0) + (UOpt.ru u1) + (UOpt.ru u2) + (UOpt.ru u3) + (UOpt.ru u4))
          ((UOpt.mt0 u0) + (UOpt.mt0 u1) + (UOpt.mt0 u2) + (UOpt.mt0 u3) + (UOpt.mt0 u4)) ((UOpt.mtSlack u0) + (UOpt.mtSlack u1) + (UOpt.mtSlack u2) + (UOpt.mtSlack u3) + (UOpt.mtSlack u4))
          (((EOpt.ma o0) - (EOpt.ba o0) - (EOpt.p o0)) + ((EOpt.ma o1) - (EOpt.ba o1) - (EOpt.p o1)) + ((EOpt.ma o2) - (EOpt.ba o2) - (EOpt.p o2)) + ((EOpt.ma o3) - (EOpt.ba o3) - (EOpt.p o3)) + ((EOpt.ma o4) - (EOpt.ba o4) - (EOpt.p o4)))
          ((if bit (UOpt.u u0) 2 then minN 1 ((EOpt.ma o0) - (EOpt.ba o0) - (EOpt.p o0)) else 0) + (if bit (UOpt.u u1) 2 then minN 1 ((EOpt.ma o1) - (EOpt.ba o1) - (EOpt.p o1)) else 0) + (if bit (UOpt.u u2) 2 then minN 1 ((EOpt.ma o2) - (EOpt.ba o2) - (EOpt.p o2)) else 0))
          ex0 ex1 pdA s034Cap nY5Mask o0 o1 o2 o3 o4 u0 u1 u2 u3 u4
          (chOf o0 u0 fa0) (chOf o1 u1 fa1) (chOf o2 u2 fa2) (chOf o3 u3 fa3) (chOf o4 u4 fa4) cov0 cov1 cov2) = true) :
      ∃ ex0 ex1, (ex0 = 0 ∨ ex0 = 1) ∧ (ex1 = 0 ∨ ex1 = 1) ∧
        let fm := (if ex0 == 0 then 1 else 0) + (if ex1 == 0 then 2 else 0) + (if csz3 == 1 then 4 else 0)
        let fa0 := pop3 (and3 (UOpt.miss u0) fm); let fa1 := pop3 (and3 (UOpt.miss u1) fm); let fa2 := pop3 (and3 (UOpt.miss u2) fm)
        let fa3 := pop3 (and3 (UOpt.miss u3) fm); let fa4 := pop3 (and3 (UOpt.miss u4) fm)
        let na0 := maxN (UOpt.na u0) ((EOpt.ba o0) + (EOpt.p o0) + fa0); let na1 := maxN (UOpt.na u1) ((EOpt.ba o1) + (EOpt.p o1) + fa1)
        let na2 := maxN (UOpt.na u2) ((EOpt.ba o2) + (EOpt.p o2) + fa2); let na3 := maxN (UOpt.na u3) ((EOpt.ba o3) + (EOpt.p o3) + fa3)
        let na4 := maxN (UOpt.na u4) ((EOpt.ba o4) + (EOpt.p o4) + fa4)
        na0 ≤ (EOpt.ma o0) ∧ na1 ≤ (EOpt.ma o1) ∧ na2 ≤ (EOpt.ma o2) ∧ na3 ≤ (EOpt.ma o3) ∧ na4 ≤ (EOpt.ma o4) ∧
        (csz3 = 1 → (EOpt.r o3) + na3 + (EOpt.r o4) + na4 ≤ 6) ∧
        let pdA := ((EOpt.r o0) + na0 + (EOpt.nw o0) + (EOpt.p o0)) + ((EOpt.r o1) + na1 + (EOpt.nw o1) + (EOpt.p o1)) + ((EOpt.r o2) + na2 + (EOpt.nw o2) + (EOpt.p o2)) +
                   ((EOpt.r o3) + na3 + (EOpt.nw o3) + (EOpt.p o3)) + ((EOpt.r o4) + na4 + (EOpt.nw o4) + (EOpt.p o4))
        let s034Cap := if csz3 == 1 then 6 - ((EOpt.r o3) + na3 + (EOpt.r o4) + na4) else 99
        let chOf (o : EOpt) (u : UOpt) (fa : Nat) : Nat :=
          if (EOpt.p o) == 0 then minN (UOpt.nwHi u) ((11 + (EOpt.ba o) + fa) - (2 * (UOpt.uMin u) + (EOpt.r o))) else 0
        checkNy5Leaf csz3 t1m t2m c2B P eRYW_p ((UOpt.ru u0) + (UOpt.ru u1) + (UOpt.ru u2) + (UOpt.ru u3) + (UOpt.ru u4))
          ((UOpt.mt0 u0) + (UOpt.mt0 u1) + (UOpt.mt0 u2) + (UOpt.mt0 u3) + (UOpt.mt0 u4)) ((UOpt.mtSlack u0) + (UOpt.mtSlack u1) + (UOpt.mtSlack u2) + (UOpt.mtSlack u3) + (UOpt.mtSlack u4))
          (((EOpt.ma o0) - (EOpt.ba o0) - (EOpt.p o0)) + ((EOpt.ma o1) - (EOpt.ba o1) - (EOpt.p o1)) + ((EOpt.ma o2) - (EOpt.ba o2) - (EOpt.p o2)) + ((EOpt.ma o3) - (EOpt.ba o3) - (EOpt.p o3)) + ((EOpt.ma o4) - (EOpt.ba o4) - (EOpt.p o4)))
          ((if bit (UOpt.u u0) 2 then minN 1 ((EOpt.ma o0) - (EOpt.ba o0) - (EOpt.p o0)) else 0) + (if bit (UOpt.u u1) 2 then minN 1 ((EOpt.ma o1) - (EOpt.ba o1) - (EOpt.p o1)) else 0) + (if bit (UOpt.u u2) 2 then minN 1 ((EOpt.ma o2) - (EOpt.ba o2) - (EOpt.p o2)) else 0))
          ex0 ex1 pdA s034Cap nY5Mask o0 o1 o2 o3 o4 u0 u1 u2 u3 u4
          (chOf o0 u0 fa0) (chOf o1 u1 fa1) (chOf o2 u2 fa2) (chOf o3 u3 fa3) (chOf o4 u4 fa4) cov0 cov1 cov2 = true := by
    dsimp only at hr
    obtain ⟨hma, hr⟩ := if_neg_true hr
    obtain ⟨_, hr⟩ := if_neg_true hr
    obtain ⟨h34, hr⟩ := if_neg_true hr
    obtain ⟨_, hr⟩ := if_neg_true hr
    simp only [Bool.or_eq_true, Nat.blt_eq, not_or, not_lt] at hma
    refine ⟨ex0, ex1, hx0, hx1, hma.1.1.1.1, hma.1.1.1.2, hma.1.1.2, hma.1.2, hma.2, ?_, hr⟩
    intro hc1; subst hc1; simp only [beq_self_eq_true, Bool.true_and, Nat.blt_eq, ↓reduceIte] at h34 ⊢; omega
  rcases Bool.or_eq_true_iff.mp h with h' | h11
  · rcases Bool.or_eq_true_iff.mp h' with h'' | h10
    · rcases Bool.or_eq_true_iff.mp h'' with h00 | h01
      · exact hrun 0 0 (Or.inl rfl) (Or.inl rfl) h00
      · exact hrun 0 1 (Or.inl rfl) (Or.inr rfl) h01
    · exact hrun 1 0 (Or.inr rfl) (Or.inl rfl) h10
  · exact hrun 1 1 (Or.inr rfl) (Or.inr rfl) h11

private lemma mkWOpt_eq_some {csz3 w dw ex0 ex1 : Nat} {o : EOpt} {u : UOpt}
    (hma : maxN (UOpt.na u) ((EOpt.ba o) + (EOpt.p o) + pop3 (and3 (UOpt.miss u) ((if ex0 == 0 then 1 else 0) + (if ex1 == 0 then 2 else 0) + (if csz3 == 1 then 4 else 0)))) ≤ (EOpt.ma o)) :
    ∃ nw, mkWOpt csz3 w dw ex0 ex1 o u = some nw ∧
      nw.dw = dw ∧ nw.p = (EOpt.p o) ∧ nw.r = (EOpt.r o) ∧ nw.nw = (EOpt.nw o) ∧ nw.u = (UOpt.u u) ∧
      nw.na = maxN (UOpt.na u) ((EOpt.ba o) + (EOpt.p o) + pop3 (and3 (UOpt.miss u) ((if ex0 == 0 then 1 else 0) + (if ex1 == 0 then 2 else 0) + (if csz3 == 1 then 4 else 0)))) ∧
      nw.uh = (UOpt.uh u) ∧ nw.pt = (UOpt.pt u) ∧ nw.pd0 = (UOpt.pd u) ∧
      nw.pdA = (EOpt.r o) + nw.na + (EOpt.nw o) + (EOpt.p o) ∧ nw.ru = (UOpt.ru u) ∧ nw.f2 = (UOpt.f2 u) ∧ nw.f3 = (UOpt.f3 u) ∧ nw.f4 = (UOpt.f4 u) ∧
      nw.mt0 = (UOpt.mt0 u) ∧ nw.mtSlack = (UOpt.mtSlack u) ∧ nw.nwHi = (UOpt.nwHi u) ∧
      nw.ch = (if (EOpt.p o) == 0 then minN (UOpt.nwHi u) ((11 + (EOpt.ba o) + pop3 (and3 (UOpt.miss u) ((if ex0 == 0 then 1 else 0) + (if ex1 == 0 then 2 else 0) + (if csz3 == 1 then 4 else 0)))) - (2 * (UOpt.uMin u) + (EOpt.r o))) else 0) ∧
      nw.rm = (EOpt.ma o) - (EOpt.ba o) - (EOpt.p o) ∧
      nw.w012u3 = (if Nat.blt w 3 && bit (UOpt.u u) 2 then minN 1 ((EOpt.ma o) - (EOpt.ba o) - (EOpt.p o)) else 0) ∧
      nw.c0v = (if !bit (UOpt.u u) 0 then (if Nat.blt 0 (EOpt.p o) then (EOpt.nw o) + (if (EOpt.r o) == 5 then (EOpt.p o) else 0) else 0) else 0) ∧
      nw.c1v = (if !bit (UOpt.u u) 1 then (if Nat.blt 0 (EOpt.p o) then (EOpt.nw o) + (if (EOpt.r o) == 5 then (EOpt.p o) else 0) else 0) else 0) ∧
      nw.c2v = (if !bit (UOpt.u u) 2 then (if Nat.blt 0 (EOpt.p o) then (EOpt.nw o) + (if (EOpt.r o) == 5 then (EOpt.p o) else 0) else 0) else 0) := by
  unfold mkWOpt
  have hnb : Nat.blt (EOpt.ma o) (maxN (UOpt.na u) ((EOpt.ba o) + (EOpt.p o) + pop3 (and3 (UOpt.miss u) ((if ex0 == 0 then 1 else 0) + (if ex1 == 0 then 2 else 0) + (if csz3 == 1 then 4 else 0))))) = false :=
    Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
  dsimp only; rw [hnb]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma pdA_le55_of_blt {p n : Nat}
    (h1 : ¬ (Nat.blt 72 (15 + p + 2 * ((n + 1) / 2)) = true)) (h2 : 2 ≤ n) : p ≤ 55 := by
  simp only [Nat.blt_eq] at h1; omega

private lemma p2e_le24_of_div {p e : Nat} (hp : p ≤ 16) (he : e ≤ (24 - p) / 2) : p + 2 * e ≤ 24 := by omega

private lemma le_of_not_blt {a b : Nat} (h : ¬ (Nat.blt a b = true)) : b ≤ a := by
  simp only [Nat.blt_eq] at h; omega

private lemma ge_of_not_blt {a b : Nat} (h : ¬ (Nat.blt a b = true)) : b ≤ a := le_of_not_blt h

private lemma le_of_le_minN {a b c : Nat} (h : a ≤ minN b c) : a ≤ b ∧ a ≤ c := by
  rw [minN_eq] at h; exact ⟨Nat.le_trans h (Nat.min_le_left _ _), Nat.le_trans h (Nat.min_le_right _ _)⟩

private lemma le_of_maxN_le {a b c : Nat} (h : maxN a b ≤ c) : a ≤ c ∧ b ≤ c := by
  rw [maxN_eq] at h; exact ⟨Nat.le_trans (Nat.le_max_left a b) h, Nat.le_trans (Nat.le_max_right a b) h⟩

private lemma sub_minN13_le12 {a b c d x : Nat} (h : x ≤ minN 13 a - 3 - b - c - d) : x ≤ 12 := by rw [minN_eq] at h; omega

private lemma le_add5_of_min {s a b c d e cap : Nat} (h : s ≤ (a + b + c) + minN (d + e) cap) :
    s ≤ a + b + c + d + e := by
  have hm := (le_of_le_minN (Nat.le_refl (minN (d + e) cap))).1; omega

private lemma add5_le_add5 {s a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 c0 c1 c2 c3 c4 : Nat}
    (hs : s ≤ a0 + a1 + a2 + a3 + a4)
    (h0 : a0 ≤ b0 + c0) (h1 : a1 ≤ b1 + c1) (h2 : a2 ≤ b2 + c2) (h3 : a3 ≤ b3 + c3) (h4 : a4 ≤ b4 + c4) :
    s ≤ (b0 + b1 + b2 + b3 + b4) + (c0 + c1 + c2 + c3 + c4) := by omega

private lemma ny2_ct_le_mt (nY5 kE0 kE1 kE2 : Nat) (o : EOpt) (u : UOpt)
    (hmt : (EOpt.p o) = 0 → (UOpt.nwHi u) ≤ (UOpt.mt0 u) + (UOpt.mtSlack u)) :
    (if (EOpt.p o) == 0 then (if (UOpt.u u) == 7 then minN nY5 (UOpt.nwHi u) else if (UOpt.u u) == 6 then minN kE0 (UOpt.nwHi u) else if (UOpt.u u) == 5 then minN kE1 (UOpt.nwHi u) else if (UOpt.u u) == 3 then minN kE2 (UOpt.nwHi u) else 0) else 0)
    ≤ (UOpt.mt0 u) + (UOpt.mtSlack u) := by
  by_cases hp0 : (EOpt.p o) = 0
  · simp only [hp0, beq_self_eq_true, ↓reduceIte]
    have h1 : (if (UOpt.u u) == 7 then minN nY5 (UOpt.nwHi u) else if (UOpt.u u) == 6 then minN kE0 (UOpt.nwHi u) else if (UOpt.u u) == 5 then minN kE1 (UOpt.nwHi u) else if (UOpt.u u) == 3 then minN kE2 (UOpt.nwHi u) else 0) ≤ (UOpt.nwHi u) := by
      split_ifs <;> simp [minN_eq]
    exact h1.trans (hmt hp0)
  · simp only [beq_false_of_ne hp0, Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _

private lemma add6_drop2 {a b c d e f k : Nat} (h : a + b + c + d + e + f ≤ k) : a + b + c + e ≤ k := by omega

private lemma blt_false_of_le {a b : Nat} (h : b ≤ a) : Nat.blt a b = false :=
  Bool.eq_false_iff.mpr fun hlt => by rw [Nat.blt_eq] at hlt; omega

private lemma checkC3Ex_extract {csz3 yHi mci totY c2B eAY eAY_u3 need kE2_tc nY5 yRem mT ex0 ex1 sumMtEff mc y5TriCap tdU3Yrem yRemBase : Nat}
    (h : checkC3Ex csz3 yHi mci totY c2B eAY eAY_u3 need kE2_tc nY5 yRem mT ex0 ex1 sumMtEff mc y5TriCap tdU3Yrem yRemBase = true) :
    ∃ c3Ex Rv,
      (if csz3 == 1 then 0 else 1) ≤ c3Ex ∧
      c3Ex ≤ (if csz3 == 1 then 0 else maxN 1 (minN 4 kE2_tc)) ∧
      Rv = minN (mT - 3 - ex0 - ex1 - c3Ex) (minN ((totY + sumMtEff) / 3) (4 * mc)) ∧
      4 ≤ Rv ∧
      ¬ ((Nat.blt (if eAY == c2 nY5 then minN Rv y5TriCap else y5TriCap) totY &&
          Nat.blt (c2 yRem) (minC2Bal Rv (totY - (if eAY == c2 nY5 then minN Rv y5TriCap else y5TriCap)))) = true) ∧
      yRemBase + (totY - (if eAY == c2 nY5 then minN Rv y5TriCap else y5TriCap)) + tdU3Yrem ≤ 11 * yRem ∧
      c2B + tblF4 yHi csz3 totY Rv + eAY + eAY_u3 +
        (if Nat.blt 0 c3Ex && Nat.blt 0 kE2_tc then minC2Bal c3Ex kE2_tc else 0) + need ≤ 15 := by
  unfold checkC3Ex at h
  obtain ⟨c3Ex, hlo, hhi, h⟩ := anyRange_eq_true h
  try dsimp only at h
  obtain ⟨hR4, h⟩ := if_neg_true h
  obtain ⟨hy5, h⟩ := if_neg_true h
  obtain ⟨hyRem, h⟩ := if_neg_true h
  exact ⟨c3Ex, _, hlo, hhi, rfl, le_of_not_blt hR4, hy5, le_of_not_blt hyRem, Nat.ble_eq.mp h⟩

private def mkSc (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : Fin 14 → Int := fun j =>
  match j.1 with
  | 0 => Int.ofNat v0 | 1 => Int.ofNat v1 | 2 => Int.ofNat v2 | 3 => Int.ofNat v3
  | 4 => Int.ofNat v4 | 5 => Int.ofNat v5 | 6 => Int.ofNat v6 | 7 => Int.ofNat v7
  | 8 => Int.ofNat v8 | 9 => Int.ofNat v9 | 10 => Int.ofNat v10 | 11 => Int.ofNat v11
  | 12 => Int.ofNat v12 | _ => Int.ofNat v13

private lemma mkSc_nonneg (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) (j : Fin 14) :
    0 ≤ mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 j := by
  unfold mkSc; rcases j with ⟨k, hk⟩
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Int.natCast_nonneg _

private lemma mkSc_0 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 ⟨0, by decide⟩ = Int.ofNat v0 := rfl
private lemma mkSc_1 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 ⟨1, by decide⟩ = Int.ofNat v1 := rfl
private lemma mkSc_2 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 ⟨2, by decide⟩ = Int.ofNat v2 := rfl
private lemma mkSc_3 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 ⟨3, by decide⟩ = Int.ofNat v3 := rfl
private lemma mkSc_4 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 ⟨4, by decide⟩ = Int.ofNat v4 := rfl
private lemma mkSc_5 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 ⟨5, by decide⟩ = Int.ofNat v5 := rfl
private lemma mkSc_6 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 ⟨6, by decide⟩ = Int.ofNat v6 := rfl
private lemma mkSc_7 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 ⟨7, by decide⟩ = Int.ofNat v7 := rfl
private lemma mkSc_8 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 ⟨8, by decide⟩ = Int.ofNat v8 := rfl
private lemma mkSc_9 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 ⟨9, by decide⟩ = Int.ofNat v9 := rfl
private lemma mkSc_10 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 ⟨10, by decide⟩ = Int.ofNat v10 := rfl
private lemma mkSc_11 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 ⟨11, by decide⟩ = Int.ofNat v11 := rfl
private lemma mkSc_12 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 ⟨12, by decide⟩ = Int.ofNat v12 := rfl
private lemma mkSc_13 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 ⟨13, by decide⟩ = Int.ofNat v13 := rfl
private lemma mkSc_n0 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 (0 : Fin 14) = Int.ofNat v0 := rfl
private lemma mkSc_n1 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 (1 : Fin 14) = Int.ofNat v1 := rfl
private lemma mkSc_n2 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 (2 : Fin 14) = Int.ofNat v2 := rfl
private lemma mkSc_n3 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 (3 : Fin 14) = Int.ofNat v3 := rfl
private lemma mkSc_n4 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 (4 : Fin 14) = Int.ofNat v4 := rfl
private lemma mkSc_n5 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 (5 : Fin 14) = Int.ofNat v5 := rfl
private lemma mkSc_n6 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 (6 : Fin 14) = Int.ofNat v6 := rfl
private lemma mkSc_n7 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 (7 : Fin 14) = Int.ofNat v7 := rfl
private lemma mkSc_n8 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 (8 : Fin 14) = Int.ofNat v8 := rfl
private lemma mkSc_n9 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 (9 : Fin 14) = Int.ofNat v9 := rfl
private lemma mkSc_n10 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 (10 : Fin 14) = Int.ofNat v10 := rfl
private lemma mkSc_n11 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 (11 : Fin 14) = Int.ofNat v11 := rfl
private lemma mkSc_n12 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 (12 : Fin 14) = Int.ofNat v12 := rfl
private lemma mkSc_n13 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : mkSc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 (13 : Fin 14) = Int.ofNat v13 := rfl

private lemma ptCoeff_eq_zero_124_133 (csz3 nY5 kE0 kE1 kE2 rid : Nat) (pt : NyPt)
    (h1 : 124 ≤ rid) (_h2 : rid ≤ 133) : ptCoeff csz3 nY5 kE0 kE1 kE2 rid pt = 0 := by
  unfold ptCoeff; simp only [Nat.ble_eq.mpr h1, Bool.or_true, ↓reduceIte]

private lemma scSum_eq_zero_124_133 (csz3 ex0 ex1 nY5 : Nat) (sc : Fin 14 → Int) (rid : Nat)
    (h1 : 124 ≤ rid) (_h2 : rid ≤ 133) : scSum csz3 ex0 ex1 nY5 sc rid = 0 := by
  have h0 (j : Nat) : scCoeff csz3 ex0 ex1 nY5 rid j = 0 := by
    unfold scCoeff; simp only [Nat.ble_eq.mpr h1, Bool.or_true, ↓reduceIte]
  unfold scSum; simp only [h0, Int.zero_mul, Int.add_zero]

private lemma ptCoeff_eq_zero_8_58 (csz3 nY5 kE0 kE1 kE2 rid : Nat) (pt : NyPt)
    (h1 : 8 ≤ rid) (h2 : rid ≤ 58) : ptCoeff csz3 nY5 kE0 kE1 kE2 rid pt = 0 := by
  unfold ptCoeff; simp only [Nat.ble_eq.mpr h1, Nat.ble_eq.mpr h2, Bool.and_self, Bool.true_or, ↓reduceIte]

private lemma scSum_eq_zero_8_58 (csz3 ex0 ex1 nY5 : Nat) (sc : Fin 14 → Int) (rid : Nat)
    (h1 : 8 ≤ rid) (h2 : rid ≤ 58) : scSum csz3 ex0 ex1 nY5 sc rid = 0 := by
  have h0 (j : Nat) : scCoeff csz3 ex0 ex1 nY5 rid j = 0 := by
    unfold scCoeff; simp only [Nat.ble_eq.mpr h1, Nat.ble_eq.mpr h2, Bool.and_self, Bool.true_or, ↓reduceIte]
  unfold scSum; simp only [h0, Int.zero_mul, Int.add_zero]


-- Strip hoisted Nat.ble guards cleanly ONCE for rows 0..7 and 59..115!
private lemma ble_range_false {a b r : Nat} (h : r < a ∨ b < r) : (Nat.ble a r && Nat.ble r b) = false := by
  cases h with
  | inl h1 => have : Nat.ble a r = false := Bool.eq_false_iff.mpr fun hm => by rw [Nat.ble_eq] at hm; omega
              rw [this]; rfl
  | inr h2 => have : Nat.ble r b = false := Bool.eq_false_iff.mpr fun hm => by rw [Nat.ble_eq] at hm; omega
              rw [this]; simp

private lemma ble_ge_false {a r : Nat} (h : r < a) : Nat.ble a r = false :=
  Bool.eq_false_iff.mpr fun hm => by rw [Nat.ble_eq] at hm; omega

private def wCoeffM (csz3 nY5 kE0 kE1 kE2 rid w : Nat) (o : NyWOpt) : Int :=
  let n0 := nY5 - (kE0 + kE1 + kE2)
  let needP := 5 - nY5
  match rid with
  | 0 => Int.ofNat o.p
  | 1 => -Int.ofNat o.p
  | 2 => Int.ofNat o.pd0
  | 3 => Int.ofNat o.ru
  | 4 => Int.ofNat o.f2
  | 5 => Int.ofNat o.f3
  | 6 => Int.ofNat o.f4
  | 7 => if csz3 == 1 then Int.ofNat (rNa34 w o) else 0
  | 61 => if w == 0 then Int.ofNat o.c0v else 0
  | 62 => if w == 1 then Int.ofNat o.c0v else 0
  | 63 => if w == 2 then Int.ofNat o.c0v else 0
  | 64 => if w == 3 then Int.ofNat o.c0v else 0
  | 65 => if w == 4 then Int.ofNat o.c0v else 0
  | 68 => if w == 0 then Int.ofNat o.c1v else 0
  | 69 => if w == 1 then Int.ofNat o.c1v else 0
  | 70 => if w == 2 then Int.ofNat o.c1v else 0
  | 71 => if w == 3 then Int.ofNat o.c1v else 0
  | 72 => if w == 4 then Int.ofNat o.c1v else 0
  | 75 => if w == 0 then Int.ofNat o.c2v else 0
  | 76 => if w == 1 then Int.ofNat o.c2v else 0
  | 77 => if w == 2 then Int.ofNat o.c2v else 0
  | 78 => if w == 3 then Int.ofNat o.c2v else 0
  | 79 => if w == 4 then Int.ofNat o.c2v else 0
  | 80 => if o.p == 0 then -Int.ofNat (ctOf nY5 kE0 kE1 kE2 o) else 0
  | 81 => if csz3 == 1 then (if Nat.blt w 3 && o.p == 0 then -Int.ofNat (ctOf nY5 kE0 kE1 kE2 o) else 0) + Int.ofNat (rNa34 w o) else 0
  | 82 => if Nat.blt 0 o.p then -Int.ofNat (cnOf n0 o) else 0
  | 83 => -Int.ofNat (cnOf n0 o)
  | 84 => if csz3 == 1 then (if Nat.blt 0 o.p || Nat.blt w 3 then -Int.ofNat (cnOf n0 o) else 0) + Int.ofNat (rNa34 w o) else 0
  | 87 => if Nat.blt 0 o.p then -Int.ofNat (ctOf nY5 kE0 kE1 kE2 o) else 0
  | 89 => if Nat.blt 0 needP && Nat.blt 0 o.p then -Int.ofNat (maxN nY5 o.p) else 0
  | 95 => Int.ofNat o.ru
  | 96 => if o.p == 0 then -Int.ofNat (minN (ctOf nY5 kE0 kE1 kE2 o) o.ch) else 0
  | 97 => if csz3 == 1 then (if Nat.blt w 3 && o.p == 0 then -Int.ofNat (minN (ctOf nY5 kE0 kE1 kE2 o) o.ch) else 0) + Int.ofNat (rNa34 w o) else 0
  | 98 => -Int.ofNat o.mtSlack
  | 102 => -Int.ofNat o.rm
  | 103 => if csz3 == 1 then -Int.ofNat o.w012u3 else 0
  | 104 => Int.ofNat o.p
  | 107 => Int.ofNat o.pdA - Int.ofNat o.p
  | 108 => Int.ofNat o.nw - Int.ofNat o.p
  | 110 => Int.ofNat o.pdA - Int.ofNat o.p
  | 111 => Int.ofNat o.ru
  | 113 => Int.ofNat o.p - Int.ofNat o.mt0
  | _ => 0

private lemma wCoeff_eq_M (forbE csz3 nY5 kE0 kE1 kE2 rid w : Nat) (o : NyWOpt)
    (h : rid ≤ 7 ∨ (59 ≤ rid ∧ rid ≤ 115)) :
    wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid w o = wCoeffM csz3 nY5 kE0 kE1 kE2 rid w o := by
  unfold wCoeff wCoeffM
  have h1 : (Nat.ble 14 rid && Nat.ble rid 38) = false := ble_range_false (by omega)
  have h2 : (Nat.ble 42 rid && Nat.ble rid 56) = false := ble_range_false (by omega)
  have h3 : (Nat.ble 124 rid && Nat.ble rid 133) = false := ble_range_false (by omega)
  rw [h1, h2, h3]; simp only [Bool.false_eq_true, ↓reduceIte]
  rcases h with h0 | h59
  · rcases (show rid = 0 ∨ rid = 1 ∨ rid = 2 ∨ rid = 3 ∨ rid = 4 ∨ rid = 5 ∨ rid = 6 ∨ rid = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · cases rid with
    | zero => omega
    | succ r =>
      have hne : ∀ k ∈ [8,9,10,11,12,13,39,40,41,57,58], r + 1 ≠ k := by intro k hk; simp at hk; omega
      by_cases h59' : r + 1 ≤ 79
      · rcases (show r + 1 = 59 ∨ r + 1 = 60 ∨ r + 1 = 61 ∨ r + 1 = 62 ∨ r + 1 = 63 ∨ r + 1 = 64 ∨ r + 1 = 65 ∨
            r + 1 = 66 ∨ r + 1 = 67 ∨ r + 1 = 68 ∨ r + 1 = 69 ∨ r + 1 = 70 ∨ r + 1 = 71 ∨ r + 1 = 72 ∨
            r + 1 = 73 ∨ r + 1 = 74 ∨ r + 1 = 75 ∨ r + 1 = 76 ∨ r + 1 = 77 ∨ r + 1 = 78 ∨ r + 1 = 79 by omega) with
          hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr <;>
          (rw [hr]; rfl)
      · by_cases h95' : r + 1 ≤ 95
        · rcases (show r + 1 = 80 ∨ r + 1 = 81 ∨ r + 1 = 82 ∨ r + 1 = 83 ∨ r + 1 = 84 ∨ r + 1 = 85 ∨ r + 1 = 86 ∨ r + 1 = 87 ∨
              r + 1 = 88 ∨ r + 1 = 89 ∨ r + 1 = 90 ∨ r + 1 = 91 ∨ r + 1 = 92 ∨ r + 1 = 93 ∨ r + 1 = 94 ∨ r + 1 = 95 by omega) with
            hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr <;>
            (rw [hr]; rfl)
        · rcases (show r + 1 = 96 ∨ r + 1 = 97 ∨ r + 1 = 98 ∨ r + 1 = 99 ∨ r + 1 = 100 ∨ r + 1 = 101 ∨ r + 1 = 102 ∨ r + 1 = 103 ∨
              r + 1 = 104 ∨ r + 1 = 105 ∨ r + 1 = 106 ∨ r + 1 = 107 ∨ r + 1 = 108 ∨ r + 1 = 109 ∨ r + 1 = 110 ∨ r + 1 = 111 ∨
              r + 1 = 112 ∨ r + 1 = 113 ∨ r + 1 = 114 ∨ r + 1 = 115 by omega) with
            hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr <;>
            (rw [hr]; rfl)

private def ptCoeffM (csz3 nY5 kE0 kE1 kE2 rid : Nat) (pt : NyPt) : Int :=
  let kE := kE0 + kE1 + kE2; let needP := 5 - nY5
  match rid with
  | 0 => -Int.ofNat pt.Pv
  | 1 => Int.ofNat pt.Pv
  | 89 => if Nat.blt 0 needP then Int.ofNat (needP * pt.kETc) else 0
  | 99 => if csz3 == 1 then Int.ofNat (kE0 + kE1 - pt.kETc) else Int.ofNat (kE - pt.kETc)
  | 104 => Int.ofNat (2 * pt.eAY)
  | 105 => Int.ofNat (3 * pt.base)
  | 106 => Int.ofNat pt.base
  | 108 => Int.ofNat pt.kE2Tc - Int.ofNat (2 * pt.eAY)
  | 112 => Int.ofNat (pt.Rv + pt.c3Ex)
  | 113 => Int.ofNat (3 * pt.Rv + 2 * pt.eAY)
  | 114 => Int.ofNat (pt.t4 + pt.eAY + pt.c2I3)
  | 115 => Int.ofNat pt.y5Def
  | _ => 0

private lemma ptCoeff_eq_M (csz3 nY5 kE0 kE1 kE2 rid : Nat) (pt : NyPt)
    (h : rid ≤ 7 ∨ (59 ≤ rid ∧ rid ≤ 115)) :
    ptCoeff csz3 nY5 kE0 kE1 kE2 rid pt = ptCoeffM csz3 nY5 kE0 kE1 kE2 rid pt := by
  unfold ptCoeff ptCoeffM
  have h1 : (Nat.ble 8 rid && Nat.ble rid 58) = false := ble_range_false (by omega)
  have h2 : Nat.ble 124 rid = false := ble_ge_false (by omega)
  rw [h1, h2]; simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rcases h with h0 | h59
  · rcases (show rid = 0 ∨ rid = 1 ∨ rid = 2 ∨ rid = 3 ∨ rid = 4 ∨ rid = 5 ∨ rid = 6 ∨ rid = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · by_cases h95' : rid ≤ 95
    · by_cases h89 : rid = 89
      · rw [h89]; rfl
      · rcases (show rid = 59 ∨ rid = 60 ∨ rid = 61 ∨ rid = 62 ∨ rid = 63 ∨ rid = 64 ∨ rid = 65 ∨
            rid = 66 ∨ rid = 67 ∨ rid = 68 ∨ rid = 69 ∨ rid = 70 ∨ rid = 71 ∨ rid = 72 ∨
            rid = 73 ∨ rid = 74 ∨ rid = 75 ∨ rid = 76 ∨ rid = 77 ∨ rid = 78 ∨ rid = 79 ∨
            rid = 80 ∨ rid = 81 ∨ rid = 82 ∨ rid = 83 ∨ rid = 84 ∨ rid = 85 ∨ rid = 86 ∨ rid = 87 ∨
            rid = 88 ∨ rid = 90 ∨ rid = 91 ∨ rid = 92 ∨ rid = 93 ∨ rid = 94 ∨ rid = 95 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rcases (show rid = 96 ∨ rid = 97 ∨ rid = 98 ∨ rid = 99 ∨ rid = 100 ∨ rid = 101 ∨ rid = 102 ∨ rid = 103 ∨
          rid = 104 ∨ rid = 105 ∨ rid = 106 ∨ rid = 107 ∨ rid = 108 ∨ rid = 109 ∨ rid = 110 ∨ rid = 111 ∨
          rid = 112 ∨ rid = 113 ∨ rid = 114 ∨ rid = 115 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private def rowRhsM (m1 m2 csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid : Nat) : Int :=
  let t1m := 3 - pop5 m1; let t2m := 3 - pop5 m2; let c2B := c2 t1m + c2 t2m
  let yRem := 6 - nY5; let kE := kE0 + kE1 + kE2; let n0 := nY5 - kE
  let needP := 5 - nY5; let tdU3Yrem := (t1m - kE0) + (t2m - kE1)
  match rid with
  | 2 => 55
  | 3 => Int.ofNat (60 - t1m - t2m)
  | 4 => Int.ofNat (69 - 2 * (t1m + t2m))
  | 5 => Int.ofNat (b1Lim csz3 c2B)
  | 6 => Int.ofNat (b2Lim csz3 c2B)
  | 7 => if csz3 == 1 then 6 else 0
  | 59 => -Int.ofNat t1m
  | 60 => Int.ofNat (kE0 + yRem)
  | 66 => -Int.ofNat t2m
  | 67 => Int.ofNat (kE1 + yRem)
  | 73 => -Int.ofNat kE2
  | 74 => Int.ofNat (kE2 + yRem)
  | 81 => if csz3 == 1 then 6 else 0
  | 82 => -Int.ofNat (4 * n0)
  | 83 => -Int.ofNat (4 * n0)
  | 84 => if csz3 == 1 then 6 - Int.ofNat (4 * n0) else 0
  | 85 => Int.ofNat (minN n0 2 * yRem)
  | 87 => -Int.ofNat (4 * nY5)
  | 89 => if Nat.blt 0 needP then -Int.ofNat (4 * nY5) else 0
  | 90 => Int.ofNat (minN nY5 3 * yRem)
  | 92 => -Int.ofNat (2 * kE)
  | 93 => -Int.ofNat (3 * kE)
  | 94 => Int.ofNat (kE + 3 * yRem)
  | 95 => 60
  | 97 => if csz3 == 1 then 6 else 0
  | 100 => if ex0 == 0 then Int.ofNat (t1m + 1) else 0
  | 101 => if ex1 == 0 then Int.ofNat (t2m + 1) else 0
  | 107 => 57
  | 108 => 12 - Int.ofNat t1m - Int.ofNat t2m
  | 109 => 13
  | 110 => 111
  | 111 => 87
  | 112 => -Int.ofNat (3 + ex0 + ex1)
  | 113 => 24
  | 114 => 15 - Int.ofNat c2B
  | 115 => Int.ofNat (6 * yRem + kE) - Int.ofNat tdU3Yrem
  | _ => 0

private lemma rowRhs_eq_M (m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid : Nat)
    (h : rid ≤ 7 ∨ (59 ≤ rid ∧ rid ≤ 115)) :
    rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid = rowRhsM m1 m2 csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid := by
  unfold rowRhs rowRhsM
  have h1 : (Nat.ble 14 rid && Nat.ble rid 38) = false := ble_range_false (by omega)
  have h2 : (Nat.ble 42 rid && Nat.ble rid 56) = false := ble_range_false (by omega)
  have h3 : (Nat.ble 124 rid && Nat.ble rid 133) = false := ble_range_false (by omega)
  rw [h1, h2, h3]; simp only [Bool.false_eq_true, ↓reduceIte]
  rcases h with h0 | h59
  · rcases (show rid = 0 ∨ rid = 1 ∨ rid = 2 ∨ rid = 3 ∨ rid = 4 ∨ rid = 5 ∨ rid = 6 ∨ rid = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · by_cases h79 : rid ≤ 79
    · rcases (show rid = 59 ∨ rid = 60 ∨ rid = 61 ∨ rid = 62 ∨ rid = 63 ∨ rid = 64 ∨ rid = 65 ∨
          rid = 66 ∨ rid = 67 ∨ rid = 68 ∨ rid = 69 ∨ rid = 70 ∨ rid = 71 ∨ rid = 72 ∨
          rid = 73 ∨ rid = 74 ∨ rid = 75 ∨ rid = 76 ∨ rid = 77 ∨ rid = 78 ∨ rid = 79 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · by_cases h95 : rid ≤ 95
      · rcases (show rid = 80 ∨ rid = 81 ∨ rid = 82 ∨ rid = 83 ∨ rid = 84 ∨ rid = 85 ∨ rid = 86 ∨ rid = 87 ∨
            rid = 88 ∨ rid = 89 ∨ rid = 90 ∨ rid = 91 ∨ rid = 92 ∨ rid = 93 ∨ rid = 94 ∨ rid = 95 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · rcases (show rid = 96 ∨ rid = 97 ∨ rid = 98 ∨ rid = 99 ∨ rid = 100 ∨ rid = 101 ∨ rid = 102 ∨ rid = 103 ∨
            rid = 104 ∨ rid = 105 ∨ rid = 106 ∨ rid = 107 ∨ rid = 108 ∨ rid = 109 ∨ rid = 110 ∨ rid = 111 ∨
            rid = 112 ∨ rid = 113 ∨ rid = 114 ∨ rid = 115 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private def scSumM (csz3 ex0 ex1 nY5 : Nat) (sc : Fin 14 → Int) (rid : Nat) : Int :=
  match rid with
  | 59 | 61 | 62 | 63 | 64 | 65 => -sc 5
  | 60 => sc 5
  | 66 | 68 | 69 | 70 | 71 | 72 => -sc 6
  | 67 => sc 6
  | 73 | 75 | 76 | 77 | 78 | 79 => -sc 7
  | 74 => sc 7
  | 80 => sc 0
  | 81 => if csz3 == 1 then sc 0 else 0
  | 82 => -sc 0 - sc 1
  | 83 => -sc 1
  | 84 => if csz3 == 1 then -sc 1 else 0
  | 85 => sc 1
  | 86 => sc 1 - sc 2
  | 87 => -sc 0 - sc 2
  | 88 => sc 2 - sc 3
  | 89 => if Nat.blt 0 (5 - nY5) then -sc 0 - sc 3 else 0
  | 90 => sc 3
  | 91 => -sc 4 + sc 5 + sc 6 + sc 7
  | 92 => 3 * sc 1 - 2 * sc 4
  | 93 => 2 * sc 2 - 3 * sc 4
  | 94 => sc 4
  | 95 => 2 * sc 0 + 2 * sc 3 + sc 4
  | 96 => sc 0 - sc 8
  | 97 => if csz3 == 1 then sc 0 - sc 8 else 0
  | 98 => sc 0 - sc 9
  | 99 => (if csz3 == 1 then sc 7 else 0) - sc 13
  | 100 => if ex0 == 0 then sc 5 + (if csz3 == 1 then sc 7 else 0) - sc 13 else 0
  | 101 => if ex1 == 0 then sc 6 + (if csz3 == 1 then sc 7 else 0) - sc 13 else 0
  | 102 => -2 * sc 12 + sc 13
  | 103 => if csz3 == 1 then sc 7 - 2 * sc 12 else 0
  | 104 => -sc 10 + sc 13
  | 105 => 5 * sc 2 - 3 * sc 10
  | 106 => 3 * sc 1 - sc 10
  | 107 => 2 * sc 0 + 2 * sc 3 + sc 8 + sc 10
  | 108 => sc 0 + 2 * sc 2 + sc 4
  | 109 => sc 11
  | 110 => 2 * sc 0 + 2 * sc 3 + sc 8 + sc 10 + 6 * sc 11
  | 111 => 2 * sc 0 + 2 * sc 3 + sc 4 + 3 * sc 11
  | 112 => -sc 11
  | 113 => sc 9
  | 114 => sc 3 + sc 12
  | 115 => sc 3 + sc 4
  | _ => 0

private def scCoeffM (csz3 ex0 ex1 nY5 : Nat) : Nat → Nat → Int
  | 59, j => if j == 5 then -1 else 0
  | 60, j => if j == 5 then 1 else 0
  | 61, j => if j == 5 then -1 else 0
  | 62, j => if j == 5 then -1 else 0
  | 63, j => if j == 5 then -1 else 0
  | 64, j => if j == 5 then -1 else 0
  | 65, j => if j == 5 then -1 else 0
  | 66, j => if j == 6 then -1 else 0
  | 67, j => if j == 6 then 1 else 0
  | 68, j => if j == 6 then -1 else 0
  | 69, j => if j == 6 then -1 else 0
  | 70, j => if j == 6 then -1 else 0
  | 71, j => if j == 6 then -1 else 0
  | 72, j => if j == 6 then -1 else 0
  | 73, j => if j == 7 then -1 else 0
  | 74, j => if j == 7 then 1 else 0
  | 75, j => if j == 7 then -1 else 0
  | 76, j => if j == 7 then -1 else 0
  | 77, j => if j == 7 then -1 else 0
  | 78, j => if j == 7 then -1 else 0
  | 79, j => if j == 7 then -1 else 0
  | 80, j => if j == 0 then 1 else 0
  | 81, j => if j == 0 then (if csz3 == 1 then 1 else 0) else 0
  | 82, j => if j == 0 || j == 1 then -1 else 0
  | 83, j => if j == 1 then -1 else 0
  | 84, j => if j == 1 then (if csz3 == 1 then -1 else 0) else 0
  | 85, j => if j == 1 then 1 else 0
  | 86, j => if j == 1 then 1 else if j == 2 then -1 else 0
  | 87, j => if j == 0 || j == 2 then -1 else 0
  | 88, j => if j == 2 then 1 else if j == 3 then -1 else 0
  | 89, j => if j == 0 || j == 3 then (if Nat.blt 0 (5 - nY5) then -1 else 0) else 0
  | 90, j => if j == 3 then 1 else 0
  | 91, j => if j == 5 || j == 6 || j == 7 then 1 else if j == 4 then -1 else 0
  | 92, j => if j == 1 then 3 else if j == 4 then -2 else 0
  | 93, j => if j == 2 then 2 else if j == 4 then -3 else 0
  | 94, j => if j == 4 then 1 else 0
  | 95, j => if j == 0 || j == 3 then 2 else if j == 4 then 1 else 0
  | 96, j => if j == 0 then 1 else if j == 8 then -1 else 0
  | 97, j => if j == 0 then (if csz3 == 1 then 1 else 0) else if j == 8 then (if csz3 == 1 then -1 else 0) else 0
  | 98, j => if j == 0 then 1 else if j == 9 then -1 else 0
  | 99, j => if j == 7 then (if csz3 == 1 then 1 else 0) else if j == 13 then -1 else 0
  | 100, j => if j == 5 then (if ex0 == 0 then 1 else 0) else if j == 7 then (if ex0 == 0 && csz3 == 1 then 1 else 0) else if j == 13 then (if ex0 == 0 then -1 else 0) else 0
  | 101, j => if j == 6 then (if ex1 == 0 then 1 else 0) else if j == 7 then (if ex1 == 0 && csz3 == 1 then 1 else 0) else if j == 13 then (if ex1 == 0 then -1 else 0) else 0
  | 102, j => if j == 13 then 1 else if j == 12 then -2 else 0
  | 103, j => if j == 7 then (if csz3 == 1 then 1 else 0) else if j == 12 then (if csz3 == 1 then -2 else 0) else 0
  | 104, j => if j == 13 then 1 else if j == 10 then -1 else 0
  | 105, j => if j == 2 then 5 else if j == 10 then -3 else 0
  | 106, j => if j == 1 then 3 else if j == 10 then -1 else 0
  | 107, j => if j == 0 || j == 3 then 2 else if j == 8 || j == 10 then 1 else 0
  | 108, j => if j == 0 || j == 4 then 1 else if j == 2 then 2 else 0
  | 109, j => if j == 11 then 1 else 0
  | 110, j => if j == 11 then 6 else if j == 0 || j == 3 then 2 else if j == 8 || j == 10 then 1 else 0
  | 111, j => if j == 11 then 3 else if j == 0 || j == 3 then 2 else if j == 4 then 1 else 0
  | 112, j => if j == 11 then -1 else 0
  | 113, j => if j == 9 then 1 else 0
  | 114, j => if j == 12 || j == 3 then 1 else 0
  | 115, j => if j == 3 || j == 4 then 1 else 0
  | _, _ => 0

private lemma scCoeff_eq_M (csz3 ex0 ex1 nY5 rid j : Nat)
    (h : rid ≤ 7 ∨ (59 ≤ rid ∧ rid ≤ 115)) :
    scCoeff csz3 ex0 ex1 nY5 rid j = scCoeffM csz3 ex0 ex1 nY5 rid j := by
  unfold scCoeff
  have h1 : (Nat.ble 8 rid && Nat.ble rid 58) = false := ble_range_false (by omega)
  have h2 : Nat.ble 124 rid = false := ble_ge_false (by omega)
  rw [h1, h2]; simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rcases h with h0 | h59
  · rcases (show rid = 0 ∨ rid = 1 ∨ rid = 2 ∨ rid = 3 ∨ rid = 4 ∨ rid = 5 ∨ rid = 6 ∨ rid = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · by_cases h79 : rid ≤ 79
    · rcases (show rid = 59 ∨ rid = 60 ∨ rid = 61 ∨ rid = 62 ∨ rid = 63 ∨ rid = 64 ∨ rid = 65 ∨
          rid = 66 ∨ rid = 67 ∨ rid = 68 ∨ rid = 69 ∨ rid = 70 ∨ rid = 71 ∨ rid = 72 ∨
          rid = 73 ∨ rid = 74 ∨ rid = 75 ∨ rid = 76 ∨ rid = 77 ∨ rid = 78 ∨ rid = 79 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · by_cases h95 : rid ≤ 95
      · rcases (show rid = 80 ∨ rid = 81 ∨ rid = 82 ∨ rid = 83 ∨ rid = 84 ∨ rid = 85 ∨ rid = 86 ∨ rid = 87 ∨
            rid = 88 ∨ rid = 89 ∨ rid = 90 ∨ rid = 91 ∨ rid = 92 ∨ rid = 93 ∨ rid = 94 ∨ rid = 95 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · rcases (show rid = 96 ∨ rid = 97 ∨ rid = 98 ∨ rid = 99 ∨ rid = 100 ∨ rid = 101 ∨ rid = 102 ∨ rid = 103 ∨
            rid = 104 ∨ rid = 105 ∨ rid = 106 ∨ rid = 107 ∨ rid = 108 ∨ rid = 109 ∨ rid = 110 ∨ rid = 111 ∨
            rid = 112 ∨ rid = 113 ∨ rid = 114 ∨ rid = 115 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma scSum_eq_M_lo (csz3 ex0 ex1 nY5 : Nat) (sc : Fin 14 → Int) (rid : Nat)
    (h : rid ≤ 7 ∨ (59 ≤ rid ∧ rid ≤ 79)) :
    scSum csz3 ex0 ex1 nY5 sc rid = scSumM csz3 ex0 ex1 nY5 sc rid := by
  rcases h with h0 | h59
  · rcases (show rid = 0 ∨ rid = 1 ∨ rid = 2 ∨ rid = 3 ∨ rid = 4 ∨ rid = 5 ∨ rid = 6 ∨ rid = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 0 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 1 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 2 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 3 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 4 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 5 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 6 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 7 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
  · rcases (show rid = 59 ∨ rid = 60 ∨ rid = 61 ∨ rid = 62 ∨ rid = 63 ∨ rid = 64 ∨ rid = 65 ∨
        rid = 66 ∨ rid = 67 ∨ rid = 68 ∨ rid = 69 ∨ rid = 70 ∨ rid = 71 ∨ rid = 72 ∨
        rid = 73 ∨ rid = 74 ∨ rid = 75 ∨ rid = 76 ∨ rid = 77 ∨ rid = 78 ∨ rid = 79 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 59 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + -1 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 60 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 1 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 61 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + -1 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 62 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + -1 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 63 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + -1 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 64 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + -1 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 65 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + -1 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 66 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + -1 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 67 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 1 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 68 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + -1 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 69 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + -1 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 70 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + -1 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 71 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + -1 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 72 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + -1 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 73 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + -1 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 74 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 1 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 75 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + -1 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 76 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + -1 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 77 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + -1 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 78 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + -1 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega
    · have hsc : scSum csz3 ex0 ex1 nY5 sc 79 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + -1 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
      rw [hsc]; simp only [scSumM]; omega

private lemma scSum_eq_M_mid (csz3 ex0 ex1 nY5 : Nat) (sc : Fin 14 → Int) (rid : Nat)
    (h1 : 80 ≤ rid) (h2 : rid ≤ 95) :
    scSum csz3 ex0 ex1 nY5 sc rid = scSumM csz3 ex0 ex1 nY5 sc rid := by
  rcases (show rid = 80 ∨ rid = 81 ∨ rid = 82 ∨ rid = 83 ∨ rid = 84 ∨ rid = 85 ∨ rid = 86 ∨ rid = 87 ∨
      rid = 88 ∨ rid = 89 ∨ rid = 90 ∨ rid = 91 ∨ rid = 92 ∨ rid = 93 ∨ rid = 94 ∨ rid = 95 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 80 = 1 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 81 = (if (csz3 == 1) = true then 1 else 0) * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; cases hc1 : (csz3 == 1) <;> (simp only [scSumM, hc1, Bool.false_eq_true, ↓reduceIte]; omega)
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 82 = -1 * sc 0 + -1 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 83 = 0 * sc 0 + -1 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 84 = 0 * sc 0 + (if (csz3 == 1) = true then -1 else 0) * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; cases hc1 : (csz3 == 1) <;> (simp only [scSumM, hc1, Bool.false_eq_true, ↓reduceIte]; omega)
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 85 = 0 * sc 0 + 1 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 86 = 0 * sc 0 + 1 * sc 1 + -1 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 87 = -1 * sc 0 + 0 * sc 1 + -1 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 88 = 0 * sc 0 + 0 * sc 1 + 1 * sc 2 + -1 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 89 = (if Nat.blt 0 (5 - nY5) = true then -1 else 0) * sc 0 + 0 * sc 1 + 0 * sc 2 + (if Nat.blt 0 (5 - nY5) = true then -1 else 0) * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; cases hnp : Nat.blt 0 (5 - nY5) <;> (simp only [scSumM, hnp, Bool.false_eq_true, ↓reduceIte]; omega)
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 90 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 1 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 91 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + -1 * sc 4 + 1 * sc 5 + 1 * sc 6 + 1 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 92 = 0 * sc 0 + 3 * sc 1 + 0 * sc 2 + 0 * sc 3 + -2 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 93 = 0 * sc 0 + 0 * sc 1 + 2 * sc 2 + 0 * sc 3 + -3 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 94 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 1 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 95 = 2 * sc 0 + 0 * sc 1 + 0 * sc 2 + 2 * sc 3 + 1 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega

private lemma scSum_eq_M_hi (csz3 ex0 ex1 nY5 : Nat) (sc : Fin 14 → Int) (rid : Nat)
    (h1 : 96 ≤ rid) (h2 : rid ≤ 115) :
    scSum csz3 ex0 ex1 nY5 sc rid = scSumM csz3 ex0 ex1 nY5 sc rid := by
  rcases (show rid = 96 ∨ rid = 97 ∨ rid = 98 ∨ rid = 99 ∨ rid = 100 ∨ rid = 101 ∨ rid = 102 ∨ rid = 103 ∨
      rid = 104 ∨ rid = 105 ∨ rid = 106 ∨ rid = 107 ∨ rid = 108 ∨ rid = 109 ∨ rid = 110 ∨ rid = 111 ∨
      rid = 112 ∨ rid = 113 ∨ rid = 114 ∨ rid = 115 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 96 = 1 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + -1 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 97 = (if (csz3 == 1) = true then 1 else 0) * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + (if (csz3 == 1) = true then -1 else 0) * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; cases hc1 : (csz3 == 1) <;> (simp only [scSumM, hc1, Bool.false_eq_true, ↓reduceIte]; omega)
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 98 = 1 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + -1 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 99 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + (if (csz3 == 1) = true then 1 else 0) * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + -1 * sc 13 := rfl
    rw [hsc]; cases hc1 : (csz3 == 1) <;> (simp only [scSumM, hc1, Bool.false_eq_true, ↓reduceIte]; omega)
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 100 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + (if (ex0 == 0) = true then 1 else 0) * sc 5 + 0 * sc 6 + (if (ex0 == 0 && csz3 == 1) = true then 1 else 0) * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + (if (ex0 == 0) = true then -1 else 0) * sc 13 := rfl
    rw [hsc]; cases hc1 : (csz3 == 1) <;> cases hx0 : (ex0 == 0) <;> (simp only [scSumM, hc1, hx0, Bool.false_eq_true, Bool.and_true, Bool.and_false, ↓reduceIte]; omega)
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 101 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + (if (ex1 == 0) = true then 1 else 0) * sc 6 + (if (ex1 == 0 && csz3 == 1) = true then 1 else 0) * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + (if (ex1 == 0) = true then -1 else 0) * sc 13 := rfl
    rw [hsc]; cases hc1 : (csz3 == 1) <;> cases hx1 : (ex1 == 0) <;> (simp only [scSumM, hc1, hx1, Bool.false_eq_true, Bool.and_true, Bool.and_false, ↓reduceIte]; omega)
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 102 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + -2 * sc 12 + 1 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 103 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + (if (csz3 == 1) = true then 1 else 0) * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + (if (csz3 == 1) = true then -2 else 0) * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; cases hc1 : (csz3 == 1) <;> (simp only [scSumM, hc1, Bool.false_eq_true, ↓reduceIte]; omega)
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 104 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + -1 * sc 10 + 0 * sc 11 + 0 * sc 12 + 1 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 105 = 0 * sc 0 + 0 * sc 1 + 5 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + -3 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 106 = 0 * sc 0 + 3 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + -1 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 107 = 2 * sc 0 + 0 * sc 1 + 0 * sc 2 + 2 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 1 * sc 8 + 0 * sc 9 + 1 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 108 = 1 * sc 0 + 0 * sc 1 + 2 * sc 2 + 0 * sc 3 + 1 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 109 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 1 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 110 = 2 * sc 0 + 0 * sc 1 + 0 * sc 2 + 2 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 1 * sc 8 + 0 * sc 9 + 1 * sc 10 + 6 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 111 = 2 * sc 0 + 0 * sc 1 + 0 * sc 2 + 2 * sc 3 + 1 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 3 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 112 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + -1 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 113 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 0 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 1 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 114 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 1 * sc 3 + 0 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 1 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega
  · have hsc : scSum csz3 ex0 ex1 nY5 sc 115 = 0 * sc 0 + 0 * sc 1 + 0 * sc 2 + 1 * sc 3 + 1 * sc 4 + 0 * sc 5 + 0 * sc 6 + 0 * sc 7 + 0 * sc 8 + 0 * sc 9 + 0 * sc 10 + 0 * sc 11 + 0 * sc 12 + 0 * sc 13 := rfl
    rw [hsc]; simp only [scSumM]; omega

private lemma scSum_eq_M (csz3 ex0 ex1 nY5 : Nat) (sc : Fin 14 → Int) (rid : Nat)
    (h : rid ≤ 7 ∨ (59 ≤ rid ∧ rid ≤ 115)) :
    scSum csz3 ex0 ex1 nY5 sc rid = scSumM csz3 ex0 ex1 nY5 sc rid := by
  by_cases h1 : rid ≤ 79
  · exact scSum_eq_M_lo csz3 ex0 ex1 nY5 sc rid (h.elim Or.inl fun ⟨a, _⟩ => Or.inr ⟨a, h1⟩)
  · by_cases h2 : rid ≤ 95
    · exact scSum_eq_M_mid csz3 ex0 ex1 nY5 sc rid (by omega) h2
    · exact scSum_eq_M_hi csz3 ex0 ex1 nY5 sc rid (by omega) (by omega)

private lemma maxN6_lb (a b c d e f : Nat) :
    let m := maxN (maxN (maxN (maxN (maxN a b) c) d) e) f
    a ≤ m ∧ b ≤ m ∧ c ≤ m ∧ d ≤ m ∧ e ≤ m ∧ f ≤ m := by
  dsimp only; simp only [maxN_eq]
  exact ⟨(Nat.le_max_left _ _).trans ((Nat.le_max_left _ _).trans ((Nat.le_max_left _ _).trans ((Nat.le_max_left _ _).trans (Nat.le_max_left _ _)))),
         (Nat.le_max_right _ _).trans ((Nat.le_max_left _ _).trans ((Nat.le_max_left _ _).trans ((Nat.le_max_left _ _).trans (Nat.le_max_left _ _)))),
         (Nat.le_max_right _ _).trans ((Nat.le_max_left _ _).trans ((Nat.le_max_left _ _).trans (Nat.le_max_left _ _))),
         (Nat.le_max_right _ _).trans ((Nat.le_max_left _ _).trans (Nat.le_max_left _ _)),
         (Nat.le_max_right _ _).trans (Nat.le_max_left _ _),
         Nat.le_max_right _ _⟩

private lemma maxN6_lb_r (a b c d e f : Nat) :
    let m := maxN (maxN (maxN (maxN (maxN b c) d) e) f) a
    a ≤ m ∧ b ≤ m ∧ c ≤ m ∧ d ≤ m ∧ e ≤ m ∧ f ≤ m := by
  dsimp only; simp only [maxN_eq]
  exact ⟨Nat.le_max_right _ _,
         (Nat.le_max_left _ _).trans ((Nat.le_max_left _ _).trans ((Nat.le_max_left _ _).trans ((Nat.le_max_left _ _).trans (Nat.le_max_left _ _)))),
         (Nat.le_max_right _ _).trans ((Nat.le_max_left _ _).trans ((Nat.le_max_left _ _).trans ((Nat.le_max_left _ _).trans (Nat.le_max_left _ _)))),
         (Nat.le_max_right _ _).trans ((Nat.le_max_left _ _).trans ((Nat.le_max_left _ _).trans (Nat.le_max_left _ _))),
         (Nat.le_max_right _ _).trans ((Nat.le_max_left _ _).trans (Nat.le_max_left _ _)),
         (Nat.le_max_right _ _).trans (Nat.le_max_left _ _)⟩

private lemma le_add_of_sub_le {a b c : Nat} (h : a - b ≤ c) : a ≤ c + b := by omega

private lemma maxN_le_add_of_sub_le {a b c : Nat} (h : a - b ≤ c) : maxN a c ≤ c + b := by
  rw [maxN_eq]; omega

private lemma ny2_u3Y_bounds {cov0 cov1 cov2' kE yRem needN0 need zNoZ0 ruA s0 : Nat}
    (h : ¬ ((Nat.blt (kE + 3 * yRem) (maxN (cov0 + cov1 + cov2') (kE + maxN (maxN (3 * ((needN0 + 1) / 2)) (2 * maxN ((needN0 + 1) / 2) ((need + 2) / 3))) (if needN0 == 0 && Nat.blt 0 need then minN 3 (2 * zNoZ0) else 0))) ||
      Nat.blt 100 (40 + ruA + 2 * s0 + maxN (cov0 + cov1 + cov2') (kE + maxN (maxN (3 * ((needN0 + 1) / 2)) (2 * maxN ((needN0 + 1) / 2) ((need + 2) / 3))) (if needN0 == 0 && Nat.blt 0 need then minN 3 (2 * zNoZ0) else 0)) + 2 * need)) = true)) :
    let u3Y := maxN (cov0 + cov1 + cov2') (kE + maxN (maxN (3 * ((needN0 + 1) / 2)) (2 * maxN ((needN0 + 1) / 2) ((need + 2) / 3))) (if needN0 == 0 && Nat.blt 0 need then minN 3 (2 * zNoZ0) else 0))
    cov0 + cov1 + cov2' ≤ u3Y ∧ 2 * kE + 3 * needN0 ≤ 2 * u3Y ∧ 3 * kE + 2 * need ≤ 3 * u3Y ∧ u3Y ≤ kE + 3 * yRem := by
  simp only [Bool.or_eq_true, Nat.blt_eq, not_or, not_lt] at h
  dsimp only; simp only [maxN_eq] at h ⊢; omega

private lemma ny2_sumAcY_bounds (Pv eAY exAcU3 base needN0 need : Nat) :
    let minZ0 := (needN0 + 1) / 2
    let minZ := maxN minZ0 ((need + 2) / 3)
    let sumAcY := maxN (Pv + 2 * eAY + exAcU3) (base + maxN (4 * minZ0 + needN0) (2 * minZ + need))
    Pv + 2 * eAY + exAcU3 ≤ sumAcY ∧ 3 * base + 5 * need ≤ 3 * sumAcY ∧ base + 3 * needN0 ≤ sumAcY := by
  dsimp only; simp only [maxN_eq]; omega

private lemma ny2_exAc_bounds (csz3 ex0 ex1 t1m t2m kE0 kE1 kE2 kETc cov0 cov1 cov2' : Nat) :
    let exAc0 := if csz3 == 1 then kE0 + kE1 - kETc + cov2' else kE0 + kE1 + kE2 - kETc
    let exAc1 := if ex0 == 0 then maxN exAc0 ((cov0 - (t1m + 1)) + (if csz3 == 1 then cov2' else 0)) else exAc0
    let exAcU3 := if ex1 == 0 then maxN exAc1 ((cov1 - (t2m + 1)) + (if csz3 == 1 then cov2' else 0)) else exAc1
    ((if csz3 == 1 then kE0 + kE1 - kETc + cov2' else kE0 + kE1 + kE2 - kETc) ≤ exAcU3) ∧
    (ex0 = 0 → (cov0 - (t1m + 1)) + (if csz3 == 1 then cov2' else 0) ≤ exAcU3) ∧
    (ex1 = 0 → (cov1 - (t2m + 1)) + (if csz3 == 1 then cov2' else 0) ≤ exAcU3) := by
  dsimp only; refine ⟨?_, ?_, ?_⟩
  · split_ifs <;> (try simp only [maxN_eq]) <;> omega
  · intro h; subst h; simp only [beq_self_eq_true, ↓reduceIte]; split_ifs <;> (try simp only [maxN_eq]) <;> omega
  · intro h; subst h; simp only [beq_self_eq_true, ↓reduceIte, maxN_eq]; omega

private lemma ny2_hneed_ok {kE base needN0 need zNoZ0 cov0 cov1 cov2' Pv eAY exAcU3 : Nat} :
    let minZ0 := (needN0 + 1) / 2
    let minZ := maxN minZ0 ((need + 2) / 3)
    let u3Y := maxN (cov0 + cov1 + cov2') (kE + maxN (maxN (3 * minZ0) (2 * minZ)) (if needN0 == 0 && Nat.blt 0 need then minN 3 (2 * zNoZ0) else 0))
    let sumAcY := maxN (Pv + 2 * eAY + exAcU3) (base + maxN (4 * minZ0 + needN0) (2 * minZ + need))
    (1 ≤ Int.ofNat needN0 → -Int.ofNat u3Y ≤ -Int.ofNat (kE + 3) ∧ Int.ofNat base + Int.ofNat needN0 - Int.ofNat sumAcY ≤ -4) ∧
    (1 ≤ Int.ofNat need → -Int.ofNat u3Y ≤ -Int.ofNat (kE + 2) ∧ Int.ofNat base + Int.ofNat need - Int.ofNat sumAcY ≤ -2) := by
  dsimp only; simp only [maxN_eq, Int.ofNat_eq_natCast]
  constructor
  · intro h
    have h1 : 1 ≤ needN0 := by omega
    have hu : kE + 3 ≤ max (cov0 + cov1 + cov2') (kE + max (max (3 * ((needN0 + 1) / 2)) (2 * max ((needN0 + 1) / 2) ((need + 2) / 3))) (if (needN0 == 0 && Nat.blt 0 need) = true then minN 3 (2 * zNoZ0) else 0)) := by omega
    have hs : base + needN0 + 4 ≤ max (Pv + 2 * eAY + exAcU3) (base + max (4 * ((needN0 + 1) / 2) + needN0) (2 * max ((needN0 + 1) / 2) ((need + 2) / 3) + need)) := by omega
    omega
  · intro h
    have h1 : 1 ≤ need := by omega
    have hu : kE + 2 ≤ max (cov0 + cov1 + cov2') (kE + max (max (3 * ((needN0 + 1) / 2)) (2 * max ((needN0 + 1) / 2) ((need + 2) / 3))) (if (needN0 == 0 && Nat.blt 0 need) = true then minN 3 (2 * zNoZ0) else 0)) := by omega
    have hs : base + need + 2 ≤ max (Pv + 2 * eAY + exAcU3) (base + max (4 * ((needN0 + 1) / 2) + needN0) (2 * max ((needN0 + 1) / 2) ((need + 2) / 3) + need)) := by omega
    omega

private lemma rNa34_0 (o : NyWOpt) : rNa34 0 o = 0 := rfl
private lemma rNa34_1 (o : NyWOpt) : rNa34 1 o = 0 := rfl
private lemma rNa34_2 (o : NyWOpt) : rNa34 2 o = 0 := rfl
private lemma rNa34_3 (o : NyWOpt) : rNa34 3 o = o.r + o.na := rfl
private lemma rNa34_4 (o : NyWOpt) : rNa34 4 o = o.r + o.na := rfl
private lemma ite_neg_natCast (b : Bool) (x : Nat) :
    (if b = true then -(x : Int) else 0) = -((if b = true then x else 0 : Nat) : Int) := by
  cases b <;> simp
private lemma blt_0_3 : Nat.blt 0 3 = true := rfl
private lemma blt_1_3 : Nat.blt 1 3 = true := rfl
private lemma blt_2_3 : Nat.blt 2 3 = true := rfl
private lemma blt_3_3 : Nat.blt 3 3 = false := rfl
private lemma blt_4_3 : Nat.blt 4 3 = false := rfl

private lemma ny2_rows_0_7_ok {m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid : Nat}
    {w0o w1o w2o w3o w4o : NyWOpt} {pt : NyPt} {sc : Fin 14 → Int}
    (hrid : rid ≤ 7)
    (hPv : w0o.p + w1o.p + w2o.p + w3o.p + w4o.p = pt.Pv)
    (hpd0 : w0o.pd0 + w1o.pd0 + w2o.pd0 + w3o.pd0 + w4o.pd0 ≤ 55)
    (hru : w0o.ru + w1o.ru + w2o.ru + w3o.ru + w4o.ru ≤ 60 - (3 - pop5 m1) - (3 - pop5 m2))
    (hf2 : w0o.f2 + w1o.f2 + w2o.f2 + w3o.f2 + w4o.f2 ≤ 69 - 2 * ((3 - pop5 m1) + (3 - pop5 m2)))
    (hf3 : w0o.f3 + w1o.f3 + w2o.f3 + w3o.f3 + w4o.f3 ≤ b1Lim csz3 (c2 (3 - pop5 m1) + c2 (3 - pop5 m2)))
    (hf4 : w0o.f4 + w1o.f4 + w2o.f4 + w3o.f4 + w4o.f4 ≤ b2Lim csz3 (c2 (3 - pop5 m1) + c2 (3 - pop5 m2)))
    (h34 : csz3 = 1 → w3o.r + w3o.na + (w4o.r + w4o.na) ≤ 6) :
    wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 0 w0o + wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 1 w1o +
      wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 2 w2o + wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 3 w3o +
      wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 4 w4o + ptCoeff csz3 nY5 kE0 kE1 kE2 rid pt +
      scSum csz3 ex0 ex1 nY5 sc rid ≤ rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid := by
  have hM : rid ≤ 7 ∨ (59 ≤ rid ∧ rid ≤ 115) := Or.inl hrid
  rw [wCoeff_eq_M _ _ _ _ _ _ _ _ _ hM, wCoeff_eq_M _ _ _ _ _ _ _ _ _ hM, wCoeff_eq_M _ _ _ _ _ _ _ _ _ hM,
      wCoeff_eq_M _ _ _ _ _ _ _ _ _ hM, wCoeff_eq_M _ _ _ _ _ _ _ _ _ hM,
      ptCoeff_eq_M _ _ _ _ _ _ _ hM, scSum_eq_M _ _ _ _ _ _ hM, rowRhs_eq_M _ _ _ _ _ _ _ _ _ _ _ hM]
  rcases (show rid = 0 ∨ rid = 1 ∨ rid = 2 ∨ rid = 3 ∨ rid = 4 ∨ rid = 5 ∨ rid = 6 ∨ rid = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, Int.ofNat_eq_natCast]; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, Int.ofNat_eq_natCast]; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, Int.ofNat_eq_natCast]; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, Int.ofNat_eq_natCast]; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, Int.ofNat_eq_natCast]; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, Int.ofNat_eq_natCast]; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, Int.ofNat_eq_natCast]; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, rNa34_0, rNa34_1, rNa34_2, rNa34_3, rNa34_4, Int.ofNat_eq_natCast]
    cases hc1 : (csz3 == 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]; clear * -; omega
    · simp only [↓reduceIte]; have := h34 (by simpa using hc1); clear * - this; omega

private lemma beq5_0_0 : ((0 : Nat) == 0) = true := rfl
private lemma beq5_0_1 : ((0 : Nat) == 1) = false := rfl
private lemma beq5_0_2 : ((0 : Nat) == 2) = false := rfl
private lemma beq5_0_3 : ((0 : Nat) == 3) = false := rfl
private lemma beq5_0_4 : ((0 : Nat) == 4) = false := rfl
private lemma beq5_1_0 : ((1 : Nat) == 0) = false := rfl
private lemma beq5_1_1 : ((1 : Nat) == 1) = true := rfl
private lemma beq5_1_2 : ((1 : Nat) == 2) = false := rfl
private lemma beq5_1_3 : ((1 : Nat) == 3) = false := rfl
private lemma beq5_1_4 : ((1 : Nat) == 4) = false := rfl
private lemma beq5_2_0 : ((2 : Nat) == 0) = false := rfl
private lemma beq5_2_1 : ((2 : Nat) == 1) = false := rfl
private lemma beq5_2_2 : ((2 : Nat) == 2) = true := rfl
private lemma beq5_2_3 : ((2 : Nat) == 3) = false := rfl
private lemma beq5_2_4 : ((2 : Nat) == 4) = false := rfl
private lemma beq5_3_0 : ((3 : Nat) == 0) = false := rfl
private lemma beq5_3_1 : ((3 : Nat) == 1) = false := rfl
private lemma beq5_3_2 : ((3 : Nat) == 2) = false := rfl
private lemma beq5_3_3 : ((3 : Nat) == 3) = true := rfl
private lemma beq5_3_4 : ((3 : Nat) == 4) = false := rfl
private lemma beq5_4_0 : ((4 : Nat) == 0) = false := rfl
private lemma beq5_4_1 : ((4 : Nat) == 1) = false := rfl
private lemma beq5_4_2 : ((4 : Nat) == 2) = false := rfl
private lemma beq5_4_3 : ((4 : Nat) == 3) = false := rfl
private lemma beq5_4_4 : ((4 : Nat) == 4) = true := rfl

set_option maxHeartbeats 400000 in
private lemma ny2_rows_59_79_ok {m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid : Nat}
    {w0o w1o w2o w3o w4o : NyWOpt} {pt : NyPt}
    {s0 needN0 need needK u3Y cov0 cov1 cov2' s0ExPd mtDec sumAcY mT eAYU3 exAcU3 : Nat}
    (hr1 : 59 ≤ rid) (hr2 : rid ≤ 79)
    (hcov0_lb : 3 - pop5 m1 ≤ cov0 ∧ w0o.c0v ≤ cov0 ∧ w1o.c0v ≤ cov0 ∧ w2o.c0v ≤ cov0 ∧ w3o.c0v ≤ cov0 ∧ w4o.c0v ≤ cov0)
    (hcov1_lb : 3 - pop5 m2 ≤ cov1 ∧ w0o.c1v ≤ cov1 ∧ w1o.c1v ≤ cov1 ∧ w2o.c1v ≤ cov1 ∧ w3o.c1v ≤ cov1 ∧ w4o.c1v ≤ cov1)
    (hcov2_lb : kE2 ≤ cov2' ∧ w0o.c2v ≤ cov2' ∧ w1o.c2v ≤ cov2' ∧ w2o.c2v ≤ cov2' ∧ w3o.c2v ≤ cov2' ∧ w4o.c2v ≤ cov2')
    (hcov0_ub : cov0 ≤ kE0 + (6 - nY5))
    (hcov1_ub : cov1 ≤ kE1 + (6 - nY5))
    (hcov2_ub : cov2' ≤ kE2 + (6 - nY5)) :
    wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 0 w0o + wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 1 w1o +
      wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 2 w2o + wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 3 w3o +
      wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 4 w4o + ptCoeff csz3 nY5 kE0 kE1 kE2 rid pt +
      scSum csz3 ex0 ex1 nY5 (mkSc s0 needN0 need needK u3Y cov0 cov1 cov2' s0ExPd mtDec sumAcY mT eAYU3 exAcU3) rid ≤
      rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid := by
  have hM : rid ≤ 7 ∨ (59 ≤ rid ∧ rid ≤ 115) := Or.inr ⟨hr1, by omega⟩
  rw [wCoeff_eq_M _ _ _ _ _ _ _ _ _ hM, wCoeff_eq_M _ _ _ _ _ _ _ _ _ hM, wCoeff_eq_M _ _ _ _ _ _ _ _ _ hM,
      wCoeff_eq_M _ _ _ _ _ _ _ _ _ hM, wCoeff_eq_M _ _ _ _ _ _ _ _ _ hM,
      ptCoeff_eq_M _ _ _ _ _ _ _ hM, scSum_eq_M _ _ _ _ _ _ hM, rowRhs_eq_M _ _ _ _ _ _ _ _ _ _ _ hM]
  rcases (show rid = 59 ∨ rid = 60 ∨ rid = 61 ∨ rid = 62 ∨ rid = 63 ∨ rid = 64 ∨ rid = 65 ∨
      rid = 66 ∨ rid = 67 ∨ rid = 68 ∨ rid = 69 ∨ rid = 70 ∨ rid = 71 ∨ rid = 72 ∨
      rid = 73 ∨ rid = 74 ∨ rid = 75 ∨ rid = 76 ∨ rid = 77 ∨ rid = 78 ∨ rid = 79 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [wCoeffM, beq5_0_0, beq5_0_1, beq5_0_2, beq5_0_3, beq5_0_4, beq5_1_0, beq5_1_1, beq5_1_2, beq5_1_3, beq5_1_4, beq5_2_0, beq5_2_1, beq5_2_2, beq5_2_3, beq5_2_4, beq5_3_0, beq5_3_1, beq5_3_2, beq5_3_3, beq5_3_4, beq5_4_0, beq5_4_1, beq5_4_2, beq5_4_3, beq5_4_4, ptCoeffM, scSumM, rowRhsM, Bool.false_eq_true, ↓reduceIte, mkSc_n5, mkSc_n6, mkSc_n7, Int.ofNat_eq_natCast]; omega)

set_option maxHeartbeats 400000 in
private lemma ny2_rows_80_95_ok {m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid : Nat}
    {w0o w1o w2o w3o w4o : NyWOpt} {pt : NyPt}
    {s0 needN0 need needK u3Y cov0 cov1 cov2' s0ExPd mtDec sumAcY mT eAYU3 exAcU3 : Nat}
    (hr1 : 80 ≤ rid) (hr2 : rid ≤ 95)
    (hs0_le : s0 ≤ (if w0o.p == 0 then ctOf nY5 kE0 kE1 kE2 w0o else 0) + (if w1o.p == 0 then ctOf nY5 kE0 kE1 kE2 w1o else 0) +
      (if w2o.p == 0 then ctOf nY5 kE0 kE1 kE2 w2o else 0) + (if w3o.p == 0 then ctOf nY5 kE0 kE1 kE2 w3o else 0) +
      (if w4o.p == 0 then ctOf nY5 kE0 kE1 kE2 w4o else 0))
    (hs0_34 : csz3 = 1 → s0 + (w3o.r + w3o.na + (w4o.r + w4o.na)) ≤ 6 +
      (if w0o.p == 0 then ctOf nY5 kE0 kE1 kE2 w0o else 0) + (if w1o.p == 0 then ctOf nY5 kE0 kE1 kE2 w1o else 0) +
      (if w2o.p == 0 then ctOf nY5 kE0 kE1 kE2 w2o else 0))
    (hneedN0_def : needN0 = 4 * (nY5 - (kE0 + kE1 + kE2)) -
      ((if Nat.blt 0 w0o.p then cnOf (nY5 - (kE0 + kE1 + kE2)) w0o else 0) + (if Nat.blt 0 w1o.p then cnOf (nY5 - (kE0 + kE1 + kE2)) w1o else 0) +
       (if Nat.blt 0 w2o.p then cnOf (nY5 - (kE0 + kE1 + kE2)) w2o else 0) + (if Nat.blt 0 w3o.p then cnOf (nY5 - (kE0 + kE1 + kE2)) w3o else 0) +
       (if Nat.blt 0 w4o.p then cnOf (nY5 - (kE0 + kE1 + kE2)) w4o else 0)) -
      minN s0 (((if w0o.p == 0 then cnOf (nY5 - (kE0 + kE1 + kE2)) w0o else 0) + (if w1o.p == 0 then cnOf (nY5 - (kE0 + kE1 + kE2)) w1o else 0) +
        (if w2o.p == 0 then cnOf (nY5 - (kE0 + kE1 + kE2)) w2o else 0)) +
        minN ((if w3o.p == 0 then cnOf (nY5 - (kE0 + kE1 + kE2)) w3o else 0) + (if w4o.p == 0 then cnOf (nY5 - (kE0 + kE1 + kE2)) w4o else 0))
          (if csz3 == 1 then 6 - (w3o.r + w3o.na + w4o.r + w4o.na) else 99)))
    (h34 : csz3 = 1 → w3o.r + w3o.na + (w4o.r + w4o.na) ≤ 6)
    (hneedN0_hi : needN0 ≤ minN (nY5 - (kE0 + kE1 + kE2)) 2 * (6 - nY5))
    (hneed_def : need = maxN needN0 (4 * nY5 - ((if Nat.blt 0 w0o.p then ctOf nY5 kE0 kE1 kE2 w0o else 0) +
      (if Nat.blt 0 w1o.p then ctOf nY5 kE0 kE1 kE2 w1o else 0) + (if Nat.blt 0 w2o.p then ctOf nY5 kE0 kE1 kE2 w2o else 0) +
      (if Nat.blt 0 w3o.p then ctOf nY5 kE0 kE1 kE2 w3o else 0) + (if Nat.blt 0 w4o.p then ctOf nY5 kE0 kE1 kE2 w4o else 0)) - s0))
    (hneedK_def : needK = maxN need (4 * nY5 -
      (if Nat.blt 0 (5 - nY5) then minN ((if Nat.blt 0 w0o.p then ctOf nY5 kE0 kE1 kE2 w0o else 0) +
        (if Nat.blt 0 w1o.p then ctOf nY5 kE0 kE1 kE2 w1o else 0) + (if Nat.blt 0 w2o.p then ctOf nY5 kE0 kE1 kE2 w2o else 0) +
        (if Nat.blt 0 w3o.p then ctOf nY5 kE0 kE1 kE2 w3o else 0) + (if Nat.blt 0 w4o.p then ctOf nY5 kE0 kE1 kE2 w4o else 0))
        ((b2n (Nat.blt 0 w0o.p) + b2n (Nat.blt 0 w1o.p) + b2n (Nat.blt 0 w2o.p) + b2n (Nat.blt 0 w3o.p) + b2n (Nat.blt 0 w4o.p)) * nY5 - (5 - nY5) * pt.kETc)
      else (if Nat.blt 0 w0o.p then ctOf nY5 kE0 kE1 kE2 w0o else 0) +
        (if Nat.blt 0 w1o.p then ctOf nY5 kE0 kE1 kE2 w1o else 0) + (if Nat.blt 0 w2o.p then ctOf nY5 kE0 kE1 kE2 w2o else 0) +
        (if Nat.blt 0 w3o.p then ctOf nY5 kE0 kE1 kE2 w3o else 0) + (if Nat.blt 0 w4o.p then ctOf nY5 kE0 kE1 kE2 w4o else 0)) - s0))
    (hneedK_hi : needK ≤ minN nY5 3 * (6 - nY5))
    (hkETc_needP : 0 < 5 - nY5 → pt.kETc * (5 - nY5) ≤ w0o.p + w1o.p + w2o.p + w3o.p + w4o.p)
    (hu3Y_b : cov0 + cov1 + cov2' ≤ u3Y ∧ 2 * (kE0 + kE1 + kE2) + 3 * needN0 ≤ 2 * u3Y ∧
      3 * (kE0 + kE1 + kE2) + 2 * need ≤ 3 * u3Y ∧ u3Y ≤ (kE0 + kE1 + kE2) + 3 * (6 - nY5))
    (hruTot : 40 + (w0o.ru + w1o.ru + w2o.ru + w3o.ru + w4o.ru) + 2 * s0 + u3Y + 2 * needK ≤ 100) :
    wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 0 w0o + wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 1 w1o +
      wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 2 w2o + wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 3 w3o +
      wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 4 w4o + ptCoeff csz3 nY5 kE0 kE1 kE2 rid pt +
      scSum csz3 ex0 ex1 nY5 (mkSc s0 needN0 need needK u3Y cov0 cov1 cov2' s0ExPd mtDec sumAcY mT eAYU3 exAcU3) rid ≤
      rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid := by
  have hM : rid ≤ 7 ∨ (59 ≤ rid ∧ rid ≤ 115) := Or.inr ⟨by omega, by omega⟩
  rw [wCoeff_eq_M _ _ _ _ _ _ _ _ _ hM, wCoeff_eq_M _ _ _ _ _ _ _ _ _ hM, wCoeff_eq_M _ _ _ _ _ _ _ _ _ hM,
      wCoeff_eq_M _ _ _ _ _ _ _ _ _ hM, wCoeff_eq_M _ _ _ _ _ _ _ _ _ hM,
      ptCoeff_eq_M _ _ _ _ _ _ _ hM, scSum_eq_M _ _ _ _ _ _ hM, rowRhs_eq_M _ _ _ _ _ _ _ _ _ _ _ hM]
  rcases (show rid = 80 ∨ rid = 81 ∨ rid = 82 ∨ rid = 83 ∨ rid = 84 ∨ rid = 85 ∨ rid = 86 ∨ rid = 87 ∨
      rid = 88 ∨ rid = 89 ∨ rid = 90 ∨ rid = 91 ∨ rid = 92 ∨ rid = 93 ∨ rid = 94 ∨ rid = 95 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n0, Int.ofNat_eq_natCast, ite_neg_natCast]; clear * - hs0_le; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, rNa34_0, rNa34_1, rNa34_2, rNa34_3, rNa34_4, blt_0_3, blt_1_3, blt_2_3, blt_3_3, blt_4_3, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, mkSc_n0, Int.ofNat_eq_natCast, ite_neg_natCast]
    cases hc1 : (csz3 == 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]; clear * -; omega
    · simp only [↓reduceIte]; have := hs0_34 (by simpa using hc1); clear * - this; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n0, mkSc_n1, Int.ofNat_eq_natCast, ite_neg_natCast]
    rw [minN_eq] at hneedN0_def; clear * - hneedN0_def; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n1, Int.ofNat_eq_natCast]
    rw [minN_eq, minN_eq] at hneedN0_def
    have hsplit (c p : Nat) : (if Nat.blt 0 p then c else 0) + (if p == 0 then c else 0) = c := by cases p <;> simp [Nat.blt_eq]
    have d0 := hsplit (cnOf (nY5 - (kE0 + kE1 + kE2)) w0o) w0o.p
    have d1 := hsplit (cnOf (nY5 - (kE0 + kE1 + kE2)) w1o) w1o.p
    have d2 := hsplit (cnOf (nY5 - (kE0 + kE1 + kE2)) w2o) w2o.p
    have d3 := hsplit (cnOf (nY5 - (kE0 + kE1 + kE2)) w3o) w3o.p
    have d4 := hsplit (cnOf (nY5 - (kE0 + kE1 + kE2)) w4o) w4o.p
    clear * - hneedN0_def d0 d1 d2 d3 d4; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, rNa34_0, rNa34_1, rNa34_2, rNa34_3, rNa34_4, blt_0_3, blt_1_3, blt_2_3, blt_3_3, blt_4_3, Bool.or_true, Bool.or_false, ↓reduceIte, mkSc_n1, Int.ofNat_eq_natCast, ite_neg_natCast]
    cases hc1 : (csz3 == 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]; clear * -; omega
    · simp only [↓reduceIte]
      have hc1' : csz3 = 1 := by simpa using hc1
      have h34' := h34 hc1'
      simp only [hc1', beq_self_eq_true, ↓reduceIte, minN_eq] at hneedN0_def
      have hsplit (c p : Nat) : (if Nat.blt 0 p then c else 0) + (if p == 0 then c else 0) = c := by cases p <;> simp [Nat.blt_eq]
      have d0 := hsplit (cnOf (nY5 - (kE0 + kE1 + kE2)) w0o) w0o.p
      have d1 := hsplit (cnOf (nY5 - (kE0 + kE1 + kE2)) w1o) w1o.p
      have d2 := hsplit (cnOf (nY5 - (kE0 + kE1 + kE2)) w2o) w2o.p
      clear * - hneedN0_def h34' d0 d1 d2; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n1, Int.ofNat_eq_natCast]; clear * - hneedN0_hi; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n1, mkSc_n2, Int.ofNat_eq_natCast]; rw [maxN_eq] at hneed_def; clear * - hneed_def; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n0, mkSc_n2, Int.ofNat_eq_natCast, ite_neg_natCast]; rw [maxN_eq] at hneed_def; clear * - hneed_def; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n2, mkSc_n3, Int.ofNat_eq_natCast]; rw [maxN_eq] at hneedK_def; clear * - hneedK_def; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n0, mkSc_n3, Int.ofNat_eq_natCast, ite_neg_natCast]
    by_cases hnp : 0 < 5 - nY5
    · have hblt : Nat.blt 0 (5 - nY5) = true := Nat.blt_eq.mpr hnp
      have hPge := hkETc_needP hnp
      simp only [hblt, Bool.true_and, ↓reduceIte, maxN_eq, minN_eq] at hneedK_def ⊢
      have hterm (p : Nat) : (if Nat.blt 0 p then max nY5 p else 0) ≥ p ∧ (if Nat.blt 0 p then max nY5 p else 0) ≥ b2n (Nat.blt 0 p) * nY5 := by
        cases p <;> simp [Nat.blt_eq, b2n]
      have t0 := hterm w0o.p; have t1 := hterm w1o.p; have t2 := hterm w2o.p; have t3 := hterm w3o.p; have t4 := hterm w4o.p
      have hmul : (b2n (Nat.blt 0 w0o.p) + b2n (Nat.blt 0 w1o.p) + b2n (Nat.blt 0 w2o.p) + b2n (Nat.blt 0 w3o.p) + b2n (Nat.blt 0 w4o.p)) * nY5 =
          b2n (Nat.blt 0 w0o.p) * nY5 + b2n (Nat.blt 0 w1o.p) * nY5 + b2n (Nat.blt 0 w2o.p) * nY5 + b2n (Nat.blt 0 w3o.p) * nY5 + b2n (Nat.blt 0 w4o.p) * nY5 := by ring
      have hmul2 : (5 - nY5) * pt.kETc = pt.kETc * (5 - nY5) := Nat.mul_comm _ _
      have hsum : (b2n (Nat.blt 0 w0o.p) + b2n (Nat.blt 0 w1o.p) + b2n (Nat.blt 0 w2o.p) + b2n (Nat.blt 0 w3o.p) + b2n (Nat.blt 0 w4o.p)) * nY5 - (5 - nY5) * pt.kETc ≤
          (if Nat.blt 0 w0o.p then max nY5 w0o.p else 0) + (if Nat.blt 0 w1o.p then max nY5 w1o.p else 0) +
          (if Nat.blt 0 w2o.p then max nY5 w2o.p else 0) + (if Nat.blt 0 w3o.p then max nY5 w3o.p else 0) +
          (if Nat.blt 0 w4o.p then max nY5 w4o.p else 0) - (5 - nY5) * pt.kETc := by
        clear * - t0 t1 t2 t3 t4 hmul; omega
      have hsum2 : (5 - nY5) * pt.kETc ≤ (if Nat.blt 0 w0o.p then max nY5 w0o.p else 0) + (if Nat.blt 0 w1o.p then max nY5 w1o.p else 0) +
          (if Nat.blt 0 w2o.p then max nY5 w2o.p else 0) + (if Nat.blt 0 w3o.p then max nY5 w3o.p else 0) +
          (if Nat.blt 0 w4o.p then max nY5 w4o.p else 0) := by
        clear * - t0 t1 t2 t3 t4 hPge hmul2; omega
      clear * - hneedK_def hsum hsum2; omega
    · have hblt : Nat.blt 0 (5 - nY5) = false := Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
      simp only [hblt, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; clear * -; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n3, Int.ofNat_eq_natCast]; clear * - hneedK_hi; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n4, mkSc_n5, mkSc_n6, mkSc_n7, Int.ofNat_eq_natCast]; clear * - hu3Y_b; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n1, mkSc_n4, Int.ofNat_eq_natCast]; clear * - hu3Y_b; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n2, mkSc_n4, Int.ofNat_eq_natCast]; clear * - hu3Y_b; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n4, Int.ofNat_eq_natCast]; clear * - hu3Y_b; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n0, mkSc_n3, mkSc_n4, Int.ofNat_eq_natCast]; clear * - hruTot; omega

set_option maxHeartbeats 600000 in
private lemma ny2_rows_96_115_ok {m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid : Nat}
    {w0o w1o w2o w3o w4o : NyWOpt} {pt : NyPt}
    {s0 needN0 need needK u3Y cov0 cov1 cov2' s0ExPd mtDec sumAcY mT eAYU3 exAcU3 : Nat}
    (hr1 : 96 ≤ rid) (hr2 : rid ≤ 115)
    (hPv : w0o.p + w1o.p + w2o.p + w3o.p + w4o.p = pt.Pv)
    (hs0ExPd : s0ExPd = s0 - (((if w0o.p == 0 then minN (ctOf nY5 kE0 kE1 kE2 w0o) w0o.ch else 0) +
      (if w1o.p == 0 then minN (ctOf nY5 kE0 kE1 kE2 w1o) w1o.ch else 0) +
      (if w2o.p == 0 then minN (ctOf nY5 kE0 kE1 kE2 w2o) w2o.ch else 0)) +
      minN ((if w3o.p == 0 then minN (ctOf nY5 kE0 kE1 kE2 w3o) w3o.ch else 0) +
        (if w4o.p == 0 then minN (ctOf nY5 kE0 kE1 kE2 w4o) w4o.ch else 0))
        (if csz3 == 1 then 6 - (w3o.r + w3o.na + w4o.r + w4o.na) else 99)))
    (h34 : csz3 = 1 → w3o.r + w3o.na + (w4o.r + w4o.na) ≤ 6)
    (hmtDec : mtDec = s0 - (w0o.mtSlack + w1o.mtSlack + w2o.mtSlack + w3o.mtSlack + w4o.mtSlack))
    (hexAc_0 : (if csz3 == 1 then kE0 + kE1 - pt.kETc + cov2' else kE0 + kE1 + kE2 - pt.kETc) ≤ exAcU3)
    (hexAc_1 : ex0 = 0 → (cov0 - (3 - pop5 m1 + 1)) + (if csz3 == 1 then cov2' else 0) ≤ exAcU3)
    (hexAc_2 : ex1 = 0 → (cov1 - (3 - pop5 m2 + 1)) + (if csz3 == 1 then cov2' else 0) ≤ exAcU3)
    (heAYU3_1 : (exAcU3 - (w0o.rm + w1o.rm + w2o.rm + w3o.rm + w4o.rm) + 1) / 2 ≤ eAYU3)
    (heAYU3_2 : csz3 = 1 → (cov2' - (w0o.w012u3 + w1o.w012u3 + w2o.w012u3 + w3o.w012u3 + w4o.w012u3) + 1) / 2 ≤ eAYU3)
    (hsumAcY_b : pt.Pv + 2 * pt.eAY + exAcU3 ≤ sumAcY ∧ 3 * pt.base + 5 * need ≤ 3 * sumAcY ∧ pt.base + 3 * needN0 ≤ sumAcY)
    (hsp : 15 + (w0o.pdA + w1o.pdA + w2o.pdA + w3o.pdA + w4o.pdA) + 2 * s0 + s0ExPd + 2 * needK + (sumAcY - pt.Pv) ≤ 72)
    (htot36 : (24 - pt.Pv - 2 * pt.eAY) + ((3 - pop5 m1) + (3 - pop5 m2)) + (w0o.nw + w1o.nw + w2o.nw + w3o.nw + w4o.nw) + s0 + u3Y + 2 * need + pt.kE2Tc ≤ 36)
    (hP2e_le24 : pt.Pv + 2 * pt.eAY ≤ 24)
    (hmT_le13 : mT ≤ 13)
    (hmT_sp : mT ≤ (126 - ((15 + (w0o.pdA + w1o.pdA + w2o.pdA + w3o.pdA + w4o.pdA) + 2 * s0 + s0ExPd + 2 * needK + (sumAcY - pt.Pv) + 1) / 2) * 2) / 6)
    (hmT_ru : mT ≤ (127 - (40 + (w0o.ru + w1o.ru + w2o.ru + w3o.ru + w4o.ru) + 2 * s0 + u3Y + 2 * needK)) / 3)
    (hruTot : 40 + (w0o.ru + w1o.ru + w2o.ru + w3o.ru + w4o.ru) + 2 * s0 + u3Y + 2 * needK ≤ 100)
    (hR_ge4 : 4 ≤ pt.Rv) (hR_le_mT : pt.Rv ≤ mT - 3 - ex0 - ex1 - pt.c3Ex)
    (hs0_le_mt : s0 ≤ (w0o.mt0 + w1o.mt0 + w2o.mt0 + w3o.mt0 + w4o.mt0) + (w0o.mtSlack + w1o.mtSlack + w2o.mtSlack + w3o.mtSlack + w4o.mtSlack))
    (hR_le_tot : pt.Rv ≤ ((24 - pt.Pv - 2 * pt.eAY) + ((w0o.mt0 + w1o.mt0 + w2o.mt0 + w3o.mt0 + w4o.mt0) - mtDec)) / 3)
    (hc2B_le15 : (c2 (3 - pop5 m1) + c2 (3 - pop5 m2)) + pt.t4 + pt.eAY + eAYU3 + pt.c2I3 + needK ≤ 15)
    (hyRem11 : ((6 - nY5) + needK) + (4 * (6 - nY5) + (u3Y - (kE0 + kE1 + kE2))) + pt.y5Def + ((3 - pop5 m1 - kE0) + (3 - pop5 m2 - kE1)) ≤ 11 * (6 - nY5))
    (hu3Y_ge : kE0 + kE1 + kE2 ≤ u3Y) :
    wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 0 w0o + wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 1 w1o +
      wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 2 w2o + wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 3 w3o +
      wCoeff forbE csz3 nY5 kE0 kE1 kE2 rid 4 w4o + ptCoeff csz3 nY5 kE0 kE1 kE2 rid pt +
      scSum csz3 ex0 ex1 nY5 (mkSc s0 needN0 need needK u3Y cov0 cov1 cov2' s0ExPd mtDec sumAcY mT eAYU3 exAcU3) rid ≤
      rowRhs m1 m2 forbE csz3 ex0 ex1 nY5 kE0 kE1 kE2 rid := by
  have hM : rid ≤ 7 ∨ (59 ≤ rid ∧ rid ≤ 115) := Or.inr ⟨by omega, hr2⟩
  rw [wCoeff_eq_M _ _ _ _ _ _ _ _ _ hM, wCoeff_eq_M _ _ _ _ _ _ _ _ _ hM, wCoeff_eq_M _ _ _ _ _ _ _ _ _ hM,
      wCoeff_eq_M _ _ _ _ _ _ _ _ _ hM, wCoeff_eq_M _ _ _ _ _ _ _ _ _ hM,
      ptCoeff_eq_M _ _ _ _ _ _ _ hM, scSum_eq_M _ _ _ _ _ _ hM, rowRhs_eq_M _ _ _ _ _ _ _ _ _ _ _ hM]
  rcases (show rid = 96 ∨ rid = 97 ∨ rid = 98 ∨ rid = 99 ∨ rid = 100 ∨ rid = 101 ∨ rid = 102 ∨ rid = 103 ∨
      rid = 104 ∨ rid = 105 ∨ rid = 106 ∨ rid = 107 ∨ rid = 108 ∨ rid = 109 ∨ rid = 110 ∨ rid = 111 ∨
      rid = 112 ∨ rid = 113 ∨ rid = 114 ∨ rid = 115 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n0, mkSc_n8, Int.ofNat_eq_natCast, ite_neg_natCast]; simp only [minN_eq] at hs0ExPd ⊢; clear * - hs0ExPd; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, rNa34_0, rNa34_1, rNa34_2, rNa34_3, rNa34_4, blt_0_3, blt_1_3, blt_2_3, blt_3_3, blt_4_3, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, mkSc_n0, mkSc_n8, Int.ofNat_eq_natCast, ite_neg_natCast]
    cases hc1 : (csz3 == 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]; clear * -; omega
    · simp only [↓reduceIte]
      have hc1' : csz3 = 1 := by simpa using hc1
      have h34' := h34 hc1'
      simp only [hc1', beq_self_eq_true, ↓reduceIte, minN_eq] at hs0ExPd ⊢
      clear * - hs0ExPd h34'; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n0, mkSc_n9, Int.ofNat_eq_natCast]; clear * - hmtDec; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n7, mkSc_n13, Int.ofNat_eq_natCast]; clear * - hexAc_0; split_ifs at hexAc_0 ⊢ <;> omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n5, mkSc_n7, mkSc_n13, Int.ofNat_eq_natCast]
    cases hx0 : (ex0 == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]; clear * -; omega
    · simp only [↓reduceIte]; have := hexAc_1 (by simpa using hx0); clear * - this; split_ifs at this ⊢ <;> omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n6, mkSc_n7, mkSc_n13, Int.ofNat_eq_natCast]
    cases hx1 : (ex1 == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]; clear * -; omega
    · simp only [↓reduceIte]; have := hexAc_2 (by simpa using hx1); clear * - this; split_ifs at this ⊢ <;> omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n12, mkSc_n13, Int.ofNat_eq_natCast]; clear * - heAYU3_1; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n7, mkSc_n12, Int.ofNat_eq_natCast, ite_neg_natCast]
    cases hc1 : (csz3 == 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]; clear * -; omega
    · simp only [↓reduceIte]; have := heAYU3_2 (by simpa using hc1); clear * - this; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n10, mkSc_n13, Int.ofNat_eq_natCast]; clear * - hPv hsumAcY_b; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n2, mkSc_n10, Int.ofNat_eq_natCast]; clear * - hsumAcY_b; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n1, mkSc_n10, Int.ofNat_eq_natCast]; clear * - hsumAcY_b; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n0, mkSc_n3, mkSc_n8, mkSc_n10, Int.ofNat_eq_natCast]; clear * - hPv hsumAcY_b hsp; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n0, mkSc_n2, mkSc_n4, Int.ofNat_eq_natCast]; clear * - hPv htot36 hP2e_le24; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n11, Int.ofNat_eq_natCast]; clear * - hmT_le13; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n0, mkSc_n3, mkSc_n8, mkSc_n10, mkSc_n11, Int.ofNat_eq_natCast]; clear * - hPv hsumAcY_b hsp hmT_sp; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n0, mkSc_n3, mkSc_n4, mkSc_n11, Int.ofNat_eq_natCast]; clear * - hmT_ru hruTot; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n11, Int.ofNat_eq_natCast]; clear * - hR_ge4 hR_le_mT; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n9, Int.ofNat_eq_natCast]; clear * - hPv hP2e_le24 hmtDec hs0_le_mt hR_le_tot; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n3, mkSc_n12, Int.ofNat_eq_natCast]; clear * - hc2B_le15; omega
  · simp only [wCoeffM, ptCoeffM, scSumM, rowRhsM, mkSc_n3, mkSc_n4, Int.ofNat_eq_natCast]; clear * - hyRem11 hu3Y_ge; omega

set_option maxHeartbeats 1200000 in
private lemma checkEw_false_of_slices {m1 m2 csz3 forbE ew : Nat}
    (_hcsz : csz3 = 1 ∨ csz3 = 2) (hforb : ∀ i < 9, bit forbE i = true → bit ew i = false)
    (hforb_eq : forbE = or9 (maskToForb9 m1) (maskToForb9 m2))
    (h00 : SliceOk m1 m2 csz3 0 0)
    (h01 : SliceOk m1 m2 csz3 0 1)
    (h10 : SliceOk m1 m2 csz3 1 0)
    (h11 : SliceOk m1 m2 csz3 1 1)
    (hew : checkEw m1 m2 csz3 ew = true) : False := by
  unfold checkEw at hew
  dsimp only at hew
  obtain ⟨_, hew⟩ := if_neg_true hew
  obtain ⟨_, hew⟩ := if_neg_true hew
  obtain ⟨o0, ho0, hew⟩ := List.any_eq_true.mp hew
  obtain ⟨_, hew⟩ := if_neg_true hew
  obtain ⟨o1, ho1, hew⟩ := List.any_eq_true.mp hew
  obtain ⟨_, hew⟩ := if_neg_true hew
  obtain ⟨_, hew⟩ := if_neg_true hew
  obtain ⟨o2, ho2, hew⟩ := List.any_eq_true.mp hew
  obtain ⟨_, hew⟩ := if_neg_true hew
  obtain ⟨_, hew⟩ := if_neg_true hew
  obtain ⟨o3, ho3, hew⟩ := List.any_eq_true.mp hew
  obtain ⟨_, hew⟩ := if_neg_true hew
  obtain ⟨_, hew⟩ := if_neg_true hew
  obtain ⟨o4, ho4, hew⟩ := List.any_eq_true.mp hew
  obtain ⟨_, hew⟩ := if_neg_true hew
  obtain ⟨_, hew⟩ := if_neg_true hew
  -- Unpack checkELeaf
  unfold checkELeaf at hew
  dsimp only at hew
  obtain ⟨hP16, hew⟩ := if_neg_true hew
  obtain ⟨_, hew⟩ := if_neg_true hew
  obtain ⟨_, hew⟩ := if_neg_true hew
  obtain ⟨_, hew⟩ := if_neg_true hew
  obtain ⟨u0, hu0f, hew⟩ := List.any_eq_true.mp hew
  obtain ⟨_, hew⟩ := if_neg_true hew
  obtain ⟨u1, hu1f, hew⟩ := List.any_eq_true.mp hew
  obtain ⟨huOk0, hew⟩ := if_neg_true hew
  obtain ⟨_, hew⟩ := if_neg_true hew
  obtain ⟨u2, hu2f, hew⟩ := List.any_eq_true.mp hew
  obtain ⟨huOk14, hew⟩ := if_neg_true hew
  obtain ⟨_, hew⟩ := if_neg_true hew
  obtain ⟨u3, hu3f, hew⟩ := List.any_eq_true.mp hew
  obtain ⟨huOk257, hew⟩ := if_neg_true hew
  obtain ⟨_, hew⟩ := if_neg_true hew
  obtain ⟨u4, hu4f, hew⟩ := List.any_eq_true.mp hew
  obtain ⟨huOk368, hew⟩ := if_neg_true hew
  obtain ⟨hfLim, hew⟩ := if_neg_true hew
  have hu0 : u0 ∈ (EOpt.us o0) := (List.mem_filter.mp hu0f).1
  have hu1 : u1 ∈ (EOpt.us o1) := (List.mem_filter.mp hu1f).1
  have hu2 : u2 ∈ (EOpt.us o2) := (List.mem_filter.mp hu2f).1
  have hu3 : u3 ∈ (EOpt.us o3) := (List.mem_filter.mp hu3f).1
  have hu4 : u4 ∈ (EOpt.us o4) := (List.mem_filter.mp hu4f).1
  have hp0 := buildEOpts_props ho0 hu0
  have hp1 := buildEOpts_props ho1 hu1
  have hp2 := buildEOpts_props ho2 hu2
  have hp3 := buildEOpts_props ho3 hu3
  have hp4 := buildEOpts_props ho4 hu4
  have hP_le16 : (EOpt.p o0) + (EOpt.p o1) + (EOpt.p o2) + (EOpt.p o3) + (EOpt.p o4) ≤ 16 := by simp [Nat.blt_eq] at hP16; omega
  have hf2_le : (UOpt.f2 u0) + (UOpt.f2 u1) + (UOpt.f2 u2) + (UOpt.f2 u3) + (UOpt.f2 u4) ≤ 69 - 2 * ((3 - pop5 m1) + (3 - pop5 m2)) := by
    simp only [Bool.or_eq_true, Nat.blt_eq, not_or, not_lt] at hfLim; omega
  have hf3_le : (UOpt.f3 u0) + (UOpt.f3 u1) + (UOpt.f3 u2) + (UOpt.f3 u3) + (UOpt.f3 u4) ≤ b1Lim csz3 (c2 (3 - pop5 m1) + c2 (3 - pop5 m2)) := by
    simp only [Bool.or_eq_true, Nat.blt_eq, not_or, not_lt] at hfLim; omega
  have hf4_le : (UOpt.f4 u0) + (UOpt.f4 u1) + (UOpt.f4 u2) + (UOpt.f4 u3) + (UOpt.f4 u4) ≤ b2Lim csz3 (c2 (3 - pop5 m1) + c2 (3 - pop5 m2)) := by
    simp only [Bool.or_eq_true, Nat.blt_eq, not_or, not_lt] at hfLim; omega
  -- Extract checkULeaf
  obtain ⟨hru100, ex0, ex1, hex0, hex1, hma0, hma1, hma2, hma3, hma4, h34_6, hny5⟩ := checkULeaf_extract hew
  obtain ⟨w0o, hmk0, hw0_p⟩ := mkWOpt_eq_some (csz3 := csz3) (w := 0) (dw := degW ew 0) (ex0 := ex0) (ex1 := ex1) hma0
  obtain ⟨w1o, hmk1, hw1_p⟩ := mkWOpt_eq_some (csz3 := csz3) (w := 1) (dw := degW ew 1) (ex0 := ex0) (ex1 := ex1) hma1
  obtain ⟨w2o, hmk2, hw2_p⟩ := mkWOpt_eq_some (csz3 := csz3) (w := 2) (dw := degW ew 2) (ex0 := ex0) (ex1 := ex1) hma2
  obtain ⟨w3o, hmk3, hw3_p⟩ := mkWOpt_eq_some (csz3 := csz3) (w := 3) (dw := degW ew 3) (ex0 := ex0) (ex1 := ex1) hma3
  obtain ⟨w4o, hmk4, hw4_p⟩ := mkWOpt_eq_some (csz3 := csz3) (w := 4) (dw := degW ew 4) (ex0 := ex0) (ex1 := ex1) hma4
  have hmem0 : w0o ∈ buildWOptsFast m1 m2 csz3 0 forbE ex0 ex1 := mem_buildWOptsFast (degW_le_degMax hforb 0 (by decide)) ho0 hu0 hmk0
  have hmem1 : w1o ∈ buildWOptsFast m1 m2 csz3 1 forbE ex0 ex1 := mem_buildWOptsFast (degW_le_degMax hforb 1 (by decide)) ho1 hu1 hmk1
  have hmem2 : w2o ∈ buildWOptsFast m1 m2 csz3 2 forbE ex0 ex1 := mem_buildWOptsFast (degW_le_degMax hforb 2 (by decide)) ho2 hu2 hmk2
  have hmem3 : w3o ∈ buildWOptsFast m1 m2 csz3 3 forbE ex0 ex1 := mem_buildWOptsFast (degW_le_degMax hforb 3 (by decide)) ho3 hu3 hmk3
  have hmem4 : w4o ∈ buildWOptsFast m1 m2 csz3 4 forbE ex0 ex1 := mem_buildWOptsFast (degW_le_degMax hforb 4 (by decide)) ho4 hu4 hmk4
  -- Edge uOk facts for ny2_ew_rows_ok
  have huOk_edge : ∀ (ei a b : Nat) (oa ob : NyWOpt),
      ((ei = 0 ∧ oa = w0o ∧ ob = w1o) ∨ (ei = 1 ∧ oa = w0o ∧ ob = w2o) ∨ (ei = 2 ∧ oa = w0o ∧ ob = w3o) ∨
       (ei = 3 ∧ oa = w0o ∧ ob = w4o) ∨ (ei = 4 ∧ oa = w1o ∧ ob = w2o) ∨ (ei = 5 ∧ oa = w1o ∧ ob = w3o) ∨
       (ei = 6 ∧ oa = w1o ∧ ob = w4o) ∨ (ei = 7 ∧ oa = w2o ∧ ob = w3o) ∨ (ei = 8 ∧ oa = w2o ∧ ob = w4o)) →
      bit ew ei = true → or3 oa.u ob.u = 7 ∧ 7 ≤ oa.uh + ob.uh ∧ 14 ≤ oa.pt + ob.pt := by
    intro ei a b oa ob hcase hei
    have hparse (ua ub : UOpt) (hok : (!bit ew ei || (or3 (UOpt.u ua) (UOpt.u ub) == 7 && Nat.ble (7 + pop3 (and3 (UOpt.u ua) (UOpt.u ub))) ((UOpt.uh ua) + (UOpt.uh ub)) && Nat.ble 14 ((UOpt.pt ua) + (UOpt.pt ub)))) = true) :
        or3 (UOpt.u ua) (UOpt.u ub) = 7 ∧ 7 ≤ (UOpt.uh ua) + (UOpt.uh ub) ∧ 14 ≤ (UOpt.pt ua) + (UOpt.pt ub) := by
      simp only [hei, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hok
      exact ⟨hok.1.1, by omega, hok.2⟩
    have hnb {x : Bool} (hx : ¬ ((!x) = true)) : x = true := by clear * - hx; cases x <;> simp_all
    have hnor2 {x y : Bool} (h : ¬ ((!x || !y) = true)) : x = true ∧ y = true := by clear * - h; cases x <;> cases y <;> simp_all
    have hnor3 {x y z : Bool} (h : ¬ ((!x || !y || !z) = true)) : x = true ∧ y = true ∧ z = true := by clear * - h; cases x <;> cases y <;> cases z <;> simp_all
    have h0' := hnb huOk0
    have ⟨h1', h4'⟩ := hnor2 huOk14
    have ⟨h2', h5', h7'⟩ := hnor3 huOk257
    have ⟨h3', h6', h8'⟩ := hnor3 huOk368
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [hw0_p.2.2.2.2.1, hw1_p.2.2.2.2.1, hw0_p.2.2.2.2.2.2.1, hw1_p.2.2.2.2.2.2.1, hw0_p.2.2.2.2.2.2.2.1, hw1_p.2.2.2.2.2.2.2.1]; exact hparse u0 u1 h0'
    · rw [hw0_p.2.2.2.2.1, hw2_p.2.2.2.2.1, hw0_p.2.2.2.2.2.2.1, hw2_p.2.2.2.2.2.2.1, hw0_p.2.2.2.2.2.2.2.1, hw2_p.2.2.2.2.2.2.2.1]; exact hparse u0 u2 h1'
    · rw [hw0_p.2.2.2.2.1, hw3_p.2.2.2.2.1, hw0_p.2.2.2.2.2.2.1, hw3_p.2.2.2.2.2.2.1, hw0_p.2.2.2.2.2.2.2.1, hw3_p.2.2.2.2.2.2.2.1]; exact hparse u0 u3 h2'
    · rw [hw0_p.2.2.2.2.1, hw4_p.2.2.2.2.1, hw0_p.2.2.2.2.2.2.1, hw4_p.2.2.2.2.2.2.1, hw0_p.2.2.2.2.2.2.2.1, hw4_p.2.2.2.2.2.2.2.1]; exact hparse u0 u4 h3'
    · rw [hw1_p.2.2.2.2.1, hw2_p.2.2.2.2.1, hw1_p.2.2.2.2.2.2.1, hw2_p.2.2.2.2.2.2.1, hw1_p.2.2.2.2.2.2.2.1, hw2_p.2.2.2.2.2.2.2.1]; exact hparse u1 u2 h4'
    · rw [hw1_p.2.2.2.2.1, hw3_p.2.2.2.2.1, hw1_p.2.2.2.2.2.2.1, hw3_p.2.2.2.2.2.2.1, hw1_p.2.2.2.2.2.2.2.1, hw3_p.2.2.2.2.2.2.2.1]; exact hparse u1 u3 h5'
    · rw [hw1_p.2.2.2.2.1, hw4_p.2.2.2.2.1, hw1_p.2.2.2.2.2.2.1, hw4_p.2.2.2.2.2.2.1, hw1_p.2.2.2.2.2.2.2.1, hw4_p.2.2.2.2.2.2.2.1]; exact hparse u1 u4 h6'
    · rw [hw2_p.2.2.2.2.1, hw3_p.2.2.2.2.1, hw2_p.2.2.2.2.2.2.1, hw3_p.2.2.2.2.2.2.1, hw2_p.2.2.2.2.2.2.2.1, hw3_p.2.2.2.2.2.2.2.1]; exact hparse u2 u3 h7'
    · rw [hw2_p.2.2.2.2.1, hw4_p.2.2.2.2.1, hw2_p.2.2.2.2.2.2.1, hw4_p.2.2.2.2.2.2.1, hw2_p.2.2.2.2.2.2.2.1, hw4_p.2.2.2.2.2.2.2.1]; exact hparse u2 u4 h8'
  -- Pre-unfold aliases matching checkNy5Leaf parameters!
  let t1m := 3 - pop5 m1; let t2m := 3 - pop5 m2; let c2B := c2 t1m + c2 t2m
  let Pv := (EOpt.p o0) + (EOpt.p o1) + (EOpt.p o2) + (EOpt.p o3) + (EOpt.p o4)
  let sumMt := (UOpt.mt0 u0) + (UOpt.mt0 u1) + (UOpt.mt0 u2) + (UOpt.mt0 u3) + (UOpt.mt0 u4)
  let sumMtSlack := (UOpt.mtSlack u0) + (UOpt.mtSlack u1) + (UOpt.mtSlack u2) + (UOpt.mtSlack u3) + (UOpt.mtSlack u4)
  let ruA := (UOpt.ru u0) + (UOpt.ru u1) + (UOpt.ru u2) + (UOpt.ru u3) + (UOpt.ru u4)
  let cov0 := maxN (maxN (maxN (maxN (maxN t1m w0o.c0v) w1o.c0v) w2o.c0v) w3o.c0v) w4o.c0v
  let cov1 := maxN (maxN (maxN (maxN (maxN t2m w0o.c1v) w1o.c1v) w2o.c1v) w3o.c1v) w4o.c1v
  let cov2 := maxN (maxN (maxN (maxN w0o.c2v w1o.c2v) w2o.c2v) w3o.c2v) w4o.c2v
  let s034Cap := if csz3 == 1 then 6 - ((EOpt.r o3) + w3o.na + (EOpt.r o4) + w4o.na) else 99
  let wAvailU3 := w0o.rm + w1o.rm + w2o.rm + w3o.rm + w4o.rm
  let w012U3Cap := w0o.w012u3 + w1o.w012u3 + w2o.w012u3
  let pdA := w0o.pdA + w1o.pdA + w2o.pdA + w3o.pdA + w4o.pdA
  have hna0_eq := hw0_p.2.2.2.2.2.1; have hna1_eq := hw1_p.2.2.2.2.2.1; have hna2_eq := hw2_p.2.2.2.2.2.1
  have hna3_eq := hw3_p.2.2.2.2.2.1; have hna4_eq := hw4_p.2.2.2.2.2.1
  have hch0_eq := hw0_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hch1_eq := hw1_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hch2_eq := hw2_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hch3_eq := hw3_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hch4_eq := hw4_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcov0_eq : cov0 = maxN (maxN (maxN (maxN (maxN (3 - pop5 m1) (if !bit (UOpt.u u0) 0 then (if Nat.blt 0 (EOpt.p o0) then (EOpt.nw o0) + (if (EOpt.r o0) == 5 then (EOpt.p o0) else 0) else 0) else 0)) (if !bit (UOpt.u u1) 0 then (if Nat.blt 0 (EOpt.p o1) then (EOpt.nw o1) + (if (EOpt.r o1) == 5 then (EOpt.p o1) else 0) else 0) else 0)) (if !bit (UOpt.u u2) 0 then (if Nat.blt 0 (EOpt.p o2) then (EOpt.nw o2) + (if (EOpt.r o2) == 5 then (EOpt.p o2) else 0) else 0) else 0)) (if !bit (UOpt.u u3) 0 then (if Nat.blt 0 (EOpt.p o3) then (EOpt.nw o3) + (if (EOpt.r o3) == 5 then (EOpt.p o3) else 0) else 0) else 0)) (if !bit (UOpt.u u4) 0 then (if Nat.blt 0 (EOpt.p o4) then (EOpt.nw o4) + (if (EOpt.r o4) == 5 then (EOpt.p o4) else 0) else 0) else 0) := by
    dsimp only [cov0, t1m]; rw [hw0_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw1_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw2_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw3_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw4_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hcov1_eq : cov1 = maxN (maxN (maxN (maxN (maxN (3 - pop5 m2) (if !bit (UOpt.u u0) 1 then (if Nat.blt 0 (EOpt.p o0) then (EOpt.nw o0) + (if (EOpt.r o0) == 5 then (EOpt.p o0) else 0) else 0) else 0)) (if !bit (UOpt.u u1) 1 then (if Nat.blt 0 (EOpt.p o1) then (EOpt.nw o1) + (if (EOpt.r o1) == 5 then (EOpt.p o1) else 0) else 0) else 0)) (if !bit (UOpt.u u2) 1 then (if Nat.blt 0 (EOpt.p o2) then (EOpt.nw o2) + (if (EOpt.r o2) == 5 then (EOpt.p o2) else 0) else 0) else 0)) (if !bit (UOpt.u u3) 1 then (if Nat.blt 0 (EOpt.p o3) then (EOpt.nw o3) + (if (EOpt.r o3) == 5 then (EOpt.p o3) else 0) else 0) else 0)) (if !bit (UOpt.u u4) 1 then (if Nat.blt 0 (EOpt.p o4) then (EOpt.nw o4) + (if (EOpt.r o4) == 5 then (EOpt.p o4) else 0) else 0) else 0) := by
    dsimp only [cov1, t2m]; rw [hw0_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw1_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw2_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw3_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw4_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hcov2_eq : cov2 = maxN (maxN (maxN (maxN (if !bit (UOpt.u u0) 2 then (if Nat.blt 0 (EOpt.p o0) then (EOpt.nw o0) + (if (EOpt.r o0) == 5 then (EOpt.p o0) else 0) else 0) else 0) (if !bit (UOpt.u u1) 2 then (if Nat.blt 0 (EOpt.p o1) then (EOpt.nw o1) + (if (EOpt.r o1) == 5 then (EOpt.p o1) else 0) else 0) else 0)) (if !bit (UOpt.u u2) 2 then (if Nat.blt 0 (EOpt.p o2) then (EOpt.nw o2) + (if (EOpt.r o2) == 5 then (EOpt.p o2) else 0) else 0) else 0)) (if !bit (UOpt.u u3) 2 then (if Nat.blt 0 (EOpt.p o3) then (EOpt.nw o3) + (if (EOpt.r o3) == 5 then (EOpt.p o3) else 0) else 0) else 0)) (if !bit (UOpt.u u4) 2 then (if Nat.blt 0 (EOpt.p o4) then (EOpt.nw o4) + (if (EOpt.r o4) == 5 then (EOpt.p o4) else 0) else 0) else 0) := by
    dsimp only [cov2]; rw [hw0_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hw1_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hw2_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hw3_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hw4_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have hpdA_eq : pdA = ((EOpt.r o0) + w0o.na + (EOpt.nw o0) + (EOpt.p o0)) + ((EOpt.r o1) + w1o.na + (EOpt.nw o1) + (EOpt.p o1)) + ((EOpt.r o2) + w2o.na + (EOpt.nw o2) + (EOpt.p o2)) + ((EOpt.r o3) + w3o.na + (EOpt.nw o3) + (EOpt.p o3)) + ((EOpt.r o4) + w4o.na + (EOpt.nw o4) + (EOpt.p o4)) := by
    dsimp only [pdA]; rw [hw0_p.2.2.2.2.2.2.2.2.2.1, hw1_p.2.2.2.2.2.2.2.2.2.1, hw2_p.2.2.2.2.2.2.2.2.2.1, hw3_p.2.2.2.2.2.2.2.2.2.1, hw4_p.2.2.2.2.2.2.2.2.2.1]
  have hw012_eq : w012U3Cap = (if bit (UOpt.u u0) 2 then minN 1 ((EOpt.ma o0) - (EOpt.ba o0) - (EOpt.p o0)) else 0) + (if bit (UOpt.u u1) 2 then minN 1 ((EOpt.ma o1) - (EOpt.ba o1) - (EOpt.p o1)) else 0) + (if bit (UOpt.u u2) 2 then minN 1 ((EOpt.ma o2) - (EOpt.ba o2) - (EOpt.p o2)) else 0) := by
    dsimp only [w012U3Cap]; rw [hw0_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw1_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw2_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
  have hrm_eq : wAvailU3 = ((EOpt.ma o0) - (EOpt.ba o0) - (EOpt.p o0)) + ((EOpt.ma o1) - (EOpt.ba o1) - (EOpt.p o1)) + ((EOpt.ma o2) - (EOpt.ba o2) - (EOpt.p o2)) + ((EOpt.ma o3) - (EOpt.ba o3) - (EOpt.p o3)) + ((EOpt.ma o4) - (EOpt.ba o4) - (EOpt.p o4)) := by
    dsimp only [wAvailU3]; rw [hw0_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw1_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw2_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw3_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw4_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  try dsimp only at hny5
  rw [← hna0_eq, ← hna1_eq, ← hna2_eq, ← hna3_eq, ← hna4_eq,
      ← hch0_eq, ← hch1_eq, ← hch2_eq, ← hch3_eq, ← hch4_eq,
      ← hcov0_eq, ← hcov1_eq, ← hcov2_eq, ← hpdA_eq, ← hw012_eq, ← hrm_eq] at hny5
  -- Now unpack checkNy5Leaf!
  unfold checkNy5Leaf at hny5
  obtain ⟨nY5, hnY5_lo, hnY5_hi, hny5⟩ := anyRange_eq_true hny5
  try dsimp only at hny5
  obtain ⟨_, hny5⟩ := if_neg_true hny5
  obtain ⟨hpd72, hny5⟩ := if_neg_true hny5
  obtain ⟨heAY_rng, hny5⟩ := if_neg_true hny5
  obtain ⟨_, hny5⟩ := if_neg_true hny5
  obtain ⟨kE0, hkE0_lo, hkE0_hi, hny5⟩ := anyRange_eq_true hny5
  obtain ⟨kE1, hkE1_lo, hkE1_hi, hny5⟩ := anyRange_eq_true hny5
  obtain ⟨kE2, hkE2_lo, hkE2_hi, hny5⟩ := anyRange_eq_true hny5
  have hcn_eq : cnOf (nY5 - (kE0 + kE1 + kE2)) w0o = (if (UOpt.u u0) == 7 then minN (nY5 - (kE0 + kE1 + kE2)) (UOpt.nwHi u0) else 0) ∧
      cnOf (nY5 - (kE0 + kE1 + kE2)) w1o = (if (UOpt.u u1) == 7 then minN (nY5 - (kE0 + kE1 + kE2)) (UOpt.nwHi u1) else 0) ∧
      cnOf (nY5 - (kE0 + kE1 + kE2)) w2o = (if (UOpt.u u2) == 7 then minN (nY5 - (kE0 + kE1 + kE2)) (UOpt.nwHi u2) else 0) ∧
      cnOf (nY5 - (kE0 + kE1 + kE2)) w3o = (if (UOpt.u u3) == 7 then minN (nY5 - (kE0 + kE1 + kE2)) (UOpt.nwHi u3) else 0) ∧
      cnOf (nY5 - (kE0 + kE1 + kE2)) w4o = (if (UOpt.u u4) == 7 then minN (nY5 - (kE0 + kE1 + kE2)) (UOpt.nwHi u4) else 0) :=
    ⟨by unfold cnOf; rw [hw0_p.2.2.2.2.1, hw0_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by unfold cnOf; rw [hw1_p.2.2.2.2.1, hw1_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by unfold cnOf; rw [hw2_p.2.2.2.2.1, hw2_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by unfold cnOf; rw [hw3_p.2.2.2.2.1, hw3_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by unfold cnOf; rw [hw4_p.2.2.2.2.1, hw4_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]⟩
  have hct_eq : ctOf nY5 kE0 kE1 kE2 w0o = (if (UOpt.u u0) == 7 then minN nY5 (UOpt.nwHi u0) else if (UOpt.u u0) == 6 then minN kE0 (UOpt.nwHi u0) else if (UOpt.u u0) == 5 then minN kE1 (UOpt.nwHi u0) else if (UOpt.u u0) == 3 then minN kE2 (UOpt.nwHi u0) else 0) ∧
      ctOf nY5 kE0 kE1 kE2 w1o = (if (UOpt.u u1) == 7 then minN nY5 (UOpt.nwHi u1) else if (UOpt.u u1) == 6 then minN kE0 (UOpt.nwHi u1) else if (UOpt.u u1) == 5 then minN kE1 (UOpt.nwHi u1) else if (UOpt.u u1) == 3 then minN kE2 (UOpt.nwHi u1) else 0) ∧
      ctOf nY5 kE0 kE1 kE2 w2o = (if (UOpt.u u2) == 7 then minN nY5 (UOpt.nwHi u2) else if (UOpt.u u2) == 6 then minN kE0 (UOpt.nwHi u2) else if (UOpt.u u2) == 5 then minN kE1 (UOpt.nwHi u2) else if (UOpt.u u2) == 3 then minN kE2 (UOpt.nwHi u2) else 0) ∧
      ctOf nY5 kE0 kE1 kE2 w3o = (if (UOpt.u u3) == 7 then minN nY5 (UOpt.nwHi u3) else if (UOpt.u u3) == 6 then minN kE0 (UOpt.nwHi u3) else if (UOpt.u u3) == 5 then minN kE1 (UOpt.nwHi u3) else if (UOpt.u u3) == 3 then minN kE2 (UOpt.nwHi u3) else 0) ∧
      ctOf nY5 kE0 kE1 kE2 w4o = (if (UOpt.u u4) == 7 then minN nY5 (UOpt.nwHi u4) else if (UOpt.u u4) == 6 then minN kE0 (UOpt.nwHi u4) else if (UOpt.u u4) == 5 then minN kE1 (UOpt.nwHi u4) else if (UOpt.u u4) == 3 then minN kE2 (UOpt.nwHi u4) else 0) :=
    ⟨by unfold ctOf; rw [hw0_p.2.2.2.2.1, hw0_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by unfold ctOf; rw [hw1_p.2.2.2.2.1, hw1_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by unfold ctOf; rw [hw2_p.2.2.2.2.1, hw2_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by unfold ctOf; rw [hw3_p.2.2.2.2.1, hw3_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by unfold ctOf; rw [hw4_p.2.2.2.2.1, hw4_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]⟩
  obtain ⟨s0, hs0_lo, hs0_hi, hny5⟩ := anyRange_eq_true hny5
  obtain ⟨hneedN0_hi, hny5⟩ := if_neg_true hny5
  obtain ⟨hneed_hi, hny5⟩ := if_neg_true hny5
  obtain ⟨hu3Y_ru, hny5⟩ := if_neg_true hny5
  obtain ⟨kETc, hkETc_lo, hkETc_hi, hny5⟩ := anyRange_eq_true hny5
  try dsimp only at hny5
  obtain ⟨hneedK_hi, hny5⟩ := if_neg_true hny5
  obtain ⟨hruTot_hi, hny5⟩ := if_neg_true hny5
  obtain ⟨eAY, heAY_lo, heAY_hi, hny5⟩ := anyRange_eq_true hny5
  try dsimp only at hny5
  obtain ⟨hP2e_lo, hny5⟩ := if_neg_true hny5
  obtain ⟨hsp72, hny5⟩ := if_neg_true hny5
  obtain ⟨htot36, hny5⟩ := if_neg_true hny5
  -- Unpack checkC3Ex cleanly (Rv is now an opaque Nat variable, NEVER a 15-deep let DAG!)
  obtain ⟨c3Ex, Rv, hc3_lo, hc3_hi, hRv_eq, hR_ge4, hy5_c2, hyRem11, hc2B_le15⟩ := checkC3Ex_extract hny5
  -- Select the matching SliceOk hypothesis for (ex0, ex1)
  have hslice_ok : SliceOk m1 m2 csz3 ex0 ex1 := by
    clear * - hex0 hex1 h00 h01 h10 h11
    rcases hex0 with rfl | rfl <;> rcases hex1 with rfl | rfl
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  obtain ⟨cs, hcs⟩ := hslice_ok nY5 hnY5_lo hnY5_hi
  have hk_mem : (nY5, kE0, kE1, kE2) ∈ sliceKeysNy5 m1 m2 nY5 :=
    mem_sliceKeysNy5 (le_of_maxN_le hkE0_lo).1 hkE0_hi (le_of_maxN_le hkE1_lo).1 hkE1_hi hkE2_hi
  -- Define pt and remaining aliases (all already match hny5 definitionally!)
  let yRem := 6 - nY5; let kE := kE0 + kE1 + kE2; let n0 := nY5 - kE
  let maxTc0 := if ex0 == 1 then kE0 else minN kE0 (t1m + 1)
  let maxTc1 := if ex1 == 1 then kE1 else minN kE1 (t2m + 1)
  let maxTc2 := if csz3 == 1 then 0 else kE2
  let maxKETcRaw := maxTc0 + maxTc1 + maxTc2
  let kEPc := kE - kETc; let kE2Tc := kETc - maxTc0 - maxTc1; let yHi := 6 - kETc
  let totY := 24 - Pv - 2 * eAY
  let c2I3 := if Nat.blt 0 c3Ex && Nat.blt 0 kE2Tc then minC2Bal c3Ex kE2Tc else 0
  let sumMtEff := sumMt - (s0 - sumMtSlack)
  let cn0 := if (UOpt.u u0) == 7 then minN n0 (UOpt.nwHi u0) else 0
  let cn1 := if (UOpt.u u1) == 7 then minN n0 (UOpt.nwHi u1) else 0
  let cn2 := if (UOpt.u u2) == 7 then minN n0 (UOpt.nwHi u2) else 0
  let cn3 := if (UOpt.u u3) == 7 then minN n0 (UOpt.nwHi u3) else 0
  let cn4 := if (UOpt.u u4) == 7 then minN n0 (UOpt.nwHi u4) else 0
  let ct0 := if (UOpt.u u0) == 7 then minN nY5 (UOpt.nwHi u0) else if (UOpt.u u0) == 6 then minN kE0 (UOpt.nwHi u0) else if (UOpt.u u0) == 5 then minN kE1 (UOpt.nwHi u0) else if (UOpt.u u0) == 3 then minN kE2 (UOpt.nwHi u0) else 0
  let ct1 := if (UOpt.u u1) == 7 then minN nY5 (UOpt.nwHi u1) else if (UOpt.u u1) == 6 then minN kE0 (UOpt.nwHi u1) else if (UOpt.u u1) == 5 then minN kE1 (UOpt.nwHi u1) else if (UOpt.u u1) == 3 then minN kE2 (UOpt.nwHi u1) else 0
  let ct2 := if (UOpt.u u2) == 7 then minN nY5 (UOpt.nwHi u2) else if (UOpt.u u2) == 6 then minN kE0 (UOpt.nwHi u2) else if (UOpt.u u2) == 5 then minN kE1 (UOpt.nwHi u2) else if (UOpt.u u2) == 3 then minN kE2 (UOpt.nwHi u2) else 0
  let ct3 := if (UOpt.u u3) == 7 then minN nY5 (UOpt.nwHi u3) else if (UOpt.u u3) == 6 then minN kE0 (UOpt.nwHi u3) else if (UOpt.u u3) == 5 then minN kE1 (UOpt.nwHi u3) else if (UOpt.u u3) == 3 then minN kE2 (UOpt.nwHi u3) else 0
  let ct4 := if (UOpt.u u4) == 7 then minN nY5 (UOpt.nwHi u4) else if (UOpt.u u4) == 6 then minN kE0 (UOpt.nwHi u4) else if (UOpt.u u4) == 5 then minN kE1 (UOpt.nwHi u4) else if (UOpt.u u4) == 3 then minN kE2 (UOpt.nwHi u4) else 0
  let needN0 := 4 * n0 - ((if Nat.blt 0 (EOpt.p o0) then cn0 else 0) + (if Nat.blt 0 (EOpt.p o1) then cn1 else 0) +
    (if Nat.blt 0 (EOpt.p o2) then cn2 else 0) + (if Nat.blt 0 (EOpt.p o3) then cn3 else 0) + (if Nat.blt 0 (EOpt.p o4) then cn4 else 0)) -
    minN s0 (((if (EOpt.p o0) == 0 then cn0 else 0) + (if (EOpt.p o1) == 0 then cn1 else 0) + (if (EOpt.p o2) == 0 then cn2 else 0)) +
      minN ((if (EOpt.p o3) == 0 then cn3 else 0) + (if (EOpt.p o4) == 0 then cn4 else 0)) s034Cap)
  let need := maxN needN0 (4 * nY5 - ((if Nat.blt 0 (EOpt.p o0) then ct0 else 0) + (if Nat.blt 0 (EOpt.p o1) then ct1 else 0) +
    (if Nat.blt 0 (EOpt.p o2) then ct2 else 0) + (if Nat.blt 0 (EOpt.p o3) then ct3 else 0) + (if Nat.blt 0 (EOpt.p o4) then ct4 else 0)) - s0)
  let needP := 5 - nY5
  let nPosP := b2n (Nat.blt 0 (EOpt.p o0)) + b2n (Nat.blt 0 (EOpt.p o1)) + b2n (Nat.blt 0 (EOpt.p o2)) + b2n (Nat.blt 0 (EOpt.p o3)) + b2n (Nat.blt 0 (EOpt.p o4))
  let ryTotP := (if Nat.blt 0 (EOpt.p o0) then ct0 else 0) + (if Nat.blt 0 (EOpt.p o1) then ct1 else 0) +
    (if Nat.blt 0 (EOpt.p o2) then ct2 else 0) + (if Nat.blt 0 (EOpt.p o3) then ct3 else 0) + (if Nat.blt 0 (EOpt.p o4) then ct4 else 0)
  let ryTotPEff := if Nat.blt 0 needP then minN ryTotP (nPosP * nY5 - needP * kETc) else ryTotP
  let needK := maxN need (4 * nY5 - ryTotPEff - s0)
  let cov2' := maxN cov2 kE2
  let minZ0 := (needN0 + 1) / 2
  let minZ := maxN minZ0 ((need + 2) / 3)
  let zNoZ0 := if kE == 0 then 0 else (need + minN 3 kE - 1) / minN 3 kE
  let u3YremMin := maxN (maxN (3 * minZ0) (2 * minZ)) (if needN0 == 0 && Nat.blt 0 need then minN 3 (2 * zNoZ0) else 0)
  let u3Y := maxN (cov0 + cov1 + cov2') (kE + u3YremMin)
  let ruTot := 40 + ruA + 2 * s0 + u3Y + 2 * needK
  let ch012 := (if (EOpt.p o0) == 0 then minN ct0 w0o.ch else 0) + (if (EOpt.p o1) == 0 then minN ct1 w1o.ch else 0) + (if (EOpt.p o2) == 0 then minN ct2 w2o.ch else 0)
  let ch34 := (if (EOpt.p o3) == 0 then minN ct3 w3o.ch else 0) + (if (EOpt.p o4) == 0 then minN ct4 w4o.ch else 0)
  let cheapCap := ch012 + minN ch34 s034Cap
  let s0ExPd := s0 - cheapCap
  let exAc0 := if csz3 == 1 then kE0 + kE1 - kETc + cov2' else kEPc
  let exAc1 := if ex0 == 0 then maxN exAc0 ((cov0 - (t1m + 1)) + (if csz3 == 1 then cov2' else 0)) else exAc0
  let exAcU3 := if ex1 == 0 then maxN exAc1 ((cov1 - (t2m + 1)) + (if csz3 == 1 then cov2' else 0)) else exAc1
  let eAYIs3 := if csz3 == 1 then (cov2' - w012U3Cap + 1) / 2 else 0
  let eAYU3 := maxN eAYIs3 ((exAcU3 - wAvailU3 + 1) / 2)
  let sumAcRem := maxN (4 * minZ0 + needN0) (2 * minZ + need)
  let base := maxN (2 * eAY + kEPc) (4 * kE + 2 * n0)
  let sumAcY := maxN (Pv + 2 * eAY + exAcU3) (base + sumAcRem)
  let sp := 15 + pdA + 2 * s0 + s0ExPd + 2 * needK + (sumAcY - Pv)
  let spEv := ((sp + 1) / 2) * 2
  let mT := minN 13 (minN ((126 - spEv) / 6) ((127 - ruTot) / 3))
  let mc := csz3 + 1
  let y5TriCap := 4 * nY5 - maxN (2 * eAY) (4 * kETc + 3 * kEPc + 2 * n0)
  let y5Cap := if eAY == c2 nY5 then minN Rv y5TriCap else y5TriCap
  let y5Def := totY - y5Cap
  let t4 := tblF4 yHi csz3 totY Rv
  let pt : NyPt := ⟨kETc, eAY, c3Ex, Pv, Rv, t4, c2I3, y5Def, kE2Tc, base⟩
  -- Key numeric bounds from the guards
  have hpdA_le55 : pdA ≤ 55 := pdA_le55_of_blt hpd72 hnY5_lo
  have hpd0_le55 : w0o.pd0 + w1o.pd0 + w2o.pd0 + w3o.pd0 + w4o.pd0 ≤ 55 := by
    rw [hw0_p.2.2.2.2.2.2.2.2.1, hw1_p.2.2.2.2.2.2.2.2.1, hw2_p.2.2.2.2.2.2.2.2.1, hw3_p.2.2.2.2.2.2.2.2.1, hw4_p.2.2.2.2.2.2.2.2.1]
    rw [hp0.1, hp1.1, hp2.1, hp3.1, hp4.1]
    have h0 : (UOpt.na u0) ≤ w0o.na := by rw [hna0_eq, maxN_eq]; exact Nat.le_max_left _ _
    have h1 : (UOpt.na u1) ≤ w1o.na := by rw [hna1_eq, maxN_eq]; exact Nat.le_max_left _ _
    have h2 : (UOpt.na u2) ≤ w2o.na := by rw [hna2_eq, maxN_eq]; exact Nat.le_max_left _ _
    have h3 : (UOpt.na u3) ≤ w3o.na := by rw [hna3_eq, maxN_eq]; exact Nat.le_max_left _ _
    have h4 : (UOpt.na u4) ≤ w4o.na := by rw [hna4_eq, maxN_eq]; exact Nat.le_max_left _ _
    rw [hpdA_eq] at hpdA_le55; clear * - hpdA_le55 h0 h1 h2 h3 h4; omega
  have hkETc_le_raw : kETc ≤ maxKETcRaw := by
    by_cases hnp : Nat.blt 0 (5 - nY5) = true
    · simp only [hnp, ↓reduceIte] at hkETc_hi; exact (le_of_le_minN hkETc_hi).1
    · simp only [hnp, Bool.false_eq_true, ↓reduceIte] at hkETc_hi; exact hkETc_hi
  have hkETc_needP : 0 < needP → kETc * needP ≤ Pv := by
    intro hnp
    have hblt : Nat.blt 0 (5 - nY5) = true := Nat.blt_eq.mpr hnp
    simp only [hblt, ↓reduceIte] at hkETc_hi
    have hdiv : kETc ≤ Pv / needP := (le_of_le_minN hkETc_hi).2
    have := Nat.mul_le_mul_right needP hdiv
    exact this.trans (Nat.div_mul_le_self Pv needP)
  have heAY_le_max : eAY ≤ c2 nY5 - c2 (t1m - yRem) - c2 (t2m - yRem) :=
    (le_of_le_minN heAY_hi).1
  have hP2e_le24 : Pv + 2 * eAY ≤ 24 := p2e_le24_of_div hP_le16 (le_of_le_minN heAY_hi).2
  have hP2e_ge : 4 * kETc + 3 * kEPc + 2 * n0 ≤ Pv + 2 * eAY := le_of_not_blt hP2e_lo
  have hR_le_mT := (le_of_le_minN hRv_eq.le).1
  have hR_le_tot := (le_of_le_minN (le_of_le_minN hRv_eq.le).2).1
  have hR_le_4mc := (le_of_le_minN (le_of_le_minN hRv_eq.le).2).2
  have hR_le12 : Rv ≤ minN 12 (4 * mc) := by
    have h12 : Rv ≤ 12 := sub_minN13_le12 hR_le_mT
    clear * - h12 hR_le_4mc; rw [minN_eq]; omega
  -- Show PtValid m1 m2 csz3 ex0 ex1 nY5 kE0 kE1 kE2 0 16 pt!
  have hpt_valid : PtValid m1 m2 csz3 ex0 ex1 nY5 kE0 kE1 kE2 0 16 pt :=
    ⟨hkETc_lo, hkETc_le_raw, heAY_lo, heAY_le_max, Nat.zero_le _, hP_le16, hP_le16, hP2e_le24,
     hP2e_ge, hkETc_needP, hc3_lo, hc3_hi, hR_ge4, hR_le12,
     (fun hlt => Nat.not_lt.mp (fun hgt => hy5_c2 ((Bool.and_eq_true _ _).mpr ⟨Nat.blt_eq.mpr hlt, Nat.blt_eq.mpr hgt⟩))),
     add6_drop2 hc2B_le15,
     rfl, rfl, rfl, rfl, rfl⟩
  -- Now get the NyCert from checkSliceNy5_cert!
  obtain ⟨cert, hcert⟩ := checkSliceNy5_cert hforb_eq hcs hk_mem hpt_valid
  clear hcs hslice_ok h00 h01 h10 h11 hforb_eq
  -- Define sc : Fin 14 → Int
  let mtDec := s0 - sumMtSlack
  let sc : Fin 14 → Int := mkSc s0 needN0 need needK u3Y cov0 cov1 cov2' s0ExPd mtDec sumAcY mT eAYU3 exAcU3
  have hsc_nn : ∀ j : Fin 14, 0 ≤ sc j := mkSc_nonneg s0 needN0 need needK u3Y cov0 cov1 cov2' s0ExPd mtDec sumAcY mT eAYU3 exAcU3
  -- Show s0 ≤ sumMt + sumMtSlack (for Row 113!)
  have hs0_le_mt : s0 ≤ sumMt + sumMtSlack :=
    add5_le_add5 (le_add5_of_min hs0_hi)
      (ny2_ct_le_mt nY5 kE0 kE1 kE2 o0 u0 hp0.2) (ny2_ct_le_mt nY5 kE0 kE1 kE2 o1 u1 hp1.2)
      (ny2_ct_le_mt nY5 kE0 kE1 kE2 o2 u2 hp2.2) (ny2_ct_le_mt nY5 kE0 kE1 kE2 o3 u3 hp3.2)
      (ny2_ct_le_mt nY5 kE0 kE1 kE2 o4 u4 hp4.2)
  -- Key derived Nat inequalities (pure 1-line term mode, ZERO omega!)
  have hcov0_lb : t1m ≤ cov0 ∧ w0o.c0v ≤ cov0 ∧ w1o.c0v ≤ cov0 ∧ w2o.c0v ≤ cov0 ∧ w3o.c0v ≤ cov0 ∧ w4o.c0v ≤ cov0 :=
    maxN6_lb t1m w0o.c0v w1o.c0v w2o.c0v w3o.c0v w4o.c0v
  have hcov1_lb : t2m ≤ cov1 ∧ w0o.c1v ≤ cov1 ∧ w1o.c1v ≤ cov1 ∧ w2o.c1v ≤ cov1 ∧ w3o.c1v ≤ cov1 ∧ w4o.c1v ≤ cov1 :=
    maxN6_lb t2m w0o.c1v w1o.c1v w2o.c1v w3o.c1v w4o.c1v
  have hcov2_lb : kE2 ≤ cov2' ∧ w0o.c2v ≤ cov2' ∧ w1o.c2v ≤ cov2' ∧ w2o.c2v ≤ cov2' ∧ w3o.c2v ≤ cov2' ∧ w4o.c2v ≤ cov2' :=
    maxN6_lb_r kE2 w0o.c2v w1o.c2v w2o.c2v w3o.c2v w4o.c2v
  have hcov0_ub : cov0 ≤ kE0 + yRem := le_add_of_sub_le (le_of_maxN_le hkE0_lo).2
  have hcov1_ub : cov1 ≤ kE1 + yRem := le_add_of_sub_le (le_of_maxN_le hkE1_lo).2
  have hcov2_ub : cov2' ≤ kE2 + yRem := maxN_le_add_of_sub_le hkE2_lo
  have hu3Y_b : cov0 + cov1 + cov2' ≤ u3Y ∧ 2 * kE + 3 * needN0 ≤ 2 * u3Y ∧ 3 * kE + 2 * need ≤ 3 * u3Y ∧ u3Y ≤ kE + 3 * yRem :=
    ny2_u3Y_bounds hu3Y_ru
  have hsumAcY_b : Pv + 2 * eAY + exAcU3 ≤ sumAcY ∧ 3 * base + 5 * need ≤ 3 * sumAcY ∧ base + 3 * needN0 ≤ sumAcY :=
    ny2_sumAcY_bounds Pv eAY exAcU3 base needN0 need
  have hPv_w : w0o.p + w1o.p + w2o.p + w3o.p + w4o.p = Pv := by
    dsimp only [Pv]; rw [hw0_p.2.1, hw1_p.2.1, hw2_p.2.1, hw3_p.2.1, hw4_p.2.1]
  have hruA_w : w0o.ru + w1o.ru + w2o.ru + w3o.ru + w4o.ru = ruA := by
    dsimp only [ruA]; rw [hw0_p.2.2.2.2.2.2.2.2.2.2.1, hw1_p.2.2.2.2.2.2.2.2.2.2.1, hw2_p.2.2.2.2.2.2.2.2.2.2.1, hw3_p.2.2.2.2.2.2.2.2.2.2.1, hw4_p.2.2.2.2.2.2.2.2.2.2.1]
  have h34_w : csz3 = 1 → w3o.r + w3o.na + (w4o.r + w4o.na) ≤ 6 := by
    intro hc1; have h := h34_6 hc1; rw [hw3_p.2.2.1, hw4_p.2.2.1, hna3_eq, hna4_eq]; clear * - h; omega
  have hsp_le72 : sp ≤ 72 := le_of_not_blt hsp72
  have hruTot_le100 : ruTot ≤ 100 := le_of_not_blt hruTot_hi
  have hmT_le13 : mT ≤ 13 := (le_of_le_minN (Nat.le_refl mT)).1
  have hhneed := ny2_hneed_ok (kE := kE) (base := base) (needN0 := needN0) (need := need) (zNoZ0 := zNoZ0) (cov0 := cov0) (cov1 := cov1) (cov2' := cov2') (Pv := Pv) (eAY := eAY) (exAcU3 := exAcU3)
  -- Apply checkNyCert_false!
  refine checkNyCertFast_false hsc_nn ?_ ?_ ?_ cert 0 0 16 _ _ _ _ _ (by clear * -; omega) (by clear * -; omega) (by clear * -; omega) hmem0 hmem1 hmem2 hmem3 hmem4 hpt_valid hcert
  · intro rid hrid
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hrid
    by_cases hpair : 124 ≤ rid ∧ rid ≤ 133
    · have h0 := ny2_pair_cut_rows_ok hforb hw0_p.1 hw1_p.1 hw2_p.1 hw3_p.1 hw4_p.1 hpair.1 hpair.2 (csz3 := csz3) (nY5 := nY5) (kE0 := kE0) (kE1 := kE1) (kE2 := kE2) (m1 := m1) (m2 := m2) (ex0 := ex0) (ex1 := ex1)
      rw [ptCoeff_eq_zero_124_133 csz3 nY5 kE0 kE1 kE2 rid pt hpair.1 hpair.2,
          scSum_eq_zero_124_133 csz3 ex0 ex1 nY5 sc rid hpair.1 hpair.2]
      rw [Int.add_zero, Int.add_zero]; exact h0
    by_cases hew_r : 8 ≤ rid ∧ rid ≤ 58
    · have h0 := ny2_ew_rows_ok hforb hw0_p.1 hw1_p.1 hw2_p.1 hw3_p.1 hw4_p.1 huOk_edge hew_r.1 hew_r.2 (csz3 := csz3) (nY5 := nY5) (kE0 := kE0) (kE1 := kE1) (kE2 := kE2) (m1 := m1) (m2 := m2) (ex0 := ex0) (ex1 := ex1)
      rw [ptCoeff_eq_zero_8_58 csz3 nY5 kE0 kE1 kE2 rid pt hew_r.1 hew_r.2,
          scSum_eq_zero_8_58 csz3 ex0 ex1 nY5 sc rid hew_r.1 hew_r.2]
      rw [Int.add_zero, Int.add_zero]; exact h0
    by_cases hr07 : rid ≤ 7
    · refine ny2_rows_0_7_ok hr07 hPv_w hpd0_le55 ?_ ?_ ?_ ?_ h34_w
      · have h : 40 + ruA + cov0 + cov1 + cov2 ≤ 100 := by rw [hcov0_eq, hcov1_eq, hcov2_eq]; exact hru100
        rw [← hruA_w] at h; clear * - h hcov0_lb hcov1_lb; omega
      · rw [hw0_p.2.2.2.2.2.2.2.2.2.2.2.1, hw1_p.2.2.2.2.2.2.2.2.2.2.2.1, hw2_p.2.2.2.2.2.2.2.2.2.2.2.1, hw3_p.2.2.2.2.2.2.2.2.2.2.2.1, hw4_p.2.2.2.2.2.2.2.2.2.2.2.1]; exact hf2_le
      · rw [hw0_p.2.2.2.2.2.2.2.2.2.2.2.2.1, hw1_p.2.2.2.2.2.2.2.2.2.2.2.2.1, hw2_p.2.2.2.2.2.2.2.2.2.2.2.2.1, hw3_p.2.2.2.2.2.2.2.2.2.2.2.2.1, hw4_p.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hf3_le
      · rw [hw0_p.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw1_p.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw2_p.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw3_p.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw4_p.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hf4_le
    by_cases hr5979 : rid ≤ 79
    · exact ny2_rows_59_79_ok (s0 := s0) (needN0 := needN0) (need := need) (needK := needK) (u3Y := u3Y) (cov0 := cov0) (cov1 := cov1) (cov2' := cov2') (s0ExPd := s0ExPd) (mtDec := mtDec) (sumAcY := sumAcY) (mT := mT) (eAYU3 := eAYU3) (exAcU3 := exAcU3) (by clear * - hrid hew_r hr07; omega) hr5979 hcov0_lb hcov1_lb hcov2_lb hcov0_ub hcov1_ub hcov2_ub
    by_cases hr8095 : rid ≤ 95
    · refine ny2_rows_80_95_ok (s0 := s0) (needN0 := needN0) (need := need) (needK := needK) (u3Y := u3Y) (cov0 := cov0) (cov1 := cov1) (cov2' := cov2') (s0ExPd := s0ExPd) (mtDec := mtDec) (sumAcY := sumAcY) (mT := mT) (eAYU3 := eAYU3) (exAcU3 := exAcU3) (by clear * - hr5979; omega) hr8095 ?_ ?_ ?_ h34_w (le_of_not_blt hneedN0_hi) ?_ ?_ (le_of_not_blt hneedK_hi) ?_ hu3Y_b ?_
      · have h := le_add5_of_min hs0_hi
        rw [hct_eq.1, hct_eq.2.1, hct_eq.2.2.1, hct_eq.2.2.2.1, hct_eq.2.2.2.2, hw0_p.2.1, hw1_p.2.1, hw2_p.2.1, hw3_p.2.1, hw4_p.2.1]
        exact h
      · intro hc1
        have h := hs0_hi; have h34' := h34_w hc1
        rw [← hct_eq.1, ← hct_eq.2.1, ← hct_eq.2.2.1, ← hct_eq.2.2.2.1, ← hct_eq.2.2.2.2, ← hw0_p.2.1, ← hw1_p.2.1, ← hw2_p.2.1, ← hw3_p.2.2.1, ← hw4_p.2.2.1] at h
        simp only [hc1, beq_self_eq_true, ↓reduceIte, minN_eq] at h
        clear * - h h34'; omega
      · dsimp only [needN0, s034Cap, n0, kE]
        rw [hcn_eq.1, hcn_eq.2.1, hcn_eq.2.2.1, hcn_eq.2.2.2.1, hcn_eq.2.2.2.2, hw0_p.2.1, hw1_p.2.1, hw2_p.2.1, hw3_p.2.1, hw4_p.2.1, hw3_p.2.2.1, hw4_p.2.2.1]
      · dsimp only [need]
        rw [hct_eq.1, hct_eq.2.1, hct_eq.2.2.1, hct_eq.2.2.2.1, hct_eq.2.2.2.2, hw0_p.2.1, hw1_p.2.1, hw2_p.2.1, hw3_p.2.1, hw4_p.2.1]
      · dsimp only [needK, ryTotPEff, ryTotP, nPosP, needP]
        rw [hct_eq.1, hct_eq.2.1, hct_eq.2.2.1, hct_eq.2.2.2.1, hct_eq.2.2.2.2, hw0_p.2.1, hw1_p.2.1, hw2_p.2.1, hw3_p.2.1, hw4_p.2.1]
      · intro hnp; rw [hPv_w]; exact hkETc_needP hnp
      · rw [hruA_w]; exact hruTot_le100
    · have hexB := ny2_exAc_bounds csz3 ex0 ex1 t1m t2m kE0 kE1 kE2 kETc cov0 cov1 cov2'
      refine ny2_rows_96_115_ok (s0 := s0) (needN0 := needN0) (need := need) (needK := needK) (u3Y := u3Y) (cov0 := cov0) (cov1 := cov1) (cov2' := cov2') (s0ExPd := s0ExPd) (mtDec := mtDec) (sumAcY := sumAcY) (mT := mT) (eAYU3 := eAYU3) (exAcU3 := exAcU3) (by clear * - hr8095; omega) (by clear * - hrid hpair; omega) hPv_w ?_ h34_w ?_ hexB.1 hexB.2.1 hexB.2.2 ?_ ?_ hsumAcY_b ?_ ?_ hP2e_le24 hmT_le13 ?_ ?_ (by rw [hruA_w]; exact hruTot_le100) hR_ge4 hR_le_mT ?_ ?_ hc2B_le15 hyRem11 (by have := hu3Y_b.2.1; clear * - this; omega)
      · dsimp only [s0ExPd, cheapCap, ch012, ch34, s034Cap]
        rw [hct_eq.1, hct_eq.2.1, hct_eq.2.2.1, hct_eq.2.2.2.1, hct_eq.2.2.2.2, hw0_p.2.1, hw1_p.2.1, hw2_p.2.1, hw3_p.2.1, hw4_p.2.1, hw3_p.2.2.1, hw4_p.2.2.1]
      · dsimp only [mtDec, sumMtSlack]
        rw [hw0_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw1_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw2_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw3_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw4_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      · clear * -; dsimp only [eAYU3, wAvailU3]; rw [maxN_eq]; omega
      · intro hc1
        have hw3_0 : w3o.w012u3 = 0 := by rw [hw3_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
        have hw4_0 : w4o.w012u3 = 0 := by rw [hw4_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
        clear * - hc1 hw3_0 hw4_0; dsimp only [eAYU3, eAYIs3, w012U3Cap]; rw [hw3_0, hw4_0, hc1, maxN_eq]; simp only [beq_self_eq_true, ↓reduceIte]; omega
      · exact hsp_le72
      · have h : (EOpt.nw o0 + EOpt.nw o1 + EOpt.nw o2 + EOpt.nw o3 + EOpt.nw o4) + s0 + 2 * need + u3Y + (3 - pop5 m1) + (3 - pop5 m2) + kE2Tc + (24 - Pv - 2 * eAY) ≤ 36 := le_of_not_blt htot36
        rw [hw0_p.2.2.2.1, hw1_p.2.2.2.1, hw2_p.2.2.2.1, hw3_p.2.2.2.1, hw4_p.2.2.2.1]
        dsimp only [pt]; clear * - h; omega
      · exact (le_of_le_minN (le_of_le_minN (Nat.le_refl mT)).2).1
      · rw [hruA_w]; exact (le_of_le_minN (le_of_le_minN (Nat.le_refl mT)).2).2
      · rw [hw0_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw1_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw2_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw3_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw4_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hw0_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw1_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw2_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw3_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw4_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact hs0_le_mt
      · rw [hw0_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw1_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw2_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw3_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw4_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact hR_le_tot

  · exact hhneed.1
  · exact hhneed.2

private lemma checkPair_false_of_slices {m1 m2 : Nat}
    (h1_00 : SliceOk m1 m2 1 0 0)
    (h1_01 : SliceOk m1 m2 1 0 1)
    (h1_10 : SliceOk m1 m2 1 1 0)
    (h1_11 : SliceOk m1 m2 1 1 1)
    (h2_00 : SliceOk m1 m2 2 0 0)
    (h2_01 : SliceOk m1 m2 2 0 1)
    (h2_10 : SliceOk m1 m2 2 1 0)
    (h2_11 : SliceOk m1 m2 2 1 1) :
    checkPair m1 m2 = false := by
  cases h : checkPair m1 m2
  · rfl
  · exfalso
    unfold checkPair at h
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · obtain ⟨ew, _, hforb, hew⟩ := checkEwTree9_eq_true h1
      exact checkEw_false_of_slices (Or.inl rfl) hforb rfl h1_00 h1_01 h1_10 h1_11 hew
    · obtain ⟨ew, _, hforb, hew⟩ := checkEwTree9_eq_true h2
      exact checkEw_false_of_slices (Or.inr rfl) hforb rfl h2_00 h2_01 h2_10 h2_11 hew


private def nyE : NyCert := .empty
private def nyF (m0 m1 m2 m3 m4 mp : Int) (ws : List (Nat × Nat)) : NyCert := .farkas m0 m1 m2 m3 m4 mp ws
private def nyN (c1 c2 c3 : NyCert) : NyCert := .splitNeed c1 c2 c3
private def nyW (w kind : Nat) (cT cF : NyCert) : NyCert := .splitW w kind cT cF
private def nyP (fl : Nat) (cL cG : NyCert) : NyCert := .splitP fl cL cG

end Ny2Farkas

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := B3_1 ∧ B3_2
def H2 : Prop := B3_3 ∧ B3_4
def H3 : Prop := B4_1 ∧ B4_2
def H4 : Prop := B4_3 ∧ B4_4
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 h3 h4 => ⟨⟨h1.1, h1.2, h2.1, h2.2⟩, ⟨h3.1, h3.2, h4.1, h4.2⟩⟩
end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
