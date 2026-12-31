import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1
/-! Reduction of H4.R1.H2 (B1_3: rdeg=6,ac=2,td=1,qd=0) to 4 balanced finite-check leaves. -/
open private Point Block Space large pairDegree largeDegree quadDegree
 QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.upper QuadCore.noAbsorption CanAbsorb
 QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
 QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
 QuadFrame.cover QuadFrame.minSize QuadFrame.enoughLarge
 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B S I Entry Assign Pairs Triples PairDegree Paint Proper Linear pd td
 Valid ti ai ac tc pc used remaining rdeg phi phi2 cblk csz balScore nb cover
 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private c2 b2n bit pop3 pop5 minC2 colCost X g dp3_0 dp3_1 dp3_2 dp3_3 dp3_4 tbl4_3 dp2_0 dp2_1 dp2_2 dp2_3 dp2_4 tbl4_2 dpe_0 dpe_1 dpe_2 dpe_3 dpe_4 tbl4_e1 eA eB mF degW d10 anyUp aR sub3 or3 and3 diff3 and5 or10 edgeBit sub5 bT2 pop3F g8 or3F popAnd3 diff3F bT2b bT2c2 evalN3 evalC2_3 anySup3 anySup3M anyF g17 minR3 minR2 fD mpr vrW vW ewOf9 uhOf0 ovOf score5 cuF clF ceF2 ceF stepCheck0 pminCheck0 stepCheck1 pminCheck1 DpB13Ok mp0 cln2 cU cny2 cm01 anyUp_eq_true aR_eq_true if_false_eq_true anyUp_exists aR_exists G1 G2 G3 G4
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1

open private B13Decide.Cny2sProp B13Decide.CutmProp from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1


namespace B13Diff
open B13Decide

private def bT2_ex (wMask badE : Nat) : Nat :=
  let b0 := bit wMask 0; let b1 := bit wMask 1; let b2 := bit wMask 2; let b3 := bit wMask 3; let b4 := bit wMask 4
  if !b0 && !b1 && !b2 && !b3 && !b4 then 3
  else
    let e01 := !bit badE 0; let e02 := !bit badE 1; let e03 := !bit badE 2; let e04 := !bit badE 3
    let e12 := !bit badE 4; let e13 := !bit badE 5; let e14 := !bit badE 6
    let e24 := !bit badE 8; let e34 := !bit badE 9
    let has3 :=
      (b0 && b1 && e01 && ((b2 && e02 && e12) || (b3 && e03 && e13) || (b4 && e04 && e14))) ||
      (b0 && b4 && e04 && ((b2 && e02 && e24) || (b3 && e03 && e34))) ||
      (b1 && b4 && e14 && ((b2 && e12 && e24) || (b3 && e13 && e34)))
    if has3 then 0
    else
      let has2 :=
        (b0 && b1 && e01) || (b0 && b2 && e02) || (b0 && b3 && e03) || (b0 && b4 && e04) ||
        (b1 && b2 && e12) || (b1 && b3 && e13) || (b1 && b4 && e14) ||
        (b2 && b4 && e24) || (b3 && b4 && e34)
      if has2 then 1 else 2

private def bT2b_ex (b0 b1 b2 b3 b4 e01 e02 e03 e04 e12 e13 e14 e24 e34 : Bool) : Nat :=
  if !b0 && !b1 && !b2 && !b3 && !b4 then 3
  else if (b0 && b1 && e01 && ((b2 && e02 && e12) || (b3 && e03 && e13) || (b4 && e04 && e14))) ||
          (b0 && b4 && e04 && ((b2 && e02 && e24) || (b3 && e03 && e34))) ||
          (b1 && b4 && e14 && ((b2 && e12 && e24) || (b3 && e13 && e34))) then 0
  else if (b0 && b1 && e01) || (b0 && b2 && e02) || (b0 && b3 && e03) || (b0 && b4 && e04) ||
          (b1 && b2 && e12) || (b1 && b3 && e13) || (b1 && b4 && e14) ||
          (b2 && b4 && e24) || (b3 && b4 && e34) then 1
  else 2

private def bT2c2_ex (b0 b1 b2 b3 b4 e01 e02 e03 e04 e12 e13 e14 e24 e34 : Bool) : Nat :=
  if !b0 && !b1 && !b2 && !b3 && !b4 then 3
  else if (b0 && b1 && e01 && ((b2 && e02 && e12) || (b3 && e03 && e13) || (b4 && e04 && e14))) ||
          (b0 && b4 && e04 && ((b2 && e02 && e24) || (b3 && e03 && e34))) ||
          (b1 && b4 && e14 && ((b2 && e12 && e24) || (b3 && e13 && e34))) then 0
  else if (b0 && b1 && e01) || (b0 && b2 && e02) || (b0 && b3 && e03) || (b0 && b4 && e04) ||
          (b1 && b2 && e12) || (b1 && b3 && e13) || (b1 && b4 && e14) ||
          (b2 && b4 && e24) || (b3 && b4 && e34) then 0
  else 1

private def cuF_ex (m0 m1 bm csz2 exT P tMin0 tMin1 hb : Nat)
    (p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 nw0 nw1 nw2 nw3 nw4 td0 td1 td2 td3 td4 : Nat)
    (ma0 ma1 ma2 ma3 ma4 bu0 bu1 bu2 bu3 bu4 u0 u1 u2 u3 u4 sp : Nat)
    (e01 e02 e03 e04 e12 e13 e14 e24 e34 : Bool) : Bool :=
  let rem0 := 11 - r0 - pop3F u0 - td0 - p0
  let rem1 := 11 - r1 - pop3F u1 - td1 - p1
  let rem2 := 11 - r2 - pop3F u2 - td2 - p2
  let rem3 := 11 - r3 - pop3F u3 - td3 - p3
  let rem4 := 11 - r4 - pop3F u4 - td4 - p4
  let mt0 := min (4 - p0) (rem0 / 2)
  let mt1 := min (4 - p1) (rem1 / 2)
  let mt2 := min (4 - p2) (rem2 / 2)
  let mt3 := min (4 - p3) (rem3 / 2)
  let mt4 := min (4 - p4) (rem4 / 2)
  let sumMt := mt0 + mt1 + mt2 + mt3 + mt4
  let maxT2 := min 13 ((126 - sp) / 6)
  if maxT2 < 7 || maxT2 < 3 + exT then false
  else
    let maxR2 := min (maxT2 - 3 - exT) (min ((24 - P + sumMt) / 3) 12)
    if maxR2 < 4 then false
    else
      evalN3 (if bit csz2 0 then bT2b_ex false (!bit m0 1 && bit u1 0 && 1 <= rem1) (!bit m0 2 && bit u2 0 && 1 <= rem2) (!bit m0 3 && bit u3 0 && 1 <= rem3) (!bit m0 4 && bit u4 0 && 1 <= rem4) e01 e02 e03 e04 e12 e13 e14 e24 e34 else 0) fun t2_0 =>
      evalN3 (if bit csz2 1 then bT2b_ex (!bit m1 0 && bit u0 1 && 1 <= rem0) false (!bit m1 2 && bit u2 1 && 1 <= rem2) (!bit m1 3 && bit u3 1 && 1 <= rem3) (!bit m1 4 && bit u4 1 && 1 <= rem4) e01 e02 e03 e04 e12 e13 e14 e24 e34 else 0) fun t2_1 =>
      evalN3 (if bit csz2 2 then bT2b_ex (bit u0 2 && 1 <= rem0) (bit u1 2 && 1 <= rem1) false false (bit u4 2 && 1 <= rem4) e01 e02 e03 e04 e12 e13 e14 e24 e34 else 0) fun t2_2 =>
      let c2Ex := c2 t2_0 + c2 t2_1 + c2 t2_2
      let blkW := b2n (mt0 == 0) + b2n (mt1 == 0) * 2 + b2n (mt2 == 0) * 4 + b2n (mt3 == 0) * 8 + b2n (mt4 == 0) * 16
      let nv0 := nw0 + (if r0 == 5 then p0 else 0)
      let nv1 := nw1 + (if r1 == 5 then p1 else 0)
      let nv2 := nw2 + (if r2 == 5 then p2 else 0)
      let nv3 := nw3 + (if r3 == 5 then p3 else 0)
      let nv4 := nw4 + (if r4 == 5 then p4 else 0)
      let req := fun c init =>
        let r := if !bit u0 c then max init nv0 else init
        let r := if !bit u1 c then max r nv1 else r
        let r := if !bit u2 c then max r nv2 else r
        let r := if !bit u3 c then max r nv3 else r
        if !bit u4 c then max r nv4 else r
      let req0 := req 0 (if bit bm 0 then 6 else 0)
      let req1 := req 1 (if bit bm 1 then 6 else 0)
      let req2 := req 2 0
      if 6 < req0 || 6 < req1 || 6 < req2 then false else
      let sl0 := min (ma0 - 1 - p0) (6 - (nw0 + p0))
      let sl1 := min (ma1 - 1 - p1) (6 - (nw1 + p1))
      let sl2 := min (ma2 - p2) (6 - (nw2 + p2))
      let sl3 := min (ma3 - p3) (6 - (nw3 + p3))
      let sl4 := min (ma4 - p4) (6 - (nw4 + p4))
      let totSl := sl0 + sl1 + sl2 + sl3 + sl4
      let aCapC := fun c =>
        b2n (0 < sl0 && !bit bu0 c && bit u0 c) + b2n (0 < sl1 && !bit bu1 c && bit u1 c) +
        b2n (0 < sl2 && !bit bu2 c && bit u2 c) + b2n (0 < sl3 && !bit bu3 c && bit u3 c) +
        b2n (0 < sl4 && !bit bu4 c && bit u4 c)
      let aCap0 := aCapC 0; let aCap1 := aCapC 1; let aCap2 := aCapC 2
      let sA := min totSl (aCap0 + aCap1 + aCap2)
      aR tMin0 (4 - pop5 m0) fun t0 =>
        aR tMin1 (4 - pop5 m1) fun t1 =>
          let mc2 := !bit csz2 2 || (!bit csz2 0 && pop5 m0 + t0 - pop5 (and5 m0 blkW) <= 2) || (!bit csz2 1 && pop5 m1 + t1 - pop5 (and5 m1 blkW) <= 2)
          let dpv := if mc2 then tbl4_2 P (min maxR2 8) else tbl4_3 P maxR2
          let usedC2 := c2 t0 + c2 t1 + c2Ex + dpv
          let remQ := 15 - usedC2
          let c0m := max req0 (t0 + t2_0); let c1m := max req1 (t1 + t2_1); let c2m := max req2 t2_2
          let tt := t0 + t1 + t2_0 + t2_1 + t2_2
          let covMin := c0m + c1m + c2m
          let qNeed :=
            (if !bit csz2 0 && t0 + aCap0 < req0 then (req0 - t0 - aCap0 + 1) / 2 else 0) +
            (if !bit csz2 1 && t1 + aCap1 < req1 then (req1 - t1 - aCap1 + 1) / 2 else 0) +
            (if !bit csz2 2 && aCap2 < req2 then (req2 - aCap2 + 1) / 2 else 0)
          !(15 < usedC2) && !(6 < c0m) && !(6 < c1m) && !(6 < c2m) && !(hb < tt + covMin) && !(hb + sA + 2 * remQ < 2 * covMin) && !(remQ < qNeed)

private def clF_diff (m0 m1 bm P tMin0 tMin1 ttMin _c2B covBm rMin : Nat)
    (td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 e0 e1 e2 e3 e4 : Nat)
    (b0 b1 b2 b3 b4 b5 b6 b8 b9 e01 e02 e03 e04 e12 e13 e14 e24 e34 : Bool) : Bool :=
  let nw0 := r0 - e0; let nw1 := r1 - e1; let nw2 := r2 - e2; let nw3 := r3 - e3; let nw4 := r4 - e4
  let eRYW := nw0 + nw1 + nw2 + nw3 + nw4
  let hb := 12 + P - eRYW
  if hb < ttMin + covBm then false else
  let bp0 := pop3F bu0; let bp1 := pop3F bu1; let bp2 := pop3F bu2; let bp3 := pop3F bu3; let bp4 := pop3F bu4
  let pdA := (r0 + 1 + p0 + nw0 + p0) + (r1 + 1 + p1 + nw1 + p1) + (r2 + p2 + nw2 + p2) + (r3 + p3 + nw3 + p3) + (r4 + p4 + nw4 + p4)
  let ruBase := 39 + ttMin + (r0 + bp0 + p0 + nw0) + (r1 + bp1 + p1 + nw1) + (r2 + bp2 + p2 + nw2) + (r3 + bp3 + p3 + nw3) + (r4 + bp4 + p4 + nw4)
  let maxSp0 := min 72 (126 - 6 * (3 + rMin))
  if maxSp0 < 14 + pdA || 100 < ruBase then false else
  let cap0 := min (if r0 == 6 || 0 < p0 then 8 else 9) (11 - 2 * td0)
  let cap1 := min (if r1 == 6 || 0 < p1 then 8 else 9) (11 - 2 * td1)
  let cap2 := min (if r2 == 6 || 0 < p2 then 8 else 9) (11 - 2 * td2)
  let cap3 := min (if r3 == 6 || 0 < p3 then 8 else 9) (11 - 2 * td3)
  let cap4 := min (if r4 == 6 || 0 < p4 then 8 else 9) (11 - 2 * td4)
  let ma0 := cap0 - r0; let ma1 := cap1 - r1; let ma2 := cap2 - r2; let ma3 := cap3 - r3; let ma4 := cap4 - r4
  let uHi0 := min 7 ((11 - r0 + ma0) / 2); let uHi1 := min 7 ((11 - r1 + ma1) / 2)
  let uHi2 := min 7 ((11 - r2 + ma2) / 2); let uHi3 := min 7 ((11 - r3 + ma3) / 2); let uHi4 := min 7 ((11 - r4 + ma4) / 2)
  let mf0 := if !bit bm 0 then 4 else p0; let mf1 := if !bit bm 1 then 4 else p1
  if uHi0 < bp0 + mf0 || uHi1 < bp1 + mf1 || uHi2 < bp2 + p2 || uHi3 < bp3 + p3 || uHi4 < bp4 + p4 then false else
  if (b0 && uHi0 + uHi1 < 7) || (b1 && uHi0 + uHi2 < 7) || (b2 && uHi0 + uHi3 < 7) || (b3 && uHi0 + uHi4 < 7) ||
     (b4 && uHi1 + uHi2 < 7) || (b5 && uHi1 + uHi3 < 7) || (b6 && uHi1 + uHi4 < 7) || (b8 && uHi2 + uHi4 < 7) || (b9 && uHi3 + uHi4 < 7) then false else
  let na0b := max (1 + p0) (2 * (bp0 + mf0) + r0 - 11); let na1b := max (1 + p1) (2 * (bp1 + mf1) + r1 - 11)
  let spBm := 14 + pdA + (na0b - (1 + p0)) + (na1b - (1 + p1))
  if ma0 < na0b || ma1 < na1b || maxSp0 < spBm then false else
  let mt0 := min (4 - p0) ((11 - r0 - bp0 - td0 - p0) / 2)
  let mt1 := min (4 - p1) ((11 - r1 - bp1 - td1 - p1) / 2)
  let mt2 := min (4 - p2) ((11 - r2 - bp2 - td2 - p2) / 2)
  let mt3 := min (4 - p3) ((11 - r3 - bp3 - td3 - p3) / 2)
  let mt4 := min (4 - p4) ((11 - r4 - bp4 - td4 - p4) / 2)
  let sumMt0 := mt0 + mt1 + mt2 + mt3 + mt4
  if (24 - P + sumMt0) / 3 < rMin then false else
  let mx0 := min 3 (uHi0 - mf0); let mx1 := min 3 (uHi1 - mf1)
  let mx2 := min 3 (uHi2 - p2); let mx3 := min 3 (uHi3 - p3); let mx4 := min 3 (uHi4 - p4)
  let mx0' := min mx0 (11 - r0 - td0 - p0); let mx1' := min mx1 (11 - r1 - td1 - p1)
  let mx2' := min mx2 (11 - r2 - td2 - p2); let mx3' := min mx3 (11 - r3 - td3 - p3); let mx4' := min mx4 (11 - r4 - td4 - p4)
  let maxRsm := min ((24 - P + sumMt0) / 3) 12
  let okV := fun c bu bp mx r td p => let mp := if bit bu c then bp else bp + 1; mp <= mx && r + mp + td + p <= 10
  let ok0d := !bit m0 4 && okV 0 bu4 bp4 mx4 r4 td4 p4 && ((!bit m0 2 && e24 && okV 0 bu2 bp2 mx2 r2 td2 p2) || (!bit m0 3 && e34 && okV 0 bu3 bp3 mx3 r3 td3 p3))
  let ok1d := !bit m1 4 && okV 1 bu4 bp4 mx4 r4 td4 p4 && ((!bit m1 2 && e24 && okV 1 bu2 bp2 mx2 r2 td2 p2) || (!bit m1 3 && e34 && okV 1 bu3 bp3 mx3 r3 td3 p3))
  if !(ok0d || ok1d) then false else
  evalC2_3 (bT2c2_ex false (!bit m0 1 && okV 0 bu1 bp1 mx1 r1 td1 p1) (!bit m0 2 && okV 0 bu2 bp2 mx2 r2 td2 p2) (!bit m0 3 && okV 0 bu3 bp3 mx3 r3 td3 p3) (!bit m0 4 && okV 0 bu4 bp4 mx4 r4 td4 p4) e01 e02 e03 e04 e12 e13 e14 e24 e34) fun c20 =>
  evalC2_3 (bT2c2_ex (!bit m1 0 && okV 1 bu0 bp0 mx0 r0 td0 p0) false (!bit m1 2 && okV 1 bu2 bp2 mx2 r2 td2 p2) (!bit m1 3 && okV 1 bu3 bp3 mx3 r3 td3 p3) (!bit m1 4 && okV 1 bu4 bp4 mx4 r4 td4 p4) e01 e02 e03 e04 e12 e13 e14 e24 e34) fun c21 =>
  evalC2_3 (bT2c2_ex (okV 2 bu0 bp0 mx0 r0 td0 p0) (okV 2 bu1 bp1 mx1 r1 td1 p1) false false (okV 2 bu4 bp4 mx4 r4 td4 p4) e01 e02 e03 e04 e12 e13 e14 e24 e34) fun c22 =>
  aR 0 7 fun csz2 =>
    if !((bit csz2 0 && ok0d) || (bit csz2 1 && ok1d)) then false else
    let badC := !bit csz2 2 && ((!bit csz2 0 && pop5 (and5 m0 12) == 0) || (!bit csz2 1 && pop5 (and5 m1 12) == 0))
    let exT := pop3F csz2
    let c2ExL := (if bit csz2 0 then c20 else 0) + (if bit csz2 1 then c21 else 0) + (if bit csz2 2 then c22 else 0)
    let rMinN := if !bit csz2 2 then minR2 (_c2B + c2ExL) P else minR3 (_c2B + c2ExL) P
    if badC || 13 < 3 + exT + rMinN || maxRsm < rMinN then false else
    let maxSp := min 72 (126 - 6 * (3 + exT + rMinN))
    if maxSp < spBm then false else
    anySup3M bu0 mx0' fun u0 =>
      let ru0 := ruBase + (pop3F u0 - bp0)
      if 100 < ru0 then false else
      let na0 := max (1 + p0 + pop3F (diff3F (diff3F u0 bu0) csz2)) (2 * (pop3F u0 + mf0) + r0 - 11)
      let uh0 := min (4 + pop3F u0) uHi0
      if ma0 < na0 || uh0 < pop3F u0 + mf0 then false else
      let pdU0 := 14 + pdA + (na0 - (1 + p0))
      if maxSp < pdU0 then false else
      let req1 := if b0 then or3F bu1 (7 - u0) else bu1
      anySup3M req1 mx1' fun u1 =>
        let ru1 := ru0 + (pop3F u1 - bp1)
        if 100 < ru1 then false else
        let na1 := max (1 + p1 + pop3F (diff3F (diff3F u1 bu1) csz2)) (2 * (pop3F u1 + mf1) + r1 - 11)
        let uh1 := min (4 + pop3F u1) uHi1
        if ma1 < na1 || uh1 < pop3F u1 + mf1 || (b0 && uh0 + uh1 < 7 + popAnd3 u0 u1) then false else
        let pdU1 := pdU0 + (na1 - (1 + p1))
        if maxSp < pdU1 then false else
        let req2a := if b1 then or3F bu2 (7 - u0) else bu2
        let req2 := if b4 then or3F req2a (7 - u1) else req2a
        anySup3M req2 mx2' fun u2 =>
          let ru2 := ru1 + (pop3F u2 - bp2)
          if 100 < ru2 then false else
          let na2 := max (p2 + pop3F (diff3F (diff3F u2 bu2) csz2)) (2 * (pop3F u2 + p2) + r2 - 11)
          let uh2 := min (4 + pop3F u2) uHi2
          if ma2 < na2 || uh2 < pop3F u2 + p2 || (b1 && uh0 + uh2 < 7 + popAnd3 u0 u2) || (b4 && uh1 + uh2 < 7 + popAnd3 u1 u2) then false else
          let pdU2 := pdU1 + (na2 - p2)
          if maxSp < pdU2 then false else
          let req3a := if b2 then or3F bu3 (7 - u0) else bu3
          let req3 := if b5 then or3F req3a (7 - u1) else req3a
          anySup3M req3 mx3' fun u3 =>
            let ru3 := ru2 + (pop3F u3 - bp3)
            if 100 < ru3 then false else
            let na3 := max (p3 + pop3F (diff3F (diff3F u3 bu3) csz2)) (2 * (pop3F u3 + p3) + r3 - 11)
            let uh3 := min (4 + pop3F u3) uHi3
            if ma3 < na3 || uh3 < pop3F u3 + p3 || (b2 && uh0 + uh3 < 7 + popAnd3 u0 u3) || (b5 && uh1 + uh3 < 7 + popAnd3 u1 u3) then false else
            let pdU3 := pdU2 + (na3 - p3)
            if maxSp < pdU3 then false else
            let req4a := if b3 then or3F bu4 (7 - u0) else bu4
            let req4b := if b6 then or3F req4a (7 - u1) else req4a
            let req4c := if b8 then or3F req4b (7 - u2) else req4b
            let req4 := if b9 then or3F req4c (7 - u3) else req4c
            anySup3M req4 mx4' fun u4 =>
              let ru4 := ru3 + (pop3F u4 - bp4)
              if 100 < ru4 then false else
              let na4 := max (p4 + pop3F (diff3F (diff3F u4 bu4) csz2)) (2 * (pop3F u4 + p4) + r4 - 11)
              let uh4 := min (4 + pop3F u4) uHi4
              if ma4 < na4 || uh4 < pop3F u4 + p4 || (b3 && uh0 + uh4 < 7 + popAnd3 u0 u4) || (b6 && uh1 + uh4 < 7 + popAnd3 u1 u4) || (b8 && uh2 + uh4 < 7 + popAnd3 u2 u4) || (b9 && uh3 + uh4 < 7 + popAnd3 u3 u4) then false else
              let sp := pdU3 + (na4 - p4)
              if maxSp < sp then false else
              cuF_ex m0 m1 bm csz2 exT P tMin0 tMin1 hb
                p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 nw0 nw1 nw2 nw3 nw4 td0 td1 td2 td3 td4
                ma0 ma1 ma2 ma3 ma4 bu0 bu1 bu2 bu3 bu4 u0 u1 u2 u3 u4 sp e01 e02 e03 e04 e12 e13 e14 e24 e34

private def ceF2_diff (b0 b1 : Bool) (m0 m1 forb td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 buPopSum
    p0 p1 p2 p3 p4 P bm na0b na1b tMin0 tMin1 ttMin covBm c2B rMin maxSpAll : Nat) : Bool :=
  let s0 := decide (0 < p0); let s1 := decide (0 < p1); let s2 := decide (0 < p2); let s3 := decide (0 < p3); let s4 := decide (0 < p4)
  let bp0 := pop3F bu0; let bp1 := pop3F bu1; let bp2 := pop3F bu2; let bp3 := pop3F bu3; let bp4 := pop3F bu4
  let extraBm := (na0b - (1 + p0)) + (na1b - (1 + p1))
  let f0 := bit forb 0; let f1 := bit forb 1; let f2 := bit forb 2; let f3 := bit forb 3; let f4 := bit forb 4; let f5 := bit forb 5; let f6 := bit forb 6; let f8 := bit forb 8; let f9 := bit forb 9
  anyF f2 fun b2 => anyF f3 fun b3 => anyF f4 fun b4 => anyF f5 fun b5 =>
  anyF f6 fun b6 => anyF f8 fun b8 => anyF f9 fun b9 =>
    let e24 := !(b8 || f8); let e34 := !(b9 || f9)
    if !((!bit m0 4 && ((!bit m0 2 && e24) || (!bit m0 3 && e34))) || (!bit m1 4 && ((!bit m1 2 && e24) || (!bit m1 3 && e34)))) then false else
    let e0 := b2n b0 + b2n b1 + b2n b2 + b2n b3
    let e1 := b2n b0 + b2n b4 + b2n b5 + b2n b6
    let e2 := b2n b1 + b2n b4 + b2n b8
    let e3 := b2n b2 + b2n b5 + b2n b9
    let e4 := b2n b3 + b2n b6 + b2n b8 + b2n b9
    let sr := (if s0 then 10 - e0 else e0) + (if s1 then 10 - e1 else e1) + (if s2 then 10 - e2 else e2) + (if s3 then 10 - e3 else e3) + (if s4 then 10 - e4 else e4)
    let eRYW_e := (if s0 then 5 - e0 else 0) + (if s1 then 5 - e1 else 0) + (if s2 then 5 - e2 else 0) + (if s3 then 5 - e3 else 0) + (if s4 then 5 - e4 else 0)
    let sp_e := 14 + sr + 2 + 2 * P + extraBm
    let ru_e := 39 + ttMin + sr + buPopSum + P
    if maxSpAll < sp_e || 100 < ru_e || 12 + P < eRYW_e + ttMin + covBm then false else
    aR (if s0 then 5 else e0) (if s0 then 6 else e0) fun r0 =>
      if !vW td0 0 bp0 e0 1 p0 r0 then false else
      aR (if s1 then 5 else e1) (if s1 then 6 else e1) fun r1 =>
        if !vW td1 0 bp1 e1 1 p1 r1 then false else
        aR (if s2 then 5 else e2) (if s2 then 6 else e2) fun r2 =>
          if !vW td2 0 bp2 e2 0 p2 r2 then false else
          aR (if s3 then 5 else e3) (if s3 then 6 else e3) fun r3 =>
            if !vW td3 0 bp3 e3 0 p3 r3 then false else
            aR (if s4 then 5 else e4) (if s4 then 6 else e4) fun r4 =>
              if !vW td4 0 bp4 e4 0 p4 r4 then false else
              clF_diff m0 m1 bm P tMin0 tMin1 ttMin c2B covBm rMin
                td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 e0 e1 e2 e3 e4
                b0 b1 b2 b3 b4 b5 b6 b8 b9 (!(b0 || f0)) (!(b1 || f1)) (!(b2 || f2)) (!(b3 || f3)) (!(b4 || f4)) (!(b5 || f5)) (!(b6 || f6)) e24 e34

private def ceF_diff (m0 m1 forb td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 buPopSum
    p0 p1 p2 p3 p4 P bm na0b na1b tMin0 tMin1 ttMin covBm c2B rMin maxSpAll : Nat) : Bool :=
  anyF (bit forb 0) fun b0 => anyF (bit forb 1) fun b1 =>
    ceF2_diff b0 b1 m0 m1 forb td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 buPopSum
      p0 p1 p2 p3 p4 P bm na0b na1b tMin0 tMin1 ttMin covBm c2B rMin maxSpAll

private def cU_ex (m0 m1 ew badE bm csz2 : Nat)
    (p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 : Nat)
    (u0 u1 u2 u3 u4 : Nat) : Bool :=
  let bu0 := 1 + b2n (bit m1 0) * 2
  let bu1 := 2 + b2n (bit m0 1)
  let bu2 := 4 + b2n (bit m0 2) + b2n (bit m1 2) * 2
  let bu3 := 4 + b2n (bit m0 3) + b2n (bit m1 3) * 2
  let bu4 := b2n (bit m0 4) + b2n (bit m1 4) * 2
  let td0 := b2n (bit m1 0)
  let td1 := b2n (bit m0 1)
  let td2 := 1 + b2n (bit m0 2) + b2n (bit m1 2)
  let td3 := 1 + b2n (bit m0 3) + b2n (bit m1 3)
  let td4 := b2n (bit m0 4) + b2n (bit m1 4)
  let mf0 := if !bit bm 0 then 4 else p0
  let mf1 := if !bit bm 1 then 4 else p1
  let mf2 := p2; let mf3 := p3; let mf4 := p4
  let cap0 := min (if r0 == 6 || 0 < p0 then 8 else 9) (11 - 2 * td0)
  let cap1 := min (if r1 == 6 || 0 < p1 then 8 else 9) (11 - 2 * td1)
  let cap2 := min (if r2 == 6 || 0 < p2 then 8 else 9) (11 - 2 * td2)
  let cap3 := min (if r3 == 6 || 0 < p3 then 8 else 9) (11 - 2 * td3)
  let cap4 := min (if r4 == 6 || 0 < p4 then 8 else 9) (11 - 2 * td4)
  let ma0 := cap0 - r0; let ma1 := cap1 - r1; let ma2 := cap2 - r2; let ma3 := cap3 - r3; let ma4 := cap4 - r4
  let fA0 := pop3 (diff3 (diff3 u0 bu0) csz2)
  let fA1 := pop3 (diff3 (diff3 u1 bu1) csz2)
  let fA2 := pop3 (diff3 (diff3 u2 bu2) csz2)
  let fA3 := pop3 (diff3 (diff3 u3 bu3) csz2)
  let fA4 := pop3 (diff3 (diff3 u4 bu4) csz2)
  let uM0 := pop3 u0 + mf0; let uM1 := pop3 u1 + mf1
  let uM2 := pop3 u2 + mf2; let uM3 := pop3 u3 + mf3; let uM4 := pop3 u4 + mf4
  let na0 := max (1 + p0 + fA0) (2 * uM0 + r0 - 11)
  let na1 := max (1 + p1 + fA1) (2 * uM1 + r1 - 11)
  let na2 := max (p2 + fA2) (2 * uM2 + r2 - 11)
  let na3 := max (p3 + fA3) (2 * uM3 + r3 - 11)
  let na4 := max (p4 + fA4) (2 * uM4 + r4 - 11)
  let uh0 := min 7 (min (4 + pop3 u0) ((11 - r0 + ma0) / 2))
  let uh1 := min 7 (min (4 + pop3 u1) ((11 - r1 + ma1) / 2))
  let uh2 := min 7 (min (4 + pop3 u2) ((11 - r2 + ma2) / 2))
  let uh3 := min 7 (min (4 + pop3 u3) ((11 - r3 + ma3) / 2))
  let uh4 := min 7 (min (4 + pop3 u4) ((11 - r4 + ma4) / 2))
  let okU :=
    sub3 bu0 u0 && sub3 bu1 u1 && sub3 bu2 u2 && sub3 bu3 u3 && sub3 bu4 u4 &&
    na0 <= ma0 && na1 <= ma1 && na2 <= ma2 && na3 <= ma3 && na4 <= ma4 &&
    uM0 <= uh0 && uM1 <= uh1 && uM2 <= uh2 && uM3 <= uh3 && uM4 <= uh4 &&
    r0 + pop3 u0 + td0 + p0 <= 11 && r1 + pop3 u1 + td1 + p1 <= 11 &&
    r2 + pop3 u2 + td2 + p2 <= 11 && r3 + pop3 u3 + td3 + p3 <= 11 &&
    r4 + pop3 u4 + td4 + p4 <= 11
  let okE :=
    (!bit ew 0 || (or3 u0 u1 == 7 && 7 + pop3 (and3 u0 u1) <= uh0 + uh1)) &&
    (!bit ew 1 || (or3 u0 u2 == 7 && 7 + pop3 (and3 u0 u2) <= uh0 + uh2)) &&
    (!bit ew 2 || (or3 u0 u3 == 7 && 7 + pop3 (and3 u0 u3) <= uh0 + uh3)) &&
    (!bit ew 3 || (or3 u0 u4 == 7 && 7 + pop3 (and3 u0 u4) <= uh0 + uh4)) &&
    (!bit ew 4 || (or3 u1 u2 == 7 && 7 + pop3 (and3 u1 u2) <= uh1 + uh2)) &&
    (!bit ew 5 || (or3 u1 u3 == 7 && 7 + pop3 (and3 u1 u3) <= uh1 + uh3)) &&
    (!bit ew 6 || (or3 u1 u4 == 7 && 7 + pop3 (and3 u1 u4) <= uh1 + uh4)) &&
    (!bit ew 7 || (or3 u2 u3 == 7 && 7 + pop3 (and3 u2 u3) <= uh2 + uh3)) &&
    (!bit ew 8 || (or3 u2 u4 == 7 && 7 + pop3 (and3 u2 u4) <= uh2 + uh4)) &&
    (!bit ew 9 || (or3 u3 u4 == 7 && 7 + pop3 (and3 u3 u4) <= uh3 + uh4))
  if !okU || !okE then false
  else
    let e0 := degW ew 0; let e1 := degW ew 1; let e2 := degW ew 2; let e3 := degW ew 3; let e4 := degW ew 4
    let nw0 := r0 - e0; let nw1 := r1 - e1; let nw2 := r2 - e2; let nw3 := r3 - e3; let nw4 := r4 - e4
    let eRYW := nw0 + nw1 + nw2 + nw3 + nw4
    let P := p0 + p1 + p2 + p3 + p4
    let sp := 14 + (r0 + na0 + nw0 + p0) + (r1 + na1 + nw1 + p1) + (r2 + na2 + nw2 + p2) +
                   (r3 + na3 + nw3 + p3) + (r4 + na4 + nw4 + p4)
    if 72 < sp then false
    else
      let rem0 := 11 - r0 - pop3 u0 - td0 - p0
      let rem1 := 11 - r1 - pop3 u1 - td1 - p1
      let rem2 := 11 - r2 - pop3 u2 - td2 - p2
      let rem3 := 11 - r3 - pop3 u3 - td3 - p3
      let rem4 := 11 - r4 - pop3 u4 - td4 - p4
      let mt0 := min (4 - p0) (rem0 / 2)
      let mt1 := min (4 - p1) (rem1 / 2)
      let mt2 := min (4 - p2) (rem2 / 2)
      let mt3 := min (4 - p3) (rem3 / 2)
      let mt4 := min (4 - p4) (rem4 / 2)
      let sumMt := mt0 + mt1 + mt2 + mt3 + mt4
      let blkW := b2n (mt0 == 0) + b2n (mt1 == 0) * 2 + b2n (mt2 == 0) * 4 + b2n (mt3 == 0) * 8 + b2n (mt4 == 0) * 16
      let wm := fun c excl =>
        b2n (!bit excl 0 && bit u0 c && 1 <= rem0) +
        b2n (!bit excl 1 && bit u1 c && 1 <= rem1) * 2 +
        b2n (!bit excl 2 && bit u2 c && 1 <= rem2) * 4 +
        b2n (!bit excl 3 && bit u3 c && 1 <= rem3) * 8 +
        b2n (!bit excl 4 && bit u4 c && 1 <= rem4) * 16
      let t2_0 := if bit csz2 0 then bT2_ex (wm 0 (m0 + (if bit m0 0 then 0 else 1))) badE else 0
      let t2_1 := if bit csz2 1 then bT2_ex (wm 1 (m1 + (if bit m1 1 then 0 else 2))) badE else 0
      let t2_2 := if bit csz2 2 then bT2_ex (wm 2 12) badE else 0
      let c2Ex := c2 t2_0 + c2 t2_1 + c2 t2_2
      let maxT2 := min 13 ((126 - sp) / 6)
      let exT := pop3 csz2
      if maxT2 < 7 || maxT2 < 3 + exT then false
      else
        let maxR2 := min (maxT2 - 3 - exT) (min ((24 - P + sumMt) / 3) 12)
        if maxR2 < 4 then false
        else
          let nv0 := nw0 + (if r0 == 5 then p0 else 0)
          let nv1 := nw1 + (if r1 == 5 then p1 else 0)
          let nv2 := nw2 + (if r2 == 5 then p2 else 0)
          let nv3 := nw3 + (if r3 == 5 then p3 else 0)
          let nv4 := nw4 + (if r4 == 5 then p4 else 0)
          let req := fun c init =>
            let r := init
            let r := if !bit u0 c then max r nv0 else r
            let r := if !bit u1 c then max r nv1 else r
            let r := if !bit u2 c then max r nv2 else r
            let r := if !bit u3 c then max r nv3 else r
            if !bit u4 c then max r nv4 else r
          let req0 := req 0 (if bit bm 0 then 6 else 0)
          let req1 := req 1 (if bit bm 1 then 6 else 0)
          let req2 := req 2 0
          let sl0 := min (ma0 - 1 - p0) (6 - (nw0 + p0))
          let sl1 := min (ma1 - 1 - p1) (6 - (nw1 + p1))
          let sl2 := min (ma2 - p2) (6 - (nw2 + p2))
          let sl3 := min (ma3 - p3) (6 - (nw3 + p3))
          let sl4 := min (ma4 - p4) (6 - (nw4 + p4))
          let totSl := sl0 + sl1 + sl2 + sl3 + sl4
          let aCapC := fun c =>
            b2n (0 < sl0 && !bit bu0 c && bit u0 c) +
            b2n (0 < sl1 && !bit bu1 c && bit u1 c) +
            b2n (0 < sl2 && !bit bu2 c && bit u2 c) +
            b2n (0 < sl3 && !bit bu3 c && bit u3 c) +
            b2n (0 < sl4 && !bit bu4 c && bit u4 c)
          let aCap0 := aCapC 0; let aCap1 := aCapC 1; let aCap2 := aCapC 2
          let sA := min totSl (aCap0 + aCap1 + aCap2)
          let hb := 12 + P - eRYW
          let tMin0 := 3 - pop5 m0
          let tMin1 := 3 - pop5 m1
          aR tMin0 (4 - pop5 m0) fun t0 =>
            aR tMin1 (4 - pop5 m1) fun t1 =>
              let mc2 :=
                !bit csz2 2 ||
                (!bit csz2 0 && pop5 m0 + t0 - pop5 (and5 m0 blkW) <= 2) ||
                (!bit csz2 1 && pop5 m1 + t1 - pop5 (and5 m1 blkW) <= 2)
              let dpv := if mc2 then tbl4_2 P (min maxR2 8) else tbl4_3 P maxR2
              let usedC2 := c2 t0 + c2 t1 + c2Ex + dpv
              let remQ := 15 - usedC2
              let c0m := max req0 (t0 + t2_0)
              let c1m := max req1 (t1 + t2_1)
              let c2m := max req2 t2_2
              let tt := t0 + t1 + t2_0 + t2_1 + t2_2
              let covMin := c0m + c1m + c2m
              let qNeed :=
                (if !bit csz2 0 && t0 + aCap0 < req0 then (req0 - t0 - aCap0 + 1) / 2 else 0) +
                (if !bit csz2 1 && t1 + aCap1 < req1 then (req1 - t1 - aCap1 + 1) / 2 else 0) +
                (if !bit csz2 2 && aCap2 < req2 then (req2 - aCap2 + 1) / 2 else 0)
              decide (usedC2 <= 15 && c0m <= 6 && c1m <= 6 && c2m <= 6 &&
                tt + covMin <= hb && 2 * covMin <= hb + sA + 2 * remQ && qNeed <= remQ)

private def cm01_diff (m0 m1 p0 p1 : Nat) : Bool :=
  if bit m0 4 && bit m1 4 then false else
  let t0 := 3 - pop5 m0; let t1 := 3 - pop5 m1; let ttMin := t0 + t1; let c2B := c2 t0 + c2 t1
  let forb := or10 (mF 12) (or10 (mF m0) (mF m1))
  let fd0 := fD forb 0; let fd1 := fD forb 1; let fd2 := fD forb 2
  let fd3 := fD forb 3; let fd4 := fD forb 4
  let td0 := b2n (bit m1 0); let td1 := b2n (bit m0 1)
  let td2 := 1 + b2n (bit m0 2) + b2n (bit m1 2)
  let td3 := 1 + b2n (bit m0 3) + b2n (bit m1 3)
  let td4 := b2n (bit m0 4) + b2n (bit m1 4)
  let bu0 := 1 + b2n (bit m1 0) * 2
  let bu1 := 2 + b2n (bit m0 1)
  let bu2 := 4 + b2n (bit m0 2) + b2n (bit m1 2) * 2
  let bu3 := 4 + b2n (bit m0 3) + b2n (bit m1 3) * 2
  let bu4 := b2n (bit m0 4) + b2n (bit m1 4) * 2
  let bp0 := pop3 bu0; let bp1 := pop3 bu1; let bp2 := pop3 bu2; let bp3 := pop3 bu3; let bp4 := pop3 bu4
  let buPopSum := bp0 + bp1 + bp2 + bp3 + bp4
  let minExT := if pop5 (and5 m0 12) == 0 && pop5 (and5 m1 12) == 0 then 1
                else if pop5 (and5 m0 12) == 0 || pop5 (and5 m1 12) == 0 then 1 else 0
  let mp0 := mpr td0 0 fd0 1; let mp1 := mpr td1 0 fd1 1
  let mp2 := mpr td2 0 fd2 0; let mp3 := mpr td3 0 fd3 0; let mp4 := mpr td4 0 fd4 0
  if mp0 < p0 then false else
    if !vrW td0 0 bp0 fd0 1 p0 then false else
    if mp1 < p1 then false else
      if !vrW td1 0 bp1 fd1 1 p1 then false else
      aR 0 mp2 fun p2 =>
        if !vrW td2 0 bp2 fd2 0 p2 then false else
        aR 0 mp3 fun p3 =>
          if !vrW td3 0 bp3 fd3 0 p3 then false else
          aR 0 mp4 fun p4 =>
            if !vrW td4 0 bp4 fd4 0 p4 then false else
            let P := p0 + p1 + p2 + p3 + p4
            if 16 < P then false else
            let rMin := minR3 c2B P
            if 13 < 3 + minExT + rMin then false else
            let maxSpAll := min 72 (126 - 6 * (3 + minExT + rMin))
            let s0 := decide (0 < p0); let s1 := decide (0 < p1); let s2 := decide (0 < p2)
            let s3 := decide (0 < p3); let s4 := decide (0 < p4)
            let cntS := b2n s0 + b2n s1 + b2n s2 + b2n s3 + b2n s4
            let freeInS :=
              b2n (s0 && s1 && !bit forb 0) + b2n (s0 && s2 && !bit forb 1) +
              b2n (s0 && s3 && !bit forb 2) + b2n (s0 && s4 && !bit forb 3) +
              b2n (s1 && s2 && !bit forb 4) + b2n (s1 && s3 && !bit forb 5) +
              b2n (s1 && s4 && !bit forb 6) + b2n (s2 && s4 && !bit forb 8) +
              b2n (s3 && s4 && !bit forb 9)
            let eRYW_lo :=
              (if s0 then 5 - fd0 else 0) + (if s1 then 5 - fd1 else 0) +
              (if s2 then 5 - fd2 else 0) + (if s3 then 5 - fd3 else 0) + (if s4 then 5 - fd4 else 0)
            let sumRNw := max (10 * cntS - 2 * freeInS) (5 * cntS + eRYW_lo)
            let pdA_lo := sumRNw + 2 + 2 * P
            let ruA_lo := sumRNw + buPopSum + P
            if maxSpAll < 14 + pdA_lo || 100 < 39 + ttMin + ruA_lo || 12 + P < eRYW_lo + 2 * ttMin then false else
            let r0m := if s0 then 5 else 0; let r1m := if s1 then 5 else 0
            let r2m := if s2 then 5 else 0; let r3m := if s3 then 5 else 0; let r4m := if s4 then 5 else 0
            let mtSum :=
              min (4 - p0) ((11 - r0m - bp0 - td0 - p0) / 2) +
              min (4 - p1) ((11 - r1m - bp1 - td1 - p1) / 2) +
              min (4 - p2) ((11 - r2m - bp2 - td2 - p2) / 2) +
              min (4 - p3) ((11 - r3m - bp3 - td3 - p3) / 2) +
              min (4 - p4) ((11 - r4m - bp4 - td4 - p4) / 2)
            if (24 - P + mtSum) / 3 < rMin then false else
            let cap0 := min (if s0 then 8 else 9) (11 - 2 * td0)
            let cap1 := min (if s1 then 8 else 9) (11 - 2 * td1)
            let ma0 := cap0 - r0m; let ma1 := cap1 - r1m
            let uHi0 := min 7 ((11 - r0m + ma0) / 2); let uHi1 := min 7 ((11 - r1m + ma1) / 2)
            aR 0 3 fun bm =>
              let mf0 := if !bit bm 0 then 4 else p0; let mf1 := if !bit bm 1 then 4 else p1
              if uHi0 < bp0 + mf0 || uHi1 < bp1 + mf1 then false else
              let na0b := max (1 + p0) (2 * (bp0 + mf0) + r0m - 11)
              let na1b := max (1 + p1) (2 * (bp1 + mf1) + r1m - 11)
              let covBm := (if bit bm 0 then 6 else t0) + (if bit bm 1 then 6 else t1)
              let spBm := 14 + pdA_lo + (na0b - (1 + p0)) + (na1b - (1 + p1))
              if ma0 < na0b || ma1 < na1b || 12 + P < eRYW_lo + ttMin + covBm || maxSpAll < spBm then false else
              ceF_diff m0 m1 forb td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 buPopSum
                p0 p1 p2 p3 p4 P bm na0b na1b t0 t1 ttMin covBm c2B rMin maxSpAll

private def wmOf (m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 c excl : Nat) : Nat :=
  let td0 := b2n (bit m1 0); let td1 := b2n (bit m0 1)
  let td2 := 1 + b2n (bit m0 2) + b2n (bit m1 2)
  let td3 := 1 + b2n (bit m0 3) + b2n (bit m1 3)
  let td4 := b2n (bit m0 4) + b2n (bit m1 4)
  let rem0 := 11 - r0 - pop3 u0 - td0 - p0
  let rem1 := 11 - r1 - pop3 u1 - td1 - p1
  let rem2 := 11 - r2 - pop3 u2 - td2 - p2
  let rem3 := 11 - r3 - pop3 u3 - td3 - p3
  let rem4 := 11 - r4 - pop3 u4 - td4 - p4
  b2n (!bit excl 0 && bit u0 c && 1 <= rem0) +
  b2n (!bit excl 1 && bit u1 c && 1 <= rem1) * 2 +
  b2n (!bit excl 2 && bit u2 c && 1 <= rem2) * 4 +
  b2n (!bit excl 3 && bit u3 c && 1 <= rem3) * 8 +
  b2n (!bit excl 4 && bit u4 c && 1 <= rem4) * 16

private def CutmDiffProp : Prop :=
  ∀ (hDp : DpB13Ok)
   {m0 m1 e9 bm csz2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 : Nat}
   (he9 : e9 <= 511) (h7 : bit (ewOf9 e9) 7 = false)
   (hdisj : d10 (ewOf9 e9) (or10 (mF 12) (or10 (mF m0) (mF m1))) = true)
   (hP16 : p0 + p1 + p2 + p3 + p4 <= 16)
   (hp0 : p0 <= mp0 (b2n (bit m1 0)) 0 (degW (ewOf9 e9) 0) 1)
   (hp1 : p1 <= mp0 (b2n (bit m0 1)) 0 (degW (ewOf9 e9) 1) 1)
   (hp2 : p2 <= mp0 (1 + b2n (bit m0 2) + b2n (bit m1 2)) 0 (degW (ewOf9 e9) 2) 0)
   (hp3 : p3 <= mp0 (1 + b2n (bit m0 3) + b2n (bit m1 3)) 0 (degW (ewOf9 e9) 3) 0)
   (hp4 : p4 <= mp0 (b2n (bit m0 4) + b2n (bit m1 4)) 0 (degW (ewOf9 e9) 4) 0)
   (hr0 : (if 0 < p0 then 5 else degW (ewOf9 e9) 0) <= r0 ∧ r0 <= (if 0 < p0 then 6 else degW (ewOf9 e9) 0))
   (hr1 : (if 0 < p1 then 5 else degW (ewOf9 e9) 1) <= r1 ∧ r1 <= (if 0 < p1 then 6 else degW (ewOf9 e9) 1))
   (hr2 : (if 0 < p2 then 5 else degW (ewOf9 e9) 2) <= r2 ∧ r2 <= (if 0 < p2 then 6 else degW (ewOf9 e9) 2))
   (hr3 : (if 0 < p3 then 5 else degW (ewOf9 e9) 3) <= r3 ∧ r3 <= (if 0 < p3 then 6 else degW (ewOf9 e9) 3))
   (hr4 : (if 0 < p4 then 5 else degW (ewOf9 e9) 4) <= r4 ∧ r4 <= (if 0 < p4 then 6 else degW (ewOf9 e9) 4))
   (hv0 : vW (b2n (bit m1 0)) 0 (pop3 (1 + b2n (bit m1 0) * 2)) (degW (ewOf9 e9) 0) 1 p0 r0 = true)
   (hv1 : vW (b2n (bit m0 1)) 0 (pop3 (2 + b2n (bit m0 1))) (degW (ewOf9 e9) 1) 1 p1 r1 = true)
   (hv2 : vW (1 + b2n (bit m0 2) + b2n (bit m1 2)) 0 (pop3 (4 + b2n (bit m0 2) + b2n (bit m1 2) * 2)) (degW (ewOf9 e9) 2) 0 p2 r2 = true)
   (hv3 : vW (1 + b2n (bit m0 3) + b2n (bit m1 3)) 0 (pop3 (4 + b2n (bit m0 3) + b2n (bit m1 3) * 2)) (degW (ewOf9 e9) 3) 0 p3 r3 = true)
   (hv4 : vW (b2n (bit m0 4) + b2n (bit m1 4)) 0 (pop3 (b2n (bit m0 4) + b2n (bit m1 4) * 2)) (degW (ewOf9 e9) 4) 0 p4 r4 = true)
   (_h25 : (r0 - degW (ewOf9 e9) 0) + (r1 - degW (ewOf9 e9) 1) + (r2 - degW (ewOf9 e9) 2) + (r3 - degW (ewOf9 e9) 3) + (r4 - degW (ewOf9 e9) 4) <=
     12 + (p0 + p1 + p2 + p3 + p4))
   (_h92 : 39 + (3 - pop5 m0 + (3 - pop5 m1)) +
     (r0 + pop3 u0 + p0 + (r0 - degW (ewOf9 e9) 0)) + (r1 + pop3 u1 + p1 + (r1 - degW (ewOf9 e9) 1)) +
     (r2 + pop3 u2 + p2 + (r2 - degW (ewOf9 e9) 2)) + (r3 + pop3 u3 + p3 + (r3 - degW (ewOf9 e9) 3)) +
     (r4 + pop3 u4 + p4 + (r4 - degW (ewOf9 e9) 4)) <= 100)
   (hbm : bm <= 3) (hcsz2 : csz2 <= 7)
   (hbadC : (!bit csz2 2 && ((!bit csz2 0 && pop5 (and5 m0 12) == 0) || (!bit csz2 1 && pop5 (and5 m1 12) == 0))) = false)
   (hu0 : u0 <= 7) (hu1 : u1 <= 7) (hu2 : u2 <= 7) (hu3 : u3 <= 7) (hu4 : u4 <= 7)
   (hUm : cU_ex m0 m1 (ewOf9 e9) (or10 (ewOf9 e9) (or10 (mF 12) (or10 (mF m0) (mF m1)))) bm csz2
     p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 = true)
   (hdiff :
     let badE := or10 (ewOf9 e9) (or10 (mF 12) (or10 (mF m0) (mF m1)))
     (bit csz2 0 = true ∧
       bT2_ex (wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 0 (m0 + (if bit m0 0 then 0 else 1))) badE ≠
       bT2 (wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 0 (m0 + (if bit m0 0 then 0 else 1))) badE) ∨
     (bit csz2 1 = true ∧
       bT2_ex (wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 1 (m1 + (if bit m1 1 then 0 else 2))) badE ≠
       bT2 (wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 1 (m1 + (if bit m1 1 then 0 else 2))) badE)),
   cm01_diff m0 m1 p0 p1 = true

private def GDiff1 : Prop :=
  (∀ m1 p0 p1, (m1 = 1 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 16 ∨ m1 = 17 ∨ m1 = 20 ∨ m1 = 21) → p0 <= 2 → p1 <= 2 → cm01_diff 2 m1 p0 p1 = false) ∧
  (∀ m1 p0 p1, (m1 = 4 ∨ m1 = 5 ∨ m1 = 8 ∨ m1 = 9 ∨ m1 = 16 ∨ m1 = 17 ∨ m1 = 20 ∨ m1 = 21 ∨ m1 = 24 ∨ m1 = 25) → p0 <= 2 → p1 <= 2 → cm01_diff 4 m1 p0 p1 = false)

private def GDiff2 : Prop :=
  (∀ m1 p0 p1, (m1 = 5 ∨ m1 = 9 ∨ m1 = 17 ∨ m1 = 20 ∨ m1 = 21 ∨ m1 = 24 ∨ m1 = 25) → p0 <= 2 → p1 <= 2 → cm01_diff 6 m1 p0 p1 = false) ∧
  (∀ m1 p0 p1, (m1 = 24 ∨ m1 = 25) → p0 <= 2 → p1 <= 2 → cm01_diff 20 m1 p0 p1 = false) ∧
  (∀ p0 p1, p0 <= 2 → p1 <= 2 → cm01_diff 22 25 p0 p1 = false) ∧
  (∀ m1 p0 p1, (m1 = 0 ∨ m1 = 1 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 16 ∨ m1 = 17 ∨ m1 = 20 ∨ m1 = 21) → p0 <= 2 → p1 <= 2 → cm01_diff 0 m1 p0 p1 = false) ∧
  (∀ m1 p0 p1, (m1 = 5 ∨ m1 = 16 ∨ m1 = 17 ∨ m1 = 20 ∨ m1 = 21) → p0 <= 2 → p1 <= 2 → cm01_diff 16 m1 p0 p1 = false) ∧
  (∀ m1 p0 p1, (m1 = 17 ∨ m1 = 20 ∨ m1 = 21) → p0 <= 2 → p1 <= 2 → cm01_diff 18 m1 p0 p1 = false)

private lemma bT2_ex_eq_bT2_of_no23 {wMask badE : Nat} (h2 : bit wMask 2 = false) (h3 : bit wMask 3 = false) :
    bT2_ex wMask badE = bT2 wMask badE := by
  unfold bT2_ex bT2; dsimp only; simp [h2, h3]

private lemma bit_mask5_mul_23 (b0 b1 b4 : Bool) :
    bit (b2n b0 + b2n b1 * 2 + b2n false * 4 + b2n false * 8 + b2n b4 * 16) 2 = false ∧
    bit (b2n b0 + b2n b1 * 2 + b2n false * 4 + b2n false * 8 + b2n b4 * 16) 3 = false := by
  cases b0 <;> cases b1 <;> cases b4 <;> decide

private lemma cU_ex_eq_cU_of {m0 m1 ew badE bm csz2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 : Nat}
    (h0 : bit csz2 0 = true →
      bT2_ex (wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 0 (m0 + (if bit m0 0 then 0 else 1))) badE =
      bT2 (wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 0 (m0 + (if bit m0 0 then 0 else 1))) badE)
    (h1 : bit csz2 1 = true →
      bT2_ex (wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 1 (m1 + (if bit m1 1 then 0 else 2))) badE =
      bT2 (wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 1 (m1 + (if bit m1 1 then 0 else 2))) badE) :
    cU_ex m0 m1 ew badE bm csz2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 =
    cU m0 m1 ew badE bm csz2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 := by
  have ht0 : (if bit csz2 0 then bT2_ex (wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 0 (m0 + (if bit m0 0 then 0 else 1))) badE else 0) =
      (if bit csz2 0 then bT2 (wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 0 (m0 + (if bit m0 0 then 0 else 1))) badE else 0) := by
    by_cases hc : bit csz2 0 = true
    · simp only [hc, ↓reduceIte]; exact h0 hc
    · simp [hc]
  have ht1 : (if bit csz2 1 then bT2_ex (wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 1 (m1 + (if bit m1 1 then 0 else 2))) badE else 0) =
      (if bit csz2 1 then bT2 (wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 1 (m1 + (if bit m1 1 then 0 else 2))) badE else 0) := by
    by_cases hc : bit csz2 1 = true
    · simp only [hc, ↓reduceIte]; exact h1 hc
    · simp [hc]
  have ht2 : bT2_ex (wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 2 12) badE =
      bT2 (wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 2 12) badE := by
    have hb12 : bit 12 2 = true ∧ bit 12 3 = true := by decide
    have h23 : bit (wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 2 12) 2 = false ∧
               bit (wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 2 12) 3 = false := by
      unfold wmOf; simp only [hb12.1, hb12.2, Bool.not_true, Bool.false_and]
      exact bit_mask5_mul_23 _ _ _
    exact bT2_ex_eq_bT2_of_no23 h23.1 h23.2
  unfold cU_ex cU
  dsimp only
  change _ = _
  simp only [wmOf] at ht0 ht1 ht2
  rw [ht0, ht1, ht2]

end B13Diff

namespace B13Decide

private lemma sc0e {mc: Nat} {f g: Nat->Nat->Nat} (h: stepCheck0 mc f g=true)
   {P R p k: Nat} (hP: P<=16) (hR: R<=12) (hp: p<=5) (hk: k<=mc)
   (hPp: P+p<=16) (hRk: R+k<=12) (hf: f P R<999) (hc: colCost mc p 0 k<999) :
   g (P+p) (R+k)<=f P R+colCost mc p 0 k:=by
 unfold stepCheck0 at h
 simp only [List.all_eq_true,List.mem_range] at h
 have h1:=h P (by omega) R (by omega) p (by omega) k (by omega)
 have hcond: (P+p<=16&&R+k<=12&&f P R<999&&colCost mc p 0 k<999)=true:=by
   simp [hPp,hRk,hf,hc]
 rw [if_pos hcond,decide_eq_true_eq] at h1
 exact h1
private lemma pm0e {f g: Nat->Nat->Nat} (h: pminCheck0 f g=true)
   {P R1 R2: Nat} (hP: P<=16) (hR1: R1<=12) (hR2: R2<=12) (hle: R1<=R2) :
   g P R2<=f P R1:=by
 unfold pminCheck0 at h
 simp only [List.all_eq_true,List.mem_range] at h
 have h1:=h P (by omega) R1 (by omega) R2 (by omega)
 rw [if_pos hle,decide_eq_true_eq] at h1
 exact h1
private lemma sc1e {f g: Nat->Nat->Nat->Nat} (h: stepCheck1 f g=true)
   {P e R p q k: Nat} (hP: P<=16) (he: e<=1) (hR: R<=12) (hp: p<=5) (hq: q<=1) (hk: k<=3)
   (hPp: P+p<=16) (heq: e+q<=1) (hRk: R+k<=12) (hf: f P e R<999) (hc: colCost 3 p q k<999) :
   g (P+p) (e+q) (R+k)<=f P e R+colCost 3 p q k:=by
 unfold stepCheck1 at h
 simp only [List.all_eq_true,List.mem_range] at h
 have h1:=h P (by omega) e (by omega) R (by omega) p (by omega) q (by omega) k (by omega)
 have hcond: (P+p<=16&&e+q<=1&&R+k<=12&&f P e R<999&&colCost 3 p q k<999)=true:=by
   simp [hPp,heq,hRk,hf,hc]
 rw [if_pos hcond,decide_eq_true_eq] at h1
 exact h1
private lemma pm1e {f: Nat->Nat->Nat->Nat} {g: Nat->Nat->Nat} (h: pminCheck1 f g=true)
   {P R1 R2: Nat} (hP: P<=16) (hR1: R1<=12) (hR2: R2<=12) (hle: R1<=R2) :
   g P R2<=f P 1 R1:=by
 unfold pminCheck1 at h
 simp only [List.all_eq_true,List.mem_range] at h
 have h1:=h P (by omega) R1 (by omega) R2 (by omega)
 rw [if_pos hle,decide_eq_true_eq] at h1
 exact h1
private lemma minC2_le_15 {k s: Nat} (hk1: 1<=k) (hk3: k<=3) (hs: s<=6) (hs4: s<=4*k) :
   minC2 k s<=15:=by
 rcases (show k=1\/k=2\/k=3 by omega) with rfl | rfl | rfl <;>
 rcases (show s=0\/s=1\/s=2\/s=3\/s=4\/s=5\/s=6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
 first | decide | omega
private lemma colCost_le_15 {mc p q k: Nat} (hp: p<=5) (hq: q<=1) (hs: p+2*q<=6)
   (hk1: 1<=k) (hkm: k<=mc) (hb: 2*p+2*q+3*k<=11) (hs4: 6 - p - 2*q<=4*k) :
   colCost mc p q k<=15:=by
 unfold colCost
 have h1: (5<p||1<q||6<p+2*q||k==0||mc<k||11<2*p+2*q+3*k)=false:=by
   simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not,beq_eq_false_iff_ne]
   refine ⟨⟨⟨⟨⟨by omega,by omega⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩
 rw [if_neg (by simp [h1])]
 exact minC2_le_15 hk1 (by omega) (by omega) hs4
private lemma te0s {mc: Nat} {d0 d1 d2 d3 d4 tbl: Nat->Nat->Nat}
   (hd0: d0 0 0=0)
   (hs1: stepCheck0 mc d0 d1=true) (hs2: stepCheck0 mc d1 d2=true)
   (hs3: stepCheck0 mc d2 d3=true) (hs4: stepCheck0 mc d3 d4=true)
   (hpm: pminCheck0 d4 tbl=true)
   {p1 p2 p3 p4 k1 k2 k3 k4 Rmax: Nat}
   (hp1: p1<=5) (hp2: p2<=5) (hp3: p3<=5) (hp4: p4<=5)
   (hk1: 1<=k1/\k1<=mc) (hk2: 1<=k2/\k2<=mc) (hk3: 1<=k3/\k3<=mc) (hk4: 1<=k4/\k4<=mc)
   (hb1: 2*p1+3*k1<=11) (hb2: 2*p2+3*k2<=11) (hb3: 2*p3+3*k3<=11) (hb4: 2*p4+3*k4<=11)
   (h41: 6 - p1<=4*k1) (h42: 6 - p2<=4*k2) (h43: 6 - p3<=4*k3) (h44: 6 - p4<=4*k4)
   (hP: p1+p2+p3+p4<=16) (hR: k1+k2+k3+k4<=Rmax) (hRmax: Rmax<=12) :
   tbl (p1+p2+p3+p4) Rmax <=
     colCost mc p1 0 k1+colCost mc p2 0 k2+colCost mc p3 0 k3+colCost mc p4 0 k4:=by
 have hc1:=colCost_le_15 (q:=0) hp1 (by omega) (by omega) hk1.1 hk1.2 (by omega) (by omega)
 have hc2:=colCost_le_15 (q:=0) hp2 (by omega) (by omega) hk2.1 hk2.2 (by omega) (by omega)
 have hc3:=colCost_le_15 (q:=0) hp3 (by omega) (by omega) hk3.1 hk3.2 (by omega) (by omega)
 have hc4:=colCost_le_15 (q:=0) hp4 (by omega) (by omega) hk4.1 hk4.2 (by omega) (by omega)
 have h1: d1 p1 k1<=colCost mc p1 0 k1:=by
   have:=sc0e hs1 (P:=0) (R:=0) (by omega) (by omega) hp1 hk1.2 (by omega) (by omega)
     (by omega) (by omega)
   simpa [hd0] using this
 have h2: d2 (p1+p2) (k1+k2)<=d1 p1 k1+colCost mc p2 0 k2 :=
   sc0e hs2 (by omega) (by omega) hp2 hk2.2 (by omega) (by omega) (by omega) (by omega)
 have h3: d3 (p1+p2+p3) (k1+k2+k3)<=d2 (p1+p2) (k1+k2)+colCost mc p3 0 k3 :=
   sc0e hs3 (by omega) (by omega) hp3 hk3.2 (by omega) (by omega) (by omega) (by omega)
 have h4: d4 (p1+p2+p3+p4) (k1+k2+k3+k4)<=d3 (p1+p2+p3) (k1+k2+k3)+colCost mc p4 0 k4 :=
   sc0e hs4 (by omega) (by omega) hp4 hk4.2 (by omega) (by omega) (by omega) (by omega)
 have h5:=pm0e hpm hP (by omega) hRmax hR
 omega
private lemma te1s (hDp : DpB13Ok)
   {p1 p2 p3 p4 q1 q2 q3 q4 k1 k2 k3 k4 Rmax: Nat}
   (hp1: p1<=5) (hp2: p2<=5) (hp3: p3<=5) (hp4: p4<=5)
   (hs1: p1+2*q1<=6) (hs2: p2+2*q2<=6) (hs3: p3+2*q3<=6) (hs4: p4+2*q4<=6)
   (hk1: 1<=k1/\k1<=3) (hk2: 1<=k2/\k2<=3) (hk3: 1<=k3/\k3<=3) (hk4: 1<=k4/\k4<=3)
   (hb1: 2*p1+2*q1+3*k1<=11) (hb2: 2*p2+2*q2+3*k2<=11)
   (hb3: 2*p3+2*q3+3*k3<=11) (hb4: 2*p4+2*q4+3*k4<=11)
   (h41: 6 - p1 - 2*q1<=4*k1) (h42: 6 - p2 - 2*q2<=4*k2)
   (h43: 6 - p3 - 2*q3<=4*k3) (h44: 6 - p4 - 2*q4<=4*k4)
   (hP: p1+p2+p3+p4<=16) (hQ: q1+q2+q3+q4=1)
   (hR: k1+k2+k3+k4<=Rmax) (hRmax: Rmax<=12) :
   tbl4_e1 (p1+p2+p3+p4) Rmax <=
     colCost 3 p1 q1 k1+colCost 3 p2 q2 k2+colCost 3 p3 q3 k3+colCost 3 p4 q4 k4:=by
 have hc1:=colCost_le_15 (mc:=3) hp1 (by omega) hs1 hk1.1 hk1.2 hb1 h41
 have hc2:=colCost_le_15 (mc:=3) hp2 (by omega) hs2 hk2.1 hk2.2 hb2 h42
 have hc3:=colCost_le_15 (mc:=3) hp3 (by omega) hs3 hk3.1 hk3.2 hb3 h43
 have hc4:=colCost_le_15 (mc:=3) hp4 (by omega) hs4 hk4.1 hk4.2 hb4 h44
 have h1: dpe_1 p1 q1 k1<=colCost 3 p1 q1 k1:=by
   have h00: dpe_0 0 0 0=0:=rfl
   have hlt0: dpe_0 0 0 0<999:=by rw [h00];omega
   have hst:=sc1e hDp.2.2.2.2.2.2.2.2.2.2.1 (P:=0) (e:=0) (R:=0) (p:=p1) (q:=q1) (k:=k1)
     (by omega) (by omega) (by omega) hp1 (by omega) hk1.2
     (by omega) (by omega) (by omega) hlt0 (by omega)
   rw [Nat.zero_add,Nat.zero_add,Nat.zero_add,h00,Nat.zero_add] at hst
   exact hst
 have h2: dpe_2 (p1+p2) (q1+q2) (k1+k2)<=dpe_1 p1 q1 k1+colCost 3 p2 q2 k2 :=
   sc1e hDp.2.2.2.2.2.2.2.2.2.2.2.1 (P:=p1) (e:=q1) (R:=k1) (p:=p2) (q:=q2) (k:=k2)
     (by omega) (by omega) (by omega) hp2 (by omega) hk2.2
     (by omega) (by omega) (by omega) (by omega) (by omega)
 have h3: dpe_3 (p1+p2+p3) (q1+q2+q3) (k1+k2+k3) <=
     dpe_2 (p1+p2) (q1+q2) (k1+k2)+colCost 3 p3 q3 k3 :=
   sc1e hDp.2.2.2.2.2.2.2.2.2.2.2.2.1 (P:=p1+p2) (e:=q1+q2) (R:=k1+k2) (p:=p3) (q:=q3) (k:=k3)
     (by omega) (by omega) (by omega) hp3 (by omega) hk3.2
     (by omega) (by omega) (by omega) (by omega) (by omega)
 have h4: dpe_4 (p1+p2+p3+p4) 1 (k1+k2+k3+k4) <=
     dpe_3 (p1+p2+p3) (q1+q2+q3) (k1+k2+k3)+colCost 3 p4 q4 k4:=by
   have hst:=sc1e hDp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (P:=p1+p2+p3) (e:=q1+q2+q3) (R:=k1+k2+k3)
     (p:=p4) (q:=q4) (k:=k4) (by omega) (by omega) (by omega) hp4 (by omega) hk4.2
     (by omega) (by omega) (by omega) (by omega) (by omega)
   rwa [show q1+q2+q3+q4=1 by omega] at hst
 have h5:=pm1e hDp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hP (by omega) hRmax hR
 omega
private lemma anyUp_eq_false {n lo: Nat} {f: Nat->Bool}
   (hf: ∀ x,lo<=x->x<lo+n->f x=false): anyUp n lo f=false:=by
 induction n generalizing lo with
 | zero=>rfl
 | succ k ih =>
   unfold anyUp
   rw [hf lo (le_refl _) (by omega),Bool.false_or]
   exact ih (fun x h1 h2=>hf x (by omega) (by omega))
private lemma aR_eq_false {lo hi: Nat} {f: Nat->Bool}
   (hf: ∀ x,lo<=x->x<=hi->f x=false): aR lo hi f=false:=by
 unfold aR
 split_ifs with h
 · rfl
 · exact anyUp_eq_false (fun x h1 h2=>hf x h1 (by omega))
private lemma bit_mask2 (b0 b1: Bool) :
   let m:=b2n b0+2*b2n b1
   m<=3/\bit m 0=b0/\bit m 1=b1:=by
 cases b0 <;> cases b1 <;> decide
private lemma bit_mask3 (b0 b1 b2: Bool) :
   let m:=b2n b0+2*b2n b1+4*b2n b2
   m<=7/\bit m 0=b0/\bit m 1=b1/\bit m 2=b2:=by
 cases b0 <;> cases b1 <;> cases b2 <;> decide
private lemma bit_mask5 (b0 b1 b2 b3 b4: Bool) :
   let m:=b2n b0+2*b2n b1+4*b2n b2+8*b2n b3+16*b2n b4
   m<=31/\bit m 0=b0/\bit m 1=b1/\bit m 2=b2/\bit m 3=b3/\bit m 4=b4:=by
 cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide
private lemma bit_mask7 (e0 e1 e2 e3 e4 e5 e6: Bool) :
   let ew:=b2n e0+2*b2n e1+4*b2n e2+8*b2n e3+16*b2n e4 +
             32*b2n e5+64*b2n e6
   ew<=127 /\
   degW ew 0=b2n e0+b2n e1+b2n e2+b2n e3 /\
   degW ew 1=b2n e0+b2n e4+b2n e5+b2n e6 /\
   degW ew 2=b2n e1+b2n e4 /\
   degW ew 3=b2n e2+b2n e5 /\
   degW ew 4=b2n e3+b2n e6 /\
   bit ew 0=e0/\bit ew 1=e1/\bit ew 2=e2/\bit ew 3=e3/\bit ew 4=e4 /\
   bit ew 5=e5/\bit ew 6=e6/\bit ew 7=false/\bit ew 8=false/\bit ew 9=false:=by
 have hb: ∀ b: Bool,b2n b<=1:=fun b=>by cases b <;> decide
 have h0:=hb e0;have h1:=hb e1;have h2:=hb e2;have h3:=hb e3
 have h4:=hb e4;have h5:=hb e5;have h6:=hb e6
 dsimp only
 have hbits: bit (b2n e0+2*b2n e1+4*b2n e2+8*b2n e3+16*b2n e4+32*b2n e5+64*b2n e6) 0=e0 /\
     bit (b2n e0+2*b2n e1+4*b2n e2+8*b2n e3+16*b2n e4+32*b2n e5+64*b2n e6) 1=e1 /\
     bit (b2n e0+2*b2n e1+4*b2n e2+8*b2n e3+16*b2n e4+32*b2n e5+64*b2n e6) 2=e2 /\
     bit (b2n e0+2*b2n e1+4*b2n e2+8*b2n e3+16*b2n e4+32*b2n e5+64*b2n e6) 3=e3 /\
     bit (b2n e0+2*b2n e1+4*b2n e2+8*b2n e3+16*b2n e4+32*b2n e5+64*b2n e6) 4=e4 /\
     bit (b2n e0+2*b2n e1+4*b2n e2+8*b2n e3+16*b2n e4+32*b2n e5+64*b2n e6) 5=e5 /\
     bit (b2n e0+2*b2n e1+4*b2n e2+8*b2n e3+16*b2n e4+32*b2n e5+64*b2n e6) 6=e6 /\
     bit (b2n e0+2*b2n e1+4*b2n e2+8*b2n e3+16*b2n e4+32*b2n e5+64*b2n e6) 7=false /\
     bit (b2n e0+2*b2n e1+4*b2n e2+8*b2n e3+16*b2n e4+32*b2n e5+64*b2n e6) 8=false /\
     bit (b2n e0+2*b2n e1+4*b2n e2+8*b2n e3+16*b2n e4+32*b2n e5+64*b2n e6) 9=false:=by
   unfold bit
   have hbt: b2n true=1:=rfl;have hbf: b2n false=0:=rfl
   refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
   · cases e0 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
   · cases e1 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
   · cases e2 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
   · cases e3 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
   · cases e4 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
   · cases e5 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
   · cases e6 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
   · simp only [beq_eq_false_iff_ne];omega
   · simp only [beq_eq_false_iff_ne];omega
   · simp only [beq_eq_false_iff_ne];omega
 have hbf: b2n false=0:=rfl
 refine ⟨by omega,?_,?_,?_,?_,?_,hbits.1,hbits.2.1,hbits.2.2.1,hbits.2.2.2.1,
   hbits.2.2.2.2.1,hbits.2.2.2.2.2.1,hbits.2.2.2.2.2.2.1,hbits.2.2.2.2.2.2.2.1,
   hbits.2.2.2.2.2.2.2.2.1,hbits.2.2.2.2.2.2.2.2.2⟩
 · change b2n (bit _ 0)+b2n (bit _ 1)+b2n (bit _ 2)+b2n (bit _ 3)=_;rw [hbits.1,hbits.2.1,hbits.2.2.1,hbits.2.2.2.1]
 · change b2n (bit _ 0)+b2n (bit _ 4)+b2n (bit _ 5)+b2n (bit _ 6)=_;rw [hbits.1,hbits.2.2.2.2.1,hbits.2.2.2.2.2.1,hbits.2.2.2.2.2.2.1]
 · change b2n (bit _ 1)+b2n (bit _ 4)+b2n (bit _ 7)+b2n (bit _ 8)=_;rw [hbits.2.1,hbits.2.2.2.2.1,hbits.2.2.2.2.2.2.2.1,hbits.2.2.2.2.2.2.2.2.1,hbf];omega
 · change b2n (bit _ 2)+b2n (bit _ 5)+b2n (bit _ 7)+b2n (bit _ 9)=_;rw [hbits.2.2.1,hbits.2.2.2.2.2.1,hbits.2.2.2.2.2.2.2.1,hbits.2.2.2.2.2.2.2.2.2,hbf];omega
 · change b2n (bit _ 3)+b2n (bit _ 6)+b2n (bit _ 8)+b2n (bit _ 9)=_;rw [hbits.2.2.2.1,hbits.2.2.2.2.2.2.1,hbits.2.2.2.2.2.2.2.2.1,hbits.2.2.2.2.2.2.2.2.2,hbf];omega
private lemma bit_lo_hi (lo hi: Nat) (hlo: lo<=127) (_hhi: hi<=3) :
   bit (lo+256*hi) 0=bit lo 0/\bit (lo+256*hi) 1=bit lo 1 /\
   bit (lo+256*hi) 2=bit lo 2/\bit (lo+256*hi) 3=bit lo 3 /\
   bit (lo+256*hi) 4=bit lo 4/\bit (lo+256*hi) 5=bit lo 5 /\
   bit (lo+256*hi) 6=bit lo 6/\bit (lo+256*hi) 7=false /\
   bit (lo+256*hi) 8=bit hi 0/\bit (lo+256*hi) 9=bit hi 1:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals (simp only [bit];try (congr 1;omega))
 · rw [beq_eq_false_iff_ne];omega
private lemma bit_ewOf9_props (e0 e1 e2 e3 e4 e5 e6 e8 e9: Bool) :
   let lo:=b2n e0+2*b2n e1+4*b2n e2+8*b2n e3+16*b2n e4+32*b2n e5+64*b2n e6
   let hi:=b2n e8+2*b2n e9
   let e9idx:=lo+128*hi
   let ew:=ewOf9 e9idx
   e9idx<=511/\ew<=1023 /\
   degW ew 0=b2n e0+b2n e1+b2n e2+b2n e3 /\
   degW ew 1=b2n e0+b2n e4+b2n e5+b2n e6 /\
   degW ew 2=b2n e1+b2n e4+b2n e8 /\
   degW ew 3=b2n e2+b2n e5+b2n e9 /\
   degW ew 4=b2n e3+b2n e6+b2n e8+b2n e9 /\
   bit ew 0=e0/\bit ew 1=e1/\bit ew 2=e2/\bit ew 3=e3/\bit ew 4=e4 /\
   bit ew 5=e5/\bit ew 6=e6/\bit ew 7=false/\bit ew 8=e8/\bit ew 9=e9:=by
 intro lo hi e9idx ew
 obtain ⟨hlo_le,_,_,_,_,_,hl0,hl1,hl2,hl3,hl4,hl5,hl6,_,_,_⟩:=bit_mask7 e0 e1 e2 e3 e4 e5 e6
 have hhi:=bit_mask2 e8 e9
 have _h192: ew=lo+256*hi:=by unfold ew ewOf9 e9idx;omega
 have hbits:=bit_lo_hi lo hi hlo_le hhi.1
 rw [← _h192] at hbits
 have hb0: bit ew 0=e0:=hbits.1.trans hl0
 have hb1: bit ew 1=e1:=hbits.2.1.trans hl1
 have hb2: bit ew 2=e2:=hbits.2.2.1.trans hl2
 have hb3: bit ew 3=e3:=hbits.2.2.2.1.trans hl3
 have hb4: bit ew 4=e4:=hbits.2.2.2.2.1.trans hl4
 have hb5: bit ew 5=e5:=hbits.2.2.2.2.2.1.trans hl5
 have hb6: bit ew 6=e6:=hbits.2.2.2.2.2.2.1.trans hl6
 have hb7: bit ew 7=false:=hbits.2.2.2.2.2.2.2.1
 have hb8: bit ew 8=e8:=hbits.2.2.2.2.2.2.2.2.1.trans hhi.2.1
 have hb9: bit ew 9=e9:=hbits.2.2.2.2.2.2.2.2.2.trans hhi.2.2
 refine ⟨by omega,by omega,?_,?_,?_,?_,?_,hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9⟩
 all_goals (unfold degW;rw [hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9];simp only [b2n,Bool.false_eq_true,↓reduceIte,Nat.add_zero];try omega)
private lemma bit_mask10_val (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9: Bool) :
   let x:=b2n b0+2*b2n b1+4*b2n b2+8*b2n b3+16*b2n b4 +
            32*b2n b5+64*b2n b6+128*b2n b7+256*b2n b8+512*b2n b9
   bit x 0=b0/\bit x 1=b1/\bit x 2=b2/\bit x 3=b3/\bit x 4=b4 /\
   bit x 5=b5/\bit x 6=b6/\bit x 7=b7/\bit x 8=b8/\bit x 9=b9:=by
 have hb: ∀ b: Bool,b2n b<=1:=fun b=>by cases b <;> decide
 have h0:=hb b0;have h1:=hb b1;have h2:=hb b2;have h3:=hb b3;have h4:=hb b4
 have h5:=hb b5;have h6:=hb b6;have h7:=hb b7;have h8:=hb b8;have h9:=hb b9
 dsimp only;unfold bit
 have hbt: b2n true=1:=rfl;have hbf: b2n false=0:=rfl
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · cases b0 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
 · cases b1 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
 · cases b2 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
 · cases b3 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
 · cases b4 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
 · cases b5 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
 · cases b6 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
 · cases b7 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
 · cases b8 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
 · cases b9 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
private lemma bit_mF (m: Nat) (hm: m<=31) :
   ∀ e<10,bit (mF m) e=(bit m (eA e)&&bit m (eB e)):=by
 have hall: (List.range 32).all (fun m =>
     (List.range 10).all (fun e=>bit (mF m) e==(bit m (eA e)&&bit m (eB e))))=true:=by decide +kernel
 simp only [List.all_eq_true,List.mem_range,beq_iff_eq] at hall
 intro e he
 exact hall m (by omega) e he
private lemma bit_or10_eq (a b: Nat) (_ha: a<=1023) (_hb: b<=1023) (e: Nat) (he: e<10) :
   bit (or10 a b) e=(bit a e||bit b e):=by
 have h:=bit_mask10_val
   (bit a 0||bit b 0) (bit a 1||bit b 1) (bit a 2||bit b 2) (bit a 3||bit b 3) (bit a 4||bit b 4)
   (bit a 5||bit b 5) (bit a 6||bit b 6) (bit a 7||bit b 7) (bit a 8||bit b 8) (bit a 9||bit b 9)
 have heq: or10 a b =
     b2n (bit a 0||bit b 0)+2*b2n (bit a 1||bit b 1)+4*b2n (bit a 2||bit b 2) +
     8*b2n (bit a 3||bit b 3)+16*b2n (bit a 4||bit b 4)+32*b2n (bit a 5||bit b 5) +
     64*b2n (bit a 6||bit b 6)+128*b2n (bit a 7||bit b 7)+256*b2n (bit a 8||bit b 8) +
     512*b2n (bit a 9||bit b 9):=by unfold or10;omega
 rw [heq]
 match e with
 | 0=>exact h.1
 | 1=>exact h.2.1
 | 2=>exact h.2.2.1
 | 3=>exact h.2.2.2.1
 | 4=>exact h.2.2.2.2.1
 | 5=>exact h.2.2.2.2.2.1
 | 6=>exact h.2.2.2.2.2.2.1
 | 7=>exact h.2.2.2.2.2.2.2.1
 | 8=>exact h.2.2.2.2.2.2.2.2.1
 | 9=>exact h.2.2.2.2.2.2.2.2.2
 | _+10=>omega
private lemma or10_le (a b: Nat): or10 a b<=1023:=by
 unfold or10
 have h: ∀ x: Bool,b2n x<=1:=fun x=>by cases x <;> decide
 have h0:=h (bit a 0||bit b 0);have h1:=h (bit a 1||bit b 1)
 have h2:=h (bit a 2||bit b 2);have h3:=h (bit a 3||bit b 3)
 have h4:=h (bit a 4||bit b 4);have h5:=h (bit a 5||bit b 5)
 have h6:=h (bit a 6||bit b 6);have h7:=h (bit a 7||bit b 7)
 have h8:=h (bit a 8||bit b 8);have h9:=h (bit a 9||bit b 9)
 omega
private lemma d10_iff (a b: Nat) :
   d10 a b=true ↔ ∀ e<10,(!(bit a e&&bit b e))=true:=by
 unfold d10
 constructor
 · intro h e he
   simp only [Bool.and_eq_true] at h
   match e with
   | 0=>exact h.1.1.1.1.1.1.1.1.1
   | 1=>exact h.1.1.1.1.1.1.1.1.2
   | 2=>exact h.1.1.1.1.1.1.1.2
   | 3=>exact h.1.1.1.1.1.1.2
   | 4=>exact h.1.1.1.1.1.2
   | 5=>exact h.1.1.1.1.2
   | 6=>exact h.1.1.1.2
   | 7=>exact h.1.1.2
   | 8=>exact h.1.2
   | 9=>exact h.2
   | _+10=>omega
 · intro h
   simp only [Bool.and_eq_true]
   exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h 0 (by omega),h 1 (by omega)⟩,h 2 (by omega)⟩,h 3 (by omega)⟩,
     h 4 (by omega)⟩,h 5 (by omega)⟩,h 6 (by omega)⟩,h 7 (by omega)⟩,h 8 (by omega)⟩,h 9 (by omega)⟩
private lemma d10_or10_right {a b c: Nat} (hb: b<=1023) (hc: c<=1023)
   (hab: d10 a b=true) (hac: d10 a c=true) :
   d10 a (or10 b c)=true:=by
 rw [d10_iff] at hab hac ⊢
 intro e he
 rw [bit_or10_eq b c hb hc e he]
 have h1:=hab e he;have h2:=hac e he
 cases ha': bit a e <;> cases hb': bit b e <;> cases hc': bit c e <;> simp_all
private lemma mF_le (m: Nat): mF m<=1023:=by
 unfold mF
 have h: ∀ x: Bool,b2n x<=1:=fun x=>by cases x <;> decide
 have h0:=h (bit m 0&&bit m 1);have h1:=h (bit m 0&&bit m 2)
 have h2:=h (bit m 0&&bit m 3);have h3:=h (bit m 0&&bit m 4)
 have h4:=h (bit m 1&&bit m 2);have h5:=h (bit m 1&&bit m 3)
 have h6:=h (bit m 1&&bit m 4);have h7:=h (bit m 2&&bit m 3)
 have h8:=h (bit m 2&&bit m 4);have h9:=h (bit m 3&&bit m 4)
 omega
private lemma bt2l_ex (wMask badE S : Nat) (hS : S < 32)
   (hsub : sub5 S wMask = true) (hdisj : d10 (mF S) badE = true)
   (h7 : bit badE 7 = true) :
   B13Diff.bT2_ex wMask badE <= 3 - pop5 S := by
  rw [d10_iff] at hdisj
  have hS01 : bit S 0 = true -> bit S 1 = true -> bit badE 0 = false := by
    intro h0 h1; have := hdisj 0 (by omega); rw [bit_mF S (by omega) 0 (by omega)] at this
    simp [eA, eB, h0, h1] at this; exact this
  have hS02 : bit S 0 = true -> bit S 2 = true -> bit badE 1 = false := by
    intro h0 h2; have := hdisj 1 (by omega); rw [bit_mF S (by omega) 1 (by omega)] at this
    simp [eA, eB, h0, h2] at this; exact this
  have hS03 : bit S 0 = true -> bit S 3 = true -> bit badE 2 = false := by
    intro h0 h3; have := hdisj 2 (by omega); rw [bit_mF S (by omega) 2 (by omega)] at this
    simp [eA, eB, h0, h3] at this; exact this
  have hS04 : bit S 0 = true -> bit S 4 = true -> bit badE 3 = false := by
    intro h0 h4; have := hdisj 3 (by omega); rw [bit_mF S (by omega) 3 (by omega)] at this
    simp [eA, eB, h0, h4] at this; exact this
  have hS12 : bit S 1 = true -> bit S 2 = true -> bit badE 4 = false := by
    intro h1 h2; have := hdisj 4 (by omega); rw [bit_mF S (by omega) 4 (by omega)] at this
    simp [eA, eB, h1, h2] at this; exact this
  have hS13 : bit S 1 = true -> bit S 3 = true -> bit badE 5 = false := by
    intro h1 h3; have := hdisj 5 (by omega); rw [bit_mF S (by omega) 5 (by omega)] at this
    simp [eA, eB, h1, h3] at this; exact this
  have hS14 : bit S 1 = true -> bit S 4 = true -> bit badE 6 = false := by
    intro h1 h4; have := hdisj 6 (by omega); rw [bit_mF S (by omega) 6 (by omega)] at this
    simp [eA, eB, h1, h4] at this; exact this
  have hS23 : !(bit S 2 && bit S 3) = true := by
    have := hdisj 7 (by omega); rw [bit_mF S (by omega) 7 (by omega)] at this
    simp [eA, eB, h7] at this; simp [this]
  have hS24 : bit S 2 = true -> bit S 4 = true -> bit badE 8 = false := by
    intro h2 h4; have := hdisj 8 (by omega); rw [bit_mF S (by omega) 8 (by omega)] at this
    simp [eA, eB, h2, h4] at this; exact this
  have hS34 : bit S 3 = true -> bit S 4 = true -> bit badE 9 = false := by
    intro h3 h4; have := hdisj 9 (by omega); rw [bit_mF S (by omega) 9 (by omega)] at this
    simp [eA, eB, h3, h4] at this; exact this
  unfold sub5 at hsub; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub
  have hw0i : bit S 0 = true -> bit wMask 0 = true := fun h => by cases hw : bit wMask 0 <;> simp_all
  have hw1i : bit S 1 = true -> bit wMask 1 = true := fun h => by cases hw : bit wMask 1 <;> simp_all
  have hw2i : bit S 2 = true -> bit wMask 2 = true := fun h => by cases hw : bit wMask 2 <;> simp_all
  have hw3i : bit S 3 = true -> bit wMask 3 = true := fun h => by cases hw : bit wMask 3 <;> simp_all
  have hw4i : bit S 4 = true -> bit wMask 4 = true := fun h => by cases hw : bit wMask 4 <;> simp_all
  unfold B13Diff.bT2_ex pop5
  dsimp only
  have hbf : b2n false = 0 := rfl
  split_ifs with h0 h3 h2
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h0
    have hs0 : bit S 0 = false := by cases h : bit S 0 <;> simp_all
    have hs1 : bit S 1 = false := by cases h : bit S 1 <;> simp_all
    have hs2 : bit S 2 = false := by cases h : bit S 2 <;> simp_all
    have hs3 : bit S 3 = false := by cases h : bit S 3 <;> simp_all
    have hs4 : bit S 4 = false := by cases h : bit S 4 <;> simp_all
    rw [hs0, hs1, hs2, hs3, hs4, hbf]
  · exact Nat.zero_le _
  · have hns : b2n (bit S 0) + b2n (bit S 1) + b2n (bit S 2) + b2n (bit S 3) + b2n (bit S 4) <= 2 := by
      cases hs0 : bit S 0 <;> cases hs1 : bit S 1 <;> cases hs2 : bit S 2 <;>
        cases hs3 : bit S 3 <;> cases hs4 : bit S 4 <;>
      first
      | decide
      | (exfalso; rw [hs2, hs3] at hS23; exact Bool.false_ne_true hS23)
      | (exfalso; have := hw0i hs0; have := hw1i hs1; have := hw4i hs4; have := hS01 hs0 hs1; have := hS04 hs0 hs4; have := hS14 hs1 hs4; simp_all)
      | (exfalso; have := hw0i hs0; have := hw1i hs1; have := hw3i hs3; have := hS01 hs0 hs1; have := hS03 hs0 hs3; have := hS13 hs1 hs3; simp_all)
      | (exfalso; have := hw0i hs0; have := hw1i hs1; have := hw2i hs2; have := hS01 hs0 hs1; have := hS02 hs0 hs2; have := hS12 hs1 hs2; simp_all)
      | (exfalso; have := hw0i hs0; have := hw3i hs3; have := hw4i hs4; have := hS03 hs0 hs3; have := hS04 hs0 hs4; have := hS34 hs3 hs4; simp_all)
      | (exfalso; have := hw0i hs0; have := hw2i hs2; have := hw4i hs4; have := hS02 hs0 hs2; have := hS04 hs0 hs4; have := hS24 hs2 hs4; simp_all)
      | (exfalso; have := hw1i hs1; have := hw3i hs3; have := hw4i hs4; have := hS13 hs1 hs3; have := hS14 hs1 hs4; have := hS34 hs3 hs4; simp_all)
      | (exfalso; have := hw1i hs1; have := hw2i hs2; have := hw4i hs4; have := hS12 hs1 hs2; have := hS14 hs1 hs4; have := hS24 hs2 hs4; simp_all)
    omega
  · have hns : b2n (bit S 0) + b2n (bit S 1) + b2n (bit S 2) + b2n (bit S 3) + b2n (bit S 4) <= 1 := by
      cases hs0 : bit S 0 <;> cases hs1 : bit S 1 <;> cases hs2 : bit S 2 <;>
        cases hs3 : bit S 3 <;> cases hs4 : bit S 4 <;>
      first
      | decide
      | (exfalso; rw [hs2, hs3] at hS23; exact Bool.false_ne_true hS23)
      | (exfalso; have := hw3i hs3; have := hw4i hs4; have := hS34 hs3 hs4; simp_all)
      | (exfalso; have := hw2i hs2; have := hw4i hs4; have := hS24 hs2 hs4; simp_all)
      | (exfalso; have := hw1i hs1; have := hw4i hs4; have := hS14 hs1 hs4; simp_all)
      | (exfalso; have := hw1i hs1; have := hw3i hs3; have := hS13 hs1 hs3; simp_all)
      | (exfalso; have := hw1i hs1; have := hw2i hs2; have := hS12 hs1 hs2; simp_all)
      | (exfalso; have := hw0i hs0; have := hw4i hs4; have := hS04 hs0 hs4; simp_all)
      | (exfalso; have := hw0i hs0; have := hw3i hs3; have := hS03 hs0 hs3; simp_all)
      | (exfalso; have := hw0i hs0; have := hw2i hs2; have := hS02 hs0 hs2; simp_all)
      | (exfalso; have := hw0i hs0; have := hw1i hs1; have := hS01 hs0 hs1; simp_all)
    omega

private lemma sub3_of_bits {a b: Nat}
   (h0: bit a 0=true->bit b 0=true)
   (h1: bit a 1=true->bit b 1=true)
   (h2: bit a 2=true->bit b 2=true): sub3 a b=true:=by
 unfold sub3
 cases ha0: bit a 0 <;> cases ha1: bit a 1 <;> cases ha2: bit a 2 <;> simp_all
private lemma sub5_of_bits {a b: Nat}
   (h0: bit a 0=true->bit b 0=true)
   (h1: bit a 1=true->bit b 1=true)
   (h2: bit a 2=true->bit b 2=true)
   (h3: bit a 3=true->bit b 3=true)
   (h4: bit a 4=true->bit b 4=true): sub5 a b=true:=by
 unfold sub5
 cases ha0: bit a 0 <;> cases ha1: bit a 1 <;> cases ha2: bit a 2 <;>
 cases ha3: bit a 3 <;> cases ha4: bit a 4 <;> simp_all
private lemma bit_or3 (a b: Nat) :
   bit (or3 a b) 0=(bit a 0||bit b 0) /\
   bit (or3 a b) 1=(bit a 1||bit b 1) /\
   bit (or3 a b) 2=(bit a 2||bit b 2):=by
 unfold or3
 have h:=bit_mask3 (bit a 0||bit b 0) (bit a 1||bit b 1) (bit a 2||bit b 2)
 have heq: b2n (bit a 0||bit b 0)+b2n (bit a 1||bit b 1)*2+b2n (bit a 2||bit b 2)*4 =
     b2n (bit a 0||bit b 0)+2*b2n (bit a 1||bit b 1)+4*b2n (bit a 2||bit b 2):=by omega
 rw [heq];exact ⟨h.2.1,h.2.2.1,h.2.2.2⟩
private lemma or3_eq_7 {a b: Nat}
   (h0: (bit a 0||bit b 0)=true) (h1: (bit a 1||bit b 1)=true) (h2: (bit a 2||bit b 2)=true) :
   or3 a b=7:=by
 unfold or3;rw [h0,h1,h2];decide
private lemma bit_and3 (a b: Nat) :
   bit (and3 a b) 0=(bit a 0&&bit b 0) /\
   bit (and3 a b) 1=(bit a 1&&bit b 1) /\
   bit (and3 a b) 2=(bit a 2&&bit b 2):=by
 unfold and3
 have h:=bit_mask3 (bit a 0&&bit b 0) (bit a 1&&bit b 1) (bit a 2&&bit b 2)
 have heq: b2n (bit a 0&&bit b 0)+b2n (bit a 1&&bit b 1)*2+b2n (bit a 2&&bit b 2)*4 =
     b2n (bit a 0&&bit b 0)+2*b2n (bit a 1&&bit b 1)+4*b2n (bit a 2&&bit b 2):=by omega
 rw [heq];exact ⟨h.2.1,h.2.2.1,h.2.2.2⟩
private lemma pop3_and3 (a b: Nat) :
   pop3 (and3 a b)=b2n (bit a 0&&bit b 0)+b2n (bit a 1&&bit b 1)+b2n (bit a 2&&bit b 2):=by
 have h:=bit_and3 a b;unfold pop3;rw [h.1,h.2.1,h.2.2]
private lemma pop3_diff3_diff3 (a b c: Nat) :
   pop3 (diff3 (diff3 a b) c) =
     b2n (bit a 0&&!bit b 0&&!bit c 0)+b2n (bit a 1&&!bit b 1&&!bit c 1) +
     b2n (bit a 2&&!bit b 2&&!bit c 2):=by
 unfold diff3 pop3
 have h1:=bit_mask3 (bit a 0&&!bit b 0) (bit a 1&&!bit b 1) (bit a 2&&!bit b 2)
 have heq1: b2n (bit a 0&&!bit b 0)+b2n (bit a 1&&!bit b 1)*2+b2n (bit a 2&&!bit b 2)*4 =
     b2n (bit a 0&&!bit b 0)+2*b2n (bit a 1&&!bit b 1)+4*b2n (bit a 2&&!bit b 2):=by omega
 rw [heq1,h1.2.1,h1.2.2.1,h1.2.2.2]
 have h2:=bit_mask3 (bit a 0&&!bit b 0&&!bit c 0) (bit a 1&&!bit b 1&&!bit c 1) (bit a 2&&!bit b 2&&!bit c 2)
 have heq2: b2n (bit a 0&&!bit b 0&&!bit c 0)+b2n (bit a 1&&!bit b 1&&!bit c 1)*2 +
     b2n (bit a 2&&!bit b 2&&!bit c 2)*4 =
     b2n (bit a 0&&!bit b 0&&!bit c 0)+2*b2n (bit a 1&&!bit b 1&&!bit c 1) +
     4*b2n (bit a 2&&!bit b 2&&!bit c 2):=by omega
 rw [heq2,h2.2.1,h2.2.2.1,h2.2.2.2]
private lemma bit_and5_eq (a b k: Nat) (hk: k<5) :
   bit (and5 a b) k=(bit a k&&bit b k):=by
 unfold and5
 have h:=bit_mask5 (bit a 0&&bit b 0) (bit a 1&&bit b 1) (bit a 2&&bit b 2)
                     (bit a 3&&bit b 3) (bit a 4&&bit b 4)
 have heq: b2n (bit a 0&&bit b 0)+b2n (bit a 1&&bit b 1)*2 +
     b2n (bit a 2&&bit b 2)*4+b2n (bit a 3&&bit b 3)*8 +
     b2n (bit a 4&&bit b 4)*16 =
     b2n (bit a 0&&bit b 0)+2*b2n (bit a 1&&bit b 1) +
     4*b2n (bit a 2&&bit b 2)+8*b2n (bit a 3&&bit b 3) +
     16*b2n (bit a 4&&bit b 4):=by ring
 rw [heq]
 interval_cases k
 · exact h.2.1
 · exact h.2.2.1
 · exact h.2.2.2.1
 · exact h.2.2.2.2.1
 · exact h.2.2.2.2.2
private lemma pop5_and5 (a b: Nat) :
   pop5 (and5 a b)=b2n (bit a 0&&bit b 0)+b2n (bit a 1&&bit b 1) +
     b2n (bit a 2&&bit b 2)+b2n (bit a 3&&bit b 3)+b2n (bit a 4&&bit b 4):=by
 unfold pop5
 rw [bit_and5_eq a b 0 (by omega),bit_and5_eq a b 1 (by omega),bit_and5_eq a b 2 (by omega),
     bit_and5_eq a b 3 (by omega),bit_and5_eq a b 4 (by omega)]
private lemma bit_or3_eq (a b k: Nat) (hk: k<3) :
   bit (or3 a b) k=(bit a k||bit b k):=by
 unfold or3
 have h:=bit_mask3 (bit a 0||bit b 0) (bit a 1||bit b 1) (bit a 2||bit b 2)
 have heq: b2n (bit a 0||bit b 0)+b2n (bit a 1||bit b 1)*2+b2n (bit a 2||bit b 2)*4 =
     b2n (bit a 0||bit b 0)+2*b2n (bit a 1||bit b 1)+4*b2n (bit a 2||bit b 2):=by ring
 rw [heq]
 interval_cases k
 · exact h.2.1
 · exact h.2.2.1
 · exact h.2.2.2
private lemma or3_eq_seven {a b: Nat}
   (h0: bit a 0=true\/bit b 0=true)
   (h1: bit a 1=true\/bit b 1=true)
   (h2: bit a 2=true\/bit b 2=true): or3 a b=7:=by
 unfold or3
 have hb0: (bit a 0||bit b 0)=true:=by rcases h0 with h | h <;> simp [h]
 have hb1: (bit a 1||bit b 1)=true:=by rcases h1 with h | h <;> simp [h]
 have hb2: (bit a 2||bit b 2)=true:=by rcases h2 with h | h <;> simp [h]
 rw [hb0,hb1,hb2];decide
private lemma pop3_diff3 (a b c: Nat) :
   pop3 (diff3 (diff3 a b) c) =
     b2n (bit a 0&&!bit b 0&&!bit c 0) +
     b2n (bit a 1&&!bit b 1&&!bit c 1) +
     b2n (bit a 2&&!bit b 2&&!bit c 2):=by
 unfold pop3 diff3
 have h1:=bit_mask3 (bit a 0&&!bit b 0) (bit a 1&&!bit b 1) (bit a 2&&!bit b 2)
 have heq1: b2n (bit a 0&&!bit b 0)+b2n (bit a 1&&!bit b 1)*2+b2n (bit a 2&&!bit b 2)*4 =
     b2n (bit a 0&&!bit b 0)+2*b2n (bit a 1&&!bit b 1)+4*b2n (bit a 2&&!bit b 2):=by ring
 rw [heq1,h1.2.1,h1.2.2.1,h1.2.2.2]
 have h2:=bit_mask3 (bit a 0&&!bit b 0&&!bit c 0) (bit a 1&&!bit b 1&&!bit c 1) (bit a 2&&!bit b 2&&!bit c 2)
 have heq2: b2n (bit a 0&&!bit b 0&&!bit c 0)+b2n (bit a 1&&!bit b 1&&!bit c 1)*2 +
     b2n (bit a 2&&!bit b 2&&!bit c 2)*4 =
     b2n (bit a 0&&!bit b 0&&!bit c 0)+2*b2n (bit a 1&&!bit b 1&&!bit c 1) +
     4*b2n (bit a 2&&!bit b 2&&!bit c 2):=by ring
 rw [heq2,h2.2.1,h2.2.2.1,h2.2.2.2]
private lemma canon_pairs_43 {m0 m1: Nat}
   (hm0: m0=0\/m0=2\/m0=4\/m0=6\/m0=16\/m0=18\/m0=20\/m0=22)
   (hm1: m1<=31) (hb1: bit m1 1=false) (hb3: bit m0 2=false->bit m1 3=false)
   (h12: pop5 (and5 m1 12)<=1) (hm1p: pop5 m1<=4) (hord: pop5 m0<=pop5 m1)
   (htie: pop5 m0=pop5 m1->score5 m0<=score5 m1) (hov: pop5 (and5 m0 m1)<=1) :
   (m0=0/\(m1=0\/m1=1\/m1=4\/m1=5\/m1=16\/m1=17\/m1=20\/m1=21)) \/
   (m0=2/\(m1=1\/m1=4\/m1=5\/m1=16\/m1=17\/m1=20\/m1=21)) \/
   (m0=4/\(m1=4\/m1=5\/m1=8\/m1=9\/m1=16\/m1=17\/m1=20\/m1=21\/m1=24\/m1=25)) \/
   (m0=6/\(m1=5\/m1=9\/m1=17\/m1=20\/m1=21\/m1=24\/m1=25)) \/
   (m0=16/\(m1=5\/m1=16\/m1=17\/m1=20\/m1=21)) \/
   (m0=18/\(m1=17\/m1=20\/m1=21)) \/
   (m0=20/\(m1=24\/m1=25)) \/
   (m0=22/\(m1=25)):=by
 have hall: ((List.range 32).all fun k =>
     if !bit k 1&&pop5 (and5 k 12)<=1&&pop5 k<=4 then
       (!(!bit k 3&&pop5 (and5 0 k)<=1)||(k==0||k==1||k==4||k==5||k==16||k==17||k==20||k==21)) &&
       (!(!bit k 3&&1<=pop5 k&&(pop5 k != 1||1<=score5 k)&&pop5 (and5 2 k)<=1)||(k==1||k==4||k==5||k==16||k==17||k==20||k==21)) &&
       (!(1<=pop5 k&&(pop5 k != 1||2<=score5 k)&&pop5 (and5 4 k)<=1)||(k==4||k==5||k==8||k==9||k==16||k==17||k==20||k==21||k==24||k==25)) &&
       (!(2<=pop5 k&&(pop5 k != 2||3<=score5 k)&&pop5 (and5 6 k)<=1)||(k==5||k==9||k==17||k==20||k==21||k==24||k==25)) &&
       (!(!bit k 3&&1<=pop5 k&&(pop5 k != 1||4<=score5 k)&&pop5 (and5 16 k)<=1)||(k==5||k==16||k==17||k==20||k==21)) &&
       (!(!bit k 3&&2<=pop5 k&&(pop5 k != 2||5<=score5 k)&&pop5 (and5 18 k)<=1)||(k==17||k==20||k==21)) &&
       (!(2<=pop5 k&&(pop5 k != 2||6<=score5 k)&&pop5 (and5 20 k)<=1)||(k==24||k==25)) &&
       (!(3<=pop5 k&&(pop5 k != 3||7<=score5 k)&&pop5 (and5 22 k)<=1)||(k==25))
     else true)=true:=by decide
 rw [List.all_eq_true] at hall
 have hk:=hall m1 (List.mem_range.mpr (by omega))
 have hcond: (!bit m1 1&&pop5 (and5 m1 12)<=1&&pop5 m1<=4)=true:=by
   simp [hb1,h12,hm1p]
 rw [if_pos hcond] at hk
 simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at hk
 rcases hm0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
 · left;refine ⟨rfl,?_⟩
   have h3:=hb3 rfl
   rcases hk.1.1.1.1.1.1.1 with h | h
   · simp [h3,hov] at h
   · simpa [or_assoc] using h
 · right;left;refine ⟨rfl,?_⟩
   have h3:=hb3 rfl
   have hp1: 1<=pop5 m1:=hord
   have ht: pop5 m1≠1\/1<=score5 m1:=if h: pop5 m1=1 then Or.inr (htie h.symm) else Or.inl h
   rcases hk.1.1.1.1.1.1.2 with h | h
   · simp [h3,hp1,hov] at h;omega
   · simpa [or_assoc] using h
 · right;right;left;refine ⟨rfl,?_⟩
   have hp1: 1<=pop5 m1:=hord
   have ht: pop5 m1≠1\/2<=score5 m1:=if h: pop5 m1=1 then Or.inr (htie h.symm) else Or.inl h
   rcases hk.1.1.1.1.1.2 with h | h
   · simp [hp1,hov] at h;omega
   · simpa [or_assoc] using h
 · right;right;right;left;refine ⟨rfl,?_⟩
   have hp1: 2<=pop5 m1:=hord
   have ht: pop5 m1≠2\/3<=score5 m1:=if h: pop5 m1=2 then Or.inr (htie h.symm) else Or.inl h
   rcases hk.1.1.1.1.2 with h | h
   · simp [hp1,hov] at h;omega
   · simpa [or_assoc] using h
 · right;right;right;right;left;refine ⟨rfl,?_⟩
   have h3:=hb3 rfl
   have hp1: 1<=pop5 m1:=hord
   have ht: pop5 m1≠1\/4<=score5 m1:=if h: pop5 m1=1 then Or.inr (htie h.symm) else Or.inl h
   rcases hk.1.1.1.2 with h | h
   · simp [h3,hp1,hov] at h;omega
   · simpa [or_assoc] using h
 · right;right;right;right;right;left;refine ⟨rfl,?_⟩
   have h3:=hb3 rfl
   have hp1: 2<=pop5 m1:=hord
   have ht: pop5 m1≠2\/5<=score5 m1:=if h: pop5 m1=2 then Or.inr (htie h.symm) else Or.inl h
   rcases hk.1.1.2 with h | h
   · simp [h3,hp1,hov] at h;omega
   · simpa [or_assoc] using h
 · right;right;right;right;right;right;left;refine ⟨rfl,?_⟩
   have hp1: 2<=pop5 m1:=hord
   have ht: pop5 m1≠2\/6<=score5 m1:=if h: pop5 m1=2 then Or.inr (htie h.symm) else Or.inl h
   rcases hk.1.2 with h | h
   · simp [hp1,hov] at h;omega
   · simpa [or_assoc] using h
 · right;right;right;right;right;right;right;refine ⟨rfl,?_⟩
   have hp1: 3<=pop5 m1:=hord
   have ht: pop5 m1≠3\/7<=score5 m1:=if h: pop5 m1=3 then Or.inr (htie h.symm) else Or.inl h
   rcases hk.2 with h | h
   · simp [hp1,hov] at h;omega
   · exact h
private lemma mp0_ba1_le_2 (tdw e: Nat): mp0 tdw 0 e 1<=2:=by
 unfold mp0;dsimp only;split_ifs <;> omega
private lemma cmcf (hG1: G1) (hG2: G2) (hG3: G3) (hG4: G4) {m0 m1 p0 p1: Nat}
   (hm0: m0=0\/m0=2\/m0=4\/m0=6\/m0=16\/m0=18\/m0=20\/m0=22)
   (hm1: m1<=31) (hb1: bit m1 1=false) (hb3: bit m0 2=false->bit m1 3=false)
   (h12: pop5 (and5 m1 12)<=1) (hm1p: pop5 m1<=4) (hord: pop5 m0<=pop5 m1)
   (htie: pop5 m0=pop5 m1->score5 m0<=score5 m1) (hov: pop5 (and5 m0 m1)<=1)
   (hp0: p0<=2) (hp1: p1<=2) :
   cm01 m0 m1 p0 p1=false:=by
 rcases canon_pairs_43 hm0 hm1 hb1 hb3 h12 hm1p hord htie hov with
   ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,rfl⟩
 · exact hG4.1 m1 p0 p1 h hp0 hp1
 · exact hG1.2 m1 p0 p1 h hp0 hp1
 · exact hG2 m1 p0 p1 h hp0 hp1
 · exact hG3.1 m1 p0 p1 h hp0 hp1
 · exact hG4.2.1 m1 p0 p1 h hp0 hp1
 · exact hG4.2.2 m1 p0 p1 h hp0 hp1
 · exact hG3.2.1 m1 p0 p1 h hp0 hp1
 · exact hG3.2.2 p0 p1 hp0 hp1
private lemma cmcf_diff (hD1 : B13Diff.GDiff1) (hD2 : B13Diff.GDiff2) {m0 m1 p0 p1 : Nat}
   (hm0 : m0 = 0 ∨ m0 = 2 ∨ m0 = 4 ∨ m0 = 6 ∨ m0 = 16 ∨ m0 = 18 ∨ m0 = 20 ∨ m0 = 22)
   (hm1 : m1 <= 31) (hb1 : bit m1 1 = false) (hb3 : bit m0 2 = false -> bit m1 3 = false)
   (h12 : pop5 (and5 m1 12) <= 1) (hm1p : pop5 m1 <= 4) (hord : pop5 m0 <= pop5 m1)
   (htie : pop5 m0 = pop5 m1 -> score5 m0 <= score5 m1) (hov : pop5 (and5 m0 m1) <= 1)
   (hp0 : p0 <= 2) (hp1 : p1 <= 2) :
   B13Diff.cm01_diff m0 m1 p0 p1 = false := by
 rcases canon_pairs_43 hm0 hm1 hb1 hb3 h12 hm1p hord htie hov with
   ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, rfl⟩
 · exact hD2.2.2.2.1 m1 p0 p1 h hp0 hp1
 · exact hD1.1 m1 p0 p1 h hp0 hp1
 · exact hD1.2 m1 p0 p1 h hp0 hp1
 · exact hD2.1 m1 p0 p1 h hp0 hp1
 · exact hD2.2.2.2.2.1 m1 p0 p1 h hp0 hp1
 · exact hD2.2.2.2.2.2 m1 p0 p1 h hp0 hp1
 · exact hD2.2.1 m1 p0 p1 h hp0 hp1
 · exact hD2.2.2.1 p0 p1 hp0 hp1

end B13Decide
namespace B13C
open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 B13Decide
open scoped Classical
private lemma _mf {α} {s: Finset α} {p: α -> Prop} [DecidablePred p] {a}: a ∈ s.filter p -> a ∈ s /\ p a:=Finset.mem_filter.mp
private lemma _mfr {α} {s: Finset α} {p: α -> Prop} [DecidablePred p] {a}: a ∈ s /\ p a -> a ∈ s.filter p:=Finset.mem_filter.mpr
private lemma _mi {α} [DecidableEq α] {s t: Finset α} {a}: a ∈ s ∩ t -> a ∈ s /\ a ∈ t:=Finset.mem_inter.mp
private lemma _mir {α} [DecidableEq α] {s t: Finset α} {a}: a ∈ s /\ a ∈ t -> a ∈ s ∩ t:=Finset.mem_inter.mpr
private lemma _ms {α} [DecidableEq α] {s t: Finset α} {a}: a ∈ s \ t -> a ∈ s /\ a ∉ t:=Finset.mem_sdiff.mp
private lemma _msr {α} [DecidableEq α] {s t: Finset α} {a}: a ∈ s /\ a ∉ t -> a ∈ s \ t:=Finset.mem_sdiff.mpr
private lemma _clc {α} {s t: Finset α}: s ⊆ t -> s.card <= t.card:=Finset.card_le_card
private lemma _dl {α} {s t: Finset α}: Disjoint s t -> ∀ {a},a ∈ s -> a ∉ t:=Finset.disjoint_left.mp
private lemma _mu {α} [DecidableEq α] {s t: Finset α} {a}: a ∈ s ∪ t -> a ∈ s \/ a ∈ t:=Finset.mem_union.mp
private lemma _mim {α β} [DecidableEq β] {s: Finset α} {f: α -> β} {b}: b ∈ s.image f -> ∃ a ∈ s,f a = b:=Finset.mem_image.mp
private lemma _cud {α} [DecidableEq α] {s t: Finset α}: Disjoint s t -> (s ∪ t).card = s.card + t.card:=Finset.card_union_of_disjoint
private lemma _cin {α} [DecidableEq α] {s: Finset α} {a}: a ∉ s -> (insert a s).card = s.card + 1:=Finset.card_insert_of_notMem
private lemma bna {M: S} {c: Paint M 7} {A: Assign} (hA: Valid c A)
   (hmin: ∀ D,Valid c D->phi M A<=phi M D) {x y: V} (he: ({x,y}: B)∈remaining M A)
   {col: I} (hx: col∉used c A x) (hy: col∉used c A y): False :=
 (_mu ((no_add hA hmin he).symm▸mem_univ col)).elim hx hy
private lemma c2_eq_choose (n: Nat): c2 n=n.choose 2:=by
 rw [c2,Nat.choose_two_right]
private lemma hc2_mono {a b: Nat} (h: a<=b): c2 a<=c2 b:=by
 rw [c2_eq_choose,c2_eq_choose];exact Nat.choose_le_choose 2 h
set_option maxHeartbeats 800000 in
private lemma b14_swap_le_eight {L M: S} (hM: QuadCore L M)
   {c: Paint M 7}
   (hr6: ∀ D,Valid c D->(∀ F,Valid c F->phi M D<=phi M F)->∀ v,rdeg M D v<=6)
   (hno63: ∀ D,Valid c D->(∀ F,Valid c F->phi M D<=phi M F) ->
     ∀ v,rdeg M D v=6->ac D v=3->False)
   {A: Assign} (hA: Valid c A) (hmin: ∀ D,Valid c D->phi M A<=phi M D)
   {x y z: V} {f: I} (hrx: rdeg M A x=6)
   (hxy: ({x,y}: B)∈remaining M A)
   (hpyz: (({y,z}: B),f)∈A) (hfx: f∉used c A x) :
   5<=rdeg M A z/\pd M z<=8:=by
 have hge:=(swap_rdeg_ge hA hmin hxy hpyz hfx).2
 have hrz_ge5: 5<=rdeg M A z:=by omega
 have hrz_le6: rdeg M A z<=6:=hr6 A hA hmin z
 have hpd9: pd M z<=9:=pd_le_nine hM z
 have hsp:=residual_split hA z
 refine ⟨hrz_ge5,?_⟩
 by_cases hrz5: rdeg M A z=5
 · by_contra hgt
   have hacz: ac A z=4:=by omega
   let D: Assign:=insert (({x,y}: B),f) (A.erase (({y,z}: B),f))
   obtain ⟨hD,hphi,_,hDz,haczD,_,_,_⟩:=swap_tie_of_rdeg6_5 hA hrx hrz5 hxy hpyz hfx
   have hDmin: ∀ F,Valid c F->phi M D<=phi M F:=fun F hF=>hphi.symm▸hmin F hF
   change ac D z + 1 = ac A z at haczD
   exact hno63 D hD hDmin z hDz (by omega)
 · have hrz6: rdeg M A z=6:=by omega
   by_contra hgt
   have hacz: ac A z=3:=by omega
   exact hno63 A hA hmin z hrz6 hacz
private lemma b14_swap_add_of_rdeg5 {M: S} {c: Paint M 7}
   {A: Assign} (hA: Valid c A) (hmin: ∀ D,Valid c D->phi M A<=phi M D)
   {x y z: V} {f col: I} (hrx: rdeg M A x=6) (hrz: rdeg M A z=5)
   (hxy: ({x,y}: B)∈remaining M A)
   (hpyz: (({y,z}: B),f)∈A) (hfx: f∉used c A x)
   (hcz: col∉used c A z): col∈used c A y:=by
 by_contra hcy
 have hcolf: col≠f:=fun h=>hcy (h▸mem_union_right _ (mem_pc.mpr ⟨_,hpyz,by simp,rfl⟩))
 obtain ⟨hD,hphi,_,_,_,_,_,_⟩:=swap_tie_of_rdeg6_5 hA hrx hrz hxy hpyz hfx
 let D: Assign:=insert (({x,y}: B),f) (A.erase (({y,z}: B),f))
 have hDmin: ∀ F,Valid c F->phi M D<=phi M F:=fun F hF=>hphi.symm▸hmin F hF
 have hyzD: ({y,z}: B)∈remaining M D:=by
   have hxy' : ({y,x}: B)∈remaining M A := by rwa [Finset.pair_comm]
   have hDeq : D = insert (({y,x}: B),f) (A.erase (({y,z}: B),f)) := by simp only [D, Finset.pair_comm]
   rw [hDeq, mem_remaining_swap hA hpyz hxy']
   exact mem_insert_self _ _
 have hczD: col∉used c D z:=by
   intro hmem
   rcases _mu hmem with ht | hp
   · exact hcz (mem_union_left _ ht)
   · obtain ⟨p,hpD,hzp,hpc⟩:=mem_pc.mp hp
     rcases mem_insert.mp hpD with rfl | hpE
     · exact hcolf hpc.symm
     · exact hcz (mem_union_right _ (mem_pc.mpr ⟨p,(mem_erase.mp hpE).2,hzp,hpc⟩))
 have hcyD: col∉used c D y:=by
   intro hmem
   rcases _mu hmem with ht | hp
   · exact hcy (mem_union_left _ ht)
   · obtain ⟨p,hpD,hyp,hpc⟩:=mem_pc.mp hp
     rcases mem_insert.mp hpD with rfl | hpE
     · exact hcolf hpc.symm
     · exact hcy (mem_union_right _ (mem_pc.mpr ⟨p,(mem_erase.mp hpE).2,hyp,hpc⟩))
 exact bna hD hDmin hyzD hcyD hczD
private lemma b14_y5_props {L M: S} (hM: QuadCore L M)
   {c: Paint M 7} (hc: Proper c)
   (hr6: ∀ D,Valid c D->(∀ F,Valid c F->phi M D<=phi M F)->∀ v,rdeg M D v<=6)
   (hno63: ∀ D,Valid c D->(∀ F,Valid c F->phi M D<=phi M F) ->
     ∀ v,rdeg M D v=6->ac D v=3->False)
   {A: Assign} (hA: Valid c A) (hmin: ∀ D,Valid c D->phi M A<=phi M D)
   {x y1 y2: V} {f: I} (hrx: rdeg M A x=6)
   (hux3: (used c A x).card=3)
   (hy1: ({x,y1}: B)∈remaining M A) (hy2: ({x,y2}: B)∈remaining M A)
   (hp: (({y1,y2}: B),f)∈A) (hfx: f∉used c A x) :
   rdeg M A y2=5/\pd M y2<=8/\used c A y2=(univ: Finset I) \ used c A x /\
   2<=ac A y2/\7<=pd M y2:=by
 obtain ⟨hr5,hpd8⟩:=b14_swap_le_eight hM hr6 hno63 hA hmin hrx hy1 hp hfx
 have hsub: (univ: Finset I) \ used c A x⊆used c A y2:=by
   intro col hcol
   by_contra hcy
   exact bna hA hmin hy2 (_ms hcol).2 hcy
 have hF4: ((univ: Finset I) \ used c A x).card=4:=by
   rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hux3]
 have huc_ge4: 4<=(used c A y2).card:=(by rw [← hF4];exact _clc hsub)
 have huc:=used_card hc hA y2
 have hdb:=d_bound hM y2
 have hsp:=residual_split hA y2
 have hr_eq5: rdeg M A y2=5:=by omega
 have huc_eq4: (used c A y2).card=4:=by omega
 have hueq: used c A y2=(univ: Finset I) \ used c A x :=
   (eq_of_subset_of_card_le hsub (by omega)).symm
 exact ⟨hr_eq5,hpd8,hueq,by omega,by omega⟩
private lemma bw01 {L M: S} (hM: QuadCore L M)
   {c: Paint M 7} (hc: Proper c)
   {A: Assign} (hA: Valid c A) (hmin: ∀ D,Valid c D->phi M A<=phi M D)
   {x w y: V} {i: I}
   (hrx: rdeg M A x=6) (hux3: (used c A x).card=3)
   (hpw: (({x,w}: B),i)∈A)
   (hxy: ({x,y}: B)∈remaining M A)
   (hry: rdeg M A y=5)
   (huy: used c A y=(univ: Finset I) \ used c A x) :
   (univ: Finset I) \ used c A x⊆used c A w /\
   4<=rdeg M A w/\rdeg M A w<=5/\7<=pd M w /\
   ({w,y}: B)∉remaining M A:=by
 let F0:=(univ: Finset I) \ used c A x
 have hF0_4: F0.card=4:=by
   rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hux3]
 have _h184: i∈used c A x:=mem_union_right _ (mem_pc.mpr ⟨_,hpw,by simp,rfl⟩)
 have _h153: i∉used c A y:=by rw [huy];exact fun h=>(_ms h).2 _h184
 have hwy_ne: w≠y:=fun h=>by
   subst h
   exact (_ms hxy).2 (mem_image.mpr ⟨_,hpw,rfl⟩)
 have _h202: F0⊆used c A w:=by
   intro f hfF0
   by_contra hfw
   have hfx: f∉used c A x:=(_ms hfF0).2
   let D: Assign:=insert (({x,w}: B),f) (A.erase (({x,w}: B),i))
   obtain ⟨hD,hrem,_,hphi,hix,_h118⟩:=recolor_preserve_phi hA hpw hfx hfw
   have hDmin: ∀ F,Valid c F->phi M D<=phi M F:=fun F hF=>hphi.symm▸hmin F hF
   have hyx: y≠x:=(mem_pair_ne (_ms hxy).1).symm
   have hiyD: i∉used c D y:=by rw [_h118 y hyx hwy_ne.symm];exact _h153
   exact bna hD hDmin (hrem.symm▸hxy) hix hiyD
 have hr4: 4<=rdeg M A w:=by
   have hxy': ({y,x}: B)∈remaining M A:=by rw [Finset.pair_comm];exact hxy
   have hge:=(swap_rdeg_ge hA hmin hxy' hpw _h153).2
   omega
 have hi_in_w: i∈used c A w:=mem_union_right _ (mem_pc.mpr ⟨_,hpw,by simp,rfl⟩)
 have _h183: i∉F0:=fun h=>(_ms h).2 _h184
 have huw_ge5: 5<=(used c A w).card:=by
   have hs:=_clc (insert_subset hi_in_w _h202)
   rw [_cin _h183,hF0_4] at hs;exact hs
 have huc:=used_card hc hA w
 have hdb:=d_bound hM w
 have hsp:=residual_split hA w
 have hpd9:=pd_le_nine hM w
 have hr5: rdeg M A w<=5:=by omega
 have hpd7: 7<=pd M w:=by omega
 have hnowy: ({w,y}: B)∉remaining M A:=by
   intro hwyE
   have _h33: used c A w∪used c A y=univ:=by
     ext col;simp only [mem_union,mem_univ,iff_true]
     by_contra hne;push_neg at hne
     exact bna hA hmin hwyE hne.1 hne.2
   have hsub_u: used c A w∪used c A y=used c A w:=by
     rw [huy];exact union_eq_left.mpr _h202
   have hu7: (used c A w).card=7:=by
     rw [← hsub_u,_h33,card_univ,Fintype.card_fin]
   omega
 exact ⟨_h202,hr4,hr5,hpd7,hnowy⟩
private lemma minC2_le_sum {α: Type*} [DecidableEq α] (K: Finset α) (f: α->Nat)
   (hk1: 1<=K.card) (hk3: K.card<=3) (hf: ∀ a∈K,f a<=4) :
   minC2 K.card (∑ a∈K,f a) <= ∑ a∈K,c2 (f a):=by
 have hk_cases: K.card=1\/K.card=2\/K.card=3:=by omega
 rcases hk_cases with h1 | h2 | h3
 · obtain ⟨a,rfl⟩:=card_eq_one.mp h1
   have ha:=hf a (mem_singleton_self a)
   simp only [card_singleton,sum_singleton,minC2,c2]
   interval_cases (f a) <;> decide
 · obtain ⟨a,b,hab,rfl⟩:=card_eq_two.mp h2
   have ha:=hf a (by simp);have hb:=hf b (by simp)
   rw [card_pair hab,sum_pair hab,sum_pair hab]
   unfold minC2 c2
   interval_cases (f a) <;> interval_cases (f b) <;> decide
 · obtain ⟨a,b,d,hab,had,hbd,rfl⟩:=card_eq_three.mp h3
   have ha:=hf a (by simp);have hb:=hf b (by simp);have hd:=hf d (by simp)
   have hcard: ({a,b,d}: Finset α).card=3:=by
     rw [_cin (by simp [hab,had]),card_pair hbd]
   have hsum1: ∑ u∈({a,b,d}: Finset α),f u=f a+f b+f d:=by
     rw [sum_insert (by simp [hab,had]),sum_pair hbd];omega
   have hsum2: ∑ u∈({a,b,d}: Finset α),c2 (f u)=c2 (f a)+c2 (f b)+c2 (f d):=by
     rw [sum_insert (by simp [hab,had]),sum_pair hbd];omega
   rw [hcard,hsum1,hsum2]
   unfold minC2 c2
   interval_cases (f a) <;> interval_cases (f b) <;> interval_cases (f d) <;> decide
private lemma cclg {L M: S} (hL: QuadFrame L) (hM: QuadCore L M)
   {c: Paint M 7} (hc: Proper c) {A: Assign} (hA: Valid c A)
   {x: V} {Y W: B}
   (hY6: Y.card=6) (_h5: Disjoint Y W) (hxY: x∉Y)
   (hpart: insert x (Y∪W)=univ)
   {f: I} (hfx: f∉used c A x) (hpos: 1<=csz c f)
   {mc: Nat} (hmc: csz c f<=mc) (hmc3: mc<=3)
   (_h30: ∀ y∈Y,f∈used c A y)
   (hq1: (A.filter fun p=>p.2=f/\(p.1∩Y).card=2).card<=1) :
   let pf:=(A.filter fun p=>p.2=f/\(p.1∩Y).card=1).card
   let qf:=(A.filter fun p=>p.2=f/\(p.1∩Y).card=2).card
   let kf:=csz c f
   pf<=5/\pf+2*qf<=6/\1<=kf/\kf<=mc /\
   2*pf+2*qf+3*kf<=11/\6 - pf - 2*qf<=4*kf /\
   colCost mc pf qf kf <= ∑ T∈cblk c f,c2 (T.1∩Y).card:=by
 intro pf qf kf
 let Af1:=A.filter fun p=>p.2=f/\(p.1∩Y).card=1
 let Af2:=A.filter fun p=>p.2=f/\(p.1∩Y).card=2
 let Af:=Af1∪Af2
 have _h194: Disjoint Af1 Af2:=by
   rw [disjoint_left];intro p h1 h2
   have c1:=(_mf h1).2.2;have c2':=(_mf h2).2.2;omega
 have _h75: (Af: Set Entry).PairwiseDisjoint (fun p=>p.1):=by
   intro p hp q hq hpq
   have hp': p∈A/\p.2=f:=by
     rcases _mu hp with h | h <;> exact ⟨(_mf h).1,(_mf h).2.1⟩
   have hq': q∈A/\q.2=f:=by
     rcases _mu hq with h | h <;> exact ⟨(_mf h).1,(_mf h).2.1⟩
   exact (hA.2 p hp'.1 q hq'.1 hpq).2 (hp'.2.trans hq'.2.symm)
 have _h31: (cblk c f: Set ↑(Triples M)).PairwiseDisjoint (fun T=>T.1):=by
   intro T hT U hU hTU
   by_contra hnd;rw [Finset.not_disjoint_iff] at hnd;obtain ⟨v,hvT,hvU⟩:=hnd
   exact hc T U hTU ⟨v,_mir ⟨hvT,hvU⟩⟩ ((_mf hT).2.trans (_mf hU).2.symm)
 have _h156: Disjoint (Af.biUnion fun p=>p.1) ((cblk c f).biUnion fun T=>T.1):=by
   rw [disjoint_left];intro v hv1 hv2
   obtain ⟨p,hp,hvp⟩:=mem_biUnion.mp hv1
   obtain ⟨T,hT,hvT⟩:=mem_biUnion.mp hv2
   have hp': p∈A/\p.2=f:=by
     rcases _mu hp with h | h <;> exact ⟨(_mf h).1,(_mf h).2.1⟩
   exact _dl ((hA.1 p hp'.1).2 T ((_mf hT).2.trans hp'.2.symm)) hvT hvp
 have hAf_card_u: (Af.biUnion fun p=>p.1).card=2*pf+2*qf:=by
   rw [card_biUnion _h75]
   calc ∑ p∈Af,p.1.card = ∑ _p∈Af,2:=sum_congr rfl fun p hp=>by
           rcases _mu hp with h | h <;> exact pair2 (hA.1 p (_mf h).1).1
     _=2*Af.card:=by rw [sum_const,smul_eq_mul,mul_comm]
     _=2*pf+2*qf:=by change 2*(Af1∪Af2).card=2*Af1.card+2*Af2.card;rw [_cud _h194];omega
 have hTf_card_u: 3*kf<=((cblk c f).biUnion fun T=>T.1).card:=by
   rw [card_biUnion _h31]
   calc 3*kf = ∑ _T∈cblk c f,3:=by rw [sum_const,smul_eq_mul,mul_comm];rfl
     _ <= ∑ T∈cblk c f,T.1.card:=sum_le_sum fun T _=>(_mf T.2).2
 have hnotx_u: x∉(Af.biUnion fun p=>p.1)∪((cblk c f).biUnion fun T=>T.1):=by
   intro hx;rcases _mu hx with h1 | h2
   · obtain ⟨p,hp,hxp⟩:=mem_biUnion.mp h1
     rcases _mu hp with h | h <;>
       exact hfx (mem_union_right _ (mem_pc.mpr ⟨p,(_mf h).1,hxp,(_mf h).2.1⟩))
   · obtain ⟨T,hT,hxT⟩:=mem_biUnion.mp h2
     exact hfx (mem_union_left _ (mem_tc.mpr ⟨T,hxT,(_mf hT).2⟩))
 have h2p2q3k: 2*pf+2*qf+3*kf<=11:=by
   have hsub: (Af.biUnion fun p=>p.1)∪((cblk c f).biUnion fun T=>T.1)⊆(univ: Finset V).erase x :=
     fun v hv=>mem_erase.mpr ⟨fun h=>hnotx_u (h▸hv),mem_univ v⟩
   have hc11:=_clc hsub
   rw [_cud _h156,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] at hc11
   omega
 have hY_cov: Y⊆(Af.biUnion fun p=>p.1∩Y)∪((cblk c f).biUnion fun T=>T.1∩Y):=by
   intro y hyY
   rcases _mu (_h30 y hyY) with ht | hp
   · obtain ⟨T,hyT,hTf⟩:=mem_tc.mp ht
     exact mem_union_right _ (mem_biUnion.mpr ⟨T,_mfr ⟨mem_attach _ _,hTf⟩,_mir ⟨hyT,hyY⟩⟩)
   · obtain ⟨p,hpA,hyp,hpf⟩:=mem_pc.mp hp
     have hp2:=pair2 (hA.1 p hpA).1
     have hge1: 1<=(p.1∩Y).card:=Finset.one_le_card.mpr ⟨y,_mir ⟨hyp,hyY⟩⟩
     have hle2: (p.1∩Y).card<=2:=(_clc inter_subset_left).trans (le_of_eq hp2)
     rcases (show (p.1∩Y).card=1\/(p.1∩Y).card=2 by omega) with hc1 | hc2
     · exact mem_union_left _ (mem_biUnion.mpr ⟨p,mem_union_left _ (_mfr ⟨hpA,hpf,hc1⟩),_mir ⟨hyp,hyY⟩⟩)
     · exact mem_union_left _ (mem_biUnion.mpr ⟨p,mem_union_right _ (_mfr ⟨hpA,hpf,hc2⟩),_mir ⟨hyp,hyY⟩⟩)
 have hdisj_AY: Disjoint (Af.biUnion fun p=>p.1∩Y) ((cblk c f).biUnion fun T=>T.1∩Y):=by
   rw [disjoint_left];intro v hv1 hv2
   obtain ⟨p,hp,hvp⟩:=mem_biUnion.mp hv1
   obtain ⟨T,hT,hvT⟩:=mem_biUnion.mp hv2
   exact _dl _h156
     (mem_biUnion.mpr ⟨p,hp,(_mi hvp).1⟩)
     (mem_biUnion.mpr ⟨T,hT,(_mi hvT).1⟩)
 have _h205: (Af.biUnion fun p=>p.1∩Y).card=pf+2*qf:=by
   rw [card_biUnion (fun p hp q hq hpq=>(_h75 hp hq hpq).mono inter_subset_left inter_subset_left),
       sum_union _h194]
   have h1: ∑ p∈Af1,(p.1∩Y).card=pf:=by
     rw [sum_congr rfl fun p hp=>(_mf hp).2.2,sum_const,smul_eq_mul,mul_one]
   have h2: ∑ p∈Af2,(p.1∩Y).card=2*qf:=by
     rw [sum_congr rfl fun p hp=>(_mf hp).2.2,sum_const,smul_eq_mul,mul_comm]
   omega
 have _h199: ((cblk c f).biUnion fun T=>T.1∩Y).card = ∑ T∈cblk c f,(T.1∩Y).card :=
   card_biUnion (fun T hT U hU hTU=>(_h31 hT hU hTU).mono inter_subset_left inter_subset_left)
 have hYeq: (Af.biUnion fun p=>p.1∩Y)∪((cblk c f).biUnion fun T=>T.1∩Y)=Y:=by
   refine Subset.antisymm (union_subset (biUnion_subset.mpr fun _ _=>inter_subset_right)
     (biUnion_subset.mpr fun _ _=>inter_subset_right)) hY_cov
 have _h128: ∑ T∈cblk c f,(T.1∩Y).card=6 - pf - 2*qf/\pf+2*qf<=6:=by
   have hc':=congrArg Finset.card hYeq
   rw [_cud hdisj_AY,_h205,_h199,hY6] at hc'
   omega
 have hTle4: ∀ T∈cblk c f,(T.1∩Y).card<=4:=fun T _ =>
   (_clc inter_subset_left).trans (QuadFrame.maxSize hL T.1 (QuadCore.subset hM (_mf T.2).1))
 have hs4k: 6 - pf - 2*qf<=4*kf:=by
   rw [← _h128.1]
   calc ∑ T∈cblk c f,(T.1∩Y).card <= ∑ _T∈cblk c f,4:=sum_le_sum hTle4
     _=4*kf:=by rw [sum_const,smul_eq_mul,mul_comm];rfl
 have hmc_le: minC2 kf (6 - pf - 2*qf) <= ∑ T∈cblk c f,c2 (T.1∩Y).card:=by
   rw [← _h128.1]
   exact minC2_le_sum (cblk c f) (fun T=>(T.1∩Y).card) hpos (hmc.trans hmc3) hTle4
 have hcol: colCost mc pf qf kf=minC2 kf (6 - pf - 2*qf):=by
   unfold colCost
   have h1: (5<pf||1<qf||6<pf+2*qf||kf==0||mc<kf||11<2*pf+2*qf+3*kf)=false:=by
     simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not,beq_eq_false_iff_ne]
     refine ⟨⟨⟨⟨⟨by omega,by omega⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩
   rw [if_neg (by simp [h1])]
 exact ⟨by omega,_h128.2,hpos,hmc,h2p2q3k,hs4k,(by rw [hcol];exact hmc_le)⟩
private lemma bal_mc2_of_hit_le2 {M: S} {c: Paint M 7} (hc: Proper c)
   (hbal: ∀ c': Paint M 7,Proper c'->balScore c<=balScore c')
   {j f: I} {U: ↑(Triples M)} (hcsz1: csz c j=1) (hUc: c U=j)
   (hbad: ∀ (S: Finset V),S=U.1.filter (fun v=>∃ T∈cblk c f,v∈T.1)->S.card<=2) :
   csz c f<=2:=by
 by_contra hgt
 have hge3: 3<=csz c f:=by omega
 have hUonly: ∀ U'∈cblk c j,U'=U:=by
   intro U' hU'
   have hUin: U∈cblk c j:=_mfr ⟨mem_attach _ _,hUc⟩
   obtain ⟨Z,hZ⟩:=card_eq_one.mp hcsz1
   have h1: U∈({Z}: Finset ↑(Triples M)):=hZ▸hUin
   have h2: U'∈({Z}: Finset ↑(Triples M)):=hZ▸hU'
   simp only [mem_singleton] at h1 h2;rw [h2,h1]
 let S: Finset V:=U.1.filter (fun v=>∃ T∈cblk c f,v∈T.1)
 have hcard: csz c f<=S.card:=by
   have hhit: ∀ T∈cblk c f,∃ v∈U.1,v∈T.1:=by
     intro T hT
     have hTf: c T=f:=(_mf hT).2
     obtain ⟨U',hU',v,hv⟩:=rebalance_one hc hbal (T:=T) (j:=j) (by rw [hTf];omega)
     rw [hUonly U' hU'] at hv
     exact ⟨v,(_mi hv).2,(_mi hv).1⟩
   choose g hgU hgT using hhit
   have hinj: ∀ T (hT: T∈cblk c f) T' (hT': T'∈cblk c f),g T hT=g T' hT'->T=T':=by
     intro T hT T' hT' heq
     by_contra hne
     exact hc T T' hne ⟨g T hT,_mir ⟨hgT T hT,heq▸hgT T' hT'⟩⟩
       ((_mf hT).2.trans (_mf hT').2.symm)
   have hbij: (cblk c f).attach.card<=S.card:=by
     refine card_le_card_of_injOn (fun x=>g x.1 x.2) ?_ ?_
     · intro x _;exact _mfr ⟨hgU x.1 x.2,x.1,x.2,hgT x.1 x.2⟩
     · intro x _ y _ h;exact Subtype.ext (hinj x.1 x.2 y.1 y.2 h)
   rw [card_attach] at hbij;exact hbij
 have:=hbad S rfl
 omega
private lemma hpd_w01_aux {r a u t p r0 u0: Nat}
    (h1: r + a = p) (h2: u = t + a) (h3: p + 2 * t ≤ 11)
    (h4: u0 ≤ u) (h5: r0 ≤ r) (h6: 1 ≤ a) :
    r0 + max 1 (2 * u0 + r0 - 11) ≤ p:=by omega
private lemma rf0_ny2_le {R T sp2 P yS wS t0 t1 t2 t3 t4 m0 m1 m2 m3 m4: Nat}
  (h1: R + 3 <= T) (h2: T <= 13) (h3: sp2 + 6 * T <= 126) (h4: yS = 22 - P) (h5: 3 * R <= yS + wS)
  (h6: wS = t0 + t1 + t2 + t3 + t4) (a0: t0 <= m0) (a1: t1 <= m1) (a2: t2 <= m2) (a3: t3 <= m3) (a4: t4 <= m4) :
  R <= min (min 13 ((126 - sp2) / 6) - 3) (min ((22 - P + m0 + m1 + m2 + m3 + m4) / 3) 12):=by omega
private lemma rf0_e0_le {R T mT exT P yS wS t0 t1 t2 t3 t4 m0 m1 m2 m3 m4: Nat}
  (h1: R + 3 + exT <= T) (h2: T <= mT) (h2b: mT <= 13) (h4: yS = 24 - P) (h5: 3 * R <= yS + wS)
  (h6: wS = t0 + t1 + t2 + t3 + t4) (a0: t0 <= m0) (a1: t1 <= m1) (a2: t2 <= m2) (a3: t3 <= m3) (a4: t4 <= m4) :
  R <= min (mT - 3 - exT) (min ((24 - P + (m0 + m1 + m2 + m3 + m4)) / 3) 12):=by omega
private lemma b13_m0_canon (b1 b2 b4 : Bool) :
    let m := b2n false + 2 * b2n b1 + 4 * b2n b2 + 8 * b2n false + 16 * b2n b4
    m = 0 ∨ m = 2 ∨ m = 4 ∨ m = 6 ∨ m = 16 ∨ m = 18 ∨ m = 20 ∨ m = 22 := by
  cases b1 <;> cases b2 <;> cases b4 <;> decide

private lemma b13_ite_dec (P : Prop) [Decidable P] :
    (if P then (1 : Nat) else 0) = if decide P = true then 1 else 0 := by
  by_cases h : P <;> simp [h]

private lemma b13_one_add_ge2 (n : Nat) (h1 : 1 ≤ n) :
    1 + b2n (decide (2 ≤ n)) ≤ n := by
  by_cases h : 2 ≤ n <;> simp [b2n, h] <;> omega

private lemma b13_inter_card_eq_sum {α : Type*} [DecidableEq α] (s t : Finset α) :
    (s ∩ t).card = ∑ x ∈ t, if x ∈ s then 1 else 0 := by
  rw [← sum_filter, filter_mem_eq_inter, inter_comm, card_eq_sum_ones]

private lemma b13_filter_card_eq_sum {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
  rw [← sum_filter, card_eq_sum_ones]


private lemma b13_disj_ite1 {α : Type*} [DecidableEq α] (b0 b1 : Bool) {a0 a1 : α} (h01 : a0 ≠ a1) :
    Disjoint (if b0 = true then ({a0} : Finset α) else ∅) (if b1 = true then {a1} else ∅) := by
  cases b0 <;> cases b1 <;> simp [h01]

private lemma b13_disj_ite2 {α : Type*} [DecidableEq α] (b0 b1 b2 : Bool) {a0 a1 a2 : α} (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    Disjoint ((if b0 = true then ({a0} : Finset α) else ∅) ∪ (if b1 = true then {a1} else ∅)) (if b2 = true then {a2} else ∅) := by
  cases b0 <;> cases b1 <;> cases b2 <;> simp [h02, h12, h02.symm, h12.symm]

private lemma cU_eq_true {m0 m1 ew badE bm csz2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 t0 t1 : Nat}
    (hok :
      let bu0:=1+b2n (bit m1 0)*2
      let bu1:=2+b2n (bit m0 1)
      let bu2:=4+b2n (bit m0 2)+b2n (bit m1 2)*2
      let bu3:=4+b2n (bit m0 3)+b2n (bit m1 3)*2
      let bu4:=b2n (bit m0 4)+b2n (bit m1 4)*2
      let td0:=b2n (bit m1 0)
      let td1:=b2n (bit m0 1)
      let td2:=1+b2n (bit m0 2)+b2n (bit m1 2)
      let td3:=1+b2n (bit m0 3)+b2n (bit m1 3)
      let td4:=b2n (bit m0 4)+b2n (bit m1 4)
      let mf0:=if !bit bm 0 then 4 else p0
      let mf1:=if !bit bm 1 then 4 else p1
      let mf2:=p2
      let mf3:=p3
      let mf4:=p4
      let cap0:=min (if r0==6||0<p0 then 8 else 9) (11 - 2*td0)
      let cap1:=min (if r1==6||0<p1 then 8 else 9) (11 - 2*td1)
      let cap2:=min (if r2==6||0<p2 then 8 else 9) (11 - 2*td2)
      let cap3:=min (if r3==6||0<p3 then 8 else 9) (11 - 2*td3)
      let cap4:=min (if r4==6||0<p4 then 8 else 9) (11 - 2*td4)
      let ma0:=cap0 - r0;let ma1:=cap1 - r1;let ma2:=cap2 - r2;let ma3:=cap3 - r3;let ma4:=cap4 - r4
      let fA0:=pop3 (diff3 (diff3 u0 bu0) csz2)
      let fA1:=pop3 (diff3 (diff3 u1 bu1) csz2)
      let fA2:=pop3 (diff3 (diff3 u2 bu2) csz2)
      let fA3:=pop3 (diff3 (diff3 u3 bu3) csz2)
      let fA4:=pop3 (diff3 (diff3 u4 bu4) csz2)
      let uM0:=pop3 u0+mf0;let uM1:=pop3 u1+mf1
      let uM2:=pop3 u2+mf2;let uM3:=pop3 u3+mf3;let uM4:=pop3 u4+mf4
      let na0:=max (1+p0+fA0) (2*uM0+r0 - 11)
      let na1:=max (1+p1+fA1) (2*uM1+r1 - 11)
      let na2:=max (p2+fA2) (2*uM2+r2 - 11)
      let na3:=max (p3+fA3) (2*uM3+r3 - 11)
      let na4:=max (p4+fA4) (2*uM4+r4 - 11)
      let uh0:=min 7 (min (4+pop3 u0) ((11 - r0+ma0) / 2))
      let uh1:=min 7 (min (4+pop3 u1) ((11 - r1+ma1) / 2))
      let uh2:=min 7 (min (4+pop3 u2) ((11 - r2+ma2) / 2))
      let uh3:=min 7 (min (4+pop3 u3) ((11 - r3+ma3) / 2))
      let uh4:=min 7 (min (4+pop3 u4) ((11 - r4+ma4) / 2))
      let okU :=
        sub3 bu0 u0&&sub3 bu1 u1&&sub3 bu2 u2&&sub3 bu3 u3&&sub3 bu4 u4 &&
        na0<=ma0&&na1<=ma1&&na2<=ma2&&na3<=ma3&&na4<=ma4 &&
        uM0<=uh0&&uM1<=uh1&&uM2<=uh2&&uM3<=uh3&&uM4<=uh4 &&
        r0+pop3 u0+td0+p0<=11&&r1+pop3 u1+td1+p1<=11 &&
        r2+pop3 u2+td2+p2<=11&&r3+pop3 u3+td3+p3<=11 &&
        r4+pop3 u4+td4+p4<=11
      let okE :=
        (!bit ew 0||(or3 u0 u1==7&&7+pop3 (and3 u0 u1)<=uh0+uh1)) &&
        (!bit ew 1||(or3 u0 u2==7&&7+pop3 (and3 u0 u2)<=uh0+uh2)) &&
        (!bit ew 2||(or3 u0 u3==7&&7+pop3 (and3 u0 u3)<=uh0+uh3)) &&
        (!bit ew 3||(or3 u0 u4==7&&7+pop3 (and3 u0 u4)<=uh0+uh4)) &&
        (!bit ew 4||(or3 u1 u2==7&&7+pop3 (and3 u1 u2)<=uh1+uh2)) &&
        (!bit ew 5||(or3 u1 u3==7&&7+pop3 (and3 u1 u3)<=uh1+uh3)) &&
        (!bit ew 6||(or3 u1 u4==7&&7+pop3 (and3 u1 u4)<=uh1+uh4)) &&
        (!bit ew 7||(or3 u2 u3==7&&7+pop3 (and3 u2 u3)<=uh2+uh3)) &&
        (!bit ew 8||(or3 u2 u4==7&&7+pop3 (and3 u2 u4)<=uh2+uh4)) &&
        (!bit ew 9||(or3 u3 u4==7&&7+pop3 (and3 u3 u4)<=uh3+uh4))
      let e0:=degW ew 0;let e1:=degW ew 1;let e2:=degW ew 2;let e3:=degW ew 3;let e4:=degW ew 4
      let nw0:=r0 - e0;let nw1:=r1 - e1;let nw2:=r2 - e2;let nw3:=r3 - e3;let nw4:=r4 - e4
      let eRYW:=nw0+nw1+nw2+nw3+nw4
      let P:=p0+p1+p2+p3+p4
      let sp:=14+(r0+na0+nw0+p0)+(r1+na1+nw1+p1)+(r2+na2+nw2+p2) +
                     (r3+na3+nw3+p3)+(r4+na4+nw4+p4)
      let rem0:=11 - r0 - pop3 u0 - td0 - p0
      let rem1:=11 - r1 - pop3 u1 - td1 - p1
      let rem2:=11 - r2 - pop3 u2 - td2 - p2
      let rem3:=11 - r3 - pop3 u3 - td3 - p3
      let rem4:=11 - r4 - pop3 u4 - td4 - p4
      let mt0:=min (4 - p0) (rem0 / 2)
      let mt1:=min (4 - p1) (rem1 / 2)
      let mt2:=min (4 - p2) (rem2 / 2)
      let mt3:=min (4 - p3) (rem3 / 2)
      let mt4:=min (4 - p4) (rem4 / 2)
      let sumMt:=mt0+mt1+mt2+mt3+mt4
      let blkW:=b2n (mt0==0)+b2n (mt1==0)*2+b2n (mt2==0)*4+b2n (mt3==0)*8+b2n (mt4==0)*16
      let wm:=fun c excl =>
        b2n (!bit excl 0&&bit u0 c&&1<=rem0) +
        b2n (!bit excl 1&&bit u1 c&&1<=rem1)*2 +
        b2n (!bit excl 2&&bit u2 c&&1<=rem2)*4 +
        b2n (!bit excl 3&&bit u3 c&&1<=rem3)*8 +
        b2n (!bit excl 4&&bit u4 c&&1<=rem4)*16
      let t2_0:=if bit csz2 0 then B13Diff.bT2_ex (wm 0 (m0+(if bit m0 0 then 0 else 1))) badE else 0
      let t2_1:=if bit csz2 1 then B13Diff.bT2_ex (wm 1 (m1+(if bit m1 1 then 0 else 2))) badE else 0
      let t2_2:=if bit csz2 2 then B13Diff.bT2_ex (wm 2 12) badE else 0
      let c2Ex:=c2 t2_0+c2 t2_1+c2 t2_2
      let maxT2:=min 13 ((126 - sp) / 6)
      let exT:=pop3 csz2
      let maxR2:=min (maxT2 - 3 - exT) (min ((24 - P+sumMt) / 3) 12)
      let nv0:=nw0+(if r0==5 then p0 else 0)
      let nv1:=nw1+(if r1==5 then p1 else 0)
      let nv2:=nw2+(if r2==5 then p2 else 0)
      let nv3:=nw3+(if r3==5 then p3 else 0)
      let nv4:=nw4+(if r4==5 then p4 else 0)
      let req:=fun c init =>
        let r:=init
        let r:=if !bit u0 c then max r nv0 else r
        let r:=if !bit u1 c then max r nv1 else r
        let r:=if !bit u2 c then max r nv2 else r
        let r:=if !bit u3 c then max r nv3 else r
        if !bit u4 c then max r nv4 else r
      let req0:=req 0 (if bit bm 0 then 6 else 0)
      let req1:=req 1 (if bit bm 1 then 6 else 0)
      let req2:=req 2 0
      let sl0:=min (ma0 - 1 - p0) (6 - (nw0+p0))
      let sl1:=min (ma1 - 1 - p1) (6 - (nw1+p1))
      let sl2:=min (ma2 - p2) (6 - (nw2+p2))
      let sl3:=min (ma3 - p3) (6 - (nw3+p3))
      let sl4:=min (ma4 - p4) (6 - (nw4+p4))
      let totSl:=sl0+sl1+sl2+sl3+sl4
      let aCapC:=fun c =>
        b2n (0<sl0&&!bit bu0 c&&bit u0 c) +
        b2n (0<sl1&&!bit bu1 c&&bit u1 c) +
        b2n (0<sl2&&!bit bu2 c&&bit u2 c) +
        b2n (0<sl3&&!bit bu3 c&&bit u3 c) +
        b2n (0<sl4&&!bit bu4 c&&bit u4 c)
      let aCap0:=aCapC 0;let aCap1:=aCapC 1;let aCap2:=aCapC 2
      let sA:=min totSl (aCap0+aCap1+aCap2)
      let hb:=12+P - eRYW
      let mc2 :=
        !bit csz2 2 ||
        (!bit csz2 0&&pop5 m0+t0 - pop5 (and5 m0 blkW)<=2) ||
        (!bit csz2 1&&pop5 m1+t1 - pop5 (and5 m1 blkW)<=2)
      let dpv:=if mc2 then tbl4_2 P (min maxR2 8) else tbl4_3 P maxR2
      let usedC2:=c2 t0+c2 t1+c2Ex+dpv
      let remQ:=15 - usedC2
      let c0m:=max req0 (t0+t2_0)
      let c1m:=max req1 (t1+t2_1)
      let c2m:=max req2 t2_2
      let tt:=t0+t1+t2_0+t2_1+t2_2
      let covMin:=c0m+c1m+c2m
      let qNeed :=
        (if !bit csz2 0&&t0+aCap0<req0 then (req0 - t0 - aCap0+1) / 2 else 0) +
        (if !bit csz2 1&&t1+aCap1<req1 then (req1 - t1 - aCap1+1) / 2 else 0) +
        (if !bit csz2 2&&aCap2<req2 then (req2 - aCap2+1) / 2 else 0)
      okU = true ∧ okE = true ∧ sp ≤ 72 ∧ 7 ≤ maxT2 ∧ 3 + exT ≤ maxT2 ∧ 4 ≤ maxR2 ∧
      3 - pop5 m0 ≤ t0 ∧ t0 ≤ 4 - pop5 m0 ∧ 3 - pop5 m1 ≤ t1 ∧ t1 ≤ 4 - pop5 m1 ∧
      usedC2 ≤ 15 ∧ c0m ≤ 6 ∧ c1m ≤ 6 ∧ c2m ≤ 6 ∧
      tt + covMin ≤ hb ∧ 2 * covMin ≤ hb + sA + 2 * remQ ∧ qNeed ≤ remQ) :
    B13Diff.cU_ex m0 m1 ew badE bm csz2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 = true := by
  extract_lets at hok
  obtain ⟨hokU, hokE, hsp72, hT7, hTex, hR4, ht0l, ht0h, ht1l, ht1h,
    hused15, hc0_6, hc1_6, hc2_6, htt_cov, h2cov, hqNeed15⟩ := hok
  unfold B13Diff.cU_ex
  extract_lets
  rw [if_neg (by simp [hokU, hokE]),
      if_neg (Nat.not_lt.mpr hsp72),
      if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]; exact ⟨hT7, hTex⟩),
      if_neg (Nat.not_lt.mpr hR4)]
  refine aR_eq_true ht0l ht0h <| aR_eq_true ht1l ht1h ?_
  have hand : ∀ a b : Bool, a = true → b = true → (a && b) = true := by decide
  exact decide_eq_true (hand _ _ (hand _ _ (hand _ _ (hand _ _ (hand _ _ (hand _ _
    (decide_eq_true hused15) (decide_eq_true hc0_6)) (decide_eq_true hc1_6)) (decide_eq_true hc2_6))
    (decide_eq_true htt_cov)) (decide_eq_true h2cov)) (decide_eq_true hqNeed15))

private lemma ax_sum5 {t s a b c d e A B C D E : Nat} (h : t = s) (h' : s = a+b+c+d+e) (ha : a ≤ A) (hb : b ≤ B)
   (hc : c ≤ C) (hd : d ≤ D) (he : e ≤ E) : t ≤ A+B+C+D+E := by omega

private lemma ax_need {c : Prop} [Decidable c] {x y : Nat} (h : c → x ≤ y) : (if c then x else 0) ≤ y := by
  by_cases hc : c
  · rw [if_pos hc]; exact h hc
  · rw [if_neg hc]; exact Nat.zero_le _

private lemma ax_q {r ac a d v t c ty : Nat} (hcov : max r c ≤ v) (hu : v ≤ ty+a+2*d) (ht : ty = t) (ha : a ≤ ac)
   (hlt : t+ac < r) : (r-t-ac+1)/2 ≤ d := by omega

private lemma ax_q2 {r ac a d v c ty : Nat} (hcov : max r c ≤ v) (hu : v ≤ ty+a+2*d) (ht : ty = 0) (ha : a ≤ ac)
   (hlt : ac < r) : (r-ac+1)/2 ≤ d := by omega

private lemma ax_tt {a b c d e X c0 c1 c2 v0 v1 v2 N : Nat} (h : a+b+c+d+e ≤ X) (h0 : c0 ≤ v0) (h1 : c1 ≤ v1)
   (h2 : c2 ≤ v2) (hb : X+(v0+v1+v2) ≤ N) : (a+b+c+d+e)+(c0+c1+c2) ≤ N := by omega

private lemma ax_2cov {c0 c1 c2 v0 v1 v2 y0 y1 y2 a0 a1 a2 d0 d1 d2 N sA D E : Nat} (h0 : c0 ≤ v0) (h1 : c1 ≤ v1)
   (h2 : c2 ≤ v2) (k0 : v0 ≤ y0+a0+2*d0) (k1 : v1 ≤ y1+a1+2*d1) (k2 : v2 ≤ y2+a2+2*d2)
   (hb : (y0+y1+y2)+(v0+v1+v2) ≤ N) (hs : a0+a1+a2 ≤ sA) (he : E = d0+d1+d2) (hp : D+E ≤ 15) :
   2*(c0+c1+c2) ≤ N+sA+2*(15-D) := by omega

private lemma ax_tot {t s x0 x1 x2 a b c d e A B C D E : Nat} (h1 : t = x0+x1+x2) (h2 : t = s) (h3 : s = a+b+c+d+e)
   (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) (hd : d ≤ D) (he : e ≤ E) : x0+x1+x2 ≤ A+B+C+D+E := by omega

private lemma ax_one {a b n : Nat} (h : a+b+1 ≤ n) : 1+a+b ≤ n := by omega

private lemma ax_need15 {q D E : Nat} (hq : q ≤ E) (hp : D+E ≤ 15) : q ≤ 15-D := by omega

private lemma cutm_ew (hCutm : B13Decide.CutmProp) (hDp : DpB13Ok)
   {m0 m1 e9 ew bm csz2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 : Nat}
   (hew : ew = ewOf9 e9) (he9 : e9 <= 511) (h7 : bit ew 7 = false)
   (hdisj : d10 ew (or10 (mF 12) (or10 (mF m0) (mF m1))) = true)
   (hP16 : p0 + p1 + p2 + p3 + p4 <= 16)
   (hp0 : p0 <= mp0 (b2n (bit m1 0)) 0 (degW ew 0) 1)
   (hp1 : p1 <= mp0 (b2n (bit m0 1)) 0 (degW ew 1) 1)
   (hp2 : p2 <= mp0 (1 + b2n (bit m0 2) + b2n (bit m1 2)) 0 (degW ew 2) 0)
   (hp3 : p3 <= mp0 (1 + b2n (bit m0 3) + b2n (bit m1 3)) 0 (degW ew 3) 0)
   (hp4 : p4 <= mp0 (b2n (bit m0 4) + b2n (bit m1 4)) 0 (degW ew 4) 0)
   (hr0 : (if 0 < p0 then 5 else degW ew 0) <= r0 ∧ r0 <= (if 0 < p0 then 6 else degW ew 0))
   (hr1 : (if 0 < p1 then 5 else degW ew 1) <= r1 ∧ r1 <= (if 0 < p1 then 6 else degW ew 1))
   (hr2 : (if 0 < p2 then 5 else degW ew 2) <= r2 ∧ r2 <= (if 0 < p2 then 6 else degW ew 2))
   (hr3 : (if 0 < p3 then 5 else degW ew 3) <= r3 ∧ r3 <= (if 0 < p3 then 6 else degW ew 3))
   (hr4 : (if 0 < p4 then 5 else degW ew 4) <= r4 ∧ r4 <= (if 0 < p4 then 6 else degW ew 4))
   (hv0 : vW (b2n (bit m1 0)) 0 (pop3 (1 + b2n (bit m1 0) * 2)) (degW ew 0) 1 p0 r0 = true)
   (hv1 : vW (b2n (bit m0 1)) 0 (pop3 (2 + b2n (bit m0 1))) (degW ew 1) 1 p1 r1 = true)
   (hv2 : vW (1 + b2n (bit m0 2) + b2n (bit m1 2)) 0 (pop3 (4 + b2n (bit m0 2) + b2n (bit m1 2) * 2)) (degW ew 2) 0 p2 r2 = true)
   (hv3 : vW (1 + b2n (bit m0 3) + b2n (bit m1 3)) 0 (pop3 (4 + b2n (bit m0 3) + b2n (bit m1 3) * 2)) (degW ew 3) 0 p3 r3 = true)
   (hv4 : vW (b2n (bit m0 4) + b2n (bit m1 4)) 0 (pop3 (b2n (bit m0 4) + b2n (bit m1 4) * 2)) (degW ew 4) 0 p4 r4 = true)
   (_h25 : (r0 - degW ew 0) + (r1 - degW ew 1) + (r2 - degW ew 2) + (r3 - degW ew 3) + (r4 - degW ew 4) <=
     12 + (p0 + p1 + p2 + p3 + p4))
   (_h92 : 39 + (3 - pop5 m0 + (3 - pop5 m1)) +
     (r0 + pop3 u0 + p0 + (r0 - degW ew 0)) + (r1 + pop3 u1 + p1 + (r1 - degW ew 1)) +
     (r2 + pop3 u2 + p2 + (r2 - degW ew 2)) + (r3 + pop3 u3 + p3 + (r3 - degW ew 3)) +
     (r4 + pop3 u4 + p4 + (r4 - degW ew 4)) <= 100)
   (hbm : bm <= 3) (hcsz2 : csz2 <= 7)
   (hbadC : (!bit csz2 2 && ((!bit csz2 0 && pop5 (and5 m0 12) == 0) || (!bit csz2 1 && pop5 (and5 m1 12) == 0))) = false)
   (hu0 : u0 <= 7) (hu1 : u1 <= 7) (hu2 : u2 <= 7) (hu3 : u3 <= 7) (hu4 : u4 <= 7)
   (hUm : cU m0 m1 ew (or10 ew (or10 (mF 12) (or10 (mF m0) (mF m1)))) bm csz2
     p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 = true) :
   cm01 m0 m1 p0 p1 = true := by
  subst hew
  exact hCutm hDp he9 h7 hdisj hP16 hp0 hp1 hp2 hp3 hp4 hr0 hr1 hr2 hr3 hr4 hv0 hv1 hv2 hv3 hv4 _h25 _h92 hbm hcsz2 hbadC hu0 hu1 hu2 hu3 hu4 hUm

private lemma cutm_ew_diff (hCutmDiff : B13Diff.CutmDiffProp) (hDp : DpB13Ok)
   {m0 m1 e9 ew bm csz2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 : Nat}
   (hew : ew = ewOf9 e9) (he9 : e9 <= 511) (h7 : bit ew 7 = false)
   (hdisj : d10 ew (or10 (mF 12) (or10 (mF m0) (mF m1))) = true)
   (hP16 : p0 + p1 + p2 + p3 + p4 <= 16)
   (hp0 : p0 <= mp0 (b2n (bit m1 0)) 0 (degW ew 0) 1)
   (hp1 : p1 <= mp0 (b2n (bit m0 1)) 0 (degW ew 1) 1)
   (hp2 : p2 <= mp0 (1 + b2n (bit m0 2) + b2n (bit m1 2)) 0 (degW ew 2) 0)
   (hp3 : p3 <= mp0 (1 + b2n (bit m0 3) + b2n (bit m1 3)) 0 (degW ew 3) 0)
   (hp4 : p4 <= mp0 (b2n (bit m0 4) + b2n (bit m1 4)) 0 (degW ew 4) 0)
   (hr0 : (if 0 < p0 then 5 else degW ew 0) <= r0 ∧ r0 <= (if 0 < p0 then 6 else degW ew 0))
   (hr1 : (if 0 < p1 then 5 else degW ew 1) <= r1 ∧ r1 <= (if 0 < p1 then 6 else degW ew 1))
   (hr2 : (if 0 < p2 then 5 else degW ew 2) <= r2 ∧ r2 <= (if 0 < p2 then 6 else degW ew 2))
   (hr3 : (if 0 < p3 then 5 else degW ew 3) <= r3 ∧ r3 <= (if 0 < p3 then 6 else degW ew 3))
   (hr4 : (if 0 < p4 then 5 else degW ew 4) <= r4 ∧ r4 <= (if 0 < p4 then 6 else degW ew 4))
   (hv0 : vW (b2n (bit m1 0)) 0 (pop3 (1 + b2n (bit m1 0) * 2)) (degW ew 0) 1 p0 r0 = true)
   (hv1 : vW (b2n (bit m0 1)) 0 (pop3 (2 + b2n (bit m0 1))) (degW ew 1) 1 p1 r1 = true)
   (hv2 : vW (1 + b2n (bit m0 2) + b2n (bit m1 2)) 0 (pop3 (4 + b2n (bit m0 2) + b2n (bit m1 2) * 2)) (degW ew 2) 0 p2 r2 = true)
   (hv3 : vW (1 + b2n (bit m0 3) + b2n (bit m1 3)) 0 (pop3 (4 + b2n (bit m0 3) + b2n (bit m1 3) * 2)) (degW ew 3) 0 p3 r3 = true)
   (hv4 : vW (b2n (bit m0 4) + b2n (bit m1 4)) 0 (pop3 (b2n (bit m0 4) + b2n (bit m1 4) * 2)) (degW ew 4) 0 p4 r4 = true)
   (_h25 : (r0 - degW ew 0) + (r1 - degW ew 1) + (r2 - degW ew 2) + (r3 - degW ew 3) + (r4 - degW ew 4) <=
     12 + (p0 + p1 + p2 + p3 + p4))
   (_h92 : 39 + (3 - pop5 m0 + (3 - pop5 m1)) +
     (r0 + pop3 u0 + p0 + (r0 - degW ew 0)) + (r1 + pop3 u1 + p1 + (r1 - degW ew 1)) +
     (r2 + pop3 u2 + p2 + (r2 - degW ew 2)) + (r3 + pop3 u3 + p3 + (r3 - degW ew 3)) +
     (r4 + pop3 u4 + p4 + (r4 - degW ew 4)) <= 100)
   (hbm : bm <= 3) (hcsz2 : csz2 <= 7)
   (hbadC : (!bit csz2 2 && ((!bit csz2 0 && pop5 (and5 m0 12) == 0) || (!bit csz2 1 && pop5 (and5 m1 12) == 0))) = false)
   (hu0 : u0 <= 7) (hu1 : u1 <= 7) (hu2 : u2 <= 7) (hu3 : u3 <= 7) (hu4 : u4 <= 7)
   (hUm : B13Diff.cU_ex m0 m1 ew (or10 ew (or10 (mF 12) (or10 (mF m0) (mF m1)))) bm csz2
     p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 = true)
   (hdiff :
     let badE := or10 ew (or10 (mF 12) (or10 (mF m0) (mF m1)))
     (bit csz2 0 = true ∧
       B13Diff.bT2_ex (B13Diff.wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 0 (m0 + (if bit m0 0 then 0 else 1))) badE ≠
       bT2 (B13Diff.wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 0 (m0 + (if bit m0 0 then 0 else 1))) badE) ∨
     (bit csz2 1 = true ∧
       B13Diff.bT2_ex (B13Diff.wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 1 (m1 + (if bit m1 1 then 0 else 2))) badE ≠
       bT2 (B13Diff.wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 1 (m1 + (if bit m1 1 then 0 else 2))) badE)) :
   B13Diff.cm01_diff m0 m1 p0 p1 = true := by
  subst hew
  exact hCutmDiff hDp he9 h7 hdisj hP16 hp0 hp1 hp2 hp3 hp4 hr0 hr1 hr2 hr3 hr4 hv0 hv1 hv2 hv3 hv4 _h25 _h92 hbm hcsz2 hbadC hu0 hu1 hu2 hu3 hu4 hUm hdiff

set_option maxHeartbeats 8000000 in
private lemma b13_core (hDp : DpB13Ok) (hCutm : B13Decide.CutmProp) (hCutmDiff : B13Diff.CutmDiffProp) (hGD1 : B13Diff.GDiff1) (hGD2 : B13Diff.GDiff2) (hG1: G1) (hG2: G2) (hG3: G3) (hG4: G4) {L M: S} (hL: QuadFrame L) (hM: QuadCore L M)
   (hno6: ¬ ∃ c6: Paint M 6,Proper c6)
   {c: Paint M 7} (hc: Proper c)
   (hbal: ∀ c': Paint M 7,Proper c'->balScore c<=balScore c')
   (hpos: ∀ i: I,1<=csz c i)
   (hr6: ∀ D,Valid c D->(∀ F,Valid c F->phi M D<=phi M F)->∀ v,rdeg M D v<=6)
   (hno63: ∀ D,Valid c D->(∀ F,Valid c F->phi M D<=phi M F) ->
     ∀ v,rdeg M D v=6->ac D v=3->False)
   {A: Assign} (hA: Valid c A) (hmin: ∀ D,Valid c D->phi M A<=phi M D)
   {x w0 w1 w2 w3 w4: V} {i0 i1 i2: I} {B0 B1 Tx: ↑(Triples M)}
   (hrx: rdeg M A x=6) (hacx: ac A x=2) (htdx: td M x=1)
   (hw01: w0≠w1) (hw02: w0≠w2) (hw03: w0≠w3) (hw04: w0≠w4)
   (hw12: w1≠w2) (hw13: w1≠w3) (hw14: w1≠w4)
   (hw23: w2≠w3) (hw24: w2≠w4) (hw34: w3≠w4)
   (hw0x: w0≠x) (hw1x: w1≠x) (hw2x: w2≠x) (hw3x: w3≠x) (hw4x: w4≠x)
   (hWeq: (univ: Finset V) \ insert x (nb (remaining M A) x)={w0,w1,w2,w3,w4})
   (hi01: i0≠i1) (hi02: i0≠i2) (hi12: i1≠i2)
   (hp0: (({x,w0}: B),i0)∈A) (hp1: (({x,w1}: B),i1)∈A)
   (_h6: Tx.1={x,w2,w3}) (hTxc: c Tx=i2)
   (hB0c: c B0=i0) (hB1c: c B1=i1)
   (hord: (B0.1∩{w0,w1,w2,w3,w4}).card<=(B1.1∩{w0,w1,w2,w3,w4}).card)
   (hw3B0: w3∉B0.1)
   (hw3B1: w2∉B0.1->w3∉B1.1)
   (htie: (B0.1∩{w0,w1,w2,w3,w4}).card=(B1.1∩{w0,w1,w2,w3,w4}).card ->
     4*b2n (decide (w4∈B0.1))+2*b2n (decide (w2∈B0.1)||decide (w3∈B0.1))+b2n (decide (w0∈B0.1)||decide (w1∈B0.1)) <=
     4*b2n (decide (w4∈B1.1))+2*b2n (decide (w2∈B1.1)||decide (w3∈B1.1))+b2n (decide (w0∈B1.1)||decide (w1∈B1.1)))
   (hAY_no : ¬ ∃ f : I, f ∉ used c A x ∧ ∃ y1 ∈ nb (remaining M A) x, ∃ y2 ∈ nb (remaining M A) x, (({y1, y2} : B), f) ∈ A) :
   False:=by
 let E:=remaining M A
 let Y:=nb E x
 let W: B:={w0,w1,w2,w3,w4}
 let U0: Finset I:={i0,i1,i2}
 let F0: Finset I:=(univ: Finset I) \ U0
 have hY6: Y.card=6:=(nb_card (fun e he=>pair2 (_ms he).1) x).trans hrx
 have hxY: x∉Y:=fun hx=>mem_pair_ne (_ms (mem_nb.mp hx)).1 rfl
 have hxW: x∉W:=by simp [W,hw0x.symm,hw1x.symm,hw2x.symm,hw3x.symm,hw4x.symm]
 have hW5: W.card=5:=by simp [W,hw01,hw02,hw03,hw04,hw12,hw13,hw14,hw23,hw24,hw34]
 have _h5: Disjoint Y W:=by
   rw [disjoint_left];intro v hvY hvW
   exact (_ms ((by rw [hWeq];exact hvW))).2 (mem_insert_of_mem hvY)
 have hpart: insert x (Y∪W)=univ:=by as_aux_lemma =>
   ext v;simp only [mem_insert,mem_union,mem_univ,iff_true]
   by_cases hvx: v=x
   · exact Or.inl hvx
   · by_cases hvY: v∈Y
     · exact Or.inr (Or.inl hvY)
     · exact Or.inr (Or.inr (by change v∈{w0,w1,w2,w3,w4};rw [← hWeq];exact _msr ⟨mem_univ v,by simp only [mem_insert,not_or];exact ⟨hvx,hvY⟩⟩))
 have hU0_3: U0.card=3:=by simp [U0,hi01,hi02,hi12]
 have _h16: used c A x=U0:=by as_aux_lemma =>
   have hsub: U0⊆used c A x:=by as_aux_lemma =>
     intro i hi;rcases (show i=i0\/i=i1\/i=i2 by simpa [U0] using hi) with rfl | rfl | rfl
     · exact mem_union_right _ (mem_pc.mpr ⟨_,hp0,by simp,rfl⟩)
     · exact mem_union_right _ (mem_pc.mpr ⟨_,hp1,by simp,rfl⟩)
     · exact mem_union_left _ (mem_tc.mpr ⟨Tx,by rw [_h6];simp,hTxc⟩)
   have hcard: (used c A x).card=3:=by rw [used_card hc hA x,htdx,hacx]
   exact (eq_of_subset_of_card_le hsub (by rw [hU0_3,hcard])).symm
 have hux3: (used c A x).card=3:=by rw [_h16,hU0_3]
 have _h71: F0=(univ: Finset I) \ used c A x:=by rw [_h16]
 have hF0_4: F0.card=4:=by
   rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hU0_3]
 have _h30: ∀ y∈Y,∀ f∈F0,f∈used c A y:=fun y hyY f hfF0=>by
   by_contra hfy;exact bna hA hmin (mem_nb.mp hyY) (by rw [_h16];exact (_ms hfF0).2) hfy
 have hw0B0: w0∉B0.1:=fun h=>_dl ((hA.1 _ hp0).2 B0 hB0c) h (by simp)
 have hw1B1: w1∉B1.1:=fun h=>_dl ((hA.1 _ hp1).2 B1 hB1c) h (by simp)
 have hxB0: x∉B0.1:=fun h=>_dl ((hA.1 _ hp0).2 B0 hB0c) h (by simp)
 have hxB1: x∉B1.1:=fun h=>_dl ((hA.1 _ hp1).2 B1 hB1c) h (by simp)
 let m0:=b2n (decide (w0∈B0.1))+2*b2n (decide (w1∈B0.1)) +
           4*b2n (decide (w2∈B0.1))+8*b2n (decide (w3∈B0.1))+16*b2n (decide (w4∈B0.1))
 let m1:=b2n (decide (w0∈B1.1))+2*b2n (decide (w1∈B1.1)) +
           4*b2n (decide (w2∈B1.1))+8*b2n (decide (w3∈B1.1))+16*b2n (decide (w4∈B1.1))
 have _h1:=bit_mask5 (decide (w0∈B0.1)) (decide (w1∈B0.1)) (decide (w2∈B0.1)) (decide (w3∈B0.1)) (decide (w4∈B0.1))
 have _h0:=bit_mask5 (decide (w0∈B1.1)) (decide (w1∈B1.1)) (decide (w2∈B1.1)) (decide (w3∈B1.1)) (decide (w4∈B1.1))
 have _h120: m0=0\/m0=2\/m0=4\/m0=6\/m0=16\/m0=18\/m0=20\/m0=22:=by
   dsimp only [m0]; rw [decide_eq_false hw0B0, decide_eq_false hw3B0]
   exact b13_m0_canon (decide (w1∈B0.1)) (decide (w2∈B0.1)) (decide (w4∈B0.1))
 have _h63: ∀ (T: B),
     (T∩W).card=b2n (decide (w0∈T))+b2n (decide (w1∈T))+b2n (decide (w2∈T)) +
                    b2n (decide (w3∈T))+b2n (decide (w4∈T)):=by
   intro T
   have h1: (T∩W).card = ∑ w∈W,if w∈T then 1 else 0:=by
     exact b13_inter_card_eq_sum _ _
   rw [h1]
   have hb (p: Prop) [Decidable p]: (if p then 1 else 0)=b2n (decide p):=by by_cases h: p <;> simp [b2n,h]
   simp only [W,sum_insert (show w0∉({w1,w2,w3,w4}: B) by simp [hw01,hw02,hw03,hw04]),
     sum_insert (show w1∉({w2,w3,w4}: B) by simp [hw12,hw13,hw14]),
     sum_insert (show w2∉({w3,w4}: B) by simp [hw23,hw24]),
     sum_insert (show w3∉({w4}: B) by simp [hw34]),sum_singleton,hb];ac_rfl
 have hpop0: pop5 m0=(B0.1∩W).card:=by
   rw [pop5,_h1.2.1,_h1.2.2.1,_h1.2.2.2.1,_h1.2.2.2.2.1,_h1.2.2.2.2.2,_h63 B0.1]
 have hpop1: pop5 m1=(B1.1∩W).card:=by
   rw [pop5,_h0.2.1,_h0.2.2.1,_h0.2.2.2.1,_h0.2.2.2.2.1,_h0.2.2.2.2.2,_h63 B1.1]
 have hB0_le4: B0.1.card<=4:=QuadFrame.maxSize hL B0.1 (QuadCore.subset hM (_mf B0.2).1)
 have hB1_le4: B1.1.card<=4:=QuadFrame.maxSize hL B1.1 (QuadCore.subset hM (_mf B1.2).1)
 have _h117: pop5 m1<=4:=by rw [hpop1];exact (_clc inter_subset_left).trans hB1_le4
 have _h145: pop5 m0<=pop5 m1:=by rw [hpop0,hpop1];exact hord
 have _h12: B0.1≠B1.1:=fun h=>hi01 (hB0c.symm.trans (congrArg c (Subtype.ext h) |>.trans hB1c))
 have _h62: B0.1≠Tx.1:=fun h=>hi02 (hB0c.symm.trans (congrArg c (Subtype.ext h) |>.trans hTxc))
 have _h42: B1.1≠Tx.1:=fun h=>hi12 (hB1c.symm.trans (congrArg c (Subtype.ext h) |>.trans hTxc))
 have _h179: pop5 (and5 m0 m1)<=1:=by as_aux_lemma =>
   rw [pop5_and5,_h1.2.1,_h1.2.2.1,_h1.2.2.2.1,_h1.2.2.2.2.1,_h1.2.2.2.2.2,
       _h0.2.1,_h0.2.2.1,_h0.2.2.2.1,_h0.2.2.2.2.1,_h0.2.2.2.2.2]
   have hlin:=QuadFrame.linear hL B0.1 (QuadCore.subset hM (_mf B0.2).1)
     B1.1 (QuadCore.subset hM (_mf B1.2).1) _h12
   have hsub:=_clc (inter_subset_left (s₁:=B0.1∩B1.1) (s₂:=W))
   have heq:=_h63 (B0.1∩B1.1)
   have hconv: ∀ w,b2n (decide (w∈B0.1)&&decide (w∈B1.1))=b2n (decide (w∈B0.1∩B1.1)):=by
     intro w;by_cases h1: w∈B0.1 <;> by_cases h2: w∈B1.1 <;> simp [h1,h2,b2n]
   simp only [hconv];omega
 have _h152: pop5 (and5 m1 12)<=1:=by as_aux_lemma =>
   rw [pop5_and5,_h0.2.1,_h0.2.2.1,_h0.2.2.2.1,_h0.2.2.2.2.1,_h0.2.2.2.2.2]
   have h12: bit 12 0=false/\bit 12 1=false/\bit 12 2=true/\bit 12 3=true/\bit 12 4=false:=by decide
   rw [h12.1,h12.2.1,h12.2.2.1,h12.2.2.2.1,h12.2.2.2.2]
   simp only [Bool.and_false,Bool.and_true,b2n,zero_add,add_zero]
   have hlin:=QuadFrame.linear hL B1.1 (QuadCore.subset hM (_mf B1.2).1)
     Tx.1 (QuadCore.subset hM (_mf Tx.2).1) _h42
   have hsub:=_clc (inter_subset_left (s₁:=B1.1∩Tx.1) (s₂:=W))
   have heq:=_h63 (B1.1∩Tx.1)
   have hw0T: w0∉Tx.1:=by rw [_h6];simp [hw0x,hw02,hw03]
   have hw1T: w1∉Tx.1:=by rw [_h6];simp [hw1x,hw12,hw13]
   have hw2T: w2∈Tx.1:=by rw [_h6];simp
   have hw3T: w3∈Tx.1:=by rw [_h6];simp
   have hw4T: w4∉Tx.1:=by rw [_h6];simp [hw4x,hw24.symm,hw34.symm]
   simp only [mem_inter,hw0T,hw1T,hw2T,hw3T,hw4T,and_false,and_true,decide_false,b2n] at heq
   omega
 have _h13: ∀ (T: ↑(Triples M)) {u v: V},u≠v->u∈T.1->v∈T.1->({u,v}: B)∉E :=
   fun T _ _ huv hu hv he=>E19H4Absorb7Pd9H1.lin_disj_pair_triple hL hM huv hu hv (_ms he).1
 have hno23: ({w2,w3}: B)∉E:=_h13 Tx hw23 (by rw [_h6];simp) (by rw [_h6];simp)
 let e9lo :=
   b2n (decide (({w0,w1}: B)∈E))+2*b2n (decide (({w0,w2}: B)∈E)) +
   4*b2n (decide (({w0,w3}: B)∈E))+8*b2n (decide (({w0,w4}: B)∈E)) +
   16*b2n (decide (({w1,w2}: B)∈E))+32*b2n (decide (({w1,w3}: B)∈E)) +
   64*b2n (decide (({w1,w4}: B)∈E))
 let e9hi:=b2n (decide (({w2,w4}: B)∈E))+2*b2n (decide (({w3,w4}: B)∈E))
 let e9idx:=e9lo+128*e9hi
 let ew:=ewOf9 e9idx
 have _h4:=bit_ewOf9_props
   (decide (({w0,w1}: B)∈E)) (decide (({w0,w2}: B)∈E))
   (decide (({w0,w3}: B)∈E)) (decide (({w0,w4}: B)∈E))
   (decide (({w1,w2}: B)∈E)) (decide (({w1,w3}: B)∈E))
   (decide (({w1,w4}: B)∈E)) (decide (({w2,w4}: B)∈E))
   (decide (({w3,w4}: B)∈E))
 have _h1: m0<=31/\bit m0 0=decide (w0∈B0.1)/\bit m0 1=decide (w1∈B0.1)/\bit m0 2=decide (w2∈B0.1)/\bit m0 3=decide (w3∈B0.1)/\bit m0 4=decide (w4∈B0.1):=_h1
 have _h0: m1<=31/\bit m1 0=decide (w0∈B1.1)/\bit m1 1=decide (w1∈B1.1)/\bit m1 2=decide (w2∈B1.1)/\bit m1 3=decide (w3∈B1.1)/\bit m1 4=decide (w4∈B1.1):=_h0
 have _h4: e9idx<=511/\ew<=1023/\degW ew 0=b2n (decide (({w0,w1}: B)∈E))+b2n (decide (({w0,w2}: B)∈E))+b2n (decide (({w0,w3}: B)∈E))+b2n (decide (({w0,w4}: B)∈E))/\degW ew 1=b2n (decide (({w0,w1}: B)∈E))+b2n (decide (({w1,w2}: B)∈E))+b2n (decide (({w1,w3}: B)∈E))+b2n (decide (({w1,w4}: B)∈E))/\degW ew 2=b2n (decide (({w0,w2}: B)∈E))+b2n (decide (({w1,w2}: B)∈E))+b2n (decide (({w2,w4}: B)∈E))/\degW ew 3=b2n (decide (({w0,w3}: B)∈E))+b2n (decide (({w1,w3}: B)∈E))+b2n (decide (({w3,w4}: B)∈E))/\degW ew 4=b2n (decide (({w0,w4}: B)∈E))+b2n (decide (({w1,w4}: B)∈E))+b2n (decide (({w2,w4}: B)∈E))+b2n (decide (({w3,w4}: B)∈E))/\bit ew 0=decide (({w0,w1}: B)∈E)/\bit ew 1=decide (({w0,w2}: B)∈E)/\bit ew 2=decide (({w0,w3}: B)∈E)/\bit ew 3=decide (({w0,w4}: B)∈E)/\bit ew 4=decide (({w1,w2}: B)∈E)/\bit ew 5=decide (({w1,w3}: B)∈E)/\bit ew 6=decide (({w1,w4}: B)∈E)/\bit ew 7=false/\bit ew 8=decide (({w2,w4}: B)∈E)/\bit ew 9=decide (({w3,w4}: B)∈E):=_h4
 have hew: ew=ewOf9 e9idx:=rfl
 clear_value e9lo e9hi e9idx ew m0 m1
 have _h45: ∀ (T: ↑(Triples M)) (m: Nat),
     m<=31->bit m 0=decide (w0∈T.1)->bit m 1=decide (w1∈T.1) ->
     bit m 2=decide (w2∈T.1)->bit m 3=decide (w3∈T.1)->bit m 4=decide (w4∈T.1) ->
     d10 ew (mF m)=true:=by
   intro T m hm hb0 hb1 hb2 hb3 hb4
   rw [d10_iff];intro e he10;rw [bit_mF m hm e he10]
   have hchk {u v : V} (huv : u ≠ v) (h1 : bit ew e = decide (({u, v} : B) ∈ E))
       (h2 : bit m (eA e) = decide (u ∈ T.1)) (h3 : bit m (eB e) = decide (v ∈ T.1)) :
       (!(bit ew e && (bit m (eA e) && bit m (eB e)))) = true := by as_aux_lemma =>
     rw [h1, h2, h3, Bool.not_eq_true']; by_contra h
     have h' := Bool.eq_true_of_not_eq_false h
     simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
     exact _h13 T huv h'.2.1 h'.2.2 h'.1
   interval_cases e
   · exact hchk hw01 _h4.2.2.2.2.2.2.2.1 hb0 hb1
   · exact hchk hw02 _h4.2.2.2.2.2.2.2.2.1 hb0 hb2
   · exact hchk hw03 _h4.2.2.2.2.2.2.2.2.2.1 hb0 hb3
   · exact hchk hw04 _h4.2.2.2.2.2.2.2.2.2.2.1 hb0 hb4
   · exact hchk hw12 _h4.2.2.2.2.2.2.2.2.2.2.2.1 hb1 hb2
   · exact hchk hw13 _h4.2.2.2.2.2.2.2.2.2.2.2.2.1 hb1 hb3
   · exact hchk hw14 _h4.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb1 hb4
   · rw [_h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
   · exact hchk hw24 _h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb2 hb4
   · exact hchk hw34 _h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hb3 hb4
 have hd12: d10 ew (mF 12)=true:=by as_aux_lemma =>
   have h12: bit 12 0=false/\bit 12 1=false/\bit 12 2=true/\bit 12 3=true/\bit 12 4=false:=by decide
   have hw0T: w0∉Tx.1:=by rw [_h6];simp [hw0x,hw02,hw03]
   have hw1T: w1∉Tx.1:=by rw [_h6];simp [hw1x,hw12,hw13]
   have hw4T: w4∉Tx.1:=by rw [_h6];simp [hw4x,hw24.symm,hw34.symm]
   exact _h45 Tx 12 (by omega)
     (by rw [h12.1,decide_eq_false hw0T]) (by rw [h12.2.1,decide_eq_false hw1T])
     (by rw [h12.2.2.1,decide_eq_true (by rw [_h6];simp)])
     (by rw [h12.2.2.2.1,decide_eq_true (by rw [_h6];simp)])
     (by rw [h12.2.2.2.2,decide_eq_false hw4T])
 have hd0:=_h45 B0 m0 _h1.1 _h1.2.1 _h1.2.2.1 _h1.2.2.2.1 _h1.2.2.2.2.1 _h1.2.2.2.2.2
 have hd1:=_h45 B1 m1 _h0.1 _h0.2.1 _h0.2.2.1 _h0.2.2.2.1 _h0.2.2.2.2.1 _h0.2.2.2.2.2
 have _h155: d10 ew (or10 (mF 12) (or10 (mF m0) (mF m1)))=true :=
   d10_or10_right (mF_le 12) (or10_le _ _) hd12
     (d10_or10_right (mF_le m0) (mF_le m1) hd0 hd1)
 have _h14: ∀ w: V,(nb E w).card=rdeg M A w:=fun w=>nb_card (fun e he=>pair2 (_ms he).1) w
 have _h2: ∀ w∈W,rdeg M A w=(nb E w∩W).card+(nb E w∩Y).card:=by as_aux_lemma =>
   intro w hwW
   rw [← _h14 w]
   have hsub: nb E w⊆W∪Y:=by as_aux_lemma =>
     intro u hu
     have hux: u≠x:=fun h=>by
       subst h;exact _dl _h5 (mem_nb.mpr (by rw [Finset.pair_comm];exact mem_nb.mp hu)) hwW
     rcases mem_insert.mp ((by rw [hpart];exact mem_univ u)) with rfl | hYW
     · exact (hux rfl).elim
     · rcases _mu hYW with hY | hW
       · exact mem_union_right _ hY
       · exact mem_union_left _ hW
   have heq: nb E w=(nb E w∩W)∪(nb E w∩Y):=by as_aux_lemma =>
     ext u;simp only [mem_union,mem_inter]
     constructor
     · intro hu;rcases _mu (hsub hu) with hW | hY
       · exact Or.inl ⟨hu,hW⟩
       · exact Or.inr ⟨hu,hY⟩
     · rintro (⟨hu,_⟩ | ⟨hu,_⟩) <;> exact hu
   conv_lhs=>rw [heq]
   exact _cud (_h5.symm.mono inter_subset_right inter_subset_right)
 have _h38: ∀ w∈W,(nb E w∩W).card =
     (if ({w,w0}: B)∈E then 1 else 0)+(if ({w,w1}: B)∈E then 1 else 0) +
     (if ({w,w2}: B)∈E then 1 else 0)+(if ({w,w3}: B)∈E then 1 else 0) +
     (if ({w,w4}: B)∈E then 1 else 0):=by
   intro w _
   have h1: (nb E w∩W).card = ∑ u∈W,if u∈nb E w then 1 else 0:=by
     exact b13_inter_card_eq_sum _ _
   rw [h1]
   simp only [W,mem_nb,sum_insert (show w0∉({w1,w2,w3,w4}: B) by simp [hw01,hw02,hw03,hw04]),
     sum_insert (show w1∉({w2,w3,w4}: B) by simp [hw12,hw13,hw14]),
     sum_insert (show w2∉({w3,w4}: B) by simp [hw23,hw24]),
     sum_insert (show w3∉({w4}: B) by simp [hw34]),sum_singleton]
   clear * -; omega
 have _h113: ∀ w: V,({w,w}: B)∉E:=fun w h=>mem_pair_ne (_ms h).1 rfl
 have _h47: degW ew 0=(nb E w0∩W).card:=by
   rw [_h4.2.2.1,_h38 w0 (by simp [W]),if_neg (_h113 w0)];simp only [b2n,decide_eq_true_eq]; clear * -; omega
 have _h46: degW ew 1=(nb E w1∩W).card:=by
   rw [_h4.2.2.2.1,_h38 w1 (by simp [W]),if_neg (_h113 w1),Finset.pair_comm w1 w0];simp only [b2n,decide_eq_true_eq]; clear * -; omega
 have _h36: degW ew 2=(nb E w2∩W).card:=by
   rw [_h4.2.2.2.2.1,_h38 w2 (by simp [W]),if_neg (_h113 w2),Finset.pair_comm w2 w0,Finset.pair_comm w2 w1,
       if_neg hno23];simp only [b2n,decide_eq_true_eq]; clear * -; omega
 have _h35: degW ew 3=(nb E w3∩W).card:=by
   rw [_h4.2.2.2.2.2.1,_h38 w3 (by simp [W]),if_neg (_h113 w3),Finset.pair_comm w3 w0,Finset.pair_comm w3 w1,
       Finset.pair_comm w3 w2,if_neg hno23];simp only [b2n,decide_eq_true_eq]; clear * -; omega
 have _h34: degW ew 4=(nb E w4∩W).card:=by
   rw [_h4.2.2.2.2.2.2.1,_h38 w4 (by simp [W]),if_neg (_h113 w4),Finset.pair_comm w4 w0,Finset.pair_comm w4 w1,
       Finset.pair_comm w4 w2,Finset.pair_comm w4 w3];simp only [b2n,decide_eq_true_eq]; clear * -; omega
 let pzA (w: V): Assign:=A.filter fun p=>p.2∈F0/\w∈p.1/\(p.1∩Y).card=1
 let p0:=(pzA w0).card;let p1:=(pzA w1).card;let p2:=(pzA w2).card;let p3:=(pzA w3).card;let p4:=(pzA w4).card
 have _h3: ∀ w∈W,
     (0<(pzA w).card->5<=rdeg M A w/\pd M w<=8) /\
     (nb E w∩Y).card+(pzA w).card<=6 /\
     (w=w0->1+(pzA w).card<=ac A w) /\
     (w=w1->1+(pzA w).card<=ac A w) /\
     (pzA w).card<=ac A w /\
     (rdeg M A w=5->∀ col: I,col∉used c A w ->
       (nb E w∩Y).card+(pzA w).card<=(Y.filter fun y=>col∈used c A y).card):=by
   intro w hwW
   have _h48: pzA w⊆ai A w:=fun p hp=>_mfr ⟨(_mf hp).1,(_mf hp).2.2.1⟩
   have hle_ac: (pzA w).card<=ac A w:=_clc _h48
   have hba0: w=w0->1+(pzA w).card<=ac A w:=by as_aux_lemma =>
     rintro rfl
     have hmem: ((({x,w}: B),i0): Entry)∈ai A w:=_mfr ⟨hp0,by simp⟩
     have hnot: ((({x,w}: B),i0): Entry)∉pzA w:=fun h=>(_ms (_mf h).2.1).2 (by simp [U0])
     have:=_clc (insert_subset hmem _h48);rw [_cin hnot] at this;change (pzA w).card+1<=ac A w at this;omega
   have hba1: w=w1->1+(pzA w).card<=ac A w:=by as_aux_lemma =>
     rintro rfl
     have hmem: ((({x,w}: B),i1): Entry)∈ai A w:=_mfr ⟨hp1,by simp⟩
     have hnot: ((({x,w}: B),i1): Entry)∉pzA w:=fun h=>(_ms (_mf h).2.1).2 (by simp [U0])
     have:=_clc (insert_subset hmem _h48);rw [_cin hnot] at this;change (pzA w).card+1<=ac A w at this;omega
   have _h81: ∀ p∈pzA w,∃ y∈Y,p.1={y,w}:=by as_aux_lemma =>
     intro p hp
     obtain ⟨hpA,_,hwp,_h195⟩:=_mf hp
     obtain ⟨y,hy⟩:=card_eq_one.mp _h195
     obtain ⟨hyp,hyY⟩:=_mi ((by rw [hy];exact mem_singleton_self y))
     have hyw: y≠w:=fun h=>_dl _h5 (h▸hyY) hwW
     obtain ⟨z,_,hpz⟩:=ends (pair2 (hA.1 p hpA).1) hyp
     have hwz: w=z:=by
       rcases (show w=y\/w=z by simpa [hpz] using hwp) with rfl | rfl
       · exact (hyw rfl).elim
       · rfl
     exact ⟨y,hyY,hpz.trans (by rw [hwz])⟩
   have hpos_p: 0<(pzA w).card->5<=rdeg M A w/\pd M w<=8:=by as_aux_lemma =>
     intro hpos'
     obtain ⟨p,hp⟩:=card_pos.mp hpos'
     obtain ⟨y,hyY,hp_eq⟩:=_h81 p hp
     have hfx: p.2∉used c A x:=by rw [_h16];exact (_ms (_mf hp).2.1).2
     have hpyw: (({y,w}: B),p.2)∈A:=by
       have: (({y,w}: B),p.2)=p:=Prod.ext hp_eq.symm rfl
       exact this▸(_mf hp).1
     exact b14_swap_le_eight hM hr6 hno63 hA hmin hrx (mem_nb.mp hyY) hpyw hfx
   let AYw: B:=(pzA w).biUnion fun p=>p.1∩Y
   have _h126: AYw.card=(pzA w).card:=by as_aux_lemma =>
     have hinj: (pzA w: Set Entry).PairwiseDisjoint (fun p=>p.1∩Y):=by as_aux_lemma =>
       intro p hp q hq hpq;change Disjoint _ _
       rw [disjoint_left];intro y hy1 hy2
       obtain ⟨yp,_,hpeq⟩:=_h81 p hp
       obtain ⟨yq,_,hqeq⟩:=_h81 q hq
       have hyw: y≠w:=fun h=>_dl _h5 (h▸(_mi hy1).2) hwW
       have h1: y=yp:=by as_aux_lemma =>
         rcases (show y=yp\/y=w by simpa [hpeq] using (_mi hy1).1) with h | h
         · exact h
         · exact (hyw h).elim
       have h2: y=yq:=by as_aux_lemma =>
         rcases (show y=yq\/y=w by simpa [hqeq] using (_mi hy2).1) with h | h
         · exact h
         · exact (hyw h).elim
       exact (hA.2 p (_mf hp).1 q (_mf hq).1 hpq).1 (by rw [hpeq,hqeq,← h1,← h2])
     rw [card_biUnion hinj]
     calc ∑ p∈pzA w,(p.1∩Y).card = ∑ _p∈pzA w,1:=sum_congr rfl fun p hp=>(_mf hp).2.2.2
       _=(pzA w).card:=by rw [sum_const,smul_eq_mul,mul_one]
   have _h86: Disjoint (nb E w∩Y) AYw:=by as_aux_lemma =>
     rw [disjoint_left];intro y hy1 hy2
     obtain ⟨p,hp,hyp⟩:=mem_biUnion.mp hy2
     obtain ⟨yp,_,hpeq⟩:=_h81 p hp
     have hyw: y≠w:=fun h=>_dl _h5 (h▸(_mi hy1).2) hwW
     have h1: y=yp:=by
       rcases (show y=yp\/y=w by simpa [hpeq] using (_mi hyp).1) with h | h
       · exact h
       · exact (hyw h).elim
     have hwyE: ({w,y}: B)∈E:=mem_nb.mp (_mi hy1).1
     exact (_ms hwyE).2 (mem_image.mpr ⟨p,(_mf hp).1,by rw [hpeq,← h1,Finset.pair_comm]⟩)
   have hsubY: (nb E w∩Y)∪AYw⊆Y:=union_subset inter_subset_right (biUnion_subset.mpr fun _ _=>inter_subset_right)
   have hle6: (nb E w∩Y).card+(pzA w).card<=6:=by
     rw [← _h126,← _cud _h86,← hY6];exact _clc hsubY
   have hr5_cov: rdeg M A w=5->∀ col: I,col∉used c A w ->
       (nb E w∩Y).card+(pzA w).card<=(Y.filter fun y=>col∈used c A y).card:=by as_aux_lemma =>
     intro hr5 col hcw
     rw [← _h126,← _cud _h86]
     refine _clc fun y hy=>?_
     rcases _mu hy with h1 | h2
     · obtain ⟨hwy,hyY⟩:=_mi h1
       refine _mfr ⟨hyY,?_⟩
       by_contra hcy;exact bna hA hmin (mem_nb.mp hwy) hcw hcy
     · obtain ⟨p,hp,hyp⟩:=mem_biUnion.mp h2
       obtain ⟨yp,hyY,hpeq⟩:=_h81 p hp
       have hyw: y≠w:=fun h=>_dl _h5 (h▸(_mi hyp).2) hwW
       have h1: y=yp:=by
         rcases (show y=yp\/y=w by simpa [hpeq] using (_mi hyp).1) with h | h
         · exact h
         · exact (hyw h).elim
       subst h1
       have hfx: p.2∉used c A x:=by rw [_h16];exact (_ms (_mf hp).2.1).2
       have hpyw: (({y,w}: B),p.2)∈A:=by
         have: (({y,w}: B),p.2)=p:=Prod.ext hpeq.symm rfl
         exact this▸(_mf hp).1
       exact _mfr ⟨hyY,b14_swap_add_of_rdeg5 hA hmin hrx hr5 (mem_nb.mp hyY) hpyw hfx hcw⟩
   exact ⟨hpos_p,hle6,hba0,hba1,hle_ac,hr5_cov⟩
 have _h170: b2n (bit m1 0)<=td M w0:=by as_aux_lemma =>
   rw [_h0.2.1,← ti_card w0]
   by_cases h: w0∈B1.1
   · simp only [b2n,h,decide_true,↓reduceIte];exact Finset.one_le_card.mpr ⟨B1,_mfr ⟨mem_attach _ _,h⟩⟩
   · simp [b2n,h]
 have _h169: b2n (bit m0 1)<=td M w1:=by as_aux_lemma =>
   rw [_h1.2.2.1,← ti_card w1]
   by_cases h: w1∈B0.1
   · simp only [b2n,h,decide_true,↓reduceIte];exact Finset.one_le_card.mpr ⟨B0,_mfr ⟨mem_attach _ _,h⟩⟩
   · simp [b2n,h]
 have _h29: ∀ w∈({w2,w3}: B),
     1+b2n (decide (w∈B0.1))+b2n (decide (w∈B1.1))<=td M w:=by
   intro w hw
   rw [← ti_card w]
   have hwTx: w∈Tx.1:=by rw [_h6];rcases (show w=w2\/w=w3 by simpa using hw) with rfl | rfl <;> simp
   have hT0: Tx≠B0:=fun h=>_h62 (congrArg Subtype.val h.symm)
   have hT1: Tx≠B1:=fun h=>_h42 (congrArg Subtype.val h.symm)
   have h01: B0≠B1:=fun h=>_h12 (congrArg Subtype.val h)
   by_cases h0: w∈B0.1 <;> by_cases h1: w∈B1.1
   · have hsub: ({Tx,B0,B1}: Finset ↑(Triples M))⊆ti (M:=M) w:=by
       intro T hT;rcases (show T=Tx\/T=B0\/T=B1 by simpa using hT) with rfl | rfl | rfl <;>
         exact _mfr ⟨mem_attach _ _,by assumption⟩
     have:=_clc hsub;rw [_cin (by simp [hT0,hT1]),card_pair h01] at this
     simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
   · have hsub: ({Tx,B0}: Finset ↑(Triples M))⊆ti (M:=M) w:=by
       intro T hT;rcases (show T=Tx\/T=B0 by simpa using hT) with rfl | rfl <;>
         exact _mfr ⟨mem_attach _ _,by assumption⟩
     have:=_clc hsub;rw [card_pair hT0] at this;simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
   · have hsub: ({Tx,B1}: Finset ↑(Triples M))⊆ti (M:=M) w:=by
       intro T hT;rcases (show T=Tx\/T=B1 by simpa using hT) with rfl | rfl <;>
         exact _mfr ⟨mem_attach _ _,by assumption⟩
     have:=_clc hsub;rw [card_pair hT1] at this;simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
   · simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨Tx,_mfr ⟨mem_attach _ _,hwTx⟩⟩
 have _h98: b2n (decide (w4∈B0.1))+b2n (decide (w4∈B1.1))<=td M w4:=by as_aux_lemma =>
   rw [← ti_card w4]
   have h01: B0≠B1:=fun h=>_h12 (congrArg Subtype.val h)
   by_cases h0: w4∈B0.1 <;> by_cases h1: w4∈B1.1
   · have hsub: ({B0,B1}: Finset ↑(Triples M))⊆ti (M:=M) w4:=by
       intro T hT;rcases (show T=B0\/T=B1 by simpa using hT) with rfl | rfl <;>
         exact _mfr ⟨mem_attach _ _,by assumption⟩
     have:=_clc hsub;rw [card_pair h01] at this;simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
   · simp only [b2n,h0,h1,decide_false,decide_true,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨B0,_mfr ⟨mem_attach _ _,h0⟩⟩
   · simp only [b2n,h0,h1,decide_false,decide_true,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨B1,_mfr ⟨mem_attach _ _,h1⟩⟩
   · simp [b2n,h0,h1]
 have _h69: ∀ (w: V) (tdw qdw buPop ew_w ba pw rw: Nat),
     w∈W->ba<=1->(ba=1->1+pw<=ac A w)->pw<=ac A w ->
     tdw<=td M w->qdw<=quadDegree L w->buPop+pw<=(used c A w).card ->
     ew_w=(nb E w∩W).card->pw=(pzA w).card ->
     ew_w<=rw->rw<=rdeg M A w->(0<pw->rw=rdeg M A w) ->
     pw<=mp0 tdw qdw ew_w ba/\vW tdw qdw buPop ew_w ba pw rw=true:=by
   intro w tdw qdw buPop ew_w ba pw rw hwW hba1 hba_ac hpw_ac htdw hqdw hbu hew_eq hpw_eq hrlo hrle hrpos
   have hdb:=QuadCore.vertexBudget hM w
   rw [← pd_eq_pairDegree] at hdb
   have htd_L:=td_le_largeDegree hM w
   have hpd9:=pd_le_nine hM w
   have hsp:=residual_split hA w
   have huc:=used_card hc hA w
   have hpartw:=_h2 w hwW
   have hp:=_h3 w hwW
   have hr6w:=hr6 A hA hmin w
   have hba_p: ba+pw<=ac A w:=by
     rcases (show ba=0\/ba=1 by clear * - hba1; omega) with rfl | rfl
     · omega
     · exact hba_ac rfl
   have hpdCap: pd M w <= if rw==6||0<pw then 8 else 9:=by as_aux_lemma =>
     by_cases hp0': 0<pw
     · have:=(hp.1 (hpw_eq▸hp0')).2;simp [hp0'];exact this
     · by_cases hr6': rw=6
       · have hrw6: rdeg M A w=6:=by omega
         have hac2: ac A w<=2:=by
           by_contra hgt
           have: ac A w=3:=by omega
           exact hno63 A hA hmin w hrw6 this
         simp [hr6'];omega
       · simp [hp0',hr6'];exact hpd9
   have hmpz: pw<=mp0 tdw qdw ew_w ba:=by as_aux_lemma =>
     by_cases hp0': pw=0
     · omega
     · have hpos': 0<(pzA w).card:=by omega
       obtain ⟨hr5,hpd8⟩:=hp.1 hpos'
       have hpw4: pw<=4:=by
         have: (pzA w).card<=(used c A w∩F0).card:=by
           have hsub: (pzA w).image Prod.snd⊆used c A w∩F0:=by
             intro col hcol;obtain ⟨p,hp',rfl⟩:=_mim hcol
             exact _mir ⟨mem_union_right _ (mem_pc.mpr ⟨p,(_mf hp').1,(_mf hp').2.2.1,rfl⟩),
               (_mf hp').2.1⟩
           have hinj: Set.InjOn Prod.snd (pzA w : Set Entry):=fun p hp' q hq' heq=>by
             have hp1:=Finset.mem_coe.mp hp';have hq1:=Finset.mem_coe.mp hq'
             by_contra hne
             exact _dl ((hA.2 p (_mf hp1).1 q (_mf hq1).1 hne).2 heq)
               (_mf hp1).2.2.1 (_mf hq1).2.2.1
           rw [← card_image_of_injOn hinj];exact _clc hsub
         exact (hpw_eq ▸ this).trans ((_clc inter_subset_right).trans (le_of_eq hF0_4))
       have hnb6 := hp.2.1
       clear * - hdb htd_L hpd9 hsp hpartw hba_p htdw hqdw hew_eq hpw_eq hrlo hrle hr5 hpd8 hpw4 hnb6
       unfold mp0
       have h1: 2*tdw+qdw<=11:=by omega
       have h2: ew_w+ba<=min 9 (11 - 2*tdw - qdw):=by omega
       have h3: 5+ba<=min 8 (min 9 (11 - 2*tdw - qdw)):=by omega
       have h4: 5 - ew_w<=6:=by omega
       have hcond: (11<2*tdw+qdw||min 9 (11 - 2*tdw - qdw)<ew_w+ba ||
           min 8 (min 9 (11 - 2*tdw - qdw))<5+ba||6<5 - ew_w)=false:=by
         simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not]
         exact ⟨⟨⟨Nat.not_lt.mpr h1, Nat.not_lt.mpr h2⟩, Nat.not_lt.mpr h3⟩, Nat.not_lt.mpr h4⟩
       rw [if_neg (by rw [hcond];decide)]
       omega
   refine ⟨hmpz,?_⟩
   have hu7: (used c A w).card<=7:=(card_le_univ _).trans (by simp)
   have hnb6 := hp.2.1
   clear * - hdb htd_L hpd9 hsp huc hpartw hba_p hpdCap htdw hqdw hbu hew_eq hpw_eq hrlo hrle hu7 hnb6
   unfold vW
   simp only [Bool.and_eq_true,decide_eq_true_eq]
   set cap := min 9 (11 - 2*tdw - qdw)
   set pdCap := if rw==6||0<pw then 8 else 9
   have hpd_cap : pd M w <= cap := by omega
   have hpd_min : pd M w <= min cap pdCap := Nat.le_min.mpr ⟨hpd_cap, hpdCap⟩
   have h1 : rw+ba+pw <= min cap pdCap := by clear * - hsp hrle hba_p hpd_min; omega
   have h2 : rw - ew_w+pw <= 6 := by clear * - hpartw hew_eq hpw_eq hrle hnb6; omega
   have hma : ac A w <= min pdCap cap - rw := by clear * - hsp hrle hpd_cap hpdCap; omega
   have h3 : buPop+pw <= min 7 ((11 - rw - qdw+(min pdCap cap - rw)) / 2) := by
     clear * - hdb htd_L hsp huc htdw hqdw hbu hrle hu7 hma; omega
   have h4 : rw+qdw+buPop+tdw+pw <= 11 := by
     clear * - hdb htd_L hsp huc htdw hqdw hbu hrle; omega
   exact ⟨⟨⟨⟨hrlo, h1⟩, h2⟩, h3⟩, h4⟩
 let Y5: B:=Y.filter fun y=>∃ f∈F0,∃ y'∈Y,(({y,y'}: B),f)∈A
 have hY5_ne1: Y5.card≠1:=by as_aux_lemma =>
   intro h1
   obtain ⟨y,hy⟩:=card_eq_one.mp h1
   have hyin: y∈Y5:=(by rw [hy];exact mem_singleton_self y)
   obtain ⟨hyY,f,hfF0,y',hy'Y,hp⟩:=_mf hyin
   have hyy': y≠y':=mem_pair_ne (hA.1 _ hp).1
   have hy'in: y'∈Y5:=_mfr ⟨hy'Y,f,hfF0,y,hyY,by rw [Finset.pair_comm];exact hp⟩
   have: y'=y:=mem_singleton.mp (hy▸hy'in)
   exact hyy' this.symm
 by_cases hge3: 3<=Y5.card
 · obtain ⟨y1, hy1⟩ := card_pos.mp (by omega : 0 < Y5.card)
   obtain ⟨hy1Y, f, hfF0, y2, hy2Y, hp⟩ := _mf hy1
   exact hAY_no ⟨f, _h16.symm ▸ (_ms hfF0).2, y1, hy1Y, y2, hy2Y, hp⟩
 obtain ⟨f1,f2,f3,f4,hne12,hne13,hne14,hne23,hne24,hne34,hF0_vals⟩ :
     ∃ f1 f2 f3 f4: I,f1≠f2/\f1≠f3/\f1≠f4/\f2≠f3/\f2≠f4/\f3≠f4/\F0={f1,f2,f3,f4}:=by
   obtain ⟨f1,s1,hf1,hs1,hc1⟩:=card_eq_succ.mp hF0_4
   obtain ⟨f2,s2,hf2,hs2,hc2⟩:=card_eq_succ.mp hc1
   obtain ⟨f3,f4,hf34,hs3⟩:=card_eq_two.mp hc2
   rw [← hs2,hs3] at hf1 hs1;rw [hs3] at hf2
   refine ⟨f1,f2,f3,f4,?_,?_,?_,?_,?_,hf34,hs1.symm⟩
   · rintro rfl;exact hf1 (by simp)
   · rintro rfl;exact hf1 (by simp)
   · rintro rfl;exact hf1 (by simp)
   · rintro rfl;exact hf2 (by simp)
   · rintro rfl;exact hf2 (by simp)
 have hmemF: ∀ f,f∈({f1,f2,f3,f4}: Finset I)->f∈F0:=fun f hf=>hF0_vals.symm▸hf
 have hbu_w0: 1+b2n (bit m1 0)+p0<=(used c A w0).card:=by as_aux_lemma =>
   have hdisj: Disjoint (used c A w0∩U0) (used c A w0∩F0):=by
     rw [disjoint_left];intro col h1 h2;exact (_ms (_mi h2).2).2 (_mi h1).2
   have hsub: (used c A w0∩U0)∪(used c A w0∩F0)⊆used c A w0:=union_subset inter_subset_left inter_subset_left
   have h1: 1+b2n (bit m1 0)<=(used c A w0∩U0).card:=by as_aux_lemma =>
     rw [_h0.2.1]
     have _h11: i0∈used c A w0∩U0:=_mir ⟨mem_union_right _ (mem_pc.mpr ⟨_,hp0,by simp,rfl⟩),by simp [U0]⟩
     by_cases h: w0∈B1.1
     · have _h10: i1∈used c A w0∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B1,h,hB1c⟩),by simp [U0]⟩
       have:=_clc (insert_subset _h11 (singleton_subset_iff.mpr _h10))
       rw [card_pair hi01] at this;simp only [b2n,h,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
     · simp only [b2n,h,decide_false,decide_true,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨i0,_h11⟩
   have h2: p0<=(used c A w0∩F0).card:=by as_aux_lemma =>
     have hinj: Set.InjOn Prod.snd (pzA w0 : Set Entry):=fun p hp q hq heq=>by
       have hp':=Finset.mem_coe.mp hp;have hq':=Finset.mem_coe.mp hq
       by_contra hne;exact _dl ((hA.2 p (_mf hp').1 q (_mf hq').1 hne).2 heq)
         (_mf hp').2.2.1 (_mf hq').2.2.1
     change (pzA w0).card<=_;rw [← card_image_of_injOn hinj]
     exact _clc fun col hcol=>by
       obtain ⟨p,hp,rfl⟩:=_mim hcol
       exact _mir ⟨mem_union_right _ (mem_pc.mpr ⟨p,(_mf hp).1,(_mf hp).2.2.1,rfl⟩),
         (_mf hp).2.1⟩
   have:=_clc hsub;rw [_cud hdisj] at this;omega
 have hbu_w1: 1+b2n (bit m0 1)+p1<=(used c A w1).card:=by as_aux_lemma =>
   have hdisj: Disjoint (used c A w1∩U0) (used c A w1∩F0):=by
     rw [disjoint_left];intro col h1 h2;exact (_ms (_mi h2).2).2 (_mi h1).2
   have hsub: (used c A w1∩U0)∪(used c A w1∩F0)⊆used c A w1:=union_subset inter_subset_left inter_subset_left
   have h1: 1+b2n (bit m0 1)<=(used c A w1∩U0).card:=by as_aux_lemma =>
     rw [_h1.2.2.1]
     have _h10: i1∈used c A w1∩U0:=_mir ⟨mem_union_right _ (mem_pc.mpr ⟨_,hp1,by simp,rfl⟩),by simp [U0]⟩
     by_cases h: w1∈B0.1
     · have _h11: i0∈used c A w1∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B0,h,hB0c⟩),by simp [U0]⟩
       have:=_clc (insert_subset _h10 (singleton_subset_iff.mpr _h11))
       rw [card_pair hi01.symm] at this;simp only [b2n,h,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
     · simp only [b2n,h,decide_false,decide_true,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨i1,_h10⟩
   have h2: p1<=(used c A w1∩F0).card:=by as_aux_lemma =>
     have hinj: Set.InjOn Prod.snd (pzA w1 : Set Entry):=fun p hp q hq heq=>by
       have hp':=Finset.mem_coe.mp hp;have hq':=Finset.mem_coe.mp hq
       by_contra hne;exact _dl ((hA.2 p (_mf hp').1 q (_mf hq').1 hne).2 heq)
         (_mf hp').2.2.1 (_mf hq').2.2.1
     change (pzA w1).card<=_;rw [← card_image_of_injOn hinj]
     exact _clc fun col hcol=>by
       obtain ⟨p,hp,rfl⟩:=_mim hcol
       exact _mir ⟨mem_union_right _ (mem_pc.mpr ⟨p,(_mf hp).1,(_mf hp).2.2.1,rfl⟩),
         (_mf hp).2.1⟩
   have:=_clc hsub;rw [_cud hdisj] at this;omega
 have _h68: ∀ w∈({w2,w3}: B),
     1+b2n (decide (w∈B0.1))+b2n (decide (w∈B1.1))+(pzA w).card<=(used c A w).card:=by
   intro w hw
   have hdisj: Disjoint (used c A w∩U0) (used c A w∩F0):=by
     rw [disjoint_left];intro col h1 h2;exact (_ms (_mi h2).2).2 (_mi h1).2
   have hsub: (used c A w∩U0)∪(used c A w∩F0)⊆used c A w:=union_subset inter_subset_left inter_subset_left
   have hwTx: w∈Tx.1:=by rw [_h6];rcases (show w=w2\/w=w3 by simpa using hw) with rfl | rfl <;> simp
   have _h58: i2∈used c A w∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨Tx,hwTx,hTxc⟩),by simp [U0]⟩
   have h1: 1+b2n (decide (w∈B0.1))+b2n (decide (w∈B1.1))<=(used c A w∩U0).card:=by as_aux_lemma =>
     by_cases h0: w∈B0.1 <;> by_cases h1: w∈B1.1
     · have _h11: i0∈used c A w∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B0,h0,hB0c⟩),by simp [U0]⟩
       have _h10: i1∈used c A w∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B1,h1,hB1c⟩),by simp [U0]⟩
       have:=_clc (insert_subset _h11 (insert_subset _h10 (singleton_subset_iff.mpr _h58)))
       rw [_cin (by simp [hi01,hi02]),card_pair hi12] at this;simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
     · have _h11: i0∈used c A w∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B0,h0,hB0c⟩),by simp [U0]⟩
       have:=_clc (insert_subset _h11 (singleton_subset_iff.mpr _h58))
       rw [card_pair hi02] at this;simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
     · have _h10: i1∈used c A w∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B1,h1,hB1c⟩),by simp [U0]⟩
       have:=_clc (insert_subset _h10 (singleton_subset_iff.mpr _h58))
       rw [card_pair hi12] at this;simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
     · simp only [b2n,h0,h1,decide_false,decide_true,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨i2,_h58⟩
   have h2: (pzA w).card<=(used c A w∩F0).card:=by as_aux_lemma =>
     have hinj: Set.InjOn Prod.snd (pzA w : Set Entry):=fun p hp q hq heq=>by
       have hp':=Finset.mem_coe.mp hp;have hq':=Finset.mem_coe.mp hq
       by_contra hne;exact _dl ((hA.2 p (_mf hp').1 q (_mf hq').1 hne).2 heq)
         (_mf hp').2.2.1 (_mf hq').2.2.1
     rw [← card_image_of_injOn hinj]
     exact _clc fun col hcol=>by
       obtain ⟨p,hp,rfl⟩:=_mim hcol
       exact _mir ⟨mem_union_right _ (mem_pc.mpr ⟨p,(_mf hp).1,(_mf hp).2.2.1,rfl⟩),
         (_mf hp).2.1⟩
   have:=_clc hsub;rw [_cud hdisj] at this;omega
 have _h196: b2n (decide (w4∈B0.1))+b2n (decide (w4∈B1.1))+p4<=(used c A w4).card:=by as_aux_lemma =>
   have hdisj: Disjoint (used c A w4∩U0) (used c A w4∩F0):=by
     rw [disjoint_left];intro col h1 h2;exact (_ms (_mi h2).2).2 (_mi h1).2
   have hsub: (used c A w4∩U0)∪(used c A w4∩F0)⊆used c A w4:=union_subset inter_subset_left inter_subset_left
   have h1: b2n (decide (w4∈B0.1))+b2n (decide (w4∈B1.1))<=(used c A w4∩U0).card:=by as_aux_lemma =>
     by_cases h0: w4∈B0.1 <;> by_cases h1: w4∈B1.1
     · have _h11: i0∈used c A w4∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B0,h0,hB0c⟩),by simp [U0]⟩
       have _h10: i1∈used c A w4∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B1,h1,hB1c⟩),by simp [U0]⟩
       have:=_clc (insert_subset _h11 (singleton_subset_iff.mpr _h10))
       rw [card_pair hi01] at this;simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
     · have _h11: i0∈used c A w4∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B0,h0,hB0c⟩),by simp [U0]⟩
       simp only [b2n,h0,h1,decide_false,decide_true,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨i0,_h11⟩
     · have _h10: i1∈used c A w4∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B1,h1,hB1c⟩),by simp [U0]⟩
       simp only [b2n,h0,h1,decide_false,decide_true,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨i1,_h10⟩
     · simp [b2n,h0,h1]
   have h2: p4<=(used c A w4∩F0).card:=by as_aux_lemma =>
     have hinj: Set.InjOn Prod.snd (pzA w4 : Set Entry):=fun p hp q hq heq=>by
       have hp':=Finset.mem_coe.mp hp;have hq':=Finset.mem_coe.mp hq
       by_contra hne;exact _dl ((hA.2 p (_mf hp').1 q (_mf hq').1 hne).2 heq)
         (_mf hp').2.2.1 (_mf hq').2.2.1
     change (pzA w4).card<=_;rw [← card_image_of_injOn hinj]
     exact _clc fun col hcol=>by
       obtain ⟨p,hp,rfl⟩:=_mim hcol
       exact _mir ⟨mem_union_right _ (mem_pc.mpr ⟨p,(_mf hp).1,(_mf hp).2.2.1,rfl⟩),
         (_mf hp).2.1⟩
   have:=_clc hsub;rw [_cud hdisj] at this;omega
 let AF0Y: Assign:=A.filter fun p=>p.2∈F0/\(p.1∩Y).card=1
 have _h24: AF0Y.card=p0+p1+p2+p3+p4:=by as_aux_lemma =>
   have hdisjW: (W: Set V).PairwiseDisjoint pzA:=by as_aux_lemma =>
     intro u hu v hv huv;change Disjoint _ _;rw [disjoint_left];intro p hpu hpv
     obtain ⟨y,hy⟩:=card_eq_one.mp (_mf hpu).2.2.2
     obtain ⟨hyp,hyY⟩:=_mi ((by rw [hy];exact mem_singleton_self y))
     have h2:=pair2 (hA.1 p (_mf hpu).1).1
     have huy: u≠y:=fun h=>_dl _h5 (h▸hyY) hu
     have hvy: v≠y:=fun h=>_dl _h5 (h▸hyY) hv
     have hsub: ({u,v,y}: B)⊆p.1:=fun z hz=>by
       rcases (show z=u\/z=v\/z=y by simpa using hz) with rfl | rfl | rfl
       · exact (_mf hpu).2.2.1
       · exact (_mf hpv).2.2.1
       · exact hyp
     have h3: ({u,v,y}: B).card=3:=by rw [_cin (by simp [huv,huy]),card_pair hvy]
     have:=_clc hsub;omega
   have hu: W.biUnion pzA=AF0Y:=by as_aux_lemma =>
     ext p;simp only [mem_biUnion,pzA,AF0Y,mem_filter]
     constructor
     · rintro ⟨w,_,hpA,hfF0,_,hc1⟩;exact ⟨hpA,hfF0,hc1⟩
     · rintro ⟨hpA,hfF0,hc1⟩
       obtain ⟨y,hy⟩:=card_eq_one.mp hc1
       obtain ⟨hyp,hyY⟩:=_mi ((by rw [hy];exact mem_singleton_self y))
       obtain ⟨z,hzy,hpz⟩:=ends (pair2 (hA.1 p hpA).1) hyp
       have hfx: p.2∉used c A x:=by rw [_h16];exact (_ms hfF0).2
       have hzx: z≠x:=fun h=>hfx (mem_union_right _ (mem_pc.mpr ⟨p,hpA,by simp [hpz,h],rfl⟩))
       have hzY: z∉Y:=fun hzY=>by
         have: z∈p.1∩Y:=_mir ⟨by simp [hpz],hzY⟩
         have: z=y:=mem_singleton.mp (hy▸this)
         exact hzy this
       have hzW: z∈W:=by
         rcases mem_insert.mp ((by rw [hpart];exact mem_univ z)) with rfl | hYW
         · exact (hzx rfl).elim
         · rcases _mu hYW with hY | hW
           · exact (hzY hY).elim
           · exact hW
       exact ⟨z,hzW,hpA,hfF0,by simp [hpz],hc1⟩
   rw [← hu,card_biUnion hdisjW]
   simp only [W,sum_insert (show w0∉({w1,w2,w3,w4}: B) by simp [hw01,hw02,hw03,hw04]),
     sum_insert (show w1∉({w2,w3,w4}: B) by simp [hw12,hw13,hw14]),
     sum_insert (show w2∉({w3,w4}: B) by simp [hw23,hw24]),
     sum_insert (show w3∉({w4}: B) by simp [hw34]),sum_singleton]
   clear * -; omega
 have _h129: (A.filter fun p=>p.2=f1/\(p.1∩Y).card=1).card +
     (A.filter fun p=>p.2=f2/\(p.1∩Y).card=1).card +
     (A.filter fun p=>p.2=f3/\(p.1∩Y).card=1).card +
     (A.filter fun p=>p.2=f4/\(p.1∩Y).card=1).card=p0+p1+p2+p3+p4:=by
   rw [← _h24]
   have hgrp:=sum_group_colors AF0Y F0 Prod.snd (fun _=>1)
   simp only [sum_const,smul_eq_mul,mul_one] at hgrp
   rw [filter_true_of_mem (fun p hp=>(_mf hp).2.1)] at hgrp
   rw [← hgrp,hF0_vals]
   have hfeq: ∀ f∈F0,(AF0Y.filter fun p=>p.2=f)=A.filter fun p=>p.2=f/\(p.1∩Y).card=1:=by
     intro f hf;ext p;simp only [AF0Y,mem_filter];constructor
     · rintro ⟨⟨hpA,_,hc1⟩,rfl⟩;exact ⟨hpA,rfl,hc1⟩
     · rintro ⟨hpA,rfl,hc1⟩;exact ⟨⟨hpA,hf,hc1⟩,rfl⟩
   rw [sum_insert (by simp [hne12,hne13,hne14]),sum_insert (by simp [hne23,hne24]),sum_pair hne34,
       hfeq f1 (hmemF f1 (by simp)),hfeq f2 (hmemF f2 (by simp)),
       hfeq f3 (hmemF f3 (by simp)),hfeq f4 (hmemF f4 (by simp))]
   omega
 have hB_t: ∀ (T: ↑(Triples M)),x∉T.1->T.1.card - (T.1∩W).card=(T.1∩Y).card:=by as_aux_lemma =>
   intro T hxT
   have heq: T.1=(T.1∩Y)∪(T.1∩W):=by as_aux_lemma =>
     ext v;simp only [mem_union,mem_inter]
     constructor
     · intro hv
       rcases mem_insert.mp ((by rw [hpart];exact mem_univ v)) with rfl | hYW
       · exact (hxT hv).elim
       · rcases _mu hYW with hY | hW
         · exact Or.inl ⟨hv,hY⟩
         · exact Or.inr ⟨hv,hW⟩
     · rintro (⟨hv,_⟩ | ⟨hv,_⟩) <;> exact hv
   have hcT:=congrArg Finset.card heq
   rw [_cud (_h5.mono inter_subset_right inter_subset_right)] at hcT;omega
 have hsum_WY: ∑ w∈W,(nb E w∩Y).card = ∑ y∈Y,(nb E y∩W).card:=by as_aux_lemma =>
   calc ∑ w∈W,(nb E w∩Y).card
       = ∑ w∈W,∑ y∈Y,if ({w,y}: B)∈E then 1 else 0:=by
         refine sum_congr rfl fun w _=>?_
         have: (Y.filter fun y=>({w,y}: B)∈E)=nb E w∩Y:=by ext y;simp [mem_nb,and_comm]
         rw [← sum_filter,this,card_eq_sum_ones]
     _ = ∑ y∈Y,∑ w∈W,if ({w,y}: B)∈E then 1 else 0:=sum_comm
     _ = ∑ y∈Y,(nb E y∩W).card:=by
         refine sum_congr rfl fun y _=>?_
         have: (W.filter fun w=>({w,y}: B)∈E)=nb E y∩W:=by ext w;simp [mem_nb,Finset.pair_comm,and_comm]
         rw [← sum_filter,this,card_eq_sum_ones]
 have hW_nw_sum: (nb E w0∩Y).card+(nb E w1∩Y).card+(nb E w2∩Y).card +
     (nb E w3∩Y).card+(nb E w4∩Y).card = ∑ w∈W,(nb E w∩Y).card:=by
   simp only [W,sum_insert (show w0∉({w1,w2,w3,w4}: B) by simp [hw01,hw02,hw03,hw04]),
     sum_insert (show w1∉({w2,w3,w4}: B) by simp [hw12,hw13,hw14]),
     sum_insert (show w2∉({w3,w4}: B) by simp [hw23,hw24]),
     sum_insert (show w3∉({w4}: B) by simp [hw34]),sum_singleton];ac_rfl
 let RF0: Finset ↑(Triples M):=(Triples M).attach.filter fun T=>c T∈F0
 have _h90: RF0.card = ∑ f∈F0,csz c f:=by
   have h1:=sum_group_colors (Triples M).attach F0 c (fun _=>1)
   simp only [sum_const,smul_eq_mul,mul_one] at h1;exact h1.symm
 have hR_sum_F: csz c f1+csz c f2+csz c f3+csz c f4=RF0.card:=by
   rw [_h90,hF0_vals,sum_insert (by simp [hne12,hne13,hne14]),
       sum_insert (by simp [hne23,hne24]),sum_pair hne34];omega
 have hR_lo: 4<=RF0.card:=by
   have:=hpos f1;have:=hpos f2;have:=hpos f3;have:=hpos f4;omega
 have htdF_sum: 3*RF0.card<=(∑ y∈Y,(RF0.filter fun T=>y∈T.1).card) +
     (∑ w∈W,(RF0.filter fun T=>w∈T.1).card):=by
   have h1: ∑ T∈RF0,T.1.card = ∑ v: V,(RF0.filter fun T=>v∈T.1).card:=by
     have hi := sum_inter_incidence RF0 Subtype.val (univ : B)
     simpa only [inter_univ] using hi
   have hx0: (RF0.filter fun T=>x∈T.1).card=0:=by
     rw [card_eq_zero,filter_eq_empty_iff];intro T hT hxT
     exact (_ms (_mf hT).2).2 (_h16▸mem_union_left _ (mem_tc.mpr ⟨T,hxT,rfl⟩))
   have _h70: ∑ v: V,(RF0.filter fun T=>v∈T.1).card =
       (∑ y∈Y,(RF0.filter fun T=>y∈T.1).card)+(∑ w∈W,(RF0.filter fun T=>w∈T.1).card):=by
     rw [← hpart,sum_insert (by simp [hxY,hxW]),sum_union _h5,hx0,zero_add]
   have h3: 3*RF0.card <= ∑ T∈RF0,T.1.card:=by
     calc 3*RF0.card = ∑ _T∈RF0,3:=by rw [sum_const,smul_eq_mul,mul_comm]
       _ <= ∑ T∈RF0,T.1.card:=sum_le_sum fun T _=>(_mf T.2).2
   omega
 have _h17: ∀ (w: V) (tdw qdw u0w pw rw: Nat),
     w∈W->tdw<=((Triples M).attach.filter fun T=>c T∈U0/\w∈T.1).card ->
     qdw<=quadDegree L w->u0w<=(used c A w∩U0).card ->
     pw=(pzA w).card->rw<=rdeg M A w ->
     (RF0.filter fun T=>w∈T.1).card<=min (4 - pw) ((11 - rw - qdw - u0w - tdw - pw) / 2):=by
   intro w tdw qdw u0w pw rw hwW htdw hqdw hu0w hpw_eq hrw
   let tF:=(RF0.filter fun T=>w∈T.1).card
   have hdb:=QuadCore.vertexBudget hM w;rw [← pd_eq_pairDegree] at hdb
   have htd_L:=td_le_largeDegree hM w
   have hsp:=residual_split hA w
   have huc:=used_card hc hA w
   have htd_ge: tdw+tF<=td M w:=by as_aux_lemma =>
     let T_U:=(Triples M).attach.filter fun T=>c T∈U0/\w∈T.1
     let T_F:=RF0.filter fun T=>w∈T.1
     have hdisj: Disjoint T_U T_F:=by
       rw [disjoint_left];intro T h1 h2
       exact (_ms (_mf (_mf h2).1).2).2 (_mf h1).2.1
     have hsub: T_U∪T_F⊆ti (M:=M) w:=by
       intro T hT;rcases _mu hT with h1 | h2
       · exact _mfr ⟨mem_attach _ _,(_mf h1).2.2⟩
       · exact _mfr ⟨mem_attach _ _,(_mf h2).2⟩
     have:=_clc hsub;rw [_cud hdisj,ti_card w] at this;exact le_trans (Nat.add_le_add_right htdw tF) this
   have hF0_ge: tF+pw<=(used c A w∩F0).card:=by as_aux_lemma =>
     let cTF: Finset I:=(RF0.filter fun T=>w∈T.1).image c
     let cAF: Finset I:=(pzA w).image Prod.snd
     have hcTF: cTF.card=tF:=card_image_of_injOn fun T hT U hU heq=>by
       by_contra hne
       exact hc T U hne ⟨w,_mir ⟨(_mf hT).2,(_mf hU).2⟩⟩ heq
     have hcAF: cAF.card=pw:=by
       rw [hpw_eq];exact card_image_of_injOn fun p hp q hq heq=>by
         by_contra hne;exact _dl ((hA.2 p (_mf hp).1 q (_mf hq).1 hne).2 heq)
           (_mf hp).2.2.1 (_mf hq).2.2.1
     have hdisj: Disjoint cTF cAF:=by as_aux_lemma =>
       rw [disjoint_left];intro col h1 h2
       obtain ⟨T,hT,rfl⟩:=_mim h1
       obtain ⟨p,hp,hpc⟩:=_mim h2
       exact _dl ((hA.1 p (_mf hp).1).2 T hpc.symm)
         (_mf hT).2 (_mf hp).2.2.1
     have hsub: cTF∪cAF⊆used c A w∩F0:=by as_aux_lemma =>
       intro col hcol;rcases _mu hcol with h1 | h2
       · obtain ⟨T,hT,rfl⟩:=_mim h1
         exact _mir ⟨mem_union_left _ (mem_tc.mpr ⟨T,(_mf hT).2,rfl⟩),
           (_mf (_mf hT).1).2⟩
       · obtain ⟨p,hp,rfl⟩:=_mim h2
         exact _mir ⟨mem_union_right _ (mem_pc.mpr ⟨p,(_mf hp).1,(_mf hp).2.2.1,rfl⟩),
           (_mf hp).2.1⟩
     have:=_clc hsub;rw [_cud hdisj,hcTF,hcAF] at this;omega
   have hF0_le4: (used c A w∩F0).card<=4:=(_clc inter_subset_right).trans (le_of_eq hF0_4)
   have _h134: Disjoint (used c A w∩U0) (used c A w∩F0):=by
     rw [disjoint_left];intro col h1 h2;exact (_ms (_mi h2).2).2 (_mi h1).2
   have hu_ge: u0w+tF+pw<=(used c A w).card:=by
     have:=_clc (union_subset inter_subset_left inter_subset_left :
       (used c A w∩U0)∪(used c A w∩F0)⊆used c A w)
     rw [_cud _h134] at this;omega
   change tF ≤ min (4 - pw) ((11 - rw - qdw - u0w - tdw - pw) / 2)
   clear * - hdb htd_L hsp huc htd_ge hF0_ge hF0_le4 hu_ge hqdw hrw
   omega
 have htdU_0: b2n (bit m1 0)<=((Triples M).attach.filter fun T=>c T∈U0/\w0∈T.1).card:=by
   rw [_h0.2.1];by_cases h: w0∈B1.1
   · simp only [b2n,h,decide_true,↓reduceIte];exact Finset.one_le_card.mpr ⟨B1,_mfr ⟨mem_attach _ _,by rw [hB1c];simp [U0],h⟩⟩
   · simp [b2n,h]
 have htdU_1: b2n (bit m0 1)<=((Triples M).attach.filter fun T=>c T∈U0/\w1∈T.1).card:=by
   rw [_h1.2.2.1];by_cases h: w1∈B0.1
   · simp only [b2n,h,decide_true,↓reduceIte];exact Finset.one_le_card.mpr ⟨B0,_mfr ⟨mem_attach _ _,by rw [hB0c];simp [U0],h⟩⟩
   · simp [b2n,h]
 have _h99: ∀ w∈({w2,w3}: B),
     1+b2n (decide (w∈B0.1))+b2n (decide (w∈B1.1)) <=
       ((Triples M).attach.filter fun T=>c T∈U0/\w∈T.1).card:=by
   intro w hw
   have hwTx: w∈Tx.1:=by rw [_h6];rcases (show w=w2\/w=w3 by simpa using hw) with rfl | rfl <;> simp
   have hT0: Tx≠B0:=fun h=>_h62 (congrArg Subtype.val h.symm)
   have hT1: Tx≠B1:=fun h=>_h42 (congrArg Subtype.val h.symm)
   have h01: B0≠B1:=fun h=>_h12 (congrArg Subtype.val h)
   by_cases h0: w∈B0.1 <;> by_cases h1: w∈B1.1
   · have hsub: ({Tx,B0,B1}: Finset ↑(Triples M))⊆(Triples M).attach.filter fun T=>c T∈U0/\w∈T.1:=by
       intro T hT;rcases (show T=Tx\/T=B0\/T=B1 by simpa using hT) with rfl | rfl | rfl
       · exact _mfr ⟨mem_attach _ _,by rw [hTxc];simp [U0],hwTx⟩
       · exact _mfr ⟨mem_attach _ _,by rw [hB0c];simp [U0],h0⟩
       · exact _mfr ⟨mem_attach _ _,by rw [hB1c];simp [U0],h1⟩
     have:=_clc hsub;rw [_cin (by simp [hT0,hT1]),card_pair h01] at this
     simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
   · have hsub: ({Tx,B0}: Finset ↑(Triples M))⊆(Triples M).attach.filter fun T=>c T∈U0/\w∈T.1:=by
       intro T hT;rcases (show T=Tx\/T=B0 by simpa using hT) with rfl | rfl
       · exact _mfr ⟨mem_attach _ _,by rw [hTxc];simp [U0],hwTx⟩
       · exact _mfr ⟨mem_attach _ _,by rw [hB0c];simp [U0],h0⟩
     have:=_clc hsub;rw [card_pair hT0] at this;simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
   · have hsub: ({Tx,B1}: Finset ↑(Triples M))⊆(Triples M).attach.filter fun T=>c T∈U0/\w∈T.1:=by
       intro T hT;rcases (show T=Tx\/T=B1 by simpa using hT) with rfl | rfl
       · exact _mfr ⟨mem_attach _ _,by rw [hTxc];simp [U0],hwTx⟩
       · exact _mfr ⟨mem_attach _ _,by rw [hB1c];simp [U0],h1⟩
     have:=_clc hsub;rw [card_pair hT1] at this;simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
   · simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨Tx,_mfr ⟨mem_attach _ _,by rw [hTxc];simp [U0],hwTx⟩⟩
 have htdU_4: b2n (decide (w4∈B0.1))+b2n (decide (w4∈B1.1)) <=
     ((Triples M).attach.filter fun T=>c T∈U0/\w4∈T.1).card:=by
   have h01: B0≠B1:=fun h=>_h12 (congrArg Subtype.val h)
   by_cases h0: w4∈B0.1 <;> by_cases h1: w4∈B1.1
   · have hsub: ({B0,B1}: Finset ↑(Triples M))⊆(Triples M).attach.filter fun T=>c T∈U0/\w4∈T.1:=by
       intro T hT;rcases (show T=B0\/T=B1 by simpa using hT) with rfl | rfl
       · exact _mfr ⟨mem_attach _ _,by rw [hB0c];simp [U0],h0⟩
       · exact _mfr ⟨mem_attach _ _,by rw [hB1c];simp [U0],h1⟩
     have:=_clc hsub;rw [card_pair h01] at this;simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
   · simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨B0,_mfr ⟨mem_attach _ _,by rw [hB0c];simp [U0],h0⟩⟩
   · simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨B1,_mfr ⟨mem_attach _ _,by rw [hB1c];simp [U0],h1⟩⟩
   · simp [b2n,h0,h1]
 rcases (show Y5.card=2\/Y5.card=0 by omega) with hY5_2 | hY5_0
 · obtain ⟨y1, hy1⟩ := card_pos.mp (by omega : 0 < Y5.card)
   obtain ⟨hy1Y, f, hfF0, y2, hy2Y, hp⟩ := _mf hy1
   exact hAY_no ⟨f, _h16.symm ▸ (_ms hfF0).2, y1, hy1Y, y2, hy2Y, hp⟩
 ·
   have hnoAY: ∀ f∈F0,∀ y1∈Y,∀ y2∈Y,(({y1,y2}: B),f)∉A:=by
     intro f hfF0 y1 hy1 y2 hy2 hp
     have hy1_5: y1∈Y5:=_mfr ⟨hy1,f,hfF0,y2,hy2,hp⟩
     have hp':=card_pos.mpr ⟨y1,hy1_5⟩; clear * - hp' hY5_0; omega
   let r0:=if 0<p0 then rdeg M A w0 else degW ew 0
   let r1:=if 0<p1 then rdeg M A w1 else degW ew 1
   let r2:=if 0<p2 then rdeg M A w2 else degW ew 2
   let r3:=if 0<p3 then rdeg M A w3 else degW ew 3
   let r4:=if 0<p4 then rdeg M A w4 else degW ew 4
   have hr_le: r0<=rdeg M A w0/\r1<=rdeg M A w1/\r2<=rdeg M A w2/\r3<=rdeg M A w3/\r4<=rdeg M A w4:=by as_aux_lemma =>
     have h0:=_h2 w0 (by simp [W]);rw [← _h47] at h0
     have h1:=_h2 w1 (by simp [W]);rw [← _h46] at h1
     have h2:=_h2 w2 (by simp [W]);rw [← _h36] at h2
     have h3:=_h2 w3 (by simp [W]);rw [← _h35] at h3
     have h4:=_h2 w4 (by simp [W]);rw [← _h34] at h4
     refine ⟨?_,?_,?_,?_,?_⟩
     · dsimp only [r0]; split_ifs; exact le_rfl; exact h0 ▸ Nat.le_add_right _ _
     · dsimp only [r1]; split_ifs; exact le_rfl; exact h1 ▸ Nat.le_add_right _ _
     · dsimp only [r2]; split_ifs; exact le_rfl; exact h2 ▸ Nat.le_add_right _ _
     · dsimp only [r3]; split_ifs; exact le_rfl; exact h3 ▸ Nat.le_add_right _ _
     · dsimp only [r4]; split_ifs; exact le_rfl; exact h4 ▸ Nat.le_add_right _ _
   have _h116 :
       ((if 0<p0 then 5 else degW ew 0)<=r0/\r0<=(if 0<p0 then 6 else degW ew 0)) /\
       ((if 0<p1 then 5 else degW ew 1)<=r1/\r1<=(if 0<p1 then 6 else degW ew 1)) /\
       ((if 0<p2 then 5 else degW ew 2)<=r2/\r2<=(if 0<p2 then 6 else degW ew 2)) /\
       ((if 0<p3 then 5 else degW ew 3)<=r3/\r3<=(if 0<p3 then 6 else degW ew 3)) /\
       ((if 0<p4 then 5 else degW ew 4)<=r4/\r4<=(if 0<p4 then 6 else degW ew 4)):=by as_aux_lemma =>
     refine ⟨?_,?_,?_,?_,?_⟩
     · by_cases h: 0<p0
       · dsimp only [r0]; simp only [h, ↓reduceIte]; exact ⟨((_h3 w0 (by simp [W])).1 h).1, hr6 A hA hmin w0⟩
       · simp [r0,h]
     · by_cases h: 0<p1
       · dsimp only [r1]; simp only [h, ↓reduceIte]; exact ⟨((_h3 w1 (by simp [W])).1 h).1, hr6 A hA hmin w1⟩
       · simp [r1,h]
     · by_cases h: 0<p2
       · dsimp only [r2]; simp only [h, ↓reduceIte]; exact ⟨((_h3 w2 (by simp [W])).1 h).1, hr6 A hA hmin w2⟩
       · simp [r2,h]
     · by_cases h: 0<p3
       · dsimp only [r3]; simp only [h, ↓reduceIte]; exact ⟨((_h3 w3 (by simp [W])).1 h).1, hr6 A hA hmin w3⟩
       · simp [r3,h]
     · by_cases h: 0<p4
       · dsimp only [r4]; simp only [h, ↓reduceIte]; exact ⟨((_h3 w4 (by simp [W])).1 h).1, hr6 A hA hmin w4⟩
       · simp [r4,h]
   have hv0:=_h69 w0 (b2n (bit m1 0)) 0 (1+b2n (bit m1 0)) (degW ew 0) 1 p0 r0
     (by simp [W]) le_rfl (fun _=>(_h3 w0 (by simp [W])).2.2.1 rfl) (_h3 w0 (by simp [W])).2.2.2.2.1
     _h170 (Nat.zero_le _) hbu_w0 _h47 rfl
     (by have h2:=_h2 w0 (by simp [W]);rw [← _h47] at h2;dsimp only [r0];split_ifs; exact h2 ▸ Nat.le_add_right _ _; exact le_rfl)
     hr_le.1 (fun h=>by simp [r0,h])
   have hv1:=_h69 w1 (b2n (bit m0 1)) 0 (1+b2n (bit m0 1)) (degW ew 1) 1 p1 r1
     (by simp [W]) le_rfl (fun _=>(_h3 w1 (by simp [W])).2.2.2.1 rfl) (_h3 w1 (by simp [W])).2.2.2.2.1
     _h169 (Nat.zero_le _) hbu_w1 _h46 rfl
     (by have h2:=_h2 w1 (by simp [W]);rw [← _h46] at h2;dsimp only [r1];split_ifs; exact h2 ▸ Nat.le_add_right _ _; exact le_rfl)
     hr_le.2.1 (fun h=>by simp [r1,h])
   have hv2:=_h69 w2 (1+b2n (bit m0 2)+b2n (bit m1 2)) 0 (1+b2n (bit m0 2)+b2n (bit m1 2))
     (degW ew 2) 0 p2 r2 (by simp [W]) (Nat.zero_le 1) (fun h=>nomatch h) (_h3 w2 (by simp [W])).2.2.2.2.1
     (by rw [_h1.2.2.2.1,_h0.2.2.2.1];exact _h29 w2 (by simp)) (Nat.zero_le _)
     (by rw [_h1.2.2.2.1,_h0.2.2.2.1];exact _h68 w2 (by simp)) _h36 rfl
     (by have h2:=_h2 w2 (by simp [W]);rw [← _h36] at h2;dsimp only [r2];split_ifs; exact h2 ▸ Nat.le_add_right _ _; exact le_rfl)
     hr_le.2.2.1 (fun h=>by simp [r2,h])
   have hv3:=_h69 w3 (1+b2n (bit m0 3)+b2n (bit m1 3)) 0 (1+b2n (bit m0 3)+b2n (bit m1 3))
     (degW ew 3) 0 p3 r3 (by simp [W]) (Nat.zero_le 1) (fun h=>nomatch h) (_h3 w3 (by simp [W])).2.2.2.2.1
     (by rw [_h1.2.2.2.2.1,_h0.2.2.2.2.1];exact _h29 w3 (by simp)) (Nat.zero_le _)
     (by rw [_h1.2.2.2.2.1,_h0.2.2.2.2.1];exact _h68 w3 (by simp)) _h35 rfl
     (by have h2:=_h2 w3 (by simp [W]);rw [← _h35] at h2;dsimp only [r3];split_ifs; exact h2 ▸ Nat.le_add_right _ _; exact le_rfl)
     hr_le.2.2.2.1 (fun h=>by simp [r3,h])
   have hv4:=_h69 w4 (b2n (bit m0 4)+b2n (bit m1 4)) 0 (b2n (bit m0 4)+b2n (bit m1 4))
     (degW ew 4) 0 p4 r4 (by simp [W]) (Nat.zero_le 1) (fun h=>nomatch h) (_h3 w4 (by simp [W])).2.2.2.2.1
     (by rw [_h1.2.2.2.2.2,_h0.2.2.2.2.2];exact _h98) (Nat.zero_le _)
     (by rw [_h1.2.2.2.2.2,_h0.2.2.2.2.2];exact _h196) _h34 rfl
     (by have h2:=_h2 w4 (by simp [W]);rw [← _h34] at h2;dsimp only [r4];split_ifs; exact h2 ▸ Nat.le_add_right _ _; exact le_rfl)
     hr_le.2.2.2.2 (fun h=>by simp [r4,h])
   let rec0: Bool:=decide (∃ f∈F0,f∉used c A w0)
   let rec1: Bool:=decide (∃ f∈F0,f∉used c A w1)
   let bm:=b2n rec0+2*b2n rec1
   have _h59:=bit_mask2 rec0 rec1
   let csz2:=b2n (decide (2<=csz c i0))+2*b2n (decide (2<=csz c i1))+4*b2n (decide (2<=csz c i2))
   have _h7:=bit_mask3 (decide (2<=csz c i0)) (decide (2<=csz c i1)) (decide (2<=csz c i2))
   let uMask (w: V): Nat :=
     b2n (decide (i0∈used c A w))+2*b2n (decide (i1∈used c A w))+4*b2n (decide (i2∈used c A w))
   let u0:=uMask w0;let u1:=uMask w1;let u2:=uMask w2;let u3:=uMask w3;let u4:=uMask w4
   have _h97:=bit_mask3 (decide (i0∈used c A w0)) (decide (i1∈used c A w0)) (decide (i2∈used c A w0))
   have _h96:=bit_mask3 (decide (i0∈used c A w1)) (decide (i1∈used c A w1)) (decide (i2∈used c A w1))
   have _h73:=bit_mask3 (decide (i0∈used c A w2)) (decide (i1∈used c A w2)) (decide (i2∈used c A w2))
   have _h72:=bit_mask3 (decide (i0∈used c A w3)) (decide (i1∈used c A w3)) (decide (i2∈used c A w3))
   have _h95:=bit_mask3 (decide (i0∈used c A w4)) (decide (i1∈used c A w4)) (decide (i2∈used c A w4))
   have _h64: ∀ w: V,pop3 (uMask w)=(used c A w∩U0).card:=by as_aux_lemma =>
     intro w
     have hb:=bit_mask3 (decide (i0∈used c A w)) (decide (i1∈used c A w)) (decide (i2∈used c A w))
     rw [pop3,hb.2.1,hb.2.2.1,hb.2.2.2]
     have h1: (used c A w∩U0).card = ∑ j∈U0,if j∈used c A w then 1 else 0:=by
       exact b13_inter_card_eq_sum _ _
     rw [h1]
     simp only [U0,sum_insert (show i0∉({i1,i2}: Finset I) by simp [hi01,hi02]),sum_pair hi12]
     have ht : ∀ (Q : Prop) [Decidable Q], b2n (decide Q) = if Q then 1 else 0 := by intro Q _; by_cases h : Q <;> simp [b2n, h]
     rw [ht, ht, ht]; clear * -; omega
   let bu0:=1+b2n (bit m1 0)*2
   let bu1:=2+b2n (bit m0 1)
   let bu2:=4+b2n (bit m0 2)+b2n (bit m1 2)*2
   let bu3:=4+b2n (bit m0 3)+b2n (bit m1 3)*2
   let bu4:=b2n (bit m0 4)+b2n (bit m1 4)*2
   have _h22: bit bu0 0=true/\bit bu0 1=bit m1 0/\bit bu0 2=false:=by
     have:=bit_mask3 true (bit m1 0) false
     have heq: bu0=b2n true+2*b2n (bit m1 0)+4*b2n false:=by dsimp only [bu0]; change 1 + b2n (bit m1 0) * 2 = 1 + 2 * b2n (bit m1 0) + 4 * 0; clear * -; omega
     rw [heq];exact this.2
   have _h21: bit bu1 0=bit m0 1/\bit bu1 1=true/\bit bu1 2=false:=by
     have:=bit_mask3 (bit m0 1) true false
     have heq: bu1=b2n (bit m0 1)+2*b2n true+4*b2n false:=by dsimp only [bu1]; change 2 + b2n (bit m0 1) = b2n (bit m0 1) + 2 * 1 + 4 * 0; clear * -; omega
     rw [heq];exact this.2
   have _h19: bit bu2 0=bit m0 2/\bit bu2 1=bit m1 2/\bit bu2 2=true:=by
     have:=bit_mask3 (bit m0 2) (bit m1 2) true
     have heq: bu2=b2n (bit m0 2)+2*b2n (bit m1 2)+4*b2n true:=by dsimp only [bu2]; change 4 + b2n (bit m0 2) + b2n (bit m1 2) * 2 = b2n (bit m0 2) + 2 * b2n (bit m1 2) + 4 * 1; clear * -; omega
     rw [heq];exact this.2
   have _h18: bit bu3 0=bit m0 3/\bit bu3 1=bit m1 3/\bit bu3 2=true:=by
     have:=bit_mask3 (bit m0 3) (bit m1 3) true
     have heq: bu3=b2n (bit m0 3)+2*b2n (bit m1 3)+4*b2n true:=by dsimp only [bu3]; change 4 + b2n (bit m0 3) + b2n (bit m1 3) * 2 = b2n (bit m0 3) + 2 * b2n (bit m1 3) + 4 * 1; clear * -; omega
     rw [heq];exact this.2
   have _h15: bit bu4 0=bit m0 4/\bit bu4 1=bit m1 4/\bit bu4 2=false:=by
     have:=bit_mask3 (bit m0 4) (bit m1 4) false
     have heq: bu4=b2n (bit m0 4)+2*b2n (bit m1 4)+4*b2n false:=by dsimp only [bu4]; change b2n (bit m0 4) + b2n (bit m1 4) * 2 = b2n (bit m0 4) + 2 * b2n (bit m1 4) + 4 * 0; clear * -; omega
     rw [heq];exact this.2
   have hsub_u0: sub3 bu0 u0=true:=sub3_of_bits
     (fun _=>by rw [_h97.2.1];exact decide_eq_true (mem_union_right _ (mem_pc.mpr ⟨_,hp0,by simp,rfl⟩)))
     (fun h=>by rw [_h22.2.1,_h0.2.1] at h;rw [_h97.2.2.1];exact decide_eq_true (mem_union_left _ (mem_tc.mpr ⟨B1,of_decide_eq_true h,hB1c⟩)))
     (fun h=>by rw [_h22.2.2] at h;exact Bool.false_ne_true h |>.elim)
   have hsub_u1: sub3 bu1 u1=true:=sub3_of_bits
     (fun h=>by rw [_h21.1,_h1.2.2.1] at h;rw [_h96.2.1];exact decide_eq_true (mem_union_left _ (mem_tc.mpr ⟨B0,of_decide_eq_true h,hB0c⟩)))
     (fun _=>by rw [_h96.2.2.1];exact decide_eq_true (mem_union_right _ (mem_pc.mpr ⟨_,hp1,by simp,rfl⟩)))
     (fun h=>by rw [_h21.2.2] at h;exact Bool.false_ne_true h |>.elim)
   have hsub_u2: sub3 bu2 u2=true:=sub3_of_bits
     (fun h=>by rw [_h19.1,_h1.2.2.2.1] at h;rw [_h73.2.1];exact decide_eq_true (mem_union_left _ (mem_tc.mpr ⟨B0,of_decide_eq_true h,hB0c⟩)))
     (fun h=>by rw [_h19.2.1,_h0.2.2.2.1] at h;rw [_h73.2.2.1];exact decide_eq_true (mem_union_left _ (mem_tc.mpr ⟨B1,of_decide_eq_true h,hB1c⟩)))
     (fun _=>by rw [_h73.2.2.2];exact decide_eq_true (mem_union_left _ (mem_tc.mpr ⟨Tx,by rw [_h6];simp,hTxc⟩)))
   have hsub_u3: sub3 bu3 u3=true:=sub3_of_bits
     (fun h=>by rw [_h18.1,_h1.2.2.2.2.1] at h;rw [_h72.2.1];exact decide_eq_true (mem_union_left _ (mem_tc.mpr ⟨B0,of_decide_eq_true h,hB0c⟩)))
     (fun h=>by rw [_h18.2.1,_h0.2.2.2.2.1] at h;rw [_h72.2.2.1];exact decide_eq_true (mem_union_left _ (mem_tc.mpr ⟨B1,of_decide_eq_true h,hB1c⟩)))
     (fun _=>by rw [_h72.2.2.2];exact decide_eq_true (mem_union_left _ (mem_tc.mpr ⟨Tx,by rw [_h6];simp,hTxc⟩)))
   have hsub_u4: sub3 bu4 u4=true:=sub3_of_bits
     (fun h=>by rw [_h15.1,_h1.2.2.2.2.2] at h;rw [_h95.2.1];exact decide_eq_true (mem_union_left _ (mem_tc.mpr ⟨B0,of_decide_eq_true h,hB0c⟩)))
     (fun h=>by rw [_h15.2.1,_h0.2.2.2.2.2] at h;rw [_h95.2.2.1];exact decide_eq_true (mem_union_left _ (mem_tc.mpr ⟨B1,of_decide_eq_true h,hB1c⟩)))
     (fun h=>by rw [_h15.2.2] at h;exact Bool.false_ne_true h |>.elim)
   have hfA_le: ∀ (w: V) (buw ba pw: Nat),
       w∈W->ba<=1->(ba=1->w=w0\/w=w1) ->
       (bit buw 0=false->(w=w0->False)/\w∉B0.1) ->
       (bit buw 1=false->(w=w1->False)/\w∉B1.1) ->
       (bit buw 2=false->w∉Tx.1) ->
       pw=(pzA w).card ->
       ba+pw+pop3 (diff3 (diff3 (uMask w) buw) csz2)<=ac A w:=by as_aux_lemma =>
     intro w buw ba pw hwW hba1 hbaW hb0 hb1 hb2 hpw_eq
     rw [pop3_diff3]
     let fSet: Finset I :=
       (if bit (uMask w) 0&&!bit buw 0&&!bit csz2 0 then {i0} else ∅) ∪
       (if bit (uMask w) 1&&!bit buw 1&&!bit csz2 1 then {i1} else ∅) ∪
       (if bit (uMask w) 2&&!bit buw 2&&!bit csz2 2 then {i2} else ∅)
     have _h66: fSet.card =
         b2n (bit (uMask w) 0&&!bit buw 0&&!bit csz2 0) +
         b2n (bit (uMask w) 1&&!bit buw 1&&!bit csz2 1) +
         b2n (bit (uMask w) 2&&!bit buw 2&&!bit csz2 2):=by as_aux_lemma =>
       have hd01 := b13_disj_ite1 (bit (uMask w) 0&&!bit buw 0&&!bit csz2 0) (bit (uMask w) 1&&!bit buw 1&&!bit csz2 1) hi01
       have hd012 := b13_disj_ite2 (bit (uMask w) 0&&!bit buw 0&&!bit csz2 0) (bit (uMask w) 1&&!bit buw 1&&!bit csz2 1) (bit (uMask w) 2&&!bit buw 2&&!bit csz2 2) hi02 hi12
       have hcb : ∀ (j : I) (b : Bool), (if b = true then ({j} : Finset I) else ∅).card = b2n b := fun j b => by cases b <;> simp [b2n]
       dsimp only [fSet]
       rw [_cud hd012, _cud hd01, hcb, hcb, hcb]
     have _h104: fSet⊆pc A w:=by as_aux_lemma =>
       intro col hcol
       have hbu_w:=bit_mask3 (decide (i0∈used c A w)) (decide (i1∈used c A w)) (decide (i2∈used c A w))
       have _h108: ∀ (j: I) (Tj: ↑(Triples M)),j∈used c A w->c Tj=j->w∉Tj.1->csz c j=1->j∈pc A w:=by as_aux_lemma =>
         intro j Tj hjw hTjc hwTj h1
         rcases _mu hjw with ht | hp
         · obtain ⟨T,hwT,hTc⟩:=mem_tc.mp ht
           obtain ⟨Z,hZ⟩:=card_eq_one.mp h1
           have h1': T=Z:=mem_singleton.mp (by rw [← hZ]; exact _mfr ⟨mem_attach _ _,hTc⟩)
           have h2': Tj=Z:=mem_singleton.mp (by rw [← hZ]; exact _mfr ⟨mem_attach _ _,hTjc⟩)
           exact (hwTj ((h1'.trans h2'.symm)▸hwT)).elim
         · exact hp
       rcases _mu hcol with h01 | h2
       · rcases _mu h01 with h0 | h1
         · split_ifs at h0 with hc0
           · rw [mem_singleton.mp h0]
             simp only [Bool.and_eq_true,Bool.not_eq_true'] at hc0
             have huin: i0∈used c A w:=of_decide_eq_true (hbu_w.2.1▸hc0.1.1)
             have hc1': csz c i0=1:=by as_aux_lemma =>
               have hp':=hpos i0;have hno: ¬ 2<=csz c i0:=of_decide_eq_false (_h7.2.1▸hc0.2);clear * - hp' hno;omega
             exact _h108 i0 B0 huin hB0c (hb0 hc0.1.2).2 hc1'
           · simp at h0
         · split_ifs at h1 with hc1
           · rw [mem_singleton.mp h1]
             simp only [Bool.and_eq_true,Bool.not_eq_true'] at hc1
             have huin: i1∈used c A w:=of_decide_eq_true (hbu_w.2.2.1▸hc1.1.1)
             have hc1': csz c i1=1:=by as_aux_lemma =>
               have hp':=hpos i1;have hno: ¬ 2<=csz c i1:=of_decide_eq_false (_h7.2.2.1▸hc1.2);clear * - hp' hno;omega
             exact _h108 i1 B1 huin hB1c (hb1 hc1.1.2).2 hc1'
           · simp at h1
       · split_ifs at h2 with hc2
         · rw [mem_singleton.mp h2]
           simp only [Bool.and_eq_true,Bool.not_eq_true'] at hc2
           have huin: i2∈used c A w:=of_decide_eq_true (hbu_w.2.2.2▸hc2.1.1)
           have hc1': csz c i2=1:=by
             have hp':=hpos i2;have hno: ¬ 2<=csz c i2:=of_decide_eq_false (_h7.2.2.2▸hc2.2);clear * - hp' hno;omega
           exact _h108 i2 Tx huin hTxc (hb2 hc2.1.2) hc1'
         · simp at h2
     have _h122: fSet⊆U0:=by as_aux_lemma =>
       intro col hcol;rcases _mu hcol with h01 | h2
       · rcases _mu h01 with h0 | h1
         · split_ifs at h0
           · rcases mem_singleton.mp h0 with rfl;simp [U0]
           · simp at h0
         · split_ifs at h1
           · rcases mem_singleton.mp h1 with rfl;simp [U0]
           · simp at h1
       · split_ifs at h2
         · rcases mem_singleton.mp h2 with rfl;simp [U0]
         · simp at h2
     let pSet: Finset I:=(pzA w).image Prod.snd
     have _h65: pSet.card=pw:=by
       rw [hpw_eq];exact card_image_of_injOn fun p hp q hq heq=>by
         by_contra hne;exact _dl ((hA.2 p (_mf hp).1 q (_mf hq).1 hne).2 heq)
           (_mf hp).2.2.1 (_mf hq).2.2.1
     have _h101: pSet⊆pc A w:=fun col hcol=>by
       obtain ⟨p,hp,rfl⟩:=_mim hcol
       exact mem_pc.mpr ⟨p,(_mf hp).1,(_mf hp).2.2.1,rfl⟩
     have _h102: pSet⊆F0:=fun col hcol=>by
       obtain ⟨p,hp,rfl⟩:=_mim hcol;exact (_mf hp).2.1
     have _h105: Disjoint fSet pSet:=by
       rw [disjoint_left];intro col h1 h2;exact (_ms (_h102 h2)).2 (_h122 h1)
     have _h80: (pc A w).card<=ac A w:=by
       unfold pc ac;exact card_image_le
     rcases (show ba=0\/ba=1 by clear * - hba1; omega) with rfl | rfl
     · have hle:=(_clc (union_subset _h104 _h101)).trans _h80
       rw [_cud _h105,_h66,_h65] at hle;clear * - hle;omega
     · rcases hbaW rfl with hw0 | hw1
       · subst w; have hi0_pc: i0∈pc A w0:=mem_pc.mpr ⟨(({x,w0}: B),i0),hp0,Finset.mem_insert_of_mem (Finset.mem_singleton_self w0),rfl⟩
         have _h189: i0∉fSet:=fun h=>by
           rcases _mu h with h01 | h2
           · rcases _mu h01 with h0 | h1
             · split_ifs at h0 with hc0
               · simp only [Bool.and_eq_true,Bool.not_eq_true'] at hc0;exact (hb0 hc0.1.2).1 rfl
               · simp at h0
             · split_ifs at h1
               · exact hi01 (mem_singleton.mp h1)
               · simp at h1
           · split_ifs at h2
             · exact hi02 (mem_singleton.mp h2)
             · simp at h2
         have _h188: i0∉pSet:=fun h=>(_ms (_h102 h)).2 (by simp [U0])
         have hle:=(_clc (insert_subset hi0_pc (union_subset _h104 _h101))).trans _h80
         rw [_cin (by simp [_h189,_h188]),_cud _h105,
             _h66,_h65] at hle;clear * - hle;omega
       · subst w; have hi1_pc: i1∈pc A w1:=mem_pc.mpr ⟨(({x,w1}: B),i1),hp1,Finset.mem_insert_of_mem (Finset.mem_singleton_self w1),rfl⟩
         have _h186: i1∉fSet:=fun h=>by
           rcases _mu h with h01 | h2
           · rcases _mu h01 with h0 | h1
             · split_ifs at h0
               · exact hi01.symm (mem_singleton.mp h0)
               · simp at h0
             · split_ifs at h1 with hc1
               · simp only [Bool.and_eq_true,Bool.not_eq_true'] at hc1;exact (hb1 hc1.1.2).1 rfl
               · simp at h1
           · split_ifs at h2
             · exact hi12 (mem_singleton.mp h2)
             · simp at h2
         have _h185: i1∉pSet:=fun h=>(_ms (_h102 h)).2 (by simp [U0])
         have hle:=(_clc (insert_subset hi1_pc (union_subset _h104 _h101))).trans _h80
         rw [_cin (by simp [_h186,_h185]),_cud _h105,
             _h66,_h65] at hle;clear * - hle;omega
   have _h41: (if !bit bm 0 then 4 else p0)<=(used c A w0∩F0).card /\
       (if !bit bm 1 then 4 else p1)<=(used c A w1∩F0).card /\
       p2<=(used c A w2∩F0).card/\p3<=(used c A w3∩F0).card/\p4<=(used c A w4∩F0).card:=by as_aux_lemma =>
     have hp_F0: ∀ w: V,(pzA w).card<=(used c A w∩F0).card:=fun w=>by
       have hinj: Set.InjOn Prod.snd (pzA w : Set Entry):=fun p hp q hq heq=>by
         have hp':=Finset.mem_coe.mp hp;have hq':=Finset.mem_coe.mp hq
         by_contra hne;exact _dl ((hA.2 p (_mf hp').1 q (_mf hq').1 hne).2 heq)
           (_mf hp').2.2.1 (_mf hq').2.2.1
       rw [← card_image_of_injOn hinj]
       exact _clc fun col hcol=>by
         obtain ⟨p,hp,rfl⟩:=_mim hcol
         exact _mir ⟨mem_union_right _ (mem_pc.mpr ⟨p,(_mf hp).1,(_mf hp).2.2.1,rfl⟩),
           (_mf hp).2.1⟩
     refine ⟨?_,?_,hp_F0 w2,hp_F0 w3,hp_F0 w4⟩
     · rw [_h59.2.1];by_cases h: rec0=true
       · simp [h];exact hp_F0 w0
       · simp [h]
         have hsub: F0⊆used c A w0∩F0:=fun f hf=>_mir ⟨by
           by_contra hfw;exact h (decide_eq_true ⟨f,hf,hfw⟩),hf⟩
         exact (by rw [← hF0_4];exact _clc hsub)
     · rw [_h59.2.2];by_cases h: rec1=true
       · simp [h];exact hp_F0 w1
       · simp [h]
         have hsub: F0⊆used c A w1∩F0:=fun f hf=>_mir ⟨by
           by_contra hfw;exact h (decide_eq_true ⟨f,hf,hfw⟩),hf⟩
         exact (by rw [← hF0_4];exact _clc hsub)
   have _h77: ∀ w: V,(used c A w).card=pop3 (uMask w)+(used c A w∩F0).card:=by as_aux_lemma =>
     intro w;rw [_h64 w]
     have hdisj: Disjoint (used c A w∩U0) (used c A w∩F0):=by
       rw [disjoint_left];intro col h1 h2;exact (_ms (_mi h2).2).2 (_mi h1).2
     have heq: (used c A w∩U0)∪(used c A w∩F0)=used c A w:=by
       ext col;simp only [mem_union,mem_inter,F0,mem_sdiff,mem_univ,true_and];exact ⟨fun h=>h.elim And.left And.left,fun h=>by by_cases hc: col ∈ U0;exact Or.inl ⟨h,hc⟩;exact Or.inr ⟨h,hc⟩⟩
     rw [← _cud hdisj,heq]
   have hrec_Y: ∀ (w: V) (i: I),w∈W->(({x,w}: B),i)∈A->(∃ f∈F0,f∉used c A w) ->
       ∀ y∈Y,i∈used c A y:=by as_aux_lemma =>
     intro w i hwW hpw ⟨f,hfF0,hfw⟩ y hyY
     have hfx: f∉used c A x:=by rw [_h16];exact (_ms hfF0).2
     obtain ⟨hD,hrem,_,hphi,hix,_h118⟩:=recolor_preserve_phi hA hpw hfx hfw
     have hDmin: ∀ F,Valid c F->phi M (insert (({x,w}: B),f) (A.erase (({x,w}: B),i)))<=phi M F:=fun F hF=>by rw [hphi]; exact hmin F hF
     have hyx: y≠x:=fun h=>hxY (h▸hyY)
     have hyw: y≠w:=fun h=>_dl _h5 (h▸hyY) hwW
     by_contra hiy
     have hxyE : ({x,y}: B) ∈ remaining M (insert (({x,w}: B),f) (A.erase (({x,w}: B),i))) := by rw [hrem]; exact mem_nb.mp hyY
     exact bna hD hDmin hxyE hix (by rw [_h118 y hyx hyw]; exact hiy)
   have _h180: (!bit csz2 2&&((!bit csz2 0&&pop5 (and5 m0 12)==0)||(!bit csz2 1&&pop5 (and5 m1 12)==0)))=false:=by as_aux_lemma =>
     by_contra h
     have htrue: (!bit csz2 2&&((!bit csz2 0&&pop5 (and5 m0 12)==0)||(!bit csz2 1&&pop5 (and5 m1 12)==0)))=true:=by
       exact Bool.eq_true_of_not_eq_false h
     simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at htrue
     have hc2_1: csz c i2=1:=by
       have hp':=hpos i2;have hno: ¬ 2<=csz c i2:=of_decide_eq_false (_h7.2.2.2▸htrue.1);clear * - hp' hno;omega
     have hcov2: cover c i2=Tx.1:=by as_aux_lemma =>
       ext v;rw [mem_cover_iff,mem_tc];constructor
       · rintro ⟨T,hvT,hTc⟩
         obtain ⟨Z,hZ⟩:=card_eq_one.mp hc2_1
         have h1: T=Z:=mem_singleton.mp (by rw [← hZ]; exact _mfr ⟨mem_attach _ _,hTc⟩)
         have h2: Tx=Z:=mem_singleton.mp (by rw [← hZ]; exact _mfr ⟨mem_attach _ _,hTxc⟩)
         exact (h1.trans h2.symm)▸hvT
       · intro hv;exact ⟨Tx,hv,hTxc⟩
     have h12: bit 12 0=false/\bit 12 1=false/\bit 12 2=true/\bit 12 3=true/\bit 12 4=false:=by decide
     rcases htrue.2 with ⟨hc0_f,hdisj0⟩ | ⟨hc1_f,hdisj1⟩
     · have hc0_1: csz c i0=1:=by
         have hp':=hpos i0;have hno: ¬ 2<=csz c i0:=of_decide_eq_false (_h7.2.1▸hc0_f);clear * - hp' hno;omega
       have hcov0: cover c i0=B0.1:=by
         ext v;rw [mem_cover_iff,mem_tc];constructor
         · rintro ⟨T,hvT,hTc⟩
           obtain ⟨Z,hZ⟩:=card_eq_one.mp hc0_1
           have h1: T=Z:=mem_singleton.mp (by rw [← hZ]; exact _mfr ⟨mem_attach _ _,hTc⟩)
           have h2: B0=Z:=mem_singleton.mp (by rw [← hZ]; exact _mfr ⟨mem_attach _ _,hB0c⟩)
           exact (h1.trans h2.symm)▸hvT
         · intro hv;exact ⟨B0,hv,hB0c⟩
       obtain ⟨v,hv⟩:=k7_color_adj_of_no6 hc hno6 i0 i2 hi02
       rw [hcov0,hcov2] at hv;obtain ⟨hvB,hvT⟩:=_mi hv
       rw [pop5_and5,_h1.2.1,_h1.2.2.1,_h1.2.2.2.1,_h1.2.2.2.2.1,_h1.2.2.2.2.2] at hdisj0
       rw [h12.1,h12.2.1,h12.2.2.1,h12.2.2.2.1,h12.2.2.2.2] at hdisj0
       rw [_h6] at hvT
       rcases (show v=x\/v=w2\/v=w3 by simpa using hvT) with rfl | rfl | rfl
       · exact hxB0 hvB
       · simp [b2n,hvB] at hdisj0
       · exact hw3B0 hvB
     · have hc1_1: csz c i1=1:=by
         have hp':=hpos i1;have hno: ¬ 2<=csz c i1:=of_decide_eq_false (_h7.2.2.1▸hc1_f);clear * - hp' hno;omega
       have hcov1: cover c i1=B1.1:=by
         ext v;rw [mem_cover_iff,mem_tc];constructor
         · rintro ⟨T,hvT,hTc⟩
           obtain ⟨Z,hZ⟩:=card_eq_one.mp hc1_1
           have h1: T=Z:=mem_singleton.mp (by rw [← hZ]; exact _mfr ⟨mem_attach _ _,hTc⟩)
           have h2: B1=Z:=mem_singleton.mp (by rw [← hZ]; exact _mfr ⟨mem_attach _ _,hB1c⟩)
           exact (h1.trans h2.symm)▸hvT
         · intro hv;exact ⟨B1,hv,hB1c⟩
       obtain ⟨v,hv⟩:=k7_color_adj_of_no6 hc hno6 i1 i2 hi12
       rw [hcov1,hcov2] at hv;obtain ⟨hvB,hvT⟩:=_mi hv
       rw [pop5_and5,_h0.2.1,_h0.2.2.1,_h0.2.2.2.1,_h0.2.2.2.2.1,_h0.2.2.2.2.2] at hdisj1
       rw [h12.1,h12.2.1,h12.2.2.1,h12.2.2.2.1,h12.2.2.2.2] at hdisj1
       rw [_h6] at hvT
       rcases (show v=x\/v=w2\/v=w3 by simpa using hvT) with rfl | rfl | rfl
       · exact hxB1 hvB
       · simp [b2n,hvB] at hdisj1
       · simp [b2n,hvB] at hdisj1
   let t0:=(B0.1∩Y).card
   let t1:=(B1.1∩Y).card
   have _h172: 3 - pop5 m0<=t0/\t0<=4 - pop5 m0:=by
     have ht':=hB_t B0 hxB0;rw [← hpop0] at ht';have h3: 3<=B0.1.card:=(_mf B0.2).2;have h4:=QuadFrame.maxSize hL B0.1 (QuadCore.subset hM (_mf B0.2).1);clear * - ht' h3 h4;omega
   have _h171: 3 - pop5 m1<=t1/\t1<=4 - pop5 m1:=by
     have ht':=hB_t B1 hxB1;rw [← hpop1] at ht';have h3: 3<=B1.1.card:=(_mf B1.2).2;have h4:=QuadFrame.maxSize hL B1.1 (QuadCore.subset hM (_mf B1.2).1);clear * - ht' h3 h4;omega
   let badE:=or10 ew (or10 (mF 12) (or10 (mF m0) (mF m1)))
   have _h162: ∀ (T: ↑(Triples M)) (S: Nat),
       T≠B0->T≠B1->T≠Tx ->
       S=b2n (decide (w0∈T.1))+2*b2n (decide (w1∈T.1))+4*b2n (decide (w2∈T.1)) +
           8*b2n (decide (w3∈T.1))+16*b2n (decide (w4∈T.1)) ->
       d10 (mF S) badE=true:=by
     intro T S hT0 hT1 hTx hSeq
     have hS:=bit_mask5 (decide (w0∈T.1)) (decide (w1∈T.1)) (decide (w2∈T.1)) (decide (w3∈T.1)) (decide (w4∈T.1))
     rw [← hSeq] at hS
     have _h82: ∀ (U: ↑(Triples M)) (mU: Nat),
         T≠U->mU<=31 ->
         bit mU 0=decide (w0∈U.1)->bit mU 1=decide (w1∈U.1) ->
         bit mU 2=decide (w2∈U.1)->bit mU 3=decide (w3∈U.1)->bit mU 4=decide (w4∈U.1) ->
         d10 (mF S) (mF mU)=true:=by as_aux_lemma =>
       intro U mU hTU hmU hb0 hb1 hb2 hb3 hb4
       have hTU': T.1≠U.1:=fun h=>hTU (Subtype.ext h)
       have hlin:=QuadFrame.linear hL T.1 (QuadCore.subset hM (_mf T.2).1)
         U.1 (QuadCore.subset hM (_mf U.2).1) hTU'
       have hno2: ∀ {a b: V},a≠b->a∈T.1->b∈T.1->a∈U.1->b∈U.1->False:=fun hab haT hbT haU hbU=>by
         have hc':=_clc (insert_subset (_mir ⟨haT,haU⟩) (singleton_subset_iff.mpr (_mir ⟨hbT,hbU⟩)))
         rw [card_pair hab] at hc';clear * - hc' hlin;omega
       rw [d10_iff];intro e he10
       rw [bit_mF S hS.1 e he10,bit_mF mU hmU e he10]
       have hpair: ∀ {a b: V},a ≠ b ->
           (!((decide (a ∈ T.1)&&decide (b ∈ T.1))&&(decide (a ∈ U.1)&&decide (b ∈ U.1)))) = true:=by as_aux_lemma =>
         intro a b hab
         by_cases h: a ∈ T.1 /\ b ∈ T.1 /\ a ∈ U.1 /\ b ∈ U.1
         · exact False.elim (hno2 hab h.1 h.2.1 h.2.2.1 h.2.2.2)
         · simp only [Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not];exact if h1: a ∈ T.1 then (if h2: b ∈ T.1 then (if h3: a ∈ U.1 then Or.inr (Or.inr fun h4=>h ⟨h1,h2,h3,h4⟩) else Or.inr (Or.inl h3)) else Or.inl (Or.inr h2)) else Or.inl (Or.inl h1)
       interval_cases e
       · simp only [eA,eB,hS.2.1,hS.2.2.1,hb0,hb1];exact hpair hw01
       · simp only [eA,eB,hS.2.1,hS.2.2.2.1,hb0,hb2];exact hpair hw02
       · simp only [eA,eB,hS.2.1,hS.2.2.2.2.1,hb0,hb3];exact hpair hw03
       · simp only [eA,eB,hS.2.1,hS.2.2.2.2.2,hb0,hb4];exact hpair hw04
       · simp only [eA,eB,hS.2.2.1,hS.2.2.2.1,hb1,hb2];exact hpair hw12
       · simp only [eA,eB,hS.2.2.1,hS.2.2.2.2.1,hb1,hb3];exact hpair hw13
       · simp only [eA,eB,hS.2.2.1,hS.2.2.2.2.2,hb1,hb4];exact hpair hw14
       · simp only [eA,eB,hS.2.2.2.1,hS.2.2.2.2.1,hb2,hb3];exact hpair hw23
       · simp only [eA,eB,hS.2.2.2.1,hS.2.2.2.2.2,hb2,hb4];exact hpair hw24
       · simp only [eA,eB,hS.2.2.2.2.1,hS.2.2.2.2.2,hb3,hb4];exact hpair hw34
     have hd_ew: d10 (mF S) ew=true:=by
       have hsym:=_h45 T S hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 hS.2.2.2.2.2
       rw [d10_iff] at hsym ⊢;intro e he;simpa [Bool.and_comm] using hsym e he
     have h12: bit 12 0=false/\bit 12 1=false/\bit 12 2=true/\bit 12 3=true/\bit 12 4=false:=by decide
     have hd_Tx: d10 (mF S) (mF 12)=true:=_h82 Tx 12 hTx (by decide)
       (by rw [h12.1,decide_eq_false (by rw [_h6];simp [hw0x,hw02,hw03])])
       (by rw [h12.2.1,decide_eq_false (by rw [_h6];simp [hw1x,hw12,hw13])])
       (by rw [h12.2.2.1,decide_eq_true (by rw [_h6];simp)])
       (by rw [h12.2.2.2.1,decide_eq_true (by rw [_h6];simp)])
       (by rw [h12.2.2.2.2,decide_eq_false (by rw [_h6];simp [hw4x,hw24.symm,hw34.symm])])
     have hd_B0: d10 (mF S) (mF m0)=true :=
       _h82 B0 m0 hT0 _h1.1 _h1.2.1 _h1.2.2.1 _h1.2.2.2.1 _h1.2.2.2.2.1 _h1.2.2.2.2.2
     have hd_B1: d10 (mF S) (mF m1)=true :=
       _h82 B1 m1 hT1 _h0.1 _h0.2.1 _h0.2.2.1 _h0.2.2.2.1 _h0.2.2.2.2.1 _h0.2.2.2.2.2
     exact d10_or10_right _h4.2.1 (or10_le _ _) hd_ew
       (d10_or10_right (mF_le 12) (or10_le _ _) hd_Tx
         (d10_or10_right (mF_le m0) (mF_le m1) hd_B0 hd_B1))
   have hcU :
       ((r0 - degW ew 0)+(r1 - degW ew 1)+(r2 - degW ew 2)+(r3 - degW ew 3)+(r4 - degW ew 4)<=12+(p0+p1+p2+p3+p4)) /\
       (pop3 u0+p0<=(used c A w0).card/\pop3 u1+p1<=(used c A w1).card /\
        pop3 u2+p2<=(used c A w2).card/\pop3 u3+p3<=(used c A w3).card /\
        pop3 u4+p4<=(used c A w4).card) /\
       B13Diff.cU_ex m0 m1 ew badE bm csz2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4=true:=by as_aux_lemma =>
     let td0:=b2n (bit m1 0);let td1:=b2n (bit m0 1)
     let td2:=1+b2n (bit m0 2)+b2n (bit m1 2)
     let td3:=1+b2n (bit m0 3)+b2n (bit m1 3)
     let td4:=b2n (bit m0 4)+b2n (bit m1 4)
     let mf0:=if !bit bm 0 then 4 else p0
     let mf1:=if !bit bm 1 then 4 else p1
     let cap0:=min (if r0==6||0<p0 then 8 else 9) (11 - 2*td0)
     let cap1:=min (if r1==6||0<p1 then 8 else 9) (11 - 2*td1)
     let cap2:=min (if r2==6||0<p2 then 8 else 9) (11 - 2*td2)
     let cap3:=min (if r3==6||0<p3 then 8 else 9) (11 - 2*td3)
     let cap4:=min (if r4==6||0<p4 then 8 else 9) (11 - 2*td4)
     let ma0:=cap0 - r0;let ma1:=cap1 - r1;let ma2:=cap2 - r2;let ma3:=cap3 - r3;let ma4:=cap4 - r4
     let fA0:=pop3 (diff3 (diff3 u0 bu0) csz2)
     let fA1:=pop3 (diff3 (diff3 u1 bu1) csz2)
     let fA2:=pop3 (diff3 (diff3 u2 bu2) csz2)
     let fA3:=pop3 (diff3 (diff3 u3 bu3) csz2)
     let fA4:=pop3 (diff3 (diff3 u4 bu4) csz2)
     let uM0:=pop3 u0+mf0;let uM1:=pop3 u1+mf1
     let uM2:=pop3 u2+p2;let uM3:=pop3 u3+p3;let uM4:=pop3 u4+p4
     let na0:=max (1+p0+fA0) (2*uM0+r0 - 11)
     let na1:=max (1+p1+fA1) (2*uM1+r1 - 11)
     let na2:=max (p2+fA2) (2*uM2+r2 - 11)
     let na3:=max (p3+fA3) (2*uM3+r3 - 11)
     let na4:=max (p4+fA4) (2*uM4+r4 - 11)
     let uh0:=min 7 (min (4+pop3 u0) ((11 - r0+ma0) / 2))
     let uh1:=min 7 (min (4+pop3 u1) ((11 - r1+ma1) / 2))
     let uh2:=min 7 (min (4+pop3 u2) ((11 - r2+ma2) / 2))
     let uh3:=min 7 (min (4+pop3 u3) ((11 - r3+ma3) / 2))
     let uh4:=min 7 (min (4+pop3 u4) ((11 - r4+ma4) / 2))
     have _h76: ∀ (w: V) (buw tdw qdw ba pw rw mfw: Nat),
         w∈W->ba<=1->(ba=1->w=w0\/w=w1) ->
         (bit buw 0=false->(w=w0->False)/\w∉B0.1) ->
         (bit buw 1=false->(w=w1->False)/\w∉B1.1) ->
         (bit buw 2=false->w∉Tx.1) ->
         tdw<=td M w->qdw<=quadDegree L w->pw=(pzA w).card ->
         rw<=rdeg M A w->(rw=6->rdeg M A w=6) ->
         mfw<=(used c A w∩F0).card ->
         let cap:=min (if rw==6||0<pw then 8 else 9) (11 - qdw - 2*tdw)
         let ma:=cap - rw
         let fA:=pop3 (diff3 (diff3 (uMask w) buw) csz2)
         let uM:=pop3 (uMask w)+mfw
         let na:=max (ba+pw+fA) (2*uM+rw+qdw - 11)
         let uh:=min 7 (min (4+pop3 (uMask w)) ((11 - qdw - rw+ma) / 2))
         pd M w<=cap/\na<=ac A w/\ac A w<=ma/\uM<=(used c A w).card/\(used c A w).card<=uh /\
         rw+qdw+pop3 (uMask w)+tdw+pw<=11:=by as_aux_lemma =>
       intro w buw tdw qdw ba pw rw mfw hwW hba1 hbaW hb0 hb1 hb2 htdw hqdw hpw_eq hrw hrw6 hmfw
       have hdb:=QuadCore.vertexBudget hM w;rw [← pd_eq_pairDegree] at hdb
       have htd_L:=td_le_largeDegree hM w;have hpd9:=pd_le_nine hM w
       have hsp:=residual_split hA w;have huc:=used_card hc hA w
       have hus:=_h77 w
       have hF0_le4: (used c A w∩F0).card<=4:=(_clc inter_subset_right).trans (le_of_eq hF0_4)
       have hu7: (used c A w).card<=7:=(card_le_univ _).trans (by simp)
       have hfA:=hfA_le w buw ba pw hwW hba1 hbaW hb0 hb1 hb2 hpw_eq
       have hp_le_F0: pw<=(used c A w∩F0).card:=by as_aux_lemma =>
         rw [hpw_eq];have hinj: Set.InjOn Prod.snd (pzA w : Set Entry):=fun p hp q hq heq=>by
           have hp':=Finset.mem_coe.mp hp;have hq':=Finset.mem_coe.mp hq
           by_contra hne;exact _dl ((hA.2 p (_mf hp').1 q (_mf hq').1 hne).2 heq)
             (_mf hp').2.2.1 (_mf hq').2.2.1
         rw [← card_image_of_injOn hinj]
         exact _clc fun col hcol=>by
           obtain ⟨p,hp,rfl⟩:=_mim hcol
           exact _mir ⟨mem_union_right _ (mem_pc.mpr ⟨p,(_mf hp).1,(_mf hp).2.2.1,rfl⟩),
             (_mf hp).2.1⟩
       have hpd_cap: pd M w<=min (if rw==6||0<pw then 8 else 9) (11 - qdw - 2*tdw):=by as_aux_lemma =>
         have h89: pd M w <= if rw==6||0<pw then 8 else 9:=by as_aux_lemma =>
           by_cases hp0': 0<pw
           · have:=((_h3 w hwW).1 (hpw_eq▸hp0')).2;simp [hp0'];exact this
           · by_cases hr6': rw=6
             · have hrw6':=hrw6 hr6'
               have hac2: ac A w<=2:=by by_contra hgt;exact hno63 A hA hmin w hrw6' (by clear * - hgt hrw6' hsp hpd9; omega)
               simp only [hr6', beq_self_eq_true, Bool.true_or, ↓reduceIte]; clear * - hrw6' hsp hac2; omega
             · simp [hp0',hr6'];exact hpd9
         clear * - hdb htd_L htdw hqdw h89; omega
       refine ⟨hpd_cap,
         max_le hfA (by clear * - hdb htd_L hsp huc hus hrw hmfw hqdw; omega),
         by generalize min (if rw==6||0<pw then 8 else 9) (11 - qdw - 2*tdw) = capV at hpd_cap ⊢; clear * - hpd_cap hsp hrw; omega,
         by clear * - hus hmfw; omega,
         le_min hu7 (le_min (by clear * - hus hF0_le4; omega) (by generalize min (if rw==6||0<pw then 8 else 9) (11 - qdw - 2*tdw) = capV at hpd_cap ⊢; clear * - hdb htd_L hsp huc hpd_cap hqdw hrw; omega)),
         by clear * - hdb htd_L hsp huc hus hp_le_F0 htdw hqdw hrw; omega⟩
     have hb2n4 : ∀ a b c d : Bool, b2n a + b2n b + b2n c + b2n d ≤ 4 := by decide
     have hb2n3 : ∀ a b c : Bool, b2n a + b2n b + b2n c ≤ 3 := by decide
     have hs0:=_h76 w0 bu0 td0 0 1 p0 r0 mf0 (by simp [W]) le_rfl (fun _=>Or.inl rfl)
       (fun h=>by rw [_h22.1] at h;exact nomatch h)
       (fun h=>⟨hw01,by rw [_h22.2.1,_h0.2.1] at h;exact of_decide_eq_false h⟩)
       (fun _=>by rw [_h6];simp [hw0x,hw02,hw03])
       _h170 (Nat.zero_le _) rfl hr_le.1 (fun h6=>by
         by_cases hp: 0<p0
         · dsimp only [r0] at h6; rwa [if_pos hp] at h6
         · dsimp only [r0] at h6; rw [if_neg hp] at h6
           have hle : degW ew 0 ≤ 4 := by rw [_h4.2.2.1]; exact hb2n4 _ _ _ _
           clear * - h6 hle; omega)
       _h41.1
     have hs1:=_h76 w1 bu1 td1 0 1 p1 r1 mf1 (by simp [W]) le_rfl (fun _=>Or.inr rfl)
       (fun h=>⟨hw01.symm,by rw [_h21.1,_h1.2.2.1] at h;exact of_decide_eq_false h⟩)
       (fun h=>by rw [_h21.2.1] at h;exact nomatch h)
       (fun _=>by rw [_h6];simp [hw1x,hw12,hw13])
       _h169 (Nat.zero_le _) rfl hr_le.2.1 (fun h6=>by
         by_cases hp: 0<p1
         · dsimp only [r1] at h6; rwa [if_pos hp] at h6
         · dsimp only [r1] at h6; rw [if_neg hp] at h6
           have hle : degW ew 1 ≤ 4 := by rw [_h4.2.2.2.1]; exact hb2n4 _ _ _ _
           clear * - h6 hle; omega)
       _h41.2.1
     have hs2:=_h76 w2 bu2 td2 0 0 p2 r2 p2 (by simp [W]) (Nat.zero_le 1) (fun h=>nomatch h)
       (fun h=>⟨hw02.symm,by rw [_h19.1,_h1.2.2.2.1] at h;exact of_decide_eq_false h⟩)
       (fun h=>⟨hw12.symm,by rw [_h19.2.1,_h0.2.2.2.1] at h;exact of_decide_eq_false h⟩)
       (fun h=>by rw [_h19.2.2] at h;exact nomatch h)
       (by dsimp only [td2]; rw [_h1.2.2.2.1,_h0.2.2.2.1];exact _h29 w2 (by simp)) (Nat.zero_le _) rfl hr_le.2.2.1
       (fun h6=>by
         by_cases hp: 0<p2
         · dsimp only [r2] at h6; rwa [if_pos hp] at h6
         · dsimp only [r2] at h6; rw [if_neg hp] at h6
           have hle : degW ew 2 ≤ 3 := by rw [_h4.2.2.2.2.1]; exact hb2n3 _ _ _
           clear * - h6 hle; omega)
       _h41.2.2.1
     have hs3:=_h76 w3 bu3 td3 0 0 p3 r3 p3 (by simp [W]) (Nat.zero_le 1) (fun h=>nomatch h)
       (fun h=>⟨hw03.symm,by rw [_h18.1,_h1.2.2.2.2.1] at h;exact of_decide_eq_false h⟩)
       (fun h=>⟨hw13.symm,by rw [_h18.2.1,_h0.2.2.2.2.1] at h;exact of_decide_eq_false h⟩)
       (fun h=>by rw [_h18.2.2] at h;exact nomatch h)
       (by dsimp only [td3]; rw [_h1.2.2.2.2.1,_h0.2.2.2.2.1];exact _h29 w3 (by simp)) (Nat.zero_le _) rfl hr_le.2.2.2.1
       (fun h6=>by
         by_cases hp: 0<p3
         · dsimp only [r3] at h6; rwa [if_pos hp] at h6
         · dsimp only [r3] at h6; rw [if_neg hp] at h6
           have hle : degW ew 3 ≤ 3 := by rw [_h4.2.2.2.2.2.1]; exact hb2n3 _ _ _
           clear * - h6 hle; omega)
       _h41.2.2.2.1
     have hs4:=_h76 w4 bu4 td4 0 0 p4 r4 p4 (by simp [W]) (Nat.zero_le 1) (fun h=>nomatch h)
       (fun h=>⟨hw04.symm,by rw [_h15.1,_h1.2.2.2.2.2] at h;exact of_decide_eq_false h⟩)
       (fun h=>⟨hw14.symm,by rw [_h15.2.1,_h0.2.2.2.2.2] at h;exact of_decide_eq_false h⟩)
       (fun _=>by rw [_h6];simp [hw4x,hw24.symm,hw34.symm])
       (by dsimp only [td4]; rw [_h1.2.2.2.2.2,_h0.2.2.2.2.2];exact _h98) (Nat.zero_le _) rfl hr_le.2.2.2.2
       (fun h6=>by
         by_cases hp: 0<p4
         · dsimp only [r4] at h6; rwa [if_pos hp] at h6
         · dsimp only [r4] at h6; rw [if_neg hp] at h6
           have hle : degW ew 4 ≤ 4 := by rw [_h4.2.2.2.2.2.2.1]; exact hb2n4 _ _ _ _
           clear * - h6 hle; omega)
       _h41.2.2.2.2
     have hedge_ok: ∀ (a b: V) (uha uhb: Nat),
         ({a,b}: B)∈E->(used c A a).card<=uha->(used c A b).card<=uhb ->
         or3 (uMask a) (uMask b)=7/\7+pop3 (and3 (uMask a) (uMask b))<=uha+uhb:=by as_aux_lemma =>
       intro a b uha uhb habE ha hb
       have _h33: used c A a∪used c A b=univ:=by as_aux_lemma =>
         ext col;simp only [mem_union,mem_univ,iff_true]
         by_contra h;push_neg at h;exact bna hA hmin habE h.1 h.2
       have hba:=bit_mask3 (decide (i0∈used c A a)) (decide (i1∈used c A a)) (decide (i2∈used c A a))
       have hbb:=bit_mask3 (decide (i0∈used c A b)) (decide (i1∈used c A b)) (decide (i2∈used c A b))
       have hor: or3 (uMask a) (uMask b)=7:=or3_eq_seven
         (by rw [hba.2.1,hbb.2.1];rcases _mu (_h33.symm▸mem_univ i0) with h | h
             · exact Or.inl (decide_eq_true h)
             · exact Or.inr (decide_eq_true h))
         (by rw [hba.2.2.1,hbb.2.2.1];rcases _mu (_h33.symm▸mem_univ i1) with h | h
             · exact Or.inl (decide_eq_true h)
             · exact Or.inr (decide_eq_true h))
         (by rw [hba.2.2.2,hbb.2.2.2];rcases _mu (_h33.symm▸mem_univ i2) with h | h
             · exact Or.inl (decide_eq_true h)
             · exact Or.inr (decide_eq_true h))
       have hand: pop3 (and3 (uMask a) (uMask b))<=(used c A a∩used c A b).card:=by as_aux_lemma =>
         rw [pop3_and3,hba.2.1,hba.2.2.1,hba.2.2.2,hbb.2.1,hbb.2.2.1,hbb.2.2.2]
         have h1: (used c A a∩used c A b∩U0).card<=(used c A a∩used c A b).card:=_clc inter_subset_left
         have h2: (used c A a∩used c A b∩U0).card =
             ∑ j∈U0,if j∈used c A a∩used c A b then 1 else 0:=by as_aux_lemma =>
           exact b13_inter_card_eq_sum _ _
         rw [h2] at h1
         simp only [U0,sum_insert (show i0∉({i1,i2}: Finset I) by simp [hi01,hi02]),sum_pair hi12,mem_inter] at h1
         have ht: ∀ (P Q: Prop) [Decidable P] [Decidable Q],b2n (decide P&&decide Q)=if P/\Q then 1 else 0:=by as_aux_lemma =>
           intro P Q _ _;by_cases hP: P <;> by_cases hQ: Q <;> simp [b2n,hP,hQ]
         rw [ht,ht,ht];clear * - h1;omega
       have hcu:=card_union_add_card_inter (used c A a) (used c A b)
       rw [_h33,card_univ,Fintype.card_fin] at hcu
       exact ⟨hor,by clear * - hcu hand ha hb;omega⟩
     have _h20: ∀ (e: Nat) (a b: V) (uha uhb: Nat),
         bit ew e=decide (({a,b}: B)∈E)->(used c A a).card<=uha->(used c A b).card<=uhb ->
         (!bit ew e||(or3 (uMask a) (uMask b)==7&&7+pop3 (and3 (uMask a) (uMask b))<=uha+uhb))=true:=by as_aux_lemma =>
       intro e a b uha uhb he ha hb
       rw [he];by_cases hE: ({a,b}: B)∈E
       · have ⟨h1,h2⟩:=hedge_ok a b uha uhb hE ha hb
         simp [hE,h1,h2]
       · simp [hE]
     have hokU: (sub3 bu0 u0&&sub3 bu1 u1&&sub3 bu2 u2&&sub3 bu3 u3&&sub3 bu4 u4 &&
         na0<=ma0&&na1<=ma1&&na2<=ma2&&na3<=ma3&&na4<=ma4 &&
         uM0<=uh0&&uM1<=uh1&&uM2<=uh2&&uM3<=uh3&&uM4<=uh4 &&
         r0+pop3 u0+td0+p0<=11&&r1+pop3 u1+td1+p1<=11 &&
         r2+pop3 u2+td2+p2<=11&&r3+pop3 u3+td3+p3<=11 &&
         r4+pop3 u4+td4+p4<=11)=true:=by as_aux_lemma =>
       simp only [Bool.and_eq_true,decide_eq_true_eq]
       exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub_u0,hsub_u1⟩,hsub_u2⟩,hsub_u3⟩,hsub_u4⟩,
         by simpa only [Nat.zero_add, Nat.add_zero, Nat.sub_zero] using hs0.2.1.trans hs0.2.2.1⟩, by simpa only [Nat.zero_add, Nat.add_zero, Nat.sub_zero] using hs1.2.1.trans hs1.2.2.1⟩, by simpa only [Nat.zero_add, Nat.add_zero, Nat.sub_zero] using hs2.2.1.trans hs2.2.2.1⟩,
         by simpa only [Nat.zero_add, Nat.add_zero, Nat.sub_zero] using hs3.2.1.trans hs3.2.2.1⟩, by simpa only [Nat.zero_add, Nat.add_zero, Nat.sub_zero] using hs4.2.1.trans hs4.2.2.1⟩,
         by simpa only [Nat.zero_add, Nat.add_zero, Nat.sub_zero] using hs0.2.2.2.1.trans hs0.2.2.2.2.1⟩, by simpa only [Nat.zero_add, Nat.add_zero, Nat.sub_zero] using hs1.2.2.2.1.trans hs1.2.2.2.2.1⟩,
         by simpa only [Nat.zero_add, Nat.add_zero, Nat.sub_zero] using hs2.2.2.2.1.trans hs2.2.2.2.2.1⟩, by simpa only [Nat.zero_add, Nat.add_zero, Nat.sub_zero] using hs3.2.2.2.1.trans hs3.2.2.2.2.1⟩,
         by simpa only [Nat.zero_add, Nat.add_zero, Nat.sub_zero] using hs4.2.2.2.1.trans hs4.2.2.2.2.1⟩,
         by simpa only [Nat.add_zero] using hs0.2.2.2.2.2⟩,
         by simpa only [Nat.add_zero] using hs1.2.2.2.2.2⟩,
         by simpa only [Nat.add_zero] using hs2.2.2.2.2.2⟩,
         by simpa only [Nat.add_zero] using hs3.2.2.2.2.2⟩,
         by simpa only [Nat.add_zero] using hs4.2.2.2.2.2⟩
     have hokE: ((!bit ew 0||(or3 u0 u1==7&&7+pop3 (and3 u0 u1)<=uh0+uh1)) &&
         (!bit ew 1||(or3 u0 u2==7&&7+pop3 (and3 u0 u2)<=uh0+uh2)) &&
         (!bit ew 2||(or3 u0 u3==7&&7+pop3 (and3 u0 u3)<=uh0+uh3)) &&
         (!bit ew 3||(or3 u0 u4==7&&7+pop3 (and3 u0 u4)<=uh0+uh4)) &&
         (!bit ew 4||(or3 u1 u2==7&&7+pop3 (and3 u1 u2)<=uh1+uh2)) &&
         (!bit ew 5||(or3 u1 u3==7&&7+pop3 (and3 u1 u3)<=uh1+uh3)) &&
         (!bit ew 6||(or3 u1 u4==7&&7+pop3 (and3 u1 u4)<=uh1+uh4)) &&
         (!bit ew 7||(or3 u2 u3==7&&7+pop3 (and3 u2 u3)<=uh2+uh3)) &&
         (!bit ew 8||(or3 u2 u4==7&&7+pop3 (and3 u2 u4)<=uh2+uh4)) &&
         (!bit ew 9||(or3 u3 u4==7&&7+pop3 (and3 u3 u4)<=uh3+uh4)))=true:=by as_aux_lemma =>
       simp only [Bool.and_eq_true]
       refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
       · exact _h20 0 w0 w1 uh0 uh1 _h4.2.2.2.2.2.2.2.1 hs0.2.2.2.2.1 hs1.2.2.2.2.1
       · exact _h20 1 w0 w2 uh0 uh2 _h4.2.2.2.2.2.2.2.2.1 hs0.2.2.2.2.1 hs2.2.2.2.2.1
       · exact _h20 2 w0 w3 uh0 uh3 _h4.2.2.2.2.2.2.2.2.2.1 hs0.2.2.2.2.1 hs3.2.2.2.2.1
       · exact _h20 3 w0 w4 uh0 uh4 _h4.2.2.2.2.2.2.2.2.2.2.1 hs0.2.2.2.2.1 hs4.2.2.2.2.1
       · exact _h20 4 w1 w2 uh1 uh2 _h4.2.2.2.2.2.2.2.2.2.2.2.1 hs1.2.2.2.2.1 hs2.2.2.2.2.1
       · exact _h20 5 w1 w3 uh1 uh3 _h4.2.2.2.2.2.2.2.2.2.2.2.2.1 hs1.2.2.2.2.1 hs3.2.2.2.2.1
       · exact _h20 6 w1 w4 uh1 uh4 _h4.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs1.2.2.2.2.1 hs4.2.2.2.2.1
       · simp [_h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
       · exact _h20 8 w2 w4 uh2 uh4 _h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs2.2.2.2.2.1 hs4.2.2.2.2.1
       · exact _h20 9 w3 w4 uh3 uh4 _h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hs3.2.2.2.2.1 hs4.2.2.2.2.1
     let nw0:=r0 - degW ew 0;let nw1:=r1 - degW ew 1
     let nw2:=r2 - degW ew 2;let nw3:=r3 - degW ew 3;let nw4:=r4 - degW ew 4
     let eRYW:=nw0+nw1+nw2+nw3+nw4
     let P:=p0+p1+p2+p3+p4
     let sp:=14+(r0+na0+nw0+p0)+(r1+na1+nw1+p1)+(r2+na2+nw2+p2) +
                    (r3+na3+nw3+p3)+(r4+na4+nw4+p4)
     have _h25: eRYW <= ∑ y∈Y,(rdeg M A y - 1):=by as_aux_lemma =>
       have hY_le: ∀ y∈Y,(nb E y∩W).card<=rdeg M A y - 1:=fun y hyY=>by
         rw [← _h14 y]
         have hx_in: x∈nb E y:=by rw [mem_nb,Finset.pair_comm];exact mem_nb.mp hyY
         have:=_clc (insert_subset hx_in inter_subset_left: insert x (nb E y∩W)⊆nb E y)
         rw [_cin (fun h=>hxW (_mi h).2)] at this; clear * - this; omega
       have h0:=_h2 w0 (by simp [W]);rw [← _h47] at h0
       have h1:=_h2 w1 (by simp [W]);rw [← _h46] at h1
       have h2:=_h2 w2 (by simp [W]);rw [← _h36] at h2
       have h3:=_h2 w3 (by simp [W]);rw [← _h35] at h3
       have h4:=_h2 w4 (by simp [W]);rw [← _h34] at h4
       have hsum:=sum_le_sum hY_le;dsimp only [eRYW,nw0,nw1,nw2,nw3,nw4];clear * - hsum hsum_WY hW_nw_sum h0 h1 h2 h3 h4 hr_le; clear_value r0 r1 r2 r3 r4 p0 p1 p2 p3 p4; omega
     have hsumAcY_geP: P <= ∑ y∈Y,ac A y:=by as_aux_lemma =>
       dsimp only [P]; rw [← _h24]
       calc AF0Y.card = ∑ p∈AF0Y,(p.1∩Y).card:=by as_aux_lemma =>
             rw [sum_congr rfl fun p hp=>(_mf hp).2.2,sum_const,smul_eq_mul,mul_one]
         _ = ∑ p∈AF0Y,∑ y∈Y,if y∈p.1 then 1 else 0:=sum_congr rfl fun p _=>by
             exact b13_inter_card_eq_sum _ _
         _ = ∑ y∈Y,∑ p∈AF0Y,if y∈p.1 then 1 else 0:=sum_comm
         _ <= ∑ y∈Y,ac A y:=sum_le_sum fun y _=>by
             rw [← sum_filter,← card_eq_sum_ones]
             exact _clc fun p hp=>_mfr ⟨(_mf (_mf hp).1).1,(_mf hp).2⟩
     have _h37: sp <= ∑ v: V,pd M v:=by as_aux_lemma =>
       have _h139: ∑ v: V,pd M v=pd M x+(∑ y∈Y,pd M y)+(∑ w∈W,pd M w):=by as_aux_lemma =>
         rw [← hpart,sum_insert (by simp [hxY,hxW]),sum_union _h5]; clear * -; omega
       have hpdx: pd M x=8:=by rw [← residual_split hA x,hrx,hacx]
       have hpdW: ∑ w∈W,pd M w=pd M w0+pd M w1+pd M w2+pd M w3+pd M w4:=by as_aux_lemma =>
         simp only [W,sum_insert (show w0∉({w1,w2,w3,w4}: B) by simp [hw01,hw02,hw03,hw04]),
           sum_insert (show w1∉({w2,w3,w4}: B) by simp [hw12,hw13,hw14]),
           sum_insert (show w2∉({w3,w4}: B) by simp [hw23,hw24]),
           sum_insert (show w3∉({w4}: B) by simp [hw34]),sum_singleton];ac_rfl
       have hpdY: ∑ y∈Y,pd M y=(∑ y∈Y,rdeg M A y)+(∑ y∈Y,ac A y):=by as_aux_lemma =>
         rw [← sum_add_distrib];exact sum_congr rfl fun y _=>(residual_split hA y).symm
       have hY_r: 6+eRYW <= ∑ y∈Y,rdeg M A y:=by as_aux_lemma =>
         have h1: ∑ y∈Y,rdeg M A y=(∑ y∈Y,(rdeg M A y - 1))+6:=by as_aux_lemma =>
           have hpt: ∀ y∈Y,rdeg M A y=(rdeg M A y - 1)+1:=fun y hy=>by
             have h1': 1<=rdeg M A y:=Finset.one_le_card.mpr ⟨({x,y}: B),_mfr ⟨mem_nb.mp hy,by simp⟩⟩; clear * - h1'; omega
           rw [sum_congr rfl hpt,sum_add_distrib,sum_const,smul_eq_mul,hY6,mul_one]
         clear * - h1 _h25; generalize eRYW = _e at _h25 ⊢; omega
       have h0:=residual_split hA w0;have h1:=residual_split hA w1
       have h2:=residual_split hA w2;have h3:=residual_split hA w3;have h4:=residual_split hA w4
       have ha0 : na0 <= ac A w0 := by simpa only [Nat.zero_add, Nat.add_zero, Nat.sub_zero] using hs0.2.1
       have ha1 : na1 <= ac A w1 := by simpa only [Nat.zero_add, Nat.add_zero, Nat.sub_zero] using hs1.2.1
       have ha2 : na2 <= ac A w2 := by simpa only [Nat.zero_add, Nat.add_zero, Nat.sub_zero] using hs2.2.1
       have ha3 : na3 <= ac A w3 := by simpa only [Nat.zero_add, Nat.add_zero, Nat.sub_zero] using hs3.2.1
       have ha4 : na4 <= ac A w4 := by simpa only [Nat.zero_add, Nat.add_zero, Nat.sub_zero] using hs4.2.1
       change 14 + (r0 + na0 + nw0 + p0) + (r1 + na1 + nw1 + p1) + (r2 + na2 + nw2 + p2) + (r3 + na3 + nw3 + p3) + (r4 + na4 + nw4 + p4) ≤ ∑ v : V, pd M v
       change 6 + (nw0 + nw1 + nw2 + nw3 + nw4) ≤ ∑ y ∈ Y, rdeg M A y at hY_r
       change p0 + p1 + p2 + p3 + p4 ≤ ∑ y ∈ Y, ac A y at hsumAcY_geP
       clear * - _h139 hpdx hpdW hpdY hY_r hsumAcY_geP h0 h1 h2 h3 h4 hr_le ha0 ha1 ha2 ha3 ha4
       clear_value na0 na1 na2 na3 na4 nw0 nw1 nw2 nw3 nw4 r0 r1 r2 r3 r4 p0 p1 p2 p3 p4
       omega
     have _h175:=sum_pd_le_72 hL hM
     let rem0:=11 - r0 - pop3 u0 - td0 - p0;let rem1:=11 - r1 - pop3 u1 - td1 - p1
     let rem2:=11 - r2 - pop3 u2 - td2 - p2;let rem3:=11 - r3 - pop3 u3 - td3 - p3;let rem4:=11 - r4 - pop3 u4 - td4 - p4
     let mt0:=min (4 - p0) (rem0 / 2);let mt1:=min (4 - p1) (rem1 / 2)
     let mt2:=min (4 - p2) (rem2 / 2);let mt3:=min (4 - p3) (rem3 / 2);let mt4:=min (4 - p4) (rem4 / 2)
     let blkW:=b2n (mt0==0)+b2n (mt1==0)*2+b2n (mt2==0)*4+b2n (mt3==0)*8+b2n (mt4==0)*16
     have _h40: bit blkW 0=(mt0==0)/\bit blkW 1=(mt1==0)/\bit blkW 2=(mt2==0) /\
         bit blkW 3=(mt3==0)/\bit blkW 4=(mt4==0):=by as_aux_lemma =>
       have h:=bit_mask5 (mt0==0) (mt1==0) (mt2==0) (mt3==0) (mt4==0)
       have heq: blkW=b2n (mt0==0)+2*b2n (mt1==0)+4*b2n (mt2==0)+8*b2n (mt3==0)+16*b2n (mt4==0):=by
         simp only [blkW];ring
       rw [heq];exact h.2
     have hmt0: (RF0.filter fun T=>w0∈T.1).card<=mt0 :=
       _h17 w0 td0 0 (pop3 u0) p0 r0 (by simp [W]) htdU_0 (Nat.zero_le _) (le_of_eq (_h64 w0)) rfl hr_le.1
     have hmt1: (RF0.filter fun T=>w1∈T.1).card<=mt1 :=
       _h17 w1 td1 0 (pop3 u1) p1 r1 (by simp [W]) htdU_1 (Nat.zero_le _) (le_of_eq (_h64 w1)) rfl hr_le.2.1
     have hmt2: (RF0.filter fun T=>w2∈T.1).card<=mt2 :=
       _h17 w2 td2 0 (pop3 u2) p2 r2 (by simp [W]) (by dsimp only [td2]; rw [_h1.2.2.2.1,_h0.2.2.2.1];exact _h99 w2 (by simp))
         (Nat.zero_le _) (le_of_eq (_h64 w2)) rfl hr_le.2.2.1
     have hmt3: (RF0.filter fun T=>w3∈T.1).card<=mt3 :=
       _h17 w3 td3 0 (pop3 u3) p3 r3 (by simp [W]) (by dsimp only [td3]; rw [_h1.2.2.2.2.1,_h0.2.2.2.2.1];exact _h99 w3 (by simp))
         (Nat.zero_le _) (le_of_eq (_h64 w3)) rfl hr_le.2.2.2.1
     have hmt4: (RF0.filter fun T=>w4∈T.1).card<=mt4 :=
       _h17 w4 td4 0 (pop3 u4) p4 r4 (by simp [W]) (by dsimp only [td4]; rw [_h1.2.2.2.2.2,_h0.2.2.2.2.2];exact htdU_4)
         (Nat.zero_le _) (le_of_eq (_h64 w4)) rfl hr_le.2.2.2.2
     let wm:=fun c_idx excl =>
       b2n (!bit excl 0&&bit u0 c_idx&&1<=rem0) +
       b2n (!bit excl 1&&bit u1 c_idx&&1<=rem1)*2 +
       b2n (!bit excl 2&&bit u2 c_idx&&1<=rem2)*4 +
       b2n (!bit excl 3&&bit u3 c_idx&&1<=rem3)*8 +
       b2n (!bit excl 4&&bit u4 c_idx&&1<=rem4)*16
     have _h49: ∀ (c_idx: Nat) (col: I) (Bfirst: ↑(Triples M)) (excl: Nat),
         c_idx<3->c Bfirst=col->2<=csz c col ->
         (col=i0->c_idx=0/\Bfirst=B0/\bit excl 0=true/\bit excl 1=bit m0 1/\bit excl 2=bit m0 2/\bit excl 3=bit m0 3/\bit excl 4=bit m0 4) ->
         (col=i1->c_idx=1/\Bfirst=B1/\bit excl 0=bit m1 0/\bit excl 1=true/\bit excl 2=bit m1 2/\bit excl 3=bit m1 3/\bit excl 4=bit m1 4) ->
         (col=i2->c_idx=2/\Bfirst=Tx/\bit excl 0=false/\bit excl 1=false/\bit excl 2=true/\bit excl 3=true/\bit excl 4=false) ->
         (col=i0\/col=i1\/col=i2) ->
         ∃ B': ↑(Triples M),c B'=col/\B'≠Bfirst/\x∉B'.1 /\
           B13Diff.bT2_ex (wm c_idx excl) badE<=(B'.1∩Y).card:=by as_aux_lemma =>
       intro c_idx col Bfirst excl hc3 hBf hcsz2 h0 h1 h2 hcol_or
       clear cap0 cap1 cap2 cap3 cap4 ma0 ma1 ma2 ma3 ma4 fA0 fA1 fA2 fA3 fA4 uM0 uM1 uM2 uM3 uM4 na0 na1 na2 na3 na4 uh0 uh1 uh2 uh3 uh4 nw0 nw1 nw2 nw3 nw4 eRYW P sp mt0 mt1 mt2 mt3 mt4 blkW hokU hokE _h25 hsumAcY_geP _h37 hmt0 hmt1 hmt2 hmt3 hmt4 _h40
       have hBf_in: Bfirst∈cblk c col:=_mfr ⟨mem_attach _ _,hBf⟩
       have _h161: 0<((cblk c col).erase Bfirst).card:=by as_aux_lemma =>
         rw [card_erase_of_mem hBf_in]; unfold csz at hcsz2; clear * - hcsz2; omega
       obtain ⟨B',hB'e⟩:=card_pos.mp _h161
       have hB'ne: B'≠Bfirst:=(mem_erase.mp hB'e).1
       have hB'c: c B'=col:=(_mf (mem_erase.mp hB'e).2).2
       have hxB': x∉B'.1:=by as_aux_lemma =>
         rcases hcol_or with rfl | rfl | rfl
         · exact fun hx=>_dl ((hA.1 _ hp0).2 B' hB'c) hx (by simp)
         · exact fun hx=>_dl ((hA.1 _ hp1).2 B' hB'c) hx (by simp)
         · exact fun hx=>hc B' Tx (by rw [← (h2 rfl).2.1];exact hB'ne) ⟨x,_mir ⟨hx,by rw [_h6];simp⟩⟩ (hB'c.trans hTxc.symm)
       have hB'0: B'≠B0:=fun heq=>by
         rcases hcol_or with rfl | rfl | rfl
         · exact hB'ne (heq.trans (h0 rfl).2.1.symm)
         · exact hi01 (hB0c.symm.trans (congrArg c heq.symm |>.trans hB'c))
         · exact hi02 (hB0c.symm.trans (congrArg c heq.symm |>.trans hB'c))
       have hB'1: B'≠B1:=fun heq=>by
         rcases hcol_or with rfl | rfl | rfl
         · exact hi01 (hB'c.symm.trans (congrArg c heq |>.trans hB1c))
         · exact hB'ne (heq.trans (h1 rfl).2.1.symm)
         · exact hi12 (hB1c.symm.trans (congrArg c heq.symm |>.trans hB'c))
       have hB'T: B'≠Tx:=fun heq=>by
         rcases hcol_or with rfl | rfl | rfl
         · exact hi02 (hB'c.symm.trans (congrArg c heq |>.trans hTxc))
         · exact hi12 (hB'c.symm.trans (congrArg c heq |>.trans hTxc))
         · exact hB'ne (heq.trans (h2 rfl).2.1.symm)
       let S:=b2n (decide (w0∈B'.1))+2*b2n (decide (w1∈B'.1))+4*b2n (decide (w2∈B'.1)) +
                8*b2n (decide (w3∈B'.1))+16*b2n (decide (w4∈B'.1))
       have hS:=bit_mask5 (decide (w0∈B'.1)) (decide (w1∈B'.1)) (decide (w2∈B'.1)) (decide (w3∈B'.1)) (decide (w4∈B'.1))
       have hpopS: pop5 S=(B'.1∩W).card:=by as_aux_lemma =>
         rw [pop5,hS.2.1,hS.2.2.1,hS.2.2.2.1,hS.2.2.2.2.1,hS.2.2.2.2.2,_h63 B'.1]
       have _h52 :
           bit (wm c_idx excl) 0=(!bit excl 0&&bit u0 c_idx&&1<=rem0) /\
           bit (wm c_idx excl) 1=(!bit excl 1&&bit u1 c_idx&&1<=rem1) /\
           bit (wm c_idx excl) 2=(!bit excl 2&&bit u2 c_idx&&1<=rem2) /\
           bit (wm c_idx excl) 3=(!bit excl 3&&bit u3 c_idx&&1<=rem3) /\
           bit (wm c_idx excl) 4=(!bit excl 4&&bit u4 c_idx&&1<=rem4):=by as_aux_lemma =>
         have hb:=bit_mask5 (!bit excl 0&&bit u0 c_idx&&1<=rem0) (!bit excl 1&&bit u1 c_idx&&1<=rem1)
           (!bit excl 2&&bit u2 c_idx&&1<=rem2) (!bit excl 3&&bit u3 c_idx&&1<=rem3)
           (!bit excl 4&&bit u4 c_idx&&1<=rem4)
         have heq: wm c_idx excl=b2n (!bit excl 0&&bit u0 c_idx&&1<=rem0) +
             2*b2n (!bit excl 1&&bit u1 c_idx&&1<=rem1)+4*b2n (!bit excl 2&&bit u2 c_idx&&1<=rem2) +
             8*b2n (!bit excl 3&&bit u3 c_idx&&1<=rem3)+16*b2n (!bit excl 4&&bit u4 c_idx&&1<=rem4):=by as_aux_lemma =>
           simp only [wm];ring
         rw [heq];exact hb.2
       have _h115: ∀ (w: V) (tdw qdw pw rw: Nat),
           w∈B'.1->w∈W->qdw<=quadDegree L w->pw=(pzA w).card->rw<=rdeg M A w ->
           (w=w0->tdw=td0)->(w=w1->tdw=td1) ->
           (w=w2->tdw=td2)->(w=w3->tdw=td3)->(w=w4->tdw=td4) ->
           1<=11 - qdw - rw - pop3 (uMask w) - tdw - pw:=by as_aux_lemma =>
         intro w tdw qdw pw rw hwB' hwW hqdw hpw_eq hrw hw0' hw1' hw2' hw3' hw4'
         have htd_plus1: tdw+1<=td M w:=by as_aux_lemma =>
           rw [← ti_card w]
           have hB'in: B'∈ti (M:=M) w:=_mfr ⟨mem_attach _ _,hwB'⟩
           rcases (show w0=w\/w1=w\/w2=w\/w3=w\/w4=w by simpa [W, eq_comm] using hwW) with
             rfl | rfl | rfl | rfl | rfl
           · rw [hw0' rfl,show td0=b2n (bit m1 0) from rfl,_h0.2.1]
             by_cases h: w0∈B1.1
             · have:=_clc (insert_subset hB'in (singleton_subset_iff.mpr (_mfr ⟨mem_attach _ _,h⟩)))
               rw [card_pair hB'1] at this;simp only [b2n,decide_eq_true h,↓reduceIte];exact this
             · simp only [b2n,decide_eq_false h,Bool.false_eq_true,↓reduceIte,Nat.zero_add];exact Finset.one_le_card.mpr ⟨B',hB'in⟩
           · rw [hw1' rfl,show td1=b2n (bit m0 1) from rfl,_h1.2.2.1]
             by_cases h: w1∈B0.1
             · have:=_clc (insert_subset hB'in (singleton_subset_iff.mpr (_mfr ⟨mem_attach _ _,h⟩)))
               rw [card_pair hB'0] at this;simp only [b2n,decide_eq_true h,↓reduceIte];exact this
             · simp only [b2n,decide_eq_false h,Bool.false_eq_true,↓reduceIte,Nat.zero_add];exact Finset.one_le_card.mpr ⟨B',hB'in⟩
           · have hwTx: w2∈Tx.1:=by rw [_h6];exact mem_insert_of_mem (mem_insert_self _ _)
             have hT0: Tx≠B0:=fun h=>_h62 (congrArg Subtype.val h.symm)
             have hT1: Tx≠B1:=fun h=>_h42 (congrArg Subtype.val h.symm)
             have h01: B0≠B1:=fun h=>_h12 (congrArg Subtype.val h)
             rw [hw2' rfl,show td2=1+b2n (bit m0 2)+b2n (bit m1 2) from rfl,_h1.2.2.2.1,_h0.2.2.2.1]
             by_cases h0': w2∈B0.1 <;> by_cases h1': w2∈B1.1
             · have hsub: ({B',Tx,B0,B1}: Finset ↑(Triples M))⊆ti (M:=M) w2:=by as_aux_lemma =>
                 intro T hT;rcases (show T=B'\/T=Tx\/T=B0\/T=B1 by simpa using hT) with rfl | rfl | rfl | rfl <;>
                   exact _mfr ⟨mem_attach _ _,by assumption⟩
               have:=_clc hsub;rw [_cin (by simp [hB'T,hB'0,hB'1]),
                 _cin (by simp [hT0,hT1]),card_pair h01] at this;simp [b2n,h0',h1'];exact this
             · have hsub: ({B',Tx,B0}: Finset ↑(Triples M))⊆ti (M:=M) w2:=by as_aux_lemma =>
                 intro T hT;rcases (show T=B'\/T=Tx\/T=B0 by simpa using hT) with rfl | rfl | rfl <;>
                   exact _mfr ⟨mem_attach _ _,by assumption⟩
               have:=_clc hsub;rw [_cin (by simp [hB'T,hB'0]),card_pair hT0] at this;simp [b2n,h0',h1'];exact this
             · have hsub: ({B',Tx,B1}: Finset ↑(Triples M))⊆ti (M:=M) w2:=by as_aux_lemma =>
                 intro T hT;rcases (show T=B'\/T=Tx\/T=B1 by simpa using hT) with rfl | rfl | rfl <;>
                   exact _mfr ⟨mem_attach _ _,by assumption⟩
               have:=_clc hsub;rw [_cin (by simp [hB'T,hB'1]),card_pair hT1] at this;simp [b2n,h0',h1'];exact this
             · have hsub: ({B',Tx}: Finset ↑(Triples M))⊆ti (M:=M) w2:=by as_aux_lemma =>
                 intro T hT;rcases (show T=B'\/T=Tx by simpa using hT) with rfl | rfl <;>
                   exact _mfr ⟨mem_attach _ _,by assumption⟩
               have:=_clc hsub;rw [card_pair hB'T] at this;simp [b2n,h0',h1'];exact this
           · have hwTx: w3∈Tx.1:=by rw [_h6];exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
             have hT0: Tx≠B0:=fun h=>_h62 (congrArg Subtype.val h.symm)
             have hT1: Tx≠B1:=fun h=>_h42 (congrArg Subtype.val h.symm)
             have h01: B0≠B1:=fun h=>_h12 (congrArg Subtype.val h)
             rw [hw3' rfl,show td3=1+b2n (bit m0 3)+b2n (bit m1 3) from rfl,_h1.2.2.2.2.1,_h0.2.2.2.2.1]
             by_cases h0': w3∈B0.1 <;> by_cases h1': w3∈B1.1
             · have hsub: ({B',Tx,B0,B1}: Finset ↑(Triples M))⊆ti (M:=M) w3:=by as_aux_lemma =>
                 intro T hT;rcases (show T=B'\/T=Tx\/T=B0\/T=B1 by simpa using hT) with rfl | rfl | rfl | rfl <;>
                   exact _mfr ⟨mem_attach _ _,by assumption⟩
               have:=_clc hsub;rw [_cin (by simp [hB'T,hB'0,hB'1]),
                 _cin (by simp [hT0,hT1]),card_pair h01] at this;simp [b2n,h0',h1'];exact this
             · have hsub: ({B',Tx,B0}: Finset ↑(Triples M))⊆ti (M:=M) w3:=by as_aux_lemma =>
                 intro T hT;rcases (show T=B'\/T=Tx\/T=B0 by simpa using hT) with rfl | rfl | rfl <;>
                   exact _mfr ⟨mem_attach _ _,by assumption⟩
               have:=_clc hsub;rw [_cin (by simp [hB'T,hB'0]),card_pair hT0] at this;simp [b2n,h0',h1'];exact this
             · have hsub: ({B',Tx,B1}: Finset ↑(Triples M))⊆ti (M:=M) w3:=by as_aux_lemma =>
                 intro T hT;rcases (show T=B'\/T=Tx\/T=B1 by simpa using hT) with rfl | rfl | rfl <;>
                   exact _mfr ⟨mem_attach _ _,by assumption⟩
               have:=_clc hsub;rw [_cin (by simp [hB'T,hB'1]),card_pair hT1] at this;simp [b2n,h0',h1'];exact this
             · have hsub: ({B',Tx}: Finset ↑(Triples M))⊆ti (M:=M) w3:=by as_aux_lemma =>
                 intro T hT;rcases (show T=B'\/T=Tx by simpa using hT) with rfl | rfl <;>
                   exact _mfr ⟨mem_attach _ _,by assumption⟩
               have:=_clc hsub;rw [card_pair hB'T] at this;simp [b2n,h0',h1'];exact this
           · have h01: B0≠B1:=fun h=>_h12 (congrArg Subtype.val h)
             rw [hw4' rfl,show td4=b2n (bit m0 4)+b2n (bit m1 4) from rfl,_h1.2.2.2.2.2,_h0.2.2.2.2.2]
             by_cases h0': w4∈B0.1 <;> by_cases h1': w4∈B1.1
             · have hsub: ({B',B0,B1}: Finset ↑(Triples M))⊆ti (M:=M) w4:=by as_aux_lemma =>
                 intro T hT;rcases (show T=B'\/T=B0\/T=B1 by simpa using hT) with rfl | rfl | rfl <;>
                   exact _mfr ⟨mem_attach _ _,by assumption⟩
               have:=_clc hsub;rw [_cin (by simp [hB'0,hB'1]),card_pair h01] at this;simp [b2n,h0',h1'];exact this
             · have hsub: ({B',B0}: Finset ↑(Triples M))⊆ti (M:=M) w4:=by as_aux_lemma =>
                 intro T hT;rcases (show T=B'\/T=B0 by simpa using hT) with rfl | rfl <;>
                   exact _mfr ⟨mem_attach _ _,by assumption⟩
               have:=_clc hsub;rw [card_pair hB'0] at this;simp [b2n,h0',h1'];exact this
             · have hsub: ({B',B1}: Finset ↑(Triples M))⊆ti (M:=M) w4:=by as_aux_lemma =>
                 intro T hT;rcases (show T=B'\/T=B1 by simpa using hT) with rfl | rfl <;>
                   exact _mfr ⟨mem_attach _ _,by assumption⟩
               have:=_clc hsub;rw [card_pair hB'1] at this;simp [b2n,h0',h1'];exact this
             · simp only [b2n,decide_eq_false h0',decide_eq_false h1',Bool.false_eq_true,↓reduceIte,Nat.zero_add];exact Finset.one_le_card.mpr ⟨B',hB'in⟩
         have hdb:=QuadCore.vertexBudget hM w;rw [← pd_eq_pairDegree] at hdb
         have htd_L:=td_le_largeDegree hM w;have hsp:=residual_split hA w;have huc:=used_card hc hA w
         have hus:=_h77 w
         have hp_F0: pw<=(used c A w∩F0).card:=by as_aux_lemma =>
           rw [hpw_eq];have hinj: Set.InjOn Prod.snd (pzA w : Set Entry):=fun p hp q hq heq=>by
             have hp':=Finset.mem_coe.mp hp;have hq':=Finset.mem_coe.mp hq
             by_contra hne;exact _dl ((hA.2 p (_mf hp').1 q (_mf hq').1 hne).2 heq)
               (_mf hp').2.2.1 (_mf hq').2.2.1
           rw [← card_image_of_injOn hinj]
           exact _clc fun col hcol=>by
             obtain ⟨p,hp,rfl⟩:=_mim hcol
             exact _mir ⟨mem_union_right _ (mem_pc.mpr ⟨p,(_mf hp).1,(_mf hp).2.2.1,rfl⟩),
               (_mf hp).2.1⟩
         clear * - htd_plus1 hdb htd_L hsp huc hus hp_F0 hqdw hrw; omega
       have _h27: ∀ w: V,w∈B'.1->bit (uMask w) c_idx=true:=fun w hwB'=>by
         have hb:=bit_mask3 (decide (i0∈used c A w)) (decide (i1∈used c A w)) (decide (i2∈used c A w))
         have _h136: col∈used c A w:=mem_union_left _ (mem_tc.mpr ⟨B',hwB',hB'c⟩)
         rcases hcol_or with rfl | rfl | rfl
         · rw [(h0 rfl).1,hb.2.1];exact decide_eq_true _h136
         · rw [(h1 rfl).1,hb.2.2.1];exact decide_eq_true _h136
         · rw [(h2 rfl).1,hb.2.2.2];exact decide_eq_true _h136
       have hsub_wm: sub5 S (wm c_idx excl)=true:=sub5_of_bits
         (fun h=>by
           rw [hS.2.1] at h;have hw:=of_decide_eq_true h
           rw [_h52.1];simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
           refine ⟨⟨?_,_h27 w0 hw⟩,_h115 w0 td0 0 p0 r0 hw (by simp [W]) (Nat.zero_le _) rfl hr_le.1 (fun _=>rfl) (fun h'=>(hw01 h').elim) (fun h'=>(hw02 h').elim) (fun h'=>(hw03 h').elim) (fun h'=>(hw04 h').elim)⟩
           rcases hcol_or with rfl | rfl | rfl
           · exact (_dl ((hA.1 _ hp0).2 B' hB'c) hw (by simp)).elim
           · rw [(h1 rfl).2.2.1,_h0.2.1];exact decide_eq_false (fun h1'=>hc B' B1 hB'1 ⟨w0,_mir ⟨hw,h1'⟩⟩ (hB'c.trans hB1c.symm))
           · exact (h2 rfl).2.2.1)
         (fun h=>by
           rw [hS.2.2.1] at h;have hw:=of_decide_eq_true h
           rw [_h52.2.1];simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
           refine ⟨⟨?_,_h27 w1 hw⟩,_h115 w1 td1 0 p1 r1 hw (by simp [W]) (Nat.zero_le _) rfl hr_le.2.1 (fun h'=>(hw01 h'.symm).elim) (fun _=>rfl) (fun h'=>(hw12 h').elim) (fun h'=>(hw13 h').elim) (fun h'=>(hw14 h').elim)⟩
           rcases hcol_or with rfl | rfl | rfl
           · rw [(h0 rfl).2.2.2.1,_h1.2.2.1];exact decide_eq_false (fun h0'=>hc B' B0 hB'0 ⟨w1,_mir ⟨hw,h0'⟩⟩ (hB'c.trans hB0c.symm))
           · exact (_dl ((hA.1 _ hp1).2 B' hB'c) hw (by simp)).elim
           · exact (h2 rfl).2.2.2.1)
         (fun h=>by
           rw [hS.2.2.2.1] at h;have hw:=of_decide_eq_true h
           rw [_h52.2.2.1];simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
           refine ⟨⟨?_,_h27 w2 hw⟩,_h115 w2 td2 0 p2 r2 hw (by simp [W]) (Nat.zero_le _) rfl hr_le.2.2.1 (fun h'=>(hw02 h'.symm).elim) (fun h'=>(hw12 h'.symm).elim) (fun _=>rfl) (fun h'=>(hw23 h').elim) (fun h'=>(hw24 h').elim)⟩
           rcases hcol_or with rfl | rfl | rfl
           · rw [(h0 rfl).2.2.2.2.1,_h1.2.2.2.1];exact decide_eq_false (fun h0'=>hc B' B0 hB'0 ⟨w2,_mir ⟨hw,h0'⟩⟩ (hB'c.trans hB0c.symm))
           · rw [(h1 rfl).2.2.2.2.1,_h0.2.2.2.1];exact decide_eq_false (fun h1'=>hc B' B1 hB'1 ⟨w2,_mir ⟨hw,h1'⟩⟩ (hB'c.trans hB1c.symm))
           · exact (hc B' Tx hB'T ⟨w2,_mir ⟨hw,by rw [_h6];simp⟩⟩ (hB'c.trans hTxc.symm)).elim)
         (fun h=>by
           rw [hS.2.2.2.2.1] at h;have hw:=of_decide_eq_true h
           rw [_h52.2.2.2.1];simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
           refine ⟨⟨?_,_h27 w3 hw⟩,_h115 w3 td3 0 p3 r3 hw (by simp [W]) (Nat.zero_le _) rfl hr_le.2.2.2.1 (fun h'=>(hw03 h'.symm).elim) (fun h'=>(hw13 h'.symm).elim) (fun h'=>(hw23 h'.symm).elim) (fun _=>rfl) (fun h'=>(hw34 h').elim)⟩
           rcases hcol_or with rfl | rfl | rfl
           · rw [(h0 rfl).2.2.2.2.2.1,_h1.2.2.2.2.1];exact decide_eq_false (fun h0'=>hc B' B0 hB'0 ⟨w3,_mir ⟨hw,h0'⟩⟩ (hB'c.trans hB0c.symm))
           · rw [(h1 rfl).2.2.2.2.2.1,_h0.2.2.2.2.1];exact decide_eq_false (fun h1'=>hc B' B1 hB'1 ⟨w3,_mir ⟨hw,h1'⟩⟩ (hB'c.trans hB1c.symm))
           · exact (hc B' Tx hB'T ⟨w3,_mir ⟨hw,by rw [_h6];simp⟩⟩ (hB'c.trans hTxc.symm)).elim)
         (fun h=>by
           rw [hS.2.2.2.2.2] at h;have hw:=of_decide_eq_true h
           rw [_h52.2.2.2.2];simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
           refine ⟨⟨?_,_h27 w4 hw⟩,_h115 w4 td4 0 p4 r4 hw (by simp [W]) (Nat.zero_le _) rfl hr_le.2.2.2.2 (fun h'=>(hw04 h'.symm).elim) (fun h'=>(hw14 h'.symm).elim) (fun h'=>(hw24 h'.symm).elim) (fun h'=>(hw34 h'.symm).elim) (fun _=>rfl)⟩
           rcases hcol_or with rfl | rfl | rfl
           · rw [(h0 rfl).2.2.2.2.2.2,_h1.2.2.2.2.2];exact decide_eq_false (fun h0'=>hc B' B0 hB'0 ⟨w4,_mir ⟨hw,h0'⟩⟩ (hB'c.trans hB0c.symm))
           · rw [(h1 rfl).2.2.2.2.2.2,_h0.2.2.2.2.2];exact decide_eq_false (fun h1'=>hc B' B1 hB'1 ⟨w4,_mir ⟨hw,h1'⟩⟩ (hB'c.trans hB1c.symm))
           · exact (h2 rfl).2.2.2.2.2.2)
       have hbadE7 : bit badE 7 = true := by as_aux_lemma =>
         have h12_7 : bit (mF 12) 7 = true := by decide
         dsimp only [badE]
         rw [bit_or10_eq _ _ _h4.2.1 (or10_le _ _) 7 (by decide),
             bit_or10_eq _ _ (mF_le 12) (or10_le _ _) 7 (by decide), h12_7]
         simp
       have hbt:=bt2l_ex (wm c_idx excl) badE S (Nat.lt_succ_of_le hS.1) hsub_wm (_h162 B' S hB'0 hB'1 hB'T rfl) hbadE7
       have h3: 3<=B'.1.card:=(_mf B'.2).2
       have hBt:=hB_t B' hxB'
       have hleW: (B'.1∩W).card<=B'.1.card:=_clc inter_subset_left
       exact ⟨B',hB'c,hB'ne,hxB',by clear * - hbt h3 hBt hpopS hleW; generalize pop5 S = _pS at hbt hpopS; omega⟩
     let excl0:=m0+(if bit m0 0 then 0 else 1)
     let excl1:=m1+(if bit m1 1 then 0 else 2)
     have _h133: bit excl0 0=true/\bit excl0 1=bit m0 1/\bit excl0 2=bit m0 2/\bit excl0 3=bit m0 3/\bit excl0 4=bit m0 4:=by as_aux_lemma =>
       have h0f: bit m0 0=false:=by rw [_h1.2.1];exact decide_eq_false hw0B0
       have hrec5 : ∀ n < 32, n = b2n (bit n 0) + 2 * b2n (bit n 1) + 4 * b2n (bit n 2) + 8 * b2n (bit n 3) + 16 * b2n (bit n 4) := by decide
       have hm0eq := hrec5 m0 (Nat.lt_succ_of_le _h1.1)
       have heq: excl0=b2n true+2*b2n (bit m0 1)+4*b2n (bit m0 2)+8*b2n (bit m0 3)+16*b2n (bit m0 4):=by
         dsimp only [excl0]; rw [h0f]; rw [h0f] at hm0eq; simp only [Bool.false_eq_true, ↓reduceIte, b2n] at hm0eq ⊢; clear * - hm0eq; omega
       rw [heq];exact (bit_mask5 true (bit m0 1) (bit m0 2) (bit m0 3) (bit m0 4)).2
     have _h132: bit excl1 0=bit m1 0/\bit excl1 1=true/\bit excl1 2=bit m1 2/\bit excl1 3=bit m1 3/\bit excl1 4=bit m1 4:=by as_aux_lemma =>
       have h1f: bit m1 1=false:=by rw [_h0.2.2.1];exact decide_eq_false hw1B1
       have hrec5 : ∀ n < 32, n = b2n (bit n 0) + 2 * b2n (bit n 1) + 4 * b2n (bit n 2) + 8 * b2n (bit n 3) + 16 * b2n (bit n 4) := by decide
       have hm1eq := hrec5 m1 (Nat.lt_succ_of_le _h0.1)
       have heq: excl1=b2n (bit m1 0)+2*b2n true+4*b2n (bit m1 2)+8*b2n (bit m1 3)+16*b2n (bit m1 4):=by
         dsimp only [excl1]; rw [h1f]; rw [h1f] at hm1eq; simp only [Bool.false_eq_true, ↓reduceIte, b2n] at hm1eq ⊢; clear * - hm1eq; omega
       rw [heq];exact (bit_mask5 (bit m1 0) true (bit m1 2) (bit m1 3) (bit m1 4)).2
     let t2_0:=if bit csz2 0 then B13Diff.bT2_ex (wm 0 excl0) badE else 0
     let t2_1:=if bit csz2 1 then B13Diff.bT2_ex (wm 1 excl1) badE else 0
     let t2_2:=if bit csz2 2 then B13Diff.bT2_ex (wm 2 12) badE else 0
     have _h164: ∃ (S0 S1 S2: Finset ↑(Triples M)),
         (∀ T∈S0,c T=i0/\T≠B0)/\(∀ T∈S1,c T=i1/\T≠B1)/\(∀ T∈S2,c T=i2/\T≠Tx) /\
         S0.card=b2n (bit csz2 0)/\S1.card=b2n (bit csz2 1)/\S2.card=b2n (bit csz2 2) /\
         t2_0 <= ∑ T∈S0,(T.1∩Y).card/\t2_1 <= ∑ T∈S1,(T.1∩Y).card/\t2_2 <= ∑ T∈S2,(T.1∩Y).card /\
         c2 t2_0 <= ∑ T∈S0,c2 (T.1∩Y).card/\c2 t2_1 <= ∑ T∈S1,c2 (T.1∩Y).card/\c2 t2_2 <= ∑ T∈S2,c2 (T.1∩Y).card:=by as_aux_lemma =>
       have h0_ex: ∃ S0: Finset ↑(Triples M),(∀ T∈S0,c T=i0/\T≠B0)/\S0.card=b2n (bit csz2 0) /\
           t2_0 <= ∑ T∈S0,(T.1∩Y).card/\c2 t2_0 <= ∑ T∈S0,c2 (T.1∩Y).card:=by as_aux_lemma =>
         by_cases h: bit csz2 0=true
         · have hc2: 2<=csz c i0:=of_decide_eq_true (_h7.2.1▸h)
           obtain ⟨B',hB'c,hB'ne,_,hle⟩:=_h49 0 i0 B0 excl0 (by decide) hB0c hc2
             (fun _=>⟨rfl,rfl,_h133⟩) (fun heq=>(hi01 heq).elim) (fun heq=>(hi02 heq).elim) (Or.inl rfl)
           refine ⟨{B'},fun T hT=>by rcases mem_singleton.mp hT with rfl;exact ⟨hB'c,hB'ne⟩,
             by simp [b2n,h],by simp [t2_0,h];exact hle,by simp [t2_0,h];exact hc2_mono hle⟩
         · have hf: bit csz2 0=false:=Bool.eq_false_iff.mpr h
           exact ⟨∅,fun _ h'=>by simp at h',by simp [b2n,hf],by simp [t2_0,hf],by simp [t2_0,hf,c2]⟩
       have h1_ex: ∃ S1: Finset ↑(Triples M),(∀ T∈S1,c T=i1/\T≠B1)/\S1.card=b2n (bit csz2 1) /\
           t2_1 <= ∑ T∈S1,(T.1∩Y).card/\c2 t2_1 <= ∑ T∈S1,c2 (T.1∩Y).card:=by as_aux_lemma =>
         by_cases h: bit csz2 1=true
         · have hc2: 2<=csz c i1:=of_decide_eq_true (_h7.2.2.1▸h)
           obtain ⟨B',hB'c,hB'ne,_,hle⟩:=_h49 1 i1 B1 excl1 (by decide) hB1c hc2
             (fun heq=>(hi01 heq.symm).elim) (fun _=>⟨rfl,rfl,_h132⟩) (fun heq=>(hi12 heq).elim) (Or.inr (Or.inl rfl))
           refine ⟨{B'},fun T hT=>by rcases mem_singleton.mp hT with rfl;exact ⟨hB'c,hB'ne⟩,
             by simp [b2n,h],by simp [t2_1,h];exact hle,by simp [t2_1,h];exact hc2_mono hle⟩
         · have hf: bit csz2 1=false:=Bool.eq_false_iff.mpr h
           exact ⟨∅,fun _ h'=>by simp at h',by simp [b2n,hf],by simp [t2_1,hf],by simp [t2_1,hf,c2]⟩
       have h2_ex: ∃ S2: Finset ↑(Triples M),(∀ T∈S2,c T=i2/\T≠Tx)/\S2.card=b2n (bit csz2 2) /\
           t2_2 <= ∑ T∈S2,(T.1∩Y).card/\c2 t2_2 <= ∑ T∈S2,c2 (T.1∩Y).card:=by as_aux_lemma =>
         by_cases h: bit csz2 2=true
         · have hc2: 2<=csz c i2:=of_decide_eq_true (_h7.2.2.2▸h)
           have h12: bit 12 0=false/\bit 12 1=false/\bit 12 2=true/\bit 12 3=true/\bit 12 4=false:=by decide
           obtain ⟨B',hB'c,hB'ne,_,hle⟩:=_h49 2 i2 Tx 12 (by decide) hTxc hc2
             (fun heq=>(hi02 heq.symm).elim) (fun heq=>(hi12 heq.symm).elim) (fun _=>⟨rfl,rfl,h12⟩) (Or.inr (Or.inr rfl))
           refine ⟨{B'},fun T hT=>by rcases mem_singleton.mp hT with rfl;exact ⟨hB'c,hB'ne⟩,
             by simp [b2n,h],by simp [t2_2,h];exact hle,by simp [t2_2,h];exact hc2_mono hle⟩
         · have hf: bit csz2 2=false:=Bool.eq_false_iff.mpr h
           exact ⟨∅,fun _ h'=>by simp at h',by simp [b2n,hf],by simp [t2_2,hf],by simp [t2_2,hf,c2]⟩
       obtain ⟨S0,h0a,h0b,h0c,h0d⟩:=h0_ex
       obtain ⟨S1,h1a,h1b,h1c,h1d⟩:=h1_ex
       obtain ⟨S2,h2a,h2b,h2c,h2d⟩:=h2_ex
       exact ⟨S0,S1,S2,h0a,h1a,h2a,h0b,h1b,h2b,h0c,h1c,h2c,h0d,h1d,h2d⟩
     obtain ⟨S0,S1,S2,hS0c,hS1c,hS2c,hS0n,hS1n,hS2n,hS0y,hS1y,hS2y,hS0c2,hS1c2,hS2c2⟩:=_h164
     let exT:=pop3 csz2
     let maxT2:=min 13 ((126 - sp) / 6)
     let maxR2:=min (maxT2 - 3 - exT) (min ((24 - P+(mt0+mt1+mt2+mt3+mt4)) / 3) 12)
     have hTriples_ge: RF0.card+3+exT<=(Triples M).card:=by as_aux_lemma =>
       have hsum_all: ∑ i: I,csz c i=(Triples M).card:=by as_aux_lemma =>
         unfold csz cblk
         have h1:=sum_group_colors (Triples M).attach (univ: Finset I) c (fun _=>1)
         simp only [sum_const,smul_eq_mul,mul_one,mem_univ,filter_true,card_attach] at h1;exact h1
       have _h70: ∑ i: I,csz c i=(∑ f∈F0,csz c f)+(∑ i∈U0,csz c i):=by as_aux_lemma =>
         rw [← sum_union disjoint_sdiff_self_left,sdiff_union_of_subset (subset_univ _)]
       have hU0_ge: 3+exT <= ∑ i∈U0,csz c i:=by as_aux_lemma =>
         simp only [U0,sum_insert (show i0∉({i1,i2}: Finset I) by simp [hi01,hi02]),sum_pair hi12,exT,pop3]
         rw [_h7.2.1, _h7.2.2.1, _h7.2.2.2]
         have h0':=hpos i0;have h1':=hpos i1;have h2':=hpos i2; clear * - h0' h1' h2'
         by_cases c0: 2<=csz c i0 <;> by_cases c1: 2<=csz c i1 <;> by_cases c2: 2<=csz c i2 <;>
           simp only [b2n,c0,c1,c2,decide_true,decide_false,Bool.false_eq_true,↓reduceIte] <;> omega
       rw [_h90]; clear * - hsum_all _h70 hU0_ge; generalize exT = _ex at hU0_ge ⊢; omega
     have hT_le_maxT2: (Triples M).card<=maxT2:=by as_aux_lemma =>
       have hbud: 2*(large L).card+3*(L.filter fun b=>b.card=4).card<=30:=by convert QuadFrame.budget hL
       have h1:=sum_pd_add_6m_6q_le_132 hL hM
       have h2:=triples_card_le_large hM
       obtain ⟨Q,hQL,hQ4⟩:=QuadFrame.hasQuad hL
       have hq: 1<=(L.filter fun b=>b.card=4).card:=Finset.one_le_card.mpr ⟨Q,_mfr ⟨hQL,hQ4⟩⟩
       dsimp only [maxT2]; exact le_min (by clear * - hbud h2 hq; unfold large at hbud h2; omega) (by clear * - h1 h2 hq _h37; generalize sp = _sp at _h37 ⊢; omega)
     have hF0_Y_e0: ∑ y∈Y,(RF0.filter fun T=>y∈T.1).card=24 - P:=by as_aux_lemma =>
       have h1: ∀ y∈Y,(RF0.filter fun T=>y∈T.1).card+(AF0Y.filter fun p=>y∈p.1).card=4:=by as_aux_lemma =>
         intro y hyY
         let cT:=(RF0.filter fun T=>y∈T.1).image c
         let cA:=(AF0Y.filter fun p=>y∈p.1).image Prod.snd
         have hcT: cT.card=(RF0.filter fun T=>y∈T.1).card:=card_image_of_injOn fun T hT U hU heq=>by
           by_contra hne;exact hc T U hne ⟨y,_mir ⟨(_mf hT).2,(_mf hU).2⟩⟩ heq
         have hcA: cA.card=(AF0Y.filter fun p=>y∈p.1).card:=card_image_of_injOn fun p hp q hq heq=>by
           by_contra hne;exact _dl ((hA.2 p (_mf (_mf hp).1).1 q (_mf (_mf hq).1).1 hne).2 heq)
             (_mf hp).2 (_mf hq).2
         have hdisj: Disjoint cT cA:=by as_aux_lemma =>
           rw [disjoint_left];intro col h1 h2
           obtain ⟨T,hT,rfl⟩:=_mim h1;obtain ⟨p,hp,hpc⟩:=_mim h2
           exact _dl ((hA.1 p (_mf (_mf hp).1).1).2 T hpc.symm)
             (_mf hT).2 (_mf hp).2
         have heq: cT∪cA=F0:=by as_aux_lemma =>
           ext col;constructor
           · intro hcol;rcases _mu hcol with h1 | h2
             · obtain ⟨T,hT,rfl⟩:=_mim h1;exact (_mf (_mf hT).1).2
             · obtain ⟨p,hp,rfl⟩:=_mim h2;exact (_mf (_mf hp).1).2.1
           · intro hf
             rcases _mu (_h30 y hyY col hf) with ht | hp
             · obtain ⟨T,hyT,hTc⟩:=mem_tc.mp ht
               exact mem_union_left _ (mem_image.mpr ⟨T,_mfr ⟨_mfr ⟨mem_attach _ _,hTc▸hf⟩,hyT⟩,hTc⟩)
             · obtain ⟨p,hpA,hyp,hpc⟩:=mem_pc.mp hp
               obtain ⟨z,hzy,hpz⟩:=ends (pair2 (hA.1 p hpA).1) hyp
               have hzY: z∉Y:=fun hzY=>hnoAY col hf y hyY z hzY (by have: (({y,z}: B),col)=p:=Prod.ext hpz.symm hpc.symm;exact this▸hpA)
               have hc1: (p.1∩Y).card=1:=by as_aux_lemma =>
                 have: p.1∩Y={y}:=by as_aux_lemma =>
                   ext u;simp only [mem_inter,mem_singleton,hpz,mem_insert];constructor
                   · rintro ⟨rfl | rfl,huY⟩;rfl;exact (hzY huY).elim
                   · rintro rfl;exact ⟨Or.inl rfl,hyY⟩
                 rw [this,card_singleton]
               exact mem_union_right _ (mem_image.mpr ⟨p,_mfr ⟨_mfr ⟨hpA,hpc▸hf,hc1⟩,hyp⟩,hpc⟩)
         have:=congrArg Finset.card heq;rw [_cud hdisj,hcT,hcA,hF0_4] at this;exact this
       have hsum4: (∑ y∈Y,(RF0.filter fun T=>y∈T.1).card)+(∑ y∈Y,(AF0Y.filter fun p=>y∈p.1).card)=24:=by as_aux_lemma =>
         rw [← sum_add_distrib,sum_congr rfl h1,sum_const,smul_eq_mul,hY6]
       have hsumA: ∑ y∈Y,(AF0Y.filter fun p=>y∈p.1).card=P:=by as_aux_lemma =>
         calc ∑ y∈Y,(AF0Y.filter fun p=>y∈p.1).card
             = ∑ y∈Y,∑ p∈AF0Y,if y∈p.1 then 1 else 0:=sum_congr rfl fun y _=>b13_filter_card_eq_sum _ _
           _ = ∑ p∈AF0Y,∑ y∈Y,if y∈p.1 then 1 else 0:=sum_comm
           _ = ∑ p∈AF0Y,(p.1∩Y).card:=sum_congr rfl fun p _=>(b13_inter_card_eq_sum _ _).symm
           _=P:=by rw [sum_congr rfl fun p hp=>(_mf hp).2.2,sum_const,smul_eq_mul,mul_one,_h24]
       clear * - hsum4 hsumA; generalize P = _P at hsumA ⊢; omega
     have _h109: RF0.card<=maxR2:=by
       have hW_tdF: ∑ w∈W,(RF0.filter fun T=>w∈T.1).card =
           (RF0.filter fun T=>w0∈T.1).card+(RF0.filter fun T=>w1∈T.1).card +
           (RF0.filter fun T=>w2∈T.1).card+(RF0.filter fun T=>w3∈T.1).card +
           (RF0.filter fun T=>w4∈T.1).card:=by as_aux_lemma =>
         simp only [W,sum_insert (show w0∉({w1,w2,w3,w4}: B) by simp [hw01,hw02,hw03,hw04]),
           sum_insert (show w1∉({w2,w3,w4}: B) by simp [hw12,hw13,hw14]),
           sum_insert (show w2∉({w3,w4}: B) by simp [hw23,hw24]),
           sum_insert (show w3∉({w4}: B) by simp [hw34]),sum_singleton];ac_rfl
       exact rf0_e0_le hTriples_ge hT_le_maxT2 (Nat.min_le_left _ _) hF0_Y_e0 htdF_sum hW_tdF hmt0 hmt1 hmt2 hmt3 hmt4
     let mc2 :=
       !bit csz2 2 ||
       (!bit csz2 0&&pop5 m0+t0 - pop5 (and5 m0 blkW)<=2) ||
       (!bit csz2 1&&pop5 m1+t1 - pop5 (and5 m1 blkW)<=2)
     have hmc2_ok: mc2=true->∀ f∈F0,csz c f<=2:=by as_aux_lemma =>
       intro hmc2 f hfF0
       have _h39: ∀ w∈W,
           (w=w0->bit blkW 0=true->∀ T∈cblk c f,w0∉T.1) /\
           (w=w1->bit blkW 1=true->∀ T∈cblk c f,w1∉T.1) /\
           (w=w2->bit blkW 2=true->∀ T∈cblk c f,w2∉T.1) /\
           (w=w3->bit blkW 3=true->∀ T∈cblk c f,w3∉T.1) /\
           (w=w4->bit blkW 4=true->∀ T∈cblk c f,w4∉T.1):=by as_aux_lemma =>
         intro w _
         have hzero: ∀ (v: V) (mtv: Nat),(RF0.filter fun T=>v∈T.1).card<=mtv->mtv=0 ->
             ∀ T∈cblk c f,v∉T.1:=fun v mtv hle h0 T hT hvT=>by
           have hpos': 0<(RF0.filter fun T=>v∈T.1).card:=card_pos.mpr ⟨T,_mfr ⟨_mfr ⟨mem_attach _ _,(_mf hT).2▸hfF0⟩,hvT⟩⟩
           clear * - hpos' hle h0; omega
         refine ⟨fun _ h=>hzero w0 mt0 hmt0 (by rw [_h40.1,beq_iff_eq] at h;exact h),
                 fun _ h=>hzero w1 mt1 hmt1 (by rw [_h40.2.1,beq_iff_eq] at h;exact h),
                 fun _ h=>hzero w2 mt2 hmt2 (by rw [_h40.2.2.1,beq_iff_eq] at h;exact h),
                 fun _ h=>hzero w3 mt3 hmt3 (by rw [_h40.2.2.2.1,beq_iff_eq] at h;exact h),
                 fun _ h=>hzero w4 mt4 hmt4 (by rw [_h40.2.2.2.2,beq_iff_eq] at h;exact h)⟩
       have _h125: ∀ (Bj: ↑(Triples M)) (mj: Nat),
           x∉Bj.1->mj<=31 ->
           bit mj 0=decide (w0∈Bj.1)->bit mj 1=decide (w1∈Bj.1)->bit mj 2=decide (w2∈Bj.1) ->
           bit mj 3=decide (w3∈Bj.1)->bit mj 4=decide (w4∈Bj.1) ->
           (Bj.1.filter fun v=>∃ T∈cblk c f,v∈T.1).card <=
             pop5 mj+(Bj.1∩Y).card - pop5 (and5 mj blkW):=by as_aux_lemma =>
         intro Bj mj hxB hmj hb0 hb1 hb2 hb3 hb4
         let Hit:=Bj.1.filter fun v=>∃ T∈cblk c f,v∈T.1
         let Blk:=W.filter fun v=>v∈Bj.1 /\
           ((v=w0/\bit blkW 0=true)\/(v=w1/\bit blkW 1=true)\/(v=w2/\bit blkW 2=true) \/
            (v=w3/\bit blkW 3=true)\/(v=w4/\bit blkW 4=true))
         have hdisj: Disjoint Hit Blk:=by as_aux_lemma =>
           rw [disjoint_left];intro v h1 h2
           obtain ⟨_,T,hT,hvT⟩:=_mf h1
           obtain ⟨hwW,_,hor⟩:=_mf h2
           rcases hor with ⟨he,hb⟩ | ⟨he,hb⟩ | ⟨he,hb⟩ | ⟨he,hb⟩ | ⟨he,hb⟩
           · exact (_h39 v hwW).1 he hb T hT (he▸hvT)
           · exact (_h39 v hwW).2.1 he hb T hT (he▸hvT)
           · exact (_h39 v hwW).2.2.1 he hb T hT (he▸hvT)
           · exact (_h39 v hwW).2.2.2.1 he hb T hT (he▸hvT)
           · exact (_h39 v hwW).2.2.2.2 he hb T hT (he▸hvT)
         have hsub: Hit∪Blk⊆Bj.1:=union_subset (filter_subset _ _) (fun v hv=>(_mf hv).2.1)
         have _h203: Blk.card=pop5 (and5 mj blkW):=by as_aux_lemma =>
           rw [pop5_and5,hb0,hb1,hb2,hb3,hb4]
           have h1: Blk.card = ∑ v∈W,if v∈Blk then 1 else 0:=by as_aux_lemma =>
             rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (filter_subset _ _),card_eq_sum_ones]
           rw [h1]
           simp only [W,Blk,mem_filter,mem_insert,mem_singleton,sum_insert (show w0∉({w1,w2,w3,w4}: B) by simp [hw01,hw02,hw03,hw04]),
             sum_insert (show w1∉({w2,w3,w4}: B) by simp [hw12,hw13,hw14]),
             sum_insert (show w2∉({w3,w4}: B) by simp [hw23,hw24]),
             sum_insert (show w3∉({w4}: B) by simp [hw34]),sum_singleton,
             hw01,hw02,hw03,hw04,hw12,hw13,hw14,hw23,hw24,hw34,
             hw01.symm,hw02.symm,hw03.symm,hw04.symm,hw12.symm,hw13.symm,hw14.symm,hw23.symm,hw24.symm,hw34.symm]
           have h0': (if (True/\w0∈Bj.1/\(True/\bit blkW 0=true\/False\/False\/False\/False)) then 1 else 0)=b2n (decide (w0∈Bj.1)&&bit blkW 0):=by as_aux_lemma =>
             by_cases h: w0∈Bj.1 <;> cases b: bit blkW 0 <;> simp [b2n,h]
           have h1': (if ((False\/True)/\w1∈Bj.1/\(False\/True/\bit blkW 1=true\/False\/False\/False)) then 1 else 0)=b2n (decide (w1∈Bj.1)&&bit blkW 1):=by as_aux_lemma =>
             by_cases h: w1∈Bj.1 <;> cases b: bit blkW 1 <;> simp [b2n,h]
           have h2': (if ((False\/False\/True)/\w2∈Bj.1/\(False\/False\/True/\bit blkW 2=true\/False\/False)) then 1 else 0)=b2n (decide (w2∈Bj.1)&&bit blkW 2):=by as_aux_lemma =>
             by_cases h: w2∈Bj.1 <;> cases b: bit blkW 2 <;> simp [b2n,h]
           have h3': (if ((False\/False\/False\/True)/\w3∈Bj.1/\(False\/False\/False\/True/\bit blkW 3=true\/False)) then 1 else 0)=b2n (decide (w3∈Bj.1)&&bit blkW 3):=by as_aux_lemma =>
             by_cases h: w3∈Bj.1 <;> cases b: bit blkW 3 <;> simp [b2n,h]
           have h4': (if ((False\/False\/False\/False\/True)/\w4∈Bj.1/\(False\/False\/False\/False\/True/\bit blkW 4=true)) then 1 else 0)=b2n (decide (w4∈Bj.1)&&bit blkW 4):=by as_aux_lemma =>
             by_cases h: w4∈Bj.1 <;> cases b: bit blkW 4 <;> simp [b2n,h]
           simp only [true_or,or_true,false_or,or_false,true_and,false_and] at h0' h1' h2' h3' h4' ⊢
           clear * - h0' h1' h2' h3' h4'; rw [h0', h1', h2', h3', h4']; ring
         have hBj_card: Bj.1.card=pop5 mj+(Bj.1∩Y).card:=by as_aux_lemma =>
           have:=hB_t Bj hxB;have hpm: pop5 mj=(Bj.1∩W).card:=by as_aux_lemma =>
             rw [pop5,hb0,hb1,hb2,hb3,hb4,_h63 Bj.1]
           have hle: (Bj.1∩W).card<=Bj.1.card:=_clc inter_subset_left
           clear * - this hpm hle; omega
         have hcard:=_clc hsub;rw [_cud hdisj,_h203,hBj_card] at hcard; change Hit.card<=_; clear * - hcard; omega
       simp only [mc2,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hmc2
       rcases hmc2 with (hc2 | ⟨hc0,hle2⟩) | ⟨hc1,hle2⟩
       · have hc2_1: csz c i2=1:=by as_aux_lemma =>
           have h0':=hpos i2;have hno: ¬ 2<=csz c i2:=of_decide_eq_false (_h7.2.2.2▸hc2); clear * - h0' hno; omega
         refine bal_mc2_of_hit_le2 hc hbal hc2_1 hTxc fun S hS=>?_
         rw [hS]
         have _h159: x∉Tx.1.filter (fun v=>∃ T∈cblk c f,v∈T.1):=fun h=>by
           obtain ⟨_,T,hT,hxT⟩:=_mf h
           exact (_ms hfF0).2 (_h16▸mem_union_left _ (mem_tc.mpr ⟨T,hxT,(_mf hT).2⟩))
         have hsub2: Tx.1.filter (fun v=>∃ T∈cblk c f,v∈T.1)⊆Tx.1.erase x:=fun v hv =>
           mem_erase.mpr ⟨fun h=>_h159 (h▸hv),(_mf hv).1⟩
         have hTx3: Tx.1.card=3:=by rw [_h6];simp [hw2x.symm,hw3x.symm,hw23]
         have hle:=_clc hsub2
         rw [card_erase_of_mem (by rw [_h6];simp),hTx3] at hle
         exact hle
       · have hc0_1: csz c i0=1:=by as_aux_lemma =>
           have h0':=hpos i0;have hno: ¬ 2<=csz c i0:=of_decide_eq_false (_h7.2.1▸hc0); clear * - h0' hno; omega
         refine bal_mc2_of_hit_le2 hc hbal hc0_1 hB0c fun S hS=>?_
         rw [hS];exact (_h125 B0 m0 hxB0 _h1.1 _h1.2.1 _h1.2.2.1 _h1.2.2.2.1 _h1.2.2.2.2.1 _h1.2.2.2.2.2).trans hle2
       · have hc1_1: csz c i1=1:=by
           have h0':=hpos i1;have hno: ¬ 2<=csz c i1:=of_decide_eq_false (_h7.2.2.1▸hc1); clear * - h0' hno; omega
         refine bal_mc2_of_hit_le2 hc hbal hc1_1 hB1c fun S hS=>?_
         rw [hS];exact (_h125 B1 m1 hxB1 _h0.1 _h0.2.1 _h0.2.2.1 _h0.2.2.2.1 _h0.2.2.2.2.1 _h0.2.2.2.2.2).trans hle2
     let AYU_all: Assign:=A.filter fun p=>p.2∈U0/\(p.1∩Y).card=2
     have _h140: P<=16:=by as_aux_lemma =>
       have hpf4: ∀ f∈F0,(A.filter fun p=>p.2=f/\(p.1∩Y).card=1).card<=4:=fun f hf=>by
         have hq0: (A.filter fun p=>p.2=f/\(p.1∩Y).card=2).card=0:=by as_aux_lemma =>
           rw [card_eq_zero,filter_eq_empty_iff];intro p hp ⟨hpf,hc2⟩
           have hp2:=pair2 (hA.1 p hp).1
           have hpY: p.1⊆Y:=eq_of_subset_of_card_le inter_subset_left (by rw [hp2,hc2])▸inter_subset_right
           obtain ⟨u,v,_,hpuv⟩:=card_eq_two.mp hp2
           exact hnoAY f hf u (hpY (hpuv▸by simp)) v (hpY (hpuv▸by simp)) (by have: (({u,v}: B),f)=p:=Prod.ext hpuv.symm hpf.symm;exact this▸hp)
         have hkf3: csz c f<=3:=by as_aux_lemma =>
           have _h31: (cblk c f: Set ↑(Triples M)).PairwiseDisjoint (fun T=>T.1):=by as_aux_lemma =>
             intro T hT U hU hTU;by_contra hnd;rw [Finset.not_disjoint_iff] at hnd;obtain ⟨v,hvT,hvU⟩:=hnd
             exact hc T U hTU ⟨v,_mir ⟨hvT,hvU⟩⟩ ((_mf hT).2.trans (_mf hU).2.symm)
           have h3k: 3*csz c f<=((cblk c f).biUnion fun T=>T.1).card:=by as_aux_lemma =>
             rw [card_biUnion _h31];calc 3*csz c f = ∑ _T∈cblk c f,3:=by rw [sum_const,smul_eq_mul,mul_comm];rfl
               _ <= ∑ T∈cblk c f,T.1.card:=sum_le_sum fun T _=>(_mf T.2).2
           have hxnot: x∉(cblk c f).biUnion fun T=>T.1:=fun hx=>by
             obtain ⟨T,hT,hxT⟩:=mem_biUnion.mp hx;exact (_ms hf).2 (_h16▸mem_union_left _ (mem_tc.mpr ⟨T,hxT,(_mf hT).2⟩))
           have hle11: ((cblk c f).biUnion fun T=>T.1).card<=11:=by as_aux_lemma =>
             have:=_clc (fun v hv=>mem_erase.mpr ⟨fun h=>hxnot (h▸hv),mem_univ v⟩ :
               ((cblk c f).biUnion fun T=>T.1)⊆(univ: Finset V).erase x)
             rw [card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] at this;exact this
           clear * - h3k hle11; omega
         have hc':=cclg hL hM hc hA hY6 _h5 hxY hpart
           (by rw [_h16];exact (_ms hf).2) (hpos f) hkf3 (by decide) (fun y hy=>_h30 y hy f hf) (by clear * - hq0; omega)
         clear * - hc' hq0; omega
       have h1:=hpf4 f1 (hmemF f1 (by simp));have h2:=hpf4 f2 (hmemF f2 (by simp))
       have h3:=hpf4 f3 (hmemF f3 (by simp));have h4:=hpf4 f4 (hmemF f4 (by simp))
       clear * - h1 h2 h3 h4 _h129; omega
     let dpv:=if mc2 then tbl4_2 P (min maxR2 8) else tbl4_3 P maxR2
     have hpair_Y_e0: c2 t0+c2 t1+(c2 t2_0+c2 t2_1+c2 t2_2)+dpv+AYU_all.card<=15:=by as_aux_lemma =>
       have hq0_f: ∀ f∈F0,(A.filter fun p=>p.2=f/\(p.1∩Y).card=2).card=0:=fun f hf=>by
         rw [card_eq_zero,filter_eq_empty_iff];intro p hp ⟨hpf,hc2⟩
         have hp2:=pair2 (hA.1 p hp).1
         have hpY: p.1⊆Y:=eq_of_subset_of_card_le inter_subset_left (by rw [hp2,hc2])▸inter_subset_right
         obtain ⟨u,v,_,hpuv⟩:=card_eq_two.mp hp2
         exact hnoAY f hf u (hpY (hpuv▸by simp)) v (hpY (hpuv▸by simp)) (by have: (({u,v}: B),f)=p:=Prod.ext hpuv.symm hpf.symm;exact this▸hp)
       have hkf3_f: ∀ f∈F0,csz c f<=3:=fun f hf=>by
         have _h31: (cblk c f: Set ↑(Triples M)).PairwiseDisjoint (fun T=>T.1):=by as_aux_lemma =>
           intro T hT U hU hTU;by_contra hnd;rw [Finset.not_disjoint_iff] at hnd;obtain ⟨v,hvT,hvU⟩:=hnd
           exact hc T U hTU ⟨v,_mir ⟨hvT,hvU⟩⟩ ((_mf hT).2.trans (_mf hU).2.symm)
         have h3k: 3*csz c f<=((cblk c f).biUnion fun T=>T.1).card:=by as_aux_lemma =>
           rw [card_biUnion _h31];calc 3*csz c f = ∑ _T∈cblk c f,3:=by rw [sum_const,smul_eq_mul,mul_comm];rfl
             _ <= ∑ T∈cblk c f,T.1.card:=sum_le_sum fun T _=>(_mf T.2).2
         have hxnot: x∉(cblk c f).biUnion fun T=>T.1:=fun hx=>by
           obtain ⟨T,hT,hxT⟩:=mem_biUnion.mp hx;exact (_ms hf).2 (_h16▸mem_union_left _ (mem_tc.mpr ⟨T,hxT,(_mf hT).2⟩))
         have hle11: ((cblk c f).biUnion fun T=>T.1).card<=11:=by as_aux_lemma =>
           have:=_clc (fun v hv=>mem_erase.mpr ⟨fun h=>hxnot (h▸hv),mem_univ v⟩ :
             ((cblk c f).biUnion fun T=>T.1)⊆(univ: Finset V).erase x)
           rw [card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] at this;exact this
         clear * - h3k hle11; omega
       have hdpv_le: dpv<=(∑ T∈cblk c f1,c2 (T.1∩Y).card)+(∑ T∈cblk c f2,c2 (T.1∩Y).card) +
           (∑ T∈cblk c f3,c2 (T.1∩Y).card)+(∑ T∈cblk c f4,c2 (T.1∩Y).card):=by as_aux_lemma =>
         by_cases hm: mc2=true
         · simp only [dpv,hm,↓reduceIte]
           have hcc:=fun f (hf: f∈F0)=>cclg hL hM hc hA hY6 _h5 hxY hpart
             (by rw [_h16];exact (_ms hf).2) (hpos f) (hmc2_ok hm f hf) (by decide)
             (fun y hy=>_h30 y hy f hf) (by rw [hq0_f f hf]; decide)
           have hc1:=hcc f1 (hmemF f1 (by simp));have hc2:=hcc f2 (hmemF f2 (by simp))
           have hc3:=hcc f3 (hmemF f3 (by simp));have hc4:=hcc f4 (hmemF f4 (by simp))
           rw [hq0_f f1 (hmemF f1 (by simp))] at hc1;rw [hq0_f f2 (hmemF f2 (by simp))] at hc2
           rw [hq0_f f3 (hmemF f3 (by simp))] at hc3;rw [hq0_f f4 (hmemF f4 (by simp))] at hc4
           have hf1_2 := hmc2_ok hm f1 (hmemF f1 (by simp))
           have hf2_2 := hmc2_ok hm f2 (hmemF f2 (by simp))
           have hf3_2 := hmc2_ok hm f3 (hmemF f3 (by simp))
           have hf4_2 := hmc2_ok hm f4 (hmemF f4 (by simp))
           have hp1_1 := hpos f1; have hp2_1 := hpos f2; have hp3_1 := hpos f3; have hp4_1 := hpos f4
           have hPv: p0+p1+p2+p3+p4=P:=rfl
           clear * - hPv hDp hc1 hc2 hc3 hc4 hf1_2 hf2_2 hf3_2 hf4_2 hp1_1 hp2_1 hp3_1 hp4_1 _h129 _h140 hR_sum_F _h109
           generalize maxR2 = _mr at _h109 ⊢; generalize P = _P at hPv _h129 _h140 ⊢
           have htbl:=te0s (mc:=2) (d0:=dp2_0) (d1:=dp2_1) (d2:=dp2_2) (d3:=dp2_3) (d4:=dp2_4) (tbl:=tbl4_2)
             (by decide) hDp.2.2.2.2.2.1 hDp.2.2.2.2.2.2.1 hDp.2.2.2.2.2.2.2.1 hDp.2.2.2.2.2.2.2.2.1 hDp.2.2.2.2.2.2.2.2.2.1 (Rmax:=min _mr 8)
             hc1.1 hc2.1 hc3.1 hc4.1 ⟨hc1.2.2.1,hc1.2.2.2.1⟩ ⟨hc2.2.2.1,hc2.2.2.2.1⟩ ⟨hc3.2.2.1,hc3.2.2.2.1⟩ ⟨hc4.2.2.1,hc4.2.2.2.1⟩
             (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
             (by omega) (by omega) (by omega)
           rw [_h129,hPv] at htbl;omega
         · simp only [dpv,hm,Bool.false_eq_true,↓reduceIte]
           have hcc:=fun f (hf: f∈F0)=>cclg hL hM hc hA hY6 _h5 hxY hpart
             (by rw [_h16];exact (_ms hf).2) (hpos f) (hkf3_f f hf) (by decide)
             (fun y hy=>_h30 y hy f hf) (by rw [hq0_f f hf]; decide)
           have hc1:=hcc f1 (hmemF f1 (by simp));have hc2:=hcc f2 (hmemF f2 (by simp))
           have hc3:=hcc f3 (hmemF f3 (by simp));have hc4:=hcc f4 (hmemF f4 (by simp))
           rw [hq0_f f1 (hmemF f1 (by simp))] at hc1;rw [hq0_f f2 (hmemF f2 (by simp))] at hc2
           rw [hq0_f f3 (hmemF f3 (by simp))] at hc3;rw [hq0_f f4 (hmemF f4 (by simp))] at hc4
           have hf1_3 := hkf3_f f1 (hmemF f1 (by simp))
           have hf2_3 := hkf3_f f2 (hmemF f2 (by simp))
           have hf3_3 := hkf3_f f3 (hmemF f3 (by simp))
           have hf4_3 := hkf3_f f4 (hmemF f4 (by simp))
           have hp1_1 := hpos f1; have hp2_1 := hpos f2; have hp3_1 := hpos f3; have hp4_1 := hpos f4
           have hmax12 : maxR2 <= 12 := (Nat.min_le_right _ _).trans (Nat.min_le_right _ _)
           have hPv: p0+p1+p2+p3+p4=P:=rfl
           clear * - hPv hDp hc1 hc2 hc3 hc4 hf1_3 hf2_3 hf3_3 hf4_3 hp1_1 hp2_1 hp3_1 hp4_1 _h129 _h140 hR_sum_F _h109 hmax12
           generalize maxR2 = _mr at _h109 hmax12 ⊢; generalize P = _P at hPv _h129 _h140 ⊢
           have htbl:=te0s (mc:=3) (d0:=dp3_0) (d1:=dp3_1) (d2:=dp3_2) (d3:=dp3_3) (d4:=dp3_4) (tbl:=tbl4_3)
             (by decide) hDp.1 hDp.2.1 hDp.2.2.1 hDp.2.2.2.1 hDp.2.2.2.2.1 (Rmax:=_mr)
             hc1.1 hc2.1 hc3.1 hc4.1 ⟨hc1.2.2.1,hc1.2.2.2.1⟩ ⟨hc2.2.2.1,hc2.2.2.2.1⟩ ⟨hc3.2.2.1,hc3.2.2.2.1⟩ ⟨hc4.2.2.1,hc4.2.2.2.1⟩
             (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
             (by omega) (by omega) (by omega)
           rw [_h129,hPv] at htbl;omega
       let Tset: Finset ↑(Triples M):=insert B0 (insert B1 (S0∪S1∪S2∪RF0))
       let Hall: Finset B:=(Tset.image Subtype.val)∪(AYU_all.image Prod.fst)
       have hlinH: Linear Hall:=fun a ha b hb hab=>by
         have hmemL: ∀ s∈Hall,s∈L:=fun s hs=>by
           rcases _mu hs with h1 | h2
           · obtain ⟨T,_,rfl⟩:=_mim h1;exact QuadCore.subset hM (_mf T.2).1
           · obtain ⟨p,hp,rfl⟩:=_mim h2;exact QuadCore.subset hM (_mf (hA.1 p (_mf hp).1).1).1
         exact QuadFrame.linear hL a (hmemL a ha) b (hmemL b hb) hab
       have _h107: Disjoint (Tset.image Subtype.val) (AYU_all.image Prod.fst):=by as_aux_lemma =>
         rw [disjoint_left];intro s h1 h2
         obtain ⟨T,_,rfl⟩:=_mim h1;obtain ⟨p,hp,hp_eq⟩:=_mim h2
         have h3: 3<=T.1.card:=(_mf T.2).2
         have h2': p.1.card=2:=pair2 (hA.1 p (_mf hp).1).1
         rw [hp_eq] at h2'; clear * - h3 h2'; omega
       have _h79:=sum_choose_two_inter_le hlinH Y
       rw [hY6,show (6: Nat).choose 2=15 by decide,sum_union _h107,
           sum_image (fun _ _ _ _ h=>Subtype.ext h),
           sum_image (fun p hp q hq h=>by by_contra hne;exact (hA.2 p (_mf hp).1 q (_mf hq).1 hne).1 h)] at _h79
       have hAYU_sum: ∑ p∈AYU_all,(p.1∩Y).card.choose 2=AYU_all.card:=by as_aux_lemma =>
         rw [sum_congr rfl fun p hp=>show (p.1∩Y).card.choose 2=1 by rw [(_mf hp).2.2,Nat.choose_self],sum_const,smul_eq_mul,mul_one]
       rw [hAYU_sum] at _h79
       have hdisj_01: Disjoint S0 S1:=by rw [disjoint_left];intro T h1 h2;exact hi01 ((hS0c T h1).1.symm.trans (hS1c T h2).1)
       have _h193: Disjoint (S0∪S1) S2:=by as_aux_lemma =>
         rw [disjoint_left];intro T h1 h2;rcases _mu h1 with h | h
         · exact hi02 ((hS0c T h).1.symm.trans (hS2c T h2).1)
         · exact hi12 ((hS1c T h).1.symm.trans (hS2c T h2).1)
       have hdisj_SF: Disjoint (S0∪S1∪S2) RF0:=by as_aux_lemma =>
         rw [disjoint_left];intro T h1 h2
         have hF:=(_mf h2).2
         rcases _mu h1 with h01 | h2'
         · rcases _mu h01 with h0' | h1'
           · exact (_ms hF).2 (by rw [(hS0c T h0').1];simp [U0])
           · exact (_ms hF).2 (by rw [(hS1c T h1').1];simp [U0])
         · exact (_ms hF).2 (by rw [(hS2c T h2').1];simp [U0])
       have hB0_not: B0∉insert B1 (S0∪S1∪S2∪RF0):=by as_aux_lemma =>
         intro h;rcases mem_insert.mp h with h1 | h2
         · exact _h12 (congrArg Subtype.val h1)
         · rcases _mu h2 with hS | hF
           · rcases _mu hS with h01 | h2'
             · rcases _mu h01 with h0' | h1'
               · exact (hS0c B0 h0').2 rfl
               · exact hi01 (hB0c.symm.trans (hS1c B0 h1').1)
             · exact hi02 (hB0c.symm.trans (hS2c B0 h2').1)
           · exact (_ms (_mf hF).2).2 (by rw [hB0c];simp [U0])
       have hB1_not: B1∉S0∪S1∪S2∪RF0:=by as_aux_lemma =>
         intro h;rcases _mu h with hS | hF
         · rcases _mu hS with h01 | h2'
           · rcases _mu h01 with h0' | h1'
             · exact hi01 ((hS0c B1 h0').1.symm.trans hB1c)
             · exact (hS1c B1 h1').2 rfl
           · exact hi12 (hB1c.symm.trans (hS2c B1 h2').1)
         · exact (_ms (_mf hF).2).2 (by rw [hB1c];simp [U0])
       rw [show Tset=insert B0 (insert B1 (S0∪S1∪S2∪RF0)) from rfl,
           sum_insert hB0_not,sum_insert hB1_not,sum_union hdisj_SF,sum_union _h193,sum_union hdisj_01] at _h79
       simp only [← c2_eq_choose] at _h79
       have hRF0_split: ∑ T∈RF0,c2 (T.1∩Y).card =
           (∑ T∈cblk c f1,c2 (T.1∩Y).card)+(∑ T∈cblk c f2,c2 (T.1∩Y).card) +
           (∑ T∈cblk c f3,c2 (T.1∩Y).card)+(∑ T∈cblk c f4,c2 (T.1∩Y).card):=by as_aux_lemma =>
         have hgrp:=sum_group_colors (Triples M).attach F0 c (fun T=>c2 (T.1∩Y).card)
         rw [← hgrp,hF0_vals,sum_insert (by simp [hne12,hne13,hne14]),
             sum_insert (by simp [hne23,hne24]),sum_pair hne34]
         unfold cblk; clear * -; ring
       have ht0v: c2 t0=c2 (B0.1∩Y).card:=rfl
       have ht1v: c2 t1=c2 (B1.1∩Y).card:=rfl
       clear * - ht0v ht1v _h79 hRF0_split hdpv_le hS0c2 hS1c2 hS2c2
       generalize dpv = _dp at hdpv_le ⊢
       generalize t2_0 = _t20 at hS0c2 ⊢; generalize t2_1 = _t21 at hS1c2 ⊢; generalize t2_2 = _t22 at hS2c2 ⊢
       omega
     let nv0:=nw0+(if r0==5 then p0 else 0);let nv1:=nw1+(if r1==5 then p1 else 0)
     let nv2:=nw2+(if r2==5 then p2 else 0);let nv3:=nw3+(if r3==5 then p3 else 0);let nv4:=nw4+(if r4==5 then p4 else 0)
     have hcov_nv: ∀ (w: V) (c_idx: Nat) (col: I) (pw rw nvw: Nat),
         w∈W->pw=(pzA w).card->rw<=rdeg M A w->(0<pw->rw=rdeg M A w) ->
         nvw=(rw - (nb E w∩W).card)+(if rw==5 then pw else 0) ->
         (c_idx=0/\col=i0\/c_idx=1/\col=i1\/c_idx=2/\col=i2) ->
         bit (uMask w) c_idx=false ->
         nvw<=(Y.filter fun y=>col∈used c A y).card:=by as_aux_lemma =>
       intro w c_idx col pw rw nvw hwW hpw_eq hrw hrpos hnvw hci hbf
       have hbw:=bit_mask3 (decide (i0∈used c A w)) (decide (i1∈used c A w)) (decide (i2∈used c A w))
       have hcw: col∉used c A w:=by as_aux_lemma =>
         rcases hci with ⟨hk,hj⟩ | ⟨hk,hj⟩ | ⟨hk,hj⟩
         · rw [hk,hbw.2.1] at hbf;rw [hj];exact of_decide_eq_false hbf
         · rw [hk,hbw.2.2.1] at hbf;rw [hj];exact of_decide_eq_false hbf
         · rw [hk,hbw.2.2.2] at hbf;rw [hj];exact of_decide_eq_false hbf
       have _h178:=_h2 w hwW
       by_cases h5: rw=5/\0<pw
       · have hr5: rdeg M A w=5:=(hrpos h5.2).symm.trans h5.1
         have h1:=(_h3 w hwW).2.2.2.2.2 hr5 col hcw
         rw [hnvw,if_pos (by simp [h5.1])]; clear * - h1 _h178 hpw_eq h5 hr5; omega
       · have hsub: nb E w∩Y⊆Y.filter fun y=>col∈used c A y:=fun y hy =>
           _mfr ⟨(_mi hy).2,by by_contra hcy;exact bna hA hmin (mem_nb.mp (_mi hy).1) hcw hcy⟩
         have h1:=_clc hsub
         rw [hnvw];by_cases hp: 0<pw
         · have hne5: (rw==5)=false:=beq_false_of_ne (fun h=>h5 ⟨h,hp⟩)
           rw [if_neg (by simp [hne5])]; clear * - h1 _h178 hrw; omega
         · have hp0': pw=0:=by clear * - hp; omega
           rw [hp0']; clear * - h1 _h178 hrw; split_ifs <;> omega
     let req:=fun c_idx init =>
       let r:=init
       let r:=if !bit u0 c_idx then max r nv0 else r
       let r:=if !bit u1 c_idx then max r nv1 else r
       let r:=if !bit u2 c_idx then max r nv2 else r
       let r:=if !bit u3 c_idx then max r nv3 else r
       if !bit u4 c_idx then max r nv4 else r
     have _h130: ∀ (c_idx: Nat) (col: I) (init: Nat),
         (c_idx=0/\col=i0\/c_idx=1/\col=i1\/c_idx=2/\col=i2) ->
         init<=(Y.filter fun y=>col∈used c A y).card ->
         req c_idx init<=(Y.filter fun y=>col∈used c A y).card:=by as_aux_lemma =>
       intro c_idx col init hci hinit
       dsimp only [req]
       have hstep: ∀ (w: V) (pw rw nvw r: Nat),
           w∈W->pw=(pzA w).card->rw<=rdeg M A w->(0<pw->rw=rdeg M A w) ->
           nvw=(rw - (nb E w∩W).card)+(if rw==5 then pw else 0) ->
           r<=(Y.filter fun y=>col∈used c A y).card ->
           (if !bit (uMask w) c_idx then max r nvw else r)<=(Y.filter fun y=>col∈used c A y).card:=by as_aux_lemma =>
         intro w pw rw nvw r hwW hpw hrw hrpos hnvw hr
         by_cases hb: bit (uMask w) c_idx=true
         · simp [hb];exact hr
         · have hbf: bit (uMask w) c_idx=false:=Bool.eq_false_iff.mpr hb
           simp [hbf];exact ⟨hr,hcov_nv w c_idx col pw rw nvw hwW hpw hrw hrpos hnvw hci hbf⟩
       exact hstep w4 p4 r4 nv4 _ (by simp [W]) rfl hr_le.2.2.2.2 (fun h=>by dsimp only [r4]; rw [if_pos h]) (by rw [← _h34]) <|
         hstep w3 p3 r3 nv3 _ (by simp [W]) rfl hr_le.2.2.2.1 (fun h=>by dsimp only [r3]; rw [if_pos h]) (by rw [← _h35]) <|
         hstep w2 p2 r2 nv2 _ (by simp [W]) rfl hr_le.2.2.1 (fun h=>by dsimp only [r2]; rw [if_pos h]) (by rw [← _h36]) <|
         hstep w1 p1 r1 nv1 _ (by simp [W]) rfl hr_le.2.1 (fun h=>by dsimp only [r1]; rw [if_pos h]) (by rw [← _h46]) <|
         hstep w0 p0 r0 nv0 _ (by simp [W]) rfl hr_le.1 (fun h=>by dsimp only [r0]; rw [if_pos h]) (by rw [← _h47]) hinit
     have hcov0_le: max (req 0 (if bit bm 0 then 6 else 0)) (t0+t2_0)<=(Y.filter fun y=>i0∈used c A y).card:=by as_aux_lemma =>
       refine max_le (_h130 0 i0 _ (Or.inl ⟨rfl,rfl⟩) ?_) ?_
       · rw [_h59.2.1];by_cases hr: rec0=true
         · simp [hr];rw [filter_true_of_mem (hrec_Y w0 i0 (by simp [W]) hp0 (of_decide_eq_true hr)),hY6]
         · simp [hr]
       · have hdisj: Disjoint (B0.1∩Y) (S0.biUnion fun T=>T.1∩Y):=by as_aux_lemma =>
           rw [disjoint_left];intro y h1 h2
           obtain ⟨T,hT,hyT⟩:=mem_biUnion.mp h2
           exact hc T B0 (hS0c T hT).2 ⟨y,_mir ⟨(_mi hyT).1,(_mi h1).1⟩⟩
             ((hS0c T hT).1.trans hB0c.symm)
         have hsub: (B0.1∩Y)∪(S0.biUnion fun T=>T.1∩Y)⊆Y.filter fun y=>i0∈used c A y:=by as_aux_lemma =>
           intro y hy;rcases _mu hy with h1 | h2
           · exact _mfr ⟨(_mi h1).2,mem_union_left _ (mem_tc.mpr ⟨B0,(_mi h1).1,hB0c⟩)⟩
           · obtain ⟨T,hT,hyT⟩:=mem_biUnion.mp h2
             exact _mfr ⟨(_mi hyT).2,mem_union_left _ (mem_tc.mpr ⟨T,(_mi hyT).1,(hS0c T hT).1⟩)⟩
         have _h123: (S0: Set ↑(Triples M)).PairwiseDisjoint (fun T=>T.1∩Y):=fun T hT U hU hTU=>by
           change Disjoint _ _;rw [disjoint_left];intro y h1 h2
           exact hc T U hTU ⟨y,_mir ⟨(_mi h1).1,(_mi h2).1⟩⟩ ((hS0c T hT).1.trans (hS0c U hU).1.symm)
         have hcard:=_clc hsub
         rw [_cud hdisj,card_biUnion _h123] at hcard; first | (clear * - hcard hS0y; generalize t2_0 = _t at hS0y ⊢; omega) | (clear * - hcard hS1y; generalize t2_1 = _t at hS1y ⊢; omega)
     have hcov1_le: max (req 1 (if bit bm 1 then 6 else 0)) (t1+t2_1)<=(Y.filter fun y=>i1∈used c A y).card:=by as_aux_lemma =>
       refine max_le (_h130 1 i1 _ (Or.inr (Or.inl ⟨rfl,rfl⟩)) ?_) ?_
       · rw [_h59.2.2];by_cases hr: rec1=true
         · simp [hr];rw [filter_true_of_mem (hrec_Y w1 i1 (by simp [W]) hp1 (of_decide_eq_true hr)),hY6]
         · simp [hr]
       · have hdisj: Disjoint (B1.1∩Y) (S1.biUnion fun T=>T.1∩Y):=by as_aux_lemma =>
           rw [disjoint_left];intro y h1 h2
           obtain ⟨T,hT,hyT⟩:=mem_biUnion.mp h2
           exact hc T B1 (hS1c T hT).2 ⟨y,_mir ⟨(_mi hyT).1,(_mi h1).1⟩⟩
             ((hS1c T hT).1.trans hB1c.symm)
         have hsub: (B1.1∩Y)∪(S1.biUnion fun T=>T.1∩Y)⊆Y.filter fun y=>i1∈used c A y:=by as_aux_lemma =>
           intro y hy;rcases _mu hy with h1 | h2
           · exact _mfr ⟨(_mi h1).2,mem_union_left _ (mem_tc.mpr ⟨B1,(_mi h1).1,hB1c⟩)⟩
           · obtain ⟨T,hT,hyT⟩:=mem_biUnion.mp h2
             exact _mfr ⟨(_mi hyT).2,mem_union_left _ (mem_tc.mpr ⟨T,(_mi hyT).1,(hS1c T hT).1⟩)⟩
         have _h123: (S1: Set ↑(Triples M)).PairwiseDisjoint (fun T=>T.1∩Y):=fun T hT U hU hTU=>by
           change Disjoint _ _;rw [disjoint_left];intro y h1 h2
           exact hc T U hTU ⟨y,_mir ⟨(_mi h1).1,(_mi h2).1⟩⟩ ((hS1c T hT).1.trans (hS1c U hU).1.symm)
         have hcard:=_clc hsub
         rw [_cud hdisj,card_biUnion _h123] at hcard; first | (clear * - hcard hS0y; generalize t2_0 = _t at hS0y ⊢; omega) | (clear * - hcard hS1y; generalize t2_1 = _t at hS1y ⊢; omega)
     have hcov2_le: max (req 2 0) t2_2<=(Y.filter fun y=>i2∈used c A y).card:=by as_aux_lemma =>
       refine max_le (_h130 2 i2 0 (Or.inr (Or.inr ⟨rfl,rfl⟩)) (Nat.zero_le _)) ?_
       have hsub: S2.biUnion (fun T=>T.1∩Y)⊆Y.filter fun y=>i2∈used c A y:=fun y hy=>by
         obtain ⟨T,hT,hyT⟩:=mem_biUnion.mp hy
         exact _mfr ⟨(_mi hyT).2,mem_union_left _ (mem_tc.mpr ⟨T,(_mi hyT).1,(hS2c T hT).1⟩)⟩
       have _h123: (S2: Set ↑(Triples M)).PairwiseDisjoint (fun T=>T.1∩Y):=fun T hT U hU hTU=>by
         change Disjoint _ _;rw [disjoint_left];intro y h1 h2
         exact hc T U hTU ⟨y,_mir ⟨(_mi h1).1,(_mi h2).1⟩⟩ ((hS2c T hT).1.trans (hS2c U hU).1.symm)
       have hcard:=_clc hsub;rw [card_biUnion _h123] at hcard; clear * - hcard hS2y; generalize t2_2 = _t at hS2y ⊢; omega
     have hc0_6: max (req 0 (if bit bm 0 then 6 else 0)) (t0+t2_0)<=6:=hcov0_le.trans (by rw [← hY6];exact _clc (filter_subset _ _))
     have hc1_6: max (req 1 (if bit bm 1 then 6 else 0)) (t1+t2_1)<=6:=hcov1_le.trans (by rw [← hY6];exact _clc (filter_subset _ _))
     have hc2_6: max (req 2 0) t2_2<=6:=hcov2_le.trans (by rw [← hY6];exact _clc (filter_subset _ _))
     let RU0: Finset ↑(Triples M):=(Triples M).attach.filter fun T=>c T∈U0
     let tY_ex (j: I): Nat:=∑ T∈cblk c j,(T.1∩Y).card
     let tY_sum: Nat:=tY_ex i0+tY_ex i1+tY_ex i2
     let covSum: Nat:=(Y.filter fun y=>i0∈used c A y).card +
       (Y.filter fun y=>i1∈used c A y).card+(Y.filter fun y=>i2∈used c A y).card
     have htY_ge_tt: t0+t1+t2_0+t2_1+t2_2<=tY_sum:=by as_aux_lemma =>
       have h0: t0+t2_0<=tY_ex i0:=by as_aux_lemma =>
         have hsub: insert B0 S0⊆cblk c i0:=insert_subset (_mfr ⟨mem_attach _ _,hB0c⟩)
           (fun T hT=>_mfr ⟨mem_attach _ _,(hS0c T hT).1⟩)
         have hnot: B0∉S0:=fun h=>(hS0c B0 h).2 rfl
         have hle:=sum_le_sum_of_subset hsub (f:=fun T: ↑(Triples M)=>(T.1∩Y).card)
         rw [sum_insert hnot] at hle; exact (Nat.add_le_add_left hS0y _).trans hle
       have h1: t1+t2_1<=tY_ex i1:=by as_aux_lemma =>
         have hsub: insert B1 S1⊆cblk c i1:=insert_subset (_mfr ⟨mem_attach _ _,hB1c⟩)
           (fun T hT=>_mfr ⟨mem_attach _ _,(hS1c T hT).1⟩)
         have hnot: B1∉S1:=fun h=>(hS1c B1 h).2 rfl
         have hle:=sum_le_sum_of_subset hsub (f:=fun T: ↑(Triples M)=>(T.1∩Y).card)
         rw [sum_insert hnot] at hle; exact (Nat.add_le_add_left hS1y _).trans hle
       have h2: t2_2<=tY_ex i2:=by as_aux_lemma =>
         have hsub: S2⊆cblk c i2:=fun T hT=>_mfr ⟨mem_attach _ _,(hS2c T hT).1⟩
         have hle:=sum_le_sum_of_subset hsub (f:=fun T: ↑(Triples M)=>(T.1∩Y).card)
         exact hS2y.trans hle
       clear * - h0 h1 h2; generalize t2_0 = _t0 at h0 ⊢; generalize t2_1 = _t1 at h1 ⊢; generalize t2_2 = _t2 at h2 ⊢; omega
     have _h154: eRYW<=12+P/\tY_sum+covSum<=12+P - eRYW:=by as_aux_lemma =>
       have _h89: ∑ y∈Y,(rdeg M A y+td M y+(used c A y).card)<=66:=by as_aux_lemma =>
         calc ∑ y∈Y,(rdeg M A y+td M y+(used c A y).card)
             <= ∑ _y∈Y,11:=sum_le_sum fun y _=>by
                 have hdb:=d_bound hM y;have hsp:=residual_split hA y;have huc:=used_card hc hA y; clear * - hdb hsp huc; omega
           _=66:=by rw [sum_const,smul_eq_mul,hY6]
       have hY_r: 6+eRYW <= ∑ y∈Y,rdeg M A y:=by as_aux_lemma =>
         have h1: ∑ y∈Y,rdeg M A y=(∑ y∈Y,(rdeg M A y - 1))+6:=by as_aux_lemma =>
           have hpt: ∀ y∈Y,rdeg M A y=(rdeg M A y - 1)+1:=fun y hy=>by
             have h1': 1<=rdeg M A y:=Finset.one_le_card.mpr ⟨({x,y}: B),_mfr ⟨mem_nb.mp hy,by simp⟩⟩; clear * - h1'; omega
           rw [sum_congr rfl hpt,sum_add_distrib,sum_const,smul_eq_mul,hY6,mul_one]
         clear * - h1 _h25; generalize eRYW = _e at _h25 ⊢; omega
       have _h137: 24+covSum <= ∑ y∈Y,(used c A y).card:=by as_aux_lemma =>
         have hpt: ∀ y∈Y,4+(used c A y∩U0).card<=(used c A y).card:=fun y hy=>by
           have hdisj: Disjoint F0 (used c A y∩U0):=by as_aux_lemma =>
             rw [disjoint_left];intro col h1 h2;exact (_ms h1).2 (_mi h2).2
           have:=_clc (union_subset (_h30 y hy) inter_subset_left: F0∪(used c A y∩U0)⊆used c A y)
           rw [_cud hdisj,hF0_4] at this;exact this
         have hU0_sum: ∑ y∈Y,(used c A y∩U0).card=covSum:=by as_aux_lemma =>
           calc ∑ y∈Y,(used c A y∩U0).card
               = ∑ y∈Y,∑ j∈U0,if j∈used c A y then 1 else 0:=sum_congr rfl fun y _=>by
                   exact b13_inter_card_eq_sum _ _
             _ = ∑ j∈U0,∑ y∈Y,if j∈used c A y then 1 else 0:=sum_comm
             _ = ∑ j∈U0,(Y.filter fun y=>j∈used c A y).card:=sum_congr rfl fun j _=>by
                   rw [← sum_filter,card_eq_sum_ones]
             _=covSum:=by as_aux_lemma =>
                   simp only [U0,sum_insert (show i0∉({i1,i2}: Finset I) by simp [hi01,hi02]),sum_pair hi12,covSum]; clear * -; ring
         have hsum:=sum_le_sum hpt
         rw [sum_add_distrib,sum_const,smul_eq_mul,hY6,hU0_sum] at hsum; clear * - hsum; generalize covSum = _cs at hsum ⊢; omega
       have hY_td: (24 - P)+tY_sum <= ∑ y∈Y,td M y:=by as_aux_lemma =>
         have hdisj_UF: Disjoint RU0 RF0:=by as_aux_lemma =>
           rw [disjoint_left];intro T h1 h2;exact (_ms (_mf h2).2).2 (_mf h1).2
         have _h177: ∀ y∈Y,(RF0.filter fun T=>y∈T.1).card+(RU0.filter fun T=>y∈T.1).card<=td M y:=by as_aux_lemma =>
           intro y _;rw [← ti_card y]
           have hsub: (RF0.filter fun T=>y∈T.1)∪(RU0.filter fun T=>y∈T.1)⊆ti (M:=M) y:=by as_aux_lemma =>
             intro T hT;rcases _mu hT with h | h <;> exact _mfr ⟨mem_attach _ _,(_mf h).2⟩
           have:=_clc hsub;rw [_cud (hdisj_UF.symm.mono (filter_subset _ _) (filter_subset _ _))] at this;exact this
         have hRU0_sum: ∑ y∈Y,(RU0.filter fun T=>y∈T.1).card=tY_sum:=by as_aux_lemma =>
           have h1: ∑ y∈Y,(RU0.filter fun T=>y∈T.1).card = ∑ T∈RU0,(T.1∩Y).card:=by as_aux_lemma =>
             calc ∑ y∈Y,(RU0.filter fun T=>y∈T.1).card
                 = ∑ y∈Y,∑ T∈RU0,if y∈T.1 then 1 else 0:=sum_congr rfl fun y _=>b13_filter_card_eq_sum _ _
               _ = ∑ T∈RU0,∑ y∈Y,if y∈T.1 then 1 else 0:=sum_comm
               _ = ∑ T∈RU0,(T.1∩Y).card:=sum_congr rfl fun T _=>(b13_inter_card_eq_sum _ _).symm
           rw [h1]
           have hgrp:=sum_group_colors (Triples M).attach U0 c (fun T=>(T.1∩Y).card)
           rw [← hgrp,show U0={i0,i1,i2} from rfl,
               sum_insert (show i0∉({i1,i2}: Finset I) by simp [hi01,hi02]),sum_pair hi12]
           unfold tY_sum tY_ex cblk; clear * -; ring
         have hsum:=sum_le_sum _h177;rw [sum_add_distrib,hF0_Y_e0,hRU0_sum] at hsum; clear * - hsum; generalize P = _P at hsum ⊢; generalize tY_sum = _ts at hsum ⊢; omega
       rw [sum_add_distrib,sum_add_distrib] at _h89
       clear * - _h89 hY_r _h137 hY_td; generalize P = _P at hY_td ⊢; generalize eRYW = _e at hY_r ⊢; generalize covSum = _c at _h137 ⊢; generalize tY_sum = _t at hY_td ⊢; exact ⟨by omega, by omega⟩
     have hhb_exact: tY_sum+covSum<=12+P - eRYW:=_h154.2
     let sl0:=min (ma0 - 1 - p0) (6 - (nw0+p0))
     let sl1:=min (ma1 - 1 - p1) (6 - (nw1+p1))
     let sl2:=min (ma2 - p2) (6 - (nw2+p2))
     let sl3:=min (ma3 - p3) (6 - (nw3+p3))
     let sl4:=min (ma4 - p4) (6 - (nw4+p4))
     let totSl:=sl0+sl1+sl2+sl3+sl4
     let aCapC:=fun c_idx =>
       b2n (0<sl0&&!bit bu0 c_idx&&bit u0 c_idx) +
       b2n (0<sl1&&!bit bu1 c_idx&&bit u1 c_idx) +
       b2n (0<sl2&&!bit bu2 c_idx&&bit u2 c_idx) +
       b2n (0<sl3&&!bit bu3 c_idx&&bit u3 c_idx) +
       b2n (0<sl4&&!bit bu4 c_idx&&bit u4 c_idx)
     let aCap0:=aCapC 0;let aCap1:=aCapC 1;let aCap2:=aCapC 2
     let sA:=min totSl (aCap0+aCap1+aCap2)
     let AWU (j: I): Assign:=A.filter fun p=>p.2=j/\(p.1∩Y).card=1
     let AYU (j: I): Assign:=A.filter fun p=>p.2=j/\(p.1∩Y).card=2
     let AWUw (w: V): Assign:=A.filter fun p=>p.2∈U0/\w∈p.1/\(p.1∩Y).card=1
     have hAYU_split: AYU_all.card=(AYU i0).card+(AYU i1).card+(AYU i2).card:=by as_aux_lemma =>
       have hgrp:=sum_group_colors (A.filter fun p=>(p.1∩Y).card=2) U0 Prod.snd (fun _=>1)
       simp only [sum_const,smul_eq_mul,mul_one] at hgrp
       have hlhs: (A.filter fun p=>(p.1∩Y).card=2).filter (fun p=>p.2∈U0)=AYU_all:=by as_aux_lemma =>
         ext p;simp only [AYU_all,mem_filter];exact ⟨fun ⟨⟨a,b⟩,c⟩=>⟨a,c,b⟩,fun ⟨a,c,b⟩=>⟨⟨a,b⟩,c⟩⟩
       have hcol: ∀ j: I,((A.filter fun p=>(p.1∩Y).card=2).filter fun p=>p.2=j)=AYU j:=fun j=>by
         ext p;simp only [AYU,mem_filter];exact ⟨fun ⟨⟨a,b⟩,c⟩=>⟨a,c,b⟩,fun ⟨a,c,b⟩=>⟨⟨a,b⟩,c⟩⟩
       rw [hlhs, sum_congr rfl fun j _ => by rw [hcol j]] at hgrp
       rw [← hgrp,show U0={i0,i1,i2} from rfl,
           sum_insert (show i0∉({i1,i2}: Finset I) by simp [hi01,hi02]),sum_pair hi12]; clear * -; ring
     have _h91: ∀ p∈A,p.2∈U0->(p.1∩Y).card=1->∃ y∈Y,∃ w∈W,p.1={y,w}:=by as_aux_lemma =>
       intro p hpA hpU hc1
       obtain ⟨y,hy⟩:=card_eq_one.mp hc1
       obtain ⟨hyp,hyY⟩:=_mi ((by rw [hy];exact mem_singleton_self y))
       obtain ⟨w,hwy,hpeq⟩:=ends (pair2 (hA.1 p hpA).1) hyp
       have hwY: w∉Y:=fun hwY=>by
         have: w∈p.1∩Y:=_mir ⟨hpeq▸by simp,hwY⟩
         rw [hy,mem_singleton] at this;exact hwy this
       have hwx: w≠x:=fun hwx=>by
         rw [hwx] at hpeq
         have hpin: p∈ai A x:=_mfr ⟨hpA,hpeq▸by simp⟩
         have hp0in: (({x,w0}: B),i0)∈ai A x:=_mfr ⟨hp0,by simp⟩
         have hp1in: (({x,w1}: B),i1)∈ai A x:=_mfr ⟨hp1,by simp⟩
         have hne01: (({x,w0}: B),i0)≠(({x,w1}: B),i1):=fun h=>hi01 (congrArg Prod.snd h)
         have hsub: ({(({x,w0}: B),i0),(({x,w1}: B),i1)}: Assign)⊆ai A x :=
           insert_subset hp0in (singleton_subset_iff.mpr hp1in)
         have hai_eq: ai A x={(({x,w0}: B),i0),(({x,w1}: B),i1)} :=
           (eq_of_subset_of_card_le hsub (by rw [card_pair hne01];exact hacx.le)).symm
         rw [hai_eq] at hpin
         rcases (show p=(({x,w0}: B),i0)\/p=(({x,w1}: B),i1) by simpa using hpin) with hp9 | hp9
         · have: ({y,x}: B)={x,w0}:=hpeq.symm.trans (congrArg Prod.fst hp9)
           have: y∈({x,w0}: B):=this▸by simp
           rcases (show y=x\/y=w0 by simpa using this) with h9 | h9 <;> rw [h9] at hyY
           · exact hxY hyY
           · exact _dl _h5 hyY (by simp [W])
         · have: ({y,x}: B)={x,w1}:=hpeq.symm.trans (congrArg Prod.fst hp9)
           have: y∈({x,w1}: B):=this▸by simp
           rcases (show y=x\/y=w1 by simpa using this) with h9 | h9 <;> rw [h9] at hyY
           · exact hxY hyY
           · exact _dl _h5 hyY (by simp [W])
       have hwW: w∈W:=by as_aux_lemma =>
         rcases mem_insert.mp (hpart▸mem_univ w) with h9 | hYW
         · exact (hwx h9).elim
         · rcases _mu hYW with hY | hW
           · exact (hwY hY).elim
           · exact hW
       exact ⟨y,hyY,w,hwW,hpeq⟩
     have _h28: ∀ (w: V) (ba pw rw maw nww: Nat),
         w∈W->ba<=1->(ba=1->w=w0\/w=w1) ->
         pw=(pzA w).card->rw<=rdeg M A w->nww=rw - (nb E w∩W).card ->
         ac A w<=maw->(AWUw w).card<=min (maw - ba - pw) (6 - (nww+pw)):=by as_aux_lemma =>
       intro w ba pw rw maw nww hwW hba1 hbaW hpw hrw hnww hmac
       have _h74: Disjoint (pzA w) (AWUw w):=by as_aux_lemma =>
         rw [disjoint_left];intro p h1 h2;exact (_ms (_mf h1).2.1).2 (_mf h2).2.1
       have _h48: pzA w∪AWUw w⊆ai A w:=union_subset
         (fun p hp=>_mfr ⟨(_mf hp).1,(_mf hp).2.2.1⟩)
         (fun p hp=>_mfr ⟨(_mf hp).1,(_mf hp).2.2.1⟩)
       have hba_le: ba+pw+(AWUw w).card<=ac A w:=by as_aux_lemma =>
         rcases (show ba=0\/ba=1 by clear * - hba1; omega) with hb9 | hb9 <;> rw [hb9]
         · have:=_clc _h48;rw [_cud _h74,← hpw] at this;rw [Nat.zero_add];exact this
         · rcases hbaW hb9 with hw9 | hw9 <;> rw [hw9] at _h48 _h74 hpw ⊢
           · have hm: (({x,w0}: B),i0)∈ai A w0:=_mfr ⟨hp0,by simp⟩
             have hn1: (({x,w0}: B),i0)∉pzA w0:=fun h=>(_ms (_mf h).2.1).2 (by simp [U0])
             have hn2: (({x,w0}: B),i0)∉AWUw w0:=fun h=>by
               have hc1:=(_mf h).2.2.2
               have hemp: ({x,w0}: B)∩Y = ∅:=by as_aux_lemma =>
                 ext v;simp only [mem_inter,mem_insert,mem_singleton,notMem_empty,iff_false]
                 rintro ⟨h9 | h9,hvY⟩ <;> rw [h9] at hvY
                 · exact hxY hvY
                 · exact _dl _h5 hvY (by simp [W])
               rw [hemp,card_empty] at hc1; clear * - hc1; omega
             have:=_clc (insert_subset hm _h48)
             rw [_cin (by simp [hn1,hn2]),_cud _h74,← hpw] at this; exact ax_one this
           · have hm: (({x,w1}: B),i1)∈ai A w1:=_mfr ⟨hp1,by simp⟩
             have hn1: (({x,w1}: B),i1)∉pzA w1:=fun h=>(_ms (_mf h).2.1).2 (by simp [U0])
             have hn2: (({x,w1}: B),i1)∉AWUw w1:=fun h=>by
               have hc1:=(_mf h).2.2.2
               have hemp: ({x,w1}: B)∩Y = ∅:=by as_aux_lemma =>
                 ext v;simp only [mem_inter,mem_insert,mem_singleton,notMem_empty,iff_false]
                 rintro ⟨h9 | h9,hvY⟩ <;> rw [h9] at hvY
                 · exact hxY hvY
                 · exact _dl _h5 hvY (by simp [W])
               rw [hemp,card_empty] at hc1; clear * - hc1; omega
             have:=_clc (insert_subset hm _h48)
             rw [_cin (by simp [hn1,hn2]),_cud _h74,← hpw] at this; exact ax_one this
       let allAw: Assign:=pzA w∪AWUw w
       have _h87: ∀ p∈allAw,∃ y∈Y,p.1={y,w}:=fun p hp=>by
         have hpA: p∈A:=by rcases _mu hp with h | h <;> exact (_mf h).1
         have hwp: w∈p.1:=by rcases _mu hp with h | h <;> exact (_mf h).2.2.1
         have hc1: (p.1∩Y).card=1:=by rcases _mu hp with h | h <;> exact (_mf h).2.2.2
         obtain ⟨y,hy⟩:=card_eq_one.mp hc1
         obtain ⟨hyp,hyY⟩:=_mi ((by rw [hy];exact mem_singleton_self y))
         have hyw: y≠w:=fun h=>_dl _h5 (h▸hyY) hwW
         obtain ⟨z,_,hpz⟩:=ends (pair2 (hA.1 p hpA).1) hyp
         have hwz: w=z:=by rcases (show w=y\/w=z by simpa [hpz] using hwp) with h9 | h9;exact (hyw h9.symm).elim;exact h9
         exact ⟨y,hyY,hpz.trans (by rw [hwz])⟩
       let Yall: B:=allAw.biUnion fun p=>p.1∩Y
       have _h163: Yall.card=allAw.card:=by as_aux_lemma =>
         have hinj: (allAw: Set Entry).PairwiseDisjoint (fun p=>p.1∩Y):=fun p hp q hq hpq=>by
           change Disjoint _ _
           rw [disjoint_left];intro y h1 h2
           obtain ⟨yp,_,hpeq⟩:=_h87 p hp;obtain ⟨yq,_,hqeq⟩:=_h87 q hq
           have hyw: y≠w:=fun h=>_dl _h5 (h▸(_mi h1).2) hwW
           have e1: y=yp:=by rcases (show y=yp\/y=w by simpa [hpeq] using (_mi h1).1) with h | h;exact h;exact (hyw h).elim
           have e2: y=yq:=by rcases (show y=yq\/y=w by simpa [hqeq] using (_mi h2).1) with h | h;exact h;exact (hyw h).elim
           have hpA: p∈A:=by rcases _mu hp with h | h <;> exact (_mf h).1
           have hqA: q∈A:=by rcases _mu hq with h | h <;> exact (_mf h).1
           exact (hA.2 p hpA q hqA hpq).1 (by rw [hpeq,hqeq,← e1,← e2])
         rw [card_biUnion hinj]
         calc ∑ p∈allAw,(p.1∩Y).card = ∑ _p∈allAw,1:=sum_congr rfl fun p hp=>by rcases _mu hp with h | h <;> exact (_mf h).2.2.2
           _=allAw.card:=by rw [sum_const,smul_eq_mul,mul_one]
       have hdisj_EY: Disjoint (nb E w∩Y) Yall:=by as_aux_lemma =>
         rw [disjoint_left];intro y h1 h2
         obtain ⟨p,hp,hyp⟩:=mem_biUnion.mp h2
         obtain ⟨yp,_,hpeq⟩:=_h87 p hp
         have hyw: y≠w:=fun h=>_dl _h5 (h▸(_mi h1).2) hwW
         have e1: y=yp:=by rcases (show y=yp\/y=w by simpa [hpeq] using (_mi hyp).1) with h | h;exact h;exact (hyw h).elim
         have hpA: p∈A:=by rcases _mu hp with h | h <;> exact (_mf h).1
         exact (_ms (mem_nb.mp (_mi h1).1)).2 (mem_image.mpr ⟨p,hpA,by rw [hpeq,← e1,Finset.pair_comm]⟩)
       have hle6: (nb E w∩Y).card+allAw.card<=6:=by as_aux_lemma =>
         rw [← _h163,← _cud hdisj_EY,← hY6]
         exact _clc (union_subset inter_subset_right (biUnion_subset.mpr fun _ _=>inter_subset_right))
       rw [show allAw.card=pw+(AWUw w).card by rw [_cud _h74,hpw]] at hle6
       have _h178:=_h2 w hwW
       clear * - hba_le hmac hle6 _h178 hrw hnww; omega
     have hsl0: (AWUw w0).card<=sl0:=_h28 w0 1 p0 r0 ma0 nw0 (by simp [W]) (by decide) (fun _=>Or.inl rfl) rfl hr_le.1 (by rw [← _h47]) hs0.2.2.1
     have hsl1: (AWUw w1).card<=sl1:=_h28 w1 1 p1 r1 ma1 nw1 (by simp [W]) (by decide) (fun _=>Or.inr rfl) rfl hr_le.2.1 (by rw [← _h46]) hs1.2.2.1
     have hsl2: (AWUw w2).card<=sl2:=_h28 w2 0 p2 r2 ma2 nw2 (by simp [W]) (by decide) (fun h=>by nomatch h) rfl hr_le.2.2.1 (by rw [← _h36]) hs2.2.2.1
     have hsl3: (AWUw w3).card<=sl3:=_h28 w3 0 p3 r3 ma3 nw3 (by simp [W]) (by decide) (fun h=>by nomatch h) rfl hr_le.2.2.2.1 (by rw [← _h35]) hs3.2.2.1
     have hsl4: (AWUw w4).card<=sl4:=_h28 w4 0 p4 r4 ma4 nw4 (by simp [W]) (by decide) (fun h=>by nomatch h) rfl hr_le.2.2.2.2 (by rw [← _h34]) hs4.2.2.1
     have hAWU_sum_totSl: (AWU i0).card+(AWU i1).card+(AWU i2).card<=totSl:=by
       let AWU_all: Assign:=A.filter fun p=>p.2∈U0/\(p.1∩Y).card=1
       have h1: AWU_all.card=(AWU i0).card+(AWU i1).card+(AWU i2).card:=by as_aux_lemma =>
         have hgrp:=sum_group_colors (A.filter fun p=>(p.1∩Y).card=1) U0 Prod.snd (fun _=>1)
         simp only [sum_const,smul_eq_mul,mul_one] at hgrp
         have hlhs: (A.filter fun p=>(p.1∩Y).card=1).filter (fun p=>p.2∈U0)=AWU_all:=by ext p;simp only [AWU_all,mem_filter];exact ⟨fun ⟨⟨a,b⟩,c⟩=>⟨a,c,b⟩,fun ⟨a,c,b⟩=>⟨⟨a,b⟩,c⟩⟩
         have hcol: ∀ j: I,((A.filter fun p=>(p.1∩Y).card=1).filter fun p=>p.2=j)=AWU j:=fun j=>by ext p;simp only [AWU,mem_filter];exact ⟨fun ⟨⟨a,b⟩,c⟩=>⟨a,c,b⟩,fun ⟨a,c,b⟩=>⟨⟨a,b⟩,c⟩⟩
         rw [hlhs, sum_congr rfl fun j _ => by rw [hcol j]] at hgrp
         rw [← hgrp,show U0={i0,i1,i2} from rfl,
             sum_insert (show i0∉({i1,i2}: Finset I) by simp [hi01,hi02]),sum_pair hi12]; clear * -; ring
       have h2: AWU_all.card = ∑ w∈W,(AWUw w).card:=by as_aux_lemma =>
         have hpt: ∀ p∈AWU_all,(p.1∩W).card=1:=fun p hp=>by
           obtain ⟨y,hyY,w,hwW,hpeq⟩:=_h91 p (_mf hp).1 (_mf hp).2.1 (_mf hp).2.2
           have: p.1∩W={w}:=by as_aux_lemma =>
             ext v;simp only [mem_inter,mem_singleton,hpeq,mem_insert];constructor
             · rintro ⟨rfl | rfl,hvW⟩
               · exact (_dl _h5 hyY hvW).elim
               · rfl
             · rintro rfl;exact ⟨Or.inr rfl,hwW⟩
           rw [this,card_singleton]
         calc AWU_all.card = ∑ p∈AWU_all,(p.1∩W).card:=by rw [sum_congr rfl hpt,sum_const,smul_eq_mul,mul_one]
           _ = ∑ p∈AWU_all,∑ w∈W,if w∈p.1 then 1 else 0:=sum_congr rfl fun p _=>b13_inter_card_eq_sum _ _
           _ = ∑ w∈W,∑ p∈AWU_all,if w∈p.1 then 1 else 0:=sum_comm
           _ = ∑ w∈W,(AWUw w).card:=sum_congr rfl fun w _=>by
               rw [← sum_filter,card_eq_sum_ones];congr 1;ext p;simp only [AWU_all,AWUw,mem_filter];exact ⟨fun ⟨⟨a,b,c⟩,d⟩=>⟨a,b,d,c⟩,fun ⟨a,b,d,c⟩=>⟨⟨a,b,c⟩,d⟩⟩
       have _h158: ∑ w∈W,(AWUw w).card=(AWUw w0).card+(AWUw w1).card+(AWUw w2).card+(AWUw w3).card+(AWUw w4).card:=by as_aux_lemma =>
         simp only [W,sum_insert (show w0∉({w1,w2,w3,w4}: B) by simp [hw01,hw02,hw03,hw04]),
           sum_insert (show w1∉({w2,w3,w4}: B) by simp [hw12,hw13,hw14]),
           sum_insert (show w2∉({w3,w4}: B) by simp [hw23,hw24]),
           sum_insert (show w3∉({w4}: B) by simp [hw34]),sum_singleton];ac_rfl
       exact ax_tot h1 h2 _h158 hsl0 hsl1 hsl2 hsl3 hsl4
     have _h44: ∀ (c_idx: Nat) (j: I),
         (c_idx=0/\j=i0\/c_idx=1/\j=i1\/c_idx=2/\j=i2) ->
         (AWU j).card<=aCapC c_idx:=by
       intro c_idx j hcj
       have hjU0: j∈U0:=by rcases hcj with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ <;> rw [h] <;> simp [U0]
       have hstep: ∀ (w: V) (slw buw: Nat),
           w∈W->(AWUw w).card<=slw ->
           (bit buw 0=true->w=w0\/w∈B0.1) ->
           (bit buw 1=true->w=w1\/w∈B1.1) ->
           (bit buw 2=true->w∈Tx.1) ->
           ((AWU j).filter fun p=>w∈p.1).card<=b2n (0<slw&&!bit buw c_idx&&bit (uMask w) c_idx):=by as_aux_lemma =>
         intro w slw buw hwW hslw hb0 hb1 hb2
         by_cases hemp: ((AWU j).filter fun p=>w∈p.1).card=0
         · rw [hemp];exact Nat.zero_le _
         · obtain ⟨p,hp⟩:=card_pos.mp (Nat.pos_of_ne_zero hemp)
           obtain ⟨hpAWU,hwp⟩:=_mf hp
           obtain ⟨hpA,hpj,hc1⟩:=_mf hpAWU
           have _h195: ((AWU j).filter fun q=>w∈q.1).card=1:=by as_aux_lemma =>
             have hsub: ((AWU j).filter fun q=>w∈q.1)⊆{p}:=fun q hq=>by
               rw [mem_singleton];by_contra hne
               exact _dl ((hA.2 q (_mf (_mf hq).1).1 p hpA hne).2
                 ((_mf (_mf hq).1).2.1.trans hpj.symm)) (_mf hq).2 hwp
             exact le_antisymm ((_clc hsub).trans (by simp)) (Nat.pos_of_ne_zero hemp)
           have hsl_pos: 0<slw:=by as_aux_lemma =>
             have h1': 1<=(AWUw w).card:=Finset.one_le_card.mpr ⟨p,_mfr ⟨hpA,hpj▸hjU0,hwp,hc1⟩⟩; clear * - h1' hslw; omega
           have hbw:=bit_mask3 (decide (i0∈used c A w)) (decide (i1∈used c A w)) (decide (i2∈used c A w))
           have hbit_u: bit (uMask w) c_idx=true:=by as_aux_lemma =>
             have hj_in: j∈used c A w:=mem_union_right _ (mem_pc.mpr ⟨p,hpA,hwp,hpj⟩)
             rcases hcj with ⟨hk,hj⟩ | ⟨hk,hj⟩ | ⟨hk,hj⟩ <;> rw [hj] at hj_in <;> rw [hk]
             · rw [hbw.2.1];exact decide_eq_true hj_in
             · rw [hbw.2.2.1];exact decide_eq_true hj_in
             · rw [hbw.2.2.2];exact decide_eq_true hj_in
           have hbit_bu: bit buw c_idx=false:=by as_aux_lemma =>
             by_contra hne
             have hbt: bit buw c_idx=true:=Bool.eq_true_of_not_eq_false hne
             obtain ⟨y,hyY,w',hw'W,hpeq⟩:=_h91 p hpA (hpj▸hjU0) hc1
             have hwx: x∉p.1:=fun hx=>by
               rcases (show x=y\/x=w' by simpa [hpeq] using hx) with h | h
               · exact hxY (h▸hyY)
               · exact hxW (h▸hw'W)
             rcases hcj with ⟨hk,hj⟩ | ⟨hk,hj⟩ | ⟨hk,hj⟩ <;> rw [hk] at hbt <;> have hpj:=hpj.trans hj
             · rcases hb0 hbt with hw | hwB
               · have hp_ne: p≠(({x,w0}: B),i0):=fun h=>hwx (h▸by simp)
                 exact _dl ((hA.2 p hpA _ hp0 hp_ne).2 hpj) hwp (by rw [hw];simp)
               · exact _dl ((hA.1 p hpA).2 B0 (hB0c.trans hpj.symm)) hwB hwp
             · rcases hb1 hbt with hw | hwB
               · have hp_ne: p≠(({x,w1}: B),i1):=fun h=>hwx (h▸by simp)
                 exact _dl ((hA.2 p hpA _ hp1 hp_ne).2 hpj) hwp (by rw [hw];simp)
               · exact _dl ((hA.1 p hpA).2 B1 (hB1c.trans hpj.symm)) hwB hwp
             · exact _dl ((hA.1 p hpA).2 Tx (hTxc.trans hpj.symm)) (hb2 hbt) hwp
           rw [_h195,show (0<slw&&!bit buw c_idx&&bit (uMask w) c_idx)=true by simp [hsl_pos,hbit_bu,hbit_u]];decide
       have hpart_j: (AWU j).card = ∑ w∈W,((AWU j).filter fun p=>w∈p.1).card:=by as_aux_lemma =>
         have hpt: ∀ p∈AWU j,(p.1∩W).card=1:=fun p hp=>by
           obtain ⟨y,hyY,w,hwW,hpeq⟩:=_h91 p (_mf hp).1 ((_mf hp).2.1▸hjU0) (_mf hp).2.2
           have: p.1∩W={w}:=by as_aux_lemma =>
             ext v;simp only [mem_inter,mem_singleton,hpeq,mem_insert];constructor
             · rintro ⟨rfl | rfl,hvW⟩
               · exact (_dl _h5 hyY hvW).elim
               · rfl
             · rintro rfl;exact ⟨Or.inr rfl,hwW⟩
           rw [this,card_singleton]
         calc (AWU j).card = ∑ p∈AWU j,(p.1∩W).card:=by rw [sum_congr rfl hpt,sum_const,smul_eq_mul,mul_one]
           _ = ∑ p∈AWU j,∑ w∈W,if w∈p.1 then 1 else 0:=sum_congr rfl fun p _=>b13_inter_card_eq_sum _ _
           _ = ∑ w∈W,∑ p∈AWU j,if w∈p.1 then 1 else 0:=sum_comm
           _ = ∑ w∈W,((AWU j).filter fun p=>w∈p.1).card:=sum_congr rfl fun w _=>(b13_filter_card_eq_sum _ _).symm
       have _h158: ∑ w∈W,((AWU j).filter fun p=>w∈p.1).card =
           ((AWU j).filter fun p=>w0∈p.1).card+((AWU j).filter fun p=>w1∈p.1).card +
           ((AWU j).filter fun p=>w2∈p.1).card+((AWU j).filter fun p=>w3∈p.1).card +
           ((AWU j).filter fun p=>w4∈p.1).card:=by as_aux_lemma =>
         simp only [W,sum_insert (show w0∉({w1,w2,w3,w4}: B) by simp [hw01,hw02,hw03,hw04]),
           sum_insert (show w1∉({w2,w3,w4}: B) by simp [hw12,hw13,hw14]),
           sum_insert (show w2∉({w3,w4}: B) by simp [hw23,hw24]),
           sum_insert (show w3∉({w4}: B) by simp [hw34]),sum_singleton];ac_rfl
       have h0:=hstep w0 sl0 bu0 (by simp [W]) hsl0 (fun _=>Or.inl rfl)
         (fun h=>Or.inr (of_decide_eq_true (_h0.2.1▸_h22.2.1▸h)))
         (fun h=>by rw [_h22.2.2] at h;exact Bool.false_ne_true h |>.elim)
       have h1:=hstep w1 sl1 bu1 (by simp [W]) hsl1
         (fun h=>Or.inr (of_decide_eq_true (_h1.2.2.1▸_h21.1▸h)))
         (fun _=>Or.inl rfl)
         (fun h=>by rw [_h21.2.2] at h;exact Bool.false_ne_true h |>.elim)
       have h2:=hstep w2 sl2 bu2 (by simp [W]) hsl2
         (fun h=>Or.inr (of_decide_eq_true (_h1.2.2.2.1▸_h19.1▸h)))
         (fun h=>Or.inr (of_decide_eq_true (_h0.2.2.2.1▸_h19.2.1▸h)))
         (fun _=>by rw [_h6];simp)
       have h3:=hstep w3 sl3 bu3 (by simp [W]) hsl3
         (fun h=>Or.inr (of_decide_eq_true (_h1.2.2.2.2.1▸_h18.1▸h)))
         (fun h=>Or.inr (of_decide_eq_true (_h0.2.2.2.2.1▸_h18.2.1▸h)))
         (fun _=>by rw [_h6];simp)
       have h4:=hstep w4 sl4 bu4 (by simp [W]) hsl4
         (fun h=>Or.inr (of_decide_eq_true (_h1.2.2.2.2.2▸_h15.1▸h)))
         (fun h=>Or.inr (of_decide_eq_true (_h0.2.2.2.2.2▸_h15.2.1▸h)))
         (fun h=>by rw [_h15.2.2] at h;exact Bool.false_ne_true h |>.elim)
       exact ax_sum5 hpart_j _h158 h0 h1 h2 h3 h4
     have haCap0:=_h44 0 i0 (Or.inl ⟨rfl,rfl⟩)
     have haCap1:=_h44 1 i1 (Or.inr (Or.inl ⟨rfl,rfl⟩))
     have haCap2:=_h44 2 i2 (Or.inr (Or.inr ⟨rfl,rfl⟩))
     have _h67: ∀ j: I,(Y.filter fun y=>j∈used c A y).card<=tY_ex j+(AWU j).card+2*(AYU j).card:=by as_aux_lemma =>
       intro j
       let S_T:=(cblk c j).biUnion fun T=>T.1∩Y
       let S_W:=(AWU j).biUnion fun p=>p.1∩Y
       let S_Y:=(AYU j).biUnion fun p=>p.1∩Y
       have hsub: (Y.filter fun y=>j∈used c A y)⊆S_T∪(S_W∪S_Y):=by as_aux_lemma =>
         intro y hy
         obtain ⟨hyY,hjy⟩:=_mf hy
         rcases _mu hjy with ht | hp
         · obtain ⟨T,hyT,hTc⟩:=mem_tc.mp ht
           exact mem_union_left _ (mem_biUnion.mpr ⟨T,_mfr ⟨mem_attach _ _,hTc⟩,_mir ⟨hyT,hyY⟩⟩)
         · obtain ⟨p,hpA,hyp,hpj⟩:=mem_pc.mp hp
           have hge1: 1<=(p.1∩Y).card:=Finset.one_le_card.mpr ⟨y,_mir ⟨hyp,hyY⟩⟩
           have hle2: (p.1∩Y).card<=2:=(_clc inter_subset_left).trans (le_of_eq (pair2 (hA.1 p hpA).1))
           rcases (show (p.1∩Y).card=1\/(p.1∩Y).card=2 by clear * - hge1 hle2; omega) with h1 | h2
           · exact mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨p,_mfr ⟨hpA,hpj,h1⟩,_mir ⟨hyp,hyY⟩⟩))
           · exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨p,_mfr ⟨hpA,hpj,h2⟩,_mir ⟨hyp,hyY⟩⟩))
       have h1: S_T.card<=tY_ex j:=card_biUnion_le
       have h2: S_W.card<=(AWU j).card:=card_biUnion_le.trans (by rw [sum_congr rfl fun p hp=>(_mf hp).2.2,sum_const,smul_eq_mul,mul_one])
       have h3: S_Y.card<=2*(AYU j).card:=card_biUnion_le.trans (by rw [sum_congr rfl fun p hp=>(_mf hp).2.2,sum_const,smul_eq_mul,mul_comm])
       have hc':=(_clc hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
       clear * - hc' h1 h2 h3; omega
     have hcu0:=_h67 i0;have hcu1:=_h67 i1;have hcu2:=_h67 i2
     have hqNeed_le :
         (if !bit csz2 0&&t0+aCap0<req 0 (if bit bm 0 then 6 else 0) then (req 0 (if bit bm 0 then 6 else 0) - t0 - aCap0+1) / 2 else 0) +
         (if !bit csz2 1&&t1+aCap1<req 1 (if bit bm 1 then 6 else 0) then (req 1 (if bit bm 1 then 6 else 0) - t1 - aCap1+1) / 2 else 0) +
         (if !bit csz2 2&&aCap2<req 2 0 then (req 2 0 - aCap2+1) / 2 else 0)<=AYU_all.card:=by as_aux_lemma =>
       have hq0: (if !bit csz2 0&&t0+aCap0<req 0 (if bit bm 0 then 6 else 0) then (req 0 (if bit bm 0 then 6 else 0) - t0 - aCap0+1) / 2 else 0)<=(AYU i0).card:=by as_aux_lemma =>
         refine ax_need fun h=>?_
         · simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
           have hc1: csz c i0=1:=by have h0':=hpos i0;have hno: ¬ 2<=csz c i0:=of_decide_eq_false (_h7.2.1▸h.1); clear * - h0' hno; omega
           have heq: cblk c i0={B0}:=by as_aux_lemma =>
             obtain ⟨Z,hZ⟩:=card_eq_one.mp hc1
             have:=mem_singleton.mp (by rw [← hZ];exact _mfr ⟨mem_attach _ _,hB0c⟩);rw [hZ,this]
           have ht_eq: tY_ex i0=t0:=by unfold tY_ex;rw [heq,sum_singleton]
           exact ax_q hcov0_le hcu0 ht_eq haCap0 h.2
       have hq1: (if !bit csz2 1&&t1+aCap1<req 1 (if bit bm 1 then 6 else 0) then (req 1 (if bit bm 1 then 6 else 0) - t1 - aCap1+1) / 2 else 0)<=(AYU i1).card:=by as_aux_lemma =>
         refine ax_need fun h=>?_
         · simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
           have hc1: csz c i1=1:=by have h0':=hpos i1;have hno: ¬ 2<=csz c i1:=of_decide_eq_false (_h7.2.2.1▸h.1); clear * - h0' hno; omega
           have heq: cblk c i1={B1}:=by as_aux_lemma =>
             obtain ⟨Z,hZ⟩:=card_eq_one.mp hc1
             have:=mem_singleton.mp (by rw [← hZ];exact _mfr ⟨mem_attach _ _,hB1c⟩);rw [hZ,this]
           have ht_eq: tY_ex i1=t1:=by unfold tY_ex;rw [heq,sum_singleton]
           exact ax_q hcov1_le hcu1 ht_eq haCap1 h.2
       have hq2: (if !bit csz2 2&&aCap2<req 2 0 then (req 2 0 - aCap2+1) / 2 else 0)<=(AYU i2).card:=by as_aux_lemma =>
         refine ax_need fun h=>?_
         · simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
           have hc1: csz c i2=1:=by have h0':=hpos i2;have hno: ¬ 2<=csz c i2:=of_decide_eq_false (_h7.2.2.2▸h.1); clear * - h0' hno; omega
           have heq: cblk c i2={Tx}:=by as_aux_lemma =>
             obtain ⟨Z,hZ⟩:=card_eq_one.mp hc1
             have:=mem_singleton.mp (by rw [← hZ];exact _mfr ⟨mem_attach _ _,hTxc⟩);rw [hZ,this]
           have hTxY: Tx.1∩Y = ∅:=by as_aux_lemma =>
             ext v;simp only [mem_inter,_h6,mem_insert,mem_singleton,notMem_empty,iff_false]
             rintro ⟨rfl | rfl | rfl,hvY⟩
             · exact hxY hvY
             · exact _dl _h5 hvY (by simp [W])
             · exact _dl _h5 hvY (by simp [W])
           have ht_eq: tY_ex i2=0:=by unfold tY_ex;rw [heq,sum_singleton,hTxY,card_empty]
           exact ax_q2 hcov2_le hcu2 ht_eq haCap2 h.2
       clear * - hq0 hq1 hq2 hAYU_split; rw [hAYU_split]; exact Nat.add_le_add (Nat.add_le_add hq0 hq1) hq2
     have _h165: pop3 u0+p0<=(used c A w0).card/\pop3 u1+p1<=(used c A w1).card /\
         pop3 u2+p2<=(used c A w2).card/\pop3 u3+p3<=(used c A w3).card /\
         pop3 u4+p4<=(used c A w4).card:=by
       refine ⟨?_,?_,hs2.2.2.2.1,hs3.2.2.2.1,hs4.2.2.2.1⟩
       · have h0': pop3 u0+mf0<=(used c A w0).card:=hs0.2.2.2.1; have h2': p0<=2:=hv0.1.trans (mp0_ba1_le_2 _ _); dsimp only [mf0] at h0'; clear * - h0' h2'; split_ifs at h0' <;> omega
       · have h1': pop3 u1+mf1<=(used c A w1).card:=hs1.2.2.2.1; have h2': p1<=2:=hv1.1.trans (mp0_ba1_le_2 _ _); dsimp only [mf1] at h1'; clear * - h1' h2'; split_ifs at h1' <;> omega
     refine ⟨_h154.1,_h165,?_⟩
     have hsp72 : sp ≤ 72 := _h37.trans _h175
     have hT7 : 7 ≤ maxT2 := by clear * - hR_lo hTriples_ge hT_le_maxT2; generalize maxT2 = _mt at hT_le_maxT2 ⊢; generalize exT = _ex at hTriples_ge; omega
     have hTex : 3 + exT ≤ maxT2 := by clear * - hR_lo hTriples_ge hT_le_maxT2; generalize maxT2 = _mt at hT_le_maxT2 ⊢; generalize exT = _ex at hTriples_ge ⊢; omega
     have hR4 : 4 ≤ maxR2 := hR_lo.trans _h109
     have hused15 : c2 t0+c2 t1+(c2 t2_0+c2 t2_1+c2 t2_2)+dpv ≤ 15 := by
       clear * - hpair_Y_e0; generalize dpv = _dp at hpair_Y_e0 ⊢
       generalize t2_0 = _t20 at hpair_Y_e0 ⊢; generalize t2_1 = _t21 at hpair_Y_e0 ⊢; generalize t2_2 = _t22 at hpair_Y_e0 ⊢; omega
     have htt_cov : (t0+t1+t2_0+t2_1+t2_2)+(max (req 0 (if bit bm 0 then 6 else 0)) (t0+t2_0)+max (req 1 (if bit bm 1 then 6 else 0)) (t1+t2_1)+max (req 2 0) t2_2) ≤ 12+P - eRYW := by
       exact ax_tt htY_ge_tt hcov0_le hcov1_le hcov2_le hhb_exact
     have h2cov : 2*(max (req 0 (if bit bm 0 then 6 else 0)) (t0+t2_0)+max (req 1 (if bit bm 1 then 6 else 0)) (t1+t2_1)+max (req 2 0) t2_2) ≤ (12+P - eRYW)+sA+2*(15 - (c2 t0+c2 t1+(c2 t2_0+c2 t2_1+c2 t2_2)+dpv)) := by
       exact ax_2cov hcov0_le hcov1_le hcov2_le hcu0 hcu1 hcu2 hhb_exact (le_min hAWU_sum_totSl (Nat.add_le_add (Nat.add_le_add haCap0 haCap1) haCap2)) hAYU_split hpair_Y_e0
     have hqNeed15 :
         (if !bit csz2 0&&t0+aCap0<req 0 (if bit bm 0 then 6 else 0) then (req 0 (if bit bm 0 then 6 else 0) - t0 - aCap0+1) / 2 else 0) +
         (if !bit csz2 1&&t1+aCap1<req 1 (if bit bm 1 then 6 else 0) then (req 1 (if bit bm 1 then 6 else 0) - t1 - aCap1+1) / 2 else 0) +
         (if !bit csz2 2&&aCap2<req 2 0 then (req 2 0 - aCap2+1) / 2 else 0) ≤ 15 - (c2 t0+c2 t1+(c2 t2_0+c2 t2_1+c2 t2_2)+dpv) := by
       exact ax_need15 hqNeed_le hpair_Y_e0
     exact @cU_eq_true m0 m1 ew badE bm csz2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 t0 t1 ⟨hokU, hokE, hsp72, hT7, hTex, hR4, _h172.1, _h172.2, _h171.1, _h171.2,
       hused15, hc0_6, hc1_6, hc2_6, htt_cov, h2cov, hqNeed15⟩
   have _h53: pop3 bu0=1+b2n (bit m1 0)/\pop3 bu1=1+b2n (bit m0 1) /\
       pop3 bu2=1+b2n (bit m0 2)+b2n (bit m1 2) /\
       pop3 bu3=1+b2n (bit m0 3)+b2n (bit m1 3) /\
       pop3 bu4=b2n (bit m0 4)+b2n (bit m1 4):=by as_aux_lemma =>
     refine ⟨?_,?_,?_,?_,?_⟩
     · unfold pop3;rw [_h22.1,_h22.2.1,_h22.2.2];simp [b2n]
     · unfold pop3;rw [_h21.1,_h21.2.1,_h21.2.2]; clear * -; simp [b2n]; omega
     · unfold pop3;rw [_h19.1,_h19.2.1,_h19.2.2]; clear * -; simp [b2n]; omega
     · unfold pop3;rw [_h18.1,_h18.2.1,_h18.2.2]; clear * -; simp [b2n]; omega
     · unfold pop3;rw [_h15.1,_h15.2.1,_h15.2.2];simp [b2n]
   have _h140': p0+p1+p2+p3+p4<=16:=by as_aux_lemma =>
     have hpf4: ∀ f∈F0,(A.filter fun p=>p.2=f/\(p.1∩Y).card=1).card<=4:=fun f hf=>by
       have _h75: ((A.filter fun p=>p.2=f/\(p.1∩Y).card=1): Set Entry).PairwiseDisjoint (fun p=>p.1):=by as_aux_lemma =>
         intro p hp q hq hpq;exact (hA.2 p (_mf hp).1 q (_mf hq).1 hpq).2
           ((_mf hp).2.1.trans (_mf hq).2.1.symm)
       obtain ⟨T,hT⟩:=card_pos.mp (hpos f)
       have hTc: c T=f:=(_mf hT).2
       have hdisj_T: Disjoint ((A.filter fun p=>p.2=f/\(p.1∩Y).card=1).biUnion fun p=>p.1) T.1:=by as_aux_lemma =>
         rw [disjoint_left];intro v h1 h2;obtain ⟨p,hp,hvp⟩:=mem_biUnion.mp h1
         exact _dl ((hA.1 p (_mf hp).1).2 T (hTc.trans (_mf hp).2.1.symm)) h2 hvp
       have hnotx: x∉((A.filter fun p=>p.2=f/\(p.1∩Y).card=1).biUnion fun p=>p.1)∪T.1:=by as_aux_lemma =>
         intro hx;rcases _mu hx with h1 | h2
         · obtain ⟨p,hp,hxp⟩:=mem_biUnion.mp h1
           exact (_ms hf).2 (by rw [← _h16];exact mem_union_right _ (mem_pc.mpr ⟨p,(_mf hp).1,hxp,(_mf hp).2.1⟩))
         · exact (_ms hf).2 (by rw [← _h16];exact mem_union_left _ (mem_tc.mpr ⟨T,h2,hTc⟩))
       have hcard_u: ((A.filter fun p=>p.2=f/\(p.1∩Y).card=1).biUnion fun p=>p.1).card =
           2*(A.filter fun p=>p.2=f/\(p.1∩Y).card=1).card:=by as_aux_lemma =>
         rw [card_biUnion _h75,sum_congr rfl fun p hp=>pair2 (hA.1 p (_mf hp).1).1,sum_const,smul_eq_mul,mul_comm]
       have hsub: (((A.filter fun p=>p.2=f/\(p.1∩Y).card=1).biUnion fun p=>p.1)∪T.1)⊆(univ: Finset V).erase x :=
         fun v hv=>mem_erase.mpr ⟨fun h=>hnotx (h▸hv),mem_univ v⟩
       have hc11:=_clc hsub
       rw [_cud hdisj_T,hcard_u,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] at hc11
       have h3: 3<=T.1.card:=(_mf T.2).2; clear * - hc11 h3; omega
     have h1:=hpf4 f1 (hmemF f1 (by simp));have h2:=hpf4 f2 (hmemF f2 (by simp))
     have h3:=hpf4 f3 (hmemF f3 (by simp));have h4:=hpf4 f4 (hmemF f4 (by simp))
     clear * - h1 h2 h3 h4 _h129; omega
   have _h92: 39+(3 - pop5 m0+(3 - pop5 m1)) +
       (r0+pop3 u0+p0+(r0 - degW ew 0))+(r1+pop3 u1+p1+(r1 - degW ew 1)) +
       (r2+pop3 u2+p2+(r2 - degW ew 2))+(r3+pop3 u3+p3+(r3 - degW ew 3)) +
       (r4+pop3 u4+p4+(r4 - degW ew 4))<=100:=by as_aux_lemma =>
     have h100:=sum_rdeg_add_used_le_100 hL hM hc hA
     have _h139: ∑ v: V,(rdeg M A v+(used c A v).card) =
         (rdeg M A x+(used c A x).card)+(∑ y∈Y,(rdeg M A y+(used c A y).card)) +
         (∑ w∈W,(rdeg M A w+(used c A w).card)):=by
       rw [← hpart,sum_insert (by simp [hxY,hxW]),sum_union _h5]; clear * -; omega
     have hY_r: 6+((r0 - degW ew 0)+(r1 - degW ew 1)+(r2 - degW ew 2)+(r3 - degW ew 3)+(r4 - degW ew 4)) <= ∑ y∈Y,rdeg M A y:=by as_aux_lemma =>
       have h1: ∑ y∈Y,rdeg M A y=(∑ y∈Y,(rdeg M A y - 1))+6:=by as_aux_lemma =>
         have hpt: ∀ y∈Y,rdeg M A y=(rdeg M A y - 1)+1:=fun y hy=>by
           have h1': 1<=rdeg M A y:=Finset.one_le_card.mpr ⟨({x,y}: B),_mfr ⟨mem_nb.mp hy,by simp⟩⟩; clear * - h1'; omega
         rw [sum_congr rfl hpt,sum_add_distrib,sum_const,smul_eq_mul,hY6,mul_one]
       have hY_le: ∀ y∈Y,(nb E y∩W).card<=rdeg M A y - 1:=fun y hyY=>by
         rw [← _h14 y]
         have hx_in: x∈nb E y:=by rw [mem_nb,Finset.pair_comm];exact mem_nb.mp hyY
         have:=_clc (insert_subset hx_in inter_subset_left: insert x (nb E y∩W)⊆nb E y)
         rw [_cin (fun h=>hxW (_mi h).2)] at this; clear * - this; omega
       have h0:=_h2 w0 (by simp [W]);rw [← _h47] at h0
       have h1':=_h2 w1 (by simp [W]);rw [← _h46] at h1'
       have h2:=_h2 w2 (by simp [W]);rw [← _h36] at h2
       have h3:=_h2 w3 (by simp [W]);rw [← _h35] at h3
       have h4:=_h2 w4 (by simp [W]);rw [← _h34] at h4
       have hsum:=sum_le_sum hY_le;clear * - h1 hsum hsum_WY hW_nw_sum h0 h1' h2 h3 h4 hr_le;omega
     have _h137: 24+(3 - pop5 m0+(3 - pop5 m1)) <= ∑ y∈Y,(used c A y).card:=by as_aux_lemma =>
       have hpt: ∀ y∈Y,4+(used c A y∩{i0,i1}).card<=(used c A y).card:=fun y hyY=>by
         have hdisj: Disjoint F0 (used c A y∩{i0,i1}):=by as_aux_lemma =>
           rw [disjoint_left];intro col h1 h2
           exact (_ms h1).2 (by rcases (show col=i0\/col=i1 by simpa using (_mi h2).2) with rfl | rfl <;> simp [U0])
         have:=_clc (union_subset (_h30 y hyY) inter_subset_left: F0∪(used c A y∩{i0,i1})⊆used c A y)
         rw [_cud hdisj,hF0_4] at this;exact this
       have _h143: (3 - pop5 m0)+(3 - pop5 m1) <= ∑ y∈Y,(used c A y∩{i0,i1}).card:=by as_aux_lemma =>
         have _h70: ∑ y∈Y,(used c A y∩{i0,i1}).card =
             (Y.filter fun y=>i0∈used c A y).card+(Y.filter fun y=>i1∈used c A y).card:=by as_aux_lemma =>
           calc ∑ y∈Y,(used c A y∩{i0,i1}).card
               = ∑ y∈Y,((if i0∈used c A y then 1 else 0)+(if i1∈used c A y then 1 else 0)) :=
                 sum_congr rfl fun y _=>by
                   by_cases h0: i0∈used c A y <;> by_cases h1: i1∈used c A y
                   · have: used c A y∩{i0,i1} = {i0,i1}:=by ext j;simp;rintro (rfl | rfl) <;> assumption
                     rw [this,card_pair hi01];simp [h0,h1]
                   · have: used c A y∩{i0,i1} = {i0}:=by as_aux_lemma =>
                       ext j;simp only [mem_inter,mem_insert,mem_singleton];constructor
                       · rintro ⟨hj,rfl | rfl⟩
                         · rfl
                         · exact (h1 hj).elim
                       · rintro rfl;exact ⟨h0,Or.inl rfl⟩
                     rw [this,card_singleton];simp [h0,h1]
                   · have: used c A y∩{i0,i1} = {i1}:=by as_aux_lemma =>
                       ext j;simp only [mem_inter,mem_insert,mem_singleton];constructor
                       · rintro ⟨hj,rfl | rfl⟩
                         · exact (h0 hj).elim
                         · rfl
                       · rintro rfl;exact ⟨h1,Or.inr rfl⟩
                     rw [this,card_singleton];simp [h0,h1]
                   · have: used c A y∩{i0,i1} = ∅:=by as_aux_lemma =>
                       ext j;simp only [mem_inter,mem_insert,mem_singleton,notMem_empty,iff_false]
                       rintro ⟨hj,rfl | rfl⟩;exact h0 hj;exact h1 hj
                     rw [this,card_empty];simp [h0,h1]
             _=_:=by rw [sum_add_distrib,← sum_filter,← sum_filter,card_eq_sum_ones,card_eq_sum_ones]
         rw [_h70]
         have h0: 3 - pop5 m0<=(Y.filter fun y=>i0∈used c A y).card:=by as_aux_lemma =>
           have hsub: B0.1∩Y⊆Y.filter fun y=>i0∈used c A y:=fun y hy =>
             _mfr ⟨(_mi hy).2,mem_union_left _ (mem_tc.mpr ⟨B0,(_mi hy).1,hB0c⟩)⟩
           have h3: 3<=B0.1.card:=(_mf B0.2).2;have ht:=hB_t B0 hxB0
           have hc':=_clc hsub;clear * - h3 ht hc' hpop0;omega
         have h1: 3 - pop5 m1<=(Y.filter fun y=>i1∈used c A y).card:=by as_aux_lemma =>
           have hsub: B1.1∩Y⊆Y.filter fun y=>i1∈used c A y:=fun y hy =>
             _mfr ⟨(_mi hy).2,mem_union_left _ (mem_tc.mpr ⟨B1,(_mi hy).1,hB1c⟩)⟩
           have h3: 3<=B1.1.card:=(_mf B1.2).2;have ht:=hB_t B1 hxB1
           have hc':=_clc hsub;clear * - h3 ht hc' hpop1;omega
         clear * - h0 h1;omega
       have hsum:=sum_le_sum hpt;rw [sum_add_distrib,sum_const,smul_eq_mul,hY6] at hsum;clear * - hsum _h143;omega
     have _h158: ∑ w∈W,(rdeg M A w+(used c A w).card) =
         (rdeg M A w0+(used c A w0).card)+(rdeg M A w1+(used c A w1).card) +
         (rdeg M A w2+(used c A w2).card)+(rdeg M A w3+(used c A w3).card) +
         (rdeg M A w4+(used c A w4).card):=by as_aux_lemma =>
       simp only [W,sum_insert (show w0∉({w1,w2,w3,w4}: B) by simp [hw01,hw02,hw03,hw04]),
         sum_insert (show w1∉({w2,w3,w4}: B) by simp [hw12,hw13,hw14]),
         sum_insert (show w2∉({w3,w4}: B) by simp [hw23,hw24]),
         sum_insert (show w3∉({w4}: B) by simp [hw34]),sum_singleton];ac_rfl
     have hY_tot: ∑ y∈Y,(rdeg M A y+(used c A y).card) =
         (∑ y∈Y,rdeg M A y)+(∑ y∈Y,(used c A y).card):=sum_add_distrib
     have huu:=hcU.2.1;rw [sum_add_distrib] at _h139
     clear * - h100 _h139 hrx hux3 hY_r _h137 hY_tot _h158 hr_le huu;omega
   have htie_m: pop5 m0=pop5 m1->score5 m0<=score5 m1:=by as_aux_lemma =>
     intro heq
     unfold score5
     rw [_h1.2.1,_h1.2.2.1,_h1.2.2.2.1,_h1.2.2.2.2.1,_h1.2.2.2.2.2,
         _h0.2.1,_h0.2.2.1,_h0.2.2.2.1,_h0.2.2.2.2.1,_h0.2.2.2.2.2]
     exact htie (by rw [← hpop0,← hpop1];exact heq)
   by_cases hsame :
       (bit csz2 0 = true →
         B13Diff.bT2_ex (B13Diff.wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 0 (m0 + (if bit m0 0 then 0 else 1))) badE =
         bT2 (B13Diff.wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 0 (m0 + (if bit m0 0 then 0 else 1))) badE) ∧
       (bit csz2 1 = true →
         B13Diff.bT2_ex (B13Diff.wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 1 (m1 + (if bit m1 1 then 0 else 2))) badE =
         bT2 (B13Diff.wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 1 (m1 + (if bit m1 1 then 0 else 2))) badE)
   · have hcU_old : cU m0 m1 ew badE bm csz2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 = true := by
       rw [← B13Diff.cU_ex_eq_cU_of hsame.1 hsame.2]; exact hcU.2.2
     have htrue:=cutm_ew hCutm hDp hew _h4.1 _h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _h155 _h140'
       hv0.1 hv1.1 hv2.1 hv3.1 hv4.1
       _h116.1 _h116.2.1 _h116.2.2.1 _h116.2.2.2.1 _h116.2.2.2.2
       (by rw [_h53.1];exact hv0.2) (by rw [_h53.2.1];exact hv1.2)
       (by rw [_h53.2.2.1];exact hv2.2) (by rw [_h53.2.2.2.1];exact hv3.2)
       (by rw [_h53.2.2.2.2];exact hv4.2)
       hcU.1 _h92 _h59.1 _h7.1 _h180
       _h97.1 _h96.1 _h73.1 _h72.1 _h95.1 hcU_old
     have hfalse:=cmcf hG1 hG2 hG3 hG4 _h120 _h0.1
       (by rw [_h0.2.2.1];exact decide_eq_false hw1B1)
       (fun h=>by
         rw [_h1.2.2.2.1] at h
         rw [_h0.2.2.2.2.1]
         exact decide_eq_false (hw3B1 (of_decide_eq_false h)))
       _h152 _h117 _h145 htie_m _h179
       (hv0.1.trans (mp0_ba1_le_2 _ _)) (hv1.1.trans (mp0_ba1_le_2 _ _))
     rw [hfalse] at htrue
     exact Bool.false_ne_true htrue
   · have hdiff :
         (bit csz2 0 = true ∧
           B13Diff.bT2_ex (B13Diff.wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 0 (m0 + (if bit m0 0 then 0 else 1))) badE ≠
           bT2 (B13Diff.wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 0 (m0 + (if bit m0 0 then 0 else 1))) badE) ∨
         (bit csz2 1 = true ∧
           B13Diff.bT2_ex (B13Diff.wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 1 (m1 + (if bit m1 1 then 0 else 2))) badE ≠
           bT2 (B13Diff.wmOf m0 m1 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 1 (m1 + (if bit m1 1 then 0 else 2))) badE) := by
       by_contra hnd; push_neg at hnd; exact hsame hnd
     have htrue:=cutm_ew_diff hCutmDiff hDp hew _h4.1 _h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _h155 _h140'
       hv0.1 hv1.1 hv2.1 hv3.1 hv4.1
       _h116.1 _h116.2.1 _h116.2.2.1 _h116.2.2.2.1 _h116.2.2.2.2
       (by rw [_h53.1];exact hv0.2) (by rw [_h53.2.1];exact hv1.2)
       (by rw [_h53.2.2.1];exact hv2.2) (by rw [_h53.2.2.2.1];exact hv3.2)
       (by rw [_h53.2.2.2.2];exact hv4.2)
       hcU.1 _h92 _h59.1 _h7.1 _h180
       _h97.1 _h96.1 _h73.1 _h72.1 _h95.1 hcU.2.2 hdiff
     have hfalse:=cmcf_diff hGD1 hGD2 _h120 _h0.1
       (by rw [_h0.2.2.1];exact decide_eq_false hw1B1)
       (fun h=>by
         rw [_h1.2.2.2.1] at h
         rw [_h0.2.2.2.2.1]
         exact decide_eq_false (hw3B1 (of_decide_eq_false h)))
       _h152 _h117 _h145 htie_m _h179
       (hv0.1.trans (mp0_ba1_le_2 _ _)) (hv1.1.trans (mp0_ba1_le_2 _ _))
     rw [hfalse] at htrue
     exact Bool.false_ne_true htrue
end B13C
namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1
open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1

def H1 : Prop := B13Diff.CutmDiffProp
def H2 : Prop := B13Diff.GDiff1
def H3 : Prop := B13Diff.GDiff2

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1.H3 := by
 intro hCutmDiff hGD1 hGD2 hSound hDp L M hL hM _h9 hno6 c hc hbal hpos hr6 hno63 A hA hmin x hrx hac htd hq0 hAY_no ⟨hG1, hG2, hG3, hG4⟩
 let Y:=nb (remaining M A) x
 have hY6 : Y.card=6:=(nb_card (fun e he=>pair2 (mem_sdiff.mp he).1) x).trans hrx
 have hxY : x∉Y:=fun hx=>mem_pair_ne (mem_sdiff.mp (mem_nb.mp hx)).1 rfl
 obtain ⟨q0,q1,hq01,hqeq⟩:=card_eq_two.mp hac
 have hq0_ai : q0∈ai A x:=by rw [hqeq];simp
 have hq1_ai : q1∈ai A x:=by rw [hqeq];simp
 have hq0A : q0∈A:=(mem_filter.mp hq0_ai).1
 have hq1A : q1∈A:=(mem_filter.mp hq1_ai).1
 have hxq0 : x∈q0.1:=(mem_filter.mp hq0_ai).2
 have hxq1 : x∈q1.1:=(mem_filter.mp hq1_ai).2
 obtain ⟨w0,hw0x,hq0_1⟩:=ends (pair2 (hA.1 q0 hq0A).1) hxq0
 obtain ⟨w1,hw1x,hq1_1⟩:=ends (pair2 (hA.1 q1 hq1A).1) hxq1
 let i0:=q0.2;let i1:=q1.2
 have hp0 : (({x,w0} : B),i0)∈A:=(Prod.ext hq0_1.symm rfl : ({x,w0},i0)=q0)▸hq0A
 have hp1 : (({x,w1} : B),i1)∈A:=(Prod.ext hq1_1.symm rfl : ({x,w1},i1)=q1)▸hq1A
 have hi01 : i0≠i1:=fun h=>disjoint_left.mp ((hA.2 q0 hq0A q1 hq1A hq01).2 h) hxq0 hxq1
 have hw01 : w0≠w1:=fun h=>(hA.2 q0 hq0A q1 hq1A hq01).1 (by rw [hq0_1,hq1_1,h])
 have hti1 : (ti (M:=M) x).card=1:=by rw [ti_card,htd]
 obtain ⟨Tx,hTx_uni⟩:=card_eq_one.mp hti1
 have hTx_mem : Tx∈ti (M:=M) x:=(by rw [hTx_uni];simp)
 have hxTx : x∈Tx.1:=(mem_filter.mp hTx_mem).2
 have hTx3 : Tx.1.card=3:=by
   have hge3 : 3<=Tx.1.card:=(mem_filter.mp Tx.2).2
   have hle4 : Tx.1.card<=4:=QuadFrame.maxSize hL Tx.1 (QuadCore.subset hM (mem_filter.mp Tx.2).1)
   by_contra hne
   have h4 : Tx.1.card=4:=by omega
   have hpos4 : 1<=(M.filter fun b=>b.card=4/\x∈b).card :=
      Finset.one_le_card.mpr ⟨Tx.1,mem_filter.mpr ⟨(mem_filter.mp Tx.2).1,h4,hxTx⟩⟩
   omega
 let i2:=c Tx
 have hTxc : c Tx=i2:=rfl
 have hi02 : i0≠i2:=fun h=>disjoint_left.mp ((hA.1 _ hp0).2 Tx h.symm) hxTx (by simp)
 have hi12 : i1≠i2:=fun h=>disjoint_left.mp ((hA.1 _ hp1).2 Tx h.symm) hxTx (by simp)
 let W:=(univ : Finset V) \ insert x Y
 have hW5 : W.card=5:=by
   rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_insert_of_notMem hxY,hY6]
 have hw0W : w0∈W:=mem_sdiff.mpr ⟨mem_univ _,fun h=>by
   rcases mem_insert.mp h with rfl | hY
   · exact hw0x rfl
   · exact (mem_sdiff.mp (mem_nb.mp hY)).2 (mem_image.mpr ⟨_,hp0,rfl⟩)⟩
 have hw1W : w1∈W:=mem_sdiff.mpr ⟨mem_univ _,fun h=>by
   rcases mem_insert.mp h with rfl | hY
   · exact hw1x rfl
   · exact (mem_sdiff.mp (mem_nb.mp hY)).2 (mem_image.mpr ⟨_,hp1,rfl⟩)⟩
 have _h198 : (Tx.1.erase x).card=2:=by rw [card_erase_of_mem hxTx,hTx3]
 obtain ⟨w2,w3,hw23,hTx_er_eq⟩:=card_eq_two.mp _h198
 have _h6 : Tx.1={x,w2,w3}:=by rw [← insert_erase hxTx,hTx_er_eq]
 have _h61 : Tx.1.erase x⊆W:=fun v hv=>by
   obtain ⟨hvx,hvT⟩:=mem_erase.mp hv
   refine mem_sdiff.mpr ⟨mem_univ v,fun h=>?_⟩
   rcases mem_insert.mp h with rfl | hY
   · exact hvx rfl
   · exact E19H4Absorb7Pd9H1.lin_disj_pair_triple hL hM hvx.symm hxTx hvT (mem_sdiff.mp (mem_nb.mp hY)).1
 have _h32 : w0∉Tx.1/\w1∉Tx.1:=by
   refine ⟨fun h=>?_,fun h=>?_⟩
   · exact E19H4Absorb7Pd9H1.lin_disj_pair_triple hL hM hw0x.symm hxTx h (hA.1 _ hp0).1
   · exact E19H4Absorb7Pd9H1.lin_disj_pair_triple hL hM hw1x.symm hxTx h (hA.1 _ hp1).1
 have hw2m : w2∈Tx.1.erase x:=(by rw [hTx_er_eq];simp)
 have hw3m : w3∈Tx.1.erase x:=(by rw [hTx_er_eq];simp)
 have hw2x : w2≠x:=(mem_erase.mp hw2m).1
 have hw3x : w3≠x:=(mem_erase.mp hw3m).1
 have hw02 : w0≠w2:=fun h=>_h32.1 (h▸(mem_erase.mp hw2m).2)
 have hw03 : w0≠w3:=fun h=>_h32.1 (h▸(mem_erase.mp hw3m).2)
 have hw12 : w1≠w2:=fun h=>_h32.2 (h▸(mem_erase.mp hw2m).2)
 have hw13 : w1≠w3:=fun h=>_h32.2 (h▸(mem_erase.mp hw3m).2)
 have h4sub : ({w0,w1,w2,w3} : B)⊆W:=fun v hv=>by
   rcases (show v=w0\/v=w1\/v=w2\/v=w3 by simpa using hv) with rfl | rfl | rfl | rfl
   · exact hw0W
   · exact hw1W
   · exact _h61 hw2m
   · exact _h61 hw3m
 have h4card : ({w0,w1,w2,w3} : B).card=4:=by simp [hw01,hw02,hw03,hw12,hw13,hw23]
 have hw4_card : (W \ {w0,w1,w2,w3}).card=1:=by rw [card_sdiff_of_subset h4sub,hW5,h4card]
 obtain ⟨w4,hw4_eq⟩:=card_eq_one.mp hw4_card
 have hw4_mem : w4∈W \ {w0,w1,w2,w3}:=(by rw [hw4_eq];simp)
 obtain ⟨hw4W,hw4not⟩:=mem_sdiff.mp hw4_mem
 have hw04 : w0≠w4:=fun h=>hw4not (by simp [h])
 have hw14 : w1≠w4:=fun h=>hw4not (by simp [h])
 have hw24 : w2≠w4:=fun h=>hw4not (by simp [h])
 have hw34 : w3≠w4:=fun h=>hw4not (by simp [h])
 have hw4x : w4≠x:=fun h=>(mem_sdiff.mp hw4W).2 (by simp [h])
 have hWeq : W={w0,w1,w2,w3,w4}:=by
   have hsub : ({w0,w1,w2,w3,w4} : B)⊆W:=fun v hv=>by
     rcases (show v=w0\/v=w1\/v=w2\/v=w3\/v=w4 by simpa using hv) with rfl | rfl | rfl | rfl | rfl
     · exact hw0W
     · exact hw1W
     · exact _h61 hw2m
     · exact _h61 hw3m
     · exact hw4W
   have hc5 : ({w0,w1,w2,w3,w4} : B).card=5:=by
     simp [hw01,hw02,hw03,hw04,hw12,hw13,hw14,hw23,hw24,hw34]
   exact (eq_of_subset_of_card_le hsub (by rw [hc5,hW5])).symm
 obtain ⟨B0,hB0⟩:=card_pos.mp (hpos i0)
 obtain ⟨B1,hB1⟩:=card_pos.mp (hpos i1)
 have hB0c : c B0=i0:=(mem_filter.mp hB0).2
 have hB1c : c B1=i1:=(mem_filter.mp hB1).2
 have _h127 : ∀ (a b c d e : V),({a,b,c,d,e} : B)={b,a,c,d,e}:=fun a b c d e=>by
   rw [insert_comm a b]
 have _h78 : ∀ (a b c d e : V),({a,b,c,d,e} : B)={a,b,d,c,e}:=fun a b c d e=>by
   rw [insert_comm c d]
 have _h173 : ∀ (a b c : V),({a,b,c} : B)={a,c,b}:=fun a b c=>by
   rw [Finset.pair_comm b c]
 have hrun : ∀ (a0 a1 : V) (j0 j1 : I) (T0 T1 : ↑(Triples M)),
     a0≠a1->a0≠w2->a0≠w3->a0≠w4->a1≠w2->a1≠w3->a1≠w4 ->
     a0≠x->a1≠x->W={a0,a1,w2,w3,w4} ->
     j0≠j1->j0≠i2->j1≠i2 ->
     (({x,a0} : B),j0)∈A->(({x,a1} : B),j1)∈A ->
     c T0=j0->c T1=j1 ->
     (T0.1∩{a0,a1,w2,w3,w4}).card<=(T1.1∩{a0,a1,w2,w3,w4}).card ->
     ((T0.1∩{a0,a1,w2,w3,w4}).card=(T1.1∩{a0,a1,w2,w3,w4}).card ->
       4*b2n (decide (w4∈T0.1))+2*b2n (decide (w2∈T0.1)||decide (w3∈T0.1))+b2n (decide (a0∈T0.1)||decide (a1∈T0.1)) <=
       4*b2n (decide (w4∈T1.1))+2*b2n (decide (w2∈T1.1)||decide (w3∈T1.1))+b2n (decide (a0∈T1.1)||decide (a1∈T1.1))) ->
     False:=by
   intro a0 a1 j0 j1 T0 T1 ha01 ha02 ha03 ha04 ha12 ha13 ha14 ha0x ha1x hWe hj01 hj02 hj12 hpa0 hpa1 hT0c hT1c hle htie
   have _h201 : T0.1≠Tx.1:=fun h=>hj02 (hT0c.symm.trans (congrArg c (Subtype.ext h) |>.trans hTxc))
   have hlin0:=QuadFrame.linear hL T0.1 (QuadCore.subset hM (mem_filter.mp T0.2).1)
     Tx.1 (QuadCore.subset hM (mem_filter.mp Tx.2).1) _h201
   have hno2_0 : ∀ {u v : V},u≠v->u∈Tx.1->v∈Tx.1->u∈T0.1->v∈T0.1->False:=fun huv huT hvT hu0 hv0=>by
     have:=card_le_card (insert_subset (mem_inter.mpr ⟨hu0,huT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0,hvT⟩)))
     rw [card_pair huv] at this;omega
   have _h200 : T1.1≠Tx.1:=fun h=>hj12 (hT1c.symm.trans (congrArg c (Subtype.ext h) |>.trans hTxc))
   have hlin1:=QuadFrame.linear hL T1.1 (QuadCore.subset hM (mem_filter.mp T1.2).1)
     Tx.1 (QuadCore.subset hM (mem_filter.mp Tx.2).1) _h200
   have hno2_1 : ∀ {u v : V},u≠v->u∈Tx.1->v∈Tx.1->u∈T1.1->v∈T1.1->False:=fun huv huT hvT hu1 hv1=>by
     have:=card_le_card (insert_subset (mem_inter.mpr ⟨hu1,huT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv1,hvT⟩)))
     rw [card_pair huv] at this;omega
   have _h168 : (T0.1∩{a0,a1,w3,w2,w4}).card=(T1.1∩{a0,a1,w3,w2,w4}).card ->
       4*b2n (decide (w4∈T0.1))+2*b2n (decide (w3∈T0.1)||decide (w2∈T0.1))+b2n (decide (a0∈T0.1)||decide (a1∈T0.1)) <=
       4*b2n (decide (w4∈T1.1))+2*b2n (decide (w3∈T1.1)||decide (w2∈T1.1))+b2n (decide (a0∈T1.1)||decide (a1∈T1.1)):=by
     intro heq
     rw [← _h78 a0 a1 w2 w3 w4] at heq
     rw [Bool.or_comm (decide (w3∈T0.1)),Bool.or_comm (decide (w3∈T1.1))]
     exact htie heq
   by_cases c3 : w3∈T0.1
   · have hc2 : w2∉T0.1:=fun h=>hno2_0 hw23 (by rw [_h6];simp) (by rw [_h6];simp) h c3
     exact B13C.b13_core hDp (show B13Decide.Cny2sProp ∧ B13Decide.CutmProp from hSound).2 hCutmDiff hGD1 hGD2 hG1 hG2 hG3 hG4 hL hM hno6 hc hbal hpos hr6 hno63 hA hmin hrx hac htd
       ha01 ha03 ha02 ha04 ha13 ha12 ha14 hw23.symm hw34 hw24 ha0x ha1x hw3x hw2x hw4x
       (hWe.trans (_h78 a0 a1 w2 w3 w4)) hj01 hj02 hj12 hpa0 hpa1 (_h6.trans (_h173 x w2 w3))
       hTxc hT0c hT1c (by rw [← _h78 a0 a1 w2 w3 w4];exact hle)
       hc2 (fun h=>(h c3).elim) _h168 hAY_no
   · by_cases c2 : w2∈T0.1
     · exact B13C.b13_core hDp (show B13Decide.Cny2sProp ∧ B13Decide.CutmProp from hSound).2 hCutmDiff hGD1 hGD2 hG1 hG2 hG3 hG4 hL hM hno6 hc hbal hpos hr6 hno63 hA hmin hrx hac htd
         ha01 ha02 ha03 ha04 ha12 ha13 ha14 hw23 hw24 hw34 ha0x ha1x hw2x hw3x hw4x
         hWe hj01 hj02 hj12 hpa0 hpa1 _h6 hTxc hT0c hT1c hle c3 (fun h=>(h c2).elim) htie hAY_no
     · by_cases d3 : w3∈T1.1
       · have hd2 : w2∉T1.1:=fun h=>hno2_1 hw23 (by rw [_h6];simp) (by rw [_h6];simp) h d3
         exact B13C.b13_core hDp (show B13Decide.Cny2sProp ∧ B13Decide.CutmProp from hSound).2 hCutmDiff hGD1 hGD2 hG1 hG2 hG3 hG4 hL hM hno6 hc hbal hpos hr6 hno63 hA hmin hrx hac htd
           ha01 ha03 ha02 ha04 ha13 ha12 ha14 hw23.symm hw34 hw24 ha0x ha1x hw3x hw2x hw4x
           (hWe.trans (_h78 a0 a1 w2 w3 w4)) hj01 hj02 hj12 hpa0 hpa1 (_h6.trans (_h173 x w2 w3))
           hTxc hT0c hT1c (by rw [← _h78 a0 a1 w2 w3 w4];exact hle)
           c2 (fun _=>hd2) _h168 hAY_no
       · exact B13C.b13_core hDp (show B13Decide.Cny2sProp ∧ B13Decide.CutmProp from hSound).2 hCutmDiff hGD1 hGD2 hG1 hG2 hG3 hG4 hL hM hno6 hc hbal hpos hr6 hno63 hA hmin hrx hac htd
           ha01 ha02 ha03 ha04 ha12 ha13 ha14 hw23 hw24 hw34 ha0x ha1x hw2x hw3x hw4x
           hWe hj01 hj02 hj12 hpa0 hpa1 _h6 hTxc hT0c hT1c hle c3 (fun _=>d3) htie hAY_no
 let sc (T : ↑(Triples M)) : Nat :=
   4*b2n (decide (w4∈T.1))+2*b2n (decide (w2∈T.1)||decide (w3∈T.1))+b2n (decide (w0∈T.1)||decide (w1∈T.1))
 by_cases hord : (B0.1∩{w0,w1,w2,w3,w4}).card<(B1.1∩{w0,w1,w2,w3,w4}).card \/
     ((B0.1∩{w0,w1,w2,w3,w4}).card=(B1.1∩{w0,w1,w2,w3,w4}).card/\sc B0<=sc B1)
 · exact hrun w0 w1 i0 i1 B0 B1 hw01 hw02 hw03 hw04 hw12 hw13 hw14 hw0x hw1x hWeq hi01 hi02 hi12 hp0 hp1 hB0c hB1c
     (by rcases hord with h | ⟨h,_⟩ <;> omega)
     (fun heq=>hord.elim (fun h=>by omega) (fun ⟨_,hsc⟩=>hsc))
 · push_neg at hord
   exact hrun w1 w0 i1 i0 B1 B0 hw01.symm hw12 hw13 hw14 hw02 hw03 hw04 hw1x hw0x (hWeq.trans (_h127 w0 w1 w2 w3 w4))
     hi01.symm hi12 hi02 hp1 hp0 hB1c hB0c
     (by rw [← _h127 w0 w1 w2 w3 w4];omega)
     (fun heq=>by
       rw [← _h127 w0 w1 w2 w3 w4] at heq
       rw [Bool.or_comm (decide (w1∈B1.1)),Bool.or_comm (decide (w1∈B0.1))]
       have:=hord.2 heq.symm;dsimp only [sc] at this;omega)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1
